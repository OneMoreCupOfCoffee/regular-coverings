"""Check the proposed three-level reduction on explicit finite graded posets.

Default checks use only Python integers. --milp also solves the full incidence
problem from all maximal chains, with no local labels supplied to the solver.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
import sys


def tree(m, sizes, first):
    """Star branches of prescribed sizes on the same m+1 middle vertices."""
    assert sum(sizes) == m and all(k > 0 for k in sizes)
    centers = list(range(first, first + len(sizes)))
    assert centers[-1] <= m and first > 0
    leaves = iter(i for i in range(1, m+1) if i not in centers)
    edges = [(0, c) for c in centers]
    for c, s in zip(centers, sizes):
        edges.extend((c, next(leaves)) for _ in range(s-1))
    assert len(edges) == m and next(leaves, None) is None
    return edges


def incidence_solve(edges):
    """Eliminate leaves directly on the bipartite Hasse graph."""
    m = len(edges)
    # Nodes 0..m are middle vertices, m+1..2m are outer vertices.
    left = [m]*(m+1) + [m+1]*m
    graph = [set() for _ in left]
    adj = [[] for _ in range(m+1)]
    for e, pair in enumerate(edges):
        for v in pair:
            graph[v].add(e+m+1)
            graph[e+m+1].add(v)
            adj[v].append(e)
    leaves = [v for v, nbrs in enumerate(graph) if len(nbrs) == 1]
    labels = [dict() for _ in adj]
    while leaves:
        u = leaves.pop()
        if not graph[u]:
            continue
        assert len(graph[u]) == 1
        v = graph[u].pop()
        graph[v].remove(u)
        a, e = min(u, v), max(u, v)-m-1
        assert 0 < left[u] <= left[v]
        labels[a][e] = left[u]
        left[v] -= left[u]
        left[u] = 0
        if len(graph[v]) == 1:
            leaves.append(v)
    assert not any(left) and not any(graph)
    assert all(sum(labels[v].values()) == m for v in range(m+1))
    for e, (x, y) in enumerate(edges):
        assert labels[x][e] + labels[y][e] == m+1
        # Independent component count on the original unsplit tree.
        reached = {x}
        stack = [x]
        while stack:
            u = stack.pop()
            for a in adj[u]:
                if a == e:
                    continue
                for v in edges[a]:
                    if v not in reached:
                        reached.add(v)
                        stack.append(v)
        assert y not in reached
        assert len(reached) == labels[y][e]
        # Removing either incident Hasse arc isolates a side whose two
        # levels cannot have equal normalized sizes.
        for t in (len(reached), m+1-len(reached)):
            assert 0 < (t*m - (t-1)*(m+1))
    return labels


def splits(total, caps):
    if len(caps) == 1:
        if total <= caps[0]:
            yield (total,)
    else:
        for x in range(max(0, total-sum(caps[1:])), min(total, caps[0])+1):
            for t in splits(total-x, caps[1:]):
                yield (x, *t)


def local_min(rows, cols):
    """Exact DP over ALL integer tables. No balanced-block formula is used."""
    assert min(rows) > 0 and min(cols) > 0 and sum(rows) == sum(cols)
    if len(rows) == 1:
        return len(cols), (cols,)
    if len(cols) == 1:
        return len(rows), tuple((v,) for v in rows)

    @lru_cache(None)
    def best(i, remaining):
        if i == len(rows):
            assert sum(remaining) == 0
            return 0, ()
        def options():
            for part in splits(rows[i], remaining):
                n, rest = best(i+1, tuple(x-y for x, y in zip(remaining, part)))
                yield n + sum(v > 0 for v in part), (part, *rest)
        return min(options())
    return best(0, cols)


def triple_test(values, target):
    """Direct subset recursion, independent of poset and transportation code."""
    if not values:
        return True
    for j, k in combinations(range(1, len(values)), 2):
        if values[0] + values[j] + values[k] == target:
            rest = tuple(x for i, x in enumerate(values) if i not in (0, j, k))
            if triple_test(rest, target):
                return True
    return False


def enumerate_cover(lo, hi, scale=1):
    """Compute minimum support and exhibit an actual chain multiset."""
    m = len(lo)-1
    cover = {}
    for v, (l, h) in enumerate(zip(lo, hi)):
        rows = tuple(scale*x for x in l.values())
        cols = tuple(scale*x for x in h.values())
        minimum, table = local_min(rows, cols)
        before = len(cover)
        for i, a in enumerate(l):
            for j, b in enumerate(h):
                if table[i][j]:
                    cover[a, v, b] = table[i][j]
        assert len(cover) - before == minimum
    for k, size in enumerate((m, m+1, m)):
        counts = Counter()
        for chain, n in cover.items():
            assert n > 0
            counts[chain[k]] += n
        assert counts == {i: scale*m*(m+1)//size for i in range(size)}
    return cover


def direct_milp(bottom, top, scale, integer):
    """Optional independent full-chain optimization, without the tree identity."""
    import numpy as np
    from scipy.optimize import Bounds, LinearConstraint, milp
    from scipy.sparse import lil_matrix
    m = len(bottom)
    chains = [(a, v, b) for a, e in enumerate(bottom) for b, f in enumerate(top)
              for v in set(e).intersection(f)]
    n = len(chains)
    # x holds path counts, y marks allowed positive support.
    A = lil_matrix((3*m+1+n, 2*n))
    targets = np.array([m+1]*m + [m]*(m+1) + [m+1]*m, dtype=float)*scale
    for i, (a, v, b) in enumerate(chains):
        A[a, i] = A[m+v, i] = A[2*m+1+b, i] = 1
        A[3*m+1+i, i] = 1
        A[3*m+1+i, i+n] = -m*scale
    out = milp(np.r_[np.zeros(n), np.ones(n)],
               integrality=np.r_[np.full(n, int(integer)), np.ones(n)],
               constraints=LinearConstraint(A.tocsr(), np.r_[targets, np.full(n, -np.inf)],
                                            np.r_[targets, np.zeros(n)]),
               bounds=Bounds(0, np.r_[np.full(n, m*scale), np.ones(n)]),
               options={"mip_rel_gap": 0.0})
    assert out.success and out.mip_gap < 1e-8
    assert abs(out.fun-round(out.fun)) < 1e-6
    assert abs(A.tocsr()[:len(targets)] @ out.x - targets).max() < 1e-5
    assert sum(x > 1e-6 for x in out.x[:n]) == round(out.fun)
    return round(out.fun)


def verify(values, B, extra=False, milp=False):
    q = len(values)//3
    assert len(values) == 3*q and q > 0 and sum(values) == q*B
    assert all(B < 4*x and 2*x < B for x in values)
    affirmative = triple_test(values, B)
    # The two examples with target 13 are unchanged. Enlarge small targets
    # only when necessary to give the two sets of centers enough room.
    factor = 4 if B < 4 else 1
    a = [factor*x for x in values]
    size = factor*B
    m = sum(a)
    assert m >= 4*q
    bottom = tree(m, a, 1)
    top = tree(m, [size]*q, 3*q+1)
    lo, hi = incidence_solve(bottom), incidence_solve(top)
    assert sorted(lo[0].values()) == sorted(a) and list(hi[0].values()) == [size]*q
    assert all(min(len(lo[i]), len(hi[i])) == 1 for i in range(1, m+1))
    cover = enumerate_cover(lo, hi)
    support = len(cover)
    outside = sum(v != 0 for _, v, _ in cover)
    assert outside == 3*m-4*q
    assert support >= 3*m-q and (support == 3*m-q) == affirmative
    assert support <= 3*m-1
    if extra:
        assert len(enumerate_cover(lo, hi, 2)) == support
        if milp:
            for integer, scale in [(True, 1), (False, 1), (True, 2)]:
                assert direct_milp(bottom, top, scale, integer) == support
        print("parts", values, "B", B, "yes", affirmative, "m", m, "chains", m*(m+1),
              "support", support, "threshold", 3*m-q)
    return affirmative, support-(3*m-q)


def main():
    if not __debug__:
        raise RuntimeError("Do not disable the checks.")
    milp = "--milp" in sys.argv
    examples = [((4, 4, 4, 4, 5, 5), 13), ((4, 4, 4, 4, 4, 6), 13),
                ((4,)*6+(5,)*3, 13), ((4,)*7+(5, 6), 13),
                ((5,)*6+(7, 7, 7), 17)]
    for a, B in examples:
        result = verify(a, B, extra=True, milp=milp)
        if B == 13 and len(a) == 6:
            assert result == ((True, 0) if a[-1] == 5 else (False, 1))
    data = Counter()
    for q, maxB in ((1, 16), (2, 24), (3, 14)):
        for B in range(3, maxB+1):
            pool = range(B//4+1, (B+1)//2)
            for a in combinations_with_replacement(pool, 3*q):
                if sum(a) == q*B:
                    data[verify(a, B)] += 1
    print("exhaustive multisets", sum(data.values()), "by (yes, support gap)", dict(data))
    print("direct MILP checks", "enabled" if milp else "disabled")


if __name__ == "__main__":
    main()
