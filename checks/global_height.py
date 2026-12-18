"""Full-chain support audit for minimal three-level LYM orders.

Run with Python 3.11+, NumPy and SciPy (optimize.milp). No project imports.
Costs are computed for all full chains at once. The MILPs use only uniform
point frequencies, never local pair marginals or the proposed formula.
"""
import sys, platform, json, hashlib
from math import lcm, factorial, prod
from itertools import combinations_with_replacement, permutations, product
from functools import cache
from collections import Counter
from pathlib import Path
from fractions import Fraction
import scipy
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds


@cache
def sides(a, b):
    # A row represents an outer vertex by its set of middle neighbors.
    # Outer relabelling is removed by sorting the rows. Check normalized
    # matching on every subset of the MIDDLE level, including all deletions.
    def valid(rows):
        return all(b * sum(bool(r & subset) for r in rows) >= a * subset.bit_count()
                   for subset in range(1, 1 << b))
    out = []
    for rows in combinations_with_replacement(range(1, 1 << b), a):
        if not valid(rows):
            continue
        if any(valid(rows[:i] + (r ^ (1 << j),) + rows[i+1:])
               for i, r in enumerate(rows) for j in range(b) if r >> j & 1):
            continue
        copies = factorial(a) // prod(factorial(k) for k in Counter(rows).values())
        out.append((rows, copies))
    return out


@cache
def relabel(rows, perm):
    return tuple(sorted(sum(1 << t for j, t in enumerate(perm) if r >> j & 1)
                        for r in rows))


def all_orders():
    cases = Counter()
    for a, b, c in product(range(1, 5), repeat=3):
        for (l, x), (r, y) in product(sides(a, b), sides(c, b)):
            # Use a common permutation of the middle vertices on the two sides.
            u, v = min((relabel(l, p), relabel(r, p)) for p in permutations(range(b)))
            cases[b, u, v] += x*y
    return cases


def prediction(b, l, r):
    total = lcm(len(l), b, len(r))

    def labels(rows):
        # Flow across each edge by the signed imbalance on one side of its cut.
        a = len(rows)
        adj = [set() for _ in range(a+b)]
        for i, row in enumerate(rows):
            for j in range(b):
                if row >> j & 1:
                    adj[i].add(a+j)
                    adj[a+j].add(i)
        margins = [[] for _ in range(b)]
        for i in range(a):
            for j in adj[i]:
                reached, stack = {i}, [i]
                while stack:
                    v = stack.pop()
                    for u in adj[v]:
                        if (v, u) != (i, j) and u not in reached:
                            stack.append(u)
                            reached.add(u)
                assert j not in reached
                volume = sum(total//a if v < a else -total//b for v in reached)
                assert volume > 0
                margins[j-a].append(volume)
        assert all(sum(m) == total//b for m in margins)
        return margins, a + b - sum(map(len, margins))

    def block_profiles(margin, k):
        # Sorted tuple of block sums over every partition into k nonempty blocks.
        return {tuple(sorted(sum(m for m, j in zip(margin, labels) if j == i)
                             for i in range(k)))
                for labels in product(range(k), repeat=len(margin)) if len(set(labels)) == k}

    left, cl = labels(l)
    right, cr = labels(r)
    kappas = [max(k for k in range(1, min(len(x), len(y))+1)
                  if block_profiles(x, k) & block_profiles(y, k))
              for x, y in zip(left, right)]
    return len(l) + b + len(r) - cl - cr - sum(k-1 for k in kappas)


def global_solve(b, l, r, fixed):
    dims = len(l), b, len(r)
    chains = [t for t in product(*(range(n) for n in dims))
              if l[t[0]] & r[t[2]] & (1 << t[1])]
    n = len(chains)
    # For fixed size, chain counts are integers adding to the LCM. For
    # arbitrary size, normalized chain masses are continuous. For any
    # chosen support, feasibility is a bounded rational polytope and thus
    # yields rational masses scalable to integer multiplicities.
    total = lcm(*dims) if fixed else 1
    A = np.array([[int(t[j] == i) for t in chains]
                  for j, size in enumerate(dims) for i in range(size)])
    y = [Fraction(total, size) for size in dims for _ in range(size)]
    rhs = np.array(y, dtype=float)
    costs = np.r_[np.zeros(n), np.ones(n)]
    upper = total / max(dims)
    mat = np.column_stack((A, np.zeros_like(A)))
    link = np.column_stack((np.eye(n), -upper*np.eye(n)))
    result = milp(costs,
                  integrality=np.r_[np.full(n, int(fixed)), np.ones(n)],
                  bounds=Bounds(np.zeros(2*n), np.r_[np.full(n, upper), np.ones(n)]),
                  constraints=[LinearConstraint(mat, rhs, rhs), LinearConstraint(link, -np.inf, 0)],
                  options={"mip_rel_gap": 0.0})
    assert result.success and result.status == 0 and result.mip_gap < 1e-8, result
    witness = [Fraction(float(x)).limit_denominator(100000) for x in result.x[:n]]
    assert all(x >= 0 and (not fixed or x.denominator == 1) for x in witness)
    assert all(sum(x for x, on in zip(witness, row) if on) == d for row, d in zip(A, y))
    count = sum(x > 0 for x in witness)
    assert abs(count-result.fun) < 1e-7 and abs(count-result.mip_dual_bound) < 1e-7
    return count


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    cases = all_orders()
    summary = Counter()
    records = []
    print("Canonical orders", len(cases), "labelled", sum(cases.values()))
    for (b, l, r), multiplicity in sorted(cases.items()):
        unrestricted = global_solve(b, l, r, False)
        minimum_total = global_solve(b, l, r, True)
        expected = prediction(b, l, r)
        assert unrestricted == minimum_total == expected, (b,l,r,unrestricted,minimum_total,expected)
        tight = expected == len(l)+b+len(r)-2
        summary['tight' if tight else 'slack'] += multiplicity
        records.append([b,l,r,multiplicity,expected,unrestricted,minimum_total])
    assert len(cases) == 101
    assert sum(summary.values()) == 28251 and summary['tight'] == 4334
    record = dict(python=platform.python_version(), scipy=scipy.__version__, numpy=np.__version__,
                  script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                  rank_sizes="each from 1 to 4 inclusive, 64 ordered triples",
                  labelled=sum(summary.values()), canonical=len(cases), global_MILPs=2*len(cases),
                  labelled_tight=summary["tight"], labelled_slack=summary["slack"],
                  mismatches=0, checks="HiGHS optimal status and zero gap within tolerance. Feasible witnesses reconstructed and checked exactly. Solver lower bounds remain numerical.",
                  columns=["middle_size","bottom_masks","top_masks","labels","formula","free_total","minimum_total"],
                  cases=records)
    print({k:v for k,v in record.items() if k != 'cases'})
    if len(sys.argv) == 2:
        with Path(sys.argv[1]).open("x", encoding="utf8", newline="\n") as out:
            out.write(json.dumps(record, indent=2) + "\n")


if __name__ == "__main__":
    main()
