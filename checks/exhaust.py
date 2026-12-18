"""Exact small-order checks of the three-rank formula.

Run with Python 3.11+ beside test_height.py. Enumerate all labelled
two-rank diagrams with at most four vertices per rank. Use the normalized
matching inequalities themselves for the minimality test.
"""
from itertools import product
from functools import cache
from math import lcm
from collections import Counter
from test_height import local_min

@cache
def sides(a,b):
    # a outer points, b middle points. Relation by neighbor bitmasks.
    groups=range(1,1<<a)
    def normal(g):
        for s in groups:
            u=0
            for i,v in enumerate(g):
                if (s>>i)&1: u|=v
            if a*u.bit_count()<b*s.bit_count(): return False
        return True
    ans=[]
    for g in product(range(1,1<<b),repeat=a):
        if not normal(g): continue
        arcs=[(i,j) for i,k in enumerate(g) for j in range(b) if (k>>j)&1]
        if any(normal(g[:i]+(g[i]^(1<<j),)+g[i+1:]) for i,j in arcs):continue
        # No forest premise in the enumeration.
        load=[lcm(a,b)//a]*a+[lcm(a,b)//b]*b
        adj=[set() for _ in load]
        for i,j in arcs:
            adj[i].add(a+j)
            adj[a+j].add(i)
        labels=[[] for _ in range(b)]
        for _ in arcs:
            x=next(x for x,n in enumerate(adj) if len(n)==1)
            y=adj[x].pop()
            adj[y].remove(x)
            assert 0<load[x]<=load[y]
            labels[max(x,y)-a].append(load[x])
            load[y]-=load[x]
            load[x]=0
        assert not any(load)
        ans.append((tuple(tuple(sorted(v)) for v in labels),a+b-len(arcs)))
    return ans

def cuts(r):
    for mask in range(1,1<<len(r)):
        yield tuple(v for i,v in enumerate(r) if (mask>>i)&1),tuple(v for i,v in enumerate(r) if not ((mask>>i)&1))

@cache
def blocks(r,c):
    if not r:
        assert not c
        return 0
    return 1+max(blocks(s,t) for p,s in cuts(r) for q,t in cuts(c) if sum(p)==sum(q))

@cache
def local(r,c):
    cost=local_min(r,c)[0]
    assert local_min(tuple(2*x for x in r),tuple(2*x for x in c))[0]==cost
    k=blocks(r,c)
    assert cost==len(r)+len(c)-k
    def reach(values):
        mask=1
        for v in values:mask|=mask<<v
        return mask
    rigid=(reach(r)&reach(c)) == (1|(1<<sum(r)))
    assert rigid==(k==1)
    return cost,rigid

def run():
    if not __debug__: raise RuntimeError('Assertions required')
    results=Counter()
    for a,b,c in product(range(1,5),repeat=3):
        d=lcm(a,b,c)
        for (left,e),(right,f) in product(sides(a,b),sides(c,b)):
            cost=0
            extreme=e==f==1
            for r,s in zip(left,right):
                L=tuple(x*(d//lcm(a,b)) for x in r)
                R=tuple(x*(d//lcm(c,b)) for x in s)
                w,rigid=local(L,R)
                extreme &= rigid
                cost+=w
            assert cost<=a+b+c-2
            assert extreme==(cost==a+b+c-2)
            results[e==f==1,extreme]+=1
    print('Rank sizes 1..4, 64 ordered triples of sizes')
    assert sum(results.values()) == 28251 and sum(v for (c, e), v in results.items() if e) == 4334
    print('Minimal labelled diagrams',sum(results.values()))
    for (connected,extreme),count in sorted(results.items()):
        print('Both connected',connected,'upper bound tight',extreme,'count',count)
    print('Different local margin pairs',local.cache_info().misses)
if __name__=='__main__':run()
