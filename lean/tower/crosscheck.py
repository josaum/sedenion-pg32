#!/usr/bin/env python3
"""Independent finite checks, using only the standard library. No Lean tables."""
from functools import lru_cache
from itertools import combinations, product
from collections import Counter
import json

@lru_cache(None)
def sign(n, a, b):
    if n == 0:
        return 1
    d = 1 << (n-1)
    if a < d and b < d:
        return sign(n-1, a, b)
    if a < d:
        return sign(n-1, b-d, a)
    if b < d:
        return (1 if b == 0 else -1)*sign(n-1, a-d, b)
    return (-1 if b == d else 1)*sign(n-1, b-d, a-d)

def direct(n):
    d = 1 << n
    def anticommute(a, b):
        return all(sign(n,b,c)*sign(n,a,b^c) == -sign(n,a,c)*sign(n,b,a^c)
                   for c in range(d))
    bad = [(1<<i)|(1<<j) for i,j in combinations(range(1,d),2)
           if not anticommute(i,j)]
    ok = set()
    by_kind = Counter()
    for mask in range(1 << d):
        if mask & 1:
            by_kind["scalar_bit_reserved"] += 1
        elif not mask:
            by_kind["empty"] += 1
        elif any(mask & q == q for q in bad):
            by_kind["forbidden_pair"] += 1
        else:
            ok.add(mask)
            by_kind["accepted"] += 1
    assert sum(by_kind.values()) == 1 << d
    return ok,dict(by_kind)

def slots(m):
    while m:
        small = m & -m
        yield small.bit_length()-1
        m ^= small

def closed(m):
    return all(m & (1 << (i^j)) for i,j in combinations(slots(m),2))

def extend(f,d):
    out={1<<d}
    for u in f:
        for v in (u,u<<d):
            out.update([v, v | (1<<d)])
    for i in range(1,d):
        v=(1<<i)|(1<<(d+i))
        out.update([v,v|(1<<d)])
    return out

# Enumerate the whole group independently of the orbit representatives.
maps={(0,a,b,a^b,c,c^a,c^b,a^b^c)
      for a,b,c in product(range(1,8),repeat=3) if a!=b and c not in (a,b,a^b)}
assert len(maps)==168
assert all(len(set(g))==8 and all(g[x^y]==g[x]^g[y] for x,y in product(range(8),repeat=2))
           for g in maps)

def orbit_partition(F,n):
    action=[[1 << ((i & ~7) | g[i&7]) for i in range(1<<n)] for g in maps]
    remaining=F.copy()
    hist=Counter()
    while remaining:
        m=next(iter(remaining))
        indices=list(slots(m))
        orbit={sum(g[i] for i in indices) for g in action}
        assert m in orbit and orbit <= remaining
        hist[len(orbit)] += 1
        remaining.difference_update(orbit)
    assert sum(k*v for k,v in hist.items())==len(F)
    return hist

def mul(x,y):
    z=[0]*16
    for i,a in enumerate(x):
        for j,b in enumerate(y):
            z[i^j] += sign(4,i,j)*a*b
    return z

def echo(x,q):
    return mul(x,q[:8]+[0]*8),mul(x,[0]*8+q[8:])

def distance(x,y):
    return sum((a-b)**2 for a,b in zip(x,y))

def echo_checks():
    null=[0]*16
    x=null.copy()
    x[3]=x[10]=1
    q=null.copy()
    q[6],q[15]=1,-1
    a,b=echo(x,q)
    assert mul(x,q)==null and any(a) and any(b)
    assert [s+t for s,t in zip(a,b)] == null
    assert distance(a,null)+distance(b,null)==4
    pairs=[]
    for r in range(1,65):
        u=[((j+3)**2*r+5*j)%31-15 for j in range(16)]
        v=[((j+1)**3*r-3*j)%29-14 for j in range(16)]
        w=[(r*r+7*j)%37-18 for j in range(16)]
        p,t=echo(u,w)
        o,s=echo(v,w)
        assert [i+j for i,j in zip(p,t)] == mul(u,w)
        assert distance(p,o)+distance(t,s)==distance(w,null)*distance(u,v)
        pairs.append(r)
    return {"zero_divisor_first":a,"zero_divisor_second":b,"joint_sq":4,"integer_trials":len(pairs)}

def main():
    F=set(range(2,256,2))
    rows=[]
    result={"group":len(maps),"orbit_rows":rows,"two_pass":echo_checks()}
    last=None
    for n in range(3,8):
        if n<=4:
            ground,detail=direct(n)
            assert ground==F
            result["masks_"+str(1<<n)] = detail
        C={m for m in F if closed(m)}
        a=orbit_partition(F,n)
        b=orbit_partition(C,n)
        N=sum(a.values())
        M=sum(b.values())
        assert set(a)=={1,7,21,28}
        assert 3*(N+2**(n-2))==32*4**(n-3)+1
        assert 3*(len(F)+2**n)==404*4**(n-3)+1
        assert len(C)==2**(n+1)-n+2
        assert b=={1:2**(n-2)-(n-2),7:2**(n-2)}
        assert M==2**(n-1)-n+2
        if last:
            assert len(F)==4*last[0]+2**n-1
            assert N==4*last[1]+2**(n-2)-1
        last=(len(F),N)
        rows.append(dict(n=n,dimension=1<<n,supports=len(F),orbits=N,
                         sizes=dict(sorted(a.items())),cells=len(C),cell_orbits=M,
                         cell_sizes=dict(sorted(b.items()))))
        if n<7:
            F=extend(F,1<<n)
    print(json.dumps(result,indent=2))

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    main()
