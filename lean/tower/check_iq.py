#!/usr/bin/env python3
"""Exact integer checks against an independent recursive Cayley–Dickson product.
The complex channel is applied to the two transmitted histories of each row.
All examples are mathematical test inputs, with no RF hardware or recordings.
"""
from itertools import combinations
from random import Random
from crosscheck import sign
import json

def plus(x,y): return [a+b for a,b in zip(x,y)]
def minus(x,y): return [a-b for a,b in zip(x,y)]
def bar(x): return [x[0]]+[-a for a in x[1:]]
def cd(x,y):
    if len(x)==1:
        return [x[0]*y[0]]
    d=len(x)//2
    a,b=x[:d],x[d:]
    c,f=y[:d],y[d:]
    return plus(cd(a,c),[-v for v in cd(bar(f),b)]) + plus(cd(f,a),cd(b,bar(c)))

def sq(x): return sum(u*u for u in x)
def distance(x,y): return sq(minus(x[0],y[0]))+sq(minus(x[1],y[1]))
def add_signal(x,y): return plus(x[0],y[0]),plus(x[1],y[1])
def act(x,q): return cd(x[0],q),cd(x[1],q)
def roll(x,g):
    a,b=g
    return ([a*i-b*j for i,j in zip(*x)],[b*i+a*j for i,j in zip(*x)])

def fir(h,u):
    a=b=0
    for i,j,x,y in zip(h[0],h[1],u[0],u[1]):
        a+=i*x-j*y
        b+=i*y+j*x
    return a,b

def measure(h,rows):
    return tuple(map(list,zip(*(fir(h,row) for row in rows))))

def transmit(n,B,q):
    # Only the bank and multiplier are used here.
    d=1<<n
    m=len(B[0][0])
    rows=[([0]*m,[0]*m) for _ in range(d)]
    for j,v in enumerate(q):
        if v==0: continue
        for i in range(d):
            u=v*sign(n,i,j)
            for lane in (0,1):
                s=rows[i^j][lane]
                b=B[i][lane]
                for t in range(m):
                    s[t]+=b[t]*u
    return rows

def band(q,t):
    return [a if i>>3==t else 0 for i,a in enumerate(q)]

def anti(n,i,j):
    return all(sign(n,j,c)*sign(n,i,j^c)==-sign(n,i,c)*sign(n,j,i^c)
               for c in range(1<<n))

def obstruction(n):
    d=1<<n
    w=[8*a+1+(a.bit_count()%2) for a in range(d//8)]
    for i,j in combinations(w,2):
        assert not anti(n,i,j)
    for a in range(d//8):
        for i,j in combinations(range(8*a or 1,8*a+8),2):
            assert anti(n,i,j)
    return w

def trial(n,m,rng):
    d=1<<n
    def signal():
        return ([rng.randrange(-4,5) for _ in range(m)],
                [rng.randrange(-4,5) for _ in range(m)])
    B=[signal() for _ in range(d)]
    h,g=signal(),signal()
    q=[rng.randrange(1,7)*rng.choice((-1,1)) for _ in range(d)]
    X=measure(h,B)
    Y=measure(g,B)
    M=N=([0]*d,[0]*d)
    raw=unit=scaled=0
    for a in range(d//8):
        part=band(q,a)
        waveforms=transmit(n,B,part)
        u=measure(h,waveforms)
        v=measure(g,waveforms)
        assert u==act(X,part) and v==act(Y,part)
        assert distance(u,v)==sq(part)*distance(X,Y)
        M=add_signal(M,u)
        N=add_signal(N,v)
        raw+=distance(u,v)
        phase=[(1,0),(0,1),(-1,0),(0,-1)][a%4]
        unit+=distance(roll(u,phase),roll(v,phase))
        gain=(3,4) if a%2 else (-4,3)
        scaled+=distance(roll(u,gain),roll(v,gain))
    assert M==act(X,q) and N==act(Y,q)
    assert unit==raw==sq(q)*distance(X,Y) and scaled==25*raw
    return dict(dimension=d,taps=m,passes=d//8,joint=raw,expected=sq(q)*distance(X,Y),
                unit_phase=unit,gain_3_4=scaled,combined_matches=True)

def negative_tests():
    # An untracked phase change produces distance even for identical inputs.
    x=([1]+[0]*15,[0]*16)
    q=[1]+[0]*15
    z=act(x,q)
    phase_error=distance(z,roll(z,(0,1)))
    assert phase_error==2 and distance(x,x)==0
    # Dropping the two quadrature cross terms violates complex convolution.
    exact=fir(([0],[1]),([0],[1]))
    assert exact==(-1,0)
    # A genuine sedenion zero divisor. A phase rotation on only the second
    # pass keeps energy while corrupting the coherent sum.
    xx=[0]*16
    xx[3]=xx[10]=1
    x=(xx,[0]*16)
    q=[0]*16
    q[6],q[15]=1,-1
    null=([0]*16,[0]*16)
    a,b=[act(x,band(q,j)) for j in range(2)]
    assert act(x,q)==null and add_signal(a,b)==null
    joint=distance(a,null)+distance(b,null)
    assert joint==4
    rot=roll(b,(0,1))
    wrong=distance(add_signal(a,rot),null)
    assert distance(a,null)+distance(rot,null)==4 and wrong==4
    return dict(i_times_i=exact,matched_input_distance=0,untracked_phase_distance=phase_error,
                zero_divisor_sum_energy=0,zero_divisor_joint_energy=joint,
                uncorrected_relative_phase_sum_energy=wrong)

def main():
    rng=Random(320168)
    witnesses={1<<n:obstruction(n) for n in range(3,8)}
    results=[trial(n,8,rng) for n in range(3,8)]
    results.append(trial(4,4096,rng))
    print(json.dumps(dict(algorithm="exact signed integers",hardware=False,witnesses=witnesses,
                          tests=results,controls=negative_tests()),indent=2))
if __name__=="__main__":
    if not __debug__:raise SystemExit("Run with assertions enabled")
    main()
