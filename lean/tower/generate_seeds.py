"""Generate untrusted Fano-plane witnesses. The Lean kernel checks every entry."""
from itertools import product
from pathlib import Path
masks = [1, 3, 7, 11, 116, 120, 124, 126, 127]
def moved(mask,a,b,c):
    cols=[0,a,b,a^b,c,a^c,b^c,a^b^c]
    return sum(1 << (j-1) for i,j in enumerate(cols) if i and mask & (1 << (i-1)))
group=[(a,b,c) for a,b,c in product(range(1,8),repeat=3) if a!=b and c not in (a,b,a^b)]
assert len(group)==168
def witness(i):
    if not i: return (0,1,2,4)
    for a,b,c in group:
        j=moved(i,a,b,c)
        if j in masks: return (masks.index(j),a,b,c)
    raise AssertionError
def branch(i,r,a,b,c):
    bit=lambda j:'hi' if (i>>j)&1 else 'lo'
    v='pt'
    for j in range(7): v=f'({bit(j)} {v})'
    return f"  | {v} => ⟨⟨{r},by decide⟩,make {a} {b} {c}⟩"
out=['import SedenionPG32.SparseAction','namespace SedenionPG32.CD.Sparse.Action','open V','',
     'def make (a b c : Nat) : GL :=',
     '  if p : GL.Independent (GL.vec a) (GL.vec b) (GL.vec c) then',
     '    GL.matrix ⟨GL.vec a,GL.vec b,GL.vec c,(),p⟩ else GL.unit','',
     'def hint : V (stage 4) → Fin 9 × GL']
for i in range(128):
    r,a,b,c=witness(i)
    out.append(branch(i,r,a,b,c))
out.extend(['','end SedenionPG32.CD.Sparse.Action',''])
p = Path(__file__).resolve().parent / 'SedenionPG32/SparseHints.lean'
p.write_text('\n'.join(out),encoding='utf-8')
