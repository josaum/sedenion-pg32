import SedenionPG32.AdaptiveResults

/- Executable examples. The checked proofs use no output from this file.
   Each line gives the minimum class count and the list of (axis, colour)
   pairs for one demand. The scalar is omitted from the combinatorial cost. -/
open SedenionPG32.CD SedenionPG32.CD.Adaptive

#eval
  let demo (k : Nat) (S : V (stage k) → Prop) [DecidablePred S] :=
    let p := plan k S
    IO.println (p.1,(tasks S).map (fun i => (index i,p.2 i)))
  do
    demo 0 (fun _ => False)
    demo 1 (fun i => i = z)
    demo 1 (fun i => index i = 1 ∨ index i = 9)
    demo 1 (fun i => index i = 1 ∨ index i = 10)
    demo 1 (fun _ => True)
    demo 2 (fun i => demand 0 i ∧ index i ≠ 27)
    demo 2 (demand 0)
    demo 3 (demand 1)
