import Fast
open Lean Grind Check Table Walk
/-! Decoding of records and trees written as a single integer (digits of 48 bits or 8 bits). None of this needs a proof: the theorems speak about the decoded list. -/
namespace Dec
def dg (N i : Nat) : Nat := Nat.mod (Nat.div N (Nat.pow 2 (Nat.mul 48 i))) (Nat.pow 2 48)
noncomputable def mk {α : Type} (f : Nat → α) (n : Nat) : List α := Nat.rec [] (fun i ih => f i :: ih) n
noncomputable def dec (N : Nat) : Rec :=
  { u := dg N 0, v := dg N 1, d := dg N 2, e := dg N 3, k := dg N 4,
    w := mk (fun i => (Nat.mod (dg N (Nat.add 8 i)) 32, Nat.div (dg N (Nat.add 8 i)) 32)) (dg N 5),
    tp := mk (fun i => (Nat.mod (dg N (Nat.add (Nat.add 8 (dg N 5)) i)) 32, Nat.div (dg N (Nat.add (Nat.add 8 (dg N 5)) i)) 32)) (dg N 6),
    sb := mk (fun i =>
      (Nat.mod (dg N (Nat.add (Nat.add (Nat.add 8 (dg N 5)) (dg N 6)) i)) 8,
       Nat.mod (Nat.div (dg N (Nat.add (Nat.add (Nat.add 8 (dg N 5)) (dg N 6)) i)) 8) 8,
       Nat.mod (Nat.div (dg N (Nat.add (Nat.add (Nat.add 8 (dg N 5)) (dg N 6)) i)) 64) 32,
       Nat.div (dg N (Nat.add (Nat.add (Nat.add 8 (dg N 5)) (dg N 6)) i)) 2048)) (dg N 7) }
end Dec
