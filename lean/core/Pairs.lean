import Exact
import Face
open Lean Grind Check Table Walk Main Final Exact Sharp Face
/-! Definitions and finite facts, checked by evaluation, for the case of equality. -/
namespace Equal
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option linter.unusedSectionVars false
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

/-- no pairwise independent law with the marginals of p does better than 311/416 -/
def Tf (f p : Fin 32 → R) : Prop := ∀ q, Pair p q → 416 * Ex q f ≤ 311 * Ex p f
/-- p and f are the extremal pair, relabelled by the permutation n -/
structure Shape (n : Nat) (p f : Fin 32 → R) : Prop where
  law : ∀ s, s < 32 → 26 * ext p s = vw o1 (inv n s)
  pos : 0 < ext f 31
  fn : ∀ s, s < 32 → 4 * ext f s = (g (inv n s) : R) * ext f 31

/-! ### Finite facts -/
def pt (i s : Nat) : Bool := s.testBit i
theorem swap : ((List.range 120).all fun n => (List.range 120).any fun m => (List.range 32).all fun s =>
    Nat.beq (coef o2 (inv n s)) (coef o1 (inv m s)) && Nat.beq (g (inv n s)) (g (inv m s))) = true := by decide +kernel
def mrg (n i : Nat) : Nat := linN o1 (bit (ta n i))
def pairOK (n m : Nat) : Bool := ([3,5,9,17,6,10,18,12,20,24].any fun s => !Nat.beq (g (inv n s)) (g (inv m s))) ||
  ((List.range 5).any fun i => (List.range 5).any fun j => !Nat.beq i j && !Nat.beq (mrg n i) (mrg m i) && !Nat.beq (mrg n j) (mrg m j)) ||
  (List.range 32).all fun s => Nat.beq (coef o1 (inv n s)) (coef o1 (inv m s))
theorem pairsOK : ((List.range 120).all fun n => (List.range 120).all fun m => pairOK n m) = true := by decide +kernel
theorem ends : ((List.range 120).all fun n => Nat.beq (inv n 31) 31 && Nat.beq (inv n 0) 0 && Nat.beq (pm n 31) 31 &&
    (List.range 5).all fun i => (List.range 5).any fun j => Nat.beq (ta n j) i) = true := by decide +kernel
theorem end31 {n : Nat} (hn : n < 120) : inv n 31 = 31 ∧ inv n 0 = 0 ∧ pm n 31 = 31 ∧ ∀ i, i < 5 → ∃ j, j < 5 ∧ ta n j = i := by
  have h := List.all_eq_true.mp ends n (List.mem_range.mpr hn)
  simp only [Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, List.any_eq_true, List.mem_range] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩
theorem gpos : ∀ s, s < 32 → s ≠ 0 → 1 ≤ g s := by decide +kernel
theorem mpos : ∀ i, i < 5 → 1 ≤ linN o1 (bit i) := by decide +kernel
end Equal
