import Final
import L05
open Lean Grind Check Table Final
/-! COROLLARY: the gap for five elements is exactly 416/311. -/
namespace Exact
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
/-- pairwise independent with the marginals of p -/
structure Pair (p q : Fin 32 → R) : Prop where
  law : Law q
  means : ∀ i, Ex q (Y i) = Ex p (Y i)
  indep : ∀ i j, i ≠ j → Ex q (fun s => Y i s * Y j s) = Ex q (Y i) * Ex q (Y j)

theorem low (p : Nat → R) (f : Fin 32 → R) : Ex (fun s => p s.val) f = Lower.Ex 5 p (ext f) := Ex_restrict p f
theorem lowE (p f : Fin 32 → R) : Ex p f = Lower.Ex 5 (ext p) (ext f) := Ex_eq p f
theorem lowC (p f g : Nat → R) (h : ∀ s, s < 32 → f s = g s) : Lower.Ex 5 p f = Lower.Ex 5 p g := E_ext p f g h

theorem exact5 :
    (∀ p : Fin 32 → R, Law p → ∃ q, Pair p q ∧ ∀ f, MS f → 311 * Ex p f ≤ 416 * Ex q f) ∧
    (∃ p f : Fin 32 → R, Law p ∧ MS f ∧ 0 < Ex p f ∧ ∀ q, Pair p q → 416 * Ex q f ≤ 311 * Ex p f) := by
  constructor
  · intro p hp
    obtain ⟨q,a,b,c,d⟩ := gap5 p hp
    exact ⟨q,⟨a,b,c⟩,d⟩
  · obtain ⟨p,f,⟨h0,h1⟩,hf,hpos,hq⟩ := L5.cota R
    have ef : ∀ s, s < 32 → ext (fun s : Fin 32 => f s.val) s = f s := fun s hs => by simp [ext, hs]
    have pf : Ex (fun s : Fin 32 => p s.val) (fun s => f s.val) = Lower.Ex 5 p f := by rw [low]; exact lowC _ _ _ ef
    refine ⟨fun s => p s.val, fun s => f s.val, ⟨fun s => h0 _, ?_⟩, ⟨hf.zero, ?_, ?_⟩, by rw [pf]; exact hpos, ?_⟩
    · rw [low, lowC _ _ _ ext_one]; exact h1
    · intro s t h
      apply hf.mono
      have := congrArg Fin.val h
      have k : (s &&& t).val = s.val &&& t.val := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left s.isLt)
      rw [k] at this; exact this
    · intro s t
      have k : (s &&& t).val = s.val &&& t.val := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left s.isLt)
      have l : (s ||| t).val = s.val ||| t.val := Nat.mod_eq_of_lt (Nat.or_lt_two_pow (n := 5) s.isLt t.isLt)
      rw [k, l]; exact hf.sub _ _
    · intro q hq'
      have m (i : Nat) (hi : i < 5) : Lower.Ex 5 (ext q) (X i) = Ex q (Y ⟨i,hi⟩) := by
        rw [lowE]; exact (lowC _ _ _ (ext_Y ⟨i,hi⟩)).symm
      have m' (i : Nat) (hi : i < 5) : Lower.Ex 5 p (X i) = Ex (fun s : Fin 32 => p s.val) (Y ⟨i,hi⟩) := by
        rw [low]; exact (lowC _ _ _ (ext_Y ⟨i,hi⟩)).symm
      have := hq (ext q) ⟨fun s => by unfold ext; split; exact hq'.law.pos _; grind, by
          have := hq'.law.tot; rw [lowE, lowC _ _ _ ext_one] at this; exact this⟩
        (fun i hi => by rw [m i hi, m' i hi]; exact hq'.means _)
        (fun i j hi hj ij => by
          rw [m i hi, m j hj, ← hq'.indep _ _ (fun e => ij (Fin.mk.inj e)), lowE]
          exact lowC _ _ _ (fun s hs => by simp [ext, hs, Y, X]))
      rw [pf, lowE, lowC _ _ _ ef]
      have e1 : ((416:Nat) : R) = 416 := by grind
      have e2 : ((311:Nat) : R) = 311 := by grind
      rw [e1, e2] at this; exact this
/-- instance over the rationals: shows that the class hypotheses are not empty -/
theorem exactRat :
    (∀ p : Fin 32 → Rat, Law p → ∃ q, Pair p q ∧ ∀ f, MS f → 311 * Ex p f ≤ 416 * Ex q f) ∧
    (∃ p f : Fin 32 → Rat, Law p ∧ MS f ∧ 0 < Ex p f ∧ ∀ q, Pair p q → 416 * Ex q f ≤ 311 * Ex p f) := exact5
#print axioms exact5
#print axioms exactRat
end Exact
