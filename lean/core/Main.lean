import Tablas
import Supports
import Minimum
import Walk
open Lean Grind Check Table Walk Tablas
/-! Link from the reduced support to a support of the table, and back to the original law. -/
namespace Main
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

/-! ### Permutations of the five elements -/
def pm (n s : Nat) : Nat := Supports.perm n s
def inv (n s : Nat) : Nat := pm (iv.getD n 0) s
def ta (n i : Nat) : Nat := (tau.getD n []).getD i 0
def permOk (n : Nat) : Bool :=
  ((List.range 32).all fun s => Nat.blt (pm n s) 32 && Nat.blt (inv n s) 32 && Nat.beq (pm n (inv n s)) s &&
    Nat.beq (inv n (pm n s)) s && ((List.range 5).all fun i => (pm n s).testBit i == s.testBit (ta n i))) &&
  ((List.range 5).all fun i => Nat.blt (ta n i) 5 && (List.range 5).all fun j => Nat.beq i j || !Nat.beq (ta n i) (ta n j))
theorem perms : ((List.range 120).all permOk) = true := by decide +kernel
theorem permS {n s : Nat} (hn : n < 120) (hs : s < 32) : pm n s < 32 ∧ inv n s < 32 ∧ pm n (inv n s) = s ∧
    inv n (pm n s) = s ∧ ∀ i, i < 5 → (pm n s).testBit i = s.testBit (ta n i) := by
  have h := List.all_eq_true.mp perms n (List.mem_range.mpr hn)
  simp only [permOk, Bool.and_eq_true] at h
  have h := List.all_eq_true.mp h.1 s (List.mem_range.mpr hs)
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact ⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩
theorem permT {n i : Nat} (hn : n < 120) (hi : i < 5) : ta n i < 5 ∧ ∀ j, j < 5 → i ≠ j → ta n i ≠ ta n j := by
  have h := List.all_eq_true.mp perms n (List.mem_range.mpr hn)
  simp only [permOk, Bool.and_eq_true] at h
  have h := List.all_eq_true.mp h.2 i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, Nat.beq_eq, Bool.not_eq_true'] at h
  refine ⟨h.1, fun j hj ne e => ?_⟩
  rcases h.2 j hj with q|q
  · exact ne q
  · rw [e] at q; simp at q

/-! ### Image of a measure under a function of masks -/
def push (g : Nat → Nat) (p : Nat → R) : Nat → R := fun s => sum 32 (fun t => if s = g t then p t else 0)
theorem sum_swap (n m : Nat) (f : Nat → Nat → R) :
    sum n (fun a => sum m (fun b => f a b)) = sum m (fun b => sum n (fun a => f a b)) := by
  induction n with
  | zero => simp only [sum]; exact (sum_zero m).symm
  | succ n ih => simp only [sum, ih]; exact (sum_add m _ _).symm
theorem E_push (g : Nat → Nat) (hg : ∀ t, t < 32 → g t < 32) (p f : Nat → R) :
    E (push g p) f = E p (fun t => f (g t)) := by
  unfold E push
  have a : (sum 32 fun s => (sum 32 fun t => if s = g t then p t else 0) * f s) =
      sum 32 (fun s => sum 32 (fun t => (if s = g t then p t else 0) * f s)) := by
    apply sum_congr; intro s _
    have := sum_mul 32 (f s) (fun t => if s = g t then p t else 0)
    have b : (sum 32 fun t => (if s = g t then p t else 0) * f s) = sum 32 (fun t => f s * (if s = g t then p t else 0)) :=
      sum_congr _ _ _ (by intro t _; grind)
    rw [b, this]; grind
  rw [a, sum_swap]
  apply sum_congr; intro t ht
  exact sum_single 32 (g t) (hg t ht) (p t) f
theorem sum_nonneg (n : Nat) (f : Nat → R) (h : ∀ s, 0 ≤ f s) : 0 ≤ sum n f := by
  induction n with
  | zero => simp only [sum]; grind
  | succ n ih => have := h n; simp only [sum]; grind
theorem push_nonneg (g : Nat → Nat) (p : Nat → R) (h : ∀ s, 0 ≤ p s) (s : Nat) : 0 ≤ push g p s := by
  apply sum_nonneg; intro t; split
  · exact h t
  · grind
theorem E_congr (p f g : Nat → R) (h : ∀ s, s < 32 → f s = g s) : E p f = E p g := by
  unfold E; exact sum_congr _ _ _ (fun s hs => by rw [h s hs])

/-- admissibility stated on the 32 masks -/
structure AdmN (f : Nat → R) : Prop where
  zero : 0 ≤ f 0
  mono : ∀ s t, s < 32 → t < 32 → (∀ i, i < 5 → s.testBit i = true → t.testBit i = true) → f s ≤ f t
  sub : ∀ s t u v, s < 32 → t < 32 → u < 32 → v < 32 →
    (∀ i, i < 5 → u.testBit i = (s.testBit i || t.testBit i)) → (∀ i, i < 5 → v.testBit i = (s.testBit i && t.testBit i)) →
    f u + f v ≤ f s + f t

theorem AdmN.perm {f : Nat → R} (h : AdmN f) {n : Nat} (hn : n < 120) : AdmN (fun t => f (pm n t)) := by
  refine ⟨?_,?_,?_⟩
  · have : pm n 0 = 0 := by unfold pm Supports.perm; simp
    show 0 ≤ f (pm n 0); rw [this]; exact h.zero
  · intro s t hs ht k
    apply h.mono _ _ (permS hn hs).1 (permS hn ht).1
    intro i hi b
    rw [(permS hn hs).2.2.2.2 i hi] at b; rw [(permS hn ht).2.2.2.2 i hi]
    exact k _ (permT hn hi).1 b
  · intro s t u v hs ht hu hv k l
    apply h.sub _ _ _ _ (permS hn hs).1 (permS hn ht).1 (permS hn hu).1 (permS hn hv).1
    · intro i hi
      rw [(permS hn hs).2.2.2.2 i hi, (permS hn ht).2.2.2.2 i hi, (permS hn hu).2.2.2.2 i hi]; exact k _ (permT hn hi).1
    · intro i hi
      rw [(permS hn hs).2.2.2.2 i hi, (permS hn ht).2.2.2.2 i hi, (permS hn hv).2.2.2.2 i hi]; exact l _ (permT hn hi).1

theorem pow32 {i : Nat} (h : i < 5) : 2^i < 32 := Nat.pow_lt_pow_right (a := 2) (by omega) h
theorem AdmN.adm {f : Nat → R} (h : AdmN f) : Adm f := by
  refine ⟨h.zero,?_,?_⟩
  · intro i hi
    have a : 31 ^^^ 2^i < 32 := Nat.xor_lt_two_pow (n := 5) (by omega) (pow32 hi)
    apply h.mono _ _ a (by omega)
    intro j hj _
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases this with q|q|q|q|q <;> subst q <;> decide
  · intro i j A ij hj hA bi bj
    have oi : A ||| 2^i < 32 := Nat.or_lt_two_pow (n := 5) hA (pow32 (by omega))
    have oj : A ||| 2^j < 32 := Nat.or_lt_two_pow (n := 5) hA (pow32 hj)
    have oo : A ||| 2^i ||| 2^j < 32 := Nat.or_lt_two_pow (n := 5) oi (pow32 hj)
    have := h.sub (A ||| 2^i) (A ||| 2^j) (A ||| 2^i ||| 2^j) A oi oj oo hA (by
        intro k _; simp only [Nat.testBit_or]; cases A.testBit k <;> simp) (by
        intro k _; simp only [Nat.testBit_or, Nat.testBit_two_pow]
        cases q : A.testBit k
        · by_cases e : i = k
          · have : j ≠ k := by omega
            simp [this]
          · simp [e]
        · simp)
    grind

/-- the goal in terms of masks: the output W -/
def Out (p : Nat → R) : Prop := ∃ q : Nat → R, (∀ s, 0 ≤ q s) ∧ E q one = 1 ∧
  (∀ i, i < 5 → E q (X i) = E p (X i)) ∧
  (∀ i j, i < 5 → j < 5 → i ≠ j → E q (fun s => X i s * X j s) = E p (X i) * E p (X j)) ∧
  ∀ f, AdmN f → 311 * E p f ≤ 416 * E q f

theorem two_cancel {a b : R} (h : 2*a = 2*b) : a = b := by grind

theorem out_of_solved (bs : List Nat) (H : Solved R bs) (n : Nat) (hn : n < 120) (p : Nat → R)
    (pos : ∀ s, 0 ≤ p s) (one1 : E p one = 1)
    (supp : ∀ s, s < 32 → p s ≠ 0 → ∃ b, b ∈ bs ∧ b < 32 ∧ s = pm n b) : Out p := by
  let r := push (inv n) p
  have hi : ∀ t, t < 32 → inv n t < 32 := fun t ht => (permS hn ht).2.1
  have hp : ∀ t, t < 32 → pm n t < 32 := fun t ht => (permS hn ht).1
  have back (f : Nat → R) : E r (fun t => f (pm n t)) = E p f := by
    rw [E_push _ hi]; exact E_congr _ _ _ (fun s hs => by simp only [(permS hn hs).2.2.1])
  have r1 : E r one = 1 := by rw [E_push _ hi]; exact one1
  have b := H r (push_nonneg _ _ pos) (by
    intro t ht
    show sum 32 _ = 0
    rw [sum_congr 32 _ (fun _ => 0), sum_zero]
    intro s hs
    by_cases e : t = inv n s
    · rw [if_pos e]
      apply Classical.byContradiction
      intro ne
      obtain ⟨b,hb,b32,e'⟩ := supp s hs ne
      apply ht
      rw [e, e', (permS hn b32).2.2.2.1]; exact hb
    · rw [if_neg e])
  obtain ⟨W,w0,w1,w2,w3,w4⟩ := b
  have xr (i : Nat) (hi5 : i < 5) : E p (X i) = E r (X (ta n i)) := by
    rw [← back]; exact E_congr _ _ _ (fun s hs => by simp only [X, (permS hn hs).2.2.2.2 i hi5])
  refine ⟨push (pm n) W, push_nonneg _ _ w0, ?_, ?_, ?_, ?_⟩
  · rw [E_push _ hp]; show E W one = 1; rw [w1, r1]; grind
  · intro i hi5
    rw [E_push _ hp, xr i hi5]
    have a := w2 (ta n i) (permT hn hi5).1
    have e : E W (fun t => X i (pm n t)) = E W (X (ta n i)) :=
      E_congr _ _ _ (fun s hs => by simp only [X, (permS hn hs).2.2.2.2 i hi5])
    rw [e]; rw [r1] at a; apply two_cancel; grind
  · intro i j hi5 hj5 ne
    rw [E_push _ hp, xr i hi5, xr j hj5]
    have e : E W (fun t => X i (pm n t) * X j (pm n t)) = E W (fun t => X (ta n i) t * X (ta n j) t) :=
      E_congr _ _ _ (fun s hs => by simp only [X, (permS hn hs).2.2.2.2 i hi5, (permS hn hs).2.2.2.2 j hj5])
    rw [e]
    have d := (permT hn hi5).2 j hj5 ne
    rcases Nat.lt_or_gt_of_ne d with q|q
    · have a := w3 _ _ q (permT hn hj5).1
      apply two_cancel; grind
    · have a := w3 _ _ q (permT hn hi5).1
      have c : E W (fun t => X (ta n i) t * X (ta n j) t) = E W (fun t => X (ta n j) t * X (ta n i) t) :=
        E_congr _ _ _ (fun s _ => by grind)
      rw [c]; apply two_cancel; grind
  · intro f hf
    have a := w4 _ (hf.perm hn).adm
    rw [back, r1] at a
    rw [E_push _ hp]; grind
#print axioms out_of_solved
end Main
