import Defs
import Exact

/-!
# The pairwise independent correlation gap for five elements

This file states the main result with the standard vocabulary of Mathlib (`ℝ`, `Finset (Fin n)`,
`∑`, `Monotone`, `sSup`, `IsGreatest`) and derives it from `Exact.exact5`, which is proved with
`Init` only and encodes the subsets of a five-element set as the numbers `0, …, 31`.

To know what has been proved, read the definitions in `Defs.lean` and the statements of
`simultaneous` and `gap_five` below.
-/

open Finset

namespace CorrelationGap

/-! ### Translation between finite sets and bit masks -/
section Translation

/-- the subset encoded by a mask -/
def dec (m : Fin 32) : Finset (Fin 5) := univ.filter fun i => m.val.testBit i.val = true
/-- the mask of a subset -/
def enc (S : Finset (Fin 5)) : Fin 32 := Fin.ofNat 32 (∑ i ∈ S, 2 ^ i.val)

theorem dec_enc : ∀ S, dec (enc S) = S := by decide +kernel
theorem enc_dec : ∀ m, enc (dec m) = m := by decide +kernel
def eqv : Fin 32 ≃ Finset (Fin 5) := ⟨dec, enc, enc_dec, dec_enc⟩
theorem mem_dec (i : Fin 5) (m : Fin 32) : i ∈ dec m ↔ m.val.testBit i.val = true := by simp [dec]
theorem dec_or : ∀ s t : Fin 32, dec (s ||| t) = dec s ∪ dec t := by decide +kernel
theorem dec_and : ∀ s t : Fin 32, dec (s &&& t) = dec s ∩ dec t := by decide +kernel
theorem dec_zero : dec 0 = ∅ := by decide +kernel

theorem Ex_sum (p f : Fin 32 → ℝ) : Final.Ex p f = ∑ s, p s * f s := by
  rw [Fin.sum_univ_def]; rfl

theorem Ex_expect (P f : Finset (Fin 5) → ℝ) :
    Final.Ex (fun s => P (dec s)) (fun s => f (dec s)) = expect P f := by
  rw [Ex_sum]; exact Equiv.sum_comp eqv fun S => P S * f S

theorem Y_val (i : Fin 5) (s : Fin 32) : Final.Y (R := ℝ) i s = if i ∈ dec s then (1 : ℝ) else 0 := by
  simp only [Final.Y, mem_dec]

theorem Ex_marginal (P : Finset (Fin 5) → ℝ) (i : Fin 5) :
    Final.Ex (fun s => P (dec s)) (Final.Y i) = marginal P i := by
  have : (Final.Y (R := ℝ) i) = fun s => (fun S : Finset (Fin 5) => if i ∈ S then (1 : ℝ) else 0) (dec s) :=
    funext (Y_val i)
  rw [this]
  refine (Ex_expect P fun S => if i ∈ S then (1 : ℝ) else 0).trans ?_
  rw [expect, marginal, sum_filter]
  exact sum_congr rfl fun S _ => by split <;> simp

theorem Ex_pair (P : Finset (Fin 5) → ℝ) (i j : Fin 5) :
    Final.Ex (fun s => P (dec s)) (fun s => Final.Y i s * Final.Y j s) = ∑ S with i ∈ S ∧ j ∈ S, P S := by
  have : (fun s => Final.Y (R := ℝ) i s * Final.Y j s) =
      fun s => (fun S : Finset (Fin 5) => if i ∈ S ∧ j ∈ S then (1 : ℝ) else 0) (dec s) := by
    funext s; rw [Y_val, Y_val]; by_cases a : i ∈ dec s <;> by_cases b : j ∈ dec s <;> simp [a, b]
  rw [this]
  refine (Ex_expect P fun S => if i ∈ S ∧ j ∈ S then (1 : ℝ) else 0).trans ?_
  rw [expect, sum_filter]
  exact sum_congr rfl fun S _ => by split <;> simp

theorem law_iff (P : Finset (Fin 5) → ℝ) : Final.Law (fun s => P (dec s)) ↔ IsLaw P := by
  have e : Final.Ex (fun s => P (dec s)) (fun _ => (1 : ℝ)) = ∑ S, P S := by
    have := Ex_expect P (fun _ => 1); rw [this]; simp [expect]
  constructor
  · intro h
    exact ⟨fun S => by have := h.pos (enc S); simpa [dec_enc] using this, by rw [← e]; exact h.tot⟩
  · intro h
    exact ⟨fun s => h.nonneg _, by have := h.total; rw [← e] at this; exact this⟩

theorem adm_iff (f : Finset (Fin 5) → ℝ) : Final.MS (fun s => f (dec s)) ↔ Admissible f := by
  constructor
  · intro h
    have mono : Monotone f := by
      intro S T st
      have k : enc S &&& enc T = enc S := by
        have : dec (enc S &&& enc T) = dec (enc S) := by
          rw [dec_and, dec_enc, dec_enc]; exact inter_eq_left.mpr st
        exact eqv.injective this
      have := h.mono _ _ k; simpa [dec_enc] using this
    have z : 0 ≤ f ∅ := by have := h.zero; simpa [dec_zero] using this
    refine ⟨fun S => z.trans (mono (empty_subset S)), mono, fun S T => ?_⟩
    have := h.sub (enc S) (enc T)
    simpa [dec_or, dec_and, dec_enc] using this
  · intro h
    refine ⟨h.nonneg _, fun s t k => h.mono ?_, fun s t => ?_⟩
    · have := congrArg dec k; rw [dec_and] at this; exact inter_eq_left.mp this
    · have := h.submod (dec s) (dec t); simpa [dec_or, dec_and] using this

end Translation

/-- **Simultaneous comparison.** Every law `P` on the subsets of a five-element set can be replaced by a
pairwise independent law `Q` with the same marginals that keeps at least the fraction `311/416` of the
expectation of every nonnegative monotone submodular function at once. -/
theorem simultaneous (P : Finset (Fin 5) → ℝ) (hP : IsLaw P) :
    ∃ Q, IsLaw Q ∧ PairwiseIndep Q ∧ marginal Q = marginal P ∧
      ∀ f, Admissible f → 311 * expect P f ≤ 416 * expect Q f := by
  obtain ⟨q, ⟨a, b, c⟩, d⟩ := (Exact.exact5 (R := ℝ)).1 _ ((law_iff P).mpr hP)
  let Q : Finset (Fin 5) → ℝ := fun S => q (enc S)
  have hq : (fun s => Q (dec s)) = q := by funext s; simp [Q, enc_dec]
  rw [← hq] at a b c d
  have m : marginal Q = marginal P := by
    funext i; rw [← Ex_marginal, ← Ex_marginal]; exact b i
  refine ⟨Q, (law_iff Q).mp a, ?_, m, ?_⟩
  · intro i j ij
    rw [← Ex_pair, ← Ex_marginal, ← Ex_marginal]; exact c i j ij
  · intro f hf
    have := d _ ((adm_iff f).mpr hf)
    rw [Ex_expect, Ex_expect] at this; exact this

/-- the upper bound at every marginal vector of a law -/
theorem upper {f : Finset (Fin 5) → ℝ} (hf : Admissible f) {P₀ : Finset (Fin 5) → ℝ} (h₀ : IsLaw P₀) :
    311 * concaveClosure f (marginal P₀) ≤ 416 * pairwiseClosure f (marginal P₀) := by
  have : concaveClosure f (marginal P₀) ≤ 416 / 311 * pairwiseClosure f (marginal P₀) := by
    refine csSup_le ⟨_, P₀, h₀, rfl, rfl⟩ ?_
    rintro _ ⟨P, hP, e, rfl⟩
    obtain ⟨Q, a, b, c, d⟩ := simultaneous P hP
    have h1 := d f hf
    have h2 := le_pairwise a b hf
    rw [c, e] at h2
    linarith
  linarith

/-- **The correlation gap for five elements.** The largest value of `f⁺(x) / f⁺⁺(x)` over all nonnegative
monotone submodular functions `f` on five elements and all `x ∈ [0,1]⁵` exists and equals `416/311`. -/
theorem gap_five : IsGreatest (ratios (Fin 5)) (416 / 311) := by
  constructor
  · obtain ⟨p, g, hp, hg, pos, low⟩ := (Exact.exact5 (R := ℝ)).2
    let P : Finset (Fin 5) → ℝ := fun S => p (enc S)
    let f : Finset (Fin 5) → ℝ := fun S => g (enc S)
    have hp' : (fun s => P (dec s)) = p := by funext s; simp [P, enc_dec]
    have hg' : (fun s => f (dec s)) = g := by funext s; simp [f, enc_dec]
    rw [← hp'] at hp pos low; rw [← hg'] at hg pos low
    have hP := (law_iff P).mp hp
    have hf := (adm_iff f).mp hg
    have ps : 0 < expect P f := by rw [Ex_expect] at pos; exact pos
    have c1 := le_concave hP hf
    have c2 := upper hf hP
    have c3 : 416 * pairwiseClosure f (marginal P) ≤ 311 * expect P f := by
      have : pairwiseClosure f (marginal P) ≤ 311 / 416 * expect P f := by
        obtain ⟨Q, a, b, c, _⟩ := simultaneous P hP
        refine csSup_le ⟨_, Q, a, b, c, rfl⟩ ?_
        rintro _ ⟨Q, hQ, hi, e, rfl⟩
        have := low (fun s => Q (dec s)) ⟨(law_iff Q).mpr hQ,
          fun i => by rw [Ex_marginal, Ex_marginal, e],
          fun i j ij => by rw [Ex_pair, Ex_marginal, Ex_marginal]; exact hi i j ij⟩
        rw [Ex_expect, Ex_expect] at this
        have t : 416 * expect Q f ≤ 311 * expect P f := this
        linarith
      linarith
    have pp : 0 < pairwiseClosure f (marginal P) := by linarith
    exact ⟨f, marginal P, hf, marginal_mem hP, pp, by rw [eq_div_iff pp.ne']; linarith⟩
  · rintro _ ⟨f, x, hf, _, pos, rfl⟩
    have ne : {v | ∃ P, IsLaw P ∧ PairwiseIndep P ∧ marginal P = x ∧ expect P f = v}.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      rw [pairwiseClosure, h, Real.sSup_empty] at pos; exact lt_irrefl _ pos
    obtain ⟨_, P, hP, _, rfl, _⟩ := ne
    rw [div_le_iff₀ pos]
    linarith [upper hf hP]

end CorrelationGap

#print axioms CorrelationGap.simultaneous
#print axioms CorrelationGap.gap_five
