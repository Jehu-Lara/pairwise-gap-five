import Mathlib

/-!
# The pairwise independent correlation gap: definitions

These are the only definitions needed to read the theorems of this project. They use the standard
vocabulary of Mathlib: `ℝ`, `Finset`, `∑`, `Monotone`, `sSup`.
-/

open Finset

namespace CorrelationGap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `P` is a probability law on the subsets of the finite set `ι`. -/
structure IsLaw (P : Finset ι → ℝ) : Prop where
  nonneg : ∀ S, 0 ≤ P S
  total : ∑ S, P S = 1

/-- The expectation of `f` under `P`. -/
def expect (P f : Finset ι → ℝ) : ℝ := ∑ S, P S * f S

/-- The probability, under `P`, that the random set contains `i`. -/
def marginal (P : Finset ι → ℝ) (i : ι) : ℝ := ∑ S with i ∈ S, P S

/-- Under `P` the events `i ∈ S` are pairwise independent. -/
def PairwiseIndep (P : Finset ι → ℝ) : Prop :=
  ∀ i j, i ≠ j → ∑ S with i ∈ S ∧ j ∈ S, P S = marginal P i * marginal P j

/-- `f` is nonnegative, monotone and submodular. -/
structure Admissible (f : Finset ι → ℝ) : Prop where
  nonneg : ∀ S, 0 ≤ f S
  mono : Monotone f
  submod : ∀ S T, f (S ∪ T) + f (S ∩ T) ≤ f S + f T

/-- `f⁺(x)`: the largest expectation of `f` over all laws with marginals `x`. -/
noncomputable def concaveClosure (f : Finset ι → ℝ) (x : ι → ℝ) : ℝ :=
  sSup {v | ∃ P, IsLaw P ∧ marginal P = x ∧ expect P f = v}

/-- `f⁺⁺(x)`: the largest expectation of `f` over the pairwise independent laws with marginals `x`. -/
noncomputable def pairwiseClosure (f : Finset ι → ℝ) (x : ι → ℝ) : ℝ :=
  sSup {v | ∃ P, IsLaw P ∧ PairwiseIndep P ∧ marginal P = x ∧ expect P f = v}

/-- All ratios `f⁺(x) / f⁺⁺(x)` with a positive denominator. -/
def ratios (ι : Type*) [Fintype ι] [DecidableEq ι] : Set ℝ :=
  {r | ∃ (f : Finset ι → ℝ) (x : ι → ℝ), Admissible f ∧ (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧
    0 < pairwiseClosure f x ∧ r = concaveClosure f x / pairwiseClosure f x}

/-! ### First properties -/

theorem expect_le {P f : Finset ι → ℝ} (hP : IsLaw P) (hf : Admissible f) : expect P f ≤ f univ := by
  calc expect P f ≤ ∑ S, P S * f univ :=
        sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hf.mono (subset_univ S)) (hP.nonneg S)
    _ = f univ := by rw [← sum_mul, hP.total, one_mul]

theorem marginal_mem {P : Finset ι → ℝ} (hP : IsLaw P) (i : ι) : marginal P i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sum_nonneg fun S _ => hP.nonneg S,
    hP.total ▸ sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S _ _ => hP.nonneg S⟩

theorem le_concave {P f : Finset ι → ℝ} (hP : IsLaw P) (hf : Admissible f) :
    expect P f ≤ concaveClosure f (marginal P) :=
  le_csSup ⟨f univ, by rintro _ ⟨P', h, _, rfl⟩; exact expect_le h hf⟩ ⟨P, hP, rfl, rfl⟩

theorem le_pairwise {Q f : Finset ι → ℝ} (hQ : IsLaw Q) (hi : PairwiseIndep Q) (hf : Admissible f) :
    expect Q f ≤ pairwiseClosure f (marginal Q) :=
  le_csSup ⟨f univ, by rintro _ ⟨P', h, _, _, rfl⟩; exact expect_le h hf⟩ ⟨Q, hQ, hi, rfl, rfl⟩

end CorrelationGap
