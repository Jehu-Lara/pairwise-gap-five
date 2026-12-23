import Defs

/-!
# Coverage by three blocks

The elements are `u r` (`r : Fin k`), `v s` (`s : Fin l`) and `w`. The function `cover k l` counts the
pairs `(r, s)` for which the given set meets `{u r, v s, w}`.
-/

open Finset

namespace CorrelationGap

/-- the ground set: `k + l + 1` elements in three blocks -/
abbrev Three (k l : ℕ) := (Fin k ⊕ Fin l) ⊕ Unit

variable {k l : ℕ}

def u (r : Fin k) : Three k l := .inl (.inl r)
def v (s : Fin l) : Three k l := .inl (.inr s)
def w : Three k l := .inr ()

/-- the number of pairs `(r, s)` such that `S` meets `{u r, v s, w}` -/
def cover (k l : ℕ) (S : Finset (Three k l)) : ℝ :=
  ∑ r : Fin k, ∑ s : Fin l, if u r ∈ S ∨ v s ∈ S ∨ w ∈ S then 1 else 0

/-- marginals `α` on the first block, `β` on the second, `γ` on the last element -/
def blockMarginals (α β γ : ℝ) : Three k l → ℝ
  | .inl (.inl _) => α
  | .inl (.inr _) => β
  | .inr _ => γ

/-- the quantity `V i j` of the paper -/
noncomputable def V (k l : ℕ) (i j : ℤ) (α β γ : ℝ) : ℝ :=
  (j * (j + 1) / 2 + k * (k - 1) / 2 * α ^ 2 + l * (l - 1) / 2 * β ^ 2 - k * l * α * β
    + (2 * l - j) * k * α + (2 * k - j) * l * β
    + γ * (2 * k * l + i * (i + 1) / 2 - j * (j + 1) / 2 - (2 * l + i - j) * k * α
      - (2 * k - i - j - 1) * l * β)) / 2

theorem cover_admissible : Admissible (cover k l) := by
  have key (a b c : Three k l) : Admissible fun S : Finset (Three k l) =>
      if a ∈ S ∨ b ∈ S ∨ c ∈ S then (1 : ℝ) else 0 := by
    refine ⟨fun S => by split <;> norm_num, fun S T h => ?_, fun S T => ?_⟩
    · dsimp only
      by_cases p : a ∈ S ∨ b ∈ S ∨ c ∈ S
      · have q : a ∈ T ∨ b ∈ T ∨ c ∈ T := p.imp (@h _) (Or.imp (@h _) (@h _))
        rw [if_pos p, if_pos q]
      · rw [if_neg p]; split <;> norm_num
    · dsimp only
      simp only [mem_union, mem_inter]
      by_cases a1 : a ∈ S <;> by_cases a2 : a ∈ T <;> by_cases b1 : b ∈ S <;> by_cases b2 : b ∈ T <;>
        by_cases c1 : c ∈ S <;> by_cases c2 : c ∈ T <;> simp [a1, a2, b1, b2, c1, c2]
  refine ⟨fun S => sum_nonneg fun r _ => sum_nonneg fun s _ => (key (u r) (v s) w).nonneg S,
    fun S T h => sum_le_sum fun r _ => sum_le_sum fun s _ => (key (u r) (v s) w).mono h, fun S T => ?_⟩
  simp only [cover, ← sum_add_distrib]
  exact sum_le_sum fun r _ => sum_le_sum fun s _ => (key (u r) (v s) w).submod S T

/-- indicator of an element -/
def ind {ι : Type*} [DecidableEq ι] (a : ι) (S : Finset ι) : ℝ := if a ∈ S then 1 else 0

theorem ind_sq {ι : Type*} [DecidableEq ι] (a : ι) (S : Finset ι) : ind a S * ind a S = ind a S := by
  unfold ind; split <;> simp

theorem cover_eq (S : Finset (Three k l)) :
    cover k l S = k * l - (1 - ind w S) * (k - ∑ r, ind (u r) S) * (l - ∑ s, ind (v s) S) := by
  have e (r : Fin k) (s : Fin l) : (if u r ∈ S ∨ v s ∈ S ∨ w ∈ S then (1 : ℝ) else 0) =
      1 - (1 - ind w S) * ((1 - ind (u r) S) * (1 - ind (v s) S)) := by
    unfold ind
    by_cases a : (u r : Three k l) ∈ S <;> by_cases b : (v s : Three k l) ∈ S <;>
      by_cases c : (w : Three k l) ∈ S <;> simp [a, b, c]
  have ku : (∑ r : Fin k, (1 - ind (u r : Three k l) S)) = k - ∑ r, ind (u r) S := by
    rw [sum_sub_distrib]; simp
  have lv : (∑ s : Fin l, (1 - ind (v s : Three k l) S)) = l - ∑ s, ind (v s) S := by
    rw [sum_sub_distrib]; simp
  simp only [cover, e, sum_sub_distrib, ← mul_sum]
  rw [← ku, ← lv]
  simp only [← sum_mul]
  simp; ring

section Expectation
set_option linter.unusedSectionVars false
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Finset ι → ℝ}

theorem expect_add (f g : Finset ι → ℝ) : expect P (fun S => f S + g S) = expect P f + expect P g := by
  simp [expect, mul_add, sum_add_distrib]
theorem expect_mul (c : ℝ) (f : Finset ι → ℝ) : expect P (fun S => c * f S) = c * expect P f := by
  simp only [expect, mul_sum]; exact sum_congr rfl fun S _ => by ring
theorem expect_const (h : IsLaw P) (c : ℝ) : expect P (fun _ => c) = c := by
  simp only [expect, ← sum_mul, h.total, one_mul]
theorem expect_sum {κ : Type*} (t : Finset κ) (f : κ → Finset ι → ℝ) :
    expect P (fun S => ∑ a ∈ t, f a S) = ∑ a ∈ t, expect P (f a) := by
  simp only [expect, mul_sum]; exact sum_comm
theorem expect_mono (h : IsLaw P) {f g : Finset ι → ℝ} (fg : ∀ S, f S ≤ g S) : expect P f ≤ expect P g :=
  sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (fg S) (h.nonneg S)
theorem expect_ind (a : ι) : expect P (ind a) = marginal P a := by
  rw [expect, marginal, sum_filter]; exact sum_congr rfl fun S _ => by unfold ind; split <;> simp
theorem expect_pair (h : PairwiseIndep P) {a b : ι} (ab : a ≠ b) :
    expect P (fun S => ind a S * ind b S) = marginal P a * marginal P b := by
  rw [← h a b ab, expect, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  unfold ind; by_cases x : a ∈ S <;> by_cases y : b ∈ S <;> simp [x, y]

/-- second moment of a sum over two disjoint injective families -/
theorem expect_cross (h : PairwiseIndep P) {κ μ : Type*} [Fintype κ] [Fintype μ] (g : κ → ι) (g' : μ → ι)
    (d : ∀ a b, g a ≠ g' b) : expect P (fun S => (∑ a, ind (g a) S) * ∑ b, ind (g' b) S) =
      (∑ a, marginal P (g a)) * ∑ b, marginal P (g' b) := by
  simp only [sum_mul_sum, expect_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => expect_pair h (d a b)

theorem expect_square (h : PairwiseIndep P) {m : ℕ} (g : Fin m → ι) (inj : Function.Injective g) (x : ℝ)
    (hx : ∀ a, marginal P (g a) = x) :
    expect P (fun S => (∑ a, ind (g a) S) * ∑ a, ind (g a) S) = m * x + m * (m - 1) * x ^ 2 := by
  simp only [sum_mul_sum, expect_sum]
  have e (a b : Fin m) : expect P (fun S => ind (g a) S * ind (g b) S) = x ^ 2 + if a = b then x - x ^ 2 else 0 := by
    by_cases ab : a = b
    · subst ab; simp only [ind_sq, if_true]
      rw [show (fun S => ind (g a) S) = ind (g a) from rfl, expect_ind, hx]; ring
    · rw [expect_pair h (fun e => ab (inj e)), hx, hx, if_neg ab]; ring
  simp only [e, sum_add_distrib, sum_ite_eq, mem_univ, if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring
end Expectation

theorem consecutive (z : ℤ) : (0 : ℝ) ≤ z * (z - 1) := by
  have : 0 ≤ z * (z - 1) := by
    rcases le_or_gt z 0 with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
    · exact mul_nonneg h.le (by omega)
  exact_mod_cast this

theorem ind_sum_int {ι : Type*} [DecidableEq ι] {m : ℕ} (g : Fin m → ι) (S : Finset ι) :
    ∃ z : ℤ, (∑ a, ind (g a) S) = z := by
  refine ⟨∑ a, if g a ∈ S then 1 else 0, ?_⟩
  push_cast; exact sum_congr rfl fun a _ => by unfold ind; split <;> simp

/-- **Upper bound for pairwise independent laws** (the main part of Theorem 3). -/
theorem cover_le {α β γ : ℝ} (i j : ℤ) {P : Finset (Three k l) → ℝ} (hP : IsLaw P) (hi : PairwiseIndep P)
    (hm : marginal P = blockMarginals α β γ) : expect P (cover k l) ≤ V k l i j α β γ := by
  let A : Finset (Three k l) → ℝ := fun S => ∑ r, ind (u r) S
  let B : Finset (Three k l) → ℝ := fun S => ∑ s, ind (v s) S
  let b : Finset (Three k l) → ℝ := ind w
  have mu (r : Fin k) : marginal P (u r) = α := by rw [hm]; rfl
  have mv (s : Fin l) : marginal P (v s) = β := by rw [hm]; rfl
  have mw : marginal P w = γ := by rw [hm]; rfl
  have eA : expect P A = k * α := by
    simp only [A, expect_sum]; simp [show ∀ r : Fin k, expect P (fun S => ind (u r) S) = α from
      fun r => (expect_ind _).trans (mu r)]
  have eB : expect P B = l * β := by
    simp only [B, expect_sum]; simp [show ∀ s : Fin l, expect P (fun S => ind (v s) S) = β from
      fun s => (expect_ind _).trans (mv s)]
  have eb : expect P b = γ := (expect_ind _).trans mw
  have eAA : expect P (fun S => A S * A S) = k * α + k * (k - 1) * α ^ 2 :=
    expect_square hi u (fun a b h => by simpa [u] using h) α mu
  have eBB : expect P (fun S => B S * B S) = l * β + l * (l - 1) * β ^ 2 :=
    expect_square hi v (fun a b h => by simpa [v] using h) β mv
  have eAB : expect P (fun S => A S * B S) = k * α * (l * β) := by
    rw [expect_cross hi u v (fun a b => by simp [u, v])]; simp [mu, mv]
  have ebA : expect P (fun S => b S * A S) = γ * (k * α) := by
    have := expect_cross hi (fun _ : Fin 1 => (w : Three k l)) u (fun a b => by simp [u, w])
    simpa [mu, mw, A, b] using this
  have ebB : expect P (fun S => b S * B S) = γ * (l * β) := by
    have := expect_cross hi (fun _ : Fin 1 => (w : Three k l)) v (fun a b => by simp [v, w])
    simpa [mv, mw, B, b] using this
  -- the quadratic majorant
  let H : Finset (Three k l) → ℝ := fun S =>
    (j * (j + 1) / 2 : ℝ) + ((2 * l - j - 1 / 2 : ℝ) * A S + ((2 * k - j - 1 / 2 : ℝ) * B S +
      ((1 / 2 : ℝ) * (A S * A S) + ((1 / 2 : ℝ) * (B S * B S) + ((-1 : ℝ) * (A S * B S) +
        ((2 * k * l + i * (i + 1) / 2 - j * (j + 1) / 2 : ℝ) * b S +
          ((j - i - 2 * l : ℝ) * (b S * A S) + (j + i + 1 - 2 * k : ℝ) * (b S * B S))))))))
  have maj (S : Finset (Three k l)) : 2 * cover k l S ≤ H S := by
    obtain ⟨x, hx⟩ := ind_sum_int (u : Fin k → Three k l) S
    obtain ⟨y, hy⟩ := ind_sum_int (v : Fin l → Three k l) S
    rw [cover_eq]
    have hA : A S = x := hx
    have hB : B S = y := hy
    simp only [H, hA, hB, hx, hy]
    by_cases c : (w : Three k l) ∈ S
    · have : b S = 1 := by simp [b, ind, c]
      have t := consecutive (x - y - i)
      push_cast at t
      rw [show ind w S = 1 from this, this]; nlinarith
    · have : b S = 0 := by simp [b, ind, c]
      have t := consecutive (x + y - j)
      push_cast at t
      rw [show ind w S = 0 from this, this]; nlinarith
  have eH : expect P H = 2 * V k l i j α β γ := by
    simp only [H, expect_add, expect_mul, expect_const hP]
    rw [show expect P (fun S => A S) = _ from eA, show expect P (fun S => B S) = _ from eB,
      show expect P (fun S => b S) = _ from eb, eAA, eBB, eAB, ebA, ebB]
    unfold V; ring
  have := expect_mono hP maj
  rw [expect_mul, eH] at this
  linarith

/-- the law that selects exactly one whole block -/
noncomputable def blockLaw (k l : ℕ) (α β γ : ℝ) (S : Finset (Three k l)) : ℝ :=
  (if S = univ.image u then α else 0) + (if S = univ.image v then β else 0) + (if S = {w} then γ else 0)

theorem blockLaw_sum {α β γ : ℝ} (f : Finset (Three k l) → ℝ) :
    ∑ S, blockLaw k l α β γ S * f S = α * f (univ.image u) + β * f (univ.image v) + γ * f {w} := by
  simp [blockLaw, add_mul, sum_add_distrib, ite_mul]

theorem blockLaw_law {α β γ : ℝ} (a : 0 ≤ α) (b : 0 ≤ β) (c : 0 ≤ γ) (h : α + β + γ = 1) :
    IsLaw (blockLaw k l α β γ) := by
  refine ⟨fun S => ?_, ?_⟩
  · unfold blockLaw; split_ifs <;> linarith
  · have := blockLaw_sum (k := k) (l := l) (α := α) (β := β) (γ := γ) (fun _ => 1)
    simpa [h] using this

theorem blockLaw_marginal {α β γ : ℝ} : marginal (blockLaw k l α β γ) = blockMarginals α β γ := by
  funext a
  rw [← expect_ind, expect, blockLaw_sum]
  rcases a with (r | s) | t <;> simp [ind, blockMarginals, u, v, w]

theorem blockLaw_cover {α β γ : ℝ} (h : α + β + γ = 1) :
    expect (blockLaw k l α β γ) (cover k l) = k * l := by
  rw [expect, blockLaw_sum]
  have a : cover k l (univ.image u) = k * l := by simp [cover, u]
  have b : cover k l (univ.image v) = k * l := by simp [cover, v]
  have c : cover k l {w} = k * l := by simp [cover, w]
  rw [a, b, c, ← add_mul, ← add_mul, h, one_mul]

theorem cover_univ_le (S : Finset (Three k l)) : cover k l S ≤ k * l := by
  calc cover k l S ≤ ∑ _r : Fin k, ∑ _s : Fin l, (1 : ℝ) :=
        sum_le_sum fun r _ => sum_le_sum fun s _ => by split <;> norm_num
    _ = k * l := by simp

/-! ### The product law -/

/-- the law under which the elements are chosen independently with probabilities `x` -/
noncomputable def productLaw {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (S : Finset ι) : ℝ :=
  (∏ i ∈ S, x i) * ∏ i ∈ univ \ S, (1 - x i)

theorem productLaw_moment {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (T : Finset ι) :
    ∑ S with T ⊆ S, productLaw x S = ∏ i ∈ T, x i := by
  have h := prod_add (fun i => x i) (fun i => if i ∈ T then 0 else 1 - x i) (univ : Finset ι)
  have l : ∏ i, (x i + if i ∈ T then 0 else 1 - x i) = ∏ i ∈ T, x i := by
    rw [← prod_subset (subset_univ T)]
    · exact prod_congr rfl fun i hi => by simp [hi]
    · intro i _ hi; simp [hi]
  rw [l, powerset_univ] at h
  rw [h, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  by_cases c : T ⊆ S
  · rw [if_pos c, productLaw]
    congr 1
    exact prod_congr rfl fun i hi => by
      have : i ∉ T := fun k => (mem_sdiff.mp hi).2 (c k)
      simp [this]
  · rw [if_neg c]
    obtain ⟨a, aT, aS⟩ := not_subset.mp c
    have : ∏ i ∈ univ \ S, (if i ∈ T then 0 else 1 - x i) = 0 :=
      prod_eq_zero (mem_sdiff.mpr ⟨mem_univ a, aS⟩) (by simp [aT])
    rw [this, mul_zero]

theorem productLaw_spec {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    IsLaw (productLaw x) ∧ PairwiseIndep (productLaw x) ∧ marginal (productLaw x) = x := by
  have m (i : ι) : marginal (productLaw x) i = x i := by
    have := productLaw_moment x {i}; simpa [marginal, singleton_subset_iff] using this
  refine ⟨⟨fun S => mul_nonneg (prod_nonneg fun i _ => (hx i).1) (prod_nonneg fun i _ => by linarith [(hx i).2]), ?_⟩,
    fun i j ij => ?_, funext m⟩
  · have := productLaw_moment x ∅; simpa using this
  · have := productLaw_moment x {i, j}
    rw [prod_pair ij] at this
    rw [m, m, ← this]
    exact sum_congr (by ext S; simp [insert_subset_iff]) fun _ _ => rfl

/-! ### Theorem 3 and Corollary 4 -/

theorem blockMarginals_mem {α β γ : ℝ} (a : 0 ≤ α) (b : 0 ≤ β) (c : 0 ≤ γ) (h : α + β + γ = 1) :
    ∀ i : Three k l, blockMarginals α β γ i ∈ Set.Icc (0 : ℝ) 1 := by
  rintro ((r | s) | t) <;> constructor <;> simp only [blockMarginals] <;> linarith

/-- **Theorem 3.** `f⁺(x) = k l` and `f⁺⁺(x) ≤ V i j`, for all integers `i`, `j`. -/
theorem three_blocks {α β γ : ℝ} (a : 0 ≤ α) (b : 0 ≤ β) (c : 0 ≤ γ) (h : α + β + γ = 1) (i j : ℤ) :
    concaveClosure (cover k l) (blockMarginals α β γ) = k * l ∧
    pairwiseClosure (cover k l) (blockMarginals α β γ) ≤ V k l i j α β γ := by
  constructor
  · apply le_antisymm
    · refine csSup_le ⟨_, _, blockLaw_law a b c h, blockLaw_marginal, rfl⟩ ?_
      rintro _ ⟨P, hP, _, rfl⟩
      calc expect P (cover k l) ≤ expect P (fun _ => (k * l : ℝ)) := expect_mono hP cover_univ_le
        _ = k * l := expect_const hP _
    · have := le_concave (blockLaw_law (k := k) (l := l) a b c h) cover_admissible
      rwa [blockLaw_cover h, blockLaw_marginal] at this
  · obtain ⟨p, q, r⟩ := productLaw_spec (blockMarginals_mem (k := k) (l := l) a b c h)
    refine csSup_le ⟨_, _, p, q, r, rfl⟩ ?_
    rintro _ ⟨P, hP, hi, hm, rfl⟩
    exact cover_le i j hP hi hm

/-- the value of `V` used for Corollary 4 -/
theorem V_third (m : ℕ) : V (3 * m) (3 * m) (-1) (2 * m) (1 / 3) (1 / 3) (1 / 3) = (19 * m ^ 2 + m) / 3 := by
  unfold V; push_cast; ring

theorem card_three (k l : ℕ) : Fintype.card (Three k l) = k + l + 1 := by simp

/-- **Corollary 4.** On `6 m + 1` elements some gap is at least `27 m / (19 m + 1)`. -/
theorem corollary_four (m : ℕ) (hm : 1 ≤ m) :
    Fintype.card (Three (3 * m) (3 * m)) = 6 * m + 1 ∧
    ∃ r ∈ ratios (Three (3 * m) (3 * m)), 27 * (m : ℝ) / (19 * m + 1) ≤ r := by
  refine ⟨by rw [card_three]; ring, ?_⟩
  have mp : (1 : ℝ) ≤ m := by exact_mod_cast hm
  let x : Three (3 * m) (3 * m) → ℝ := blockMarginals (1 / 3) (1 / 3) (1 / 3)
  have hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 :=
    blockMarginals_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨p1, p2, p3⟩ := productLaw_spec hx
  obtain ⟨t1, t3⟩ := three_blocks (k := 3 * m) (l := 3 * m) (α := 1 / 3) (β := 1 / 3) (γ := 1 / 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (-1) (2 * m)
  rw [V_third] at t3
  have pos : 0 < pairwiseClosure (cover (3 * m) (3 * m)) x := by
    have a := le_pairwise p1 p2 (cover_admissible (k := 3 * m) (l := 3 * m))
    rw [p3] at a
    have b : ((3 * m : ℕ) : ℝ) * (3 * m : ℕ) * (1 / 3) ≤ expect (productLaw x) (cover (3 * m) (3 * m)) := by
      have e : expect (productLaw x) (fun S => ((3 * m : ℕ) : ℝ) * (3 * m : ℕ) * ind w S) =
          ((3 * m : ℕ) : ℝ) * (3 * m : ℕ) * (1 / 3) := by
        rw [expect_mul, show expect (productLaw x) (fun S => ind w S) = _ from expect_ind w, p3]; rfl
      rw [← e]
      refine expect_mono p1 fun S => ?_
      by_cases c : (w : Three (3 * m) (3 * m)) ∈ S
      · simp [ind, cover, c]
      · simp only [ind, if_neg c, mul_zero]; exact (cover_admissible (k := 3 * m) (l := 3 * m)).nonneg S
    have d : 0 < ((3 * m : ℕ) : ℝ) * (3 * m : ℕ) * (1 / 3) := by push_cast; positivity
    linarith
  refine ⟨_, ⟨cover (3 * m) (3 * m), x, cover_admissible, hx, pos, rfl⟩, ?_⟩
  rw [show concaveClosure (cover (3 * m) (3 * m)) x = _ from t1, div_le_div_iff₀ (by positivity) pos]
  have q : (0 : ℝ) ≤ 27 * m := by positivity
  have := mul_le_mul_of_nonneg_left t3 q
  push_cast
  calc 27 * (m : ℝ) * pairwiseClosure (cover (3 * m) (3 * m)) x ≤ 27 * m * ((19 * (m : ℝ) ^ 2 + m) / 3) := this
    _ = 3 * m * (3 * m) * (19 * m + 1) := by ring

end CorrelationGap

#print axioms CorrelationGap.three_blocks
#print axioms CorrelationGap.corollary_four
