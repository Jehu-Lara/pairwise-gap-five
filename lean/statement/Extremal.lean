import GapFive
import Equal

/-!
# The case of equality for five elements

`gap_five` says that the largest value of `f⁺(x) / f⁺⁺(x)` is `416/311`. This file determines all pairs
`(f, x)` where the value is attained. The four theorems to read are `equality`, `extremal`, `extremal_law`
and the values in `f₀`, `P₀`, `x₀`. They are derived from `Equal.equality`, which is proved with `Init` only.
-/

open Finset

namespace CorrelationGap

/-- the four triples `{w, uᵣ, vₛ}` with `w = 0`, `u = {1, 4}` and `v = {2, 3}` -/
def triples : Finset (Finset (Fin 5)) := {{0, 1, 2}, {0, 1, 3}, {0, 4, 2}, {0, 4, 3}}
/-- the coverage function: the number of triples that meet `S` -/
def f₀ (S : Finset (Fin 5)) : ℝ := ((triples.filter fun T => (S ∩ T).Nonempty).card : ℕ)
/-- the extremal law: it selects one of the blocks `{0}`, `{2, 3}`, `{1, 4}` -/
noncomputable def P₀ (S : Finset (Fin 5)) : ℝ :=
  if S = {0} then 9 / 26 else if S = {2, 3} then 10 / 26 else if S = {1, 4} then 7 / 26 else 0
/-- its marginals -/
noncomputable def x₀ : Fin 5 → ℝ := ![9 / 26, 7 / 26, 10 / 26, 10 / 26, 7 / 26]
/-- the image of a set under a permutation -/
def relabel (σ : Equiv.Perm (Fin 5)) (S : Finset (Fin 5)) : Finset (Fin 5) := S.map σ.toEmbedding

/-! ### Permutations: the index `n < 120` of the core and `Equiv.Perm` -/
section Translation

theorem index_of_perm : ∀ σ : Equiv.Perm (Fin 5), ∃ n : Fin 120, ∀ i, Main.ta n.val i.val = (σ i).val := by decide +kernel
theorem perm_of_index {n : ℕ} (hn : n < 120) : ∃ σ : Equiv.Perm (Fin 5), ∀ i, Main.ta n i.val = (σ i).val := by
  let g : Fin 5 → Fin 5 := fun i => ⟨Main.ta n i.val, (Main.permT hn i.isLt).1⟩
  have inj : Function.Injective g := by
    intro i j e
    by_contra ne
    exact (Main.permT hn i.isLt).2 j.val j.isLt (fun q => ne (Fin.ext q)) (congrArg Fin.val e)
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj), fun i => rfl⟩

theorem dec_inv {n : ℕ} (hn : n < 120) {σ : Equiv.Perm (Fin 5)} (h : ∀ i, Main.ta n i.val = (σ i).val) (s : Fin 32) :
    dec ⟨Main.inv n s.val, (Main.permS hn s.isLt).2.1⟩ = relabel σ (dec s) := by
  ext j
  obtain ⟨i, rfl⟩ := σ.surjective j
  have k := (Main.permS hn (Main.permS hn s.isLt).2.1).2.2.2.2 i.val i.isLt
  rw [(Main.permS hn s.isLt).2.2.1, h] at k
  rw [mem_dec]
  simp only [relabel, mem_map_equiv, Equiv.symm_apply_apply, mem_dec]
  rw [k]

theorem g_card : ∀ s : Fin 32, Face.g s.val = (triples.filter fun T => (dec s ∩ T).Nonempty).card := by decide +kernel
theorem g_f₀ (s : Fin 32) : ((Face.g s.val : ℕ) : ℝ) = f₀ (dec s) := by rw [f₀, g_card]
theorem o_coef : ∀ s : Fin 32, Table.coef Face.o1 s.val =
    if dec s = {0} then 9 else if dec s = {2, 3} then 10 else if dec s = {1, 4} then 7 else 0 := by decide +kernel
theorem o_P₀ (s : Fin 32) : Table.vw (R := ℝ) Face.o1 s.val = 26 * P₀ (dec s) := by
  have : Table.vw (R := ℝ) Face.o1 s.val = ((Table.coef Face.o1 s.val : ℕ) : ℝ) := rfl
  rw [this, o_coef, P₀]
  split_ifs <;> norm_num

theorem shape_iff {n : ℕ} (hn : n < 120) {σ : Equiv.Perm (Fin 5)} (h : ∀ i, Main.ta n i.val = (σ i).val)
    (P f : Finset (Fin 5) → ℝ) :
    Equal.Shape n (fun s => P (dec s)) (fun s => f (dec s)) ↔
      (∀ S, P S = P₀ (relabel σ S)) ∧ ∃ c : ℝ, 0 < c ∧ ∀ S, f S = c * f₀ (relabel σ S) := by
  have e (u : Finset (Fin 5) → ℝ) (s : ℕ) (hs : s < 32) : Final.ext (fun s => u (dec s)) s = u (dec ⟨s, hs⟩) := by
    simp [Final.ext, hs]
  have a (s : Fin 32) : Table.vw (R := ℝ) Face.o1 (Main.inv n s.val) = 26 * P₀ (relabel σ (dec s)) := by
    rw [← dec_inv hn h]; exact o_P₀ ⟨_, (Main.permS hn s.isLt).2.1⟩
  have b (s : Fin 32) : ((Face.g (Main.inv n s.val) : ℕ) : ℝ) = f₀ (relabel σ (dec s)) := by
    rw [← dec_inv hn h]; exact g_f₀ ⟨_, (Main.permS hn s.isLt).2.1⟩
  have top : f₀ (relabel σ (dec 31)) = 4 := by
    rw [← b 31, show ((31 : Fin 32).val) = 31 from rfl, (Equal.end31 hn).1]; norm_num [Face.g]
  constructor
  · rintro ⟨l, p, k⟩
    refine ⟨fun S => ?_, f (dec 31) / 4, ?_, fun S => ?_⟩
    · have := l _ (enc S).isLt
      rw [e P _ (enc S).isLt, a (enc S)] at this
      simp only [Fin.eta, dec_enc] at this; linarith
    · rw [e f 31 (by omega)] at p; exact div_pos p (by norm_num)
    · have := k _ (enc S).isLt
      rw [e f _ (enc S).isLt, e f 31 (by omega)] at this
      have r := b (enc S)
      simp only [Fin.eta, dec_enc] at this r
      have t : 4 * f S = f₀ (relabel σ S) * f (dec 31) := by rw [← r]; exact this
      linarith
  · rintro ⟨l, c, hc, k⟩
    refine ⟨fun s hs => ?_, ?_, fun s hs => ?_⟩
    · rw [e P s hs, a ⟨s, hs⟩, l]
    · rw [e f 31 (by omega)]; have := k (dec 31); rw [top] at this
      show 0 < f (dec 31); rw [this]; positivity
    · rw [e f s hs, e f 31 (by omega)]
      have r := b ⟨s, hs⟩
      have t : 4 * f (dec ⟨s, hs⟩) = f₀ (relabel σ (dec ⟨s, hs⟩)) * f (dec 31) := by
        rw [k (dec 31), k (dec ⟨s, hs⟩), top]; ring
      rw [← r] at t; exact t

end Translation

/-- **The case of equality in `simultaneous`.** For a law `P` and an admissible `f`, no pairwise independent
law with the marginals of `P` keeps more than the fraction `311/416` of `expect P f > 0` if and only if, up to
one permutation of the five elements, `P` is the law `P₀` and `f` is a positive multiple of `f₀`. -/
theorem equality {P f : Finset (Fin 5) → ℝ} (hP : IsLaw P) (hf : Admissible f) :
    (0 < expect P f ∧ ∀ Q, IsLaw Q → PairwiseIndep Q → marginal Q = marginal P → 416 * expect Q f ≤ 311 * expect P f) ↔
      ∃ σ : Equiv.Perm (Fin 5), (∀ S, P S = P₀ (relabel σ S)) ∧ ∃ c : ℝ, 0 < c ∧ ∀ S, f S = c * f₀ (relabel σ S) := by
  have core := Equal.equality (R := ℝ) ((law_iff P).mpr hP) ((adm_iff f).mpr hf)
  rw [Ex_expect] at core
  have side : (0 < expect P f ∧ ∀ Q, IsLaw Q → PairwiseIndep Q → marginal Q = marginal P → 416 * expect Q f ≤ 311 * expect P f) ↔
      (0 < expect P f ∧ ∀ q, Exact.Pair (fun s => P (dec s)) q → 416 * Final.Ex q (fun s => f (dec s)) ≤ 311 * expect P f) := by
    refine and_congr_right fun _ => ⟨fun h q hq => ?_, fun h Q hQ hi hm => ?_⟩
    · let Q : Finset (Fin 5) → ℝ := fun S => q (enc S)
      have e : (fun s => Q (dec s)) = q := by funext s; simp [Q, enc_dec]
      rw [← e] at hq ⊢
      rw [Ex_expect]
      refine h Q ((law_iff Q).mp hq.law) (fun i j ij => ?_) ?_
      · rw [← Ex_pair, ← Ex_marginal, ← Ex_marginal]; exact hq.indep i j ij
      · funext i; rw [← Ex_marginal, ← Ex_marginal]; exact hq.means i
    · have := h (fun s => Q (dec s)) ⟨(law_iff Q).mpr hQ, fun i => by rw [Ex_marginal, Ex_marginal, hm],
        fun i j ij => by rw [Ex_pair, Ex_marginal, Ex_marginal]; exact hi i j ij⟩
      rw [Ex_expect] at this; exact this
  rw [side]
  refine core.trans ⟨?_, ?_⟩
  · rintro ⟨n, hn, h⟩
    obtain ⟨σ, k⟩ := perm_of_index hn
    exact ⟨σ, (shape_iff hn k P f).mp h⟩
  · rintro ⟨σ, h⟩
    obtain ⟨n, k⟩ := index_of_perm σ
    exact ⟨n.val, n.isLt, (shape_iff n.isLt k P f).mpr h⟩

/-! ### The extremal laws and functions -/

theorem marginal_relabel (P : Finset (Fin 5) → ℝ) (σ : Equiv.Perm (Fin 5)) :
    marginal (fun S => P (relabel σ S)) = fun i => marginal P (σ i) := by
  funext i
  simp only [marginal, sum_filter]
  rw [← Equiv.sum_comp (σ.finsetCongr) (fun S => if σ i ∈ S then P S else 0)]
  refine sum_congr rfl fun S _ => ?_
  have : σ.finsetCongr S = relabel σ S := rfl
  rw [this]
  have m : σ i ∈ relabel σ S ↔ i ∈ S := by simp [relabel]
  simp only [m]

theorem P₀_law : IsLaw P₀ := by
  constructor
  · intro S; unfold P₀; split_ifs <;> norm_num
  · have : ∀ S : Finset (Fin 5), P₀ S = (if S = {0} then 9 / 26 else 0) + ((if S = {2, 3} then 10 / 26 else 0) + (if S = {1, 4} then 7 / 26 else 0)) := by
      intro S; unfold P₀
      by_cases a : S = {0}
      · subst a; rw [if_pos rfl, if_pos rfl, if_neg (by decide), if_neg (by decide)]; norm_num
      · by_cases b : S = {2, 3}
        · subst b; rw [if_neg a, if_neg a, if_pos rfl, if_pos rfl, if_neg (by decide)]; norm_num
        · rw [if_neg a, if_neg a, if_neg b, if_neg b]; ring
    simp only [this, sum_add_distrib, sum_ite_eq', mem_univ, if_true]; norm_num

theorem P₀_marginal : marginal P₀ = x₀ := by
  have e : ∀ (i : Fin 5) (S : Finset (Fin 5)), (if i ∈ S then P₀ S else 0) =
      (if S = {0} then (if i ∈ ({0} : Finset (Fin 5)) then 9 / 26 else 0) else 0) +
      ((if S = {2, 3} then (if i ∈ ({2, 3} : Finset (Fin 5)) then 10 / 26 else 0) else 0) +
       (if S = {1, 4} then (if i ∈ ({1, 4} : Finset (Fin 5)) then 7 / 26 else 0) else 0)) := by
    intro i S; unfold P₀
    by_cases a : S = {0}
    · subst a
      have h1 : ¬ ({0} : Finset (Fin 5)) = {2, 3} := by decide
      have h2 : ¬ ({0} : Finset (Fin 5)) = {1, 4} := by decide
      simp [h1, h2]
    · by_cases b : S = {2, 3}
      · subst b
        have h2 : ¬ ({2, 3} : Finset (Fin 5)) = {1, 4} := by decide
        simp [a, h2]
      · rw [if_neg a, if_neg a, if_neg b, if_neg b]
        by_cases c : S = {1, 4}
        · subst c; simp
        · simp [c]
  funext i
  rw [marginal, sum_filter]
  simp only [e, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
  fin_cases i <;> simp [x₀]

/-- the maximum in the definition of `f⁺` is attained -/
theorem concave_attained (f : Finset (Fin 5) → ℝ) {x : Fin 5 → ℝ} (h : ∃ P, IsLaw P ∧ marginal P = x) :
    ∃ P, IsLaw P ∧ marginal P = x ∧ concaveClosure f x = expect P f := by
  let K : Set (Finset (Fin 5) → ℝ) := {P | IsLaw P ∧ marginal P = x}
  have cl : IsClosed K := by
    have : K = (⋂ S, {P | 0 ≤ P S}) ∩ ({P | ∑ S, P S = 1} ∩ ⋂ i, {P | marginal P i = x i}) := by
      ext P
      simp only [K, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun ⟨a, b⟩ => ⟨a.nonneg, a.total, fun i => congrFun b i⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, funext c⟩⟩
    rw [this]
    refine (isClosed_iInter fun S => isClosed_le continuous_const (continuous_apply S)).inter
      ((isClosed_eq (by fun_prop) continuous_const).inter (isClosed_iInter fun i => isClosed_eq ?_ continuous_const))
    unfold marginal; fun_prop
  have co : IsCompact K := by
    refine (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset cl ?_
    intro P hP S _
    exact ⟨hP.1.nonneg S, hP.1.total ▸ single_le_sum (fun T _ => hP.1.nonneg T) (mem_univ S)⟩
  obtain ⟨P, hP, m⟩ := co.exists_isMaxOn h (f := fun P => expect P f) (by unfold expect; fun_prop)
  refine ⟨P, hP.1, hP.2, le_antisymm (csSup_le ⟨_, P, hP.1, hP.2, rfl⟩ ?_) (le_csSup ⟨expect P f, ?_⟩ ⟨P, hP.1, hP.2, rfl⟩)⟩
  · rintro _ ⟨P', a, b, rfl⟩; exact m ⟨a, b⟩
  · rintro _ ⟨P', a, b, rfl⟩; exact m ⟨a, b⟩

/-- if the ratio is `416/311`, every law that attains `f⁺(x)` is in the case of equality -/
theorem equality_of_ratio {f : Finset (Fin 5) → ℝ} (hf : Admissible f) {x : Fin 5 → ℝ}
    (r : concaveClosure f x / pairwiseClosure f x = 416 / 311) {P : Finset (Fin 5) → ℝ} (hP : IsLaw P)
    (hx : marginal P = x) (hv : expect P f = concaveClosure f x) :
    ∃ σ : Equiv.Perm (Fin 5), (∀ S, P S = P₀ (relabel σ S)) ∧ ∃ c : ℝ, 0 < c ∧ ∀ S, f S = c * f₀ (relabel σ S) := by
  have ne : pairwiseClosure f x ≠ 0 := by intro h; rw [h, div_zero] at r; norm_num at r
  have nn : 0 ≤ pairwiseClosure f x := by
    apply Real.sSup_nonneg; rintro _ ⟨Q, hQ, _, _, rfl⟩
    exact sum_nonneg fun S _ => mul_nonneg (hQ.nonneg S) (hf.nonneg S)
  have pos := lt_of_le_of_ne nn ne.symm
  rw [div_eq_iff ne] at r
  refine (equality hP hf).mp ⟨by rw [hv, r]; positivity, fun Q hQ hi hm => ?_⟩
  have := le_pairwise hQ hi hf
  rw [hm, hx] at this
  rw [hv, r]; linarith

/-- **All extremal pairs.** For an admissible function `f` on five elements and any `x`, the ratio
`f⁺(x) / f⁺⁺(x)` equals the largest possible value `416/311` if and only if, up to one permutation of the
five elements, `f` is a positive multiple of `f₀` and `x = (9, 7, 10, 10, 7)/26`. -/
theorem extremal {f : Finset (Fin 5) → ℝ} (hf : Admissible f) (x : Fin 5 → ℝ) :
    concaveClosure f x / pairwiseClosure f x = 416 / 311 ↔
      ∃ σ : Equiv.Perm (Fin 5), (∀ i, x i = x₀ (σ i)) ∧ ∃ c : ℝ, 0 < c ∧ ∀ S, f S = c * f₀ (relabel σ S) := by
  constructor
  · intro r
    have ex : ∃ P, IsLaw P ∧ marginal P = x := by
      by_contra h
      have : {v | ∃ P, IsLaw P ∧ marginal P = x ∧ expect P f = v} = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]; rintro v ⟨P, a, b, _⟩; exact h ⟨P, a, b⟩
      rw [concaveClosure, this, Real.sSup_empty, zero_div] at r; norm_num at r
    obtain ⟨P, hP, hx, hv⟩ := concave_attained f ex
    obtain ⟨σ, a, b⟩ := equality_of_ratio hf r hP hx hv.symm
    refine ⟨σ, fun i => ?_, b⟩
    rw [← hx, show P = fun S => P₀ (relabel σ S) from funext a, marginal_relabel, P₀_marginal]
  · rintro ⟨σ, hx, b⟩
    let P : Finset (Fin 5) → ℝ := fun S => P₀ (relabel σ S)
    have hP : IsLaw P := ⟨fun S => P₀_law.nonneg _, (Equiv.sum_comp σ.finsetCongr P₀).trans P₀_law.total⟩
    have m : marginal P = x := by funext i; rw [hx, ← P₀_marginal]; exact congrFun (marginal_relabel P₀ σ) i
    obtain ⟨pos, low⟩ := (equality hP hf).mpr ⟨σ, fun _ => rfl, b⟩
    have c1 := le_concave hP hf
    have c2 := upper hf hP
    have c3 : pairwiseClosure f (marginal P) ≤ 311 / 416 * expect P f := by
      obtain ⟨Q, a, b, c, _⟩ := simultaneous P hP
      refine csSup_le ⟨_, Q, a, b, c, rfl⟩ ?_
      rintro _ ⟨Q, hQ, hi, e, rfl⟩
      have := low Q hQ hi e; linarith
    rw [m] at c1 c2 c3
    have pp : 0 < pairwiseClosure f x := by linarith
    rw [div_eq_iff pp.ne']; linarith

/-- **The extremal law is unique.** At an extremal pair `(f, x)` exactly one law with marginals `x` attains `f⁺(x)`. -/
theorem extremal_law {f : Finset (Fin 5) → ℝ} (hf : Admissible f) {x : Fin 5 → ℝ}
    (r : concaveClosure f x / pairwiseClosure f x = 416 / 311) :
    ∃! P, IsLaw P ∧ marginal P = x ∧ expect P f = concaveClosure f x := by
  have ex : ∃ P, IsLaw P ∧ marginal P = x := by
    by_contra h
    have : {v | ∃ P, IsLaw P ∧ marginal P = x ∧ expect P f = v} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]; rintro v ⟨P, a, b, _⟩; exact h ⟨P, a, b⟩
    rw [concaveClosure, this, Real.sSup_empty, zero_div] at r; norm_num at r
  obtain ⟨P, hP, hx, hv⟩ := concave_attained f ex
  refine ⟨P, ⟨hP, hx, hv.symm⟩, ?_⟩
  rintro Q ⟨hQ, hy, hw⟩
  obtain ⟨σ, a⟩ := equality_of_ratio hf r hP hx hv.symm
  obtain ⟨τ, b⟩ := equality_of_ratio hf r hQ hy hw
  obtain ⟨n, hn⟩ := index_of_perm σ
  obtain ⟨m, hm⟩ := index_of_perm τ
  have same := Equal.same_law (fun i j _ => Or.inl (by rw [Ex_marginal, Ex_marginal, hx, hy])) m.isLt n.isLt
    ((shape_iff m.isLt hm Q f).mpr b) ((shape_iff n.isLt hn P f).mpr a)
  funext S
  have := congrFun same (enc S)
  simpa only [dec_enc] using this

end CorrelationGap

#print axioms CorrelationGap.equality
#print axioms CorrelationGap.extremal
#print axioms CorrelationGap.extremal_law
