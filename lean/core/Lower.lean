import Table
open Lean Grind Check Table
/-! Exact lower bounds for the pairwise independent correlation gap on n elements. Subsets are masks s < 2^n. The function counts how many sets T of a list meet s (a coverage function). An integer quadratic majorizes it at every mask. -/
namespace Lower
set_option linter.unusedSectionVars false
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

/-- expectation over the 2^n subsets -/
def Ex (n : Nat) (p f : Nat → R) : R := sum (2^n) (fun s => p s * f s)
structure Law (n : Nat) (p : Nat → R) : Prop where
  pos : ∀ s, 0 ≤ p s
  tot : Ex n p (fun _ => 1) = 1
/-- nonnegative, monotone and submodular -/
structure MS (f : Nat → R) : Prop where
  zero : 0 ≤ f 0
  mono : ∀ s t : Nat, s &&& t = s → f s ≤ f t
  sub : ∀ s t : Nat, f (s ||| t) + f (s &&& t) ≤ f s + f t
/-- `a/b` is a lower bound for the gap on n elements: there are a law p and a function f with E_p f > 0 such that every pairwise independent law q with the same marginals satisfies a E_q f ≤ b E_p f. -/
def GapAtLeast (R : Type) [Field R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
    (n a b : Nat) : Prop :=
  ∃ p f : Nat → R, Law n p ∧ MS f ∧ 0 < Ex n p f ∧ ∀ q, Law n q → (∀ i, i < n → Ex n q (X i) = Ex n p (X i)) →
    (∀ i j, i < n → j < n → i ≠ j → Ex n q (fun s => X i s * X j s) = Ex n q (X i) * Ex n q (X j)) →
    (a:R) * Ex n q f ≤ (b:R) * Ex n p f

def cov (Ts : List Nat) (s : Nat) : Nat := match Ts with
  | [] => 0
  | T::l => (if s &&& T = 0 then 0 else 1) + cov l s
theorem cov_zero (Ts : List Nat) : cov Ts 0 = 0 := by
  induction Ts with
  | nil => rfl
  | cons T l ih => simp [cov, ih]
theorem cov_mono (Ts : List Nat) (s t : Nat) (h : s &&& t = s) : cov Ts s ≤ cov Ts t := by
  induction Ts with
  | nil => simp [cov]
  | cons T l ih =>
    simp only [cov]
    have : t &&& T = 0 → s &&& T = 0 := by
      intro e; rw [← h, Nat.and_assoc, e]; simp
    by_cases a : s &&& T = 0 <;> by_cases b : t &&& T = 0 <;> simp_all <;> omega
theorem cov_sub (Ts : List Nat) (s t : Nat) : cov Ts (s ||| t) + cov Ts (s &&& t) ≤ cov Ts s + cov Ts t := by
  induction Ts with
  | nil => simp [cov]
  | cons T l ih =>
    simp only [cov]
    have a : s &&& T = 0 → t &&& T = 0 → (s ||| t) &&& T = 0 := by
      intro x y; rw [Nat.and_or_distrib_right, x, y]; rfl
    have b : s &&& T = 0 → (s &&& t) &&& T = 0 := by
      intro x; rw [Nat.and_comm s t, Nat.and_assoc, x]; simp
    have c : t &&& T = 0 → (s &&& t) &&& T = 0 := by
      intro x; rw [Nat.and_assoc, x]; simp
    by_cases x : s &&& T = 0
    · by_cases y : t &&& T = 0
      · rw [if_pos (a x y), if_pos (b x), if_pos x, if_pos y]; omega
      · rw [if_pos (b x), if_pos x, if_neg y]; split <;> omega
    · by_cases y : t &&& T = 0
      · rw [if_pos (c y), if_neg x, if_pos y]; split <;> omega
      · rw [if_neg x, if_neg y]; split <;> split <;> omega
theorem cast_le {a b : Nat} (h : a ≤ b) : (a : R) ≤ (b : R) := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Semiring.natCast_add]; have := OrderedRing.natCast_nonneg (R := R) (a := c); grind
theorem cov_MS (Ts : List Nat) : MS (R := R) (fun s => ((cov Ts s : Nat) : R)) := by
  refine ⟨OrderedRing.natCast_nonneg, fun s t h => cast_le (cov_mono Ts s t h), fun s t => ?_⟩
  have := cast_le (R := R) (cov_sub Ts s t)
  rw [Semiring.natCast_add, Semiring.natCast_add] at this; exact this

/-- quadratic terms (i, j, c): c if i and j are both in s; i = j is a linear term -/
def ql (l : List (Nat × Nat × Nat)) (s : Nat) : Nat := match l with
  | [] => 0
  | (i,j,c)::l => c * (bit i s * bit j s) + ql l s
/-- its expectation times U*U, for marginals u i / U -/
def qe (U : Nat) (u : List Nat) (l : List (Nat × Nat × Nat)) : Nat := match l with
  | [] => 0
  | (i,j,c)::l => c * (if i = j then U * u.getD i 0 else u.getD i 0 * u.getD j 0) + qe U u l
def rng (n : Nat) (l : List (Nat × Nat × Nat)) : Bool := l.all fun q => Nat.blt q.1 n && Nat.blt q.2.1 n

theorem sum_nonneg (n : Nat) (f : Nat → R) (h : ∀ s, s < n → 0 ≤ f s) : 0 ≤ sum n f := by
  induction n with
  | zero => simp only [sum]; grind
  | succ n ih => have := h n (by omega); have := ih (fun s hs => h s (by omega)); simp only [sum]; grind
theorem Ex_add (n : Nat) (p f g : Nat → R) : Ex n p (fun s => f s + g s) = Ex n p f + Ex n p g := by
  unfold Ex; rw [← sum_add]; exact sum_congr _ _ _ (fun s _ => by grind)
theorem Ex_mul (n : Nat) (a : R) (p f : Nat → R) : Ex n p (fun s => a * f s) = a * Ex n p f := by
  unfold Ex; rw [← sum_mul]; exact sum_congr _ _ _ (fun s _ => by grind)
theorem Ex_congr (n : Nat) (p f g : Nat → R) (h : ∀ s, f s = g s) : Ex n p f = Ex n p g := by
  have : f = g := funext h
  rw [this]
theorem Ex_mono (n : Nat) (p f g : Nat → R) (hp : ∀ s, 0 ≤ p s) (h : ∀ s, s < 2^n → f s ≤ g s) : Ex n p f ≤ Ex n p g := by
  have a := sum_nonneg (2^n) (fun s => p s * (g s - f s)) (fun s hs => OrderedRing.mul_nonneg (hp s) (by have := h s hs; grind))
  have b := Ex_add n p f (fun s => g s - f s)
  have c : Ex n p (fun s => f s + (g s - f s)) = Ex n p g := Ex_congr _ _ _ _ (fun s => by grind)
  unfold Ex at *; grind
theorem Ex_list (n : Nat) (l : M) (h : (l.all fun q => Nat.blt q.1 (2^n)) = true) (f : Nat → R) : Ex n (vw l) f = lin l f := by
  induction l with
  | nil =>
    simp only [lin]; unfold Ex
    rw [sum_congr _ _ (fun _ => 0) (fun s _ => by simp only [vw, coef]; grind), sum_zero]
  | cons a l ih =>
    obtain ⟨t,x⟩ := a
    simp only [List.all_cons, Bool.and_eq_true, Nat.blt_eq] at h
    simp only [lin, ← ih h.2]
    have q := sum_single (R := R) (2^n) t h.1 (x:R) f
    unfold Ex; rw [← q, ← sum_add]
    apply sum_congr; intro s _
    simp only [vw, coef, Semiring.natCast_add]
    by_cases e : s = t <;> simp [e] <;> grind

/-- the complete check -/
structure Cert where
  n : Nat
  Ts : List Nat
  p : M
  U : Nat
  K : Nat
  dd : Nat
  c0p : Nat
  c0n : Nat
  qp : List (Nat × Nat × Nat)
  qn : List (Nat × Nat × Nat)
  a : Nat
  b : Nat
def us (C : Cert) : List Nat := (List.range C.n).map fun i => linN C.p (bit i)
def chk (C : Cert) : Bool :=
  Nat.blt 0 C.U && Nat.blt 0 C.K && Nat.blt 0 C.dd && Nat.beq (tot C.p) C.U && (C.p.all fun q => Nat.blt q.1 (2^C.n) && Nat.beq (cov C.Ts q.1) C.K) &&
  rng C.n C.qp && rng C.n C.qn &&
  Nat.ble (C.a * (C.c0p * (C.U * C.U) + qe C.U (us C) C.qp)) (C.a * (C.c0n * (C.U * C.U) + qe C.U (us C) C.qn) + C.b * C.K * (C.dd * (C.U * C.U)))
def row (C : Cert) (s : Nat) : Bool := Nat.ble (C.dd * cov C.Ts s + (C.c0n + ql C.qn s)) (C.c0p + ql C.qp s)
def rows (C : Cert) (lo k : Nat) : Bool := Nat.rec true (fun i ih => row C (lo+i) && ih) k
theorem rows_ok (C : Cert) (lo k : Nat) (h : rows C lo k = true) : ∀ s, lo ≤ s → s < lo + k → row C s = true := by
  induction k with
  | zero => intro s a b; omega
  | succ k ih =>
    have h' : (row C (lo+k) && rows C lo k) = true := h
    rw [Bool.and_eq_true] at h'
    intro s a b
    by_cases e : s = lo + k
    · subst e; exact h'.1
    · exact ih h'.2 s a (by omega)
theorem us_get (C : Cert) (i : Nat) (h : i < C.n) : (us C).getD i 0 = linN C.p (bit i) := by
  simp [us, List.getD_eq_getElem?_getD, h]

theorem ql_ex (n U : Nat) (u : List Nat) (q : Nat → R) (l : List (Nat × Nat × Nat)) (h : rng n l = true)
    (one : ∀ i, i < n → (U:R) * Ex n q (X i) = ((u.getD i 0 : Nat) : R))
    (ind : ∀ i j, i < n → j < n → i ≠ j → Ex n q (fun s => X i s * X j s) = Ex n q (X i) * Ex n q (X j)) :
    (U:R) * (U:R) * Ex n q (fun s => ((ql l s : Nat) : R)) = ((qe U u l : Nat) : R) := by
  induction l with
  | nil =>
    have : Ex n q (fun s => ((ql [] s : Nat) : R)) = 0 := by
      unfold Ex; rw [sum_congr _ _ (fun _ => 0) (fun s _ => by simp only [ql]; grind), sum_zero]
    rw [this]; simp only [qe]; grind
  | cons a l ih =>
    obtain ⟨i,j,c⟩ := a
    simp only [rng, List.all_cons, Bool.and_eq_true, Nat.blt_eq] at h
    have r := ih h.2
    have e : Ex n q (fun s => ((ql ((i,j,c)::l) s : Nat) : R)) = (c:R) * Ex n q (fun s => X i s * X j s) + Ex n q (fun s => ((ql l s : Nat) : R)) := by
      rw [← Ex_mul, ← Ex_add]; apply Ex_congr; intro s
      simp only [ql, Semiring.natCast_add, Semiring.natCast_mul, X_bit]
    rw [e]
    simp only [qe, Semiring.natCast_add, Semiring.natCast_mul]
    have oi := one i h.1.1
    have oj := one j h.1.2
    by_cases ij : i = j
    · subst j
      rw [if_pos rfl, Semiring.natCast_mul]
      have : Ex n q (fun s => X i s * X i s) = Ex n q (X i) := by
        apply Ex_congr; intro s; unfold X; split <;> grind
      rw [this]; grind
    · rw [if_neg ij, Semiring.natCast_mul, ind i j h.1.1 h.1.2 ij]; grind

theorem gap (C : Cert) (h : chk C = true) (hr : ∀ s, s < 2^C.n → row C s = true) : GapAtLeast R C.n C.a C.b := by
  simp only [chk, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hU,hK⟩,hD⟩,ht⟩,hp⟩,r1⟩,r2⟩,hv⟩ := h
  have cpos {a : Nat} (h : 0 < a) : (0:R) < (a:R) := by
    obtain ⟨c,rfl⟩ : ∃ c, a = c + 1 := ⟨a-1, by omega⟩
    rw [Semiring.natCast_add]; have := OrderedRing.natCast_nonneg (R := R) (a := c); have := OrderedRing.zero_lt_one (R := R); grind
  have uU := cpos hU
  have inv : (U:Nat) → True := fun _ => trivial
  have e1 : (C.U:R) * (C.U:R)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have ip : 0 ≤ (C.U:R)⁻¹ := by
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_pos uU (show 0 < -(C.U:R)⁻¹ by grind)
    grind
  have pr : (C.p.all fun q => Nat.blt q.1 (2^C.n)) = true := by
    rw [List.all_eq_true] at hp ⊢; intro x hx; have := hp x hx; rw [Bool.and_eq_true] at this; exact this.1
  let p : Nat → R := fun s => (C.U:R)⁻¹ * vw C.p s
  have pe (f : Nat → R) : Ex C.n p f = (C.U:R)⁻¹ * lin C.p f := by
    rw [← Ex_list C.n C.p pr, ← Ex_mul]; unfold Ex; exact sum_congr _ _ _ (fun s _ => by simp only [p]; grind)
  have t1 : lin C.p (fun _ => (1:R)) = (C.U:R) := by
    rw [← ht]
    generalize C.p = l
    induction l with
    | nil => simp only [lin, tot]; grind
    | cons a l ih => obtain ⟨t,x⟩ := a; simp only [lin, tot, ih, Semiring.natCast_add]; grind
  have pf : lin C.p (fun s => ((cov C.Ts s : Nat) : R)) = (C.U:R) * (C.K:R) := by
    rw [← ht]
    have hp' : ∀ q, q ∈ C.p → cov C.Ts q.1 = C.K := by
      rw [List.all_eq_true] at hp; intro x hx; have := hp x hx; rw [Bool.and_eq_true, Nat.beq_eq] at this; exact this.2
    revert hp'
    generalize C.p = l
    intro hp'
    induction l with
    | nil => simp only [lin, tot]; grind
    | cons a l ih =>
      obtain ⟨t,x⟩ := a
      have := ih (fun q hq => hp' q (List.mem_cons_of_mem _ hq))
      have k : cov C.Ts t = C.K := hp' (t,x) List.mem_cons_self
      simp only [lin, tot, this, k, Semiring.natCast_add]; grind
  have pf' : Ex C.n p (fun s => ((cov C.Ts s : Nat) : R)) = (C.K:R) := by rw [pe, pf]; grind
  refine ⟨p, fun s => ((cov C.Ts s : Nat) : R), ⟨?_,?_⟩, cov_MS _, by rw [pf']; exact cpos hK, ?_⟩
  · intro s; exact OrderedRing.mul_nonneg ip OrderedRing.natCast_nonneg
  · rw [pe, t1]; grind
  · intro q hq means ind
    rw [pf']
    have one (i : Nat) (hi : i < C.n) : (C.U:R) * Ex C.n q (X i) = (((us C).getD i 0 : Nat) : R) := by
      rw [means i hi, pe, us_get C i hi, ← lin_cast]
      have : (X i : Nat → R) = fun s => ((bit i s : Nat) : R) := by funext s; exact X_bit _ _
      rw [this]; grind
    have a1 := ql_ex C.n C.U (us C) q C.qp r1 one ind
    have a2 := ql_ex C.n C.U (us C) q C.qn r2 one ind
    have c1 (c : Nat) : Ex C.n q (fun _ => (c:R)) = (c:R) := by
      have := Ex_mul C.n (c:R) q (fun _ => 1)
      rw [hq.tot] at this
      rw [Ex_congr C.n q _ (fun _ => (c:R) * 1) (fun _ => by grind), this]; grind
    have main : (C.dd:R) * Ex C.n q (fun s => ((cov C.Ts s : Nat) : R)) + ((C.c0n:R) + Ex C.n q (fun s => ((ql C.qn s : Nat) : R))) ≤
        (C.c0p:R) + Ex C.n q (fun s => ((ql C.qp s : Nat) : R)) := by
      rw [← c1 C.c0n, ← c1 C.c0p, ← Ex_mul, ← Ex_add, ← Ex_add, ← Ex_add]
      apply Ex_mono _ _ _ _ hq.pos
      intro s hs
      have := hr s hs
      simp only [row, Nat.ble_eq] at this
      have := cast_le (R := R) this
      simp only [Semiring.natCast_add, Semiring.natCast_mul] at this
      exact this
    have hv := cast_le (R := R) hv
    simp only [Semiring.natCast_add, Semiring.natCast_mul, ← a1, ← a2] at hv
    generalize Ex C.n q (fun s => ((cov C.Ts s : Nat) : R)) = F at *
    generalize Ex C.n q (fun s => ((ql C.qp s : Nat) : R)) = P at *
    generalize Ex C.n q (fun s => ((ql C.qn s : Nat) : R)) = N at *
    have w : 0 < (C.dd:R) * ((C.U:R) * (C.U:R)) := OrderedRing.mul_pos (cpos hD) (OrderedRing.mul_pos uU uU)
    have w2 : (0:R) ≤ (C.a:R) * ((C.U:R) * (C.U:R)) := OrderedRing.mul_nonneg OrderedRing.natCast_nonneg (OrderedRing.mul_nonneg (by grind) (by grind))
    have z := OrderedRing.mul_le_mul_of_nonneg_left main w2
    apply Classical.byContradiction
    intro no
    have y := OrderedRing.mul_pos w (show 0 < (C.a:R) * F - (C.b:R) * (C.K:R) by grind)
    grind
#print axioms gap
end Lower
