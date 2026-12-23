import Pairs
import V0
import V1
import V2
import V3
open Lean Grind Check Table Walk Main Final Exact Sharp Face
/-! THE CASE OF EQUALITY. If E_p f > 0 and no pairwise independent law with the marginals of p does better than 311/416 of E_p f, then up to a permutation of the five elements p has the masses 9/26, 10/26, 7/26 on {0}, {2,3}, {1,4}, and f is a multiple of the function g of `Face`. Conversely this pair attains the constant. -/
namespace Equal
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option linter.unusedSectionVars false
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

theorem cast_le {a b : Nat} (h : a ≤ b) : (a : R) ≤ (b : R) := by
  rcases Nat.lt_or_eq_of_le h with q|q
  · have := natcast_lt (R := R) q; grind
  · rw [q]; grind
theorem cast_inj {a b : Nat} (h : (a : R) = (b : R)) : a = b := by
  rcases Nat.lt_trichotomy a b with q|q|q
  · have := natcast_lt (R := R) q; grind
  · exact q
  · have := natcast_lt (R := R) q; grind
theorem mulpos {a b : R} (ha : 0 < a) (h : a * b = 0) : b = 0 := by
  have x := pos_of_mul ha (x := b) (by grind)
  have y := pos_of_mul ha (x := -b) (by grind)
  grind

/-! ### Sums of nonnegative terms -/
theorem zero_terms (n : Nat) (h : Nat → R) (nn : ∀ s, s < n → 0 ≤ h s) (z : sum n h = 0) : ∀ s, s < n → h s = 0 := by
  have ge : ∀ m, (∀ s, s < m → 0 ≤ h s) → 0 ≤ sum m h := by
    intro m; induction m with
    | zero => intro _; simp only [sum]; grind
    | succ m ih => intro k; have := ih (fun s hs => k s (by omega)); have := k m (by omega); simp only [sum]; grind
  induction n with
  | zero => intro s hs; omega
  | succ n ih =>
    simp only [sum] at z
    have a := ge n (fun s hs => nn s (by omega))
    have b := nn n (by omega)
    intro s hs
    by_cases e : s = n
    · subst s; grind
    · exact ih (fun s hs => nn s (by omega)) (by grind) s (by omega)

theorem push_inv {n : Nat} (hn : n < 120) (P : Nat → R) (s : Nat) (hs : s < 32) : push (inv n) P (inv n s) = P s := by
  unfold push
  have a : sum 32 (fun t => if inv n s = inv n t then P t else 0) = sum 32 (fun t => (if t = s then 1 else 0) * P t) := by
    apply sum_congr; intro t ht
    by_cases e : t = s
    · subst t; rw [if_pos rfl, if_pos rfl]; grind
    · have : ¬ inv n s = inv n t := by
        intro q; apply e
        rw [← (permS hn ht).2.2.1, ← q, (permS hn hs).2.2.1]
      rw [if_neg this, if_neg e]; grind
  rw [a, sum_single 32 s hs]; grind
theorem back {n : Nat} (hn : n < 120) (P f : Nat → R) : E (push (inv n) P) (fun t => f (pm n t)) = E P f := by
  rw [E_push _ (fun t ht => (permS hn ht).2.1)]; exact E_congr _ _ _ (fun s hs => by simp only [(permS hn hs).2.2.1])
theorem backX {n : Nat} (hn : n < 120) (P : Nat → R) (i : Nat) (hi : i < 5) : E (push (inv n) P) (X (ta n i)) = E P (X i) := by
  rw [← back hn P (X i)]; exact E_congr _ _ _ (fun s hs => by simp only [X, (permS hn hs).2.2.2.2 i hi])
theorem backXX {n : Nat} (hn : n < 120) (P : Nat → R) (i j : Nat) (hi : i < 5) (hj : j < 5) :
    E (push (inv n) P) (fun s => X (ta n i) s * X (ta n j) s) = E P (fun s => X i s * X j s) := by
  rw [← back hn P (fun s => X i s * X j s)]
  exact E_congr _ _ _ (fun s hs => by simp only [X, (permS hn hs).2.2.2.2 i hi, (permS hn hs).2.2.2.2 j hj])

theorem Ex_one (p : Fin 32 → R) : Ex p (fun _ => 1) = E (ext p) one := by rw [Ex_eq, E_ext _ _ _ ext_one]
theorem Ex_Y (p : Fin 32 → R) (i : Fin 5) : Ex p (Y i) = E (ext p) (X i.val) := by rw [Ex_eq, E_ext _ _ _ (ext_Y i)]
theorem Ex_YY (p : Fin 32 → R) (i j : Fin 5) : Ex p (fun s => Y i s * Y j s) = E (ext p) (fun s => X i.val s * X j.val s) := by
  rw [Ex_eq]; exact E_ext _ _ _ (fun s hs => by simp [ext, hs, Y, X])
theorem ext_nonneg {p : Fin 32 → R} (h : ∀ s, 0 ≤ p s) (s : Nat) : 0 ≤ ext p s := by
  unfold ext; split
  · exact h _
  · grind

/-- a measure with the moments required for r gives a pairwise independent law for p -/
theorem pair_of_C {n : Nat} (hn : n < 120) (p : Fin 32 → R) (one1 : E (ext p) one = 1) (W : Nat → R)
    (c : C (push (inv n) (ext p)) (push (inv n) (ext p)) W) : Pair p (fun s => push (pm n) W s.val) := by
  have hp : ∀ t, t < 32 → pm n t < 32 := fun t ht => (permS hn ht).1
  have r1 : E (push (inv n) (ext p)) one = 1 := (back hn (ext p) one).trans one1
  have hX (i : Nat) (hi : i < 5) : E (push (pm n) W) (X i) = E (ext p) (X i) := by
    rw [E_push _ hp, ← backX hn _ i hi]
    have a := c.one (ta n i) (permT hn hi).1
    have e : E W (fun t => X i (pm n t)) = E W (X (ta n i)) :=
      E_congr _ _ _ (fun s hs => by simp only [X, (permS hn hs).2.2.2.2 i hi])
    rw [e]; rw [r1] at a; apply two_cancel; grind
  refine ⟨⟨fun s => push_nonneg _ _ c.pos _, ?_⟩, ?_, ?_⟩
  · rw [Ex_restrict, E_ext _ _ _ ext_one, E_push _ hp]; show E W one = 1; rw [c.tot, r1]; grind
  · intro i; rw [Ex_restrict, E_ext _ _ _ (ext_Y i), Ex_Y]; exact hX _ i.isLt
  · intro i j ij
    have hi := i.isLt; have hj := j.isLt
    rw [Ex_restrict, Ex_restrict, Ex_restrict, E_ext _ _ _ (ext_Y i), E_ext _ _ _ (ext_Y j), hX _ hi, hX _ hj, ← backX hn _ _ hi, ← backX hn _ _ hj,
      E_ext _ _ (fun s => X i.val s * X j.val s) (fun s hs => by simp [ext, hs, Y, X]), E_push _ hp]
    have e : E W (fun t => X i.val (pm n t) * X j.val (pm n t)) = E W (fun t => X (ta n i) t * X (ta n j) t) :=
      E_congr _ _ _ (fun s hs => by simp only [X, (permS hn hs).2.2.2.2 _ hi, (permS hn hs).2.2.2.2 _ hj])
    rw [e]
    have d := (permT hn hi).2 j.val hj (fun e => ij (Fin.ext e))
    rcases Nat.lt_or_gt_of_ne d with q|q
    · have a := c.two _ _ q (permT hn hj).1
      apply two_cancel; grind
    · have a := c.two _ _ q (permT hn hi).1
      have k : E W (fun t => X (ta n i) t * X (ta n j) t) = E W (fun t => X (ta n j) t * X (ta n i) t) :=
        E_congr _ _ _ (fun s _ => by grind)
      rw [k]; apply two_cancel; grind

theorem tight_push {n : Nat} (hn : n < 120) {p f : Fin 32 → R} (one1 : E (ext p) one = 1) (T : Tf f p) :
    Tight (push (inv n) (ext p)) (fun t => ext f (pm n t)) := by
  intro W c
  have h := T _ (pair_of_C hn p one1 W c)
  rw [Ex_restrict, E_push _ (fun t ht => (permS hn ht).1), Ex_eq, ← back hn (ext p) (ext f)] at h
  have r1 : E (push (inv n) (ext p)) one = 1 := (back hn (ext p) one).trans one1
  rw [r1]; grind

/-! ### One support -/
theorem nulls (a : Nat) (ha : a < 31) (h5 : a ≠ 5) : Null R (Supports.basis a) := by
  match a, ha, h5 with
  | 0, _, _ => exact V00.null
  | 1, _, _ => exact V01.null
  | 2, _, _ => exact V02.null
  | 3, _, _ => exact V03.null
  | 4, _, _ => exact V04.null
  | 5, _, h => exact absurd rfl h
  | 6, _, _ => exact V06.null
  | 7, _, _ => exact V07.null
  | 8, _, _ => exact V08.null
  | 9, _, _ => exact V09.null
  | 10, _, _ => exact V10.null
  | 11, _, _ => exact V11.null
  | 12, _, _ => exact V12.null
  | 13, _, _ => exact V13.null
  | 14, _, _ => exact V14.null
  | 15, _, _ => exact V15.null
  | 16, _, _ => exact V16.null
  | 17, _, _ => exact V17.null
  | 18, _, _ => exact V18.null
  | 19, _, _ => exact V19.null
  | 20, _, _ => exact V20.null
  | 21, _, _ => exact V21.null
  | 22, _, _ => exact V22.null
  | 23, _, _ => exact V23.null
  | 24, _, _ => exact V24.null
  | 25, _, _ => exact V25.null
  | 26, _, _ => exact V26.null
  | 27, _, _ => exact V27.null
  | 28, _, _ => exact V28.null
  | 29, _, _ => exact V29.null
  | 30, _, _ => exact V30.null
  | n+31, h, _ => omega

theorem atom {o : M} {f r r' : Nat → R} {x : R} (sm : small o = true) (to : tot o = 26) (o0 : coef o 0 = 0)
    (F : 0 < x → ∀ s, s < 32 → 4 * f s = (g s : R) * f 31) (hf : AdmN f) (r1 : E r one = 1) (hr : ∀ s, 0 ≤ r' s) (r0 : r 0 = 0)
    (hx : 0 ≤ x) (e : ∀ s, r s = x * vw o s + r' s) (z : E r' f = 0) :
    E r f = 0 ∨ ((∀ s, s < 32 → 26 * r s = vw o s) ∧ 0 < f 31 ∧ ∀ s, s < 32 → 4 * f s = (g s : R) * f 31) := by
  by_cases x0 : x = 0
  · left
    have : r = r' := by funext s; rw [e s, x0]; grind
    rw [this]; exact z
  have F := F (by grind)
  by_cases f31 : f 31 = 0
  · left
    have : E r f = E r (fun s => 0 * f s) := E_congr _ _ _ (fun s hs => by have := F s hs; rw [f31] at this; grind)
    rw [this, E_mulr]; grind
  have fp : 0 < f 31 := by have := AdmN.nonneg hf 31 (by omega); grind
  right
  refine ⟨?_, fp, F⟩
  have zz := zero_terms 32 (fun s => r' s * f s) (fun s hs => OrderedRing.mul_nonneg (hr s) (AdmN.nonneg hf s hs)) z
  have v0 : vw (R := R) o 0 = 0 := by simp only [vw, o0]; grind
  have rz : ∀ s, s < 32 → r' s = 0 := by
    intro s hs
    by_cases s0 : s = 0
    · subst s; have := e 0; rw [r0, v0] at this; grind
    · have a := F s hs
      have b := cast_le (R := R) (gpos s hs s0)
      have c := OrderedRing.mul_le_mul_of_nonneg_right b (show 0 ≤ f 31 by grind)
      have z' := zz s hs
      simp only at z'
      apply mulpos (a := f s) (by grind); grind
  have ex : ∀ s, s < 32 → r s = x * vw o s := by intro s hs; rw [e s, rz s hs]; grind
  have t : E r one = x * E (vw o) one := by
    rw [← E_mul]; exact sum_congr _ _ _ (fun s hs => by simp only [ex s hs])
  rw [r1, E_vw _ sm, lin_one, to] at t
  intro s hs; rw [ex s hs]; grind

theorem base_eq {f : Fin 32 → R} (hf : MS f) (p : Fin 32 → R) (hp : Minimum.mass (List.finRange 32) p) (sp : Minimum.safe edge p)
    (stop : ∀ d, ¬ Minimum.direction (List.finRange 32) (Y (R := R)) p d) (T : Tf f p) :
    Ex p f = 0 ∨ ∃ n, n < 120 ∧ Shape n p f := by
  obtain ⟨a,n,ha,hn,supp⟩ := classify p sp stop
  have one1 : E (ext p) one = 1 := (Ex_one p).symm.trans hp.2
  have rpos := push_nonneg (inv n) (ext p) (ext_nonneg hp.1)
  have r1 : E (push (inv n) (ext p)) one = 1 := (back hn (ext p) one).trans one1
  have out : ∀ s, s ∉ Supports.basis a → push (inv n) (ext p) s = 0 := by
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
    · rw [if_neg e]
  have af := hf.admN.perm hn
  have tt := tight_push hn one1 T
  have eq : Ex p f = E (push (inv n) (ext p)) (fun t => ext f (pm n t)) := by rw [back hn, Ex_eq]
  by_cases h5 : a = 5
  · subst a
    obtain ⟨o,ho,x,r',hx,hr,e,z,To⟩ := V05.two _ _ rpos out af tt
    have r0 := out 0 (by decide)
    have conv (k : Nat) (hk : k < 120) (l : ∀ s, s < 32 → 26 * push (inv n) (ext p) (inv n s) = vw o1 (inv k s))
        (fp : 0 < ext f (pm n 31)) (F : ∀ s, s < 32 → 4 * ext f (pm n (inv n s)) = (g (inv k s) : R) * ext f (pm n 31)) : Shape k p f := by
      rw [(end31 hn).2.2.1] at fp F
      refine ⟨?_, fp, ?_⟩
      · intro s hs; rw [← l s hs, push_inv hn _ s hs]
      · intro s hs; rw [← F s hs, (permS hn hs).2.2.1]
    rcases ho with q|q
    · subst o
      rcases atom (o := o1) (by decide) (by decide) (by decide) (fun h => face1 af.adm (To h)) af r1 hr r0 hx e z with q|⟨l,fp,F⟩
      · exact Or.inl (eq.trans q)
      · exact Or.inr ⟨n,hn,conv n hn (fun s hs => l _ (permS hn hs).2.1) fp (fun s hs => F _ (permS hn hs).2.1)⟩
    · subst o
      rcases atom (o := o2) (by decide) (by decide) (by decide) (fun h => face2 af.adm (To h)) af r1 hr r0 hx e z with q|⟨l,fp,F⟩
      · exact Or.inl (eq.trans q)
      · have h := List.all_eq_true.mp swap n (List.mem_range.mpr hn)
        obtain ⟨m,hm,h⟩ := List.any_eq_true.mp h
        have hm := List.mem_range.mp hm
        have h (s : Nat) (hs : s < 32) : coef o2 (inv n s) = coef o1 (inv m s) ∧ g (inv n s) = g (inv m s) := by
          have := List.all_eq_true.mp h s (List.mem_range.mpr hs)
          simpa only [Bool.and_eq_true, Nat.beq_eq] using this
        refine Or.inr ⟨m,hm,conv m hm (fun s hs => ?_) fp (fun s hs => ?_)⟩
        · rw [l _ (permS hn hs).2.1]; simp only [vw, (h s hs).1]
        · rw [← (h s hs).2]; exact F _ (permS hn hs).2.1
  · exact Or.inl (eq.trans (nulls a ha h5 _ _ rpos out af tt))

/-! ### The equality passes to the two halves of a mixture, and back -/
theorem halves {f p r : Fin 32 → R} (hf : MS f) (hp : Law p) (hr : Law r) (a b : R) (ha : 0 < a) (hb : 0 ≤ b) (hs : a + b = 1)
    (one : ∀ i j, i ≠ j → Ex p (Y i) = Ex r (Y i) ∨ Ex p (Y j) = Ex r (Y j)) (T : Tf f (Minimum.affineMix a b p r)) : Tf f p := by
  intro q hq
  obtain ⟨w,lw,mw,iw,vw⟩ := gap5 r hr
  have mix (x y h : Fin 32 → R) : Ex (Minimum.affineMix a b x y) h = a * Ex x h + b * Ex y h := Minimum.dotMix _ a b x y h
  have k := T (Minimum.affineMix a b q w) ⟨⟨?_,?_⟩,?_,?_⟩
  · rw [mix, mix] at k
    have u := OrderedRing.mul_le_mul_of_nonneg_left (vw f hf) hb
    have := pos_of_mul ha (x := 416 * Ex q f - 311 * Ex p f) (by grind)
    grind
  · intro s
    have A := OrderedRing.mul_nonneg (show 0 ≤ a by grind) (hq.law.pos s)
    have B := OrderedRing.mul_nonneg hb (lw.pos s)
    unfold Minimum.affineMix; grind
  · rw [mix, hq.law.tot, lw.tot]; grind
  · intro i; rw [mix, mix, hq.means, mw]
  · intro i j ij
    rw [mix, mix, mix, hq.indep i j ij, iw i j ij, hq.means, hq.means, mw, mw, show b = 1 - a by grind]
    rcases one i j ij with eq|eq <;> rw [eq] <;> grind

theorem marg {n : Nat} (hn : n < 120) {p f : Fin 32 → R} (h : Shape n p f) (F : Nat → R) :
    26 * E (push (inv n) (ext p)) F = lin o1 F := by
  rw [← E_mul, ← E_vw o1 (by decide)]
  exact sum_congr _ _ _ (fun t ht => by
    have := h.law _ (permS hn ht).1
    rw [(permS hn ht).2.2.2.1] at this
    have k := push_inv hn (ext p) _ (permS hn ht).1
    rw [(permS hn ht).2.2.2.1] at k
    simp only [k, this])
theorem margX {n : Nat} (hn : n < 120) {p f : Fin 32 → R} (h : Shape n p f) (i : Fin 5) : 26 * Ex p (Y i) = (mrg n i.val : R) := by
  rw [Ex_Y, ← backX hn _ _ i.isLt, marg hn h, mrg, ← lin_cast]; congr 1; funext s; exact X_bit _ _

theorem zero_shape {f p r : Fin 32 → R} (hf : MS f) (hp : Law p) {n : Nat} (hn : n < 120) (z : Ex p f = 0) (h : Shape n r f)
    (one : ∀ i j, i ≠ j → Ex p (Y i) = Ex r (Y i) ∨ Ex p (Y j) = Ex r (Y j)) : False := by
  have ps : ∀ s, s < 32 → s ≠ 0 → ext p s = 0 := by
    intro s hs s0
    rw [Ex_eq] at z
    have a := zero_terms 32 _ (fun s hs => OrderedRing.mul_nonneg (ext_nonneg hp.pos s) (AdmN.nonneg hf.admN s hs)) z s hs
    simp only at a
    have i0 : inv n s ≠ 0 := by
      intro q; apply s0
      have := (permS hn hs).2.2.1
      rw [q] at this
      have k := (permS hn (show 0 < 32 by omega)).2.2.1
      rw [(end31 hn).2.1] at k; exact this.symm.trans k
    have b := cast_le (R := R) (gpos _ (permS hn hs).2.1 i0)
    have c := OrderedRing.mul_le_mul_of_nonneg_right b (show 0 ≤ ext f 31 by have := h.pos; grind)
    have d := h.fn s hs
    have e := h.pos
    apply mulpos (a := ext f s) (by grind); grind
  have px (i : Fin 5) : Ex p (Y i) = 0 := by
    rw [Ex_Y]; show sum 32 _ = 0
    rw [sum_congr 32 _ (fun _ => 0), sum_zero]
    intro s hs
    by_cases s0 : s = 0
    · subst s; simp [X]; grind
    · rw [ps s hs s0]; grind
  have rx (i : Fin 5) : 0 < Ex r (Y i) := by
    have a := margX hn h i
    have b := cast_le (R := R) (mpos _ (permT hn i.isLt).1)
    unfold mrg at a; grind
  have a := rx 0; have b := rx 1; have c := px 0; have d := px 1
  rcases one 0 1 (by decide) with q|q <;> grind

theorem same_law {f p r : Fin 32 → R}
    (one : ∀ i j, i ≠ j → Ex p (Y i) = Ex r (Y i) ∨ Ex p (Y j) = Ex r (Y j))
    {n m : Nat} (hn : n < 120) (hm : m < 120) (h : Shape n p f) (l : Shape m r f) : p = r := by
  have gg (s : Nat) (hs : s < 32) : g (inv n s) = g (inv m s) := by
    have a := h.fn s hs
    rw [l.fn s hs] at a
    have := mulpos (a := ext f 31) (b := (g (inv n s) : R) - g (inv m s)) h.pos (by grind)
    exact cast_inj (R := R) (by grind)
  have k := List.all_eq_true.mp (List.all_eq_true.mp pairsOK n (List.mem_range.mpr hn)) m (List.mem_range.mpr hm)
  simp only [pairOK, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range, Nat.beq_eq] at k
  rcases k with (⟨s,hs,k⟩|⟨i,hi,j,hj,⟨ij,k1⟩,k2⟩)|k
  · have hs : s < 32 := by simp at hs; omega
    rw [gg s hs] at k; simp at k
  · have e (i : Fin 5) (q : Ex p (Y i) = Ex r (Y i)) : mrg n i.val = mrg m i.val :=
      cast_inj (R := R) (by rw [← margX hn h, ← margX hm l, q])
    rcases one ⟨i,hi⟩ ⟨j,hj⟩ (by intro q; have := Fin.mk.inj q; subst j; simp at ij) with q|q
    · have := e _ q; simp only at this; rw [this] at k1; simp at k1
    · have := e _ q; simp only at this; rw [this] at k2; simp at k2
  · funext s
    have a := h.law s.val s.isLt
    have b := l.law s.val s.isLt
    simp only [vw, k s.val s.isLt] at a b
    rw [ext_val] at a b
    have := mulpos (a := (26:R)) (b := p s - r s) (by grind) (by grind)
    grind

theorem glue {f p r : Fin 32 → R} (hf : MS f) (hp : Law p) (hr : Law r) (a b : R) (hs : a + b = 1)
    (one : ∀ i j, i ≠ j → Ex p (Y i) = Ex r (Y i) ∨ Ex p (Y j) = Ex r (Y j))
    (h : Ex p f = 0 ∨ ∃ n, n < 120 ∧ Shape n p f) (l : Ex r f = 0 ∨ ∃ n, n < 120 ∧ Shape n r f) :
    Ex (Minimum.affineMix a b p r) f = 0 ∨ ∃ n, n < 120 ∧ Shape n (Minimum.affineMix a b p r) f := by
  rcases h with h|⟨n,hn,h⟩ <;> rcases l with l|⟨m,hm,l⟩
  · left; have : Ex (Minimum.affineMix a b p r) f = a * Ex p f + b * Ex r f := Minimum.dotMix _ a b p r f
    rw [this, h, l]; grind
  · exact (zero_shape hf hp hm h l one).elim
  · exact (zero_shape hf hr hn l h (fun i j ij => (one i j ij).imp Eq.symm Eq.symm)).elim
  · right
    have same := same_law one hn hm h l
    refine ⟨n,hn,?_⟩
    have : Minimum.affineMix a b p r = p := by
      funext s; unfold Minimum.affineMix; rw [← same]; grind
    rw [this]; exact h

theorem elim_eq {f : Fin 32 → R} (hf : MS f) (p : Fin 32 → R) (hp : Minimum.mass (List.finRange 32) p) (sp : Minimum.safe edge p)
    (T : Tf f p) : Ex p f = 0 ∨ ∃ n, n < 120 ∧ Shape n p f := by
  have H (n : Nat) (L : List (Fin 32)) (hl : L.length ≤ n) (x : Fin 32 → R) (m : Minimum.mass (List.finRange 32) x)
      (ok : Minimum.safe edge x) (supp : ∀ s, x s ≠ 0 → s ∈ L) (T : Tf f x) : Ex x f = 0 ∨ ∃ n, n < 120 ∧ Shape n x f := by
    induction n using Nat.strongRecOn generalizing L x with
    | ind n ih =>
      by_cases some : ∃ d, Minimum.direction (List.finRange 32) Y x d
      · obtain ⟨d,sub,⟨k,dk⟩,neg,total,diff⟩ := some
        obtain ⟨t,ht,lt,⟨i,xi,zi⟩⟩ := Minimum.endpoint _ List.mem_finRange x d m sub neg
        obtain ⟨u,hu,lu,⟨j,xj,zj⟩⟩ := Minimum.endpoint _ List.mem_finRange x (fun s => -d s) m
          (by intro s h; change -d s = 0; rw [sub s h]; grind) ⟨k,by grind⟩
        have mass (r : R) (pos : ∀ s, 0 ≤ x s + r*d s) : Minimum.mass (List.finRange 32) (Minimum.affineMix 1 r x d) := by
          constructor
          · intro s; have := pos s; unfold Minimum.affineMix; grind
          · rw [Minimum.dotMix,total,m.2]; grind
        have side (r : R) (idx : Fin 32) (hx : x idx ≠ 0)
            (pos : ∀ s, 0 ≤ x s + r*d s) (z : x idx + r*d idx=0) (T' : Tf f (Minimum.affineMix 1 r x d)) :
            Ex (Minimum.affineMix 1 r x d) f = 0 ∨ ∃ n, n < 120 ∧ Shape n (Minimum.affineMix 1 r x d) f := by
          have hb (s : Fin 32) (h : x s=0) : Minimum.affineMix 1 r x d s=0 := by
            unfold Minimum.affineMix
            rw [h,sub s h]; grind
          have len : (L.erase idx).length < n := by
            rw [List.length_erase_of_mem (supp idx hx)]
            have h : L.length ≠ 0 := by
              have a := supp idx hx
              cases L <;> simp_all
            omega
          apply ih _ len (L.erase idx) (by omega) _ (mass r pos) _ _ T'
          · intro c
            rcases ok c with h|h
            · exact Or.inl (hb _ h)
            · exact Or.inr (hb _ h)
          · intro s hs
            have ne : s ≠ idx := by
              intro eq
              subst s
              apply hs
              unfold Minimum.affineMix; grind
            exact (List.mem_erase_of_ne ne).mpr (supp s (fun h => hs (hb s h)))
        have pu : ∀ s, 0 ≤ x s + -u*d s := by intro s; have h := lu s; grind
        have inv := Field.mul_inv_cancel (show t+u ≠ 0 by grind)
        obtain ⟨a,ha,ea⟩ := Minimum.ratio u (t+u) (by grind) (by grind)
        obtain ⟨b,hb,eb⟩ := Minimum.ratio t (t+u) (by grind) (by grind)
        have hs : a+b=1 := by
          have eq : (t+u)*(a+b)=t+u := by grind
          have mm := congrArg (fun z : R => z*(t+u)⁻¹) eq
          grind
        have a0 : 0 < a := by
          by_cases q : a = 0
          · rw [q] at ea; grind
          · grind
        have b0 : 0 < b := by
          by_cases q : b = 0
          · rw [q] at eb; grind
          · grind
        have mix : Minimum.affineMix a b (Minimum.affineMix 1 t x d) (Minimum.affineMix 1 (-u) x d)=x := by
          funext s
          unfold Minimum.affineMix
          grind
        have mix' : Minimum.affineMix b a (Minimum.affineMix 1 (-u) x d) (Minimum.affineMix 1 t x d)=x := by
          rw [← mix]; funext s
          simp only [Minimum.affineMix]
          grind
        have moments (i j : Fin 5) (ij : i ≠ j) :
            Ex (Minimum.affineMix 1 t x d) (Y i)=Ex (Minimum.affineMix 1 (-u) x d) (Y i) ∨
            Ex (Minimum.affineMix 1 t x d) (Y j)=Ex (Minimum.affineMix 1 (-u) x d) (Y j) := by
          have e (r : R) (i : Fin 5) : Ex (Minimum.affineMix 1 r x d) (Y i) = 1 * Ex x (Y i) + r * Ex d (Y i) := Minimum.dotMix _ 1 r x d _
          simp only [e]
          have q : Ex d (Y i) = 0 ∨ Ex d (Y j) = 0 := diff i j ij
          rcases q with h|h <;> grind
        have m1 := mass t lt
        have m2 := mass (-u) pu
        have T1 := halves hf ⟨m1.1,m1.2⟩ ⟨m2.1,m2.2⟩ a b a0 hb hs moments (by rw [mix]; exact T)
        have T2 := halves hf ⟨m2.1,m2.2⟩ ⟨m1.1,m1.2⟩ b a b0 ha (by grind) (fun i j ij => (moments i j ij).imp Eq.symm Eq.symm) (by rw [mix']; exact T)
        have sol := glue hf ⟨m1.1,m1.2⟩ ⟨m2.1,m2.2⟩ a b hs moments (side t i xi lt zi T1) (side (-u) j xj pu (by grind) T2)
        rw [mix] at sol
        exact sol
      · exact base_eq hf x m ok (fun d h => some ⟨d,h⟩) T
  exact H 32 (List.finRange 32) (by simp) p hp sp (fun s _ => List.mem_finRange s) T

/-! ### From the uncrossed law back to the original one -/
def h (s : Nat) : Nat := 28 + (bit 0 s + bit 1 s + bit 2 s) + (bit 0 s + bit 1 s + bit 3 s) + (bit 0 s + bit 4 s + bit 2 s) + (bit 0 s + bit 4 s + bit 3 s) - 8 * g s
theorem h_eq : ∀ s, s < 32 → h s + 8 * g s = 28 + (4 * bit 0 s + (2 * bit 1 s + (2 * bit 2 s + (2 * bit 3 s + 2 * bit 4 s)))) := by decide +kernel
theorem h_pos : ∀ s, s < 32 → s ≠ 1 → s ≠ 12 → s ≠ 18 → 1 ≤ h s := by decide +kernel
theorem col : ∀ s, s < 32 → s ≠ 1 → s ≠ 12 → s ≠ 18 → coef o1 s = 0 := by decide +kernel

theorem unique {p f : Fin 32 → R} (hp : Law p) (hf : MS f) (pos : 0 < Ex p f) (T : Tf f p) : ∃ n, n < 120 ∧ Shape n p f := by
  obtain ⟨w,wpos,eq,gain,ok⟩ := Minimum.uncross (List.finRange 32) (List.finRange 131) edge p (fun s => ((cnt s ^ 2 : Nat) : R))
    (nodupFin 32) List.mem_finRange (nodupFin 131) List.mem_finRange hp.pos
    (fun s => OrderedRing.natCast_nonneg) (fun j => (edgeS j).2.2.1) (by
      intro j
      have := natcast_lt (R := R) (edgeS j).2.2.2.1
      unfold Minimum.change
      rw [Semiring.natCast_add, Semiring.natCast_add] at this
      grind)
  have mw : Minimum.mass (List.finRange 32) w := ⟨wpos,(eq _ (by intro j; unfold Minimum.change; grind)).trans hp.tot⟩
  have means (i : Fin 5) : Ex w (Y i) = Ex p (Y i) := eq _ (by
    intro j
    have := congrArg (fun n : Nat => (n : R)) ((edgeS j).2.2.2.2 i)
    have c (s : Fin 32) : (((if s.val.testBit i.val then 1 else 0 : Nat)) : R) = Y i s := by
      unfold Y; split <;> grind
    simp only [Semiring.natCast_add, c] at this
    unfold Minimum.change; grind)
  have gn : Ex p f ≤ Ex w f := gain f (by
    intro j
    have := hf.sub (edge j).u (edge j).v
    rw [(edgeS j).1, (edgeS j).2.1] at this
    unfold Minimum.change; grind)
  have tr (q : Fin 32 → R) (h : Pair w q) : Pair p q := ⟨h.law, fun i => (h.means i).trans (means i), h.indep⟩
  have Tw : Tf f w := by intro q hq; have := T q (tr q hq); grind
  have same : Ex p f = Ex w f := by
    obtain ⟨q,a,b,c,d⟩ := gap5 w ⟨mw.1,mw.2⟩
    have := d f hf
    have := T q (tr q ⟨a,b,c⟩)
    grind
  rcases elim_eq hf w mw ok Tw with q|⟨n,hn,q⟩
  · grind
  refine ⟨n,hn,?_⟩
  -- moments of p in the coordinates of the extremal law
  have mX (i : Nat) (hi : i < 5) : 26 * E (push (inv n) (ext p)) (X i) = lin o1 (X i) := by
    obtain ⟨j,hj,e⟩ := (end31 hn).2.2.2 i hi
    have a := means ⟨j,hj⟩
    rw [Ex_Y, Ex_Y, ← backX hn _ _ hj, ← backX hn _ _ hj] at a
    simp only [e] at a
    rw [← a]; exact marg hn q _
  have F (t : Nat) (ht : t < 32) : 4 * ext f (pm n t) = (g t : R) * ext f 31 := by
    have := q.fn _ (permS hn ht).1
    rw [(permS hn ht).2.2.2.1] at this; exact this
  have EF (r : Nat → R) : 4 * E r (fun t => ext f (pm n t)) = ext f 31 * E r (fun t => (g t : R)) := by
    rw [← E_mulr, ← E_mulr]; exact E_congr _ _ _ (fun t ht => by rw [F t ht]; grind)
  have mg : 26 * E (push (inv n) (ext p)) (fun t => (g t : R)) = 104 := by
    have a := same
    rw [Ex_eq, Ex_eq, ← back hn (ext p) (ext f), ← back hn (ext w) (ext f)] at a
    have b := EF (push (inv n) (ext p)); have c := EF (push (inv n) (ext w))
    have d := marg hn q (fun t => (g t : R))
    have e : lin o1 (fun t => (g t : R)) = 104 := by
      rw [lin_cast, show linN o1 g = 104 from by decide]; grind
    rw [e] at d; rw [← d]
    have := mulpos q.pos (b := E (push (inv n) (ext p)) (fun t => (g t : R)) - E (push (inv n) (ext w)) (fun t => (g t : R))) (by grind)
    grind
  have rpos := push_nonneg (inv n) (ext p) (ext_nonneg hp.pos)
  have r1 : E (push (inv n) (ext p)) one = 1 := (back hn (ext p) one).trans ((Ex_one p).symm.trans hp.tot)
  generalize hr : push (inv n) (ext p) = r at *
  have val (i : Nat) : lin (R := R) o1 (X i) = ((linN o1 (bit i) : Nat) : R) := by
    rw [← lin_cast]; congr 1; funext s; exact X_bit _ _
  have x0 := mX 0 (by omega); have x1 := mX 1 (by omega); have x2 := mX 2 (by omega); have x3 := mX 3 (by omega); have x4 := mX 4 (by omega)
  rw [val, show linN o1 (bit 0) = 9 from by decide] at x0
  rw [val, show linN o1 (bit 1) = 7 from by decide] at x1
  rw [val, show linN o1 (bit 2) = 10 from by decide] at x2
  rw [val, show linN o1 (bit 3) = 10 from by decide] at x3
  rw [val, show linN o1 (bit 4) = 7 from by decide] at x4
  have hz : E r (fun s => (h s : R)) = 0 := by
    have a : E r (fun s => (h s : R) + 8 * (g s : R)) = E r (fun s => 28 * one s + (4 * X 0 s + (2 * X 1 s + (2 * X 2 s + (2 * X 3 s + 2 * X 4 s))))) := by
      apply E_congr; intro s hs
      have := congrArg (fun n : Nat => (n : R)) (h_eq s hs)
      simp only [Semiring.natCast_add, Semiring.natCast_mul] at this
      simp only [X_bit, one]; grind
    simp only [E_addr, E_mulr] at a
    grind
  have z := zero_terms 32 _ (fun s _ => OrderedRing.mul_nonneg (rpos s) (natNonneg (R := R) (h s))) hz
  have rz (s : Nat) (hs : s < 32) (a : s ≠ 1) (b : s ≠ 12) (c : s ≠ 18) : r s = 0 := by
    have k := cast_le (R := R) (h_pos s hs a b c)
    have := z s hs
    simp only at this
    apply mulpos (a := (h s : R)) (by grind); grind
  have pick (i k : Nat) (hk : k < 32) (h1 : k.testBit i = true) (h2 : ∀ s, (s = 1 ∨ s = 12 ∨ s = 18) → s ≠ k → s.testBit i = false) :
      E r (X i) = r k := by
    have : E r (X i) = sum 32 (fun s => (if s = k then r k else 0) * (fun _ => 1) s) := by
      apply sum_congr; intro s hs
      by_cases e : s = k
      · subst s; simp [X, h1]
      · rw [if_neg e]
        by_cases c : s = 1 ∨ s = 12 ∨ s = 18
        · simp only [X, h2 s c e]; simp; grind
        · rw [rz s hs (by omega) (by omega) (by omega)]; grind
    rw [this, sum_single 32 k hk]; grind
  rw [pick 0 1 (by omega) (by decide) (by intro s hs ne; rcases hs with e|e|e <;> subst s <;> first | rfl | exact absurd rfl ne)] at x0
  rw [pick 1 18 (by omega) (by decide) (by intro s hs ne; rcases hs with e|e|e <;> subst s <;> first | rfl | exact absurd rfl ne)] at x1
  rw [pick 2 12 (by omega) (by decide) (by intro s hs ne; rcases hs with e|e|e <;> subst s <;> first | rfl | exact absurd rfl ne)] at x2
  refine ⟨?_, q.pos, q.fn⟩
  intro s hs
  rw [← push_inv hn (ext p) s hs, hr]
  have t := (permS hn hs).2.1
  generalize inv n s = u at *
  by_cases a : u = 1
  · subst u; rw [x0]; simp only [vw]; rw [show coef o1 1 = 9 from by decide]
  by_cases b : u = 12
  · subst u; rw [x2]; simp only [vw]; rw [show coef o1 12 = 10 from by decide]
  by_cases c : u = 18
  · subst u; rw [x1]; simp only [vw]; rw [show coef o1 18 = 7 from by decide]
  rw [rz u t a b c]; simp only [vw]; rw [col u t a b c]; grind

/-! ### The pair does attain the constant -/
def k (s : Nat) : Nat := (1 + 7 * bit 0 s + 3 * bit 1 s + 3 * bit 2 s + 3 * bit 3 s + 3 * bit 4 s + bit 1 s * bit 4 s + bit 2 s * bit 3 s) -
  (2 * g s + 2 * (bit 0 s * bit 1 s) + 3 * (bit 0 s * bit 2 s) + 3 * (bit 0 s * bit 3 s) + 2 * (bit 0 s * bit 4 s) + bit 1 s * bit 2 s + bit 1 s * bit 3 s + bit 2 s * bit 4 s + bit 3 s * bit 4 s)
theorem k_eq : ∀ s, s < 32 → k s + (2 * g s + (2 * (bit 0 s * bit 1 s) + (3 * (bit 0 s * bit 2 s) + (3 * (bit 0 s * bit 3 s) + (2 * (bit 0 s * bit 4 s) + (bit 1 s * bit 2 s + (bit 1 s * bit 3 s + (bit 2 s * bit 4 s + bit 3 s * bit 4 s)))))))) =
    1 + (7 * bit 0 s + (3 * bit 1 s + (3 * bit 2 s + (3 * bit 3 s + (3 * bit 4 s + (bit 1 s * bit 4 s + bit 2 s * bit 3 s)))))) := by decide +kernel

theorem final_bound {y0 y1 y2 y3 y4 G K : R}
    (a : K + (2 * G + (2 * (y0 * y1) + (3 * (y0 * y2) + (3 * (y0 * y3) + (2 * (y0 * y4) + (y1 * y2 + (y1 * y3 + (y2 * y4 + y3 * y4)))))))) =
      1 + (7 * y0 + (3 * y1 + (3 * y2 + (3 * y3 + (3 * y4 + (y1 * y4 + y2 * y3)))))))
    (x0 : 26 * y0 = ((9 : Nat) : R)) (x1 : 26 * y1 = ((7 : Nat) : R)) (x2 : 26 * y2 = ((10 : Nat) : R))
    (x3 : 26 * y3 = ((10 : Nat) : R)) (x4 : 26 * y4 = ((7 : Nat) : R)) (kp : 0 ≤ K) : 104 * G ≤ 311 := by
  have e0 : y0 = 9/26 := by grind
  have e1 : y1 = 7/26 := by grind
  have e2 : y2 = 10/26 := by grind
  have e3 : y3 = 10/26 := by grind
  have e4 : y4 = 7/26 := by grind
  subst y0 y1 y2 y3 y4
  grind

theorem attains {n : Nat} (hn : n < 120) {p f : Fin 32 → R} (hs : Shape n p f) : 0 < Ex p f ∧ Tf f p := by
  have F (t : Nat) (ht : t < 32) : 4 * ext f (pm n t) = (g t : R) * ext f 31 := by
    have := hs.fn _ (permS hn ht).1
    rw [(permS hn ht).2.2.2.1] at this; exact this
  have EF (r : Nat → R) : 4 * E r (fun t => ext f (pm n t)) = ext f 31 * E r (fun t => (g t : R)) := by
    rw [← E_mulr, ← E_mulr]; exact E_congr _ _ _ (fun t ht => by rw [F t ht]; grind)
  have val : Ex p f = ext f 31 := by
    have d := marg hn hs (fun t => (g t : R))
    rw [lin_cast, show linN o1 g = 104 from by decide] at d
    have b := EF (push (inv n) (ext p))
    rw [Ex_eq, ← back hn (ext p) (ext f)]; grind
  refine ⟨by rw [val]; exact hs.pos, ?_⟩
  intro q hq
  have m (i : Nat) (hi : i < 5) : 26 * E (push (inv n) (ext q)) (X i) = ((linN o1 (bit i) : Nat) : R) := by
    obtain ⟨j,hj,e⟩ := (end31 hn).2.2.2 i hi
    have a := margX hn hs ⟨j,hj⟩
    rw [← hq.means, Ex_Y, ← backX hn _ _ hj] at a
    simp only [mrg, e] at a; exact a
  have mm (i j : Nat) (hi : i < 5) (hj : j < 5) (ij : i ≠ j) :
      E (push (inv n) (ext q)) (fun s => X i s * X j s) = E (push (inv n) (ext q)) (X i) * E (push (inv n) (ext q)) (X j) := by
    obtain ⟨a,ha,e⟩ := (end31 hn).2.2.2 i hi
    obtain ⟨b,hb,e'⟩ := (end31 hn).2.2.2 j hj
    rw [← e, ← e', backX hn _ _ ha, backX hn _ _ hb, backXX hn _ _ _ ha hb]
    have := hq.indep ⟨a,ha⟩ ⟨b,hb⟩ (by intro q; have := Fin.mk.inj q; subst b; exact ij (e.symm.trans e'))
    rw [Ex_YY, Ex_Y, Ex_Y] at this; exact this
  have r1 : E (push (inv n) (ext q)) one = 1 := (back hn (ext q) one).trans ((Ex_one q).symm.trans hq.law.tot)
  have rpos := push_nonneg (inv n) (ext q) (ext_nonneg hq.law.pos)
  have b := EF (push (inv n) (ext q))
  rw [back hn (ext q) (ext f), ← Ex_eq] at b
  generalize push (inv n) (ext q) = r at *
  have kp : 0 ≤ E r (fun s => (k s : R)) := Main.sum_nonneg 32 _ (fun s => OrderedRing.mul_nonneg (rpos s) (natNonneg _))
  have a : E r (fun s => (k s : R) + (2 * (g s : R) + (2 * (X 0 s * X 1 s) + (3 * (X 0 s * X 2 s) + (3 * (X 0 s * X 3 s) + (2 * (X 0 s * X 4 s) + (X 1 s * X 2 s + (X 1 s * X 3 s + (X 2 s * X 4 s + X 3 s * X 4 s))))))))) =
      E r (fun s => one s + (7 * X 0 s + (3 * X 1 s + (3 * X 2 s + (3 * X 3 s + (3 * X 4 s + (X 1 s * X 4 s + X 2 s * X 3 s))))))) := by
    apply E_congr; intro s hs
    have := congrArg (fun n : Nat => (n : R)) (k_eq s hs)
    simp only [Semiring.natCast_add, Semiring.natCast_mul] at this
    simp only [X_bit, one]; grind
  simp only [E_addr, E_mulr] at a
  rw [mm 0 1 (by omega) (by omega) (by omega), mm 0 2 (by omega) (by omega) (by omega), mm 0 3 (by omega) (by omega) (by omega), mm 0 4 (by omega) (by omega) (by omega),
    mm 1 2 (by omega) (by omega) (by omega), mm 1 3 (by omega) (by omega) (by omega), mm 2 4 (by omega) (by omega) (by omega), mm 3 4 (by omega) (by omega) (by omega),
    mm 1 4 (by omega) (by omega) (by omega), mm 2 3 (by omega) (by omega) (by omega), r1] at a
  have x0 := m 0 (by omega); have x1 := m 1 (by omega); have x2 := m 2 (by omega); have x3 := m 3 (by omega); have x4 := m 4 (by omega)
  rw [show linN o1 (bit 0) = 9 from by decide] at x0
  rw [show linN o1 (bit 1) = 7 from by decide] at x1
  rw [show linN o1 (bit 2) = 10 from by decide] at x2
  rw [show linN o1 (bit 3) = 10 from by decide] at x3
  rw [show linN o1 (bit 4) = 7 from by decide] at x4
  have gb := final_bound a x0 x1 x2 x3 x4 kp
  have := OrderedRing.mul_le_mul_of_nonneg_left gb (show 0 ≤ ext f 31 by have := hs.pos; grind)
  rw [val]; grind

/-- **The case of equality.** For a law p and a nonnegative monotone submodular f on the subsets of five elements, the ratio 416/311 is attained at (p,f) if and only if (p,f) is the extremal pair up to a permutation of the elements and a positive factor on f. -/
theorem equality {p f : Fin 32 → R} (hp : Law p) (hf : MS f) :
    (0 < Ex p f ∧ ∀ q, Pair p q → 416 * Ex q f ≤ 311 * Ex p f) ↔ ∃ n, n < 120 ∧ Shape n p f :=
  ⟨fun h => unique hp hf h.1 h.2, fun ⟨_,hn,h⟩ => attains hn h⟩
#print axioms equality
end Equal
