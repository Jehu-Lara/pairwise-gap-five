import Main
open Lean Grind Check Table Walk Main
/-! The case of equality, on one support. A measure `p` is tight for `f` if no measure with the symmetrized moments of `p` does better than the constant 311/416. If every vertex of a leaf except `o` satisfies the comparison with the larger constant 312/416 = 3/4, a tight measure is a multiple of `o` plus a measure on which `f` vanishes. -/
namespace Sharp
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

/-- W has the mass and the symmetrized moments required by `B p r` -/
structure C (p r W : Nat → R) : Prop where
  pos : ∀ s, 0 ≤ W s
  tot : E W one = E p one * E r one
  one : ∀ i, i < 5 → 2 * E W (X i) = E r one * E p (X i) + E p one * E r (X i)
  two : ∀ i j, i < j → j < 5 → 2 * E W (fun s => X i s * X j s) = E p (X i) * E r (X j) + E p (X j) * E r (X i)

theorem B_iff {p r : Nat → R} : B p r ↔ ∃ W, C p r W ∧ ∀ f, Adm f → 311 * (E r one * E p f + E p one * E r f) ≤ 832 * E W f :=
  ⟨fun ⟨W,a,b,c,d,e⟩ => ⟨W,⟨a,b,c,d⟩,e⟩, fun ⟨W,⟨a,b,c,d⟩,e⟩ => ⟨W,a,b,c,d,e⟩⟩

def Tight (p f : Nat → R) : Prop := ∀ W, C p p W → 832 * E W f ≤ 622 * (E p one * E p f)

/-- the comparison with constant 3/4 -/
def S4 (p : Nat → R) : Prop := 0 < E p one ∧ ∃ W, C p p W ∧ ∀ f, Adm f → 624 * (E p one * E p f) ≤ 832 * E W f

theorem C.mix {v p Wv Wvp Wp : Nat → R} (t : R) (ht : 0 ≤ t) (a : C v v Wv) (b : C v p Wvp) (c : C p p Wp) :
    C (fun s => t * v s + p s) (fun s => t * v s + p s) (fun s => t * (t * Wv s + 2 * Wvp s) + Wp s) := by
  have e (f : Nat → R) : E (fun s => t * (t * Wv s + 2 * Wvp s) + Wp s) f = t * (t * E Wv f + 2 * E Wvp f) + E Wp f := by
    rw [E_add (fun s => t * (t * Wv s + 2 * Wvp s)) Wp, E_mul, E_add (fun s => t * Wv s) (fun s => 2 * Wvp s), E_mul, E_mul]
  have g (f : Nat → R) : E (fun s => t * v s + p s) f = t * E v f + E p f := by
    rw [E_add (fun s => t * v s) p, E_mul]
  refine ⟨?_,?_,?_,?_⟩
  · intro s
    have h1 := OrderedRing.mul_nonneg ht (a.pos s)
    have h2 := b.pos s
    have h3 := OrderedRing.mul_nonneg ht (show 0 ≤ t * Wv s + 2 * Wvp s by grind)
    have := c.pos s; grind
  · rw [e, g, a.tot, b.tot, c.tot]; grind
  · intro i hi
    have h1 := a.one i hi; have h2 := b.one i hi; have h3 := c.one i hi
    rw [e]; simp only [g]; grind
  · intro i j ij hj
    have h1 := a.two i j ij hj; have h2 := b.two i j ij hj; have h3 := c.two i j ij hj
    rw [e]; simp only [g]; grind

theorem AdmN.nonneg {f : Nat → R} (h : AdmN f) (s : Nat) (hs : s < 32) : 0 ≤ f s := by
  have := h.mono 0 s (by omega) hs (by intro i _ b; simp at b)
  have := h.zero; grind
theorem E_nonneg {p f : Nat → R} (hp : ∀ s, 0 ≤ p s) (hf : AdmN f) : 0 ≤ E p f := by
  have : E p f = E p (fun s => if s < 32 then f s else 0) := E_congr _ _ _ (fun s hs => by rw [if_pos hs])
  rw [this]
  apply sum_nonneg; intro s
  apply OrderedRing.mul_nonneg (hp s)
  show 0 ≤ if s < 32 then f s else 0
  split
  · rename_i h; exact AdmN.nonneg hf s h
  · grind

/-- slack of a tight mixture is shared by its two parts -/
theorem share {v p f : Nat → R} (hf : AdmN f) (t : R) (ht : 0 ≤ t) (hvp : B v p)
    (T : Tight (fun s => t * v s + p s) f) {Wv Wp : Nat → R} (a : C v v Wv) (c : C p p Wp) :
    t * (t * (832 * E Wv f - 622 * (E v one * E v f))) + (832 * E Wp f - 622 * (E p one * E p f)) ≤ 0 := by
  obtain ⟨Wvp,b,hb⟩ := B_iff.mp hvp
  have q := T _ (C.mix t ht a b c)
  have h := OrderedRing.mul_le_mul_of_nonneg_left (hb f hf.adm) ht
  have e : E (fun s => t * (t * Wv s + 2 * Wvp s) + Wp s) f = t * (t * E Wv f + 2 * E Wvp f) + E Wp f := by
    rw [E_add (fun s => t * (t * Wv s + 2 * Wvp s)) Wp, E_mul, E_add (fun s => t * Wv s) (fun s => 2 * Wvp s), E_mul, E_mul]
  have g (f : Nat → R) : E (fun s => t * v s + p s) f = t * E v f + E p f := by
    rw [E_add (fun s => t * v s) p, E_mul]
  rw [e, g, g] at q
  grind

theorem pos_of_mul {t x : R} (ht : 0 < t) (h : t * x ≤ 0) : x ≤ 0 := by
  apply Classical.byContradiction; intro n
  have := OrderedRing.mul_pos ht (show 0 < x by grind)
  grind

variable {V : Type} {val : V → Nat → R}
theorem cone_nonneg {ws : List V} (pos : ∀ v s, 0 ≤ val v s) {p : Nat → R} (hp : Cone val ws p) : ∀ s, 0 ≤ p s := by
  induction hp with
  | zero => intro s; grind
  | step v hv t ht p h ih => intro s; have := OrderedRing.mul_nonneg ht (pos v s); have := ih s; grind

theorem tight_cone {ws : List V} (pos : ∀ v s, 0 ≤ val v s) (H : ∀ u v, u ∈ ws → v ∈ ws → B (val u) (val v))
    (o : Nat → R) (D : ∀ v, v ∈ ws → S4 (val v) ∨ val v = o) {f : Nat → R} (hf : AdmN f)
    {p : Nat → R} (hp : Cone val ws p) (T : Tight p f) :
    ∃ (x : R) (r : Nat → R), 0 ≤ x ∧ (∀ s, 0 ≤ r s) ∧ (∀ s, p s = x * o s + r s) ∧ E r f = 0 ∧ (0 < x → Tight o f) := by
  induction hp with
  | zero => exact ⟨0, fun _ => 0, by grind, by intro s; grind, by intro s; grind, E_zero f, by intro h; grind⟩
  | step v hv t ht p h ih =>
    have single : Cone val ws (val v) := by
      have := Cone.step (val := val) v hv 1 (by grind) _ (Cone.zero (val := val) (vs := ws))
      have e : (fun s => 1 * val v s + (fun _ => (0:R)) s) = val v := by funext s; grind
      rwa [e] at this
    have bvp := Cone.leaf H single h
    obtain ⟨Wp,cp,ip⟩ := B_iff.mp (Cone.leaf H h h)
    obtain ⟨Wv,cv,iv⟩ := B_iff.mp (H v v hv hv)
    have ip := ip f hf.adm
    have iv := iv f hf.adm
    have Tp : Tight p f := by
      intro W cW
      have s := share hf t ht bvp T cv cW
      have := OrderedRing.mul_nonneg ht (OrderedRing.mul_nonneg ht (show 0 ≤ 832 * E Wv f - 622 * (E (val v) one * E (val v) f) by grind))
      grind
    obtain ⟨x,r,hx,hr,e,z,To⟩ := ih Tp
    by_cases t0 : t = 0
    · exact ⟨x,r,hx,hr,by intro s; show t * val v s + p s = _; rw [t0, e s]; grind,z,To⟩
    have tp : 0 < t := by grind
    have small (W : Nat → R) (cW : C (val v) (val v) W) : 832 * E W f - 622 * (E (val v) one * E (val v) f) ≤ 0 := by
      have s := share hf t ht bvp T cW cp
      exact pos_of_mul tp (pos_of_mul tp (by grind))
    rcases D v hv with ⟨m,W,cW,iW⟩ | q
    · have a := small W cW
      have b := iW f hf.adm
      have n := E_nonneg (pos v) hf
      have z' : E (val v) f = 0 := by
        have := pos_of_mul m (x := E (val v) f) (by grind)
        grind
      refine ⟨x, fun s => t * val v s + r s, hx, ?_, ?_, ?_, To⟩
      · intro s; have := OrderedRing.mul_nonneg ht (pos v s); have := hr s; grind
      · intro s; show t * val v s + p s = x * o s + (t * val v s + r s); rw [e s]; grind
      · rw [E_add (fun s => t * val v s) r, E_mul, z, z']; grind
    · refine ⟨x + t, r, by grind, hr, ?_, z, ?_⟩
      · intro s; show t * val v s + p s = _; rw [e s, q]; grind
      · intro _ W cW; rw [← q] at cW ⊢; have := small W cW; grind

/-! ### Certificates with the constant 3/4 -/
def chk4 (T : List M) (r : Rec) : Bool :=
  Nat.beq r.u r.v && Nat.beq r.d r.e && Nat.blt 0 r.k && Nat.blt 0 r.d && Nat.beq (tot (get T r.u)) r.d &&
  small (get T r.u) && Nat.beq (tot r.w) (832*r.d*r.d*r.k) &&
  moments (get T r.u) (get T r.u) r.w r.d r.d r.k && tok r.tp && sok r.sb &&
  same (r.w ++ (tneg r.tp ++ sneg r.sb))
    (scale (624*r.k*r.d) (get T r.u) ++ ((0,208*r.d*r.d*r.k) :: (tpos r.tp ++ spos r.sb)))

theorem C_of_tables (u w : M) (su : small u = true) (sw : small w = true) (k : Nat) (hk : 0 < k)
    (hw : tot w = 832 * tot u * tot u * k) (hm : moments u u w (tot u) (tot u) k = true) (c : R) (c0 : 0 ≤ c)
    (cc : 832 * (k : R) * c = 1) : C (R := R) (vw u) (vw u) (fun s => c * vw w s) := by
  simp only [moments, Bool.and_eq_true, List.all_eq_true, Nat.beq_eq] at hm
  obtain ⟨m1,m2⟩ := hm
  have hX (l : M) (sl : small l = true) (i : Nat) : E (R := R) (vw l) (X i) = ((linN l (bit i) : Nat) : R) := by
    rw [E_vw l sl, ← lin_cast]; congr 1; funext s; exact X_bit i s
  have hXX (l : M) (sl : small l = true) (i j : Nat) :
      E (R := R) (vw l) (fun s => X i s * X j s) = ((linN l (fun s => bit i s * bit j s) : Nat) : R) := by
    rw [E_vw l sl, ← lin_cast]; congr 1; funext s
    rw [X_bit, X_bit, Semiring.natCast_mul]
  refine ⟨?_,?_,?_,?_⟩
  · intro s; exact OrderedRing.mul_nonneg c0 (natNonneg _)
  · rw [E_mul, E_vw _ sw, E_vw _ su, lin_one, lin_one, hw]
    simp only [Semiring.natCast_mul]; grind
  · intro i hi
    have a := m1 i (by simp; omega)
    rw [E_mul, hX _ sw, hX _ su, a, E_vw _ su, lin_one]
    simp only [Semiring.natCast_mul, Semiring.natCast_add]; grind
  · intro i j ij hj
    have mem : (i,j) ∈ pairs5 := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases ‹i = 0 ∨ _› with q|q|q|q <;> rcases this with p|p|p|p <;> subst q <;> subst p <;>
        first | (exfalso; omega) | decide
    have a := m2 (i,j) mem
    simp only at a
    rw [E_mul, hXX _ sw, hX _ su, hX _ su, a]
    simp only [Semiring.natCast_mul, Semiring.natCast_add]; grind

theorem unit832 (k : Nat) (hk : 0 < k) : ∃ c : R, 0 ≤ c ∧ 832 * (k : R) * c = 1 := by
  obtain ⟨c,c0,cc⟩ := Check.ratio (1:R) ((832 * k : Nat) : R) (by grind) (natPos (832 * k) (by omega))
  refine ⟨c,c0,?_⟩
  rw [Semiring.natCast_mul] at cc; grind

theorem chk4_S4 (T : List M) (r : Rec) (h : chk4 T r = true) : S4 (R := R) (vw (get T r.u)) := by
  simp only [chk4, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,hk⟩,dp⟩,hd⟩,su⟩,hw⟩,hm⟩,ht⟩,hs⟩,hc⟩ := h
  generalize get T r.u = u at *
  have sw : small r.w = true := by
    simp only [same, Bool.and_eq_true, small_append] at hc
    exact hc.1.1.1.1.1
  rw [← hd] at hw hm
  obtain ⟨c,c0,cc⟩ := unit832 (R := R) r.k hk
  refine ⟨by rw [E_vw _ su, lin_one]; exact natPos _ (by omega), fun s => c * vw r.w s, C_of_tables u r.w su sw r.k hk hw hm c c0 cc, ?_⟩
  intro f hf
  have a := same_lin (R := R) hc f
  have t1 := top_le hf r.tp ht
  have t2 := sub_le hf r.sb hs
  have z := OrderedRing.mul_nonneg (natNonneg (R := R) (208*r.d*r.d*r.k)) hf.zero
  simp only [lin_append, lin_scale, lin] at a
  rw [E_mul, E_vw _ sw, E_vw _ su, E_vw _ su, lin_one, hd]
  have main : 624 * (r.k:R) * ((r.d:R) * lin u f) ≤ lin r.w f := by
    simp only [Semiring.natCast_mul] at a z ⊢
    grind
  have fin := OrderedRing.mul_le_mul_of_nonneg_left main c0
  clear a t1 t2 z main
  generalize lin u f = a at *
  generalize lin r.w f = g at *
  have e1 : 624 * ((r.d:R) * a) = 832 * (c * (624 * (r.k:R) * ((r.d:R) * a))) := by
    have := congrArg (fun z : R => z * (624 * ((r.d:R) * a))) cc
    grind
  rw [e1]
  generalize c * (624 * (r.k:R) * ((r.d:R) * a)) = p at *
  grind

/-- the vertices with a certificate -/
def has4 (l : List Rec) (v : Nat) : Bool := l.any fun r => Nat.beq r.u v
theorem has4_S4 (T : List M) (l : List Rec) (h : l.all (chk4 T) = true) (v : Nat) (hv : has4 l v = true) :
    S4 (R := R) (vw (get T v)) := by
  obtain ⟨r,hr,e⟩ := List.any_eq_true.mp hv
  have := chk4_S4 (R := R) T r (List.all_eq_true.mp h r hr)
  rwa [Nat.eq_of_beq_eq_true e] at this

/-- no tight function except those that vanish on p -/
def Null (R : Type) [Field R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] (bs : List Nat) : Prop :=
  ∀ p f : Nat → R, (∀ s, 0 ≤ p s) → (∀ s, s ∉ bs → p s = 0) → AdmN f → Tight p f → E p f = 0

theorem null (T : List M) (A : Nat) (hA : Good R T A) (t : Tr) (bs : List Nat) (c : List Rec) (hc : c.all (chk4 T) = true)
    (h : (root T bs t.vs && walk T A t) = true) (hl : leaves (fun ws => ws.all (has4 c)) t = true) : Null R bs := by
  rw [Bool.and_eq_true] at h
  intro p f pos out hf T'
  obtain ⟨ws, ok, hp, H⟩ := walk_leaf T A hA _ t h.2 hl p (root_cone T bs t.vs h.1 p pos out)
  obtain ⟨x,r,_,_,e,z,_⟩ := tight_cone (fun v s => natNonneg _) H (fun _ => 0)
    (fun v hv => Or.inl (has4_S4 T c hc v (List.all_eq_true.mp ok v hv))) hf hp T'
  have : p = r := by funext s; rw [e s]; grind
  rw [this]; exact z

/-- the same with exceptional vertices o₁ and o₂, at most one of them in each leaf -/
theorem null2 (T : List M) (A : Nat) (hA : Good R T A) (t : Tr) (bs : List Nat) (c : List Rec) (o₁ o₂ : Nat)
    (hc : c.all (chk4 T) = true) (h : (root T bs t.vs && walk T A t) = true)
    (hl : leaves (fun ws => ws.all (fun v => has4 c v || Nat.beq v o₁) || ws.all (fun v => has4 c v || Nat.beq v o₂)) t = true)
    (p f : Nat → R) (pos : ∀ s, 0 ≤ p s) (out : ∀ s, s ∉ bs → p s = 0) (hf : AdmN f) (T' : Tight p f) :
    ∃ o, (o = o₁ ∨ o = o₂) ∧ ∃ (x : R) (r : Nat → R), 0 ≤ x ∧ (∀ s, 0 ≤ r s) ∧ (∀ s, p s = x * vw (get T o) s + r s) ∧
      E r f = 0 ∧ (0 < x → Tight (vw (get T o)) f) := by
  rw [Bool.and_eq_true] at h
  obtain ⟨ws, ok, hp, H⟩ := walk_leaf T A hA _ t h.2 hl p (root_cone T bs t.vs h.1 p pos out)
  have go (o : Nat) (k : ws.all (fun v => has4 c v || Nat.beq v o) = true) :=
    tight_cone (val := val (R := R) T) (fun v s => natNonneg _) H (vw (get T o))
      (fun v hv => by
        have := List.all_eq_true.mp k v hv
        rcases Bool.or_eq_true _ _ ▸ this with q|q
        · exact Or.inl (has4_S4 T c hc v q)
        · exact Or.inr (by rw [Nat.eq_of_beq_eq_true q])) hf hp T'
  rcases Bool.or_eq_true _ _ ▸ ok with q|q
  · exact ⟨o₁, Or.inl rfl, go o₁ q⟩
  · exact ⟨o₂, Or.inr rfl, go o₂ q⟩
#print axioms null2
end Sharp
