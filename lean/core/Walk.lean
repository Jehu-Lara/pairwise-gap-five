import Table
open Lean Grind Check Table
/-! Traversal of the subdivision trees, and passage from the table to each support. -/
namespace Walk
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

/-- `Good T A`: every bit 256u+v of A (u, v < 256) corresponds to a certified pair -/
def Good (R : Type) [Field R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
    (T : List M) (A : Nat) : Prop :=
  ∀ u v, v < 256 → A.testBit (256*u+v) = true → B (R := R) (vw (get T u)) (vw (get T v))

theorem Good.or {T : List M} {A C : Nat} (h : Good R T A) (l : Good R T C) : Good R T (A ||| C) := by
  intro u v hv hb
  rw [Nat.testBit_or, Bool.or_eq_true] at hb
  rcases hb with q|q
  · exact h u v hv q
  · exact l u v hv q

def adj : List Rec → Nat
  | [] => 0
  | r::l => 2^(256*r.u+r.v) ||| 2^(256*r.v+r.u) ||| adj l

theorem good_adj (T : List M) (l : List Rec) (h : l.all (chk T) = true) : Good R T (adj l) := by
  induction l with
  | nil => intro u v _ hb; simp [adj] at hb
  | cons r l ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    have b := chk_B (R := R) T r h.1
    have hr := h.1
    simp only [chk, Bool.and_eq_true, Nat.blt_eq] at hr
    have ru : r.u < 256 := hr.1.1.1.1.1.1.1.1.1.1.2
    have rv : r.v < 256 := hr.1.1.1.1.1.1.1.1.1.2
    intro u v hv hb
    simp only [adj, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hb
    rcases hb with (q|q)|q
    · have : u = r.u := by omega
      have : v = r.v := by omega
      subst u; subst v; exact b
    · have : u = r.v := by omega
      have : v = r.u := by omega
      subst u; subst v; exact B_symm b
    · exact ih h.2 u v hv q

inductive Tr where
  | leaf (vs : List Nat)
  | node (vs : List Nat) (a b m g : Nat) (l r : Tr)
  | star (vs : List Nat) (a b c o g x y z : Nat) (l r q : Tr)
def Tr.vs : Tr → List Nat
  | leaf vs => vs
  | node vs .. => vs
  | star vs .. => vs
def has (l : List Nat) (a : Nat) : Bool := l.any (Nat.beq a)
/-- every element of vs except a is in ws, and so is m -/
def into (vs : List Nat) (a m : Nat) (ws : List Nat) : Bool :=
  has ws m && vs.all (fun v => Nat.beq v a || has ws v)
def walk (T : List M) (A : Nat) : Tr → Bool
  | .leaf vs => vs.all (fun u => vs.all (fun v => Nat.blt v 256 && A.testBit (256*u+v)))
  | .node vs a b m g l r =>
      has vs a && has vs b && !(Nat.beq a b) && Nat.blt 0 g &&
      Nat.blt 0 (tot (get T a)) && Nat.blt 0 (tot (get T b)) &&
      same (scale g (get T m)) (scale (tot (get T b)) (get T a) ++ scale (tot (get T a)) (get T b)) &&
      into vs a m l.vs && into vs b m r.vs && walk T A l && walk T A r
  | .star vs a b c o g x y z l r q =>
      has vs a && has vs b && has vs c && !(Nat.beq a b) && !(Nat.beq a c) && !(Nat.beq b c) &&
      Nat.blt 0 g && Nat.blt 0 x && Nat.blt 0 y && Nat.blt 0 z &&
      same (scale g (get T o)) (scale x (get T a) ++ (scale y (get T b) ++ scale z (get T c))) &&
      into vs a o l.vs && into vs b o r.vs && into vs c o q.vs && walk T A l && walk T A r && walk T A q

theorem has_iff {l : List Nat} {a : Nat} : has l a = true ↔ a ∈ l := by
  simp [has, List.any_eq_true, Nat.beq_eq]
theorem into_mem {vs ws : List Nat} {a m : Nat} (h : into vs a m ws = true) :
    m ∈ ws ∧ ∀ v, v ∈ vs → v ≠ a → v ∈ ws := by
  simp only [into, Bool.and_eq_true, has_iff, List.all_eq_true, Bool.or_eq_true, Nat.beq_eq] at h
  exact ⟨h.1, fun v hv ne => (h.2 v hv).resolve_left ne⟩

abbrev val (T : List M) : Nat → Nat → R := fun i => vw (get T i)
theorem natPos' (n : Nat) (h : 0 < n) : (0:R) < (n:R) := natPos n h
theorem vw_scale (c : Nat) (l : M) (s : Nat) : (vw (scale c l) s : R) = (c:R) * vw l s := by
  have : ∀ l : M, coef (scale c l) s = c * coef l s := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      obtain ⟨t,x⟩ := a
      simp only [scale, coef, ih, Nat.mul_add]
      split <;> simp
  unfold vw; rw [this, Semiring.natCast_mul]
theorem vw_append (l m : M) (s : Nat) : (vw (l ++ m) s : R) = vw l s + vw m s := by
  have : coef (l ++ m) s = coef l s + coef m s := by
    induction l with
    | nil => simp [coef]
    | cons a l ih => obtain ⟨t,x⟩ := a; simp only [List.cons_append, coef, ih]; omega
  unfold vw; rw [this, Semiring.natCast_add]
theorem same_vw {l m : M} (h : same l m = true) (s : Nat) : (vw l s : R) = vw m s := by
  unfold vw; rw [same_coef h]

/-- `ok` holds at every leaf -/
def leaves (ok : List Nat → Bool) : Tr → Bool
  | .leaf vs => ok vs
  | .node _ _ _ _ _ l r => leaves ok l && leaves ok r
  | .star _ _ _ _ _ _ _ _ _ l r q => leaves ok l && leaves ok r && leaves ok q

/-- every point of the root lies in a leaf, and all pairs of vertices of that leaf are certified -/
theorem walk_leaf (T : List M) (A : Nat) (hA : Good R T A) (ok : List Nat → Bool) (t : Tr) (h : walk T A t = true)
    (hl : leaves ok t = true) (p : Nat → R) (hp : Cone (val T) t.vs p) :
    ∃ ws, ok ws = true ∧ Cone (val T) ws p ∧ ∀ u v, u ∈ ws → v ∈ ws → B (val (R := R) T u) (val T v) := by
  induction t generalizing p with
  | leaf vs =>
    simp only [walk, List.all_eq_true, Bool.and_eq_true, Nat.blt_eq] at h
    exact ⟨vs, hl, hp, fun u v hu hv => hA u v (h u hu v hv).1 (h u hu v hv).2⟩
  | node vs a b m g l r il ir =>
    simp only [leaves, Bool.and_eq_true] at hl
    simp only [walk, Bool.and_eq_true, has_iff, Nat.blt_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,ab⟩,hg⟩,da⟩,db⟩,sm⟩,i1⟩,i2⟩,w1⟩,w2⟩ := h
    have ne : a ≠ b := by intro e; subst e; simp at ab
    obtain ⟨m1,s1⟩ := into_mem i1
    obtain ⟨m2,s2⟩ := into_mem i2
    let rest := vs.filter (fun v => v ≠ a ∧ v ≠ b)
    have hp' : Cone (val T) (a :: b :: rest) p := hp.sub (by
      intro v hv
      change v ∈ vs at hv
      by_cases e1 : v = a
      · simp [e1]
      · by_cases e2 : v = b
        · simp [e2]
        · simp [rest, hv, e1, e2])
    have mid : ∀ s, ((g:Nat):R) * val T m s = ((tot (get T b) : Nat):R) * val T a s + ((tot (get T a):Nat):R) * val T b s := by
      intro s
      have := same_vw (R := R) sm s
      rw [vw_append, vw_scale, vw_scale, vw_scale] at this
      exact this
    rcases hp'.split _ _ _ (natPos g hg) (natPos _ da) (natPos _ db) mid with q|q
    · refine il w1 hl.1 p (q.sub ?_)
      intro v hv
      rcases List.mem_cons.mp hv with e|e
      · subst v; exact m1
      · rcases List.mem_cons.mp e with e|e
        · subst v; exact s1 b hb (Ne.symm ne)
        · have : v ∈ vs ∧ v ≠ a ∧ v ≠ b := by simpa [rest] using e
          exact s1 v this.1 this.2.1
    · refine ir w2 hl.2 p (q.sub ?_)
      intro v hv
      rcases List.mem_cons.mp hv with e|e
      · subst v; exact m2
      · rcases List.mem_cons.mp e with e|e
        · subst v; exact s2 a ha ne
        · have : v ∈ vs ∧ v ≠ a ∧ v ≠ b := by simpa [rest] using e
          exact s2 v this.1 this.2.2
  | star vs a b c o g x y z l r q il ir iq =>
    simp only [leaves, Bool.and_eq_true] at hl
    simp only [walk, Bool.and_eq_true, has_iff, Nat.blt_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,ab⟩,ac⟩,bc⟩,hg⟩,hx⟩,hy⟩,hz⟩,sm⟩,i1⟩,i2⟩,i3⟩,w1⟩,w2⟩,w3⟩ := h
    have nab : a ≠ b := by intro e; subst e; simp at ab
    have nac : a ≠ c := by intro e; subst e; simp at ac
    have nbc : b ≠ c := by intro e; subst e; simp at bc
    obtain ⟨m1,s1⟩ := into_mem i1
    obtain ⟨m2,s2⟩ := into_mem i2
    obtain ⟨m3,s3⟩ := into_mem i3
    let rest := vs.filter (fun v => v ≠ a ∧ v ≠ b ∧ v ≠ c)
    have hp' : Cone (val T) (a :: b :: c :: rest) p := hp.sub (by
      intro v hv
      change v ∈ vs at hv
      by_cases e1 : v = a
      · simp [e1]
      · by_cases e2 : v = b
        · simp [e2]
        · by_cases e3 : v = c
          · simp [e3]
          · simp [rest, hv, e1, e2, e3])
    have mid : ∀ s, ((g:Nat):R) * val T o s = ((x:Nat):R) * val T a s + ((y:Nat):R) * val T b s + ((z:Nat):R) * val T c s := by
      intro s
      have := same_vw (R := R) sm s
      rw [vw_append, vw_append, vw_scale, vw_scale, vw_scale, vw_scale] at this
      rw [this]; grind
    have back (d i j : Nat) (ws : List Nat) (mo : o ∈ ws) (sw : ∀ v, v ∈ vs → v ≠ d → v ∈ ws)
        (hi : i ∈ vs) (hj : j ∈ vs) (di : i ≠ d) (dj : j ≠ d) (hd : ∀ v, v ∈ rest → v ≠ d) :
        ∀ v, v ∈ o :: i :: j :: rest → v ∈ ws := by
      intro v hv
      simp only [List.mem_cons] at hv
      rcases hv with e|e|e|e
      · subst v; exact mo
      · subst v; exact sw i hi di
      · subst v; exact sw j hj dj
      · have : v ∈ vs := by have := e; simp only [rest, List.mem_filter] at this; exact this.1
        exact sw v this (hd v e)
    have hr : ∀ v, v ∈ rest → v ≠ a ∧ v ≠ b ∧ v ≠ c := by
      intro v hv; simp only [rest, List.mem_filter, decide_eq_true_eq] at hv; exact hv.2
    rcases hp'.star _ _ _ _ (natPos g hg) (natPos x hx) (natPos y hy) (natPos z hz) mid with k|k|k
    · exact il w1 hl.1.1 p (k.sub (back a b c l.vs m1 s1 hb hc (Ne.symm nab) (Ne.symm nac) (fun v hv => (hr v hv).1)))
    · exact ir w2 hl.1.2 p (k.sub (back b a c r.vs m2 s2 ha hc nab (Ne.symm nbc) (fun v hv => (hr v hv).2.1)))
    · exact iq w3 hl.2 p (k.sub (back c a b q.vs m3 s3 ha hb nac nbc (fun v hv => (hr v hv).2.2)))

/-- `Solved bs`: every nonnegative measure concentrated on the list bs satisfies B p p -/
def Solved (R : Type) [Field R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
    (bs : List Nat) : Prop :=
  ∀ p : Nat → R, (∀ s, 0 ≤ p s) → (∀ s, s ∉ bs → p s = 0) → B p p

/-- the root contains the point mass at each mask of the support -/
def root (T : List M) (bs vs : List Nat) : Bool :=
  bs.all (fun b => vs.any (fun v => same (get T v) [(b,1)]))

theorem root_cone (T : List M) (bs vs : List Nat) (h : root T bs vs = true) (p : Nat → R)
    (pos : ∀ s, 0 ≤ p s) (out : ∀ s, s ∉ bs → p s = 0) : Cone (val T) vs p := by
  have H : ∀ (l : List Nat) (p : Nat → R), (∀ s, 0 ≤ p s) → (∀ s, s ∉ l → p s = 0) →
      (∀ b, b ∈ l → b ∈ bs) → Cone (val T) vs p := by
    intro l
    induction l with
    | nil =>
      intro p _ out _
      have : p = fun _ => 0 := by funext s; exact out s (by simp)
      rw [this]; exact .zero
    | cons b l ih =>
      intro p pos out sub
      have rb := List.all_eq_true.mp h b (sub b (by simp))
      obtain ⟨v,hv,sv⟩ := List.any_eq_true.mp rb
      have e : ∀ s, (val T v s : R) = if s = b then 1 else 0 := by
        intro s
        have := same_vw (R := R) sv s
        show vw (get T v) s = _
        rw [this]; unfold vw; simp only [coef]
        by_cases q : s = b
        · simp only [if_pos q]; grind
        · simp only [if_neg q]; grind
      have c := ih (fun s => if s = b then 0 else p s) (by intro s; by_cases q : s = b <;> simp [q] <;> first | grind | exact pos s)
        (by
          intro s hs
          by_cases q : s = b
          · simp [q]
          · simp only [if_neg q]; exact out s (by simp [q, hs])) (fun b hb => sub b (by simp [hb]))
      have d := Cone.step (val := val (R := R) T) v hv (p b) (pos b) _ c
      have eq : p = fun s => p b * val T v s + (if s = b then 0 else p s) := by
        funext s; rw [e s]
        by_cases q : s = b
        · subst q; simp only [if_true]; grind
        · simp only [if_neg q]; grind
      rw [eq]; exact d
  exact H bs p pos out (fun _ h => h)

theorem leaves_true (t : Tr) : leaves (fun _ => true) t = true := by
  induction t with
  | leaf vs => rfl
  | node vs a b m g l r il ir => simp only [leaves, il, ir]; rfl
  | star vs a b c o g x y z l r q il ir iq => simp only [leaves, il, ir, iq]; rfl

theorem solve (T : List M) (A : Nat) (hA : Good R T A) (t : Tr) (bs : List Nat)
    (h : (root T bs t.vs && walk T A t) = true) : Solved R bs := by
  rw [Bool.and_eq_true] at h
  intro p pos out
  obtain ⟨ws, _, hp, H⟩ := walk_leaf T A hA (fun _ => true) t h.2 (leaves_true t) p (root_cone T bs t.vs h.1 p pos out)
  exact Cone.leaf H hp hp
#print axioms solve
end Walk
