import Init
open Lean Grind
/-! Reflective checker. `B p r` is a bilinear relation between measures p, r on the 32 subsets: there is W >= 0 with mass |p||r|, symmetrized moments, and simultaneous comparison for every admissible function f. -/
namespace Check
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

/-- sum over 0, ..., n-1 -/
def sum (n : Nat) (f : Nat → R) : R := match n with
  | 0 => 0
  | n+1 => sum n f + f n

section
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
theorem sum_add (n : Nat) (f g : Nat → R) : sum n (fun s => f s + g s) = sum n f + sum n g := by
  induction n with
  | zero => simp only [sum]; grind
  | succ n ih => simp only [sum, ih]; grind
theorem sum_mul (n : Nat) (a : R) (f : Nat → R) : sum n (fun s => a * f s) = a * sum n f := by
  induction n with
  | zero => simp only [sum]; grind
  | succ n ih => simp only [sum, ih]; grind
theorem sum_congr (n : Nat) (f g : Nat → R) (h : ∀ s, s < n → f s = g s) : sum n f = sum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum]; rw [ih (fun s hs => h s (by omega)), h n (by omega)]
theorem sum_zero (n : Nat) : sum n (fun _ => (0:R)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum, ih]; grind
theorem sum_single (n k : Nat) (hk : k < n) (a : R) (g : Nat → R) :
    sum n (fun s => (if s = k then a else 0) * g s) = a * g k := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sum]
    by_cases e : n = k
    · subst n
      rw [sum_congr k _ (fun _ => 0) (by intro s hs; rw [if_neg (by omega)]; grind), sum_zero]
      simp only [if_true]; grind
    · rw [ih (by omega), if_neg e]; grind
end

/-- indicator of bit i -/
def X (i s : Nat) : R := if s.testBit i then 1 else 0
/-- integral of f against the measure p -/
def E (p f : Nat → R) : R := sum 32 (fun s => p s * f s)
abbrev one : Nat → R := fun _ => 1

/-- admissible functions: nonnegative at the empty set, monotone and submodular on the cube -/
structure Adm (f : Nat → R) : Prop where
  zero : 0 ≤ f 0
  top : ∀ i, i < 5 → f (31 ^^^ 2^i) ≤ f 31
  sub : ∀ i j A, i < j → j < 5 → A < 32 → A.testBit i = false → A.testBit j = false →
    f A + f (A ||| 2^i ||| 2^j) ≤ f (A ||| 2^i) + f (A ||| 2^j)

def B (p r : Nat → R) : Prop := ∃ W : Nat → R, (∀ s, 0 ≤ W s) ∧
  E W one = E p one * E r one ∧
  (∀ i, i < 5 → 2 * E W (X i) = E r one * E p (X i) + E p one * E r (X i)) ∧
  (∀ i j, i < j → j < 5 → 2 * E W (fun s => X i s * X j s) =
     E p (X i) * E r (X j) + E p (X j) * E r (X i)) ∧
  ∀ f, Adm f → 311 * (E r one * E p f + E p one * E r f) ≤ 832 * E W f

section
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
theorem E_add (p q f : Nat → R) : E (fun s => p s + q s) f = E p f + E q f := by
  unfold E; rw [← sum_add]; exact congrArg _ (by funext s; grind)
theorem E_mul (a : R) (p f : Nat → R) : E (fun s => a * p s) f = a * E p f := by
  unfold E; rw [← sum_mul]; exact congrArg _ (by funext s; grind)
theorem E_zero (f : Nat → R) : E (fun _ => 0) f = 0 := by
  unfold E; rw [sum_congr 32 _ (fun _ => 0) (by intro s _; grind), sum_zero]
theorem E_addr (p f g : Nat → R) : E p (fun s => f s + g s) = E p f + E p g := by
  unfold E; rw [← sum_add]; exact congrArg _ (by funext s; grind)
theorem E_mulr (a : R) (p f : Nat → R) : E p (fun s => a * f s) = a * E p f := by
  unfold E; rw [← sum_mul]; exact congrArg _ (by funext s; grind)
end

theorem B_symm {p r : Nat → R} (h : B p r) : B r p := by
  obtain ⟨W,a,b,c,d,e⟩ := h
  refine ⟨W,a,by grind,?_,?_,?_⟩
  · intro i hi; have := c i hi; grind
  · intro i j ij hj; have := d i j ij hj; grind
  · intro f hf; have := e f hf; grind

theorem B_zero (r : Nat → R) : B (fun _ => 0) r := by
  refine ⟨fun _ => 0, fun _ => by grind, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp only [E_zero] <;> grind

theorem B_step {p q r : Nat → R} (t : R) (ht : 0 ≤ t) (h : B p r) (l : B q r) :
    B (fun s => t * p s + q s) r := by
  obtain ⟨W,a,b,c,d,e⟩ := h
  obtain ⟨V,a',b',c',d',e'⟩ := l
  refine ⟨fun s => t * W s + V s,?_,?_,?_,?_,?_⟩
  · intro s; have := OrderedRing.mul_nonneg ht (a s); have := a' s; grind
  · simp only [E_add (fun s => t * _) _, E_mul, b, b']; grind
  · intro i hi; have := c i hi; have := c' i hi
    simp only [E_add (fun s => t * _) _, E_mul]; grind
  · intro i j ij hj; have := d i j ij hj; have := d' i j ij hj
    simp only [E_add (fun s => t * _) _, E_mul]; grind
  · intro f hf
    have h1 := OrderedRing.mul_le_mul_of_nonneg_left (e f hf) ht
    have h2 := e' f hf
    simp only [E_add (fun s => t * _) _, E_mul]; grind

/-- cone of nonnegative combinations of a list of measures -/
inductive Cone {V : Type} (val : V → Nat → R) (vs : List V) : (Nat → R) → Prop
  | zero : Cone val vs (fun _ => 0)
  | step (v : V) (hv : v ∈ vs) (t : R) (ht : 0 ≤ t) (p : Nat → R) (h : Cone val vs p) :
      Cone val vs (fun s => t * val v s + p s)

variable {V : Type} {val : V → Nat → R}
theorem Cone.sub {vs ws : List V} (h : ∀ v, v ∈ vs → v ∈ ws) {p : Nat → R}
    (c : Cone val vs p) : Cone val ws p := by
  induction c with
  | zero => exact .zero
  | step v hv t ht p _ ih => exact .step v (h v hv) t ht p ih

theorem Cone.leaf {vs : List V} (H : ∀ u v, u ∈ vs → v ∈ vs → B (val u) (val v))
    {p r : Nat → R} (hp : Cone val vs p) (hr : Cone val vs r) : B p r := by
  have one (v : V) (hv : v ∈ vs) : B (val v) r := by
    induction hr with
    | zero => exact B_symm (B_zero _)
    | step u hu t ht q _ ih => exact B_symm (B_step t ht (B_symm (H v u hv hu)) (B_symm ih))
  induction hp with
  | zero => exact B_zero _
  | step v hv t ht p _ ih => exact B_step t ht (one v hv) ih

/-- split off the coefficient of the head -/
theorem Cone.head {a : V} {vs : List V} {p : Nat → R} (h : Cone val (a :: vs) p) :
    ∃ (x : R) (r : Nat → R), 0 ≤ x ∧ Cone val vs r ∧ ∀ s, p s = x * val a s + r s := by
  induction h with
  | zero => exact ⟨0,fun _ => 0,by grind,.zero,by intro s; grind⟩
  | step v hv t ht p _ ih =>
    obtain ⟨x,r,hx,hr,e⟩ := ih
    rcases List.mem_cons.mp hv with q|q
    · subst v; exact ⟨t+x,r,by grind,hr,by intro s; have := e s; grind⟩
    · exact ⟨x,_,hx,.step v q t ht r hr,by intro s; have := e s; grind⟩

theorem ratio (x d : R) (hx : 0 ≤ x) (hd : 0 < d) : ∃ r, 0 ≤ r ∧ d*r=x := by
  have e := Field.mul_inv_cancel (show d ≠ 0 by grind)
  have hi : 0 ≤ d⁻¹ := by
    apply Classical.byContradiction
    intro hn
    have hp := OrderedRing.mul_pos hd (show 0 < -d⁻¹ by grind)
    grind
  exact ⟨x*d⁻¹,OrderedRing.mul_nonneg hx hi,by grind⟩

/-- bisection: g m = e a + d b with g, d, e > 0 -/
theorem Cone.split {a b m : V} {vs : List V} {p : Nat → R} (h : Cone val (a :: b :: vs) p)
    (g d e : R) (hg : 0 < g) (hd : 0 < d) (he : 0 < e)
    (mid : ∀ s, g * val m s = e * val a s + d * val b s) :
    Cone val (m :: b :: vs) p ∨ Cone val (m :: a :: vs) p := by
  obtain ⟨x,q,hx,hq,e1⟩ := h.head
  obtain ⟨y,r,hy,hr,e2⟩ := hq.head
  obtain ⟨u,hu,eu⟩ := ratio x e hx he
  obtain ⟨w,hw,ew⟩ := ratio y d hy hd
  by_cases c : u ≤ w
  · left
    have k := OrderedRing.mul_nonneg (show 0 ≤ d by grind) (show 0 ≤ w - u by grind)
    have k' := OrderedRing.mul_nonneg hu (show 0 ≤ g by grind)
    have hr' : Cone val (m :: b :: vs) r := hr.sub (by intro v hv; simp [hv])
    have c1 := Cone.step (val := val) (vs := m :: b :: vs) b (by simp) (d*(w-u)) k r hr'
    have c2 := Cone.step (val := val) (vs := m :: b :: vs) m (by simp) (u*g) k' _ c1
    have eq : p = fun s => u*g * val m s + (d*(w-u) * val b s + r s) := by
      funext s; have := mid s; rw [e1 s, e2 s]; grind
    rw [eq]; exact c2
  · right
    have k := OrderedRing.mul_nonneg (show 0 ≤ e by grind) (show 0 ≤ u - w by grind)
    have k' := OrderedRing.mul_nonneg hw (show 0 ≤ g by grind)
    have hr' : Cone val (m :: a :: vs) r := hr.sub (by intro v hv; simp [hv])
    have c1 := Cone.step (val := val) (vs := m :: a :: vs) a (by simp) (e*(u-w)) k r hr'
    have c2 := Cone.step (val := val) (vs := m :: a :: vs) m (by simp) (w*g) k' _ c1
    have eq : p = fun s => w*g * val m s + (e*(u-w) * val a s + r s) := by
      funext s; have := mid s; rw [e1 s, e2 s]; grind
    rw [eq]; exact c2

/-- star: an interior point o of a triangle a, b, c -/
theorem Cone.star {a b c o : V} {vs : List V} {p : Nat → R} (h : Cone val (a :: b :: c :: vs) p)
    (g x y z : R) (hg : 0 < g) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (mid : ∀ s, g * val o s = x * val a s + y * val b s + z * val c s) :
    Cone val (o :: b :: c :: vs) p ∨ Cone val (o :: a :: c :: vs) p ∨ Cone val (o :: a :: b :: vs) p := by
  obtain ⟨x',q,hx',hq,e1⟩ := h.head
  obtain ⟨y',q',hy',hq',e2⟩ := hq.head
  obtain ⟨z',r,hz',hr,e3⟩ := hq'.head
  obtain ⟨u,hu,eu⟩ := ratio x' x hx' hx
  obtain ⟨v,hv,ev⟩ := ratio y' y hy' hy
  obtain ⟨w,hw,ew⟩ := ratio z' z hz' hz
  have two (i j : V) (l : R) (ci cj : R) (h1 : 0 ≤ l) (h2 : 0 ≤ ci) (h3 : 0 ≤ cj)
      (eq : ∀ s, p s = l * g * val o s + (ci * val i s + (cj * val j s + r s))) :
      Cone val (o :: i :: j :: vs) p := by
    have hr' : Cone val (o :: i :: j :: vs) r := hr.sub (by intro v hv; simp [hv])
    have c1 := Cone.step (val := val) (vs := o :: i :: j :: vs) j (by simp) cj h3 r hr'
    have c2 := Cone.step (val := val) (vs := o :: i :: j :: vs) i (by simp) ci h2 _ c1
    have c3 := Cone.step (val := val) (vs := o :: i :: j :: vs) o (by simp) (l*g)
      (OrderedRing.mul_nonneg h1 (by grind)) _ c2
    have : p = _ := funext eq
    rw [this]; exact c3
  have nn (k t : R) (h1 : 0 < k) (h2 : 0 ≤ t) : 0 ≤ k*t := OrderedRing.mul_nonneg (by grind) h2
  by_cases c1 : u ≤ v
  · by_cases c2 : u ≤ w
    · left
      refine two b c u (y*(v-u)) (z*(w-u)) hu (nn _ _ hy (by grind)) (nn _ _ hz (by grind)) ?_
      intro s; have := mid s; have := e1 s; have := e2 s; have := e3 s; grind
    · right; right
      refine two a b w (x*(u-w)) (y*(v-w)) hw (nn _ _ hx (by grind)) (nn _ _ hy (by grind)) ?_
      intro s; have := mid s; have := e1 s; have := e2 s; have := e3 s; grind
  · by_cases c2 : v ≤ w
    · right; left
      refine two a c v (x*(u-v)) (z*(w-v)) hv (nn _ _ hx (by grind)) (nn _ _ hz (by grind)) ?_
      intro s; have := mid s; have := e1 s; have := e2 s; have := e3 s; grind
    · right; right
      refine two a b w (x*(u-w)) (y*(v-w)) hw (nn _ _ hx (by grind)) (nn _ _ hy (by grind)) ?_
      intro s; have := mid s; have := e1 s; have := e2 s; have := e3 s; grind
end Check
