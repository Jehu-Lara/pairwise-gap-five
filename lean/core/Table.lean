import Check
open Lean Grind Check
/-! From tables of integers to the bilinear relation `B`. Everything that is evaluated is arithmetic in `Nat`. -/
namespace Table
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

/-- measure with natural weights: pairs (mask, weight) -/
abbrev M := List (Nat × Nat)
def coef : M → Nat → Nat
  | [], _ => 0
  | (t,x)::l, s => (if s = t then x else 0) + coef l s
def lin : M → (Nat → R) → R
  | [], _ => 0
  | (t,x)::l, f => (x:R) * f t + lin l f
def linN : M → (Nat → Nat) → Nat
  | [], _ => 0
  | (t,x)::l, g => x * g t + linN l g
def small : M → Bool
  | [] => true
  | (t,_)::l => Nat.blt t 32 && small l
def vw (l : M) : Nat → R := fun s => ((coef l s : Nat) : R)
def scale (c : Nat) : M → M
  | [] => []
  | (t,x)::l => (t,c*x) :: scale c l
def bit (i s : Nat) : Nat := s / 2^i % 2

theorem small_cons {t x : Nat} {l : M} (h : small ((t,x)::l) = true) : t < 32 ∧ small l = true := by
  simpa [small, Nat.blt_eq] using h

theorem E_vw (l : M) (h : small l = true) (f : Nat → R) : E (vw l) f = lin l f := by
  induction l with
  | nil =>
    unfold E vw
    rw [sum_congr 32 _ (fun _ => 0) (by intro s _; simp only [coef]; grind), sum_zero]; rfl
  | cons a l ih =>
    obtain ⟨t,x⟩ := a
    obtain ⟨ht,hl⟩ := small_cons h
    have e : (vw ((t,x)::l) : Nat → R) = fun s => (if s = t then (x:R) else 0) + vw l s := by
      funext s; simp only [vw, coef, Semiring.natCast_add]
      by_cases q : s = t
      · simp only [if_pos q]
      · simp only [if_neg q]; grind
    rw [e, E_add, ih hl]
    simp only [E, lin]
    rw [sum_single 32 t ht]

theorem lin_scale (c : Nat) (l : M) (f : Nat → R) : lin (scale c l) f = (c:R) * lin l f := by
  induction l with
  | nil => simp only [scale, lin]; grind
  | cons a l ih => obtain ⟨t,x⟩ := a; simp only [scale, lin, ih, Semiring.natCast_mul]; grind
theorem lin_append (l m : M) (f : Nat → R) : lin (l ++ m) f = lin l f + lin m f := by
  induction l with
  | nil => simp only [List.nil_append, lin]; grind
  | cons a l ih => obtain ⟨t,x⟩ := a; simp only [List.cons_append, lin, ih]; grind
theorem lin_cast (l : M) (g : Nat → Nat) : lin l (fun s => ((g s : Nat) : R)) = ((linN l g : Nat) : R) := by
  induction l with
  | nil => simp only [lin, linN]; grind
  | cons a l ih => obtain ⟨t,x⟩ := a; simp only [lin, linN, ih, Semiring.natCast_add, Semiring.natCast_mul]
theorem small_scale (c : Nat) (l : M) : small (scale c l) = small l := by
  induction l with
  | nil => rfl
  | cons a l ih => obtain ⟨t,x⟩ := a; simp only [scale, small, ih]
theorem small_append (l m : M) : small (l ++ m) = (small l && small m) := by
  induction l with
  | nil => rfl
  | cons a l ih => obtain ⟨t,x⟩ := a; simp only [List.cons_append, small, ih, Bool.and_assoc]

theorem bit_testBit (i s : Nat) : bit i s = if s.testBit i then 1 else 0 := by
  unfold bit
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : s / 2^i % 2 = 1
  · simp [h]
  · simp [h]; omega
theorem X_bit (i s : Nat) : (X i s : R) = ((bit i s : Nat) : R) := by
  rw [bit_testBit]; unfold X
  by_cases h : s.testBit i <;> simp [h] <;> grind

/-- packing in base 2^64: equality of one large integer is equality of the 32 coefficients -/
def pk : M → Nat
  | [] => 0
  | (t,x)::l => x * 2^(64*t) + pk l
def tot : M → Nat
  | [] => 0
  | (_,x)::l => x + tot l
def P (c : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => P c n + c n * 2^(64*n)

theorem P_add (c d : Nat → Nat) (n : Nat) : P (fun s => c s + d s) n = P c n + P d n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [P, ih, Nat.add_mul]; omega
theorem P_single (t x n : Nat) : P (fun s => if s = t then x else 0) n = if t < n then x * 2^(64*t) else 0 := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    simp only [P, ih]
    by_cases a : t < n
    · rw [if_pos a, if_neg (by omega), if_pos (by omega)]; omega
    · by_cases b : n = t
      · subst b; simp
      · rw [if_neg a, if_neg b, if_neg (by omega)]; omega
theorem P_zero (n : Nat) : P (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [P, ih]; omega
theorem pk_P (l : M) (h : small l = true) : pk l = P (coef l) 32 := by
  induction l with
  | nil => exact (P_zero 32).symm
  | cons a l ih =>
    obtain ⟨t,x⟩ := a
    obtain ⟨ht,hl⟩ := small_cons h
    have : coef ((t,x)::l) = fun s => (if s = t then x else 0) + coef l s := by funext s; rfl
    rw [this, P_add, P_single, if_pos ht, ← ih hl, pk]
theorem P_lt (c : Nat → Nat) (hc : ∀ s, c s < 2^64) (n : Nat) : P c n < 2^(64*n) := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    have h1 : c n * 2^(64*n) ≤ (2^64 - 1) * 2^(64*n) := Nat.mul_le_mul_right _ (by have := hc n; omega)
    have h2 : 2^(64*(n+1)) = 2^64 * 2^(64*n) := by rw [← Nat.pow_add]; congr 1; omega
    have h3 : (2^64 - 1) * 2^(64*n) + 2^(64*n) = 2^64 * 2^(64*n) := by
      rw [← Nat.succ_mul]
    simp only [P]; omega
theorem P_inj (c d : Nat → Nat) (hc : ∀ s, c s < 2^64) (hd : ∀ s, d s < 2^64) (n : Nat)
    (h : P c n = P d n) : ∀ s, s < n → c s = d s := by
  induction n with
  | zero => intro s hs; omega
  | succ n ih =>
    have hp : 0 < 2^(64*n) := Nat.pos_of_ne_zero (by simp)
    have a : ∀ e : Nat → Nat, (∀ s, e s < 2^64) → P e (n+1) / 2^(64*n) = e n := by
      intro e he
      simp only [P]
      rw [Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt (P_lt e he n)]; omega
    have top : c n = d n := by rw [← a c hc, ← a d hd, h]
    have low : P c n = P d n := by simp only [P, top] at h; omega
    intro s hs
    by_cases q : s = n
    · subst q; exact top
    · exact ih low s (by omega)
theorem coef_le (l : M) (s : Nat) : coef l s ≤ tot l := by
  induction l with
  | nil => simp [coef, tot]
  | cons a l ih => obtain ⟨t,x⟩ := a; simp only [coef, tot]; split <;> omega

def same (l m : M) : Bool :=
  small l && small m && Nat.blt (tot l) (2^64) && Nat.blt (tot m) (2^64) && Nat.beq (pk l) (pk m)
theorem coef_big (l : M) (h : small l = true) (s : Nat) (hs : 32 ≤ s) : coef l s = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨t,x⟩ := a
    obtain ⟨ht,hl⟩ := small_cons h
    simp only [coef, ih hl]; rw [if_neg (by omega)]
theorem same_coef {l m : M} (h : same l m = true) : ∀ s, coef l s = coef m s := by
  simp only [same, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ := h
  rw [pk_P l a, pk_P m b] at e
  intro s
  by_cases q : s < 32
  · exact P_inj _ _ (fun s => Nat.lt_of_le_of_lt (coef_le l s) c)
      (fun s => Nat.lt_of_le_of_lt (coef_le m s) d) 32 e s q
  · rw [coef_big l a s (by omega), coef_big m b s (by omega)]
theorem same_lin {l m : M} (h : same l m = true) (f : Nat → R) : lin l f = lin m f := by
  have k := same_coef h
  simp only [same, Bool.and_eq_true] at h
  rw [← E_vw l h.1.1.1.1 f, ← E_vw m h.1.1.1.2 f]
  unfold E vw; simp only [k]

/-- record: measures u, v with masses d, e; output w; rows of monotonicity and submodularity -/
structure Rec where
  u : Nat
  v : Nat
  d : Nat
  e : Nat
  k : Nat
  w : M
  tp : List (Nat × Nat)
  sb : List (Nat × Nat × Nat × Nat)

def tpos : List (Nat × Nat) → M
  | [] => []
  | (_,m)::l => (31,m) :: tpos l
def tneg : List (Nat × Nat) → M
  | [] => []
  | (i,m)::l => (31 ^^^ 2^i,m) :: tneg l
def spos : List (Nat × Nat × Nat × Nat) → M
  | [] => []
  | (i,j,A,m)::l => (A ||| 2^i,m) :: (A ||| 2^j,m) :: spos l
def sneg : List (Nat × Nat × Nat × Nat) → M
  | [] => []
  | (i,j,A,m)::l => (A,m) :: (A ||| 2^i ||| 2^j,m) :: sneg l
def tok : List (Nat × Nat) → Bool
  | [] => true
  | (i,_)::l => Nat.blt i 5 && tok l
def sok : List (Nat × Nat × Nat × Nat) → Bool
  | [] => true
  | (i,j,A,_)::l => Nat.blt i j && Nat.blt j 5 && Nat.blt A 32 && Nat.beq (bit i A) 0 && Nat.beq (bit j A) 0 && sok l

theorem natNonneg (n : Nat) : (0:R) ≤ (n:R) := OrderedRing.natCast_nonneg

theorem natPos (n : Nat) (h : 0 < n) : (0:R) < (n:R) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  have := natNonneg (R := R) m
  have q : (0:R) < 1 := OrderedRing.zero_lt_one
  rw [Semiring.natCast_add]
  grind
theorem top_le {f : Nat → R} (hf : Adm f) (l : List (Nat × Nat)) (h : tok l = true) :
    lin (tneg l) f ≤ lin (tpos l) f := by
  induction l with
  | nil => simp only [tneg, tpos]; grind
  | cons a l ih =>
    obtain ⟨i,m⟩ := a
    simp only [tok, Bool.and_eq_true, Nat.blt_eq] at h
    have q := OrderedRing.mul_le_mul_of_nonneg_left (hf.top i h.1) (natNonneg (R := R) m)
    have := ih h.2
    simp only [tneg, tpos, lin]; grind
theorem bit0 {i A : Nat} (h : bit i A = 0) : A.testBit i = false := by
  rw [bit_testBit] at h
  cases q : A.testBit i
  · rfl
  · rw [q] at h; simp at h
theorem sub_le {f : Nat → R} (hf : Adm f) (l : List (Nat × Nat × Nat × Nat)) (h : sok l = true) :
    lin (sneg l) f ≤ lin (spos l) f := by
  induction l with
  | nil => simp only [sneg, spos]; grind
  | cons a l ih =>
    obtain ⟨i,j,A,m⟩ := a
    simp only [sok, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
    obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,k⟩ := h
    have q := OrderedRing.mul_le_mul_of_nonneg_left (hf.sub i j A a b c (bit0 d) (bit0 e)) (natNonneg (R := R) m)
    have := ih k
    simp only [sneg, spos, lin]; grind

def get (T : List M) (i : Nat) : M := T.getD i []
def pairs5 : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

def moments (u v w : M) (d e k : Nat) : Bool :=
  [0,1,2,3,4].all (fun i => Nat.beq (linN w (bit i)) (416*k*(e * linN u (bit i) + d * linN v (bit i)))) &&
  pairs5.all (fun q => Nat.beq (linN w (fun s => bit q.1 s * bit q.2 s))
    (416*k*(linN u (bit q.1) * linN v (bit q.2) + linN u (bit q.2) * linN v (bit q.1))))

def chk (T : List M) (r : Rec) : Bool :=
  Nat.blt 0 r.k && Nat.blt r.u 256 && Nat.blt r.v 256 &&
  Nat.beq (tot (get T r.u)) r.d && Nat.beq (tot (get T r.v)) r.e &&
  small (get T r.u) && small (get T r.v) && Nat.beq (tot r.w) (832*r.d*r.e*r.k) &&
  moments (get T r.u) (get T r.v) r.w r.d r.e r.k && tok r.tp && sok r.sb &&
  same (r.w ++ (tneg r.tp ++ sneg r.sb))
    (scale (311*r.k*r.e) (get T r.u) ++ (scale (311*r.k*r.d) (get T r.v) ++
      ((0,210*r.d*r.e*r.k) :: (tpos r.tp ++ spos r.sb))))

theorem lin_one (l : M) : lin l (one : Nat → R) = ((tot l : Nat) : R) := by
  induction l with
  | nil => simp only [lin, tot]; grind
  | cons a l ih => obtain ⟨t,x⟩ := a; simp only [lin, tot, ih, Semiring.natCast_add]; grind

theorem chk_B (T : List M) (r : Rec) (h : chk T r = true) :
    B (R := R) (vw (get T r.u)) (vw (get T r.v)) := by
  simp only [chk, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk,_⟩,_⟩,hd⟩,he⟩,su⟩,sv⟩,hw⟩,hm⟩,ht⟩,hs⟩,hc⟩ := h
  generalize get T r.u = u at *
  generalize get T r.v = v at *
  have sw : small r.w = true := by
    simp only [same, Bool.and_eq_true, small_append] at hc
    exact hc.1.1.1.1.1
  have hkR : (0:R) < ((832 * r.k : Nat) : R) := by
    exact natPos (832 * r.k) (by omega)
  obtain ⟨c,c0,cc⟩ := ratio (1:R) ((832 * r.k : Nat) : R) (by grind) hkR
  have cc' : 832 * (r.k : R) * c = 1 := by rw [Semiring.natCast_mul] at cc; grind
  simp only [moments, Bool.and_eq_true, List.all_eq_true, Nat.beq_eq] at hm
  obtain ⟨m1,m2⟩ := hm
  have hX (l : M) (sl : small l = true) (i : Nat) : E (R := R) (vw l) (X i) = ((linN l (bit i) : Nat) : R) := by
    rw [E_vw l sl, ← lin_cast]; congr 1; funext s; exact X_bit i s
  have hXX (l : M) (sl : small l = true) (i j : Nat) :
      E (R := R) (vw l) (fun s => X i s * X j s) = ((linN l (fun s => bit i s * bit j s) : Nat) : R) := by
    rw [E_vw l sl, ← lin_cast]; congr 1; funext s
    rw [X_bit, X_bit, Semiring.natCast_mul]
  refine ⟨fun s => c * vw r.w s,?_,?_,?_,?_,?_⟩
  · intro s; exact OrderedRing.mul_nonneg c0 (natNonneg _)
  · rw [E_mul, E_vw _ sw, E_vw _ su, E_vw _ sv, lin_one, lin_one, lin_one, hw, hd, he]
    simp only [Semiring.natCast_mul]; grind
  · intro i hi
    have a := m1 i (by simp; omega)
    rw [E_mul, hX _ sw, hX _ su, hX _ sv, a, E_vw _ su, E_vw _ sv, lin_one, lin_one, hd, he]
    simp only [Semiring.natCast_mul, Semiring.natCast_add]; grind
  · intro i j ij hj
    have mem : (i,j) ∈ pairs5 := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases ‹i = 0 ∨ _› with q|q|q|q <;> rcases this with p|p|p|p <;> subst q <;> subst p <;>
        first | (exfalso; omega) | decide
    have a := m2 (i,j) mem
    simp only at a
    rw [E_mul, hXX _ sw, hX _ su, hX _ sv, hX _ su, hX _ sv, a]
    simp only [Semiring.natCast_mul, Semiring.natCast_add]; grind
  · intro f hf
    have a := same_lin (R := R) hc f
    have t1 := top_le hf r.tp ht
    have t2 := sub_le hf r.sb hs
    have z := OrderedRing.mul_nonneg (natNonneg (R := R) (210*r.d*r.e*r.k)) hf.zero
    simp only [lin_append, lin_scale, lin] at a
    rw [E_mul, E_vw _ sw, E_vw _ su, E_vw _ sv, E_vw _ su, E_vw _ sv, lin_one, lin_one, hd, he]
    have main : 311 * (r.k:R) * ((r.e:R) * lin u f + (r.d:R) * lin v f) ≤ lin r.w f := by
      simp only [Semiring.natCast_mul] at a z ⊢
      grind
    have fin := OrderedRing.mul_le_mul_of_nonneg_left main c0
    clear a t1 t2 z main m1 m2 hX hXX
    generalize lin u f = a at *
    generalize lin v f = b at *
    generalize lin r.w f = g at *
    have e1 : 311 * ((r.e:R) * a + (r.d:R) * b) = 832 * (c * (311 * (r.k:R) * ((r.e:R) * a + (r.d:R) * b))) := by
      have := congrArg (fun z : R => z * (311 * ((r.e:R) * a + (r.d:R) * b))) cc'
      grind
    rw [e1]
    generalize c * (311 * (r.k:R) * ((r.e:R) * a + (r.d:R) * b)) = p at *
    grind
#print axioms chk_B
end Table
