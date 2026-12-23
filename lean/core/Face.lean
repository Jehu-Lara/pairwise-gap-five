import Sharp
open Lean Grind Check Table Walk Main Sharp
/-! The two extremal vertices. An admissible function that is tight there is a multiple of `g`, the number of the sets {0,1,2}, {0,1,3}, {0,4,2}, {0,4,3} that meet s. -/
namespace Face
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

def g (s : Nat) : Nat := ([0, 4, 2, 4, 2, 4, 3, 4, 2, 4, 3, 4, 4, 4, 4, 4, 2, 4, 4, 4, 3, 4, 4, 4, 3, 4, 4, 4, 4, 4, 4, 4]).getD s 0

theorem tops {f : Nat → R} (hf : Adm f) (l : List (Nat × Nat)) (h : tok l = true) (e : lin (tpos l) f ≤ lin (tneg l) f) :
    ∀ a, a ∈ l → 0 < a.2 → f 31 = f (31 ^^^ 2^a.1) := by
  induction l with
  | nil => intro a ha; simp at ha
  | cons b l ih =>
    obtain ⟨i,m⟩ := b
    simp only [tok, Bool.and_eq_true, Nat.blt_eq] at h
    have q := hf.top i h.1
    have q' := OrderedRing.mul_le_mul_of_nonneg_left q (natNonneg (R := R) m)
    have t := top_le hf l h.2
    simp only [tneg, tpos, lin] at e
    intro a ha pa
    rcases List.mem_cons.mp ha with c|c
    · subst a
      have := pos_of_mul (natPos (R := R) m pa) (x := f 31 - f (31 ^^^ 2^i)) (by grind)
      show f 31 = f (31 ^^^ 2^i)
      grind
    · exact ih h.2 (by grind) a c pa
theorem subs {f : Nat → R} (hf : Adm f) (l : List (Nat × Nat × Nat × Nat)) (h : sok l = true) (e : lin (spos l) f ≤ lin (sneg l) f) :
    ∀ a, a ∈ l → 0 < a.2.2.2 → f a.2.2.1 + f (a.2.2.1 ||| 2^a.1 ||| 2^a.2.1) = f (a.2.2.1 ||| 2^a.1) + f (a.2.2.1 ||| 2^a.2.1) := by
  induction l with
  | nil => intro a ha; simp at ha
  | cons b l ih =>
    obtain ⟨i,j,A,m⟩ := b
    simp only [sok, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
    obtain ⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,k⟩ := h
    have q := hf.sub i j A h1 h2 h3 (bit0 h4) (bit0 h5)
    have q' := OrderedRing.mul_le_mul_of_nonneg_left q (natNonneg (R := R) m)
    have t := sub_le hf l k
    simp only [sneg, spos, lin] at e
    intro a ha pa
    rcases List.mem_cons.mp ha with c|c
    · subst a
      have := pos_of_mul (natPos (R := R) m pa) (x := f (A ||| 2^i) + f (A ||| 2^j) - f A - f (A ||| 2^i ||| 2^j)) (by grind)
      show f A + f (A ||| 2^i ||| 2^j) = f (A ||| 2^i) + f (A ||| 2^j)
      grind
    · exact ih k (by grind) a c pa

def law (u w : M) (k : Nat) : Bool := small u && small w && Nat.blt 0 k && Nat.beq (tot w) (832 * tot u * tot u * k) && moments u u w (tot u) (tot u) k
/-- a tight function gives no more to any pairwise independent law -/
theorem tight_le {u w : M} {k : Nat} (h : law u w k = true) {f : Nat → R} (T : Tight (vw u) f) :
    lin w f ≤ ((622 * k * tot u : Nat) : R) * lin u f := by
  simp only [law, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨su,sw⟩,hk⟩,hw⟩,hm⟩ := h
  obtain ⟨c,c0,cc⟩ := unit832 (R := R) k hk
  have q := T _ (C_of_tables u w su sw k hk hw hm c c0 cc)
  rw [E_mul, E_vw _ sw, E_vw _ su, E_vw _ su, lin_one] at q
  have r := OrderedRing.mul_le_mul_of_nonneg_left q (natNonneg (R := R) k)
  have e : (k:R) * (832 * (c * lin w f)) = lin w f := by
    have := congrArg (fun z : R => z * lin w f) cc
    grind
  rw [e] at r
  simp only [Semiring.natCast_mul]; grind

theorem rows {u w : M} {k : Nat} {tp : List (Nat × Nat)} {sb : List (Nat × Nat × Nat × Nat)} (h : law u w k = true)
    (ht : tok tp = true) (hs : sok sb = true) (hc : same (w ++ (tneg tp ++ sneg sb))
      (scale (622*k*tot u) u ++ ((0,210*tot u*tot u*k) :: (tpos tp ++ spos sb))) = true) (pu : 0 < tot u)
    {f : Nat → R} (hf : Adm f) (T : Tight (vw u) f) :
    f 0 = 0 ∧ lin w f = ((622 * k * tot u : Nat) : R) * lin u f ∧ (∀ a, a ∈ tp → 0 < a.2 → f 31 = f (31 ^^^ 2^a.1)) ∧
    ∀ a, a ∈ sb → 0 < a.2.2.2 → f a.2.2.1 + f (a.2.2.1 ||| 2^a.1 ||| 2^a.2.1) = f (a.2.2.1 ||| 2^a.1) + f (a.2.2.1 ||| 2^a.2.1) := by
  have q := tight_le h T
  simp only [law, Bool.and_eq_true, Nat.blt_eq] at h
  have hk := h.1.1.2
  have a := same_lin (R := R) hc f
  simp only [lin_append, lin_scale, lin] at a
  have t1 := top_le hf tp ht
  have t2 := sub_le hf sb hs
  have z := OrderedRing.mul_nonneg (natNonneg (R := R) (210*tot u*tot u*k)) hf.zero
  have z0 := hf.zero
  have p := natPos (R := R) (210*tot u*tot u*k) (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) pu) pu) hk)
  generalize ((210*tot u*tot u*k : Nat) : R) = K at *
  generalize ((622*k*tot u : Nat) : R) * lin u f = Z at *
  refine ⟨?_, by grind, tops hf tp ht (by grind), subs hf sb hs (by grind)⟩
  have := pos_of_mul p (x := f 0) (by grind)
  grind
def o1 : M := [(1, 9), (12, 10), (18, 7)]
def w1 : M := [(1, 100400), (2, 42912), (4, 84384), (5, 1728), (6, 14664), (7, 8840), (8, 84384), (9, 1728), (10, 14664), (11, 8840), (12, 27728), (15, 20736), (16, 42912), (18, 26768), (20, 14664), (21, 8840), (24, 14664), (25, 8840), (29, 20736), (31, 14000)]
def tp1 : List (Nat × Nat) := [(0, 49140), (1, 38220), (2, 54600), (3, 54600), (4, 38220)]
def sb1 : List (Nat × Nat × Nat × Nat) := [(0, 1, 12, 2688), (0, 1, 28, 32256), (0, 2, 18, 2220), (0, 2, 26, 26640), (0, 3, 18, 2220), (0, 3, 22, 26640), (0, 4, 12, 2688), (0, 4, 14, 32256), (1, 2, 1, 4388), (1, 2, 9, 2660), (1, 2, 17, 16272), (1, 2, 25, 11260), (1, 3, 1, 2040), (1, 3, 5, 2660), (1, 3, 17, 2660), (1, 3, 21, 27220), (1, 4, 0, 47424), (1, 4, 1, 22332), (1, 4, 4, 10152), (1, 4, 5, 3340), (1, 4, 8, 10152), (1, 4, 9, 8040), (1, 4, 12, 34080), (1, 4, 13, 13356), (2, 3, 0, 94536), (2, 3, 1, 3340), (2, 3, 2, 4512), (2, 3, 3, 24740), (2, 3, 16, 4512), (2, 3, 17, 16448), (2, 3, 18, 34572), (2, 3, 19, 5060), (2, 4, 1, 2660), (2, 4, 3, 2660), (2, 4, 9, 3340), (2, 4, 11, 25920), (3, 4, 1, 10388), (3, 4, 3, 1360), (3, 4, 5, 2660), (3, 4, 7, 20172)]
def p10 : M := [(1, 100400), (2, 42912), (4, 83384), (5, 2728), (6, 15664), (7, 7840), (8, 85384), (9, 728), (10, 13664), (11, 9840), (12, 27728), (15, 20736), (16, 42912), (18, 26768), (20, 14664), (21, 8840), (24, 14664), (25, 8840), (29, 20736), (31, 14000)]
def m10 : M := [(1, 100400), (2, 42912), (4, 85384), (5, 728), (6, 13664), (7, 9840), (8, 83384), (9, 2728), (10, 15664), (11, 7840), (12, 27728), (15, 20736), (16, 42912), (18, 26768), (20, 14664), (21, 8840), (24, 14664), (25, 8840), (29, 20736), (31, 14000)]
def p11 : M := [(1, 100400), (2, 42912), (4, 83384), (5, 2728), (6, 14664), (7, 8840), (8, 85384), (9, 728), (10, 14664), (11, 8840), (12, 27728), (15, 20736), (16, 42912), (18, 26768), (20, 15664), (21, 7840), (24, 13664), (25, 9840), (29, 20736), (31, 14000)]
def m11 : M := [(1, 100400), (2, 42912), (4, 85384), (5, 728), (6, 14664), (7, 8840), (8, 83384), (9, 2728), (10, 14664), (11, 8840), (12, 27728), (15, 20736), (16, 42912), (18, 26768), (20, 13664), (21, 9840), (24, 15664), (25, 7840), (29, 20736), (31, 14000)]
def p12 : M := [(1, 100400), (2, 41912), (4, 84384), (5, 1728), (6, 14664), (7, 9840), (8, 84384), (9, 1728), (10, 15664), (11, 8840), (12, 27728), (15, 19736), (16, 43912), (18, 26768), (20, 14664), (21, 7840), (24, 13664), (25, 8840), (29, 21736), (31, 14000)]
def m12 : M := [(1, 100400), (2, 43912), (4, 84384), (5, 1728), (6, 14664), (7, 7840), (8, 84384), (9, 1728), (10, 13664), (11, 8840), (12, 27728), (15, 21736), (16, 41912), (18, 26768), (20, 14664), (21, 9840), (24, 15664), (25, 8840), (29, 19736), (31, 14000)]
theorem q10 (f : Nat → R) (a : lin p10 f ≤ lin w1 f) (b : lin m10 f ≤ lin w1 f) : f 5 + f 6 + f 8 + f 11 = f 4 + f 7 + f 9 + f 10 := by
  simp only [p10, m10, w1, lin] at a b; grind
theorem q11 (f : Nat → R) (a : lin p11 f ≤ lin w1 f) (b : lin m11 f ≤ lin w1 f) : f 5 + f 8 + f 20 + f 25 = f 4 + f 9 + f 21 + f 24 := by
  simp only [p11, m11, w1, lin] at a b; grind
theorem q12 (f : Nat → R) (a : lin p12 f ≤ lin w1 f) (b : lin m12 f ≤ lin w1 f) : f 7 + f 10 + f 16 + f 29 = f 2 + f 15 + f 21 + f 24 := by
  simp only [p12, m12, w1, lin] at a b; grind
theorem s1_0 (f : Nat → R) (f0 : f 0 = 0)  : 4 * f 0 = 0 * f 31 := by grind
theorem s1_30 (f : Nat → R) (t0 : f 31 = f 30)  : 4 * f 30 = 4 * f 31 := by grind
theorem s1_29 (f : Nat → R) (t1 : f 31 = f 29)  : 4 * f 29 = 4 * f 31 := by grind
theorem s1_27 (f : Nat → R) (t2 : f 31 = f 27)  : 4 * f 27 = 4 * f 31 := by grind
theorem s1_23 (f : Nat → R) (t3 : f 31 = f 23)  : 4 * f 23 = 4 * f 31 := by grind
theorem s1_15 (f : Nat → R) (t4 : f 31 = f 15)  : 4 * f 15 = 4 * f 31 := by grind
theorem s1_28 (f : Nat → R) (b1 : f 28 + f 31 = f 29 + f 30) (h29 : 4 * f 29 = 4 * f 31) (h30 : 4 * f 30 = 4 * f 31) : 4 * f 28 = 4 * f 31 := by grind
theorem s1_26 (f : Nat → R) (b3 : f 26 + f 31 = f 27 + f 30) (h27 : 4 * f 27 = 4 * f 31) (h30 : 4 * f 30 = 4 * f 31) : 4 * f 26 = 4 * f 31 := by grind
theorem s1_22 (f : Nat → R) (b5 : f 22 + f 31 = f 23 + f 30) (h23 : 4 * f 23 = 4 * f 31) (h30 : 4 * f 30 = 4 * f 31) : 4 * f 22 = 4 * f 31 := by grind
theorem s1_14 (f : Nat → R) (b7 : f 14 + f 31 = f 15 + f 30) (h15 : 4 * f 15 = 4 * f 31) (h30 : 4 * f 30 = 4 * f 31) : 4 * f 14 = 4 * f 31 := by grind
theorem s1_25 (f : Nat → R) (b11 : f 25 + f 31 = f 27 + f 29) (h27 : 4 * f 27 = 4 * f 31) (h29 : 4 * f 29 = 4 * f 31) : 4 * f 25 = 4 * f 31 := by grind
theorem s1_21 (f : Nat → R) (b15 : f 21 + f 31 = f 23 + f 29) (h23 : 4 * f 23 = 4 * f 31) (h29 : 4 * f 29 = 4 * f 31) : 4 * f 21 = 4 * f 31 := by grind
theorem s1_12 (f : Nat → R) (b22 : f 12 + f 30 = f 14 + f 28) (h30 : 4 * f 30 = 4 * f 31) (h14 : 4 * f 14 = 4 * f 31) (h28 : 4 * f 28 = 4 * f 31) : 4 * f 12 = 4 * f 31 := by grind
theorem s1_13 (f : Nat → R) (b23 : f 13 + f 31 = f 15 + f 29) (h15 : 4 * f 15 = 4 * f 31) (h29 : 4 * f 29 = 4 * f 31) : 4 * f 13 = 4 * f 31 := by grind
theorem s1_17 (f : Nat → R) (b29 : f 17 + f 29 = f 21 + f 25) (h29 : 4 * f 29 = 4 * f 31) (h21 : 4 * f 21 = 4 * f 31) (h25 : 4 * f 25 = 4 * f 31) : 4 * f 17 = 4 * f 31 := by grind
theorem s1_18 (f : Nat → R) (b30 : f 18 + f 30 = f 22 + f 26) (h30 : 4 * f 30 = 4 * f 31) (h22 : 4 * f 22 = 4 * f 31) (h26 : 4 * f 26 = 4 * f 31) : 4 * f 18 = 4 * f 31 := by grind
theorem s1_19 (f : Nat → R) (b31 : f 19 + f 31 = f 23 + f 27) (h23 : 4 * f 23 = 4 * f 31) (h27 : 4 * f 27 = 4 * f 31) : 4 * f 19 = 4 * f 31 := by grind
theorem s1_9 (f : Nat → R) (b34 : f 9 + f 29 = f 13 + f 25) (h29 : 4 * f 29 = 4 * f 31) (h13 : 4 * f 13 = 4 * f 31) (h25 : 4 * f 25 = 4 * f 31) : 4 * f 9 = 4 * f 31 := by grind
theorem s1_11 (f : Nat → R) (b35 : f 11 + f 31 = f 15 + f 27) (h15 : 4 * f 15 = 4 * f 31) (h27 : 4 * f 27 = 4 * f 31) : 4 * f 11 = 4 * f 31 := by grind
theorem s1_1 (f : Nat → R) (b36 : f 1 + f 25 = f 9 + f 17) (h25 : 4 * f 25 = 4 * f 31) (h9 : 4 * f 9 = 4 * f 31) (h17 : 4 * f 17 = 4 * f 31) : 4 * f 1 = 4 * f 31 := by grind
theorem s1_3 (f : Nat → R) (b37 : f 3 + f 27 = f 11 + f 19) (h27 : 4 * f 27 = 4 * f 31) (h11 : 4 * f 11 = 4 * f 31) (h19 : 4 * f 19 = 4 * f 31) : 4 * f 3 = 4 * f 31 := by grind
theorem s1_5 (f : Nat → R) (b38 : f 5 + f 29 = f 13 + f 21) (h29 : 4 * f 29 = 4 * f 31) (h13 : 4 * f 13 = 4 * f 31) (h21 : 4 * f 21 = 4 * f 31) : 4 * f 5 = 4 * f 31 := by grind
theorem s1_7 (f : Nat → R) (b39 : f 7 + f 31 = f 15 + f 23) (h15 : 4 * f 15 = 4 * f 31) (h23 : 4 * f 23 = 4 * f 31) : 4 * f 7 = 4 * f 31 := by grind
theorem s1_2 (f : Nat → R) (b16 : f 0 + f 18 = f 2 + f 16) (b18 : f 4 + f 22 = f 6 + f 20) (b20 : f 8 + f 26 = f 10 + f 24) (b24 : f 0 + f 12 = f 4 + f 8) (b26 : f 2 + f 14 = f 6 + f 10) (d0 : f 5 + f 6 + f 8 + f 11 = f 4 + f 7 + f 9 + f 10) (d1 : f 5 + f 8 + f 20 + f 25 = f 4 + f 9 + f 21 + f 24) (d2 : f 7 + f 10 + f 16 + f 29 = f 2 + f 15 + f 21 + f 24) (h0 : 4 * f 0 = 0 * f 31) (h5 : 4 * f 5 = 4 * f 31) (h7 : 4 * f 7 = 4 * f 31) (h9 : 4 * f 9 = 4 * f 31) (h11 : 4 * f 11 = 4 * f 31) (h12 : 4 * f 12 = 4 * f 31) (h14 : 4 * f 14 = 4 * f 31) (h15 : 4 * f 15 = 4 * f 31) (h18 : 4 * f 18 = 4 * f 31) (h21 : 4 * f 21 = 4 * f 31) (h22 : 4 * f 22 = 4 * f 31) (h25 : 4 * f 25 = 4 * f 31) (h26 : 4 * f 26 = 4 * f 31) (h29 : 4 * f 29 = 4 * f 31) : 4 * f 2 = 2 * f 31 := by grind
theorem s1_4 (f : Nat → R) (b16 : f 0 + f 18 = f 2 + f 16) (b18 : f 4 + f 22 = f 6 + f 20) (b20 : f 8 + f 26 = f 10 + f 24) (b24 : f 0 + f 12 = f 4 + f 8) (d0 : f 5 + f 6 + f 8 + f 11 = f 4 + f 7 + f 9 + f 10) (d1 : f 5 + f 8 + f 20 + f 25 = f 4 + f 9 + f 21 + f 24) (d2 : f 7 + f 10 + f 16 + f 29 = f 2 + f 15 + f 21 + f 24) (h0 : 4 * f 0 = 0 * f 31) (h5 : 4 * f 5 = 4 * f 31) (h7 : 4 * f 7 = 4 * f 31) (h9 : 4 * f 9 = 4 * f 31) (h11 : 4 * f 11 = 4 * f 31) (h12 : 4 * f 12 = 4 * f 31) (h15 : 4 * f 15 = 4 * f 31) (h18 : 4 * f 18 = 4 * f 31) (h21 : 4 * f 21 = 4 * f 31) (h22 : 4 * f 22 = 4 * f 31) (h25 : 4 * f 25 = 4 * f 31) (h26 : 4 * f 26 = 4 * f 31) (h29 : 4 * f 29 = 4 * f 31) : 4 * f 4 = 2 * f 31 := by grind
theorem s1_6 (f : Nat → R) (b16 : f 0 + f 18 = f 2 + f 16) (b18 : f 4 + f 22 = f 6 + f 20) (b20 : f 8 + f 26 = f 10 + f 24) (b24 : f 0 + f 12 = f 4 + f 8) (b26 : f 2 + f 14 = f 6 + f 10) (d0 : f 5 + f 6 + f 8 + f 11 = f 4 + f 7 + f 9 + f 10) (d1 : f 5 + f 8 + f 20 + f 25 = f 4 + f 9 + f 21 + f 24) (d2 : f 7 + f 10 + f 16 + f 29 = f 2 + f 15 + f 21 + f 24) (h0 : 4 * f 0 = 0 * f 31) (h5 : 4 * f 5 = 4 * f 31) (h7 : 4 * f 7 = 4 * f 31) (h9 : 4 * f 9 = 4 * f 31) (h11 : 4 * f 11 = 4 * f 31) (h12 : 4 * f 12 = 4 * f 31) (h14 : 4 * f 14 = 4 * f 31) (h15 : 4 * f 15 = 4 * f 31) (h18 : 4 * f 18 = 4 * f 31) (h21 : 4 * f 21 = 4 * f 31) (h22 : 4 * f 22 = 4 * f 31) (h25 : 4 * f 25 = 4 * f 31) (h26 : 4 * f 26 = 4 * f 31) (h29 : 4 * f 29 = 4 * f 31) : 4 * f 6 = 3 * f 31 := by grind
theorem s1_8 (f : Nat → R) (b16 : f 0 + f 18 = f 2 + f 16) (b18 : f 4 + f 22 = f 6 + f 20) (b20 : f 8 + f 26 = f 10 + f 24) (b24 : f 0 + f 12 = f 4 + f 8) (d0 : f 5 + f 6 + f 8 + f 11 = f 4 + f 7 + f 9 + f 10) (d1 : f 5 + f 8 + f 20 + f 25 = f 4 + f 9 + f 21 + f 24) (d2 : f 7 + f 10 + f 16 + f 29 = f 2 + f 15 + f 21 + f 24) (h0 : 4 * f 0 = 0 * f 31) (h5 : 4 * f 5 = 4 * f 31) (h7 : 4 * f 7 = 4 * f 31) (h9 : 4 * f 9 = 4 * f 31) (h11 : 4 * f 11 = 4 * f 31) (h12 : 4 * f 12 = 4 * f 31) (h15 : 4 * f 15 = 4 * f 31) (h18 : 4 * f 18 = 4 * f 31) (h21 : 4 * f 21 = 4 * f 31) (h22 : 4 * f 22 = 4 * f 31) (h25 : 4 * f 25 = 4 * f 31) (h26 : 4 * f 26 = 4 * f 31) (h29 : 4 * f 29 = 4 * f 31) : 4 * f 8 = 2 * f 31 := by grind
theorem s1_10 (f : Nat → R) (b16 : f 0 + f 18 = f 2 + f 16) (b18 : f 4 + f 22 = f 6 + f 20) (b20 : f 8 + f 26 = f 10 + f 24) (b24 : f 0 + f 12 = f 4 + f 8) (b26 : f 2 + f 14 = f 6 + f 10) (d0 : f 5 + f 6 + f 8 + f 11 = f 4 + f 7 + f 9 + f 10) (d1 : f 5 + f 8 + f 20 + f 25 = f 4 + f 9 + f 21 + f 24) (d2 : f 7 + f 10 + f 16 + f 29 = f 2 + f 15 + f 21 + f 24) (h0 : 4 * f 0 = 0 * f 31) (h5 : 4 * f 5 = 4 * f 31) (h7 : 4 * f 7 = 4 * f 31) (h9 : 4 * f 9 = 4 * f 31) (h11 : 4 * f 11 = 4 * f 31) (h12 : 4 * f 12 = 4 * f 31) (h14 : 4 * f 14 = 4 * f 31) (h15 : 4 * f 15 = 4 * f 31) (h18 : 4 * f 18 = 4 * f 31) (h21 : 4 * f 21 = 4 * f 31) (h22 : 4 * f 22 = 4 * f 31) (h25 : 4 * f 25 = 4 * f 31) (h26 : 4 * f 26 = 4 * f 31) (h29 : 4 * f 29 = 4 * f 31) : 4 * f 10 = 3 * f 31 := by grind
theorem s1_16 (f : Nat → R) (b16 : f 0 + f 18 = f 2 + f 16) (b18 : f 4 + f 22 = f 6 + f 20) (b20 : f 8 + f 26 = f 10 + f 24) (b24 : f 0 + f 12 = f 4 + f 8) (b26 : f 2 + f 14 = f 6 + f 10) (d0 : f 5 + f 6 + f 8 + f 11 = f 4 + f 7 + f 9 + f 10) (d1 : f 5 + f 8 + f 20 + f 25 = f 4 + f 9 + f 21 + f 24) (d2 : f 7 + f 10 + f 16 + f 29 = f 2 + f 15 + f 21 + f 24) (h0 : 4 * f 0 = 0 * f 31) (h5 : 4 * f 5 = 4 * f 31) (h7 : 4 * f 7 = 4 * f 31) (h9 : 4 * f 9 = 4 * f 31) (h11 : 4 * f 11 = 4 * f 31) (h12 : 4 * f 12 = 4 * f 31) (h14 : 4 * f 14 = 4 * f 31) (h15 : 4 * f 15 = 4 * f 31) (h18 : 4 * f 18 = 4 * f 31) (h21 : 4 * f 21 = 4 * f 31) (h22 : 4 * f 22 = 4 * f 31) (h25 : 4 * f 25 = 4 * f 31) (h26 : 4 * f 26 = 4 * f 31) (h29 : 4 * f 29 = 4 * f 31) : 4 * f 16 = 2 * f 31 := by grind
theorem s1_20 (f : Nat → R) (b16 : f 0 + f 18 = f 2 + f 16) (b18 : f 4 + f 22 = f 6 + f 20) (b20 : f 8 + f 26 = f 10 + f 24) (b24 : f 0 + f 12 = f 4 + f 8) (b26 : f 2 + f 14 = f 6 + f 10) (d0 : f 5 + f 6 + f 8 + f 11 = f 4 + f 7 + f 9 + f 10) (d1 : f 5 + f 8 + f 20 + f 25 = f 4 + f 9 + f 21 + f 24) (d2 : f 7 + f 10 + f 16 + f 29 = f 2 + f 15 + f 21 + f 24) (h0 : 4 * f 0 = 0 * f 31) (h5 : 4 * f 5 = 4 * f 31) (h7 : 4 * f 7 = 4 * f 31) (h9 : 4 * f 9 = 4 * f 31) (h11 : 4 * f 11 = 4 * f 31) (h12 : 4 * f 12 = 4 * f 31) (h14 : 4 * f 14 = 4 * f 31) (h15 : 4 * f 15 = 4 * f 31) (h18 : 4 * f 18 = 4 * f 31) (h21 : 4 * f 21 = 4 * f 31) (h22 : 4 * f 22 = 4 * f 31) (h25 : 4 * f 25 = 4 * f 31) (h26 : 4 * f 26 = 4 * f 31) (h29 : 4 * f 29 = 4 * f 31) : 4 * f 20 = 3 * f 31 := by grind
theorem s1_24 (f : Nat → R) (b16 : f 0 + f 18 = f 2 + f 16) (b18 : f 4 + f 22 = f 6 + f 20) (b20 : f 8 + f 26 = f 10 + f 24) (b24 : f 0 + f 12 = f 4 + f 8) (b26 : f 2 + f 14 = f 6 + f 10) (d0 : f 5 + f 6 + f 8 + f 11 = f 4 + f 7 + f 9 + f 10) (d1 : f 5 + f 8 + f 20 + f 25 = f 4 + f 9 + f 21 + f 24) (d2 : f 7 + f 10 + f 16 + f 29 = f 2 + f 15 + f 21 + f 24) (h0 : 4 * f 0 = 0 * f 31) (h5 : 4 * f 5 = 4 * f 31) (h7 : 4 * f 7 = 4 * f 31) (h9 : 4 * f 9 = 4 * f 31) (h11 : 4 * f 11 = 4 * f 31) (h12 : 4 * f 12 = 4 * f 31) (h14 : 4 * f 14 = 4 * f 31) (h15 : 4 * f 15 = 4 * f 31) (h18 : 4 * f 18 = 4 * f 31) (h21 : 4 * f 21 = 4 * f 31) (h22 : 4 * f 22 = 4 * f 31) (h25 : 4 * f 25 = 4 * f 31) (h26 : 4 * f 26 = 4 * f 31) (h29 : 4 * f 29 = 4 * f 31) : 4 * f 24 = 3 * f 31 := by grind
theorem k1_0 (f : Nat → R) (h : 4 * f 0 = 0 * f 31) : 4 * f 0 = ((0 : Nat) : R) * f 31 := by grind
theorem k1_1 (f : Nat → R) (h : 4 * f 1 = 4 * f 31) : 4 * f 1 = ((4 : Nat) : R) * f 31 := by grind
theorem k1_2 (f : Nat → R) (h : 4 * f 2 = 2 * f 31) : 4 * f 2 = ((2 : Nat) : R) * f 31 := by grind
theorem k1_3 (f : Nat → R) (h : 4 * f 3 = 4 * f 31) : 4 * f 3 = ((4 : Nat) : R) * f 31 := by grind
theorem k1_4 (f : Nat → R) (h : 4 * f 4 = 2 * f 31) : 4 * f 4 = ((2 : Nat) : R) * f 31 := by grind
theorem k1_5 (f : Nat → R) (h : 4 * f 5 = 4 * f 31) : 4 * f 5 = ((4 : Nat) : R) * f 31 := by grind
theorem k1_6 (f : Nat → R) (h : 4 * f 6 = 3 * f 31) : 4 * f 6 = ((3 : Nat) : R) * f 31 := by grind
theorem k1_7 (f : Nat → R) (h : 4 * f 7 = 4 * f 31) : 4 * f 7 = ((4 : Nat) : R) * f 31 := by grind
theorem k1_8 (f : Nat → R) (h : 4 * f 8 = 2 * f 31) : 4 * f 8 = ((2 : Nat) : R) * f 31 := by grind
theorem k1_9 (f : Nat → R) (h : 4 * f 9 = 4 * f 31) : 4 * f 9 = ((4 : Nat) : R) * f 31 := by grind
theorem k1_10 (f : Nat → R) (h : 4 * f 10 = 3 * f 31) : 4 * f 10 = ((3 : Nat) : R) * f 31 := by grind
theorem k1_11 (f : Nat → R) (h : 4 * f 11 = 4 * f 31) : 4 * f 11 = ((4 : Nat) : R) * f 31 := by grind
theorem k1_12 (f : Nat → R) (h : 4 * f 12 = 4 * f 31) : 4 * f 12 = ((4 : Nat) : R) * f 31 := by grind
theorem k1_13 (f : Nat → R) (h : 4 * f 13 = 4 * f 31) : 4 * f 13 = ((4 : Nat) : R) * f 31 := by grind
theorem k1_14 (f : Nat → R) (h : 4 * f 14 = 4 * f 31) : 4 * f 14 = ((4 : Nat) : R) * f 31 := by grind
theorem k1_15 (f : Nat → R) (h : 4 * f 15 = 4 * f 31) : 4 * f 15 = ((4 : Nat) : R) * f 31 := by grind
theorem k1_16 (f : Nat → R) (h : 4 * f 16 = 2 * f 31) : 4 * f 16 = ((2 : Nat) : R) * f 31 := by grind
theorem k1_17 (f : Nat → R) (h : 4 * f 17 = 4 * f 31) : 4 * f 17 = ((4 : Nat) : R) * f 31 := by grind
theorem k1_18 (f : Nat → R) (h : 4 * f 18 = 4 * f 31) : 4 * f 18 = ((4 : Nat) : R) * f 31 := by grind
theorem k1_19 (f : Nat → R) (h : 4 * f 19 = 4 * f 31) : 4 * f 19 = ((4 : Nat) : R) * f 31 := by grind
theorem k1_20 (f : Nat → R) (h : 4 * f 20 = 3 * f 31) : 4 * f 20 = ((3 : Nat) : R) * f 31 := by grind
theorem k1_21 (f : Nat → R) (h : 4 * f 21 = 4 * f 31) : 4 * f 21 = ((4 : Nat) : R) * f 31 := by grind
theorem k1_22 (f : Nat → R) (h : 4 * f 22 = 4 * f 31) : 4 * f 22 = ((4 : Nat) : R) * f 31 := by grind
theorem k1_23 (f : Nat → R) (h : 4 * f 23 = 4 * f 31) : 4 * f 23 = ((4 : Nat) : R) * f 31 := by grind
theorem k1_24 (f : Nat → R) (h : 4 * f 24 = 3 * f 31) : 4 * f 24 = ((3 : Nat) : R) * f 31 := by grind
theorem k1_25 (f : Nat → R) (h : 4 * f 25 = 4 * f 31) : 4 * f 25 = ((4 : Nat) : R) * f 31 := by grind
theorem k1_26 (f : Nat → R) (h : 4 * f 26 = 4 * f 31) : 4 * f 26 = ((4 : Nat) : R) * f 31 := by grind
theorem k1_27 (f : Nat → R) (h : 4 * f 27 = 4 * f 31) : 4 * f 27 = ((4 : Nat) : R) * f 31 := by grind
theorem k1_28 (f : Nat → R) (h : 4 * f 28 = 4 * f 31) : 4 * f 28 = ((4 : Nat) : R) * f 31 := by grind
theorem k1_29 (f : Nat → R) (h : 4 * f 29 = 4 * f 31) : 4 * f 29 = ((4 : Nat) : R) * f 31 := by grind
theorem k1_30 (f : Nat → R) (h : 4 * f 30 = 4 * f 31) : 4 * f 30 = ((4 : Nat) : R) * f 31 := by grind
theorem k1_31 (f : Nat → R) (h : 4 * f 31 = 4 * f 31) : 4 * f 31 = ((4 : Nat) : R) * f 31 := by grind
theorem face1 {f : Nat → R} (hf : Adm f) (T : Tight (vw o1) f) : ∀ s, s < 32 → 4 * f s = (g s : R) * f 31 := by
  obtain ⟨f0,e,t,b⟩ := rows (u := o1) (w := w1) (k := 1) (tp := tp1) (sb := sb1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hf T
  have p0 := tight_le (u := o1) (w := p10) (k := 1) (by decide +kernel) T
  have m0 := tight_le (u := o1) (w := m10) (k := 1) (by decide +kernel) T
  have p1 := tight_le (u := o1) (w := p11) (k := 1) (by decide +kernel) T
  have m1 := tight_le (u := o1) (w := m11) (k := 1) (by decide +kernel) T
  have p2 := tight_le (u := o1) (w := p12) (k := 1) (by decide +kernel) T
  have m2 := tight_le (u := o1) (w := m12) (k := 1) (by decide +kernel) T
  rw [← e] at p0 m0 p1 m1 p2 m2
  have d0 := q10 f p0 m0
  have d1 := q11 f p1 m1
  have d2 := q12 f p2 m2
  clear p0 m0 p1 m1 p2 m2 e
  have t0 : f 31 = f 30 := t (0, 49140) (by decide +kernel) (by decide)
  have t1 : f 31 = f 29 := t (1, 38220) (by decide +kernel) (by decide)
  have t2 : f 31 = f 27 := t (2, 54600) (by decide +kernel) (by decide)
  have t3 : f 31 = f 23 := t (3, 54600) (by decide +kernel) (by decide)
  have t4 : f 31 = f 15 := t (4, 38220) (by decide +kernel) (by decide)
  have b0 : f 12 + f 15 = f 13 + f 14 := b (0, 1, 12, 2688) (by decide +kernel) (by decide)
  have b1 : f 28 + f 31 = f 29 + f 30 := b (0, 1, 28, 32256) (by decide +kernel) (by decide)
  have b2 : f 18 + f 23 = f 19 + f 22 := b (0, 2, 18, 2220) (by decide +kernel) (by decide)
  have b3 : f 26 + f 31 = f 27 + f 30 := b (0, 2, 26, 26640) (by decide +kernel) (by decide)
  have b4 : f 18 + f 27 = f 19 + f 26 := b (0, 3, 18, 2220) (by decide +kernel) (by decide)
  have b5 : f 22 + f 31 = f 23 + f 30 := b (0, 3, 22, 26640) (by decide +kernel) (by decide)
  have b6 : f 12 + f 29 = f 13 + f 28 := b (0, 4, 12, 2688) (by decide +kernel) (by decide)
  have b7 : f 14 + f 31 = f 15 + f 30 := b (0, 4, 14, 32256) (by decide +kernel) (by decide)
  have b8 : f 1 + f 7 = f 3 + f 5 := b (1, 2, 1, 4388) (by decide +kernel) (by decide)
  have b9 : f 9 + f 15 = f 11 + f 13 := b (1, 2, 9, 2660) (by decide +kernel) (by decide)
  have b10 : f 17 + f 23 = f 19 + f 21 := b (1, 2, 17, 16272) (by decide +kernel) (by decide)
  have b11 : f 25 + f 31 = f 27 + f 29 := b (1, 2, 25, 11260) (by decide +kernel) (by decide)
  have b12 : f 1 + f 11 = f 3 + f 9 := b (1, 3, 1, 2040) (by decide +kernel) (by decide)
  have b13 : f 5 + f 15 = f 7 + f 13 := b (1, 3, 5, 2660) (by decide +kernel) (by decide)
  have b14 : f 17 + f 27 = f 19 + f 25 := b (1, 3, 17, 2660) (by decide +kernel) (by decide)
  have b15 : f 21 + f 31 = f 23 + f 29 := b (1, 3, 21, 27220) (by decide +kernel) (by decide)
  have b16 : f 0 + f 18 = f 2 + f 16 := b (1, 4, 0, 47424) (by decide +kernel) (by decide)
  have b17 : f 1 + f 19 = f 3 + f 17 := b (1, 4, 1, 22332) (by decide +kernel) (by decide)
  have b18 : f 4 + f 22 = f 6 + f 20 := b (1, 4, 4, 10152) (by decide +kernel) (by decide)
  have b19 : f 5 + f 23 = f 7 + f 21 := b (1, 4, 5, 3340) (by decide +kernel) (by decide)
  have b20 : f 8 + f 26 = f 10 + f 24 := b (1, 4, 8, 10152) (by decide +kernel) (by decide)
  have b21 : f 9 + f 27 = f 11 + f 25 := b (1, 4, 9, 8040) (by decide +kernel) (by decide)
  have b22 : f 12 + f 30 = f 14 + f 28 := b (1, 4, 12, 34080) (by decide +kernel) (by decide)
  have b23 : f 13 + f 31 = f 15 + f 29 := b (1, 4, 13, 13356) (by decide +kernel) (by decide)
  have b24 : f 0 + f 12 = f 4 + f 8 := b (2, 3, 0, 94536) (by decide +kernel) (by decide)
  have b25 : f 1 + f 13 = f 5 + f 9 := b (2, 3, 1, 3340) (by decide +kernel) (by decide)
  have b26 : f 2 + f 14 = f 6 + f 10 := b (2, 3, 2, 4512) (by decide +kernel) (by decide)
  have b27 : f 3 + f 15 = f 7 + f 11 := b (2, 3, 3, 24740) (by decide +kernel) (by decide)
  have b28 : f 16 + f 28 = f 20 + f 24 := b (2, 3, 16, 4512) (by decide +kernel) (by decide)
  have b29 : f 17 + f 29 = f 21 + f 25 := b (2, 3, 17, 16448) (by decide +kernel) (by decide)
  have b30 : f 18 + f 30 = f 22 + f 26 := b (2, 3, 18, 34572) (by decide +kernel) (by decide)
  have b31 : f 19 + f 31 = f 23 + f 27 := b (2, 3, 19, 5060) (by decide +kernel) (by decide)
  have b32 : f 1 + f 21 = f 5 + f 17 := b (2, 4, 1, 2660) (by decide +kernel) (by decide)
  have b33 : f 3 + f 23 = f 7 + f 19 := b (2, 4, 3, 2660) (by decide +kernel) (by decide)
  have b34 : f 9 + f 29 = f 13 + f 25 := b (2, 4, 9, 3340) (by decide +kernel) (by decide)
  have b35 : f 11 + f 31 = f 15 + f 27 := b (2, 4, 11, 25920) (by decide +kernel) (by decide)
  have b36 : f 1 + f 25 = f 9 + f 17 := b (3, 4, 1, 10388) (by decide +kernel) (by decide)
  have b37 : f 3 + f 27 = f 11 + f 19 := b (3, 4, 3, 1360) (by decide +kernel) (by decide)
  have b38 : f 5 + f 29 = f 13 + f 21 := b (3, 4, 5, 2660) (by decide +kernel) (by decide)
  have b39 : f 7 + f 31 = f 15 + f 23 := b (3, 4, 7, 20172) (by decide +kernel) (by decide)
  clear t b T hf
  have h0 := s1_0 f f0 
  have h30 := s1_30 f t0 
  have h29 := s1_29 f t1 
  have h27 := s1_27 f t2 
  have h23 := s1_23 f t3 
  have h15 := s1_15 f t4 
  have h28 := s1_28 f b1 h29 h30
  have h26 := s1_26 f b3 h27 h30
  have h22 := s1_22 f b5 h23 h30
  have h14 := s1_14 f b7 h15 h30
  have h25 := s1_25 f b11 h27 h29
  have h21 := s1_21 f b15 h23 h29
  have h12 := s1_12 f b22 h30 h14 h28
  have h13 := s1_13 f b23 h15 h29
  have h17 := s1_17 f b29 h29 h21 h25
  have h18 := s1_18 f b30 h30 h22 h26
  have h19 := s1_19 f b31 h23 h27
  have h9 := s1_9 f b34 h29 h13 h25
  have h11 := s1_11 f b35 h15 h27
  have h1 := s1_1 f b36 h25 h9 h17
  have h3 := s1_3 f b37 h27 h11 h19
  have h5 := s1_5 f b38 h29 h13 h21
  have h7 := s1_7 f b39 h15 h23
  have h2 := s1_2 f b16 b18 b20 b24 b26 d0 d1 d2 h0 h5 h7 h9 h11 h12 h14 h15 h18 h21 h22 h25 h26 h29
  have h4 := s1_4 f b16 b18 b20 b24 d0 d1 d2 h0 h5 h7 h9 h11 h12 h15 h18 h21 h22 h25 h26 h29
  have h6 := s1_6 f b16 b18 b20 b24 b26 d0 d1 d2 h0 h5 h7 h9 h11 h12 h14 h15 h18 h21 h22 h25 h26 h29
  have h8 := s1_8 f b16 b18 b20 b24 d0 d1 d2 h0 h5 h7 h9 h11 h12 h15 h18 h21 h22 h25 h26 h29
  have h10 := s1_10 f b16 b18 b20 b24 b26 d0 d1 d2 h0 h5 h7 h9 h11 h12 h14 h15 h18 h21 h22 h25 h26 h29
  have h16 := s1_16 f b16 b18 b20 b24 b26 d0 d1 d2 h0 h5 h7 h9 h11 h12 h14 h15 h18 h21 h22 h25 h26 h29
  have h20 := s1_20 f b16 b18 b20 b24 b26 d0 d1 d2 h0 h5 h7 h9 h11 h12 h14 h15 h18 h21 h22 h25 h26 h29
  have h24 := s1_24 f b16 b18 b20 b24 b26 d0 d1 d2 h0 h5 h7 h9 h11 h12 h14 h15 h18 h21 h22 h25 h26 h29
  have h31 : 4 * f 31 = 4 * f 31 := rfl
  intro s hs
  match s, hs with
  | 0, _ => rw [show g 0 = 0 from by decide]; exact k1_0 f h0
  | 1, _ => rw [show g 1 = 4 from by decide]; exact k1_1 f h1
  | 2, _ => rw [show g 2 = 2 from by decide]; exact k1_2 f h2
  | 3, _ => rw [show g 3 = 4 from by decide]; exact k1_3 f h3
  | 4, _ => rw [show g 4 = 2 from by decide]; exact k1_4 f h4
  | 5, _ => rw [show g 5 = 4 from by decide]; exact k1_5 f h5
  | 6, _ => rw [show g 6 = 3 from by decide]; exact k1_6 f h6
  | 7, _ => rw [show g 7 = 4 from by decide]; exact k1_7 f h7
  | 8, _ => rw [show g 8 = 2 from by decide]; exact k1_8 f h8
  | 9, _ => rw [show g 9 = 4 from by decide]; exact k1_9 f h9
  | 10, _ => rw [show g 10 = 3 from by decide]; exact k1_10 f h10
  | 11, _ => rw [show g 11 = 4 from by decide]; exact k1_11 f h11
  | 12, _ => rw [show g 12 = 4 from by decide]; exact k1_12 f h12
  | 13, _ => rw [show g 13 = 4 from by decide]; exact k1_13 f h13
  | 14, _ => rw [show g 14 = 4 from by decide]; exact k1_14 f h14
  | 15, _ => rw [show g 15 = 4 from by decide]; exact k1_15 f h15
  | 16, _ => rw [show g 16 = 2 from by decide]; exact k1_16 f h16
  | 17, _ => rw [show g 17 = 4 from by decide]; exact k1_17 f h17
  | 18, _ => rw [show g 18 = 4 from by decide]; exact k1_18 f h18
  | 19, _ => rw [show g 19 = 4 from by decide]; exact k1_19 f h19
  | 20, _ => rw [show g 20 = 3 from by decide]; exact k1_20 f h20
  | 21, _ => rw [show g 21 = 4 from by decide]; exact k1_21 f h21
  | 22, _ => rw [show g 22 = 4 from by decide]; exact k1_22 f h22
  | 23, _ => rw [show g 23 = 4 from by decide]; exact k1_23 f h23
  | 24, _ => rw [show g 24 = 3 from by decide]; exact k1_24 f h24
  | 25, _ => rw [show g 25 = 4 from by decide]; exact k1_25 f h25
  | 26, _ => rw [show g 26 = 4 from by decide]; exact k1_26 f h26
  | 27, _ => rw [show g 27 = 4 from by decide]; exact k1_27 f h27
  | 28, _ => rw [show g 28 = 4 from by decide]; exact k1_28 f h28
  | 29, _ => rw [show g 29 = 4 from by decide]; exact k1_29 f h29
  | 30, _ => rw [show g 30 = 4 from by decide]; exact k1_30 f h30
  | 31, _ => rw [show g 31 = 4 from by decide]; exact k1_31 f h31
  | n+32, h => omega
def o2 : M := [(1, 9), (12, 7), (18, 10)]
def w2 : M := [(1, 100400), (2, 84384), (3, 1728), (4, 42912), (6, 14664), (7, 8840), (8, 42912), (10, 14664), (11, 8840), (12, 26768), (16, 84384), (17, 1728), (18, 27728), (20, 14664), (21, 8840), (23, 20736), (24, 14664), (25, 8840), (27, 20736), (31, 14000)]
def tp2 : List (Nat × Nat) := [(0, 49140), (1, 54600), (2, 38220), (3, 38220), (4, 54600)]
def sb2 : List (Nat × Nat × Nat × Nat) := [(0, 1, 12, 2220), (0, 1, 28, 26640), (0, 2, 18, 2688), (0, 2, 26, 32256), (0, 3, 18, 2688), (0, 3, 22, 32256), (0, 4, 12, 2220), (0, 4, 14, 26640), (1, 2, 1, 4388), (1, 2, 9, 16272), (1, 2, 17, 2660), (1, 2, 25, 11260), (1, 3, 1, 2660), (1, 3, 5, 2660), (1, 3, 17, 3340), (1, 3, 21, 25920), (1, 4, 0, 94536), (1, 4, 1, 3340), (1, 4, 4, 4512), (1, 4, 5, 24740), (1, 4, 8, 4512), (1, 4, 9, 16448), (1, 4, 12, 34572), (1, 4, 13, 5060), (2, 3, 0, 47424), (2, 3, 1, 22332), (2, 3, 2, 10152), (2, 3, 3, 3340), (2, 3, 16, 10152), (2, 3, 17, 8040), (2, 3, 18, 34080), (2, 3, 19, 13356), (2, 4, 1, 2040), (2, 4, 3, 2660), (2, 4, 9, 2660), (2, 4, 11, 27220), (3, 4, 1, 10388), (3, 4, 3, 2660), (3, 4, 5, 1360), (3, 4, 7, 20172)]
def p20 : M := [(1, 100400), (2, 83384), (3, 2728), (4, 42912), (6, 15664), (7, 7840), (8, 42912), (10, 14664), (11, 8840), (12, 26768), (16, 85384), (17, 728), (18, 27728), (20, 13664), (21, 9840), (23, 20736), (24, 14664), (25, 8840), (27, 20736), (31, 14000)]
def m20 : M := [(1, 100400), (2, 85384), (3, 728), (4, 42912), (6, 13664), (7, 9840), (8, 42912), (10, 14664), (11, 8840), (12, 26768), (16, 83384), (17, 2728), (18, 27728), (20, 15664), (21, 7840), (23, 20736), (24, 14664), (25, 8840), (27, 20736), (31, 14000)]
def p21 : M := [(1, 100400), (2, 83384), (3, 2728), (4, 42912), (6, 14664), (7, 8840), (8, 42912), (10, 15664), (11, 7840), (12, 26768), (16, 85384), (17, 728), (18, 27728), (20, 14664), (21, 8840), (23, 20736), (24, 13664), (25, 9840), (27, 20736), (31, 14000)]
def m21 : M := [(1, 100400), (2, 85384), (3, 728), (4, 42912), (6, 14664), (7, 8840), (8, 42912), (10, 13664), (11, 9840), (12, 26768), (16, 83384), (17, 2728), (18, 27728), (20, 14664), (21, 8840), (23, 20736), (24, 15664), (25, 7840), (27, 20736), (31, 14000)]
def p22 : M := [(1, 100400), (2, 84384), (3, 1728), (4, 41912), (6, 14664), (7, 9840), (8, 43912), (10, 14664), (11, 7840), (12, 26768), (16, 84384), (17, 1728), (18, 27728), (20, 15664), (21, 8840), (23, 19736), (24, 13664), (25, 8840), (27, 21736), (31, 14000)]
def m22 : M := [(1, 100400), (2, 84384), (3, 1728), (4, 43912), (6, 14664), (7, 7840), (8, 41912), (10, 14664), (11, 9840), (12, 26768), (16, 84384), (17, 1728), (18, 27728), (20, 13664), (21, 8840), (23, 21736), (24, 15664), (25, 8840), (27, 19736), (31, 14000)]
theorem q20 (f : Nat → R) (a : lin p20 f ≤ lin w2 f) (b : lin m20 f ≤ lin w2 f) : f 3 + f 6 + f 16 + f 21 = f 2 + f 7 + f 17 + f 20 := by
  simp only [p20, m20, w2, lin] at a b; grind
theorem q21 (f : Nat → R) (a : lin p21 f ≤ lin w2 f) (b : lin m21 f ≤ lin w2 f) : f 3 + f 10 + f 16 + f 25 = f 2 + f 11 + f 17 + f 24 := by
  simp only [p21, m21, w2, lin] at a b; grind
theorem q22 (f : Nat → R) (a : lin p22 f ≤ lin w2 f) (b : lin m22 f ≤ lin w2 f) : f 7 + f 8 + f 20 + f 27 = f 4 + f 11 + f 23 + f 24 := by
  simp only [p22, m22, w2, lin] at a b; grind
theorem s2_0 (f : Nat → R) (f0 : f 0 = 0)  : 4 * f 0 = 0 * f 31 := by grind
theorem s2_30 (f : Nat → R) (t0 : f 31 = f 30)  : 4 * f 30 = 4 * f 31 := by grind
theorem s2_29 (f : Nat → R) (t1 : f 31 = f 29)  : 4 * f 29 = 4 * f 31 := by grind
theorem s2_27 (f : Nat → R) (t2 : f 31 = f 27)  : 4 * f 27 = 4 * f 31 := by grind
theorem s2_23 (f : Nat → R) (t3 : f 31 = f 23)  : 4 * f 23 = 4 * f 31 := by grind
theorem s2_15 (f : Nat → R) (t4 : f 31 = f 15)  : 4 * f 15 = 4 * f 31 := by grind
theorem s2_28 (f : Nat → R) (b1 : f 28 + f 31 = f 29 + f 30) (h29 : 4 * f 29 = 4 * f 31) (h30 : 4 * f 30 = 4 * f 31) : 4 * f 28 = 4 * f 31 := by grind
theorem s2_26 (f : Nat → R) (b3 : f 26 + f 31 = f 27 + f 30) (h27 : 4 * f 27 = 4 * f 31) (h30 : 4 * f 30 = 4 * f 31) : 4 * f 26 = 4 * f 31 := by grind
theorem s2_22 (f : Nat → R) (b5 : f 22 + f 31 = f 23 + f 30) (h23 : 4 * f 23 = 4 * f 31) (h30 : 4 * f 30 = 4 * f 31) : 4 * f 22 = 4 * f 31 := by grind
theorem s2_14 (f : Nat → R) (b7 : f 14 + f 31 = f 15 + f 30) (h15 : 4 * f 15 = 4 * f 31) (h30 : 4 * f 30 = 4 * f 31) : 4 * f 14 = 4 * f 31 := by grind
theorem s2_25 (f : Nat → R) (b11 : f 25 + f 31 = f 27 + f 29) (h27 : 4 * f 27 = 4 * f 31) (h29 : 4 * f 29 = 4 * f 31) : 4 * f 25 = 4 * f 31 := by grind
theorem s2_21 (f : Nat → R) (b15 : f 21 + f 31 = f 23 + f 29) (h23 : 4 * f 23 = 4 * f 31) (h29 : 4 * f 29 = 4 * f 31) : 4 * f 21 = 4 * f 31 := by grind
theorem s2_12 (f : Nat → R) (b22 : f 12 + f 30 = f 14 + f 28) (h30 : 4 * f 30 = 4 * f 31) (h14 : 4 * f 14 = 4 * f 31) (h28 : 4 * f 28 = 4 * f 31) : 4 * f 12 = 4 * f 31 := by grind
theorem s2_13 (f : Nat → R) (b23 : f 13 + f 31 = f 15 + f 29) (h15 : 4 * f 15 = 4 * f 31) (h29 : 4 * f 29 = 4 * f 31) : 4 * f 13 = 4 * f 31 := by grind
theorem s2_17 (f : Nat → R) (b29 : f 17 + f 29 = f 21 + f 25) (h29 : 4 * f 29 = 4 * f 31) (h21 : 4 * f 21 = 4 * f 31) (h25 : 4 * f 25 = 4 * f 31) : 4 * f 17 = 4 * f 31 := by grind
theorem s2_18 (f : Nat → R) (b30 : f 18 + f 30 = f 22 + f 26) (h30 : 4 * f 30 = 4 * f 31) (h22 : 4 * f 22 = 4 * f 31) (h26 : 4 * f 26 = 4 * f 31) : 4 * f 18 = 4 * f 31 := by grind
theorem s2_19 (f : Nat → R) (b31 : f 19 + f 31 = f 23 + f 27) (h23 : 4 * f 23 = 4 * f 31) (h27 : 4 * f 27 = 4 * f 31) : 4 * f 19 = 4 * f 31 := by grind
theorem s2_9 (f : Nat → R) (b34 : f 9 + f 29 = f 13 + f 25) (h29 : 4 * f 29 = 4 * f 31) (h13 : 4 * f 13 = 4 * f 31) (h25 : 4 * f 25 = 4 * f 31) : 4 * f 9 = 4 * f 31 := by grind
theorem s2_11 (f : Nat → R) (b35 : f 11 + f 31 = f 15 + f 27) (h15 : 4 * f 15 = 4 * f 31) (h27 : 4 * f 27 = 4 * f 31) : 4 * f 11 = 4 * f 31 := by grind
theorem s2_1 (f : Nat → R) (b36 : f 1 + f 25 = f 9 + f 17) (h25 : 4 * f 25 = 4 * f 31) (h9 : 4 * f 9 = 4 * f 31) (h17 : 4 * f 17 = 4 * f 31) : 4 * f 1 = 4 * f 31 := by grind
theorem s2_3 (f : Nat → R) (b37 : f 3 + f 27 = f 11 + f 19) (h27 : 4 * f 27 = 4 * f 31) (h11 : 4 * f 11 = 4 * f 31) (h19 : 4 * f 19 = 4 * f 31) : 4 * f 3 = 4 * f 31 := by grind
theorem s2_5 (f : Nat → R) (b38 : f 5 + f 29 = f 13 + f 21) (h29 : 4 * f 29 = 4 * f 31) (h13 : 4 * f 13 = 4 * f 31) (h21 : 4 * f 21 = 4 * f 31) : 4 * f 5 = 4 * f 31 := by grind
theorem s2_7 (f : Nat → R) (b39 : f 7 + f 31 = f 15 + f 23) (h15 : 4 * f 15 = 4 * f 31) (h23 : 4 * f 23 = 4 * f 31) : 4 * f 7 = 4 * f 31 := by grind
theorem s2_2 (f : Nat → R) (b16 : f 0 + f 18 = f 2 + f 16) (b18 : f 4 + f 22 = f 6 + f 20) (b20 : f 8 + f 26 = f 10 + f 24) (b24 : f 0 + f 12 = f 4 + f 8) (b26 : f 2 + f 14 = f 6 + f 10) (d0 : f 3 + f 6 + f 16 + f 21 = f 2 + f 7 + f 17 + f 20) (d1 : f 3 + f 10 + f 16 + f 25 = f 2 + f 11 + f 17 + f 24) (d2 : f 7 + f 8 + f 20 + f 27 = f 4 + f 11 + f 23 + f 24) (h0 : 4 * f 0 = 0 * f 31) (h3 : 4 * f 3 = 4 * f 31) (h7 : 4 * f 7 = 4 * f 31) (h11 : 4 * f 11 = 4 * f 31) (h12 : 4 * f 12 = 4 * f 31) (h14 : 4 * f 14 = 4 * f 31) (h17 : 4 * f 17 = 4 * f 31) (h18 : 4 * f 18 = 4 * f 31) (h21 : 4 * f 21 = 4 * f 31) (h22 : 4 * f 22 = 4 * f 31) (h23 : 4 * f 23 = 4 * f 31) (h25 : 4 * f 25 = 4 * f 31) (h26 : 4 * f 26 = 4 * f 31) (h27 : 4 * f 27 = 4 * f 31) : 4 * f 2 = 2 * f 31 := by grind
theorem s2_4 (f : Nat → R) (b16 : f 0 + f 18 = f 2 + f 16) (b18 : f 4 + f 22 = f 6 + f 20) (b20 : f 8 + f 26 = f 10 + f 24) (b24 : f 0 + f 12 = f 4 + f 8) (d0 : f 3 + f 6 + f 16 + f 21 = f 2 + f 7 + f 17 + f 20) (d1 : f 3 + f 10 + f 16 + f 25 = f 2 + f 11 + f 17 + f 24) (d2 : f 7 + f 8 + f 20 + f 27 = f 4 + f 11 + f 23 + f 24) (h0 : 4 * f 0 = 0 * f 31) (h3 : 4 * f 3 = 4 * f 31) (h7 : 4 * f 7 = 4 * f 31) (h11 : 4 * f 11 = 4 * f 31) (h12 : 4 * f 12 = 4 * f 31) (h17 : 4 * f 17 = 4 * f 31) (h18 : 4 * f 18 = 4 * f 31) (h21 : 4 * f 21 = 4 * f 31) (h22 : 4 * f 22 = 4 * f 31) (h23 : 4 * f 23 = 4 * f 31) (h25 : 4 * f 25 = 4 * f 31) (h26 : 4 * f 26 = 4 * f 31) (h27 : 4 * f 27 = 4 * f 31) : 4 * f 4 = 2 * f 31 := by grind
theorem s2_6 (f : Nat → R) (b16 : f 0 + f 18 = f 2 + f 16) (b18 : f 4 + f 22 = f 6 + f 20) (b20 : f 8 + f 26 = f 10 + f 24) (b24 : f 0 + f 12 = f 4 + f 8) (b26 : f 2 + f 14 = f 6 + f 10) (d0 : f 3 + f 6 + f 16 + f 21 = f 2 + f 7 + f 17 + f 20) (d1 : f 3 + f 10 + f 16 + f 25 = f 2 + f 11 + f 17 + f 24) (d2 : f 7 + f 8 + f 20 + f 27 = f 4 + f 11 + f 23 + f 24) (h0 : 4 * f 0 = 0 * f 31) (h3 : 4 * f 3 = 4 * f 31) (h7 : 4 * f 7 = 4 * f 31) (h11 : 4 * f 11 = 4 * f 31) (h12 : 4 * f 12 = 4 * f 31) (h14 : 4 * f 14 = 4 * f 31) (h17 : 4 * f 17 = 4 * f 31) (h18 : 4 * f 18 = 4 * f 31) (h21 : 4 * f 21 = 4 * f 31) (h22 : 4 * f 22 = 4 * f 31) (h23 : 4 * f 23 = 4 * f 31) (h25 : 4 * f 25 = 4 * f 31) (h26 : 4 * f 26 = 4 * f 31) (h27 : 4 * f 27 = 4 * f 31) : 4 * f 6 = 3 * f 31 := by grind
theorem s2_8 (f : Nat → R) (b16 : f 0 + f 18 = f 2 + f 16) (b18 : f 4 + f 22 = f 6 + f 20) (b20 : f 8 + f 26 = f 10 + f 24) (b24 : f 0 + f 12 = f 4 + f 8) (d0 : f 3 + f 6 + f 16 + f 21 = f 2 + f 7 + f 17 + f 20) (d1 : f 3 + f 10 + f 16 + f 25 = f 2 + f 11 + f 17 + f 24) (d2 : f 7 + f 8 + f 20 + f 27 = f 4 + f 11 + f 23 + f 24) (h0 : 4 * f 0 = 0 * f 31) (h3 : 4 * f 3 = 4 * f 31) (h7 : 4 * f 7 = 4 * f 31) (h11 : 4 * f 11 = 4 * f 31) (h12 : 4 * f 12 = 4 * f 31) (h17 : 4 * f 17 = 4 * f 31) (h18 : 4 * f 18 = 4 * f 31) (h21 : 4 * f 21 = 4 * f 31) (h22 : 4 * f 22 = 4 * f 31) (h23 : 4 * f 23 = 4 * f 31) (h25 : 4 * f 25 = 4 * f 31) (h26 : 4 * f 26 = 4 * f 31) (h27 : 4 * f 27 = 4 * f 31) : 4 * f 8 = 2 * f 31 := by grind
theorem s2_10 (f : Nat → R) (b16 : f 0 + f 18 = f 2 + f 16) (b18 : f 4 + f 22 = f 6 + f 20) (b20 : f 8 + f 26 = f 10 + f 24) (b24 : f 0 + f 12 = f 4 + f 8) (b26 : f 2 + f 14 = f 6 + f 10) (d0 : f 3 + f 6 + f 16 + f 21 = f 2 + f 7 + f 17 + f 20) (d1 : f 3 + f 10 + f 16 + f 25 = f 2 + f 11 + f 17 + f 24) (d2 : f 7 + f 8 + f 20 + f 27 = f 4 + f 11 + f 23 + f 24) (h0 : 4 * f 0 = 0 * f 31) (h3 : 4 * f 3 = 4 * f 31) (h7 : 4 * f 7 = 4 * f 31) (h11 : 4 * f 11 = 4 * f 31) (h12 : 4 * f 12 = 4 * f 31) (h14 : 4 * f 14 = 4 * f 31) (h17 : 4 * f 17 = 4 * f 31) (h18 : 4 * f 18 = 4 * f 31) (h21 : 4 * f 21 = 4 * f 31) (h22 : 4 * f 22 = 4 * f 31) (h23 : 4 * f 23 = 4 * f 31) (h25 : 4 * f 25 = 4 * f 31) (h26 : 4 * f 26 = 4 * f 31) (h27 : 4 * f 27 = 4 * f 31) : 4 * f 10 = 3 * f 31 := by grind
theorem s2_16 (f : Nat → R) (b16 : f 0 + f 18 = f 2 + f 16) (b18 : f 4 + f 22 = f 6 + f 20) (b20 : f 8 + f 26 = f 10 + f 24) (b24 : f 0 + f 12 = f 4 + f 8) (b26 : f 2 + f 14 = f 6 + f 10) (d0 : f 3 + f 6 + f 16 + f 21 = f 2 + f 7 + f 17 + f 20) (d1 : f 3 + f 10 + f 16 + f 25 = f 2 + f 11 + f 17 + f 24) (d2 : f 7 + f 8 + f 20 + f 27 = f 4 + f 11 + f 23 + f 24) (h0 : 4 * f 0 = 0 * f 31) (h3 : 4 * f 3 = 4 * f 31) (h7 : 4 * f 7 = 4 * f 31) (h11 : 4 * f 11 = 4 * f 31) (h12 : 4 * f 12 = 4 * f 31) (h14 : 4 * f 14 = 4 * f 31) (h17 : 4 * f 17 = 4 * f 31) (h18 : 4 * f 18 = 4 * f 31) (h21 : 4 * f 21 = 4 * f 31) (h22 : 4 * f 22 = 4 * f 31) (h23 : 4 * f 23 = 4 * f 31) (h25 : 4 * f 25 = 4 * f 31) (h26 : 4 * f 26 = 4 * f 31) (h27 : 4 * f 27 = 4 * f 31) : 4 * f 16 = 2 * f 31 := by grind
theorem s2_20 (f : Nat → R) (b16 : f 0 + f 18 = f 2 + f 16) (b18 : f 4 + f 22 = f 6 + f 20) (b20 : f 8 + f 26 = f 10 + f 24) (b24 : f 0 + f 12 = f 4 + f 8) (b26 : f 2 + f 14 = f 6 + f 10) (d0 : f 3 + f 6 + f 16 + f 21 = f 2 + f 7 + f 17 + f 20) (d1 : f 3 + f 10 + f 16 + f 25 = f 2 + f 11 + f 17 + f 24) (d2 : f 7 + f 8 + f 20 + f 27 = f 4 + f 11 + f 23 + f 24) (h0 : 4 * f 0 = 0 * f 31) (h3 : 4 * f 3 = 4 * f 31) (h7 : 4 * f 7 = 4 * f 31) (h11 : 4 * f 11 = 4 * f 31) (h12 : 4 * f 12 = 4 * f 31) (h14 : 4 * f 14 = 4 * f 31) (h17 : 4 * f 17 = 4 * f 31) (h18 : 4 * f 18 = 4 * f 31) (h21 : 4 * f 21 = 4 * f 31) (h22 : 4 * f 22 = 4 * f 31) (h23 : 4 * f 23 = 4 * f 31) (h25 : 4 * f 25 = 4 * f 31) (h26 : 4 * f 26 = 4 * f 31) (h27 : 4 * f 27 = 4 * f 31) : 4 * f 20 = 3 * f 31 := by grind
theorem s2_24 (f : Nat → R) (b16 : f 0 + f 18 = f 2 + f 16) (b18 : f 4 + f 22 = f 6 + f 20) (b20 : f 8 + f 26 = f 10 + f 24) (b24 : f 0 + f 12 = f 4 + f 8) (b26 : f 2 + f 14 = f 6 + f 10) (d0 : f 3 + f 6 + f 16 + f 21 = f 2 + f 7 + f 17 + f 20) (d1 : f 3 + f 10 + f 16 + f 25 = f 2 + f 11 + f 17 + f 24) (d2 : f 7 + f 8 + f 20 + f 27 = f 4 + f 11 + f 23 + f 24) (h0 : 4 * f 0 = 0 * f 31) (h3 : 4 * f 3 = 4 * f 31) (h7 : 4 * f 7 = 4 * f 31) (h11 : 4 * f 11 = 4 * f 31) (h12 : 4 * f 12 = 4 * f 31) (h14 : 4 * f 14 = 4 * f 31) (h17 : 4 * f 17 = 4 * f 31) (h18 : 4 * f 18 = 4 * f 31) (h21 : 4 * f 21 = 4 * f 31) (h22 : 4 * f 22 = 4 * f 31) (h23 : 4 * f 23 = 4 * f 31) (h25 : 4 * f 25 = 4 * f 31) (h26 : 4 * f 26 = 4 * f 31) (h27 : 4 * f 27 = 4 * f 31) : 4 * f 24 = 3 * f 31 := by grind
theorem k2_0 (f : Nat → R) (h : 4 * f 0 = 0 * f 31) : 4 * f 0 = ((0 : Nat) : R) * f 31 := by grind
theorem k2_1 (f : Nat → R) (h : 4 * f 1 = 4 * f 31) : 4 * f 1 = ((4 : Nat) : R) * f 31 := by grind
theorem k2_2 (f : Nat → R) (h : 4 * f 2 = 2 * f 31) : 4 * f 2 = ((2 : Nat) : R) * f 31 := by grind
theorem k2_3 (f : Nat → R) (h : 4 * f 3 = 4 * f 31) : 4 * f 3 = ((4 : Nat) : R) * f 31 := by grind
theorem k2_4 (f : Nat → R) (h : 4 * f 4 = 2 * f 31) : 4 * f 4 = ((2 : Nat) : R) * f 31 := by grind
theorem k2_5 (f : Nat → R) (h : 4 * f 5 = 4 * f 31) : 4 * f 5 = ((4 : Nat) : R) * f 31 := by grind
theorem k2_6 (f : Nat → R) (h : 4 * f 6 = 3 * f 31) : 4 * f 6 = ((3 : Nat) : R) * f 31 := by grind
theorem k2_7 (f : Nat → R) (h : 4 * f 7 = 4 * f 31) : 4 * f 7 = ((4 : Nat) : R) * f 31 := by grind
theorem k2_8 (f : Nat → R) (h : 4 * f 8 = 2 * f 31) : 4 * f 8 = ((2 : Nat) : R) * f 31 := by grind
theorem k2_9 (f : Nat → R) (h : 4 * f 9 = 4 * f 31) : 4 * f 9 = ((4 : Nat) : R) * f 31 := by grind
theorem k2_10 (f : Nat → R) (h : 4 * f 10 = 3 * f 31) : 4 * f 10 = ((3 : Nat) : R) * f 31 := by grind
theorem k2_11 (f : Nat → R) (h : 4 * f 11 = 4 * f 31) : 4 * f 11 = ((4 : Nat) : R) * f 31 := by grind
theorem k2_12 (f : Nat → R) (h : 4 * f 12 = 4 * f 31) : 4 * f 12 = ((4 : Nat) : R) * f 31 := by grind
theorem k2_13 (f : Nat → R) (h : 4 * f 13 = 4 * f 31) : 4 * f 13 = ((4 : Nat) : R) * f 31 := by grind
theorem k2_14 (f : Nat → R) (h : 4 * f 14 = 4 * f 31) : 4 * f 14 = ((4 : Nat) : R) * f 31 := by grind
theorem k2_15 (f : Nat → R) (h : 4 * f 15 = 4 * f 31) : 4 * f 15 = ((4 : Nat) : R) * f 31 := by grind
theorem k2_16 (f : Nat → R) (h : 4 * f 16 = 2 * f 31) : 4 * f 16 = ((2 : Nat) : R) * f 31 := by grind
theorem k2_17 (f : Nat → R) (h : 4 * f 17 = 4 * f 31) : 4 * f 17 = ((4 : Nat) : R) * f 31 := by grind
theorem k2_18 (f : Nat → R) (h : 4 * f 18 = 4 * f 31) : 4 * f 18 = ((4 : Nat) : R) * f 31 := by grind
theorem k2_19 (f : Nat → R) (h : 4 * f 19 = 4 * f 31) : 4 * f 19 = ((4 : Nat) : R) * f 31 := by grind
theorem k2_20 (f : Nat → R) (h : 4 * f 20 = 3 * f 31) : 4 * f 20 = ((3 : Nat) : R) * f 31 := by grind
theorem k2_21 (f : Nat → R) (h : 4 * f 21 = 4 * f 31) : 4 * f 21 = ((4 : Nat) : R) * f 31 := by grind
theorem k2_22 (f : Nat → R) (h : 4 * f 22 = 4 * f 31) : 4 * f 22 = ((4 : Nat) : R) * f 31 := by grind
theorem k2_23 (f : Nat → R) (h : 4 * f 23 = 4 * f 31) : 4 * f 23 = ((4 : Nat) : R) * f 31 := by grind
theorem k2_24 (f : Nat → R) (h : 4 * f 24 = 3 * f 31) : 4 * f 24 = ((3 : Nat) : R) * f 31 := by grind
theorem k2_25 (f : Nat → R) (h : 4 * f 25 = 4 * f 31) : 4 * f 25 = ((4 : Nat) : R) * f 31 := by grind
theorem k2_26 (f : Nat → R) (h : 4 * f 26 = 4 * f 31) : 4 * f 26 = ((4 : Nat) : R) * f 31 := by grind
theorem k2_27 (f : Nat → R) (h : 4 * f 27 = 4 * f 31) : 4 * f 27 = ((4 : Nat) : R) * f 31 := by grind
theorem k2_28 (f : Nat → R) (h : 4 * f 28 = 4 * f 31) : 4 * f 28 = ((4 : Nat) : R) * f 31 := by grind
theorem k2_29 (f : Nat → R) (h : 4 * f 29 = 4 * f 31) : 4 * f 29 = ((4 : Nat) : R) * f 31 := by grind
theorem k2_30 (f : Nat → R) (h : 4 * f 30 = 4 * f 31) : 4 * f 30 = ((4 : Nat) : R) * f 31 := by grind
theorem k2_31 (f : Nat → R) (h : 4 * f 31 = 4 * f 31) : 4 * f 31 = ((4 : Nat) : R) * f 31 := by grind
theorem face2 {f : Nat → R} (hf : Adm f) (T : Tight (vw o2) f) : ∀ s, s < 32 → 4 * f s = (g s : R) * f 31 := by
  obtain ⟨f0,e,t,b⟩ := rows (u := o2) (w := w2) (k := 1) (tp := tp2) (sb := sb2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hf T
  have p0 := tight_le (u := o2) (w := p20) (k := 1) (by decide +kernel) T
  have m0 := tight_le (u := o2) (w := m20) (k := 1) (by decide +kernel) T
  have p1 := tight_le (u := o2) (w := p21) (k := 1) (by decide +kernel) T
  have m1 := tight_le (u := o2) (w := m21) (k := 1) (by decide +kernel) T
  have p2 := tight_le (u := o2) (w := p22) (k := 1) (by decide +kernel) T
  have m2 := tight_le (u := o2) (w := m22) (k := 1) (by decide +kernel) T
  rw [← e] at p0 m0 p1 m1 p2 m2
  have d0 := q20 f p0 m0
  have d1 := q21 f p1 m1
  have d2 := q22 f p2 m2
  clear p0 m0 p1 m1 p2 m2 e
  have t0 : f 31 = f 30 := t (0, 49140) (by decide +kernel) (by decide)
  have t1 : f 31 = f 29 := t (1, 54600) (by decide +kernel) (by decide)
  have t2 : f 31 = f 27 := t (2, 38220) (by decide +kernel) (by decide)
  have t3 : f 31 = f 23 := t (3, 38220) (by decide +kernel) (by decide)
  have t4 : f 31 = f 15 := t (4, 54600) (by decide +kernel) (by decide)
  have b0 : f 12 + f 15 = f 13 + f 14 := b (0, 1, 12, 2220) (by decide +kernel) (by decide)
  have b1 : f 28 + f 31 = f 29 + f 30 := b (0, 1, 28, 26640) (by decide +kernel) (by decide)
  have b2 : f 18 + f 23 = f 19 + f 22 := b (0, 2, 18, 2688) (by decide +kernel) (by decide)
  have b3 : f 26 + f 31 = f 27 + f 30 := b (0, 2, 26, 32256) (by decide +kernel) (by decide)
  have b4 : f 18 + f 27 = f 19 + f 26 := b (0, 3, 18, 2688) (by decide +kernel) (by decide)
  have b5 : f 22 + f 31 = f 23 + f 30 := b (0, 3, 22, 32256) (by decide +kernel) (by decide)
  have b6 : f 12 + f 29 = f 13 + f 28 := b (0, 4, 12, 2220) (by decide +kernel) (by decide)
  have b7 : f 14 + f 31 = f 15 + f 30 := b (0, 4, 14, 26640) (by decide +kernel) (by decide)
  have b8 : f 1 + f 7 = f 3 + f 5 := b (1, 2, 1, 4388) (by decide +kernel) (by decide)
  have b9 : f 9 + f 15 = f 11 + f 13 := b (1, 2, 9, 16272) (by decide +kernel) (by decide)
  have b10 : f 17 + f 23 = f 19 + f 21 := b (1, 2, 17, 2660) (by decide +kernel) (by decide)
  have b11 : f 25 + f 31 = f 27 + f 29 := b (1, 2, 25, 11260) (by decide +kernel) (by decide)
  have b12 : f 1 + f 11 = f 3 + f 9 := b (1, 3, 1, 2660) (by decide +kernel) (by decide)
  have b13 : f 5 + f 15 = f 7 + f 13 := b (1, 3, 5, 2660) (by decide +kernel) (by decide)
  have b14 : f 17 + f 27 = f 19 + f 25 := b (1, 3, 17, 3340) (by decide +kernel) (by decide)
  have b15 : f 21 + f 31 = f 23 + f 29 := b (1, 3, 21, 25920) (by decide +kernel) (by decide)
  have b16 : f 0 + f 18 = f 2 + f 16 := b (1, 4, 0, 94536) (by decide +kernel) (by decide)
  have b17 : f 1 + f 19 = f 3 + f 17 := b (1, 4, 1, 3340) (by decide +kernel) (by decide)
  have b18 : f 4 + f 22 = f 6 + f 20 := b (1, 4, 4, 4512) (by decide +kernel) (by decide)
  have b19 : f 5 + f 23 = f 7 + f 21 := b (1, 4, 5, 24740) (by decide +kernel) (by decide)
  have b20 : f 8 + f 26 = f 10 + f 24 := b (1, 4, 8, 4512) (by decide +kernel) (by decide)
  have b21 : f 9 + f 27 = f 11 + f 25 := b (1, 4, 9, 16448) (by decide +kernel) (by decide)
  have b22 : f 12 + f 30 = f 14 + f 28 := b (1, 4, 12, 34572) (by decide +kernel) (by decide)
  have b23 : f 13 + f 31 = f 15 + f 29 := b (1, 4, 13, 5060) (by decide +kernel) (by decide)
  have b24 : f 0 + f 12 = f 4 + f 8 := b (2, 3, 0, 47424) (by decide +kernel) (by decide)
  have b25 : f 1 + f 13 = f 5 + f 9 := b (2, 3, 1, 22332) (by decide +kernel) (by decide)
  have b26 : f 2 + f 14 = f 6 + f 10 := b (2, 3, 2, 10152) (by decide +kernel) (by decide)
  have b27 : f 3 + f 15 = f 7 + f 11 := b (2, 3, 3, 3340) (by decide +kernel) (by decide)
  have b28 : f 16 + f 28 = f 20 + f 24 := b (2, 3, 16, 10152) (by decide +kernel) (by decide)
  have b29 : f 17 + f 29 = f 21 + f 25 := b (2, 3, 17, 8040) (by decide +kernel) (by decide)
  have b30 : f 18 + f 30 = f 22 + f 26 := b (2, 3, 18, 34080) (by decide +kernel) (by decide)
  have b31 : f 19 + f 31 = f 23 + f 27 := b (2, 3, 19, 13356) (by decide +kernel) (by decide)
  have b32 : f 1 + f 21 = f 5 + f 17 := b (2, 4, 1, 2040) (by decide +kernel) (by decide)
  have b33 : f 3 + f 23 = f 7 + f 19 := b (2, 4, 3, 2660) (by decide +kernel) (by decide)
  have b34 : f 9 + f 29 = f 13 + f 25 := b (2, 4, 9, 2660) (by decide +kernel) (by decide)
  have b35 : f 11 + f 31 = f 15 + f 27 := b (2, 4, 11, 27220) (by decide +kernel) (by decide)
  have b36 : f 1 + f 25 = f 9 + f 17 := b (3, 4, 1, 10388) (by decide +kernel) (by decide)
  have b37 : f 3 + f 27 = f 11 + f 19 := b (3, 4, 3, 2660) (by decide +kernel) (by decide)
  have b38 : f 5 + f 29 = f 13 + f 21 := b (3, 4, 5, 1360) (by decide +kernel) (by decide)
  have b39 : f 7 + f 31 = f 15 + f 23 := b (3, 4, 7, 20172) (by decide +kernel) (by decide)
  clear t b T hf
  have h0 := s2_0 f f0 
  have h30 := s2_30 f t0 
  have h29 := s2_29 f t1 
  have h27 := s2_27 f t2 
  have h23 := s2_23 f t3 
  have h15 := s2_15 f t4 
  have h28 := s2_28 f b1 h29 h30
  have h26 := s2_26 f b3 h27 h30
  have h22 := s2_22 f b5 h23 h30
  have h14 := s2_14 f b7 h15 h30
  have h25 := s2_25 f b11 h27 h29
  have h21 := s2_21 f b15 h23 h29
  have h12 := s2_12 f b22 h30 h14 h28
  have h13 := s2_13 f b23 h15 h29
  have h17 := s2_17 f b29 h29 h21 h25
  have h18 := s2_18 f b30 h30 h22 h26
  have h19 := s2_19 f b31 h23 h27
  have h9 := s2_9 f b34 h29 h13 h25
  have h11 := s2_11 f b35 h15 h27
  have h1 := s2_1 f b36 h25 h9 h17
  have h3 := s2_3 f b37 h27 h11 h19
  have h5 := s2_5 f b38 h29 h13 h21
  have h7 := s2_7 f b39 h15 h23
  have h2 := s2_2 f b16 b18 b20 b24 b26 d0 d1 d2 h0 h3 h7 h11 h12 h14 h17 h18 h21 h22 h23 h25 h26 h27
  have h4 := s2_4 f b16 b18 b20 b24 d0 d1 d2 h0 h3 h7 h11 h12 h17 h18 h21 h22 h23 h25 h26 h27
  have h6 := s2_6 f b16 b18 b20 b24 b26 d0 d1 d2 h0 h3 h7 h11 h12 h14 h17 h18 h21 h22 h23 h25 h26 h27
  have h8 := s2_8 f b16 b18 b20 b24 d0 d1 d2 h0 h3 h7 h11 h12 h17 h18 h21 h22 h23 h25 h26 h27
  have h10 := s2_10 f b16 b18 b20 b24 b26 d0 d1 d2 h0 h3 h7 h11 h12 h14 h17 h18 h21 h22 h23 h25 h26 h27
  have h16 := s2_16 f b16 b18 b20 b24 b26 d0 d1 d2 h0 h3 h7 h11 h12 h14 h17 h18 h21 h22 h23 h25 h26 h27
  have h20 := s2_20 f b16 b18 b20 b24 b26 d0 d1 d2 h0 h3 h7 h11 h12 h14 h17 h18 h21 h22 h23 h25 h26 h27
  have h24 := s2_24 f b16 b18 b20 b24 b26 d0 d1 d2 h0 h3 h7 h11 h12 h14 h17 h18 h21 h22 h23 h25 h26 h27
  have h31 : 4 * f 31 = 4 * f 31 := rfl
  intro s hs
  match s, hs with
  | 0, _ => rw [show g 0 = 0 from by decide]; exact k2_0 f h0
  | 1, _ => rw [show g 1 = 4 from by decide]; exact k2_1 f h1
  | 2, _ => rw [show g 2 = 2 from by decide]; exact k2_2 f h2
  | 3, _ => rw [show g 3 = 4 from by decide]; exact k2_3 f h3
  | 4, _ => rw [show g 4 = 2 from by decide]; exact k2_4 f h4
  | 5, _ => rw [show g 5 = 4 from by decide]; exact k2_5 f h5
  | 6, _ => rw [show g 6 = 3 from by decide]; exact k2_6 f h6
  | 7, _ => rw [show g 7 = 4 from by decide]; exact k2_7 f h7
  | 8, _ => rw [show g 8 = 2 from by decide]; exact k2_8 f h8
  | 9, _ => rw [show g 9 = 4 from by decide]; exact k2_9 f h9
  | 10, _ => rw [show g 10 = 3 from by decide]; exact k2_10 f h10
  | 11, _ => rw [show g 11 = 4 from by decide]; exact k2_11 f h11
  | 12, _ => rw [show g 12 = 4 from by decide]; exact k2_12 f h12
  | 13, _ => rw [show g 13 = 4 from by decide]; exact k2_13 f h13
  | 14, _ => rw [show g 14 = 4 from by decide]; exact k2_14 f h14
  | 15, _ => rw [show g 15 = 4 from by decide]; exact k2_15 f h15
  | 16, _ => rw [show g 16 = 2 from by decide]; exact k2_16 f h16
  | 17, _ => rw [show g 17 = 4 from by decide]; exact k2_17 f h17
  | 18, _ => rw [show g 18 = 4 from by decide]; exact k2_18 f h18
  | 19, _ => rw [show g 19 = 4 from by decide]; exact k2_19 f h19
  | 20, _ => rw [show g 20 = 3 from by decide]; exact k2_20 f h20
  | 21, _ => rw [show g 21 = 4 from by decide]; exact k2_21 f h21
  | 22, _ => rw [show g 22 = 4 from by decide]; exact k2_22 f h22
  | 23, _ => rw [show g 23 = 4 from by decide]; exact k2_23 f h23
  | 24, _ => rw [show g 24 = 3 from by decide]; exact k2_24 f h24
  | 25, _ => rw [show g 25 = 4 from by decide]; exact k2_25 f h25
  | 26, _ => rw [show g 26 = 4 from by decide]; exact k2_26 f h26
  | 27, _ => rw [show g 27 = 4 from by decide]; exact k2_27 f h27
  | 28, _ => rw [show g 28 = 4 from by decide]; exact k2_28 f h28
  | 29, _ => rw [show g 29 = 4 from by decide]; exact k2_29 f h29
  | 30, _ => rw [show g 30 = 4 from by decide]; exact k2_30 f h30
  | 31, _ => rw [show g 31 = 4 from by decide]; exact k2_31 f h31
  | n+32, h => omega
#print axioms face1
#print axioms face2
end Face
