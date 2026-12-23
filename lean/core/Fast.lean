import Walk
open Lean Grind Check Table Walk
/-! Fast version of the same check: direct recursors and basic operations of `Nat`, which the kernel of Lean evaluates with big integers. `fchk = true` implies `chk = true`. -/
namespace Fast
set_option maxHeartbeats 400000
set_option exponentiation.threshold 100000

noncomputable def fall {α : Type} (p : α → Bool) (l : List α) : Bool :=
  List.rec true (fun a _ ih => Bool.rec false ih (p a)) l
noncomputable def fsum {α : Type} (g : α → Nat) (l : List α) : Nat :=
  List.rec 0 (fun a _ ih => Nat.add (g a) ih) l
theorem fall_iff {α : Type} (p : α → Bool) (l : List α) : fall p l = true ↔ ∀ a, a ∈ l → p a = true := by
  induction l with
  | nil => simp [fall]
  | cons a l ih =>
    have : fall p (a::l) = (Bool.rec false (fall p l) (p a) : Bool) := rfl
    rw [this]
    cases q : p a <;> simp [q, ih]
theorem fsum_cons {α : Type} (g : α → Nat) (a : α) (l : List α) : fsum g (a::l) = g a + fsum g l := rfl
theorem fsum_nil {α : Type} (g : α → Nat) : fsum g [] = 0 := rfl

/-- the 15 moments (5 means and 10 products) packed in base 2^64 -/
def gm (n s : Nat) : Nat :=
  if n < 5 then bit n s else (fun q : Nat × Nat => bit q.1 s * bit q.2 s) (pairs5.getD (n-5) (0,0))
def codes : List Nat := (List.range 32).map (fun s => P (fun n => gm n s) 15)
def Code : Nat := (List.range 32).foldr (fun s a => P (fun n => gm n s) 15 + 2^1024 * a) 0
def CT : Nat := 0x1000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000000000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000100000000000000010000000000000000000000000000000000000000000000010000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000010000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000100000000000000010000000000000000000000000000000100000000000000010000000000000000000000000000000100000000000000010000000000000001000000000000000000000000000000010000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000100000000000000000000000000000000000000000000000100000000000000010000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000010000000000000000000000000000000100000000000000010000000000000001000000000000000000000000000000010000000000000001000000000000000100000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000100000000000000000000000000000000000000000000000100000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000001000000000000000000000000000000010000000000000001000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000010000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000010000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000000000000000000001000000000000000100000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
/-- code of the mask s, read from a literal -/
def cd (s : Nat) : Nat := Nat.mod (Nat.div CT (Nat.pow 2 (Nat.mul 1024 s))) (Nat.pow 2 1024)
theorem cd_ok : ((List.range 32).all fun s => Nat.beq (cd s) (P (fun n => gm n s) 15)) = true := by decide +kernel
theorem cd_eq (s : Nat) (h : s < 32) : cd s = P (fun n => gm n s) 15 :=
  Nat.eq_of_beq_eq_true (List.all_eq_true.mp cd_ok s (List.mem_range.mpr h))

theorem P_congr (c d : Nat → Nat) (n : Nat) (h : ∀ s, s < n → c s = d s) : P c n = P d n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [P]; rw [ih (fun s hs => h s (by omega)), h n (by omega)]
theorem P_mul (a : Nat) (c : Nat → Nat) (n : Nat) : P (fun s => a * c s) n = a * P c n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [P, ih, Nat.mul_add, Nat.mul_assoc]

/-- sum of codes -/
noncomputable def mom (l : M) : Nat := fsum (fun a => Nat.mul a.2 (cd a.1)) l
theorem mom_P (l : M) (h : small l = true) : mom l = P (fun n => linN l (gm n)) 15 := by
  induction l with
  | nil => exact (P_zero 15).symm
  | cons a l ih =>
    obtain ⟨t,x⟩ := a
    obtain ⟨ht,hl⟩ := small_cons h
    have e : mom ((t,x)::l) = x * cd t + mom l := rfl
    have e2 : (fun n => linN ((t,x)::l) (gm n)) = fun n => x * gm n t + linN l (gm n) := by funext n; rfl
    rw [e, e2, P_add, P_mul, ih hl, cd_eq t ht]
theorem gm_le (n s : Nat) : gm n s ≤ 1 := by
  have b : ∀ i, bit i s ≤ 1 := by intro i; unfold bit; omega
  unfold gm
  split
  · exact b n
  · exact Nat.le_trans (Nat.mul_le_mul (b _) (b _)) (by omega)
theorem linN_le (l : M) (g : Nat → Nat) (hg : ∀ s, g s ≤ 1) : linN l g ≤ tot l := by
  induction l with
  | nil => simp [linN, tot]
  | cons a l ih =>
    obtain ⟨t,x⟩ := a
    simp only [linN, tot]
    have := Nat.mul_le_mul_left x (hg t)
    omega
/-- mean n (0..4) read from the packed code -/
def dig (c n : Nat) : Nat := Nat.mod (Nat.div c (Nat.pow 2 (Nat.mul 64 n))) (Nat.pow 2 64)
theorem P_split (c : Nat → Nat) (hc : ∀ s, c s < 2^64) (n k : Nat) (h : n < k) : dig (P c k) n = c n := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hp : 0 < 2^(64*n) := Nat.pos_of_ne_zero (by simp)
    show P c (k+1) / 2^(64*n) % 2^64 = c n
    by_cases q : n = k
    · subst q
      simp only [P]
      rw [Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt (P_lt c hc n), Nat.zero_add, Nat.mod_eq_of_lt (hc n)]
    · have a : c k * 2^(64*k) = (c k * 2^(64*(k-n-1)) * 2^64) * 2^(64*n) := by
        rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
        congr 2; omega
      simp only [P]
      rw [a, Nat.add_mul_div_right _ _ hp, Nat.add_mul_mod_self_right]
      exact ih (by omega)

/-- right-hand side of the moments, from the codes cu, cv -/
def rhs (cu cv d e k n : Nat) : Nat :=
  if n < 5 then 416*k*(e * dig cu n + d * dig cv n)
  else (fun q : Nat × Nat => 416*k*(dig cu q.1 * dig cv q.2 + dig cu q.2 * dig cv q.1)) (pairs5.getD (n-5) (0,0))
def one5 (cu cv d e c n : Nat) : Nat := Nat.mul c (Nat.add (Nat.mul e (dig cu n)) (Nat.mul d (dig cv n)))
def two5 (cu cv c i j : Nat) : Nat :=
  Nat.mul c (Nat.add (Nat.mul (dig cu i) (dig cv j)) (Nat.mul (dig cu j) (dig cv i)))
def sh (n x : Nat) : Nat := Nat.mul x (Nat.pow 2 (Nat.mul 64 n))
def frhs (cu cv d e c : Nat) : Nat :=
  Nat.add (one5 cu cv d e c 0) (Nat.add (sh 1 (one5 cu cv d e c 1)) (Nat.add (sh 2 (one5 cu cv d e c 2))
  (Nat.add (sh 3 (one5 cu cv d e c 3)) (Nat.add (sh 4 (one5 cu cv d e c 4))
  (Nat.add (sh 5 (two5 cu cv c 0 1)) (Nat.add (sh 6 (two5 cu cv c 0 2)) (Nat.add (sh 7 (two5 cu cv c 0 3))
  (Nat.add (sh 8 (two5 cu cv c 0 4)) (Nat.add (sh 9 (two5 cu cv c 1 2)) (Nat.add (sh 10 (two5 cu cv c 1 3))
  (Nat.add (sh 11 (two5 cu cv c 1 4)) (Nat.add (sh 12 (two5 cu cv c 2 3)) (Nat.add (sh 13 (two5 cu cv c 2 4))
  (sh 14 (two5 cu cv c 3 4)))))))))))))))

/-- for each vertex: moment code, mass and packing -/
abbrev Tab := List (Nat × Nat × Nat)
noncomputable def pks (l : M) : Nat := fsum (fun a => Nat.mul a.2 (Nat.pow 2 (Nat.mul 64 a.1))) l
noncomputable def tots (l : M) : Nat := fsum (fun a => a.2) l
noncomputable def smalls (l : M) : Bool := fall (fun a => Nat.blt a.1 32) l
def tabok : List M → Tab → Prop
  | [], [] => True
  | m::T, q::tb => (small m = true ∧ mom m = q.1 ∧ tot m = q.2.1 ∧ pk m = q.2.2) ∧ tabok T tb
  | _, _ => False
theorem pks_eq (l : M) : pks l = pk l := by
  induction l with
  | nil => rfl
  | cons a l ih => obtain ⟨t,x⟩ := a; exact congrArg (x * 2^(64*t) + ·) ih
theorem tots_eq (l : M) : tots l = tot l := by
  induction l with
  | nil => rfl
  | cons a l ih => obtain ⟨t,x⟩ := a; exact congrArg (x + ·) ih
theorem smalls_eq (l : M) (h : smalls l = true) : small l = true := by
  unfold smalls at h; rw [fall_iff] at h
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨t,x⟩ := a
    simp only [small, Bool.and_eq_true]
    exact ⟨h _ List.mem_cons_self, ih (fun a ha => h a (by simp [ha]))⟩
noncomputable def tabchk (T : List M) : Tab → Bool :=
  List.rec (fun tb => Nat.beq tb.length 0)
    (fun m _ ih tb => List.rec false (fun q tb' _ => Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false (ih tb')
      (Nat.beq (pks m) q.2.2)) (Nat.beq (tots m) q.2.1)) (Nat.beq (mom m) q.1)) (smalls m)) tb) T
theorem brec {a b : Bool} (h : (Bool.rec false b a : Bool) = true) : a = true ∧ b = true := by
  cases a <;> simp_all
theorem tabchk_ok (T : List M) (tb : Tab) (h : tabchk T tb = true) : tabok T tb := by
  induction T generalizing tb with
  | nil =>
    cases tb with
    | nil => trivial
    | cons q tb => exact absurd h (by simp [tabchk])
  | cons m T ih =>
    cases tb with
    | nil => exact absurd h (by simp [tabchk])
    | cons q tb =>
      have h' : (Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false (tabchk T tb)
        (Nat.beq (pks m) q.2.2)) (Nat.beq (tots m) q.2.1)) (Nat.beq (mom m) q.1)) (smalls m) : Bool) = true := h
      obtain ⟨a,h1⟩ := brec h'
      obtain ⟨b,h2⟩ := brec h1
      obtain ⟨c,h3⟩ := brec h2
      obtain ⟨d,h4⟩ := brec h3
      refine ⟨⟨smalls_eq m a, Nat.eq_of_beq_eq_true b, ?_, ?_⟩, ih tb h4⟩
      · rw [← tots_eq]; exact Nat.eq_of_beq_eq_true c
      · rw [← pks_eq]; exact Nat.eq_of_beq_eq_true d
theorem tab_get (T : List M) (tb : Tab) (h : tabok T tb) (i : Nat) :
    small (get T i) = true ∧ mom (get T i) = (tb.getD i (0,0,0)).1 ∧
    tot (get T i) = (tb.getD i (0,0,0)).2.1 ∧ pk (get T i) = (tb.getD i (0,0,0)).2.2 := by
  induction T generalizing tb i with
  | nil =>
    cases tb with
    | nil => exact ⟨rfl,rfl,rfl,rfl⟩
    | cons => exact h.elim
  | cons m T ih =>
    cases tb with
    | nil => exact h.elim
    | cons q tb =>
      cases i with
      | zero => exact h.1
      | succ i => exact ih tb h.2 i

/-- rows -/
def pw (s : Nat) : Nat := Nat.pow 2 (Nat.mul 64 s)
def bz (i A : Nat) : Bool := Nat.beq (Nat.mod (Nat.div A (Nat.pow 2 i)) 2) 0
noncomputable def soks (l : List (Nat × Nat × Nat × Nat)) : Bool :=
  fall (fun a => Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false (bz a.2.1 a.2.2.1) (bz a.1 a.2.2.1))
    (Nat.blt a.2.2.1 32)) (Nat.blt a.2.1 5)) (Nat.blt a.1 a.2.1)) l
noncomputable def toks (l : List (Nat × Nat)) : Bool := fall (fun a => Nat.blt a.1 5) l
noncomputable def sneg' (l : List (Nat × Nat × Nat × Nat)) : Nat :=
  fsum (fun a => Nat.mul a.2.2.2 (Nat.add (pw a.2.2.1) (pw (Nat.lor (Nat.lor a.2.2.1 (Nat.pow 2 a.1)) (Nat.pow 2 a.2.1))))) l
noncomputable def spos' (l : List (Nat × Nat × Nat × Nat)) : Nat :=
  fsum (fun a => Nat.mul a.2.2.2 (Nat.add (pw (Nat.lor a.2.2.1 (Nat.pow 2 a.1))) (pw (Nat.lor a.2.2.1 (Nat.pow 2 a.2.1))))) l
noncomputable def stot (l : List (Nat × Nat × Nat × Nat)) : Nat := fsum (fun a => a.2.2.2) l
noncomputable def tneg' (l : List (Nat × Nat)) : Nat := fsum (fun a => Nat.mul a.2 (pw (Nat.xor 31 (Nat.pow 2 a.1)))) l
noncomputable def ttot (l : List (Nat × Nat)) : Nat := fsum (fun a => a.2) l

theorem sneg_eq (l : List (Nat × Nat × Nat × Nat)) : pk (sneg l) = sneg' l ∧ tot (sneg l) = 2 * stot l := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons a l ih =>
    obtain ⟨i,j,A,m⟩ := a
    have e1 : sneg' ((i,j,A,m)::l) = m * (2^(64*A) + 2^(64*(A ||| 2^i ||| 2^j))) + sneg' l := rfl
    have e2 : stot ((i,j,A,m)::l) = m + stot l := rfl
    simp only [sneg, pk, tot, ih.1, ih.2, e1, e2, Nat.mul_add]; constructor <;> omega
theorem spos_eq (l : List (Nat × Nat × Nat × Nat)) : pk (spos l) = spos' l ∧ tot (spos l) = 2 * stot l := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons a l ih =>
    obtain ⟨i,j,A,m⟩ := a
    have e1 : spos' ((i,j,A,m)::l) = m * (2^(64*(A ||| 2^i)) + 2^(64*(A ||| 2^j))) + spos' l := rfl
    have e2 : stot ((i,j,A,m)::l) = m + stot l := rfl
    simp only [spos, pk, tot, ih.1, ih.2, e1, e2, Nat.mul_add]; constructor <;> omega
theorem tneg_eq (l : List (Nat × Nat)) : pk (tneg l) = tneg' l ∧ tot (tneg l) = ttot l := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons a l ih =>
    obtain ⟨i,m⟩ := a
    have e1 : tneg' ((i,m)::l) = m * 2^(64*(31 ^^^ 2^i)) + tneg' l := rfl
    have e2 : ttot ((i,m)::l) = m + ttot l := rfl
    simp only [tneg, pk, tot, ih.1, ih.2, e1, e2]; constructor <;> trivial
theorem tpos_eq (l : List (Nat × Nat)) : pk (tpos l) = ttot l * 2^(64*31) ∧ tot (tpos l) = ttot l := by
  induction l with
  | nil => exact ⟨by simp [tpos, pk, ttot, fsum],rfl⟩
  | cons a l ih =>
    obtain ⟨i,m⟩ := a
    have e2 : ttot ((i,m)::l) = m + ttot l := rfl
    simp only [tpos, pk, tot, ih.1, ih.2, e2, Nat.add_mul]; constructor <;> trivial
theorem toks_eq (l : List (Nat × Nat)) (h : toks l = true) : tok l = true := by
  unfold toks at h; rw [fall_iff] at h
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨i,m⟩ := a
    simp only [tok, Bool.and_eq_true]
    exact ⟨h _ List.mem_cons_self, ih (fun a ha => h a (by simp [ha]))⟩
theorem soks_eq (l : List (Nat × Nat × Nat × Nat)) (h : soks l = true) : sok l = true := by
  unfold soks at h; rw [fall_iff] at h
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨i,j,A,m⟩ := a
    obtain ⟨h1,q⟩ := brec (h _ List.mem_cons_self)
    obtain ⟨h2,q⟩ := brec q
    obtain ⟨h3,q⟩ := brec q
    obtain ⟨h4,h5⟩ := brec q
    simp only [sok, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩, ih (fun a ha => h a (by simp [ha]))⟩
theorem or32 {A i : Nat} (h : A < 32) (hi : i < 5) : A ||| 2^i < 32 := by
  have : 2^i < 2^5 := Nat.pow_lt_pow_right (by omega) hi
  exact Nat.or_lt_two_pow (n := 5) h this
theorem small_rows (l : List (Nat × Nat × Nat × Nat)) (h : sok l = true) :
    small (sneg l) = true ∧ small (spos l) = true := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons a l ih =>
    obtain ⟨i,j,A,m⟩ := a
    simp only [sok, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,_⟩,_⟩,k⟩ := h
    have q := ih k
    have hi := or32 c (show i < 5 by omega)
    simp only [sneg, spos, small, Bool.and_eq_true, Nat.blt_eq]
    exact ⟨⟨c, or32 hi b, q.1⟩, ⟨hi, or32 c b, q.2⟩⟩
theorem small_tops (l : List (Nat × Nat)) (h : tok l = true) :
    small (tneg l) = true ∧ small (tpos l) = true := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons a l ih =>
    obtain ⟨i,m⟩ := a
    simp only [tok, Bool.and_eq_true, Nat.blt_eq] at h
    have q := ih h.2
    have : (31 ^^^ 2^i) < 2^5 := Nat.xor_lt_two_pow (by omega) (Nat.pow_lt_pow_right (by omega) h.1)
    simp only [tneg, tpos, small, Bool.and_eq_true, Nat.blt_eq]
    exact ⟨⟨by omega, q.1⟩, ⟨by omega, q.2⟩⟩
theorem pk_append (l m : M) : pk (l ++ m) = pk l + pk m := by
  induction l with
  | nil => simp [pk]
  | cons a l ih => obtain ⟨t,x⟩ := a; simp only [List.cons_append, pk, ih]; omega
theorem tot_append (l m : M) : tot (l ++ m) = tot l + tot m := by
  induction l with
  | nil => simp [tot]
  | cons a l ih => obtain ⟨t,x⟩ := a; simp only [List.cons_append, tot, ih]; omega
theorem pk_scale (c : Nat) (l : M) : pk (scale c l) = c * pk l := by
  induction l with
  | nil => rfl
  | cons a l ih => obtain ⟨t,x⟩ := a; simp only [scale, pk, ih, Nat.mul_add, Nat.mul_assoc]
theorem tot_scale (c : Nat) (l : M) : tot (scale c l) = c * tot l := by
  induction l with
  | nil => rfl
  | cons a l ih => obtain ⟨t,x⟩ := a; simp only [scale, tot, ih, Nat.mul_add]

def tl (tb : Tab) (i : Nat) : Nat × Nat × Nat := tb.getD i (0,0,0)
noncomputable def fchk (tb : Tab) (r : Rec) : Bool :=
  Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false
  (Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false
    (Nat.beq (Nat.add (pks r.w) (Nat.add (tneg' r.tp) (sneg' r.sb)))
      (Nat.add (Nat.mul (Nat.mul (Nat.mul 311 r.k) r.e) (tl tb r.u).2.2) (Nat.add (Nat.mul (Nat.mul (Nat.mul 311 r.k) r.d) (tl tb r.v).2.2)
        (Nat.add (Nat.mul (Nat.mul (Nat.mul 210 r.d) r.e) r.k) (Nat.add (Nat.mul (ttot r.tp) (Nat.pow 2 1984)) (spos' r.sb))))))
    (Nat.blt (Nat.add (Nat.mul (Nat.mul (Nat.mul 832 r.d) r.e) r.k) (Nat.add (ttot r.tp) (Nat.mul 2 (stot r.sb)))) (Nat.pow 2 64)))
    (soks r.sb)) (toks r.tp))
    (Nat.beq (mom r.w) (frhs (tl tb r.u).1 (tl tb r.v).1 r.d r.e (Nat.mul 416 r.k))))
    (Nat.beq (tots r.w) (Nat.mul (Nat.mul (Nat.mul 832 r.d) r.e) r.k))) (smalls r.w))
    (Nat.beq (tl tb r.v).2.1 r.e)) (Nat.beq (tl tb r.u).2.1 r.d))
    (Nat.blt r.v 256)) (Nat.blt r.u 256)) (Nat.blt 0 (Nat.mul (Nat.mul r.k r.d) r.e))

theorem frhs_P (cu cv d e k : Nat) : frhs cu cv d e (416*k) = P (rhs cu cv d e k) 15 := by
  have h : ∀ n, rhs cu cv d e k n = rhs cu cv d e k n := fun _ => rfl
  simp only [P, frhs, sh, one5, two5]
  simp only [rhs, pairs5]
  simp
  omega
theorem rhs_eq (u v : M) (su : small u = true) (sv : small v = true) (k n : Nat) (hn : n < 15) (b1 : tot u < 2^64) (b2 : tot v < 2^64) :
    rhs (mom u) (mom v) (tot u) (tot v) k n =
      if n < 5 then 416*k*(tot v * linN u (gm n) + tot u * linN v (gm n))
      else (fun q : Nat × Nat => 416*k*(linN u (bit q.1) * linN v (bit q.2) + linN u (bit q.2) * linN v (bit q.1))) (pairs5.getD (n-5) (0,0)) := by
  have du : ∀ i, i < 15 → dig (mom u) i = linN u (gm i) := fun i hi => by
    rw [mom_P u su]; exact P_split _ (fun s => Nat.lt_of_le_of_lt (linN_le u _ (gm_le s)) b1) i 15 hi
  have dv : ∀ i, i < 15 → dig (mom v) i = linN v (gm i) := fun i hi => by
    rw [mom_P v sv]; exact P_split _ (fun s => Nat.lt_of_le_of_lt (linN_le v _ (gm_le s)) b2) i 15 hi
  have gb : ∀ i, i < 5 → gm i = bit i := fun i hi => by funext s; simp [gm, hi]
  unfold rhs
  by_cases c : n < 5
  · rw [if_pos c, if_pos c, du n hn, dv n hn]
  · rw [if_neg c, if_neg c]
    have key : ∀ q, q ∈ pairs5 → q.1 < 5 ∧ q.2 < 5 := by decide
    have mem : pairs5.getD (n-5) (0,0) ∈ pairs5 := by
      have : n - 5 < pairs5.length := by simp [pairs5]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]
      exact List.getElem_mem this
    obtain ⟨a,b⟩ := key _ mem
    simp only
    rw [du _ (by omega), du _ (by omega), dv _ (by omega), dv _ (by omega), gb _ a, gb _ b]

theorem moments_ok (u v w : M) (su : small u = true) (sv : small v = true) (sw : small w = true) (k : Nat)
    (hk : 0 < k) (hw : tot w = 832 * tot u * tot v * k) (hb : tot w < 2^64) (pu : 0 < tot u) (pv : 0 < tot v)
    (h : mom w = frhs (mom u) (mom v) (tot u) (tot v) (416*k)) : moments u v w (tot u) (tot v) k = true := by
  have big (a b c : Nat) (hb : 0 < b) (hc : 0 < c) : a ≤ a * b * c := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl a) (show 1 ≤ b by omega)) (show 1 ≤ c by omega)
    simpa using this
  have b1 : tot u < 2^64 := by
    have q : tot u ≤ tot u * (832 * tot v) * k := big _ _ _ (by omega) hk
    have : tot u * (832 * tot v) * k = 832 * tot u * tot v * k := by grind
    omega
  have b2 : tot v < 2^64 := by
    have q : tot v ≤ tot v * (832 * tot u) * k := big _ _ _ (by omega) hk
    have : tot v * (832 * tot u) * k = 832 * tot u * tot v * k := by grind
    omega
  rw [mom_P w sw, frhs_P] at h
  have lu := fun g hg => linN_le u g hg
  have lv := fun g hg => linN_le v g hg
  have bnd (x y : Nat) (hx : x ≤ tot u * tot v) (hy : y ≤ tot u * tot v) : 416*k*(x + y) < 2^64 := by
    have q := Nat.mul_le_mul_left (416*k) (Nat.add_le_add hx hy)
    have : 416*k*(tot u * tot v + tot u * tot v) = 832 * tot u * tot v * k := by grind
    omega
  have b01 : ∀ i s, bit i s ≤ 1 := by intro i s; unfold bit; omega
  -- outside 0..14 the value zero is used, so that injectivity applies
  let c : Nat → Nat := fun n => if n < 15 then linN w (gm n) else 0
  let d : Nat → Nat := fun n => if n < 15 then rhs (mom u) (mom v) (tot u) (tot v) k n else 0
  have hc : ∀ n, c n < 2^64 := by
    intro n; simp only [c]; split
    · exact Nat.lt_of_le_of_lt (linN_le w _ (gm_le n)) hb
    · omega
  have hd : ∀ n, d n < 2^64 := by
    intro n; simp only [d]; split
    · rename_i hn
      rw [rhs_eq u v su sv k n hn b1 b2]
      split
      · refine bnd _ _ ?_ ?_
        · rw [Nat.mul_comm (tot u)]; exact Nat.mul_le_mul_left _ (lu _ (gm_le n))
        · exact Nat.mul_le_mul_left _ (lv _ (gm_le n))
      · refine bnd _ _ ?_ ?_ <;> exact Nat.mul_le_mul (lu _ (b01 _)) (lv _ (b01 _))
    · omega
  have eq : P c 15 = P d 15 := by
    rw [P_congr c (fun n => linN w (gm n)) 15 (by intro s hs; simp only [c, if_pos hs]),
        P_congr d (rhs (mom u) (mom v) (tot u) (tot v) k) 15 (by intro s hs; simp only [d, if_pos hs])]
    exact h
  have key := P_inj c d hc hd 15 eq
  have at' (n : Nat) (hn : n < 15) : linN w (gm n) =
      if n < 5 then 416*k*(tot v * linN u (gm n) + tot u * linN v (gm n))
      else (fun q : Nat × Nat => 416*k*(linN u (bit q.1) * linN v (bit q.2) + linN u (bit q.2) * linN v (bit q.1))) (pairs5.getD (n-5) (0,0)) := by
    have a := key n hn
    simp only [c, d, if_pos hn] at a
    rw [rhs_eq u v su sv k n hn b1 b2] at a
    exact a
  simp only [moments, Bool.and_eq_true, List.all_eq_true, Nat.beq_eq]
  constructor
  · intro i hi
    have hi5 : i < 5 := by simp at hi; omega
    have a := at' i (by omega)
    have e : gm i = bit i := by funext s; simp [gm, hi5]
    rw [if_pos hi5, e] at a
    exact a
  · intro q hq
    obtain ⟨n,hn,e⟩ : ∃ n, n < 10 ∧ pairs5.getD n (0,0) = q := by
      simp only [pairs5, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with h|h|h|h|h|h|h|h|h|h <;> subst h
      · exact ⟨0,by omega,rfl⟩
      · exact ⟨1,by omega,rfl⟩
      · exact ⟨2,by omega,rfl⟩
      · exact ⟨3,by omega,rfl⟩
      · exact ⟨4,by omega,rfl⟩
      · exact ⟨5,by omega,rfl⟩
      · exact ⟨6,by omega,rfl⟩
      · exact ⟨7,by omega,rfl⟩
      · exact ⟨8,by omega,rfl⟩
      · exact ⟨9,by omega,rfl⟩
    have a := at' (n+5) (by omega)
    have g : gm (n+5) = fun s => bit q.1 s * bit q.2 s := by
      funext s
      simp only [gm]
      rw [if_neg (by omega), Nat.add_sub_cancel, e]
    rw [if_neg (by omega), Nat.add_sub_cancel, e, g] at a
    exact a

theorem fchk_chk (T : List M) (tb : Tab) (ht : tabok T tb) (r : Rec) (h : fchk tb r = true) : chk T r = true := by
  obtain ⟨hk,h⟩ := brec h
  obtain ⟨h1,h⟩ := brec h
  obtain ⟨h2,h⟩ := brec h
  obtain ⟨h3,h⟩ := brec h
  obtain ⟨h4,h⟩ := brec h
  obtain ⟨h5,h⟩ := brec h
  obtain ⟨h6,h⟩ := brec h
  obtain ⟨h7,h⟩ := brec h
  obtain ⟨h8,h⟩ := brec h
  obtain ⟨h9,h⟩ := brec h
  obtain ⟨h10,h11⟩ := brec h
  obtain ⟨su,cu,du,ku⟩ := tab_get T tb ht r.u
  obtain ⟨sv,cv,dv,kv⟩ := tab_get T tb ht r.v
  have hd : tot (Table.get T r.u) = r.d := du.trans (Nat.eq_of_beq_eq_true h3)
  have he : tot (Table.get T r.v) = r.e := dv.trans (Nat.eq_of_beq_eq_true h4)
  have sw := smalls_eq _ h5
  have hw : tot r.w = 832*r.d*r.e*r.k := by rw [← tots_eq]; exact Nat.eq_of_beq_eq_true h6
  have hk' : 0 < r.k * r.d * r.e := by
    have : Nat.blt 0 (r.k * r.d * r.e) = true := hk
    simpa [Nat.blt_eq] using this
  have dp : 0 < r.d := Nat.pos_of_ne_zero (by intro z; rw [z] at hk'; simp at hk')
  have ep : 0 < r.e := Nat.pos_of_ne_zero (by intro z; rw [z] at hk'; simp at hk')
  have kp : 0 < r.k := Nat.pos_of_ne_zero (by intro z; rw [z] at hk'; simp at hk')
  have tt := toks_eq _ h8
  have ss := soks_eq _ h9
  have bd : 832*r.d*r.e*r.k + (ttot r.tp + 2 * stot r.sb) < 2^64 := by
    have : Nat.blt (832*r.d*r.e*r.k + (ttot r.tp + 2 * stot r.sb)) (2^64) = true := h10
    simpa [Nat.blt_eq] using this
  have mm : mom r.w = frhs (mom (Table.get T r.u)) (mom (Table.get T r.v)) r.d r.e (416*r.k) := by
    rw [cu, cv]; exact Nat.eq_of_beq_eq_true h7
  have pe : pks r.w + (tneg' r.tp + sneg' r.sb) = 311*r.k*r.e*(tl tb r.u).2.2 + (311*r.k*r.d*(tl tb r.v).2.2 +
      (210*r.d*r.e*r.k + (ttot r.tp * 2^1984 + spos' r.sb))) := Nat.eq_of_beq_eq_true h11
  have mo : moments (Table.get T r.u) (Table.get T r.v) r.w r.d r.e r.k = true := by
    have := moments_ok _ _ r.w su sv sw r.k kp (by rw [hw, hd, he]) (by omega) (by omega) (by omega)
      (by rw [hd, he]; exact mm)
    rwa [hd, he] at this
  have t1 := small_tops _ tt
  have t2 := small_rows _ ss
  have sm : same (r.w ++ (tneg r.tp ++ sneg r.sb))
    (scale (311*r.k*r.e) (Table.get T r.u) ++ (scale (311*r.k*r.d) (Table.get T r.v) ++
      ((0,210*r.d*r.e*r.k) :: (tpos r.tp ++ spos r.sb)))) = true := by
    simp only [same, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, small_append, small_scale, small,
      pk_append, tot_append, pk_scale, tot_scale, pk, tot, sw, su, sv, t1.1, t1.2, t2.1, t2.2, hd, he, hw,
      (sneg_eq _).1, (sneg_eq _).2, (spos_eq _).1, (spos_eq _).2, (tneg_eq _).1, (tneg_eq _).2, (tpos_eq _).1, (tpos_eq _).2]
    have q1 : 311*r.k*r.e*r.d + (311*r.k*r.d*r.e + 210*r.d*r.e*r.k) = 832*r.d*r.e*r.k := by grind
    rw [pks_eq] at pe
    refine ⟨⟨⟨⟨by trivial,by simp⟩,bd⟩,by omega⟩,?_⟩
    rw [ku, kv]
    rw [pe]
    show _ = _ + (_ + (210*r.d*r.e*r.k * 2^(64*0) + (ttot r.tp * 2^(64*31) + spos' r.sb)))
    rw [show 64*0 = 0 from rfl, show 64*31 = 1984 from rfl, Nat.pow_zero, Nat.mul_one]; rfl
  simp only [chk, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨by simpa [Nat.blt_eq] using kp,h1⟩,h2⟩,by rw [hd]; simp⟩,by rw [he]; simp⟩,su⟩,sv⟩,by rw [hw]; simp⟩,mo⟩,tt⟩,ss⟩,sm⟩

noncomputable def fall_chk (tb : Tab) (l : List Rec) : Bool := fall (fchk tb) l
theorem fall_ok (T : List M) (tb : Tab) (ht : tabchk T tb = true) (l : List Rec) (h : fall_chk tb l = true) :
    l.all (chk T) = true := by
  unfold fall_chk at h
  rw [fall_iff] at h
  rw [List.all_eq_true]
  intro r hr
  exact fchk_chk T tb (tabchk_ok T tb ht) r (h r hr)
#print axioms fall_ok
end Fast
