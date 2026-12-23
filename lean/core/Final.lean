import Main
import D00
import D01
import D02
import D03
import D04
import D05
import D06
import D07
import D08
import D09
import D10
import D11
import D12
import D13
import D14
import D15
import D16
import D17
import D18
import D19
import D20
import D21
import D22
import D23
import D24
import D25
import D26
import D27
import D28
import D29
import D30
open Lean Grind Check Table Walk Tablas Main
/-! COMPLETE THEOREM (five elements). It joins the reduction of the support (Minimum), the classification of supports (Supports), the 31 solved supports (D00..D30) and the transport by permutations (Main). The subsets of {0,..,4} are masks in Fin 32; union = |||, intersection = &&&. -/
namespace Final
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option linter.unusedSectionVars false
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

/-- expectation of f under the measure p on the 32 subsets -/
def Ex (p f : Fin 32 → R) : R := ((List.finRange 32).map fun s => p s * f s).sum
/-- indicator that the element i belongs to the subset -/
def Y (i : Fin 5) (s : Fin 32) : R := if s.val.testBit i.val then 1 else 0
structure Law (p : Fin 32 → R) : Prop where
  pos : ∀ s, 0 ≤ p s
  tot : Ex p (fun _ => 1) = 1
/-- nonnegative, monotone and submodular -/
structure MS (f : Fin 32 → R) : Prop where
  zero : 0 ≤ f 0
  mono : ∀ s t : Fin 32, s &&& t = s → f s ≤ f t
  sub : ∀ s t : Fin 32, f (s ||| t) + f (s &&& t) ≤ f s + f t

def ext (f : Fin 32 → R) (s : Nat) : R := if h : s < 32 then f ⟨s,h⟩ else 0
theorem ext_val (f : Fin 32 → R) (s : Fin 32) : ext f s.val = f s := by simp [ext]
theorem lsum_append (l m : List R) : (l ++ m).sum = l.sum + m.sum := by
  induction l with
  | nil => simp only [List.nil_append, List.sum_nil]; grind
  | cons a l ih => simp only [List.cons_append, List.sum_cons, ih]; grind
theorem fin_sum (n : Nat) (g : Nat → R) : ((List.finRange n).map fun s => g s.val).sum = sum n g := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [List.finRange_succ_last, List.map_append, lsum_append, List.map_map]
    have : ((List.finRange n).map ((fun s : Fin (n+1) => g s.val) ∘ Fin.castSucc)) = (List.finRange n).map fun s => g s.val := by
      apply List.map_congr_left; intro a _; rfl
    rw [this, ih]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Fin.val_last, sum]; grind
theorem Ex_eq (p f : Fin 32 → R) : Ex p f = E (ext p) (ext f) := by
  unfold E Ex
  rw [← fin_sum 32]
  exact congrArg List.sum (List.map_congr_left fun a _ => by simp only [ext_val])
theorem ext_Y (i : Fin 5) (s : Nat) (h : s < 32) : ext (Y (R:=R) i) s = X i.val s := by simp [ext, h, Y, X]
theorem ext_one (s : Nat) (h : s < 32) : ext (fun _ => (1:R)) s = one s := by simp [ext, h, one]
theorem hi_bit (x i : Nat) (hx : x < 32) (hi : ¬ i < 5) : x.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (n := 2) (by omega) (show 5 ≤ i by omega)))

theorem MS.admN {f : Fin 32 → R} (h : MS f) : AdmN (ext f) := by
  refine ⟨?_,?_,?_⟩
  · simpa [ext] using h.zero
  · intro s t hs ht k
    simp only [ext, dif_pos hs, dif_pos ht]
    apply h.mono
    apply Fin.ext
    show (s &&& t) % 32 = s
    have e : s &&& t = s := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and]
      by_cases hi : i < 5
      · cases q : s.testBit i with
        | false => rfl
        | true => simp [k i hi q]
      · simp [hi_bit s i hs hi]
    rw [e]; exact Nat.mod_eq_of_lt hs
  · intro s t u v hs ht hu hv k l
    simp only [ext, dif_pos hs, dif_pos ht, dif_pos hu, dif_pos hv]
    have eu : u = s ||| t := by
      apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_or]
      by_cases hi : i < 5
      · exact k i hi
      · simp [hi_bit _ _ hu hi, hi_bit _ _ hs hi, hi_bit _ _ ht hi]
    have ev : v = s &&& t := by
      apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and]
      by_cases hi : i < 5
      · exact l i hi
      · simp [hi_bit _ _ hv hi, hi_bit _ _ hs hi]
    have q := h.sub ⟨s,hs⟩ ⟨t,ht⟩
    have a : (⟨s,hs⟩ ||| ⟨t,ht⟩ : Fin 32) = ⟨u,hu⟩ := by
      apply Fin.ext; show (s ||| t) % 32 = u; rw [← eu]; exact Nat.mod_eq_of_lt hu
    have b : (⟨s,hs⟩ &&& ⟨t,ht⟩ : Fin 32) = ⟨v,hv⟩ := by
      apply Fin.ext; show (s &&& t) % 32 = v; rw [← ev]; exact Nat.mod_eq_of_lt hv
    rw [a,b] at q; exact q

/-! ### The 31 supports -/
theorem basis_solved (a : Nat) (ha : a < 31) : Solved R (Supports.basis a) := by
  match a, ha with
  | 0, _ => exact D00.solved
  | 1, _ => exact D01.solved
  | 2, _ => exact D02.solved
  | 3, _ => exact D03.solved
  | 4, _ => exact D04.solved
  | 5, _ => exact D05.solved
  | 6, _ => exact D06.solved
  | 7, _ => exact D07.solved
  | 8, _ => exact D08.solved
  | 9, _ => exact D09.solved
  | 10, _ => exact D10.solved
  | 11, _ => exact D11.solved
  | 12, _ => exact D12.solved
  | 13, _ => exact D13.solved
  | 14, _ => exact D14.solved
  | 15, _ => exact D15.solved
  | 16, _ => exact D16.solved
  | 17, _ => exact D17.solved
  | 18, _ => exact D18.solved
  | 19, _ => exact D19.solved
  | 20, _ => exact D20.solved
  | 21, _ => exact D21.solved
  | 22, _ => exact D22.solved
  | 23, _ => exact D23.solved
  | 24, _ => exact D24.solved
  | 25, _ => exact D25.solved
  | 26, _ => exact D26.solved
  | 27, _ => exact D27.solved
  | 28, _ => exact D28.solved
  | 29, _ => exact D29.solved
  | 30, _ => exact D30.solved
  | n+31, h => omega

/-! ### Exchanges: a, b with a ⊂ b that differ in two or more elements -/
def edge (j : Fin 131) : Minimum.Edge (Fin 32) :=
  let q := ex.getD j.val (0,3,0)
  { a := Fin.ofNat 32 q.2.1, b := Fin.ofNat 32 q.1, u := Fin.ofNat 32 (q.1 ||| 2^q.2.2), v := Fin.ofNat 32 (q.2.1 ^^^ 2^q.2.2) }
def cnt (s : Fin 32) : Nat := (List.range 5).foldl (fun c i => c + (s.val >>> i) % 2) 0
def edgeOk (j : Fin 131) : Bool :=
  let e := edge j
  (e.u ||| e.v) == e.a && (e.u &&& e.v) == e.b && e.a != e.b &&
  Nat.blt (cnt e.u ^ 2 + cnt e.v ^ 2) (cnt e.a ^ 2 + cnt e.b ^ 2) &&
  (List.finRange 5).all fun i => ((if e.u.val.testBit i.val then 1 else 0) + (if e.v.val.testBit i.val then 1 else 0) : Nat) ==
    (if e.a.val.testBit i.val then 1 else 0) + (if e.b.val.testBit i.val then 1 else 0)
theorem edges : (List.finRange 131).all edgeOk = true := by decide +kernel
/-- every nested pair that differs in two or more elements is an exchange; the others differ in at most one -/
def pairOk (s t : Fin 32) : Bool :=
  !(s != t && (s &&& t) == s) || (List.finRange 131).any (fun j => (edge j).b == s && (edge j).a == t) ||
    (List.finRange 5).all fun i => (List.finRange 5).all fun j => i == j || s.val.testBit i.val == t.val.testBit i.val || s.val.testBit j.val == t.val.testBit j.val
theorem pairs : ((List.finRange 32).all fun s => (List.finRange 32).all fun t => pairOk s t) = true := by decide +kernel

/-! ### Circuits: each one gives a forbidden direction -/
def circOk (c : Nat) : Bool :=
  let q := rel.getD c ([],[])
  small q.1 && small q.2 && Nat.beq (tot q.1) (tot q.2) && ((List.range 5).all fun i => Nat.beq (linN q.1 (bit i)) (linN q.2 (bit i))) &&
  ((List.range 32).all fun s => (Nat.beq (coef q.1 s) 0 && Nat.beq (coef q.2 s) 0) || (Supports.circuit c).testBit s) &&
  ((List.range 32).any fun s => Nat.blt (coef q.2 s) (coef q.1 s)) && ((List.range 32).any fun s => Nat.blt (coef q.1 s) (coef q.2 s))
theorem circs : ((List.range 150).all circOk) = true := by decide +kernel
/-- every element of a basis is below 32 -/
theorem basis32 : ((List.range 31).all fun a => (Supports.basis a).all fun b => Nat.blt b 32) = true := by decide +kernel

/-- mask of the indices with a given property -/
theorem mask (P : Nat → Prop) (n : Nat) : ∃ m, m < 2^n ∧ ∀ k, k < n → (m.testBit k = true ↔ P k) := by
  induction n with
  | zero => exact ⟨0, by omega, by intro k hk; omega⟩
  | succ n ih =>
    obtain ⟨m,hm,h⟩ := ih
    by_cases c : P n
    · refine ⟨m ||| 2^n, Nat.or_lt_two_pow (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega))) (Nat.pow_lt_pow_right (by omega) (by omega)), ?_⟩
      intro k hk
      by_cases e : k = n
      · subst k; simp [Nat.testBit_or, c]
      · rw [Nat.testBit_or, Nat.testBit_two_pow]
        have : ¬ n = k := fun q => e q.symm
        simpa [this] using h k (by omega)
    · refine ⟨m, Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)), ?_⟩
      intro k hk
      by_cases e : k = n
      · subst k; simp [Nat.testBit_lt_two_pow hm, c]
      · exact h k (by omega)
theorem image_mem (l : List Nat) (p v s : Nat)
    (h : (l.foldl (fun v s => v ||| (2 ^ (Supports.perm p s))) v).testBit s = true) :
    v.testBit s = true ∨ ∃ b, b ∈ l ∧ s = Supports.perm p b := by
  induction l generalizing v with
  | nil => exact Or.inl h
  | cons a l ih =>
    rcases ih _ h with q|⟨b,hb,e⟩
    · rw [Nat.testBit_or, Nat.testBit_two_pow] at q
      by_cases c : Supports.perm p a = s
      · exact Or.inr ⟨a,List.mem_cons_self,c.symm⟩
      · simp [c] at q; exact Or.inl q
    · exact Or.inr ⟨b,List.mem_cons_of_mem _ hb,e⟩

theorem E_sub (l m : M) (hl : small l = true) (hm : small m = true) (f : Nat → R) :
    E (fun s => vw l s - vw m s) f = lin l f - lin m f := by
  rw [← E_vw l hl, ← E_vw m hm]
  unfold E
  have a := sum_add 32 (fun s => (vw l s - vw m s) * f s) (fun s => vw m s * f s)
  have b : sum 32 (fun s => (vw l s - vw m s) * f s + vw m s * f s) = sum 32 (fun s => (vw l s : R) * f s) :=
    sum_congr _ _ _ (fun s _ => by grind)
  rw [b] at a; grind
theorem Ex_restrict (d : Nat → R) (f : Fin 32 → R) : Ex (fun s => d s.val) f = E d (ext f) := by
  rw [Ex_eq]; unfold E
  exact sum_congr _ _ _ (fun s hs => by simp [ext, hs])
theorem E_ext (d : Nat → R) (f g : Nat → R) (h : ∀ s, s < 32 → f s = g s) : E d f = E d g := E_congr d f g h
theorem natcast_lt {a b : Nat} (h : a < b) : (a : R) < (b : R) := by
  obtain ⟨c,rfl⟩ : ∃ c, b = a + (c + 1) := ⟨b - a - 1, by omega⟩
  rw [Semiring.natCast_add, Semiring.natCast_add]
  have := OrderedRing.natCast_nonneg (R := R) (a := c)
  have := OrderedRing.zero_lt_one (R := R)
  grind

theorem nodupFin (n : Nat) : (List.finRange n).Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj ij e
  simp only [List.getElem_finRange] at e
  have := congrArg Fin.val e
  simp at this; omega
theorem Ex_diff (l m : M) (hl : small l = true) (hm : small m = true) (f : Fin 32 → R) :
    Ex (fun s => vw l s.val - vw m s.val) f = E (vw l) (ext f) - E (vw m) (ext f) := by
  have := Ex_restrict (R := R) (fun s => vw l s - vw m s) f
  rw [E_sub _ _ hl hm, ← E_vw _ hl, ← E_vw _ hm] at this; exact this

/-- without exchanges and directions, the support is one of the 31 up to a permutation -/
theorem classify (p : Fin 32 → R) (sp : Minimum.safe edge p)
    (stop : ∀ d, ¬ Minimum.direction (List.finRange 32) (Y (R := R)) p d) :
    ∃ a n, a < 31 ∧ n < 120 ∧ ∀ s, s < 32 → ext p s ≠ 0 → ∃ b, b ∈ Supports.basis a ∧ b < 32 ∧ s = pm n b := by
  obtain ⟨m,hm,sup⟩ := mask (fun k => ext p k ≠ 0) 32
  have full : ∀ s : Fin 32, s ∈ List.finRange 32 := List.mem_finRange
  have nz (s : Fin 32) : m.testBit s.val = true ↔ p s ≠ 0 := by rw [sup _ s.isLt, ext_val]
  -- two atoms of the support are not nested
  have anti (s t : Fin 32) (hs : p s ≠ 0) (ht : p t ≠ 0) (ne : s ≠ t) : (s &&& t) ≠ s := by
    intro e
    have k := List.all_eq_true.mp (List.all_eq_true.mp pairs s (full s)) t (full t)
    simp only [pairOk, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, bne_eq_false_iff_eq, beq_eq_false_iff_ne,
      List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at k
    rcases k with (k|⟨j,_,h1,h2⟩)|k
    · rcases k with k|k
      · exact ne k
      · exact k e
    · rcases sp j with z|z
      · rw [h2] at z; exact ht z
      · rw [h1] at z; exact hs z
    · refine Minimum.separated (List.finRange 32) full (nodupFin 32) Y p stop s t ne hs ht ?_
      intro i j ij
      rcases k i (List.mem_finRange i) j (List.mem_finRange j) with (k|k)|k
      · exact absurd k ij
      · exact Or.inl (by simp only [Y, k])
      · exact Or.inr (by simp only [Y, k])
  have cut : m &&& 4294967295 = m := by
    have : m &&& (2^32-1) = m := by rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_eq_of_lt hm
    exact this
  have A : Supports.antiTest m := by
    intro i hi bi
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and]
    cases bk : m.testBit k with
    | false => rfl
    | true =>
      have hk : k < 32 := by
        apply Classical.byContradiction; intro h
        have : m.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (n := 2) (by omega) (by omega)))
        rw [this] at bk; cases bk
      have co := List.all_eq_true.mp (List.all_eq_true.mp Supports.comparable i (List.mem_range.mpr hi)) k (List.mem_range.mpr hk)
      rw [beq_iff_eq] at co
      rw [co]
      simp only [Supports.allowed, Bool.true_and, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne]
      by_cases e : i = k
      · exact Or.inl e
      · right
        have a := anti ⟨i,hi⟩ ⟨k,hk⟩ ((nz ⟨i,hi⟩).mp bi) ((nz ⟨k,hk⟩).mp bk) (by intro q; exact e (Fin.mk.inj q))
        have b := anti ⟨k,hk⟩ ⟨i,hi⟩ ((nz ⟨k,hk⟩).mp bk) ((nz ⟨i,hi⟩).mp bi) (by intro q; exact e (Fin.mk.inj q).symm)
        constructor
        · intro q; apply a; apply Fin.ext; show (i &&& k) % 32 = i; rw [q]; exact Nat.mod_eq_of_lt hi
        · intro q; apply b; apply Fin.ext; show (k &&& i) % 32 = k; rw [Nat.and_comm, q]; exact Nat.mod_eq_of_lt hk
  have C : Supports.independentTest m := by
    intro c hc eq
    have k := List.all_eq_true.mp circs c (List.mem_range.mpr hc)
    simp only [circOk] at k
    generalize rel.getD c ([],[]) = q at k
    simp only [Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, List.mem_range, List.any_eq_true, Bool.or_eq_true, Nat.blt_eq] at k
    obtain ⟨⟨⟨⟨⟨⟨s1,s2⟩,tt⟩,mm⟩,inc⟩,⟨x,hx,lx⟩⟩,⟨y,hy,ly⟩⟩ := k
    refine stop (fun s => vw q.1 s.val - vw q.2 s.val) ⟨?_,⟨⟨x,hx⟩,?_⟩,⟨⟨y,hy⟩,?_⟩,?_,?_⟩
    · intro s hs
      rcases inc s.val s.isLt with ⟨a,b⟩|h
      · simp only [vw, a, b]; grind
      · have : m.testBit s.val = true := by
          have e := congrArg (fun n : Nat => n.testBit s.val) eq
          simp only [Nat.testBit_and, h, Bool.and_true] at e
          exact e
        exact absurd hs ((nz s).mp this)
    · have := natcast_lt (R := R) lx; simp only [vw]; grind
    · have := natcast_lt (R := R) ly; simp only [vw]; grind
    · show Ex (fun s : Fin 32 => vw q.1 s.val - vw q.2 s.val) (fun _ => 1) = 0
      rw [Ex_diff _ _ s1 s2, E_ext _ _ _ ext_one, E_ext (vw q.2) _ _ ext_one, E_vw _ s1, E_vw _ s2]
      have a := lin_cast (R := R) q.1 (fun _ => 1)
      have b := lin_cast (R := R) q.2 (fun _ => 1)
      have o : (fun s : Nat => (((fun _ : Nat => 1) s : Nat) : R)) = one := by funext s; simp only [one]; grind
      rw [o] at a b
      have t1 (l : M) : linN l (fun _ => 1) = tot l := by
        induction l with
        | nil => rfl
        | cons a l ih => obtain ⟨t,x⟩ := a; simp only [linN, tot, ih]; omega
      rw [a, b, t1, t1, tt]; grind
    · intro i j _
      left
      show Ex (fun s : Fin 32 => vw q.1 s.val - vw q.2 s.val) (Y i) = 0
      rw [Ex_diff _ _ s1 s2, E_ext _ _ _ (ext_Y i), E_ext (vw q.2) _ _ (ext_Y i), E_vw _ s1, E_vw _ s2]
      have o : (X i.val : Nat → R) = fun s => ((bit i.val s : Nat) : R) := by funext s; exact X_bit _ _
      rw [o, lin_cast, lin_cast, mm i.val i.isLt]; grind
  obtain ⟨a,n,ha,hn,im⟩ := Supports.complete m cut A C
  refine ⟨a,n,ha,hn,?_⟩
  intro s hs ne
  have b : m.testBit s = true := (sup s hs).mpr ne
  rw [← im, Nat.testBit_and, Bool.and_eq_true] at b
  rcases image_mem _ _ _ _ b.2 with q|⟨x,hx,e⟩
  · simp at q
  · have := List.all_eq_true.mp (List.all_eq_true.mp basis32 a (List.mem_range.mpr ha)) x hx
    exact ⟨x,hx,by simpa [Nat.blt_eq] using this,e⟩

/-- base case: without exchanges and directions, the support is one of the 31 -/
theorem base (F : (Fin 32 → R) → Prop) (hF : ∀ f, F f → MS f) (p : Fin 32 → R)
    (hp : Minimum.mass (List.finRange 32) p) (sp : Minimum.safe edge p)
    (stop : ∀ d, ¬ Minimum.direction (List.finRange 32) (Y (R := R)) p d) :
    Minimum.success (List.finRange 32) (Y (R := R)) F p := by
  obtain ⟨a,n,ha,hn,supp⟩ := classify p sp stop
  have out : Out (ext p) := by
    refine out_of_solved (Supports.basis a) (basis_solved a ha) n hn (ext p) ?_ ?_ ?_
    · intro s; unfold ext; split
      · exact hp.1 _
      · grind
    · have := hp.2
      have e : Ex p (fun _ => 1) = 1 := this
      rw [Ex_eq, E_ext _ _ _ ext_one] at e; exact e
    · exact supp
  obtain ⟨q,q0,q1,q2,q3,q4⟩ := out
  have r (f : Fin 32 → R) : Minimum.dot (List.finRange 32) (fun s => q s.val) f = E q (ext f) := Ex_restrict q f
  have r' (f : Fin 32 → R) : Minimum.dot (List.finRange 32) p f = E (ext p) (ext f) := Ex_eq p f
  refine ⟨fun s => q s.val,⟨fun s => q0 _,?_⟩,?_,?_,?_⟩
  · rw [r, E_ext _ _ _ ext_one]; exact q1
  · intro i; rw [r, r', E_ext _ _ _ (ext_Y i), E_ext (ext p) _ _ (ext_Y i)]; exact q2 _ i.isLt
  · intro i j ij
    rw [r, r', r', E_ext (ext p) _ _ (ext_Y i), E_ext (ext p) _ _ (ext_Y j), ← q3 i.val j.val i.isLt j.isLt (fun e => ij (Fin.ext e))]
    exact E_ext _ _ _ (fun s hs => by simp [ext, hs, Y, X])
  · intro f hf; rw [r, r']; exact q4 _ (hF f hf).admN

theorem edgeS (j : Fin 131) : ((edge j).u ||| (edge j).v) = (edge j).a ∧ ((edge j).u &&& (edge j).v) = (edge j).b ∧ (edge j).a ≠ (edge j).b ∧
    cnt (edge j).u ^ 2 + cnt (edge j).v ^ 2 < cnt (edge j).a ^ 2 + cnt (edge j).b ^ 2 ∧
    ∀ i : Fin 5, ((if (edge j).u.val.testBit i.val then 1 else 0) + (if (edge j).v.val.testBit i.val then 1 else 0) : Nat) =
      (if (edge j).a.val.testBit i.val then 1 else 0) + (if (edge j).b.val.testBit i.val then 1 else 0) := by
  have h := List.all_eq_true.mp edges j (List.mem_finRange j)
  simp only [edgeOk, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Nat.blt_eq, List.all_eq_true] at h
  exact ⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,fun i => h.2 i (List.mem_finRange i)⟩

/-- **Pairwise independent correlation gap for five elements, upper bound.** For every law p on the subsets of five elements there is a pairwise independent law q with the same five marginals such that 311 E_p f ≤ 416 E_q f for all nonnegative monotone submodular f at once. -/
theorem gap5 (p : Fin 32 → R) (hp : Law p) : ∃ q : Fin 32 → R, Law q ∧
    (∀ i, Ex q (Y i) = Ex p (Y i)) ∧
    (∀ i j, i ≠ j → Ex q (fun s => Y i s * Y j s) = Ex q (Y i) * Ex q (Y j)) ∧
    ∀ f, MS f → 311 * Ex p f ≤ 416 * Ex q f := by
  have h := Minimum.reduction (List.finRange 32) (List.finRange 131) edge (fun s => ((cnt s ^ 2 : Nat) : R))
    (nodupFin 32) List.mem_finRange (nodupFin 131) List.mem_finRange
    (fun s => OrderedRing.natCast_nonneg) (fun j => (edgeS j).2.2.1) (by
      intro j
      have := natcast_lt (R := R) (edgeS j).2.2.2.1
      unfold Minimum.change
      rw [Semiring.natCast_add, Semiring.natCast_add] at this
      grind)
    Y MS (by
      intro i j
      have := congrArg (fun n : Nat => (n : R)) ((edgeS j).2.2.2.2 i)
      have c (s : Fin 32) : (((if s.val.testBit i.val then 1 else 0 : Nat)) : R) = Y i s := by
        unfold Y; split <;> grind
      simp only [Semiring.natCast_add, c] at this
      unfold Minimum.change; grind) (by
      intro f hf j
      have := hf.sub (edge j).u (edge j).v
      rw [(edgeS j).1, (edgeS j).2.1] at this
      unfold Minimum.change; grind)
    (base MS (fun _ h => h)) p ⟨hp.pos,hp.tot⟩
  obtain ⟨q,⟨a,b⟩,c,d,e⟩ := h
  refine ⟨q,⟨a,b⟩,c,?_,e⟩
  intro i j ij
  have := d i j ij
  have ci : Ex q (Y i) = _ := c i
  have cj : Ex q (Y j) = _ := c j
  rw [ci, cj]; exact this
#print axioms gap5
end Final
