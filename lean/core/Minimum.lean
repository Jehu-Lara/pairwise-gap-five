import Init
open Lean Grind
namespace Minimum
set_option maxHeartbeats 1800000
variable {I V R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

-- Empty sets are admitted. This makes the finite union statement uniform.
def HasLeast (c : V → R) (p : V → Prop) :=
  (∃ v, p v) → ∃ v, p v ∧ ∀ w, p w → c v ≤ c w

theorem unionMin (U : List I) (c : V → R) (p : I → V → Prop)
    (h : ∀ i, i ∈ U → HasLeast c (p i)) :
    HasLeast c (fun v => ∃ i, i ∈ U ∧ p i v) := by
  induction U with
  | nil =>
    rintro ⟨v,i,e,_⟩
    simp at e
  | cons i t ih =>
    have left := h i (by simp)
    have right := ih (fun j hj => h j (by simp [hj]))
    intro nonempty
    by_cases h₁ : ∃ v, p i v
    · obtain ⟨x,hx,mx⟩ := left h₁
      by_cases h₂ : ∃ v j, j ∈ t ∧ p j v
      · obtain ⟨y,⟨j,hj,hy⟩,my⟩ := right h₂
        by_cases better : c x ≤ c y
        · refine ⟨x,⟨i,by simp,hx⟩,?_⟩
          rintro w ⟨k,hk,hw⟩
          rcases List.mem_cons.mp hk with e|e
          · subst k; exact mx w hw
          · exact Std.le_trans better (my w ⟨k,e,hw⟩)
        · refine ⟨y,⟨j,by simp [hj],hy⟩,?_⟩
          rintro w ⟨k,hk,hw⟩
          rcases List.mem_cons.mp hk with e|e
          · subst k; exact Std.le_trans (show c y ≤ c x by grind) (mx w hw)
          · exact my w ⟨k,e,hw⟩
      · refine ⟨x,⟨i,by simp,hx⟩,?_⟩
        rintro w ⟨k,hk,hw⟩
        rcases List.mem_cons.mp hk with e|e
        · subst k; exact mx w hw
        · exact False.elim (h₂ ⟨w,k,e,hw⟩)
    · have tail (w : V) (hw : ∃ j, j ∈ i::t ∧ p j w) : ∃ j, j ∈ t ∧ p j w := by
        obtain ⟨j,hj,hp⟩ := hw
        rcases List.mem_cons.mp hj with e|e
        · subst j; exact False.elim (h₁ ⟨w,hp⟩)
        · exact ⟨j,e,hp⟩
      obtain ⟨z,hz⟩ := nonempty
      obtain ⟨y,⟨j,hj,hy⟩,my⟩ := right ⟨z,tail z hz⟩
      exact ⟨y,⟨j,by simp [hj],hy⟩,fun w hw => my w (tail w hw)⟩

theorem ratio (x d : R) (hx : 0 ≤ x) (hd : 0 < d) :
    ∃ r, 0 ≤ r ∧ d*r=x := by
  have e := Field.mul_inv_cancel (show d ≠ 0 by grind)
  have hi : 0 ≤ d⁻¹ := by
    apply Classical.byContradiction
    intro hn
    have hp := OrderedRing.mul_pos hd (show 0 < -d⁻¹ by grind)
    grind
  exact ⟨x*d⁻¹,OrderedRing.mul_nonneg hx hi,by grind⟩

-- First zero on the ray y + t (y-x). The origin may lie on a face.
theorem contact (U : List I) (x y : I → R) (hy : ∀ i, 0 ≤ y i)
    (down : ∃ i, i ∈ U ∧ y i < x i) :
    ∃ t, 0 ≤ t ∧ (∀ i, i ∈ U → 0 ≤ y i + t*(y i-x i)) ∧
      ∃ i, i ∈ U ∧ y i+t*(y i-x i)=0 := by
  let event (i : I) (t : R) := y i < x i ∧ 0 ≤ t ∧ (x i-y i)*t=y i
  have least (i : I) (_ : i ∈ U) : HasLeast (fun r : R => r) (event i) := by
    rintro ⟨t,ht⟩
    refine ⟨t,ht,?_⟩
    intro w hw
    obtain ⟨h1,_,h2⟩ := ht
    obtain ⟨_,_,h3⟩ := hw
    by_cases e : w < t
    · have he := OrderedRing.mul_lt_mul_of_pos_left e (show 0 < x i-y i by grind)
      grind
    · grind
  obtain ⟨i,hi,di⟩ := down
  obtain ⟨r,hr,er⟩ := ratio (y i) (x i-y i) (hy i) (by grind)
  obtain ⟨t,⟨j,hj,_,ht,et⟩,mini⟩ :=
    unionMin U (fun a : R => a) event least ⟨r,i,hi,di,hr,er⟩
  refine ⟨t,ht,?_,j,hj,by grind⟩
  intro k hk
  by_cases e : y k < x k
  · have d : 0 < x k-y k := by grind
    obtain ⟨b,hb,eb⟩ := ratio (y k) (x k-y k) (hy k) d
    have htb : t ≤ b := mini b ⟨k,hk,e,hb,eb⟩
    have hm := OrderedRing.mul_le_mul_of_nonneg_left htb (show 0 ≤ x k-y k by grind)
    grind
  · have hm := OrderedRing.mul_nonneg ht (show 0 ≤ y k-x k by grind)
    have h := hy k
    grind

structure Program (V I R : Type) [Field R] [LE R] [LT R] where
  good : V → Prop
  a : V → I → R
  c : V → R
  pos (x : V) : good x → ∀ i, 0 ≤ a x i
  decreases (x y : V) : good x → good y → c y < c x → ∃ i, a y i < a x i
  affine (x y : V) : good x → good y → ∀ t : R, 0 ≤ t →
    (∀ i, 0 ≤ a y i+t*(a y i-a x i)) →
    ∃ z, good z ∧ (∀ i, a z i=a y i+t*(a y i-a x i)) ∧ c z=c y+t*(c y-c x)

def face (P : Program V I R) (U : List I) (x : V) :=
  P.good x ∧ ∀ i, i ∉ U → P.a x i=0

theorem faceMin [DecidableEq I] (P : Program V I R) (U : List I) :
    HasLeast P.c (face P U) := by
  have H (n : Nat) (L : List I) (hl : L.length ≤ n) : HasLeast P.c (face P L) := by
    induction n using Nat.strongRecOn generalizing L with
    | ind n ih =>
      intro nonempty
      apply Classical.byContradiction
      intro noMin
      let boundary (x : V) := ∃ i, i ∈ L ∧ face P (L.erase i) x
      have smaller (x : V) (hx : face P L x) : ∃ z, boundary z ∧ P.c z < P.c x := by
        have cheaper : ∃ y, face P L y ∧ P.c y < P.c x := by
          apply Classical.byContradiction
          intro hn
          apply noMin
          refine ⟨x,hx,?_⟩
          intro y hy
          have h : ¬ P.c y < P.c x := fun e => hn ⟨y,hy,e⟩
          grind
        obtain ⟨y,hy,cheap⟩ := cheaper
        obtain ⟨i,hi⟩ := P.decreases x y hx.1 hy.1 cheap
        have mem : i ∈ L := by
          apply Classical.byContradiction
          intro hn
          have ex := hx.2 i hn
          have ey := hy.2 i hn
          grind
        obtain ⟨t,ht,ok,j,hj,zero⟩ :=
          contact L (P.a x) (P.a y) (P.pos y hy.1) ⟨i,mem,hi⟩
        have outside (k : I) (hk : k ∉ L) : P.a y k+t*(P.a y k-P.a x k)=0 := by
          rw [hx.2 k hk,hy.2 k hk]
          grind
        have all (k : I) : 0 ≤ P.a y k+t*(P.a y k-P.a x k) := by
          by_cases h : k ∈ L
          · exact ok k h
          · rw [outside k h]; grind
        obtain ⟨z,hz,eq,cost⟩ := P.affine x y hx.1 hy.1 t ht all
        refine ⟨z,⟨j,hj,hz,?_⟩,?_⟩
        · intro k hk
          rw [eq]
          by_cases h : k=j
          · subst k; exact zero
          · exact outside k (fun e => hk ((List.mem_erase_of_ne h).mpr e))
        · have ht' := OrderedRing.mul_nonneg ht (show 0 ≤ P.c x-P.c y by grind)
          grind
      have each (i : I) (hi : i ∈ L) : HasLeast P.c (face P (L.erase i)) := by
        have h : L.length > 0 := by
          cases L with
          | nil => simp at hi
          | cons => simp
        exact ih (L.erase i).length (by rw [List.length_erase_of_mem hi]; omega) _ (by omega)
      obtain ⟨x,hx⟩ := nonempty
      obtain ⟨y,hy,_⟩ := smaller x hx
      obtain ⟨z,⟨j,hj,hz⟩,low⟩ :=
        unionMin L P.c (fun i => face P (L.erase i)) each ⟨y,hy⟩
      have zgood : face P L z :=
        ⟨hz.1,fun k hk => hz.2 k (fun h => hk (List.mem_of_mem_erase h))⟩
      obtain ⟨u,hu,lt⟩ := smaller z zgood
      have le := low u hu
      grind
  exact H U.length U (by omega)

theorem attained [DecidableEq I] (P : Program V I R) (U : List I)
    (full : ∀ i, i ∈ U) : HasLeast P.c P.good := by
  rintro ⟨x,hx⟩
  have all (y : V) (hy : P.good y) : face P U y :=
    ⟨hy,fun i hi => False.elim (hi (full i))⟩
  obtain ⟨z,hz,minimal⟩ := faceMin P U ⟨x,all x hx⟩
  exact ⟨z,hz.1,fun y hy => minimal y (all y hy)⟩

#print axioms unionMin
#print axioms ratio
#print axioms contact
#print axioms faceMin
#print axioms attained

-- Finite dot products with explicitly enumerated indices.
def dot (U : List I) (x f : I → R) : R :=
  (U.map (fun i => x i * f i)).sum

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem ray (U : List I) (x y f : I → R) (t : R) :
    dot U (fun i => y i+t*(y i-x i)) f = dot U y f+t*(dot U y f-dot U x f) := by
  unfold dot
  induction U with
  | nil => simp only [List.map_nil,List.sum_nil]; grind
  | cons i l ih => simp only [List.map_cons,List.sum_cons]; grind

theorem monoDot (U : List I) (x y f : I → R) (hf : ∀ i, 0 ≤ f i)
    (h : ∀ i, x i ≤ y i) : dot U x f ≤ dot U y f := by
  unfold dot
  induction U with
  | nil => simp; grind
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons]
    have hm := OrderedRing.mul_le_mul_of_nonneg_right (h i) (hf i)
    grind

variable {S J : Type} [DecidableEq S] [DecidableEq J]

-- Each exchange removes mass at endpoints a,b and adds it at u,v.
structure Edge (S : Type) where
  a : S
  b : S
  u : S
  v : S

def change (e : Edge S) (f : S → R) := f e.u + f e.v - f e.a - f e.b

-- Variables are masses and accumulated exchange coefficients. Requiring
-- the identity for every test function avoids a coordinate-duality step.
def feasible (U : List S) (L : List J) (E : J → Edge S) (p : S → R) (x : S ⊕ J → R) :=
  (∀ i, 0 ≤ x i) ∧ ∀ f : S → R,
    dot U (fun s => x (.inl s)) f =
    dot U p f + dot L (fun j => x (.inr j)) (fun j => change (E j) f)

def program (U : List S) (L : List J) (E : J → Edge S) (p g : S → R)
    (hg : ∀ i, 0 ≤ g i) : Program (S ⊕ J → R) (S ⊕ J) R where
  good := feasible U L E p
  a x := x
  c x := dot U (fun s => x (.inl s)) g
  pos _ hx := hx.1
  decreases x y _ _ h := by
    apply Classical.byContradiction
    intro hn
    have cmp (s : S) : x (.inl s) ≤ y (.inl s) := by
      have e : ¬ y (.inl s) < x (.inl s) := fun lt => hn ⟨.inl s,lt⟩
      grind
    have he := monoDot U (fun s => x (.inl s)) (fun s => y (.inl s)) g hg cmp
    grind
  affine x y hx hy t _ h := by
    refine ⟨fun i => y i + t*(y i-x i),⟨h,?_⟩,fun i => rfl,?_⟩
    · intro f
      rw [ray U (fun s => x (.inl s)) (fun s => y (.inl s)) f t,
          ray L (fun j => x (.inr j)) (fun j => y (.inr j)) (fun j => change (E j) f) t,
          hx.2 f, hy.2 f]
      grind
    · exact ray U (fun s => x (.inl s)) (fun s => y (.inl s)) g t

def bump [DecidableEq I] (x : I → R) (i : I) (m : R) :=
  fun j => x j + if j=i then m else 0

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem dotBump [DecidableEq I] (U : List I) (x f : I → R) (i : I) (m : R)
    (nd : U.Nodup) :
    dot U (bump x i m) f = dot U x f + if i ∈ U then m*f i else 0 := by
  induction U with
  | nil => simp [dot]; grind
  | cons a l ih =>
    obtain ⟨na,nl⟩ := List.nodup_cons.mp nd
    have e := ih nl
    unfold dot at e ⊢
    simp only [List.map_cons,List.sum_cons,e]
    by_cases ai : a = i
    · subst a
      simp [bump,na]
      grind
    · by_cases mem : i ∈ l
      · simp [bump,ai,mem]; grind
      · simp [bump,ai,Ne.symm ai,mem]; grind

def move (x : S → R) (e : Edge S) (m : R) :=
  bump (bump (bump (bump x e.a (-m)) e.b (-m)) e.u m) e.v m

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem dotMove (U : List S) (x f : S → R) (e : Edge S) (m : R)
    (nd : U.Nodup) (full : ∀ s, s ∈ U) :
    dot U (move x e m) f = dot U x f + m*change e f := by
  simp only [move,dotBump U _ f _ _ nd,full,if_true,change]
  grind

theorem movePos (x : S → R) (hx : ∀ s, 0 ≤ x s) (e : Edge S) (ab : e.a ≠ e.b)
    (m : R) (hm : 0 < m) (a : m ≤ x e.a) (b : m ≤ x e.b) :
    ∀ s, 0 ≤ move x e m s := by
  intro s
  have h := hx s
  unfold move bump
  split <;> split <;> split <;> split <;> grind

-- Every input has an output dominating it on all test functions with
-- nonnegative exchange increments. No decreasing edge has both endpoints
-- in its support. No compactness or limiting argument is used.
theorem uncross (U : List S) (L : List J) (E : J → Edge S) (p g : S → R)
    (un : U.Nodup) (uf : ∀ s, s ∈ U) (ln : L.Nodup) (lf : ∀ j, j ∈ L)
    (hp : ∀ s, 0 ≤ p s) (hg : ∀ s, 0 ≤ g s)
    (ab : ∀ j, (E j).a ≠ (E j).b) (drops : ∀ j, change (E j) g < 0) :
    ∃ w : S → R, (∀ s, 0 ≤ w s) ∧
      (∀ f : S → R, (∀ j, change (E j) f = 0) → dot U w f = dot U p f) ∧
      (∀ f : S → R, (∀ j, 0 ≤ change (E j) f) → dot U p f ≤ dot U w f) ∧
      ∀ j, w (E j).a = 0 ∨ w (E j).b = 0 := by
  let P := program U L E p g hg
  let ids : List (S ⊕ J) := U.map Sum.inl ++ L.map Sum.inr
  have full : ∀ i, i ∈ ids := by
    intro i
    cases i with
    | inl s => exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨s,uf s,rfl⟩))
    | inr j => exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨j,lf j,rfl⟩))
  have dz (x f : J → R) (h : ∀ j, x j*f j=0) : dot L x f=0 := by
    unfold dot
    suffices ∀ l : List J, (l.map (fun i => x i * f i)).sum=0 from this L
    intro l
    induction l with
    | nil => rfl
    | cons i l ih => simp only [List.map_cons,List.sum_cons,h]; grind
  have initial : P.good (Sum.elim p (fun _ => 0)) := by
    change feasible U L E p _
    constructor
    · intro i
      cases i with
      | inl s => exact hp s
      | inr j => exact (show (0:R) ≤ 0 by grind)
    · intro f
      have h := dz (fun _ => 0) (fun j => change (E j) f) (by intro j; grind)
      simp only [Sum.elim_inl,Sum.elim_inr,h]
      grind
  obtain ⟨x,hx,minimum⟩ := attained P ids full ⟨_,initial⟩
  change feasible U L E p x at hx
  let w := fun s => x (.inl s)
  let b := fun j => x (.inr j)
  have hw (s : S) : 0 ≤ w s := hx.1 (.inl s)
  have hb (j : J) : 0 ≤ b j := hx.1 (.inr j)
  refine ⟨w,hw,?_,?_,?_⟩
  · intro f hf
    have h := dz b (fun j => change (E j) f) (by intro j; simp only [hf]; grind)
    have H : dot U w f = dot U p f + dot L b (fun j => change (E j) f) := hx.2 f
    grind
  · intro f hf
    have z := dz (fun _ => 0) (fun j => change (E j) f) (by intro j; grind)
    have h := monoDot L (fun _ => 0) b (fun j => change (E j) f) hf hb
    have H : dot U w f = dot U p f + dot L b (fun j => change (E j) f) := hx.2 f
    grind
  · intro j
    let e := E j
    by_cases ha : w e.a = 0
    · exact Or.inl ha
    by_cases hc : w e.b = 0
    · exact Or.inr hc
    have posA := hw e.a
    have posB := hw e.b
    have some : ∃ m : R, 0 < m ∧ m ≤ w e.a ∧ m ≤ w e.b := by
      by_cases h : w e.a ≤ w e.b
      · exact ⟨w e.a,by grind⟩
      · exact ⟨w e.b,by grind⟩
    obtain ⟨m,hm,ma,mb⟩ := some
    let z := Sum.elim (move w e m) (bump b j m)
    have ok : P.good z := by
      change feasible U L E p z
      constructor
      · intro i
        cases i with
        | inl s => exact movePos w hw e (ab j) m hm ma mb s
        | inr k =>
          change 0 ≤ bump b j m k
          have h := hb k
          unfold bump
          split <;> grind
      · intro f
        change dot U (move w e m) f = dot U p f + dot L (bump b j m) (fun k => change (E k) f)
        rw [dotMove _ _ _ _ _ un uf,dotBump _ _ _ _ _ ln,if_pos (lf j)]
        have H : dot U w f = dot U p f + dot L b (fun k => change (E k) f) := hx.2 f
        dsimp [e]
        grind
    have h : dot U w g ≤ dot U (move w e m) g := minimum z ok
    rw [dotMove _ _ _ _ _ un uf] at h
    have hh := OrderedRing.mul_pos hm (show 0 < -change e g from by have h0 : change e g < 0 := drops j; grind)
    grind
#print axioms uncross

-- Support reduction for general real weights. A permitted direction changes
-- at most one first moment. This includes both ordinary affine relations
-- and the difference of two incident cube vertices.
variable {K : Type}
def mass (U : List S) (p : S → R) :=
  (∀ i, 0 ≤ p i) ∧ dot U p (fun _ => 1)=1

def direction (U : List S) (X : K → S → R) (p d : S → R) :=
  (∀ s, p s = 0 → d s=0) ∧ (∃ s, 0 < d s) ∧ (∃ s, d s < 0) ∧
  dot U d (fun _ => 1)=0 ∧
  ∀ i j, i ≠ j → dot U d (X i)=0 ∨ dot U d (X j)=0

def safe (E : J → Edge S) (p : S → R) :=
  ∀ j, p (E j).a=0 ∨ p (E j).b=0

def affineMix (a b : R) (x y : S → R) (s : S) := a*x s + b*y s

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] [DecidableEq S] in
theorem dotMix (U : List S) (a b : R) (x y f : S → R) :
    dot U (affineMix a b x y) f = a*dot U x f+b*dot U y f := by
  unfold dot affineMix
  induction U with
  | nil => simp only [List.map_nil,List.sum_nil]; grind
  | cons s l ih => simp only [List.map_cons,List.sum_cons]; grind

-- Follow one ray until an atom vanishes.
omit [DecidableEq S] in
theorem endpoint (U : List S) (full : ∀ s, s ∈ U) (p d : S → R)
    (hp : mass U p) (sub : ∀ i, p i=0 → d i=0)
    (neg : ∃ i, d i < 0) :
    ∃ t, 0 < t ∧ (∀ i, 0 ≤ p i+t*d i) ∧
      ∃ i, p i ≠ 0 ∧ p i+t*d i = 0 := by
  obtain ⟨i,hi⟩ := neg
  -- Ignore zero coordinates when finding the first contact.
  letI := Classical.typeDecidableEq R
  let nz := U.filter (fun s => decide (p s ≠ 0))
  have mem (s : S) : s ∈ nz ↔ p s ≠ 0 := by simp [nz,full]
  have pi : p i ≠ 0 := by intro h; have := sub i h; grind
  obtain ⟨r,hr,ok,k,hk,hz⟩ := contact nz (fun s => p s-d s) p hp.1
    ⟨i,(mem i).mpr pi,by grind⟩
  have pk := (mem k).mp hk
  have ek : p k+r*d k=0 := by grind
  refine ⟨r,?_,?_,k,pk,ek⟩
  · by_cases z : r=0
    · rw [z] at ek; grind
    · grind
  · intro s
    by_cases h : p s = 0
    · rw [h,sub s h]; grind
    · have := ok s ((mem s).mpr h); grind

def success (U : List S) (X : K → S → R) (F : (S → R) → Prop) (p : S → R) :=
  ∃ q, mass U q ∧ (∀ i, dot U q (X i) = dot U p (X i)) ∧
    (∀ i j, i ≠ j → dot U q (fun s => X i s * X j s) =
       dot U p (X i) * dot U p (X j)) ∧
    ∀ f, F f → 311*dot U p f ≤ 416*dot U q f

omit [DecidableEq S] in
theorem merge (U : List S) (X : K → S → R) (F : (S → R) → Prop)
    (p r : S → R) (a b : R) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1)
    (one : ∀ i j, i ≠ j → dot U p (X i)=dot U r (X i) ∨ dot U p (X j)=dot U r (X j))
    (h : success U X F p) (l : success U X F r) :
    success U X F (affineMix a b p r) := by
  obtain ⟨q,⟨hq,uq⟩,mq,pq,vq⟩ := h
  obtain ⟨w,⟨hw,uw⟩,mw,pw,vw⟩ := l
  refine ⟨affineMix a b q w,⟨?_,?_⟩,?_,?_,?_⟩
  · intro s
    have A := OrderedRing.mul_nonneg ha (hq s)
    have B := OrderedRing.mul_nonneg hb (hw s)
    unfold affineMix
    grind
  · rw [dotMix,uq,uw]; grind
  · intro i
    rw [dotMix,dotMix,mq,mw]
  · intro i j ij
    rw [dotMix,pq i j ij,pw i j ij,dotMix,dotMix]
    rw [show b=1-a by grind]
    rcases one i j ij with eq|eq <;> rw [eq] <;> grind
  · intro f hf
    rw [dotMix,dotMix]
    have A := OrderedRing.mul_le_mul_of_nonneg_left (vq f hf) ha
    have B := OrderedRing.mul_le_mul_of_nonneg_left (vw f hf) hb
    grind

omit [DecidableEq J] in
theorem eliminate (U : List S) (uf : ∀ i, i ∈ U) (E : J → Edge S)
    (X : K → S → R) (F : (S → R) → Prop)
    (base : ∀ p, mass U p → safe E p → (∀ d, ¬direction U X p d) → success U X F p)
    (p : S → R) (hp : mass U p) (sp : safe E p) : success U X F p := by
  have H (n : Nat) (L : List S) (hl : L.length ≤ n) (x : S → R)
      (m : mass U x) (ok : safe E x) (supp : ∀ s, x s ≠ 0 → s ∈ L) :
      success U X F x := by
    induction n using Nat.strongRecOn generalizing L x with
    | ind n ih =>
      by_cases some : ∃ d, direction U X x d
      · obtain ⟨d,sub,⟨k,dk⟩,neg,total,diff⟩ := some
        obtain ⟨t,ht,lt,⟨i,xi,zi⟩⟩ := endpoint U uf x d m sub neg
        obtain ⟨u,hu,lu,⟨j,xj,zj⟩⟩ := endpoint U uf x (fun s => -d s) m
          (by intro s h; change -d s = 0; rw [sub s h]; grind) ⟨k,by grind⟩
        have side (r : R) (idx : S) (hx : x idx ≠ 0)
            (pos : ∀ s, 0 ≤ x s + r*d s) (z : x idx + r*d idx=0) :
            success U X F (affineMix 1 r x d) := by
          have hb (s : S) (h : x s=0) : affineMix 1 r x d s=0 := by
            unfold affineMix
            rw [h,sub s h]; grind
          have len : (L.erase idx).length < n := by
            rw [List.length_erase_of_mem (supp idx hx)]
            have h : L.length ≠ 0 := by
              have a := supp idx hx
              cases L <;> simp_all
            omega
          apply ih _ len (L.erase idx) (by omega)
          · constructor
            · intro s; have := pos s; unfold affineMix; grind
            · rw [dotMix,total,m.2]; grind
          · intro c
            rcases ok c with h|h
            · exact Or.inl (hb _ h)
            · exact Or.inr (hb _ h)
          · intro s hs
            have ne : s ≠ idx := by
              intro eq
              subst s
              apply hs
              unfold affineMix; grind
            exact (List.mem_erase_of_ne ne).mpr (supp s (fun h => hs (hb s h)))
        have l := side t i xi lt zi
        have r := side (-u) j xj (by intro s; have h := lu s; grind) (by grind)
        have inv := Field.mul_inv_cancel (show t+u ≠ 0 by grind)
        obtain ⟨a,ha,ea⟩ := ratio u (t+u) (by grind) (by grind)
        obtain ⟨b,hb,eb⟩ := ratio t (t+u) (by grind) (by grind)
        have hs : a+b=1 := by
          have eq : (t+u)*(a+b)=t+u := by grind
          have mm := congrArg (fun z : R => z*(t+u)⁻¹) eq
          grind
        have mix : affineMix a b (affineMix 1 t x d) (affineMix 1 (-u) x d)=x := by
          funext s
          unfold affineMix
          grind
        have moments (i j : K) (ij : i ≠ j) :
            dot U (affineMix 1 t x d) (X i)=dot U (affineMix 1 (-u) x d) (X i) ∨
            dot U (affineMix 1 t x d) (X j)=dot U (affineMix 1 (-u) x d) (X j) := by
          simp only [dotMix]
          rcases diff i j ij with h|h <;> grind
        have sol := merge U X F _ _ a b ha hb hs moments l r
        rw [mix] at sol
        exact sol
      · exact base x m ok (fun d h => some ⟨d,h⟩)
  exact H U.length U (by omega) p hp sp (fun s _ => uf s)

theorem reduction (U : List S) (L : List J) (E : J → Edge S) (g : S → R)
    (un : U.Nodup) (uf : ∀ s, s ∈ U) (ln : L.Nodup) (lf : ∀ j, j ∈ L)
    (hg : ∀ s, 0 ≤ g s) (ab : ∀ j, (E j).a ≠ (E j).b)
    (drops : ∀ j, change (E j) g < 0)
    (X : K → S → R) (F : (S → R) → Prop)
    (means : ∀ i j, change (E j) (X i) = 0)
    (submod : ∀ f, F f → ∀ j, 0 ≤ change (E j) f)
    (base : ∀ p, mass U p → safe E p → (∀ d, ¬direction U X p d) → success U X F p)
    (p : S → R) (hp : mass U p) : success U X F p := by
  obtain ⟨w,pos,eq,gain,ok⟩ := uncross U L E p g un uf ln lf hp.1 hg ab drops
  have mw : mass U w := ⟨pos,(eq _ (by intro j; unfold change; grind)).trans hp.2⟩
  obtain ⟨q,mq,m,h,v⟩ := eliminate U uf E X F base w mw ok
  refine ⟨q,mq,fun i => (m i).trans (eq _ (means i)),?_,?_⟩
  · intro i j ij; rw [h i j ij,eq _ (means i),eq _ (means j)]
  · intro f hf
    have hl := gain f (submod f hf)
    have hv := v f hf
    grind
#print axioms endpoint
#print axioms merge
#print axioms eliminate
#print axioms reduction

-- All remaining distinct atoms must differ in at least two coordinates.
theorem separated (U : List S) (uf : ∀ s, s ∈ U) (un : U.Nodup)
    (X : K → S → R) (p : S → R) (stop : ∀ d, ¬direction U X p d)
    (x y : S) (xy : x ≠ y) (px : p x ≠ 0) (py : p y ≠ 0)
    (adj : ∀ i j, i ≠ j → X i x=X i y ∨ X j x=X j y) : False := by
  let z := fun _ : S => (0:R)
  let d := bump (bump z x 1) y (-1)
  have difference (f : S → R) : dot U d f = f x-f y := by
    have h (l : List S) : dot l z f = 0 := by
      unfold dot z
      induction l with
      | nil => rfl
      | cons i l ih => simp only [List.map_cons,List.sum_cons]; grind
    unfold d
    rw [dotBump _ _ _ _ _ un,dotBump _ _ _ _ _ un,if_pos (uf x),if_pos (uf y),h]
    grind
  apply stop d
  refine ⟨?_,⟨x,?_⟩,⟨y,?_⟩,?_,?_⟩
  · intro s hs
    have nx : s ≠ x := by intro e; subst s; contradiction
    have ny : s ≠ y := by intro e; subst s; contradiction
    simp only [d,bump,z,if_neg nx,if_neg ny]
    grind
  · simp only [d,bump,z,if_neg xy,if_true]; grind
  · simp only [d,bump,z,if_neg (Ne.symm xy),if_true]; grind
  · rw [difference]; grind
  · intro i j ij
    rw [difference,difference]
    rcases adj i j ij with h|h <;> grind

#print axioms separated
end Minimum


