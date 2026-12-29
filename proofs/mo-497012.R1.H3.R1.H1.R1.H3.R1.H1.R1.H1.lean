import OMAReductions.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_497012

namespace OMA.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1

private abbrev Node (d : AffineType) := Fin (d.rank + 1)
private abbrev Point (d : AffineType) := Node d → ℤ

private def isShort (d : AffineType) (i : ℕ) : Bool :=
  match d with
  | .B k => i == k + 3
  | .C k => decide (0 < i ∧ i < k + 2)
  | .F4 => decide (3 ≤ i)
  | .G2 => i == 1
  | _ => false

private def cartan (d : AffineType) (i j : Fin (d.rank + 1)) : ℤ :=
  match d.exponent i j with
  | 1 => 2
  | 3 => -1
  | 4 => if isShort d i then -2 else -1
  | 6 => if isShort d i then -3 else -1
  | _ => 0

/-- The positive null vector of the affine Cartan matrix, with affine entry one. -/
private def mark (d : AffineType) (i : ℕ) : ℤ :=
  match d with
  | .A _ => 1
  | .B _ => if i ≤ 1 then 1 else 2
  | .C k => if i = 0 ∨ i = k + 2 then 1 else 2
  | .D k => if i ≤ 1 ∨ k + 3 ≤ i then 1 else 2
  | .E6 => [1, 1, 2, 2, 3, 2, 1][i]?.getD 0
  | .E7 => [1, 2, 2, 3, 4, 3, 2, 1][i]?.getD 0
  | .E8 => [1, 2, 3, 4, 6, 5, 4, 3, 2][i]?.getD 0
  | .F4 => [1, 2, 3, 4, 2][i]?.getD 0
  | .G2 => [1, 3, 2][i]?.getD 0

private def level (d : AffineType) : ℤ :=
  ∑ j : Fin (d.rank + 1), mark d j.val

private noncomputable def coords (d : AffineType) (M : CoxeterMatrix (Fin (d.rank + 1)))
    (x : M.Group) : Fin (d.rank + 1) → ℤ :=
  let w := Classical.choose (M.toCoxeterSystem.exists_isReduced x)
  w.foldr (fun s (v : Fin (d.rank + 1) → ℤ) i => v i - cartan d s i * v s) (fun _ => 1)

/-- The finite diagram involution induced by the longest element. -/
private def opposite (d : AffineType) (i : Fin (d.rank + 1)) : Fin (d.rank + 1) :=
  Fin.ofNat (d.rank + 1) (match d with
    | .A k => k + 2 - i.val
    | .D k => if k % 2 = 1 ∧ i.val = k + 3 then k + 4
              else if k % 2 = 1 ∧ i.val = k + 4 then k + 3 else i.val
    | .E6 => if i.val = 1 then 6 else if i.val = 6 then 1
              else if i.val = 3 then 5 else if i.val = 5 then 3 else i.val
    | _ => i.val)

private def reflect (d : AffineType) (s : Node d) (v : Point d) : Point d :=
  fun i => v i - cartan d s i * v s

private def wordAction (d : AffineType) (w : List (Node d)) (v : Point d) : Point d :=
  w.foldr (reflect d) v

private theorem level_pos (d : AffineType) : 0 < level d := by
  have hmark (j : Fin (d.rank + 1)) : 0 ≤ mark d j.val := by
    cases d with
    | A k => simp [mark]
    | B k => simp only [mark]; split_ifs <;> norm_num
    | C k => simp only [mark]; split_ifs <;> norm_num
    | D k => simp only [mark]; split_ifs <;> norm_num
    | E6 => change Fin 7 at j; fin_cases j <;> decide +kernel
    | E7 => change Fin 8 at j; fin_cases j <;> decide +kernel
    | E8 => change Fin 9 at j; fin_cases j <;> decide +kernel
    | F4 => change Fin 5 at j; fin_cases j <;> decide +kernel
    | G2 => change Fin 3 at j; fin_cases j <;> decide +kernel
  have hone : mark d (0 : Fin (d.rank + 1)).val = 1 := by
    cases d <;> simp [mark]
  have hs : mark d (0 : Fin (d.rank + 1)).val ≤ level d :=
    Finset.single_le_sum (f := fun j : Fin (d.rank + 1) => mark d j.val)
      (fun j _ => hmark j) (Finset.mem_univ 0)
  omega

private theorem eval_word {d : AffineType} {M : CoxeterMatrix (Node d)}
    {act : M.Group →* Equiv.Perm (Point d)}
    (ha : ∀ s v, act (M.simple s) v = reflect d s v)
    (w : List (Node d)) (v : Point d) :
    act (M.toCoxeterSystem.wordProd w) v = wordAction d w v := by
  induction w with
  | nil => simp [wordAction]
  | cons s w ih =>
    rw [CoxeterSystem.wordProd_cons, map_mul, Equiv.Perm.mul_apply,
      CoxeterMatrix.toCoxeterSystem_simple, ha, ih]
    rfl

private theorem coords_action {d : AffineType} {M : CoxeterMatrix (Node d)}
    {act : M.Group →* Equiv.Perm (Point d)}
    (ha : ∀ s v, act (M.simple s) v = reflect d s v) (x : M.Group) :
    coords d M x = act x (fun _ => 1) := by
  unfold coords
  conv_rhs => rw [(Classical.choose_spec (M.toCoxeterSystem.exists_isReduced x)).2, eval_word ha]
  rfl

private theorem coords_word_mul {d : AffineType} {M : CoxeterMatrix (Node d)}
    {act : M.Group →* Equiv.Perm (Point d)}
    (ha : ∀ s v, act (M.simple s) v = reflect d s v)
    (w : List (Node d)) (x : M.Group) :
    coords d M (M.toCoxeterSystem.wordProd w * x) = wordAction d w (coords d M x) := by
  rw [coords_action ha, coords_action ha, map_mul, Equiv.Perm.mul_apply, eval_word ha]


private def Shift (d : AffineType) (delta : Point d) : Prop :=
  ∃ w : List (Node d), ∀ u : List (Node d), ∀ i, i.val ≠ 0 →
    wordAction d w (wordAction d u (fun _ => 1)) i =
      wordAction d u (fun _ => 1) i + delta i

private theorem wordAction_append (d : AffineType) (w u : List (Node d)) (v : Point d) :
    wordAction d (w ++ u) v = wordAction d w (wordAction d u v) := by
  simp [wordAction, List.foldr_append]

private theorem Shift.add {d : AffineType} {a b : Point d}
    (ha : Shift d a) (hb : Shift d b) : Shift d (fun i => a i + b i) := by
  obtain ⟨w, hw⟩ := ha
  obtain ⟨t, ht⟩ := hb
  refine ⟨w ++ t, fun u i hi => ?_⟩
  rw [wordAction_append, ← wordAction_append d t u, hw _ i hi,
    wordAction_append, ht _ i hi]
  ring

private theorem shift_of_word (d : AffineType)
    (hs : ∀ s : Node d, s.val ≠ 0 → ∀ b : ℤ,
      Shift d (fun i => level d * b * cartan d s i))
    (a : Point d) (w : List (Node d)) (hw : ∀ s ∈ w, s.val ≠ 0) :
    Shift d (fun i => level d * (a i - wordAction d w a i)) := by
  induction w with
  | nil =>
    refine ⟨[], fun u i hi => ?_⟩
    simp [wordAction]
  | cons s w ih =>
    obtain ⟨t, ht⟩ := (ih (fun j hj => hw j (List.mem_cons_of_mem _ hj))).add
      (hs s (hw s (by simp)) (wordAction d w a s))
    refine ⟨t, fun u i hi => ?_⟩
    rw [ht u i hi]
    change _ + (_ + _) = _ + level d * (a i - reflect d s (wordAction d w a) i)
    unfold reflect
    ring

/-- The sign criterion for the dominant chamber. -/
def H1 : Prop :=
  ∀ (d : AffineType), d ≠ .A 0 →
    ∀ (M : CoxeterMatrix (Node d)), (∀ i j, M.M i j = d.exponent i j) →
      ∀ x, IsDominant M x ↔ ∀ i, i.val ≠ 0 → 0 < coords d M x i

/-- The reflection formulas define an action of the marked Coxeter group. -/
def H2 : Prop :=
  ∀ (d : AffineType), d ≠ .A 0 →
    ∀ (M : CoxeterMatrix (Node d)), (∀ i j, M.M i j = d.exponent i j) →
      ∃ act : M.Group →* Equiv.Perm (Point d),
        ∀ s v, act (M.simple s) v = reflect d s v

/-- A word in the finite generators realizes opposition on finite coordinates. -/
def H3 : Prop :=
  ∀ (d : AffineType), d ≠ .A 0 →
    ∃ w : List (Node d), (∀ s ∈ w, s.val ≠ 0) ∧ ∀ v i, i.val ≠ 0 →
      wordAction d w v i = -v (opposite d i)

/-- Each finite Cartan row gives translations on the base point orbit. -/
def H4 : Prop :=
  ∀ (d : AffineType), d ≠ .A 0 → ∀ s : Node d, s.val ≠ 0 → ∀ b : ℤ,
    Shift d (fun i => level d * b * cartan d s i)

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro hsign haction hopposition htranslation d hd M hm y hy
  obtain ⟨act, ha⟩ := haction d hd M hm
  obtain ⟨w, hfinite, hw⟩ := hopposition d hd
  let q : Point d := fun i => coords d M y i / level d + 1
  obtain ⟨t, ht⟩ := shift_of_word d (htranslation d hd) q w hfinite
  let z := M.toCoxeterSystem.wordProd t * M.toCoxeterSystem.wordProd w * y
  have hz (i : Node d) (hi : i.val ≠ 0) : coords d M z i =
      (coords d M y i / level d + 2) * level d - coords d M y (opposite d i) % level d := by
    change coords d M (_ * _ * y) i = _
    let u := Classical.choose (M.toCoxeterSystem.exists_isReduced y)
    have hu : coords d M y = wordAction d u (fun _ => 1) := rfl
    rw [mul_assoc, coords_word_mul ha, coords_word_mul ha, hu]
    change wordAction d t (wordAction d w (wordAction d u (fun _ => 1))) i = _
    have hcat : wordAction d (w ++ u) (fun _ => 1) =
        wordAction d w (wordAction d u (fun _ => 1)) := by
      simp [wordAction, List.foldr_append]
    rw [← hcat, ht (w ++ u) i hi, hcat, hw _ _ hi, ← hu]
    change _ + level d * (q i - wordAction d w q i) = _
    rw [hw q i hi]
    dsimp [q]
    have he := Int.emod_add_mul_ediv (coords d M y (opposite d i)) (level d)
    linear_combination he
  have hp (i : Node d) (hi : i.val ≠ 0) := (hsign d hd M hm y).mp hy i hi
  refine ⟨z, (hsign d hd M hm z).mpr ?_, fun i hi => ⟨(hp i hi).le, hz i hi⟩⟩
  intro i hi
  rw [hz i hi]
  have hl := level_pos d
  have hq := Int.ediv_nonneg (hp i hi).le hl.le
  have hr := Int.emod_lt_of_pos (coords d M y (opposite d i)) hl
  have hmul := mul_nonneg hq hl.le
  rw [add_mul, two_mul]
  linarith

end OMA.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1

namespace Child0

-- Credit: @bigdegenenergy

open OMA.S_mo_497012

namespace OMA.P_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1

private abbrev Node (d : AffineType) := Fin (d.rank + 1)
private abbrev Point (d : AffineType) := Node d → ℤ

private def isShort (d : AffineType) (i : ℕ) : Bool :=
  match d with
  | .B k => i == k + 3
  | .C k => decide (0 < i ∧ i < k + 2)
  | .F4 => decide (3 ≤ i)
  | .G2 => i == 1
  | _ => false

private def cartan (d : AffineType) (i j : Fin (d.rank + 1)) : ℤ :=
  match d.exponent i j with
  | 1 => 2
  | 3 => -1
  | 4 => if isShort d i then -2 else -1
  | 6 => if isShort d i then -3 else -1
  | _ => 0

private def reflect (d : AffineType) (s : Node d) (v : Point d) : Point d :=
  fun i => v i - cartan d s i * v s

private def PairData (m : ℕ) (a b : ℤ) : Prop :=
  (m = 2 ∧ a = 0 ∧ b = 0) ∨
  (m = 3 ∧ a = -1 ∧ b = -1) ∨
  (m = 4 ∧ a = -1 ∧ b = -2) ∨
  (m = 4 ∧ a = -2 ∧ b = -1) ∨
  (m = 6 ∧ a = -1 ∧ b = -3) ∨
  (m = 6 ∧ a = -3 ∧ b = -1)

private theorem PairData.swap {m a b} (h : PairData m a b) : PairData m b a := by
  unfold PairData at *
  tauto

private theorem exponent_symm (d : AffineType) (i j : Node d) :
    d.exponent i j = d.exponent j i := by
  by_cases h : i = j
  · rw [h]
  · simp [AffineType.exponent, h, Ne.symm h, min_comm, max_comm]

private theorem cartan_diag (d : AffineType) (i : Node d) : cartan d i i = 2 := by
  simp [cartan, AffineType.exponent]

private theorem edges (d : AffineType) (hd : d ≠ .A 0) {i j : ℕ}
    (h : i < j) (hj : j ≤ d.rank) :
    let m := d.edgeLabel i j
    let value := fun s => match m with
      | 1 => (2 : ℤ)
      | 3 => -1
      | 4 => if isShort d s then -2 else -1
      | 6 => if isShort d s then -3 else -1
      | _ => 0
    PairData m (value i) (value j) := by
  cases d with
  | A k =>
    cases k with
    | zero => exact (hd rfl).elim
    | succ k =>
      simp only [AffineType.edgeLabel]
      split_ifs <;> simp [PairData]
  | B k =>
    simp only [AffineType.edgeLabel]
    split_ifs <;> simp_all [PairData, isShort, AffineType.rank]
  | C k =>
    simp only [AffineType.edgeLabel]
    split_ifs <;> simp_all [PairData, isShort, AffineType.rank] <;> omega
  | D k =>
    simp only [AffineType.edgeLabel]
    split_ifs <;> simp [PairData]
  | E6 =>
    simp only [AffineType.edgeLabel, exceptionalELabel]
    split_ifs <;> simp [PairData]
  | E7 =>
    simp only [AffineType.edgeLabel, exceptionalELabel]
    split_ifs <;> simp [PairData]
  | E8 =>
    simp only [AffineType.edgeLabel, exceptionalELabel]
    split_ifs <;> simp [PairData]
  | F4 =>
    simp only [AffineType.edgeLabel]
    split_ifs <;> simp_all [PairData, isShort, AffineType.rank]
  | G2 =>
    simp only [AffineType.edgeLabel]
    split_ifs <;> simp_all [PairData, isShort, AffineType.rank]

private theorem pairData (d : AffineType) (hd : d ≠ .A 0) (i j : Node d) (h : i ≠ j) :
    PairData (d.exponent i j) (cartan d i j) (cartan d j i) := by
  have forward (s t : Node d) (hst : s.val < t.val) :
      PairData (d.exponent s t) (cartan d s t) (cartan d t s) := by
    have hne : s ≠ t := fun he => (Nat.ne_of_lt hst) (congrArg Fin.val he)
    have he : d.exponent s t = d.edgeLabel s.val t.val := by
      simp [AffineType.exponent, hne, min_eq_left hst.le, max_eq_right hst.le]
    simpa only [cartan, ← exponent_symm d s t, he] using
      edges d hd hst (Nat.le_of_lt_succ t.isLt)
  rcases lt_or_gt_of_ne (fun he => h (Fin.ext he)) with hlt | hgt
  · exact forward i j hlt
  · rw [exponent_symm]
    exact (forward j i hgt).swap

private def reflection (d : AffineType) (i : Node d) : Equiv.Perm (Point d) where
  toFun := reflect d i
  invFun := reflect d i
  left_inv v := by
    funext j
    simp only [reflect, cartan_diag]
    ring
  right_inv v := by
    funext j
    simp only [reflect, cartan_diag]
    ring

private theorem reflection_apply (d : AffineType) (s : Node d) (v : Point d) (i : Node d) :
    reflection d s v i = v i - cartan d s i * v s := rfl

private theorem pair_power (d : AffineType) {i j : Node d} {m : ℕ}
    (h : PairData m (cartan d i j) (cartan d j i)) :
    (reflection d i * reflection d j) ^ m = 1 := by
  apply Equiv.ext
  intro v
  funext k
  rcases h with ⟨rfl, ha, hb⟩ | ⟨rfl, ha, hb⟩ | ⟨rfl, ha, hb⟩ |
    ⟨rfl, ha, hb⟩ | ⟨rfl, ha, hb⟩ | ⟨rfl, ha, hb⟩
  all_goals
    simp only [pow_succ, pow_zero, Equiv.Perm.mul_apply, Equiv.Perm.one_apply,
      reflection_apply, cartan_diag, ha, hb]
    ring

private theorem action_exists (d : AffineType) (hd : d ≠ .A 0)
    (M : CoxeterMatrix (Node d)) (hm : ∀ i j, M.M i j = d.exponent i j) :
    ∃ act : M.Group →* Equiv.Perm (Point d),
      ∀ s v, act (M.simple s) v = reflect d s v := by
  have h : M.IsLiftable (reflection d) := by
    intro i j
    by_cases hij : i = j
    · subst j
      rw [hm, AffineType.exponent, if_pos rfl, pow_one]
      apply Equiv.ext
      intro v
      exact (reflection d i).left_inv v
    · rw [hm]
      exact pair_power d (pairData d hd i j hij)
  refine ⟨M.toCoxeterSystem.lift ⟨reflection d, h⟩, ?_⟩
  intro s v
  rw [← CoxeterMatrix.toCoxeterSystem_simple, CoxeterSystem.lift_apply_simple]
  rfl

private theorem eval_word {d : AffineType} {M : CoxeterMatrix (Node d)}
    {act : M.Group →* Equiv.Perm (Point d)}
    (ha : ∀ s v, act (M.simple s) v = reflect d s v)
    (w : List (Node d)) (v : Point d) :
    act (M.toCoxeterSystem.wordProd w) v = w.foldr (reflect d) v := by
  induction w with
  | nil => simp
  | cons s w ih =>
    rw [CoxeterSystem.wordProd_cons, map_mul, Equiv.Perm.mul_apply,
      CoxeterMatrix.toCoxeterSystem_simple, ha, ih]
    rfl

section Gallery

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W) (c : W → B → ℤ)

private def zig (i j : B) : ℕ → List B
  | 0 => []
  | n + 1 => i :: zig j i n

@[simp] private theorem zig_length (i j : B) (n : ℕ) :
    (zig i j n).length = n := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih => simp [zig, ih]

private theorem reverse_zig (i j : B) (n : ℕ) :
    (zig i j n).reverse = CoxeterSystem.alternatingWord j i n := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    simp [zig, List.concat_eq_append, ih, CoxeterSystem.alternatingWord]

private def follow (x : W) (w : List B) : W :=
  cs.wordProd w.reverse * x

private theorem follow_cons (x : W) (i : B) (w : List B) :
    follow cs x (i :: w) = follow cs (cs.simple i * x) w := by
  simp [follow, CoxeterSystem.wordProd_append, mul_assoc]

private theorem follow_braid (x : W) (i j : B) :
    follow cs x (zig i j (M i j)) = follow cs x (zig j i (M i j)) := by
  unfold follow
  rw [reverse_zig, reverse_zig]
  congr 1
  have h := cs.wordProd_braidWord_eq j i
  change cs.wordProd (CoxeterSystem.alternatingWord j i (M j i)) =
    cs.wordProd (CoxeterSystem.alternatingWord i j (M i j)) at h
  rwa [M.symmetric j i] at h

private def Down : W → List B → Prop
  | _, [] => True
  | x, i :: w => c x i < 0 ∧ Down (cs.simple i * x) w

private def ZeroEnd : W → List B → Prop
  | _, [] => False
  | x, [i] => c x i = 0
  | x, i :: j :: w => c x i < 0 ∧ ZeroEnd (cs.simple i * x) (j :: w)

private theorem two_routes (x : W) (i j : B) (a b : ℤ)
    (h : PairData (M i j) a b)
    (hii : ∀ y, c (cs.simple i * y) i = -c y i)
    (hjj : ∀ y, c (cs.simple j * y) j = -c y j)
    (hij' : ∀ y, c (cs.simple i * y) j = c y j - a * c y i)
    (hji' : ∀ y, c (cs.simple j * y) i = c y i - b * c y j)
    (hi : c x i < 0) :
    (c x j < 0 → Down cs c x (zig i j (M i j))) ∧
    (c x j = 0 → ZeroEnd cs c x (zig i j (M i j))) := by
  rcases h with ⟨hm, rfl, rfl⟩ | ⟨hm, rfl, rfl⟩ | ⟨hm, rfl, rfl⟩ |
    ⟨hm, rfl, rfl⟩ | ⟨hm, rfl, rfl⟩ | ⟨hm, rfl, rfl⟩
  all_goals
    simp only [hm, zig, Down, ZeroEnd, hii, hjj, hij', hji']
    constructor <;> intro hj
    all_goals repeat' apply And.intro
    all_goals first | trivial | omega

-- A path from the identity using only reflections at positive coordinates.
private inductive Reach : ℕ → W → Prop
  | base : Reach 0 1
  | step {n x} (hx : Reach n x) (i : B) (hi : 0 < c x i) :
      Reach (n + 1) (cs.simple i * x)

private theorem turn_back (x : W) (i : B) : cs.simple i * (cs.simple i * x) = x :=
  cs.simple_mul_simple_cancel_left i

private theorem restore
    (flip : ∀ x i, c (cs.simple i * x) i = -c x i)
    (x : W) (w : List B) (h : Down cs c x w) (n : ℕ)
    (hr : Reach cs c n (follow cs x w)) : Reach cs c (n + w.length) x := by
  induction w generalizing x with
  | nil => simpa [follow] using hr
  | cons i w ih =>
    rw [follow_cons] at hr
    have hd : c x i < 0 ∧ Down cs c (cs.simple i * x) w := h
    have hpos : 0 < c (cs.simple i * x) i := by rw [flip]; omega
    have hs := Reach.step (ih _ hd.2 hr) i hpos
    rw [turn_back] at hs
    exact hs

private def CanRemove (n : ℕ) (x : W) : Prop :=
  ∀ i, c x i ≤ 0 → c x i < 0 ∧ ∃ k, k + 1 = n ∧ Reach cs c k (cs.simple i * x)

private theorem consume {bound n : ℕ}
    (ih : ∀ k < bound, ∀ y, Reach cs c k y → CanRemove cs c k y)
    (hn : n < bound) (x : W) (w : List B)
    (hr : Reach cs c n x) (h : Down cs c x w) :
    ∃ k, k + w.length = n ∧ Reach cs c k (follow cs x w) := by
  induction w generalizing n x with
  | nil => exact ⟨n, rfl, by simpa [follow] using hr⟩
  | cons i w hw =>
    have hd : c x i < 0 ∧ Down cs c (cs.simple i * x) w := h
    obtain ⟨_, k, hk, hrk⟩ := ih n hn x hr i hd.1.le
    obtain ⟨l, hl, hrl⟩ := hw (n := k) (by omega) (cs.simple i * x) hrk hd.2
    exact ⟨l, by simp only [List.length_cons]; omega, by rwa [follow_cons]⟩

private theorem no_zero_end {bound n : ℕ}
    (ih : ∀ k < bound, ∀ y, Reach cs c k y → CanRemove cs c k y)
    (hn : n < bound) (x : W) (w : List B)
    (hr : Reach cs c n x) (h : ZeroEnd cs c x w) : False := by
  induction w generalizing n x with
  | nil => exact h
  | cons i w hw =>
    cases w with
    | nil =>
      have hz : c x i = 0 := h
      have hh := (ih n hn x hr i hz.le).1
      omega
    | cons j w =>
      have hh : c x i < 0 ∧ ZeroEnd cs c (cs.simple i * x) (j :: w) := h
      obtain ⟨_, k, hk, hrk⟩ := ih n hn x hr i hh.1.le
      exact hw (n := k) (by omega) (cs.simple i * x) hrk hh.2

private theorem removable
    (base : ∀ i, 0 < c 1 i)
    (flip : ∀ x i, c (cs.simple i * x) i = -c x i)
    (pair : ∀ x i j, i ≠ j → 1 < M i j → c x i < 0 →
      (c x j < 0 → Down cs c x (zig i j (M i j))) ∧
      (c x j = 0 → ZeroEnd cs c x (zig i j (M i j))))
    (edge : ∀ i j, i ≠ j → 1 < M i j)
    (n : ℕ) (x : W) (hr : Reach cs c n x) : CanRemove cs c n x := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    cases hr with
    | base => exact fun i h => (not_lt_of_ge h (base i)).elim
    | @step n y hy j hj =>
      intro i hi
      have hj' : c (cs.simple j * y) j < 0 := by rw [flip]; omega
      by_cases he : i = j
      · subst i
        exact ⟨hj', n, rfl, by rwa [turn_back]⟩
      let z := cs.simple j * y
      change c z i ≤ 0 at hi
      have hji := edge j i (Ne.symm he)
      have hm := M.symmetric j i
      obtain ⟨m, hsize⟩ := Nat.exists_eq_succ_of_ne_zero (show M j i ≠ 0 by omega)
      have hm0 : m ≠ 0 := by omega
      obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
      have routes := pair z j i (Ne.symm he) hji hj'
      -- A zero coordinate would give a zero after a shorter path.
      have hit : c z i < 0 := by
        by_contra hn
        have hz : c z i = 0 := by omega
        have hzpath := routes.2 hz
        rw [hsize] at hzpath
        have hzpath' : ZeroEnd cs c (cs.simple j * z) (zig i j (p + 1)) := hzpath.2
        rw [show cs.simple j * z = y from turn_back cs y j] at hzpath'
        exact no_zero_end cs c ih (Nat.lt_succ_self n) y _ hy hzpath'
      -- Follow the braid beginning with the known last generator.
      -- Reverse the other braid to obtain a path ending with the requested generator.
      have hdown := routes.1 hit
      have hother := (pair z i j he (edge i j he) hit).1 hj'
      rw [← hm] at hother
      have hsame := follow_braid cs z j i
      rw [hsize] at hdown hother hsame
      have htail : Down cs c (cs.simple j * z) (zig i j (p + 1)) := hdown.2
      rw [show cs.simple j * z = y from turn_back cs y j] at htail
      obtain ⟨k, hk, hreach⟩ :=
        consume cs c ih (Nat.lt_succ_self n) y _ hy htail
      rw [show y = cs.simple j * z from (turn_back cs y j).symm,
        ← follow_cons, ← show zig j i ((p + 1) + 1) = j :: zig i j (p + 1) from rfl,
        hsame, show zig i j ((p + 1) + 1) = i :: zig j i (p + 1) from rfl,
        follow_cons] at hreach
      have htail' : Down cs c (cs.simple i * z) (zig j i (p + 1)) := hother.2
      have hend := restore cs c flip _ _ htail' k hreach
      refine ⟨hit, n, rfl, ?_⟩
      simp only [zig_length] at hk hend
      rwa [hk] at hend

private theorem reach_length_unique
    (base : ∀ i, 0 < c 1 i)
    (flip : ∀ x i, c (cs.simple i * x) i = -c x i)
    (rem : ∀ n x, Reach cs c n x → CanRemove cs c n x)
    {n k : ℕ} {x : W} (hn : Reach cs c n x) (hk : Reach cs c k x) : n = k := by
  induction hn generalizing k with
  | base =>
    have aux (y : W) (h : Reach cs c k y) (he : y = 1) : 0 = k := by
      cases h with
      | base => rfl
      | @step l u hu i hi =>
        have hneg := flip u i
        rw [he] at hneg
        have hpos := base i
        omega
    exact aux 1 hk rfl
  | @step n y hy i hi ih =>
    have hneg : c (cs.simple i * y) i < 0 := by rw [flip]; omega
    obtain ⟨_, l, hl, hr⟩ := rem k _ hk i hneg.le
    rw [turn_back] at hr
    have he := ih hr
    omega

private theorem reach_le_word
    (rem : ∀ n x, Reach cs c n x → CanRemove cs c n x)
    (w : List B) : ∃ n ≤ w.length, Reach cs c n (cs.wordProd w) := by
  induction w with
  | nil => exact ⟨0, le_rfl, by simpa using Reach.base (cs := cs) (c := c)⟩
  | cons i w ih =>
    obtain ⟨n, hn, hr⟩ := ih
    rw [CoxeterSystem.wordProd_cons]
    by_cases h : 0 < c (cs.wordProd w) i
    · exact ⟨n + 1, Nat.succ_le_succ hn, Reach.step hr i h⟩
    · obtain ⟨_, k, hk, hkr⟩ := rem n _ hr i (le_of_not_gt h)
      exact ⟨k, by simp only [List.length_cons]; omega, hkr⟩

private theorem length_le_reach {n : ℕ} {x : W} (h : Reach cs c n x) :
    cs.length x ≤ n := by
  induction h with
  | base => simp
  | @step n y hy i hi ih =>
    have h := cs.length_mul_le (cs.simple i) y
    rw [cs.length_simple] at h
    omega

private theorem sign_criterion
    (base : ∀ i, 0 < c 1 i)
    (flip : ∀ x i, c (cs.simple i * x) i = -c x i)
    (rem : ∀ n x, Reach cs c n x → CanRemove cs c n x)
    (x : W) (i : B) : cs.length x < cs.length (cs.simple i * x) ↔ 0 < c x i := by
  have reach (y : W) : Reach cs c (cs.length y) y := by
    obtain ⟨w, hw, he⟩ := cs.exists_isReduced y
    obtain ⟨n, hn, hr⟩ := reach_le_word cs c rem w
    rw [← he] at hr
    rw [← hw.eq, ← he] at hn
    have hl := length_le_reach cs c hr
    exact (Nat.le_antisymm hn hl) ▸ hr
  have eqLength (y : W) (n : ℕ) (h : Reach cs c n y) : n = cs.length y :=
    reach_length_unique cs c base flip rem h (reach y)
  constructor
  · intro h
    by_contra hn
    obtain ⟨_, k, hk, hkr⟩ := rem _ x (reach x) i (le_of_not_gt hn)
    have := eqLength _ _ hkr
    omega
  · intro h
    have := eqLength _ _ (Reach.step (reach x) i h)
    omega

end Gallery

private theorem solution : OMA.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro d hd M hm x
  obtain ⟨act, ha⟩ := action_exists d hd M hm
  let c (y : M.Group) (i : Node d) : ℤ := act y (fun _ => 1) i
  have hbase (i : Node d) : 0 < c 1 i := by simp [c]
  have hstep (i j : Node d) (y : M.Group) :
      c (M.toCoxeterSystem.simple i * y) j = c y j - cartan d i j * c y i := by
    simp only [c, map_mul, Equiv.Perm.mul_apply, CoxeterMatrix.toCoxeterSystem_simple,
      ha, reflect]
  have hflip (y : M.Group) (i : Node d) :
      c (M.toCoxeterSystem.simple i * y) i = -c y i := by
    rw [hstep, cartan_diag]
    ring
  have hedge (i j : Node d) (hne : i ≠ j) : 1 < M i j := by
    have hp := pairData d hd i j hne
    rw [← hm] at hp
    rcases hp with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ |
      ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> omega
  have hrem := removable M.toCoxeterSystem c hbase hflip
    (fun y i j hn _ hneg => two_routes M.toCoxeterSystem c y i j _ _
      (by rw [hm]; exact pairData d hd i j hn)
      (fun u => hflip u i) (fun u => hflip u j) (hstep i j) (hstep j i) hneg) hedge
  have hsign := sign_criterion M.toCoxeterSystem c hbase hflip hrem x
  let w := Classical.choose (M.toCoxeterSystem.exists_isReduced x)
  have hw : x = M.toCoxeterSystem.wordProd w :=
    (Classical.choose_spec (M.toCoxeterSystem.exists_isReduced x)).2
  have hcoord (i : Node d) : c x i = (w.foldr (reflect d) (fun _ => 1)) i := by
    simp only [c]
    conv_lhs => rw [hw, eval_word ha]
  change (∀ i : Node d, i.val ≠ 0 →
    M.toCoxeterSystem.length x < M.toCoxeterSystem.length (M.simple i * x)) ↔
    (∀ i : Node d, i.val ≠ 0 → 0 < (w.foldr (reflect d) (fun _ => 1)) i)
  simp only [← hcoord, ← CoxeterMatrix.toCoxeterSystem_simple, hsign]

end OMA.P_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1

theorem result : OMA.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 :=
  OMA.P_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1.solution

end Child0

namespace Child1

-- Credit: @bigdegenenergy

open OMA.S_mo_497012

namespace OMA.P_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2

private abbrev Node (d : AffineType) := Fin (d.rank + 1)
private abbrev Point (d : AffineType) := Node d → ℤ

private def isShort (d : AffineType) (i : ℕ) : Bool :=
  match d with
  | .B k => i == k + 3
  | .C k => decide (0 < i ∧ i < k + 2)
  | .F4 => decide (3 ≤ i)
  | .G2 => i == 1
  | _ => false

private def cartan (d : AffineType) (i j : Fin (d.rank + 1)) : ℤ :=
  match d.exponent i j with
  | 1 => 2
  | 3 => -1
  | 4 => if isShort d i then -2 else -1
  | 6 => if isShort d i then -3 else -1
  | _ => 0

private def reflect (d : AffineType) (s : Node d) (v : Point d) : Point d :=
  fun i => v i - cartan d s i * v s

private def PairData (m : ℕ) (a b : ℤ) : Prop :=
  (m = 2 ∧ a = 0 ∧ b = 0) ∨
  (m = 3 ∧ a = -1 ∧ b = -1) ∨
  (m = 4 ∧ a = -1 ∧ b = -2) ∨
  (m = 4 ∧ a = -2 ∧ b = -1) ∨
  (m = 6 ∧ a = -1 ∧ b = -3) ∨
  (m = 6 ∧ a = -3 ∧ b = -1)

private theorem PairData.swap {m a b} (h : PairData m a b) : PairData m b a := by
  unfold PairData at *
  tauto

private theorem exponent_symm (d : AffineType) (i j : Node d) :
    d.exponent i j = d.exponent j i := by
  by_cases h : i = j
  · rw [h]
  · simp [AffineType.exponent, h, Ne.symm h, min_comm, max_comm]

private theorem cartan_diag (d : AffineType) (i : Node d) : cartan d i i = 2 := by
  simp [cartan, AffineType.exponent]

private theorem edges (d : AffineType) (hd : d ≠ .A 0) {i j : ℕ}
    (h : i < j) (hj : j ≤ d.rank) :
    let m := d.edgeLabel i j
    let value := fun s => match m with
      | 1 => (2 : ℤ)
      | 3 => -1
      | 4 => if isShort d s then -2 else -1
      | 6 => if isShort d s then -3 else -1
      | _ => 0
    PairData m (value i) (value j) := by
  cases d with
  | A k =>
    cases k with
    | zero => exact (hd rfl).elim
    | succ k =>
      simp only [AffineType.edgeLabel]
      split_ifs <;> simp [PairData]
  | B k =>
    simp only [AffineType.edgeLabel]
    split_ifs <;> simp_all [PairData, isShort, AffineType.rank] <;> omega
  | C k =>
    simp only [AffineType.edgeLabel]
    split_ifs <;> simp_all [PairData, isShort, AffineType.rank] <;> omega
  | D k =>
    simp only [AffineType.edgeLabel]
    split_ifs <;> simp [PairData]
  | E6 =>
    simp only [AffineType.edgeLabel, exceptionalELabel]
    split_ifs <;> simp [PairData]
  | E7 =>
    simp only [AffineType.edgeLabel, exceptionalELabel]
    split_ifs <;> simp [PairData]
  | E8 =>
    simp only [AffineType.edgeLabel, exceptionalELabel]
    split_ifs <;> simp [PairData]
  | F4 =>
    simp only [AffineType.edgeLabel]
    split_ifs <;> simp_all [PairData, isShort, AffineType.rank] <;> omega
  | G2 =>
    simp only [AffineType.edgeLabel]
    split_ifs <;> simp_all [PairData, isShort, AffineType.rank]

private theorem pairData (d : AffineType) (hd : d ≠ .A 0) (i j : Node d) (h : i ≠ j) :
    PairData (d.exponent i j) (cartan d i j) (cartan d j i) := by
  have forward (s t : Node d) (hst : s.val < t.val) :
      PairData (d.exponent s t) (cartan d s t) (cartan d t s) := by
    have hne : s ≠ t := fun he => (Nat.ne_of_lt hst) (congrArg Fin.val he)
    have he : d.exponent s t = d.edgeLabel s.val t.val := by
      simp [AffineType.exponent, hne, min_eq_left hst.le, max_eq_right hst.le]
    simpa only [cartan, ← exponent_symm d s t, he] using
      edges d hd hst (Nat.le_of_lt_succ t.isLt)
  rcases lt_or_gt_of_ne (fun he => h (Fin.ext he)) with hlt | hgt
  · exact forward i j hlt
  · rw [exponent_symm]
    exact (forward j i hgt).swap

private def reflection (d : AffineType) (i : Node d) : Equiv.Perm (Point d) where
  toFun := reflect d i
  invFun := reflect d i
  left_inv v := by
    funext j
    simp only [reflect, cartan_diag]
    ring
  right_inv v := by
    funext j
    simp only [reflect, cartan_diag]
    ring

private theorem reflection_apply (d : AffineType) (s : Node d) (v : Point d) (i : Node d) :
    reflection d s v i = v i - cartan d s i * v s := rfl

private theorem pair_power (d : AffineType) {i j : Node d} {m : ℕ}
    (h : PairData m (cartan d i j) (cartan d j i)) :
    (reflection d i * reflection d j) ^ m = 1 := by
  apply Equiv.ext
  intro v
  funext k
  rcases h with ⟨rfl, ha, hb⟩ | ⟨rfl, ha, hb⟩ | ⟨rfl, ha, hb⟩ |
    ⟨rfl, ha, hb⟩ | ⟨rfl, ha, hb⟩ | ⟨rfl, ha, hb⟩
  all_goals
    simp only [pow_succ, pow_zero, Equiv.Perm.mul_apply, Equiv.Perm.one_apply,
      reflection_apply, cartan_diag, ha, hb]
    ring

private theorem action_exists : OMA.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro d hd M hm
  have h : M.IsLiftable (reflection d) := by
    intro i j
    by_cases hij : i = j
    · subst j
      rw [hm, AffineType.exponent, if_pos rfl, pow_one]
      apply Equiv.ext
      intro v
      exact (reflection d i).left_inv v
    · rw [hm]
      exact pair_power d (pairData d hd i j hij)
  refine ⟨M.toCoxeterSystem.lift ⟨reflection d, h⟩, ?_⟩
  intro s v
  rw [← CoxeterMatrix.toCoxeterSystem_simple, CoxeterSystem.lift_apply_simple]
  rfl

end OMA.P_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2

theorem result : OMA.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 :=
  OMA.P_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2.action_exists

end Child1

namespace Child2

-- Credit: @bigdegenenergy

open OMA.S_mo_497012

namespace OMA.P_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3

private abbrev Node (d : AffineType) := Fin (d.rank + 1)
private abbrev Point (d : AffineType) := Node d → ℤ

private def isShort (d : AffineType) (i : ℕ) : Bool :=
  match d with
  | .B k => i == k + 3
  | .C k => decide (0 < i ∧ i < k + 2)
  | .F4 => decide (3 ≤ i)
  | .G2 => i == 1
  | _ => false

private def cartan (d : AffineType) (i j : Fin (d.rank + 1)) : ℤ :=
  match d.exponent i j with
  | 1 => 2
  | 3 => -1
  | 4 => if isShort d i then -2 else -1
  | 6 => if isShort d i then -3 else -1
  | _ => 0

private def opposite (d : AffineType) (i : Fin (d.rank + 1)) : Fin (d.rank + 1) :=
  Fin.ofNat (d.rank + 1) (match d with
    | .A k => k + 2 - i.val
    | .D k => if k % 2 = 1 ∧ i.val = k + 3 then k + 4
              else if k % 2 = 1 ∧ i.val = k + 4 then k + 3 else i.val
    | .E6 => if i.val = 1 then 6 else if i.val = 6 then 1
              else if i.val = 3 then 5 else if i.val = 5 then 3 else i.val
    | _ => i.val)

private def reflect (d : AffineType) (s : Node d) (v : Point d) : Point d :=
  fun i => v i - cartan d s i * v s

private def wordAction (d : AffineType) (w : List (Node d)) (v : Point d) : Point d :=
  w.foldr (reflect d) v

private def realizes {X : Type} (d : AffineType) (scale : ℤ) (projection : X → Point d) :
    Submonoid (Equiv.Perm X) where
  carrier := {p | ∃ w : List (Node d), (∀ s ∈ w, s.val ≠ 0) ∧ ∀ (x : X) (v : Point d),
    (∀ i, i.val ≠ 0 → scale * v i = projection x i) →
    ∀ i, i.val ≠ 0 → scale * wordAction d w v i = projection (p x) i}
  one_mem' := ⟨[], by simp, fun _ _ h _ hi => h _ hi⟩
  mul_mem' := by
    rintro p q ⟨u, huf, hu⟩ ⟨w, hwf, hw⟩
    refine ⟨u ++ w, ?_, fun x v h i hi => ?_⟩
    · intro s hs
      rcases List.mem_append.mp hs with hs | hs
      · exact huf s hs
      · exact hwf s hs
    · simpa only [wordAction, List.foldr_append, Equiv.Perm.mul_apply] using
        hu (q x) (wordAction d w v) (hw x v h) i hi

private def permute {n : ℕ} : Equiv.Perm (Fin n) →* Equiv.Perm (Fin n → ℤ) where
  toFun p :=
    { toFun := fun x i => x (p.symm i)
      invFun := fun x i => x (p i)
      left_inv := fun x => by funext i; simp
      right_inv := fun x => by funext i; simp }
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem realizes_swaps (d : AffineType) {n : ℕ} (scale : ℤ)
    (projection : (Fin (n + 1) → ℤ) → Point d)
    (hs : ∀ j : Fin n,
      permute (Equiv.swap j.castSucc j.succ) ∈ realizes d scale projection)
    (p : Equiv.Perm (Fin (n + 1))) : permute p ∈ realizes d scale projection := by
  have he : Submonoid.closure (Set.range fun j : Fin n => Equiv.swap j.castSucc j.succ) ≤
      (realizes d scale projection).comap permute := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨j, rfl⟩
    exact hs j
  apply he
  rw [Equiv.Perm.mclosure_swap_castSucc_succ]
  trivial

private def entry {n : ℕ} (x : Fin (n + 1) → ℤ) (i : ℕ) : ℤ :=
  x (Fin.ofNat (n + 1) i)

private def difference {n : ℕ} (x : Fin (n + 1) → ℤ) (i : ℕ) : ℤ :=
  entry x i - entry x (i - 1)

private def adjacentCoeff (s i : ℕ) : ℤ :=
  if s = i then 2 else if s + 1 = i ∨ i + 1 = s then -1 else 0

private theorem entry_swap {n : ℕ} (x : Fin (n + 1) → ℤ) (j : Fin n)
    (i : ℕ) (hi : i ≤ n) :
    entry (permute (Equiv.swap j.castSucc j.succ) x) i =
      if i = j.val then entry x (j.val + 1)
      else if i = j.val + 1 then entry x j.val else entry x i := by
  classical
  have hj : j.val < n := j.isLt
  have hmod : i % (n + 1) = i := Nat.mod_eq_of_lt (by omega)
  have hjmod : j.val % (n + 1) = j.val := Nat.mod_eq_of_lt (by omega)
  have hsmod : (j.val + 1) % (n + 1) = j.val + 1 := Nat.mod_eq_of_lt (by omega)
  have hsymm := Equiv.symm_swap j.castSucc j.succ
  change x ((Equiv.swap j.castSucc j.succ).symm (Fin.ofNat _ i)) = _
  rw [hsymm, Equiv.swap_apply_def]
  have hc : j.castSucc = Fin.ofNat (n + 1) j.val := Fin.ext (by simp [Fin.ofNat, hjmod])
  have hs : j.succ = Fin.ofNat (n + 1) (j.val + 1) := Fin.ext (by simp [Fin.ofNat, hsmod])
  rw [hc, hs]
  simp only [entry, Fin.ext_iff, Fin.ofNat, hmod, hjmod, hsmod]
  split_ifs <;> rfl

private theorem difference_swap {n : ℕ} (x : Fin (n + 1) → ℤ) (j : Fin n)
    (i : ℕ) (hi : i ≤ n) (hi0 : i ≠ 0) :
    difference (permute (Equiv.swap j.castSucc j.succ) x) i =
      difference x i - adjacentCoeff (j.val + 1) i * difference x (j.val + 1) := by
  have hj := j.isLt
  unfold difference adjacentCoeff
  rw [entry_swap _ _ _ hi, entry_swap _ _ _ (by omega)]
  by_cases h : i = j.val + 1
  · subst i
    simp
    ring
  · by_cases hnext : i = j.val + 2
    · subst i
      simp
    · by_cases hprev : i = j.val
      · subst i
        simp [show j.val - 1 ≠ j.val by omega, show j.val - 1 ≠ j.val + 1 by omega]
      · have h1 : i - 1 ≠ j.val := by omega
        have h2 : i - 1 ≠ j.val + 1 := by omega
        have h3 : j.val + 1 + 1 ≠ i := by omega
        simp [h, hprev, h1, h2, h3, Ne.symm h]

private def cumulative {n : ℕ} (b : ℕ → ℤ) (c : ℤ) : Fin (n + 1) → ℤ :=
  fun j => c + ∑ a ∈ Finset.range j.val, b (a + 1)

private theorem difference_cumulative {n : ℕ} (b : ℕ → ℤ) (c : ℤ)
    (i : ℕ) (hi : i ≤ n) (hi0 : i ≠ 0) :
    difference (cumulative b c : Fin (n + 1) → ℤ) i = b i := by
  have hm : i % (n + 1) = i := Nat.mod_eq_of_lt (by omega)
  have hm' : (i - 1) % (n + 1) = i - 1 := Nat.mod_eq_of_lt (by omega)
  simp only [difference, entry, cumulative, Fin.ofNat, hm, hm']
  conv_lhs =>
    arg 1
    arg 2
    rw [show i = (i - 1) + 1 by omega, Finset.sum_range_succ]
  rw [show i - 1 + 1 = i by omega]
  ring

private theorem cartan_A (k : ℕ) (s i : Node (.A (k + 1)))
    (hs : s.val ≠ 0) (hi : i.val ≠ 0) :
    cartan (.A (k + 1)) s i = adjacentCoeff s.val i.val := by
  by_cases he : s = i
  · subst i
    simp [cartan, AffineType.exponent, adjacentCoeff]
  have hv : s.val ≠ i.val := fun h => he (Fin.ext h)
  have hmin : min s.val i.val ≠ 0 := by omega
  simp only [cartan, AffineType.exponent, if_neg he, AffineType.edgeLabel, hmin, false_and,
    or_false, adjacentCoeff, if_neg hv]
  have hh : max s.val i.val = min s.val i.val + 1 ↔
      s.val + 1 = i.val ∨ i.val + 1 = s.val := by omega
  by_cases ha : s.val + 1 = i.val ∨ i.val + 1 = s.val
  · simp [ha, hh.mpr ha]
  · have hn : max s.val i.val ≠ min s.val i.val + 1 := fun hb => ha (hh.mp hb)
    simp [ha, hn]

private theorem opposition_A (k : ℕ) :
    ∃ w : List (Node (.A (k + 1))), (∀ s ∈ w, s.val ≠ 0) ∧ ∀ v i, i.val ≠ 0 →
      wordAction (.A (k + 1)) w v i = -v (opposite (.A (k + 1)) i) := by
  let d := AffineType.A (k + 1)
  let P : (Fin ((k + 2) + 1) → ℤ) → Point d := fun x i => difference x i.val
  have hw := realizes_swaps d 1 P (p := Fin.revPerm) (by
    intro j
    change ∃ w, _
    have hs : (j.succ).val ≠ 0 := by simp
    refine ⟨[j.succ], fun j hj => (List.mem_singleton.mp hj).symm ▸ hs, ?_⟩
    intro x v hx i hi
    simp only [one_mul] at hx
    change 1 * reflect d j.succ v i = _
    rw [one_mul]
    unfold reflect
    rw [hx i hi, hx j.succ hs, cartan_A k j.succ i hs hi]
    exact (difference_swap x j i.val (Nat.le_of_lt_succ i.isLt) hi).symm)
  obtain ⟨w, hfinite, hw⟩ := hw
  refine ⟨w, hfinite, fun v i hi => ?_⟩
  let x : Fin ((k + 2) + 1) → ℤ :=
    cumulative (fun j => v (Fin.ofNat (k + 3) j)) 0
  have hx (j : Node d) (hj : j.val ≠ 0) : v j = P x j := by
    have hju : j.val ≤ k + 2 := Nat.le_of_lt_succ j.isLt
    have he := difference_cumulative (fun t => v (Fin.ofNat (k + 3) t)) 0 j.val hju hj
    calc
      v j = v (Fin.ofNat (k + 3) j.val) :=
        congrArg v (Fin.ext (Nat.mod_eq_of_lt j.isLt).symm)
      _ = P x j := he.symm
  have hh := hw x v (by simpa only [one_mul] using hx) i hi
  rw [one_mul] at hh
  rw [hh]
  change difference (permute Fin.revPerm x) i.val = _
  have his : i.val < k + 3 := i.isLt
  have hprev : i.val - 1 < k + 3 := by omega
  have hop : opposite d i = Fin.ofNat (k + 3) (k + 3 - i.val) := rfl
  have hob : (opposite d i).val = k + 3 - i.val := by
    rw [hop]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hx _ (show (opposite d i).val ≠ 0 by omega)]
  change difference (permute Fin.revPerm x) i.val = -difference x (opposite d i).val
  unfold difference entry
  change x (Fin.revPerm.symm (Fin.ofNat (k + 3) i.val)) -
      x (Fin.revPerm.symm (Fin.ofNat (k + 3) (i.val - 1))) =
    -(x (Fin.ofNat (k + 3) (opposite d i).val) -
      x (Fin.ofNat (k + 3) ((opposite d i).val - 1)))
  rw [Fin.revPerm_symm]
  have h₁ : Fin.revPerm (Fin.ofNat (k + 3) i.val) =
      Fin.ofNat (k + 3) ((opposite d i).val - 1) := by
    apply Fin.ext
    change k + 3 - ((Fin.ofNat (k + 3) _).val + 1) = _
    simp only [Fin.ofNat]
    rw [Nat.mod_eq_of_lt his, Nat.mod_eq_of_lt (show (opposite d i).val - 1 < k + 3 by omega)]
    omega
  have h₂ : Fin.revPerm (Fin.ofNat (k + 3) (i.val - 1)) =
      Fin.ofNat (k + 3) (opposite d i).val := by
    apply Fin.ext
    change k + 3 - ((Fin.ofNat (k + 3) _).val + 1) = _
    simp only [Fin.ofNat]
    rw [Nat.mod_eq_of_lt hprev, Nat.mod_eq_of_lt (show (opposite d i).val < k + 3 by omega)]
    omega
  rw [h₁, h₂]
  ring
private def flip {n : ℕ} (S : Finset (Fin n)) : Equiv.Perm (Fin n → ℤ) where
  toFun x i := if i ∈ S then -x i else x i
  invFun x i := if i ∈ S then -x i else x i
  left_inv x := by funext i; dsimp; split_ifs <;> simp_all
  right_inv x := by funext i; dsimp; split_ifs <;> simp_all

private theorem flip_apply {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℤ) (i : Fin n) :
    flip S x i = if i ∈ S then -x i else x i := rfl

private theorem permute_apply {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Fin n → ℤ) (i : Fin n) :
    permute p x i = x (p.symm i) := rfl

private theorem flip_insert {n : ℕ} {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S) :
    flip (insert i S) = flip {i} * flip S := by
  ext x j : 2
  simp only [Equiv.Perm.mul_apply, flip_apply, Finset.mem_insert, Finset.mem_singleton]
  by_cases h : j = i
  · subst j
    simp [hi]
  · simp [h]

private theorem flip_conj {n : ℕ} (p : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    permute p * flip S * permute p⁻¹ = flip (S.map p.toEmbedding) := by
  ext x j : 2
  simp only [Equiv.Perm.mul_apply, permute_apply, flip_apply, Equiv.Perm.inv_def,
    Equiv.symm_symm, Equiv.apply_symm_apply]
  have h : j ∈ S.map p.toEmbedding ↔ p.symm j ∈ S := by
    simp [Finset.mem_map, ← p.eq_symm_apply]
  simp [h]

private theorem flip_all {n : ℕ} (P : Submonoid (Equiv.Perm (Fin n → ℤ)))
    (hp : ∀ p, permute p ∈ P) (j : Fin n) (hj : flip {j} ∈ P) :
    flip Finset.univ ∈ P := by
  have hs (i : Fin n) : flip {i} ∈ P := by
    have hm := mul_mem (mul_mem (hp (Equiv.swap j i)) hj) (hp (Equiv.swap j i)⁻¹)
    rw [flip_conj, Finset.map_singleton, Equiv.toEmbedding_apply, Equiv.swap_apply_left] at hm
    exact hm
  have hall (S : Finset (Fin n)) : flip S ∈ P := by
    induction S using Finset.induction_on with
    | empty =>
        have he : flip (∅ : Finset (Fin n)) = 1 := by
          ext x i : 2
          simp [flip_apply]
        simpa [he] using (one_mem P)
    | insert i S hi ih =>
      rw [flip_insert hi]
      exact mul_mem (hs i) ih
  exact hall Finset.univ

private def BCorC (isB : Bool) (k : ℕ) : AffineType := if isB then .B k else .C k
private def scaleBC (isB : Bool) : ℤ := if isB then 1 else 2

private def projBC {n : ℕ} (isB : Bool) (x : Fin (n + 1) → ℤ) (i : ℕ) : ℤ :=
  if i = n + 1 then -scaleBC isB * entry x n else difference x i

set_option maxHeartbeats 800000 in
private theorem cartan_BC_swap (isB : Bool) (k : ℕ)
    (s i : Node (BCorC isB k)) (hs : s.val ≠ 0) (hsU : s.val < (BCorC isB k).rank)
    (hi : i.val ≠ 0) :
    cartan (BCorC isB k) s i =
      if i.val = (BCorC isB k).rank then
        (if s.val + 1 = i.val then -scaleBC isB else 0)
      else adjacentCoeff s.val i.val := by
  by_cases h : s = i
  · subst i
    have hh : s.val ≠ (BCorC isB k).rank := Nat.ne_of_lt hsU
    have hc : cartan (BCorC isB k) s s = 2 := by simp [cartan, AffineType.exponent]
    simp [hc, hh, adjacentCoeff]
  have hne : s.val ≠ i.val := fun hval => h (Fin.ext hval)
  have hs0 : 0 < s.val := Nat.pos_of_ne_zero hs
  have hi0 : 0 < i.val := Nat.pos_of_ne_zero hi
  have hmin : min s.val i.val ≠ 0 := by omega
  have hadj : max s.val i.val = min s.val i.val + 1 ↔
      s.val + 1 = i.val ∨ i.val + 1 = s.val := by omega
  cases isB <;>
    simp [BCorC, AffineType.rank] at *
  all_goals
    simp only [cartan, AffineType.exponent, if_neg h, AffineType.edgeLabel, hmin, false_and,
      or_false, adjacentCoeff, if_neg hne, scaleBC, Bool.false_eq_true, ↓reduceIte,
      isShort, decide_eq_true_eq]
    split_ifs <;> simp_all [BCorC, AffineType.rank, Fin.val_zero] <;> omega

private theorem cartan_BC_last (isB : Bool) (k : ℕ)
    (s i : Node (BCorC isB k)) (hs : s.val = (BCorC isB k).rank) (hi : i.val ≠ 0) :
    cartan (BCorC isB k) s i =
      if i.val = s.val then 2 else if i.val + 1 = s.val then
        (if isB then -2 else -1) else 0 := by
  have hiU : i.val ≤ (BCorC isB k).rank := Nat.le_of_lt_succ i.isLt
  by_cases h : s = i
  · subst i
    simp [cartan, AffineType.exponent]
  have hne : i.val ≠ s.val := fun hval => h (Fin.ext hval.symm)
  have hle : i.val ≤ s.val := by omega
  cases isB <;>
    simp [BCorC, AffineType.rank] at *
  all_goals
    simp only [cartan, AffineType.exponent, if_neg h, AffineType.edgeLabel, min_eq_right hle,
      max_eq_left hle, if_neg hne, isShort, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> simp_all [BCorC, AffineType.rank, Fin.val_zero] <;> omega

private theorem entry_flip_last {n : ℕ} (x : Fin (n + 1) → ℤ) (i : ℕ) (hi : i ≤ n) :
    entry (flip {Fin.last n} x) i = if i = n then -entry x i else entry x i := by
  simp [entry, flip_apply, Fin.ext_iff, Fin.ofNat, Nat.mod_eq_of_lt (show i < n+1 by omega)]

private theorem opposition_BC (isB : Bool) (k : ℕ) :
    let d := BCorC isB k
    ∃ w : List (Node d), (∀ s ∈ w, s.val ≠ 0) ∧ ∀ v i, i.val ≠ 0 →
      wordAction d w v i = -v (opposite d i) := by
  let d := BCorC isB k
  let n := d.rank - 1
  have hn : n + 1 = d.rank := by
    cases isB <;> simp [n, d, BCorC, AffineType.rank]
  let P : (Fin (n + 1) → ℤ) → Point d := fun x i => projBC isB x i.val
  let R := realizes d 2 P
  have hp (p : Equiv.Perm (Fin (n + 1))) : permute p ∈ R := by
    apply realizes_swaps
    intro j
    have hj := j.isLt
    let s : Node d := ⟨j.val + 1, by omega⟩
    have hs : s.val ≠ 0 := by simp [s]
    have hsU : s.val < d.rank := by dsimp [s]; omega
    change ∃ w, _
    refine ⟨[s], fun a ha => (List.mem_singleton.mp ha).symm ▸ hs, ?_⟩
    intro x v hx i hi
    change 2 * reflect d s v i = _
    have hx' : 2 * v s = difference x (j.val + 1) := by
      simpa [P, projBC, s, show j.val ≠ n by omega] using hx s hs
    rw [reflect, mul_sub, mul_left_comm, hx']
    rw [cartan_BC_swap isB k s i hs hsU hi]
    have hiv : i.val = (BCorC isB k).rank ↔ i.val = n+1 := by change i.val = d.rank ↔ _; omega
    simp only [hiv]
    by_cases hlast : i.val = n + 1
    · rw [if_pos hlast, hx i hi]
      simp only [P, projBC, if_pos hlast]
      rw [entry_swap _ j n (by omega)]
      change _ = -scaleBC isB * (if n = j.val then _ else _)
      rw [if_neg (show n ≠ j.val by omega)]
      change -scaleBC isB * entry x n -
        (if j.val + 1 + 1 = i.val then -scaleBC isB else 0) *
          difference x (j.val + 1) = _
      by_cases hjn : n = j.val + 1
      · rw [if_pos hjn, if_pos (show j.val + 1 + 1 = i.val by omega)]
        unfold difference
        rw [Nat.add_sub_cancel]
        have he : entry x n = entry x (j.val + 1) := congrArg (entry x) hjn
        rw [he]
        ring
      · rw [if_neg hjn, if_neg (show j.val + 1 + 1 ≠ i.val by omega)]
        ring
    · have hiU : i.val ≤ n := by have := i.isLt; omega
      rw [if_neg hlast, hx i hi]
      simp only [P, projBC, if_neg hlast]
      exact (difference_swap x j i.val hiU hi).symm
  have hflip : flip {Fin.last n} ∈ R := by
    let s : Node d := ⟨n+1, by omega⟩
    have hs : s.val ≠ 0 := by simp [s]
    have hsr : s.val = d.rank := hn
    change ∃ w, _
    refine ⟨[s], fun a ha => (List.mem_singleton.mp ha).symm ▸ hs, ?_⟩
    intro x v hx i hi
    change 2 * reflect d s v i = _
    have hiU : i.val ≤ n+1 := by have := i.isLt; omega
    have hx' : 2 * v s = -scaleBC isB * entry x n := by
      simpa [P, projBC, s] using hx s hs
    rw [reflect, mul_sub, mul_left_comm, hx', hx i hi, cartan_BC_last isB k s i hsr hi]
    by_cases hlast : i.val = n+1
    · simp [P, projBC, s, hlast, entry_flip_last]
      ring
    · have hiU' : i.val ≤ n := by omega
      simp only [P, projBC, if_neg hlast, s]
      unfold difference
      rw [entry_flip_last _ _ hiU', entry_flip_last _ _ (by omega)]
      have hn' : i.val - 1 ≠ n := by omega
      rw [if_neg hn']
      by_cases hnear : i.val = n
      · rw [if_pos hnear, if_pos (show i.val + 1 = n + 1 by omega)]
        cases isB <;> norm_num [scaleBC] <;> rw [hnear] <;> ring
      · rw [if_neg hnear, if_neg (show i.val + 1 ≠ n + 1 by omega)]
        ring
  obtain ⟨w, hfinite, hw⟩ := flip_all R hp (Fin.last n) hflip
  refine ⟨w, hfinite, fun v i hi => ?_⟩
  let b (j : ℕ) := 2 * v (Fin.ofNat (d.rank + 1) j)
  let e : ℤ := -(if isB then 2 else 1) * v (Fin.last d.rank)
  let x : Fin (n + 1) → ℤ := cumulative b (e - ∑ a ∈ Finset.range n, b (a+1))
  have hx (j : Node d) (hj : j.val ≠ 0) : 2 * v j = P x j := by
    change _ = projBC isB x j.val
    by_cases hlast : j.val = n+1
    · rw [projBC, if_pos hlast]
      have he : entry x n = e := by
        simp [entry, cumulative, x, Fin.ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_self n)]
      have hje : j = Fin.last d.rank := Fin.ext (hlast.trans hn)
      rw [he, hje]
      cases isB <;> simp [scaleBC, e]
    · have hjU : j.val ≤ n := by have := j.isLt; omega
      rw [projBC, if_neg hlast]
      dsimp [x]
      rw [difference_cumulative _ _ _ hjU hj]
      have he : Fin.ofNat (d.rank + 1) j.val = j :=
        Fin.ext (Nat.mod_eq_of_lt j.isLt)
      change 2 * v j = 2 * v (Fin.ofNat (d.rank + 1) j.val)
      rw [he]
  have he := hw x v hx i hi
  have hP : P (flip Finset.univ x) i = -P x i := by
    simp only [P, projBC, difference, entry, flip_apply, Finset.mem_univ, if_true]
    split_ifs <;> ring
  rw [hP, ← hx i hi] at he
  have hopen : opposite d i = i := by
    cases isB <;> exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [hopen]
  change wordAction d w v i = -v i
  omega
private theorem flip_union {n : ℕ} {S T : Finset (Fin n)} (h : Disjoint S T) :
    flip (S ∪ T) = flip S * flip T := by
  ext x i : 2
  simp only [Equiv.Perm.mul_apply, flip_apply, Finset.mem_union]
  by_cases hs : i ∈ S
  · have ht : i ∉ T := fun ht => Finset.disjoint_left.mp h hs ht
    simp [hs, ht]
  · simp [hs]

private theorem flip_even {n : ℕ} (P : Submonoid (Equiv.Perm (Fin n → ℤ)))
    (hp : ∀ p, permute p ∈ P) {a b : Fin n} (hab : a ≠ b) (hbase : flip {a,b} ∈ P)
    (S : Finset (Fin n)) (hS : Even S.card) : flip S ∈ P := by
  have hpair (i j : Fin n) (hij : i ≠ j) : flip {i,j} ∈ P := by
    let q := Equiv.swap a i
    let p := Equiv.swap (q b) j * q
    have hqa : q a = i := Equiv.swap_apply_left _ _
    have hqb : q b ≠ i := fun he => hab (q.injective (hqa.trans he.symm))
    have hpa : p a = i := by
      change Equiv.swap (q b) j (q a) = i
      rw [hqa, Equiv.swap_apply_of_ne_of_ne hqb.symm hij]
    have hpb : p b = j := Equiv.swap_apply_left _ _
    have hm := mul_mem (mul_mem (hp p) hbase) (hp p⁻¹)
    rw [flip_conj, Finset.map_insert, Finset.map_singleton,
      Equiv.toEmbedding_apply, Equiv.toEmbedding_apply, hpa, hpb] at hm
    exact hm
  induction S using Finset.strongInductionOn
  rename_i S ih
  by_cases hempty : S = ∅
  · subst S
    have he : flip (∅ : Finset (Fin n)) = 1 := by
      ext x i : 2
      simp [flip_apply]
    simpa [he] using one_mem P
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    have hcard : 1 < S.card := by
      have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hempty)
      obtain ⟨m, hm⟩ := hS
      omega
    have hne : (S.erase i).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hi]
      omega)
    obtain ⟨j, hj⟩ := hne
    obtain ⟨hji, hjS⟩ := Finset.mem_erase.mp hj
    let T := (S.erase i).erase j
    have ht : T ⊂ S := lt_of_le_of_lt (Finset.erase_subset _ _) (Finset.erase_ssubset hi)
    have hT : Even T.card := by
      dsimp [T]
      rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem hi]
      obtain ⟨m, hm⟩ := hS
      exact ⟨m-1, by omega⟩
    have hd : Disjoint ({i,j} : Finset (Fin n)) T := by
      simp [T, Finset.disjoint_left, Finset.mem_erase]
    have he : ({i,j} : Finset (Fin n)) ∪ T = S := by
      ext x
      simp [T, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      by_cases hxi : x = i
      · subst x
        simp [hi]
      · by_cases hxj : x = j
        · subst x
          simp [hjS]
        · simp [hxi, hxj]
    rw [← he, flip_union hd]
    exact mul_mem (hpair i j hji.symm) (ih T ht hT)

private def projD {n : ℕ} (x : Fin (n + 1) → ℤ) (i : ℕ) : ℤ :=
  if i = n + 1 then -(entry x n + entry x (n - 1)) else difference x i

private theorem cartan_D_swap (k : ℕ) (s i : Node (.D k)) (hs : s.val ≠ 0)
    (hsU : s.val < k+4) (hi : i.val ≠ 0) :
    cartan (.D k) s i =
      if i.val = k+4 then (if s.val = k+2 then -1 else 0)
      else adjacentCoeff s.val i.val := by
  by_cases he : s = i
  · subst i
    simp [cartan, AffineType.exponent, adjacentCoeff, Nat.ne_of_lt hsU]
  · have hv : s.val ≠ i.val := fun h => he (Fin.ext h)
    have hmin : min s.val i.val ≠ 0 := by omega
    have hiU : i.val ≤ k+4 := Nat.le_of_lt_succ i.isLt
    simp only [cartan, AffineType.exponent, if_neg he, AffineType.edgeLabel, hmin,
      false_and, false_or, adjacentCoeff, if_neg hv]
    split_ifs <;> first | rfl | omega

private theorem cartan_D_last (k : ℕ) (s i : Node (.D k)) (hs : s.val = k+4)
    (hi : i.val ≠ 0) :
    cartan (.D k) s i =
      if i.val = k+4 then 2 else if i.val = k+2 then -1 else 0 := by
  by_cases h : s = i
  · subst i
    simp [cartan, AffineType.exponent, hs]
  · have hiU : i.val ≤ k+4 := Nat.le_of_lt_succ i.isLt
    have hle : i.val ≤ s.val := by omega
    have hne : i.val ≠ k+4 := fun hh => h (Fin.ext (hs.trans hh.symm))
    have hm : min s.val i.val = i.val := min_eq_right hle
    have hx : max s.val i.val = s.val := max_eq_left hle
    have hm' : min (k + 4) i.val = i.val := min_eq_right hiU
    simp [cartan, AffineType.exponent, h, AffineType.edgeLabel, hi, hs, hne, hiU]
    split_ifs <;> rfl

private theorem entry_flip_pair {n : ℕ} (hn : n ≠ 0) (x : Fin (n + 1) → ℤ)
    (j : Fin n) (hj : j.val + 1 = n) (i : ℕ) (hi : i ≤ n) :
    entry (flip {j.castSucc, j.succ} x) i =
      if i = n - 1 ∨ i = n then -entry x i else entry x i := by
  simp [entry, flip_apply, Fin.ext_iff, Fin.ofNat,
    Nat.mod_eq_of_lt (show i < n+1 by omega), show n-1 = j.val by omega, hj]

private theorem opposition_D (k : ℕ) :
    ∃ w : List (Node (.D k)), (∀ s ∈ w, s.val ≠ 0) ∧ ∀ v i, i.val ≠ 0 →
      wordAction (.D k) w v i = -v (opposite (.D k) i) := by
  let d := AffineType.D k
  let n := k+3
  let P : (Fin (n + 1) → ℤ) → Point d := fun x i => projD x i.val
  let R := realizes d 2 P
  have hn : n ≠ 0 := by dsimp [n]; omega
  have hp (p : Equiv.Perm (Fin (n + 1))) : permute p ∈ R := by
    apply realizes_swaps
    intro j
    have hj := j.isLt
    let s : Node d := ⟨j.val + 1, by simpa [d, AffineType.rank] using
      (show j.val + 1 < k+4+1 by dsimp [n] at hj; omega)⟩
    have hs : s.val ≠ 0 := by simp [s]
    have hsU : s.val < k+4 := by dsimp [s, n] at *; omega
    change ∃ w, _
    refine ⟨[s], fun a ha => (List.mem_singleton.mp ha).symm ▸ hs, ?_⟩
    intro x v hx i hi
    change 2 * reflect d s v i = _
    have hx' : 2 * v s = difference x (j.val + 1) := by
      simpa [P, projD, s, show j.val ≠ n by omega] using hx s hs
    rw [reflect, mul_sub, mul_left_comm, hx', hx i hi, cartan_D_swap k s i hs hsU hi]
    by_cases hlast : i.val = n + 1
    · have he : i.val = k+4 := hlast
      rw [if_pos he]
      simp only [P, projD, if_pos hlast]
      rw [entry_swap _ j n (by omega), entry_swap _ j (n-1) (by omega)]
      change - (entry x n + entry x (n-1)) -
        (if j.val + 1 = k+2 then -1 else 0) * difference x (j.val + 1) = _
      by_cases hn1 : j.val + 1 = n
      · have hje : n-1 = j.val := by omega
        simp only [if_neg (show n ≠ k+2 by dsimp [n]; omega),
          if_neg (show n ≠ j.val by omega), if_pos hn1.symm, if_pos hje, hn1, if_true]
        have hef : entry x (n-1) = entry x j.val := congrArg (entry x) hje
        rw [hef]
        ring
      · by_cases hn2 : j.val + 2 = n
        · have hje : n-1 = j.val+1 := by omega
          simp only [if_pos (show j.val+1 = k+2 by dsimp [n] at hn2; omega),
            if_neg (show n ≠ j.val by omega), if_neg (Ne.symm hn1), if_neg (show n-1 ≠ j.val by omega),
            if_pos hje, difference, Nat.add_sub_cancel]
          have hef : entry x (n-1) = entry x (j.val+1) := congrArg (entry x) hje
          rw [hef]
          ring
        · have ha : j.val + 1 ≠ k+2 := by dsimp [n] at hn2; omega
          simp only [if_neg ha, if_neg (show n ≠ j.val by omega), if_neg (Ne.symm hn1),
            if_neg (show n-1 ≠ j.val by omega), if_neg (show n-1 ≠ j.val+1 by omega)]
          ring
    · have hiU : i.val ≤ n := by have := i.isLt; change i.val < k+4+1 at this; omega
      rw [if_neg (show i.val ≠ k+4 from hlast)]
      simp only [P, projD, if_neg hlast]
      exact (difference_swap x j i.val hiU hi).symm
  let j : Fin n := ⟨n-1, by omega⟩
  have hj : j.val + 1 = n := by dsimp [j]; omega
  let pair : Finset (Fin (n + 1)) := {j.castSucc,j.succ}
  have hflipSwap : flip pair * permute (Equiv.swap j.castSucc j.succ) ∈ R := by
    let s : Node d := ⟨k+4, by simp [d, AffineType.rank]⟩
    have hs : s.val ≠ 0 := by simp [s]
    change ∃ w, _
    refine ⟨[s], fun a ha => (List.mem_singleton.mp ha).symm ▸ hs, ?_⟩
    intro x v hx i hi
    have hiU : i.val ≤ n+1 := by have := i.isLt; change i.val < k+4+1 at this; omega
    have hx' : 2 * v s = -(entry x n + entry x (n-1)) := by
      simpa [P, projD, s, n] using hx s hs
    change 2 * reflect d s v i = projD (flip pair (permute _ x)) i.val
    rw [reflect, mul_sub, mul_left_comm, hx', hx i hi, cartan_D_last k s i rfl hi]
    by_cases hlast : i.val = n+1
    · have hlast' : i.val = k+4 := hlast
      simp only [P, projD, if_pos hlast, if_pos hlast']
      dsimp [pair]
      rw [entry_flip_pair hn _ j hj n (by omega),
        entry_flip_pair hn _ j hj (n-1) (by omega), entry_swap _ j n (by omega),
        entry_swap _ j (n-1) (by omega)]
      simp [hj, show n ≠ j.val by omega, show n-1 = j.val by omega]
      ring
    · have hlast' : i.val ≠ k+4 := hlast
      have hiU' : i.val ≤ n := by omega
      simp only [P, projD, if_neg hlast, if_neg hlast', difference]
      dsimp [pair]
      rw [entry_flip_pair hn _ j hj _ hiU', entry_flip_pair hn _ j hj _ (by omega),
        entry_swap _ j _ hiU', entry_swap _ j _ (by omega)]
      have hn1 : j.val = n-1 := rfl
      by_cases hnear : i.val = n
      · simp only [if_neg (show i.val ≠ k+2 by dsimp [n] at hnear; omega),
          if_pos (show i.val = n-1 ∨ i.val = n from Or.inr hnear),
          if_pos (show i.val-1 = n-1 ∨ i.val-1 = n from Or.inl (by omega)),
          if_neg (show i.val ≠ j.val by omega), if_pos (show i.val = j.val+1 by omega),
          if_pos (show i.val-1 = j.val by omega)]
        have he₁ : entry x i.val = entry x (j.val+1) := congrArg (entry x) (by omega)
        have he₂ : entry x (i.val-1) = entry x j.val := congrArg (entry x) (by omega)
        rw [he₁, he₂]
        ring
      · by_cases hnear' : i.val = n-1
        · simp only [if_pos (show i.val = k+2 by dsimp [n] at hnear'; omega),
            if_pos (show i.val = n-1 ∨ i.val = n from Or.inl hnear'),
            if_neg (show ¬(i.val-1 = n-1 ∨ i.val-1 = n) by omega),
            if_pos (show i.val = j.val by omega), if_neg (show i.val-1 ≠ j.val by omega),
            if_neg (show i.val-1 ≠ j.val+1 by omega)]
          have he₁ : entry x n = entry x (j.val+1) := congrArg (entry x) hj.symm
          have he₂ : entry x (n-1) = entry x i.val := congrArg (entry x) hnear'.symm
          rw [he₁, he₂]
          ring
        · simp only [if_neg (show i.val ≠ k+2 by dsimp [n] at hnear'; omega),
            if_neg (show ¬(i.val = n-1 ∨ i.val = n) by omega),
            if_neg (show ¬(i.val-1 = n-1 ∨ i.val-1 = n) by omega),
            if_neg (show i.val ≠ j.val by omega), if_neg (show i.val ≠ j.val+1 by omega),
            if_neg (show i.val-1 ≠ j.val by omega), if_neg (show i.val-1 ≠ j.val+1 by omega)]
          ring
  have hflip : flip pair ∈ R := by
    have h := mul_mem hflipSwap (hp (Equiv.swap j.castSucc j.succ)⁻¹)
    rwa [map_inv, mul_inv_cancel_right] at h
  let S : Finset (Fin (n + 1)) := if k % 2 = 1 then Finset.univ.erase (Fin.last n) else Finset.univ
  have hS : Even S.card := by
    dsimp [S]
    split_ifs with h
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      exact ⟨(k+3)/2, by dsimp [n]; omega⟩
    · rw [Finset.card_univ, Fintype.card_fin]
      exact ⟨(k+4)/2, by dsimp [n]; omega⟩
  obtain ⟨w, hfinite, hw⟩ := flip_even R hp
    (show j.castSucc ≠ j.succ from fun he => by have := congrArg Fin.val he; simp at this)
    hflip S hS
  refine ⟨w, hfinite, fun v i hi => ?_⟩
  let b (j : ℕ) := 2 * v (Fin.ofNat (k+5) j)
  let e := -v (Fin.last (k+4)) + v (Fin.ofNat (k+5) n)
  let x : Fin (n + 1) → ℤ := cumulative b (e - ∑ a ∈ Finset.range n, b (a+1))
  have hxlast : entry x n = e := by
    simp [entry, cumulative, x, Fin.ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_self n)]
  have hxdiff (a : ℕ) (ha : a ≤ n) (ha0 : a ≠ 0) :
      difference x a = b a :=
    difference_cumulative _ _ _ ha ha0
  have hx (a : Node d) (ha : a.val ≠ 0) : 2 * v a = P x a := by
    change _ = projD x a.val
    by_cases hlast : a.val = n+1
    · rw [projD, if_pos hlast]
      have hh := hxdiff n le_rfl hn
      rw [difference, hxlast] at hh
      have hae : a = Fin.last (k+4) := Fin.ext hlast
      rw [hae, hxlast]
      dsimp [b, e] at hh ⊢
      omega
    · have haU : a.val ≤ n := by have := a.isLt; change a.val < k+5 at this; omega
      rw [projD, if_neg hlast, hxdiff _ haU ha]
      have he : Fin.ofNat (k+5) a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      change 2 * v a = 2 * v (Fin.ofNat (k + 5) a.val)
      rw [he]
  have hproj : P (flip S x) i = -P x (opposite d i) := by
    have hiU : i.val ≤ n+1 := by have := i.isLt; change i.val < k+5 at this; omega
    have hO (j : Node d) : (opposite d j).val =
        if k % 2 = 1 ∧ j.val = n then n+1 else
          if k % 2 = 1 ∧ j.val = n+1 then n else j.val := by
      have hjU : j.val < k+5 := j.isLt
      simp only [d, opposite, Fin.ofNat, AffineType.rank, n]
      split_ifs <;> exact Nat.mod_eq_of_lt (by omega)
    have hentry (a : ℕ) (ha : a ≤ n) :
        entry (flip S x) a = if k % 2 = 1 ∧ a = n then entry x a else -entry x a := by
      dsimp [S]
      by_cases hk : k%2=1
      · simp [hk, entry, flip_apply, Finset.mem_erase, Fin.ext_iff, Fin.ofNat,
          Nat.mod_eq_of_lt (show a < n+1 by omega)]
      · simp [hk, entry, flip_apply]
    change projD (flip S x) i.val = -projD x (opposite d i).val
    rw [hO i]
    by_cases hilast : i.val = n+1
    · simp only [projD, if_pos hilast]
      rw [hentry n le_rfl, hentry (n-1) (by omega)]
      have hn' : n-1 ≠ n := by omega
      by_cases hk : k % 2 = 1
      · simp [hk, hilast, show n+1 ≠ n by omega, show n ≠ n+1 by omega, hn', difference]
        ring
      · simp [hk, hilast]
        ring
    · have hiU' : i.val ≤ n := by omega
      simp only [projD, if_neg hilast, difference]
      rw [hentry _ hiU', hentry _ (by omega)]
      have hprev : i.val-1 ≠ n := by omega
      by_cases hin : i.val = n
      · by_cases hk : k%2=1
        · simp [hk, hin, show n-1 ≠ n by omega]
        · simp [hk, hilast] <;> ring
      · simp [hin, hprev, hilast] <;> ring
  have hiop : (opposite d i).val ≠ 0 := by
    have hiU : i.val < k+5 := i.isLt
    simp only [d, opposite, Fin.ofNat, AffineType.rank]
    split_ifs <;> rw [Nat.mod_eq_of_lt (by omega)] <;> omega
  have he := hw x v hx i hi
  rw [hproj, ← hx _ hiop] at he
  change wordAction d w v i = -v (opposite d i)
  omega
private def reflectLinear (d : AffineType) (s : Node d) : Point d →ₗ[ℤ] Point d where
  toFun := reflect d s
  map_add' u v := by
    funext i
    simp only [reflect, Pi.add_apply]
    ring
  map_smul' a v := by
    funext i
    simp only [reflect, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    ring

private def wordLinear (d : AffineType) : List (Node d) → Point d →ₗ[ℤ] Point d
  | [] => LinearMap.id
  | s :: w => (reflectLinear d s).comp (wordLinear d w)

private theorem wordLinear_apply (d : AffineType) (w : List (Node d)) (v : Point d) :
    wordLinear d w v = wordAction d w v := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    change reflect d s (wordLinear d w v) = reflect d s (wordAction d w v)
    rw [ih]

private def packed (d : AffineType) (w : List (Node d)) (v : Vector ℤ (d.rank + 1)) :
    Vector ℤ (d.rank + 1) :=
  w.foldr (fun s u => Vector.ofFn fun i => u.get i - cartan d s i * u.get s) v

private theorem packed_get (d : AffineType) (w : List (Node d))
    (v : Vector ℤ (d.rank + 1)) (i : Node d) :
    (packed d w v).get i = wordAction d w v.get i := by
  induction w generalizing i with
  | nil => rfl
  | cons s w ih =>
    change (Vector.ofFn fun j => (packed d w v).get j -
      cartan d s j * (packed d w v).get s).get i = _
    rw [Vector.get_ofFn, ih i, ih s]
    rfl

private theorem wordLinear_append (d : AffineType) (w u : List (Node d)) :
    wordLinear d (w ++ u) = (wordLinear d w).comp (wordLinear d u) := by
  ext v i
  simp only [LinearMap.comp_apply, wordLinear_apply, wordAction, List.foldr_append]

private theorem wordLinear_of_entries {d : AffineType} {w : List (Node d)}
    {m : Matrix (Node d) (Node d) ℤ}
    (h : ∀ i j, (packed d w (Vector.ofFn fun k => if k = j then 1 else 0)).get i = m i j) :
    wordLinear d w = m.toLin' := by
  apply (Pi.basisFun ℤ (Node d)).ext
  intro j
  funext i
  rw [Pi.basisFun_apply, Matrix.toLin'_apply, Matrix.mulVec_single_one, Matrix.col_apply,
    wordLinear_apply]
  have hj := h i j
  rw [packed_get] at hj
  have hf : (Vector.ofFn (fun k : Node d => if k = j then (1 : ℤ) else 0)).get =
      Pi.single j 1 := by
    funext k
    simp [Vector.get_ofFn, Pi.single_apply]
  rw [hf] at hj
  exact hj

private theorem opposition_of_matrix {d : AffineType} {w : List (Node d)}
    {m : Matrix (Node d) (Node d) ℤ}
    (h : wordLinear d w = m.toLin')
    (hm : ∀ i j, i.val ≠ 0 → m i j = if opposite d i = j then -1 else 0) :
    ∀ v i, i.val ≠ 0 → wordAction d w v i = -v (opposite d i) := by
  intro v i hi
  rw [← wordLinear_apply, h, Matrix.toLin'_apply]
  change ∑ j : Node d, m i j * v j = -v (opposite d i)
  simp [hm i _ hi, ite_mul]

private def e6block : List (Node .E6) := [1, 4, 6, 2, 3, 5]

private def e6m1 : Matrix (Node .E6) (Node .E6) ℤ :=
  Matrix.of ![![1,0,1,0,0,0,0],
    ![0,-1,0,-1,0,0,0],
    ![0,0,0,1,1,1,0],
    ![0,1,1,1,1,1,0],
    ![0,0,-1,-1,-1,-1,0],
    ![0,0,1,1,1,1,1],
    ![0,0,0,0,0,-1,-1]]

private def e6m2 : Matrix (Node .E6) (Node .E6) ℤ :=
  Matrix.of ![![1,0,1,1,1,1,0],
    ![0,0,-1,0,-1,-1,0],
    ![0,1,1,1,1,1,1],
    ![0,0,1,1,2,2,1],
    ![0,-1,-1,-2,-2,-2,-1],
    ![0,1,1,2,2,1,0],
    ![0,0,-1,-1,-1,0,0]]

private def e6m4 : Matrix (Node .E6) (Node .E6) ℤ :=
  Matrix.of ![![1,1,3,3,4,3,1],
    ![0,-1,-1,-1,-1,0,0],
    ![0,1,0,1,1,1,1],
    ![0,1,1,1,2,1,0],
    ![0,-1,-1,-2,-3,-2,-1],
    ![0,0,1,1,2,1,1],
    ![0,0,-1,0,-1,-1,-1]]

private def e6m6 : Matrix (Node .E6) (Node .E6) ℤ :=
  Matrix.of ![![1,2,4,4,6,4,2],
    ![0,0,0,0,0,0,-1],
    ![0,0,-1,0,0,0,0],
    ![0,0,0,0,0,-1,0],
    ![0,0,0,0,-1,0,0],
    ![0,0,0,-1,0,0,0],
    ![0,-1,0,0,0,0,0]]

private theorem e6m1_ok : wordLinear .E6 ((List.replicate 1 e6block).flatten) = e6m1.toLin' := by
  change wordLinear .E6 e6block = _
  apply wordLinear_of_entries
  intro i j
  change Fin 7 at i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem e6m1_mul_1 : e6m1 * e6m1 = e6m2 := by
  ext i j
  change Fin 7 at i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem e6m2_ok :
    wordLinear .E6 ((List.replicate 2 e6block).flatten) = e6m2.toLin' := by
  change wordLinear .E6 (((List.replicate 1 e6block).flatten) ++
    ((List.replicate 1 e6block).flatten)) = _
  simp only [wordLinear_append, e6m1_ok]
  rw [← Matrix.toLin'_mul, e6m1_mul_1]

private theorem e6m2_mul_2 : e6m2 * e6m2 = e6m4 := by
  ext i j
  change Fin 7 at i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem e6m4_ok :
    wordLinear .E6 ((List.replicate 4 e6block).flatten) = e6m4.toLin' := by
  change wordLinear .E6 (((List.replicate 2 e6block).flatten) ++
    ((List.replicate 2 e6block).flatten)) = _
  simp only [wordLinear_append, e6m2_ok]
  rw [← Matrix.toLin'_mul, e6m2_mul_2]

private theorem e6m4_mul_2 : e6m4 * e6m2 = e6m6 := by
  ext i j
  change Fin 7 at i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem e6m6_ok :
    wordLinear .E6 ((List.replicate 6 e6block).flatten) = e6m6.toLin' := by
  change wordLinear .E6 (((List.replicate 4 e6block).flatten) ++
    ((List.replicate 2 e6block).flatten)) = _
  simp only [wordLinear_append, e6m4_ok, e6m2_ok]
  rw [← Matrix.toLin'_mul, e6m4_mul_2]

private theorem opposition_E6 :
    ∃ w : List (Node .E6), (∀ s ∈ w, s.val ≠ 0) ∧ ∀ v i, i.val ≠ 0 →
      wordAction .E6 w v i = -v (opposite .E6 i) := by
  refine ⟨(List.replicate 6 e6block).flatten, ?_, ?_⟩
  · decide +kernel
  · apply opposition_of_matrix e6m6_ok
    intro i j hi
    change Fin 7 at i j
    fin_cases i <;> fin_cases j <;> first | contradiction | decide +kernel

private def e7block : List (Node .E7) := [1, 4, 6, 2, 3, 5, 7]

private def e7m1 : Matrix (Node .E7) (Node .E7) ℤ :=
  Matrix.of ![![1,1,0,1,0,0,0,0],
    ![0,-1,0,-1,0,0,0,0],
    ![0,0,0,1,1,1,0,0],
    ![0,1,1,1,1,1,0,0],
    ![0,0,-1,-1,-1,-1,0,0],
    ![0,0,1,1,1,1,1,1],
    ![0,0,0,0,0,-1,-1,-1],
    ![0,0,0,0,0,1,1,0]]

private def e7m2 : Matrix (Node .E7) (Node .E7) ℤ :=
  Matrix.of ![![1,1,1,1,1,1,0,0],
    ![0,0,-1,0,-1,-1,0,0],
    ![0,1,1,1,1,1,1,1],
    ![0,0,1,1,2,2,1,1],
    ![0,-1,-1,-2,-2,-2,-1,-1],
    ![0,1,1,2,2,2,1,0],
    ![0,0,-1,-1,-1,-1,-1,0],
    ![0,0,1,1,1,0,0,0]]

private def e7m4 : Matrix (Node .E7) (Node .E7) ℤ :=
  Matrix.of ![![1,2,2,3,3,3,2,1],
    ![0,-1,-1,-1,-1,-1,-1,0],
    ![0,1,1,2,2,1,1,1],
    ![0,1,2,2,3,2,1,0],
    ![0,-1,-2,-3,-4,-3,-2,-1],
    ![0,1,1,2,3,3,2,1],
    ![0,-1,-1,-1,-2,-2,-1,-1],
    ![0,0,1,0,1,1,1,1]]

private def e7m8 : Matrix (Node .E7) (Node .E7) ℤ :=
  Matrix.of ![![1,3,4,6,8,6,4,2],
    ![0,0,0,-1,-1,0,0,0],
    ![0,0,1,0,1,0,0,0],
    ![0,1,0,1,1,0,0,0],
    ![0,-1,-1,-1,-2,-1,-1,0],
    ![0,0,0,0,1,1,1,0],
    ![0,0,0,0,-1,-1,-1,-1],
    ![0,0,0,0,0,0,1,1]]

private def e7m9 : Matrix (Node .E7) (Node .E7) ℤ :=
  Matrix.of ![![1,4,4,6,8,6,4,2],
    ![0,-1,0,0,0,0,0,0],
    ![0,0,-1,0,0,0,0,0],
    ![0,0,0,-1,0,0,0,0],
    ![0,0,0,0,-1,0,0,0],
    ![0,0,0,0,0,-1,0,0],
    ![0,0,0,0,0,0,-1,0],
    ![0,0,0,0,0,0,0,-1]]

private theorem e7m1_ok : wordLinear .E7 ((List.replicate 1 e7block).flatten) = e7m1.toLin' := by
  change wordLinear .E7 e7block = _
  apply wordLinear_of_entries
  intro i j
  change Fin 8 at i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem e7m1_mul_1 : e7m1 * e7m1 = e7m2 := by
  ext i j
  change Fin 8 at i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem e7m2_ok :
    wordLinear .E7 ((List.replicate 2 e7block).flatten) = e7m2.toLin' := by
  change wordLinear .E7 (((List.replicate 1 e7block).flatten) ++
    ((List.replicate 1 e7block).flatten)) = _
  simp only [wordLinear_append, e7m1_ok]
  rw [← Matrix.toLin'_mul, e7m1_mul_1]

private theorem e7m2_mul_2 : e7m2 * e7m2 = e7m4 := by
  ext i j
  change Fin 8 at i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem e7m4_ok :
    wordLinear .E7 ((List.replicate 4 e7block).flatten) = e7m4.toLin' := by
  change wordLinear .E7 (((List.replicate 2 e7block).flatten) ++
    ((List.replicate 2 e7block).flatten)) = _
  simp only [wordLinear_append, e7m2_ok]
  rw [← Matrix.toLin'_mul, e7m2_mul_2]

private theorem e7m4_mul_4 : e7m4 * e7m4 = e7m8 := by
  ext i j
  change Fin 8 at i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem e7m8_ok :
    wordLinear .E7 ((List.replicate 8 e7block).flatten) = e7m8.toLin' := by
  change wordLinear .E7 (((List.replicate 4 e7block).flatten) ++
    ((List.replicate 4 e7block).flatten)) = _
  simp only [wordLinear_append, e7m4_ok]
  rw [← Matrix.toLin'_mul, e7m4_mul_4]

private theorem e7m8_mul_1 : e7m8 * e7m1 = e7m9 := by
  ext i j
  change Fin 8 at i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem e7m9_ok :
    wordLinear .E7 ((List.replicate 9 e7block).flatten) = e7m9.toLin' := by
  change wordLinear .E7 (((List.replicate 8 e7block).flatten) ++
    ((List.replicate 1 e7block).flatten)) = _
  simp only [wordLinear_append, e7m8_ok, e7m1_ok]
  rw [← Matrix.toLin'_mul, e7m8_mul_1]

private theorem opposition_E7 :
    ∃ w : List (Node .E7), (∀ s ∈ w, s.val ≠ 0) ∧ ∀ v i, i.val ≠ 0 →
      wordAction .E7 w v i = -v (opposite .E7 i) := by
  refine ⟨(List.replicate 9 e7block).flatten, ?_, ?_⟩
  · decide +kernel
  · apply opposition_of_matrix e7m9_ok
    intro i j hi
    change Fin 8 at i j
    fin_cases i <;> fin_cases j <;> first | contradiction | decide +kernel

private def e8block : List (Node .E8) := [1, 4, 6, 8, 2, 3, 5, 7]

private def e8m1 : Matrix (Node .E8) (Node .E8) ℤ :=
  Matrix.of ![![1,0,0,0,0,0,0,1,1],
    ![0,-1,0,-1,0,0,0,0,0],
    ![0,0,0,1,1,1,0,0,0],
    ![0,1,1,1,1,1,0,0,0],
    ![0,0,-1,-1,-1,-1,0,0,0],
    ![0,0,1,1,1,1,1,1,0],
    ![0,0,0,0,0,-1,-1,-1,0],
    ![0,0,0,0,0,1,1,1,1],
    ![0,0,0,0,0,0,0,-1,-1]]

private def e8m2 : Matrix (Node .E8) (Node .E8) ℤ :=
  Matrix.of ![![1,0,0,0,0,1,1,1,1],
    ![0,0,-1,0,-1,-1,0,0,0],
    ![0,1,1,1,1,1,1,1,0],
    ![0,0,1,1,2,2,1,1,0],
    ![0,-1,-1,-2,-2,-2,-1,-1,0],
    ![0,1,1,2,2,2,1,1,1],
    ![0,0,-1,-1,-1,-1,-1,-1,-1],
    ![0,0,1,1,1,1,1,0,0],
    ![0,0,0,0,0,-1,-1,0,0]]

private def e8m4 : Matrix (Node .E8) (Node .E8) ℤ :=
  Matrix.of ![![1,1,1,2,2,2,1,1,1],
    ![0,-1,-1,-1,-1,-1,-1,-1,-1],
    ![0,1,1,2,2,2,2,1,0],
    ![0,1,2,2,3,3,2,1,1],
    ![0,-1,-2,-3,-4,-4,-3,-2,-1],
    ![0,1,2,3,4,3,2,2,1],
    ![0,-1,-2,-2,-3,-2,-1,-1,0],
    ![0,1,1,1,2,2,1,1,0],
    ![0,-1,0,-1,-1,-1,0,0,0]]

private def e8m8 : Matrix (Node .E8) (Node .E8) ℤ :=
  Matrix.of ![![1,2,4,5,7,6,4,3,2],
    ![0,0,-1,-1,-2,-2,-2,-1,0],
    ![0,1,1,2,3,3,2,1,1],
    ![0,1,2,3,4,3,3,2,1],
    ![0,-2,-3,-4,-6,-5,-4,-3,-2],
    ![0,2,3,3,5,4,3,2,1],
    ![0,-2,-2,-3,-4,-3,-2,-1,0],
    ![0,1,1,2,3,2,1,1,0],
    ![0,0,-1,-1,-2,-1,0,0,0]]

private def e8m12 : Matrix (Node .E8) (Node .E8) ℤ :=
  Matrix.of ![![1,4,6,8,11,9,7,5,3],
    ![0,-1,0,-1,-1,-1,-1,-1,-1],
    ![0,0,1,1,2,1,1,1,1],
    ![0,1,1,1,2,2,2,1,1],
    ![0,-1,-2,-2,-4,-3,-3,-2,-1],
    ![0,1,1,2,3,2,2,1,0],
    ![0,-1,-1,-2,-3,-2,-1,0,0],
    ![0,1,1,1,2,1,0,0,0],
    ![0,-1,-1,-1,-1,0,0,0,0]]

private def e8m14 : Matrix (Node .E8) (Node .E8) ℤ :=
  Matrix.of ![![1,4,6,8,12,10,8,6,3],
    ![0,0,0,-1,-1,0,0,0,0],
    ![0,0,1,0,1,0,0,0,0],
    ![0,1,0,1,1,0,0,0,0],
    ![0,-1,-1,-1,-2,-1,-1,0,0],
    ![0,0,0,0,1,1,1,0,0],
    ![0,0,0,0,-1,-1,-1,-1,-1],
    ![0,0,0,0,0,0,1,1,1],
    ![0,0,0,0,0,0,-1,-1,0]]

private def e8m15 : Matrix (Node .E8) (Node .E8) ℤ :=
  Matrix.of ![![1,4,6,8,12,10,8,6,4],
    ![0,-1,0,0,0,0,0,0,0],
    ![0,0,-1,0,0,0,0,0,0],
    ![0,0,0,-1,0,0,0,0,0],
    ![0,0,0,0,-1,0,0,0,0],
    ![0,0,0,0,0,-1,0,0,0],
    ![0,0,0,0,0,0,-1,0,0],
    ![0,0,0,0,0,0,0,-1,0],
    ![0,0,0,0,0,0,0,0,-1]]

private theorem e8m1_ok : wordLinear .E8 ((List.replicate 1 e8block).flatten) = e8m1.toLin' := by
  change wordLinear .E8 e8block = _
  apply wordLinear_of_entries
  intro i j
  change Fin 9 at i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem e8m1_mul_1 : e8m1 * e8m1 = e8m2 := by
  ext i j
  change Fin 9 at i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem e8m2_ok :
    wordLinear .E8 ((List.replicate 2 e8block).flatten) = e8m2.toLin' := by
  change wordLinear .E8 (((List.replicate 1 e8block).flatten) ++
    ((List.replicate 1 e8block).flatten)) = _
  simp only [wordLinear_append, e8m1_ok]
  rw [← Matrix.toLin'_mul, e8m1_mul_1]

private theorem e8m2_mul_2 : e8m2 * e8m2 = e8m4 := by
  ext i j
  change Fin 9 at i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem e8m4_ok :
    wordLinear .E8 ((List.replicate 4 e8block).flatten) = e8m4.toLin' := by
  change wordLinear .E8 (((List.replicate 2 e8block).flatten) ++
    ((List.replicate 2 e8block).flatten)) = _
  simp only [wordLinear_append, e8m2_ok]
  rw [← Matrix.toLin'_mul, e8m2_mul_2]

private theorem e8m4_mul_4 : e8m4 * e8m4 = e8m8 := by
  ext i j
  change Fin 9 at i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem e8m8_ok :
    wordLinear .E8 ((List.replicate 8 e8block).flatten) = e8m8.toLin' := by
  change wordLinear .E8 (((List.replicate 4 e8block).flatten) ++
    ((List.replicate 4 e8block).flatten)) = _
  simp only [wordLinear_append, e8m4_ok]
  rw [← Matrix.toLin'_mul, e8m4_mul_4]

private theorem e8m8_mul_4 : e8m8 * e8m4 = e8m12 := by
  ext i j
  change Fin 9 at i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem e8m12_ok :
    wordLinear .E8 ((List.replicate 12 e8block).flatten) = e8m12.toLin' := by
  change wordLinear .E8 (((List.replicate 8 e8block).flatten) ++
    ((List.replicate 4 e8block).flatten)) = _
  simp only [wordLinear_append, e8m8_ok, e8m4_ok]
  rw [← Matrix.toLin'_mul, e8m8_mul_4]

private theorem e8m12_mul_2 : e8m12 * e8m2 = e8m14 := by
  ext i j
  change Fin 9 at i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem e8m14_ok :
    wordLinear .E8 ((List.replicate 14 e8block).flatten) = e8m14.toLin' := by
  change wordLinear .E8 (((List.replicate 12 e8block).flatten) ++
    ((List.replicate 2 e8block).flatten)) = _
  simp only [wordLinear_append, e8m12_ok, e8m2_ok]
  rw [← Matrix.toLin'_mul, e8m12_mul_2]

private theorem e8m14_mul_1 : e8m14 * e8m1 = e8m15 := by
  ext i j
  change Fin 9 at i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem e8m15_ok :
    wordLinear .E8 ((List.replicate 15 e8block).flatten) = e8m15.toLin' := by
  change wordLinear .E8 (((List.replicate 14 e8block).flatten) ++
    ((List.replicate 1 e8block).flatten)) = _
  simp only [wordLinear_append, e8m14_ok, e8m1_ok]
  rw [← Matrix.toLin'_mul, e8m14_mul_1]

private theorem opposition_E8 :
    ∃ w : List (Node .E8), (∀ s ∈ w, s.val ≠ 0) ∧ ∀ v i, i.val ≠ 0 →
      wordAction .E8 w v i = -v (opposite .E8 i) := by
  refine ⟨(List.replicate 15 e8block).flatten, ?_, ?_⟩
  · decide +kernel
  · apply opposition_of_matrix e8m15_ok
    intro i j hi
    change Fin 9 at i j
    fin_cases i <;> fin_cases j <;> first | contradiction | decide +kernel

private def f4block : List (Node .F4) := [1, 3, 2, 4]

private def f4m1 : Matrix (Node .F4) (Node .F4) ℤ :=
  Matrix.of ![![1,1,1,0,0],
    ![0,-1,-1,0,0],
    ![0,1,2,2,2],
    ![0,0,-1,-1,-1],
    ![0,0,1,1,0]]

private def f4m2 : Matrix (Node .F4) (Node .F4) ℤ :=
  Matrix.of ![![1,1,2,2,2],
    ![0,0,-1,-2,-2],
    ![0,1,3,4,2],
    ![0,-1,-2,-2,-1],
    ![0,1,1,1,1]]

private def f4m4 : Matrix (Node .F4) (Node .F4) ℤ :=
  Matrix.of ![![1,3,5,6,4],
    ![0,-1,-1,-2,-2],
    ![0,1,2,4,2],
    ![0,-1,-2,-3,-1],
    ![0,1,1,1,0]]

private def f4m6 : Matrix (Node .F4) (Node .F4) ℤ :=
  Matrix.of ![![1,4,6,8,4],
    ![0,-1,0,0,0],
    ![0,0,-1,0,0],
    ![0,0,0,-1,0],
    ![0,0,0,0,-1]]

private theorem f4m1_ok : wordLinear .F4 ((List.replicate 1 f4block).flatten) = f4m1.toLin' := by
  change wordLinear .F4 f4block = _
  apply wordLinear_of_entries
  intro i j
  change Fin 5 at i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem f4m1_mul_1 : f4m1 * f4m1 = f4m2 := by
  ext i j
  change Fin 5 at i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem f4m2_ok :
    wordLinear .F4 ((List.replicate 2 f4block).flatten) = f4m2.toLin' := by
  change wordLinear .F4 (((List.replicate 1 f4block).flatten) ++
    ((List.replicate 1 f4block).flatten)) = _
  simp only [wordLinear_append, f4m1_ok]
  rw [← Matrix.toLin'_mul, f4m1_mul_1]

private theorem f4m2_mul_2 : f4m2 * f4m2 = f4m4 := by
  ext i j
  change Fin 5 at i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem f4m4_ok :
    wordLinear .F4 ((List.replicate 4 f4block).flatten) = f4m4.toLin' := by
  change wordLinear .F4 (((List.replicate 2 f4block).flatten) ++
    ((List.replicate 2 f4block).flatten)) = _
  simp only [wordLinear_append, f4m2_ok]
  rw [← Matrix.toLin'_mul, f4m2_mul_2]

private theorem f4m4_mul_2 : f4m4 * f4m2 = f4m6 := by
  ext i j
  change Fin 5 at i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem f4m6_ok :
    wordLinear .F4 ((List.replicate 6 f4block).flatten) = f4m6.toLin' := by
  change wordLinear .F4 (((List.replicate 4 f4block).flatten) ++
    ((List.replicate 2 f4block).flatten)) = _
  simp only [wordLinear_append, f4m4_ok, f4m2_ok]
  rw [← Matrix.toLin'_mul, f4m4_mul_2]

private theorem opposition_F4 :
    ∃ w : List (Node .F4), (∀ s ∈ w, s.val ≠ 0) ∧ ∀ v i, i.val ≠ 0 →
      wordAction .F4 w v i = -v (opposite .F4 i) := by
  refine ⟨(List.replicate 6 f4block).flatten, ?_, ?_⟩
  · decide +kernel
  · apply opposition_of_matrix f4m6_ok
    intro i j hi
    change Fin 5 at i j
    fin_cases i <;> fin_cases j <;> first | contradiction | decide +kernel

private def g2block : List (Node .G2) := [1, 2]

private def g2m1 : Matrix (Node .G2) (Node .G2) ℤ :=
  Matrix.of ![![1,0,1],
    ![0,-1,-1],
    ![0,3,2]]

private def g2m2 : Matrix (Node .G2) (Node .G2) ℤ :=
  Matrix.of ![![1,3,3],
    ![0,-2,-1],
    ![0,3,1]]

private def g2m3 : Matrix (Node .G2) (Node .G2) ℤ :=
  Matrix.of ![![1,6,4],
    ![0,-1,0],
    ![0,0,-1]]

private theorem g2m1_ok : wordLinear .G2 ((List.replicate 1 g2block).flatten) = g2m1.toLin' := by
  change wordLinear .G2 g2block = _
  apply wordLinear_of_entries
  intro i j
  change Fin 3 at i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem g2m1_mul_1 : g2m1 * g2m1 = g2m2 := by
  ext i j
  change Fin 3 at i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem g2m2_ok :
    wordLinear .G2 ((List.replicate 2 g2block).flatten) = g2m2.toLin' := by
  change wordLinear .G2 (((List.replicate 1 g2block).flatten) ++
    ((List.replicate 1 g2block).flatten)) = _
  simp only [wordLinear_append, g2m1_ok]
  rw [← Matrix.toLin'_mul, g2m1_mul_1]

private theorem g2m2_mul_1 : g2m2 * g2m1 = g2m3 := by
  ext i j
  change Fin 3 at i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem g2m3_ok :
    wordLinear .G2 ((List.replicate 3 g2block).flatten) = g2m3.toLin' := by
  change wordLinear .G2 (((List.replicate 2 g2block).flatten) ++
    ((List.replicate 1 g2block).flatten)) = _
  simp only [wordLinear_append, g2m2_ok, g2m1_ok]
  rw [← Matrix.toLin'_mul, g2m2_mul_1]

private theorem opposition_G2 :
    ∃ w : List (Node .G2), (∀ s ∈ w, s.val ≠ 0) ∧ ∀ v i, i.val ≠ 0 →
      wordAction .G2 w v i = -v (opposite .G2 i) := by
  refine ⟨(List.replicate 3 g2block).flatten, ?_, ?_⟩
  · decide +kernel
  · apply opposition_of_matrix g2m3_ok
    intro i j hi
    change Fin 3 at i j
    fin_cases i <;> fin_cases j <;> first | contradiction | decide +kernel

private theorem opposition_exists : OMA.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro d hd
  cases d with
  | A k =>
    cases k with
    | zero => exact (hd rfl).elim
    | succ k => exact opposition_A k
  | B k => exact opposition_BC true k
  | C k => exact opposition_BC false k
  | D k => exact opposition_D k
  | E6 => exact opposition_E6
  | E7 => exact opposition_E7
  | E8 => exact opposition_E8
  | F4 => exact opposition_F4
  | G2 => exact opposition_G2

end OMA.P_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3

theorem result : OMA.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 :=
  OMA.P_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3.opposition_exists

end Child2

namespace Child3

-- Credit: @bigdegenenergy

open OMA.S_mo_497012

namespace OMA.P_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4

private abbrev Node (d : AffineType) := Fin (d.rank + 1)
private abbrev Point (d : AffineType) := Node d → ℤ

private def isShort (d : AffineType) (i : ℕ) : Bool :=
  match d with
  | .B k => i == k + 3
  | .C k => decide (0 < i ∧ i < k + 2)
  | .F4 => decide (3 ≤ i)
  | .G2 => i == 1
  | _ => false

private def cartan (d : AffineType) (i j : Fin (d.rank + 1)) : ℤ :=
  match d.exponent i j with
  | 1 => 2
  | 3 => -1
  | 4 => if isShort d i then -2 else -1
  | 6 => if isShort d i then -3 else -1
  | _ => 0

/-- The positive null vector of the affine Cartan matrix, with affine entry one. -/
private def mark (d : AffineType) (i : ℕ) : ℤ :=
  match d with
  | .A _ => 1
  | .B _ => if i ≤ 1 then 1 else 2
  | .C k => if i = 0 ∨ i = k + 2 then 1 else 2
  | .D k => if i ≤ 1 ∨ k + 3 ≤ i then 1 else 2
  | .E6 => [1, 1, 2, 2, 3, 2, 1][i]?.getD 0
  | .E7 => [1, 2, 2, 3, 4, 3, 2, 1][i]?.getD 0
  | .E8 => [1, 2, 3, 4, 6, 5, 4, 3, 2][i]?.getD 0
  | .F4 => [1, 2, 3, 4, 2][i]?.getD 0
  | .G2 => [1, 3, 2][i]?.getD 0

private def level (d : AffineType) : ℤ :=
  ∑ j : Fin (d.rank + 1), mark d j.val

private def reflect (d : AffineType) (s : Node d) (v : Point d) : Point d :=
  fun i => v i - cartan d s i * v s

private def wordAction (d : AffineType) (w : List (Node d)) (v : Point d) : Point d :=
  w.foldr (reflect d) v

private def scale (d : AffineType) (i : Node d) : ℤ :=
  if isShort d i.val then 1 else
    match d with
    | .B _ | .C _ | .F4 => 2
    | .G2 => 3
    | _ => 1

private def mass (d : AffineType) (v : Point d) : ℤ :=
  ∑ j : Node d, mark d j.val * v j

private def dot (d : AffineType) (s : Node d) (p : Point d) : ℤ :=
  ∑ j : Node d, cartan d s j * p j

private def unit (d : AffineType) (s : Node d) : Point d :=
  fun j => if j = s then 1 else 0

private def highest (d : AffineType) : Point d :=
  fun j => if j.val = 0 then 0 else mark d j.val

private def lower (d : AffineType) (s : Node d) (p : Point d) : Point d :=
  fun j => p j - if j = s then dot d s p else 0

private def dual (d : AffineType) (p : Point d) : Point d :=
  fun i => ∑ j : Node d, scale d j * p j * cartan d j i

private def Null (d : AffineType) : Prop :=
  ∀ s, dot d s (fun j => mark d j.val) = 0

private def Symmetric (d : AffineType) : Prop :=
  ∀ s i, scale d i * cartan d i s = scale d s * cartan d s i

private def Seed (d : AffineType) : Prop :=
  ∃ s : Node d, s.val ≠ 0 ∧ scale d s = scale d 0 ∧
    ∃ w : List (Node d), w.foldl (fun p j => lower d j p) (highest d) = unit d s

private def Connected (d : AffineType) : Prop :=
  ∀ (S : Node d → Prop) (start : Node d), start.val ≠ 0 → scale d start = scale d 0 →
    S start → (∀ s t, S s → t.val ≠ 0 → cartan d s t = -1 → S t) →
      ∀ i, i.val ≠ 0 → S i

private theorem cartan_self (d : AffineType) (s : Node d) : cartan d s s = 2 := by
  simp [cartan, AffineType.exponent]

private theorem mark_zero (d : AffineType) : mark d 0 = 1 := by
  cases d <;> simp [mark]

private theorem scale_pos (d : AffineType) (s : Node d) : 0 < scale d s := by
  cases d <;> simp [scale] <;> split_ifs <;> omega

private theorem reflect_twice (d : AffineType) (s : Node d) (v : Point d) :
    reflect d s (reflect d s v) = v := by
  funext i
  simp only [reflect, cartan_self]
  ring

private theorem action_append (d : AffineType) (u w : List (Node d)) (v : Point d) :
    wordAction d (u ++ w) v = wordAction d u (wordAction d w v) := by
  simp [wordAction, List.foldr_append]

private theorem action_reverse (d : AffineType) (w : List (Node d)) (v : Point d) :
    wordAction d w.reverse (wordAction d w v) = v := by
  induction w generalizing v with
  | nil => rfl
  | cons s w ih =>
    rw [List.reverse_cons, action_append]
    change wordAction d w.reverse (reflect d s (reflect d s (wordAction d w v))) = v
    rw [reflect_twice, ih]

private theorem mass_reflect {d : AffineType} (hn : Null d) (s : Node d) (v : Point d) :
    mass d (reflect d s v) = mass d v := by
  unfold mass reflect
  simp only [mul_sub, Finset.sum_sub_distrib]
  have h : (∑ j : Node d, mark d j.val * (cartan d s j * v s)) = dot d s (fun j => mark d j.val) * v s := by
    rw [dot, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [h, hn s, zero_mul, sub_zero]

private theorem mass_action {d : AffineType} (hn : Null d) (w : List (Node d)) (v : Point d) :
    mass d (wordAction d w v) = mass d v := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    change mass d (reflect d s (wordAction d w v)) = mass d v
    rw [mass_reflect hn, ih]

private theorem dual_lower {d : AffineType} (hs : Symmetric d) (s : Node d) (p : Point d) :
    dual d (lower d s p) = reflect d s (dual d p) := by
  classical
  funext i
  have h : (∑ j : Node d, scale d j * p j * cartan d j s) = scale d s * dot d s p := by
    rw [dot, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    calc
      _ = (scale d j * cartan d j s) * p j := by ring
      _ = _ := by rw [hs]; ring
  unfold dual lower reflect
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
  have he : (∑ j : Node d, scale d j * (if j = s then dot d s p else 0) *
      cartan d j i) = scale d s * dot d s p * cartan d s i := by
    rw [Finset.sum_eq_single s]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  rw [h, he]
  ring

private theorem dual_highest {d : AffineType} (hn : Null d) (hs : Symmetric d) :
    dual d (highest d) = fun i => -(scale d 0) * cartan d 0 i := by
  classical
  funext i
  have ht : (∑ j : Node d, scale d j * mark d j.val * cartan d j i) = 0 := by
    calc
      _ = scale d i * dot d i (fun j => mark d j.val) := by
        rw [dot, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        calc
          _ = (scale d j * cartan d j i) * mark d j.val := by ring
          _ = _ := by rw [hs]; ring
      _ = 0 := by rw [hn i, mul_zero]
  have he (j : Node d) : highest d j = mark d j.val - if j = 0 then 1 else 0 := by
    by_cases hj : j = 0
    · subst j
      simp [highest, mark_zero]
    · have hv : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp [highest, hj, hv]
  simp only [dual, he, mul_sub, sub_mul, Finset.sum_sub_distrib, ht, zero_sub, neg_mul]
  congr 1
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

private theorem dual_unit {d : AffineType} (s : Node d) :
    dual d (unit d s) = fun i => scale d s * cartan d s i := by
  classical
  funext i
  unfold dual unit
  rw [Finset.sum_eq_single s]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

private theorem dual_action {d : AffineType} (hs : Symmetric d)
    (w : List (Node d)) (p : Point d) :
    dual d (w.foldl (fun p j => lower d j p) p) = wordAction d w.reverse (dual d p) := by
  induction w generalizing p with
  | nil => rfl
  | cons s w ih =>
    rw [List.foldl_cons, List.reverse_cons, action_append, ih, dual_lower hs]
    rfl

private def pair (d : AffineType) (p v : Point d) : ℤ :=
  ∑ j : Node d, p j * v j

private theorem pair_lower (d : AffineType) (s : Node d) (p v : Point d) :
    pair d (lower d s p) v = pair d p (reflect d s v) := by
  classical
  unfold pair lower reflect
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
  have he : (∑ j : Node d, (if j = s then dot d s p else 0) * v j) =
      dot d s p * v s := by
    rw [Finset.sum_eq_single s]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  rw [he]
  congr 1
  rw [dot, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem pair_action (d : AffineType) (w : List (Node d)) (p v : Point d) :
    pair d (w.foldl (fun p j => lower d j p) p) v = pair d p (wordAction d w v) := by
  induction w generalizing p with
  | nil => rfl
  | cons s w ih =>
    rw [List.foldl_cons, ih, pair_lower]
    rfl

private theorem pair_highest (d : AffineType) (v : Point d) :
    pair d (highest d) v = mass d v - v 0 := by
  classical
  have he (j : Node d) : highest d j = mark d j.val - if j = 0 then 1 else 0 := by
    by_cases hj : j = 0
    · subst j
      simp [highest, mark_zero]
    · have hv : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp [highest, hj, hv]
  simp only [pair, he, sub_mul, Finset.sum_sub_distrib, mass]
  congr 1
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

private theorem pair_unit (d : AffineType) (s : Node d) (v : Point d) :
    pair d (unit d s) v = v s := by
  classical
  unfold pair unit
  rw [Finset.sum_eq_single s]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

private theorem action_sub (d : AffineType) (w : List (Node d))
    (v q : Point d) (a : ℤ) :
    wordAction d w (fun i => v i - a * q i) =
      fun i => wordAction d w v i - a * wordAction d w q i := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    change reflect d s (wordAction d w (fun i => v i - a * q i)) =
      fun i => reflect d s (wordAction d w v) i - a * reflect d s (wordAction d w q) i
    rw [ih]
    funext i
    unfold reflect
    ring

private def LinearShift (d : AffineType) (delta : Point d) : Prop :=
  ∃ w : List (Node d), ∀ v, mass d v = level d →
    wordAction d w v = fun i => v i + delta i

private theorem seed_shift {d : AffineType} (hn : Null d) (hs : Symmetric d)
    {s : Node d} (hscale : scale d s = scale d 0) (w : List (Node d))
    (hw : w.foldl (fun p j => lower d j p) (highest d) = unit d s) :
    LinearShift d (fun i => -(level d) * cartan d s i) := by
  have hp (v : Point d) : (wordAction d w v) 0 = mass d v - v s := by
    have h := pair_action d w (highest d) v
    rw [hw, pair_unit, pair_highest, mass_action hn] at h
    omega
  have hr : wordAction d w.reverse (cartan d 0) = fun i => -cartan d s i := by
    have h := dual_action hs w (highest d)
    rw [hw, dual_unit s, hscale, dual_highest hn hs] at h
    have hh := action_sub d w.reverse (fun _ => 0) (cartan d 0) (scale d 0)
    have hz : wordAction d w.reverse (fun _ => 0) = fun _ => 0 := by
      generalize w.reverse = t
      induction t with
      | nil => rfl
      | cons j t ih =>
        change reflect d j (wordAction d t (fun _ => 0)) = _
        rw [ih]
        funext j
        simp [reflect]
    rw [hz] at hh
    simp only [zero_sub] at hh
    have harg : (fun i => -(scale d 0) * cartan d 0 i) =
        fun i => -(scale d 0 * cartan d 0 i) := by simp only [neg_mul]
    rw [harg, hh] at h
    funext i
    apply mul_left_cancel₀ (ne_of_gt (scale_pos d 0))
    have hi := congrFun h i
    rw [mul_neg]
    linarith
  refine ⟨[s] ++ w.reverse ++ [0] ++ w, fun v hv => ?_⟩
  simp only [List.append_assoc, action_append]
  change reflect d s (wordAction d w.reverse
    (reflect d 0 (wordAction d w v))) = _
  have h0 : reflect d 0 (wordAction d w v) =
      fun i => wordAction d w v i - (mass d v - v s) * cartan d 0 i := by
    funext i
    rw [reflect, hp]
    ring
  rw [h0, action_sub, action_reverse, hr, hv]
  funext i
  simp only [reflect, cartan_self]
  ring

private theorem shift_add {d : AffineType} (hn : Null d) {a b : Point d}
    (ha : LinearShift d a) (hb : LinearShift d b) :
    LinearShift d (fun i => a i + b i) := by
  obtain ⟨w, hw⟩ := ha
  obtain ⟨t, ht⟩ := hb
  refine ⟨w ++ t, fun v hv => ?_⟩
  rw [action_append, hw _ ((mass_action hn _ _).trans hv)]
  funext i
  rw [ht v hv]
  ring

private theorem shift_neg {d : AffineType} (hn : Null d) {a : Point d}
    (ha : LinearShift d a) : LinearShift d (fun i => -a i) := by
  obtain ⟨w, hw⟩ := ha
  refine ⟨w.reverse, fun v hv => ?_⟩
  have h := action_reverse d w.reverse v
  rw [List.reverse_reverse, hw _ ((mass_action hn _ _).trans hv)] at h
  funext i
  have hi := congrFun h i
  linarith

private theorem shift_mul {d : AffineType} (hn : Null d) {a : Point d}
    (ha : LinearShift d a) (b : ℤ) : LinearShift d (fun i => b * a i) := by
  have h (n : ℕ) : LinearShift d (fun i => (n : ℤ) * a i) := by
    induction n with
    | zero =>
      exact ⟨[], fun v _ => by funext i; simp [wordAction]⟩
    | succ n ih =>
      convert shift_add hn ih ha using 1
      funext i
      push_cast
      ring
  cases b with
  | ofNat n => exact h n
  | negSucc n =>
    convert shift_neg hn (h (n + 1)) using 1
    funext i
    simp [Int.negSucc_eq]
    ring

private theorem shift_step {d : AffineType} (hn : Null d) {s t : Node d}
    (hs : LinearShift d (fun i => level d * cartan d s i)) (hst : cartan d s t = -1) :
    LinearShift d (fun i => level d * cartan d t i) := by
  obtain ⟨w, hw⟩ := hs
  have hsum : LinearShift d (fun i => level d * cartan d s i + level d * cartan d t i) := by
    refine ⟨[t] ++ w ++ [t], fun v hv => ?_⟩
    simp only [List.append_assoc, action_append]
    change reflect d t (wordAction d w (reflect d t v)) = _
    rw [hw _ ((mass_reflect hn _ _).trans hv)]
    funext i
    simp only [reflect, cartan_self, hst]
    ring
  convert shift_add hn hsum (shift_neg hn ⟨w, hw⟩) using 1
  funext i
  ring

private theorem all_shifts {d : AffineType} (hn : Null d) (hs : Symmetric d)
    (he : Seed d) (hc : Connected d) (s : Node d) (hfin : s.val ≠ 0) (b : ℤ) :
    LinearShift d (fun i => level d * b * cartan d s i) := by
  obtain ⟨t, ht, hst, w, hw⟩ := he
  have hseed : LinearShift d (fun i => level d * cartan d t i) := by
    simpa only [neg_mul, neg_neg] using shift_neg hn (seed_shift hn hs hst w hw)
  have hall := hc (fun j => LinearShift d (fun i => level d * cartan d j i))
    t ht hst hseed (fun _ _ h _ hh => shift_step hn h hh) s hfin
  convert shift_mul hn hall b using 1
  funext i
  ring

private def readAt (d : AffineType) (p : Point d) (j : ℕ) : ℤ :=
  if hj : j < d.rank + 1 then p ⟨j, hj⟩ else 0

private def hit {d : AffineType} (a : ℕ) (j : Node d) : ℤ :=
  if j.val = a then 1 else 0

private def rowModel {d : AffineType} (e : List (ℕ × ℤ)) (j : Node d) : ℤ :=
  (e.map fun (a, b) => b * hit a j).sum

private def dotModel (d : AffineType) (e : List (ℕ × ℤ)) (p : Point d) : ℤ :=
  (e.map fun (a, b) => b * readAt d p a).sum

private theorem sum_hit {d : AffineType} (p : Point d) (a : ℕ) :
    (∑ j : Node d, hit a j * p j) = readAt d p a := by
  classical
  unfold readAt
  split
  next h =>
    rw [Finset.sum_eq_single (⟨a, h⟩ : Node d)]
    · simp [hit]
    · intro j _ hj
      have hv : j.val ≠ a := fun he => hj (Fin.ext he)
      simp [hit, hv]
    · simp
  next h =>
    apply Finset.sum_eq_zero
    intro j _
    have hv : j.val ≠ a := fun he => h (he ▸ j.isLt)
    simp [hit, hv]

private theorem sum_rowModel {d : AffineType} (e : List (ℕ × ℤ)) (p : Point d) :
    (∑ j : Node d, rowModel e j * p j) = dotModel d e p := by
  induction e with
  | nil => simp [rowModel, dotModel]
  | cons h e ih =>
    obtain ⟨a, b⟩ := h
    change (∑ j : Node d, (b * hit a j + rowModel e j) * p j) =
      b * readAt d p a + dotModel d e p
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, sum_hit, ih]

private theorem dot_of_row {d : AffineType} (s : Node d) (e : List (ℕ × ℤ)) (p : Point d)
    (h : ∀ j, cartan d s j = 2 * hit s.val j - rowModel e j) :
    dot d s p = 2 * p s - dotModel d e p := by
  have hv : readAt d p s.val = p s := by simp [readAt, s.isLt]
  simp only [dot, h, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum,
    sum_hit, sum_rowModel, hv]

private def aEdges (n a : ℕ) : List (ℕ × ℤ) :=
  if a = 0 then [(1, 1), (n, 1)]
  else if a = n then [(n - 1, 1), (0, 1)]
  else [(a - 1, 1), (a + 1, 1)]

private def bEdges (n a : ℕ) : List (ℕ × ℤ) :=
  if a ≤ 1 then [(2, 1)]
  else if a = 2 then [(0, 1), (1, 1), (3, 1)]
  else if a = n then [(n - 1, 2)]
  else [(a - 1, 1), (a + 1, 1)]

private def cEdges (n a : ℕ) : List (ℕ × ℤ) :=
  if a = 0 then [(1, 1)]
  else if a = n then [(n - 1, 1)]
  else [(a - 1, if a = 1 then 2 else 1), (a + 1, if a + 1 = n then 2 else 1)]

private def dEdges (n a : ℕ) : List (ℕ × ℤ) :=
  if a ≤ 1 then [(2, 1)]
  else if a = 2 then [(0, 1), (1, 1), (3, 1)] ++ (if n = 4 then [(4, 1)] else [])
  else if a + 2 = n then [(a - 1, 1), (a + 1, 1), (a + 2, 1)]
  else if n - 1 ≤ a then [(n - 2, 1)]
  else [(a - 1, 1), (a + 1, 1)]

private theorem a_row (k : ℕ) (s j : Node (.A (k + 1))) :
    cartan (.A (k + 1)) s j = 2 * hit s.val j - rowModel (aEdges (k + 2) s.val) j := by
  have hs : s.val < k + 3 := s.isLt
  have hj : j.val < k + 3 := j.isLt
  rcases le_total s.val j.val with h | h <;>
    simp only [cartan, AffineType.exponent, AffineType.edgeLabel, isShort, Fin.ext_iff,
      Nat.min_eq_left h, Nat.min_eq_right h, Nat.max_eq_left h, Nat.max_eq_right h,
      aEdges, decide_eq_true_eq, beq_iff_eq] <;>
    split_ifs <;> try omega
  all_goals
    simp only [rowModel, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, hit, decide_eq_true_eq, beq_iff_eq]
    (try split_ifs) <;> omega

private theorem b_row (k : ℕ) (s j : Node (.B k)) :
    cartan (.B k) s j = 2 * hit s.val j - rowModel (bEdges (k + 3) s.val) j := by
  have hs : s.val < k + 4 := s.isLt
  have hj : j.val < k + 4 := j.isLt
  rcases le_total s.val j.val with h | h <;>
    simp only [cartan, AffineType.exponent, AffineType.edgeLabel, isShort, Fin.ext_iff,
      Nat.min_eq_left h, Nat.min_eq_right h, Nat.max_eq_left h, Nat.max_eq_right h,
      bEdges, decide_eq_true_eq, beq_iff_eq] <;>
    split_ifs <;> try omega
  all_goals
    simp only [rowModel, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, hit, decide_eq_true_eq, beq_iff_eq]
    (try split_ifs) <;> omega

private theorem c_entry (k : ℕ) (s j : Node (.C k)) :
    cartan (.C k) s j =
      if j.val = s.val then 2
      else if j.val + 1 = s.val then -(if j.val = 0 then 2 else 1)
      else if s.val + 1 = j.val then -(if j.val = k + 2 then 2 else 1)
      else 0 := by
  have hs : s.val < k + 3 := s.isLt
  have hj : j.val < k + 3 := j.isLt
  by_cases he : j.val = s.val
  · have he' : j = s := Fin.ext he
    subst j
    simp [cartan_self]
  have hne : s ≠ j := fun he' => he (congrArg Fin.val he'.symm)
  by_cases hp : j.val + 1 = s.val
  · have ho : j.val ≤ s.val := by omega
    have hm : (AffineType.C k).exponent s j = if j.val = 0 ∨ s.val = k + 2 then 4 else 3 := by
      simp [AffineType.exponent, AffineType.edgeLabel, hne, hp,
        Nat.min_eq_right ho, Nat.max_eq_left ho]
    rw [cartan, hm]
    by_cases hz : j.val = 0
    · have hpos : 0 < s.val := by omega
      have htop : s.val < k + 2 := by omega
      simp [he, hp, hz, isShort, hpos, htop] <;> (try split_ifs) <;>
        (try simp only [Fin.ext_iff, Fin.val_zero] at *) <;> omega
    · by_cases htop : s.val = k + 2 <;> simp [he, hp, hz, htop, isShort] <;> (try split_ifs) <;>
        (try simp only [Fin.ext_iff, Fin.val_zero] at *) <;> omega
  · by_cases hn : s.val + 1 = j.val
    · have ho : s.val ≤ j.val := by omega
      have hm : (AffineType.C k).exponent s j = if s.val = 0 ∨ j.val = k + 2 then 4 else 3 := by
        simp [AffineType.exponent, AffineType.edgeLabel, hne, hn,
          Nat.min_eq_left ho, Nat.max_eq_right ho]
      rw [cartan, hm]
      by_cases htop : j.val = k + 2
      · have hpos : 0 < s.val := by omega
        have hslt : s.val < k + 2 := by omega
        simp [he, hp, hn, htop, isShort, hpos, hslt] <;> (try split_ifs) <;>
        (try simp only [Fin.ext_iff, Fin.val_zero] at *) <;> omega
      · by_cases hz : s.val = 0 <;> simp [he, hp, hn, hz, htop, isShort] <;> (try split_ifs) <;>
        (try simp only [Fin.ext_iff, Fin.val_zero] at *) <;> omega
    · have hm : (AffineType.C k).exponent s j = 2 := by
        rcases le_total s.val j.val with ho | ho <;>
          simp [AffineType.exponent, AffineType.edgeLabel, hne, hn, hp, eq_comm,
            Nat.min_eq_left ho, Nat.min_eq_right ho, Nat.max_eq_left ho, Nat.max_eq_right ho] <;> omega
      simp [cartan, hm, he, hp, hn]

private theorem c_row (k : ℕ) (s j : Node (.C k)) :
    cartan (.C k) s j = 2 * hit s.val j - rowModel (cEdges (k + 2) s.val) j := by
  have hs : s.val < k + 3 := s.isLt
  have hj : j.val < k + 3 := j.isLt
  rw [c_entry]
  by_cases he : j.val = s.val <;> by_cases hp : j.val + 1 = s.val <;>
    by_cases hn : s.val + 1 = j.val <;> try omega
  all_goals
    by_cases h0 : s.val = 0 <;> by_cases ht : s.val = k + 2 <;> try omega
  all_goals
    simp only [he, hp, hn, cEdges, h0, ht, if_true, if_false, rowModel,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hit]
    (try split_ifs) <;>
      (try simp [rowModel, hit, AffineType.rank]) <;>
      (try split_ifs) <;>
      (try simp only [Fin.ext_iff, Fin.val_zero, AffineType.rank] at *) <;> omega


private theorem d_row (k : ℕ) (s j : Node (.D k)) :
    cartan (.D k) s j = 2 * hit s.val j - rowModel (dEdges (k + 4) s.val) j := by
  have hs : s.val < k + 5 := s.isLt
  have hj : j.val < k + 5 := j.isLt
  rcases le_total s.val j.val with h | h <;>
    simp only [cartan, AffineType.exponent, AffineType.edgeLabel, isShort, Fin.ext_iff,
      Nat.min_eq_left h, Nat.min_eq_right h, Nat.max_eq_left h, Nat.max_eq_right h,
      dEdges, decide_eq_true_eq, beq_iff_eq] <;>
    split_ifs <;> try omega
  all_goals
    simp only [rowModel, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, hit, decide_eq_true_eq, beq_iff_eq]
    (try split_ifs) <;> omega

private theorem a_dot (k : ℕ) (s : Node (.A (k + 1))) (p : Point (.A (k + 1))) :
    dot (.A (k + 1)) s p = 2 * p s - dotModel (.A (k + 1)) (aEdges (k + 2) s.val) p :=
  dot_of_row s _ p (a_row k s)

private theorem b_dot (k : ℕ) (s : Node (.B k)) (p : Point (.B k)) :
    dot (.B k) s p = 2 * p s - dotModel (.B k) (bEdges (k + 3) s.val) p :=
  dot_of_row s _ p (b_row k s)

private theorem c_dot (k : ℕ) (s : Node (.C k)) (p : Point (.C k)) :
    dot (.C k) s p = 2 * p s - dotModel (.C k) (cEdges (k + 2) s.val) p :=
  dot_of_row s _ p (c_row k s)

private theorem d_dot (k : ℕ) (s : Node (.D k)) (p : Point (.D k)) :
    dot (.D k) s p = 2 * p s - dotModel (.D k) (dEdges (k + 4) s.val) p :=
  dot_of_row s _ p (d_row k s)

private theorem read_nat {d : AffineType} (p : ℕ → ℤ) (j : ℕ) (hj : j < d.rank + 1) :
    readAt d (fun i => p i.val) j = p j := by simp [readAt, hj]

private theorem lower_only {d : AffineType} {s : Node d} {p q : Point d}
    (hs : p s - dot d s p = q s) (hi : ∀ i, i ≠ s → p i = q i) :
    lower d s p = q := by
  funext i
  by_cases he : i = s
  · subst i
    simpa [lower] using hs
  · simpa [lower, he] using hi i he

private def Lowerable (d : AffineType) (p q : Point d) : Prop :=
  ∃ w : List (Node d), w.foldl (fun r j => lower d j r) p = q

private theorem lower_refl {d : AffineType} (p : Point d) : Lowerable d p p :=
  ⟨[], rfl⟩

private theorem lower_step {d : AffineType} {p q : Point d} (j : Node d)
    (h : lower d j p = q) : Lowerable d p q :=
  ⟨[j], h⟩

private theorem lower_trans {d : AffineType} {p q r : Point d}
    (h : Lowerable d p q) (h' : Lowerable d q r) : Lowerable d p r := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨t, ht⟩ := h'
  exact ⟨w ++ t, by rw [List.foldl_append, hw, ht]⟩
private theorem a_null (k : ℕ) : Null (.A (k + 1)) := by
  intro s
  have hs : s.val < k + 3 := s.isLt
  rw [a_dot]
  unfold aEdges
  split_ifs <;> simp [mark, dotModel, readAt, AffineType.rank]
  have hp : s.val - 1 < k + 1 + 1 + 1 := by omega
  have hn : s.val + 1 < k + 1 + 1 + 1 := by omega
  simp [hp, hn]

private theorem b_null (k : ℕ) : Null (.B k) := by
  intro s
  have hs : s.val < k + 4 := s.isLt
  rw [b_dot]
  unfold bEdges
  split_ifs <;> simp [mark, dotModel, readAt, AffineType.rank] <;>
    repeat' (first | omega | fail_if_no_progress simp | split) <;>
    (try split_ifs) <;> (try simp only [Fin.ext_iff, Fin.val_zero] at *) <;> omega

private theorem c_null (k : ℕ) : Null (.C k) := by
  intro s
  have hs : s.val < k + 3 := s.isLt
  rw [c_dot]
  unfold cEdges
  split_ifs <;> simp [mark, dotModel, readAt, AffineType.rank] <;>
    repeat' (first | omega | fail_if_no_progress simp | split) <;>
    (try split_ifs) <;> (try simp only [Fin.ext_iff, Fin.val_zero] at *) <;> omega

private theorem d_null (k : ℕ) : Null (.D k) := by
  intro s
  have hs : s.val < k + 5 := s.isLt
  rw [d_dot]
  unfold dEdges
  split_ifs <;> simp [mark, dotModel, readAt, AffineType.rank] <;>
    repeat' (first | omega | fail_if_no_progress simp | split) <;>
    (try split_ifs) <;> (try simp only [Fin.ext_iff, Fin.val_zero] at *) <;> omega

private theorem exponent_symm (d : AffineType) (s i : Node d) :
    d.exponent s i = d.exponent i s := by
  simp [AffineType.exponent, eq_comm (a := s) (b := i), min_comm s.val i.val, max_comm s.val i.val]

private theorem affine_symm (d : AffineType) : Symmetric d := by
  intro s i
  unfold cartan
  rw [exponent_symm d i s]
  cases d with
  | A k => simp [scale, isShort]
  | D k => simp [scale, isShort]
  | E6 => simp [scale, isShort]
  | E7 => simp [scale, isShort]
  | E8 => simp [scale, isShort]
  | F4 => fin_cases s <;> fin_cases i <;> decide +kernel
  | G2 => fin_cases s <;> fin_cases i <;> decide +kernel
  | B k =>
    have hs : s.val < k + 4 := s.isLt
    have hi : i.val < k + 4 := i.isLt
    simp [scale, isShort, AffineType.exponent, AffineType.edgeLabel, Fin.ext_iff,
      Nat.min_def, Nat.max_def]
    split_ifs <;> simp_all <;> omega
  | C k =>
    have hs : s.val < k + 3 := s.isLt
    have hi : i.val < k + 3 := i.isLt
    simp [scale, isShort, AffineType.exponent, AffineType.edgeLabel, Fin.ext_iff,
      Nat.min_def, Nat.max_def]
    split_ifs <;> simp_all <;> omega

private theorem affine_null (d : AffineType) (hd : d ≠ .A 0) : Null d := by
  cases d with
  | A k =>
    cases k with
    | zero => exact (hd rfl).elim
    | succ k => exact a_null k
  | B k => exact b_null k
  | C k => exact c_null k
  | D k => exact d_null k
  | E6 => intro s; fin_cases s <;> decide +kernel
  | E7 => intro s; fin_cases s <;> decide +kernel
  | E8 => intro s; fin_cases s <;> decide +kernel
  | F4 => intro s; fin_cases s <;> decide +kernel
  | G2 => intro s; fin_cases s <;> decide +kernel
private def cutoff (d : AffineType) (t : ℕ) : Point d :=
  fun i => if i.val < t then 0 else mark d i.val

private theorem highest_cutoff (d : AffineType) : highest d = cutoff d 1 := by
  funext i
  simp only [highest, cutoff]
  by_cases h : i.val = 0 <;> simp [h, show i.val < 1 ↔ i.val = 0 by omega]

private theorem lower_span {d : AffineType} (p : ℕ → Point d) (a b : ℕ) (hab : a ≤ b)
    (h : ∀ t, a ≤ t → t < b → Lowerable d (p t) (p (t + 1))) :
    Lowerable d (p a) (p b) := by
  have go (t : ℕ) (ht : a ≤ t) : t ≤ b → Lowerable d (p a) (p t) := by
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => lower_refl _
    | succ t ht ih => exact fun htb => lower_trans (ih (by omega)) (h t ht (by omega))
  exact go b hab le_rfl

private theorem a_seed (k : ℕ) : Seed (.A (k + 1)) := by
  let d := AffineType.A (k + 1)
  let n := k + 2
  let s : Node d := ⟨n, by simp [d, n, AffineType.rank]⟩
  have hs : s.val = n := rfl
  refine ⟨s, by simp [hs, n], rfl, ?_⟩
  have hz : cutoff d n = unit d s := by
    funext i
    have hi : i.val < n + 1 := i.isLt
    simp only [cutoff, unit, Fin.ext_iff, hs, d, mark]
    split_ifs <;> omega
  rw [highest_cutoff, ← hz]
  apply lower_span _ 1 n (by omega)
  intro t ht htn
  let j : Node d := ⟨t, by have : d.rank = n := rfl; omega⟩
  have hj : j.val = t := rfl
  apply lower_step j
  apply lower_only
  · rw [a_dot]
    simp (disch := omega) [aEdges, dotModel, readAt, cutoff, mark, AffineType.rank, hj, ← show k + 2 = n from rfl] <;>
      repeat' (first | omega | fail_if_no_progress simp [dotModel, readAt, AffineType.rank] | split | split_ifs)
  · intro i hi
    have hv : i.val ≠ t := by simpa [Fin.ext_iff, hj] using hi
    simp only [cutoff]
    split_ifs <;> omega

private theorem c_seed (k : ℕ) : Seed (.C k) := by
  let d := AffineType.C k
  let n := k + 2
  let s : Node d := ⟨n, by simp [d, n, AffineType.rank]⟩
  have hs : s.val = n := rfl
  refine ⟨s, by simp [hs, n], by simp [scale, isShort, d, hs, n], ?_⟩
  have hz : cutoff d n = unit d s := by
    funext i
    have hi : i.val < n + 1 := i.isLt
    simp only [cutoff, unit, Fin.ext_iff, hs, d, mark]
    change (if i.val < n then 0 else if i.val = 0 ∨ i.val = n then 1 else 2) = _
    split_ifs <;> omega
  rw [highest_cutoff, ← hz]
  apply lower_span _ 1 n (by omega)
  intro t ht htn
  let j : Node d := ⟨t, by have : d.rank = n := rfl; omega⟩
  have hj : j.val = t := rfl
  apply lower_step j
  apply lower_only
  · rw [c_dot]
    by_cases h : t + 1 = n <;>
      simp (disch := omega) [cEdges, dotModel, readAt, cutoff, mark, AffineType.rank, hj,
        show k + 2 = n from rfl, h] <;>
        repeat' (first | omega | fail_if_no_progress simp [dotModel, readAt, AffineType.rank] | split | split_ifs)
  · intro i hi
    have hv : i.val ≠ t := by simpa [Fin.ext_iff, hj] using hi
    simp only [cutoff]
    split_ifs <;> omega

private def front (d : AffineType) (t : ℕ) : Point d :=
  fun i => if i.val < t then 0 else if i.val = t then 1 else mark d i.val

private def pairFront (d : AffineType) (t : ℕ) : Point d :=
  fun i => if i.val = t + 1 then 1 else front d t i

private def firstFront (d : AffineType) : Point d :=
  fun i => if i.val = 1 then 1 else front d 2 i

private theorem first_left {d : AffineType} (j : Node d) (hj : j.val = 2)
    (hmark : mark d 1 = 1)
    (h : highest d j - dot d j (highest d) = 1) :
    Lowerable d (highest d) (firstFront d) := by
  apply lower_step j
  apply lower_only
  · simpa [firstFront, front, hj] using h
  · intro i hi
    have hv : i.val ≠ 2 := by simpa [Fin.ext_iff, hj] using hi
    simp only [highest, firstFront, front]
    split_ifs <;> first | omega | simpa only [*]

private theorem first_right {d : AffineType} (j : Node d) (hj : j.val = 1)
    (h : dot d j (firstFront d) = 1) :
    Lowerable d (firstFront d) (front d 2) := by
  apply lower_step j
  apply lower_only
  · simp [h, firstFront, front, hj]
  · intro i hi
    have hv : i.val ≠ 1 := by simpa [Fin.ext_iff, hj] using hi
    simp [firstFront, hv]

private theorem front_right {d : AffineType} (t : ℕ) (j : Node d) (hj : j.val = t + 1)
    (hm : mark d (t + 1) = 2) (h : dot d j (front d t) = 1) :
    Lowerable d (front d t) (pairFront d t) := by
  apply lower_step j
  apply lower_only
  · simp (disch := omega) [h, pairFront, front, hj, hm]
  · intro i hi
    have hv : i.val ≠ t + 1 := by simpa [Fin.ext_iff, hj] using hi
    simp [pairFront, hv]

private theorem front_left {d : AffineType} (t : ℕ) (j : Node d) (hj : j.val = t)
    (h : dot d j (pairFront d t) = 1) :
    Lowerable d (pairFront d t) (front d (t + 1)) := by
  apply lower_step j
  apply lower_only
  · simp (disch := omega) [h, pairFront, front, hj]
  · intro i hi
    have hv : i.val ≠ t := by simpa [Fin.ext_iff, hj] using hi
    simp only [pairFront, front]
    split_ifs <;> omega

private theorem b_seed (k : ℕ) : Seed (.B k) := by
  let d := AffineType.B k
  let n := k + 3
  let s : Node d := ⟨n - 1, by simp [d, n, AffineType.rank]⟩
  let j1 : Node d := ⟨1, by simp [d, AffineType.rank]⟩
  let j2 : Node d := ⟨2, by simp [d, AffineType.rank]⟩
  let jn : Node d := ⟨n, by simp [d, n, AffineType.rank]⟩
  have hn : k + 3 = n := rfl
  have hs : s.val = n - 1 := rfl
  have h1 : j1.val = 1 := rfl
  have h2 : j2.val = 2 := rfl
  have hN : jn.val = n := rfl
  refine ⟨s, by omega, by simp [scale, isShort, d, hs, hn]; omega, ?_⟩
  refine lower_trans (first_left j2 h2 (by simp [d, mark]) ?_) (lower_trans (first_right j1 h1 ?_) ?_)
  · rw [b_dot]
    simp (disch := omega) [d, bEdges, dotModel, readAt, highest, Fin.ext_iff, h2, mark, AffineType.rank] <;>
      repeat' (first | omega | fail_if_no_progress simp [dotModel, readAt, AffineType.rank] | split | split_ifs)
  · rw [b_dot]
    simp (disch := omega) [d, bEdges, dotModel, readAt, firstFront, front, h1, AffineType.rank] <;>
      repeat' (first | omega | fail_if_no_progress simp [dotModel, readAt, AffineType.rank] | split | split_ifs)
  refine lower_trans (lower_span (front d) 2 (n - 1) (by omega) ?_) (lower_step jn ?_)
  · intro t ht htn
    let j : Node d := ⟨t, by have : d.rank = n := rfl; omega⟩
    let j' : Node d := ⟨t + 1, by have : d.rank = n := rfl; omega⟩
    have hj : j.val = t := rfl
    have hj' : j'.val = t + 1 := rfl
    refine lower_trans (front_right t j' hj' (by simp [d, mark]; omega) ?_)
      (front_left t j hj ?_)
    · rw [b_dot]
      simp [d, bEdges, dotModel, readAt, front, mark, hj', AffineType.rank, hn,
        show ¬ t + 1 ≤ 1 by omega, show t + 1 ≠ 2 by omega, show t + 1 ≠ n by omega] <;>
        repeat' (first | omega | fail_if_no_progress simp [dotModel, readAt, AffineType.rank] | split | split_ifs)
    · rw [b_dot]
      by_cases h : t = 2 <;>
        simp (disch := omega) [d, bEdges, dotModel, readAt, front, pairFront, mark,
          hj, AffineType.rank, hn, h, show ¬ t ≤ 1 by omega, show t ≠ n by omega] <;>
          repeat' (first | omega | fail_if_no_progress simp [dotModel, readAt, AffineType.rank] | split | split_ifs)
  · apply lower_only
    · rw [b_dot]
      simp (disch := omega) [d, bEdges, dotModel, readAt, front, unit, mark, hN, hs,
        Fin.ext_iff, AffineType.rank, hn] <;>
        repeat' (first | omega | fail_if_no_progress simp [dotModel, readAt, AffineType.rank] | split | split_ifs)
    · intro i hi
      have hv : i.val ≠ n := by simpa [Fin.ext_iff, hN] using hi
      have hi' : i.val < n + 1 := i.isLt
      simp only [front, unit, hs, Fin.ext_iff]
      split_ifs <;> omega

private theorem read_pair_before {d : AffineType} {a t : ℕ} (h : a < t) (ha : a < d.rank + 1) :
    readAt d (pairFront d t) a = 0 := by
  unfold readAt
  rw [dif_pos ha]
  simp [pairFront, front, h, show a ≠ t + 1 by omega]

private theorem read_pair_next {d : AffineType} {t : ℕ} (ht : t + 1 < d.rank + 1) :
    readAt d (pairFront d t) (t + 1) = 1 := by
  unfold readAt
  rw [dif_pos ht]
  simp [pairFront]

set_option maxHeartbeats 800000 in
private theorem d_seed (k : ℕ) : Seed (.D k) := by
  let d := AffineType.D k
  let n := k + 4
  let s : Node d := ⟨n, by simp [d, n, AffineType.rank]⟩
  let j1 : Node d := ⟨1, by simp [d, AffineType.rank]⟩
  let j2 : Node d := ⟨2, by simp [d, AffineType.rank]⟩
  let jm : Node d := ⟨n - 1, by simp [d, n, AffineType.rank]⟩
  let jb : Node d := ⟨n - 2, by simp [d, n, AffineType.rank]⟩
  have hn : k + 4 = n := rfl
  have hs : s.val = n := rfl
  have h1 : j1.val = 1 := rfl
  have h2 : j2.val = 2 := rfl
  have hm : jm.val = n - 1 := rfl
  have hb : jb.val = n - 2 := rfl
  refine ⟨s, by omega, rfl, ?_⟩
  refine lower_trans (first_left j2 h2 (by simp [d, mark]) ?_) (lower_trans (first_right j1 h1 ?_) ?_)
  · rw [d_dot]
    by_cases h : k = 0 <;>
      simp (disch := omega) [d, dEdges, dotModel, readAt, highest, Fin.ext_iff, h2, mark,
        AffineType.rank, h] <;>
        repeat' (first | omega | fail_if_no_progress simp [dotModel, readAt, AffineType.rank] | split | split_ifs)
  · rw [d_dot]
    simp (disch := omega) [d, dEdges, dotModel, readAt, firstFront, front, h1, AffineType.rank] <;>
      repeat' (first | omega | fail_if_no_progress simp [dotModel, readAt, AffineType.rank] | split | split_ifs)
  let tail : Point d := fun i => if i.val = n - 2 ∨ i.val = n then 1 else 0
  refine lower_trans (lower_span (front d) 2 (n - 2) (by omega) ?_)
    (lower_trans (lower_step jm (q := tail) ?_) (lower_step jb ?_))
  · intro t ht htn
    let j : Node d := ⟨t, by have : d.rank = n := rfl; omega⟩
    let j' : Node d := ⟨t + 1, by have : d.rank = n := rfl; omega⟩
    have hj : j.val = t := rfl
    have hj' : j'.val = t + 1 := rfl
    refine lower_trans (front_right t j' hj' (by simp [d, mark, hn]; omega) ?_)
      (front_left t j hj ?_)
    · rw [d_dot]
      by_cases h : t + 1 + 2 = n <;>
        simp [d, dEdges, dotModel, readAt, front, mark, hj', AffineType.rank, hn, h,
          show ¬ t + 1 ≤ 1 by omega, show t + 1 ≠ 2 by omega, show ¬ n - 1 ≤ t + 1 by omega] <;>
          repeat' (first | omega | fail_if_no_progress simp [dotModel, readAt, AffineType.rank] | split | split_ifs)
    · rw [d_dot, hj, hn]
      change 2 * pairFront d t j - dotModel d (dEdges n t) (pairFront d t) = 1
      have hjv : pairFront d t j = 1 := by simp [pairFront, front, hj]
      have hnext : readAt d (pairFront d t) (t + 1) = 1 :=
        read_pair_next (by change t + 1 < k + 4 + 1; omega)
      by_cases h : t = 2
      · have he : dEdges n t = [(0, 1), (1, 1), (3, 1)] := by
          simp [dEdges, h, show n ≠ 4 by omega]
        have hz : readAt d (pairFront d t) 0 = 0 :=
          read_pair_before (by omega) (by change 0 < k + 4 + 1; omega)
        have ho : readAt d (pairFront d t) 1 = 0 :=
          read_pair_before (by omega) (by change 1 < k + 4 + 1; omega)
        have ht3 : readAt d (pairFront d t) 3 = 1 := by
          have h3 : t + 1 = 3 := by omega
          rw [← h3, hnext]
        rw [he]
        simp [dotModel, hjv, hz, ho, ht3]
      · have he : dEdges n t = [(t - 1, 1), (t + 1, 1)] := by
          simp [dEdges, h, show ¬ t ≤ 1 by omega, show t + 2 ≠ n by omega,
            show ¬ n - 1 ≤ t by omega]
        have hprev : readAt d (pairFront d t) (t - 1) = 0 :=
          read_pair_before (by omega) (by change t - 1 < k + 4 + 1; omega)
        rw [he]
        simp [dotModel, hjv, hprev, hnext]
  · apply lower_only
    · rw [d_dot]
      simp (disch := omega) [d, dEdges, dotModel, readAt, front, tail, mark, hm, AffineType.rank, hn] <;>
        repeat' (first | omega | fail_if_no_progress simp [dotModel, readAt, AffineType.rank] | split | split_ifs)
    · intro i hi
      have hv : i.val ≠ n - 1 := by simpa [Fin.ext_iff, hm] using hi
      have hi' : i.val < n + 1 := i.isLt
      simp only [front, tail, d, mark]
      split_ifs <;> omega
  · apply lower_only
    · rw [d_dot]
      by_cases h : k = 0 <;>
        simp (disch := omega) [d, dEdges, dotModel, readAt, tail, unit, hb, hs, Fin.ext_iff,
          AffineType.rank, hn, h] <;>
          repeat' (first | omega | fail_if_no_progress simp [dotModel, readAt, AffineType.rank] | split | split_ifs)
    · intro i hi
      have hv : i.val ≠ n - 2 := by simpa [Fin.ext_iff, hb] using hi
      simp [tail, unit, Fin.ext_iff, hv, hs]
private def nodeAt (d : AffineType) (j : ℕ) : Node d := Fin.ofNat (d.rank + 1) j

private theorem nodeAt_val (d : AffineType) (j : ℕ) (h : j < d.rank + 1) :
    (nodeAt d j).val = j := by
  change j % (d.rank + 1) = j
  exact Nat.mod_eq_of_lt h

private theorem nodeAt_self {d : AffineType} (j : Node d) : nodeAt d j.val = j :=
  Fin.ext (nodeAt_val _ _ j.isLt)

private theorem walk_up (P : ℕ → Prop) (a b : ℕ) (hab : a ≤ b) (ha : P a)
    (step : ∀ t, a ≤ t → t < b → P t → P (t + 1)) : P b := by
  have go (t : ℕ) (ht : a ≤ t) : t ≤ b → P t := by
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ha
    | succ t ht ih => exact fun htb => step t ht (by omega) (ih (by omega))
  exact go b hab le_rfl

private theorem walk_down (P : ℕ → Prop) (a b : ℕ) (hab : a ≤ b) (hb : P b)
    (step : ∀ t, a ≤ t → t < b → P (t + 1) → P t) : P a := by
  have go (t : ℕ) (ht : t ≤ b - a) : P (b - t) := by
    induction t with
    | zero => simpa using hb
    | succ t ih =>
      have he : b - (t + 1) + 1 = b - t := by omega
      exact step (b - (t + 1)) (by omega) (by omega) (he ▸ ih (by omega))
  have he : b - (b - a) = a := by omega
  exact he ▸ go (b - a) le_rfl

private theorem interval_connected (P : ℕ → Prop) (lo hi a b : ℕ)
    (hal : lo ≤ a) (hah : a ≤ hi) (hbl : lo ≤ b) (hbh : b ≤ hi) (ha : P a)
    (step : ∀ t, lo ≤ t → t < hi → (P t → P (t + 1)) ∧ (P (t + 1) → P t)) : P b := by
  by_cases h : a ≤ b
  · exact walk_up P a b h ha (fun t ht htb => (step t (by omega) (by omega)).1)
  · exact walk_down P b a (by omega) ha (fun t ht hta => (step t (by omega) (by omega)).2)

private theorem a_connected (k : ℕ) : Connected (.A (k + 1)) := by
  let d := AffineType.A (k + 1)
  let n := k + 2
  intro S s hs _ hS step i hi
  have hv (a : ℕ) (ha : a ≤ n) : (nodeAt d a).val = a := nodeAt_val d a (by
    have : d.rank = n := rfl
    omega)
  have adj (t : ℕ) (ht : 1 ≤ t) (htn : t < n) :
      cartan d (nodeAt d t) (nodeAt d (t+1)) = -1 ∧
        cartan d (nodeAt d (t+1)) (nodeAt d t) = -1 := by
    have hj := hv t (by omega)
    have hb := hv (t + 1) (by omega)
    constructor <;> rw [a_row] <;>
      simp [aEdges, rowModel, hit, hv, show k + 2 = n from rfl, hj, hb] <;>
      repeat' (first | omega | fail_if_no_progress simp [rowModel, hit, hv] | split)
  have hsl : s.val < n + 1 := s.isLt
  have hil : i.val < n + 1 := i.isLt
  have h := interval_connected (fun a => S (nodeAt d a)) 1 n s.val i.val
    (by omega) (by omega) (by omega) (by omega) (by simpa [nodeAt_self] using hS) ?_
  · simpa [nodeAt_self] using h
  · intro t ht htn
    exact ⟨fun h => step _ _ h (by rw [hv] <;> omega) (adj t ht htn).1,
      fun h => step _ _ h (by rw [hv] <;> omega) (adj t ht htn).2⟩

private theorem b_connected (k : ℕ) : Connected (.B k) := by
  let d := AffineType.B k
  let n := k + 3
  intro S s hs hl hS step i hi
  have hn : k + 3 = n := rfl
  have hv (a : ℕ) (ha : a ≤ n) : (nodeAt d a).val = a := nodeAt_val d a (by
    have : d.rank = n := rfl
    omega)
  have hsl : s.val < n + 1 := s.isLt
  have hil : i.val < n + 1 := i.isLt
  have hs' : s.val ≠ n := by
    intro h
    simp [scale, isShort, hn, h] at hl
  have adj (t : ℕ) (ht : 1 ≤ t) (htn : t < n - 1) :
      cartan d (nodeAt d t) (nodeAt d (t+1)) = -1 ∧
        cartan d (nodeAt d (t+1)) (nodeAt d t) = -1 := by
    have hj := hv t (by omega)
    have hb := hv (t + 1) (by omega)
    constructor <;> rw [b_row] <;>
      simp [bEdges, rowModel, hit, hv, hn, hj, hb] <;>
      repeat' (first | omega | fail_if_no_progress simp [rowModel, hit, hv, hn] | split)
  have core (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n - 1) : S (nodeAt d j) := by
    apply interval_connected (fun a => S (nodeAt d a)) 1 (n-1) s.val j
      (by omega) (by omega) hj hjn (by simpa [nodeAt_self] using hS)
    intro t ht htn
    exact ⟨fun h => step _ _ h (by rw [hv] <;> omega) (adj t ht htn).1,
      fun h => step _ _ h (by rw [hv] <;> omega) (adj t ht htn).2⟩
  by_cases h : i.val = n
  · have he : cartan d (nodeAt d (n - 1)) (nodeAt d n) = -1 := by
      have hj := hv (n - 1) (by omega)
      have hb := hv n le_rfl
      rw [b_row]
      simp [bEdges, rowModel, hit, hv, hn, hj, hb]
      repeat' (first | omega | fail_if_no_progress simp [rowModel, hit, hv, hn] | split)
    have hin : nodeAt d n = i := Fin.ext (by rw [hv] <;> omega)
    exact hin ▸ step _ _ (core (n-1) (by omega) le_rfl) (by rw [hv] <;> omega) he
  · simpa [nodeAt_self] using core i.val (by omega) (by omega)

private theorem c_connected (k : ℕ) : Connected (.C k) := by
  let d := AffineType.C k
  let n := k + 2
  intro S s hs hl hS step i hi
  have hn : k + 2 = n := rfl
  have hv (a : ℕ) (ha : a ≤ n) : (nodeAt d a).val = a := nodeAt_val d a (by
    have : d.rank = n := rfl
    omega)
  have hsl : s.val < n + 1 := s.isLt
  have hil : i.val < n + 1 := i.isLt
  have hs' : s.val = n := by
    by_contra h
    have hh : s.val < k + 2 := by omega
    simp [scale, isShort, hh, show 0 < s.val by omega] at hl
  have hstart : S (nodeAt d n) := by
    have he : nodeAt d n = s := Fin.ext (by rw [hv] <;> omega)
    rwa [he]
  have h := walk_down (fun a => S (nodeAt d a)) i.val n (by omega) hstart ?_
  · simpa [nodeAt_self] using h
  · intro t ht htn he
    apply step _ _ he (by rw [hv] <;> omega)
    have hj := hv t (by omega)
    have hb := hv (t + 1) (by omega)
    rw [c_row]
    simp [cEdges, rowModel, hit, hv, hn, hj, hb]
    repeat' (first | omega | fail_if_no_progress simp [rowModel, hit, hv, hn] | split)

private theorem d_connected (k : ℕ) : Connected (.D k) := by
  let d := AffineType.D k
  let n := k + 4
  intro S s hs _ hS step i hi
  have hn : k + 4 = n := rfl
  have hv (a : ℕ) (ha : a ≤ n) : (nodeAt d a).val = a := nodeAt_val d a (by
    have : d.rank = n := rfl
    omega)
  have hsl : s.val < n + 1 := s.isLt
  have hil : i.val < n + 1 := i.isLt
  have adj (t : ℕ) (ht : 1 ≤ t) (htn : t < n - 2) :
      cartan d (nodeAt d t) (nodeAt d (t+1)) = -1 ∧
        cartan d (nodeAt d (t+1)) (nodeAt d t) = -1 := by
    have hj := hv t (by omega)
    have hb := hv (t + 1) (by omega)
    constructor <;> rw [d_row] <;>
      simp [dEdges, rowModel, hit, hv, hn, hj, hb] <;>
      repeat' (first | omega | fail_if_no_progress simp [rowModel, hit, hv, hn] | split)
  have fork (j : ℕ) (hl : n - 1 ≤ j) (hh : j ≤ n) :
      cartan d (nodeAt d j) (nodeAt d (n-2)) = -1 ∧
      cartan d (nodeAt d (n-2)) (nodeAt d j) = -1 := by
    have hj := hv j hh
    have hb := hv (n - 2) (by omega)
    constructor <;> rw [d_row] <;>
      simp [dEdges, rowModel, hit, hv, hn, hj, hb] <;>
      repeat' (first | omega | fail_if_no_progress simp [rowModel, hit, hv, hn] | split)
  let start := min s.val (n - 2)
  have hstart : S (nodeAt d start) := by
    by_cases hs' : s.val ≤ n - 2
    · simpa [start, min_eq_left hs', nodeAt_self] using hS
    · rw [show start = n - 2 by dsimp [start]; omega]
      exact step _ _ (by simpa [nodeAt_self] using hS)
        (by rw [hv] <;> omega) (fork s.val (by omega) (by omega)).1
  have core (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n - 2) : S (nodeAt d j) := by
    apply interval_connected (fun a => S (nodeAt d a)) 1 (n-2) start j
      (by dsimp [start]; omega) (by dsimp [start]; omega) hj hjn hstart
    intro t ht htn
    exact ⟨fun h => step _ _ h (by rw [hv] <;> omega) (adj t ht htn).1,
      fun h => step _ _ h (by rw [hv] <;> omega) (adj t ht htn).2⟩
  by_cases h : i.val ≤ n - 2
  · simpa [nodeAt_self] using core i.val (by omega) h
  · have h' := step _ _ (core (n-2) (by omega) le_rfl)
      (by rw [hv] <;> omega) (fork i.val (by omega) (by omega)).2
    simpa [nodeAt_self] using h'
private theorem e6_seed : Seed .E6 := by
  refine ⟨(6 : Node .E6), by decide +kernel, by decide +kernel, ?_⟩
  have hbase : highest .E6 = ![0, 1, 2, 2, 3, 2, 1] := by
    funext i; change Fin 7 at i; fin_cases i <;> decide +kernel
  have hlast : unit .E6 6 = ![0, 0, 0, 0, 0, 0, 1] := by
    funext i; change Fin 7 at i; fin_cases i <;> decide +kernel
  rw [hbase, hlast]
  have h1 : Lowerable .E6 ![0, 1, 2, 2, 3, 2, 1] ![0, 1, 1, 2, 3, 2, 1] := by
    apply lower_step (2 : Node .E6)
    funext i; change Fin 7 at i; fin_cases i <;> decide +kernel
  have h2 : Lowerable .E6 ![0, 1, 1, 2, 3, 2, 1] ![0, 1, 1, 2, 2, 2, 1] := by
    apply lower_step (4 : Node .E6)
    funext i; change Fin 7 at i; fin_cases i <;> decide +kernel
  have h3 : Lowerable .E6 ![0, 1, 1, 2, 2, 2, 1] ![0, 1, 1, 1, 2, 2, 1] := by
    apply lower_step (3 : Node .E6)
    funext i; change Fin 7 at i; fin_cases i <;> decide +kernel
  have h4 : Lowerable .E6 ![0, 1, 1, 1, 2, 2, 1] ![0, 0, 1, 1, 2, 2, 1] := by
    apply lower_step (1 : Node .E6)
    funext i; change Fin 7 at i; fin_cases i <;> decide +kernel
  have h5 : Lowerable .E6 ![0, 0, 1, 1, 2, 2, 1] ![0, 0, 1, 1, 2, 1, 1] := by
    apply lower_step (5 : Node .E6)
    funext i; change Fin 7 at i; fin_cases i <;> decide +kernel
  have h6 : Lowerable .E6 ![0, 0, 1, 1, 2, 1, 1] ![0, 0, 1, 1, 1, 1, 1] := by
    apply lower_step (4 : Node .E6)
    funext i; change Fin 7 at i; fin_cases i <;> decide +kernel
  have h7 : Lowerable .E6 ![0, 0, 1, 1, 1, 1, 1] ![0, 0, 0, 1, 1, 1, 1] := by
    apply lower_step (2 : Node .E6)
    funext i; change Fin 7 at i; fin_cases i <;> decide +kernel
  have h8 : Lowerable .E6 ![0, 0, 0, 1, 1, 1, 1] ![0, 0, 0, 0, 1, 1, 1] := by
    apply lower_step (3 : Node .E6)
    funext i; change Fin 7 at i; fin_cases i <;> decide +kernel
  have h9 : Lowerable .E6 ![0, 0, 0, 0, 1, 1, 1] ![0, 0, 0, 0, 0, 1, 1] := by
    apply lower_step (4 : Node .E6)
    funext i; change Fin 7 at i; fin_cases i <;> decide +kernel
  have h10 : Lowerable .E6 ![0, 0, 0, 0, 0, 1, 1] ![0, 0, 0, 0, 0, 0, 1] := by
    apply lower_step (5 : Node .E6)
    funext i; change Fin 7 at i; fin_cases i <;> decide +kernel
  refine lower_trans h1 ?_
  refine lower_trans h2 ?_
  refine lower_trans h3 ?_
  refine lower_trans h4 ?_
  refine lower_trans h5 ?_
  refine lower_trans h6 ?_
  refine lower_trans h7 ?_
  refine lower_trans h8 ?_
  refine lower_trans h9 ?_
  exact h10

private theorem e6_connected : Connected .E6 := by
  intro S start hz hl hs step i hi
  change Fin 7 at start i
  fin_cases start
  · exact (hz rfl).elim
  · have h3 : S 3 :=
      step 1 3 hs (by decide +kernel) (by decide +kernel)
    have h4 : S 4 :=
      step 3 4 h3 (by decide +kernel) (by decide +kernel)
    have h2 : S 2 :=
      step 4 2 h4 (by decide +kernel) (by decide +kernel)
    have h5 : S 5 :=
      step 4 5 h4 (by decide +kernel) (by decide +kernel)
    have h6 : S 6 :=
      step 5 6 h5 (by decide +kernel) (by decide +kernel)
    fin_cases i <;> first | exact (hi rfl).elim | assumption
  · have h4 : S 4 :=
      step 2 4 hs (by decide +kernel) (by decide +kernel)
    have h3 : S 3 :=
      step 4 3 h4 (by decide +kernel) (by decide +kernel)
    have h5 : S 5 :=
      step 4 5 h4 (by decide +kernel) (by decide +kernel)
    have h1 : S 1 :=
      step 3 1 h3 (by decide +kernel) (by decide +kernel)
    have h6 : S 6 :=
      step 5 6 h5 (by decide +kernel) (by decide +kernel)
    fin_cases i <;> first | exact (hi rfl).elim | assumption
  · have h1 : S 1 :=
      step 3 1 hs (by decide +kernel) (by decide +kernel)
    have h4 : S 4 :=
      step 3 4 hs (by decide +kernel) (by decide +kernel)
    have h2 : S 2 :=
      step 4 2 h4 (by decide +kernel) (by decide +kernel)
    have h5 : S 5 :=
      step 4 5 h4 (by decide +kernel) (by decide +kernel)
    have h6 : S 6 :=
      step 5 6 h5 (by decide +kernel) (by decide +kernel)
    fin_cases i <;> first | exact (hi rfl).elim | assumption
  · have h2 : S 2 :=
      step 4 2 hs (by decide +kernel) (by decide +kernel)
    have h3 : S 3 :=
      step 4 3 hs (by decide +kernel) (by decide +kernel)
    have h5 : S 5 :=
      step 4 5 hs (by decide +kernel) (by decide +kernel)
    have h1 : S 1 :=
      step 3 1 h3 (by decide +kernel) (by decide +kernel)
    have h6 : S 6 :=
      step 5 6 h5 (by decide +kernel) (by decide +kernel)
    fin_cases i <;> first | exact (hi rfl).elim | assumption
  · have h4 : S 4 :=
      step 5 4 hs (by decide +kernel) (by decide +kernel)
    have h6 : S 6 :=
      step 5 6 hs (by decide +kernel) (by decide +kernel)
    have h2 : S 2 :=
      step 4 2 h4 (by decide +kernel) (by decide +kernel)
    have h3 : S 3 :=
      step 4 3 h4 (by decide +kernel) (by decide +kernel)
    have h1 : S 1 :=
      step 3 1 h3 (by decide +kernel) (by decide +kernel)
    fin_cases i <;> first | exact (hi rfl).elim | assumption
  · have h5 : S 5 :=
      step 6 5 hs (by decide +kernel) (by decide +kernel)
    have h4 : S 4 :=
      step 5 4 h5 (by decide +kernel) (by decide +kernel)
    have h2 : S 2 :=
      step 4 2 h4 (by decide +kernel) (by decide +kernel)
    have h3 : S 3 :=
      step 4 3 h4 (by decide +kernel) (by decide +kernel)
    have h1 : S 1 :=
      step 3 1 h3 (by decide +kernel) (by decide +kernel)
    fin_cases i <;> first | exact (hi rfl).elim | assumption

private theorem e7_seed : Seed .E7 := by
  refine ⟨(7 : Node .E7), by decide +kernel, by decide +kernel, ?_⟩
  have hbase : highest .E7 = ![0, 2, 2, 3, 4, 3, 2, 1] := by
    funext i; change Fin 8 at i; fin_cases i <;> decide +kernel
  have hlast : unit .E7 7 = ![0, 0, 0, 0, 0, 0, 0, 1] := by
    funext i; change Fin 8 at i; fin_cases i <;> decide +kernel
  rw [hbase, hlast]
  have h1 : Lowerable .E7 ![0, 2, 2, 3, 4, 3, 2, 1] ![0, 1, 2, 3, 4, 3, 2, 1] := by
    apply lower_step (1 : Node .E7)
    funext i; change Fin 8 at i; fin_cases i <;> decide +kernel
  have h2 : Lowerable .E7 ![0, 1, 2, 3, 4, 3, 2, 1] ![0, 1, 2, 2, 4, 3, 2, 1] := by
    apply lower_step (3 : Node .E7)
    funext i; change Fin 8 at i; fin_cases i <;> decide +kernel
  have h3 : Lowerable .E7 ![0, 1, 2, 2, 4, 3, 2, 1] ![0, 1, 2, 2, 3, 3, 2, 1] := by
    apply lower_step (4 : Node .E7)
    funext i; change Fin 8 at i; fin_cases i <;> decide +kernel
  have h4 : Lowerable .E7 ![0, 1, 2, 2, 3, 3, 2, 1] ![0, 1, 1, 2, 3, 3, 2, 1] := by
    apply lower_step (2 : Node .E7)
    funext i; change Fin 8 at i; fin_cases i <;> decide +kernel
  have h5 : Lowerable .E7 ![0, 1, 1, 2, 3, 3, 2, 1] ![0, 1, 1, 2, 3, 2, 2, 1] := by
    apply lower_step (5 : Node .E7)
    funext i; change Fin 8 at i; fin_cases i <;> decide +kernel
  have h6 : Lowerable .E7 ![0, 1, 1, 2, 3, 2, 2, 1] ![0, 1, 1, 2, 2, 2, 2, 1] := by
    apply lower_step (4 : Node .E7)
    funext i; change Fin 8 at i; fin_cases i <;> decide +kernel
  have h7 : Lowerable .E7 ![0, 1, 1, 2, 2, 2, 2, 1] ![0, 1, 1, 1, 2, 2, 2, 1] := by
    apply lower_step (3 : Node .E7)
    funext i; change Fin 8 at i; fin_cases i <;> decide +kernel
  have h8 : Lowerable .E7 ![0, 1, 1, 1, 2, 2, 2, 1] ![0, 0, 1, 1, 2, 2, 2, 1] := by
    apply lower_step (1 : Node .E7)
    funext i; change Fin 8 at i; fin_cases i <;> decide +kernel
  have h9 : Lowerable .E7 ![0, 0, 1, 1, 2, 2, 2, 1] ![0, 0, 1, 1, 2, 2, 1, 1] := by
    apply lower_step (6 : Node .E7)
    funext i; change Fin 8 at i; fin_cases i <;> decide +kernel
  have h10 : Lowerable .E7 ![0, 0, 1, 1, 2, 2, 1, 1] ![0, 0, 1, 1, 2, 1, 1, 1] := by
    apply lower_step (5 : Node .E7)
    funext i; change Fin 8 at i; fin_cases i <;> decide +kernel
  have h11 : Lowerable .E7 ![0, 0, 1, 1, 2, 1, 1, 1] ![0, 0, 1, 1, 1, 1, 1, 1] := by
    apply lower_step (4 : Node .E7)
    funext i; change Fin 8 at i; fin_cases i <;> decide +kernel
  have h12 : Lowerable .E7 ![0, 0, 1, 1, 1, 1, 1, 1] ![0, 0, 0, 1, 1, 1, 1, 1] := by
    apply lower_step (2 : Node .E7)
    funext i; change Fin 8 at i; fin_cases i <;> decide +kernel
  have h13 : Lowerable .E7 ![0, 0, 0, 1, 1, 1, 1, 1] ![0, 0, 0, 0, 1, 1, 1, 1] := by
    apply lower_step (3 : Node .E7)
    funext i; change Fin 8 at i; fin_cases i <;> decide +kernel
  have h14 : Lowerable .E7 ![0, 0, 0, 0, 1, 1, 1, 1] ![0, 0, 0, 0, 0, 1, 1, 1] := by
    apply lower_step (4 : Node .E7)
    funext i; change Fin 8 at i; fin_cases i <;> decide +kernel
  have h15 : Lowerable .E7 ![0, 0, 0, 0, 0, 1, 1, 1] ![0, 0, 0, 0, 0, 0, 1, 1] := by
    apply lower_step (5 : Node .E7)
    funext i; change Fin 8 at i; fin_cases i <;> decide +kernel
  have h16 : Lowerable .E7 ![0, 0, 0, 0, 0, 0, 1, 1] ![0, 0, 0, 0, 0, 0, 0, 1] := by
    apply lower_step (6 : Node .E7)
    funext i; change Fin 8 at i; fin_cases i <;> decide +kernel
  refine lower_trans h1 ?_
  refine lower_trans h2 ?_
  refine lower_trans h3 ?_
  refine lower_trans h4 ?_
  refine lower_trans h5 ?_
  refine lower_trans h6 ?_
  refine lower_trans h7 ?_
  refine lower_trans h8 ?_
  refine lower_trans h9 ?_
  refine lower_trans h10 ?_
  refine lower_trans h11 ?_
  refine lower_trans h12 ?_
  refine lower_trans h13 ?_
  refine lower_trans h14 ?_
  refine lower_trans h15 ?_
  exact h16

private theorem e7_connected : Connected .E7 := by
  intro S start hz hl hs step i hi
  change Fin 8 at start i
  fin_cases start
  · exact (hz rfl).elim
  · have h3 : S 3 :=
      step 1 3 hs (by decide +kernel) (by decide +kernel)
    have h4 : S 4 :=
      step 3 4 h3 (by decide +kernel) (by decide +kernel)
    have h2 : S 2 :=
      step 4 2 h4 (by decide +kernel) (by decide +kernel)
    have h5 : S 5 :=
      step 4 5 h4 (by decide +kernel) (by decide +kernel)
    have h6 : S 6 :=
      step 5 6 h5 (by decide +kernel) (by decide +kernel)
    have h7 : S 7 :=
      step 6 7 h6 (by decide +kernel) (by decide +kernel)
    fin_cases i <;> first | exact (hi rfl).elim | assumption
  · have h4 : S 4 :=
      step 2 4 hs (by decide +kernel) (by decide +kernel)
    have h3 : S 3 :=
      step 4 3 h4 (by decide +kernel) (by decide +kernel)
    have h5 : S 5 :=
      step 4 5 h4 (by decide +kernel) (by decide +kernel)
    have h1 : S 1 :=
      step 3 1 h3 (by decide +kernel) (by decide +kernel)
    have h6 : S 6 :=
      step 5 6 h5 (by decide +kernel) (by decide +kernel)
    have h7 : S 7 :=
      step 6 7 h6 (by decide +kernel) (by decide +kernel)
    fin_cases i <;> first | exact (hi rfl).elim | assumption
  · have h1 : S 1 :=
      step 3 1 hs (by decide +kernel) (by decide +kernel)
    have h4 : S 4 :=
      step 3 4 hs (by decide +kernel) (by decide +kernel)
    have h2 : S 2 :=
      step 4 2 h4 (by decide +kernel) (by decide +kernel)
    have h5 : S 5 :=
      step 4 5 h4 (by decide +kernel) (by decide +kernel)
    have h6 : S 6 :=
      step 5 6 h5 (by decide +kernel) (by decide +kernel)
    have h7 : S 7 :=
      step 6 7 h6 (by decide +kernel) (by decide +kernel)
    fin_cases i <;> first | exact (hi rfl).elim | assumption
  · have h2 : S 2 :=
      step 4 2 hs (by decide +kernel) (by decide +kernel)
    have h3 : S 3 :=
      step 4 3 hs (by decide +kernel) (by decide +kernel)
    have h5 : S 5 :=
      step 4 5 hs (by decide +kernel) (by decide +kernel)
    have h1 : S 1 :=
      step 3 1 h3 (by decide +kernel) (by decide +kernel)
    have h6 : S 6 :=
      step 5 6 h5 (by decide +kernel) (by decide +kernel)
    have h7 : S 7 :=
      step 6 7 h6 (by decide +kernel) (by decide +kernel)
    fin_cases i <;> first | exact (hi rfl).elim | assumption
  · have h4 : S 4 :=
      step 5 4 hs (by decide +kernel) (by decide +kernel)
    have h6 : S 6 :=
      step 5 6 hs (by decide +kernel) (by decide +kernel)
    have h2 : S 2 :=
      step 4 2 h4 (by decide +kernel) (by decide +kernel)
    have h3 : S 3 :=
      step 4 3 h4 (by decide +kernel) (by decide +kernel)
    have h7 : S 7 :=
      step 6 7 h6 (by decide +kernel) (by decide +kernel)
    have h1 : S 1 :=
      step 3 1 h3 (by decide +kernel) (by decide +kernel)
    fin_cases i <;> first | exact (hi rfl).elim | assumption
  · have h5 : S 5 :=
      step 6 5 hs (by decide +kernel) (by decide +kernel)
    have h7 : S 7 :=
      step 6 7 hs (by decide +kernel) (by decide +kernel)
    have h4 : S 4 :=
      step 5 4 h5 (by decide +kernel) (by decide +kernel)
    have h2 : S 2 :=
      step 4 2 h4 (by decide +kernel) (by decide +kernel)
    have h3 : S 3 :=
      step 4 3 h4 (by decide +kernel) (by decide +kernel)
    have h1 : S 1 :=
      step 3 1 h3 (by decide +kernel) (by decide +kernel)
    fin_cases i <;> first | exact (hi rfl).elim | assumption
  · have h6 : S 6 :=
      step 7 6 hs (by decide +kernel) (by decide +kernel)
    have h5 : S 5 :=
      step 6 5 h6 (by decide +kernel) (by decide +kernel)
    have h4 : S 4 :=
      step 5 4 h5 (by decide +kernel) (by decide +kernel)
    have h2 : S 2 :=
      step 4 2 h4 (by decide +kernel) (by decide +kernel)
    have h3 : S 3 :=
      step 4 3 h4 (by decide +kernel) (by decide +kernel)
    have h1 : S 1 :=
      step 3 1 h3 (by decide +kernel) (by decide +kernel)
    fin_cases i <;> first | exact (hi rfl).elim | assumption

private theorem e8_seed : Seed .E8 := by
  refine ⟨(8 : Node .E8), by decide +kernel, by decide +kernel, ?_⟩
  have hbase : highest .E8 = ![0, 2, 3, 4, 6, 5, 4, 3, 2] := by
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have hlast : unit .E8 8 = ![0, 0, 0, 0, 0, 0, 0, 0, 1] := by
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  rw [hbase, hlast]
  have h1 : Lowerable .E8 ![0, 2, 3, 4, 6, 5, 4, 3, 2] ![0, 2, 3, 4, 6, 5, 4, 3, 1] := by
    apply lower_step (8 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h2 : Lowerable .E8 ![0, 2, 3, 4, 6, 5, 4, 3, 1] ![0, 2, 3, 4, 6, 5, 4, 2, 1] := by
    apply lower_step (7 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h3 : Lowerable .E8 ![0, 2, 3, 4, 6, 5, 4, 2, 1] ![0, 2, 3, 4, 6, 5, 3, 2, 1] := by
    apply lower_step (6 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h4 : Lowerable .E8 ![0, 2, 3, 4, 6, 5, 3, 2, 1] ![0, 2, 3, 4, 6, 4, 3, 2, 1] := by
    apply lower_step (5 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h5 : Lowerable .E8 ![0, 2, 3, 4, 6, 4, 3, 2, 1] ![0, 2, 3, 4, 5, 4, 3, 2, 1] := by
    apply lower_step (4 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h6 : Lowerable .E8 ![0, 2, 3, 4, 5, 4, 3, 2, 1] ![0, 2, 2, 4, 5, 4, 3, 2, 1] := by
    apply lower_step (2 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h7 : Lowerable .E8 ![0, 2, 2, 4, 5, 4, 3, 2, 1] ![0, 2, 2, 3, 5, 4, 3, 2, 1] := by
    apply lower_step (3 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h8 : Lowerable .E8 ![0, 2, 2, 3, 5, 4, 3, 2, 1] ![0, 1, 2, 3, 5, 4, 3, 2, 1] := by
    apply lower_step (1 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h9 : Lowerable .E8 ![0, 1, 2, 3, 5, 4, 3, 2, 1] ![0, 1, 2, 3, 4, 4, 3, 2, 1] := by
    apply lower_step (4 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h10 : Lowerable .E8 ![0, 1, 2, 3, 4, 4, 3, 2, 1] ![0, 1, 2, 2, 4, 4, 3, 2, 1] := by
    apply lower_step (3 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h11 : Lowerable .E8 ![0, 1, 2, 2, 4, 4, 3, 2, 1] ![0, 1, 2, 2, 4, 3, 3, 2, 1] := by
    apply lower_step (5 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h12 : Lowerable .E8 ![0, 1, 2, 2, 4, 3, 3, 2, 1] ![0, 1, 2, 2, 3, 3, 3, 2, 1] := by
    apply lower_step (4 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h13 : Lowerable .E8 ![0, 1, 2, 2, 3, 3, 3, 2, 1] ![0, 1, 1, 2, 3, 3, 3, 2, 1] := by
    apply lower_step (2 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h14 : Lowerable .E8 ![0, 1, 1, 2, 3, 3, 3, 2, 1] ![0, 1, 1, 2, 3, 3, 2, 2, 1] := by
    apply lower_step (6 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h15 : Lowerable .E8 ![0, 1, 1, 2, 3, 3, 2, 2, 1] ![0, 1, 1, 2, 3, 2, 2, 2, 1] := by
    apply lower_step (5 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h16 : Lowerable .E8 ![0, 1, 1, 2, 3, 2, 2, 2, 1] ![0, 1, 1, 2, 2, 2, 2, 2, 1] := by
    apply lower_step (4 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h17 : Lowerable .E8 ![0, 1, 1, 2, 2, 2, 2, 2, 1] ![0, 1, 1, 1, 2, 2, 2, 2, 1] := by
    apply lower_step (3 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h18 : Lowerable .E8 ![0, 1, 1, 1, 2, 2, 2, 2, 1] ![0, 0, 1, 1, 2, 2, 2, 2, 1] := by
    apply lower_step (1 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h19 : Lowerable .E8 ![0, 0, 1, 1, 2, 2, 2, 2, 1] ![0, 0, 1, 1, 2, 2, 2, 1, 1] := by
    apply lower_step (7 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h20 : Lowerable .E8 ![0, 0, 1, 1, 2, 2, 2, 1, 1] ![0, 0, 1, 1, 2, 2, 1, 1, 1] := by
    apply lower_step (6 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h21 : Lowerable .E8 ![0, 0, 1, 1, 2, 2, 1, 1, 1] ![0, 0, 1, 1, 2, 1, 1, 1, 1] := by
    apply lower_step (5 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h22 : Lowerable .E8 ![0, 0, 1, 1, 2, 1, 1, 1, 1] ![0, 0, 1, 1, 1, 1, 1, 1, 1] := by
    apply lower_step (4 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h23 : Lowerable .E8 ![0, 0, 1, 1, 1, 1, 1, 1, 1] ![0, 0, 0, 1, 1, 1, 1, 1, 1] := by
    apply lower_step (2 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h24 : Lowerable .E8 ![0, 0, 0, 1, 1, 1, 1, 1, 1] ![0, 0, 0, 0, 1, 1, 1, 1, 1] := by
    apply lower_step (3 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h25 : Lowerable .E8 ![0, 0, 0, 0, 1, 1, 1, 1, 1] ![0, 0, 0, 0, 0, 1, 1, 1, 1] := by
    apply lower_step (4 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h26 : Lowerable .E8 ![0, 0, 0, 0, 0, 1, 1, 1, 1] ![0, 0, 0, 0, 0, 0, 1, 1, 1] := by
    apply lower_step (5 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h27 : Lowerable .E8 ![0, 0, 0, 0, 0, 0, 1, 1, 1] ![0, 0, 0, 0, 0, 0, 0, 1, 1] := by
    apply lower_step (6 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h28 : Lowerable .E8 ![0, 0, 0, 0, 0, 0, 0, 1, 1] ![0, 0, 0, 0, 0, 0, 0, 0, 1] := by
    apply lower_step (7 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  refine lower_trans h1 ?_
  refine lower_trans h2 ?_
  refine lower_trans h3 ?_
  refine lower_trans h4 ?_
  refine lower_trans h5 ?_
  refine lower_trans h6 ?_
  refine lower_trans h7 ?_
  refine lower_trans h8 ?_
  refine lower_trans h9 ?_
  refine lower_trans h10 ?_
  refine lower_trans h11 ?_
  refine lower_trans h12 ?_
  refine lower_trans h13 ?_
  refine lower_trans h14 ?_
  refine lower_trans h15 ?_
  refine lower_trans h16 ?_
  refine lower_trans h17 ?_
  refine lower_trans h18 ?_
  refine lower_trans h19 ?_
  refine lower_trans h20 ?_
  refine lower_trans h21 ?_
  refine lower_trans h22 ?_
  refine lower_trans h23 ?_
  refine lower_trans h24 ?_
  refine lower_trans h25 ?_
  refine lower_trans h26 ?_
  refine lower_trans h27 ?_
  exact h28

private theorem e8_connected : Connected .E8 := by
  intro S start hz hl hs step i hi
  change Fin 9 at start i
  fin_cases start
  · exact (hz rfl).elim
  · have h3 : S 3 :=
      step 1 3 hs (by decide +kernel) (by decide +kernel)
    have h4 : S 4 :=
      step 3 4 h3 (by decide +kernel) (by decide +kernel)
    have h2 : S 2 :=
      step 4 2 h4 (by decide +kernel) (by decide +kernel)
    have h5 : S 5 :=
      step 4 5 h4 (by decide +kernel) (by decide +kernel)
    have h6 : S 6 :=
      step 5 6 h5 (by decide +kernel) (by decide +kernel)
    have h7 : S 7 :=
      step 6 7 h6 (by decide +kernel) (by decide +kernel)
    have h8 : S 8 :=
      step 7 8 h7 (by decide +kernel) (by decide +kernel)
    fin_cases i <;> first | exact (hi rfl).elim | assumption
  · have h4 : S 4 :=
      step 2 4 hs (by decide +kernel) (by decide +kernel)
    have h3 : S 3 :=
      step 4 3 h4 (by decide +kernel) (by decide +kernel)
    have h5 : S 5 :=
      step 4 5 h4 (by decide +kernel) (by decide +kernel)
    have h1 : S 1 :=
      step 3 1 h3 (by decide +kernel) (by decide +kernel)
    have h6 : S 6 :=
      step 5 6 h5 (by decide +kernel) (by decide +kernel)
    have h7 : S 7 :=
      step 6 7 h6 (by decide +kernel) (by decide +kernel)
    have h8 : S 8 :=
      step 7 8 h7 (by decide +kernel) (by decide +kernel)
    fin_cases i <;> first | exact (hi rfl).elim | assumption
  · have h1 : S 1 :=
      step 3 1 hs (by decide +kernel) (by decide +kernel)
    have h4 : S 4 :=
      step 3 4 hs (by decide +kernel) (by decide +kernel)
    have h2 : S 2 :=
      step 4 2 h4 (by decide +kernel) (by decide +kernel)
    have h5 : S 5 :=
      step 4 5 h4 (by decide +kernel) (by decide +kernel)
    have h6 : S 6 :=
      step 5 6 h5 (by decide +kernel) (by decide +kernel)
    have h7 : S 7 :=
      step 6 7 h6 (by decide +kernel) (by decide +kernel)
    have h8 : S 8 :=
      step 7 8 h7 (by decide +kernel) (by decide +kernel)
    fin_cases i <;> first | exact (hi rfl).elim | assumption
  · have h2 : S 2 :=
      step 4 2 hs (by decide +kernel) (by decide +kernel)
    have h3 : S 3 :=
      step 4 3 hs (by decide +kernel) (by decide +kernel)
    have h5 : S 5 :=
      step 4 5 hs (by decide +kernel) (by decide +kernel)
    have h1 : S 1 :=
      step 3 1 h3 (by decide +kernel) (by decide +kernel)
    have h6 : S 6 :=
      step 5 6 h5 (by decide +kernel) (by decide +kernel)
    have h7 : S 7 :=
      step 6 7 h6 (by decide +kernel) (by decide +kernel)
    have h8 : S 8 :=
      step 7 8 h7 (by decide +kernel) (by decide +kernel)
    fin_cases i <;> first | exact (hi rfl).elim | assumption
  · have h4 : S 4 :=
      step 5 4 hs (by decide +kernel) (by decide +kernel)
    have h6 : S 6 :=
      step 5 6 hs (by decide +kernel) (by decide +kernel)
    have h2 : S 2 :=
      step 4 2 h4 (by decide +kernel) (by decide +kernel)
    have h3 : S 3 :=
      step 4 3 h4 (by decide +kernel) (by decide +kernel)
    have h7 : S 7 :=
      step 6 7 h6 (by decide +kernel) (by decide +kernel)
    have h1 : S 1 :=
      step 3 1 h3 (by decide +kernel) (by decide +kernel)
    have h8 : S 8 :=
      step 7 8 h7 (by decide +kernel) (by decide +kernel)
    fin_cases i <;> first | exact (hi rfl).elim | assumption
  · have h5 : S 5 :=
      step 6 5 hs (by decide +kernel) (by decide +kernel)
    have h7 : S 7 :=
      step 6 7 hs (by decide +kernel) (by decide +kernel)
    have h4 : S 4 :=
      step 5 4 h5 (by decide +kernel) (by decide +kernel)
    have h8 : S 8 :=
      step 7 8 h7 (by decide +kernel) (by decide +kernel)
    have h2 : S 2 :=
      step 4 2 h4 (by decide +kernel) (by decide +kernel)
    have h3 : S 3 :=
      step 4 3 h4 (by decide +kernel) (by decide +kernel)
    have h1 : S 1 :=
      step 3 1 h3 (by decide +kernel) (by decide +kernel)
    fin_cases i <;> first | exact (hi rfl).elim | assumption
  · have h6 : S 6 :=
      step 7 6 hs (by decide +kernel) (by decide +kernel)
    have h8 : S 8 :=
      step 7 8 hs (by decide +kernel) (by decide +kernel)
    have h5 : S 5 :=
      step 6 5 h6 (by decide +kernel) (by decide +kernel)
    have h4 : S 4 :=
      step 5 4 h5 (by decide +kernel) (by decide +kernel)
    have h2 : S 2 :=
      step 4 2 h4 (by decide +kernel) (by decide +kernel)
    have h3 : S 3 :=
      step 4 3 h4 (by decide +kernel) (by decide +kernel)
    have h1 : S 1 :=
      step 3 1 h3 (by decide +kernel) (by decide +kernel)
    fin_cases i <;> first | exact (hi rfl).elim | assumption
  · have h7 : S 7 :=
      step 8 7 hs (by decide +kernel) (by decide +kernel)
    have h6 : S 6 :=
      step 7 6 h7 (by decide +kernel) (by decide +kernel)
    have h5 : S 5 :=
      step 6 5 h6 (by decide +kernel) (by decide +kernel)
    have h4 : S 4 :=
      step 5 4 h5 (by decide +kernel) (by decide +kernel)
    have h2 : S 2 :=
      step 4 2 h4 (by decide +kernel) (by decide +kernel)
    have h3 : S 3 :=
      step 4 3 h4 (by decide +kernel) (by decide +kernel)
    have h1 : S 1 :=
      step 3 1 h3 (by decide +kernel) (by decide +kernel)
    fin_cases i <;> first | exact (hi rfl).elim | assumption

private theorem f4_seed : Seed .F4 := by
  refine ⟨(2 : Node .F4), by decide +kernel, by decide +kernel, ?_⟩
  have hbase : highest .F4 = ![0, 2, 3, 4, 2] := by
    funext i; change Fin 5 at i; fin_cases i <;> decide +kernel
  have hlast : unit .F4 2 = ![0, 0, 1, 0, 0] := by
    funext i; change Fin 5 at i; fin_cases i <;> decide +kernel
  rw [hbase, hlast]
  have h1 : Lowerable .F4 ![0, 2, 3, 4, 2] ![0, 1, 3, 4, 2] := by
    apply lower_step (1 : Node .F4)
    funext i; change Fin 5 at i; fin_cases i <;> decide +kernel
  have h2 : Lowerable .F4 ![0, 1, 3, 4, 2] ![0, 1, 2, 4, 2] := by
    apply lower_step (2 : Node .F4)
    funext i; change Fin 5 at i; fin_cases i <;> decide +kernel
  have h3 : Lowerable .F4 ![0, 1, 2, 4, 2] ![0, 1, 2, 2, 2] := by
    apply lower_step (3 : Node .F4)
    funext i; change Fin 5 at i; fin_cases i <;> decide +kernel
  have h4 : Lowerable .F4 ![0, 1, 2, 2, 2] ![0, 1, 1, 2, 2] := by
    apply lower_step (2 : Node .F4)
    funext i; change Fin 5 at i; fin_cases i <;> decide +kernel
  have h5 : Lowerable .F4 ![0, 1, 1, 2, 2] ![0, 0, 1, 2, 2] := by
    apply lower_step (1 : Node .F4)
    funext i; change Fin 5 at i; fin_cases i <;> decide +kernel
  have h6 : Lowerable .F4 ![0, 0, 1, 2, 2] ![0, 0, 1, 2, 0] := by
    apply lower_step (4 : Node .F4)
    funext i; change Fin 5 at i; fin_cases i <;> decide +kernel
  have h7 : Lowerable .F4 ![0, 0, 1, 2, 0] ![0, 0, 1, 0, 0] := by
    apply lower_step (3 : Node .F4)
    funext i; change Fin 5 at i; fin_cases i <;> decide +kernel
  refine lower_trans h1 ?_
  refine lower_trans h2 ?_
  refine lower_trans h3 ?_
  refine lower_trans h4 ?_
  refine lower_trans h5 ?_
  refine lower_trans h6 ?_
  exact h7

private theorem f4_connected : Connected .F4 := by
  intro S start hz hl hs step i hi
  change Fin 5 at start i
  fin_cases start
  · exact (hz rfl).elim
  · have h2 : S 2 :=
      step 1 2 hs (by decide +kernel) (by decide +kernel)
    have h3 : S 3 :=
      step 2 3 h2 (by decide +kernel) (by decide +kernel)
    have h4 : S 4 :=
      step 3 4 h3 (by decide +kernel) (by decide +kernel)
    fin_cases i <;> first | exact (hi rfl).elim | assumption
  · have h1 : S 1 :=
      step 2 1 hs (by decide +kernel) (by decide +kernel)
    have h3 : S 3 :=
      step 2 3 hs (by decide +kernel) (by decide +kernel)
    have h4 : S 4 :=
      step 3 4 h3 (by decide +kernel) (by decide +kernel)
    fin_cases i <;> first | exact (hi rfl).elim | assumption
  · have h : scale .F4 (3 : Node .F4) ≠ scale .F4 0 := by decide +kernel
    exact (h hl).elim
  · have h : scale .F4 (4 : Node .F4) ≠ scale .F4 0 := by decide +kernel
    exact (h hl).elim

private theorem g2_seed : Seed .G2 := by
  refine ⟨(2 : Node .G2), by decide +kernel, by decide +kernel, ?_⟩
  have hbase : highest .G2 = ![0, 3, 2] := by
    funext i; change Fin 3 at i; fin_cases i <;> decide +kernel
  have hlast : unit .G2 2 = ![0, 0, 1] := by
    funext i; change Fin 3 at i; fin_cases i <;> decide +kernel
  rw [hbase, hlast]
  have h1 : Lowerable .G2 ![0, 3, 2] ![0, 3, 1] := by
    apply lower_step (2 : Node .G2)
    funext i; change Fin 3 at i; fin_cases i <;> decide +kernel
  have h2 : Lowerable .G2 ![0, 3, 1] ![0, 0, 1] := by
    apply lower_step (1 : Node .G2)
    funext i; change Fin 3 at i; fin_cases i <;> decide +kernel
  refine lower_trans h1 ?_
  exact h2

private theorem g2_connected : Connected .G2 := by
  intro S start hz hl hs step i hi
  change Fin 3 at start i
  fin_cases start
  · exact (hz rfl).elim
  · have h : scale .G2 (1 : Node .G2) ≠ scale .G2 0 := by decide +kernel
    exact (h hl).elim
  · have h1 : S 1 :=
      step 2 1 hs (by decide +kernel) (by decide +kernel)
    fin_cases i <;> first | exact (hi rfl).elim | assumption
private theorem affine_seed (d : AffineType) (hd : d ≠ .A 0) : Seed d := by
  cases d with
  | A k =>
    cases k with
    | zero => exact (hd rfl).elim
    | succ k => exact a_seed k
  | B k => exact b_seed k
  | C k => exact c_seed k
  | D k => exact d_seed k
  | E6 => exact e6_seed
  | E7 => exact e7_seed
  | E8 => exact e8_seed
  | F4 => exact f4_seed
  | G2 => exact g2_seed

private theorem affine_connected (d : AffineType) (hd : d ≠ .A 0) : Connected d := by
  cases d with
  | A k =>
    cases k with
    | zero => exact (hd rfl).elim
    | succ k => exact a_connected k
  | B k => exact b_connected k
  | C k => exact c_connected k
  | D k => exact d_connected k
  | E6 => exact e6_connected
  | E7 => exact e7_connected
  | E8 => exact e8_connected
  | F4 => exact f4_connected
  | G2 => exact g2_connected

private theorem orbit_shift (d : AffineType) (hd : d ≠ .A 0)
    (s : Node d) (hs : s.val ≠ 0) (b : ℤ) :
    ∃ w : List (Node d), ∀ u : List (Node d), ∀ i, i.val ≠ 0 →
      wordAction d w (wordAction d u (fun _ => 1)) i =
        wordAction d u (fun _ => 1) i + level d * b * cartan d s i := by
  have hn := affine_null d hd
  obtain ⟨w, hw⟩ := all_shifts hn (affine_symm d) (affine_seed d hd) (affine_connected d hd) s hs b
  refine ⟨w, fun u i _ => ?_⟩
  have hm : mass d (wordAction d u (fun _ => 1)) = level d := by
    rw [mass_action hn]
    simp [mass, level]
  exact congrFun (hw _ hm) i

end OMA.P_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4

theorem result : OMA.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H4 := by
  intro d hd s hs b
  exact OMA.P_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4.orbit_shift d hd s hs b

end Child3

theorem OMA.solution : OMA.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 :=
  OMA.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.main Child0.result Child1.result Child2.result Child3.result
