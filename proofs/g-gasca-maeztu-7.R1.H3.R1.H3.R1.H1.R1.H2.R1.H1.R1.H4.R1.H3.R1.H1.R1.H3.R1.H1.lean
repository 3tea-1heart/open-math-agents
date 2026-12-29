import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1

-- Credit: @winsid96
-- The determinant bound through bounded_grid is adapted from PR #398019.
-- Source: https://github.com/winsid96/open-math-agents/blob/482b3265b35a122a90414b9a5a7b2f203b694dbb/proofs/g-gasca-maeztu-7.R1.H3.R1.H3.R1.H1.R1.H2.R1.H1.R1.H4.R1.H3.R1.H2.R1.H3.R1.H1.lean#L5-L442

open Finset Matrix

namespace RigidLabels

abbrev I := Fin 6 ⊕ Fin 6
abbrev Row := I → ℤ
abbrev Mat := Matrix I I ℤ

-- The zeroth coordinate of each block is the origin.
def point (f : Fin 6 → I) : Fin 7 → Row :=
  Fin.cases 0 (fun j => Pi.single (f j) 1)

def edge (f : Fin 6 → I) (v : Row) : Prop :=
  ∃ m n, v = point f m - point f n

def mixed (v : Row) : Prop :=
  ∃ x y, edge Sum.inl x ∧ edge Sum.inr y ∧ v = x + y

-- If each row is one edge, the integer row span contains every unit vector
-- whenever the determinant is nonzero. Mark the missing unit vectors. Along
-- every edge the mark is constant, so the vector of marks is in the kernel.
lemma incidence (M : Mat) (h : ∀ i, ∃ f, edge f (M i)) : |M.det| ≤ 1 := by
  classical
  by_cases hd : M.det = 0
  · simp [hd]
  let hit (r : Row) := ∃ v : Row, v ᵥ* M = r
  let mark : Row := fun i => if hit (Pi.single i 1) then 0 else 1
  have zero : hit 0 := ⟨0, zero_vecMul M⟩
  have value (f : Fin 6 → I) (i : Fin 7) :
      point f i ⬝ᵥ mark = if hit (point f i) then 0 else 1 := by
    cases i using Fin.cases with
    | zero => simp [point, zero]
    | succ j =>
      by_cases hj : hit (Pi.single (f j) 1) <;> simp [point, single_dotProduct, mark, hj]
  have kernel : M *ᵥ mark = 0 := by
    funext i
    obtain ⟨f, a, b, he⟩ := h i
    have row : Pi.single i (1 : ℤ) ᵥ* M = point f a - point f b := by
      rw [single_vecMul, one_smul]
      exact he
    have iff : hit (point f a) ↔ hit (point f b) := by
      constructor
      · rintro ⟨v, hv⟩
        exact ⟨v - Pi.single i 1, by rw [sub_vecMul, hv, row, sub_sub_cancel]⟩
      · rintro ⟨v, hv⟩
        exact ⟨Pi.single i 1 + v, by rw [add_vecMul, hv, row, sub_add_cancel]⟩
    change M i ⬝ᵥ mark = 0
    rw [he, sub_dotProduct, value, value, if_congr iff rfl rfl, sub_self]
  have hm : mark = 0 := mulVec_injective_of_det_ne_zero hd (kernel.trans (mulVec_zero M).symm)
  have all (j : I) : hit (Pi.single j 1) := by
    by_contra hn
    have hj := congrFun hm j
    simp [mark, hn] at hj
  unfold hit at all
  choose v hv using all
  let V : Mat := Matrix.of v
  have hinv : V * M = 1 := by
    ext i j
    change (v i ᵥ* M) j = (1 : Mat) i j
    rw [hv, Pi.single_apply, Matrix.one_apply]
    simp [eq_comm]
  have one := congrArg Matrix.det hinv
  rw [det_mul, det_one] at one
  have hu : IsUnit M.det := .of_mul_eq_one V.det (by rw [mul_comm, one])
  rcases Int.isUnit_iff.mp hu with e | e <;> simp [e]

-- A nonzero term of the Leibniz formula matches all rows supported
-- in a given block to distinct columns of that block.
lemma capacity (M : Mat) (hd : M.det ≠ 0) (f : Fin 6 → I) (L : Finset I)
    (h : ∀ j ∈ L, edge f (M j)) : L.card ≤ 6 := by
  have nz : Mᵀ.det ≠ 0 := by rwa [det_transpose]
  rw [det_apply'] at nz
  obtain ⟨σ, _, hσ⟩ := exists_ne_zero_of_sum_ne_zero nz
  have sub : L.image σ ⊆ univ.image f := by
    intro z hz
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hz
    by_contra hn
    have he (i : Fin 7) : point f i (σ j) = 0 := by
      cases i using Fin.cases with
      | zero => rfl
      | succ k =>
        have ne : σ j ≠ f k := fun e => hn (mem_image.mpr ⟨k, mem_univ _, e.symm⟩)
        simp [point, ne]
    obtain ⟨m, n, em⟩ := h j hj
    apply hσ
    apply mul_eq_zero_of_right _
    apply prod_eq_zero (mem_univ j)
    change M j (σ j) = 0
    rw [em, Pi.sub_apply, he, he, sub_zero]
  have bound := (card_le_card sub).trans card_image_le
  simpa only [card_image_of_injective _ σ.injective, card_univ, Fintype.card_fin] using bound

-- Expand just the unsplit rows S. Exactly 6 - |L| more left rows can
-- occur in any nonzero summand.
lemma split_bound (S L R : Finset I) (M : Mat)
    (count : S.card + L.card + R.card = 12)
    (dis : ∀ i ∈ S, i ∉ L ∧ i ∉ R)
    (cover : ∀ i, i ∈ S ∨ i ∈ L ∨ i ∈ R)
    (hs : ∀ i ∈ S, mixed (M i))
    (hl : ∀ i ∈ L, edge Sum.inl (M i))
    (hr : ∀ i ∈ R, edge Sum.inr (M i)) :
    |M.det| ≤ (S.card.choose (6 - L.card) : ℤ) := by
  classical
  induction S using Finset.induction_on generalizing M L R with
  | empty =>
    by_cases hd : M.det = 0
    · simp [hd]
    have leL := capacity M hd _ L hl
    have leR := capacity M hd _ R hr
    rw [card_empty] at count
    rw [show 6 - L.card = 0 by omega, Nat.choose_zero_right, Nat.cast_one]
    apply incidence
    intro i
    rcases cover i with hi | hi | hi
    · exact False.elim (notMem_empty _ hi)
    · exact ⟨_, hl i hi⟩
    · exact ⟨_, hr i hi⟩
  | @insert i S hi ih =>
    obtain ⟨niL, niR⟩ := dis i (mem_insert_self _ _)
    obtain ⟨x, y, hx, hy, he⟩ := hs i (mem_insert_self _ _)
    rw [card_insert_of_notMem hi] at count ⊢
    have both (j) (hj : j ∈ S) := dis j (mem_insert_of_mem hj)
    have other (j) (hj : j ≠ i) : j ∈ S ∨ j ∈ L ∨ j ∈ R := by
      simpa only [mem_insert, hj, false_or] using cover j
    have step (u : Row) (j) (hj : j ∈ S) : mixed (M.updateRow i u j) := by
      rw [updateRow_ne (show j ≠ i from fun h => hi (h ▸ hj))]
      exact hs j (mem_insert_of_mem hj)
    have keep (u : Row) (A : Finset I) (h : i ∉ A) (j) (hj : j ∈ A) :
        M.updateRow i u j = M j := updateRow_ne (fun e => h (e ▸ hj))
    have left : |(M.updateRow i x).det| ≤ (S.card.choose (6 - (L.card + 1)) : ℤ) := by
      rw [← card_insert_of_notMem niL]
      refine ih (insert i L) R _ (by rw [card_insert_of_notMem niL]; omega) ?_ ?_ (step x) ?_ ?_
      rotate_left 2
      · intro j hj
        rcases mem_insert.mp hj with rfl | h
        · rwa [updateRow_self]
        · rw [keep x L niL j h]
          exact hl j h
      · intro j hj
        rw [keep x R niR j hj]
        exact hr j hj
      · intro j hj
        have ne : j ≠ i := fun e => hi (e ▸ hj)
        simpa only [mem_insert, ne, false_or] using both j hj
      · intro j
        by_cases ej : j = i
        · exact Or.inr (Or.inl (mem_insert.mpr (Or.inl ej)))
        · rcases other j ej with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl (mem_insert_of_mem h))
          · exact Or.inr (Or.inr h)
    have right : |(M.updateRow i y).det| ≤ (S.card.choose (6 - L.card) : ℤ) := by
      refine ih L (insert i R) _ (by rw [card_insert_of_notMem niR]; omega) ?_ ?_ (step y) ?_ ?_
      rotate_left 2
      · intro j hj
        rw [keep y L niL j hj]
        exact hl j hj
      · intro j hj
        rcases mem_insert.mp hj with rfl | h
        · rwa [updateRow_self]
        · rw [keep y R niR j h]
          exact hr j h
      · intro j hj
        have ne : j ≠ i := fun e => hi (e ▸ hj)
        simpa only [mem_insert, ne, false_or] using both j hj
      · intro j
        by_cases ej : j = i
        · exact Or.inr (Or.inr (mem_insert.mpr (Or.inl ej)))
        · rcases other j ej with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (mem_insert_of_mem h))
    have add : M.det = (M.updateRow i x).det + (M.updateRow i y).det := by
      rw [← det_updateRow_add, ← he, updateRow_eq_self]
    rw [add]
    by_cases full : 6 ≤ L.card
    · have hz : (M.updateRow i x).det = 0 := by
        by_contra hn
        have cap := capacity _ hn Sum.inl (insert i L) (by
          intro j hj
          rcases mem_insert.mp hj with rfl | h
          · rwa [updateRow_self]
          · rw [keep x L niL j h]
            exact hl j h)
        rw [card_insert_of_notMem niL] at cap
        omega
      simpa [hz, Nat.sub_eq_zero_of_le full] using right
    · have dec : 6 - L.card = (6 - (L.card+1)) + 1 := by omega
      apply (abs_add_le _ _).trans
      have bound := add_le_add left right
      rw [dec, Nat.choose_succ_succ', Nat.cast_add, ← dec]
      exact bound

-- Replacing one row by a difference leaves eleven rows to split.
lemma narrow (M : Mat) (hm : ∀ j, mixed (M j)) (i : I)
    (v : Row) (hv : edge Sum.inl v ∨ edge Sum.inr v) :
    |Mᵀ.cramer v i| ≤ 462 := by
  rw [cramer_transpose_apply]
  let S := (univ : Finset I).erase i
  have size : S.card = 11 := by
    rw [show S = univ.erase i from rfl, card_erase_of_mem (mem_univ _), card_univ]
    simp [I]
  have keep (j) (hj : j ∈ S) : mixed (M.updateRow i v j) := by
    rw [updateRow_ne (mem_erase.mp hj).1]
    exact hm j
  rcases hv with h | h
  · have bound := split_bound S {i} ∅ (M.updateRow i v)
      (by simp [size]) (by simp [S]) (by simpa [S] using fun j : I => ne_or_eq j i)
      keep (by simpa) (by simp)
    rw [size, card_singleton] at bound
    exact bound
  · have bound := split_bound S ∅ {i} (M.updateRow i v)
      (by simp [size]) (by simp [S]) (by simpa [S] using fun j : I => ne_or_eq j i)
      keep (by simp) (by simpa)
    rw [size, card_empty] at bound
    exact bound

-- Translate integer labels by their minimum to use a single finite interval.
lemma packageLabels (z : Fin 7 → ℤ) (n : ℕ) (hn : 462 < n)
    (width : ∀ a b, |z a - z b| ≤ 462) :
    ∃ (A : Fin 7 → Fin n) (c : ℚ), ∀ j, ((A j).val : ℚ) = (z j : ℚ) + c := by
  obtain ⟨k, _, hk⟩ := exists_min_image univ z ⟨0, mem_univ _⟩
  have nonneg j : 0 ≤ z j - z k := sub_nonneg.mpr (hk j (mem_univ j))
  have bound j : (z j - z k).toNat < n := by
    have := (abs_le.mp (width j k)).2
    omega
  refine ⟨fun j => ⟨_, bound j⟩, -(z k : ℚ), ?_⟩
  intro j
  change ((z j - z k).toNat : ℚ) = _
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (nonneg j), Int.cast_sub, sub_eq_add_neg]

abbrev Xrow := point Sum.inl
abbrev Yrow := point Sum.inr

def relation (m n z : Fin 7) : Row := (Xrow m - Xrow z) + (Yrow n - Yrow z)

def wanted (X Y : Fin 7 → ℚ) (v : Row) : Prop :=
  v = Xrow 1 ∨ ∃ m n z, X m + Y n = X z + Y z ∧ v = relation m n z

lemma wanted_mixed (X Y : Fin 7 → ℚ) (v : Row) (h : wanted X Y v) : mixed v := by
  rcases h with rfl | ⟨m, n, z, _, rfl⟩
  · exact ⟨Xrow 1, 0, ⟨1, 0, (sub_zero _).symm⟩, ⟨0, 0, (sub_self _).symm⟩, (add_zero _).symm⟩
  · exact ⟨_, _, ⟨m, z, rfl⟩, ⟨n, z, rfl⟩, rfl⟩

lemma unit_mixed (i : I) : mixed ((1 : Mat) i) := by
  have e : (1 : Mat) i = Pi.single i 1 := by
    funext j
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [e]
  cases i with
  | inl j =>
    exact ⟨Xrow j.succ, 0, ⟨j.succ, 0, (sub_zero _).symm⟩,
      ⟨0, 0, (sub_self _).symm⟩, (add_zero _).symm⟩
  | inr j =>
    exact ⟨0, Yrow j.succ, ⟨0, 0, (sub_self _).symm⟩,
      ⟨j.succ, 0, (sub_zero _).symm⟩, (zero_add _).symm⟩

variable (X Y : Fin 7 → ℚ)

def rigid : Prop :=
  ∀ A B : Fin 7 → Fin (2*5^6+1),
    (∀ m n z, X m + Y n = X z + Y z → ((A m).val : ℚ) + (B n).val = (A z).val + (B z).val) →
    A 0 = A 1 → ∀ m, A m = A 0 ∧ B m = B 0

lemma pack (M : Mat) (hm : ∀ j, mixed (M j)) (i : I) (f : Fin 6 → I)
    (hf : f = Sum.inl ∨ f = Sum.inr) (n : ℕ) (hn : 462 < n) :
    ∃ (A : Fin 7 → Fin n) (c : ℚ),
      ∀ j, ((A j).val : ℚ) = (Mᵀ.cramer (point f j) i : ℚ) + c := by
  apply packageLabels (fun j => Mᵀ.cramer (point f j) i) n hn
  intro a b
  have e : edge f (point f a - point f b) := ⟨a, b, rfl⟩
  have h := narrow M hm i (point f a - point f b) (by
    rcases hf with rfl | rfl
    · exact Or.inl e
    · exact Or.inr e)
  rwa [map_sub, Pi.sub_apply] at h

-- A column of cofactors that annihilates the prescribed rows would give
-- two short integer labelings with the first two X labels equal.
lemma cofactor (h : rigid X Y) (M : Mat) (hm : ∀ j, mixed (M j)) (i : I)
    (ann : ∀ v, wanted X Y v → Mᵀ.cramer v i = 0) : M.det = 0 := by
  obtain ⟨A, c, ha⟩ := pack M hm i Sum.inl (Or.inl rfl) (2*5^6+1) (by decide)
  obtain ⟨B, d, hb⟩ := pack M hm i Sum.inr (Or.inr rfl) (2*5^6+1) (by decide)
  have ax (j) : ((A j).val : ℚ) = (Mᵀ.cramer (Xrow j) i : ℚ) + c := ha j
  have byv (j) : ((B j).val : ℚ) = (Mᵀ.cramer (Yrow j) i : ℚ) + d := hb j
  have az : ((A 0).val : ℚ) = c := by rw [ax]; simp [Xrow, point]
  have bz : ((B 0).val : ℚ) = d := by rw [byv]; simp [Yrow, point]
  have constant : ∀ m, A m = A 0 ∧ B m = B 0 := by
    apply h A B
    · intro m n z e
      have hr := ann _ (Or.inr ⟨m,n,z,e,rfl⟩)
      simp only [relation, map_add, map_sub, Pi.add_apply, Pi.sub_apply] at hr
      have hr' := congrArg (Int.cast : ℤ → ℚ) hr
      simp only [Int.cast_add, Int.cast_sub, Int.cast_zero] at hr'
      rw [ax, byv, ax, byv]
      linarith only [hr']
    · apply Fin.ext
      have eq : ((A 0).val : ℚ) = (A 1).val := by
        rw [az, ax, ann _ (Or.inl rfl), Int.cast_zero, zero_add]
      exact_mod_cast eq
  have vx (j) : Mᵀ.cramer (Xrow j) i = 0 := by
    have eq := ax j
    rw [(constant j).1, az] at eq
    exact_mod_cast (show (Mᵀ.cramer (Xrow j) i : ℚ) = 0 by linarith only [eq])
  have vy (j) : Mᵀ.cramer (Yrow j) i = 0 := by
    have eq := byv j
    rw [(constant j).2, bz] at eq
    exact_mod_cast (show (Mᵀ.cramer (Yrow j) i : ℚ) = 0 by linarith only [eq])
  obtain ⟨a, b, ⟨j, k, rfl⟩, ⟨l, m, rfl⟩, hi⟩ := hm i
  have eq : Mᵀ.cramer (M i) i = M.det := by rw [cramer_transpose_apply, updateRow_eq_self]
  rw [← eq, hi, map_add, map_sub, map_sub, Pi.add_apply, Pi.sub_apply, Pi.sub_apply]
  change (Mᵀ.cramer (Xrow j) i - Mᵀ.cramer (Xrow k) i) +
    (Mᵀ.cramer (Yrow l) i - Mᵀ.cramer (Yrow m) i) = 0
  rw [vx, vx, vy, vy, sub_zero, add_zero]

lemma basis_matrix (h : rigid X Y) :
    ∃ M : Mat, M.det ≠ 0 ∧ ∀ i, wanted X Y (M i) := by
  classical
  let T := fun M : Mat => univ.filter fun i => wanted X Y (M i)
  let C := (univ : Finset (Finset I)).filter fun s =>
    ∃ M : Mat, M.det ≠ 0 ∧ (∀ i, mixed (M i)) ∧ T M = s
  have ok (M : Mat) (hd : M.det ≠ 0) (hm : ∀ i, mixed (M i)) : T M ∈ C :=
    mem_filter.mpr ⟨mem_univ _, M, hd, hm, rfl⟩
  obtain ⟨s, hs, maximal⟩ :=
    exists_max_image C Finset.card ⟨_, ok 1 (by simp) unit_mixed⟩
  obtain ⟨M, hd, hm, rfl⟩ := (mem_filter.mp hs).2
  refine ⟨M, hd, ?_⟩
  intro i
  by_contra missing
  apply hd
  apply cofactor X Y h M hm i
  intro v hv
  rw [cramer_transpose_apply]
  by_contra hn
  let N := M.updateRow i v
  have hN : ∀ j, mixed (N j) := by
    intro j
    by_cases e : j = i
    · subst j
      rw [show N i = v from updateRow_self]
      exact wanted_mixed X Y v hv
    · rw [show N j = M j from updateRow_ne e]
      exact hm j
  have grow : T M ⊂ T N := by
    constructor
    · intro j hj
      have wj := (mem_filter.mp hj).2
      have ne : j ≠ i := fun e => missing (e ▸ wj)
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [show N j = M j from updateRow_ne ne]
      exact wj
    · intro sub
      have ni : i ∈ T N := by
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rw [show N i = v from updateRow_self]
        exact hv
      exact missing (mem_filter.mp (sub ni)).2
  exact (card_lt_card grow).not_ge (maximal _ (ok N hn hN))

-- Evaluate a row on the centered rational coordinates.
def coord : I → ℚ :=
  Sum.elim (fun j => X j.succ - X 0) (fun j => Y j.succ - Y 0)

def evalRow : Row →ₗ[ℤ] ℚ where
  toFun v := ∑ i, (v i : ℚ) * coord X Y i
  map_add' v w := by simp [add_mul, sum_add_distrib]
  map_smul' a v := by simp [zsmul_eq_mul, mul_sum, mul_assoc]

lemma evalX (m : Fin 7) : evalRow X Y (Xrow m) = X m - X 0 := by
  cases m using Fin.cases with
  | zero => simp [Xrow, point]
  | succ j => simp [evalRow, Xrow, point, Pi.single_apply, ite_mul, coord]

lemma evalY (m : Fin 7) : evalRow X Y (Yrow m) = Y m - Y 0 := by
  cases m using Fin.cases with
  | zero => simp [Yrow, point]
  | succ j => simp [evalRow, Yrow, point, Pi.single_apply, ite_mul, coord]

lemma expand (M : Mat) (v : Row) :
    (∑ j, (Mᵀ.cramer v j : ℚ) * evalRow X Y (M j)) = (M.det : ℚ) * evalRow X Y v := by
  have he := Matrix.mulVec_cramer Mᵀ v
  rw [mulVec_transpose, vecMul_eq_sum, det_transpose] at he
  have eq := congrArg (evalRow X Y) he
  simp only [map_sum, map_smul] at eq
  simpa only [zsmul_eq_mul] using eq

-- Only the normalization row can evaluate to a nonzero rational.
lemma recover (hinj : Function.Injective X) (M : Mat) (hd : M.det ≠ 0)
    (hw : ∀ j, wanted X Y (M j)) :
    ∃ (i : I) (d : ℚ), d ≠ 0 ∧ ∀ v, (Mᵀ.cramer v i : ℚ) = d * evalRow X Y v := by
  have hn : (M.det : ℚ) * evalRow X Y (Xrow 1) ≠ 0 := by
    rw [evalX]
    exact mul_ne_zero (by exact_mod_cast hd) (sub_ne_zero.mpr (hinj.ne (by decide)))
  rw [← expand] at hn
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero hn
  have nz : evalRow X Y (M i) ≠ 0 := (mul_ne_zero_iff.mp hi).2
  have only (j) (hne : evalRow X Y (M j) ≠ 0) : M j = Xrow 1 := by
    rcases hw j with e | ⟨m, n, z, h, e⟩
    · exact e
    · exfalso
      apply hne
      rw [e, relation, map_add, map_sub, map_sub, evalX, evalX, evalY, evalY]
      linarith only [h]
  refine ⟨i, (M.det : ℚ) / evalRow X Y (M i), div_ne_zero (by exact_mod_cast hd) nz, ?_⟩
  intro v
  have eq := expand X Y M v
  rw [sum_eq_single i] at eq
  · rw [div_mul_eq_mul_div]
    exact (eq_div_iff nz).mpr eq
  · intro j _ ne
    have zero : evalRow X Y (M j) = 0 := by
      by_contra hj
      exact hd (det_zero_of_row_eq ne ((only j hj).trans (only i nz).symm))
    rw [zero, mul_zero]
  · simp

lemma bounded_grid (hinj : Function.Injective X) (h : rigid X Y) :
    ∃ (A B : Fin 7 → Fin 463) (d a b : ℚ), d ≠ 0 ∧
      (∀ i, ((A i).val : ℚ) = d * X i + a) ∧ (∀ i, ((B i).val : ℚ) = d * Y i + b) := by
  obtain ⟨M, hd, hw⟩ := basis_matrix X Y h
  have hm (j) := wanted_mixed X Y (M j) (hw j)
  obtain ⟨i, d, nd, scale⟩ := recover X Y hinj M hd hw
  obtain ⟨A, a, ha⟩ := pack M hm i Sum.inl (Or.inl rfl) 463 (by decide)
  obtain ⟨B, b, hb⟩ := pack M hm i Sum.inr (Or.inr rfl) 463 (by decide)
  refine ⟨A, B, d, a - d * X 0, b - d * Y 0, nd, ?_, ?_⟩
  · intro j
    rw [ha, scale]
    change d * evalRow X Y (Xrow j) + a = _
    rw [evalX]
    ring
  · intro j
    rw [hb, scale]
    change d * evalRow X Y (Yrow j) + b = _
    rw [evalY]
    ring

abbrev Labels := Fin 7 → Fin 463

def fits (A B : Labels) : Prop :=
  ∃ d a b : ℚ, 0 < d ∧
    (∀ i, ((A i).val : ℚ) = d * X i + a) ∧ (∀ i, ((B i).val : ℚ) = d * Y i + b)

-- Reflect both axes in the same box, keeping the correspondence of the pairs.
lemma positive_grid (hinj : Function.Injective X) (h : rigid X Y) :
    ∃ A B, fits X Y A B := by
  obtain ⟨A, B, d, a, b, nd, ha, hb⟩ := bounded_grid X Y hinj h
  rcases lt_or_gt_of_ne nd with hd | hd
  · let flip (U : Labels) : Labels := fun i => ⟨462 - (U i).val, by omega⟩
    have reflect (U : Labels) (Z : Fin 7 → ℚ) (c : ℚ)
        (hu : ∀ i, ((U i).val : ℚ) = d * Z i + c) (i : Fin 7) :
        ((flip U i).val : ℚ) = -d * Z i + (↑(462 : ℕ) - c) := by
      change (↑(462 - (U i).val) : ℚ) = _
      rw [Nat.cast_sub (show (U i).val ≤ 462 by omega), hu i]
      ring
    exact ⟨flip A, flip B, -d, _, _, neg_pos.mpr hd,
      reflect A X a ha, reflect B Y b hb⟩
  · exact ⟨A, B, d, a, b, hd, ha, hb⟩

-- These three entries detect translations of either block. At least one of
-- the first two is positive, so they also detect a common dilation.
def score (A B : Labels) : ℕ := (A 0).val + (A 1).val + (B 0).val

lemma minimal_grid (hinj : Function.Injective X) (h : rigid X Y) :
    ∃ A B, fits X Y A B ∧ ∀ U V, fits X Y U V → score A B ≤ score U V := by
  classical
  let P (n : ℕ) := ∃ A B, fits X Y A B ∧ score A B = n
  have ex : ∃ n, P n := by
    obtain ⟨A, B, hab⟩ := positive_grid X Y hinj h
    exact ⟨_, A, B, hab, rfl⟩
  obtain ⟨A, B, hab, he⟩ := Nat.find_spec ex
  refine ⟨A, B, hab, fun U V huv => ?_⟩
  rw [he]
  exact Nat.find_min' ex ⟨U, V, huv, rfl⟩

lemma zero_minima (A B : Labels) (hab : fits X Y A B)
    (least : ∀ U V, fits X Y U V → score A B ≤ score U V) :
    (∃ i, A i = 0) ∧ (∃ j, B j = 0) := by
  obtain ⟨d, a, b, hd, ha, hb⟩ := hab
  obtain ⟨i, _, hi⟩ := univ.exists_min_image (fun t => (A t).val) univ_nonempty
  obtain ⟨j, _, hj⟩ := univ.exists_min_image (fun t => (B t).val) univ_nonempty
  let shift (U : Labels) (k : Fin 7) : Labels := fun t =>
    ⟨(U t).val - (U k).val, lt_of_le_of_lt (Nat.sub_le _ _) (U t).isLt⟩
  have sub (U : Labels) (Z : Fin 7 → ℚ) (c : ℚ) (k : Fin 7)
      (hu : ∀ t, ((U t).val : ℚ) = d * Z t + c)
      (hk : ∀ t ∈ univ, (U k).val ≤ (U t).val) (t : Fin 7) :
      ((shift U k t).val : ℚ) = d * Z t + (c - (U k).val) := by
    change (↑((U t).val - (U k).val) : ℚ) = _
    rw [Nat.cast_sub (hk t (mem_univ _)), hu t, add_sub_assoc]
  have le := least (shift A i) (shift B j)
    ⟨d, _, _, hd, sub A X a i ha hi, sub B Y b j hb hj⟩
  dsimp only [score, shift] at le
  have h₀ := hi 0 (mem_univ _)
  have h₁ := hj 0 (mem_univ _)
  exact ⟨⟨i, Fin.ext (by change (A i).val = 0; omega)⟩,
    ⟨j, Fin.ext (by change (B j).val = 0; omega)⟩⟩

lemma primitive (A B : Labels) (hab : fits X Y A B)
    (least : ∀ U V, fits X Y U V → score A B ≤ score U V)
    (hne : A 0 ≠ A 1) (q : ℕ) (hq : 1 < q)
    (common : ∀ i, q ∣ (A i).val ∧ q ∣ (B i).val) : False := by
  obtain ⟨d, a, b, hd, ha, hb⟩ := hab
  have pos : (0 : ℚ) < q := by exact_mod_cast (show 0 < q by omega)
  let shrink (U : Labels) : Labels := fun t =>
    ⟨(U t).val / q, lt_of_le_of_lt (Nat.div_le_self _ _) (U t).isLt⟩
  have divide (U : Labels) (Z : Fin 7 → ℚ) (c : ℚ)
      (hu : ∀ t, ((U t).val : ℚ) = d * Z t + c)
      (dv : ∀ t, q ∣ (U t).val) (t : Fin 7) :
      ((shrink U t).val : ℚ) = d / q * Z t + c / q := by
    change (↑((U t).val / q) : ℚ) = _
    rw [Nat.cast_div (dv t) pos.ne', hu t, add_div, div_mul_eq_mul_div]
  have le := least (shrink A) (shrink B)
    ⟨d / q, a / q, b / q, div_pos hd pos,
      divide A X a ha (fun t => (common t).1), divide B Y b hb (fun t => (common t).2)⟩
  dsimp only [score, shrink] at le
  have h₀ := Nat.div_le_self (A 0).val q
  have h₁ := Nat.div_le_self (A 1).val q
  have h₂ := Nat.div_le_self (B 0).val q
  have some_pos : 0 < (A 0).val ∨ 0 < (A 1).val := by
    by_contra hn
    exact hne (Fin.ext (by omega))
  rcases some_pos with hp | hp <;> have := Nat.div_lt_self hp hq <;> omega

lemma sort_labels (A : Labels) (hA : Function.Injective A) :
    ∃ p : Equiv.Perm (Fin 7), StrictMono (A ∘ p) :=
  ⟨Tuple.sort A, (Tuple.monotone_sort A).strictMono_of_injective
    (hA.comp (Tuple.sort A).injective)⟩

end RigidLabels

open RigidLabels

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro X Y hinj h
  obtain ⟨A, B, hab, least⟩ := minimal_grid X Y hinj h
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := zero_minima X Y A B hab least
  have prim := primitive X Y A B hab least
  obtain ⟨d, a, b, hd, ha, hb⟩ := hab
  have inj : Function.Injective A := by
    intro u v e
    have eq := congrArg (fun x : Fin 463 => (x.val : ℚ)) e
    change ((A u).val : ℚ) = (A v).val at eq
    rw [ha u, ha v] at eq
    exact hinj (mul_left_cancel₀ hd.ne' (add_right_cancel eq))
  obtain ⟨p, hp⟩ := sort_labels A inj
  refine ⟨A ∘ p, B ∘ p, d, a, b, p, hd, fun t => ha (p t), fun t => hb (p t),
    hp, ?_, ⟨p.symm j, ?_⟩, ?_⟩
  · have le := hp.monotone (Fin.zero_le (p.symm i))
    rw [Function.comp_apply, Function.comp_apply, p.apply_symm_apply, hi] at le
    exact le_antisymm le (Fin.zero_le _)
  · rw [Function.comp_apply, p.apply_symm_apply, hj]
  · intro q hq common
    apply prim (inj.ne (by decide)) q.val hq
    intro t
    simpa only [Function.comp_apply, p.apply_symm_apply] using common (p.symm t)
