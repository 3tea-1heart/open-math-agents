import OMAStatements.S_mo_265360_c2

namespace OMA.P_mo_265360_c2

open OMA.S_mo_265360_c2

/-- The determinant of a product, expanded over all choices of columns of the first factor. -/
theorem det_mul_expand {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix (Fin n) κ ℤ) (X : Matrix κ (Fin n) ℤ) :
    (M * X).det = ∑ f : Fin n → κ, (∏ i, X (f i) i) * (M.submatrix id f).det := by
  rw [← Matrix.det_transpose]
  have h : (M * X).transpose = fun i => ∑ k, X k i • M.transpose k := by
    ext i j
    simp [Matrix.mul_apply, Finset.sum_apply, mul_comm]
  have h2 : (M * X).transpose.det
      = (Matrix.detRowAlternating (n := Fin n) (R := ℤ)).toMultilinearMap
          (fun i => ∑ k, X k i • M.transpose k) := by
    rw [h]; rfl
  rw [h2, MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  congr 1
  rw [← Matrix.det_transpose (M.submatrix id f)]
  rfl

/-- The index of the column lattice is the gcd of the maximal minors. -/
theorem index_eq_gcd {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix (Fin n) κ ℤ) (L : AddSubgroup (Fin n → ℤ))
    (hL : ∀ y, y ∈ L ↔ ∃ x, M.mulVec x = y) (hfin : L.index ≠ 0) :
    L.index = Finset.univ.gcd fun f : Fin n → κ => (M.submatrix id f).det.natAbs := by
  have : L.FiniteIndex := ⟨hfin⟩
  have hr : Module.finrank ℤ L = n := by
    rw [AddSubgroup.finrank_eq_of_finiteIndex]; simp
  have : Module.Finite ℤ L := inferInstanceAs (Module.Finite ℤ L.toIntSubmodule)
  have : Module.Free ℤ L := inferInstanceAs (Module.Free ℤ L.toIntSubmodule)
  let b : Module.Basis (Fin n) ℤ L := Module.finBasisOfFinrankEq ℤ L hr
  let B : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => (b j : Fin n → ℤ) i
  have hB : L.index = B.det.natAbs := by
    rw [AddSubgroup.index_eq_natAbs_det (Pi.basisFun ℤ (Fin n)) L b, Module.Basis.det_apply]
    congr 2
  apply Nat.dvd_antisymm
  · refine Finset.dvd_gcd fun f _ => ?_
    rw [hB, Int.natAbs_dvd_natAbs]
    have hc : ∀ k, M.col k ∈ L := fun k => (hL _).2 ⟨Pi.single k 1, by simp⟩
    have : M.submatrix id f = B * Matrix.of fun i j => b.repr ⟨M.col (f j), hc (f j)⟩ i := by
      ext i j
      have h := congrArg (fun z : L => (z : Fin n → ℤ) i)
        (b.sum_repr ⟨M.col (f j), hc (f j)⟩)
      simp only [AddSubgroup.val_finsetSum, Finset.sum_apply] at h
      rw [Matrix.mul_apply]
      refine Eq.trans h.symm (Finset.sum_congr rfl fun k _ => ?_)
      simp [B, mul_comm]
    rw [this, Matrix.det_mul]
    exact dvd_mul_right _ _
  · have h : ∀ j, ∃ x, M.mulVec x = (b j : Fin n → ℤ) := fun j => (hL _).1 (b j).2
    choose X hX using h
    have hBX : B = M * (Matrix.of X).transpose := by
      ext i j
      have := congrFun (hX j) i
      simp only [B, Matrix.of_apply, ← this, Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply]
    rw [hB, ← Int.natCast_dvd, hBX, det_mul_expand]
    refine Finset.dvd_sum fun f _ => Dvd.dvd.mul_left ?_ _
    rw [Int.natCast_dvd]
    exact Finset.gcd_dvd (Finset.mem_univ f)

/-- The map `x ↦ A x`, from vectors modulo `q` to vectors modulo `d`. -/
def phi {n q : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℕ) (h : ∀ i, d i ∣ q) :
    (Fin n → ZMod q) →+ (∀ i, ZMod (d i)) where
  toFun x i := ∑ j, (A i j : ZMod (d i)) * ZMod.castHom (h i) (ZMod (d i)) (x j)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]

/-- Reduction of an integer vector modulo `d`. -/
def red {n : ℕ} (d : Fin n → ℕ) : (Fin n → ℤ) →+ (∀ i, ZMod (d i)) where
  toFun y i := (y i : ZMod (d i))
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

theorem red_surj {n : ℕ} (d : Fin n → ℕ) : Function.Surjective (red d) := fun z => by
  choose y hy using fun i => ZMod.intCast_surjective (z i)
  exact ⟨y, funext hy⟩

theorem mem_comap {n q : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℕ) (h : ∀ i, d i ∣ q)
    (y : Fin n → ℤ) : y ∈ (phi A d h).range.comap (red d) ↔
      ∃ x, (Matrix.fromCols A (Matrix.diagonal fun i => (d i : ℤ))).mulVec x = y := by
  rw [AddSubgroup.mem_comap, AddMonoidHom.mem_range]
  constructor
  · rintro ⟨x, hx⟩
    choose u hu using fun j => ZMod.intCast_surjective (x j)
    have h1 : ∀ i, ∃ t : ℤ, y i - (A.mulVec u) i = d i * t := fun i => by
      have h2 := congrFun hx i
      have h3 : ((A.mulVec u i : ℤ) : ZMod (d i)) = (y i : ZMod (d i)) := by
        refine Eq.trans ?_ h2
        simp only [phi, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mulVec, dotProduct,
          Int.cast_sum, Int.cast_mul, ← hu, map_intCast]
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h3
    choose t ht using h1
    refine ⟨Sum.elim u t, ?_⟩
    ext i
    rw [Matrix.fromCols_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply, Matrix.mulVec_diagonal]
    linarith [ht i]
  · rintro ⟨x, rfl⟩
    refine ⟨fun j => (x (Sum.inl j) : ZMod q), ?_⟩
    ext i
    rw [Matrix.fromCols_mulVec]
    simp only [phi, red, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply]
    rw [Matrix.mulVec_diagonal]
    simp only [map_intCast, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
      add_zero, Matrix.mulVec, dotProduct, Int.cast_sum, Function.comp_apply]

theorem card_sol {n q : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℕ) (hq : 0 < q)
    (h : ∀ i, d i ∣ q) :
    Nat.card {x : Fin n → Fin q // ∀ i, ∑ j, A i j * ((x j : ℕ) : ℤ) ≡ 0 [ZMOD (d i : ℤ)]} =
      Nat.card (phi A d h).ker := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl (Fin n → Fin (m + 1))) fun x => ?_)
  rw [AddMonoidHom.mem_ker, funext_iff]
  refine forall_congr' fun i => ?_
  rw [← ZMod.intCast_eq_intCast_iff]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_zero]
  rfl

end OMA.P_mo_265360_c2

open OMA.P_mo_265360_c2 OMA.S_mo_265360_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_265360_c2.main := by
  intro n q A d hq h
  have hd : ∀ i, 0 < d i := fun i => Nat.pos_of_dvd_of_pos (h i) hq
  have : NeZero q := ⟨hq.ne'⟩
  have : ∀ i, NeZero (d i) := fun i => ⟨(hd i).ne'⟩
  rw [card_sol A d hq h]
  have hH : Nat.card (∀ i, ZMod (d i)) = ∏ i, d i := by
    rw [Nat.card_pi]; simp
  have hG : Nat.card (Fin n → ZMod q) = (∏ i, q / d i) * ∏ i, d i := by
    rw [Nat.card_pi, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Nat.div_mul_cancel (h i), Nat.card_zmod]
  have h1 := (phi A d h).ker.card_mul_index
  rw [AddSubgroup.index_ker, hG] at h1
  have h2 := (phi A d h).range.card_mul_index
  rw [hH] at h2
  have h3 : (phi A d h).range.index = minorGcd A d := by
    rw [← AddSubgroup.index_comap_of_surjective _ (red_surj d)]
    refine index_eq_gcd _ _ (mem_comap A d h) ?_
    rw [AddSubgroup.index_comap_of_surjective _ (red_surj d)]
    exact AddSubgroup.index_ne_zero_of_finite
  rw [h3] at h2
  have hr : 0 < Nat.card (phi A d h).range := Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_right hr
  rw [h1, ← h2]
  ring
