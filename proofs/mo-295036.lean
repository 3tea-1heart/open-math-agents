import OMAStatements.S_mo_295036

open Matrix hiding J
open OMA.S_mo_295036

namespace LocalSimilitude

variable {R : Type} [CommRing R]

private lemma form_entry (i j : Fin 4) :
    J R i j = if i.rev = j then 1 else 0 := by
  simp [J, Equiv.Perm.permMatrix, Equiv.toPEquiv_apply]

private lemma form_unit : IsUnit (J R) := by
  have h : (Fin.revPerm : Equiv.Perm (Fin 4)) * Fin.revPerm = 1 := by
    ext i
    simp
  exact ⟨⟨J R, J R, by unfold J; rw [← permMatrix_mul, h, permMatrix_one],
    by unfold J; rw [← permMatrix_mul, h, permMatrix_one]⟩, rfl⟩

/- 若可逆矩阵的每一项 Leibniz 乘积都有一个因子被 q 整除，
   则 q 整除其行列式，和 q 非单位矛盾。 -/
private lemma matching {q : R} (hq : ¬ IsUnit q)
    {A : Matrix (Fin 4) (Fin 4) R} (hA : IsUnit A) :
    ∃ π : Equiv.Perm (Fin 4), ∀ j, ¬ q ∣ A (π j) j := by
  classical
  by_contra! h
  apply hq
  apply isUnit_of_dvd_unit _ ((isUnit_iff_isUnit_det A).mp hA)
  rw [det_apply']
  apply Finset.dvd_sum
  intro π _
  obtain ⟨j, hj⟩ := h π
  exact (hj.trans (Finset.dvd_prod_of_mem (fun i => A (π i) i)
    (Finset.mem_univ j))).mul_left _

private lemma exponent_le [IsDomain R] {q x y : R} {s t : ℕ} (hq : q ≠ 0)
    (hx : ¬ q ∣ x) (he : q ^ s * x = q ^ t * y) : t ≤ s := by
  by_contra! h
  apply hx
  apply (mul_dvd_mul_iff_left (pow_ne_zero s hq)).mp
  rw [← pow_succ, he]
  exact (pow_dvd_pow q h).mul_right _

/- 用两个排列分别比较排序后互补位置的指数之和与 m。
   比 i 小或相等的列不能全都匹配到严格大于 i.rev 的行，反向亦然。 -/
private lemma paired [IsDomain R] {p m : ℕ} {a : Fin 4 → ℕ} (ha : Monotone a)
    (hp : (p : R) ≠ 0) (hn : ¬ IsUnit (p : R))
    {A B : Matrix (Fin 4) (Fin 4) R} (hA : IsUnit A) (hB : IsUnit B)
    (he : pDiag R p a * A * pDiag R p a = (p : R) ^ m • B) (i : Fin 4) :
    a i + a i.rev = m := by
  have entry (k j : Fin 4) :
      (p : R) ^ (a j + a k) * A k j = (p : R) ^ m * B k j := by
    have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) R => M k j) he
    simp only [pDiag, mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul] at h
    rw [← h, pow_add]
    ac_rfl
  apply le_antisymm
  · obtain ⟨π, hπ⟩ := matching hn hB
    have hex : ∃ j, i ≤ j ∧ i.rev ≤ π j := by
      by_contra! h
      have hc := Finset.card_le_card_of_injOn (s := Finset.Ici i) (t := Finset.Iio i.rev)
        π (fun j hj => Finset.mem_Iio.mpr (h j (Finset.mem_Ici.mp hj))) π.injective.injOn
      rw [Fin.card_Ici, Fin.card_Iio, Fin.val_rev] at hc
      omega
    obtain ⟨j, hj, hk⟩ := hex
    exact (Nat.add_le_add (ha hj) (ha hk)).trans (exponent_le hp (hπ j) (entry (π j) j).symm)
  · obtain ⟨π, hπ⟩ := matching hn hA
    have hex : ∃ j, j ≤ i ∧ π j ≤ i.rev := by
      by_contra! h
      have hc := Finset.card_le_card_of_injOn (s := Finset.Iic i) (t := Finset.Ioi i.rev)
        π (fun j hj => Finset.mem_Ioi.mpr (h j (Finset.mem_Iic.mp hj))) π.injective.injOn
      rw [Fin.card_Iic, Fin.card_Ioi, Fin.val_rev] at hc
      omega
    obtain ⟨j, hj, hk⟩ := hex
    exact (exponent_le hp (hπ j) (entry (π j) j)).trans (Nat.add_le_add (ha hj) (ha hk))

private lemma diag_pair {x y : Fin 4 → R} {c : R} (h : ∀ i, x i * y i.rev = c) :
    diagonal x * J R * diagonal y = c • J R := by
  ext i j
  rw [mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul, form_entry]
  by_cases e : i.rev = j
  · subst j
    simpa using h i
  · simp [e]

variable {p : ℕ} [hp : Fact p.Prime]

private lemma split_case {a : Fin 4 → ℕ} (ha : Monotone a) (m : ℕ) (u : ℤ_[p]ˣ) :
    (∃ H : Matrix (Fin 4) (Fin 4) ℤ_[p],
      Hᵀ * J ℤ_[p] * pDiag ℤ_[p] p a = ((p : ℤ_[p]) ^ m * (u : ℤ_[p])) • J ℤ_[p]) ↔
      a 3 ≤ m := by
  constructor
  · rintro ⟨H, h⟩
    have h03 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℤ_[p] => M 0 3) h
    simp only [pDiag, mul_diagonal, Matrix.smul_apply, smul_eq_mul, form_entry,
      if_pos (show (0 : Fin 4).rev = 3 from rfl), mul_one] at h03
    have h0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    apply (pow_dvd_pow_iff h0 (PadicInt.p_nonunit (p := p))).mp
    apply u.isUnit.dvd_mul_right.mp
    rw [← h03]
    exact dvd_mul_left _ _
  · intro h
    refine ⟨diagonal (fun i : Fin 4 => (p : ℤ_[p]) ^ (m - a i.rev) * (u : ℤ_[p])), ?_⟩
    rw [diagonal_transpose]
    apply diag_pair
    intro i
    have hi : a i.rev ≤ m := (ha (show i.rev ≤ 3 by omega)).trans h
    rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel hi]

variable [Algebra ℤ_[p] R]

private lemma diag_fixed (σ : R ≃ₐ[ℤ_[p]] R) (a : Fin 4 → ℕ) :
    (σ.mapMatrix (pDiag R p a))ᵀ = pDiag R p a := by
  simp only [pDiag, AlgEquiv.mapMatrix_apply, diagonal_map (map_zero σ), map_pow,
    map_natCast, diagonal_transpose]

private lemma twist_unit (σ : R ≃ₐ[ℤ_[p]] R) {L : Matrix (Fin 4) (Fin 4) R}
    (hL : IsUnit L) : IsUnit ((σ.mapMatrix L)ᵀ * J R * L) :=
  (((isUnit_transpose _).mpr (hL.map σ.mapMatrix)).mul form_unit).mul hL

/- 将右侧的基变换移到等式另一边。两侧的型矩阵都可逆。 -/
private lemma necessary [IsDomain R] [Module.Finite ℤ_[p] R] [FaithfulSMul ℤ_[p] R]
    (σ : R ≃ₐ[ℤ_[p]] R) {a : Fin 4 → ℕ} (ha : Monotone a) {m : ℕ} (u : ℤ_[p]ˣ)
    {L V : Matrix (Fin 4) (Fin 4) R} (hL : IsUnit L) (hV : IsUnit V)
    (hg : (σ.mapMatrix (L * pDiag R p a * V))ᵀ * J R * (L * pDiag R p a * V) =
      algebraMap ℤ_[p] R ((p : ℤ_[p]) ^ m * (u : ℤ_[p])) • J R) :
    a 0 + a 3 = m ∧ a 1 + a 2 = m := by
  have h0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hpr : (p : R) ≠ 0 := by
    rw [← map_natCast (algebraMap ℤ_[p] R)]
    exact map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _) |>.mpr h0
  have hn : ¬ IsUnit (p : R) := by
    rw [← map_natCast (algebraMap ℤ_[p] R), isUnit_map_iff]
    exact PadicInt.p_nonunit
  let W : Matrix (Fin 4) (Fin 4) R := ↑hV.unit⁻¹
  have hVW : V * W = 1 := hV.mul_val_inv
  have hWV : (σ.mapMatrix W)ᵀ * (σ.mapMatrix V)ᵀ = 1 := by
    rw [← transpose_mul, ← map_mul, hVW, map_one, transpose_one]
  let w := algebraMap ℤ_[p] R (u : ℤ_[p])
  let A := (σ.mapMatrix L)ᵀ * J R * L
  let B := w • ((σ.mapMatrix W)ᵀ * J R * W)
  have hB : IsUnit B := by
    unfold B
    rw [isUnit_iff_isUnit_det, det_smul]
    exact ((u.isUnit.map (algebraMap ℤ_[p] R)).pow _).mul
      ((isUnit_iff_isUnit_det _).mp (twist_unit σ (L := W) (Units.isUnit _)))
  let D := pDiag R p a
  have he : D * A * D = (p : R) ^ m • B := by
    calc
      D * A * D = ((σ.mapMatrix W)ᵀ * (σ.mapMatrix V)ᵀ) * (D * A * D) * (V * W) := by
        rw [hWV, hVW, one_mul, mul_one]
      _ = (σ.mapMatrix W)ᵀ *
          ((σ.mapMatrix (L * pDiag R p a * V))ᵀ * J R * (L * pDiag R p a * V)) * W := by
        simp only [D, A, map_mul, transpose_mul, diag_fixed, mul_assoc]
      _ = (p : R) ^ m • B := by
        rw [hg, map_mul, map_pow, map_natCast, Matrix.mul_smul, Matrix.smul_mul, mul_smul]
  have h := paired ha hpr hn (twist_unit σ hL) hB he
  exact ⟨h 0, h 1⟩

private lemma sufficient (σ : R ≃ₐ[ℤ_[p]] R) {a : Fin 4 → ℕ} {m : ℕ} (u : ℤ_[p]ˣ)
    (h03 : a 0 + a 3 = m) (h12 : a 1 + a 2 = m) :
    ∃ L V : Matrix (Fin 4) (Fin 4) R, IsUnit L ∧ IsUnit V ∧
      let g := L * pDiag R p a * V
      (σ.mapMatrix g)ᵀ * J R * g =
        algebraMap ℤ_[p] R ((p : ℤ_[p]) ^ m * (u : ℤ_[p])) • J R := by
  let w := algebraMap ℤ_[p] R (u : ℤ_[p])
  let x : Fin 4 → R := ![w, w, 1, 1]
  have hw : IsUnit w := u.isUnit.map _
  have hx (i : Fin 4) : IsUnit (x i) := by
    fin_cases i
    · exact hw
    · exact hw
    · exact isUnit_one
    · exact isUnit_one
  have hL : IsUnit (diagonal x) := by
    rw [isUnit_iff_isUnit_det, det_diagonal, IsUnit.prod_univ_iff]
    exact hx
  have hform : (σ.mapMatrix (diagonal x))ᵀ * J R * diagonal x = w • J R := by
    rw [AlgEquiv.mapMatrix_apply, diagonal_map (map_zero σ), diagonal_transpose]
    apply diag_pair
    intro i
    have hw' : σ w = w := σ.commutes _
    fin_cases i
    · exact (congrArg (· * 1) hw').trans (mul_one w)
    · exact (congrArg (· * 1) hw').trans (mul_one w)
    · exact (congrArg (· * w) (map_one σ)).trans (one_mul w)
    · exact (congrArg (· * w) (map_one σ)).trans (one_mul w)
  have hD : pDiag R p a * J R * pDiag R p a = (p : R) ^ m • J R := by
    apply diag_pair
    intro i
    rw [← pow_add]
    have hi : a i + a i.rev = m := by
      fin_cases i
      · exact h03
      · exact h12
      · exact (add_comm _ _).trans h12
      · exact (add_comm _ _).trans h03
    rw [hi]
  refine ⟨diagonal x, 1, hL, isUnit_one, ?_⟩
  dsimp only
  rw [mul_one, map_mul, transpose_mul, diag_fixed, mul_assoc _ _ (J R),
    mul_assoc, ← mul_assoc _ (diagonal x), hform, Matrix.smul_mul,
    Matrix.mul_smul, ← mul_assoc, hD, map_mul, map_pow, map_natCast, mul_smul, smul_comm]

end LocalSimilitude

open LocalSimilitude

theorem OMA.solution : type_of% @OMA.S_mo_295036.main := by
  intro p hp R _ _ _ _ _ σ a ha m u
  refine ⟨split_case ha m u, ?_⟩
  constructor
  · rintro ⟨L, V, hL, hV, hg⟩
    exact necessary σ ha u hL hV hg
  · rintro ⟨h03, h12⟩
    exact sufficient σ u h03 h12
