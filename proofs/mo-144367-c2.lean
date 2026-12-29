import OMAStatements.S_mo_144367_c2

open OMA.S_mo_144367_c2
open Matrix Polynomial

namespace OMA.P_mo_144367_c2

lemma irreducible_of_no_roots {r : ℕ} (hr : 2 ≤ r) (hr' : r ≤ 3)
    (A : Matrix (Fin r) (Fin r) ℤ) (h : ∀ x, ¬ A.charpoly.IsRoot x) :
    Irreducible A.charpoly := by
  rw [(charpoly_monic A).irreducible_iff_roots_eq_zero_of_degree_le_three
    (by simpa using hr) (by simpa using hr')]
  exact Multiset.eq_zero_of_forall_notMem fun x hx =>
    h x ((mem_roots (charpoly_monic A).ne_zero).mp hx)

lemma initial_irreducible {r : ℕ} (hr : 2 ≤ r) (hr' : r ≤ 3)
    (A : Matrix (Fin r) (Fin r) ℤ) (hd : IsUnit A.det)
    (hp : A.charpoly.eval 1 ≠ 0) (hm : A.charpoly.eval (-1) ≠ 0) :
    Irreducible A.charpoly := by
  apply irreducible_of_no_roots hr hr'
  intro x hx
  rw [det_eq_sign_charpoly_coeff] at hd
  have hu := isUnit_of_dvd_unit hx.dvd_coeff_zero
    (isUnit_of_dvd_unit (dvd_mul_left _ _) hd)
  rcases Int.isUnit_iff.mp hu with rfl | rfl
  · exact hp hx
  · exact hm hx

lemma positive_pow {r : ℕ} [Nonempty (Fin r)] (B : Matrix (Fin r) (Fin r) ℚ)
    (hB : ∀ i j, 0 < B i j) (k : ℕ) (hk : 1 ≤ k) (i j : Fin r) :
    0 < (B ^ k) i j := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · simpa [h] using hB i j
    · rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_pos (fun a _ => mul_pos (ih (by omega) a) (hB a j))
        Finset.univ_nonempty

lemma det_zpow_rat {r : ℕ} (A : Matrix (Fin r) (Fin r) ℚ) (hA : IsUnit A.det)
    (m : ℤ) : (A ^ m).det = A.det ^ m := by
  obtain ⟨u, rfl⟩ := (A.isUnit_iff_isUnit_det).mpr hA
  let f : Matrix (Fin r) (Fin r) ℚ →* ℚ := Matrix.detMonoidHom
  calc
    _ = (((Units.map f) (u ^ m) : ℚˣ) : ℚ) := by
      change (↑u ^ m : Matrix (Fin r) (Fin r) ℚ).det = (↑(u ^ m) : Matrix (Fin r) (Fin r) ℚ).det
      rw [Matrix.coe_units_zpow]
    _ = _ := by rw [map_zpow, Units.val_zpow_eq_zpow_val]; rfl

lemma berend {r : ℕ} (hr : 2 ≤ r) (hr' : r ≤ 3)
    (A : Matrix (Fin r) (Fin r) ℤ) (hd : IsUnit A.det)
    (hp : A.charpoly.eval 1 ≠ 0) (hm : A.charpoly.eval (-1) ≠ 0)
    (hpos : ∀ i j, 0 < A i j) :
    IsBerend (Submonoid.closure {A, Matrix.scalar (Fin r) 2}) := by
  let B := Matrix.scalar (Fin r) (2 : ℤ)
  let S := Submonoid.closure ({A, B} : Set (Matrix (Fin r) (Fin r) ℤ))
  let f := algebraMap ℤ ℚ
  let AQ := A.map f
  let BQ := B.map f
  letI : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  have ha : A ∈ S := Submonoid.subset_closure (by simp)
  have hb : B ∈ S := Submonoid.subset_closure (by simp)
  have hcomm : Commute B A := Matrix.scalar_commute (2 : ℤ) (fun a => (commute_iff_eq _ _).mpr (mul_comm 2 a)) A
  have hA : IsUnit AQ.det := by
    rw [show AQ = f.mapMatrix A from rfl, ← RingHom.map_det]
    exact hd.map f
  have hB : BQ.det = (2 : ℚ) ^ r := by
    change ((diagonal (fun _ : Fin r => (2 : ℤ))).map f).det = _
    rw [Matrix.diagonal_map (map_zero f), Matrix.det_diagonal]
    simp [f]
  have hBgt : 1 < BQ.det := by rw [hB]; exact one_lt_pow₀ (by norm_num) (by omega)
  have hscalar (k : ℕ) (hk : 1 ≤ k) (x : ℚ) :
      AQ ^ k ≠ Matrix.scalar (Fin r) x := by
    intro h
    let i : Fin r := ⟨0, by omega⟩
    let j : Fin r := ⟨1, by omega⟩
    have hij : i ≠ j := by intro e; have := congrArg Fin.val e; change 0 = 1 at this; omega
    have hentry := positive_pow AQ (fun a b => by
      change (0 : ℚ) < (A a b : ℚ)
      exact_mod_cast hpos a b) k hk i j
    rw [h] at hentry
    simpa [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij] using hentry
  refine ⟨?_, ?_, ⟨A, ha, ?_⟩, ?_, ⟨A, ha, B, hb, ?_⟩⟩
  · haveI : IsMulCommutative S := by
      apply Submonoid.isMulCommutative_closure
      intro X hX Y hY
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX hY
      rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
      · rfl
      · exact hcomm.symm.eq
      · exact hcomm.eq
      · rfl
    exact fun X hX Y hY => setLike_mul_comm hX hY
  · intro X hX
    induction hX using Submonoid.closure_induction with
    | mem X hX =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
      rcases hX with rfl | rfl
      · exact hd.ne_zero
      · change (diagonal (fun _ : Fin r => (2 : ℤ))).det ≠ 0
        simp [Matrix.det_diagonal]
    | one => simp
    | mul X Y _ _ hX hY => exact Matrix.det_mul X Y ▸ mul_ne_zero hX hY
  · intro k hk
    apply irreducible_of_no_roots hr hr'
    intro x hx
    have hi : Irreducible AQ.charpoly := by
      rw [Matrix.charpoly_map]
      exact ((charpoly_monic A).irreducible_iff_irreducible_map_fraction_map
        (K := ℚ)).mp (initial_irreducible hr hr' A hd hp hm)
    let p : ℚ[X] := X ^ k - C (f x)
    have he : aeval AQ p = AQ ^ k - Matrix.scalar (Fin r) (f x) := by
      simp [p, Matrix.algebraMap_eq_diagonal, Matrix.scalar_apply]
    have hn : ¬ AQ.charpoly ∣ p := by
      rintro ⟨q, hq⟩
      apply hscalar k hk (f x)
      apply sub_eq_zero.mp
      rw [← he, hq, map_mul, Matrix.aeval_self_charpoly, zero_mul]
    obtain ⟨a, b, hab⟩ := hi.coprime_iff_not_dvd.mpr hn
    have hprod : aeval AQ b * aeval AQ p = 1 := by
      simpa [Matrix.aeval_self_charpoly] using congrArg (aeval AQ) hab
    have hzero : (Matrix.scalar (Fin r) (f x) - AQ ^ k).det = 0 := by
      rw [← Matrix.eval_charpoly, ← Matrix.map_pow A f k, Matrix.charpoly_map,
        eval_map_apply, hx.eq_zero, map_zero]
    have hz : (aeval AQ p).det = 0 := by
      rw [he, ← neg_sub, Matrix.det_neg, hzero, mul_zero]
    have := congrArg Matrix.det hprod
    rw [Matrix.det_mul, hz, mul_zero, Matrix.det_one] at this
    exact zero_ne_one this
  · intro v _ _
    refine ⟨B, hb, 2, ?_, by norm_num⟩
    ext i
    change (B.map (Int.castRingHom ℂ) *ᵥ v) i = _
    rw [show B = diagonal (fun _ => (2 : ℤ)) from rfl,
      Matrix.diagonal_map (map_zero (Int.castRingHom ℂ)), Matrix.mulVec_diagonal]
    norm_num [Pi.smul_apply]
  · intro m n h
    change AQ ^ m = BQ ^ n at h
    have hdet := congrArg Matrix.det h
    rw [det_zpow_rat AQ hA, det_zpow_rat BQ (ne_of_gt (zero_lt_one.trans hBgt)).isUnit] at hdet
    have hunit : |AQ.det| = 1 := by
      rw [show AQ = f.mapMatrix A from rfl, ← RingHom.map_det]
      rcases Int.isUnit_iff.mp hd with h | h <;> simp [h]
    have hs := congrArg (abs : ℚ → ℚ) hdet
    rw [abs_zpow, abs_zpow, hunit, _root_.one_zpow, abs_of_pos (zero_lt_one.trans hBgt)] at hs
    have hn := (zpow_eq_one_iff_right₀ (zero_lt_one.trans hBgt).le hBgt.ne').mp hs.symm
    subst n
    change AQ ^ m = 1 at h
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m
    · by_contra hne
      apply hscalar k (by omega) 1
      simpa [Matrix.scalar_apply] using h
    · by_contra hne
      have hinv := Matrix.zpow_neg_mul_zpow_self (k : ℤ) hA
      rw [h, one_mul] at hinv
      apply hscalar k (by omega) 1
      simpa [Matrix.scalar_apply] using hinv

end OMA.P_mo_144367_c2

open OMA.P_mo_144367_c2

theorem OMA.solution : type_of% @OMA.S_mo_144367_c2.main := by
  have h2 : Matrix.scalar (Fin 2) (2 : ℤ) = !![2, 0; 0, 2] := by decide +kernel
  have h3 : Matrix.scalar (Fin 3) (2 : ℤ) = !![2, 0, 0; 0, 2, 0; 0, 0, 2] := by decide +kernel
  rw [← h2, ← h3]
  constructor
  · apply berend (by decide) (by decide)
    · norm_num [Matrix.det_fin_two]
    · rw [Matrix.eval_charpoly, Matrix.det_fin_two]; decide +kernel
    · rw [Matrix.eval_charpoly, Matrix.det_fin_two]; decide +kernel
    · intro i j; fin_cases i <;> fin_cases j <;> decide
  · apply berend (by decide) (by decide)
    · rw [Matrix.det_fin_three, Int.isUnit_iff]; decide +kernel
    · rw [Matrix.eval_charpoly, Matrix.det_fin_three]; decide +kernel
    · rw [Matrix.eval_charpoly, Matrix.det_fin_three]; decide +kernel
    · intro i j; fin_cases i <;> fin_cases j <;> decide
