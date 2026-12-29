import OMAReductions.R_oeis_a293462_R1_H2_R1

/-!
# Proof of `oeis-a293462.R1.H2.R1.H1`

We prove that for all `n < 10`, the characteristic polynomial of the `n × n` perfect-power
Hankel matrix `B` is divisible by `X ^ 2 - X - 1` over `ℤ` if and only if `n ∈ {6, 8, 9}`.
For `n ∈ {6, 8, 9}`, we exhibit explicit nonzero eigenvectors in `ℤ[φ]^n` (checked by `decide`),
showing `(φ • 1 - B).det = 0`, which forces `B.charpoly %ₘ (X ^ 2 - X - 1) = 0` by
irrationality of `√5`. For `n ∈ {0, 1, 2, 3, 4, 5, 7}`, we exhibit explicit inverses of
`4 • 1 - B` over `ZMod 11` (where `4 ^ 2 - 4 - 1 = 0`), showing `(4 • 1 - B).det ≠ 0`.
-/

-- Credit: @ordinarybob

open Polynomial Matrix Finset

namespace P_oeis_a293462_R1_H2_R1_H1

lemma golden_linear_eq_zero {a b : ℤ}
    (h : (a : ℝ) + (b : ℝ) * Real.goldenRatio = 0) : a = 0 ∧ b = 0 := by
  have hphi : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
  rw [hphi] at h
  have hb : b = 0 := by
    by_contra hb0
    have hbr : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb0
    have hsq : ((-(2 * a + b) / (b : ℚ) : ℚ) : ℝ) = Real.sqrt 5 := by
      push_cast
      field_simp [hbr]
      linarith
    have hirr : Irrational (Real.sqrt 5) := by
      simpa using (Nat.Prime.irrational_sqrt (by decide : Nat.Prime 5))
    exact hirr ⟨-(2 * a + b) / (b : ℚ), hsq⟩
  subst hb
  simp only [Int.cast_zero, zero_mul, add_zero] at h
  exact ⟨Int.cast_eq_zero.mp h, rfl⟩

lemma golden_poly_monic : (X ^ 2 - X - 1 : ℤ[X]).Monic := by
  rw [sub_sub]
  apply monic_X_pow_sub
  rw [← C_1, degree_X_add_C]
  decide

lemma eval_charpoly_eq_det {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (r : R) :
    M.charpoly.eval r = (r • (1 : Matrix (Fin n) (Fin n) R) - M).det := by
  change (Polynomial.evalRingHom r) M.charpoly = _
  rw [Matrix.charpoly, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_C]
  by_cases h : i = j <;> simp [h]

lemma modByMonic_eq_zero_of_golden_kernel {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℤ) (a b : Fin n → ℤ)
    (hne : ∃ i : Fin n, a i ≠ 0 ∨ b i ≠ 0)
    (h0 : ∀ i : Fin n, b i - ∑ j : Fin n, B i j * a j = 0)
    (h1 : ∀ i : Fin n, a i + b i - ∑ j : Fin n, B i j * b j = 0) :
    B.charpoly %ₘ (X ^ 2 - X - 1) = 0 := by
  let Q : ℤ[X] := X ^ 2 - X - 1
  have hQ : Q.Monic := golden_poly_monic
  let φ : ℝ := Real.goldenRatio
  let B_R : Matrix (Fin n) (Fin n) ℝ := B.map (Int.castRingHom ℝ)
  let v : Fin n → ℝ := fun j => (a j : ℝ) + (b j : ℝ) * φ
  have hv_ne : v ≠ 0 := by
    intro hv0
    obtain ⟨i, hi⟩ := hne
    have hvi : (a i : ℝ) + (b i : ℝ) * φ = 0 := congrFun hv0 i
    obtain ⟨ha, hb⟩ := golden_linear_eq_zero hvi
    rcases hi with h | h <;> exact h (by assumption)
  have hv_ker : (φ • (1 : Matrix (Fin n) (Fin n) ℝ) - B_R) *ᵥ v = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Pi.zero_apply, sub_mul, Finset.sum_sub_distrib,
      B_R, Matrix.map_apply, Int.coe_castRingHom]
    have hdiag : (∑ x : Fin n, (φ * if i = x then (1 : ℝ) else 0) * v x) = φ * v i := by
      simp [Finset.sum_ite_eq]
    rw [hdiag]
    have hsum : (∑ x : Fin n, (B i x : ℝ) * v x) =
        (∑ x : Fin n, (B i x : ℝ) * (a x : ℝ)) +
        (∑ x : Fin n, (B i x : ℝ) * (b x : ℝ)) * φ := by
      simp only [v, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
    rw [hsum]
    have hc0 : (b i : ℝ) - ∑ x : Fin n, (B i x : ℝ) * (a x : ℝ) = 0 := by
      exact_mod_cast h0 i
    have hc1 : (a i : ℝ) + (b i : ℝ) - ∑ x : Fin n, (B i x : ℝ) * (b x : ℝ) = 0 := by
      exact_mod_cast h1 i
    have hphi2 : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
    dsimp only [v]
    linear_combination (b i : ℝ) * hphi2 + hc0 + φ * hc1
  have hdet0 : (φ • (1 : Matrix (Fin n) (Fin n) ℝ) - B_R).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hv_ker⟩
  have hpeval : (B.charpoly.map (Int.castRingHom ℝ)).eval φ = 0 := by
    rw [← Matrix.charpoly_map, eval_charpoly_eq_det]
    exact hdet0
  let R : ℤ[X] := B.charpoly %ₘ Q
  have hdiv : R + Q * (B.charpoly /ₘ Q) = B.charpoly :=
    Polynomial.modByMonic_add_div B.charpoly Q
  have hQeval : (Q.map (Int.castRingHom ℝ)).eval φ = 0 := by
    have hphi2 : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
    simp only [Q, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      eval_sub, eval_pow, eval_X, eval_one]
    linarith
  have hReval : (R.map (Int.castRingHom ℝ)).eval φ = 0 := by
    have hm := congrArg (fun p => (p.map (Int.castRingHom ℝ)).eval φ) hdiv
    simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul, hQeval, zero_mul,
      add_zero] at hm
    exact hm.trans hpeval
  change R = 0
  by_contra hRne
  have hdeg : R.degree < Q.degree := Polynomial.degree_modByMonic_lt B.charpoly hQ
  have hQdeg : Q.natDegree = 2 := by
    change (X ^ 2 - X - 1 : ℤ[X]).natDegree = 2
    compute_degree!
  have hRnat : R.natDegree < 2 := by
    have hlt := Polynomial.natDegree_lt_natDegree hRne hdeg
    omega
  have hRform : R = C (R.coeff 0) + C (R.coeff 1) * X := by
    ext k
    rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl | rfl | hk
    · simp
    · rw [Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_C_mul_X, zero_add]
      simp
    · rw [Polynomial.coeff_add, Polynomial.coeff_C, if_neg (by omega), zero_add,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, if_neg (by omega), mul_zero,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree < k)]
  have hRlin : (R.coeff 0 : ℝ) + (R.coeff 1 : ℝ) * φ = 0 := by
    have hr := hReval
    rw [hRform] at hr
    simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X] using hr
  obtain ⟨hc0, hc1⟩ := golden_linear_eq_zero hRlin
  apply hRne
  rw [hRform, hc0, hc1]
  simp

lemma modByMonic_ne_zero_of_zmod11_inv {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℤ) (M : Matrix (Fin n) (Fin n) (ZMod 11))
    (hinv : ((4 : ZMod 11) • (1 : Matrix (Fin n) (Fin n) (ZMod 11)) -
      B.map (Int.castRingHom (ZMod 11))) * M = 1) :
    B.charpoly %ₘ (X ^ 2 - X - 1) ≠ 0 := by
  intro hz
  have hdiv : B.charpoly %ₘ (X ^ 2 - X - 1) +
      (X ^ 2 - X - 1) * (B.charpoly /ₘ (X ^ 2 - X - 1)) = B.charpoly :=
    Polynomial.modByMonic_add_div B.charpoly (X ^ 2 - X - 1)
  rw [hz, zero_add] at hdiv
  have hdet0 : ((4 : ZMod 11) • (1 : Matrix (Fin n) (Fin n) (ZMod 11)) -
      B.map (Int.castRingHom (ZMod 11))).det = 0 := by
    rw [← eval_charpoly_eq_det, Matrix.charpoly_map, ← hdiv]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one, eval_mul, eval_sub, eval_pow, eval_X, eval_one]
    have h4 : (4 : ZMod 11) ^ 2 - 4 - 1 = 0 := by decide
    rw [h4, zero_mul]
  have hmul := congrArg Matrix.det hinv
  rw [Matrix.det_mul, Matrix.det_one, hdet0, zero_mul] at hmul
  exact (by decide : (0 : ZMod 11) ≠ 1) hmul

def isPP (x : ℕ) : Bool :=
  x == 4 || x == 8 || x == 9 || x == 16

lemma isPP_iff {n : ℕ} (hn : n < 10) (i j : Fin n) :
    (∃ m k : Fin (2 * n + 1), 2 ≤ k.val ∧ m.val ^ k.val = i.val + j.val + 2) ↔
      isPP (i.val + j.val + 2) = true := by
  have hbound : i.val + j.val + 2 ≤ 18 := by omega
  constructor
  · rintro ⟨⟨mv, hmv⟩, ⟨kv, hkv⟩, hk, he⟩
    dsimp only at hk he
    have hm_lt : mv < 5 := by
      by_contra! hm5
      have h1 : 5 ^ 2 ≤ mv ^ 2 := Nat.pow_le_pow_left hm5 2
      have h2 : mv ^ 2 ≤ mv ^ kv := Nat.pow_le_pow_right (by omega) hk
      omega
    have hm2 : 2 ≤ mv := by
      by_contra! hm2
      interval_cases mv
      · rw [zero_pow (by omega)] at he; omega
      · rw [one_pow] at he; omega
    have hk_lt : kv < 5 := by
      by_contra! hk5
      have h1 : 2 ^ 5 ≤ 2 ^ kv := Nat.pow_le_pow_right (by decide) hk5
      have h2 : 2 ^ kv ≤ mv ^ kv := Nat.pow_le_pow_left hm2 kv
      omega
    interval_cases mv <;> interval_cases kv <;> simp_all [isPP]
  · intro hp
    simp only [isPP, Bool.or_eq_true, beq_iff_eq] at hp
    rcases hp with ((h | h) | h) | h
    · exact ⟨⟨2, by omega⟩, ⟨2, by omega⟩, by simp, by simp [h]⟩
    · exact ⟨⟨2, by omega⟩, ⟨3, by omega⟩, by simp, by simp [h]⟩
    · exact ⟨⟨3, by omega⟩, ⟨2, by omega⟩, by simp, by simp [h]⟩
    · exact ⟨⟨4, by omega⟩, ⟨2, by omega⟩, by simp, by simp [h]⟩

def Bfast (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if isPP (i.val + j.val + 2) then 1 else 0

lemma B_eq_Bfast {n : ℕ} (hn : n < 10) :
    (Matrix.of fun i j : Fin n =>
      if ∃ m k : Fin (2 * n + 1), 2 ≤ k.val ∧ m.val ^ k.val = i.val + j.val + 2 then (1 : ℤ) else 0) =
    Bfast n := by
  ext i j
  simp only [Matrix.of_apply, Bfast]
  by_cases h : isPP (i.val + j.val + 2) = true
  · rw [if_pos ((isPP_iff hn i j).mpr h), if_pos h]
  · rw [if_neg (mt (isPP_iff hn i j).mp h), if_neg h]

end P_oeis_a293462_R1_H2_R1_H1

open P_oeis_a293462_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a293462_R1_H2_R1.H1 := by
  intro n hn
  dsimp only
  rw [B_eq_Bfast hn]
  interval_cases n
  · refine iff_of_false ?_ (by decide)
    exact modByMonic_ne_zero_of_zmod11_inv (Bfast 0) ![] (by decide)
  · refine iff_of_false ?_ (by decide)
    exact modByMonic_ne_zero_of_zmod11_inv (Bfast 1) ![![3]] (by decide)
  · refine iff_of_false ?_ (by decide)
    exact modByMonic_ne_zero_of_zmod11_inv (Bfast 2) ![![3, 0], ![0, 4]] (by decide)
  · refine iff_of_false ?_ (by decide)
    exact modByMonic_ne_zero_of_zmod11_inv (Bfast 3)
      ![![1, 0, 3], ![0, 4, 0], ![3, 0, 1]] (by decide)
  · refine iff_of_false ?_ (by decide)
    exact modByMonic_ne_zero_of_zmod11_inv (Bfast 4)
      ![![1, 0, 3, 0], ![0, 4, 0, 0], ![3, 0, 1, 0], ![0, 0, 0, 4]] (by decide)
  · refine iff_of_false ?_ (by decide)
    exact modByMonic_ne_zero_of_zmod11_inv (Bfast 5)
      ![![3, 0, 0, 10, 8], ![0, 4, 0, 0, 0], ![0, 0, 0, 7, 10],
        ![10, 0, 7, 10, 7], ![8, 0, 10, 7, 10]] (by decide)
  · refine iff_of_true ?_ (by decide)
    exact modByMonic_eq_zero_of_golden_kernel (Bfast 6)
      ![0, 0, 0, 0, -1, 1] ![0, 1, 0, -1, 0, 0]
      ⟨5, Or.inl (by decide)⟩ (by decide) (by decide)
  · refine iff_of_false ?_ (by decide)
    exact modByMonic_ne_zero_of_zmod11_inv (Bfast 7)
      ![![3, 8, 0, 2, 6, 2, 0], ![8, 10, 0, 2, 6, 8, 10], ![0, 0, 0, 7, 10, 0, 0],
        ![2, 2, 7, 0, 10, 5, 1], ![6, 6, 10, 10, 8, 4, 3],
        ![2, 8, 0, 5, 4, 5, 8], ![0, 10, 0, 1, 3, 8, 0]] (by decide)
  · refine iff_of_true ?_ (by decide)
    exact modByMonic_eq_zero_of_golden_kernel (Bfast 8)
      ![-1, 1, 0, -2, 3, -2, 0, 1] ![1, -1, 0, 1, -2, 1, 0, 0]
      ⟨7, Or.inl (by decide)⟩ (by decide) (by decide)
  · refine iff_of_true ?_ (by decide)
    exact modByMonic_eq_zero_of_golden_kernel (Bfast 9)
      ![-1, 1, 0, -2, 3, -2, 0, 1, 0] ![1, -1, 0, 1, -2, 1, 0, 0, 0]
      ⟨7, Or.inl (by decide)⟩ (by decide) (by decide)
