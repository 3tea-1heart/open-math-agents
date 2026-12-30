import OMAReductions.R_minc_wang_nonvanishing_hadamard_permanent_R1_H2_R1
import Mathlib

-- Credit: @GusEllerm

namespace OMA.P_minc_wang_nonvanishing_hadamard_permanent_R1_H2_R1_H2

open Matrix hiding IsHadamard
open Finset OMA.S_minc_wang_nonvanishing_hadamard_permanent

private def signVec {n : ℕ} (x : Fin n → Bool) (i : Fin n) : ℤ :=
  if x i then (-1 : ℤ) else 1

private lemma hadamard_transpose_mul {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (hn : 0 < n) (hb : IsHadamard B) :
    Bᵀ * B = (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  let Bq : Matrix (Fin n) (Fin n) ℚ := B.map (Int.cast : ℤ → ℚ)
  have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hright : Bq * ((n : ℚ)⁻¹ • Bqᵀ) = 1 := by
    rw [Matrix.mul_smul]
    have hmul : Bq * Bqᵀ = (n : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
      ext i j
      have h := congrFun (congrFun hb.2 i) j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero] at h ⊢
      have hq : ((∑ k, B i k * B j k : ℤ) : ℚ) = ((if i = j then (n : ℤ) else 0 : ℤ) : ℚ) :=
        congrArg (Int.cast : ℤ → ℚ) h
      simpa [Bq, Matrix.map_apply] using hq
    rw [hmul, smul_smul, inv_mul_cancel₀ hnq, one_smul]
  have hdet : IsUnit Bq.det := isUnit_iff_ne_zero.mpr fun h0 => by
    have hd := congrArg Matrix.det hright
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hd
    exact zero_ne_one hd
  have hinv : Bq⁻¹ * Bq = 1 := Matrix.nonsing_inv_mul Bq hdet
  have heq : ((n : ℚ)⁻¹ • Bqᵀ) = Bq⁻¹ := by
    calc
      ((n : ℚ)⁻¹ • Bqᵀ) = 1 * ((n : ℚ)⁻¹ • Bqᵀ) := by rw [one_mul]
      _ = (Bq⁻¹ * Bq) * ((n : ℚ)⁻¹ • Bqᵀ) := by rw [hinv]
      _ = Bq⁻¹ * (Bq * ((n : ℚ)⁻¹ • Bqᵀ)) := by rw [Matrix.mul_assoc]
      _ = Bq⁻¹ := by rw [hright, mul_one]
  have hleft : ((n : ℚ)⁻¹ • Bqᵀ) * Bq = 1 := by rw [heq]; exact hinv
  have hleft' : Bqᵀ * Bq = (n : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
    have := congrArg (fun M => (n : ℚ) • M) hleft
    rw [Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hnq, one_smul] at this
    exact this
  ext i j
  have hij := congrFun (congrFun hleft' i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Bq, Matrix.map_apply] at hij ⊢
  have hij' : ((∑ k, B k i * B k j : ℤ) : ℚ) = ((if i = j then (n : ℤ) else 0 : ℤ) : ℚ) := by
    simpa using hij
  exact Int.cast_injective hij'

private lemma prod_signVec_eq_neg_one_pow {n : ℕ} (x : Fin n → Bool) (s : Finset (Fin n)) :
    (∏ j ∈ s, signVec x j) = (-1 : ℤ) ^ (s.filter (fun j => x j = true)).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, filter_insert, ih]
    cases hxa : x a
    · have hsa : signVec x a = 1 := by simp [signVec, hxa]
      rw [hsa, one_mul, if_neg (by simp)]
    · have hsa : signVec x a = -1 := by simp [signVec, hxa]
      have hnot : a ∉ s.filter (fun j => x j = true) := by simp [ha]
      rw [hsa, if_pos rfl, card_insert_of_notMem hnot, pow_succ']

private lemma sum_signVec_eq {n : ℕ} (x : Fin n → Bool) :
    (∑ j : Fin n, signVec x j) =
      (n : ℤ) - 2 * ((univ.filter (fun j : Fin n => x j = true)).card : ℤ) := by
  have hsum : ∀ j : Fin n, signVec x j = 1 - 2 * (if x j = true then (1 : ℤ) else 0) := by
    intro j
    unfold signVec
    cases x j <;> simp
  simp_rw [hsum, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin]
  have hcard : (∑ j : Fin n, if x j = true then (1 : ℤ) else 0) =
      ((univ.filter (fun j : Fin n => x j = true)).card : ℤ) := by
    rw [← sum_filter]
    simp
  rw [hcard]
  ring

private lemma four_dvd_mulVec {n : ℕ} {k : ℤ} (hn : (n : ℤ) = 4 * k)
    (B : Matrix (Fin n) (Fin n) ℤ) (z : Fin n) (hb : IsHadamard B)
    (hr : ∀ j, B z j = 1) (x : Fin n → Bool) (hprod : (∏ j : Fin n, signVec x j) = 1)
    (i : Fin n) :
    (4 : ℤ) ∣ (B *ᵥ signVec x) i := by
  have hrow : (∑ j : Fin n, B i j) = if i = z then (n : ℤ) else 0 := by
    have h := congrFun (congrFun hb.2 i) z
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero] at h
    simpa [hr] using h
  have h4row : (4 : ℤ) ∣ ∑ j : Fin n, B i j := by
    rw [hrow]
    split_ifs
    · exact ⟨k, by omega⟩
    · exact dvd_zero 4
  have hcard_even : Even (univ.filter (fun j : Fin n => x j = true)).card := by
    rw [prod_signVec_eq_neg_one_pow] at hprod
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    rw [Odd.neg_one_pow hodd] at hprod
    omega
  obtain ⟨m, hm⟩ := hcard_even
  have hterm : ∀ j : Fin n,
      B i j * signVec x j =
        B i j - 2 * (if x j = true then (1 : ℤ) else 0) +
          4 * ((if B i j = 1 then (0 : ℤ) else 1) * (if x j = true then (1 : ℤ) else 0)) := by
    intro j
    rcases hb.1 i j with hB | hB <;> unfold signVec <;> cases x j <;> simp [hB]
  have hsum : (B *ᵥ signVec x) i =
      (∑ j : Fin n, B i j) - 2 * ((univ.filter (fun j : Fin n => x j = true)).card : ℤ) +
        4 * ∑ j : Fin n,
          (if B i j = 1 then (0 : ℤ) else 1) * (if x j = true then (1 : ℤ) else 0) := by
    simp only [mulVec, dotProduct]
    simp_rw [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    have hcard : (∑ j : Fin n, if x j = true then (1 : ℤ) else 0) =
        ((univ.filter (fun j : Fin n => x j = true)).card : ℤ) := by
      rw [← sum_filter]; simp
    rw [hcard]
  rw [hsum]
  obtain ⟨r, hr'⟩ := h4row
  refine ⟨r - (m : ℤ) + ∑ j : Fin n,
      (if B i j = 1 then (0 : ℤ) else 1) * (if x j = true then (1 : ℤ) else 0), ?_⟩
  have hm' : ((univ.filter (fun j : Fin n => x j = true)).card : ℤ) = (m : ℤ) + (m : ℤ) := by
    exact_mod_cast hm
  rw [hr', hm']
  ring

private lemma solve_H2 (n : ℕ) (k : ℤ) (hk : 0 < k) (hn : (n : ℤ) = 4 * k)
    (B : Matrix (Fin n) (Fin n) ℤ) (z : Fin n) (hb : IsHadamard B)
    (hr : ∀ j, B z j = 1) (hc : ∀ i, B i z = 1) :
    let E := univ.filter (fun x : Fin n → Bool => signVec x z = 1 ∧ (∏ j, signVec x j) = 1)
    ∃ g : (Fin n → Bool) → (Fin n → ℤ), Set.InjOn g ↑E ∧
      (∀ x ∈ E, B *ᵥ signVec x = (4 : ℤ) • g x) ∧
      ∀ v, v ∈ E.image g ↔
        (∑ i, v i) = k ∧ (∑ i, v i ^ 2) = k ^ 2 ∧
          ∀ j, (2 * k) ∣ (Bᵀ *ᵥ v) j - k := by
  intro E
  have hn_pos : 0 < n := by omega
  have hBtB : Bᵀ * B = (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) :=
    hadamard_transpose_mul B hn_pos hb
  let g : (Fin n → Bool) → (Fin n → ℤ) := fun x i => (B *ᵥ signVec x) i / 4
  have hg_mul : ∀ x ∈ E, B *ᵥ signVec x = (4 : ℤ) • g x := by
    intro x hx
    have hprod : (∏ j : Fin n, signVec x j) = 1 := (mem_filter.mp hx).2.2
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, g]
    exact (Int.mul_ediv_cancel' (four_dvd_mulVec hn B z hb hr x hprod i)).symm
  have hinj : Set.InjOn g ↑E := by
    intro x hx y hy hxy
    have hmv : B *ᵥ signVec x = B *ᵥ signVec y := by
      rw [hg_mul x hx, hg_mul y hy, hxy]
    have hleft : (n : ℤ) • signVec x = (n : ℤ) • signVec y := by
      calc
        (n : ℤ) • signVec x = ((n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) *ᵥ signVec x := by
          simp
        _ = (Bᵀ * B) *ᵥ signVec x := by rw [hBtB]
        _ = Bᵀ *ᵥ (B *ᵥ signVec x) := by rw [← Matrix.mulVec_mulVec]
        _ = Bᵀ *ᵥ (B *ᵥ signVec y) := by rw [hmv]
        _ = (Bᵀ * B) *ᵥ signVec y := by rw [Matrix.mulVec_mulVec]
        _ = ((n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) *ᵥ signVec y := by rw [hBtB]
        _ = (n : ℤ) • signVec y := by simp
    funext j
    have hj := congrFun hleft j
    simp only [Pi.smul_apply, smul_eq_mul] at hj
    have htj : signVec x j = signVec y j := mul_left_cancel₀ (by omega : (n : ℤ) ≠ 0) hj
    unfold signVec at htj
    cases hxj : x j <;> cases hyj : y j <;> simp_all
  refine ⟨g, hinj, hg_mul, ?_⟩
  intro v
  constructor
  · intro hv
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
    have hxz : signVec x z = 1 := (mem_filter.mp hx).2.1
    have h4v : (4 : ℤ) • g x = B *ᵥ signVec x := (hg_mul x hx).symm
    have hcolsum : ∀ j : Fin n, (∑ i : Fin n, B i j) = if z = j then (n : ℤ) else 0 := by
      intro j
      have h := congrFun (congrFun hBtB z) j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero] at h
      simpa [hc] using h
    have hsum1 : (∑ i : Fin n, g x i) = k := by
      have h4 : (4 : ℤ) * ∑ i : Fin n, g x i = 4 * k := by
        calc
          (4 : ℤ) * ∑ i : Fin n, g x i = ∑ i : Fin n, (4 : ℤ) * g x i := by rw [mul_sum]
          _ = ∑ i : Fin n, (B *ᵥ signVec x) i := by
            apply sum_congr rfl; intro i _; exact congrFun h4v i
          _ = ∑ i : Fin n, ∑ j : Fin n, B i j * signVec x j := rfl
          _ = ∑ j : Fin n, ∑ i : Fin n, B i j * signVec x j := sum_comm
          _ = ∑ j : Fin n, (∑ i : Fin n, B i j) * signVec x j := by
            apply sum_congr rfl; intro j _; rw [sum_mul]
          _ = ∑ j : Fin n, (if z = j then (n : ℤ) else 0) * signVec x j := by
            apply sum_congr rfl; intro j _; rw [hcolsum j]
          _ = (n : ℤ) * signVec x z := by simp
          _ = 4 * k := by rw [hxz, hn, mul_one]
      omega
    have hsum2 : (∑ i : Fin n, g x i ^ 2) = k ^ 2 := by
      have h16 : (16 : ℤ) * ∑ i : Fin n, g x i ^ 2 = 16 * k ^ 2 := by
        have hdot : ((4 : ℤ) • g x) ⬝ᵥ ((4 : ℤ) • g x) =
            (16 : ℤ) * ∑ i : Fin n, g x i ^ 2 := by
          simp only [dotProduct, Pi.smul_apply, smul_eq_mul, mul_sum]
          apply sum_congr rfl; intro i _; ring
        have hrhs : (B *ᵥ signVec x) ⬝ᵥ (B *ᵥ signVec x) = (n : ℤ) * (n : ℤ) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hBtB]
          simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply,
            smul_eq_mul]
          have hsq : (∑ j : Fin n, signVec x j * signVec x j) = (n : ℤ) := by
            have h1 : ∀ j : Fin n, signVec x j * signVec x j = 1 := by
              intro j; unfold signVec; cases x j <;> simp
            simp_rw [h1]
            simp
          simp_rw [mul_assoc]
          rw [← mul_sum, hsq]
        rw [← hdot, h4v, hrhs, hn]
        ring
      omega
    have hdiv : ∀ j : Fin n, (2 * k) ∣ (Bᵀ *ᵥ g x) j - k := by
      intro j
      have h4j : (4 : ℤ) * (Bᵀ *ᵥ g x) j = 4 * k * signVec x j := by
        have hv1 : (Bᵀ *ᵥ ((4 : ℤ) • g x)) j = (4 : ℤ) * (Bᵀ *ᵥ g x) j := by
          rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        have hv2 : (Bᵀ *ᵥ (B *ᵥ signVec x)) j = (n : ℤ) * signVec x j := by
          rw [Matrix.mulVec_mulVec, hBtB, Matrix.smul_mulVec, Matrix.one_mulVec,
            Pi.smul_apply, smul_eq_mul]
        rw [← hv1, h4v, hv2, hn]
      have hval : (Bᵀ *ᵥ g x) j = k * signVec x j := by linarith
      rw [hval]
      cases h : x j
      · simp only [signVec, h, Bool.false_eq_true, ↓reduceIte]; exact ⟨0, by ring⟩
      · simp only [signVec, h, ↓reduceIte]; exact ⟨-1, by ring⟩
    exact ⟨hsum1, hsum2, hdiv⟩
  · rintro ⟨hv1, hv2, hdiv⟩
    choose q hq using hdiv
    let u : Fin n → ℤ := fun j => 1 + 2 * q j
    have hBtv : Bᵀ *ᵥ v = k • u := by
      funext j
      have hj := hq j
      simp only [Pi.smul_apply, smul_eq_mul, u]
      linarith
    have husq_sum : (∑ j : Fin n, u j ^ 2) = (n : ℤ) := by
      have hdot : (Bᵀ *ᵥ v) ⬝ᵥ (Bᵀ *ᵥ v) = (n : ℤ) * k ^ 2 := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
          Matrix.mulVec_mulVec, hb.2, Matrix.smul_mulVec, Matrix.one_mulVec]
        simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
        have hvv : (∑ i : Fin n, v i * v i) = k ^ 2 := by
          simpa [sq] using hv2
        simp_rw [mul_assoc]
        rw [← mul_sum, hvv]
      have hlhs : (Bᵀ *ᵥ v) ⬝ᵥ (Bᵀ *ᵥ v) = k ^ 2 * ∑ j : Fin n, u j ^ 2 := by
        rw [hBtv]
        simp only [dotProduct, Pi.smul_apply, smul_eq_mul, mul_sum]
        apply sum_congr rfl; intro j _; ring
      rw [hlhs] at hdot
      have hk2 : k ^ 2 ≠ 0 := by nlinarith
      exact mul_left_cancel₀ hk2 (by rw [hdot, mul_comm])
    have hu_ge : ∀ j : Fin n, 1 ≤ u j ^ 2 := by
      intro j
      have h : u j ≤ -1 ∨ 1 ≤ u j := by dsimp only [u]; omega
      rcases h with h | h <;> nlinarith
    have hu_eq : ∀ j : Fin n, u j ^ 2 = 1 := by
      intro j₀
      by_contra hne
      have hgt : 2 ≤ u j₀ ^ 2 := by have := hu_ge j₀; omega
      have hsum_gt : (n : ℤ) < ∑ j : Fin n, u j ^ 2 := by
        rw [← add_sum_erase _ _ (mem_univ j₀)]
        have hrest : ((n : ℤ) - 1) ≤ ∑ j ∈ univ.erase j₀, u j ^ 2 := by
          calc
            (n : ℤ) - 1 = ∑ _j ∈ univ.erase j₀, (1 : ℤ) := by
              rw [sum_const, card_erase_of_mem (mem_univ j₀), card_univ, Fintype.card_fin]
              simp only [nsmul_eq_mul, mul_one]
              omega
            _ ≤ ∑ j ∈ univ.erase j₀, u j ^ 2 := sum_le_sum (fun j _ => hu_ge j)
        omega
      omega
    have hu_pm : ∀ j : Fin n, u j = 1 ∨ u j = -1 := by
      intro j
      have h := hu_eq j
      have hfac : (u j - 1) * (u j + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    let x : Fin n → Bool := fun j => decide (u j = -1)
    have htx : signVec x = u := by
      funext j
      rcases hu_pm j with h1 | h1 <;> simp [signVec, x, h1]
    have hBtx : B *ᵥ signVec x = (4 : ℤ) • v := by
      have hk_eq : k • (B *ᵥ signVec x) = k • ((4 : ℤ) • v) := by
        calc
          k • (B *ᵥ signVec x) = B *ᵥ (k • u) := by rw [htx, Matrix.mulVec_smul]
          _ = B *ᵥ (Bᵀ *ᵥ v) := by rw [hBtv]
          _ = (B * Bᵀ) *ᵥ v := by rw [Matrix.mulVec_mulVec]
          _ = ((n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) *ᵥ v := by rw [hb.2]
          _ = (n : ℤ) • v := by simp
          _ = k • ((4 : ℤ) • v) := by
            funext i; simp only [Pi.smul_apply, smul_eq_mul, hn]; ring
      funext i
      have hi := congrFun hk_eq i
      simp only [Pi.smul_apply, smul_eq_mul] at hi
      exact mul_left_cancel₀ (by omega : k ≠ 0) hi
    have hgx : g x = v := by
      funext i
      simp only [g, hBtx, Pi.smul_apply, smul_eq_mul]
      omega
    have hxz : signVec x z = 1 := by
      have hkz : k * signVec x z = k := by
        calc
          k * signVec x z = (k • u) z := by rw [htx, Pi.smul_apply, smul_eq_mul]
          _ = (Bᵀ *ᵥ v) z := by rw [← hBtv]
          _ = ∑ i : Fin n, B i z * v i := rfl
          _ = ∑ i : Fin n, v i := by
            apply sum_congr rfl; intro i _; rw [hc i, one_mul]
          _ = k := hv1
      exact mul_left_cancel₀ (by omega : k ≠ 0) (by rw [hkz, mul_one])
    have hprod : (∏ j : Fin n, signVec x j) = 1 := by
      have hsumz : (∑ j : Fin n, signVec x j) = 4 * v z := by
        have hz := congrFun hBtx z
        simp only [mulVec, dotProduct, hr, one_mul, Pi.smul_apply, smul_eq_mul] at hz
        exact hz
      rw [sum_signVec_eq] at hsumz
      have heven : Even (univ.filter (fun j : Fin n => x j = true)).card := by
        rw [Nat.even_iff]
        omega
      rw [prod_signVec_eq_neg_one_pow]
      exact Even.neg_one_pow heven
    exact mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hxz, hprod⟩, hgx⟩

end OMA.P_minc_wang_nonvanishing_hadamard_permanent_R1_H2_R1_H2

theorem OMA.solution : OMA.R_minc_wang_nonvanishing_hadamard_permanent_R1_H2_R1.H2 :=
  OMA.P_minc_wang_nonvanishing_hadamard_permanent_R1_H2_R1_H2.solve_H2
