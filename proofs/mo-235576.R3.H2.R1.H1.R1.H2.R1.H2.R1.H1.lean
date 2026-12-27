import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H2_R1

-- Credit: @mjkang-estrella
-- Question (part 1): https://mathoverflow.net/questions/235576
-- Formalization by @mgv27. R3 by @bigdegenenergy, with the split by @lee-pedri.
-- Source for the cofactor equation, the gap and the factorization setup:
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-235576.R3.H2.R1.H1.R1.H2.R1.H2.R1.lean
-- For K = 27, see the sibling reduction:
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-235576.R3.H2.R1.H1.R1.H2.R1.H1.R1.lean
-- Related prior work, found after deriving the argument here: @ordinarybob's
-- delta identity in R2 and the same second root for ODD PRIME quotient
-- in @wqty123's R2.H2 (credited there to @zxcipo753).
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-235576.R2.lean
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-235576.R2.H2.lean
--
-- Here K - 1 is even and composite. Work directly with the cofactor balance.
-- A positive even defect forces the smaller exponent to be 1. The larger
-- prime power then divides a positive number below q^4. With both exponents
-- 1, evaluation at q = -1 gives q+1 ∣ (p-K)(p+1), hence D^2 < 2K.
-- The quadratic for p+q would have an integral root strictly between 0 and 1.

namespace TwoOddFactors

open ArithmeticFunction

-- The other integral root must be positive. Evaluation at 1 contradicts this.
private lemma other_root (K D S : ℤ) (hK : 3 ≤ K) (hD : 2 ≤ D) (hS : 1 < S)
    (hsmall : D ^ 2 < 2 * K)
    (heq : S * (D * (K + 1) + 3 * K - 1 - S) = D * (D + K + 1)) : False := by
  let T := D * (K + 1) + 3 * K - 1 - S
  have hT : 1 ≤ T := by
    have h : 0 < S * T := by
      rw [show S * T = _ from heq]
      exact mul_pos (by omega) (by omega)
    by_contra! ht
    exact h.not_ge (mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega))
  have h := mul_nonneg (show 0 ≤ S - 1 by omega) (show 0 ≤ T - 1 by omega)
  unfold T at h
  linarith only [h, heq, hK, hsmall]

-- When both prime powers are squares, q+1 divides a small expression.
private lemma squares (K p q D : ℤ) (hK : 3 ≤ K) (hkp : K < p) (hpq : p < q)
    (hD : 2 ≤ D) (hdef : D = K * (p + q - 1) - p * q)
    (hb : (D - 1) * p ^ 2 < (K - 1) * q)
    (heq : (K - 1) * (p ^ 2 + p + 1) * (q ^ 2 + q + 1) = K * p ^ 2 * q ^ 2 - 1) :
    False := by
  have hd : q + 1 ∣ (p - K) * (p + 1) := by
    refine ⟨(K - 1) * (p ^ 2 + p + 1) * q - K * p ^ 2 * (q - 1), ?_⟩
    linarith only [heq]
  have hq := Int.le_of_dvd (mul_pos (by omega) (by omega)) hd
  have hp : 0 < p := by omega
  have hp2 : 0 < p ^ 2 := by positivity
  have hDle : D ≤ p - K := by
    have aux : (K - 1) * (p + 1) < p ^ 2 := by
      nlinarith only [hp, hkp]
    have h := mul_lt_mul_of_pos_right aux (show 0 < p-K by omega)
    have h' := mul_lt_mul_of_pos_left (show q < (p-K)*(p+1) by omega)
      (show 0 < K-1 by omega)
    have : (D-1) * p ^ 2 < (p-K) * p ^ 2 := by linarith only [hb, h, h']
    have := lt_of_mul_lt_mul_right this hp2.le
    omega
  have hsmall : D ^ 2 < 2*K := by
    have h1 : (p-K)*q < K*p := by linarith only [hdef, hD, hK]
    have h2 := mul_lt_mul_of_pos_left hb (show 0 < p-K by omega)
    have h3 := mul_lt_mul_of_pos_left h1 (show 0 < K-1 by omega)
    have h4 := mul_lt_mul_of_pos_right (show K-1 < p by omega)
      (show 0 < K*p by exact mul_pos (by omega) hp)
    have h5 : (p-K)*(D-1)*p^2 < K*p^2 := by linarith only [h2,h3,h4]
    have h6 := lt_of_mul_lt_mul_right h5 hp2.le
    nlinarith only [h6, hD, mul_le_mul_of_nonneg_right hDle (show 0 ≤ D-1 by omega)]
  apply other_root K D (p+q) hK hD (by omega) hsmall
  rw [hdef]
  linarith only [heq]

private lemma exclude (K p q U V : ℤ) (hK : 3 ≤ K) (hkp : K < p) (hpq : p < q)
    (ok : Odd K) (op : Odd p) (oq : Odd q)
    (hu : U = p ^ 2 ∨ p ^ 4 ≤ U) (hv : V = q ^ 2 ∨ q ^ 4 ≤ V)
    (heq : (K-1) * (p*U-1) * (q*V-1) = (K*U*V-1) * (p-1) * (q-1)) : False := by
  let D := K * (p+q-1) - p*q
  let C := (K-1) + (p-1)*(q-1)
  have hp : 3 < p := by omega
  have hq : 3 < q := by omega
  have hC : 0 < C := by
    unfold C
    exact add_pos (by omega) (mul_pos (by omega) (by omega))
  have hU : p^2 ≤ U := hu.elim (fun h => h.ge)
    (fun h => (pow_le_pow_right₀ (by omega : 1 ≤ p) (by decide : 2 ≤ 4)).trans h)
  have hV : q^2 ≤ V := hv.elim (fun h => h.ge)
    (fun h => (pow_le_pow_right₀ (by omega : 1 ≤ q) (by decide : 2 ≤ 4)).trans h)
  have hU0 : 0 < U := lt_of_lt_of_le (by positivity) hU
  have hV0 : 0 < V := lt_of_lt_of_le (by positivity) hV
  have hE : D * U * V = (K-1)*q*V + (K-1)*p*U - C := by
    unfold D C
    linarith only [heq]
  have hD : 2 ≤ D := by
    have h1 : C < (K-1)*q*V := by
      have h2 : C < q^2 := by
        unfold C
        nlinarith only [hkp, hpq, hp, hq]
      have h3 : 1 ≤ (K-1)*q := by nlinarith only [hK,hq]
      exact h2.trans_le (hV.trans (le_mul_of_one_le_left hV0.le h3))
    have h2 : 0 < D * U * V := by
      rw [hE]
      have h3 : 0 < (K-1)*p*U := mul_pos (mul_pos (by omega) (by omega)) hU0
      omega
    have h3 := pos_of_mul_pos_left (pos_of_mul_pos_left h2 hV0.le) hU0.le
    have hd : Even D := (ok.mul ((op.add_odd oq).sub_odd odd_one)).sub_odd (op.mul oq)
    obtain ⟨t, ht⟩ := hd
    omega
  have hqsmall : q < p^2 := by
    have h1 : (p-K)*q < K*p := by unfold D at hD; linarith
    have h2 := le_mul_of_one_le_left (show 0 ≤ q by omega) (show 1 ≤ p-K by omega)
    nlinarith only [h1,h2,hkp,hp]
  have hb : (D-1)*U < (K-1)*q := by
    have h1 : (K-1)*p < V := by nlinarith only [hV,hkp,hpq,hp,hq]
    have h2 := mul_lt_mul_of_pos_right h1 hU0
    apply lt_of_mul_lt_mul_right _ hV0.le
    linarith only [hE,h2,hC]
  have hUs : U = p^2 := by
    rcases hu with h|h
    · exact h
    have h1 := mul_lt_mul_of_pos_left hqsmall (show 0 < K-1 by omega)
    have h2 := mul_lt_mul_of_pos_right (show K-1 < p^2 by omega) (show 0 < p^2 by positivity)
    have h3 := le_mul_of_one_le_left hU0.le (show 1 ≤ D-1 by omega)
    linarith only [h1,h2,h3,h,hb]
  subst U
  have hVs : V = q^2 := by
    rcases hv with h|h
    · exact h
    have h1 : V ∣ (K-1)*p^3-C := by
      refine ⟨D*p^2-(K-1)*q, ?_⟩
      linarith only [hE]
    have h2 : C < (K-1)*p^3 := by
      have h3 := mul_lt_mul_of_pos_left hqsmall (show 0 < p-1 by omega)
      have h4 := le_mul_of_one_le_left (show 0 ≤ p^3 by positivity) (show 1 ≤ K-1 by omega)
      unfold C
      nlinarith only [h3,h4,hkp,hp]
    have h3 := Int.le_of_dvd (sub_pos.mpr h2) h1
    have h4 := mul_lt_mul_of_pos_right (show K-1 < p by omega) (show 0 < p^3 by positivity)
    have h5 := pow_le_pow_left₀ (by omega : 0 ≤ p) hpq.le 4
    linarith only [h3,h4,h5,hC,h]
  subst V
  apply squares K p q D hK hkp hpq hD rfl hb
  apply mul_right_cancel₀ (show (p-1)*(q-1) ≠ 0 from
    ne_of_gt (mul_pos (by omega) (by omega)))
  linarith only [heq]

private lemma prime_block {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ((p : ℤ)-1) * (sigma 1 (p^k) : ℤ) = (p : ℤ) * (p : ℤ)^k - 1 := by
  rw [sigma_one_apply_prime_pow hp]
  push_cast
  rw [mul_comm, geom_sum_mul, pow_succ']

private lemma even_power {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    (p : ℤ)^(k*2) = (p : ℤ)^2 ∨ (p : ℤ)^4 ≤ (p : ℤ)^(k*2) := by
  by_cases h : k = 1
  · left
    rw [h]
  · right
    exact pow_le_pow_right₀ (by exact_mod_cast hp.one_le) (by omega)

private lemma reduce_to_blocks {K m : ℕ} (hK : 3 < K) (ok : Odd K) (hk : ¬ K.Prime)
    (hm : m ≠ 0) (hcard : m.primeFactors.card = 2)
    (hge : ∀ p : ℕ, p.Prime → p ∣ m → K ≤ p)
    (heq : (K-1) * (sigma 1 (m^2) - m^2) = m^2 - 1) : False := by
  obtain ⟨u,v,huv,hf⟩ := Finset.card_eq_two.mp hcard
  obtain ⟨p,q,hpq,hs⟩ : ∃ p q : ℕ, p < q ∧ m.primeFactors = {p,q} := by
    rcases lt_or_gt_of_ne huv with h|h
    · exact ⟨u,v,h,hf⟩
    · exact ⟨v,u,h,hf.trans (Finset.pair_comm _ _)⟩
  obtain ⟨hp,hpm,_⟩ := Nat.mem_primeFactors.mp (show p ∈ m.primeFactors by simp [hs])
  obtain ⟨hq,hqm,_⟩ := Nat.mem_primeFactors.mp (show q ∈ m.primeFactors by simp [hs])
  have hkp : K < p := (hge p hp hpm).lt_of_ne (by rintro rfl; exact hk hp)
  have op : Odd (p : ℤ) := by exact_mod_cast hp.odd_of_ne_two (by omega)
  have oq : Odd (q : ℤ) := by exact_mod_cast hq.odd_of_ne_two (by omega)
  let a := m.factorization p
  let b := m.factorization q
  have ha : 0 < a := hp.factorization_pos_of_dvd hm hpm
  have hb : 0 < b := hq.factorization_pos_of_dvd hm hqm
  have hprod : m^2 = p^(a*2) * q^(b*2) := by
    have h := Nat.prod_primeFactors_pow_factorization hm
    rw [hs, Finset.prod_pair hpq.ne] at h
    exact (congrArg (· ^ 2) h).trans (by rw [mul_pow, ← pow_mul, ← pow_mul])
  have hsig : m^2 ≤ sigma 1 (m^2) := by
    rw [sigma_apply]
    simp only [pow_one]
    exact Finset.single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨dvd_rfl, pow_ne_zero 2 hm⟩)
  have hm2 : 1 ≤ m^2 := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hm)
  rw [hprod, isMultiplicative_sigma.map_mul_of_coprime
    ((Nat.coprime_primes hp hq).mpr hpq.ne |>.pow _ _)] at heq hsig
  rw [hprod] at hm2
  zify [show 1 ≤ K by omega, hm2, hsig] at heq
  apply exclude K p q ((p : ℤ)^(a*2)) ((q : ℤ)^(b*2)) (by omega)
    (by omega) (by omega) (by exact_mod_cast ok) op oq (even_power hp ha) (even_power hq hb)
  rw [← prime_block hp, ← prime_block hq]
  linear_combination ((p : ℤ)-1) * ((q : ℤ)-1) * heq

end TwoOddFactors

open ArithmeticFunction

theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro a m ha hm hcard hge _ _ heq
  have hK : 3 < 3 ^ (2*a+1) := by
    exact lt_of_lt_of_le (show 3 < 3^2 by decide) (Nat.pow_le_pow_right (by decide) (by omega))
  have hk : ¬ (3 ^ (2*a+1)).Prime := by
    intro h
    have hd : 3 ∣ 3 ^ (2*a+1) := dvd_pow_self _ (by omega)
    rcases (Nat.dvd_prime h).mp hd with h|h <;> omega
  exact TwoOddFactors.reduce_to_blocks hK ((by decide : Odd (3 : ℕ)).pow) hk
    (by rintro rfl; simp at hm) hcard hge heq
