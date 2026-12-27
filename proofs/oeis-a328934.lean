import OMAStatements.S_oeis_a328934
import Mathlib

namespace OMA.P_oeis_a328934

open ArithmeticFunction OMA.S_oeis_a328934

def W : ℕ := 34594560

lemma p5 : Nat.Prime 5 := by decide
lemma p7 : Nat.Prime 7 := by decide
lemma p11 : Nat.Prime 11 := by decide
lemma p13 : Nat.Prime 13 := by decide

lemma smul {a b t : ℕ} (h : a.Coprime b) : sigma t (a * b) = sigma t a * sigma t b :=
  isMultiplicative_sigma.map_mul_of_coprime h

lemma sp {p t : ℕ} (hp : p.Prime) : sigma t p = 1 + p ^ t := by
  nth_rw 1 [← pow_one p]
  rw [sigma_apply_prime_pow hp]; simp [Finset.sum_range_succ]

lemma s1001 (t : ℕ) : sigma t 1001 = (1 + 7 ^ t) * (1 + 11 ^ t) * (1 + 13 ^ t) := by
  rw [show (1001 : ℕ) = 7 * (11 * 13) by decide,
    smul (by decide : (7 : ℕ).Coprime (11 * 13)),
    smul (by decide : (11 : ℕ).Coprime 13), sp p7, sp p11, sp p13]
  ring

lemma s5005 (t : ℕ) : sigma t 5005 = (1 + 5 ^ t) * sigma t 1001 := by
  rw [show (5005 : ℕ) = 5 * 1001 by decide, smul (by decide), sp p5]

lemma d2 (t : ℕ) (ht : 1 ≤ t) : 2 ^ 8 ∣ 2 ^ t * sigma t 135135 := by
  by_cases h : 8 ≤ t
  · exact (pow_dvd_pow 2 h).trans (dvd_mul_right _ _)
  rw [show (135135 : ℕ) = 3 ^ 3 * 5005 by decide, smul (by decide),
    sigma_apply_prime_pow Nat.prime_three, s5005, s1001]
  have : t < 8 := by omega
  interval_cases t <;> norm_num [Finset.sum_range_succ]

lemma d3 (t : ℕ) (ht : 1 ≤ t) : 3 ^ 3 ∣ 3 ^ t * sigma t 1281280 := by
  by_cases h : 3 ≤ t
  · exact (pow_dvd_pow 3 h).trans (dvd_mul_right _ _)
  rw [show (1281280 : ℕ) = 2 ^ 8 * 5005 by decide, smul (by decide),
    sigma_apply_prime_pow Nat.prime_two, s5005, s1001]
  have : t < 3 := by omega
  interval_cases t <;> norm_num [Finset.sum_range_succ]

lemma sproj {p e m t : ℕ} (hp : p.Prime) (hc : (p ^ e).Coprime m)
    (hd : p ^ e ∣ p ^ t * sigma t m) :
    sigma t (p ^ e * m) ≡ sigma t m [MOD p ^ e] := by
  rw [smul hc, sigma_apply_prime_pow hp, Finset.sum_range_succ']
  simp only [zero_mul, pow_zero, Nat.succ_mul, pow_add, ← Finset.sum_mul]
  simpa only [mul_assoc, add_mul, one_mul, zero_add] using
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd _)).add (Nat.ModEq.refl (sigma t m))

lemma sshift {m q t r : ℕ} (hc : m.Coprime q) (hr : q.totient ∣ r) :
    sigma (t + r) m ≡ sigma t m [MOD q] := by
  rw [sigma_apply, sigma_apply]
  apply Nat.ModEq.sum; intro d hd
  obtain ⟨j, rfl⟩ := hr
  rw [pow_add, pow_mul]
  simpa only [one_pow, mul_one] using
    ((Nat.ModEq.pow_totient (hc.coprime_dvd_left (Nat.mem_divisors.mp hd).1)).pow j).mul_left (d ^ t)

lemma pfac {p e m t : ℕ} (hp : p.Prime) (hc : (p ^ e).Coprime m) (hr : (p ^ e).totient ∣ 5760)
    (ht : p ^ e ∣ p ^ t * sigma t m) (ht' : p ^ e ∣ p ^ (t + 5760) * sigma (t + 5760) m) :
    sigma (t + 5760) (p ^ e * m) ≡ sigma t (p ^ e * m) [MOD p ^ e] :=
  (sproj hp hc ht').trans ((sshift hc.symm hr).trans (sproj hp hc ht).symm)

lemma per (t : ℕ) (ht : 1 ≤ t) : sigma (t + 5760) W ≡ sigma t W [MOD W] := by
  have pp {p m : ℕ} (hp : p.Prime) (hw : W = p * m) (hc : p.Coprime m) (hd : p.totient ∣ 5760) :
      sigma (t + 5760) W ≡ sigma t W [MOD p] := by
    rw [hw, ← pow_one p]
    exact pfac hp (by simpa using hc) (by simpa using hd)
      ((pow_dvd_pow p ht).trans (dvd_mul_right _ _))
      ((pow_dvd_pow p (by omega)).trans (dvd_mul_right _ _))
  have cb {a b : ℕ} (hc : a.Coprime b)
      (ha : sigma (t + 5760) W ≡ sigma t W [MOD a])
      (hb : sigma (t + 5760) W ≡ sigma t W [MOD b]) :=
    (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨ha, hb⟩
  have h2 : sigma (t + 5760) W ≡ sigma t W [MOD 256] := by
    rw [show (256 : ℕ) = 2 ^ 8 by decide, show W = 2 ^ 8 * 135135 by decide]
    exact pfac Nat.prime_two (by decide)
      (by rw [Nat.totient_prime_pow Nat.prime_two (by decide)]; decide)
      (d2 t ht) (d2 (t + 5760) (by omega))
  have h3 : sigma (t + 5760) W ≡ sigma t W [MOD 27] := by
    rw [show (27 : ℕ) = 3 ^ 3 by decide, show W = 3 ^ 3 * 1281280 by decide]
    exact pfac Nat.prime_three (by decide)
      (by rw [Nat.totient_prime_pow Nat.prime_three (by decide)]; decide)
      (d3 t ht) (d3 (t + 5760) (by omega))
  have h5 := pp p5 (by decide : W = 5 * 6918912) (by decide) (by rw [Nat.totient_prime p5]; decide)
  have h7 := pp p7 (by decide : W = 7 * 4942080) (by decide) (by rw [Nat.totient_prime p7]; decide)
  have h11 := pp p11 (by decide : W = 11 * 3144960) (by decide) (by rw [Nat.totient_prime p11]; decide)
  have h13 := pp p13 (by decide : W = 13 * 2661120) (by decide) (by rw [Nat.totient_prime p13]; decide)
  simpa only [show (256 * 27 * 5 * 7 * 11 * 13 : ℕ) = W by decide] using
    cb (by decide) (cb (by decide) (cb (by decide) (cb (by decide) (cb (by decide) h2 h3) h5) h7) h11) h13

lemma s0f : sigma 0 6918912 = 288 := by
  rw [show (6918912 : ℕ) = 2 ^ 8 * (3 ^ 3 * 1001) by decide,
    smul (by decide), smul (by decide),
    sigma_zero_apply_prime_pow Nat.prime_two, sigma_zero_apply_prime_pow Nat.prime_three, s1001]
  norm_num

lemma no0 : ¬ ∃ p : ℕ, 0 < p ∧ ∀ t : ℕ, 0 ≤ t →
    sigma (t + p) W % W = sigma t W % W := by
  rintro ⟨p, hp, h⟩
  have hr (j : ℕ) : sigma (j * p) W ≡ sigma 0 W [MOD W] := by
    induction j with
    | zero => rw [Nat.zero_mul]
    | succ j ih =>
      rw [Nat.succ_mul]
      exact (show sigma (j * p + p) W ≡ sigma (j * p) W [MOD W] from h (j * p) (Nat.zero_le _)).trans ih
  have hw : sigma 0 W = 576 := by
    rw [show W = 5 * 6918912 by decide, smul (by decide), sp p5, s0f]; norm_num
  have hpr : sigma (4 * p) W ≡ sigma (4 * p) 6918912 [MOD 5] := by
    rw [show W = 5 * 6918912 by decide]
    simpa only [pow_one] using sproj p5 (e := 1) (by decide)
      ((pow_dvd_pow 5 (by omega : 1 ≤ 4 * p)).trans (dvd_mul_right _ _))
  have hsh : sigma (4 * p) 6918912 ≡ sigma 0 6918912 [MOD 5] := by
    simpa only [zero_add] using sshift (t := 0) (r := 4 * p) (by decide)
      (by rw [Nat.totient_prime p5]; exact dvd_mul_right 4 p)
  have hf := ((hr 4).of_dvd (by decide : 5 ∣ W)).symm.trans (hpr.trans hsh)
  rw [hw, s0f] at hf
  exact (by decide : ¬ 576 ≡ 288 [MOD 5]) hf

lemma wpre : preperiod W = 1 := by
  let S : Set ℕ := {m | ∃ p : ℕ, 0 < p ∧ ∀ t : ℕ, m ≤ t → sigma (t + p) W % W = sigma t W % W}
  have h1 : 1 ∈ S := ⟨5760, by decide, per⟩
  have hle : sInf S ≤ 1 := Nat.sInf_le h1
  have hm : sInf S ∈ S := Nat.sInf_mem ⟨1, h1⟩
  have hne : sInf S ≠ 0 := fun h => no0 (by rwa [h] at hm)
  change sInf S = 1; omega

lemma wmax : maxExp W = 8 := by
  unfold maxExp
  apply le_antisymm
  · apply Finset.sup_le; intro p hp
    by_contra! h
    have hd : p ^ 9 ∣ W :=
      ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization (by decide)).mpr h
    have hle : p ^ 9 ≤ 34594560 := Nat.le_of_dvd (by decide) hd
    have hlt : p < 7 := by
      by_contra! h7
      have : 7 ^ 9 ≤ p ^ 9 := Nat.pow_le_pow_left h7 9
      omega
    have h2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    interval_cases p <;> exact (by decide : ¬ _ ∣ W) hd
  · exact ((Nat.prime_two.pow_dvd_iff_le_factorization (by decide)).mp (by decide : 2 ^ 8 ∣ W)).trans
      (Finset.le_sup (Nat.prime_two.mem_primeFactors (by decide) (by decide)))

lemma wlt : W < 2 ^ 7 * primorialFirst 7 := by
  have h5 : Nat.nth Nat.Prime 5 = 13 := by
    rw [show 5 = Nat.count Nat.Prime 13 by decide]; exact Nat.nth_count p13
  have h6 : Nat.nth Nat.Prime 6 = 17 := by
    rw [show 6 = Nat.count Nat.Prime 17 by decide]; exact Nat.nth_count (by decide)
  norm_num [W, primorialFirst, Finset.prod_range_succ, Nat.nth_prime_zero_eq_two,
    Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven,
    Nat.nth_prime_four_eq_eleven, h5, h6]

end OMA.P_oeis_a328934

open OMA.P_oeis_a328934 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a328934.main) := fun h =>
  Nat.not_le_of_lt wlt ((h 8 (by decide)).2 ⟨by decide, wpre, wmax⟩)
