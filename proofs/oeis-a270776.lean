import OMAStatements.S_oeis_a270776
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

open OMA.S_oeis_a270776
open scoped BigOperators

namespace OMA

lemma a270776_lift {n m p : ℕ} (hp : p.Prime) (hn : 1 ≤ n^m)
    (hd : p ∣ n^m - 1) (hw : n^(p-1) % p^2 = 1) : p^2 ∣ n^m - 1 := by
  have hp0 := hp.pos
  obtain ⟨d, hd⟩ := hd
  have hnd : n^m = 1 + p*d := by omega
  have hp2 : (p : ZMod (p^2))^2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hm : (n : ZMod (p^2))^m = 1 + (p : ZMod (p^2))*d := by
    simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_mul] using
      congrArg (fun a : ℕ => (a : ZMod (p^2))) hnd
  have hpow (i : ℕ) : (1 + (p : ZMod (p^2))*d)^i = 1 + (i : ZMod (p^2))*p*d := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ (1 + (p : ZMod (p^2))*d) i, ih, Nat.cast_succ]
      calc
        _ = 1 + ((i : ZMod (p^2))+1)*p*d + (i : ZMod (p^2))*p^2*(d : ZMod (p^2))^2 := by ring
        _ = _ := by rw [hp2]; simp
  have hmp : ((n : ZMod (p^2))^m)^p = 1 := by
    rw [hm, hpow, ← pow_two (p : ZMod (p^2)), hp2]
    simp
  have hpone : 1 < p^2 := by nlinarith [hp.two_le]
  have hw' : (n : ZMod (p^2))^(p-1) = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff' (n^(p-1)) 1 (p^2)).2 (by rwa [Nat.mod_eq_of_lt hpone])
    simpa using h
  have hw'' : ((n : ZMod (p^2))^m)^(p-1) = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hw', one_pow]
  have he : p - 1 + 1 = p := by omega
  have ht := (congrArg (fun j : ℕ => ((n : ZMod (p^2))^m)^j) he).trans hmp
  change ((n : ZMod (p^2))^m)^(p-1+1) = 1 at ht
  rw [pow_succ _ (p-1), hw'', one_mul] at ht
  apply (ZMod.natCast_eq_zero_iff _ _).1
  simp [Nat.cast_sub hn, ht]

lemma a270776_powerful {n m : ℕ} (hn : 1 < n^m) (hm : 0 < m)
    (h : ∀ p : ℕ, p.Prime → ¬ p ∣ n → n^(p-1) % p^2 = 1) :
    ∀ p ∈ (n^m-1).primeFactors, 2 ≤ (n^m-1).factorization p := by
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  have hnd : ¬ p ∣ n := by
    intro hpn
    have hpm : p ∣ n^m := dvd_pow hpn (by omega)
    have h1 := Nat.dvd_sub hpm hd
    have he : n^m - (n^m - 1) = 1 := by omega
    rw [he, Nat.dvd_one] at h1
    exact hpp.ne_one h1
  have h2 := a270776_lift hpp (by omega) hd (h p hpp hnd)
  have hf := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hpp.ne_zero) (by omega)).2 h2 p
  simpa [hpp.factorization_pow] using hf

lemma a270776_root_mul {a b k : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a.Coprime b) :
    upperRoot k (a*b) = upperRoot k a * upperRoot k b := by
  unfold upperRoot
  simp only [ha, hb, mul_ne_zero ha hb, if_false, Nat.primeFactors_mul ha hb,
    Finset.prod_union hab.disjoint_primeFactors]
  congr 1
  · apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.factorization_eq_of_coprime_left hab (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp)]
  · apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.factorization_eq_of_coprime_right hab (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp)]

lemma a270776_ceil {e k : ℕ} (he : 2 ≤ e) (hk : 3 ≤ k) :
    2 * ((e + k - 1)/k) ≤ e := by
  have hh : (e + k - 1)/k < e/2 + 1 := by
    apply (Nat.div_lt_iff_lt_mul (by omega)).2
    rw [Nat.add_mul]
    have ht := Nat.mul_le_mul_left (e/2) hk
    omega
  omega

lemma a270776_root_square {a k : ℕ} (ha : a ≠ 0) (hk : 3 ≤ k)
    (h : ∀ p ∈ a.primeFactors, 2 ≤ a.factorization p) : upperRoot k a ^ 2 ≤ a := by
  unfold upperRoot
  rw [if_neg ha, ← Finset.prod_pow]
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization ha]
  apply Finset.prod_le_prod'
  intro p hp
  rw [← pow_mul, mul_comm _ 2]
  exact pow_le_pow_right₀ (Nat.pos_of_mem_primeFactors hp |> Nat.succ_le_of_lt) (a270776_ceil (h p hp) hk)

lemma a270776_root_pow {n j k : ℕ} (hn : n ≠ 0) (hj : j ≠ 0) (hk : 0 < k) :
    upperRoot k (n^(k*j)) = n^j := by
  unfold upperRoot
  rw [if_neg (pow_ne_zero _ hn), Nat.primeFactors_pow n (mul_ne_zero hk.ne' hj),
    Nat.factorization_pow]
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hn, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro p hp
  rw [← pow_mul, Finsupp.smul_apply, smul_eq_mul, mul_assoc]
  congr 1
  have h (b : ℕ) : k*b+k-1 = k-1+k*b := by omega
  rw [h, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt (show k-1 < k by omega), zero_add, mul_comm]

lemma a270776_parameters {n k : ℕ} {ε : ℝ} (hn : 2 ≤ n) (hk : 2 ≤ k) (hε : 0 < ε)
    (h : 1 / (1 / ε + 1) + 1 / (k : ℝ) ≤ Real.log 2 / (24 * Real.log n)) :
    4 ≤ k ∧ ε ≤ 1/4 := by
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hkR : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hlog := Real.log_le_log (by norm_num : (0:ℝ) < 2) hnR
  have hlogpos : 0 < Real.log n := (Real.log_pos (by norm_num : (1:ℝ) < 2)).trans_le hlog
  have hR : Real.log 2 / (24 * Real.log n) ≤ 1/24 :=
    (div_le_div_iff₀ (by positivity) (by norm_num)).2 (by linarith)
  have hb := h.trans hR
  have heq : 1 / (1 / ε + 1) = ε / (1 + ε) := by field_simp
  rw [heq] at hb
  have he := (div_le_iff₀ (by positivity : 0 < 1+ε)).mp
    (show ε/(1+ε) ≤ 1/24 by linarith [show 0 ≤ 1/(k:ℝ) by positivity])
  have hkr := (div_le_iff₀ hkR).mp
    (show 1/(k:ℝ) ≤ 1/24 by linarith [show 0 ≤ ε/(1+ε) by positivity])
  exact ⟨by exact_mod_cast (show (4:ℝ) ≤ k by linarith), by linarith⟩

lemma a270776_prime {n k : ℕ} {ε : ℝ} (hn : 2 ≤ n) (hk : 4 ≤ k)
    (hε : 0 < ε) (hε' : ε ≤ 1/4) (habc : abc k ε) :
    ∃ p : ℕ, p.Prime ∧ (¬ p ∣ n) ∧ n^(p-1) % p^2 ≠ 1 := by
  by_contra H
  have hw (p : ℕ) (hp : p.Prime) (hpn : ¬ p ∣ n) : n^(p-1) % p^2 = 1 := by
    by_contra hh
    exact H ⟨p, hp, hpn, hh⟩
  obtain ⟨C, hC0, hC⟩ := habc
  obtain ⟨t, ht⟩ := exists_nat_gt (C + 1)
  have ht0 : 0 < t := by exact_mod_cast (show (0:ℝ) < t by linarith)
  let j := k*t
  have hj0 : 0 < j := Nat.mul_pos (by omega) ht0
  have htj : 4*t ≤ j := Nat.mul_le_mul_right t hk
  let m := 16*j
  have hm0 : 0 < m := by dsimp [m]; omega
  let x := n^m
  have hx : 1 < x := one_lt_pow₀ (by omega : 1 < n) hm0.ne'
  have hx0 : x ≠ 0 := by omega
  let a := x-1
  have ha : a ≠ 0 := by dsimp [a]; omega
  have hsum : a+1 = x := by dsimp [a]; omega
  have hcop : a.Coprime x := by rw [← hsum]; simp
  have hsumZ : (a:ℤ)+1 = (x:ℤ) := by exact_mod_cast hsum
  have hABC := hC (a:ℤ) 1 (by simp) (by
    rw [mul_one, hsumZ]
    exact mul_ne_zero (by exact_mod_cast ha) (by exact_mod_cast hx0))
  rw [mul_one, hsumZ, ← Nat.cast_mul] at hABC
  simp only [Int.natAbs_natCast, Int.natAbs_one] at hABC
  have hxabc : (x:ℝ) ≤ C * (upperRoot k (a*x):ℝ)^(1+ε) :=
    (le_trans (le_max_right _ _) (le_max_right _ _)).trans hABC
  have hrootA : upperRoot k a ≤ n^(8*j) := by
    apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by norm_num : (2:ℕ) ≠ 0)).mp
    calc
      upperRoot k a ^ 2 ≤ a := a270776_root_square ha (by omega) (a270776_powerful hx hm0 hw)
      _ ≤ x := Nat.sub_le _ _
      _ = (n^(8*j))^2 := by dsimp [x,m]; rw [← pow_mul]; congr 1; omega
  have hrootX : upperRoot k x = n^(16*t) := by
    have hm' : m = k*(16*t) := by dsimp [m,j]; ring
    dsimp [x]
    rw [hm']
    exact a270776_root_pow (by omega) (by omega) (by omega)
  have hroot : upperRoot k (a*x) ≤ n^(12*j) := by
    rw [a270776_root_mul ha hx0 hcop, hrootX]
    calc
      _ ≤ n^(8*j)*n^(16*t) := Nat.mul_le_mul_right _ hrootA
      _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ (by omega) (by omega)
  let y : ℝ := (n:ℝ)^j
  have hy : 1 ≤ y := one_le_pow₀ (show (1:ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))
  have hy0 : 0 < y := by linarith
  have hrootR : (upperRoot k (a*x):ℝ) ≤ y^12 := by
    dsimp [y]
    rw [← pow_mul, mul_comm j 12]
    exact_mod_cast hroot
  have hmain : y^16 ≤ C * y^15 := calc
    y^16 = (x:ℝ) := by dsimp [x,m,y]; rw [Nat.cast_pow, ← pow_mul, mul_comm j 16]
    _ ≤ C * (upperRoot k (a*x):ℝ)^(1+ε) := hxabc
    _ ≤ C * (y^12)^(1+ε) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hrootR (by positivity)) hC0.le
    _ ≤ C * (y^12)^(5/4:ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hy) (by linarith)) hC0.le
    _ = C * y^15 := by
      rw [← Real.rpow_natCast y 12, ← Real.rpow_mul hy0.le,
        show (↑(12:ℕ):ℝ)*(5/4) = ↑(15:ℕ) by norm_num, Real.rpow_natCast]
  have hyC : y ≤ C := le_of_mul_le_mul_of_pos_right
    (by simpa only [← pow_succ' y 15] using hmain) (by positivity : 0 < y^15)
  have hpow (s : ℕ) : s+1 ≤ n^s := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [pow_succ]
      have hh := Nat.mul_le_mul ih hn
      omega
  have hty : (t:ℝ) ≤ y := by
    dsimp [y]
    exact_mod_cast (show t ≤ n^j by have hh := hpow j; omega)
  linarith

end OMA

theorem OMA.solution : type_of% @OMA.S_oeis_a270776.main := by
  classical
  intro n k ε hn hk hε hcond habc
  obtain ⟨hk', he⟩ := OMA.a270776_parameters hn hk hε hcond
  obtain ⟨p, hp, _, hne⟩ := OMA.a270776_prime hn hk' hε he habc
  have H : ∃ q : ℕ, q.Prime ∧ n^(q-1) % q^2 ≠ 1 := ⟨p, hp, hne⟩
  exact ⟨Nat.find H, Nat.find_spec H, fun _ hq => Nat.find_min' H hq⟩