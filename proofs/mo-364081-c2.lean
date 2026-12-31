import OMAStatements.S_mo_364081_c2
import Mathlib

/-!
Proof of `mo-364081-c2`:
Let `n = 2 ^ h - 1` (`h ≥ 1`).
1. First prove exact divisibility `n * (n + 1) ∣ 2 * (4 * n + 1).choose (n - 1)` for every
   `n ≥ 1`, using `Nat.Coprime n (n + 1)` and the adjacent binomial identities
   `n * C(4n+1, n) = (3n+2) * C(4n+1, n-1)` and `(n+1) * C(4n+1, n+1) = (3n+1) * C(4n+1, n)`.
2. For `h = 1`, `T_1 = 1` is odd directly. For `h ≥ 2`, apply Legendre's formula
   `padicValNat 2 (m!) = ∑ i ∈ Ico 1 (h + 2), m / 2 ^ i` (for `m < 2 ^ (h + 2)`) to the identity
   `C(4n+1, n-1) * (n-1)! * (3n+2)! = (4n+1)!`:
   the term-by-term floor differences are `0` at `i = 1`, `1` for `2 ≤ i ≤ h`, and `0` at
   `i = h + 1`, summing to `h - 1`. Hence `padicValNat 2 (2 * C(4n+1, n-1)) = h`, and since
   `2 * C(4n+1, n-1) = n * 2 ^ h * T_n` with `n` odd, `T_n` is odd.
-/

namespace OMA.P_mo_364081_c2

private lemma exact_dvd {n : ℕ} (hn : 1 ≤ n) :
    n * (n + 1) ∣ 2 * (4 * n + 1).choose (n - 1) := by
  have h1 : n * (4 * n + 1).choose n = (3 * n + 2) * (4 * n + 1).choose (n - 1) := by
    have h := Nat.choose_succ_right_eq (4 * n + 1) (n - 1)
    rw [show n - 1 + 1 = n by omega, show 4 * n + 1 - (n - 1) = 3 * n + 2 by omega] at h
    linarith
  have h2 : (n + 1) * (4 * n + 1).choose (n + 1) = (3 * n + 1) * (4 * n + 1).choose n := by
    have h := Nat.choose_succ_right_eq (4 * n + 1) n
    rw [show 4 * n + 1 - n = 3 * n + 1 by omega] at h
    linarith
  have hdvd_n : n ∣ 2 * (4 * n + 1).choose (n - 1) := by
    refine ⟨(4 * n + 1).choose n - 3 * (4 * n + 1).choose (n - 1), ?_⟩
    rw [Nat.mul_sub_left_distrib]
    have hle : n * (3 * (4 * n + 1).choose (n - 1)) ≤ n * (4 * n + 1).choose n := by linarith
    have heq : 2 * (4 * n + 1).choose (n - 1) + n * (3 * (4 * n + 1).choose (n - 1)) = n * (4 * n + 1).choose n := by linarith
    omega
  have hdvd_n1_mid : (n + 1) ∣ 2 * (4 * n + 1).choose n := by
    refine ⟨3 * (4 * n + 1).choose n - (4 * n + 1).choose (n + 1), ?_⟩
    rw [Nat.mul_sub_left_distrib]
    have heq : 2 * (4 * n + 1).choose n + (n + 1) * (4 * n + 1).choose (n + 1) = (n + 1) * (3 * (4 * n + 1).choose n) := by linarith
    omega
  have hdvd_n1 : (n + 1) ∣ 2 * (4 * n + 1).choose (n - 1) := by
    have hrel : 3 * (n + 1) * (2 * (4 * n + 1).choose (n - 1)) =
        n * (2 * (4 * n + 1).choose n) + 2 * (4 * n + 1).choose (n - 1) := by
      linarith
    have hsub : 2 * (4 * n + 1).choose (n - 1) =
        3 * (n + 1) * (2 * (4 * n + 1).choose (n - 1)) - n * (2 * (4 * n + 1).choose n) := by
      omega
    rw [hsub]
    exact Nat.dvd_sub (dvd_mul_of_dvd_left (dvd_mul_left (n + 1) 3) _)
      (dvd_mul_of_dvd_right hdvd_n1_mid n)
  have hcop : Nat.Coprime n (n + 1) := by
    simp
  exact hcop.mul_dvd_of_dvd_of_dvd hdvd_n hdvd_n1

private lemma val2_factorial_eq (m B : ℕ) (hm : m < 2 ^ B) :
    padicValNat 2 (m.factorial) = ∑ i ∈ Finset.Ico 1 B, m / 2 ^ i := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction m with
  | zero => simp
  | succ m ih =>
    have hih := ih (by omega)
    rw [Nat.factorial_succ, padicValNat.mul (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m), hih]
    have hval : padicValNat 2 (m + 1) = ∑ i ∈ Finset.Ico 1 B, (if 2 ^ i ∣ m + 1 then 1 else 0) := by
      set v := padicValNat 2 (m + 1)
      have hv_lt : v < B := by
        by_contra hge
        push Not at hge
        have h1 : 2 ^ B ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) hge
        have h2 : 2 ^ v ≤ m + 1 := Nat.le_of_dvd (Nat.succ_pos m) pow_padicValNat_dvd
        omega
      have hfilt : (Finset.Ico 1 B).filter (fun i => 2 ^ i ∣ m + 1) = Finset.Ico 1 (v + 1) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_Ico]
        constructor
        · rintro ⟨⟨hi1, _⟩, hd⟩
          refine ⟨hi1, Nat.lt_succ_of_le ((padicValNat_dvd_iff_le (Nat.succ_ne_zero m)).mp hd)⟩
        · rintro ⟨hi1, hiv⟩
          exact ⟨⟨hi1, lt_of_lt_of_le hiv hv_lt⟩,
            (padicValNat_dvd_iff_le (Nat.succ_ne_zero m)).mpr (Nat.le_of_lt_succ hiv)⟩
      rw [← Finset.sum_filter, hfilt, Finset.sum_const, Nat.card_Ico, show v + 1 - 1 = v by omega,
        smul_eq_mul, mul_one]
    rw [hval, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hd_pos : 0 < 2 ^ i := by positivity
    by_cases hd : 2 ^ i ∣ m + 1
    · simp only [hd, ↓reduceIte]
      obtain ⟨q, hq⟩ := hd
      have hq_pos : 0 < q := by
        by_contra hz
        simp only [not_lt, Nat.le_zero] at hz
        subst hz; simp at hq
      have hdiv1 : (m + 1) / 2 ^ i = q := by rw [hq, Nat.mul_div_cancel_left _ hd_pos]
      have hdiv0 : m / 2 ^ i = q - 1 := by
        have hm_eq : m = 2 ^ i * (q - 1) + (2 ^ i - 1) := by
          have hsub := Nat.mul_sub_left_distrib (2 ^ i) q 1
          have hle : 2 ^ i ≤ 2 ^ i * q := Nat.le_mul_of_pos_right _ hq_pos
          rw [mul_one] at hsub
          omega
        rw [hm_eq, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt (by omega : 2 ^ i - 1 < 2 ^ i), add_zero]
      omega
    · simp only [hd, ↓reduceIte]
      have hmod_ne : (m + 1) % 2 ^ i ≠ 0 := by rwa [Nat.dvd_iff_mod_eq_zero] at hd
      have hq1 : (m + 1) / 2 ^ i = m / 2 ^ i := by
        have hdm := Nat.div_add_mod m (2 ^ i)
        have hdm1 := Nat.div_add_mod (m + 1) (2 ^ i)
        have hlt0 := Nat.mod_lt m hd_pos
        have hlt1 := Nat.mod_lt (m + 1) hd_pos
        by_contra hne
        have h1 : m / 2 ^ i + 1 ≤ (m + 1) / 2 ^ i := by
          have hle : m / 2 ^ i ≤ (m + 1) / 2 ^ i := Nat.div_le_div_right (by omega)
          omega
        have : 2 ^ i * (m / 2 ^ i) + 2 ^ i ≤ 2 ^ i * ((m + 1) / 2 ^ i) := by
          calc 2 ^ i * (m / 2 ^ i) + 2 ^ i = 2 ^ i * (m / 2 ^ i + 1) := by ring
            _ ≤ 2 ^ i * ((m + 1) / 2 ^ i) := Nat.mul_le_mul_left _ h1
        omega
      rw [zero_add, hq1]

end OMA.P_mo_364081_c2

theorem OMA.solution : type_of% @OMA.S_mo_364081_c2.main := by
  intro h hh
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases h1 : h = 1
  · subst h1; decide
  have hh2 : 2 ≤ h := by omega
  set n := 2 ^ h - 1
  have hpow_ge : 4 ≤ 2 ^ h := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) hh2
  have hn_pos : 1 ≤ n := by omega
  have hn_add1 : n + 1 = 2 ^ h := by omega
  have h4n1 : 4 * n + 1 = 2 ^ (h + 2) - 3 := by
    have : 2 ^ (h + 2) = 4 * 2 ^ h := by ring
    omega
  have hn1 : n - 1 = 2 ^ h - 2 := by omega
  have h3n2 : 3 * n + 2 = 3 * 2 ^ h - 1 := by omega
  set C := (4 * n + 1).choose (n - 1)
  set T := 2 * C / (n * (n + 1))
  have hdvd : n * (n + 1) ∣ 2 * C := OMA.P_mo_364081_c2.exact_dvd hn_pos
  have hmul_eq : n * (n + 1) * T = 2 * C := Nat.mul_div_cancel' hdvd
  have hC_pos : 0 < C := Nat.choose_pos (by omega)
  have hT_pos : 0 < T := by
    by_contra hz
    simp only [not_lt, Nat.le_zero] at hz
    rw [hz, mul_zero] at hmul_eq; omega
  have hC_fac : C * ((n - 1).factorial * (3 * n + 2).factorial) = (4 * n + 1).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show n - 1 ≤ 4 * n + 1 by omega)
    rw [show 4 * n + 1 - (n - 1) = 3 * n + 2 by omega] at this
    linarith
  have hv_fac :
      padicValNat 2 C +
        (padicValNat 2 (n - 1).factorial + padicValNat 2 (3 * n + 2).factorial) =
      padicValNat 2 (4 * n + 1).factorial := by
    have h1 := congrArg (padicValNat 2) hC_fac
    rw [padicValNat.mul hC_pos.ne' (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)),
      padicValNat.mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)] at h1
    exact h1
  have hB1 : 4 * n + 1 < 2 ^ (h + 2) := by omega
  have hB2 : n - 1 < 2 ^ (h + 2) := by omega
  have hB3 : 3 * n + 2 < 2 ^ (h + 2) := by
    have : 2 ^ (h + 2) = 4 * 2 ^ h := by ring
    omega
  rw [OMA.P_mo_364081_c2.val2_factorial_eq _ (h + 2) hB1,
    OMA.P_mo_364081_c2.val2_factorial_eq _ (h + 2) hB2,
    OMA.P_mo_364081_c2.val2_factorial_eq _ (h + 2) hB3] at hv_fac
  have hsum_diff :
      ∑ i ∈ Finset.Ico 1 (h + 2), (4 * n + 1) / 2 ^ i =
      ∑ i ∈ Finset.Ico 1 (h + 2), (n - 1) / 2 ^ i +
        ∑ i ∈ Finset.Ico 1 (h + 2), (3 * n + 2) / 2 ^ i + (h - 1) := by
    have hterm : ∀ i ∈ Finset.Ico 1 (h + 2),
        (4 * n + 1) / 2 ^ i =
        (n - 1) / 2 ^ i + (3 * n + 2) / 2 ^ i + (if 2 ≤ i ∧ i ≤ h then 1 else 0) := by
      intro i hi
      simp only [Finset.mem_Ico] at hi
      have hp_pos : 0 < 2 ^ i := by positivity
      by_cases hi1 : i = 1
      · subst hi1
        simp only [show ¬(2 ≤ 1 ∧ 1 ≤ h) by omega, ↓reduceIte, add_zero, pow_one]
        omega
      · by_cases hih : i ≤ h
        · rw [if_pos ⟨by omega, hih⟩]
          have h4 : 4 ≤ 2 ^ i := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
          have hdvd_h : 2 ^ i ∣ 2 ^ h := Nat.pow_dvd_pow 2 hih
          obtain ⟨q, hq⟩ := hdvd_h
          have hq_pos : 1 ≤ q := by
            by_contra hz; simp only [not_le, Nat.lt_one_iff] at hz; subst hz; simp at hq
          have hd1 : (4 * n + 1) / 2 ^ i = 4 * q - 1 := by
            have : 4 * n + 1 = 2 ^ i * (4 * q - 1) + (2 ^ i - 3) := by
              have hsub := Nat.mul_sub_left_distrib (2 ^ i) (4 * q) 1
              rw [mul_one] at hsub
              have h4q : 2 ^ i * (4 * q) = 4 * 2 ^ h := by rw [hq]; ring
              have hle : 2 ^ i ≤ 4 * 2 ^ h := by rw [hq]; nlinarith
              omega
            rw [this, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt (by omega), add_zero]
          have hd2 : (n - 1) / 2 ^ i = q - 1 := by
            have : n - 1 = 2 ^ i * (q - 1) + (2 ^ i - 2) := by
              have hsub := Nat.mul_sub_left_distrib (2 ^ i) q 1
              rw [mul_one] at hsub
              have hle : 2 ^ i ≤ 2 ^ h := by rw [hq]; exact Nat.le_mul_of_pos_right _ hq_pos
              omega
            rw [this, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt (by omega), add_zero]
          have hd3 : (3 * n + 2) / 2 ^ i = 3 * q - 1 := by
            have : 3 * n + 2 = 2 ^ i * (3 * q - 1) + (2 ^ i - 1) := by
              have hsub := Nat.mul_sub_left_distrib (2 ^ i) (3 * q) 1
              rw [mul_one] at hsub
              have h3q : 2 ^ i * (3 * q) = 3 * 2 ^ h := by rw [hq]; ring
              have hle : 2 ^ i ≤ 3 * 2 ^ h := by rw [hq]; nlinarith
              omega
            rw [this, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt (by omega), add_zero]
          rw [hd1, hd2, hd3]; omega
        · have hieq : i = h + 1 := by omega
          subst hieq
          simp only [show ¬(2 ≤ h + 1 ∧ h + 1 ≤ h) by omega, ↓reduceIte, add_zero]
          have hp2 : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
          have hd1 : (4 * n + 1) / 2 ^ (h + 1) = 1 := by
            have : 4 * n + 1 = 2 ^ (h + 1) * 1 + (2 * 2 ^ h - 3) := by omega
            rw [this, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt (by omega), add_zero]
          have hd2 : (n - 1) / 2 ^ (h + 1) = 0 := Nat.div_eq_of_lt (by omega)
          have hd3 : (3 * n + 2) / 2 ^ (h + 1) = 1 := by
            have : 3 * n + 2 = 2 ^ (h + 1) * 1 + (2 ^ h - 1) := by omega
            rw [this, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt (by omega), add_zero]
          omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    have hfilt : (Finset.Ico 1 (h + 2)).filter (fun i => 2 ≤ i ∧ i ≤ h) = Finset.Ico 2 (h + 1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
    omega
  have hvC : padicValNat 2 C = h - 1 := by omega
  have hv_eq := congrArg (padicValNat 2) hmul_eq
  rw [hn_add1,
    padicValNat.mul (mul_ne_zero (by omega) (by positivity)) hT_pos.ne',
    padicValNat.mul (by omega) (by positivity),
    padicValNat.mul (by omega) hC_pos.ne',
    padicValNat.prime_pow, padicValNat_self, hvC] at hv_eq
  have hn_val : padicValNat 2 n = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    have : n % 2 = 1 := by
      have : 2 ∣ 2 ^ h := dvd_pow_self 2 (by omega)
      omega
    omega
  have hT_val : padicValNat 2 T = 0 := by omega
  have hT_ndvd : ¬ 2 ∣ T := by
    intro hd
    have := (padicValNat_dvd_iff_le hT_pos.ne').mp (by simpa using hd : 2 ^ 1 ∣ T)
    omega
  exact Nat.odd_iff.mpr (by omega)
