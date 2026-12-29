import OMAStatements.S_mo_291045

namespace OMA_mo_291045_Proof

open scoped BigOperators
open OMA.S_mo_291045

/-! ## Section 1: Base-2 digit sum, Legendre's formula, Kummer's theorem, and Lemma 2.2 -/

/-- Sum of binary digits of a natural number. -/
def sigma2 : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 2 + sigma2 ((n + 1) / 2)

lemma sigma2_zero : sigma2 0 = 0 := by simp [sigma2]

lemma sigma2_eq (n : ℕ) : sigma2 n = n % 2 + sigma2 (n / 2) := by
  cases n with
  | zero => simp [sigma2]
  | succ k => simp [sigma2]

lemma sigma2_two_mul (n : ℕ) : sigma2 (2 * n) = sigma2 n := by
  rw [sigma2_eq]
  simp

lemma sigma2_two_mul_add_one (n : ℕ) : sigma2 (2 * n + 1) = sigma2 n + 1 := by
  rw [sigma2_eq]
  have h1 : (2 * n + 1) % 2 = 1 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  rw [h1, h2]
  omega

lemma sigma2_mul_two_pow (n k : ℕ) : sigma2 (n * 2 ^ k) = sigma2 n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : n * 2 ^ (k + 1) = 2 * (n * 2 ^ k) := by ring
    rw [h, sigma2_two_mul, ih]

lemma sigma2_add_mul_two_pow {a b k : ℕ} (ha : a < 2 ^ k) :
    sigma2 (a + b * 2 ^ k) = sigma2 a + sigma2 b := by
  induction k generalizing a b with
  | zero =>
    have ha0 : a = 0 := by omega
    simp [ha0, sigma2_zero]
  | succ k ih =>
    rw [sigma2_eq (a + b * 2 ^ (k + 1)), sigma2_eq a]
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hmul : b * 2 ^ (k + 1) = 2 * (b * 2 ^ k) := by ring
    have hmod : (a + b * 2 ^ (k + 1)) % 2 = a % 2 := by
      rw [hmul]; omega
    have hdiv : (a + b * 2 ^ (k + 1)) / 2 = a / 2 + b * 2 ^ k := by
      rw [hmul]; omega
    have ha' : a / 2 < 2 ^ k := by
      rw [hpow] at ha; omega
    rw [hmod, hdiv, ih ha']
    omega

lemma sigma2_two_pow_sub_one (k : ℕ) : sigma2 (2 ^ k - 1) = k := by
  induction k with
  | zero => simp [sigma2_zero]
  | succ k ih =>
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    rw [h, sigma2_two_mul_add_one, ih]

lemma sigma2_complement {a k : ℕ} (ha : a < 2 ^ k) :
    sigma2 (2 ^ k - 1 - a) + sigma2 a = k := by
  induction k generalizing a with
  | zero =>
    have ha0 : a = 0 := by omega
    simp [ha0, sigma2_zero]
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have ha' : a / 2 < 2 ^ k := by rw [hpow] at ha; omega
    rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
    · have hsub : 2 ^ (k + 1) - 1 - a = 2 * (2 ^ k - 1 - a / 2) + 1 := by omega
      have haeq : a = 2 * (a / 2) := by omega
      rw [hsub, sigma2_two_mul_add_one]
      conv_lhs => rhs; rw [haeq, sigma2_two_mul]
      have := ih ha'
      omega
    · have hsub : 2 ^ (k + 1) - 1 - a = 2 * (2 ^ k - 1 - a / 2) := by omega
      have haeq : a = 2 * (a / 2) + 1 := by omega
      rw [hsub, sigma2_two_mul]
      conv_lhs => rhs; rw [haeq, sigma2_two_mul_add_one]
      have := ih ha'
      omega

lemma sigma2_succ_add_val (n : ℕ) :
    sigma2 (n + 1) + (n + 1).factorization 2 = sigma2 n + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · have hn : n = 2 * (n / 2) := by omega
      have hsucc : n + 1 = 2 * (n / 2) + 1 := by omega
      have hodd : ¬ (2 ∣ n + 1) := by omega
      have hfac : (n + 1).factorization 2 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hodd
      rw [hfac, hsucc, sigma2_two_mul_add_one]
      conv_rhs => lhs; rw [hn, sigma2_two_mul]
    · have hn : n = 2 * (n / 2) + 1 := by omega
      have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
      have hlt : n / 2 < n := by omega
      have hfac : (n + 1).factorization 2 = (n / 2 + 1).factorization 2 + 1 := by
        rw [hsucc, Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply]
        simp [Nat.Prime.factorization_self Nat.prime_two, Nat.add_comm]
      rw [hfac, hsucc, sigma2_two_mul]
      conv_rhs => lhs; rw [hn, sigma2_two_mul_add_one]
      have := ih (n / 2) hlt
      omega

/-- Legendre's formula for p = 2: v_2(n!) + sigma_2(n) = n. -/
lemma factorial_v2_add_sigma2 (n : ℕ) :
    (Nat.factorial n).factorization 2 + sigma2 n = n := by
  induction n with
  | zero => simp [sigma2_zero]
  | succ n ih =>
    rw [Nat.factorial_succ,
      Nat.factorization_mul (by omega) (Nat.factorial_ne_zero n),
      Finsupp.add_apply]
    have h := sigma2_succ_add_val n
    omega

/-- Kummer's formula for p = 2. -/
lemma choose_v2_eq (a b : ℕ) :
    (Nat.choose (a + b) a).factorization 2 + sigma2 (a + b) = sigma2 a + sigma2 b := by
  have hmul : Nat.choose (a + b) a * (Nat.factorial a * Nat.factorial b) = Nat.factorial (a + b) := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
    simpa [Nat.add_sub_cancel_left, mul_assoc] using this
  have hc0 : Nat.choose (a + b) a ≠ 0 :=
    Nat.ne_of_gt (Nat.choose_pos (Nat.le_add_right a b))
  have hf0 : Nat.factorial a * Nat.factorial b ≠ 0 :=
    mul_ne_zero (Nat.factorial_ne_zero a) (Nat.factorial_ne_zero b)
  have hfac := congrArg (fun x => x.factorization 2) hmul
  rw [Nat.factorization_mul hc0 hf0, Finsupp.add_apply,
    Nat.factorization_mul (Nat.factorial_ne_zero a) (Nat.factorial_ne_zero b),
    Finsupp.add_apply] at hfac
  have ha := factorial_v2_add_sigma2 a
  have hb := factorial_v2_add_sigma2 b
  have hab := factorial_v2_add_sigma2 (a + b)
  omega

lemma sigma2_add_le (a b : ℕ) : sigma2 (a + b) ≤ sigma2 a + sigma2 b := by
  have h := choose_v2_eq a b
  omega

/-- No-carry binary addition predicate: `sigma2 (a + b) = sigma2 a + sigma2 b`. -/
def NoCarry (a b : ℕ) : Prop := sigma2 (a + b) = sigma2 a + sigma2 b

lemma noCarry_iff_bits (a b : ℕ) :
    NoCarry a b ↔ ∀ j : ℕ, (a / 2 ^ j) % 2 + (b / 2 ^ j) % 2 ≤ 1 := by
  unfold NoCarry
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    by_cases ha : a = 0
    · subst ha
      simp [sigma2_zero]
      intro j; omega
    · constructor
      · intro h j
        have hlt : a / 2 < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by norm_num)
        have hsum : (a + b) % 2 + sigma2 ((a + b) / 2) =
            a % 2 + sigma2 (a / 2) + (b % 2 + sigma2 (b / 2)) := by
          rw [← sigma2_eq, ← sigma2_eq, ← sigma2_eq]; exact h
        have hbit0 : a % 2 + b % 2 ≤ 1 := by
          by_contra h2
          have ha1 : a % 2 = 1 := by omega
          have hb1 : b % 2 = 1 := by omega
          have hmod : (a + b) % 2 = 0 := by omega
          have hdiv : (a + b) / 2 = a / 2 + b / 2 + 1 := by omega
          rw [hmod, hdiv, ha1, hb1] at hsum
          have hle1 : sigma2 (a / 2 + b / 2 + 1) ≤ sigma2 (a / 2 + b / 2) + 1 := by
            have := sigma2_add_le (a / 2 + b / 2) 1
            simpa [sigma2] using this
          have hle2 : sigma2 (a / 2 + b / 2) ≤ sigma2 (a / 2) + sigma2 (b / 2) :=
            sigma2_add_le _ _
          omega
        cases j with
        | zero => simpa using hbit0
        | succ j =>
          have hdiv : (a + b) / 2 = a / 2 + b / 2 := by omega
          have hmod : (a + b) % 2 = a % 2 + b % 2 := by omega
          rw [hdiv, hmod] at hsum
          have hrec : sigma2 (a / 2 + b / 2) = sigma2 (a / 2) + sigma2 (b / 2) := by omega
          have hrec_bits := (ih (a / 2) hlt (b / 2)).mp hrec j
          have ha_pow : a / 2 ^ (j + 1) = (a / 2) / 2 ^ j := by
            rw [Nat.div_div_eq_div_mul, pow_succ']
          have hb_pow : b / 2 ^ (j + 1) = (b / 2) / 2 ^ j := by
            rw [Nat.div_div_eq_div_mul, pow_succ']
          rw [ha_pow, hb_pow]
          exact hrec_bits
      · intro hbits
        have hbit0 : a % 2 + b % 2 ≤ 1 := by simpa using hbits 0
        have hlt : a / 2 < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by norm_num)
        have hbits' : ∀ j, ((a / 2) / 2 ^ j) % 2 + ((b / 2) / 2 ^ j) % 2 ≤ 1 := by
          intro j
          have := hbits (j + 1)
          rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
          exact this
        have hrec := (ih (a / 2) hlt (b / 2)).mpr hbits'
        rw [sigma2_eq (a + b), sigma2_eq a, sigma2_eq b]
        have hmod : (a + b) % 2 = a % 2 + b % 2 := by omega
        have hdiv : (a + b) / 2 = a / 2 + b / 2 := by omega
        rw [hmod, hdiv, hrec]
        omega

lemma noCarry_add_lt {a b k : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ k) (h : NoCarry a b) :
    a + b < 2 ^ k := by
  have hbits := (noCarry_iff_bits a b).mp h
  clear h
  induction k generalizing a b with
  | zero => omega
  | succ k ihk =>
    have hb0 : a % 2 + b % 2 ≤ 1 := by simpa using hbits 0
    have hba : ∀ j, ((a / 2) / 2 ^ j) % 2 + ((b / 2) / 2 ^ j) % 2 ≤ 1 := by
      intro j
      have := hbits (j + 1)
      rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
      exact this
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have ha' : a / 2 < 2 ^ k := by rw [hpow] at ha; omega
    have hb' : b / 2 < 2 ^ k := by rw [hpow] at hb; omega
    have := ihk ha' hb' hba
    rw [hpow]; omega

lemma noCarry_split_pow2 {a1 a2 b1 b2 k : ℕ} (ha1 : a1 < 2 ^ k) (hb1 : b1 < 2 ^ k) :
    NoCarry (a1 + a2 * 2 ^ k) (b1 + b2 * 2 ^ k) ↔ NoCarry a1 b1 ∧ NoCarry a2 b2 := by
  constructor
  · intro h_orig
    have hbits := (noCarry_iff_bits (a1 + a2 * 2 ^ k) (b1 + b2 * 2 ^ k)).mp h_orig
    have h1 : NoCarry a1 b1 := by
      rw [noCarry_iff_bits]
      intro j
      by_cases hj : j < k
      · have hbj := hbits j
        have hd : 2 ^ (j + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 hj
        rcases hd with ⟨t, ht⟩
        have h2j_pos : 0 < 2 ^ j := Nat.two_pow_pos j
        have ha_eq : (a1 + a2 * 2 ^ k) / 2 ^ j = a1 / 2 ^ j + 2 * (a2 * t) := by
          have : a1 + a2 * 2 ^ k = a1 + (2 * (a2 * t)) * 2 ^ j := by
            rw [ht]; ring
          rw [this, Nat.add_mul_div_right _ _ h2j_pos]
        have hb_eq : (b1 + b2 * 2 ^ k) / 2 ^ j = b1 / 2 ^ j + 2 * (b2 * t) := by
          have : b1 + b2 * 2 ^ k = b1 + (2 * (b2 * t)) * 2 ^ j := by
            rw [ht]; ring
          rw [this, Nat.add_mul_div_right _ _ h2j_pos]
        rw [ha_eq, hb_eq] at hbj
        omega
      · have hge : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h1z : a1 / 2 ^ j = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le ha1 hge)
        have h2z : b1 / 2 ^ j = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hb1 hge)
        simp [h1z, h2z]
    have hlt : a1 + b1 < 2 ^ k := noCarry_add_lt ha1 hb1 h1
    have h2 : NoCarry a2 b2 := by
      unfold NoCarry at h_orig h1 ⊢
      have hsum : (a1 + a2 * 2 ^ k) + (b1 + b2 * 2 ^ k) = (a1 + b1) + (a2 + b2) * 2 ^ k := by ring
      rw [hsum, sigma2_add_mul_two_pow hlt, sigma2_add_mul_two_pow ha1,
        sigma2_add_mul_two_pow hb1, h1] at h_orig
      omega
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have hsum_lt : a1 + b1 < 2 ^ k := noCarry_add_lt ha1 hb1 h1
    unfold NoCarry at h1 h2 ⊢
    have hsum : (a1 + a2 * 2 ^ k) + (b1 + b2 * 2 ^ k) = (a1 + b1) + (a2 + b2) * 2 ^ k := by ring
    rw [hsum, sigma2_add_mul_two_pow hsum_lt, sigma2_add_mul_two_pow ha1,
      sigma2_add_mul_two_pow hb1, h1, h2]
    omega

/-- Bitwise masking `x ⪯ z` (every binary bit of `x` is ≤ the corresponding bit of `z`). -/
def BitLe (x z : ℕ) : Prop := ∀ j : ℕ, (x / 2 ^ j) % 2 ≤ (z / 2 ^ j) % 2

lemma bitLe_iff_noCarry_complement {x z k : ℕ} (hx : x < 2 ^ k) (hz : z < 2 ^ k) :
    BitLe x z ↔ NoCarry x (2 ^ k - 1 - z) := by
  rw [noCarry_iff_bits]
  have hcomp_bit : ∀ j, ((2 ^ k - 1 - z) / 2 ^ j) % 2 =
      if j < k then 1 - (z / 2 ^ j) % 2 else 0 := by
    intro j
    by_cases hj : j < k
    · rw [if_pos hj]
      clear hx
      induction j generalizing k z with
      | zero =>
        have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have heven : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
        rcases heven with ⟨m, hm⟩
        simp only [pow_zero, Nat.div_one]
        omega
      | succ j ih =>
        cases k with
        | zero => omega
        | succ k =>
          have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
          have hz' : z / 2 < 2 ^ k := by rw [hpow] at hz; omega
          have hdiv : (2 ^ (k + 1) - 1 - z) / 2 = 2 ^ k - 1 - z / 2 := by
            have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
            omega
          have h2j : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
          rw [h2j, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv]
          exact ih hz' (by omega)
    · rw [if_neg hj]
      have hge : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hlt : 2 ^ k - 1 - z < 2 ^ j := by omega
      simp [Nat.div_eq_of_lt hlt]
  constructor
  · intro h j
    rw [hcomp_bit j]
    split_ifs with hj
    · have := h j; omega
    · have hge : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h0 : x / 2 ^ j = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hx hge)
      simp [h0]
  · intro h j
    by_cases hj : j < k
    · have h1 := h j
      rw [hcomp_bit j, if_pos hj] at h1
      omega
    · have hge : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h0 : x / 2 ^ j = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hx hge)
      simp [h0]

/-- Lemma 2.2 (Sun / Jones) for p = P = 2. -/
lemma lemma_2_2 {m S T : ℕ} (hS : S < 2 ^ m) (hT : T < 2 ^ m) :
    NoCarry S T ↔ (2 ^ m) ^ 2 ∣ Nat.choose (2 * ((2 ^ m - 1) * ((S + T + 1) * 2 ^ m + T + 1)))
      ((2 ^ m - 1) * ((S + T + 1) * 2 ^ m + T + 1)) := by
  set N := 2 ^ m
  set R := (S + T + 1) * N + T + 1
  set X := (N - 1) * R
  have hNpos : 1 ≤ N := Nat.one_le_two_pow
  have hch_ne : Nat.choose (2 * X) X ≠ 0 := by
    have : X ≤ 2 * X := by omega
    exact Nat.ne_of_gt (Nat.choose_pos this)
  have hdvd_iff : N ^ 2 ∣ Nat.choose (2 * X) X ↔ 2 * m ≤ (Nat.choose (2 * X) X).factorization 2 := by
    have hN2 : N ^ 2 = 2 ^ (2 * m) := by dsimp [N]; rw [← pow_mul, mul_comm]
    rw [hN2, Nat.prime_two.pow_dvd_iff_le_factorization hch_ne]
  rw [hdvd_iff]
  have hv2 : (Nat.choose (2 * X) X).factorization 2 = sigma2 X := by
    have h2X : 2 * X = X + X := by ring
    rw [h2X]
    have hk := choose_v2_eq X X
    have hst : sigma2 (X + X) = sigma2 X := by
      rw [← two_mul, sigma2_two_mul]
    rw [hst] at hk
    omega
  rw [hv2]
  have hX_expand : X = (N - 1 - T) + (N - 1 - S) * N + (S + T) * N ^ 2 := by
    dsimp [X, R]
    zify [hNpos, Nat.le_sub_one_of_lt hT, Nat.le_sub_one_of_lt hS]
    ring
  have hX_expand' : X = (N - 1 - T) + ((N - 1 - S) + (S + T) * N) * N := by
    rw [hX_expand]; ring
  have h1 : N - 1 - T < 2 ^ m := by dsimp [N]; omega
  have h2 : N - 1 - S < 2 ^ m := by dsimp [N]; omega
  have hsigX : sigma2 X = sigma2 (N - 1 - T) + sigma2 (N - 1 - S) + sigma2 (S + T) := by
    rw [hX_expand', sigma2_add_mul_two_pow h1, sigma2_add_mul_two_pow h2]
    omega
  rw [hsigX]
  have hcS : sigma2 (N - 1 - S) + sigma2 S = m := sigma2_complement hS
  have hcT : sigma2 (N - 1 - T) + sigma2 T = m := sigma2_complement hT
  have hle := sigma2_add_le S T
  unfold NoCarry
  omega

/-! ## Section 2: Pell / Lucas sequences, Lemma 4.3, Lemma 4.6, Theorems 4.1 & 4.2 -/

/-- Companion Pell sequence `X_n(a)` with `X_0 = 1, X_1 = a, X_{n+2} = 2 a X_{n+1} - X_n`. -/
def pellX (a : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => a
  | n + 2 => 2 * a * pellX a (n + 1) - pellX a n

/-- Pell sequence `Y_n(a) = u_n(2a, 1)` with `Y_0 = 0, Y_1 = 1, Y_{n+2} = 2 a Y_{n+1} - Y_n`. -/
def pellY (a : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * a * pellY a (n + 1) - pellY a n

lemma pellXY_step (a : ℤ) (n : ℕ) :
    pellX a (n + 1) = a * pellX a n + (a ^ 2 - 1) * pellY a n ∧
    pellY a (n + 1) = pellX a n + a * pellY a n := by
  induction n with
  | zero => simp [pellX, pellY]
  | succ n ih =>
    obtain ⟨ihX, ihY⟩ := ih
    constructor
    · simp only [pellX]; rw [ihX, ihY]; ring
    · simp only [pellY]; rw [ihX, ihY]; ring

lemma pellX_succ (a : ℤ) (n : ℕ) :
    pellX a (n + 1) = a * pellX a n + (a ^ 2 - 1) * pellY a n :=
  (pellXY_step a n).1

lemma pellY_succ (a : ℤ) (n : ℕ) :
    pellY a (n + 1) = pellX a n + a * pellY a n :=
  (pellXY_step a n).2

lemma pell_eq (a : ℤ) (n : ℕ) :
    pellX a n ^ 2 - (a ^ 2 - 1) * pellY a n ^ 2 = 1 := by
  induction n with
  | zero => simp [pellX, pellY]
  | succ n ih =>
    rw [pellX_succ, pellY_succ]
    linear_combination ih

lemma pell_add (a : ℤ) (m n : ℕ) :
    pellX a (m + n) = pellX a m * pellX a n + (a ^ 2 - 1) * pellY a m * pellY a n ∧
    pellY a (m + n) = pellY a m * pellX a n + pellX a m * pellY a n := by
  induction n with
  | zero => simp [pellX, pellY]
  | succ n ih =>
    obtain ⟨ihX, ihY⟩ := ih
    rw [← Nat.add_assoc]
    constructor
    · rw [pellX_succ, pellX_succ, pellY_succ, ihX, ihY]; ring
    · rw [pellY_succ, pellX_succ, pellY_succ, ihX, ihY]; ring

lemma pellX_add (a : ℤ) (m n : ℕ) :
    pellX a (m + n) = pellX a m * pellX a n + (a ^ 2 - 1) * pellY a m * pellY a n :=
  (pell_add a m n).1

lemma pellY_add (a : ℤ) (m n : ℕ) :
    pellY a (m + n) = pellY a m * pellX a n + pellX a m * pellY a n :=
  (pell_add a m n).2

lemma pell_sub {a : ℤ} {m n : ℕ} (h : n ≤ m) :
    pellX a (m - n) = pellX a m * pellX a n - (a ^ 2 - 1) * pellY a m * pellY a n ∧
    pellY a (m - n) = pellY a m * pellX a n - pellX a m * pellY a n := by
  have hm : m = (m - n) + n := (Nat.sub_add_cancel h).symm
  have hX := pellX_add a (m - n) n
  have hY := pellY_add a (m - n) n
  rw [← hm] at hX hY
  have hp := pell_eq a n
  constructor
  · linear_combination -pellX a (m - n) * hp - pellX a n * hX + (a ^ 2 - 1) * pellY a n * hY
  · linear_combination -pellY a (m - n) * hp - pellX a n * hY + pellY a n * hX

lemma pellY_double (a : ℤ) (m : ℕ) : pellY a (2 * m) = 2 * pellX a m * pellY a m := by
  rw [two_mul, pellY_add]; ring

lemma pellX_double (a : ℤ) (m : ℕ) : pellX a (2 * m) = 2 * pellX a m ^ 2 - 1 := by
  rw [two_mul, pellX_add]
  have hp := pell_eq a m
  linear_combination -hp

lemma pellY_one (a : ℤ) : pellY a 1 = 1 := rfl
lemma pellY_zero (a : ℤ) : pellY a 0 = 0 := rfl
lemma pellX_zero (a : ℤ) : pellX a 0 = 1 := rfl
lemma pellX_one (a : ℤ) : pellX a 1 = a := rfl

lemma pellY_one_param (n : ℕ) : pellY 1 n = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [pellY]
    | 1 => simp [pellY]
    | k + 2 =>
      simp only [pellY]
      rw [ih (k + 1) (by omega), ih k (by omega)]
      push_cast; ring

lemma pellY_modEq_param (a b : ℤ) (n : ℕ) :
    pellY a n ≡ pellY b n [ZMOD (2 * a - 2 * b)] := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [pellY, Int.ModEq]
    | 1 => simp [pellY, Int.ModEq]
    | k + 2 =>
      simp only [pellY]
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      have hab : 2 * a ≡ 2 * b [ZMOD (2 * a - 2 * b)] :=
        Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩
      exact (hab.mul h1).sub h0

lemma pellY_modEq_index (a : ℤ) (n : ℕ) :
    pellY a n ≡ (n : ℤ) [ZMOD (2 * a - 2)] := by
  have h := pellY_modEq_param a 1 n
  simpa [pellY_one_param] using h

lemma pellY_modEq_param_gen {a b m : ℤ} (hab : 2 * a ≡ 2 * b [ZMOD m]) (n : ℕ) :
    pellY a n ≡ pellY b n [ZMOD m] := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      simp only [pellY]
      exact (hab.mul (ih (k + 1) (by omega))).sub (ih k (by omega))

lemma pell_nonneg_and_mono {a : ℤ} (ha : 2 ≤ a) :
    ∀ n : ℕ, 0 ≤ pellY a n ∧ 1 ≤ pellX a n ∧ pellY a n < pellY a (n + 1) := by
  intro n
  induction n with
  | zero => simp [pellX, pellY]
  | succ n ih =>
    obtain ⟨hY, hX, hlt⟩ := ih
    have ha2 : 3 ≤ a ^ 2 - 1 := by nlinarith only [ha]
    have hX' : 1 ≤ pellX a (n + 1) := by
      rw [pellX_succ]; nlinarith only [ha, ha2, hX, hY]
    have hY' : 0 ≤ pellY a (n + 1) := by omega
    have hlt' : pellY a (n + 1) < pellY a (n + 2) := by
      rw [pellY_succ a (n + 1)]
      nlinarith only [ha, hX', hY']
    exact ⟨hY', hX', hlt'⟩

lemma pellY_strictMono {a : ℤ} (ha : 2 ≤ a) : StrictMono (pellY a) :=
  strictMono_nat_of_lt_succ fun n => (pell_nonneg_and_mono ha n).2.2

lemma pellY_ge_index {a : ℤ} (ha : 2 ≤ a) (n : ℕ) : (n : ℤ) ≤ pellY a n := by
  induction n with
  | zero => simp [pellY]
  | succ n ih =>
    have hlt := (pell_nonneg_and_mono ha n).2.2
    omega

/-- Growth bounds (Lemma 4.1(iii)): `(2a - 1)^n ≤ pellY a (n + 1) ≤ (2a)^n` for `a ≥ 2`. -/
lemma pellY_bounds {a : ℤ} (ha : 2 ≤ a) (n : ℕ) :
    (2 * a - 1) ^ n ≤ pellY a (n + 1) ∧ pellY a (n + 1) ≤ (2 * a) ^ n := by
  induction n with
  | zero => simp [pellY]
  | succ n ih =>
    obtain ⟨hlo, hhi⟩ := ih
    have hmono := (pell_nonneg_and_mono ha n).2.2
    have hY0 := (pell_nonneg_and_mono ha n).1
    have hrec : pellY a (n + 2) = 2 * a * pellY a (n + 1) - pellY a n := rfl
    constructor
    · rw [pow_succ']
      have h1 : (2 * a - 1) * pellY a (n + 1) ≤ pellY a (n + 2) := by
        rw [hrec]; linarith
      have h2 : (2 * a - 1) * (2 * a - 1) ^ n ≤ (2 * a - 1) * pellY a (n + 1) :=
        mul_le_mul_of_nonneg_left hlo (by omega)
      linarith
    · rw [pow_succ']
      have h1 : pellY a (n + 2) ≤ 2 * a * pellY a (n + 1) := by
        rw [hrec]; linarith
      have h2 : 2 * a * pellY a (n + 1) ≤ 2 * a * (2 * a) ^ n :=
        mul_le_mul_of_nonneg_left hhi (by omega)
      linarith

/-- Converse Pell theorem (Lemma 4.2 for `a ≥ 2`, `x, y ≥ 0`). -/
lemma pell_converse {a x y : ℤ} (ha : 2 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (heq : x ^ 2 - (a ^ 2 - 1) * y ^ 2 = 1) :
    ∃ n : ℕ, x = pellX a n ∧ y = pellY a n := by
  have hmain : ∀ m : ℕ, ∀ x y : ℤ, y.toNat = m → 0 ≤ x → 0 ≤ y →
      x ^ 2 - (a ^ 2 - 1) * y ^ 2 = 1 → ∃ n : ℕ, x = pellX a n ∧ y = pellY a n := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro x y hm hx hy heq
      by_cases hy0 : y = 0
      · subst hy0
        have hx1 : x = 1 := by nlinarith only [hx, heq]
        exact ⟨0, hx1, rfl⟩
      · have hypos : 1 ≤ y := by omega
        set y' := a * y - x
        set x' := a * x - (a ^ 2 - 1) * y
        have heq' : x' ^ 2 - (a ^ 2 - 1) * y' ^ 2 = 1 := by
          dsimp [x', y']; linear_combination heq
        have hay_nn : 0 ≤ a * y := by nlinarith only [ha, hypos]
        have hy'_nonneg : 0 ≤ y' := by
          dsimp [y']
          have hsq : x ^ 2 ≤ (a * y) ^ 2 := by nlinarith only [hypos, heq]
          nlinarith only [hsq, hx, hay_nn]
        have hy'_lt : y' < y := by
          dsimp [y']
          have h1 : 0 ≤ (a - 1) * y := by nlinarith only [ha, hypos]
          have hsq : ((a - 1) * y) ^ 2 < x ^ 2 := by nlinarith only [ha, hypos, heq]
          nlinarith only [hsq, hx, h1]
        have hx'_nonneg : 0 ≤ x' := by
          dsimp [x']
          have h1 : 0 ≤ a * x := by nlinarith only [ha, hx]
          have h2 : 0 ≤ (a ^ 2 - 1) * y := by
            have : 0 ≤ a ^ 2 - 1 := by nlinarith only [ha]
            nlinarith only [this, hypos]
          have hsq : ((a ^ 2 - 1) * y) ^ 2 < (a * x) ^ 2 := by
            have hdiff : (a * x) ^ 2 - ((a ^ 2 - 1) * y) ^ 2 = (a ^ 2 - 1) * y ^ 2 + a ^ 2 := by
              linear_combination a ^ 2 * heq
            have : 0 < (a ^ 2 - 1) * y ^ 2 + a ^ 2 := by
              have h3 : 0 ≤ a ^ 2 - 1 := by nlinarith only [ha]
              nlinarith only [h3, ha, hypos]
            linarith
          nlinarith only [hsq, h1, h2]
        have hm' : y'.toNat < m := by omega
        obtain ⟨n, hnX, hnY⟩ := ih y'.toNat hm' x' y' rfl hx'_nonneg hy'_nonneg heq'
        refine ⟨n + 1, ?_, ?_⟩
        · rw [pellX_succ, ← hnX, ← hnY]; dsimp [x', y']; ring
        · rw [pellY_succ, ← hnX, ← hnY]; dsimp [x', y']; ring
  exact hmain y.toNat x y rfl hx hy heq

/-- Congruence `X_{mk} ≡ X_m^k (mod Y_m^2)` and `Y_{mk} ≡ k X_m^{k-1} Y_m (mod Y_m^3)`. -/
lemma pell_mul_modEq (a : ℤ) (m k : ℕ) :
    pellX a (m * k) ≡ pellX a m ^ k [ZMOD pellY a m ^ 2] ∧
    (k = 0 ∨ pellY a (m * k) ≡ (k : ℤ) * pellX a m ^ (k - 1) * pellY a m [ZMOD pellY a m ^ 3]) := by
  induction k with
  | zero =>
    simp [pellX, pellY, Int.ModEq]
  | succ k ih =>
    obtain ⟨ihX, ihY⟩ := ih
    rw [Nat.mul_succ]
    constructor
    · rw [pellX_add]
      have hdvd : pellY a m ∣ pellY a (m * k) := by
        rcases ihY with rfl | hY
        · simp [pellY]
        · have h1 : pellY a m ∣ pellY a m ^ 3 := dvd_pow_self _ (by norm_num)
          have h2 : pellY a (m * k) ≡ (k : ℤ) * pellX a m ^ (k - 1) * pellY a m [ZMOD pellY a m] :=
            Int.ModEq.of_dvd h1 hY
          have h3 : pellY a m ∣ (k : ℤ) * pellX a m ^ (k - 1) * pellY a m := dvd_mul_left _ _
          exact (Int.modEq_zero_iff_dvd.mp (h2.trans (Int.modEq_zero_iff_dvd.mpr h3)))
      have hterm : (a ^ 2 - 1) * pellY a (m * k) * pellY a m ≡ 0 [ZMOD pellY a m ^ 2] := by
        rw [Int.modEq_zero_iff_dvd]
        rcases hdvd with ⟨t, ht⟩
        refine ⟨(a ^ 2 - 1) * t, ?_⟩
        rw [ht]; ring
      have hsum := (ihX.mul_right (pellX a m)).add hterm
      convert hsum using 1; ring
    · right
      rw [pellY_add]
      cases k with
      | zero =>
        simp [pellX, pellY, Int.ModEq]
      | succ k' =>
        have hY : pellY a (m * (k' + 1)) ≡
            ((k' + 1 : ℕ) : ℤ) * pellX a m ^ k' * pellY a m [ZMOD pellY a m ^ 3] := by
          rcases ihY with h0 | hY
          · omega
          · simpa using hY
        have h1 : pellY a (m * (k' + 1)) * pellX a m ≡
            ((k' + 1 : ℕ) : ℤ) * pellX a m ^ (k' + 1) * pellY a m [ZMOD pellY a m ^ 3] := by
          have := hY.mul_right (pellX a m)
          convert this using 1; ring
        have h2 : pellX a (m * (k' + 1)) * pellY a m ≡
            pellX a m ^ (k' + 1) * pellY a m [ZMOD pellY a m ^ 3] := by
          rw [Int.modEq_iff_dvd] at ihX ⊢
          rcases ihX with ⟨t, ht⟩
          refine ⟨t, ?_⟩
          have : pellX a m ^ (k' + 1) * pellY a m - pellX a (m * (k' + 1)) * pellY a m =
              (pellX a m ^ (k' + 1) - pellX a (m * (k' + 1))) * pellY a m := by ring
          rw [this, ht]; ring
        have hsum := h1.add h2
        convert hsum using 1
        push_cast; ring

/-- Divisibility `Y_k ∣ Y_m → k ∣ m` (for `a ≥ 2, k ≥ 1`). -/
lemma pellY_dvd_imp_dvd {a : ℤ} (ha : 2 ≤ a) {k m : ℕ} (hk : 0 < k)
    (hdvd : pellY a k ∣ pellY a m) : k ∣ m := by
  have hm_eq : m = k * (m / k) + m % k := (Nat.div_add_mod m k).symm
  have hr_lt : m % k < k := Nat.mod_lt m hk
  have hdvd_qk : pellY a k ∣ pellY a (k * (m / k)) := by
    have h := (pell_mul_modEq a k (m / k)).2
    rcases h with h0 | hY
    · rw [h0]; simp [pellY]
    · have h1 : pellY a k ∣ pellY a k ^ 3 := dvd_pow_self _ (by norm_num)
      have h2 := Int.ModEq.of_dvd h1 hY
      exact Int.modEq_zero_iff_dvd.mp (h2.trans (Int.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)))
  have hexp : pellY a m = pellY a (k * (m / k)) * pellX a (m % k) +
      pellX a (k * (m / k)) * pellY a (m % k) := by
    conv_lhs => rw [hm_eq]
    exact pellY_add a (k * (m / k)) (m % k)
  have hdvd_prod : pellY a k ∣ pellX a (k * (m / k)) * pellY a (m % k) := by
    have h1 : pellY a k ∣ pellY a (k * (m / k)) * pellX a (m % k) :=
      dvd_mul_of_dvd_left hdvd_qk _
    have hsub := dvd_sub hdvd h1
    rwa [hexp, add_sub_cancel_left] at hsub
  have hcop : IsCoprime (pellY a k) (pellX a (k * (m / k))) := by
    have hpe := pell_eq a (k * (m / k))
    rcases hdvd_qk with ⟨t, ht⟩
    refine ⟨-(a ^ 2 - 1) * t * pellY a (k * (m / k)), pellX a (k * (m / k)), ?_⟩
    linear_combination hpe + (a ^ 2 - 1) * pellY a (k * (m / k)) * ht
  have hdvd_r : pellY a k ∣ pellY a (m % k) := hcop.dvd_of_dvd_mul_left hdvd_prod
  have hY_nonneg : 0 ≤ pellY a (m % k) := (pell_nonneg_and_mono ha (m % k)).1
  have hY_lt : pellY a (m % k) < pellY a k := pellY_strictMono ha hr_lt
  have hYr0 : pellY a (m % k) = 0 := by
    rcases hdvd_r with ⟨q, hq⟩
    have hYk_pos : 0 < pellY a k := by
      have := pellY_ge_index ha k; omega
    by_cases hq0 : q = 0
    · rw [hq, hq0, mul_zero]
    · have : q ≥ 1 ∨ q ≤ -1 := by omega
      rcases this with h1 | h1 <;> nlinarith only [hq, hYk_pos, hY_nonneg, hY_lt, h1]
  have hr0 : m % k = 0 := by
    by_contra hne
    have hpos : 0 < pellY a (m % k) := by
      have := pellY_ge_index ha (m % k); omega
    omega
  exact Nat.dvd_of_mod_eq_zero hr0

/-- If `Y_k^2 ∣ Y_m` (with `a ≥ 2, k ≥ 1`), then `Y_k ∣ m`. -/
lemma pellY_sq_dvd_imp {a : ℤ} (ha : 2 ≤ a) {k m : ℕ} (hk : 0 < k)
    (hdvd : pellY a k ^ 2 ∣ pellY a m) : pellY a k ∣ (m : ℤ) := by
  have hdvd1 : pellY a k ∣ pellY a m := dvd_trans (dvd_pow_self _ (by norm_num)) hdvd
  have hkm : k ∣ m := pellY_dvd_imp_dvd ha hk hdvd1
  rcases hkm with ⟨r, rfl⟩
  by_cases hr : r = 0
  · subst hr; simp
  · have hmul := (pell_mul_modEq a k r).2
    rcases hmul with h0 | hY
    · exact absurd h0 hr
    · have h23 : pellY a k ^ 2 ∣ pellY a k ^ 3 := ⟨pellY a k, by ring⟩
      have hmod := Int.ModEq.of_dvd h23 hY
      have hdiv2 : pellY a k ^ 2 ∣ (r : ℤ) * pellX a k ^ (r - 1) * pellY a k :=
        Int.modEq_zero_iff_dvd.mp (hmod.symm.trans (Int.modEq_zero_iff_dvd.mpr hdvd))
      have hYk_ne : pellY a k ≠ 0 := by
        have := pellY_ge_index ha k; omega
      have hdiv1 : pellY a k ∣ (r : ℤ) * pellX a k ^ (r - 1) := by
        rcases hdiv2 with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        have : pellY a k * ((r : ℤ) * pellX a k ^ (r - 1)) = pellY a k * (pellY a k * t) := by
          linarith
        exact mul_left_cancel₀ hYk_ne this
      have hcop1 : IsCoprime (pellY a k) (pellX a k) := by
        refine ⟨-(a ^ 2 - 1) * pellY a k, pellX a k, ?_⟩
        linear_combination pell_eq a k
      have hcop : IsCoprime (pellY a k) (pellX a k ^ (r - 1)) := hcop1.pow_right
      have hdiv_r : pellY a k ∣ (r : ℤ) := hcop.dvd_of_dvd_mul_right hdiv1
      push_cast
      exact dvd_mul_of_dvd_right hdiv_r (k : ℤ)

/-- Step-down modulo `X_m` (first step-down lemma). -/
lemma pell_stepdown_X {a : ℤ} (m : ℕ) :
    (∀ r : ℕ, pellY a (2 * m + r) ≡ -pellY a r [ZMOD pellX a m] ∧
              pellX a (2 * m + r) ≡ -pellX a r [ZMOD pellX a m]) ∧
    (∀ r : ℕ, pellY a (4 * m + r) ≡ pellY a r [ZMOD pellX a m]) ∧
    (∀ r : ℕ, r ≤ m → pellY a (2 * m - r) ≡ pellY a r [ZMOD pellX a m]) := by
  have hY2m : pellY a (2 * m) ≡ 0 [ZMOD pellX a m] := by
    rw [pellY_double, Int.modEq_zero_iff_dvd]
    exact ⟨2 * pellY a m, by ring⟩
  have hX2m : pellX a (2 * m) ≡ -1 [ZMOD pellX a m] := by
    rw [pellX_double, Int.modEq_iff_dvd]
    exact ⟨-2 * pellX a m, by ring⟩
  have h1 : ∀ r, pellY a (2 * m + r) ≡ -pellY a r [ZMOD pellX a m] ∧
      pellX a (2 * m + r) ≡ -pellX a r [ZMOD pellX a m] := by
    intro r
    constructor
    · rw [pellY_add]
      have := (hY2m.mul_right (pellX a r)).add (hX2m.mul_right (pellY a r))
      simpa using this
    · rw [pellX_add]
      have h2 := (hY2m.mul_left (a ^ 2 - 1)).mul_right (pellY a r)
      have := (hX2m.mul_right (pellX a r)).add h2
      simpa using this
  have h2 : ∀ r, pellY a (4 * m + r) ≡ pellY a r [ZMOD pellX a m] := by
    intro r
    have h4 : 4 * m + r = 2 * m + (2 * m + r) := by omega
    rw [h4]
    have ha := (h1 (2 * m + r)).1
    have hb := (h1 r).1.neg
    simpa using ha.trans hb
  have h3 : ∀ r ≤ m, pellY a (2 * m - r) ≡ pellY a r [ZMOD pellX a m] := by
    intro r hr
    have h2mr : 2 * m - r = m + (m - r) := by omega
    rw [h2mr, pellY_add]
    have hmr : m - (m - r) = r := by omega
    have hsub' : pellY a r = pellY a m * pellX a (m - r) - pellX a m * pellY a (m - r) := by
      have := (@pell_sub a m (m - r) (Nat.sub_le m r)).2
      rwa [hmr] at this
    rw [Int.modEq_iff_dvd, hsub']
    exact ⟨-2 * pellY a (m - r), by ring⟩
  exact ⟨h1, h2, h3⟩

lemma pellY_add_four_mul_modEq {a : ℤ} (m q r : ℕ) :
    pellY a (4 * m * q + r) ≡ pellY a r [ZMOD pellX a m] := by
  induction q with
  | zero => simp [Int.ModEq]
  | succ q ih =>
    have h : 4 * m * (q + 1) + r = 4 * m + (4 * m * q + r) := by ring
    rw [h]
    exact ((pell_stepdown_X m).2.1 (4 * m * q + r)).trans ih

/-- From `Y_j ≡ Y_k (mod X_m)` with `a ≥ 2`, `m ≥ 1`, `4 * Y_k ≤ Y_m`, deduce `j ≡ ±k (mod 2m)`. -/
lemma pellY_modEq_X_imp {a : ℤ} (ha : 2 ≤ a) {m j k : ℕ} (hm : 0 < m)
    (hk : 4 * pellY a k ≤ pellY a m)
    (hmod : pellY a j ≡ pellY a k [ZMOD pellX a m]) :
    (2 * m : ℤ) ∣ ((j : ℤ) - k) ∨ (2 * m : ℤ) ∣ ((j : ℤ) + k) := by
  set r := j % (4 * m)
  have hr_lt : r < 4 * m := Nat.mod_lt j (by omega)
  have hj_eq : j = 4 * m * (j / (4 * m)) + r := (Nat.div_add_mod j (4 * m)).symm
  have hmod_r : pellY a r ≡ pellY a k [ZMOD pellX a m] := by
    have h1 := pellY_add_four_mul_modEq (a := a) m (j / (4 * m)) r
    rw [← hj_eq] at h1
    exact h1.symm.trans hmod
  have hYm_pos : 0 < pellY a m := by have := pellY_ge_index ha m; omega
  have hXm_pos : 0 < pellX a m := by have := (pell_nonneg_and_mono ha m).2.1; omega
  have ha2 : 3 ≤ a ^ 2 - 1 := by nlinarith only [ha]
  have hpe := pell_eq a m
  have hXm_gt : 3 * pellY a m < 2 * pellX a m := by
    have hsq : (3 * pellY a m) ^ 2 < (2 * pellX a m) ^ 2 := by
      have : (2 * pellX a m) ^ 2 - (3 * pellY a m) ^ 2 =
          (4 * (a ^ 2 - 1) - 9) * pellY a m ^ 2 + 4 := by linear_combination 4 * hpe
      have hpos : 0 < (4 * (a ^ 2 - 1) - 9) * pellY a m ^ 2 + 4 := by
        nlinarith only [ha2, hYm_pos]
      linarith
    nlinarith only [hsq, hYm_pos, hXm_pos]
  have hYm_lt_Xm : pellY a m < pellX a m := by
    have hsq : pellY a m ^ 2 < pellX a m ^ 2 := by nlinarith only [ha2, hpe, hYm_pos]
    nlinarith only [hsq, hYm_pos, hXm_pos]
  have hYk_nonneg : 0 ≤ pellY a k := (pell_nonneg_and_mono ha k).1
  have hYk_lt_Xm : pellY a k < pellX a m := by linarith
  have hsum_lt_Xm : ∀ s ≤ m, pellY a s + pellY a k < pellX a m := by
    intro s hs
    have hYs : pellY a s ≤ pellY a m := (pellY_strictMono ha).monotone hs
    linarith
  have h_eq_of_mod : ∀ s ≤ m, pellY a s ≡ pellY a k [ZMOD pellX a m] → s = k := by
    intro s hs hms
    have hYs_nonneg : 0 ≤ pellY a s := (pell_nonneg_and_mono ha s).1
    have hYs_lt_Xm : pellY a s < pellX a m := lt_of_le_of_lt ((pellY_strictMono ha).monotone hs) hYm_lt_Xm
    rw [Int.modEq_iff_dvd] at hms
    rcases hms with ⟨q, hq⟩
    have hq0 : q = 0 := by
      by_contra hne
      have : q ≥ 1 ∨ q ≤ -1 := by omega
      rcases this with h1 | h1 <;> nlinarith only [hq, hYs_nonneg, hYs_lt_Xm, hYk_nonneg, hYk_lt_Xm, h1]
    have heq : pellY a s = pellY a k := by rw [hq0, mul_zero] at hq; linarith
    exact (pellY_strictMono ha).injective heq
  have h_neg_impossible : ∀ s ≤ m, 0 < s → ¬ (pellY a s ≡ -pellY a k [ZMOD pellX a m]) := by
    intro s hs hs_pos hms
    have hYs_pos : 0 < pellY a s := by have := pellY_ge_index ha s; omega
    have hsum_lt := hsum_lt_Xm s hs
    rw [Int.modEq_iff_dvd] at hms
    rcases hms with ⟨q, hq⟩
    have : q ≥ 1 ∨ q = 0 ∨ q ≤ -1 := by omega
    rcases this with h1 | h1 | h1
    · nlinarith only [hq, hYs_pos, hYk_nonneg, hsum_lt, h1]
    · rw [h1, mul_zero] at hq; linarith
    · nlinarith only [hq, hYs_pos, hYk_nonneg, hsum_lt, h1]
  by_cases h1 : r ≤ m
  · have hsk := h_eq_of_mod r h1 hmod_r
    left
    refine ⟨2 * ((j / (4 * m) : ℕ) : ℤ), ?_⟩
    have hjz : (j : ℤ) = 4 * m * ((j / (4 * m) : ℕ) : ℤ) + r := by exact_mod_cast hj_eq
    rw [hjz, hsk]; ring
  · by_cases h2 : r ≤ 2 * m
    · set s := 2 * m - r
      have hs_le : s ≤ m := by omega
      have h2ms : 2 * m - s = r := by omega
      have hmod_s : pellY a s ≡ pellY a k [ZMOD pellX a m] := by
        have hstep := (pell_stepdown_X (a := a) m).2.2 s hs_le
        rw [h2ms] at hstep
        exact hstep.symm.trans hmod_r
      have hsk := h_eq_of_mod s hs_le hmod_s
      right
      refine ⟨2 * ((j / (4 * m) : ℕ) : ℤ) + 1, ?_⟩
      have hjz : (j : ℤ) = 4 * m * ((j / (4 * m) : ℕ) : ℤ) + r := by exact_mod_cast hj_eq
      have hr_eq : (r : ℤ) = 2 * m - k := by omega
      rw [hjz, hr_eq]; ring
    · by_cases h3 : r ≤ 3 * m
      · set s := r - 2 * m
        have hs_le : s ≤ m := by omega
        have hs_pos : 0 < s := by omega
        have hr_eq : r = 2 * m + s := by omega
        have hstep := ((pell_stepdown_X (a := a) m).1 s).1
        rw [← hr_eq] at hstep
        have hneg : pellY a s ≡ -pellY a k [ZMOD pellX a m] := by
          have := (hstep.symm.trans hmod_r).neg
          simpa using this
        exact absurd hneg (h_neg_impossible s hs_le hs_pos)
      · set s := 4 * m - r
        have hs_le : s ≤ m := by omega
        have hs_pos : 0 < s := by omega
        have hr_eq : r = 2 * m + (2 * m - s) := by omega
        have hstep1 := ((pell_stepdown_X (a := a) m).1 (2 * m - s)).1
        rw [← hr_eq] at hstep1
        have hstep2 := (pell_stepdown_X (a := a) m).2.2 s hs_le
        have hneg : pellY a s ≡ -pellY a k [ZMOD pellX a m] := by
          have := (hstep1.symm.trans hmod_r).neg
          have h3' : pellY a (2 * m - s) ≡ -pellY a k [ZMOD pellX a m] := by simpa using this
          exact hstep2.symm.trans h3'
        exact absurd hneg (h_neg_impossible s hs_le hs_pos)

/-- Step-down modulo `X_m^2` for forward direction of Lemma 4.3. -/
lemma pell_modEq_X_sq (a : ℤ) (m k : ℕ) :
    pellX a (4 * m * k) ≡ 1 [ZMOD pellX a m ^ 2] ∧
    pellY a (4 * m * k) ≡ (k : ℤ) * pellY a (4 * m) [ZMOD pellX a m ^ 2] := by
  have hX4 : pellX a (4 * m) ≡ 1 [ZMOD pellX a m ^ 2] := by
    have h4 : 4 * m = 2 * (2 * m) := by ring
    rw [h4, pellX_double, pellX_double, Int.modEq_iff_dvd]
    refine ⟨8 - 8 * pellX a m ^ 2, ?_⟩
    ring
  have hY4_dvd : pellX a m ∣ pellY a (4 * m) := by
    have h4 : 4 * m = 2 * (2 * m) := by ring
    rw [h4, pellY_double, pellY_double]
    exact ⟨4 * pellX a (2 * m) * pellY a m, by ring⟩
  induction k with
  | zero => simp [pellX, pellY, Int.ModEq]
  | succ k ih =>
    obtain ⟨ihX, ihY⟩ := ih
    have hmul : 4 * m * (k + 1) = 4 * m * k + 4 * m := by ring
    rw [hmul]
    have hYk_dvd : pellX a m ∣ pellY a (4 * m * k) := by
      have h1 : pellX a m ∣ pellX a m ^ 2 := dvd_pow_self _ (by norm_num)
      have h2 := Int.ModEq.of_dvd h1 ihY
      exact Int.modEq_zero_iff_dvd.mp (h2.trans (Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hY4_dvd _)))
    constructor
    · rw [pellX_add]
      have hprod : (a ^ 2 - 1) * pellY a (4 * m * k) * pellY a (4 * m) ≡ 0 [ZMOD pellX a m ^ 2] := by
        rw [Int.modEq_zero_iff_dvd]
        rcases hYk_dvd with ⟨t1, ht1⟩
        rcases hY4_dvd with ⟨t2, ht2⟩
        refine ⟨(a ^ 2 - 1) * t1 * t2, ?_⟩
        rw [ht1, ht2]; ring
      simpa using (ihX.mul hX4).add hprod
    · rw [pellY_add]
      have h1 := ihY.mul hX4
      have h2 := ihX.mul_right (pellY a (4 * m))
      have hsum := h1.add h2
      convert hsum using 1
      push_cast; ring

lemma pellY_add_period_X_sq (a : ℤ) (B m s : ℕ) :
    pellY a (B + 4 * m * (pellX a m).natAbs * s) ≡ pellY a B [ZMOD pellX a m ^ 2] := by
  have h4 := pell_modEq_X_sq a m ((pellX a m).natAbs * s)
  have hY4_dvd : pellX a m ∣ pellY a (4 * m) := by
    have h4m : 4 * m = 2 * (2 * m) := by ring
    rw [h4m, pellY_double, pellY_double]
    exact ⟨4 * pellX a (2 * m) * pellY a m, by ring⟩
  have hY0 : pellY a (4 * m * ((pellX a m).natAbs * s)) ≡ 0 [ZMOD pellX a m ^ 2] := by
    refine h4.2.trans ?_
    rw [Int.modEq_zero_iff_dvd]
    rcases hY4_dvd with ⟨t, ht⟩
    have habs : pellX a m ∣ |pellX a m| := by
      rcases le_or_gt 0 (pellX a m) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h]; exact ⟨-1, by ring⟩
    rcases habs with ⟨u, hu⟩
    refine ⟨u * s * t, ?_⟩
    push_cast
    rw [hu, ht]; ring
  have hX1 : pellX a (4 * m * ((pellX a m).natAbs * s)) ≡ 1 [ZMOD pellX a m ^ 2] := h4.1
  have hassoc : 4 * m * (pellX a m).natAbs * s = 4 * m * ((pellX a m).natAbs * s) := by ring
  rw [hassoc, pellY_add]
  have := (hX1.mul_left (pellY a B)).add (hY0.mul_left (pellX a B))
  simpa using this

/-- Pairwise coprime integers whose product is a square are each squares. -/
lemma isSquare_of_mul_coprime_nat {a b : ℕ} (hcop : Nat.Coprime a b) (hsq : IsSquare (a * b)) :
    IsSquare a ∧ IsSquare b := by
  have hgcd_sq : ∀ x y : ℕ, Nat.gcd x y ^ 2 = Nat.gcd (x ^ 2) (y ^ 2) := by
    intro x y
    by_cases h0 : Nat.gcd x y = 0
    · have hx : x = 0 := by have := Nat.gcd_eq_zero_iff.mp h0; exact this.1
      have hy : y = 0 := by have := Nat.gcd_eq_zero_iff.mp h0; exact this.2
      simp [hx, hy]
    · set g := Nat.gcd x y
      obtain ⟨x', hx'⟩ := Nat.gcd_dvd_left x y
      obtain ⟨y', hy'⟩ := Nat.gcd_dvd_right x y
      have hcop' : Nat.Coprime x' y' := by
        have h1 : g * Nat.gcd x' y' = g * 1 := by
          rw [← Nat.gcd_mul_left, ← hx', ← hy', mul_one]
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h0) h1
      have hcop2 : Nat.Coprime (x' ^ 2) (y' ^ 2) := (hcop'.pow_left 2).pow_right 2
      have h1 : x ^ 2 = g ^ 2 * x' ^ 2 := by rw [hx', mul_pow]
      have h2 : y ^ 2 = g ^ 2 * y' ^ 2 := by rw [hy', mul_pow]
      rw [h1, h2, Nat.gcd_mul_left, hcop2.gcd_eq_one, mul_one]
  rcases hsq with ⟨r, hr⟩
  have ha : Nat.gcd a r ^ 2 = a := by
    calc Nat.gcd a r ^ 2 = Nat.gcd (a ^ 2) (r ^ 2) := hgcd_sq a r
      _ = Nat.gcd (a * a) (a * b) := by rw [pow_two, pow_two, ← hr]
      _ = a * Nat.gcd a b := Nat.gcd_mul_left a a b
      _ = a := by rw [hcop.gcd_eq_one, mul_one]
  have hb : Nat.gcd b r ^ 2 = b := by
    calc Nat.gcd b r ^ 2 = Nat.gcd (b ^ 2) (r ^ 2) := hgcd_sq b r
      _ = Nat.gcd (b * b) (b * a) := by rw [pow_two, pow_two, ← hr, mul_comm a b]
      _ = b * Nat.gcd b a := Nat.gcd_mul_left b b a
      _ = b := by rw [hcop.symm.gcd_eq_one, mul_one]
  exact ⟨⟨Nat.gcd a r, by rw [← pow_two, ha]⟩, ⟨Nat.gcd b r, by rw [← pow_two, hb]⟩⟩

lemma isSquare_int_of_nonneg_mul_coprime {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hcop : Int.gcd a b = 1) (hsq : IsSquare (a * b)) : IsSquare a ∧ IsSquare b := by
  rcases hsq with ⟨r, hr⟩
  have hnat : IsSquare (a.toNat * b.toNat) := by
    refine ⟨r.natAbs, ?_⟩
    zify
    rw [Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb, abs_mul_abs_self]
    exact hr
  have hcop_nat : Nat.Coprime a.toNat b.toNat := by
    rw [Nat.Coprime]
    have ha' : a.natAbs = a.toNat := by omega
    have hb' : b.natAbs = b.toNat := by omega
    rw [← ha', ← hb']
    exact hcop
  obtain ⟨⟨ra, hra⟩, ⟨rb, hrb⟩⟩ := isSquare_of_mul_coprime_nat hcop_nat hnat
  refine ⟨⟨ra, ?_⟩, ⟨rb, ?_⟩⟩ <;> omega

/-- Top-level helper definitions for Sun's Lemma 4.3 (prevents nested `let` whnf blowup). -/
def lucasD (A C : ℤ) : ℤ := (A ^ 2 - 4) * C ^ 2 + 4
def lucasE (A C x : ℤ) : ℤ := C ^ 2 * lucasD A C * x
def lucasF (A C x : ℤ) : ℤ := 4 * (A ^ 2 - 4) * lucasE A C x ^ 2 + 1
def lucasG (A C x : ℤ) : ℤ :=
  1 + C * lucasD A C * lucasF A C x - 2 * (A + 2) * (A - 2) ^ 2 * lucasE A C x ^ 2
def lucasH (A B C x y : ℤ) : ℤ :=
  C + B * lucasF A C x + (2 * y - 1) * C * lucasF A C x
def lucasI (A B C x y : ℤ) : ℤ :=
  (lucasG A C x ^ 2 - 1) * lucasH A B C x y ^ 2 + 1

/-- Sun's Lemma 4.3 (forward direction for even `A = 2a`, `a ≥ 2`, `B ≥ 1`):
produces arbitrarily large `x, y ≥ Z` with `D, F, I` individually squares. -/
lemma lemma_4_3_forward {a : ℤ} {B : ℕ} {C : ℤ} (ha : 2 ≤ a) (hB : 1 ≤ B)
    (hC : C = pellY a B) (Z : ℕ) :
    ∃ x y : ℕ, Z ≤ x ∧ Z ≤ y ∧ 0 < x ∧ 0 < y ∧
      IsSquare (lucasD (2 * a) C) ∧
      IsSquare (lucasF (2 * a) C x) ∧
      IsSquare (lucasI (2 * a) B C x y) := by
  set A := 2 * a
  set D := lucasD A C
  have hCpos : 1 ≤ C := by rw [hC]; have := pellY_ge_index ha B; omega
  have hDsq : D = (2 * pellX a B) ^ 2 := by
    dsimp [D, lucasD, A]; rw [hC]; linear_combination -4 * pell_eq a B
  have hDpos : 4 ≤ D := by
    have hXB : 1 ≤ pellX a B := (pell_nonneg_and_mono ha B).2.1
    nlinarith only [hDsq, hXB]
  have h4CD_pos : 0 < 4 * C ^ 2 * D := by nlinarith only [hCpos, hDpos]
  set M0 : ℕ := (4 * C ^ 2 * D).toNat
  have hM0_cast : (M0 : ℤ) = 4 * C ^ 2 * D := by dsimp [M0]; omega
  have hM0_pos : 0 < M0 := by dsimp [M0]; omega
  set t : ℕ := max Z 1 + 1
  set k : ℕ := M0 * t
  set m : ℕ := 4 * B * k
  have hk_pos : 0 < k := Nat.mul_pos hM0_pos (by dsimp [t]; omega)
  have hm_pos : 0 < m := Nat.mul_pos (by omega) hk_pos
  have hY4B : pellY a (4 * B) = 4 * pellX a (2 * B) * pellX a B * C := by
    have h4 : 4 * B = 2 * (2 * B) := by ring
    rw [h4, pellY_double, pellY_double, hC]; ring
  have h4CD_dvd_Y4B3 : 4 * C ^ 2 * D ∣ pellY a (4 * B) ^ 3 := by
    rw [hY4B, hDsq]
    refine ⟨4 * pellX a (2 * B) ^ 3 * pellX a B * C, ?_⟩
    ring
  have h4CD_dvd_Ym : 4 * C ^ 2 * D ∣ pellY a m := by
    have hmul := (pell_mul_modEq a (4 * B) k).2
    rcases hmul with h0 | hY
    · exact absurd h0 (by omega)
    · have hmod := Int.ModEq.of_dvd h4CD_dvd_Y4B3 hY
      have hdvd_rhs : 4 * C ^ 2 * D ∣ (k : ℤ) * pellX a (4 * B) ^ (k - 1) * pellY a (4 * B) := by
        have hk_eq : (k : ℤ) = (4 * C ^ 2 * D) * t := by
          dsimp [k]; rw [hM0_cast]
        rw [hk_eq]
        exact ⟨t * pellX a (4 * B) ^ (k - 1) * pellY a (4 * B), by ring⟩
      exact Int.modEq_zero_iff_dvd.mp (hmod.trans (Int.modEq_zero_iff_dvd.mpr hdvd_rhs))
  rcases h4CD_dvd_Ym with ⟨x_int, hx_eq⟩
  have hYm_ge : (m : ℤ) ≤ pellY a m := pellY_ge_index ha m
  have hx_ge : (t : ℤ) ≤ x_int := by
    have hm_ge : (4 * C ^ 2 * D) * t ≤ (m : ℤ) := by
      have hm_eq : (m : ℤ) = (4 * B : ℤ) * ((4 * C ^ 2 * D) * t) := by
        dsimp [m, k]; rw [hM0_cast]
      have h4B : (1 : ℤ) ≤ 4 * B := by omega
      have ht0 : (0 : ℤ) ≤ (4 * C ^ 2 * D) * t := by positivity
      nlinarith only [hm_eq, h4B, ht0]
    nlinarith only [hx_eq, hYm_ge, hm_ge, h4CD_pos]
  set x : ℕ := x_int.toNat
  have hx_cast : (x : ℤ) = x_int := by dsimp [x]; omega
  have hx_Z : Z ≤ x := by dsimp [x, t]; omega
  have hx_pos : 0 < x := by dsimp [x, t]; omega
  set E := lucasE A C x
  have hE_def : E = C ^ 2 * D * x := rfl
  have h4E : 4 * E = pellY a m := by
    rw [hE_def, hx_cast]; linarith
  set F := lucasF A C x
  have hF_def : F = 4 * (A ^ 2 - 4) * E ^ 2 + 1 := rfl
  have hFsq : F = pellX a m ^ 2 := by
    rw [hF_def]; dsimp [A]
    have hp := pell_eq a m
    rw [← h4E] at hp
    linear_combination -hp
  have hXm_pos : 1 ≤ pellX a m := (pell_nonneg_and_mono ha m).2.1
  have hFpos : 1 ≤ F := by nlinarith only [hFsq, hXm_pos]
  set G := lucasG A C x
  have hG_def : G = 1 + C * D * F - 2 * (A + 2) * (A - 2) ^ 2 * E ^ 2 := rfl
  have hG_ge2 : 2 ≤ G := by
    have hxz : (1 : ℤ) ≤ x := by exact_mod_cast hx_pos
    have hC2 : 1 ≤ C ^ 2 := by nlinarith only [hCpos]
    have hC2D : 1 ≤ C ^ 2 * D := by nlinarith only [hC2, hDpos]
    have hEpos : 1 ≤ E := by rw [hE_def]; nlinarith only [hC2D, hxz]
    have hG_eq : G = 1 + C * D + (4 * C * D - 2 * (A - 2)) * (A ^ 2 - 4) * E ^ 2 := by
      rw [hG_def, hF_def]; ring
    have hA_ge4 : 4 ≤ A := by omega
    have hA2_pos : 0 ≤ A ^ 2 - 4 := by nlinarith only [hA_ge4]
    have hD_ge : A ^ 2 ≤ D := by
      have : D = (A ^ 2 - 4) * C ^ 2 + 4 := rfl
      nlinarith only [this, hA2_pos, hC2]
    have hcoeff : 0 ≤ 4 * C * D - 2 * (A - 2) := by nlinarith only [hCpos, hD_ge, hA_ge4]
    have hterm : 0 ≤ (4 * C * D - 2 * (A - 2)) * (A ^ 2 - 4) * E ^ 2 := by positivity
    nlinarith only [hG_eq, hCpos, hDpos, hterm]
  set Pper : ℕ := 4 * m * (pellX a m).natAbs
  have hPper_pos : 0 < Pper := by
    dsimp [Pper]
    have : 0 < (pellX a m).natAbs := by omega
    positivity
  set target : ℕ := (C + B * F + (2 * (max Z 1 : ℤ) - 1) * C * F).toNat + 1
  set s : ℕ := target + 1
  set j : ℕ := B + Pper * s
  have hmod_2C : pellY G j ≡ C + B * F - C * F [ZMOD (2 * C)] := by
    have h2G2 : 2 * C ∣ 2 * G - 2 := by
      rw [hG_def, hE_def]
      refine ⟨D * F - 2 * (A + 2) * (A - 2) ^ 2 * C ^ 3 * D ^ 2 * (x : ℤ) ^ 2, ?_⟩
      ring
    have h1 : pellY G j ≡ (j : ℤ) [ZMOD (2 * C)] :=
      Int.ModEq.of_dvd h2G2 (pellY_modEq_index G j)
    have hC_dvd_m : C ∣ (m : ℤ) := by
      have : (m : ℤ) = 4 * B * (4 * C ^ 2 * D * t) := by
        dsimp [m, k]; rw [hM0_cast]
      exact ⟨16 * B * C * D * t, by linarith⟩
    have h2C_dvd_Pper : 2 * C ∣ (Pper * s : ℤ) := by
      rcases hC_dvd_m with ⟨u, hu⟩
      refine ⟨2 * u * (pellX a m).natAbs * s, ?_⟩
      dsimp [Pper]; push_cast; rw [hu]; ring
    have h2 : (j : ℤ) ≡ (B : ℤ) [ZMOD (2 * C)] := by
      dsimp [j]; rw [Int.modEq_iff_dvd]
      rcases h2C_dvd_Pper with ⟨u, hu⟩
      exact ⟨-u, by linarith⟩
    have hF_mod_2C : F ≡ 1 [ZMOD (2 * C)] := by
      rw [hF_def, hE_def, Int.modEq_iff_dvd]
      exact ⟨-2 * (A ^ 2 - 4) * C ^ 3 * D ^ 2 * (x : ℤ) ^ 2, by ring⟩
    have h3 : C + B * F - C * F ≡ (B : ℤ) [ZMOD (2 * C)] := by
      have hBF : (B : ℤ) * F ≡ B * 1 [ZMOD (2 * C)] := hF_mod_2C.mul_left B
      have hCF : C * F ≡ C * 1 [ZMOD (2 * C)] := hF_mod_2C.mul_left C
      have := ((Int.ModEq.refl C).add hBF).sub hCF
      simpa using this
    exact (h1.trans h2).trans h3.symm
  have hmod_F : pellY G j ≡ C + B * F - C * F [ZMOD F] := by
    have h2G_mod_F : 2 * G ≡ 2 * a [ZMOD F] := by
      rw [hG_def, Int.modEq_iff_dvd]
      refine ⟨(A - 2) - 2 * C * D, ?_⟩
      rw [hF_def]; dsimp [A]; ring
    have h1 : pellY G j ≡ pellY a j [ZMOD F] := pellY_modEq_param_gen h2G_mod_F j
    have h2 : pellY a j ≡ pellY a B [ZMOD F] := by
      rw [hFsq]
      dsimp [j, Pper]
      exact pellY_add_period_X_sq a B m s
    have h3 : C + B * F - C * F ≡ C [ZMOD F] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨C - B, by ring⟩
    rw [← hC] at h2
    exact (h1.trans h2).trans h3.symm
  have hcop : IsCoprime (2 * C) F := by
    refine ⟨-2 * (A ^ 2 - 4) * C ^ 3 * D ^ 2 * (x : ℤ) ^ 2, 1, ?_⟩
    rw [hF_def, hE_def]; ring
  have hdvd_2CF : 2 * C * F ∣ pellY G j - (C + B * F - C * F) :=
    hcop.mul_dvd (Int.modEq_iff_dvd.mp hmod_2C.symm) (Int.modEq_iff_dvd.mp hmod_F.symm)
  rcases hdvd_2CF with ⟨y_int, hy_eq⟩
  have hYj_ge : (j : ℤ) ≤ pellY G j := pellY_ge_index hG_ge2 j
  have hy_ge : (max Z 1 : ℤ) ≤ y_int := by
    have h1 : (target : ℤ) ≤ (s : ℤ) := by dsimp [s]; omega
    have h2 : (target : ℤ) ≤ (Pper : ℤ) * s := by nlinarith only [h1, hPper_pos]
    have h3 : C + B * F + (2 * (max Z 1 : ℤ) - 1) * C * F < (target : ℤ) := by
      dsimp [target]; omega
    have hj_big : C + B * F + (2 * (max Z 1 : ℤ) - 1) * C * F < (j : ℤ) := by
      have : (j : ℤ) = (B : ℤ) + (Pper : ℤ) * s := by push_cast [j]; rfl
      linarith
    have hCF_pos : 0 < 2 * C * F := by nlinarith only [hCpos, hFpos]
    nlinarith only [hy_eq, hYj_ge, hj_big, hCF_pos]
  set y : ℕ := y_int.toNat
  have hy_cast : (y : ℤ) = y_int := by dsimp [y]; omega
  refine ⟨x, y, hx_Z, by dsimp [y]; omega, hx_pos, by dsimp [y]; omega, ?_, ?_, ?_⟩
  · exact ⟨2 * pellX a B, by rw [← sq]; exact hDsq⟩
  · exact ⟨pellX a m, by rw [← sq]; exact hFsq⟩
  · have hH_eq : lucasH A B C x y = pellY G j := by
      show C + B * F + (2 * (y : ℤ) - 1) * C * F = pellY G j
      rw [hy_cast]; linarith
    refine ⟨pellX G j, ?_⟩
    show (G ^ 2 - 1) * lucasH A B C x y ^ 2 + 1 = pellX G j * pellX G j
    rw [hH_eq, ← sq]
    linear_combination -pell_eq G j

/-- Sun's Lemma 4.3 (backward direction for even `A = 2a`, `a ≥ 2`, `B ≥ 1`, `C ≥ B`, `x, y > 0`). -/
lemma lemma_4_3_backward {a : ℤ} {B : ℕ} {C : ℤ} {x y : ℕ}
    (ha : 2 ≤ a) (hB : 1 ≤ B) (hCB : (B : ℤ) ≤ C) (hx : 0 < x) (hy : 0 < y)
    (hsq : IsSquare (lucasD (2 * a) C * lucasF (2 * a) C x * lucasI (2 * a) B C x y)) :
    C = pellY a B := by
  set A := 2 * a
  set D := lucasD A C
  set E := lucasE A C x
  set F := lucasF A C x
  set G := lucasG A C x
  set H := lucasH A B C x y
  set I := lucasI A B C x y
  have hD_def : D = (A ^ 2 - 4) * C ^ 2 + 4 := rfl
  have hE_def : E = C ^ 2 * D * x := rfl
  have hF_def : F = 4 * (A ^ 2 - 4) * E ^ 2 + 1 := rfl
  have hG_def : G = 1 + C * D * F - 2 * (A + 2) * (A - 2) ^ 2 * E ^ 2 := rfl
  have hH_def : H = C + B * F + (2 * (y : ℤ) - 1) * C * F := rfl
  have hI_def : I = (G ^ 2 - 1) * H ^ 2 + 1 := rfl
  have hCpos : 1 ≤ C := by omega
  have hC2 : 1 ≤ C ^ 2 := by nlinarith only [hCpos]
  have hxz : (1 : ℤ) ≤ x := by exact_mod_cast hx
  have hA_ge4 : 4 ≤ A := by omega
  have hA2_pos : 12 ≤ A ^ 2 - 4 := by nlinarith only [hA_ge4]
  have hDpos : 4 ≤ D := by nlinarith only [hD_def, hA2_pos, hC2]
  have hC2D : 1 ≤ C ^ 2 * D := by nlinarith only [hC2, hDpos]
  have hEpos : 1 ≤ E := by rw [hE_def]; nlinarith only [hC2D, hxz]
  have hFpos : 1 ≤ F := by nlinarith only [hF_def, hA2_pos, hEpos]
  have hG_ge2 : 2 ≤ G := by
    have hG_eq : G = 1 + C * D + (4 * C * D - 2 * (A - 2)) * (A ^ 2 - 4) * E ^ 2 := by
      rw [hG_def, hF_def]; ring
    have hD_ge : A ^ 2 ≤ D := by nlinarith only [hD_def, hA2_pos, hC2]
    have hcoeff : 0 ≤ 4 * C * D - 2 * (A - 2) := by nlinarith only [hCpos, hD_ge, hA_ge4]
    have hterm : 0 ≤ (4 * C * D - 2 * (A - 2)) * (A ^ 2 - 4) * E ^ 2 := by positivity
    nlinarith only [hG_eq, hCpos, hDpos, hterm]
  have hHpos : 1 ≤ H := by
    have h2y : 1 ≤ 2 * (y : ℤ) - 1 := by omega
    have h1 : 0 ≤ (B : ℤ) * F := by positivity
    have h2 : 0 ≤ (2 * (y : ℤ) - 1) * C * F := by positivity
    linarith only [hH_def, hCpos, h1, h2]
  have hIpos : 1 ≤ I := by
    have hG2 : 0 ≤ G ^ 2 - 1 := by nlinarith only [hG_ge2]
    have : 0 ≤ (G ^ 2 - 1) * H ^ 2 := by positivity
    linarith only [hI_def, this]
  -- Pairwise coprimality of D, F, I
  have hcop_DF : IsCoprime D F := by
    refine ⟨-4 * (A ^ 2 - 4) * C ^ 4 * D * (x : ℤ) ^ 2, 1, ?_⟩
    rw [hF_def, hE_def]; ring
  have hcop_DI : IsCoprime D I := by
    have hG1 : D ∣ G - 1 := by
      rw [hG_def, hE_def]
      refine ⟨C * F - 2 * (A + 2) * (A - 2) ^ 2 * C ^ 4 * D * (x : ℤ) ^ 2, ?_⟩
      ring
    rcases hG1 with ⟨q, hq⟩
    refine ⟨-q * (G + 1) * H ^ 2, 1, ?_⟩
    rw [hI_def]
    linear_combination (G + 1) * H ^ 2 * hq
  have hcop_FI : IsCoprime F I := by
    have h4I_mod : 4 * I ≡ D [ZMOD F] := by
      have h2G : 2 * G ≡ A [ZMOD F] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨(A - 2) - 2 * C * D, ?_⟩
        rw [hG_def, hF_def]; ring
      have hH_mod : H ≡ C [ZMOD F] := by
        rw [Int.modEq_iff_dvd]
        exact ⟨-(B + (2 * (y : ℤ) - 1) * C), by rw [hH_def]; ring⟩
      have h1 : (2 * G) ^ 2 - 4 ≡ A ^ 2 - 4 [ZMOD F] := (h2G.pow 2).sub_right 4
      have h2 := (h1.mul (hH_mod.pow 2)).add_right 4
      have hL : 4 * I = ((2 * G) ^ 2 - 4) * H ^ 2 + 4 := by rw [hI_def]; ring
      rw [hL, hD_def]
      exact h2
    have hcop_F4I : IsCoprime F (4 * I) := by
      rcases Int.modEq_iff_dvd.mp h4I_mod.symm with ⟨t, ht⟩
      rcases hcop_DF with ⟨u, v, huv⟩
      refine ⟨v - u * t, u, ?_⟩
      linear_combination huv + u * ht
    exact hcop_F4I.of_mul_right_right
  have hcop_DF_I : Int.gcd (D * F) I = 1 :=
    Int.isCoprime_iff_gcd_eq_one.mp (hcop_DI.mul_left hcop_FI)
  have hcop_D_F : Int.gcd D F = 1 := Int.isCoprime_iff_gcd_eq_one.mp hcop_DF
  have hDF_nn : 0 ≤ D * F := by positivity
  obtain ⟨hsq_DF, hsq_I⟩ := isSquare_int_of_nonneg_mul_coprime hDF_nn (by omega) hcop_DF_I hsq
  obtain ⟨hsq_D, hsq_F⟩ := isSquare_int_of_nonneg_mul_coprime (by omega) (by omega) hcop_D_F hsq_DF
  -- Extract k, m, j via pell_converse
  rcases hsq_D with ⟨rD, hrD⟩
  have hD_4 : D = 4 * ((a ^ 2 - 1) * C ^ 2 + 1) := by rw [hD_def]; dsimp [A]; ring
  have hrD_even : 2 ∣ rD := by
    have : 2 ∣ rD * rD := ⟨2 * ((a ^ 2 - 1) * C ^ 2 + 1), by linarith⟩
    exact (Int.prime_two.dvd_or_dvd this).elim id id
  rcases hrD_even with ⟨xD, rfl⟩
  have hpe_D : (xD.natAbs : ℤ) ^ 2 - (a ^ 2 - 1) * C ^ 2 = 1 := by
    have h1 : (xD.natAbs : ℤ) ^ 2 = xD ^ 2 := Int.natAbs_sq xD
    nlinarith only [h1, hrD, hD_4]
  obtain ⟨k, _, hCk⟩ := pell_converse ha (by positivity) (by omega) hpe_D
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    rw [hk0', pellY_zero] at hCk; omega
  rcases hsq_F with ⟨rF, hrF⟩
  have hpe_F : (rF.natAbs : ℤ) ^ 2 - (a ^ 2 - 1) * (4 * E) ^ 2 = 1 := by
    have h1 : (rF.natAbs : ℤ) ^ 2 = rF ^ 2 := Int.natAbs_sq rF
    have h2 : F = (a ^ 2 - 1) * (4 * E) ^ 2 + 1 := by rw [hF_def]; dsimp [A]; ring
    nlinarith only [h1, hrF, h2]
  obtain ⟨m, hXm_eq, h4Em⟩ := pell_converse ha (by positivity) (by omega) hpe_F
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm0' : m = 0 := by omega
    rw [hm0', pellY_zero] at h4Em; omega
  have hF_eq_Xm2 : F = pellX a m ^ 2 := by
    rw [← hXm_eq, Int.natAbs_sq, sq]; exact hrF
  rcases hsq_I with ⟨rI, hrI⟩
  have hpe_I : (rI.natAbs : ℤ) ^ 2 - (G ^ 2 - 1) * H ^ 2 = 1 := by
    have h1 : (rI.natAbs : ℤ) ^ 2 = rI ^ 2 := Int.natAbs_sq rI
    nlinarith only [h1, hrI, hI_def]
  obtain ⟨j, _, hHj⟩ := pell_converse hG_ge2 (by positivity) (by omega) hpe_I
  -- C^2 ∣ 4 * E = pellY a m => C ∣ m
  have hC2_dvd : pellY a k ^ 2 ∣ pellY a m := by
    rw [← hCk, ← h4Em]
    exact ⟨4 * D * x, by rw [hE_def]; ring⟩
  have hC_dvd_m : C ∣ (m : ℤ) := by
    rw [hCk]
    exact pellY_sq_dvd_imp ha hk_pos hC2_dvd
  -- Modulo 2 * C: j ≡ B (mod 2 * C)
  have hj_mod_2C : (j : ℤ) ≡ (B : ℤ) [ZMOD (2 * C)] := by
    have h2G2 : 2 * C ∣ 2 * G - 2 := by
      rw [hG_def, hE_def]
      refine ⟨D * F - 2 * (A + 2) * (A - 2) ^ 2 * C ^ 3 * D ^ 2 * (x : ℤ) ^ 2, ?_⟩
      ring
    have h1 : H ≡ (j : ℤ) [ZMOD (2 * C)] := by
      rw [hHj]
      exact Int.ModEq.of_dvd h2G2 (pellY_modEq_index G j)
    have hF_mod_2C : F ≡ 1 [ZMOD (2 * C)] := by
      rw [hF_def, hE_def, Int.modEq_iff_dvd]
      exact ⟨-2 * (A ^ 2 - 4) * C ^ 3 * D ^ 2 * (x : ℤ) ^ 2, by ring⟩
    have h2 : H ≡ (B : ℤ) [ZMOD (2 * C)] := by
      rw [hH_def]
      have hBF := hF_mod_2C.mul_left (B : ℤ)
      have hCF := hF_mod_2C.mul_left ((2 * (y : ℤ) - 1) * C)
      have hsum := ((Int.ModEq.refl C).add hBF).add hCF
      have hsimp : C + (B : ℤ) * 1 + (2 * (y : ℤ) - 1) * C * 1 ≡ (B : ℤ) [ZMOD (2 * C)] := by
        rw [Int.modEq_iff_dvd]
        exact ⟨-y, by ring⟩
      exact hsum.trans hsimp
    exact h1.symm.trans h2
  -- Modulo pellX a m: pellY a j ≡ pellY a k (mod pellX a m)
  have hYj_mod_Xm : pellY a j ≡ pellY a k [ZMOD pellX a m] := by
    have hXm_dvd_F : pellX a m ∣ F := by rw [hF_eq_Xm2]; exact dvd_pow_self _ (by norm_num)
    have h2G_mod_F : 2 * G ≡ 2 * a [ZMOD F] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨(A - 2) - 2 * C * D, ?_⟩
      rw [hG_def, hF_def]; dsimp [A]; ring
    have h1 : H ≡ pellY a j [ZMOD F] := by
      rw [hHj]
      exact pellY_modEq_param_gen h2G_mod_F j
    have h2 : H ≡ C [ZMOD F] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨-(B + (2 * (y : ℤ) - 1) * C), by rw [hH_def]; ring⟩
    rw [hCk] at h2
    exact Int.ModEq.of_dvd hXm_dvd_F (h1.symm.trans h2)
  have h4Yk_le_Ym : 4 * pellY a k ≤ pellY a m := by
    rw [← hCk, ← h4Em, hE_def]
    have hCD : 1 ≤ C * D := by nlinarith only [hCpos, hDpos]
    have hCDx : 1 ≤ C * D * x := by nlinarith only [hCD, hxz]
    nlinarith only [hCpos, hCDx]
  have h2m_dvd := pellY_modEq_X_imp ha hm_pos h4Yk_le_Ym hYj_mod_Xm
  have h2C_dvd_2m : 2 * C ∣ (2 * m : ℤ) := by
    rcases hC_dvd_m with ⟨u, hu⟩
    exact ⟨u, by linarith⟩
  have hk_le_C : (k : ℤ) ≤ C := by rw [hCk]; exact pellY_ge_index ha k
  rcases h2m_dvd with hd | hd
  · have hdiff : (j : ℤ) ≡ (k : ℤ) [ZMOD (2 * C)] := Int.modEq_iff_dvd.mpr (by
      rcases dvd_trans h2C_dvd_2m hd with ⟨t, ht⟩
      exact ⟨-t, by linarith⟩)
    have hBk : (B : ℤ) ≡ (k : ℤ) [ZMOD (2 * C)] := hj_mod_2C.symm.trans hdiff
    rcases Int.modEq_iff_dvd.mp hBk with ⟨q, hq⟩
    have hq0 : q = 0 := by
      by_contra hne
      have : q ≥ 1 ∨ q ≤ -1 := by omega
      rcases this with h1 | h1 <;> nlinarith only [hq, hB, hCB, hk_pos, hk_le_C, h1]
    have hBk_eq : B = k := by rw [hq0, mul_zero] at hq; omega
    rw [hBk_eq]; exact hCk
  · have hsum : (j : ℤ) ≡ -(k : ℤ) [ZMOD (2 * C)] := Int.modEq_iff_dvd.mpr (by
      rcases dvd_trans h2C_dvd_2m hd with ⟨t, ht⟩
      exact ⟨-t, by linarith⟩)
    have hBk : (B : ℤ) ≡ -(k : ℤ) [ZMOD (2 * C)] := hj_mod_2C.symm.trans hsum
    rcases Int.modEq_iff_dvd.mp hBk with ⟨q, hq⟩
    have : q ≥ 1 ∨ q = 0 ∨ q = -1 ∨ q ≤ -2 := by omega
    rcases this with h1 | h1 | h1 | h1
    · nlinarith only [hq, hB, hCB, hk_pos, hk_le_C, h1]
    · rw [h1, mul_zero] at hq; omega
    · have hBk_eq : B = k := by rw [h1] at hq; omega
      rw [hBk_eq]; exact hCk
    · nlinarith only [hq, hB, hCB, hk_pos, hk_le_C, h1]

/-- Lemma 4.5 for U = 1, V = 2, A = 2 * a. -/
lemma lemma_4_5_two (a : ℤ) (B : ℕ) (hB : 1 ≤ B) :
    3 * 2 ^ B * pellY a B ≡ 2 * ((2 ^ B) ^ 2 - 1) [ZMOD (4 * a - 5)] := by
  have hsum : ∀ n : ℕ, 1 ≤ n →
      3 * 2 ^ (n - 1) * pellY a n ≡ 4 ^ n - 1 [ZMOD (4 * a - 5)] := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      match n with
      | 0 => omega
      | 1 => simp [pellY, Int.ModEq]
      | 2 =>
        simp only [pellY]
        rw [Int.modEq_iff_dvd]
        exact ⟨-3, by ring⟩
      | k + 3 =>
        have h1 : 3 * 2 ^ (k + 1) * pellY a (k + 2) ≡ 4 ^ (k + 2) - 1 [ZMOD (4 * a - 5)] := by
          simpa using ih (k + 2) (by omega) (by omega)
        have h0 : 3 * 2 ^ k * pellY a (k + 1) ≡ 4 ^ (k + 1) - 1 [ZMOD (4 * a - 5)] := by
          simpa using ih (k + 1) (by omega) (by omega)
        have hstep : 4 * a ≡ 5 [ZMOD (4 * a - 5)] :=
          Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩
        have hrec : 3 * 2 ^ (k + 2) * pellY a (k + 3) =
            (4 * a) * (3 * 2 ^ (k + 1) * pellY a (k + 2)) -
            4 * (3 * 2 ^ k * pellY a (k + 1)) := by
          simp only [pellY]; ring
        have hsub3 : k + 3 - 1 = k + 2 := by omega
        rw [hsub3, hrec]
        have hcomb := (hstep.mul h1).sub (h0.mul_left 4)
        convert hcomb using 1
        ring
  have h1 := (hsum B hB).mul_left 2
  have h2pow : (2 : ℤ) * (3 * (2 : ℤ) ^ (B - 1) * pellY a B) = 3 * (2 : ℤ) ^ B * pellY a B := by
    have h2 : (2 : ℤ) * (2 : ℤ) ^ (B - 1) = (2 : ℤ) ^ B := by
      rw [← pow_succ', Nat.sub_add_cancel hB]
    linear_combination 3 * pellY a B * h2
  have h4pow : (4 : ℤ) ^ B = ((2 : ℤ) ^ B) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h2pow, h4pow] at h1
  exact h1

/-- Lemma 4.6 for V = 2, A = 2 * a (positive W, a). -/
lemma lemma_4_6_two {a W : ℤ} {B : ℕ} (hB : 1 ≤ B) (hW : 1 ≤ W)
    (hA1 : 2 ^ (4 * B) ≤ 2 * a) (hA2 : W ^ 4 ≤ 2 * a)
    (hmod : 3 * W * pellY a B ≡ 2 * (W ^ 2 - 1) [ZMOD (4 * a - 5)]) :
    W = 2 ^ B := by
  have h45 := lemma_4_5_two a B hB
  have hsub := (h45.mul_left W).sub (hmod.mul_left ((2 : ℤ) ^ B))
  have hlhs : W * (3 * 2 ^ B * pellY a B) - 2 ^ B * (3 * W * pellY a B) = 0 := by ring
  have hrhs : W * (2 * ((2 ^ B) ^ 2 - 1)) - 2 ^ B * (2 * (W ^ 2 - 1)) =
      2 * (2 ^ B - W) * (2 ^ B * W + 1) := by ring
  rw [hlhs, hrhs] at hsub
  have hdvd2 : 4 * a - 5 ∣ 2 * ((2 ^ B - W) * (2 ^ B * W + 1)) := by
    have := Int.modEq_iff_dvd.mp hsub
    simpa [mul_assoc] using this
  have hcop : IsCoprime (4 * a - 5) 2 := ⟨1, 3 - 2 * a, by ring⟩
  have hdvd : 4 * a - 5 ∣ (2 ^ B - W) * (2 ^ B * W + 1) := hcop.dvd_of_dvd_mul_left hdvd2
  set M : ℤ := max (2 ^ B) W
  have h2B_ge2 : (2 : ℤ) ≤ 2 ^ B := by
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ B := pow_le_pow_right₀ (by norm_num) hB
  have hM2 : 2 ≤ M := le_trans h2B_ge2 (le_max_left _ _)
  have hM4 : M ^ 4 ≤ 2 * a := by
    dsimp [M]
    rcases le_total ((2 : ℤ) ^ B) W with hle | hle
    · rw [max_eq_right hle]; exact hA2
    · rw [max_eq_left hle]
      have : ((2 : ℤ) ^ B) ^ 4 = 2 ^ (4 * B) := by rw [← pow_mul, mul_comm]
      rw [this]; exact hA1
  have hbound : |(2 ^ B - W) * (2 ^ B * W + 1)| < 4 * a - 5 := by
    have hdiff : |2 ^ B - W| ≤ M := by
      have h2 : (2 : ℤ) ^ B ≤ M := le_max_left _ _
      have h3 : W ≤ M := le_max_right _ _
      rw [abs_le]; constructor <;> linarith
    have hprod : 0 ≤ 2 ^ B * W + 1 := by positivity
    have hprod_le : 2 ^ B * W + 1 ≤ M ^ 2 + 1 := by
      have h2 : (2 : ℤ) ^ B ≤ M := le_max_left _ _
      have h3 : W ≤ M := le_max_right _ _
      nlinarith only [h2, h3, h2B_ge2, hW]
    have habs : |(2 ^ B - W) * (2 ^ B * W + 1)| = |2 ^ B - W| * (2 ^ B * W + 1) := by
      rw [abs_mul, abs_of_nonneg hprod]
    rw [habs]
    have hstep1 : |2 ^ B - W| * (2 ^ B * W + 1) ≤ M * (M ^ 2 + 1) :=
      mul_le_mul hdiff hprod_le hprod (by linarith)
    have hM2_ge4 : 4 ≤ M ^ 2 := by nlinarith only [hM2]
    have hM3_ge8 : 8 ≤ M ^ 3 := by nlinarith only [hM2, hM2_ge4]
    have hstep2 : M * (M ^ 2 + 1) < 2 * M ^ 4 - 5 := by
      have : M ^ 4 = M * M ^ 3 := by ring
      nlinarith only [this, hM2, hM2_ge4, hM3_ge8]
    linarith only [hstep1, hstep2, hM4]
  have h4a_pos : 0 < 4 * a - 5 := by
    have : (16 : ℤ) ≤ M ^ 4 := by
      have h1 : 4 ≤ M ^ 2 := by nlinarith only [hM2]
      have h2 : M ^ 4 = (M ^ 2) ^ 2 := by ring
      nlinarith only [h1, h2]
    linarith only [this, hM4]
  have hzero : (2 ^ B - W) * (2 ^ B * W + 1) = 0 := by
    rcases hdvd with ⟨q, hq⟩
    by_contra hne
    have hq_ne : q ≠ 0 := by intro h0; rw [hq, h0, mul_zero] at hne; exact hne rfl
    have habs_q : 1 ≤ |q| := Int.one_le_abs hq_ne
    have : 4 * a - 5 ≤ |(2 ^ B - W) * (2 ^ B * W + 1)| := by
      rw [hq, abs_mul, abs_of_pos h4a_pos]
      nlinarith only [habs_q, h4a_pos]
    linarith only [this, hbound]
  have hpos : 0 < (2 : ℤ) ^ B * W + 1 := by positivity
  rcases mul_eq_zero.mp hzero with h1 | h2
  · linarith
  · linarith

/-- Elementary rational inequalities (Lemma 4.1(i)-(ii)). -/
lemma one_sub_pow_ge {θ : ℚ} (_h0 : 0 ≤ θ) (h1 : θ ≤ 1) (n : ℕ) :
    1 - n * θ ≤ (1 - θ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    push_cast
    have h1m : 0 ≤ 1 - θ := by linarith
    have hmul : (1 - n * θ) * (1 - θ) ≤ (1 - θ) ^ n * (1 - θ) :=
      mul_le_mul_of_nonneg_right ih h1m
    have hexp : (1 - n * θ) * (1 - θ) = 1 - (n + 1) * θ + n * θ ^ 2 := by ring
    have hnn : (0 : ℚ) ≤ n * θ ^ 2 := by positivity
    linarith

lemma inv_one_sub_le {θ : ℚ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) :
    (1 - θ)⁻¹ ≤ 1 + 2 * θ := by
  have hpos : 0 < 1 - θ := by linarith
  rw [inv_le_iff_one_le_mul₀' hpos]
  nlinarith

/-- Binomial expansion splitting `(V + 1)^(2X) / V^X` into fractional part + integer part. -/
lemma binom_ratio_split (V X : ℕ) (hV : 0 < V) :
    ((V + 1 : ℚ) ^ (2 * X)) / (V : ℚ) ^ X =
      (∑ i ∈ Finset.range X, (Nat.choose (2 * X) i : ℚ) * (V : ℚ) ^ i) / (V : ℚ) ^ X +
      ((Nat.choose (2 * X) X +
        V * ∑ i ∈ Finset.range X, Nat.choose (2 * X) (X + 1 + i) * V ^ i : ℕ) : ℚ) := by
  have hVq : (V : ℚ) ≠ 0 := by positivity
  have hVp : (V : ℚ) ^ X ≠ 0 := pow_ne_zero X hVq
  have hbin : ((V : ℚ) + 1) ^ (2 * X) =
      ∑ i ∈ Finset.range (2 * X + 1), (Nat.choose (2 * X) i : ℚ) * (V : ℚ) ^ i := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hsplit : ∑ i ∈ Finset.range (2 * X + 1), (Nat.choose (2 * X) i : ℚ) * (V : ℚ) ^ i =
      (∑ i ∈ Finset.range X, (Nat.choose (2 * X) i : ℚ) * (V : ℚ) ^ i) +
      (Nat.choose (2 * X) X : ℚ) * (V : ℚ) ^ X +
      ∑ i ∈ Finset.range X, (Nat.choose (2 * X) (X + 1 + i) : ℚ) * (V : ℚ) ^ (X + 1 + i) := by
    have h1 : 2 * X + 1 = (X + 1) + X := by omega
    rw [h1, Finset.sum_range_add, Finset.sum_range_succ]
  have htail : ∑ i ∈ Finset.range X, (Nat.choose (2 * X) (X + 1 + i) : ℚ) * (V : ℚ) ^ (X + 1 + i) =
      (V : ℚ) ^ X * ((V : ℚ) * ∑ i ∈ Finset.range X, (Nat.choose (2 * X) (X + 1 + i) : ℚ) * (V : ℚ) ^ i) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_add, pow_add, pow_one]; ring
  rw [hbin, hsplit, htail]
  push_cast
  field_simp [hVp]
  ring

lemma binom_frac_lt {V X : ℕ} (hV : 0 < V) :
    (∑ i ∈ Finset.range X, (Nat.choose (2 * X) i : ℚ) * (V : ℚ) ^ i) / (V : ℚ) ^ X <
      (2 ^ (2 * X) : ℚ) / (V : ℚ) := by
  have hVq : (0 : ℚ) < V := by positivity
  have hVp : (0 : ℚ) < (V : ℚ) ^ X := by positivity
  rw [div_lt_div_iff₀ hVp hVq]
  have hsum_le : ∑ i ∈ Finset.range X, (Nat.choose (2 * X) i : ℚ) * (V : ℚ) ^ i ≤
      ∑ i ∈ Finset.range X, (Nat.choose (2 * X) i : ℚ) * (V : ℚ) ^ (X - 1) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hi_le : i ≤ X - 1 := by simp at hi; omega
    have hpow : (V : ℚ) ^ i ≤ (V : ℚ) ^ (X - 1) := by
      have : (1 : ℚ) ≤ V := by exact_mod_cast hV
      exact pow_le_pow_right₀ this hi_le
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hsum_lt_all : ∑ i ∈ Finset.range X, (Nat.choose (2 * X) i : ℚ) < (2 ^ (2 * X) : ℚ) := by
    have hall : (∑ i ∈ Finset.range (2 * X + 1), (Nat.choose (2 * X) i : ℚ)) = 2 ^ (2 * X) := by
      exact_mod_cast Nat.sum_range_choose (2 * X)
    rw [← hall]
    have hsub : Finset.range X ⊆ Finset.range (2 * X + 1) :=
      Finset.range_mono (by omega)
    have hmem : X ∈ Finset.range (2 * X + 1) \ Finset.range X := by
      simp; omega
    have hpos_term : (0 : ℚ) < Nat.choose (2 * X) X := by
      exact_mod_cast Nat.choose_pos (by omega : X ≤ 2 * X)
    have hdecomp := Finset.sum_sdiff hsub (f := fun i => (Nat.choose (2 * X) i : ℚ))
    have hge_term : (Nat.choose (2 * X) X : ℚ) ≤
        ∑ i ∈ Finset.range (2 * X + 1) \ Finset.range X, (Nat.choose (2 * X) i : ℚ) :=
      Finset.single_le_sum (f := fun i => (Nat.choose (2 * X) i : ℚ))
        (fun i _ => by positivity) hmem
    linarith
  cases X with
  | zero => simp
  | succ X' =>
    simp only [Nat.add_sub_cancel] at hsum_le
    rw [← Finset.sum_mul] at hsum_le
    have h1 : (∑ i ∈ Finset.range (X' + 1), (Nat.choose (2 * (X' + 1)) i : ℚ) * (V : ℚ) ^ i) * (V : ℚ) ≤
        (∑ i ∈ Finset.range (X' + 1), (Nat.choose (2 * (X' + 1)) i : ℚ)) * (V : ℚ) ^ (X' + 1) := by
      calc (∑ i ∈ Finset.range (X' + 1), (Nat.choose (2 * (X' + 1)) i : ℚ) * (V : ℚ) ^ i) * (V : ℚ)
          ≤ ((∑ i ∈ Finset.range (X' + 1), (Nat.choose (2 * (X' + 1)) i : ℚ)) * (V : ℚ) ^ X') * (V : ℚ) :=
            mul_le_mul_of_nonneg_right hsum_le (by positivity)
        _ = (∑ i ∈ Finset.range (X' + 1), (Nat.choose (2 * (X' + 1)) i : ℚ)) * (V : ℚ) ^ (X' + 1) := by
            rw [pow_succ]; ring
    have h2 : (∑ i ∈ Finset.range (X' + 1), (Nat.choose (2 * (X' + 1)) i : ℚ)) * (V : ℚ) ^ (X' + 1) <
        (2 ^ (2 * (X' + 1)) : ℚ) * (V : ℚ) ^ (X' + 1) :=
      mul_lt_mul_of_pos_right hsum_lt_all (by positivity)
    linarith

/-- Standalone ratio estimate comparing `C / K` to `rho = (V + 1)^(2X) / V^X` (avoids `whnf` on `set` bindings). -/
lemma pell_ratio_bounds {U V A C K : ℚ} {X : ℕ}
    (hA : A = U * (V + 1)) (hU : 1 ≤ U) (hV : 1 ≤ V) (hK : 0 < K)
    (hA4 : 4 ≤ A) (hU2V4 : 4 ≤ U ^ 2 * V)
    (_hA_4X : 4 * (X : ℚ) ≤ A) (hU2V_4X : 4 * (X : ℚ) ≤ U ^ 2 * V)
    (hClo : (A - 1) ^ (2 * X) ≤ C) (hChi : C ≤ A ^ (2 * X))
    (hKlo : (U ^ 2 * V - 1) ^ X ≤ K) (hKhi : K ≤ (U ^ 2 * V) ^ X) :
    let rho := (V + 1) ^ (2 * X) / V ^ X
    rho * (1 - (2 * X : ℚ) / A) ≤ C / K ∧
    C / K ≤ rho * (1 + (2 * X : ℚ) / (U ^ 2 * V)) ∧
    |C / K - rho| ≤ rho * ((2 * X : ℚ) / (U * V)) := by
  intro rho
  have hUpos : 0 < U := by linarith
  have hVpos : 0 < V := by linarith
  have hApos : 0 < A := by linarith
  have hU2Vpos : 0 < U ^ 2 * V := by linarith
  have hAm1 : 0 ≤ A - 1 := by linarith
  have hU2Vm1 : 0 < U ^ 2 * V - 1 := by linarith
  have hrho_pos : 0 < rho := by dsimp [rho]; positivity
  have hlo : rho * (1 - (2 * X : ℚ) / A) ≤ C / K := by
    have h1 : (A - 1) ^ (2 * X) / (U ^ 2 * V) ^ X ≤ C / K := by
      rw [div_le_div_iff₀ (pow_pos hU2Vpos X) hK]
      exact mul_le_mul hClo hKhi (le_of_lt hK) (le_trans (pow_nonneg hAm1 _) hClo)
    have h2 : (A - 1) ^ (2 * X) / (U ^ 2 * V) ^ X = rho * (1 - 1 / A) ^ (2 * X) := by
      dsimp [rho]
      have h1m : (1 - 1 / A) ^ (2 * X) = (A - 1) ^ (2 * X) / A ^ (2 * X) := by
        rw [← div_pow]; congr 1; field_simp [ne_of_gt hApos]
      have hU2X : (U ^ 2 * V) ^ X = U ^ (2 * X) * V ^ X := by rw [mul_pow, ← pow_mul]
      have hAp : A ^ (2 * X) = U ^ (2 * X) * (V + 1) ^ (2 * X) := by rw [hA, mul_pow]
      rw [h1m, hU2X, hAp]
      field_simp [ne_of_gt hUpos, ne_of_gt hVpos]
    have h3 := one_sub_pow_ge (θ := 1 / A) (by positivity)
      (by rw [div_le_one hApos]; linarith) (2 * X)
    have h4 : 1 - (2 * X : ℚ) / A ≤ (1 - 1 / A) ^ (2 * X) := by
      push_cast at h3; ring_nf at h3 ⊢; linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (le_of_lt hrho_pos)
    linarith
  have hhi : C / K ≤ rho * (1 + (2 * X : ℚ) / (U ^ 2 * V)) := by
    have h1 : C / K ≤ A ^ (2 * X) / (U ^ 2 * V - 1) ^ X := by
      rw [div_le_div_iff₀ hK (pow_pos hU2Vm1 X)]
      exact mul_le_mul hChi hKlo (pow_nonneg (le_of_lt hU2Vm1) X) (by positivity)
    have h2 : A ^ (2 * X) / (U ^ 2 * V - 1) ^ X = rho * ((1 - 1 / (U ^ 2 * V)) ^ X)⁻¹ := by
      dsimp [rho]
      have hU2X : (U ^ 2) ^ X = U ^ (2 * X) := by rw [← pow_mul]
      have hsub : (1 - 1 / (U ^ 2 * V)) ^ X =
          (U ^ 2 * V - 1) ^ X / (U ^ (2 * X) * V ^ X) := by
        rw [← hU2X, ← mul_pow, ← div_pow]
        congr 1; field_simp [ne_of_gt hUpos, ne_of_gt hVpos]
      rw [hA, mul_pow, hsub, inv_div]
      field_simp [ne_of_gt hUpos, ne_of_gt hVpos]
    have h3 := one_sub_pow_ge (θ := 1 / (U ^ 2 * V)) (by positivity)
      (by rw [div_le_one hU2Vpos]; linarith) X
    have hX_div : (X : ℚ) / (U ^ 2 * V) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hU2Vpos (by norm_num)]; linarith
    have h4 : 1 - (X : ℚ) / (U ^ 2 * V) ≤ (1 - 1 / (U ^ 2 * V)) ^ X := by
      ring_nf at h3 ⊢; linarith
    have h4pos : 0 < 1 - (X : ℚ) / (U ^ 2 * V) := by linarith
    have h5 := inv_anti₀ h4pos h4
    have h6 := inv_one_sub_le (θ := (X : ℚ) / (U ^ 2 * V)) (by positivity) hX_div
    have h6' : (1 - (X : ℚ) / (U ^ 2 * V))⁻¹ ≤ 1 + (2 * X : ℚ) / (U ^ 2 * V) := by
      convert h6 using 1; ring
    have h7 := le_trans h5 h6'
    have h8 := mul_le_mul_of_nonneg_left h7 (le_of_lt hrho_pos)
    linarith
  have habs : |C / K - rho| ≤ rho * ((2 * X : ℚ) / (U * V)) := by
    have hUV_pos : 0 < U * V := mul_pos hUpos hVpos
    have hA_ge_UV : U * V ≤ A := by rw [hA]; linarith
    have hU2V_ge_UV : U * V ≤ U ^ 2 * V := by nlinarith
    have hlo_err : rho * ((2 * X : ℚ) / A) ≤ rho * ((2 * X : ℚ) / (U * V)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hUV_pos hA_ge_UV)
        (le_of_lt hrho_pos)
    have hhi_err : rho * ((2 * X : ℚ) / (U ^ 2 * V)) ≤ rho * ((2 * X : ℚ) / (U * V)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hUV_pos hU2V_ge_UV)
        (le_of_lt hrho_pos)
    rw [abs_le]; constructor <;> linarith
  exact ⟨hlo, hhi, habs⟩

/-- Theorem 4.1 (Sun) for `p = 2, P = 2, Q = 1` with `b ≥ 2`. -/
theorem theorem_4_1 {b g X Y e : ℕ} (hb2 : 2 ≤ b) (hb : b = 2 ^ e) (hg : 1 ≤ g)
    (hXb : b ≤ X) (hYb : b ≤ Y) (hdvd : Y ∣ Nat.choose (2 * X) X) :
    ∃ h k l w x y : ℕ, b ≤ h ∧ b ≤ k ∧ b ≤ l ∧ b ≤ w ∧ b ≤ x ∧ b ≤ y ∧
      let L : ℤ := (l : ℤ) * Y
      let U : ℤ := 2 * L * X
      let V : ℤ := 4 * g * w * Y
      let W : ℤ := b * w
      let K : ℤ := X + 1 + k * (U ^ 2 * V - 2)
      let A : ℤ := U * (V + 1)
      let B : ℕ := 2 * X + 1
      let C : ℤ := B + (A - 2) * h
      IsSquare (lucasD A C) ∧
      IsSquare (lucasF A C x) ∧
      IsSquare (lucasI A B C x y) ∧
      IsSquare ((U ^ 4 * V ^ 2 - 4) * K ^ 2 + 4) ∧
      (2 * A - 5) ∣ (3 * W * C - 2 * (W ^ 2 - 1)) ∧
      b * w = 2 ^ B ∧
      16 * (g : ℤ) ^ 2 * (C - K * L) ^ 2 < K ^ 2 := by
  set B : ℕ := 2 * X + 1
  have he_le_X : e ≤ X := by
    have : e < 2 ^ e := Nat.lt_two_pow_self
    omega
  have he_le_B : 2 * e ≤ B := by dsimp [B]; omega
  set w : ℕ := 2 ^ (B - e)
  have hbw : b * w = 2 ^ B := by
    rw [hb]; dsimp [w]; rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  have hw_ge_b : b ≤ w := by
    rw [hb]; dsimp [w]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  set Vn : ℕ := 4 * g * w * Y
  have hVn_pos : 0 < Vn := by
    have hw_pos : 0 < w := by omega
    have hY_pos : 0 < Y := by omega
    dsimp [Vn]; positivity
  have hVn_ge : 8 * g * 2 ^ (2 * X) ≤ Vn := by
    have h1 : 2 ^ B = 2 * 2 ^ (2 * X) := by dsimp [B]; rw [pow_succ']
    have h2 : b * w ≤ Y * w := Nat.mul_le_mul_right w hYb
    have h3 : 4 * g * (Y * w) = Vn := by dsimp [Vn]; ring
    nlinarith only [hbw, h1, h2, h3]
  set floorRho : ℕ := Nat.choose (2 * X) X +
      Vn * ∑ i ∈ Finset.range X, Nat.choose (2 * X) (X + 1 + i) * Vn ^ i
  have hY_dvd_floor : Y ∣ floorRho := by
    dsimp [floorRho]
    refine dvd_add hdvd ?_
    exact dvd_mul_of_dvd_left ⟨4 * g * w, by dsimp [Vn]; ring⟩ _
  rcases hY_dvd_floor with ⟨l, hl_eq⟩
  have hfloor_ge_V : Vn ≤ floorRho := by
    have h0_mem : 0 ∈ Finset.range X := Finset.mem_range.mpr (by omega)
    have hterm : 1 ≤ ∑ i ∈ Finset.range X, Nat.choose (2 * X) (X + 1 + i) * Vn ^ i := by
      have hch : 1 ≤ Nat.choose (2 * X) (X + 1) := Nat.choose_pos (by omega)
      calc 1 ≤ Nat.choose (2 * X) (X + 1 + 0) * Vn ^ 0 := by simpa using hch
        _ ≤ ∑ i ∈ Finset.range X, Nat.choose (2 * X) (X + 1 + i) * Vn ^ i :=
          Finset.single_le_sum (f := fun i => Nat.choose (2 * X) (X + 1 + i) * Vn ^ i)
            (fun _ _ => Nat.zero_le _) h0_mem
    dsimp [floorRho]; nlinarith only [hterm]
  have hl_ge_b : b ≤ l := by
    have h1 : 4 * g * w * Y ≤ Y * l := by rw [← hl_eq]; exact hfloor_ge_V
    have hY_pos : 0 < Y := by omega
    have h2 : 4 * g * w ≤ l := by nlinarith only [h1, hY_pos]
    nlinarith only [h2, hg, hw_ge_b]
  set L : ℤ := (l : ℤ) * Y
  have hL_eq : L = (floorRho : ℤ) := by dsimp [L]; rw [hl_eq]; push_cast; ring
  set U : ℤ := 2 * L * X
  set V : ℤ := 4 * g * w * Y
  have hV_eq : V = (Vn : ℤ) := rfl
  set aA : ℤ := L * X * (V + 1)
  set A : ℤ := U * (V + 1)
  have hA_eq : A = 2 * aA := by dsimp [A, aA, U]; ring
  have hVn_ge2 : 2 ≤ Vn := by
    have : 2 ≤ 2 ^ (2 * X) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 * X) := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith only [hVn_ge, hg, this]
  have hV_ge2 : 2 ≤ V := by rw [hV_eq]; exact_mod_cast hVn_ge2
  have hL_ge2 : 2 ≤ L := by rw [hL_eq]; exact_mod_cast (le_trans hVn_ge2 hfloor_ge_V)
  have hX_ge2 : (2 : ℤ) ≤ X := by exact_mod_cast (by omega : 2 ≤ X)
  have haA_ge2 : 2 ≤ aA := by
    have hLX : 4 ≤ L * X := by nlinarith only [hL_ge2, hX_ge2]
    dsimp [aA]; nlinarith only [hLX, hV_ge2]
  -- Construct h so C = B + (A - 2) * h = pellY aA B
  have hC_mod : pellY aA B ≡ (B : ℤ) [ZMOD (A - 2)] := by
    rw [hA_eq]; exact pellY_modEq_index aA B
  rcases Int.modEq_iff_dvd.mp hC_mod.symm with ⟨h_int, hh_eq⟩
  have hC_ge : (B : ℤ) + (A - 2) * (A + 2) ≤ pellY aA B := by
    have hB3 : 3 ≤ B := by dsimp [B]; omega
    have hstep : pellY aA 3 + ((B - 3 : ℕ) : ℤ) ≤ pellY aA B := by
      have hgen : ∀ d : ℕ, pellY aA 3 + (d : ℤ) ≤ pellY aA (3 + d) := by
        intro d
        induction d with
        | zero => simp
        | succ d ihd =>
          have hlt := (pell_nonneg_and_mono haA_ge2 (3 + d)).2.2
          have hassoc : 3 + (d + 1) = (3 + d) + 1 := by omega
          rw [hassoc]; push_cast; linarith only [ihd, hlt]
      have := hgen (B - 3)
      rwa [Nat.add_sub_cancel' hB3] at this
    have hY3 : pellY aA 3 = A ^ 2 - 1 := by
      simp only [pellY]; rw [hA_eq]; ring
    have hBcast : (B : ℤ) - 3 = ((B - 3 : ℕ) : ℤ) := by omega
    nlinarith only [hstep, hY3, hBcast]
  have hh_ge : A + 2 ≤ h_int := by
    have hA2_pos : 0 < A - 2 := by linarith only [hA_eq, haA_ge2]
    nlinarith only [hh_eq, hC_ge, hA2_pos]
  have hA_ge_b : (b : ℤ) ≤ A := by
    have hL_ge_b : (b : ℤ) ≤ L := by
      have h1 : (b : ℤ) ≤ l := by exact_mod_cast hl_ge_b
      have h2 : (1 : ℤ) ≤ Y := by exact_mod_cast (by omega : 1 ≤ Y)
      dsimp [L]; nlinarith only [h1, h2]
    have hU_ge_b : (b : ℤ) ≤ U := by dsimp [U]; nlinarith only [hL_ge_b, hX_ge2]
    dsimp [A]; nlinarith only [hU_ge_b, hV_ge2]
  set h : ℕ := h_int.toNat
  have hh_cast : (h : ℤ) = h_int := by dsimp [h]; omega
  have hh_ge_b : b ≤ h := by dsimp [h]; omega
  have hC_eq : (B : ℤ) + (A - 2) * h = pellY aA B := by rw [hh_cast]; linarith only [hh_eq]
  -- Construct x, y ≥ b from lemma_4_3_forward
  obtain ⟨x, y, hx_b, hy_b, _, _, hDsq, hFsq, hIsq⟩ :=
    lemma_4_3_forward haA_ge2 (by dsimp [B]; omega) hC_eq b
  -- Construct k so K = X + 1 + k * (U^2 * V - 2) = pellY aK (X + 1)
  set aK : ℤ := 2 * L ^ 2 * X ^ 2 * V
  have hU2V : U ^ 2 * V = 2 * aK := by dsimp [U, aK]; ring
  have hV_le_L : V ≤ L := by rw [hV_eq, hL_eq]; exact_mod_cast hfloor_ge_V
  have hU_ge_2V : 2 * V ≤ U := by dsimp [U]; nlinarith only [hV_le_L, hX_ge2, hV_ge2]
  have hU2V_ge : 4 ≤ U ^ 2 * V := by nlinarith only [hU_ge_2V, hV_ge2]
  have haK_ge2 : 2 ≤ aK := by omega
  have hK_mod : pellY aK (X + 1) ≡ ((X + 1 : ℕ) : ℤ) [ZMOD (U ^ 2 * V - 2)] := by
    rw [hU2V]; exact pellY_modEq_index aK (X + 1)
  rcases Int.modEq_iff_dvd.mp hK_mod.symm with ⟨k_int, hk_eq⟩
  have hV_ge_b : (b : ℤ) ≤ V := by
    have h1 : (b : ℤ) ≤ Y := by exact_mod_cast hYb
    have h2 : (1 : ℤ) ≤ g := by exact_mod_cast hg
    have h3 : (1 : ℤ) ≤ w := by exact_mod_cast (by omega : 1 ≤ w)
    have h4 : (1 : ℤ) ≤ g * w := by nlinarith only [h2, h3]
    dsimp [V]; nlinarith only [h1, h4]
  have hU2V_ge_b : (b : ℤ) ≤ U ^ 2 * V - 2 := by nlinarith only [hU_ge_2V, hV_ge2, hV_ge_b]
  have hk_ge_b_int : (b : ℤ) ≤ k_int := by
    have hX2_nat : 2 ≤ X := by omega
    have hlo := (pellY_bounds haK_ge2 X).1
    rw [← hU2V] at hlo
    set T := U ^ 2 * V - 2
    have hT_pos : 2 ≤ T := by omega
    have hpow_ge : 1 + (X : ℤ) * T + T ^ 2 ≤ (1 + T) ^ X := by
      have hgen : ∀ d : ℕ, 1 + ((d + 2 : ℕ) : ℤ) * T + T ^ 2 ≤ (1 + T) ^ (d + 2) := by
        intro d
        induction d with
        | zero => simp; nlinarith only [hT_pos]
        | succ d ihd =>
          have h1 : (1 + T) ^ (d + 3) = (1 + T) ^ (d + 2) * (1 + T) := pow_succ _ _
          rw [h1]
          have h2 : (1 + ((d + 2 : ℕ) : ℤ) * T + T ^ 2) * (1 + T) ≤ (1 + T) ^ (d + 2) * (1 + T) :=
            mul_le_mul_of_nonneg_right ihd (by omega)
          push_cast at h2 ⊢
          nlinarith only [h2, hT_pos]
      have := hgen (X - 2)
      rwa [Nat.sub_add_cancel hX2_nat] at this
    have h1T : 1 + T = U ^ 2 * V - 1 := by dsimp [T]; ring
    rw [h1T] at hpow_ge
    have hT2_ge : (X : ℤ) + b * T ≤ (X : ℤ) * T + T ^ 2 := by
      nlinarith only [hX_ge2, hT_pos, hU2V_ge_b]
    have hK_ge : (X : ℤ) + 1 + b * T ≤ pellY aK (X + 1) := by linarith only [hlo, hpow_ge, hT2_ge]
    have hk_eq' : pellY aK (X + 1) - ((X : ℤ) + 1) = T * k_int := by
      push_cast at hk_eq; exact hk_eq
    nlinarith only [hk_eq', hK_ge, hT_pos]
  set k : ℕ := k_int.toNat
  have hk_cast : (k : ℤ) = k_int := by dsimp [k]; omega
  have hk_ge_b : b ≤ k := by dsimp [k]; omega
  have hK_eq : (X : ℤ) + 1 + k * (U ^ 2 * V - 2) = pellY aK (X + 1) := by
    rw [hk_cast]; push_cast at hk_eq; linarith only [hk_eq]
  -- Verify divisibility (2 * A - 5) ∣ (3 * W * C - 2 * (W^2 - 1))
  have hdiv : (2 * A - 5) ∣ (3 * ((b : ℤ) * w) * ((B : ℤ) + (A - 2) * h) -
      2 * (((b : ℤ) * w) ^ 2 - 1)) := by
    rw [hC_eq, hA_eq]
    have hbwZ : (b : ℤ) * w = 2 ^ B := by exact_mod_cast hbw
    rw [hbwZ]
    have h45 := lemma_4_5_two aA B (by dsimp [B]; omega)
    have h2A : 2 * (2 * aA) - 5 = 4 * aA - 5 := by ring
    rw [h2A]
    exact Int.modEq_iff_dvd.mp h45.symm
  -- Verify 16 * g^2 * (C - K * L)^2 < K^2
  have hineq : 16 * (g : ℤ) ^ 2 * (((B : ℤ) + (A - 2) * h) -
      ((X : ℤ) + 1 + k * (U ^ 2 * V - 2)) * L) ^ 2 <
      ((X : ℤ) + 1 + k * (U ^ 2 * V - 2)) ^ 2 := by
    rw [hC_eq, hK_eq]
    have hK_pos : (0 : ℚ) < (pellY aK (X + 1) : ℚ) := by
      have : 1 ≤ pellY aK (X + 1) := by have := pellY_ge_index haK_ge2 (X + 1); omega
      exact_mod_cast this
    set rho : ℚ := ((V + 1 : ℚ) ^ (2 * X)) / (V : ℚ) ^ X
    have hV_pos_q : (0 : ℚ) < V := by exact_mod_cast (by omega : 0 < V)
    have hV_ge2_q : (2 : ℚ) ≤ V := by exact_mod_cast hV_ge2
    have hU_ge_2V_q : 2 * (V : ℚ) ≤ U := by exact_mod_cast hU_ge_2V
    have hU_pos_q : (0 : ℚ) < U := by linarith only [hU_ge_2V_q, hV_pos_q]
    have hL_ge2_q : (2 : ℚ) ≤ L := by exact_mod_cast hL_ge2
    have hL_pos_q : (0 : ℚ) < L := by linarith only [hL_ge2_q]
    have hrho_pos : 0 < rho := by dsimp [rho]; positivity
    have hA_q : (A : ℚ) = U * (V + 1) := by dsimp [A]; push_cast; ring
    have hA_ge_4X : 4 * (X : ℚ) ≤ A := by
      have h2q : (8 : ℚ) * (g : ℚ) * (2 : ℚ) ^ (2 * X) ≤ V := by
        rw [hV_eq]; exact_mod_cast hVn_ge
      have h2X : (X : ℚ) ≤ (2 : ℚ) ^ (2 * X) := by
        have : X ≤ 2 ^ (2 * X) := le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
          (Nat.pow_le_pow_right (by norm_num) (by omega))
        exact_mod_cast this
      have hgq : (1 : ℚ) ≤ g := by exact_mod_cast hg
      have hV_ge_8X : 8 * (X : ℚ) ≤ V := by nlinarith only [h2q, h2X, hgq]
      nlinarith only [hA_q, hU_ge_2V_q, hV_ge2_q, hV_ge_8X]
    have hU2V_ge_4X : 4 * (X : ℚ) ≤ (U : ℚ) ^ 2 * V := by
      have h2q : (8 : ℚ) * (g : ℚ) * (2 : ℚ) ^ (2 * X) ≤ V := by
        rw [hV_eq]; exact_mod_cast hVn_ge
      have h2X : (X : ℚ) ≤ (2 : ℚ) ^ (2 * X) := by
        have : X ≤ 2 ^ (2 * X) := le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
          (Nat.pow_le_pow_right (by norm_num) (by omega))
        exact_mod_cast this
      have hgq : (1 : ℚ) ≤ g := by exact_mod_cast hg
      have hV_ge_8X : 8 * (X : ℚ) ≤ V := by nlinarith only [h2q, h2X, hgq]
      nlinarith only [hU_ge_2V_q, hV_ge2_q, hV_ge_8X]
    have hC_lo : ((A - 1 : ℚ) ^ (2 * X)) ≤ (pellY aA B : ℚ) := by
      have := (pellY_bounds haA_ge2 (2 * X)).1
      have h2a : 2 * aA - 1 = A - 1 := by omega
      rw [h2a] at this; exact_mod_cast this
    have hC_hi : (pellY aA B : ℚ) ≤ (A : ℚ) ^ (2 * X) := by
      have := (pellY_bounds haA_ge2 (2 * X)).2
      rw [← hA_eq] at this; exact_mod_cast this
    have hK_lo : ((U ^ 2 * V - 1 : ℚ) ^ X) ≤ (pellY aK (X + 1) : ℚ) := by
      have := (pellY_bounds haK_ge2 X).1
      rw [← hU2V] at this; exact_mod_cast this
    have hK_hi : (pellY aK (X + 1) : ℚ) ≤ ((U ^ 2 * V : ℚ) ^ X) := by
      have := (pellY_bounds haK_ge2 X).2
      rw [← hU2V] at this; exact_mod_cast this
    have hX_ge2_q : (2 : ℚ) ≤ X := by exact_mod_cast hX_ge2
    have hA_ge4_q : (4 : ℚ) ≤ A := by linarith only [hA_ge_4X, hX_ge2_q]
    have hU2V_ge4_q : (4 : ℚ) ≤ (U : ℚ) ^ 2 * V := by exact_mod_cast hU2V_ge
    have hU_ge1_q : (1 : ℚ) ≤ U := by linarith only [hU_ge_2V_q, hV_ge2_q]
    have hV_ge1_q : (1 : ℚ) ≤ V := by linarith only [hV_ge2_q]
    have hrat := pell_ratio_bounds hA_q hU_ge1_q hV_ge1_q hK_pos hA_ge4_q hU2V_ge4_q
      hA_ge_4X hU2V_ge_4X hC_lo hC_hi hK_lo hK_hi
    have hsplit := binom_ratio_split Vn X hVn_pos
    have hfrac_lt := binom_frac_lt (V := Vn) (X := X) hVn_pos
    have hrho_minus_L_nonneg : 0 ≤ rho - L := by
      dsimp [rho]; rw [hV_eq, hL_eq]; push_cast; rw [hsplit]
      have : (0 : ℚ) ≤ (∑ i ∈ Finset.range X, (Nat.choose (2 * X) i : ℚ) * (Vn : ℚ) ^ i) / (Vn : ℚ) ^ X := by
        positivity
      linarith
    have hrho_minus_L_lt : rho - L < 1 / (8 * (g : ℚ)) := by
      have h1 : rho - L < (2 ^ (2 * X) : ℚ) / (Vn : ℚ) := by
        dsimp [rho]; rw [hV_eq, hL_eq]; push_cast; rw [hsplit]; linarith
      have h2 : (2 ^ (2 * X) : ℚ) / (Vn : ℚ) ≤ 1 / (8 * (g : ℚ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (8 * g * 2 ^ (2 * X) : ℚ) ≤ Vn := by exact_mod_cast hVn_ge
        linarith
      linarith only [h1, h2]
    have hrho_le_2L : rho ≤ 2 * (L : ℚ) := by
      have hg1 : (1 : ℚ) ≤ g := by exact_mod_cast hg
      have : 1 / (8 * (g : ℚ)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith only [hg1]
      linarith only [hrho_minus_L_lt, hL_ge2_q, this]
    have hdiff_CK_rho : |(pellY aA B : ℚ) / (pellY aK (X + 1) : ℚ) - rho| ≤ 1 / (8 * (g : ℚ)) := by
      have hbound_q : rho * ((2 * X : ℚ) / (U * V)) ≤ 1 / (8 * (g : ℚ)) := by
        have hUV_eq : (2 * X : ℚ) / ((U : ℚ) * V) = 1 / ((L : ℚ) * V) := by
          have hU_def : (U : ℚ) = 2 * L * X := by dsimp [U]; push_cast; ring
          rw [hU_def]
          have hX_ne : (X : ℚ) ≠ 0 := by exact_mod_cast (by omega : X ≠ 0)
          field_simp [hX_ne]
        rw [hUV_eq]
        have h1 : rho * (1 / ((L : ℚ) * V)) ≤ 2 / V := by
          rw [mul_one_div, div_le_div_iff₀ (mul_pos hL_pos_q hV_pos_q) hV_pos_q]
          nlinarith only [hrho_le_2L, hV_pos_q]
        have h2 : 2 / (V : ℚ) ≤ 1 / (8 * (g : ℚ)) := by
          rw [div_le_div_iff₀ hV_pos_q (by positivity)]
          have h2X : 16 ≤ 2 ^ (2 * X) := by
            calc 16 = 2 ^ 4 := by norm_num
              _ ≤ 2 ^ (2 * X) := Nat.pow_le_pow_right (by norm_num) (by omega)
          have hV_big_nat : 16 * g ≤ Vn := by nlinarith only [hVn_ge, h2X]
          have hV_big : 16 * (g : ℚ) ≤ V := by rw [hV_eq]; exact_mod_cast hV_big_nat
          linarith only [hV_big]
        linarith only [h1, h2]
      exact le_trans hrat.2.2 hbound_q
    have htotal : |(pellY aA B : ℚ) / (pellY aK (X + 1) : ℚ) - L| < 1 / (4 * (g : ℚ)) := by
      have htri : |(pellY aA B : ℚ) / (pellY aK (X + 1) : ℚ) - L| ≤
          |(pellY aA B : ℚ) / (pellY aK (X + 1) : ℚ) - rho| + |rho - L| := by
        have := abs_add_le ((pellY aA B : ℚ) / (pellY aK (X + 1) : ℚ) - rho) (rho - L)
        simpa [sub_add_sub_cancel] using this
      rw [abs_of_nonneg hrho_minus_L_nonneg] at htri
      have hadd : (1 : ℚ) / (8 * g) + 1 / (8 * g) = 1 / (4 * g) := by ring
      linarith only [htri, hdiff_CK_rho, hrho_minus_L_lt, hadd]
    have hsq_q : ((pellY aA B : ℚ) / (pellY aK (X + 1) : ℚ) - L) ^ 2 < (1 / (4 * (g : ℚ))) ^ 2 := by
      have h1 : |((pellY aA B : ℚ) / (pellY aK (X + 1) : ℚ) - L)| ^ 2 < (1 / (4 * (g : ℚ))) ^ 2 :=
        sq_lt_sq' (by linarith [abs_nonneg ((pellY aA B : ℚ) / (pellY aK (X + 1) : ℚ) - L)]) htotal
      simpa [sq_abs] using h1
    have hq_final : (16 : ℚ) * (g : ℚ) ^ 2 * ((pellY aA B : ℚ) - (pellY aK (X + 1) : ℚ) * L) ^ 2 <
        (pellY aK (X + 1) : ℚ) ^ 2 := by
      have hK_ne : (pellY aK (X + 1) : ℚ) ≠ 0 := ne_of_gt hK_pos
      have h1 : ((pellY aA B : ℚ) - (pellY aK (X + 1) : ℚ) * L) ^ 2 / (pellY aK (X + 1) : ℚ) ^ 2 <
          1 / (16 * (g : ℚ) ^ 2) := by
        convert hsq_q using 1
        · field_simp [hK_ne]
        · ring
      rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h1
      linarith only [h1]
    exact_mod_cast hq_final
  refine ⟨h, k, l, w, x, y, hh_ge_b, hk_ge_b, hl_ge_b, hw_ge_b, hx_b, hy_b, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, hdiv, hbw, hineq⟩
  · change IsSquare (lucasD A ((B : ℤ) + (A - 2) * h))
    rwa [← hA_eq] at hDsq
  · change IsSquare (lucasF A ((B : ℤ) + (A - 2) * h) x)
    rwa [← hA_eq] at hFsq
  · change IsSquare (lucasI A B ((B : ℤ) + (A - 2) * h) x y)
    rwa [← hA_eq] at hIsq
  · refine ⟨2 * pellX aK (X + 1), ?_⟩
    have hK4 : (U ^ 4 * V ^ 2 - 4) * ((X : ℤ) + 1 + k * (U ^ 2 * V - 2)) ^ 2 + 4 =
        4 * ((aK ^ 2 - 1) * pellY aK (X + 1) ^ 2 + 1) := by
      rw [hK_eq]
      have : U ^ 4 * V ^ 2 = (U ^ 2 * V) ^ 2 := by ring
      rw [this, hU2V]; ring
    change (U ^ 4 * V ^ 2 - 4) * ((X : ℤ) + 1 + k * (U ^ 2 * V - 2)) ^ 2 + 4 = _
    rw [hK4, ← sq]
    linear_combination -4 * pell_eq aK (X + 1)

/-- Theorem 4.2 (Sun) for `p = 2, P = 2, Q = 1` with positive witnesses. -/
theorem theorem_4_2 {b g X Y h k l w x y : ℕ}
    (hb : 1 ≤ b) (hg : 1 ≤ g) (hXb : 3 * b ≤ X) (hYb : b ≤ Y) (hY256 : 256 ≤ Y)
    (hh : 1 ≤ h) (hk : 1 ≤ k) (hl : 1 ≤ l) (hw : 1 ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hDFI :
      let L : ℤ := (l : ℤ) * Y
      let U : ℤ := 2 * L * X
      let V : ℤ := 4 * g * w * Y
      let A : ℤ := U * (V + 1)
      let B : ℕ := 2 * X + 1
      let C : ℤ := B + (A - 2) * h
      IsSquare (lucasD A C * lucasF A C x * lucasI A B C x y))
    (hKsq :
      let L : ℤ := (l : ℤ) * Y
      let U : ℤ := 2 * L * X
      let V : ℤ := 4 * g * w * Y
      let K : ℤ := X + 1 + k * (U ^ 2 * V - 2)
      IsSquare ((U ^ 4 * V ^ 2 - 4) * K ^ 2 + 4))
    (hdiv :
      let L : ℤ := (l : ℤ) * Y
      let U : ℤ := 2 * L * X
      let V : ℤ := 4 * g * w * Y
      let W : ℤ := b * w
      let A : ℤ := U * (V + 1)
      let B : ℕ := 2 * X + 1
      let C : ℤ := B + (A - 2) * h
      (2 * A - 5) ∣ (3 * W * C - 2 * (W ^ 2 - 1)))
    (hineq :
      let L : ℤ := (l : ℤ) * Y
      let U : ℤ := 2 * L * X
      let V : ℤ := 4 * g * w * Y
      let K : ℤ := X + 1 + k * (U ^ 2 * V - 2)
      let A : ℤ := U * (V + 1)
      let B : ℕ := 2 * X + 1
      let C : ℤ := B + (A - 2) * h
      4 * (C - K * L) ^ 2 < K ^ 2) :
    (∃ e : ℕ, b = 2 ^ e) ∧ Y ∣ Nat.choose (2 * X) X := by
  dsimp only at hDFI hKsq hdiv hineq
  set L : ℤ := (l : ℤ) * Y
  set U : ℤ := 2 * L * X
  set V : ℤ := 4 * g * w * Y
  set W : ℤ := b * w
  set K : ℤ := X + 1 + k * (U ^ 2 * V - 2)
  set A : ℤ := U * (V + 1)
  set B : ℕ := 2 * X + 1
  set C : ℤ := B + (A - 2) * h
  set aA : ℤ := L * X * (V + 1)
  set aK : ℤ := 2 * L ^ 2 * X ^ 2 * V
  have hA_eq : A = 2 * aA := by dsimp [A, aA, U]; ring
  have hU2V_eq : U ^ 2 * V = 2 * aK := by dsimp [U, aK]; ring
  have hX3 : 3 ≤ X := by omega
  have hX3z : (3 : ℤ) ≤ X := by exact_mod_cast hX3
  have hY256z : (256 : ℤ) ≤ Y := by exact_mod_cast hY256
  have hlz : (1 : ℤ) ≤ l := by exact_mod_cast hl
  have hgz : (1 : ℤ) ≤ g := by exact_mod_cast hg
  have hwz : (1 : ℤ) ≤ w := by exact_mod_cast hw
  have hbz : (1 : ℤ) ≤ b := by exact_mod_cast hb
  have hhz : (1 : ℤ) ≤ h := by exact_mod_cast hh
  have hkz : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hL_ge : 256 ≤ L := by dsimp [L]; nlinarith only [hlz, hY256z]
  have hU_ge : 512 * (X : ℤ) ≤ U := by dsimp [U]; nlinarith only [hL_ge, hX3z]
  have hU_ge1536 : 1536 ≤ U := by nlinarith only [hU_ge, hX3z]
  have hgw : (1 : ℤ) ≤ (g : ℤ) * w := by nlinarith only [hgz, hwz]
  have hV_ge : 4 * (Y : ℤ) ≤ V := by dsimp [V]; nlinarith only [hgw, hY256z]
  have hV_ge1024 : 1024 ≤ V := by linarith only [hV_ge, hY256z]
  have haA_ge2 : 2 ≤ aA := by
    have hLX : 768 ≤ L * X := by nlinarith only [hL_ge, hX3z]
    dsimp [aA]; nlinarith only [hLX, hV_ge1024]
  have hU2V_ge : 4 ≤ U ^ 2 * V := by
    have : 4 ≤ U ^ 2 := by nlinarith only [hU_ge1536]
    nlinarith only [this, hV_ge1024]
  have haK_ge2 : 2 ≤ aK := by omega
  have hA_ge4 : 4 ≤ A := by omega
  have hC_ge_B : (B : ℤ) ≤ C := by dsimp [C]; nlinarith only [hA_ge4, hhz]
  -- Step 1: C = pellY aA B by Lemma 4.3
  have hC_eq : C = pellY aA B := by
    apply lemma_4_3_backward haA_ge2 (by dsimp [B]; omega) hC_ge_B hx hy
    simpa [hA_eq] using hDFI
  -- Step 2: K = pellY aK R for some R : ℕ, then prove R = X + 1
  have hK_pos : 1 ≤ K := by dsimp [K]; nlinarith only [hX3z, hkz, hU2V_ge]
  rcases hKsq with ⟨rK, hrK⟩
  have hK4_eq : (U ^ 4 * V ^ 2 - 4) * K ^ 2 + 4 = 4 * ((aK ^ 2 - 1) * K ^ 2 + 1) := by
    have : U ^ 4 * V ^ 2 = (U ^ 2 * V) ^ 2 := by ring
    rw [this, hU2V_eq]; ring
  have hrK_even : 2 ∣ rK := by
    have : 2 ∣ rK * rK := ⟨2 * ((aK ^ 2 - 1) * K ^ 2 + 1), by linarith only [hrK, hK4_eq]⟩
    exact (Int.prime_two.dvd_or_dvd this).elim id id
  rcases hrK_even with ⟨xK, rfl⟩
  have hpe_K : (xK.natAbs : ℤ) ^ 2 - (aK ^ 2 - 1) * K ^ 2 = 1 := by
    have h1 : (xK.natAbs : ℤ) ^ 2 = xK ^ 2 := Int.natAbs_sq xK
    nlinarith only [h1, hrK, hK4_eq]
  obtain ⟨R, _, hKR⟩ := pell_converse haK_ge2 (by positivity) (by omega) hpe_K
  have hR_mod : (R : ℤ) ≡ (X + 1 : ℤ) [ZMOD (U ^ 2 * V - 2)] := by
    have h1 : K ≡ (R : ℤ) [ZMOD (U ^ 2 * V - 2)] := by
      rw [hKR, hU2V_eq]; exact pellY_modEq_index aK R
    have h2 : K ≡ (X + 1 : ℤ) [ZMOD (U ^ 2 * V - 2)] := by
      dsimp [K]; rw [Int.modEq_iff_dvd]; exact ⟨-k, by ring⟩
    exact h1.symm.trans h2
  have hR_eq : R = X + 1 := by
    by_contra hne
    rcases Int.modEq_iff_dvd.mp hR_mod.symm with ⟨r, hr⟩
    have hr_ne : r ≠ 0 := by intro h0; rw [h0, mul_zero] at hr; omega
    have hU2V_big : 3 * (X : ℤ) + 4 < U ^ 2 * V - 2 := by
      have h1 : 512 * (X : ℤ) ≤ U ^ 2 := by nlinarith only [hU_ge, hU_ge1536, hX3z]
      nlinarith only [h1, hV_ge1024, hX3z]
    have hR_big : 3 * X + 1 ≤ R := by
      have : r ≥ 1 ∨ r ≤ -1 := by omega
      rcases this with h1 | h1
      · nlinarith only [hr, hU2V_big, h1]
      · have hpos : 0 ≤ (R : ℤ) := by positivity
        nlinarith only [hr, hU2V_big, h1, hpos]
    have hK_lo : (U ^ 2 * V - 1) ^ (3 * X) ≤ K := by
      rw [hKR]
      have h1 : pellY aK (3 * X + 1) ≤ pellY aK R := (pellY_strictMono haK_ge2).monotone hR_big
      have h2 := (pellY_bounds haK_ge2 (3 * X)).1
      rw [← hU2V_eq] at h2
      linarith only [h1, h2]
    have hC_hi : C ≤ A ^ (2 * X) := by
      rw [hC_eq]
      have := (pellY_bounds haA_ge2 (2 * X)).2
      rwa [← hA_eq] at this
    have h2A2_le : 2 * A ^ 2 ≤ (U ^ 2 * V - 1) ^ 3 := by
      have hUV : 2 * A ≤ U ^ 2 * V - 1 := by
        have h1 : 4 * (V + 1) ≤ U * V := by nlinarith only [hU_ge1536, hV_ge1024]
        have h2 : 2 * A = 2 * U * (V + 1) := by dsimp [A]; ring
        have h3 : 4 * U * (V + 1) ≤ U ^ 2 * V := by nlinarith only [h1, hU_ge1536]
        nlinarith only [h2, h3, hU_ge1536, hV_ge1024]
      have hA_sq : 4 * A ^ 2 ≤ (U ^ 2 * V - 1) ^ 2 := by nlinarith only [hUV, hA_ge4]
      nlinarith only [hA_sq, hU2V_ge]
    have h2C_lt_K : 2 * C < K := by
      have h1 : (2 * A ^ 2) ^ X ≤ ((U ^ 2 * V - 1) ^ 3) ^ X :=
        pow_le_pow_left₀ (by positivity) h2A2_le X
      have h2 : (2 : ℤ) ^ X * A ^ (2 * X) = (2 * A ^ 2) ^ X := by
        rw [mul_pow (2 : ℤ) (A ^ 2) X, ← pow_mul]
      have h3 : ((U ^ 2 * V - 1) ^ 3) ^ X = (U ^ 2 * V - 1) ^ (3 * X) := by
        rw [← pow_mul]
      have h2X_ge : (2 : ℤ) < 2 ^ X := by
        have : 2 < 2 ^ X := by
          calc 2 < 8 := by norm_num
            _ = 2 ^ 3 := by norm_num
            _ ≤ 2 ^ X := Nat.pow_le_pow_right (by norm_num) hX3
        exact_mod_cast this
      have hA2X_pos : (0 : ℤ) < A ^ (2 * X) := by positivity
      nlinarith only [h1, h2, h3, h2X_ge, hA2X_pos, hC_hi, hK_lo]
    have hKL_sub : 2 * (K * L - C) < K := by nlinarith only [hineq, hK_pos]
    nlinarith only [h2C_lt_K, hKL_sub, hK_pos, hL_ge]
  rw [hR_eq] at hKR
  -- Step 3: Bounds on C / K vs rho = (V+1)^(2X) / V^X, then W = 2^B by Lemma 4.6
  set rho : ℚ := ((V + 1 : ℚ) ^ (2 * X)) / (V : ℚ) ^ X
  have hK_pos_q : (0 : ℚ) < K := by exact_mod_cast hK_pos
  have hV_ge1024_q : (1024 : ℚ) ≤ V := by exact_mod_cast hV_ge1024
  have hV_pos_q : (0 : ℚ) < V := by linarith only [hV_ge1024_q]
  have hU_ge1536_q : (1536 : ℚ) ≤ U := by exact_mod_cast hU_ge1536
  have hU_pos_q : (0 : ℚ) < U := by linarith only [hU_ge1536_q]
  have hL_ge_q : (256 : ℚ) ≤ L := by exact_mod_cast hL_ge
  have hL_pos_q : (0 : ℚ) < L := by linarith only [hL_ge_q]
  have hrho_pos : 0 < rho := by dsimp [rho]; positivity
  have hA_q : (A : ℚ) = U * (V + 1) := by dsimp [A]; push_cast; ring
  have hA_ge_4X : 4 * (X : ℚ) ≤ A := by
    have : 4 * (X : ℤ) ≤ A := by dsimp [A]; nlinarith only [hU_ge, hV_ge1024]
    exact_mod_cast this
  have hU2V_ge_4X : 4 * (X : ℚ) ≤ (U : ℚ) ^ 2 * V := by
    have h1 : 512 * (X : ℤ) ≤ U ^ 2 := by nlinarith only [hU_ge, hU_ge1536, hX3z]
    have : 4 * (X : ℤ) ≤ U ^ 2 * V := by nlinarith only [h1, hV_ge1024, hX3z]
    exact_mod_cast this
  have hC_lo : ((A - 1 : ℚ) ^ (2 * X)) ≤ (C : ℚ) := by
    rw [hC_eq]; have := (pellY_bounds haA_ge2 (2 * X)).1
    have h2a : 2 * aA - 1 = A - 1 := by omega
    rw [h2a] at this; exact_mod_cast this
  have hC_hi : (C : ℚ) ≤ (A : ℚ) ^ (2 * X) := by
    rw [hC_eq]; have := (pellY_bounds haA_ge2 (2 * X)).2
    rw [← hA_eq] at this; exact_mod_cast this
  have hK_lo : ((U ^ 2 * V - 1 : ℚ) ^ X) ≤ (K : ℚ) := by
    rw [hKR]; have := (pellY_bounds haK_ge2 X).1
    rw [← hU2V_eq] at this; exact_mod_cast this
  have hK_hi : (K : ℚ) ≤ ((U ^ 2 * V : ℚ) ^ X) := by
    rw [hKR]; have := (pellY_bounds haK_ge2 X).2
    rw [← hU2V_eq] at this; exact_mod_cast this
  have hA_ge4_q : (4 : ℚ) ≤ A := by exact_mod_cast hA_ge4
  have hU2V_ge4_q : (4 : ℚ) ≤ (U : ℚ) ^ 2 * V := by exact_mod_cast hU2V_ge
  have hU_ge1_q : (1 : ℚ) ≤ U := by linarith only [hU_ge1536_q]
  have hV_ge1_q : (1 : ℚ) ≤ V := by linarith only [hV_ge1024_q]
  have hrat := pell_ratio_bounds hA_q hU_ge1_q hV_ge1_q hK_pos_q hA_ge4_q hU2V_ge4_q
    hA_ge_4X hU2V_ge_4X hC_lo hC_hi hK_lo hK_hi
  have h_ratio_lo : rho * (1 - (2 * X : ℚ) / A) ≤ (C : ℚ) / K := hrat.1
  have hCK_ge_half_rho : rho / 2 ≤ (C : ℚ) / K := by
    have hA_pos_q : (0 : ℚ) < A := by exact_mod_cast (by omega : 0 < A)
    have hdiv_le : (2 * X : ℚ) / A ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hA_pos_q (by norm_num)]; linarith only [hA_ge_4X]
    nlinarith only [h_ratio_lo, hdiv_le, hrho_pos]
  have hrho_ge_VX : (V : ℚ) ^ X ≤ rho := by
    dsimp [rho]
    rw [le_div_iff₀ (by positivity)]
    have h1 : (V : ℚ) ^ (2 * X) ≤ (V + 1 : ℚ) ^ (2 * X) :=
      pow_le_pow_left₀ (by positivity) (by linarith) (2 * X)
    have h2 : (V : ℚ) ^ X * (V : ℚ) ^ X = (V : ℚ) ^ (2 * X) := by
      rw [← pow_add, two_mul]
    linarith only [h1, h2]
  have hCK_minus_L : |(C : ℚ) / K - L| < 1 / 2 := by
    have hq : (4 : ℚ) * ((C : ℚ) - K * L) ^ 2 < (K : ℚ) ^ 2 := by exact_mod_cast hineq
    have h1 : ((C : ℚ) / K - L) ^ 2 < (1 / 2 : ℚ) ^ 2 := by
      have hK_ne : (K : ℚ) ≠ 0 := ne_of_gt hK_pos_q
      have : ((C : ℚ) / K - L) ^ 2 = ((C : ℚ) - K * L) ^ 2 / (K : ℚ) ^ 2 := by
        field_simp [hK_ne]
      rw [this, div_lt_iff₀ (by positivity)]
      linarith only [hq]
    have h2 : |(C : ℚ) / K - L| ^ 2 < (1 / 2 : ℚ) ^ 2 := by simpa [sq_abs] using h1
    nlinarith only [h2, abs_nonneg ((C : ℚ) / K - L)]
  have hL_ge_quarter_rho : rho / 4 ≤ (L : ℚ) := by
    have hrho_ge2 : (2 : ℚ) ≤ rho := by
      have h1 : (2 : ℚ) ≤ (V : ℚ) ^ X := by
        calc (2 : ℚ) ≤ V := by linarith only [hV_ge1024_q]
          _ = (V : ℚ) ^ 1 := (pow_one _).symm
          _ ≤ (V : ℚ) ^ X := pow_le_pow_right₀ (by linarith only [hV_ge1024_q]) (by omega)
      linarith only [h1, hrho_ge_VX]
    have : (C : ℚ) / K - 1 / 2 < L := by linarith only [(abs_lt.mp hCK_minus_L).2]
    linarith only [this, hCK_ge_half_rho, hrho_ge2]
  have hA_ge_V_pow : (V / 2 : ℚ) ^ (X + 1) ≤ A := by
    have h1 : (V : ℚ) ^ X / 4 ≤ L := by linarith only [hL_ge_quarter_rho, hrho_ge_VX]
    have h2 : (A : ℚ) = (2 * L * (V + 1)) * X := by dsimp [A, U]; push_cast; ring
    have h3 : (V : ℚ) ^ (X + 1) / 2 ≤ 2 * L * (V + 1) := by
      have hVX : (0 : ℚ) ≤ (V : ℚ) ^ X := by positivity
      have hpow : (V : ℚ) ^ (X + 1) = (V : ℚ) ^ X * V := pow_succ _ _
      nlinarith only [hpow, h1, hV_pos_q, hL_pos_q, hVX]
    have h4 : (V / 2 : ℚ) ^ (X + 1) ≤ (V : ℚ) ^ (X + 1) / 2 := by
      rw [div_pow]
      have h2p : (2 : ℚ) ≤ 2 ^ (X + 1) := by
        have : 2 ≤ 2 ^ (X + 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (X + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact_mod_cast this
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num) h2p
    have hXq : (1 : ℚ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
    have h2LV_nn : (0 : ℚ) ≤ 2 * L * (V + 1) := by positivity
    nlinarith only [h2, h3, h4, hXq, h2LV_nn]
  -- Deduce A ≥ 2^(4B) and A ≥ W^4
  have hA_ge_2_4B : 2 ^ (4 * B) ≤ 2 * aA := by
    rw [← hA_eq]
    have hV2_ge_256 : (256 : ℚ) ≤ V / 2 := by linarith only [hV_ge1024_q]
    have h256_pow : ((2 : ℚ) ^ (4 * B)) ≤ (256 : ℚ) ^ (X + 1) := by
      have h1 : (256 : ℚ) ^ (X + 1) = (2 : ℚ) ^ (8 * (X + 1)) := by
        rw [show (256 : ℚ) = 2 ^ 8 by norm_num, ← pow_mul]
      rw [h1]
      exact pow_le_pow_right₀ (by norm_num) (by dsimp [B]; omega)
    have hpow_le : (256 : ℚ) ^ (X + 1) ≤ (V / 2 : ℚ) ^ (X + 1) :=
      pow_le_pow_left₀ (by positivity) hV2_ge_256 (X + 1)
    have hq : (2 : ℚ) ^ (4 * B) ≤ A := by linarith only [h256_pow, hpow_le, hA_ge_V_pow]
    exact_mod_cast hq
  have hW_pos : 1 ≤ W := by dsimp [W]; nlinarith only [hbz, hwz]
  have hA_ge_W4 : W ^ 4 ≤ 2 * aA := by
    rw [← hA_eq]
    have h2W_le_V : 2 * W ≤ V := by
      have hbw_le : (b : ℤ) * w ≤ (Y : ℤ) * w := by
        have : (b : ℤ) ≤ Y := by exact_mod_cast hYb
        nlinarith only [this, hwz]
      have hgw_le : (Y : ℤ) * w ≤ (g : ℤ) * w * Y := by
        have h1 : (0 : ℤ) ≤ (w : ℤ) * Y := by positivity
        nlinarith only [hgz, h1]
      have hbw_nn : (0 : ℤ) ≤ (b : ℤ) * w := by positivity
      dsimp [W, V]; linarith only [hbw_le, hgw_le, hbw_nn]
    have hW_le_V2 : (W : ℚ) ≤ V / 2 := by
      have : (2 : ℚ) * W ≤ V := by exact_mod_cast h2W_le_V
      linarith only [this]
    have h1 : (W : ℚ) ^ 4 ≤ (W : ℚ) ^ (X + 1) :=
      pow_le_pow_right₀ (by exact_mod_cast hW_pos) (by omega)
    have h2 : (W : ℚ) ^ (X + 1) ≤ (V / 2 : ℚ) ^ (X + 1) :=
      pow_le_pow_left₀ (by positivity) hW_le_V2 (X + 1)
    have hq : (W : ℚ) ^ 4 ≤ A := by linarith only [h1, h2, hA_ge_V_pow]
    exact_mod_cast hq
  have hW_eq : W = 2 ^ B := by
    apply lemma_4_6_two (by dsimp [B]; omega) hW_pos hA_ge_2_4B hA_ge_W4
    rw [← hC_eq]
    have h2A : 4 * aA - 5 = 2 * A - 5 := by rw [hA_eq]; ring
    rw [h2A]
    exact Int.modEq_iff_dvd.mpr (by
      rcases hdiv with ⟨q, hq⟩
      exact ⟨-q, by linarith⟩)
  have hbw_nat : b * w = 2 ^ B := by
    have h1 : ((b * w : ℕ) : ℤ) = ((2 ^ B : ℕ) : ℤ) := by
      push_cast; exact hW_eq
    exact_mod_cast h1
  have hb_pow2 : ∃ e : ℕ, b = 2 ^ e := by
    obtain ⟨e, _, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨w, hbw_nat.symm⟩
    exact ⟨e, he⟩
  -- Step 4: Deduce L = floor(rho), hence Y ∣ choose(2X, X)
  set Vn : ℕ := 4 * g * w * Y
  have hVn_eq : (Vn : ℤ) = V := rfl
  have hVn_pos : 0 < Vn := by dsimp [Vn]; positivity
  have hVn_ge_8 : 8 * 2 ^ (2 * X) ≤ Vn := by
    have h1 : 4 * 2 ^ B = 8 * 2 ^ (2 * X) := by dsimp [B]; rw [pow_succ']; ring
    have h2 : b * w ≤ Y * w := Nat.mul_le_mul_right w hYb
    have h3 : Y * w ≤ g * w * Y := by
      have : 1 * (w * Y) ≤ g * (w * Y) := Nat.mul_le_mul_right (w * Y) hg
      nlinarith only [this]
    have h4 : 4 * (g * w * Y) = Vn := by dsimp [Vn]; ring
    linarith only [hbw_nat, h1, h2, h3, h4]
  have hsplit := binom_ratio_split Vn X hVn_pos
  have hfrac_lt := binom_frac_lt (V := Vn) (X := X) hVn_pos
  set floorRho : ℕ := Nat.choose (2 * X) X +
      Vn * ∑ i ∈ Finset.range X, Nat.choose (2 * X) (X + 1 + i) * Vn ^ i
  have hrho_minus_floor_nn : 0 ≤ rho - (floorRho : ℚ) := by
    dsimp [rho]; rw [← hVn_eq]; push_cast; rw [hsplit]
    have : (0 : ℚ) ≤ (∑ i ∈ Finset.range X, (Nat.choose (2 * X) i : ℚ) * (Vn : ℚ) ^ i) / (Vn : ℚ) ^ X := by
      positivity
    linarith
  have hrho_minus_floor_lt : rho - (floorRho : ℚ) < 1 / 8 := by
    have h1 : rho - (floorRho : ℚ) < (2 ^ (2 * X) : ℚ) / (Vn : ℚ) := by
      dsimp [rho]; rw [← hVn_eq]; push_cast; rw [hsplit]; linarith
    have h2 : (2 ^ (2 * X) : ℚ) / (Vn : ℚ) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (8 * 2 ^ (2 * X) : ℚ) ≤ Vn := by exact_mod_cast hVn_ge_8
      linarith
    linarith only [h1, h2]
  have hCK_minus_rho : |(C : ℚ) / K - rho| < 1 / 4 := by
    have hUV_eq : (2 * X : ℚ) / ((U : ℚ) * V) = 1 / ((L : ℚ) * V) := by
      have hU_def : (U : ℚ) = 2 * L * X := by dsimp [U]; push_cast; ring
      rw [hU_def]
      have hX_ne : (X : ℚ) ≠ 0 := by exact_mod_cast (by omega : X ≠ 0)
      field_simp [hX_ne]
    have hbound : rho * ((2 * X : ℚ) / ((U : ℚ) * V)) < 1 / 4 := by
      rw [hUV_eq]
      have h1 : rho * (1 / ((L : ℚ) * V)) ≤ 4 / V := by
        rw [mul_one_div, div_le_div_iff₀ (mul_pos hL_pos_q hV_pos_q) hV_pos_q]
        nlinarith only [hL_ge_quarter_rho, hV_pos_q]
      have h2 : 4 / (V : ℚ) < 1 / 4 := by
        rw [div_lt_div_iff₀ hV_pos_q (by norm_num)]
        linarith only [hV_ge1024_q]
      linarith only [h1, h2]
    exact lt_of_le_of_lt hrat.2.2 hbound
  have hfloor_eq_L : (floorRho : ℤ) = L := by
    have htri : |((floorRho : ℚ) - (L : ℚ))| < 1 := by
      have h1 := abs_add_le ((floorRho : ℚ) - rho) (rho - (C : ℚ) / K)
      have h2 := abs_add_le ((floorRho : ℚ) - (C : ℚ) / K) ((C : ℚ) / K - (L : ℚ))
      have h3 : |(floorRho : ℚ) - rho| = rho - (floorRho : ℚ) := by
        rw [abs_sub_comm, abs_of_nonneg hrho_minus_floor_nn]
      have h4 : |rho - (C : ℚ) / K| = |(C : ℚ) / K - rho| := abs_sub_comm _ _
      have h5 : (floorRho : ℚ) - rho + (rho - (C : ℚ) / K) = (floorRho : ℚ) - (C : ℚ) / K := by ring
      have h6 : (floorRho : ℚ) - (C : ℚ) / K + ((C : ℚ) / K - (L : ℚ)) = (floorRho : ℚ) - (L : ℚ) := by ring
      rw [h5] at h1; rw [h6] at h2; rw [h3, h4] at h1
      linarith only [h1, h2, hrho_minus_floor_lt, hCK_minus_rho, hCK_minus_L]
    have hlt1 : -1 < (floorRho : ℚ) - (L : ℚ) ∧ (floorRho : ℚ) - (L : ℚ) < 1 := abs_lt.mp htri
    have hZ1 : (-1 : ℤ) < (floorRho : ℤ) - L := by exact_mod_cast hlt1.1
    have hZ2 : (floorRho : ℤ) - L < 1 := by exact_mod_cast hlt1.2
    omega
  have hY_dvd_ch : Y ∣ Nat.choose (2 * X) X := by
    have hY_dvd_floor : Y ∣ floorRho := by
      refine ⟨l, ?_⟩
      have : (floorRho : ℤ) = (l : ℤ) * Y := hfloor_eq_L
      have : floorRho = l * Y := by exact_mod_cast this
      linarith
    have hY_dvd_tail : Y ∣ Vn * ∑ i ∈ Finset.range X, Nat.choose (2 * X) (X + 1 + i) * Vn ^ i :=
      dvd_mul_of_dvd_left ⟨4 * g * w, by dsimp [Vn]; ring⟩ _
    exact (Nat.dvd_add_left hY_dvd_tail).mp hY_dvd_floor
  exact ⟨hb_pow2, hY_dvd_ch⟩

/-! ## Section 3: Base-B encoding of σ(n) and 58-witness degree-≤8 Diophantine definition -/

lemma sum_digits_lt {B T : ℕ} {f : ℕ → ℕ} (hB : 0 < B) (hf : ∀ t < T, f t < B) :
    ∑ t ∈ Finset.range T, f t * B ^ t < B ^ T := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, pow_succ']
    have hlt := ih (fun t ht => hf t (Nat.lt_succ_of_lt ht))
    have htop : f T ≤ B - 1 := Nat.le_sub_one_of_lt (hf T (Nat.lt_succ_self T))
    have h1 : f T * B ^ T ≤ (B - 1) * B ^ T := Nat.mul_le_mul_right _ htop
    have h2 : (B - 1) * B ^ T + B ^ T = B * B ^ T := by
      cases B with
      | zero => omega
      | succ B' => simp [Nat.succ_mul]
    omega

lemma sum_digits_unique {B T : ℕ} {f g : ℕ → ℕ}
    (hf : ∀ t < T, f t < B) (hg : ∀ t < T, g t < B)
    (heq : ∑ t ∈ Finset.range T, f t * B ^ t = ∑ t ∈ Finset.range T, g t * B ^ t) :
    ∀ t < T, f t = g t := by
  induction T generalizing f g with
  | zero => intro t ht; omega
  | succ T ih =>
    have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hf 0 (Nat.zero_lt_succ T))
    have hsplit : ∀ h : ℕ → ℕ, ∑ t ∈ Finset.range (T + 1), h t * B ^ t =
        h 0 + B * ∑ t ∈ Finset.range T, h (t + 1) * B ^ t := by
      intro h
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [pow_zero, mul_one, pow_succ']
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hsplit f, hsplit g] at heq
    have hf0 : f 0 < B := hf 0 (Nat.zero_lt_succ T)
    have hg0 : g 0 < B := hg 0 (Nat.zero_lt_succ T)
    have hmod : f 0 = g 0 := by
      have h1 := congrArg (· % B) heq
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hf0, Nat.mod_eq_of_lt hg0] at h1
      exact h1
    have hrest : ∑ t ∈ Finset.range T, f (t + 1) * B ^ t =
        ∑ t ∈ Finset.range T, g (t + 1) * B ^ t := by
      have h1 : B * ∑ t ∈ Finset.range T, f (t + 1) * B ^ t =
          B * ∑ t ∈ Finset.range T, g (t + 1) * B ^ t := by omega
      exact Nat.eq_of_mul_eq_mul_left hB h1
    have htail := ih (fun t ht => hf (t + 1) (Nat.succ_lt_succ ht))
      (fun t ht => hg (t + 1) (Nat.succ_lt_succ ht)) hrest
    intro t ht
    cases t with
    | zero => exact hmod
    | succ t' => exact htail t' (Nat.lt_of_succ_lt_succ ht)

lemma eq_sum_digits {B T x : ℕ} (hB : 0 < B) (hx : x < B ^ T) :
    x = ∑ t ∈ Finset.range T, ((x / B ^ t) % B) * B ^ t := by
  induction T generalizing x with
  | zero => simp at hx; simp [hx]
  | succ T ih =>
    have hdiv_lt : x / B < B ^ T := by
      rw [Nat.div_lt_iff_lt_mul hB]
      rwa [pow_succ] at hx
    have hrec := ih hdiv_lt
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.div_one, mul_one]
    have htail : ∑ t ∈ Finset.range T, ((x / B ^ (t + 1)) % B) * B ^ (t + 1) =
        B * ∑ t ∈ Finset.range T, (((x / B) / B ^ t) % B) * B ^ t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [pow_succ', ← Nat.div_div_eq_div_mul]; ring
    rw [htail, ← hrec, add_comm]
    exact (Nat.mod_add_div x B).symm

lemma digitBase_of_sum {B T : ℕ} {f : ℕ → ℕ} (hB : 0 < B) (hf : ∀ t < T, f t < B) (t : ℕ) :
    ((∑ i ∈ Finset.range T, f i * B ^ i) / B ^ t) % B = if t < T then f t else 0 := by
  set S := ∑ i ∈ Finset.range T, f i * B ^ i
  have hS_lt : S < B ^ T := sum_digits_lt hB hf
  by_cases ht : t < T
  · rw [if_pos ht]
    have huniq := sum_digits_unique (B := B) (T := T)
      (f := fun i => (S / B ^ i) % B) (g := f)
      (fun i _ => Nat.mod_lt _ hB) hf
      ((eq_sum_digits hB hS_lt).symm)
    exact huniq t ht
  · rw [if_neg ht]
    have hge : B ^ T ≤ B ^ t := Nat.pow_le_pow_right hB (by omega)
    rw [Nat.div_eq_of_lt (lt_of_lt_of_le hS_lt hge), Nat.zero_mod]

lemma bitLe_base_pow2 {L T x : ℕ} {f : ℕ → ℕ} (hL : 0 < L)
    (hx : x < (2 ^ L) ^ T) (hf : ∀ t < T, f t < 2 ^ L) :
    BitLe x (∑ t ∈ Finset.range T, f t * (2 ^ L) ^ t) ↔
      ∀ t < T, BitLe ((x / (2 ^ L) ^ t) % 2 ^ L) (f t) := by
  set B := 2 ^ L
  have hB : 0 < B := Nat.two_pow_pos L
  set S := ∑ t ∈ Finset.range T, f t * B ^ t
  have hS_lt : S < B ^ T := sum_digits_lt hB hf
  -- Any bit j writes uniquely as j = L * t + r with r < L, and bit j of y is bit r of digitBase B y t.
  have hbit : ∀ y : ℕ, ∀ t r : ℕ, r < L →
      (y / 2 ^ (L * t + r)) % 2 = (((y / B ^ t) % B) / 2 ^ r) % 2 := by
    intro y t r hr
    have hpow : 2 ^ (L * t + r) = B ^ t * 2 ^ r := by
      dsimp [B]; rw [pow_add, pow_mul]
    rw [hpow, ← Nat.div_div_eq_div_mul]
    set q := y / B ^ t
    have hq : q = q % B + B * (q / B) := (Nat.mod_add_div q B).symm
    have hd : 2 ^ (r + 1) ∣ B := Nat.pow_dvd_pow 2 hr
    rcases hd with ⟨m, hm⟩
    have hdiv : q / 2 ^ r = (q % B) / 2 ^ r + 2 * (m * (q / B)) := by
      conv_lhs => rw [hq]
      have : q % B + B * (q / B) = q % B + (2 * (m * (q / B))) * 2 ^ r := by
        rw [hm]; ring
      rw [this, Nat.add_mul_div_right _ _ (Nat.two_pow_pos r)]
    rw [hdiv]
    omega
  constructor
  · intro h t ht r
    by_cases hr : r < L
    · have h1 := h (L * t + r)
      rw [hbit x t r hr, hbit S t r hr, digitBase_of_sum hB hf t, if_pos ht] at h1
      exact h1
    · have hge : B ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hlt : (x / B ^ t) % B < 2 ^ r := lt_of_lt_of_le (Nat.mod_lt _ hB) hge
      simp [Nat.div_eq_of_lt hlt]
  · intro h j
    set t := j / L
    set r := j % L
    have hj : j = L * t + r := (Nat.div_add_mod j L).symm
    have hr : r < L := Nat.mod_lt j hL
    rw [hj, hbit x t r hr, hbit S t r hr, digitBase_of_sum hB hf t]
    by_cases ht : t < T
    · rw [if_pos ht]; exact h t ht r
    · rw [if_neg ht]
      have hge : B ^ T ≤ B ^ t := Nat.pow_le_pow_right hB (by omega)
      have hx0 : x / B ^ t = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hx hge)
      simp [hx0]

lemma bitLe_two_pow_sub_one_iff {x k : ℕ} : BitLe x (2 ^ k - 1) ↔ x < 2 ^ k := by
  have hbit_mask : ∀ j, ((2 ^ k - 1) / 2 ^ j) % 2 = if j < k then 1 else 0 := by
    intro j
    by_cases hj : j < k
    · rw [if_pos hj]
      have h1 : 2 ^ k - 1 = (2 ^ (k - j) - 1) * 2 ^ j + (2 ^ j - 1) := by
        have hpos1 : 1 ≤ 2 ^ (k - j) := Nat.one_le_two_pow
        have hpos2 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
        have hmul : 2 ^ (k - j) * 2 ^ j = 2 ^ k := by rw [← pow_add, Nat.sub_add_cancel (le_of_lt hj)]
        zify [Nat.one_le_two_pow, hpos1, hpos2]
        linarith
      rw [h1, mul_comm (2 ^ (k - j) - 1) (2 ^ j), Nat.mul_add_div (Nat.two_pow_pos j),
        Nat.div_eq_of_lt (by have := Nat.one_le_two_pow (n := j); omega), add_zero]
      have hpos : 2 ≤ 2 ^ (k - j) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (k - j) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have heven : 2 ∣ 2 ^ (k - j) := dvd_pow_self 2 (by omega)
      rcases heven with ⟨m, hm⟩
      omega
    · rw [if_neg hj]
      have hge : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hlt : 2 ^ k - 1 < 2 ^ j := by have := Nat.one_le_two_pow (n := k); omega
      simp [Nat.div_eq_of_lt hlt]
  constructor
  · intro h
    by_contra hge
    push Not at hge
    -- Let j be the index of the highest 1-bit of x; since x ≥ 2^k, j ≥ k!
    have hex : ∃ j ≥ k, (x / 2 ^ j) % 2 = 1 := by
      clear h hbit_mask
      induction x using Nat.strong_induction_on generalizing k with
      | h x ih =>
        cases k with
        | zero =>
          rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
          · have hx_pos : 0 < x := by omega
            have hlt : x / 2 < x := Nat.div_lt_self hx_pos (by norm_num)
            have hx2 : 2 ^ 0 ≤ x / 2 := by omega
            obtain ⟨j, _, hj⟩ := ih (x / 2) hlt hx2
            refine ⟨j + 1, by omega, ?_⟩
            rw [pow_succ', ← Nat.div_div_eq_div_mul]; exact hj
          · exact ⟨0, by omega, by simpa using h1⟩
        | succ k' =>
          have hpow : 2 ^ (k' + 1) = 2 * 2 ^ k' := by ring
          have hx_pos : 0 < x := by have := Nat.one_le_two_pow (n := k' + 1); omega
          have hlt : x / 2 < x := Nat.div_lt_self hx_pos (by norm_num)
          have hx2 : 2 ^ k' ≤ x / 2 := by rw [hpow] at hge; omega
          obtain ⟨j, hjk, hj⟩ := ih (x / 2) hlt hx2
          refine ⟨j + 1, by omega, ?_⟩
          rw [pow_succ', ← Nat.div_div_eq_div_mul]; exact hj
    obtain ⟨j, hjk, hj1⟩ := hex
    have hle := h j
    rw [hbit_mask j, if_neg (by omega), hj1] at hle
    omega
  · intro hx j
    rw [hbit_mask j]
    split_ifs with hj
    · omega
    · have hge : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
      simp [Nat.div_eq_of_lt (lt_of_lt_of_le hx hge)]

lemma bitLe_zero_iff {x : ℕ} : BitLe x 0 ↔ x = 0 := by
  have h := bitLe_two_pow_sub_one_iff (x := x) (k := 0)
  simpa using h

lemma bitLe_one_iff {x : ℕ} : BitLe x 1 ↔ x ≤ 1 := by
  have h := bitLe_two_pow_sub_one_iff (x := x) (k := 1)
  simpa [Nat.lt_succ_iff] using h

lemma pow2_sub_one_dvd_iff {L e : ℕ} (hL : 0 < L) :
    (2 ^ L - 1) ∣ (2 ^ e - 1) ↔ L ∣ e := by
  have hgeom : ∀ d : ℕ, (2 ^ L - 1) ∣ (2 ^ (L * d) - 1) := by
    intro d
    refine ⟨∑ i ∈ Finset.range d, (2 ^ L) ^ i, ?_⟩
    have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    have h2 : 1 ≤ (2 ^ L) ^ d := Nat.one_le_pow _ _ (Nat.two_pow_pos L)
    rw [pow_mul]
    zify [h1, h2]
    have := geom_sum_mul ((2 ^ L : ℤ)) d
    linarith
  constructor
  · intro hdvd
    set d := e / L
    set r := e % L
    have he : e = L * d + r := (Nat.div_add_mod e L).symm
    have hr : r < L := Nat.mod_lt e hL
    have hsplit : 2 ^ e - 1 = (2 ^ (L * d) - 1) * 2 ^ r + (2 ^ r - 1) := by
      have h1 : 1 ≤ 2 ^ (L * d) := Nat.one_le_two_pow
      have h2 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      have h3 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
      zify [h1, h2, h3]
      rw [he, pow_add]; ring
    have hd1 : (2 ^ L - 1) ∣ (2 ^ (L * d) - 1) * 2 ^ r := dvd_mul_of_dvd_left (hgeom d) _
    have hd2 : (2 ^ L - 1) ∣ (2 ^ r - 1) := by
      rw [hsplit] at hdvd
      exact (Nat.dvd_add_right hd1).mp hdvd
    have hlt : 2 ^ r - 1 < 2 ^ L - 1 := by
      have : 2 ^ r < 2 ^ L := Nat.pow_lt_pow_right (by norm_num) hr
      have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      omega
    have hr0 : 2 ^ r - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hd2 hlt
    have hr_eq : r = 0 := by
      by_contra hne
      have : 2 ≤ 2 ^ r := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact Nat.dvd_of_mod_eq_zero hr_eq
  · rintro ⟨d, rfl⟩
    exact hgeom d

lemma geom_sum_nat (B d : ℕ) (hB : 1 ≤ B) :
    (B - 1) * ∑ i ∈ Finset.range d, B ^ i + 1 = B ^ d := by
  have h1 : 1 ≤ B ^ d := Nat.one_le_pow _ _ hB
  zify [hB, h1]
  have := geom_sum_mul (B : ℤ) d
  linarith

lemma pow_modEq_linear (B k : ℕ) (hB : 1 ≤ B) :
    ∃ q : ℕ, B ^ k = q * (B - 1) ^ 2 + k * (B - 1) + 1 := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    rcases ih with ⟨q, hq⟩
    refine ⟨q * B + k, ?_⟩
    rw [pow_succ', hq]
    have hB1 : B = (B - 1) + 1 := (Nat.sub_add_cancel hB).symm
    conv_lhs => lhs; rw [hB1]
    zify [hB]
    ring

/-- 10-block `NoCarry` packing equivalence in base `P2 = 2^e2`. -/
lemma noCarry_pack10 {e2 : ℕ}
    {X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 Z0 Z1 Z2 Z3 Z4 Z5 Z6 Z7 Z8 Z9 : ℕ}
    (hX0 : X0 < 2 ^ e2) (hX1 : X1 < 2 ^ e2) (hX2 : X2 < 2 ^ e2) (hX3 : X3 < 2 ^ e2)
    (hX4 : X4 < 2 ^ e2) (hX5 : X5 < 2 ^ e2) (hX6 : X6 < 2 ^ e2) (hX7 : X7 < 2 ^ e2)
    (hX8 : X8 < 2 ^ e2) (hX9 : X9 < 2 ^ e2)
    (hZ0 : Z0 < 2 ^ e2) (hZ1 : Z1 < 2 ^ e2) (hZ2 : Z2 < 2 ^ e2) (hZ3 : Z3 < 2 ^ e2)
    (hZ4 : Z4 < 2 ^ e2) (hZ5 : Z5 < 2 ^ e2) (hZ6 : Z6 < 2 ^ e2) (hZ7 : Z7 < 2 ^ e2)
    (hZ8 : Z8 < 2 ^ e2) (hZ9 : Z9 < 2 ^ e2) :
    let P2 := 2 ^ e2
    let Q4 := P2 ^ 4
    let S0 := X0 + X1 * P2 + X2 * P2 ^ 2 + X3 * P2 ^ 3
    let S1 := X4 + X5 * P2 + X6 * P2 ^ 2 + X7 * P2 ^ 3
    let S2 := X8 + X9 * P2
    let T0 := (P2 - 1 - Z0) + (P2 - 1 - Z1) * P2 + (P2 - 1 - Z2) * P2 ^ 2 + (P2 - 1 - Z3) * P2 ^ 3
    let T1 := (P2 - 1 - Z4) + (P2 - 1 - Z5) * P2 + (P2 - 1 - Z6) * P2 ^ 2 + (P2 - 1 - Z7) * P2 ^ 3
    let T2 := (P2 - 1 - Z8) + (P2 - 1 - Z9) * P2
    NoCarry (S0 + S1 * Q4 + S2 * Q4 ^ 2) (T0 + T1 * Q4 + T2 * Q4 ^ 2) ↔
      BitLe X0 Z0 ∧ BitLe X1 Z1 ∧ BitLe X2 Z2 ∧ BitLe X3 Z3 ∧ BitLe X4 Z4 ∧
      BitLe X5 Z5 ∧ BitLe X6 Z6 ∧ BitLe X7 Z7 ∧ BitLe X8 Z8 ∧ BitLe X9 Z9 := by
  dsimp only
  set P2 := 2 ^ e2
  set Q4 := P2 ^ 4
  have hP2_pos : 1 ≤ P2 := Nat.one_le_two_pow
  have hQ4_eq : Q4 = 2 ^ (4 * e2) := by dsimp [Q4, P2]; rw [← pow_mul, mul_comm]
  have hchunk4 : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : ℕ,
      a0 < P2 → a1 < P2 → a2 < P2 → a3 < P2 →
      b0 < P2 → b1 < P2 → b2 < P2 → b3 < P2 →
      a0 + a1 * P2 + a2 * P2 ^ 2 + a3 * P2 ^ 3 < Q4 ∧
      b0 + b1 * P2 + b2 * P2 ^ 2 + b3 * P2 ^ 3 < Q4 ∧
      (NoCarry (a0 + a1 * P2 + a2 * P2 ^ 2 + a3 * P2 ^ 3)
               (b0 + b1 * P2 + b2 * P2 ^ 2 + b3 * P2 ^ 3) ↔
        NoCarry a0 b0 ∧ NoCarry a1 b1 ∧ NoCarry a2 b2 ∧ NoCarry a3 b3) := by
    intro a0 a1 a2 a3 b0 b1 b2 b3 ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3
    have hlt : ∀ u0 u1 u2 u3 : ℕ, u0 < P2 → u1 < P2 → u2 < P2 → u3 < P2 →
        u0 + u1 * P2 + u2 * P2 ^ 2 + u3 * P2 ^ 3 < Q4 := by
      intro u0 u1 u2 u3 hu0 hu1 hu2 hu3
      have h1 : u0 + u1 * P2 < P2 ^ 2 := by
        have : (u1 + 1) * P2 ≤ P2 * P2 := Nat.mul_le_mul_right P2 hu1
        have hsq : P2 ^ 2 = P2 * P2 := sq P2
        linarith only [hu0, this, hsq]
      have h2 : u0 + u1 * P2 + u2 * P2 ^ 2 < P2 ^ 3 := by
        have : (u2 + 1) * P2 ^ 2 ≤ P2 * P2 ^ 2 := Nat.mul_le_mul_right (P2 ^ 2) hu2
        have hcb : P2 ^ 3 = P2 * P2 ^ 2 := by ring
        linarith only [h1, this, hcb]
      have : (u3 + 1) * P2 ^ 3 ≤ P2 * P2 ^ 3 := Nat.mul_le_mul_right (P2 ^ 3) hu3
      have hq4 : Q4 = P2 * P2 ^ 3 := by dsimp [Q4]; ring
      linarith only [h2, this, hq4]
    refine ⟨hlt a0 a1 a2 a3 ha0 ha1 ha2 ha3, hlt b0 b1 b2 b3 hb0 hb1 hb2 hb3, ?_⟩
    have hre : ∀ u0 u1 u2 u3 : ℕ,
        u0 + u1 * P2 + u2 * P2 ^ 2 + u3 * P2 ^ 3 = u0 + (u1 + (u2 + u3 * P2) * P2) * P2 := by
      intro u0 u1 u2 u3; ring
    rw [hre a0 a1 a2 a3, hre b0 b1 b2 b3]
    rw [noCarry_split_pow2 ha0 hb0, noCarry_split_pow2 ha1 hb1, noCarry_split_pow2 ha2 hb2]
  have hcomp_lt : ∀ z : ℕ, z < P2 → P2 - 1 - z < P2 := fun z hz => by omega
  have hc0 := hchunk4 X0 X1 X2 X3 (P2 - 1 - Z0) (P2 - 1 - Z1) (P2 - 1 - Z2) (P2 - 1 - Z3)
    hX0 hX1 hX2 hX3 (hcomp_lt Z0 hZ0) (hcomp_lt Z1 hZ1) (hcomp_lt Z2 hZ2) (hcomp_lt Z3 hZ3)
  have hc1 := hchunk4 X4 X5 X6 X7 (P2 - 1 - Z4) (P2 - 1 - Z5) (P2 - 1 - Z6) (P2 - 1 - Z7)
    hX4 hX5 hX6 hX7 (hcomp_lt Z4 hZ4) (hcomp_lt Z5 hZ5) (hcomp_lt Z6 hZ6) (hcomp_lt Z7 hZ7)
  set S0 := X0 + X1 * P2 + X2 * P2 ^ 2 + X3 * P2 ^ 3
  set S1 := X4 + X5 * P2 + X6 * P2 ^ 2 + X7 * P2 ^ 3
  set S2 := X8 + X9 * P2
  set T0 := (P2 - 1 - Z0) + (P2 - 1 - Z1) * P2 + (P2 - 1 - Z2) * P2 ^ 2 + (P2 - 1 - Z3) * P2 ^ 3
  set T1 := (P2 - 1 - Z4) + (P2 - 1 - Z5) * P2 + (P2 - 1 - Z6) * P2 ^ 2 + (P2 - 1 - Z7) * P2 ^ 3
  set T2 := (P2 - 1 - Z8) + (P2 - 1 - Z9) * P2
  have hreS : S0 + S1 * Q4 + S2 * Q4 ^ 2 = S0 + (S1 + S2 * Q4) * Q4 := by ring
  have hreT : T0 + T1 * Q4 + T2 * Q4 ^ 2 = T0 + (T1 + T2 * Q4) * Q4 := by ring
  rw [hreS, hreT, hQ4_eq]
  rw [noCarry_split_pow2 (by rw [← hQ4_eq]; exact hc0.1) (by rw [← hQ4_eq]; exact hc0.2.1)]
  rw [noCarry_split_pow2 (by rw [← hQ4_eq]; exact hc1.1) (by rw [← hQ4_eq]; exact hc1.2.1)]
  rw [hc0.2.2, hc1.2.2]
  dsimp [S2, T2]
  rw [noCarry_split_pow2 hX8 (hcomp_lt Z8 hZ8)]
  dsimp only [P2]
  simp only [← bitLe_iff_noCarry_complement hX0 hZ0, ← bitLe_iff_noCarry_complement hX1 hZ1,
    ← bitLe_iff_noCarry_complement hX2 hZ2, ← bitLe_iff_noCarry_complement hX3 hZ3,
    ← bitLe_iff_noCarry_complement hX4 hZ4, ← bitLe_iff_noCarry_complement hX5 hZ5,
    ← bitLe_iff_noCarry_complement hX6 hZ6, ← bitLe_iff_noCarry_complement hX7 hZ7,
    ← bitLe_iff_noCarry_complement hX8 hZ8, ← bitLe_iff_noCarry_complement hX9 hZ9, and_assoc]

/-- Unified digit-recurrence lemma handling both `J` (`init = 0`) and `K0` (`init = 1`). -/
lemma linear_counter_digits {B d init top x : ℕ}
    (hd : 1 ≤ d) (hinit : init ≤ 1) (htop : top < B)
    (hx_lt : x < B ^ d)
    (hdig : ∀ t < d, (x / B ^ t) % B + 1 < B)
    (heq : B * x + ∑ t ∈ Finset.range d, B ^ t = x + top * B ^ d + (1 - init)) :
    (∀ t < d, (x / B ^ t) % B = t + init) ∧ d - 1 + init = top := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hB_pos : 0 < B := lt_of_le_of_lt (Nat.zero_le _) htop
  have hB_ge2 : 2 ≤ B := by
    have := hdig 0 (Nat.zero_lt_succ d'); omega
  set f := fun t => (x / B ^ t) % B
  have hx_eq : x = ∑ t ∈ Finset.range (d' + 1), f t * B ^ t := eq_sum_digits hB_pos hx_lt
  let lhs_d : ℕ → ℕ := fun t => if t = 0 then 1 else if t ≤ d' then f (t - 1) + 1 else f d'
  let rhs_d : ℕ → ℕ := fun t => if t = 0 then f 0 + (1 - init) else if t ≤ d' then f t else top
  have hlhs_lt : ∀ t < d' + 2, lhs_d t < B := by
    intro t ht
    dsimp [lhs_d, f]
    split_ifs with h0 hle
    · omega
    · exact hdig (t - 1) (by omega)
    · have := hdig d' (by omega); omega
  have hrhs_lt : ∀ t < d' + 2, rhs_d t < B := by
    intro t ht
    dsimp [rhs_d, f]
    split_ifs with h0 hle
    · have := hdig 0 (by omega); simp only [pow_zero] at this; omega
    · have := hdig t (by omega); omega
    · exact htop
  have hlhs_eq : B * x + ∑ t ∈ Finset.range (d' + 1), B ^ t =
      ∑ t ∈ Finset.range (d' + 2), lhs_d t * B ^ t := by
    rw [hx_eq, Finset.mul_sum]
    have h1 : ∑ t ∈ Finset.range (d' + 1), B * (f t * B ^ t) =
        ∑ t ∈ Finset.range (d' + 1), f t * B ^ (t + 1) :=
      Finset.sum_congr rfl fun t _ => by rw [pow_succ']; ring
    rw [h1, Finset.sum_range_succ (f := fun t => f t * B ^ (t + 1)),
        Finset.sum_range_succ' (f := fun t => B ^ t), pow_zero]
    rw [Finset.sum_range_succ (f := fun t => lhs_d t * B ^ t),
        Finset.sum_range_succ' (f := fun t => lhs_d t * B ^ t), pow_zero]
    have htop_d : lhs_d (d' + 1) = f d' := by simp [lhs_d]
    have hbot_d : lhs_d 0 = 1 := by simp [lhs_d]
    rw [htop_d, hbot_d, mul_one]
    have hmid : ∑ t ∈ Finset.range d', lhs_d (t + 1) * B ^ (t + 1) =
        (∑ t ∈ Finset.range d', f t * B ^ (t + 1)) + ∑ t ∈ Finset.range d', B ^ (t + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht' : t + 1 ≤ d' := by simp at ht; omega
      simp [lhs_d, ht', add_mul]
    rw [hmid]; ring
  have hrhs_eq : x + top * B ^ (d' + 1) + (1 - init) =
      ∑ t ∈ Finset.range (d' + 2), rhs_d t * B ^ t := by
    rw [hx_eq, Finset.sum_range_succ' (f := fun t => f t * B ^ t), pow_zero, mul_one]
    rw [Finset.sum_range_succ (f := fun t => rhs_d t * B ^ t),
        Finset.sum_range_succ' (f := fun t => rhs_d t * B ^ t), pow_zero]
    have htop_d : rhs_d (d' + 1) = top := by simp [rhs_d]
    have hbot_d : rhs_d 0 = f 0 + (1 - init) := by simp [rhs_d]
    rw [htop_d, hbot_d, mul_one]
    have hmid : ∑ t ∈ Finset.range d', rhs_d (t + 1) * B ^ (t + 1) =
        ∑ t ∈ Finset.range d', f (t + 1) * B ^ (t + 1) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht' : t + 1 ≤ d' := by simp at ht; omega
      simp [rhs_d, ht']
    rw [hmid]; ring
  have huniq := sum_digits_unique hlhs_lt hrhs_lt (by rw [← hlhs_eq, ← hrhs_eq, heq])
  have hf_eq : ∀ t < d' + 1, f t = t + init := by
    intro t ht
    induction t with
    | zero =>
      have h0 := huniq 0 (by omega)
      simp only [lhs_d, rhs_d, ↓reduceIte] at h0
      omega
    | succ t iht =>
      have ht1 := huniq (t + 1) (by omega)
      have hle : t + 1 ≤ d' := by omega
      simp only [lhs_d, rhs_d, Nat.succ_ne_zero, ↓reduceIte, hle, Nat.add_sub_cancel] at ht1
      have := iht (by omega)
      omega
  have htop_eq := huniq (d' + 1) (by omega)
  simp only [lhs_d, rhs_d, Nat.succ_ne_zero, ↓reduceIte, show ¬ (d' + 1 ≤ d') by omega] at htop_eq
  have hfd := hf_eq d' (by omega)
  exact ⟨hf_eq, by omega⟩

lemma sum_range_mul_blocks (m k : ℕ) (f : ℕ → ℕ) :
    ∑ t ∈ Finset.range (m * k), f t =
      ∑ s ∈ Finset.range m, ∑ r ∈ Finset.range k, f (s * k + r) := by
  induction m with
  | zero => simp
  | succ m ihm =>
    have hm : (m + 1) * k = m * k + k := by ring
    rw [hm, Finset.sum_range_add, Finset.sum_range_succ, ihm]

/-- Step 1–2 helper for `divisor_sum_baseB_backward`: recover powers of 2, `d1 = n + 1`, `d2 = n`,
and base-`P1` digits of `K0`. -/
private theorem baseB_recover_dims {n m0 P1 q1 P2 q2 E1 A0 J K0 : ℕ}
    (hn : 0 < n) (hm0 : 1 ≤ m0) (hq1_pos : 1 ≤ q1) (hq2_pos : 1 ≤ q2)
    (hP2_pow2 : ∃ e2 : ℕ, P2 = 2 ^ e2)
    (h1 : P1 = (2 * (n + m0) + 2) * q1)
    (h2 : P2 = P1 * q2)
    (h3 : (2 * (n + m0) + 1) * E1 + 1 = P1)
    (h4 : (P1 - 1) * A0 + 1 = P2)
    (h7 : (2 * (n + m0) + 1) * J + E1 = n * P1 + 1)
    (h8 : (P1 - 1) * K0 + A0 = n * P2)
    (hb0 : BitLe J ((n + m0) * E1))
    (hb1 : BitLe K0 ((n + m0) * A0)) :
    ∃ L e1 e2 : ℕ,
      3 ≤ L ∧ 0 < e1 ∧
      2 * (n + m0) + 2 = 2 ^ L ∧
      P1 = 2 ^ e1 ∧
      P2 = 2 ^ e2 ∧
      P1 = (2 * (n + m0) + 2) ^ (n + 1) ∧
      P2 = P1 ^ n ∧
      n + m0 = 2 ^ (L - 1) - 1 ∧
      E1 = ∑ i ∈ Finset.range (n + 1), (2 * (n + m0) + 2) ^ i ∧
      A0 = ∑ i ∈ Finset.range n, P1 ^ i ∧
      K0 < P1 ^ n ∧
      (∀ s < n, (K0 / P1 ^ s) % P1 = s + 1) := by
  set M := n + m0
  set B := 2 * M + 2
  have hM_gt_n : n < M := by omega
  have hB_ge6 : 6 ≤ B := by omega
  rcases hP2_pow2 with ⟨e2, hP2_eq⟩
  obtain ⟨e1, _, hP1_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨q2, by rw [← hP2_eq, h2]⟩
  obtain ⟨L, _, hB_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨q1, by rw [← hP1_eq, h1]⟩
  have hL_ge3 : 3 ≤ L := by
    by_contra hlt
    have : 2 ^ L ≤ 4 := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega : L ≤ 2)) (by norm_num)
    omega
  have hM_eq : M = 2 ^ (L - 1) - 1 := by
    have : 2 * 2 ^ (L - 1) = 2 ^ L := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    omega
  have hP1_geB : B ≤ P1 := by rw [h1]; exact Nat.le_mul_of_pos_right B hq1_pos
  have hP2_geP1 : P1 ≤ P2 := by rw [h2]; exact Nat.le_mul_of_pos_right P1 hq2_pos
  have hL_dvd_e1 : L ∣ e1 := by
    rw [← pow2_sub_one_dvd_iff (by omega : 0 < L)]
    refine ⟨E1, ?_⟩
    have hB1 : 2 ^ L - 1 = 2 * M + 1 := by rw [← hB_eq]; omega
    rw [hB1, ← hP1_eq]; omega
  rcases hL_dvd_e1 with ⟨d1, he1_eq⟩
  have hP1_pow : P1 = B ^ d1 := by rw [hP1_eq, he1_eq, pow_mul, ← hB_eq]
  have hd1_pos : 1 ≤ d1 := by
    by_contra h0
    have : d1 = 0 := by omega
    rw [this, pow_zero] at hP1_pow
    omega
  have he1_pos : 0 < e1 := by rw [he1_eq]; exact Nat.mul_pos (by omega) hd1_pos
  have he1_dvd_e2 : e1 ∣ e2 := by
    rw [← pow2_sub_one_dvd_iff he1_pos]
    refine ⟨A0, ?_⟩
    rw [← hP1_eq, ← hP2_eq]; omega
  rcases he1_dvd_e2 with ⟨d2, he2_eq⟩
  have hP2_pow : P2 = P1 ^ d2 := by rw [hP2_eq, he2_eq, pow_mul, ← hP1_eq]
  have hd2_pos : 1 ≤ d2 := by
    by_contra h0
    have : d2 = 0 := by omega
    rw [this, pow_zero] at hP2_pow
    omega
  have hB1_eq : B - 1 = 2 * M + 1 := by omega
  have hE1_sum : E1 = ∑ i ∈ Finset.range d1, B ^ i := by
    have hgeom := geom_sum_nat B d1 (by omega)
    have : (B - 1) * E1 = (B - 1) * ∑ i ∈ Finset.range d1, B ^ i := by
      rw [hB1_eq] at hgeom ⊢; omega
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < B - 1) this
  have hA0_sum : A0 = ∑ i ∈ Finset.range d2, P1 ^ i := by
    have hgeom := geom_sum_nat P1 d2 (by omega)
    have : (P1 - 1) * A0 = (P1 - 1) * ∑ i ∈ Finset.range d2, P1 ^ i := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < P1 - 1) this
  -- Step 1: d1 = n + 1 via linear_counter_digits on J
  have hJ_lt : J < B ^ d1 := by
    have hE1_pos : 1 ≤ E1 := by
      rw [hE1_sum]
      calc 1 = B ^ 0 := by simp
        _ ≤ ∑ i ∈ Finset.range d1, B ^ i :=
          Finset.single_le_sum (f := fun i => B ^ i) (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.mpr hd1_pos)
    have hmul : n * B ^ d1 < (B - 1) * B ^ d1 :=
      Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
    have : (B - 1) * J < (B - 1) * B ^ d1 := by rw [hP1_pow] at h7; rw [hB1_eq] at hmul ⊢; omega
    exact Nat.lt_of_mul_lt_mul_left this
  have hd1_eq : d1 = n + 1 := by
    have hME1 : M * E1 = ∑ i ∈ Finset.range d1, M * B ^ i := by rw [hE1_sum, Finset.mul_sum]
    have hJ_dig : ∀ t < d1, (J / B ^ t) % B + 1 < B := by
      rw [hME1, hB_eq] at hb0
      have hb0' := (bitLe_base_pow2 (L := L) (T := d1) (by omega) (by rwa [← hB_eq])
        (fun _ _ => by omega)).mp hb0
      intro t ht
      have hbt := hb0' t ht
      rw [hM_eq, bitLe_two_pow_sub_one_iff] at hbt
      rw [hB_eq]; omega
    have h7' : B * J + ∑ t ∈ Finset.range d1, B ^ t = J + n * B ^ d1 + (1 - 0) := by
      rw [← hE1_sum]; rw [hP1_pow] at h7
      have : (2 * M + 1) * J + J = B * J := by dsimp [B]; ring
      omega
    have hcnt := linear_counter_digits hd1_pos (by omega : 0 ≤ 1) (by omega : n < B) hJ_lt hJ_dig h7'
    omega
  subst hd1_eq
  -- Step 2: d2 = n and K0 = ∑_{s < n} (s + 1) * P1^s via linear_counter_digits on K0
  have hK0_lt : K0 < P1 ^ d2 := by
    have hA0_pos : 1 ≤ A0 := by
      rw [hA0_sum]
      calc 1 = P1 ^ 0 := by simp
        _ ≤ ∑ i ∈ Finset.range d2, P1 ^ i :=
          Finset.single_le_sum (f := fun i => P1 ^ i) (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.mpr hd2_pos)
    have hmul : n * P1 ^ d2 < (P1 - 1) * P1 ^ d2 :=
      Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
    have : (P1 - 1) * K0 < (P1 - 1) * P1 ^ d2 := by rw [hP2_pow] at h8; omega
    exact Nat.lt_of_mul_lt_mul_left this
  have hK0_res : (∀ s < d2, (K0 / P1 ^ s) % P1 = s + 1) ∧ d2 = n := by
    have hMA0 : M * A0 = ∑ i ∈ Finset.range d2, M * P1 ^ i := by rw [hA0_sum, Finset.mul_sum]
    have hK0_dig : ∀ s < d2, (K0 / P1 ^ s) % P1 + 1 < P1 := by
      rw [hMA0, hP1_eq] at hb1
      have hb1' := (bitLe_base_pow2 (L := e1) (T := d2) he1_pos (by rwa [← hP1_eq])
        (fun _ _ => by omega)).mp hb1
      intro s hs
      have hbs := hb1' s hs
      rw [hM_eq, bitLe_two_pow_sub_one_iff] at hbs
      rw [hP1_eq]; omega
    have h8' : P1 * K0 + ∑ s ∈ Finset.range d2, P1 ^ s = K0 + n * P1 ^ d2 + (1 - 1) := by
      rw [← hA0_sum]; rw [hP2_pow] at h8
      have : (P1 - 1) * K0 + K0 = P1 * K0 := by zify [show 1 ≤ P1 by omega]; ring
      omega
    have hcnt := linear_counter_digits hd2_pos (by omega : 1 ≤ 1) (by omega : n < P1) hK0_lt hK0_dig h8'
    exact ⟨hcnt.1, by omega⟩
  obtain ⟨hK0_digs, hd2_eq⟩ := hK0_res
  subst d2
  exact ⟨L, e1, e2, hL_ge3, he1_pos, hB_eq, hP1_eq, hP2_eq, hP1_pow, hP2_pow, hM_eq,
    hE1_sum, hA0_sum, hK0_lt, hK0_digs⟩

/-- Step 4 helper for `divisor_sum_baseB_backward`: recover `c = ∑ d ∈ n.divisors, d` from the
digits of `D` modulo `(P1 - 1)^2`. -/
private theorem baseB_finish_mod {n c m0 P1 D q tau s_tc : ℕ}
    (hn : 0 < n) (hm0 : 1 ≤ m0) (hs_tc_pos : 1 ≤ s_tc)
    (hP1_pow : P1 = (2 * (n + m0) + 2) ^ (n + 1))
    (hD_lt : D < (2 * (n + m0) + 2) ^ (n * (n + 1)))
    (hD_dig : ∀ t < n * (n + 1),
      (D / (2 * (n + m0) + 2) ^ t) % (2 * (n + m0) + 2) ≤ (if t % (n + 1) = n then 1 else 0))
    (hD_char : ∀ s < n,
      (D / (2 * (n + m0) + 2) ^ (s * (n + 1) + n)) % (2 * (n + m0) + 2) =
        if (s + 1) ∣ n then 1 else 0)
    (h15 : (2 * (n + m0) + 2) * D = q * (P1 - 1) ^ 2 + c * (P1 - 1) + tau)
    (h16 : tau + c + s_tc + 1 = P1) :
    c = ∑ d ∈ n.divisors, d := by
  set M := n + m0
  set B := 2 * M + 2
  set T : ℕ := n * (n + 1)
  have hB_ge6 : 6 ≤ B := by omega
  have hB_pos : 0 < B := by omega
  have hsum_blocks : ∀ f : ℕ → ℕ,
      ∑ t ∈ Finset.range T, f t =
        ∑ s ∈ Finset.range n, ∑ r ∈ Finset.range (n + 1), f (s * (n + 1) + r) :=
    sum_range_mul_blocks n (n + 1)
  have hBD_eq : B * D = ∑ s ∈ Finset.range n, (if (s + 1) ∣ n then 1 else 0) * P1 ^ (s + 1) := by
    have hD_sum : D = ∑ t ∈ Finset.range T, ((D / B ^ t) % B) * B ^ t := eq_sum_digits hB_pos hD_lt
    rw [hD_sum, hsum_blocks, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs_lt : s < n := Finset.mem_range.mp hs
    rw [Finset.mul_sum, Finset.sum_range_succ]
    have hrest : ∑ r ∈ Finset.range n,
        B * (((D / B ^ (s * (n + 1) + r)) % B) * B ^ (s * (n + 1) + r)) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      have hr_lt : r < n := Finset.mem_range.mp hr
      have ht_lt : s * (n + 1) + r < T := by
        dsimp [T]
        calc s * (n + 1) + r < (s + 1) * (n + 1) := by ring_nf; omega
          _ ≤ n * (n + 1) := Nat.mul_le_mul_right (n + 1) hs_lt
      have ht_nend : ¬ ((s * (n + 1) + r) % (n + 1) = n) := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
      have hd0 : (D / B ^ (s * (n + 1) + r)) % B = 0 := by
        have := hD_dig _ ht_lt; simp only [ht_nend, ↓reduceIte] at this; omega
      simp [hd0]
    rw [hrest, zero_add, hD_char s hs_lt, hP1_pow, ← pow_mul]
    have hexp : s * (n + 1) + n + 1 = (n + 1) * (s + 1) := by ring
    rw [← hexp, pow_succ']; ring
  have hP1_ge1 : 1 ≤ P1 := by
    rw [hP1_pow]; exact Nat.one_le_pow _ _ hB_pos
  have hBD_mod : ∃ q' : ℕ, B * D = q' * (P1 - 1) ^ 2 +
      (∑ d ∈ n.divisors, d) * (P1 - 1) + (∑ s ∈ Finset.range n, if (s + 1) ∣ n then 1 else 0) := by
    have hstep : ∀ k : ℕ, ∃ qk : ℕ,
        ∑ s ∈ Finset.range k, (if (s + 1) ∣ n then 1 else 0) * P1 ^ (s + 1) =
          qk * (P1 - 1) ^ 2 +
          (∑ s ∈ Finset.range k, if (s + 1) ∣ n then s + 1 else 0) * (P1 - 1) +
          (∑ s ∈ Finset.range k, if (s + 1) ∣ n then 1 else 0) := by
      intro k
      induction k with
      | zero => exact ⟨0, by simp⟩
      | succ k ihk =>
        rcases ihk with ⟨qk, hqk⟩
        obtain ⟨qs, hqs⟩ := pow_modEq_linear P1 (k + 1) hP1_ge1
        by_cases hdvd : (k + 1) ∣ n
        · refine ⟨qk + qs, ?_⟩
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
          simp only [hdvd, ↓reduceIte, one_mul]
          rw [hqk, hqs]; ring
        · refine ⟨qk, ?_⟩
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
          simp only [hdvd, ↓reduceIte, zero_mul, add_zero, hqk]
    obtain ⟨q', hq'⟩ := hstep n
    have hdiv_sum : (∑ s ∈ Finset.range n, if (s + 1) ∣ n then s + 1 else 0) =
        ∑ d ∈ n.divisors, d := by
      have h1' : (∑ d ∈ Finset.range (n + 1), if d ∣ n then d else 0) = ∑ d ∈ n.divisors, d := by
        rw [← Nat.filter_dvd_eq_divisors (Nat.ne_of_gt hn), Finset.sum_filter]
      rw [← h1', Finset.sum_range_succ']
      simp
    rw [hBD_eq, hq', hdiv_sum]
    exact ⟨q', rfl⟩
  rcases hBD_mod with ⟨q', hq'⟩
  set tau' := ∑ s ∈ Finset.range n, if (s + 1) ∣ n then 1 else 0
  set sig := ∑ d ∈ n.divisors, d
  have hP1m1_gt : n ^ 2 + n < P1 - 1 := by
    have hB_pow : B ^ 2 ≤ P1 := by
      rw [hP1_pow]
      exact Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ n + 1)
    have hB_ge : 2 * n + 4 ≤ B := by omega
    have hB2 : (2 * n + 4) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left hB_ge 2
    have hlt : n ^ 2 + n + 1 < P1 := by nlinarith only [hB_pow, hB2]
    omega
  have htau'_lt : tau' < P1 - 1 := by
    have h1' : tau' ≤ ∑ _s ∈ Finset.range n, 1 :=
      Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h1'
    nlinarith only [h1', hP1m1_gt]
  have hsig_lt : sig < P1 - 1 := by
    have hsub : n.divisors ⊆ Finset.range (n + 1) := by
      intro d hd
      rw [Finset.mem_range]
      have := Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd)
      omega
    have h1' : sig ≤ ∑ d ∈ Finset.range (n + 1), n := by
      calc sig ≤ ∑ d ∈ Finset.range (n + 1), d := Finset.sum_le_sum_of_subset hsub
        _ ≤ ∑ _d ∈ Finset.range (n + 1), n := Finset.sum_le_sum fun d hd => by
          rw [Finset.mem_range] at hd; omega
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at h1'
    nlinarith only [h1', hP1m1_gt]
  have htau_lt : tau < P1 - 1 := by omega
  have hc_lt : c < P1 - 1 := by omega
  have hmod_eq : c * (P1 - 1) + tau = sig * (P1 - 1) + tau' := by
    have h1' : (q * (P1 - 1) ^ 2 + (c * (P1 - 1) + tau)) % (P1 - 1) ^ 2 =
        (q' * (P1 - 1) ^ 2 + (sig * (P1 - 1) + tau')) % (P1 - 1) ^ 2 := by
      have heq' : q * (P1 - 1) ^ 2 + (c * (P1 - 1) + tau) =
          q' * (P1 - 1) ^ 2 + (sig * (P1 - 1) + tau') := by linarith only [h15, hq']
      rw [heq']
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right] at h1'
    have hlt1 : c * (P1 - 1) + tau < (P1 - 1) ^ 2 := by
      have : (c + 1) * (P1 - 1) ≤ (P1 - 1) * (P1 - 1) := Nat.mul_le_mul_right _ hc_lt
      have hsq : (P1 - 1) ^ 2 = (P1 - 1) * (P1 - 1) := sq (P1 - 1)
      linarith only [htau_lt, this, hsq]
    have hlt2 : sig * (P1 - 1) + tau' < (P1 - 1) ^ 2 := by
      have : (sig + 1) * (P1 - 1) ≤ (P1 - 1) * (P1 - 1) := Nat.mul_le_mul_right _ hsig_lt
      have hsq : (P1 - 1) ^ 2 = (P1 - 1) * (P1 - 1) := sq (P1 - 1)
      linarith only [htau'_lt, this, hsq]
    rwa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1'
  have hdiv_eq := congrArg (· / (P1 - 1)) hmod_eq
  have hP1m1_pos : 0 < P1 - 1 := by omega
  rw [mul_comm c (P1 - 1), mul_comm sig (P1 - 1),
    Nat.mul_add_div hP1m1_pos, Nat.mul_add_div hP1m1_pos,
    Nat.div_eq_of_lt htau_lt, Nat.div_eq_of_lt htau'_lt, add_zero, add_zero] at hdiv_eq
  exact hdiv_eq

/-- Core combinatorial backward soundness of our base-B divisor-sum system. -/
theorem divisor_sum_baseB_backward {n c : ℕ} (hn : 0 < n)
    {m0 P1 q1 P2 q2 E1 A0 E A J K0 V1 Uend V2 Gamma VGamma Y V3 D VD V4 q tau s_tc : ℕ}
    (hm0 : 1 ≤ m0) (_hP1_pos : 1 ≤ P1) (hq1_pos : 1 ≤ q1) (_hP2_pos : 1 ≤ P2) (hq2_pos : 1 ≤ q2)
    (hs_tc_pos : 1 ≤ s_tc)
    (hP2_pow2 : ∃ e2 : ℕ, P2 = 2 ^ e2)
    (h1 : P1 = (2 * (n + m0) + 2) * q1)
    (h2 : P2 = P1 * q2)
    (h3 : (2 * (n + m0) + 1) * E1 + 1 = P1)
    (h4 : (P1 - 1) * A0 + 1 = P2)
    (h5 : E = E1 * A0)
    (h6 : A = q1 * A0)
    (h7 : (2 * (n + m0) + 1) * J + E1 = n * P1 + 1)
    (h8 : (P1 - 1) * K0 + A0 = n * P2)
    (h9 : V1 + Uend + V2 + E = E1 * K0)
    (h10 : Gamma + VGamma + A = E)
    (h11 : Uend + V2 + (2 * (n + m0) + 2) * Y + (2 * (n + m0) + 2) * A =
           (2 * (n + m0) + 2) * V2 + (2 * (n + m0) + 2) * E)
    (h12 : Y + V3 = E1 * K0)
    (h13 : D + VD = A)
    (h14 : V4 + A = Uend + D)
    (h15 : (2 * (n + m0) + 2) * D = q * (P1 - 1) ^ 2 + c * (P1 - 1) + tau)
    (h16 : tau + c + s_tc + 1 = P1)
    (hb0 : BitLe J ((n + m0) * E1))
    (hb1 : BitLe K0 ((n + m0) * A0))
    (hb2 : BitLe V1 ((n + m0) * E))
    (hb3 : BitLe Gamma (E - A))
    (hb4 : BitLe V2 ((n + m0) * (E - A)))
    (hb5 : BitLe Y ((n + m0) * Gamma))
    (hb6 : BitLe V3 ((n + m0) * (E - Gamma)))
    (hb7 : BitLe D A)
    (hb8 : BitLe Uend ((n + m0) * VD))
    (hb9 : BitLe V4 ((n + m0) * A)) :
    c = ∑ d ∈ n.divisors, d := by
  obtain ⟨L, e1, e2, hL_ge3, _he1_pos, hB_eq, _hP1_eq, _hP2_eq, hP1_pow, hP2_pow, hM_eq,
    hE1_sum, hA0_sum, hK0_lt, hK0_digs⟩ :=
    baseB_recover_dims hn hm0 hq1_pos hq2_pos hP2_pow2 h1 h2 h3 h4 h7 h8 hb0 hb1
  set M := n + m0
  set B := 2 * M + 2
  have hB_ge6 : 6 ≤ B := by omega
  have hB1_eq : B - 1 = 2 * M + 1 := by omega
  -- Step 3: Base-B digit decompositions of E, A, E - A, E1 * K0 over T = n * (n + 1)
  set T : ℕ := n * (n + 1)
  have hP2_B : P2 = B ^ T := by rw [hP2_pow, hP1_pow, ← pow_mul]; dsimp [T]; rw [mul_comm]
  have hB_pos : 0 < B := by omega
  have hE_sum : E = ∑ t ∈ Finset.range T, 1 * B ^ t := by
    have h1' : (B - 1) * E + 1 = P2 := by
      rw [h5, ← mul_assoc]
      have : (B - 1) * E1 = P1 - 1 := by rw [hB1_eq]; omega
      rw [this]; exact h4
    have hgeom := geom_sum_nat B T (by omega)
    have : (B - 1) * E = (B - 1) * ∑ t ∈ Finset.range T, B ^ t := by rw [hP2_B] at h1'; omega
    have hEq := Nat.eq_of_mul_eq_mul_left (by omega : 0 < B - 1) this
    simpa using hEq
  let isEnd : ℕ → Prop := fun t => t % (n + 1) = n
  have : DecidablePred isEnd := fun t => inferInstanceAs (Decidable (t % (n + 1) = n))
  have hq1_eq : q1 = B ^ n := by
    have : B * q1 = B * B ^ n := by rw [← h1, hP1_pow, pow_succ']
    exact Nat.eq_of_mul_eq_mul_left hB_pos this
  have hsum_blocks : ∀ f : ℕ → ℕ,
      ∑ t ∈ Finset.range T, f t =
        ∑ s ∈ Finset.range n, ∑ r ∈ Finset.range (n + 1), f (s * (n + 1) + r) :=
    sum_range_mul_blocks n (n + 1)
  have hA_sum : A = ∑ t ∈ Finset.range T, (if isEnd t then 1 else 0) * B ^ t := by
    rw [h6, hq1_eq, hA0_sum, Finset.mul_sum, hsum_blocks]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_range_succ]
    have hrest : ∑ r ∈ Finset.range n,
        (if isEnd (s * (n + 1) + r) then 1 else 0) * B ^ (s * (n + 1) + r) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      have hr_lt : r < n := Finset.mem_range.mp hr
      have hmod : (s * (n + 1) + r) % (n + 1) = r := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      simp [isEnd, hmod, Nat.ne_of_lt hr_lt]
    rw [hrest, zero_add]
    have hmod_n : (s * (n + 1) + n) % (n + 1) = n := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    simp only [isEnd, hmod_n, ↓reduceIte, one_mul]
    rw [hP1_pow, ← pow_mul, pow_add]; ring
  have hEA_sum : E - A = ∑ t ∈ Finset.range T, (if isEnd t then 0 else 1) * B ^ t := by
    have hadd : (∑ t ∈ Finset.range T, (if isEnd t then 0 else 1) * B ^ t) + A = E := by
      rw [hA_sum, hE_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : isEnd t <;> simp [ht]
    omega
  have hE1K0_sum : E1 * K0 = ∑ t ∈ Finset.range T, (t / (n + 1) + 1) * B ^ t := by
    have hK0_eq : K0 = ∑ s ∈ Finset.range n, (s + 1) * P1 ^ s := by
      have := eq_sum_digits (by omega : 0 < P1) hK0_lt
      rw [this]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [hK0_digs s (Finset.mem_range.mp hs)]
    rw [hK0_eq, hE1_sum, Finset.mul_sum, hsum_blocks]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr_lt : r < n + 1 := Finset.mem_range.mp hr
    have hdiv : (s * (n + 1) + r) / (n + 1) = s := by
      rw [mul_comm s (n + 1), Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr_lt, add_zero]
    rw [hdiv, hP1_pow, ← pow_mul, pow_add]; ring
  have hbit_extract : ∀ (x : ℕ) (f : ℕ → ℕ), x < P2 → (∀ t < T, f t < B) →
      BitLe x (∑ t ∈ Finset.range T, f t * B ^ t) →
      ∀ t < T, BitLe ((x / B ^ t) % B) (f t) := by
    intro x f hx hf hb
    rw [hP2_B, hB_eq] at hx
    rw [hB_eq] at hb
    have hb' := (bitLe_base_pow2 (L := L) (T := T) (by omega) hx
      (fun t ht => by rw [← hB_eq]; exact hf t ht)).mp hb
    intro t ht
    have := hb' t ht
    rwa [← hB_eq] at this
  have hbit_M_mul : ∀ (x : ℕ) (w : ℕ → ℕ), x < P2 → (∀ t < T, w t ≤ 1) →
      BitLe x (M * ∑ t ∈ Finset.range T, w t * B ^ t) →
      ∀ t < T, ((x / B ^ t) % B) ≤ M * w t := by
    intro x w hx hw hb t ht
    rw [Finset.mul_sum] at hb
    have hsum_eq : ∑ i ∈ Finset.range T, M * (w i * B ^ i) =
        ∑ i ∈ Finset.range T, (M * w i) * B ^ i :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [hsum_eq] at hb
    have hlt : ∀ i < T, M * w i < B := fun i hi => by
      have := Nat.mul_le_mul_left M (hw i hi); omega
    have hdig := hbit_extract x (fun i => M * w i) hx hlt hb t ht
    have hw_cases : w t = 0 ∨ w t = 1 := by have := hw t ht; omega
    rcases hw_cases with h0 | h1
    · rw [h0, mul_zero] at hdig ⊢; rw [bitLe_zero_iff] at hdig; omega
    · rw [h1, mul_one] at hdig ⊢; rw [hM_eq, bitLe_two_pow_sub_one_iff] at hdig; omega
  have hE_lt : E < P2 := by
    rw [hE_sum, hP2_B]; exact sum_digits_lt hB_pos (fun _ _ => by omega)
  have hA_le_E : A ≤ E := by omega
  have hA_lt : A < P2 := lt_of_le_of_lt hA_le_E hE_lt
  have hE1K0_lt : E1 * K0 < P2 := by
    rw [hE1K0_sum, hP2_B]
    exact sum_digits_lt hB_pos (fun t ht => by
      have : t / (n + 1) < n := Nat.div_lt_of_lt_mul (by dsimp [T] at ht; linarith)
      omega)
  have hV1_lt : V1 < P2 := by omega
  have hUend_lt : Uend < P2 := by omega
  have hV2_lt : V2 < P2 := by omega
  have hGamma_lt : Gamma < P2 := by omega
  have hY_lt : Y < P2 := by omega
  have hV3_lt : V3 < P2 := by omega
  have hD_lt : D < P2 := by omega
  have hV4_lt : V4 < P2 := by omega
  let d_dig : ℕ → ℕ := fun t => (D / B ^ t) % B
  let uend_dig : ℕ → ℕ := fun t => (Uend / B ^ t) % B
  let v2_dig : ℕ → ℕ := fun t => (V2 / B ^ t) % B
  let v1_dig : ℕ → ℕ := fun t => (V1 / B ^ t) % B
  let g_dig : ℕ → ℕ := fun t => (Gamma / B ^ t) % B
  let y_dig : ℕ → ℕ := fun t => (Y / B ^ t) % B
  let v3_dig : ℕ → ℕ := fun t => (V3 / B ^ t) % B
  let v4_dig : ℕ → ℕ := fun t => (V4 / B ^ t) % B
  have hD_dig : ∀ t < T, d_dig t ≤ (if isEnd t then 1 else 0) := by
    intro t ht
    rw [hA_sum] at hb7
    have := hbit_extract D (fun i => if isEnd i then 1 else 0) hD_lt
      (fun i _ => by split_ifs <;> omega) hb7 t ht
    by_cases hte : isEnd t
    · simp only [hte, ↓reduceIte] at this ⊢; exact bitLe_one_iff.mp this
    · simp only [hte, ↓reduceIte] at this ⊢; dsimp [d_dig]; rw [bitLe_zero_iff.mp this]
  have hVD_sum : VD = ∑ t ∈ Finset.range T, (if isEnd t then 1 - d_dig t else 0) * B ^ t := by
    have hD_eq : D = ∑ t ∈ Finset.range T, d_dig t * B ^ t := eq_sum_digits hB_pos (hP2_B ▸ hD_lt)
    have hadd : D + ∑ t ∈ Finset.range T, (if isEnd t then 1 - d_dig t else 0) * B ^ t = A := by
      rw [hD_eq, hA_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hd := hD_dig t (Finset.mem_range.mp ht)
      by_cases hte : isEnd t
      · simp only [hte, ↓reduceIte] at hd ⊢
        rw [← add_mul, Nat.add_sub_cancel' hd]
      · simp only [hte, ↓reduceIte] at hd ⊢
        have hd0 : d_dig t = 0 := by omega
        simp [hd0]
    omega
  have hUend_dig : ∀ t < T, uend_dig t ≤ M * (if isEnd t then 1 - d_dig t else 0) := by
    rw [hVD_sum] at hb8
    exact hbit_M_mul Uend (fun i => if isEnd i then 1 - d_dig i else 0) hUend_lt
      (fun i _ => by split_ifs <;> omega) hb8
  have hV2_dig : ∀ t < T, v2_dig t ≤ M * (if isEnd t then 0 else 1) := by
    rw [hEA_sum] at hb4
    exact hbit_M_mul V2 (fun i => if isEnd i then 0 else 1) hV2_lt
      (fun i _ => by split_ifs <;> omega) hb4
  have hV1_dig : ∀ t < T, v1_dig t ≤ M := by
    rw [hE_sum] at hb2
    have h := hbit_M_mul V1 (fun _ => 1) hV1_lt (fun _ _ => le_rfl) hb2
    intro t ht; simpa using h t ht
  have hG_dig : ∀ t < T, g_dig t ≤ (if isEnd t then 0 else 1) := by
    intro t ht
    rw [hEA_sum] at hb3
    have := hbit_extract Gamma (fun i => if isEnd i then 0 else 1) hGamma_lt
      (fun i _ => by split_ifs <;> omega) hb3 t ht
    by_cases hte : isEnd t
    · simp only [hte, ↓reduceIte] at this ⊢; dsimp [g_dig]; rw [bitLe_zero_iff.mp this]
    · simp only [hte, ↓reduceIte] at this ⊢; exact bitLe_one_iff.mp this
  have hG_sum : Gamma = ∑ t ∈ Finset.range T, g_dig t * B ^ t :=
    eq_sum_digits hB_pos (hP2_B ▸ hGamma_lt)
  have hEG_sum : E - Gamma = ∑ t ∈ Finset.range T, (1 - g_dig t) * B ^ t := by
    have hadd : Gamma + ∑ t ∈ Finset.range T, (1 - g_dig t) * B ^ t = E := by
      rw [hG_sum, hE_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hg := hG_dig t (Finset.mem_range.mp ht)
      have hg1 : g_dig t ≤ 1 := by split_ifs at hg <;> omega
      rw [← add_mul, Nat.add_sub_cancel' hg1]
    omega
  have hY_dig : ∀ t < T, y_dig t ≤ M * g_dig t := by
    rw [hG_sum] at hb5
    exact hbit_M_mul Y g_dig hY_lt (fun i hi => by have := hG_dig i hi; split_ifs at this <;> omega) hb5
  have hV3_dig : ∀ t < T, v3_dig t ≤ M * (1 - g_dig t) := by
    rw [hEG_sum] at hb6
    exact hbit_M_mul V3 (fun i => 1 - g_dig i) hV3_lt (fun _ _ => by omega) hb6
  have hV4_dig : ∀ t < T, v4_dig t ≤ M * (if isEnd t then 1 else 0) := by
    rw [hA_sum] at hb9
    exact hbit_M_mul V4 (fun i => if isEnd i then 1 else 0) hV4_lt
      (fun i _ => by split_ifs <;> omega) hb9
  have hY_eq_kg : ∀ t < T, y_dig t = (t / (n + 1) + 1) * g_dig t := by
    have hY_sum : Y = ∑ t ∈ Finset.range T, y_dig t * B ^ t := eq_sum_digits hB_pos (hP2_B ▸ hY_lt)
    have hV3_sum : V3 = ∑ t ∈ Finset.range T, v3_dig t * B ^ t := eq_sum_digits hB_pos (hP2_B ▸ hV3_lt)
    have hsum_eq : ∑ t ∈ Finset.range T, (y_dig t + v3_dig t) * B ^ t =
        ∑ t ∈ Finset.range T, (t / (n + 1) + 1) * B ^ t := by
      rw [← hE1K0_sum, ← h12, hY_sum, hV3_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => by ring
    have huniq := sum_digits_unique (B := B) (T := T)
      (f := fun t => y_dig t + v3_dig t) (g := fun t => t / (n + 1) + 1)
      (fun t ht => by
        have hy := hY_dig t ht; have hv := hV3_dig t ht
        have hg := hG_dig t ht; have hg1 : g_dig t ≤ 1 := by split_ifs at hg <;> omega
        have hMsum : M * g_dig t + M * (1 - g_dig t) = M := by
          rw [← mul_add, Nat.add_sub_cancel' hg1, mul_one]
        omega)
      (fun t ht => by
        have : t / (n + 1) < n := Nat.div_lt_of_lt_mul (by dsimp [T] at ht; linarith)
        omega)
      hsum_eq
    intro t ht
    have hsum_t := huniq t ht
    have hy := hY_dig t ht; have hv := hV3_dig t ht
    have hg := hG_dig t ht
    have hgc : g_dig t = 0 ∨ g_dig t = 1 := by split_ifs at hg <;> omega
    rcases hgc with h0 | h1
    · rw [h0, mul_zero] at hy ⊢; omega
    · rw [h1, Nat.sub_self, mul_zero] at hv; rw [h1, mul_one]; omega
  let u_dig : ℕ → ℕ := fun t => uend_dig t + v2_dig t
  have hu_le_M : ∀ t < T, u_dig t ≤ M := by
    intro t ht
    dsimp [u_dig]
    have h1' := hUend_dig t ht; have h2' := hV2_dig t ht
    by_cases hte : isEnd t
    · simp only [hte, ↓reduceIte, mul_zero] at h1' h2'
      have := Nat.mul_le_mul_left M (show 1 - d_dig t ≤ 1 by omega); omega
    · simp only [hte, ↓reduceIte, mul_zero, mul_one] at h1' h2'
      omega
  have hu_lt_k : ∀ t < T, u_dig t < t / (n + 1) + 1 := by
    have hV1_sum : V1 = ∑ t ∈ Finset.range T, v1_dig t * B ^ t := eq_sum_digits hB_pos (hP2_B ▸ hV1_lt)
    have hUend_sum : Uend = ∑ t ∈ Finset.range T, uend_dig t * B ^ t := eq_sum_digits hB_pos (hP2_B ▸ hUend_lt)
    have hV2_sum : V2 = ∑ t ∈ Finset.range T, v2_dig t * B ^ t := eq_sum_digits hB_pos (hP2_B ▸ hV2_lt)
    have hsum_eq : ∑ t ∈ Finset.range T, (v1_dig t + u_dig t + 1) * B ^ t =
        ∑ t ∈ Finset.range T, (t / (n + 1) + 1) * B ^ t := by
      rw [← hE1K0_sum, ← h9, hV1_sum, hUend_sum, hV2_sum, hE_sum]
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => by dsimp [u_dig]; ring
    have huniq := sum_digits_unique (B := B) (T := T)
      (f := fun t => v1_dig t + u_dig t + 1) (g := fun t => t / (n + 1) + 1)
      (fun t ht => by have := hV1_dig t ht; have := hu_le_M t ht; omega)
      (fun t ht => by
        have : t / (n + 1) < n := Nat.div_lt_of_lt_mul (by dsimp [T] at ht; linarith)
        omega)
      hsum_eq
    intro t ht
    have := huniq t ht
    omega
  have hu_trans : u_dig 0 = 0 ∧
      ∀ t, t + 1 < T → u_dig (t + 1) + y_dig t = v2_dig t + (if isEnd t then 0 else 1) := by
    have hUend_sum : Uend = ∑ t ∈ Finset.range T, uend_dig t * B ^ t := eq_sum_digits hB_pos (hP2_B ▸ hUend_lt)
    have hV2_sum : V2 = ∑ t ∈ Finset.range T, v2_dig t * B ^ t := eq_sum_digits hB_pos (hP2_B ▸ hV2_lt)
    have hY_sum : Y = ∑ t ∈ Finset.range T, y_dig t * B ^ t := eq_sum_digits hB_pos (hP2_B ▸ hY_lt)
    have h11' : (Uend + V2) + B * Y = B * V2 + B * (E - A) := by
      have : B * (E - A) + B * A = B * E := by rw [← mul_add, Nat.sub_add_cancel hA_le_E]
      omega
    have hT_pos : 0 < T := by dsimp [T]; positivity
    have hT_end : isEnd (T - 1) := by
      dsimp [isEnd, T]
      have : n * (n + 1) - 1 = (n - 1) * (n + 1) + n := by
        cases n with
        | zero => omega
        | succ n' =>
          have h1' : (n' + 1) * (n' + 1 + 1) = n' * (n' + 1 + 1) + (n' + 1) + 1 := by ring
          have hsub : n' + 1 - 1 = n' := by omega
          rw [hsub]; omega
      rw [this, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hy_last : y_dig (T - 1) = 0 := by
      have hg := hG_dig (T - 1) (by omega)
      simp only [hT_end, ↓reduceIte] at hg
      have hy := hY_dig (T - 1) (by omega)
      rw [Nat.eq_zero_of_le_zero hg, mul_zero] at hy; omega
    have hv2_last : v2_dig (T - 1) = 0 := by
      have hv := hV2_dig (T - 1) (by omega)
      simp only [hT_end, ↓reduceIte, mul_zero] at hv; omega
    let fL : ℕ → ℕ := fun t => if t = 0 then u_dig 0 else u_dig t + y_dig (t - 1)
    let fR : ℕ → ℕ := fun t => if t = 0 then 0 else v2_dig (t - 1) + (if isEnd (t - 1) then 0 else 1)
    have hfL_lt : ∀ t < T, fL t < B := by
      intro t ht
      dsimp [fL]
      split_ifs with h0
      · have := hu_le_M 0 hT_pos; omega
      · have h1' := hu_le_M t ht
        have h2' := hY_dig (t - 1) (by omega)
        have hg := hG_dig (t - 1) (by omega)
        have hg1 : g_dig (t - 1) ≤ 1 := by split_ifs at hg <;> omega
        have := Nat.mul_le_mul_left M hg1; omega
    have hfR_lt : ∀ t < T, fR t < B := by
      intro t ht
      by_cases h0 : t = 0
      · simp [fR, h0]; omega
      · simp only [fR, if_neg h0]
        have h2' := hV2_dig (t - 1) (by omega)
        by_cases hte : isEnd (t - 1) <;> simp only [hte, ↓reduceIte, mul_zero, mul_one] at h2' ⊢ <;> omega
    obtain ⟨T', hT_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
    have hT' : T - 1 = T' := by omega
    have hy_last' : y_dig T' = 0 := by rw [← hT']; exact hy_last
    have hv2_last' : v2_dig T' = 0 := by rw [← hT']; exact hv2_last
    have hT_end' : isEnd T' := by rw [← hT']; exact hT_end
    have hL_sum : (Uend + V2) + B * Y = ∑ t ∈ Finset.range T, fL t * B ^ t := by
      rw [hUend_sum, hV2_sum, hY_sum, Finset.mul_sum, hT_eq]
      rw [Finset.sum_range_succ (f := fun t => B * (y_dig t * B ^ t))]
      rw [hy_last']; simp only [zero_mul, mul_zero, add_zero]
      rw [Finset.sum_range_succ' (f := fun t => uend_dig t * B ^ t),
          Finset.sum_range_succ' (f := fun t => v2_dig t * B ^ t),
          Finset.sum_range_succ' (f := fun t => fL t * B ^ t)]
      simp only [pow_zero, mul_one, fL, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel]
      have hmid : ∑ t ∈ Finset.range T', (u_dig (t + 1) + y_dig t) * B ^ (t + 1) =
          (∑ t ∈ Finset.range T', uend_dig (t + 1) * B ^ (t + 1)) +
          (∑ t ∈ Finset.range T', v2_dig (t + 1) * B ^ (t + 1)) +
          ∑ t ∈ Finset.range T', B * (y_dig t * B ^ t) := by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        dsimp [u_dig]; rw [pow_succ']; ring
      rw [hmid]; dsimp [u_dig]; ring
    have hR_sum : B * V2 + B * (E - A) = ∑ t ∈ Finset.range T, fR t * B ^ t := by
      rw [hV2_sum, hEA_sum, Finset.mul_sum, Finset.mul_sum, hT_eq]
      rw [Finset.sum_range_succ (f := fun t => B * (v2_dig t * B ^ t)),
          Finset.sum_range_succ (f := fun t => B * ((if isEnd t then 0 else 1) * B ^ t))]
      rw [hv2_last', if_pos hT_end']; simp only [zero_mul, mul_zero, add_zero]
      rw [Finset.sum_range_succ' (f := fun t => fR t * B ^ t)]
      simp only [pow_zero, fR, ↓reduceIte, zero_mul, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [pow_succ']; ring
    have huniq := sum_digits_unique hfL_lt hfR_lt (by rw [← hL_sum, ← hR_sum, h11'])
    constructor
    · have h0 := huniq 0 hT_pos
      simpa [fL, fR] using h0
    · intro t ht
      have ht1 := huniq (t + 1) ht
      simpa [fL, fR] using ht1
  have hu_mod : ∀ s < n, ∀ r ≤ n, u_dig (s * (n + 1) + r) = r % (s + 1) := by
    intro s hs r hr
    induction r with
    | zero =>
      simp only [add_zero, Nat.zero_mod]
      cases s with
      | zero => simpa using hu_trans.1
      | succ s' =>
        set t0 := s' * (n + 1) + n
        have ht0_succ : t0 + 1 = (s' + 1) * (n + 1) := by dsimp [t0]; ring
        have ht0_lt : t0 + 1 < T := by
          rw [ht0_succ]; dsimp [T]
          exact Nat.mul_lt_mul_of_pos_right hs (by omega)
        have ht0_end : isEnd t0 := by
          dsimp [isEnd, t0]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have hg0 : g_dig t0 = 0 := by
          have := hG_dig t0 (by omega); simp only [ht0_end, ↓reduceIte] at this; omega
        have hy0 : y_dig t0 = 0 := by
          have := hY_dig t0 (by omega); rw [hg0, mul_zero] at this; omega
        have hv20 : v2_dig t0 = 0 := by
          have := hV2_dig t0 (by omega); simp only [ht0_end, ↓reduceIte, mul_zero] at this; omega
        have htr := hu_trans.2 t0 ht0_lt
        rw [ht0_succ, hy0, hv20, if_pos ht0_end] at htr
        omega
    | succ r ihr =>
      set t := s * (n + 1) + r
      have ht_lt : t + 1 < T := by
        dsimp [t, T]
        calc s * (n + 1) + r + 1 ≤ s * (n + 1) + n := by omega
          _ < (s + 1) * (n + 1) := by ring_nf; omega
          _ ≤ n * (n + 1) := Nat.mul_le_mul_right (n + 1) hs
      have ht_nend : ¬ isEnd t := by
        dsimp [isEnd, t]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
      have hdiv : t / (n + 1) = s := by
        dsimp [t]; rw [mul_comm s (n + 1), Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
      have hdiv1 : (t + 1) / (n + 1) = s := by
        have h1' : t + 1 = s * (n + 1) + (r + 1) := by dsimp [t]; omega
        rw [h1', mul_comm s (n + 1), Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
      have huend0 : uend_dig t = 0 := by
        have := hUend_dig t (by omega); simp only [ht_nend, ↓reduceIte, mul_zero] at this; omega
      have hv2_eq : v2_dig t = u_dig t := by dsimp [u_dig]; omega
      have htr := hu_trans.2 t ht_lt
      rw [if_neg ht_nend, hv2_eq, hY_eq_kg t (by omega), hdiv] at htr
      have hu_cur : u_dig t = r % (s + 1) := ihr (by omega)
      have hu_next_lt : u_dig (t + 1) < s + 1 := by
        have := hu_lt_k (t + 1) ht_lt; rwa [hdiv1] at this
      have hg_le : g_dig t ≤ 1 := by
        have := hG_dig t (by omega); simp only [ht_nend, ↓reduceIte] at this; exact this
      have hstep_mod : (r + 1) % (s + 1) = if r % (s + 1) + 1 < s + 1 then r % (s + 1) + 1 else 0 := by
        have hrm : r % (s + 1) < s + 1 := Nat.mod_lt r (by omega)
        have hq : r + 1 = (s + 1) * (r / (s + 1)) + (r % (s + 1) + 1) := by
          have := Nat.div_add_mod r (s + 1); linarith only [this]
        split_ifs with hlt
        · rw [hq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
        · have heq : r % (s + 1) + 1 = s + 1 := by omega
          rw [hq, heq, show (s + 1) * (r / (s + 1)) + (s + 1) = (s + 1) * (r / (s + 1) + 1) by ring,
            Nat.mul_mod_right]
      have h_eq_idx : s * (n + 1) + (r + 1) = t + 1 := by dsimp [t]; omega
      rw [h_eq_idx, hstep_mod]
      have hg_cases : g_dig t = 0 ∨ g_dig t = 1 := by omega
      split_ifs with hlt
      · rcases hg_cases with h0 | h1
        · rw [h0, mul_zero, hu_cur] at htr; omega
        · rw [h1, mul_one, hu_cur] at htr; omega
      · have heq : r % (s + 1) + 1 = s + 1 := by have := Nat.mod_lt r (by omega : 0 < s + 1); omega
        rcases hg_cases with h0 | h1
        · rw [h0, mul_zero, hu_cur] at htr; omega
        · rw [h1, mul_one, hu_cur] at htr; omega
  have hD_char : ∀ s < n, d_dig (s * (n + 1) + n) = if (s + 1) ∣ n then 1 else 0 := by
    have hV4_sum : V4 = ∑ t ∈ Finset.range T, v4_dig t * B ^ t := eq_sum_digits hB_pos (hP2_B ▸ hV4_lt)
    have hUend_sum : Uend = ∑ t ∈ Finset.range T, uend_dig t * B ^ t := eq_sum_digits hB_pos (hP2_B ▸ hUend_lt)
    have hD_sum : D = ∑ t ∈ Finset.range T, d_dig t * B ^ t := eq_sum_digits hB_pos (hP2_B ▸ hD_lt)
    have hsum_eq : ∑ t ∈ Finset.range T, (v4_dig t + (if isEnd t then 1 else 0)) * B ^ t =
        ∑ t ∈ Finset.range T, (uend_dig t + d_dig t) * B ^ t := by
      have hL : ∑ t ∈ Finset.range T, (v4_dig t + (if isEnd t then 1 else 0)) * B ^ t = V4 + A := by
        rw [hV4_sum, hA_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => by ring
      have hR : ∑ t ∈ Finset.range T, (uend_dig t + d_dig t) * B ^ t = Uend + D := by
        rw [hUend_sum, hD_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => by ring
      rw [hL, hR, h14]
    have huniq := sum_digits_unique (B := B) (T := T)
      (f := fun t => v4_dig t + (if isEnd t then 1 else 0))
      (g := fun t => uend_dig t + d_dig t)
      (fun t ht => by
        have hv := hV4_dig t ht
        have hMB : M + 1 < B := by dsimp [B]; omega
        by_cases hte : isEnd t
        · simp only [hte, ↓reduceIte, mul_one] at hv ⊢; linarith only [hv, hMB]
        · simp only [hte, ↓reduceIte, mul_zero] at hv ⊢; linarith only [hv, hB_pos])
      (fun t ht => by
        have hu := hUend_dig t ht; have hd := hD_dig t ht
        have hMB : M + 1 < B := by dsimp [B]; omega
        by_cases hte : isEnd t
        · simp only [hte, ↓reduceIte] at hu hd
          have h1' : M * (1 - d_dig t) ≤ M := by
            calc M * (1 - d_dig t) ≤ M * 1 := Nat.mul_le_mul_left M (by omega)
              _ = M := mul_one M
          linarith only [hu, hd, h1', hMB]
        · simp only [hte, ↓reduceIte, mul_zero] at hu hd; linarith only [hu, hd, hB_pos])
      hsum_eq
    intro s hs
    set t := s * (n + 1) + n
    have ht_lt : t < T := by
      dsimp [t, T]
      calc s * (n + 1) + n < (s + 1) * (n + 1) := by ring_nf; omega
        _ ≤ n * (n + 1) := Nat.mul_le_mul_right (n + 1) hs
    have ht_end : isEnd t := by
      dsimp [isEnd, t]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hv2_0 : v2_dig t = 0 := by
      have := hV2_dig t ht_lt; simp only [ht_end, ↓reduceIte, mul_zero] at this; omega
    have huend_eq : uend_dig t = n % (s + 1) := by
      have h1' : uend_dig t + v2_dig t = n % (s + 1) := hu_mod s hs n le_rfl
      linarith only [h1', hv2_0]
    have hd_le1 : d_dig t ≤ 1 := by
      have := hD_dig t ht_lt; simpa [ht_end] using this
    have huend_zero_if : d_dig t = 1 → uend_dig t = 0 := by
      intro hd1
      have := hUend_dig t ht_lt
      simp only [ht_end, ↓reduceIte, hd1, Nat.sub_self, mul_zero] at this
      omega
    have hge1 : 1 ≤ uend_dig t + d_dig t := by
      have := huniq t ht_lt; simp only [ht_end, ↓reduceIte] at this; omega
    split_ifs with hdvd
    · have hmod0 : n % (s + 1) = 0 := Nat.mod_eq_zero_of_dvd hdvd
      omega
    · have hmod_pos : 0 < n % (s + 1) := Nat.pos_of_ne_zero (fun h0 => hdvd (Nat.dvd_of_mod_eq_zero h0))
      by_contra hne
      have hd1 : d_dig t = 1 := by omega
      have := huend_zero_if hd1
      omega
  exact baseB_finish_mod hn hm0 hs_tc_pos hP1_pow (hP2_B ▸ hD_lt)
    (fun t ht => by by_cases h : t % (n + 1) = n <;> simpa [isEnd, h] using hD_dig t ht)
    hD_char h15 h16

/-- Forward construction of base-B witnesses when `c = ∑ d ∈ n.divisors, d`. -/
theorem divisor_sum_baseB_forward {n c : ℕ} (hn : 0 < n) (hc : c = ∑ d ∈ n.divisors, d) :
    ∃ (m0 P1 q1 P2 q2 E1 A0 E A J K0 V1 Uend V2 Gamma VGamma Y V3 D VD V4 q tau s_tc e2 : ℕ),
      1 ≤ m0 ∧ 1 ≤ P1 ∧ 1 ≤ q1 ∧ 1 ≤ P2 ∧ 1 ≤ q2 ∧ 1 ≤ E1 ∧ 1 ≤ A0 ∧ 1 ≤ E ∧ 1 ≤ A ∧
      1 ≤ J ∧ 1 ≤ K0 ∧ 1 ≤ D ∧ 1 ≤ tau ∧ 1 ≤ s_tc ∧ P2 = 2 ^ e2 ∧
      P1 = (2 * (n + m0) + 2) * q1 ∧
      P2 = P1 * q2 ∧
      (2 * (n + m0) + 1) * E1 + 1 = P1 ∧
      (P1 - 1) * A0 + 1 = P2 ∧
      E = E1 * A0 ∧
      A = q1 * A0 ∧
      (2 * (n + m0) + 1) * J + E1 = n * P1 + 1 ∧
      (P1 - 1) * K0 + A0 = n * P2 ∧
      V1 + Uend + V2 + E = E1 * K0 ∧
      Gamma + VGamma + A = E ∧
      Uend + V2 + (2 * (n + m0) + 2) * Y + (2 * (n + m0) + 2) * A =
        (2 * (n + m0) + 2) * V2 + (2 * (n + m0) + 2) * E ∧
      Y + V3 = E1 * K0 ∧
      D + VD = A ∧
      V4 + A = Uend + D ∧
      (2 * (n + m0) + 2) * D = q * (P1 - 1) ^ 2 + c * (P1 - 1) + tau ∧
      tau + c + s_tc + 1 = P1 ∧
      BitLe J ((n + m0) * E1) ∧
      BitLe K0 ((n + m0) * A0) ∧
      BitLe V1 ((n + m0) * E) ∧
      BitLe Gamma (E - A) ∧
      BitLe V2 ((n + m0) * (E - A)) ∧
      BitLe Y ((n + m0) * Gamma) ∧
      BitLe V3 ((n + m0) * (E - Gamma)) ∧
      BitLe D A ∧
      BitLe Uend ((n + m0) * VD) ∧
      BitLe V4 ((n + m0) * A) := by
  set L : ℕ := n + 3
  have hL_ge3 : 3 ≤ L := by omega
  set B : ℕ := 2 ^ L
  have hM_gt : n + 1 ≤ 2 ^ (L - 1) - 1 := by
    have h1 : n + 2 < 2 ^ (n + 2) := Nat.lt_two_pow_self
    have h2 : L - 1 = n + 2 := by omega
    rw [h2]; omega
  set M : ℕ := 2 ^ (L - 1) - 1
  set m0 : ℕ := M - n
  have hm0_pos : 1 ≤ m0 := by dsimp [m0]; omega
  have hM_eq : n + m0 = M := by dsimp [m0]; omega
  have hB_eq : B = 2 * M + 2 := by
    have h1 : 2 * 2 ^ (L - 1) = 2 ^ L := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have h2 : 1 ≤ 2 ^ (L - 1) := Nat.one_le_two_pow
    dsimp [B, M]; omega
  have hB_pos : 0 < B := Nat.two_pow_pos L
  set T : ℕ := n * (n + 1)
  set P1 : ℕ := B ^ (n + 1)
  set q1 : ℕ := B ^ n
  set P2 : ℕ := P1 ^ n
  set q2 : ℕ := P1 ^ (n - 1)
  set e2 : ℕ := L * T
  have hP2_pow2 : P2 = 2 ^ e2 := by
    dsimp [P2, P1, B, e2, T]; rw [← pow_mul, ← pow_mul]; congr 1; ring
  have hP2_B : P2 = B ^ T := by dsimp [P2, P1, T]; rw [← pow_mul]; congr 1; ring
  have h1 : P1 = B * q1 := by dsimp [P1, q1]; rw [pow_succ']
  have h2 : P2 = P1 * q2 := by
    dsimp [P2, q2]; conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  set E1 : ℕ := ∑ i ∈ Finset.range (n + 1), B ^ i
  set A0 : ℕ := ∑ i ∈ Finset.range n, P1 ^ i
  set E : ℕ := E1 * A0
  set A : ℕ := q1 * A0
  have h3 : (B - 1) * E1 + 1 = P1 := geom_sum_nat B (n + 1) (by omega)
  have h4 : (P1 - 1) * A0 + 1 = P2 := geom_sum_nat P1 n (Nat.one_le_pow _ _ hB_pos)
  set J : ℕ := ∑ j ∈ Finset.range (n + 1), j * B ^ j
  set K0 : ℕ := ∑ s ∈ Finset.range n, (s + 1) * P1 ^ s
  have h7 : (B - 1) * J + E1 = n * P1 + 1 := by
    have hBJ : B * J + E1 = J + n * P1 + 1 := by
      dsimp [J, E1, P1]
      have hmul : B * ∑ j ∈ Finset.range (n + 1), j * B ^ j =
          ∑ j ∈ Finset.range (n + 1), j * B ^ (j + 1) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']; ring
      rw [hmul, Finset.sum_range_succ (f := fun j => j * B ^ (j + 1)),
          Finset.sum_range_succ' (f := fun j => B ^ j),
          Finset.sum_range_succ' (f := fun j => j * B ^ j)]
      simp only [pow_zero, zero_mul, add_zero]
      have hmid : (∑ j ∈ Finset.range n, j * B ^ (j + 1)) + ∑ j ∈ Finset.range n, B ^ (j + 1) =
          ∑ j ∈ Finset.range n, (j + 1) * B ^ (j + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      linarith
    have : (B - 1) * J + J = B * J := by zify [hB_pos]; ring
    omega
  have h8 : (P1 - 1) * K0 + A0 = n * P2 := by
    have hPK : P1 * K0 + A0 = K0 + n * P2 := by
      have hK0_def : K0 = ∑ s ∈ Finset.range n, (s + 1) * P1 ^ s := rfl
      have hA0_def : A0 = ∑ s ∈ Finset.range n, P1 ^ s := rfl
      have hP2_def : P2 = P1 ^ n := rfl
      rw [hK0_def, hA0_def, hP2_def]
      have hmul : P1 * ∑ s ∈ Finset.range n, (s + 1) * P1 ^ s =
          ∑ s ∈ Finset.range n, (s + 1) * P1 ^ (s + 1) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by rw [pow_succ']; ring
      rw [hmul]
      obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [hn', Nat.succ_eq_add_one]
      rw [Finset.sum_range_succ (f := fun s => (s + 1) * P1 ^ (s + 1)),
          Finset.sum_range_succ' (f := fun s => P1 ^ s),
          Finset.sum_range_succ' (f := fun s => (s + 1) * P1 ^ s)]
      simp only [pow_zero, zero_add, one_mul]
      have hmid : (∑ s ∈ Finset.range n', (s + 1) * P1 ^ (s + 1)) + ∑ s ∈ Finset.range n', P1 ^ (s + 1) =
          ∑ s ∈ Finset.range n', (s + 1 + 1) * P1 ^ (s + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => by ring
      linarith only [hmid]
    have hP1_pos : 1 ≤ P1 := Nat.one_le_pow _ _ hB_pos
    have : (P1 - 1) * K0 + K0 = P1 * K0 := by zify [hP1_pos]; ring
    omega
  -- Block sum helper
  have hsum_blocks : ∀ f : ℕ → ℕ,
      ∑ t ∈ Finset.range T, f t =
        ∑ s ∈ Finset.range n, ∑ r ∈ Finset.range (n + 1), f (s * (n + 1) + r) :=
    sum_range_mul_blocks n (n + 1)
  let isEnd : ℕ → Prop := fun t => t % (n + 1) = n
  have : DecidablePred isEnd := fun t => inferInstanceAs (Decidable (t % (n + 1) = n))
  let k_of : ℕ → ℕ := fun t => t / (n + 1) + 1
  let j_of : ℕ → ℕ := fun t => t % (n + 1)
  let u_dig : ℕ → ℕ := fun t => j_of t % k_of t
  let uend_dig : ℕ → ℕ := fun t => if isEnd t then u_dig t else 0
  let v2_dig : ℕ → ℕ := fun t => if isEnd t then 0 else u_dig t
  let v1_dig : ℕ → ℕ := fun t => k_of t - 1 - u_dig t
  let g_dig : ℕ → ℕ := fun t => if isEnd t then 0 else if u_dig t + 1 = k_of t then 1 else 0
  let y_dig : ℕ → ℕ := fun t => k_of t * g_dig t
  let v3_dig : ℕ → ℕ := fun t => k_of t - y_dig t
  let d_dig : ℕ → ℕ := fun t => if isEnd t then (if k_of t ∣ n then 1 else 0) else 0
  let vd_dig : ℕ → ℕ := fun t => if isEnd t then 1 - d_dig t else 0
  let v4_dig : ℕ → ℕ := fun t => if isEnd t then uend_dig t + d_dig t - 1 else 0
  set V1 : ℕ := ∑ t ∈ Finset.range T, v1_dig t * B ^ t
  set Uend : ℕ := ∑ t ∈ Finset.range T, uend_dig t * B ^ t
  set V2 : ℕ := ∑ t ∈ Finset.range T, v2_dig t * B ^ t
  set Gamma : ℕ := ∑ t ∈ Finset.range T, g_dig t * B ^ t
  set VGamma : ℕ := ∑ t ∈ Finset.range T, ((if isEnd t then 0 else 1) - g_dig t) * B ^ t
  set Y : ℕ := ∑ t ∈ Finset.range T, y_dig t * B ^ t
  set V3 : ℕ := ∑ t ∈ Finset.range T, v3_dig t * B ^ t
  set D : ℕ := ∑ t ∈ Finset.range T, d_dig t * B ^ t
  set VD : ℕ := ∑ t ∈ Finset.range T, vd_dig t * B ^ t
  set V4 : ℕ := ∑ t ∈ Finset.range T, v4_dig t * B ^ t
  -- Closed-form base-B expansions of E, A, E - A, E1 * K0
  have hE_sum : E = ∑ t ∈ Finset.range T, 1 * B ^ t := by
    have h1' : (B - 1) * E + 1 = P2 := by
      dsimp [E]; rw [← mul_assoc]
      have : (B - 1) * E1 = P1 - 1 := by omega
      rw [this]; exact h4
    have hgeom := geom_sum_nat B T (by omega)
    have : (B - 1) * E = (B - 1) * ∑ t ∈ Finset.range T, B ^ t := by rw [hP2_B] at h1'; omega
    simpa using Nat.eq_of_mul_eq_mul_left (by omega : 0 < B - 1) this
  have hA_sum : A = ∑ t ∈ Finset.range T, (if isEnd t then 1 else 0) * B ^ t := by
    dsimp [A, q1, A0]; rw [Finset.mul_sum, hsum_blocks]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_range_succ]
    have hrest : ∑ r ∈ Finset.range n,
        (if isEnd (s * (n + 1) + r) then 1 else 0) * B ^ (s * (n + 1) + r) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      have hr_lt : r < n := Finset.mem_range.mp hr
      have hmod : (s * (n + 1) + r) % (n + 1) = r := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      simp [isEnd, hmod, Nat.ne_of_lt hr_lt]
    rw [hrest, zero_add]
    have hmod_n : (s * (n + 1) + n) % (n + 1) = n := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    simp only [isEnd, hmod_n, ↓reduceIte, one_mul]
    have hP1_def : P1 = B ^ (n + 1) := rfl
    rw [hP1_def, ← pow_mul B, pow_add B]; ring
  have hEA_sum : E - A = ∑ t ∈ Finset.range T, (if isEnd t then 0 else 1) * B ^ t := by
    have hadd : (∑ t ∈ Finset.range T, (if isEnd t then 0 else 1) * B ^ t) + A = E := by
      rw [hA_sum, hE_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => by by_cases ht : isEnd t <;> simp [ht]
    omega
  have hE1K0_sum : E1 * K0 = ∑ t ∈ Finset.range T, k_of t * B ^ t := by
    have hE1_def : E1 = ∑ i ∈ Finset.range (n + 1), B ^ i := rfl
    have hK0_def : K0 = ∑ s ∈ Finset.range n, (s + 1) * P1 ^ s := rfl
    rw [hE1_def, hK0_def, Finset.mul_sum, hsum_blocks]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr_lt : r < n + 1 := Finset.mem_range.mp hr
    have hdiv : (s * (n + 1) + r) / (n + 1) = s := by
      rw [mul_comm s (n + 1), Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr_lt, add_zero]
    have hP1_def : P1 = B ^ (n + 1) := rfl
    dsimp [k_of]; rw [hdiv, hP1_def, ← pow_mul B, pow_add B]; ring
  -- Verify h9, h10, h11, h12, h13, h14
  have h9 : V1 + Uend + V2 + E = E1 * K0 := by
    rw [hE_sum, hE1K0_sum]
    dsimp [V1, Uend, V2]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hu_lt : u_dig t < k_of t := Nat.mod_lt _ (Nat.succ_pos _)
    have hsum : v1_dig t + uend_dig t + v2_dig t + 1 = k_of t := by
      dsimp [v1_dig, uend_dig, v2_dig]
      by_cases hte : isEnd t <;> simp only [hte, ↓reduceIte] <;> omega
    calc v1_dig t * B ^ t + uend_dig t * B ^ t + v2_dig t * B ^ t + 1 * B ^ t
        = (v1_dig t + uend_dig t + v2_dig t + 1) * B ^ t := by ring
      _ = k_of t * B ^ t := by rw [hsum]
  have h10 : Gamma + VGamma + A = E := by
    rw [hA_sum, hE_sum]
    dsimp [Gamma, VGamma]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hsum : g_dig t + ((if isEnd t then 0 else 1) - g_dig t) + (if isEnd t then 1 else 0) = 1 := by
      dsimp [g_dig]; by_cases hte : isEnd t
      · simp [hte]
      · simp only [hte, ↓reduceIte]; split_ifs <;> omega
    calc g_dig t * B ^ t + ((if isEnd t then 0 else 1) - g_dig t) * B ^ t + (if isEnd t then 1 else 0) * B ^ t
        = (g_dig t + ((if isEnd t then 0 else 1) - g_dig t) + (if isEnd t then 1 else 0)) * B ^ t := by ring
      _ = 1 * B ^ t := by rw [hsum]
  have h12 : Y + V3 = E1 * K0 := by
    rw [hE1K0_sum]; dsimp [Y, V3]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hy_le : y_dig t ≤ k_of t := by
      dsimp [y_dig, g_dig]; split_ifs <;> simp
    rw [← add_mul, Nat.add_sub_cancel' hy_le]
  have h13 : D + VD = A := by
    rw [hA_sum]; dsimp [D, VD]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hsum : d_dig t + vd_dig t = if isEnd t then 1 else 0 := by
      dsimp [d_dig, vd_dig]; by_cases hte : isEnd t
      · simp only [hte, ↓reduceIte]; split_ifs <;> omega
      · simp [hte]
    rw [← add_mul, hsum]
  have h14 : V4 + A = Uend + D := by
    rw [hA_sum]; dsimp [V4, Uend, D]; simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hsum : v4_dig t + (if isEnd t then 1 else 0) = uend_dig t + d_dig t := by
      dsimp [v4_dig, uend_dig, d_dig]
      by_cases hte : isEnd t
      · simp only [hte, ↓reduceIte]
        have hu_eq : u_dig t = n % k_of t := by dsimp [u_dig, j_of]; rw [hte]
        split_ifs with hdvd
        · omega
        · have : 0 < n % k_of t := Nat.pos_of_ne_zero (fun h0 => hdvd (Nat.dvd_of_mod_eq_zero h0))
          omega
      · simp [hte]
    rw [← add_mul, ← add_mul, hsum]
  have h11 : Uend + V2 + B * Y + B * A = B * V2 + B * E := by
    have h11' : (Uend + V2) + B * Y = B * V2 + B * (E - A) := by
      have hT_pos : 0 < T := by dsimp [T]; positivity
      obtain ⟨T', hT_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
      have hT_end : isEnd T' := by
        have hT_eq' : T' + 1 = n * (n + 1) := hT_eq.symm
        have : T' = (n - 1) * (n + 1) + n := by
          cases n with
          | zero => omega
          | succ n' =>
            have h1' : (n' + 1) * (n' + 1 + 1) = n' * (n' + 1 + 1) + (n' + 1) + 1 := by ring
            have hsub : n' + 1 - 1 = n' := by omega
            rw [hsub]; linarith only [hT_eq', h1']
        dsimp [isEnd]; rw [this, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hu0 : uend_dig 0 + v2_dig 0 = 0 := by
        have : u_dig 0 = 0 := by simp [u_dig, j_of]
        dsimp [uend_dig, v2_dig]; split_ifs <;> omega
      have hUend_def : Uend = ∑ t ∈ Finset.range T, uend_dig t * B ^ t := rfl
      have hV2_def : V2 = ∑ t ∈ Finset.range T, v2_dig t * B ^ t := rfl
      have hY_def : Y = ∑ t ∈ Finset.range T, y_dig t * B ^ t := rfl
      rw [hUend_def, hV2_def, hY_def, hEA_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, hT_eq]
      rw [Finset.sum_range_succ (f := fun t => B * (y_dig t * B ^ t)),
          Finset.sum_range_succ (f := fun t => B * (v2_dig t * B ^ t)),
          Finset.sum_range_succ (f := fun t => B * ((if isEnd t then 0 else 1) * B ^ t))]
      have hyT : y_dig T' = 0 := by simp [y_dig, g_dig, hT_end]
      have hv2T : v2_dig T' = 0 := by simp [v2_dig, hT_end]
      rw [hyT, hv2T, if_pos hT_end]; simp only [zero_mul, mul_zero, add_zero]
      rw [Finset.sum_range_succ' (f := fun t => uend_dig t * B ^ t),
          Finset.sum_range_succ' (f := fun t => v2_dig t * B ^ t), pow_zero, mul_one]
      have hmid : (∑ t ∈ Finset.range T', uend_dig (t + 1) * B ^ (t + 1)) +
          (∑ t ∈ Finset.range T', v2_dig (t + 1) * B ^ (t + 1)) +
          ∑ t ∈ Finset.range T', B * (y_dig t * B ^ t) =
          (∑ t ∈ Finset.range T', B * (v2_dig t * B ^ t)) +
          ∑ t ∈ Finset.range T', B * ((if isEnd t then 0 else 1) * B ^ t) := by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hstep : uend_dig (t + 1) + v2_dig (t + 1) + y_dig t =
            v2_dig t + (if isEnd t then 0 else 1) := by
          have hu_eq : uend_dig (t + 1) + v2_dig (t + 1) = u_dig (t + 1) := by
            dsimp [uend_dig, v2_dig]; split_ifs <;> omega
          rw [hu_eq]
          by_cases hte : isEnd t
          · have hj1 : j_of (t + 1) = 0 := by
              dsimp [j_of, isEnd] at hte ⊢
              have hq := Nat.div_add_mod t (n + 1)
              have hmul : (n + 1) * (t / (n + 1) + 1) = (n + 1) * (t / (n + 1)) + (n + 1) := by ring
              have : t + 1 = (n + 1) * (t / (n + 1) + 1) := by linarith only [hq, hte, hmul]
              rw [this, Nat.mul_mod_right]
            have hu1 : u_dig (t + 1) = 0 := by simp [u_dig, hj1]
            simp [hte, hu1, y_dig, g_dig, v2_dig]
          · have hlt_r : t % (n + 1) < n := by
              have h1' := Nat.mod_lt t (by omega : 0 < n + 1)
              dsimp [isEnd] at hte; omega
            have hj1 : j_of (t + 1) = j_of t + 1 := by
              dsimp [j_of]
              have hq := Nat.div_add_mod t (n + 1)
              have : t + 1 = (n + 1) * (t / (n + 1)) + (t % (n + 1) + 1) := by linarith only [hq]
              rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            have hk1 : k_of (t + 1) = k_of t := by
              dsimp [k_of]
              have hq := Nat.div_add_mod t (n + 1)
              have : t + 1 = (n + 1) * (t / (n + 1)) + (t % (n + 1) + 1) := by linarith only [hq]
              rw [this, Nat.mul_add_div (by omega : 0 < n + 1),
                Nat.div_eq_of_lt (show t % (n + 1) + 1 < n + 1 by omega), add_zero]
            have hstep_u : u_dig (t + 1) = if u_dig t + 1 = k_of t then 0 else u_dig t + 1 := by
              dsimp [u_dig]; rw [hj1, hk1]
              set r := j_of t; set k := k_of t
              have hk_pos : 0 < k := Nat.succ_pos _
              have hr_lt : r % k < k := Nat.mod_lt r hk_pos
              have hq := Nat.div_add_mod r k
              have h1' : r + 1 = k * (r / k) + (r % k + 1) := by linarith only [hq]
              split_ifs with heq
              · have heq' : r % k + 1 = k := heq
                rw [h1', heq', show k * (r / k) + k = k * (r / k + 1) by ring, Nat.mul_mod_right]
              · have hne' : r % k + 1 ≠ k := heq
                rw [h1', Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : r % k + 1 < k)]
            simp only [hte, ↓reduceIte, v2_dig, y_dig, g_dig, hstep_u]
            split_ifs with heq <;> omega
        have hpow : B * B ^ t = B ^ (t + 1) := by rw [pow_succ']
        calc uend_dig (t + 1) * B ^ (t + 1) + v2_dig (t + 1) * B ^ (t + 1) + B * (y_dig t * B ^ t)
            = (uend_dig (t + 1) + v2_dig (t + 1) + y_dig t) * B ^ (t + 1) := by rw [← hpow]; ring
          _ = (v2_dig t + (if isEnd t then 0 else 1)) * B ^ (t + 1) := by rw [hstep]
          _ = B * (v2_dig t * B ^ t) + B * ((if isEnd t then 0 else 1) * B ^ t) := by rw [← hpow]; ring
      linarith only [hmid, hu0]
    have hA_le_E : A ≤ E := by omega
    have : B * (E - A) + B * A = B * E := by rw [← mul_add, Nat.sub_add_cancel hA_le_E]
    linarith only [h11', this]
  -- Extraction of q, tau, s_tc (h15, h16)
  have hBD_eq : B * D = ∑ s ∈ Finset.range n, (if (s + 1) ∣ n then 1 else 0) * P1 ^ (s + 1) := by
    dsimp [D]; rw [hsum_blocks, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum, Finset.sum_range_succ]
    have hrest : ∑ r ∈ Finset.range n, B * (d_dig (s * (n + 1) + r) * B ^ (s * (n + 1) + r)) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      have hr_lt : r < n := Finset.mem_range.mp hr
      have ht_nend : ¬ isEnd (s * (n + 1) + r) := by
        dsimp [isEnd]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
      simp [d_dig, ht_nend]
    rw [hrest, zero_add]
    have ht_end : isEnd (s * (n + 1) + n) := by
      dsimp [isEnd]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hk : k_of (s * (n + 1) + n) = s + 1 := by
      dsimp [k_of]; rw [mul_comm s (n + 1), Nat.mul_add_div (by omega : 0 < n + 1),
        Nat.div_eq_of_lt (by omega), add_zero]
    simp only [d_dig, ht_end, ↓reduceIte, hk]
    have hP1_def : P1 = B ^ (n + 1) := rfl
    rw [hP1_def, ← pow_mul B]
    have hexp : s * (n + 1) + n + 1 = (n + 1) * (s + 1) := by ring
    rw [← hexp, pow_succ']; ring
  have hstep_BD : ∀ k : ℕ, ∃ qk : ℕ,
      ∑ s ∈ Finset.range k, (if (s + 1) ∣ n then 1 else 0) * P1 ^ (s + 1) =
        qk * (P1 - 1) ^ 2 +
        (∑ s ∈ Finset.range k, if (s + 1) ∣ n then s + 1 else 0) * (P1 - 1) +
        (∑ s ∈ Finset.range k, if (s + 1) ∣ n then 1 else 0) := by
    intro k
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ihk =>
      rcases ihk with ⟨qk, hqk⟩
      obtain ⟨qs, hqs⟩ := pow_modEq_linear P1 (k + 1) (Nat.one_le_pow _ _ hB_pos)
      by_cases hdvd : (k + 1) ∣ n
      · refine ⟨qk + qs, ?_⟩
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
        simp only [hdvd, ↓reduceIte, one_mul]
        rw [hqk, hqs]; ring
      · refine ⟨qk, ?_⟩
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
        simp only [hdvd, ↓reduceIte, zero_mul, add_zero, hqk]
  obtain ⟨q, hq_eq⟩ := hstep_BD n
  have hdiv_sum : (∑ s ∈ Finset.range n, if (s + 1) ∣ n then s + 1 else 0) = c := by
    rw [hc]
    have h1' : (∑ d ∈ Finset.range (n + 1), if d ∣ n then d else 0) = ∑ d ∈ n.divisors, d := by
      rw [← Nat.filter_dvd_eq_divisors (Nat.ne_of_gt hn), Finset.sum_filter]
    rw [← h1', Finset.sum_range_succ']; simp
  set tau : ℕ := ∑ s ∈ Finset.range n, if (s + 1) ∣ n then 1 else 0
  have h15 : B * D = q * (P1 - 1) ^ 2 + c * (P1 - 1) + tau := by
    rw [hBD_eq, hq_eq, hdiv_sum]
  have htau_pos : 1 ≤ tau := by
    dsimp [tau]
    have h0 : 0 ∈ Finset.range n := Finset.mem_range.mpr hn
    calc 1 = (if (0 + 1) ∣ n then 1 else 0) := by simp
      _ ≤ ∑ s ∈ Finset.range n, if (s + 1) ∣ n then 1 else 0 :=
        Finset.single_le_sum (f := fun s => if (s + 1) ∣ n then 1 else 0) (fun _ _ => Nat.zero_le _) h0
  have htau_le_n : tau ≤ n := by
    calc tau ≤ ∑ _s ∈ Finset.range n, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
      _ = n := by simp
  have hc_le_n2 : c ≤ n * (n + 1) := by
    rw [hc]
    have hsub : n.divisors ⊆ Finset.range (n + 1) := by
      intro d hd; rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd))
    calc ∑ d ∈ n.divisors, d ≤ ∑ d ∈ Finset.range (n + 1), d := Finset.sum_le_sum_of_subset hsub
      _ ≤ ∑ _d ∈ Finset.range (n + 1), n := Finset.sum_le_sum fun d hd => by
        rw [Finset.mem_range] at hd; omega
      _ = (n + 1) * n := by simp
      _ = n * (n + 1) := mul_comm _ _
  have hP1_big : tau + c + 2 ≤ P1 := by
    have hB_ge : 2 * n + 4 ≤ B := by omega
    have hB2 : B ^ 2 ≤ P1 := Nat.pow_le_pow_right hB_pos (by omega : 2 ≤ n + 1)
    nlinarith only [hB_ge, hB2, htau_le_n, hc_le_n2]
  set s_tc : ℕ := P1 - 1 - (tau + c)
  have hs_tc_pos : 1 ≤ s_tc := by dsimp [s_tc]; omega
  have h16 : tau + c + s_tc + 1 = P1 := by dsimp [s_tc]; omega
  -- Helper for proving BitLe on base-B sums
  have hbit_sum : ∀ (f g : ℕ → ℕ), (∀ t < T, f t < B) → (∀ t < T, g t < B) →
      (∀ t < T, BitLe (f t) (g t)) →
      BitLe (∑ t ∈ Finset.range T, f t * B ^ t) (∑ t ∈ Finset.range T, g t * B ^ t) := by
    intro f g hf hg hfg
    have hlt : ∑ t ∈ Finset.range T, f t * B ^ t < (2 ^ L) ^ T := sum_digits_lt hB_pos hf
    rw [bitLe_base_pow2 (L := L) (T := T) (by omega) hlt hg]
    intro t ht
    rw [digitBase_of_sum hB_pos hf t, if_pos ht]
    exact hfg t ht
  have hbit_le_M : ∀ x : ℕ, x ≤ M → BitLe x M := fun x hx => by
    dsimp only [M] at hx ⊢; rw [bitLe_two_pow_sub_one_iff]; omega
  have hbit_M_sum : ∀ (f w : ℕ → ℕ), (∀ t < T, w t ≤ 1) →
      (∀ t < T, f t ≤ M * w t) →
      BitLe (∑ t ∈ Finset.range T, f t * B ^ t) (M * ∑ t ∈ Finset.range T, w t * B ^ t) := by
    intro f w hw hfw
    rw [Finset.mul_sum]
    have hrhs : ∑ t ∈ Finset.range T, M * (w t * B ^ t) =
        ∑ t ∈ Finset.range T, (M * w t) * B ^ t :=
      Finset.sum_congr rfl fun t _ => by ring
    rw [hrhs]
    refine hbit_sum f (fun t => M * w t)
      (fun t ht => by have := hfw t ht; have := Nat.mul_le_mul_left M (hw t ht); omega)
      (fun t ht => by have := Nat.mul_le_mul_left M (hw t ht); omega)
      (fun t ht => ?_)
    have hwc : w t = 0 ∨ w t = 1 := by have := hw t ht; omega
    rcases hwc with h0 | h1
    · have hf0 : f t = 0 := by have := hfw t ht; rw [h0, mul_zero] at this; omega
      rw [hf0, h0, mul_zero]; exact bitLe_zero_iff.mpr rfl
    · rw [h1, mul_one]; exact hbit_le_M _ (by have := hfw t ht; rwa [h1, mul_one] at this)
  have hk_le_n : ∀ t < T, k_of t ≤ n := by
    intro t ht
    have : t / (n + 1) < n := Nat.div_lt_of_lt_mul (by dsimp [T] at ht; linarith)
    dsimp [k_of]; omega
  -- Prove all 10 BitLe conditions
  have hb0 : BitLe J (M * E1) := by
    dsimp [J, E1]; rw [Finset.mul_sum]
    have hrhs : ∑ i ∈ Finset.range (n + 1), M * B ^ i = ∑ i ∈ Finset.range (n + 1), M * (2 ^ L) ^ i := rfl
    have hlt : ∑ j ∈ Finset.range (n + 1), j * B ^ j < (2 ^ L) ^ (n + 1) :=
      sum_digits_lt hB_pos (fun j hj => by omega)
    rw [hrhs, bitLe_base_pow2 (L := L) (T := n + 1) (by omega) hlt (fun _ _ => by omega)]
    intro j hj
    rw [digitBase_of_sum hB_pos (fun i hi => by omega) j, if_pos hj]
    exact hbit_le_M j (by omega)
  have hb1 : BitLe K0 (M * A0) := by
    dsimp [K0, A0]; rw [Finset.mul_sum]
    set e1 := L * (n + 1)
    have hP1_2 : P1 = 2 ^ e1 := by dsimp [P1, B, e1]; rw [← pow_mul]
    have hP1_pos : 0 < P1 := Nat.pow_pos hB_pos
    have hlt : ∑ s ∈ Finset.range n, (s + 1) * P1 ^ s < (2 ^ e1) ^ n := by
      rw [← hP1_2]; exact sum_digits_lt hP1_pos (fun s hs => by
        have : B ≤ P1 := by dsimp [P1]; exact Nat.le_self_pow (by omega) B
        omega)
    have hrhs : ∑ i ∈ Finset.range n, M * P1 ^ i = ∑ i ∈ Finset.range n, M * (2 ^ e1) ^ i := by
      rw [hP1_2]
    rw [hrhs, bitLe_base_pow2 (L := e1) (T := n) (by dsimp [e1]; positivity) hlt (fun _ _ => by
      rw [← hP1_2]; have : B ≤ P1 := by dsimp [P1]; exact Nat.le_self_pow (by omega) B
      omega)]
    intro s hs
    rw [← hP1_2, digitBase_of_sum hP1_pos (fun i hi => by
      have : B ≤ P1 := by dsimp [P1]; exact Nat.le_self_pow (by omega) B
      omega) s, if_pos hs]
    exact hbit_le_M (s + 1) (by omega)
  have hb2 : BitLe V1 (M * E) := by
    rw [hE_sum]; exact hbit_M_sum v1_dig (fun _ => 1) (fun _ _ => le_rfl)
      (fun t ht => by have := hk_le_n t ht; dsimp [v1_dig]; omega)
  have hb3 : BitLe Gamma (E - A) := by
    rw [hEA_sum]
    refine hbit_sum g_dig (fun t => if isEnd t then 0 else 1)
      (fun t _ => by dsimp [g_dig]; split_ifs <;> omega)
      (fun t _ => by split_ifs <;> omega)
      (fun t _ => by
        dsimp [g_dig]; by_cases hte : isEnd t
        · simp [hte, bitLe_zero_iff]
        · simp only [hte, ↓reduceIte]; rw [bitLe_one_iff]; split_ifs <;> omega)
  have hb4 : BitLe V2 (M * (E - A)) := by
    rw [hEA_sum]
    exact hbit_M_sum v2_dig (fun t => if isEnd t then 0 else 1) (fun _ _ => by split_ifs <;> omega)
      (fun t ht => by
        dsimp [v2_dig]; by_cases hte : isEnd t
        · simp [hte]
        · simp only [hte, ↓reduceIte, mul_one]
          have := Nat.mod_lt (j_of t) (Nat.succ_pos (t / (n + 1)))
          have := hk_le_n t ht; dsimp [u_dig, k_of] at *; omega)
  have hb5 : BitLe Y (M * Gamma) :=
    hbit_M_sum y_dig g_dig (fun t _ => by dsimp [g_dig]; split_ifs <;> omega)
      (fun t ht => by
        have hk := hk_le_n t ht
        have hle : k_of t ≤ M := by omega
        dsimp [y_dig]; exact Nat.mul_le_mul_right (g_dig t) hle)
  have hb6 : BitLe V3 (M * (E - Gamma)) := by
    have hEG : E - Gamma = ∑ t ∈ Finset.range T, (1 - g_dig t) * B ^ t := by
      have hadd : Gamma + ∑ t ∈ Finset.range T, (1 - g_dig t) * B ^ t = E := by
        rw [hE_sum]; dsimp [Gamma]; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hg1 : g_dig t ≤ 1 := by dsimp [g_dig]; split_ifs <;> omega
        rw [← add_mul, Nat.add_sub_cancel' hg1]
      omega
    rw [hEG]
    exact hbit_M_sum v3_dig (fun t => 1 - g_dig t) (fun _ _ => by omega) (fun t ht => by
      have hk := hk_le_n t ht
      dsimp [v3_dig, y_dig]
      have hgc : g_dig t = 0 ∨ g_dig t = 1 := by dsimp [g_dig]; split_ifs <;> omega
      rcases hgc with h0 | h1
      · rw [h0]; simp; omega
      · rw [h1]; simp)
  have hb7 : BitLe D A := by
    rw [hA_sum]
    refine hbit_sum d_dig (fun t => if isEnd t then 1 else 0)
      (fun _ _ => by dsimp [d_dig]; split_ifs <;> omega)
      (fun _ _ => by split_ifs <;> omega)
      (fun t _ => by
        dsimp [d_dig]; by_cases hte : isEnd t
        · simp only [hte, ↓reduceIte]; rw [bitLe_one_iff]; split_ifs <;> omega
        · simp [hte, bitLe_zero_iff])
  have hb8 : BitLe Uend (M * VD) :=
    hbit_M_sum uend_dig vd_dig (fun t _ => by dsimp [vd_dig]; split_ifs <;> omega) (fun t ht => by
      have hk := hk_le_n t ht
      dsimp [uend_dig, vd_dig, d_dig]
      by_cases hte : isEnd t
      · simp only [hte, ↓reduceIte]
        split_ifs with hdvd
        · have : u_dig t = 0 := by dsimp [u_dig, j_of]; rw [hte]; exact Nat.mod_eq_zero_of_dvd hdvd
          simp [this]
        · have : u_dig t < k_of t := Nat.mod_lt _ (Nat.succ_pos _)
          simp; omega
      · simp [hte])
  have hb9 : BitLe V4 (M * A) := by
    rw [hA_sum]
    exact hbit_M_sum v4_dig (fun t => if isEnd t then 1 else 0) (fun _ _ => by split_ifs <;> omega)
      (fun t ht => by
        have hk := hk_le_n t ht
        dsimp [v4_dig, uend_dig, d_dig]
        by_cases hte : isEnd t
        · simp only [hte, ↓reduceIte, mul_one]
          have : u_dig t < k_of t := Nat.mod_lt _ (Nat.succ_pos _)
          split_ifs <;> omega
        · simp [hte])
  -- Positivity of J, K0, D, E1, A0, E, A, P1, q1, P2, q2
  have hP1_pos : 1 ≤ P1 := Nat.one_le_pow _ _ hB_pos
  have hq1_pos : 1 ≤ q1 := Nat.one_le_pow _ _ hB_pos
  have hP2_pos : 1 ≤ P2 := Nat.one_le_pow _ _ hP1_pos
  have hq2_pos : 1 ≤ q2 := Nat.one_le_pow _ _ hP1_pos
  have hE1_pos : 1 ≤ E1 := by
    dsimp [E1]; calc 1 = B ^ 0 := by simp
      _ ≤ ∑ i ∈ Finset.range (n + 1), B ^ i :=
        Finset.single_le_sum (f := fun i => B ^ i) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have hA0_pos : 1 ≤ A0 := by
    dsimp [A0]; calc 1 = P1 ^ 0 := by simp
      _ ≤ ∑ i ∈ Finset.range n, P1 ^ i :=
        Finset.single_le_sum (f := fun i => P1 ^ i) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hn)
  have hE_pos : 1 ≤ E := Nat.mul_pos hE1_pos hA0_pos
  have hA_pos : 1 ≤ A := Nat.mul_pos hq1_pos hA0_pos
  have hJ_pos : 1 ≤ J := by
    dsimp [J]
    calc 1 ≤ 1 * B ^ 1 := by simp; omega
      _ ≤ ∑ j ∈ Finset.range (n + 1), j * B ^ j :=
        Finset.single_le_sum (f := fun j => j * B ^ j) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have hK0_pos : 1 ≤ K0 := by
    dsimp [K0]
    calc 1 = (0 + 1) * P1 ^ 0 := by simp
      _ ≤ ∑ s ∈ Finset.range n, (s + 1) * P1 ^ s :=
        Finset.single_le_sum (f := fun s => (s + 1) * P1 ^ s) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hn)
  have hD_pos : 1 ≤ D := by
    dsimp [D]
    have hmem : n ∈ Finset.range T := Finset.mem_range.mpr (by
      dsimp [T]
      have : 1 * (n + 1) ≤ n * (n + 1) := Nat.mul_le_mul_right (n + 1) hn
      omega)
    have hdn : d_dig n = 1 := by
      have h1' : isEnd n := by simp [isEnd]
      have h2' : k_of n = 1 := by simp [k_of, Nat.div_eq_of_lt (Nat.lt_succ_self n)]
      simp [d_dig, h1', h2']
    calc 1 ≤ 1 * B ^ n := by simp; exact hq1_pos
      _ = d_dig n * B ^ n := by rw [hdn]
      _ ≤ ∑ t ∈ Finset.range T, d_dig t * B ^ t :=
        Finset.single_le_sum (f := fun t => d_dig t * B ^ t) (fun _ _ => Nat.zero_le _) hmem
  refine ⟨m0, P1, q1, P2, q2, E1, A0, E, A, J, K0, V1, Uend, V2, Gamma, VGamma, Y, V3, D, VD, V4, q, tau, s_tc, e2,
    hm0_pos, hP1_pos, hq1_pos, hP2_pos, hq2_pos, hE1_pos, hA0_pos, hE_pos, hA_pos, hJ_pos, hK0_pos,
    hD_pos, htau_pos, hs_tc_pos, hP2_pow2, ?_, h2, ?_, h4, rfl, rfl, ?_, h8, h9, h10, ?_, h12, h13, h14, ?_, h16,
    ?_, ?_, ?_, hb3, ?_, ?_, ?_, hb7, ?_, ?_⟩
  all_goals try (rw [hM_eq]; rw [← hB_eq]; assumption)
  all_goals try (rw [hM_eq]; assumption)
  · rw [hM_eq]; have : 2 * M + 1 = B - 1 := by omega
    rw [this]; exact h3
  · rw [hM_eq]; have : 2 * M + 1 = B - 1 := by omega
    rw [this]; exact h7

/-! ### Explicit 58-witness degree-≤8 `MvPolynomial` for `DescribesDivisorSum` -/

section Poly58

open MvPolynomial

abbrev P58 := MvPolynomial (Fin (2 + 58)) ℤ

noncomputable def vN : P58 := X (Fin.castAdd 58 (0 : Fin 2))
noncomputable def vC : P58 := X (Fin.castAdd 58 (1 : Fin 2))
noncomputable def wPos (i : Fin 58) : P58 := X (Fin.natAdd 2 i)
noncomputable def wNat (i : Fin 58) : P58 := X (Fin.natAdd 2 i) - 1

-- Structural totalDegree helpers
private lemma td_C (c : ℤ) (d : ℕ) : (C c : P58).totalDegree ≤ d := by
  rw [totalDegree_C]; exact Nat.zero_le d
private lemma td_zero (d : ℕ) : (0 : P58).totalDegree ≤ d := by simp
private lemma td_one (d : ℕ) : (1 : P58).totalDegree ≤ d := by simp
private lemma td_nat (k d : ℕ) [k.AtLeastTwo] : (OfNat.ofNat k : P58).totalDegree ≤ d := by
  rw [← map_ofNat (C : ℤ →+* P58) k, totalDegree_C]; exact Nat.zero_le d
private lemma td_up {p : P58} {d1 : ℕ} (d2 : ℕ) (hp : p.totalDegree ≤ d1) (h : d1 ≤ d2 := by omega) :
    p.totalDegree ≤ d2 := le_trans hp h
private lemma td_X (i : Fin (2 + 58)) {d : ℕ} (hd : 1 ≤ d) : (X i : P58).totalDegree ≤ d := by
  simpa [totalDegree_X] using hd
private lemma td_add {p q : P58} {d : ℕ} (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d) :
    (p + q).totalDegree ≤ d := (totalDegree_add p q).trans (max_le hp hq)
private lemma td_sub {p q : P58} {d : ℕ} (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d) :
    (p - q).totalDegree ≤ d := (totalDegree_sub p q).trans (max_le hp hq)
private lemma td_mul {p q : P58} {d1 d2 : ℕ} (hp : p.totalDegree ≤ d1) (hq : q.totalDegree ≤ d2) :
    (p * q).totalDegree ≤ d1 + d2 :=
  (totalDegree_mul p q).trans (Nat.add_le_add hp hq)
private lemma td_pow {p : P58} {d1 k : ℕ} (hp : p.totalDegree ≤ d1) :
    (p ^ k).totalDegree ≤ k * d1 :=
  (totalDegree_pow p k).trans (Nat.mul_le_mul_left k hp)

private lemma td_vN : vN.totalDegree ≤ 1 := td_X _ le_rfl
private lemma td_vC : vC.totalDegree ≤ 1 := td_X _ le_rfl
private lemma td_wPos (i : Fin 58) : (wPos i).totalDegree ≤ 1 := td_X _ le_rfl
private lemma td_wNat (i : Fin 58) : (wNat i).totalDegree ≤ 1 := td_sub (td_X _ le_rfl) (td_one 1)

-- The 44 degree-≤4 equations in our 58 positive-integer witnesses
noncomputable def eq58 (idx : Fin 44) : P58 :=
  let m0 := wPos 0; let P1 := wPos 1; let q1 := wPos 2; let P2 := wPos 3; let q2 := wPos 4
  let E1 := wPos 5; let A0 := wPos 6; let E := wPos 7; let A := wPos 8; let J := wPos 9
  let K0 := wPos 10; let V1 := wNat 11; let Uend := wNat 12; let V2 := wNat 13
  let Gamma := wNat 14; let VGamma := wNat 15; let Y := wNat 16; let V3 := wNat 17
  let D := wPos 18; let VD := wNat 19; let V4 := wNat 20; let q := wNat 21
  let tau := wPos 22; let s_tc := wPos 23
  let S0 := wNat 24; let S1 := wNat 25; let S2 := wNat 26
  let T0 := wNat 27; let T1 := wNat 28; let T2 := wNat 29
  let Q4 := wPos 30; let N := wPos 31; let R := wPos 32
  let l := wPos 33; let L := wPos 34; let U := wPos 35; let w := wPos 36; let V := wPos 37
  let T1L := wPos 38; let k := wPos 39; let K := wPos 40; let sK := wPos 41
  let AL := wPos 42; let h := wPos 43; let C := wPos 44; let q_div := wPos 45
  let r_ineq := wPos 46; let sD := wPos 47; let EL1 := wPos 48; let x := wPos 49
  let EL := wPos 50; let sF := wPos 51; let DF := wPos 52; let AE := wPos 53
  let G := wPos 54; let y := wPos 55; let H := wPos 56; let sI := wPos 57
  let M := vN + m0
  let B := 2 * M + 2
  match idx.1 with
  | 0  => P1 - B * q1
  | 1  => P2 - P1 * q2
  | 2  => (2 * M + 1) * E1 + 1 - P1
  | 3  => (P1 - 1) * A0 + 1 - P2
  | 4  => E - E1 * A0
  | 5  => A - q1 * A0
  | 6  => vN * ((2 * M + 1) * J + E1 - (vN * P1 + 1))
  | 7  => vN * ((P1 - 1) * K0 + A0 - vN * P2)
  | 8  => V1 + Uend + V2 + E - E1 * K0
  | 9  => Gamma + VGamma + A - E
  | 10 => Uend + V2 + B * Y + B * A - (B * V2 + B * E)
  | 11 => Y + V3 - E1 * K0
  | 12 => D + VD - A
  | 13 => V4 + A - (Uend + D)
  | 14 => vN * (B * D - (q * (P1 - 1) ^ 2 + vC * (P1 - 1) + tau))
  | 15 => vN * (tau + vC + s_tc + 1 - P1)
  | 16 => S0 - (J + K0 * P2 + V1 * P2 ^ 2 + Gamma * P2 ^ 3)
  | 17 => S1 - (V2 + Y * P2 + V3 * P2 ^ 2 + D * P2 ^ 3)
  | 18 => S2 - (Uend + V4 * P2)
  | 19 => T0 - ((P2 - 1 - M * E1) + (P2 - 1 - M * A0) * P2 +
                (P2 - 1 - M * E) * P2 ^ 2 + (P2 - 1 - (E - A)) * P2 ^ 3)
  | 20 => T1 - ((P2 - 1 - M * (E - A)) + (P2 - 1 - M * Gamma) * P2 +
                (P2 - 1 - M * (E - Gamma)) * P2 ^ 2 + (P2 - 1 - A) * P2 ^ 3)
  | 21 => T2 - ((P2 - 1 - M * VD) + (P2 - 1 - M * A) * P2)
  | 22 => Q4 - P2 ^ 4
  | 23 => N - Q4 ^ 2 * P2 ^ 2
  | 24 => R - ((S0 + S1 * Q4 + S2 * Q4 ^ 2 + T0 + T1 * Q4 + T2 * Q4 ^ 2 + 1) * N +
               T0 + T1 * Q4 + T2 * Q4 ^ 2 + 1)
  | 25 => L - l * N ^ 2
  | 26 => U - 2 * L * (N - 1) * R
  | 27 => V - 4 * w * N ^ 2
  | 28 => T1L - U ^ 2 * V
  | 29 => K - ((N - 1) * R + 1 + k * (T1L - 2))
  | 30 => (T1L ^ 2 - 4) * K ^ 2 + 4 - sK ^ 2
  | 31 => AL - U * (V + 1)
  | 32 => C - (2 * (N - 1) * R + 1 + (AL - 2) * h)
  | 33 => 3 * N * w * C - 2 * (N ^ 2 * w ^ 2 - 1) - (2 * AL - 5) * q_div
  | 34 => K ^ 2 - 4 * (C - K * L) ^ 2 - r_ineq
  | 35 => (AL ^ 2 - 4) * C ^ 2 + 4 - sD ^ 2
  | 36 => EL1 - C * sD
  | 37 => EL - EL1 ^ 2 * x
  | 38 => 4 * (AL ^ 2 - 4) * EL ^ 2 + 1 - sF ^ 2
  | 39 => DF - sD * sF
  | 40 => AE - (AL - 2) * EL
  | 41 => G - (1 + C * DF ^ 2 - 2 * (AL + 2) * AE ^ 2)
  | 42 => H - (C + (2 * (N - 1) * R + 1) * sF ^ 2 + (2 * y - 1) * C * sF ^ 2)
  | _  => (G ^ 2 - 1) * H ^ 2 + 1 - sI ^ 2

private lemma eq58_totalDegree (idx : Fin 44) : (eq58 idx).totalDegree ≤ 4 := by
  have hM : (vN + wPos 0).totalDegree ≤ 1 := td_add td_vN (td_wPos 0)
  have h2M1 : (2 * (vN + wPos 0) + 1).totalDegree ≤ 1 :=
    td_add (td_up 1 (td_mul (td_nat 2 0) hM)) (td_one 1)
  have hB : (2 * (vN + wPos 0) + 2).totalDegree ≤ 1 :=
    td_add (td_up 1 (td_mul (td_nat 2 0) hM)) (td_nat 2 1)
  have h1 : ∀ {p : P58}, p.totalDegree ≤ 1 → p.totalDegree ≤ 4 := fun h => le_trans h (by omega)
  have h2 : ∀ {p : P58}, p.totalDegree ≤ 2 → p.totalDegree ≤ 4 := fun h => le_trans h (by omega)
  have h3 : ∀ {p : P58}, p.totalDegree ≤ 3 → p.totalDegree ≤ 4 := fun h => le_trans h (by omega)
  have h_le1_sub1 : ∀ p : P58, p.totalDegree ≤ 1 → (p - 1).totalDegree ≤ 1 := fun _ hp =>
    td_sub hp (td_one 1)
  have h_le1_add1 : ∀ p : P58, p.totalDegree ≤ 1 → (p + 1).totalDegree ≤ 1 := fun _ hp =>
    td_add hp (td_one 1)
  have h_le1_sub2 : ∀ p : P58, p.totalDegree ≤ 1 → (p - 2).totalDegree ≤ 1 := fun _ hp =>
    td_sub hp (td_nat 2 1)
  have h_le1_add2 : ∀ p : P58, p.totalDegree ≤ 1 → (p + 2).totalDegree ≤ 1 := fun _ hp =>
    td_add hp (td_nat 2 1)
  have h_sq_sub4 : ∀ p : P58, p.totalDegree ≤ 1 → (p ^ 2 - 4).totalDegree ≤ 2 := fun _ hp =>
    td_sub (td_up 2 (td_pow hp)) (td_nat 4 2)
  have h_sq : ∀ p : P58, p.totalDegree ≤ 1 → (p ^ 2).totalDegree ≤ 2 := fun _ hp =>
    td_up 2 (td_pow hp)
  have h_cube : ∀ p : P58, p.totalDegree ≤ 1 → (p ^ 3).totalDegree ≤ 3 := fun _ hp =>
    td_up 3 (td_pow hp)
  rcases idx with ⟨i, hi⟩
  unfold eq58
  dsimp only
  interval_cases i
  · exact h2 (td_sub (td_up 2 (td_wPos 1)) (td_mul hB (td_wPos 2)))
  · exact h2 (td_sub (td_up 2 (td_wPos 3)) (td_mul (td_wPos 1) (td_wPos 4)))
  · exact h2 (td_sub (td_add (td_mul h2M1 (td_wPos 5)) (td_one 2)) (td_up 2 (td_wPos 1)))
  · exact h2 (td_sub (td_add (td_mul (h_le1_sub1 _ (td_wPos 1)) (td_wPos 6)) (td_one 2)) (td_up 2 (td_wPos 3)))
  · exact h2 (td_sub (td_up 2 (td_wPos 7)) (td_mul (td_wPos 5) (td_wPos 6)))
  · exact h2 (td_sub (td_up 2 (td_wPos 8)) (td_mul (td_wPos 2) (td_wPos 6)))
  · exact h3 (td_mul td_vN (td_sub (td_add (td_mul h2M1 (td_wPos 9)) (td_up 2 (td_wPos 5)))
      (td_add (td_mul td_vN (td_wPos 1)) (td_one 2))))
  · exact h3 (td_mul td_vN (td_sub (td_add (td_mul (h_le1_sub1 _ (td_wPos 1)) (td_wPos 10)) (td_up 2 (td_wPos 6)))
      (td_mul td_vN (td_wPos 3))))
  · exact h2 (td_sub (td_up 2 (td_add (td_add (td_add (td_wNat 11) (td_wNat 12)) (td_wNat 13)) (td_wPos 7)))
      (td_mul (td_wPos 5) (td_wPos 10)))
  · exact h1 (td_sub (td_add (td_add (td_wNat 14) (td_wNat 15)) (td_wPos 8)) (td_wPos 7))
  · exact h2 (td_sub (td_add (td_add (td_up 2 (td_add (td_wNat 12) (td_wNat 13)))
        (td_mul hB (td_wNat 16))) (td_mul hB (td_wPos 8)))
      (td_add (td_mul hB (td_wNat 13)) (td_mul hB (td_wPos 7))))
  · exact h2 (td_sub (td_up 2 (td_add (td_wNat 16) (td_wNat 17)))
      (td_mul (td_wPos 5) (td_wPos 10)))
  · exact h1 (td_sub (td_add (td_wPos 18) (td_wNat 19)) (td_wPos 8))
  · exact h1 (td_sub (td_add (td_wNat 20) (td_wPos 8)) (td_add (td_wNat 12) (td_wPos 18)))
  · exact td_mul td_vN (td_sub (td_up 3 (td_mul hB (td_wPos 18)))
      (td_add (td_add (td_mul (td_wNat 21) (h_sq _ (h_le1_sub1 _ (td_wPos 1))))
        (td_up 3 (td_mul td_vC (h_le1_sub1 _ (td_wPos 1))))) (td_up 3 (td_wPos 22))))
  · exact h2 (td_mul td_vN (td_sub (td_add (td_add (td_add (td_wPos 22) td_vC) (td_wPos 23)) (td_one 1)) (td_wPos 1)))
  · exact td_sub (h1 (td_wNat 24))
      (td_add (td_add (td_add (h1 (td_wPos 9)) (h2 (td_mul (td_wPos 10) (td_wPos 3))))
        (h3 (td_mul (td_wNat 11) (h_sq _ (td_wPos 3)))))
        (td_mul (td_wNat 14) (h_cube _ (td_wPos 3))))
  · exact td_sub (h1 (td_wNat 25))
      (td_add (td_add (td_add (h1 (td_wNat 13)) (h2 (td_mul (td_wNat 16) (td_wPos 3))))
        (h3 (td_mul (td_wNat 17) (h_sq _ (td_wPos 3)))))
        (td_mul (td_wPos 18) (h_cube _ (td_wPos 3))))
  · exact h2 (td_sub (td_up 2 (td_wNat 26))
      (td_add (td_up 2 (td_wNat 12)) (td_mul (td_wNat 20) (td_wPos 3))))
  · exact td_sub (h1 (td_wNat 27))
      (td_add (td_add (td_add
        (h2 (td_sub (td_up 2 (h_le1_sub1 _ (td_wPos 3))) (td_mul hM (td_wPos 5))))
        (h3 (td_mul (td_sub (td_up 2 (h_le1_sub1 _ (td_wPos 3))) (td_mul hM (td_wPos 6)))
          (td_wPos 3))))
        (td_mul (td_sub (td_up 2 (h_le1_sub1 _ (td_wPos 3))) (td_mul hM (td_wPos 7)))
          (h_sq _ (td_wPos 3))))
        (td_mul (td_sub (h_le1_sub1 _ (td_wPos 3)) (td_sub (td_wPos 7) (td_wPos 8)))
          (h_cube _ (td_wPos 3))))
  · exact td_sub (h1 (td_wNat 28))
      (td_add (td_add (td_add
        (h2 (td_sub (td_up 2 (h_le1_sub1 _ (td_wPos 3)))
          (td_mul hM (td_sub (td_wPos 7) (td_wPos 8)))))
        (h3 (td_mul (td_sub (td_up 2 (h_le1_sub1 _ (td_wPos 3)))
          (td_mul hM (td_wNat 14))) (td_wPos 3))))
        (td_mul (td_sub (td_up 2 (h_le1_sub1 _ (td_wPos 3)))
          (td_mul hM (td_sub (td_wPos 7) (td_wNat 14)))) (h_sq _ (td_wPos 3))))
        (td_mul (td_sub (h_le1_sub1 _ (td_wPos 3)) (td_wPos 8)) (h_cube _ (td_wPos 3))))
  · exact h3 (td_sub (td_up 3 (td_wNat 29))
      (td_add (td_up 3 (td_sub (td_up 2 (h_le1_sub1 _ (td_wPos 3))) (td_mul hM (td_wNat 19))))
        (td_mul (td_sub (td_up 2 (h_le1_sub1 _ (td_wPos 3))) (td_mul hM (td_wPos 8)))
          (td_wPos 3))))
  · exact td_sub (h1 (td_wPos 30)) (td_up 4 (td_pow (td_wPos 3)))
  · exact td_sub (h1 (td_wPos 31)) (td_mul (h_sq _ (td_wPos 30)) (h_sq _ (td_wPos 3)))
  · have hsum3 : (wNat 24 + wNat 25 * wPos 30 + wNat 26 * wPos 30 ^ 2 +
        wNat 27 + wNat 28 * wPos 30 + wNat 29 * wPos 30 ^ 2 + 1).totalDegree ≤ 3 :=
      td_add (td_add (td_add (td_add (td_add (td_add (td_up 3 (td_wNat 24))
        (td_up 3 (td_mul (td_wNat 25) (td_wPos 30))))
        (td_mul (td_wNat 26) (h_sq _ (td_wPos 30))))
        (td_up 3 (td_wNat 27)))
        (td_up 3 (td_mul (td_wNat 28) (td_wPos 30))))
        (td_mul (td_wNat 29) (h_sq _ (td_wPos 30)))) (td_one 3)
    exact td_sub (h1 (td_wPos 32))
      (td_add (td_add (td_add (td_add (td_mul hsum3 (td_wPos 31))
        (h1 (td_wNat 27))) (h2 (td_mul (td_wNat 28) (td_wPos 30))))
        (h3 (td_mul (td_wNat 29) (h_sq _ (td_wPos 30))))) (td_one 4))
  · exact h3 (td_sub (td_up 3 (td_wPos 34)) (td_mul (td_wPos 33) (h_sq _ (td_wPos 31))))
  · exact h3 (td_sub (td_up 3 (td_wPos 35))
      (td_mul (td_mul (td_up 1 (td_mul (td_nat 2 0) (td_wPos 34))) (h_le1_sub1 _ (td_wPos 31)))
        (td_wPos 32)))
  · exact h3 (td_sub (td_up 3 (td_wPos 37))
      (td_mul (td_up 1 (td_mul (td_nat 4 0) (td_wPos 36))) (h_sq _ (td_wPos 31))))
  · exact h3 (td_sub (td_up 3 (td_wPos 38)) (td_mul (h_sq _ (td_wPos 35)) (td_wPos 37)))
  · exact h2 (td_sub (td_up 2 (td_wPos 40))
      (td_add (td_add (td_mul (h_le1_sub1 _ (td_wPos 31)) (td_wPos 32)) (td_one 2))
        (td_mul (td_wPos 39) (h_le1_sub2 _ (td_wPos 38)))))
  · exact td_sub (td_add (td_mul (h_sq_sub4 _ (td_wPos 38)) (h_sq _ (td_wPos 40))) (td_nat 4 4))
      (h2 (h_sq _ (td_wPos 41)))
  · exact h2 (td_sub (td_up 2 (td_wPos 42)) (td_mul (td_wPos 35) (h_le1_add1 _ (td_wPos 37))))
  · exact h2 (td_sub (td_up 2 (td_wPos 44))
      (td_add (td_add (td_mul (td_up 1 (td_mul (td_nat 2 0) (h_le1_sub1 _ (td_wPos 31)))) (td_wPos 32)) (td_one 2))
        (td_mul (h_le1_sub2 _ (td_wPos 42)) (td_wPos 43))))
  · exact td_sub (td_sub
      (h3 (td_mul (td_mul (td_up 1 (td_mul (td_nat 3 0) (td_wPos 31))) (td_wPos 36)) (td_wPos 44)))
      (td_up 4 (td_mul (td_nat 2 0) (td_sub (td_mul (h_sq _ (td_wPos 31)) (h_sq _ (td_wPos 36))) (td_one 4)))))
      (h2 (td_mul (td_sub (td_up 1 (td_mul (td_nat 2 0) (td_wPos 42))) (td_nat 5 1)) (td_wPos 45)))
  · exact td_sub (td_sub (h2 (h_sq _ (td_wPos 40)))
      (td_up 4 (td_mul (td_nat 4 0) (td_up 4 (td_pow (td_sub (td_up 2 (td_wPos 44)) (td_mul (td_wPos 40) (td_wPos 34))))))))
      (h1 (td_wPos 46))
  · exact td_sub (td_add (td_mul (h_sq_sub4 _ (td_wPos 42)) (h_sq _ (td_wPos 44))) (td_nat 4 4))
      (h2 (h_sq _ (td_wPos 47)))
  · exact h2 (td_sub (td_up 2 (td_wPos 48)) (td_mul (td_wPos 44) (td_wPos 47)))
  · exact h3 (td_sub (td_up 3 (td_wPos 50)) (td_mul (h_sq _ (td_wPos 48)) (td_wPos 49)))
  · exact td_sub (td_add (td_mul (td_up 2 (td_mul (td_nat 4 0) (h_sq_sub4 _ (td_wPos 42)))) (h_sq _ (td_wPos 50))) (td_one 4))
      (h2 (h_sq _ (td_wPos 51)))
  · exact h2 (td_sub (td_up 2 (td_wPos 52)) (td_mul (td_wPos 47) (td_wPos 51)))
  · exact h2 (td_sub (td_up 2 (td_wPos 53)) (td_mul (h_le1_sub2 _ (td_wPos 42)) (td_wPos 50)))
  · exact h3 (td_sub (td_up 3 (td_wPos 54))
      (td_sub (td_add (td_one 3) (td_mul (td_wPos 44) (h_sq _ (td_wPos 52))))
        (td_mul (td_up 1 (td_mul (td_nat 2 0) (h_le1_add2 _ (td_wPos 42)))) (h_sq _ (td_wPos 53)))))
  · exact td_sub (h1 (td_wPos 56))
      (td_add (td_add (h1 (td_wPos 44))
        (td_mul (td_add (td_mul (td_up 1 (td_mul (td_nat 2 0) (h_le1_sub1 _ (td_wPos 31)))) (td_wPos 32)) (td_one 2))
          (h_sq _ (td_wPos 51))))
        (td_mul (td_mul (td_sub (td_up 1 (td_mul (td_nat 2 0) (td_wPos 55))) (td_one 1)) (td_wPos 44))
          (h_sq _ (td_wPos 51))))
  · exact td_sub (td_add (td_mul (td_sub (h_sq _ (td_wPos 54)) (td_one 2)) (h_sq _ (td_wPos 56))) (td_one 4))
      (h2 (h_sq _ (td_wPos 57)))

/-- Our explicit 58-witness polynomial of total degree ≤ 8. -/
noncomputable def divisorSumPoly58 : P58 := ∑ idx : Fin 44, (eq58 idx) ^ 2

lemma divisorSumPoly58_totalDegree : divisorSumPoly58.totalDegree ≤ 8 := by
  unfold divisorSumPoly58
  refine totalDegree_finsetSum_le fun idx _ => ?_
  exact td_up 8 (td_pow (eq58_totalDegree idx))

lemma eval_divisorSumPoly58_eq_zero_iff (v : Fin (2 + 58) → ℤ) :
    eval v divisorSumPoly58 = 0 ↔ ∀ idx : Fin 44, eval v (eq58 idx) = 0 := by
  unfold divisorSumPoly58
  rw [map_sum]
  simp only [map_pow]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)]
  constructor
  · intro h idx
    have := h idx (Finset.mem_univ idx)
    exact sq_eq_zero_iff.mp this
  · intro h idx _
    rw [h idx]; norm_num

private lemma eval_vN (n c : ℕ) (x : Fin 58 → ℕ) :
    eval (valuesWithWitnesses n c x) vN = (n : ℤ) := by
  simp only [vN, valuesWithWitnesses, eval_X, Fin.addCases_left]
  rfl

private lemma eval_vC (n c : ℕ) (x : Fin 58 → ℕ) :
    eval (valuesWithWitnesses n c x) vC = (c : ℤ) := by
  simp only [vC, valuesWithWitnesses, eval_X, Fin.addCases_left]
  rfl

private lemma eval_wPos (n c : ℕ) (x : Fin 58 → ℕ) (i : Fin 58) :
    eval (valuesWithWitnesses n c x) (wPos i) = (x i : ℤ) := by
  simp [wPos, valuesWithWitnesses]

private lemma eval_wNat (n c : ℕ) (x : Fin 58 → ℕ) (hx : ∀ i, 0 < x i) (i : Fin 58) :
    eval (valuesWithWitnesses n c x) (wNat i) = ((x i - 1 : ℕ) : ℤ) := by
  simp [wNat, valuesWithWitnesses, Nat.cast_sub (hx i)]

/-- Shared `< P2` bounds for all 10 pairs `(X_i, Z_i)` from the base-B algebraic equations. -/
private lemma pack10_bounds_lt_P2 {n m0 P1 q1 P2 q2 E1 A0 E A J K0 V1 Uend V2 Gamma VGamma Y V3 D VD V4 : ℕ}
    (hn : 0 < n) (hm0 : 1 ≤ m0) (hq1 : 1 ≤ q1) (hq2 : 1 ≤ q2) (hE1 : 1 ≤ E1) (hA0 : 1 ≤ A0)
    (h1 : P1 = (2 * (n + m0) + 2) * q1) (h2 : P2 = P1 * q2)
    (h3 : (2 * (n + m0) + 1) * E1 + 1 = P1) (h4 : (P1 - 1) * A0 + 1 = P2)
    (h5 : E = E1 * A0)
    (h7 : (2 * (n + m0) + 1) * J + E1 = n * P1 + 1) (h8 : (P1 - 1) * K0 + A0 = n * P2)
    (h9 : V1 + Uend + V2 + E = E1 * K0) (h10 : Gamma + VGamma + A = E)
    (h12 : Y + V3 = E1 * K0) (h13 : D + VD = A) (h14 : V4 + A = Uend + D) :
    let M := n + m0
    6 ≤ P2 ∧ A ≤ E ∧ Gamma ≤ E ∧
    (J < P2 ∧ K0 < P2 ∧ V1 < P2 ∧ Gamma < P2 ∧ V2 < P2 ∧
     Y < P2 ∧ V3 < P2 ∧ D < P2 ∧ Uend < P2 ∧ V4 < P2) ∧
    (M * E1 < P2 ∧ M * A0 < P2 ∧ M * E < P2 ∧ E - A < P2 ∧ M * (E - A) < P2 ∧
     M * Gamma < P2 ∧ M * (E - Gamma) < P2 ∧ A < P2 ∧ M * VD < P2 ∧ M * A < P2) := by
  dsimp only
  set M := n + m0
  have hB_ge6 : 6 ≤ 2 * M + 2 := by omega
  have hP1_geB : 2 * M + 2 ≤ P1 := by rw [h1]; exact Nat.le_mul_of_pos_right _ hq1
  have hP2_geP1 : P1 ≤ P2 := by rw [h2]; exact Nat.le_mul_of_pos_right _ hq2
  have hP2_ge6 : 6 ≤ P2 := le_trans hB_ge6 (le_trans hP1_geB hP2_geP1)
  have hME1_lt : M * E1 < P2 := by
    have h1' : (2 * M + 1) * E1 < P1 := by omega
    have h2' : M * E1 ≤ (2 * M + 1) * E1 := Nat.mul_le_mul_right E1 (by omega)
    omega
  have hMA0_lt : M * A0 < P2 := by
    have h1' : (P1 - 1) * A0 < P2 := by omega
    have h2' : M * A0 ≤ (P1 - 1) * A0 := Nat.mul_le_mul_right A0 (by omega)
    omega
  have hME_lt : M * E < P2 := by
    have h1' : (2 * M + 1) * E + 1 = P2 := by
      rw [h5, ← mul_assoc]
      have : (2 * M + 1) * E1 = P1 - 1 := by omega
      rw [this]; exact h4
    have h2' : M * E ≤ (2 * M + 1) * E := Nat.mul_le_mul_right E (by omega)
    omega
  have hA_le_E : A ≤ E := by omega
  have hE_lt : E < P2 := lt_of_le_of_lt (Nat.le_mul_of_pos_left E (by omega : 0 < M)) hME_lt
  have hA_lt : A < P2 := lt_of_le_of_lt hA_le_E hE_lt
  have hEA_lt : E - A < P2 := by omega
  have hMEA_lt : M * (E - A) < P2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left M (Nat.sub_le E A)) hME_lt
  have hGamma_le_E : Gamma ≤ E := by omega
  have hGamma_lt : Gamma < P2 := lt_of_le_of_lt hGamma_le_E hE_lt
  have hMGamma_lt : M * Gamma < P2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left M hGamma_le_E) hME_lt
  have hMEGamma_lt : M * (E - Gamma) < P2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left M (Nat.sub_le E Gamma)) hME_lt
  have hD_le_A : D ≤ A := by omega
  have hD_lt : D < P2 := lt_of_le_of_lt hD_le_A hA_lt
  have hVD_le_E : VD ≤ E := by omega
  have hMVD_lt : M * VD < P2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left M hVD_le_E) hME_lt
  have hMA_lt : M * A < P2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left M hA_le_E) hME_lt
  have hE1K0_lt : E1 * K0 < P2 := by
    have hmul : (2 * M + 1) * (E1 * K0) < (2 * M + 1) * P2 := by
      have h2' : (2 * M + 1) * E1 = P1 - 1 := by omega
      have h3' : (2 * M + 1) * (E1 * K0) = (P1 - 1) * K0 := by rw [← mul_assoc, h2']
      rw [h3']
      have : (P1 - 1) * K0 < n * P2 := by omega
      have : n * P2 < (2 * M + 1) * P2 := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      omega
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hJ_lt : J < P2 := by
    have hmul : (2 * M + 1) * J < (2 * M + 1) * P2 := by
      have h1' : (2 * M + 1) * J ≤ n * P1 := by omega
      have h2' : n * P1 ≤ n * P2 := Nat.mul_le_mul_left n hP2_geP1
      have h3' : n * P2 < (2 * M + 1) * P2 := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      omega
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hK0_lt : K0 < P2 := lt_of_le_of_lt (Nat.le_mul_of_pos_left K0 hE1) hE1K0_lt
  have hV1_lt : V1 < P2 := by omega
  have hUend_lt : Uend < P2 := by omega
  have hV2_lt : V2 < P2 := by omega
  have hY_lt : Y < P2 := by omega
  have hV3_lt : V3 < P2 := by omega
  have hV4_lt : V4 < P2 := by omega
  exact ⟨hP2_ge6, hA_le_E, hGamma_le_E,
    ⟨hJ_lt, hK0_lt, hV1_lt, hGamma_lt, hV2_lt, hY_lt, hV3_lt, hD_lt, hUend_lt, hV4_lt⟩,
    ⟨hME1_lt, hMA0_lt, hME_lt, hEA_lt, hMEA_lt, hMGamma_lt, hMEGamma_lt, hA_lt, hMVD_lt, hMA_lt⟩⟩

/-- Bounding the 3-chunk packed `S` and `T` below `N = Q4^2 * P2^2`. -/
private lemma pack10_ST_lt_N {P2 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : ℕ}
    (h0 : a0 < P2) (h1 : a1 < P2) (h2 : a2 < P2) (h3 : a3 < P2) (h4 : a4 < P2)
    (h5 : a5 < P2) (h6 : a6 < P2) (h7 : a7 < P2) (h8 : a8 < P2) (h9 : a9 < P2) :
    let Q4 := P2 ^ 4
    let S0 := a0 + a1 * P2 + a2 * P2 ^ 2 + a3 * P2 ^ 3
    let S1 := a4 + a5 * P2 + a6 * P2 ^ 2 + a7 * P2 ^ 3
    let S2 := a8 + a9 * P2
    S0 + S1 * Q4 + S2 * Q4 ^ 2 < Q4 ^ 2 * P2 ^ 2 := by
  dsimp only
  have hchunk : ∀ u0 u1 u2 u3 : ℕ, u0 < P2 → u1 < P2 → u2 < P2 → u3 < P2 →
      u0 + u1 * P2 + u2 * P2 ^ 2 + u3 * P2 ^ 3 < P2 ^ 4 := by
    intro u0 u1 u2 u3 hu0 hu1 hu2 hu3
    have ha : u0 + u1 * P2 < P2 ^ 2 := by
      have : (u1 + 1) * P2 ≤ P2 * P2 := Nat.mul_le_mul_right P2 hu1
      have hsq : P2 ^ 2 = P2 * P2 := sq P2
      linarith only [hu0, this, hsq]
    have hb : u0 + u1 * P2 + u2 * P2 ^ 2 < P2 ^ 3 := by
      have : (u2 + 1) * P2 ^ 2 ≤ P2 * P2 ^ 2 := Nat.mul_le_mul_right (P2 ^ 2) hu2
      have hcb : P2 ^ 3 = P2 * P2 ^ 2 := by ring
      linarith only [ha, this, hcb]
    have : (u3 + 1) * P2 ^ 3 ≤ P2 * P2 ^ 3 := Nat.mul_le_mul_right (P2 ^ 3) hu3
    have h4' : P2 ^ 4 = P2 * P2 ^ 3 := by ring
    linarith only [hb, this, h4']
  have hS0 : a0 + a1 * P2 + a2 * P2 ^ 2 + a3 * P2 ^ 3 < P2 ^ 4 := hchunk a0 a1 a2 a3 h0 h1 h2 h3
  have hS1 : a4 + a5 * P2 + a6 * P2 ^ 2 + a7 * P2 ^ 3 < P2 ^ 4 := hchunk a4 a5 a6 a7 h4 h5 h6 h7
  have hS2 : a8 + a9 * P2 < P2 ^ 2 := by
    have : (a9 + 1) * P2 ≤ P2 * P2 := Nat.mul_le_mul_right P2 h9
    have hsq : P2 ^ 2 = P2 * P2 := sq P2
    linarith only [h8, this, hsq]
  set Q4 := P2 ^ 4
  have h01 : (a0 + a1 * P2 + a2 * P2 ^ 2 + a3 * P2 ^ 3) +
      (a4 + a5 * P2 + a6 * P2 ^ 2 + a7 * P2 ^ 3) * Q4 < Q4 ^ 2 := by
    have : ((a4 + a5 * P2 + a6 * P2 ^ 2 + a7 * P2 ^ 3) + 1) * Q4 ≤ Q4 * Q4 :=
      Nat.mul_le_mul_right Q4 hS1
    have hsq : Q4 ^ 2 = Q4 * Q4 := sq Q4
    linarith only [hS0, this, hsq]
  have : ((a8 + a9 * P2) + 1) * Q4 ^ 2 ≤ P2 ^ 2 * Q4 ^ 2 := Nat.mul_le_mul_right (Q4 ^ 2) hS2
  linarith only [h01, this]

/-- Extract positive natural Lucas/Pell witnesses matching `eq58` indices 25..43. -/
private theorem exists_lucas_witnesses_of_dvd {N R eN : ℕ}
    (hN_ge : 6 ≤ N) (hN_pow2 : N = 2 ^ eN) (hN_le_R : N ≤ R)
    (hN2_dvd : N ^ 2 ∣ Nat.choose (2 * ((N - 1) * R)) ((N - 1) * R)) :
    ∃ (l Ln Un w Vn T1Ln k Kn sKn ALn h Cn q_div r_ineq sDn EL1n x ELn sFn DFn AEn Gn y Hn sIn : ℕ),
      0 < l ∧ 0 < Ln ∧ 0 < Un ∧ 0 < w ∧ 0 < Vn ∧ 0 < T1Ln ∧ 0 < k ∧ 0 < Kn ∧ 0 < sKn ∧
      0 < ALn ∧ 0 < h ∧ 0 < Cn ∧ 0 < q_div ∧ 0 < r_ineq ∧ 0 < sDn ∧ 0 < EL1n ∧ 0 < x ∧
      0 < ELn ∧ 0 < sFn ∧ 0 < DFn ∧ 0 < AEn ∧ 0 < Gn ∧ 0 < y ∧ 0 < Hn ∧ 0 < sIn ∧
      (Ln : ℤ) - (l : ℤ) * (N : ℤ) ^ 2 = 0 ∧
      (Un : ℤ) - 2 * (Ln : ℤ) * ((N : ℤ) - 1) * (R : ℤ) = 0 ∧
      (Vn : ℤ) - 4 * (w : ℤ) * (N : ℤ) ^ 2 = 0 ∧
      (T1Ln : ℤ) - (Un : ℤ) ^ 2 * (Vn : ℤ) = 0 ∧
      (Kn : ℤ) - (((N : ℤ) - 1) * (R : ℤ) + 1 + (k : ℤ) * ((T1Ln : ℤ) - 2)) = 0 ∧
      ((T1Ln : ℤ) ^ 2 - 4) * (Kn : ℤ) ^ 2 + 4 - (sKn : ℤ) ^ 2 = 0 ∧
      (ALn : ℤ) - (Un : ℤ) * ((Vn : ℤ) + 1) = 0 ∧
      (Cn : ℤ) - (2 * ((N : ℤ) - 1) * (R : ℤ) + 1 + ((ALn : ℤ) - 2) * (h : ℤ)) = 0 ∧
      3 * (N : ℤ) * (w : ℤ) * (Cn : ℤ) - 2 * ((N : ℤ) ^ 2 * (w : ℤ) ^ 2 - 1) -
        (2 * (ALn : ℤ) - 5) * (q_div : ℤ) = 0 ∧
      (Kn : ℤ) ^ 2 - 4 * ((Cn : ℤ) - (Kn : ℤ) * (Ln : ℤ)) ^ 2 - (r_ineq : ℤ) = 0 ∧
      ((ALn : ℤ) ^ 2 - 4) * (Cn : ℤ) ^ 2 + 4 - (sDn : ℤ) ^ 2 = 0 ∧
      (EL1n : ℤ) - (Cn : ℤ) * (sDn : ℤ) = 0 ∧
      (ELn : ℤ) - (EL1n : ℤ) ^ 2 * (x : ℤ) = 0 ∧
      4 * ((ALn : ℤ) ^ 2 - 4) * (ELn : ℤ) ^ 2 + 1 - (sFn : ℤ) ^ 2 = 0 ∧
      (DFn : ℤ) - (sDn : ℤ) * (sFn : ℤ) = 0 ∧
      (AEn : ℤ) - ((ALn : ℤ) - 2) * (ELn : ℤ) = 0 ∧
      (Gn : ℤ) - (1 + (Cn : ℤ) * (DFn : ℤ) ^ 2 - 2 * ((ALn : ℤ) + 2) * (AEn : ℤ) ^ 2) = 0 ∧
      (Hn : ℤ) - ((Cn : ℤ) + (2 * ((N : ℤ) - 1) * (R : ℤ) + 1) * (sFn : ℤ) ^ 2 +
        (2 * (y : ℤ) - 1) * (Cn : ℤ) * (sFn : ℤ) ^ 2) = 0 ∧
      ((Gn : ℤ) ^ 2 - 1) * (Hn : ℤ) ^ 2 + 1 - (sIn : ℤ) ^ 2 = 0 := by
  set Xn : ℕ := (N - 1) * R
  have hXn_ge_N : N ≤ Xn :=
    le_trans hN_le_R (Nat.le_mul_of_pos_left R (by omega : 0 < N - 1))
  have hN2_ge_N : N ≤ N ^ 2 := Nat.le_self_pow (by norm_num) N
  obtain ⟨h, k, l, w, x, y, hh_N, hk_N, hl_N, hw_N, hx_N, hy_N,
    hDsq, hFsq, hIsq, hKsq, hdiv, hNw_pow, hineq⟩ :=
    theorem_4_1 (b := N) (g := 1) (X := Xn) (Y := N ^ 2) (e := eN)
      (by omega) hN_pow2 le_rfl hXn_ge_N hN2_ge_N hN2_dvd
  set Ln : ℕ := l * N ^ 2
  set Un : ℕ := 2 * Ln * Xn
  set Vn : ℕ := 4 * w * N ^ 2
  set T1Ln : ℕ := Un ^ 2 * Vn
  have hLn_pos : 1 ≤ Ln := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hUn_pos : 1 ≤ Un := Nat.mul_pos (Nat.mul_pos (by norm_num) hLn_pos) (by omega)
  have hVn_pos : 4 ≤ Vn := by
    dsimp [Vn]; rw [mul_assoc]
    exact Nat.le_mul_of_pos_right 4 (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
  have hT1Ln_ge4 : 4 ≤ T1Ln := le_trans hVn_pos (Nat.le_mul_of_pos_left Vn (Nat.pow_pos hUn_pos))
  set Kn : ℕ := Xn + 1 + k * (T1Ln - 2)
  have hKn_pos : 1 ≤ Kn := by dsimp [Kn]; omega
  set ALn : ℕ := Un * (Vn + 1)
  have hALn_ge4 : 4 ≤ ALn := le_trans (by omega : 4 ≤ Vn + 1) (Nat.le_mul_of_pos_left (Vn + 1) hUn_pos)
  set Bn : ℕ := 2 * Xn + 1
  set Cn : ℕ := Bn + (ALn - 2) * h
  have hCn_pos : 1 ≤ Cn := by dsimp [Cn, Bn]; omega
  have hL_cast : (Ln : ℤ) = (l : ℤ) * ((N ^ 2 : ℕ) : ℤ) := rfl
  have hU_cast : (Un : ℤ) = 2 * (Ln : ℤ) * (Xn : ℤ) := rfl
  have hV_cast : (Vn : ℤ) = 4 * (1 : ℕ) * (w : ℤ) * ((N ^ 2 : ℕ) : ℤ) := rfl
  have hT1L_cast : (T1Ln : ℤ) = (Un : ℤ) ^ 2 * (Vn : ℤ) := rfl
  have hK_cast : (Kn : ℤ) = (Xn : ℤ) + 1 + (k : ℤ) * ((T1Ln : ℤ) - 2) := by
    dsimp [Kn]; zify [show 2 ≤ T1Ln by omega]
  have hAL_cast : (ALn : ℤ) = (Un : ℤ) * ((Vn : ℤ) + 1) := rfl
  have hC_cast : (Cn : ℤ) = (Bn : ℤ) + ((ALn : ℤ) - 2) * (h : ℤ) := by
    dsimp [Cn]; zify [show 2 ≤ ALn by omega]
  rcases hKsq with ⟨sKz, hsKz⟩
  set sKn : ℕ := sKz.natAbs
  have hsK_eq : ((T1Ln : ℤ) ^ 2 - 4) * (Kn : ℤ) ^ 2 + 4 = (sKn : ℤ) ^ 2 := by
    have h1' : (sKn : ℤ) ^ 2 = sKz * sKz := by rw [← sq]; exact Int.natAbs_sq sKz
    rw [h1', ← hsKz, ← hL_cast, ← hU_cast, ← hV_cast, ← hT1L_cast, ← hK_cast, hT1L_cast]; ring
  have hsKn_pos : 1 ≤ sKn := by
    by_contra h0
    have : sKn = 0 := by omega
    rw [this, Nat.cast_zero, zero_pow (by norm_num)] at hsK_eq
    have hA : (12 : ℤ) ≤ (T1Ln : ℤ) ^ 2 - 4 := by
      have h1' : (4 : ℤ) ≤ T1Ln := by exact_mod_cast hT1Ln_ge4
      nlinarith only [h1']
    have hB : (1 : ℤ) ≤ (Kn : ℤ) ^ 2 := by
      have h1' : (1 : ℤ) ≤ Kn := by exact_mod_cast hKn_pos
      nlinarith only [h1']
    nlinarith only [hsK_eq, hA, hB]
  rcases hDsq with ⟨sDz, hsDz⟩
  set sDn : ℕ := sDz.natAbs
  have hsD_eq : ((ALn : ℤ) ^ 2 - 4) * (Cn : ℤ) ^ 2 + 4 = (sDn : ℤ) ^ 2 := by
    have h1' : (sDn : ℤ) ^ 2 = sDz * sDz := by rw [← sq]; exact Int.natAbs_sq sDz
    rw [h1', ← hsDz, ← hL_cast, ← hU_cast, ← hV_cast, ← hAL_cast, ← hC_cast]; rfl
  have hsDn_pos : 1 ≤ sDn := by
    by_contra h0
    have : sDn = 0 := by omega
    rw [this, Nat.cast_zero, zero_pow (by norm_num)] at hsD_eq
    have hA : (12 : ℤ) ≤ (ALn : ℤ) ^ 2 - 4 := by
      have h1' : (4 : ℤ) ≤ ALn := by exact_mod_cast hALn_ge4
      nlinarith only [h1']
    have hB : (1 : ℤ) ≤ (Cn : ℤ) ^ 2 := by
      have h1' : (1 : ℤ) ≤ Cn := by exact_mod_cast hCn_pos
      nlinarith only [h1']
    nlinarith only [hsD_eq, hA, hB]
  set EL1n : ℕ := Cn * sDn
  have hEL1n_pos : 1 ≤ EL1n := Nat.mul_pos hCn_pos hsDn_pos
  set ELn : ℕ := EL1n ^ 2 * x
  have hELn_pos : 1 ≤ ELn := Nat.mul_pos (Nat.pow_pos hEL1n_pos) (by omega)
  have hEL_eq : (ELn : ℤ) = lucasE (ALn : ℤ) (Cn : ℤ) (x : ℤ) := by
    dsimp [ELn, EL1n, lucasE, lucasD]
    rw [mul_pow, ← hsD_eq]
  rcases hFsq with ⟨sFz, hsFz⟩
  set sFn : ℕ := sFz.natAbs
  have hsF_eq : 4 * ((ALn : ℤ) ^ 2 - 4) * (ELn : ℤ) ^ 2 + 1 = (sFn : ℤ) ^ 2 := by
    have h1' : (sFn : ℤ) ^ 2 = sFz * sFz := by rw [← sq]; exact Int.natAbs_sq sFz
    rw [h1', ← hsFz, hEL_eq, ← hL_cast, ← hU_cast, ← hV_cast, ← hAL_cast, ← hC_cast]; rfl
  have hsFn_pos : 1 ≤ sFn := by
    by_contra h0
    have : sFn = 0 := by omega
    rw [this, Nat.cast_zero, zero_pow (by norm_num)] at hsF_eq
    have hA : (12 : ℤ) ≤ (ALn : ℤ) ^ 2 - 4 := by
      have h1' : (4 : ℤ) ≤ ALn := by exact_mod_cast hALn_ge4
      nlinarith only [h1']
    have hB : (0 : ℤ) ≤ (ELn : ℤ) ^ 2 := sq_nonneg _
    nlinarith only [hsF_eq, hA, hB]
  set DFn : ℕ := sDn * sFn
  have hDFn_pos : 1 ≤ DFn := Nat.mul_pos hsDn_pos hsFn_pos
  set AEn : ℕ := (ALn - 2) * ELn
  have hAEn_pos : 1 ≤ AEn := Nat.mul_pos (by omega) hELn_pos
  have hG_ge2 : 2 ≤ lucasG (ALn : ℤ) (Cn : ℤ) (x : ℤ) := by
    have hG_eq : lucasG (ALn : ℤ) (Cn : ℤ) (x : ℤ) =
        1 + (Cn : ℤ) * lucasD (ALn : ℤ) (Cn : ℤ) +
        (4 * (Cn : ℤ) * lucasD (ALn : ℤ) (Cn : ℤ) - 2 * ((ALn : ℤ) - 2)) *
        ((ALn : ℤ) ^ 2 - 4) * lucasE (ALn : ℤ) (Cn : ℤ) (x : ℤ) ^ 2 := by
      dsimp [lucasG, lucasF]; ring
    have hAL4 : (4 : ℤ) ≤ ALn := by exact_mod_cast hALn_ge4
    have hC1 : (1 : ℤ) ≤ Cn := by exact_mod_cast hCn_pos
    have hC2 : (1 : ℤ) ≤ (Cn : ℤ) ^ 2 := by nlinarith only [hC1]
    have hA2 : 0 ≤ (ALn : ℤ) ^ 2 - 4 := by nlinarith only [hAL4]
    have hD_ge : (ALn : ℤ) ^ 2 ≤ lucasD (ALn : ℤ) (Cn : ℤ) := by
      dsimp [lucasD]; nlinarith only [hA2, hC2]
    have hD_pos : (1 : ℤ) ≤ lucasD (ALn : ℤ) (Cn : ℤ) := by nlinarith only [hD_ge, hAL4]
    have hcoeff : 0 ≤ 4 * (Cn : ℤ) * lucasD (ALn : ℤ) (Cn : ℤ) - 2 * ((ALn : ℤ) - 2) := by
      nlinarith only [hC1, hD_ge, hAL4]
    have hterm : 0 ≤ (4 * (Cn : ℤ) * lucasD (ALn : ℤ) (Cn : ℤ) - 2 * ((ALn : ℤ) - 2)) *
        ((ALn : ℤ) ^ 2 - 4) * lucasE (ALn : ℤ) (Cn : ℤ) (x : ℤ) ^ 2 :=
      mul_nonneg (mul_nonneg hcoeff hA2) (sq_nonneg _)
    nlinarith only [hG_eq, hC1, hD_pos, hterm]
  set Gn : ℕ := (lucasG (ALn : ℤ) (Cn : ℤ) (x : ℤ)).toNat
  have hGn_pos : 1 ≤ Gn := by dsimp [Gn]; omega
  have hG_cast : (Gn : ℤ) = lucasG (ALn : ℤ) (Cn : ℤ) (x : ℤ) := by dsimp [Gn]; omega
  have hG_eq : (Gn : ℤ) = 1 + (Cn : ℤ) * (DFn : ℤ) ^ 2 - 2 * ((ALn : ℤ) + 2) * (AEn : ℤ) ^ 2 := by
    rw [hG_cast]
    have hDF : (DFn : ℤ) ^ 2 = lucasD (ALn : ℤ) (Cn : ℤ) * lucasF (ALn : ℤ) (Cn : ℤ) (x : ℤ) := by
      dsimp [DFn, lucasD, lucasF]
      have : (sDn : ℤ) ^ 2 * (sFn : ℤ) ^ 2 = ((sDn : ℤ) * (sFn : ℤ)) ^ 2 := by ring
      rw [← this, ← hsD_eq, ← hsF_eq, hEL_eq]
    have hAE : (AEn : ℤ) = ((ALn : ℤ) - 2) * lucasE (ALn : ℤ) (Cn : ℤ) (x : ℤ) := by
      dsimp [AEn]; rw [← hEL_eq]; zify [show 2 ≤ ALn by omega]
    dsimp [lucasG]; rw [hDF, hAE]; ring
  set Hn : ℕ := Cn + Bn * sFn ^ 2 + (2 * y - 1) * Cn * sFn ^ 2
  have hHn_pos : 1 ≤ Hn := by dsimp [Hn]; omega
  have hH_cast : (Hn : ℤ) = lucasH (ALn : ℤ) (Bn : ℤ) (Cn : ℤ) (x : ℤ) (y : ℤ) := by
    dsimp [Hn, lucasH]
    have hy1 : 1 ≤ 2 * y := by omega
    zify [hy1]
    have hF : lucasF (ALn : ℤ) (Cn : ℤ) (x : ℤ) = (sFn : ℤ) ^ 2 := by
      dsimp [lucasF]; rw [← hEL_eq, hsF_eq]
    rw [hF]
  rcases hIsq with ⟨sIz, hsIz⟩
  set sIn : ℕ := sIz.natAbs
  have hsI_eq : ((Gn : ℤ) ^ 2 - 1) * (Hn : ℤ) ^ 2 + 1 = (sIn : ℤ) ^ 2 := by
    have h1' : (sIn : ℤ) ^ 2 = sIz * sIz := by rw [← sq]; exact Int.natAbs_sq sIz
    rw [h1', ← hsIz, hG_cast, hH_cast, ← hL_cast, ← hU_cast, ← hV_cast, ← hAL_cast, ← hC_cast]; rfl
  have hsIn_pos : 1 ≤ sIn := by
    by_contra h0
    have : sIn = 0 := by omega
    rw [this, Nat.cast_zero, zero_pow (by norm_num)] at hsI_eq
    have hG1 : (0 : ℤ) ≤ (Gn : ℤ) ^ 2 - 1 := by
      have h1' : (1 : ℤ) ≤ Gn := by exact_mod_cast hGn_pos
      nlinarith only [h1']
    have hH2 : (0 : ℤ) ≤ (Hn : ℤ) ^ 2 := sq_nonneg _
    nlinarith only [hsI_eq, hG1, hH2]
  have hineq' : 4 * ((Cn : ℤ) - (Kn : ℤ) * (Ln : ℤ)) ^ 2 < (Kn : ℤ) ^ 2 := by
    rw [← hL_cast, ← hU_cast, ← hV_cast, ← hT1L_cast, ← hK_cast, ← hAL_cast, ← hC_cast] at hineq
    simp only [Nat.cast_one, one_pow, mul_one] at hineq
    have hsq : 0 ≤ ((Cn : ℤ) - (Kn : ℤ) * (Ln : ℤ)) ^ 2 := sq_nonneg _
    nlinarith only [hineq, hsq]
  set r_ineq : ℕ := ((Kn : ℤ) ^ 2 - 4 * ((Cn : ℤ) - (Kn : ℤ) * (Ln : ℤ)) ^ 2).toNat
  have hr_ineq_pos : 1 ≤ r_ineq := by dsimp [r_ineq]; omega
  have hr_ineq_eq : (Kn : ℤ) ^ 2 - 4 * ((Cn : ℤ) - (Kn : ℤ) * (Ln : ℤ)) ^ 2 = (r_ineq : ℤ) := by
    dsimp [r_ineq]; omega
  have hCn_ge_W : (N : ℤ) * (w : ℤ) ≤ (Cn : ℤ) := by
    set aA : ℤ := (Ln : ℤ) * (Xn : ℤ) * ((Vn : ℤ) + 1)
    have hAL_even : (ALn : ℤ) = 2 * aA := by rw [hAL_cast, hU_cast]; dsimp [aA]; ring
    have haA_ge2 : 2 ≤ aA := by
      have h1' : (1 : ℤ) ≤ Ln := by exact_mod_cast hLn_pos
      have h2' : (1 : ℤ) ≤ Xn := by exact_mod_cast (by omega : 1 ≤ Xn)
      have h3' : (4 : ℤ) ≤ Vn := by exact_mod_cast hVn_pos
      have h12 : (1 : ℤ) ≤ (Ln : ℤ) * (Xn : ℤ) := by nlinarith only [h1', h2']
      dsimp [aA]; nlinarith only [h12, h3']
    have hDFI_sq : IsSquare (lucasD (2 * aA) (Cn : ℤ) * lucasF (2 * aA) (Cn : ℤ) (x : ℤ) *
        lucasI (2 * aA) Bn (Cn : ℤ) (x : ℤ) (y : ℤ)) := by
      rw [← hAL_even]
      refine ⟨(sDn : ℤ) * (sFn : ℤ) * (sIn : ℤ), ?_⟩
      have hD' : lucasD (ALn : ℤ) (Cn : ℤ) = (sDn : ℤ) ^ 2 := hsD_eq
      have hF' : lucasF (ALn : ℤ) (Cn : ℤ) (x : ℤ) = (sFn : ℤ) ^ 2 := by
        dsimp [lucasF]; rw [← hEL_eq, hsF_eq]
      have hI' : lucasI (ALn : ℤ) Bn (Cn : ℤ) (x : ℤ) (y : ℤ) = (sIn : ℤ) ^ 2 := by
        dsimp [lucasI]; rw [← hG_cast, ← hH_cast, hsI_eq]
      rw [hD', hF', hI']; ring
    have hC_pell : (Cn : ℤ) = pellY aA Bn :=
      lemma_4_3_backward haA_ge2 (by dsimp [Bn]; omega) (by exact_mod_cast (by dsimp [Cn]; omega : Bn ≤ Cn))
        (by omega) (by omega) hDFI_sq
    have hlo := (pellY_bounds haA_ge2 (2 * Xn)).1
    rw [← hC_pell] at hlo
    have h2a_ge4 : (4 : ℤ) ≤ 2 * aA - 1 := by
      have h10 : (10 : ℤ) ≤ ALn := by
        have h2U : 2 ≤ Un := by
          dsimp [Un]; rw [mul_assoc]
          exact Nat.le_mul_of_pos_right 2 (Nat.mul_pos hLn_pos (by omega))
        have h10n : 10 ≤ ALn := by
          dsimp [ALn]
          calc 10 = 2 * 5 := by norm_num
            _ ≤ Un * (Vn + 1) := Nat.mul_le_mul h2U (by omega)
        exact_mod_cast h10n
      omega
    have hpow1 : (4 : ℤ) ^ (2 * Xn) ≤ (2 * aA - 1) ^ (2 * Xn) :=
      pow_le_pow_left₀ (by norm_num) h2a_ge4 (2 * Xn)
    have hpow2 : (2 : ℤ) ^ Bn ≤ (4 : ℤ) ^ (2 * Xn) := by
      have h1' : (4 : ℤ) ^ (2 * Xn) = (2 : ℤ) ^ (4 * Xn) := by
        rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul]; ring
      rw [h1']
      exact pow_le_pow_right₀ (by norm_num) (by dsimp [Bn]; omega)
    have hW_eq : (N : ℤ) * (w : ℤ) = (2 : ℤ) ^ Bn := by exact_mod_cast hNw_pow
    linarith only [hlo, hpow1, hpow2, hW_eq]
  rcases hdiv with ⟨q_div_z, hq_div_z⟩
  rw [← hL_cast, ← hU_cast, ← hV_cast, ← hAL_cast, ← hC_cast] at hq_div_z
  have hq_div_pos_z : 1 ≤ q_div_z := by
    have hW_pos : (1 : ℤ) ≤ (N : ℤ) * (w : ℤ) := by
      have : 1 ≤ N * w := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast this
    have hAL_pos : (1 : ℤ) ≤ 2 * (ALn : ℤ) - 5 := by
      have : (4 : ℤ) ≤ ALn := by exact_mod_cast hALn_ge4
      omega
    have hnum_pos : (1 : ℤ) ≤ 3 * ((N : ℤ) * (w : ℤ)) * (Cn : ℤ) - 2 * (((N : ℤ) * (w : ℤ)) ^ 2 - 1) := by
      nlinarith only [hCn_ge_W, hW_pos]
    nlinarith only [hq_div_z, hAL_pos, hnum_pos]
  set q_div : ℕ := q_div_z.toNat
  have hq_div_pos : 1 ≤ q_div := by dsimp [q_div]; omega
  have hq_div_eq : 3 * (N : ℤ) * (w : ℤ) * (Cn : ℤ) - 2 * ((N : ℤ) ^ 2 * (w : ℤ) ^ 2 - 1) =
      (2 * (ALn : ℤ) - 5) * (q_div : ℤ) := by
    have : (q_div : ℤ) = q_div_z := by dsimp [q_div]; omega
    rw [this]; linarith only [hq_div_z]
  have hN_pos : 0 < N := by omega
  refine ⟨l, Ln, Un, w, Vn, T1Ln, k, Kn, sKn, ALn, h, Cn, q_div, r_ineq, sDn, EL1n, x, ELn,
    sFn, DFn, AEn, Gn, y, Hn, sIn,
    lt_of_lt_of_le hN_pos hl_N, hLn_pos, hUn_pos, lt_of_lt_of_le hN_pos hw_N,
    lt_of_lt_of_le (by norm_num) hVn_pos, lt_of_lt_of_le (by norm_num) hT1Ln_ge4,
    lt_of_lt_of_le hN_pos hk_N, hKn_pos, hsKn_pos, lt_of_lt_of_le (by norm_num) hALn_ge4,
    lt_of_lt_of_le hN_pos hh_N, hCn_pos, hq_div_pos, hr_ineq_pos, hsDn_pos, hEL1n_pos,
    lt_of_lt_of_le hN_pos hx_N, hELn_pos, hsFn_pos, hDFn_pos, hAEn_pos, hGn_pos,
    lt_of_lt_of_le hN_pos hy_N, hHn_pos, hsIn_pos,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [Ln]; ring
  · dsimp [Un, Xn]; rw [Nat.cast_sub (by omega : 1 ≤ N)]; push_cast; ring
  · dsimp [Vn]; ring
  · dsimp [T1Ln]; ring
  · rw [hK_cast, hT1L_cast]; dsimp [Xn]; rw [Nat.cast_sub (by omega : 1 ≤ N)]; push_cast; ring
  · linarith only [hsK_eq]
  · rw [hAL_cast]; ring
  · rw [hC_cast]; dsimp [Bn, Xn]; rw [Nat.cast_sub (by omega : 1 ≤ N)]; push_cast; ring
  · linarith only [hq_div_eq]
  · linarith only [hr_ineq_eq]
  · linarith only [hsD_eq]
  · dsimp [EL1n]; ring
  · dsimp [ELn]; ring
  · linarith only [hsF_eq]
  · dsimp [DFn]; ring
  · dsimp [AEn]; rw [Nat.cast_sub (by omega : 2 ≤ ALn)]; push_cast; ring
  · linarith only [hG_eq]
  · dsimp [Hn, Bn, Xn]
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * y), Nat.cast_sub (by omega : 1 ≤ N)]
    push_cast; ring
  · linarith only [hsI_eq]

/-- Helper for `divisorSumPoly58_pos_forward`: verify `eq58` indices 25..43 in a clean context. -/
private lemma eval_eq58_group3_of_eqs {n c : ℕ} {vec : Fin 58 → ℕ}
    (he25 : (vec 34 : ℤ) - (vec 33 : ℤ) * (vec 31 : ℤ) ^ 2 = 0)
    (he26 : (vec 35 : ℤ) - 2 * (vec 34 : ℤ) * ((vec 31 : ℤ) - 1) * (vec 32 : ℤ) = 0)
    (he27 : (vec 37 : ℤ) - 4 * (vec 36 : ℤ) * (vec 31 : ℤ) ^ 2 = 0)
    (he28 : (vec 38 : ℤ) - (vec 35 : ℤ) ^ 2 * (vec 37 : ℤ) = 0)
    (he29 : (vec 40 : ℤ) - (((vec 31 : ℤ) - 1) * (vec 32 : ℤ) + 1 + (vec 39 : ℤ) * ((vec 38 : ℤ) - 2)) = 0)
    (he30 : ((vec 38 : ℤ) ^ 2 - 4) * (vec 40 : ℤ) ^ 2 + 4 - (vec 41 : ℤ) ^ 2 = 0)
    (he31 : (vec 42 : ℤ) - (vec 35 : ℤ) * ((vec 37 : ℤ) + 1) = 0)
    (he32 : (vec 44 : ℤ) - (2 * ((vec 31 : ℤ) - 1) * (vec 32 : ℤ) + 1 + ((vec 42 : ℤ) - 2) * (vec 43 : ℤ)) = 0)
    (he33 : 3 * (vec 31 : ℤ) * (vec 36 : ℤ) * (vec 44 : ℤ) - 2 * ((vec 31 : ℤ) ^ 2 * (vec 36 : ℤ) ^ 2 - 1) -
      (2 * (vec 42 : ℤ) - 5) * (vec 45 : ℤ) = 0)
    (he34 : (vec 40 : ℤ) ^ 2 - 4 * ((vec 44 : ℤ) - (vec 40 : ℤ) * (vec 34 : ℤ)) ^ 2 - (vec 46 : ℤ) = 0)
    (he35 : ((vec 42 : ℤ) ^ 2 - 4) * (vec 44 : ℤ) ^ 2 + 4 - (vec 47 : ℤ) ^ 2 = 0)
    (he36 : (vec 48 : ℤ) - (vec 44 : ℤ) * (vec 47 : ℤ) = 0)
    (he37 : (vec 50 : ℤ) - (vec 48 : ℤ) ^ 2 * (vec 49 : ℤ) = 0)
    (he38 : 4 * ((vec 42 : ℤ) ^ 2 - 4) * (vec 50 : ℤ) ^ 2 + 1 - (vec 51 : ℤ) ^ 2 = 0)
    (he39 : (vec 52 : ℤ) - (vec 47 : ℤ) * (vec 51 : ℤ) = 0)
    (he40 : (vec 53 : ℤ) - ((vec 42 : ℤ) - 2) * (vec 50 : ℤ) = 0)
    (he41 : (vec 54 : ℤ) - (1 + (vec 44 : ℤ) * (vec 52 : ℤ) ^ 2 - 2 * ((vec 42 : ℤ) + 2) * (vec 53 : ℤ) ^ 2) = 0)
    (he42 : (vec 56 : ℤ) - ((vec 44 : ℤ) + (2 * ((vec 31 : ℤ) - 1) * (vec 32 : ℤ) + 1) * (vec 51 : ℤ) ^ 2 +
      (2 * (vec 55 : ℤ) - 1) * (vec 44 : ℤ) * (vec 51 : ℤ) ^ 2) = 0)
    (he43 : ((vec 54 : ℤ) ^ 2 - 1) * (vec 56 : ℤ) ^ 2 + 1 - (vec 57 : ℤ) ^ 2 = 0)
    (idx : Fin 44) (hge : 25 ≤ idx.1) :
    eval (valuesWithWitnesses n c vec) (eq58 idx) = 0 := by
  rcases idx with ⟨i, hi⟩
  unfold eq58; dsimp only at hge ⊢
  interval_cases i <;>
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, eval_wPos]
  · exact he25
  · exact he26
  · exact he27
  · exact he28
  · exact he29
  · exact he30
  · exact he31
  · exact he32
  · exact he33
  · exact he34
  · exact he35
  · exact he36
  · exact he37
  · exact he38
  · exact he39
  · exact he40
  · exact he41
  · exact he42
  · exact he43

/-- Forward direction of `divisorSumPoly58_pos_iff`. -/
private theorem divisorSumPoly58_pos_forward {n c : ℕ} (hn : 0 < n) (hc : c = ∑ d ∈ n.divisors, d) :
    ∃ x : Fin 58 → ℕ, (∀ i, 0 < x i) ∧ MvPolynomial.eval (valuesWithWitnesses n c x) divisorSumPoly58 = 0 := by
  obtain ⟨m0, P1, q1, P2, q2, E1, A0, E, A, J, K0, V1, Uend, V2, Gamma, VGamma, Y, V3,
    D, VD, V4, q, tau, s_tc, e2,
    hm0, hP1_pos, hq1_pos, hP2_pos, hq2_pos, hE1_pos, hA0_pos, hE_pos, hA_pos, hJ_pos, hK0_pos,
    hD_pos, htau_pos, hs_tc_pos, hP2_pow2,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := divisor_sum_baseB_forward hn hc
  set M := n + m0
  have hbounds := pack10_bounds_lt_P2 hn hm0 hq1_pos hq2_pos hE1_pos hA0_pos
    h1 h2 h3 h4 h5 h7 h8 h9 h10 h12 h13 h14
  obtain ⟨hP2_ge6, hA_le_E, hGamma_le_E,
    ⟨hJ_lt, hK0_lt, hV1_lt, hGamma_lt, hV2_lt, hY_lt, hV3_lt, hD_lt, hUend_lt, hV4_lt⟩,
    ⟨hME1_lt, hMA0_lt, hME_lt, hEA_lt, hMEA_lt, hMGamma_lt, hMEGamma_lt, hA_lt, hMVD_lt, hMA_lt⟩⟩ := hbounds
  set S0 : ℕ := J + K0 * P2 + V1 * P2 ^ 2 + Gamma * P2 ^ 3
  set S1 : ℕ := V2 + Y * P2 + V3 * P2 ^ 2 + D * P2 ^ 3
  set S2 : ℕ := Uend + V4 * P2
  set T0 : ℕ := (P2 - 1 - M * E1) + (P2 - 1 - M * A0) * P2 +
    (P2 - 1 - M * E) * P2 ^ 2 + (P2 - 1 - (E - A)) * P2 ^ 3
  set T1 : ℕ := (P2 - 1 - M * (E - A)) + (P2 - 1 - M * Gamma) * P2 +
    (P2 - 1 - M * (E - Gamma)) * P2 ^ 2 + (P2 - 1 - A) * P2 ^ 3
  set T2 : ℕ := (P2 - 1 - M * VD) + (P2 - 1 - M * A) * P2
  set Q4 : ℕ := P2 ^ 4
  set N : ℕ := Q4 ^ 2 * P2 ^ 2
  set S : ℕ := S0 + S1 * Q4 + S2 * Q4 ^ 2
  set T : ℕ := T0 + T1 * Q4 + T2 * Q4 ^ 2
  set R : ℕ := (S + T + 1) * N + T + 1
  have hN_pow2 : N = 2 ^ (10 * e2) := by
    dsimp [N, Q4]; rw [hP2_pow2]; rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  have hN_ge : 6 ≤ N := by
    have h1' : P2 ≤ Q4 := by dsimp [Q4]; exact Nat.le_self_pow (by norm_num) P2
    have h2' : Q4 ≤ Q4 ^ 2 := Nat.le_self_pow (by norm_num) Q4
    have h3' : 1 ≤ P2 ^ 2 := Nat.one_le_pow 2 P2 (by omega)
    have h4' : Q4 ^ 2 ≤ N := by dsimp [N]; exact Nat.le_mul_of_pos_right (Q4 ^ 2) h3'
    omega
  have hS_lt_N : S < N :=
    pack10_ST_lt_N hJ_lt hK0_lt hV1_lt hGamma_lt hV2_lt hY_lt hV3_lt hD_lt hUend_lt hV4_lt
  have hT_lt_N : T < N :=
    pack10_ST_lt_N (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have hNoCarry : NoCarry S T := by
    have hpack := @noCarry_pack10 e2 J K0 V1 Gamma V2 Y V3 D Uend V4
      (M * E1) (M * A0) (M * E) (E - A) (M * (E - A)) (M * Gamma) (M * (E - Gamma)) A (M * VD) (M * A)
      (hP2_pow2 ▸ hJ_lt) (hP2_pow2 ▸ hK0_lt) (hP2_pow2 ▸ hV1_lt) (hP2_pow2 ▸ hGamma_lt)
      (hP2_pow2 ▸ hV2_lt) (hP2_pow2 ▸ hY_lt) (hP2_pow2 ▸ hV3_lt) (hP2_pow2 ▸ hD_lt)
      (hP2_pow2 ▸ hUend_lt) (hP2_pow2 ▸ hV4_lt)
      (hP2_pow2 ▸ hME1_lt) (hP2_pow2 ▸ hMA0_lt) (hP2_pow2 ▸ hME_lt) (hP2_pow2 ▸ hEA_lt)
      (hP2_pow2 ▸ hMEA_lt) (hP2_pow2 ▸ hMGamma_lt) (hP2_pow2 ▸ hMEGamma_lt) (hP2_pow2 ▸ hA_lt)
      (hP2_pow2 ▸ hMVD_lt) (hP2_pow2 ▸ hMA_lt)
    dsimp only at hpack
    rw [← hP2_pow2] at hpack
    exact hpack.mpr ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩
  have hN2_dvd : N ^ 2 ∣ Nat.choose (2 * ((N - 1) * R)) ((N - 1) * R) := by
    have h22 := lemma_2_2 (m := 10 * e2) (S := S) (T := T)
      (by rwa [← hN_pow2]) (by rwa [← hN_pow2])
    rw [← hN_pow2] at h22
    exact h22.mp hNoCarry
  have hR_pos : 1 ≤ R := by dsimp [R]; omega
  have hN_le_R : N ≤ R := by
    dsimp [R]
    have : 1 * N ≤ (S + T + 1) * N := Nat.mul_le_mul_right N (by omega)
    omega
  obtain ⟨l, Ln, Un, w, Vn, T1Ln, k, Kn, sKn, ALn, h, Cn, q_div, r_ineq, sDn, EL1n, x, ELn,
    sFn, DFn, AEn, Gn, y, Hn, sIn,
    hl_pos, hLn_pos, hUn_pos, hw_pos, hVn_pos, hT1Ln_pos, hk_pos, hKn_pos, hsKn_pos,
    hALn_pos, hh_pos, hCn_pos, hq_div_pos, hr_ineq_pos, hsDn_pos, hEL1n_pos, hx_pos,
    hELn_pos, hsFn_pos, hDFn_pos, hAEn_pos, hGn_pos, hy_pos, hHn_pos, hsIn_pos,
    he25, he26, he27, he28, he29, he30, he31, he32, he33, he34, he35, he36, he37, he38,
    he39, he40, he41, he42, he43⟩ :=
    exists_lucas_witnesses_of_dvd hN_ge hN_pow2 hN_le_R hN2_dvd
  have he19 : (T0 : ℤ) - (((P2 : ℤ) - 1 - ((n : ℤ) + m0) * E1) +
      ((P2 : ℤ) - 1 - ((n : ℤ) + m0) * A0) * P2 +
      ((P2 : ℤ) - 1 - ((n : ℤ) + m0) * E) * P2 ^ 2 +
      ((P2 : ℤ) - 1 - (E - A)) * P2 ^ 3) = 0 := by
    dsimp [T0]
    rw [Nat.cast_sub (Nat.le_sub_one_of_lt hME1_lt), Nat.cast_sub (Nat.le_sub_one_of_lt hMA0_lt),
      Nat.cast_sub (Nat.le_sub_one_of_lt hME_lt), Nat.cast_sub (Nat.le_sub_one_of_lt hEA_lt),
      Nat.cast_sub hP2_pos, Nat.cast_sub hA_le_E]
    push_cast; ring
  have he20 : (T1 : ℤ) - (((P2 : ℤ) - 1 - ((n : ℤ) + m0) * (E - A)) +
      ((P2 : ℤ) - 1 - ((n : ℤ) + m0) * Gamma) * P2 +
      ((P2 : ℤ) - 1 - ((n : ℤ) + m0) * (E - Gamma)) * P2 ^ 2 +
      ((P2 : ℤ) - 1 - A) * P2 ^ 3) = 0 := by
    dsimp [T1]
    rw [Nat.cast_sub (Nat.le_sub_one_of_lt hMEA_lt), Nat.cast_sub (Nat.le_sub_one_of_lt hMGamma_lt),
      Nat.cast_sub (Nat.le_sub_one_of_lt hMEGamma_lt), Nat.cast_sub (Nat.le_sub_one_of_lt hA_lt),
      Nat.cast_sub hP2_pos]
    push_cast
    rw [Nat.cast_sub hA_le_E, Nat.cast_sub hGamma_le_E]
    ring
  have he21 : (T2 : ℤ) - (((P2 : ℤ) - 1 - ((n : ℤ) + m0) * VD) +
      ((P2 : ℤ) - 1 - ((n : ℤ) + m0) * A) * P2) = 0 := by
    dsimp [T2]
    rw [Nat.cast_sub (Nat.le_sub_one_of_lt hMVD_lt), Nat.cast_sub (Nat.le_sub_one_of_lt hMA_lt),
      Nat.cast_sub hP2_pos]
    push_cast; ring
  have he24 : (R : ℤ) - (((S0 : ℤ) + S1 * Q4 + S2 * Q4 ^ 2 + T0 + T1 * Q4 + T2 * Q4 ^ 2 + 1) * N +
      T0 + T1 * Q4 + T2 * Q4 ^ 2 + 1) = 0 := by
    dsimp [R, S, T]; ring
  have hQ4_pos : 0 < Q4 := Nat.pow_pos hP2_pos
  have hN_pos : 0 < N := by omega
  have hS0 : (S0 : ℤ) - (J + K0 * P2 + V1 * P2 ^ 2 + Gamma * P2 ^ 3) = 0 := by
    dsimp [S0]; ring
  have hS1 : (S1 : ℤ) - (V2 + Y * P2 + V3 * P2 ^ 2 + D * P2 ^ 3) = 0 := by
    dsimp [S1]; ring
  have hS2 : (S2 : ℤ) - (Uend + V4 * P2) = 0 := by
    dsimp [S2]; ring
  have hQ4_eq : (Q4 : ℤ) - (P2 : ℤ) ^ 4 = 0 := by
    dsimp [Q4]; ring
  have hN_eq : (N : ℤ) - (Q4 : ℤ) ^ 2 * P2 ^ 2 = 0 := by
    dsimp [N]; ring
  clear hP2_ge6 hA_le_E hGamma_le_E hJ_lt hK0_lt hV1_lt hGamma_lt hV2_lt hY_lt hV3_lt
    hD_lt hUend_lt hV4_lt hME1_lt hMA0_lt hME_lt hEA_lt hMEA_lt hMGamma_lt hMEGamma_lt hA_lt
    hMVD_lt hMA_lt hP2_pow2 hN_pow2 hN_ge hS_lt_N hT_lt_N hNoCarry hN2_dvd hN_le_R
    hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9
  clear_value S0 S1 S2 T0 T1 T2 Q4 N S T R
  clear S T
  dsimp only [M] at h1 h3 h7 h11 h15
  let vec : Fin 58 → ℕ := fun i =>
    if i.1 < 32 then
      if i.1 < 16 then
        if i.1 < 8 then
          match i.1 with
          | 0 => m0 | 1 => P1 | 2 => q1 | 3 => P2 | 4 => q2 | 5 => E1 | 6 => A0 | _ => E
        else
          match i.1 - 8 with
          | 0 => A | 1 => J | 2 => K0 | 3 => V1 + 1 | 4 => Uend + 1 | 5 => V2 + 1
          | 6 => Gamma + 1 | _ => VGamma + 1
      else
        if i.1 < 24 then
          match i.1 - 16 with
          | 0 => Y + 1 | 1 => V3 + 1 | 2 => D | 3 => VD + 1 | 4 => V4 + 1 | 5 => q + 1
          | 6 => tau | _ => s_tc
        else
          match i.1 - 24 with
          | 0 => S0 + 1 | 1 => S1 + 1 | 2 => S2 + 1 | 3 => T0 + 1 | 4 => T1 + 1
          | 5 => T2 + 1 | 6 => Q4 | _ => N
    else
      if i.1 < 48 then
        if i.1 < 40 then
          match i.1 - 32 with
          | 0 => R | 1 => l | 2 => Ln | 3 => Un | 4 => w | 5 => Vn | 6 => T1Ln | _ => k
        else
          match i.1 - 40 with
          | 0 => Kn | 1 => sKn | 2 => ALn | 3 => h | 4 => Cn | 5 => q_div
          | 6 => r_ineq | _ => sDn
      else
        match i.1 - 48 with
        | 0 => EL1n | 1 => x | 2 => ELn | 3 => sFn | 4 => DFn | 5 => AEn
        | 6 => Gn | 7 => y | 8 => Hn | _ => sIn
  have hv0 : vec 0 = m0 := rfl; have hv1 : vec 1 = P1 := rfl; have hv2 : vec 2 = q1 := rfl
  have hv3 : vec 3 = P2 := rfl; have hv4 : vec 4 = q2 := rfl; have hv5 : vec 5 = E1 := rfl
  have hv6 : vec 6 = A0 := rfl; have hv7 : vec 7 = E := rfl; have hv8 : vec 8 = A := rfl
  have hv9 : vec 9 = J := rfl; have hv10 : vec 10 = K0 := rfl; have hv11 : vec 11 = V1 + 1 := rfl
  have hv12 : vec 12 = Uend + 1 := rfl; have hv13 : vec 13 = V2 + 1 := rfl
  have hv14 : vec 14 = Gamma + 1 := rfl; have hv15 : vec 15 = VGamma + 1 := rfl
  have hv16 : vec 16 = Y + 1 := rfl; have hv17 : vec 17 = V3 + 1 := rfl; have hv18 : vec 18 = D := rfl
  have hv19 : vec 19 = VD + 1 := rfl; have hv20 : vec 20 = V4 + 1 := rfl; have hv21 : vec 21 = q + 1 := rfl
  have hv22 : vec 22 = tau := rfl; have hv23 : vec 23 = s_tc := rfl
  have hv24 : vec 24 = S0 + 1 := rfl; have hv25 : vec 25 = S1 + 1 := rfl; have hv26 : vec 26 = S2 + 1 := rfl
  have hv27 : vec 27 = T0 + 1 := rfl; have hv28 : vec 28 = T1 + 1 := rfl; have hv29 : vec 29 = T2 + 1 := rfl
  have hv30 : vec 30 = Q4 := rfl; have hv31 : vec 31 = N := rfl; have hv32 : vec 32 = R := rfl
  have hv33 : vec 33 = l := rfl; have hv34 : vec 34 = Ln := rfl; have hv35 : vec 35 = Un := rfl
  have hv36 : vec 36 = w := rfl; have hv37 : vec 37 = Vn := rfl; have hv38 : vec 38 = T1Ln := rfl
  have hv39 : vec 39 = k := rfl; have hv40 : vec 40 = Kn := rfl; have hv41 : vec 41 = sKn := rfl
  have hv42 : vec 42 = ALn := rfl; have hv43 : vec 43 = h := rfl; have hv44 : vec 44 = Cn := rfl
  have hv45 : vec 45 = q_div := rfl; have hv46 : vec 46 = r_ineq := rfl; have hv47 : vec 47 = sDn := rfl
  have hv48 : vec 48 = EL1n := rfl; have hv49 : vec 49 = x := rfl; have hv50 : vec 50 = ELn := rfl
  have hv51 : vec 51 = sFn := rfl; have hv52 : vec 52 = DFn := rfl; have hv53 : vec 53 = AEn := rfl
  have hv54 : vec 54 = Gn := rfl; have hv55 : vec 55 = y := rfl; have hv56 : vec 56 = Hn := rfl
  have hv57 : vec 57 = sIn := rfl
  have hvec_pos : ∀ i : Fin 58, 0 < vec i := by
    intro ⟨i, hi⟩
    interval_cases i
    · exact hm0
    · exact hP1_pos
    · exact hq1_pos
    · exact hP2_pos
    · exact hq2_pos
    · exact hE1_pos
    · exact hA0_pos
    · exact hE_pos
    · exact hA_pos
    · exact hJ_pos
    · exact hK0_pos
    · exact Nat.succ_pos _
    · exact Nat.succ_pos _
    · exact Nat.succ_pos _
    · exact Nat.succ_pos _
    · exact Nat.succ_pos _
    · exact Nat.succ_pos _
    · exact Nat.succ_pos _
    · exact hD_pos
    · exact Nat.succ_pos _
    · exact Nat.succ_pos _
    · exact Nat.succ_pos _
    · exact htau_pos
    · exact hs_tc_pos
    · exact Nat.succ_pos _
    · exact Nat.succ_pos _
    · exact Nat.succ_pos _
    · exact Nat.succ_pos _
    · exact Nat.succ_pos _
    · exact Nat.succ_pos _
    · exact hQ4_pos
    · exact hN_pos
    · exact hR_pos
    · exact hl_pos
    · exact hLn_pos
    · exact hUn_pos
    · exact hw_pos
    · exact hVn_pos
    · exact hT1Ln_pos
    · exact hk_pos
    · exact hKn_pos
    · exact hsKn_pos
    · exact hALn_pos
    · exact hh_pos
    · exact hCn_pos
    · exact hq_div_pos
    · exact hr_ineq_pos
    · exact hsDn_pos
    · exact hEL1n_pos
    · exact hx_pos
    · exact hELn_pos
    · exact hsFn_pos
    · exact hDFn_pos
    · exact hAEn_pos
    · exact hGn_pos
    · exact hy_pos
    · exact hHn_pos
    · exact hsIn_pos
  clear_value vec
  refine ⟨vec, hvec_pos, ?_⟩
  rw [eval_divisorSumPoly58_eq_zero_iff]
  intro idx
  by_cases hge : 25 ≤ idx.1
  · exact eval_eq58_group3_of_eqs
      (by rw [hv34, hv33, hv31]; exact he25)
      (by rw [hv35, hv34, hv31, hv32]; exact he26)
      (by rw [hv37, hv36, hv31]; exact he27)
      (by rw [hv38, hv35, hv37]; exact he28)
      (by rw [hv40, hv31, hv32, hv39, hv38]; exact he29)
      (by rw [hv38, hv40, hv41]; exact he30)
      (by rw [hv42, hv35, hv37]; exact he31)
      (by rw [hv44, hv31, hv32, hv42, hv43]; exact he32)
      (by rw [hv31, hv36, hv44, hv42, hv45]; exact he33)
      (by rw [hv40, hv44, hv34, hv46]; exact he34)
      (by rw [hv42, hv44, hv47]; exact he35)
      (by rw [hv48, hv44, hv47]; exact he36)
      (by rw [hv50, hv48, hv49]; exact he37)
      (by rw [hv42, hv50, hv51]; exact he38)
      (by rw [hv52, hv47, hv51]; exact he39)
      (by rw [hv53, hv42, hv50]; exact he40)
      (by rw [hv54, hv44, hv52, hv42, hv53]; exact he41)
      (by rw [hv56, hv44, hv31, hv32, hv51, hv55]; exact he42)
      (by rw [hv54, hv56, hv57]; exact he43)
      idx hge
  · rcases idx with ⟨i, hi⟩
    dsimp only at hge
    unfold eq58; dsimp only
    interval_cases i <;>
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_one,
        eval_vN, eval_vC, eval_wPos, eval_wNat _ _ _ hvec_pos,
        hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15,
        hv16, hv17, hv18, hv19, hv20, hv21, hv22, hv23, hv24, hv25, hv26, hv27, hv28, hv29,
        hv30, hv31, hv32, Nat.add_sub_cancel]
    · zify at h1; linarith only [h1]
    · zify at h2; linarith only [h2]
    · zify at h3; linarith only [h3]
    · zify [hP1_pos] at h4; linarith only [h4]
    · zify at h5; linarith only [h5]
    · zify at h6; linarith only [h6]
    · zify at h7; have h0 : (2 * ((n : ℤ) + m0) + 1) * J + E1 - (n * P1 + 1) = 0 := by linarith only [h7]
      rw [h0, mul_zero]
    · zify [hP1_pos] at h8; have h0 : ((P1 : ℤ) - 1) * K0 + A0 - n * P2 = 0 := by linarith only [h8]
      rw [h0, mul_zero]
    · zify at h9; linarith only [h9]
    · zify at h10; linarith only [h10]
    · zify at h11; linarith only [h11]
    · zify at h12; linarith only [h12]
    · zify at h13; linarith only [h13]
    · zify at h14; linarith only [h14]
    · zify [hP1_pos] at h15
      have h0 : (2 * ((n : ℤ) + m0) + 2) * D - (q * ((P1 : ℤ) - 1) ^ 2 + c * ((P1 : ℤ) - 1) + tau) = 0 := by
        linarith only [h15]
      rw [h0, mul_zero]
    · zify at h16; have h0 : (tau : ℤ) + c + s_tc + 1 - P1 = 0 := by linarith only [h16]
      rw [h0, mul_zero]
    · exact hS0
    · exact hS1
    · exact hS2
    · exact he19
    · exact he20
    · exact he21
    · exact hQ4_eq
    · exact hN_eq
    · exact he24

/-- Group-3 backward helper: extract `N = 2^mN` and `N^2 ∣ choose(2*(N-1)*R, (N-1)*R)` from `eq58` 25..43. -/
private theorem unpack_eq58_group3 {n c : ℕ} {vec : Fin 58 → ℕ} (hvec_pos : ∀ i, 0 < vec i)
    (heval : ∀ idx : Fin 44, eval (valuesWithWitnesses n c vec) (eq58 idx) = 0)
    (hN_ge256 : 256 ≤ vec 31) (hR_geN : vec 31 ≤ vec 32) :
    (∃ mN : ℕ, vec 31 = 2 ^ mN) ∧
      (vec 31) ^ 2 ∣ Nat.choose (2 * ((vec 31 - 1) * vec 32)) ((vec 31 - 1) * vec 32) := by
  have e25 := heval ⟨25, by omega⟩; have e26 := heval ⟨26, by omega⟩
  have e27 := heval ⟨27, by omega⟩; have e28 := heval ⟨28, by omega⟩
  have e29 := heval ⟨29, by omega⟩; have e30 := heval ⟨30, by omega⟩
  have e31 := heval ⟨31, by omega⟩; have e32 := heval ⟨32, by omega⟩
  have e33 := heval ⟨33, by omega⟩; have e34 := heval ⟨34, by omega⟩
  have e35 := heval ⟨35, by omega⟩; have e36 := heval ⟨36, by omega⟩
  have e37 := heval ⟨37, by omega⟩; have e38 := heval ⟨38, by omega⟩
  have e39 := heval ⟨39, by omega⟩; have e40 := heval ⟨40, by omega⟩
  have e41 := heval ⟨41, by omega⟩; have e42 := heval ⟨42, by omega⟩
  have e43 := heval ⟨43, by omega⟩
  simp only [eq58, map_sub, map_add, map_mul, map_pow, map_ofNat, map_one,
    eval_wPos] at e25 e26 e27 e28 e29 e30 e31 e32 e33 e34 e35 e36 e37 e38 e39 e40 e41 e42 e43
  set N := vec 31; set R := vec 32
  set l := vec 33; set Ln := vec 34; set Un := vec 35; set w := vec 36; set Vn := vec 37
  set T1Ln := vec 38; set k := vec 39; set Kn := vec 40; set sKn := vec 41
  set ALn := vec 42; set h := vec 43; set Cn := vec 44; set q_div := vec 45
  set r_ineq := vec 46; set sDn := vec 47; set EL1n := vec 48; set x := vec 49
  set ELn := vec 50; set sFn := vec 51; set DFn := vec 52; set AEn := vec 53
  set Gn := vec 54; set y := vec 55; set Hn := vec 56; set sIn := vec 57
  have hl_pos : 1 ≤ l := hvec_pos 33
  have hw_pos : 1 ≤ w := hvec_pos 36
  have hk_pos : 1 ≤ k := hvec_pos 39
  have hh_pos : 1 ≤ h := hvec_pos 43
  have hr_pos : 1 ≤ r_ineq := hvec_pos 46
  have hx_pos : 1 ≤ x := hvec_pos 49
  have hy_pos : 1 ≤ y := hvec_pos 55
  set Xn : ℕ := (N - 1) * R
  have hXn_ge3N : 3 * N ≤ Xn := by
    dsimp [Xn]
    calc 3 * N ≤ (N - 1) * N := Nat.mul_le_mul_right N (by omega)
      _ ≤ (N - 1) * R := Nat.mul_le_mul_left (N - 1) hR_geN
  have hN2_geN : N ≤ N ^ 2 := Nat.le_self_pow (by norm_num) N
  have hN2_ge256 : 256 ≤ N ^ 2 := le_trans hN_ge256 hN2_geN
  have hN1 : 1 ≤ N := by omega
  have hL_eq : (Ln : ℤ) = (l : ℤ) * ((N ^ 2 : ℕ) : ℤ) := by push_cast; linarith only [e25]
  have hU_eq : (Un : ℤ) = 2 * (Ln : ℤ) * (Xn : ℤ) := by
    dsimp [Xn]; rw [Nat.cast_sub hN1]; push_cast; linarith only [e26]
  have hV_eq : (Vn : ℤ) = 4 * (1 : ℕ) * (w : ℤ) * ((N ^ 2 : ℕ) : ℤ) := by
    push_cast; linarith only [e27]
  have hT1L_eq : (T1Ln : ℤ) = (Un : ℤ) ^ 2 * (Vn : ℤ) := by linarith only [e28]
  have hK_eq : (Kn : ℤ) = (Xn : ℤ) + 1 + (k : ℤ) * ((Un : ℤ) ^ 2 * (Vn : ℤ) - 2) := by
    rw [← hT1L_eq]; dsimp [Xn]; rw [Nat.cast_sub hN1]; push_cast; linarith only [e29]
  have hAL_eq : (ALn : ℤ) = (Un : ℤ) * ((Vn : ℤ) + 1) := by linarith only [e31]
  set Bn : ℕ := 2 * Xn + 1
  have hC_eq : (Cn : ℤ) = (Bn : ℤ) + ((ALn : ℤ) - 2) * (h : ℤ) := by
    dsimp [Bn, Xn]; rw [Nat.cast_sub hN1]; push_cast; linarith only [e32]
  have hD_sq : lucasD (ALn : ℤ) (Cn : ℤ) = (sDn : ℤ) ^ 2 := by
    dsimp [lucasD]; linarith only [e35]
  have hEL1_eq : (EL1n : ℤ) = (Cn : ℤ) * (sDn : ℤ) := by linarith only [e36]
  have hEL_eq : (ELn : ℤ) = lucasE (ALn : ℤ) (Cn : ℤ) (x : ℤ) := by
    dsimp [lucasE]; rw [hD_sq]
    have hsq : (EL1n : ℤ) ^ 2 = (Cn : ℤ) ^ 2 * (sDn : ℤ) ^ 2 := by rw [hEL1_eq]; ring
    rw [hsq] at e37; linarith only [e37]
  have hF_sq : lucasF (ALn : ℤ) (Cn : ℤ) (x : ℤ) = (sFn : ℤ) ^ 2 := by
    dsimp [lucasF]; rw [← hEL_eq]; linarith only [e38]
  have hDF_eq : (DFn : ℤ) = (sDn : ℤ) * (sFn : ℤ) := by linarith only [e39]
  have hAE_eq : (AEn : ℤ) = ((ALn : ℤ) - 2) * (ELn : ℤ) := by linarith only [e40]
  have hG_eq : (Gn : ℤ) = lucasG (ALn : ℤ) (Cn : ℤ) (x : ℤ) := by
    dsimp [lucasG]; rw [hD_sq, hF_sq, ← hEL_eq]
    have h1' : (DFn : ℤ) ^ 2 = (sDn : ℤ) ^ 2 * (sFn : ℤ) ^ 2 := by rw [hDF_eq]; ring
    have h2' : (AEn : ℤ) ^ 2 = ((ALn : ℤ) - 2) ^ 2 * (ELn : ℤ) ^ 2 := by rw [hAE_eq]; ring
    rw [h1', h2'] at e41; linarith only [e41]
  have hH_eq : (Hn : ℤ) = lucasH (ALn : ℤ) Bn (Cn : ℤ) (x : ℤ) (y : ℤ) := by
    dsimp [lucasH, Bn, Xn]; rw [hF_sq, Nat.cast_sub hN1]; push_cast; linarith only [e42]
  have hI_sq : lucasI (ALn : ℤ) Bn (Cn : ℤ) (x : ℤ) (y : ℤ) = (sIn : ℤ) ^ 2 := by
    dsimp [lucasI]; rw [← hG_eq, ← hH_eq]; linarith only [e43]
  exact theorem_4_2 (b := N) (g := 1) (X := Xn) (Y := N ^ 2)
    (h := h) (k := k) (l := l) (w := w) (x := x) (y := y)
    hN1 le_rfl hXn_ge3N hN2_geN hN2_ge256 hh_pos hk_pos hl_pos hw_pos hx_pos hy_pos
    (by
      dsimp only
      rw [← hL_eq, ← hU_eq, ← hV_eq, ← hAL_eq, ← hC_eq, hD_sq, hF_sq, hI_sq]
      exact ⟨(sDn : ℤ) * (sFn : ℤ) * (sIn : ℤ), by ring⟩)
    (by
      dsimp only
      rw [← hL_eq, ← hU_eq, ← hV_eq, ← hK_eq]
      refine ⟨(sKn : ℤ), ?_⟩
      have hsq : (Un : ℤ) ^ 4 * (Vn : ℤ) ^ 2 = (T1Ln : ℤ) ^ 2 := by rw [hT1L_eq]; ring
      rw [hsq]; nlinarith only [e30])
    (by
      dsimp only
      rw [← hL_eq, ← hU_eq, ← hV_eq, ← hAL_eq, ← hC_eq]
      refine ⟨(q_div : ℤ), ?_⟩
      have : ((N : ℤ) * (w : ℤ)) ^ 2 = (N : ℤ) ^ 2 * (w : ℤ) ^ 2 := by ring
      rw [this]; linarith only [e33])
    (by
      dsimp only
      rw [← hL_eq, ← hU_eq, ← hV_eq, ← hK_eq, ← hAL_eq, ← hC_eq]
      have hr1 : (1 : ℤ) ≤ r_ineq := by exact_mod_cast hr_pos
      linarith only [e34, hr1])

/-- Backward direction of `divisorSumPoly58_pos_iff`. -/
private theorem divisorSumPoly58_pos_backward {n c : ℕ} (hn : 0 < n) :
    (∃ x : Fin 58 → ℕ, (∀ i, 0 < x i) ∧ MvPolynomial.eval (valuesWithWitnesses n c x) divisorSumPoly58 = 0) →
      c = ∑ d ∈ n.divisors, d := by
  rintro ⟨vec, hvec_pos, heval⟩
  rw [eval_divisorSumPoly58_eq_zero_iff] at heval
  set m0 := vec 0; set P1 := vec 1; set q1 := vec 2; set P2 := vec 3; set q2 := vec 4
  set E1 := vec 5; set A0 := vec 6; set E := vec 7; set A := vec 8; set J := vec 9
  set K0 := vec 10; set V1 := vec 11 - 1; set Uend := vec 12 - 1; set V2 := vec 13 - 1
  set Gamma := vec 14 - 1; set VGamma := vec 15 - 1; set Y := vec 16 - 1; set V3 := vec 17 - 1
  set D := vec 18; set VD := vec 19 - 1; set V4 := vec 20 - 1; set q := vec 21 - 1
  set tau := vec 22; set s_tc := vec 23
  set S0 := vec 24 - 1; set S1 := vec 25 - 1; set S2 := vec 26 - 1
  set T0 := vec 27 - 1; set T1 := vec 28 - 1; set T2 := vec 29 - 1
  set Q4 := vec 30; set N := vec 31; set R := vec 32
  have hm0 : 1 ≤ m0 := hvec_pos 0
  have hP1_pos : 1 ≤ P1 := hvec_pos 1
  have hq1_pos : 1 ≤ q1 := hvec_pos 2
  have hP2_pos : 1 ≤ P2 := hvec_pos 3
  have hq2_pos : 1 ≤ q2 := hvec_pos 4
  have hE1_pos : 1 ≤ E1 := hvec_pos 5
  have hA0_pos : 1 ≤ A0 := hvec_pos 6
  have hs_tc_pos : 1 ≤ s_tc := hvec_pos 23
  have e0 := heval ⟨0, by omega⟩; have e1 := heval ⟨1, by omega⟩
  have e2 := heval ⟨2, by omega⟩; have e3 := heval ⟨3, by omega⟩
  have e4 := heval ⟨4, by omega⟩; have e5 := heval ⟨5, by omega⟩
  have e6 := heval ⟨6, by omega⟩; have e7 := heval ⟨7, by omega⟩
  have e8 := heval ⟨8, by omega⟩; have e9 := heval ⟨9, by omega⟩
  have e10 := heval ⟨10, by omega⟩; have e11 := heval ⟨11, by omega⟩
  have e12 := heval ⟨12, by omega⟩; have e13 := heval ⟨13, by omega⟩
  have e14 := heval ⟨14, by omega⟩; have e15 := heval ⟨15, by omega⟩
  have e16 := heval ⟨16, by omega⟩; have e17 := heval ⟨17, by omega⟩
  have e18 := heval ⟨18, by omega⟩; have e19 := heval ⟨19, by omega⟩
  have e20 := heval ⟨20, by omega⟩; have e21 := heval ⟨21, by omega⟩
  have e22 := heval ⟨22, by omega⟩; have e23 := heval ⟨23, by omega⟩
  have e24 := heval ⟨24, by omega⟩
  simp only [eq58, map_sub, map_add, map_mul, map_pow, map_ofNat, map_one,
    eval_vN, eval_vC, eval_wPos, eval_wNat _ _ _ hvec_pos] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24
  have hn_ne : (n : ℤ) ≠ 0 := by omega
  have e6' : (2 * ((n : ℤ) + m0) + 1) * J + E1 - (n * P1 + 1) = 0 :=
    (mul_eq_zero.mp e6).resolve_left hn_ne
  have e7' : ((P1 : ℤ) - 1) * K0 + A0 - n * P2 = 0 :=
    (mul_eq_zero.mp e7).resolve_left hn_ne
  have e14' : (2 * ((n : ℤ) + m0) + 2) * D - (q * ((P1 : ℤ) - 1) ^ 2 + c * ((P1 : ℤ) - 1) + tau) = 0 :=
    (mul_eq_zero.mp e14).resolve_left hn_ne
  have e15' : (tau : ℤ) + c + s_tc + 1 - P1 = 0 :=
    (mul_eq_zero.mp e15).resolve_left hn_ne
  have h1 : P1 = (2 * (n + m0) + 2) * q1 := by zify; linarith only [e0]
  have h2 : P2 = P1 * q2 := by zify; linarith only [e1]
  have h3 : (2 * (n + m0) + 1) * E1 + 1 = P1 := by zify; linarith only [e2]
  have h4 : (P1 - 1) * A0 + 1 = P2 := by zify [hP1_pos]; linarith only [e3]
  have h5 : E = E1 * A0 := by zify; linarith only [e4]
  have h6 : A = q1 * A0 := by zify; linarith only [e5]
  have h7 : (2 * (n + m0) + 1) * J + E1 = n * P1 + 1 := by zify; linarith only [e6']
  have h8 : (P1 - 1) * K0 + A0 = n * P2 := by zify [hP1_pos]; linarith only [e7']
  have h9 : V1 + Uend + V2 + E = E1 * K0 := by zify; linarith only [e8]
  have h10 : Gamma + VGamma + A = E := by zify; linarith only [e9]
  have h11 : Uend + V2 + (2 * (n + m0) + 2) * Y + (2 * (n + m0) + 2) * A =
      (2 * (n + m0) + 2) * V2 + (2 * (n + m0) + 2) * E := by zify; linarith only [e10]
  have h12 : Y + V3 = E1 * K0 := by zify; linarith only [e11]
  have h13 : D + VD = A := by zify; linarith only [e12]
  have h14 : V4 + A = Uend + D := by zify; linarith only [e13]
  have h15 : (2 * (n + m0) + 2) * D = q * (P1 - 1) ^ 2 + c * (P1 - 1) + tau := by
    zify [hP1_pos]; linarith only [e14']
  have h16 : tau + c + s_tc + 1 = P1 := by zify; linarith only [e15']
  clear e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e6' e7' e14' e15' hn_ne
  set M := n + m0
  have hbounds := pack10_bounds_lt_P2 hn hm0 hq1_pos hq2_pos hE1_pos hA0_pos
    h1 h2 h3 h4 h5 h7 h8 h9 h10 h12 h13 h14
  obtain ⟨hP2_ge6, hA_le_E, hGamma_le_E,
    ⟨hJ_lt, hK0_lt, hV1_lt, hGamma_lt, hV2_lt, hY_lt, hV3_lt, hD_lt, hUend_lt, hV4_lt⟩,
    ⟨hME1_lt, hMA0_lt, hME_lt, hEA_lt, hMEA_lt, hMGamma_lt, hMEGamma_lt, hA_lt, hMVD_lt, hMA_lt⟩⟩ := hbounds
  have hS0 : S0 = J + K0 * P2 + V1 * P2 ^ 2 + Gamma * P2 ^ 3 := by zify; linarith only [e16]
  have hS1 : S1 = V2 + Y * P2 + V3 * P2 ^ 2 + D * P2 ^ 3 := by zify; linarith only [e17]
  have hS2 : S2 = Uend + V4 * P2 := by zify; linarith only [e18]
  have hT0 : T0 = (P2 - 1 - M * E1) + (P2 - 1 - M * A0) * P2 +
      (P2 - 1 - M * E) * P2 ^ 2 + (P2 - 1 - (E - A)) * P2 ^ 3 := by
    dsimp only [M]
    zify [hP2_pos, Nat.le_sub_one_of_lt hME1_lt, Nat.le_sub_one_of_lt hMA0_lt,
      Nat.le_sub_one_of_lt hME_lt, Nat.le_sub_one_of_lt hEA_lt, hA_le_E]
    linarith only [e19]
  have hT1 : T1 = (P2 - 1 - M * (E - A)) + (P2 - 1 - M * Gamma) * P2 +
      (P2 - 1 - M * (E - Gamma)) * P2 ^ 2 + (P2 - 1 - A) * P2 ^ 3 := by
    dsimp only [M]
    zify [hP2_pos, Nat.le_sub_one_of_lt hMEA_lt, Nat.le_sub_one_of_lt hMGamma_lt,
      Nat.le_sub_one_of_lt hMEGamma_lt, Nat.le_sub_one_of_lt hA_lt, hA_le_E, hGamma_le_E]
    linarith only [e20]
  have hT2 : T2 = (P2 - 1 - M * VD) + (P2 - 1 - M * A) * P2 := by
    dsimp only [M]
    zify [hP2_pos, Nat.le_sub_one_of_lt hMVD_lt, Nat.le_sub_one_of_lt hMA_lt]
    linarith only [e21]
  have hQ4 : Q4 = P2 ^ 4 := by zify; linarith only [e22]
  have hN : N = Q4 ^ 2 * P2 ^ 2 := by zify; linarith only [e23]
  set S : ℕ := S0 + S1 * Q4 + S2 * Q4 ^ 2
  set T : ℕ := T0 + T1 * Q4 + T2 * Q4 ^ 2
  have hR : R = (S + T + 1) * N + T + 1 := by zify; dsimp [S, T]; linarith only [e24]
  clear e16 e17 e18 e19 e20 e21 e22 e23 e24
  have hN_ge256 : 256 ≤ N := by
    have hQ : 1296 ≤ Q4 := by rw [hQ4]; exact le_trans (by norm_num) (Nat.pow_le_pow_left hP2_ge6 4)
    have hP : 1 ≤ P2 ^ 2 := Nat.one_le_pow 2 P2 hP2_pos
    have hQ2 : Q4 ≤ Q4 ^ 2 := Nat.le_self_pow (by norm_num) Q4
    have hQN : Q4 ^ 2 ≤ N := by rw [hN]; exact Nat.le_mul_of_pos_right (Q4 ^ 2) hP
    exact le_trans (by norm_num) (le_trans hQ (le_trans hQ2 hQN))
  have hR_geN : N ≤ R := by
    rw [hR]
    have h1' : 1 * N ≤ (S + T + 1) * N := Nat.mul_le_mul_right N (Nat.succ_pos _)
    linarith only [h1']
  have h42_res : (∃ mN : ℕ, N = 2 ^ mN) ∧
      N ^ 2 ∣ Nat.choose (2 * ((N - 1) * R)) ((N - 1) * R) :=
    unpack_eq58_group3 hvec_pos heval hN_ge256 hR_geN
  obtain ⟨⟨mN, hN_pow2⟩, hN2_dvd⟩ := h42_res
  have hP2_dvd_N : P2 ∣ 2 ^ mN := by
    rw [← hN_pow2, hN, hQ4]
    exact ⟨P2 ^ 9, by ring⟩
  obtain ⟨e2, _, hP2_pow2⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hP2_dvd_N
  have hS_lt_N : S < 2 ^ mN := by
    rw [← hN_pow2, hN, hQ4]; dsimp [S]; rw [hS0, hS1, hS2, hQ4]
    exact pack10_ST_lt_N hJ_lt hK0_lt hV1_lt hGamma_lt hV2_lt hY_lt hV3_lt hD_lt hUend_lt hV4_lt
  have hT_lt_N : T < 2 ^ mN := by
    rw [← hN_pow2, hN, hQ4]; dsimp [T]; rw [hT0, hT1, hT2, hQ4]
    have hsub_lt : ∀ u : ℕ, P2 - 1 - u < P2 := fun u =>
      lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hP2_pos Nat.one_pos)
    exact pack10_ST_lt_N (hsub_lt _) (hsub_lt _) (hsub_lt _) (hsub_lt _) (hsub_lt _)
      (hsub_lt _) (hsub_lt _) (hsub_lt _) (hsub_lt _) (hsub_lt _)
  have hNoCarry : NoCarry S T := by
    have h22 := lemma_2_2 (m := mN) (S := S) (T := T) hS_lt_N hT_lt_N
    rw [← hN_pow2] at h22
    exact h22.mpr (by rwa [hR] at hN2_dvd)
  have hpack := @noCarry_pack10 e2 J K0 V1 Gamma V2 Y V3 D Uend V4
    (M * E1) (M * A0) (M * E) (E - A) (M * (E - A)) (M * Gamma) (M * (E - Gamma)) A (M * VD) (M * A)
    (hP2_pow2 ▸ hJ_lt) (hP2_pow2 ▸ hK0_lt) (hP2_pow2 ▸ hV1_lt) (hP2_pow2 ▸ hGamma_lt)
    (hP2_pow2 ▸ hV2_lt) (hP2_pow2 ▸ hY_lt) (hP2_pow2 ▸ hV3_lt) (hP2_pow2 ▸ hD_lt)
    (hP2_pow2 ▸ hUend_lt) (hP2_pow2 ▸ hV4_lt)
    (hP2_pow2 ▸ hME1_lt) (hP2_pow2 ▸ hMA0_lt) (hP2_pow2 ▸ hME_lt) (hP2_pow2 ▸ hEA_lt)
    (hP2_pow2 ▸ hMEA_lt) (hP2_pow2 ▸ hMGamma_lt) (hP2_pow2 ▸ hMEGamma_lt) (hP2_pow2 ▸ hA_lt)
    (hP2_pow2 ▸ hMVD_lt) (hP2_pow2 ▸ hMA_lt)
  dsimp only at hpack
  rw [← hP2_pow2, ← hQ4, ← hS0, ← hS1, ← hS2, ← hT0, ← hT1, ← hT2] at hpack
  obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := hpack.mp hNoCarry
  exact divisor_sum_baseB_backward hn hm0 hP1_pos hq1_pos hP2_pos hq2_pos hs_tc_pos
    ⟨e2, hP2_pow2⟩ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
    hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9

/-- Positive-`n` equivalence for `divisorSumPoly58`. -/
theorem divisorSumPoly58_pos_iff {n c : ℕ} (hn : 0 < n) :
    (c = ∑ d ∈ n.divisors, d) ↔
      ∃ x : Fin 58 → ℕ, (∀ i, 0 < x i) ∧ MvPolynomial.eval (valuesWithWitnesses n c x) divisorSumPoly58 = 0 :=
  ⟨divisorSumPoly58_pos_forward hn, divisorSumPoly58_pos_backward hn⟩

/-- Part 2: `divisorSumPoly58` satisfies `DescribesDivisorSum` (both `n = 0` and `n > 0`). -/
theorem divisorSumPoly58_describes : DescribesDivisorSum divisorSumPoly58 := by
  intro n c
  by_cases hn : 0 < n
  · simp only [hn, true_implies]
    exact divisorSumPoly58_pos_iff hn
  · have hn0 : n = 0 := by omega
    subst hn0
    simp only [lt_self_iff_false, false_implies, true_iff]
    obtain ⟨vec1, hvec1_pos, hvec1_eval⟩ :=
      (divisorSumPoly58_pos_iff (n := 1) (c := 1) Nat.one_pos).mp (by decide)
    rw [eval_divisorSumPoly58_eq_zero_iff] at hvec1_eval
    let vec0 : Fin 58 → ℕ := fun i => if i = 0 then vec1 0 + 1 else vec1 i
    have hvec0_pos : ∀ i : Fin 58, 0 < vec0 i := fun i => by
      dsimp only [vec0]; split_ifs <;> have := hvec1_pos i <;> omega
    have hvi : ∀ i : Fin 58, i ≠ 0 → vec0 i = vec1 i := fun i hi => if_neg hi
    have hM_eq : (0 : ℤ) + (vec0 0 : ℤ) = ((1 : ℕ) : ℤ) + (vec1 0 : ℤ) := by
      dsimp only [vec0]; simp only [↓reduceIte]; push_cast; ring
    refine ⟨vec0, hvec0_pos, ?_⟩
    rw [eval_divisorSumPoly58_eq_zero_iff]
    intro ⟨idx, hidx⟩
    have heq1 := hvec1_eval ⟨idx, hidx⟩
    unfold eq58 at heq1 ⊢; dsimp only at heq1 ⊢
    interval_cases idx <;>
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_one,
        eval_vN, eval_vC, eval_wPos, eval_wNat _ _ _ hvec0_pos,
        eval_wNat _ _ _ hvec1_pos] at heq1 ⊢
    all_goals try (simp only [Nat.cast_zero, zero_mul])
    all_goals try (simp only [hM_eq])
    all_goals exact heq1

end Poly58


/-! ## Section 4: Sun's 9-positive-witness reduction and Part 1 -/

namespace Part1Nine

noncomputable section

open MvPolynomial
open scoped Nat

private lemma eval_bind₁_eq {σ τ : Type*} (f : σ → MvPolynomial τ ℤ) (v : τ → ℤ)
    (p : MvPolynomial σ ℤ) :
    MvPolynomial.eval v (MvPolynomial.bind₁ f p) =
      MvPolynomial.eval (fun i => MvPolynomial.eval v (f i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-! ### 4.1. Injective Cantor pairing and single-parameter divisor-sum polynomial -/

/-- Injective quadratic pairing `ℕ × ℕ → ℕ`. -/
def pairNC (n c : ℕ) : ℕ := (n + c) * (n + c + 1) + 2 * n

lemma pairNC_injective {n1 c1 n2 c2 : ℕ} (h : pairNC n1 c1 = pairNC n2 c2) :
    n1 = n2 ∧ c1 = c2 := by
  dsimp [pairNC] at h
  have hsum : n1 + c1 = n2 + c2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : n1 + c1 + 1 ≤ n2 + c2 := hlt
      have h1 : (n1 + c1) * (n1 + c1 + 1) + 2 * n1 < (n1 + c1 + 1) * (n1 + c1 + 2) := by
        nlinarith
      have h2 : (n1 + c1 + 1) * (n1 + c1 + 2) ≤ (n2 + c2) * (n2 + c2 + 1) :=
        Nat.mul_le_mul hle (by omega)
      omega
    · have hle : n2 + c2 + 1 ≤ n1 + c1 := hgt
      have h1 : (n2 + c2) * (n2 + c2 + 1) + 2 * n2 < (n2 + c2 + 1) * (n2 + c2 + 2) := by
        nlinarith
      have h2 : (n2 + c2 + 1) * (n2 + c2 + 2) ≤ (n1 + c1) * (n1 + c1 + 1) :=
        Nat.mul_le_mul hle (by omega)
      omega
  have hn : n1 = n2 := by nlinarith only [h, hsum]
  exact ⟨hn, by omega⟩

private def embed58 : Fin (2 + 58) → MvPolynomial (Fin (61 + 1)) ℤ :=
  fun i => i.addCases
    (fun j => if j = 0 then X ⟨1, by omega⟩ else X ⟨2, by omega⟩)
    (fun j => X ⟨3 + j.1, by omega⟩ + 1)

/-- Single-parameter polynomial `P(a, z_1, ..., z_61)` encoding `{(pairNC n c) | 0 < n ∧ c = σ(n)}`
with strictly positive constant-witness value `P(a, 0, ..., 0) > 0` for all `a : ℕ`. -/
def divisorSumSinglePoly : MvPolynomial (Fin (61 + 1)) ℤ :=
  (X 0 - ((X ⟨1, by omega⟩ + X ⟨2, by omega⟩) * (X ⟨1, by omega⟩ + X ⟨2, by omega⟩ + 1) +
    2 * X ⟨1, by omega⟩)) ^ 2 +
  (MvPolynomial.bind₁ embed58 divisorSumPoly58) ^ 2 +
  (X ⟨61, by omega⟩ - 1) ^ 2

private lemma eval_embed58 (a : ℤ) (z : Fin 61 → ℕ) :
    (fun i => MvPolynomial.eval (Fin.cons a (fun j => (z j : ℤ))) (embed58 i)) =
      valuesWithWitnesses (z 0) (z 1) (fun j => z ⟨2 + j.1, by omega⟩ + 1) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [embed58, valuesWithWitnesses, Fin.addCases_left]
    fin_cases j
    · dsimp only
      have h00 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
      rw [if_pos h00, if_pos h00, eval_X]; rfl
    · dsimp only
      have h10 : (⟨1, by omega⟩ : Fin 2) ≠ 0 := by decide
      rw [if_neg h10, if_neg h10, eval_X]; rfl
  · simp only [embed58, valuesWithWitnesses, Fin.addCases_right, map_add, eval_X, map_one,
      Nat.cast_add, Nat.cast_one]
    congr 1
    have hidx : (⟨3 + j.1, by omega⟩ : Fin (61 + 1)) = Fin.succ ⟨2 + j.1, by omega⟩ :=
      Fin.ext (by simp [Fin.succ]; omega)
    rw [hidx, Fin.cons_succ]

lemma divisorSumSinglePoly_zero_pos (a : ℕ) :
    0 < MvPolynomial.eval (Fin.cons (a : ℤ) (fun _ : Fin 61 => (0 : ℤ))) divisorSumSinglePoly := by
  unfold divisorSumSinglePoly
  set v : Fin (61 + 1) → ℤ := Fin.cons (a : ℤ) (fun _ : Fin 61 => (0 : ℤ))
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, eval_X]
  have h1 : 0 ≤ (v 0 - ((v ⟨1, by omega⟩ + v ⟨2, by omega⟩) *
      (v ⟨1, by omega⟩ + v ⟨2, by omega⟩ + 1) + 2 * v ⟨1, by omega⟩)) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (MvPolynomial.eval v (MvPolynomial.bind₁ embed58 divisorSumPoly58)) ^ 2 := sq_nonneg _
  have h3 : (v ⟨61, by omega⟩ - 1) ^ 2 = 1 := by
    have : v ⟨61, by omega⟩ = 0 := rfl
    rw [this]; norm_num
  linarith only [h1, h2, h3]

lemma divisorSumSinglePoly_iff {n c : ℕ} (hn : 0 < n) :
    c = ∑ d ∈ n.divisors, d ↔
      ∃ z : Fin 61 → ℕ,
        MvPolynomial.eval (Fin.cons (pairNC n c : ℤ) (fun i => (z i : ℤ))) divisorSumSinglePoly = 0 := by
  constructor
  · intro hc
    obtain ⟨x, hx_pos, hx_eval⟩ := (divisorSumPoly58_pos_iff hn).mp hc
    let z : Fin 61 → ℕ := fun i =>
      if h0 : i.1 = 0 then n
      else if h1 : i.1 = 1 then c
      else if h2 : i.1 < 60 then x ⟨i.1 - 2, by omega⟩ - 1
      else 1
    refine ⟨z, ?_⟩
    unfold divisorSumSinglePoly
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, eval_X, eval_bind₁_eq]
    rw [eval_embed58]
    have hz0 : z 0 = n := by dsimp [z]
    have hz1 : z 1 = c := by dsimp [z]
    have hz60 : z ⟨60, by omega⟩ = 1 := by dsimp [z]
    have hzx : (fun j : Fin 58 => z ⟨2 + j.1, by omega⟩ + 1) = x := by
      funext ⟨j, hj⟩
      have hpos := hx_pos ⟨j, hj⟩
      dsimp only [z]
      have hne0 : ¬ (2 + j = 0) := by omega
      have hne1 : ¬ (2 + j = 1) := by omega
      have hlt : 2 + j < 60 := by omega
      rw [dif_neg hne0, dif_neg hne1, dif_pos hlt]
      have hidx : (⟨2 + j - 2, by omega⟩ : Fin 58) = ⟨j, hj⟩ := Fin.ext (by dsimp; omega)
      rw [hidx]; omega
    set v : Fin (61 + 1) → ℤ := Fin.cons (pairNC n c : ℤ) (fun i => (z i : ℤ))
    have hcons0 : v 0 = (pairNC n c : ℤ) := rfl
    have hcons1 : v ⟨1, by omega⟩ = (n : ℤ) := by
      change (z 0 : ℤ) = (n : ℤ); rw [hz0]
    have hcons2 : v ⟨2, by omega⟩ = (c : ℤ) := by
      change (z 1 : ℤ) = (c : ℤ); rw [hz1]
    have hcons61 : v ⟨61, by omega⟩ = 1 := by
      change (z ⟨60, by omega⟩ : ℤ) = 1; rw [hz60]; rfl
    rw [hz0, hz1, hzx, hx_eval]
    change (v 0 - ((v ⟨1, by omega⟩ + v ⟨2, by omega⟩) *
        (v ⟨1, by omega⟩ + v ⟨2, by omega⟩ + 1) + 2 * v ⟨1, by omega⟩)) ^ 2 +
      0 ^ 2 + (v ⟨61, by omega⟩ - 1) ^ 2 = 0
    rw [hcons0, hcons1, hcons2, hcons61]
    dsimp [pairNC]; ring
  · rintro ⟨z, hz⟩
    unfold divisorSumSinglePoly at hz
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, eval_X, eval_bind₁_eq] at hz
    rw [eval_embed58] at hz
    set v : Fin (61 + 1) → ℤ := Fin.cons (pairNC n c : ℤ) (fun i => (z i : ℤ))
    have hsq1 : 0 ≤ (v 0 - ((v ⟨1, by omega⟩ + v ⟨2, by omega⟩) *
        (v ⟨1, by omega⟩ + v ⟨2, by omega⟩ + 1) + 2 * v ⟨1, by omega⟩)) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (MvPolynomial.eval
        (valuesWithWitnesses (z 0) (z 1) fun j => z ⟨2 + j.1, by omega⟩ + 1)
        divisorSumPoly58) ^ 2 := sq_nonneg _
    have hsq3 : 0 ≤ (v ⟨61, by omega⟩ - 1) ^ 2 := sq_nonneg _
    have hp1 : v 0 - ((v ⟨1, by omega⟩ + v ⟨2, by omega⟩) *
        (v ⟨1, by omega⟩ + v ⟨2, by omega⟩ + 1) + 2 * v ⟨1, by omega⟩) = 0 := by
      refine sq_eq_zero_iff.mp ?_
      linarith only [hz, hsq1, hsq2, hsq3]
    have hp2 : MvPolynomial.eval
        (valuesWithWitnesses (z 0) (z 1) fun j => z ⟨2 + j.1, by omega⟩ + 1)
        divisorSumPoly58 = 0 := by
      refine sq_eq_zero_iff.mp ?_
      linarith only [hz, hsq1, hsq2, hsq3]
    have hpair : pairNC n c = pairNC (z 0) (z 1) := by
      have h0 : v 0 = (pairNC n c : ℤ) := rfl
      have h1 : v ⟨1, by omega⟩ = (z 0 : ℤ) := rfl
      have h2 : v ⟨2, by omega⟩ = (z 1 : ℤ) := rfl
      rw [h0, h1, h2] at hp1
      have hpair_z : (pairNC n c : ℤ) = (pairNC (z 0) (z 1) : ℤ) := by
        dsimp only [pairNC] at hp1 ⊢; push_cast at hp1 ⊢; linarith only [hp1]
      exact_mod_cast hpair_z
    obtain ⟨hn_eq, hc_eq⟩ := pairNC_injective hpair
    rw [← hn_eq, ← hc_eq] at hp2
    exact (divisorSumPoly58_pos_iff hn).mpr
      ⟨fun j => z ⟨2 + j.1, by omega⟩ + 1, fun _ => Nat.succ_pos _, hp2⟩

/-! ### 4.2. Elementary `M_3` Relation-Combining Theorem (Sun Lemma 5.1 / Remark 5.1) -/

/-- Even-part auxiliary polynomial for `J_3`. -/
def J3A {R : Type*} [CommRing R] (y1 y2 y3 z : R) : R :=
  z ^ 4 + 6 * z ^ 2 * y3 + y3 ^ 2 - 2 * (y1 + y2) * (z ^ 2 + y3) + (y1 - y2) ^ 2

/-- Odd-part auxiliary polynomial for `J_3`. -/
def J3B {R : Type*} [CommRing R] (y1 y2 y3 z : R) : R :=
  4 * z * (z ^ 2 + y3 - y1 - y2)

/-- Norm polynomial `J_3(y1, y2, y3, z) = ∏_{ε ∈ {±1}^3} (z + ε1 √y1 + ε2 √y2 + ε3 √y3)`. -/
def J3Eval {R : Type*} [CommRing R] (y1 y2 y3 z : R) : R :=
  J3A y1 y2 y3 z ^ 2 - y3 * J3B y1 y2 y3 z ^ 2

lemma J3Eval_eq_prod {R : Type*} [CommRing R] (r1 r2 r3 z : R) :
    J3Eval (r1 ^ 2) (r2 ^ 2) (r3 ^ 2) z =
      (z + r1 + r2 + r3) * (z + r1 + r2 - r3) *
      (z + r1 - r2 + r3) * (z + r1 - r2 - r3) *
      (z - r1 + r2 + r3) * (z - r1 + r2 - r3) *
      (z - r1 - r2 + r3) * (z - r1 - r2 - r3) := by
  dsimp [J3Eval, J3A, J3B]; ring

/-- Relation-combining polynomial `M_3` (Matiyasevich-Robinson / Sun Lemma 5.1). -/
def M3Eval {R : Type*} [CommRing R] (A1 A2 A3 S T R_gt m : R) : R :=
  let X0 := 1 + A1 ^ 2 + A2 ^ 2 + A3 ^ 2
  let D := S ^ 2 * (2 * R_gt - 1)
  let Z := T ^ 2 + S ^ 2 * m - D * (T ^ 2 + X0 ^ 3)
  J3Eval (D ^ 2 * A1) (D ^ 2 * A2 * X0 ^ 2) (D ^ 2 * A3 * X0 ^ 4) Z

lemma map_M3Eval {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A1 A2 A3 U T R_gt m : R) :
    f (M3Eval A1 A2 A3 U T R_gt m) =
      M3Eval (f A1) (f A2) (f A3) (f U) (f T) (f R_gt) (f m) := by
  simp only [M3Eval, J3Eval, J3A, J3B, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]

private lemma rat_isInt_of_sq_int {q : ℚ} {k : ℤ} (h : q ^ 2 = (k : ℚ)) :
    ∃ u : ℤ, q = (u : ℚ) ∧ u ^ 2 = k := by
  have hden_ne : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  have hq_eq : (q.num : ℚ) ^ 2 = (k : ℚ) * (q.den : ℚ) ^ 2 := by
    have hnd := Rat.num_div_den q
    rw [← hnd, div_pow, div_eq_iff (pow_ne_zero 2 hden_ne)] at h
    exact h
  have hz : (q.num : ℤ) ^ 2 = k * (q.den : ℤ) ^ 2 := by exact_mod_cast hq_eq
  have hnat : q.num.natAbs ^ 2 = k.natAbs * q.den ^ 2 := by
    have h1 := congrArg Int.natAbs hz
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
  have hdvd : q.den ∣ q.num.natAbs ^ 2 := ⟨k.natAbs * q.den, by linarith only [hnat]⟩
  have hcop : Nat.Coprime q.den (q.num.natAbs ^ 2) := (q.reduced.pow_left 2).symm
  have hden1 : q.den = 1 := by
    have h1 : q.den.gcd (q.num.natAbs ^ 2) = 1 := hcop
    rw [Nat.gcd_eq_left hdvd] at h1
    exact h1
  refine ⟨q.num, ?_, ?_⟩
  · have hnd := Rat.num_div_den q
    rw [hden1, Nat.cast_one, div_one] at hnd
    exact hnd.symm
  · rw [hden1] at hz; simpa using hz

private noncomputable def csqrt (A : ℤ) : ℂ :=
  if 0 ≤ A then ((Real.sqrt (A : ℝ) : ℝ) : ℂ)
  else ((Real.sqrt ((-A : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I

private lemma csqrt_sq (A : ℤ) : csqrt A ^ 2 = (A : ℂ) := by
  unfold csqrt
  split_ifs with h
  · have hnn : (0 : ℝ) ≤ (A : ℝ) := by exact_mod_cast h
    norm_cast
    exact Real.sq_sqrt hnn
  · have hnn : (0 : ℝ) ≤ ((-A : ℤ) : ℝ) := by exact_mod_cast (show 0 ≤ -A by omega)
    rw [mul_pow, Complex.I_sq, mul_neg_one]
    have hr : ((Real.sqrt ((-A : ℤ) : ℝ) : ℝ) : ℂ) ^ 2 = (((-A : ℤ) : ℝ) : ℂ) := by
      norm_cast; exact Real.sq_sqrt hnn
    rw [hr]
    push_cast; ring

private lemma real_sqrt_bounds_of_ge_one {y : ℝ} (hy : 1 ≤ y) :
    1 ≤ Real.sqrt y ∧ Real.sqrt y ≤ y := by
  have hsq : Real.sqrt y ^ 2 = y := Real.sq_sqrt (by linarith)
  have hnn : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
  constructor <;> nlinarith only [hsq, hnn, hy]

private lemma two_sqrt_rat {u1 u2 : ℝ} {N1 N2 X0 : ℤ} {c : ℚ}
    (hsum : u1 + u2 = (c : ℝ)) (h1sq : u1 ^ 2 = (N1 : ℝ)) (h2sq : u2 ^ 2 = (N2 : ℝ))
    (_hX0 : 1 ≤ X0) (hu1 : |u1| ≤ (X0 : ℝ) - 1) (hu2 : u2 = 0 ∨ (X0 : ℝ) ≤ |u2|) :
    ∃ q1 q2 : ℚ, u1 = (q1 : ℝ) ∧ u2 = (q2 : ℝ) := by
  by_cases hc : c = 0
  · rw [hc, Rat.cast_zero] at hsum
    have hu1_eq : u1 = -u2 := by linarith only [hsum]
    have hu2_zero : u2 = 0 := by
      rcases hu2 with h0 | hge
      · exact h0
      · have habs : |u1| = |u2| := by rw [hu1_eq, abs_neg]
        linarith only [hu1, hge, habs]
    refine ⟨0, 0, ?_, ?_⟩ <;> simp [hu1_eq, hu2_zero]
  · set q2 : ℚ := (c ^ 2 + (N2 : ℚ) - (N1 : ℚ)) / (2 * c)
    have h2c : (2 * (c : ℝ)) ≠ 0 := by
      have : (c : ℝ) ≠ 0 := by exact_mod_cast hc
      exact mul_ne_zero (by norm_num) this
    have hu2_eq : u2 = (q2 : ℝ) := by
      have hlin : (2 * (c : ℝ)) * u2 = (c : ℝ) ^ 2 + (N2 : ℝ) - (N1 : ℝ) := by
        have hdiff : ((c : ℝ) - u2) ^ 2 = (N1 : ℝ) := by
          have : (c : ℝ) - u2 = u1 := by linarith only [hsum]
          rw [this]; exact h1sq
        nlinarith only [hdiff, h2sq]
      dsimp [q2]; push_cast
      exact (eq_div_iff h2c).mpr (by linarith only [hlin])
    refine ⟨c - q2, q2, ?_, hu2_eq⟩
    push_cast; linarith only [hsum, hu2_eq]

/-- Forward direction of `M_3` (Remark 5.1): yields a strictly positive natural witness `m ≥ 1`. -/
theorem M3Eval_forward {A1 A2 A3 S T R_gt : ℤ} (hS : S ≠ 0)
    (h1 : IsSquare A1) (h2 : IsSquare A2) (h3 : IsSquare A3)
    (hdvd : S ∣ T) (hR : 0 < R_gt) :
    ∃ m : ℕ, 0 < m ∧ M3Eval A1 A2 A3 S T R_gt (m : ℤ) = 0 := by
  rcases h1 with ⟨a1, ha1⟩
  rcases h2 with ⟨a2, ha2⟩
  rcases h3 with ⟨a3, ha3⟩
  rcases hdvd with ⟨q, hT⟩
  set r1 : ℤ := (a1.natAbs : ℤ)
  set r2 : ℤ := (a2.natAbs : ℤ)
  set r3 : ℤ := (a3.natAbs : ℤ)
  have hr1 : A1 = r1 ^ 2 := by rw [ha1, ← sq]; exact (Int.natAbs_sq a1).symm
  have hr2 : A2 = r2 ^ 2 := by rw [ha2, ← sq]; exact (Int.natAbs_sq a2).symm
  have hr3 : A3 = r3 ^ 2 := by rw [ha3, ← sq]; exact (Int.natAbs_sq a3).symm
  have hr1_nn : 0 ≤ r1 := by positivity
  have hr2_nn : 0 ≤ r2 := by positivity
  have hr3_nn : 0 ≤ r3 := by positivity
  set X0 : ℤ := 1 + A1 ^ 2 + A2 ^ 2 + A3 ^ 2
  have hX0_pos : 1 ≤ X0 := by dsimp [X0]; nlinarith only [sq_nonneg A1, sq_nonneg A2, sq_nonneg A3]
  set m_int : ℤ := (2 * R_gt - 1) * (T ^ 2 + X0 ^ 3 + r1 + r2 * X0 + r3 * X0 ^ 2) - q ^ 2
  have h2R1 : 1 ≤ 2 * R_gt - 1 := by omega
  have hS2 : 1 ≤ S ^ 2 := by
    have : 1 ≤ S.natAbs := Int.natAbs_pos.mpr hS
    have hsq : S ^ 2 = (S.natAbs : ℤ) ^ 2 := (Int.natAbs_sq S).symm
    have h1' : (1 : ℤ) ≤ S.natAbs := by exact_mod_cast this
    nlinarith only [hsq, h1']
  have hT2_ge_q2 : q ^ 2 ≤ T ^ 2 := by
    rw [hT, mul_pow]; nlinarith only [hS2, sq_nonneg q]
  have hm_pos : 1 ≤ m_int := by
    have hX3 : 1 ≤ X0 ^ 3 := one_le_pow₀ hX0_pos
    have hrest : 0 ≤ r1 + r2 * X0 + r3 * X0 ^ 2 := by
      have : 0 ≤ r2 * X0 := mul_nonneg hr2_nn (by omega)
      have : 0 ≤ r3 * X0 ^ 2 := mul_nonneg hr3_nn (sq_nonneg X0)
      linarith
    have hsum : T ^ 2 + 1 ≤ T ^ 2 + X0 ^ 3 + r1 + r2 * X0 + r3 * X0 ^ 2 := by linarith only [hX3, hrest]
    have hpos_sum : 1 ≤ T ^ 2 + X0 ^ 3 + r1 + r2 * X0 + r3 * X0 ^ 2 := by
      linarith only [hsum, sq_nonneg T]
    dsimp [m_int]
    nlinarith only [h2R1, hsum, hpos_sum, hT2_ge_q2]
  set m : ℕ := m_int.toNat
  have hm_cast : (m : ℤ) = m_int := by dsimp [m]; omega
  refine ⟨m, by dsimp [m]; omega, ?_⟩
  unfold M3Eval
  dsimp only
  set D : ℤ := S ^ 2 * (2 * R_gt - 1)
  set Z : ℤ := T ^ 2 + S ^ 2 * (m : ℤ) - D * (T ^ 2 + X0 ^ 3)
  have h1' : D ^ 2 * A1 = (D * r1) ^ 2 := by rw [hr1]; ring
  have h2' : D ^ 2 * A2 * X0 ^ 2 = (D * r2 * X0) ^ 2 := by rw [hr2]; ring
  have h3' : D ^ 2 * A3 * X0 ^ 4 = (D * r3 * X0 ^ 2) ^ 2 := by rw [hr3]; ring
  rw [h1', h2', h3', J3Eval_eq_prod]
  have hlast : Z - D * r1 - D * r2 * X0 - D * r3 * X0 ^ 2 = 0 := by
    dsimp [Z, D]; rw [hm_cast]; dsimp [m_int]; rw [hT]; ring
  rw [hlast, mul_zero]

/-- Backward direction of `M_3` (Lemma 5.1) via elementary squaring (no Galois theory). -/
theorem M3Eval_backward {A1 A2 A3 S T R_gt m : ℤ} (hS : S ≠ 0) (hm : 0 ≤ m)
    (hM : M3Eval A1 A2 A3 S T R_gt m = 0) :
    IsSquare A1 ∧ IsSquare A2 ∧ IsSquare A3 ∧ S ∣ T ∧ 0 < R_gt := by
  set X0 : ℤ := 1 + A1 ^ 2 + A2 ^ 2 + A3 ^ 2
  set D : ℤ := S ^ 2 * (2 * R_gt - 1)
  set Z : ℤ := T ^ 2 + S ^ 2 * m - D * (T ^ 2 + X0 ^ 3)
  have hX0_pos : 1 ≤ X0 := by dsimp [X0]; nlinarith only [sq_nonneg A1, sq_nonneg A2, sq_nonneg A3]
  have hX0_pos_r : (1 : ℝ) ≤ (X0 : ℝ) := by exact_mod_cast hX0_pos
  have hD_ne : D ≠ 0 := mul_ne_zero (pow_ne_zero 2 hS) (by omega)
  have hMC : J3Eval ((D : ℂ) ^ 2 * (A1 : ℂ)) ((D : ℂ) ^ 2 * (A2 : ℂ) * (X0 : ℂ) ^ 2)
      ((D : ℂ) ^ 2 * (A3 : ℂ) * (X0 : ℂ) ^ 4) (Z : ℂ) = 0 := by
    have hcast := congrArg (Int.castRingHom ℂ) hM
    dsimp only [X0, D, Z]
    simpa [M3Eval, J3Eval, J3A, J3B] using hcast
  have h1c : (D : ℂ) ^ 2 * (A1 : ℂ) = ((D : ℂ) * csqrt A1) ^ 2 := by
    rw [mul_pow, csqrt_sq]
  have h2c : (D : ℂ) ^ 2 * (A2 : ℂ) * (X0 : ℂ) ^ 2 = ((D : ℂ) * csqrt A2 * (X0 : ℂ)) ^ 2 := by
    rw [mul_pow, mul_pow, csqrt_sq]
  have h3c : (D : ℂ) ^ 2 * (A3 : ℂ) * (X0 : ℂ) ^ 4 = ((D : ℂ) * csqrt A3 * (X0 : ℂ) ^ 2) ^ 2 := by
    rw [mul_pow, mul_pow, csqrt_sq]; ring
  rw [h1c, h2c, h3c, J3Eval_eq_prod] at hMC
  -- Extract signs ε1, ε2, ε3 ∈ {±1} such that the corresponding factor vanishes
  have hfac : ∃ ε1 ε2 ε3 : ℤ, (ε1 = 1 ∨ ε1 = -1) ∧ (ε2 = 1 ∨ ε2 = -1) ∧ (ε3 = 1 ∨ ε3 = -1) ∧
      (Z : ℂ) + (ε1 : ℂ) * ((D : ℂ) * csqrt A1) +
        (ε2 : ℂ) * ((D : ℂ) * csqrt A2 * (X0 : ℂ)) +
        (ε3 : ℂ) * ((D : ℂ) * csqrt A3 * (X0 : ℂ) ^ 2) = 0 := by
    simp only [mul_eq_zero] at hMC
    rcases hMC with ((((((h | h) | h) | h) | h) | h) | h) | h
    · exact ⟨1, 1, 1, Or.inl rfl, Or.inl rfl, Or.inl rfl, by push_cast; linear_combination h⟩
    · exact ⟨1, 1, -1, Or.inl rfl, Or.inl rfl, Or.inr rfl, by push_cast; linear_combination h⟩
    · exact ⟨1, -1, 1, Or.inl rfl, Or.inr rfl, Or.inl rfl, by push_cast; linear_combination h⟩
    · exact ⟨1, -1, -1, Or.inl rfl, Or.inr rfl, Or.inr rfl, by push_cast; linear_combination h⟩
    · exact ⟨-1, 1, 1, Or.inr rfl, Or.inl rfl, Or.inl rfl, by push_cast; linear_combination h⟩
    · exact ⟨-1, 1, -1, Or.inr rfl, Or.inl rfl, Or.inr rfl, by push_cast; linear_combination h⟩
    · exact ⟨-1, -1, 1, Or.inr rfl, Or.inr rfl, Or.inl rfl, by push_cast; linear_combination h⟩
    · exact ⟨-1, -1, -1, Or.inr rfl, Or.inr rfl, Or.inr rfl, by push_cast; linear_combination h⟩
  rcases hfac with ⟨ε1, ε2, ε3, hε1, hε2, hε3, hlinC⟩
  have hε1_sq : (ε1 : ℝ) ^ 2 = 1 := by rcases hε1 with rfl | rfl <;> norm_num
  have hε2_sq : (ε2 : ℝ) ^ 2 = 1 := by rcases hε2 with rfl | rfl <;> norm_num
  have hε3_sq : (ε3 : ℝ) ^ 2 = 1 := by rcases hε3 with rfl | rfl <;> norm_num
  have hε1_abs : |(ε1 : ℝ)| = 1 := by rcases hε1 with rfl | rfl <;> norm_num
  have hε2_abs : |(ε2 : ℝ)| = 1 := by rcases hε2 with rfl | rfl <;> norm_num
  have hε3_abs : |(ε3 : ℝ)| = 1 := by rcases hε3 with rfl | rfl <;> norm_num
  set q : ℚ := -(Z : ℚ) / (D : ℚ)
  have hDC_ne : (D : ℂ) ≠ 0 := by exact_mod_cast hD_ne
  have hsumC : (ε1 : ℂ) * csqrt A1 + (ε2 : ℂ) * (X0 : ℂ) * csqrt A2 +
      (ε3 : ℂ) * (X0 : ℂ) ^ 2 * csqrt A3 = (q : ℂ) := by
    have hqC : (D : ℂ) * (q : ℂ) = -(Z : ℂ) := by
      dsimp [q]; push_cast; exact mul_div_cancel₀ _ hDC_ne
    apply mul_left_cancel₀ hDC_ne
    rw [hqC]
    linear_combination hlinC
  -- Step 1: Imaginary part forces A1, A2, A3 ≥ 0
  have him_eq : (ε1 : ℝ) * (csqrt A1).im + (ε2 : ℝ) * (X0 : ℝ) * (csqrt A2).im +
      (ε3 : ℝ) * (X0 : ℝ) ^ 2 * (csqrt A3).im = 0 := by
    have h := congrArg Complex.im hsumC
    have hq_im : ((q : ℂ)).im = 0 := by
      have : (q : ℂ) = ((q : ℝ) : ℂ) := by norm_cast
      rw [this, Complex.ofReal_im]
    rw [hq_im] at h
    have h1i : ((ε1 : ℂ) * csqrt A1).im = (ε1 : ℝ) * (csqrt A1).im := by
      have : (ε1 : ℂ) = ((ε1 : ℝ) : ℂ) := by norm_cast
      rw [this, Complex.im_ofReal_mul]
    have h2i : ((ε2 : ℂ) * (X0 : ℂ) * csqrt A2).im = (ε2 : ℝ) * (X0 : ℝ) * (csqrt A2).im := by
      have : (ε2 : ℂ) * (X0 : ℂ) = (((ε2 : ℝ) * (X0 : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.im_ofReal_mul]
    have h3i : ((ε3 : ℂ) * (X0 : ℂ) ^ 2 * csqrt A3).im =
        (ε3 : ℝ) * (X0 : ℝ) ^ 2 * (csqrt A3).im := by
      have : (ε3 : ℂ) * (X0 : ℂ) ^ 2 = (((ε3 : ℝ) * (X0 : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.im_ofReal_mul]
    simpa only [Complex.add_im, h1i, h2i, h3i] using h
  have him_bounds : ∀ A : ℤ, A ^ 2 ≤ X0 - 1 →
      0 ≤ (csqrt A).im ∧ (csqrt A).im ≤ (X0 : ℝ) - 1 ∧ (A < 0 → 1 ≤ (csqrt A).im) := by
    intro A hA
    unfold csqrt
    split_ifs with h0
    · simp only [Complex.ofReal_im]
      exact ⟨le_rfl, by linarith only [hX0_pos_r], fun hlt => absurd h0 (by omega)⟩
    · have h1' : (1 : ℝ) ≤ ((-A : ℤ) : ℝ) := by exact_mod_cast (show 1 ≤ -A by omega)
      have h2' : ((-A : ℤ) : ℝ) ≤ (X0 : ℝ) - 1 := by
        have : -A ≤ A ^ 2 := by nlinarith only [show A ≤ -1 by omega]
        have : -A ≤ X0 - 1 := by linarith only [this, hA]
        exact_mod_cast this
      have hb := real_sqrt_bounds_of_ge_one h1'
      have him_val : (((Real.sqrt ((-A : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I).im =
          Real.sqrt ((-A : ℤ) : ℝ) := by
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      rw [him_val]
      exact ⟨by linarith only [hb.1], by linarith only [hb.2, h2'], fun _ => hb.1⟩
  have hA1_sq_le : A1 ^ 2 ≤ X0 - 1 := by dsimp [X0]; nlinarith only [sq_nonneg A2, sq_nonneg A3]
  have hA2_sq_le : A2 ^ 2 ≤ X0 - 1 := by dsimp [X0]; nlinarith only [sq_nonneg A1, sq_nonneg A3]
  have hA3_sq_le : A3 ^ 2 ≤ X0 - 1 := by dsimp [X0]; nlinarith only [sq_nonneg A1, sq_nonneg A2]
  have hbI1 := him_bounds A1 hA1_sq_le
  have hbI2 := him_bounds A2 hA2_sq_le
  have hbI3 := him_bounds A3 hA3_sq_le
  have hA3_nn : 0 ≤ A3 := by
    by_contra hlt
    have hI3_ge1 : 1 ≤ (csqrt A3).im := hbI3.2.2 (by omega)
    have h1' : |(ε3 : ℝ) * (X0 : ℝ) ^ 2 * (csqrt A3).im| = (X0 : ℝ) ^ 2 * (csqrt A3).im := by
      rw [abs_mul, abs_mul, hε3_abs, one_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg hbI3.1]
    have h2' : |(ε1 : ℝ) * (csqrt A1).im| ≤ (X0 : ℝ) - 1 := by
      rw [abs_mul, hε1_abs, one_mul, abs_of_nonneg hbI1.1]; exact hbI1.2.1
    have h3' : |(ε2 : ℝ) * (X0 : ℝ) * (csqrt A2).im| ≤ (X0 : ℝ) * ((X0 : ℝ) - 1) := by
      rw [abs_mul, abs_mul, hε2_abs, one_mul, abs_of_nonneg (by linarith only [hX0_pos_r]),
        abs_of_nonneg hbI2.1]
      nlinarith only [hbI2.2.1, hX0_pos_r]
    have heq : -(ε3 : ℝ) * (X0 : ℝ) ^ 2 * (csqrt A3).im =
        (ε1 : ℝ) * (csqrt A1).im + (ε2 : ℝ) * (X0 : ℝ) * (csqrt A2).im := by linarith only [him_eq]
    have htri := abs_add_le ((ε1 : ℝ) * (csqrt A1).im) ((ε2 : ℝ) * (X0 : ℝ) * (csqrt A2).im)
    rw [← heq, show -(ε3 : ℝ) * (X0 : ℝ) ^ 2 * (csqrt A3).im =
      -((ε3 : ℝ) * (X0 : ℝ) ^ 2 * (csqrt A3).im) by ring, abs_neg, h1'] at htri
    nlinarith only [htri, h2', h3', hI3_ge1, hX0_pos_r]
  have hI3_zero : (csqrt A3).im = 0 := by simp [csqrt, hA3_nn]
  have hA2_nn : 0 ≤ A2 := by
    by_contra hlt
    have hI2_ge1 : 1 ≤ (csqrt A2).im := hbI2.2.2 (by omega)
    rw [hI3_zero, mul_zero, add_zero] at him_eq
    have heq : -((ε2 : ℝ) * (X0 : ℝ) * (csqrt A2).im) = (ε1 : ℝ) * (csqrt A1).im := by
      linarith only [him_eq]
    have h1' : |(ε2 : ℝ) * (X0 : ℝ) * (csqrt A2).im| = (X0 : ℝ) * (csqrt A2).im := by
      rw [abs_mul, abs_mul, hε2_abs, one_mul, abs_of_nonneg (by linarith only [hX0_pos_r]),
        abs_of_nonneg hbI2.1]
    have h2' : |(ε1 : ℝ) * (csqrt A1).im| ≤ (X0 : ℝ) - 1 := by
      rw [abs_mul, hε1_abs, one_mul, abs_of_nonneg hbI1.1]; exact hbI1.2.1
    have habs : (X0 : ℝ) * (csqrt A2).im ≤ (X0 : ℝ) - 1 := by
      rw [← h1', ← abs_neg, heq]; exact h2'
    nlinarith only [habs, hI2_ge1, hX0_pos_r]
  have hI2_zero : (csqrt A2).im = 0 := by simp [csqrt, hA2_nn]
  have hA1_nn : 0 ≤ A1 := by
    by_contra hlt
    have hI1_ge1 : 1 ≤ (csqrt A1).im := hbI1.2.2 (by omega)
    rw [hI3_zero, hI2_zero, mul_zero, mul_zero, add_zero, add_zero] at him_eq
    have : |(ε1 : ℝ) * (csqrt A1).im| = 0 := by rw [him_eq, abs_zero]
    rw [abs_mul, hε1_abs, one_mul, abs_of_nonneg hbI1.1] at this
    linarith only [this, hI1_ge1]
  -- Step 2: Real part gives s1 + s2 + s3 = q ∈ ℚ; show s1, s2, s3 ∈ ℚ
  set s1 : ℝ := (ε1 : ℝ) * Real.sqrt (A1 : ℝ)
  set s2 : ℝ := (ε2 : ℝ) * (X0 : ℝ) * Real.sqrt (A2 : ℝ)
  set s3 : ℝ := (ε3 : ℝ) * (X0 : ℝ) ^ 2 * Real.sqrt (A3 : ℝ)
  have hre_eq : s1 + s2 + s3 = (q : ℝ) := by
    have h := congrArg Complex.re hsumC
    have hq_re : ((q : ℂ)).re = (q : ℝ) := by
      have : (q : ℂ) = ((q : ℝ) : ℂ) := by norm_cast
      rw [this, Complex.ofReal_re]
    have hc1 : (csqrt A1).re = Real.sqrt (A1 : ℝ) := by simp [csqrt, hA1_nn]
    have hc2 : (csqrt A2).re = Real.sqrt (A2 : ℝ) := by simp [csqrt, hA2_nn]
    have hc3 : (csqrt A3).re = Real.sqrt (A3 : ℝ) := by simp [csqrt, hA3_nn]
    have h1r : ((ε1 : ℂ) * csqrt A1).re = s1 := by
      have : (ε1 : ℂ) = ((ε1 : ℝ) : ℂ) := by norm_cast
      rw [this, Complex.re_ofReal_mul, hc1]
    have h2r : ((ε2 : ℂ) * (X0 : ℂ) * csqrt A2).re = s2 := by
      have : (ε2 : ℂ) * (X0 : ℂ) = (((ε2 : ℝ) * (X0 : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.re_ofReal_mul, hc2]
    have h3r : ((ε3 : ℂ) * (X0 : ℂ) ^ 2 * csqrt A3).re = s3 := by
      have : (ε3 : ℂ) * (X0 : ℂ) ^ 2 = (((ε3 : ℝ) * (X0 : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.re_ofReal_mul, hc3]
    simpa only [Complex.add_re, h1r, h2r, h3r, hq_re] using h
  have hs1_sq : s1 ^ 2 = (A1 : ℝ) := by
    dsimp [s1]; rw [mul_pow, hε1_sq, one_mul, Real.sq_sqrt (by exact_mod_cast hA1_nn)]
  have hs2_sq : s2 ^ 2 = ((X0 ^ 2 * A2 : ℤ) : ℝ) := by
    dsimp [s2]; push_cast
    rw [mul_pow, mul_pow, hε2_sq, one_mul, Real.sq_sqrt (by exact_mod_cast hA2_nn)]
  have hs3_sq : s3 ^ 2 = ((X0 ^ 4 * A3 : ℤ) : ℝ) := by
    dsimp [s3]; push_cast
    rw [mul_pow, mul_pow, hε3_sq, one_mul, Real.sq_sqrt (by exact_mod_cast hA3_nn)]; ring
  have hsqrt_le : ∀ A : ℤ, 0 ≤ A → A ^ 2 ≤ X0 - 1 →
      Real.sqrt (A : ℝ) ≤ (X0 : ℝ) - 1 ∧ (A = 0 ∨ 1 ≤ Real.sqrt (A : ℝ)) := by
    intro A hnn hsq
    by_cases h0 : A = 0
    · rw [h0]; simp; linarith only [hX0_pos_r]
    · have h1' : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast (show 1 ≤ A by omega)
      have h2' : (A : ℝ) ≤ (X0 : ℝ) - 1 := by
        have : A ≤ A ^ 2 := by nlinarith only [show 1 ≤ A by omega]
        exact_mod_cast (show A ≤ X0 - 1 by linarith only [this, hsq])
      have hb := real_sqrt_bounds_of_ge_one h1'
      exact ⟨by linarith only [hb.2, h2'], Or.inr hb.1⟩
  have hrb1 := hsqrt_le A1 hA1_nn hA1_sq_le
  have hrb2 := hsqrt_le A2 hA2_nn hA2_sq_le
  have hrb3 := hsqrt_le A3 hA3_nn hA3_sq_le
  have hs1_abs : |s1| ≤ (X0 : ℝ) - 1 := by
    dsimp [s1]; rw [abs_mul, hε1_abs, one_mul, abs_of_nonneg (Real.sqrt_nonneg _)]; exact hrb1.1
  have hs2_abs : |s2| ≤ (X0 : ℝ) * ((X0 : ℝ) - 1) := by
    dsimp [s2]; rw [abs_mul, abs_mul, hε2_abs, one_mul,
      abs_of_nonneg (by linarith only [hX0_pos_r]), abs_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith only [hrb2.1, hX0_pos_r]
  have hs2_gap : s2 = 0 ∨ (X0 : ℝ) ≤ |s2| := by
    rcases hrb2.2 with h0 | h1'
    · left; dsimp [s2]; rw [h0]; simp
    · right; dsimp [s2]; rw [abs_mul, abs_mul, hε2_abs, one_mul,
        abs_of_nonneg (by linarith only [hX0_pos_r]), abs_of_nonneg (Real.sqrt_nonneg _)]
      nlinarith only [h1', hX0_pos_r]
  have hs3_gap : s3 = 0 ∨ (X0 : ℝ) ^ 2 ≤ |s3| := by
    rcases hrb3.2 with h0 | h1'
    · left; dsimp [s3]; rw [h0]; simp
    · right; dsimp [s3]; rw [abs_mul, abs_mul, hε3_abs, one_mul,
        abs_of_nonneg (sq_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
      nlinarith only [h1', hX0_pos_r]
  have hrat_all : ∃ q1 q2 q3 : ℚ, s1 = (q1 : ℝ) ∧ s2 = (q2 : ℝ) ∧ s3 = (q3 : ℝ) := by
    by_cases hq0 : q = 0
    · rw [hq0, Rat.cast_zero] at hre_eq
      have hs3_zero : s3 = 0 := by
        rcases hs3_gap with h0 | hge
        · exact h0
        · have heq : -s3 = s1 + s2 := by linarith only [hre_eq]
          have htri := abs_add_le s1 s2
          rw [← heq, abs_neg] at htri
          nlinarith only [htri, hs1_abs, hs2_abs, hge, hX0_pos_r]
      rw [hs3_zero, add_zero] at hre_eq
      obtain ⟨q1, q2, h1', h2'⟩ := two_sqrt_rat (c := 0) (by simpa using hre_eq)
        hs1_sq hs2_sq hX0_pos hs1_abs hs2_gap
      exact ⟨q1, q2, 0, h1', h2', by simp [hs3_zero]⟩
    · set r : ℚ := q ^ 2 + ((X0 ^ 4 * A3 : ℤ) : ℚ) - (A1 : ℚ) - ((X0 ^ 2 * A2 : ℤ) : ℚ)
      have hprod_eq : 2 * (s1 * s2 + (q : ℝ) * s3) = (r : ℝ) := by
        have h1' : (s1 + s2) ^ 2 = ((q : ℝ) - s3) ^ 2 := by
          have : s1 + s2 = (q : ℝ) - s3 := by linarith only [hre_eq]
          rw [this]
        have hr_r : (r : ℝ) = (q : ℝ) ^ 2 + ((X0 ^ 4 * A3 : ℤ) : ℝ) - (A1 : ℝ) -
            ((X0 ^ 2 * A2 : ℤ) : ℝ) := by dsimp [r]; push_cast; ring
        nlinarith only [h1', hs1_sq, hs2_sq, hs3_sq, hr_r]
      by_cases hr0 : r = 0
      · rw [hr0, Rat.cast_zero] at hprod_eq
        have hfac0 : (s1 + s3) * (s2 + s3) = 0 := by
          have h1' : s1 * s2 + (q : ℝ) * s3 = 0 := by linarith only [hprod_eq]
          have h2' : (s1 + s3) * (s2 + s3) = s1 * s2 + (s1 + s2 + s3) * s3 := by ring
          rw [h2', hre_eq]; exact h1'
        rcases mul_eq_zero.mp hfac0 with h13 | h23
        · have hs3_zero : s3 = 0 := by
            rcases hs3_gap with h0 | hge
            · exact h0
            · have : |s3| = |s1| := by rw [show s3 = -s1 by linarith only [h13], abs_neg]
              nlinarith only [this, hge, hs1_abs, hX0_pos_r]
          have hs1_zero : s1 = 0 := by linarith only [h13, hs3_zero]
          refine ⟨0, q, 0, by simp [hs1_zero], ?_, by simp [hs3_zero]⟩
          linarith only [hre_eq, hs1_zero, hs3_zero]
        · have hs3_zero : s3 = 0 := by
            rcases hs3_gap with h0 | hge
            · exact h0
            · have : |s3| = |s2| := by rw [show s3 = -s2 by linarith only [h23], abs_neg]
              nlinarith only [this, hge, hs2_abs, hX0_pos_r]
          have hs2_zero : s2 = 0 := by linarith only [h23, hs3_zero]
          refine ⟨q, 0, 0, ?_, by simp [hs2_zero], by simp [hs3_zero]⟩
          linarith only [hre_eq, hs2_zero, hs3_zero]
      · set q3 : ℚ := ((r / 2) ^ 2 + q ^ 2 * ((X0 ^ 4 * A3 : ℤ) : ℚ) -
            (A1 : ℚ) * ((X0 ^ 2 * A2 : ℤ) : ℚ)) / (r * q)
        have hrq_ne : (r : ℝ) * (q : ℝ) ≠ 0 := by
          exact mul_ne_zero (by exact_mod_cast hr0) (by exact_mod_cast hq0)
        have hs3_eq : s3 = (q3 : ℝ) := by
          have hlin : (r : ℝ) * (q : ℝ) * s3 =
              ((r : ℝ) / 2) ^ 2 + (q : ℝ) ^ 2 * ((X0 ^ 4 * A3 : ℤ) : ℝ) -
              (A1 : ℝ) * ((X0 ^ 2 * A2 : ℤ) : ℝ) := by
            have h1' : (s1 * s2) ^ 2 = ((r : ℝ) / 2 - (q : ℝ) * s3) ^ 2 := by
              have : s1 * s2 = (r : ℝ) / 2 - (q : ℝ) * s3 := by linarith only [hprod_eq]
              rw [this]
            have h2' : (s1 * s2) ^ 2 = (A1 : ℝ) * ((X0 ^ 2 * A2 : ℤ) : ℝ) := by
              rw [mul_pow, hs1_sq, hs2_sq]
            nlinarith only [h1', h2', hs3_sq]
          dsimp [q3]; push_cast at hlin ⊢
          exact (eq_div_iff hrq_ne).mpr (by linarith only [hlin])
        have hsum12 : s1 + s2 = ((q - q3 : ℚ) : ℝ) := by
          push_cast; linarith only [hre_eq, hs3_eq]
        obtain ⟨q1, q2, h1', h2'⟩ := two_sqrt_rat hsum12 hs1_sq hs2_sq hX0_pos hs1_abs hs2_gap
        exact ⟨q1, q2, q3, h1', h2', hs3_eq⟩
  -- Step 3: Deduce integer roots r1, r2, r3, then S ∣ T and 0 < R_gt
  rcases hrat_all with ⟨q1, q2, q3, hq1, hq2, hq3⟩
  have hX0_ne_q : (X0 : ℚ) ≠ 0 := by exact_mod_cast (show X0 ≠ 0 by omega)
  have hq1_sq : q1 ^ 2 = (A1 : ℚ) := by
    have : ((q1 ^ 2 : ℚ) : ℝ) = ((A1 : ℚ) : ℝ) := by push_cast; rw [← hq1, hs1_sq]
    exact_mod_cast this
  have hq2_sq : (q2 / (X0 : ℚ)) ^ 2 = (A2 : ℚ) := by
    have h1' : ((q2 ^ 2 : ℚ) : ℝ) = (((X0 ^ 2 * A2 : ℤ) : ℚ) : ℝ) := by
      push_cast; rw [← hq2, hs2_sq]; push_cast; ring
    have h2' : q2 ^ 2 = (X0 : ℚ) ^ 2 * (A2 : ℚ) := by
      have : q2 ^ 2 = ((X0 ^ 2 * A2 : ℤ) : ℚ) := by exact_mod_cast h1'
      simpa [Int.cast_mul, Int.cast_pow] using this
    rw [div_pow, h2', mul_div_cancel_left₀ _ (pow_ne_zero 2 hX0_ne_q)]
  have hq3_sq : (q3 / (X0 : ℚ) ^ 2) ^ 2 = (A3 : ℚ) := by
    have h1' : ((q3 ^ 2 : ℚ) : ℝ) = (((X0 ^ 4 * A3 : ℤ) : ℚ) : ℝ) := by
      push_cast; rw [← hq3, hs3_sq]; push_cast; ring
    have h2' : q3 ^ 2 = (X0 : ℚ) ^ 4 * (A3 : ℚ) := by
      have : q3 ^ 2 = ((X0 ^ 4 * A3 : ℤ) : ℚ) := by exact_mod_cast h1'
      simpa [Int.cast_mul, Int.cast_pow] using this
    rw [div_pow, ← pow_mul, h2', mul_div_cancel_left₀ _ (pow_ne_zero 4 hX0_ne_q)]
  obtain ⟨r1, hr1_q, hr1_sq⟩ := rat_isInt_of_sq_int hq1_sq
  obtain ⟨r2, hr2_q, hr2_sq⟩ := rat_isInt_of_sq_int hq2_sq
  obtain ⟨r3, hr3_q, hr3_sq⟩ := rat_isInt_of_sq_int hq3_sq
  have hZ_eq : Z = -D * (r1 + r2 * X0 + r3 * X0 ^ 2) := by
    have hq_sum : q = q1 + q2 + q3 := by
      have : ((q : ℚ) : ℝ) = ((q1 + q2 + q3 : ℚ) : ℝ) := by
        push_cast; linarith only [hre_eq, hq1, hq2, hq3]
      exact_mod_cast this
    have hq2' : q2 = (r2 : ℚ) * (X0 : ℚ) := by
      rw [← hr2_q, div_mul_cancel₀ _ hX0_ne_q]
    have hq3' : q3 = (r3 : ℚ) * (X0 : ℚ) ^ 2 := by
      rw [← hr3_q, div_mul_cancel₀ _ (pow_ne_zero 2 hX0_ne_q)]
    have hD_ne_q : (D : ℚ) ≠ 0 := by exact_mod_cast hD_ne
    have hZq : (Z : ℚ) = -(D : ℚ) * ((r1 : ℚ) + (r2 : ℚ) * (X0 : ℚ) + (r3 : ℚ) * (X0 : ℚ) ^ 2) := by
      have h1' : (D : ℚ) * q = -(Z : ℚ) := by dsimp [q]; exact mul_div_cancel₀ _ hD_ne_q
      rw [hq_sum, hr1_q, hq2', hq3'] at h1'
      linarith only [h1']
    exact_mod_cast hZq
  -- Bound |r1 + r2*X0 + r3*X0^2| ≤ X0^3 - 1 so U := T^2 + X0^3 - (r1 + r2*X0 + r3*X0^2) ≥ T^2 + 1
  have hr_abs : ∀ r A : ℤ, r ^ 2 = A → A ^ 2 ≤ X0 - 1 → |r| ≤ X0 - 1 := by
    intro r A hr hA
    have h1' : |r| ≤ r ^ 2 := by
      rcases le_or_gt 0 r with hnn | hneg
      · rw [abs_of_nonneg hnn]; nlinarith only [hnn]
      · rw [abs_of_neg hneg]; nlinarith only [hneg]
    have h2' : A ≤ A ^ 2 := by
      have : 0 ≤ A := by rw [← hr]; exact sq_nonneg r
      nlinarith only [this]
    linarith only [h1', hr, h2', hA]
  have habs1 : |r1| ≤ X0 - 1 := hr_abs r1 A1 hr1_sq hA1_sq_le
  have habs2 : |r2| ≤ X0 - 1 := hr_abs r2 A2 hr2_sq hA2_sq_le
  have habs3 : |r3| ≤ X0 - 1 := hr_abs r3 A3 hr3_sq hA3_sq_le
  set U : ℤ := T ^ 2 + X0 ^ 3 - (r1 + r2 * X0 + r3 * X0 ^ 2)
  have hU_ge : T ^ 2 + 1 ≤ U := by
    have h1' : r1 ≤ X0 - 1 := (abs_le.mp habs1).2
    have h2' : r2 * X0 ≤ (X0 - 1) * X0 := by nlinarith only [(abs_le.mp habs2).2, hX0_pos]
    have h3' : r3 * X0 ^ 2 ≤ (X0 - 1) * X0 ^ 2 := by
      nlinarith only [(abs_le.mp habs3).2, sq_nonneg X0]
    dsimp [U]; nlinarith only [h1', h2', h3']
  have hU_pos : 1 ≤ U := by nlinarith only [hU_ge, sq_nonneg T]
  have hDU : T ^ 2 + S ^ 2 * m = S ^ 2 * (2 * R_gt - 1) * U := by
    dsimp [U, D, Z] at hZ_eq ⊢; linarith only [hZ_eq]
  have hST_dvd : S ∣ T := by
    set k : ℤ := (2 * R_gt - 1) * U - m
    have hT2 : T ^ 2 = S ^ 2 * k := by dsimp [k]; linarith only [hDU]
    have hS_ne_q : (S : ℚ) ≠ 0 := by exact_mod_cast hS
    have hq_sq : ((T : ℚ) / (S : ℚ)) ^ 2 = (k : ℚ) := by
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hS_ne_q)]
      have : (T : ℚ) ^ 2 = (S : ℚ) ^ 2 * (k : ℚ) := by exact_mod_cast hT2
      linarith only [this]
    obtain ⟨u, hu, _⟩ := rat_isInt_of_sq_int hq_sq
    refine ⟨u, ?_⟩
    have h1' : (T : ℚ) = (S : ℚ) * (u : ℚ) := by
      have : (T : ℚ) / (S : ℚ) = (u : ℚ) := hu
      rw [div_eq_iff hS_ne_q] at this
      linarith only [this]
    exact_mod_cast h1'
  have hR_pos : 0 < R_gt := by
    have hS2_pos : 1 ≤ S ^ 2 := by
      have h1' : (1 : ℤ) ≤ S.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hS
      have hsq : S ^ 2 = (S.natAbs : ℤ) ^ 2 := (Int.natAbs_sq S).symm
      nlinarith only [h1', hsq]
    have hlhs_nn : 0 ≤ T ^ 2 + S ^ 2 * m := by
      nlinarith only [sq_nonneg T, hS2_pos, hm]
    have hSU_pos : 1 ≤ S ^ 2 * U := by nlinarith only [hS2_pos, hU_pos]
    have h2R1_nn : 0 ≤ 2 * R_gt - 1 := by nlinarith only [hDU, hlhs_nn, hSU_pos]
    omega
  exact ⟨⟨r1, by rw [← hr1_sq, sq]⟩, ⟨r2, by rw [← hr2_sq, sq]⟩, ⟨r3, by rw [← hr3_sq, sq]⟩,
    hST_dvd, hR_pos⟩

/-! ### 4.3. Base-2 carry lemmas, Sun Lemma 2.3, Multinomial Expansion, and Sun Lemma 2.4 -/

private lemma noCarry_two_mul (a b : ℕ) : NoCarry (2 * a) (2 * b) ↔ NoCarry a b := by
  unfold NoCarry
  rw [← mul_add, sigma2_two_mul, sigma2_two_mul, sigma2_two_mul]

private lemma noCarry_base_pow2 {L T : ℕ} (_hL : 0 < L) {f g : ℕ → ℕ}
    (hf : ∀ t < T, f t < 2 ^ L) (hg : ∀ t < T, g t < 2 ^ L) :
    NoCarry (∑ t ∈ Finset.range T, f t * (2 ^ L) ^ t)
            (∑ t ∈ Finset.range T, g t * (2 ^ L) ^ t) ↔
      ∀ t < T, NoCarry (f t) (g t) := by
  induction T generalizing f g with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, NoCarry, sigma2_zero, add_zero]
    exact ⟨fun _ t ht => absurd ht (Nat.not_lt_zero t), fun _ => trivial⟩
  | succ T ihT =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [pow_zero, mul_one]
    have hfac : ∀ h : ℕ → ℕ,
        ∑ t ∈ Finset.range T, h (t + 1) * (2 ^ L) ^ (t + 1) =
          (∑ t ∈ Finset.range T, h (t + 1) * (2 ^ L) ^ t) * 2 ^ L := by
      intro h
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => by rw [pow_succ]; ring
    rw [hfac f, hfac g, add_comm _ (f 0), add_comm _ (g 0),
      noCarry_split_pow2 (hf 0 (Nat.succ_pos T)) (hg 0 (Nat.succ_pos T))]
    rw [ihT (fun t ht => hf (t + 1) (Nat.succ_lt_succ ht))
      (fun t ht => hg (t + 1) (Nat.succ_lt_succ ht))]
    constructor
    · rintro ⟨h0, hrest⟩ t ht
      cases t with
      | zero => exact h0
      | succ t => exact hrest t (Nat.lt_of_succ_lt_succ ht)
    · intro hall
      exact ⟨hall 0 (Nat.succ_pos T), fun t ht => hall (t + 1) (Nat.succ_lt_succ ht)⟩

private lemma noCarry_compl_zero_iff {x eB : ℕ} (hx : x < 2 ^ eB) :
    NoCarry x (2 ^ eB - 1) ↔ x = 0 := by
  have h1 := bitLe_iff_noCarry_complement (x := x) (z := 0) (k := eB) hx (Nat.two_pow_pos eB)
  rw [Nat.sub_zero] at h1
  rw [← h1, bitLe_zero_iff]

private lemma noCarry_compl_pow2_iff {x eb eB : ℕ} (heb : eb ≤ eB) (hx : x < 2 ^ eB) :
    NoCarry x (2 ^ eB - 2 ^ eb) ↔ x < 2 ^ eb := by
  have hpos : 1 ≤ 2 ^ eb := Nat.one_le_two_pow
  have hle : 2 ^ eb ≤ 2 ^ eB := Nat.pow_le_pow_right (by norm_num) heb
  have hsub : 2 ^ eB - 2 ^ eb = 2 ^ eB - 1 - (2 ^ eb - 1) := by omega
  rw [hsub, ← bitLe_iff_noCarry_complement hx (by omega), bitLe_two_pow_sub_one_iff]

/-- Sun Lemma 2.3 (`p = 2`) for exponents `n_i = (δ + 1)^i`, `i = 1, ..., ν`. -/
private theorem lemma_2_3_pow2 {ν δ eb eB c C : ℕ} (_hν : 1 ≤ ν) (hδ : 1 ≤ δ)
    (heb : eb ≤ eB) (heB : 0 < eB)
    (hC_lo : 2 ^ eb * (2 ^ eB) ^ ((δ + 1) ^ ν) ≤ C)
    (hC_hi : C ≤ (2 ^ eB) ^ ((δ + 1) ^ ν + 1)) :
    let B := 2 ^ eB
    let b := 2 ^ eb
    let n_last := (δ + 1) ^ ν
    let isSlot : ℕ → Prop := fun j => ∃ i : Fin ν, j = (δ + 1) ^ (i.1 + 1)
    letI : DecidablePred isSlot := fun j =>
      inferInstanceAs (Decidable (∃ i : Fin ν, j = (δ + 1) ^ (i.1 + 1)))
    let M := ∑ j ∈ Finset.range (n_last + 1), (if isSlot j then B - b else B - 1) * B ^ j
    (∃ z : Fin ν → ℕ, (∀ i, z i < b) ∧ c = ∑ i : Fin ν, z i * B ^ ((δ + 1) ^ (i.1 + 1))) ↔
      (c < C ∧ NoCarry c M) := by
  dsimp only
  set B := 2 ^ eB
  set b := 2 ^ eb
  set n_last := (δ + 1) ^ ν
  have hB_pos : 0 < B := Nat.two_pow_pos eB
  have hb_pos : 0 < b := Nat.two_pow_pos eb
  have hb_le_B : b ≤ B := Nat.pow_le_pow_right (by norm_num) heb
  have hpow_inj : ∀ i1 i2 : Fin ν, (δ + 1) ^ (i1.1 + 1) = (δ + 1) ^ (i2.1 + 1) → i1 = i2 := by
    intro i1 i2 heq
    have := Nat.pow_right_injective (by omega : 2 ≤ δ + 1) heq
    exact Fin.ext (by omega)
  have hpow_le : ∀ i : Fin ν, (δ + 1) ^ (i.1 + 1) ≤ n_last := fun i =>
    Nat.pow_le_pow_right (by omega) i.2
  let isSlot : ℕ → Prop := fun j => ∃ i : Fin ν, j = (δ + 1) ^ (i.1 + 1)
  let _ : DecidablePred isSlot := fun j =>
    inferInstanceAs (Decidable (∃ i : Fin ν, j = (δ + 1) ^ (i.1 + 1)))
  let mDig : ℕ → ℕ := fun j => if isSlot j then B - b else B - 1
  have hmDig_lt : ∀ j < n_last + 1, mDig j < B := fun j _ => by
    dsimp [mDig]; split_ifs <;> omega
  constructor
  · rintro ⟨z, hz_lt, rfl⟩
    let cDig : ℕ → ℕ := fun j =>
      if h : ∃ i : Fin ν, j = (δ + 1) ^ (i.1 + 1) then z (Classical.choose h) else 0
    have hcDig_lt : ∀ j < n_last + 1, cDig j < B := fun j _ => by
      dsimp [cDig]; split_ifs with h
      · exact lt_of_lt_of_le (hz_lt _) hb_le_B
      · exact hB_pos
    have hc_eq : ∑ i : Fin ν, z i * B ^ ((δ + 1) ^ (i.1 + 1)) =
        ∑ j ∈ Finset.range (n_last + 1), cDig j * B ^ j := by
      have h1 : ∑ j ∈ Finset.range (n_last + 1), cDig j * B ^ j =
          ∑ j ∈ (Finset.univ.image (fun i : Fin ν => (δ + 1) ^ (i.1 + 1))), cDig j * B ^ j := by
        symm
        refine Finset.sum_subset ?_ ?_
        · intro j hj
          rcases Finset.mem_image.mp hj with ⟨i, _, rfl⟩
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hpow_le i))
        · intro j _ hj_not
          have hns : ¬ isSlot j := by
            rintro ⟨i, rfl⟩
            exact hj_not (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
          simp [cDig, isSlot] at hns ⊢
          simp [hns]
      rw [h1, Finset.sum_image (fun i1 _ i2 _ h => hpow_inj i1 i2 h)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hex : ∃ i' : Fin ν, (δ + 1) ^ (i.1 + 1) = (δ + 1) ^ (i'.1 + 1) := ⟨i, rfl⟩
      have hch : Classical.choose hex = i := (hpow_inj _ _ (Classical.choose_spec hex)).symm
      dsimp [cDig]
      rw [dif_pos hex, hch]
    have hc_lt_C : ∑ i : Fin ν, z i * B ^ ((δ + 1) ^ (i.1 + 1)) < C := by
      rw [hc_eq, Finset.sum_range_succ]
      have hlast : cDig n_last ≤ b - 1 := by
        dsimp [cDig]; split_ifs with h
        · have := hz_lt (Classical.choose h); omega
        · omega
      have hrest : ∑ j ∈ Finset.range n_last, cDig j * B ^ j < B ^ n_last :=
        sum_digits_lt hB_pos (fun j hj => hcDig_lt j (by omega))
      have hmul : cDig n_last * B ^ n_last + B ^ n_last ≤ b * B ^ n_last := by
        have : (cDig n_last + 1) * B ^ n_last ≤ b * B ^ n_last :=
          Nat.mul_le_mul_right _ (by omega)
        linarith only [this]
      linarith only [hrest, hmul, hC_lo]
    refine ⟨hc_lt_C, ?_⟩
    rw [hc_eq, noCarry_base_pow2 heB hcDig_lt hmDig_lt]
    intro j hj
    dsimp [cDig, mDig, isSlot]
    by_cases hs : ∃ i : Fin ν, j = (δ + 1) ^ (i.1 + 1)
    · rw [dif_pos hs, if_pos hs]
      exact (noCarry_compl_pow2_iff heb (lt_of_lt_of_le (hz_lt _) hb_le_B)).mpr (hz_lt _)
    · rw [dif_neg hs, if_neg hs]
      exact (noCarry_compl_zero_iff hB_pos).mpr rfl
  · rintro ⟨hc_lt_C, hnc⟩
    have hc_lt_B : c < B ^ (n_last + 1) := lt_of_lt_of_le hc_lt_C hC_hi
    have hc_sum := eq_sum_digits hB_pos hc_lt_B
    let cDig : ℕ → ℕ := fun j => (c / B ^ j) % B
    have hcDig_lt : ∀ j < n_last + 1, cDig j < B := fun j _ => Nat.mod_lt _ hB_pos
    rw [hc_sum] at hnc
    have hnc_dig := (noCarry_base_pow2 heB hcDig_lt hmDig_lt).mp hnc
    refine ⟨fun i => cDig ((δ + 1) ^ (i.1 + 1)), ?_, ?_⟩
    · intro i
      have hj := Nat.lt_succ_of_le (hpow_le i)
      have h1 := hnc_dig _ hj
      have hs : isSlot ((δ + 1) ^ (i.1 + 1)) := ⟨i, rfl⟩
      dsimp [mDig] at h1
      rw [if_pos hs] at h1
      exact (noCarry_compl_pow2_iff heb (hcDig_lt _ hj)).mp h1
    · rw [hc_sum]
      have h1 : ∑ j ∈ Finset.range (n_last + 1), cDig j * B ^ j =
          ∑ j ∈ (Finset.univ.image (fun i : Fin ν => (δ + 1) ^ (i.1 + 1))), cDig j * B ^ j := by
        symm
        refine Finset.sum_subset ?_ ?_
        · intro j hj
          rcases Finset.mem_image.mp hj with ⟨i, _, rfl⟩
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hpow_le i))
        · intro j hj hj_not
          have hns : ¬ isSlot j := by
            rintro ⟨i, rfl⟩
            exact hj_not (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
          have h2 := hnc_dig j (Finset.mem_range.mp hj)
          dsimp [mDig] at h2
          rw [if_neg hns] at h2
          have h0 : cDig j = 0 := (noCarry_compl_zero_iff (hcDig_lt j (Finset.mem_range.mp hj))).mp h2
          simp [h0]
      rw [h1, Finset.sum_image (fun i1 _ i2 _ h => hpow_inj i1 i2 h)]

/-- Index set `{ d : Fin m → ℕ | ∑ s, d s ≤ k }` for multinomial expansions. -/
private def idxSet (m k : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m => Finset.range (k + 1)).filter fun d => ∑ s : Fin m, d s ≤ k

private lemma mem_idxSet {m k : ℕ} {d : Fin m → ℕ} :
    d ∈ idxSet m k ↔ ∑ s : Fin m, d s ≤ k := by
  simp only [idxSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, and_iff_right_iff_imp]
  intro hsum s
  have hle : d s ≤ ∑ t : Fin m, d t :=
    Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
  omega

private def factProd {m : ℕ} (k : ℕ) (d : Fin m → ℕ) : ℕ :=
  (∏ s : Fin m, (d s)!) * (k - ∑ s : Fin m, d s)!

private lemma factProd_pos {m : ℕ} (k : ℕ) (d : Fin m → ℕ) : 0 < factProd k d := by
  dsimp [factProd]
  exact Nat.mul_pos (Finset.prod_pos fun _ _ => Nat.factorial_pos _) (Nat.factorial_pos _)

private lemma factProd_dvd_factorial {m k : ℕ} :
    ∀ d ∈ idxSet m k, factProd k d ∣ k ! := by
  induction m generalizing k with
  | zero =>
    intro d _
    simp [factProd]
  | succ m ihm =>
    intro d hd
    have hsum : ∑ s : Fin (m + 1), d s ≤ k := mem_idxSet.mp hd
    rw [Fin.sum_univ_castSucc] at hsum
    set j := d (Fin.last m)
    set d' : Fin m → ℕ := fun s => d s.castSucc
    have hsum' : ∑ s : Fin m, d' s + j ≤ k := hsum
    have hj_le : j ≤ k := by omega
    have hd'_mem : d' ∈ idxSet m (k - j) := mem_idxSet.mpr (by omega)
    have hih := ihm d' hd'_mem
    have hch : k.choose j * j ! * (k - j)! = k ! := Nat.choose_mul_factorial_mul_factorial hj_le
    have hprod_eq : factProd k d = j ! * factProd (k - j) d' := by
      dsimp [factProd, d', j]
      rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc, Nat.sub_add_eq, Nat.sub_right_comm]
      ring
    rw [hprod_eq]
    rcases hih with ⟨q, hq⟩
    refine ⟨k.choose j * q, ?_⟩
    calc k ! = k.choose j * j ! * (k - j)! := hch.symm
      _ = k.choose j * j ! * (factProd (k - j) d' * q) := by rw [hq]
      _ = j ! * factProd (k - j) d' * (k.choose j * q) := by ring

private lemma multinom_expand_pow {R : Type*} [CommRing R] {m : ℕ} :
    ∀ (k : ℕ) (u : Fin m → R),
      (1 + ∑ s : Fin m, u s) ^ k =
        ∑ d ∈ idxSet m k, ((k ! / factProd k d : ℕ) : R) * ∏ s : Fin m, u s ^ d s := by
  induction m with
  | zero =>
    intro k u
    have hidx : idxSet 0 k = {Fin.elim0} := by
      ext d; simp only [mem_idxSet, Finset.mem_singleton]
      exact ⟨fun _ => funext fun i => Fin.elim0 i, fun _ => by simp⟩
    rw [hidx, Finset.sum_singleton]
    have hfp : factProd k Fin.elim0 = k ! := by simp [factProd]
    rw [hfp, Nat.div_self (Nat.factorial_pos k)]
    simp
  | succ m ihm =>
    intro k u
    rw [Fin.sum_univ_castSucc, show 1 + ((∑ s : Fin m, u s.castSucc) + u (Fin.last m)) =
      u (Fin.last m) + (1 + ∑ s : Fin m, u s.castSucc) by ring, add_pow]
    have hinner : ∀ j ∈ Finset.range (k + 1),
        u (Fin.last m) ^ j * (1 + ∑ s : Fin m, u s.castSucc) ^ (k - j) * (k.choose j : R) =
          ∑ d' ∈ idxSet m (k - j),
            ((k ! / factProd k (Fin.snoc d' j) : ℕ) : R) *
              ∏ s : Fin (m + 1), u s ^ (Fin.snoc d' j) s := by
      intro j hj
      have hj_le : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [ihm (k - j) (fun s => u s.castSucc), Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d' hd' => ?_
      have hd'_sum : ∑ s : Fin m, d' s ≤ k - j := mem_idxSet.mp hd'
      have hprod_snoc : ∏ s : Fin (m + 1), u s ^ (Fin.snoc d' j : Fin (m + 1) → ℕ) s =
          (∏ s : Fin m, u s.castSucc ^ d' s) * u (Fin.last m) ^ j := by
        rw [Fin.prod_univ_castSucc]
        simp [Fin.snoc_castSucc, Fin.snoc_last]
      have hfp_snoc : factProd k (Fin.snoc d' j) = j ! * factProd (k - j) d' := by
        dsimp [factProd]
        rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Nat.sub_add_eq]
        rw [Nat.sub_right_comm]; ring
      have hcoeff_nat : k.choose j * ((k - j)! / factProd (k - j) d') =
          k ! / factProd k (Fin.snoc d' j) := by
        have hdvd := factProd_dvd_factorial d' hd'
        have hfp_pos : 0 < factProd (k - j) d' := factProd_pos (k - j) d'
        have hch := Nat.choose_mul_factorial_mul_factorial hj_le
        apply Nat.eq_of_mul_eq_mul_right (mul_pos (Nat.factorial_pos j) hfp_pos)
        rw [← hfp_snoc, Nat.div_mul_cancel (factProd_dvd_factorial (Fin.snoc d' j) (by
          rw [mem_idxSet, Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last]; omega))]
        calc k.choose j * ((k - j)! / factProd (k - j) d') * factProd k (Fin.snoc d' j)
            = k.choose j * ((k - j)! / factProd (k - j) d') * (j ! * factProd (k - j) d') := by rw [hfp_snoc]
          _ = k.choose j * j ! * (((k - j)! / factProd (k - j) d') * factProd (k - j) d') := by ring
          _ = k.choose j * j ! * (k - j)! := by rw [Nat.div_mul_cancel hdvd]
          _ = k ! := hch
      rw [hprod_snoc, ← hcoeff_nat]
      push_cast; ring
    rw [Finset.sum_congr rfl hinner]
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij (fun p => Fin.snoc p.2 p.1) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_sigma, Finset.mem_range, mem_idxSet] at hp
      rw [mem_idxSet, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]; omega
    · intro p1 _ p2 _ heq
      have hlast := congrFun heq (Fin.last m)
      simp only [Fin.snoc_last] at hlast
      have hinit : p1.2 = p2.2 := by
        funext s
        have := congrFun heq s.castSucc
        simpa [Fin.snoc_castSucc] using this
      cases p1; cases p2; simp only at hlast hinit; subst hlast; subst hinit; rfl
    · intro d hd
      have hsum : ∑ s : Fin (m + 1), d s ≤ k := mem_idxSet.mp hd
      rw [Fin.sum_univ_castSucc] at hsum
      refine ⟨⟨d (Fin.last m), fun s => d s.castSucc⟩, ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, mem_idxSet]
        dsimp only
        exact ⟨by omega, by omega⟩
      · funext s
        refine Fin.lastCases ?_ (fun i => ?_) s
        · simp [Fin.snoc_last]
        · simp [Fin.snoc_castSucc]
    · intro _ _; rfl

private def wt {m : ℕ} (δ : ℕ) (d : Fin m → ℕ) : ℕ :=
  ∑ s : Fin m, d s * (δ + 1) ^ s.1

private lemma wt_lt {m δ : ℕ} {d : Fin m → ℕ} (hd : d ∈ idxSet m δ) :
    wt δ d < (δ + 1) ^ m := by
  have hsum := mem_idxSet.mp hd
  have h1 : wt δ d = ∑ t ∈ Finset.range m, (if h : t < m then d ⟨t, h⟩ else 0) * (δ + 1) ^ t := by
    dsimp [wt]
    rw [← Fin.sum_univ_eq_sum_range (fun t => (if h : t < m then d ⟨t, h⟩ else 0) * (δ + 1) ^ t) m]
    refine Finset.sum_congr rfl fun s _ => by simp [s.2]
  rw [h1]
  exact sum_digits_lt (by omega) (fun t ht => by
    rw [dif_pos ht]
    have hle : d ⟨t, ht⟩ ≤ ∑ s : Fin m, d s :=
      Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    omega)

private lemma wt_le_mul {ν δ : ℕ} {d : Fin (ν + 1) → ℕ} (hd : d ∈ idxSet (ν + 1) δ) :
    wt δ d ≤ δ * (δ + 1) ^ ν := by
  have hsum := mem_idxSet.mp hd
  dsimp [wt]
  calc ∑ s : Fin (ν + 1), d s * (δ + 1) ^ s.1
      ≤ ∑ s : Fin (ν + 1), d s * (δ + 1) ^ ν :=
        Finset.sum_le_sum fun s _ =>
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ s.2))
    _ = (∑ s : Fin (ν + 1), d s) * (δ + 1) ^ ν := (Finset.sum_mul _ _ _).symm
    _ ≤ δ * (δ + 1) ^ ν := Nat.mul_le_mul_right _ hsum

private lemma wt_injOn {m δ : ℕ} : Set.InjOn (wt δ) (idxSet m δ : Set (Fin m → ℕ)) := by
  intro d1 hd1 d2 hd2 heq
  have hs1 := mem_idxSet.mp (Finset.mem_coe.mp hd1)
  have hs2 := mem_idxSet.mp (Finset.mem_coe.mp hd2)
  have hsum_eq :
      ∑ t ∈ Finset.range m, (if h : t < m then d1 ⟨t, h⟩ else 0) * (δ + 1) ^ t =
        ∑ t ∈ Finset.range m, (if h : t < m then d2 ⟨t, h⟩ else 0) * (δ + 1) ^ t := by
    have conv : ∀ d : Fin m → ℕ,
        wt δ d = ∑ t ∈ Finset.range m, (if h : t < m then d ⟨t, h⟩ else 0) * (δ + 1) ^ t := by
      intro d; dsimp [wt]
      rw [← Fin.sum_univ_eq_sum_range (fun t => (if h : t < m then d ⟨t, h⟩ else 0) * (δ + 1) ^ t) m]
      refine Finset.sum_congr rfl fun s _ => by simp [s.2]
    rw [← conv d1, ← conv d2, heq]
  have huniq := sum_digits_unique (B := δ + 1) (T := m)
    (fun t ht => by
      rw [dif_pos ht]
      have hle : d1 ⟨t, ht⟩ ≤ ∑ s : Fin m, d1 s :=
        Finset.single_le_sum (f := d1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      omega)
    (fun t ht => by
      rw [dif_pos ht]
      have hle : d2 ⟨t, ht⟩ ≤ ∑ s : Fin m, d2 s :=
        Finset.single_le_sum (f := d2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      omega)
    hsum_eq
  funext ⟨t, ht⟩
  have := huniq t ht
  simpa [dif_pos ht] using this

private lemma mvPoly_eval_eq_sum_idxSet {m δ : ℕ} (P : MvPolynomial (Fin m) ℤ)
    (hdeg : P.totalDegree ≤ δ) (v : Fin m → ℤ) :
    MvPolynomial.eval v P =
      ∑ d ∈ idxSet m δ, P.coeff (Finsupp.equivFunOnFinite.symm d) * ∏ s : Fin m, v s ^ d s := by
  rw [MvPolynomial.eval_eq']
  have hsub : P.support.image Finsupp.equivFunOnFinite ⊆ idxSet m δ := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨e, he, rfl⟩
    rw [mem_idxSet]
    have hle : e.sum (fun _ k => k) ≤ P.totalDegree := Finset.le_sup (f := fun s : Fin m →₀ ℕ => s.sum fun _ k => k) he
    have heq : ∑ s : Fin m, (Finsupp.equivFunOnFinite e) s = e.sum (fun _ k => k) := by
      dsimp [Finsupp.sum]
      symm
      exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.mp hi
    omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun e1 _ e2 _ h => Finsupp.equivFunOnFinite.injective h)]
    refine Finset.sum_congr rfl fun e _ => by simp
  · intro d _ hd_not
    have hns : Finsupp.equivFunOnFinite.symm d ∉ P.support := fun hmem =>
      hd_not (Finset.mem_image.mpr ⟨Finsupp.equivFunOnFinite.symm d, hmem, by simp⟩)
    rw [MvPolynomial.notMem_support_iff.mp hns, zero_mul]

private lemma poly_eval_eq_sum_range_of_coeff_zero {p : Polynomial ℤ} {N : ℕ}
    (hzero : ∀ k, N ≤ k → p.coeff k = 0) (x : ℤ) :
    p.eval x = ∑ k ∈ Finset.range N, p.coeff k * x ^ k := by
  rw [Polynomial.eval_eq_sum]
  refine Finset.sum_subset ?_ ?_
  · intro k hk
    rw [Finset.mem_range]
    by_contra hge
    exact Polynomial.mem_support_iff.mp hk (hzero k (by omega))
  · intro k _ hk_not
    rw [Polynomial.notMem_support_iff.mp hk_not]; dsimp only; rw [zero_mul]

/-- Sun's `D(ℬ)` polynomial evaluated at an integer `ℬ`. -/
private def sunD {ν : ℕ} (δ : ℕ) (P : MvPolynomial (Fin (ν + 1)) ℤ) (B : ℤ) : ℤ :=
  ∑ d ∈ idxSet (ν + 1) δ,
    ((factProd δ d : ℤ) * P.coeff (Finsupp.equivFunOnFinite.symm d)) *
      B ^ ((δ + 1) ^ (ν + 1) - wt δ d)

/-- Sun Lemma 2.4 (`p = 2`). -/
private theorem lemma_2_4_pow2 {ν δ L eB eX : ℕ} (P : MvPolynomial (Fin (ν + 1)) ℤ)
    (hdeg : P.totalDegree ≤ δ) (_hδ : 1 ≤ δ) (_hL : 1 ≤ L)
    (hcoeff_le : ∀ d ∈ idxSet (ν + 1) δ, |P.coeff (Finsupp.equivFunOnFinite.symm d)| ≤ (L : ℤ))
    (z : Fin (ν + 1) → ℕ)
    (heX_lt : eX < eB)
    (hX_gt : δ ! * L * (1 + ∑ s : Fin (ν + 1), z s) ^ δ < 2 ^ eX) :
    let B : ℕ := 2 ^ eB
    let X : ℕ := 2 ^ eX
    let n_ν : ℕ := (δ + 1) ^ ν
    let n_next : ℕ := (δ + 1) ^ (ν + 1)
    let c_val : ℕ := 1 + ∑ s : Fin (ν + 1), z s * B ^ ((δ + 1) ^ s.1)
    let K_int : ℤ := (c_val : ℤ) ^ δ * sunD δ P (B : ℤ) +
      (X : ℤ) * ∑ i ∈ Finset.range ((2 * δ + 1) * n_ν + 1), (B : ℤ) ^ i
    0 < K_int ∧ K_int < (B : ℤ) ^ ((2 * δ + 1) * n_ν + 1) ∧
      (MvPolynomial.eval (fun s => (z s : ℤ)) P = 0 ↔
        NoCarry K_int.toNat ((X - 1) * B ^ n_next)) := by
  dsimp only
  set B : ℕ := 2 ^ eB
  set X : ℕ := 2 ^ eX
  set n_ν : ℕ := (δ + 1) ^ ν
  set n_next : ℕ := (δ + 1) ^ (ν + 1)
  set Ktop : ℕ := (2 * δ + 1) * n_ν
  have heB_pos : 0 < eB := by omega
  have hB_pos : 0 < B := Nat.two_pow_pos eB
  have hX_pos : 0 < X := Nat.two_pow_pos eX
  have h2X_le_B : 2 * X ≤ B := by
    have : 2 ^ (eX + 1) ≤ 2 ^ eB := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ'] at this; exact this
  -- Define C_poly and D_poly in Polynomial ℤ
  set C_poly : Polynomial ℤ :=
    (1 + ∑ s : Fin (ν + 1), Polynomial.C (z s : ℤ) * Polynomial.X ^ ((δ + 1) ^ s.1)) ^ δ
  set D_poly : Polynomial ℤ :=
    ∑ d ∈ idxSet (ν + 1) δ,
      Polynomial.C ((factProd δ d : ℤ) * P.coeff (Finsupp.equivFunOnFinite.symm d)) *
        Polynomial.X ^ (n_next - wt δ d)
  have hC_expand : C_poly = ∑ d ∈ idxSet (ν + 1) δ,
      Polynomial.C (((δ ! / factProd δ d : ℕ) : ℤ) * ∏ s : Fin (ν + 1), (z s : ℤ) ^ d s) *
        Polynomial.X ^ (wt δ d) := by
    dsimp [C_poly]
    rw [multinom_expand_pow δ (fun s : Fin (ν + 1) => Polynomial.C (z s : ℤ) * Polynomial.X ^ ((δ + 1) ^ s.1))]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hprod_split :
        ∏ s : Fin (ν + 1), (Polynomial.C (z s : ℤ) * Polynomial.X ^ ((δ + 1) ^ s.1)) ^ d s =
          Polynomial.C (∏ s : Fin (ν + 1), (z s : ℤ) ^ d s) * Polynomial.X ^ (wt δ d) := by
      simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, ← pow_mul,
        Finset.prod_pow_eq_pow_sum]
      congr 2
      dsimp [wt]
      refine Finset.sum_congr rfl fun s _ => mul_comm _ _
    rw [hprod_split, map_mul, ← mul_assoc]
    congr 1
  have hC_eval_B : C_poly.eval (B : ℤ) =
      ((1 + ∑ s : Fin (ν + 1), z s * B ^ ((δ + 1) ^ s.1) : ℕ) : ℤ) ^ δ := by
    dsimp [C_poly]
    simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    push_cast; rfl
  have hD_eval_B : D_poly.eval (B : ℤ) = sunD δ P (B : ℤ) := by
    dsimp [D_poly, sunD]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rfl
  -- Support / zero-coeff bounds for C_poly, D_poly, and C_poly * D_poly
  have hC_coeff_nn : ∀ i : ℕ, 0 ≤ C_poly.coeff i := by
    intro i
    rw [hC_expand, Polynomial.finsetSum_coeff]
    refine Finset.sum_nonneg fun d _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs
    · exact mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg _) _)
    · exact le_rfl
  have hC_coeff_zero : ∀ i, δ * n_ν < i → C_poly.coeff i = 0 := by
    intro i hi
    rw [hC_expand, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [Polynomial.coeff_C_mul_X_pow, if_neg]
    have := wt_le_mul hd
    dsimp [n_ν] at hi; omega
  have hD_coeff_zero : ∀ j, n_next < j → D_poly.coeff j = 0 := by
    intro j hj
    dsimp [D_poly]
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow, if_neg]
    omega
  have hCD_coeff_zero : ∀ k, Ktop + 1 ≤ k → (C_poly * D_poly).coeff k = 0 := by
    intro k hk
    rw [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => C_poly.coeff a * D_poly.coeff b)]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hnn : n_next = (δ + 1) * n_ν := by dsimp [n_next, n_ν]; rw [pow_succ']
    by_cases h1 : δ * n_ν < i
    · rw [hC_coeff_zero i h1, zero_mul]
    · have hsum_eq : (2 * δ + 1) * n_ν = δ * n_ν + n_next := by rw [hnn]; ring
      have hj : n_next < k - i := by dsimp [Ktop] at hk; omega
      rw [hD_coeff_zero (k - i) hj, mul_zero]
  -- Bound |D_poly.coeff j| ≤ δ! * L (each j matched by at most one d by wt_injOn)
  have hD_coeff_abs : ∀ j : ℕ, |D_poly.coeff j| ≤ (δ ! : ℤ) * (L : ℤ) := by
    intro j
    dsimp [D_poly]
    rw [Polynomial.finsetSum_coeff]
    have hterm : ∀ d ∈ idxSet (ν + 1) δ,
        (Polynomial.C ((factProd δ d : ℤ) * P.coeff (Finsupp.equivFunOnFinite.symm d)) *
          Polynomial.X ^ (n_next - wt δ d)).coeff j =
        if j = n_next - wt δ d then (factProd δ d : ℤ) * P.coeff (Finsupp.equivFunOnFinite.symm d) else 0 := by
      intro d _; exact Polynomial.coeff_C_mul_X_pow _ _ _
    rw [Finset.sum_congr rfl hterm]
    by_cases hex : ∃ d0 ∈ idxSet (ν + 1) δ, j = n_next - wt δ d0
    · rcases hex with ⟨d0, hd0, hj0⟩
      have hsingle : (∑ d ∈ idxSet (ν + 1) δ,
          if j = n_next - wt δ d then (factProd δ d : ℤ) * P.coeff (Finsupp.equivFunOnFinite.symm d) else 0) =
          (factProd δ d0 : ℤ) * P.coeff (Finsupp.equivFunOnFinite.symm d0) := by
        rw [Finset.sum_eq_single d0]
        · rw [if_pos hj0]
        · intro d hd hne
          rw [if_neg]
          intro hj_eq
          have hwt1 : wt δ d0 < n_next := wt_lt hd0
          have hwt2 : wt δ d < n_next := wt_lt hd
          have hwt_eq : wt δ d = wt δ d0 := by omega
          exact hne (wt_injOn hd hd0 hwt_eq)
        · intro hnot; exact absurd hd0 hnot
      rw [hsingle, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hfp_le : factProd δ d0 ≤ δ ! := Nat.le_of_dvd (Nat.factorial_pos δ) (factProd_dvd_factorial d0 hd0)
      have hfp_le_z : (factProd δ d0 : ℤ) ≤ (δ ! : ℤ) := by exact_mod_cast hfp_le
      exact mul_le_mul hfp_le_z (hcoeff_le d0 hd0) (abs_nonneg _) (Nat.cast_nonneg _)
    · push Not at hex
      have h0 : (∑ d ∈ idxSet (ν + 1) δ,
          if j = n_next - wt δ d then (factProd δ d : ℤ) * P.coeff (Finsupp.equivFunOnFinite.symm d) else 0) = 0 :=
        Finset.sum_eq_zero fun d hd => if_neg (hex d hd)
      rw [h0, abs_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  -- Bound |(C_poly * D_poly).coeff k| < X
  have hC_sum_one : ∑ i ∈ Finset.range (δ * n_ν + 1), C_poly.coeff i =
      ((1 + ∑ s : Fin (ν + 1), z s : ℕ) : ℤ) ^ δ := by
    have h1 := poly_eval_eq_sum_range_of_coeff_zero (p := C_poly) (N := δ * n_ν + 1)
      (fun i hi => hC_coeff_zero i (by omega)) 1
    simp only [one_pow, mul_one] at h1
    rw [← h1]
    dsimp [C_poly]
    simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      one_pow, mul_one]
    push_cast; rfl
  have hCD_coeff_lt : ∀ k : ℕ, |(C_poly * D_poly).coeff k| < (X : ℤ) := by
    intro k
    rw [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => C_poly.coeff a * D_poly.coeff b)]
    have h1 : |∑ i ∈ Finset.range (k + 1), C_poly.coeff i * D_poly.coeff (k - i)| ≤
        ∑ i ∈ Finset.range (k + 1), C_poly.coeff i * ((δ ! : ℤ) * (L : ℤ)) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul, abs_of_nonneg (hC_coeff_nn i)]
      exact mul_le_mul_of_nonneg_left (hD_coeff_abs (k - i)) (hC_coeff_nn i)
    have h2 : ∑ i ∈ Finset.range (k + 1), C_poly.coeff i ≤
        ∑ i ∈ Finset.range (δ * n_ν + 1), C_poly.coeff i := by
      by_cases hk : k + 1 ≤ δ * n_ν + 1
      · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
          (fun i _ _ => hC_coeff_nn i)
      · have hsub : Finset.range (δ * n_ν + 1) ⊆ Finset.range (k + 1) :=
          Finset.range_mono (by omega)
        rw [← Finset.sum_subset hsub]
        intro i _ hi_not
        exact hC_coeff_zero i (by rw [Finset.mem_range] at hi_not; omega)
    rw [← Finset.sum_mul] at h1
    have h3 : (∑ i ∈ Finset.range (k + 1), C_poly.coeff i) * ((δ ! : ℤ) * (L : ℤ)) ≤
        ((1 + ∑ s : Fin (ν + 1), z s : ℕ) : ℤ) ^ δ * ((δ ! : ℤ) * (L : ℤ)) := by
      rw [← hC_sum_one]
      exact mul_le_mul_of_nonneg_right h2 (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have h4 : ((1 + ∑ s : Fin (ν + 1), z s : ℕ) : ℤ) ^ δ * ((δ ! : ℤ) * (L : ℤ)) < (X : ℤ) := by
      have hlt : ((δ ! * L * (1 + ∑ s : Fin (ν + 1), z s) ^ δ : ℕ) : ℤ) < (X : ℤ) := by
        exact_mod_cast hX_gt
      push_cast at hlt ⊢
      linarith only [hlt]
    linarith only [h1, h3, h4]
  -- Identify (C_poly * D_poly).coeff n_next = δ! * eval z P
  have hCD_mid : (C_poly * D_poly).coeff n_next =
      (δ ! : ℤ) * MvPolynomial.eval (fun s => (z s : ℤ)) P := by
    rw [hC_expand]
    dsimp [D_poly]
    rw [Finset.sum_mul, Polynomial.finsetSum_coeff]
    have hstep : ∑ d ∈ idxSet (ν + 1) δ,
        ((Polynomial.C (((δ ! / factProd δ d : ℕ) : ℤ) * ∏ s : Fin (ν + 1), (z s : ℤ) ^ d s) *
            Polynomial.X ^ wt δ d) *
          ∑ d' ∈ idxSet (ν + 1) δ,
            Polynomial.C ((factProd δ d' : ℤ) * P.coeff (Finsupp.equivFunOnFinite.symm d')) *
              Polynomial.X ^ (n_next - wt δ d')).coeff n_next =
        ∑ d ∈ idxSet (ν + 1) δ,
          (δ ! : ℤ) * (P.coeff (Finsupp.equivFunOnFinite.symm d) * ∏ s : Fin (ν + 1), (z s : ℤ) ^ d s) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.mul_sum, Polynomial.finsetSum_coeff]
      have hterm : ∀ d' ∈ idxSet (ν + 1) δ,
          ((Polynomial.C (((δ ! / factProd δ d : ℕ) : ℤ) * ∏ s : Fin (ν + 1), (z s : ℤ) ^ d s) *
              Polynomial.X ^ wt δ d) *
            (Polynomial.C ((factProd δ d' : ℤ) * P.coeff (Finsupp.equivFunOnFinite.symm d')) *
              Polynomial.X ^ (n_next - wt δ d'))).coeff n_next =
          if n_next = wt δ d + (n_next - wt δ d') then
            (((δ ! / factProd δ d : ℕ) : ℤ) * (factProd δ d' : ℤ)) *
              P.coeff (Finsupp.equivFunOnFinite.symm d') * ∏ s : Fin (ν + 1), (z s : ℤ) ^ d s
          else 0 := by
        intro d' _
        have hmul : (Polynomial.C (((δ ! / factProd δ d : ℕ) : ℤ) * ∏ s : Fin (ν + 1), (z s : ℤ) ^ d s) *
              Polynomial.X ^ wt δ d) *
            (Polynomial.C ((factProd δ d' : ℤ) * P.coeff (Finsupp.equivFunOnFinite.symm d')) *
              Polynomial.X ^ (n_next - wt δ d')) =
            Polynomial.C ((((δ ! / factProd δ d : ℕ) : ℤ) * (factProd δ d' : ℤ)) *
              P.coeff (Finsupp.equivFunOnFinite.symm d') * ∏ s : Fin (ν + 1), (z s : ℤ) ^ d s) *
              Polynomial.X ^ (wt δ d + (n_next - wt δ d')) := by
          simp only [map_mul, pow_add]; ring
        rw [hmul, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single d]
      · have hwt : wt δ d < n_next := wt_lt hd
        have heq : n_next = wt δ d + (n_next - wt δ d) := by omega
        rw [if_pos heq]
        have hcancel : ((δ ! / factProd δ d : ℕ) : ℤ) * (factProd δ d : ℤ) = (δ ! : ℤ) := by
          exact_mod_cast Nat.div_mul_cancel (factProd_dvd_factorial d hd)
        rw [hcancel]; ring
      · intro d' hd' hne
        rw [if_neg]
        intro hsum_eq
        have hwt1 : wt δ d < n_next := wt_lt hd
        have hwt2 : wt δ d' < n_next := wt_lt hd'
        have hwt_eq : wt δ d' = wt δ d := by omega
        exact hne (wt_injOn hd' hd hwt_eq)
      · intro hnot; exact absurd hd hnot
    exact hstep.trans (by rw [← Finset.mul_sum, ← mvPoly_eval_eq_sum_idxSet P hdeg])
  -- Write K_int as base-B digit sum with e_k ∈ [1, 2X) ⊆ (0, B)
  let eDig : ℕ → ℕ := fun k => ((X : ℤ) + (C_poly * D_poly).coeff k).toNat
  have heDig_cast : ∀ k, (eDig k : ℤ) = (X : ℤ) + (C_poly * D_poly).coeff k := by
    intro k
    have hlt := (abs_lt.mp (hCD_coeff_lt k)).1
    dsimp [eDig]; omega
  have heDig_pos : ∀ k, 1 ≤ eDig k := by
    intro k
    have hlt := (abs_lt.mp (hCD_coeff_lt k)).1
    dsimp [eDig]; omega
  have heDig_lt_2X : ∀ k, eDig k < 2 * X := by
    intro k
    have hlt := (abs_lt.mp (hCD_coeff_lt k)).2
    have hcast := heDig_cast k
    omega
  have heDig_lt_B : ∀ k, eDig k < B := fun k => lt_of_lt_of_le (heDig_lt_2X k) h2X_le_B
  have hK_eq_sum : ((1 + ∑ s : Fin (ν + 1), z s * B ^ ((δ + 1) ^ s.1) : ℕ) : ℤ) ^ δ *
        sunD δ P (B : ℤ) + (X : ℤ) * ∑ i ∈ Finset.range (Ktop + 1), (B : ℤ) ^ i =
      ((∑ k ∈ Finset.range (Ktop + 1), eDig k * B ^ k : ℕ) : ℤ) := by
    rw [← hC_eval_B, ← hD_eval_B, ← Polynomial.eval_mul,
      poly_eval_eq_sum_range_of_coeff_zero hCD_coeff_zero (B : ℤ)]
    rw [Finset.mul_sum (s := Finset.range (Ktop + 1)), ← Finset.sum_add_distrib]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [heDig_cast k]; ring
  set K_nat : ℕ := ∑ k ∈ Finset.range (Ktop + 1), eDig k * B ^ k
  have hK_nat_pos : 0 < K_nat := by
    dsimp [K_nat]
    calc 0 < eDig 0 * B ^ 0 := by have := heDig_pos 0; simp; omega
      _ ≤ ∑ k ∈ Finset.range (Ktop + 1), eDig k * B ^ k :=
        Finset.single_le_sum (f := fun k => eDig k * B ^ k) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (Nat.succ_pos _))
  have hK_nat_lt : K_nat < B ^ (Ktop + 1) := sum_digits_lt hB_pos (fun k _ => heDig_lt_B k)
  refine ⟨?_, ?_, ?_⟩
  · rw [hK_eq_sum]; exact_mod_cast hK_nat_pos
  · rw [hK_eq_sum]; exact_mod_cast hK_nat_lt
  · rw [hK_eq_sum, Int.toNat_natCast]
    have hn_next_le : n_next ≤ Ktop := by
      have h1 : n_next = (δ + 1) * n_ν := by dsimp [n_next, n_ν]; rw [pow_succ']
      dsimp [Ktop]; nlinarith only [h1]
    let gDig : ℕ → ℕ := fun k => if k = n_next then X - 1 else 0
    have hgDig_lt : ∀ k < Ktop + 1, gDig k < B := fun k _ => by
      dsimp [gDig]; split_ifs <;> omega
    have hg_sum : (X - 1) * B ^ n_next = ∑ k ∈ Finset.range (Ktop + 1), gDig k * B ^ k := by
      symm
      rw [Finset.sum_eq_single n_next]
      · simp [gDig]
      · intro k _ hne; simp [gDig, hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    rw [hg_sum]
    dsimp [K_nat]
    rw [noCarry_base_pow2 heB_pos (fun k _ => heDig_lt_B k) hgDig_lt]
    have hnc_iff : (∀ k < Ktop + 1, NoCarry (eDig k) (gDig k)) ↔ NoCarry (eDig n_next) (X - 1) := by
      constructor
      · intro hall
        have := hall n_next (by omega)
        simpa [gDig] using this
      · intro hmid k _
        dsimp [gDig]
        split_ifs with hk
        · subst hk; exact hmid
        · simp [NoCarry, sigma2_zero]
    rw [hnc_iff]
    -- For 1 ≤ e < 2 * 2^eX, NoCarry e (2^eX - 1) ↔ e = 2^eX
    have he_iff : NoCarry (eDig n_next) (X - 1) ↔ eDig n_next = X := by
      set e := eDig n_next
      have he1 : 1 ≤ e := heDig_pos n_next
      have he2 : e < 2 * X := heDig_lt_2X n_next
      have hdiv : e = e % X + (e / X) * X := by
        have := Nat.div_add_mod e X; linarith only [this]
      have hmod_lt : e % X < 2 ^ eX := Nat.mod_lt e hX_pos
      have hX1_lt : X - 1 < 2 ^ eX := by dsimp [X]; omega
      have hX_split : X - 1 = (X - 1) + 0 * 2 ^ eX := by simp
      have hnc_eq : NoCarry e (X - 1) ↔ NoCarry (e % X) (X - 1) ∧ NoCarry (e / X) 0 := by
        conv_lhs => rw [hdiv, hX_split]
        exact noCarry_split_pow2 hmod_lt hX1_lt
      rw [hnc_eq, noCarry_compl_zero_iff hmod_lt]
      have hnc0 : NoCarry (e / X) 0 := by simp [NoCarry, sigma2_zero]
      constructor
      · rintro ⟨hmod0, _⟩
        have hq : e / X = 1 := by
          have : e = (e / X) * X := by linarith only [hdiv, hmod0]
          have hq_pos : 1 ≤ e / X := by nlinarith only [this, he1, hX_pos]
          have hq_lt2 : e / X < 2 := by nlinarith only [this, he2, hX_pos]
          omega
        rw [hq, one_mul] at hdiv
        linarith only [hdiv, hmod0]
      · intro heq
        exact ⟨by rw [heq, Nat.mod_self], hnc0⟩
    rw [he_iff]
    have hfac_ne : (δ ! : ℤ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos δ).ne'
    constructor
    · intro hP0
      have hmid0 : (C_poly * D_poly).coeff n_next = 0 := by rw [hCD_mid, hP0, mul_zero]
      have hcast := heDig_cast n_next
      rw [hmid0, add_zero] at hcast
      exact_mod_cast hcast
    · intro heX
      have hcast := heDig_cast n_next
      rw [heX] at hcast
      have hmid0 : (C_poly * D_poly).coeff n_next = 0 := by linarith only [hcast]
      rw [hCD_mid] at hmid0
      exact (mul_eq_zero.mp hmid0).resolve_left hfac_ne

/-! ### 4.4. Sun Theorem 3.1 (`p = 2`) -/

/-- Parameters for Sun Theorem 3.1 (`p = 2`) built from any single-parameter Diophantine polynomial
`P(a, z_1, ..., z_ν)` with `ν ≥ 1` and `∀ a : ℕ, 0 < P(a, 0, ..., 0)`. -/
private structure Th31Params {ν : ℕ} (P : MvPolynomial (Fin (ν + 1)) ℤ) where
  δ : ℕ
  L : ℕ
  α : ℕ
  hδ : 1 ≤ δ
  hdeg : P.totalDegree ≤ δ
  hL : 1 ≤ L
  hcoeff : ∀ d ∈ idxSet (ν + 1) δ,
    |P.coeff (Finsupp.equivFunOnFinite.symm d)| ≤ (L : ℤ)
  hα : 2 ≤ α
  hβ : (ν + 2) ^ δ * δ ! * 2 * L < 2 ^ (2 * α)

private def mkTh31Params {ν : ℕ} (P : MvPolynomial (Fin (ν + 1)) ℤ) :
    Th31Params P := by
  let δ := max P.totalDegree 1
  have hδ : 1 ≤ δ := le_max_right _ _
  have hdeg : P.totalDegree ≤ δ := le_max_left _ _
  let L := max (P.support.sup fun e => (P.coeff e).natAbs) 1
  have hL : 1 ≤ L := le_max_right _ _
  have hcoeff : ∀ d ∈ idxSet (ν + 1) δ,
      |P.coeff (Finsupp.equivFunOnFinite.symm d)| ≤ (L : ℤ) := by
    intro d _
    set e := Finsupp.equivFunOnFinite.symm d
    by_cases he : e ∈ P.support
    · have hle : (P.coeff e).natAbs ≤ L :=
        le_trans (Finset.le_sup (f := fun e => (P.coeff e).natAbs) he) (le_max_left _ _)
      have h1 : |P.coeff e| = ((P.coeff e).natAbs : ℤ) := Int.abs_eq_natAbs _
      rw [h1]; exact_mod_cast hle
    · rw [MvPolynomial.notMem_support_iff.mp he, abs_zero]; positivity
  let α := max ((ν + 2) ^ δ * δ ! * 2 * L) 2
  have hα : 2 ≤ α := le_max_right _ _
  have hβ : (ν + 2) ^ δ * δ ! * 2 * L < 2 ^ (2 * α) := by
    have h1 : (ν + 2) ^ δ * δ ! * 2 * L ≤ α := le_max_left _ _
    have h2 : α < 2 ^ α := Nat.lt_two_pow_self
    have h3 : 2 ^ α ≤ 2 ^ (2 * α) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  exact ⟨δ, L, α, hδ, hdeg, hL, hcoeff, hα, hβ⟩

/-- Ring-generic polynomials for Sun Theorem 3.1 (`p = 2`) in variables `(a, f, g)`. -/
private def th31_b {R : Type*} [CommRing R] (a f : R) : R :=
  1 + 3 * (2 * a + 1) * f

private def th31_B {R : Type*} [CommRing R] (δ α : ℕ) (a f : R) : R :=
  ((2 ^ (2 * α) : ℕ) : R) * th31_b a f ^ δ

private def th31_C {R : Type*} [CommRing R] (ν δ α : ℕ) (a f : R) : R :=
  th31_b a f * th31_B δ α a f ^ ((δ + 1) ^ ν)

private def th31_D {R : Type*} [CommRing R] {ν : ℕ} (δ : ℕ)
    (P : MvPolynomial (Fin (ν + 1)) ℤ) (B : R) : R :=
  ∑ d ∈ idxSet (ν + 1) δ,
    (((factProd δ d : ℤ) * P.coeff (Finsupp.equivFunOnFinite.symm d) : ℤ) : R) *
      B ^ ((δ + 1) ^ (ν + 1) - wt δ d)

private def th31_M {R : Type*} [CommRing R] (ν δ : ℕ) (b B : R) : R :=
  let n_ν := (δ + 1) ^ ν
  let isSlot : ℕ → Prop := fun j => ∃ i : Fin ν, j = (δ + 1) ^ (i.1 + 1)
  letI : DecidablePred isSlot := fun j =>
    inferInstanceAs (Decidable (∃ i : Fin ν, j = (δ + 1) ^ (i.1 + 1)))
  ∑ j ∈ Finset.range (n_ν + 1), (if isSlot j then B - b else B - 1) * B ^ j

private def th31_N0 {R : Type*} [CommRing R] (ν δ : ℕ) (B : R) : R :=
  B ^ ((δ + 1) ^ ν + 1)

private def th31_N1 {R : Type*} [CommRing R] (ν δ : ℕ) (B : R) : R :=
  4 * B ^ ((2 * δ + 1) * (δ + 1) ^ ν + 1)

private def th31_N {R : Type*} [CommRing R] (ν δ : ℕ) (B : R) : R :=
  th31_N0 ν δ B * th31_N1 ν δ B

private def th31_T {R : Type*} [CommRing R] (ν δ : ℕ) (b B : R) : R :=
  th31_M ν δ b B + (B - 2) * B ^ ((δ + 1) ^ (ν + 1)) * th31_N0 ν δ B

private def th31_J {R : Type*} [CommRing R] {ν : ℕ} (δ : ℕ)
    (P : MvPolynomial (Fin (ν + 1)) ℤ) (a g B : R) : R :=
  2 * (1 + a * B + g) ^ δ * th31_D δ P B +
    ∑ i ∈ Finset.range ((2 * δ + 1) * (δ + 1) ^ ν + 1), B ^ (i + 1)

private def th31_S {R : Type*} [CommRing R] {ν : ℕ} (δ : ℕ)
    (P : MvPolynomial (Fin (ν + 1)) ℤ) (a g B : R) : R :=
  g + th31_J δ P a g B * th31_N0 ν δ B

private def th31_R {R : Type*} [CommRing R] {ν : ℕ} (δ : ℕ)
    (P : MvPolynomial (Fin (ν + 1)) ℤ) (a f g : R) (α : ℕ) : R :=
  let b := th31_b a f
  let B := th31_B δ α a f
  let S := th31_S δ P a g B
  let T := th31_T ν δ b B
  let N := th31_N ν δ B
  (S + T + 1) * N + T + 1

private def th31_X {R : Type*} [CommRing R] {ν : ℕ} (δ : ℕ)
    (P : MvPolynomial (Fin (ν + 1)) ℤ) (a f g : R) (α : ℕ) : R :=
  let B := th31_B δ α a f
  (th31_N ν δ B - 1) * th31_R δ P a f g α

private def th31_Y {R : Type*} [CommRing R] (ν δ α : ℕ) (a f : R) : R :=
  th31_N ν δ (th31_B δ α a f) ^ 2

private lemma map_th31_XYC {R S : Type*} [CommRing R] [CommRing S] (hom : R →+* S)
    {ν : ℕ} (δ α : ℕ) (P : MvPolynomial (Fin (ν + 1)) ℤ) (a f g : R) :
    hom (th31_b a f) = th31_b (hom a) (hom f) ∧
    hom (th31_C ν δ α a f) = th31_C ν δ α (hom a) (hom f) ∧
    hom (th31_X δ P a f g α) = th31_X δ P (hom a) (hom f) (hom g) α ∧
    hom (th31_Y ν δ α a f) = th31_Y ν δ α (hom a) (hom f) := by
  have hD : ∀ B : R, hom (th31_D δ P B) = th31_D δ P (hom B) := fun B => by
    simp only [th31_D, map_sum, map_mul, map_pow, map_intCast]
  have hM : ∀ b B : R, hom (th31_M ν δ b B) = th31_M ν δ (hom b) (hom B) := fun b B => by
    simp only [th31_M, map_sum, map_mul, map_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [map_sub, map_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [th31_b, map_add, map_mul, map_one, map_ofNat]
  · simp [th31_C, th31_B, th31_b, map_add, map_mul, map_pow, map_one, map_ofNat]
  · simp only [th31_X, th31_R, th31_S, th31_T, th31_J, th31_N, th31_N0, th31_N1, th31_B, th31_b,
      map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_natCast, map_sum, hD, hM]
  · simp [th31_Y, th31_N, th31_N0, th31_N1, th31_B, th31_b,
      map_add, map_mul, map_pow, map_one, map_ofNat]

/-- Key arithmetic bounds and equivalence for Sun Theorem 3.1 (`p = 2`). -/
private theorem th31_core_bounds {ν : ℕ} (hν : 1 ≤ ν)
    (P : MvPolynomial (Fin (ν + 1)) ℤ)
    (hP_zero : ∀ a : ℕ, 0 < MvPolynomial.eval (Fin.cons (a : ℤ) (fun _ : Fin ν => (0 : ℤ))) P)
    (a f g : ℕ) (hf : 1 ≤ f) :
    let pr := mkTh31Params P
    let b : ℕ := 1 + 3 * (2 * a + 1) * f
    let β : ℕ := 2 ^ (2 * pr.α)
    let B : ℕ := β * b ^ pr.δ
    let C : ℕ := b * B ^ ((pr.δ + 1) ^ ν)
    let X_int : ℤ := th31_X pr.δ P (a : ℤ) (f : ℤ) (g : ℤ) pr.α
    let Y_int : ℤ := th31_Y ν pr.δ pr.α (a : ℤ) (f : ℤ)
    4 ≤ b ∧ (b : ℤ) = th31_b (a : ℤ) (f : ℤ) ∧
    (C : ℤ) = th31_C ν pr.δ pr.α (a : ℤ) (f : ℤ) ∧
    (g < 2 * C →
      0 < X_int ∧ 0 < Y_int ∧
      3 * b ≤ X_int.toNat ∧ b ≤ Y_int.toNat ∧ 256 ≤ Y_int.toNat ∧
      ∀ eb : ℕ, b = 2 ^ eb →
        (Y_int.toNat ∣ Nat.choose (2 * X_int.toNat) X_int.toNat ↔
          ∃ z : Fin ν → ℕ, (∀ i, z i < b) ∧
            g = ∑ i : Fin ν, z i * B ^ ((pr.δ + 1) ^ (i.1 + 1)) ∧
            MvPolynomial.eval (Fin.cons (a : ℤ) (fun i => (z i : ℤ))) P = 0)) := by
  dsimp only
  set pr := mkTh31Params P
  set δ := pr.δ
  set L := pr.L
  set α := pr.α
  have hδ : 1 ≤ δ := pr.hδ
  have hL : 1 ≤ L := pr.hL
  have hα : 2 ≤ α := pr.hα
  have hβ_gt : (ν + 2) ^ δ * δ ! * 2 * L < 2 ^ (2 * α) := pr.hβ
  set b : ℕ := 1 + 3 * (2 * a + 1) * f
  set β : ℕ := 2 ^ (2 * α)
  set B : ℕ := β * b ^ δ
  set n_ν : ℕ := (δ + 1) ^ ν
  set n_next : ℕ := (δ + 1) ^ (ν + 1)
  set Ktop : ℕ := (2 * δ + 1) * n_ν
  set C : ℕ := b * B ^ n_ν
  have hb_ge4 : 4 ≤ b := by dsimp [b]; nlinarith only [hf]
  have ha_lt_b : a < b := by dsimp [b]; nlinarith only [hf]
  have hβ_ge16 : 16 ≤ β := by
    dsimp [β]
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (2 * α) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hB_ge_βb : β * b ≤ B := Nat.mul_le_mul_left β (Nat.le_self_pow (by omega) b)
  have hB_ge64 : 64 ≤ B := by nlinarith only [hB_ge_βb, hβ_ge16, hb_ge4]
  have hb_cast : (b : ℤ) = th31_b (a : ℤ) (f : ℤ) := by dsimp [b, th31_b]
  have hB_cast : (B : ℤ) = th31_B δ α (a : ℤ) (f : ℤ) := by
    dsimp [B, β, th31_B]; rw [← hb_cast]
  have hC_cast : (C : ℤ) = th31_C ν δ α (a : ℤ) (f : ℤ) := by
    dsimp [C, th31_C]; rw [← hb_cast, ← hB_cast]
  refine ⟨hb_ge4, hb_cast, hC_cast, ?_⟩
  intro hg_lt
  set c_fac : ℕ := (ν + 1) * b
  have h2b_le_c : 2 * b ≤ c_fac := Nat.mul_le_mul_right b (by omega)
  have hc_le_B : c_fac ≤ B := by
    have h1 : ν + 1 < β := by
      have h2 : ν + 1 ≤ (ν + 2) ^ δ :=
        le_trans (by omega) (Nat.le_self_pow (by omega) (ν + 2))
      have h3 : 1 ≤ δ ! * 2 * L := by
        have := Nat.factorial_pos δ; nlinarith only [this, hL]
      have h4 : (ν + 2) ^ δ * 1 ≤ (ν + 2) ^ δ * (δ ! * 2 * L) := Nat.mul_le_mul_left _ h3
      linarith only [h2, h4, hβ_gt]
    calc c_fac = (ν + 1) * b := rfl
      _ ≤ β * b := Nat.mul_le_mul_right b (le_of_lt h1)
      _ ≤ B := hB_ge_βb
  have hB_gt_ac : (a + c_fac + 1) ^ δ * δ ! * 2 * L < B := by
    have hac : a + c_fac + 1 ≤ (ν + 2) * b := by dsimp [c_fac]; nlinarith only [ha_lt_b]
    have hpow : (a + c_fac + 1) ^ δ ≤ (ν + 2) ^ δ * b ^ δ := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left hac δ
    have h1 : (a + c_fac + 1) ^ δ * (δ ! * 2 * L) ≤ ((ν + 2) ^ δ * (δ ! * 2 * L)) * b ^ δ := by
      have := Nat.mul_le_mul_right (δ ! * 2 * L) hpow
      linarith only [this]
    have h2 : ((ν + 2) ^ δ * (δ ! * 2 * L)) * b ^ δ < β * b ^ δ :=
      Nat.mul_lt_mul_of_pos_right (by linarith only [hβ_gt]) (Nat.pow_pos (by omega))
    dsimp [B]; linarith only [h1, h2]
  have hB_gt_ac0 : 2 * (a + c_fac) ^ δ * δ ! * L < B := by
    have h1 : (a + c_fac) ^ δ ≤ (a + c_fac + 1) ^ δ := Nat.pow_le_pow_left (by omega) δ
    have h2 : (a + c_fac) ^ δ * (δ ! * 2 * L) ≤ (a + c_fac + 1) ^ δ * (δ ! * 2 * L) :=
      Nat.mul_le_mul_right _ h1
    linarith only [h2, hB_gt_ac]
  have hB_gt_dL : δ ! * L * 2 < B := by
    have h1 : 1 ≤ (a + c_fac + 1) ^ δ := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 * (δ ! * 2 * L) ≤ (a + c_fac + 1) ^ δ * (δ ! * 2 * L) := Nat.mul_le_mul_right _ h1
    linarith only [h2, hB_gt_ac]
  -- Bounds on D(B): 0 < D(B) and D(B) ≤ δ! * L * ∑_{r ≤ n_next} B^r
  have hD_cast : th31_D δ P (B : ℤ) = sunD δ P (B : ℤ) := by simp [th31_D, sunD]
  have hP'_coeff : ∀ d ∈ idxSet (ν + 1) δ, |P.coeff (Finsupp.equivFunOnFinite.symm d)| ≤ (L : ℤ) :=
    pr.hcoeff
  have hD_pos : 0 < sunD δ P (B : ℤ) := by
    have h0_mem : (fun _ : Fin (ν + 1) => 0) ∈ idxSet (ν + 1) δ := by
      rw [mem_idxSet]; simp
    have hP0_pos : 1 ≤ P.coeff (Finsupp.equivFunOnFinite.symm (fun _ => 0)) := by
      have h1 : 0 < MvPolynomial.eval (Fin.cons (0 : ℤ) (fun _ : Fin ν => (0 : ℤ))) P := hP_zero 0
      have h2 : P.coeff (Finsupp.equivFunOnFinite.symm (fun _ => 0)) =
          MvPolynomial.eval (Fin.cons (0 : ℤ) (fun _ : Fin ν => (0 : ℤ))) P := by
        have hzero_vec : (Fin.cons (0 : ℤ) (fun _ : Fin ν => (0 : ℤ))) = (0 : Fin (ν + 1) → ℤ) := by
          funext ⟨i, hi⟩; cases i <;> rfl
        rw [hzero_vec, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
        congr 1; ext i; simp
      omega
    have hsplit : sunD δ P (B : ℤ) =
        ((factProd δ (fun _ : Fin (ν + 1) => 0) : ℤ) *
            P.coeff (Finsupp.equivFunOnFinite.symm (fun _ : Fin (ν + 1) => 0))) *
          (B : ℤ) ^ (n_next - wt δ (fun _ : Fin (ν + 1) => 0)) +
        ∑ d ∈ (idxSet (ν + 1) δ).erase (fun _ => 0),
          ((factProd δ d : ℤ) * P.coeff (Finsupp.equivFunOnFinite.symm d)) *
            (B : ℤ) ^ (n_next - wt δ d) := by
      dsimp [sunD]; exact (Finset.add_sum_erase _ _ h0_mem).symm
    have hmain : (B : ℤ) ^ n_next ≤
        ((factProd δ (fun _ : Fin (ν + 1) => 0) : ℤ) *
            P.coeff (Finsupp.equivFunOnFinite.symm (fun _ : Fin (ν + 1) => 0))) *
          (B : ℤ) ^ (n_next - wt δ (fun _ : Fin (ν + 1) => 0)) := by
      have hwt0 : wt δ (fun _ : Fin (ν + 1) => 0) = 0 := by simp [wt]
      have hfp0 : factProd δ (fun _ : Fin (ν + 1) => 0) = δ ! := by simp [factProd]
      rw [hwt0, Nat.sub_zero, hfp0]
      have hfac1 : (1 : ℤ) ≤ (δ ! : ℤ) := by exact_mod_cast Nat.factorial_pos δ
      have hcoeff1 : (1 : ℤ) ≤ (δ ! : ℤ) * P.coeff (Finsupp.equivFunOnFinite.symm (fun _ => 0)) := by
        nlinarith only [hfac1, hP0_pos]
      have hBn : (0 : ℤ) ≤ (B : ℤ) ^ n_next := by positivity
      nlinarith only [hcoeff1, hBn]
    have htail : |∑ d ∈ (idxSet (ν + 1) δ).erase (fun _ => 0),
        ((factProd δ d : ℤ) * P.coeff (Finsupp.equivFunOnFinite.symm d)) *
          (B : ℤ) ^ (n_next - wt δ d)| < (B : ℤ) ^ n_next := by
      have h1 : |∑ d ∈ (idxSet (ν + 1) δ).erase (fun _ => 0),
          ((factProd δ d : ℤ) * P.coeff (Finsupp.equivFunOnFinite.symm d)) *
            (B : ℤ) ^ (n_next - wt δ d)| ≤
          ∑ d ∈ (idxSet (ν + 1) δ).erase (fun _ => 0),
            ((B : ℤ) - 1) * (B : ℤ) ^ (n_next - wt δ d) := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun d hd => ?_)
        have hd_in := Finset.mem_of_mem_erase hd
        have habs_B : |(B : ℤ) ^ (n_next - wt δ d)| = (B : ℤ) ^ (n_next - wt δ d) :=
          abs_of_nonneg (pow_nonneg (Nat.cast_nonneg B) _)
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (factProd δ d)), habs_B]
        have hfp : (factProd δ d : ℤ) ≤ (δ ! : ℤ) := by
          exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos δ) (factProd_dvd_factorial d hd_in)
        have hmul : (factProd δ d : ℤ) * |P.coeff (Finsupp.equivFunOnFinite.symm d)| ≤ (δ ! : ℤ) * (L : ℤ) :=
          mul_le_mul hfp (hP'_coeff d hd_in) (abs_nonneg _) (Nat.cast_nonneg _)
        have hltB : (δ ! : ℤ) * (L : ℤ) ≤ (B : ℤ) - 1 := by
          have : (δ ! * L * 2 : ℤ) < (B : ℤ) := by exact_mod_cast hB_gt_dL
          have hnn : (0 : ℤ) ≤ (δ ! : ℤ) * (L : ℤ) := by positivity
          push_cast at this; linarith only [this, hnn]
        exact mul_le_mul_of_nonneg_right (le_trans hmul hltB) (by positivity)
      have h2 : ∑ d ∈ (idxSet (ν + 1) δ).erase (fun _ => 0), (B : ℤ) ^ (n_next - wt δ d) ≤
          ∑ r ∈ Finset.range n_next, (B : ℤ) ^ r := by
        have hinj : Set.InjOn (fun d => n_next - wt δ d)
            (((idxSet (ν + 1) δ).erase (fun _ => 0)) : Set (Fin (ν + 1) → ℕ)) := by
          intro d1 hd1 d2 hd2 heq
          dsimp only at heq
          have h1' := Finset.mem_of_mem_erase (Finset.mem_coe.mp hd1)
          have h2' := Finset.mem_of_mem_erase (Finset.mem_coe.mp hd2)
          have hw1 : wt δ d1 < n_next := wt_lt h1'
          have hw2 : wt δ d2 < n_next := wt_lt h2'
          exact wt_injOn h1' h2' (by omega)
        rw [← Finset.sum_image (f := fun r => (B : ℤ) ^ r) (by intro a ha b hb h; exact hinj ha hb h)]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨d, hd, rfl⟩
        rw [Finset.mem_range]
        have hne0 := Finset.ne_of_mem_erase hd
        have hwt_pos : 0 < wt δ d := by
          by_contra h0
          apply hne0; funext s
          have hle : d s * (δ + 1) ^ s.1 ≤ wt δ d :=
            Finset.single_le_sum (f := fun t => d t * (δ + 1) ^ t.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
          have hp : 0 < (δ + 1) ^ s.1 := Nat.pow_pos (by omega)
          have : d s * (δ + 1) ^ s.1 = 0 := by omega
          exact (Nat.mul_eq_zero.mp this).resolve_right hp.ne'
        have := wt_lt (Finset.mem_of_mem_erase hd)
        omega
      rw [← Finset.mul_sum] at h1
      have hgeom : ((B : ℤ) - 1) * ∑ r ∈ Finset.range n_next, (B : ℤ) ^ r = (B : ℤ) ^ n_next - 1 := by
        have hg := geom_sum_nat B n_next (by omega)
        zify [show 1 ≤ B by omega, show 1 ≤ B ^ n_next from Nat.one_le_pow _ _ (by omega)] at hg
        push_cast at hg; linarith only [hg]
      have h3 : ((B : ℤ) - 1) * ∑ d ∈ (idxSet (ν + 1) δ).erase (fun _ => 0), (B : ℤ) ^ (n_next - wt δ d) ≤
          (B : ℤ) ^ n_next - 1 := by
        rw [← hgeom]
        exact mul_le_mul_of_nonneg_left h2 (by omega)
      linarith only [h1, h3]
    rw [hsplit]
    have hlow := (abs_lt.mp htail).1
    linarith only [hmain, hlow]
  have hD_le : sunD δ P (B : ℤ) ≤ (δ ! : ℤ) * (L : ℤ) * ∑ r ∈ Finset.range (n_next + 1), (B : ℤ) ^ r := by
    have h1 : sunD δ P (B : ℤ) ≤
        ∑ d ∈ idxSet (ν + 1) δ, ((δ ! : ℤ) * (L : ℤ)) * (B : ℤ) ^ (n_next - wt δ d) := by
      dsimp [sunD]
      refine Finset.sum_le_sum fun d hd => ?_
      have hfp : (factProd δ d : ℤ) ≤ (δ ! : ℤ) := by
        exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos δ) (factProd_dvd_factorial d hd)
      have hc : P.coeff (Finsupp.equivFunOnFinite.symm d) ≤ (L : ℤ) := (abs_le.mp (hP'_coeff d hd)).2
      have hmul : (factProd δ d : ℤ) * P.coeff (Finsupp.equivFunOnFinite.symm d) ≤ (δ ! : ℤ) * (L : ℤ) := by
        have hpos : (0 : ℤ) ≤ factProd δ d := Nat.cast_nonneg _
        have hL_nn : (0 : ℤ) ≤ L := Nat.cast_nonneg _
        nlinarith only [hfp, hc, hpos, hL_nn]
      exact mul_le_mul_of_nonneg_right hmul (by positivity)
    rw [← Finset.mul_sum] at h1
    have h2 : ∑ d ∈ idxSet (ν + 1) δ, (B : ℤ) ^ (n_next - wt δ d) ≤
        ∑ r ∈ Finset.range (n_next + 1), (B : ℤ) ^ r := by
      have hinj : Set.InjOn (fun d => n_next - wt δ d) (idxSet (ν + 1) δ : Set (Fin (ν + 1) → ℕ)) := by
        intro d1 hd1 d2 hd2 heq
        dsimp only at heq
        have hw1 : wt δ d1 < n_next := wt_lt (Finset.mem_coe.mp hd1)
        have hw2 : wt δ d2 < n_next := wt_lt (Finset.mem_coe.mp hd2)
        exact wt_injOn hd1 hd2 (by omega)
      rw [← Finset.sum_image (f := fun r => (B : ℤ) ^ r) (by intro a ha b hb h; exact hinj ha hb h)]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨d, _, rfl⟩
      rw [Finset.mem_range]; omega
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
  -- Bounds on N0, N1, N, M, T, J, S
  set N0 : ℕ := B ^ (n_ν + 1)
  set N1 : ℕ := 4 * B ^ (Ktop + 1)
  set N : ℕ := N0 * N1
  have hN0_cast : (N0 : ℤ) = th31_N0 ν δ (B : ℤ) := by dsimp [N0, th31_N0, n_ν]
  have hN1_cast : (N1 : ℤ) = th31_N1 ν δ (B : ℤ) := by dsimp [N1, th31_N1, Ktop, n_ν]
  have hN_cast : (N : ℤ) = th31_N ν δ (B : ℤ) := by
    dsimp [N, th31_N]; rw [← hN0_cast, ← hN1_cast]
  let isSlot : ℕ → Prop := fun j => ∃ i : Fin ν, j = (δ + 1) ^ (i.1 + 1)
  let _ : DecidablePred isSlot := fun j =>
    inferInstanceAs (Decidable (∃ i : Fin ν, j = (δ + 1) ^ (i.1 + 1)))
  set M_nat : ℕ := ∑ j ∈ Finset.range (n_ν + 1), (if isSlot j then B - b else B - 1) * B ^ j
  have hM_cast : (M_nat : ℤ) = th31_M ν δ (b : ℤ) (B : ℤ) := by
    dsimp [M_nat, th31_M]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [Nat.cast_sub (le_trans (Nat.le_mul_of_pos_left b (by omega)) hc_le_B)]
    · rw [Nat.cast_sub (by omega : 1 ≤ B), Nat.cast_one]
  have hM_lt_N0 : M_nat < N0 := by
    dsimp [M_nat, N0]
    exact sum_digits_lt (by omega) (fun j _ => by split_ifs <;> omega)
  set T_nat : ℕ := M_nat + (B - 2) * B ^ n_next * N0
  have hT_cast : (T_nat : ℤ) = th31_T ν δ (b : ℤ) (B : ℤ) := by
    dsimp [T_nat, th31_T]
    rw [← hM_cast, ← hN0_cast, Nat.cast_sub (by omega : 2 ≤ B)]
    push_cast; rfl
  have hBn_lt_N1 : (B - 2) * B ^ n_next < N1 := by
    have h1 : (B - 2) * B ^ n_next < B * B ^ n_next :=
      Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
    have h2 : B * B ^ n_next = B ^ (n_next + 1) := by rw [pow_succ']
    have h3 : n_next + 1 ≤ Ktop + 1 := by
      have : n_next = (δ + 1) * n_ν := by dsimp [n_next, n_ν]; rw [pow_succ']
      dsimp [Ktop]; nlinarith only [this]
    have h4 : B ^ (n_next + 1) ≤ B ^ (Ktop + 1) := Nat.pow_le_pow_right (by omega) h3
    dsimp [N1]; omega
  have hT_lt_N : T_nat < N := by
    dsimp [T_nat, N]
    have : ((B - 2) * B ^ n_next + 1) * N0 ≤ N1 * N0 := Nat.mul_le_mul_right N0 hBn_lt_N1
    linarith only [hM_lt_N0, this]
  -- Bounds on g < N0 and 0 < J_int < N1
  have hg_lt_cB : g < c_fac * B ^ n_ν := by
    have : 2 * C ≤ c_fac * B ^ n_ν := by
      dsimp [C]; rw [← mul_assoc]; exact Nat.mul_le_mul_right _ h2b_le_c
    omega
  have hg_lt_N0 : g < N0 := by
    have h1 : c_fac * B ^ n_ν ≤ B * B ^ n_ν := Nat.mul_le_mul_right _ hc_le_B
    have h2 : B * B ^ n_ν = N0 := by dsimp [N0]; rw [pow_succ']
    omega
  set J_int : ℤ := th31_J δ P (a : ℤ) (g : ℤ) (B : ℤ)
  have hJ_pos : 0 < J_int := by
    dsimp [J_int, th31_J]
    have h1 : (0 : ℤ) ≤ 2 * (1 + (a : ℤ) * B + g) ^ δ * th31_D δ P (B : ℤ) := by
      have haB : (0 : ℤ) ≤ 1 + (a : ℤ) * B + g := by positivity
      rw [hD_cast]
      exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg haB _)) (le_of_lt hD_pos)
    have h2 : (0 : ℤ) < ∑ i ∈ Finset.range (Ktop + 1), (B : ℤ) ^ (i + 1) := by
      calc (0 : ℤ) < (B : ℤ) ^ (0 + 1) := by positivity
        _ ≤ ∑ i ∈ Finset.range (Ktop + 1), (B : ℤ) ^ (i + 1) :=
          Finset.single_le_sum (f := fun i => (B : ℤ) ^ (i + 1)) (fun _ _ => by positivity)
            (Finset.mem_range.mpr (Nat.succ_pos _))
    linarith only [h1, h2]
  have hJ_lt_N1 : J_int < (N1 : ℤ) := by
    have hnν_ge1 : 1 ≤ n_ν := Nat.one_le_pow _ _ (by omega)
    have hB_le_Bnν : B ≤ B ^ n_ν := Nat.le_self_pow (by omega) B
    have h1ag : 1 + a * B + g ≤ (a + c_fac) * B ^ n_ν := by
      have haB : a * B ≤ a * B ^ n_ν := Nat.mul_le_mul_left a hB_le_Bnν
      linarith only [haB, hg_lt_cB]
    have h1ag_pow : (1 + (a : ℤ) * B + g) ^ δ ≤ ((a + c_fac : ℕ) : ℤ) ^ δ * (B : ℤ) ^ (δ * n_ν) := by
      have hnat : (1 + a * B + g) ^ δ ≤ (a + c_fac) ^ δ * B ^ (δ * n_ν) := by
        calc (1 + a * B + g) ^ δ ≤ ((a + c_fac) * B ^ n_ν) ^ δ := Nat.pow_le_pow_left h1ag δ
          _ = (a + c_fac) ^ δ * (B ^ n_ν) ^ δ := mul_pow _ _ _
          _ = (a + c_fac) ^ δ * B ^ (δ * n_ν) := by rw [← pow_mul, mul_comm n_ν δ]
      exact_mod_cast hnat
    have hgeom1 : ((B : ℤ) - 1) * ∑ r ∈ Finset.range (n_next + 1), (B : ℤ) ^ r =
        (B : ℤ) ^ (n_next + 1) - 1 := by
      have hg := geom_sum_nat B (n_next + 1) (by omega)
      zify [show 1 ≤ B by omega, show 1 ≤ B ^ (n_next + 1) from Nat.one_le_pow _ _ (by omega)] at hg
      push_cast at hg; linarith only [hg]
    have hterm1 : 2 * (1 + (a : ℤ) * B + g) ^ δ * th31_D δ P (B : ℤ) < (B : ℤ) ^ (Ktop + 1) := by
      have hcoeff : 2 * ((a + c_fac : ℕ) : ℤ) ^ δ * ((δ ! : ℤ) * (L : ℤ)) ≤ (B : ℤ) - 1 := by
        have hlt : (2 : ℤ) * ((a + c_fac : ℕ) : ℤ) ^ δ * (δ ! : ℤ) * (L : ℤ) < (B : ℤ) := by
          exact_mod_cast hB_gt_ac0
        linarith only [hlt]
      have hsum_nn : 0 ≤ ∑ r ∈ Finset.range (n_next + 1), (B : ℤ) ^ r :=
        Finset.sum_nonneg fun _ _ => by positivity
      have hexp : δ * n_ν + (n_next + 1) = Ktop + 1 := by
        have : n_next = (δ + 1) * n_ν := by dsimp [n_next, n_ν]; rw [pow_succ']
        dsimp [Ktop]; nlinarith only [this]
      have h1' : 2 * (1 + (a : ℤ) * B + g) ^ δ * th31_D δ P (B : ℤ) ≤
          (2 * ((a + c_fac : ℕ) : ℤ) ^ δ * ((δ ! : ℤ) * (L : ℤ))) *
            (B : ℤ) ^ (δ * n_ν) * ∑ r ∈ Finset.range (n_next + 1), (B : ℤ) ^ r := by
        rw [hD_cast]
        have hstep1 := mul_le_mul_of_nonneg_left hD_le (by positivity : (0 : ℤ) ≤ 2 * (1 + (a : ℤ) * B + g) ^ δ)
        have hstep2 : 2 * (1 + (a : ℤ) * B + g) ^ δ * ((δ ! : ℤ) * (L : ℤ) * ∑ r ∈ Finset.range (n_next + 1), (B : ℤ) ^ r) ≤
            2 * (((a + c_fac : ℕ) : ℤ) ^ δ * (B : ℤ) ^ (δ * n_ν)) *
              ((δ ! : ℤ) * (L : ℤ) * ∑ r ∈ Finset.range (n_next + 1), (B : ℤ) ^ r) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1ag_pow (by norm_num))
            (mul_nonneg (by positivity) hsum_nn)
        have hle := le_trans hstep1 hstep2
        linarith only [hle]
      have h2' : (2 * ((a + c_fac : ℕ) : ℤ) ^ δ * ((δ ! : ℤ) * (L : ℤ))) *
            (B : ℤ) ^ (δ * n_ν) * ∑ r ∈ Finset.range (n_next + 1), (B : ℤ) ^ r ≤
          (B : ℤ) ^ (δ * n_ν) * (((B : ℤ) - 1) * ∑ r ∈ Finset.range (n_next + 1), (B : ℤ) ^ r) := by
        have := mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (by positivity : (0 : ℤ) ≤ (B : ℤ) ^ (δ * n_ν)) hsum_nn)
        linarith only [this]
      rw [hgeom1] at h2'
      have h3' : (B : ℤ) ^ (δ * n_ν) * ((B : ℤ) ^ (n_next + 1) - 1) < (B : ℤ) ^ (Ktop + 1) := by
        rw [mul_sub, mul_one, ← pow_add, hexp]
        have : (0 : ℤ) < (B : ℤ) ^ (δ * n_ν) := by positivity
        linarith only [this]
      linarith only [h1', h2', h3']
    have hterm2 : ∑ i ∈ Finset.range (Ktop + 1), (B : ℤ) ^ (i + 1) < 2 * (B : ℤ) ^ (Ktop + 1) := by
      have hfac : ∑ i ∈ Finset.range (Ktop + 1), (B : ℤ) ^ (i + 1) =
          (B : ℤ) * ∑ i ∈ Finset.range (Ktop + 1), (B : ℤ) ^ i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [pow_succ']
      have hgeom2 : ((B : ℤ) - 1) * ∑ i ∈ Finset.range (Ktop + 1), (B : ℤ) ^ i =
          (B : ℤ) ^ (Ktop + 1) - 1 := by
        have hg := geom_sum_nat B (Ktop + 1) (by omega)
        zify [show 1 ≤ B by omega, show 1 ≤ B ^ (Ktop + 1) from Nat.one_le_pow _ _ (by omega)] at hg
        push_cast at hg; linarith only [hg]
      have hB2 : (B : ℤ) ≤ 2 * ((B : ℤ) - 1) := by omega
      have hnn : 0 ≤ ∑ i ∈ Finset.range (Ktop + 1), (B : ℤ) ^ i :=
        Finset.sum_nonneg fun _ _ => by positivity
      rw [hfac]
      have hle := mul_le_mul_of_nonneg_right hB2 hnn
      linarith only [hle, hgeom2]
    dsimp [J_int, th31_J, N1]
    push_cast
    have hpos : (0 : ℤ) < (B : ℤ) ^ (Ktop + 1) := by positivity
    linarith only [hterm1, hterm2, hpos]
  set J_nat : ℕ := J_int.toNat
  have hJ_nat_cast : (J_nat : ℤ) = J_int := by dsimp [J_nat]; omega
  have hJ_nat_lt : J_nat < N1 := by dsimp [J_nat]; omega
  set S_nat : ℕ := g + J_nat * N0
  have hS_cast : (S_nat : ℤ) = th31_S δ P (a : ℤ) (g : ℤ) (B : ℤ) := by
    dsimp [S_nat, th31_S]; rw [hJ_nat_cast, ← hN0_cast]
  have hS_lt_N : S_nat < N := by
    dsimp [S_nat, N]
    have : (J_nat + 1) * N0 ≤ N1 * N0 := Nat.mul_le_mul_right N0 hJ_nat_lt
    linarith only [hg_lt_N0, this]
  set R_nat : ℕ := (S_nat + T_nat + 1) * N + T_nat + 1
  have hR_cast : (R_nat : ℤ) = th31_R δ P (a : ℤ) (f : ℤ) (g : ℤ) α := by
    dsimp [R_nat, th31_R]; rw [← hb_cast, ← hB_cast, ← hS_cast, ← hT_cast, ← hN_cast]
  have hN_ge_B2 : 4 * B ^ 2 ≤ N := by
    have h1 : B ≤ N0 := by dsimp [N0]; exact Nat.le_self_pow (by omega) B
    have h2 : 4 * B ≤ N1 := by
      dsimp [N1]; exact Nat.mul_le_mul_left 4 (Nat.le_self_pow (by omega) B)
    have h3 : B * (4 * B) ≤ N0 * N1 := Nat.mul_le_mul h1 h2
    dsimp [N]; linarith only [h3]
  have hN_ge256 : 256 ≤ N := by nlinarith only [hN_ge_B2, hB_ge64]
  have hN_ge_b : b ≤ N := by
    have hB_ge_b : b ≤ B := by nlinarith only [hB_ge_βb, hβ_ge16]
    nlinarith only [hN_ge_B2, hB_ge_b, hB_ge64]
  set X_nat : ℕ := (N - 1) * R_nat
  set Y_nat : ℕ := N ^ 2
  have hX_cast : (X_nat : ℤ) = th31_X δ P (a : ℤ) (f : ℤ) (g : ℤ) α := by
    dsimp [X_nat, th31_X]
    rw [← hB_cast, ← hN_cast, ← hR_cast, Nat.cast_sub (by omega : 1 ≤ N)]
    push_cast; rfl
  have hY_cast : (Y_nat : ℤ) = th31_Y ν δ α (a : ℤ) (f : ℤ) := by
    dsimp [Y_nat, th31_Y]; rw [← hB_cast, ← hN_cast]
  have hR_ge_N : N ≤ R_nat := by
    dsimp [R_nat]
    have : 1 * N ≤ (S_nat + T_nat + 1) * N := Nat.mul_le_mul_right N (by omega)
    omega
  have hX_ge_3b : 3 * b ≤ X_nat := by
    dsimp [X_nat]
    calc 3 * b ≤ (N - 1) * b := Nat.mul_le_mul_right b (by omega)
      _ ≤ (N - 1) * N := Nat.mul_le_mul_left (N - 1) hN_ge_b
      _ ≤ (N - 1) * R_nat := Nat.mul_le_mul_left (N - 1) hR_ge_N
  have hY_ge_N : N ≤ Y_nat := Nat.le_self_pow (by norm_num) N
  refine ⟨by rw [← hX_cast]; exact_mod_cast (show 0 < X_nat by omega),
    by rw [← hY_cast]; exact_mod_cast (show 0 < Y_nat by omega),
    by rw [← hX_cast, Int.toNat_natCast]; exact hX_ge_3b,
    by rw [← hY_cast, Int.toNat_natCast]; exact le_trans hN_ge_b hY_ge_N,
    by rw [← hY_cast, Int.toNat_natCast]; exact le_trans hN_ge256 hY_ge_N, ?_⟩
  -- Equivalence when b = 2^eb
  intro eb hb_pow2
  rw [← hX_cast, ← hY_cast, Int.toNat_natCast, Int.toNat_natCast]
  set eB : ℕ := 2 * α + δ * eb
  have hB_pow2 : B = 2 ^ eB := by
    dsimp [B, β, eB]; rw [hb_pow2, ← pow_mul, ← pow_add, mul_comm eb δ]
  have heb_le_eB : eb ≤ eB := by
    have : eb ≤ δ * eb := Nat.le_mul_of_pos_left eb hδ
    dsimp [eB]; omega
  have heB_pos : 0 < eB := by dsimp [eB]; omega
  set eN0 : ℕ := eB * (n_ν + 1)
  have hN0_pow2 : N0 = 2 ^ eN0 := by dsimp [N0, eN0]; rw [hB_pow2, ← pow_mul]
  set eN1 : ℕ := 2 + eB * (Ktop + 1)
  have hN1_pow2 : N1 = 2 ^ eN1 := by
    dsimp [N1, eN1]; rw [hB_pow2, ← pow_mul, pow_add]; norm_num
  set eN : ℕ := eN0 + eN1
  have hN_pow2 : N = 2 ^ eN := by dsimp [N, eN]; rw [hN0_pow2, hN1_pow2, ← pow_add]
  -- Lemma 2.2 + noCarry_split_pow2
  have h22 := lemma_2_2 (m := eN) (S := S_nat) (T := T_nat)
    (by rwa [← hN_pow2]) (by rwa [← hN_pow2])
  rw [← hN_pow2] at h22
  have hstep1 : Y_nat ∣ Nat.choose (2 * X_nat) X_nat ↔
      NoCarry g M_nat ∧ NoCarry J_nat ((B - 2) * B ^ n_next) := by
    dsimp [Y_nat, X_nat, R_nat]
    rw [← h22]
    dsimp [S_nat, T_nat]
    rw [hN0_pow2]
    exact noCarry_split_pow2 (by rwa [← hN0_pow2]) (by rwa [← hN0_pow2])
  rw [hstep1]
  -- Apply Lemma 2.3 to (g < 2 * C ∧ NoCarry g M_nat)
  have h2C_lo : 2 ^ eb * (2 ^ eB) ^ n_ν ≤ 2 * C := by
    rw [← hb_pow2, ← hB_pow2]; dsimp [C]; omega
  have h2C_hi : 2 * C ≤ (2 ^ eB) ^ (n_ν + 1) := by
    rw [← hB_pow2]; dsimp [C]
    have h1 : 2 * b ≤ B := le_trans h2b_le_c hc_le_B
    have h2 : 2 * b * B ^ n_ν ≤ B * B ^ n_ν := Nat.mul_le_mul_right _ h1
    rw [pow_succ']; linarith only [h2]
  have h23 := lemma_2_3_pow2 (ν := ν) (δ := δ) (eb := eb) (eB := eB) (c := g) (C := 2 * C)
    hν hδ heb_le_eB heB_pos h2C_lo h2C_hi
  dsimp only at h23
  rw [← hb_pow2, ← hB_pow2] at h23
  -- Relate NoCarry J_nat ((B - 2) * B^n_next) to P(a, z) = 0 via Lemma 2.4
  have hJ_iff : ∀ z : Fin ν → ℕ, (∀ i, z i < b) →
      g = ∑ i : Fin ν, z i * B ^ ((δ + 1) ^ (i.1 + 1)) →
      (NoCarry J_nat ((B - 2) * B ^ n_next) ↔
        MvPolynomial.eval (Fin.cons (a : ℤ) (fun i => (z i : ℤ))) P = 0) := by
    intro z hz_lt hg_eq
    set zFull : Fin (ν + 1) → ℕ := fun s =>
      if h0 : s.1 = 0 then a else z ⟨s.1 - 1, by omega⟩
    have hzFull_sum : 1 + ∑ s : Fin (ν + 1), zFull s ≤ a + c_fac := by
      have hsplit : ∑ s : Fin (ν + 1), zFull s = a + ∑ i : Fin ν, z i := by
        rw [Fin.sum_univ_succ]
        simp only [zFull, Fin.val_zero, ↓reduceDIte, Fin.val_succ, Nat.succ_ne_zero,
          Nat.add_sub_cancel]
      have hz_sum : ∑ i : Fin ν, z i ≤ ν * (b - 1) := by
        calc ∑ i : Fin ν, z i ≤ ∑ _i : Fin ν, (b - 1) :=
              Finset.sum_le_sum fun i _ => by have := hz_lt i; omega
          _ = ν * (b - 1) := by simp
      rw [hsplit]; dsimp [c_fac]
      have h1 : ν * (b - 1) + 1 ≤ (ν + 1) * b := by
        have : ν * (b - 1) ≤ ν * b := Nat.mul_le_mul_left ν (by omega)
        nlinarith only [this, hb_ge4]
      omega
    have hX24 : δ ! * L * (1 + ∑ s : Fin (ν + 1), zFull s) ^ δ < 2 ^ (eB - 1) := by
      have h1 : (1 + ∑ s : Fin (ν + 1), zFull s) ^ δ ≤ (a + c_fac) ^ δ :=
        Nat.pow_le_pow_left hzFull_sum δ
      have h2 : 2 * (δ ! * L * (1 + ∑ s : Fin (ν + 1), zFull s) ^ δ) < B := by
        have := Nat.mul_le_mul_left (2 * (δ ! * L)) h1
        linarith only [this, hB_gt_ac0]
      have h2B : 2 * 2 ^ (eB - 1) = B := by
        rw [hB_pow2, ← pow_succ', Nat.sub_add_cancel heB_pos]
      omega
    have h24 := lemma_2_4_pow2 (P := P) pr.hdeg hδ hL
      hP'_coeff zFull (by omega : eB - 1 < eB) hX24
    dsimp only at h24
    obtain ⟨hK_pos, _, hK_iff⟩ := h24
    have hB_half : 2 * 2 ^ (eB - 1) = B := by
      rw [hB_pow2, ← pow_succ', Nat.sub_add_cancel heB_pos]
    have hc_match : (1 + ∑ s : Fin (ν + 1), zFull s * (2 ^ eB) ^ ((δ + 1) ^ s.1)) =
        1 + a * B + g := by
      rw [Fin.sum_univ_succ, ← hB_pow2, hg_eq]
      simp only [zFull, Fin.val_zero, ↓reduceDIte, pow_zero, pow_one, Fin.val_succ,
        Nat.succ_ne_zero, Nat.add_sub_cancel]
      ring
    have hJ_eq_2K : J_nat = 2 * (((1 + ∑ s : Fin (ν + 1), zFull s * (2 ^ eB) ^ ((δ + 1) ^ s.1) : ℕ) : ℤ) ^ δ *
        sunD δ P ((2 ^ eB : ℕ) : ℤ) +
        ((2 ^ (eB - 1) : ℕ) : ℤ) * ∑ i ∈ Finset.range (Ktop + 1), ((2 ^ eB : ℕ) : ℤ) ^ i).toNat := by
      set K_i : ℤ := ((1 + ∑ s : Fin (ν + 1), zFull s * (2 ^ eB) ^ ((δ + 1) ^ s.1) : ℕ) : ℤ) ^ δ *
        sunD δ P ((2 ^ eB : ℕ) : ℤ) +
        ((2 ^ (eB - 1) : ℕ) : ℤ) * ∑ i ∈ Finset.range (Ktop + 1), ((2 ^ eB : ℕ) : ℤ) ^ i
      have hKi_eq : 2 * K_i = J_int := by
        dsimp only [K_i, J_int, th31_J]
        rw [hc_match, ← hB_pow2, hD_cast]
        push_cast
        have hsum2 : 2 * (((2 ^ (eB - 1) : ℕ) : ℤ) * ∑ i ∈ Finset.range (Ktop + 1), (B : ℤ) ^ i) =
            ∑ i ∈ Finset.range ((2 * δ + 1) * (δ + 1) ^ ν + 1), (B : ℤ) ^ (i + 1) := by
          rw [← mul_assoc, show (2 : ℤ) * ((2 ^ (eB - 1) : ℕ) : ℤ) = (B : ℤ) by exact_mod_cast hB_half,
            Finset.mul_sum]
          dsimp only [Ktop, n_ν]
          refine Finset.sum_congr rfl fun i _ => by rw [pow_succ']
        push_cast at hsum2
        linarith only [hsum2]
      have h1' : (J_nat : ℤ) = 2 * (K_i.toNat : ℤ) := by
        rw [hJ_nat_cast, ← hKi_eq, Int.toNat_of_nonneg (le_of_lt hK_pos)]
      exact_mod_cast h1'
    have hB2_eq : (B - 2) * B ^ n_next = 2 * ((2 ^ (eB - 1) - 1) * (2 ^ eB) ^ n_next) := by
      rw [← hB_pow2]
      have h1 : B - 2 = 2 * (2 ^ (eB - 1) - 1) := by omega
      rw [h1]; ring
    rw [hJ_eq_2K, hB2_eq, noCarry_two_mul, ← hK_iff]
    have hvec : (fun s : Fin (ν + 1) => (zFull s : ℤ)) =
        Fin.cons (a : ℤ) (fun i => (z i : ℤ)) := by
      funext s
      refine Fin.cases ?_ (fun j => ?_) s
      · simp [zFull]
      · simp [zFull, Fin.cons_succ]
    rw [hvec]
  constructor
  · rintro ⟨hnc_g, hnc_J⟩
    obtain ⟨z, hz_lt, hg_eq⟩ := h23.mpr ⟨hg_lt, hnc_g⟩
    exact ⟨z, hz_lt, hg_eq, (hJ_iff z hz_lt hg_eq).mp hnc_J⟩
  · rintro ⟨z, hz_lt, hg_eq, hP0⟩
    have hnc_g := (h23.mp ⟨z, hz_lt, hg_eq⟩).2
    exact ⟨hnc_g, (hJ_iff z hz_lt hg_eq).mpr hP0⟩

/-! ### 4.5. Sun Theorem 1.1(i): Reduction to 9 Positive-Integer Witnesses -/

/-- The 9-witness polynomial `P_red(a, f, g, h, k, l, w, x, y, m)` for any Diophantine
polynomial `P(a, z_1, ..., z_ν)` with `ν ≥ 1` and `∀ a : ℕ, 0 < P(a, 0, ..., 0)`. -/
private def sunNinePoly {ν : ℕ} (P : MvPolynomial (Fin (ν + 1)) ℤ) :
    MvPolynomial (Fin (9 + 1)) ℤ :=
  let pr := mkTh31Params P
  let a : MvPolynomial (Fin (9 + 1)) ℤ := X 0
  let f : MvPolynomial (Fin (9 + 1)) ℤ := X ⟨1, by omega⟩
  let g : MvPolynomial (Fin (9 + 1)) ℤ := X ⟨2, by omega⟩
  let h : MvPolynomial (Fin (9 + 1)) ℤ := X ⟨3, by omega⟩
  let k : MvPolynomial (Fin (9 + 1)) ℤ := X ⟨4, by omega⟩
  let l : MvPolynomial (Fin (9 + 1)) ℤ := X ⟨5, by omega⟩
  let w : MvPolynomial (Fin (9 + 1)) ℤ := X ⟨6, by omega⟩
  let x : MvPolynomial (Fin (9 + 1)) ℤ := X ⟨7, by omega⟩
  let y : MvPolynomial (Fin (9 + 1)) ℤ := X ⟨8, by omega⟩
  let m : MvPolynomial (Fin (9 + 1)) ℤ := X ⟨9, by omega⟩
  let b := th31_b a f
  let C_bnd := th31_C ν pr.δ pr.α a f
  let Xp := th31_X pr.δ P a f g pr.α
  let Yp := th31_Y ν pr.δ pr.α a f
  let L := l * Yp
  let U := 2 * L * Xp
  let V := 4 * g * w * Yp
  let W := b * w
  let K := Xp + 1 + k * (U ^ 2 * V - 2)
  let A := U * (V + 1)
  let Bp := 2 * Xp + 1
  let C := Bp + (A - 2) * h
  let D_l := (A ^ 2 - 4) * C ^ 2 + 4
  let E_l := C ^ 2 * D_l * x
  let F_l := 4 * (A ^ 2 - 4) * E_l ^ 2 + 1
  let G_l := 1 + C * D_l * F_l - 2 * (A + 2) * (A - 2) ^ 2 * E_l ^ 2
  let H_l := C + Bp * F_l + (2 * y - 1) * C * F_l
  let I_l := (G_l ^ 2 - 1) * H_l ^ 2 + 1
  let O := 8 * C_bnd ^ 3 * g * K ^ 2 - g ^ 2 * (32 * (C - K * L) ^ 2 * C_bnd ^ 3 + g ^ 2 * K ^ 2)
  M3Eval b (D_l * F_l * I_l) ((U ^ 4 * V ^ 2 - 4) * K ^ 2 + 4)
    (2 * A - 5) (3 * W * C - 2 * (W ^ 2 - 1)) O m

/-- Evaluation formula for `sunNinePoly P`. -/
private lemma eval_sunNinePoly {ν : ℕ} (P : MvPolynomial (Fin (ν + 1)) ℤ)
    (a f g h k l w x y m : ℕ) :
    let pr := mkTh31Params P
    let vec : Fin 9 → ℕ := fun i => match i.1 with
      | 0 => f | 1 => g | 2 => h | 3 => k | 4 => l | 5 => w | 6 => x | 7 => y | _ => m
    let b : ℤ := th31_b (a : ℤ) (f : ℤ)
    let C_bnd : ℤ := th31_C ν pr.δ pr.α (a : ℤ) (f : ℤ)
    let Xp : ℤ := th31_X pr.δ P (a : ℤ) (f : ℤ) (g : ℤ) pr.α
    let Yp : ℤ := th31_Y ν pr.δ pr.α (a : ℤ) (f : ℤ)
    let L : ℤ := (l : ℤ) * Yp
    let U : ℤ := 2 * L * Xp
    let V : ℤ := 4 * (g : ℤ) * (w : ℤ) * Yp
    let W : ℤ := b * (w : ℤ)
    let K : ℤ := Xp + 1 + (k : ℤ) * (U ^ 2 * V - 2)
    let A : ℤ := U * (V + 1)
    let Bp : ℤ := 2 * Xp + 1
    let C : ℤ := Bp + (A - 2) * (h : ℤ)
    let D_l : ℤ := lucasD A C
    let F_l : ℤ := lucasF A C (x : ℤ)
    let I_l : ℤ := lucasI A Bp C (x : ℤ) (y : ℤ)
    let O : ℤ := 8 * C_bnd ^ 3 * (g : ℤ) * K ^ 2 -
      (g : ℤ) ^ 2 * (32 * (C - K * L) ^ 2 * C_bnd ^ 3 + (g : ℤ) ^ 2 * K ^ 2)
    MvPolynomial.eval (Fin.cons (a : ℤ) (fun i => (vec i : ℤ))) (sunNinePoly P) =
      M3Eval b (D_l * F_l * I_l) ((U ^ 4 * V ^ 2 - 4) * K ^ 2 + 4)
        (2 * A - 5) (3 * W * C - 2 * (W ^ 2 - 1)) O (m : ℤ) := by
  dsimp only
  let vec : Fin 9 → ℕ := fun i => match i.1 with
    | 0 => f | 1 => g | 2 => h | 3 => k | 4 => l | 5 => w | 6 => x | 7 => y | _ => m
  let hom := MvPolynomial.eval (Fin.cons (a : ℤ) (fun i => (vec i : ℤ)))
  have hmap := map_th31_XYC hom (mkTh31Params P).δ (mkTh31Params P).α P
    (X 0) (X ⟨1, by omega⟩) (X ⟨2, by omega⟩)
  change hom (sunNinePoly P) = _
  unfold sunNinePoly
  dsimp only
  rw [map_M3Eval]
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
  rw [hmap.1, hmap.2.1, hmap.2.2.1, hmap.2.2.2]
  have hx0 : hom (X 0) = (a : ℤ) := by simp only [hom, eval_X]; rfl
  have hx1 : hom (X ⟨1, by omega⟩) = (f : ℤ) := by simp only [hom, eval_X]; rfl
  have hx2 : hom (X ⟨2, by omega⟩) = (g : ℤ) := by simp only [hom, eval_X]; rfl
  have hx3 : hom (X ⟨3, by omega⟩) = (h : ℤ) := by simp only [hom, eval_X]; rfl
  have hx4 : hom (X ⟨4, by omega⟩) = (k : ℤ) := by simp only [hom, eval_X]; rfl
  have hx5 : hom (X ⟨5, by omega⟩) = (l : ℤ) := by simp only [hom, eval_X]; rfl
  have hx6 : hom (X ⟨6, by omega⟩) = (w : ℤ) := by simp only [hom, eval_X]; rfl
  have hx7 : hom (X ⟨7, by omega⟩) = (x : ℤ) := by simp only [hom, eval_X]; rfl
  have hx8 : hom (X ⟨8, by omega⟩) = (y : ℤ) := by simp only [hom, eval_X]; rfl
  have hx9 : hom (X ⟨9, by omega⟩) = (m : ℤ) := by simp only [hom, eval_X]; rfl
  rw [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9]
  rfl

/-- Forward direction of Sun Theorem 1.1(i). -/
private theorem sunNinePoly_forward {ν : ℕ} (hν : 1 ≤ ν) (P : MvPolynomial (Fin (ν + 1)) ℤ)
    (hP_zero : ∀ a : ℕ, 0 < MvPolynomial.eval (Fin.cons (a : ℤ) (fun _ : Fin ν => (0 : ℤ))) P) (a : ℕ)
    (hsol : ∃ z : Fin ν → ℕ, MvPolynomial.eval (Fin.cons (a : ℤ) (fun i => (z i : ℤ))) P = 0) :
    ∃ x : Fin 9 → ℕ, (∀ i, 0 < x i) ∧
      MvPolynomial.eval (Fin.cons (a : ℤ) (fun i => (x i : ℤ))) (sunNinePoly P) = 0 := by
  set pr := mkTh31Params P
  rcases hsol with ⟨z, hz_eval⟩
  set mod_m : ℕ := 3 * (2 * a + 1)
  have hmod_pos : 0 < mod_m := by dsimp [mod_m]; omega
  have hcop : Nat.Coprime 2 mod_m :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (by dsimp [mod_m]; omega)
  have htot_pos : 0 < Nat.totient mod_m := Nat.totient_pos.mpr hmod_pos
  set zmax : ℕ := Finset.univ.sup z
  set t_pow : ℕ := zmax + mod_m + 2
  set e_half : ℕ := t_pow * Nat.totient mod_m
  set b0 : ℕ := 2 ^ (2 * e_half)
  have hb0_mod : b0 ≡ 1 [MOD mod_m] := by
    have h1 : 2 ^ Nat.totient mod_m ≡ 1 [MOD mod_m] := Nat.ModEq.pow_totient hcop
    have h2 := h1.pow (2 * t_pow)
    rw [← pow_mul, one_pow] at h2
    have hexp : Nat.totient mod_m * (2 * t_pow) = 2 * e_half := by dsimp [e_half]; ring
    rwa [hexp] at h2
  have hb0_gt : zmax + mod_m + 1 < b0 := by
    have h1 : t_pow < 2 ^ t_pow := Nat.lt_two_pow_self
    have h2 : t_pow ≤ 2 * e_half := by dsimp [e_half]; nlinarith only [htot_pos]
    have h3 : 2 ^ t_pow ≤ b0 := Nat.pow_le_pow_right (by norm_num) h2
    have h4 : t_pow < b0 := lt_of_lt_of_le h1 h3
    dsimp [t_pow] at h4; omega
  have h1_le_b0 : 1 ≤ b0 := Nat.one_le_two_pow
  have hdvd_b0 : mod_m ∣ b0 - 1 := by
    have h1 : b0 % mod_m = 1 % mod_m := hb0_mod
    have hlt : 1 < mod_m := by dsimp [mod_m]; omega
    rw [Nat.mod_eq_of_lt hlt] at h1
    refine ⟨b0 / mod_m, ?_⟩
    have hdiv := Nat.div_add_mod b0 mod_m
    omega
  rcases hdvd_b0 with ⟨f0, hf0_eq⟩
  have hb0_eq : b0 = 1 + 3 * (2 * a + 1) * f0 := by dsimp [mod_m] at hf0_eq; omega
  have hf0_pos : 1 ≤ f0 := by
    by_contra h0; have : f0 = 0 := by omega
    rw [this, mul_zero, add_zero] at hb0_eq; omega
  have hz_lt_b0 : ∀ i : Fin ν, z i < b0 := fun i => by
    have hle : z i ≤ zmax := Finset.le_sup (Finset.mem_univ i)
    omega
  set B0 : ℕ := 2 ^ (2 * pr.α) * b0 ^ pr.δ
  set C0 : ℕ := b0 * B0 ^ ((pr.δ + 1) ^ ν)
  set g0 : ℕ := ∑ i : Fin ν, z i * B0 ^ ((pr.δ + 1) ^ (i.1 + 1))
  have hg0_ge_b0 : b0 ≤ g0 := by
    have hex_pos : ∃ i : Fin ν, 1 ≤ z i := by
      by_contra hall; push Not at hall
      have hz0 : (fun i : Fin ν => (z i : ℤ)) = (fun _ => 0) := by
        funext i
        have hi := hall i
        have hzi : z i = 0 := by omega
        rw [hzi]; rfl
      rw [hz0] at hz_eval
      have := hP_zero a
      omega
    rcases hex_pos with ⟨i0, hi0⟩
    have hB0_ge_b0 : b0 ≤ B0 := by
      dsimp [B0]
      have h1 : 1 ≤ 2 ^ (2 * pr.α) := Nat.one_le_two_pow
      have h2 : b0 ≤ b0 ^ pr.δ := Nat.le_self_pow (by have := pr.hδ; omega) b0
      nlinarith only [h1, h2]
    have hpow_ge : B0 ≤ B0 ^ ((pr.δ + 1) ^ (i0.1 + 1)) :=
      Nat.le_self_pow (Nat.pow_pos (by have := pr.hδ; omega)).ne' B0
    calc b0 ≤ B0 := hB0_ge_b0
      _ ≤ B0 ^ ((pr.δ + 1) ^ (i0.1 + 1)) := hpow_ge
      _ ≤ z i0 * B0 ^ ((pr.δ + 1) ^ (i0.1 + 1)) := Nat.le_mul_of_pos_left _ hi0
      _ ≤ g0 := Finset.single_le_sum (f := fun i : Fin ν => z i * B0 ^ ((pr.δ + 1) ^ (i.1 + 1)))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0)
  have hcore := th31_core_bounds hν P hP_zero a f0 g0 hf0_pos
  dsimp only at hcore
  rw [← hb0_eq] at hcore
  obtain ⟨hb0_ge4, hb0_cast, hC0_cast, hcore_g⟩ := hcore
  have hg0_lt_C0 : g0 < C0 := by
    have hB0_p : B0 = 2 ^ (2 * pr.α + pr.δ * (2 * e_half)) := by
      dsimp [B0, b0]; rw [← pow_mul, ← pow_add, mul_comm (2 * e_half) pr.δ]
    have h2C_lo : 2 ^ (2 * e_half) * (2 ^ (2 * pr.α + pr.δ * (2 * e_half))) ^ ((pr.δ + 1) ^ ν) ≤ C0 := by
      rw [← hB0_p]
    have hC0_hi : C0 ≤ (2 ^ (2 * pr.α + pr.δ * (2 * e_half))) ^ ((pr.δ + 1) ^ ν + 1) := by
      rw [← hB0_p, pow_succ']; dsimp [C0]
      apply Nat.mul_le_mul_right
      dsimp [B0]
      have h1 : 1 ≤ 2 ^ (2 * pr.α) := Nat.one_le_two_pow
      have h2 : b0 ≤ b0 ^ pr.δ := Nat.le_self_pow (by have := pr.hδ; omega) b0
      nlinarith only [h1, h2]
    have h23 := lemma_2_3_pow2 (ν := ν) (δ := pr.δ) (eb := 2 * e_half)
      (eB := 2 * pr.α + pr.δ * (2 * e_half)) (c := g0) (C := C0)
      hν pr.hδ (by have := pr.hδ; nlinarith only [this]) (by have := pr.hα; omega)
      h2C_lo hC0_hi
    dsimp only at h23
    rw [← hB0_p] at h23
    exact (h23.mp ⟨z, hz_lt_b0, rfl⟩).1
  obtain ⟨hX_pos, hY_pos, hX_ge3b, hY_geb, hY_ge256, hiff_dvd⟩ :=
    hcore_g (by dsimp only [C0, B0, pr] at hg0_lt_C0 ⊢; omega)
  set X0n : ℕ := (th31_X pr.δ P (a : ℤ) (f0 : ℤ) (g0 : ℤ) pr.α).toNat
  set Y0n : ℕ := (th31_Y ν pr.δ pr.α (a : ℤ) (f0 : ℤ)).toNat
  have hX0_cast : (X0n : ℤ) = th31_X pr.δ P (a : ℤ) (f0 : ℤ) (g0 : ℤ) pr.α := by
    dsimp [X0n]; omega
  have hY0_cast : (Y0n : ℤ) = th31_Y ν pr.δ pr.α (a : ℤ) (f0 : ℤ) := by
    dsimp [Y0n]; omega
  have hdvd_ch : Y0n ∣ Nat.choose (2 * X0n) X0n :=
    (hiff_dvd (2 * e_half) rfl).mpr ⟨z, hz_lt_b0, rfl, hz_eval⟩
  obtain ⟨h0, k0, l0, w0, x0, y0, hh0, hk0, hl0, hw0, hx0, hy0,
    hDsq, hFsq, hIsq, hKsq, hdiv, _, hineq⟩ :=
    theorem_4_1 (b := b0) (g := g0) (X := X0n) (Y := Y0n) (e := 2 * e_half)
      (by omega) rfl (by omega) (by omega) hY_geb hdvd_ch
  have hb0_sq : IsSquare (b0 : ℤ) := by
    refine ⟨(2 : ℤ) ^ e_half, ?_⟩
    dsimp [b0]; rw [← pow_add, ← two_mul]
  have hC0_cast' : (C0 : ℤ) = th31_C ν pr.δ pr.α (a : ℤ) (f0 : ℤ) := hC0_cast
  clear hcore_g hiff_dvd hz_lt_b0 hb0_eq hf0_eq hb0_mod hb0_gt hcop htot_pos hmod_pos
    hdvd_ch hz_eval hX_pos hY_pos hY_ge256
  clear_value mod_m zmax t_pow e_half b0 B0 C0 g0 X0n Y0n
  set L0 : ℤ := (l0 : ℤ) * (Y0n : ℤ)
  set U0 : ℤ := 2 * L0 * (X0n : ℤ)
  set V0 : ℤ := 4 * (g0 : ℤ) * (w0 : ℤ) * (Y0n : ℤ)
  set W0 : ℤ := (b0 : ℤ) * (w0 : ℤ)
  set K0 : ℤ := (X0n : ℤ) + 1 + (k0 : ℤ) * (U0 ^ 2 * V0 - 2)
  set A0 : ℤ := U0 * (V0 + 1)
  set B0p : ℕ := 2 * X0n + 1
  set C0l : ℤ := (B0p : ℤ) + (A0 - 2) * (h0 : ℤ)
  set O0 : ℤ := 8 * (C0 : ℤ) ^ 3 * (g0 : ℤ) * K0 ^ 2 -
    (g0 : ℤ) ^ 2 * (32 * (C0l - K0 * L0) ^ 2 * (C0 : ℤ) ^ 3 + (g0 : ℤ) ^ 2 * K0 ^ 2)
  have h2A5_ne : 2 * A0 - 5 ≠ 0 := by
    have hA_even : 2 ∣ A0 := ⟨L0 * (X0n : ℤ) * (V0 + 1), by dsimp [A0, U0]; ring⟩
    rcases hA_even with ⟨t, ht⟩; omega
  have hO0_pos : 0 < O0 := by
    have hg1 : (1 : ℤ) ≤ g0 := by exact_mod_cast (show 1 ≤ g0 by omega)
    have hg_lt_z : (g0 : ℤ) < C0 := by exact_mod_cast hg0_lt_C0
    have hC0_pos : (1 : ℤ) ≤ C0 := by omega
    have hK_pos : (1 : ℤ) ≤ K0 := by
      have hY1 : (1 : ℤ) ≤ Y0n := by exact_mod_cast (show 1 ≤ Y0n by omega)
      have hX1 : (1 : ℤ) ≤ X0n := by exact_mod_cast (show 1 ≤ X0n by omega)
      have hl1 : (1 : ℤ) ≤ l0 := by exact_mod_cast (show 1 ≤ l0 by omega)
      have hw1 : (1 : ℤ) ≤ w0 := by exact_mod_cast (show 1 ≤ w0 by omega)
      have hk1 : (1 : ℤ) ≤ k0 := by exact_mod_cast (show 1 ≤ k0 by omega)
      have hL1 : 1 ≤ L0 := by dsimp [L0]; nlinarith only [hl1, hY1]
      have hU2 : 2 ≤ U0 := by dsimp [U0]; nlinarith only [hL1, hX1]
      have hV4 : 4 ≤ V0 := by
        have hgw : (1 : ℤ) ≤ (g0 : ℤ) * w0 := by nlinarith only [hg1, hw1]
        dsimp [V0]; nlinarith only [hgw, hY1]
      have hUV : 2 ≤ U0 ^ 2 * V0 := by nlinarith only [hU2, hV4]
      dsimp [K0]; nlinarith only [hX1, hk1, hUV]
    have hK2_pos : 1 ≤ K0 ^ 2 := by nlinarith only [hK_pos]
    have hC3_pos : 1 ≤ (C0 : ℤ) ^ 3 := by
      have hC2 : 1 ≤ (C0 : ℤ) ^ 2 := by nlinarith only [hC0_pos]
      nlinarith only [hC0_pos, hC2]
    have hg3_lt : (g0 : ℤ) ^ 3 < (C0 : ℤ) ^ 3 := by
      have h1 : (g0 : ℤ) ^ 2 ≤ (C0 : ℤ) ^ 2 := by nlinarith only [hg1, hg_lt_z]
      nlinarith only [h1, hg1, hg_lt_z]
    have h1 : 32 * (g0 : ℤ) ^ 2 * (C0l - K0 * L0) ^ 2 < 2 * K0 ^ 2 := by linarith only [hineq]
    have h2 : 32 * (g0 : ℤ) ^ 2 * (C0l - K0 * L0) ^ 2 * (C0 : ℤ) ^ 3 < 2 * K0 ^ 2 * (C0 : ℤ) ^ 3 :=
      mul_lt_mul_of_pos_right h1 (by omega)
    have h3 : (g0 : ℤ) ^ 4 * K0 ^ 2 < (g0 : ℤ) * (C0 : ℤ) ^ 3 * K0 ^ 2 := by
      have : (g0 : ℤ) ^ 4 < (g0 : ℤ) * (C0 : ℤ) ^ 3 := by nlinarith only [hg3_lt, hg1]
      nlinarith only [this, hK2_pos]
    have h4 : 2 * (C0 : ℤ) ^ 3 * K0 ^ 2 ≤ 2 * (C0 : ℤ) ^ 3 * (g0 : ℤ) * K0 ^ 2 := by
      have : (0 : ℤ) ≤ 2 * (C0 : ℤ) ^ 3 * K0 ^ 2 := by positivity
      nlinarith only [this, hg1]
    have h5 : (0 : ℤ) < (C0 : ℤ) ^ 3 * (g0 : ℤ) * K0 ^ 2 :=
      mul_pos (mul_pos (by omega) (by omega)) (by omega)
    dsimp [O0]; linarith only [h2, h3, h4, h5]
  have hDFI_sq : IsSquare (lucasD A0 C0l * lucasF A0 C0l (x0 : ℤ) * lucasI A0 (B0p : ℤ) C0l (x0 : ℤ) (y0 : ℤ)) := by
    rcases hDsq with ⟨rD, hrD⟩; rcases hFsq with ⟨rF, hrF⟩; rcases hIsq with ⟨rI, hrI⟩
    refine ⟨rD * rF * rI, ?_⟩
    have h1 : lucasD A0 C0l = rD * rD := hrD
    have h2 : lucasF A0 C0l (x0 : ℤ) = rF * rF := hrF
    have h3 : lucasI A0 (B0p : ℤ) C0l (x0 : ℤ) (y0 : ℤ) = rI * rI := hrI
    rw [h1, h2, h3]; ring
  obtain ⟨m0, hm0_pos, hM0⟩ := M3Eval_forward h2A5_ne hb0_sq hDFI_sq hKsq hdiv hO0_pos
  let vec : Fin 9 → ℕ := fun i => match i.1 with
    | 0 => f0 | 1 => g0 | 2 => h0 | 3 => k0 | 4 => l0 | 5 => w0 | 6 => x0 | 7 => y0 | _ => m0
  have hvec_pos : ∀ i : Fin 9, 0 < vec i := fun ⟨i, hi⟩ => by
    interval_cases i
    · exact hf0_pos
    · exact lt_of_lt_of_le (by omega) hg0_ge_b0
    · exact lt_of_lt_of_le (by omega) hh0
    · exact lt_of_lt_of_le (by omega) hk0
    · exact lt_of_lt_of_le (by omega) hl0
    · exact lt_of_lt_of_le (by omega) hw0
    · exact lt_of_lt_of_le (by omega) hx0
    · exact lt_of_lt_of_le (by omega) hy0
    · exact hm0_pos
  refine ⟨vec, hvec_pos, ?_⟩
  rw [eval_sunNinePoly P a f0 g0 h0 k0 l0 w0 x0 y0 m0]
  rw [← hb0_cast, ← hC0_cast', ← hX0_cast, ← hY0_cast]
  have hB0p_cast : ((B0p : ℕ) : ℤ) = 2 * (X0n : ℤ) + 1 := by dsimp [B0p]
  dsimp only [O0, C0l, A0, K0, W0, V0, U0, L0] at hM0
  rw [hB0p_cast] at hM0
  exact hM0

/-- Backward direction of Sun Theorem 1.1(i). -/
private theorem sunNinePoly_backward {ν : ℕ} (hν : 1 ≤ ν) (P : MvPolynomial (Fin (ν + 1)) ℤ)
    (hP_zero : ∀ a : ℕ, 0 < MvPolynomial.eval (Fin.cons (a : ℤ) (fun _ : Fin ν => (0 : ℤ))) P) (a : ℕ)
    (hsol : ∃ x : Fin 9 → ℕ, (∀ i, 0 < x i) ∧
      MvPolynomial.eval (Fin.cons (a : ℤ) (fun i => (x i : ℤ))) (sunNinePoly P) = 0) :
    ∃ z : Fin ν → ℕ, MvPolynomial.eval (Fin.cons (a : ℤ) (fun i => (z i : ℤ))) P = 0 := by
  rcases hsol with ⟨vec, hvec_pos, heval⟩
  set f := vec 0; set g := vec 1; set h := vec 2; set k := vec 3
  set l := vec 4; set w := vec 5; set x := vec 6; set y := vec 7; set m := vec 8
  have hvec_eq : vec = fun i : Fin 9 => match i.1 with
      | 0 => f | 1 => g | 2 => h | 3 => k | 4 => l | 5 => w | 6 => x | 7 => y | _ => m := by
    funext ⟨i, hi⟩; interval_cases i <;> rfl
  rw [hvec_eq, eval_sunNinePoly P a f g h k l w x y m] at heval
  have hf_pos : 1 ≤ f := hvec_pos 0
  have hg_pos : 1 ≤ g := hvec_pos 1
  have hh_pos : 1 ≤ h := hvec_pos 2
  have hk_pos : 1 ≤ k := hvec_pos 3
  have hl_pos : 1 ≤ l := hvec_pos 4
  have hw_pos : 1 ≤ w := hvec_pos 5
  have hx_pos : 1 ≤ x := hvec_pos 6
  have hy_pos : 1 ≤ y := hvec_pos 7
  have hcore := th31_core_bounds hν P hP_zero a f g hf_pos
  dsimp only at hcore
  obtain ⟨hb_ge4, hb_cast, hC_cast, hcore_g⟩ := hcore
  set b_nat : ℕ := 1 + 3 * (2 * a + 1) * f
  set C_nat : ℕ := b_nat * (2 ^ (2 * (mkTh31Params P).α) * b_nat ^ (mkTh31Params P).δ) ^ (((mkTh31Params P).δ + 1) ^ ν)
  set b_int : ℤ := th31_b (a : ℤ) (f : ℤ)
  set C_int : ℤ := th31_C ν (mkTh31Params P).δ (mkTh31Params P).α (a : ℤ) (f : ℤ)
  set Xp : ℤ := th31_X (mkTh31Params P).δ P (a : ℤ) (f : ℤ) (g : ℤ) (mkTh31Params P).α
  set Yp : ℤ := th31_Y ν (mkTh31Params P).δ (mkTh31Params P).α (a : ℤ) (f : ℤ)
  clear_value b_int C_int Xp Yp
  set L : ℤ := (l : ℤ) * Yp
  set U : ℤ := 2 * L * Xp
  set V : ℤ := 4 * (g : ℤ) * (w : ℤ) * Yp
  set K : ℤ := Xp + 1 + (k : ℤ) * (U ^ 2 * V - 2)
  set A : ℤ := U * (V + 1)
  set Bp : ℤ := 2 * Xp + 1
  set C : ℤ := Bp + (A - 2) * (h : ℤ)
  have h2A5_ne : 2 * A - 5 ≠ 0 := by
    have hA_even : 2 ∣ A := ⟨L * Xp * (V + 1), by dsimp [A, U]; ring⟩
    rcases hA_even with ⟨t, ht⟩; omega
  obtain ⟨_hb_sq, hDFI_sq, hK_sq, hdiv, hO_pos⟩ :=
    M3Eval_backward h2A5_ne (Nat.cast_nonneg m) heval
  rw [← hC_cast] at hO_pos
  have hC_nat_pos : (1 : ℤ) ≤ C_nat := by
    have : 1 ≤ C_nat := Nat.mul_pos (by omega) (Nat.pow_pos (Nat.mul_pos Nat.one_le_two_pow (Nat.pow_pos (by omega))))
    exact_mod_cast this
  have hC3_pos : (1 : ℤ) ≤ (C_nat : ℤ) ^ 3 := by
    have hC2 : (1 : ℤ) ≤ (C_nat : ℤ) ^ 2 := by nlinarith only [hC_nat_pos]
    nlinarith only [hC_nat_pos, hC2]
  have hg_pos_z : (1 : ℤ) ≤ g := by exact_mod_cast hg_pos
  have hK2_pos : 0 < K ^ 2 := by
    by_contra h0
    have hK0 : K ^ 2 = 0 := by nlinarith only [h0, sq_nonneg K]
    change 0 < 8 * (C_nat : ℤ) ^ 3 * (g : ℤ) * K ^ 2 -
      (g : ℤ) ^ 2 * (32 * (C - K * L) ^ 2 * (C_nat : ℤ) ^ 3 + (g : ℤ) ^ 2 * K ^ 2) at hO_pos
    rw [hK0] at hO_pos
    have : (0 : ℤ) ≤ (g : ℤ) ^ 2 * (32 * (C - K * L) ^ 2 * (C_nat : ℤ) ^ 3) := by positivity
    linarith only [hO_pos, this]
  have hg_lt_2C : g < 2 * C_nat := by
    change 0 < 8 * (C_nat : ℤ) ^ 3 * (g : ℤ) * K ^ 2 -
      (g : ℤ) ^ 2 * (32 * (C - K * L) ^ 2 * (C_nat : ℤ) ^ 3 + (g : ℤ) ^ 2 * K ^ 2) at hO_pos
    have h1 : (g : ℤ) ^ 4 * K ^ 2 < 8 * (C_nat : ℤ) ^ 3 * (g : ℤ) * K ^ 2 := by
      have hnn : (0 : ℤ) ≤ (g : ℤ) ^ 2 * (32 * (C - K * L) ^ 2 * (C_nat : ℤ) ^ 3) := by positivity
      linarith only [hO_pos, hnn]
    have h2 : (g : ℤ) ^ 3 < (2 * (C_nat : ℤ)) ^ 3 := by
      have : (g : ℤ) ^ 3 * ((g : ℤ) * K ^ 2) < (8 * (C_nat : ℤ) ^ 3) * ((g : ℤ) * K ^ 2) := by
        linarith only [h1]
      have hgK : 0 < (g : ℤ) * K ^ 2 := mul_pos (by omega) hK2_pos
      have h3 : (g : ℤ) ^ 3 < 8 * (C_nat : ℤ) ^ 3 := lt_of_mul_lt_mul_right this (le_of_lt hgK)
      linarith only [h3]
    by_contra hge
    have hge_z : 2 * (C_nat : ℤ) ≤ g := by omega
    have hsq : (2 * (C_nat : ℤ)) ^ 2 ≤ (g : ℤ) ^ 2 := by nlinarith only [hge_z, hC_nat_pos]
    nlinarith only [h2, hge_z, hsq, hC_nat_pos]
  have hineq : 4 * (C - K * L) ^ 2 < K ^ 2 := by
    change 0 < 8 * (C_nat : ℤ) ^ 3 * (g : ℤ) * K ^ 2 -
      (g : ℤ) ^ 2 * (32 * (C - K * L) ^ 2 * (C_nat : ℤ) ^ 3 + (g : ℤ) ^ 2 * K ^ 2) at hO_pos
    have h1 : 32 * (g : ℤ) ^ 2 * (C - K * L) ^ 2 * (C_nat : ℤ) ^ 3 <
        8 * (C_nat : ℤ) ^ 3 * (g : ℤ) * K ^ 2 := by
      have hnn : (0 : ℤ) ≤ (g : ℤ) ^ 4 * K ^ 2 := by positivity
      linarith only [hO_pos, hnn]
    have h2 : 32 * (g : ℤ) * (C - K * L) ^ 2 < 8 * K ^ 2 := by
      have hfac : 0 < (g : ℤ) * (C_nat : ℤ) ^ 3 := mul_pos (by omega) (by omega)
      have h1' : (32 * (g : ℤ) * (C - K * L) ^ 2) * ((g : ℤ) * (C_nat : ℤ) ^ 3) <
          (8 * K ^ 2) * ((g : ℤ) * (C_nat : ℤ) ^ 3) := by linarith only [h1]
      exact lt_of_mul_lt_mul_right h1' (le_of_lt hfac)
    have h3 : 4 * (C - K * L) ^ 2 ≤ 4 * (g : ℤ) * (C - K * L) ^ 2 := by
      have : 0 ≤ 4 * (C - K * L) ^ 2 := by positivity
      nlinarith only [this, hg_pos_z]
    linarith only [h2, h3]
  obtain ⟨hXp_pos, hYp_pos, hX_ge3b, hY_geb, hY_ge256, hiff_dvd⟩ := hcore_g hg_lt_2C
  set Xn : ℕ := Xp.toNat
  set Yn : ℕ := Yp.toNat
  have hXn_cast : (Xn : ℤ) = Xp := by dsimp [Xn]; omega
  have hYn_cast : (Yn : ℤ) = Yp := by dsimp [Yn]; omega
  have h42 := theorem_4_2 (b := b_nat) (g := g) (X := Xn) (Y := Yn)
    (h := h) (k := k) (l := l) (w := w) (x := x) (y := y)
    (by omega) hg_pos hX_ge3b hY_geb hY_ge256 hh_pos hk_pos hl_pos hw_pos hx_pos hy_pos
    (by dsimp only; push_cast; rw [hXn_cast, hYn_cast]; exact hDFI_sq)
    (by dsimp only; rw [hXn_cast, hYn_cast]; exact hK_sq)
    (by dsimp only; push_cast; rw [hXn_cast, hYn_cast, hb_cast]; exact hdiv)
    (by dsimp only; push_cast; rw [hXn_cast, hYn_cast]; exact hineq)
  obtain ⟨⟨eb, hb_pow2⟩, hdvd_ch⟩ := h42
  obtain ⟨z, _, _, hP0⟩ := (hiff_dvd eb hb_pow2).mp hdvd_ch
  exact ⟨z, hP0⟩

/-- Sun Theorem 1.1(i): any single-parameter Diophantine predicate with `P(a, 0, ..., 0) > 0`
is equivalent to `∃ x : Fin 9 → ℕ, (∀ i, 0 < x i) ∧ eval (Fin.cons a x) (sunNinePoly P) = 0`. -/
private theorem sunNinePoly_iff {ν : ℕ} (hν : 1 ≤ ν) (P : MvPolynomial (Fin (ν + 1)) ℤ)
    (hP_zero : ∀ a : ℕ, 0 < MvPolynomial.eval (Fin.cons (a : ℤ) (fun _ : Fin ν => (0 : ℤ))) P) (a : ℕ) :
    (∃ z : Fin ν → ℕ, MvPolynomial.eval (Fin.cons (a : ℤ) (fun i => (z i : ℤ))) P = 0) ↔
      ∃ x : Fin 9 → ℕ, (∀ i, 0 < x i) ∧
        MvPolynomial.eval (Fin.cons (a : ℤ) (fun i => (x i : ℤ))) (sunNinePoly P) = 0 :=
  ⟨sunNinePoly_forward hν P hP_zero a, sunNinePoly_backward hν P hP_zero a⟩

/-- Part 1: 9 positive-integer witnesses suffice for `DescribesDivisorSum`. -/
theorem part1_nine_witnesses :
    ∃ p : MvPolynomial (Fin (2 + 9)) ℤ, DescribesDivisorSum p := by
  let sub : Fin (9 + 1) → MvPolynomial (Fin (2 + 9)) ℤ :=
    Fin.cases
      (((X 0 + X 1) * (X 0 + X 1 + 1) + 2 * X 0 : MvPolynomial (Fin (2 + 9)) ℤ))
      (fun j => X (Fin.natAdd 2 j))
  have hsub_eval : ∀ (n c : ℕ) (x : Fin 9 → ℕ),
      (fun i => MvPolynomial.eval (valuesWithWitnesses n c x) (sub i)) =
        Fin.cons (pairNC n c : ℤ) (fun i => (x i : ℤ)) := by
    intro n c x
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · have hv0 : valuesWithWitnesses n c x 0 = (n : ℤ) := by
        change valuesWithWitnesses n c x (Fin.castAdd 9 0) = (n : ℤ)
        simp only [valuesWithWitnesses, Fin.addCases_left]; rfl
      have hv1 : valuesWithWitnesses n c x 1 = (c : ℤ) := by
        change valuesWithWitnesses n c x (Fin.castAdd 9 1) = (c : ℤ)
        simp only [valuesWithWitnesses, Fin.addCases_left]; rfl
      simp only [sub, Fin.cases_zero, map_add, map_mul, map_one, map_ofNat, eval_X, hv0, hv1,
        Fin.cons_zero, pairNC]
      push_cast; ring
    · simp [sub, valuesWithWitnesses, Fin.cons_succ]
  refine ⟨X 0 * MvPolynomial.bind₁ sub (sunNinePoly divisorSumSinglePoly), ?_⟩
  intro n c
  by_cases hn : 0 < n
  · simp only [hn, true_implies]
    rw [divisorSumSinglePoly_iff hn,
      sunNinePoly_iff (by omega : 1 ≤ 61) divisorSumSinglePoly divisorSumSinglePoly_zero_pos (pairNC n c)]
    constructor
    · rintro ⟨x, hx_pos, hx_eval⟩
      refine ⟨x, hx_pos, ?_⟩
      simp only [map_mul, eval_X, eval_bind₁_eq, hsub_eval, hx_eval, mul_zero]
    · rintro ⟨x, hx_pos, hx_eval⟩
      simp only [map_mul, eval_X, eval_bind₁_eq, hsub_eval] at hx_eval
      have hn_ne : valuesWithWitnesses n c x 0 ≠ 0 := by
        have h0 : valuesWithWitnesses n c x 0 = (n : ℤ) := by
          change valuesWithWitnesses n c x (Fin.castAdd 9 0) = (n : ℤ)
          simp only [valuesWithWitnesses, Fin.addCases_left]; rfl
        rw [h0]; omega
      exact ⟨x, hx_pos, (mul_eq_zero.mp hx_eval).resolve_left hn_ne⟩
  · have hn0 : n = 0 := by omega
    subst hn0
    simp only [lt_self_iff_false, false_implies, true_iff]
    refine ⟨fun _ => 1, fun _ => Nat.one_pos, ?_⟩
    simp only [map_mul, eval_X]
    have h0 : valuesWithWitnesses 0 c (fun _ : Fin 9 => 1) 0 = 0 := by
      change valuesWithWitnesses 0 c (fun _ : Fin 9 => 1) (Fin.castAdd 9 0) = 0
      simp only [valuesWithWitnesses, Fin.addCases_left]; rfl
    rw [h0, zero_mul]

end

end Part1Nine

end OMA_mo_291045_Proof

theorem OMA.solution : type_of% @OMA.S_mo_291045.main :=
  ⟨OMA_mo_291045_Proof.Part1Nine.part1_nine_witnesses,
   ⟨OMA_mo_291045_Proof.divisorSumPoly58,
    OMA_mo_291045_Proof.divisorSumPoly58_totalDegree,
    OMA_mo_291045_Proof.divisorSumPoly58_describes⟩⟩
