import OMAReductions.R_oeis_a226014_R1

/-!
# Mersenne Base-10 Pseudoprime Reduction (`oeis-a226014.R1.H1.R1`)

Unconditionally proves for every `n = 2 ^ x - 1 > 1` with `(10 : ZMod n) ^ (n - 1) = 1`:

1. **`n.Coprime 10` (`not_five_dvd`)**: `5 ∤ n`, since `5 ∣ n` forces `10 ^ (n - 1) ≡ 0 (mod 5)`.
2. **`¬ 4 ∣ x` (`not_four_dvd_exp`)**: since `4 ∣ x` implies `5 ∣ 2 ^ x - 1 = n`, eliminating a
   quarter of all exponents immediately.
3. **`orderOf (2 : ZMod n) = x` (`orderOf_two_eq_exp`)**: `2 ^ x ≡ 1 (mod n)` while
   `1 < 2 ^ k < n` for all `0 < k < x`.
4. **Small exponents discharged (`x ∈ {2, 3, 5, 7}`)**: `M_2 = 3`, `M_3 = 7`, `M_5 = 31`, and
   `M_7 = 127` are prime; `x = 4` is eliminated by `¬ 4 ∣ x`.

Splits the remaining cases cleanly into:

- `H1`: prime-exponent Mersenne numbers `n = 2 ^ p - 1` (`p ≥ 11`, `n % 8 = 7`, `n.Coprime 10`,
  `orderOf (2 : ZMod n) = p`).
- `H2`: composite-exponent numbers `n = 2 ^ x - 1` (`x ≥ 6`, `¬ 4 ∣ x`, `n % 8 = 7`,
  `n.Coprime 10`, `orderOf (2 : ZMod n) = x`) cannot satisfy `(10 : ZMod n) ^ (n - 1) = 1`.
-/

namespace OMA.R_oeis_a226014_R1_H1_R1

/-- No composite prime-exponent Mersenne number `n = 2 ^ p - 1` (`p ≥ 11`, `n % 8 = 7`,
`n.Coprime 10`, `orderOf (2 : ZMod n) = p`) is a base-10 Fermat pseudoprime. -/
def H1 : Prop :=
  ∀ n p : ℕ, 1 < n → p.Prime → 11 ≤ p → n + 1 = 2 ^ p →
    n % 8 = 7 → n.Coprime 10 → orderOf (2 : ZMod n) = p →
    (10 : ZMod n) ^ (n - 1) = 1 → n.Prime

/-- No composite-exponent number `n = 2 ^ x - 1` (`x ≥ 6`, `¬ 4 ∣ x`, `n % 8 = 7`,
`n.Coprime 10`, `orderOf (2 : ZMod n) = x`) satisfies `(10 : ZMod n) ^ (n - 1) = 1`. -/
def H2 : Prop :=
  ∀ n x : ℕ, 1 < n → 6 ≤ x → ¬ x.Prime → ¬ 4 ∣ x → n + 1 = 2 ^ x →
    n % 8 = 7 → n.Coprime 10 → orderOf (2 : ZMod n) = x →
    (10 : ZMod n) ^ (n - 1) ≠ 1

lemma not_five_dvd {n : ℕ} (hn : 1 < n) (hpow : (10 : ZMod n) ^ (n - 1) = 1) : ¬ 5 ∣ n := by
  intro h5
  have hcast : (10 : ZMod n) ^ (n - 1) = ((10 ^ (n - 1) : ℕ) : ZMod n) := by push_cast; rfl
  rw [hcast] at hpow
  have hmod_n : 10 ^ (n - 1) % n = 1 := by
    have := congrArg ZMod.val hpow
    rw [ZMod.val_natCast, ZMod.val_one'' (by omega : n ≠ 1)] at this
    exact this
  have h5_dvd_pow : 5 ∣ 10 ^ (n - 1) :=
    dvd_trans (by norm_num : 5 ∣ 10) (dvd_pow_self 10 (by omega))
  have h5_dvd_rem : 5 ∣ 10 ^ (n - 1) % n := by
    have hdiv : 10 ^ (n - 1) = n * (10 ^ (n - 1) / n) + 10 ^ (n - 1) % n :=
      (Nat.div_add_mod _ _).symm
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left h5 _)).mp (hdiv ▸ h5_dvd_pow)
  rw [hmod_n] at h5_dvd_rem
  omega

lemma coprime_ten {n : ℕ} (hn : 1 < n) (hodd : Odd n) (hpow : (10 : ZMod n) ^ (n - 1) = 1) :
    n.Coprime 10 := by
  have h2 : ¬ 2 ∣ n := by
    intro h2d
    have := Nat.odd_iff.mp hodd
    omega
  have h5 : ¬ 5 ∣ n := not_five_dvd hn hpow
  rw [show (10 : ℕ) = 2 * 5 by norm_num]
  exact ((Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm).mul_right
    ((show Nat.Prime 5 by norm_num).coprime_iff_not_dvd.mpr h5).symm

lemma not_four_dvd_exp {n x : ℕ} (hn : 1 < n) (heq : n + 1 = 2 ^ x)
    (hpow : (10 : ZMod n) ^ (n - 1) = 1) : ¬ 4 ∣ x := by
  rintro ⟨k, rfl⟩
  have h5_dvd_n : 5 ∣ n := by
    have h16 : (2 ^ (4 * k)) % 5 = 1 := by
      rw [pow_mul, Nat.pow_mod]
      norm_num
    have hsum : n + 1 = 2 ^ (4 * k) := heq
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  exact not_five_dvd hn hpow h5_dvd_n

lemma orderOf_two_eq_exp {n x : ℕ} (hn : 1 < n) (hx : 0 < x) (heq : n + 1 = 2 ^ x) :
    orderOf (2 : ZMod n) = x := by
  have hpow : (2 : ZMod n) ^ x = 1 := by
    have h0 : ((2 ^ x : ℕ) : ZMod n) = ((n + 1 : ℕ) : ZMod n) := by rw [heq]
    push_cast at h0
    simpa [ZMod.natCast_self] using h0
  have hdvd : orderOf (2 : ZMod n) ∣ x := orderOf_dvd_of_pow_eq_one hpow
  have hpos : 0 < orderOf (2 : ZMod n) := Nat.pos_of_dvd_of_pos hdvd hx
  have hle : orderOf (2 : ZMod n) ≤ x := Nat.le_of_dvd hx hdvd
  by_contra hne
  have hlt : orderOf (2 : ZMod n) < x := lt_of_le_of_ne hle hne
  have hord_pow : (2 : ZMod n) ^ orderOf (2 : ZMod n) = 1 := pow_orderOf_eq_one _
  have hcast : ((2 ^ orderOf (2 : ZMod n) : ℕ) : ZMod n) = 1 := by push_cast; exact hord_pow
  have hrem : 2 ^ orderOf (2 : ZMod n) % n = 1 := by
    have := congrArg ZMod.val hcast
    rw [ZMod.val_natCast, ZMod.val_one'' (by omega : n ≠ 1)] at this
    exact this
  have h2_ge : 2 ≤ 2 ^ orderOf (2 : ZMod n) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ orderOf (2 : ZMod n) := Nat.pow_le_pow_right (by norm_num) hpos
  have h2_lt : 2 ^ orderOf (2 : ZMod n) < n := by
    have hmul : 2 * 2 ^ orderOf (2 : ZMod n) ≤ 2 ^ x := by
      calc 2 * 2 ^ orderOf (2 : ZMod n) = 2 ^ (orderOf (2 : ZMod n) + 1) := by rw [pow_succ]; ring
        _ ≤ 2 ^ x := Nat.pow_le_pow_right (by norm_num) hlt
    omega
  rw [Nat.mod_eq_of_lt h2_lt] at hrem
  omega

theorem main : H1 → H2 → OMA.R_oeis_a226014_R1.H1 := by
  intro h1 h2 n hn hodd hpow ⟨x, hx, heq⟩
  have hx2 : 2 ≤ x := by
    by_contra hlt
    have hx1 : x = 1 := by omega
    subst hx1
    omega
  have hcop : n.Coprime 10 := coprime_ten hn hodd hpow
  have hnot4 : ¬ 4 ∣ x := not_four_dvd_exp hn heq hpow
  have hord : orderOf (2 : ZMod n) = x := orderOf_two_eq_exp hn hx heq
  by_cases hsmall : x ≤ 10
  · interval_cases x
    · have : n = 3 := by omega
      subst this; norm_num
    · have : n = 7 := by omega
      subst this; norm_num
    · exact False.elim (hnot4 ⟨1, by norm_num⟩)
    · have : n = 31 := by omega
      subst this; norm_num
    · have h8 : 8 ∣ 2 ^ 6 := by norm_num
      have hmod8 : n % 8 = 7 := by omega
      exact False.elim (h2 n 6 hn (by norm_num) (by norm_num) hnot4 heq hmod8 hcop hord hpow)
    · have : n = 127 := by omega
      subst this; norm_num
    · exact False.elim (hnot4 ⟨2, by norm_num⟩)
    · have h8 : 8 ∣ 2 ^ 9 := by norm_num
      have hmod8 : n % 8 = 7 := by omega
      exact False.elim (h2 n 9 hn (by norm_num) (by norm_num) hnot4 heq hmod8 hcop hord hpow)
    · have h8 : 8 ∣ 2 ^ 10 := by norm_num
      have hmod8 : n % 8 = 7 := by omega
      exact False.elim (h2 n 10 hn (by norm_num) (by norm_num) hnot4 heq hmod8 hcop hord hpow)
  · have hge11 : 11 ≤ x := by omega
    have h8 : 8 ∣ 2 ^ x := dvd_trans (by norm_num : 8 ∣ 2 ^ 3) (Nat.pow_dvd_pow 2 (by omega))
    have hmod8 : n % 8 = 7 := by omega
    by_cases hxp : x.Prime
    · exact h1 n x hn hxp hge11 heq hmod8 hcop hord hpow
    · exact False.elim (h2 n x hn (by omega) hxp hnot4 heq hmod8 hcop hord hpow)

end OMA.R_oeis_a226014_R1_H1_R1
