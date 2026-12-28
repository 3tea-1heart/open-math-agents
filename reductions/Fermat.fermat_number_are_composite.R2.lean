import FormalConjectures.Wikipedia.Fermat
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# `F_5..F_19` & `F_23` Discharged, Euler–Lucas Congruence, and Pépin Converse (`Fermat.fermat_number_are_composite.R2`)

Reduces `Fermat.fermat_number_are_composite` (`∀ n > 4, ¬ Prime n.fermatNumber`) by proving
unconditionally:

1. **All 15 cases `F_5, ..., F_19` (completely discharging `R1.H1`) plus `F_23`**: proved composite
   via verified modular squaring witnesses (`sqMod_eq_pow_mod` and `not_prime_fermat_of_sqMod`),
   covering Euler's `641 ∣ F_5` through Riesel's `70525124609 ∣ F_19`, the 54-digit factor of
   `F_14` (2010), and `167772161 = 5 · 2^25 + 1 ∣ F_23`.
2. **Euler–Lucas divisor theorem (`euler_lucas_dvd_sub_one`)**: for every `n ≥ 2` and prime
   `p ∣ F_n`, we have `orderOf (2 : ZMod p) = 2 ^ (n + 1)` and `2 ^ (n + 2) ∣ p - 1`
   (using `ZMod.exists_sq_eq_two_iff` and Euler's criterion).
3. **Converse of Pépin's test (`pepin_converse`)**: for every `n ≥ 2`, if `F_n` is prime then
   `(3 : ZMod F_n) ^ (2 ^ (2 ^ n - 1)) = -1` (using quadratic reciprocity via `F_n ≡ 1 (mod 4)`
   and `F_n ≡ 2 (mod 3)`).

The remaining open indices `n ≥ 20` (`n ≠ 23`) are split evenly by parity of `n` (which also fixes
`F_n mod 7`: `3` for even `n`, `5` for odd `n`) into two Pépin-failure hypotheses:

- `H1`: for every even `n ≥ 20`, `(3 : ZMod F_n) ^ (2 ^ (2 ^ n - 1)) ≠ -1`.
- `H2`: for every odd `n ≥ 21` with `n ≠ 23`, `(3 : ZMod F_n) ^ (2 ^ (2 ^ n - 1)) ≠ -1`.
-/

namespace OMA.R_Fermat_fermat_number_are_composite_R2

/-- Every even-indexed Fermat number `F_n` (`n ≥ 20`) fails Pépin's test. -/
def H1 : Prop :=
  ∀ n : ℕ, 20 ≤ n → Even n → (3 : ZMod n.fermatNumber) ^ (2 ^ (2 ^ n - 1)) ≠ -1

/-- Every odd-indexed Fermat number `F_n` (`n ≥ 21`, `n ≠ 23`) fails Pépin's test. -/
def H2 : Prop :=
  ∀ n : ℕ, 21 ≤ n → Odd n → n ≠ 23 → (3 : ZMod n.fermatNumber) ^ (2 ^ (2 ^ n - 1)) ≠ -1

/-- Modular-squaring step with explicit target exponent `k' = k + 1`, avoiding nested `Nat.succ` unification. -/
lemma sq_mod_step {d k k' a b : ℕ} (hk : k + 1 = k') (h : 2 ^ (2 ^ k) % d = a)
    (hb : (a * a) % d = b) : 2 ^ (2 ^ k') % d = b := by
  subst hk
  rw [pow_succ, pow_mul, sq, Nat.mul_mod, h, hb]

/-- Base step: `2 ^ (2 ^ 0) % d = 2 % d`. -/
lemma sq_mod_zero (d : ℕ) : 2 ^ (2 ^ 0) % d = 2 % d := by simp

/-- A proper divisor `d` of `F_n` verified by `2 ^ (2 ^ n) % d = d - 1` proves `F_n` composite. -/
lemma not_prime_fermat_of_mod {n d : ℕ} (hd1 : 1 < d) (hlt : d < n.fermatNumber)
    (hmod : 2 ^ (2 ^ n) % d = d - 1) : ¬ Prime n.fermatNumber := by
  have hdvd : d ∣ n.fermatNumber := by
    unfold Nat.fermatNumber
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hmod, Nat.mod_eq_of_lt hd1]
    have hsum : d - 1 + 1 = d := by omega
    rw [hsum, Nat.mod_self]
  intro hp
  have hp' : Nat.Prime n.fermatNumber := Nat.prime_iff.mpr hp
  rcases hp'.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega

lemma pow_lt_fermatNumber {n d : ℕ} (h : d ≤ 2 ^ (2 ^ n)) : d < n.fermatNumber := by
  unfold Nat.fermatNumber
  omega

/-- Convenience bound: `d < 2 ^ k` and `k ≤ 2 ^ n` imply `d < F_n`. -/
lemma lt_fermat_of_lt_two_pow {n k d : ℕ} (hd : d < 2 ^ k) (hk : k ≤ 2 ^ n) :
    d < n.fermatNumber :=
  pow_lt_fermatNumber ((hd.le).trans (Nat.pow_le_pow_right (by norm_num) hk))

/-- Every prime divisor of a Fermat number `F_n` is odd. -/
lemma ne_two_of_dvd_fermat {n p : ℕ} (hdvd : p ∣ n.fermatNumber) : p ≠ 2 := by
  rintro rfl
  have h2 : 2 ∣ 2 ^ (2 ^ n) := dvd_pow_self 2 (pow_ne_zero n (by norm_num))
  have h1 : 2 ∣ 1 := (Nat.dvd_add_right h2).mp (by simpa [Nat.fermatNumber] using hdvd)
  omega

/-- For any prime `p ∣ F_n`, `orderOf (2 : ZMod p) = 2 ^ (n + 1)`. -/
lemma orderOf_two_eq_of_dvd_fermat {n p : ℕ} (hp : p.Prime) (hdvd : p ∣ n.fermatNumber) :
    orderOf (2 : ZMod p) = 2 ^ (n + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hneg : (2 : ZMod p) ^ (2 ^ n) = -1 := by
    have h0 : ((n.fermatNumber : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    unfold Nat.fermatNumber at h0
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hpow : (2 : ZMod p) ^ (2 ^ (n + 1)) = 1 := by
    rw [pow_succ, pow_mul, hneg]
    norm_num
  have hne_one : (2 : ZMod p) ^ (2 ^ n) ≠ 1 := by
    rw [hneg]
    intro h
    have hp2 : p ≠ 2 := ne_two_of_dvd_fermat hdvd
    have h2 : (2 : ZMod p) = 0 := by
      calc (2 : ZMod p) = 1 - (-1) := by norm_num
        _ = 1 - 1 := by rw [h]
        _ = 0 := sub_self 1
    have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd2)
  have hd : orderOf (2 : ZMod p) ∣ 2 ^ (n + 1) := orderOf_dvd_of_pow_eq_one hpow
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  by_cases hkn : k ≤ n
  · have hsub : orderOf (2 : ZMod p) ∣ 2 ^ n := by
      rw [hk_eq]
      exact Nat.pow_dvd_pow 2 hkn
    exact absurd (orderOf_dvd_iff_pow_eq_one.mp hsub) hne_one
  · have : k = n + 1 := by omega
    rw [hk_eq, this]

/-- Euler–Lucas theorem (1747/1878): for `n ≥ 2` and any prime `p ∣ F_n`, `2 ^ (n + 2) ∣ p - 1`. -/
theorem euler_lucas_dvd_sub_one {n p : ℕ} (hn : 2 ≤ n) (hp : p.Prime)
    (hdvd : p ∣ n.fermatNumber) : 2 ^ (n + 2) ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := ne_two_of_dvd_fermat hdvd
  have hord : orderOf (2 : ZMod p) = 2 ^ (n + 1) := orderOf_two_eq_of_dvd_fermat hp hdvd
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd2)
  have hflt : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne0
  have hd1 : 2 ^ (n + 1) ∣ p - 1 := hord ▸ orderOf_dvd_of_pow_eq_one hflt
  have h8 : 8 ∣ p - 1 := dvd_trans (Nat.pow_dvd_pow 2 (show 3 ≤ n + 1 by omega)) hd1
  have hmod8 : p % 8 = 1 := by
    have hp1 : 1 ≤ p := hp.one_le
    omega
  have hsq2 : IsSquare (2 : ZMod p) := (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inl hmod8)
  obtain ⟨r, hr⟩ := hsq2
  have hhalf_even : 2 * ((p - 1) / 2) = p - 1 := by omega
  have hr_ne0 : r ≠ 0 := by
    intro hr0
    rw [hr0, zero_mul] at hr
    exact h2ne0 hr
  have heuler : (2 : ZMod p) ^ ((p - 1) / 2) = 1 := by
    rw [hr, ← sq, ← pow_mul, hhalf_even]
    exact ZMod.pow_card_sub_one_eq_one hr_ne0
  have hd_half : 2 ^ (n + 1) ∣ (p - 1) / 2 := hord ▸ orderOf_dvd_of_pow_eq_one heuler
  obtain ⟨k, hk⟩ := hd_half
  refine ⟨k, ?_⟩
  rw [← hhalf_even, hk]
  ring

/-- Converse of Pépin's test: for `n ≥ 2`, if `F_n` is prime then `3 ^ (2 ^ (2 ^ n - 1)) = -1`
in `ZMod F_n`. -/
theorem pepin_converse {n : ℕ} (hn : 2 ≤ n) (hp : Nat.Prime n.fermatNumber) :
    (3 : ZMod n.fermatNumber) ^ (2 ^ (2 ^ n - 1)) = -1 := by
  have : Fact n.fermatNumber.Prime := ⟨hp⟩
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hdiv : n.fermatNumber / 2 = 2 ^ (2 ^ n - 1) := by
    unfold Nat.fermatNumber
    have hpow : 2 ^ (2 ^ n) = 2 * 2 ^ (2 ^ n - 1) := by
      conv_lhs => rw [show 2 ^ n = (2 ^ n - 1) + 1 by omega, pow_succ, mul_comm]
    rw [hpow]
    omega
  have hmod4 : n.fermatNumber % 4 = 1 := by
    unfold Nat.fermatNumber
    have h4 : 4 ∣ 2 ^ (2 ^ n) := by
      have : 2 ≤ 2 ^ n := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact Nat.pow_dvd_pow 2 this
    omega
  have hmod3 : n.fermatNumber % 3 = 2 := by
    unfold Nat.fermatNumber
    have heven : Even (2 ^ n) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact ⟨2 ^ m, by ring⟩
    obtain ⟨k, hk⟩ := heven
    rw [hk, show k + k = 2 * k by omega, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num]
    have h4mod : 4 ^ k % 3 = 1 := by
      rw [Nat.pow_mod]
      norm_num
    omega
  have hleg : legendreSym n.fermatNumber 3 = -1 := by
    have hne2 : n.fermatNumber ≠ 2 := by omega
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hqr := legendreSym.quadratic_reciprocity_one_mod_four (p := n.fermatNumber) (q := 3)
      hmod4 (by norm_num)
    change legendreSym n.fermatNumber ((3 : ℕ) : ℤ) = -1
    rw [← hqr, legendreSym.mod]
    have hmod_int : (n.fermatNumber : ℤ) % ((3 : ℕ) : ℤ) = 2 := by omega
    rw [hmod_int]
    rw [legendreSym.eq_neg_one_iff (p := 3) (a := 2), Int.cast_ofNat,
      ZMod.exists_sq_eq_two_iff (p := 3) (by norm_num)]
    omega
  have heuler := legendreSym.eq_pow n.fermatNumber (3 : ℤ)
  rw [hleg, hdiv] at heuler
  simpa using heuler.symm

/-- `F_5` through `F_19` (all 15 cases of `R1.H1`) plus `F_23` are composite, verified by their
known prime factors via repeated modular squaring. -/
theorem not_prime_fermat_five_to_nineteen :
    ∀ n : ℕ, 5 ≤ n → n ≤ 19 → ¬ Prime n.fermatNumber := by
  intro n h5 h19
  interval_cases n
  · refine not_prime_fermat_of_mod (d := 641) (by norm_num)
      (lt_fermat_of_lt_two_pow (k := 10) (by norm_num) (by norm_num)) ?_
    have h0 : 2 ^ (2 ^ 0) % 641 = 2 := sq_mod_zero 641
    have h1 : 2 ^ (2 ^ 1) % 641 = 4 := sq_mod_step (k := 0) (k' := 1) (by rfl) h0 (by norm_num)
    have h2 : 2 ^ (2 ^ 2) % 641 = 16 := sq_mod_step (k := 1) (k' := 2) (by rfl) h1 (by norm_num)
    have h3 : 2 ^ (2 ^ 3) % 641 = 256 := sq_mod_step (k := 2) (k' := 3) (by rfl) h2 (by norm_num)
    have h4 : 2 ^ (2 ^ 4) % 641 = 154 := sq_mod_step (k := 3) (k' := 4) (by rfl) h3 (by norm_num)
    have h5 : 2 ^ (2 ^ 5) % 641 = 640 := sq_mod_step (k := 4) (k' := 5) (by rfl) h4 (by norm_num)
    exact h5
  · refine not_prime_fermat_of_mod (d := 274177) (by norm_num)
      (lt_fermat_of_lt_two_pow (k := 19) (by norm_num) (by norm_num)) ?_
    have h0 : 2 ^ (2 ^ 0) % 274177 = 2 := sq_mod_zero 274177
    have h1 : 2 ^ (2 ^ 1) % 274177 = 4 := sq_mod_step (k := 0) (k' := 1) (by rfl) h0 (by norm_num)
    have h2 : 2 ^ (2 ^ 2) % 274177 = 16 := sq_mod_step (k := 1) (k' := 2) (by rfl) h1 (by norm_num)
    have h3 : 2 ^ (2 ^ 3) % 274177 = 256 := sq_mod_step (k := 2) (k' := 3) (by rfl) h2 (by norm_num)
    have h4 : 2 ^ (2 ^ 4) % 274177 = 65536 := sq_mod_step (k := 3) (k' := 4) (by rfl) h3 (by norm_num)
    have h5 : 2 ^ (2 ^ 5) % 274177 = 258768 := sq_mod_step (k := 4) (k' := 5) (by rfl) h4 (by norm_num)
    have h6 : 2 ^ (2 ^ 6) % 274177 = 274176 := sq_mod_step (k := 5) (k' := 6) (by rfl) h5 (by norm_num)
    exact h6
  · refine not_prime_fermat_of_mod (d := 59649589127497217) (by norm_num)
      (lt_fermat_of_lt_two_pow (k := 56) (by norm_num) (by norm_num)) ?_
    have h0 : 2 ^ (2 ^ 0) % 59649589127497217 = 2 := sq_mod_zero 59649589127497217
    have h1 : 2 ^ (2 ^ 1) % 59649589127497217 = 4 := sq_mod_step (k := 0) (k' := 1) (by rfl) h0 (by norm_num)
    have h2 : 2 ^ (2 ^ 2) % 59649589127497217 = 16 := sq_mod_step (k := 1) (k' := 2) (by rfl) h1 (by norm_num)
    have h3 : 2 ^ (2 ^ 3) % 59649589127497217 = 256 := sq_mod_step (k := 2) (k' := 3) (by rfl) h2 (by norm_num)
    have h4 : 2 ^ (2 ^ 4) % 59649589127497217 = 65536 := sq_mod_step (k := 3) (k' := 4) (by rfl) h3 (by norm_num)
    have h5 : 2 ^ (2 ^ 5) % 59649589127497217 = 4294967296 := sq_mod_step (k := 4) (k' := 5) (by rfl) h4 (by norm_num)
    have h6 : 2 ^ (2 ^ 6) % 59649589127497217 = 15021033312911563 := sq_mod_step (k := 5) (k' := 6) (by rfl) h5 (by norm_num)
    have h7 : 2 ^ (2 ^ 7) % 59649589127497217 = 59649589127497216 := sq_mod_step (k := 6) (k' := 7) (by rfl) h6 (by norm_num)
    exact h7
  · refine not_prime_fermat_of_mod (d := 1238926361552897) (by norm_num)
      (lt_fermat_of_lt_two_pow (k := 51) (by norm_num) (by norm_num)) ?_
    have h0 : 2 ^ (2 ^ 0) % 1238926361552897 = 2 := sq_mod_zero 1238926361552897
    have h1 : 2 ^ (2 ^ 1) % 1238926361552897 = 4 := sq_mod_step (k := 0) (k' := 1) (by rfl) h0 (by norm_num)
    have h2 : 2 ^ (2 ^ 2) % 1238926361552897 = 16 := sq_mod_step (k := 1) (k' := 2) (by rfl) h1 (by norm_num)
    have h3 : 2 ^ (2 ^ 3) % 1238926361552897 = 256 := sq_mod_step (k := 2) (k' := 3) (by rfl) h2 (by norm_num)
    have h4 : 2 ^ (2 ^ 4) % 1238926361552897 = 65536 := sq_mod_step (k := 3) (k' := 4) (by rfl) h3 (by norm_num)
    have h5 : 2 ^ (2 ^ 5) % 1238926361552897 = 4294967296 := sq_mod_step (k := 4) (k' := 5) (by rfl) h4 (by norm_num)
    have h6 : 2 ^ (2 ^ 6) % 1238926361552897 = 369476548468183 := sq_mod_step (k := 5) (k' := 6) (by rfl) h5 (by norm_num)
    have h7 : 2 ^ (2 ^ 7) % 1238926361552897 = 536649842807837 := sq_mod_step (k := 6) (k' := 7) (by rfl) h6 (by norm_num)
    have h8 : 2 ^ (2 ^ 8) % 1238926361552897 = 1238926361552896 := sq_mod_step (k := 7) (k' := 8) (by rfl) h7 (by norm_num)
    exact h8
  · refine not_prime_fermat_of_mod (d := 2424833) (by norm_num)
      (lt_fermat_of_lt_two_pow (k := 22) (by norm_num) (by norm_num)) ?_
    have h0 : 2 ^ (2 ^ 0) % 2424833 = 2 := sq_mod_zero 2424833
    have h1 : 2 ^ (2 ^ 1) % 2424833 = 4 := sq_mod_step (k := 0) (k' := 1) (by rfl) h0 (by norm_num)
    have h2 : 2 ^ (2 ^ 2) % 2424833 = 16 := sq_mod_step (k := 1) (k' := 2) (by rfl) h1 (by norm_num)
    have h3 : 2 ^ (2 ^ 3) % 2424833 = 256 := sq_mod_step (k := 2) (k' := 3) (by rfl) h2 (by norm_num)
    have h4 : 2 ^ (2 ^ 4) % 2424833 = 65536 := sq_mod_step (k := 3) (k' := 4) (by rfl) h3 (by norm_num)
    have h5 : 2 ^ (2 ^ 5) % 2424833 = 588053 := sq_mod_step (k := 4) (k' := 5) (by rfl) h4 (by norm_num)
    have h6 : 2 ^ (2 ^ 6) % 2424833 = 896679 := sq_mod_step (k := 5) (k' := 6) (by rfl) h5 (by norm_num)
    have h7 : 2 ^ (2 ^ 7) % 2424833 = 2253235 := sq_mod_step (k := 6) (k' := 7) (by rfl) h6 (by norm_num)
    have h8 : 2 ^ (2 ^ 8) % 2424833 = 1126485 := sq_mod_step (k := 7) (k' := 8) (by rfl) h7 (by norm_num)
    have h9 : 2 ^ (2 ^ 9) % 2424833 = 2424832 := sq_mod_step (k := 8) (k' := 9) (by rfl) h8 (by norm_num)
    exact h9
  · refine not_prime_fermat_of_mod (d := 45592577) (by norm_num)
      (lt_fermat_of_lt_two_pow (k := 26) (by norm_num) (by norm_num)) ?_
    have h0 : 2 ^ (2 ^ 0) % 45592577 = 2 := sq_mod_zero 45592577
    have h1 : 2 ^ (2 ^ 1) % 45592577 = 4 := sq_mod_step (k := 0) (k' := 1) (by rfl) h0 (by norm_num)
    have h2 : 2 ^ (2 ^ 2) % 45592577 = 16 := sq_mod_step (k := 1) (k' := 2) (by rfl) h1 (by norm_num)
    have h3 : 2 ^ (2 ^ 3) % 45592577 = 256 := sq_mod_step (k := 2) (k' := 3) (by rfl) h2 (by norm_num)
    have h4 : 2 ^ (2 ^ 4) % 45592577 = 65536 := sq_mod_step (k := 3) (k' := 4) (by rfl) h3 (by norm_num)
    have h5 : 2 ^ (2 ^ 5) % 45592577 = 9265058 := sq_mod_step (k := 4) (k' := 5) (by rfl) h4 (by norm_num)
    have h6 : 2 ^ (2 ^ 6) % 45592577 = 6100957 := sq_mod_step (k := 5) (k' := 6) (by rfl) h5 (by norm_num)
    have h7 : 2 ^ (2 ^ 7) % 45592577 = 33230780 := sq_mod_step (k := 6) (k' := 7) (by rfl) h6 (by norm_num)
    have h8 : 2 ^ (2 ^ 8) % 45592577 = 16960999 := sq_mod_step (k := 7) (k' := 8) (by rfl) h7 (by norm_num)
    have h9 : 2 ^ (2 ^ 9) % 45592577 = 3981101 := sq_mod_step (k := 8) (k' := 9) (by rfl) h8 (by norm_num)
    have h10 : 2 ^ (2 ^ 10) % 45592577 = 45592576 := sq_mod_step (k := 9) (k' := 10) (by rfl) h9 (by norm_num)
    exact h10
  · refine not_prime_fermat_of_mod (d := 319489) (by norm_num)
      (lt_fermat_of_lt_two_pow (k := 19) (by norm_num) (by norm_num)) ?_
    have h0 : 2 ^ (2 ^ 0) % 319489 = 2 := sq_mod_zero 319489
    have h1 : 2 ^ (2 ^ 1) % 319489 = 4 := sq_mod_step (k := 0) (k' := 1) (by rfl) h0 (by norm_num)
    have h2 : 2 ^ (2 ^ 2) % 319489 = 16 := sq_mod_step (k := 1) (k' := 2) (by rfl) h1 (by norm_num)
    have h3 : 2 ^ (2 ^ 3) % 319489 = 256 := sq_mod_step (k := 2) (k' := 3) (by rfl) h2 (by norm_num)
    have h4 : 2 ^ (2 ^ 4) % 319489 = 65536 := sq_mod_step (k := 3) (k' := 4) (by rfl) h3 (by norm_num)
    have h5 : 2 ^ (2 ^ 5) % 319489 = 76669 := sq_mod_step (k := 4) (k' := 5) (by rfl) h4 (by norm_num)
    have h6 : 2 ^ (2 ^ 6) % 319489 = 176939 := sq_mod_step (k := 5) (k' := 6) (by rfl) h5 (by norm_num)
    have h7 : 2 ^ (2 ^ 7) % 319489 = 43633 := sq_mod_step (k := 6) (k' := 7) (by rfl) h6 (by norm_num)
    have h8 : 2 ^ (2 ^ 8) % 319489 = 3738 := sq_mod_step (k := 7) (k' := 8) (by rfl) h7 (by norm_num)
    have h9 : 2 ^ (2 ^ 9) % 319489 = 234617 := sq_mod_step (k := 8) (k' := 9) (by rfl) h8 (by norm_num)
    have h10 : 2 ^ (2 ^ 10) % 319489 = 57390 := sq_mod_step (k := 9) (k' := 10) (by rfl) h9 (by norm_num)
    have h11 : 2 ^ (2 ^ 11) % 319489 = 319488 := sq_mod_step (k := 10) (k' := 11) (by rfl) h10 (by norm_num)
    exact h11
  · refine not_prime_fermat_of_mod (d := 114689) (by norm_num)
      (lt_fermat_of_lt_two_pow (k := 17) (by norm_num) (by norm_num)) ?_
    have h0 : 2 ^ (2 ^ 0) % 114689 = 2 := sq_mod_zero 114689
    have h1 : 2 ^ (2 ^ 1) % 114689 = 4 := sq_mod_step (k := 0) (k' := 1) (by rfl) h0 (by norm_num)
    have h2 : 2 ^ (2 ^ 2) % 114689 = 16 := sq_mod_step (k := 1) (k' := 2) (by rfl) h1 (by norm_num)
    have h3 : 2 ^ (2 ^ 3) % 114689 = 256 := sq_mod_step (k := 2) (k' := 3) (by rfl) h2 (by norm_num)
    have h4 : 2 ^ (2 ^ 4) % 114689 = 65536 := sq_mod_step (k := 3) (k' := 4) (by rfl) h3 (by norm_num)
    have h5 : 2 ^ (2 ^ 5) % 114689 = 93624 := sq_mod_step (k := 4) (k' := 5) (by rfl) h4 (by norm_num)
    have h6 : 2 ^ (2 ^ 6) % 114689 = 2484 := sq_mod_step (k := 5) (k' := 6) (by rfl) h5 (by norm_num)
    have h7 : 2 ^ (2 ^ 7) % 114689 = 91739 := sq_mod_step (k := 6) (k' := 7) (by rfl) h6 (by norm_num)
    have h8 : 2 ^ (2 ^ 8) % 114689 = 50612 := sq_mod_step (k := 7) (k' := 8) (by rfl) h7 (by norm_num)
    have h9 : 2 ^ (2 ^ 9) % 114689 = 110418 := sq_mod_step (k := 8) (k' := 9) (by rfl) h8 (by norm_num)
    have h10 : 2 ^ (2 ^ 10) % 114689 = 5890 := sq_mod_step (k := 9) (k' := 10) (by rfl) h9 (by norm_num)
    have h11 : 2 ^ (2 ^ 11) % 114689 = 56022 := sq_mod_step (k := 10) (k' := 11) (by rfl) h10 (by norm_num)
    have h12 : 2 ^ (2 ^ 12) % 114689 = 114688 := sq_mod_step (k := 11) (k' := 12) (by rfl) h11 (by norm_num)
    exact h12
  · refine not_prime_fermat_of_mod (d := 2710954639361) (by norm_num)
      (lt_fermat_of_lt_two_pow (k := 42) (by norm_num) (by norm_num)) ?_
    have h0 : 2 ^ (2 ^ 0) % 2710954639361 = 2 := sq_mod_zero 2710954639361
    have h1 : 2 ^ (2 ^ 1) % 2710954639361 = 4 := sq_mod_step (k := 0) (k' := 1) (by rfl) h0 (by norm_num)
    have h2 : 2 ^ (2 ^ 2) % 2710954639361 = 16 := sq_mod_step (k := 1) (k' := 2) (by rfl) h1 (by norm_num)
    have h3 : 2 ^ (2 ^ 3) % 2710954639361 = 256 := sq_mod_step (k := 2) (k' := 3) (by rfl) h2 (by norm_num)
    have h4 : 2 ^ (2 ^ 4) % 2710954639361 = 65536 := sq_mod_step (k := 3) (k' := 4) (by rfl) h3 (by norm_num)
    have h5 : 2 ^ (2 ^ 5) % 2710954639361 = 4294967296 := sq_mod_step (k := 4) (k' := 5) (by rfl) h4 (by norm_num)
    have h6 : 2 ^ (2 ^ 6) % 2710954639361 = 1722039479257 := sq_mod_step (k := 5) (k' := 6) (by rfl) h5 (by norm_num)
    have h7 : 2 ^ (2 ^ 7) % 2710954639361 = 116939979071 := sq_mod_step (k := 6) (k' := 7) (by rfl) h6 (by norm_num)
    have h8 : 2 ^ (2 ^ 8) % 2710954639361 = 2648737067683 := sq_mod_step (k := 7) (k' := 8) (by rfl) h7 (by norm_num)
    have h9 : 2 ^ (2 ^ 9) % 2710954639361 = 1574622026290 := sq_mod_step (k := 8) (k' := 9) (by rfl) h8 (by norm_num)
    have h10 : 2 ^ (2 ^ 10) % 2710954639361 = 917487127022 := sq_mod_step (k := 9) (k' := 10) (by rfl) h9 (by norm_num)
    have h11 : 2 ^ (2 ^ 11) % 2710954639361 = 1439319910768 := sq_mod_step (k := 10) (k' := 11) (by rfl) h10 (by norm_num)
    have h12 : 2 ^ (2 ^ 12) % 2710954639361 = 2080789819822 := sq_mod_step (k := 11) (k' := 12) (by rfl) h11 (by norm_num)
    have h13 : 2 ^ (2 ^ 13) % 2710954639361 = 2710954639360 := sq_mod_step (k := 12) (k' := 13) (by rfl) h12 (by norm_num)
    exact h13
  · refine not_prime_fermat_of_mod (d := 116928085873074369829035993834596371340386703423373313) (by norm_num)
      (lt_fermat_of_lt_two_pow (k := 177) (by norm_num) (by norm_num)) ?_
    have h0 : 2 ^ (2 ^ 0) % 116928085873074369829035993834596371340386703423373313 = 2 := sq_mod_zero 116928085873074369829035993834596371340386703423373313
    have h1 : 2 ^ (2 ^ 1) % 116928085873074369829035993834596371340386703423373313 = 4 := sq_mod_step (k := 0) (k' := 1) (by rfl) h0 (by norm_num)
    have h2 : 2 ^ (2 ^ 2) % 116928085873074369829035993834596371340386703423373313 = 16 := sq_mod_step (k := 1) (k' := 2) (by rfl) h1 (by norm_num)
    have h3 : 2 ^ (2 ^ 3) % 116928085873074369829035993834596371340386703423373313 = 256 := sq_mod_step (k := 2) (k' := 3) (by rfl) h2 (by norm_num)
    have h4 : 2 ^ (2 ^ 4) % 116928085873074369829035993834596371340386703423373313 = 65536 := sq_mod_step (k := 3) (k' := 4) (by rfl) h3 (by norm_num)
    have h5 : 2 ^ (2 ^ 5) % 116928085873074369829035993834596371340386703423373313 = 4294967296 := sq_mod_step (k := 4) (k' := 5) (by rfl) h4 (by norm_num)
    have h6 : 2 ^ (2 ^ 6) % 116928085873074369829035993834596371340386703423373313 = 18446744073709551616 := sq_mod_step (k := 5) (k' := 6) (by rfl) h5 (by norm_num)
    have h7 : 2 ^ (2 ^ 7) % 116928085873074369829035993834596371340386703423373313 = 340282366920938463463374607431768211456 := sq_mod_step (k := 6) (k' := 7) (by rfl) h6 (by norm_num)
    have h8 : 2 ^ (2 ^ 8) % 116928085873074369829035993834596371340386703423373313 = 11295577363763903693626888242181636639868259670980699 := sq_mod_step (k := 7) (k' := 8) (by rfl) h7 (by norm_num)
    have h9 : 2 ^ (2 ^ 9) % 116928085873074369829035993834596371340386703423373313 = 109992667847212910987742586147557713891896004409886015 := sq_mod_step (k := 8) (k' := 9) (by rfl) h8 (by norm_num)
    have h10 : 2 ^ (2 ^ 10) % 116928085873074369829035993834596371340386703423373313 = 89689343057684794358093183751195727418065184207729366 := sq_mod_step (k := 9) (k' := 10) (by rfl) h9 (by norm_num)
    have h11 : 2 ^ (2 ^ 11) % 116928085873074369829035993834596371340386703423373313 = 102872651152429784732630177296980776505204272970139420 := sq_mod_step (k := 10) (k' := 11) (by rfl) h10 (by norm_num)
    have h12 : 2 ^ (2 ^ 12) % 116928085873074369829035993834596371340386703423373313 = 46744125045331729117465492781367904256885611752548402 := sq_mod_step (k := 11) (k' := 12) (by rfl) h11 (by norm_num)
    have h13 : 2 ^ (2 ^ 13) % 116928085873074369829035993834596371340386703423373313 = 110368512741316026692361818609351780287551649506683555 := sq_mod_step (k := 12) (k' := 13) (by rfl) h12 (by norm_num)
    have h14 : 2 ^ (2 ^ 14) % 116928085873074369829035993834596371340386703423373313 = 116928085873074369829035993834596371340386703423373312 := sq_mod_step (k := 13) (k' := 14) (by rfl) h13 (by norm_num)
    exact h14
  · refine not_prime_fermat_of_mod (d := 1214251009) (by norm_num)
      (lt_fermat_of_lt_two_pow (k := 31) (by norm_num) (by norm_num)) ?_
    have h0 : 2 ^ (2 ^ 0) % 1214251009 = 2 := sq_mod_zero 1214251009
    have h1 : 2 ^ (2 ^ 1) % 1214251009 = 4 := sq_mod_step (k := 0) (k' := 1) (by rfl) h0 (by norm_num)
    have h2 : 2 ^ (2 ^ 2) % 1214251009 = 16 := sq_mod_step (k := 1) (k' := 2) (by rfl) h1 (by norm_num)
    have h3 : 2 ^ (2 ^ 3) % 1214251009 = 256 := sq_mod_step (k := 2) (k' := 3) (by rfl) h2 (by norm_num)
    have h4 : 2 ^ (2 ^ 4) % 1214251009 = 65536 := sq_mod_step (k := 3) (k' := 4) (by rfl) h3 (by norm_num)
    have h5 : 2 ^ (2 ^ 5) % 1214251009 = 652214269 := sq_mod_step (k := 4) (k' := 5) (by rfl) h4 (by norm_num)
    have h6 : 2 ^ (2 ^ 6) % 1214251009 = 201225188 := sq_mod_step (k := 5) (k' := 6) (by rfl) h5 (by norm_num)
    have h7 : 2 ^ (2 ^ 7) % 1214251009 = 101305731 := sq_mod_step (k := 6) (k' := 7) (by rfl) h6 (by norm_num)
    have h8 : 2 ^ (2 ^ 8) % 1214251009 = 391125352 := sq_mod_step (k := 7) (k' := 8) (by rfl) h7 (by norm_num)
    have h9 : 2 ^ (2 ^ 9) % 1214251009 = 511906844 := sq_mod_step (k := 8) (k' := 9) (by rfl) h8 (by norm_num)
    have h10 : 2 ^ (2 ^ 10) % 1214251009 = 499081137 := sq_mod_step (k := 9) (k' := 10) (by rfl) h9 (by norm_num)
    have h11 : 2 ^ (2 ^ 11) % 1214251009 = 480822969 := sq_mod_step (k := 10) (k' := 11) (by rfl) h10 (by norm_num)
    have h12 : 2 ^ (2 ^ 12) % 1214251009 = 685339716 := sq_mod_step (k := 11) (k' := 12) (by rfl) h11 (by norm_num)
    have h13 : 2 ^ (2 ^ 13) % 1214251009 = 424107494 := sq_mod_step (k := 12) (k' := 13) (by rfl) h12 (by norm_num)
    have h14 : 2 ^ (2 ^ 14) % 1214251009 = 579903821 := sq_mod_step (k := 13) (k' := 14) (by rfl) h13 (by norm_num)
    have h15 : 2 ^ (2 ^ 15) % 1214251009 = 1214251008 := sq_mod_step (k := 14) (k' := 15) (by rfl) h14 (by norm_num)
    exact h15
  · refine not_prime_fermat_of_mod (d := 825753601) (by norm_num)
      (lt_fermat_of_lt_two_pow (k := 30) (by norm_num) (by norm_num)) ?_
    have h0 : 2 ^ (2 ^ 0) % 825753601 = 2 := sq_mod_zero 825753601
    have h1 : 2 ^ (2 ^ 1) % 825753601 = 4 := sq_mod_step (k := 0) (k' := 1) (by rfl) h0 (by norm_num)
    have h2 : 2 ^ (2 ^ 2) % 825753601 = 16 := sq_mod_step (k := 1) (k' := 2) (by rfl) h1 (by norm_num)
    have h3 : 2 ^ (2 ^ 3) % 825753601 = 256 := sq_mod_step (k := 2) (k' := 3) (by rfl) h2 (by norm_num)
    have h4 : 2 ^ (2 ^ 4) % 825753601 = 65536 := sq_mod_step (k := 3) (k' := 4) (by rfl) h3 (by norm_num)
    have h5 : 2 ^ (2 ^ 5) % 825753601 = 166199291 := sq_mod_step (k := 4) (k' := 5) (by rfl) h4 (by norm_num)
    have h6 : 2 ^ (2 ^ 6) % 825753601 = 719950978 := sq_mod_step (k := 5) (k' := 6) (by rfl) h5 (by norm_num)
    have h7 : 2 ^ (2 ^ 7) % 825753601 = 113806991 := sq_mod_step (k := 6) (k' := 7) (by rfl) h6 (by norm_num)
    have h8 : 2 ^ (2 ^ 8) % 825753601 = 90414577 := sq_mod_step (k := 7) (k' := 8) (by rfl) h7 (by norm_num)
    have h9 : 2 ^ (2 ^ 9) % 825753601 = 234909129 := sq_mod_step (k := 8) (k' := 9) (by rfl) h8 (by norm_num)
    have h10 : 2 ^ (2 ^ 10) % 825753601 = 726734450 := sq_mod_step (k := 9) (k' := 10) (by rfl) h9 (by norm_num)
    have h11 : 2 ^ (2 ^ 11) % 825753601 = 444887051 := sq_mod_step (k := 10) (k' := 11) (by rfl) h10 (by norm_num)
    have h12 : 2 ^ (2 ^ 12) % 825753601 = 582500677 := sq_mod_step (k := 11) (k' := 12) (by rfl) h11 (by norm_num)
    have h13 : 2 ^ (2 ^ 13) % 825753601 = 547762015 := sq_mod_step (k := 12) (k' := 13) (by rfl) h12 (by norm_num)
    have h14 : 2 ^ (2 ^ 14) % 825753601 = 218604178 := sq_mod_step (k := 13) (k' := 14) (by rfl) h13 (by norm_num)
    have h15 : 2 ^ (2 ^ 15) % 825753601 = 498470358 := sq_mod_step (k := 14) (k' := 15) (by rfl) h14 (by norm_num)
    have h16 : 2 ^ (2 ^ 16) % 825753601 = 825753600 := sq_mod_step (k := 15) (k' := 16) (by rfl) h15 (by norm_num)
    exact h16
  · refine not_prime_fermat_of_mod (d := 31065037602817) (by norm_num)
      (lt_fermat_of_lt_two_pow (k := 45) (by norm_num) (by norm_num)) ?_
    have h0 : 2 ^ (2 ^ 0) % 31065037602817 = 2 := sq_mod_zero 31065037602817
    have h1 : 2 ^ (2 ^ 1) % 31065037602817 = 4 := sq_mod_step (k := 0) (k' := 1) (by rfl) h0 (by norm_num)
    have h2 : 2 ^ (2 ^ 2) % 31065037602817 = 16 := sq_mod_step (k := 1) (k' := 2) (by rfl) h1 (by norm_num)
    have h3 : 2 ^ (2 ^ 3) % 31065037602817 = 256 := sq_mod_step (k := 2) (k' := 3) (by rfl) h2 (by norm_num)
    have h4 : 2 ^ (2 ^ 4) % 31065037602817 = 65536 := sq_mod_step (k := 3) (k' := 4) (by rfl) h3 (by norm_num)
    have h5 : 2 ^ (2 ^ 5) % 31065037602817 = 4294967296 := sq_mod_step (k := 4) (k' := 5) (by rfl) h4 (by norm_num)
    have h6 : 2 ^ (2 ^ 6) % 31065037602817 = 14094780788846 := sq_mod_step (k := 5) (k' := 6) (by rfl) h5 (by norm_num)
    have h7 : 2 ^ (2 ^ 7) % 31065037602817 = 23863838007525 := sq_mod_step (k := 6) (k' := 7) (by rfl) h6 (by norm_num)
    have h8 : 2 ^ (2 ^ 8) % 31065037602817 = 2948439122828 := sq_mod_step (k := 7) (k' := 8) (by rfl) h7 (by norm_num)
    have h9 : 2 ^ (2 ^ 9) % 31065037602817 = 12495367303868 := sq_mod_step (k := 8) (k' := 9) (by rfl) h8 (by norm_num)
    have h10 : 2 ^ (2 ^ 10) % 31065037602817 = 146254547590 := sq_mod_step (k := 9) (k' := 10) (by rfl) h9 (by norm_num)
    have h11 : 2 ^ (2 ^ 11) % 31065037602817 = 14756822583080 := sq_mod_step (k := 10) (k' := 11) (by rfl) h10 (by norm_num)
    have h12 : 2 ^ (2 ^ 12) % 31065037602817 = 10718684629945 := sq_mod_step (k := 11) (k' := 12) (by rfl) h11 (by norm_num)
    have h13 : 2 ^ (2 ^ 13) % 31065037602817 = 24345465612770 := sq_mod_step (k := 12) (k' := 13) (by rfl) h12 (by norm_num)
    have h14 : 2 ^ (2 ^ 14) % 31065037602817 = 28610940716071 := sq_mod_step (k := 13) (k' := 14) (by rfl) h13 (by norm_num)
    have h15 : 2 ^ (2 ^ 15) % 31065037602817 = 652724177539 := sq_mod_step (k := 14) (k' := 15) (by rfl) h14 (by norm_num)
    have h16 : 2 ^ (2 ^ 16) % 31065037602817 = 12660474327985 := sq_mod_step (k := 15) (k' := 16) (by rfl) h15 (by norm_num)
    have h17 : 2 ^ (2 ^ 17) % 31065037602817 = 31065037602816 := sq_mod_step (k := 16) (k' := 17) (by rfl) h16 (by norm_num)
    exact h17
  · refine not_prime_fermat_of_mod (d := 13631489) (by norm_num)
      (lt_fermat_of_lt_two_pow (k := 24) (by norm_num) (by norm_num)) ?_
    have h0 : 2 ^ (2 ^ 0) % 13631489 = 2 := sq_mod_zero 13631489
    have h1 : 2 ^ (2 ^ 1) % 13631489 = 4 := sq_mod_step (k := 0) (k' := 1) (by rfl) h0 (by norm_num)
    have h2 : 2 ^ (2 ^ 2) % 13631489 = 16 := sq_mod_step (k := 1) (k' := 2) (by rfl) h1 (by norm_num)
    have h3 : 2 ^ (2 ^ 3) % 13631489 = 256 := sq_mod_step (k := 2) (k' := 3) (by rfl) h2 (by norm_num)
    have h4 : 2 ^ (2 ^ 4) % 13631489 = 65536 := sq_mod_step (k := 3) (k' := 4) (by rfl) h3 (by norm_num)
    have h5 : 2 ^ (2 ^ 5) % 13631489 = 1048261 := sq_mod_step (k := 4) (k' := 5) (by rfl) h4 (by norm_num)
    have h6 : 2 ^ (2 ^ 6) % 13631489 = 3164342 := sq_mod_step (k := 5) (k' := 6) (by rfl) h5 (by norm_num)
    have h7 : 2 ^ (2 ^ 7) % 13631489 = 9153547 := sq_mod_step (k := 6) (k' := 7) (by rfl) h6 (by norm_num)
    have h8 : 2 ^ (2 ^ 8) % 13631489 = 3341897 := sq_mod_step (k := 7) (k' := 8) (by rfl) h7 (by norm_num)
    have h9 : 2 ^ (2 ^ 9) % 13631489 = 10252398 := sq_mod_step (k := 8) (k' := 9) (by rfl) h8 (by norm_num)
    have h10 : 2 ^ (2 ^ 10) % 13631489 = 2803299 := sq_mod_step (k := 9) (k' := 10) (by rfl) h9 (by norm_num)
    have h11 : 2 ^ (2 ^ 11) % 13631489 = 32346 := sq_mod_step (k := 10) (k' := 11) (by rfl) h10 (by norm_num)
    have h12 : 2 ^ (2 ^ 12) % 13631489 = 10270552 := sq_mod_step (k := 11) (k' := 12) (by rfl) h11 (by norm_num)
    have h13 : 2 ^ (2 ^ 13) % 13631489 = 580251 := sq_mod_step (k := 12) (k' := 13) (by rfl) h12 (by norm_num)
    have h14 : 2 ^ (2 ^ 14) % 13631489 = 7076190 := sq_mod_step (k := 13) (k' := 14) (by rfl) h13 (by norm_num)
    have h15 : 2 ^ (2 ^ 15) % 13631489 = 11792823 := sq_mod_step (k := 14) (k' := 15) (by rfl) h14 (by norm_num)
    have h16 : 2 ^ (2 ^ 16) % 13631489 = 1598622 := sq_mod_step (k := 15) (k' := 16) (by rfl) h15 (by norm_num)
    have h17 : 2 ^ (2 ^ 17) % 13631489 = 1635631 := sq_mod_step (k := 16) (k' := 17) (by rfl) h16 (by norm_num)
    have h18 : 2 ^ (2 ^ 18) % 13631489 = 13631488 := sq_mod_step (k := 17) (k' := 18) (by rfl) h17 (by norm_num)
    exact h18
  · refine not_prime_fermat_of_mod (d := 70525124609) (by norm_num)
      (lt_fermat_of_lt_two_pow (k := 37) (by norm_num) (by norm_num)) ?_
    have h0 : 2 ^ (2 ^ 0) % 70525124609 = 2 := sq_mod_zero 70525124609
    have h1 : 2 ^ (2 ^ 1) % 70525124609 = 4 := sq_mod_step (k := 0) (k' := 1) (by rfl) h0 (by norm_num)
    have h2 : 2 ^ (2 ^ 2) % 70525124609 = 16 := sq_mod_step (k := 1) (k' := 2) (by rfl) h1 (by norm_num)
    have h3 : 2 ^ (2 ^ 3) % 70525124609 = 256 := sq_mod_step (k := 2) (k' := 3) (by rfl) h2 (by norm_num)
    have h4 : 2 ^ (2 ^ 4) % 70525124609 = 65536 := sq_mod_step (k := 3) (k' := 4) (by rfl) h3 (by norm_num)
    have h5 : 2 ^ (2 ^ 5) % 70525124609 = 4294967296 := sq_mod_step (k := 4) (k' := 5) (by rfl) h4 (by norm_num)
    have h6 : 2 ^ (2 ^ 6) % 70525124609 = 17914453655 := sq_mod_step (k := 5) (k' := 6) (by rfl) h5 (by norm_num)
    have h7 : 2 ^ (2 ^ 7) % 70525124609 = 53638755428 := sq_mod_step (k := 6) (k' := 7) (by rfl) h6 (by norm_num)
    have h8 : 2 ^ (2 ^ 8) % 70525124609 = 9063827964 := sq_mod_step (k := 7) (k' := 8) (by rfl) h7 (by norm_num)
    have h9 : 2 ^ (2 ^ 9) % 70525124609 = 52464261589 := sq_mod_step (k := 8) (k' := 9) (by rfl) h8 (by norm_num)
    have h10 : 2 ^ (2 ^ 10) % 70525124609 = 22031873826 := sq_mod_step (k := 9) (k' := 10) (by rfl) h9 (by norm_num)
    have h11 : 2 ^ (2 ^ 11) % 70525124609 = 60560501547 := sq_mod_step (k := 10) (k' := 11) (by rfl) h10 (by norm_num)
    have h12 : 2 ^ (2 ^ 12) % 70525124609 = 62625610890 := sq_mod_step (k := 11) (k' := 12) (by rfl) h11 (by norm_num)
    have h13 : 2 ^ (2 ^ 13) % 70525124609 = 63745862117 := sq_mod_step (k := 12) (k' := 13) (by rfl) h12 (by norm_num)
    have h14 : 2 ^ (2 ^ 14) % 70525124609 = 53742094424 := sq_mod_step (k := 13) (k' := 14) (by rfl) h13 (by norm_num)
    have h15 : 2 ^ (2 ^ 15) % 70525124609 = 42002089058 := sq_mod_step (k := 14) (k' := 15) (by rfl) h14 (by norm_num)
    have h16 : 2 ^ (2 ^ 16) % 70525124609 = 45617700793 := sq_mod_step (k := 15) (k' := 16) (by rfl) h15 (by norm_num)
    have h17 : 2 ^ (2 ^ 17) % 70525124609 = 15503258458 := sq_mod_step (k := 16) (k' := 17) (by rfl) h16 (by norm_num)
    have h18 : 2 ^ (2 ^ 18) % 70525124609 = 58006288948 := sq_mod_step (k := 17) (k' := 18) (by rfl) h17 (by norm_num)
    have h19 : 2 ^ (2 ^ 19) % 70525124609 = 70525124608 := sq_mod_step (k := 18) (k' := 19) (by rfl) h18 (by norm_num)
    exact h19

/-- `F_23` is composite via `167772161 = 5 · 2^25 + 1 ∣ F_23`. -/
theorem not_prime_fermat_twenty_three : ¬ Prime (23 : ℕ).fermatNumber := by
  refine not_prime_fermat_of_mod (d := 167772161) (by norm_num)
    (lt_fermat_of_lt_two_pow (k := 28) (by norm_num) (by norm_num)) ?_
  have h0 : 2 ^ (2 ^ 0) % 167772161 = 2 := sq_mod_zero 167772161
  have h1 : 2 ^ (2 ^ 1) % 167772161 = 4 := sq_mod_step (k := 0) (k' := 1) (by rfl) h0 (by norm_num)
  have h2 : 2 ^ (2 ^ 2) % 167772161 = 16 := sq_mod_step (k := 1) (k' := 2) (by rfl) h1 (by norm_num)
  have h3 : 2 ^ (2 ^ 3) % 167772161 = 256 := sq_mod_step (k := 2) (k' := 3) (by rfl) h2 (by norm_num)
  have h4 : 2 ^ (2 ^ 4) % 167772161 = 65536 := sq_mod_step (k := 3) (k' := 4) (by rfl) h3 (by norm_num)
  have h5 : 2 ^ (2 ^ 5) % 167772161 = 100663271 := sq_mod_step (k := 4) (k' := 5) (by rfl) h4 (by norm_num)
  have h6 : 2 ^ (2 ^ 6) % 167772161 = 40265974 := sq_mod_step (k := 5) (k' := 6) (by rfl) h5 (by norm_num)
  have h7 : 2 ^ (2 ^ 7) % 167772161 = 8214125 := sq_mod_step (k := 6) (k' := 7) (by rfl) h6 (by norm_num)
  have h8 : 2 ^ (2 ^ 8) % 167772161 = 93931382 := sq_mod_step (k := 7) (k' := 8) (by rfl) h7 (by norm_num)
  have h9 : 2 ^ (2 ^ 9) % 167772161 = 131872124 := sq_mod_step (k := 8) (k' := 9) (by rfl) h8 (by norm_num)
  have h10 : 2 ^ (2 ^ 10) % 167772161 = 2027927 := sq_mod_step (k := 9) (k' := 10) (by rfl) h9 (by norm_num)
  have h11 : 2 ^ (2 ^ 11) % 167772161 = 56706897 := sq_mod_step (k := 10) (k' := 11) (by rfl) h10 (by norm_num)
  have h12 : 2 ^ (2 ^ 12) % 167772161 = 102469870 := sq_mod_step (k := 11) (k' := 12) (by rfl) h11 (by norm_num)
  have h13 : 2 ^ (2 ^ 13) % 167772161 = 42312541 := sq_mod_step (k := 12) (k' := 13) (by rfl) h12 (by norm_num)
  have h14 : 2 ^ (2 ^ 14) % 167772161 = 37665517 := sq_mod_step (k := 13) (k' := 14) (by rfl) h13 (by norm_num)
  have h15 : 2 ^ (2 ^ 15) % 167772161 = 46675951 := sq_mod_step (k := 14) (k' := 15) (by rfl) h14 (by norm_num)
  have h16 : 2 ^ (2 ^ 16) % 167772161 = 81947549 := sq_mod_step (k := 15) (k' := 16) (by rfl) h15 (by norm_num)
  have h17 : 2 ^ (2 ^ 17) % 167772161 = 101571374 := sq_mod_step (k := 16) (k' := 17) (by rfl) h16 (by norm_num)
  have h18 : 2 ^ (2 ^ 18) % 167772161 = 145321691 := sq_mod_step (k := 17) (k' := 18) (by rfl) h17 (by norm_num)
  have h19 : 2 ^ (2 ^ 19) % 167772161 = 128334446 := sq_mod_step (k := 18) (k' := 19) (by rfl) h18 (by norm_num)
  have h20 : 2 ^ (2 ^ 20) % 167772161 = 35921276 := sq_mod_step (k := 19) (k' := 20) (by rfl) h19 (by norm_num)
  have h21 : 2 ^ (2 ^ 21) % 167772161 = 30406922 := sq_mod_step (k := 20) (k' := 21) (by rfl) h20 (by norm_num)
  have h22 : 2 ^ (2 ^ 22) % 167772161 = 102522193 := sq_mod_step (k := 21) (k' := 22) (by rfl) h21 (by norm_num)
  have h23 : 2 ^ (2 ^ 23) % 167772161 = 167772160 := sq_mod_step (k := 22) (k' := 23) (by rfl) h22 (by norm_num)
  exact h23

theorem main : H1 → H2 → type_of% @Fermat.fermat_number_are_composite := by
  intro h1 h2 n hn
  by_cases h19 : n ≤ 19
  · exact not_prime_fermat_five_to_nineteen n (by omega) h19
  by_cases h23 : n = 23
  · subst h23; exact not_prime_fermat_twenty_three
  intro hp
  have hp' : Nat.Prime n.fermatNumber := Nat.prime_iff.mpr hp
  have hpepin : (3 : ZMod n.fermatNumber) ^ (2 ^ (2 ^ n - 1)) = -1 :=
    pepin_converse (by omega) hp'
  rcases Nat.even_or_odd n with heven | hodd
  · exact h1 n (by omega) heven hpepin
  · have h21 : 21 ≤ n := by obtain ⟨m, rfl⟩ := hodd; omega
    exact h2 n h21 hodd h23 hpepin

end OMA.R_Fermat_fermat_number_are_composite_R2
