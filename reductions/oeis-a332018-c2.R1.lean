import OMAStatements.S_oeis_a332018_c2

/-!
# Reduction of A332018 by stripping factors of 2 and 3

Proves unconditionally that `removeTwoThree n` is positive, strictly decreases every positive
integer divisible by `2` or `3`, and reduces `OMA.S_oeis_a332018_c2.main` by strong induction to:
* `H1`: no positive multiple of `2` or `3` is a periodic point of `a`.
* `H2`: every `n` with `1 <= n <= 50` is eventually periodic under `a`.
* `H3`: every `n > 50` coprime to `6` is eventually periodic under `a`.
* `H4`: only finitely many positive integers coprime to `6` are periodic points of `a`.
-/

namespace OMA.R_oeis_a332018_c2_R1

open OMA.S_oeis_a332018_c2

lemma removeTwoThree_pos {n : ℕ} (hn : 0 < n) : 0 < removeTwoThree n := by
  unfold removeTwoThree
  have h2 : 2 ^ padicValNat 2 n ∣ n := pow_padicValNat_dvd
  have h3 : 3 ^ padicValNat 3 n ∣ n := pow_padicValNat_dvd
  have hcop : Nat.Coprime (2 ^ padicValNat 2 n) (3 ^ padicValNat 3 n) :=
    (by decide : Nat.Coprime 2 3).pow _ _
  have hdvd : 2 ^ padicValNat 2 n * 3 ^ padicValNat 3 n ∣ n := hcop.mul_dvd_of_dvd_of_dvd h2 h3
  have hle : 2 ^ padicValNat 2 n * 3 ^ padicValNat 3 n ≤ n := Nat.le_of_dvd hn hdvd
  exact Nat.div_pos hle (by positivity)

lemma removeTwoThree_lt {n : ℕ} (hn : 0 < n) (h23 : n % 2 = 0 ∨ n % 3 = 0) :
    removeTwoThree n < n := by
  unfold removeTwoThree
  have hden_gt : 1 < 2 ^ padicValNat 2 n * 3 ^ padicValNat 3 n := by
    rcases h23 with h2 | h3
    · have hd2 : 2 ∣ n := Nat.dvd_of_mod_eq_zero h2
      have hv : 1 ≤ padicValNat 2 n := by
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        exact (padicValNat_dvd_iff_le (by omega : n ≠ 0)).mp (by simpa using hd2)
      have hp2 : 2 ≤ 2 ^ padicValNat 2 n := by
        calc 2 = 2 ^ 1 := by ring
          _ ≤ 2 ^ padicValNat 2 n := Nat.pow_le_pow_right (by omega) hv
      have hp3 : 1 ≤ 3 ^ padicValNat 3 n := Nat.one_le_pow _ _ (by omega)
      nlinarith
    · have hd3 : 3 ∣ n := Nat.dvd_of_mod_eq_zero h3
      have hv : 1 ≤ padicValNat 3 n := by
        have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
        exact (padicValNat_dvd_iff_le (by omega : n ≠ 0)).mp (by simpa using hd3)
      have hp3 : 3 ≤ 3 ^ padicValNat 3 n := by
        calc 3 = 3 ^ 1 := by ring
          _ ≤ 3 ^ padicValNat 3 n := Nat.pow_le_pow_right (by omega) hv
      have hp2 : 1 ≤ 2 ^ padicValNat 2 n := Nat.one_le_pow _ _ (by omega)
      nlinarith
  exact Nat.div_lt_self hn hden_gt

lemma a_eq_removeTwoThree {n : ℕ} (h23 : n % 2 = 0 ∨ n % 3 = 0) :
    a n = removeTwoThree n := by
  simp [a, h23]

/-- `H1`: no positive integer divisible by `2` or `3` is a periodic point of `a`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → (n % 2 = 0 ∨ n % 3 = 0) → n ∉ Function.periodicPts a

/-- `H2`: every `n` with `1 <= n <= 50` is eventually periodic under `a`. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 50 → ∃ k m : ℕ, 0 < m ∧ a^[k + m] n = a^[k] n

/-- `H3`: every `n > 50` coprime to `6` is eventually periodic under `a`. -/
def H3 : Prop :=
  ∀ n : ℕ, 50 < n → n % 2 ≠ 0 → n % 3 ≠ 0 → ∃ k m : ℕ, 0 < m ∧ a^[k + m] n = a^[k] n

/-- `H4`: only finitely many positive integers coprime to `6` are periodic points of `a`. -/
def H4 : Prop :=
  {n : ℕ | 0 < n ∧ n % 2 ≠ 0 ∧ n % 3 ≠ 0 ∧ n ∈ Function.periodicPts a}.Finite

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a332018_c2.main := by
  intro h1 h2 h3 h4
  refine ⟨?_, ?_⟩
  · intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hle : n ≤ 50
      · exact h2 n hn hle
      by_cases h23 : n % 2 = 0 ∨ n % 3 = 0
      · have hlt : removeTwoThree n < n := removeTwoThree_lt hn h23
        have hpos : 0 < removeTwoThree n := removeTwoThree_pos hn
        obtain ⟨k, m, hm, heq⟩ := ih (removeTwoThree n) hlt hpos
        refine ⟨k + 1, m, hm, ?_⟩
        rw [show k + 1 + m = (k + m) + 1 by omega, Function.iterate_succ_apply,
            Function.iterate_succ_apply, a_eq_removeTwoThree h23, heq]
      · push_neg at h23
        exact h3 n (by omega) h23.1 h23.2
  · refine h4.subset ?_
    intro n ⟨hn, hper⟩
    refine ⟨hn, ?_, ?_, hper⟩
    · intro h2z; exact h1 n hn (Or.inl h2z) hper
    · intro h3z; exact h1 n hn (Or.inr h3z) hper

end OMA.R_oeis_a332018_c2_R1
