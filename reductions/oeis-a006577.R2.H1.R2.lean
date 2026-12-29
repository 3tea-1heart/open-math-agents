import OMAReductions.R_oeis_a006577_R2

/-!
A mixed-modulus sieve for the finite part of A006577.

The parent cites D. Barina's computational verification. See also
"Improved verification limit for the convergence of the Collatz conjecture",
doi:10.1007/s11227-025-07337-0, §§3.2–3.3, for the two separate sieves.
Here the witness can involve *both* strides. If the d-step path from r meets
the j-step path from t < r, with i extra odd steps on the latter, every
r + 2^d 3^i q has the same meeting with t + 2^j q. Comparing the strides
makes the latter start smaller uniformly. This includes backward sieving
(d = 0), forward collisions (i = 0), and unequal lengths.

The two remaining finite searches ask only for descent on surviving odd
starts. Neither the published computation nor a table of survivors is assumed.
-/

namespace OMA.R_oeis_a006577_R2_H1_R2

open OMA.S_oeis_a006577 (collatz)
open OMA.R_oeis_a006577_R2 (reach_of_step reach_small)
open Function

/-- Descent on survivors divisible by three. -/
def H1 : Prop :=
  let T := fun x : ℕ => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
  let C := fun d r : ℕ => ∑ a ∈ Finset.range d, T^[a] r % 2
  ∀ n : ℕ, n % 2 = 1 → 10 ^ 4 ≤ n → n < 2 ^ 68 → n % 3 = 0 →
    (∀ d ≤ 24,
      let r := n % 2 ^ d
      2 ^ d < 3 ^ C d r ∨ r ≤ T^[d] r) →
    (∀ d ≤ 24, ∀ i ≤ 10,
      let r := n % (2 ^ d * 3 ^ i)
      ∀ j t : ℕ, 2 ^ j ≤ 2 ^ d * 3 ^ i → 0 < t → t < r →
        C j t = C d r + i → T^[j] t ≠ T^[d] r) →
    ∃ k : ℕ, T^[k] n < n

/-- Descent on survivors in the two possible unit classes modulo nine. -/
def H2 : Prop :=
  let T := fun x : ℕ => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
  let C := fun d r : ℕ => ∑ a ∈ Finset.range d, T^[a] r % 2
  ∀ n : ℕ, n % 2 = 1 → 10 ^ 4 ≤ n → n < 2 ^ 68 → (n % 9 = 1 ∨ n % 9 = 7) →
    (∀ d ≤ 24,
      let r := n % 2 ^ d
      2 ^ d < 3 ^ C d r ∨ r ≤ T^[d] r) →
    (∀ d ≤ 24, ∀ i ≤ 10,
      let r := n % (2 ^ d * 3 ^ i)
      ∀ j t : ℕ, 2 ^ j ≤ 2 ^ d * 3 ^ i → 0 < t → t < r →
        C j t = C d r + i → T^[j] t ≠ T^[d] r) →
    ∃ k : ℕ, T^[k] n < n

lemma step_iff (n : ℕ) :
    (∃ k : ℕ, collatz^[k] (collatz n) = 1) ↔ ∃ k : ℕ, collatz^[k] n = 1 := by
  refine ⟨reach_of_step rfl, ?_⟩
  rintro ⟨_ | k, h⟩
  · change n = 1 at h
    subst n
    exact ⟨2, rfl⟩
  · exact ⟨k, h⟩

section
variable (T : ℕ → ℕ)
  (ht : ∀ n, T n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)

include ht

lemma iter_iff (n k : ℕ) :
    (∃ a : ℕ, collatz^[a] (T^[k] n) = 1) ↔ ∃ a : ℕ, collatz^[a] n = 1 := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply, ih]
    by_cases e : n % 2 = 0
    · have h : T n = collatz n := by simp [ht, collatz, e]
      rw [h, step_iff]
    · have h : collatz n = 3 * n + 1 := by simp [collatz, e]
      have h' : T n = collatz (collatz n) := by
        rw [ht, if_neg e, h]
        simp [collatz, show (3 * n + 1) % 2 = 0 by omega]
      rw [h', step_iff, step_iff]

lemma iter_pos (n k : ℕ) (hn : 0 < n) : 0 < T^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
    rw [iterate_succ_apply', ht]
    split <;> omega

lemma lift_step (x q : ℕ) : T (x + 2 * q) = T x + 3 ^ (x % 2) * q := by
  rw [ht, ht, Nat.add_mul_mod_self_left]
  split
  · rw [show x % 2 = 0 by omega]
    simp only [pow_zero, one_mul]
    omega
  · rw [show x % 2 = 1 by omega, pow_one]
    omega

lemma affine (d r q : ℕ) :
    T^[d] (r + 2 ^ d * q) =
      T^[d] r + 3 ^ (∑ a ∈ Finset.range d, T^[a] r % 2) * q := by
  induction d generalizing q with
  | zero => simp
  | succ d ih =>
    rw [iterate_succ_apply', iterate_succ_apply', pow_succ, mul_assoc, ih,
      Finset.sum_range_succ, pow_add]
    rw [show ∀ x : ℕ, x * (2 * q) = 2 * (x * q) by intro x; ring, lift_step T ht]
    ring

/-- A merge certificate valid for every common block index q. -/
lemma meet (d i j r t q : ℕ)
    (hc : (∑ a ∈ Finset.range j, T^[a] t % 2) =
      (∑ a ∈ Finset.range d, T^[a] r % 2) + i)
    (he : T^[j] t = T^[d] r) :
    T^[j] (t + 2 ^ j * q) = T^[d] (r + 2 ^ d * 3 ^ i * q) := by
  rw [affine T ht, mul_assoc (2 ^ d), affine T ht, he, hc, pow_add, mul_assoc]

end

theorem main : H1 → H2 → OMA.R_oeis_a006577_R2.H1 := by
  intro h₁ h₂
  let T := fun x : ℕ => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
  let C := fun d r : ℕ => ∑ a ∈ Finset.range d, T^[a] r % 2
  have ht : ∀ n, T n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2 := fun _ => rfl
  suffices all : ∀ n : ℕ, 0 < n → n < 2 ^ 68 → ∃ k : ℕ, collatz^[k] n = 1 by
    exact fun n _ hn hu => all n (by omega) hu
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hu
    by_cases even : n % 2 = 0
    · apply reach_of_step (show collatz n = n / 2 by simp [collatz, even])
      exact ih _ (by omega) (by omega) (by omega)
    have odd : n % 2 = 1 := by omega
    by_cases small : n < 10 ^ 4
    · exact reach_small small odd
    have low : 10 ^ 4 ≤ n := le_of_not_gt small
    by_contra bad
    have stable (d : ℕ) : n ≤ T^[d] n := by
      by_contra! h
      exact bad ((iter_iff T ht n d).mp (ih _ h (iter_pos T ht n d hn) (h.trans hu)))
    have growth : ∀ d ≤ 24,
        let r := n % 2 ^ d
        2 ^ d < 3 ^ C d r ∨ r ≤ T^[d] r := by
      intro d _
      let r := n % 2 ^ d
      let q := n / 2 ^ d
      have recn : r + 2 ^ d * q = n := Nat.mod_add_div _ _
      have eqn : T^[d] n = T^[d] r + 3 ^ C d r * q :=
        (congrArg (T^[d]) recn.symm).trans (affine T ht d r q)
      change 2 ^ d < 3 ^ C d r ∨ r ≤ T^[d] r
      refine or_iff_not_imp_left.mpr fun h => ?_
      have := Nat.mul_le_mul_right q (le_of_not_gt h)
      have := stable d
      omega
    have distinct : ∀ d ≤ 24, ∀ i ≤ 10,
        let r := n % (2 ^ d * 3 ^ i)
        ∀ j t : ℕ, 2 ^ j ≤ 2 ^ d * 3 ^ i → 0 < t → t < r →
          C j t = C d r + i → T^[j] t ≠ T^[d] r := by
      intro d _ i _
      let r := n % (2 ^ d * 3 ^ i)
      let q := n / (2 ^ d * 3 ^ i)
      have recn : r + 2 ^ d * 3 ^ i * q = n := Nat.mod_add_div _ _
      intro _ j t stride pt lt hc he
      have lower : t + 2 ^ j * q < n := by
        rw [← recn]
        exact Nat.add_lt_add_of_lt_of_le lt (Nat.mul_le_mul_right q stride)
      have h := (iter_iff T ht _ j).mpr (ih _ lower (by omega) (lower.trans hu))
      rw [meet T ht d i j r t q hc he, recn] at h
      exact bad ((iter_iff T ht n d).mp h)
    have desc : ∃ k : ℕ, T^[k] n < n := by
      by_cases h : n % 3 = 0
      · exact h₁ n odd low hu h growth distinct
      have ne2 : n % 3 ≠ 2 := by
        intro h2
        have x := distinct 0 (by decide) 1 (by decide)
        change n % (2 ^ 0 * 3 ^ 1) = 2 at h2
        rw [h2] at x
        exact x 1 1 (by decide) (by decide) (by decide) rfl rfl
      have ne4 : n % 9 ≠ 4 := by
        intro h4
        have x := distinct 0 (by decide) 2 (by decide)
        change n % (2 ^ 0 * 3 ^ 2) = 4 at h4
        rw [h4] at x
        exact x 3 3 (by decide) (by decide) (by decide)
          (by norm_num [C, Finset.sum_range_succ, iterate_succ_apply, T])
          (by norm_num [iterate_succ_apply, T])
      exact h₂ n odd low hu (by omega) growth distinct
    obtain ⟨k, hk⟩ := desc
    exact (stable k).not_gt hk

end OMA.R_oeis_a006577_R2_H1_R2
