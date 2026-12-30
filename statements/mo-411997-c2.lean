-- corrects: mo-411997
import Mathlib

/-!
# Asymptotic formula for the number of solutions of a linear congruence in a box

Source: https://mathoverflow.net/questions/411997
Credit: @yhay81

The source fixes nonzero integers `a_1, ..., a_k` with `k ≥ 2` and reals `c_1, ..., c_k` in `(0,1)`, and
lets `N(m)` be the number of integer `k`-tuples with `a_1 x_1 + ... + a_k x_k ≡ 0 (mod m)` and
`0 ≤ x_i ≤ c_i m`. It asks for asymptotic formulas or good bounds for `N(m)` as `m → ∞`, and guesses that,
for `m` relatively prime with `a_k`, `N(m)` has order about `c_1 ⋯ c_k m^(k-1)`.

The former edition stated a finite Fourier identity for each fixed `m` and one family of examples with `k = 2`; it
contained no asymptotic formula. Here `k = r + 1` with `r ≥ 1`, and `main` states, for every such `k`:

1. for all nonzero `a` and all `c` in `(0,1)` there is a constant `C` such that for every `m ≥ 1`
   `|N(m) - density a c (gcd (g, m)) * m^(k-1)| ≤ C m^(k-2)`, where `g = gcd (a_1, ..., a_k)` and
   `density` is the explicit sum of volumes defined below (only finitely many of its terms are nonzero);
2. the constant `density a c 1`, which belongs to the `m` coprime to `g` and so to every `m` coprime to
   `a_k`, is positive exactly when two of the `a_i` have opposite signs or `∑ |a_i| c_i > g`; so exactly
   in these cases `N(m)` has order `m^(k-1)` along the `m` coprime to `a_k`;
3. the guess fails for some `a, c` in every dimension: there are admissible `a, c` with `a_k = 1`
   and `N(m) = 1` for every `m ≥ 1`.
-/

namespace OMA.S_mo_411997_c2

open MeasureTheory

/-- `N(m)`: the number of integer tuples `x` with `∑ a_i x_i ≡ 0 (mod m)` and `0 ≤ x_i ≤ c_i m`. -/
noncomputable def N {k : ℕ} (a : Fin k → ℤ) (c : Fin k → ℝ) (m : ℕ) : ℕ :=
  Nat.card {x : Fin k → ℤ // (∑ i, a i * x i ≡ 0 [ZMOD (m : ℤ)]) ∧
    ∀ i, 0 ≤ (x i : ℝ) ∧ (x i : ℝ) ≤ c i * m}

/-- The greatest common divisor of the coefficients. -/
def g {k : ℕ} (a : Fin k → ℤ) : ℕ := Finset.univ.gcd fun i => (a i).natAbs

/-- The part of the hyperplane `∑ a_i t_i = n` in the box `∏ [0, c_i]`, described by its first `r`
coordinates: the last coordinate is `(n - ∑_{i ≤ r} a_i t_i) / a_{r+1}`. -/
def slice {r : ℕ} (a : Fin (r + 1) → ℤ) (c : Fin (r + 1) → ℝ) (n : ℤ) : Set (Fin r → ℝ) :=
  {t | (∀ i : Fin r, t i ∈ Set.Icc 0 (c i.castSucc)) ∧
    ((n : ℝ) - ∑ i : Fin r, (a i.castSucc : ℝ) * t i) / (a (Fin.last r) : ℝ) ∈
      Set.Icc 0 (c (Fin.last r))}

/-- The limiting density: `g / |a_{r+1}|` times the sum of the `r`-dimensional volumes of the slices
over the integers `n` with `g ∣ n d`. -/
noncomputable def density {r : ℕ} (a : Fin (r + 1) → ℤ) (c : Fin (r + 1) → ℝ) (d : ℕ) : ℝ :=
  (g a : ℝ) / |(a (Fin.last r) : ℝ)| *
    ∑' n : ℤ, if (g a : ℤ) ∣ n * d then volume.real (slice a c n) else 0

theorem main : ∀ r : ℕ, 1 ≤ r →
    (∀ (a : Fin (r + 1) → ℤ) (c : Fin (r + 1) → ℝ), (∀ i, a i ≠ 0) → (∀ i, c i ∈ Set.Ioo (0 : ℝ) 1) →
      (∃ C : ℝ, ∀ m : ℕ, 1 ≤ m →
        |(N a c m : ℝ) - density a c (Nat.gcd (g a) m) * (m : ℝ) ^ r| ≤ C * (m : ℝ) ^ (r - 1)) ∧
      (0 < density a c 1 ↔
        (∃ i j, a i < 0 ∧ 0 < a j) ∨ (g a : ℝ) < ∑ i, |(a i : ℝ)| * c i)) ∧
    (∃ (a : Fin (r + 1) → ℤ) (c : Fin (r + 1) → ℝ), (∀ i, a i ≠ 0) ∧
      (∀ i, c i ∈ Set.Ioo (0 : ℝ) 1) ∧ a (Fin.last r) = 1 ∧ ∀ m : ℕ, 1 ≤ m → N a c m = 1) := by
  sorry

end OMA.S_mo_411997_c2
