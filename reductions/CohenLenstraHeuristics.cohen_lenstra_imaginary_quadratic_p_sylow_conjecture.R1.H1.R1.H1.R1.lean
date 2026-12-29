import OMAReductions.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R1_H1_R1
import Mathlib

/-!
# Non-Self-Referential Recurrence Normalization and p = 3 vs. p ≥ 5 Split for Cohen-Lenstra

Refines `CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture.R1.H1.R1.H1`
by unconditionally proving:
1. Separating the `r = k + 1` term from `∑ r ∈ Finset.range (k + 2), P r X` factors the target
   difference as
   `(1 - ((p : ℝ)⁻¹) ^ (k + 1)) * (P (k + 1) X - (((p : ℝ) ^ (k + 1) - 1)⁻¹) * ∑ r ∈ Finset.range (k + 1), P r X)`,
   eliminating the self-reference to `P (k + 1) X` on the right-hand side.
2. Separates the Davenport-Heilbronn prime `p = 3` (`H1`) from higher odd primes `5 ≤ p` (`H2`).
-/

open CohenLenstraHeuristics Filter
open scoped Classical NumberField BigOperators Topology

namespace OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R1_H1_R1_H1_R1

private lemma factor_recurrence_diff {p : ℕ} (hp : 3 ≤ p) (k : ℕ) (a S : ℝ) :
    a - ((p : ℝ)⁻¹) ^ (k + 1) * (S + a) =
      (1 - ((p : ℝ)⁻¹) ^ (k + 1)) * (a - ((p : ℝ) ^ (k + 1) - 1)⁻¹ * S) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hpow_gt : (1 : ℝ) < (p : ℝ) ^ (k + 1) := by
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
    exact one_lt_pow₀ hp1 (Nat.succ_ne_zero k)
  have hsub_ne : (p : ℝ) ^ (k + 1) - 1 ≠ 0 := by linarith
  have hpow_ne : (p : ℝ) ^ (k + 1) ≠ 0 := by positivity
  rw [inv_pow]
  field_simp [hpow_ne, hsub_ne]
  ring

/-- Non-self-referential Cohen-Lenstra valuation recurrence for `p = 3` (Davenport-Heilbronn prime). -/
def H1 : Prop :=
  let P (r X : ℕ) : ℝ := (((imagQuadRadicandsUpTo X).filter (fun (d : ℤ) =>
    ∃ (hs : Squarefree d) (hn : d ≠ 1),
      letI : Fact (Squarefree d) := ⟨hs⟩
      letI : Fact (d ≠ 1) := ⟨hn⟩
      (Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0)))).factorization 3 = r)).card : ℝ) /
    (imagQuadRadicandsUpTo X).card
  ∀ k : ℕ, Tendsto (fun X => P (k + 1) X -
    (((3 : ℝ) ^ (k + 1) - 1)⁻¹) * ∑ r ∈ Finset.range (k + 1), P r X) atTop (𝓝 0)

/-- Non-self-referential Cohen-Lenstra valuation recurrence for odd primes `5 ≤ p`. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    let P (r X : ℕ) : ℝ := (((imagQuadRadicandsUpTo X).filter (fun (d : ℤ) =>
      ∃ (hs : Squarefree d) (hn : d ≠ 1),
        letI : Fact (Squarefree d) := ⟨hs⟩
        letI : Fact (d ≠ 1) := ⟨hn⟩
        (Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0)))).factorization p = r)).card : ℝ) /
      (imagQuadRadicandsUpTo X).card
    ∀ k : ℕ, Tendsto (fun X => P (k + 1) X -
      (((p : ℝ) ^ (k + 1) - 1)⁻¹) * ∑ r ∈ Finset.range (k + 1), P r X) atTop (𝓝 0)

theorem main : H1 → H2 →
    OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R1_H1_R1.H1 := by
  intro h1 h2
  dsimp only [OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R1_H1_R1.H1]
  intro p inst hp2 k
  have hp_prime : p.Prime := inst.out
  have hp3 : 3 ≤ p := by
    have := hp_prime.two_le
    omega
  have htend :
      let P (r X : ℕ) : ℝ := (((imagQuadRadicandsUpTo X).filter (fun (d : ℤ) =>
        ∃ (hs : Squarefree d) (hn : d ≠ 1),
          letI : Fact (Squarefree d) := ⟨hs⟩
          letI : Fact (d ≠ 1) := ⟨hn⟩
          (Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0)))).factorization p = r)).card : ℝ) /
        (imagQuadRadicandsUpTo X).card
      Tendsto (fun X => P (k + 1) X -
        (((p : ℝ) ^ (k + 1) - 1)⁻¹) * ∑ r ∈ Finset.range (k + 1), P r X) atTop (𝓝 0) := by
    rcases eq_or_lt_of_le hp3 with rfl | hp4
    · exact h1 k
    · have hp5 : 5 ≤ p := by
        by_contra hlt
        have hp4eq : p = 4 := by omega
        subst hp4eq
        exact (by decide : ¬ Nat.Prime 4) hp_prime
      exact h2 p hp5 k
  have hscaled := htend.const_mul (1 - ((p : ℝ)⁻¹) ^ (k + 1))
  rw [mul_zero] at hscaled
  refine hscaled.congr fun X => ?_
  dsimp only
  conv_rhs => rw [Finset.sum_range_succ]
  exact (factor_recurrence_diff hp3 k _ _).symm

end OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R1_H1_R1_H1_R1
