import OMAReductions.R_oeis_a402155_R1_H4_R1_H1_R1
import Mathlib

/-!
# Doubling the number of rotor walks
Credit: @Zihanbubu. Source: https://oeis.org/A402155.

H1 asks only for a square-root discrepancy envelope at the origin.
This is motivated by the stronger logarithmic estimate in section 3.5
of Alper Ferudun's notes, https://oeis.org/A402155/a402155.txt.
It is left as a formal hypothesis. H2 concerns only integer counts:
compare the landings at zero in walks 1..N and N+1..2N. In particular,
the harmonic measure does not enter H2.

A violation of the half-block bound by the discrepancy at any one
scale would force the excess to double on each subsequent doubling,
contrary to H1. The uniform half-block estimate remains open.
-/

namespace OMA.R_oeis_a402155_R1_H4_R1_H1_R1_H1_R1

open OMA.S_oeis_a402155

def H1 : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, ((c n 0 : ℝ) - n * q 0)^2 ≤ K * n

def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, |(c (2*n) 0 : ℤ) - 2 * (c n 0 : ℤ)| ≤ D

theorem main : H1 → H2 → OMA.R_oeis_a402155_R1_H4_R1_H1_R1.H1 := by
  rintro ⟨K, hK, env⟩ ⟨D, hd⟩ m _ rfl
  let E (j : ℕ) : ℝ := (c j 0 : ℝ) - j * q 0
  have step (j : ℕ) : 2 * |E j| ≤ |E (2*j)| + D := by
    have he : |(c (2*j) 0 : ℝ) - 2 * (c j 0 : ℝ)| ≤ D := by
      exact_mod_cast hd j
    have eq : 2 * E j = E (2*j) - ((c (2*j) 0 : ℝ) - 2 * (c j 0 : ℝ)) := by
      dsimp [E]
      push_cast
      ring
    have ht : (2:ℝ) * |E j| = |2 * E j| := by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    rw [ht, eq]
    exact (abs_sub _ _).trans (by linarith)
  refine ⟨(D : ℝ), ?_⟩
  intro n
  change |E n| ≤ D
  by_contra! larger
  let e : ℝ := |E n| - D
  have ep : 0 < e := sub_pos.mpr larger
  have grow (t : ℕ) : (2 : ℝ)^t * e + D ≤ |E (2^t*n)| := by
    induction t with
    | zero => simp [e, sub_add_cancel]
    | succ t ih =>
      rw [pow_succ' (2 : ℕ), mul_assoc, pow_succ' (2 : ℝ)]
      linarith [step (2^t*n)]
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (K*n/e^2) (by norm_num : (1 : ℝ) < 2)
  have hlt := (div_lt_iff₀ (by positivity : 0 < e^2)).mp ht
  have lo : (2 : ℝ)^t * e ≤ |E (2^t*n)| :=
    le_trans (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ D)) (grow t)
  have hh := pow_le_pow_left₀ (by positivity) lo 2
  rw [sq_abs] at hh
  have up : E (2^t*n)^2 ≤ K * (↑(2^t*n : ℕ) : ℝ) := env _
  push_cast at up
  nlinarith only [hh, up, mul_lt_mul_of_pos_left hlt (by positivity : 0 < (2:ℝ)^t)]

end OMA.R_oeis_a402155_R1_H4_R1_H1_R1_H1_R1
