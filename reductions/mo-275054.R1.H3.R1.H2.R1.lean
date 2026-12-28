import OMAReductions.R_mo_275054_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_275054_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n d : ℕ, 8 < n →
    (∀ g : alternatingGroup (Fin d), orderOf g ≤ n) →
      ((Nat.card (alternatingGroup (Fin d))).primeFactors.card : ℝ) ≤ C * Real.log n ^ 2

-- The remaining groups have Lie type or are sporadic by the classification.
-- For Lie type one can use the order formula and a large torus: the log
-- of the group order is quadratic in rank and the log of a large element
-- order is linear in rank. Sporadic groups have bounded size. This case
-- requires no estimate for element orders of permutations.
def H2 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 8 < n →
    ∀ (G : Type) [Group G] [Finite G], IsSimpleGroup G →
      (¬ ∀ x y : G, x * y = y * x) →
      (¬ ∃ d : ℕ, Nonempty (G ≃* alternatingGroup (Fin d))) →
      (∀ g : G, orderOf g ≤ n) →
        ((Nat.card G).primeFactors.card : ℝ) ≤ C * Real.log n ^ 2

theorem main : H1 → H2 → OMA.R_mo_275054_R1_H3_R1.H2 := by
  rintro ⟨A, hA, ha⟩ ⟨B, hB, hb⟩
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let D : ℝ := 1 / Real.log 2 ^ 2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let C := max D (max A B)
  have hDC : D ≤ C := le_max_left _ _
  have hAC : A ≤ C := (le_max_left A B).trans (le_max_right _ _)
  have hBC : B ≤ C := (le_max_right A B).trans (le_max_right _ _)
  refine ⟨C, hD.trans hDC, ?_⟩
  intro n hn G _ _ hs hc
  by_cases hcomm : ∀ x y : G, x * y = y * x
  · let : CommGroup G := { ‹Group G› with mul_comm := hcomm }
    have hp : (Nat.card G).Prime := CommGroup.is_simple_iff_prime_card.mp hs
    rw [Nat.Prime.primeFactors hp, Finset.card_singleton, Nat.cast_one]
    have hlogn : Real.log 2 ≤ Real.log (n : ℝ) := by
      apply Real.log_le_log (by norm_num)
      exact_mod_cast (show 2 ≤ n by omega)
    have hDlog : (1 : ℝ) ≤ D * Real.log (n : ℝ) ^ 2 := by
      calc
        1 = D * Real.log 2 ^ 2 := by
          dsimp [D]
          field_simp
        _ ≤ D * Real.log (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog.le hlogn 2) hD
    exact hDlog.trans (mul_le_mul_of_nonneg_right hDC (sq_nonneg _))
  by_cases halt : ∃ d : ℕ, Nonempty (G ≃* alternatingGroup (Fin d))
  · obtain ⟨d, ⟨e⟩⟩ := halt
    have hcard : Nat.card G = Nat.card (alternatingGroup (Fin d)) :=
      Nat.card_congr e.toEquiv
    have hc' (g : alternatingGroup (Fin d)) : orderOf g ≤ n := by
      rw [← e.symm.orderOf_eq g]
      exact hc (e.symm g)
    rw [hcard]
    exact (ha n d hn hc').trans (mul_le_mul_of_nonneg_right hAC (sq_nonneg _))
  exact (hb n hn G hs hcomm halt hc).trans (mul_le_mul_of_nonneg_right hBC (sq_nonneg _))

end OMA.R_mo_275054_R1_H3_R1_H2_R1
