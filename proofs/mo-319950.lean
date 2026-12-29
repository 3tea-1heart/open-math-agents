import OMAStatements.S_mo_319950
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_319950.main := by
  intro K L _ _ _ _ _ _ _ _ ψ ν f x
  set Nm := Units.map (Algebra.norm K : L →* K) with hNm
  have hj : ∀ u : Kˣ, OMA.S_mo_319950.j ψ ν (Nm x * u) * f u =
      ∑ t : Lˣ, if u = (Nm x)⁻¹ * Nm t then
        (Fintype.card K : ℂ)⁻¹ * (ψ (Algebra.trace K L (t : L)) * (ν t : ℂ) * f u) else 0 := by
    intro u
    unfold OMA.S_mo_319950.j
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have : (Nm t = Nm x * u) ↔ (u = (Nm x)⁻¹ * Nm t) := by
      constructor
      · intro h; rw [h]; group
      · intro h; rw [h]; group
    simp only [hNm] at this ⊢
    by_cases h : u = (Units.map (Algebra.norm K : L →* K) x)⁻¹ * Units.map (Algebra.norm K : L →* K) t
    · rw [if_pos (this.2 h), if_pos h]; try ring
    · rw [if_neg (fun h' => h (this.1 h')), if_neg h]; try ring
  simp_rw [hj]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft x)]
  simp only [Equiv.coe_mulLeft, map_mul, Units.val_mul, Finset.mul_sum, inv_mul_cancel_left]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hx : (ν x : ℂ) ≠ 0 := Units.ne_zero _
  field_simp
