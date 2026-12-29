import OMAStatements.S_mo_244369
import Mathlib
open OMA.S_mo_244369

open Filter Finset

namespace Aux

theorem ev_bound (β : ℝ) (hβ : 0 < β) : ∀ᶠ t : ℕ in atTop, (t : ℝ) ≤ 2 ^ ((t : ℝ) ^ β) := by
  have h1 := (isLittleO_log_rpow_atTop hβ).bound (c := Real.log 2) (Real.log_pos (by norm_num))
  have h2 : ∀ᶠ x : ℝ in atTop, x ≤ 2 ^ (x ^ β) := by
    filter_upwards [h1, eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have hx0 : 0 < x := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1),
      abs_of_nonneg (Real.rpow_nonneg hx0.le _)] at hx
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc x = Real.exp (Real.log x) := (Real.exp_log hx0).symm
      _ ≤ Real.exp (Real.log 2 * x ^ β) := Real.exp_le_exp.2 hx
  exact tendsto_natCast_atTop_atTop.eventually h2

theorem weight_one_sub (t : ℕ) :
    {w : Word (ZMod 2) t |
      w ∈ (⊤ : Code (ZMod 2) t) ∧ weight w = 1} ⊆
      Set.range (fun i : Fin t => (Pi.single i 1 : Fin t → ZMod 2)) := by
  rintro w ⟨-, hw⟩
  unfold weight support at hw
  obtain ⟨i, hi⟩ := Finset.card_eq_one.1 hw
  refine ⟨i, funext fun j => ?_⟩
  have hj : w j ≠ 0 ↔ j = i := by
    have := congrArg (fun s : Finset (Fin t) => j ∈ s) hi
    simpa using this
  have hd : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  simp only [Pi.single_apply]
  specialize hd (w j)
  grind

end Aux

open Aux in
theorem OMA.solution : type_of% @OMA.S_mo_244369.main := by
  intro α β hβ hβα hα1
  refine ⟨ZMod 2, inferInstance, inferInstance, id, fun _ => ⊤, fun _ => 1, tendsto_id,
    1, 1, 1, 1, one_pos, le_rfl, one_pos, one_pos, one_pos, ?_⟩
  filter_upwards [ev_bound β hβ, eventually_ge_atTop 1] with t ht h1
  simp only [id]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [finrank_top, Module.finrank_fin_fun, one_mul]
  · refine ⟨⟨Pi.single ⟨0, h1⟩ 1, Submodule.mem_top, ?_, ?_⟩, ?_⟩
    · simp
    · apply Finset.card_eq_one.mpr
      exact ⟨⟨0,h1⟩,by ext; simp [support,Pi.single_apply]⟩
    · intro w _ hw
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
      exact Finset.card_pos.mpr ⟨i, by simpa [support] using hi⟩
  · have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast h1
    have := Real.one_le_rpow ht1 (by linarith : (0 : ℝ) ≤ α)
    push_cast
    linarith
  · have hle : OMA.S_mo_244369.multiplicity (⊤ : Code (ZMod 2) t) 1 ≤ t := by
      unfold OMA.S_mo_244369.multiplicity
      calc _ ≤ (Set.range (fun i : Fin t => (Pi.single i 1 : Fin t → ZMod 2))).ncard :=
            Set.ncard_le_ncard (weight_one_sub t) (Set.finite_range _)
        _ ≤ (Set.univ : Set (Fin t)).ncard := by
            rw [← Set.image_univ]; exact Set.ncard_image_le Set.finite_univ
        _ = t := by rw [Set.ncard_univ, Nat.card_fin]
    have : (OMA.S_mo_244369.multiplicity (⊤ : Code (ZMod 2) t) 1 : ℝ) ≤ t := by
      exact_mod_cast hle
    linarith
  · simp [symmetries,Set.ncard_univ,Fintype.card_perm]
    exact_mod_cast Nat.factorial_le (Nat.sub_le _ _)
