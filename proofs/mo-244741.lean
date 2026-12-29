import OMAStatements.S_mo_244741
import Mathlib

open OMA.S_mo_244741 in
theorem OMA.solution : type_of% @OMA.S_mo_244741.main := by
  have hc : ∀ g : SL2Z, g * (-1) = (-1) * g := by
    intro g
    ext i j
    simp
  let G := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)
  have : Finite G := Finite.of_injective (fun x : G => x.val) Subtype.val_injective
  let φ : SL2Z →* G := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 3))
  have h2 : φ.ker.FiniteIndex := inferInstance
  have hn : (-1 : SL2Z) ∉ φ.ker := by
    intro h
    rw [MonoidHom.mem_ker] at h
    apply (by decide : (-1 : ZMod 3) ≠ 1)
    simpa [φ, G] using congrArg (fun x : G => (x : Matrix (Fin 2) (Fin 2) (ZMod 3)) 0 0) h
  have hm : (-1 : SL2Z) ∈ φ.ker ⊔ Subgroup.center SL2Z :=
    Subgroup.mem_sup_right (Subgroup.mem_center_iff.mpr hc)
  refine ⟨φ.ker ⊔ Subgroup.center SL2Z, φ.ker, Subgroup.finiteIndex_of_le le_sup_left, h2, ?_,
    hm, hn, ?_⟩
  · rw [Subgroup.map_sup, QuotientGroup.map_mk'_self, sup_bot_eq]
  · intro g h
    apply hn
    rw [← h]
    refine Subgroup.mem_map.mpr ⟨-1, hm, ?_⟩
    show g * (-1) * g⁻¹ = -1
    rw [hc, mul_assoc, mul_inv_cancel, mul_one]
