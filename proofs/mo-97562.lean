import OMAStatements.S_mo_97562

-- Credit: @marcusbuffett for the original proof using the identity component.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bdab09bafa3eed4e9f014e106cc9e699aa1d2c38/proofs/mo-97562.lean
open CategoryTheory
theorem OMA.solution : type_of% @OMA.S_mo_97562.main :=
  λ C J _ _ c F h ↦ ⟨.ofUniqueHom c.π.app λ X f ↦ by
    have e : c.π.app c.pt = 𝟙 _ := h.hom_ext λ j ↦ by simpa using c.w (c.π.app (F.obj j))
    simpa [e] using c.w f⟩
