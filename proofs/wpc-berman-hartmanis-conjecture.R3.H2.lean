import OMAReductions.R_wpc_berman_hartmanis_conjecture_R3
import Mathlib

-- Step wpc-berman-hartmanis-conjecture.R3.H2
-- Credit: @SultanovIlnur
-- If A is empty and NP-hard, every NP language reduces to the empty set, so B (which is in NP) is
-- empty as well; the identity bijection, computable in polynomial time, then works.

open OMA.S_wpc_berman_hartmanis_conjecture in
theorem OMA.solution : OMA.R_wpc_berman_hartmanis_conjecture_R3.H2 := by
  intro A B hA hcA hcB
  have hA0 : ∀ x, x ∉ A := fun x hx => hA ⟨x, hx⟩
  obtain ⟨_, hAh⟩ := hcA
  obtain ⟨hBnp, _⟩ := hcB
  obtain ⟨r, _, hr⟩ := hAh B hBnp
  refine ⟨Equiv.refl _, ⟨Turing.idComputableInPolyTime id⟩,
    ⟨Turing.idComputableInPolyTime id⟩, ?_⟩
  intro x
  constructor
  · intro hx
    exact absurd hx (hA0 x)
  · intro hx
    exact absurd ((hr x).mp hx) (hA0 _)
