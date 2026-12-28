import OMAReductions.R_mo_332387_R1

-- Credit: @bigdegenenergy

namespace OMA.R_mo_332387_R1_H2_R1

open OMA.S_mo_332387

-- The remaining stability theorem only needs to map fiber integrals into the
-- constructible class. The separate construction of witnesses is in H2.
def H1 : Prop :=
  ∀ (n m : ℕ) (f : (Fin n ⊕ Fin m → ℝ) → ℝ) (g : Vec n → ℝ),
    Constructible f → FiberIntegral f g → Constructible g

def H2 : Prop :=
  ∀ (n : ℕ) (g : Vec n → ℝ), Constructible g →
    ∃ (m : ℕ) (f : (Fin n ⊕ Fin m → ℝ) → ℝ), HasGraph true f ∧ FiberIntegral f g

theorem main : H1 → H2 → OMA.R_mo_332387_R1.H2 := by
  intro stable represent
  refine ⟨stable, fun n g => ⟨represent n g, ?_⟩⟩
  rintro ⟨m, f, hf, hg⟩
  exact stable n m f g (.basic hf) hg

end OMA.R_mo_332387_R1_H2_R1
