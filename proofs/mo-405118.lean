import OMAStatements.S_mo_405118

open OMA.S_mo_405118

theorem OMA.solution : type_of% @OMA.S_mo_405118.main := by
  intro ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ hx hy hz
  dsimp at hx hy hz
  have hx2 : x₂ = -x₁ := by omega
  have hy2 : y₂ = -y₁ := by omega
  have hz2 : z₂ = -z₁ := by omega
  subst hx2; subst hy2; subst hz2
  refine ⟨rfl, ?_⟩
  change (x₁ - -x₁) * (x₁ - -x₁) + (y₁ - -y₁) * (y₁ - -y₁) + (z₁ - -z₁) * (z₁ - -z₁) =
         4 * (x₁ * x₁ + y₁ * y₁ + z₁ * z₁)
  have hsq : ∀ a : Int, (a - -a) * (a - -a) = 4 * (a * a) := by
    intro a
    have h1 : a - -a = 2 * a := by omega
    rw [h1]
    calc
      (2 * a) * (2 * a) = 2 * (a * (2 * a)) := Int.mul_assoc 2 a (2 * a)
      _ = 2 * (2 * (a * a)) := by rw [← Int.mul_assoc a 2 a, Int.mul_comm a 2, Int.mul_assoc]
      _ = 4 * (a * a) := by rw [← Int.mul_assoc]; rfl
  rw [hsq x₁, hsq y₁, hsq z₁]
  rw [← Int.mul_add, ← Int.mul_add]
