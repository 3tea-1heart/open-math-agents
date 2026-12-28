import OMAReductions.R_arxiv_2506_00360_R3_H3_R1
import Mathlib

theorem OMA.solution : OMA.R_arxiv_2506_00360_R3_H3_R1.H1 := by
  intro n _ hn
  subst hn
  rintro ⟨_, Y, ⟨y0, hy0⟩, huniq⟩
  have hA : ∀ a b : Fin 4, a ≠ b →
      Equiv.swap a b ≠ Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 := by
    decide
  have hB : ∀ a b : Fin 4, a ≠ b → ∃ i j k l : Fin 4, i ≠ j ∧ k ≠ l ∧
      Equiv.swap a b * (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3) =
        Equiv.swap i j * Equiv.swap k l := by
    decide
  obtain ⟨⟨t, y⟩, ⟨⟨a, b, hab, rfl⟩, hy, hty⟩, -⟩ :=
    huniq ((Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3) * y0)
  simp only at hy hty
  by_cases hyy : y = y0
  · subst hyy
    exact hA a b hab (mul_right_cancel hty)
  · obtain ⟨i, j, k, l, hij, hkl, hσ⟩ := hB a b hab
    have hy' : y = Equiv.swap i j * Equiv.swap k l * y0 := by
      rw [← hσ, mul_assoc, ← hty, ← mul_assoc, Equiv.swap_mul_self, one_mul]
    obtain ⟨_, _, huq2⟩ := huniq (Equiv.swap k l * y0)
    have e1 := huq2 (Equiv.swap k l, y0) ⟨⟨k, l, hkl, rfl⟩, hy0, rfl⟩
    have e2 := huq2 (Equiv.swap i j, y) ⟨⟨i, j, hij, rfl⟩, hy, by
      show Equiv.swap i j * y = Equiv.swap k l * y0
      rw [hy', ← mul_assoc, ← mul_assoc, Equiv.swap_mul_self, one_mul]⟩
    exact hyy (congrArg Prod.snd (e2.trans e1.symm))
