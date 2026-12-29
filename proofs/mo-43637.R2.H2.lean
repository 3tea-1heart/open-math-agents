import OMAReductions.R_mo_43637_R2
import Mathlib

/-!
# Proof of `mo-43637.R2.H2`

Matches the pairwise-coprime ABC bound (with `κ = max K 1 > 0`) to
`OMA.S_mo_43637.main`.
-/

theorem OMA.solution : OMA.R_mo_43637_R2.H2 := by
  intro habc ε hε
  obtain ⟨K, hK⟩ := habc ε hε
  refine ⟨max K 1, by positivity, fun a b c ha hb hsum hcop => ?_⟩
  have hc : 0 < c := by omega
  have hpair : ({a, b, c} : Set ℕ).Pairwise Nat.Coprime := by
    have hac : a.Coprime c := by rw [← hsum]; exact Nat.coprime_self_add_right.mpr hcop
    have hbc : b.Coprime c := by rw [← hsum, add_comm]; exact Nat.coprime_self_add_right.mpr hcop.symm
    intro x hx y hy hxy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact hcop
    · exact hac
    · exact hcop.symm
    · exact (hxy rfl).elim
    · exact hbc
    · exact hac.symm
    · exact hbc.symm
    · exact (hxy rfl).elim
  have hlt := hK a b c ha hb hc hpair hsum
  have hrad : OMA.S_mo_43637.rad (a * b * c) = ∏ p ∈ (a * b * c).primeFactors, p := rfl
  rw [hrad]
  exact hlt.trans_le (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
