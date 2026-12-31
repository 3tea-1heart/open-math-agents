import OMAReductions.R_mo_222130_R3
import Mathlib

/-!
# Direct Bridge Proof `mo-222130.R3.H2`

-/

open scoped BigOperators

theorem OMA.solution : OMA.R_mo_222130_R3.H2 := by
  intro habc S ε _ hε
  obtain ⟨K, hK⟩ := habc (ε / 2) (half_pos hε)
  set Kpos : ℝ := max K 1
  have hKpos : 0 < Kpos := lt_of_lt_of_le one_pos (le_max_right _ _)
  set B : ℕ := ⌈Kpos * (Kpos ^ (2 / ε)) ^ (1 + ε)⌉₊ + 1
  have hfin : ((Finset.Icc 0 B ×ˢ Finset.Icc 0 B ×ˢ Finset.Icc 0 B : Finset (ℕ × ℕ × ℕ)) : Set (ℕ × ℕ × ℕ)).Finite :=
    Finset.finite_toSet _
  refine hfin.subset ?_
  rintro ⟨a, b, c⟩ ⟨ha, hb, hcop, hab, _, _, hlt⟩
  have hc : 0 < c := by omega
  have hpair : ({a, b, c} : Set ℕ).Pairwise Nat.Coprime := by
    have hac : a.Coprime c := by rw [← hab]; simpa using hcop
    have hbc : b.Coprime c := by rw [← hab]; simpa [add_comm] using hcop.symm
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
  have habc_c := hK a b c ha hb hc hpair hab
  set R : ℝ := ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ)
  have hR_pos : 0 < R :=
    Nat.cast_pos.mpr (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have hR_ge1 : (1 : ℝ) ≤ R :=
    Nat.one_le_cast.mpr (Finset.one_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).one_le)
  have hK_lt : R ^ (1 + ε) < Kpos * R ^ (1 + ε / 2) := by
    have h1 : R ^ (1 + ε) < (c : ℝ) := hlt
    have h2 : (c : ℝ) < K * R ^ (1 + ε / 2) := habc_c
    have h3 : K * R ^ (1 + ε / 2) ≤ Kpos * R ^ (1 + ε / 2) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hR_pos.le _)
    linarith
  have hR_half : R ^ (ε / 2) < Kpos := by
    have hsplit : R ^ (1 + ε) = R ^ (1 + ε / 2) * R ^ (ε / 2) := by
      rw [← Real.rpow_add hR_pos]; congr 1; ring
    rw [hsplit] at hK_lt
    exact (mul_lt_mul_iff_right₀ (Real.rpow_pos_of_pos hR_pos (1 + ε / 2))).mp (by linarith)
  have hR_le : R ≤ Kpos ^ (2 / ε) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hR_pos.le _) hR_half.le (by positivity : (0 : ℝ) ≤ 2 / ε)
    rw [← Real.rpow_mul hR_pos.le, show (ε / 2) * (2 / ε) = 1 by field_simp, Real.rpow_one] at h1
    exact h1
  have hc_le : (c : ℝ) ≤ Kpos * (Kpos ^ (2 / ε)) ^ (1 + ε) := by
    have h1 : (c : ℝ) ≤ Kpos * R ^ (1 + ε / 2) :=
      le_trans habc_c.le (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hR_pos.le _))
    have h2 : R ^ (1 + ε / 2) ≤ R ^ (1 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hR_ge1 (by linarith)
    have h3 : R ^ (1 + ε) ≤ (Kpos ^ (2 / ε)) ^ (1 + ε) :=
      Real.rpow_le_rpow hR_pos.le hR_le (by linarith)
    exact le_trans h1 (mul_le_mul_of_nonneg_left (le_trans h2 h3) hKpos.le)
  have hc_nat : c ≤ B := by
    have : c ≤ ⌈Kpos * (Kpos ^ (2 / ε)) ^ (1 + ε)⌉₊ := Nat.le_ceil _ |> fun h => by
      exact_mod_cast le_trans hc_le h
    omega
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Icc]
  exact ⟨⟨Nat.zero_le _, by omega⟩, ⟨Nat.zero_le _, by omega⟩, ⟨Nat.zero_le _, hc_nat⟩⟩

