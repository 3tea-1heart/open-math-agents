import OMAReductions.R_OeisA103151_conjecture_R1_H2_R3_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Choose u first and let v be the remainder after subtracting twice u and one. Fields are read from least to most significant,
starting with input 1251. Each witness occupies 4 bits. -/

private def entry (i : ℕ) : ℕ :=
  (0x706071403120100110011002614030201302010084736291403022110032211001302413020110043322110006887463824130221100201100120100302312012013020160904030231201 >>> (4*i)) % 16

private def tested (p : ℕ) : Prop := 2 ≤ p ∧ Nat.Coprime p p.sqrt.factorial

private instance (p : ℕ) : Decidable (tested p) := by unfold tested; infer_instance

private theorem primeTest {p : ℕ} (h : tested p) : p.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, ?_⟩
  intro d hd hd' hdv
  have f := Nat.dvd_gcd hdv (Nat.dvd_factorial (by omega) hd')
  rw [Nat.coprime_iff_gcd_eq_one.mp h.2] at f
  have := Nat.eq_one_of_dvd_one f
  omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem checkTable : ∀ i : Fin 150,
    let n := 1251 + i.val
    let j := entry i.val
    2*j < n ∧ tested (6*j+5) ∧ tested (6*(n-2*j-1)+1) := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA103151_conjecture_R1_H2_R3_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu _ _
  have h := checkTable ⟨n - 1251, by omega⟩
  dsimp only at h
  rw [show 1251 + (n-1251) = n by omega] at h
  have hj := h.1
  exact ⟨(entry (n-1251)), n-2*(entry (n-1251))-1, by omega, primeTest h.2.1, primeTest h.2.2⟩
