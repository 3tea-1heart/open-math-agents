import OMAReductions.R_OeisA105020_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! The table supplies the first index. The second is fixed by the required sum. Fields are read from least to most significant,
starting with input 1251. Each witness occupies 5 bits. -/

private def entry (i : ℕ) : ℕ :=
  (0xc410001208052040120804080c4100b60902020405084020256520401100a4080ac0904010020504c4100253044000422010402080620800310400040200040100241002620800010400842200001080013044001882004820042410024 >>> (5*i)) % 32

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
    j+2 ≤ 2*n ∧ j < 2*n-j-2 ∧ tested (6*j+7) ∧ tested (6*(2*n-j-2)+7) := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA105020_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu _ _
  have h := checkTable ⟨n - 1251, by omega⟩
  dsimp only at h
  rw [show 1251 + (n-1251) = n by omega] at h
  have hj := h.1
  exact ⟨(entry (n-1251)), 2*n-(entry (n-1251))-2, by omega, h.2.1, primeTest h.2.2.1, primeTest h.2.2.2⟩
