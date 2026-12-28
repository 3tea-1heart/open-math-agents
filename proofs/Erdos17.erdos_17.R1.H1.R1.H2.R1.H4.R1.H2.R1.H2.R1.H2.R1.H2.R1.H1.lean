import OMAReductions.R_Erdos17_erdos_17_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Store the smaller prime in a pair with difference 2n. Fields are read from least to most significant,
starting with input 12901. Each witness occupies 7 bits. -/

private def entry (i : ℕ) : ℕ :=
  (0x38d06143911634b9106143a51634f912694ba95674f830a1e18b1a0c287862c6830a1e7830a0c2871a2c69306141830a1c58b1a448830a1cf8b1a0c2874a2c6ab224c1850ef41850614383061438b16341850e0c2873a2c1850e4c58d3e0c2872e2c69d220c287061439f1635291260c1850e0c287222c697224ce97061439f1635291 >>> (7*i)) % 128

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
    let n := 12901 + i.val
    let j := entry i.val
    tested j ∧ tested (2*n+j) := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos17_erdos_17_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu
  have h := checkTable ⟨n - 12901, by omega⟩
  dsimp only at h
  rw [show 12901 + (n-12901) = n by omega] at h
  exact ⟨(entry (n-12901)), primeTest h.1, primeTest h.2⟩
