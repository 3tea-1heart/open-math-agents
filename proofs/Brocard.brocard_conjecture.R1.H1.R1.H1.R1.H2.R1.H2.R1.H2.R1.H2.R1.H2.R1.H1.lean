import OMAReductions.R_Brocard_brocard_conjecture_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! For even x the table gives j for an odd offset from the square. Fields are read from least to most significant,
starting with input 1714. Each witness occupies 5 bits. -/

private def entry (i : ℕ) : ℕ :=
  (0x40000700402070000240d0300e01004014070180601c0a000090640b000160080100c0200c010240403c0001c0000c0100003060040140000c0300c000300c03c0b00006030040100301c0402003000020040100c0700c02018060000a >>> (5*i)) % 32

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
    let n := 1714 + i.val
    let j := entry i.val
    n % 2 = 0 → 2*j+1 < n ∧ tested (n^2+(2*j+1)) := by
  decide +kernel

theorem OMA.solution : OMA.R_Brocard_brocard_conjecture_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu hp
  have h := checkTable ⟨n - 1714, by omega⟩
  dsimp only at h
  rw [show 1714 + (n-1714) = n by omega] at h
  specialize h (Nat.even_iff.mp hp)
  exact ⟨(entry (n-1714)), h.1, primeTest h.2⟩
