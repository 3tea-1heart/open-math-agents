import OMAReductions.R_OeisA228425_conjecture_1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! The witness selects a triangular increment with prime output. Fields are read from least to most significant,
starting with input 851. Each witness occupies 7 bits. -/

private def entry (i : ℕ) : ℕ :=
  (0x9830e20617006c78006ac2000820007364c218080000f080018426200030e8c5800600788180c380263c2140870d83180c03c103c0031e00780001c200207c38c261000c163c0089e2c203281098408106070000c000630180002c3841660007080c0080e4c40406002030800203001062f0020003262020706000103010004080058c >>> (7*i)) % 128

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
    let n := 851 + i.val
    let j := entry i.val
    j < 2*n ∧ tested (3*n*(n+1)+1+3*(j*(j+1)/2)) := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA228425_conjecture_1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu
  have h := checkTable ⟨n - 851, by omega⟩
  dsimp only at h
  rw [show 851 + (n-851) = n by omega] at h
  exact ⟨(entry (n-851)), h.1, primeTest h.2⟩
