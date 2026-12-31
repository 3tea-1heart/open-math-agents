import OMAReductions.R_OeisA227923_conjecture_3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Store the first positive part of each split and recover the other by subtraction. All four prime conditions are checked together. Fields are read from least to most significant,
starting with input 5201. Each witness occupies 10 bits. -/

private def entry (i : ℕ) : ℕ :=
  (0x1c48014041c802004871546d1b4521ac3c0c47c0bc871b84a18c2a1482809c720bc7811863128201201e0746b148520f07818c161b81e04c4a0bc4803c0e1b4161ac280243101c2f01404148020041e0242701c48014040c4020044a04c1d0582a03c0e09c2f0580f0241301c2001404038020040501009008010780501273008010380e0582009c090240701c0501004008010040904c07078050100e008010381e0247f01c09014043c8020040f008010140403c020040501005 >>> (10*i)) % 1024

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
    let n := 5201 + i.val
    let j := entry i.val
    0 < j ∧ j < n ∧ tested (6*j-1) ∧ tested (12*j-1) ∧
    tested (6*(n-j)+1) ∧ tested (6*(n-j)+5) := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA227923_conjecture_3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu _
  have h := checkTable ⟨n - 5201, by omega⟩
  dsimp only at h
  rw [show 5201 + (n-5201) = n by omega] at h
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := h
  exact ⟨(entry (n-5201)), n-(entry (n-5201)), ha, by omega, by omega, primeTest hc, primeTest hd, primeTest he, primeTest hf⟩
