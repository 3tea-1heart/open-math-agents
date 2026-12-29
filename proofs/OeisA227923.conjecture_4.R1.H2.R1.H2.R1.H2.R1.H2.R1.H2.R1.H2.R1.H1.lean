import OMAReductions.R_OeisA227923_conjecture_4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Store the first positive part of each split and recover the other by subtraction. All four prime conditions are checked together. Fields are read from least to most significant,
starting with input 2202. Each witness occupies 9 bits. -/

private def entry (i : ℕ) : ℕ :=
  (0x820010040a0410008021d188582d630984c2c2a078381cf71783c12090381c0a04020080201020bc04012304c27421403c1c0e4c05878090481c0e05020100401008c4122f0384c0a04150080227139acf0093701c4005020740401179b4e4160b0582613099ac1e0e07038a420048240e0702810080200804028709bf0905507838a42f189f012f2039e00a04240080231178bc406d0f074541e0e89dee7f0b0c4501310078260f >>> (9*i)) % 512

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
    let n := 2202 + i.val
    let j := entry i.val
    0 < j ∧ j < n ∧ tested (6*j-1) ∧ tested (12*j-1) ∧
    tested (6*(n-j)-1) ∧ tested (6*(n-j)+5) := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA227923_conjecture_4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu _
  have h := checkTable ⟨n - 2202, by omega⟩
  dsimp only at h
  rw [show 2202 + (n-2202) = n by omega] at h
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := h
  exact ⟨(entry (n-2202)), n-(entry (n-2202)), ha, by omega, by omega, primeTest hc, primeTest hd, primeTest he, primeTest hf⟩
