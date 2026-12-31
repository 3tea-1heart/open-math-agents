import OMAReductions.R_OeisA218656_conjecture_2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Each table entry gives the smaller summand in a split of 2n + 1 with prime square sum. Fields are read from least to most significant,
starting with input 3021. Each witness occupies 6 bits. -/

private def entry (i : ℕ) : ℕ :=
  (0x512885063050c82853011480811c814544224509008434208934608118a14918110b1c613104c04178808208304a0446434d108f14e0821410850c50c204334a1010450c20441031c51040441813411010880440860c14c21033d1046103145085645087106810084042142388081108 >>> (6*i)) % 64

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
    let n := 3021 + i.val
    let j := entry i.val
    1 ≤ j ∧ j ≤ n ∧ tested (j^2 + (2*n+1-j)^2) := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA218656_conjecture_2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu _
  have h := checkTable ⟨n - 3021, by omega⟩
  dsimp only at h
  rw [show 3021 + (n-3021) = n by omega] at h
  exact ⟨(entry (n-3021)), h.1, h.2.1, primeTest h.2.2⟩
