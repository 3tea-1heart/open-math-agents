import OMAReductions.R_Brocard_brocard_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! For odd x the table gives j for a positive even offset from the square. Fields are read from least to most significant,
starting with input 1714. Each witness occupies 6 bits. -/

private def entry (i : ℕ) : ℕ :=
  (0x6801800c00802000802003803001001802400403c03801401400c00402008c02002001401002c0200140a400800401800c02c00c02401002c01800802400c01402c02400800c02c01401800802802400800800802000403002002c02c02000406c02402000c03801c00801402003c00c0 >>> (6*i)) % 64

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
    n % 2 = 1 → 0 < j ∧ 2*j < n ∧ tested (n^2+2*j) := by
  decide +kernel

theorem OMA.solution : OMA.R_Brocard_brocard_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu hp
  have h := checkTable ⟨n - 1714, by omega⟩
  dsimp only at h
  rw [show 1714 + (n-1714) = n by omega] at h
  specialize h (Nat.odd_iff.mp hp)
  exact ⟨(entry (n-1714)), h.1, h.2.1, primeTest h.2.2⟩
