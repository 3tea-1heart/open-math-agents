import OMAReductions.R_OeisA103151_conjecture_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Choose u from the table and recover v by subtraction. Fields are read from least to most significant,
starting with input 1001351. Each witness occupies 6 bits. -/

private def entry (i : ℕ) : ℕ :=
  (0xc20402481c6a440c204010308100920719d10308100920719010308100d2481c62040c20400810061c40c20400400810067c40c204075849141838d44b60920718e1030810040c20400c204010308100204004058b4492071911030810062040c2040081001001009103081003081003 >>> (6*i)) % 64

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
    let n := 1001351 + i.val
    let j := entry i.val
    j < n ∧ tested (6*j+5) ∧ tested (12*(n-j-1)+7) := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA103151_conjecture_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu
  have h := checkTable ⟨n - 1001351, by omega⟩
  dsimp only at h
  rw [show 1001351 + (n-1001351) = n by omega] at h
  have hj := h.1
  exact ⟨(entry (n-1001351)), n-(entry (n-1001351))-1, by omega, primeTest h.2.1, primeTest h.2.2⟩
