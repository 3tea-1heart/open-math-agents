import OMAReductions.R_oeis_a281292_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Choose a small offset d so that the two squares sum to a prime. Fields are read from least to most significant,
starting with input 251. Each witness occupies 5 bits. -/

private def entry (i : ℕ) : ℕ :=
  (0x241d0a4288e4492227b8282903478a629d1e60a8a2588282d02a6c82298a2e >>> (5*i)) % 32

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
private theorem checkTable : ∀ i : Fin 50,
    let n := 251 + i.val
    let j := entry i.val
    j < n ∧ tested (n^2 + j^2) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a281292_R1_H2_R1_H2_R1.H1 := by
  intro n hu hl
  have h := checkTable ⟨n - 251, by omega⟩
  dsimp only at h
  rw [show 251 + (n-251) = n by omega] at h
  exact ⟨(entry (n-251)), h.1, primeTest h.2⟩
