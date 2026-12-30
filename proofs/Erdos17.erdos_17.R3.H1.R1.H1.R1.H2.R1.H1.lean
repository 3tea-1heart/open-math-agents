import OMAReductions.R_Erdos17_erdos_17_R3_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! The witness j gives a pronic number and a prime remainder. Fields are read from least to most significant,
starting with input 53. Each witness occupies 4 bits. -/

private def entry (i : ℕ) : ℕ :=
  (0x100000100000a0202010000040100040100010003010002010000040202010000070100010003040302040100010000010000010002040100040100010002010000010002010000040100 >>> (4*i)) % 16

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
    let n := 53 + i.val
    let j := entry i.val
    n % 2 = 1 → j*(j+1) ≤ n ∧ tested (n-j*(j+1)) := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos17_erdos_17_R3_H1_R1_H1_R1_H2_R1.H1 := by
  intro n hl hu hp
  have h := checkTable ⟨n - 53, by omega⟩
  dsimp only at h
  rw [show 53 + (n-53) = n by omega] at h
  specialize h (Nat.odd_iff.mp hp)
  exact ⟨(entry (n-53)), n-(entry (n-53))*((entry (n-53))+1), primeTest h.2, (Nat.add_sub_of_le h.1).symm⟩
