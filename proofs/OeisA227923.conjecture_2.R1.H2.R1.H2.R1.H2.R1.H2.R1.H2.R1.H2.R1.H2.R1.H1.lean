import OMAReductions.R_OeisA227923_conjecture_2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Choose a positive split with distinct parts and twin primes around six times its second part. Fields are read from least to most significant,
starting with input 2355. Each witness occupies 8 bits. -/

private def entry (i : ℕ) : ℕ :=
  (0x48aa464a16483c136d466b0f0ea95272af0963076d050431022f282731aa2af02827202a1e1d272820aa1e1d16203c131d1e160f0e132a1628090e071305040902071e05043c0278050405021e022778310f0e4a162055091d072705047c0216af0913071d05040e02525516093c073c05040f02eb28274809460763050455021d282728273155168720131e1d1e0f0e2f2a87160916 >>> (8*i)) % 256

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
    let n := 2355 + i.val
    let j := entry i.val
    1 < j ∧ j + 1 < n ∧ j ≠ n-j ∧ tested (6*j-1) ∧ tested (12*j-1) ∧
    tested (6*(n-j)-1) ∧ tested (6*(n-j)+1) := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA227923_conjecture_2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu _ _
  have h := checkTable ⟨n - 2355, by omega⟩
  dsimp only at h
  rw [show 2355 + (n-2355) = n by omega] at h
  obtain ⟨ha,hb,hc,hd,he,hf,hg⟩ := h
  exact ⟨(entry (n-2355)), n-(entry (n-2355)), ha, by omega, hc, by omega, primeTest hd, primeTest he, primeTest hf, primeTest hg⟩
