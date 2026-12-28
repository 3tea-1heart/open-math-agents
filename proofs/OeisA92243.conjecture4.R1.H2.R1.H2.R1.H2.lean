import OMAReductions.R_OeisA92243_conjecture4_R1_H2_R1_H2_R1
import Mathlib

-- Step OeisA92243.conjecture4.R1.H2.R1.H2.R1.H2
-- Credit: @SultanovIlnur
-- Induction on T: give each new t a fresh prime q > D, M, and glue the residue -t mod q by CRT.

theorem OMA.solution : OMA.R_OeisA92243_conjecture4_R1_H2_R1_H2_R1.H2 := by
  intro D T
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨1, 0, one_pos, fun t ht => by simp at ht, fun q hq hd => ?_⟩
    exact absurd (Nat.le_of_dvd one_pos hd) (by have := hq.two_le; omega)
  | @insert t T ht ih =>
    obtain ⟨M, b, hM, h1, h2⟩ := ih
    obtain ⟨q, hqge, hq⟩ := Nat.exists_infinite_primes (D + M + 1)
    have hcop : Nat.Coprime M q := by
      rw [Nat.coprime_comm, hq.coprime_iff_not_dvd]
      intro hdvd
      have := Nat.le_of_dvd hM hdvd
      omega
    let k := Nat.chineseRemainder hcop b ((q - t % q) % q)
    have hk1 : (k : ℕ) ≡ b [MOD M] := k.2.1
    have hk2 : (k : ℕ) ≡ (q - t % q) % q [MOD q] := k.2.2
    have hqt : q ∣ (k : ℕ) + t := by
      have e1 : (k : ℕ) % q = ((q - t % q) % q) % q := hk2
      have ht' : t % q < q := Nat.mod_lt _ hq.pos
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, e1, Nat.mod_mod]
      rcases Nat.eq_zero_or_pos (t % q) with h0 | hpos
      · rw [h0]
        simp
      · rw [Nat.mod_eq_of_lt (by omega : q - t % q < q), Nat.sub_add_cancel ht'.le, Nat.mod_self]
    refine ⟨M * q, k, Nat.mul_pos hM hq.pos, ?_, ?_⟩
    · intro t' ht'
      rcases Finset.mem_insert.mp ht' with rfl | ht'
      · exact ⟨q, hq, dvd_mul_left q M, hqt⟩
      · obtain ⟨q', hq', hq'M, hq'b⟩ := h1 t' ht'
        refine ⟨q', hq', dvd_mul_of_dvd_left hq'M q, ?_⟩
        have hm : (k : ℕ) + t' ≡ b + t' [MOD q'] := (hk1.of_dvd hq'M).add_right t'
        exact (hm.dvd_iff dvd_rfl).mpr hq'b
    · intro q' hq' hdvd
      rcases (Nat.Prime.dvd_mul hq').mp hdvd with hdM | hdq
      · obtain ⟨hD, t', ht', hb⟩ := h2 q' hq' hdM
        refine ⟨hD, t', Finset.mem_insert_of_mem ht', ?_⟩
        have hm : (k : ℕ) + t' ≡ b + t' [MOD q'] := (hk1.of_dvd hdM).add_right t'
        exact (hm.dvd_iff dvd_rfl).mpr hb
      · have hqq : q' = q := (Nat.prime_dvd_prime_iff_eq hq' hq).mp hdq
        subst hqq
        exact ⟨by omega, t, Finset.mem_insert_self t T, hqt⟩
