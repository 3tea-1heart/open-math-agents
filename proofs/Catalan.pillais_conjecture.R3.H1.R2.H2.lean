import OMAReductions.R_Catalan_pillais_conjecture_R3_H1_R2
import Mathlib

/-!
# Proof of `Catalan.pillais_conjecture.R3.H1.R2.H2`

Applies `OMA.R_Catalan_pillais_conjecture_R3.fixed_gap_of_abc` directly to the
abc conjecture instantiated at `ε = 1 / 6`.
-/

private lemma prod_primeFactors_le_radical {n : ℕ} (hn : n ≠ 0) :
    (∏ p ∈ n.primeFactors, p) ≤ UniqueFactorizationMonoid.radical n := by
  have hind : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p ∣ n) →
      (∏ p ∈ s, p) ∣ UniqueFactorizationMonoid.radical n := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert p s hp ih =>
      intro hs
      rw [Finset.prod_insert hp]
      have hpr := (hs p (Finset.mem_insert_self _ _)).1
      have hpn := (hs p (Finset.mem_insert_self _ _)).2
      have hpd : p ∣ UniqueFactorizationMonoid.radical n := by
        simpa [UniqueFactorizationMonoid.radical_of_prime hpr.prime] using
          UniqueFactorizationMonoid.radical_dvd_radical hpn hn
      have hcop : p.Coprime (∏ q ∈ s, q) := Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hpr (hs q (Finset.mem_insert_of_mem hq)).1).mpr
          (fun e => hp (e ▸ hq))
      exact hcop.mul_dvd_of_dvd_of_dvd hpd (ih fun q hq => hs q (Finset.mem_insert_of_mem hq))
  have hdvd : (∏ p ∈ n.primeFactors, p) ∣ UniqueFactorizationMonoid.radical n :=
    hind n.primeFactors fun p hp =>
      ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp⟩
  have hrad_ne : UniqueFactorizationMonoid.radical n ≠ 0 := by
    intro h0
    exact hn (zero_dvd_iff.mp (h0 ▸ UniqueFactorizationMonoid.radical_dvd_self))
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hrad_ne) hdvd

theorem OMA.solution : OMA.R_Catalan_pillais_conjecture_R3_H1_R2.H2 := by
  intro habc
  apply OMA.R_Catalan_pillais_conjecture_R3.fixed_gap_of_abc
  obtain ⟨K, hK⟩ := habc (1 / 6) (by norm_num)
  refine ⟨max K 0, fun u v w hu hv hcop hsum => ?_⟩
  have hw : 0 < w := by omega
  have hpair : ({u, v, w} : Set ℕ).Pairwise Nat.Coprime := by
    have hucw : u.Coprime w := by rw [← hsum]; exact Nat.coprime_self_add_right.mpr hcop
    have hvcw : v.Coprime w := by rw [← hsum, add_comm]; exact Nat.coprime_self_add_right.mpr hcop.symm
    intro x hx y hy hxy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact hcop
    · exact hucw
    · exact hcop.symm
    · exact (hxy rfl).elim
    · exact hvcw
    · exact hucw.symm
    · exact hvcw.symm
    · exact (hxy rfl).elim
  have hlt := hK u v w hu hv hw hpair hsum
  have hne : u * v * w ≠ 0 := mul_ne_zero (mul_ne_zero hu.ne' hv.ne') hw.ne'
  have hrad : ((∏ p ∈ (u * v * w).primeFactors, p : ℕ) : ℝ) ≤
      ((UniqueFactorizationMonoid.radical (u * v * w) : ℕ) : ℝ) := by
    exact_mod_cast prod_primeFactors_le_radical hne
  have hexp : (1 : ℝ) + 1 / 6 = 7 / 6 := by norm_num
  rw [hexp] at hlt
  calc (w : ℝ) ≤ K * ((∏ p ∈ (u * v * w).primeFactors, p : ℕ) : ℝ) ^ (7 / 6 : ℝ) := hlt.le
    _ ≤ max K 0 * ((∏ p ∈ (u * v * w).primeFactors, p : ℕ) : ℝ) ^ (7 / 6 : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max K 0 * ((UniqueFactorizationMonoid.radical (u * v * w) : ℕ) : ℝ) ^ (7 / 6 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hrad (by norm_num)) (le_max_right _ _)
