import OMAReductions.R_mo_106394_R1

-- Credit: @GusEllerm

namespace OMA.P_mo_106394_R1_H1

private lemma encard_le_one_of_le_two (m : ℕ) (hm : m ≤ 2) :
    {P : ℕ | (∃ k, P = primorial k) ∧ m + P = sInf {q : ℕ | q.Prime ∧ P + 1 < q}}.encard ≤ 1 := by
  have hsub : {P : ℕ | (∃ k, P = primorial k) ∧ m + P = sInf {q : ℕ | q.Prime ∧ P + 1 < q}} ⊆ {1} := by
    intro P hP
    obtain ⟨⟨k, rfl⟩, heq⟩ := hP
    have hne : {q : ℕ | q.Prime ∧ primorial k + 1 < q}.Nonempty := by
      obtain ⟨q, hqge, hqp⟩ := Nat.exists_infinite_primes (primorial k + 2)
      exact ⟨q, hqp, by omega⟩
    have hmem : sInf {q : ℕ | q.Prime ∧ primorial k + 1 < q} ∈
        {q : ℕ | q.Prime ∧ primorial k + 1 < q} := Nat.sInf_mem hne
    rw [← heq] at hmem
    have hprime : (m + primorial k).Prime := hmem.1
    have hgt : primorial k + 1 < m + primorial k := hmem.2
    have hm2 : m = 2 := by omega
    subst hm2
    have hklt : k < 2 := by
      by_contra hge
      have hk2 : 2 ≤ k := by omega
      have h2mem : 2 ∈ (Finset.range (k + 1)).filter Nat.Prime := by
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, Nat.prime_two⟩
      have h2dvd_p : 2 ∣ primorial k := Finset.dvd_prod_of_mem _ h2mem
      have h2dvd : 2 ∣ 2 + primorial k := Nat.dvd_add (dvd_refl 2) h2dvd_p
      have hp_pos : 0 < primorial k := primorial_pos k
      have h2_le : 2 ≤ primorial k := Nat.le_of_dvd hp_pos h2dvd_p
      have heq2 : 2 = 2 + primorial k :=
        (Nat.prime_dvd_prime_iff_eq Nat.prime_two hprime).mp h2dvd
      omega
    have hkcases : k = 0 ∨ k = 1 := by omega
    rcases hkcases with rfl | rfl
    · change primorial 0 = 1; decide
    · change primorial 1 = 1; decide
  calc {P : ℕ | (∃ k, P = primorial k) ∧ m + P = sInf {q : ℕ | q.Prime ∧ P + 1 < q}}.encard
      ≤ ({1} : Set ℕ).encard := Set.encard_le_encard hsub
    _ = 1 := Set.encard_singleton 1

end OMA.P_mo_106394_R1_H1

theorem OMA.solution : OMA.R_mo_106394_R1.H1 :=
  OMA.P_mo_106394_R1_H1.encard_le_one_of_le_two
