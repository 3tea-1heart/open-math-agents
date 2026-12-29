import OMAReductions.R_oeis_a263977_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a263977.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a263977.R1.H2.R1.H2.R1.H2.R1
-- Credit: @op200

namespace A263977

-- Every composite in this interval has a prime divisor at most 600.
lemma primeOfCoprime {n : ℕ} (hl : 1 < n) (hu : n < 601 ^ 2)
    (hc : n.Coprime (Nat.factorial 600)) : n.Prime := by
  have h : 600 < n.minFac := (Nat.coprime_factorial_iff (ne_of_gt hl)).mp hc
  by_contra hn
  exact hu.not_ge ((Nat.pow_le_pow_left (show 601 ≤ n.minFac from h) 2).trans
    (Nat.minFac_sq_le_self (by omega) hn))

-- For each even d from 302 to 600, search for p at most 101 in the kernel.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma certificates : ∀ i : Fin 150, ∃ p : Fin 102, p.val.Prime ∧
    let n := (302 + 2 * i.val) ^ 2 + p.val ^ 2
    1 < n ∧ n < 601 ^ 2 ∧ n.Coprime (Nat.factorial 600) := by
  decide +kernel

lemma bounded (d : ℕ) (hl : 300 < d) (hu : d ≤ 600) (he : Even d) :
    ∃ p : ℕ, p.Prime ∧ (d ^ 2 + p ^ 2).Prime := by
  obtain ⟨k, hk⟩ := he
  let i : Fin 150 := ⟨k - 151, by omega⟩
  have hd : 302 + 2 * i.val = d := by
    change 302 + 2 * (k - 151) = d
    omega
  obtain ⟨p, hp, hlo, hhi, hc⟩ := certificates i
  exact ⟨p.val, hp, by rw [← hd]; exact primeOfCoprime hlo hhi hc⟩

end A263977

theorem OMA.solution : OMA.R_oeis_a263977_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro d q hl hu _ he _ _
  exact A263977.bounded d hl hu he
