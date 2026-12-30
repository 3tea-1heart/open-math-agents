import OMAReductions.R_oeis_a100952_R1_H2_R1_H2_R1

-- Step oeis-a100952.R1.H2.R1.H2.R1.H1
-- Credit: @oneski

/-!
Index by the two primes p and t instead of n. Since p ≥ 2 and n ≤ 600,
we have t ≤ 200. Five candidate values of q suffice on this rectangle,
even without the restrictions on the smaller prime divisors of n.
-/

-- Adapted from the lower range certificate all_ok.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2607008ea4c5c0fc1a0a86f1c1205dac8ed08fe2/proofs/oeis-a100952.R1.H2.R1.H1.lean#L6-L14 (via LTS Wiki)
private theorem smallWitness :
    ∀ p : Fin 6, p.val.Prime → ∀ t : Fin 201,
      let n := (p.val + 1) * t.val
      300 < n → n ≤ 600 → t.val.Prime → (n - p.val * p.val).Prime →
      ∃ q ∈ ([5, 7, 11, 13, 19] : List ℕ), q.Prime ∧ (n - p.val * q).Prime ∧
        q ≠ p.val ∧ q ≠ t.val ∧ p.val * q ≤ n := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a100952_R1_H2_R1_H2_R1.H1 := by
  intro n p lo hi _ _ hp hp5 _ _ s t hs ht hns hnt
  have ht3 : 3 * t ≤ n := by
    rw [hnt]
    exact Nat.mul_le_mul_right t (by have := hp.two_le; omega)
  have hs' : (n - p * p).Prime := by
    rwa [show n - p * p = s by omega]
  clear hns
  subst n
  obtain ⟨q, _, hq, hr, hqp, hqt, hpq⟩ :=
    smallWitness ⟨p, by omega⟩ hp ⟨t, by omega⟩ lo hi ht hs'
  exact ⟨q, (p + 1) * t - p * q, hq, hr, hqp, hqt, (Nat.add_sub_of_le hpq).symm⟩
