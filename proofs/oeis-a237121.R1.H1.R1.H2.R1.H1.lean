import OMAReductions.R_oeis_a237121_R1_H1_R1_H2_R1

-- Step oeis-a237121.R1.H1.R1.H2.R1.H1
-- Credit: @oneski

/-!
Only 383, 479 and 503 survive the prime and congruence tests. Their witnesses
are 7, 13 and 7 respectively. Compute both partition numbers by removing
the largest allowed part size and summing over its possible multiplicities.
-/

open OMA.S_oeis_a237121 OMA.R_oeis_a237121_R1

namespace A237121Partitions

/-- Count weight t with part sizes 1 through d and each multiplicity below b. -/
private def ways (b : ℕ) : ℕ → ℕ → ℕ
  | 0, t => if 0 = t then 1 else 0
  | d + 1, t => ∑ j : Fin b, if (d + 1) * j.val ≤ t then
      ways b d (t - (d + 1) * j.val) else 0

private theorem sum_ways (b d t : ℕ) :
    (∑ v : Fin d → Fin b, if (∑ i : Fin d, (i.val + 1) * (v i).val) = t
      then 1 else 0 : ℕ) = ways b d t := by
  induction d generalizing t with
  | zero => rw [Fintype.sum_unique]; simp [ways]
  | succ d ih =>
    rw [ways, ← (Fin.snocEquiv (n := d) (fun _ => Fin b)).sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Fin.sum_univ_castSucc, Fin.snocEquiv_apply, Fin.snoc_castSucc,
      Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
    by_cases h : (d + 1) * j.val ≤ t
    · rw [if_pos h, ← ih]
      apply Finset.sum_congr rfl
      intro v _
      split <;> split <;> omega
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro v _
      exact if_neg (by omega)

-- The imported reduction proves card_eq for the full multiplicity vectors.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2607008ea4c5c0fc1a0a86f1c1205dac8ed08fe2/reductions/oeis-a237121.R1.lean#L67-L105 (via LTS Wiki)
-- Credit: @survexman
private theorem partition_ways (n : ℕ) : partitionNumber n = ways (n + 1) n n := by
  rw [card_eq, Finset.card_filter, sum_ways]

private theorem seven : partitionNumber 7 = 15 := by
  rw [partition_ways]
  decide +kernel

private theorem thirteen : partitionNumber 13 = 101 := by
  rw [partition_ways]
  decide +kernel

private theorem classify : ∀ r : Fin 300, let p := 2 * r.val + 1
    300 < p → p % 8 = 7 → p % 7 ≠ 1 → p % 7 ≠ 2 → p % 7 ≠ 4 →
    r.val.Prime → p.Prime → p = 383 ∨ p = 479 ∨ p = 503 := by
  decide +kernel

end A237121Partitions

open A237121Partitions

theorem OMA.solution : OMA.R_oeis_a237121_R1_H1_R1_H2_R1.H1 := by
  intro p r lo hi hp hr hpr _ h8 h1 h2 h4
  have casesP : p = 383 ∨ p = 479 ∨ p = 503 := by
    subst p
    exact classify ⟨r, by omega⟩ lo h8 h1 h2 h4 hr hp
  rcases casesP with h | h | h
  · rw [h]
    refine ⟨7, by decide, by decide, ?_⟩
    rw [seven]
    unfold IsSquare
    decide +kernel
  · rw [h]
    refine ⟨13, by decide, by decide, ?_⟩
    rw [thirteen]
    unfold IsSquare
    decide +kernel
  · rw [h]
    refine ⟨7, by decide, by decide, ?_⟩
    rw [seven]
    unfold IsSquare
    decide +kernel
