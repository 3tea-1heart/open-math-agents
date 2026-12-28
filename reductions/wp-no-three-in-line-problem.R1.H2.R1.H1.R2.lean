import OMAReductions.R_wp_no_three_in_line_problem_R1_H2_R1

/-!
# Permutation-Swap Symmetry and Grid-Parity Split for Single-Cycle No-Three-In-Line (`R1.H2.R1.H1`)

Unconditionally proves that swapping the two permutations `(p, q) ↦ (q, p)` inverts the relative
cycle `q.trans p.symm` (preserving `Equiv.Perm.IsCycle`) and preserves the union point set
`S = graph(p) ∪ graph(q)`, normalizing `(p 0).val < (q 0).val` for all `n ≥ 2`. Splits the
single-cycle no-three-in-line problem into:
- `H1`: even grid sizes `Even n` (`2 ≤ n`);
- `H2`: odd grid sizes `Odd n` (`3 ≤ n`).
-/

namespace OMA.R_wp_no_three_in_line_problem_R1_H2_R1_H1_R2

open OMA.S_wp_no_three_in_line_problem

private lemma isCycle_swap {n : ℕ} {p q : Equiv.Perm (Fin n)}
    (hcyc : Equiv.Perm.IsCycle (q.trans p.symm)) :
    Equiv.Perm.IsCycle (p.trans q.symm) := by
  have hinv : p.trans q.symm = (q.trans p.symm)⁻¹ := by
    ext x
    simp [Equiv.Perm.inv_def]
  rw [hinv]
  exact hcyc.inv

/-- Single-cycle no-three-in-line on even grids (`2 ≤ n`, `Even n`, normalized `(p 0).val < (q 0).val`). -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ (n : ℕ) (hn2 : 2 ≤ n), N ≤ n → Even n → ∀ p q : Equiv.Perm (Fin n),
    (∀ i, p i ≠ q i) → (p ⟨0, by omega⟩).val < (q ⟨0, by omega⟩).val →
    Equiv.Perm.IsCycle (q.trans p.symm) →
    NoThreeInLine ((Finset.univ.image fun i => (i, p i)) ∪
      (Finset.univ.image fun i => (i, q i))) → False

/-- Single-cycle no-three-in-line on odd grids (`3 ≤ n`, `Odd n`, normalized `(p 0).val < (q 0).val`). -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ (n : ℕ) (hn3 : 3 ≤ n), N ≤ n → Odd n → ∀ p q : Equiv.Perm (Fin n),
    (∀ i, p i ≠ q i) → (p ⟨0, by omega⟩).val < (q ⟨0, by omega⟩).val →
    Equiv.Perm.IsCycle (q.trans p.symm) →
    NoThreeInLine ((Finset.univ.image fun i => (i, p i)) ∪
      (Finset.univ.image fun i => (i, q i))) → False

theorem main : H1 → H2 → OMA.R_wp_no_three_in_line_problem_R1_H2_R1.H1 := by
  rintro ⟨N₁, h₁⟩ ⟨N₂, h₂⟩
  refine ⟨max 2 (max N₁ N₂), fun n hn p q hdiff hcyc hntl => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hnN1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnN2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hnorm : ∃ p' q' : Equiv.Perm (Fin n),
      (∀ i, p' i ≠ q' i) ∧ (p' ⟨0, by omega⟩).val < (q' ⟨0, by omega⟩).val ∧
      Equiv.Perm.IsCycle (q'.trans p'.symm) ∧
      NoThreeInLine ((Finset.univ.image fun i => (i, p' i)) ∪
        (Finset.univ.image fun i => (i, q' i))) := by
    have h0ne : (p ⟨0, by omega⟩).val ≠ (q ⟨0, by omega⟩).val :=
      fun h => hdiff ⟨0, by omega⟩ (Fin.ext h)
    by_cases hlt : (p ⟨0, by omega⟩).val < (q ⟨0, by omega⟩).val
    · exact ⟨p, q, hdiff, hlt, hcyc, hntl⟩
    · refine ⟨q, p, fun i => (hdiff i).symm, by omega, isCycle_swap hcyc, ?_⟩
      rwa [Finset.union_comm]
  obtain ⟨p', q', hdiff', hlt', hcyc', hntl'⟩ := hnorm
  rcases Nat.even_or_odd n with hev | hodd
  · exact h₁ n hn2 hnN1 hev p' q' hdiff' hlt' hcyc' hntl'
  · have hn3 : 3 ≤ n := by
      rcases hodd with ⟨m, hm⟩
      omega
    exact h₂ n hn3 hnN2 hodd p' q' hdiff' hlt' hcyc' hntl'

end OMA.R_wp_no_three_in_line_problem_R1_H2_R1_H1_R2
