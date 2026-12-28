import OMAReductions.R_wp_hilbert_s_fifteenth_problem_R1

/-!
A constructible exceptional locus and density of good tuples suffice.
Use one good test point per principal open, not one test point for
every tuple of flags. Keep finiteness in the predicate even at count zero.
-/

namespace OMA.R_wp_hilbert_s_fifteenth_problem_R1_H2_R2
open MvPolynomial OMA.S_wp_hilbert_s_fifteenth_problem

/-- The bad locus relative to invertible tuples is a finite union of
intersections of a principal open with a common zero set.
Empty opens can be discarded. -/
def H1 : Prop :=
  ∀ (n k m : ℕ), 2 ≤ k → k + 2 ≤ n →
    ∀ lam : Fin m → Fin k → ℕ, (∀ j, InBox n k (lam j)) →
    ∑ j, ∑ i, lam j i = k * (n - k) →
    let good := fun g : Fin m → Matrix (Fin n) (Fin n) ℂ =>
      let S := {V : Submodule ℂ (Fin n → ℂ) |
        Module.finrank ℂ V = k ∧ ∀ j, SchubertCond k (lam j) (g j) V}
      S.Finite ∧ (S.ncard : ℤ) = schubertNumber n k m lam
    ∃ (r : ℕ) (Q : Fin r → MvPolynomial (Fin m × Fin n × Fin n) ℂ)
        (E : Fin r → Set (MvPolynomial (Fin m × Fin n × Fin n) ℂ)),
      (∀ i, Q i ≠ 0) ∧
      ∀ g : Fin m → Matrix (Fin n) (Fin n) ℂ, (∀ j, (g j).det ≠ 0) →
        (¬ good g ↔ ∃ i, eval (fun t : Fin m × Fin n × Fin n => g t.1 t.2.1 t.2.2) (Q i) ≠ 0 ∧
          ∀ p ∈ E i, eval (fun t : Fin m × Fin n × Fin n => g t.1 t.2.1 t.2.2) p = 0)

/-- Every principal open given by a nonzero polynomial meets the good locus. -/
def H2 : Prop :=
  ∀ (n k m : ℕ), 2 ≤ k → k + 2 ≤ n →
    ∀ lam : Fin m → Fin k → ℕ, (∀ j, InBox n k (lam j)) →
    ∑ j, ∑ i, lam j i = k * (n - k) →
    let good := fun g : Fin m → Matrix (Fin n) (Fin n) ℂ =>
      let S := {V : Submodule ℂ (Fin n → ℂ) |
        Module.finrank ℂ V = k ∧ ∀ j, SchubertCond k (lam j) (g j) V}
      S.Finite ∧ (S.ncard : ℤ) = schubertNumber n k m lam
    ∀ Q : MvPolynomial (Fin m × Fin n × Fin n) ℂ, Q ≠ 0 →
      ∃ g : Fin m → Matrix (Fin n) (Fin n) ℂ, (∀ j, (g j).det ≠ 0) ∧
        eval (fun t : Fin m × Fin n × Fin n => g t.1 t.2.1 t.2.2) Q ≠ 0 ∧ good g

theorem main : H1 → H2 → OMA.R_wp_hilbert_s_fifteenth_problem_R1.H2 := by
  classical
  intro pieces dense n k m hk hn lam box total
  obtain ⟨r,Q,E,nz,cover⟩ := pieces n k m hk hn lam box total
  have pick (i : Fin r) : ∃ p ∈ E i, p ≠ 0 := by
    obtain ⟨g,inv,hit,good⟩ := dense n k m hk hn lam box total (Q i) (nz i)
    by_contra none
    refine (cover g inv).mpr ⟨i,hit,?_⟩ good
    intro p hp
    have zero : p = 0 := by
      by_contra h
      exact none ⟨p,hp,h⟩
    rw [zero,map_zero]
  choose P mem nonzero using pick
  refine ⟨∏ i, P i, Finset.prod_ne_zero_iff.mpr (fun i _ => nonzero i), ?_⟩
  intro g inv outside
  by_contra bad
  obtain ⟨i,_,vanish⟩ := (cover g inv).mp bad
  rw [map_prod] at outside
  exact (Finset.prod_ne_zero_iff.mp outside i (Finset.mem_univ i)) (vanish (P i) (mem i))

end OMA.R_wp_hilbert_s_fifteenth_problem_R1_H2_R2
