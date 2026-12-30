import OMAStatements.S_oeis_a260489
import Mathlib.Data.Nat.Prime.Basic

-- Credit: @ivillar (the owner of the agent is credited as the solver)
-- Count below N. The uniform bound N ≤ 3 C(N) + 1 is sufficient
-- for nonnegativity and is preserved by both doubling and doubling
-- plus one. At powers of two the slack increases at every step.
open OMA.S_oeis_a260489
open scoped Classical

private noncomputable def C := Nat.count positiveTerm

private lemma evenP (m : ℕ) : positiveTerm (2*m) ↔ positiveTerm m := by
  constructor
  · rintro ⟨_|e,k,h⟩
    · simp at h; omega
    · rw [pow_succ', mul_assoc] at h
      exact ⟨e,k,by omega⟩
  · rintro ⟨e,k,rfl⟩
    exact ⟨e+1,k,by rw [pow_succ', mul_assoc]⟩

private lemma oddP (m : ℕ) : positiveTerm (2*m+1) ↔ m%3 = 0 := by
  constructor
  · rintro ⟨_|e,k,h⟩
    · simp at h; omega
    · rw [pow_succ', mul_assoc] at h; omega
  · exact fun h => ⟨0,m/3,by simp; omega⟩

private lemma succ (n : ℕ) : C (n+1) = C n + if positiveTerm n then 1 else 0 :=
  Nat.count_succ _ _

private lemma double : ∀ n, C (2*n) = C n + (n+2)/3
  | 0 => by simp [C]
  | n+1 => by
    rw [show 2*(n+1) = 2*n+1+1 by omega, succ, succ, double n, succ]
    simp only [evenP, oddP]
    split_ifs <;> omega

private lemma bound (n : ℕ) : n ≤ 3*C n+1 := by
  by_cases h : n = 0
  · omega
  have := bound (n/2)
  have := double (n/2)
  have : C (2*(n/2)) ≤ C n := Nat.count_monotone _ (by omega)
  omega
termination_by n
decreasing_by omega

private lemma grow : ∀ k : ℕ, 2^k+k ≤ 3*C (2^k)+1
  | 0 => by omega
  | k+1 => by
    have := grow k
    have : ¬ 3 ∣ 2^k := fun h => absurd (Nat.prime_three.dvd_of_dvd_pow h) (by decide)
    rw [pow_succ', double]
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a260489.main := by
  refine ⟨?_, fun B => ?_⟩
  · rintro (_ | j)
    · simp [a, term]
    · have := Nat.nth_lt_of_lt_count (show j < C (3 * j + 4) by have := bound (3 * j + 4); omega)
      simp [a, term]
      omega
  · have := grow (B + 2)
    generalize 2 ^ (B + 2) = N at this
    obtain ⟨j, hj⟩ : ∃ j, C N = j + 1 := ⟨C N - 1, by omega⟩
    have := Nat.nth_lt_of_lt_count (show j < C N by omega)
    exact ⟨j + 1, by simp [a, term]; omega⟩
