import OMAReductions.R_oeis_a284918_R1_H2_R1

/-!
Refine H2 at v = 600.
-/

namespace OMA.R_oeis_a284918_R1_H2_R1_H2_R1

open OMA.S_oeis_a284918 Filter

def H1 : Prop :=
  ∀ v n : ℕ, 300 < v → v ≤ 600 → 0 < v →
    (∀ i < n, ∀ j < n, i ≠ j → d (seqList n ++ [v]) i n ≠ d (seqList n) i j) →
    ∃ m : ℕ, n ≤ m ∧ m%2 = n%2 ∧
      (∀ i < m, ∀ j < m, i ≠ j → d (seqList m ++ [v]) i m ≠ d (seqList m) i j) ∧
      Set.InjOn (d (seqList m ++ [v]) m) (Set.Iio m)

def H2 : Prop :=
  ∀ v n : ℕ, 600 < v → 0 < v →
    (∀ i < n, ∀ j < n, i ≠ j → d (seqList n ++ [v]) i n ≠ d (seqList n) i j) →
    ∃ m : ℕ, n ≤ m ∧ m%2 = n%2 ∧
      (∀ i < m, ∀ j < m, i ≠ j → d (seqList m ++ [v]) i m ≠ d (seqList m) i j) ∧
      Set.InjOn (d (seqList m ++ [v]) m) (Set.Iio m)

theorem main : H1 → H2 → OMA.R_oeis_a284918_R1_H2_R1.H2 := by
  intro h1 h2 v n hlo
  by_cases h : v ≤ 600
  · exact h1 v n hlo h
  · exact h2 v n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a284918_R1_H2_R1_H2_R1
