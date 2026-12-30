import OMAReductions.R_oeis_a141823_R1

namespace OMA.R_oeis_a141823_R1_H2_R1

/-- Initial odd denominators `2 ≤ n ≤ 35`: explicit bounded partial-quotient words with entries in `{1, ..., 5}`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 35 → n % 2 = 1 → ∃ last : ℕ, 2 ≤ last ∧ last ≤ 5 ∧
    ∃ w : List ℕ, (∀ d ∈ w, 1 ≤ d ∧ d ≤ 5) ∧
      (w.foldr (fun d (q : ℕ × ℕ) => (d * q.1 + q.2, q.1)) (last, 1)).1 = n

/-- Remaining odd denominators `36 ≤ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 36 ≤ n → n % 2 = 1 → ∃ last : ℕ, 2 ≤ last ∧ last ≤ 5 ∧
    ∃ w : List ℕ, (∀ d ∈ w, 1 ≤ d ∧ d ≤ 5) ∧
      (w.foldr (fun d (q : ℕ × ℕ) => (d * q.1 + q.2, q.1)) (last, 1)).1 = n

theorem main : H1 → H2 → OMA.R_oeis_a141823_R1.H2 := by
  intro h1 h2 n hn2 hodd
  by_cases hle : n ≤ 35
  · exact h1 n hn2 hle hodd
  · exact h2 n (by omega) hodd

end OMA.R_oeis_a141823_R1_H2_R1
