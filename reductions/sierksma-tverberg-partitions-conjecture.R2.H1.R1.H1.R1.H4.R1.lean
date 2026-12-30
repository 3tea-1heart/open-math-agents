import OMAReductions.R_sierksma_tverberg_partitions_conjecture_R2_H1_R1_H1_R1

/-!
Bisect H4 at r = 150.
-/

namespace OMA.R_sierksma_tverberg_partitions_conjecture_R2_H1_R1_H1_R1_H4_R1

open OMA.S_sierksma_tverberg_partitions_conjecture

def H1 : Prop :=
  ∀ r : ℕ, r ≤ 150 → 3 ≤ r →
    let n := (r - 1) * (2 + 1) + 1
    let D (q : Fin n → ℚ × ℚ) (i j k : Fin n) :=
      ((q j).1 - (q i).1) * ((q k).2 - (q i).2) -
        ((q j).2 - (q i).2) * ((q k).1 - (q i).1)
    let L (q : Fin n → ℚ × ℚ) (a b c d u v : Fin n) :=
      D q c d b * D q u v a - D q c d a * D q u v b
    let regular (q : Fin n → ℚ × ℚ) :=
      (∀ e : Fin 3 ↪ Fin n, D q (e 0) (e 1) (e 2) ≠ 0) ∧
      (∀ e : Fin 6 ↪ Fin n, L q (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) ≠ 0)
    let turns (q : Fin n → ℚ × ℚ) := fun i j k => decide (0 < D q i j k)
    let sides (q : Fin n → ℚ × ℚ) := fun a b c d u v => decide (0 < L q a b c d u v)
    let triangle (f : Fin n → Fin n → Bool) (b : Finset (Fin n)) :=
      ∃ i j k, b = {i,j,k} ∧ f i j ∧ f j k ∧ f k i
    let covers (t : Fin n → Fin n → Fin n → Bool)
        (s : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Bool) :
        Set (Finset (Finset (Fin n))) :=
      {B | B.card = r ∧ (∀ u : Fin n, ∃! b, b ∈ B ∧ u ∈ b) ∧
        ((∃ p, {p} ∈ B ∧ ∀ b ∈ B, b = {p} ∨ triangle (fun i j => t i j p) b) ∨
         (∃ a b c d, {a,b} ∈ B ∧ {c,d} ∈ B ∧
            t c d b ∧ t d c a ∧ t a b c ∧ t b a d ∧
            ∀ w ∈ B, w = {a,b} ∨ w = {c,d} ∨ triangle (s a b c d) w))}
    ∀ t s, (∃ q, regular q ∧ t = turns q ∧ s = sides q) →
      (r - 1).factorial ^ 2 ≤ Set.ncard (covers t s)

def H2 : Prop :=
  ∀ r : ℕ, 150 < r → r ≤ 300 → 3 ≤ r →
    let n := (r - 1) * (2 + 1) + 1
    let D (q : Fin n → ℚ × ℚ) (i j k : Fin n) :=
      ((q j).1 - (q i).1) * ((q k).2 - (q i).2) -
        ((q j).2 - (q i).2) * ((q k).1 - (q i).1)
    let L (q : Fin n → ℚ × ℚ) (a b c d u v : Fin n) :=
      D q c d b * D q u v a - D q c d a * D q u v b
    let regular (q : Fin n → ℚ × ℚ) :=
      (∀ e : Fin 3 ↪ Fin n, D q (e 0) (e 1) (e 2) ≠ 0) ∧
      (∀ e : Fin 6 ↪ Fin n, L q (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) ≠ 0)
    let turns (q : Fin n → ℚ × ℚ) := fun i j k => decide (0 < D q i j k)
    let sides (q : Fin n → ℚ × ℚ) := fun a b c d u v => decide (0 < L q a b c d u v)
    let triangle (f : Fin n → Fin n → Bool) (b : Finset (Fin n)) :=
      ∃ i j k, b = {i,j,k} ∧ f i j ∧ f j k ∧ f k i
    let covers (t : Fin n → Fin n → Fin n → Bool)
        (s : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Bool) :
        Set (Finset (Finset (Fin n))) :=
      {B | B.card = r ∧ (∀ u : Fin n, ∃! b, b ∈ B ∧ u ∈ b) ∧
        ((∃ p, {p} ∈ B ∧ ∀ b ∈ B, b = {p} ∨ triangle (fun i j => t i j p) b) ∨
         (∃ a b c d, {a,b} ∈ B ∧ {c,d} ∈ B ∧
            t c d b ∧ t d c a ∧ t a b c ∧ t b a d ∧
            ∀ w ∈ B, w = {a,b} ∨ w = {c,d} ∨ triangle (s a b c d) w))}
    ∀ t s, (∃ q, regular q ∧ t = turns q ∧ s = sides q) →
      (r - 1).factorial ^ 2 ≤ Set.ncard (covers t s)

theorem main : H1 → H2 → OMA.R_sierksma_tverberg_partitions_conjecture_R2_H1_R1_H1_R1.H4 := by
  intro h1 h2 r hhi
  by_cases h : r ≤ 150
  · exact h1 r h
  · exact h2 r (Nat.lt_of_not_ge h) hhi

end OMA.R_sierksma_tverberg_partitions_conjecture_R2_H1_R1_H1_R1_H4_R1
