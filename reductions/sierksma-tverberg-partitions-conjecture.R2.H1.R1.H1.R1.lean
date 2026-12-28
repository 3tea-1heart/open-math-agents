import OMAReductions.R_sierksma_tverberg_partitions_conjecture_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_sierksma_tverberg_partitions_conjecture_R2_H1_R1_H1_R1

open OMA.S_sierksma_tverberg_partitions_conjecture

-- Regular rational data form a dense set.
def H1 : Prop :=
  ∀ n : ℕ,
    let D (q : Fin n → ℚ × ℚ) (i j k : Fin n) :=
      ((q j).1 - (q i).1) * ((q k).2 - (q i).2) -
        ((q j).2 - (q i).2) * ((q k).1 - (q i).1)
    let L (q : Fin n → ℚ × ℚ) (a b c d u v : Fin n) :=
      D q c d b * D q u v a - D q c d a * D q u v b
    let regular (q : Fin n → ℚ × ℚ) :=
      (∀ e : Fin 3 ↪ Fin n, D q (e 0) (e 1) (e 2) ≠ 0) ∧
      (∀ e : Fin 6 ↪ Fin n, L q (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) ≠ 0)
    let liftQ (q : Fin n → ℚ × ℚ) : Fin n → ℝ × ℝ := fun i => ((q i).1, (q i).2)
    Dense (liftQ '' {q | regular q})

-- The lower bound persists at limits.
def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r →
    let n := (r - 1) * (2 + 1) + 1
    let vec (a : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a.1, a.2]
    let good : Set (Fin n → ℝ × ℝ) :=
      {x | r.factorial * (r - 1).factorial ^ 2 ≤
        Set.ncard (tverbergPartitionSet (r := r) (vec ∘ x))}
    IsClosed good

-- Count all labelings of covers certified by a singleton or a crossing.
def H3 : Prop :=
  ∀ (r n : ℕ) (q : Fin n → ℚ × ℚ),
    let D (q : Fin n → ℚ × ℚ) (i j k : Fin n) :=
      ((q j).1 - (q i).1) * ((q k).2 - (q i).2) -
        ((q j).2 - (q i).2) * ((q k).1 - (q i).1)
    let L (q : Fin n → ℚ × ℚ) (a b c d u v : Fin n) :=
      D q c d b * D q u v a - D q c d a * D q u v b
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
    let liftQ (q : Fin n → ℚ × ℚ) : Fin n → ℝ × ℝ := fun i => ((q i).1, (q i).2)
    let vec (a : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a.1, a.2]
    r.factorial * Set.ncard (covers (turns q) (sides q)) ≤
      Set.ncard (tverbergPartitionSet (r := r) (vec ∘ liftQ q))

-- Only H4 remains. The count uses finite sign tables, no limit cases, real
-- convex hulls, free centers, or permutations of the blocks. Realizability
-- restricts the tables to those from nondegenerate rational data.
def H4 : Prop :=
  ∀ r : ℕ, r ≤ 300 → 3 ≤ r →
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

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_sierksma_tverberg_partitions_conjecture_R2_H1_R1.H1 := by
  intro hd hc hs ht r hr hl x
  let n := (r - 1) * (2 + 1) + 1
  let D (q : Fin n → ℚ × ℚ) (i j k : Fin n) :=
    ((q j).1 - (q i).1) * ((q k).2 - (q i).2) -
      ((q j).2 - (q i).2) * ((q k).1 - (q i).1)
  let L (q : Fin n → ℚ × ℚ) (a b c d u v : Fin n) :=
    D q c d b * D q u v a - D q c d a * D q u v b
  let regular (q : Fin n → ℚ × ℚ) :=
    (∀ e : Fin 3 ↪ Fin n, D q (e 0) (e 1) (e 2) ≠ 0) ∧
    (∀ e : Fin 6 ↪ Fin n, L q (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) ≠ 0)
  let liftQ (q : Fin n → ℚ × ℚ) : Fin n → ℝ × ℝ := fun i => ((q i).1, (q i).2)
  let vec (a : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a.1, a.2]
  let good : Set (Fin n → ℝ × ℝ) :=
    {x | r.factorial * (r - 1).factorial ^ 2 ≤
      Set.ncard (tverbergPartitionSet (r := r) (vec ∘ x))}
  have sub : liftQ '' {q | regular q} ⊆ good := by
    rintro _ ⟨q, hq, rfl⟩
    exact (Nat.mul_le_mul_left _ (ht r hr hl _ _ ⟨q,hq,rfl,rfl⟩)).trans (hs r _ q)
  let y : Fin n → ℝ × ℝ := fun i => (x i 0, x i 1)
  have h : y ∈ good := closure_minimal sub (hc r hl) (hd n y)
  have he : vec ∘ y = x := by
    ext i j
    fin_cases j <;> rfl
  simp only [good, Set.mem_ofPred_eq] at h
  rw [he] at h
  exact h

end OMA.R_sierksma_tverberg_partitions_conjecture_R2_H1_R1_H1_R1
