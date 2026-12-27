import OMAStatements.S_neural_code_six_neurons_6max_4
import Mathlib

/-!
An explicit realization in three-space, with coordinates (x, y, z):
U1 = {x + 2y + z < 0}, U2 = {0 < x, 0 < y}, U3 = {-1 < z < 0, 1 < y}, U4 = {0 < y, 0 < z},
U5 = {0 < x, 0 < y + z}, U6 = {0 < x, 0 < z, 0 < y + z}.
The regions U2, U4, U6 form a sunflower whose centre is the open positive octant.
-/

namespace NeuralSixFour

abbrev E := EuclideanSpace ℝ (Fin 3)

/-- An open half-space. -/
def H (a b c d : ℝ) : Set E := {p | a * p 0 + b * p 1 + c * p 2 < d}

lemma H_open (a b c d : ℝ) : IsOpen (H a b c d) :=
  isOpen_lt (by fun_prop) continuous_const

lemma H_convex (a b c d : ℝ) : Convex ℝ (H a b c d) := by
  intro p hp q hq s t hs ht hst
  have h := (convex_Iio d) (show a * p 0 + b * p 1 + c * p 2 ∈ Set.Iio d from hp)
    (show a * q 0 + b * q 1 + c * q 2 ∈ Set.Iio d from hq) hs ht hst
  simp only [H, Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Set.mem_Iio] at *
  linarith

def U : Fin 6 → Set E :=
  ![H (1) (2) (1) (0),
    H (-1) (0) (0) (0) ∩ (H (0) (-1) (0) (0)),
    H (0) (0) (1) (0) ∩ (H (0) (0) (-1) (1) ∩ (H (0) (-1) (0) (-1))),
    H (0) (-1) (0) (0) ∩ (H (0) (0) (-1) (0)),
    H (-1) (0) (0) (0) ∩ (H (0) (-1) (-1) (0)),
    H (-1) (0) (0) (0) ∩ (H (0) (0) (-1) (0) ∩ (H (0) (-1) (-1) (0)))]

lemma U_open (i : Fin 6) : IsOpen (U i) := by
  fin_cases i
  · exact (H_open _ _ _ _)
  · exact ((H_open _ _ _ _).inter (H_open _ _ _ _))
  · exact ((H_open _ _ _ _).inter ((H_open _ _ _ _).inter (H_open _ _ _ _)))
  · exact ((H_open _ _ _ _).inter (H_open _ _ _ _))
  · exact ((H_open _ _ _ _).inter (H_open _ _ _ _))
  · exact ((H_open _ _ _ _).inter ((H_open _ _ _ _).inter (H_open _ _ _ _)))

lemma U_convex (i : Fin 6) : Convex ℝ (U i) := by
  fin_cases i
  · exact (H_convex _ _ _ _)
  · exact ((H_convex _ _ _ _).inter (H_convex _ _ _ _))
  · exact ((H_convex _ _ _ _).inter ((H_convex _ _ _ _).inter (H_convex _ _ _ _)))
  · exact ((H_convex _ _ _ _).inter (H_convex _ _ _ _))
  · exact ((H_convex _ _ _ _).inter (H_convex _ _ _ _))
  · exact ((H_convex _ _ _ _).inter ((H_convex _ _ _ _).inter (H_convex _ _ _ _)))

lemma m0 (p : E) : p ∈ U 0 ↔ p 0 + 2 * p 1 + p 2 < 0 := by
  change p ∈ H (1) (2) (1) (0) ↔ _
  simp only [H, Set.mem_inter_iff, Set.mem_setOf_eq]
  constructor
  · intro h0
    linarith
  · intro h0
    linarith

lemma m1 (p : E) : p ∈ U 1 ↔ 0 < p 0 ∧ 0 < p 1 := by
  change p ∈ H (-1) (0) (0) (0) ∩ (H (0) (-1) (0) (0)) ↔ _
  simp only [H, Set.mem_inter_iff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨?_, ?_⟩ <;> linarith
  · rintro ⟨h0, h1⟩
    refine ⟨?_, ?_⟩ <;> linarith

lemma m2 (p : E) : p ∈ U 2 ↔ p 2 < 0 ∧ -1 < p 2 ∧ 1 < p 1 := by
  change p ∈ H (0) (0) (1) (0) ∩ (H (0) (0) (-1) (1) ∩ (H (0) (-1) (0) (-1))) ↔ _
  simp only [H, Set.mem_inter_iff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h0, h1, h2⟩
    refine ⟨?_, ?_, ?_⟩ <;> linarith

lemma m3 (p : E) : p ∈ U 3 ↔ 0 < p 1 ∧ 0 < p 2 := by
  change p ∈ H (0) (-1) (0) (0) ∩ (H (0) (0) (-1) (0)) ↔ _
  simp only [H, Set.mem_inter_iff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨?_, ?_⟩ <;> linarith
  · rintro ⟨h0, h1⟩
    refine ⟨?_, ?_⟩ <;> linarith

lemma m4 (p : E) : p ∈ U 4 ↔ 0 < p 0 ∧ 0 < p 1 + p 2 := by
  change p ∈ H (-1) (0) (0) (0) ∩ (H (0) (-1) (-1) (0)) ↔ _
  simp only [H, Set.mem_inter_iff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨?_, ?_⟩ <;> linarith
  · rintro ⟨h0, h1⟩
    refine ⟨?_, ?_⟩ <;> linarith

lemma m5 (p : E) : p ∈ U 5 ↔ 0 < p 0 ∧ 0 < p 2 ∧ 0 < p 1 + p 2 := by
  change p ∈ H (-1) (0) (0) (0) ∩ (H (0) (0) (-1) (0) ∩ (H (0) (-1) (-1) (0))) ↔ _
  simp only [H, Set.mem_inter_iff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h0, h1, h2⟩
    refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- The word with prescribed membership bits. -/
def ofB (b : Fin 6 → Bool) : Finset (Fin 6) := Finset.univ.filter (fun i => b i = true)

/-- The code of the statement as a finite set. -/
def codeF : Finset (Finset (Fin 6)) :=
  {{1, 3, 4, 5}, {0, 4, 5}, {1, 2, 4}, {0, 1}, {0, 2}, {0, 3}, {1, 4}, {4, 5}, {0}, {1}, {2}, {3}, ∅}

lemma wordsB : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    ((b5 = true → b4 = true) ∧
    (b1 = true ∧ b5 = true → b3 = true) ∧
    (b1 = true ∧ b3 = true → b5 = true) ∧
    (b3 = true ∧ b4 = true → b1 = true) ∧
    (b4 = true → b1 = true ∨ b5 = true) ∧
    (b0 = true ∧ b4 = true → b5 = true) ∧
    (b1 = true ∧ b2 = true → b4 = true) ∧
    (b2 = true ∧ b4 = true → b1 = true) ∧
    ¬(b0 = true ∧ b1 = true ∧ b4 = true) ∧
    ¬(b0 = true ∧ b1 = true ∧ b3 = true) ∧
    ¬(b2 = true ∧ b3 = true) ∧
    ¬(b2 = true ∧ b5 = true)) →
    ofB ![b0, b1, b2, b3, b4, b5] ∈ codeF := by
  intro b0 b1 b2 b3 b4 b5
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide +kernel

/-- The relations between the six conditions, over plain real coordinates. -/
lemma rel (x y z : ℝ) :
    ((0 < x ∧ 0 < z ∧ 0 < y + z) → (0 < x ∧ 0 < y + z)) ∧
    ((0 < x ∧ 0 < y) ∧ (0 < x ∧ 0 < z ∧ 0 < y + z) → (0 < y ∧ 0 < z)) ∧
    ((0 < x ∧ 0 < y) ∧ (0 < y ∧ 0 < z) → (0 < x ∧ 0 < z ∧ 0 < y + z)) ∧
    ((0 < y ∧ 0 < z) ∧ (0 < x ∧ 0 < y + z) → (0 < x ∧ 0 < y)) ∧
    ((0 < x ∧ 0 < y + z) → (0 < x ∧ 0 < y) ∨ (0 < x ∧ 0 < z ∧ 0 < y + z)) ∧
    ((x + 2 * y + z < 0) ∧ (0 < x ∧ 0 < y + z) → (0 < x ∧ 0 < z ∧ 0 < y + z)) ∧
    ((0 < x ∧ 0 < y) ∧ (z < 0 ∧ -1 < z ∧ 1 < y) → (0 < x ∧ 0 < y + z)) ∧
    ((z < 0 ∧ -1 < z ∧ 1 < y) ∧ (0 < x ∧ 0 < y + z) → (0 < x ∧ 0 < y)) ∧
    ¬((x + 2 * y + z < 0) ∧ (0 < x ∧ 0 < y) ∧ (0 < x ∧ 0 < y + z)) ∧
    ¬((x + 2 * y + z < 0) ∧ (0 < x ∧ 0 < y) ∧ (0 < y ∧ 0 < z)) ∧
    ¬((z < 0 ∧ -1 < z ∧ 1 < y) ∧ (0 < y ∧ 0 < z)) ∧
    ¬((z < 0 ∧ -1 < z ∧ 1 < y) ∧ (0 < x ∧ 0 < z ∧ 0 < y + z)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b, c⟩; exact ⟨a, c⟩
  · rintro ⟨⟨a, b⟩, c, d, e⟩; exact ⟨b, d⟩
  · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨a, d, by linarith⟩
  · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨c, a⟩
  · rintro ⟨a, b⟩
    rcases lt_or_ge 0 y with g | g
    · exact Or.inl ⟨a, g⟩
    · exact Or.inr ⟨a, by linarith, b⟩
  · rintro ⟨a, b, c⟩; exact ⟨b, by linarith, c⟩
  · rintro ⟨⟨a, b⟩, c, d, e⟩; exact ⟨a, by linarith⟩
  · rintro ⟨⟨a, b, c⟩, d, e⟩; exact ⟨d, by linarith⟩
  · rintro ⟨a, ⟨b, c⟩, d, e⟩; linarith
  · rintro ⟨a, ⟨b, c⟩, d, e⟩; linarith
  · rintro ⟨⟨a, b, c⟩, d, e⟩; linarith
  · rintro ⟨⟨a, b, c⟩, d, e, f⟩; linarith

lemma word_mem (σ : Finset (Fin 6)) (p : E) (h : ∀ i, p ∈ U i ↔ i ∈ σ) : σ ∈ codeF := by
  have hσ : σ = ofB ![decide (0 ∈ σ), decide (1 ∈ σ), decide (2 ∈ σ), decide (3 ∈ σ),
      decide (4 ∈ σ), decide (5 ∈ σ)] := by
    ext i
    rw [ofB, Finset.mem_filter]
    fin_cases i <;> simp
  rw [hσ]
  apply wordsB
  simp only [decide_eq_true_eq]
  have r := rel (p 0) (p 1) (p 2)
  rw [← m5, ← m4, ← m2, ← m3, ← m1, ← m0] at r
  simpa only [h] using r

/-- A point with coordinates `x, y, z` carries the word `σ` once the six conditions match. -/
lemma pt (σ : Finset (Fin 6)) (x y z : ℝ)
    (h0 : (x + 2 * y + z < 0) ↔ 0 ∈ σ)
    (h1 : (0 < x ∧ 0 < y) ↔ 1 ∈ σ)
    (h2 : (z < 0 ∧ -1 < z ∧ 1 < y) ↔ 2 ∈ σ)
    (h3 : (0 < y ∧ 0 < z) ↔ 3 ∈ σ)
    (h4 : (0 < x ∧ 0 < y + z) ↔ 4 ∈ σ)
    (h5 : (0 < x ∧ 0 < z ∧ 0 < y + z) ↔ 5 ∈ σ) :
    ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ σ := by
  refine ⟨!₂[x, y, z], fun i => ?_⟩
  fin_cases i
  · exact (m0 _).trans h0
  · exact (m1 _).trans h1
  · exact (m2 _).trans h2
  · exact (m3 _).trans h3
  · exact (m4 _).trans h4
  · exact (m5 _).trans h5

lemma word_real (σ : Finset (Fin 6)) (h : σ ∈ codeF) : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ σ := by
  simp only [codeF, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · apply pt _ (1) (1) (1) <;> norm_num <;> decide
  · apply pt _ (1/10) (-1) (11/10) <;> norm_num <;> decide
  · apply pt _ (1) (2) (-1/2) <;> norm_num <;> decide
  · apply pt _ (1) (1) (-10) <;> norm_num <;> decide
  · apply pt _ (-10) (2) (-1/2) <;> norm_num <;> decide
  · apply pt _ (-10) (1) (1) <;> norm_num <;> decide
  · apply pt _ (1) (1/2) (-1/5) <;> norm_num <;> decide
  · apply pt _ (5) (-1) (2) <;> norm_num <;> decide
  · apply pt _ (-5) (-5) (-5) <;> norm_num <;> decide
  · apply pt _ (5) (1) (-2) <;> norm_num <;> decide
  · apply pt _ (0) (2) (-1/2) <;> norm_num <;> decide
  · apply pt _ (0) (1) (1) <;> norm_num <;> decide
  · apply pt _ (-1) (5) (-5) <;> norm_num <;> decide

end NeuralSixFour

theorem OMA.solution : type_of% @OMA.S_neural_code_six_neurons_6max_4.main :=
  ⟨3, NeuralSixFour.U, ⟨NeuralSixFour.U_open, fun σ =>
    ⟨fun h => NeuralSixFour.word_real σ h, fun ⟨p, hp⟩ => NeuralSixFour.word_mem σ p hp⟩⟩,
    NeuralSixFour.U_convex⟩
