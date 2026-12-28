import OMAStatements.S_neural_code_six_neurons_7max_2
import Mathlib

/-!
An explicit planar realization, with coordinates (x, y): a triangle with sides U2, U3, U4 and an inverted
triangle U1 inscribed in it.
U1 = {x - 1 < y, -x - 1 < y, y < 7}, U2 = {9 < y - x < 11}, U3 = {9 < x + y < 11},
U4 = {0 < y < 1}, U5 = U4 with x < 0, U6 = U4 with 0 < x.
-/

namespace NeuralSevenTwo

abbrev E := EuclideanSpace ℝ (Fin 2)

/-- An open half-plane. -/
def H (a b c : ℝ) : Set E := {p | a * p 0 + b * p 1 < c}

lemma H_open (a b c : ℝ) : IsOpen (H a b c) :=
  isOpen_lt (by fun_prop) continuous_const

lemma H_convex (a b c : ℝ) : Convex ℝ (H a b c) := by
  intro p hp q hq s t hs ht hst
  simp only [H, Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at *
  have h := (convex_Iio c) (Set.mem_Iio.mpr hp) (Set.mem_Iio.mpr hq) hs ht hst
  simp only [Set.mem_Iio, smul_eq_mul] at h
  linarith

def U : Fin 6 → Set E :=
  ![(H 1 (-1) 1 ∩ H (-1) (-1) 1) ∩ H 0 1 7,
    H 1 (-1) (-9) ∩ H (-1) 1 11,
    H (-1) (-1) (-9) ∩ H 1 1 11,
    H 0 (-1) 0 ∩ H 0 1 1,
    (H 0 (-1) 0 ∩ H 0 1 1) ∩ H 1 0 0,
    (H 0 (-1) 0 ∩ H 0 1 1) ∩ H (-1) 0 0]

lemma U_open (i : Fin 6) : IsOpen (U i) := by
  fin_cases i
  · exact ((H_open _ _ _).inter (H_open _ _ _)).inter (H_open _ _ _)
  · exact (H_open _ _ _).inter (H_open _ _ _)
  · exact (H_open _ _ _).inter (H_open _ _ _)
  · exact (H_open _ _ _).inter (H_open _ _ _)
  · exact ((H_open _ _ _).inter (H_open _ _ _)).inter (H_open _ _ _)
  · exact ((H_open _ _ _).inter (H_open _ _ _)).inter (H_open _ _ _)

lemma U_convex (i : Fin 6) : Convex ℝ (U i) := by
  fin_cases i
  · exact ((H_convex _ _ _).inter (H_convex _ _ _)).inter (H_convex _ _ _)
  · exact (H_convex _ _ _).inter (H_convex _ _ _)
  · exact (H_convex _ _ _).inter (H_convex _ _ _)
  · exact (H_convex _ _ _).inter (H_convex _ _ _)
  · exact ((H_convex _ _ _).inter (H_convex _ _ _)).inter (H_convex _ _ _)
  · exact ((H_convex _ _ _).inter (H_convex _ _ _)).inter (H_convex _ _ _)

def P0 (x y : ℝ) : Prop := (1 * x + -1 * y < 1 ∧ -1 * x + -1 * y < 1) ∧ 0 * x + 1 * y < 7
def P1 (x y : ℝ) : Prop := 1 * x + -1 * y < -9 ∧ -1 * x + 1 * y < 11
def P2 (x y : ℝ) : Prop := -1 * x + -1 * y < -9 ∧ 1 * x + 1 * y < 11
def P3 (x y : ℝ) : Prop := 0 * x + -1 * y < 0 ∧ 0 * x + 1 * y < 1
def P4 (x y : ℝ) : Prop := (0 * x + -1 * y < 0 ∧ 0 * x + 1 * y < 1) ∧ 1 * x + 0 * y < 0
def P5 (x y : ℝ) : Prop := (0 * x + -1 * y < 0 ∧ 0 * x + 1 * y < 1) ∧ -1 * x + 0 * y < 0

/-- The word with prescribed membership bits. -/
def ofB (b : Fin 6 → Bool) : Finset (Fin 6) := Finset.univ.filter (fun i => b i = true)

/-- The relations between the six regions. -/
def Rel (a0 a1 a2 a3 a4 a5 : Prop) : Prop :=
  (a4 → a3) ∧ (a5 → a3) ∧ ¬(a4 ∧ a5) ∧ (a3 → a0 ∨ a4 ∨ a5) ∧ ¬(a0 ∧ a1 ∧ a2) ∧
    ¬(a0 ∧ a1 ∧ a3) ∧ ¬(a0 ∧ a2 ∧ a3) ∧ (a1 ∧ a3 → a4) ∧ (a2 ∧ a3 → a5)

instance (a0 a1 a2 a3 a4 a5 : Prop) [Decidable a0] [Decidable a1] [Decidable a2] [Decidable a3]
    [Decidable a4] [Decidable a5] : Decidable (Rel a0 a1 a2 a3 a4 a5) := by
  unfold Rel; infer_instance

lemma wordsB : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    Rel (b0 = true) (b1 = true) (b2 = true) (b3 = true) (b4 = true) (b5 = true) →
    ofB ![b0, b1, b2, b3, b4, b5] ∈
      ({{0, 3, 4}, {0, 3, 5}, {1, 3, 4}, {2, 3, 5}, {0, 1}, {0, 2}, {1, 2}, {0, 3}, {3, 4}, {3, 5},
        {0}, {1}, {2}, ∅} : Finset (Finset (Fin 6))) := by
  decide +kernel

/-- The words allowed by the relations of the six regions. -/
lemma words (σ : Finset (Fin 6))
    (h : Rel (0 ∈ σ) (1 ∈ σ) (2 ∈ σ) (3 ∈ σ) (4 ∈ σ) (5 ∈ σ)) :
    σ ∈ OMA.S_neural_code_six_neurons_7max_2.code := by
  have hσ : σ = ofB ![decide (0 ∈ σ), decide (1 ∈ σ), decide (2 ∈ σ), decide (3 ∈ σ),
      decide (4 ∈ σ), decide (5 ∈ σ)] := by
    ext i
    rw [ofB, Finset.mem_filter]
    fin_cases i <;> simp
  rw [hσ]
  apply Finset.mem_coe.mpr
  apply wordsB
  simpa only [decide_eq_true_eq] using h

lemma rel (x y : ℝ) : Rel (P0 x y) (P1 x y) (P2 x y) (P3 x y) (P4 x y) (P5 x y) := by
  unfold P0 P1 P2 P3 P4 P5
  refine ⟨fun h => h.1, fun h => h.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨_, a⟩, _, b⟩; linarith
  · rintro ⟨a, b⟩
    rcases lt_trichotomy x 0 with g | g | g
    · exact Or.inr (Or.inl ⟨⟨a, b⟩, by linarith⟩)
    · exact Or.inl ⟨⟨by linarith, by linarith⟩, by linarith⟩
    · exact Or.inr (Or.inr ⟨⟨a, b⟩, by linarith⟩)
  · rintro ⟨⟨_, a⟩, ⟨b, _⟩, c, _⟩; linarith
  · rintro ⟨⟨⟨_, a⟩, _⟩, ⟨b, _⟩, _, c⟩; linarith
  · rintro ⟨⟨⟨a, _⟩, _⟩, ⟨b, _⟩, _, c⟩; linarith
  · rintro ⟨⟨a, _⟩, b⟩; exact ⟨b, by linarith [b.2]⟩
  · rintro ⟨⟨a, _⟩, b⟩; exact ⟨b, by linarith [b.2]⟩

lemma word_mem (σ : Finset (Fin 6)) (p : E) (h : ∀ i, p ∈ U i ↔ i ∈ σ) :
    σ ∈ OMA.S_neural_code_six_neurons_7max_2.code := by
  have h0 : P0 (p 0) (p 1) ↔ 0 ∈ σ := h 0
  have h1 : P1 (p 0) (p 1) ↔ 1 ∈ σ := h 1
  have h2 : P2 (p 0) (p 1) ↔ 2 ∈ σ := h 2
  have h3 : P3 (p 0) (p 1) ↔ 3 ∈ σ := h 3
  have h4 : P4 (p 0) (p 1) ↔ 4 ∈ σ := h 4
  have h5 : P5 (p 0) (p 1) ↔ 5 ∈ σ := h 5
  have r := rel (p 0) (p 1)
  rw [propext h0, propext h1, propext h2, propext h3, propext h4, propext h5] at r
  exact words σ r

/-- A point with coordinates `x, y` carries the word `σ` once the six conditions match. -/
lemma pt (σ : Finset (Fin 6)) (x y : ℝ)
    (h0 : P0 x y ↔ 0 ∈ σ) (h1 : P1 x y ↔ 1 ∈ σ) (h2 : P2 x y ↔ 2 ∈ σ)
    (h3 : P3 x y ↔ 3 ∈ σ) (h4 : P4 x y ↔ 4 ∈ σ) (h5 : P5 x y ↔ 5 ∈ σ) :
    ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ σ := by
  refine ⟨!₂[x, y], fun i => ?_⟩
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

lemma word_real (σ : Finset (Fin 6)) (h : σ ∈ OMA.S_neural_code_six_neurons_7max_2.code) :
    ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ σ := by
  have h := Finset.mem_coe.mp h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · apply pt _ (-1/2) (1/2) <;> norm_num [P0, P1, P2, P3, P4, P5] <;> decide
  · apply pt _ (1/2) (1/2) <;> norm_num [P0, P1, P2, P3, P4, P5] <;> decide
  · apply pt _ (-19/2) (1/2) <;> norm_num [P0, P1, P2, P3, P4, P5] <;> decide
  · apply pt _ (19/2) (1/2) <;> norm_num [P0, P1, P2, P3, P4, P5] <;> decide
  · apply pt _ (-5) (5) <;> norm_num [P0, P1, P2, P3, P4, P5] <;> decide
  · apply pt _ (5) (5) <;> norm_num [P0, P1, P2, P3, P4, P5] <;> decide
  · apply pt _ (0) (10) <;> norm_num [P0, P1, P2, P3, P4, P5] <;> decide
  · apply pt _ (0) (1/2) <;> norm_num [P0, P1, P2, P3, P4, P5] <;> decide
  · apply pt _ (-5) (1/2) <;> norm_num [P0, P1, P2, P3, P4, P5] <;> decide
  · apply pt _ (5) (1/2) <;> norm_num [P0, P1, P2, P3, P4, P5] <;> decide
  · apply pt _ (0) (3) <;> norm_num [P0, P1, P2, P3, P4, P5] <;> decide
  · apply pt _ (-12) (-2) <;> norm_num [P0, P1, P2, P3, P4, P5] <;> decide
  · apply pt _ (12) (-2) <;> norm_num [P0, P1, P2, P3, P4, P5] <;> decide
  · apply pt _ (0) (-5) <;> norm_num [P0, P1, P2, P3, P4, P5] <;> decide

end NeuralSevenTwo

theorem OMA.solution : type_of% @OMA.S_neural_code_six_neurons_7max_2.main :=
  ⟨2, NeuralSevenTwo.U, ⟨NeuralSevenTwo.U_open, fun σ =>
    ⟨NeuralSevenTwo.word_real σ, fun ⟨p, hp⟩ => NeuralSevenTwo.word_mem σ p hp⟩⟩,
    NeuralSevenTwo.U_convex⟩
