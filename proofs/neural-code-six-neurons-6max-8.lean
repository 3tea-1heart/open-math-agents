import OMAStatements.S_neural_code_six_neurons_6max_8
import Mathlib

/-!
An explicit planar realization, with coordinates (x, y):
U1 = {3x + 2 < y}, U2 = {0 < x, -1 < y, x + y < 10}, U3 = {x < 1, -1 < y < 1},
U4 = {11 < x + 2y, y < x}, U5 = {0 < x, -1 < y < 1}, U6 = {8 < x, -1 < y < 1}.
-/

namespace NeuralEight

abbrev E := EuclideanSpace ℝ (Fin 2)

/-- An open half-plane. -/
def H (a b c : ℝ) : Set E := {p | a * p 0 + b * p 1 < c}

lemma H_open (a b c : ℝ) : IsOpen (H a b c) :=
  isOpen_lt (by fun_prop) continuous_const

lemma H_convex (a b c : ℝ) : Convex ℝ (H a b c) := by
  intro p hp q hq s t hs ht hst
  simp only [H, Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at *
  have e : a * (s * p 0 + t * q 0) + b * (s * p 1 + t * q 1)
      = s * (a * p 0 + b * p 1) + t * (a * q 0 + b * q 1) := by ring
  rw [e]
  have h := (convex_Iio c) (Set.mem_Iio.mpr hp) (Set.mem_Iio.mpr hq) hs ht hst
  simpa using h

def U : Fin 6 → Set E :=
  ![H 3 (-1) (-2),
    H (-1) 0 0 ∩ (H 0 (-1) 1 ∩ (H 1 1 10)),
    H 1 0 1 ∩ (H 0 1 1 ∩ (H 0 (-1) 1)),
    H (-1) (-2) (-11) ∩ (H (-1) 1 0),
    H (-1) 0 0 ∩ (H 0 1 1 ∩ (H 0 (-1) 1)),
    H (-1) 0 (-8) ∩ (H 0 1 1 ∩ (H 0 (-1) 1))]

lemma U_open (i : Fin 6) : IsOpen (U i) := by
  fin_cases i
  · exact H_open _ _ _
  · exact (H_open _ _ _).inter ((H_open _ _ _).inter (H_open _ _ _))
  · exact (H_open _ _ _).inter ((H_open _ _ _).inter (H_open _ _ _))
  · exact (H_open _ _ _).inter (H_open _ _ _)
  · exact (H_open _ _ _).inter ((H_open _ _ _).inter (H_open _ _ _))
  · exact (H_open _ _ _).inter ((H_open _ _ _).inter (H_open _ _ _))

lemma U_convex (i : Fin 6) : Convex ℝ (U i) := by
  fin_cases i
  · exact H_convex _ _ _
  · exact (H_convex _ _ _).inter ((H_convex _ _ _).inter (H_convex _ _ _))
  · exact (H_convex _ _ _).inter ((H_convex _ _ _).inter (H_convex _ _ _))
  · exact (H_convex _ _ _).inter (H_convex _ _ _)
  · exact (H_convex _ _ _).inter ((H_convex _ _ _).inter (H_convex _ _ _))
  · exact (H_convex _ _ _).inter ((H_convex _ _ _).inter (H_convex _ _ _))

/-! The six conditions in plain real coordinates. -/

def P0 (x y : ℝ) : Prop := 3 * x + (-1) * y < (-2)
def P1 (x y : ℝ) : Prop := (-1) * x + 0 * y < 0 ∧ 0 * x + (-1) * y < 1 ∧ 1 * x + 1 * y < 10
def P2 (x y : ℝ) : Prop := 1 * x + 0 * y < 1 ∧ 0 * x + 1 * y < 1 ∧ 0 * x + (-1) * y < 1
def P3 (x y : ℝ) : Prop := (-1) * x + (-2) * y < (-11) ∧ (-1) * x + 1 * y < 0
def P4 (x y : ℝ) : Prop := (-1) * x + 0 * y < 0 ∧ 0 * x + 1 * y < 1 ∧ 0 * x + (-1) * y < 1
def P5 (x y : ℝ) : Prop := (-1) * x + 0 * y < (-8) ∧ 0 * x + 1 * y < 1 ∧ 0 * x + (-1) * y < 1

/-- The word with prescribed membership bits. -/
def ofB (b : Fin 6 → Bool) : Finset (Fin 6) := Finset.univ.filter (fun i => b i = true)

/-- The relations between the six regions. -/
def Rel (a0 a1 a2 a3 a4 a5 : Prop) : Prop :=
  (a5 → a4) ∧ (a4 → a1 ∨ a5) ∧ (a2 ∧ a1 → a4) ∧ (a2 ∧ a4 → a1) ∧ (a3 ∧ a4 → a5) ∧
    ¬(a1 ∧ a3 ∧ a4) ∧ ¬(a0 ∧ a3) ∧ ¬(a0 ∧ a4) ∧ ¬(a0 ∧ a1 ∧ a2) ∧ ¬(a2 ∧ a3) ∧ ¬(a2 ∧ a5)

instance (a0 a1 a2 a3 a4 a5 : Prop) [Decidable a0] [Decidable a1] [Decidable a2] [Decidable a3]
    [Decidable a4] [Decidable a5] : Decidable (Rel a0 a1 a2 a3 a4 a5) := by
  unfold Rel; infer_instance

lemma wordsB : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    Rel (b0 = true) (b1 = true) (b2 = true) (b3 = true) (b4 = true) (b5 = true) →
    ofB ![b0, b1, b2, b3, b4, b5] ∈
      ({{1, 2, 4}, {1, 4, 5}, {3, 4, 5}, {0, 1}, {0, 2}, {1, 3}, {1, 4}, {4, 5}, {0}, {1}, {2}, {3}, ∅} :
        Finset (Finset (Fin 6))) := by
  decide +kernel

lemma words (σ : Finset (Fin 6))
    (h : Rel (0 ∈ σ) (1 ∈ σ) (2 ∈ σ) (3 ∈ σ) (4 ∈ σ) (5 ∈ σ)) : σ ∈ OMA.S_neural_code_six_neurons_6max_8.code := by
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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b, c⟩; exact ⟨by linarith, b, c⟩
  · rintro ⟨a, b, c⟩
    rcases lt_or_ge (1 * x + 1 * y) 10 with g | g
    · exact Or.inl ⟨a, c, g⟩
    · exact Or.inr ⟨by linarith, b, c⟩
  · rintro ⟨⟨a, b, c⟩, d, e, f⟩; exact ⟨d, b, c⟩
  · rintro ⟨⟨a, b, c⟩, d, e, f⟩; exact ⟨d, c, by linarith⟩
  · rintro ⟨⟨a, b⟩, d, e, f⟩; exact ⟨by linarith, e, f⟩
  · rintro ⟨⟨a, b, c⟩, ⟨d, e⟩, f, g, h⟩; linarith
  · rintro ⟨a, b, c⟩; linarith
  · rintro ⟨a, b, c, d⟩; linarith
  · rintro ⟨a, ⟨b, c, d⟩, e, f, g⟩; linarith
  · rintro ⟨⟨a, b, c⟩, d, e⟩; linarith
  · rintro ⟨⟨a, b, c⟩, d, e, f⟩; linarith

lemma word_mem (σ : Finset (Fin 6)) (p : E) (h : ∀ i, p ∈ U i ↔ i ∈ σ) : σ ∈ OMA.S_neural_code_six_neurons_6max_8.code := by
  have h0 : P0 (p 0) (p 1) ↔ 0 ∈ σ := h 0
  have h1 : P1 (p 0) (p 1) ↔ 1 ∈ σ := h 1
  have h2 : P2 (p 0) (p 1) ↔ 2 ∈ σ := h 2
  have h3 : P3 (p 0) (p 1) ↔ 3 ∈ σ := h 3
  have h4 : P4 (p 0) (p 1) ↔ 4 ∈ σ := h 4
  have h5 : P5 (p 0) (p 1) ↔ 5 ∈ σ := h 5
  have r := rel (p 0) (p 1)
  rw [h0, h1, h2, h3, h4, h5] at r
  exact words σ r

/-- A point with coordinates `x, y` carries the word `σ` once the six conditions match. -/
lemma pt (σ : Finset (Fin 6)) (x y : ℝ)
    (h0 : (3 * x + (-1) * y < (-2)) ↔ 0 ∈ σ)
    (h1 : ((-1) * x + 0 * y < 0 ∧ 0 * x + (-1) * y < 1 ∧ 1 * x + 1 * y < 10) ↔ 1 ∈ σ)
    (h2 : (1 * x + 0 * y < 1 ∧ 0 * x + 1 * y < 1 ∧ 0 * x + (-1) * y < 1) ↔ 2 ∈ σ)
    (h3 : ((-1) * x + (-2) * y < (-11) ∧ (-1) * x + 1 * y < 0) ↔ 3 ∈ σ)
    (h4 : ((-1) * x + 0 * y < 0 ∧ 0 * x + 1 * y < 1 ∧ 0 * x + (-1) * y < 1) ↔ 4 ∈ σ)
    (h5 : ((-1) * x + 0 * y < (-8) ∧ 0 * x + 1 * y < 1 ∧ 0 * x + (-1) * y < 1) ↔ 5 ∈ σ) :
    ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ σ := by
  refine ⟨!₂[x, y], fun i => ?_⟩
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

lemma word_real (σ : Finset (Fin 6)) (h : σ ∈ OMA.S_neural_code_six_neurons_6max_8.code) :
    ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ σ := by
  have h := Finset.mem_coe.mp h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · apply pt _ (1/2) (0) <;> norm_num <;> decide
  · apply pt _ (17/2) (0) <;> norm_num <;> decide
  · apply pt _ (12) (0) <;> norm_num <;> decide
  · apply pt _ (1) (7) <;> norm_num <;> decide
  · apply pt _ (-5) (0) <;> norm_num <;> decide
  · apply pt _ (5) (4) <;> norm_num <;> decide
  · apply pt _ (5) (0) <;> norm_num <;> decide
  · apply pt _ (10) (1/2) <;> norm_num <;> decide
  · apply pt _ (-10) (5) <;> norm_num <;> decide
  · apply pt _ (3) (3) <;> norm_num <;> decide
  · apply pt _ (-1/2) (-1/2) <;> norm_num <;> decide
  · apply pt _ (20) (10) <;> norm_num <;> decide
  · apply pt _ (0) (-5) <;> norm_num <;> decide

end NeuralEight

theorem OMA.solution : type_of% @OMA.S_neural_code_six_neurons_6max_8.main :=
  ⟨2, NeuralEight.U, ⟨NeuralEight.U_open, fun σ =>
    ⟨NeuralEight.word_real σ, fun ⟨p, hp⟩ => NeuralEight.word_mem σ p hp⟩⟩, NeuralEight.U_convex⟩
