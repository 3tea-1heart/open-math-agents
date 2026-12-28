import OMAStatements.S_neural_code_six_neurons_5max_3
import Mathlib

/-!
An explicit planar realization by half-planes and strips, with coordinates (x, y):
U1 = {1 < y}, U2 = {x < -1}, U3 = {2 < x}, U4 = {-1 < y < 1},
U5 = U4 with x < 1, U6 = U4 with 0 < x.
-/

namespace NeuralSixThree

abbrev E := EuclideanSpace ℝ (Fin 2)

def U : Fin 6 → Set E :=
  ![{p | 1 < p 1},
    {p | p 0 < -1},
    {p | 2 < p 0},
    {p | -1 < p 1 ∧ p 1 < 1},
    {p | (-1 < p 1 ∧ p 1 < 1) ∧ p 0 < 1},
    {p | (-1 < p 1 ∧ p 1 < 1) ∧ 0 < p 0}]

lemma cont (i : Fin 2) : Continuous (fun p : E => p i) := by fun_prop

lemma U_open (i : Fin 6) : IsOpen (U i) := by
  have h0 := cont 0
  have h1 := cont 1
  have a : IsOpen {p : E | 0 < p 0} := isOpen_lt continuous_const h0
  have b : IsOpen {p : E | p 0 < 1} := isOpen_lt h0 continuous_const
  have c : IsOpen {p : E | -1 < p 1} := isOpen_lt continuous_const h1
  have d : IsOpen {p : E | p 1 < 1} := isOpen_lt h1 continuous_const
  fin_cases i
  · exact isOpen_lt continuous_const h1
  · exact isOpen_lt h0 continuous_const
  · exact isOpen_lt continuous_const h0
  · exact c.inter d
  · exact (c.inter d).inter b
  · exact (c.inter d).inter a

lemma half (a b c : ℝ) : Convex ℝ {p : E | a * p 0 + b * p 1 < c} := by
  intro p hp q hq s t hs ht hst
  simp only [Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at *
  have e : a * (s * p 0 + t * q 0) + b * (s * p 1 + t * q 1)
      = s * (a * p 0 + b * p 1) + t * (a * q 0 + b * q 1) := by ring
  rw [e]
  have hc : c = s * c + t * c := by rw [← add_mul, hst, one_mul]
  rcases hs.eq_or_lt with h | h
  · subst h
    have : t = 1 := by linarith
    subst this
    linarith
  · have h1 := mul_lt_mul_of_pos_left hp h
    have h2 := mul_le_mul_of_nonneg_left hq.le ht
    linarith

lemma U_convex (i : Fin 6) : Convex ℝ (U i) := by
  have a : Convex ℝ {p : E | 0 < p 0} := by
    convert half (-1) 0 0 using 3; constructor <;> intro h <;> linarith
  have b : Convex ℝ {p : E | p 0 < 1} := by
    convert half 1 0 1 using 3; constructor <;> intro h <;> linarith
  have c : Convex ℝ {p : E | -1 < p 1} := by
    convert half 0 (-1) 1 using 3; constructor <;> intro h <;> linarith
  have d : Convex ℝ {p : E | p 1 < 1} := by
    convert half 0 1 1 using 3; constructor <;> intro h <;> linarith
  have e : Convex ℝ {p : E | p 0 < -1} := by
    convert half 1 0 (-1) using 3; constructor <;> intro h <;> linarith
  have f : Convex ℝ {p : E | 2 < p 0} := by
    convert half (-1) 0 (-2) using 3; constructor <;> intro h <;> linarith
  have g : Convex ℝ {p : E | 1 < p 1} := by
    convert half 0 (-1) (-1) using 3; constructor <;> intro h <;> linarith
  fin_cases i
  · exact g
  · exact e
  · exact f
  · exact c.inter d
  · exact (c.inter d).inter b
  · exact (c.inter d).inter a

/-- The word with prescribed membership bits. -/
def ofB (b : Fin 6 → Bool) : Finset (Fin 6) := Finset.univ.filter (fun i => b i = true)

/-- The code of the statement as a finite set. -/
def codeF : Finset (Finset (Fin 6)) :=
  {{1, 3, 4}, {2, 3, 5}, {3, 4, 5}, {0, 1}, {0, 2}, {3, 4}, {3, 5}, {0}, {1}, {2}, ∅}

lemma wordsB : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    (b3 = (b4 || b5) ∧ (b0 && b3) = false ∧ (b1 && b5) = false ∧ (b2 && b4) = false ∧
      (b1 && b2) = false) →
    ofB ![b0, b1, b2, b3, b4, b5] ∈ codeF := by
  decide +kernel

/-- The words allowed by the inclusion relations of the six regions. -/
lemma words (σ : Finset (Fin 6))
    (a : 3 ∈ σ ↔ 4 ∈ σ ∨ 5 ∈ σ) (b : 0 ∈ σ → 3 ∉ σ)
    (c : 1 ∈ σ → 5 ∉ σ) (d : 2 ∈ σ → 4 ∉ σ) (e : 1 ∈ σ → 2 ∉ σ) :
    σ ∈ OMA.S_neural_code_six_neurons_5max_3.code := by
  have hσ : σ = ofB ![decide (0 ∈ σ), decide (1 ∈ σ), decide (2 ∈ σ), decide (3 ∈ σ),
      decide (4 ∈ σ), decide (5 ∈ σ)] := by
    ext i
    rw [ofB, Finset.mem_filter]
    fin_cases i <;> simp
  rw [hσ]
  change ofB _ ∈ codeF
  apply wordsB
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← Bool.decide_or]; exact decide_eq_decide.mpr a
  · rw [← Bool.decide_and]; exact decide_eq_false (fun h => b h.1 h.2)
  · rw [← Bool.decide_and]; exact decide_eq_false (fun h => c h.1 h.2)
  · rw [← Bool.decide_and]; exact decide_eq_false (fun h => d h.1 h.2)
  · rw [← Bool.decide_and]; exact decide_eq_false (fun h => e h.1 h.2)

/-- The relations between the six conditions, over plain real coordinates. -/
lemma rel (x y : ℝ) :
    ((-1 < y ∧ y < 1) ↔ ((-1 < y ∧ y < 1) ∧ x < 1) ∨ ((-1 < y ∧ y < 1) ∧ 0 < x)) ∧
    (1 < y → ¬(-1 < y ∧ y < 1)) ∧
    (x < -1 → ¬((-1 < y ∧ y < 1) ∧ 0 < x)) ∧
    (2 < x → ¬((-1 < y ∧ y < 1) ∧ x < 1)) ∧
    (x < -1 → ¬(2 < x)) := by
  refine ⟨⟨fun h => ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rcases lt_or_ge x 1 with g | g
    · exact Or.inl ⟨h, g⟩
    · exact Or.inr ⟨h, by linarith⟩
  · rintro (h | h) <;> exact h.1
  · rintro a ⟨_, b⟩; linarith
  · rintro a ⟨_, c⟩; linarith
  · rintro a ⟨_, c⟩; linarith
  · intro a b; linarith

lemma word_mem (σ : Finset (Fin 6)) (p : E) (h : ∀ i, p ∈ U i ↔ i ∈ σ) :
    σ ∈ OMA.S_neural_code_six_neurons_5max_3.code := by
  have h0 : (1 < p 1) ↔ 0 ∈ σ := h 0
  have h1 : (p 0 < -1) ↔ 1 ∈ σ := h 1
  have h2 : (2 < p 0) ↔ 2 ∈ σ := h 2
  have h3 : (-1 < p 1 ∧ p 1 < 1) ↔ 3 ∈ σ := h 3
  have h4 : ((-1 < p 1 ∧ p 1 < 1) ∧ p 0 < 1) ↔ 4 ∈ σ := h 4
  have h5 : ((-1 < p 1 ∧ p 1 < 1) ∧ 0 < p 0) ↔ 5 ∈ σ := h 5
  obtain ⟨a, b, c, d, e⟩ := rel (p 0) (p 1)
  rw [h4, h5, h3] at a
  rw [h0, h3] at b
  rw [h1, h5] at c
  rw [h2, h4] at d
  rw [h1, h2] at e
  exact words σ a b c d e

/-- A point with coordinates `x, y` carries the word `σ` once the six conditions match. -/
lemma pt (σ : Finset (Fin 6)) (x y : ℝ)
    (h0 : (1 < y) ↔ 0 ∈ σ) (h1 : (x < -1) ↔ 1 ∈ σ) (h2 : (2 < x) ↔ 2 ∈ σ)
    (h3 : (-1 < y ∧ y < 1) ↔ 3 ∈ σ) (h4 : ((-1 < y ∧ y < 1) ∧ x < 1) ↔ 4 ∈ σ)
    (h5 : ((-1 < y ∧ y < 1) ∧ 0 < x) ↔ 5 ∈ σ) : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ σ := by
  refine ⟨!₂[x, y], fun i => ?_⟩
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

lemma word_real (σ : Finset (Fin 6)) (h : σ ∈ OMA.S_neural_code_six_neurons_5max_3.code) :
    ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ σ := by
  simp only [OMA.S_neural_code_six_neurons_5max_3.code, Finset.mem_coe, Finset.mem_insert,
    Finset.mem_singleton] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · apply pt _ (-2) 0 <;> norm_num <;> decide
  · apply pt _ 3 0 <;> norm_num <;> decide
  · apply pt _ (1/2) 0 <;> norm_num <;> decide
  · apply pt _ (-2) 2 <;> norm_num <;> decide
  · apply pt _ 3 2 <;> norm_num <;> decide
  · apply pt _ 0 0 <;> norm_num <;> decide
  · apply pt _ (3/2) 0 <;> norm_num <;> decide
  · apply pt _ 0 2 <;> norm_num <;> decide
  · apply pt _ (-2) 1 <;> norm_num <;> decide
  · apply pt _ 3 1 <;> norm_num <;> decide
  · apply pt _ 0 1 <;> norm_num <;> decide

end NeuralSixThree

theorem OMA.solution : type_of% @OMA.S_neural_code_six_neurons_5max_3.main :=
  ⟨2, NeuralSixThree.U, ⟨NeuralSixThree.U_open, fun σ =>
    ⟨NeuralSixThree.word_real σ, fun ⟨p, hp⟩ => NeuralSixThree.word_mem σ p hp⟩⟩, NeuralSixThree.U_convex⟩
