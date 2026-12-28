import OMAStatements.S_neural_code_six_neurons_5max_1
import Mathlib

/-!
An explicit realization in 3-space by half-spaces, with coordinates (a, b, z):
U1 = {z < 0}, U2 = {0 < a, 1 + 2a + 2b < z}, U3 = {0 < b, 1 + 2a + 2b < z},
U4 = {0 < a, 0 < b}, U5 = U4 with z < 1, U6 = U4 with 0 < z.
-/

namespace NeuralSix

abbrev E := EuclideanSpace ℝ (Fin 3)

def U : Fin 6 → Set E :=
  ![{p | p 2 < 0},
    {p | 0 < p 0 ∧ 1 + 2 * p 0 + 2 * p 1 < p 2},
    {p | 0 < p 1 ∧ 1 + 2 * p 0 + 2 * p 1 < p 2},
    {p | 0 < p 0 ∧ 0 < p 1},
    {p | (0 < p 0 ∧ 0 < p 1) ∧ p 2 < 1},
    {p | (0 < p 0 ∧ 0 < p 1) ∧ 0 < p 2}]

lemma cont (i : Fin 3) : Continuous (fun p : E => p i) := by fun_prop

lemma U_open (i : Fin 6) : IsOpen (U i) := by
  have h0 := cont 0
  have h1 := cont 1
  have h2 := cont 2
  have a : IsOpen {p : E | 0 < p 0} := isOpen_lt continuous_const h0
  have b : IsOpen {p : E | 0 < p 1} := isOpen_lt continuous_const h1
  have c : IsOpen {p : E | 1 + 2 * p 0 + 2 * p 1 < p 2} := isOpen_lt (by fun_prop) h2
  fin_cases i
  · exact isOpen_lt h2 continuous_const
  · exact a.inter c
  · exact b.inter c
  · exact a.inter b
  · exact (a.inter b).inter (isOpen_lt h2 continuous_const)
  · exact (a.inter b).inter (isOpen_lt continuous_const h2)

lemma half (a b c d : ℝ) : Convex ℝ {p : E | a * p 0 + b * p 1 + c * p 2 < d} := by
  intro p hp q hq s t hs ht hst
  simp only [Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at *
  have e : a * (s * p 0 + t * q 0) + b * (s * p 1 + t * q 1) + c * (s * p 2 + t * q 2)
      = s * (a * p 0 + b * p 1 + c * p 2) + t * (a * q 0 + b * q 1 + c * q 2) := by ring
  rw [e]
  have hc : d = s * d + t * d := by rw [← add_mul, hst, one_mul]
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
    convert half (-1) 0 0 0 using 3; constructor <;> intro h <;> linarith
  have b : Convex ℝ {p : E | 0 < p 1} := by
    convert half 0 (-1) 0 0 using 3; constructor <;> intro h <;> linarith
  have c : Convex ℝ {p : E | 1 + 2 * p 0 + 2 * p 1 < p 2} := by
    convert half 2 2 (-1) (-1) using 3; constructor <;> intro h <;> linarith
  have d : Convex ℝ {p : E | p 2 < 0} := by
    convert half 0 0 1 0 using 3; constructor <;> intro h <;> linarith
  have e : Convex ℝ {p : E | p 2 < 1} := by
    convert half 0 0 1 1 using 3; constructor <;> intro h <;> linarith
  have f : Convex ℝ {p : E | 0 < p 2} := by
    convert half 0 0 (-1) 0 using 3; constructor <;> intro h <;> linarith
  fin_cases i
  · exact d
  · exact a.inter c
  · exact b.inter c
  · exact a.inter b
  · exact (a.inter b).inter e
  · exact (a.inter b).inter f

/-- The code as a finset. -/
def codeF : Finset (Finset (Fin 6)) :=
  {{1, 2, 3, 5}, {0, 3, 4}, {3, 4, 5}, {0, 1}, {0, 2}, {3, 4}, {3, 5}, {0}, {1}, {2}, ∅}

lemma code_eq (σ : Finset (Fin 6)) :
    σ ∈ OMA.S_neural_code_six_neurons_5max_1.code ↔ σ ∈ codeF := Finset.mem_coe

/-- The word with prescribed membership bits. -/
def ofB (b : Fin 6 → Bool) : Finset (Fin 6) := Finset.univ.filter (fun i => b i = true)

lemma wordsB : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    (b3 = (b4 || b5) ∧ (b1 && b2) = (b1 && b3) ∧ (b1 && b2) = (b2 && b3) ∧
      (b0 && b5) = false ∧ (b1 && b4) = false) →
    ofB ![b0, b1, b2, b3, b4, b5] ∈ codeF := by
  decide +kernel

/-- The words allowed by the inclusion relations of the six regions. -/
lemma words (σ : Finset (Fin 6))
    (a : 3 ∈ σ ↔ 4 ∈ σ ∨ 5 ∈ σ) (b : 1 ∈ σ ∧ 2 ∈ σ ↔ 1 ∈ σ ∧ 3 ∈ σ)
    (c : 1 ∈ σ ∧ 2 ∈ σ ↔ 2 ∈ σ ∧ 3 ∈ σ) (d : 0 ∈ σ → 5 ∉ σ) (e : 1 ∈ σ → 4 ∉ σ) :
    σ ∈ codeF := by
  have hσ : σ = ofB ![decide (0 ∈ σ), decide (1 ∈ σ), decide (2 ∈ σ), decide (3 ∈ σ),
      decide (4 ∈ σ), decide (5 ∈ σ)] := by
    ext i
    rw [ofB, Finset.mem_filter]
    fin_cases i <;> simp
  rw [hσ]
  apply wordsB
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← Bool.decide_or]; exact decide_eq_decide.mpr a
  · rw [← Bool.decide_and, ← Bool.decide_and]; exact decide_eq_decide.mpr b
  · rw [← Bool.decide_and, ← Bool.decide_and]; exact decide_eq_decide.mpr c
  · rw [← Bool.decide_and]; exact decide_eq_false (fun h => d h.1 h.2)
  · rw [← Bool.decide_and]; exact decide_eq_false (fun h => e h.1 h.2)

/-- The relations between the six conditions, over plain real coordinates. -/
lemma rel (x y z : ℝ) :
    ((0 < x ∧ 0 < y) ↔ ((0 < x ∧ 0 < y) ∧ z < 1) ∨ ((0 < x ∧ 0 < y) ∧ 0 < z)) ∧
    ((0 < x ∧ 1 + 2 * x + 2 * y < z) ∧ (0 < y ∧ 1 + 2 * x + 2 * y < z) ↔
      (0 < x ∧ 1 + 2 * x + 2 * y < z) ∧ (0 < x ∧ 0 < y)) ∧
    ((0 < x ∧ 1 + 2 * x + 2 * y < z) ∧ (0 < y ∧ 1 + 2 * x + 2 * y < z) ↔
      (0 < y ∧ 1 + 2 * x + 2 * y < z) ∧ (0 < x ∧ 0 < y)) ∧
    (z < 0 → ¬((0 < x ∧ 0 < y) ∧ 0 < z)) ∧
    ((0 < x ∧ 1 + 2 * x + 2 * y < z) → ¬((0 < x ∧ 0 < y) ∧ z < 1)) := by
  refine ⟨⟨fun h => ?_, ?_⟩, by tauto, by tauto, ?_, ?_⟩
  · rcases lt_or_ge z 1 with g | g
    · exact Or.inl ⟨h, g⟩
    · exact Or.inr ⟨h, by linarith⟩
  · rintro (h | h) <;> exact h.1
  · rintro a ⟨_, c⟩; linarith
  · rintro ⟨_, a⟩ ⟨⟨b, c⟩, d⟩; linarith

lemma word_mem (σ : Finset (Fin 6)) (p : E) (h : ∀ i, p ∈ U i ↔ i ∈ σ) :
    σ ∈ codeF := by
  have h0 : (p 2 < 0) ↔ 0 ∈ σ := h 0
  have h1 : (0 < p 0 ∧ 1 + 2 * p 0 + 2 * p 1 < p 2) ↔ 1 ∈ σ := h 1
  have h2 : (0 < p 1 ∧ 1 + 2 * p 0 + 2 * p 1 < p 2) ↔ 2 ∈ σ := h 2
  have h3 : (0 < p 0 ∧ 0 < p 1) ↔ 3 ∈ σ := h 3
  have h4 : ((0 < p 0 ∧ 0 < p 1) ∧ p 2 < 1) ↔ 4 ∈ σ := h 4
  have h5 : ((0 < p 0 ∧ 0 < p 1) ∧ 0 < p 2) ↔ 5 ∈ σ := h 5
  obtain ⟨a, b, c, d, e⟩ := rel (p 0) (p 1) (p 2)
  rw [h4, h5, h3] at a
  rw [h1, h2, h3] at b
  rw [h1, h2, h3] at c
  rw [h0, h5] at d
  rw [h1, h4] at e
  exact words σ a b c d e

/-- A point with coordinates `x, y, z` carries the word `σ` once the six conditions match. -/
lemma pt (σ : Finset (Fin 6)) (x y z : ℝ)
    (h0 : (z < 0) ↔ 0 ∈ σ) (h1 : (0 < x ∧ 1 + 2 * x + 2 * y < z) ↔ 1 ∈ σ)
    (h2 : (0 < y ∧ 1 + 2 * x + 2 * y < z) ↔ 2 ∈ σ) (h3 : (0 < x ∧ 0 < y) ↔ 3 ∈ σ)
    (h4 : ((0 < x ∧ 0 < y) ∧ z < 1) ↔ 4 ∈ σ)
    (h5 : ((0 < x ∧ 0 < y) ∧ 0 < z) ↔ 5 ∈ σ) : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ σ := by
  refine ⟨!₂[x, y, z], fun i => ?_⟩
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

lemma word_real (σ : Finset (Fin 6)) (h : σ ∈ codeF) :
    ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ σ := by
  simp only [codeF, Finset.mem_insert,
    Finset.mem_singleton] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · apply pt _ 1 1 9 <;> norm_num <;> decide
  · apply pt _ 1 1 (-1) <;> norm_num <;> decide
  · apply pt _ 1 1 (1/2) <;> norm_num <;> decide
  · apply pt _ 1 (-5) (-1) <;> norm_num <;> decide
  · apply pt _ (-5) 1 (-1) <;> norm_num <;> decide
  · apply pt _ 1 1 0 <;> norm_num <;> decide
  · apply pt _ 1 1 2 <;> norm_num <;> decide
  · apply pt _ (-1) (-1) (-9) <;> norm_num <;> decide
  · apply pt _ 1 (-5) 1 <;> norm_num <;> decide
  · apply pt _ (-5) 1 1 <;> norm_num <;> decide
  · apply pt _ (-1) (-1) 0 <;> norm_num <;> decide

end NeuralSix

theorem OMA.solution : type_of% @OMA.S_neural_code_six_neurons_5max_1.main :=
  ⟨3, NeuralSix.U, ⟨NeuralSix.U_open, fun σ =>
    ⟨fun h => NeuralSix.word_real σ ((NeuralSix.code_eq σ).1 h),
      fun ⟨p, hp⟩ => (NeuralSix.code_eq σ).2 (NeuralSix.word_mem σ p hp)⟩⟩, NeuralSix.U_convex⟩
