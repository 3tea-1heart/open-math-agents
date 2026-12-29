import OMAStatements.S_neural_code_six_neurons_5max_7
import Mathlib

/-!
An explicit planar realization, with coordinates (x, y):
U1 = {0 < y, -3 < x + y}, U2 = {x < -5}, U3 = {0 < y < 1}, U4 = {x < y < x + 1, y < 1},
U5 = U3 with x < -2, U6 = U2 with y < 1.
-/

namespace NeuralSeven

abbrev E := EuclideanSpace ℝ (Fin 2)

def U : Fin 6 → Set E :=
  ![{p | 0 < p 1 ∧ -3 < p 0 + p 1},
    {p | p 0 < -5},
    {p | 0 < p 1 ∧ p 1 < 1},
    {p | (p 0 < p 1 ∧ p 1 < p 0 + 1) ∧ p 1 < 1},
    {p | (0 < p 1 ∧ p 1 < 1) ∧ p 0 < -2},
    {p | p 0 < -5 ∧ p 1 < 1}]

lemma cont (i : Fin 2) : Continuous (fun p : E => p i) := by fun_prop

lemma U_open (i : Fin 6) : IsOpen (U i) := by
  have h0 := cont 0
  have h1 := cont 1
  have a : IsOpen {p : E | 0 < p 1} := isOpen_lt continuous_const h1
  have b : IsOpen {p : E | -3 < p 0 + p 1} := isOpen_lt continuous_const (h0.add h1)
  have c : IsOpen {p : E | p 0 < -5} := isOpen_lt h0 continuous_const
  have d : IsOpen {p : E | p 1 < 1} := isOpen_lt h1 continuous_const
  have e : IsOpen {p : E | p 0 < p 1} := isOpen_lt h0 h1
  have f : IsOpen {p : E | p 1 < p 0 + 1} := isOpen_lt h1 (h0.add continuous_const)
  have g : IsOpen {p : E | p 0 < -2} := isOpen_lt h0 continuous_const
  fin_cases i
  · exact a.inter b
  · exact c
  · exact a.inter d
  · exact (e.inter f).inter d
  · exact (a.inter d).inter g
  · exact c.inter d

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
  have a : Convex ℝ {p : E | 0 < p 1} := by
    convert half 0 (-1) 0 using 3; constructor <;> intro h <;> linarith
  have b : Convex ℝ {p : E | -3 < p 0 + p 1} := by
    convert half (-1) (-1) 3 using 3; constructor <;> intro h <;> linarith
  have c : Convex ℝ {p : E | p 0 < -5} := by
    convert half 1 0 (-5) using 3; constructor <;> intro h <;> linarith
  have d : Convex ℝ {p : E | p 1 < 1} := by
    convert half 0 1 1 using 3; constructor <;> intro h <;> linarith
  have e : Convex ℝ {p : E | p 0 < p 1} := by
    convert half 1 (-1) 0 using 3; constructor <;> intro h <;> linarith
  have f : Convex ℝ {p : E | p 1 < p 0 + 1} := by
    convert half (-1) 1 1 using 3; constructor <;> intro h <;> linarith
  have g : Convex ℝ {p : E | p 0 < -2} := by
    convert half 1 0 (-2) using 3; constructor <;> intro h <;> linarith
  fin_cases i
  · exact a.inter b
  · exact c
  · exact a.inter d
  · exact (e.inter f).inter d
  · exact (a.inter d).inter g
  · exact c.inter d

/-- The word with prescribed membership bits. -/
def ofB (b : Fin 6 → Bool) : Finset (Fin 6) := Finset.univ.filter (fun i => b i = true)

/-- The relations between the six regions. -/
def Rel (a0 a1 a2 a3 a4 a5 : Prop) : Prop :=
  (a4 → a2) ∧ (a5 → a1) ∧ (a1 ∧ a2 → a4 ∧ a5) ∧ (a2 → a0 ∨ a4) ∧ (a0 → ¬a5) ∧
    (a3 ∧ a0 → a2) ∧ (a3 ∧ a2 → a0) ∧ (a3 → ¬a4) ∧ (a3 ∧ a1 → a5)

instance (a0 a1 a2 a3 a4 a5 : Prop) [Decidable a0] [Decidable a1] [Decidable a2] [Decidable a3]
    [Decidable a4] [Decidable a5] : Decidable (Rel a0 a1 a2 a3 a4 a5) := by
  unfold Rel; infer_instance

lemma wordsB : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    Rel (b0 = true) (b1 = true) (b2 = true) (b3 = true) (b4 = true) (b5 = true) →
    ofB ![b0, b1, b2, b3, b4, b5] ∈
      ({{1, 2, 4, 5}, {0, 2, 3}, {0, 2, 4}, {1, 3, 5}, {0, 1}, {0, 2}, {1, 5}, {2, 4}, {0}, {1},
        {3}, ∅} : Finset (Finset (Fin 6))) := by
  decide +kernel

/-- The words allowed by the relations of the six regions. -/
lemma words (σ : Finset (Fin 6))
    (h : Rel (0 ∈ σ) (1 ∈ σ) (2 ∈ σ) (3 ∈ σ) (4 ∈ σ) (5 ∈ σ)) :
    σ ∈ OMA.S_neural_code_six_neurons_5max_7.code := by
  have hσ : σ = ofB ![decide (0 ∈ σ), decide (1 ∈ σ), decide (2 ∈ σ), decide (3 ∈ σ),
      decide (4 ∈ σ), decide (5 ∈ σ)] := by
    ext i
    rw [ofB, Finset.mem_filter]
    fin_cases i <;> simp
  rw [hσ]
  apply Finset.mem_coe.mpr
  apply wordsB
  simpa only [decide_eq_true_eq] using h

/-- The relations hold for the six conditions, over plain real coordinates. -/
lemma rel (x y : ℝ) :
    Rel (0 < y ∧ -3 < x + y) (x < -5) (0 < y ∧ y < 1) ((x < y ∧ y < x + 1) ∧ y < 1)
      ((0 < y ∧ y < 1) ∧ x < -2) (x < -5 ∧ y < 1) := by
  refine ⟨fun h => h.1, fun h => h.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩; exact ⟨⟨b, by linarith⟩, a, b.2⟩
  · rintro ⟨a, b⟩
    rcases lt_or_ge (-3) (x + y) with g | g
    · exact Or.inl ⟨a, g⟩
    · exact Or.inr ⟨⟨a, b⟩, by linarith⟩
  · rintro ⟨a, b⟩ ⟨c, d⟩; linarith
  · rintro ⟨a, b⟩; exact ⟨b.1, a.2⟩
  · rintro ⟨⟨⟨a, b⟩, c⟩, d, e⟩; exact ⟨d, by linarith⟩
  · rintro ⟨⟨a, b⟩, c⟩ ⟨⟨d, e⟩, f⟩; linarith
  · rintro ⟨a, b⟩; exact ⟨b, a.2⟩

lemma word_mem (σ : Finset (Fin 6)) (p : E) (h : ∀ i, p ∈ U i ↔ i ∈ σ) :
    σ ∈ OMA.S_neural_code_six_neurons_5max_7.code := by
  have h0 : (0 < p 1 ∧ -3 < p 0 + p 1) ↔ 0 ∈ σ := h 0
  have h1 : (p 0 < -5) ↔ 1 ∈ σ := h 1
  have h2 : (0 < p 1 ∧ p 1 < 1) ↔ 2 ∈ σ := h 2
  have h3 : ((p 0 < p 1 ∧ p 1 < p 0 + 1) ∧ p 1 < 1) ↔ 3 ∈ σ := h 3
  have h4 : ((0 < p 1 ∧ p 1 < 1) ∧ p 0 < -2) ↔ 4 ∈ σ := h 4
  have h5 : (p 0 < -5 ∧ p 1 < 1) ↔ 5 ∈ σ := h 5
  have r := rel (p 0) (p 1)
  rw [propext h4, propext h5, propext h0, propext h1, propext h2, propext h3] at r
  exact words σ r

/-- A point with coordinates `x, y` carries the word `σ` once the six conditions match. -/
lemma pt (σ : Finset (Fin 6)) (x y : ℝ)
    (h0 : (0 < y ∧ -3 < x + y) ↔ 0 ∈ σ) (h1 : (x < -5) ↔ 1 ∈ σ) (h2 : (0 < y ∧ y < 1) ↔ 2 ∈ σ)
    (h3 : ((x < y ∧ y < x + 1) ∧ y < 1) ↔ 3 ∈ σ) (h4 : ((0 < y ∧ y < 1) ∧ x < -2) ↔ 4 ∈ σ)
    (h5 : (x < -5 ∧ y < 1) ↔ 5 ∈ σ) : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ σ := by
  refine ⟨!₂[x, y], fun i => ?_⟩
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

lemma word_real (σ : Finset (Fin 6)) (h : σ ∈ OMA.S_neural_code_six_neurons_5max_7.code) :
    ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ σ := by
  have h := Finset.mem_coe.mp h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · apply pt _ (-6) (1/2) <;> norm_num <;> decide
  · apply pt _ 0 (1/2) <;> norm_num <;> decide
  · apply pt _ (-5/2) (1/2) <;> norm_num <;> decide
  · apply pt _ (-6) (-11/2) <;> norm_num <;> decide
  · apply pt _ (-6) 5 <;> norm_num <;> decide
  · apply pt _ 5 (1/2) <;> norm_num <;> decide
  · apply pt _ (-6) 0 <;> norm_num <;> decide
  · apply pt _ (-4) (1/2) <;> norm_num <;> decide
  · apply pt _ 0 5 <;> norm_num <;> decide
  · apply pt _ (-6) 1 <;> norm_num <;> decide
  · apply pt _ (-3/2) (-1) <;> norm_num <;> decide
  · apply pt _ 5 (-5) <;> norm_num <;> decide

end NeuralSeven

theorem OMA.solution : type_of% @OMA.S_neural_code_six_neurons_5max_7.main :=
  ⟨2, NeuralSeven.U, ⟨NeuralSeven.U_open, fun σ =>
    ⟨NeuralSeven.word_real σ, fun ⟨p, hp⟩ => NeuralSeven.word_mem σ p hp⟩⟩, NeuralSeven.U_convex⟩
