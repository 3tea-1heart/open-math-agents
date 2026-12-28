import OMAStatements.S_neural_code_six_neurons_5max_5
import Mathlib

/-!
An explicit planar realization, with coordinates (x, y):
U1 = {2 < x}, U2 = {y < 1, x + y < 1}, U3 = {-1 < y, x < -2}, U4 = {-1 < y, -1 < x + y < 1},
U5 = {-1 < y < 1}, U6 = U5 with -1 < x + y.
-/

namespace NeuralFive

abbrev E := EuclideanSpace ℝ (Fin 2)

def U : Fin 6 → Set E :=
  ![{p | 2 < p 0},
    {p | p 1 < 1 ∧ p 0 + p 1 < 1},
    {p | -1 < p 1 ∧ p 0 < -2},
    {p | -1 < p 1 ∧ (-1 < p 0 + p 1 ∧ p 0 + p 1 < 1)},
    {p | -1 < p 1 ∧ p 1 < 1},
    {p | (-1 < p 1 ∧ p 1 < 1) ∧ -1 < p 0 + p 1}]

lemma cont (i : Fin 2) : Continuous (fun p : E => p i) := by fun_prop

lemma U_open (i : Fin 6) : IsOpen (U i) := by
  have h0 := cont 0
  have h1 := cont 1
  have a : IsOpen {p : E | 2 < p 0} := isOpen_lt continuous_const h0
  have b : IsOpen {p : E | p 1 < 1} := isOpen_lt h1 continuous_const
  have c : IsOpen {p : E | p 0 + p 1 < 1} := isOpen_lt (h0.add h1) continuous_const
  have d : IsOpen {p : E | -1 < p 1} := isOpen_lt continuous_const h1
  have e : IsOpen {p : E | p 0 < -2} := isOpen_lt h0 continuous_const
  have f : IsOpen {p : E | -1 < p 0 + p 1} := isOpen_lt continuous_const (h0.add h1)
  fin_cases i
  · exact a
  · exact b.inter c
  · exact d.inter e
  · exact d.inter (f.inter c)
  · exact d.inter b
  · exact (d.inter b).inter f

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
  have a : Convex ℝ {p : E | 2 < p 0} := by
    convert half (-1) 0 (-2) using 3; constructor <;> intro h <;> linarith
  have b : Convex ℝ {p : E | p 1 < 1} := by
    convert half 0 1 1 using 3; constructor <;> intro h <;> linarith
  have c : Convex ℝ {p : E | p 0 + p 1 < 1} := by
    convert half 1 1 1 using 3; constructor <;> intro h <;> linarith
  have d : Convex ℝ {p : E | -1 < p 1} := by
    convert half 0 (-1) 1 using 3; constructor <;> intro h <;> linarith
  have e : Convex ℝ {p : E | p 0 < -2} := by
    convert half 1 0 (-2) using 3; constructor <;> intro h <;> linarith
  have f : Convex ℝ {p : E | -1 < p 0 + p 1} := by
    convert half (-1) (-1) 1 using 3; constructor <;> intro h <;> linarith
  fin_cases i
  · exact a
  · exact b.inter c
  · exact d.inter e
  · exact d.inter (f.inter c)
  · exact d.inter b
  · exact (d.inter b).inter f

/-- The word with prescribed membership bits. -/
def ofB (b : Fin 6 → Bool) : Finset (Fin 6) := Finset.univ.filter (fun i => b i = true)

/-- The relations between the six regions. -/
def Rel (a0 a1 a2 a3 a4 a5 : Prop) : Prop :=
  (a5 → a4) ∧ (a4 → a1 ∨ a5) ∧ (a1 ∧ a5 → a3) ∧ (a3 ∧ a4 → a1 ∧ a5) ∧ (a3 ∧ a1 → a4) ∧
    (a2 ∧ a1 → a4) ∧ (a2 ∧ a4 → a1) ∧ (a2 → ¬a5) ∧ (a0 → ¬a2) ∧ (a0 → ¬a3) ∧ (a0 ∧ a4 → a5)

instance (a0 a1 a2 a3 a4 a5 : Prop) [Decidable a0] [Decidable a1] [Decidable a2] [Decidable a3]
    [Decidable a4] [Decidable a5] : Decidable (Rel a0 a1 a2 a3 a4 a5) := by
  unfold Rel; infer_instance

lemma wordsB : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    Rel (b0 = true) (b1 = true) (b2 = true) (b3 = true) (b4 = true) (b5 = true) →
    ofB ![b0, b1, b2, b3, b4, b5] ∈
      ({{1, 3, 4, 5}, {0, 4, 5}, {1, 2, 4}, {0, 1}, {2, 3}, {1, 4}, {4, 5}, {0}, {1},
        {2}, {3}, ∅} : Finset (Finset (Fin 6))) := by
  decide +kernel

/-- The words allowed by the relations of the six regions. -/
lemma words (σ : Finset (Fin 6))
    (h : Rel (0 ∈ σ) (1 ∈ σ) (2 ∈ σ) (3 ∈ σ) (4 ∈ σ) (5 ∈ σ)) :
    σ ∈ OMA.S_neural_code_six_neurons_5max_5.code := by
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
    Rel (2 < x)
      (y < 1 ∧ x + y < 1)
      (-1 < y ∧ x < -2)
      (-1 < y ∧ (-1 < x + y ∧ x + y < 1))
      (-1 < y ∧ y < 1)
      ((-1 < y ∧ y < 1) ∧ -1 < x + y) := by
  refine ⟨fun h => h.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩
    rcases lt_or_ge (x + y) 1 with g | g
    · exact Or.inl ⟨b, g⟩
    · exact Or.inr ⟨⟨a, b⟩, by linarith⟩
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩, e⟩; exact ⟨c, e, b⟩
  · rintro ⟨⟨a, b, c⟩, d, e⟩; exact ⟨⟨e, c⟩, ⟨d, e⟩, b⟩
  · rintro ⟨⟨a, b, c⟩, d, e⟩; exact ⟨a, d⟩
  · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨a, c⟩
  · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨d, by linarith⟩
  · rintro ⟨a, b⟩ ⟨⟨c, d⟩, e⟩; linarith
  · rintro a ⟨b, c⟩; linarith
  · rintro a ⟨b, c, d⟩; linarith
  · rintro ⟨a, b, c⟩; exact ⟨⟨b, c⟩, by linarith⟩

lemma word_mem (σ : Finset (Fin 6)) (p : E) (h : ∀ i, p ∈ U i ↔ i ∈ σ) :
    σ ∈ OMA.S_neural_code_six_neurons_5max_5.code := by
  have h0 : (2 < p 0) ↔ 0 ∈ σ := h 0
  have h1 : (p 1 < 1 ∧ p 0 + p 1 < 1) ↔ 1 ∈ σ := h 1
  have h2 : (-1 < p 1 ∧ p 0 < -2) ↔ 2 ∈ σ := h 2
  have h3 : (-1 < p 1 ∧ (-1 < p 0 + p 1 ∧ p 0 + p 1 < 1)) ↔ 3 ∈ σ := h 3
  have h4 : (-1 < p 1 ∧ p 1 < 1) ↔ 4 ∈ σ := h 4
  have h5 : ((-1 < p 1 ∧ p 1 < 1) ∧ -1 < p 0 + p 1) ↔ 5 ∈ σ := h 5
  have r := rel (p 0) (p 1)
  rw [propext h5, propext h3, propext h1, propext h2, propext h4, propext h0] at r
  exact words σ r

/-- A point with coordinates `x, y` carries the word `σ` once the six conditions match. -/
lemma pt (σ : Finset (Fin 6)) (x y : ℝ)
    (h0 : (2 < x) ↔ 0 ∈ σ)
    (h1 : (y < 1 ∧ x + y < 1) ↔ 1 ∈ σ)
    (h2 : (-1 < y ∧ x < -2) ↔ 2 ∈ σ)
    (h3 : (-1 < y ∧ (-1 < x + y ∧ x + y < 1)) ↔ 3 ∈ σ)
    (h4 : (-1 < y ∧ y < 1) ↔ 4 ∈ σ)
    (h5 : ((-1 < y ∧ y < 1) ∧ -1 < x + y) ↔ 5 ∈ σ) :
    ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ σ := by
  refine ⟨!₂[x, y], fun i => ?_⟩
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

lemma word_real (σ : Finset (Fin 6)) (h : σ ∈ OMA.S_neural_code_six_neurons_5max_5.code) :
    ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ σ := by
  have h := Finset.mem_coe.mp h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · apply pt _ (0) (0) <;> norm_num <;> decide
  · apply pt _ (3) (0) <;> norm_num <;> decide
  · apply pt _ (-3) (0) <;> norm_num <;> decide
  · apply pt _ (3) (-3) <;> norm_num <;> decide
  · apply pt _ (-3) (3) <;> norm_num <;> decide
  · apply pt _ (-3/2) (0) <;> norm_num <;> decide
  · apply pt _ (3/2) (0) <;> norm_num <;> decide
  · apply pt _ (3) (3) <;> norm_num <;> decide
  · apply pt _ (0) (-3) <;> norm_num <;> decide
  · apply pt _ (-3) (1) <;> norm_num <;> decide
  · apply pt _ (-2) (2) <;> norm_num <;> decide
  · apply pt _ (0) (1) <;> norm_num <;> decide

end NeuralFive

theorem OMA.solution : type_of% @OMA.S_neural_code_six_neurons_5max_5.main :=
  ⟨2, NeuralFive.U, ⟨NeuralFive.U_open, fun σ =>
    ⟨NeuralFive.word_real σ, fun ⟨p, hp⟩ => NeuralFive.word_mem σ p hp⟩⟩, NeuralFive.U_convex⟩
