import OMAStatements.S_neural_code_six_neurons_6max_6
import Mathlib

/-!
An explicit planar realization, with coordinates (x, y):
U1 = (x < 5y), U2 = (0 < y, 12 < x + y), U3 = (y < 1, 10y < x), U4 = (0 < y, 10y < x < 10y + 1),
U5 = (0 < y < 1), U6 = (0 < y < 1, x < 10y + 1).
-/

namespace NeuralSixSix

abbrev E := EuclideanSpace ℝ (Fin 2)

def U : Fin 6 → Set E :=
  ![{p | p 0 < 5 * p 1},
    {p | 0 < p 1 ∧ 12 < p 0 + p 1},
    {p | p 1 < 1 ∧ 10 * p 1 < p 0},
    {p | 0 < p 1 ∧ 10 * p 1 < p 0 ∧ p 0 < 10 * p 1 + 1},
    {p | 0 < p 1 ∧ p 1 < 1},
    {p | 0 < p 1 ∧ p 1 < 1 ∧ p 0 < 10 * p 1 + 1}]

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

lemma half_open (a b c : ℝ) : IsOpen {p : E | a * p 0 + b * p 1 < c} :=
  isOpen_lt (by fun_prop) continuous_const

/-- Each region is an intersection of open half-planes. -/
lemma U_eq : U = ![{p : E | 1 * p 0 + (-5) * p 1 < 0},
    {p : E | 0 * p 0 + (-1) * p 1 < 0} ∩ {p : E | (-1) * p 0 + (-1) * p 1 < (-12)},
    {p : E | 0 * p 0 + 1 * p 1 < 1} ∩ {p : E | (-1) * p 0 + 10 * p 1 < 0},
    ({p : E | 0 * p 0 + (-1) * p 1 < 0} ∩ {p : E | (-1) * p 0 + 10 * p 1 < 0}) ∩ {p : E | 1 * p 0 + (-10) * p 1 < 1},
    {p : E | 0 * p 0 + (-1) * p 1 < 0} ∩ {p : E | 0 * p 0 + 1 * p 1 < 1},
    ({p : E | 0 * p 0 + (-1) * p 1 < 0} ∩ {p : E | 0 * p 0 + 1 * p 1 < 1}) ∩ {p : E | 1 * p 0 + (-10) * p 1 < 1}] := by
  funext i
  ext p
  fin_cases i
  · change (p 0 < 5 * p 1) ↔ (1 * p 0 + (-5) * p 1 < 0)
    constructor <;> intro h <;> linarith
  · change (0 < p 1 ∧ 12 < p 0 + p 1) ↔ (0 * p 0 + (-1) * p 1 < 0 ∧ (-1) * p 0 + (-1) * p 1 < (-12))
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · change (p 1 < 1 ∧ 10 * p 1 < p 0) ↔ (0 * p 0 + 1 * p 1 < 1 ∧ (-1) * p 0 + 10 * p 1 < 0)
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · change (0 < p 1 ∧ 10 * p 1 < p 0 ∧ p 0 < 10 * p 1 + 1) ↔ ((0 * p 0 + (-1) * p 1 < 0 ∧ (-1) * p 0 + 10 * p 1 < 0) ∧ 1 * p 0 + (-10) * p 1 < 1)
    constructor
    · rintro ⟨h1, h2, h3⟩; refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith
    · rintro ⟨⟨h1, h2⟩, h3⟩; refine ⟨?_, ?_, ?_⟩ <;> linarith
  · change (0 < p 1 ∧ p 1 < 1) ↔ (0 * p 0 + (-1) * p 1 < 0 ∧ 0 * p 0 + 1 * p 1 < 1)
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · change (0 < p 1 ∧ p 1 < 1 ∧ p 0 < 10 * p 1 + 1) ↔ ((0 * p 0 + (-1) * p 1 < 0 ∧ 0 * p 0 + 1 * p 1 < 1) ∧ 1 * p 0 + (-10) * p 1 < 1)
    constructor
    · rintro ⟨h1, h2, h3⟩; refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith
    · rintro ⟨⟨h1, h2⟩, h3⟩; refine ⟨?_, ?_, ?_⟩ <;> linarith

lemma U_open (i : Fin 6) : IsOpen (U i) := by
  rw [U_eq]
  fin_cases i
  · exact (half_open _ _ _)
  · exact (half_open _ _ _).inter (half_open _ _ _)
  · exact (half_open _ _ _).inter (half_open _ _ _)
  · exact ((half_open _ _ _).inter (half_open _ _ _)).inter (half_open _ _ _)
  · exact (half_open _ _ _).inter (half_open _ _ _)
  · exact ((half_open _ _ _).inter (half_open _ _ _)).inter (half_open _ _ _)

lemma U_convex (i : Fin 6) : Convex ℝ (U i) := by
  rw [U_eq]
  fin_cases i
  · exact (half _ _ _)
  · exact (half _ _ _).inter (half _ _ _)
  · exact (half _ _ _).inter (half _ _ _)
  · exact ((half _ _ _).inter (half _ _ _)).inter (half _ _ _)
  · exact (half _ _ _).inter (half _ _ _)
  · exact ((half _ _ _).inter (half _ _ _)).inter (half _ _ _)

/-- The word with prescribed membership bits. -/
def ofB (b : Fin 6 → Bool) : Finset (Fin 6) := Finset.univ.filter (fun i => b i = true)

/-- The relations between the six regions. -/
def Rel (a0 a1 a2 a3 a4 a5 : Prop) : Prop :=
  (a5 → a4) ∧ (a4 → a2 ∨ a5) ∧ (a2 ∧ a5 → a3) ∧ (a3 ∧ a4 → a2 ∧ a5) ∧ (a2 ∧ a3 → a4) ∧
    (a0 ∧ a2 → ¬a4) ∧ (a0 → ¬a3) ∧ (a1 ∧ a2 → a4) ∧ (a1 → ¬a5)

instance (a0 a1 a2 a3 a4 a5 : Prop) [Decidable a0] [Decidable a1] [Decidable a2] [Decidable a3]
    [Decidable a4] [Decidable a5] : Decidable (Rel a0 a1 a2 a3 a4 a5) := by
  unfold Rel; infer_instance

lemma wordsB : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    Rel (b0 = true) (b1 = true) (b2 = true) (b3 = true) (b4 = true) (b5 = true) →
    ofB ![b0, b1, b2, b3, b4, b5] ∈
      ({{2, 3, 4, 5}, {0, 4, 5}, {1, 2, 4}, {0, 1}, {0, 2}, {1, 3}, {2, 4}, {4, 5}, {0}, {1}, {2}, {3}, ∅} :
        Finset (Finset (Fin 6))) := by
  decide +kernel

/-- The words allowed by the relations of the six regions. -/
lemma words (σ : Finset (Fin 6))
    (h : Rel (0 ∈ σ) (1 ∈ σ) (2 ∈ σ) (3 ∈ σ) (4 ∈ σ) (5 ∈ σ)) :
    σ ∈ OMA.S_neural_code_six_neurons_6max_6.code := by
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
    Rel (x < 5 * y) (0 < y ∧ 12 < x + y) (y < 1 ∧ 10 * y < x) (0 < y ∧ 10 * y < x ∧ x < 10 * y + 1) (0 < y ∧ y < 1) (0 < y ∧ y < 1 ∧ x < 10 * y + 1) := by
  refine ⟨fun h => ⟨h.1, h.2.1⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩
    rcases lt_or_ge (10 * y) x with g | g
    · exact Or.inl ⟨b, g⟩
    · exact Or.inr ⟨a, b, by linarith⟩
  · rintro ⟨⟨a, b⟩, c, d, e⟩; exact ⟨c, b, e⟩
  · rintro ⟨⟨a, b, c⟩, d, e⟩; exact ⟨⟨e, b⟩, d, e, c⟩
  · rintro ⟨⟨a, b⟩, c, d, e⟩; exact ⟨c, a⟩
  · rintro ⟨a, b, c⟩ ⟨d, e⟩; linarith
  · rintro a ⟨b, c, d⟩; linarith
  · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨a, c⟩
  · rintro ⟨a, b⟩ ⟨c, d, e⟩; linarith

lemma word_mem (σ : Finset (Fin 6)) (p : E) (h : ∀ i, p ∈ U i ↔ i ∈ σ) :
    σ ∈ OMA.S_neural_code_six_neurons_6max_6.code := by
  have h0 : (p 0 < 5 * p 1) ↔ 0 ∈ σ := h 0
  have h1 : (0 < p 1 ∧ 12 < p 0 + p 1) ↔ 1 ∈ σ := h 1
  have h2 : (p 1 < 1 ∧ 10 * p 1 < p 0) ↔ 2 ∈ σ := h 2
  have h3 : (0 < p 1 ∧ 10 * p 1 < p 0 ∧ p 0 < 10 * p 1 + 1) ↔ 3 ∈ σ := h 3
  have h4 : (0 < p 1 ∧ p 1 < 1) ↔ 4 ∈ σ := h 4
  have h5 : (0 < p 1 ∧ p 1 < 1 ∧ p 0 < 10 * p 1 + 1) ↔ 5 ∈ σ := h 5
  have r := rel (p 0) (p 1)
  rw [propext h0, propext h1, propext h2, propext h3, propext h5, propext h4] at r
  exact words σ r

/-- A point with coordinates `x, y` carries the word `σ` once the six conditions match. -/
lemma pt (σ : Finset (Fin 6)) (x y : ℝ)
    (h0 : (x < 5 * y) ↔ 0 ∈ σ)
    (h1 : (0 < y ∧ 12 < x + y) ↔ 1 ∈ σ)
    (h2 : (y < 1 ∧ 10 * y < x) ↔ 2 ∈ σ)
    (h3 : (0 < y ∧ 10 * y < x ∧ x < 10 * y + 1) ↔ 3 ∈ σ)
    (h4 : (0 < y ∧ y < 1) ↔ 4 ∈ σ)
    (h5 : (0 < y ∧ y < 1 ∧ x < 10 * y + 1) ↔ 5 ∈ σ) :
    ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ σ := by
  refine ⟨!₂[x, y], fun i => ?_⟩
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

lemma word_real (σ : Finset (Fin 6)) (h : σ ∈ OMA.S_neural_code_six_neurons_6max_6.code) :
    ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ σ := by
  have h := Finset.mem_coe.mp h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · apply pt _ (3/2) (1/8) <;> norm_num <;> decide
  · apply pt _ (0) (1/8) <;> norm_num <;> decide
  · apply pt _ (45/4) (7/8) <;> norm_num <;> decide
  · apply pt _ (0) (97/8) <;> norm_num <;> decide
  · apply pt _ (-3/4) (-1/8) <;> norm_num <;> decide
  · apply pt _ (23/2) (9/8) <;> norm_num <;> decide
  · apply pt _ (9/4) (1/8) <;> norm_num <;> decide
  · apply pt _ (3/4) (1/8) <;> norm_num <;> decide
  · apply pt _ (-1/4) (0) <;> norm_num <;> decide
  · apply pt _ (41/4) (15/8) <;> norm_num <;> decide
  · apply pt _ (0) (-1/8) <;> norm_num <;> decide
  · apply pt _ (41/4) (1) <;> norm_num <;> decide
  · apply pt _ (0) (0) <;> norm_num <;> decide

end NeuralSixSix

theorem OMA.solution : type_of% @OMA.S_neural_code_six_neurons_6max_6.main :=
  ⟨2, NeuralSixSix.U, ⟨NeuralSixSix.U_open, fun σ =>
    ⟨NeuralSixSix.word_real σ, fun ⟨p, hp⟩ => NeuralSixSix.word_mem σ p hp⟩⟩, NeuralSixSix.U_convex⟩
