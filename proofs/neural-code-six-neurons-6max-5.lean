import OMAStatements.S_neural_code_six_neurons_6max_5
import Mathlib

/-!
An explicit realization in four-space, with coordinates (x, y, z, w):
U1 = {4 < x + y + z + w}, U2 = {y, z, w < 1}, U3 = {x, z, w < 1},
U4 = {x, y, w < 1, w < z}, U5 = {x, y, z < 1}, U6 = {x, y, z < 1, z < w}.
-/

namespace NeuralSixFive

abbrev E := EuclideanSpace ℝ (Fin 4)

def U : Fin 6 → Set E :=
  ![{p | 4 < p 0 + p 1 + p 2 + p 3},
    {p | p 1 < 1 ∧ p 2 < 1 ∧ p 3 < 1},
    {p | p 0 < 1 ∧ p 2 < 1 ∧ p 3 < 1},
    {p | p 0 < 1 ∧ p 1 < 1 ∧ p 3 < 1 ∧ p 3 < p 2},
    {p | p 0 < 1 ∧ p 1 < 1 ∧ p 2 < 1},
    {p | p 0 < 1 ∧ p 1 < 1 ∧ p 2 < 1 ∧ p 2 < p 3}]

/-- An open half-space. -/
def H (a b c d e : ℝ) : Set E := {p | a * p 0 + b * p 1 + c * p 2 + d * p 3 < e}

lemma H_open (a b c d e : ℝ) : IsOpen (H a b c d e) :=
  isOpen_lt (by fun_prop) continuous_const

lemma H_convex (a b c d e : ℝ) : Convex ℝ (H a b c d e) := by
  intro p hp q hq s t hs ht hst
  have h := (convex_Iio e) (show _ ∈ Set.Iio e from hp) (show _ ∈ Set.Iio e from hq) hs ht hst
  simp only [Set.mem_Iio, smul_eq_mul] at h
  simp only [H, Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine lt_of_eq_of_lt ?_ h
  ring

lemma good (i : Fin 6) : IsOpen (U i) ∧ Convex ℝ (U i) := by
  have mk : ∀ {S T : Set E}, IsOpen S ∧ Convex ℝ S → IsOpen T ∧ Convex ℝ T →
      IsOpen (S ∩ T) ∧ Convex ℝ (S ∩ T) := fun h g => ⟨h.1.inter g.1, h.2.inter g.2⟩
  have hs : ∀ (a b c d e : ℝ) (S : Set E), S = H a b c d e → IsOpen S ∧ Convex ℝ S := by
    rintro a b c d e S rfl
    exact ⟨H_open a b c d e, H_convex a b c d e⟩
  have a : IsOpen {p : E | 4 < p 0 + p 1 + p 2 + p 3} ∧ Convex ℝ {p : E | 4 < p 0 + p 1 + p 2 + p 3} := by
    apply hs (-1) (-1) (-1) (-1) (-4)
    ext p
    simp only [H, Set.mem_setOf_eq]
    constructor <;> intro h <;> linarith
  have x : IsOpen {p : E | p 0 < 1} ∧ Convex ℝ {p : E | p 0 < 1} := by
    apply hs 1 0 0 0 1
    ext p
    simp only [H, Set.mem_setOf_eq]
    constructor <;> intro h <;> linarith
  have y : IsOpen {p : E | p 1 < 1} ∧ Convex ℝ {p : E | p 1 < 1} := by
    apply hs 0 1 0 0 1
    ext p
    simp only [H, Set.mem_setOf_eq]
    constructor <;> intro h <;> linarith
  have z : IsOpen {p : E | p 2 < 1} ∧ Convex ℝ {p : E | p 2 < 1} := by
    apply hs 0 0 1 0 1
    ext p
    simp only [H, Set.mem_setOf_eq]
    constructor <;> intro h <;> linarith
  have w : IsOpen {p : E | p 3 < 1} ∧ Convex ℝ {p : E | p 3 < 1} := by
    apply hs 0 0 0 1 1
    ext p
    simp only [H, Set.mem_setOf_eq]
    constructor <;> intro h <;> linarith
  have l : IsOpen {p : E | p 3 < p 2} ∧ Convex ℝ {p : E | p 3 < p 2} := by
    apply hs 0 0 (-1) 1 0
    ext p
    simp only [H, Set.mem_setOf_eq]
    constructor <;> intro h <;> linarith
  have m : IsOpen {p : E | p 2 < p 3} ∧ Convex ℝ {p : E | p 2 < p 3} := by
    apply hs 0 0 1 (-1) 0
    ext p
    simp only [H, Set.mem_setOf_eq]
    constructor <;> intro h <;> linarith
  fin_cases i
  · exact a
  · exact mk y (mk z w)
  · exact mk x (mk z w)
  · exact mk x (mk y (mk w l))
  · exact mk x (mk y z)
  · exact mk x (mk y (mk z m))

/-- The word with prescribed membership bits. -/
def ofB (b : Fin 6 → Bool) : Finset (Fin 6) := Finset.univ.filter (fun i => b i = true)

/-- The relations between the six regions. -/
def Rel (a0 a1 a2 a3 a4 a5 : Prop) : Prop :=
  (a5 → a4) ∧ (a1 ∧ a2 → a4) ∧ (a1 ∧ a4 → a2) ∧ (a2 ∧ a4 → a1) ∧ (a3 ∧ a1 → a2) ∧
    (a3 ∧ a2 → a1) ∧ (a3 ∧ a4 → a1) ∧ (a4 → a1 ∨ a5) ∧ (a3 → ¬a5) ∧ (a0 → ¬(a1 ∧ a2))

instance (a0 a1 a2 a3 a4 a5 : Prop) [Decidable a0] [Decidable a1] [Decidable a2] [Decidable a3]
    [Decidable a4] [Decidable a5] : Decidable (Rel a0 a1 a2 a3 a4 a5) := by
  unfold Rel; infer_instance

lemma wordsB : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    Rel (b0 = true) (b1 = true) (b2 = true) (b3 = true) (b4 = true) (b5 = true) →
    ofB ![b0, b1, b2, b3, b4, b5] ∈
      ({{1, 2, 3, 4}, {1, 2, 4, 5}, {0, 4, 5}, {0, 1}, {0, 2}, {0, 3}, {1, 2, 4}, {4, 5},
        {0}, {1}, {2}, {3}, ∅} : Finset (Finset (Fin 6))) := by
  decide +kernel

/-- The words allowed by the relations of the six regions. -/
lemma words (σ : Finset (Fin 6))
    (h : Rel (0 ∈ σ) (1 ∈ σ) (2 ∈ σ) (3 ∈ σ) (4 ∈ σ) (5 ∈ σ)) : σ ∈ OMA.S_neural_code_six_neurons_6max_5.code := by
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
lemma rel (x y z w : ℝ) :
    Rel (4 < x + y + z + w) (y < 1 ∧ z < 1 ∧ w < 1) (x < 1 ∧ z < 1 ∧ w < 1)
      (x < 1 ∧ y < 1 ∧ w < 1 ∧ w < z) (x < 1 ∧ y < 1 ∧ z < 1) (x < 1 ∧ y < 1 ∧ z < 1 ∧ z < w) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b, c, d⟩; exact ⟨a, b, c⟩
  · rintro ⟨⟨a, b, c⟩, d, e, f⟩; exact ⟨d, a, b⟩
  · rintro ⟨⟨a, b, c⟩, d, e, f⟩; exact ⟨d, b, c⟩
  · rintro ⟨⟨a, b, c⟩, d, e, f⟩; exact ⟨e, b, c⟩
  · rintro ⟨⟨a, b, c, d⟩, e, f, g⟩; exact ⟨a, f, g⟩
  · rintro ⟨⟨a, b, c, d⟩, e, f, g⟩; exact ⟨b, f, g⟩
  · rintro ⟨⟨a, b, c, d⟩, e, f, g⟩; exact ⟨b, g, c⟩
  · rintro ⟨a, b, c⟩
    rcases lt_or_ge w 1 with g | g
    · exact Or.inl ⟨b, c, g⟩
    · exact Or.inr ⟨a, b, c, by linarith⟩
  · rintro ⟨a, b, c, d⟩ ⟨e, f, g, h⟩; linarith
  · rintro h ⟨⟨a, b, c⟩, d, e, f⟩; linarith

lemma word_mem (σ : Finset (Fin 6)) (p : E) (h : ∀ i, p ∈ U i ↔ i ∈ σ) : σ ∈ OMA.S_neural_code_six_neurons_6max_5.code := by
  have h0 : (4 < p 0 + p 1 + p 2 + p 3) ↔ 0 ∈ σ := h 0
  have h1 : (p 1 < 1 ∧ p 2 < 1 ∧ p 3 < 1) ↔ 1 ∈ σ := h 1
  have h2 : (p 0 < 1 ∧ p 2 < 1 ∧ p 3 < 1) ↔ 2 ∈ σ := h 2
  have h3 : (p 0 < 1 ∧ p 1 < 1 ∧ p 3 < 1 ∧ p 3 < p 2) ↔ 3 ∈ σ := h 3
  have h4 : (p 0 < 1 ∧ p 1 < 1 ∧ p 2 < 1) ↔ 4 ∈ σ := h 4
  have h5 : (p 0 < 1 ∧ p 1 < 1 ∧ p 2 < 1 ∧ p 2 < p 3) ↔ 5 ∈ σ := h 5
  have r := rel (p 0) (p 1) (p 2) (p 3)
  rw [propext h5, propext h3, propext h4, propext h0, propext h1, propext h2] at r
  exact words σ r

/-- A point with given coordinates carries the word `σ` once the six conditions match. -/
lemma pt (σ : Finset (Fin 6)) (x y z w : ℝ)
    (h0 : (4 < x + y + z + w) ↔ 0 ∈ σ)
    (h1 : (y < 1 ∧ z < 1 ∧ w < 1) ↔ 1 ∈ σ)
    (h2 : (x < 1 ∧ z < 1 ∧ w < 1) ↔ 2 ∈ σ)
    (h3 : (x < 1 ∧ y < 1 ∧ w < 1 ∧ w < z) ↔ 3 ∈ σ)
    (h4 : (x < 1 ∧ y < 1 ∧ z < 1) ↔ 4 ∈ σ)
    (h5 : (x < 1 ∧ y < 1 ∧ z < 1 ∧ z < w) ↔ 5 ∈ σ) :
    ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ σ := by
  refine ⟨!₂[x, y, z, w], fun i => ?_⟩
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

lemma word_real (σ : Finset (Fin 6)) (h : σ ∈ OMA.S_neural_code_six_neurons_6max_5.code) : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ σ := by
  have h := Finset.mem_coe.mp h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · apply pt _ (0) (0) (1/2) (0) <;> norm_num <;> decide
  · apply pt _ (0) (0) (0) (1/2) <;> norm_num <;> decide
  · apply pt _ (0) (0) (0) (5) <;> norm_num <;> decide
  · apply pt _ (5) (0) (0) (0) <;> norm_num <;> decide
  · apply pt _ (0) (5) (0) (0) <;> norm_num <;> decide
  · apply pt _ (0) (0) (5) (0) <;> norm_num <;> decide
  · apply pt _ (0) (0) (0) (0) <;> norm_num <;> decide
  · apply pt _ (0) (0) (0) (2) <;> norm_num <;> decide
  · apply pt _ (5) (5) (0) (0) <;> norm_num <;> decide
  · apply pt _ (2) (0) (0) (0) <;> norm_num <;> decide
  · apply pt _ (0) (2) (0) (0) <;> norm_num <;> decide
  · apply pt _ (0) (0) (2) (0) <;> norm_num <;> decide
  · apply pt _ (2) (2) (-5) (0) <;> norm_num <;> decide

end NeuralSixFive

theorem OMA.solution : type_of% @OMA.S_neural_code_six_neurons_6max_5.main :=
  ⟨4, NeuralSixFive.U, ⟨fun i => (NeuralSixFive.good i).1, fun σ =>
    ⟨NeuralSixFive.word_real σ, fun ⟨p, hp⟩ => NeuralSixFive.word_mem σ p hp⟩⟩,
    fun i => (NeuralSixFive.good i).2⟩
