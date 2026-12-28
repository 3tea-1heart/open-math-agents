import OMAStatements.S_neural_code_six_neurons_6max_3
import Mathlib

/-!
An explicit realization in the plane, with coordinates (x, y) and the neurons numbered 1 to 6:
U1 = {y < 0}, U2 = {0 < x < 3}, U3 = {2x < y, x < 1}, U4 = {3 < x}, U5 = {0 < x, 0 < y},
U6 = {2 < x, 0 < y}.
-/

namespace NeuralSixThree

abbrev E := EuclideanSpace ℝ (Fin 2)

/-- An open half-plane. -/
def H (a b c : ℝ) : Set E := {p | 0 < a * p 0 + b * p 1 + c}

lemma H_open (a b c : ℝ) : IsOpen (H a b c) :=
  isOpen_lt continuous_const (by fun_prop)

lemma H_convex (a b c : ℝ) : Convex ℝ (H a b c) := by
  intro p hp q hq s t hs ht hst
  simp only [H, Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at *
  have e : a * (s * p 0 + t * q 0) + b * (s * p 1 + t * q 1) + c
      = s * (a * p 0 + b * p 1 + c) + t * (a * q 0 + b * q 1 + c) := by
    linear_combination (-c) * hst
  rw [e]
  rcases hs.eq_or_lt with h | h
  · have : t = 1 := by linarith
    subst h; subst this; linarith
  · have h1 := mul_pos h hp
    have h2 := mul_nonneg ht hq.le
    linarith

def U : Fin 6 → Set E :=
  ![H 0 (-1) 0,
    H 1 0 0 ∩ H (-1) 0 3,
    H (-2) 1 0 ∩ H (-1) 0 1,
    H 1 0 (-3),
    H 1 0 0 ∩ H 0 1 0,
    H 1 0 (-2) ∩ H 0 1 0]

lemma U_open (i : Fin 6) : IsOpen (U i) := by
  fin_cases i
  · exact H_open _ _ _
  · exact (H_open _ _ _).inter (H_open _ _ _)
  · exact (H_open _ _ _).inter (H_open _ _ _)
  · exact H_open _ _ _
  · exact (H_open _ _ _).inter (H_open _ _ _)
  · exact (H_open _ _ _).inter (H_open _ _ _)

lemma U_convex (i : Fin 6) : Convex ℝ (U i) := by
  fin_cases i
  · exact H_convex _ _ _
  · exact (H_convex _ _ _).inter (H_convex _ _ _)
  · exact (H_convex _ _ _).inter (H_convex _ _ _)
  · exact H_convex _ _ _
  · exact (H_convex _ _ _).inter (H_convex _ _ _)
  · exact (H_convex _ _ _).inter (H_convex _ _ _)

/-- The six conditions at a point, in plain real coordinates. -/
lemma mem_all (p : E) :
    (p ∈ U 0 ↔ p 1 < 0) ∧ (p ∈ U 1 ↔ 0 < p 0 ∧ p 0 < 3) ∧
    (p ∈ U 2 ↔ 2 * p 0 < p 1 ∧ p 0 < 1) ∧ (p ∈ U 3 ↔ 3 < p 0) ∧
    (p ∈ U 4 ↔ 0 < p 0 ∧ 0 < p 1) ∧ (p ∈ U 5 ↔ 2 < p 0 ∧ 0 < p 1) := by
  have k1 : p ∈ H 0 (-1) 0 ↔ p 1 < 0 := by
    rw [H, Set.mem_setOf_eq]; constructor <;> intro h <;> linarith
  have k2 : p ∈ H 1 0 0 ↔ 0 < p 0 := by
    rw [H, Set.mem_setOf_eq]; constructor <;> intro h <;> linarith
  have k3 : p ∈ H (-1) 0 3 ↔ p 0 < 3 := by
    rw [H, Set.mem_setOf_eq]; constructor <;> intro h <;> linarith
  have k4 : p ∈ H (-2) 1 0 ↔ 2 * p 0 < p 1 := by
    rw [H, Set.mem_setOf_eq]; constructor <;> intro h <;> linarith
  have k5 : p ∈ H (-1) 0 1 ↔ p 0 < 1 := by
    rw [H, Set.mem_setOf_eq]; constructor <;> intro h <;> linarith
  have k6 : p ∈ H 1 0 (-3) ↔ 3 < p 0 := by
    rw [H, Set.mem_setOf_eq]; constructor <;> intro h <;> linarith
  have k7 : p ∈ H 0 1 0 ↔ 0 < p 1 := by
    rw [H, Set.mem_setOf_eq]; constructor <;> intro h <;> linarith
  have k8 : p ∈ H 1 0 (-2) ↔ 2 < p 0 := by
    rw [H, Set.mem_setOf_eq]; constructor <;> intro h <;> linarith
  exact ⟨k1, and_congr k2 k3, and_congr k4 k5, k6, and_congr k2 k7, and_congr k8 k7⟩

/-- The word with prescribed membership bits. -/
def ofB (b : Fin 6 → Bool) : Finset (Fin 6) := Finset.univ.filter (fun i => b i = true)

/-- The code of the statement as a finite set. -/
def codeF : Finset (Finset (Fin 6)) :=
  {{1, 2, 4}, {1, 4, 5}, {3, 4, 5}, {0, 1}, {0, 2}, {0, 3}, {1, 4}, {4, 5}, {0}, {1}, {2}, {3}, ∅}

lemma wordsB : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    ((b5 = true → b4 = true) ∧ (b4 = true → b1 = true ∨ b5 = true) ∧
      (b0 = true → ¬ b4 = true) ∧ (b1 = true → ¬ b3 = true) ∧ (b2 = true → ¬ b3 = true) ∧
      (b2 = true → ¬ b5 = true) ∧ (b1 = true ∧ b2 = true → b4 = true) ∧
      (b2 = true ∧ b4 = true → b1 = true) ∧ (b3 = true ∧ b4 = true → b5 = true)) →
    ofB ![b0, b1, b2, b3, b4, b5] ∈ OMA.S_neural_code_six_neurons_6max_3.code := by
  intro b0 b1 b2 b3 b4 b5 h
  change ofB ![b0, b1, b2, b3, b4, b5] ∈ codeF
  revert h
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide +kernel

/-- The relations between the six conditions, over plain real coordinates. -/
lemma rel (x y : ℝ) :
    (2 < x ∧ 0 < y → 0 < x ∧ 0 < y) ∧
    (0 < x ∧ 0 < y → (0 < x ∧ x < 3) ∨ (2 < x ∧ 0 < y)) ∧
    (y < 0 → ¬(0 < x ∧ 0 < y)) ∧
    (0 < x ∧ x < 3 → ¬(3 < x)) ∧
    (2 * x < y ∧ x < 1 → ¬(3 < x)) ∧
    (2 * x < y ∧ x < 1 → ¬(2 < x ∧ 0 < y)) ∧
    ((0 < x ∧ x < 3) ∧ (2 * x < y ∧ x < 1) → 0 < x ∧ 0 < y) ∧
    ((2 * x < y ∧ x < 1) ∧ (0 < x ∧ 0 < y) → 0 < x ∧ x < 3) ∧
    (3 < x ∧ (0 < x ∧ 0 < y) → 2 < x ∧ 0 < y) := by
  refine ⟨fun h => ⟨by linarith [h.1], h.2⟩, fun h => ?_, fun h g => by linarith [g.2],
    fun h g => by linarith [h.2], fun h g => by linarith [h.2],
    fun h g => by linarith [h.2, g.1], fun h => ⟨h.1.1, by linarith [h.1.1, h.2.1]⟩,
    fun h => ⟨h.2.1, by linarith [h.1.2]⟩, fun h => ⟨by linarith [h.1], h.2.2⟩⟩
  rcases lt_or_ge x 3 with g | g
  · exact Or.inl ⟨h.1, g⟩
  · exact Or.inr ⟨by linarith, h.2⟩

lemma word_mem (σ : Finset (Fin 6)) (p : E) (h : ∀ i, p ∈ U i ↔ i ∈ σ) :
    σ ∈ OMA.S_neural_code_six_neurons_6max_3.code := by
  have hσ : σ = ofB ![decide (0 ∈ σ), decide (1 ∈ σ), decide (2 ∈ σ), decide (3 ∈ σ),
      decide (4 ∈ σ), decide (5 ∈ σ)] := by
    ext i
    rw [ofB, Finset.mem_filter]
    fin_cases i <;> simp
  rw [hσ]
  apply wordsB
  simp only [decide_eq_true_eq]
  obtain ⟨m0, m1, m2, m3, m4, m5⟩ := mem_all p
  have r := rel (p 0) (p 1)
  rw [← m0, ← m1, ← m2, ← m3, ← m4, ← m5] at r
  simpa only [h] using r

/-- A point with coordinates `x, y` carries the word `σ` once the six conditions match. -/
lemma pt (σ : Finset (Fin 6)) (x y : ℝ)
    (h0 : y < 0 ↔ 0 ∈ σ) (h1 : (0 < x ∧ x < 3) ↔ 1 ∈ σ)
    (h2 : (2 * x < y ∧ x < 1) ↔ 2 ∈ σ) (h3 : 3 < x ↔ 3 ∈ σ)
    (h4 : (0 < x ∧ 0 < y) ↔ 4 ∈ σ) (h5 : (2 < x ∧ 0 < y) ↔ 5 ∈ σ) :
    ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ σ := by
  obtain ⟨m0, m1, m2, m3, m4, m5⟩ := mem_all !₂[x, y]
  refine ⟨!₂[x, y], fun i => ?_⟩
  fin_cases i
  · exact m0.trans h0
  · exact m1.trans h1
  · exact m2.trans h2
  · exact m3.trans h3
  · exact m4.trans h4
  · exact m5.trans h5

lemma word_real (σ : Finset (Fin 6)) (h : σ ∈ OMA.S_neural_code_six_neurons_6max_3.code) :
    ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ σ := by
  simp only [OMA.S_neural_code_six_neurons_6max_3.code, Finset.mem_coe, Finset.mem_insert,
    Finset.mem_singleton] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · apply pt _ (1/2) 2 <;> norm_num <;> decide
  · apply pt _ (5/2) 1 <;> norm_num <;> decide
  · apply pt _ 4 1 <;> norm_num <;> decide
  · apply pt _ 1 (-1) <;> norm_num <;> decide
  · apply pt _ (-2) (-1) <;> norm_num <;> decide
  · apply pt _ 4 (-1) <;> norm_num <;> decide
  · apply pt _ (3/2) 1 <;> norm_num <;> decide
  · apply pt _ 3 1 <;> norm_num <;> decide
  · apply pt _ 0 (-1) <;> norm_num <;> decide
  · apply pt _ 1 0 <;> norm_num <;> decide
  · apply pt _ (-1) 0 <;> norm_num <;> decide
  · apply pt _ 4 0 <;> norm_num <;> decide
  · apply pt _ 0 0 <;> norm_num <;> decide

end NeuralSixThree

theorem OMA.solution : type_of% @OMA.S_neural_code_six_neurons_6max_3.main :=
  ⟨2, NeuralSixThree.U, ⟨NeuralSixThree.U_open, fun σ =>
    ⟨NeuralSixThree.word_real σ, fun ⟨p, hp⟩ => NeuralSixThree.word_mem σ p hp⟩⟩,
    NeuralSixThree.U_convex⟩
