import OMAStatements.S_neural_code_six_neurons_5max_9
import Mathlib

/-!
An explicit realization in the plane, with coordinates (x, y) and the neurons numbered 1 to 6:
U1 = {x < 2y}, U2 = {2 < x}, U3 = {x < 1}, U4 = {y < 0}, U5 = {0 < x < 1},
U6 = {0 < x, y < 0}.
-/

namespace NeuralFiveNine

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
  ![H (-1) 2 0,
    H 1 0 (-2),
    H (-1) 0 1,
    H 0 (-1) 0,
    H 1 0 0 ∩ H (-1) 0 1,
    H 1 0 0 ∩ H 0 (-1) 0]

lemma U_open (i : Fin 6) : IsOpen (U i) := by
  fin_cases i
  · exact H_open _ _ _
  · exact H_open _ _ _
  · exact H_open _ _ _
  · exact H_open _ _ _
  · exact (H_open _ _ _).inter (H_open _ _ _)
  · exact (H_open _ _ _).inter (H_open _ _ _)

lemma U_convex (i : Fin 6) : Convex ℝ (U i) := by
  fin_cases i
  · exact H_convex _ _ _
  · exact H_convex _ _ _
  · exact H_convex _ _ _
  · exact H_convex _ _ _
  · exact (H_convex _ _ _).inter (H_convex _ _ _)
  · exact (H_convex _ _ _).inter (H_convex _ _ _)

/-- The six conditions at a point, in plain real coordinates. -/
lemma mem_all (p : E) :
    (p ∈ U 0 ↔ p 0 < 2 * p 1) ∧
    (p ∈ U 1 ↔ 2 < p 0) ∧
    (p ∈ U 2 ↔ p 0 < 1) ∧
    (p ∈ U 3 ↔ p 1 < 0) ∧
    (p ∈ U 4 ↔ 0 < p 0 ∧ p 0 < 1) ∧
    (p ∈ U 5 ↔ 0 < p 0 ∧ p 1 < 0) := by
  have k1 : p ∈ H (-1) 2 0 ↔ p 0 < 2 * p 1 := by
    rw [H, Set.mem_setOf_eq]; constructor <;> intro h <;> linarith
  have k2 : p ∈ H 1 0 (-2) ↔ 2 < p 0 := by
    rw [H, Set.mem_setOf_eq]; constructor <;> intro h <;> linarith
  have k3 : p ∈ H (-1) 0 1 ↔ p 0 < 1 := by
    rw [H, Set.mem_setOf_eq]; constructor <;> intro h <;> linarith
  have k4 : p ∈ H 0 (-1) 0 ↔ p 1 < 0 := by
    rw [H, Set.mem_setOf_eq]; constructor <;> intro h <;> linarith
  have k5 : p ∈ H 1 0 0 ↔ 0 < p 0 := by
    rw [H, Set.mem_setOf_eq]; constructor <;> intro h <;> linarith
  exact ⟨k1, k2, k3, k4, and_congr k5 k3, and_congr k5 k4⟩

/-- The word with prescribed membership bits. -/
def ofB (b : Fin 6 → Bool) : Finset (Fin 6) := Finset.univ.filter (fun i => b i = true)

/-- The code of the statement as a finite set. -/
def codeF : Finset (Finset (Fin 6)) :=
  {{2, 3, 4, 5}, {0, 2, 3}, {0, 2, 4}, {1, 3, 5}, {0, 1}, {0, 2}, {2, 3}, {2, 4}, {3, 5}, {0}, {1}, {2}, ∅}

lemma wordsB : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    ((b4 = true → b2 = true) ∧
      (b5 = true → b3 = true) ∧
      (b3 = true → b2 = true ∨ b5 = true) ∧
      (b2 = true ∧ b5 = true → b4 = true) ∧
      (b3 = true ∧ b4 = true → b5 = true) ∧
      (b0 = true → ¬ b5 = true) ∧
      (b1 = true → ¬ b2 = true)) →
    ofB ![b0, b1, b2, b3, b4, b5] ∈ OMA.S_neural_code_six_neurons_5max_9.code := by
  intro b0 b1 b2 b3 b4 b5 h
  change ofB ![b0, b1, b2, b3, b4, b5] ∈ codeF
  revert h
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide +kernel

/-- The relations between the six conditions, over plain real coordinates. -/
lemma rel (x y : ℝ) :
    ((0 < x ∧ x < 1) → (x < 1)) ∧
    ((0 < x ∧ y < 0) → (y < 0)) ∧
    ((y < 0) → (x < 1) ∨ (0 < x ∧ y < 0)) ∧
    ((x < 1) ∧ (0 < x ∧ y < 0) → (0 < x ∧ x < 1)) ∧
    ((y < 0) ∧ (0 < x ∧ x < 1) → (0 < x ∧ y < 0)) ∧
    ((x < 2 * y) → ¬(0 < x ∧ y < 0)) ∧
    ((2 < x) → ¬(x < 1)) := by
  refine ⟨fun h => h.2, fun h => h.2, fun h => ?_, fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2.1, h.1⟩,
    fun h g => by linarith [g.1, g.2], fun h g => by linarith⟩
  rcases lt_or_ge x 1 with g | g
  · exact Or.inl g
  · exact Or.inr ⟨by linarith, h⟩

lemma word_mem (σ : Finset (Fin 6)) (p : E) (h : ∀ i, p ∈ U i ↔ i ∈ σ) :
    σ ∈ OMA.S_neural_code_six_neurons_5max_9.code := by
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
  rw [← m4, ← m5, ← m0, ← m1, ← m2, ← m3] at r
  simpa only [h] using r

/-- A point with coordinates `x, y` carries the word `σ` once the six conditions match. -/
lemma pt (σ : Finset (Fin 6)) (x y : ℝ)
    (h0 : (x < 2 * y) ↔ 0 ∈ σ) (h1 : (2 < x) ↔ 1 ∈ σ) (h2 : (x < 1) ↔ 2 ∈ σ)
    (h3 : (y < 0) ↔ 3 ∈ σ) (h4 : (0 < x ∧ x < 1) ↔ 4 ∈ σ) (h5 : (0 < x ∧ y < 0) ↔ 5 ∈ σ) :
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

lemma word_real (σ : Finset (Fin 6)) (h : σ ∈ OMA.S_neural_code_six_neurons_5max_9.code) :
    ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ σ := by
  simp only [OMA.S_neural_code_six_neurons_5max_9.code, Finset.mem_coe, Finset.mem_insert,
    Finset.mem_singleton] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · apply pt _ (1/2) (-1) <;> norm_num <;> decide
  · apply pt _ (-3) (-1) <;> norm_num <;> decide
  · apply pt _ (1/2) (1) <;> norm_num <;> decide
  · apply pt _ (3) (-1) <;> norm_num <;> decide
  · apply pt _ (3) (2) <;> norm_num <;> decide
  · apply pt _ (-1) (0) <;> norm_num <;> decide
  · apply pt _ (0) (-1) <;> norm_num <;> decide
  · apply pt _ (1/2) (0) <;> norm_num <;> decide
  · apply pt _ (1) (-1) <;> norm_num <;> decide
  · apply pt _ (1) (1) <;> norm_num <;> decide
  · apply pt _ (3) (0) <;> norm_num <;> decide
  · apply pt _ (0) (0) <;> norm_num <;> decide
  · apply pt _ (1) (0) <;> norm_num <;> decide

end NeuralFiveNine

theorem OMA.solution : type_of% @OMA.S_neural_code_six_neurons_5max_9.main :=
  ⟨2, NeuralFiveNine.U, ⟨NeuralFiveNine.U_open, fun σ =>
    ⟨NeuralFiveNine.word_real σ, fun ⟨p, hp⟩ => NeuralFiveNine.word_mem σ p hp⟩⟩,
    NeuralFiveNine.U_convex⟩
