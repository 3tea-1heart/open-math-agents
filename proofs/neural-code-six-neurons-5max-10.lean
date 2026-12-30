import OMAStatements.S_neural_code_six_neurons_5max_10
import Mathlib

/-!
An explicit realization in three-space by cones, with coordinates (x, y, z):
U1 = {z < 0, x + y < 0}, U2 = {0 < y + z, 0 < z - x - y}, U3 = {z < 0, 0 < x},
U4 = {z < 0, 0 < x, z < x + y}, U5 = {0 < x + z, 0 < z - x - y}, U6 = {0 < x + z, 0 < y + z}.
-/

namespace NeuralTen

abbrev E := EuclideanSpace ℝ (Fin 3)

/-- An open half-space through the origin. -/
def H (a b c : ℝ) : Set E := {p | 0 < a * p 0 + b * p 1 + c * p 2}

lemma H_open (a b c : ℝ) : IsOpen (H a b c) :=
  isOpen_lt continuous_const (by fun_prop)

lemma H_convex (a b c : ℝ) : Convex ℝ (H a b c) := by
  intro p hp q hq s t hs ht hst
  simp only [H, Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at *
  have e : a * (s * p 0 + t * q 0) + b * (s * p 1 + t * q 1) + c * (s * p 2 + t * q 2)
      = s * (a * p 0 + b * p 1 + c * p 2) + t * (a * q 0 + b * q 1 + c * q 2) := by ring
  rw [e]
  rcases hs.eq_or_lt with h | h
  · have : t = 1 := by linarith
    subst h; subst this; linarith
  · have h1 := mul_pos h hp
    have h2 := mul_nonneg ht hq.le
    linarith

def U : Fin 6 → Set E :=
  ![H 0 0 (-1) ∩ H (-1) (-1) 0,
    H 0 1 1 ∩ H (-1) (-1) 1,
    H 0 0 (-1) ∩ H 1 0 0,
    (H 0 0 (-1) ∩ H 1 0 0) ∩ H 1 1 (-1),
    H 1 0 1 ∩ H (-1) (-1) 1,
    H 1 0 1 ∩ H 0 1 1]

lemma U_open (i : Fin 6) : IsOpen (U i) := by
  fin_cases i
  · exact (H_open _ _ _).inter (H_open _ _ _)
  · exact (H_open _ _ _).inter (H_open _ _ _)
  · exact (H_open _ _ _).inter (H_open _ _ _)
  · exact ((H_open _ _ _).inter (H_open _ _ _)).inter (H_open _ _ _)
  · exact (H_open _ _ _).inter (H_open _ _ _)
  · exact (H_open _ _ _).inter (H_open _ _ _)

lemma U_convex (i : Fin 6) : Convex ℝ (U i) := by
  fin_cases i
  · exact (H_convex _ _ _).inter (H_convex _ _ _)
  · exact (H_convex _ _ _).inter (H_convex _ _ _)
  · exact (H_convex _ _ _).inter (H_convex _ _ _)
  · exact ((H_convex _ _ _).inter (H_convex _ _ _)).inter (H_convex _ _ _)
  · exact (H_convex _ _ _).inter (H_convex _ _ _)
  · exact (H_convex _ _ _).inter (H_convex _ _ _)

/-- The six conditions at a point, in plain real coordinates. -/
lemma mem_all (p : E) :
    (p ∈ U 0 ↔ p 2 < 0 ∧ p 0 + p 1 < 0) ∧ (p ∈ U 1 ↔ 0 < p 1 + p 2 ∧ p 0 + p 1 < p 2) ∧
    (p ∈ U 2 ↔ p 2 < 0 ∧ 0 < p 0) ∧ (p ∈ U 3 ↔ (p 2 < 0 ∧ 0 < p 0) ∧ p 2 < p 0 + p 1) ∧
    (p ∈ U 4 ↔ 0 < p 0 + p 2 ∧ p 0 + p 1 < p 2) ∧ (p ∈ U 5 ↔ 0 < p 0 + p 2 ∧ 0 < p 1 + p 2) := by
  have k1 : p ∈ H 0 0 (-1) ↔ p 2 < 0 := by
    rw [H, Set.mem_setOf_eq]; constructor <;> intro h <;> linarith
  have k2 : p ∈ H (-1) (-1) 0 ↔ p 0 + p 1 < 0 := by
    rw [H, Set.mem_setOf_eq]; constructor <;> intro h <;> linarith
  have k3 : p ∈ H 0 1 1 ↔ 0 < p 1 + p 2 := by
    rw [H, Set.mem_setOf_eq]; constructor <;> intro h <;> linarith
  have k4 : p ∈ H (-1) (-1) 1 ↔ p 0 + p 1 < p 2 := by
    rw [H, Set.mem_setOf_eq]; constructor <;> intro h <;> linarith
  have k5 : p ∈ H 1 0 0 ↔ 0 < p 0 := by
    rw [H, Set.mem_setOf_eq]; constructor <;> intro h <;> linarith
  have k6 : p ∈ H 1 1 (-1) ↔ p 2 < p 0 + p 1 := by
    rw [H, Set.mem_setOf_eq]; constructor <;> intro h <;> linarith
  have k7 : p ∈ H 1 0 1 ↔ 0 < p 0 + p 2 := by
    rw [H, Set.mem_setOf_eq]; constructor <;> intro h <;> linarith
  exact ⟨and_congr k1 k2, and_congr k3 k4, and_congr k1 k5, and_congr (and_congr k1 k5) k6,
    and_congr k7 k4, and_congr k7 k3⟩

/-- The word with prescribed membership bits. -/
def ofB (b : Fin 6 → Bool) : Finset (Fin 6) := Finset.univ.filter (fun i => b i = true)

/-- The code of the statement as a finite set. -/
def codeF : Finset (Finset (Fin 6)) :=
  {{0, 2, 3}, {0, 2, 4}, {1, 4, 5}, {2, 3, 5}, {0, 1}, {0, 2}, {2, 3}, {0}, {1}, {4}, {5}, ∅}

lemma wordsB : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    ((b3 = true → b2 = true) ∧ (b2 = true → b0 = true ∨ b3 = true) ∧
      (b0 = true → ¬ b5 = true) ∧ (b2 = true → ¬ b1 = true) ∧ (b3 = true → ¬ b4 = true) ∧
      (b4 = true → (b0 = true ↔ b2 = true)) ∧ (b1 = true ∧ b4 = true → b5 = true) ∧
      (b1 = true ∧ b5 = true → b4 = true) ∧ (b4 = true ∧ b5 = true → b1 = true) ∧
      (b2 = true ∧ b5 = true → b3 = true)) →
    ofB ![b0, b1, b2, b3, b4, b5] ∈ OMA.S_neural_code_six_neurons_5max_10.code := by
  intro b0 b1 b2 b3 b4 b5 h
  change ofB ![b0, b1, b2, b3, b4, b5] ∈ codeF
  revert h
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide +kernel

/-- The relations between the six conditions, over plain real coordinates. -/
lemma rel (x y z : ℝ) :
    ((z < 0 ∧ 0 < x) ∧ z < x + y → z < 0 ∧ 0 < x) ∧
    (z < 0 ∧ 0 < x → (z < 0 ∧ x + y < 0) ∨ ((z < 0 ∧ 0 < x) ∧ z < x + y)) ∧
    (z < 0 ∧ x + y < 0 → ¬(0 < x + z ∧ 0 < y + z)) ∧
    (z < 0 ∧ 0 < x → ¬(0 < y + z ∧ x + y < z)) ∧
    ((z < 0 ∧ 0 < x) ∧ z < x + y → ¬(0 < x + z ∧ x + y < z)) ∧
    (0 < x + z ∧ x + y < z → (z < 0 ∧ x + y < 0 ↔ z < 0 ∧ 0 < x)) ∧
    ((0 < y + z ∧ x + y < z) ∧ (0 < x + z ∧ x + y < z) → 0 < x + z ∧ 0 < y + z) ∧
    ((0 < y + z ∧ x + y < z) ∧ (0 < x + z ∧ 0 < y + z) → 0 < x + z ∧ x + y < z) ∧
    ((0 < x + z ∧ x + y < z) ∧ (0 < x + z ∧ 0 < y + z) → 0 < y + z ∧ x + y < z) ∧
    ((z < 0 ∧ 0 < x) ∧ (0 < x + z ∧ 0 < y + z) → (z < 0 ∧ 0 < x) ∧ z < x + y) := by
  refine ⟨fun h => h.1, fun h => ?_, ?_, ?_, ?_, fun h => ⟨fun g => ⟨g.1, ?_⟩, fun g => ⟨g.1, ?_⟩⟩,
    fun h => ⟨h.2.1, h.1.1⟩, fun h => ⟨h.2.1, h.1.2⟩, fun h => ⟨h.2.2, h.1.2⟩,
    fun h => ⟨h.1, ?_⟩⟩
  · rcases lt_or_ge (x + y) 0 with g | g
    · exact Or.inl ⟨h.1, g⟩
    · exact Or.inr ⟨h, by linarith [h.1]⟩
  · rintro ⟨a, b⟩ ⟨c, d⟩; linarith
  · rintro ⟨a, b⟩ ⟨c, d⟩; linarith
  · rintro ⟨_, b⟩ ⟨c, d⟩; linarith
  · linarith [h.1, g.1]
  · linarith [h.2, g.1]
  · linarith [h.1.1, h.2.1, h.2.2]

lemma word_mem (σ : Finset (Fin 6)) (p : E) (h : ∀ i, p ∈ U i ↔ i ∈ σ) :
    σ ∈ OMA.S_neural_code_six_neurons_5max_10.code := by
  have hσ : σ = ofB ![decide (0 ∈ σ), decide (1 ∈ σ), decide (2 ∈ σ), decide (3 ∈ σ),
      decide (4 ∈ σ), decide (5 ∈ σ)] := by
    ext i
    rw [ofB, Finset.mem_filter]
    fin_cases i <;> simp
  rw [hσ]
  apply wordsB
  simp only [decide_eq_true_eq]
  obtain ⟨m0, m1, m2, m3, m4, m5⟩ := mem_all p
  have r := rel (p 0) (p 1) (p 2)
  rw [← m3, ← m2, ← m0, ← m5, ← m1, ← m4] at r
  simpa only [h] using r

/-- A point with coordinates `x, y, z` carries the word `σ` once the six conditions match. -/
lemma pt (σ : Finset (Fin 6)) (x y z : ℝ)
    (h0 : (z < 0 ∧ x + y < 0) ↔ 0 ∈ σ) (h1 : (0 < y + z ∧ x + y < z) ↔ 1 ∈ σ)
    (h2 : (z < 0 ∧ 0 < x) ↔ 2 ∈ σ) (h3 : ((z < 0 ∧ 0 < x) ∧ z < x + y) ↔ 3 ∈ σ)
    (h4 : (0 < x + z ∧ x + y < z) ↔ 4 ∈ σ) (h5 : (0 < x + z ∧ 0 < y + z) ↔ 5 ∈ σ) :
    ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ σ := by
  obtain ⟨m0, m1, m2, m3, m4, m5⟩ := mem_all !₂[x, y, z]
  refine ⟨!₂[x, y, z], fun i => ?_⟩
  fin_cases i
  · exact m0.trans h0
  · exact m1.trans h1
  · exact m2.trans h2
  · exact m3.trans h3
  · exact m4.trans h4
  · exact m5.trans h5

lemma word_real (σ : Finset (Fin 6)) (h : σ ∈ OMA.S_neural_code_six_neurons_5max_10.code) :
    ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ σ := by
  simp only [OMA.S_neural_code_six_neurons_5max_10.code, Finset.mem_coe, Finset.mem_insert,
    Finset.mem_singleton] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · apply pt _ 1 (-3/2) (-1) <;> norm_num <;> decide
  · apply pt _ 2 (-4) (-1) <;> norm_num <;> decide
  · apply pt _ 0 0 1 <;> norm_num <;> decide
  · apply pt _ 2 2 (-1) <;> norm_num <;> decide
  · apply pt _ (-4) 2 (-1) <;> norm_num <;> decide
  · apply pt _ (1/2) (-4) (-1) <;> norm_num <;> decide
  · apply pt _ (1/2) 0 (-1) <;> norm_num <;> decide
  · apply pt _ (-4) 0 (-1) <;> norm_num <;> decide
  · apply pt _ (-4) 2 1 <;> norm_num <;> decide
  · apply pt _ 2 (-4) 1 <;> norm_num <;> decide
  · apply pt _ 2 2 1 <;> norm_num <;> decide
  · apply pt _ 0 0 0 <;> norm_num <;> decide

end NeuralTen

theorem OMA.solution : type_of% @OMA.S_neural_code_six_neurons_5max_10.main :=
  ⟨3, NeuralTen.U, ⟨NeuralTen.U_open, fun σ =>
    ⟨NeuralTen.word_real σ, fun ⟨p, hp⟩ => NeuralTen.word_mem σ p hp⟩⟩, NeuralTen.U_convex⟩
