import OMAStatements.S_neural_code_six_neurons_6max_7
import Mathlib

/-!
An explicit realization in dimension 4, with coordinates (a, b, c, t):
U1 = {5 < a + b + c + t}, U2 = {b < 1, c < 1, t < 2}, U3 = {a < 1, c < 1, t < 1},
U4 = {a < 1, b < 1, t < 1}, U5 = {a < 1, b < 1, c < 1}, U6 = U5 with 3/2 < t.
-/

namespace NeuralSixSeven

abbrev E := EuclideanSpace ℝ (Fin 4)

/-- An open half-space. -/
def H (a b c d e : ℝ) : Set E := {p | a * p 0 + b * p 1 + c * p 2 + d * p 3 < e}

lemma H_open (a b c d e : ℝ) : IsOpen (H a b c d e) :=
  isOpen_lt (by fun_prop) continuous_const

lemma H_convex (a b c d e : ℝ) : Convex ℝ (H a b c d e) := by
  intro p hp q hq s t hs ht hst
  have h := (convex_Iio e) (Set.mem_Iio.mpr hp) (Set.mem_Iio.mpr hq) hs ht hst
  simp only [Set.mem_Iio, smul_eq_mul] at h
  simp only [H, Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine lt_of_eq_of_lt ?_ h
  ring

def U : Fin 6 → Set E :=
  ![H (-1) (-1) (-1) (-1) (-5),
    H 0 1 0 0 1 ∩ (H 0 0 1 0 1 ∩ H 0 0 0 1 2),
    H 1 0 0 0 1 ∩ (H 0 0 1 0 1 ∩ H 0 0 0 1 1),
    H 1 0 0 0 1 ∩ (H 0 1 0 0 1 ∩ H 0 0 0 1 1),
    H 1 0 0 0 1 ∩ (H 0 1 0 0 1 ∩ H 0 0 1 0 1),
    H 1 0 0 0 1 ∩ (H 0 1 0 0 1 ∩ (H 0 0 1 0 1 ∩ H 0 0 0 (-1) (-3/2)))]

lemma U_open (i : Fin 6) : IsOpen (U i) := by
  have h := H_open
  fin_cases i
  · exact h _ _ _ _ _
  · exact (h _ _ _ _ _).inter ((h _ _ _ _ _).inter (h _ _ _ _ _))
  · exact (h _ _ _ _ _).inter ((h _ _ _ _ _).inter (h _ _ _ _ _))
  · exact (h _ _ _ _ _).inter ((h _ _ _ _ _).inter (h _ _ _ _ _))
  · exact (h _ _ _ _ _).inter ((h _ _ _ _ _).inter (h _ _ _ _ _))
  · exact (h _ _ _ _ _).inter ((h _ _ _ _ _).inter ((h _ _ _ _ _).inter (h _ _ _ _ _)))

lemma U_convex (i : Fin 6) : Convex ℝ (U i) := by
  have h := H_convex
  fin_cases i
  · exact h _ _ _ _ _
  · exact (h _ _ _ _ _).inter ((h _ _ _ _ _).inter (h _ _ _ _ _))
  · exact (h _ _ _ _ _).inter ((h _ _ _ _ _).inter (h _ _ _ _ _))
  · exact (h _ _ _ _ _).inter ((h _ _ _ _ _).inter (h _ _ _ _ _))
  · exact (h _ _ _ _ _).inter ((h _ _ _ _ _).inter (h _ _ _ _ _))
  · exact (h _ _ _ _ _).inter ((h _ _ _ _ _).inter ((h _ _ _ _ _).inter (h _ _ _ _ _)))

/-- The six conditions at a point, in plain real coordinates. -/
lemma mem_all (p : E) :
    (p ∈ U 0 ↔ 5 < p 0 + p 1 + p 2 + p 3) ∧
    (p ∈ U 1 ↔ p 1 < 1 ∧ p 2 < 1 ∧ p 3 < 2) ∧
    (p ∈ U 2 ↔ p 0 < 1 ∧ p 2 < 1 ∧ p 3 < 1) ∧
    (p ∈ U 3 ↔ p 0 < 1 ∧ p 1 < 1 ∧ p 3 < 1) ∧
    (p ∈ U 4 ↔ p 0 < 1 ∧ p 1 < 1 ∧ p 2 < 1) ∧
    (p ∈ U 5 ↔ p 0 < 1 ∧ p 1 < 1 ∧ p 2 < 1 ∧ 3/2 < p 3) := by
  have k0 : p ∈ H (-1) (-1) (-1) (-1) (-5) ↔ 5 < p 0 + p 1 + p 2 + p 3 := by
    rw [H, Set.mem_setOf_eq]; constructor <;> intro h <;> linarith
  have ka : p ∈ H 1 0 0 0 1 ↔ p 0 < 1 := by
    rw [H, Set.mem_setOf_eq]; constructor <;> intro h <;> linarith
  have kb : p ∈ H 0 1 0 0 1 ↔ p 1 < 1 := by
    rw [H, Set.mem_setOf_eq]; constructor <;> intro h <;> linarith
  have kc : p ∈ H 0 0 1 0 1 ↔ p 2 < 1 := by
    rw [H, Set.mem_setOf_eq]; constructor <;> intro h <;> linarith
  have kt : p ∈ H 0 0 0 1 1 ↔ p 3 < 1 := by
    rw [H, Set.mem_setOf_eq]; constructor <;> intro h <;> linarith
  have ks : p ∈ H 0 0 0 1 2 ↔ p 3 < 2 := by
    rw [H, Set.mem_setOf_eq]; constructor <;> intro h <;> linarith
  have kr : p ∈ H 0 0 0 (-1) (-3/2) ↔ 3/2 < p 3 := by
    rw [H, Set.mem_setOf_eq]; constructor <;> intro h <;> linarith
  exact ⟨k0, and_congr kb (and_congr kc ks), and_congr ka (and_congr kc kt),
    and_congr ka (and_congr kb kt), and_congr ka (and_congr kb kc),
    and_congr ka (and_congr kb (and_congr kc kr))⟩

/-- The word with prescribed membership bits. -/
def ofB (b : Fin 6 → Bool) : Finset (Fin 6) := Finset.univ.filter (fun i => b i = true)

/-- The relations between the six regions. -/
def Rel (a0 a1 a2 a3 a4 a5 : Prop) : Prop :=
  (a5 → a4) ∧ (a4 → a1 ∨ a5) ∧ (a2 ∧ a3 → a1 ∧ a4) ∧ (a1 ∧ a2 → a3) ∧ (a1 ∧ a3 → a2) ∧
    (a2 ∧ a4 → a3) ∧ (a3 ∧ a4 → a2) ∧ (a0 ∧ a4 → a5) ∧ ¬(a0 ∧ a1 ∧ a4) ∧ ¬(a2 ∧ a5) ∧ ¬(a3 ∧ a5)

instance (a0 a1 a2 a3 a4 a5 : Prop) [Decidable a0] [Decidable a1] [Decidable a2] [Decidable a3]
    [Decidable a4] [Decidable a5] : Decidable (Rel a0 a1 a2 a3 a4 a5) := by
  unfold Rel; infer_instance

lemma wordsB : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    Rel (b0 = true) (b1 = true) (b2 = true) (b3 = true) (b4 = true) (b5 = true) →
    ofB ![b0, b1, b2, b3, b4, b5] ∈
      ({{1, 2, 3, 4}, {0, 4, 5}, {1, 4, 5}, {0, 1}, {0, 2}, {0, 3}, {1, 4}, {4, 5}, {0}, {1}, {2},
        {3}, ∅} : Finset (Finset (Fin 6))) := by
  decide +kernel

/-- The relations hold for the six conditions, over plain real coordinates. -/
lemma rel (a b c t : ℝ) :
    Rel (5 < a + b + c + t) (b < 1 ∧ c < 1 ∧ t < 2) (a < 1 ∧ c < 1 ∧ t < 1)
      (a < 1 ∧ b < 1 ∧ t < 1) (a < 1 ∧ b < 1 ∧ c < 1) (a < 1 ∧ b < 1 ∧ c < 1 ∧ 3/2 < t) := by
  refine ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨h1, h2, h3⟩
    rcases lt_or_ge t 2 with g | g
    · exact Or.inl ⟨h2, h3, g⟩
    · exact Or.inr ⟨h1, h2, h3, by linarith⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩; exact ⟨⟨h5, h2, by linarith⟩, h1, h5, h2⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩; exact ⟨h4, h1, h6⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩; exact ⟨h4, h2, h6⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩; exact ⟨h1, h5, h3⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩; exact ⟨h1, h6, h3⟩
  · rintro ⟨h, h1, h2, h3⟩; exact ⟨h1, h2, h3, by linarith⟩
  · rintro ⟨h, ⟨h1, h2, h3⟩, h4, h5, h6⟩; linarith
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7⟩; linarith
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7⟩; linarith

lemma word_mem (σ : Finset (Fin 6)) (p : E) (h : ∀ i, p ∈ U i ↔ i ∈ σ) :
    σ ∈ OMA.S_neural_code_six_neurons_6max_7.code := by
  have hσ : σ = ofB ![decide (0 ∈ σ), decide (1 ∈ σ), decide (2 ∈ σ), decide (3 ∈ σ),
      decide (4 ∈ σ), decide (5 ∈ σ)] := by
    ext i
    rw [ofB, Finset.mem_filter]
    fin_cases i <;> simp
  rw [hσ]
  apply Finset.mem_coe.mpr
  apply wordsB
  simp only [decide_eq_true_eq]
  obtain ⟨m0, m1, m2, m3, m4, m5⟩ := mem_all p
  have r := rel (p 0) (p 1) (p 2) (p 3)
  rw [← m0, ← m1, ← m2, ← m3, ← m5, ← m4] at r
  simpa only [h] using r

/-- A point with coordinates `a, b, c, t` carries the word `σ` once the six conditions match. -/
lemma pt (σ : Finset (Fin 6)) (a b c t : ℝ)
    (h0 : (5 < a + b + c + t) ↔ 0 ∈ σ) (h1 : (b < 1 ∧ c < 1 ∧ t < 2) ↔ 1 ∈ σ)
    (h2 : (a < 1 ∧ c < 1 ∧ t < 1) ↔ 2 ∈ σ) (h3 : (a < 1 ∧ b < 1 ∧ t < 1) ↔ 3 ∈ σ)
    (h4 : (a < 1 ∧ b < 1 ∧ c < 1) ↔ 4 ∈ σ) (h5 : (a < 1 ∧ b < 1 ∧ c < 1 ∧ 3/2 < t) ↔ 5 ∈ σ) :
    ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ σ := by
  obtain ⟨m0, m1, m2, m3, m4, m5⟩ := mem_all !₂[a, b, c, t]
  refine ⟨!₂[a, b, c, t], fun i => ?_⟩
  fin_cases i
  · exact m0.trans h0
  · exact m1.trans h1
  · exact m2.trans h2
  · exact m3.trans h3
  · exact m4.trans h4
  · exact m5.trans h5

lemma word_real (σ : Finset (Fin 6)) (h : σ ∈ OMA.S_neural_code_six_neurons_6max_7.code) :
    ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ σ := by
  have h := Finset.mem_coe.mp h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · apply pt _ 0 0 0 0 <;> norm_num <;> decide
  · apply pt _ 0 0 0 9 <;> norm_num <;> decide
  · apply pt _ 0 0 0 (7/4) <;> norm_num <;> decide
  · apply pt _ 9 0 0 0 <;> norm_num <;> decide
  · apply pt _ 0 9 0 0 <;> norm_num <;> decide
  · apply pt _ 0 0 9 0 <;> norm_num <;> decide
  · apply pt _ 0 0 0 1 <;> norm_num <;> decide
  · apply pt _ 0 0 0 2 <;> norm_num <;> decide
  · apply pt _ 9 9 9 9 <;> norm_num <;> decide
  · apply pt _ 1 0 0 0 <;> norm_num <;> decide
  · apply pt _ 0 1 0 0 <;> norm_num <;> decide
  · apply pt _ 0 0 1 0 <;> norm_num <;> decide
  · apply pt _ 1 1 1 1 <;> norm_num <;> decide

end NeuralSixSeven

theorem OMA.solution : type_of% @OMA.S_neural_code_six_neurons_6max_7.main :=
  ⟨4, NeuralSixSeven.U, ⟨NeuralSixSeven.U_open, fun σ =>
    ⟨NeuralSixSeven.word_real σ, fun ⟨p, hp⟩ => NeuralSixSeven.word_mem σ p hp⟩⟩,
    NeuralSixSeven.U_convex⟩
