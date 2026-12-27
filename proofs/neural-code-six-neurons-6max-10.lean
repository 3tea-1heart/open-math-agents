import OMAStatements.S_neural_code_six_neurons_6max_10
import Mathlib

/-!
An explicit realization in dimension four, with coordinates (t, p, q, r):
U1 = {2 < p + q, t < 1, r < 1}, U2 = {t < 1, q < 1}, U3 = {t < 2, p < 1, r < 1},
U4 = {3 < t + r, p < 1, q < 1}, U5 = {p < 1, q < 1, r < 1}, U6 = U5 with 1 < t.
-/

namespace NeuralSixTen

abbrev E := EuclideanSpace ℝ (Fin 4)

def P0 (x : Fin 4 → ℝ) : Prop := 2 < x 1 + x 2 ∧ x 0 < 1 ∧ x 3 < 1

def P1 (x : Fin 4 → ℝ) : Prop := x 0 < 1 ∧ x 2 < 1

def P2 (x : Fin 4 → ℝ) : Prop := x 0 < 2 ∧ x 1 < 1 ∧ x 3 < 1

def P3 (x : Fin 4 → ℝ) : Prop := 3 < x 0 + x 3 ∧ x 1 < 1 ∧ x 2 < 1

def P4 (x : Fin 4 → ℝ) : Prop := x 1 < 1 ∧ x 2 < 1 ∧ x 3 < 1

def P5 (x : Fin 4 → ℝ) : Prop := 1 < x 0 ∧ x 1 < 1 ∧ x 2 < 1 ∧ x 3 < 1

def U : Fin 6 → Set E :=
  ![{p | P0 p}, {p | P1 p}, {p | P2 p}, {p | P3 p}, {p | P4 p}, {p | P5 p}]

lemma U_open (i : Fin 6) : IsOpen (U i) := by
  fin_cases i
  · refine (IsOpen.and ?_ (IsOpen.and ?_ ?_)) <;>
      exact isOpen_lt (by fun_prop) (by fun_prop)
  · refine (IsOpen.and ?_ ?_) <;>
      exact isOpen_lt (by fun_prop) (by fun_prop)
  · refine (IsOpen.and ?_ (IsOpen.and ?_ ?_)) <;>
      exact isOpen_lt (by fun_prop) (by fun_prop)
  · refine (IsOpen.and ?_ (IsOpen.and ?_ ?_)) <;>
      exact isOpen_lt (by fun_prop) (by fun_prop)
  · refine (IsOpen.and ?_ (IsOpen.and ?_ ?_)) <;>
      exact isOpen_lt (by fun_prop) (by fun_prop)
  · refine (IsOpen.and ?_ (IsOpen.and ?_ (IsOpen.and ?_ ?_))) <;>
      exact isOpen_lt (by fun_prop) (by fun_prop)

lemma cvx {a b c s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) (h1 : a < c) (h2 : b < c) :
    s * a + t * b < c := by
  have h := (convex_Iio c) (show a ∈ Set.Iio c from h1) (show b ∈ Set.Iio c from h2) hs ht hst
  simpa using h

lemma cvx' {a b c s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) (h1 : c < a) (h2 : c < b) :
    c < s * a + t * b := by
  have h := (convex_Ioi c) (show a ∈ Set.Ioi c from h1) (show b ∈ Set.Ioi c from h2) hs ht hst
  simpa using h

lemma U_convex (i : Fin 6) : Convex ℝ (U i) := by
  intro p hp q hq s t hs ht hst
  fin_cases i
  · change P0 p at hp
    change P0 q at hq
    change P0 (s • p + t • q : E)
    obtain ⟨a0, a1, a2⟩ := hp
    obtain ⟨b0, b1, b2⟩ := hq
    refine ⟨lt_of_lt_of_eq (cvx' hs ht hst a0 b0) ?_, lt_of_eq_of_lt ?_ (cvx hs ht hst a1 b1), lt_of_eq_of_lt ?_ (cvx hs ht hst a2 b2)⟩ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  · change P1 p at hp
    change P1 q at hq
    change P1 (s • p + t • q : E)
    obtain ⟨a0, a1⟩ := hp
    obtain ⟨b0, b1⟩ := hq
    refine ⟨lt_of_eq_of_lt ?_ (cvx hs ht hst a0 b0), lt_of_eq_of_lt ?_ (cvx hs ht hst a1 b1)⟩ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  · change P2 p at hp
    change P2 q at hq
    change P2 (s • p + t • q : E)
    obtain ⟨a0, a1, a2⟩ := hp
    obtain ⟨b0, b1, b2⟩ := hq
    refine ⟨lt_of_eq_of_lt ?_ (cvx hs ht hst a0 b0), lt_of_eq_of_lt ?_ (cvx hs ht hst a1 b1), lt_of_eq_of_lt ?_ (cvx hs ht hst a2 b2)⟩ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  · change P3 p at hp
    change P3 q at hq
    change P3 (s • p + t • q : E)
    obtain ⟨a0, a1, a2⟩ := hp
    obtain ⟨b0, b1, b2⟩ := hq
    refine ⟨lt_of_lt_of_eq (cvx' hs ht hst a0 b0) ?_, lt_of_eq_of_lt ?_ (cvx hs ht hst a1 b1), lt_of_eq_of_lt ?_ (cvx hs ht hst a2 b2)⟩ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  · change P4 p at hp
    change P4 q at hq
    change P4 (s • p + t • q : E)
    obtain ⟨a0, a1, a2⟩ := hp
    obtain ⟨b0, b1, b2⟩ := hq
    refine ⟨lt_of_eq_of_lt ?_ (cvx hs ht hst a0 b0), lt_of_eq_of_lt ?_ (cvx hs ht hst a1 b1), lt_of_eq_of_lt ?_ (cvx hs ht hst a2 b2)⟩ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  · change P5 p at hp
    change P5 q at hq
    change P5 (s • p + t • q : E)
    obtain ⟨a0, a1, a2, a3⟩ := hp
    obtain ⟨b0, b1, b2, b3⟩ := hq
    refine ⟨lt_of_lt_of_eq (cvx' hs ht hst a0 b0) ?_, lt_of_eq_of_lt ?_ (cvx hs ht hst a1 b1), lt_of_eq_of_lt ?_ (cvx hs ht hst a2 b2), lt_of_eq_of_lt ?_ (cvx hs ht hst a3 b3)⟩ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

/-- The word with prescribed membership bits. -/
def ofB (b : Fin 6 → Bool) : Finset (Fin 6) := Finset.univ.filter (fun i => b i = true)

/-- The code of the statement as a finite set. -/
def codeF : Finset (Finset (Fin 6)) :=
  {{1, 2, 4}, {2, 4, 5}, {3, 4, 5}, {0, 1}, {0, 2}, {1, 3}, {2, 4}, {4, 5}, {0}, {1}, {2}, {3}, ∅}

lemma code_eq : OMA.S_neural_code_six_neurons_6max_10.code = (codeF : Set (Finset (Fin 6))) := rfl

/-- The relations between the six regions. -/
def Rel (a0 a1 a2 a3 a4 a5 : Prop) : Prop :=
  (a5 → a4) ∧ (a4 → a2 ∨ a5) ∧ (a1 ∧ a2 → a4) ∧ (a1 ∧ a4 → a2) ∧ (a3 ∧ a4 → a5) ∧
    (a1 → ¬a5) ∧ (a0 → ¬a4) ∧ (a0 → ¬a3) ∧ (a2 → ¬a3)

instance (a0 a1 a2 a3 a4 a5 : Prop) [Decidable a0] [Decidable a1] [Decidable a2] [Decidable a3]
    [Decidable a4] [Decidable a5] : Decidable (Rel a0 a1 a2 a3 a4 a5) := by
  unfold Rel; infer_instance

lemma wordsB : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    Rel (b0 = true) (b1 = true) (b2 = true) (b3 = true) (b4 = true) (b5 = true) →
    ofB ![b0, b1, b2, b3, b4, b5] ∈ codeF := by
  decide +kernel

lemma rel (x : Fin 4 → ℝ) : Rel (P0 x) (P1 x) (P2 x) (P3 x) (P4 x) (P5 x) := by
  unfold P0 P1 P2 P3 P4 P5
  refine ⟨fun h => h.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b, c⟩
    rcases lt_or_ge (x 0) 2 with g | g
    · exact Or.inl ⟨g, a, c⟩
    · exact Or.inr ⟨by linarith, a, b, c⟩
  · rintro ⟨⟨a, b⟩, c, d, e⟩; exact ⟨d, b, e⟩
  · rintro ⟨⟨a, b⟩, c, d, e⟩; exact ⟨by linarith, c, e⟩
  · rintro ⟨⟨a, b, c⟩, d, e, f⟩; exact ⟨by linarith, d, e, f⟩
  · rintro ⟨a, b⟩ ⟨c, d, e, f⟩; linarith
  · rintro ⟨a, b, c⟩ ⟨d, e, f⟩; linarith
  · rintro ⟨a, b, c⟩ ⟨d, e, f⟩; linarith
  · rintro ⟨a, b, c⟩ ⟨d, e, f⟩; linarith

lemma word_mem (σ : Finset (Fin 6)) (p : E) (h : ∀ i, p ∈ U i ↔ i ∈ σ) : σ ∈ codeF := by
  have h0 : P0 p ↔ 0 ∈ σ := h 0
  have h1 : P1 p ↔ 1 ∈ σ := h 1
  have h2 : P2 p ↔ 2 ∈ σ := h 2
  have h3 : P3 p ↔ 3 ∈ σ := h 3
  have h4 : P4 p ↔ 4 ∈ σ := h 4
  have h5 : P5 p ↔ 5 ∈ σ := h 5
  have r := rel p
  rw [propext h0, propext h1, propext h2, propext h3, propext h4, propext h5] at r
  have hσ : σ = ofB ![decide (0 ∈ σ), decide (1 ∈ σ), decide (2 ∈ σ), decide (3 ∈ σ),
      decide (4 ∈ σ), decide (5 ∈ σ)] := by
    ext i
    rw [ofB, Finset.mem_filter]
    fin_cases i <;> simp
  rw [hσ]
  apply wordsB
  simpa only [decide_eq_true_eq] using r

/-- A point with coordinates `t, p, q, r` carries the word `σ` once the six conditions match. -/
lemma pt (σ : Finset (Fin 6)) (t p q r : ℝ)
    (h0 : (2 < p + q ∧ t < 1 ∧ r < 1) ↔ 0 ∈ σ)
    (h1 : (t < 1 ∧ q < 1) ↔ 1 ∈ σ)
    (h2 : (t < 2 ∧ p < 1 ∧ r < 1) ↔ 2 ∈ σ)
    (h3 : (3 < t + r ∧ p < 1 ∧ q < 1) ↔ 3 ∈ σ)
    (h4 : (p < 1 ∧ q < 1 ∧ r < 1) ↔ 4 ∈ σ)
    (h5 : (1 < t ∧ p < 1 ∧ q < 1 ∧ r < 1) ↔ 5 ∈ σ) :
    ∃ x : E, ∀ i, x ∈ U i ↔ i ∈ σ := by
  refine ⟨!₂[t, p, q, r], fun i => ?_⟩
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

lemma word_real (σ : Finset (Fin 6)) (h : σ ∈ codeF) : ∃ x : E, ∀ i, x ∈ U i ↔ i ∈ σ := by
  simp only [codeF, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · apply pt _ 0 0 0 0 <;> norm_num <;> decide
  · apply pt _ (3/2) 0 0 0 <;> norm_num <;> decide
  · apply pt _ 4 0 0 0 <;> norm_num <;> decide
  · apply pt _ 0 3 0 0 <;> norm_num <;> decide
  · apply pt _ 0 0 3 0 <;> norm_num <;> decide
  · apply pt _ 0 0 0 4 <;> norm_num <;> decide
  · apply pt _ 1 0 0 0 <;> norm_num <;> decide
  · apply pt _ 2 0 0 0 <;> norm_num <;> decide
  · apply pt _ 0 3 3 0 <;> norm_num <;> decide
  · apply pt _ 0 1 0 0 <;> norm_num <;> decide
  · apply pt _ 1 0 1 0 <;> norm_num <;> decide
  · apply pt _ 3 0 0 3 <;> norm_num <;> decide
  · apply pt _ 2 0 2 0 <;> norm_num <;> decide

end NeuralSixTen

theorem OMA.solution : type_of% @OMA.S_neural_code_six_neurons_6max_10.main :=
  ⟨4, NeuralSixTen.U, ⟨NeuralSixTen.U_open, fun σ =>
    ⟨fun h => NeuralSixTen.word_real σ h, fun ⟨p, hp⟩ => NeuralSixTen.word_mem σ p hp⟩⟩,
    NeuralSixTen.U_convex⟩
