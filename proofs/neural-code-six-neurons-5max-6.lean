import OMAStatements.S_neural_code_six_neurons_5max_6
import Mathlib

/-!
An explicit realization in three-space, with coordinates (x, y, t):
U1 = (1 < t), U2 = (t < y, x + y < -t), U3 = (t < x, x + y < -t),
U4 = (1 < t, 0 < x, 3 < x + y + 2t), U5 = U3 cut by t < 2, U6 = (t < y, t < x).
Any two of the wedges U2, U3, U6 meet only in their common part, which lies in t < 0.
-/

namespace NeuralSix

abbrev E := EuclideanSpace ℝ (Fin 3)

def P0 (x : Fin 3 → ℝ) : Prop := 1 < x 2

def P1 (x : Fin 3 → ℝ) : Prop := x 2 < x 1 ∧ x 0 + x 1 < -x 2

def P2 (x : Fin 3 → ℝ) : Prop := x 2 < x 0 ∧ x 0 + x 1 < -x 2

def P3 (x : Fin 3 → ℝ) : Prop := 1 < x 2 ∧ 0 < x 0 ∧ 3 < x 0 + x 1 + 2 * x 2

def P4 (x : Fin 3 → ℝ) : Prop := x 2 < x 0 ∧ x 0 + x 1 < -x 2 ∧ x 2 < 2

def P5 (x : Fin 3 → ℝ) : Prop := x 2 < x 1 ∧ x 2 < x 0

def U : Fin 6 → Set E :=
  ![{p | P0 p}, {p | P1 p}, {p | P2 p}, {p | P3 p}, {p | P4 p}, {p | P5 p}]

lemma U_open (i : Fin 6) : IsOpen (U i) := by
  fin_cases i
  · refine ?_ <;>
      exact isOpen_lt (by fun_prop) (by fun_prop)
  · refine (IsOpen.and ?_ ?_) <;>
      exact isOpen_lt (by fun_prop) (by fun_prop)
  · refine (IsOpen.and ?_ ?_) <;>
      exact isOpen_lt (by fun_prop) (by fun_prop)
  · refine (IsOpen.and ?_ (IsOpen.and ?_ ?_)) <;>
      exact isOpen_lt (by fun_prop) (by fun_prop)
  · refine (IsOpen.and ?_ (IsOpen.and ?_ ?_)) <;>
      exact isOpen_lt (by fun_prop) (by fun_prop)
  · refine (IsOpen.and ?_ ?_) <;>
      exact isOpen_lt (by fun_prop) (by fun_prop)

lemma cvx {a b c d s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) (h1 : a < c) (h2 : b < d) :
    0 < s * (c - a) + t * (d - b) := by
  rcases hs.eq_or_lt with h | h
  · have : t = 1 := by linarith
    subst h; subst this; linarith
  · have h1 := mul_pos h (sub_pos.2 h1)
    have h2 := mul_nonneg ht (sub_pos.2 h2).le
    linarith

lemma U_convex (i : Fin 6) : Convex ℝ (U i) := by
  intro p hp q hq s t hs ht hst
  have e : t = 1 - s := by linarith
  fin_cases i
  · change P0 p at hp
    change P0 q at hq
    change P0 (s • p + t • q : E)
    have a0 := hp
    have b0 := hq
    unfold P0
    have h := cvx hs ht hst a0 b0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    subst e
    linarith
  · change P1 p at hp
    change P1 q at hq
    change P1 (s • p + t • q : E)
    obtain ⟨a0, a1⟩ := hp
    obtain ⟨b0, b1⟩ := hq
    refine ⟨?_, ?_⟩
    · have h := cvx hs ht hst a0 b0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      subst e
      linarith
    · have h := cvx hs ht hst a1 b1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      subst e
      linarith
  · change P2 p at hp
    change P2 q at hq
    change P2 (s • p + t • q : E)
    obtain ⟨a0, a1⟩ := hp
    obtain ⟨b0, b1⟩ := hq
    refine ⟨?_, ?_⟩
    · have h := cvx hs ht hst a0 b0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      subst e
      linarith
    · have h := cvx hs ht hst a1 b1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      subst e
      linarith
  · change P3 p at hp
    change P3 q at hq
    change P3 (s • p + t • q : E)
    obtain ⟨a0, a1, a2⟩ := hp
    obtain ⟨b0, b1, b2⟩ := hq
    refine ⟨?_, ?_, ?_⟩
    · have h := cvx hs ht hst a0 b0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      subst e
      linarith
    · have h := cvx hs ht hst a1 b1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      subst e
      linarith
    · have h := cvx hs ht hst a2 b2
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      subst e
      linarith
  · change P4 p at hp
    change P4 q at hq
    change P4 (s • p + t • q : E)
    obtain ⟨a0, a1, a2⟩ := hp
    obtain ⟨b0, b1, b2⟩ := hq
    refine ⟨?_, ?_, ?_⟩
    · have h := cvx hs ht hst a0 b0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      subst e
      linarith
    · have h := cvx hs ht hst a1 b1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      subst e
      linarith
    · have h := cvx hs ht hst a2 b2
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      subst e
      linarith
  · change P5 p at hp
    change P5 q at hq
    change P5 (s • p + t • q : E)
    obtain ⟨a0, a1⟩ := hp
    obtain ⟨b0, b1⟩ := hq
    refine ⟨?_, ?_⟩
    · have h := cvx hs ht hst a0 b0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      subst e
      linarith
    · have h := cvx hs ht hst a1 b1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      subst e
      linarith

def codeF : Finset (Finset (Fin 6)) :=
  {{1, 2, 4, 5}, {0, 2, 3}, {0, 2, 4}, {0, 3, 5}, {0, 1}, {0, 2}, {0, 3}, {2, 4}, {0}, {1}, {5}, ∅}

lemma code_eq : OMA.S_neural_code_six_neurons_5max_6.code = (codeF : Set (Finset (Fin 6))) := rfl

/-- The word with prescribed membership bits. -/
def ofB (b : Fin 6 → Bool) : Finset (Fin 6) := Finset.univ.filter (fun i => b i = true)

lemma wordsB : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    ((b3 = true → b0 = true) ∧
    (b3 = true → ¬b1 = true) ∧
    (b3 = true → ¬b4 = true) ∧
    (b4 = true → b2 = true) ∧
    (b2 = true → b0 = true ∨ b4 = true) ∧
    (b0 = true ∧ b5 = true → b3 = true) ∧
    (b1 = true ∧ b2 = true → b4 = true ∧ b5 = true) ∧
    (b1 = true ∧ b5 = true → b2 = true) ∧
    (b2 = true ∧ b5 = true → b1 = true)) →
    ofB ![b0, b1, b2, b3, b4, b5] ∈ codeF := by
  intro b0 b1 b2 b3 b4 b5
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide +kernel

lemma rel (x : Fin 3 → ℝ) :
    (P3 x → P0 x) ∧
    (P3 x → ¬P1 x) ∧
    (P3 x → ¬P4 x) ∧
    (P4 x → P2 x) ∧
    (P2 x → P0 x ∨ P4 x) ∧
    (P0 x ∧ P5 x → P3 x) ∧
    (P1 x ∧ P2 x → P4 x ∧ P5 x) ∧
    (P1 x ∧ P5 x → P2 x) ∧
    (P2 x ∧ P5 x → P1 x) := by
  unfold P0 P1 P2 P3 P4 P5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b, c⟩; exact a
  · rintro ⟨a, b, c⟩ ⟨d, e⟩; linarith
  · rintro ⟨a, b, c⟩ ⟨d, e, f⟩; linarith
  · rintro ⟨a, b, c⟩; exact ⟨a, b⟩
  · rintro ⟨a, b⟩
    rcases lt_or_ge 1 (x 2) with g | g
    · exact Or.inl g
    · exact Or.inr ⟨a, b, by linarith⟩
  · rintro ⟨a, b, c⟩; exact ⟨a, by linarith, by linarith⟩
  · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨⟨c, d, by linarith⟩, a, c⟩
  · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨d, b⟩
  · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨c, b⟩

lemma word_mem (σ : Finset (Fin 6)) (p : E) (h : ∀ i, p ∈ U i ↔ i ∈ σ) : σ ∈ codeF := by
  have h0 : P0 p ↔ 0 ∈ σ := h 0
  have h1 : P1 p ↔ 1 ∈ σ := h 1
  have h2 : P2 p ↔ 2 ∈ σ := h 2
  have h3 : P3 p ↔ 3 ∈ σ := h 3
  have h4 : P4 p ↔ 4 ∈ σ := h 4
  have h5 : P5 p ↔ 5 ∈ σ := h 5
  have r := rel p
  rw [h0, h1, h2, h3, h4, h5] at r
  have hσ : σ = ofB ![decide (0 ∈ σ), decide (1 ∈ σ), decide (2 ∈ σ), decide (3 ∈ σ), decide (4 ∈ σ), decide (5 ∈ σ)] := by
    ext i
    rw [ofB, Finset.mem_filter]
    fin_cases i <;> simp
  rw [hσ]
  apply wordsB
  simpa only [decide_eq_true_eq] using r

/-- A point with coordinates x, y, t carries the word once the six conditions match. -/
lemma pt (σ : Finset (Fin 6)) (x y t : ℝ)
    (h0 : (1 < t) ↔ 0 ∈ σ)
    (h1 : (t < y ∧ x + y < -t) ↔ 1 ∈ σ)
    (h2 : (t < x ∧ x + y < -t) ↔ 2 ∈ σ)
    (h3 : (1 < t ∧ 0 < x ∧ 3 < x + y + 2 * t) ↔ 3 ∈ σ)
    (h4 : (t < x ∧ x + y < -t ∧ t < 2) ↔ 4 ∈ σ)
    (h5 : (t < y ∧ t < x) ↔ 5 ∈ σ) :
    ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ σ := by
  refine ⟨!₂[x, y, t], fun i => ?_⟩
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

lemma word_real (σ : Finset (Fin 6)) (h : σ ∈ codeF) : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ σ := by
  simp only [codeF, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · apply pt _ 0 0 (-1) <;> norm_num <;> decide
  · apply pt _ 5 (-19/2) 4 <;> norm_num <;> decide
  · apply pt _ 2 (-10) (3/2) <;> norm_num <;> decide
  · apply pt _ 3 3 2 <;> norm_num <;> decide
  · apply pt _ (-10) 3 2 <;> norm_num <;> decide
  · apply pt _ 3 (-10) (5/2) <;> norm_num <;> decide
  · apply pt _ 1 1 2 <;> norm_num <;> decide
  · apply pt _ 1 (-10) (1/2) <;> norm_num <;> decide
  · apply pt _ (-1) 0 2 <;> norm_num <;> decide
  · apply pt _ (-10) 1 (1/2) <;> norm_num <;> decide
  · apply pt _ 1 1 (1/2) <;> norm_num <;> decide
  · apply pt _ 0 0 (1/2) <;> norm_num <;> decide

end NeuralSix

theorem OMA.solution : type_of% @OMA.S_neural_code_six_neurons_5max_6.main :=
  ⟨3, NeuralSix.U, ⟨NeuralSix.U_open, fun σ =>
    ⟨fun h => NeuralSix.word_real σ h, fun ⟨p, hp⟩ => NeuralSix.word_mem σ p hp⟩⟩,
    NeuralSix.U_convex⟩
