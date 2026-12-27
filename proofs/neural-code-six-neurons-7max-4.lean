import OMAStatements.S_neural_code_six_neurons_7max_4
import Mathlib

/-!
An explicit realization in the plane by intersections of open half-planes, coordinates (x, y):
U1 = (x < 2y + 1, 2x + y < 0), U2 = its mirror image under x -> -x,
U4 = (x < y, x < 2y + 1), U5 = its mirror image,
U3 = (-4/5 < y < -7/10, |x| < 13/20), U6 = (-13/10 < y < -6/5).
-/

namespace NeuralSevenFour

abbrev E := EuclideanSpace ℝ (Fin 2)

def P0 (x y : ℝ) : Prop :=
  0 < (-1) * x + (2) * y + (1) ∧ 0 < (-2) * x + (-1) * y + (0)

def P1 (x y : ℝ) : Prop :=
  0 < (1) * x + (2) * y + (1) ∧ 0 < (2) * x + (-1) * y + (0)

def P2 (x y : ℝ) : Prop :=
  0 < (0) * x + (20) * y + (16) ∧ 0 < (0) * x + (-20) * y + (-14) ∧ 0 < (20) * x + (0) * y + (13) ∧ 0 < (-20) * x + (0) * y + (13)

def P3 (x y : ℝ) : Prop :=
  0 < (-1) * x + (1) * y + (0) ∧ 0 < (-1) * x + (2) * y + (1)

def P4 (x y : ℝ) : Prop :=
  0 < (1) * x + (1) * y + (0) ∧ 0 < (1) * x + (2) * y + (1)

def P5 (x y : ℝ) : Prop :=
  0 < (0) * x + (20) * y + (26) ∧ 0 < (0) * x + (-20) * y + (-24)

def U : Fin 6 → Set E :=
  ![{p | P0 (p 0) (p 1)}, {p | P1 (p 0) (p 1)}, {p | P2 (p 0) (p 1)}, {p | P3 (p 0) (p 1)}, {p | P4 (p 0) (p 1)}, {p | P5 (p 0) (p 1)}]

lemma U_open (i : Fin 6) : IsOpen (U i) := by
  fin_cases i
  · refine (IsOpen.and ?_ ?_) <;>
      exact isOpen_lt continuous_const (by fun_prop)
  · refine (IsOpen.and ?_ ?_) <;>
      exact isOpen_lt continuous_const (by fun_prop)
  · refine (IsOpen.and ?_ (IsOpen.and ?_ (IsOpen.and ?_ ?_))) <;>
      exact isOpen_lt continuous_const (by fun_prop)
  · refine (IsOpen.and ?_ ?_) <;>
      exact isOpen_lt continuous_const (by fun_prop)
  · refine (IsOpen.and ?_ ?_) <;>
      exact isOpen_lt continuous_const (by fun_prop)
  · refine (IsOpen.and ?_ ?_) <;>
      exact isOpen_lt continuous_const (by fun_prop)

lemma cvx {a b c x y u v s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (h1 : 0 < a * x + b * y + c) (h2 : 0 < a * u + b * v + c) :
    0 < a * (s * x + t * u) + b * (s * y + t * v) + c := by
  have h := (convex_Ioi (0 : ℝ)) (Set.mem_Ioi.2 h1) (Set.mem_Ioi.2 h2) hs ht hst
  have e : a * (s * x + t * u) + b * (s * y + t * v) + c
      = s * (a * x + b * y + c) + t * (a * u + b * v + c) := by
    linear_combination (-c) * hst
  rw [e]
  simpa using h

lemma U_convex (i : Fin 6) : Convex ℝ (U i) := by
  intro p hp q hq s t hs ht hst
  fin_cases i
  · change P0 (p 0) (p 1) at hp
    change P0 (q 0) (q 1) at hq
    change P0 (s * p 0 + t * q 0) (s * p 1 + t * q 1)
    obtain ⟨a0, a1⟩ := hp
    obtain ⟨b0, b1⟩ := hq
    exact ⟨cvx hs ht hst a0 b0, cvx hs ht hst a1 b1⟩
  · change P1 (p 0) (p 1) at hp
    change P1 (q 0) (q 1) at hq
    change P1 (s * p 0 + t * q 0) (s * p 1 + t * q 1)
    obtain ⟨a0, a1⟩ := hp
    obtain ⟨b0, b1⟩ := hq
    exact ⟨cvx hs ht hst a0 b0, cvx hs ht hst a1 b1⟩
  · change P2 (p 0) (p 1) at hp
    change P2 (q 0) (q 1) at hq
    change P2 (s * p 0 + t * q 0) (s * p 1 + t * q 1)
    obtain ⟨a0, a1, a2, a3⟩ := hp
    obtain ⟨b0, b1, b2, b3⟩ := hq
    exact ⟨cvx hs ht hst a0 b0, cvx hs ht hst a1 b1, cvx hs ht hst a2 b2, cvx hs ht hst a3 b3⟩
  · change P3 (p 0) (p 1) at hp
    change P3 (q 0) (q 1) at hq
    change P3 (s * p 0 + t * q 0) (s * p 1 + t * q 1)
    obtain ⟨a0, a1⟩ := hp
    obtain ⟨b0, b1⟩ := hq
    exact ⟨cvx hs ht hst a0 b0, cvx hs ht hst a1 b1⟩
  · change P4 (p 0) (p 1) at hp
    change P4 (q 0) (q 1) at hq
    change P4 (s * p 0 + t * q 0) (s * p 1 + t * q 1)
    obtain ⟨a0, a1⟩ := hp
    obtain ⟨b0, b1⟩ := hq
    exact ⟨cvx hs ht hst a0 b0, cvx hs ht hst a1 b1⟩
  · change P5 (p 0) (p 1) at hp
    change P5 (q 0) (q 1) at hq
    change P5 (s * p 0 + t * q 0) (s * p 1 + t * q 1)
    obtain ⟨a0, a1⟩ := hp
    obtain ⟨b0, b1⟩ := hq
    exact ⟨cvx hs ht hst a0 b0, cvx hs ht hst a1 b1⟩

def codeF : Finset (Finset (Fin 6)) :=
  {{0, 3, 4}, {0, 3, 5}, {1, 3, 4}, {1, 4, 5}, {0, 1}, {0, 2}, {1, 2}, {0, 3}, {1, 4}, {3, 4}, {0}, {1}, {2}, {5}, ∅}

lemma code_eq : OMA.S_neural_code_six_neurons_7max_4.code = (codeF : Set (Finset (Fin 6))) := rfl

/-- The word with prescribed membership bits. -/
def ofB (b : Fin 6 → Bool) : Finset (Fin 6) := Finset.univ.filter (fun i => b i = true)

lemma wordsB : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    ((b0 = true ∧ b4 = true → b3 = true) ∧
      (b1 = true ∧ b3 = true → b4 = true) ∧
      (b5 = true ∧ b0 = true → b3 = true) ∧
      (b5 = true ∧ b1 = true → b4 = true) ∧
      (b5 = true ∧ b3 = true → b0 = true) ∧
      (b5 = true ∧ b4 = true → b1 = true) ∧
      ¬(b0 = true ∧ b1 = true ∧ b3 = true) ∧
      ¬(b0 = true ∧ b1 = true ∧ b4 = true) ∧
      ¬(b0 = true ∧ b1 = true ∧ b2 = true) ∧
      ¬(b2 = true ∧ b3 = true) ∧
      ¬(b2 = true ∧ b4 = true) ∧
      ¬(b2 = true ∧ b5 = true) ∧
      (b3 = true → b0 = true ∨ b4 = true) ∧
      (b4 = true → b1 = true ∨ b3 = true)) →
    ofB ![b0, b1, b2, b3, b4, b5] ∈ codeF := by
  intro b0 b1 b2 b3 b4 b5
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide +kernel

lemma rel (x y : ℝ) :
    ((P0 x y ∧ P4 x y → P3 x y) ∧
      (P1 x y ∧ P3 x y → P4 x y) ∧
      (P5 x y ∧ P0 x y → P3 x y) ∧
      (P5 x y ∧ P1 x y → P4 x y) ∧
      (P5 x y ∧ P3 x y → P0 x y) ∧
      (P5 x y ∧ P4 x y → P1 x y) ∧
      ¬(P0 x y ∧ P1 x y ∧ P3 x y) ∧
      ¬(P0 x y ∧ P1 x y ∧ P4 x y) ∧
      ¬(P0 x y ∧ P1 x y ∧ P2 x y) ∧
      ¬(P2 x y ∧ P3 x y) ∧
      ¬(P2 x y ∧ P4 x y) ∧
      ¬(P2 x y ∧ P5 x y) ∧
      (P3 x y → P0 x y ∨ P4 x y) ∧
      (P4 x y → P1 x y ∨ P3 x y)) := by
  unfold P0 P1 P2 P3 P4 P5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨h0_0, h0_1⟩, ⟨h4_0, h4_1⟩⟩
    refine ⟨?_, ?_⟩ <;> linarith
  · rintro ⟨⟨h1_0, h1_1⟩, ⟨h3_0, h3_1⟩⟩
    refine ⟨?_, ?_⟩ <;> linarith
  · rintro ⟨⟨h5_0, h5_1⟩, ⟨h0_0, h0_1⟩⟩
    refine ⟨?_, ?_⟩ <;> linarith
  · rintro ⟨⟨h5_0, h5_1⟩, ⟨h1_0, h1_1⟩⟩
    refine ⟨?_, ?_⟩ <;> linarith
  · rintro ⟨⟨h5_0, h5_1⟩, ⟨h3_0, h3_1⟩⟩
    refine ⟨?_, ?_⟩ <;> linarith
  · rintro ⟨⟨h5_0, h5_1⟩, ⟨h4_0, h4_1⟩⟩
    refine ⟨?_, ?_⟩ <;> linarith
  · rintro ⟨⟨h0_0, h0_1⟩, ⟨h1_0, h1_1⟩, ⟨h3_0, h3_1⟩⟩
    linarith
  · rintro ⟨⟨h0_0, h0_1⟩, ⟨h1_0, h1_1⟩, ⟨h4_0, h4_1⟩⟩
    linarith
  · rintro ⟨⟨h0_0, h0_1⟩, ⟨h1_0, h1_1⟩, ⟨h2_0, h2_1, h2_2, h2_3⟩⟩
    linarith
  · rintro ⟨⟨h2_0, h2_1, h2_2, h2_3⟩, ⟨h3_0, h3_1⟩⟩
    linarith
  · rintro ⟨⟨h2_0, h2_1, h2_2, h2_3⟩, ⟨h4_0, h4_1⟩⟩
    linarith
  · rintro ⟨⟨h2_0, h2_1, h2_2, h2_3⟩, ⟨h5_0, h5_1⟩⟩
    linarith
  · rintro ⟨h3_0, h3_1⟩
    rcases lt_or_ge 0 ((-2) * x + (-1) * y + (0)) with g | g
    · left; refine ⟨?_, ?_⟩ <;> linarith
    · right; refine ⟨?_, ?_⟩ <;> linarith
  · rintro ⟨h4_0, h4_1⟩
    rcases lt_or_ge 0 ((2) * x + (-1) * y + (0)) with g | g
    · left; refine ⟨?_, ?_⟩ <;> linarith
    · right; refine ⟨?_, ?_⟩ <;> linarith

lemma word_mem (σ : Finset (Fin 6)) (p : E) (h : ∀ i, p ∈ U i ↔ i ∈ σ) : σ ∈ codeF := by
  have h0 : P0 (p 0) (p 1) ↔ 0 ∈ σ := h 0
  have h1 : P1 (p 0) (p 1) ↔ 1 ∈ σ := h 1
  have h2 : P2 (p 0) (p 1) ↔ 2 ∈ σ := h 2
  have h3 : P3 (p 0) (p 1) ↔ 3 ∈ σ := h 3
  have h4 : P4 (p 0) (p 1) ↔ 4 ∈ σ := h 4
  have h5 : P5 (p 0) (p 1) ↔ 5 ∈ σ := h 5
  have r := rel (p 0) (p 1)
  rw [h0, h1, h2, h3, h4, h5] at r
  have hσ : σ = ofB ![decide (0 ∈ σ), decide (1 ∈ σ), decide (2 ∈ σ), decide (3 ∈ σ), decide (4 ∈ σ), decide (5 ∈ σ)] := by
    ext i
    rw [ofB, Finset.mem_filter]
    fin_cases i <;> simp
  rw [hσ]
  apply wordsB
  simpa only [decide_eq_true_eq] using r

lemma pt (σ : Finset (Fin 6)) (x y : ℝ)
    (h0 : P0 x y ↔ 0 ∈ σ) (h1 : P1 x y ↔ 1 ∈ σ) (h2 : P2 x y ↔ 2 ∈ σ) (h3 : P3 x y ↔ 3 ∈ σ) (h4 : P4 x y ↔ 4 ∈ σ) (h5 : P5 x y ↔ 5 ∈ σ) :
    ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ σ := by
  refine ⟨!₂[x, y], fun i => ?_⟩
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

lemma word_real (σ : Finset (Fin 6)) (h : σ ∈ codeF) : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ σ := by
  simp only [codeF, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · apply pt _ (-1) (3/2)
    · exact iff_of_true (by norm_num [P0]) (by decide)
    · exact iff_of_false (by norm_num [P1]) (by decide)
    · exact iff_of_false (by norm_num [P2]) (by decide)
    · exact iff_of_true (by norm_num [P3]) (by decide)
    · exact iff_of_true (by norm_num [P4]) (by decide)
    · exact iff_of_false (by norm_num [P5]) (by decide)
  · apply pt _ (-2) (-5/4)
    · exact iff_of_true (by norm_num [P0]) (by decide)
    · exact iff_of_false (by norm_num [P1]) (by decide)
    · exact iff_of_false (by norm_num [P2]) (by decide)
    · exact iff_of_true (by norm_num [P3]) (by decide)
    · exact iff_of_false (by norm_num [P4]) (by decide)
    · exact iff_of_true (by norm_num [P5]) (by decide)
  · apply pt _ (1) (3/2)
    · exact iff_of_false (by norm_num [P0]) (by decide)
    · exact iff_of_true (by norm_num [P1]) (by decide)
    · exact iff_of_false (by norm_num [P2]) (by decide)
    · exact iff_of_true (by norm_num [P3]) (by decide)
    · exact iff_of_true (by norm_num [P4]) (by decide)
    · exact iff_of_false (by norm_num [P5]) (by decide)
  · apply pt _ (2) (-5/4)
    · exact iff_of_false (by norm_num [P0]) (by decide)
    · exact iff_of_true (by norm_num [P1]) (by decide)
    · exact iff_of_false (by norm_num [P2]) (by decide)
    · exact iff_of_false (by norm_num [P3]) (by decide)
    · exact iff_of_true (by norm_num [P4]) (by decide)
    · exact iff_of_true (by norm_num [P5]) (by decide)
  · apply pt _ (0) (-1/4)
    · exact iff_of_true (by norm_num [P0]) (by decide)
    · exact iff_of_true (by norm_num [P1]) (by decide)
    · exact iff_of_false (by norm_num [P2]) (by decide)
    · exact iff_of_false (by norm_num [P3]) (by decide)
    · exact iff_of_false (by norm_num [P4]) (by decide)
    · exact iff_of_false (by norm_num [P5]) (by decide)
  · apply pt _ (-3/5) (-3/4)
    · exact iff_of_true (by norm_num [P0]) (by decide)
    · exact iff_of_false (by norm_num [P1]) (by decide)
    · exact iff_of_true (by norm_num [P2]) (by decide)
    · exact iff_of_false (by norm_num [P3]) (by decide)
    · exact iff_of_false (by norm_num [P4]) (by decide)
    · exact iff_of_false (by norm_num [P5]) (by decide)
  · apply pt _ (3/5) (-3/4)
    · exact iff_of_false (by norm_num [P0]) (by decide)
    · exact iff_of_true (by norm_num [P1]) (by decide)
    · exact iff_of_true (by norm_num [P2]) (by decide)
    · exact iff_of_false (by norm_num [P3]) (by decide)
    · exact iff_of_false (by norm_num [P4]) (by decide)
    · exact iff_of_false (by norm_num [P5]) (by decide)
  · apply pt _ (-1) (0)
    · exact iff_of_true (by norm_num [P0]) (by decide)
    · exact iff_of_false (by norm_num [P1]) (by decide)
    · exact iff_of_false (by norm_num [P2]) (by decide)
    · exact iff_of_true (by norm_num [P3]) (by decide)
    · exact iff_of_false (by norm_num [P4]) (by decide)
    · exact iff_of_false (by norm_num [P5]) (by decide)
  · apply pt _ (1) (0)
    · exact iff_of_false (by norm_num [P0]) (by decide)
    · exact iff_of_true (by norm_num [P1]) (by decide)
    · exact iff_of_false (by norm_num [P2]) (by decide)
    · exact iff_of_false (by norm_num [P3]) (by decide)
    · exact iff_of_true (by norm_num [P4]) (by decide)
    · exact iff_of_false (by norm_num [P5]) (by decide)
  · apply pt _ (0) (1)
    · exact iff_of_false (by norm_num [P0]) (by decide)
    · exact iff_of_false (by norm_num [P1]) (by decide)
    · exact iff_of_false (by norm_num [P2]) (by decide)
    · exact iff_of_true (by norm_num [P3]) (by decide)
    · exact iff_of_true (by norm_num [P4]) (by decide)
    · exact iff_of_false (by norm_num [P5]) (by decide)
  · apply pt _ (-1/2) (-3/5)
    · exact iff_of_true (by norm_num [P0]) (by decide)
    · exact iff_of_false (by norm_num [P1]) (by decide)
    · exact iff_of_false (by norm_num [P2]) (by decide)
    · exact iff_of_false (by norm_num [P3]) (by decide)
    · exact iff_of_false (by norm_num [P4]) (by decide)
    · exact iff_of_false (by norm_num [P5]) (by decide)
  · apply pt _ (1/2) (-3/5)
    · exact iff_of_false (by norm_num [P0]) (by decide)
    · exact iff_of_true (by norm_num [P1]) (by decide)
    · exact iff_of_false (by norm_num [P2]) (by decide)
    · exact iff_of_false (by norm_num [P3]) (by decide)
    · exact iff_of_false (by norm_num [P4]) (by decide)
    · exact iff_of_false (by norm_num [P5]) (by decide)
  · apply pt _ (0) (-3/4)
    · exact iff_of_false (by norm_num [P0]) (by decide)
    · exact iff_of_false (by norm_num [P1]) (by decide)
    · exact iff_of_true (by norm_num [P2]) (by decide)
    · exact iff_of_false (by norm_num [P3]) (by decide)
    · exact iff_of_false (by norm_num [P4]) (by decide)
    · exact iff_of_false (by norm_num [P5]) (by decide)
  · apply pt _ (0) (-5/4)
    · exact iff_of_false (by norm_num [P0]) (by decide)
    · exact iff_of_false (by norm_num [P1]) (by decide)
    · exact iff_of_false (by norm_num [P2]) (by decide)
    · exact iff_of_false (by norm_num [P3]) (by decide)
    · exact iff_of_false (by norm_num [P4]) (by decide)
    · exact iff_of_true (by norm_num [P5]) (by decide)
  · apply pt _ (0) (-5)
    · exact iff_of_false (by norm_num [P0]) (by decide)
    · exact iff_of_false (by norm_num [P1]) (by decide)
    · exact iff_of_false (by norm_num [P2]) (by decide)
    · exact iff_of_false (by norm_num [P3]) (by decide)
    · exact iff_of_false (by norm_num [P4]) (by decide)
    · exact iff_of_false (by norm_num [P5]) (by decide)

end NeuralSevenFour

theorem OMA.solution : type_of% @OMA.S_neural_code_six_neurons_7max_4.main :=
  ⟨2, NeuralSevenFour.U, ⟨NeuralSevenFour.U_open, fun σ =>
    ⟨fun h => NeuralSevenFour.word_real σ h, fun ⟨p, hp⟩ => NeuralSevenFour.word_mem σ p hp⟩⟩,
    NeuralSevenFour.U_convex⟩
