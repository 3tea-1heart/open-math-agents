import OMAStatements.S_neural_code_six_neurons_triples_9
import Mathlib

/-!
An explicit realization in dimension 12. Coordinates 0, 1, 2 belong to three points spanning a triangle
that carries the last region; coordinates 3 to 11 belong to the nine triples without the last neuron.
Each region is a neighbourhood of the hull of the points whose word contains its neuron, except that
the regions 0 and 2 cut the triangle in two overlapping halves.
-/

namespace NeuralNine

abbrev E := EuclideanSpace ℝ (Fin 12)

def P0 (x : Fin 12 → ℝ) : Prop :=
  -(x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9 + x 10 + x 11) < -20 ∧
    x 8 < 1 ∧
    x 9 < 1 ∧
    x 10 < 1 ∧
    x 11 < 1 ∧
    -x 1 < 1 ∧
    -x 2 < 1 ∧
    x 1 + x 2 - x 0 < 1

def P1 (x : Fin 12 → ℝ) : Prop :=
  -(x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9 + x 10 + x 11) < -20 ∧
    x 1 < 1 ∧
    x 2 < 1 ∧
    x 5 < 1 ∧
    x 6 < 1 ∧
    x 7 < 1 ∧
    x 11 < 1

def P2 (x : Fin 12 → ℝ) : Prop :=
  -(x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9 + x 10 + x 11) < -20 ∧
    x 4 < 1 ∧
    x 7 < 1 ∧
    x 10 < 1 ∧
    x 0 - x 1 - x 2 < 1

def P3 (x : Fin 12 → ℝ) : Prop :=
  -(x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9 + x 10 + x 11) < -20 ∧
    x 0 < 1 ∧
    x 2 < 1 ∧
    x 3 < 1 ∧
    x 6 < 1 ∧
    x 9 < 1

def P4 (x : Fin 12 → ℝ) : Prop :=
  -(x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9 + x 10 + x 11) < -20 ∧
    x 0 < 1 ∧
    x 1 < 1 ∧
    x 3 < 1 ∧
    x 4 < 1 ∧
    x 5 < 1 ∧
    x 8 < 1

def P5 (x : Fin 12 → ℝ) : Prop :=
  -(x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9 + x 10 + x 11) < -20 ∧
    x 3 < 1 ∧
    x 4 < 1 ∧
    x 5 < 1 ∧
    x 6 < 1 ∧
    x 7 < 1 ∧
    x 8 < 1 ∧
    x 9 < 1 ∧
    x 10 < 1 ∧
    x 11 < 1 ∧
    -x 1 < 1 ∧
    -x 2 < 1

def U : Fin 6 → Set E :=
  ![{p | P0 p}, {p | P1 p}, {p | P2 p}, {p | P3 p}, {p | P4 p}, {p | P5 p}]

lemma U_open (i : Fin 6) : IsOpen (U i) := by
  fin_cases i
  · refine (IsOpen.and ?_ (IsOpen.and ?_ (IsOpen.and ?_ (IsOpen.and ?_ (IsOpen.and ?_ (IsOpen.and ?_ (IsOpen.and ?_ ?_))))))) <;>
      exact isOpen_lt (by fun_prop) continuous_const
  · refine (IsOpen.and ?_ (IsOpen.and ?_ (IsOpen.and ?_ (IsOpen.and ?_ (IsOpen.and ?_ (IsOpen.and ?_ ?_)))))) <;>
      exact isOpen_lt (by fun_prop) continuous_const
  · refine (IsOpen.and ?_ (IsOpen.and ?_ (IsOpen.and ?_ (IsOpen.and ?_ ?_)))) <;>
      exact isOpen_lt (by fun_prop) continuous_const
  · refine (IsOpen.and ?_ (IsOpen.and ?_ (IsOpen.and ?_ (IsOpen.and ?_ (IsOpen.and ?_ ?_))))) <;>
      exact isOpen_lt (by fun_prop) continuous_const
  · refine (IsOpen.and ?_ (IsOpen.and ?_ (IsOpen.and ?_ (IsOpen.and ?_ (IsOpen.and ?_ (IsOpen.and ?_ ?_)))))) <;>
      exact isOpen_lt (by fun_prop) continuous_const
  · refine (IsOpen.and ?_ (IsOpen.and ?_ (IsOpen.and ?_ (IsOpen.and ?_ (IsOpen.and ?_ (IsOpen.and ?_ (IsOpen.and ?_ (IsOpen.and ?_ (IsOpen.and ?_ (IsOpen.and ?_ (IsOpen.and ?_ ?_))))))))))) <;>
      exact isOpen_lt (by fun_prop) continuous_const

lemma cvx {a b c s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) (h1 : a < c) (h2 : b < c) :
    s * a + t * b < c := by
  have h := (convex_Iio c) (show a ∈ Set.Iio c from h1) (show b ∈ Set.Iio c from h2) hs ht hst
  simpa using h

lemma U_convex (i : Fin 6) : Convex ℝ (U i) := by
  intro p hp q hq s t hs ht hst
  fin_cases i
  · change P0 p at hp
    change P0 q at hq
    change P0 (s • p + t • q : E)
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := hp
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := hq
    refine ⟨lt_of_eq_of_lt ?_ (cvx hs ht hst a0 b0), lt_of_eq_of_lt ?_ (cvx hs ht hst a1 b1), lt_of_eq_of_lt ?_ (cvx hs ht hst a2 b2), lt_of_eq_of_lt ?_ (cvx hs ht hst a3 b3), lt_of_eq_of_lt ?_ (cvx hs ht hst a4 b4), lt_of_eq_of_lt ?_ (cvx hs ht hst a5 b5), lt_of_eq_of_lt ?_ (cvx hs ht hst a6 b6), lt_of_eq_of_lt ?_ (cvx hs ht hst a7 b7)⟩ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  · change P1 p at hp
    change P1 q at hq
    change P1 (s • p + t • q : E)
    obtain ⟨a0, a1, a2, a3, a4, a5, a6⟩ := hp
    obtain ⟨b0, b1, b2, b3, b4, b5, b6⟩ := hq
    refine ⟨lt_of_eq_of_lt ?_ (cvx hs ht hst a0 b0), lt_of_eq_of_lt ?_ (cvx hs ht hst a1 b1), lt_of_eq_of_lt ?_ (cvx hs ht hst a2 b2), lt_of_eq_of_lt ?_ (cvx hs ht hst a3 b3), lt_of_eq_of_lt ?_ (cvx hs ht hst a4 b4), lt_of_eq_of_lt ?_ (cvx hs ht hst a5 b5), lt_of_eq_of_lt ?_ (cvx hs ht hst a6 b6)⟩ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  · change P2 p at hp
    change P2 q at hq
    change P2 (s • p + t • q : E)
    obtain ⟨a0, a1, a2, a3, a4⟩ := hp
    obtain ⟨b0, b1, b2, b3, b4⟩ := hq
    refine ⟨lt_of_eq_of_lt ?_ (cvx hs ht hst a0 b0), lt_of_eq_of_lt ?_ (cvx hs ht hst a1 b1), lt_of_eq_of_lt ?_ (cvx hs ht hst a2 b2), lt_of_eq_of_lt ?_ (cvx hs ht hst a3 b3), lt_of_eq_of_lt ?_ (cvx hs ht hst a4 b4)⟩ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  · change P3 p at hp
    change P3 q at hq
    change P3 (s • p + t • q : E)
    obtain ⟨a0, a1, a2, a3, a4, a5⟩ := hp
    obtain ⟨b0, b1, b2, b3, b4, b5⟩ := hq
    refine ⟨lt_of_eq_of_lt ?_ (cvx hs ht hst a0 b0), lt_of_eq_of_lt ?_ (cvx hs ht hst a1 b1), lt_of_eq_of_lt ?_ (cvx hs ht hst a2 b2), lt_of_eq_of_lt ?_ (cvx hs ht hst a3 b3), lt_of_eq_of_lt ?_ (cvx hs ht hst a4 b4), lt_of_eq_of_lt ?_ (cvx hs ht hst a5 b5)⟩ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  · change P4 p at hp
    change P4 q at hq
    change P4 (s • p + t • q : E)
    obtain ⟨a0, a1, a2, a3, a4, a5, a6⟩ := hp
    obtain ⟨b0, b1, b2, b3, b4, b5, b6⟩ := hq
    refine ⟨lt_of_eq_of_lt ?_ (cvx hs ht hst a0 b0), lt_of_eq_of_lt ?_ (cvx hs ht hst a1 b1), lt_of_eq_of_lt ?_ (cvx hs ht hst a2 b2), lt_of_eq_of_lt ?_ (cvx hs ht hst a3 b3), lt_of_eq_of_lt ?_ (cvx hs ht hst a4 b4), lt_of_eq_of_lt ?_ (cvx hs ht hst a5 b5), lt_of_eq_of_lt ?_ (cvx hs ht hst a6 b6)⟩ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  · change P5 p at hp
    change P5 q at hq
    change P5 (s • p + t • q : E)
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := hp
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := hq
    refine ⟨lt_of_eq_of_lt ?_ (cvx hs ht hst a0 b0), lt_of_eq_of_lt ?_ (cvx hs ht hst a1 b1), lt_of_eq_of_lt ?_ (cvx hs ht hst a2 b2), lt_of_eq_of_lt ?_ (cvx hs ht hst a3 b3), lt_of_eq_of_lt ?_ (cvx hs ht hst a4 b4), lt_of_eq_of_lt ?_ (cvx hs ht hst a5 b5), lt_of_eq_of_lt ?_ (cvx hs ht hst a6 b6), lt_of_eq_of_lt ?_ (cvx hs ht hst a7 b7), lt_of_eq_of_lt ?_ (cvx hs ht hst a8 b8), lt_of_eq_of_lt ?_ (cvx hs ht hst a9 b9), lt_of_eq_of_lt ?_ (cvx hs ht hst a10 b10), lt_of_eq_of_lt ?_ (cvx hs ht hst a11 b11)⟩ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

def codeF : Finset (Finset (Fin 6)) :=
  ({{0, 1, 2}, {0, 1, 3}, {0, 1, 5}, {0, 2, 3}, {0, 2, 4}, {0, 2, 5}, {0, 3, 4}, {1, 2, 3}, {1, 2, 4}, {1, 3, 4}, {2, 3, 4}, {2, 3, 5}, {2, 4, 5}, {0, 1}, {0, 2}, {0, 3}, {0, 4}, {0, 5}, {1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {2, 5}, {3, 4}, {0}, {1}, {2}, {3}, {4}, ∅} : Finset (Finset (Fin 6)))

lemma code_eq : OMA.S_neural_code_six_neurons_triples_9.code = (codeF : Set (Finset (Fin 6))) := rfl

def ofB (b : Fin 6 → Bool) : Finset (Fin 6) := Finset.univ.filter (fun i => b i = true)

lemma wordsB : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    (¬(b0 ∧ b1 ∧ b4) ∧ ¬(b0 ∧ b3 ∧ b5) ∧ ¬(b0 ∧ b4 ∧ b5) ∧ ¬(b1 ∧ b2 ∧ b5) ∧ ¬(b3 ∧ b4 ∧ b5) ∧
      ¬(b0 ∧ b1 ∧ b2 ∧ b3) ∧ ¬(b0 ∧ b2 ∧ b3 ∧ b4) ∧ ¬(b1 ∧ b2 ∧ b3 ∧ b4) ∧
      (b1 ∧ b5 → b0) ∧ (b3 ∧ b5 → b2) ∧ (b4 ∧ b5 → b2) ∧ (b5 → b0 ∨ b2)) →
    ofB ![b0, b1, b2, b3, b4, b5] ∈ codeF := by
  intro b0 b1 b2 b3 b4 b5
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;>
    first
    | (intro _; decide +kernel)
    | (intro h; exact absurd h (by decide))

lemma rel (x : Fin 12 → ℝ) :
    ¬(P0 x ∧ P1 x ∧ P4 x) ∧
    ¬(P0 x ∧ P3 x ∧ P5 x) ∧
    ¬(P0 x ∧ P4 x ∧ P5 x) ∧
    ¬(P1 x ∧ P2 x ∧ P5 x) ∧
    ¬(P3 x ∧ P4 x ∧ P5 x) ∧
    ¬(P0 x ∧ P1 x ∧ P2 x ∧ P3 x) ∧
    ¬(P0 x ∧ P2 x ∧ P3 x ∧ P4 x) ∧
    ¬(P1 x ∧ P2 x ∧ P3 x ∧ P4 x) ∧
    (P1 x ∧ P5 x → P0 x) ∧
    (P3 x ∧ P5 x → P2 x) ∧
    (P4 x ∧ P5 x → P2 x) ∧
    (P5 x → P0 x ∨ P2 x) := by
  unfold P0 P1 P2 P3 P4 P5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨h0_0, h0_1, h0_2, h0_3, h0_4, h0_5, h0_6, h0_7⟩, ⟨h1_0, h1_1, h1_2, h1_3, h1_4, h1_5, h1_6⟩, ⟨h4_0, h4_1, h4_2, h4_3, h4_4, h4_5, h4_6⟩⟩
    linarith
  · rintro ⟨⟨h0_0, h0_1, h0_2, h0_3, h0_4, h0_5, h0_6, h0_7⟩, ⟨h3_0, h3_1, h3_2, h3_3, h3_4, h3_5⟩, ⟨h5_0, h5_1, h5_2, h5_3, h5_4, h5_5, h5_6, h5_7, h5_8, h5_9, h5_10, h5_11⟩⟩
    linarith
  · rintro ⟨⟨h0_0, h0_1, h0_2, h0_3, h0_4, h0_5, h0_6, h0_7⟩, ⟨h4_0, h4_1, h4_2, h4_3, h4_4, h4_5, h4_6⟩, ⟨h5_0, h5_1, h5_2, h5_3, h5_4, h5_5, h5_6, h5_7, h5_8, h5_9, h5_10, h5_11⟩⟩
    linarith
  · rintro ⟨⟨h1_0, h1_1, h1_2, h1_3, h1_4, h1_5, h1_6⟩, ⟨h2_0, h2_1, h2_2, h2_3, h2_4⟩, ⟨h5_0, h5_1, h5_2, h5_3, h5_4, h5_5, h5_6, h5_7, h5_8, h5_9, h5_10, h5_11⟩⟩
    linarith
  · rintro ⟨⟨h3_0, h3_1, h3_2, h3_3, h3_4, h3_5⟩, ⟨h4_0, h4_1, h4_2, h4_3, h4_4, h4_5, h4_6⟩, ⟨h5_0, h5_1, h5_2, h5_3, h5_4, h5_5, h5_6, h5_7, h5_8, h5_9, h5_10, h5_11⟩⟩
    linarith
  · rintro ⟨⟨h0_0, h0_1, h0_2, h0_3, h0_4, h0_5, h0_6, h0_7⟩, ⟨h1_0, h1_1, h1_2, h1_3, h1_4, h1_5, h1_6⟩, ⟨h2_0, h2_1, h2_2, h2_3, h2_4⟩, ⟨h3_0, h3_1, h3_2, h3_3, h3_4, h3_5⟩⟩
    linarith
  · rintro ⟨⟨h0_0, h0_1, h0_2, h0_3, h0_4, h0_5, h0_6, h0_7⟩, ⟨h2_0, h2_1, h2_2, h2_3, h2_4⟩, ⟨h3_0, h3_1, h3_2, h3_3, h3_4, h3_5⟩, ⟨h4_0, h4_1, h4_2, h4_3, h4_4, h4_5, h4_6⟩⟩
    linarith
  · rintro ⟨⟨h1_0, h1_1, h1_2, h1_3, h1_4, h1_5, h1_6⟩, ⟨h2_0, h2_1, h2_2, h2_3, h2_4⟩, ⟨h3_0, h3_1, h3_2, h3_3, h3_4, h3_5⟩, ⟨h4_0, h4_1, h4_2, h4_3, h4_4, h4_5, h4_6⟩⟩
    linarith
  · rintro ⟨⟨h1_0, h1_1, h1_2, h1_3, h1_4, h1_5, h1_6⟩, ⟨h5_0, h5_1, h5_2, h5_3, h5_4, h5_5, h5_6, h5_7, h5_8, h5_9, h5_10, h5_11⟩⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨h3_0, h3_1, h3_2, h3_3, h3_4, h3_5⟩, ⟨h5_0, h5_1, h5_2, h5_3, h5_4, h5_5, h5_6, h5_7, h5_8, h5_9, h5_10, h5_11⟩⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨h4_0, h4_1, h4_2, h4_3, h4_4, h4_5, h4_6⟩, ⟨h5_0, h5_1, h5_2, h5_3, h5_4, h5_5, h5_6, h5_7, h5_8, h5_9, h5_10, h5_11⟩⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h5_0, h5_1, h5_2, h5_3, h5_4, h5_5, h5_6, h5_7, h5_8, h5_9, h5_10, h5_11⟩
    rcases lt_or_ge (x 1 + x 2 - x 0) 1 with g | g
    · left; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    · right; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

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

lemma pt (σ : Finset (Fin 6)) (x : Fin 12 → ℝ)
    (h0 : P0 x ↔ 0 ∈ σ) (h1 : P1 x ↔ 1 ∈ σ) (h2 : P2 x ↔ 2 ∈ σ) (h3 : P3 x ↔ 3 ∈ σ) (h4 : P4 x ↔ 4 ∈ σ) (h5 : P5 x ↔ 5 ∈ σ) :
    ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ σ := by
  refine ⟨WithLp.toLp 2 x, fun i => ?_⟩
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

lemma w0 : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ ({0, 1, 2} : Finset (Fin 6)) := by
  apply pt _ ![0, 0, 0, 100, 0, 0, 0, 0, 0, 0, 0, 0]
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ (0 : ℝ) + (0 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) - (0 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(0 : ℝ) < 1)
    norm_num

lemma w1 : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ ({0, 1, 3} : Finset (Fin 6)) := by
  apply pt _ ![0, 0, 0, 0, 100, 0, 0, 0, 0, 0, 0, 0]
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ (0 : ℝ) + (0 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) - (0 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(0 : ℝ) < 1)
    norm_num

lemma w2 : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ ({0, 1, 5} : Finset (Fin 6)) := by
  apply pt _ ![100, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · refine iff_of_true ?_ (by decide)
    change (-((100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ (0 : ℝ) + (0 : ℝ) - (100 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) - (0 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(0 : ℝ) < 1)
    norm_num

lemma w3 : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ ({0, 2, 3} : Finset (Fin 6)) := by
  apply pt _ ![0, 0, 0, 0, 0, 100, 0, 0, 0, 0, 0, 0]
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ (0 : ℝ) + (0 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) - (0 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(0 : ℝ) < 1)
    norm_num

lemma w4 : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ ({0, 2, 4} : Finset (Fin 6)) := by
  apply pt _ ![0, 0, 0, 0, 0, 0, 100, 0, 0, 0, 0, 0]
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ (0 : ℝ) + (0 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) - (0 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(0 : ℝ) < 1)
    norm_num

lemma w5 : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ ({0, 2, 5} : Finset (Fin 6)) := by
  apply pt _ ![100, 100, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · refine iff_of_true ?_ (by decide)
    change (-((100 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(100 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ (100 : ℝ) + (0 : ℝ) - (100 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((100 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((100 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) - (100 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((100 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((100 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (100 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((100 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(100 : ℝ) < 1 ∧ -(0 : ℝ) < 1)
    norm_num

lemma w6 : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ ({0, 3, 4} : Finset (Fin 6)) := by
  apply pt _ ![0, 0, 0, 0, 0, 0, 0, 100, 0, 0, 0, 0]
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ (0 : ℝ) + (0 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) - (0 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(0 : ℝ) < 1)
    norm_num

lemma w7 : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ ({1, 2, 3} : Finset (Fin 6)) := by
  apply pt _ ![0, 0, 0, 0, 0, 0, 0, 0, 100, 0, 0, 0]
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ (0 : ℝ) + (0 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) - (0 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(0 : ℝ) < 1)
    norm_num

lemma w8 : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ ({1, 2, 4} : Finset (Fin 6)) := by
  apply pt _ ![0, 0, 0, 0, 0, 0, 0, 0, 0, 100, 0, 0]
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ (0 : ℝ) + (0 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) - (0 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(0 : ℝ) < 1)
    norm_num

lemma w9 : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ ({1, 3, 4} : Finset (Fin 6)) := by
  apply pt _ ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 100, 0]
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ (0 : ℝ) + (0 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) - (0 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(0 : ℝ) < 1)
    norm_num

lemma w10 : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ ({2, 3, 4} : Finset (Fin 6)) := by
  apply pt _ ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 100]
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ (0 : ℝ) + (0 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) - (0 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(0 : ℝ) < 1)
    norm_num

lemma w11 : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ ({2, 3, 5} : Finset (Fin 6)) := by
  apply pt _ ![0, 100, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(100 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ (100 : ℝ) + (0 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) - (100 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(100 : ℝ) < 1 ∧ -(0 : ℝ) < 1)
    norm_num

lemma w12 : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ ({2, 4, 5} : Finset (Fin 6)) := by
  apply pt _ ![0, 0, 100, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(100 : ℝ) < 1 ∧ (0 : ℝ) + (100 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) - (0 : ℝ) - (100 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(100 : ℝ) < 1)
    norm_num

lemma w13 : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ ({0, 1} : Finset (Fin 6)) := by
  apply pt _ ![0, 0, 0, 100, 100, 0, 0, 0, 0, 0, 0, 0]
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ (0 : ℝ) + (0 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) - (0 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (100 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(0 : ℝ) < 1)
    norm_num

lemma w14 : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ ({0, 2} : Finset (Fin 6)) := by
  apply pt _ ![0, 0, 0, 100, 0, 100, 0, 0, 0, 0, 0, 0]
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ (0 : ℝ) + (0 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) - (0 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(0 : ℝ) < 1)
    norm_num

lemma w15 : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ ({0, 3} : Finset (Fin 6)) := by
  apply pt _ ![0, 0, 0, 0, 100, 100, 0, 0, 0, 0, 0, 0]
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ (0 : ℝ) + (0 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) - (0 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(0 : ℝ) < 1)
    norm_num

lemma w16 : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ ({0, 4} : Finset (Fin 6)) := by
  apply pt _ ![0, 0, 0, 0, 0, 0, 100, 100, 0, 0, 0, 0]
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ (0 : ℝ) + (0 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) - (0 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(0 : ℝ) < 1)
    norm_num

lemma w17 : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ ({0, 5} : Finset (Fin 6)) := by
  apply pt _ ![100, 50, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · refine iff_of_true ?_ (by decide)
    change (-((100 : ℝ) + (50 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(50 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ (50 : ℝ) + (0 : ℝ) - (100 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((100 : ℝ) + (50 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (50 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((100 : ℝ) + (50 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) - (50 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((100 : ℝ) + (50 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((100 : ℝ) + (50 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (100 : ℝ) < 1 ∧ (50 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((100 : ℝ) + (50 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(50 : ℝ) < 1 ∧ -(0 : ℝ) < 1)
    norm_num

lemma w18 : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ ({1, 2} : Finset (Fin 6)) := by
  apply pt _ ![0, 0, 0, 100, 0, 0, 0, 0, 100, 0, 0, 0]
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ (0 : ℝ) + (0 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) - (0 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(0 : ℝ) < 1)
    norm_num

lemma w19 : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ ({1, 3} : Finset (Fin 6)) := by
  apply pt _ ![0, 0, 0, 0, 100, 0, 0, 0, 100, 0, 0, 0]
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ (0 : ℝ) + (0 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) - (0 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(0 : ℝ) < 1)
    norm_num

lemma w20 : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ ({1, 4} : Finset (Fin 6)) := by
  apply pt _ ![0, 0, 0, 0, 0, 0, 0, 0, 0, 100, 100, 0]
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (100 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ (0 : ℝ) + (0 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (100 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (100 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) - (0 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (100 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (100 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (100 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(0 : ℝ) < 1)
    norm_num

lemma w21 : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ ({2, 3} : Finset (Fin 6)) := by
  apply pt _ ![0, 0, 0, 0, 0, 100, 0, 0, 100, 0, 0, 0]
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ (0 : ℝ) + (0 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) - (0 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (100 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(0 : ℝ) < 1)
    norm_num

lemma w22 : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ ({2, 4} : Finset (Fin 6)) := by
  apply pt _ ![0, 0, 0, 0, 0, 0, 100, 0, 0, 100, 0, 0]
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ (0 : ℝ) + (0 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) - (0 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (100 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(0 : ℝ) < 1)
    norm_num

lemma w23 : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ ({2, 5} : Finset (Fin 6)) := by
  apply pt _ ![50, 100, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · refine iff_of_false ?_ (by decide)
    change ¬(-((50 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(100 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ (100 : ℝ) + (0 : ℝ) - (50 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((50 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((50 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (50 : ℝ) - (100 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((50 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (50 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((50 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (50 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((50 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(100 : ℝ) < 1 ∧ -(0 : ℝ) < 1)
    norm_num

lemma w24 : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ ({3, 4} : Finset (Fin 6)) := by
  apply pt _ ![0, 0, 0, 0, 0, 0, 0, 100, 0, 0, 100, 0]
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ (0 : ℝ) + (0 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) - (0 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(0 : ℝ) < 1)
    norm_num

lemma w25 : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ ({0} : Finset (Fin 6)) := by
  apply pt _ ![0, 0, 0, 100, 0, 0, 0, 100, 0, 0, 0, 0]
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ (0 : ℝ) + (0 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) - (0 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(0 : ℝ) < 1)
    norm_num

lemma w26 : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ ({1} : Finset (Fin 6)) := by
  apply pt _ ![0, 0, 0, 100, 0, 0, 0, 0, 0, 0, 100, 0]
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ (0 : ℝ) + (0 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) - (0 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ)) < -20 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(0 : ℝ) < 1)
    norm_num

lemma w27 : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ ({2} : Finset (Fin 6)) := by
  apply pt _ ![0, 0, 0, 100, 0, 0, 0, 0, 0, 0, 0, 100]
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ (0 : ℝ) + (0 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) - (0 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ)) < -20 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(0 : ℝ) < 1)
    norm_num

lemma w28 : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ ({3} : Finset (Fin 6)) := by
  apply pt _ ![0, 0, 0, 0, 100, 0, 0, 0, 0, 0, 0, 100]
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ (0 : ℝ) + (0 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ)) < -20 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) - (0 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(0 : ℝ) < 1)
    norm_num

lemma w29 : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ ({4} : Finset (Fin 6)) := by
  apply pt _ ![0, 0, 0, 0, 0, 0, 100, 0, 0, 0, 100, 0]
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ (0 : ℝ) + (0 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) - (0 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change (-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (100 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (100 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(0 : ℝ) < 1)
    norm_num

lemma w30 : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ (∅ : Finset (Fin 6)) := by
  apply pt _ ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ (0 : ℝ) + (0 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) - (0 : ℝ) - (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬(-((0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ) + (0 : ℝ)) < -20 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ -(0 : ℝ) < 1 ∧ -(0 : ℝ) < 1)
    norm_num

lemma word_real (σ : Finset (Fin 6)) (h : σ ∈ codeF) : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ σ := by
  simp only [codeF, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · exact w0
  · exact w1
  · exact w2
  · exact w3
  · exact w4
  · exact w5
  · exact w6
  · exact w7
  · exact w8
  · exact w9
  · exact w10
  · exact w11
  · exact w12
  · exact w13
  · exact w14
  · exact w15
  · exact w16
  · exact w17
  · exact w18
  · exact w19
  · exact w20
  · exact w21
  · exact w22
  · exact w23
  · exact w24
  · exact w25
  · exact w26
  · exact w27
  · exact w28
  · exact w29
  · exact w30

end NeuralNine

theorem OMA.solution : type_of% @OMA.S_neural_code_six_neurons_triples_9.main :=
  ⟨12, NeuralNine.U, ⟨NeuralNine.U_open, fun σ =>
    ⟨fun h => NeuralNine.word_real σ h, fun ⟨p, hp⟩ => NeuralNine.word_mem σ p hp⟩⟩,
    NeuralNine.U_convex⟩
