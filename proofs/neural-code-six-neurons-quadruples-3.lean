import OMAStatements.S_neural_code_six_neurons_quadruples_3
import Mathlib

/-!
An explicit realization in dimension 3, coordinates `x, y, t`:
`U 0 = (y > x + t)`, `U 1 = (y > -x + t)`, `U 2 = (y > |x| - 2 t)`, `U 3 = U 2 ∩ (t > 0)`,
`U 4 = (y < 0)`, `U 5 = U 0 ∩ U 1 ∩ (t < 0)`.
The cones `U 0 ∩ U 1` and `U 2` have the same section at `t = 0`; the first is the smaller one for
`t > 0` and the larger one for `t < 0`.
-/

namespace NeuralQuadThree

abbrev E := EuclideanSpace ℝ (Fin 3)

def P0 (x : Fin 3 → ℝ) : Prop :=
  x 0 + x 2 - x 1 < 0

def P1 (x : Fin 3 → ℝ) : Prop :=
  x 2 - x 0 - x 1 < 0

def P2 (x : Fin 3 → ℝ) : Prop :=
  x 0 - 2 * x 2 - x 1 < 0 ∧ -x 0 - 2 * x 2 - x 1 < 0

def P3 (x : Fin 3 → ℝ) : Prop :=
  x 0 - 2 * x 2 - x 1 < 0 ∧ -x 0 - 2 * x 2 - x 1 < 0 ∧ -x 2 < 0

def P4 (x : Fin 3 → ℝ) : Prop :=
  x 1 < 0

def P5 (x : Fin 3 → ℝ) : Prop :=
  x 0 + x 2 - x 1 < 0 ∧ x 2 - x 0 - x 1 < 0 ∧ x 2 < 0

def U : Fin 6 → Set E :=
  ![{p | P0 p}, {p | P1 p}, {p | P2 p}, {p | P3 p}, {p | P4 p}, {p | P5 p}]

lemma U_open (i : Fin 6) : IsOpen (U i) := by
  fin_cases i
  · exact isOpen_lt (by fun_prop) continuous_const
  · exact isOpen_lt (by fun_prop) continuous_const
  · refine (IsOpen.and ?_ ?_) <;>
      exact isOpen_lt (by fun_prop) continuous_const
  · refine (IsOpen.and ?_ (IsOpen.and ?_ ?_)) <;>
      exact isOpen_lt (by fun_prop) continuous_const
  · exact isOpen_lt (by fun_prop) continuous_const
  · refine (IsOpen.and ?_ (IsOpen.and ?_ ?_)) <;>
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
    have a0 := hp
    have b0 := hq
    refine lt_of_eq_of_lt ?_ (cvx hs ht hst a0 b0) <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  · change P1 p at hp
    change P1 q at hq
    change P1 (s • p + t • q : E)
    have a0 := hp
    have b0 := hq
    refine lt_of_eq_of_lt ?_ (cvx hs ht hst a0 b0) <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  · change P2 p at hp
    change P2 q at hq
    change P2 (s • p + t • q : E)
    obtain ⟨a0, a1⟩ := hp
    obtain ⟨b0, b1⟩ := hq
    refine ⟨lt_of_eq_of_lt ?_ (cvx hs ht hst a0 b0), lt_of_eq_of_lt ?_ (cvx hs ht hst a1 b1)⟩ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  · change P3 p at hp
    change P3 q at hq
    change P3 (s • p + t • q : E)
    obtain ⟨a0, a1, a2⟩ := hp
    obtain ⟨b0, b1, b2⟩ := hq
    refine ⟨lt_of_eq_of_lt ?_ (cvx hs ht hst a0 b0), lt_of_eq_of_lt ?_ (cvx hs ht hst a1 b1), lt_of_eq_of_lt ?_ (cvx hs ht hst a2 b2)⟩ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  · change P4 p at hp
    change P4 q at hq
    change P4 (s • p + t • q : E)
    have a0 := hp
    have b0 := hq
    refine lt_of_eq_of_lt ?_ (cvx hs ht hst a0 b0) <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  · change P5 p at hp
    change P5 q at hq
    change P5 (s • p + t • q : E)
    obtain ⟨a0, a1, a2⟩ := hp
    obtain ⟨b0, b1, b2⟩ := hq
    refine ⟨lt_of_eq_of_lt ?_ (cvx hs ht hst a0 b0), lt_of_eq_of_lt ?_ (cvx hs ht hst a1 b1), lt_of_eq_of_lt ?_ (cvx hs ht hst a2 b2)⟩ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

def codeF : Finset (Finset (Fin 6)) :=
  {{0, 1, 2, 3}, {0, 1, 2, 5}, {0, 1, 4, 5}, {0, 2, 3, 4}, {1, 2, 3, 4}, {0, 1, 2}, {0, 1, 5}, {0, 2, 3}, {1, 2, 3},
    {2, 3, 4}, {0, 4}, {1, 4}, {2, 3}, {0}, {1}, {4}, ∅}

lemma code_eq : OMA.S_neural_code_six_neurons_quadruples_3.code = (codeF : Set (Finset (Fin 6))) := rfl

def ofB (b : Fin 6 → Bool) : Finset (Fin 6) := Finset.univ.filter (fun i => b i = true)

lemma wordsB : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    ((b3 → b2) ∧
      (b2 → b3 ∨ (b0 ∧ b1)) ∧
      (b5 → b0 ∧ b1) ∧
      (b0 ∧ b1 → b2 ∨ b5) ∧
      ¬(b3 ∧ b5) ∧
      (b4 ∧ b2 → b3) ∧
      ¬(b4 ∧ b2 ∧ b0 ∧ b1)) →
    ofB ![b0, b1, b2, b3, b4, b5] ∈ codeF := by
  intro b0 b1 b2 b3 b4 b5
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;>
    first
    | (intro _; decide +kernel)
    | (intro h; exact absurd h (by decide))

lemma rel (x : Fin 3 → ℝ) :
      (P3 x → P2 x) ∧
      (P2 x → P3 x ∨ (P0 x ∧ P1 x)) ∧
      (P5 x → P0 x ∧ P1 x) ∧
      (P0 x ∧ P1 x → P2 x ∨ P5 x) ∧
      ¬(P3 x ∧ P5 x) ∧
      (P4 x ∧ P2 x → P3 x) ∧
      ¬(P4 x ∧ P2 x ∧ P0 x ∧ P1 x) := by
  unfold P0 P1 P2 P3 P4 P5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨h1, h2, _⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    rcases lt_or_ge (-x 2) 0 with g | g
    · exact Or.inl ⟨h1, h2, g⟩
    · right; constructor <;> linarith
  · rintro ⟨h1, h2, _⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    rcases lt_or_ge (x 2) 0 with g | g
    · exact Or.inr ⟨h1, h2, g⟩
    · left; constructor <;> linarith
  · rintro ⟨⟨_, _, h1⟩, _, _, h2⟩
    linarith
  · rintro ⟨h, h1, h2⟩
    refine ⟨h1, h2, ?_⟩
    linarith
  · rintro ⟨h, ⟨h1, h2⟩, h3, h4⟩
    linarith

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

lemma pt (σ : Finset (Fin 6)) (x : Fin 3 → ℝ)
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

lemma w0 : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ ({0, 1, 2, 3} : Finset (Fin 6)) := by
  apply pt _ ![0, 2, 1]
  · refine iff_of_true ?_ (by decide)
    change ((0 : ℝ) + (1 : ℝ) - (2 : ℝ) < 0)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change ((1 : ℝ) - (0 : ℝ) - (2 : ℝ) < 0)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change ((0 : ℝ) - 2 * (1 : ℝ) - (2 : ℝ) < 0 ∧ -(0 : ℝ) - 2 * (1 : ℝ) - (2 : ℝ) < 0)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change ((0 : ℝ) - 2 * (1 : ℝ) - (2 : ℝ) < 0 ∧ -(0 : ℝ) - 2 * (1 : ℝ) - (2 : ℝ) < 0 ∧ -(1 : ℝ) < 0)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬((2 : ℝ) < 0)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬((0 : ℝ) + (1 : ℝ) - (2 : ℝ) < 0 ∧ (1 : ℝ) - (0 : ℝ) - (2 : ℝ) < 0 ∧ (1 : ℝ) < 0)
    norm_num

lemma w1 : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ ({0, 1, 2, 5} : Finset (Fin 6)) := by
  apply pt _ ![0, 3, -1]
  · refine iff_of_true ?_ (by decide)
    change ((0 : ℝ) + (-1 : ℝ) - (3 : ℝ) < 0)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change ((-1 : ℝ) - (0 : ℝ) - (3 : ℝ) < 0)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change ((0 : ℝ) - 2 * (-1 : ℝ) - (3 : ℝ) < 0 ∧ -(0 : ℝ) - 2 * (-1 : ℝ) - (3 : ℝ) < 0)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬((0 : ℝ) - 2 * (-1 : ℝ) - (3 : ℝ) < 0 ∧ -(0 : ℝ) - 2 * (-1 : ℝ) - (3 : ℝ) < 0 ∧ -(-1 : ℝ) < 0)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬((3 : ℝ) < 0)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change ((0 : ℝ) + (-1 : ℝ) - (3 : ℝ) < 0 ∧ (-1 : ℝ) - (0 : ℝ) - (3 : ℝ) < 0 ∧ (-1 : ℝ) < 0)
    norm_num

lemma w2 : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ ({0, 1, 4, 5} : Finset (Fin 6)) := by
  apply pt _ ![0, -1, -2]
  · refine iff_of_true ?_ (by decide)
    change ((0 : ℝ) + (-2 : ℝ) - (-1 : ℝ) < 0)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change ((-2 : ℝ) - (0 : ℝ) - (-1 : ℝ) < 0)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬((0 : ℝ) - 2 * (-2 : ℝ) - (-1 : ℝ) < 0 ∧ -(0 : ℝ) - 2 * (-2 : ℝ) - (-1 : ℝ) < 0)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬((0 : ℝ) - 2 * (-2 : ℝ) - (-1 : ℝ) < 0 ∧ -(0 : ℝ) - 2 * (-2 : ℝ) - (-1 : ℝ) < 0 ∧ -(-2 : ℝ) < 0)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change ((-1 : ℝ) < 0)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change ((0 : ℝ) + (-2 : ℝ) - (-1 : ℝ) < 0 ∧ (-2 : ℝ) - (0 : ℝ) - (-1 : ℝ) < 0 ∧ (-2 : ℝ) < 0)
    norm_num

lemma w3 : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ ({0, 2, 3, 4} : Finset (Fin 6)) := by
  apply pt _ ![-3, -1/2, 2]
  · refine iff_of_true ?_ (by decide)
    change ((-3 : ℝ) + (2 : ℝ) - (-1/2 : ℝ) < 0)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬((2 : ℝ) - (-3 : ℝ) - (-1/2 : ℝ) < 0)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change ((-3 : ℝ) - 2 * (2 : ℝ) - (-1/2 : ℝ) < 0 ∧ -(-3 : ℝ) - 2 * (2 : ℝ) - (-1/2 : ℝ) < 0)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change ((-3 : ℝ) - 2 * (2 : ℝ) - (-1/2 : ℝ) < 0 ∧ -(-3 : ℝ) - 2 * (2 : ℝ) - (-1/2 : ℝ) < 0 ∧ -(2 : ℝ) < 0)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change ((-1/2 : ℝ) < 0)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬((-3 : ℝ) + (2 : ℝ) - (-1/2 : ℝ) < 0 ∧ (2 : ℝ) - (-3 : ℝ) - (-1/2 : ℝ) < 0 ∧ (2 : ℝ) < 0)
    norm_num

lemma w4 : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ ({1, 2, 3, 4} : Finset (Fin 6)) := by
  apply pt _ ![3, -1/2, 2]
  · refine iff_of_false ?_ (by decide)
    change ¬((3 : ℝ) + (2 : ℝ) - (-1/2 : ℝ) < 0)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change ((2 : ℝ) - (3 : ℝ) - (-1/2 : ℝ) < 0)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change ((3 : ℝ) - 2 * (2 : ℝ) - (-1/2 : ℝ) < 0 ∧ -(3 : ℝ) - 2 * (2 : ℝ) - (-1/2 : ℝ) < 0)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change ((3 : ℝ) - 2 * (2 : ℝ) - (-1/2 : ℝ) < 0 ∧ -(3 : ℝ) - 2 * (2 : ℝ) - (-1/2 : ℝ) < 0 ∧ -(2 : ℝ) < 0)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change ((-1/2 : ℝ) < 0)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬((3 : ℝ) + (2 : ℝ) - (-1/2 : ℝ) < 0 ∧ (2 : ℝ) - (3 : ℝ) - (-1/2 : ℝ) < 0 ∧ (2 : ℝ) < 0)
    norm_num

lemma w5 : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ ({0, 1, 2} : Finset (Fin 6)) := by
  apply pt _ ![0, 1, 0]
  · refine iff_of_true ?_ (by decide)
    change ((0 : ℝ) + (0 : ℝ) - (1 : ℝ) < 0)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change ((0 : ℝ) - (0 : ℝ) - (1 : ℝ) < 0)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change ((0 : ℝ) - 2 * (0 : ℝ) - (1 : ℝ) < 0 ∧ -(0 : ℝ) - 2 * (0 : ℝ) - (1 : ℝ) < 0)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬((0 : ℝ) - 2 * (0 : ℝ) - (1 : ℝ) < 0 ∧ -(0 : ℝ) - 2 * (0 : ℝ) - (1 : ℝ) < 0 ∧ -(0 : ℝ) < 0)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬((1 : ℝ) < 0)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬((0 : ℝ) + (0 : ℝ) - (1 : ℝ) < 0 ∧ (0 : ℝ) - (0 : ℝ) - (1 : ℝ) < 0 ∧ (0 : ℝ) < 0)
    norm_num

lemma w6 : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ ({0, 1, 5} : Finset (Fin 6)) := by
  apply pt _ ![0, 0, -1]
  · refine iff_of_true ?_ (by decide)
    change ((0 : ℝ) + (-1 : ℝ) - (0 : ℝ) < 0)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change ((-1 : ℝ) - (0 : ℝ) - (0 : ℝ) < 0)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬((0 : ℝ) - 2 * (-1 : ℝ) - (0 : ℝ) < 0 ∧ -(0 : ℝ) - 2 * (-1 : ℝ) - (0 : ℝ) < 0)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬((0 : ℝ) - 2 * (-1 : ℝ) - (0 : ℝ) < 0 ∧ -(0 : ℝ) - 2 * (-1 : ℝ) - (0 : ℝ) < 0 ∧ -(-1 : ℝ) < 0)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬((0 : ℝ) < 0)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change ((0 : ℝ) + (-1 : ℝ) - (0 : ℝ) < 0 ∧ (-1 : ℝ) - (0 : ℝ) - (0 : ℝ) < 0 ∧ (-1 : ℝ) < 0)
    norm_num

lemma w7 : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ ({0, 2, 3} : Finset (Fin 6)) := by
  apply pt _ ![-1, 1, 1]
  · refine iff_of_true ?_ (by decide)
    change ((-1 : ℝ) + (1 : ℝ) - (1 : ℝ) < 0)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬((1 : ℝ) - (-1 : ℝ) - (1 : ℝ) < 0)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change ((-1 : ℝ) - 2 * (1 : ℝ) - (1 : ℝ) < 0 ∧ -(-1 : ℝ) - 2 * (1 : ℝ) - (1 : ℝ) < 0)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change ((-1 : ℝ) - 2 * (1 : ℝ) - (1 : ℝ) < 0 ∧ -(-1 : ℝ) - 2 * (1 : ℝ) - (1 : ℝ) < 0 ∧ -(1 : ℝ) < 0)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬((1 : ℝ) < 0)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬((-1 : ℝ) + (1 : ℝ) - (1 : ℝ) < 0 ∧ (1 : ℝ) - (-1 : ℝ) - (1 : ℝ) < 0 ∧ (1 : ℝ) < 0)
    norm_num

lemma w8 : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ ({1, 2, 3} : Finset (Fin 6)) := by
  apply pt _ ![1, 1, 1]
  · refine iff_of_false ?_ (by decide)
    change ¬((1 : ℝ) + (1 : ℝ) - (1 : ℝ) < 0)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change ((1 : ℝ) - (1 : ℝ) - (1 : ℝ) < 0)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change ((1 : ℝ) - 2 * (1 : ℝ) - (1 : ℝ) < 0 ∧ -(1 : ℝ) - 2 * (1 : ℝ) - (1 : ℝ) < 0)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change ((1 : ℝ) - 2 * (1 : ℝ) - (1 : ℝ) < 0 ∧ -(1 : ℝ) - 2 * (1 : ℝ) - (1 : ℝ) < 0 ∧ -(1 : ℝ) < 0)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬((1 : ℝ) < 0)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬((1 : ℝ) + (1 : ℝ) - (1 : ℝ) < 0 ∧ (1 : ℝ) - (1 : ℝ) - (1 : ℝ) < 0 ∧ (1 : ℝ) < 0)
    norm_num

lemma w9 : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ ({2, 3, 4} : Finset (Fin 6)) := by
  apply pt _ ![0, -1, 1]
  · refine iff_of_false ?_ (by decide)
    change ¬((0 : ℝ) + (1 : ℝ) - (-1 : ℝ) < 0)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬((1 : ℝ) - (0 : ℝ) - (-1 : ℝ) < 0)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change ((0 : ℝ) - 2 * (1 : ℝ) - (-1 : ℝ) < 0 ∧ -(0 : ℝ) - 2 * (1 : ℝ) - (-1 : ℝ) < 0)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change ((0 : ℝ) - 2 * (1 : ℝ) - (-1 : ℝ) < 0 ∧ -(0 : ℝ) - 2 * (1 : ℝ) - (-1 : ℝ) < 0 ∧ -(1 : ℝ) < 0)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change ((-1 : ℝ) < 0)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬((0 : ℝ) + (1 : ℝ) - (-1 : ℝ) < 0 ∧ (1 : ℝ) - (0 : ℝ) - (-1 : ℝ) < 0 ∧ (1 : ℝ) < 0)
    norm_num

lemma w10 : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ ({0, 4} : Finset (Fin 6)) := by
  apply pt _ ![-2, -1, 0]
  · refine iff_of_true ?_ (by decide)
    change ((-2 : ℝ) + (0 : ℝ) - (-1 : ℝ) < 0)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬((0 : ℝ) - (-2 : ℝ) - (-1 : ℝ) < 0)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬((-2 : ℝ) - 2 * (0 : ℝ) - (-1 : ℝ) < 0 ∧ -(-2 : ℝ) - 2 * (0 : ℝ) - (-1 : ℝ) < 0)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬((-2 : ℝ) - 2 * (0 : ℝ) - (-1 : ℝ) < 0 ∧ -(-2 : ℝ) - 2 * (0 : ℝ) - (-1 : ℝ) < 0 ∧ -(0 : ℝ) < 0)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change ((-1 : ℝ) < 0)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬((-2 : ℝ) + (0 : ℝ) - (-1 : ℝ) < 0 ∧ (0 : ℝ) - (-2 : ℝ) - (-1 : ℝ) < 0 ∧ (0 : ℝ) < 0)
    norm_num

lemma w11 : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ ({1, 4} : Finset (Fin 6)) := by
  apply pt _ ![1, -1, -1]
  · refine iff_of_false ?_ (by decide)
    change ¬((1 : ℝ) + (-1 : ℝ) - (-1 : ℝ) < 0)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change ((-1 : ℝ) - (1 : ℝ) - (-1 : ℝ) < 0)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬((1 : ℝ) - 2 * (-1 : ℝ) - (-1 : ℝ) < 0 ∧ -(1 : ℝ) - 2 * (-1 : ℝ) - (-1 : ℝ) < 0)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬((1 : ℝ) - 2 * (-1 : ℝ) - (-1 : ℝ) < 0 ∧ -(1 : ℝ) - 2 * (-1 : ℝ) - (-1 : ℝ) < 0 ∧ -(-1 : ℝ) < 0)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change ((-1 : ℝ) < 0)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬((1 : ℝ) + (-1 : ℝ) - (-1 : ℝ) < 0 ∧ (-1 : ℝ) - (1 : ℝ) - (-1 : ℝ) < 0 ∧ (-1 : ℝ) < 0)
    norm_num

lemma w12 : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ ({2, 3} : Finset (Fin 6)) := by
  apply pt _ ![0, 0, 1]
  · refine iff_of_false ?_ (by decide)
    change ¬((0 : ℝ) + (1 : ℝ) - (0 : ℝ) < 0)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬((1 : ℝ) - (0 : ℝ) - (0 : ℝ) < 0)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change ((0 : ℝ) - 2 * (1 : ℝ) - (0 : ℝ) < 0 ∧ -(0 : ℝ) - 2 * (1 : ℝ) - (0 : ℝ) < 0)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change ((0 : ℝ) - 2 * (1 : ℝ) - (0 : ℝ) < 0 ∧ -(0 : ℝ) - 2 * (1 : ℝ) - (0 : ℝ) < 0 ∧ -(1 : ℝ) < 0)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬((0 : ℝ) < 0)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬((0 : ℝ) + (1 : ℝ) - (0 : ℝ) < 0 ∧ (1 : ℝ) - (0 : ℝ) - (0 : ℝ) < 0 ∧ (1 : ℝ) < 0)
    norm_num

lemma w13 : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ ({0} : Finset (Fin 6)) := by
  apply pt _ ![-1, 0, 0]
  · refine iff_of_true ?_ (by decide)
    change ((-1 : ℝ) + (0 : ℝ) - (0 : ℝ) < 0)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬((0 : ℝ) - (-1 : ℝ) - (0 : ℝ) < 0)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬((-1 : ℝ) - 2 * (0 : ℝ) - (0 : ℝ) < 0 ∧ -(-1 : ℝ) - 2 * (0 : ℝ) - (0 : ℝ) < 0)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬((-1 : ℝ) - 2 * (0 : ℝ) - (0 : ℝ) < 0 ∧ -(-1 : ℝ) - 2 * (0 : ℝ) - (0 : ℝ) < 0 ∧ -(0 : ℝ) < 0)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬((0 : ℝ) < 0)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬((-1 : ℝ) + (0 : ℝ) - (0 : ℝ) < 0 ∧ (0 : ℝ) - (-1 : ℝ) - (0 : ℝ) < 0 ∧ (0 : ℝ) < 0)
    norm_num

lemma w14 : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ ({1} : Finset (Fin 6)) := by
  apply pt _ ![1, 0, 0]
  · refine iff_of_false ?_ (by decide)
    change ¬((1 : ℝ) + (0 : ℝ) - (0 : ℝ) < 0)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change ((0 : ℝ) - (1 : ℝ) - (0 : ℝ) < 0)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬((1 : ℝ) - 2 * (0 : ℝ) - (0 : ℝ) < 0 ∧ -(1 : ℝ) - 2 * (0 : ℝ) - (0 : ℝ) < 0)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬((1 : ℝ) - 2 * (0 : ℝ) - (0 : ℝ) < 0 ∧ -(1 : ℝ) - 2 * (0 : ℝ) - (0 : ℝ) < 0 ∧ -(0 : ℝ) < 0)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬((0 : ℝ) < 0)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬((1 : ℝ) + (0 : ℝ) - (0 : ℝ) < 0 ∧ (0 : ℝ) - (1 : ℝ) - (0 : ℝ) < 0 ∧ (0 : ℝ) < 0)
    norm_num

lemma w15 : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ ({4} : Finset (Fin 6)) := by
  apply pt _ ![0, -1, 0]
  · refine iff_of_false ?_ (by decide)
    change ¬((0 : ℝ) + (0 : ℝ) - (-1 : ℝ) < 0)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬((0 : ℝ) - (0 : ℝ) - (-1 : ℝ) < 0)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬((0 : ℝ) - 2 * (0 : ℝ) - (-1 : ℝ) < 0 ∧ -(0 : ℝ) - 2 * (0 : ℝ) - (-1 : ℝ) < 0)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬((0 : ℝ) - 2 * (0 : ℝ) - (-1 : ℝ) < 0 ∧ -(0 : ℝ) - 2 * (0 : ℝ) - (-1 : ℝ) < 0 ∧ -(0 : ℝ) < 0)
    norm_num
  · refine iff_of_true ?_ (by decide)
    change ((-1 : ℝ) < 0)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬((0 : ℝ) + (0 : ℝ) - (-1 : ℝ) < 0 ∧ (0 : ℝ) - (0 : ℝ) - (-1 : ℝ) < 0 ∧ (0 : ℝ) < 0)
    norm_num

lemma w16 : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ (∅ : Finset (Fin 6)) := by
  apply pt _ ![0, 0, 0]
  · refine iff_of_false ?_ (by decide)
    change ¬((0 : ℝ) + (0 : ℝ) - (0 : ℝ) < 0)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬((0 : ℝ) - (0 : ℝ) - (0 : ℝ) < 0)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬((0 : ℝ) - 2 * (0 : ℝ) - (0 : ℝ) < 0 ∧ -(0 : ℝ) - 2 * (0 : ℝ) - (0 : ℝ) < 0)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬((0 : ℝ) - 2 * (0 : ℝ) - (0 : ℝ) < 0 ∧ -(0 : ℝ) - 2 * (0 : ℝ) - (0 : ℝ) < 0 ∧ -(0 : ℝ) < 0)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬((0 : ℝ) < 0)
    norm_num
  · refine iff_of_false ?_ (by decide)
    change ¬((0 : ℝ) + (0 : ℝ) - (0 : ℝ) < 0 ∧ (0 : ℝ) - (0 : ℝ) - (0 : ℝ) < 0 ∧ (0 : ℝ) < 0)
    norm_num

lemma word_real (σ : Finset (Fin 6)) (h : σ ∈ codeF) : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ σ := by
  simp only [codeF, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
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

end NeuralQuadThree

theorem OMA.solution : type_of% @OMA.S_neural_code_six_neurons_quadruples_3.main :=
  ⟨3, NeuralQuadThree.U, ⟨NeuralQuadThree.U_open, fun σ =>
    ⟨fun h => NeuralQuadThree.word_real σ h, fun ⟨p, hp⟩ => NeuralQuadThree.word_mem σ p hp⟩⟩,
    NeuralQuadThree.U_convex⟩
