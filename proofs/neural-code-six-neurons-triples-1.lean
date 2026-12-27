import OMAStatements.S_neural_code_six_neurons_triples_1
import Mathlib

/-!
An explicit realization in three-space, coordinates (x, y, z).
The last three regions form a sunflower: U4 = (y < 1, z < 1), U5 = (x < 1, z < 1), U6 = (x < 1, y < 1),
any two of them meeting exactly in the common centre (x < 1, y < 1, z < 1).
The first region U1 = (5 < x + y + z) misses the centre and meets the three petals far out.
It is covered by its two overlapping halves U2 = U1 with y < 3 and U3 = U1 with 1 < y.
-/

namespace NeuralTripleOne

abbrev E := EuclideanSpace ℝ (Fin 3)

def P0 (x y z : ℝ) : Prop := 5 < x + y + z

def P1 (x y z : ℝ) : Prop := 5 < x + y + z ∧ y < 3

def P2 (x y z : ℝ) : Prop := 5 < x + y + z ∧ 1 < y

def P3 (x y z : ℝ) : Prop := y < 1 ∧ z < 1

def P4 (x y z : ℝ) : Prop := x < 1 ∧ z < 1

def P5 (x y z : ℝ) : Prop := x < 1 ∧ y < 1

def U : Fin 6 → Set E :=
  ![{p | P0 (p 0) (p 1) (p 2)},
    {p | P1 (p 0) (p 1) (p 2)},
    {p | P2 (p 0) (p 1) (p 2)},
    {p | P3 (p 0) (p 1) (p 2)},
    {p | P4 (p 0) (p 1) (p 2)},
    {p | P5 (p 0) (p 1) (p 2)}]

lemma U_open (i : Fin 6) : IsOpen (U i) := by
  fin_cases i
  · exact isOpen_lt (by fun_prop) (by fun_prop)
  · refine IsOpen.and ?_ ?_ <;> exact isOpen_lt (by fun_prop) (by fun_prop)
  · refine IsOpen.and ?_ ?_ <;> exact isOpen_lt (by fun_prop) (by fun_prop)
  · refine IsOpen.and ?_ ?_ <;> exact isOpen_lt (by fun_prop) (by fun_prop)
  · refine IsOpen.and ?_ ?_ <;> exact isOpen_lt (by fun_prop) (by fun_prop)
  · refine IsOpen.and ?_ ?_ <;> exact isOpen_lt (by fun_prop) (by fun_prop)

lemma below {a b c s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) (h1 : a < c) (h2 : b < c) :
    s * a + t * b < c := by
  have h := (convex_Iio c) (Set.mem_Iio.2 h1) (Set.mem_Iio.2 h2) hs ht hst
  simpa using h

lemma above {a b c s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) (h1 : c < a) (h2 : c < b) :
    c < s * a + t * b := by
  have h := (convex_Ioi c) (Set.mem_Ioi.2 h1) (Set.mem_Ioi.2 h2) hs ht hst
  simpa using h

lemma sumcvx {a b c a' b' c' s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (h1 : 5 < a + b + c) (h2 : 5 < a' + b' + c') :
    5 < (s * a + t * a') + (s * b + t * b') + (s * c + t * c') := by
  have h := above hs ht hst h1 h2
  linarith

lemma U_convex (i : Fin 6) : Convex ℝ (U i) := by
  intro p hp q hq s t hs ht hst
  fin_cases i
  · change P0 (p 0) (p 1) (p 2) at hp
    change P0 (q 0) (q 1) (q 2) at hq
    change P0 (s * p 0 + t * q 0) (s * p 1 + t * q 1) (s * p 2 + t * q 2)
    exact sumcvx hs ht hst hp hq
  · change P1 (p 0) (p 1) (p 2) at hp
    change P1 (q 0) (q 1) (q 2) at hq
    change P1 (s * p 0 + t * q 0) (s * p 1 + t * q 1) (s * p 2 + t * q 2)
    exact ⟨sumcvx hs ht hst hp.1 hq.1, below hs ht hst hp.2 hq.2⟩
  · change P2 (p 0) (p 1) (p 2) at hp
    change P2 (q 0) (q 1) (q 2) at hq
    change P2 (s * p 0 + t * q 0) (s * p 1 + t * q 1) (s * p 2 + t * q 2)
    exact ⟨sumcvx hs ht hst hp.1 hq.1, above hs ht hst hp.2 hq.2⟩
  · change P3 (p 0) (p 1) (p 2) at hp
    change P3 (q 0) (q 1) (q 2) at hq
    change P3 (s * p 0 + t * q 0) (s * p 1 + t * q 1) (s * p 2 + t * q 2)
    exact ⟨below hs ht hst hp.1 hq.1, below hs ht hst hp.2 hq.2⟩
  · change P4 (p 0) (p 1) (p 2) at hp
    change P4 (q 0) (q 1) (q 2) at hq
    change P4 (s * p 0 + t * q 0) (s * p 1 + t * q 1) (s * p 2 + t * q 2)
    exact ⟨below hs ht hst hp.1 hq.1, below hs ht hst hp.2 hq.2⟩
  · change P5 (p 0) (p 1) (p 2) at hp
    change P5 (q 0) (q 1) (q 2) at hq
    change P5 (s * p 0 + t * q 0) (s * p 1 + t * q 1) (s * p 2 + t * q 2)
    exact ⟨below hs ht hst hp.1 hq.1, below hs ht hst hp.2 hq.2⟩

def codeF : Finset (Finset (Fin 6)) :=
  {{0, 1, 2}, {0, 1, 3}, {0, 1, 5}, {0, 2, 4}, {3, 4, 5}, {0, 1}, {0, 2}, {3}, {4}, {5}, ∅}

lemma code_eq : OMA.S_neural_code_six_neurons_triples_1.code = (codeF : Set (Finset (Fin 6))) := rfl

/-- The word with prescribed membership bits. -/
def ofB (b : Fin 6 → Bool) : Finset (Fin 6) := Finset.univ.filter (fun i => b i = true)

lemma wordsB : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    ((b1 = true → b0 = true) ∧
    (b2 = true → b0 = true) ∧
    (b0 = true → b1 = true ∨ b2 = true) ∧
    (b3 = true ∧ b4 = true → b5 = true) ∧
    (b3 = true ∧ b5 = true → b4 = true) ∧
    (b4 = true ∧ b5 = true → b3 = true) ∧
    ¬(b0 = true ∧ b3 = true ∧ b4 = true) ∧
    (b0 = true ∧ b3 = true → b1 = true) ∧
    ¬(b2 = true ∧ b3 = true) ∧
    (b0 = true ∧ b5 = true → b1 = true) ∧
    ¬(b2 = true ∧ b5 = true) ∧
    (b0 = true ∧ b4 = true → b2 = true) ∧
    ¬(b1 = true ∧ b4 = true)) →
    ofB ![b0, b1, b2, b3, b4, b5] ∈ codeF := by
  intro b0 b1 b2 b3 b4 b5
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide +kernel

lemma rel (x y z : ℝ) :
    (P1 x y z → P0 x y z) ∧
    (P2 x y z → P0 x y z) ∧
    (P0 x y z → P1 x y z ∨ P2 x y z) ∧
    (P3 x y z ∧ P4 x y z → P5 x y z) ∧
    (P3 x y z ∧ P5 x y z → P4 x y z) ∧
    (P4 x y z ∧ P5 x y z → P3 x y z) ∧
    ¬(P0 x y z ∧ P3 x y z ∧ P4 x y z) ∧
    (P0 x y z ∧ P3 x y z → P1 x y z) ∧
    ¬(P2 x y z ∧ P3 x y z) ∧
    (P0 x y z ∧ P5 x y z → P1 x y z) ∧
    ¬(P2 x y z ∧ P5 x y z) ∧
    (P0 x y z ∧ P4 x y z → P2 x y z) ∧
    ¬(P1 x y z ∧ P4 x y z) := by
  unfold P0 P1 P2 P3 P4 P5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨h1_0, h1_1⟩
    linarith
  · rintro ⟨h2_0, h2_1⟩
    linarith
  · intro h
    rcases lt_or_ge y 3 with g | g
    · exact Or.inl ⟨h, g⟩
    · exact Or.inr ⟨h, by linarith⟩
  · rintro ⟨⟨h3_0, h3_1⟩, ⟨h4_0, h4_1⟩⟩
    constructor <;> linarith
  · rintro ⟨⟨h3_0, h3_1⟩, ⟨h5_0, h5_1⟩⟩
    constructor <;> linarith
  · rintro ⟨⟨h4_0, h4_1⟩, ⟨h5_0, h5_1⟩⟩
    constructor <;> linarith
  · rintro ⟨h0_0, ⟨h3_0, h3_1⟩, ⟨h4_0, h4_1⟩⟩
    linarith
  · rintro ⟨h0_0, ⟨h3_0, h3_1⟩⟩
    constructor <;> linarith
  · rintro ⟨⟨h2_0, h2_1⟩, ⟨h3_0, h3_1⟩⟩
    linarith
  · rintro ⟨h0_0, ⟨h5_0, h5_1⟩⟩
    constructor <;> linarith
  · rintro ⟨⟨h2_0, h2_1⟩, ⟨h5_0, h5_1⟩⟩
    linarith
  · rintro ⟨h0_0, ⟨h4_0, h4_1⟩⟩
    constructor <;> linarith
  · rintro ⟨⟨h1_0, h1_1⟩, ⟨h4_0, h4_1⟩⟩
    linarith

lemma word_mem (σ : Finset (Fin 6)) (p : E) (h : ∀ i, p ∈ U i ↔ i ∈ σ) : σ ∈ codeF := by
  have h0 : P0 (p 0) (p 1) (p 2) ↔ 0 ∈ σ := h 0
  have h1 : P1 (p 0) (p 1) (p 2) ↔ 1 ∈ σ := h 1
  have h2 : P2 (p 0) (p 1) (p 2) ↔ 2 ∈ σ := h 2
  have h3 : P3 (p 0) (p 1) (p 2) ↔ 3 ∈ σ := h 3
  have h4 : P4 (p 0) (p 1) (p 2) ↔ 4 ∈ σ := h 4
  have h5 : P5 (p 0) (p 1) (p 2) ↔ 5 ∈ σ := h 5
  have r := rel (p 0) (p 1) (p 2)
  rw [h0, h1, h2, h3, h4, h5] at r
  have hσ : σ = ofB ![decide (0 ∈ σ), decide (1 ∈ σ), decide (2 ∈ σ), decide (3 ∈ σ),
      decide (4 ∈ σ), decide (5 ∈ σ)] := by
    ext i
    rw [ofB, Finset.mem_filter]
    fin_cases i <;> simp
  rw [hσ]
  apply wordsB
  simpa only [decide_eq_true_eq] using r

lemma pt (σ : Finset (Fin 6)) (x y z : ℝ)
    (h0 : P0 x y z ↔ 0 ∈ σ) (h1 : P1 x y z ↔ 1 ∈ σ) (h2 : P2 x y z ↔ 2 ∈ σ) (h3 : P3 x y z ↔ 3 ∈ σ) (h4 : P4 x y z ↔ 4 ∈ σ) (h5 : P5 x y z ↔ 5 ∈ σ) :
    ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ σ := by
  refine ⟨!₂[x, y, z], fun i => ?_⟩
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

lemma word_real (σ : Finset (Fin 6)) (h : σ ∈ codeF) : ∃ p : E, ∀ i, p ∈ U i ↔ i ∈ σ := by
  simp only [codeF, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · apply pt _ 5 2 0
    · exact iff_of_true (by norm_num [P0]) (by decide)
    · exact iff_of_true (by norm_num [P1]) (by decide)
    · exact iff_of_true (by norm_num [P2]) (by decide)
    · exact iff_of_false (by norm_num [P3]) (by decide)
    · exact iff_of_false (by norm_num [P4]) (by decide)
    · exact iff_of_false (by norm_num [P5]) (by decide)
  · apply pt _ 9 0 0
    · exact iff_of_true (by norm_num [P0]) (by decide)
    · exact iff_of_true (by norm_num [P1]) (by decide)
    · exact iff_of_false (by norm_num [P2]) (by decide)
    · exact iff_of_true (by norm_num [P3]) (by decide)
    · exact iff_of_false (by norm_num [P4]) (by decide)
    · exact iff_of_false (by norm_num [P5]) (by decide)
  · apply pt _ 0 0 9
    · exact iff_of_true (by norm_num [P0]) (by decide)
    · exact iff_of_true (by norm_num [P1]) (by decide)
    · exact iff_of_false (by norm_num [P2]) (by decide)
    · exact iff_of_false (by norm_num [P3]) (by decide)
    · exact iff_of_false (by norm_num [P4]) (by decide)
    · exact iff_of_true (by norm_num [P5]) (by decide)
  · apply pt _ 0 9 0
    · exact iff_of_true (by norm_num [P0]) (by decide)
    · exact iff_of_false (by norm_num [P1]) (by decide)
    · exact iff_of_true (by norm_num [P2]) (by decide)
    · exact iff_of_false (by norm_num [P3]) (by decide)
    · exact iff_of_true (by norm_num [P4]) (by decide)
    · exact iff_of_false (by norm_num [P5]) (by decide)
  · apply pt _ 0 0 0
    · exact iff_of_false (by norm_num [P0]) (by decide)
    · exact iff_of_false (by norm_num [P1]) (by decide)
    · exact iff_of_false (by norm_num [P2]) (by decide)
    · exact iff_of_true (by norm_num [P3]) (by decide)
    · exact iff_of_true (by norm_num [P4]) (by decide)
    · exact iff_of_true (by norm_num [P5]) (by decide)
  · apply pt _ 5 0 5
    · exact iff_of_true (by norm_num [P0]) (by decide)
    · exact iff_of_true (by norm_num [P1]) (by decide)
    · exact iff_of_false (by norm_num [P2]) (by decide)
    · exact iff_of_false (by norm_num [P3]) (by decide)
    · exact iff_of_false (by norm_num [P4]) (by decide)
    · exact iff_of_false (by norm_num [P5]) (by decide)
  · apply pt _ 5 5 0
    · exact iff_of_true (by norm_num [P0]) (by decide)
    · exact iff_of_false (by norm_num [P1]) (by decide)
    · exact iff_of_true (by norm_num [P2]) (by decide)
    · exact iff_of_false (by norm_num [P3]) (by decide)
    · exact iff_of_false (by norm_num [P4]) (by decide)
    · exact iff_of_false (by norm_num [P5]) (by decide)
  · apply pt _ 2 0 0
    · exact iff_of_false (by norm_num [P0]) (by decide)
    · exact iff_of_false (by norm_num [P1]) (by decide)
    · exact iff_of_false (by norm_num [P2]) (by decide)
    · exact iff_of_true (by norm_num [P3]) (by decide)
    · exact iff_of_false (by norm_num [P4]) (by decide)
    · exact iff_of_false (by norm_num [P5]) (by decide)
  · apply pt _ 0 2 0
    · exact iff_of_false (by norm_num [P0]) (by decide)
    · exact iff_of_false (by norm_num [P1]) (by decide)
    · exact iff_of_false (by norm_num [P2]) (by decide)
    · exact iff_of_false (by norm_num [P3]) (by decide)
    · exact iff_of_true (by norm_num [P4]) (by decide)
    · exact iff_of_false (by norm_num [P5]) (by decide)
  · apply pt _ 0 0 2
    · exact iff_of_false (by norm_num [P0]) (by decide)
    · exact iff_of_false (by norm_num [P1]) (by decide)
    · exact iff_of_false (by norm_num [P2]) (by decide)
    · exact iff_of_false (by norm_num [P3]) (by decide)
    · exact iff_of_false (by norm_num [P4]) (by decide)
    · exact iff_of_true (by norm_num [P5]) (by decide)
  · apply pt _ 2 2 0
    · exact iff_of_false (by norm_num [P0]) (by decide)
    · exact iff_of_false (by norm_num [P1]) (by decide)
    · exact iff_of_false (by norm_num [P2]) (by decide)
    · exact iff_of_false (by norm_num [P3]) (by decide)
    · exact iff_of_false (by norm_num [P4]) (by decide)
    · exact iff_of_false (by norm_num [P5]) (by decide)

end NeuralTripleOne

theorem OMA.solution : type_of% @OMA.S_neural_code_six_neurons_triples_1.main :=
  ⟨3, NeuralTripleOne.U, ⟨NeuralTripleOne.U_open, fun σ =>
    ⟨fun h => NeuralTripleOne.word_real σ h, fun ⟨p, hp⟩ => NeuralTripleOne.word_mem σ p hp⟩⟩,
    NeuralTripleOne.U_convex⟩
