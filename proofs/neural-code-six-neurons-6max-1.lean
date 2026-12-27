import OMAStatements.S_neural_code_six_neurons_6max_1

namespace NeuralCode6Max1

abbrev R3 := EuclideanSpace ℝ (Fin 3)

private lemma isOpen_lin3 (a0 a1 a2 c : ℝ) :
    IsOpen {p : R3 | c < a0 * p 0 + a1 * p 1 + a2 * p 2} := by
  have h0 : Continuous fun p : R3 => p 0 := PiLp.continuous_apply 2 (fun _ => ℝ) 0
  have h1 : Continuous fun p : R3 => p 1 := PiLp.continuous_apply 2 (fun _ => ℝ) 1
  have h2 : Continuous fun p : R3 => p 2 := PiLp.continuous_apply 2 (fun _ => ℝ) 2
  exact isOpen_lt continuous_const
    (((continuous_const.mul h0).add (continuous_const.mul h1)).add (continuous_const.mul h2))

private lemma convex_lin3 (a0 a1 a2 c : ℝ) :
    Convex ℝ {p : R3 | c < a0 * p 0 + a1 * p 1 + a2 * p 2} := by
  intro x hx y hy s t hs ht hst
  simp only [Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  by_cases hs0 : s = 0
  · subst hs0; have ht1 : t = 1 := by linarith
    subst ht1; simpa using hy
  · have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
    have h1 : s * c < s * (a0 * x 0 + a1 * x 1 + a2 * x 2) := mul_lt_mul_of_pos_left hx hspos
    have h2 : t * c ≤ t * (a0 * y 0 + a1 * y 1 + a2 * y 2) :=
      mul_le_mul_of_nonneg_left (le_of_lt hy) ht
    have h3 : (s + t) * c = c := by rw [hst, one_mul]
    linarith

private def U : Fin 6 → Set R3
  | ⟨0, _⟩ => {p | 0 < (-1) * p 0 + 0 * p 1 + 0 * p 2}
  | ⟨1, _⟩ => {p | 0 < 0 * p 0 + (-1) * p 1 + 0 * p 2}
  | ⟨2, _⟩ => {p | 0 < 1 * p 0 + 1 * p 1 + 0 * p 2} ∩
              {p | 0 < 0 * p 0 + 0 * p 1 + (-1) * p 2}
  | ⟨3, _⟩ => {p | 0 < 1 * p 0 + 1 * p 1 + 0 * p 2} ∩
              {p | 0 < 0 * p 0 + 0 * p 1 + 1 * p 2}
  | ⟨4, _⟩ => {p | 0 < 1 * p 0 + 1 * p 1 + 0 * p 2} ∩
              {p | 0 < 0 * p 0 + 0 * p 1 + 1 * p 2} ∩
              {p | 0 < 0 * p 0 + 1 * p 1 + 0 * p 2}
  | ⟨5, _⟩ => {p | 0 < 1 * p 0 + 1 * p 1 + 0 * p 2} ∩
              {p | 0 < 0 * p 0 + 0 * p 1 + 1 * p 2} ∩
              {p | 0 < 1 * p 0 + 0 * p 1 + 0 * p 2}

private lemma U_open (i : Fin 6) : IsOpen (U i) := by
  fin_cases i
  · exact isOpen_lin3 _ _ _ _
  · exact isOpen_lin3 _ _ _ _
  · exact (isOpen_lin3 _ _ _ _).inter (isOpen_lin3 _ _ _ _)
  · exact (isOpen_lin3 _ _ _ _).inter (isOpen_lin3 _ _ _ _)
  · exact ((isOpen_lin3 _ _ _ _).inter (isOpen_lin3 _ _ _ _)).inter (isOpen_lin3 _ _ _ _)
  · exact ((isOpen_lin3 _ _ _ _).inter (isOpen_lin3 _ _ _ _)).inter (isOpen_lin3 _ _ _ _)

private lemma U_convex (i : Fin 6) : Convex ℝ (U i) := by
  fin_cases i
  · exact convex_lin3 _ _ _ _
  · exact convex_lin3 _ _ _ _
  · exact (convex_lin3 _ _ _ _).inter (convex_lin3 _ _ _ _)
  · exact (convex_lin3 _ _ _ _).inter (convex_lin3 _ _ _ _)
  · exact ((convex_lin3 _ _ _ _).inter (convex_lin3 _ _ _ _)).inter (convex_lin3 _ _ _ _)
  · exact ((convex_lin3 _ _ _ _).inter (convex_lin3 _ _ _ _)).inter (convex_lin3 _ _ _ _)

private def pt (x y z : ℝ) : R3 := WithLp.toLp 2 ![x, y, z]

private lemma mem_U0 (p : R3) : p ∈ U 0 ↔ p 0 < 0 := by
  simp only [U, Set.mem_setOf_eq]; constructor <;> intro h <;> linarith

private lemma mem_U1 (p : R3) : p ∈ U 1 ↔ p 1 < 0 := by
  simp only [U, Set.mem_setOf_eq]; constructor <;> intro h <;> linarith

private lemma mem_U2 (p : R3) : p ∈ U 2 ↔ 0 < p 0 + p 1 ∧ p 2 < 0 := by
  simp only [U, Set.mem_inter_iff, Set.mem_setOf_eq]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma mem_U3 (p : R3) : p ∈ U 3 ↔ 0 < p 0 + p 1 ∧ 0 < p 2 := by
  simp only [U, Set.mem_inter_iff, Set.mem_setOf_eq]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma mem_U4 (p : R3) : p ∈ U 4 ↔ 0 < p 0 + p 1 ∧ 0 < p 2 ∧ 0 < p 1 := by
  simp only [U, Set.mem_inter_iff, Set.mem_setOf_eq]
  constructor
  · intro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by linarith, by linarith, by linarith⟩
  · intro ⟨h1, h2, h3⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

private lemma mem_U5 (p : R3) : p ∈ U 5 ↔ 0 < p 0 + p 1 ∧ 0 < p 2 ∧ 0 < p 0 := by
  simp only [U, Set.mem_inter_iff, Set.mem_setOf_eq]
  constructor
  · intro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by linarith, by linarith, by linarith⟩
  · intro ⟨h1, h2, h3⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

private lemma witness_check (σ : Finset (Fin 6)) (x y z : ℝ)
    (h0 : x < 0 ↔ (0 : Fin 6) ∈ σ)
    (h1 : y < 0 ↔ (1 : Fin 6) ∈ σ)
    (h2 : (0 < x + y ∧ z < 0) ↔ (2 : Fin 6) ∈ σ)
    (h3 : (0 < x + y ∧ 0 < z) ↔ (3 : Fin 6) ∈ σ)
    (h4 : (0 < x + y ∧ 0 < z ∧ 0 < y) ↔ (4 : Fin 6) ∈ σ)
    (h5 : (0 < x + y ∧ 0 < z ∧ 0 < x) ↔ (5 : Fin 6) ∈ σ) :
    ∃ p : R3, ∀ i : Fin 6, p ∈ U i ↔ i ∈ σ := by
  refine ⟨pt x y z, fun i => ?_⟩
  fin_cases i
  · change pt x y z ∈ U 0 ↔ (0 : Fin 6) ∈ σ; rw [mem_U0]; simpa [pt] using h0
  · change pt x y z ∈ U 1 ↔ (1 : Fin 6) ∈ σ; rw [mem_U1]; simpa [pt] using h1
  · change pt x y z ∈ U 2 ↔ (2 : Fin 6) ∈ σ; rw [mem_U2]; simpa [pt] using h2
  · change pt x y z ∈ U 3 ↔ (3 : Fin 6) ∈ σ; rw [mem_U3]; simpa [pt] using h3
  · change pt x y z ∈ U 4 ↔ (4 : Fin 6) ∈ σ; rw [mem_U4]; simpa [pt] using h4
  · change pt x y z ∈ U 5 ↔ (5 : Fin 6) ∈ σ; rw [mem_U5]; simpa [pt] using h5

private lemma forward (σ : Finset (Fin 6))
    (hσ : σ ∈ OMA.S_neural_code_six_neurons_6max_1.code) :
    ∃ p : R3, ∀ i : Fin 6, p ∈ U i ↔ i ∈ σ := by
  simp only [OMA.S_neural_code_six_neurons_6max_1.code, Finset.mem_coe,
    Finset.mem_insert, Finset.mem_singleton] at hσ
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact witness_check _ (-1) 2 1 (by simp <;> norm_num) (by simp <;> norm_num)
      (by simp <;> norm_num) (by simp <;> norm_num) (by simp <;> norm_num) (by simp <;> norm_num)
  · exact witness_check _ 2 (-1) 1 (by simp <;> norm_num) (by simp <;> norm_num)
      (by simp <;> norm_num) (by simp <;> norm_num) (by simp <;> norm_num) (by simp <;> norm_num)
  · exact witness_check _ 1 1 1 (by simp <;> norm_num) (by simp <;> norm_num)
      (by simp <;> norm_num) (by simp <;> norm_num) (by simp <;> norm_num) (by simp <;> norm_num)
  · exact witness_check _ (-1) (-1) 0 (by simp <;> norm_num) (by simp <;> norm_num)
      (by simp <;> norm_num) (by simp <;> norm_num) (by simp <;> norm_num) (by simp <;> norm_num)
  · exact witness_check _ (-1) 2 (-1) (by simp <;> norm_num) (by simp <;> norm_num)
      (by simp <;> norm_num) (by simp <;> norm_num) (by simp <;> norm_num) (by simp <;> norm_num)
  · exact witness_check _ 2 (-1) (-1) (by simp <;> norm_num) (by simp <;> norm_num)
      (by simp <;> norm_num) (by simp <;> norm_num) (by simp <;> norm_num) (by simp <;> norm_num)
  · exact witness_check _ 0 1 1 (by simp <;> norm_num) (by simp <;> norm_num)
      (by simp <;> norm_num) (by simp <;> norm_num) (by simp <;> norm_num) (by simp <;> norm_num)
  · exact witness_check _ 1 0 1 (by simp <;> norm_num) (by simp <;> norm_num)
      (by simp <;> norm_num) (by simp <;> norm_num) (by simp <;> norm_num) (by simp <;> norm_num)
  · exact witness_check _ (-1) 0 0 (by simp <;> norm_num) (by simp <;> norm_num)
      (by simp <;> norm_num) (by simp <;> norm_num) (by simp <;> norm_num) (by simp <;> norm_num)
  · exact witness_check _ 0 (-1) 0 (by simp <;> norm_num) (by simp <;> norm_num)
      (by simp <;> norm_num) (by simp <;> norm_num) (by simp <;> norm_num) (by simp <;> norm_num)
  · exact witness_check _ 0 1 (-1) (by simp <;> norm_num) (by simp <;> norm_num)
      (by simp <;> norm_num) (by simp <;> norm_num) (by simp <;> norm_num) (by simp <;> norm_num)
  · exact witness_check _ 0 0 0 (by simp <;> norm_num) (by simp <;> norm_num)
      (by simp <;> norm_num) (by simp <;> norm_num) (by simp <;> norm_num) (by simp <;> norm_num)

private lemma eq_finset_of_mem (σ τ : Finset (Fin 6))
    (h0 : (0 : Fin 6) ∈ σ ↔ (0 : Fin 6) ∈ τ)
    (h1 : (1 : Fin 6) ∈ σ ↔ (1 : Fin 6) ∈ τ)
    (h2 : (2 : Fin 6) ∈ σ ↔ (2 : Fin 6) ∈ τ)
    (h3 : (3 : Fin 6) ∈ σ ↔ (3 : Fin 6) ∈ τ)
    (h4 : (4 : Fin 6) ∈ σ ↔ (4 : Fin 6) ∈ τ)
    (h5 : (5 : Fin 6) ∈ σ ↔ (5 : Fin 6) ∈ τ) : σ = τ := by
  ext i; fin_cases i <;> assumption

private lemma backward (σ : Finset (Fin 6))
    (h : ∃ p : R3, ∀ i : Fin 6, p ∈ U i ↔ i ∈ σ) :
    σ ∈ OMA.S_neural_code_six_neurons_6max_1.code := by
  rcases h with ⟨p, hp⟩
  have h0 : p 0 < 0 ↔ (0 : Fin 6) ∈ σ := by rw [← mem_U0]; exact hp 0
  have h1 : p 1 < 0 ↔ (1 : Fin 6) ∈ σ := by rw [← mem_U1]; exact hp 1
  have h2 : 0 < p 0 + p 1 ∧ p 2 < 0 ↔ (2 : Fin 6) ∈ σ := by rw [← mem_U2]; exact hp 2
  have h3 : 0 < p 0 + p 1 ∧ 0 < p 2 ↔ (3 : Fin 6) ∈ σ := by rw [← mem_U3]; exact hp 3
  have h4 : 0 < p 0 + p 1 ∧ 0 < p 2 ∧ 0 < p 1 ↔ (4 : Fin 6) ∈ σ := by rw [← mem_U4]; exact hp 4
  have h5 : 0 < p 0 + p 1 ∧ 0 < p 2 ∧ 0 < p 0 ↔ (5 : Fin 6) ∈ σ := by rw [← mem_U5]; exact hp 5
  have h_mem : ∀ τ : Finset (Fin 6), σ = τ →
      τ ∈ ({ {0, 3, 4}, {1, 3, 5}, {3, 4, 5}, {0, 1}, {0, 2}, {1, 2}, {3, 4}, {3, 5}, {0}, {1}, {2}, ∅ } :
        Finset (Finset (Fin 6))) →
      σ ∈ OMA.S_neural_code_six_neurons_6max_1.code := by
    intro τ hEq hτ; subst hEq; exact hτ
  by_cases c3 : (3 : Fin 6) ∈ σ
  · rcases h3.mpr c3 with ⟨hxy, hz⟩
    have nc2 : (2 : Fin 6) ∉ σ := fun c2 => by rcases h2.mpr c2 with ⟨_, h⟩; linarith
    by_cases c0 : (0 : Fin 6) ∈ σ
    · have hx : p 0 < 0 := h0.mpr c0
      have nc1 : (1 : Fin 6) ∉ σ := fun c1 => by have := h1.mpr c1; linarith
      have c4 : (4 : Fin 6) ∈ σ := h4.mp ⟨hxy, hz, by linarith⟩
      have nc5 : (5 : Fin 6) ∉ σ := fun c5 => by rcases h5.mpr c5 with ⟨_, _, h⟩; linarith
      exact h_mem {0, 3, 4} (eq_finset_of_mem _ _ (by simp [c0]) (by simp [nc1])
        (by simp [nc2]) (by simp [c3]) (by simp [c4]) (by simp [nc5])) (by decide)
    · by_cases c1 : (1 : Fin 6) ∈ σ
      · have hy : p 1 < 0 := h1.mpr c1
        have nc4 : (4 : Fin 6) ∉ σ := fun c4 => by rcases h4.mpr c4 with ⟨_, _, h⟩; linarith
        have c5 : (5 : Fin 6) ∈ σ := h5.mp ⟨hxy, hz, by linarith⟩
        exact h_mem {1, 3, 5} (eq_finset_of_mem _ _ (by simp [c0]) (by simp [c1])
          (by simp [nc2]) (by simp [c3]) (by simp [nc4]) (by simp [c5])) (by decide)
      · by_cases c4 : (4 : Fin 6) ∈ σ
        · by_cases c5 : (5 : Fin 6) ∈ σ
          · exact h_mem {3, 4, 5} (eq_finset_of_mem _ _ (by simp [c0]) (by simp [c1])
              (by simp [nc2]) (by simp [c3]) (by simp [c4]) (by simp [c5])) (by decide)
          · exact h_mem {3, 4} (eq_finset_of_mem _ _ (by simp [c0]) (by simp [c1])
              (by simp [nc2]) (by simp [c3]) (by simp [c4]) (by simp [c5])) (by decide)
        · have hy : ¬ (0 < p 1) := fun hy => c4 (h4.mp ⟨hxy, hz, hy⟩)
          have c5 : (5 : Fin 6) ∈ σ := h5.mp ⟨hxy, hz, by linarith⟩
          exact h_mem {3, 5} (eq_finset_of_mem _ _ (by simp [c0]) (by simp [c1])
            (by simp [nc2]) (by simp [c3]) (by simp [c4]) (by simp [c5])) (by decide)
  · have nc4 : (4 : Fin 6) ∉ σ := fun c4 => by
      rcases h4.mpr c4 with ⟨a, b, _⟩; exact c3 (h3.mp ⟨a, b⟩)
    have nc5 : (5 : Fin 6) ∉ σ := fun c5 => by
      rcases h5.mpr c5 with ⟨a, b, _⟩; exact c3 (h3.mp ⟨a, b⟩)
    by_cases c2 : (2 : Fin 6) ∈ σ
    · rcases h2.mpr c2 with ⟨hxy, _⟩
      by_cases c0 : (0 : Fin 6) ∈ σ
      · have hx : p 0 < 0 := h0.mpr c0
        have nc1 : (1 : Fin 6) ∉ σ := fun c1 => by have := h1.mpr c1; linarith
        exact h_mem {0, 2} (eq_finset_of_mem _ _ (by simp [c0]) (by simp [nc1])
          (by simp [c2]) (by simp [c3]) (by simp [nc4]) (by simp [nc5])) (by decide)
      · by_cases c1 : (1 : Fin 6) ∈ σ
        · exact h_mem {1, 2} (eq_finset_of_mem _ _ (by simp [c0]) (by simp [c1])
            (by simp [c2]) (by simp [c3]) (by simp [nc4]) (by simp [nc5])) (by decide)
        · exact h_mem {2} (eq_finset_of_mem _ _ (by simp [c0]) (by simp [c1])
            (by simp [c2]) (by simp [c3]) (by simp [nc4]) (by simp [nc5])) (by decide)
    · by_cases c0 : (0 : Fin 6) ∈ σ
      · by_cases c1 : (1 : Fin 6) ∈ σ
        · exact h_mem {0, 1} (eq_finset_of_mem _ _ (by simp [c0]) (by simp [c1])
            (by simp [c2]) (by simp [c3]) (by simp [nc4]) (by simp [nc5])) (by decide)
        · exact h_mem {0} (eq_finset_of_mem _ _ (by simp [c0]) (by simp [c1])
            (by simp [c2]) (by simp [c3]) (by simp [nc4]) (by simp [nc5])) (by decide)
      · by_cases c1 : (1 : Fin 6) ∈ σ
        · exact h_mem {1} (eq_finset_of_mem _ _ (by simp [c0]) (by simp [c1])
            (by simp [c2]) (by simp [c3]) (by simp [nc4]) (by simp [nc5])) (by decide)
        · exact h_mem ∅ (eq_finset_of_mem _ _ (by simp [c0]) (by simp [c1])
            (by simp [c2]) (by simp [c3]) (by simp [nc4]) (by simp [nc5])) (by decide)

end NeuralCode6Max1

theorem OMA.solution : type_of% @OMA.S_neural_code_six_neurons_6max_1.main :=
  ⟨3, NeuralCode6Max1.U,
    ⟨NeuralCode6Max1.U_open, fun σ =>
      ⟨NeuralCode6Max1.forward σ, NeuralCode6Max1.backward σ⟩⟩,
    NeuralCode6Max1.U_convex⟩
