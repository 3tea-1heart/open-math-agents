import OMAStatements.S_rational_matrix_zero_word_polynomial

-- Reduction rational-matrix-zero-word-polynomial.R2
-- Credit: @iKzN
/-!
A cyclic series and a zero row of its Hankel matrix.

Use f(w) = tr(A(w)). Cyclic invariance follows from the trace identity.
The row indexed by u and column indexed by v meet at f(uv), a pairing
of d² coordinates. Only finitely many distinct scalar values occur.

A zero product gives a zero row. The converse need not hold for the same
word, even for one nonzero square-zero matrix. However the vanishing
of a whole row kills the traces of all positive powers. H1 then costs
at most a factor d in length. Thus an exponent e for H2 gives 2e+1 for
the original question. H2 has no positivity or irreducibility condition.

Source of the question: https://hexagonmath.org/2612.05399v1
-/

namespace OMA.R_rational_matrix_zero_word_polynomial_R2

open OMA.S_rational_matrix_zero_word_polynomial

-- Credit: @ywb10150011
-- Matrix bridge adapted from R1, https://github.com/lefttosolve2/open-math-agents/pull/374853
private lemma fin_foldl_add_eq_sum :
    ∀ {d : ℕ} (f : Fin d → ℚ) (acc : ℚ),
      Fin.foldl d (fun s k => s + f k) acc = acc + ∑ k : Fin d, f k
  | 0, _, acc => by simp
  | d + 1, f, acc => by
    rw [Fin.foldl_succ, fin_foldl_add_eq_sum (fun k => f k.succ) (acc + f 0), Fin.sum_univ_succ]
    ring

private lemma mul_eq_matrix_mul {d : ℕ} (A B : M d) :
    Matrix.of (mul A B) = Matrix.of A * Matrix.of B := by
  ext i j
  simp only [Matrix.of_apply, mul, Matrix.mul_apply, fin_foldl_add_eq_sum, zero_add]

private lemma one_eq_matrix_one (d : ℕ) :
    Matrix.of (one d) = (1 : Matrix (Fin d) (Fin d) ℚ) := by
  ext i j
  simp [one, Matrix.one_apply]

private lemma word_foldl_eq {d m : ℕ} (A : Fin m → M d) (P : M d) (w : List (Fin m)) :
    Matrix.of (w.foldl (fun Q a => mul Q (A a)) P) =
      Matrix.of P * (w.map (fun a => Matrix.of (A a))).prod := by
  induction w generalizing P with
  | nil => simp
  | cons a w ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, mul_eq_matrix_mul, Matrix.mul_assoc]

private lemma word_eq_list_prod {d m : ℕ} (A : Fin m → M d) (w : List (Fin m)) :
    Matrix.of (word A w) = (w.map (fun a => Matrix.of (A a))).prod := by
  unfold word
  rw [word_foldl_eq, one_eq_matrix_one, Matrix.one_mul]

private lemma word_append {d m : ℕ} (A : Fin m → M d) (u v : List (Fin m)) :
    Matrix.of (word A (u ++ v)) = Matrix.of (word A u) * Matrix.of (word A v) := by
  simp only [word_eq_list_prod, List.map_append, List.prod_append]

private lemma isZero_iff_matrix_zero {d : ℕ} (P : M d) :
    IsZero P ↔ Matrix.of P = (0 : Matrix (Fin d) (Fin d) ℚ) := by
  constructor
  · intro h
    ext i j
    exact h i j
  · intro h i j
    exact congrFun (congrFun h i) j

private lemma finite_lists_le_length (m : ℕ) :
    ∀ N : ℕ, {v : List (Fin m) | v.length ≤ N}.Finite
  | 0 => by
    have h : {v : List (Fin m) | v.length ≤ 0} = {[]} := by
      ext v
      simp
    rw [h]
    exact Set.finite_singleton []
  | N + 1 => by
    have hsub : {v : List (Fin m) | v.length ≤ N + 1} ⊆
        insert [] (⋃ a : Fin m, (List.cons a) '' {v : List (Fin m) | v.length ≤ N}) := by
      intro v hv
      cases v with
      | nil => exact Set.mem_insert [] _
      | cons a u =>
        apply Set.mem_insert_of_mem
        refine Set.mem_iUnion.mpr ⟨a, u, ?_, rfl⟩
        simp only [Set.mem_ofPred_eq, List.length_cons] at hv ⊢
        omega
    exact ((Set.finite_iUnion fun a => (finite_lists_le_length m N).image (List.cons a)).insert
      []).subset hsub

private lemma finite_range {d m : ℕ} (A : Fin m → M d) :
    FiniteGen A → (Set.range (fun w : List (Fin m) => Matrix.of (word A w))).Finite := by
  classical
  · rintro ⟨N, hN⟩
    have hsub : Set.range (fun w : List (Fin m) => Matrix.of (word A w)) ⊆
        (fun v : List (Fin m) => Matrix.of (word A v)) '' {v : List (Fin m) | v.length ≤ N} := by
      rintro P ⟨w, rfl⟩
      obtain ⟨v, hvlen, hveq⟩ := hN w
      refine ⟨v, hvlen, ?_⟩
      ext i j
      exact (hveq i j).symm
    exact ((finite_lists_le_length m N).image _).subset hsub

-- Credit: @iKzN
lemma word_pow {d m : ℕ} (A : Fin m → M d) (w : List (Fin m)) (k : ℕ) :
    Matrix.of (word A (List.replicate k w).flatten) = Matrix.of (word A w) ^ k ∧
    (List.replicate k w).flatten.length = w.length * k := by
  induction k with
  | zero => simp [word_eq_list_prod]
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, word_append, ih.1, pow_succ',
        List.length_append, ih.2, Nat.mul_succ, Nat.add_comm]
    exact ⟨rfl, rfl⟩

/-- Detect nilpotence within a finite sequence of powers by traces alone. -/
def H1 : Prop :=
  ∀ (d : ℕ) (X : Matrix (Fin d) (Fin d) ℚ),
    (Set.range fun i : ℕ => X ^ i).Finite →
    (∀ i : ℕ, 0 < i → (X ^ i).trace = 0) → X ^ d = 0

/-- Shorten a zero row of a cyclic finite-valued series.
The last equality before the zero row factors the Hankel matrix. -/
def H2 : Prop :=
  ∃ c e : ℕ, ∀ (m : ℕ) (ι : Type) [Fintype ι] (f : List (Fin m) → ℚ),
    (Set.range f).Finite →
    (∀ u v, f (u ++ v) = f (v ++ u)) →
    (∃ L R : List (Fin m) → ι → ℚ, ∀ u v, f (u ++ v) = ∑ i, L u i * R v i) →
    (∃ w, ∀ v, f (w ++ v) = 0) →
    ∃ w : List (Fin m), w.length ≤ c * Fintype.card ι ^ e ∧ ∀ v, f (w ++ v) = 0

theorem main : H1 → H2 → type_of% @OMA.S_rational_matrix_zero_word_polynomial.main := by
  rintro h₁ ⟨c, e, short⟩
  refine ⟨c, 2 * e + 1, ?_⟩
  rintro d m A _ hf ⟨z, hz⟩
  let P := fun u => Matrix.of (word A u)
  let f := fun u => (P u).trace
  have hp : (Set.range P).Finite := finite_range A hf
  have hfin : (Set.range f).Finite := by
    refine (hp.image Matrix.trace).subset ?_
    rintro _ ⟨u, rfl⟩
    exact ⟨P u, ⟨u, rfl⟩, rfl⟩
  have cyc : ∀ u v, f (u ++ v) = f (v ++ u) := by
    intro u v
    unfold f P
    rw [word_append, word_append, Matrix.trace_mul_comm]
  have fact : ∃ L R : List (Fin m) → Fin d × Fin d → ℚ,
      ∀ u v, f (u ++ v) = ∑ i, L u i * R v i := by
    refine ⟨fun u i => P u i.1 i.2, fun v i => P v i.2 i.1, ?_⟩
    intro u v
    unfold f P
    rw [word_append, Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have zero : ∀ v, f (z ++ v) = 0 := by
    intro v
    unfold f P
    rw [word_append, (isZero_iff_matrix_zero _).mp hz, Matrix.zero_mul, Matrix.trace_zero]
  obtain ⟨w, hw, hrow⟩ := short m (Fin d × Fin d) f hfin cyc fact ⟨z, zero⟩
  have hpow : (P w) ^ d = 0 := by
    apply h₁
    · refine hp.subset ?_
      rintro _ ⟨k, rfl⟩
      exact ⟨_, (word_pow A w k).1⟩
    · rintro (_|k) hk
      · omega
      · have ht := hrow (List.replicate k w).flatten
        unfold f P at ht
        rw [word_append, (word_pow A w k).1, ← pow_succ'] at ht
        exact ht
  refine ⟨(List.replicate d w).flatten, ?_, ?_⟩
  · rw [(word_pow A w d).2, pow_succ, ← mul_assoc, pow_mul]
    apply Nat.mul_le_mul_right
    simpa only [Fintype.card_prod, Fintype.card_fin, sq] using hw
  · rw [isZero_iff_matrix_zero, (word_pow A w d).1]
    exact hpow

end OMA.R_rational_matrix_zero_word_polynomial_R2
