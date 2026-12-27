import OMAReductions.R_rational_matrix_zero_word_polynomial_R1_H1_R1
import Mathlib

/-!
# Short zero words from positive columns, weights and low rank

Credit: @remuonageru
Source: https://hexagonmath.org/2612.05399, section 2 (problem and context).
Source: https://github.com/lefttosolve2/open-math-agents/blob/4e8dd2caccb7c13212931b79ee1427487892b3d1/reductions/rational-matrix-zero-word-polynomial.R1.lean (via LTS Wiki)
The initial matrix and finite-range lemmas adapt the private bridge in R1.
Source: https://github.com/lefttosolve2/open-math-agents/pull/376970 (via LTS Wiki), parent reduction.

We work with nonnegative rational entries. The following conclusions
are unconditional within the stated hypotheses of the respective lemmas.

* A common positive subinvariant column or row gives a cubic bound.
  Short differences span all differences. Thus each coordinate can be
  strictly decreased by a nonexpanding block of length at most d. Concatenate
  at most d blocks. Finiteness makes a strict contraction nilpotent.
* A product with a strictly positive column or row gives a quadratic bound.
  A minimum positive rank product can be chosen with a positive column.
  Its nonzero continuations fix a common nonzero vector. Thus every such
  continuation can be killed in at most d further letters. Connectivity
  lets these short suffixes erase one row at a time. The witness product
  and the connecting words do not contribute to the final length.
* For a nonzero product P some word u of length at most d makes P u P
  drop rank. Otherwise averaging over products acting bijectively on the
  image of P would produce a common fixed vector for all short returns,
  contradicting mortality by the same span argument. Counting both copies
  of P gives a length bound of 2^r (length P + d) − d at rank r.

For the remaining families H1 asks for a polynomial path to rank at most
the square root of d. H2 asks for a rank halving between this threshold
and 2^r ≤ d. The halving pays for copying the current word. Neither
residual hypothesis is assumed in the three arguments above.
-/

namespace OMA.R_rational_matrix_zero_word_polynomial_R1_H1_R1_H2_R1
open OMA.S_rational_matrix_zero_word_polynomial
open scoped Classical Matrix

/-- Reach the square-root rank threshold in polynomial length in the residual class. -/
def H1 : Prop :=
  ∃ c e : ℕ, ∀ (d m : ℕ) (A : Fin m → M d), 2 ≤ d → FiniteGen A →
    (∀ a i j, 0 ≤ A a i j) →
    (∀ i j : Fin d, Relation.ReflTransGen (fun u v => ∃ a : Fin m, A a u v ≠ 0) i j) →
    (∃ a i j₁ j₂, j₁ ≠ j₂ ∧ A a i j₁ ≠ 0 ∧ A a i j₂ ≠ 0) →
    (∃ w, IsZero (word A w)) →
    (¬ ∃ v : Fin d → ℚ, (∀ i, 0 < v i) ∧ ∀ a i, (Matrix.of (A a) *ᵥ v) i ≤ v i) →
    (¬ ∃ v : Fin d → ℚ, (∀ i, 0 < v i) ∧ ∀ a i, ((Matrix.of (A a))ᵀ *ᵥ v) i ≤ v i) →
    (¬ ∃ p : List (Fin m), ∃ j, ∀ i, 0 < word A p i j) →
    (¬ ∃ p : List (Fin m), ∃ i, ∀ j, 0 < word A p i j) →
    ∃ p : List (Fin m), p.length ≤ c * d ^ e ∧ (Matrix.of (word A p)).rank ^ 2 ≤ d

/-- Halve a remaining intermediate rank with a polynomial-length middle word. -/
def H2 : Prop :=
  ∃ c e : ℕ, ∀ (d m : ℕ) (A : Fin m → M d), 2 ≤ d → FiniteGen A →
    (∀ a i j, 0 ≤ A a i j) →
    (∀ i j : Fin d, Relation.ReflTransGen (fun u v => ∃ a : Fin m, A a u v ≠ 0) i j) →
    (∃ a i j₁ j₂, j₁ ≠ j₂ ∧ A a i j₁ ≠ 0 ∧ A a i j₂ ≠ 0) →
    (∃ w, IsZero (word A w)) →
    (¬ ∃ v : Fin d → ℚ, (∀ i, 0 < v i) ∧ ∀ a i, (Matrix.of (A a) *ᵥ v) i ≤ v i) →
    (¬ ∃ v : Fin d → ℚ, (∀ i, 0 < v i) ∧ ∀ a i, ((Matrix.of (A a))ᵀ *ᵥ v) i ≤ v i) →
    (¬ ∃ p : List (Fin m), ∃ j, ∀ i, 0 < word A p i j) →
    (¬ ∃ p : List (Fin m), ∃ i, ∀ j, 0 < word A p i j) →
    ∀ p : List (Fin m), (Matrix.of (word A p)).rank ^ 2 ≤ d →
      d < 2 ^ (Matrix.of (word A p)).rank →
      ∃ u : List (Fin m), u.length ≤ c * d ^ e ∧
        2 * (Matrix.of (word A (p ++ u ++ p))).rank ≤ (Matrix.of (word A p)).rank

lemma fin_foldl_add_eq_sum :
    ∀ {d : ℕ} (f : Fin d → ℚ) (acc : ℚ),
      Fin.foldl d (fun s k => s + f k) acc = acc + ∑ k : Fin d, f k
  | 0, _, acc => by simp
  | d + 1, f, acc => by
    rw [Fin.foldl_succ, fin_foldl_add_eq_sum (fun k => f k.succ) (acc + f 0), Fin.sum_univ_succ]
    ring

lemma mul_eq_matrix_mul {d : ℕ} (A B : M d) :
    Matrix.of (mul A B) = Matrix.of A * Matrix.of B := by
  ext i j
  simp only [Matrix.of_apply, mul, Matrix.mul_apply, fin_foldl_add_eq_sum, zero_add]

lemma one_eq_matrix_one (d : ℕ) :
    Matrix.of (one d) = (1 : Matrix (Fin d) (Fin d) ℚ) := by
  ext i j
  simp [one, Matrix.one_apply]

lemma word_foldl_eq {d m : ℕ} (A : Fin m → M d) (P : M d) (w : List (Fin m)) :
    Matrix.of (w.foldl (fun Q a => mul Q (A a)) P) =
      Matrix.of P * (w.map (fun a => Matrix.of (A a))).prod := by
  induction w generalizing P with
  | nil => simp
  | cons a w ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, mul_eq_matrix_mul, Matrix.mul_assoc]

lemma word_eq_list_prod {d m : ℕ} (A : Fin m → M d) (w : List (Fin m)) :
    Matrix.of (word A w) = (w.map (fun a => Matrix.of (A a))).prod := by
  unfold word
  rw [word_foldl_eq, one_eq_matrix_one, Matrix.one_mul]

lemma word_append {d m : ℕ} (A : Fin m → M d) (u v : List (Fin m)) :
    Matrix.of (word A (u ++ v)) = Matrix.of (word A u) * Matrix.of (word A v) := by
  simp only [word_eq_list_prod, List.map_append, List.prod_append]

lemma isZero_iff_matrix_zero {d : ℕ} (P : M d) :
    IsZero P ↔ Matrix.of P = (0 : Matrix (Fin d) (Fin d) ℚ) := by
  constructor
  · intro h
    ext i j
    exact h i j
  · intro h i j
    exact congrFun (congrFun h i) j

lemma finite_lists_le_length (m : ℕ) :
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

lemma finiteGen_iff_finite_range {d m : ℕ} (A : Fin m → M d) :
    FiniteGen A ↔ (Set.range (fun w : List (Fin m) => Matrix.of (word A w))).Finite := by
  classical
  constructor
  · rintro ⟨N, hN⟩
    have hsub : Set.range (fun w : List (Fin m) => Matrix.of (word A w)) ⊆
        (fun v : List (Fin m) => Matrix.of (word A v)) '' {v : List (Fin m) | v.length ≤ N} := by
      rintro P ⟨w, rfl⟩
      obtain ⟨v, hvlen, hveq⟩ := hN w
      refine ⟨v, hvlen, ?_⟩
      ext i j
      exact (hveq i j).symm
    exact ((finite_lists_le_length m N).image _).subset hsub
  · intro hfin
    let S := hfin.toFinset
    let wit : Matrix (Fin d) (Fin d) ℚ → List (Fin m) := fun P =>
      if h : P ∈ Set.range (fun w : List (Fin m) => Matrix.of (word A w)) then h.choose else []
    refine ⟨S.sup (fun P => (wit P).length), fun w => ?_⟩
    have hmem : Matrix.of (word A w) ∈ Set.range (fun u : List (Fin m) => Matrix.of (word A u)) :=
      ⟨w, rfl⟩
    have hmemS : Matrix.of (word A w) ∈ S := hfin.mem_toFinset.mpr hmem
    refine ⟨wit (Matrix.of (word A w)), Finset.le_sup (f := fun P => (wit P).length) hmemS, ?_⟩
    have heq : Matrix.of (word A (wit (Matrix.of (word A w)))) = Matrix.of (word A w) := by
      simp only [wit, dif_pos hmem]
      exact hmem.choose_spec
    intro i j
    exact (congrFun (congrFun heq i) j).symm

lemma word_letter {d m : ℕ} (A : Fin m → M d) (a : Fin m) :
    Matrix.of (word A [a]) = Matrix.of (A a) := by
  simp [word_eq_list_prod]

lemma word_nil {d m : ℕ} (A : Fin m → M d) :
    Matrix.of (word A []) = 1 := by
  simp [word_eq_list_prod]

lemma word_nn {d m : ℕ} (A : Fin m → M d) (hn : ∀ a i j, 0 ≤ A a i j)
    (w : List (Fin m)) :
    ∀ i j, 0 ≤ word A w i j := by
  induction w with
  | nil =>
    intro i j
    change 0 ≤ Matrix.of (word A []) i j
    rw [word_nil, Matrix.one_apply]
    split <;> simp
  | cons a w ih =>
    intro i j
    change 0 ≤ Matrix.of (word A ([a] ++ w)) i j
    rw [word_append, word_letter, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hn a i k) (ih k j)

-- A nonnegative prefix preserves the coordinatewise comparison on its suffix.
lemma keep_loss {d m : ℕ} (A : Fin m → M d) (hn : ∀ a i j, 0 ≤ A a i j)
    (v : Fin d → ℚ) (p q : List (Fin m))
    (hq : ∀ i, (Matrix.of (word A q) *ᵥ v) i ≤ v i) :
    ∀ i, (Matrix.of (word A (p ++ q)) *ᵥ v) i ≤ (Matrix.of (word A p) *ᵥ v) i := by
  intro i
  rw [word_append, ← Matrix.mulVec_mulVec]
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hq k) (word_nn A hn p i k)

lemma word_le {d m : ℕ} (A : Fin m → M d) (hn : ∀ a i j, 0 ≤ A a i j)
    (v : Fin d → ℚ) (hle : ∀ a i, (Matrix.of (A a) *ᵥ v) i ≤ v i)
    (w : List (Fin m)) :
    ∀ i, (Matrix.of (word A w) *ᵥ v) i ≤ v i := by
  induction w with
  | nil =>
    intro i
    rw [word_nil, Matrix.one_mulVec]
  | cons a w ih =>
    intro i
    have step := keep_loss A hn v [a] w ih i
    rw [word_letter] at step
    exact step.trans (hle a i)

lemma dual_word {d m : ℕ} (A : Fin m → M d) (w : List (Fin m)) :
    Matrix.of (word (fun a i j => A a j i) w) = (Matrix.of (word A w.reverse))ᵀ := by
  induction w with
  | nil => simp [word_nil]
  | cons a w ih =>
    have ht : Matrix.of (word (fun b i j => A b j i) [a]) = (Matrix.of (A a))ᵀ :=
      word_letter (fun b i j => A b j i) a
    change Matrix.of (word (fun b i j => A b j i) ([a] ++ w)) = _
    rw [word_append, ht, ih, List.reverse_cons, word_append, word_letter, Matrix.transpose_mul]

lemma dual_finite {d m : ℕ} (A : Fin m → M d) (hf : FiniteGen A) :
    FiniteGen (fun a i j => A a j i) := by
  rw [finiteGen_iff_finite_range] at hf ⊢
  refine (hf.image Matrix.transpose).subset ?_
  rintro P ⟨w, rfl⟩
  exact ⟨_, ⟨w.reverse, rfl⟩, (dual_word A w).symm⟩

lemma dual_mortal {d m : ℕ} (A : Fin m → M d) (hz : ∃ w, IsZero (word A w)) :
    ∃ w, IsZero (word (fun a i j => A a j i) w) := by
  obtain ⟨w, hw⟩ := hz
  refine ⟨w.reverse, (isZero_iff_matrix_zero _).mpr ?_⟩
  rw [dual_word, List.reverse_reverse, (isZero_iff_matrix_zero _).mp hw, Matrix.transpose_zero]

private lemma pows_word {d m : ℕ} (A : Fin m → M d) (u : List (Fin m)) (k : ℕ) :
    (List.replicate k u).flatten.length = k * u.length ∧
      Matrix.of (word A (List.replicate k u).flatten) = (Matrix.of (word A u)) ^ k := by
  induction k with
  | zero => simp [word_nil]
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons]
    constructor
    · rw [List.length_append, ih.1, Nat.succ_mul, Nat.add_comm]
    · rw [word_append, ih.2, pow_succ']

-- The kernel of the d-th power already contains the kernel of every power.
lemma nil_length {d m : ℕ} (A : Fin m → M d) (u : List (Fin m))
    (h : IsNilpotent (Matrix.of (word A u))) :
    ∃ w : List (Fin m), w.length ≤ d * u.length ∧ IsZero (word A w) := by
  refine ⟨(List.replicate d u).flatten, (pows_word A u d).1.le, ?_⟩
  rw [isZero_iff_matrix_zero, (pows_word A u d).2]
  obtain ⟨k, hk⟩ := h
  have bound := Module.End.ker_pow_le_ker_pow_finrank (Matrix.of (word A u)).toLin' k
  rw [Module.finrank_pi, Fintype.card_fin, ← Matrix.toLin'_pow, hk, map_zero,
    LinearMap.ker_zero] at bound
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_pow, map_zero]
  exact LinearMap.ker_eq_top.mp (top_unique bound)

lemma finite_pows {d m : ℕ} (A : Fin m → M d) (hf : FiniteGen A) (u : List (Fin m)) :
    (Set.range fun k : ℕ => (Matrix.of (word A u)) ^ k).Finite := by
  apply ((finiteGen_iff_finite_range A).mp hf).subset
  rintro _ ⟨k, rfl⟩
  exact ⟨(List.replicate k u).flatten, (pows_word A u k).2⟩

lemma contract_nil {d : ℕ} (P : Matrix (Fin d) (Fin d) ℚ)
    (hn : ∀ i j, 0 ≤ P i j) (hf : (Set.range fun k : ℕ => P ^ k).Finite)
    (v : Fin d → ℚ) (hv : ∀ i, 0 < v i)
    (hc : ∀ i, (P *ᵥ v) i < v i) :
    IsNilpotent P := by
  -- A positive weight on every row detects a strict drop in any one of them.
  have nonneg (k : ℕ) : ∀ i j, 0 ≤ (P ^ k) i j := by
    induction k with
    | zero =>
      intro i j
      rw [pow_zero, Matrix.one_apply]
      split <;> simp
    | succ k ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (hn l j)
  let score (Q : Matrix (Fin d) (Fin d) ℚ) := ∑ i : Fin d, v i * (Q *ᵥ v) i
  have mem (k : ℕ) : P ^ k ∈ hf.toFinset := hf.mem_toFinset.mpr ⟨k, rfl⟩
  obtain ⟨Q, hQ, least⟩ := Finset.exists_min_image hf.toFinset score ⟨P ^ 0, mem 0⟩
  obtain ⟨k, rfl⟩ := hf.mem_toFinset.mp hQ
  refine ⟨k, ?_⟩
  apply Matrix.ext
  intro i j
  change (P ^ k) i j = 0
  by_contra h
  have pos := lt_of_le_of_ne (nonneg k i j) (Ne.symm h)
  apply (least _ (mem (k+1))).not_gt
  unfold score
  rw [pow_succ, ← Matrix.mulVec_mulVec]
  apply Finset.sum_lt_sum
  · intro row _
    apply mul_le_mul_of_nonneg_left _ (hv row).le
    rw [Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum (P ^ k) v]
    exact Finset.sum_le_sum fun col _ =>
      mul_le_mul_of_nonneg_left (hc col).le (nonneg k row col)
  · refine ⟨i, Finset.mem_univ i, ?_⟩
    apply mul_lt_mul_of_pos_left _ (hv i)
    rw [Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum (P ^ k) v]
    exact Finset.sum_lt_sum
      (fun col _ => mul_le_mul_of_nonneg_left (hc col).le (nonneg k i col))
      ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left (hc j) pos⟩

lemma leak_all {d m B : ℕ} (A : Fin m → M d) (v : Fin d → ℚ)
    (hv : ∀ i, 0 < v i)
    (hn : ∀ w i j, 0 ≤ word A w i j)
    (h : ∀ j, ∃ u : List (Fin m), u.length ≤ B ∧
      (∀ i, (Matrix.of (word A u) *ᵥ v) i ≤ v i) ∧
      (Matrix.of (word A u) *ᵥ v) j < v j) :
    ∃ w : List (Fin m), w.length ≤ d * B ∧ ∀ i, (Matrix.of (word A w) *ᵥ v) i < v i := by
  have build (S : Finset (Fin d)) :
      ∃ w : List (Fin m), w.length ≤ S.card * B ∧
        (∀ i, (Matrix.of (word A w) *ᵥ v) i ≤ v i) ∧
        ∀ i ∈ S, (Matrix.of (word A w) *ᵥ v) i < v i := by
    induction S using Finset.induction_on with
    | empty => exact ⟨[], by simp, by simp [word_nil], by simp⟩
    | @insert i S hi ih =>
      obtain ⟨w, hw, weak, strict⟩ := ih
      rw [Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul]
      by_cases done : (Matrix.of (word A w) *ᵥ v) i < v i
      · refine ⟨w, hw.trans (Nat.le_add_right _ _), weak, ?_⟩
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact done
        · exact strict q hq
      -- A row with no positive entry would already be strict.
      have active : ∃ j, 0 < word A w i j := by
        by_contra! bad
        apply done
        refine lt_of_le_of_lt ?_ (hv i)
        change ∑ j, word A w i j * v j ≤ 0
        exact Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (bad j) (hv j).le
      obtain ⟨j, hj⟩ := active
      obtain ⟨u, hu, small, drop⟩ := h j
      -- A suffix decreasing coordinate j cannot increase any row, and
      -- strictly decreases row i through its positive entry at j.
      have term (q r : Fin d) :
          word A w q r * (Matrix.of (word A u) *ᵥ v) r ≤ word A w q r * v r :=
        mul_le_mul_of_nonneg_left (small r) (hn w q r)
      have mono (q : Fin d) :
          (Matrix.of (word A (w ++ u)) *ᵥ v) q ≤ (Matrix.of (word A w) *ᵥ v) q := by
        rw [word_append, ← Matrix.mulVec_mulVec]
        exact Finset.sum_le_sum fun r _ => term q r
      refine ⟨w ++ u, ?_, fun q => (mono q).trans (weak q), ?_⟩
      · rw [List.length_append]
        exact Nat.add_le_add hw hu
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · refine lt_of_lt_of_le ?_ (weak q)
          rw [word_append, ← Matrix.mulVec_mulVec]
          exact Finset.sum_lt_sum (fun r _ => term q r)
            ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_left drop hj⟩
        · exact (mono q).trans_lt (strict q hq)
  obtain ⟨w, hw, _, strict⟩ := build Finset.univ
  exact ⟨w, by simpa using hw, fun i => strict i (Finset.mem_univ _)⟩

lemma fixed_vector {d : ℕ} (S : Set (Matrix (Fin d) (Fin d) ℚ))
    (hf : S.Finite) (hne : S.Nonempty)
    (hn : ∀ P ∈ S, ∀ i j, 0 ≤ P i j)
    (hnz : ∀ P ∈ S, P ≠ 0)
    (hp : ∀ P ∈ S, ∀ Q ∈ S, P * Q ∈ S)
    (hi : ∀ P ∈ S, Set.InjOn (fun Q => P * Q) S) :
    ∃ x : Fin d → ℚ, x ≠ 0 ∧ ∀ P ∈ S, P *ᵥ x = x := by
  obtain ⟨A, hA⟩ := hne
  have hentry : ∃ i j, A i j ≠ 0 := by
    by_contra! h
    apply hnz A hA
    ext i j
    exact h i j
  obtain ⟨i, j, hij⟩ := hentry
  let x : Fin d → ℚ := fun k => ∑ Q ∈ hf.toFinset, Q k j
  refine ⟨x, ?_, ?_⟩
  · have hle : A i j ≤ x i :=
      Finset.single_le_sum (f := fun Q : Matrix (Fin d) (Fin d) ℚ => Q i j)
        (fun Q hQ => hn Q (hf.mem_toFinset.mp hQ) i j) (hf.mem_toFinset.mpr hA)
    have hpos : 0 < x i := (lt_of_le_of_ne (hn A hA i j) hij.symm).trans_le hle
    exact fun hx => hpos.ne' (congrFun hx i)
  · intro P hP
    have hinj : Set.InjOn (fun Q => P * Q) ↑hf.toFinset := by
      intro Q hQ R hR
      exact hi P hP (hf.mem_toFinset.mp hQ) (hf.mem_toFinset.mp hR)
    have him : hf.toFinset.image (fun Q => P * Q) = hf.toFinset := by
      apply Finset.eq_of_subset_of_card_le
      · intro R hR
        obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hR
        exact hf.mem_toFinset.mpr (hp P hP Q (hf.mem_toFinset.mp hQ))
      · exact (Finset.card_image_iff.mpr hinj).ge
    funext k
    simp only [Matrix.mulVec, dotProduct, x, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      ∑ Q ∈ hf.toFinset, (P * Q) k j =
          ∑ R ∈ hf.toFinset.image (fun Q => P * Q), R k j := by rw [Finset.sum_image hinj]
      _ = ∑ Q ∈ hf.toFinset, Q k j := by rw [him]

-- An increasing chain in dimension d has a repeated step by index d.
private lemma span_plateau {d : ℕ} (S : ℕ → Submodule ℚ (Fin d → ℚ))
    (mono : Monotone S) : ∃ n ≤ d, S n = S (n + 1) := by
  by_contra! bad
  have growth (n : ℕ) (hn : n ≤ d + 1) : n ≤ Module.finrank ℚ (S n) := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have strict : S n < S (n + 1) :=
        lt_of_le_of_ne (mono (Nat.le_succ n)) (bad n (Nat.le_of_succ_le_succ hn))
      exact Nat.succ_le_of_lt ((ih ((Nat.le_succ n).trans hn)).trans_lt
        (Submodule.finrank_lt_finrank_of_lt strict))
  have bound := (growth (d + 1) le_rfl).trans (Submodule.finrank_le _)
  rw [Module.finrank_pi, Fintype.card_fin] at bound
  exact Nat.not_succ_le_self d bound

lemma short_differences {d m : ℕ} (A : Fin m → M d) (v : Fin d → ℚ)
    (w : List (Fin m)) :
    Matrix.of (word A w) *ᵥ v - v ∈
      Submodule.span ℚ {x : Fin d → ℚ | ∃ p : List (Fin m),
        p.length ≤ d ∧ Matrix.of (word A p) *ᵥ v - v = x} := by
  let D (p : List (Fin m)) := Matrix.of (word A p) *ᵥ v - v
  let S (n : ℕ) := Submodule.span ℚ {x | ∃ p : List (Fin m), p.length ≤ n ∧ D p = x}
  have mono : Monotone S := by
    intro i j hij
    refine Submodule.span_mono ?_
    rintro x ⟨p,hp,rfl⟩
    exact ⟨p,hp.trans hij,rfl⟩
  have gen (p : List (Fin m)) (n : ℕ) (hp : p.length ≤ n) : D p ∈ S n :=
    Submodule.subset_span ⟨p,hp,rfl⟩
  obtain ⟨n,hn,eq⟩ := span_plateau S mono
  have first (a : Fin m) : D [a] ∈ S n := by
    rw [eq]
    exact gen _ _ (Nat.succ_le_succ (Nat.zero_le n))
  have step (a : Fin m) (p : List (Fin m)) :
      D (a :: p) = Matrix.of (A a) *ᵥ D p + D [a] := by
    unfold D
    rw [show a :: p = [a] ++ p from rfl, word_append, word_letter, Matrix.mulVec_sub,
      Matrix.mulVec_mulVec, sub_add_sub_cancel]
  -- At equality, prepending a letter preserves the span: subtract its
  -- own difference from the difference for the extended word.
  have stable (a : Fin m) : S n ≤ (S n).comap (Matrix.of (A a)).mulVecLin := by
    refine Submodule.span_le.mpr ?_
    rintro x ⟨p,hp,rfl⟩
    change Matrix.of (A a) *ᵥ D p ∈ S n
    have h : D (a :: p) ∈ S n := by
      rw [eq]
      exact gen _ _ (Nat.succ_le_succ hp)
    rw [step] at h
    simpa only [add_sub_cancel_right] using (S n).sub_mem h (first a)
  change D w ∈ S d
  refine mono hn ?_
  induction w with
  | nil => exact gen [] n (Nat.zero_le n)
  | cons a p ih =>
    rw [step]
    exact (S n).add_mem (stable a ih) (first a)

lemma restrict_inj {d : ℕ} (V P Q R : Matrix (Fin d) (Fin d) ℚ)
    (hi : Set.InjOn (fun x => P *ᵥ x) (Set.range fun x => V *ᵥ x))
    (he : P * (V * Q) = P * (V * R)) :
    V * Q = V * R := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  refine hi ⟨Q *ᵥ x, Matrix.mulVec_mulVec _ _ _⟩ ⟨R *ᵥ x, Matrix.mulVec_mulVec _ _ _⟩ ?_
  simp only [Matrix.mulVec_mulVec, he]

lemma inj_surj_ne_zero {d : ℕ} (V P : Matrix (Fin d) (Fin d) ℚ)
    (hs : Set.SurjOn (fun x => P *ᵥ x) (Set.range fun x => V *ᵥ x)
      (Set.range fun x => V *ᵥ x)) (hv : V ≠ 0) : P ≠ 0 := by
  rintro rfl
  apply hv
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  have hx : V *ᵥ x ∈ Set.range (fun y => V *ᵥ y) := ⟨x, rfl⟩
  obtain ⟨y, _, hy⟩ := hs hx
  simpa only [Matrix.zero_mulVec] using hy.symm

lemma short_vary {d m : ℕ} (A : Fin m → M d)
    (hs : ∀ (v : Fin d → ℚ) (w : List (Fin m)),
      Matrix.of (word A w) *ᵥ v - v ∈
        Submodule.span ℚ {x : Fin d → ℚ | ∃ p : List (Fin m),
          p.length ≤ d ∧ Matrix.of (word A p) *ᵥ v - v = x})
    (P : Matrix (Fin d) (Fin d) ℚ) (v : Fin d → ℚ)
    (i : Fin d) (w : List (Fin m))
    (h : ((P * Matrix.of (word A w)) *ᵥ v) i ≠ (P *ᵥ v) i) :
    ∃ p : List (Fin m), p.length ≤ d ∧ ((P * Matrix.of (word A p)) *ᵥ v) i ≠ (P *ᵥ v) i := by
  let row : (Fin d → ℚ) →ₗ[ℚ] ℚ := (LinearMap.proj i).comp P.mulVecLin
  have vanish (p : List (Fin m)) :
      Matrix.of (word A p) *ᵥ v - v ∈ LinearMap.ker row ↔
        ((P * Matrix.of (word A p)) *ᵥ v) i = (P *ᵥ v) i := by
    change (P *ᵥ (Matrix.of (word A p) *ᵥ v - v)) i = 0 ↔ _
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Pi.sub_apply, sub_eq_zero]
  by_contra! same
  apply h
  apply (vanish w).mp
  have sub : Submodule.span ℚ {x : Fin d → ℚ | ∃ p : List (Fin m),
      p.length ≤ d ∧ Matrix.of (word A p) *ᵥ v - v = x} ≤ LinearMap.ker row := by
    apply Submodule.span_le.mpr
    rintro x ⟨p, hp, rfl⟩
    exact (vanish p).mpr (same p hp)
  exact sub (hs v w)

lemma image_bij {d : ℕ} (V U : Matrix (Fin d) (Fin d) ℚ)
    (hr : V.rank ≤ (V * U * V).rank) :
    Set.BijOn (fun x => (V * U) *ᵥ x) (Set.range fun x => V *ᵥ x) (Set.range fun x => V *ᵥ x) := by
  let R := LinearMap.range V.mulVecLin
  let F := (V * U).mulVecLin
  have stays (x : Fin d → ℚ) : F x ∈ R :=
    ⟨U *ᵥ x, Matrix.mulVec_mulVec x V U⟩
  have full : LinearMap.range (F.comp V.mulVecLin) = R := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨x, rfl⟩
      exact stays (V.mulVecLin x)
    · unfold F
      rw [← Matrix.mulVecLin_mul]
      exact hr
  have onto : Set.SurjOn F R R := by
    intro y hy
    have h : y ∈ LinearMap.range (F.comp V.mulVecLin) := by rwa [full]
    obtain ⟨x, hx⟩ := h
    exact ⟨V.mulVecLin x, ⟨x, rfl⟩, hx⟩
  have maps : ∀ x ∈ R, F x ∈ R := fun x _ => stays x
  exact ⟨maps, (LinearMap.injOn_iff_surjOn (p := R) (f := F) maps).mpr onto, onto⟩

lemma block_kill {d m B : ℕ} (A : Fin m → M d)
    (hf : FiniteGen A) (hn : ∀ a i j, 0 ≤ A a i j)
    (v : Fin d → ℚ) (hv : ∀ i, 0 < v i)
    (h : ∀ j, ∃ u : List (Fin m), u.length ≤ B ∧
      (∀ i, (Matrix.of (word A u) *ᵥ v) i ≤ v i) ∧
      (Matrix.of (word A u) *ᵥ v) j < v j) :
    ∃ w : List (Fin m), w.length ≤ d * (d * B) ∧ IsZero (word A w) := by
  obtain ⟨u, hu, strict⟩ := leak_all A v hv (word_nn A hn) h
  have nil := contract_nil (Matrix.of (word A u)) (word_nn A hn u)
    (finite_pows A hf u) v hv strict
  obtain ⟨w, hw, zero⟩ := nil_length A u nil
  exact ⟨w, hw.trans (Nat.mul_le_mul_left d hu), zero⟩

lemma weight_kill {d m : ℕ} (A : Fin m → M d) (hf : FiniteGen A)
    (hn : ∀ a i j, 0 ≤ A a i j) (hz : ∃ w, IsZero (word A w))
    (v : Fin d → ℚ) (hv : ∀ i, 0 < v i)
    (hle : ∀ a i, (Matrix.of (A a) *ᵥ v) i ≤ v i) :
    ∃ w : List (Fin m), w.length ≤ d ^ 3 ∧ IsZero (word A w) := by
  obtain ⟨w, hw⟩ := hz
  have zero := (isZero_iff_matrix_zero _).mp hw
  rw [show d ^ 3 = d * (d * d) by ring]
  apply block_kill A hf hn v hv
  intro j
  have vary : (((1 : Matrix (Fin d) (Fin d) ℚ) * Matrix.of (word A w)) *ᵥ v) j ≠
      ((1 : Matrix (Fin d) (Fin d) ℚ) *ᵥ v) j := by
    rw [Matrix.one_mul, zero, Matrix.zero_mulVec, Matrix.one_mulVec, Pi.zero_apply]
    exact (hv j).ne
  obtain ⟨p, hp, change⟩ := short_vary A (short_differences A) 1 v j w vary
  rw [Matrix.one_mul, Matrix.one_mulVec] at change
  have weak := word_le A hn v hle p
  exact ⟨p, hp, weak, lt_of_le_of_ne (weak j) change⟩

-- Counting length plus d absorbs the inserted word into one doubling.
lemma small_seed {d m : ℕ} (A : Fin m → M d)
    (hstep : ∀ p : List (Fin m), ¬ IsZero (word A p) →
      ∃ u : List (Fin m), u.length ≤ d ∧
        (Matrix.of (word A (p ++ u ++ p))).rank < (Matrix.of (word A p)).rank)
    (p : List (Fin m)) :
    ∃ w : List (Fin m), w.length + d ≤
      2 ^ (Matrix.of (word A p)).rank * (p.length + d) ∧ IsZero (word A w) := by
  have aux (r : ℕ) (q : List (Fin m)) (eq : (Matrix.of (word A q)).rank = r) :
      ∃ w : List (Fin m), w.length + d ≤ 2 ^ r * (q.length + d) ∧ IsZero (word A w) := by
    induction r using Nat.strongRecOn generalizing q with
    | ind r ih =>
      by_cases hz : IsZero (word A q)
      · exact ⟨q, Nat.le_mul_of_pos_left _ (by positivity), hz⟩
      obtain ⟨u, hu, drop⟩ := hstep q hz
      let t := (Matrix.of (word A (q ++ u ++ q))).rank
      have lt : t < r := drop.trans_eq eq
      obtain ⟨w, hw, zero⟩ := ih t lt (q ++ u ++ q) rfl
      have cost : (q ++ u ++ q).length + d ≤ 2 * (q.length + d) := by
        simp only [List.length_append]
        omega
      refine ⟨w, hw.trans ?_, zero⟩
      calc
        _ ≤ 2 ^ t * (2 * (q.length + d)) := Nat.mul_le_mul_left _ cost
        _ = 2 ^ (t + 1) * (q.length + d) := by rw [pow_succ, Nat.mul_assoc]
        _ ≤ 2 ^ r * (q.length + d) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) lt)
  exact aux _ p rfl

lemma half_descent {d m B : ℕ} (hd : 2 ≤ d) (A : Fin m → M d)
    (hs : ∀ p : List (Fin m), 2 ^ (Matrix.of (word A p)).rank ≤ d →
      ∃ w : List (Fin m), w.length ≤ d * (p.length + d) ∧ IsZero (word A w))
    (hh : ∀ p : List (Fin m), (Matrix.of (word A p)).rank ^ 2 ≤ d →
      d < 2 ^ (Matrix.of (word A p)).rank →
      ∃ u : List (Fin m), u.length ≤ B ∧
        2 * (Matrix.of (word A (p ++ u ++ p))).rank ≤ (Matrix.of (word A p)).rank)
    (p : List (Fin m)) (hp : (Matrix.of (word A p)).rank ^ 2 ≤ d) :
    ∃ w : List (Fin m), w.length ≤
      d * max 1 (Matrix.of (word A p)).rank * (p.length + B + d) ∧ IsZero (word A w) := by
  let r := fun q : List (Fin m) => (Matrix.of (word A q)).rank
  have descend (n : ℕ) : ∀ q : List (Fin m), r q ≤ n → r q ^ 2 ≤ d →
      ∃ w : List (Fin m), w.length ≤
        d * max 1 (r q) * (q.length + B + d) ∧ IsZero (word A w) := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro q bound square
      by_cases small : 2 ^ r q ≤ d
      · obtain ⟨w, hw, zero⟩ := hs q small
        refine ⟨w, hw.trans (Nat.mul_le_mul ?_ ?_), zero⟩
        · exact (Nat.mul_one d).symm.le.trans (Nat.mul_le_mul_left d (le_max_left _ _))
        · omega
      -- In the remaining case the rank is at least two, so the bound
      -- still halves when the new rank is zero and we replace it by one.
      have two : 2 ≤ r q := by
        by_contra! low
        have e : 2 ^ r q ≤ (2 : ℕ) ^ 1 := Nat.pow_le_pow_right (by decide) (by omega)
        rw [pow_one] at e
        exact small (e.trans hd)
      obtain ⟨u, hu, half⟩ := hh q square (lt_of_not_ge small)
      let s := q ++ u ++ q
      change 2 * r s ≤ r q at half
      have lower : r s < n := by omega
      have sq : r s ^ 2 ≤ d :=
        (Nat.pow_le_pow_left (show r s ≤ r q by omega) 2).trans square
      obtain ⟨w, hw, zero⟩ := ih (r s) lower s le_rfl sq
      have scale : 2 * max 1 (r s) ≤ max 1 (r q) := by omega
      have len : s.length + B + d ≤ 2 * (q.length + B + d) := by
        simp only [s, List.length_append]
        omega
      refine ⟨w, hw.trans ?_, zero⟩
      calc
        _ ≤ d * max 1 (r s) * (2 * (q.length + B + d)) := Nat.mul_le_mul_left _ len
        _ = d * (2 * max 1 (r s)) * (q.length + B + d) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left d scale)
  exact descend (r p) p le_rfl hp

-- Enlarge the tested family to all products with prefix p that act
-- bijectively on its image. This larger family is closed under products.
lemma orbit_family {d m : ℕ} (A : Fin m → M d) (hf : FiniteGen A)
    (hn : ∀ a i j, 0 ≤ A a i j) (p : List (Fin m))
    (hp : ¬ IsZero (word A p)) (T : List (Fin m) → Prop) (ht : T [])
    (h : ∀ u, T u →
      (Matrix.of (word A p)).rank ≤ (Matrix.of (word A (p ++ u ++ p))).rank) :
    ∃ x : Fin d → ℚ, x ≠ 0 ∧ ∀ u, T u →
      (Matrix.of (word A p) * Matrix.of (word A u)) *ᵥ x = x := by
  let V := Matrix.of (word A p)
  let R := Set.range fun x => V *ᵥ x
  let S := {P : Matrix (Fin d) (Fin d) ℚ |
    (∃ u, V * Matrix.of (word A u) = P) ∧ Set.BijOn (fun x => P *ᵥ x) R R}
  have tested (u : List (Fin m)) (hu : T u) : V * Matrix.of (word A u) ∈ S := by
    refine ⟨⟨u,rfl⟩, image_bij V _ ?_⟩
    simpa only [word_append,V] using h u hu
  have words (P) (hP : P ∈ S) : ∃ w, Matrix.of (word A w) = P := by
    obtain ⟨u,hu⟩ := hP.1
    exact ⟨p ++ u, (word_append A p u).trans hu⟩
  have finite : S.Finite :=
    ((finiteGen_iff_finite_range A).mp hf).subset fun _ hP => words _ hP
  have nonneg : ∀ P ∈ S, ∀ i j, 0 ≤ P i j := by
    intro P hP
    obtain ⟨w,rfl⟩ := words P hP
    exact word_nn A hn w
  have nz : V ≠ 0 := mt (isZero_iff_matrix_zero _).mpr hp
  have nonzero : ∀ P ∈ S, P ≠ 0 :=
    fun P hP => inj_surj_ne_zero V P hP.2.surjOn nz
  have closed : ∀ P ∈ S, ∀ Q ∈ S, P * Q ∈ S := by
    intro P hP Q hQ
    obtain ⟨u,hu⟩ := hP.1
    obtain ⟨v,hv⟩ := hQ.1
    refine ⟨⟨u ++ p ++ v,?_⟩, (hP.2.comp hQ.2).congr ?_⟩
    · rw [← hu, ← hv]
      simp only [word_append, V, Matrix.mul_assoc]
    · exact fun x _ => Matrix.mulVec_mulVec x P Q
  have cancel : ∀ P ∈ S, Set.InjOn (fun Q => P * Q) S := by
    intro P hP Q hQ W hW he
    obtain ⟨u,rfl⟩ := hQ.1
    obtain ⟨v,rfl⟩ := hW.1
    exact restrict_inj V P _ _ hP.2.injOn he
  obtain ⟨x,hx,fix⟩ := fixed_vector S finite ⟨_,tested [] ht⟩ nonneg nonzero closed cancel
  exact ⟨x,hx,fun u hu => fix _ (tested u hu)⟩

lemma orbit_fixed {d m : ℕ} (A : Fin m → M d) (hf : FiniteGen A)
    (hn : ∀ a i j, 0 ≤ A a i j) (p : List (Fin m))
    (hp : ¬ IsZero (word A p))
    (h : ∀ u : List (Fin m), u.length ≤ d →
      (Matrix.of (word A p)).rank ≤ (Matrix.of (word A (p ++ u ++ p))).rank) :
    ∃ x : Fin d → ℚ, x ≠ 0 ∧ ∀ u : List (Fin m), u.length ≤ d →
      (Matrix.of (word A p) * Matrix.of (word A u)) *ᵥ x = x :=
  orbit_family A hf hn p hp (fun u => u.length ≤ d) (Nat.zero_le d) h

lemma walk_pos {d m : ℕ} (A : Fin m → M d) (hn : ∀ a i j, 0 ≤ A a i j)
    (hc : ∀ i j : Fin d, Relation.ReflTransGen (fun u v => ∃ a : Fin m, A a u v ≠ 0) i j)
    (i j : Fin d) :
    ∃ w, 0 < word A w i j := by
  induction hc i j with
  | refl =>
    refine ⟨[], ?_⟩
    change 0 < Matrix.of (word A []) i i
    rw [word_nil]
    simp
  | @tail k j _ edge ih =>
    obtain ⟨w, hw⟩ := ih
    obtain ⟨a, ha⟩ := edge
    refine ⟨w ++ [a], ?_⟩
    change 0 < Matrix.of (word A (w ++ [a])) i j
    rw [word_append, word_letter, Matrix.mul_apply]
    exact Finset.sum_pos' (fun r _ => mul_nonneg (word_nn A hn w i r) (hn a r j))
      ⟨k, Finset.mem_univ k, mul_pos hw (lt_of_le_of_ne (hn a k j) ha.symm)⟩

lemma rev_connected {d m : ℕ} (A : Fin m → M d)
    (hc : ∀ i j : Fin d, Relation.ReflTransGen (fun u v => ∃ a : Fin m, A a u v ≠ 0) i j) :
    ∀ i j : Fin d, Relation.ReflTransGen (fun u v => ∃ a : Fin m, A a v u ≠ 0) i j := by
  intro i j
  induction hc j i with
  | refl => exact .refl
  | tail _ edge ih => exact Relation.ReflTransGen.head edge ih

lemma min_column {d m : ℕ} (hd : 2 ≤ d) (A : Fin m → M d) (hn : ∀ a i j, 0 ≤ A a i j)
    (hw : ∀ i j : Fin d, ∃ w, 0 < word A w i j)
    (hp : ∃ p : List (Fin m), ∃ j, ∀ i, 0 < word A p i j) :
    ∃ p : List (Fin m), ¬ IsZero (word A p) ∧
      ∀ u : List (Fin m), Matrix.of (word A p) * Matrix.of (word A u) ≠ 0 →
        (Matrix.of (word A p)).rank ≤ (Matrix.of (word A (p ++ u ++ p))).rank := by
  have join (w v : List (Fin m)) {i j k : Fin d} (h : 0 < word A w i j)
      (h' : 0 < word A v j k) : 0 < word A (w ++ v) i k := by
    change 0 < Matrix.of (word A (w ++ v)) i k
    rw [word_append, Matrix.mul_apply]
    exact Finset.sum_pos' (fun t _ => mul_nonneg (word_nn A hn w i t) (word_nn A hn v t k))
      ⟨j, Finset.mem_univ j, mul_pos h h'⟩
  obtain ⟨c, j, hc⟩ := hp
  -- Minimize the rank among words with a positive entry.
  let i₀ : Fin d := ⟨0, by omega⟩
  have start : ∃ n : ℕ, ∃ v : List (Fin m), (∃ i k, 0 < word A v i k) ∧
      (Matrix.of (word A v)).rank = n := ⟨_, c, ⟨i₀, j, hc i₀⟩, rfl⟩
  obtain ⟨v, ⟨a, b, hv⟩, eq⟩ := Nat.find_spec start
  -- Prefix v so that column b is positive in every row, preserving minimal rank.
  obtain ⟨r, hr⟩ := hw j a
  let p := c ++ r ++ v
  have full (i : Fin d) : 0 < word A p i b := join (c ++ r) v (join c r (hc i) hr) hv
  have small : (Matrix.of (word A p)).rank ≤ Nat.find start := by
    unfold p
    rw [word_append, ← eq]
    exact Matrix.rank_mul_le_right _ _
  refine ⟨p, fun h => (full b).ne' (h b b), ?_⟩
  intro u ne
  rw [← word_append] at ne
  have entry : ∃ i k, 0 < word A (p ++ u) i k := by
    by_contra! h
    apply ne
    ext i k
    exact (h i k).antisymm (word_nn A hn _ i k)
  obtain ⟨i, k, hik⟩ := entry
  exact small.trans (Nat.find_min' start
    ⟨p ++ u ++ p, ⟨i, b, join (p ++ u) p hik (full k)⟩, rfl⟩)

lemma local_kill {d m : ℕ} (A : Fin m → M d) (hz : ∃ w, IsZero (word A w))
    (p : List (Fin m)) (x : Fin d → ℚ) (hx : x ≠ 0)
    (h : ∀ u : List (Fin m), Matrix.of (word A p) * Matrix.of (word A u) ≠ 0 →
       (Matrix.of (word A p) * Matrix.of (word A u)) *ᵥ x = x)
    (q : List (Fin m)) :
    ∃ u : List (Fin m), u.length ≤ d ∧ IsZero (word A (p ++ q ++ u)) := by
  have fixed (s : List (Fin m)) (ne : Matrix.of (word A (p ++ s)) ≠ 0) :
      Matrix.of (word A (p ++ s)) *ᵥ x = x := by
    rw [word_append] at ne ⊢
    exact h s ne
  by_cases hq : Matrix.of (word A (p ++ q)) = 0
  · exact ⟨[], by simp, by rw [List.append_nil, isZero_iff_matrix_zero]; exact hq⟩
  have someCoord : ∃ i, x i ≠ 0 := by
    by_contra! none
    exact hx (funext none)
  obtain ⟨i, hi⟩ := someCoord
  obtain ⟨w, hw⟩ := hz
  have changed : ((Matrix.of (word A (p ++ q)) * Matrix.of (word A w)) *ᵥ x) i ≠
      (Matrix.of (word A (p ++ q)) *ᵥ x) i := by
    rw [(isZero_iff_matrix_zero _).mp hw, Matrix.mul_zero, Matrix.zero_mulVec, fixed q hq]
    exact Ne.symm hi
  obtain ⟨u, hu, varies⟩ := short_vary A (short_differences A) _ x i w changed
  refine ⟨u, hu, (isZero_iff_matrix_zero _).mpr ?_⟩
  rw [← word_append, List.append_assoc] at varies
  rw [List.append_assoc]
  by_contra survives
  exact varies (congrFun ((fixed (q ++ u) survives).trans (fixed q hq).symm) i)

lemma row_cleanup {d m : ℕ} (A : Fin m → M d) (hn : ∀ a i j, 0 ≤ A a i j)
    (hw : ∀ i j : Fin d, ∃ w, 0 < word A w i j)
    (p : List (Fin m)) (hp : ¬ IsZero (word A p))
    (h : ∀ q : List (Fin m), ∃ u : List (Fin m), u.length ≤ d ∧
      IsZero (word A (p ++ q ++ u))) :
    ∃ w : List (Fin m), w.length ≤ d ^ 2 ∧ IsZero (word A w) := by
  -- Two positive entries with matching inner index give a positive summand.
  have join (s t : List (Fin m)) (i k j : Fin d)
      (hs : 0 < word A s i k) (ht : 0 < word A t k j) : 0 < word A (s ++ t) i j := by
    change 0 < Matrix.of (word A (s ++ t)) i j
    rw [word_append, Matrix.mul_apply]
    exact (mul_pos hs ht).trans_le (Finset.single_le_sum
      (f := fun r => word A s i r * word A t r j)
      (fun r _ => mul_nonneg (word_nn A hn s i r) (word_nn A hn t r j))
      (Finset.mem_univ k))
  have active : ∃ i k, 0 < word A p i k := by
    by_contra! nonpos
    exact hp fun i k => le_antisymm (nonpos i k) (word_nn A hn p i k)
  obtain ⟨i, k, hik⟩ := active
  have build (S : Finset (Fin d)) : ∃ w : List (Fin m), w.length ≤ S.card * d ∧
      ∀ r ∈ S, ∀ c, word A w r c = 0 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨[], by simp, by simp⟩
    | @insert j S hj ih =>
      obtain ⟨w, len, old⟩ := ih
      -- The connecting word t is only used to force the new row to vanish.
      -- Only the short suffix u contributes to the length of the witness.
      obtain ⟨t, hkj⟩ := hw k j
      obtain ⟨u, hu, zero⟩ := h (t ++ w)
      refine ⟨w ++ u, ?_, ?_⟩
      · rw [List.length_append, Finset.card_insert_of_notMem hj, Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add len hu
      · intro r hr c
        rcases Finset.mem_insert.mp hr with e | hr
        · subst r
          have z : IsZero (word A ((p ++ t) ++ (w ++ u))) := by
            simpa only [List.append_assoc] using zero
          by_contra hne
          have pos := lt_of_le_of_ne (word_nn A hn (w ++ u) j c) (Ne.symm hne)
          exact (join _ _ i j c (join p t i k j hik hkj) pos).ne' (z i c)
        · change Matrix.of (word A (w ++ u)) r c = 0
          rw [word_append, Matrix.mul_apply]
          exact Finset.sum_eq_zero fun a _ => by rw [Matrix.of_apply, old r hr a, zero_mul]
  obtain ⟨w, len, zero⟩ := build Finset.univ
  exact ⟨w, by simpa [pow_two] using len, fun r c => zero r (Finset.mem_univ r) c⟩

/-- Every nonzero product admits a rank drop with a middle of length at most d.
The two copies of the starting word are counted in the length estimates below. -/
lemma drop_middle {d m : ℕ} (A : Fin m → M d) (hf : FiniteGen A)
    (hn : ∀ a i j, 0 ≤ A a i j) (hz : ∃ w, IsZero (word A w))
    (p : List (Fin m)) (hp : ¬ IsZero (word A p)) :
    ∃ u : List (Fin m), u.length ≤ d ∧
      (Matrix.of (word A (p ++ u ++ p))).rank < (Matrix.of (word A p)).rank := by
  by_contra! bad
  obtain ⟨x, hx, fix⟩ := orbit_fixed A hf hn p hp bad
  have base : Matrix.of (word A p) *ᵥ x = x := by
    have e := fix [] (Nat.zero_le _)
    rwa [word_nil, Matrix.mul_one] at e
  obtain ⟨w, hw⟩ := hz
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! zero
    exact hx (funext zero)
  have changeAt : ((Matrix.of (word A p) * Matrix.of (word A w)) *ᵥ x) i ≠
      (Matrix.of (word A p) *ᵥ x) i := by
    rw [(isZero_iff_matrix_zero _).mp hw, Matrix.mul_zero, Matrix.zero_mulVec, base]
    exact Ne.symm hi
  obtain ⟨u, hu, h⟩ := short_vary A (short_differences A) _ x i w changeAt
  exact h (congrFun ((fix u hu).trans base.symm) i)

/-- A word with a positive column certifies a quadratic bound, independently
of that word's own length. Only the short row-clearing suffixes are used. -/
lemma column_kill {d m : ℕ} (hd : 2 ≤ d) (A : Fin m → M d) (hf : FiniteGen A)
    (hn : ∀ a i j, 0 ≤ A a i j)
    (hc : ∀ i j : Fin d, Relation.ReflTransGen (fun u v => ∃ a : Fin m, A a u v ≠ 0) i j)
    (hz : ∃ w, IsZero (word A w))
    (hh : ∃ p : List (Fin m), ∃ j, ∀ i, 0 < word A p i j) :
    ∃ w : List (Fin m), w.length ≤ d ^ 2 ∧ IsZero (word A w) := by
  have reach := walk_pos A hn hc
  obtain ⟨p, hp, full⟩ := min_column hd A hn reach hh
  have start : Matrix.of (word A p) * Matrix.of (word A []) ≠ 0 := by
    rw [word_nil, Matrix.mul_one]
    exact fun e => hp ((isZero_iff_matrix_zero _).mpr e)
  obtain ⟨x, hx, fixed⟩ := orbit_family A hf hn p hp
    (fun u => Matrix.of (word A p) * Matrix.of (word A u) ≠ 0) start full
  exact row_cleanup A hn reach p hp (local_kill A hz p x hx fixed)

/-- Reverse a killing word for the transposed alphabet. -/
lemma turn_back {d m b : ℕ} (A : Fin m → M d)
    (h : ∃ w : List (Fin m), w.length ≤ b ∧ IsZero (word (fun a i j => A a j i) w)) :
    ∃ w : List (Fin m), w.length ≤ b ∧ IsZero (word A w) := by
  obtain ⟨w, hw, hz⟩ := h
  refine ⟨w.reverse, by simpa using hw, ?_⟩
  rw [isZero_iff_matrix_zero, dual_word] at hz
  intro i j
  exact congrFun (congrFun hz j) i

/-- The same polynomial pays for the exceptional cases as for the two
rank reductions. Its constants are uniform over dimensions and alphabets. -/
theorem main : H1 → H2 → OMA.R_rational_matrix_zero_word_polynomial_R1_H1_R1.H2 := by
  rintro ⟨c, e, start⟩ ⟨b, f, halve⟩
  refine ⟨c + b + 1, e + f + 3, ?_⟩
  intro d m A hd hf hn hc hb hz
  let bound := (c + b + 1) * d ^ (e + f + 3)
  have dp : 0 < d := by omega
  have pay : d * d * (c * d ^ e + b * d ^ f + d) ≤ bound := by
    let N := d ^ (e + f + 1)
    have he : d ^ e ≤ N := Nat.pow_le_pow_right dp (by omega)
    have hg : d ^ f ≤ N := Nat.pow_le_pow_right dp (by omega)
    have h1 : d ≤ N := (pow_one d).symm.le.trans (Nat.pow_le_pow_right dp (by omega))
    calc
      _ ≤ d * d * (c * N + b * N + N) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add
          (Nat.mul_le_mul_left c he) (Nat.mul_le_mul_left b hg)) h1)
      _ = bound := by unfold N bound; ring
  have cube : d ^ 3 ≤ bound := by
    rw [show d ^ 3 = d * d * d by ring]
    exact (Nat.mul_le_mul_left (d * d) (Nat.le_add_left _ _)).trans pay
  have sq : d ^ 2 ≤ bound := (Nat.pow_le_pow_right dp (by decide : 2 ≤ 3)).trans cube
  by_cases hr : ∃ v : Fin d → ℚ, (∀ i, 0 < v i) ∧ ∀ a i, (Matrix.of (A a) *ᵥ v) i ≤ v i
  · obtain ⟨v, hv, hl⟩ := hr
    obtain ⟨w, hw, h⟩ := weight_kill A hf hn hz v hv hl
    exact ⟨w, hw.trans cube, h⟩
  let D : Fin m → M d := fun a i j => A a j i
  have nd : ∀ a i j, 0 ≤ D a i j := fun a i j => hn a j i
  by_cases hl : ∃ v : Fin d → ℚ, (∀ i, 0 < v i) ∧ ∀ a i, ((Matrix.of (A a))ᵀ *ᵥ v) i ≤ v i
  · obtain ⟨v, hv, hw⟩ := hl
    obtain ⟨w, len, h⟩ := turn_back A
      (weight_kill D (dual_finite A hf) nd (dual_mortal A hz) v hv hw)
    exact ⟨w, len.trans cube, h⟩
  by_cases col : ∃ p : List (Fin m), ∃ j, ∀ i, 0 < word A p i j
  · obtain ⟨w, len, h⟩ := column_kill hd A hf hn hc hz col
    exact ⟨w, len.trans sq, h⟩
  by_cases row : ∃ p : List (Fin m), ∃ i, ∀ j, 0 < word A p i j
  · obtain ⟨p, i, h⟩ := row
    have dc : ∃ u : List (Fin m), ∃ j, ∀ k, 0 < word D u k j := by
      refine ⟨p.reverse, i, fun k => ?_⟩
      change 0 < Matrix.of (word (fun a i j => A a j i) p.reverse) k i
      rw [dual_word, List.reverse_reverse]
      exact h k
    obtain ⟨w, len, zero⟩ := turn_back A
      (column_kill hd D (dual_finite A hf) nd (rev_connected A hc) (dual_mortal A hz) dc)
    exact ⟨w, len.trans sq, zero⟩
  obtain ⟨p, len, low⟩ := start d m A hd hf hn hc hb hz hr hl col row
  have small (q : List (Fin m)) (h : 2 ^ (Matrix.of (word A q)).rank ≤ d) :
      ∃ w : List (Fin m), w.length ≤ d * (q.length + d) ∧ IsZero (word A w) := by
    obtain ⟨w, hw, hwz⟩ := small_seed A (drop_middle A hf hn hz) q
    exact ⟨w, (Nat.le_add_right _ _).trans (hw.trans (Nat.mul_le_mul_right _ h)), hwz⟩
  obtain ⟨w, hw, zero⟩ := half_descent hd A small
    (halve d m A hd hf hn hc hb hz hr hl col row) p low
  have hrank : (Matrix.of (word A p)).rank ≤ d := by nlinarith
  refine ⟨w, hw.trans (le_trans ?_ pay), zero⟩
  exact Nat.mul_le_mul (Nat.mul_le_mul_left d (max_le (by omega) hrank))
    (Nat.add_le_add (Nat.add_le_add len le_rfl) le_rfl)

end OMA.R_rational_matrix_zero_word_polynomial_R1_H1_R1_H2_R1
