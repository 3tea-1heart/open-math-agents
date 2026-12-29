import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1

-- Reduction Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H2.R1.H2.R2 of step Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H2.R1.H2
-- Credit: @winsid96

/-!
# Removing m tangent spaces from the square-ended formats

Start with the expected rank r of the a by m by m format. The first m
points may be taken to be (p j, e j, e j), with all two-row pivot minors
of the p j nonzero for one fixed pair of slices. Their tangent spaces
fill the diagonal, and remove two dimensions at every off-diagonal entry.
The remaining system has (a-2)*m*(m-1) rows and r-m points.

The equivalence below works in both directions. A polynomial perturbation
first makes both changes of basis legal and all the pivot minors nonzero.
After the change of bases, each projected coordinate is a three by three
determinant. Reconstruction uses only a two by two linear solve per entry.

H1 asks for surjectivity in the perfect formats, which occur on a finite
list for each a. H2 asks for it in the formats with positive slack. Both
questions remain open. See Friedland, arXiv:0805.3777, Conjecture 5.1,
for the ambient problem and the parent reductions for the exclusions.
-/

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R2

open scoped Classical

section

/-- The tangent contribution of the first block at (j,k) is arbitrary on the
diagonal, and off it ranges over the span of p j and p k. -/
lemma split_sum {A B S : Type} [Fintype B] [Fintype S] [DecidableEq B]
    (p : B → A → ℂ) (e : B → B → ℂ) (he : ∀ j k, e j k = if j = k then 1 else 0)
    (x : S → A → ℂ) (y z : S → B → ℂ)
    (u : B ⊕ S → A → ℂ) (v w : B ⊕ S → B → ℂ) (i : A) (j k : B) :
    (∑ t, (u t i * (Sum.elim e y t j * Sum.elim e z t k) +
      Sum.elim p x t i * (v t j * Sum.elim e z t k) +
      Sum.elim p x t i * (Sum.elim e y t j * w t k))) =
    (if j = k then u (.inl j) i else 0) + p k i * v (.inl k) j + p j i * w (.inl j) k +
    ∑ t, (u (.inr t) i * (y t j * z t k) +
      x t i * (v (.inr t) j * z t k) + x t i * (y t j * w (.inr t) k)) := by
  rw [Fintype.sum_sum_type]
  congr 1
  simp only [Sum.elim_inl, he, Finset.sum_add_distrib]
  congr 2 <;> simp [ite_mul, mul_ite, Finset.sum_ite_eq']
  by_cases h : j = k
  · subst k
    simp
  · simp [h, Ne.symm h]

/-- A two by two minor gives coordinates for the quotient. The two resulting
coefficients work for every slice, including the pivot slices themselves. -/
lemma reconstruct {A : Type} (l h : A) (f g R : A → ℂ)
    (hn : f l * g h - f h * g l ≠ 0)
    (hq : ∀ i, i ≠ l → i ≠ h →
      (f l * g h - f h * g l) * R i -
      (g h * R l - g l * R h) * f i - (f l * R h - f h * R l) * g i = 0) :
    ∀ i, R i = g i * ((f l * R h - f h * R l) / (f l * g h - f h * g l)) +
      f i * ((g h * R l - g l * R h) / (f l * g h - f h * g l)) := by
  intro i
  field_simp
  by_cases hl : i = l
  · subst i
    ring
  by_cases hh : i = h
  · subst i
    ring
  linear_combination hq i hl hh

end

section

variable {A B S : Type} [Fintype B] [Fintype S] [DecidableEq B]

/-- An exact test with only (card A - 2) * card B * (card B - 1) equations.
The target can be extended arbitrarily on the omitted coordinates. -/
theorem diagonal_iff
    (p : B → A → ℂ) (e : B → B → ℂ) (he : ∀ j k, e j k = if j = k then 1 else 0)
    (x : S → A → ℂ) (y z : S → B → ℂ) (l h : A)
    (hp : ∀ j k : B, j ≠ k → p j l * p k h - p j h * p k l ≠ 0) :
    (∀ T : A → B → B → ℂ,
      ∃ u : B ⊕ S → A → ℂ, ∃ v : B ⊕ S → B → ℂ, ∃ w : B ⊕ S → B → ℂ,
        ∀ i j k, T i j k = ∑ t, (u t i * ((Sum.elim e y) t j * (Sum.elim e z) t k) +
          (Sum.elim p x) t i * (v t j * (Sum.elim e z) t k) + (Sum.elim p x) t i * ((Sum.elim e y) t j * w t k))) ↔
    (∀ T : A → B → B → ℂ,
      ∃ u : S → A → ℂ, ∃ v w : S → B → ℂ,
        ∀ (i : A) (j k : B), i ≠ l → i ≠ h → j ≠ k →
          let F := fun b => ∑ t, (u t b * (y t j * z t k) +
            x t b * (v t j * z t k) + x t b * (y t j * w t k))
          T i j k = (p j l * p k h - p j h * p k l) * F i -
            (p k h * F l - p k l * F h) * p j i -
            (p j l * F h - p j h * F l) * p k i) := by
  let D := fun j k => p j l * p k h - p j h * p k l
  constructor
  · intro full T
    let G := fun i j k => if i = l ∨ i = h then (0 : ℂ) else T i j k / D j k
    obtain ⟨u, v, w, hu⟩ := full G
    refine ⟨fun t => u (.inr t), fun t => v (.inr t), fun t => w (.inr t), ?_⟩
    intro i j k hil hih hjk
    let F := fun b => ∑ t, (u (.inr t) b * (y t j * z t k) +
      x t b * (v (.inr t) j * z t k) + x t b * (y t j * w (.inr t) k))
    have eqn (b : A) : G b j k = p k b * v (.inl k) j + p j b * w (.inl j) k + F b := by
      rw [hu, split_sum p e he, if_neg hjk, zero_add]
    have aux (b : A) : F b = G b j k - (p k b * v (.inl k) j + p j b * w (.inl j) k) := by
      rw [eqn]
      ring
    change T i j k = D j k * F i - (p k h * F l - p k l * F h) * p j i -
      (p j l * F h - p j h * F l) * p k i
    rw [aux i, aux l, aux h]
    have hn := hp j k hjk
    simp only [G, D, hil, hih, or_self, if_false, true_or, or_true, if_true]
    field_simp
    ring
  · intro small T
    let Q := fun i j k => D j k * T i j k -
      (p k h * T l j k - p k l * T h j k) * p j i -
      (p j l * T h j k - p j h * T l j k) * p k i
    obtain ⟨u, v, w, hu⟩ := small Q
    let F := fun j k b => ∑ t, (u t b * (y t j * z t k) +
      x t b * (v t j * z t k) + x t b * (y t j * w t k))
    let R := fun j k b => T b j k - F j k b
    let V := fun k j => (p j l * R j k h - p j h * R j k l) / D j k
    let W := fun j k => (p k h * R j k l - p k l * R j k h) / D j k
    refine ⟨Sum.elim (fun j => R j j) u, Sum.elim V v, Sum.elim W w, ?_⟩
    intro i j k
    rw [split_sum p e he]
    change T i j k = (if j = k then R j j i else 0) + p k i * V k j + p j i * W j k + F j k i
    by_cases hjk : j = k
    · subst k
      have hd : D j j = 0 := by unfold D; ring
      simp [V, W, hd, R]
    rw [if_neg hjk, zero_add, ← sub_eq_iff_eq_add]
    apply reconstruct l h (p j) (p k) (R j k) (hp j k hjk) _ i
    intro b hbl hbh
    have hb := hu b j k hbl hbh hjk
    change Q b j k = D j k * F j k b - (p k h * F j k l - p k l * F j k h) * p j b -
      (p j l * F j k h - p j h * F j k l) * p k b at hb
    unfold R
    unfold Q D at hb
    linear_combination hb

end

section

variable {R R' A B : Type} [Fintype R] [Fintype R']

/-- Transport a configuration to any equivalent set of summand labels. -/
lemma relabel (f : R' ≃ R) (x : R → A → ℂ) (y z : R → B → ℂ)
    (hs : ∀ T : A → B → B → ℂ,
      ∃ u : R → A → ℂ, ∃ v : R → B → ℂ, ∃ w : R → B → ℂ,
        ∀ i j k, T i j k = ∑ t, (u t i * (y t j * z t k) +
          x t i * (v t j * z t k) + x t i * (y t j * w t k))) :
    ∀ T : A → B → B → ℂ,
      ∃ u : R' → A → ℂ, ∃ v : R' → B → ℂ, ∃ w : R' → B → ℂ,
        ∀ i j k, T i j k = ∑ t, (u t i * ((y ∘ f) t j * (z ∘ f) t k) +
          (x ∘ f) t i * (v t j * (z ∘ f) t k) + (x ∘ f) t i * ((y ∘ f) t j * w t k)) := by
  intro T
  obtain ⟨u, v, w, hu⟩ := hs T
  refine ⟨u ∘ f, v ∘ f, w ∘ f, ?_⟩
  intro i j k
  exact (hu i j k).trans (f.sum_comp (fun t => u t i * (y t j * z t k) +
    x t i * (v t j * z t k) + x t i * (y t j * w t k))).symm

lemma transpose_sides (x : R → A → ℂ) (y z : R → B → ℂ)
    (hs : ∀ T : A → B → B → ℂ,
      ∃ u : R → A → ℂ, ∃ v : R → B → ℂ, ∃ w : R → B → ℂ,
        ∀ i j k, T i j k = ∑ t, (u t i * (y t j * z t k) +
          x t i * (v t j * z t k) + x t i * (y t j * w t k))) :
    ∀ T : A → B → B → ℂ,
      ∃ u : R → A → ℂ, ∃ v : R → B → ℂ, ∃ w : R → B → ℂ,
        ∀ i j k, T i j k = ∑ t, (u t i * (z t j * y t k) +
          x t i * (v t j * y t k) + x t i * (z t j * w t k)) := by
  intro T
  obtain ⟨u, v, w, hu⟩ := hs (fun i j k => T i k j)
  refine ⟨u, w, v, ?_⟩
  intro i j k
  refine (hu i k j).trans (Finset.sum_congr rfl ?_)
  intro t _
  ring

/-- Multiplying all second factors by a common right inverse preserves
spanning. Only the elementary delta identity for the inverse is used. -/
lemma change_side [Fintype B] [DecidableEq B] (x : R → A → ℂ) (y z : R → B → ℂ)
    (M N : B → B → ℂ)
    (hn : ∀ j k, ∑ b, M j b * N b k = if j = k then 1 else 0)
    (hs : ∀ T : A → B → B → ℂ,
      ∃ u : R → A → ℂ, ∃ v : R → B → ℂ, ∃ w : R → B → ℂ,
        ∀ i j k, T i j k = ∑ t, (u t i * (y t j * z t k) +
          x t i * (v t j * z t k) + x t i * (y t j * w t k))) :
    ∀ T : A → B → B → ℂ,
      ∃ u : R → A → ℂ, ∃ v : R → B → ℂ, ∃ w : R → B → ℂ,
        ∀ i j k, T i j k = ∑ t, (u t i * ((fun t j => ∑ b, y t b * N b j) t j * z t k) +
          x t i * (v t j * z t k) + x t i * ((fun t j => ∑ b, y t b * N b j) t j * w t k)) := by
  intro T
  let G := fun i b k => ∑ c, T i c k * M c b
  obtain ⟨u, v, w, hu⟩ := hs G
  refine ⟨u, (fun t j => ∑ b, v t b * N b j), w, ?_⟩
  intro i j k
  have back : T i j k = ∑ b, G i b k * N b j := by
    simp only [G, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, hn, mul_ite]
  rw [back]
  simp only [hu, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  ring

end

section

open MvPolynomial

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H2.R3.lean#L23-L49 (via LTS Wiki)
lemma surjectivity_polynomial {I J V : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (M : Matrix I J (MvPolynomial V ℂ)) (x₀ : V → ℂ)
    (h₀ : Function.Surjective (M.map (eval x₀)).mulVec) :
    ∃ Q : MvPolynomial V ℂ, Q ≠ 0 ∧ ∀ x : V → ℂ,
      eval x Q ≠ 0 → Function.Surjective (M.map (eval x)).mulVec := by
  obtain ⟨B, hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h₀
  let D := M * B.map (C : ℂ →+* MvPolynomial V ℂ)
  have specialize (x : V → ℂ) : eval x D.det = (M.map (eval x) * B).det := by
    have hconst : (B.map (C : ℂ →+* MvPolynomial V ℂ)).map (eval x) = B := by
      ext i j
      simp [Matrix.map_apply]
    rw [RingHom.map_det, RingHom.mapMatrix_apply, show D = _ from rfl, Matrix.map_mul, hconst]
  have hvalue : eval x₀ D.det = 1 := by rw [specialize, hB, Matrix.det_one]
  refine ⟨D.det, ?_, ?_⟩
  · intro he
    rw [he, map_zero] at hvalue
    exact zero_ne_one hvalue
  · intro x hx
    rw [specialize] at hx
    have hprod : Function.Surjective (M.map (eval x) * B).mulVec :=
      Matrix.mulVec_surjective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hx))
    intro y
    obtain ⟨z, hz⟩ := hprod y
    refine ⟨B.mulVec z, ?_⟩
    rw [Matrix.mulVec_mulVec]
    exact hz

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H2.R3.lean#L51-L60 (via LTS Wiki)
lemma avoid_two {V : Type} {P Q : MvPolynomial V ℂ} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ∃ x : V → ℂ, eval x P ≠ 0 ∧ eval x Q ≠ 0 := by
  by_contra! h
  apply (mul_ne_zero hP hQ)
  apply MvPolynomial.funext
  intro x
  rw [map_mul, map_zero]
  by_cases hx : eval x P = 0
  · exact mul_eq_zero.mpr (Or.inl hx)
  · exact mul_eq_zero.mpr (Or.inr (h x hx))

/-- A common perturbation can avoid an arbitrary polynomial hypersurface
while preserving surjectivity of the tangent map. -/
lemma avoid_bad {A B R : Type} [Fintype A] [Fintype B] [Fintype R]
    [DecidableEq A] [DecidableEq B]
    (x : R → A → ℂ) (y z : R → B → ℂ)
    (hs : ∀ T : A → B → B → ℂ,
      ∃ u : R → A → ℂ, ∃ v : R → B → ℂ, ∃ w : R → B → ℂ,
        ∀ i j k, T i j k = ∑ t, (u t i * (y t j * z t k) +
          x t i * (v t j * z t k) + x t i * (y t j * w t k)))
    (P : MvPolynomial (R × (A ⊕ B ⊕ B)) ℂ) (hp : P ≠ 0) :
    ∃ f : R × (A ⊕ B ⊕ B) → ℂ, eval f P ≠ 0 ∧
      ∀ T : A → B → B → ℂ,
      ∃ u : R → A → ℂ, ∃ v : R → B → ℂ, ∃ w : R → B → ℂ,
        ∀ i j k, T i j k = ∑ t, (u t i * ((fun t j => f (t, .inr (.inl j))) t j * (fun t k => f (t, .inr (.inr k))) t k) +
          (fun t i => f (t, .inl i)) t i * (v t j * (fun t k => f (t, .inr (.inr k))) t k) + (fun t i => f (t, .inl i)) t i * ((fun t j => f (t, .inr (.inl j))) t j * w t k)) := by
  let I := A × B × B
  let J := R × (A ⊕ B ⊕ B)
  -- Use the block layout of the ancestor CriticalReduction.bounded_of_witness.
  let M : Matrix I J (MvPolynomial J ℂ) := fun (i,j,k) (t,s) =>
    match s with
    | .inl v => if v=i then X (t,.inr (.inl j)) * X (t,.inr (.inr k)) else 0
    | .inr (.inl v) => if v=j then X (t,.inl i) * X (t,.inr (.inr k)) else 0
    | .inr (.inr v) => if v=k then X (t,.inl i) * X (t,.inr (.inl j)) else 0
  have action (p q : J → ℂ) (i : A) (j k : B) :
      (M.map (eval p)).mulVec q (i,j,k) = ∑ t : R,
        (q (t,.inl i)*(p (t,.inr (.inl j))*p (t,.inr (.inr k))) +
         p (t,.inl i)*(q (t,.inr (.inl j))*p (t,.inr (.inr k))) +
         p (t,.inl i)*(p (t,.inr (.inl j))*q (t,.inr (.inr k)))) := by
    change (∑ s : J, eval p (M (i,j,k) s)*q s) = _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp [M, apply_ite, ite_mul, Finset.sum_ite_eq']
    ring
  let pack := fun (a : R → A → ℂ) (b c : R → B → ℂ) (q : J) =>
    q.2.elim (a q.1) (Sum.elim (b q.1) (c q.1))
  have surj : Function.Surjective (M.map (eval (pack x y z))).mulVec := by
    intro T
    obtain ⟨u,v,w,h⟩ := hs (fun i j k => T (i,j,k))
    refine ⟨pack u v w, ?_⟩
    funext ⟨i,j,k⟩
    rw [action]
    exact (h i j k).symm
  obtain ⟨Q,hQ,hgood⟩ := surjectivity_polynomial M _ surj
  obtain ⟨f,hf,hfQ⟩ := avoid_two hp hQ
  refine ⟨f,hf,?_⟩
  intro T
  obtain ⟨q,hq⟩ := hgood f hfQ (fun a => T a.1 a.2.1 a.2.2)
  refine ⟨fun t i => q (t,.inl i), fun t j => q (t,.inr (.inl j)),
    fun t k => q (t,.inr (.inr k)), ?_⟩
  intro i j k
  exact (congrFun hq (i,j,k)).symm.trans (action f q i j k)

end

section

open MvPolynomial

/-- Two invertible blocks supply changes of bases in the square factors,
and the pair minors give consistent pivots in the first factor. -/
lemma choose_chart {m : ℕ} {S A : Type} [Fintype S] [Fintype A] [DecidableEq A]
    (l h : A) (hlh : l ≠ h)
    (hs : ∃ x : Fin m ⊕ S → A → ℂ, ∃ y z : Fin m ⊕ S → Fin m → ℂ,
    ∀ T : A → Fin m → Fin m → ℂ,
      ∃ u : Fin m ⊕ S → A → ℂ, ∃ v : Fin m ⊕ S → Fin m → ℂ, ∃ w : Fin m ⊕ S → Fin m → ℂ,
        ∀ i j k, T i j k = ∑ t, (u t i * (y t j * z t k) +
          x t i * (v t j * z t k) + x t i * (y t j * w t k))) :
    ∃ x : Fin m ⊕ S → A → ℂ, ∃ y z : Fin m ⊕ S → Fin m → ℂ,
      (∀ j k : Fin m, j ≠ k →
        x (.inl j) l * x (.inl k) h - x (.inl j) h * x (.inl k) l ≠ 0) ∧
      (∃ N : Fin m → Fin m → ℂ, ∀ j k, ∑ b, y (.inl j) b * N b k = if j = k then 1 else 0) ∧
      (∃ N : Fin m → Fin m → ℂ, ∀ j k, ∑ b, z (.inl j) b * N b k = if j = k then 1 else 0) ∧
      ∀ T : A → Fin m → Fin m → ℂ,
      ∃ u : Fin m ⊕ S → A → ℂ, ∃ v : Fin m ⊕ S → Fin m → ℂ, ∃ w : Fin m ⊕ S → Fin m → ℂ,
        ∀ i j k, T i j k = ∑ t, (u t i * (y t j * z t k) +
          x t i * (v t j * z t k) + x t i * (y t j * w t k)) := by
  let V := (Fin m ⊕ S) × (A ⊕ Fin m ⊕ Fin m)
  let E := {q : Fin m × Fin m // q.1 ≠ q.2}
  let Y : Matrix (Fin m) (Fin m) (MvPolynomial V ℂ) :=
    fun j k => X (.inl j,.inr (.inl k))
  let Z : Matrix (Fin m) (Fin m) (MvPolynomial V ℂ) :=
    fun j k => X (.inl j,.inr (.inr k))
  let b : Fin m → A → MvPolynomial V ℂ := fun j i => X (.inl j,.inl i)
  let D := fun q : E => b q.val.1 l * b q.val.2 h - b q.val.1 h * b q.val.2 l
  let P := Y.det * Z.det * ∏ q : E, D q
  have good (f : V → ℂ) : eval f P ≠ 0 ↔
      (Y.map (eval f)).det ≠ 0 ∧ (Z.map (eval f)).det ≠ 0 ∧
      ∀ q : E, eval f (D q) ≠ 0 := by
    simp only [P, map_mul, map_prod, RingHom.map_det, RingHom.mapMatrix_apply,
      mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const, and_assoc]
  have hp : P ≠ 0 := by
    let f : V → ℂ := fun t => t.1.elim
      (fun j => t.2.elim (fun i => if i = l then 1 else (j.val : ℂ))
        (Sum.elim (fun k => if j = k then 1 else 0) (fun k => if j = k then 1 else 0)))
      (fun _ => 0)
    have hy : Y.map (eval f) = 1 := by
      ext j k
      change eval f (X (.inl j,.inr (.inl k))) = _
      rw [eval_X, Matrix.one_apply]
      rfl
    have hz : Z.map (eval f) = 1 := by
      ext j k
      change eval f (X (.inl j,.inr (.inr k))) = _
      rw [eval_X, Matrix.one_apply]
      rfl
    have hh : eval f P ≠ 0 := by
      rw [good, hy, hz, Matrix.det_one]
      refine ⟨one_ne_zero, one_ne_zero, ?_⟩
      rintro ⟨⟨j,k⟩, hjk⟩
      simp only [D, b, map_sub, map_mul, eval_X, f, Sum.elim_inl, if_true,
        if_neg hlh.symm, one_mul, mul_one]
      apply sub_ne_zero.mpr
      exact_mod_cast (show k.val ≠ j.val from fun he => hjk (Fin.ext he.symm))
    intro h0
    exact hh (by rw [h0, map_zero])
  obtain ⟨x,y,z,hs⟩ := hs
  obtain ⟨f,hf,ht⟩ := avoid_bad x y z hs P hp
  obtain ⟨hY,hZ,hD⟩ := (good f).mp hf
  have inv (M : Matrix (Fin m) (Fin m) ℂ) (hm : M.det ≠ 0) :
      ∃ N : Fin m → Fin m → ℂ, ∀ j k, ∑ b, M j b * N b k = if j = k then 1 else 0 := by
    obtain ⟨N,hN⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp
      (Matrix.mulVec_surjective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hm)))
    exact ⟨N, fun j k => by rw [← Matrix.mul_apply, hN, Matrix.one_apply]⟩
  refine ⟨fun t i => f (t,.inl i), fun t j => f (t,.inr (.inl j)),
    fun t k => f (t,.inr (.inr k)), ?_, ?_, ?_, ht⟩
  · intro j k hjk
    simpa only [D, b, map_mul, map_sub, eval_X] using hD ⟨(j,k),hjk⟩
  · obtain ⟨N,hN⟩ := inv _ hY
    refine ⟨N, fun j k => ?_⟩
    have eq (b : Fin m) : (Y.map (eval f)) j b = f (.inl j,.inr (.inl b)) :=
      eval_X _
    simpa only [eq] using hN j k
  · obtain ⟨N,hN⟩ := inv _ hZ
    refine ⟨N, fun j k => ?_⟩
    have eq (b : Fin m) : (Z.map (eval f)) j b = f (.inl j,.inr (.inr b)) :=
      eval_X _
    simpa only [eq] using hN j k

end

section

/-- The smaller linear system is equivalent to the original existence
problem. The choice of pivot coordinates can be fixed in advance. -/
theorem quotient_iff {a m r : ℕ} (l h : Fin a) (hlh : l ≠ h) (hmr : m ≤ r) :
    (∃ x : Fin r → Fin a → ℂ, ∃ y z : Fin r → Fin m → ℂ,
    ∀ T : Fin a → Fin m → Fin m → ℂ,
      ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin m → ℂ, ∃ w : Fin r → Fin m → ℂ,
        ∀ i j k, T i j k = ∑ t, (u t i * (y t j * z t k) +
          x t i * (v t j * z t k) + x t i * (y t j * w t k))) ↔
    (∃ p : Fin m → Fin a → ℂ, (∀ j k : Fin m, j ≠ k → p j l * p k h - p j h * p k l ≠ 0) ∧
    ∃ x : Fin (r - m) → Fin a → ℂ, ∃ y z : Fin (r - m) → Fin m → ℂ,
    ∀ T : Fin a → Fin m → Fin m → ℂ,
      ∃ u : Fin (r - m) → Fin a → ℂ, ∃ v w : Fin (r - m) → Fin m → ℂ,
        ∀ (i : Fin a) (j k : Fin m), i ≠ l → i ≠ h → j ≠ k →
          let F := fun b => ∑ t, (u t b * (y t j * z t k) +
            x t b * (v t j * z t k) + x t b * (y t j * w t k))
          T i j k = (p j l * p k h - p j h * p k l) * F i -
            (p k h * F l - p k l * F h) * p j i -
            (p j l * F h - p j h * F l) * p k i) := by
  let S := Fin (r - m)
  let f : (Fin m ⊕ S) ≃ Fin r :=
    Fintype.equivOfCardEq (by simp [S, Nat.add_sub_of_le hmr])
  let e := fun j k : Fin m => if j = k then (1 : ℂ) else 0
  have he : ∀ j k, e j k = if j = k then 1 else 0 := fun _ _ => rfl
  constructor
  · rintro ⟨x₀,y₀,z₀,h₀⟩
    obtain ⟨x,y,z,hx,⟨M,hM⟩,⟨N,hN⟩,ht⟩ := choose_chart (m := m) (S := S) l h hlh
      ⟨_, _, _, relabel f x₀ y₀ z₀ h₀⟩
    let p := fun j => x (.inl j)
    let X := fun t => x (.inr t)
    let Y := fun t j => ∑ b, y (.inr t) b * M b j
    let Z := fun t k => ∑ b, z (.inr t) b * N b k
    refine ⟨p,hx,X,Y,Z,(diagonal_iff p e he X Y Z l h hx).mp ?_⟩
    have t₁ := change_side x y z (fun j => y (.inl j)) M hM ht
    have eqY : (fun t j => ∑ b, y t b * M b j) = Sum.elim e Y := by
      funext t j
      cases t with
      | inl t => exact hM t j
      | inr t => rfl
    rw [eqY] at t₁
    have t₂ := change_side x z (Sum.elim e Y) (fun j => z (.inl j)) N hN
      (transpose_sides x _ _ t₁)
    have eqZ : (fun t k => ∑ b, z t b * N b k) = Sum.elim e Z := by
      funext t k
      cases t with
      | inl t => exact hN t k
      | inr t => rfl
    rw [eqZ] at t₂
    have eqX : Sum.elim p X = x := by
      funext t
      cases t <;> rfl
    rw [eqX]
    exact transpose_sides x _ _ t₂
  · rintro ⟨p,hp,x,y,z,ht⟩
    have full := (diagonal_iff p e he x y z l h hp).mpr ht
    exact ⟨_, _, _, relabel f.symm (Sum.elim p x) (Sum.elim e y) (Sum.elim e z) full⟩

end

section

/-- Splitting off m points removes exactly m times the expected number
of tangent directions per point. -/
lemma row_count {a m : ℕ} (ha : 3 ≤ a) (hm : a ≤ m) :
    a*m*m = (a+m+m-2)*m + (a-2)*m*(m-1) := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ha
  have h : 1 ≤ m := by omega
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show 3+u+(1+v)+(1+v)-2 = 3+u+v+v by omega,
    show 3+u-2 = 1+u by omega, show 1+v-1 = v by omega]
  ring

lemma remaining_rank {a m : ℕ} (ha : 3 ≤ a) (hm : a ≤ m) :
    a*m*m ⌈/⌉ (a+m+m-2) = m + ((a-2)*m*(m-1) ⌈/⌉ (a+m+m-2)) := by
  let d := a+m+m-2
  let n := (a-2)*m*(m-1)
  have hd : 0 < d := by unfold d; omega
  rw [row_count ha hm]
  change (d*m+n) ⌈/⌉ d = m + (n ⌈/⌉ d)
  let r := (d*m+n) ⌈/⌉ d
  have h₁ : d*m+n ≤ d*r := (ceilDiv_le_iff_le_mul hd).mp le_rfl
  have h₂ : n ≤ d*(n ⌈/⌉ d) := (ceilDiv_le_iff_le_mul hd).mp le_rfl
  have h₃ : m ≤ r := Nat.le_of_mul_le_mul_left ((Nat.le_add_right _ _).trans h₁) hd
  apply le_antisymm
  · rw [ceilDiv_le_iff_le_mul hd, mul_add]
    exact Nat.add_le_add_left h₂ _
  · have h₄ : n ⌈/⌉ d ≤ r - m := by
      rw [ceilDiv_le_iff_le_mul hd, Nat.mul_sub]
      omega
    change m + (n ⌈/⌉ d) ≤ r
    omega

/-- For fixed a the perfect formats lie among the divisors of a*(a-2)^2. -/
lemma perfect_divisor {a m : ℕ} (ha : 3 ≤ a) (hm : a ≤ m)
    (hn : (a+m+m-2) ∣ (a-2)*m*(m-1)) :
    (a+m+m-2) ∣ a*(a-2)^2 := by
  let d := a+m+m-2
  have he : d = a-2 + 2*m := by unfold d; omega
  have hv : d ∣ a*m*m := by
    rw [row_count ha hm]
    exact dvd_add (dvd_mul_right _ _) hn
  have eq : a*(a-2)^2 + 4*m*a*d = a*d*d + 4*(a*m*m) := by rw [he]; ring
  change d ∣ _
  rw [Nat.dvd_add_iff_left (show d ∣ 4*m*a*d from dvd_mul_left _ _), eq]
  exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right hv _)

end

/-- Exact dimension count. The denominator must divide a*(a-2)^2. -/
def H1 : Prop :=
  ∀ a m : ℕ, 3 ≤ a → a ≤ m → m < (a-1)*(m-1) →
    (∀ p : ℕ, (a,m,m) ≠ (3,2*p+1,2*p+1)) →
    a ≠ 5 → a ≠ 6 → (a,m) ≠ (7,8) →
    let d := a+m+m-2
    let n := (a-2)*m*(m-1)
    d ∣ n → d ∣ a*(a-2)^2 →
    let s := n ⌈/⌉ d
    ∀ l h : Fin a, l ≠ h →
    ∃ p : Fin m → Fin a → ℂ, (∀ j k : Fin m, j ≠ k → p j l * p k h - p j h * p k l ≠ 0) ∧
    ∃ x : Fin s → Fin a → ℂ, ∃ y z : Fin s → Fin m → ℂ,
    ∀ T : Fin a → Fin m → Fin m → ℂ,
      ∃ u : Fin s → Fin a → ℂ, ∃ v w : Fin s → Fin m → ℂ,
        ∀ (i : Fin a) (j k : Fin m), i ≠ l → i ≠ h → j ≠ k →
          let F := fun b => ∑ t, (u t b * (y t j * z t k) +
            x t b * (v t j * z t k) + x t b * (y t j * w t k))
          T i j k = (p j l * p k h - p j h * p k l) * F i -
            (p k h * F l - p k l * F h) * p j i -
            (p j l * F h - p j h * F l) * p k i

/-- Positive slack in the dimension count. -/
def H2 : Prop :=
  ∀ a m : ℕ, 3 ≤ a → a ≤ m → m < (a-1)*(m-1) →
    (∀ p : ℕ, (a,m,m) ≠ (3,2*p+1,2*p+1)) →
    a ≠ 5 → a ≠ 6 → (a,m) ≠ (7,8) →
    let d := a+m+m-2
    let n := (a-2)*m*(m-1)
    ¬ d ∣ n →
    let s := n ⌈/⌉ d
    ∀ l h : Fin a, l ≠ h →
    ∃ p : Fin m → Fin a → ℂ, (∀ j k : Fin m, j ≠ k → p j l * p k h - p j h * p k l ≠ 0) ∧
    ∃ x : Fin s → Fin a → ℂ, ∃ y z : Fin s → Fin m → ℂ,
    ∀ T : Fin a → Fin m → Fin m → ℂ,
      ∃ u : Fin s → Fin a → ℂ, ∃ v w : Fin s → Fin m → ℂ,
        ∀ (i : Fin a) (j k : Fin m), i ≠ l → i ≠ h → j ≠ k →
          let F := fun b => ∑ t, (u t b * (y t j * z t k) +
            x t b * (v t j * z t k) + x t b * (y t j * w t k))
          T i j k = (p j l * p k h - p j h * p k l) * F i -
            (p k h * F l - p k l * F h) * p j i -
            (p j l * F h - p j h * F l) * p k i

/-- Necessity of both smaller systems, including for any prescribed pair of pivots. -/
theorem necessary (orig : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro a m ha hm hc he h5 h6 h78 d n _ _ s l h hlh
    obtain ⟨x,y,z,ht⟩ := orig a m ha hm hc he h5 h6 h78
    have hr := remaining_rank ha hm
    have hmr : m ≤ a*m*m ⌈/⌉ (a+m+m-2) := by rw [hr]; omega
    have hq := (quotient_iff l h hlh hmr).mp
      ⟨fun t i => ((x t i).val : ℂ), fun t j => ((y t j).val : ℂ),
        fun t k => ((z t k).val : ℂ), ht⟩
    rw [hr, Nat.add_sub_cancel_left] at hq
    exact hq
  · intro a m ha hm hc he h5 h6 h78 d n _ s l h hlh
    obtain ⟨x,y,z,ht⟩ := orig a m ha hm hc he h5 h6 h78
    have hr := remaining_rank ha hm
    have hmr : m ≤ a*m*m ⌈/⌉ (a+m+m-2) := by rw [hr]; omega
    have hq := (quotient_iff l h hlh hmr).mp
      ⟨fun t i => ((x t i).val : ℂ), fun t j => ((y t j).val : ℂ),
        fun t k => ((z t k).val : ℂ), ht⟩
    rw [hr, Nat.add_sub_cancel_left] at hq
    exact hq

theorem main : H1 → H2 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ a m ha hm hc he h5 h6 h78 r D
  let l : Fin a := ⟨0, by omega⟩
  let h : Fin a := ⟨1, by omega⟩
  have hlh : l ≠ h := fun hh => zero_ne_one (congrArg Fin.val hh)
  have hr : r = m + ((a-2)*m*(m-1) ⌈/⌉ (a+m+m-2)) := remaining_rank ha hm
  have hmr : m ≤ r := by rw [hr]; omega
  apply CriticalReduction.bounded_of_witness (a := a) (b := m) (c := m) (r := r)
  apply (quotient_iff l h hlh hmr).mpr
  rw [hr, Nat.add_sub_cancel_left]
  by_cases hn : (a+m+m-2) ∣ (a-2)*m*(m-1)
  · exact h₁ a m ha hm hc he h5 h6 h78 hn (perfect_divisor ha hm hn) l h hlh
  · exact h₂ a m ha hm hc he h5 h6 h78 hn l h hlh

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R2
