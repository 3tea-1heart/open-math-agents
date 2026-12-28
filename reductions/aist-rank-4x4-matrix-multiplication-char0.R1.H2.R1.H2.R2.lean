import OMAReductions.R_aist_rank_4x4_matrix_multiplication_char0_R1_H2_R1

-- Reduction aist-rank-4x4-matrix-multiplication-char0.R1.H2.R1.H2.R2 of step aist-rank-4x4-matrix-multiplication-char0.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

/-!
Recovering sixteen products by solving linear equations

The input to H2 consists of 31 rational products. Each first factor has
one fixed coordinate, leaving 31 times (15 + 16) = 961 free scalars.
The remaining tests use rational matrices and a polynomial of degree 16.
This is a sufficient condition. It might miss formulas with repeated
directions or extra solutions to the linear system.

Write C for the 31 product columns followed by the sixteen output slices.
For a coordinate vector x, seek vectors z_a with z_p = x at p = (0,0)
and (C z_a)(c,d) = (C z_c)(a,d). The matrix K expresses these symmetries,
and E inserts the pivot block. The normal matrix has size 752 by 752.
The condition Eᵀ L = 1 implies K L = 0, so z_a = D_a x is a solution.
One can test candidates by sparse elimination without forming the inverse.

Put M = D_q for q = (3,3). On each of the 31 given columns, M acts
by the known scalar u_j(q). This leaves a 16 by 16 quotient Q to test.
If the resulting spectrum is simple and rational, the D_a commuting
with M preserve its eigenlines. On each eigenvector x write D_a x = t_a x.
The symmetry above yields (C x)(a,d) = t_a (C x)(p,d). Thus C maps a
whole eigenbasis to products. Their span contains the output slices.
The last argument converts that containment to the precise rank drop.

For a numerical control, the same construction with 32 retained products
recovered all 16 missing directions from the rational length 48 scheme
in arXiv:2603.18699, Table 1, after changing bases to separate the slopes.
The search for 31 products remains open.
-/

namespace OMA.R_aist_rank_4x4_matrix_multiplication_char0_R1_H2_R1_H2_R2
open Matrix Module

/-- The characteristic polynomial of a block triangular matrix has the roots of the
two diagonal blocks, with multiplicities. -/
def H1 : Prop :=
  ∀ (J K : Type) [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]
    (M : Matrix (J ⊕ K) (J ⊕ K) ℚ) (s : J → ℚ),
    Function.Injective s →
    (∀ i j, M i (Sum.inl j) = if i = Sum.inl j then s j else 0) →
    let Q := M.submatrix Sum.inr Sum.inr
    Q.charpoly.Splits → Q.charpoly.Separable → (∀ j, Q.charpoly.eval (s j) ≠ 0) →
      M.charpoly.Splits ∧ M.charpoly.Separable

/-- Find the normalized generators. All matrices, including the quotient on the
sixteen remaining coordinates, are determined by u and v. -/
def H2 : Prop :=
  ∃ u v : Fin 31 → Fin 4 × Fin 4 → ℚ,
    (∀ j, u j (0,0) = 1) ∧ Function.Injective (fun j => u j (3,3)) ∧
    let X := Fin 4 × Fin 4
    let I := Fin 31 ⊕ X
    let G : Matrix (X × X) (Fin 31) ℚ := Matrix.of fun r i => u i r.1 * v i r.2
    let T : Matrix (X × X) X ℚ := Matrix.of fun r k =>
      if r.1.2 = r.2.1 ∧ (r.1.1, r.2.2) = k then 1 else 0
    let C := Matrix.fromCols G T
    let K : Matrix (X × X × X) (X × I) ℚ :=
      Matrix.of fun r s => (if r.1 = s.1 then C (r.2.1,r.2.2) s.2 else 0) -
        (if r.2.1 = s.1 then C (r.1,r.2.2) s.2 else 0)
    let E : Matrix (X × I) I ℚ := Matrix.of fun s i => if ((0,0),i) = s then 1 else 0
    let L := (Kᵀ * K + E * Eᵀ)⁻¹ * E
    let D := fun a : X => Matrix.of fun i j : I => L (a,i) j
    let M := D (3,3)
    let Q := M.submatrix Sum.inr Sum.inr
    Eᵀ * L = 1 ∧ (∀ a, M * D a = D a * M) ∧ Q.charpoly.Splits ∧ Q.charpoly.Separable ∧
      ∀ j, Q.charpoly.eval (u j (3,3)) ≠ 0

/-- Distinct eigenvalues exhaust a space of the same dimension. Expanding in the
eigenvectors proves uniqueness of each eigenline. -/
lemma line_completion {I V : Type} [Fintype I] [AddCommGroup V] [Module ℚ V]
    {S : Submodule ℚ V} [FiniteDimensional ℚ S] (size : finrank ℚ S ≤ Fintype.card I)
    (D : V →ₗ[ℚ] V) (μ : I → ℚ) (inj : Function.Injective μ) (x : I → V)
    (mem : ∀ i, x i ∈ S) (ne : ∀ i, x i ≠ 0) (eig : ∀ i, D (x i) = μ i • x i) :
    Submodule.span ℚ (Set.range x) = S ∧
      ∀ i y, y ∈ S → D y = μ i • y → ∃ r : ℚ, y = r • x i := by
  classical
  have li : LinearIndependent ℚ x :=
    Module.End.eigenvectors_linearIndependent' D μ inj x
      (fun i => ⟨End.mem_eigenspace_iff.mpr (eig i), ne i⟩)
  have spans : Submodule.span ℚ (Set.range x) = S := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact mem i
    · rwa [finrank_span_eq_card li]
  refine ⟨spans, ?_⟩
  intro i y hy dy
  rw [← spans] at hy
  obtain ⟨w,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hy
  have z : ∑ j, (w j * μ j - μ i * w j) • x j = 0 := by
    simp only [map_sum, map_smul, eig, Finset.smul_sum, smul_smul] at dy
    simp only [sub_smul, Finset.sum_sub_distrib, dy, sub_self]
  have eq := Fintype.linearIndependent_iff.mp li _ z
  refine ⟨w i, Finset.sum_eq_single i ?_ (by simp)⟩
  intro j _ hji
  have hz : w j * (μ j - μ i) = 0 := by
    rw [mul_sub, mul_comm (w j) (μ i)]
    exact eq j
  simp [(mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr (inj.ne hji))]

/-- The pivot test rules out a singular normal matrix because the total inverse of a
singular matrix is zero. -/
lemma lift_invertible {U I : Type} [Fintype U] [Fintype I]
    [DecidableEq U] [DecidableEq I] [Nonempty I]
    (N : Matrix U U ℚ) (E : Matrix U I ℚ) (h : Eᵀ * (N⁻¹ * E) = 1) :
    IsUnit N.det := by
  by_contra bad
  rw [Matrix.nonsing_inv_apply_not_isUnit N bad, Matrix.zero_mul, Matrix.mul_zero] at h
  exact zero_ne_one h

/-- The normal equations and the pivot identity give Kᵀ K L = 0. Over the rationals
this forces K L = 0. -/
lemma normal_lift {U V I : Type} [Fintype U] [Fintype V] [Fintype I]
    [DecidableEq U] [DecidableEq I] [Nonempty I]
    (K : Matrix V U ℚ) (E : Matrix U I ℚ) :
    let N := Kᵀ * K + E * Eᵀ
    let L := N⁻¹ * E
    Eᵀ * L = 1 → K * L = 0 := by
  intro N L pivot
  have good : IsUnit N.det := lift_invertible N E pivot
  have step : (Kᵀ * K + E * Eᵀ) * L = E :=
    Matrix.mul_nonsing_inv_cancel_left N E good
  rw [Matrix.add_mul, Matrix.mul_assoc E Eᵀ L, pivot, Matrix.mul_one] at step
  apply (Matrix.conjTranspose_mul_self_mul_eq_zero K L).mp
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  exact add_right_cancel (step.trans (zero_add E).symm)

/-- Read the pivot and symmetry identities on each block of the
lift. -/
lemma extract_blocks {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
    [DecidableEq X] [DecidableEq I] [Nonempty I]
    (p : X) (C : Matrix (X × Y) I ℚ) :
    let K : Matrix (X × X × Y) (X × I) ℚ :=
      Matrix.of fun r s => (if r.1 = s.1 then C (r.2.1,r.2.2) s.2 else 0) -
        (if r.2.1 = s.1 then C (r.1,r.2.2) s.2 else 0)
    let E : Matrix (X × I) I ℚ :=
      Matrix.of fun s i => if (p,i) = s then 1 else 0
    let L := (Kᵀ * K + E * Eᵀ)⁻¹ * E
    let D := fun a : X => Matrix.of fun i j : I => L (a,i) j
    Eᵀ * L = 1 →
    D p = 1 ∧ (∀ a c d i, (C * D a) (c,d) i = (C * D c) (a,d) i) := by
  intro K E L D pivot
  have zero : K * L = 0 := normal_lift K E pivot
  constructor
  · have ep : Eᵀ * L = D p := by
      ext i j
      simp [Matrix.mul_apply, Matrix.transpose_apply, E, D, ite_mul]
    exact ep.symm.trans pivot
  · intro a c d i
    have z := congrArg (fun m : Matrix (X × X × Y) I ℚ => m (a,c,d) i) zero
    apply sub_eq_zero.mp
    simpa only [Matrix.mul_apply, K, Matrix.of_apply, sub_mul, ite_mul, zero_mul,
      Finset.sum_sub_distrib, Fintype.sum_prod_type, ← Finset.ite_sum_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Matrix.zero_apply, D] using z

/-- For a known product the lifted column is explicit. Uniqueness fixes the entire
column of every D_a. -/
lemma pin_columns {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I]
    [DecidableEq X] [DecidableEq I] [Nonempty I]
    (p : X) (C : Matrix (X × Y) I ℚ) (f : J → I)
    (u : J → X → ℚ) (v : J → Y → ℚ)
    (factor : ∀ j a b, C (a,b) (f j) = u j a * v j b)
    (un : ∀ j, u j p = 1) :
    let K : Matrix (X × X × Y) (X × I) ℚ :=
      Matrix.of fun r s => (if r.1 = s.1 then C (r.2.1,r.2.2) s.2 else 0) -
        (if r.2.1 = s.1 then C (r.1,r.2.2) s.2 else 0)
    let E : Matrix (X × I) I ℚ :=
      Matrix.of fun s i => if (p,i) = s then 1 else 0
    let L := (Kᵀ * K + E * Eᵀ)⁻¹ * E
    Eᵀ * L = 1 → ∀ a i j, L (a,i) (f j) = if i = f j then u j a else 0 := by
  intro K E L hp
  let N := Kᵀ * K + E * Eᵀ
  have good : IsUnit N.det := lift_invertible N E hp
  let W : Matrix (X × I) J ℚ := Matrix.of fun r j =>
    if r.2 = f j then u j r.1 else 0
  have kw : K * W = 0 := by
    ext ⟨a,c,d⟩ j
    simp only [Matrix.mul_apply, K, W, Matrix.of_apply, Fintype.sum_prod_type,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_mul, ite_mul,
      zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Matrix.zero_apply, factor]
    ring
  have ew : Eᵀ * W = Matrix.of fun i j => if i = f j then (1 : ℚ) else 0 := by
    ext i j
    simp [E, Matrix.mul_apply, ite_mul]
    simp [W,un]
  have wl : W = L * (Eᵀ * W) := by
    calc
      W = N⁻¹ * (N * W) := (Matrix.nonsing_inv_mul_cancel_left N W good).symm
      _ = _ := by
        rw [show N * W = E * (Eᵀ * W) by
          rw [show N = Kᵀ * K + E * Eᵀ from rfl, Matrix.add_mul, Matrix.mul_assoc,
            kw, Matrix.mul_zero, zero_add, Matrix.mul_assoc], ← Matrix.mul_assoc]
  rw [ew] at wl
  intro a i j
  have e := congrArg (fun Z => Z (a,i) j) wl.symm
  simpa [Matrix.mul_apply, mul_ite, W] using e

/-- Enumerate the distinct rational roots and choose a nonzero eigenvector for each
one. -/
lemma rational_spectrum (I : Type) [Fintype I] [DecidableEq I] (M : Matrix I I ℚ)
    (hs : M.charpoly.Splits) (ht : M.charpoly.Separable) :
    ∃ μ : I → ℚ, Function.Injective μ ∧
      ∀ i, ∃ x : I → ℚ, x ≠ 0 ∧ M *ᵥ x = μ i • x := by
  let R := M.charpoly.rootSet ℚ
  have count : Fintype.card R = Fintype.card I := by
    rw [← M.charpoly_natDegree_eq_dim]
    apply Polynomial.card_rootSet_eq_natDegree ht
    simpa using hs
  let e : I ≃ R := Fintype.equivOfCardEq count.symm
  refine ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective, ?_⟩
  intro i
  have h : Module.End.HasEigenvalue M.mulVecLin (e i).val := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_mulVecLin]
    have mem := (e i).property
    exact (Polynomial.mem_rootSet.mp mem).2
  obtain ⟨x,hx,hne⟩ := h.exists_hasEigenvector
  exact ⟨x,hne, Module.End.mem_eigenspace_iff.mp hx⟩

/-- Commuting with the chosen block forces every other block to act by scalars on its
eigenvectors. Row symmetry turns the images into products. -/
lemma products_from_spectrum {X Y I : Type} [Fintype I] [DecidableEq I]
    (C : Matrix (X × Y) I ℚ) (D : X → Matrix I I ℚ) (p q : X)
    (pivot : D p = 1)
    (swap : ∀ a c d i, (C * D a) (c,d) i = (C * D c) (a,d) i)
    (comm : ∀ a, D q * D a = D a * D q)
    (simple : ∃ μ : I → ℚ, Function.Injective μ ∧
        ∀ i, ∃ x : I → ℚ, x ≠ 0 ∧ (D q) *ᵥ x = μ i • x) :
    ∃ u : I → X → ℚ, ∃ v : I → Y → ℚ,
      Submodule.span ℚ (Set.range fun i (r : X × Y) => u i r.1 * v i r.2) =
        C.mulVecLin.range := by
  obtain ⟨μ,inj,vec⟩ := simple
  choose x nz eigen using vec
  obtain ⟨spans,lines⟩ := line_completion (S := ⊤) (by simp) (D q).mulVecLin μ inj x
    (fun _ => Submodule.mem_top) nz eigen
  have stable (i : I) (a : X) : ∃ t : ℚ, D a *ᵥ x i = t • x i := by
    apply lines i _ Submodule.mem_top
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, comm a,
        ← Matrix.mulVec_mulVec, eigen, Matrix.mulVec_smul]
  choose u hu using stable
  let v (i : I) (d : Y) := (C *ᵥ x i) (p,d)
  have factor : (fun i (r : X × Y) => u i r.1 * v i r.2) = C.mulVecLin ∘ x := by
    funext i r
    obtain ⟨a,d⟩ := r
    have eq : (C * D a) (p,d) = C (a,d) := by
      funext j
      rw [swap a p, pivot, Matrix.mul_one]
    change u i a * (C *ᵥ x i) (p,d) = (C *ᵥ x i) (a,d)
    calc
      _ = (C *ᵥ (D a *ᵥ x i)) (p,d) := by rw [hu, Matrix.mulVec_smul]; rfl
      _ = _ := by rw [Matrix.mulVec_mulVec]; simp only [Matrix.mulVec, eq]
  refine ⟨u,v,?_⟩
  rw [factor, Set.range_comp, ← Submodule.map_span, spans, ← LinearMap.range_eq_map]

section Pivot

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq K]

/-- Adding the target columns to A gives the direct sum of the projected image and
the target image. -/
lemma pivot_span (A : Matrix I J ℚ) (T : Matrix I K ℚ) (P : Matrix K I ℚ)
    (left : P * T = 1) :
    finrank ℚ ↥(A.mulVecLin.range ⊔ T.mulVecLin.range) =
      ((1 - T * P) * A).rank + Fintype.card K := by
  let B := (1 - T * P) * A
  have hB (v : J → ℚ) : B.mulVecLin v = A.mulVecLin v - T.mulVecLin (P.mulVecLin (A.mulVecLin v)) := by
    simp only [B, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc, Matrix.sub_mulVec]
  have same : A.mulVecLin.range ⊔ T.mulVecLin.range = B.mulVecLin.range ⊔ T.mulVecLin.range := by
    apply le_antisymm
    · refine sup_le ?_ le_sup_right
      rintro _ ⟨v,rfl⟩
      exact Submodule.mem_sup.mpr ⟨_, ⟨v,rfl⟩, _, ⟨P.mulVecLin (A.mulVecLin v), rfl⟩,
        by rw [hB, sub_add_cancel]⟩
    · refine sup_le ?_ le_sup_right
      rintro _ ⟨v,rfl⟩
      rw [hB]
      exact sub_mem (le_sup_left (a := A.mulVecLin.range) (b := T.mulVecLin.range) ⟨v,rfl⟩)
        (le_sup_right (a := A.mulVecLin.range) (b := T.mulVecLin.range) ⟨_,rfl⟩)
  have van : P * B = 0 := by
    simp only [B, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, left,
      Matrix.one_mul, sub_self, Matrix.zero_mul]
  have disj : B.mulVecLin.range ⊓ T.mulVecLin.range = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨⟨v, rfl⟩, ⟨u, hu⟩⟩
    have z := congrArg P.mulVecLin hu
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, left, Matrix.one_mulVec, van,
      Matrix.zero_mulVec] at z
    rw [← hu, z, map_zero]
    exact zero_mem _
  have full : T.rank = Fintype.card K := by
    refine le_antisymm T.rank_le_card_width ?_
    simpa only [left, Matrix.rank_one] using Matrix.rank_mul_le_right P T
  rw [same]
  have dim := Submodule.finrank_sup_add_finrank_inf_eq B.mulVecLin.range T.mulVecLin.range
  rw [disj, finrank_bot, add_zero] at dim
  change _ = B.rank + Fintype.card K
  rw [← full]
  exact dim

/-- The dimension of the sum stays unchanged exactly when the target image is
contained in the input span. -/
lemma pivot_span_drop (A : Matrix I J ℚ) (T : Matrix I K ℚ) (P : Matrix K I ℚ)
    (left : P * T = 1) :
    A.rank = ((1 - T * P) * A).rank + Fintype.card K ↔
      T.mulVecLin.range ≤ A.mulVecLin.range := by
  rw [← pivot_span _ _ _ left]
  change finrank ℚ A.mulVecLin.range = _ ↔ _
  constructor
  · intro h
    exact sup_eq_left.mp (Submodule.eq_of_le_of_finrank_eq le_sup_left h).symm
  · intro h
    rw [sup_eq_left.mpr h]

end Pivot

/-- Use the output order (row, column). The inner index o selects one row of each
output slice. -/
lemma product_drop {n : ℕ} {J : Type} [Fintype J] (o : Fin n)
    (u v : J → Fin n × Fin n → ℚ)
    (cover : ∀ k : Fin n × Fin n, (fun r : (Fin n × Fin n) × (Fin n × Fin n) =>
      if r.1.2 = r.2.1 ∧ (r.1.1, r.2.2) = k then (1 : ℚ) else 0) ∈
      Submodule.span ℚ (Set.range fun j (r : (Fin n × Fin n) × (Fin n × Fin n)) =>
        u j r.1 * v j r.2)) :
    let A : Matrix ((Fin n × Fin n) × (Fin n × Fin n)) J ℚ :=
      Matrix.of fun r j => u j r.1 * v j r.2
    let B : Matrix ((Fin n × Fin n) × (Fin n × Fin n)) J ℚ :=
      Matrix.of fun r j => A r j -
        if r.1.2 = r.2.1 then A ((r.1.1, o), (o, r.2.2)) j else 0
    A.rank = B.rank + n * n := by
  intro A B
  let T : Matrix ((Fin n × Fin n) × (Fin n × Fin n)) (Fin n × Fin n) ℚ :=
    Matrix.of fun r k => if r.1.2 = r.2.1 ∧ (r.1.1, r.2.2) = k then 1 else 0
  let P : Matrix (Fin n × Fin n) ((Fin n × Fin n) × (Fin n × Fin n)) ℚ :=
    Matrix.of fun k r => if r = ((k.1,o),(o,k.2)) then 1 else 0
  have split : P * T = 1 := by
    ext k l
    simp [Matrix.mul_apply, P, ite_mul, Matrix.one_apply]
    simp [T]
  have pa (k : Fin n × Fin n) (j : J) : (P * A) k j = A ((k.1,o),(o,k.2)) j := by
    simp [Matrix.mul_apply, P, ite_mul]
  have proj : (1 - T * P) * A = B := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    ext r j
    rw [Matrix.sub_apply, Matrix.mul_apply]
    by_cases h : r.1.2 = r.2.1
    · simp only [T, Matrix.of_apply, h, true_and, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, pa]
      simp [B,h]
    · simp [T,h,B]
  have incl : T.mulVecLin.range ≤ A.mulVecLin.range := by
    rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact cover k
  simpa only [proj, Fintype.card_prod, Fintype.card_fin] using
    (pivot_span_drop A T P split).mpr incl

/-- Apply the spectral criterion to the quotient after the known products have
supplied their eigenvalues. -/
lemma compressed_test {X Y J B : Type}
    [Fintype J] [Fintype B] [DecidableEq J] [DecidableEq B]
    (spectral : H1) (p q : X)
    (C : Matrix (X × Y) (J ⊕ B) ℚ)
    (u : J → X → ℚ) (inj : Function.Injective (fun j => u j q))
    (L : Matrix (X × (J ⊕ B)) (J ⊕ B) ℚ)
    (pin : ∀ a i j, L (a,i) (Sum.inl j) = if i = Sum.inl j then u j a else 0) :
    let D := fun a : X => Matrix.of fun i j : J ⊕ B => L (a,i) j
    let M := D q
    let Q := M.submatrix Sum.inr Sum.inr
    D p = 1 → (∀ a c d i, (C * D a) (c,d) i = (C * D c) (a,d) i) →
    (∀ a, M * D a = D a * M) → Q.charpoly.Splits → Q.charpoly.Separable →
    (∀ j, Q.charpoly.eval (u j q) ≠ 0) →
    ∃ U : J ⊕ B → X → ℚ, ∃ V : J ⊕ B → Y → ℚ,
      Submodule.span ℚ (Set.range fun i (r : X × Y) => U i r.1 * V i r.2) =
        C.mulVecLin.range := by
  intro D M Q base swap comm sq tq avoid
  obtain ⟨splits,sep⟩ := spectral J B M (fun j => u j q) inj (pin q) sq tq avoid
  exact products_from_spectrum C D p q base swap comm (rational_spectrum _ M splits sep)


theorem main : H1 → H2 → OMA.R_aist_rank_4x4_matrix_multiplication_char0_R1_H2_R1.H2 := by
  intro spectral seeds
  obtain ⟨u,v,un,inj,h⟩ := seeds
  let X := Fin 4 × Fin 4
  let I := Fin 31 ⊕ X
  let G : Matrix (X × X) (Fin 31) ℚ := Matrix.of fun r i => u i r.1 * v i r.2
  let T : Matrix (X × X) X ℚ := Matrix.of fun r k =>
    if r.1.2 = r.2.1 ∧ (r.1.1, r.2.2) = k then 1 else 0
  let C := Matrix.fromCols G T
  let K : Matrix (X × X × X) (X × I) ℚ :=
    Matrix.of fun r s => (if r.1 = s.1 then C (r.2.1,r.2.2) s.2 else 0) -
      (if r.2.1 = s.1 then C (r.1,r.2.2) s.2 else 0)
  let E : Matrix (X × I) I ℚ := Matrix.of fun s i => if ((0,0),i) = s then 1 else 0
  let L := (Kᵀ * K + E * Eᵀ)⁻¹ * E
  let D := fun a : X => Matrix.of fun i j : I => L (a,i) j
  let M := D (3,3)
  let Q := M.submatrix Sum.inr Sum.inr
  change Eᵀ * L = 1 ∧ (∀ a, M * D a = D a * M) ∧ Q.charpoly.Splits ∧
    Q.charpoly.Separable ∧ (∀ j, Q.charpoly.eval (u j (3,3)) ≠ 0) at h
  obtain ⟨hp,comm,sq,tq,avoid⟩ := h
  obtain ⟨base,swap⟩ := extract_blocks (0,0) C hp
  obtain ⟨U,V,spans⟩ := compressed_test spectral (0,0) (3,3) C u inj L
    (pin_columns (0,0) C Sum.inl u v (fun _ _ _ => rfl) un hp) base swap comm sq tq avoid
  let e : Fin 47 ≃ I := (Fintype.equivFinOfCardEq (α := I) (n := 47) (by decide)).symm
  refine ⟨fun i a b => U (e i) (a,b), fun i a b => V (e i) (a,b), ?_⟩
  apply product_drop (0 : Fin 4) (U ∘ e) (V ∘ e)
  intro k
  have hit : T.col k ∈ C.mulVecLin.range := by
    rw [Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨Sum.inr k, rfl⟩
  rw [← spans] at hit
  refine Submodule.span_mono ?_ hit
  rintro _ ⟨i,rfl⟩
  exact ⟨e.symm i, by simp; rfl⟩

end OMA.R_aist_rank_4x4_matrix_multiplication_char0_R1_H2_R1_H2_R2
