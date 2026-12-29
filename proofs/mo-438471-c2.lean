import OMAStatements.S_mo_438471_c2
open Matrix
open scoped MatrixOrder
namespace OMA.P_mo_438471_c2
variable {m : Type} [Fintype m] [DecidableEq m]

lemma sq_posDef {A : Matrix m m ℝ} (h : A.PosDef) : (CFC.sqrt A).PosDef := by
  have h0 : (CFC.sqrt A).PosSemidef := Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)
  refine h0.posDef_iff_isUnit.2 ?_
  have h1 := CFC.sqrt_mul_sqrt_self A (Matrix.nonneg_iff_posSemidef.2 h.posSemidef)
  exact isUnit_of_mul_isUnit_left (h1 ▸ h.isUnit)

lemma sq_mul {A : Matrix m m ℝ} (h : A.PosDef) : CFC.sqrt A * CFC.sqrt A = A :=
  CFC.sqrt_mul_sqrt_self A (Matrix.nonneg_iff_posSemidef.2 h.posSemidef)

lemma sq_uniq {A B : Matrix m m ℝ} (h : B * B = A) (hB : B.PosDef) : CFC.sqrt A = B :=
  CFC.sqrt_unique h (Matrix.nonneg_iff_posSemidef.2 hB.posSemidef)

lemma sq_cont {X : Type*} [TopologicalSpace X] {f : X → Matrix m m ℝ} (hf : Continuous f)
    (h : ∀ x, (f x).PosDef) : Continuous fun x => CFC.sqrt (f x) := by
  have : ContinuousOn (CFC.sqrt : Matrix m m ℝ → _) {a | 0 ≤ a} := by
    open scoped Matrix.Norms.L2Operator in
    exact CFC.continuousOn_sqrt
  exact this.comp_continuous hf fun x => Matrix.nonneg_iff_posSemidef.2 (h x).posSemidef

lemma inv_cont {X : Type*} [TopologicalSpace X] {f : X → Matrix m m ℝ} (hf : Continuous f)
    (h : ∀ x, IsUnit (f x)) : Continuous fun x => (f x)⁻¹ := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  refine Continuous.smul (Continuous.inv₀ hf.matrix_det fun x => ?_) hf.matrix_adjugate
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (h x)).ne_zero

lemma sq_comm {A B : Matrix m m ℝ} (h : A.PosDef) (hc : Commute A B) :
    Commute (CFC.sqrt A) B := by

  exact hc.cfcₙ_nnreal _

lemma symm_of {A : Matrix m m ℝ} (h : A.PosDef) : Aᵀ = A := by
  have := h.isHermitian
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this

lemma gram {A : Matrix m m ℝ} (h : IsUnit A) : (A * Aᵀ).PosDef := by
  have := Matrix.PosDef.mul_conjTranspose_self A (Matrix.vecMul_injective_of_isUnit h)
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this

/-- uniqueness of the polar decomposition, in the form that is needed -/
lemma polar {S K : Matrix m m ℝ} (hS : S.PosDef) (hK : Kᵀ * K = 1)
    (hO : (S * K * S)ᵀ * (S * K * S) = 1) : S * K * S = K := by
  have hK' : K * Kᵀ = 1 := mul_eq_one_comm.1 hK
  have hSs := symm_of hS
  have hu : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det _).1 hS.isUnit
  have hKu : IsUnit K := IsUnit.of_mul_eq_one _ hK'
  have hKtu : IsUnit Kᵀ := IsUnit.of_mul_eq_one _ hK
  have hP : (Kᵀ * S * K).PosDef := by
    have := (hKu.posDef_star_left_conjugate_iff (x := S)).2 hS
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have e1 : S * (Kᵀ * (S * S) * K) * S = 1 := by
    rw [← hO]; simp only [Matrix.transpose_mul, hSs, Matrix.mul_assoc]
  have e2 : (Kᵀ * S * K) * (Kᵀ * S * K) = S⁻¹ * S⁻¹ := by
    calc _ = Kᵀ * S * (K * Kᵀ) * S * K := by simp only [Matrix.mul_assoc]
      _ = Kᵀ * (S * S) * K := by rw [hK']; simp only [Matrix.mul_assoc, Matrix.mul_one, Matrix.one_mul]
      _ = (S⁻¹ * S) * (Kᵀ * (S * S) * K) * (S * S⁻¹) := by
          rw [Matrix.nonsing_inv_mul _ hu, Matrix.mul_nonsing_inv _ hu]; simp
      _ = S⁻¹ * (S * (Kᵀ * (S * S) * K) * S) * S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [e1, Matrix.mul_one]
  have e3 : Kᵀ * S * K = S⁻¹ := (sq_uniq e2 hP).symm.trans (sq_uniq rfl hS.inv)
  calc S * K * S = (K * Kᵀ) * S * K * S := by rw [hK', Matrix.one_mul]
    _ = K * (Kᵀ * S * K) * S := by simp only [Matrix.mul_assoc]
    _ = K := by rw [e3, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]

variable (J : Matrix m m ℝ)

/-- the skew form of g -/
def frm (g : Matrix m m ℝ) := g * J * gᵀ
noncomputable def P (g : Matrix m m ℝ) := CFC.sqrt (frm J g * (frm J g)ᵀ)
noncomputable def T (g : Matrix m m ℝ) := CFC.sqrt (P J g)
noncomputable def r (g : Matrix m m ℝ) := (T J g)⁻¹ * g
noncomputable def S (g : Matrix m m ℝ) := CFC.sqrt (r J g * (r J g)ᵀ)
noncomputable def k (g : Matrix m m ℝ) := (S J g)⁻¹ * r J g

variable {J} (h1 : Jᵀ = -J) (h2 : Jᵀ * J = 1) {g : Matrix m m ℝ} (hg : IsUnit g)
include h2 hg

lemma frm_unit : IsUnit (frm J g) :=
  (hg.mul (IsUnit.of_mul_eq_one_right _ h2)).mul ((Matrix.isUnit_transpose g).2 hg)
lemma P_pos : (P J g).PosDef := sq_posDef (gram (frm_unit h2 hg))
lemma T_pos : (T J g).PosDef := sq_posDef (P_pos h2 hg)
lemma r_unit : IsUnit (r J g) := (T_pos h2 hg).inv.isUnit.mul hg
lemma S_pos : (S J g).PosDef := sq_posDef (gram (r_unit h2 hg))
lemma k_orth : k J g * (k J g)ᵀ = 1 := by
  have hS := S_pos h2 hg
  have hu : IsUnit (S J g).det := (Matrix.isUnit_iff_isUnit_det _).1 hS.isUnit
  have e : S J g * S J g = r J g * (r J g)ᵀ := sq_mul (gram (r_unit h2 hg))
  calc _ = (S J g)⁻¹ * (r J g * (r J g)ᵀ) * (S J g)⁻¹ := by
        rw [k, Matrix.transpose_mul, symm_of hS.inv]; simp only [Matrix.mul_assoc]
    _ = ((S J g)⁻¹ * S J g) * (S J g * (S J g)⁻¹) := by rw [← e]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.nonsing_inv_mul _ hu, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]

lemma r_eq : r J g = S J g * k J g := by
  have hu : IsUnit (S J g).det := (Matrix.isUnit_iff_isUnit_det _).1 (S_pos h2 hg).isUnit
  rw [k, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]

include h1

lemma r_orth : (frm J (r J g))ᵀ * frm J (r J g) = 1 := by
  have hT := T_pos h2 hg
  have hP := P_pos h2 hg
  have hTT : T J g * T J g = P J g := sq_mul hP
  have hPP : P J g * P J g = frm J g * (frm J g)ᵀ := sq_mul (gram (frm_unit h2 hg))
  have hsk : (frm J g)ᵀ = - frm J g := by
    simp [frm, Matrix.transpose_mul, h1, Matrix.mul_assoc]
  have hc1 : Commute (P J g) (frm J g) := by
    refine sq_comm (gram (frm_unit h2 hg)) ?_
    rw [hsk]; simp [Commute, SemiconjBy, Matrix.mul_assoc]
  have hc : Commute (T J g) (frm J g) := sq_comm hP hc1
  have hu : IsUnit (T J g).det := (Matrix.isUnit_iff_isUnit_det _).1 hT.isUnit
  have hci : (T J g)⁻¹ * frm J g = frm J g * (T J g)⁻¹ := by
    calc _ = (T J g)⁻¹ * (frm J g * T J g) * (T J g)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
      _ = _ := by rw [← hc.eq, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  have e0 : frm J (r J g) = (T J g)⁻¹ * frm J g * (T J g)⁻¹ := by
    simp only [frm, r, Matrix.transpose_mul, symm_of hT.inv, Matrix.mul_assoc]
  have hq : frm J g * frm J g = -(P J g * P J g) := by rw [hPP, hsk]; simp
  generalize T J g = t at *
  generalize frm J g = a at *
  have hti : t⁻¹ * t = 1 := Matrix.nonsing_inv_mul _ hu
  have hti' : t * t⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have e1 : frm J (r J g) = a * (t⁻¹ * t⁻¹) := by rw [e0, hci, Matrix.mul_assoc]
  have e2 : (frm J (r J g))ᵀ = -(t⁻¹ * t⁻¹ * a) := by
    rw [e1, Matrix.transpose_mul, hsk, Matrix.transpose_mul, symm_of hT.inv]; simp
  rw [e2, e1]
  calc _ = -(t⁻¹ * t⁻¹ * (a * a) * (t⁻¹ * t⁻¹)) := by simp only [Matrix.neg_mul, Matrix.mul_assoc]
    _ = t⁻¹ * (t⁻¹ * t) * t * (t * (t * t⁻¹) * t⁻¹) := by
        rw [hq, ← hTT]; simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    _ = 1 := by rw [hti, hti']; simp [hti, hti']

lemma k_frm : frm J (k J g) = frm J (r J g) := by
  have hS := S_pos h2 hg
  have hk := k_orth h2 hg
  have hk' : (k J g)ᵀ * k J g = 1 := mul_eq_one_comm.1 hk
  have e : frm J (r J g) = S J g * frm J (k J g) * S J g := by
    conv_lhs => rw [r_eq h2 hg]
    simp only [frm, Matrix.transpose_mul, symm_of hS, Matrix.mul_assoc]
  have ho := r_orth h1 h2 hg
  rw [e] at ho ⊢
  refine (polar hS ?_ ho).symm
  calc _ = k J g * (Jᵀ * ((k J g)ᵀ * k J g) * J) * (k J g)ᵀ := by
        simp only [frm, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = 1 := by rw [hk', Matrix.mul_one, h2, Matrix.mul_one, hk]

omit h1 h2 hg in
lemma frm_mul {h : Matrix m m ℝ} (hh : h * J * hᵀ = J) : frm J (g * h) = frm J g := by
  calc _ = g * (h * J * hᵀ) * gᵀ := by simp only [frm, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = _ := by rw [hh]; rfl

omit h1 h2 hg in
lemma T_mul {h : Matrix m m ℝ} (hh : h * J * hᵀ = J) : T J (g * h) = T J g := by
  rw [T, P, frm_mul hh]; rfl

omit h1 h2 hg in
lemma r_mul {h : Matrix m m ℝ} (hh : h * J * hᵀ = J) : r J (g * h) = r J g * h := by
  rw [r, T_mul hh, r, Matrix.mul_assoc]

omit h1 h2 hg in
lemma sqrt_one' : CFC.sqrt (1 : Matrix m m ℝ) = 1 := sq_uniq (by simp) Matrix.PosDef.one

omit h1 hg in
lemma T_orth (ho : g * gᵀ = 1) : T J g = 1 := by
  have ho' : gᵀ * g = 1 := mul_eq_one_comm.1 ho
  have h2' : J * Jᵀ = 1 := mul_eq_one_comm.1 h2
  have : frm J g * (frm J g)ᵀ = 1 := by
    calc _ = g * (J * (gᵀ * g) * Jᵀ) * gᵀ := by
          simp only [frm, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = 1 := by rw [ho', Matrix.mul_one, h2', Matrix.mul_one, ho]
  rw [T, P, this, sqrt_one', sqrt_one']

omit h1 hg in
lemma k_of_orth (ho : g * gᵀ = 1) : k J g = g := by
  have hr : r J g = g := by rw [r, T_orth h2 ho]; simp
  rw [k, S, hr, ho, sqrt_one']; simp

omit h1 h2 hg in
lemma T_cont (h2 : Jᵀ * J = 1) : Continuous fun g : GL m ℝ => T J g.1 := by
  have c0 : Continuous fun g : GL m ℝ => frm J g.1 :=
    (Units.continuous_val.matrix_mul continuous_const).matrix_mul Units.continuous_val.matrix_transpose
  exact sq_cont (sq_cont (c0.matrix_mul c0.matrix_transpose) fun g => gram (frm_unit h2 g.isUnit))
    fun g => P_pos h2 g.isUnit

omit h1 h2 hg in
lemma k_cont (h2 : Jᵀ * J = 1) : Continuous fun g : GL m ℝ => k J g.1 := by
  have c1 : Continuous fun g : GL m ℝ => r J g.1 :=
    (inv_cont (T_cont h2) fun g => (T_pos h2 g.isUnit).isUnit).matrix_mul Units.continuous_val
  exact (inv_cont (sq_cont (c1.matrix_mul c1.matrix_transpose) fun g => gram (r_unit h2 g.isUnit))
    fun g => (S_pos h2 g.isUnit).isUnit).matrix_mul c1

end OMA.P_mo_438471_c2

namespace OMA.P_mo_438471_c2
open OMA.S_mo_438471_c2 Matrix
variable {n : ℕ}

lemma J1 : (J (Fin n) ℝ)ᵀ = - J (Fin n) ℝ := Matrix.J_transpose _ _
lemma J2 : (J (Fin n) ℝ)ᵀ * J (Fin n) ℝ = 1 := by
  rw [J1, Matrix.neg_mul, Matrix.J_squared, neg_neg]

lemma realify_mul (u v : Matrix (Fin n) (Fin n) ℂ) : realify (u * v) = realify u * realify v := by
  ext (i | i) (j | j) <;>
    simp [realify, Matrix.mul_apply, Finset.sum_add_distrib, sub_eq_add_neg, add_comm]

lemma realify_one : realify (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  ext (i | i) (j | j) <;> simp [realify, Matrix.one_apply, apply_ite]

lemma realify_star (u : Matrix (Fin n) (Fin n) ℂ) : realify (star u) = (realify u)ᵀ := by
  ext (i | i) (j | j) <;> simp [realify, Matrix.star_apply]

lemma realify_inj {u v : Matrix (Fin n) (Fin n) ℂ} (h : realify u = realify v) : u = v := by
  ext i j
  apply Complex.ext
  · simpa [realify] using congrFun (congrFun h (Sum.inl i)) (Sum.inl j)
  · simpa [realify] using congrFun (congrFun h (Sum.inr i)) (Sum.inl j)

lemma realify_comm (u : Matrix (Fin n) (Fin n) ℂ) :
    realify u * J (Fin n) ℝ = J (Fin n) ℝ * realify u := by
  simp [realify, Matrix.J, Matrix.fromBlocks_multiply]

lemma of_comm {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (h : A * J (Fin n) ℝ = J (Fin n) ℝ * A) : ∃ u : Matrix (Fin n) (Fin n) ℂ, A = realify u := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, A = fromBlocks a b c d :=
    ⟨_, _, _, _, (Matrix.fromBlocks_toBlocks A).symm⟩
  simp only [Matrix.J, Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj] at h
  obtain ⟨e1, e2, -, -⟩ := h
  simp at e1 e2
  refine ⟨Matrix.of fun i j => ⟨a i j, c i j⟩, ?_⟩
  subst e1
  have e2 : a = d := by simpa using e2
  subst e2
  ext (i | i) (j | j) <;> simp [realify]

lemma mem_U (q : orthogonalGroup (Fin n ⊕ Fin n) ℝ) :
    q ∈ unitarySubgroup n ↔ q.1 * J (Fin n) ℝ * q.1ᵀ = J (Fin n) ℝ := by
  have hq : q.1 * q.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).1 q.2
  have hq' : q.1ᵀ * q.1 = 1 := mul_eq_one_comm.1 hq
  constructor
  · rintro ⟨u, -, hu⟩
    rw [hu, realify_comm, ← hu, Matrix.mul_assoc, hq, Matrix.mul_one]
  · intro h
    obtain ⟨u, hu⟩ := of_comm (A := q.1) (by
      calc _ = q.1 * J (Fin n) ℝ * (q.1ᵀ * q.1) := by rw [hq', Matrix.mul_one]
        _ = _ := by rw [← Matrix.mul_assoc, h])
    refine ⟨u, ?_, hu⟩
    rw [Matrix.mem_unitaryGroup_iff]
    apply realify_inj
    rw [realify_mul, realify_star, ← hu, hq, realify_one]

lemma mem_Sp (g : GL (Fin n ⊕ Fin n) ℝ) :
    g ∈ symplecticSubgroup n ↔ g.1 * J (Fin n) ℝ * g.1ᵀ = J (Fin n) ℝ := by
  have key : ∀ g : GL (Fin n ⊕ Fin n) ℝ, g.1 * J (Fin n) ℝ * g.1ᵀ = J (Fin n) ℝ →
      (g⁻¹).1 * J (Fin n) ℝ * (g⁻¹).1ᵀ = J (Fin n) ℝ := by
    intro g h
    have a : (g⁻¹).1 * g.1 = 1 := g.inv_mul
    have a' : g.1ᵀ * (g⁻¹).1ᵀ = 1 := by rw [← Matrix.transpose_mul, a, Matrix.transpose_one]
    calc _ = (g⁻¹).1 * (g.1 * J (Fin n) ℝ * g.1ᵀ) * (g⁻¹).1ᵀ := by rw [h]
      _ = ((g⁻¹).1 * g.1) * J (Fin n) ℝ * (g.1ᵀ * (g⁻¹).1ᵀ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [a, a', Matrix.one_mul, Matrix.mul_one]
  rw [Submonoid.mem_units_iff, SymplecticGroup.mem_iff, SymplecticGroup.mem_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, key g h⟩⟩

/-- cosets agree when the skew forms agree -/
lemma coset_Sp {a b : GL (Fin n ⊕ Fin n) ℝ} (h : frm (J (Fin n) ℝ) a.1 = frm (J (Fin n) ℝ) b.1) :
    (QuotientGroup.mk a : GL (Fin n ⊕ Fin n) ℝ ⧸ symplecticSubgroup n) = QuotientGroup.mk b := by
  rw [QuotientGroup.eq, mem_Sp]
  have c : (a⁻¹).1 * a.1 = 1 := a.inv_mul
  have c' : a.1ᵀ * (a⁻¹).1ᵀ = 1 := by rw [← Matrix.transpose_mul, c, Matrix.transpose_one]
  calc _ = (a⁻¹).1 * frm (J (Fin n) ℝ) b.1 * (a⁻¹).1ᵀ := by
        rw [Units.val_mul]; simp only [frm, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = ((a⁻¹).1 * a.1) * J (Fin n) ℝ * (a.1ᵀ * (a⁻¹).1ᵀ) := by
        rw [← h]; simp only [frm, Matrix.mul_assoc]
    _ = _ := by rw [c, c', Matrix.one_mul, Matrix.mul_one]

lemma coset_U {a b : orthogonalGroup (Fin n ⊕ Fin n) ℝ}
    (h : frm (J (Fin n) ℝ) a.1 = frm (J (Fin n) ℝ) b.1) :
    (QuotientGroup.mk a : _ ⧸ unitarySubgroup n) = QuotientGroup.mk b := by
  rw [QuotientGroup.eq, mem_U]
  have c : a.1ᵀ * a.1 = 1 := mul_eq_one_comm.1 ((Matrix.mem_orthogonalGroup_iff _ _).1 a.2)
  calc _ = a.1ᵀ * frm (J (Fin n) ℝ) b.1 * a.1 := by
        change (a.1ᵀ * b.1) * _ * (a.1ᵀ * b.1)ᵀ = _
        simp only [frm, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = (a.1ᵀ * a.1) * J (Fin n) ℝ * (a.1ᵀ * a.1) := by
        rw [← h]; simp only [frm, Matrix.mul_assoc]
    _ = _ := by rw [c, Matrix.one_mul, Matrix.mul_one]

/-- the retraction before passing to cosets -/
noncomputable def F (g : GL (Fin n ⊕ Fin n) ℝ) : orthogonalGroup (Fin n ⊕ Fin n) ℝ :=
  ⟨k (J (Fin n) ℝ) g.1, (Matrix.mem_orthogonalGroup_iff _ _).2 (k_orth J2 g.isUnit)⟩

lemma F_cont : Continuous (F (n := n)) := (k_cont J2).subtype_mk _

noncomputable def Phi : C(GL (Fin n ⊕ Fin n) ℝ ⧸ symplecticSubgroup n,
    orthogonalGroup (Fin n ⊕ Fin n) ℝ ⧸ unitarySubgroup n) where
  toFun := Quotient.lift (fun g => (QuotientGroup.mk (F g) : _ ⧸ unitarySubgroup n)) (by
    intro a b hab
    have hm := QuotientGroup.leftRel_apply.1 hab
    obtain ⟨h, hh, rfl⟩ : ∃ h, h ∈ symplecticSubgroup n ∧ b = a * h := ⟨a⁻¹ * b, hm, by simp⟩
    have hs := (mem_Sp h).1 hh
    apply coset_U
    change frm _ (k _ _) = frm _ (k _ _)
    rw [k_frm J1 J2 a.isUnit, k_frm J1 J2 (a * h).isUnit, Units.val_mul, r_mul hs, frm_mul hs])
  continuous_toFun := Continuous.quotient_lift (continuous_quotient_mk'.comp F_cont) _

lemma toUnits_cont :
    Continuous (Unitary.toUnits : orthogonalGroup (Fin n ⊕ Fin n) ℝ → (Matrix _ _ ℝ)ˣ) := by
  rw [Units.continuous_iff]
  exact ⟨continuous_subtype_val, continuous_subtype_val.matrix_transpose⟩

noncomputable def iota : C(orthogonalGroup (Fin n ⊕ Fin n) ℝ ⧸ unitarySubgroup n,
    GL (Fin n ⊕ Fin n) ℝ ⧸ symplecticSubgroup n) where
  toFun := Quotient.lift
    (fun q => (QuotientGroup.mk (Unitary.toUnits q) : _ ⧸ symplecticSubgroup n)) (by
    intro a b hab
    have hm := QuotientGroup.leftRel_apply.1 hab
    obtain ⟨h, hh, rfl⟩ : ∃ h, h ∈ unitarySubgroup n ∧ b = a * h := ⟨a⁻¹ * b, hm, by simp⟩
    apply coset_Sp
    change frm _ a.1 = frm _ (a.1 * h.1)
    rw [frm_mul ((mem_U h).1 hh)])
  continuous_toFun := Continuous.quotient_lift (continuous_quotient_mk'.comp toUnits_cont) _

/-- the interpolating positive definite matrix -/
noncomputable def L (t : unitInterval) (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :=
  (t : ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) + (1 - (t : ℝ)) • (T (J (Fin n) ℝ) g)⁻¹

lemma L_unit (t : unitInterval) (g : GL (Fin n ⊕ Fin n) ℝ) : IsUnit (L t g.1) := by
  have hT := (T_pos (J := J (Fin n) ℝ) J2 g.isUnit).inv
  rcases t.2.1.eq_or_lt with h | h
  · have : L t g.1 = (T (J (Fin n) ℝ) g.1)⁻¹ := by simp [L, ← h]
    rw [this]; exact hT.isUnit
  · exact ((Matrix.PosDef.one.smul h).add_posSemidef
      (hT.posSemidef.smul (sub_nonneg.2 t.2.2))).isUnit

noncomputable def LU (p : unitInterval × GL (Fin n ⊕ Fin n) ℝ) : GL (Fin n ⊕ Fin n) ℝ :=
  Matrix.nonsingInvUnit (L p.1 p.2.1) ((Matrix.isUnit_iff_isUnit_det _).1 (L_unit p.1 p.2)) * p.2

lemma LU_cont : Continuous (LU (n := n)) := by
  have hT : Continuous fun p : unitInterval × GL (Fin n ⊕ Fin n) ℝ =>
      (T (J (Fin n) ℝ) p.2.1)⁻¹ :=
    (inv_cont (T_cont J2) fun g => (T_pos J2 g.isUnit).isUnit).comp continuous_snd
  have ht : Continuous fun p : unitInterval × GL (Fin n ⊕ Fin n) ℝ => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hL : Continuous fun p : unitInterval × GL (Fin n ⊕ Fin n) ℝ => L p.1 p.2.1 :=
    (ht.smul continuous_const).add ((continuous_const.sub ht).smul hT)
  refine Continuous.mul (Units.continuous_iff.2 ⟨hL, ?_⟩) continuous_snd
  exact inv_cont hL fun p => L_unit p.1 p.2

lemma LU_val (p : unitInterval × GL (Fin n ⊕ Fin n) ℝ) : (LU p).1 = L p.1 p.2.1 * p.2.1 := rfl

noncomputable def H (p : unitInterval × (GL (Fin n ⊕ Fin n) ℝ ⧸ symplecticSubgroup n)) :
    GL (Fin n ⊕ Fin n) ℝ ⧸ symplecticSubgroup n :=
  Quotient.lift (fun g => (QuotientGroup.mk (LU (p.1, g)) : _ ⧸ symplecticSubgroup n)) (by
    intro a b hab
    have hm := QuotientGroup.leftRel_apply.1 hab
    obtain ⟨h, hh, rfl⟩ : ∃ h, h ∈ symplecticSubgroup n ∧ b = a * h := ⟨a⁻¹ * b, hm, by simp⟩
    have hs := (mem_Sp h).1 hh
    apply coset_Sp
    rw [LU_val, LU_val]
    change frm _ (L p.1 a.1 * a.1) = frm _ (L p.1 (a.1 * h.1) * (a.1 * h.1))
    rw [L, L, T_mul hs, ← Matrix.mul_assoc, frm_mul hs]) p.2

lemma H_cont : Continuous (H (n := n)) := by
  have hq : IsOpenQuotientMap
      (QuotientGroup.mk : _ → GL (Fin n ⊕ Fin n) ℝ ⧸ symplecticSubgroup n) :=
    QuotientGroup.isOpenQuotientMap_mk
  have := (IsOpenQuotientMap.id (X := unitInterval)).prodMap hq
  rw [← this.continuous_comp_iff]
  exact continuous_quotient_mk'.comp LU_cont

noncomputable def hty : ContinuousMap.Homotopy
    ((iota (n := n)).comp Phi) (ContinuousMap.id _) where
  toFun := H
  continuous_toFun := H_cont
  map_zero_left := by
    intro x
    induction x using QuotientGroup.induction_on with | _ g => ?_
    refine coset_Sp ?_
    change frm _ (L 0 g.1 * g.1) = frm _ (k _ g.1)
    rw [k_frm J1 J2 g.isUnit]
    simp [L, r]
  map_one_left := by
    intro x
    induction x using QuotientGroup.induction_on with | _ g => ?_
    refine coset_Sp ?_
    change frm _ (L 1 g.1 * g.1) = frm _ g.1
    simp [L]

lemma phi_iota : (Phi (n := n)).comp iota = ContinuousMap.id _ := by
  ext x
  induction x using QuotientGroup.induction_on with | _ q => ?_
  refine coset_U ?_
  change frm _ (k _ q.1) = frm _ q.1
  rw [k_of_orth J2 ((Matrix.mem_orthogonalGroup_iff _ _).1 q.2)]

end OMA.P_mo_438471_c2

theorem OMA.solution : type_of% @OMA.S_mo_438471_c2.main := by
  intro n
  exact ⟨⟨OMA.P_mo_438471_c2.iota, OMA.P_mo_438471_c2.Phi,
    by rw [OMA.P_mo_438471_c2.phi_iota], ⟨OMA.P_mo_438471_c2.hty⟩⟩, fun _ => rfl⟩
