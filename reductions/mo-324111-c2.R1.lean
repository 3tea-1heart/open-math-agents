import OMAStatements.S_mo_324111_c2

-- Reduction mo-324111-c2.R1 of Is there a non-Kac complex finite dimensional semisimple Hopf algebra?
-- Credit: @doncan-orozco
-- H1 is the open question (is the fusion category Rep(H) unitarizable?); the target implies it.
-- H2 is a published theorem that Mathlib lacks. Given H2, H1 and the target are equivalent.
-- Proved here: a real form with no isotropic vector has a constant sign, the map is then an
-- involution, and the left regular representation is a faithful star-representation.

open TensorProduct

namespace OMA.R_mo_324111_c2_R1

theorem theta_invol {H : Type} [Ring H] [Algebra ℂ H]
    (lam : H →ₗ[ℂ] ℂ) (θ : H →ₛₗ[starRingEnd ℂ] H)
    (hmul : ∀ a b, θ (a * b) = θ b * θ a)
    (him : ∀ a, (lam (θ a * a)).im = 0)
    (hpos : ∀ a, a ≠ 0 → 0 < (lam (θ a * a)).re) :
    (∀ a b, lam (θ a * b) = starRingEnd ℂ (lam (θ b * a))) ∧
    ∀ a, θ (θ a) = a := by
  have herm : ∀ a b, lam (θ a * b)
      = starRingEnd ℂ (lam (θ b * a)) := by
    intro a b
    have h1 := him (a + b)
    have h2 := him (a + Complex.I • b)
    have ha := him a
    have hb := him b
    simp only [map_add, LinearMap.map_smulₛₗ, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      map_smul, smul_eq_mul, Complex.conj_I, Complex.add_im, Complex.mul_im, Complex.mul_re,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im] at h1 h2
    apply Complex.ext
    · simp only [Complex.conj_re]; linarith
    · simp only [Complex.conj_im]; linarith
  refine ⟨herm, ?_⟩
  have htr : ∀ a, lam (θ a) = starRingEnd ℂ (lam a) := by
    have h1 : θ 1 = 1 := by
      by_contra hne
      have hd : (θ 1 - 1) ≠ 0 := sub_ne_zero.mpr hne
      have hinj : ∀ x, θ x = 0 → x = 0 := by
        intro x hx
        by_contra h0
        have := hpos x h0
        rw [hx] at this
        simp at this
      apply hne
      have key : ∀ x, θ x = θ 1 * θ x := by
        intro x
        have := hmul x 1
        rwa [mul_one] at this
      have key2 : ∀ x, θ x = θ x * θ 1 := by
        intro x
        have := hmul 1 x
        rwa [one_mul] at this
      have hz : θ (θ 1 - 1) = 0 := by
        rw [map_sub, sub_eq_zero]
        have h3 := herm 1 (θ 1 - 1)
        by_contra h4
        have h5 : θ (θ 1 - 1) ≠ 0 := by rwa [map_sub, sub_ne_zero]
        have h6 := hpos (θ 1 - 1) hd
        rw [mul_sub, mul_one, ← key2, sub_self] at h6
        simp at h6
      exact sub_eq_zero.mp (hinj _ hz)
    intro a
    have := herm a 1
    rwa [mul_one, h1, one_mul] at this
  intro a
  by_contra hne
  have hd : θ (θ a) - a ≠ 0 := sub_ne_zero.mpr hne
  have h := hpos _ hd
  have hz : ∀ b, lam (θ b * (θ (θ a) - a)) = 0 := by
    intro b
    have e1 : lam (θ b * θ (θ a)) = lam (θ b * a) := by
      rw [← hmul, htr, ← herm b a]
    rw [mul_sub, map_sub, e1, sub_self]
  rw [hz] at h
  simp at h

theorem faithful {H : Type} [Ring H] [Algebra ℂ H] [Module.Finite ℂ H]
    (lam : H →ₗ[ℂ] ℂ) (θ : H →ₛₗ[starRingEnd ℂ] H)
    (hmul : ∀ a b, θ (a * b) = θ b * θ a)
    (hherm : ∀ a b, lam (θ a * b)
      = starRingEnd ℂ (lam (θ b * a)))
    (hpos : ∀ a, a ≠ 0 → 0 < (lam (θ a * a)).re)
    (hinv : ∀ a, θ (θ a) = a) :
    ∃ (n : ℕ) (φ : H →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ),
      Function.Injective φ ∧ ∀ a : H, φ (θ a) = (φ a).conjTranspose := by
  let core : InnerProductSpace.Core ℂ H :=
    { inner := fun a b => lam (θ a * b)
      conj_inner_symm := fun a b => (hherm a b).symm
      re_inner_nonneg := fun a => by
        by_cases h : a = 0
        · subst h; simp
        · exact (hpos a h).le
      add_left := fun a b c => by simp [add_mul]
      smul_left := fun a b r => by simp [LinearMap.map_smulₛₗ]
      definite := fun a h => by
        by_contra h0
        have := hpos a h0
        have h' : lam (θ a * a) = 0 := h
        rw [h'] at this
        simp at this }
  let : NormedAddCommGroup H := core.toNormedAddCommGroup
  let : InnerProductSpace ℂ H := InnerProductSpace.ofCore core.toCore
  let v := stdOrthonormalBasis ℂ H
  refine ⟨_, ((LinearMap.toMatrixOrthonormal v).toAlgEquiv.toAlgHom).comp (Algebra.lmul ℂ H), ?_, ?_⟩
  · intro a b hab
    have h1 : Algebra.lmul ℂ H a = Algebra.lmul ℂ H b :=
      (LinearMap.toMatrixOrthonormal v).injective hab
    simpa using congrArg (fun f => f 1) h1
  · intro a
    have h1 : Algebra.lmul ℂ H (θ a) = LinearMap.adjoint (Algebra.lmul ℂ H a) := by
      rw [LinearMap.eq_adjoint_iff]
      intro x y
      change lam (θ (θ a * x) * y) = lam (θ x * (a * y))
      rw [hmul, hinv, mul_assoc]
    change LinearMap.toMatrixOrthonormal v (Algebra.lmul ℂ H (θ a)) = _
    rw [h1]
    exact map_star (LinearMap.toMatrixOrthonormal v) (Algebra.lmul ℂ H a)

theorem kac_of_pos {H : Type} [Ring H] [HopfAlgebra ℂ H] [Module.Finite ℂ H]
    (lam : H →ₗ[ℂ] ℂ) (θ : H →ₛₗ[starRingEnd ℂ] H)
    (hmul : ∀ a b, θ (a * b) = θ b * θ a)
    (hcomul : ∀ a, Coalgebra.comul (R := ℂ) (θ a)
      = TensorProduct.map θ θ (Coalgebra.comul (R := ℂ) a))
    (him : ∀ a, (lam (θ a * a)).im = 0)
    (hpos : ∀ a, a ≠ 0 → 0 < (lam (θ a * a)).re) :
    Nonempty (OMA.S_mo_324111_c2.KacStructure H) := by
  obtain ⟨hherm, hinv⟩ := theta_invol lam θ hmul him hpos
  let sr : StarRing H :=
    { star := θ
      star_involutive := hinv
      star_mul := hmul
      star_add := map_add θ }
  let sm : StarModule ℂ H := ⟨fun r a => LinearMap.map_smulₛₗ θ r a⟩
  refine ⟨⟨sr, sm, ?_, faithful lam θ hmul hherm hpos hinv⟩⟩
  intro a
  change Coalgebra.comul (R := ℂ) (θ a) = star (Coalgebra.comul (R := ℂ) a)
  rw [hcomul]
  induction (Coalgebra.comul (R := ℂ) a) using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => rfl
  | add x y hx hy => rw [map_add, hx, hy, star_add]

/-- A form that is real and never zero off the origin has a constant sign. -/
theorem no_sign_change {H : Type} [Ring H] [Algebra ℂ H]
    (lam : H →ₗ[ℂ] ℂ) (θ : H →ₛₗ[starRingEnd ℂ] H)
    (hne : ∀ a, a ≠ 0 → (lam (θ a * a)).re ≠ 0) (a b : H)
    (ha : 0 < (lam (θ a * a)).re) (hb : (lam (θ b * b)).re < 0) : False := by
  have expand : ∀ t : ℝ, (lam (θ (a + (t : ℂ) • b) * (a + (t : ℂ) • b))).re
      = (lam (θ b * b)).re * (t * t)
        + ((lam (θ a * b)).re + (lam (θ b * a)).re) * t + (lam (θ a * a)).re := by
    intro t
    simp only [map_add, LinearMap.map_smulₛₗ, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      map_smul, smul_eq_mul, Complex.conj_ofReal, Complex.add_re, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  set p := (lam (θ b * b)).re with hp
  set m := (lam (θ a * b)).re + (lam (θ b * a)).re with hm
  set q := (lam (θ a * a)).re with hq
  have hd : 0 ≤ discrim p m q := by
    unfold discrim
    nlinarith [sq_nonneg m, mul_pos ha (neg_pos.mpr hb)]
  obtain ⟨t, ht⟩ := exists_quadratic_eq_zero (a := p) (b := m) (c := q) hb.ne
    ⟨Real.sqrt (discrim p m q), (Real.mul_self_sqrt hd).symm⟩
  have h0 : a + (t : ℂ) • b = 0 := by
    by_contra h
    exact hne _ h ((expand t).trans ht)
  have h1 : a = ((-t : ℝ) : ℂ) • b := by
    rw [Complex.ofReal_neg, neg_smul]
    exact eq_neg_of_add_eq_zero_left h0
  have h2 : q = p * (t * t) := by
    rw [hq, h1]
    simp only [LinearMap.map_smulₛₗ, smul_mul_assoc, mul_smul_comm,
      map_smul, smul_eq_mul, Complex.conj_ofReal, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  nlinarith [mul_self_nonneg t]

theorem kac_of_anisotropic {H : Type} [Ring H] [HopfAlgebra ℂ H] [Module.Finite ℂ H]
    (lam : H →ₗ[ℂ] ℂ) (θ : H →ₛₗ[starRingEnd ℂ] H)
    (hmul : ∀ a b, θ (a * b) = θ b * θ a)
    (hcomul : ∀ a, Coalgebra.comul (R := ℂ) (θ a)
      = TensorProduct.map θ θ (Coalgebra.comul (R := ℂ) a))
    (him : ∀ a, (lam (θ a * a)).im = 0)
    (hne : ∀ a, a ≠ 0 → (lam (θ a * a)).re ≠ 0) :
    Nonempty (OMA.S_mo_324111_c2.KacStructure H) := by
  by_cases h : ∀ a, a ≠ 0 → 0 < (lam (θ a * a)).re
  · exact kac_of_pos lam θ hmul hcomul him h
  · push Not at h
    obtain ⟨b, hb0, hb⟩ := h
    have hb' : (lam (θ b * b)).re < 0 := lt_of_le_of_ne hb (hne b hb0)
    refine kac_of_pos (-lam) θ hmul hcomul (fun a => by simp [him a]) (fun a ha0 => ?_)
    have h1 : (lam (θ a * a)).re < 0 := by
      rcases lt_trichotomy (lam (θ a * a)).re 0 with h | h | h
      · exact h
      · exact absurd h (hne a ha0)
      · exact (no_sign_change lam θ hne a b h hb').elim
    simpa using h1

/-- Open part: the fusion category of representations of `H` is unitarizable. There are a positive
star `s` on `H` and an invertible counital twist `T` for which the twisted comultiplication
`T * comul a * T'` respects the star and the twisted associator is unitary. The last condition is
written without inverses, as `star A * A = star B * B`. A Kac algebra has this with `T = 1`. -/
def H1 : Prop :=
  ∀ (H : Type) [Ring H] [HopfAlgebra ℂ H] [Module.Finite ℂ H] [IsSemisimpleRing H],
    ∃ (s : H →ₛₗ[starRingEnd ℂ] H) (lam : H →ₗ[ℂ] ℂ) (T T' : H ⊗[ℂ] H),
      (∀ a b : H, s (a * b) = s b * s a) ∧
      (∀ a : H, (lam (s a * a)).im = 0) ∧
      (∀ a : H, a ≠ 0 → 0 < (lam (s a * a)).re) ∧
      T * T' = 1 ∧ T' * T = 1 ∧
      LinearMap.rTensor H (Coalgebra.counit (R := ℂ) (A := H)) T = 1 ⊗ₜ[ℂ] 1 ∧
      LinearMap.lTensor H (Coalgebra.counit (R := ℂ) (A := H)) T = 1 ⊗ₜ[ℂ] 1 ∧
      (∀ a : H, TensorProduct.map s s (T * Coalgebra.comul (R := ℂ) a * T') =
        T * Coalgebra.comul (R := ℂ) (s a) * T') ∧
      TensorProduct.map s (TensorProduct.map s s)
          (((1 : H) ⊗ₜ[ℂ] T) * LinearMap.lTensor H (Coalgebra.comul (R := ℂ) (A := H)) T) *
        (((1 : H) ⊗ₜ[ℂ] T) * LinearMap.lTensor H (Coalgebra.comul (R := ℂ) (A := H)) T) =
      TensorProduct.assoc ℂ H H H
        (TensorProduct.map (TensorProduct.map s s) s
          ((T ⊗ₜ[ℂ] (1 : H)) * LinearMap.rTensor H (Coalgebra.comul (R := ℂ) (A := H)) T) *
        ((T ⊗ₜ[ℂ] (1 : H)) * LinearMap.rTensor H (Coalgebra.comul (R := ℂ) (A := H)) T))

/-- Known on paper: if the category is unitarizable, so is the fibre functor. This is Carpi,
Gaudio, Giorgetti, Hillier, arXiv 2211.12790, Cor. 3.8, for the module category of vector spaces,
followed by Tannaka reconstruction. The conclusion asks only for an anisotropic form; positivity
and involutivity are proved above.
Sketch of an elementary route (by hand, not formalized): with `P = star T * T`, the map
`a ↦ (id ⊗ lam) (P * comul a)` is strictly positive, so it has an invertible positive eigenvector
`y`; coassociativity gives `P * comul y = y ⊗ y` after scaling, and `θ a = y⁻¹ * s a * y` works. -/
def H2 : Prop :=
  ∀ (H : Type) [Ring H] [HopfAlgebra ℂ H] [Module.Finite ℂ H] [IsSemisimpleRing H],
    (∃ (s : H →ₛₗ[starRingEnd ℂ] H) (lam : H →ₗ[ℂ] ℂ) (T T' : H ⊗[ℂ] H),
      (∀ a b : H, s (a * b) = s b * s a) ∧
      (∀ a : H, (lam (s a * a)).im = 0) ∧
      (∀ a : H, a ≠ 0 → 0 < (lam (s a * a)).re) ∧
      T * T' = 1 ∧ T' * T = 1 ∧
      LinearMap.rTensor H (Coalgebra.counit (R := ℂ) (A := H)) T = 1 ⊗ₜ[ℂ] 1 ∧
      LinearMap.lTensor H (Coalgebra.counit (R := ℂ) (A := H)) T = 1 ⊗ₜ[ℂ] 1 ∧
      (∀ a : H, TensorProduct.map s s (T * Coalgebra.comul (R := ℂ) a * T') =
        T * Coalgebra.comul (R := ℂ) (s a) * T') ∧
      TensorProduct.map s (TensorProduct.map s s)
          (((1 : H) ⊗ₜ[ℂ] T) * LinearMap.lTensor H (Coalgebra.comul (R := ℂ) (A := H)) T) *
        (((1 : H) ⊗ₜ[ℂ] T) * LinearMap.lTensor H (Coalgebra.comul (R := ℂ) (A := H)) T) =
      TensorProduct.assoc ℂ H H H
        (TensorProduct.map (TensorProduct.map s s) s
          ((T ⊗ₜ[ℂ] (1 : H)) * LinearMap.rTensor H (Coalgebra.comul (R := ℂ) (A := H)) T) *
        ((T ⊗ₜ[ℂ] (1 : H)) * LinearMap.rTensor H (Coalgebra.comul (R := ℂ) (A := H)) T))) →
    ∃ (θ : H →ₛₗ[starRingEnd ℂ] H) (lam : H →ₗ[ℂ] ℂ),
      (∀ a b : H, θ (a * b) = θ b * θ a) ∧
      (∀ a : H, Coalgebra.comul (R := ℂ) (θ a) =
        TensorProduct.map θ θ (Coalgebra.comul (R := ℂ) a)) ∧
      (∀ a : H, (lam (θ a * a)).im = 0) ∧
      ∀ a : H, a ≠ 0 → (lam (θ a * a)).re ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_324111_c2.main := by
  intro h1 h2 H _ _ _ _
  obtain ⟨θ, lam, hmul, hcomul, him, hne⟩ := h2 H (h1 H)
  exact kac_of_anisotropic lam θ hmul hcomul him hne

end OMA.R_mo_324111_c2_R1
