import OMAReductions.R_Green68_green_68_variants_bounded_intersection_R1_H2_R2_H1_R1

/-
# Proof of H1 (geometric irreducibility and smooth points from many rational zeros)

For an irreducible bivariate `F` of degree `D` (`2 ≤ D < p`) over `ZMod p` with more than `D²`
rational zeros in `A`:
1. `F` stays irreducible over every extension `L`: the coefficients of a proper factor over `L`
   are pushed to `ZMod p` by a linear functional, and `plane_bezout` bounds its zeros.
2. Some `pderiv i F` is nonzero of degree at most `D - 1` (as `D < p`), so by `plane_bezout`
   it vanishes on at most `D * (D - 1)` points of `A`.
`plane_bezout` compares the dimensions of `F * V + P * V'` with those of the polynomials of
bounded degree vanishing on the common zeros.
-/

namespace OMA.R_Green68_green_68_R2_H2_R1_H1_Proof

open MvPolynomial Finset
open scoped Classical

lemma plane_dimension (K : Type*) [Field K] (n : ℕ) :
    2 * Module.finrank K (restrictTotalDegree (Fin 2) K n) = (n + 1) * (n + 2) := by
  have e : {s : Fin 2 →₀ ℕ | (s.sum fun _ e => e) ≤ n} ≃ (range (n + 1)).biUnion antidiagonal :=
    (finTwoArrowEquiv' ℕ).subtypeEquiv fun s => by simp [Finsupp.sum_fintype]
  rw [restrictTotalDegree, Module.finrank_eq_nat_card_basis (basisRestrictSupport K _), Nat.card_congr e,
    Nat.card_eq_finsetCard, card_biUnion]
  · have := sum_range_id_mul_two (n + 1)
    simp [sum_add_distrib] at this ⊢
    linarith
  · exact fun i _ j _ h => disjoint_left.mpr fun a ha hb =>
      h ((mem_antidiagonal.mp ha).symm.trans (mem_antidiagonal.mp hb))

lemma plane_bezout {K : Type*} [Field K] (F P : MvPolynomial (Fin 2) K) (hF : Prime F) (hP : ¬ F ∣ P)
    (Z : Finset (Fin 2 → K)) (zF : ∀ z ∈ Z, eval z F = 0) (zP : ∀ z ∈ Z, eval z P = 0) :
    Z.card ≤ F.totalDegree * P.totalDegree := by
  generalize hd : F.totalDegree = d
  generalize hD : P.totalDegree = D
  generalize hc : Z.card = c
  let V (n : ℕ) := restrictTotalDegree (Fin 2) K n
  let E : V (c + d + D) →ₗ[K] Z → K := LinearMap.pi fun z =>
    (aeval z.1).toLinearMap ∘ₗ (V (c + d + D)).subtype
  have surj : Function.Surjective E := by
    intro f
    choose! i hi using fun (a b : Fin 2 → K) (h : a ≠ b) => Function.ne_iff.mp h
    let S (z : Z) := ∏ b ∈ Z.erase z, (X (i z b) - C (b (i z b)))
    have mem (z : Z) : S z ∈ V (c + d + D) := by
      refine (mem_restrictTotalDegree _ _ _).mpr <| (totalDegree_finsetProd _ _).trans <|
        (sum_le_card_nsmul _ _ 1 fun b _ => (totalDegree_sub_C_le _ _).trans (totalDegree_X _).le).trans ?_
      simp; omega
    refine ⟨∑ z, (f z / eval z.1 (S z)) • ⟨S z, mem z⟩, funext fun w => ?_⟩
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_eq_single w]
    · refine div_mul_cancel₀ (G₀ := K) _ ?_
      simp only [S, eval_prod, prod_ne_zero_iff, mem_erase, map_sub, eval_X, eval_C, sub_ne_zero]
      exact fun b hb => hi _ _ hb.1.symm
    · intro z _ h
      exact mul_eq_zero_of_right _ ((eval_prod _ _ _).trans <|
        prod_eq_zero (mem_erase.mpr ⟨fun e => h (Subtype.ext e.symm), w.2⟩) (by simp))
    · simp
  have hP0 : P ≠ 0 := fun h => hP (h ▸ dvd_zero F)
  let M (Q : MvPolynomial (Fin 2) K) (n : ℕ) := (V n).map (LinearMap.mulLeft K Q)
  have rank (Q) (hQ : Q ≠ 0) (n) : Module.finrank K (M Q n) = Module.finrank K (V n) :=
    (Submodule.equivMapOfInjective _ (mul_right_injective₀ hQ) _).finrank_eq.symm
  have sub (Q n) (hQ : Q.totalDegree + n ≤ c + d + D) (zQ : ∀ z ∈ Z, eval z Q = 0) :
      M Q n ≤ (LinearMap.ker E).map (V (c + d + D)).subtype := by
    rintro _ ⟨x, hx, rfl⟩
    have := (mem_restrictTotalDegree _ _ _).mp hx
    refine ⟨⟨Q * x, (mem_restrictTotalDegree _ _ _).mpr ((totalDegree_mul _ _).trans (by omega))⟩,
      funext fun z => ?_, rfl⟩
    change eval z.1 (Q * x) = 0
    rw [eval_mul, zQ _ z.2, zero_mul]
  have inf : M F (c + D) ⊓ M P (c + d) ≤ M (F * P) c := by
    rintro _ ⟨⟨x, -, rfl⟩, y, hy, h⟩
    obtain ⟨H, rfl⟩ := (hF.dvd_or_dvd ⟨x, h⟩).resolve_left hP
    refine ⟨H, (mem_restrictTotalDegree _ _ _).mpr ?_, Eq.trans (by simp; ring) h⟩
    have := (mem_restrictTotalDegree _ _ _).mp hy
    rcases eq_or_ne H 0 with rfl | h0
    · simp
    rw [totalDegree_mul_of_isDomain hF.ne_zero h0] at this
    omega
  have := Submodule.finrank_sup_add_finrank_inf_eq (M F (c + D)) (M P (c + d))
  have := (Submodule.finrank_mono (sup_le (sub F (c + D) (by omega) zF)
    (sub P (c + d) (by omega) zP))).trans_eq (Submodule.finrank_map_subtype_eq _ _)
  have := (Submodule.finrank_mono inf).trans_eq (rank _ (mul_ne_zero hF.ne_zero hP0) c)
  have := E.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this
  have := rank F hF.ne_zero (c + D)
  have := rank P hP0 (c + d)
  dsimp only [V] at *
  linarith [plane_dimension K (c + d + D), plane_dimension K (c + D), plane_dimension K (c + d),
    plane_dimension K c]

lemma card_filter_eval_le_of_lt_deg {p D : ℕ} [Fact p.Prime] {L : Type} [Field L] [Algebra (ZMod p) L]
    {F : MvPolynomial (Fin 2) (ZMod p)} (hF : Irreducible F) (hd : F.totalDegree = D)
    {A : Finset (Fin 2 → ZMod p)} (hz : ∀ x ∈ A, eval x F = 0)
    {P : MvPolynomial (Fin 2) L} (hP0 : P ≠ 0) (hP : P.totalDegree < D) :
    (A.filter fun x => eval (algebraMap (ZMod p) L ∘ x) P = 0).card ≤ D * P.totalDegree := by
  obtain ⟨s, hs⟩ := ne_zero_iff.mp hP0
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_ne_zero (ZMod p) hs
  let Q : MvPolynomial (Fin 2) (ZMod p) := AddMonoidAlgebra.map ψ.toAddMonoidHom P
  have hsub : Q.support ⊆ P.support := Finsupp.support_mapRange (hf := map_zero _)
  have hQ0 : Q ≠ 0 := ne_zero_iff.mpr ⟨s, hψ⟩
  have hQ : Q.totalDegree ≤ P.totalDegree := sup_mono hsub
  have heval (x : Fin 2 → ZMod p) : eval x Q = ψ (eval (algebraMap (ZMod p) L ∘ x) P) := by
    rw [eval_eq', eval_eq', map_sum, sum_subset hsub]
    · refine sum_congr rfl fun m _ => ?_
      have : ∏ i, (algebraMap (ZMod p) L ∘ x) i ^ m i = algebraMap _ L (∏ i, x i ^ m i) := by simp
      rw [this, mul_comm (coeff m P), ← Algebra.smul_def, map_smul, smul_eq_mul]
      exact mul_comm _ _
    · intro m _ h
      rw [notMem_support_iff.mp h, zero_mul]
  refine (plane_bezout F Q hF.prime (fun h => ?_) _ (fun x hx => hz x (mem_filter.mp hx).1)
    fun x hx => ?_).trans (Nat.mul_le_mul hd.le hQ)
  · have := totalDegree_le_of_dvd_of_isDomain h hQ0
    omega
  · rw [heval, (mem_filter.mp hx).2, map_zero]

lemma geom_irreducible {D p : ℕ} [Fact p.Prime] (hD : 2 ≤ D)
    {F : MvPolynomial (Fin 2) (ZMod p)} (hF : Irreducible F) (hd : F.totalDegree = D)
    {A : Finset (Fin 2 → ZMod p)} (hz : ∀ x ∈ A, eval x F = 0) (hA : D * D < A.card)
    (L : Type) [Field L] [Algebra (ZMod p) L] :
    Irreducible (MvPolynomial.map (algebraMap (ZMod p) L) F) := by
  have hdeg : (MvPolynomial.map (algebraMap (ZMod p) L) F).totalDegree = D := by
    rw [← hd, totalDegree, support_map_of_injective _ (algebraMap (ZMod p) L).injective, totalDegree]
  refine ⟨fun h => ?_, fun G H hGH => ?_⟩
  · have := (isUnit_iff_totalDegree_of_isReduced.mp h).2
    omega
  by_contra! hn
  obtain ⟨hG, hH⟩ : G ≠ 0 ∧ H ≠ 0 := mul_ne_zero_iff.mp fun h => by
    rw [hGH, h, totalDegree_zero] at hdeg
    omega
  have pos (Q : MvPolynomial (Fin 2) L) (h0 : Q ≠ 0) (hU : ¬ IsUnit Q) : 0 < Q.totalDegree :=
    Nat.pos_of_ne_zero fun h => hU <| isUnit_iff_totalDegree_of_isReduced.mpr
      ⟨isUnit_iff_ne_zero.mpr fun hc => h0 <|
        (totalDegree_eq_zero_iff_eq_C.mp h).trans (by rw [hc, map_zero]), h⟩
  have := pos G hG hn.1
  have := pos H hH hn.2
  have sum : G.totalDegree + H.totalDegree = D := by
    rw [← totalDegree_mul_of_isDomain hG hH, ← hGH, hdeg]
  have := card_filter_eval_le_of_lt_deg hF hd hz hG (by omega)
  have := card_filter_eval_le_of_lt_deg hF hd hz hH (by omega)
  have : A ⊆ A.filter (fun x => eval (algebraMap (ZMod p) L ∘ x) G = 0) ∪
      A.filter (fun x => eval (algebraMap (ZMod p) L ∘ x) H = 0) := fun x hx => by
    rw [← filter_or, mem_filter, ← mul_eq_zero, ← eval_mul, ← hGH, ← map_eval, hz x hx, map_zero]
    exact ⟨hx, rfl⟩
  have := (card_le_card this).trans (card_union_le _ _)
  have : D * G.totalDegree + D * H.totalDegree = D * D := by rw [← mul_add, sum]
  omega

lemma exists_smooth_subset {D p : ℕ} [Fact p.Prime] (hD : 2 ≤ D) (hDp : D < p)
    {F : MvPolynomial (Fin 2) (ZMod p)} (hF : Irreducible F) (hd : F.totalDegree = D)
    {A : Finset (Fin 2 → ZMod p)} (hz : ∀ x ∈ A, eval x F = 0) :
    ∃ i : Fin 2, ∃ T ⊆ A, A.card ≤ T.card + D * (D - 1) ∧ ∀ x ∈ T, eval x (pderiv i F) ≠ 0 := by
  obtain ⟨s, hs, i, hi⟩ : ∃ s ∈ F.support, ∃ i, s i ≠ 0 := by
    by_contra! h
    have := (totalDegree_eq_zero_iff _ F).mpr h
    omega
  obtain ⟨m, rfl⟩ : ∃ m, m + .single i 1 = s :=
    ⟨_, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hi))⟩
  have hsi := ((monomial_le_degreeOf i hs).trans (degreeOf_le_totalDegree F i)).trans_lt (hd ▸ hDp)
  simp at hsi
  have hG : pderiv i F ≠ 0 := fun h => by
    have := congrArg (coeff m) h
    rw [coeff_pderiv, coeff_zero, mul_eq_zero, ← Nat.cast_add_one, ZMod.natCast_eq_zero_iff] at this
    exact this.elim (mem_support_iff.mp hs) (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) hsi)
  have hGd : (pderiv i F).totalDegree ≤ D - 1 := Finset.sup_le fun m hm => by
    rw [mem_support_iff, coeff_pderiv] at hm
    have := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hm))
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at this
    omega
  refine ⟨i, A.filter fun x => ¬eval x (pderiv i F) = 0, filter_subset _ _, ?_,
    fun x hx => (mem_filter.mp hx).2⟩
  have := (plane_bezout F _ hF.prime (fun h => by
    have := totalDegree_le_of_dvd_of_isDomain h hG
    omega) (A.filter fun x => eval x (pderiv i F) = 0) (fun x hx => hz x (mem_filter.mp hx).1)
    fun x hx => (mem_filter.mp hx).2).trans (Nat.mul_le_mul hd.le hGd)
  have := card_filter_add_card_filter_not (s := A) fun x => eval x (pderiv i F) = 0
  omega

end OMA.R_Green68_green_68_R2_H2_R1_H1_Proof

theorem OMA.solution : OMA.R_Green68_green_68_variants_bounded_intersection_R1_H2_R2_H1_R1.H1 :=
  fun _ _ _ hD hDp _ hF hd _ hz hA =>
    ⟨OMA.R_Green68_green_68_R2_H2_R1_H1_Proof.geom_irreducible hD hF hd hz hA,
      OMA.R_Green68_green_68_R2_H2_R1_H1_Proof.exists_smooth_subset hD hDp hF hd hz⟩
