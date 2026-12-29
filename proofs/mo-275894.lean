import OMAStatements.S_mo_275894

open MvPolynomial OMA.S_mo_275894

namespace MirrorProjectiveSpace

private lemma partial_potential (n : ℕ) (i : Fin (n + 1)) :
    pderiv i (potential n) = 1 := by
  simp [potential, map_sum, pderiv_X, Pi.single_apply]

-- 沿对角线代入任一满足量子关系的元素，得到临界环上的代数同态。
private lemma diagonal (n : ℕ) (q : ℂ) {A : Type} [CommRing A] [Algebra ℂ A]
    (a : A) (ha : a ^ (n + 1) = algebraMap ℂ A q) :
    ∀ f ∈ jacobiIdeal n q, aeval (fun _ => a) f = 0 := by
  change jacobiIdeal n q ≤ RingHom.ker
    (aeval (R := ℂ) (fun _ : Fin (n + 1) => a))
  apply Ideal.span_le.mpr
  intro f hf
  change aeval (fun _ => a) f = 0
  rcases Set.mem_insert_iff.mp hf with rfl | ⟨i, rfl⟩
  · simp only [map_sub, map_prod, aeval_X, aeval_C, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ha, sub_self]
  · simp only [partial_potential, mul_one, map_sub, aeval_X, sub_self]

private lemma hyperplane_pow (n : ℕ) (q : ℂ) :
    AdjoinRoot.root (Polynomial.X ^ (n + 1) - Polynomial.C q) ^ (n + 1) =
    algebraMap ℂ _ q := by
  let P := Polynomial.X ^ (n + 1) - Polynomial.C q
  have h : Polynomial.aeval (AdjoinRoot.root P) P = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  unfold P at h
  rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at h
  exact h

private lemma presentation (n : ℕ) (q : ℂ) :
    let J := jacobiIdeal n q
    let P := Polynomial.X ^ (n + 1) - Polynomial.C q
    ∃ e : (MvPolynomial (Fin (n + 1)) ℂ ⧸ J) ≃ₐ[ℂ] AdjoinRoot P,
      ∀ i, e (Ideal.Quotient.mk J (X i)) = AdjoinRoot.root P := by
  intro J P
  let H := AdjoinRoot.root P
  let π := Ideal.Quotient.mk J
  -- 对数导数在商环中使每个坐标等于第零个坐标。
  have same (i : Fin (n + 1)) : π (X i) = π (X 0) := by
    apply Ideal.Quotient.eq.mpr
    have hi : X i * pderiv i (potential n) - X 0 * pderiv 0 (potential n) ∈ J :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self i))
    simpa only [partial_potential, mul_one] using hi
  have rel : (π (X 0)) ^ (n + 1) = algebraMap ℂ _ q := by
    have hp : π (∏ i, X i) = π (C q) :=
      Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_insert _ _))
    rw [map_prod, Finset.prod_congr rfl (fun i _ => same i), Finset.prod_const,
      Finset.card_univ, Fintype.card_fin] at hp
    exact hp
  let f := Ideal.Quotient.liftₐ J (aeval (fun _ => H)) (diagonal n q H (hyperplane_pow n q))
  have hf (i : Fin (n + 1)) : f (π (X i)) = H := by
    change aeval (fun _ => H) (X i : MvPolynomial (Fin (n + 1)) ℂ) = H
    exact aeval_X _ _
  let g := AdjoinRoot.liftAlgHom P (Algebra.ofId ℂ _) (π (X 0)) (by
    change Polynomial.aeval (π (X 0)) P = 0
    unfold P
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      rel, sub_self])
  have hg : g H = π (X 0) := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hfg : f.comp g = AlgHom.id ℂ _ := by
    apply AdjoinRoot.algHom_ext
    change f (g H) = H
    rw [hg, hf]
  have hgf : g.comp f = AlgHom.id ℂ _ := by
    apply Ideal.Quotient.algHom_ext ℂ
    apply MvPolynomial.algHom_ext
    intro i
    change g (f (π (X i))) = π (X i)
    rw [hf, hg, same i]
  exact ⟨AlgEquiv.ofAlgHom f g hfg hgf, hf⟩

private lemma count_roots (n : ℕ) (q : ℂ) (hq : q ≠ 0) :
    {z : ℂ | z ^ (n + 1) = q}.ncard = n + 1 := by
  let P := Polynomial.X ^ (n + 1) - Polynomial.C q
  have monic : P.Monic := Polynomial.monic_X_pow_sub_C q (Nat.succ_ne_zero _)
  have sep : P.Separable :=
    Polynomial.separable_X_pow_sub_C q (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) hq
  have roots : {z : ℂ | z ^ (n + 1) = q} = P.rootSet ℂ := by
    ext z
    rw [monic.mem_rootSet]
    simp [P, sub_eq_zero]
  rw [roots, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    Polynomial.card_rootSet_eq_natDegree sep (IsAlgClosed.splits _)]
  exact Polynomial.natDegree_X_pow_sub_C

end MirrorProjectiveSpace

open MirrorProjectiveSpace

theorem OMA.solution : type_of% @OMA.S_mo_275894.main := by
  intro n q hq J P H d
  obtain ⟨e, he⟩ := presentation n q
  have hw : e (Ideal.Quotient.mk J (potential n)) = d • H := by
    simp only [potential, map_sum, he, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, d, Nat.cast_smul_eq_nsmul, H, P, J]
  refine ⟨⟨e, he, hw⟩, ?_⟩
  have hd : d ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  let V := (fun x => aeval x (potential n)) '' zeroLocus ℂ J
  let T := (fun z : ℂ => d * z) '' {z | z ^ (n + 1) = q}
  -- 在临界点处求值，得到 Jacobi 环的复值特征。
  have hVS : V ⊆ spectrum ℂ (d • H) := by
    rw [← hw, AlgEquiv.spectrum_eq]
    rintro _ ⟨x, hx, rfl⟩
    let φ := Ideal.Quotient.liftₐ J (aeval x) (mem_zeroLocus_iff.mp hx)
    exact AlgHom.apply_mem_spectrum φ (Ideal.Quotient.mk J (potential n))
  -- 谱中的数除以 n+1 后满足 H 的幂关系。
  have hST : spectrum ℂ (d • H) ⊆ T := by
    have scale : spectrum ℂ (d • H) = (fun z : ℂ => d * z) '' spectrum ℂ H :=
      spectrum.unit_smul_eq_smul H (Units.mk0 d hd)
    rw [scale]
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨z, ?_, rfl⟩
    have hp := spectrum.pow_mem_pow H (n + 1) hz
    rw [hyperplane_pow n q, spectrum.mem_iff] at hp
    change z ^ (n + 1) = q
    by_contra h
    apply hp
    rw [← map_sub]
    exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h)).map _
  have hTV : T ⊆ V := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨fun _ => z, diagonal n q z hz, ?_⟩
    simp only [potential, map_sum, aeval_X, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, d]
  have hs := Set.Subset.antisymm hST (hTV.trans hVS)
  refine ⟨Set.Subset.antisymm hVS (hST.trans hTV), hs, ?_⟩
  rw [hs]
  unfold T
  rw [Set.ncard_image_of_injective _ (mul_right_injective₀ hd)]
  exact count_roots n q hq
