import OMAReductions.R_mo_233002_R1

-- Reduction mo-233002.R1.H1.R1
-- Credit: @qixingyiguan

namespace OMA.R_mo_233002_R1_H1_R1
open scoped ContDiff Manifold

/-- Integral coordinates with polynomial laws and triangular translations. -/
def H1 : Prop :=
  ∀ (Γ : Type) [Group Γ] [Group.FG Γ] [Group.IsNilpotent Γ] [IsMulTorsionFree Γ],
    ∃ (d : ℕ) (e : Γ ≃ (Fin d → ℤ)),
    (∃ P : Fin d → MvPolynomial (Fin d ⊕ Fin d) ℚ,
      ∀ x y : Γ, ∀ i, (e (x*y) i : ℚ) = MvPolynomial.eval
        (Sum.elim (fun j => (e x j : ℚ)) (fun j => (e y j : ℚ))) (P i)) ∧
    (∃ Q : Fin d → MvPolynomial (Fin d) ℚ,
      ∀ x : Γ, ∀ i, (e x⁻¹ i : ℚ) = MvPolynomial.eval (fun j => (e x j : ℚ)) (Q i)) ∧
    ∀ (x : Γ) (i : Fin d) (z : ℤ),
      let y := e (x * e.symm (Pi.single i z))
      (∀ j : Fin d, j < i → y j = e x j) ∧ y i = e x i + z

/-- Extension of the laws from the integer grid. No topological condition
on the image or on the quotient is assumed. -/
def H2 : Prop :=
  ∀ (Γ : Type) [Group Γ] [Group.IsNilpotent Γ] (d : ℕ) (e : Γ ≃ (Fin d → ℤ)),
    ((∃ P : Fin d → MvPolynomial (Fin d ⊕ Fin d) ℚ,
      ∀ x y : Γ, ∀ i, (e (x*y) i : ℚ) = MvPolynomial.eval
        (Sum.elim (fun j => (e x j : ℚ)) (fun j => (e y j : ℚ))) (P i)) ∧
    (∃ Q : Fin d → MvPolynomial (Fin d) ℚ,
      ∀ x : Γ, ∀ i, (e x⁻¹ i : ℚ) = MvPolynomial.eval (fun j => (e x j : ℚ)) (Q i)) ∧
    ∀ (x : Γ) (i : Fin d) (z : ℤ),
      let y := e (x * e.symm (Pi.single i z))
      (∀ j : Fin d, j < i → y j = e x j) ∧ y i = e x i + z) →
    ∃ op : Group (EuclideanSpace ℝ (Fin d)),
      let N := EuclideanSpace ℝ (Fin d)
      letI : Group N := op
      let grid := fun v : Fin d → ℤ => WithLp.toLp 2 (fun i => (v i : ℝ))
      LieGroup (modelWithCornersSelf ℝ N) ∞ N ∧ Group.IsNilpotent N ∧
      (∀ x y : Γ, grid (e (x*y)) = grid (e x) * grid (e y)) ∧
      ∀ (x : N) (i : Fin d) (z : ℤ),
        let y := x * grid (Pi.single i z)
        (∀ j : Fin d, j < i → y j = x j) ∧ y i = x i + z

/-- Under triangular right multiplication, reduce a coset representative
into the unit cube. Induct on the length of the normalized prefix. -/
lemma cube {d : ℕ} [Group (EuclideanSpace ℝ (Fin d))]
    (L : Subgroup (EuclideanSpace ℝ (Fin d)))
    (step : ∀ (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) (z : ℤ),
      ∃ a ∈ L, (∀ j : Fin d, j < i → (x * a) j = x j) ∧ (x * a) i = x i + z)
    (q : EuclideanSpace ℝ (Fin d) ⧸ L) :
    ∃ x : EuclideanSpace ℝ (Fin d), QuotientGroup.mk x = q ∧
      ∀ j : Fin d, 0 ≤ x j ∧ x j ≤ 1 := by
  have normalizeFirst : ∀ n : ℕ, n ≤ d →
      ∃ x : EuclideanSpace ℝ (Fin d), QuotientGroup.mk x = q ∧
        ∀ j : Fin d, j.val < n → 0 ≤ x j ∧ x j ≤ 1 := by
    intro n
    induction n with
    | zero =>
      intro _
      obtain ⟨x,hx⟩ := QuotientGroup.mk_surjective q
      exact ⟨x,hx,fun j hj => (Nat.not_lt_zero _ hj).elim⟩
    | succ n ih =>
      intro hn
      obtain ⟨x,hx,old⟩ := ih (by omega)
      let i : Fin d := ⟨n,hn⟩
      obtain ⟨a,ha,prev,now⟩ := step x i (-⌊x i⌋)
      refine ⟨x*a,(QuotientGroup.mk_mul_of_mem x ha).trans hx,?_⟩
      intro j hj
      by_cases h : j.val < n
      · rw [prev j h]
        exact old j h
      have ji : j = i := Fin.ext (show j.val = n by omega)
      subst j
      rw [now,Int.cast_neg,← sub_eq_add_neg]
      exact ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  obtain ⟨x,hx,b⟩ := normalizeFirst d le_rfl
  exact ⟨x,hx,fun j => b j j.isLt⟩

theorem main : H1 → H2 → OMA.R_mo_233002_R1.H1 := by
  intro coords extend Γ _ _ _ _
  obtain ⟨d,e,h⟩ := coords Γ
  obtain ⟨op,lie,nilp,mul,shift⟩ := extend Γ d e h
  let N := EuclideanSpace ℝ (Fin d)
  let : Group N := op
  let : LieGroup (modelWithCornersSelf ℝ N) ∞ N := lie
  let : IsTopologicalGroup N := topologicalGroup_of_lieGroup (modelWithCornersSelf ℝ N) ∞
  let grid : (Fin d → ℤ) → N := fun v => WithLp.toLp 2 (fun i => (v i : ℝ))
  let f : Γ →* N := MonoidHom.mk' (fun x => grid (e x)) mul
  let E : N ≃ₜ (Fin d → ℝ) := (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
  have emb : Topology.IsEmbedding grid := by
    have casts : Topology.IsEmbedding (Pi.map (fun _ : Fin d => ((↑) : ℤ → ℝ))) :=
      Topology.IsEmbedding.piMap (fun _ => Real.isClosedEmbedding_intCast.1)
    exact E.symm.isEmbedding.comp casts
  refine ⟨d,op,lie,nilp,f,emb.injective.comp e.injective,?_,?_⟩
  · have hd : IsDiscrete (Set.range grid) := emb.isInducing.isDiscrete_range
    apply (isDiscrete_iff_discreteTopology (s := (f.range : Set N))).mp
    exact hd.mono (by rintro _ ⟨x,rfl⟩; exact ⟨e x,rfl⟩)
  · have step : ∀ (x : N) (i : Fin d) (z : ℤ),
        ∃ a ∈ f.range, (∀ j : Fin d, j < i → (x*a) j = x j) ∧ (x*a) i = x i + z := by
      intro x i z
      refine ⟨grid (Pi.single i z), ⟨e.symm (Pi.single i z),?_⟩,shift x i z⟩
      exact congrArg grid (e.apply_symm_apply _)
    have compact : IsCompact (Set.Icc (0 : Fin d → ℝ) 1) := isCompact_Icc
    apply isCompact_univ_iff.mp
    apply ((compact.image E.symm.continuous).image
      (QuotientGroup.continuous_mk (N := f.range))).of_isClosed_subset isClosed_univ
    intro q _
    obtain ⟨x,hx,b⟩ := cube f.range step q
    exact ⟨x,⟨E x,⟨fun i => (b i).1,fun i => (b i).2⟩,E.symm_apply_apply _⟩,hx⟩

end OMA.R_mo_233002_R1_H1_R1
