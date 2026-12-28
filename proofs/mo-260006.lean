import OMAStatements.S_mo_260006

open CategoryTheory CategoryTheory.Abelian

namespace OMA.S_mo_260006

/-- 将正合列的中间项换到加法坐标，并记录商同构对代表元的作用。 -/
private theorem quotientToKernel {A B D E V : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup D] [AddCommGroup E] [AddCommGroup V]
    (i : A →+ B) (g : B →+ D) (δ : D →+ E) (u : B ≃+ V)
    (h₁ : Function.Exact i g) (h₂ : Function.Exact g δ) :
    ∃ e : (V ⧸ (u.toAddMonoidHom.comp i).range) ≃+ δ.ker,
      ∀ x : B, (e (QuotientAddGroup.mk (u x))).val = g x := by
  let f := g.comp u.symm.toAddMonoidHom
  have hk : (u.toAddMonoidHom.comp i).range = f.ker := by
    ext v
    change (∃ a, u (i a) = v) ↔ g (u.symm v) = 0
    rw [h₁]
    exact exists_congr fun _ => u.eq_symm_apply.symm
  have hr : f.range = δ.ker := by
    ext y
    change (∃ v, g (u.symm v) = y) ↔ δ y = 0
    rw [h₂]
    exact (u.symm.surjective.exists (p := fun t => g t = y)).symm
  refine ⟨(QuotientAddGroup.quotientAddEquivOfEq hk).trans
    ((QuotientAddGroup.quotientKerEquivRange f).trans (AddEquiv.addSubgroupCongr hr)), ?_⟩
  intro x
  change g (u.symm (u x)) = g x
  rw [u.symm_apply_apply]

/-- 闭的可数周期群是 Baire 空间，某个单点有内点，平移即可得到离散性。 -/
private theorem discretePeriods {V : Type} [NormedAddCommGroup V] [CompleteSpace V]
    (P : AddSubgroup V) [Countable P] (hc : IsClosed (P : Set V)) :
    DiscreteTopology P := by
  have : CompleteSpace P := hc.completeSpace_coe
  obtain ⟨x, hx⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun x : P => ({x} : Set P)) (fun _ => isClosed_singleton) (Set.iUnion_of_singleton P)
  apply (AddAction.IsPretransitive.discreteTopology_iff P x).mpr
  have he : interior ({x} : Set P) = {x} :=
    Set.eq_singleton_iff_nonempty_unique_mem.mpr
      ⟨hx, fun _ h => Set.mem_singleton_iff.mp (interior_subset h)⟩
  exact he ▸ isOpen_interior

/-- 实线性无关的周期可以扩充成实基，其整数张成是离散的。 -/
private theorem discreteSpan {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {n : ℕ} {p : Fin n → V} (h : LinearIndependent ℝ p) :
    DiscreteTopology (Submodule.span ℤ (Set.range p)) := by
  let b := Module.Basis.extend h.linearIndepOn_id
  have := Module.Finite.finite_basis b
  have hsub : Set.range p ⊆ Set.range b := by
    rw [Module.Basis.range_extend]
    exact h.linearIndepOn_id.subset_extend _
  exact DiscreteTopology.of_subset
    (s := (Submodule.span ℤ (Set.range b) : Set V))
    (t := (Submodule.span ℤ (Set.range p) : Set V))
    (inferInstanceAs (DiscreteTopology (Submodule.span ℤ (Set.range b))))
    (Submodule.span_mono hsub)

private theorem hausdorffCriterion {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (n : ℕ) (p : Fin n → V) (hp : LinearIndependent ℤ p) :
    T2Space (V ⧸ (Submodule.span ℤ (Set.range p)).toAddSubgroup) ↔
      LinearIndependent ℝ p := by
  let P := (Submodule.span ℤ (Set.range p)).toAddSubgroup
  constructor
  · intro h
    have hc : IsClosed (P : Set V) := QuotientAddGroup.t1Space_iff.mp inferInstance
    have : Countable P := inferInstanceAs (Countable (Submodule.span ℤ (Set.range p)))
    have hd : DiscreteTopology (Submodule.span ℤ (Set.range p)) := discretePeriods P hc
    rw [linearIndependent_iff_card_eq_finrank_span,
      Real.finrank_eq_int_finrank_of_discrete hd]
    exact (finrank_span_eq_card hp).symm
  · intro h
    have : DiscreteTopology P := discreteSpan h
    have : IsClosed (P : Set V) := AddSubgroup.isClosed_of_discrete
    change T2Space (V ⧸ P)
    infer_instance

end OMA.S_mo_260006

open OMA.S_mo_260006

theorem OMA.solution : type_of% @OMA.S_mo_260006.main := by
  intro C _ J _ _ Z O U ι exp h₀ hs V _ _ _ u δ P
  constructor
  · apply quotientToKernel (Sheaf.H.map ι 2) (Sheaf.H.map exp 2) δ u
    · exact (ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₂' Z hs 2)
    · exact (ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₃' Z hs 2 3 rfl)
  · intro n p hp hP
    rw [← hP]
    exact hausdorffCriterion n p hp
