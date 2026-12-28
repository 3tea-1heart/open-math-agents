import OMAReductions.R_wp_margulis_R2

-- Credit: @bigdegenenergy

noncomputable section

open MeasureTheory OMA.S_wp_margulis Set
open scoped Pointwise ENNReal

namespace OMA.MargulisR2H1

private lemma q1 {k : ℕ} {a : SL k} (h : ∀ i j, i ≠ j → a.1 i j = 0) : ∏ i, a.1 i i = 1 :=
  (Matrix.det_of_isUpperTriangular fun i j hij => h i j hij.ne').symm.trans a.2

private abbrev q7 (k : ℕ) : Submodule ℝ (Fin k → ℝ) :=
  LinearMap.ker (∑ i, LinearMap.proj i)

private def q8 (k : ℕ) : Multiplicative (q7 k) →* SL k :=
  MonoidHom.mk' (fun w => ⟨Matrix.diagonal fun i => Real.exp (w.toAdd.1 i), by
    rw [Matrix.det_diagonal, ← Real.exp_sum,
      show ∑ i, w.toAdd.1 i = 0 from (LinearMap.sum_apply ..).symm.trans w.toAdd.2,
      Real.exp_zero]⟩)
    fun u v => Subtype.ext <| by
      simp [Real.exp_add]; exact (Matrix.diagonal_mul_diagonal _ _).symm

private lemma q13 (k : ℕ) (a : SL k) : a ∈ (q8 k).range ↔ IsPositiveDiagonal a := by
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨fun i j hij => Matrix.diagonal_apply_ne _ hij, fun i => ?_⟩
    change 0 < Matrix.diagonal _ i i
    simp [Real.exp_pos]
  · intro ha
    have hv : (fun i => Real.log (a.1 i i)) ∈ q7 k := by
      simp [← Real.log_prod fun i _ => (ha.2 i).ne', q1 ha.1]
    exact ⟨.ofAdd ⟨_, hv⟩, Subtype.ext <|
      (congrArg Matrix.diagonal (funext fun i => Real.exp_log (ha.2 i))).trans
        (Matrix.IsDiag.diagonal_diag fun i j => ha.1 i j)⟩

private lemma q14 (k : ℕ) : Continuous fun w => q8 k (.ofAdd w) :=
  (Continuous.matrix_diagonal (continuous_pi fun i =>
    ((continuous_apply i).comp continuous_subtype_val).rexp)).subtype_mk _

private lemma q4 (k : ℕ) : IsClosed {a : SL k | IsPositiveDiagonal a} := by
  have heq : {a : SL k | IsPositiveDiagonal a} =
      {a | (∀ i j, i ≠ j → a.1 i j = 0) ∧ ∀ i, 0 ≤ a.1 i i} := by
    ext a
    refine and_congr_right fun h => forall_congr' fun i => ⟨le_of_lt, fun h2 => h2.lt_of_ne' ?_⟩
    exact Finset.prod_ne_zero_iff.1 ((q1 h).trans_ne one_ne_zero) i (Finset.mem_univ i)
  have hc : ∀ i j, Continuous fun a : SL k => a.1 i j := fun i j => by fun_prop
  simp only [heq, ofPred_and, ofPred_forall]
  exact (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq (hc i j) continuous_const).inter
    (isClosed_iInter fun i => isClosed_le continuous_const (hc i i))

end OMA.MargulisR2H1

open OMA.MargulisR2H1 in
theorem OMA.solution : OMA.R_wp_margulis_R2.H1 := by
  intro k hk μ hprob hinv herg x hxpos
  let : MeasurableSpace (LatticeSpace k) := borel (LatticeSpace k)
  have : BorelSpace (LatticeSpace k) := ⟨rfl⟩
  have : DiscreteTopology (integerSubgroup k) :=
    Matrix.SpecialLinearGroup.discreteSpecialLinearGroupIntRangeSL
  have hA : ∀ a, a ∈ (q8 k).range ↔ IsPositiveDiagonal a := q13 k
  let f : q7 k → LatticeSpace k := fun w => q8 k (.ofAdd w) • x
  have hf_cont : Continuous f := (q14 k).smul continuous_const
  have hf_add : ∀ u v, f (u + v) = q8 k (.ofAdd u) • f v := fun u v => by
    simp only [f, ofAdd_add, map_mul, mul_smul]
  have hm : ∀ C : Set (q7 k), IsClosed C → MeasurableSet (f '' C) := fun C hC => by
    rw [← inter_univ C, ← Metric.iUnion_closedBall_nat (0 : q7 k), inter_iUnion, image_iUnion]
    exact .iUnion fun n =>
      (((isCompact_closedBall _ _).inter_left hC).image hf_cont).measurableSet
  have hO : {y | ∃ a ∈ (q8 k).range, a • x = y} = range f :=
    Set.ext fun y => ⟨fun ⟨_, ⟨w, hw⟩, h⟩ => ⟨w.toAdd, (congrArg (· • x) hw).trans h⟩,
      fun ⟨w, h⟩ => ⟨_, ⟨_, rfl⟩, h⟩⟩
  have hO_one : μ (range f) = 1 := by
    refine (herg _ (image_univ (f := f) ▸ hm _ isClosed_univ) fun a ha => ?_).resolve_left
      (pos_iff_ne_zero.1 (by simpa only [← hO, hA] using hxpos))
    have hst : ∀ b ∈ (q8 k).range, ∀ y ∈ range f, b • y ∈ range f := by
      rintro _ ⟨u, rfl⟩ _ ⟨w, rfl⟩
      exact ⟨_, hf_add u.toAdd w⟩
    have ha' := (hA a).2 ha
    exact (Subset.antisymm (fun y h => by simpa using hst _ (inv_mem ha') _ h)
      (hst a ha')).eventuallyEq
  let H : AddSubgroup (q7 k) := ((MulAction.stabilizer (SL k) x).comap (q8 k)).toAddSubgroup'
  have hO_closed : IsClosed (range f) := by
    by_cases hS : Submodule.span ℝ (H : Set (q7 k)) = ⊤
    · let b := Module.Basis.ofSpan hS.ge
      have := FiniteDimensional.fintypeBasisIndex b
      have key : range f = f '' closure (ZSpan.fundamentalDomain b) := by
        refine Subset.antisymm ?_ (image_subset_range _ _)
        rintro _ ⟨w, rfl⟩
        have hfl : f (ZSpan.floor b w) = x :=
          (Submodule.span_le (p := H.toIntSubmodule)).2 (Module.Basis.ofSpan_subset _)
            (ZSpan.floor b w).2
        refine ⟨_, subset_closure (ZSpan.fract_mem_fundamentalDomain b w), ?_⟩
        have := hf_add (ZSpan.fract b w) (ZSpan.floor b w)
        rw [hfl, show ZSpan.fract b w + ZSpan.floor b w = w from sub_add_cancel _ _] at this
        exact this.symm
      rw [key]
      exact ((ZSpan.fundamentalDomain_isBounded b).isCompact_closure.image hf_cont).isClosed
    · exfalso
      obtain ⟨ℓ, hℓ, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hS)
      obtain ⟨v₀, hv₀⟩ := LinearMap.surjective_of_ne_zero hℓ 1
      have hℓ_cont := ℓ.continuous_of_finiteDimensional
      have hfib : ∀ u v, f u = f v → ℓ u = ℓ v := fun u v h => by
        have hmem : -v + u ∈ H := show q8 k (.ofAdd (-v + u)) • x = x by
          simpa [mul_smul, inv_smul_eq_iff] using h
        exact (by simpa [neg_add_eq_zero] using hker (Submodule.subset_span hmem) :
          ℓ v = ℓ u).symm
      let S₀ := f '' (ℓ ⁻¹' Ico 0 1)
      have hS₀ : MeasurableSet S₀ := by
        obtain ⟨F, hF, -, hU, -⟩ := (isOpen_Iio.preimage hℓ_cont).exists_iUnion_isClosed
        rw [show S₀ = ⋃ m, f '' (ℓ ⁻¹' Ici 0 ∩ F m) by
          rw [← image_iUnion, ← inter_iUnion, hU]; rfl]
        exact .iUnion fun m => hm _ ((isClosed_Ici.preimage hℓ_cont).inter (hF m))
      let T : ℤ → Set (LatticeSpace k) := fun n => f '' (ℓ ⁻¹' Ico (n : ℝ) (n + 1))
      have hT : ∀ n : ℤ, (q8 k (.ofAdd (-((n : ℝ) • v₀))) • ·) ⁻¹' S₀ = T n :=
        fun n => by
        ext y
        constructor
        · rintro ⟨w, hw, h⟩
          refine ⟨(n : ℝ) • v₀ + w, by simpa [hv₀] using hw, ?_⟩
          rw [hf_add, h]; simp
        · rintro ⟨w, hw, rfl⟩
          exact ⟨_, by simpa [hv₀] using hw, hf_add (-((n : ℝ) • v₀)) w⟩
      have hd : Pairwise fun m n => Disjoint (T m) (T n) := fun m n h =>
        Set.disjoint_left.2 fun y ⟨u, hu, hy⟩ ⟨v, hv, hy'⟩ =>
          (pairwise_disjoint_Ico_intCast ℝ h).le_bot
            ⟨hu, show ℓ u ∈ _ from hfib v u (hy'.trans hy.symm) ▸ hv⟩
      have htsum : (1 : ℝ≥0∞) = ∑' _ : ℤ, μ S₀ := by
        have hU : range f = ⋃ n, T n := by
          rw [← image_iUnion, ← preimage_iUnion, iUnion_Ico_intCast, preimage_univ, image_univ]
        rw [← hO_one, hU,
          measure_iUnion hd fun n => hT n ▸ hS₀.preimage (measurable_const_smul _)]
        refine tsum_congr fun n => ?_
        rw [← hT]
        exact (MeasurePreserving.mk (measurable_const_smul _)
          (hinv _ ((hA _).1 ⟨_, rfl⟩))).measure_preimage hS₀.nullMeasurableSet
      rcases eq_or_ne (μ S₀) 0 with h0 | h0 <;>
        simp [h0] at htsum
  refine ⟨_, hA, ?_, ?_, ?_⟩
  · rw [show ((q8 k).range : Set (SL k)) = {a | IsPositiveDiagonal a} from Set.ext hA]
    exact q4 k
  · exact (isConnected_range (q14 k) :)
  · dsimp only
    rw [hO]
    exact ⟨hO_closed, hO_one⟩

end
