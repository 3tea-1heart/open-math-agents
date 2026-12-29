import OMAStatements.S_mo_347833_c2

namespace OMA.S_mo_347833_c2

open Set

/-! ### The two-point space `{0, 1} ⊆ ℝ` -/

/-- The two-point metric space. -/
abbrev S : Set ℝ := {0, 1}

theorem S_cases (z : S) : (z : ℝ) = 0 ∨ (z : ℝ) = 1 := by
  rcases z with ⟨z, hz⟩
  simpa using hz

instance : CompactSpace S := isCompact_iff_compactSpace.mp (Set.toFinite _).isCompact

instance : DiscreteTopology S := Finite.instDiscreteTopology

/-- The point `0`. -/
def p0 : S := ⟨0, by simp⟩

/-- The point `1`. -/
def p1 : S := ⟨1, by simp⟩

theorem p0_ne_p1 : p0 ≠ p1 := by
  intro h
  have := congrArg Subtype.val h
  simp [p0, p1] at this

theorem dist_p0_p1 : dist p0 p1 = 1 := by
  rw [Subtype.dist_eq, Real.dist_eq]
  simp [p0, p1]

theorem dist_of_ne {z w : S} (h : z ≠ w) : dist z w = 1 := by
  rw [Subtype.dist_eq, Real.dist_eq]
  have hne : (z : ℝ) ≠ w := fun e => h (Subtype.ext e)
  rcases S_cases z with hz | hz <;> rcases S_cases w with hw | hw
  · exact absurd (hz.trans hw.symm) hne
  · rw [hz, hw]; norm_num
  · rw [hz, hw]; norm_num
  · exact absurd (hz.trans hw.symm) hne

/-- The indicator partition of unity on `S`, indexed by `S`. -/
noncomputable def ind : PartitionOfUnity S S where
  toFun y := ⟨fun z => if z = y then 1 else 0, continuous_of_discreteTopology⟩
  locallyFinite' := locallyFinite_of_finite _
  nonneg' := fun y z => by
    show (0 : ℝ) ≤ if z = y then 1 else 0
    split_ifs <;> norm_num
  sum_eq_one' := fun z _ => by
    show ∑ᶠ y, (if z = y then (1 : ℝ) else 0) = 1
    rw [finsum_eq_single _ z (fun y hy => if_neg (Ne.symm hy)), if_pos rfl]
  sum_le_one' := fun z => by
    show ∑ᶠ y, (if z = y then (1 : ℝ) else 0) ≤ 1
    rw [finsum_eq_single _ z (fun y hy => if_neg (Ne.symm hy)), if_pos rfl]

theorem ind_apply (y z : S) : ind y z = if z = y then 1 else 0 := rfl

theorem ind_lip (y : S) : LipschitzWith 1 (ind y) := by
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  by_cases hzw : z = w
  · subst hzw; simp
  · rw [dist_of_ne hzw, ind_apply, ind_apply, Real.dist_eq]
    split_ifs <;> norm_num

theorem ind_maxLip : IsMaxLip ind 1 := by
  refine ⟨ind_lip, fun K hK => ?_⟩
  have h := (hK p0).dist_le_mul p0 p1
  rw [dist_p0_p1, ind_apply, ind_apply, if_pos rfl, if_neg (Ne.symm p0_ne_p1), Real.dist_eq] at h
  have : (1 : ℝ) ≤ K := by simpa using h
  exact_mod_cast this

theorem ind_sub : ind.IsSubordinate (fun y : S => ({y} : Set S)) := by
  intro y
  refine closure_minimal (fun z hz => ?_) isClosed_singleton
  by_contra hne
  exact hz (by rw [ind_apply, if_neg (show z ≠ y from hne)])

/-- A partition subordinate to the singletons has a function of Lipschitz constant at least `1`. -/
theorem no_small (K : NNReal) (hK : CanAlter (fun y : S => ({y} : Set S)) K) : 1 ≤ K := by
  obtain ⟨g, hg, hlip⟩ := hK
  have hz : ∀ y z : S, z ≠ y → g y z = 0 := fun y z hzy =>
    image_eq_zero_of_notMem_tsupport (fun h => hzy (hg y h))
  have h1 : g p0 p0 = 1 := by
    have := g.sum_eq_one (mem_univ p0)
    rwa [finsum_eq_single _ p0 (fun y hy => hz y p0 (Ne.symm hy))] at this
  have h0 : g p0 p1 = 0 := hz p0 p1 (Ne.symm p0_ne_p1)
  have h := (hlip p0).dist_le_mul p0 p1
  rw [dist_p0_p1, h1, h0, Real.dist_eq] at h
  have : (1 : ℝ) ≤ K := by simpa using h
  exact_mod_cast this

/-! ### Part 1 -/

theorem part1 (c : NNReal) (hc : 0 < c) :
    ((∀ (X ι : Type) [MetricSpace X] [CompactSpace X] (U : ι → Set X),
        (∀ i, IsOpen (U i)) → (⋃ i, U i) = Set.univ →
        ∀ (f : PartitionOfUnity ι X) (L : NNReal), f.IsSubordinate U → IsMaxLip f L → 0 < L →
          CanAlter U (L / c)) ↔ c ≤ 1) := by
  constructor
  · intro h
    by_contra hc1
    push_neg at hc1
    have hU : ∀ y : S, IsOpen ({y} : Set S) := fun y => isOpen_discrete _
    have hcov : (⋃ y : S, ({y} : Set S)) = Set.univ := by
      ext z; exact ⟨fun _ => mem_univ z, fun _ => mem_iUnion.mpr ⟨z, mem_singleton z⟩⟩
    have := no_small _ (h S S (fun y => {y}) hU hcov ind 1 ind_sub ind_maxLip one_pos)
    rw [one_div] at this
    have h2 : c⁻¹ < 1 := inv_lt_one_of_one_lt₀ hc1
    exact absurd this (not_le.mpr h2)
  · intro hc1 X ι _ _ U _ _ f L hf hL _
    exact ⟨f, hf, fun i => (hL.1 i).weaken (le_div_self (by positivity) hc hc1)⟩

/-! ### Part 2 -/

/-- The partition with the constant function `1` at `i` and `0` elsewhere. -/
noncomputable def single {X ι : Type} [MetricSpace X] [Finite ι] [DecidableEq ι] (i : ι) :
    PartitionOfUnity ι X where
  toFun j := ContinuousMap.const X (if j = i then 1 else 0)
  locallyFinite' := locallyFinite_of_finite _
  nonneg' := fun j x => by
    show (0 : ℝ) ≤ if j = i then 1 else 0
    split_ifs <;> norm_num
  sum_eq_one' := fun x _ => by
    show ∑ᶠ j, (if j = i then (1 : ℝ) else 0) = 1
    rw [finsum_eq_single _ i (fun j hj => if_neg hj), if_pos rfl]
  sum_le_one' := fun x => by
    show ∑ᶠ j, (if j = i then (1 : ℝ) else 0) ≤ 1
    rw [finsum_eq_single _ i (fun j hj => if_neg hj), if_pos rfl]

theorem part2_back {X ι : Type} [MetricSpace X] [Finite ι] (U : ι → Set X) (i : ι)
    (hi : U i = Set.univ) (K : NNReal) : CanAlter U K := by
  classical
  refine ⟨single i, fun j => ?_, fun j => ?_⟩
  · by_cases hj : j = i
    · subst hj; rw [hi]; exact subset_univ _
    · have h0 : ⇑((single i : PartitionOfUnity ι X) j) = 0 := by
        funext x
        show (if j = i then (1 : ℝ) else 0) = 0
        rw [if_neg hj]
      rw [tsupport, h0, Function.support_zero, closure_empty]
      exact empty_subset _
  · exact (LipschitzWith.const (if j = i then (1 : ℝ) else 0)).weaken (by positivity)

theorem part2_fwd {X ι : Type} [MetricSpace X] [CompactSpace X] [Finite ι] (U : ι → Set X)
    (f : PartitionOfUnity ι X) (L : NNReal) (hL : IsMaxLip f L) (hL0 : 0 < L)
    (hall : ∀ c : NNReal, 0 < c → CanAlter U (L / c)) : ∃ i, U i = Set.univ := by
  classical
  -- `X` is nonempty
  obtain ⟨x0⟩ : Nonempty X := by
    by_contra hX
    rw [not_nonempty_iff] at hX
    have := hL.2 0 (fun i => LipschitzWith.of_dist_le_mul fun x => isEmptyElim x)
    exact absurd hL0 (not_lt.mpr this)
  by_contra hno
  push_neg at hno
  have hy : ∀ i, ∃ y, y ∉ U i := fun i => by
    by_contra h
    push_neg at h
    exact hno i (eq_univ_of_forall h)
  choose y hy using hy
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp (isCompact_univ (X := X)).isBounded
  have hC0 : 0 ≤ C := (dist_self x0).symm.le.trans (hC (mem_univ x0) (mem_univ x0))
  haveI := Fintype.ofFinite ι
  set m : ℝ := (Fintype.card ι : ℝ) with hm
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  set t : ℝ := 2 * (m * C + 1) with ht
  have ht0 : 0 < t := by positivity
  obtain ⟨g, hg, hlip⟩ := hall (L * t.toNNReal) (mul_pos hL0 (Real.toNNReal_pos.mpr ht0))
  have hK : ((L / (L * t.toNNReal) : NNReal) : ℝ) = 1 / t := by
    rw [NNReal.coe_div, NNReal.coe_mul, Real.coe_toNNReal _ ht0.le]
    have : (L : ℝ) ≠ 0 := by exact_mod_cast hL0.ne'
    field_simp
  have hbound : ∀ i, g i x0 ≤ 1 / t * C := by
    intro i
    have hzero : g i (y i) = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy i (hg i h))
    have h1 := (hlip i).dist_le_mul x0 (y i)
    rw [hK, hzero, Real.dist_eq, sub_zero, abs_of_nonneg (g.nonneg i x0)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hC (mem_univ _) (mem_univ _)) (by positivity))
  have hsum : (1 : ℝ) ≤ m * (1 / t * C) := by
    have h1 := g.sum_eq_one (mem_univ x0)
    rw [finsum_eq_sum_of_fintype] at h1
    have h2 : ∑ i, g i x0 ≤ ∑ _i : ι, 1 / t * C := Finset.sum_le_sum fun i _ => hbound i
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
    rw [hm]
    linarith
  have : m * (1 / t * C) < 1 := by
    rw [ht]
    rw [show m * (1 / (2 * (m * C + 1)) * C) = (m * C) / (2 * (m * C + 1)) by ring]
    rw [div_lt_one (by positivity)]
    nlinarith [mul_nonneg hm0 hC0]
  linarith

theorem main_proof :
    (∀ c : NNReal, 0 < c →
      ((∀ (X ι : Type) [MetricSpace X] [CompactSpace X] (U : ι → Set X),
          (∀ i, IsOpen (U i)) → (⋃ i, U i) = Set.univ →
          ∀ (f : PartitionOfUnity ι X) (L : NNReal), f.IsSubordinate U → IsMaxLip f L → 0 < L →
            CanAlter U (L / c)) ↔ c ≤ 1)) ∧
    (∀ (X ι : Type) [MetricSpace X] [CompactSpace X] [Finite ι] (U : ι → Set X),
        (∀ i, IsOpen (U i)) → (⋃ i, U i) = Set.univ →
        ∀ (f : PartitionOfUnity ι X) (L : NNReal), f.IsSubordinate U → IsMaxLip f L → 0 < L →
          ((∀ c : NNReal, 0 < c → CanAlter U (L / c)) ↔ ∃ i, U i = Set.univ)) := by
  refine ⟨part1, fun X ι _ _ _ U _ _ f L _ hL hL0 => ⟨part2_fwd U f L hL hL0, ?_⟩⟩
  rintro ⟨i, hi⟩ c _
  exact part2_back U i hi _

end OMA.S_mo_347833_c2

theorem OMA.solution : type_of% @OMA.S_mo_347833_c2.main := OMA.S_mo_347833_c2.main_proof
