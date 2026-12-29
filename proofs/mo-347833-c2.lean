import OMAStatements.S_mo_347833_c2

namespace OMA.P_mo_347833_c2
open OMA.S_mo_347833_c2

/-- The ramp of slope `1 / s` around `0`, cut off at `0` and `1`. -/
noncomputable def ramp (s x : ℝ) : ℝ := max 0 (min 1 (x / s + 1 / 2))

theorem ramp_cont (s : ℝ) : Continuous (ramp s) := by
  unfold ramp
  fun_prop

theorem ramp_nonneg (s x : ℝ) : 0 ≤ ramp s x := le_max_left _ _

theorem ramp_le_one (s x : ℝ) : ramp s x ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem ramp_lip (s : NNReal) : LipschitzWith s⁻¹ (ramp s) := by
  have h : LipschitzWith s⁻¹ (fun x : ℝ => x / s + 1 / 2) := by
    refine LipschitzWith.of_dist_le_mul fun x y => le_of_eq ?_
    rw [dist_add_right, Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, NNReal.abs_eq,
      NNReal.coe_inv, div_eq_inv_mul]
  exact (h.const_min 1).const_max 0

theorem ramp_eq_zero {s x : ℝ} (hs : 0 < s) (h : x ≤ -(s / 2)) : ramp s x = 0 := by
  refine max_eq_left ((min_le_right _ _).trans ?_)
  have : x / s ≤ -(1 / 2) := by
    rw [div_le_iff₀ hs]
    linarith
  linarith

theorem ramp_eq_one {s x : ℝ} (hs : 0 < s) (h : s / 2 ≤ x) : ramp s x = 1 := by
  have : 1 / 2 ≤ x / s := by
    rw [le_div_iff₀ hs]
    linarith
  unfold ramp
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

/-- The interval `[-1, 1]`. -/
abbrev J : Type := Set.Icc (-1 : ℝ) 1

/-- The two ramps on `[-1, 1]`. -/
noncomputable def two (s : ℝ) : PartitionOfUnity Bool J where
  toFun i := ⟨fun x => if i then ramp s x else 1 - ramp s x, by
    have := (ramp_cont s).comp (continuous_subtype_val (p := fun x => x ∈ Set.Icc (-1 : ℝ) 1))
    cases i
    · exact continuous_const.sub this
    · exact this⟩
  locallyFinite' := locallyFinite_of_finite _
  nonneg' i x := by
    change (0 : ℝ) ≤ if i then ramp s x else 1 - ramp s x
    have := ramp_nonneg s x
    have := ramp_le_one s x
    split_ifs <;> linarith
  sum_eq_one' x _ := by
    rw [finsum_eq_sum_of_fintype]
    simp
  sum_le_one' x := by
    rw [finsum_eq_sum_of_fintype]
    simp

/-- The cover of `[-1, 1]` by `[-1, 1/2)` and `(-1/2, 1]`. -/
def cov (i : Bool) : Set J := if i then {x | -(1 / 2) < (x : ℝ)} else {x | (x : ℝ) < 1 / 2}

/-- The partition of unity whose `i`-th member is one. -/
noncomputable def single {X ι : Type} [TopologicalSpace X] [Finite ι] [DecidableEq ι] (i : ι) :
    PartitionOfUnity ι X where
  toFun j := ContinuousMap.const X (if j = i then 1 else 0)
  locallyFinite' := locallyFinite_of_finite _
  nonneg' j x := by
    change (0 : ℝ) ≤ if j = i then 1 else 0
    split_ifs <;> norm_num
  sum_eq_one' x _ := by
    have := Fintype.ofFinite ι
    rw [finsum_eq_sum_of_fintype]
    simp
  sum_le_one' x := by
    have := Fintype.ofFinite ι
    rw [finsum_eq_sum_of_fintype]
    simp

theorem zero_of_sub {X ι : Type} [MetricSpace X] {U : ι → Set X} {g : PartitionOfUnity ι X}
    (hg : g.IsSubordinate U) {i : ι} {y : X} (hy : y ∉ U i) : g i y = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hy (hg i h)

theorem part1 (c : NNReal) (hc : 0 < c)
    (H : ∀ (X ι : Type) [MetricSpace X] [CompactSpace X] (U : ι → Set X),
          (∀ i, IsOpen (U i)) → (⋃ i, U i) = Set.univ →
          ∀ (f : PartitionOfUnity ι X) (L : NNReal), f.IsSubordinate U → IsMaxLip f L → 0 < L →
            CanAlter U (L / c)) : c ≤ 1 := by
  by_contra hc1
  rw [not_le] at hc1
  have hc1r : (1 : ℝ) < c := hc1
  have key : ∀ (g : PartitionOfUnity Bool J) (K : NNReal),
      g.IsSubordinate cov → (∀ i, LipschitzWith K (g i)) → 1 ≤ K := by
    intro g K hg hK
    let a : J := ⟨-(1 / 2), by norm_num, by norm_num⟩
    let b : J := ⟨1 / 2, by norm_num, by norm_num⟩
    have h0 : g true a = 0 := zero_of_sub hg (by simp [cov, a])
    have h0' : g false b = 0 := zero_of_sub hg (by simp [cov, b])
    have h1 := g.sum_eq_one (Set.mem_univ b)
    rw [finsum_eq_sum_of_fintype, Fintype.sum_bool, h0', add_zero] at h1
    have h := (hK true).dist_le_mul b a
    rw [h1, h0, Subtype.dist_eq, Real.dist_eq, Real.dist_eq] at h
    have h2 : |((b : ℝ)) - (a : ℝ)| = 1 := by norm_num [a, b]
    rw [h2] at h
    have h3 : (1 : ℝ) ≤ K := by simpa using h
    exact_mod_cast h3
  -- the width of the ramp lies strictly between `1 / c` and `1`
  obtain ⟨s, hs1, hs2⟩ : ∃ s : NNReal, c⁻¹ < s ∧ s < 1 := exists_between (inv_lt_one_of_one_lt₀ hc1)
  have hs0 : 0 < s := (inv_pos.2 hc).trans hs1
  have hs0r : (0 : ℝ) < s := hs0
  have hs2r : (s : ℝ) < 1 := hs2
  have hsub : (two s).IsSubordinate cov := by
    intro i
    cases i
    · have hcl : IsClosed {x : J | (x : ℝ) ≤ s / 2} :=
        isClosed_le continuous_subtype_val continuous_const
      refine (closure_minimal (fun x hx => ?_) hcl).trans fun x hx => ?_
      · by_contra h
        apply hx
        change (1 : ℝ) - ramp s x = 0
        rw [ramp_eq_one hs0r (not_le.1 h).le, sub_self]
      · change (x : ℝ) ≤ s / 2 at hx
        change (x : ℝ) < 1 / 2
        linarith
    · have hcl : IsClosed {x : J | -((s : ℝ) / 2) ≤ x} :=
        isClosed_le continuous_const continuous_subtype_val
      refine (closure_minimal (fun x hx => ?_) hcl).trans fun x hx => ?_
      · by_contra h
        exact hx (ramp_eq_zero hs0r (not_le.1 h).le)
      · change -((s : ℝ) / 2) ≤ x at hx
        change -(1 / 2) < (x : ℝ)
        linarith
  have hlip : LipschitzWith s⁻¹ (fun x : J => ramp s x) := by
    have h := (ramp_lip s).comp (LipschitzWith.subtype_val (Set.Icc (-1 : ℝ) 1))
    rwa [mul_one] at h
  have hmax : IsMaxLip (two s) s⁻¹ := by
    refine ⟨fun i => ?_, fun K hK => ?_⟩
    · cases i
      · refine LipschitzWith.of_dist_le_mul fun x y => ?_
        change dist (1 - ramp s x) (1 - ramp s y) ≤ _
        rw [dist_sub_left]
        exact hlip.dist_le_mul x y
      · exact hlip
    · let a : J := ⟨-((s : ℝ) / 2), by linarith, by linarith⟩
      let b : J := ⟨(s : ℝ) / 2, by linarith, by linarith⟩
      have h := (hK true).dist_le_mul b a
      have ha : two s true a = 0 := ramp_eq_zero hs0r le_rfl
      have hb : two s true b = 1 := ramp_eq_one hs0r le_rfl
      have hab : |(b : ℝ) - (a : ℝ)| = s := by
        change |(s : ℝ) / 2 - -((s : ℝ) / 2)| = s
        rw [sub_neg_eq_add, add_halves, NNReal.abs_eq]
      rw [ha, hb, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, hab, sub_zero, abs_one] at h
      have h' : (1 : NNReal) ≤ K * s := by exact_mod_cast h
      rwa [inv_le_iff_one_le_mul₀ hs0]
  obtain ⟨g, hg, hK⟩ := H J Bool cov
    (fun i => by
      cases i
      · exact isOpen_lt continuous_subtype_val continuous_const
      · exact isOpen_lt continuous_const continuous_subtype_val)
    (by
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      rcases lt_or_ge (x : ℝ) (1 / 2) with h | h
      · exact ⟨false, h⟩
      · refine ⟨true, ?_⟩
        change -(1 / 2) < (x : ℝ)
        linarith)
    (two s) s⁻¹ hsub hmax (inv_pos.2 hs0)
  have h := key g _ hg hK
  rw [le_div_iff₀ hc, one_mul] at h
  exact absurd ((inv_lt_comm₀ hc hs0).1 hs1) (not_lt.2 h)

theorem part2 {X ι : Type} [MetricSpace X] [CompactSpace X] [Finite ι] (U : ι → Set X)
    (f : PartitionOfUnity ι X) (L : NNReal) (hf : IsMaxLip f L) (hL : 0 < L)
    (H : ∀ c : NNReal, 0 < c → CanAlter U (L / c)) : ∃ i, U i = Set.univ := by
  have := Fintype.ofFinite ι
  by_contra hne
  push Not at hne
  have hX : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact absurd (hf.2 0 fun i x => h.elim x) (not_le.2 hL)
  obtain ⟨x⟩ := hX
  have hι : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := f.sum_eq_one (Set.mem_univ x)
    rw [finsum_of_isEmpty] at this
    exact zero_ne_one this
  have hN : 0 < Fintype.card ι := Fintype.card_pos
  have hNr : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  let D : NNReal := ⟨Metric.diam (Set.univ : Set X), Metric.diam_nonneg⟩
  have hLr : (0 : ℝ) < L := hL
  have hDr : (0 : ℝ) ≤ D := D.2
  obtain ⟨g, hg, hK⟩ := H (L * Fintype.card ι * (D + 1)) (by positivity)
  have hs := g.sum_eq_one (Set.mem_univ x)
  rw [finsum_eq_sum_of_fintype] at hs
  obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, 1 / (Fintype.card ι : ℝ) ≤ g i x := by
    apply Finset.exists_le_of_sum_le Finset.univ_nonempty
    rw [hs]
    simp [hNr.ne']
  obtain ⟨y, hy⟩ := (Set.ne_univ_iff_exists_notMem _).1 (hne i)
  have h0 : g i y = 0 := zero_of_sub hg hy
  have h1 := (hK i).dist_le_mul x y
  have h2 : dist x y ≤ D :=
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ x) (Set.mem_univ y)
  rw [h0, Real.dist_eq, sub_zero] at h1
  have h3 := hi.trans ((le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left h2
    (NNReal.coe_nonneg _))))
  push_cast at h3
  have h4 : (L : ℝ) / (L * Fintype.card ι * (D + 1)) * D
      = 1 / (Fintype.card ι : ℝ) * (D / (D + 1)) := by
    field_simp
  rw [h4] at h3
  have h5 : (D : ℝ) / (D + 1) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have h6 : 0 < 1 / (Fintype.card ι : ℝ) := by positivity
  nlinarith

end OMA.P_mo_347833_c2

open OMA.S_mo_347833_c2 OMA.P_mo_347833_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_347833_c2.main := by
  refine ⟨fun c hc => ⟨part1 c hc, fun h1 => ?_⟩, ?_⟩
  · intro X ι _ _ U _ _ f L hf hL _
    refine ⟨f, hf, fun i => (hL.1 i).weaken ?_⟩
    rw [le_div_iff₀ hc]
    exact mul_le_of_le_one_right' h1
  · intro X ι _ _ _ U _ _ f L _ hL h0
    refine ⟨part2 U f L hL h0, ?_⟩
    rintro ⟨i, hi⟩ c _
    classical
    refine ⟨single i, fun j => ?_, fun j => ?_⟩
    · by_cases h : j = i
      · subst h
        rw [hi]
        exact Set.subset_univ _
      · have : (single i : PartitionOfUnity ι X) j = 0 := by
          ext x
          exact if_neg h
        rw [this]
        simp [tsupport]
    · exact (LipschitzWith.const (α := X) (if j = i then (1 : ℝ) else 0)).weaken bot_le
