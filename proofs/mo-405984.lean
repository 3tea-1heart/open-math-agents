import OMAStatements.S_mo_405984

open NumberField Filter
open scoped Topology
namespace OMA.S_mo_405984

variable {ι : Type} [Fintype ι] {P : Set (ι → ℝ)} {w v x : ι → ℝ}

private lemma halfspace {S : Set (ι → ℝ)} {d : ι → ℝ}
    (hd : ∀ a ∈ S, 0 ≤ d ⬝ᵥ a) (hx : x ∈ PointedCone.hull ℝ S) :
    0 ≤ d ⬝ᵥ x ∧ (d ⬝ᵥ x = 0 → x ∈ PointedCone.hull ℝ {a ∈ S | d ⬝ᵥ a = 0}) := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact ⟨hd y hy, fun h => Submodule.subset_span ⟨hy, h⟩⟩
  | zero => simp
  | add y z _ _ hy hz =>
    rw [dotProduct_add]
    exact ⟨add_nonneg hy.1 hz.1, fun h => Submodule.add_mem _
      (hy.2 (by linarith [hy.1, hz.1])) (hz.2 (by linarith [hy.1, hz.1]))⟩
  | smul t y _ hy =>
    change 0 ≤ d ⬝ᵥ ((t.val : ℝ) • y) ∧ (d ⬝ᵥ (t.val • y) = 0 → t.val • y ∈ _)
    rw [dotProduct_smul, smul_eq_mul]
    refine ⟨mul_nonneg t.2 hy.1, fun h => ?_⟩
    rcases mul_eq_zero.mp h with h | h
    · simp [h]
    · exact PointedCone.smul_mem _ t.2 (hy.2 h)

private lemma compareCells (hv : lowerBound P v) (hx : x ∈ cell P w) :
    w ⬝ᵥ x ≤ v ⬝ᵥ x ∧ (w ⬝ᵥ x = v ⬝ᵥ x → x ∈ cell P v) := by
  have h := halfspace (d := v - w) (S := contacts P w) (fun a ha => by
    rw [sub_dotProduct, ha.2]
    exact sub_nonneg.mpr (hv.2 a ha.1)) hx
  rw [sub_dotProduct, sub_nonneg, sub_eq_zero] at h
  refine ⟨h.1, fun he => Submodule.span_mono ?_ (h.2 he.symm)⟩
  rintro a ⟨ha, heq⟩
  rw [sub_dotProduct, sub_eq_zero] at heq
  exact ⟨ha.1, heq.trans ha.2⟩

private lemma cone_positive (hp : ∀ a ∈ P, ∀ i, 0 < a i) (hx : x ∈ cell P w) :
    x = 0 ∨ ∀ i, 0 < x i := by
  unfold cell at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact Or.inr (hp y hy.1)
  | zero => exact Or.inl rfl
  | add y z _ _ hy hz =>
    rcases hy with rfl | hy
    · simpa using hz
    rcases hz with rfl | hz
    · exact Or.inr (by simpa using hy)
    exact Or.inr fun i => add_pos (hy i) (hz i)
  | smul t y _ hy =>
    change t.val • y = 0 ∨ ∀ i, 0 < (t.val • y) i
    rcases hy with rfl | hy
    · simp
    rcases t.2.eq_or_lt with h | h
    · simp [← h]
    exact Or.inr fun i => mul_pos h (hy i)

private def unitsOf (P : Set (ι → ℝ)) := {u ∈ P | u⁻¹ ∈ P}

private lemma coordinate_bound (hw : 0 ≤ w) (hx : ∀ i, 0 < x i) {B : ℝ}
    (h : w ⬝ᵥ x ≤ B) (i : ι) : w i ≤ B / x i := by
  rw [le_div_iff₀ (hx i)]
  exact (Finset.single_le_sum (f := fun j => w j * x j)
    (fun j _ => mul_nonneg (hw j) (hx j).le) (Finset.mem_univ i)).trans h

section Arithmetic

variable (K : Type) [Field K] [NumberField K] [IsTotallyReal K]

omit [NumberField K] in
private lemma integer_one : 1 ∈ positiveIntegers K := by
  refine ⟨fun _ => zero_lt_one, 1, isIntegral_one, ?_⟩
  funext i
  exact map_one _

omit [NumberField K] in
private lemma integer_mul {a b} (ha : a ∈ positiveIntegers K)
    (hb : b ∈ positiveIntegers K) : a * b ∈ positiveIntegers K := by
  obtain ⟨ha, c, hc, rfl⟩ := ha
  obtain ⟨hb, d, hd, rfl⟩ := hb
  exact ⟨fun i => mul_pos (ha i) (hb i), c * d, hc.mul hd,
    funext fun i => map_mul (InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal i)) c d⟩

private lemma finite_below {w : InfinitePlace K → ℝ} (hw : ∀ i, 0 < w i) (B : ℝ) :
    {a ∈ positiveIntegers K | w ⬝ᵥ a ≤ B}.Finite := by
  obtain ⟨j, -, hj⟩ := Set.exists_max_image Set.univ (fun i => B / w i)
    Set.finite_univ Set.univ_nonempty
  apply ((Embeddings.finite_of_norm_le K ℂ (B / w j)).image (embed K)).subset
  rintro a ⟨⟨ha, c, hc, rfl⟩, hb⟩
  refine ⟨c, ⟨hc, fun φ => ?_⟩, rfl⟩
  let i := InfinitePlace.mk φ
  change i c ≤ B / w j
  rw [← InfinitePlace.norm_embedding_of_isReal (IsTotallyReal.isReal i), Real.norm_eq_abs]
  change |embed K c i| ≤ B / w j
  rw [abs_of_pos (ha i)]
  rw [dotProduct_comm] at hb
  exact (coordinate_bound (w := embed K c) (fun k => (ha k).le) hw hb i).trans
    (hj i (Set.mem_univ i))

omit [NumberField K] in
private lemma square_unit (u : (𝓞 K)ˣ) :
    (fun i : InfinitePlace K => (i (u : K)) ^ 2) ∈ unitsOf (positiveIntegers K) := by
  have pos (i : InfinitePlace K) := Units.pos_at_place u i
  have he (i : InfinitePlace K) : embed K ((u : K) ^ 2) i = (i (u : K)) ^ 2 := by
    unfold embed
    rw [map_pow, ← InfinitePlace.norm_embedding_of_isReal (IsTotallyReal.isReal i),
      Real.norm_eq_abs, sq_abs]
  have hinv : ((u⁻¹ : (𝓞 K)ˣ) : K) = (u : K)⁻¹ := by
    simpa only [zpow_neg_one] using Units.coe_zpow u (-1)
  refine ⟨⟨fun i => pow_pos (pos i) _, (u : K) ^ 2, (u.val.isIntegral_coe).pow 2, funext he⟩,
    fun i => inv_pos.mpr (pow_pos (pos i) _), ((u : K) ^ 2)⁻¹, ?_, ?_⟩
  · rw [← inv_pow, ← hinv]
    exact ((u⁻¹).val.isIntegral_coe).pow 2
  · funext i
    change embed K _ i = ((i (u : K)) ^ 2)⁻¹
    rw [← he]
    exact map_inv₀ (InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal i)) _

-- 若法向量在某处为零，取在其余各处收缩的单位的偶次幂即可违反支撑不等式。
private lemma strict_bound {w : InfinitePlace K → ℝ}
    (hw : lowerBound (unitsOf (positiveIntegers K)) w) (i : InfinitePlace K) : 0 < w i := by
  refine (hw.1 i).lt_of_ne ?_
  intro hi
  change (0 : ℝ) = w i at hi
  obtain ⟨u, hu⟩ := Units.dirichletUnitTheorem.exists_unit K i
  have hlim : Tendsto (fun n : ℕ => w ⬝ᵥ (fun j => (j ((u ^ n : (𝓞 K)ˣ) : K)) ^ 2))
      atTop (𝓝 (∑ _j : InfinitePlace K, (0 : ℝ))) := by
    unfold dotProduct
    refine tendsto_finsetSum _ fun j _ => ?_
    by_cases h : j = i
    · subst j
      simp [← hi]
    have hp := Units.pos_at_place u j
    have hlt := (Real.log_neg_iff hp).mp (hu j h)
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hlt).pow 2
    simpa only [Units.coe_pow, map_pow, zero_pow (by decide : 2 ≠ 0), mul_zero]
      using ht.const_mul (w j)
  have hone := ge_of_tendsto' hlim (fun n => hw.2 _ (square_unit K (u ^ n)))
  norm_num at hone

end Arithmetic

-- 凸几何部分只用到正格点乘法、离散性以及单位给出的严格正性。
private structure LatticeData (P : Set (ι → ℝ)) : Prop where
  pos : ∀ a ∈ P, ∀ i, 0 < a i
  one : 1 ∈ P
  mul : ∀ {a b}, a ∈ P → b ∈ P → a * b ∈ P
  finite : ∀ {w : ι → ℝ}, (∀ i, 0 < w i) → ∀ B : ℝ, {a ∈ P | w ⬝ᵥ a ≤ B}.Finite
  strict : ∀ {w}, lowerBound (unitsOf P) w → ∀ i, 0 < w i

private lemma lower_units (hw : lowerBound P w) : lowerBound (unitsOf P) w :=
  ⟨hw.1, fun a ha => hw.2 a ha.1⟩

private lemma compact_bounds (P : Set (ι → ℝ)) (hx : ∀ i, 0 < x i) (B : ℝ) :
    IsCompact {w | lowerBound P w ∧ w ⬝ᵥ x ≤ B} := by
  have closed : IsClosed {w | lowerBound P w} := by
    have H : IsClosed (⋂ a ∈ P, {w : ι → ℝ | 1 ≤ w ⬝ᵥ a}) :=
      isClosed_biInter fun _ _ => isClosed_le continuous_const (continuous_id.dotProduct continuous_const)
    simp only [← Set.ofPred_forall] at H
    exact (isClosed_Ici (a := (0 : ι → ℝ))).inter H
  apply (isCompact_Icc (a := (0 : ι → ℝ)) (b := fun i => B / x i)).of_isClosed_subset
  · exact closed.inter (isClosed_le (continuous_id.dotProduct continuous_const) continuous_const)
  · exact fun w hw => ⟨hw.1.1, coordinate_bound hw.1.1 hx hw.2⟩

private lemma least_point (D : LatticeData P) {S : Set (ι → ℝ)} (hs : S ⊆ P) (ho : 1 ∈ S)
    (hw : ∀ i, 0 < w i) : ∃ a ∈ S, ∀ b ∈ S, w ⬝ᵥ a ≤ w ⬝ᵥ b := by
  have hf : {a ∈ S | w ⬝ᵥ a ≤ w ⬝ᵥ 1}.Finite :=
    (D.finite hw (w ⬝ᵥ 1)).subset fun _ h => ⟨hs h.1, h.2⟩
  obtain ⟨a, ha, hmin⟩ := Set.exists_min_image _ (dotProduct w) hf ⟨1, ho, le_rfl⟩
  refine ⟨a, ha.1, fun b hb => ?_⟩
  rcases le_total (w ⬝ᵥ b) (w ⬝ᵥ 1) with h | h
  · exact hmin b ⟨hb, h⟩
  · exact ha.2.trans h

private lemma feasible [Nonempty ι] (D : LatticeData P) : ∃ w, lowerBound P w := by
  obtain ⟨a, ha, hmin⟩ := least_point D (Set.Subset.rfl) D.one
    (w := 1) (fun _ => zero_lt_one)
  have h : 0 < (1 : ι → ℝ) ⬝ᵥ a := by
    rw [one_dotProduct]
    exact Finset.sum_pos (fun i _ => D.pos a ha i) Finset.univ_nonempty
  refine ⟨((1 : ι → ℝ) ⬝ᵥ a)⁻¹ • (1 : ι → ℝ), fun i =>
    mul_nonneg (inv_pos.mpr h).le zero_le_one, fun b hb => ?_⟩
  rw [smul_dotProduct, smul_eq_mul, le_inv_mul_iff₀ h, mul_one]
  exact hmin b hb

private lemma best_bound [Nonempty ι] (D : LatticeData P) (hx : ∀ i, 0 < x i) :
    ∃ w, lowerBound P w ∧ ∀ v, lowerBound P v → w ⬝ᵥ x ≤ v ⬝ᵥ x := by
  obtain ⟨z, hz⟩ := feasible D
  obtain ⟨w, hw, hm⟩ := (compact_bounds P hx (z ⬝ᵥ x)).exists_isMinOn
    ⟨z, hz, le_rfl⟩ (f := fun v => v ⬝ᵥ x)
    (continuous_id.dotProduct continuous_const).continuousOn
  refine ⟨w, hw.1, fun v hv => ?_⟩
  rcases le_total (v ⬝ᵥ x) (z ⬝ᵥ x) with h | h
  · exact isMinOn_iff.mp hm v ⟨hv, h⟩
  · exact hw.2.trans h


-- 只需在有限个高度不超过 2 的点上控制扰动，其余点由逐坐标下界控制。
private lemma tilt (D : LatticeData P) (hw : lowerBound P w) (d : ι → ℝ)
    (hd : ∀ a ∈ contacts P w, 0 ≤ d ⬝ᵥ a) :
    ∃ t : ℝ, 0 < t ∧ lowerBound P (w + t • d) ∧
      contacts P (w + t • d) = {a ∈ contacts P w | d ⬝ᵥ a = 0} := by
  have hp := D.strict (lower_units hw)
  have hc : Continuous (fun t : ℝ => w + t • d) := by fun_prop
  have ev : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, w i / 2 < (w + t • d) i := by
    apply eventually_all.mpr
    intro i
    apply (continuous_const.continuousAt.eventually_lt
      ((continuous_apply i).comp hc).continuousAt)
    simpa using half_lt_self (hp i)
  have ef : ∀ᶠ t : ℝ in 𝓝 0, ∀ a ∈ {a ∈ P | w ⬝ᵥ a ≤ 2},
      1 < w ⬝ᵥ a → 1 < (w + t • d) ⬝ᵥ a := by
    apply (D.finite hp 2).eventually_all.mpr
    intro a _
    by_cases ha : 1 < w ⬝ᵥ a
    · have h : ∀ᶠ t : ℝ in 𝓝 0, 1 < (w + t • d) ⬝ᵥ a := by
        apply continuous_const.continuousAt.eventually_lt
          (hc.dotProduct continuous_const).continuousAt
        simpa using ha
      exact h.mono fun _ ht _ => ht
    · exact Eventually.of_forall fun _ h => (ha h).elim
  have et : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hsmall, hfin⟩ := (et.and ((ev.and ef).filter_mono nhdsWithin_le_nhds)).exists
  have large (a) (ha : a ∈ P) (h : 1 < w ⬝ᵥ a) : 1 < (w + t • d) ⬝ᵥ a := by
    by_cases h2 : w ⬝ᵥ a ≤ 2
    · exact hfin a ⟨ha, h2⟩ h
    have hle : (2 : ℝ)⁻¹ • w ≤ w + t • d := by
      intro i
      simpa [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul] using (hsmall i).le
    have hdot := dotProduct_le_dotProduct_of_nonneg_right hle
      (show 0 ≤ a from fun i => (D.pos a ha i).le)
    rw [smul_dotProduct, smul_eq_mul] at hdot
    linarith
  refine ⟨t, ht, ⟨fun i => ((half_pos (hp i)).trans (hsmall i)).le, fun a ha => ?_⟩, ?_⟩
  · rcases (hw.2 a ha).eq_or_lt with h | h
    · rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
      exact h.le.trans (le_add_of_nonneg_right (mul_nonneg ht.le (hd a ⟨ha, h.symm⟩)))
    · exact (large a ha h).le
  · ext a
    constructor
    · rintro ⟨ha, he⟩
      have ha1 := le_antisymm (not_lt.mp (fun h => (large a ha h).ne' he)) (hw.2 a ha)
      rw [add_dotProduct, smul_dotProduct, smul_eq_mul, ha1, add_eq_left] at he
      exact ⟨⟨ha, ha1⟩, (mul_eq_zero.mp he).resolve_left ht.ne'⟩
    · rintro ⟨⟨ha, he⟩, hz⟩
      exact ⟨ha, by rw [add_dotProduct, he, smul_dotProduct, hz, smul_zero, add_zero]⟩


private lemma finite_contacts (D : LatticeData P) (hw : lowerBound P w) :
    (contacts P w).Finite :=
  (D.finite (D.strict (lower_units hw)) 1).subset fun _ h => ⟨h.1, h.2.le⟩

-- 在给定射线上最小化支撑函数。若归一化的点不在接触点凸包中，
-- 严格分离给出的方向就能降低目标值。
private lemma cover [Nonempty ι] (D : LatticeData P) (hx : ∀ i, 0 < x i) :
    ∃ w, lowerBound P w ∧ x ∈ cell P w := by
  classical
  obtain ⟨w, hw, hm⟩ := best_bound D hx
  refine ⟨w, hw, ?_⟩
  have hp : 0 < w ⬝ᵥ x := Finset.sum_pos
    (fun i _ => mul_pos (D.strict (lower_units hw) i) (hx i)) Finset.univ_nonempty
  suffices h : (w ⬝ᵥ x)⁻¹ • x ∈ convexHull ℝ (contacts P w) by
    have hc : convexHull ℝ (contacts P w) ⊆ (cell P w : Set (ι → ℝ)) :=
      convexHull_min PointedCone.subset_hull (PointedCone.convex _)
    exact (PointedCone.smul_mem_iff (cell P w) (inv_pos.mpr hp)).mp (hc h)
  by_contra h
  obtain ⟨f, b, hf, hb⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ _) ((finite_contacts D hw).isClosed_convexHull ℝ) h
  obtain ⟨z, hz⟩ := (dotProductEquiv ℝ ι).surjective f.toLinearMap
  have he (a : ι → ℝ) : z ⬝ᵥ a = f a :=
    congrArg (fun l : Module.Dual ℝ (ι → ℝ) => l a) hz
  let d := z - b • w
  have hd (a) (ha : a ∈ contacts P w) : 0 ≤ d ⬝ᵥ a := by
    dsimp only [d]
    rw [sub_dotProduct, he, smul_dotProduct, ha.2, smul_eq_mul, mul_one]
    exact sub_nonneg.mpr (hb a (subset_convexHull ℝ _ ha)).le
  have hneg : d ⬝ᵥ x < 0 := by
    rw [map_smul, smul_eq_mul, inv_mul_lt_iff₀ hp] at hf
    dsimp only [d]
    rw [sub_dotProduct, he, smul_dotProduct, smul_eq_mul, mul_comm b]
    exact sub_neg.mpr hf
  obtain ⟨t, ht, ht', -⟩ := tilt D hw d hd
  have hmin := hm _ ht'
  rw [add_dotProduct, smul_dotProduct, smul_eq_mul] at hmin
  exact (not_lt.mpr hmin) (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg ht hneg))

private lemma exposed_face (D : LatticeData P) (hw : lowerBound P w)
    (d : ι → ℝ) (hd : ∀ a ∈ cell P w, 0 ≤ d ⬝ᵥ a) :
    ∃ v, lowerBound P v ∧ ∀ x, x ∈ cell P v ↔ x ∈ cell P w ∧ d ⬝ᵥ x = 0 := by
  have h : ∀ a ∈ contacts P w, 0 ≤ d ⬝ᵥ a :=
    fun a ha => hd a (Submodule.subset_span ha)
  obtain ⟨t, ht, hv, he⟩ := tilt D hw d h
  refine ⟨_, hv, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have hsub : contacts P (w + t • d) ⊆ contacts P w := by
      rw [he]
      exact fun _ ha => ha.1
    have hx' : x ∈ cell P w := Submodule.span_mono hsub hx
    have eq := le_antisymm (compareCells hw hx).1 (compareCells hv hx').1
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul, add_eq_left] at eq
    exact ⟨hx', (mul_eq_zero.mp eq).resolve_left ht.ne'⟩
  · apply (compareCells hv hx.1).2
    rw [add_dotProduct, smul_dotProduct, hx.2, smul_zero, add_zero]

-- 一族支撑法向量若在某一正点上有统一的高度上界，
-- 则由紧性可对每个坐标同时给出严格正的下界。
private lemma common_floor (D : LatticeData P) (hx : ∀ i, 0 < x i) (B : ℝ) :
    ∃ y : ι → ℝ, (∀ i, 0 < y i) ∧
      ∀ w, lowerBound (unitsOf P) w → w ⬝ᵥ x ≤ B → y ≤ w := by
  let S := {w | lowerBound (unitsOf P) w ∧ w ⬝ᵥ x ≤ B}
  by_cases hs : S.Nonempty
  · have hc : IsCompact S := compact_bounds _ hx B
    have h (i : ι) := hc.exists_isMinOn hs (continuous_apply i).continuousOn
    choose z hz hm using h
    exact ⟨fun i => z i i, fun i => D.strict (hz i).1 i,
      fun w hw hb i => isMinOn_iff.mp (hm i) w ⟨hw, hb⟩⟩
  · exact ⟨1, fun _ => zero_lt_one, fun w hw hb => (hs ⟨w, hw, hb⟩).elim⟩

private lemma local_finite [Nonempty ι] (D : LatticeData P) (hx : ∀ i, 0 < x i) :
    ∃ F : Set (ι → ℝ), F.Finite ∧
      ∀ᶠ y in 𝓝 x, ∀ w, lowerBound P w → y ∈ cell P w → contacts P w ⊆ F := by
  obtain ⟨z, hz⟩ := feasible D
  obtain ⟨q, hq, hf⟩ := common_floor D hx (4 * (z ⬝ᵥ x))
  refine ⟨_, D.finite hq 1, ?_⟩
  have ev : ∀ᶠ y in 𝓝 x, ∀ i, y i ∈ Set.Ioo (x i / 2) (2 * x i) := by
    apply eventually_all.mpr
    intro i
    exact (continuous_apply i).continuousAt (Ioo_mem_nhds (half_lt_self (hx i)) (by linarith [hx i]))
  filter_upwards [ev] with y hy
  intro w hw hcell a ha
  have hx' : x ≤ (2 : ℝ) • y := by
    intro i
    change x i ≤ 2 * y i
    linarith [(hy i).1]
  have hy' : y ≤ (2 : ℝ) • x := fun i => (hy i).2.le
  have hwx : w ⬝ᵥ x ≤ 4 * (z ⬝ᵥ x) := by
    have h₁ := dotProduct_le_dotProduct_of_nonneg_left hx' hw.1
    have h₂ := dotProduct_le_dotProduct_of_nonneg_left hy' hz.1
    rw [dotProduct_smul, smul_eq_mul] at h₁ h₂
    linarith [(compareCells hz hcell).1]
  exact ⟨ha.1, (dotProduct_le_dotProduct_of_nonneg_right (hf w (lower_units hw) hwx)
    (fun i => (D.pos a ha.1 i).le)).trans ha.2.le⟩


private lemma shift_dot (w u a : ι → ℝ) : (w * u) ⬝ᵥ a = w ⬝ᵥ (u * a) := by
  simp only [dotProduct, Pi.mul_apply, mul_assoc]

private lemma shift_bound (D : LatticeData P) (hw : lowerBound P w) {u} (hu : u ∈ P) :
    lowerBound P (w * u) := by
  refine ⟨fun i => mul_nonneg (hw.1 i) (D.pos _ hu i).le, fun a ha => ?_⟩
  rw [shift_dot]
  exact hw.2 _ (D.mul hu ha)

private lemma shift_cell (D : LatticeData P) {u} (hu : u ∈ P) (hx : x ∈ cell P (w * u)) :
    u * x ∈ cell P w := by
  unfold cell at hx
  induction hx using Submodule.span_induction with
  | mem a ha =>
    exact Submodule.subset_span ⟨D.mul hu ha.1, (shift_dot w u a).symm.trans ha.2⟩
  | zero => simp
  | add y z _ _ hy hz =>
    rw [mul_add]
    exact Submodule.add_mem _ hy hz
  | smul t y _ hy =>
    change u * (t.val • y) ∈ cell P w
    rw [mul_smul_comm]
    exact PointedCone.smul_mem _ t.2 hy

private lemma equivariant (D : LatticeData P) (w : ι → ℝ) {u} (hu : u ∈ unitsOf P)
    (x : ι → ℝ) : x ∈ cell P (w * u) ↔ u * x ∈ cell P w := by
  refine ⟨shift_cell D hu.1, fun h => ?_⟩
  have hi : u * u⁻¹ = 1 := funext fun i => mul_inv_cancel₀ (D.pos _ hu.1 i).ne'
  have hi' : u⁻¹ * u = 1 := (mul_comm _ _).trans hi
  have h' : u * x ∈ cell P (w * u * u⁻¹) := by rwa [mul_assoc, hi, mul_one]
  have h'' := shift_cell D hu.2 h'
  rwa [← mul_assoc, hi', one_mul] at h''

-- 在单位轨道中选使坐标和最小的法向量。将其除以坐标和后，
-- 所有单位的高度仍至少为 1，因而可使用同一个坐标下界。
private lemma finite_representatives (D : LatticeData P) :
    ∃ F : Set (ι → ℝ), F.Finite ∧ F ⊆ P ∧
      ∀ w, lowerBound P w → ∃ u ∈ unitsOf P, contacts P (w * u) ⊆ F := by
  obtain ⟨q, hq, hf⟩ := common_floor D (x := 1) (fun _ => zero_lt_one) 1
  refine ⟨_, D.finite hq 1, fun _ h => h.1, fun w hw => ?_⟩
  have hone : 1 ∈ unitsOf P := ⟨D.one, by rw [inv_one]; exact D.one⟩
  obtain ⟨u, hu, hmin⟩ := least_point D (S := unitsOf P) (fun _ h => h.1) hone
    (D.strict (lower_units hw))
  have h1 := hw.2 u hu.1
  have ht : 0 < w ⬝ᵥ u := zero_lt_one.trans_le h1
  have hn := (shift_bound D hw hu.1).1
  let z := (w ⬝ᵥ u)⁻¹ • (w * u)
  have hz : lowerBound (unitsOf P) z := by
    refine ⟨fun i => mul_nonneg (inv_pos.mpr ht).le (hn i), fun a ha => ?_⟩
    dsimp only [z]
    rw [smul_dotProduct, smul_eq_mul, le_inv_mul_iff₀ ht, mul_one, shift_dot]
    apply hmin
    refine ⟨D.mul hu.1 ha.1, ?_⟩
    have h : (u * a)⁻¹ = u⁻¹ * a⁻¹ := funext fun i => mul_inv (u i) (a i)
    rw [h]
    exact D.mul hu.2 ha.2
  have hz1 : z ⬝ᵥ 1 ≤ 1 := by
    dsimp only [z]
    rw [smul_dotProduct, smul_eq_mul, shift_dot, mul_one, inv_mul_cancel₀ ht.ne']
  have hle : z ≤ w * u := fun i => mul_le_of_le_one_left (hn i) (inv_le_one_of_one_le₀ h1)
  refine ⟨u, hu, fun a ha => ⟨ha.1, ?_⟩⟩
  exact (dotProduct_le_dotProduct_of_nonneg_right ((hf z hz hz1).trans hle)
    (show 0 ≤ a from fun i => (D.pos _ ha.1 i).le)).trans ha.2.le

end OMA.S_mo_405984

open OMA.S_mo_405984

theorem OMA.solution : type_of% @OMA.S_mo_405984.main := by
  intro K _ _ _
  let P := positiveIntegers K
  have D : LatticeData P := {
    pos := fun _ ha => ha.1
    one := integer_one K
    mul := integer_mul K
    finite := finite_below K
    strict := strict_bound K
  }
  refine ⟨fun w hw => ⟨finite_contacts D hw, fun _ hx => cone_positive D.pos hx⟩,
    fun _ hx => cover D hx, ?_, fun _ hw => exposed_face D hw,
    fun _ hx => local_finite D hx, ?_, finite_representatives D⟩
  · intro w v hw hv x hx
    have h := compareCells hv hx
    exact ⟨h.1, fun hx' => le_antisymm h.1 (compareCells hw hx').1, h.2⟩
  · intro w hw u hu
    exact ⟨shift_bound D hw hu.1, equivariant D w hu⟩
