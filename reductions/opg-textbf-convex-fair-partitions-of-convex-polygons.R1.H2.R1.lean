import OMAReductions.R_opg_textbf_convex_fair_partitions_of_convex_polygons_R1

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace
open OMA.S_opg_textbf_convex_fair_partitions_of_convex_polygons

namespace OMA.R_opg_textbf_convex_fair_partitions_of_convex_polygons_R1_H2_R1

/-!
For each pair of labels use a line through a point of the polygon, with
opposite unit normals on the two sides. There is no incidence or covering
condition. In particular, cyclic choices of sides can leave gaps.

The first step is approximate feasibility in this compact family of cuts.
It only asks for lower area bounds and small perimeter discrepancies.
The second step concerns the perimeter of one clipped polygon at a limit
of positive area, without any compatibility between different pieces.

The argument below uses upper semicontinuity of area, proved by measuring
decreasing unions of tails. An area budget then forces both exact equality
and coverage, before the perimeter hypothesis is used. Repeated lines and
changes of combinatorial type are allowed throughout.
-/

/-- Finite systems of oriented lines with arbitrarily small deficits. -/
def H1 : Prop :=
  ∀ S : Finset Plane, let P := convexHull ℝ (S : Set Plane)
    (interior P).Nonempty → ∀ n : ℕ, 3 ≤ n → ∀ ε : ℝ, 0 < ε →
    ∃ (u : Fin n → Fin n → Metric.sphere (0 : Plane) 1) (p : Fin n → Fin n → P),
      let Q := fun i => {x ∈ P | ∀ j, i ≠ j → ⟪(u i j : Plane), x - (p i j : Plane)⟫_ℝ ≤ 0}
      (∀ i j, i ≠ j → (u i j : Plane) = -(u j i : Plane) ∧ p i j = p j i) ∧
      (∀ i, volume.real P / n ≤ volume.real (Q i) + ε) ∧
      ∀ i j, perimeter (Q i) ≤ perimeter (Q j) + ENNReal.ofReal ε

/-- Stability of boundary length for a single finite system of moving cuts.
Only the limiting intersection has to have positive area. -/
def H2 : Prop :=
  ∀ S : Finset Plane, let P := convexHull ℝ (S : Set Plane)
    ∀ (n : ℕ) (i : Fin n)
      (u : ℕ → Fin n → Metric.sphere (0 : Plane) 1) (p : ℕ → Fin n → P)
      (v : Fin n → Metric.sphere (0 : Plane) 1) (q : Fin n → P),
      let C := fun (a : Fin n → Metric.sphere (0 : Plane) 1) (b : Fin n → P) =>
        {x ∈ P | ∀ j, i ≠ j → ⟪(a j : Plane), x - (b j : Plane)⟫_ℝ ≤ 0}
      Tendsto u atTop (𝓝 v) → Tendsto p atTop (𝓝 q) → 0 < volume.real (C v q) →
        Tendsto (fun k => perimeter (C (u k) (p k))) atTop (𝓝 (perimeter (C v q)))

section Geometry

/-- Points recurring in arbitrarily late cells must lie in the limiting cell.
This one-sided condition suffices to pass lower bounds through the limit. -/
private lemma pass_area {P Q : Set Plane} (hP : IsCompact P)
    (A : ℕ → Set Plane) (hm : ∀ k, MeasurableSet (A k)) (hs : ∀ k, A k ⊆ P)
    (hQ : Q ⊆ P) (hl : ∀ x, (∀ m, ∃ k ≥ m, x ∈ A k) → x ∈ Q)
    {a : ℝ} (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (ha : ∀ k, a ≤ volume.real (A k) + e k) :
    a ≤ volume.real Q := by
  let B (m : ℕ) := ⋃ k ≥ m, A k
  have hB (m) : B m ⊆ P := iUnion_subset fun k => iUnion_subset fun _ => hs k
  have hmono : Antitone B := by
    intro m l hml
    exact iUnion_mono fun k => iUnion_subset fun h =>
      subset_iUnion_of_subset (hml.trans h) (Subset.refl (A k))
  have hmeas (m) : MeasurableSet (B m) :=
    MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => hm k
  have hfin (m) : volume (B m) ≠ ⊤ := (measure_mono (hB m) |>.trans_lt hP.measure_lt_top).ne
  have sub : (⋂ m, B m) ⊆ Q := by
    intro x hx
    apply hl x
    intro m
    obtain ⟨k, hk, h⟩ := mem_iUnion₂.mp (mem_iInter.mp hx m)
    exact ⟨k, hk, h⟩
  have hlim := tendsto_measure_iInter_atTop (μ := volume)
    (fun m => (hmeas m).nullMeasurableSet) hmono ⟨0, hfin 0⟩
  have hQf : volume Q ≠ ⊤ := (measure_mono hQ |>.trans_lt hP.measure_lt_top).ne
  have ht := (ENNReal.tendsto_toReal (measure_ne_top_of_subset sub hQf)).comp hlim
  refine le_trans ?_ (ENNReal.toReal_mono hQf (measure_mono sub))
  rw [← add_zero (volume (⋂ m, B m)).toReal]
  apply ge_of_tendsto' (ht.add he)
  intro k
  apply (ha k).trans
  gcongr
  exact measureReal_mono (show A k ⊆ B k from subset_iUnion₂_of_subset k le_rfl Subset.rfl) (hfin k)

private lemma clipped {P : Set Plane} (hp : IsCompact P) (hc : Convex ℝ P)
    {n : ℕ} (i : Fin n) (u : Fin n → Metric.sphere (0 : Plane) 1) (p : Fin n → P) :
    let C := {x ∈ P | ∀ j, i ≠ j → ⟪(u j : Plane), x - (p j : Plane)⟫_ℝ ≤ 0}
    IsCompact C ∧ Convex ℝ C := by
  let D (j : Fin n) := {x : Plane | ⟪(u j : Plane), x⟫_ℝ ≤ ⟪(u j : Plane), (p j : Plane)⟫_ℝ}
  have eq : {x ∈ P | ∀ j, i ≠ j → ⟪(u j : Plane), x - (p j : Plane)⟫_ℝ ≤ 0} =
      P ∩ ⋂ j, ⋂ _ : i ≠ j, D j := by
    ext x
    simp only [D, mem_ofPred_eq, mem_inter_iff, mem_iInter, inner_sub_right, sub_nonpos]
  dsimp only
  rw [eq]
  refine ⟨hp.inter_right (isClosed_iInter fun j => isClosed_iInter fun _ => ?_),
    hc.inter (convex_iInter fun j => convex_iInter fun _ => ?_)⟩
  · exact isClosed_le (continuous_const.inner continuous_id) continuous_const
  · exact convex_halfSpace_le (innerSL ℝ (u j : Plane)).isLinear _

private lemma separate {A B : Set Plane} (u : Metric.sphere (0 : Plane) 1) (p : Plane)
    (ha : ∀ x ∈ A, ⟪(u : Plane), x - p⟫_ℝ ≤ 0)
    (hb : ∀ x ∈ B, 0 ≤ ⟪(u : Plane), x - p⟫_ℝ) :
    Disjoint (interior A) (interior B) := by
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hu : ‖(u : Plane)‖ = 1 := by simp
  have hmem : x + (r / 2) • (u : Plane) ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
      Real.norm_of_nonneg (by positivity)]
    linarith
  have h := ha _ (interior_subset (hsub hmem))
  rw [add_sub_right_comm, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hu] at h
  linarith [hb x (interior_subset hy)]

/-- Convex boundaries cost no area. The lower bounds therefore exhaust the
area of the polygon. Since the pieces are closed, even a missing boundary
point would force an open hole in the interior. -/
private lemma exhaust {P : Set Plane} (hp : IsCompact P) (hc : Convex ℝ P)
    (hi : (interior P).Nonempty) {n : ℕ} (hn : 0 < (n : ℝ)) (Q : Fin n → Set Plane)
    (hq : ∀ i, IsCompact (Q i) ∧ Convex ℝ (Q i)) (hs : ∀ i, Q i ⊆ P)
    (hd : ∀ i j, i ≠ j → Disjoint (interior (Q i)) (interior (Q j)))
    (ha : ∀ i, volume.real P / n ≤ volume.real (Q i)) :
    (⋃ i, Q i) = P ∧ ∀ i j, volume (Q i) = volume (Q j) := by
  let U := ⋃ i, interior (Q i)
  let K := ⋃ i, Q i
  have hK : IsClosed K := isClosed_iUnion_of_finite fun i => (hq i).1.isClosed
  have hKP : K ⊆ P := iUnion_subset hs
  have hUK : U ⊆ K := iUnion_mono fun _ => interior_subset
  have hfin : volume P ≠ ⊤ := hp.measure_lt_top.ne
  have hf (i) : volume (Q i) ≠ ⊤ := measure_ne_top_of_subset (hs i) hfin
  have hvol (i) : volume (interior (Q i)) = volume (Q i) := by
    apply measure_eq_measure_of_null_sdiff interior_subset
    exact measure_mono_null (t := frontier (Q i)) (fun _ h => ⟨subset_closure h.1, h.2⟩)
      ((hq i).2.addHaar_frontier volume)
  have hsum : volume.real U = ∑ i, volume.real (Q i) := by
    rw [show U = ⋃ i, interior (Q i) from rfl, measureReal_iUnion_fintype
      (fun i j hij => hd i j hij) (fun _ => isOpen_interior.measurableSet)
      (fun i => measure_ne_top_of_subset interior_subset (hf i))]
    exact Finset.sum_congr rfl fun i _ => congrArg ENNReal.toReal (hvol i)
  have hbase : (∑ _i : Fin n, volume.real P / n) = volume.real P := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hboth : volume.real P = volume.real U := by
    refine le_antisymm ?_ (measureReal_mono (hUK.trans hKP) hfin)
    rw [hsum]
    exact hbase.symm.le.trans (Finset.sum_le_sum fun i _ => ha i)
  have eq (i) : volume.real P / n = volume.real (Q i) :=
    (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun j _ => ha j)).mp
      (hbase.trans (hboth.trans hsum)) i (Finset.mem_univ _)
  refine ⟨Subset.antisymm hKP ?_, fun i j =>
    (ENNReal.toReal_eq_toReal_iff' (hf i) (hf j)).mp ((eq i).symm.trans (eq j))⟩
  have heq : volume P = volume U :=
    (ENNReal.toReal_eq_toReal_iff' hfin (measure_ne_top_of_subset (hUK.trans hKP) hfin)).mp hboth
  have hnull : volume (P \ K) = 0 := by
    rw [measure_sdiff hKP hK.measurableSet.nullMeasurableSet (measure_ne_top_of_subset hKP hfin)]
    exact tsub_eq_zero_of_le (heq.le.trans (measure_mono hUK))
  have hinner : interior P ⊆ K := by
    intro x hx
    by_contra h
    have hpos := (isOpen_interior.sdiff hK).measure_pos volume
      (show (interior P \ K).Nonempty from ⟨x, hx, h⟩)
    exact hpos.ne' (measure_mono_null (t := P \ K) (fun _ hy => ⟨interior_subset hy.1, hy.2⟩) hnull)
  have hcl := closure_minimal hinner hK
  rwa [hc.closure_interior_eq_closure_of_nonempty_interior hi, hp.isClosed.closure_eq] at hcl

end Geometry

theorem main : H1 → H2 → OMA.R_opg_textbf_convex_fair_partitions_of_convex_polygons_R1.H2 := by
  intro h1 h2 S hi n _ hcase
  have hn : 3 ≤ n := Nat.lt_of_not_ge (fun h => hcase (Or.inl h))
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let P := convexHull ℝ (S : Set Plane)
  have hp : IsCompact P := S.finite_toSet.isCompact_convexHull ℝ
  have hc : Convex ℝ P := convex_convexHull ℝ _
  let _ : CompactSpace P := isCompact_iff_compactSpace.mp hp
  let e (k : ℕ) := 1 / ((k : ℝ) + 1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let C (i : Fin n) (a : Fin n → Metric.sphere (0 : Plane) 1) (b : Fin n → P) :=
    {x ∈ P | ∀ j, i ≠ j → ⟪(a j : Plane), x - (b j : Plane)⟫_ℝ ≤ 0}
  have hep (k) : 0 < e k := by unfold e; positivity
  choose u p hdata using fun k => h1 S hi n hn (e k) (hep k)
  obtain ⟨z, φ, hφ, hz⟩ := CompactSpace.tendsto_subseq (fun k => (u k, p k))
  let Q (i : Fin n) := C i (z.1 i) (z.2 i)
  let A (k : ℕ) (i : Fin n) := C i (u (φ k) i) (p (φ k) i)
  have hu (i) : Tendsto (fun k => u (φ k) i) atTop (𝓝 (z.1 i)) :=
    tendsto_pi_nhds.mp hz.fst_nhds i
  have ht (i) : Tendsto (fun k => p (φ k) i) atTop (𝓝 (z.2 i)) :=
    tendsto_pi_nhds.mp hz.snd_nhds i
  have hv (i j) : Tendsto (fun k => (u (φ k) i j : Plane)) atTop (𝓝 (z.1 i j : Plane)) :=
    continuous_subtype_val.continuousAt.tendsto.comp (tendsto_pi_nhds.mp (hu i) j)
  have hw (i j) : Tendsto (fun k => (p (φ k) i j : Plane)) atTop (𝓝 (z.2 i j : Plane)) :=
    continuous_subtype_val.continuousAt.tendsto.comp (tendsto_pi_nhds.mp (ht i) j)
  have hq (i) : IsCompact (Q i) ∧ Convex ℝ (Q i) := clipped hp hc i (z.1 i) (z.2 i)
  have hs (i) : Q i ⊆ P := fun _ h => h.1
  have hd (i j) (hij : i ≠ j) : Disjoint (interior (Q i)) (interior (Q j)) := by
    have huij : (z.1 i j : Plane) = -(z.1 j i : Plane) :=
      tendsto_nhds_unique_of_eventuallyEq (hv i j) (hv j i).neg
        (Eventually.of_forall fun k => ((hdata (φ k)).1 i j hij).1)
    have hpij : (z.2 i j : Plane) = (z.2 j i : Plane) :=
      tendsto_nhds_unique_of_eventuallyEq (hw i j) (hw j i)
        (Eventually.of_forall fun k => congrArg Subtype.val ((hdata (φ k)).1 i j hij).2)
    apply separate (A := Q i) (B := Q j) (z.1 i j) (z.2 i j) (fun x hx => hx.2 j hij)
    intro x hx
    rw [huij, hpij, inner_neg_left, neg_nonneg]
    exact hx.2 i hij.symm
  have he' : Tendsto (fun k => e (φ k)) atTop (𝓝 0) := he.comp hφ.tendsto_atTop
  have ha (i) : volume.real P / n ≤ volume.real (Q i) := by
    apply pass_area hp (fun k => A k i)
      (fun k => (clipped hp hc i (u (φ k) i) (p (φ k) i)).1.measurableSet)
      (fun _ _ hx => hx.1) (hs i) ?_ _ he' (fun k => (hdata (φ k)).2.1 i)
    intro x hx
    obtain ⟨k, _, hk⟩ := hx 0
    refine ⟨hk.1, fun j hij => ?_⟩
    apply le_of_tendsto_of_frequently ((hv i j).inner
      ((tendsto_const_nhds (x := x)).sub (hw i j)))
    have hfreq : ∃ᶠ k in atTop, x ∈ A k i := frequently_atTop.mpr hx
    exact hfreq.mono fun _ h => h.2 j hij
  obtain ⟨hcover, hequal⟩ := exhaust hp hc hi hn' Q hq hs hd ha
  have hpos : 0 < volume.real P := ENNReal.toReal_pos
    ((isOpen_interior.measure_pos volume hi).trans_le (measure_mono interior_subset)).ne'
    hp.measure_lt_top.ne
  have hper (i) : Tendsto (fun k => perimeter (A k i)) atTop (𝓝 (perimeter (Q i))) :=
    h2 S n i _ _ _ _ (hu i) (ht i) ((div_pos hpos hn').trans_le (ha i))
  have hle (i j) : perimeter (Q i) ≤ perimeter (Q j) := by
    have h := le_of_tendsto_of_tendsto (hper i) ((hper j).add (ENNReal.tendsto_ofReal he'))
      (Eventually.of_forall fun k => (hdata (φ k)).2.2 i j)
    simpa using h
  exact ⟨Q, hq, hd, hcover, hequal, fun i j => le_antisymm (hle i j) (hle j i)⟩

end OMA.R_opg_textbf_convex_fair_partitions_of_convex_polygons_R1_H2_R1

