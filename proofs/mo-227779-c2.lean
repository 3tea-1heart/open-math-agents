import OMAStatements.S_mo_227779_c2
import Mathlib

open Geometry OMA.S_mo_227779_c2

namespace Q4A

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- a simplex covered by finitely many simplices of the same complex is a face of one of them -/
lemma face_sub (K : SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ K.faces)
    (F : Finset (Finset E)) (hF : ∀ t ∈ F, t ∈ K.faces)
    (hc : convexHull ℝ (s : Set E) ⊆ ⋃ t ∈ F, convexHull ℝ (t : Set E)) :
    ∃ t ∈ F, s ⊆ t := by
  classical
  have hne := K.nonempty_of_mem_faces hs
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast hne.card_pos
  have hx : ∑ y ∈ s, (1 / (s.card : ℝ)) • y ∈ convexHull ℝ (s : Set E) := by
    rw [Finset.mem_convexHull']
    exact ⟨fun _ => 1 / (s.card : ℝ), fun _ _ => by positivity,
      by simp [hcard.ne'], rfl⟩
  obtain ⟨t, htF, hxt⟩ := Set.mem_iUnion₂.1 (hc hx)
  refine ⟨t, htF, ?_⟩
  have h2 := K.inter_subset_convexHull hs (hF t htF) ⟨hx, hxt⟩
  rw [← Finset.coe_inter, Finset.mem_convexHull'] at h2
  obtain ⟨w, hw0, hw1, hw2⟩ := h2
  have hind := K.indep hs
  rw [affineIndependent_iff] at hind
  let v : E → ℝ := fun y => 1 / (s.card : ℝ) - if y ∈ t then w y else 0
  have e1 : ∑ y ∈ s, (if y ∈ t then w y else 0) = 1 := by
    rw [← hw1, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter]
  have e2 : ∑ y ∈ s, (if y ∈ t then w y else 0) • y = ∑ y ∈ s, (1 / (s.card : ℝ)) • y := by
    rw [← hw2]
    simp only [ite_smul, zero_smul]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter]
  have h3 := hind Finset.univ (fun y => v y)
    (by
      rw [Finset.univ_eq_attach, Finset.sum_attach s v]
      simp only [v, Finset.sum_sub_distrib, e1]
      simp [hcard.ne'])
    (by
      rw [Finset.univ_eq_attach, Finset.sum_attach s (fun y => v y • y)]
      simp only [v, sub_smul, Finset.sum_sub_distrib, e2]
      simp)
  intro y hy
  by_contra hyt
  have := h3 ⟨y, hy⟩ (Finset.mem_univ _)
  simp [v, hyt, hcard.ne'] at this

lemma sub_finite {K K' : SimplicialComplex ℝ E} (hK : K.faces.Finite) (h : IsSubdivision K' K) :
    K'.faces.Finite := by
  classical
  choose! F hF1 hF2 using h.eq_union
  refine (hK.biUnion (t := fun t => ⋃ s ∈ F t, ((s.powerset : Finset (Finset E)) : Set (Finset E)))
    (fun t _ => (F t).finite_toSet.biUnion (fun s _ => Finset.finite_toSet _))).subset ?_
  intro s hs
  obtain ⟨t, ht, hst⟩ := h.subset_simplex s hs
  rw [hF2 t ht] at hst
  obtain ⟨u, hu, hsu⟩ := face_sub K' hs (F t) (hF1 t ht) hst
  simp only [Set.mem_iUnion]
  exact ⟨t, ht, u, hu, by simpa using hsu⟩

lemma space_compact {L : SimplicialComplex ℝ E} (hL : L.faces.Finite) : IsCompact L.space := by
  unfold SimplicialComplex.space
  exact hL.isCompact_biUnion (fun s _ => s.finite_toSet.isCompact_convexHull (𝕜 := ℝ))

/-- homotopy domination of a space with infinite discrete image by a compact space is impossible -/
lemma core {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    (g : C(X, ℕ)) (hg : (Set.range g).Infinite) (i : C(X, Y)) (j : C(Y, X))
    (h : (j.comp i).Homotopic (ContinuousMap.id X)) : False := by
  apply hg
  have hfin : (Set.range (g.comp j)).Finite :=
    (isCompact_range (g.comp j).continuous).finite_of_discrete
  refine hfin.subset ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨H⟩ := h
  refine ⟨i x, ?_⟩
  have hc : Continuous fun t : unitInterval => g (H (t, x)) := by fun_prop
  have := PreconnectedSpace.constant inferInstance hc (x := 0) (y := 1)
  simpa using this

/-- all three readings give a domination -/
lemma dom_literal {U P : Set E} (h : Literal U P) :
    ∃ (i : C(U, P)) (j : C(P, U)), (j.comp i).Homotopic (ContinuousMap.id U) := by
  obtain ⟨hs, H, h0, h1, h2⟩ := h
  refine ⟨⟨Set.inclusion hs, continuous_inclusion hs⟩,
    ⟨fun x => ⟨H (1, x), h1 x⟩, by fun_prop⟩, ?_⟩
  have : (ContinuousMap.comp (⟨fun x => ⟨H (1, x), h1 x⟩, by fun_prop⟩ : C(P, U))
      (⟨Set.inclusion hs, continuous_inclusion hs⟩ : C(U, P))) = ContinuousMap.id U := by
    ext x
    have := h2 (Set.inclusion hs x) x.2
    simp [this]
  rw [this]

lemma dom_inside {U P : Set E} (h : Inside U P) :
    ∃ (i : C(U, P)) (j : C(P, U)), (j.comp i).Homotopic (ContinuousMap.id U) := by
  obtain ⟨hs, H, h0, h1, h2⟩ := h
  refine ⟨⟨fun x => ⟨H (1, x), h1 x⟩, by fun_prop⟩,
    ⟨Set.inclusion hs, continuous_inclusion hs⟩, ?_⟩
  symm
  exact ⟨{ toContinuousMap := H, map_zero_left := h0, map_one_left := fun x => rfl }⟩

lemma dom_homotopy {U P : Set E} (h : UpToHomotopy U P) :
    ∃ (i : C(U, P)) (j : C(P, U)), (j.comp i).Homotopic (ContinuousMap.id U) := by
  obtain ⟨e⟩ := h
  exact ⟨e.toFun, e.invFun, e.left_inv⟩

/-- the bad open set -/
lemma bad (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hs : ∃ s ∈ K.faces, 1 < s.card) :
    ∃ U, IsOpenIn K U ∧ ∀ R : Set E → Set E → Prop,
      (∀ U P : Set E, R U P →
        ∃ (i : C(U, P)) (j : C(P, U)), (j.comp i).Homotopic (ContinuousMap.id U)) →
      ¬ Approximable R K U := by
  obtain ⟨s, hs, hcard⟩ := hs
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hcard
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_point hab
  -- the coordinate along the edge
  let c : E → ℝ := fun x => (f x - f a) / (f b - f a)
  have hd : 0 < f b - f a := sub_pos.2 hf
  have hcc : Continuous c := by fun_prop
  -- c x > 0 and 1 / c x is not an integer
  let O : Set E := {x | 0 < c x} ∩ {x | 0 < c x ∧ Int.fract (c x)⁻¹ ≠ 0}
  have hO : IsOpen O := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hx, -, hx'⟩
    have h1 : ∀ᶠ y in nhds x, 0 < c y := hcc.continuousAt.eventually (lt_mem_nhds hx)
    have hci : ContinuousAt (fun y => (c y)⁻¹) x := hcc.continuousAt.inv₀ (ne_of_gt hx)
    have hx1 : (⌊(c x)⁻¹⌋ : ℝ) < (c x)⁻¹ := by
      rcases (Int.floor_le (c x)⁻¹).lt_or_eq with h | h
      · exact h
      · exact absurd (by rw [Int.fract, h, sub_self]) hx'
    have h2 : ∀ᶠ y in nhds x, (⌊(c x)⁻¹⌋ : ℝ) < (c y)⁻¹ := hci.eventually (lt_mem_nhds hx1)
    have h3 : ∀ᶠ y in nhds x, (c y)⁻¹ < ⌊(c x)⁻¹⌋ + 1 :=
      hci.eventually (gt_mem_nhds (Int.lt_floor_add_one _))
    filter_upwards [h1, h2, h3] with y h1 h2 h3
    refine ⟨h1, h1, ?_⟩
    have : ⌊(c y)⁻¹⌋ = ⌊(c x)⁻¹⌋ := Int.floor_eq_iff.2 ⟨h2.le, h3⟩
    rw [Int.fract, this]
    exact (sub_pos.2 h2).ne'
  refine ⟨K.space ∩ O, ⟨O, hO, rfl⟩, ?_⟩
  rintro R hR ⟨K', L, hsub, hL, hr⟩
  obtain ⟨i, j, h⟩ := hR _ _ hr
  haveI : CompactSpace L.space :=
    isCompact_iff_compactSpace.1 (space_compact ((sub_finite hK hsub).subset hL))
  have hgc : Continuous fun x : (K.space ∩ O : Set E) => ⌊(c x)⁻¹⌋₊ := by
    rw [continuous_iff_continuousAt]
    rintro ⟨x, hxK, hx, -, hx'⟩
    have hci : ContinuousAt (fun y : (K.space ∩ O : Set E) => (c y)⁻¹) ⟨x, hxK, hx, hx, hx'⟩ :=
      (hcc.comp continuous_subtype_val).continuousAt.inv₀ (ne_of_gt hx)
    have hpos : 0 ≤ (c x)⁻¹ := (inv_pos.2 hx).le
    have hx1 : (⌊(c x)⁻¹⌋₊ : ℝ) < (c x)⁻¹ := by
      rcases (Nat.floor_le hpos).lt_or_eq with h | h
      · exact h
      · refine absurd ?_ hx'
        rw [← h]; simp
    apply ContinuousAt.congr (f := fun _ => ⌊(c x)⁻¹⌋₊) continuousAt_const
    filter_upwards [hci.eventually (lt_mem_nhds hx1),
      hci.eventually (gt_mem_nhds (Nat.lt_floor_add_one _))] with y h2 h3
    exact ((Nat.floor_eq_iff ((Nat.cast_nonneg _).trans h2.le)).2 ⟨h2.le, h3⟩).symm
  refine core ⟨_, hgc⟩ ?_ i j h
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨B, hB⟩
  -- the point of the edge with c = 1 / (B + 3/2)
  let r : ℝ := ((B : ℝ) + 1 + 1 / 2)⁻¹
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ (by have : (0 : ℝ) ≤ B := Nat.cast_nonneg _; linarith)
  let x : E := (1 - r) • a + r • b
  have hcx : c x = r := by
    simp only [c, x, map_add, map_smul, smul_eq_mul]
    field_simp
    ring
  have hinv : (c x)⁻¹ = ((B + 1 : ℕ) : ℝ) + 1 / 2 := by rw [hcx]; simp [r]
  have hxK : x ∈ K.space := by
    refine K.convexHull_subset_space hs ?_
    exact convex_convexHull ℝ _ (subset_convexHull ℝ _ ha) (subset_convexHull ℝ _ hb)
      (by linarith) hr0.le (by ring)
  have hfl : ⌊(c x)⁻¹⌋₊ = B + 1 := by
    rw [hinv, Nat.floor_eq_iff (by positivity)]
    constructor <;> linarith
  have hxO : x ∈ O := by
    have h0 : 0 < c x := hcx ▸ hr0
    refine ⟨h0, h0, ?_⟩
    rw [hinv, Int.fract_natCast_add, Int.fract_eq_self.2 (by norm_num)]
    norm_num
  have := hB ⟨⟨x, hxK, hxO⟩, rfl⟩
  simp only [ContinuousMap.coe_mk, hfl] at this
  omega

lemma refl_retract (U : Set E) : IsDeformationRetract U U :=
  ⟨subset_rfl, ⟨fun p => p.2, continuous_snd⟩, fun _ => rfl, fun x => x.2, fun _ _ => rfl⟩

lemma good (K : SimplicialComplex ℝ E) (h : ∀ s ∈ K.faces, s.card ≤ 1)
    (R : Set E → Set E → Prop) (hR : ∀ U, R U U) (U : Set E) (hU : IsOpenIn K U) :
    Approximable R K U := by
  classical
  obtain ⟨O, -, rfl⟩ := hU
  let L : SimplicialComplex ℝ E :=
    { faces := {s | s ∈ K.faces ∧ (s : Set E) ⊆ O}
      isRelLowerSet_faces := fun s hs => ⟨K.nonempty_of_mem_faces hs.1, fun t hts htn =>
        ⟨K.down_closed hs.1 hts htn, (Finset.coe_subset.2 hts).trans hs.2⟩⟩
      indep := fun hs => K.indep hs.1
      inter_subset_convexHull := fun hs ht => K.inter_subset_convexHull hs.1 ht.1 }
  refine ⟨K, L, ⟨fun s hs => ⟨s, hs, subset_rfl⟩, fun t ht => ⟨{t}, by simpa using ht, by simp⟩⟩,
    fun s hs => hs.1, ?_⟩
  have hsing : ∀ s ∈ K.faces, ∃ a, s = {a} := fun s hs =>
    Finset.card_eq_one.1 (le_antisymm (h s hs) (K.nonempty_of_mem_faces hs).card_pos)
  have : L.space = K.space ∩ O := by
    ext x
    constructor
    · intro hx
      obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
      obtain ⟨a, rfl⟩ := hsing s hs.1
      have hxa : x = a := by simpa using hxs
      subst hxa
      exact ⟨K.convexHull_subset_space hs.1 hxs, hs.2 (by simp)⟩
    · rintro ⟨hx, hxO⟩
      obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
      obtain ⟨a, rfl⟩ := hsing s hs
      have hxa : x = a := by simpa using hxs
      subst hxa
      exact SimplicialComplex.mem_space_iff.2 ⟨{x}, ⟨hs, by simpa using hxO⟩, hxs⟩
  rw [this]
  exact hR _

lemma char (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (R : Set E → Set E → Prop)
    (hR : ∀ U, R U U)
    (hR' : ∀ U P : Set E, R U P →
        ∃ (i : C(U, P)) (j : C(P, U)), (j.comp i).Homotopic (ContinuousMap.id U)) :
    (∀ U, IsOpenIn K U → Approximable R K U) ↔ ∀ s ∈ K.faces, s.card ≤ 1 := by
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    obtain ⟨U, hU, hbad⟩ := bad K hK hcon
    exact hbad R hR' (h U hU)
  · intro h U hU
    exact good K h R hR U hU

/-- the unit interval as a complex -/
lemma interval : ∃ K : SimplicialComplex ℝ ℝ, K.faces.Finite ∧ K.space = Set.Icc 0 1 ∧
    ∃ s ∈ K.faces, 1 < s.card := by
  classical
  have hind : AffineIndependent ℝ ((↑) : ({0, 1} : Finset ℝ) → ℝ) := by
    have h := affineIndependent_of_ne ℝ (zero_ne_one' ℝ)
    have h2 := h.range
    have : Set.range ![(0 : ℝ), 1] = (({0, 1} : Finset ℝ) : Set ℝ) := by
      simp [Matrix.range_cons, Set.pair_comm]
    rw [this] at h2
    exact h2
  let K : SimplicialComplex ℝ ℝ :=
    { faces := {s | s ⊆ {0, 1} ∧ s.Nonempty}
      isRelLowerSet_faces := by
        intro s hs
        exact ⟨hs.2, fun t hts htn => ⟨hts.trans hs.1, htn⟩⟩
      indep := fun {s} hs => hind.mono (Finset.coe_subset.2 hs.1)
      inter_subset_convexHull := by
        intro s t hs ht
        exact (hind.convexHull_inter hs.1 ht.1).symm.subset }
  have hf : ({0, 1} : Finset ℝ) ∈ K.faces := ⟨subset_rfl, by simp⟩
  refine ⟨K, ((({0, 1} : Finset ℝ).powerset).finite_toSet).subset
    (fun s hs => Finset.mem_coe.2 (Finset.mem_powerset.2 hs.1)), ?_, _, hf, by simp⟩
  have hI : convexHull ℝ ((({0, 1} : Finset ℝ)) : Set ℝ) = Set.Icc 0 1 := by
    rw [Finset.coe_pair, convexHull_pair, segment_eq_Icc zero_le_one]
  apply subset_antisymm
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    rw [← hI]
    exact convexHull_mono (Finset.coe_subset.2 hs.1) hxs
  · rw [← hI]
    exact K.convexHull_subset_space hf

end Q4A

theorem OMA.solution : type_of% @OMA.S_mo_227779_c2.main := by
  refine ⟨fun E _ _ K hK => ⟨?_, ?_, ?_⟩, ?_⟩
  · exact Q4A.char K hK _ Q4A.refl_retract fun U P => Q4A.dom_literal
  · exact Q4A.char K hK _ Q4A.refl_retract fun U P => Q4A.dom_inside
  · exact Q4A.char K hK _ (fun U => ⟨ContinuousMap.HomotopyEquiv.refl _⟩)
      fun U P => Q4A.dom_homotopy
  · obtain ⟨K, hK, hsp, hs⟩ := Q4A.interval
    obtain ⟨U, hU, hbad⟩ := Q4A.bad K hK hs
    exact ⟨K, hK, hsp, U, hU, hbad _ fun U P => Q4A.dom_literal,
      hbad _ fun U P => Q4A.dom_inside, hbad _ fun U P => Q4A.dom_homotopy⟩
