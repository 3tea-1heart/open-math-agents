import OMAReductions.R_Borsuk_borsuk_conjecture_four_R1
import Mathlib

/-!
# Compact diameter edges in four dimensions

Normalize bad finite configurations at a marked vertex and take the closure
of all limits along one ultrafilter. The limit retains the marked tetrahedron.
Any five closed independent classes on the limit would already work, with a
uniform gap, along that filter.

Without a regular unit tetrahedron we use open patches of directions. A point
qualifies for a patch when every outgoing unit chord lies in it. With a regular
tetrahedron we use four open patches of points meeting all unit chords.
Compact projection makes the first criterion open. In both cases the missed
points supply a fifth class. A near regular full frame is handled separately.
-/

namespace OMA.R_Borsuk_borsuk_conjecture_four_R1_H2_R1
open Filter Topology Metric Set

variable {E : Type} [MetricSpace E]

/-- Four open independent patches meeting every unit edge give a closed cover.
Only independence on the compact set itself is needed. -/
private lemma close_patches (K : Set E) (hk : IsCompact K)
    (V : Fin 4 → Set E) (ho : ∀ i, IsOpen (V i))
    (hi : ∀ i, ∀ x ∈ K, ∀ y ∈ K, dist x y = 1 → x ∈ V i → y ∉ V i)
    (hit : ∀ x ∈ K, ∀ y ∈ K, dist x y = 1 → (∃ i, x ∈ V i) ∨ ∃ i, y ∈ V i) :
    ∃ C : Fin 5 → Set E, (∀ i, IsClosed (C i)) ∧ K ⊆ ⋃ i, C i ∧
      ∀ i, ∀ x ∈ K, ∀ y ∈ K, dist x y = 1 → x ∈ C i → y ∉ C i := by
  classical
  let R := K \ ⋃ i, V i
  have hr : IsCompact R := hk.diff (isOpen_iUnion ho)
  have indep : ∀ x ∈ R, ∀ y ∈ R, dist x y ≠ 1 := by
    intro x hx y hy he
    exact (hit x hx.1 y hy.1 he).elim (fun h => hx.2 (mem_iUnion.mpr h))
      (fun h => hy.2 (mem_iUnion.mpr h))
  obtain ⟨U, T, hu, ht', hru, hrt, hsep⟩ := generalized_tube_lemma hr hr
    (isClosed_eq (continuous_fst.dist continuous_snd)
      (continuous_const (y := (1 : ℝ)))).isOpen_compl
    (show R ×ˢ R ⊆ {z : E × E | dist z.1 z.2 = 1}ᶜ from
      fun z hz => indep _ hz.1 _ hz.2)
  let W := U ∩ T
  have hw : IsOpen W := hu.inter ht'
  let B := K \ W
  have hb : IsCompact B := hk.diff hw
  have localCover (x : E) (hx : x ∈ B) :
      ∃ i, ∃ r : ℝ, 0 < r ∧ closedBall x r ⊆ V i := by
    have h : x ∈ ⋃ i, V i := by
      by_contra hn
      exact hx.2 ⟨hru ⟨hx.1, hn⟩, hrt ⟨hx.1, hn⟩⟩
    obtain ⟨i, hix⟩ := mem_iUnion.mp h
    exact ⟨i, nhds_basis_closedBall.mem_iff.mp ((ho i).mem_nhds hix)⟩
  choose! j r hpos hsub using localCover
  obtain ⟨t, ht, hcover⟩ := hb.elim_nhds_subcover (fun x => ball x (r x))
    (fun x hx => ball_mem_nhds x (hpos x hx))
  let D (i : Fin 4) := ⋃ x ∈ t.filter (fun x => j x = i), closedBall x (r x)
  have hd (i) : IsClosed (D i) :=
    isClosed_biUnion_finset fun _ _ => isClosed_closedBall
  have hs (i) : D i ⊆ V i := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hx
    obtain ⟨hyt, rfl⟩ := Finset.mem_filter.mp hy
    exact hsub y (ht y hyt) hxy
  let L := K \ ⋃ i, interior (D i)
  have hl : IsClosed L := hk.isClosed.sdiff (isOpen_iUnion fun _ => isOpen_interior)
  have hLW : L ⊆ W := by
    intro x hx
    by_contra hn
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcover ⟨hx.1, hn⟩)
    apply hx.2
    refine mem_iUnion.mpr ⟨j y, interior_maximal ?_ isOpen_ball hxy⟩
    intro z hz
    exact mem_iUnion₂.mpr ⟨y, Finset.mem_filter.mpr ⟨hy,rfl⟩, ball_subset_closedBall hz⟩
  refine ⟨Fin.cons L D, ?_, ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact hl
    | succ i => exact hd i
  · intro x hx
    by_cases h : x ∈ ⋃ i, interior (D i)
    · obtain ⟨i, hix⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨i.succ, by simpa using
        (show x ∈ D i from interior_subset hix)⟩
    · exact mem_iUnion.mpr ⟨0, by simpa using (show x ∈ L from ⟨hx,h⟩)⟩
  · intro i x hx y hy he
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      exact fun a b => hsep (show (x,y) ∈ U ×ˢ T from ⟨(hLW a).1,(hLW b).2⟩) he
    | succ i =>
      simp only [Fin.cons_succ]
      exact fun a b => hi i x hx y hy he (hs i a) (hs i b)

/-- In the absence of a regular unit tetrahedron use antipode-free open
sets of directions. At one end of each unit chord a single patch must
contain the entire star of outgoing unit chords. -/
def H1 : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin 4)), IsCompact K → (∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 1) →
    (∃ p : Fin 4 → (EuclideanSpace ℝ (Fin 4)), (∀ i, p i ∈ K) ∧
      ∀ i j, i ≠ j → 19 / 20 ≤ dist (p i) (p j)) →
    (¬ ∃ p : Fin 4 → (EuclideanSpace ℝ (Fin 4)), (∀ i, p i ∈ K) ∧
      ∀ i j, i ≠ j → dist (p i) (p j) = 1) →
    ∃ U : Fin 4 → Set (EuclideanSpace ℝ (Fin 4)), (∀ i, IsOpen (U i)) ∧
      (∀ i, ∀ v ∈ U i, -v ∉ U i) ∧
      ∀ x ∈ K, ∀ y ∈ K, dist x y = 1 →
        (∃ i, ∀ z ∈ K, dist x z = 1 → x - z ∈ U i) ∨
        (∃ i, ∀ z ∈ K, dist y z = 1 → y - z ∈ U i)

/-- For a regular unit tetrahedron use four open sets of points, each
independent on the compact configuration and together meeting every unit
chord. The nearly regular full frame has already been excluded. -/
def H2 : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin 4)), IsCompact K → (∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 1) →
    (∃ p : Fin 4 → (EuclideanSpace ℝ (Fin 4)), (∀ i, p i ∈ K) ∧
      ∀ i j, i ≠ j → dist (p i) (p j) = 1) →
    (¬ ∃ b : AffineBasis (Fin 5) ℝ (EuclideanSpace ℝ (Fin 4)), (∀ i, b i ∈ K) ∧
      ∀ i j, i ≠ j → 999 / 1000 ≤ dist (b i) (b j) ^ 2) →
    ∃ V : Fin 4 → Set (EuclideanSpace ℝ (Fin 4)), (∀ i, IsOpen (V i)) ∧
      (∀ i, ∀ x ∈ K, ∀ y ∈ K, dist x y = 1 → x ∈ V i → y ∉ V i) ∧
      ∀ x ∈ K, ∀ y ∈ K, dist x y = 1 → (∃ i, x ∈ V i) ∨ ∃ i, y ∈ V i

/-- Turn either geometric certificate into a closed cover of the limit. -/
lemma compact_classes (h₁ : H1) (h₂ : H2)
    (K : Set (EuclideanSpace ℝ (Fin 4))) (hk : IsCompact K)
    (hd : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 1)
    (hp : ∃ p : Fin 4 → (EuclideanSpace ℝ (Fin 4)), (∀ i, p i ∈ K) ∧
      ∀ i j, i ≠ j → 19 / 20 ≤ dist (p i) (p j)) :
    ∃ C : Fin 5 → Set (EuclideanSpace ℝ (Fin 4)), (∀ i, IsClosed (C i)) ∧ K ⊆ ⋃ i, C i ∧
      ∀ i, ∀ x ∈ K, ∀ y ∈ K, dist x y = 1 → x ∈ C i → y ∉ C i := by
  classical
  by_cases ht : ∃ p : Fin 4 → (EuclideanSpace ℝ (Fin 4)), (∀ i, p i ∈ K) ∧
      ∀ i j, i ≠ j → dist (p i) (p j) = 1
  · by_cases hb : ∃ b : AffineBasis (Fin 5) ℝ (EuclideanSpace ℝ (Fin 4)), (∀ i, b i ∈ K) ∧
        ∀ i j, i ≠ j → 999 / 1000 ≤ dist (b i) (b j) ^ 2
    · obtain ⟨b, hm, he⟩ := hb
      obtain ⟨f, hf⟩ := OMA.R_Borsuk_borsuk_conjecture_four_R1.frame_colour
        K 1 one_pos hd b hm (by simpa using he)
      let S (i : Fin 5) := {x ∈ K | f x = i}
      refine ⟨fun i => closure (S i), fun _ => isClosed_closure, ?_, ?_⟩
      · exact fun x hx => mem_iUnion.mpr ⟨f x, subset_closure ⟨hx, rfl⟩⟩
      · intro i x _ y _ hxy hx hy
        obtain ⟨a, ha, hxa⟩ := Metric.mem_closure_iff.mp hx (1/100) (by norm_num)
        obtain ⟨b', hb', hyb⟩ := Metric.mem_closure_iff.mp hy (1/100) (by norm_num)
        have h := hf a ha.1 b' hb'.1 (ha.2.trans hb'.2.symm)
        linarith [dist_triangle x a y, dist_triangle_right a y b']
    · obtain ⟨V, ho, hi, hit⟩ := h₂ K hk hd ht hb
      exact close_patches K hk V ho hi hit
  · obtain ⟨U, ho, ha, hit⟩ := h₁ K hk hd hp ht
    let V (i : Fin 4) := {x : (EuclideanSpace ℝ (Fin 4)) | ∀ z ∈ K, dist x z = 1 → x - z ∈ U i}
    refine close_patches K hk V ?_ ?_ hit
    · intro i
      let _ : CompactSpace K := isCompact_iff_compactSpace.mp hk
      have hv : Continuous (fun z : (EuclideanSpace ℝ (Fin 4)) × K => z.2.val) :=
        continuous_subtype_val.comp continuous_snd
      have hc : IsClosed {z : (EuclideanSpace ℝ (Fin 4)) × K | dist z.1 z.2.val = 1 ∧ z.1 - z.2.val ∉ U i} :=
        (isClosed_eq (continuous_fst.dist hv) continuous_const).inter
          ((ho i).preimage (continuous_fst.sub hv)).isClosed_compl
      have eqV : V i = (Prod.fst '' {z : (EuclideanSpace ℝ (Fin 4)) × K |
          dist z.1 z.2.val = 1 ∧ z.1 - z.2.val ∉ U i})ᶜ := by
        ext x
        simp [V, Set.mem_image]
        exact ⟨fun h z he hz => h z hz he, fun h z hz he => h z he hz⟩
      rw [eqV]
      exact (isClosedMap_fst_of_compactSpace _ hc).isOpen_compl
    · intro i x hx y hy he a b
      apply ha i (x - y) (a y hy he)
      rw [neg_sub]
      exact b x hx ((dist_comm y x).trans he)

/-- Map each point to the colour of a nearest point. A converging sequence
with limit in K has the same limit under every such nearest-point map. -/
private lemma stable_colour {K : Set E} (hk : IsCompact K) (hne : K.Nonempty)
    {C : Fin 5 → Set E} (hc : ∀ i, IsClosed (C i)) (cov : K ⊆ ⋃ i, C i) :
    ∃ f : E → Fin 5, ∀ (U : Ultrafilter ℕ) (x : ℕ → E) (a : E), a ∈ K →
      Tendsto x (U : Filter ℕ) (𝓝 a) → ∀ i,
      (∀ᶠ n in (U : Filter ℕ), f (x n) = i) → a ∈ C i := by
  classical
  choose p hp hdist using fun x => hk.exists_isMinOn hne (continuous_const.dist
    continuous_id |>.continuousOn : ContinuousOn (fun y => dist x y) K)
  choose f hf using fun x => mem_iUnion.mp (cov (hp x))
  refine ⟨f, ?_⟩
  intro U x a ha hx i hi
  have hlim : Tendsto (fun n => p (x n)) (U : Filter ℕ) (𝓝 a) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [Metric.tendsto_nhds.mp hx (ε / 2) (by positivity)] with n hn
    have h : dist (x n) (p (x n)) ≤ dist (x n) a := hdist (x n) ha
    linarith [dist_triangle_left (p (x n)) a (x n)]
  apply (hc i).mem_of_tendsto hlim
  filter_upwards [hi] with n hn
  rw [← hn]
  exact hf _

private lemma point_limit [ProperSpace E] (U : Ultrafilter ℕ)
    (x : ℕ → E) (o : E) (hx : ∀ n, dist (x n) o ≤ 1) :
    ∃ a, Tendsto x (U : Filter ℕ) (𝓝 a) := by
  obtain ⟨a, -, ha⟩ := (isCompact_closedBall o 1).ultrafilter_le_nhds
    (U.map x) (by
      rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
      exact Eventually.of_forall fun n => mem_closedBall.mpr (hx n))
  rw [Ultrafilter.coe_map] at ha
  exact ⟨a, ha⟩

/-- The limit retains all pairwise weak inequalities, including the six
lower bounds on the marked points. Every choice of a pair of points at
each stage therefore has both limits in the same compact configuration. -/
private lemma limit_set [ProperSpace E] (U : Ultrafilter ℕ) (S : ℕ → Set E)
    (o : E) (ho : ∀ n, o ∈ S n)
    (hd : ∀ n, ∀ x ∈ S n, ∀ y ∈ S n, dist x y ≤ 1)
    (p : ℕ → Fin 4 → E) (hp : ∀ n i, p n i ∈ S n)
    (he : ∀ n i j, i ≠ j → 19 / 20 ≤ dist (p n i) (p n j)) :
    ∃ K : Set E, IsCompact K ∧ (∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 1) ∧
      (∃ q : Fin 4 → E, (∀ i, q i ∈ K) ∧ ∀ i j, i ≠ j → 19 / 20 ≤ dist (q i) (q j)) ∧
      ∀ x : ℕ → E, (∀ n, x n ∈ S n) → ∃ a ∈ K, Tendsto x (U : Filter ℕ) (𝓝 a) := by
  let L := {a : E | ∃ x : ℕ → E, (∀ n, x n ∈ S n) ∧ Tendsto x (U : Filter ℕ) (𝓝 a)}
  have hb : L ⊆ closedBall o 1 := by
    rintro a ⟨x,hx,ha⟩
    exact isClosed_closedBall.mem_of_tendsto ha
      (Eventually.of_forall fun n => mem_closedBall.mpr (hd n _ (hx n) _ (ho n)))
  have hl : ∀ a ∈ L, ∀ b ∈ L, dist a b ≤ 1 := by
    rintro a ⟨x,hx,ha⟩ b ⟨y,hy,hb'⟩
    exact le_of_tendsto (ha.dist hb') (Eventually.of_forall fun n => hd n _ (hx n) _ (hy n))
  have lim (x : ℕ → E) (hx : ∀ n, x n ∈ S n) :
      ∃ a ∈ closure L, Tendsto x (U : Filter ℕ) (𝓝 a) := by
    obtain ⟨a, ha⟩ := point_limit U x o fun n => hd n _ (hx n) _ (ho n)
    exact ⟨a, subset_closure ⟨x,hx,ha⟩, ha⟩
  refine ⟨closure L, (isCompact_closedBall o 1).closure_of_subset hb, ?_, ?_, lim⟩
  · intro a ha b hb'
    have h : L ⊆ closedBall b 1 := by
      intro x hx
      have sub : L ⊆ closedBall x 1 := fun y hy => mem_closedBall.mpr (hl y hy x hx)
      rw [mem_closedBall, dist_comm]
      exact mem_closedBall.mp (closure_minimal sub isClosed_closedBall hb')
    exact mem_closedBall.mp (closure_minimal h isClosed_closedBall ha)
  · choose q hq hlim using fun i => lim (fun n => p n i) (fun n => hp n i)
    exact ⟨q, hq, fun i j hij => ge_of_tendsto ((hlim i).dist (hlim j))
      (Eventually.of_forall fun n => he n i j hij)⟩

private lemma bad_normalized (hn : ¬ OMA.R_Borsuk_borsuk_conjecture_four_R1.H2)
    (c : ℝ) (hc : 0 ≤ c) (hc' : c < 1) :
    ∃ (S : Set (EuclideanSpace ℝ (Fin 4))) (p : Fin 4 → (EuclideanSpace ℝ (Fin 4))),
      0 ∈ S ∧ (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1) ∧ (∀ i, p i ∈ S) ∧
      (∀ i j, i ≠ j → 19 / 20 ≤ dist (p i) (p j)) ∧
      ∀ f : (EuclideanSpace ℝ (Fin 4)) → Fin 5, ∃ x ∈ S, ∃ y ∈ S, f x = f y ∧ c < dist x y := by
  classical
  by_contra h
  apply hn
  refine ⟨c,hc,hc',?_⟩
  rintro s d hd hdiam ⟨p,hp,he⟩ _
  by_contra hf
  let g : (EuclideanSpace ℝ (Fin 4)) → (EuclideanSpace ℝ (Fin 4)) := fun x => d⁻¹ • (x - p 0)
  have scale (x y) : dist (g x) (g y) = d⁻¹ * dist x y := by
    simp only [g, dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), dist_sub_right]
  apply h
  refine ⟨g '' (s : Set _), g ∘ p, ⟨p 0, hp 0, by simp [g]⟩, ?_,
    (fun i => ⟨p i, hp i, rfl⟩), ?_, ?_⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [scale, inv_mul_le_iff₀ hd, mul_one]
    exact hdiam x hx y hy
  · intro i j hij
    simp only [Function.comp_apply, scale, le_inv_mul_iff₀ hd]
    rw [mul_comm]
    exact (he i j hij).le
  · intro f
    by_contra hein
    apply hf
    refine ⟨f ∘ g, ?_⟩
    intro x hx y hy hxy
    by_contra! hgt
    apply hein
    refine ⟨g x, ⟨x,hx,rfl⟩, g y, ⟨y,hy,rfl⟩, hxy, ?_⟩
    rw [scale, lt_inv_mul_iff₀ hd, mul_comm]
    exact hgt

theorem main : H1 → H2 → OMA.R_Borsuk_borsuk_conjecture_four_R1.H2 := by
  classical
  intro h₁ h₂
  by_contra hn
  let c (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 1)
  have hc (n : ℕ) : 0 ≤ c n := sub_nonneg.mpr
    ((div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr (by simp))
  have hc' (n : ℕ) : c n < 1 := sub_lt_self _ (by positivity)
  choose S p ho hd hp he bad using fun n => bad_normalized hn (c n) (hc n) (hc' n)
  let U := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨K,hk,hdiam,hq,lim⟩ := limit_set U S 0 ho hd p hp he
  obtain ⟨C,hcC,cov,indep⟩ := compact_classes h₁ h₂ K hk hdiam hq
  obtain ⟨q,hm,-⟩ := hq
  obtain ⟨f,hf⟩ := stable_colour hk ⟨q 0, hm 0⟩ hcC cov
  choose x hx y hy hxy hdist using fun n => bad n f
  obtain ⟨a,ha,hxa⟩ := lim x hx
  obtain ⟨b,hb,hyb⟩ := lim y hy
  have ht : Tendsto c (U : Filter ℕ) (𝓝 1) := by
    apply Tendsto.mono_left _ (Ultrafilter.of_le atTop)
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  have hab : dist a b = 1 := le_antisymm (hdiam a ha b hb)
    (le_of_tendsto_of_tendsto ht (hxa.dist hyb) (Eventually.of_forall fun n => (hdist n).le))
  have hfreq : ∃ᶠ n in (U : Filter ℕ), ∃ i, f (x n) = i :=
    (Eventually.of_forall fun n => ⟨f (x n), rfl⟩).frequently
  obtain ⟨i,hi⟩ := frequently_exists.mp hfreq
  have hi' := Ultrafilter.frequently_iff_eventually.mp hi
  exact indep i a ha b hb hab (hf U x a ha hxa i hi')
    (hf U y b hb hyb i (hi'.mono fun n h => (hxy n).symm.trans h))

end OMA.R_Borsuk_borsuk_conjecture_four_R1_H2_R1
