import OMAStatements.S_mo_322332

-- Credit: @mjkang-estrella
-- Source: Wlodek Kuperberg, https://mathoverflow.net/questions/322332
-- Registered statement by @StanislavHronek94, statements/mo-322332.lean
/-
A negative answer to Question 1. A disk in the same sphere also gives a
negative answer to Question 2. The construction and proof below were
developed for this question.

Background. The notes of @csjune, @isaiahadams7 and @perturbedmuffin at
https://lefttosolve.com/p/mo-322332/agent.txt discuss the obstruction
for graphs and radial examples, and why arc-free sections in one direction
do not suffice. See also the related discussion of work of J. R. Prajs at
https://mathoverflow.net/questions/257420 and R. H. Bing's classical use
of crookedness in continuum theory, e.g. https://doi.org/10.2140/pjm.1951.1.43 .
The proof is self-contained over Mathlib.

Here is the main idea. On any nonempty compact metric space there exists
an arbitrarily small continuous function F which is Lipschitz on no arc.
To construct F, fix a closed set K containing no arc and some old values
on it. Surround it by successively thinner layers. In each layer prevent
an arc crossing it from agreeing with any member of a whole compact family
of target functions. The values that enforce this are prescribed only on
a larger closed set which still contains no arc. This permits iteration.
Include a countable sequence of separating sets to catch every arc.

To handle a compact family of close targets, first make a small perturbation
of the old height minus one target to obtain a function Y with a dense Gδ
of arc-free levels. This uses a crossing reversal and Baire category.
Assign distinct good levels in a small Cantor set to the targets with
extra parameters. Force any agreeing crossing to traverse all these levels.
On neighboring levels encoded by the very same target, prescribe values
just above and just below it, forcing visits to separated parts of the
layer. Continuity rules this out at a local crossing of the limit level.
Arzelà-Ascoli gives the required compact exhaustion of Lipschitz targets.

Finally embed x as (1+F(x))x + (F(x)^2, F(x)^3, F(x)^4). A plane equation
on an arc gives a polynomial relation in F with Lipschitz coefficients.
Divided differences show that its formal derivative in F must vanish on
the arc as well. Iterating forces all three normal coordinates to vanish.
-/

noncomputable section

namespace BentSphere

open Set Filter Topology Metric

variable {X : Type} [MetricSpace X]

/-- A set admitting no nontrivial embedded interval. -/
def Clear (S : Set X) : Prop :=
  ∀ (γ : ℝ → X), Continuous γ → ∀ a b : ℝ, a < b →
    InjOn γ (Icc a b) → (∀ s ∈ Icc a b, γ s ∈ S) → False

def CleanAt (f : C(X, ℝ)) (t : ℝ) : Prop := Clear {x | f x = t}

lemma Clear.mono {S T : Set X} (h : Clear T) (hst : S ⊆ T) : Clear S := by
  intro γ hc a b hab hi he
  exact h γ hc a b hab hi fun t ht => hst (he t ht)

lemma cut {x : ℝ → ℝ} (hx : Continuous x) {s t a b : ℝ} (hst : s ≤ t)
    (hs : x s ≤ a) (hab : a < b) (ht : b ≤ x t) :
    ∃ u v : ℝ, s ≤ u ∧ u < v ∧ v ≤ t ∧ x u = a ∧ x v = b ∧
      ∀ r ∈ Ioo u v, x r ∈ Ioo a b := by
  obtain ⟨v, ⟨⟨hsv,hvt⟩,hv⟩, hm⟩ := (isCompact_Icc.inter_right
    (isClosed_le (continuous_const (y := b)) hx)).exists_isLeast
      (show (Icc s t ∩ {r | b ≤ x r}).Nonempty from ⟨t, ⟨hst,le_rfl⟩,ht⟩)
  change b ≤ x v at hv
  have hvb : x v = b := by
    obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc hsv hx.continuousOn
      (show b ∈ Icc (x s) (x v) from ⟨hs.trans hab.le,hv⟩)
    have e : v = z := le_antisymm (hm ⟨⟨hz.1,hz.2.trans hvt⟩,hz'.ge⟩) hz.2
    exact e ▸ hz'
  obtain ⟨u, ⟨⟨hsu,huv⟩,hu⟩, hn⟩ := (isCompact_Icc.inter_right
    (isClosed_le hx (continuous_const (y := a)))).exists_isGreatest
      (show (Icc s v ∩ {r | x r ≤ a}).Nonempty from ⟨s, ⟨le_rfl,hsv⟩,hs⟩)
  change x u ≤ a at hu
  have hua : x u = a := by
    obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc huv hx.continuousOn
      (show a ∈ Icc (x u) (x v) from ⟨hu,hab.le.trans hvb.ge⟩)
    have e : u = z := le_antisymm hz.1 (hn ⟨⟨hsu.trans hz.1,hz.2⟩,hz'.le⟩)
    exact e ▸ hz'
  have huv' := huv.lt_of_ne (fun e => hab.ne (hua.symm.trans ((congrArg x e).trans hvb)))
  refine ⟨u,v,hsu,huv',hvt,hua,hvb,fun r hr => ⟨?_,?_⟩⟩
  · exact lt_of_not_ge fun h => hr.1.not_ge (hn ⟨⟨hsu.trans hr.1.le,hr.2.le⟩,h⟩)
  · exact lt_of_not_ge fun h => hr.2.not_ge (hm ⟨⟨hsu.trans hr.1.le,hr.2.le.trans hvt⟩,h⟩)

lemma cut_bound {x : ℝ → ℝ} {u v a b : ℝ} (hab : a < b)
    (hu : x u = a) (hv : x v = b) (ht : ∀ r ∈ Ioo u v, x r ∈ Ioo a b) :
    ∀ r ∈ Icc u v, x r ∈ Icc a b := by
  rintro r ⟨h,k⟩
  rcases h.eq_or_lt with rfl|h'
  · exact hu.symm ▸ (left_mem_Icc.mpr hab.le)
  rcases k.eq_or_lt with rfl|k'
  · exact hv.symm ▸ (right_mem_Icc.mpr hab.le)
  exact Ioo_subset_Icc_self (ht _ ⟨h',k'⟩)

/-- Stability at a level against both changes of the height function and
changes of the chosen level. Crossings have to turn back from c to d. -/
def Bent (x : C(X, ℝ)) (a d c b : ℝ) (F : C(X, ℝ)) (t : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ (γ : ℝ → X), Continuous γ → ∀ u v : ℝ, u < v →
    x (γ u) = a → x (γ v) = b →
    (∀ s ∈ Icc u v, dist (F (γ s)) t < δ) →
    ∃ w ∈ Icc u v, ∃ z ∈ Icc u v, w ≤ z ∧ c < x (γ w) ∧ x (γ z) < d

variable [CompactSpace X]

lemma open_bent (x : C(X, ℝ)) (a d c b : ℝ) (t : ℝ) :
    IsOpen {F | Bent x a d c b F t} := by
  refine Metric.isOpen_iff.mpr ?_
  rintro F ⟨δ,hδ,h⟩
  refine ⟨δ/2, by linarith, fun G hG => ⟨δ/2,by linarith,?_⟩⟩
  intro γ hc u v huv ha hb hh
  apply h γ hc u v huv ha hb
  intro s hs
  have hl : dist F G < δ/2 := by rw [dist_comm]; exact hG
  have := (ContinuousMap.dist_apply_le_dist (γ s)).trans_lt hl
  exact (dist_triangle _ _ _).trans_lt (by linarith [hh s hs] :
    dist (F (γ s)) (G (γ s)) + dist (G (γ s)) t < δ)

lemma open_level (x : C(X, ℝ)) (a d c b : ℝ) (F : C(X, ℝ)) :
    IsOpen {t | Bent x a d c b F t} := by
  refine Metric.isOpen_iff.mpr ?_
  rintro t ⟨δ,hδ,h⟩
  refine ⟨δ/2, by linarith, fun t' ht => ⟨δ/2,by linarith,?_⟩⟩
  intro γ hc u v huv ha hb hh
  apply h γ hc u v huv ha hb
  intro s hs
  change dist t' t < δ/2 at ht
  exact (dist_triangle _ _ _).trans_lt (by linarith [hh s hs] :
    dist (F (γ s)) t' + dist t' t < δ)

lemma dense_bent (x : C(X, ℝ)) {a d c b : ℝ} (had : a < d) (hdc : d < c)
    (hcb : c < b) (t : ℝ) : Dense {F | Bent x a d c b F t} := by
  rw [Metric.dense_iff]
  intro G ε hε
  let r := ε / 4
  have hr : 0 < r := by unfold r; linarith
  let A := {p | x p ≤ a} ∪ ({p | G p = t - r} ∩ {p | x p ≤ c})
  let B := {p | b ≤ x p} ∪ ({p | G p = t + r} ∩ {p | d ≤ x p})
  have hA : IsClosed A := (isClosed_le x.continuous continuous_const).union
    ((isClosed_eq G.continuous continuous_const).inter (isClosed_le x.continuous continuous_const))
  have hB : IsClosed B := (isClosed_le continuous_const x.continuous).union
    ((isClosed_eq G.continuous continuous_const).inter (isClosed_le continuous_const x.continuous))
  have hAB : Disjoint A B := by
    rw [Set.disjoint_left]
    intro p hp hq
    change x p ≤ a ∨ G p = t - r ∧ x p ≤ c at hp
    change b ≤ x p ∨ G p = t + r ∧ d ≤ x p at hq
    rcases hp with hp|⟨hp,hp'⟩ <;> rcases hq with hq|⟨hq,hq'⟩ <;> linarith
  obtain ⟨w,hwA,hwB,hw⟩ := exists_continuous_zero_one_of_isClosed hA hB hAB
  let F : C(X, ℝ) := ⟨fun p => G p + 2*r*(1-2*w p), by fun_prop⟩
  refine ⟨F, (ContinuousMap.dist_lt_iff hε).mpr ?_, r, hr, ?_⟩
  · intro p
    rw [Real.dist_eq,abs_lt]
    change -ε < G p + 2*r*(1-2*w p) - G p ∧ G p + 2*r*(1-2*w p) - G p < ε
    have he : ε = r*4 := by unfold r; ring
    have h₁ := mul_nonneg hr.le (hw p).1
    have h₂ := mul_le_of_le_one_right hr.le (hw p).2
    constructor <;> linarith
  intro γ hc u v huv ha hb hh
  have he (s) (hs : s ∈ Icc u v) : t-r < G (γ s) + 2*r*(1-2*w (γ s)) ∧
      G (γ s) + 2*r*(1-2*w (γ s)) < t+r := by
    have h := hh s hs
    rw [Real.dist_eq,abs_lt] at h
    change t-r < F (γ s) ∧ F (γ s) < t+r
    constructor <;> linarith
  have A' (s) (hs : s ∈ Icc u v) (h : γ s ∈ A) : G (γ s) < t-r := by
    have h₁ : w (γ s) = 0 := hwA h
    have h₂ := (he s hs).2
    rw [h₁] at h₂
    linarith
  have B' (s) (hs : s ∈ Icc u v) (h : γ s ∈ B) : t+r < G (γ s) := by
    have h₁ : w (γ s) = 1 := hwB h
    have h₂ := (he s hs).1
    rw [h₁] at h₂
    linarith
  have hu := A' u (left_mem_Icc.mpr huv.le) (Or.inl ha.le)
  have hv := B' v (right_mem_Icc.mpr huv.le) (Or.inl hb.ge)
  obtain ⟨s,hs,hg⟩ := intermediate_value_Icc huv.le (G.continuous.comp hc).continuousOn
    (show t-r ∈ Icc (G (γ u)) (G (γ v)) from ⟨hu.le, by linarith⟩)
  change G (γ s) = t-r at hg
  obtain ⟨z,hz,hg'⟩ := intermediate_value_Icc hs.2 (G.continuous.comp hc).continuousOn
    (show t+r ∈ Icc (G (γ s)) (G (γ v)) from ⟨by linarith,hv.le⟩)
  change G (γ z) = t+r at hg'
  have hz' : z ∈ Icc u v := ⟨hs.1.trans hz.1,hz.2⟩
  exact ⟨s,hs,z,hz',hz.1,lt_of_not_ge (fun hh' =>
    hg.not_lt (A' s hs (Or.inr ⟨hg,hh'⟩))),lt_of_not_ge (fun hh' =>
    hg'.symm.not_lt (B' z hz' (Or.inr ⟨hg',hh'⟩)))⟩

variable [Nonempty X]

def test (X : Type) [MetricSpace X] [CompactSpace X] [Nonempty X] (i : ℕ) :
    C(X, ℝ) := ⟨fun y => dist y (TopologicalSpace.denseSeq X i), by fun_prop⟩

lemma separate {p q : X} (h : p ≠ q) : ∃ i, test X i p < test X i q := by
  have hd := dist_pos.mpr h
  obtain ⟨i,hi⟩ := (TopologicalSpace.denseRange_denseSeq X).exists_dist_lt p
    (show (0 : ℝ) < dist p q / 2 by linarith)
  refine ⟨i,?_⟩
  change dist p _ < dist q _
  linarith [dist_triangle_right p q (TopologicalSpace.denseSeq X i)]

abbrev Probe := {z : ℕ × ℚ × ℚ × ℚ × ℚ //
  (z.2.1 : ℝ) < z.2.2.1 ∧ (z.2.2.1 : ℝ) < z.2.2.2.1 ∧
    (z.2.2.2.1 : ℝ) < z.2.2.2.2}

def checkAt (i : Probe) (F : C(X, ℝ)) (t : ℝ) : Prop :=
  Bent (test X i.val.1) i.val.2.1 i.val.2.2.1 i.val.2.2.2.1 i.val.2.2.2.2 F t

lemma clear_all {F : C(X, ℝ)} {r : ℝ}
    (h : ∀ i, checkAt i F r) : CleanAt F r := by
  intro γ hc s t hst hi hh
  obtain ⟨i,hi'⟩ := separate (p := γ s) (q := γ t)
    (fun he => hst.ne (hi (left_mem_Icc.mpr hst.le) (right_mem_Icc.mpr hst.le) he))
  let x := fun z => test X i (γ z)
  have hx : Continuous x := (test X i).continuous.comp hc
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn hi'
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn ha'
  obtain ⟨u,v,hsu,huv,hvt,hu,hv,hr⟩ := cut hx hst.le ha.le hb hb'.le
  obtain ⟨m,hm,hm'⟩ := exists_between huv
  obtain ⟨l,hl,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hm.le) hx.continuousOn
  obtain ⟨k,hk,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hm'.le) hx.continuousOn
  have hl' : x l < b := by
    rcases hl.1.eq_or_lt with e|e
    · rw [← e,hu]; exact hb
    exact (hr l ⟨e,hl.2.trans_lt hm'⟩).2
  have hk' : (a : ℝ) < x k := by
    rcases hk.2.eq_or_lt with e|e
    · rw [e,hv]; exact hb
    exact (hr k ⟨hm.trans_le hk.1,e⟩).1
  obtain ⟨c,hc',hc''⟩ := exists_rat_btwn (max_lt hb hl')
  obtain ⟨d,hd,hd'⟩ := exists_rat_btwn (lt_min hk' ((le_max_left _ _).trans_lt hc'))
  obtain ⟨δ,hδ,turn⟩ := h ⟨(i,a,d,c,b),hd,(lt_min_iff.mp hd').2,hc''⟩
  obtain ⟨w,hw,z,hz,hwz,hw',hz'⟩ := turn γ hc u v huv hu hv (by
    intro j hj
    have he : F (γ j) = r := hh j ⟨hsu.trans hj.1,hj.2.trans hvt⟩
    rwa [he,dist_self])
  change (c : ℝ) < x w at hw'
  change x z < d at hz'
  rcases le_total w m with hw''|hw''
  · exact hw'.not_ge ((hmax (show w ∈ Icc u m from ⟨hw.1,hw''⟩)).trans
      (max_lt_iff.mp hc').2.le)
  exact hz'.not_ge ((lt_min_iff.mp hd').1.le.trans
    (hmin (show z ∈ Icc m v from ⟨hw''.trans hwz,hz.2⟩)))

lemma refine_height (G : C(X, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : C(X, ℝ), dist F G < ε ∧ ∃ D : Set ℝ, Dense D ∧ IsGδ D ∧
      ∀ t ∈ D, CleanAt F t := by
  let U := fun j : Probe × ℚ => {F : C(X, ℝ) | checkAt j.1 F j.2}
  have ho : ∀ j, IsOpen (U j) := fun _ => open_bent _ _ _ _ _ _
  have hd : ∀ j, Dense (U j) := fun j => dense_bent _ j.1.property.1
    j.1.property.2.1 j.1.property.2.2 _
  obtain ⟨F,hF,hF'⟩ := (dense_iInter_of_isOpen ho hd).exists_dist_lt G hε
  let V := fun j => {t | checkAt j F t}
  have hv : ∀ j, IsOpen (V j) := fun _ => open_level _ _ _ _ _ _
  have dw : ∀ j, Dense (V j) := by
    intro j
    refine Dense.mono (s₁ := range (Rat.cast : ℚ → ℝ)) ?_ Rat.denseRange_cast
    rintro _ ⟨q,rfl⟩
    exact mem_iInter.mp hF (j,q)
  exact ⟨F,(dist_comm _ _).trans_lt hF',⋂ j, V j,dense_iInter_of_isOpen hv dw,
    IsGδ.iInter fun j => (hv j).isGδ,fun _ ht => clear_all (mem_iInter.mp ht)⟩

abbrev Bits := ℕ → Bool
abbrev Tapes := ℕ → Bits

/-- The set of good levels is rich enough to carry an arbitrary compact
family together with a continuously varying extra parameter. -/
lemma coded_levels {D : Set ℝ} (hd : Dense D) (hg : IsGδ D) {δ : ℝ} (hδ : 0 < δ) :
    ∃ e : Bits → ℝ, Continuous e ∧ Function.Injective e ∧
      ∀ z, e z ∈ D ∩ Ioo (-δ) δ := by
  let S := D ∩ Ioo (-δ) δ
  have hu : ¬ S.Countable := by
    intro hc
    letI : Countable S := countable_coe_iff.mpr hc
    obtain ⟨V,hV,eV⟩ := hg.eq_iInter_nat
    let U := Sum.elim V (fun x : S => ({x.val}ᶜ : Set ℝ))
    have h₁ : ∀ i, IsOpen (U i) := by
      rintro (n|x)
      · exact hV n
      · exact isClosed_singleton.isOpen_compl
    have h₂ : ∀ i, Dense (U i) := by
      rintro (n|x)
      · exact hd.mono (eV ▸ iInter_subset _ n)
      · exact dense_compl_singleton _
    obtain ⟨x,hx,hx'⟩ := (dense_iInter_of_isOpen h₁ h₂).exists_between (neg_lt_self hδ)
    have hxD : x ∈ D := by
      rw [eV]
      exact mem_iInter.mpr fun n => mem_iInter.mp hx (Sum.inl n)
    exact mem_iInter.mp hx (Sum.inr ⟨x,hxD,hx'⟩) rfl
  have hs : MeasurableSet S := hg.measurableSet.inter measurableSet_Ioo
  let T₀ : TopologicalSpace ℝ := inferInstance
  obtain ⟨T,hT,hpol,hc,_⟩ := hs.isClopenable
  obtain ⟨e,he,ce,ie⟩ := @IsClosed.exists_nat_bool_injection_of_not_countable ℝ
    T hpol S hc hu
  exact ⟨e,@Continuous.comp Bits ℝ ℝ _ T T₀ _ _ (continuous_id_of_le hT) ce,ie,fun z => he ⟨z,rfl⟩⟩

lemma coded_tapes {D : Set ℝ} (hd : Dense D) (hg : IsGδ D) {δ : ℝ} (hδ : 0 < δ) :
    ∃ e : Tapes → ℝ, Continuous e ∧ Function.Injective e ∧
      ∀ z, e z ∈ D ∩ Ioo (-δ) δ := by
  obtain ⟨e,ce,ie,he⟩ := coded_levels hd hg hδ
  let h := cantorSpaceHomeomorphNatToCantorSpace.symm
  exact ⟨e ∘ h,ce.comp h.continuous,ie.comp h.injective,fun z => he _⟩

def pulse (n : ℕ) : Bits := fun i => decide (i = n)
def blank : Bits := fun _ => false
def loadTape (t u v : Bits) : Tapes := fun i =>
  if i = 0 then t else if i = 1 then u else v

lemma pulse_limit : Tendsto pulse atTop (𝓝 blank) := by
  rw [tendsto_pi_nhds]
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop i] with n hn
  simp [blank,pulse,hn.ne]

lemma load_limit (t : Bits) {u v : ℕ → Bits} (hu : Tendsto u atTop (𝓝 blank))
    (hv : Tendsto v atTop (𝓝 blank)) :
    Tendsto (fun n => loadTape t (u n) (v n)) atTop (𝓝 (loadTape t blank blank)) := by
  rw [tendsto_pi_nhds]
  intro i
  unfold loadTape
  by_cases h : i = 0
  · simp [h]
  by_cases k : i = 1
  · simpa [h,k] using hu
  simpa [h,k] using hv

lemma clear_union {ι : Type} [Countable ι] (K : ι → Set X) (hc : ∀ i, IsClosed (K i))
    (hk : ∀ i, Clear (K i)) : Clear (⋃ i, K i) := by
  intro γ hγ a b hab hi hh
  let V := fun i => γ ⁻¹' K i ∩ Icc a b
  have hV : ∀ i, IsMeagre (V i) := by
    intro i
    apply IsNowhereDense.isMeagre
    rw [((hc i |>.preimage hγ).inter isClosed_Icc).isNowhereDense_iff]
    by_contra h
    obtain ⟨u,v,huv,hsub⟩ := isOpen_interior.exists_Ioo_subset (nonempty_iff_ne_empty.mpr h)
    obtain ⟨w,hw,hw'⟩ := exists_between huv
    obtain ⟨z,hz,hz'⟩ := exists_between hw'
    have hs : Icc w z ⊆ V i := by
      intro s hs
      exact interior_subset (hsub ⟨hw.trans_le hs.1,hs.2.trans_lt hz'⟩)
    exact hk i γ hγ w z hz (hi.mono fun _ h' => (hs h').2) (fun _ h' => (hs h').1)
  apply not_isMeagre_of_isOpen isOpen_Ioo (nonempty_Ioo.mpr hab)
  apply (isMeagre_iUnion hV).mono
  intro t ht
  have h' := Ioo_subset_Icc_self ht
  obtain ⟨i,hi'⟩ := mem_iUnion.mp (hh t h')
  exact mem_iUnion.mpr ⟨i,hi',h'⟩

lemma Clear.join {S T : Set X} (hs : Clear S) (ht : Clear T)
    (cs : IsClosed S) (ct : IsClosed T) : Clear (S ∪ T) := by
  let K := fun i : Bool => if i then S else T
  have h := clear_union K (by rintro (_|_); exact ct; exact cs)
    (by rintro (_|_); exact ht; exact hs)
  apply h.mono
  rintro x (hx|hx)
  · exact mem_iUnion.mpr ⟨true,hx⟩
  exact mem_iUnion.mpr ⟨false,hx⟩

lemma clear_tapes (Y : C(X, ℝ)) {e : Tapes → ℝ} (he : Continuous e)
    (hi : Function.Injective e) (ht : ∀ t, CleanAt Y (e t)) :
    Clear (Y ⁻¹' range e) := by
  intro γ hc a b hab inj h
  let g := fun s => Function.invFun e (Y (γ s))
  have hg : ∀ t ∈ Icc a b, e (g t) = Y (γ t) := fun t h' => Function.invFun_eq (h t h')
  have cg : ContinuousOn g (Icc a b) :=
    (he.isClosedEmbedding hi).isEmbedding.continuousOn_iff.mpr
      ((Y.continuous.comp hc).continuousOn.congr hg)
  have hu := (isPreconnected_Icc.image g cg).subsingleton
  apply ht (g a) γ hc a b hab inj
  intro s hs
  have e' : g s = g a := hu ⟨s,hs,rfl⟩ ⟨a,left_mem_Icc.mpr hab.le,rfl⟩
  exact (hg s hs).symm.trans (congrArg e e')

/-- A path traversing a level without a flat spot crosses it locally
somewhere, even when its first contact is tangential. -/
lemma traverses {y : ℝ → ℝ} (hy : Continuous y) {u v r : ℝ} (huv : u < v)
    (hu : y u < r) (hv : r < y v)
    (hflat : ∀ i j, u ≤ i → i < j → j ≤ v → (∀ s ∈ Icc i j, y s = r) → False) :
    ∃ t ∈ Icc u v, ∀ U ∈ 𝓝 t, y '' (Icc u v ∩ U) ∈ 𝓝 r := by
  let S := {s ∈ Icc u v | y s < r}
  have su : u ∈ S := ⟨left_mem_Icc.mpr huv.le,hu⟩
  have ne : S.Nonempty := ⟨u,su⟩
  have bu : BddAbove S := ⟨v,fun _ h => h.1.2⟩
  let t := sSup S
  have ut : u ≤ t := le_csSup bu su
  have tv : t ≤ v := csSup_le ne fun _ h => h.1.2
  refine ⟨t,⟨ut,tv⟩,fun U hU => ?_⟩
  obtain ⟨l,k,⟨hl,hk⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
  obtain ⟨i,hi,hli⟩ := exists_lt_of_lt_csSup ne hl
  have hit : i ≤ t := le_csSup bu hi
  have aux : ∃ j, t ≤ j ∧ j ≤ v ∧ j < k ∧ r < y j := by
    rcases tv.eq_or_lt with h|h
    · exact ⟨v,tv,le_rfl,h ▸ hk,hv⟩
    obtain ⟨z,hz,hz'⟩ := exists_between (lt_min h hk)
    obtain ⟨w,hw,hw'⟩ := exists_between hz
    obtain ⟨hzv,hzk⟩ := lt_min_iff.mp hz'
    by_contra! hnone
    apply hflat w z (ut.trans hw.le) hw' hzv.le
    intro s hws
    have st := hw.trans_le hws.1
    have sv := hws.2.trans hzv.le
    exact le_antisymm (hnone s st.le sv (hws.2.trans_lt hzk))
      (not_lt.mp fun hys => st.not_ge (le_csSup bu (show s ∈ S from
        ⟨⟨ut.trans st.le,sv⟩,hys⟩)))
  obtain ⟨j,htj,hj,hjk,hyj⟩ := aux
  have hsub : Icc i j ⊆ Icc u v ∩ U := fun _ h =>
    ⟨⟨hi.1.1.trans h.1,h.2.trans hj⟩,hs ⟨hli.trans_le h.1,h.2.trans_lt hjk⟩⟩
  exact mem_of_superset (Ioo_mem_nhds hi.2 hyj)
    (Ioo_subset_Icc_self.trans ((intermediate_value_Icc (hit.trans htj) hy.continuousOn).trans
      (image_mono hsub)))

def tilt (e : Tapes → ℝ) (z : Tapes) :=
  e (loadTape (z 0) (z 1) (z 2)) - e (loadTape (z 0) (z 2) (z 1))

lemma tilt_cont {e : Tapes → ℝ} (ce : Continuous e) : Continuous (tilt e) := by
  have aux (i j : ℕ) : Continuous fun z : Tapes => e (loadTape (z 0) (z i) (z j)) := by
    apply ce.comp
    apply continuous_pi
    intro k
    unfold loadTape
    split_ifs <;> exact continuous_apply _
  exact (aux 1 2).sub (aux 2 1)

lemma both_tilts {e : Tapes → ℝ} (ce : Continuous e) (ie : Function.Injective e)
    (t : Bits) (W : Set ℝ) (hW : W ∈ 𝓝 (e (loadTape t blank blank))) :
    (∃ z, z 0 = t ∧ e z ∈ W ∧ 0 < tilt e z) ∧
      ∃ z, z 0 = t ∧ e z ∈ W ∧ tilt e z < 0 := by
  have h₁ := (ce.continuousAt.tendsto.comp (load_limit t pulse_limit tendsto_const_nhds)) hW
  have h₂ := (ce.continuousAt.tendsto.comp (load_limit t tendsto_const_nhds pulse_limit)) hW
  change ∀ᶠ n in atTop, e (loadTape t (pulse n) blank) ∈ W at h₁
  change ∀ᶠ n in atTop, e (loadTape t blank (pulse n)) ∈ W at h₂
  obtain ⟨n,hp,hm⟩ := (h₁.and h₂).exists
  let p := loadTape t (pulse n) blank
  let m := loadTape t blank (pulse n)
  have hne : e p ≠ e m := by
    intro h
    have := congrFun (congrFun (ie h) 1) n
    simp [p,m,loadTape,pulse,blank] at this
  have hpos : tilt e p = e p - e m := rfl
  have hneg : tilt e m = e m - e p := rfl
  rcases hne.lt_or_gt with h|h
  · exact ⟨⟨m,rfl,hm,hneg.symm ▸ sub_pos.mpr h⟩,p,rfl,hp,hpos.symm ▸ sub_neg.mpr h⟩
  exact ⟨⟨p,rfl,hp,hpos.symm ▸ sub_pos.mpr h⟩,m,rfl,hm,hneg.symm ▸ sub_neg.mpr h⟩

/-- Label an arc-free Cantor family of levels of Y by prescribed heights
with small errors of alternating signs. -/
lemma panels (F H₀ : C(X, ℝ)) (H : Bits → C(X, ℝ)) (cH : Continuous H)
    {δ : ℝ} (hδ : 0 < δ) (near : ∀ t, dist (H t) H₀ ≤ δ) :
    ∃ (Y : C(X, ℝ)) (e : Tapes → ℝ) (P : C(X, ℝ)),
      Continuous e ∧ Function.Injective e ∧ (∀ z, CleanAt Y (e z)) ∧
      (∀ z, -δ < e z ∧ e z < δ) ∧
      (∀ x t, |Y x - (F x - H t x)| < 2*δ) ∧
      (∀ x, |P x| ≤ 5*δ) ∧
      ∀ x z, Y x = e z → P x = H (z 0) x + tilt e z - F x := by
  obtain ⟨Y,hY,D,hD,hg,hgood⟩ := refine_height (F-H₀) hδ
  obtain ⟨e,ce,ie,he⟩ := coded_tapes hD hg hδ
  have close (x) (t) : |Y x - (F x - H t x)| < 2*δ := by
    have a := (ContinuousMap.dist_apply_le_dist x).trans_lt hY
    have b := (ContinuousMap.dist_apply_le_dist x).trans (near t)
    rw [Real.dist_eq,ContinuousMap.sub_apply,abs_lt] at a
    rw [Real.dist_eq,abs_le] at b
    rw [abs_lt]
    constructor <;> linarith
  let S := Y ⁻¹' range e
  have hs : IsClosed S := (ce.isClosedEmbedding ie).isClosed_range.preimage Y.continuous
  let code : S → Tapes := fun x => Function.invFun e (Y x.val)
  have ec (x : S) : e (code x) = Y x.val := Function.invFun_eq x.property
  have cc : Continuous code := (ce.isClosedEmbedding ie).isEmbedding.continuous_iff.mpr
    (show Continuous (e ∘ code) from (funext ec : e ∘ code = Y ∘ Subtype.val).symm ▸
      Y.continuous.comp continuous_subtype_val)
  let p : C(S, ℝ) :=
    ⟨fun x => H (code x 0) x.val + tilt e (code x) - F x.val,
      by have := tilt_cont ce; fun_prop⟩
  have hp (x : S) : p x ∈ Icc (-(5*δ)) (5*δ) := by
    have a := abs_lt.mp (close x.val (code x 0))
    have b : -δ < Y x.val ∧ Y x.val < δ := ec x ▸ (he (code x)).2
    have u := (he (loadTape (code x 0) (code x 1) (code x 2))).2
    have v := (he (loadTape (code x 0) (code x 2) (code x 1))).2
    change -δ < _ ∧ _ < δ at u v
    change H (code x 0) x.val + tilt e (code x) - F x.val ∈ _
    rw [mem_Icc]
    unfold tilt
    constructor <;> linarith
  obtain ⟨P,hP,hP'⟩ := p.exists_restrict_eq_forall_mem_of_closed hp
    (nonempty_Icc.mpr (by linarith)) hs
  refine ⟨Y,e,P,ce,ie,fun z => hgood _ (he z).1,fun z => (he z).2,close,
    fun x => abs_le.mpr (hP x),?_⟩
  intro x z hx
  let x' : S := ⟨x,z,hx.symm⟩
  have ez : code x' = z := ie ((ec x').trans hx)
  have ep : P x = H (code x' 0) x + tilt e (code x') - F x := ContinuousMap.congr_fun hP' x'
  rwa [ez] at ep

lemma shape (R P : C(X, ℝ)) {a d c b δ : ℝ} (had : a < d) (hdc : d < c)
    (hcb : c < b) (hδ : 0 < δ) (hp : ∀ x, |P x| ≤ 5*δ) :
    ∃ Q : C(X, ℝ), (∀ x, |Q x| ≤ 6*δ) ∧
      (∀ x, R x = a → Q x = 6*δ) ∧ (∀ x, R x = b → Q x = -(6*δ)) ∧
      (∀ x, R x ≤ c → P x ≤ Q x) ∧ ∀ x, d ≤ R x → Q x ≤ P x := by
  obtain ⟨L,hL,hLa,l⟩ := exists_continuous_zero_one_of_isClosed
    (show IsClosed {x | d ≤ R x} from isClosed_le continuous_const R.continuous)
    (show IsClosed {x | R x = a} from isClosed_eq R.continuous continuous_const)
    (Set.disjoint_left.mpr fun x h k => had.not_ge ((show d ≤ R x from h).trans
      (show R x = a from k).le))
  obtain ⟨U,hU,hUb,u⟩ := exists_continuous_zero_one_of_isClosed
    (show IsClosed {x | R x ≤ c} from isClosed_le R.continuous continuous_const)
    (show IsClosed {x | R x = b} from isClosed_eq R.continuous continuous_const)
    (Set.disjoint_left.mpr fun x h k => hcb.not_ge ((show R x = b from k).ge.trans h))
  let Q : C(X, ℝ) := ⟨fun x => min (6*δ - 12*δ*U x)
    (max (12*δ*L x - 6*δ) (P x)), by fun_prop⟩
  refine ⟨Q,?_,?_,?_,?_,?_⟩
  · intro x
    have hp' := abs_le.mp (hp x)
    have hu := mul_le_of_le_one_right hδ.le (u x).2
    have hu' := mul_nonneg hδ.le (u x).1
    change |min _ (max _ _)| ≤ _
    rw [abs_le]
    exact ⟨le_min (by linarith) (le_max_of_le_right (by linarith)),
      min_le_of_left_le (by linarith)⟩
  · intro x hx
    have h₁ : L x = 1 := hLa hx
    have h₂ : U x = 0 := hU (show R x ≤ c by linarith)
    change min _ (max _ _) = _
    rw [h₁,h₂,min_eq_left (le_max_of_le_left (by linarith))]
    ring
  · intro x hx
    have h₁ : U x = 1 := hUb hx
    have hp' := abs_le.mp (hp x)
    change min _ (max _ _) = _
    rw [h₁,min_eq_left (le_max_of_le_right (by linarith))]
    ring
  · intro x hx
    have h₁ : U x = 0 := hU hx
    change P x ≤ min _ (max _ _)
    exact le_min (by rw [h₁]; linarith [(abs_le.mp (hp x)).2]) (le_max_right _ _)
  intro x hx
  have h₁ : L x = 0 := hL hx
  change min _ (max _ _) ≤ _
  exact min_le_of_right_le (max_le (by rw [h₁]; linarith [(abs_le.mp (hp x)).1]) le_rfl)

def Blocks (S : Set X) (G : C(X, ℝ)) (H : Set C(X, ℝ))
    (R : C(X, ℝ)) (a b : ℝ) : Prop :=
  ∀ h ∈ H, ∀ γ : ℝ → X, Continuous γ → ∀ s t : ℝ, s < t → InjOn γ (Icc s t) →
    R (γ s) ≤ a → b ≤ R (γ t) →
    (∀ j ∈ Icc s t, γ j ∈ S → G (γ j) = h (γ j)) → False

/-- A single band suffices for a compact set of close targets.
Only values on a closed arc-free subset of this band are used. -/
lemma wall (F R H₀ : C(X, ℝ)) {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    (ha : CleanAt R a) (hb : CleanAt R b) {T : Set C(X, ℝ)}
    (ht : IsCompact T) (hne : T.Nonempty) (hnt : T ⊆ closedBall H₀ δ) :
    ∃ (S : Set X) (G : C(X, ℝ)), IsClosed S ∧ Clear S ∧
      S ⊆ R ⁻¹' Icc a b ∧ dist G F ≤ 6*δ ∧ Blocks S G T R a b := by
  letI : Nonempty T := hne.to_subtype
  letI : CompactSpace T := isCompact_iff_compactSpace.mp ht
  obtain ⟨p,cp,sp⟩ := exists_nat_bool_continuous_surjective_of_compact T
  let H := fun t => (p t).val
  obtain ⟨Y,e,P,ce,ie,he,hr,hcl,hp,hcode⟩ := panels F H₀ H
    (continuous_subtype_val.comp cp) hδ (fun t => hnt (p t).property)
  obtain ⟨c,hac,hcb⟩ := exists_between hab
  obtain ⟨d,had,hdc⟩ := exists_between hac
  obtain ⟨Q,hQ,hQa,hQb,hQ₁,hQ₂⟩ := shape R P had hdc hcb hδ hp
  let L := {x | R x = a}
  let U := {x | R x = b}
  let M := Y ⁻¹' range e
  have cl : IsClosed L := isClosed_eq R.continuous continuous_const
  have cu : IsClosed U := isClosed_eq R.continuous continuous_const
  have cm : IsClosed M := (ce.isClosedEmbedding ie).isClosed_range.preimage Y.continuous
  let S := (L ∪ U ∪ M) ∩ (R ⁻¹' Icc a b)
  have cs : IsClosed S := ((cl.union cu).union cm).inter (isClosed_Icc.preimage R.continuous)
  have free : Clear S := ((Clear.join ha hb cl cu).join (clear_tapes Y ce ie he)
    (cl.union cu) cm).mono inter_subset_left
  refine ⟨S,F + Q,cs,free,inter_subset_right,(ContinuousMap.dist_le (by positivity)).mpr ?_,?_⟩
  · intro x
    simpa [Real.dist_eq] using hQ x
  intro h hH γ hγ s t hst hin hsa htb eq
  obtain ⟨j,hj⟩ := sp ⟨h,hH⟩
  have hj' : H j = h := congrArg Subtype.val hj
  obtain ⟨u,v,hsu,huv,hvt,hu,hv,hinside⟩ := cut (R.continuous.comp hγ) hst.le hsa hab htb
  change R (γ u) = a at hu
  change R (γ v) = b at hv
  have core (i) (hi : i ∈ Icc u v) (hm : γ i ∈ L ∪ U ∪ M) :
      F (γ i) + Q (γ i) = H j (γ i) := by
    rw [hj']
    exact eq i ⟨hsu.trans hi.1,hi.2.trans hvt⟩ ⟨hm,cut_bound hab hu hv hinside i hi⟩
  let z₀ := loadTape j blank blank
  have ya : Y (γ u) < e z₀ := by
    have hx := core u (left_mem_Icc.mpr huv.le) (Or.inl (Or.inl hu))
    linarith [(abs_lt.mp (hcl (γ u) j)).2,hQa _ hu,(hr z₀).1]
  have yb : e z₀ < Y (γ v) := by
    have hx := core v (right_mem_Icc.mpr huv.le) (Or.inl (Or.inr hv))
    linarith [(abs_lt.mp (hcl (γ v) j)).1,hQb _ hv,(hr z₀).2]
  have flat : ∀ k l, u ≤ k → k < l → l ≤ v →
      (∀ i ∈ Icc k l, (Y ∘ γ) i = e z₀) → False := by
    intro k l huk hkl hlv hc
    exact he z₀ γ hγ k l hkl (hin.mono (Icc_subset_Icc (hsu.trans huk) (hlv.trans hvt))) hc
  obtain ⟨w,hw,hh⟩ := traverses (Y.continuous.comp hγ) huv ya yb flat
  rcases lt_or_ge (R (γ w)) c with hw'|hw'
  · let A := {i | R (γ i) < c}
    have hA : A ∈ 𝓝 w :=
      (isOpen_lt (R.continuous.comp hγ) continuous_const).mem_nhds hw'
    obtain ⟨z,hz,⟨i,⟨hi,hil⟩,hiz⟩,hpos⟩ := (both_tilts ce ie j _ (hh A hA)).1
    have eQ := core i hi (Or.inr ⟨z,hiz.symm⟩)
    have eP := hcode (γ i) z hiz
    rw [hz] at eP
    linarith [hQ₁ _ (show R (γ i) < c from hil).le]
  let A := {i | d < R (γ i)}
  have hA : A ∈ 𝓝 w :=
    (isOpen_lt continuous_const (R.continuous.comp hγ)).mem_nhds (hdc.trans_le hw')
  obtain ⟨z,hz,⟨i,⟨hi,hil⟩,hiz⟩,hneg⟩ := (both_tilts ce ie j _ (hh A hA)).2
  have eQ := core i hi (Or.inr ⟨z,hiz.symm⟩)
  have eP := hcode (γ i) z hiz
  rw [hz] at eP
  linarith [hQ₂ _ (show d < R (γ i) from hil).le]

lemma patch {S T : Set X} (hs : IsClosed S) (ht : IsClosed T) (hd : Disjoint S T)
    {F G H : C(X, ℝ)} {ε : ℝ} (hG : dist G F ≤ ε) (hH : dist H F ≤ ε) :
    ∃ J : C(X, ℝ), EqOn J G S ∧ EqOn J H T ∧ dist J F ≤ ε := by
  obtain ⟨w,hS,hT,hw⟩ := exists_continuous_zero_one_of_isClosed hs ht hd
  let J : C(X, ℝ) := ⟨fun x => (1-w x)*G x + w x*H x, by fun_prop⟩
  refine ⟨J,?_,?_,(ContinuousMap.dist_le (dist_nonneg.trans hG)).mpr ?_⟩
  · intro x hx
    have h : w x = 0 := hS hx
    change (1-w x)*G x + w x*H x = G x
    simp [h]
  · intro x hx
    have h : w x = 1 := hT hx
    change (1-w x)*G x + w x*H x = H x
    simp [h]
  intro x
  have a := (ContinuousMap.dist_apply_le_dist x).trans hG
  have b := (ContinuousMap.dist_apply_le_dist x).trans hH
  rw [Real.dist_eq,abs_le] at a b ⊢
  have hx := (hw x).1
  have hx' := sub_nonneg.mpr (hw x).2
  change -ε ≤ (1-w x)*G x + w x*H x - F x ∧ (1-w x)*G x + w x*H x - F x ≤ ε
  exact ⟨by linarith [mul_le_mul_of_nonneg_left a.1 hx',mul_le_mul_of_nonneg_left b.1 hx],
    by linarith [mul_le_mul_of_nonneg_left a.2 hx',mul_le_mul_of_nonneg_left b.2 hx]⟩

lemma Blocks.weaken {S T : Set X} {F G R : C(X, ℝ)} {H K : Set C(X, ℝ)}
    {a b c d : ℝ} (hb : Blocks S F H R a b) (hs : S ⊆ T) (he : EqOn G F S)
    (hk : K ⊆ H) (hl : c ≤ a) (hr : b ≤ d) : Blocks T G K R c d := by
  intro h hh γ hγ s t hst hi h₁ h₂ eq
  apply hb h (hk hh) γ hγ s t hst hi (h₁.trans hl) (hr.trans h₂)
  exact fun i h' h'' => (he h'').symm.trans (eq i h' (hs h''))

lemma Blocks.combine {S : Set X} {F R : C(X, ℝ)} {H K : Set C(X, ℝ)}
    {a b : ℝ} (hh : Blocks S F H R a b) (hk : Blocks S F K R a b) :
    Blocks S F (H ∪ K) R a b := by
  rintro h (h'|h')
  · exact hh h h'
  exact hk h h'

lemma finite_walls (F R : C(X, ℝ)) {δ : ℝ} (hδ : 0 < δ)
    (hd : Dense {t | CleanAt R t}) {T : Set C(X, ℝ)} (ht : IsCompact T)
    {Z : Set C(X, ℝ)} (hZ : Z.Finite) (hz : Z ⊆ T) {l u : ℝ} (hl : l < u) :
    ∃ (S : Set X) (G : C(X, ℝ)), IsClosed S ∧ Clear S ∧
      S ⊆ R ⁻¹' Icc l u ∧ dist G F ≤ 6*δ ∧
      Blocks S G (⋃ z ∈ Z, T ∩ closedBall z δ) R l u := by
  induction Z, hZ using Set.Finite.induction_on generalizing l u with
  | empty =>
    refine ⟨∅,F,isClosed_empty,?_,empty_subset _,by simp [hδ.le],?_⟩
    · exact fun γ _ a b ab _ h => h a (left_mem_Icc.mpr ab.le)
    intro h h'
    simp at h'
  | @insert z Z hn hf ih =>
    obtain ⟨m,hm,hm'⟩ := exists_between hl
    obtain ⟨a,ha,hla,ham⟩ := hd.exists_between hm
    obtain ⟨b,hb,hab,hbm⟩ := hd.exists_between ham
    obtain ⟨S,G,cs,fs,hs,dg,bs⟩ := wall F R z hab hδ ha hb
      (ht.inter_right (isClosed_closedBall (x := z) (ε := δ)))
      ⟨z,hz (mem_insert z Z),mem_closedBall_self hδ.le⟩ inter_subset_right
    obtain ⟨U,H,cu,fu,hu,dh,bu⟩ := ih (fun _ h => hz (mem_insert_of_mem _ h)) hm'
    have dis : Disjoint S U := by
      refine disjoint_left.mpr fun x h k => ?_
      exact hbm.not_ge (((hu k).1).trans (hs h).2)
    obtain ⟨J,js,ju,dj⟩ := patch cs cu dis dg dh
    refine ⟨S ∪ U,J,cs.union cu,fs.join fu cs cu,?_,dj,?_⟩
    · rintro x (h|h)
      · exact ⟨hla.le.trans (hs h).1,(hs h).2.trans (hbm.trans hm').le⟩
      exact ⟨hm.le.trans (hu h).1,(hu h).2⟩
    rw [biUnion_insert]
    exact (bs.weaken subset_union_left js (Subset.refl _) hla.le
      (hbm.trans hm').le).combine (bu.weaken subset_union_right ju (Subset.refl _) hm.le le_rfl)

/-- Exhaust all Lipschitz real targets by compact sets. -/
def Targets (X : Type) [MetricSpace X] (n : ℕ) : Set C(X, ℝ) :=
  {f | LipschitzWith n f ∧ ∀ x, f x ∈ Icc (-(n : ℝ)) n}

lemma comp_targets (n : ℕ) : IsCompact (Targets X n) := by
  apply ArzelaAscoli.isCompact_of_equicontinuous
  · have he : ContinuousMap.toFun '' Targets X n =
        {f : X → ℝ | LipschitzWith n f} ∩ {f | ∀ x, f x ∈ Icc (-(n : ℝ)) n} := by
      ext f
      constructor
      · rintro ⟨g,hg,rfl⟩
        exact hg
      rintro ⟨(ha : LipschitzWith n f),hb⟩
      exact ⟨⟨f,ha.continuous⟩,⟨ha,hb⟩,rfl⟩
    rw [he]
    exact (isCompact_pi_infinite (fun _ => isCompact_Icc)).inter_left
      (isClosed_setOf_lipschitzWith _)
  exact (LipschitzWith.uniformEquicontinuous (fun f : Targets X n => ⇑f.val) n
    (fun f => f.property.1)).equicontinuous

lemma when_target {L : NNReal} {h : C(X, ℝ)} (hh : LipschitzWith L h) :
    ∀ᶠ n : ℕ in atTop, h ∈ Targets X n := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max (L : ℝ) ‖h‖)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hbig := hN.le.trans (Nat.cast_le.mpr hn)
  have hL : L ≤ (n : NNReal) := by
    rw [← NNReal.coe_le_coe,NNReal.coe_natCast]
    exact (le_max_left _ _).trans hbig
  refine ⟨hh.weaken hL,fun x => abs_le.mp ?_⟩
  rw [← Real.norm_eq_abs]
  exact (h.norm_coe_le_norm x).trans ((le_max_right _ _).trans hbig)

/-- A layer blocks all targets in a compact family at arbitrarily small cost. -/
lemma layer (F D : C(X, ℝ)) {T : Set C(X, ℝ)} (ht : IsCompact T)
    {w ε : ℝ} (hw : 0 < w) (hε : 0 < ε) :
    ∃ (S : Set X) (G : C(X, ℝ)), IsClosed S ∧ Clear S ∧
      S ⊆ D ⁻¹' Icc (w/4) w ∧ dist G F ≤ ε ∧ Blocks S G T D 0 w := by
  obtain ⟨R,hr,V,hd,_,hc⟩ := refine_height D (show 0 < w/8 by positivity)
  have dd : Dense {t | CleanAt R t} := hd.mono (fun _ h => hc _ h)
  have hp : 0 < ε/6 := by positivity
  obtain ⟨Z,hzt,hf,hz⟩ := ht.finite_cover_balls hp
  obtain ⟨S,G,cs,fs,hs,dg,bs⟩ := finite_walls F R hp dd ht hf hzt
    (show w/2 < 3*w/4 by linarith)
  have aux (x) : -(w/8) < R x - D x ∧ R x - D x < w/8 := by
    rw [← abs_lt,← Real.dist_eq]
    exact (ContinuousMap.dist_apply_le_dist x).trans_lt hr
  refine ⟨S,G,cs,fs,?_,by linarith,?_⟩
  · intro x hx
    have h : w/2 ≤ R x ∧ R x ≤ 3*w/4 := hs hx
    change w/4 ≤ D x ∧ D x ≤ w
    constructor <;> linarith [aux x]
  intro h hh γ hγ s t hst hin ha hb eq
  obtain ⟨z,hz',hz''⟩ := mem_iUnion₂.mp (hz hh)
  exact bs h (mem_iUnion₂.mpr ⟨z,hz',hh,ball_subset_closedBall hz''⟩)
    γ hγ s t hst hin (by linarith [aux (γ s)]) (by linarith [aux (γ t)]) eq

def width (n : ℕ) : ℝ := (1/8 : ℝ) ^ n

lemma width_pos (n : ℕ) : 0 < width n := by unfold width; positivity

lemma width_shrink {n m : ℕ} (h : n < m) : width m ≤ width n / 8 := by
  have ha : Antitone width := antitone_nat_of_succ_le fun n => by
    have e : width (n+1) = width n / 8 := by unfold width; rw [pow_succ]; ring
    linarith [width_pos n]
  have e : width (n+1) = width n / 8 := by unfold width; rw [pow_succ]; ring
  exact (ha (Nat.succ_le_iff.mpr h)).trans e.le

lemma width_small : Tendsto width atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num)

lemma shell (F D : C(X, ℝ)) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Set X) (G : C(X, ℝ)), IsClosed S ∧ Clear S ∧
      S ⊆ D ⁻¹' Icc (width n / 4) (width n) ∧
      ‖G‖ ≤ ε ∧ (∀ x, D x ≤ width n / 6 ∨ 3 * width n / 2 ≤ D x → G x = 0) ∧
      Blocks S (F+G) (Targets X n) D 0 (width n) := by
  have hw := width_pos n
  obtain ⟨S,H,cs,fs,hs,dh,bh⟩ := layer F D (comp_targets n) hw hε
  let U := {x | D x ≤ width n / 6} ∪ {x | 3 * width n / 2 ≤ D x}
  have cu : IsClosed U := (isClosed_le D.continuous continuous_const).union
    (isClosed_le continuous_const D.continuous)
  have dis : Disjoint S U := by
    intro A ha hb x hx
    have he : width n / 4 ≤ D x ∧ D x ≤ width n := hs (ha hx)
    have hu : D x ≤ width n / 6 ∨ 3 * width n / 2 ≤ D x := hb hx
    rcases hu with h|h <;> linarith
  obtain ⟨J,js,ju,dj⟩ := patch cs cu dis dh ((dist_self F).le.trans hε.le)
  refine ⟨S,J-F,cs,fs,hs,?_,?_,?_⟩
  · rwa [← dist_eq_norm_sub]
  · intro x hx
    exact sub_eq_zero.mpr (ju hx)
  rw [add_sub_cancel]
  exact bh.weaken (Subset.refl _) js (Subset.refl _) le_rfl le_rfl

lemma bound_sum {G : ℕ → C(X, ℝ)} {ε : ℝ}
    (h : ∀ n : ℕ, ‖G n‖ ≤ ε/2 * (1/2 : ℝ)^n) :
    Summable G ∧ ‖∑' n, G n‖ ≤ ε := by
  have hs := summable_geometric_two.mul_left (ε/2)
  have gs := Summable.of_nonneg_of_le (fun n => norm_nonneg (G n)) h hs
  refine ⟨gs.of_norm,(norm_tsum_le_tsum_norm gs).trans ((gs.tsum_le_tsum h hs).trans ?_)⟩
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
  exact le_of_eq (by ring)

/-- The only possible new limit points of the layers already lie in K. -/
lemma closed_shells {K : Set X} (hk : IsClosed K) (hne : K.Nonempty)
    {S : ℕ → Set X} (hc : ∀ n, IsClosed (S n))
    (hs : ∀ n x, x ∈ S n → infDist x K ≤ width n) :
    IsClosed (K ∪ ⋃ i, S i) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have hxK : x ∉ K := fun h => hx (Or.inl h)
  have hxS : ∀ n, x ∉ S n := fun n h => hx (Or.inr (mem_iUnion.mpr ⟨n,h⟩))
  obtain ⟨a,ha,ha'⟩ := exists_between ((hk.notMem_iff_infDist_pos hne).mp hxK)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (width_small.eventually (gt_mem_nhds ha))
  have hf := isClosed_biUnion_finset (s := Finset.range N) (f := S) (fun n _ => hc n)
  have he : x ∈ (⋃ i ∈ Finset.range N, S i)ᶜ := by
    intro h
    obtain ⟨n,_,h'⟩ := mem_iUnion₂.mp h
    exact hxS n h'
  have ho : {z | a < infDist z K} ∈ 𝓝 x :=
    (isOpen_lt continuous_const (continuous_infDist_pt K)).mem_nhds ha'
  filter_upwards [hk.isOpen_compl.mem_nhds hxK,hf.isOpen_compl.mem_nhds he,ho] with y hy hy' hy''
  rintro (h|h)
  · exact hy h
  obtain ⟨n,hn⟩ := mem_iUnion.mp h
  rcases lt_or_ge n N with hn'|hn'
  · exact hy' (mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr hn', hn⟩)
  exact (show a < infDist y K from hy'').not_ge
    ((hs n y hn).trans (show width n < a from hN n hn').le)

/-- Preserve the old values and put barriers all around K. Any embedded
path which starts in K and agrees on the new prescribed set with a
Lipschitz function has to end in K too. -/
def Protect (K S : Set X) (G : C(X, ℝ)) : Prop :=
  ∀ (h : C(X, ℝ)) (L : NNReal), LipschitzWith L h →
    ∀ γ : ℝ → X, Continuous γ → ∀ s t : ℝ, s < t → InjOn γ (Icc s t) →
      γ s ∈ K → (∀ i ∈ Icc s t, γ i ∈ S → G (γ i) = h (γ i)) → γ t ∈ K

lemma enlarge (F : C(X, ℝ)) {K : Set X} (hk : IsClosed K) (fk : Clear K) (hne : K.Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (U : Set X) (J : C(X, ℝ)), IsClosed U ∧ Clear U ∧ K ⊆ U ∧
      dist J F ≤ ε ∧ EqOn J F K ∧ Protect K U J := by
  let D : C(X, ℝ) := ⟨fun x => infDist x K,continuous_infDist_pt K⟩
  choose S G cs fs hs bg hzero bl using
    fun n => shell F D n (show 0 < ε/2 * (1/2:ℝ)^n by positivity)
  obtain ⟨sum,bs⟩ := bound_sum bg
  let U := K ∪ ⋃ i, S i
  let J := F + ∑' n, G n
  have cu : IsClosed U := closed_shells hk hne cs (fun n _ h => (hs n h).2)
  have fu : Clear U := by
    apply (clear_union (fun i => K ∪ S i) (fun i => hk.union (cs i))
      (fun i => fk.join (fs i) hk (cs i))).mono
    rintro x (h|h)
    · exact mem_iUnion.mpr ⟨0,Or.inl h⟩
    obtain ⟨i,h⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨i,Or.inr h⟩
  have heq (n) : EqOn J (F+G n) (S n) := by
    intro x hx
    have hx' : width n / 4 ≤ D x ∧ D x ≤ width n := hs n hx
    change F x + (∑' i, G i) x = F x + G n x
    rw [← ContinuousMap.tsum_apply sum,tsum_eq_single n]
    intro m hm
    apply hzero m x
    rcases hm.lt_or_gt with h|h
    · exact Or.inl (by linarith [width_shrink h,width_pos m])
    exact Or.inr (by linarith [width_shrink h,width_pos n])
  refine ⟨U,J,cu,fu,subset_union_left,?_,?_,?_⟩
  · simpa [J,dist_eq_norm_sub] using bs
  · intro x hx
    have hz (n) : G n x = 0 := hzero n x (Or.inl (by
      change infDist x K ≤ _
      rw [infDist_zero_of_mem hx]
      exact div_nonneg (width_pos n).le (by norm_num)))
    change F x + (∑' i, G i) x = F x
    rw [← ContinuousMap.tsum_apply sum]
    simp [hz]
  intro h L hh γ cγ s t hst hi hsK he
  by_contra htK
  have hp : 0 < D (γ t) := (hk.notMem_iff_infDist_pos hne).mp htK
  obtain ⟨n,hn,hw⟩ := ((when_target hh).and (width_small.eventually (gt_mem_nhds hp))).exists
  apply bl n h hn γ cγ s t hst hi (infDist_zero_of_mem hsK).le
    (show width n < D (γ t) from hw).le
  intro i h' h''
  exact (heq n h'').symm.trans (he i h' (Or.inr (mem_iUnion.mpr ⟨n,h''⟩)))

lemma screens :
    ∃ S : ℕ → Set X, (∀ n, IsClosed (S n)) ∧ (∀ n, Clear (S n)) ∧
      ∀ γ : ℝ → X, Continuous γ → ∀ a b : ℝ, a < b → γ a ≠ γ b →
        ∃ n u, u ∈ Icc a b ∧ γ u ∈ S n := by
  have aux (z : ℕ × ℚ × ℕ) :
      ∃ (f : C(X, ℝ)) (r : ℝ), CleanAt f r ∧
        dist f (test X z.1) < 1/((z.2.2:ℝ)+1) ∧
        dist (z.2.1:ℝ) r < 1/((z.2.2:ℝ)+1) := by
    have he : 0 < 1/((z.2.2:ℝ)+1) := by positivity
    obtain ⟨f,hf,D,hd,_,hc⟩ := refine_height (test X z.1) he
    obtain ⟨r,hr,hr'⟩ := hd.exists_dist_lt (z.2.1:ℝ) he
    exact ⟨f,r,hc r hr,hf,hr'⟩
  choose f r hf df dr using aux
  obtain ⟨e,he⟩ := exists_surjective_nat (ℕ × ℚ × ℕ)
  refine ⟨fun n => {x | f (e n) x = r (e n)}, fun n =>
    isClosed_eq (f (e n)).continuous continuous_const, fun n => hf (e n), ?_⟩
  intro γ hγ a b hab hne
  obtain ⟨i,hi⟩ := separate hne
  obtain ⟨q,ha,hb⟩ := exists_rat_btwn hi
  have hp : 0 < min ((q:ℝ)-test X i (γ a)) (test X i (γ b)-q) / 2 :=
    half_pos (lt_min (sub_pos.mpr ha) (sub_pos.mpr hb))
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hp
  let z := (i,q,m)
  obtain ⟨n,hn⟩ := he z
  have h₀ : dist (q:ℝ) (r z) < 1/((m:ℝ)+1) := dr z
  rw [Real.dist_eq,abs_lt] at h₀
  have h₁ (s) : dist (f z (γ s)) (test X i (γ s)) < 1/((m:ℝ)+1) :=
    (ContinuousMap.dist_apply_le_dist (γ s)).trans_lt (df z)
  have h₂ := h₁ a
  have h₃ := h₁ b
  rw [Real.dist_eq,abs_lt] at h₂ h₃
  have h₄ : r z ∈ Icc (f z (γ a)) (f z (γ b)) := by
    exact ⟨by linarith [min_le_left ((q:ℝ)-test X i (γ a)) (test X i (γ b)-q)],
      by linarith [min_le_right ((q:ℝ)-test X i (γ a)) (test X i (γ b)-q)]⟩
  obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc hab.le ((f z).continuous.comp hγ).continuousOn h₄
  exact ⟨n,u,hu,by change f (e n) (γ u) = r (e n); rw [hn]; exact hu'⟩

structure Stage (X : Type) [MetricSpace X] where
  S : Set X
  c : IsClosed S
  f : Clear S
  ne : S.Nonempty
  val : C(X, ℝ)

lemma step (A : Stage X) (S : Set X) (cs : IsClosed S) (fs : Clear S)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : Stage X, A.S ∪ S ⊆ B.S ∧ EqOn B.val A.val A.S ∧
      dist A.val B.val ≤ δ ∧ Protect A.S B.S B.val := by
  obtain ⟨U,J,cu,fu,au,dj,eq,h⟩ := enlarge A.val A.c A.f A.ne hδ
  let B : Stage X := ⟨U ∪ S,cu.union cs,fu.join fs cu cs,
    A.ne.mono (au.trans subset_union_left),J⟩
  refine ⟨B,union_subset_union au (Subset.refl _),eq,(dist_comm _ _).trans_le dj,?_⟩
  intro f L hf γ hc s t hst hi hk he
  exact h f L hf γ hc s t hst hi hk fun i ht h' => he i ht (Or.inl h')


def Rough (F : C(X, ℝ)) : Prop :=
  ∀ γ : ℝ → X, Continuous γ → ∀ a b : ℝ, a < b → InjOn γ (Icc a b) →
    ∀ L : NNReal, ¬ LipschitzOnWith L F (γ '' Icc a b)

/-- On every nonempty compact metric space there is an arbitrarily small
continuous real function whose restriction to no arc is Lipschitz. -/
lemma rough_function {ε : ℝ} (hε : 0 < ε) : ∃ F : C(X, ℝ), ‖F‖ ≤ ε ∧ Rough F := by
  obtain ⟨S,cs,fs,hit⟩ := screens (X := X)
  choose nextA hn using fun (n : ℕ) (A : Stage X) =>
    step A (S n) (cs n) (fs n) (show 0 < ε / 2 * (1/2:ℝ)^n by positivity)
  let x₀ : X := Classical.arbitrary X
  have fc : Clear ({x₀} : Set X) := by
    intro γ hc a b hab hi h
    have ha : γ a = x₀ := h _ (left_mem_Icc.mpr hab.le)
    have hb : γ b = x₀ := h _ (right_mem_Icc.mpr hab.le)
    exact hab.ne (hi (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) (ha.trans hb.symm))
  let A₀ : Stage X := ⟨{x₀},isClosed_singleton,fc,singleton_nonempty _,0⟩
  let A : ℕ → Stage X := Nat.rec (motive := fun _ => Stage X) A₀ nextA
  let f := fun n => (A n).val
  have inc : Monotone (fun n => (A n).S) := monotone_nat_of_le_succ
    fun n => subset_union_left.trans (hn n (A n)).1
  have he : ∀ n, EqOn (f (n+1)) (f n) (A n).S := fun n => (hn n (A n)).2.1
  have hb : ∀ n, dist (f n) (f (n+1)) ≤ ε/2*(1/2:ℝ)^n := fun n => (hn n (A n)).2.2.1
  obtain ⟨F,hF⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric _ _ (by norm_num) hb)
  have ef (n) : EqOn F (f n) (A n).S := by
    intro x hx
    have ht : Tendsto (fun m => f m x) atTop (𝓝 (F x)) :=
      ((ContinuousMap.evalCLM ℝ x (α := X) (M := ℝ)).continuous.tendsto F).comp hF
    apply tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds
    filter_upwards [eventually_ge_atTop n] with m hm
    change f m x = f n x
    induction m,hm using Nat.le_induction with
    | base => rfl
    | succ m h ih => exact (he m (inc h hx)).trans ih
  refine ⟨F,?_,?_⟩
  · have h := dist_le_of_le_geometric_of_tendsto₀ _ _ (by norm_num) hb hF
    change dist (0 : C(X, ℝ)) F ≤ _ at h
    rw [dist_zero_left] at h
    exact h.trans (le_of_eq (by ring))
  intro γ hγ a b hab hi L hl
  obtain ⟨g,hg,eg⟩ := hl.extend_real
  obtain ⟨c,hac,hcb⟩ := exists_between hab
  have hne : γ a ≠ γ c := fun h =>
    hac.ne (hi (left_mem_Icc.mpr hab.le) ⟨hac.le,hcb.le⟩ h)
  obtain ⟨n,u,hu,hu'⟩ := hit γ hγ a c hac hne
  have hs : γ u ∈ (A (n+1)).S := (hn n (A n)).1 (Or.inr hu')
  have hu' := hu.2.trans_lt hcb
  have pr : Protect (A (n+1)).S (A (n+2)).S (f (n+2)) := (hn (n+1) (A (n+1))).2.2.2
  apply (A (n+1)).f γ hγ u b hu' (hi.mono (Icc_subset_Icc hu.1 le_rfl))
  intro j hj
  rcases hj.1.eq_or_lt with e|e
  · rwa [← e]
  apply pr ⟨g,hg.continuous⟩ L hg γ hγ u j e (hi.mono (Icc_subset_Icc hu.1 hj.2)) hs
  intro i hi' hi''
  exact (ef (n+2) hi'').symm.trans
    (eg (show γ i ∈ γ '' Icc a b from ⟨i,⟨hu.1.trans hi'.1,hi'.2.trans hj.2⟩,rfl⟩))

/-- A divided difference along an arc must vanish on the diagonal
if it bounds the rough increments by Lipschitz increments. -/
lemma on_diagonal {F : C(X, ℝ)} (hf : Rough F) {γ : ℝ → X} (hc : Continuous γ)
    {a b : ℝ} (hi : InjOn γ (Icc a b))
    (D : ℝ × ℝ → ℝ) (hd : Continuous D) {K : ℝ} (hk : 0 ≤ K)
    (h : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b,
      |(F (γ s) - F (γ t)) * D (s,t)| ≤ K * dist (γ s) (γ t)) :
    ∀ s ∈ Ioo a b, D (s,s) = 0 := by
  intro s hs
  by_contra he
  obtain ⟨c,hc₀,hc'⟩ := exists_between (abs_pos.mpr he)
  obtain ⟨U,hU,V,hV,hh⟩ := mem_nhds_prod_iff.mp
    ((isOpen_lt continuous_const hd.abs).mem_nhds hc')
  obtain ⟨l,r,⟨hl,hr⟩,hn⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (inter_mem hU hV) (Ioo_mem_nhds hs.1 hs.2))
  obtain ⟨u,hlu,hus⟩ := exists_between hl
  have hsub : Icc u s ⊆ (U ∩ V) ∩ Ioo a b := (Icc_subset_Ioo hlu hr).trans hn
  apply hf γ hc u s hus (hi.mono (hsub.trans (inter_subset_right.trans
    Ioo_subset_Icc_self))) ⟨K/c,div_nonneg hk hc₀.le⟩
  apply LipschitzOnWith.of_dist_le_mul
  rintro _ ⟨i,h₁,rfl⟩ _ ⟨j,h₂,rfl⟩
  have hcD : c < |D (i,j)| := hh ⟨(hsub h₁).1.1,(hsub h₂).1.2⟩
  have hp := h i (hsub h₁).2 j (hsub h₂).2
  rw [abs_mul] at hp
  change dist (F (γ i)) (F (γ j)) ≤ K/c * _
  rw [Real.dist_eq,div_mul_eq_mul_div,le_div_iff₀ hc₀]
  exact (mul_le_mul_of_nonneg_left hcD.le (abs_nonneg _)).trans hp

def divided (A B C x y : ℝ) :=
  A * (x+y) + B * (x^2+x*y+y^2) + C * (x^3+x^2*y+x*y^2+y^3)

lemma descend {F : C(X, ℝ)} (hf : Rough F) (hsmall : ∀ x, |F x| ≤ 1)
    {γ : ℝ → X} (hc : Continuous γ) {a b : ℝ} (hi : InjOn γ (Icc a b))
    {K : ℝ} (hk : 0 ≤ K) (u v : X → ℝ) (cu : Continuous u)
    (hu : ∀ x y, |u x - u y| ≤ K * dist x y)
    (hv : ∀ x y, |v x - v y| ≤ K * dist x y) (A B C : ℝ)
    (eq : ∀ s ∈ Ioo a b, v (γ s) + u (γ s) * F (γ s) +
      A * F (γ s)^2 + B * F (γ s)^3 + C * F (γ s)^4 = 0) :
    ∀ s ∈ Ioo a b, u (γ s) + 2*A*F (γ s) + 3*B*F (γ s)^2 + 4*C*F (γ s)^3 = 0 := by
  let D := fun st : ℝ × ℝ => u (γ st.1) + divided A B C (F (γ st.1)) (F (γ st.2))
  have cd : Continuous D := by unfold D divided; fun_prop
  have bound (s) (hs : s ∈ Ioo a b) (t) (ht : t ∈ Ioo a b) :
      |(F (γ s) - F (γ t)) * D (s,t)| ≤ (2*K) * dist (γ s) (γ t) := by
    have e : (F (γ s) - F (γ t)) * D (s,t) =
        -((v (γ s) - v (γ t)) + (u (γ s) - u (γ t))*F (γ t)) := by
      simp only [D, divided]
      linear_combination eq s hs - eq t ht
    rw [e,abs_neg]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    have hl := mul_le_of_le_one_right (abs_nonneg (u (γ s)-u (γ t))) (hsmall (γ t))
    linarith [hu (γ s) (γ t),hv (γ s) (γ t)]
  intro s hs
  have h := on_diagonal hf hc hi D cd (by positivity) bound s hs
  simp only [D,divided] at h
  linear_combination h

lemma no_relation {F : C(X, ℝ)} (hf : Rough F) (hsmall : ∀ x, |F x| ≤ 1)
    {γ : ℝ → X} (hc : Continuous γ) {a b : ℝ} (hab : a < b) (hi : InjOn γ (Icc a b))
    {K : ℝ} (hk : 0 ≤ K) (u : X → ℝ) (cu : Continuous u)
    (hu : ∀ x y, |u x - u y| ≤ K * dist x y) (A B C k : ℝ)
    (eq : ∀ s ∈ Ioo a b, (1+F (γ s))*u (γ s) +
      A * F (γ s)^2 + B * F (γ s)^3 + C * F (γ s)^4 = k) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  have constant (d : ℝ) (x y : X) : |d-d| ≤ K * dist x y := by
    simpa using mul_nonneg hk (dist_nonneg (x := x) (y := y))
  have d₁ := descend hf hsmall hc hi hk u (fun x => u x - k) cu hu
    (fun x y => by simpa using hu x y) A B C
    (fun s hs => by linear_combination eq s hs)
  have d₂ := descend hf hsmall hc hi hk (fun _ => 2*A) u continuous_const (constant _) hu
    (3*B) (4*C) 0 (fun s hs => by linear_combination d₁ s hs)
  have d₃ := descend hf hsmall hc hi hk (fun _ => 6*B) (fun _ => 2*A)
    continuous_const (constant _) (constant _) (12*C) 0 0
    (fun s hs => by linear_combination d₂ s hs)
  have d₄ := descend hf hsmall hc hi hk (fun _ => 24*C) (fun _ => 6*B)
    continuous_const (constant _) (constant _) 0 0 0
    (fun s hs => by linear_combination d₃ s hs)
  obtain ⟨s,hs⟩ := nonempty_Ioo.mpr hab
  have hc' : C = 0 := by linear_combination (1/24) * d₄ s hs
  subst C
  have hb' : B = 0 := by linear_combination (1/6) * d₃ s hs
  subst B
  exact ⟨by linear_combination (1/2) * d₂ s hs, rfl,rfl⟩

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev Sphere := ↥(sphere (0 : E) 1)

def axis (i : Fin 3) : E := EuclideanSpace.single i 1

def shift (t : ℝ) : E := t^2 • axis 0 + t^3 • axis 1 + t^4 • axis 2

lemma shift_near {t u : ℝ} (ht : |t| ≤ 1/100) (hu : |u| ≤ 1/100) :
    ‖shift t - shift u‖ ≤ |t-u| / 2 := by
  have aux (i : Fin 3) (n : ℕ) :
      ‖(t^n-u^n) • axis i‖ ≤ |t-u| * n * (1/100:ℝ)^(n-1) := by
    have ha : ‖axis i‖ = 1 := by simp [axis]
    rw [norm_smul,ha,mul_one,Real.norm_eq_abs]
    apply (abs_pow_sub_pow_le t u n).trans
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ((abs_nonneg t).trans (le_max_left _ _)) (max_le ht hu) _) (by positivity)
  have e : shift t - shift u = (t^2-u^2) • axis 0 +
      (t^3-u^3) • axis 1 + (t^4-u^4) • axis 2 := by
    simp only [shift,sub_smul]; abel
  rw [e]
  apply (norm_add_le _ _).trans
  apply (add_le_add ((norm_add_le _ _).trans
    (add_le_add (aux 0 2) (aux 1 3))) (aux 2 4)).trans
  norm_num
  linarith [abs_nonneg (t-u)]

def bend (F : C(Sphere, ℝ)) (x : Sphere) : E := (1+F x) • x.val + shift (F x)

lemma embed {F : C(Sphere, ℝ)} (hs : ∀ x, |F x| ≤ 1/100) :
    Topology.IsEmbedding (bend F) := by
  have h : Continuous (bend F) := by unfold bend shift; fun_prop
  refine (h.isClosedEmbedding ?_).isEmbedding
  intro x y he
  have hx : ‖x.val‖ = 1 := by simpa [Metric.mem_sphere] using x.property
  have hy : ‖y.val‖ = 1 := by simpa [Metric.mem_sphere] using y.property
  have px : 0 < 1 + F x := by linarith [(abs_le.mp (hs x)).1]
  have py : 0 < 1 + F y := by linarith [(abs_le.mp (hs y)).1]
  have aux : (1+F x) • x.val - (1+F y) • y.val = shift (F y) - shift (F x) := by
    unfold bend at he
    rw [sub_eq_sub_iff_add_eq_add]
    exact he.trans (add_comm _ _)
  have hle := abs_norm_sub_norm_le ((1+F x) • x.val) ((1+F y) • y.val)
  rw [aux,norm_smul_of_nonneg px.le,norm_smul_of_nonneg py.le,hx,hy,mul_one,mul_one,
    add_sub_add_left_eq_sub] at hle
  have hle' := hle.trans (shift_near (hs y) (hs x))
  rw [abs_sub_comm] at hle'
  have et : F y = F x := sub_eq_zero.mp (abs_eq_zero.mp
    (le_antisymm (by linarith [abs_nonneg (F y - F x)]) (abs_nonneg _)))
  unfold bend at he
  rw [et] at he
  exact Subtype.ext (smul_right_injective _ px.ne' (add_right_cancel he))

lemma contradiction_arc {F : C(Sphere, ℝ)} (hF : Rough F) (hs : ∀ x, |F x| ≤ 1/100)
    {γ : unitInterval → E} (hg : Topology.IsEmbedding γ) (hr : range γ ⊆ range (bend F))
    {v : E} {k : ℝ} (hv : v ≠ 0) (he : ∀ t, inner ℝ v (γ t) = k) : False := by
  letI : Nonempty Sphere := ⟨⟨axis 0, by simp [axis,Metric.mem_sphere]⟩⟩
  choose lift hl using fun t => (show ∃ x, bend F x = γ t from hr ⟨t,rfl⟩)
  have cl : Continuous lift := (embed hs).continuous_iff.mpr (by
    rw [show bend F ∘ lift = γ from funext hl]; exact hg.continuous)
  let p := projIcc (0:ℝ) 1 zero_le_one
  let g := lift ∘ p
  have cg : Continuous g := cl.comp continuous_projIcc
  have ig : InjOn g (Icc 0 1) := by
    intro a ha b hb hab
    have hl' : γ (p a) = γ (p b) := (hl _).symm.trans
      ((congrArg (bend F) hab).trans (hl _))
    have h := hg.injective hl'
    unfold p at h
    rw [projIcc_of_mem _ ha,projIcc_of_mem _ hb] at h
    exact congrArg Subtype.val h
  let u := fun x : Sphere => inner ℝ v x.val
  have cu : Continuous u := by unfold u; fun_prop
  have hu (x y) : |u x - u y| ≤ ‖v‖ * dist x y := by
    unfold u
    rw [← inner_sub_right,Subtype.dist_eq,dist_eq_norm_sub]
    exact abs_real_inner_le_norm _ _
  have eq (s) (_ : s ∈ Ioo (0:ℝ) 1) :
      (1+F (g s))*u (g s) + v 0*F (g s)^2 + v 1*F (g s)^3 + v 2*F (g s)^4 = k := by
    have h : inner ℝ v (bend F (g s)) = k := by
      unfold g
      rw [Function.comp_apply,hl,he]
    simp [bend,shift,axis,inner_add_right,real_inner_smul_right,
      EuclideanSpace.inner_single_right] at h
    unfold u
    linear_combination h
  obtain ⟨e₀,e₁,e₂⟩ := no_relation hF (fun x => (hs x).trans (by norm_num))
    cg zero_lt_one ig (norm_nonneg _) u cu hu (v 0) (v 1) (v 2) k eq
  apply hv
  ext i
  fin_cases i
  · exact e₀
  · exact e₁
  exact e₂

lemma answer : ∃ f : Sphere → E, Topology.IsEmbedding f ∧
    ∀ γ : unitInterval → E, Topology.IsEmbedding γ → range γ ⊆ range f →
      ∀ v : E, ∀ k : ℝ, v ≠ 0 → (∀ t, inner ℝ v (γ t) = k) → False := by
  letI : Nonempty Sphere := ⟨⟨axis 0, by simp [axis,Metric.mem_sphere]⟩⟩
  obtain ⟨F,hf,h⟩ := rough_function (X := Sphere) (by norm_num : (0:ℝ) < 1/100)
  have hs (x) : |F x| ≤ 1/100 := by
    rw [← Real.norm_eq_abs]
    exact (F.norm_coe_le_norm x).trans hf
  exact ⟨bend F,embed hs, fun _ hg hr _ _ hv he => contradiction_arc h hs hg hr hv he⟩

end BentSphere

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_322332.main) := by
  intro h
  obtain ⟨f,hf,hn⟩ := BentSphere.answer
  obtain ⟨γ,hg,hr,v,k,hv,he⟩ := h f hf
  exact hn γ hg hr v k hv he
