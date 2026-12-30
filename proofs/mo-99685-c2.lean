import OMAStatements.S_mo_99685_c2
open Set Filter Topology TopologicalSpace
open scoped BoundedContinuousFunction
namespace OMA.P_mo_99685_c2

section gen
variable {W : Type} [LinearOrder W] [WellFoundedLT W] [OrderTop W] [TopologicalSpace W]
  [OrderTopology W]

/-- the dense zero-dimensional part -/
abbrev M (S : W → Set ℝ) : Type := {p : W × ℝ // p.1 < ⊤ ∧ p.2 ∈ S p.1}
/-- the space with the line added -/
abbrev Y (S : W → Set ℝ) : Type := {p : W × ℝ // p.1 < ⊤ → p.2 ∈ S p.1}

/-- inclusion -/
def inc (S : W → Set ℝ) (p : M S) : Y S := ⟨p.1, fun _ => p.2.2⟩

theorem inc_inducing (S : W → Set ℝ) : IsInducing (inc S) := by
  have h1 : IsInducing (Subtype.val : Y S → W × ℝ) := IsInducing.subtypeVal
  have h2 : IsInducing ((Subtype.val : Y S → W × ℝ) ∘ inc S) :=
    (IsInducing.subtypeVal : IsInducing (Subtype.val : M S → W × ℝ))
  exact (h1.of_comp_iff).1 h2

variable (S : W → Set ℝ)
  (hB : ∀ s : Set W, s.Countable → (∀ a ∈ s, a < ⊤) → ∃ b < ⊤, ∀ a ∈ s, a < b)
  (hmono : ∀ a b, a ≤ b → S a ⊆ S b)
  (hd : ∀ a < ⊤, Dense (S a)ᶜ)
  (hx : ∀ x, ∃ a < ⊤, x ∈ S a)

include hB in
theorem exists_between_top (a : W) (ha : a < ⊤) : ∃ b < ⊤, a < b := by
  obtain ⟨b, hb, h⟩ := hB {a} (countable_singleton a) (by simpa using ha)
  exact ⟨b, hb, h a rfl⟩

include hB hmono hx in
theorem inc_dense : DenseRange (inc S) := by
  rintro ⟨⟨w, x⟩, hw⟩
  rcases lt_or_eq_of_le (le_top : w ≤ ⊤) with h | h
  · exact subset_closure ⟨⟨(w, x), h, hw h⟩, rfl⟩
  · subst h
    rw [mem_closure_iff_nhds]
    intro t ht
    rw [nhds_subtype_eq_comap, mem_comap] at ht
    obtain ⟨u, hu, hut⟩ := ht
    obtain ⟨a0, ha0, hxa⟩ := hx x
    have h1 : Tendsto (fun w : W => (w, x)) (𝓝 ⊤) (𝓝 (⊤, x)) := by
      have : Continuous (fun w : W => (w, x)) := by fun_prop
      exact this.tendsto ⊤
    have h2 := h1 hu
    obtain ⟨l, hl, hl2⟩ := (mem_nhdsLE_iff_exists_Ioc_subset' ha0).1
      (mem_nhdsWithin_of_mem_nhds h2)
    obtain ⟨b, hb, hab⟩ := exists_between_top hB (max a0 l) (max_lt ha0 hl)
    have hbS : x ∈ S b := hmono _ _ (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hab)) hxa
    exact ⟨inc S ⟨(b, x), hb, hbS⟩,
      hut (hl2 ⟨lt_of_le_of_lt (le_max_right _ _) hab, le_top⟩), ⟨_, rfl⟩⟩

include hB hmono hx in
theorem key (f : M S → ℝ) (hf : Continuous f) (x ε : ℝ) (hε : 0 < ε) :
    ∃ a < (⊤ : W), ∃ δ > 0, ∀ p q : M S, a < p.1.1 → a < q.1.1 → |p.1.2 - x| < δ →
      |q.1.2 - x| < δ → |f p - f q| < ε := by
  by_contra hcon
  push Not at hcon
  have hc : ∀ (a : {a : W // a < ⊤}) (n : ℕ), ∃ p q : M S, a.1 < p.1.1 ∧ a.1 < q.1.1 ∧
      |p.1.2 - x| < 1 / ((n : ℝ) + 1) ∧ |q.1.2 - x| < 1 / ((n : ℝ) + 1) ∧ ε ≤ |f p - f q| := by
    intro a n
    obtain ⟨p, q, h⟩ := hcon a.1 a.2 (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨p, q, h⟩
  choose P Q h1 h2 h3 h4 h5 using hc
  obtain ⟨b0, hb0, hxb⟩ := hx x
  let next : ℕ → {a : W // a < ⊤} → {a : W // a < ⊤} := fun n a =>
    ⟨max (P a n).1.1 (Q a n).1.1, max_lt (P a n).2.1 (Q a n).2.1⟩
  let A : ℕ → {a : W // a < ⊤} := fun n => Nat.rec ⟨b0, hb0⟩ next n
  have hA : ∀ n, (A (n+1)).1 = max (P (A n) n).1.1 (Q (A n) n).1.1 := fun n => rfl
  have hAm : StrictMono (fun n => (A n).1) := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [hA]
    exact lt_of_lt_of_le (h1 _ _) (le_max_left _ _)
  obtain ⟨c, hc, hc2⟩ := hB (range fun n => (A n).1) (countable_range _)
    (by rintro _ ⟨n, rfl⟩; exact (A n).2)
  have hne : (upperBounds (range fun n => (A n).1)).Nonempty := ⟨c, fun a ha => (hc2 a ha).le⟩
  let l := WellFounded.min (wellFounded_lt (α := W)) _ hne
  have hl : IsLUB (range fun n => (A n).1) l :=
    ⟨WellFounded.min_mem _ _ hne, fun b hb => not_lt.1 (WellFounded.not_lt_min _ _ hb)⟩
  have hltop : l < ⊤ := lt_of_le_of_lt (hl.2 fun a ha => (hc2 a ha).le) hc
  have hAt : Tendsto (fun n => (A n).1) atTop (𝓝 l) := tendsto_atTop_isLUB hAm.monotone hl
  have hAt' : Tendsto (fun n => (A (n+1)).1) atTop (𝓝 l) := hAt.comp (tendsto_add_atTop_nat 1)
  have hxl : x ∈ S l := hmono _ _ (hl.1 ⟨0, rfl⟩) hxb
  have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have conv : ∀ R : ℕ → M S, (∀ n, (A n).1 < (R n).1.1) → (∀ n, (R n).1.1 ≤ (A (n+1)).1) →
      (∀ n, |(R n).1.2 - x| < 1 / ((n : ℝ) + 1)) →
      Tendsto (fun n => f (R n)) atTop (𝓝 (f ⟨(l, x), hltop, hxl⟩)) := by
    intro R r1 r2 r3
    refine (hf.tendsto _).comp ?_
    rw [tendsto_subtype_rng]
    have t1 : Tendsto (fun n => (R n).1.1) atTop (𝓝 l) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hAt hAt' (fun n => (r1 n).le) r2
    have t2 : Tendsto (fun n => (R n).1.2) atTop (𝓝 x) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ => dist_nonneg) (fun n => (r3 n).le) hinv
    exact t1.prodMk_nhds t2
  have c1 := conv (fun n => P (A n) n) (fun n => h1 _ _)
    (fun n => by rw [hA]; exact le_max_left _ _) (fun n => h3 _ _)
  have c2 := conv (fun n => Q (A n) n) (fun n => h2 _ _)
    (fun n => by rw [hA]; exact le_max_right _ _) (fun n => h4 _ _)
  have c3 := (c1.sub c2).abs
  have c4 := ge_of_tendsto' c3 (fun n => h5 (A n) n)
  simp at c4
  linarith

include hB hmono hx in
theorem ext_exists (f : M S → ℝ) (hf : Continuous f) :
    ∃ F : Y S → ℝ, Continuous F ∧ ∀ m, F (inc S m) = f m := by
  have di : IsDenseInducing (inc S) := ⟨inc_inducing S, inc_dense S hB hmono hx⟩
  refine ⟨di.extend f, ?_, fun m => di.extend_eq hf m⟩
  apply di.continuous_extend_of_cauchy
  rintro ⟨⟨w, x⟩, hw⟩
  rcases lt_or_eq_of_le (le_top : w ≤ ⊤) with h | h
  · have e : (⟨(w, x), hw⟩ : Y S) = inc S ⟨(w, x), h, hw h⟩ := rfl
    rw [e, ← (inc_inducing S).nhds_eq_comap]
    exact (hf.tendsto _).cauchy_map
  · subst h
    have := di.comap_nhds_neBot ⟨(⊤, x), hw⟩
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨a, ha, δ, hδ, H⟩ := key S hB hmono hx f hf x ε hε
    refine ⟨f '' {p | a < p.1.1 ∧ |p.1.2 - x| < δ}, image_mem_map ?_, ?_⟩
    · refine ⟨{p | a < p.1.1 ∧ |p.1.2 - x| < δ}, ?_, fun p hp => hp⟩
      apply IsOpen.mem_nhds
      · apply IsOpen.inter
        · exact isOpen_lt continuous_const (by fun_prop : Continuous fun p : Y S => p.1.1)
        · exact isOpen_lt (by fun_prop : Continuous fun p : Y S => |p.1.2 - x|) continuous_const
      · exact ⟨ha, by simpa using hδ⟩
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
      exact H p q hp.1 hq.1 hp.2 hq.2

include hmono hd in
theorem M_zero : IsTopologicalBasis {s : Set (M S) | IsClopen s} := by
  apply isTopologicalBasis_of_isOpen_of_nhds (fun s hs => hs.2)
  rintro ⟨⟨w, x⟩, hw, hxw⟩ u hxu hu
  have hn := hu.mem_nhds hxu
  rw [nhds_subtype_eq_comap, mem_comap] at hn
  obtain ⟨v, hv, hvu⟩ := hn
  obtain ⟨v1, h1, v2, h2, hv12⟩ := mem_nhds_prod_iff.1 hv
  -- a clopen piece below w
  have hsucc : ∀ w : W, w < ⊤ → IsOpen (Iic w) := by
    intro w hw
    obtain ⟨b, hb⟩ : ∃ b, Iic w = Iio b := by
      have hne : (Ioi w).Nonempty := ⟨⊤, hw⟩
      refine ⟨WellFounded.min (wellFounded_lt (α := W)) _ hne, ?_⟩
      ext z
      constructor
      · intro hz
        exact lt_of_le_of_lt hz (WellFounded.min_mem (wellFounded_lt (α := W)) _ hne)
      · intro hz
        by_contra hz2
        exact WellFounded.not_lt_min (wellFounded_lt (α := W)) (s := Ioi w) (not_le.1 hz2) hz
    rw [hb]; exact isOpen_Iio
  obtain ⟨I, hI, hwI, hIv, hIw⟩ : ∃ I : Set W, IsClopen I ∧ w ∈ I ∧ I ⊆ v1 ∧ I ⊆ Iic w := by
    by_cases hmin : ∃ l, l < w
    · obtain ⟨l, hl, hl2⟩ := (mem_nhdsLE_iff_exists_Ioc_subset' hmin.choose_spec).1
        (mem_nhdsWithin_of_mem_nhds h1)
      refine ⟨Ioc l w, ⟨?_, ?_⟩, ⟨hl, le_rfl⟩, hl2, fun z hz => hz.2⟩
      · have e : Ioc l w = (Iic l)ᶜ ∩ Iic w := by ext z; simp
        rw [e]
        exact (hsucc l (lt_trans hl hw)).isClosed_compl.inter isClosed_Iic
      · exact isOpen_Ioi.inter (hsucc w hw)
    · push Not at hmin
      refine ⟨Iic w, ⟨isClosed_Iic, hsucc w hw⟩, le_rfl, ?_, subset_rfl⟩
      intro z hz
      rw [le_antisymm hz (hmin z)]
      exact mem_of_mem_nhds h1
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 h2
  obtain ⟨a, haS, ha⟩ := (hd w hw).exists_between (show x - ε < x by linarith)
  obtain ⟨b, hbS, hb'⟩ := (hd w hw).exists_between (show x < x + ε by linarith)
  refine ⟨{p | p.1.1 ∈ I ∧ p.1.2 ∈ Ioo a b}, ⟨?_, ?_⟩, ⟨hwI, ha.2, hb'.1⟩, ?_⟩
  · have : {p : M S | p.1.1 ∈ I ∧ p.1.2 ∈ Ioo a b} = {p : M S | p.1.1 ∈ I ∧ p.1.2 ∈ Icc a b} := by
      ext p
      constructor
      · exact fun h => ⟨h.1, h.2.1.le, h.2.2.le⟩
      · rintro ⟨h, h3, h4⟩
        have hp : p.1.2 ∈ S w := hmono _ _ (hIw h) p.2.2
        refine ⟨h, lt_of_le_of_ne h3 ?_, lt_of_le_of_ne h4 ?_⟩
        · intro e; exact haS (e ▸ hp)
        · intro e; exact hbS (e ▸ hp)
    rw [this]
    exact (hI.1.preimage (by fun_prop : Continuous fun p : M S => p.1.1)).inter
      (isClosed_Icc.preimage (by fun_prop : Continuous fun p : M S => p.1.2))
  · exact (hI.2.preimage (by fun_prop : Continuous fun p : M S => p.1.1)).inter
      (isOpen_Ioo.preimage (by fun_prop : Continuous fun p : M S => p.1.2))
  · rintro p ⟨h, h3⟩
    apply hvu
    apply hv12
    refine ⟨hIv h, hb ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [h3.1, h3.2, ha.1, hb'.2]

theorem Y_not_zero : ¬ IsTopologicalBasis {s : Set (Y S) | IsClopen s} := by
  intro h
  let j : ℝ → Y S := fun z => ⟨(⊤, z), fun h => absurd h (lt_irrefl _)⟩
  have hj : Continuous j := by fun_prop
  have ho : IsOpen {p : Y S | p.1.2 < 1} := isOpen_lt (by fun_prop) continuous_const
  obtain ⟨s, hs, h0, hsu⟩ := h.exists_subset_of_mem_open
    (show j 0 ∈ {p : Y S | p.1.2 < 1} from (by norm_num : (0:ℝ) < 1)) ho
  have hc : IsClopen (j ⁻¹' s) := IsClopen.preimage hs hj
  rcases isClopen_iff.1 hc with h | h
  · have : (0:ℝ) ∈ j ⁻¹' s := h0
    rw [h] at this; exact this
  · have : (1:ℝ) ∈ j ⁻¹' s := by rw [h]; trivial
    have h2 : (1:ℝ) < 1 := hsu this
    exact lt_irrefl _ h2

include hB hmono hx in
theorem iso1 : Nonempty (C(M S, ℝ) ≃+* C(Y S, ℝ)) := by
  have hi : Continuous (inc S) := (inc_inducing S).continuous
  have hdn := inc_dense S hB hmono hx
  let r : C(Y S, ℝ) →+* C(M S, ℝ) :=
    { toFun := fun f => f.comp ⟨inc S, hi⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine ⟨(RingEquiv.ofBijective r ⟨?_, ?_⟩).symm⟩
  · intro f g hfg
    apply ContinuousMap.coe_injective
    apply hdn.equalizer f.continuous g.continuous
    funext m
    exact DFunLike.congr_fun hfg m
  · intro f
    obtain ⟨F, hF, h⟩ := ext_exists S hB hmono hx f f.continuous
    exact ⟨⟨F, hF⟩, ContinuousMap.ext h⟩

include hB hmono hx in
theorem iso2 : Nonempty ((M S →ᵇ ℝ) ≃+* (Y S →ᵇ ℝ)) := by
  have hi : Continuous (inc S) := (inc_inducing S).continuous
  have hdn := inc_dense S hB hmono hx
  let r : (Y S →ᵇ ℝ) →+* (M S →ᵇ ℝ) :=
    { toFun := fun f => f.compContinuous ⟨inc S, hi⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine ⟨(RingEquiv.ofBijective r ⟨?_, ?_⟩).symm⟩
  · intro f g hfg
    apply DFunLike.coe_injective
    apply hdn.equalizer f.continuous g.continuous
    funext m
    exact DFunLike.congr_fun hfg m
  · intro f
    obtain ⟨F, hF, h⟩ := ext_exists S hB hmono hx f f.continuous
    refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup F hF ‖f‖ ?_,
      BoundedContinuousFunction.ext h⟩
    intro y
    refine hdn.induction_on y (isClosed_le (by fun_prop) continuous_const) ?_
    intro m
    rw [h]
    exact f.norm_coe_le_norm m

end gen


/-- the first uncountable well-order -/
abbrev A : Type := (Cardinal.aleph 1).ord.ToType

/-- `ℝ/ℚ` -/
abbrev Q : Type := ℝ ⧸ (Rat.castHom ℝ).toAddMonoidHom.range

theorem exists_g : ∃ g : A → Q, Function.Injective g := by
  have h : Cardinal.mk A ≤ Cardinal.mk Q := by
    rw [Cardinal.mk_ord_toType, Cardinal.aleph_one_le_iff]
    by_contra hc
    rw [not_lt, Cardinal.mk_le_aleph0_iff] at hc
    have e := (AddSubgroup.addGroupEquivQuotientProdAddSubgroup (s := (Rat.castHom ℝ).toAddMonoidHom.range))
    have h2 : Countable (Rat.castHom ℝ).toAddMonoidHom.range :=
      (countable_range (Rat.castHom ℝ).toAddMonoidHom).to_subtype
    have h3 : Countable (Q × (Rat.castHom ℝ).toAddMonoidHom.range) := inferInstance
    have h4 : Countable ℝ := e.injective.countable
    exact not_countable h4
  obtain ⟨g⟩ := h
  exact ⟨g, g.injective⟩

theorem A_bdd (s : Set A) (hs : s.Countable) : ∃ b, ∀ a ∈ s, a < b := by
  by_contra hc
  push Not at hc
  have h1 : (univ : Set A) = ⋃ a ∈ s, Iic a := by
    symm; rw [eq_univ_iff_forall]
    intro b
    obtain ⟨a, ha, h⟩ := hc b
    exact mem_biUnion ha h
  have h2 : (univ : Set A).Countable := by
    rw [h1]
    refine hs.biUnion fun a _ => ?_
    have : (Iio a).Countable :=
      (Cardinal.countable_iff_lt_aleph_one _).2 (Cardinal.mk_Iio_toType_ord_lt a)
    rw [← Iio_insert]
    exact this.insert a
  rw [Cardinal.countable_iff_lt_aleph_one, Cardinal.mk_univ, Cardinal.mk_ord_toType] at h2
  exact lt_irrefl _ h2

theorem coset_dense (q : Q) : Dense {x : ℝ | (x : Q) = q} := by
  obtain ⟨x0, rfl⟩ := QuotientAddGroup.mk_surjective q
  apply dense_of_exists_between
  intro a b hab
  obtain ⟨r, h1, h2⟩ := exists_rat_btwn (show a - x0 < b - x0 by linarith)
  refine ⟨x0 + r, ?_, by linarith, by linarith⟩
  change ((x0 + r : ℝ) : Q) = ((x0 : ℝ) : Q)
  symm
  rw [QuotientAddGroup.eq]
  exact ⟨r, by simp⟩

/-- the sets of allowed second coordinates -/
def S (g : A → Q) (w : WithTop A) : Set ℝ := {x | ∀ b : A, w ≤ b → (x : Q) ≠ g b}

theorem S_mono (g : A → Q) (a b : WithTop A) (h : a ≤ b) : S g a ⊆ S g b :=
  fun _ hx c hc => hx c (h.trans hc)

theorem S_dense (g : A → Q) (a : WithTop A) (h : a < ⊤) : Dense (S g a)ᶜ := by
  obtain ⟨c, rfl⟩ := WithTop.ne_top_iff_exists.1 h.ne
  refine (coset_dense (g c)).mono ?_
  intro x hx hxS
  exact hxS c le_rfl hx

theorem S_ex (g : A → Q) (hg : Function.Injective g) (x : ℝ) : ∃ a < (⊤ : WithTop A), x ∈ S g a := by
  by_cases h : ∃ c, (x : Q) = g c
  · obtain ⟨c, hc⟩ := h
    obtain ⟨b, hb⟩ := A_bdd {c} (countable_singleton c)
    refine ⟨b, WithTop.coe_lt_top b, fun d hd he => ?_⟩
    have : c = d := hg (hc.symm.trans he)
    subst this
    exact absurd (hb c rfl) (not_lt.2 (WithTop.coe_le_coe.1 hd))
  · push Not at h
    obtain ⟨b, hb⟩ := A_bdd ∅ countable_empty
    exact ⟨b, WithTop.coe_lt_top b, fun d _ => h d⟩

theorem W_bdd (s : Set (WithTop A)) (hs : s.Countable) (h : ∀ a ∈ s, a < ⊤) :
    ∃ b < ⊤, ∀ a ∈ s, a < b := by
  obtain ⟨b, hb⟩ := A_bdd ((fun a : A => (a : WithTop A)) ⁻¹' s)
    (hs.preimage WithTop.coe_injective)
  refine ⟨b, WithTop.coe_lt_top b, fun a ha => ?_⟩
  obtain ⟨c, rfl⟩ := WithTop.ne_top_iff_exists.1 (h a ha).ne
  exact WithTop.coe_lt_coe.2 (hb c ha)

end OMA.P_mo_99685_c2

open OMA.P_mo_99685_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_99685_c2.main := by
  obtain ⟨g, hg⟩ := exists_g
  let _ : TopologicalSpace (WithTop A) := Preorder.topology _
  have _ : OrderTopology (WithTop A) := ⟨rfl⟩
  have hM := M_zero (S g) (S_mono g) (S_dense g)
  have hY := Y_not_zero (S g)
  constructor
  · intro h
    exact hY (h (M (S g)) (Y (S g)) hM (iso1 (S g) W_bdd (S_mono g) (S_ex g hg)))
  · intro h
    exact hY (h (M (S g)) (Y (S g)) hM (iso2 (S g) W_bdd (S_mono g) (S_ex g hg)))
