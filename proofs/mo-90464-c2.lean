import OMAStatements.S_mo_90464_c2

namespace OMA.P_mo_90464_c2
open MeasureTheory OMA.S_mo_90464_c2
open scoped unitInterval

noncomputable abbrev mu : Measure (I × I) := volume

def win (a : I × I → I) (b : I → Bool) : Set (I × I) :=
  {p | if b (a p) = true then a p = max p.1 p.2 else a p = min p.1 p.2}

lemma payoffB_eq (a b) : payoffB a b = mu.real (win a b) := rfl

lemma ms_win {a b} (ha : Measurable a) (hb : Measurable b) : MeasurableSet (win a b) := by
  have h1 : MeasurableSet {p : I × I | b (a p) = true} := (hb.comp ha) (measurableSet_singleton true)
  have : win a b = ({p | b (a p) = true} ∩ {p | a p = max p.1 p.2}) ∪
        ({p | b (a p) = true}ᶜ ∩ {p | a p = min p.1 p.2}) := by
    ext p; by_cases hh : b (a p) = true <;> simp [win, hh]
  rw [this]
  exact (h1.inter (measurableSet_eq_fun ha (by fun_prop))).union
      (h1.compl.inter (measurableSet_eq_fun ha (by fun_prop)))

lemma diag_ne : ∀ᵐ p : I × I, p.1 ≠ p.2 := by
  have h : MeasurableSet {p : I × I | p.1 = p.2} := measurableSet_eq_fun (by fun_prop) (by fun_prop)
  change mu {p | ¬ (p.1 ≠ p.2)} = 0
  simp only [ne_eq, not_not]
  rw [show mu = (volume : Measure I).prod volume from rfl, Measure.measure_prod_null h]
  refine Filter.Eventually.of_forall fun x => ?_
  have : Prod.mk x ⁻¹' {p : I × I | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
  simp [this]

lemma mp2 : MeasurePreserving (fun p : I × I => (p.1, σ p.2)) mu mu :=
  (MeasurePreserving.id volume).prod unitInterval.measurePreserving_symm

lemma mp1 : MeasurePreserving (fun p : I × I => (σ p.1, p.2)) mu mu :=
  unitInterval.measurePreserving_symm.prod (MeasurePreserving.id volume)

lemma anti_ne : ∀ᵐ p : I × I, (p.1 : ℝ) + p.2 ≠ 1 := by
  filter_upwards [mp2.quasiMeasurePreserving.ae diag_ne] with p hp h
  apply hp
  apply Subtype.ext
  simp only [unitInterval.coe_symm_eq]
  linarith

lemma dist_ne : ∀ᵐ p : I × I, |(p.1 : ℝ) - 1 / 2| ≠ |(p.2 : ℝ) - 1 / 2| := by
  filter_upwards [anti_ne, diag_ne] with p h1 h2 h
  rcases abs_eq_abs.1 h with h | h
  · exact h2 (Subtype.ext (by linarith))
  · exact h1 (by linarith)

lemma sc_strat : IsStrategyA showCloser := by
  refine ⟨?_, ?_, ?_⟩
  · unfold showCloser
    refine Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop) ?_
    exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)
  · intro x y
    unfold showCloser
    split_ifs
    · simp
    · simp
    · exact max_choice x y
  · intro x y
    unfold showCloser
    simp only
    split_ifs
    · linarith
    · rfl
    · rfl
    · exact max_comm x y

lemma ga_strat : IsStrategyB guessAboveHalf := by
  unfold IsStrategyB guessAboveHalf
  apply measurable_to_bool
  have : (fun x : I => decide ((1 / 2 : ℝ) < x)) ⁻¹' {true} = {x : I | (1 / 2 : ℝ) < x} := by
    ext; simp
  rw [this]
  exact measurableSet_lt (by fun_prop) (by fun_prop)

lemma half_aux (R D : Set (I × I)) (f : I × I → I × I) (hf : MeasurePreserving f mu mu)
    (hR : MeasurableSet R) (hD : MeasurableSet D) (h : f ⁻¹' (R ∩ D) = D \ R) :
    2 * mu.real (D ∩ R) = mu.real D := by
  have h1 := hf.measureReal_preimage (hR.inter hD).nullMeasurableSet
  rw [h, Set.inter_comm] at h1
  have h2 := measureReal_inter_add_sdiff (μ := mu) (s := D) hR
  linarith

lemma sc_eq {b} (hb : Measurable b) : mu.real (win showCloser b) = 1 / 2 := by
  have hR := ms_win sc_strat.1 hb
  set D : Set (I × I) := {p | |(p.1 : ℝ) - 1 / 2| < |(p.2 : ℝ) - 1 / 2|} with hDdef
  set E : Set (I × I) := {p | |(p.2 : ℝ) - 1 / 2| < |(p.1 : ℝ) - 1 / 2|} with hEdef
  have hD : MeasurableSet D := measurableSet_lt (by fun_prop) (by fun_prop)
  have hE : MeasurableSet E := measurableSet_lt (by fun_prop) (by fun_prop)
  have key : ∀ x y : I, |(x : ℝ) - 1 / 2| < |(y : ℝ) - 1 / 2| →
      ((x < y ∧ σ y < x) ∨ (y < x ∧ x < σ y)) := by
    intro x y h
    simp only [← Subtype.coe_lt_coe, unitInterval.coe_symm_eq]
    rcases abs_cases ((x : ℝ) - 1 / 2) with h1 | h1 <;>
    rcases abs_cases ((y : ℝ) - 1 / 2) with h2 | h2
    · left; constructor <;> linarith
    · right; constructor <;> linarith
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  have ab : ∀ y : I, |((σ y : I) : ℝ) - 1 / 2| = |(y : ℝ) - 1 / 2| := by
    intro y
    rw [unitInterval.coe_symm_eq, ← abs_neg]; congr 1; ring
  have e1 := half_aux _ D _ mp2 hR hD (by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_sdiff, hDdef, Set.mem_ofPred_eq, ab, win,
      showCloser]
    by_cases h : |(x : ℝ) - 1 / 2| < |(y : ℝ) - 1 / 2|
    · simp only [h, if_true, and_true, true_and]
      rcases key x y h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases b x <;>
        simp [h1.le, h2.le, h1.ne, h1.ne', h2.ne, h2.ne']
    · simp only [h, and_false, false_and])
  have e2 := half_aux _ E _ mp1 hR hE (by
    ext ⟨y, x⟩
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_sdiff, hEdef, Set.mem_ofPred_eq, ab, win,
      showCloser]
    by_cases h : |(x : ℝ) - 1 / 2| < |(y : ℝ) - 1 / 2|
    · simp only [h, h.not_gt, if_true, if_false, and_true, true_and]
      rcases key x y h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases b x <;>
        simp [h1.le, h2.le, h1.ne, h1.ne', h2.ne, h2.ne']
    · simp only [h, and_false, false_and])
  have hdis : Disjoint D E := by
    rw [Set.disjoint_left]; intro p h1 h2
    simp only [hDdef, hEdef, Set.mem_ofPred_eq] at h1 h2
    exact lt_asymm h1 h2
  have hU : (D ∪ E : Set (I × I)) =ᵐ[mu] Set.univ := by
    filter_upwards [dist_ne] with p hp
    exact propext ⟨fun _ => trivial, fun _ => lt_or_gt_of_ne hp⟩
  have u1 : mu.real D + mu.real E = 1 := by
    rw [← measureReal_union hdis hE, measureReal_congr hU]; simp
  have u2 : mu.real (win showCloser b) = mu.real (D ∩ win showCloser b) + mu.real (E ∩ win showCloser b) := by
    rw [← measureReal_union (hdis.mono Set.inter_subset_left Set.inter_subset_left) (hE.inter hR),
      ← Set.union_inter_distrib_right]
    apply measureReal_congr
    have := hU.inter (Filter.EventuallyEq.refl (ae mu) (win showCloser b))
    simpa using this.symm
  linarith

def Lo : Set I := {x | (x : ℝ) ≤ 1 / 2}
def Hi : Set I := {x | (1 / 2 : ℝ) < x}
lemma mLo : MeasurableSet Lo := measurableSet_le (by fun_prop) (by fun_prop)
lemma mHi : MeasurableSet Hi := measurableSet_lt (by fun_prop) (by fun_prop)
lemma vHi : (volume : Measure I).real Hi = 1 / 2 := by
  have : Hi = Set.Ioi (⟨1/2, by norm_num, by norm_num⟩ : I) := by
    ext x; simp [Hi, ← Subtype.coe_lt_coe]
  rw [this, measureReal_def, unitInterval.volume_Ioi]
  norm_num
lemma vLo : (volume : Measure I).real Lo = 1 / 2 := by
  have : Lo = Hiᶜ := by ext x; simp [Lo, Hi]
  rw [this, probReal_compl_eq_one_sub mHi, vHi]; norm_num

lemma ga_ge {a} (ha : IsStrategyA a) : 1 / 2 ≤ mu.real (win a guessAboveHalf) := by
  have h : (Lo ×ˢ Hi) ∪ (Hi ×ˢ Lo) ⊆ win a guessAboveHalf := by
    rintro ⟨x, y⟩ h
    have h2 := ha.2.1 x y
    simp only [Lo, Hi, Set.mem_union, Set.mem_prod, Set.mem_ofPred_eq] at h
    rcases h with ⟨h1, h3⟩ | ⟨h1, h3⟩
    · have : x ≤ y := Subtype.coe_le_coe.1 (by linarith)
      rcases h2 with h2 | h2 <;> simp [win, h2, guessAboveHalf, this] <;> intro <;> linarith
    · have : y ≤ x := Subtype.coe_le_coe.1 (by linarith)
      rcases h2 with h2 | h2 <;> simp [win, h2, guessAboveHalf, this] <;> intro <;> linarith
  refine le_trans ?_ (measureReal_mono h)
  rw [measureReal_union _ (mHi.prod mLo)]
  · rw [show mu = (volume : Measure I).prod volume from rfl, measureReal_prod_prod,
      measureReal_prod_prod, vHi, vLo]; norm_num
  · rw [Set.disjoint_left]; rintro ⟨x, y⟩ h1 h2
    have a1 : (x : ℝ) ≤ 1 / 2 := h1.1
    have a2 : (1 / 2 : ℝ) < x := h2.1
    linarith

def P (a : I × I → I) : Set (I × I) := {p | a p = max p.1 p.2}

lemma mP {a : I × I → I} (ha : Measurable a) : MeasurableSet (P a) :=
  measurableSet_eq_fun ha (by fun_prop)

lemma not_max {a : I × I → I} (ha : IsStrategyA a) {p : I × I} (h : a p ≠ max p.1 p.2) :
    a p = min p.1 p.2 := by
  rcases ha.2.1 p.1 p.2 with h1 | h1 <;> rcases le_total p.1 p.2 with h2 | h2 <;>
    simp_all

lemma win_ge {a : I × I → I} (ha : IsStrategyA a)
    (hw : ∀ b', Measurable b' → mu.real (win a b') ≤ 1 / 2) {A : Set I} (hA : MeasurableSet A) :
    mu.real (a ⁻¹' A ∩ P a) + mu.real (a ⁻¹' Aᶜ ∩ (P a)ᶜ) ≤ 1 / 2 := by
  classical
  have hb : Measurable (fun x : I => decide (x ∈ A)) := by
    apply measurable_to_bool
    have : (fun x : I => decide (x ∈ A)) ⁻¹' {true} = A := by ext; simp
    rwa [this]
  refine le_trans ?_ (hw _ hb)
  rw [← measureReal_union _ ((ha.1 hA.compl).inter (mP ha.1).compl)]
  · refine measureReal_mono ?_ (measure_ne_top _ _)
    rintro p (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have h1' : a p ∈ A := h1
      have h2' : a p = max p.1 p.2 := h2
      simp only [win, Set.mem_ofPred_eq, h1', decide_true, if_true]
      exact h2'
    · have h1' : a p ∉ A := h1
      simp only [win, Set.mem_ofPred_eq, h1', decide_false]
      simpa using not_max ha h2
  · rw [Set.disjoint_left]
    rintro p ⟨_, h1⟩ ⟨_, h2⟩
    exact h2 h1

lemma maps_eq {a : I × I → I} (ha : IsStrategyA a)
    (hw : ∀ b', Measurable b' → mu.real (win a b') ≤ 1 / 2) :
    (mu.restrict (P a)).map a = (mu.restrict (P a)ᶜ).map a := by
  have hsplit : ∀ A : Set I, MeasurableSet A → ∀ T : Set (I × I), MeasurableSet T →
      mu.real (a ⁻¹' A ∩ T) + mu.real (a ⁻¹' Aᶜ ∩ T) = mu.real T := by
    intro A hA T hT
    have := measureReal_inter_add_sdiff (μ := mu) (s := T) (ha.1 hA)
    rw [Set.inter_comm, ← this, Set.inter_comm (a ⁻¹' Aᶜ) T]
    rfl
  have tot : mu.real (P a) + mu.real (P a)ᶜ = 1 := by
    rw [probReal_compl_eq_one_sub (mP ha.1)]; ring
  have z1 := win_ge ha hw MeasurableSet.empty
  have z2 := win_ge ha hw MeasurableSet.univ
  simp only [Set.preimage_empty, Set.empty_inter, measureReal_empty, Set.compl_empty,
    Set.preimage_univ, Set.univ_inter, Set.compl_univ, zero_add, add_zero] at z1 z2
  ext A hA
  rw [Measure.map_apply ha.1 hA, Measure.map_apply ha.1 hA, Measure.restrict_apply (ha.1 hA),
    Measure.restrict_apply (ha.1 hA)]
  rw [← measureReal_eq_measureReal_iff]
  have h1 := win_ge ha hw hA
  have h2 := win_ge ha hw hA.compl
  rw [compl_compl] at h2
  have h3 := hsplit A hA _ (mP ha.1)
  have h4 := hsplit A hA _ (mP ha.1).compl
  linarith

noncomputable def F (a : I × I → I) (p : I × I) : ℝ :=
  if a p = max p.1 p.2 then (a p : ℝ) - 1 / 2 else 1 / 2 - (a p : ℝ)

lemma F_meas {a : I × I → I} (ha : IsStrategyA a) : Measurable (F a) := by
  have := ha.1
  exact Measurable.ite (mP ha.1) (by fun_prop) (by fun_prop)

lemma F_int {a : I × I → I} (ha : IsStrategyA a) : Integrable (F a) mu := by
  refine Integrable.of_bound (F_meas ha).aestronglyMeasurable 1 (Filter.Eventually.of_forall ?_)
  intro p
  have h0 := (a p).2.1
  have h1 := (a p).2.2
  rw [Real.norm_eq_abs, abs_le]
  unfold F
  split_ifs <;> constructor <;> linarith

lemma F_zero {a : I × I → I} (ha : IsStrategyA a)
    (hw : ∀ b', Measurable b' → mu.real (win a b') ≤ 1 / 2) : ∫ p, F a p ∂mu = 0 := by
  rw [← integral_add_compl (mP ha.1) (F_int ha)]
  have e1 : ∫ p in P a, F a p ∂mu = ∫ x, ((x : ℝ) - 1 / 2) ∂((mu.restrict (P a)).map a) := by
    rw [integral_map ha.1.aemeasurable (by fun_prop)]
    refine setIntegral_congr_fun (mP ha.1) fun p hp => ?_
    exact if_pos hp
  have e2 : ∫ p in (P a)ᶜ, F a p ∂mu = - ∫ x, ((x : ℝ) - 1 / 2) ∂((mu.restrict (P a)ᶜ).map a) := by
    rw [integral_map ha.1.aemeasurable (by fun_prop), ← integral_neg]
    refine setIntegral_congr_fun (mP ha.1).compl fun p hp => ?_
    exact (if_neg hp).trans (by ring)
  rw [e1, e2, maps_eq ha hw]; ring

lemma sc_min {x y : I} (h : x < y) (h1 : |(x : ℝ) - 1 / 2| < |(y : ℝ) - 1 / 2|) :
    1 < (x : ℝ) + y := by
  have h' : (x : ℝ) < y := h
  rcases abs_cases ((x : ℝ) - 1 / 2) with h3 | h3 <;>
    rcases abs_cases ((y : ℝ) - 1 / 2) with h4 | h4 <;> linarith

lemma sc_max {x y : I} (h : x < y) (h1 : ¬ |(x : ℝ) - 1 / 2| < |(y : ℝ) - 1 / 2|) :
    (x : ℝ) + y ≤ 1 := by
  have h' : (x : ℝ) < y := h
  rcases abs_cases ((x : ℝ) - 1 / 2) with h3 | h3 <;>
    rcases abs_cases ((y : ℝ) - 1 / 2) with h4 | h4 <;> linarith

lemma F_le_aux {a : I × I → I} (ha : IsStrategyA a) {x y : I} (h : x < y) :
    F showCloser (x, y) ≤ F a (x, y) := by
  have hc : (showCloser (x, y) = x ∧ 1 < (x : ℝ) + y) ∨
      (showCloser (x, y) = y ∧ (x : ℝ) + y ≤ 1) := by
    by_cases h1 : |(x : ℝ) - 1 / 2| < |(y : ℝ) - 1 / 2|
    · left; exact ⟨if_pos h1, sc_min h h1⟩
    · right
      refine ⟨(if_neg h1).trans ?_, sc_max h h1⟩
      simp only [max_eq_right h.le, ite_self]
  simp only [F, max_eq_right h.le]
  rcases hc with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rcases ha.2.1 x y with h1 | h1 <;>
    simp only [h1, h2, h.ne, if_true, if_false] <;> linarith

lemma F_swap {a : I × I → I} (ha : IsStrategyA a) (x y : I) : F a (x, y) = F a (y, x) := by
  simp only [F, ha.2.2 x y, max_comm x y]

lemma F_le {a : I × I → I} (ha : IsStrategyA a) (p : I × I) : F showCloser p ≤ F a p := by
  obtain ⟨x, y⟩ := p
  rcases lt_trichotomy x y with h | h | h
  · exact F_le_aux ha h
  · subst h
    have h1 : a (x, x) = x := by simpa using ha.2.1 x x
    have h2 : showCloser (x, x) = x := by simpa using sc_strat.2.1 x x
    simp only [F, h1, h2, le_refl]
  · rw [F_swap sc_strat, F_swap ha]
    exact F_le_aux ha h

lemma F_inj {a : I × I → I} (ha : IsStrategyA a) (p : I × I) (h1 : (p.1 : ℝ) + p.2 ≠ 1)
    (hF : F showCloser p = F a p) : a p = showCloser p := by
  obtain ⟨x, y⟩ := p
  by_contra hne
  have h2 := ha.2.1 x y
  have h3 := sc_strat.2.1 x y
  have key : ∀ u v : I, u ≠ v → (u = x ∧ v = y ∨ u = y ∧ v = x) → F showCloser (x, y) = F a (x, y) →
      showCloser (x, y) = u → a (x, y) = v → False := by
    intro u v huv hor hF hu hv
    simp only [F, hu, hv] at hF
    simp only at h1
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases lt_or_gt_of_ne huv with h | h
    · rw [max_eq_right h.le, if_neg huv, if_pos rfl] at hF; exact h1 (by linarith)
    · rw [max_eq_left h.le, if_pos rfl, if_neg huv.symm] at hF; exact h1 (by linarith)
    · rw [max_eq_left h.le, if_neg huv, if_pos rfl] at hF; exact h1 (by linarith)
    · rw [max_eq_right h.le, if_pos rfl, if_neg huv.symm] at hF; exact h1 (by linarith)
  rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
  · exact hne (h2.trans h3.symm)
  · exact key y x (fun h => hne (by rw [h2, h3, h])) (Or.inr ⟨rfl, rfl⟩) hF h3 h2
  · exact key x y (fun h => hne (by rw [h2, h3, h])) (Or.inl ⟨rfl, rfl⟩) hF h3 h2
  · exact hne (h2.trans h3.symm)

lemma a_unique {a : I × I → I} (ha : IsStrategyA a)
    (hw : ∀ b', Measurable b' → mu.real (win a b') ≤ 1 / 2) : ∀ᵐ p : I × I, a p = showCloser p := by
  have h := (integral_eq_iff_of_ae_le (F_int sc_strat) (F_int ha)
    (Filter.Eventually.of_forall (F_le ha))).1
    ((F_zero sc_strat fun b' hb' => (sc_eq hb').le).trans (F_zero ha hw).symm)
  filter_upwards [h, anti_ne] with p hp h1
  exact F_inj ha p h1 hp

noncomputable def br (b : I → Bool) (p : I × I) : I :=
  if b (max p.1 p.2) = true then min p.1 p.2 else max p.1 p.2

lemma br_strat {b : I → Bool} (hb : Measurable b) : IsStrategyA (br b) := by
  refine ⟨?_, ?_, ?_⟩
  · refine Measurable.ite ?_ (by fun_prop) (by fun_prop)
    exact (hb.comp (by fun_prop : Measurable fun p : I × I => max p.1 p.2))
      (measurableSet_singleton true)
  · intro x y
    unfold br
    split_ifs
    · exact min_choice x y
    · exact max_choice x y
  · intro x y
    simp only [br, max_comm x y, min_comm x y]

lemma b_unique {b : I → Bool} (hb : Measurable b)
    (hw : ∀ a', IsStrategyA a' → 1 / 2 ≤ mu.real (win a' b)) :
    ∀ᵐ x : I, b x = guessAboveHalf x := by
  let v : Measure I := volume
  let L : Set I := {x | b x = true}
  let T : Set I := {x | b x = false}
  have hL : MeasurableSet L := hb (measurableSet_singleton true)
  have hT : MeasurableSet T := hb (measurableSet_singleton false)
  have hTL : T = Lᶜ := by ext x; simp [T, L]
  let G : Set (I × I) := {p | p.1 < p.2} ∩ T ×ˢ L
  have hG : MeasurableSet G := (measurableSet_lt (by fun_prop) (by fun_prop)).inter (hT.prod hL)
  have hsw : MeasurePreserving (Prod.swap : I × I → I × I) mu mu := Measure.measurePreserving_swap
  have h1 := hw _ (br_strat hb)
  have h2 : mu.real (win (br b) b) ≤ mu.real (G ∪ Prod.swap ⁻¹' G) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [diag_ne] with p hp hin
    have hin : p ∈ win (br b) b := hin
    change p ∈ G ∪ Prod.swap ⁻¹' G
    obtain ⟨x, y⟩ := p
    simp only [win, br, Set.mem_ofPred_eq] at hin
    simp only [G, T, L, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod,
      Set.mem_preimage, Prod.swap]
    rcases lt_or_gt_of_ne hp with h | h
    · left
      simp only at h
      simp only [max_eq_right h.le, min_eq_left h.le] at hin
      cases hx : b x <;> cases hy : b y <;> simp_all [h.ne, h.ne']
    · right
      simp only at h
      simp only [max_eq_left h.le, min_eq_right h.le] at hin
      cases hx : b x <;> cases hy : b y <;> simp_all [h.ne, h.ne']
  have h3 := measureReal_union_le (μ := mu) G (Prod.swap ⁻¹' G)
  have h4 := hsw.measureReal_preimage hG.nullMeasurableSet
  have h5 : mu.real G + mu.real ((T ∩ Hi) ×ˢ (L ∩ Lo)) ≤ mu.real (T ×ˢ L) := by
    rw [← measureReal_union _ ((hT.inter mHi).prod (hL.inter mLo))]
    · refine measureReal_mono ?_ (measure_ne_top _ _)
      rintro p (h | h)
      · exact h.2
      · exact ⟨h.1.1, h.2.1⟩
    · rw [Set.disjoint_left]
      rintro p h h'
      have a1 : p.1 < p.2 := h.1
      have a2 : (1 / 2 : ℝ) < p.1 := h'.1.2
      have a3 : (p.2 : ℝ) ≤ 1 / 2 := h'.2.2
      have a4 : (p.1 : ℝ) < p.2 := a1
      linarith
  rw [show mu = v.prod v from rfl, measureReal_prod_prod, measureReal_prod_prod] at h5
  have h6 : v.real T = 1 - v.real L := by rw [hTL]; exact probReal_compl_eq_one_sub hL
  have hLoc : (Lo : Set I) = Hiᶜ := by ext x; simp [Lo, Hi]
  have h7 : v.real (T ∩ Hi) + v.real (T ∩ Lo) = v.real T := by
    rw [hLoc]; exact measureReal_inter_add_sdiff mHi
  have h8 : v.real (L ∩ Lo) + v.real (T ∩ Lo) = 1 / 2 := by
    rw [← vLo, hTL, Set.inter_comm L, Set.inter_comm Lᶜ]
    exact measureReal_inter_add_sdiff hL
  have n1 : 0 ≤ v.real (T ∩ Hi) := measureReal_nonneg
  have n2 : 0 ≤ v.real (L ∩ Lo) := measureReal_nonneg
  have hG4 : 1 / 4 ≤ (v.prod v).real G := by
    change 1 / 4 ≤ mu.real G
    linarith
  have n3 := mul_nonneg n1 n2
  have hs : v.real T = 1 / 2 := by
    have : (v.real T - 1 / 2) ^ 2 ≤ 0 := by nlinarith
    have := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg _))
    linarith
  have hpq : v.real (T ∩ Hi) = v.real (L ∩ Lo) := by linarith
  have hq : v.real (L ∩ Lo) = 0 := by
    have : v.real (L ∩ Lo) ^ 2 ≤ 0 := by rw [hpq] at h5; nlinarith
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg _))
  rw [hq] at hpq
  have z1 : v (L ∩ Lo) = 0 := (measureReal_eq_zero_iff).1 hq
  have z2 : v (T ∩ Hi) = 0 := (measureReal_eq_zero_iff).1 hpq
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 z1, measure_eq_zero_iff_ae_notMem.1 z2] with x h1 h2
  unfold guessAboveHalf
  by_cases hx : (1 / 2 : ℝ) < x
  · rw [decide_eq_true hx]
    by_contra hc
    exact h2 ⟨by simpa [T] using hc, hx⟩
  · rw [decide_eq_false hx]
    by_contra hc
    exact h1 ⟨by simpa [L] using hc, not_lt.1 hx⟩

lemma converse {a : I × I → I} {b : I → Bool} (ha : IsStrategyA a) (hb : IsStrategyB b)
    (h1 : ∀ᵐ p : I × I, a p = showCloser p) (h2 : ∀ᵐ x : I, b x = guessAboveHalf x) :
    IsPureEquilibrium a b := by
  have e1 : ∀ b', IsStrategyB b' → payoffB a b' = 1 / 2 := by
    intro b' hb'
    rw [payoffB_eq, ← sc_eq hb']
    apply measureReal_congr
    filter_upwards [h1] with p hp
    change (if b' (a p) = true then a p = max p.1 p.2 else a p = min p.1 p.2) =
      (if b' (showCloser p) = true then showCloser p = max p.1 p.2 else showCloser p = min p.1 p.2)
    rw [hp]
  have e2 : ∀ a', IsStrategyA a' → 1 / 2 ≤ payoffB a' b := by
    intro a' ha'
    refine (ga_ge ha').trans (le_of_eq ?_)
    rw [payoffB_eq]
    apply measureReal_congr
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h2,
      Measure.quasiMeasurePreserving_snd.ae h2] with p hp hq
    change (if guessAboveHalf (a' p) = true then a' p = max p.1 p.2 else a' p = min p.1 p.2) =
      (if b (a' p) = true then a' p = max p.1 p.2 else a' p = min p.1 p.2)
    have : b (a' p) = guessAboveHalf (a' p) := by
      rcases ha'.2.1 p.1 p.2 with h | h
      · rw [show a' p = p.1 from h]; exact hp
      · rw [show a' p = p.2 from h]; exact hq
    rw [this]
  refine ⟨ha, hb, fun a' ha' => ?_, fun b' hb' => ?_⟩
  · have := e2 a' ha'
    have := e1 b hb
    unfold payoffA
    linarith
  · rw [e1 b hb, e1 b' hb']

end OMA.P_mo_90464_c2

open OMA.P_mo_90464_c2 OMA.S_mo_90464_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_90464_c2.main := by
  refine ⟨converse sc_strat ga_strat (Filter.Eventually.of_forall fun _ => rfl)
    (Filter.Eventually.of_forall fun _ => rfl), fun a b ha hb => ⟨fun h => ?_, fun h =>
      converse ha hb h.1 h.2⟩⟩
  obtain ⟨_, _, hA, hB⟩ := h
  have k1 := hA _ sc_strat
  have k2 := hB _ ga_strat
  have k3 := ga_ge ha
  have k4 := sc_eq hb
  unfold payoffA at k1 hA
  rw [payoffB_eq, payoffB_eq] at k1 k2
  refine ⟨a_unique ha fun b' hb' => ?_, b_unique hb fun a' ha' => ?_⟩
  · have := hB b' hb'
    rw [payoffB_eq, payoffB_eq] at this
    linarith
  · have := hA a' ha'
    rw [payoffB_eq, payoffB_eq] at this
    linarith
