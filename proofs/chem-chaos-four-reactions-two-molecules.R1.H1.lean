import OMAReductions.R_chem_chaos_four_reactions_two_molecules_R1

/-!
# Conserved three-species mass-action systems have no positive entropy

Credit: @mk1over137-source (with OpenAI Codex)
ORCID iD: https://orcid.org/0009-0008-0270-2045

T. Plesa and J. C. Sprott, Problem 5.6, https://arxiv.org/abs/2601.02787.
Statement by @nlhoahiep and reduction by @derek1403. The discussion by
@Harry-Jing points to the planar case. The sibling H2 proof by @longvvy
informed the flow estimates, the time-one iteration and the cover argument.

The conservation law confines each orbit to a plane. A continuous logarithm
of the ordered secants rules out injective recurrent planar trajectories.
Uniqueness then gives real periods for recurrent points. To treat all planes
together, we count codes for long segments of the time-one orbit. Recurrence
for limits of empirical measures controls the number of exceptional symbols.
No uniform bound on periods is required.
-/

section Fields

namespace ReactionFlow

open OMA.S_chem_chaos_four_reactions_two_molecules

/-- The mass action field is continuously differentiable even without degree restrictions. -/
theorem field_smooth (N : List Reaction) : ContDiff ℝ 1 (field N) := by
  refine contDiff_pi.mpr fun i => ?_
  induction N with
  | nil => simpa [field] using
      (contDiff_const (c := (0 : ℝ)) : ContDiff ℝ 1 (fun _ : Fin 3 → ℝ => (0 : ℝ)))
  | cons r t ih =>
    simp only [field, List.map_cons, List.sum_cons] at ih ⊢
    exact ContDiff.add (by fun_prop) ih

/-- Stoichiometric conservation implies that the field is tangent to every level plane. -/
theorem tangent {N : List Reaction} {w : Fin 3 → ℝ}
    (h : ∀ r ∈ N, ∑ i : Fin 3, w i * ((r.prod i : ℝ) - r.reac i) = 0)
    (x : Fin 3 → ℝ) : ∑ i, w i * field N x i = 0 := by
  induction N with
  | nil => simp [field]
  | cons r t ih =>
    have hr := h r (by simp)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [field, List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib] at ht ⊢
    rw [ht, add_zero]
    calc
      _ = (∑ i : Fin 3, w i * ((r.prod i : ℝ) - r.reac i)) *
          (r.k * ∏ j, x j ^ r.reac j) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [hr, zero_mul]

/-- Each trajectory stays in its initial plane. -/
theorem conserved {V : (Fin 3 → ℝ) → Fin 3 → ℝ} {w : Fin 3 → ℝ}
    (hw : ∀ x, ∑ i, w i * V x i = 0) {f : ℝ → Fin 3 → ℝ}
    (hd : ∀ t, HasDerivAt f (V (f t)) t) (s t : ℝ) :
    ∑ i, w i * f s i = ∑ i, w i * f t i := by
  have h : ∀ u, HasDerivAt (fun v => ∑ i, w i * f v i) 0 u := by
    intro u
    rw [← hw (f u)]
    exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.mp (hd u) i).const_mul (w i)
  exact is_const_of_deriv_eq_zero (fun u => (h u).differentiableAt) (fun u => (h u).deriv) s t

end ReactionFlow

end Fields

section FieldsOrbit

-- Time translation and the Grönwall estimate follow the strategy in @longvvy's sibling H2.

namespace ReactionFlow

open Set Function Filter
open scoped Topology NNReal

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {K : Set X} {V : X → X} {f g : ℝ → X} {L : ℝ≥0}

/-- A global trajectory whose range stays in the specified set. -/
def Orbit (V : X → X) (K : Set X) (f : ℝ → X) : Prop :=
  ∀ t, HasDerivAt f (V (f t)) t ∧ f t ∈ K

/-- Translation in time preserves an autonomous differential equation. -/
theorem Orbit.shift (hf : Orbit V K f) (a : ℝ) : Orbit V K (fun t => f (t + a)) := by
  intro t
  refine ⟨?_, (hf _).2⟩
  simpa [Function.comp_def] using
    (hf (t + a)).1.scomp t ((hasDerivAt_id t).add_const a)

/-- The derivative on a compact invariant set is bounded, giving uniform continuity in time. -/
theorem Orbit.uniform (hf : Orbit V K f) (hK : IsCompact K) (hV : ContinuousOn V K) :
    UniformContinuous f := by
  obtain ⟨M, hM⟩ := hK.bddAbove_image hV.nnnorm
  apply LipschitzWith.uniformContinuous (K := M)
  refine lipschitzWith_of_nnnorm_deriv_le (fun t => (hf t).1.differentiableAt) fun t => ?_
  rw [(hf t).1.deriv]
  exact hM (Set.mem_image_of_mem _ (hf t).2)

/-- Two complete solutions agreeing at any one time agree at every time. -/
theorem Orbit.unique (hf : Orbit V K f) (hg : Orbit V K g) (hl : LipschitzOnWith L V K)
    {t : ℝ} (he : f t = g t) : f = g :=
  ODE_solution_unique_univ (v := fun _ => V) (s := fun _ => K) (fun _ => hl) hf hg he

/-- A repeated point gives a positive period. -/
theorem Orbit.period (hf : Orbit V K f) (hl : LipschitzOnWith L V K)
    (h : ¬ Injective f) : ∃ c : ℝ, 0 < c ∧ Periodic f c := by
  unfold Injective at h
  push Not at h
  obtain ⟨a,b,he,hab⟩ := h
  wlog hle : a < b generalizing a b
  · exact this b a he.symm hab.symm (lt_of_le_of_ne (le_of_not_gt hle) hab.symm)
  refine ⟨b - a, sub_pos.mpr hle, ?_⟩
  have ht := (hf.shift (b - a)).unique hf hl (t := a) (by simpa using he.symm)
  exact fun t => congrFun ht t

/-- Continuous dependence at time one from Grönwall's inequality. -/
theorem Orbit.dist_one (hf : Orbit V K f) (hg : Orbit V K g) (hl : LipschitzOnWith L V K) :
    dist (f 1) (g 1) ≤ dist (f 0) (g 0) * Real.exp L := by
  have h := dist_le_of_trajectories_ODE_of_mem (v := fun _ => V) (s := fun _ => K)
    (f := f) (g := g) (a := 0) (b := 1) (δ := dist (f 0) (g 0)) (fun _ _ => hl)
    (fun t _ => (hf t).1.continuousAt.continuousWithinAt)
    (fun t _ => (hf t).1.hasDerivWithinAt) (fun t _ => (hf t).2)
    (fun t _ => (hg t).1.continuousAt.continuousWithinAt)
    (fun t _ => (hg t).1.hasDerivWithinAt) (fun t _ => (hg t).2)
    le_rfl 1 ⟨zero_le_one, le_rfl⟩
  simpa using h

end ReactionFlow

namespace ReactionFlow

open Set Function

/-- Two integer translates close modulo a period give one uniform integer return. -/
theorem integer_return {X : Type} [PseudoMetricSpace X] {f : ℝ → X} (hf : UniformContinuous f)
    {c : ℝ} (hc : 0 < c) (hp : Periodic f c) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℕ, 0 < p ∧ ∀ t : ℝ, dist (f (t + p)) (f t) < ε := by
  let F := fun x t : ℝ => f (t + x)
  have hF : Periodic F c := by
    intro x
    funext t
    exact (congrArg f (add_assoc t x c).symm).trans (hp (t + x))
  choose r hr he using fun n : ℕ => hF.exists_mem_Ico₀ hc (n : ℝ)
  obtain ⟨_, _, φ, hφ, hlim⟩ :=
    isCompact_Icc.tendsto_subseq (fun n => Ico_subset_Icc_self (hr n))
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.mp hf ε hε
  obtain ⟨n, hn⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq δ hδ
  have hlt := hφ (Nat.lt_succ_self n)
  refine ⟨φ (n + 1) - φ n, Nat.sub_pos_of_lt hlt, fun t => ?_⟩
  have hu := hd (a := t - φ n + r (φ (n + 1))) (b := t - φ n + r (φ n))
    (by rw [dist_add_left]; exact hn (n + 1) (Nat.le_succ _) n le_rfl)
  change dist (F (r (φ (n + 1))) (t - φ n)) (F (r (φ n)) (t - φ n)) < ε at hu
  rw [← he, ← he] at hu
  simpa only [F, Nat.cast_sub hlt.le, sub_add_cancel, sub_add_eq_add_sub, add_sub_assoc] using hu

end ReactionFlow

end FieldsOrbit

section FieldsPlane

namespace ReactionFlow

open Set Filter Function
open scoped NNReal

/-- Choose coordinates on the conserved planes, putting a moving coordinate first. -/
private theorem plane_axes {w u : Fin 3 → ℝ} (hw : w ≠ 0) (hu : u ≠ 0)
    (hwu : ∑ k, w k * u k = 0) :
    ∃ i j, u i ≠ 0 ∧ ∀ x y : Fin 3 → ℝ,
      (∑ k, w k * x k) = (∑ k, w k * y k) → x i = y i → x j = y j → x = y := by
  obtain ⟨k, hk⟩ : ∃ k, w k ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  obtain ⟨i, j, hij⟩ : ∃ i j, ∀ l : Fin 3, l = k ∨ l = i ∨ l = j := by
    fin_cases k
    · exact ⟨1, 2, by decide⟩
    · exact ⟨0, 2, by decide⟩
    · exact ⟨0, 1, by decide⟩
  have sep : ∀ x y : Fin 3 → ℝ,
      (∑ l, w l * x l) = (∑ l, w l * y l) → x i = y i → x j = y j → x = y := by
    intro x y he hi hj
    have hs : ∀ l, l ≠ k → x l = y l := by
      intro l hl
      rcases (hij l).resolve_left hl with rfl | rfl
      · exact hi
      · exact hj
    funext l
    by_cases hl : l = k
    · subst l
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib,
        Finset.sum_eq_single k (fun a _ ha => by rw [hs a ha, sub_self])
          (fun ha => (ha (Finset.mem_univ _)).elim)] at he
      exact mul_left_cancel₀ hk (sub_eq_zero.mp he)
    exact hs l hl
  by_cases hi : u i = 0
  · refine ⟨j, i, fun hj => hu (sep u 0 ?_ hi hj), fun x y he hj hi => sep x y he hi hj⟩
    simpa using hwu
  exact ⟨i, j, hi, sep⟩

/-- On a compact level plane, the set of slow points projects to a closed set missing zero. -/
private theorem lower_bound {K : Set (Fin 3 → ℝ)} (hK : IsCompact K)
    {w x : Fin 3 → ℝ} {P : (Fin 3 → ℝ) → ℂ} (hp : Continuous P)
    (hsep : ∀ y, (∑ i, w i * y i) = (∑ i, w i * x i) → P y = 0 → y = x)
    {g : (Fin 3 → ℝ) → ℝ} (hg : ContinuousOn g K) (hx : 0 < g x) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧ ∀ y ∈ K, (∑ i, w i * y i) = (∑ i, w i * x i) →
      ‖P y‖ < r → c < g y := by
  obtain ⟨c, hc, hcx⟩ := exists_between hx
  let B := (K ∩ g ⁻¹' Iic c) ∩ {y : Fin 3 → ℝ | (∑ i, w i * y i) = (∑ i, w i * x i)}
  have hb : IsCompact B := by
    have hs := hg.preimage_isClosed_of_isClosed hK.isClosed (isClosed_Iic (a := c))
    exact (hK.of_isClosed_subset hs inter_subset_left).inter_right
      (isClosed_eq (by fun_prop) continuous_const)
  have h0 : (0 : ℂ) ∈ (P '' B)ᶜ := by
    rintro ⟨y, ⟨⟨_, hy⟩, he⟩, h⟩
    exact hcx.not_ge (hsep y he h ▸ (show g y ≤ c from hy))
  obtain ⟨r, hr, hin⟩ := Metric.mem_nhds_iff.mp
    ((hb.image hp).isClosed.isOpen_compl.mem_nhds h0)
  refine ⟨r, c, hr, hc, fun y hy he hn => ?_⟩
  by_contra! h
  exact hin (show P y ∈ Metric.ball (0 : ℂ) r by simpa using hn) ⟨y, ⟨⟨hy, h⟩, he⟩, rfl⟩

/-- An orbit at a nonstationary point admits planar coordinates centred at the starting
point. An orientation and rescaling give a uniform lower velocity on a small disk. -/
theorem Orbit.projection {K : Set (Fin 3 → ℝ)} (hK : IsCompact K)
    {V : (Fin 3 → ℝ) → Fin 3 → ℝ} (hV : ContinuousOn V K) {f : ℝ → Fin 3 → ℝ}
    (hf : Orbit V K f) {w : Fin 3 → ℝ} (hw : w ≠ 0) (ht : ∀ y, ∑ i, w i * V y i = 0)
    (hv : V (f 0) ≠ 0) :
    ∃ P : (Fin 3 → ℝ) → ℂ, Continuous P ∧ P (f 0) = 0 ∧
      (∀ a b, P (f a) = P (f b) → f a = f b) ∧
      ∃ r c : ℝ, 0 < r ∧ 0 < c ∧ ∀ t : ℝ, ‖P (f t)‖ < r →
        ∃ v : ℝ, c < v ∧ HasDerivAt (fun s => (P (f s)).re) v t := by
  obtain ⟨i, j, hi, hxy⟩ := plane_axes hw hv (ht (f 0))
  let a := V (f 0) i
  let P := fun y : Fin 3 → ℝ => Complex.mk (a * (y i - f 0 i)) (y j - f 0 j)
  have hp : Continuous P := by
    simp only [P, Complex.mk_eq_add_mul_I]
    fun_prop
  have hp0 : P (f 0) = 0 := by simp [P, Complex.mk_eq_add_mul_I]
  have hsep : ∀ x y : Fin 3 → ℝ, (∑ k, w k * x k) = (∑ k, w k * y k) →
      P x = P y → x = y := by
    intro x y he h
    refine hxy x y he ((sub_left_inj (a := f 0 i)).mp (mul_left_cancel₀ hi ?_))
      ((sub_left_inj (a := f 0 j)).mp ?_)
    · exact congrArg Complex.re h
    · exact congrArg Complex.im h
  have hs := conserved ht (f := f) (fun t => (hf t).1)
  refine ⟨P, hp, hp0, fun s t => hsep _ _ (hs s t), ?_⟩
  obtain ⟨r, c, hr, hc, hg⟩ := lower_bound hK hp (w := w) (x := f 0)
    (fun y hy hy0 => hsep _ _ hy (hy0.trans hp0.symm)) (g := fun y => a * V y i)
    (by fun_prop) (mul_self_pos.mpr hi)
  refine ⟨r, c, hr, hc, fun t hn => ⟨_, hg _ (hf t).2 (hs t 0) hn, ?_⟩⟩
  exact ((hasDerivAt_pi.mp (hf t).1 i).sub_const (f 0 i)).const_mul a

/-- An integer-recurrent point on a conserved plane has a periodic real orbit. -/
theorem Orbit.recurrent_period
    (hret : ∀ γ : ℝ → ℂ, UniformContinuous γ → γ 0 = 0 →
      (∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, ‖γ n‖ < ε) →
      (∃ r c : ℝ, 0 < r ∧ 0 < c ∧ ∀ t : ℝ, ‖γ t‖ < r →
        ∃ v : ℝ, c < v ∧ HasDerivAt (fun s => (γ s).re) v t) → ¬ Injective γ)
    {K : Set (Fin 3 → ℝ)} (hK : IsCompact K)
    {V : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {L : ℝ≥0} (hl : LipschitzOnWith L V K)
    {f : ℝ → Fin 3 → ℝ} (hf : Orbit V K f)
    {w : Fin 3 → ℝ} (hw : w ≠ 0) (ht : ∀ y, ∑ i, w i * V y i = 0)
    (hr : ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, dist (f n) (f 0) < ε) :
    ∃ c : ℝ, 0 < c ∧ Periodic f c := by
  by_cases hv : V (f 0) = 0
  · have hg : Orbit V K (fun _ => f 0) := by
      intro t
      exact ⟨hv.symm ▸ hasDerivAt_const t (f 0), (hf 0).2⟩
    have he := hf.unique hg hl (t := 0) rfl
    exact ⟨1, zero_lt_one, fun t => (congrFun he _).trans (congrFun he t).symm⟩
  obtain ⟨P, hp, hp0, hs, hpos⟩ := hf.projection hK hl.continuousOn hw ht hv
  have hu : UniformContinuous (P ∘ f) := uniformContinuousOn_univ.mp
    ((hK.uniformContinuousOn_of_continuous hp.continuousOn).comp
      (hf.uniform hK hl.continuousOn).uniformContinuousOn (fun t _ => (hf t).2))
  have hpr : ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, ‖P (f n)‖ < ε := by
    intro ε hε
    obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp (hp.continuousAt (x := f 0)) ε hε
    exact (hr δ hδ).mono fun n hn => by simpa [hp0] using hd hn
  exact hf.period hl fun hi => hret (P ∘ f) hu hp0 hpr hpos fun {_ _} h => hi (hs _ _ h)

end ReactionFlow

end FieldsPlane

section Network

-- Inspired by @longvvy's H2 identification of the time-one iterates.

namespace ReactionFlow

open Set Function Filter OMA.S_chem_chaos_four_reactions_two_molecules
open scoped NNReal

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {K : Set X} {V : X → X} {Φ : ℝ → X → X} {L : ℝ≥0}

private theorem flow_iterates (ht : ∀ x ∈ K, Orbit V K (fun t => Φ t x))
    (hz : ∀ x ∈ K, Φ 0 x = x) (hl : LipschitzOnWith L V K) (x : X) (hx : x ∈ K)
    (n : ℕ) : (Φ 1)^[n] x = Φ n x := by
  induction n with
  | zero => simp [hz x hx]
  | succ n ih =>
    have hy := (ht x hx n).2
    have he := ((ht x hx).shift n).unique (ht _ hy) hl (t := 0)
      (by simp [hz _ hy])
    rw [iterate_succ_apply', ih, Nat.cast_succ, add_comm]
    exact (congrFun he 1).symm

private theorem continuous_one (ht : ∀ x ∈ K, Orbit V K (fun t => Φ t x))
    (hz : ∀ x ∈ K, Φ 0 x = x) (hl : LipschitzOnWith L V K)
    (hm : MapsTo (Φ 1) K K) : Continuous (hm.restrict (Φ 1) K K) := by
  apply LipschitzWith.continuous (K := ⟨Real.exp L, (Real.exp_pos L).le⟩)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (Φ 1 x.val) (Φ 1 y.val) ≤ Real.exp L * dist x.val y.val
  rw [mul_comm]
  simpa only [hz _ x.property, hz _ y.property] using
    (ht x x.property).dist_one (ht y y.property) hl

/-- A conservation law rules out chaos, given planar recurrence and an entropy criterion. -/
theorem network
    (hret : ∀ γ : ℝ → ℂ, UniformContinuous γ → γ 0 = 0 →
      (∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, ‖γ n‖ < ε) →
      (∃ r c : ℝ, 0 < r ∧ 0 < c ∧ ∀ t : ℝ, ‖γ t‖ < r →
        ∃ v : ℝ, c < v ∧ HasDerivAt (fun s => (γ s).re) v t) → ¬ Injective γ)
    (hzero : ∀ {Y : Type} [MetricSpace Y] [CompactSpace Y] {T : Y → Y}, Continuous T →
      (∀ x : Y, (∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, dist (T^[n] x) x < ε) →
      ∀ ε : ℝ, 0 < ε → ∃ p : ℕ, 0 < p ∧ ∀ i : ℕ, dist (T^[i+p] x) (T^[i] x) < ε) →
      Dynamics.coverEntropy T Set.univ ≤ 0) :
    OMA.R_chem_chaos_four_reactions_two_molecules_R1.H1 := by
  rintro N _ _ ⟨w, hw, hcons⟩ ⟨K, Φ, hK, _, hflow, hpos⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hV := field_smooth N
  obtain ⟨L, hl⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
    hV.locallyLipschitz.locallyLipschitzOn
  have ht : ∀ x ∈ K, Orbit (field N) K (fun t => Φ t x) :=
    fun x hx t => ((hflow x hx).2 t).symm
  have hz := fun x hx => (hflow x hx).1
  have hm : MapsTo (Φ 1) K K := fun x hx => (ht x hx 1).2
  apply hpos.not_ge
  rw [← Dynamics.coverEntropy_restrict hm]
  apply hzero (continuous_one ht hz hl hm)
  intro x hrec ε hε
  have hi (n : ℕ) : ((hm.restrict (Φ 1) K K)^[n] x : Fin 3 → ℝ) = Φ n x.val :=
    (hm.coe_iterate_restrict x n).trans (flow_iterates ht hz hl _ x.property n)
  have hr : ∀ δ : ℝ, 0 < δ → ∃ᶠ n : ℕ in atTop, dist (Φ n x.val) (Φ 0 x.val) < δ := by
    intro δ hδ
    exact (hrec δ hδ).mono fun n hn => by rw [← hi n, hz _ x.property]; exact hn
  obtain ⟨c, hc, hp⟩ :=
    (ht _ x.property).recurrent_period hret hK hl hw (tangent hcons) hr
  obtain ⟨p, hpp, hclose⟩ :=
    integer_return ((ht _ x.property).uniform hK hl.continuousOn) hc hp hε
  refine ⟨p, hpp, fun i => ?_⟩
  change dist ((hm.restrict (Φ 1) K K)^[i+p] x : Fin 3 → ℝ)
    ((hm.restrict (Φ 1) K K)^[i] x : Fin 3 → ℝ) < ε
  rw [hi, hi, Nat.cast_add]
  exact hclose i

end ReactionFlow

end Network

section Return

/-!
# Returns to a planar section

For an injective curve the ordered secants have a continuous logarithm on the
open half-plane of ordered times. At three successive transverse crossings, compare this
lift to principal logarithms of two secant ratios. The logarithms agree up to a fixed
offset along each intervening arc. Canceling these offsets proves that the displacements
along the section point in the same direction.

The first return to a closed section about the starting point gives a shorter section
for the next return. Its radius is the distance of this first return from the start.
The second displacement must then point in the opposite direction.
-/

open Complex Set Filter Topology

namespace ReactionFlow

private structure Secants (γ : ℝ → ℂ) where
  f : ℝ × ℝ → ℂ
  cont : ContinuousOn f {p | p.1 < p.2}
  ex : ∀ {s t : ℝ}, s < t → exp (f (s, t)) = γ t - γ s

private theorem secants_exist {γ : ℝ → ℂ} (hγ : Continuous γ) (hi : Function.Injective γ) :
    Nonempty (Secants γ) := by
  let U := {p : ℝ × ℝ | p.1 < p.2}
  have hu : Convex ℝ U := by
    let L := LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ
    have hU : U = {p | L p < 0} := by
      ext p
      change p.1 < p.2 ↔ p.1 - p.2 < 0
      rw [sub_neg]
    rw [hU]
    exact convex_halfSpace_lt L.isLinear _
  have := hu.contractibleSpace ⟨(0, 1), show (0 : ℝ) < 1 from zero_lt_one⟩
  have sc : IsSimplyConnected U := by unfold IsSimplyConnected; infer_instance
  have nc : 0 ∉ (fun p : ℝ × ℝ => γ p.2 - γ p.1) '' U := by
    rintro ⟨⟨s, t⟩, (h : s < t), he⟩
    exact h.ne' (hi (sub_eq_zero.mp he))
  obtain ⟨f, hc, he⟩ := exists_continuousOn_eqOn_exp_comp sc
    (isOpen_lt continuous_fst continuous_snd)
    ((hγ.comp continuous_snd).sub (hγ.comp continuous_fst)).continuousOn nc
  exact ⟨f, hc, fun {_ _} h => he h⟩

private theorem const_exp {S : Set ℝ} {f : ℝ → ℂ} {z : ℂ} (hs : IsPreconnected S)
    (hf : ContinuousOn f S) (he : ∀ t ∈ S, exp (f t) = z) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) :
    f a = f b := by
  refine isCoveringMap_exp.constOn_of_comp hs hf ?_ ha hb
  intro x hx y hy
  exact Subtype.ext ((he x hx).trans (he y hy).symm)

private theorem log_div_right {p q : ℂ} (hp : 0 < p.re) (hq : 0 < q.re) :
    log (p / q) = log p - log q := by
  have p0 := slitPlane_ne_zero (mem_slitPlane_iff.mpr (.inl hp))
  have q0 := slitPlane_ne_zero (mem_slitPlane_iff.mpr (.inl hq))
  have h := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (.inl hp))
  have k := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (.inl hq))
  have e : exp (log p - log q) = p / q := by rw [exp_sub, exp_log p0, exp_log q0]
  rw [← e]
  apply log_exp <;> simp only [sub_im, log_im] <;> linarith

private theorem on_slit {p q : ℂ} (he : p.re = q.re) (hd : p.im ≠ q.im)
    (hs : p.re = 0 → 0 < p.im * q.im) : p / q ∈ slitPlane := by
  have hn : 0 < normSq q := by
    rw [normSq_pos]
    rintro rfl
    simp at he
    simpa using hs he
  rw [mem_slitPlane_iff]
  by_cases h : p.re = 0
  · left
    rw [div_re, h, zero_mul, zero_div, zero_add]
    exact div_pos (hs h) hn
  right
  rw [div_im, ← he, ← sub_div, mul_comm p.re, ← sub_mul]
  exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hd) h) hn.ne'

namespace Secants

variable {γ : ℝ → ℂ} (A : Secants γ)

private noncomputable def left (s t : ℝ) : ℂ := A.f (s, t) - log (γ s - γ t)

private noncomputable def right (s t : ℝ) : ℂ := A.f (s, t) - log (γ t - γ s)

private theorem continuous_pairs {S : Set ℝ} {s t : ℝ → ℝ} (hs : Continuous s)
    (ht : Continuous t) (hlt : ∀ i ∈ S, s i < t i) :
    ContinuousOn (fun i => A.f (s i, t i)) S :=
  A.cont.comp (hs.prodMk ht).continuousOn (fun i hi => hlt i hi)

include A in
private theorem continuous_diff {S : Set ℝ} {s t : ℝ → ℝ} (hs : Continuous s)
    (ht : Continuous t) (hlt : ∀ i ∈ S, s i < t i) :
    ContinuousOn (fun i => γ (t i) - γ (s i)) S := by
  apply (Complex.continuous_exp.comp_continuousOn (A.continuous_pairs hs ht hlt)).congr
  exact fun i hi => (A.ex (hlt i hi)).symm

include A in
private theorem nz {s t : ℝ} (h : s < t) : γ t - γ s ≠ 0 :=
  (A.ex h) ▸ exp_ne_zero (A.f (s, t))

private theorem slit_of_re {z : ℂ} (hz : z ≠ 0) (hr : 0 ≤ z.re) : z ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  rcases hr.eq_or_lt with h | h
  · exact .inr fun hi => hz (Complex.ext h.symm hi)
  exact .inl h

private theorem right_const {S : Set ℝ} (hc : IsPreconnected S)
    {s t : ℝ → ℝ} (hs : Continuous s) (ht : Continuous t)
    (hlt : ∀ i ∈ S, s i < t i) (hr : ∀ i ∈ S, (γ (s i)).re ≤ (γ (t i)).re)
    {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) : A.right (s x) (t x) = A.right (s y) (t y) := by
  have hd := A.continuous_diff hs ht hlt
  have hlog := hd.clog (fun i hi =>
    slit_of_re (A.nz (hlt i hi)) (sub_nonneg.mpr (hr i hi)))
  refine const_exp (z := 1) hc ((A.continuous_pairs hs ht hlt).sub hlog) ?_ hx hy
  intro i hi
  simp only [Pi.sub_apply, exp_sub, A.ex (hlt i hi), exp_log (A.nz (hlt i hi)),
    div_self (A.nz (hlt i hi))]

private theorem left_const {S : Set ℝ} (hc : IsPreconnected S)
    {s t : ℝ → ℝ} (hs : Continuous s) (ht : Continuous t)
    (hlt : ∀ i ∈ S, s i < t i) (hr : ∀ i ∈ S, (γ (t i)).re ≤ (γ (s i)).re)
    {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) : A.left (s x) (t x) = A.left (s y) (t y) := by
  have hn (i) (hi : i ∈ S) : γ (s i) - γ (t i) ≠ 0 := by
    rw [← neg_sub]
    exact neg_ne_zero.mpr (A.nz (hlt i hi))
  have hd : ContinuousOn (fun i => -(γ (t i) - γ (s i))) S := (A.continuous_diff hs ht hlt).neg
  have hcneg : ContinuousOn (fun i => γ (s i) - γ (t i)) S := by simpa only [neg_sub] using hd
  have hlog := hcneg.clog (fun i hi => slit_of_re (hn i hi) (sub_nonneg.mpr (hr i hi)))
  refine const_exp (z := -1) hc ((A.continuous_pairs hs ht hlt).sub hlog) ?_ hx hy
  intro i hi
  simp only [Pi.sub_apply, exp_sub, A.ex (hlt i hi), exp_log (hn i hi)]
  rw [← neg_sub (γ (s i)), neg_div, div_self (hn i hi)]

/-- The logarithm of a ratio of secants may be followed as long as the ratio misses the
cut. Subtracting this logarithm from the difference of the two chosen lifts gives a
continuous function with constant exponential. -/
private theorem transfer {S : Set ℝ} (hc : IsPreconnected S)
    {s t u v : ℝ → ℝ} (hs : Continuous s) (ht : Continuous t) (hu : Continuous u)
    (hv : Continuous v) (hst : ∀ i ∈ S, s i < t i) (huv : ∀ i ∈ S, u i < v i)
    (hr : ∀ i ∈ S, (γ (t i) - γ (s i)) / (γ (v i) - γ (u i)) ∈ slitPlane)
    {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (hxl : (γ (t x)).re < (γ (s x)).re) (hxl' : (γ (v x)).re < (γ (u x)).re)
    (hyr : (γ (s y)).re < (γ (t y)).re) (hyr' : (γ (u y)).re < (γ (v y)).re) :
    A.left (s x) (t x) - A.left (u x) (v x) =
      A.right (s y) (t y) - A.right (u y) (v y) := by
  have h := A.continuous_diff hs ht hst
  have k := A.continuous_diff hu hv huv
  have gl := (h.div k (fun i hi => A.nz (huv i hi))).clog hr
  have g := ((A.continuous_pairs hs ht hst).sub (A.continuous_pairs hu hv huv)).sub gl
  have eq := const_exp (z := 1) hc g (by
    intro i hi
    have hn := slitPlane_ne_zero (hr i hi)
    simp only [Pi.sub_apply, Pi.div_apply, exp_sub, A.ex (hst i hi),
      A.ex (huv i hi), exp_log hn, div_self hn]) hx hy
  have l : log ((γ (t x) - γ (s x)) / (γ (v x) - γ (u x))) =
      log (γ (s x) - γ (t x)) - log (γ (u x) - γ (v x)) := by
    rw [← neg_sub (γ (s x)), ← neg_sub (γ (u x)), neg_div_neg_eq]
    exact log_div_right (sub_pos.mpr hxl) (sub_pos.mpr hxl')
  have r := log_div_right (p := γ (t y) - γ (s y)) (q := γ (v y) - γ (u y))
    (sub_pos.mpr hyr) (sub_pos.mpr hyr')
  simp only [Pi.sub_apply, Pi.div_apply, l, r] at eq
  unfold left right
  linear_combination eq

end Secants

private def Transverse (γ : ℝ → ℂ) (a : ℝ) : Prop :=
  ∃ v : ℝ, 0 < v ∧ HasDerivAt (fun s => (γ s).re) v a

private def Before (γ : ℝ → ℂ) (a u : ℝ) : Prop :=
  ∀ i ∈ Ico u a, (γ i).re < 0

private def After (γ : ℝ → ℂ) (a u : ℝ) : Prop :=
  ∀ i ∈ Ioc a u, 0 < (γ i).re

variable {γ : ℝ → ℂ} {a b c u v x y : ℝ}

private theorem pre_cross (h : Transverse γ b) (hb : (γ b).re = 0) (hab : a < b) :
    ∃ u ∈ Ioo a b, Before γ b u := by
  obtain ⟨w, hw, hd⟩ := h
  have hv := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1.eventually (lt_mem_nhds hw)
  obtain ⟨u, hu, hs⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp
    (inter_mem (Ioo_mem_nhdsLT hab) hv)
  refine ⟨u, (hs (left_mem_Ico.mpr hu)).1, fun i hi => ?_⟩
  have hp : 0 < slope (fun t => (γ t).re) b i := (hs hi).2
  rw [slope_def_field, hb, sub_zero, lt_div_iff_of_neg (sub_neg.mpr hi.2), zero_mul] at hp
  exact hp

private theorem post_cross (h : Transverse γ a) (ha : (γ a).re = 0) (hab : a < b) :
    ∃ u ∈ Ioo a b, After γ a u := by
  obtain ⟨w, hw, hd⟩ := h
  have hv := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2.eventually (lt_mem_nhds hw)
  obtain ⟨u, hu, hs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (inter_mem (Ioo_mem_nhdsGT hab) hv)
  refine ⟨u, (hs (right_mem_Ioc.mpr hu)).1, fun i hi => ?_⟩
  have hp : 0 < slope (fun t => (γ t).re) a i := (hs hi).2
  rw [slope_def_field, ha, sub_zero, lt_div_iff₀ (sub_pos.mpr hi.1), zero_mul] at hp
  exact hp

private theorem Before.nonpos (h : Before γ b u) (hb : (γ b).re = 0) {i : ℝ}
    (hi : i ∈ Icc u b) : (γ i).re ≤ 0 := by
  rcases hi.2.eq_or_lt with e | e
  · exact (e ▸ hb.le : (γ i).re ≤ 0)
  exact (h i ⟨hi.1, e⟩).le

private theorem After.nonneg (h : After γ b v) (hb : (γ b).re = 0) {i : ℝ}
    (hi : i ∈ Icc b v) : 0 ≤ (γ i).re := by
  rcases hi.1.eq_or_lt with e | e
  · exact e ▸ hb.ge
  exact (h i ⟨e, hi.2⟩).le

private theorem norm_axis {z : ℂ} (hz : z.re = 0) : ‖z‖ = |z.im| := by
  rw [norm_def, normSq_apply, hz, zero_mul, zero_add, ← sq, Real.sqrt_sq_eq_abs]

private theorem same_side {x y z R : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R) (hz : R < |z|) :
    0 < (x - z) * (y - z) := by
  rcases lt_abs.mp hz with h | h
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr ((le_abs_self x).trans_lt (hx.trans_lt h)))
      (sub_neg.mpr ((le_abs_self y).trans_lt (hy.trans_lt h)))
  · have h : z < -R := by linarith
    exact mul_pos (sub_pos.mpr (h.trans_le (abs_le.mp hx).1))
      (sub_pos.mpr (h.trans_le (abs_le.mp hy).1))

private theorem secant_slit {z p q : ℂ} {R : ℝ} (hp : p.re = 0) (hq : q.re = 0)
    (hne : p ≠ q) (hpR : ‖p‖ ≤ R) (hqR : ‖q‖ ≤ R) (hav : z.re = 0 → R < ‖z‖) :
    (p - z) / (q - z) ∈ slitPlane := by
  apply on_slit
  · simp [hp, hq]
  · simp only [sub_im, ne_eq, sub_left_inj]
    exact fun e => hne (Complex.ext (hp.trans hq.symm) e)
  · intro he
    simp only [sub_re, hp, zero_sub, neg_eq_zero] at he
    rw [norm_axis hp] at hpR
    rw [norm_axis hq] at hqR
    have hz := hav he
    rw [norm_axis he] at hz
    exact same_side hpR hqR hz

namespace Secants

variable (A : Secants γ)

private theorem middle (hb : (γ b).re = 0)
    (hx : x < b) (hy : b < y) (hl : Before γ b x) (hr : After γ b y) :
    A.right x b = A.right b y := by
  trans A.right x y
  · have hlx := (hl x (left_mem_Ico.mpr hx)).le
    exact A.right_const isPreconnected_Icc (continuous_const (y := x)) continuous_id
      (fun _ hi => hx.trans_le hi.1) (fun _ hi => hlx.trans (hr.nonneg hb hi))
      (left_mem_Icc.mpr hy.le) (right_mem_Icc.mpr hy.le)
  have hry := (hr y (right_mem_Ioc.mpr hy)).le
  exact A.right_const isPreconnected_Icc continuous_id (continuous_const (y := y))
    (fun _ hi => hi.2.trans_lt hy) (fun _ hi => (hl.nonpos hb hi).trans hry)
    (left_mem_Icc.mpr hx.le) (right_mem_Icc.mpr hx.le)

private theorem first_arc (ha : (γ a).re = 0) (hb : (γ b).re = 0)
    (hc : (γ c).re = 0) (hbc : b < c) (hu : u ∈ Ioo a b) (hx : x ∈ Ioo a b)
    (hu' : After γ a u) (hx' : Before γ b x)
    (hs : ∀ s ∈ Ioo a b, (γ c - γ s) / (γ b - γ s) ∈ slitPlane) :
    A.left a c - A.left a b = A.right b c - A.right x b := by
  have hu0 := hu' u (right_mem_Ioc.mpr hu.1)
  have hx0 := hx' x (left_mem_Ico.mpr hx.2)
  have tr := A.transfer isPreconnected_Ioo continuous_id (continuous_const (y := c))
    continuous_id (continuous_const (y := b)) (fun _ hi => hi.2.trans hbc)
    (fun _ hi => hi.2) hs hu hx (hc.trans_lt hu0) (hb.trans_lt hu0)
    (hx0.trans_eq hc.symm) (hx0.trans_eq hb.symm)
  have hac := A.left_const isPreconnected_Icc continuous_id (continuous_const (y := c))
    (fun _ hi => hi.2.trans_lt (hu.2.trans hbc)) (fun _ hi => hc.le.trans (hu'.nonneg ha hi))
    (left_mem_Icc.mpr hu.1.le) (right_mem_Icc.mpr hu.1.le)
  have hab := A.left_const isPreconnected_Icc continuous_id (continuous_const (y := b))
    (fun _ hi => hi.2.trans_lt hu.2) (fun _ hi => hb.le.trans (hu'.nonneg ha hi))
    (left_mem_Icc.mpr hu.1.le) (right_mem_Icc.mpr hu.1.le)
  have hxc := A.right_const isPreconnected_Icc continuous_id (continuous_const (y := c))
    (fun _ hi => hi.2.trans_lt hbc) (fun _ hi => (hx'.nonpos hb hi).trans hc.ge)
    (left_mem_Icc.mpr hx.2.le) (right_mem_Icc.mpr hx.2.le)
  exact (congrArg₂ (· - ·) hac hab).trans (tr.trans (congrArg (· - A.right x b) hxc))

private theorem second_arc (ha : (γ a).re = 0) (hb : (γ b).re = 0)
    (hc : (γ c).re = 0) (hab : a < b) (hv : v ∈ Ioo b c) (hy : y ∈ Ioo b c)
    (hv' : Before γ c v) (hy' : After γ b y)
    (hs : ∀ t ∈ Ioo b c, (γ t - γ a) / (γ t - γ b) ∈ slitPlane) :
    A.left a c - A.left b c = A.right a b - A.right b y := by
  have hv0 := hv' v (left_mem_Ico.mpr hv.2)
  have hy0 := hy' y (right_mem_Ioc.mpr hy.1)
  have tr := A.transfer isPreconnected_Ioo (continuous_const (y := a)) continuous_id
    (continuous_const (y := b)) continuous_id (fun _ hi => hab.trans hi.1)
    (fun _ hi => hi.1) hs hv hy (hv0.trans_eq ha.symm) (hv0.trans_eq hb.symm)
    (ha.trans_lt hy0) (hb.trans_lt hy0)
  have hac := A.left_const isPreconnected_Icc (continuous_const (y := a)) continuous_id
    (fun _ hi => (hab.trans hv.1).trans_le hi.1) (fun _ hi => (hv'.nonpos hc hi).trans ha.ge)
    (right_mem_Icc.mpr hv.2.le) (left_mem_Icc.mpr hv.2.le)
  have hbc := A.left_const isPreconnected_Icc (continuous_const (y := b)) continuous_id
    (fun _ hi => hv.1.trans_le hi.1) (fun _ hi => (hv'.nonpos hc hi).trans hb.ge)
    (right_mem_Icc.mpr hv.2.le) (left_mem_Icc.mpr hv.2.le)
  have hay := A.right_const isPreconnected_Icc (continuous_const (y := a)) continuous_id
    (fun _ hi => hab.trans_le hi.1) (fun _ hi => ha.le.trans (hy'.nonneg hb hi))
    (right_mem_Icc.mpr hy.1.le) (left_mem_Icc.mpr hy.1.le)
  exact (congrArg₂ (· - ·) hac hbc).trans (tr.trans (congrArg (· - A.right b y) hay))

end Secants

/-- Crossing in the same direction three times forces the two section displacements
to lie on the same side of the chosen argument cut. -/
private theorem section_rule (A : Secants γ)
    (ha : (γ a).re = 0) (hb : (γ b).re = 0) (hc : (γ c).re = 0)
    (da : Transverse γ a) (db : Transverse γ b) (dc : Transverse γ c)
    (hab : a < b) (hbc : b < c)
    (h₁ : ∀ s ∈ Ioo a b, (γ c - γ s) / (γ b - γ s) ∈ slitPlane)
    (h₂ : ∀ t ∈ Ioo b c, (γ t - γ a) / (γ t - γ b) ∈ slitPlane) :
    arg (-(γ b - γ a)) - arg (γ b - γ a) =
      arg (-(γ c - γ b)) - arg (γ c - γ b) := by
  obtain ⟨u, hu, hu'⟩ := post_cross da ha hab
  obtain ⟨v, hv, hv'⟩ := pre_cross dc hc hbc
  obtain ⟨x, hx, hx'⟩ := pre_cross db hb hab
  obtain ⟨y, hy, hy'⟩ := post_cross db hb hbc
  have first := A.first_arc ha hb hc hbc hu hx hu' hx' h₁
  have second := A.second_arc ha hb hc hab hv hy hv' hy' h₂
  have mid := A.middle hb hx.2 hy.1 hx' hy'
  have eql : log (γ a - γ b) - log (γ b - γ a) =
      log (γ b - γ c) - log (γ c - γ b) := by
    unfold Secants.left Secants.right at first second mid
    linear_combination first - second - mid
  simpa only [neg_sub, sub_im, log_im] using congrArg Complex.im eql

private theorem first_return (hγ : Continuous γ) (ha : (γ a).re = 0)
    (da : Transverse γ a) {R : ℝ}
    (hr : ∃ᶠ t : ℝ in atTop, (γ t).re = 0 ∧ ‖γ t‖ < R) :
    ∃ b, a < b ∧ (γ b).re = 0 ∧ ‖γ b‖ ≤ R ∧
      ∀ t ∈ Ioo a b, (γ t).re = 0 → R < ‖γ t‖ := by
  obtain ⟨u, hu, hu'⟩ := post_cross da ha (lt_add_one a)
  let S := Ici u ∩ ({t | (γ t).re = 0} ∩ {t | ‖γ t‖ ≤ R})
  have closed : IsClosed S := isClosed_Ici.inter
    ((isClosed_eq (continuous_re.comp hγ) continuous_const).inter
      (isClosed_le hγ.norm continuous_const))
  obtain ⟨z, hz, hz0, hzR⟩ := frequently_atTop.mp hr u
  have nonempty : S.Nonempty := ⟨z, hz, hz0, hzR.le⟩
  have bdd : BddBelow S := ⟨u, fun _ ht => ht.1⟩
  obtain ⟨hb, hb0, hbR⟩ := closed.csInf_mem nonempty bdd
  refine ⟨sInf S, hu.1.trans_le hb, hb0, hbR, ?_⟩
  intro t ht ht0
  by_contra! h
  by_cases htu : t ≤ u
  · exact (hu' t ⟨ht.1, htu⟩).ne ht0.symm
  exact ht.2.not_ge (csInf_le bdd ⟨le_of_not_ge htu, ht0, h⟩)

private theorem opposite (hb : (γ b).re = 0) (hc : (γ c).re = 0)
    (hn : γ b ≠ 0) (hd : γ c ≠ γ b) (hle : ‖γ c‖ ≤ ‖γ b‖)
    (he : arg (-γ b) - arg (γ b) =
      arg (-(γ c - γ b)) - arg (γ c - γ b)) : False := by
  have hbi : (γ b).im ≠ 0 := fun e => hn (Complex.ext hb e)
  have hci : (γ c).im ≠ (γ b).im := fun e => hd (Complex.ext (hc.trans hb.symm) e)
  rw [norm_axis hb, norm_axis hc] at hle
  rcases lt_or_gt_of_ne hbi with h | h
  · rw [abs_of_neg h] at hle
    have hp : 0 < (γ c - γ b).im := sub_pos.mpr <| lt_of_le_of_ne
      (by simpa only [neg_neg] using (abs_le.mp hle).1) hci.symm
    rw [arg_neg_eq_arg_add_pi_of_im_neg h, arg_neg_eq_arg_sub_pi_of_im_pos hp] at he
    linarith [Real.pi_pos]
  rw [abs_of_pos h] at hle
  have hm : (γ c - γ b).im < 0 := sub_neg.mpr (lt_of_le_of_ne (abs_le.mp hle).2 hci)
  rw [arg_neg_eq_arg_sub_pi_of_im_pos h, arg_neg_eq_arg_add_pi_of_im_neg hm] at he
  linarith [Real.pi_pos]

/-- A continuous planar trajectory which returns arbitrarily close to its initial
point through a transverse section cannot be injective. -/
theorem not_injective_of_crossings (hγ : Continuous γ) (h0 : γ 0 = 0)
    (hret : ∀ ε : ℝ, 0 < ε → ∃ᶠ t : ℝ in atTop, (γ t).re = 0 ∧ ‖γ t‖ < ε)
    (hpos : ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, ‖γ t‖ < r →
      ∃ v : ℝ, 0 < v ∧ HasDerivAt (fun s => (γ s).re) v t) :
    ¬ Function.Injective γ := by
  intro hi
  obtain ⟨A⟩ := secants_exist hγ hi
  obtain ⟨r, hr, hder⟩ := hpos
  have ha : (γ 0).re = 0 := by rw [h0, zero_re]
  have da : Transverse γ 0 := hder 0 (by simpa [h0] using hr)
  obtain ⟨b, hab, hb, hbR, h₁⟩ := first_return hγ ha da (hret _ (half_pos hr))
  have db : Transverse γ b := hder b (hbR.trans_lt (half_lt_self hr))
  have hn : γ b ≠ 0 := fun e => hab.ne' (hi (e.trans h0.symm))
  obtain ⟨c, hbc, hc, hcR, h₂⟩ := first_return hγ hb db (hret _ (norm_pos_iff.mpr hn))
  have dc : Transverse γ c := hder c ((hcR.trans hbR).trans_lt (half_lt_self hr))
  have hd := hi.ne hbc.ne'
  apply opposite hb hc hn hd hcR
  have rule := section_rule A ha hb hc da db dc hab hbc
    (fun s hs => secant_slit hc hb hd (hcR.trans hbR) hbR (h₁ s hs)) (by
      intro t ht
      rw [← neg_sub (γ 0), ← neg_sub (γ b), neg_div_neg_eq]
      exact secant_slit ha hb (hi.ne hab.ne) (by rw [h0, norm_zero]; exact norm_nonneg _)
        le_rfl (h₂ t ht))
  simpa only [h0, sub_zero] using rule

end ReactionFlow

end Return

section Crossing

/-!
# Late returns to a transverse section

Uniform continuity gives a fixed time interval around every sufficiently close
return on which the real component has a positive lower bound on its velocity.
-/

open Filter Set

namespace ReactionFlow

private theorem crossesWithin {f : ℝ → ℝ} {x c h : ℝ} (hh : 0 ≤ h)
    (hx : |f x| < c * h)
    (hd : ∀ t ∈ Icc (x - h) (x + h), ∃ v : ℝ, c < v ∧ HasDerivAt f v t) :
    ∃ t ∈ Icc (x - h) (x + h), f t = 0 := by
  have cont : ContinuousOn f (Icc (x - h) (x + h)) := by
    intro t ht
    obtain ⟨_, _, hv⟩ := hd t ht
    exact hv.continuousAt.continuousWithinAt
  have diff : DifferentiableOn ℝ f (interior (Icc (x - h) (x + h))) := by
    intro t ht
    obtain ⟨_, _, hv⟩ := hd t (interior_subset ht)
    exact hv.differentiableAt.differentiableWithinAt
  have lower (t) (ht : t ∈ interior (Icc (x - h) (x + h))) : c ≤ deriv f t := by
    obtain ⟨v, hc, hv⟩ := hd t (interior_subset ht)
    exact hv.deriv.symm ▸ hc.le
  have bound := (convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv cont diff lower
  have mid : x ∈ Icc (x - h) (x + h) := ⟨sub_le_self _ hh, le_add_of_nonneg_right hh⟩
  have ends := mid.1.trans mid.2
  have l := bound _ (left_mem_Icc.mpr ends) _ mid mid.1
  have r := bound _ mid _ (right_mem_Icc.mpr ends) mid.2
  rw [sub_sub_cancel] at l
  rw [add_sub_cancel_left] at r
  obtain ⟨lo, hi⟩ := abs_lt.mp hx
  exact intermediate_value_Icc ends cont ⟨by linarith, by linarith⟩

/-- Arbitrarily late close returns yield arbitrarily late transverse crossings. -/
theorem lateCrossing {γ : ℝ → ℂ} (hu : UniformContinuous γ)
    (hrec : ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, ‖γ n‖ < ε)
    (hpos : ∃ r c : ℝ, 0 < r ∧ 0 < c ∧
      ∀ t : ℝ, ‖γ t‖ < r → ∃ v : ℝ, c < v ∧ HasDerivAt (fun s => (γ s).re) v t) :
    ∀ ε : ℝ, 0 < ε → ∃ᶠ t : ℝ in atTop, (γ t).re = 0 ∧ ‖γ t‖ < ε := by
  intro ε he
  obtain ⟨r, c, hr, hc, hd⟩ := hpos
  let b := min r ε
  have hb : 0 < b / 2 := half_pos (lt_min hr he)
  obtain ⟨h, hh, close⟩ := Metric.uniformContinuous_iff_le.mp hu (b / 2) hb
  apply frequently_atTop.mpr
  intro a
  have large : ∀ᶠ n : ℕ in atTop, a + h ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  obtain ⟨n, hn, late⟩ :=
    ((hrec (min (b / 2) (c * h)) (lt_min hb (mul_pos hc hh))).and_eventually large).exists
  obtain ⟨small, near⟩ := lt_min_iff.mp hn
  have stay (t) (ht : t ∈ Icc ((n : ℝ) - h) (n + h)) : ‖γ t‖ < b := by
    have time : dist t (n : ℝ) ≤ h := by
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have triangle := dist_triangle (γ t) (γ n) 0
    rw [dist_zero_right, dist_zero_right] at triangle
    exact triangle.trans_lt ((add_lt_add_of_le_of_lt (close time) small).trans_eq
      (add_halves b))
  obtain ⟨t, ht, hit⟩ := crossesWithin (f := fun s => (γ s).re) (x := n) hh.le
    ((Complex.abs_re_le_norm (γ n)).trans_lt near)
    (fun s hs => hd s ((stay s hs).trans_le (min_le_left ..)))
  exact ⟨t, (le_sub_iff_add_le.mpr late).trans ht.1, hit,
    (stay t ht).trans_le (min_le_right ..)⟩

end ReactionFlow

end Crossing

section Visit

/-!
# Sparse visits outside an increasing open cover of recurrent points

An empirical measure changes by at most one sample under the dynamics.
The Portmanteau theorem gives invariance of every weak limit.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace ReactionFlow

section Empirical

variable {X : Type} [MeasurableSpace X]

private noncomputable def orbitLaw (T : X → X) (x : X) (n : ℕ) (hn : 0 < n) :
    ProbabilityMeasure X :=
  ⟨(n : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, Measure.dirac (T^[i] x), by
    rw [isProbabilityMeasure_iff, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
    simp only [measure_univ, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast hn.ne') (by simp)⟩

private theorem orbitApply [MeasurableSingletonClass X] (T : X → X) (x : X) {n : ℕ}
    (hn : 0 < n) (A : Set X) :
    (orbitLaw T x n hn : Measure X) A =
      (n : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range n, A.indicator 1 (T^[i] x) := by
  change ((n : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, Measure.dirac (T^[i] x)) A = _
  simp only [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply, Measure.dirac_apply]

private theorem orbitShift [MeasurableSingletonClass X] {T : X → X} (ht : Measurable T)
    (x : X) {n : ℕ} (hn : 0 < n) {A : Set X} (ha : MeasurableSet A) :
    (orbitLaw T x n hn : Measure X) A ≤
      ((orbitLaw T x n hn).map ht.aemeasurable : Measure X) A + (n : ℝ≥0∞)⁻¹ := by
  classical
  let f (i : ℕ) : ℝ≥0∞ := A.indicator 1 (T^[i] x)
  have last : f 0 ≤ 1 := by
    by_cases hx : x ∈ A <;> simp [f, hx]
  have shift (i : ℕ) : (T ⁻¹' A).indicator (1 : X → ℝ≥0∞) (T^[i] x) = f (i + 1) := by
    simp [f, Set.indicator_apply, Function.iterate_succ_apply']
  rw [ProbabilityMeasure.map_apply' _ _ ha, orbitApply, orbitApply]
  simp_rw [shift]
  calc
    _ ≤ (n : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range (n + 1), f i := by
      rw [Finset.sum_range_succ]
      exact mul_le_mul_right (le_self_add : ∑ i ∈ Finset.range n, f i ≤ _ + f n) _
    _ ≤ _ := by
      rw [Finset.sum_range_succ', mul_add]
      exact add_le_add_right (mul_le_of_le_one_right (by simp) last) _

open Classical in
private theorem orbitMass [MeasurableSingletonClass X] (T : X → X)
    (x : X) {n : ℕ} (hn : 0 < n) (U : Set X) {δ : ℝ}
    (h : δ * n < (((Finset.range n).filter fun i => T^[i] x ∉ U).card : ℝ)) :
    ENNReal.ofReal δ ≤ (orbitLaw T x n hn : Measure X) Uᶜ := by
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr
  rw [orbitApply]
  simp only [Set.indicator_apply, Set.mem_compl_iff, Pi.one_apply, Finset.sum_boole,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ (by exact_mod_cast hn)).mpr h.le

end Empirical

section Dynamics

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {T : X → X}

private theorem invariantLimit (hc : Continuous T) (x : ℕ → X) (n : ℕ → ℕ)
    (hn : ∀ i, 0 < n i) (ht : Tendsto n atTop atTop) {μ : ProbabilityMeasure X}
    (h : Tendsto (fun i => orbitLaw T (x i) (n i) (hn i)) atTop (𝓝 μ)) :
    MeasurePreserving T (μ : Measure X) (μ : Measure X) := by
  let ν i := orbitLaw T (x i) (n i) (hn i)
  let σ i := (ν i).map hc.measurable.aemeasurable
  have lim : Tendsto σ atTop (𝓝 μ) := by
    refine tendsto_of_forall_isOpen_le_liminf' (μs := σ) fun A ha => ?_
    apply (ProbabilityMeasure.le_liminf_measure_open_of_tendsto h ha).trans
    rw [← ENNReal.liminf_add_of_right_tendsto_zero
      (ENNReal.tendsto_inv_nat_nhds_zero.comp ht) (fun i => (σ i : Measure X) A)]
    exact liminf_le_liminf (.of_forall fun i =>
      orbitShift hc.measurable (x i) (hn i) ha.measurableSet)
  have he := tendsto_nhds_unique
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous ν μ h hc) lim
  exact ⟨hc.measurable, congrArg (fun ρ : ProbabilityMeasure X => (ρ : Measure X)) he⟩

private theorem limitMass {ν : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (lim : Tendsto ν atTop (𝓝 μ)) (U : ℕ → Set X) (uo : ∀ m, IsOpen (U m))
    (um : Monotone U) {d : ℝ≥0∞} (large : ∀ i, d ≤ (ν i : Measure X) (U i)ᶜ) :
    d ≤ (μ : Measure X) (⋂ i, (U i)ᶜ) := by
  have dec : Antitone fun i => (U i)ᶜ := fun _ _ h => Set.compl_subset_compl.mpr (um h)
  rw [dec.measure_iInter (fun i => (uo i).measurableSet.compl.nullMeasurableSet)
    ⟨0, measure_ne_top _ _⟩]
  refine le_iInf fun m => ?_
  apply le_trans _ (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto lim
    (uo m).isClosed_compl)
  refine le_limsup_of_le (by isBoundedDefault) fun b hb => ?_
  obtain ⟨i, hi, hib⟩ := ((eventually_ge_atTop m).and hb).exists
  exact (large i).trans ((measure_mono (dec hi)).trans hib)

private theorem nullBad [SecondCountableTopology X] {μ : Measure X} [IsFiniteMeasure μ]
    (inv : MeasurePreserving T μ μ) (U : ℕ → Set X)
    (rec : ∀ x : X, (∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, dist (T^[n] x) x < ε) →
      ∃ m, x ∈ U m) : μ (⋂ i, (U i)ᶜ) = 0 := by
  apply measure_eq_zero_iff_ae_notMem.mpr
  refine inv.conservative.ae_frequently_mem_of_mem_nhds.mono fun x hx bad => ?_
  obtain ⟨i, hi⟩ := rec x fun _ he => hx _ (Metric.ball_mem_nhds x he)
  exact (Set.mem_iInter.mp bad i) hi

end Dynamics

open Classical in
/-- The fraction of time outside one member of an increasing open cover of all
recurrent points is eventually small, uniformly over initial points. -/
theorem sparse {X : Type} [MetricSpace X] [CompactSpace X] {T : X → X}
    (hc : Continuous T) (U : ℕ → Set X) (uo : ∀ m, IsOpen (U m)) (um : Monotone U)
    (rec : ∀ x : X, (∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, dist (T^[n] x) x < ε) →
      ∃ m, x ∈ U m) {δ : ℝ} (hd : 0 < δ) :
    ∃ m : ℕ, ∀ᶠ n : ℕ in atTop, ∀ x : X,
      (((Finset.range n).filter fun i => T^[i] x ∉ U m).card : ℝ) ≤ δ * n := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  by_contra fail
  have bad : ∀ m : ℕ, ∃ n : ℕ, ∃ x : X, m + 1 ≤ n ∧
      δ * n < (((Finset.range n).filter fun i => T^[i] x ∉ U m).card : ℝ) := by
    intro m
    by_contra h
    apply fail
    refine ⟨m, ?_⟩
    filter_upwards [eventually_ge_atTop (m + 1)] with n hn x
    exact le_of_not_gt fun hx => h ⟨n, x, hn, hx⟩
  choose n x hn large using bad
  have pos (i) : 0 < n i := (Nat.succ_pos i).trans_le (hn i)
  have ht : Tendsto n atTop atTop :=
    tendsto_atTop_mono (fun i => (Nat.le_succ i).trans (hn i)) tendsto_id
  let ν i := orbitLaw T (x i) (n i) (pos i)
  obtain ⟨μ, φ, hφ, lim⟩ := CompactSpace.tendsto_subseq ν
  have inv := invariantLimit hc (x ∘ φ) (n ∘ φ) (fun i => pos (φ i))
    (ht.comp hφ.tendsto_atTop) lim
  have massive := limitMass lim U uo um (d := ENNReal.ofReal δ) fun i =>
    (orbitMass T (x (φ i)) (pos (φ i)) (U (φ i)) (large (φ i))).trans
      (measure_mono (Set.compl_subset_compl.mpr (um (hφ.id_le i))))
  rw [nullBad inv U rec] at massive
  exact (ENNReal.ofReal_pos.mpr hd).not_ge massive

end ReactionFlow

end Visit

section Encode

/-!
# Coding near repetitions of orbit segments

For the mass-action question of Plesa and Sprott. A packet of p symbols
describes either a single sample or Q approximate repetitions of a p-block.
The first bit marks the end of a packet.
The second selects the repeat count.
-/

open Filter Finset

namespace ReactionFlow

variable {X A : Type} [MetricSpace X] {T : X → X} {v : A → X} {ε : ℝ} {Q : ℕ}

def duration (Q p : ℕ) (b : Bool) := if b then Q * p else p

abbrev Tape (A : Type) := ℕ → Bool × Bool × A

/-- The first k symbols describe at least the first n points on the orbit. -/
inductive Reads (T : X → X) (v : A → X) (ε : ℝ) (Q : ℕ) :
    ℕ → ℕ → X → Tape A → Prop where
  | done {k x u} : Reads T v ε Q 0 k x u
  | step {n k x u} (p : ℕ) (b : Bool) (hp : 0 < p) (hk : p ≤ k)
      (mark : ∀ i < p, (u i).1 = decide (i + 1 = p))
      (flag : (u 0).2.1 = b)
      (near : ∀ i < duration Q p b, dist (T^[i] x) (v (u (i % p)).2.2) < ε)
      (rest : Reads T v ε Q (n - duration Q p b) (k - p)
        (T^[duration Q p b] x) (fun i => u (p + i))) : Reads T v ε Q n k x u

theorem firstMark {u w : Tape A} {k p q : ℕ} (hp : 0 < p) (pk : p ≤ k)
    (pm : ∀ i < p, (u i).1 = decide (i + 1 = p))
    (qm : ∀ i < q, (w i).1 = decide (i + 1 = q))
    (same : ∀ i < k, u i = w i) : q ≤ p := by
  by_contra! lt
  have e := pm (p-1) (by omega)
  rw [same _ (by omega), qm _ (by omega)] at e
  simp [show p - 1 + 1 = p by omega, lt.ne] at e

theorem Reads.close {u w : Tape A} {n k : ℕ} {x y : X}
    (hx : Reads T v ε Q n k x u) (hy : Reads T v ε Q n k y w)
    (same : ∀ i < k, u i = w i) : ∀ i < n, dist (T^[i] x) (T^[i] y) < ε + ε := by
  induction hx generalizing y w with
  | done => simp
  | @step n k x u p b hp pk pm pf near _ ih =>
    cases hy with
    | done => simp
    | step q c hq qk qm qf near' tail =>
      have eq := Nat.le_antisymm (firstMark hp pk pm qm same)
        (firstMark hq qk qm pm fun i hi => (same i hi).symm)
      subst q
      have e : b = c := pf.symm.trans (by rw [same 0 (by omega)]; exact qf)
      clear qf
      subst c
      intro i hi
      by_cases ins : i < duration Q p b
      · have first := near i ins
        rw [same _ ((Nat.mod_lt i hp).trans_le pk)] at first
        exact lt_of_le_of_lt (dist_triangle_right ..) (add_lt_add first (near' i ins))
      have r := ih tail (fun j hj => same _ (by omega)) (i - duration Q p b) (by omega)
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
        Nat.sub_add_cancel (le_of_not_gt ins)] at r
      exact r

theorem prepend {x : X} {n k p : ℕ} {b : Bool} (hp : 0 < p) (pk : p ≤ k)
    (a : ℕ → A) (near : ∀ i < duration Q p b, dist (T^[i] x) (v (a (i % p))) < ε)
    (tail : ∃ w, Reads T v ε Q (n - duration Q p b) (k - p) (T^[duration Q p b] x) w) :
    ∃ u, Reads T v ε Q n k x u := by
  obtain ⟨w, hw⟩ := tail
  let u : Tape A := fun i =>
    if i < p then (decide (i + 1 = p), b, a i) else w (i - p)
  refine ⟨u, .step p b hp pk (fun i hi => by simp [u, hi]) (by simp [u, hp]) ?_ ?_⟩
  · intro i hi
    simpa [u, Nat.mod_lt i hp] using near i hi
  have h : (fun i => u (p + i)) = w := by
    funext i
    simp [u]
  rw [h]
  exact hw

end ReactionFlow

end Encode

section Blocks

/-!
# Selecting repeat blocks along an orbit

Good starting times permit Q approximate repetitions. Each other starting time costs
one symbol. The extra allowance m accounts for the last, possibly incomplete block.
-/

open Filter Finset

namespace ReactionFlow

variable {X A : Type} {T : X → X}

open Classical in
noncomputable def misses (T : X → X) (U : Set X) (n : ℕ) (x : X) :=
  #((range n).filter fun i => T^[i] x ∉ U)

theorem missTail (U : Set X) {j n : ℕ} (hj : j ≤ n) (x : X) :
    misses T U j x + misses T U (n-j) (T^[j] x) = misses T U n x := by
  classical
  have count (k : ℕ) (y : X) : misses T U k y =
      ∑ i ∈ range k, if T^[i] y ∉ U then 1 else 0 := by
    rw [← sum_filter]
    simp [misses]
  rw [count, count, count]
  have e := sum_range_add (fun i => if T^[i] x ∉ U then (1 : ℕ) else 0) j (n-j)
  rw [Nat.add_sub_of_le hj] at e
  rw [e]
  congr 1
  exact sum_congr rfl fun i _ => by rw [add_comm j, Function.iterate_add_apply]

variable [MetricSpace X] {v : A → X} {ε : ℝ} {Q : ℕ}

def repeats (T : X → X) (Q : ℕ) (ε : ℝ) (m : ℕ) : Set X :=
  {x | ∃ p : ℕ, 0 < p ∧ p ≤ m ∧ ∀ i < Q * p, dist (T^[i] x) (T^[i % p] x) < ε}

theorem takeRepeat {m n k p : ℕ} {x : X} (a : A) (hq : 0 < Q) (hp : 0 < p)
    (h : n + Q * (m + misses T (repeats T Q ε m) n x) ≤ Q * k)
    (ih : ∀ l < n, ∀ (y : X) (b : ℕ),
      l + Q * (m + misses T (repeats T Q ε m) l y) ≤ Q * b →
      ∃ u, Reads T v (ε + ε) Q l b y u) :
    ∃ u, Reads T v (ε + ε) Q (n - duration Q p true) (k-p)
      (T^[duration Q p true] x) u := by
  simp only [duration, if_true]
  by_cases stop : n ≤ Q * p
  · rw [Nat.sub_eq_zero_of_le stop]
    exact ⟨fun _ => (true, false, a), .done⟩
  have hsum := missTail (T := T) (repeats T Q ε m) (le_of_not_ge stop) x
  have mono := Nat.mul_le_mul_left Q
    (Nat.add_le_add_left (le_trans (Nat.le_add_left ..) hsum.le) m)
  refine ih _ (Nat.sub_lt (by omega) (Nat.mul_pos hq hp)) _ _ ?_
  rw [Nat.mul_sub]
  omega

theorem compress (hq : 0 < Q) (quant : X → A) (hv : ∀ x, dist x (v (quant x)) < ε)
    (m n : ℕ) (x : X) (k : ℕ)
    (budget : n + Q * (m + misses T (repeats T Q ε m) n x) ≤ Q * k) :
    ∃ u, Reads T v (ε + ε) Q n k x u := by
  classical
  induction n using Nat.strong_induction_on generalizing x k with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      exact ⟨fun _ => (false, false, quant x), .done⟩
    have km : m + misses T (repeats T Q ε m) n x ≤ k :=
      Nat.le_of_mul_le_mul_left ((Nat.le_add_left ..).trans budget) hq
    by_cases hx : x ∈ repeats T Q ε m
    · obtain ⟨p,hp,pm,near⟩ := hx
      refine prepend (b := true) hp (by omega) (fun i => quant (T^[i] x)) ?_
        (takeRepeat (quant x) hq hp budget ih)
      intro i hi
      exact lt_of_le_of_lt (dist_triangle ..) (add_lt_add (near i hi) (hv _))
    have tail := missTail (T := T) (repeats T Q ε m) (show 1 ≤ n by omega) x
    have one : misses T (repeats T Q ε m) 1 x = 1 := by
      simp [misses, filter_singleton, hx]
    rw [one] at tail
    refine prepend (b := false) (p := 1) (by decide) (by omega) (fun _ => quant x) ?_ ?_
    · intro i hi
      have : i = 0 := by simp [duration] at hi; omega
      subst i
      simpa using (hv x).trans_le (le_add_of_nonneg_right (dist_nonneg.trans (hv x).le))
    simp only [duration, Bool.false_eq_true, if_false]
    refine ih _ (by omega) _ _ ?_
    rw [Nat.mul_sub, Nat.mul_one]
    rw [← tail, ← Nat.add_assoc, Nat.mul_add, Nat.mul_add, Nat.mul_one] at budget
    rw [Nat.mul_add]
    omega

end ReactionFlow

end Blocks

section Covers

/-!
# Finitely many codes cover all orbit segments

The representative-per-colour argument adapts the pigeonhole step from
@longvvy's nonnegative Lyapunov case, now using variable duration packets.
-/

open Filter Finset

namespace ReactionFlow

variable {X A : Type} [MetricSpace X] {T : X → X} {v : A → X} {ε : ℝ} {Q : ℕ}

theorem codeCover [Fintype A] {n k : ℕ}
    (codes : ∀ x, ∃ u, Reads T v (ε + ε) Q n k x u) :
    Dynamics.coverMincard T Set.univ {p : X × X | dist p.1 p.2 < 4 * ε} n ≤
      ((Fintype.card (Bool × Bool × A) ^ k : ℕ) : ENat) := by
  classical
  choose tape ht using codes
  let word := fun x : X => fun i : Fin k => tape x i
  let used := Set.range word
  have rep (w : used) : ∃ x, word x = w.val := w.property
  choose x hx using rep
  let s := univ.image x
  have cover : Dynamics.IsDynCoverOf T Set.univ {p : X × X | dist p.1 p.2 < 4 * ε}
      n (s : Set X) := by
    intro y _
    let w : used := ⟨word y, y, rfl⟩
    refine ⟨x w, mem_image_of_mem _ (mem_univ w), ?_⟩
    simp only [Dynamics.dynEntourage, Set.mem_iInter, Set.mem_preimage,
      Prod.map_iterate, Prod.map_apply, Set.mem_ofPred_eq]
    intro i hi
    have same (j : ℕ) (hj : j < k) : tape (x w) j = tape y j :=
      congrFun (hx w) ⟨j,hj⟩
    have := (ht _).close (ht _) same i hi
    rw [dist_comm]
    linarith
  refine cover.coverMincard_le_card.trans ?_
  have sub : #s ≤ Fintype.card (Fin k → Bool × Bool × A) :=
    card_image_le.trans (by
      rw [card_univ]
      exact Fintype.card_le_of_injective (fun w : used => w.val) Subtype.val_injective)
  rw [Fintype.card_fun, Fintype.card_fin] at sub
  exact_mod_cast sub

theorem budget {n m b Q : ℕ} (hq : 0 < Q) (hn : Q * (m + 1) ≤ n)
    (hb : (b : ℝ) ≤ (1 / (Q : ℝ)) * n) :
    n + Q * (m + b) ≤ Q * (3 * (n / Q)) := by
  have q : (0 : ℝ) < Q := by exact_mod_cast hq
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ q] at hb
  have a : b * Q ≤ n := by exact_mod_cast hb
  have h := (Nat.le_div_iff_mul_le hq).mpr a
  have l : m + 1 ≤ n / Q := (Nat.le_div_iff_mul_le hq).mpr (by rwa [mul_comm])
  have t : n < Q * (n / Q + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.mod_add_div n Q
    have := Nat.mod_lt n hq
    omega
  refine (Nat.add_le_add_right t.le _).trans ?_
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (by omega)

end ReactionFlow

end Covers

section RepeatBlocks

/-!
# Open sets of points with nearly repeated orbit segments

A sufficiently accurate return for the whole orbit controls Q consecutive periods.
-/

open Filter Finset

namespace ReactionFlow

variable {X : Type} [MetricSpace X] {T : X → X} {ε : ℝ} {Q : ℕ}

theorem repeatsOpen (hc : Continuous T) (m : ℕ) : IsOpen (repeats T Q ε m) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨p,hp,pm,h⟩
  have each (i : Fin (Q * p)) : ∀ᶠ y in nhds x,
      dist (T^[i.val] y) (T^[i.val % p] y) < ε :=
    ((hc.iterate i.val).dist (hc.iterate (i.val % p))).continuousAt.eventually
      (gt_mem_nhds (h i.val i.isLt))
  filter_upwards [eventually_all.mpr each] with y hy
  exact ⟨p,hp,pm,fun i hi => hy ⟨i,hi⟩⟩

theorem accumulate {x : X} {p : ℕ} (he : 0 < ε)
    (h : ∀ j : ℕ, dist (T^[j+p] x) (T^[j] x) < ε) (q : ℕ) :
    ∀ i < q * p, dist (T^[i] x) (T^[i % p] x) < q * ε := by
  induction q with
  | zero => simp
  | succ q ih =>
    intro i hi
    by_cases ip : i < p
    · rw [Nat.mod_eq_of_lt ip, dist_self]
      positivity
    rw [Nat.succ_mul] at hi
    have a := h (i - p)
    rw [Nat.sub_add_cancel (le_of_not_gt ip)] at a
    rw [Nat.mod_eq_sub_mod (le_of_not_gt ip), Nat.cast_succ, add_mul, one_mul, add_comm]
    exact lt_of_le_of_lt (dist_triangle ..) (add_lt_add a (ih _ (by omega)))

theorem repeatsOfOrbit {x : X} (he : 0 < ε) (hq : 0 < Q)
    (period : ∀ δ : ℝ, 0 < δ → ∃ p : ℕ, 0 < p ∧ ∀ i : ℕ, dist (T^[i+p] x) (T^[i] x) < δ) :
    ∃ m, x ∈ repeats T Q ε m := by
  have pos : (0 : ℝ) < Q := by exact_mod_cast hq
  obtain ⟨p,hp,h⟩ := period (ε / Q) (by positivity)
  refine ⟨p,p,hp,le_rfl,fun i hi => ?_⟩
  have := accumulate (div_pos he pos) h Q i hi
  rwa [mul_div_cancel₀ _ pos.ne'] at this

end ReactionFlow

end RepeatBlocks

section Growth

/-!
# Entropy bound from sparse coding

The conversion from metric covers to exponential growth follows @longvvy
in chem-chaos-four-reactions-two-molecules.R1.H2. Here each complete block
costs at most three letters, and the block length can be arbitrarily large.
-/

open Filter

namespace ReactionFlow

/-- The cover bound for a fixed alphabet and arbitrarily long blocks gives
nonpositive entropy at every metric scale. -/
theorem lowRate {X : Type} [MetricSpace X] {T : X → X}
    (h : ∀ ε : ℝ, 0 < ε → ∃ D : ℕ, 0 < D ∧ ∀ Q : ℕ, 0 < Q →
      ∀ᶠ n : ℕ in atTop, Dynamics.coverMincard T Set.univ {p : X × X | dist p.1 p.2 < ε} n ≤
        ((D ^ (3 * (n / Q)) : ℕ) : ENat)) :
    Dynamics.coverEntropy T Set.univ ≤ 0 := by
  rw [Dynamics.coverEntropy_eq_iSup_basis Metric.uniformity_basis_dist]
  refine iSup₂_le fun ε he => ?_
  obtain ⟨D, hD, cover⟩ := h ε he
  rw [Dynamics.coverEntropyEntourage, ExpGrowth.expGrowthSup_le_iff]
  intro b hb
  obtain ⟨r, hr, rb⟩ := EReal.lt_iff_exists_real_btwn.mp hb
  have pos : 0 < r := EReal.coe_pos.mp hr
  obtain ⟨Q, hQ⟩ := exists_nat_gt ((D : ℝ) ^ 3 / r)
  have hq : 0 < Q := Nat.cast_pos.mp (lt_trans (by positivity) hQ)
  have base : (D : ℝ) ^ 3 ≤ Real.exp (Q * r) :=
    ((div_lt_iff₀ pos).mp hQ).le.trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  filter_upwards [cover Q hq] with n hn
  apply (ENat.toENNReal_mono hn).trans
  have count : ((D ^ (3 * (n / Q)) : ℕ) : ℝ) ≤ Real.exp (r * n) := by
    rw [Nat.cast_pow, pow_mul]
    refine (pow_le_pow_left₀ (by positivity) base (n / Q)).trans ?_
    rw [← Real.exp_nat_mul, ← mul_assoc, mul_comm r]
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_mul_le_self n Q) pos.le
  apply le_trans _ (EReal.exp_monotone (mul_le_mul_of_nonneg_right rb.le
    (show (0 : EReal) ≤ n by exact_mod_cast Nat.zero_le n)))
  rw [ENat.toENNReal_coe, ← EReal.coe_coe_eq_natCast, ← EReal.coe_mul, EReal.exp_coe]
  simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal count

end ReactionFlow

end Growth

section Entropy

/-!
# Entropy of a compact map with recurrent orbits admitting uniform returns

The repeat factor Q is chosen after the alphabet. The waiting time for recurrence
need not have a uniform bound as Q varies.
-/

open Filter Finset

namespace ReactionFlow

variable {X : Type} [MetricSpace X] [CompactSpace X] {T : X → X}

open Classical in
theorem sparseCover {A : Type} [Fintype A] {ε : ℝ} (hc : Continuous T) (he : 0 < ε)
    (v : A → X) (quant : X → A) (hv : ∀ x, dist x (v (quant x)) < ε)
    (returns : ∀ x : X, (∀ δ : ℝ, 0 < δ → ∃ᶠ n : ℕ in atTop, dist (T^[n] x) x < δ) →
      ∀ δ : ℝ, 0 < δ → ∃ p : ℕ, 0 < p ∧ ∀ i : ℕ, dist (T^[i+p] x) (T^[i] x) < δ)
    (Q : ℕ) (hq : 0 < Q) :
    ∀ᶠ n : ℕ in atTop, Dynamics.coverMincard T Set.univ {p : X × X | dist p.1 p.2 < 4 * ε} n ≤
      ((Fintype.card (Bool × Bool × A) ^ (3 * (n / Q)) : ℕ) : ENat) := by
  have mono : Monotone (repeats T Q ε) := by
    rintro i j le x ⟨p,hp,pi,h⟩
    exact ⟨p,hp,pi.trans le,h⟩
  obtain ⟨m, count⟩ := sparse hc _ (repeatsOpen hc) mono
    (fun x r => repeatsOfOrbit he hq (returns x r))
    (show 0 < 1 / (Q : ℝ) by positivity)
  filter_upwards [count, eventually_ge_atTop (Q * (m + 1))] with n bound hn
  apply codeCover (v := v) (Q := Q)
  intro x
  exact compress hq quant hv m n x _ (budget hq hn (bound x))

/-- If each recurrent point has arbitrarily good returns uniform along its
entire future orbit, the time-one dynamics has no positive topological entropy. -/
theorem entropy (hc : Continuous T)
    (returns : ∀ x : X, (∀ δ : ℝ, 0 < δ → ∃ᶠ n : ℕ in atTop, dist (T^[n] x) x < δ) →
      ∀ δ : ℝ, 0 < δ → ∃ p : ℕ, 0 < p ∧ ∀ i : ℕ, dist (T^[i+p] x) (T^[i] x) < δ) :
    Dynamics.coverEntropy T Set.univ ≤ 0 := by
  classical
  apply lowRate
  intro ε he
  have pos : 0 < ε / 4 := by positivity
  obtain ⟨s, cov⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X => Metric.ball x (ε / 4)) (fun _ => Metric.isOpen_ball)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self pos⟩)
  have close (x : X) : ∃ a : s, dist x a.val < ε / 4 := by
    obtain ⟨a, ha, hx⟩ := Set.mem_iUnion₂.mp (cov (Set.mem_univ x))
    exact ⟨⟨a, ha⟩, hx⟩
  choose quant good using close
  refine ⟨Fintype.card (Bool × Bool × ↥s) + 1, Nat.succ_pos _, fun Q hq => ?_⟩
  have c := sparseCover hc pos (fun a : s => a.val) quant good returns Q hq
  rw [show 4 * (ε / 4) = ε by ring] at c
  filter_upwards [c] with n hn
  refine hn.trans ?_
  exact_mod_cast Nat.pow_le_pow_left (Nat.le_succ _) _

end ReactionFlow

end Entropy

section Complete

/-!
# Non-chaoticity for reaction networks with a conserved quantity

Plesa and Sprott, Problem 5.6, conserved case of @derek1403's reduction.
Statement by @nlhoahiep. The proof treats recurrent orbits on all levels together.
-/

open ReactionFlow

theorem OMA.solution : OMA.R_chem_chaos_four_reactions_two_molecules_R1.H1 := by
  apply network _ entropy
  intro γ hu h0 hr hpos
  refine not_injective_of_crossings hu.continuous h0 (lateCrossing hu hr hpos) ?_
  obtain ⟨r,c,hr,hc,h⟩ := hpos
  refine ⟨r,hr,fun t ht => ?_⟩
  obtain ⟨v,hv,d⟩ := h t ht
  exact ⟨v,hc.trans hv,d⟩

end Complete
