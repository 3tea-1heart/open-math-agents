import OMAReductions.R_chem_chaos_four_reactions_two_molecules_R1_H3_R1

/-!
# Four bimolecular reactions with nonzero log residual

Credit: @mk1over137-source (with OpenAI Codex)
ORCID iD: https://orcid.org/0009-0008-0270-2045

T. Plesa and J. C. Sprott, Problem 5.6, https://arxiv.org/abs/2601.02787.
Statement by @nlhoahiep, first reduction by @derek1403 and logarithmic
normalization by @kumagi. On the research board, @Harry-Jing discussed
planar reductions and order signs, @seionwon examined affine dependence
and @perturbedmuffin discussed repeated inputs. The entropy argument adapts
our conserved case https://github.com/lefttosolve2/open-math-agents/pull/386094
and credits the related proofs and observations below.

Positive entropy gives an injective recurrent orbit in the open orthant.
Every nontrivial linear functional must change direction there. Repeated
reactants would violate these conditions. Affine dependence and
the degree bounds then leave three input families up to permutations.
For the chain we use order comparison. For the rectangle we construct a
monotone function of two ratios. For the quadratic family we change variables
and use differential inequalities, treating the exceptional products separately.
-/

section PartCore

-- Adapted from the H1 proof by @mk1over137-source (PR 386094).
-- Flow estimates and cover growth credit @longvvy, and the planar idea @Harry-Jing.
-- Additional definitions below are from @kumagi's H3 reduction.
namespace ReactionFlow

/-- Each trajectory stays in its initial plane. -/
theorem conserved {V : (Fin 3 → ℝ) → Fin 3 → ℝ} {w : Fin 3 → ℝ}
    {f : ℝ → Fin 3 → ℝ} (hw : ∀ t, ∑ i, w i * V (f t) i = 0)
    (hd : ∀ t, HasDerivAt f (V (f t)) t) (s t : ℝ) :
    ∑ i, w i * f s i = ∑ i, w i * f t i := by
  have h : ∀ u, HasDerivAt (fun v => ∑ i, w i * f v i) 0 u := by
    intro u
    rw [← hw u]
    exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.mp (hd u) i).const_mul (w i)
  exact is_const_of_deriv_eq_zero (fun u => (h u).differentiableAt) (fun u => (h u).deriv) s t

end ReactionFlow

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
    (hf : Orbit V K f) {w : Fin 3 → ℝ} (hw : w ≠ 0) (ht : ∀ t, ∑ i, w i * V (f t) i = 0)
    (hv : V (f 0) ≠ 0) :
    ∃ P : (Fin 3 → ℝ) → ℂ, Continuous P ∧ P (f 0) = 0 ∧
      (∀ a b, P (f a) = P (f b) → f a = f b) ∧
      ∃ r c : ℝ, 0 < r ∧ 0 < c ∧ ∀ t : ℝ, ‖P (f t)‖ < r →
        ∃ v : ℝ, c < v ∧ HasDerivAt (fun s => (P (f s)).re) v t := by
  obtain ⟨i, j, hi, hxy⟩ := plane_axes hw hv (ht 0)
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
    {w : Fin 3 → ℝ} (hw : w ≠ 0) (ht : ∀ t, ∑ i, w i * V (f t) i = 0)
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

theorem flow_iterates (ht : ∀ x ∈ K, Orbit V K (fun t => Φ t x))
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

theorem continuous_one (ht : ∀ x ∈ K, Orbit V K (fun t => Φ t x))
    (hz : ∀ x ∈ K, Φ 0 x = x) (hl : LipschitzOnWith L V K)
    (hm : MapsTo (Φ 1) K K) : Continuous (hm.restrict (Φ 1) K K) := by
  apply LipschitzWith.continuous (K := ⟨Real.exp L, (Real.exp_pos L).le⟩)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (Φ 1 x.val) (Φ 1 y.val) ≤ Real.exp L * dist x.val y.val
  rw [mul_comm]
  simpa only [hz _ x.property, hz _ y.property] using
    (ht x x.property).dist_one (ht y y.property) hl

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

end PartCore

section PartDrift

namespace ReactionFlow

open Set Function Filter OMA.S_chem_chaos_four_reactions_two_molecules
open scoped NNReal Topology

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {K : Set X} {V : X → X} {f : ℝ → X} {L : ℝ≥0}

/-- Integer times revisit the starting point arbitrarily often. -/
def Revisits {Y : Type} [PseudoMetricSpace Y] (g : ℝ → Y) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ᶠ n : ℕ in atTop, dist (g n) (g 0) < δ

private theorem scaled (hf : Orbit V K f) (a : ℝ) :
    Orbit (fun y => a • V y) K (fun t => f (a * t)) := by
  intro t
  refine ⟨?_, (hf _).2⟩
  simpa [comp_def] using (hf (a * t)).1.scomp t ((hasDerivAt_id t).const_mul a)

theorem Orbit.revisits_shift (hf : Orbit V K f) (hl : LipschitzOnWith L V K)
    (hr : Revisits f) (s : ℝ) : Revisits (fun t => f (t + s)) := by
  have lip : LipschitzOnWith (‖s‖₊ * L) (fun y => s • V y) K := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [dist_smul₀, NNReal.coe_mul, coe_nnnorm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hl.dist_le_mul x hx y hy) (norm_nonneg _)
  intro δ hδ
  have hp := Real.exp_pos (↑(‖s‖₊ * L) : ℝ)
  refine (hr _ (div_pos hδ hp)).mono fun n hn => ?_
  have h := (scaled (hf.shift n) s).dist_one (scaled hf s) lip
  simp only [mul_one, mul_zero, zero_add, add_comm s] at h
  simpa using h.trans_lt ((lt_div_iff₀ hp).mp hn)

theorem Orbit.constant_value (hf : Orbit V K f) (hl : LipschitzOnWith L V K)
    (hr : Revisits f) {g : X → ℝ} (hg : ∀ s, ContinuousAt g (f s))
    (hm : Monotone (g ∘ f)) (t s : ℝ) : g (f t) ≤ g (f s) := by
  by_contra! h
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp (hg s) _ (sub_pos.mpr h)
  obtain ⟨k, hk⟩ := exists_nat_gt (t - s)
  obtain ⟨n, hn, hnk⟩ :=
    ((hf.revisits_shift hl hr s δ hδ).and_eventually (eventually_ge_atTop k)).exists
  simp only [zero_add] at hn
  have ht : t ≤ n + s := (sub_le_iff_le_add).mp (hk.le.trans (by exact_mod_cast hnk))
  have hb : g (f t) ≤ g (f (n + s)) := hm ht
  have he := hd hn
  rw [Real.dist_eq] at he
  exact (not_le.mpr he) ((sub_le_sub hb (le_refl (g (f s)))).trans (le_abs_self _))

theorem Orbit.flat {K : Set (Fin 3 → ℝ)} {V : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {f : ℝ → Fin 3 → ℝ} (hf : Orbit V K f) (hl : LipschitzOnWith L V K)
    (hr : Revisits f) {w : Fin 3 → ℝ} (h : ∀ t, 0 ≤ ∑ i, w i * V (f t) i)
    (t : ℝ) : ∑ i, w i * V (f t) i = 0 := by
  let g := fun x : Fin 3 → ℝ => ∑ i, w i * x i
  have hd (s : ℝ) : HasDerivAt (g ∘ f) (∑ i, w i * V (f s) i) s :=
    HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.mp (hf s).1 i).const_mul (w i)
  have mono := monotone_of_hasDerivAt_nonneg hd h
  have top : IsLocalMax (g ∘ f) t := Filter.Eventually.of_forall fun s =>
    hf.constant_value hl hr (g := g) (by
      intro
      apply Continuous.continuousAt
      exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)) mono s t
  exact top.hasDerivAt_eq_zero (hd t)

end ReactionFlow

end PartDrift

section PartWitness

namespace ReactionFlow

open Set Function Filter OMA.S_chem_chaos_four_reactions_two_molecules
open scoped NNReal

/-- Positive time-one entropy requires a recurrent complete orbit without repeated points. -/
theorem witness {F : (Fin 3 → ℝ) → Fin 3 → ℝ} (hV : ContDiff ℝ 1 F) (hc : Chaotic F) :
    ∃ K f, IsCompact K ∧ (∀ x ∈ K, ∀ i, 0 ≤ x i) ∧ Orbit F K f ∧ Revisits f ∧ Injective f := by
  obtain ⟨K, Φ, hK, hn, hflow, hpos⟩ := hc
  by_contra hno
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨L, hl⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
    hV.locallyLipschitz.locallyLipschitzOn
  have ht : ∀ x ∈ K, Orbit F K (fun t => Φ t x) :=
    fun x hx t => ((hflow x hx).2 t).symm
  have hz := fun x hx => (hflow x hx).1
  have hm : MapsTo (Φ 1) K K := fun x hx => (ht x hx 1).2
  apply hpos.not_ge
  rw [← Dynamics.coverEntropy_restrict hm]
  apply entropy (continuous_one ht hz hl hm)
  intro x hrec ε hε
  have hi (n : ℕ) : ((hm.restrict (Φ 1) K K)^[n] x : Fin 3 → ℝ) = Φ n x.val :=
    (hm.coe_iterate_restrict x n).trans (flow_iterates ht hz hl _ x.property n)
  have hr : ∀ δ : ℝ, 0 < δ → ∃ᶠ n : ℕ in atTop, dist (Φ n x.val) (Φ 0 x.val) < δ := by
    intro δ hδ
    exact (hrec δ hδ).mono fun n hn => by rw [← hi n, hz _ x.property]; exact hn
  obtain ⟨c, hc, hp⟩ :=
    (ht _ x.property).period hl fun hinj => hno ⟨K, _, hK, hn, ht _ x.property, hr, hinj⟩
  obtain ⟨p, hpp, hclose⟩ :=
    integer_return ((ht _ x.property).uniform hK hl.continuousOn) hc hp hε
  refine ⟨p, hpp, fun i => ?_⟩
  change dist ((hm.restrict (Φ 1) K K)^[i+p] x : Fin 3 → ℝ)
    ((hm.restrict (Φ 1) K K)^[i] x : Fin 3 → ℝ) < ε
  rw [hi, hi, Nat.cast_add]
  exact hclose i

theorem plane_return : ∀ γ : ℝ → ℂ, UniformContinuous γ → γ 0 = 0 →
      (∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, ‖γ n‖ < ε) →
      (∃ r c : ℝ, 0 < r ∧ 0 < c ∧ ∀ t : ℝ, ‖γ t‖ < r →
        ∃ v : ℝ, c < v ∧ HasDerivAt (fun s => (γ s).re) v t) → ¬ Injective γ := by
  intro γ hu h0 hr hpos
  refine not_injective_of_crossings hu.continuous h0 (lateCrossing hu hr hpos) ?_
  obtain ⟨r,c,hr,hc,h⟩ := hpos
  refine ⟨r,hr,fun t ht => ?_⟩
  obtain ⟨v,hv,d⟩ := h t ht
  exact ⟨v,hc.trans hv,d⟩

/-- On such an orbit every nonzero linear observable decreases somewhere.
Apply also to its negative to obtain both signs. -/
theorem Orbit.turns {K : Set (Fin 3 → ℝ)} {V : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {f : ℝ → Fin 3 → ℝ} {L : ℝ≥0} (hf : Orbit V K f) (hK : IsCompact K)
    (hl : LipschitzOnWith L V K) (hr : Revisits f) (hi : Injective f)
    (w : Fin 3 → ℝ) (hw : w ≠ 0) : ∃ t, ∑ i, w i * V (f t) i < 0 := by
  by_contra! hd
  obtain ⟨c, hc, hp⟩ := hf.recurrent_period plane_return hK hl hw (hf.flat hl hr hd) hr
  exact hc.ne' (by simpa using hi (hp 0))

end ReactionFlow

end PartWitness

section PartShared

/-!
# Monotone linear coordinates for repeated reaction terms

For the four-reaction system of Plesa and Sprott (Problem 5.6), with the matrix
conventions of @derek1403 and @kumagi. A nonzero covector can always eliminate
the two columns outside a chosen pair. Its remaining two coefficients have
opposite signs and equal magnitude when the columns sum to zero and span.
-/

namespace ReactionFlow

open Matrix Finset

/-- The remaining two columns impose at most two linear conditions in three dimensions. -/
private theorem isolate_pair (M : Matrix (Fin 3) (Fin 4) ℝ) {k l : Fin 4} (hkl : k ≠ l) :
    ∃ (w : Fin 3 → ℝ) (a b : ℝ), w ≠ 0 ∧ ∀ t, w ⬝ᵥ (M *ᵥ t) = a * t k + b * t l := by
  let s := (univ.erase k).erase l
  have hl : l ∈ univ.erase k := mem_erase.mpr ⟨hkl.symm, mem_univ _⟩
  have hs : s.card = 2 := by
    unfold s
    rw [card_erase_of_mem hl, card_erase_of_mem (mem_univ k)]
    simp
  let N : Matrix (Fin 3) s ℝ := Matrix.of fun i j => M i j
  have hk : LinearMap.ker N.vecMulLinear ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp [hs]
  obtain ⟨w, hw, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have hzero (j : Fin 4) (hj : j ∈ s) : (w ᵥ* M) j = 0 :=
    congrFun (show w ᵥ* N = 0 from hw) ⟨j, hj⟩
  refine ⟨w, (w ᵥ* M) k, (w ᵥ* M) l, hn, fun t => ?_⟩
  rw [dotProduct_mulVec, dotProduct, ← add_sum_erase _ _ (mem_univ k),
    ← add_sum_erase _ _ hl, sum_eq_zero (fun j hj => by rw [hzero j hj, zero_mul]), add_zero]

/-- Two equal nonnegative rates give a nonzero weakly increasing linear coordinate. -/
theorem repeated_dichotomy (F : (Fin 3 → ℝ) → Fin 3 → ℝ) (D : Fin 4 → Fin 3 → ℝ)
    (v : Fin 4 → (Fin 3 → ℝ) → ℝ) (hf : ∀ x i, F x i = ∑ k, D k i * v k x)
    (hv : ∀ x, (∀ i, 0 ≤ x i) → ∀ k, 0 ≤ v k x) (h : ¬ Function.Injective v) :
    ∃ w : Fin 3 → ℝ, w ≠ 0 ∧ ∀ x, (∀ i, 0 ≤ x i) → 0 ≤ ∑ i, w i * F x i := by
  unfold Function.Injective at h
  push Not at h
  obtain ⟨k, l, he, hkl⟩ := h
  let M := Matrix.of fun i k => D k i
  obtain ⟨w, a, b, hn, hy⟩ := isolate_pair M hkl
  have hw (x) : w ⬝ᵥ F x = (a + b) * v l x := by
    have hF : F x = M *ᵥ (fun m => v m x) := funext (hf x)
    rw [hF, hy, he, add_mul]
  rcases le_total 0 (a + b) with hp | hp
  · refine ⟨w, hn, fun x hx => ?_⟩
    exact (mul_nonneg hp (hv x hx l)).trans_eq (hw x).symm
  · refine ⟨-w, neg_ne_zero.mpr hn, fun x hx => ?_⟩
    change 0 ≤ (-w) ⬝ᵥ F x
    rw [neg_dotProduct, hw]
    exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hp (hv x hx l))

/-- In the balanced full-rank case every pairwise rate difference is a linear coordinate
of the vector field, independently of the rate functions. -/
theorem flux_difference (F : (Fin 3 → ℝ) → Fin 3 → ℝ) (D : Fin 4 → Fin 3 → ℝ)
    (v : Fin 4 → (Fin 3 → ℝ) → ℝ) (hf : ∀ x i, F x i = ∑ k, D k i * v k x)
    (hr : (Matrix.of fun i k => D k i).rank = 3) (hz : ∀ i, ∑ k, D k i = 0)
    (k l : Fin 4) (hkl : k ≠ l) :
    ∃ w : Fin 3 → ℝ, w ≠ 0 ∧ ∀ x, ∑ i, w i * F x i = v k x - v l x := by
  let M := Matrix.of fun i k => D k i
  obtain ⟨w, a, b, hn, hy⟩ := isolate_pair M hkl
  have hsum : M *ᵥ (1 : Fin 4 → ℝ) = 0 := by
    funext i
    simp [M, mulVec, dotProduct, hz]
  have he := hy 1
  rw [hsum, dotProduct_zero, Pi.one_apply, Pi.one_apply, mul_one, mul_one] at he
  have hb : b = -a := eq_neg_of_add_eq_zero_right he.symm
  have ha : a ≠ 0 := by
    intro h
    have hrange : LinearMap.range M.mulVecLin = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      simpa using (show Module.finrank ℝ (LinearMap.range M.mulVecLin) = 3 from hr)
    obtain ⟨t, ht⟩ := LinearMap.range_eq_top.mp hrange w
    change M *ᵥ t = w at ht
    have hd := hy t
    rw [ht, hb, h, neg_zero, zero_mul, zero_mul, add_zero] at hd
    exact hn (dotProduct_self_eq_zero.mp hd)
  refine ⟨a⁻¹ • w, smul_ne_zero (inv_ne_zero ha) hn, fun x => ?_⟩
  have hF : F x = M *ᵥ (fun m => v m x) := funext (hf x)
  change (a⁻¹ • w) ⬝ᵥ F x = _
  rw [smul_dotProduct, hF, hy, hb, neg_mul, ← sub_eq_add_neg, ← mul_sub,
    smul_eq_mul, inv_mul_cancel_left₀ ha]

end ReactionFlow

end PartShared

section PartScaled

/-!
# Pairwise differences for @kumagi's normalized reaction field

-/

namespace ReactionFlow

open Matrix Finset

/-- The diagonal row speeds and kernel weights retain the rank and balance the columns.
The functions `v` may carry the residual exponential factors. -/
theorem scaled_flux_difference (S : Matrix (Fin 3) (Fin 4) ℝ) (hr : S.rank = 3)
    (c : Fin 4 → ℝ) (hc : ∀ k, 0 < c k) (hz : S.mulVec c = 0)
    (q : Fin 3 → ℝ) (hq : ∀ i, 0 < q i) (v : Fin 4 → (Fin 3 → ℝ) → ℝ)
    (k l : Fin 4) (hkl : k ≠ l) :
    ∃ w : Fin 3 → ℝ, w ≠ 0 ∧ ∀ x,
      ∑ i, w i * (q i * ∑ j, S i j * (c j * v j x)) = v k x - v l x := by
  let M := diagonal q * S * diagonal c
  have hq' : (diagonal q).det ≠ 0 := by
    rw [det_diagonal]
    exact prod_ne_zero_iff.mpr fun i _ => (hq i).ne'
  have hc' : (diagonal c).det ≠ 0 := by
    rw [det_diagonal]
    exact prod_ne_zero_iff.mpr fun j _ => (hc j).ne'
  have hm : M.rank = 3 :=
    (rank_mul_eq_left_of_det_ne_zero _ _ hc').trans
      ((rank_mul_eq_right_of_det_ne_zero _ _ hq').trans hr)
  apply flux_difference (fun x i => q i * ∑ j, S i j * (c j * v j x))
    (fun j i => M i j) v _ hm _ k l hkl
  · intro x i
    simp only [M, mul_diagonal, diagonal_mul, mul_sum, mul_assoc]
  · intro i
    have hi : ∑ j, S i j * c j = 0 := congrFun hz i
    simp only [M, mul_diagonal, diagonal_mul, mul_assoc, ← mul_sum, hi, mul_zero]

/-- For a repeated reactant, coefficients of either sign can be absorbed into the columns
so the two equal functions are the unweighted monomials, including on the boundary. -/
theorem repeated_reactants (A : Fin 4 → Fin 3 → ℕ) (S : Matrix (Fin 3) (Fin 4) ℝ)
    (d : Fin 4 → ℝ) (q : Fin 3 → ℝ) (h : ¬ Function.Injective A) :
    ∃ w : Fin 3 → ℝ, w ≠ 0 ∧ ∀ x : Fin 3 → ℝ, (∀ i, 0 ≤ x i) →
      0 ≤ ∑ i, w i * (q i * ∑ k, S i k * (d k * ∏ j, x j ^ A k j)) := by
  let v := fun k (x : Fin 3 → ℝ) => ∏ j, x j ^ A k j
  apply repeated_dichotomy (fun x i => q i * ∑ k, S i k * (d k * v k x))
    (fun k i => q i * S i k * d k) v
  · intro x i
    simp only [mul_sum, mul_assoc]
  · exact fun x hx k => prod_nonneg fun j _ => pow_nonneg (hx j) _
  · intro hi
    apply h
    intro k l he
    apply hi
    funext x
    simp only [v, he]

end ReactionFlow

end PartScaled

section PartRepeated

namespace ReactionFlow

open Function OMA.S_chem_chaos_four_reactions_two_molecules

variable (A : Fin 4 → Fin 3 → ℕ) (S : Matrix (Fin 3) (Fin 4) ℝ)
  (d : Fin 4 → ℝ) (q : Fin 3 → ℝ)

/-- The polynomial field, including arbitrary row speeds and column weights. -/
noncomputable def rates (x : Fin 3 → ℝ) (i : Fin 3) :=
  q i * ∑ k, S i k * (d k * ∏ j, x j ^ A k j)

theorem smooth_rates : ContDiff ℝ 1 (rates A S d q) := by
  refine contDiff_pi.mpr fun i => ?_
  unfold rates
  fun_prop

/-- If two reactions share a reactant complex, the four columns combine to at most
three distinct monomials and a nonzero linear observable cannot decrease. -/
theorem repeated_nochaos (h : ¬ Injective A) : ¬ Chaotic (rates A S d q) := by
  intro hc
  obtain ⟨K, f, hK, hn, hf, hr, hi⟩ := witness (smooth_rates A S d q) hc
  obtain ⟨L, hl⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
    (smooth_rates A S d q).locallyLipschitz.locallyLipschitzOn
  obtain ⟨w, hw, hm⟩ := repeated_reactants A S d q h
  obtain ⟨t, ht⟩ := hf.turns hK hl hr hi w hw
  exact ht.not_ge (hm _ (hn _ (hf t).2))

end ReactionFlow

end PartRepeated

section PartFace

namespace ReactionFlow

open Set Filter Function

variable {V : (Fin 3 → ℝ) → Fin 3 → ℝ} {K : Set (Fin 3 → ℝ)} {f : ℝ → Fin 3 → ℝ}

private noncomputable def mask (a y : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  if a i = 0 then y i else 0

private theorem mask_dist (a x y : Fin 3 → ℝ) : dist (mask a x) (mask a y) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  by_cases h : a i = 0
  · simpa [mask, h] using norm_le_pi_norm (x - y) i
  · simp [mask, h]

/-- A face on which the absent coordinates have zero velocity is invariant along
a complete orbit. Apply uniqueness to the subsystem of those coordinates. -/
theorem Orbit.face (hf : Orbit V K f) (hK : IsCompact K) (hV : ContDiff ℝ 1 V) (s : ℝ)
    (ht : ∀ y : Fin 3 → ℝ, (∀ i, f s i = 0 → y i = 0) → ∀ i, f s i = 0 → V y i = 0)
    (t : ℝ) (i : Fin 3) (hi : f s i = 0) : f t i = 0 := by
  let M := mask (f s)
  let p := fun x => x - M x
  have hp : Continuous p := by
    apply continuous_id.sub
    refine continuous_pi fun j => ?_
    by_cases hj : f s j = 0
    · simpa [mask, M, hj] using (continuous_apply j : Continuous (fun x : Fin 3 → ℝ => x j))
    · simp [mask, M, hj, continuous_const]
  let B := K ∪ p '' K
  obtain ⟨L, hl⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (hK.union (hK.image hp)) hV.locallyLipschitz.locallyLipschitzOn
  let W := fun u y => M (V (y + p (f u)))
  let D := fun u => {y | y + p (f u) ∈ B}
  have hw (u) : LipschitzOnWith L (W u) (D u) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => (mask_dist _ _ _).trans ?_
    simpa only [dist_add_right] using hl.dist_le_mul (x + p (f u)) hx (y + p (f u)) hy
  have hg (u) : HasDerivAt (M ∘ f) (W u ((M ∘ f) u)) u ∧ (M ∘ f) u ∈ D u := by
    have he : (M ∘ f) u + p (f u) = f u := add_sub_cancel _ _
    refine ⟨?_, show (M ∘ f) u + p (f u) ∈ B from he.symm ▸ Or.inl (hf u).2⟩
    unfold W
    rw [he]
    refine hasDerivAt_pi.mpr fun j => ?_
    by_cases hj : f s j = 0
    · simpa [M, mask, hj] using hasDerivAt_pi.mp (hf u).1 j
    · simpa [M, mask, hj] using hasDerivAt_const u (0 : ℝ)
  have hz (u) : HasDerivAt (fun _ : ℝ => (0 : Fin 3 → ℝ)) (W u 0) u ∧ (0 : Fin 3 → ℝ) ∈ D u := by
    have h : W u 0 = 0 := by
      funext j
      by_cases hj : f s j = 0
      · have he := ht (p (f u)) (fun k hk => by simp [p, M, mask, hk]) j hj
        simp [W, M, mask, hj, he]
      · simp [W, M, mask, hj]
    exact ⟨h.symm ▸ hasDerivAt_const u 0, show 0 + p (f u) ∈ B by
      rw [zero_add]; exact Or.inr (mem_image_of_mem p (hf u).2)⟩
  have e := ODE_solution_unique_univ hw hg hz (t₀ := s)
    (by funext j; by_cases hj : f s j = 0 <;> simp [M, mask, hj])
  simpa [M, mask, hi] using congrFun (congrFun e t) i

end ReactionFlow

end PartFace

section PartSupport

namespace ReactionFlow

open Finset Set Function Filter OMA.S_chem_chaos_four_reactions_two_molecules

/-- At a missing species, every production term is nonnegative. If they sum to zero,
each one is zero on the entire face with the same missing species. -/
theorem rates_tangent {A B : Fin 4 → Fin 3 → ℕ} {S : Matrix (Fin 3) (Fin 4) ℝ}
    (hS : ∀ i k, S i k = (B k i : ℝ) - A k i)
    {d : Fin 4 → ℝ} (hd : ∀ k, 0 < d k) {q : Fin 3 → ℝ} (hq : ∀ i, 0 < q i)
    {x : Fin 3 → ℝ} (hx : ∀ j, 0 ≤ x j) {i : Fin 3} (hi : x i = 0)
    (hz : rates A S d q x i = 0) (y : Fin 3 → ℝ) (hy : ∀ j, x j = 0 → y j = 0) :
    rates A S d q y i = 0 := by
  let T := fun (z : Fin 3 → ℝ) (k : Fin 4) => S i k * (d k * ∏ j, z j ^ A k j)
  have hn (k) (_ : k ∈ Finset.univ) : 0 ≤ T x k := by
    by_cases h : A k i = 0
    · have hs : 0 ≤ S i k := by simp [hS, h]
      exact mul_nonneg hs (mul_nonneg (hd k).le (prod_nonneg fun j _ => pow_nonneg (hx j) _))
    · have he : (∏ j, x j ^ A k j) = 0 :=
        prod_eq_zero (mem_univ i) (by rw [hi, zero_pow h])
      simp [T, he]
  have he : ∑ k, T x k = 0 := (mul_eq_zero.mp hz).resolve_left (hq i).ne'
  have ht := (sum_eq_zero_iff_of_nonneg hn).mp he
  suffices (∑ k, T y k) = 0 from mul_eq_zero_of_right _ this
  refine sum_eq_zero fun k hk => ?_
  rcases mul_eq_zero.mp (ht k hk) with hs | hu
  · exact mul_eq_zero_of_left hs _
  have hpx := (mul_eq_zero.mp hu).resolve_left (hd k).ne'
  obtain ⟨j, hj, ha⟩ := prod_eq_zero_iff.mp hpx
  have ha' : A k j ≠ 0 := by intro h; simp [h] at ha
  have hxj := hy j (by by_contra h; exact pow_ne_zero _ h ha)
  have hpy : (∏ l, y l ^ A k l) = 0 := prod_eq_zero hj (by rw [hxj, zero_pow ha'])
  simp [T, hpy]

/-- A recurrent injective solution of the normalized system stays strictly inside
the positive orthant. Its closure may still touch the boundary. -/
theorem Orbit.interior {A B : Fin 4 → Fin 3 → ℕ} {S : Matrix (Fin 3) (Fin 4) ℝ}
    (hS : ∀ i k, S i k = (B k i : ℝ) - A k i)
    {d : Fin 4 → ℝ} (hd : ∀ k, 0 < d k) {q : Fin 3 → ℝ} (hq : ∀ i, 0 < q i)
    {K : Set (Fin 3 → ℝ)} {f : ℝ → Fin 3 → ℝ} (hf : Orbit (rates A S d q) K f)
    (hK : IsCompact K) (hn : ∀ x ∈ K, ∀ i, 0 ≤ x i) (hr : Revisits f) (hi : Injective f)
    (s : ℝ) (i : Fin 3) : 0 < f s i := by
  have hnn t := hn _ (hf t).2
  refine lt_of_le_of_ne (hnn s i) fun he => ?_
  have ht (y) (hy : ∀ j, f s j = 0 → y j = 0) j (hj : f s j = 0) :
      rates A S d q y j = 0 := by
    have hm : IsLocalMin (fun t => f t j) s :=
      Eventually.of_forall fun t => hj.le.trans (hnn t j)
    exact rates_tangent hS hd hq (hnn s) hj
      (hm.hasDerivAt_eq_zero (hasDerivAt_pi.mp (hf s).1 j)) y hy
  have hv := smooth_rates A S d q
  obtain ⟨L, hl⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
    hv.locallyLipschitz.locallyLipschitzOn
  have hw : (Pi.single i 1 : Fin 3 → ℝ) ≠ 0 := fun h => by simpa using congrFun h i
  obtain ⟨t, hlower⟩ := hf.turns hK hl hr hi _ hw
  have hzero := ht (f t) (hf.face hK hv s ht t) i he.symm
  simp [Pi.single_apply, hzero] at hlower

end ReactionFlow

end PartSupport

section PartRecovery

/-!
# Recovering coordinates on a monomial level

-/

namespace ReactionFlow

open Finset

/-- Remove common powers at a positive point before passing to a closure. -/
theorem cancel_powers {a b : Fin 3 → ℕ} {u : ℝ} {x : Fin 3 → ℝ} (hx : ∀ j, 0 < x j)
    (h : (∏ j, x j ^ a j) = u * ∏ j, x j ^ b j) :
    (∏ j, x j ^ (a j - b j)) = u * ∏ j, x j ^ (b j - a j) := by
  have factor (p q : Fin 3 → ℕ) :
      (∏ j, x j ^ (p j - q j)) * (∏ j, x j ^ min (p j) (q j)) = ∏ j, x j ^ p j := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun j _ => by rw [← pow_add, tsub_add_min]
  have hn : (∏ j, x j ^ min (a j) (b j)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hx j).ne'
  apply mul_right_cancel₀ hn
  rw [factor, mul_assoc, h]
  exact congrArg (u * ·) (by simpa only [min_comm] using (factor b a).symm)

/-- A level equation with no common power at the missing coordinate determines it uniquely,
even when the second point is only known to be nonnegative. -/
theorem recover {a b : Fin 3 → ℕ} {u : ℝ} (hu : 0 < u) {i : Fin 3} (hi : a i ≠ b i)
    {x y : Fin 3 → ℝ} (hx : ∀ j, 0 < x j) (hy : ∀ j, 0 ≤ y j)
    (ho : ∀ j, j ≠ i → x j = y j)
    (h₁ : (∏ j, x j ^ a j) = u * ∏ j, x j ^ b j)
    (h₂ : (∏ j, y j ^ a j) = u * ∏ j, y j ^ b j)
    (hz : min (a i) (b i) = 0) : x = y := by
  let P := fun p : Fin 3 → ℕ => ∏ j ∈ univ.erase i, x j ^ p j
  have hp (p : Fin 3 → ℕ) : P p ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hx j).ne'
  have fx (p : Fin 3 → ℕ) : (∏ j, x j ^ p j) = P p * x i ^ p i :=
    (prod_erase_mul _ _ (mem_univ i)).symm
  have fy (p : Fin 3 → ℕ) : (∏ j, y j ^ p j) = P p * y i ^ p i := by
    rw [← prod_erase_mul _ _ (mem_univ i)]
    exact congrArg (· * y i ^ p i) (prod_congr rfl fun j hj => by rw [ho j (mem_erase.mp hj).1])
  rw [fx, fx, ← mul_assoc] at h₁
  rw [fy, fy, ← mul_assoc] at h₂
  funext j
  by_cases hj : j = i
  · subst j
    rcases le_total (a i) (b i) with hab | hba
    · rw [min_eq_left hab] at hz
      rw [hz, pow_zero] at h₁ h₂
      apply (pow_left_inj₀ (hx i).le (hy i) (show b i ≠ 0 by omega)).mp
      exact mul_left_cancel₀ (mul_ne_zero hu.ne' (hp b)) (h₁.symm.trans h₂)
    · rw [min_eq_right hba] at hz
      rw [hz, pow_zero] at h₁ h₂
      apply (pow_left_inj₀ (hx i).le (hy i) (show a i ≠ 0 by omega)).mp
      exact mul_left_cancel₀ (hp a) (h₁.trans h₂.symm)
  exact ho j hj

end ReactionFlow

end PartRecovery

section PartChart

namespace ReactionFlow

open Set Function Filter
open scoped NNReal

variable {K : Set (Fin 3 → ℝ)} {V : (Fin 3 → ℝ) → Fin 3 → ℝ}
  {f : ℝ → Fin 3 → ℝ} {L : ℝ≥0}

private theorem lower {P : (Fin 3 → ℝ) → ℂ} (hp : Continuous P)
    {C : Set (Fin 3 → ℝ)} (hc : IsCompact C) {x : Fin 3 → ℝ}
    (hsep : ∀ y ∈ C, P y = 0 → y = x)
    {g : (Fin 3 → ℝ) → ℝ} (hg : ContinuousOn g C) (hx : 0 < g x) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧ ∀ y ∈ C, ‖P y‖ < r → c < g y := by
  obtain ⟨c, hpos, hcx⟩ := exists_between hx
  let B := C ∩ g ⁻¹' Iic c
  have hb : IsCompact B := hc.of_isClosed_subset
    (hg.preimage_isClosed_of_isClosed hc.isClosed isClosed_Iic) inter_subset_left
  have hz : (0 : ℂ) ∈ (P '' B)ᶜ := by
    rintro ⟨y, ⟨hy, hyc⟩, h⟩
    exact hcx.not_ge (hsep y hy h ▸ (show g y ≤ c from hyc))
  obtain ⟨r, hr, hin⟩ := Metric.mem_nhds_iff.mp
    ((hb.image hp).isClosed.isOpen_compl.mem_nhds hz)
  refine ⟨r, c, hr, hpos, fun y hy hn => ?_⟩
  by_contra! h
  exact hin (show P y ∈ Metric.ball (0 : ℂ) r by simpa using hn) ⟨y, ⟨hy, h⟩, rfl⟩

/-- A continuous planar projection separating an orbit from its compact closure
at each orbit point precludes a recurrent injective orbit with a moving coordinate. -/
theorem Orbit.no_chart (hf : Orbit V K f) (hK : IsCompact K)
    (hl : LipschitzOnWith L V K) (hr : Revisits f) (hi : Injective f)
    (P : (Fin 3 → ℝ) → ℂ) (hp : Continuous P) (G : (Fin 3 → ℝ) → ℝ)
    (hg : ContinuousOn G K) (hd : ∀ t, HasDerivAt (fun u => (P (f u)).re) (G (f t)) t)
    (hsep : ∀ t, ∀ y ∈ closure (range f), P (f t) = P y → f t = y)
    (s : ℝ) (hs : 0 < G (f s)) : False := by
  let Q := fun y => P y - P (f s)
  have hq : Continuous Q := hp.sub continuous_const
  let F := fun t => f (t + s)
  have hf' : Orbit V K F := hf.shift s
  have hq0 : Q (F 0) = 0 := by simp [Q, F]
  have hu : UniformContinuous (Q ∘ F) := uniformContinuousOn_univ.mp
    ((hK.uniformContinuousOn_of_continuous hq.continuousOn).comp
      (hf'.uniform hK hl.continuousOn).uniformContinuousOn (fun t _ => (hf' t).2))
  apply plane_return _ hu hq0
  · intro ε hε
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp (hq.continuousAt (x := F 0)) ε hε
    have hrec : Revisits F := hf.revisits_shift hl hr s
    exact (hrec δ hδ).mono fun n hn => by simpa [hq0, comp_def] using h hn
  · have hsub : closure (range f) ⊆ K :=
      closure_minimal (range_subset_iff.mpr fun t => (hf t).2) hK.isClosed
    have hc := hK.of_isClosed_subset isClosed_closure hsub
    obtain ⟨r, c, h₁, h₂, h⟩ := lower hq hc (fun y hy he =>
      (hsep s y hy (sub_eq_zero.mp he).symm).symm) (hg.mono hsub) hs
    refine ⟨r, c, h₁, h₂, fun t ht => ⟨_, h (F t) (subset_closure ⟨_, rfl⟩) ht, ?_⟩⟩
    simpa [Q, F, comp_def] using
      ((hd (t + s)).comp t ((hasDerivAt_id t).add_const s)).sub_const (P (f s)).re
  · intro a b h
    apply add_right_cancel (b := s)
    apply hi
    exact hsep (a + s) _ (subset_closure ⟨b + s, rfl⟩) (sub_left_inj.mp h)

end ReactionFlow

end PartChart

section PartRatio

namespace ReactionFlow

open Set Function
open scoped NNReal

variable {K : Set (Fin 3 → ℝ)} {V : (Fin 3 → ℝ) → Fin 3 → ℝ}
  {f : ℝ → Fin 3 → ℝ} {L : ℝ≥0}

/-- No coordinate is recoverable on the orbit from the other two with uniqueness
against all limiting points. -/
theorem Orbit.no_pair (hf : Orbit V K f) (hK : IsCompact K)
    (hl : LipschitzOnWith L V K) (hr : Revisits f) (hi : Injective f)
    (i : Fin 3) (hs : ∀ t, ∀ y ∈ closure (range f), (∀ j, j ≠ i → f t j = y j) → f t = y) :
    False := by
  obtain ⟨j, k, he⟩ : ∃ j k, ∀ l : Fin 3, l ≠ i → l = j ∨ l = k := by
    fin_cases i
    · exact ⟨1, 2, by decide⟩
    · exact ⟨0, 2, by decide⟩
    · exact ⟨0, 1, by decide⟩
  have hw : (Pi.single j 1 : Fin 3 → ℝ) ≠ 0 := fun h => by simpa using congrFun h j
  obtain ⟨s, ht⟩ := hf.turns hK hl hr hi _ hw
  have hs' : V (f s) j < 0 := by simpa [Pi.single_apply] using ht
  let P := fun y : Fin 3 → ℝ => Complex.mk (-(y j)) (y k)
  have hp : Continuous P := by simp only [P, Complex.mk_eq_add_mul_I]; fun_prop
  refine hf.no_chart hK hl hr hi P hp (fun y => -(V y j))
    (((continuous_apply j).comp_continuousOn hl.continuousOn).neg)
    (fun t => (hasDerivAt_pi.mp (hf t).1 j).neg) ?_ s (neg_pos.mpr hs')
  intro t y hy h
  apply hs t y hy
  intro l hli
  rcases he l hli with rfl | rfl
  · exact neg_injective (congrArg Complex.re h)
  · exact congrArg Complex.im h

/-- A recurrent injective orbit in the positive orthant has no constant nontrivial
ratio of monomials. The claim requires no positive lower bound along the orbit. -/
theorem Orbit.no_ratio (hf : Orbit V K f) (hK : IsCompact K)
    (hl : LipschitzOnWith L V K) (hr : Revisits f) (hi : Injective f)
    (hx : ∀ t i, 0 < f t i) {a b : Fin 3 → ℕ} (hab : a ≠ b) {u : ℝ} (hu : 0 < u)
    (he : ∀ t, (∏ j, f t j ^ a j) = u * ∏ j, f t j ^ b j) : False := by
  obtain ⟨i, h⟩ : ∃ i, a i ≠ b i := Function.ne_iff.mp hab
  let A := fun j => a j - b j
  let B := fun j => b j - a j
  have hA : A i ≠ B i := by unfold A B; omega
  have hB : min (A i) (B i) = 0 := by unfold A B; omega
  have hpos (j) : closure (range f) ⊆ {y | 0 ≤ y j} :=
    closure_minimal (range_subset_iff.mpr fun t => (hx t j).le)
      (isClosed_le continuous_const (continuous_apply j))
  have hc : closure (range f) ⊆ {y | (∏ j, y j ^ A j) = u * ∏ j, y j ^ B j} :=
    closure_minimal (range_subset_iff.mpr fun t => cancel_powers (hx t) (he t))
      (isClosed_eq (by fun_prop) (by fun_prop))
  exact hf.no_pair hK hl hr hi i fun t y hy ho =>
    recover hu hA (hx t) (fun j => hpos j hy) ho (cancel_powers (hx t) (he t)) (hc hy) hB

end ReactionFlow

end PartRatio

section PartCompetitiveOrder

/-!
# Backward comparison for a competitive field

For the competitive family of the normalized three-species problem, the
order reverses the first species only. A last contact argument uses a
Lipschitz bound between states differing in a single coordinate.
-/

namespace ReactionFlow.Competitive

open Function Set
open scoped NNReal

/-- The margin of the ordered pair in coordinate m, reversing the first species i. -/
noncomputable def gap (i : Fin 3) (x y : Fin 3 → ℝ) (m : Fin 3) : ℝ :=
  if m = i then x m - y m else y m - x m

/-- The contact condition on the positive orthant. -/
def Contact (V : (Fin 3 → ℝ) → Fin 3 → ℝ) (i : Fin 3) : Prop :=
  ∀ x y, (∀ m, 0 < x m) → (∀ m, 0 < y m) → (∀ m, 0 ≤ gap i x y m) →
    ∀ m, x m = y m → gap i (V x) (V y) m ≤ 0

private theorem past_positive {ι : Type} [Finite ι] {g g' : ℝ → ι → ℝ}
    (hd : ∀ t m, HasDerivAt (fun s => g s m) (g' t m) t)
    {C : ι → ℝ} (hv : ∀ t, (∀ m, 0 < g t m) → ∀ m, g' t m ≤ C m * g t m)
    {a b : ℝ} (hab : a ≤ b) (hb : ∀ m, 0 < g b m) : ∀ m, 0 < g a m := by
  classical
  by_contra! h
  obtain ⟨i, hi⟩ := h
  let B := ⋃ m, {t : ℝ | g t m ≤ 0}
  have hc : IsClosed B := isClosed_iUnion_of_finite fun m =>
    isClosed_le (continuous_iff_continuousAt.mpr fun t => (hd t m).continuousAt) continuous_const
  obtain ⟨s, ⟨hs, hbad⟩, hmax⟩ :=
    (isCompact_Icc.inter_right hc).exists_isGreatest
      ⟨a, ⟨le_rfl, hab⟩, mem_iUnion.mpr ⟨i, hi⟩⟩
  obtain ⟨m, hm⟩ := mem_iUnion.mp hbad
  change g s m ≤ 0 at hm
  have hgood (t) (ht : t ∈ Ioo s b) (j) : 0 < g t j := by
    by_contra! hj
    exact ht.1.not_ge (hmax ⟨⟨hs.1.trans ht.1.le, ht.2.le⟩, mem_iUnion.mpr ⟨j, hj⟩⟩)
  let W := fun t => Real.exp (-C m * t) * g t m
  have hw (t) : HasDerivAt W (Real.exp (-C m * t) * (g' t m - C m * g t m)) t := by
    convert! (((hasDerivAt_id' t).const_mul (-C m)).exp.mul (hd t m)) using 1
    ring
  have hmono : AntitoneOn W (Icc s b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..)
      (fun t _ => (hw t).continuousAt.continuousWithinAt)
      (fun t _ => (hw t).hasDerivWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.mpr (hv t (hgood t ht) m))
  have he := hmono (left_mem_Icc.mpr hs.2) (right_mem_Icc.mpr hs.2) hs.2
  exact (mul_pos (Real.exp_pos _) (hb m)).not_ge
    (he.trans (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hm))

variable {K : Set (Fin 3 → ℝ)} {V : (Fin 3 → ℝ) → Fin 3 → ℝ}

private theorem update_bound (hK : IsCompact K) (hV : LocallyLipschitz V) (m : Fin 3) :
    ∃ C : ℝ, ∀ x ∈ K, ∀ y ∈ K,
      |V x m - V (update x m (y m)) m| ≤ C * |x m - y m| := by
  let T := fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => update p.1 m (p.2 m)
  have hc : IsCompact (K ∪ T '' (K ×ˢ K)) :=
    hK.union ((hK.prod hK).image (by unfold T; fun_prop))
  obtain ⟨L, hl⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
    hV.locallyLipschitzOn
  refine ⟨L, fun x hx y hy => ?_⟩
  have hd : dist x (T (x,y)) ≤ |x m - y m| := by
    refine (dist_pi_le_iff (abs_nonneg _)).mpr fun j => ?_
    by_cases h : j = m
    · simp [T, h, Real.dist_eq]
    · simp [T, h]
  have h := (dist_le_pi_dist (V x) (V (T (x,y))) m).trans
    ((hl.dist_le_mul x (Or.inl hx) _ (Or.inr (mem_image_of_mem T (show (x,y) ∈ K ×ˢ K from
      ⟨hx,hy⟩)))).trans (mul_le_mul_of_nonneg_left hd L.coe_nonneg))
  rwa [Real.dist_eq] at h

private theorem gap_bound {i : Fin 3} (hK : IsCompact K) (hV : LocallyLipschitz V)
    (hc : Contact V i) (m : Fin 3) :
    ∃ C : ℝ, ∀ x ∈ K, ∀ y ∈ K, (∀ l, 0 < x l) → (∀ l, 0 < y l) →
      (∀ l, 0 < gap i x y l) → gap i (V x) (V y) m ≤ C * gap i x y m := by
  obtain ⟨C, hC⟩ := update_bound hK hV m
  refine ⟨C, fun x hx y hy px py gs => ?_⟩
  let z := update x m (y m)
  have pz : ∀ l, 0 < z l := by
    intro l
    by_cases hl : l = m
    · simpa [z, hl] using py m
    · simpa [z, hl] using px l
  have gz : ∀ l, 0 ≤ gap i z y l := by
    intro l
    by_cases hl : l = m
    · simp [gap, z, hl]
    · simpa [gap, z, hl] using (gs l).le
  have hzero := hc z y pz py gz m (by simp [z])
  have he : |x m - y m| = |gap i x y m| := by
    unfold gap
    split
    · rfl
    · exact abs_sub_comm _ _
  have hb : |V x m - V z m| ≤ C * gap i x y m :=
    (hC x hx y hy).trans_eq (congrArg (C * ·) (he.trans (abs_of_pos (gs m))))
  obtain ⟨hl, hr⟩ := abs_le.mp hb
  unfold gap at hzero hl hr ⊢
  split_ifs at hzero hl hr ⊢ <;> linarith

/-- Strict order of two positive orbits is preserved backward in time. -/
theorem pull {i : Fin 3} {f g : ℝ → Fin 3 → ℝ} (hf : Orbit V K f) (hg : Orbit V K g)
    (hK : IsCompact K) (hV : LocallyLipschitz V) (hc : Contact V i)
    (hn : ∀ t l, 0 < f t l) (hn' : ∀ t l, 0 < g t l)
    {a b : ℝ} (hab : a ≤ b) (hb : ∀ m, 0 < gap i (f b) (g b) m) :
    ∀ m, 0 < gap i (f a) (g a) m := by
  choose C hC using gap_bound hK hV hc
  have hd (t m) : HasDerivAt (fun s => gap i (f s) (g s) m) (gap i (V (f t)) (V (g t)) m) t := by
    by_cases hm : m = i
    · simpa [gap, hm] using (hasDerivAt_pi.mp (hf t).1 m).fun_sub (hasDerivAt_pi.mp (hg t).1 m)
    · simpa [gap, hm] using (hasDerivAt_pi.mp (hg t).1 m).fun_sub (hasDerivAt_pi.mp (hf t).1 m)
  exact past_positive hd (C := C)
    (fun t ht m => hC m _ (hf t).2 _ (hg t).2 (hn t) (hn' t) ht) hab hb

end ReactionFlow.Competitive

end PartCompetitiveOrder

section PartCompetitiveReturn

/-!
# A recurrent positive orbit contains no strictly ordered pair

Two phases return together by Grönwall's inequality. Backward comparison
would therefore preserve a strict inequality between the phases under
every common time translation. Minimizing a coordinate over a single
translation interval then contradicts recurrence.
-/

namespace ReactionFlow.Competitive

open Function Set Filter
open scoped NNReal

variable {K : Set (Fin 3 → ℝ)} {V : (Fin 3 → ℝ) → Fin 3 → ℝ}
  {f : ℝ → Fin 3 → ℝ} {L : ℝ≥0}

private theorem simultaneous (hf : Orbit V K f) (hl : LipschitzOnWith L V K)
    (hr : Revisits f) (s t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ᶠ n : ℕ in atTop, dist (f (n + s), f (n + t)) (f s, f t) < δ := by
  let a := min s t
  let E := fun u => Real.exp (L * (u - a))
  have hp (u) : 0 < E u := Real.exp_pos _
  refine (hf.revisits_shift hl hr a _ (lt_min (div_pos hδ (hp s)) (div_pos hδ (hp t)))).mono
    fun n hn => ?_
  simp only [zero_add, lt_min_iff] at hn
  have bound (u : ℝ) (hu : a ≤ u) (he : dist (f (n + a)) (f a) < δ / E u) :
      dist (f (n + u)) (f u) < δ := by
    have hg := hf.shift n
    have h := dist_le_of_trajectories_ODE_of_mem (v := fun _ => V) (s := fun _ => K)
      (f := fun r => f (r + n)) (g := f) (a := a) (b := u) (δ := dist (f (a + n)) (f a))
      (fun _ _ => hl) (fun r _ => (hg r).1.continuousAt.continuousWithinAt)
      (fun r _ => (hg r).1.hasDerivWithinAt) (fun r _ => (hg r).2)
      (fun r _ => (hf r).1.continuousAt.continuousWithinAt)
      (fun r _ => (hf r).1.hasDerivWithinAt) (fun r _ => (hf r).2) le_rfl u ⟨hu, le_rfl⟩
    rw [add_comm a, add_comm u] at h
    exact h.trans_lt ((lt_div_iff₀ (hp u)).mp he)
  exact max_lt (bound s (min_le_left _ _) hn.1) (bound t (min_le_right _ _) hn.2)

private theorem no_rise (hf : Orbit V K f) (hl : LipschitzOnWith L V K)
    (hr : Revisits f) (j : Fin 3) {d : ℝ} (hd : 0 < d)
    (h : ∀ r : ℝ, f r j < f (r + d) j) : False := by
  let g := fun r => f r j
  have hg : Continuous g := continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_pi.mp (hf t).1 j).continuousAt
  obtain ⟨m, _, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (le_add_of_nonneg_right hd.le : d ≤ d + d)) hg.continuousOn
  have hlow (r : ℝ) (hr : d ≤ r) : g m ≤ g r := by
    obtain ⟨a, ha, hma⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hr) hg.continuousOn
    have hu : a ≤ d + d := by
      by_contra! hu
      have hl : g (a - d) < g a := by simpa [g] using h (a - d)
      exact hl.not_ge (hma (show a - d ∈ Icc d r by constructor <;> linarith [ha.2]))
    exact (hmin ⟨ha.1, hu⟩).trans (hma (right_mem_Icc.mpr hr))
  have hm' : g (m - d) < g m := by simpa [g] using h (m - d)
  obtain ⟨k, hk⟩ := exists_nat_gt (d - (m - d))
  obtain ⟨n, hn, hnk⟩ := ((hf.revisits_shift hl hr (m - d) _ (sub_pos.mpr hm')).and_eventually
    (eventually_ge_atTop k)).exists
  simp only [zero_add] at hn
  have ht := (dist_le_pi_dist _ _ j).trans_lt hn
  rw [Real.dist_eq] at ht
  have hr' : d ≤ n + (m - d) := (sub_le_iff_le_add).mp (hk.le.trans (by exact_mod_cast hnk))
  exact ht.not_ge ((sub_le_sub (hlow _ hr') (le_refl _)).trans (le_abs_self _))

theorem open_gap (i : Fin 3) :
    IsOpen {p : (Fin 3 → ℝ) × (Fin 3 → ℝ) | ∀ m, 0 < gap i p.1 p.2 m} := by
  simp only [ofPred_forall]
  refine isOpen_iInter_of_finite fun m => isOpen_lt continuous_const ?_
  unfold gap
  by_cases h : m = i <;> simp only [h, if_true, if_false] <;> fun_prop

/-- A competitive positive recurrent orbit has no strictly ordered pair. -/
theorem unordered (hf : Orbit V K f) (hK : IsCompact K) (hl : LipschitzOnWith L V K)
    (hr : Revisits f) (hn : ∀ t m, 0 < f t m) (hv : LocallyLipschitz V)
    {i : Fin 3} (hc : Contact V i) (s t : ℝ) :
    ¬ ∀ m, 0 < gap i (f s) (f t) m := by
  intro ho
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp ((open_gap i).mem_nhds (x := (f s, f t)) ho)
  have h (r : ℝ) : ∀ m, 0 < gap i (f (r + s)) (f (r + t)) m := by
    obtain ⟨k, hk⟩ := exists_nat_gt r
    obtain ⟨n, hclose, hnk⟩ :=
      ((simultaneous hf hl hr s t hδ).and_eventually (eventually_ge_atTop k)).exists
    exact pull (hf.shift s) (hf.shift t) hK hv hc (fun _ => hn _) (fun _ => hn _)
      (hk.le.trans (show (k : ℝ) ≤ (n : ℝ) by exact_mod_cast hnk)) (hd hclose)
  rcases lt_trichotomy s t with hst | hst | hst
  · obtain ⟨j, hji⟩ := exists_ne i
    apply no_rise hf hl hr j (sub_pos.mpr hst)
    intro r
    have hj := h (r - s) j
    rw [sub_add_cancel, show r - s + t = r + (t - s) by ring] at hj
    simpa [gap, hji] using hj
  · simpa [hst, gap] using ho i
  · apply no_rise hf hl hr i (sub_pos.mpr hst)
    intro r
    have hi := h (r - t) i
    rw [sub_add_cancel, show r - t + s = r + (s - t) by ring] at hi
    simpa [gap] using hi

end ReactionFlow.Competitive

end PartCompetitiveReturn

section PartCompetitive

/-!
# Planar projection for the competitive family

The kernel of the projection consists of the multiples of the vector
whose coordinate i equals one and whose other two coordinates equal
minus one. Two distinct points on a fiber would be strictly ordered.
-/

namespace ReactionFlow

open Function Set
open scoped NNReal

variable {K : Set (Fin 3 → ℝ)} {V : (Fin 3 → ℝ) → Fin 3 → ℝ}
  {f : ℝ → Fin 3 → ℝ} {L : ℝ≥0}

namespace Competitive

private theorem closure_order {i : Fin 3}
    (h : ∀ s t, ¬ ∀ m, 0 < gap i (f s) (f t) m)
    {x y : Fin 3 → ℝ} (hx : x ∈ closure (range f)) (hy : y ∈ closure (range f)) :
    ¬ ∀ m, 0 < gap i x y m := by
  have hp : (x, y) ∈ closure (range f ×ˢ range f) := by
    rw [closure_prod_eq]
    exact ⟨hx, hy⟩
  refine closure_minimal ?_ (open_gap i).isClosed_compl hp
  rintro ⟨_, _⟩ ⟨⟨s, rfl⟩, ⟨t, rfl⟩⟩
  exact h s t

private theorem fiber_le {i j k : Fin 3}
    (cover : ∀ m, m = i ∨ m = j ∨ m = k)
    {x y : Fin 3 → ℝ} (ho : ¬ ∀ m, 0 < gap i x y m)
    (ha : x i + x j = y i + y j) (hb : x i + x k = y i + y k) : x i ≤ y i := by
  by_contra! h
  apply ho
  intro m
  unfold gap
  split
  · subst m
    exact sub_pos.mpr h
  · rcases cover m with rfl | rfl | rfl <;> first | contradiction | linarith

private theorem contact_of_signs {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (cover : ∀ m, m = i ∨ m = j ∨ m = k)
    (hsign : ∀ x y : Fin 3 → ℝ, (∀ m, 0 < x m) → (∀ m, 0 < y m) →
      y i ≤ x i → x j ≤ y j → x k ≤ y k →
      (x i = y i → V x i ≤ V y i) ∧ (x j = y j → V y j ≤ V x j) ∧
        (x k = y k → V y k ≤ V x k)) : Contact V i := by
  intro x y hx hy h m hm
  obtain ⟨hi, hj, hk⟩ := hsign x y hx hy (by simpa [gap] using h i)
    (by simpa [gap, hij.symm] using h j) (by simpa [gap, hik.symm] using h k)
  rcases cover m with rfl | rfl | rfl
  · simpa [gap] using hi hm
  · simpa [gap, hij.symm] using hj hm
  · simpa [gap, hik.symm] using hk hm

end Competitive

open Competitive

/-- The backward comparison signs preclude an injective recurrent positive orbit. -/
theorem Orbit.competitive (hf : Orbit V K f) (hK : IsCompact K)
    (hl : LipschitzOnWith L V K) (hr : Revisits f) (hi : Injective f)
    (hn : ∀ t m, 0 < f t m) (hv : ContDiff ℝ 1 V)
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hsign : ∀ x y : Fin 3 → ℝ, (∀ m, 0 < x m) → (∀ m, 0 < y m) →
      y i ≤ x i → x j ≤ y j → x k ≤ y k →
      (x i = y i → V x i ≤ V y i) ∧ (x j = y j → V y j ≤ V x j) ∧
        (x k = y k → V y k ≤ V x k)) : False := by
  have cover (m : Fin 3) : m = i ∨ m = j ∨ m = k := by omega
  have hc := contact_of_signs hij hik cover hsign
  have ho := unordered hf hK hl hr hn hv.locallyLipschitz hc
  let w : Fin 3 → ℝ := Pi.single i 1 + Pi.single j 1
  have hw : w ≠ 0 := fun he => by simpa [w, hij] using congrFun he i
  obtain ⟨s, ht⟩ := hf.turns hK hl hr hi w hw
  have hs : V (f s) i + V (f s) j < 0 := by
    simpa [w, Pi.single_apply, add_mul, Finset.sum_add_distrib] using ht
  let P := fun x : Fin 3 → ℝ => Complex.mk (-(x i + x j)) (x i + x k)
  have hp : Continuous P := by simp only [P, Complex.mk_eq_add_mul_I]; fun_prop
  refine hf.no_chart hK hl hr hi P hp (fun x => -(V x i + V x j))
    (((continuous_apply i).comp_continuousOn hl.continuousOn).add
      ((continuous_apply j).comp_continuousOn hl.continuousOn)).neg
    (fun t => ((hasDerivAt_pi.mp (hf t).1 i).fun_add (hasDerivAt_pi.mp (hf t).1 j)).neg)
    ?_ s (neg_pos.mpr hs)
  intro t y hy he
  have ht : f t ∈ closure (range f) := subset_closure ⟨t, rfl⟩
  have ha : f t i + f t j = y i + y j := neg_injective (congrArg Complex.re he)
  have hb : f t i + f t k = y i + y k := congrArg Complex.im he
  have heq := le_antisymm (fiber_le cover (closure_order ho ht hy) ha hb)
    (fiber_le cover (closure_order ho hy ht) ha.symm hb.symm)
  funext m
  rcases cover m with rfl | rfl | rfl <;> linarith

end ReactionFlow

end PartCompetitive

section PartMidpoint

/-!
# A midpoint of reactant exponents yields a monotone linear coordinate

We use the rate parametrization in @kumagi's normalization of the reaction network.
-/

namespace ReactionFlow

open Finset OMA.S_chem_chaos_four_reactions_two_molecules

/-- Distinct weighted monomials differ at the all-ones point or after doubling one coordinate. -/
private theorem distinguish {a b : Fin 3 → ℕ} (hab : a ≠ b) (s t : ℝ) :
    ∃ x : Fin 3 → ℝ,
      Real.exp s * (∏ i, x i ^ a i) ≠ Real.exp t * (∏ i, x i ^ b i) := by
  by_cases h : Real.exp s = Real.exp t
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
    let x := fun j : Fin 3 => if j = i then (2 : ℝ) else 1
    have he (p : Fin 3 → ℕ) : (∏ j, x j ^ p j) = 2 ^ p i := by
      rw [prod_eq_single i]
      · simp [x]
      · intro j _ hj
        simp [x, hj]
      · simp
    refine ⟨x, ?_⟩
    rw [h, he, he]
    intro heq
    exact hi ((pow_right_inj₀ (by norm_num : (0 : ℝ) < 2) (by norm_num)).mp
      (mul_left_cancel₀ (Real.exp_pos t).ne' heq))
  exact ⟨1, by simpa using h⟩

/-- The midpoint condition gives a product bound even outside the closed orthant. -/
private theorem midpoint_square {a b d : Fin 3 → ℕ} (h : ∀ i, a i + b i = d i + d i)
    {s t u : ℝ} (hr : u + u ≤ s + t) {x : Fin 3 → ℝ} :
    (Real.exp u * ∏ i, x i ^ d i) ^ 2 ≤
      (Real.exp s * ∏ i, x i ^ a i) * (Real.exp t * ∏ i, x i ^ b i) := by
  have he : (∏ i, x i ^ a i) * (∏ i, x i ^ b i) = (∏ i, x i ^ d i) ^ 2 := by
    rw [sq, ← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by rw [← pow_add, ← pow_add, h]
  rw [mul_pow, mul_mul_mul_comm (Real.exp s), he, sq (Real.exp u),
    ← Real.exp_add, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hr) (sq_nonneg _)

/-- For three distinct reactant complexes in arithmetic progression, a midpoint log rate
at most the average endpoint log rate rules out chaos at every positive row speed. -/
theorem midpoint_nochaos (A : Fin 4 → Fin 3 → ℕ) (S : Matrix (Fin 3) (Fin 4) ℝ)
    (hr : S.rank = 3) (c : Fin 4 → ℝ) (hc : ∀ k, 0 < c k) (hz : S.mulVec c = 0)
    (q : Fin 3 → ℝ) (hq : ∀ i, 0 < q i) (r : Fin 4 → ℝ) (k l m : Fin 4)
    (hkm : k ≠ m) (hlm : l ≠ m) (ha : A k ≠ A l)
    (hmid : ∀ i, A k i + A l i = A m i + A m i) (hrates : r m + r m ≤ r k + r l) :
    ¬ Chaotic (rates A S (fun j => c j * Real.exp (r j)) q) := by
  let d := fun j => c j * Real.exp (r j)
  let v := fun j (x : Fin 3 → ℝ) => Real.exp (r j) * ∏ i, x i ^ A j i
  have hf := scaled_flux_difference S hr c hc hz q hq v
  obtain ⟨w, _, hw⟩ := hf k m hkm
  obtain ⟨z, _, hz'⟩ := hf l m hlm
  have hg (x) : ∑ i, (w + z) i * rates A S d q x i =
      v k x - v m x + (v l x - v m x) := by
    simp only [Pi.add_apply, rates, d, add_mul, sum_add_distrib, mul_assoc]
    simpa only [v, mul_assoc] using congrArg₂ (· + ·) (hw x) (hz' x)
  have hs (x) : v m x ^ 2 ≤ v k x * v l x :=
    midpoint_square hmid hrates
  have hne : w + z ≠ 0 := by
    intro he
    obtain ⟨x, hd⟩ := distinguish ha (r k) (r l)
    change v k x ≠ v l x at hd
    have ha' := hg x
    simp only [he, Pi.zero_apply, zero_mul, sum_const_zero] at ha'
    have hsum : v k x + v l x = 2 * v m x := by linarith only [ha']
    have hsq := congrArg (fun p : ℝ => p ^ 2) hsum
    nlinarith only [hs x, hsq, sq_pos_of_ne_zero (sub_ne_zero.mpr hd)]
  intro hchaos
  have hv := smooth_rates A S d q
  obtain ⟨K, f, hK, hn, hf, hrec, hi⟩ := witness hv hchaos
  obtain ⟨L, hl⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
    hv.locallyLipschitz.locallyLipschitzOn
  obtain ⟨t, ht⟩ := hf.turns hK hl hrec hi _ hne
  have hx := hn _ (hf t).2
  have hp (j) : 0 ≤ v j (f t) :=
    mul_nonneg (Real.exp_pos _).le (prod_nonneg fun i _ => pow_nonneg (hx i) _)
  rw [hg] at ht
  linarith only [ht, two_mul_le_add_of_sq_le_mul (hp k) (hp l) (hs _)]

end ReactionFlow

end PartMidpoint

section PartCriterion

namespace ReactionFlow

open Set Function OMA.S_chem_chaos_four_reactions_two_molecules

/-- Every genuine midpoint must have a strictly larger log multiplier
than the mean of the log multipliers at the endpoints. -/
def StrictMidpoints (A : Fin 4 → Fin 3 → ℕ) (r : Fin 4 → ℝ) : Prop :=
  ∀ k l m, k ≠ m → l ≠ m → A k ≠ A l → (∀ i, A k i + A l i = A m i + A m i) →
    r k + r l < r m + r m

theorem strict_if_chaotic (A : Fin 4 → Fin 3 → ℕ) (S : Matrix (Fin 3) (Fin 4) ℝ)
    (hr : S.rank = 3) (c : Fin 4 → ℝ) (hc : ∀ k, 0 < c k) (hz : S.mulVec c = 0)
    (q : Fin 3 → ℝ) (hq : ∀ i, 0 < q i) (r : Fin 4 → ℝ)
    (ht : Chaotic (rates A S (fun j => c j * Real.exp (r j)) q)) : StrictMidpoints A r := by
  intro k l m hk hl ha hm
  exact lt_of_not_ge fun h =>
    midpoint_nochaos A S hr c hc hz q hq r k l m hk hl ha hm h ht

end ReactionFlow

end PartCriterion

section PartEnumerate

namespace ReactionFlow

open Function Equiv

/-- The ten bimolecular inputs, with species ordered X,Y,Z. -/
def input : Fin 10 → Fin 3 → ℕ :=
  ![![0,0,0], ![1,0,0], ![0,1,0], ![0,0,1], ![2,0,0],
    ![0,2,0], ![0,0,2], ![1,1,0], ![1,0,1], ![0,1,1]]

theorem input_exists (v : Fin 3 → ℕ) (hv : ∑ i, v i ≤ 2) :
    ∃ k, v = input k := by
  rw [Fin.sum_univ_three] at hv
  have h : v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∨ v 0 = 1 ∧ v 1 = 0 ∧ v 2 = 0 ∨
      v 0 = 0 ∧ v 1 = 1 ∧ v 2 = 0 ∨ v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 1 ∨
      v 0 = 2 ∧ v 1 = 0 ∧ v 2 = 0 ∨ v 0 = 0 ∧ v 1 = 2 ∧ v 2 = 0 ∨
      v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 2 ∨ v 0 = 1 ∧ v 1 = 1 ∧ v 2 = 0 ∨
      v 0 = 1 ∧ v 1 = 0 ∧ v 2 = 1 ∨ v 0 = 0 ∧ v 1 = 1 ∧ v 2 = 1 := by omega
  rcases h with h|h|h|h|h|h|h|h|h|h
  · exact ⟨0, funext fun j => by fin_cases j <;> first | exact h.1 | exact h.2.1 | exact h.2.2⟩
  · exact ⟨1, funext fun j => by fin_cases j <;> first | exact h.1 | exact h.2.1 | exact h.2.2⟩
  · exact ⟨2, funext fun j => by fin_cases j <;> first | exact h.1 | exact h.2.1 | exact h.2.2⟩
  · exact ⟨3, funext fun j => by fin_cases j <;> first | exact h.1 | exact h.2.1 | exact h.2.2⟩
  · exact ⟨4, funext fun j => by fin_cases j <;> first | exact h.1 | exact h.2.1 | exact h.2.2⟩
  · exact ⟨5, funext fun j => by fin_cases j <;> first | exact h.1 | exact h.2.1 | exact h.2.2⟩
  · exact ⟨6, funext fun j => by fin_cases j <;> first | exact h.1 | exact h.2.1 | exact h.2.2⟩
  · exact ⟨7, funext fun j => by fin_cases j <;> first | exact h.1 | exact h.2.1 | exact h.2.2⟩
  · exact ⟨8, funext fun j => by fin_cases j <;> first | exact h.1 | exact h.2.1 | exact h.2.2⟩
  · exact ⟨9, funext fun j => by fin_cases j <;> first | exact h.1 | exact h.2.1 | exact h.2.2⟩

def volume (a b c d : Fin 3 → ℕ) : ℤ :=
  let x := fun i => (b i : ℤ) - a i
  let y := fun i => (c i : ℤ) - a i
  let z := fun i => (d i : ℤ) - a i
  x 0 * (y 1 * z 2 - y 2 * z 1) + x 1 * (y 2 * z 0 - y 0 * z 2) +
    x 2 * (y 0 * z 1 - y 1 * z 0)

def test4 (a b c d : Fin 10) : Bool :=
  let n := fun i => input a i + input b i + input c i + input d i
  decide (0 < n 0 ∧ 0 < n 1 ∧ 0 < n 2 ∧ n 0 + n 1 + n 2 < 8 ∧
    volume (input a) (input b) (input c) (input d) = 0)

def listed (a b c d : Fin 10) : Prop :=
  (a = 0 ∧ b = 1 ∧ c = 4 ∧ d = 9) ∨
  (a = 0 ∧ b = 2 ∧ c = 5 ∧ d = 8) ∨
  (a = 0 ∧ b = 3 ∧ c = 6 ∧ d = 7) ∨
  (a = 1 ∧ b = 2 ∧ c = 8 ∧ d = 9) ∨
  (a = 1 ∧ b = 3 ∧ c = 7 ∧ d = 9) ∨
  (a = 2 ∧ b = 3 ∧ c = 7 ∧ d = 8) ∨
  (a = 1 ∧ b = 5 ∧ c = 6 ∧ d = 9) ∨
  (a = 2 ∧ b = 4 ∧ c = 6 ∧ d = 8) ∨
  (a = 3 ∧ b = 4 ∧ c = 5 ∧ d = 7)

instance (a b c d : Fin 10) : Decidable (listed a b c d) := by
  unfold listed
  infer_instance

theorem classified (a b c d : Fin 10) (hab : a < b) (hbc : b < c)
    (hcd : c < d) (h : test4 a b c d) : listed a b c d := by
  revert h hcd hbc hab d c b
  fin_cases a <;> decide +kernel

end ReactionFlow

end PartEnumerate

section PartResidual

namespace ReactionFlow

open Function Equiv

private theorem minor_vanish {x y z : Fin 3 → ℝ} {a b c : ℝ} (ha : a ≠ 0)
    (h : ∀ i, a * x i + b * y i + c * z i = 0) :
    x 0 * (y 1 * z 2 - y 2 * z 1) + x 1 * (y 2 * z 0 - y 0 * z 2) +
      x 2 * (y 0 * z 1 - y 1 * z 0) = 0 := by
  apply (mul_eq_zero.mp (show a * _ = 0 from ?_)).resolve_left ha
  linear_combination (y 1 * z 2 - y 2 * z 1) * h 0 + (y 2 * z 0 - y 0 * z 2) * h 1 +
    (y 0 * z 1 - y 1 * z 0) * h 2

private theorem volume_vanish (A : Fin 4 → Fin 3 → ℕ) (r : Fin 4 → ℝ)
    (hr : r ≠ 0) (hs : ∑ k, r k = 0) (hj : ∀ i, ∑ k, r k * (A k i : ℝ) = 0) :
    volume (A 0) (A 1) (A 2) (A 3) = 0 := by
  let x := fun i => (A 1 i : ℝ) - A 0 i
  let y := fun i => (A 2 i : ℝ) - A 0 i
  let z := fun i => (A 3 i : ℝ) - A 0 i
  simp only [Fin.sum_univ_four] at hs hj
  have e (i) : r 1 * x i + r 2 * y i + r 3 * z i = 0 := by
    unfold x y z
    linear_combination hj i - (A 0 i : ℝ) * hs
  apply Int.cast_injective (α := ℝ)
  simp only [volume, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_zero]
  by_cases h₁ : r 1 = 0
  · by_cases h₂ : r 2 = 0
    · have h₃ : r 3 ≠ 0 := by
        intro h
        have h₀ : r 0 = 0 := by simpa [h₁, h₂, h] using hs
        exact hr (funext fun i => by fin_cases i <;> simp [h₀, h₁, h₂, h])
      have h := minor_vanish (x := z) (y := x) (z := y) (b := r 1) (c := r 2)
        h₃ (fun i => by linear_combination e i)
      unfold x y z at h
      linear_combination h
    have h := minor_vanish (x := y) (y := z) (z := x) (b := r 3) (c := r 1)
      h₂ (fun i => by linear_combination e i)
    unfold x y z at h
    linear_combination h
  exact minor_vanish h₁ e

theorem dependent_volume (A : Fin 4 → Fin 3 → ℕ) (r : Fin 4 → ℝ)
    (hr : r ≠ 0)
    (ho : ∀ (a : ℝ) (z : Fin 3 → ℝ), ∑ k, r k * (a + ∑ j, (A k j : ℝ) * z j) = 0)
    (p : Perm (Fin 4)) :
    volume (A (p 0)) (A (p 1)) (A (p 2)) (A (p 3)) = 0 := by
  apply volume_vanish (A ∘ p) (r ∘ p)
  · intro h
    exact hr (funext fun i => by simpa using congrFun h (p.symm i))
  · change ∑ k, r (p k) = 0
    rw [Equiv.sum_comp]
    simpa using ho 1 0
  · intro i
    refine (Equiv.sum_comp p (fun k => r k * (A k i : ℝ))).trans ?_
    simpa [Pi.single_apply] using ho 0 (Pi.single i 1)

end ReactionFlow

end PartResidual

section PartNetwork

namespace ReactionFlow

open Function Equiv Matrix Real OMA.S_chem_chaos_four_reactions_two_molecules

noncomputable def changeM (A B : Fin 4 → Fin 3 → ℕ) : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of fun i k => (B k i : ℝ) - A k i

noncomputable def kinetics (A B : Fin 4 → Fin 3 → ℕ) (c r : Fin 4 → ℝ) (q : Fin 3 → ℝ) :=
  rates A (changeM A B) (fun j => c j * exp (r j)) q

/-- Data forced by a counterexample to the residual leaf after excluding repetitions. -/
structure Counter (A B : Fin 4 → Fin 3 → ℕ) (c r : Fin 4 → ℝ) (q : Fin 3 → ℝ) : Prop where
  dim : ∀ k, ∑ i, A k i ≤ 2 ∧ ∑ i, B k i ≤ 2
  rank : (changeM A B).rank = 3
  pc : ∀ k, 0 < c k
  bal : (changeM A B).mulVec c = 0
  pq : ∀ i, 0 < q i
  nr : r ≠ 0
  orth : ∀ (a : ℝ) (z : Fin 3 → ℝ), ∑ k, r k * (a + ∑ j, (A k j : ℝ) * z j) = 0
  ne : ∀ x, (∀ i, 0 < x i) → kinetics A B c r q x ≠ 0
  chaos : Chaotic (kinetics A B c r q)
  inj : Injective A

private theorem permute_chaos {F G : (Fin 3 → ℝ) → Fin 3 → ℝ} (p : Perm (Fin 3))
    (h : ∀ x i, G (x ∘ p) i = F x (p i)) (hc : Chaotic F) : Chaotic G := by
  obtain ⟨K, Φ, hk, hn, hf, he⟩ := hc
  let D := fun x : Fin 3 → ℝ => x ∘ p
  let E := fun x : Fin 3 → ℝ => x ∘ p.symm
  have inv : LeftInverse E D := fun x => by funext i; simp [E,D]
  have cont : Continuous D := continuous_pi fun i => continuous_apply (p i)
  have uc : UniformContinuous E := uniformContinuous_pi.mpr fun i =>
    uniformContinuous_pi.mp (uniformContinuous_id (α := Fin 3 → ℝ)) (p.symm i)
  let Ψ := fun (t : ℝ) x => D (Φ t (E x))
  refine ⟨D '' K, Ψ, hk.image cont, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ i
    exact hn x hx _
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨ini, traj⟩ := hf x hx
    simp only [Ψ, inv x, ini, true_and]
    intro t
    refine ⟨Set.mem_image_of_mem D (traj t).1, hasDerivAt_pi.mpr ?_⟩
    intro i
    rw [show G (D (Φ t x)) i = _ from h (Φ t x) i]
    exact hasDerivAt_pi.mp (traj t).2 (p i)
  · have sc : Function.Semiconj E (Ψ 1) (Φ 1) := fun x => inv _
    have bd := Dynamics.coverEntropy_image_le_of_uniformContinuous sc uc (D '' K)
    rw [Set.image_image, show (fun x => E (D x)) = id from inv.id, Set.image_id] at bd
    exact he.trans_le bd

variable {A B : Fin 4 → Fin 3 → ℕ} {c r : Fin 4 → ℝ} {q : Fin 3 → ℝ}

theorem kinetics_reindex (A B : Fin 4 → Fin 3 → ℕ) (c r : Fin 4 → ℝ) (q : Fin 3 → ℝ)
    (p : Perm (Fin 3)) (s : Perm (Fin 4)) (x : Fin 3 → ℝ) (i : Fin 3) :
    kinetics (fun k j => A (s k) (p j)) (fun k j => B (s k) (p j)) (c ∘ s) (r ∘ s)
      (q ∘ p) (x ∘ p) i = kinetics A B c r q x (p i) := by
  simp only [kinetics, rates, changeM, of_apply, Function.comp_apply]
  congr 1
  rw [← Equiv.sum_comp s (fun k => ((B k (p i) : ℝ) - A k (p i)) *
    (c k * exp (r k) * ∏ j, x j ^ A k j))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Equiv.prod_comp p (fun j => x j ^ A (s k) j)]

theorem Counter.reindex (H : Counter A B c r q) (p : Perm (Fin 3)) (s : Perm (Fin 4)) :
    Counter (fun k i => A (s k) (p i)) (fun k i => B (s k) (p i))
      (c ∘ s) (r ∘ s) (q ∘ p) := by
  let F := kinetics A B c r q
  let G := kinetics (fun k i => A (s k) (p i)) (fun k i => B (s k) (p i))
    (c ∘ s) (r ∘ s) (q ∘ p)
  have eq (x : Fin 3 → ℝ) (i) : G (x ∘ p) i = F x (p i) := by
    exact kinetics_reindex A B c r q p s x i
  refine ⟨?_, ?_, fun _ => H.pc _, ?_, fun _ => H.pq _, ?_, ?_, ?_,
    permute_chaos p eq H.chaos, ?_⟩
  · intro k
    simpa only [Equiv.sum_comp] using H.dim (s k)
  · exact ((changeM A B).rank_submatrix p s).trans H.rank
  · funext i
    change ∑ k, changeM A B (p i) (s k) * c (s k) = 0
    exact (Equiv.sum_comp s (fun k => changeM A B (p i) k * c k)).trans (congrFun H.bal _)
  · intro h
    exact H.nr (funext fun k => by simpa using congrFun h (s.symm k))
  · intro a z
    have e := H.orth a (z ∘ p.symm)
    rw [← Equiv.sum_comp s] at e
    simp_rw [← Equiv.sum_comp p (fun j => (A _ j : ℝ) * (z ∘ p.symm) j)] at e
    simpa using e
  · intro x hx he
    apply H.ne (x ∘ p.symm) (fun _ => hx _)
    funext i
    have e := eq (x ∘ p.symm) (p.symm i)
    change G x = 0 at he
    simpa [Function.comp_assoc, he] using e.symm
  · intro k l e
    apply s.injective
    apply H.inj
    funext i
    simpa using congrFun e (p.symm i)

end ReactionFlow

end PartNetwork

section PartSigns

namespace ReactionFlow

open Function Equiv Matrix Real Finset OMA.S_chem_chaos_four_reactions_two_molecules
open scoped NNReal

variable {A B : Fin 4 → Fin 3 → ℕ} {c r : Fin 4 → ℝ} {q : Fin 3 → ℝ}

theorem Counter.neg (H : Counter A B c r q) (w : Fin 3 → ℝ) (hw : w ≠ 0) :
    ∃ k, ∑ i, w i * changeM A B i k < 0 := by
  by_contra! hn
  let S := changeM A B
  have e : ∀ k, 0 ≤ (w ᵥ* S) k := hn
  have hzero : ∑ k, (w ᵥ* S) k * c k = 0 := by
    change (w ᵥ* S) ⬝ᵥ c = 0
    rw [← dotProduct_mulVec, show S *ᵥ c = 0 from H.bal, dotProduct_zero]
  have he : w ᵥ* S = 0 := by
    funext k
    have hk := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (e j) (H.pc j).le)).mp hzero
    exact (mul_eq_zero.mp (hk k (mem_univ k))).resolve_right (H.pc k).ne'
  have hrange : LinearMap.range S.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    simpa using (show Module.finrank ℝ (LinearMap.range S.mulVecLin) = 3 from H.rank)
  obtain ⟨v, hv⟩ := LinearMap.range_eq_top.mp hrange w
  change S *ᵥ v = w at hv
  apply hw
  apply dotProduct_self_eq_zero.mp
  calc
    w ⬝ᵥ w = w ⬝ᵥ (S *ᵥ v) := congrArg (w ⬝ᵥ ·) hv.symm
    _ = 0 := by rw [dotProduct_mulVec, he, zero_dotProduct]

theorem Counter.loss (H : Counter A B c r q) (i : Fin 3) : ∃ k, B k i < A k i := by
  obtain ⟨k, hk⟩ := H.neg (Pi.single i 1) (by
    intro h
    simpa using congrFun h i)
  exact ⟨k, by simpa [Pi.single_apply, changeM, sub_neg] using hk⟩

theorem Counter.gain (H : Counter A B c r q) (i : Fin 3) : ∃ k, A k i < B k i := by
  obtain ⟨k, hk⟩ := H.neg (Pi.single i (-1)) (by
    intro h
    simpa using congrFun h i)
  exact ⟨k, by simpa [Pi.single_apply, changeM, sub_pos] using hk⟩

theorem Counter.increase (H : Counter A B c r q) : ∃ k, ∑ i, A k i < ∑ i, B k i := by
  obtain ⟨k, hk⟩ := H.neg (fun _ => -1) (by intro h; simpa using congrFun h 0)
  exact ⟨k, by simpa [changeM, sum_neg_distrib, sum_sub_distrib, sub_pos, ← Nat.cast_sum] using hk⟩

theorem Counter.path (H : Counter A B c r q) :
    ∃ (K : Set (Fin 3 → ℝ)) (f : ℝ → Fin 3 → ℝ) (L : ℝ≥0), IsCompact K ∧
      Orbit (kinetics A B c r q) K f ∧ LipschitzOnWith L (kinetics A B c r q) K ∧
      Revisits f ∧ Injective f ∧ (∀ t i, 0 < f t i) := by
  have hs : ContDiff ℝ 1 (kinetics A B c r q) := smooth_rates _ _ _ _
  obtain ⟨K, f, hK, hn, hf, hr, hi⟩ := witness hs H.chaos
  obtain ⟨L, hl⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
    hs.locallyLipschitz.locallyLipschitzOn
  exact ⟨K, f, L, hK, hf, hl, hr, hi, Orbit.interior (A := A) (B := B) (S := changeM A B)
    (fun _ _ => rfl) (fun k => mul_pos (H.pc k) (exp_pos (r k))) H.pq hf hK hn hr hi⟩

end ReactionFlow

end PartSigns

section PartSorted

namespace ReactionFlow

open Function Equiv Matrix Real Finset OMA.S_chem_chaos_four_reactions_two_molecules
open scoped NNReal

variable {A B : Fin 4 → Fin 3 → ℕ} {c r : Fin 4 → ℝ} {q : Fin 3 → ℝ}

/-- Exclusion for a particular ordering of reactant complexes. -/
def Exclude (A : Fin 4 → Fin 3 → ℕ) : Prop :=
  ∀ {B c r q}, Counter A B c r q → False

theorem Exclude.reindex {T : Fin 4 → Fin 3 → ℕ} (p : Perm (Fin 3)) (s : Perm (Fin 4))
    (eq : ∀ i j, A (s i) (p j) = T i j) (h : Exclude T) : Exclude A := by
  intro B c r q H
  have he : (fun k i => A (s k) (p i)) = T := funext fun i => funext (eq i)
  have hm := H.reindex p s
  rw [he] at hm
  exact h hm

private theorem covered (H : Counter A B c r q) (i : Fin 3) :
    0 < A 0 i + A 1 i + A 2 i + A 3 i := by
  obtain ⟨k, hk⟩ := H.loss i
  fin_cases k <;> simp at hk <;> omega

private theorem slack (H : Counter A B c r q) :
    (A 0 0 + A 1 0 + A 2 0 + A 3 0) + (A 0 1 + A 1 1 + A 2 1 + A 3 1) +
    (A 0 2 + A 1 2 + A 2 2 + A 3 2) < 8 := by
  obtain ⟨k, hk⟩ := H.increase
  have h := hk.trans_le (H.dim k).2
  have h' (l) := (H.dim l).1
  simp only [Fin.sum_univ_three] at h h'
  have h0 := h' 0
  have h1 := h' 1
  have h2 := h' 2
  have h3 := h' 3
  fin_cases k <;> simp at h <;> omega

def four (a b c d : Fin 10) : Fin 4 → Fin 3 → ℕ :=
  ![input a, input b, input c, input d]

private theorem codes {a b t d : Fin 10} (H : Counter (four a b t d) B c r q)
    (hab : a < b) (hbt : b < t) (htd : t < d) : listed a b t d := by
  apply classified a b t d hab hbt htd
  apply decide_eq_true
  exact ⟨covered H 0, covered H 1, covered H 2, slack H,
    dependent_volume _ _ H.nr H.orth (Equiv.refl _)⟩

theorem sort_four (h : ∀ a b t d, listed a b t d → Exclude (four a b t d)) : Exclude A := by
  intro B c r q H
  choose v hv using fun k => input_exists (A k) (H.dim k).1
  have hi : Injective v := fun i j e => H.inj ((hv i).trans ((congrArg input e).trans (hv j).symm))
  let s := Tuple.sort v
  let w := v ∘ s
  have hw : StrictMono w := (Tuple.monotone_sort v).strictMono_of_injective (hi.comp s.injective)
  have he : (fun k i => A (s k) i) = four (w 0) (w 1) (w 2) (w 3) := by
    funext k
    rw [show (fun i => A (s k) i) = input (w k) from hv (s k)]
    fin_cases k <;> rfl
  have T := H.reindex (Equiv.refl _) s
  simp only [refl_apply] at T
  rw [he] at T
  exact h _ _ _ _ (codes T (hw (by decide)) (hw (by decide)) (hw (by decide))) T

end ReactionFlow

end PartSorted

section PartFamilies

namespace ReactionFlow

open Function Equiv Matrix Real Finset OMA.S_chem_chaos_four_reactions_two_molecules
open scoped NNReal

variable {A B : Fin 4 → Fin 3 → ℕ} {c r : Fin 4 → ℝ} {q : Fin 3 → ℝ}

abbrev chainInput := four 0 1 4 9
abbrev squareInput := four 1 2 8 9
abbrev tripleInput := four 4 7 5 3

private theorem listed_cases (u : Exclude chainInput) (v : Exclude squareInput)
    (w : Exclude tripleInput) (a b d e : Fin 10) (h : listed a b d e) :
    Exclude (four a b d e) := by
  let perm4 : Perm (Fin 4) := (swap 0 1).trans (swap 0 3)
  let p : Perm (Fin 3) := (swap 0 1).trans (swap 0 2)
  unfold listed at h
  rcases h with ⟨rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl⟩
  · exact @u
  · refine @Exclude.reindex _ _ (swap 0 1) (Equiv.refl _) ?_ @u
    decide +revert
  · refine @Exclude.reindex _ _ (swap 0 2) (Equiv.refl _) ?_ @u
    decide +revert
  · exact @v
  · refine @Exclude.reindex _ _ (swap 1 2) (Equiv.refl _) ?_ @v
    decide +revert
  · refine @Exclude.reindex _ _ p (Equiv.refl _) ?_ @v
    decide +revert
  · refine @Exclude.reindex _ _ p perm4 ?_ @w
    decide +revert
  · refine @Exclude.reindex _ _ (swap 1 2) perm4 ?_ @w
    decide +revert
  · refine @Exclude.reindex _ _ (Equiv.refl _) perm4 ?_ @w
    decide +revert

/-- The exact residual leaf reduces to three ordered choices of reactants. -/
theorem reduce_systems (u : Exclude chainInput) (v : Exclude squareInput)
    (w : Exclude tripleInput) : OMA.R_chem_chaos_four_reactions_two_molecules_R1_H3_R1.H2 := by
  intro A B hd S hs c hc hz q hq r hr ho F hne hf
  have hi : Injective A := by
    by_contra h
    exact repeated_nochaos A S (fun k => c k * exp (r k)) q h hf
  exact sort_four (listed_cases u v w) (A := A) (B := B) (c := c) (r := r) (q := q)
    ⟨hd, hs, hc, hz, hq, hr, ho, hne, hf, hi⟩

end ReactionFlow

end PartFamilies

section PartFields

namespace ReactionFlow

open Function Equiv Matrix Real Finset OMA.S_chem_chaos_four_reactions_two_molecules
open scoped NNReal

variable {A B : Fin 4 → Fin 3 → ℕ} {c r : Fin 4 → ℝ} {q : Fin 3 → ℝ}

/-- Signed coefficient of a reaction after including row and column speeds. -/
noncomputable def termC (A B : Fin 4 → Fin 3 → ℕ) (c r : Fin 4 → ℝ) (q : Fin 3 → ℝ)
    (i : Fin 3) (k : Fin 4) := q i * (((B k i : ℝ) - A k i) * (c k * exp (r k)))

theorem Counter.term_nonneg (H : Counter A B c r q) {i : Fin 3} {k : Fin 4}
    (h : A k i ≤ B k i) : 0 ≤ termC A B c r q i k :=
  mul_nonneg (H.pq i).le (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast h))
    (mul_pos (H.pc k) (exp_pos _)).le)

theorem Counter.term_nonpos (H : Counter A B c r q) {i : Fin 3} {k : Fin 4}
    (h : B k i ≤ A k i) : termC A B c r q i k ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (H.pq i).le (mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (by exact_mod_cast h)) (mul_pos (H.pc k) (exp_pos _)).le)

theorem eval_terms (x : Fin 3 → ℝ) (i : Fin 3) :
    kinetics A B c r q x i = ∑ k, termC A B c r q i k * ∏ j, x j ^ A k j := by
  simp only [kinetics, rates, termC, changeM, of_apply, mul_sum, mul_assoc]

theorem eval_chain (x : Fin 3 → ℝ) (i : Fin 3) :
    let t := termC chainInput B c r q i
    kinetics chainInput B c r q x i = t 0 + t 1 * x 0 + t 2 * x 0 ^ 2 + t 3 * (x 1 * x 2) := by
  rw [eval_terms]
  simp [chainInput, four, input, Fin.sum_univ_four, Fin.prod_univ_three]

theorem eval_square (x : Fin 3 → ℝ) (i : Fin 3) :
    let t := termC squareInput B c r q i
    kinetics squareInput B c r q x i =
      (t 0 + t 2 * x 2) * x 0 + (t 1 + t 3 * x 2) * x 1 := by
  rw [eval_terms]
  simp [squareInput, four, input, Fin.sum_univ_four, Fin.prod_univ_three]
  ring

theorem eval_triple (x : Fin 3 → ℝ) (i : Fin 3) :
    let t := termC tripleInput B c r q i
    kinetics tripleInput B c r q x i = t 0 * x 0 ^ 2 + t 1 * (x 0 * x 1) +
      t 2 * x 1 ^ 2 + t 3 * x 2 := by
  rw [eval_terms]
  simp [tripleInput, four, input, Fin.sum_univ_four, Fin.prod_univ_three]

end ReactionFlow

end PartFields

section PartChain

/-!
# Excluding the chain with the remaining bimolecular reactant Y+Z

In the equations for Y and Z only the final reaction can contribute
a negative coefficient. Each of those species has a loss reaction.
-/

namespace ReactionFlow

/-- The family with inputs 0, X, 2X and Y+Z admits no counterexample. -/
theorem chainExcluded : Exclude chainInput := by
  intro B c r q H
  obtain ⟨K, f, L, hK, hf, hl, hr, hi, hn⟩ := H.path
  apply hf.competitive hK hl hr hi hn (smooth_rates _ _ _ _) 0 1 2
    (by decide) (by decide) (by decide)
  intro x y hx hy h₀ h₁ h₂
  have hp : x 1 * x 2 ≤ y 1 * y 2 := mul_le_mul h₁ h₂ (hx 2).le (hy 1).le
  have h (i : Fin 3) (hi : i ≠ 0) :
      kinetics chainInput B c r q y i ≤ kinetics chainInput B c r q x i := by
    have ha : chainInput 1 i = 0 ∧ chainInput 2 i = 0 := by
      fin_cases i <;> first | contradiction | decide
    have hb : B 3 i ≤ chainInput 3 i := by
      obtain ⟨k, hk⟩ := H.loss i
      fin_cases k
      · exact absurd (hk.trans_eq (show chainInput 0 i = 0 by fin_cases i <;> decide))
          (Nat.not_lt_zero _)
      · exact absurd (hk.trans_eq ha.1) (Nat.not_lt_zero _)
      · exact absurd (hk.trans_eq ha.2) (Nat.not_lt_zero _)
      · exact hk.le
    simp only [eval_chain]
    refine add_le_add (add_le_add (add_le_add le_rfl ?_) ?_) ?_
    · exact mul_le_mul_of_nonneg_left h₀ (H.term_nonneg (ha.1.le.trans (Nat.zero_le _)))
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hy 0).le h₀ _)
        (H.term_nonneg (ha.2.le.trans (Nat.zero_le _)))
    · exact mul_le_mul_of_nonpos_left hp (H.term_nonpos hb)
  refine ⟨fun he => ?_, fun _ => h 1 (by decide), fun _ => h 2 (by decide)⟩
  simp only [eval_chain, he]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hp (H.term_nonneg (Nat.zero_le _)))

end ReactionFlow

end PartChain

section PartRectangleSigns

/-!
# The coefficient dichotomy for rectangular reactants

When X and Y both have a gain on their own input columns, those gains
produce 2X and 2Y. Let i and j count the Z molecules in the gain inputs.
The weight (i,j,1) assigns total weight one to each remaining input.
If the remaining X column produces Y, one can sign the weight and add
a nonnegative multiple of the Y coordinate so that no reaction has
negative weighted change. This contradicts rank and positive balance.
-/

namespace ReactionFlow.Rectangle

open Equiv

variable {B : Fin 4 → Fin 3 → ℕ} {c r : Fin 4 → ℝ} {q : Fin 3 → ℝ}

private theorem weights (a b : ℕ) (ha : a ≤ 2) :
    ∃ s t : ℝ, s ≠ 0 ∧ 0 ≤ t ∧ 0 ≤ s * (a - 1 : ℝ) + t ∧ 0 ≤ s * (b - 1 : ℝ) - t := by
  have ha' : (a : ℝ) ≤ 2 := by exact_mod_cast ha
  have ha₀ : 0 ≤ (a : ℝ) := by positivity
  rcases lt_trichotomy b 1 with h | h | h
  · have hb : (b : ℝ) = 0 := by exact_mod_cast (show b = 0 by omega)
    exact ⟨-1, 1, by norm_num, by norm_num, by linarith, by linarith⟩
  · have hb : (b : ℝ) = 1 := by exact_mod_cast h
    rcases le_total (a : ℝ) 1 with hh | hh
    · exact ⟨-1, 0, by norm_num, le_rfl, by linarith, by linarith⟩
    · exact ⟨1, 0, one_ne_zero, le_rfl, by linarith, by linarith⟩
  · have hb : 2 ≤ (b : ℝ) := by exact_mod_cast (show 2 ≤ b by omega)
    exact ⟨1, 1, one_ne_zero, zero_le_one, by linarith, by linarith⟩

private theorem incompatible (i j u v : ℕ) (hi : i + u = 1) (hj : j + v = 1)
    (H : Counter ![![1, 0, i], ![0, 1, j], ![1, 0, u], ![0, 1, v]] B c r q)
    (hx : 1 < B 0 0) (hy : 1 < B 1 1) (hc : 0 < B 2 1) : False := by
  have dim (k) : B k 0 + B k 1 + B k 2 ≤ 2 := by
    simpa only [Fin.sum_univ_three] using (H.dim k).2
  obtain ⟨x₀, x₁, x₂⟩ : B 0 0 = 2 ∧ B 0 1 = 0 ∧ B 0 2 = 0 := by
    have := dim 0
    omega
  obtain ⟨y₀, y₁, y₂⟩ : B 1 0 = 0 ∧ B 1 1 = 2 ∧ B 1 2 = 0 := by
    have := dim 1
    omega
  let d := fun k => i * B k 0 + j * B k 1 + B k 2
  have hd : d 2 ≤ 2 := by
    have ha := Nat.mul_le_mul_right (B 2 0) (show i ≤ 1 by omega)
    have hb := Nat.mul_le_mul_right (B 2 1) (show j ≤ 1 by omega)
    unfold d
    have := dim 2
    omega
  obtain ⟨s, t, hs, ht, ha, hb⟩ := weights (d 2) (d 3) hd
  obtain ⟨k, hk⟩ := H.neg ![s * i, s * j + t, s] (fun h => hs (congrFun h 2))
  have hu := congrArg (fun a : ℝ => s * a) (show (i : ℝ) + u = 1 by exact_mod_cast hi)
  have hv := congrArg (fun a : ℝ => s * a) (show (j : ℝ) + v = 1 by exact_mod_cast hj)
  have hc' : 1 ≤ (B 2 1 : ℝ) := by exact_mod_cast hc
  have hd' : 0 ≤ (B 3 1 : ℝ) := by positivity
  simp only [d, Nat.cast_add, Nat.cast_mul] at ha hb
  fin_cases k <;> simp [Fin.sum_univ_three, changeM, x₀, x₁, x₂, y₀, y₁, y₂] at hk
  · linarith only [hk]
  · linarith only [hk, ht]
  · linarith only [hk, hu, ha, mul_le_mul_of_nonneg_left hc' ht]
  · linarith only [hk, hv, hb, mul_nonneg ht hd']

private theorem clean (H : Counter squareInput B c r q)
    (hx : ¬ (B 0 0 ≤ 1 ∧ B 2 0 ≤ 1)) (hy : ¬ (B 1 1 ≤ 1 ∧ B 3 1 ≤ 1)) :
    B 0 1 = 0 ∧ B 2 1 = 0 := by
  have aux (p : Perm (Fin 4)) (i j u v : ℕ) (hi : i + u = 1) (hj : j + v = 1)
      (he : ∀ k l, squareInput (p k) l =
        ![![1, 0, i], ![0, 1, j], ![1, 0, u], ![0, 1, v]] k l)
      (x : 1 < B (p 0) 0) (y : 1 < B (p 1) 1) : B (p 2) 1 = 0 := by
    have h := H.reindex (Equiv.refl _) p
    rw [show (fun k l => squareInput (p k) (Equiv.refl _ l)) = _ from
      funext fun k => funext (he k)] at h
    by_contra! hb
    exact incompatible i j u v hi hj h x y (Nat.pos_of_ne_zero hb)
  have dx (k) : B k 0 + B k 1 + B k 2 ≤ 2 := by
    simpa only [Fin.sum_univ_three] using (H.dim k).2
  rcases show 1 < B 0 0 ∨ 1 < B 2 0 by omega with x | x
  · refine ⟨by have := dx 0; omega, ?_⟩
    rcases show 1 < B 1 1 ∨ 1 < B 3 1 by omega with y | y
    · exact aux (Equiv.refl _) 0 0 1 1 rfl rfl (by decide) x y
    · exact aux (swap 1 3) 0 1 1 0 rfl rfl (by decide) x y
  · refine ⟨?_, by have := dx 2; omega⟩
    rcases show 1 < B 1 1 ∨ 1 < B 3 1 by omega with y | y
    · exact aux (swap 0 2) 1 0 0 1 rfl rfl (by decide) x y
    · exact aux ((swap 0 2).trans (swap 1 3)) 1 1 0 0 rfl rfl (by decide) x y

/-- Label X and Y so that the X diagonal is nonpositive or both cross terms vanish. -/
theorem arrange (H : Counter squareInput B c r q) :
    ∃ B' c' r' q', Counter squareInput B' c' r' q' ∧
      ((B' 0 0 ≤ 1 ∧ B' 2 0 ≤ 1) ∨
        (B' 1 0 = 0 ∧ B' 3 0 = 0) ∧ (B' 0 1 = 0 ∧ B' 2 1 = 0)) := by
  by_cases hx : B 0 0 ≤ 1 ∧ B 2 0 ≤ 1
  · exact ⟨_, _, _, _, H, Or.inl hx⟩
  let p : Perm (Fin 4) := (swap 0 1).trans (swap 2 3)
  have h := H.reindex (swap 0 1) p
  have he : (fun k l => squareInput (p k) (swap 0 1 l)) = squareInput := by
    unfold p
    decide
  rw [he] at h
  by_cases hy : B 1 1 ≤ 1 ∧ B 3 1 ≤ 1
  · exact ⟨_, _, _, _, h, Or.inl hy⟩
  exact ⟨_, _, _, _, H, Or.inr ⟨clean h hy hx, clean H hx hy⟩⟩

end ReactionFlow.Rectangle

end PartRectangleSigns

section PartSquareData

/-!
# Rectangular reactants in scalar form

-/

namespace ReactionFlow.Square

open Filter Set Function
open scoped Topology

/-- Evaluate an affine function specified by its intercept and slope. -/
noncomputable def ev (a : ℝ × ℝ) (s : ℝ) := a.1 + a.2 * s

/-- Simultaneous returns to every phase. -/
def Returns (x y z : ℝ → ℝ) : Prop :=
  ∀ s : ℝ, ∃ φ : ℕ → ℝ, Tendsto φ atTop atTop ∧ Tendsto (x ∘ φ) atTop (𝓝 (x s)) ∧
    Tendsto (y ∘ φ) atTop (𝓝 (y s)) ∧ Tendsto (z ∘ φ) atTop (𝓝 (z s))

open scoped NNReal in
theorem returns_of_orbit {K : Set (Fin 3 → ℝ)} {V : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {f : ℝ → Fin 3 → ℝ} {L : ℝ≥0} (hf : Orbit V K f) (hl : LipschitzOnWith L V K)
    (hr : Revisits f) (i j k : Fin 3) :
    Returns (fun t => f t i) (fun t => f t j) (fun t => f t k) := by
  intro s
  have h : MapClusterPt (f s) atTop (fun n : ℕ => f (n + s)) := by
    apply mapClusterPt_iff_frequently.mpr
    intro U hU
    obtain ⟨δ, hd, hb⟩ := Metric.mem_nhds_iff.mp hU
    refine (hf.revisits_shift hl hr s δ hd).mono fun n hn => hb ?_
    simpa only [zero_add, Metric.mem_ball] using hn
  obtain ⟨φ,hf',hφ⟩ := h.exists_seq_tendsto
  refine ⟨fun n => (φ n : ℝ) + s,
    tendsto_atTop_add_const_right _ s (tendsto_natCast_atTop_atTop.comp hφ), ?_⟩
  exact ⟨tendsto_pi_nhds.mp hf' i, tendsto_pi_nhds.mp hf' j, tendsto_pi_nhds.mp hf' k⟩

/-- Scalar form for reactants X, Y, X+Z, Y+Z, with rates absorbed. -/
structure Model where
  x : ℝ → ℝ
  y : ℝ → ℝ
  z : ℝ → ℝ
  a : ℝ × ℝ
  b : ℝ × ℝ
  c : ℝ × ℝ
  d : ℝ × ℝ
  m : ℝ × ℝ
  n : ℝ × ℝ

noncomputable def Model.u (W : Model) (t : ℝ) := W.x t / W.y t

/-- The labels can be exchanged before constructing a model. -/
structure Valid (W : Model) : Prop where
  px : ∀ t, 0 < W.x t
  py : ∀ t, 0 < W.y t
  pz : ∀ t, 0 < W.z t
  dx : ∀ t, HasDerivAt W.x (ev W.a (W.z t) * W.x t + ev W.b (W.z t) * W.y t) t
  dy : ∀ t, HasDerivAt W.y (ev W.c (W.z t) * W.x t + ev W.d (W.z t) * W.y t) t
  dz : ∀ t, HasDerivAt W.z (ev W.m (W.z t) * W.x t + ev W.n (W.z t) * W.y t) t
  ret : Returns W.x W.y W.z
  nu : ¬ ∀ t, W.u t = W.u 0
  nz : ¬ ∀ t, W.z t = W.z 0
  nb : ∀ z, 0 < z → 0 ≤ ev W.b z
  nc : ∀ z, 0 < z → 0 ≤ ev W.c z
  nm : 0 ≤ W.m.1
  nn : 0 ≤ W.n.1
  cases : (∀ z, 0 < z → ev W.a z ≤ 0) ∨ (∀ z, ev W.b z = 0 ∧ ev W.c z = 0)
  ne : ∀ u z, 0 < u → 0 < z → ev W.a z * u + ev W.b z = 0 →
    ev W.c z * u + ev W.d z = 0 → ev W.m z * u + ev W.n z = 0 → False

end ReactionFlow.Square

end PartSquareData

section PartRectangle

/-!
# Passing from the network with rectangular reactants to a scalar model

The normalized variables are u = X/Y and z = Z. A common zero of
the three affine expressions would give an equilibrium at (u,1,z).
-/

namespace ReactionFlow

open Square

variable {B : Fin 4 → Fin 3 → ℕ} {c r : Fin 4 → ℝ} {q : Fin 3 → ℝ}

private theorem Rectangle.no_zero (H : Counter squareInput B c r q)
    (u z : ℝ) (hu : 0 < u) (hz : 0 < z) :
    let t := termC squareInput B c r q
    ¬ ∀ i, (t i 0 + t i 2 * z) * u + (t i 1 + t i 3 * z) = 0 := by
  intro t he
  apply H.ne ![u, 1, z] (by intro i; fin_cases i <;> simp [hu, hz])
  funext i
  simpa [eval_square, t] using he i

/-- A counterexample for the rectangular family supplies the scalar model
with strict positivity, both nonconstancy tests and the coefficient dichotomy. -/
theorem rectangleModel (H : Counter squareInput B c r q) : ∃ W : Model, Valid W := by
  obtain ⟨B, c, r, q, H, hc⟩ := Rectangle.arrange H
  obtain ⟨K, f, L, hK, hf, hl, hr, hi, hn⟩ := H.path
  let t := termC squareInput B c r q
  let a := fun i => (t i 0, t i 2)
  let b := fun i => (t i 1, t i 3)
  have hd (i : Fin 3) (s : ℝ) : HasDerivAt (fun v => f v i)
      (ev (a i) (f s 2) * f s 0 + ev (b i) (f s 2) * f s 1) s := by
    have e := hasDerivAt_pi.mp (hf s).1 i
    rw [eval_square] at e
    exact e
  let W : Model := ⟨fun s => f s 0, fun s => f s 1, fun s => f s 2,
    a 0, b 0, a 1, b 1, a 2, b 2⟩
  refine ⟨W, fun s => hn s 0, fun s => hn s 1, fun s => hn s 2, hd 0, hd 1, hd 2,
    returns_of_orbit hf hl hr 0 1 2, ?_, ?_, ?_, ?_, H.term_nonneg (Nat.zero_le _),
    H.term_nonneg (Nat.zero_le _), ?_, ?_⟩
  · intro h
    apply hf.no_ratio hK hl hr hi hn (a := ![1, 0, 0]) (b := ![0, 1, 0]) (by decide)
      (div_pos (hn 0 0) (hn 0 1))
    intro s
    simpa [Fin.prod_univ_three, Model.u, W] using (div_eq_iff (hn s 1).ne').mp (h s)
  · intro h
    apply hf.no_ratio hK hl hr hi hn (a := ![0, 0, 1]) (b := ![0, 0, 0]) (by decide) (hn 0 2)
    intro s
    simpa [Fin.prod_univ_three, W] using h s
  · exact fun z hz => add_nonneg (H.term_nonneg (Nat.zero_le _))
      (mul_nonneg (H.term_nonneg (Nat.zero_le _)) hz.le)
  · exact fun z hz => add_nonneg (H.term_nonneg (Nat.zero_le _))
      (mul_nonneg (H.term_nonneg (Nat.zero_le _)) hz.le)
  · rcases hc with h | ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩
    · exact Or.inl fun z hz => add_nonpos (H.term_nonpos h.1)
        (mul_nonpos_of_nonpos_of_nonneg (H.term_nonpos h.2) hz.le)
    · right
      intro z
      simp [W, ev, a, b, t, termC, h₁, h₂, h₃, h₄, squareInput, four, input]
  · intro u z hu hz h₀ h₁ h₂
    apply Rectangle.no_zero H u z hu hz
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂

end ReactionFlow

end PartRectangle

section PartSquareBarrier

/-!
# Phase recurrence and one-way barriers

-/

namespace ReactionFlow.Square

open Filter Set Function
open scoped Topology

/-- Phase returns for a scalar observable. -/
def Again (f : ℝ → ℝ) : Prop :=
  ∀ s : ℝ, ∃ φ : ℕ → ℝ, Tendsto φ atTop atTop ∧ Tendsto (f ∘ φ) atTop (𝓝 (f s))

variable {f a b : ℝ → ℝ}

lemma Again.neg (hr : Again f) : Again (fun t => -f t) := by
  intro s
  obtain ⟨φ, hφ, hz⟩ := hr s
  exact ⟨φ, hφ, hz.neg⟩

lemma Again.flat (hr : Again f) (hd : ∀ t, HasDerivAt f (b t) t)
    (hb : ∀ t, 0 ≤ b t) (t : ℝ) : b t = 0 := by
  have hm := monotone_of_hasDerivAt_nonneg hd hb
  apply IsLocalMin.hasDerivAt_eq_zero _ (hd t)
  apply Eventually.of_forall
  intro u
  obtain ⟨φ, hφ, hz⟩ := hr u
  exact ge_of_tendsto hz ((hφ.eventually (eventually_ge_atTop t)).mono fun _ hi => hm hi)

lemma Again.flat' (hr : Again f) (hd : ∀ t, HasDerivAt f (b t) t)
    (hb : ∀ t, b t ≤ 0) (t : ℝ) : b t = 0 :=
  neg_eq_zero.mp (hr.neg.flat (fun s => (hd s).neg) (fun s => neg_nonneg.mpr (hb s)) t)

/-- Values strictly between two observations. -/
def Inside (f : ℝ → ℝ) : Set ℝ :=
  {x | (∃ t, f t < x) ∧ ∃ t, x < f t}

lemma inside_subset (hc : Continuous f) : Inside f ⊆ range f := by
  rintro _ ⟨⟨i, hi⟩, j, hj⟩
  exact (isPreconnected_range hc).ordConnected.out (mem_range_self i) (mem_range_self j)
    ⟨hi.le, hj.le⟩

lemma inside_connected (f : ℝ → ℝ) : OrdConnected (Inside f) := by
  constructor
  rintro x ⟨⟨i, hi⟩, -⟩ y ⟨-, j, hj⟩ z ⟨hx, hy⟩
  exact ⟨⟨i, hi.trans_le hx⟩, j, hy.trans_lt hj⟩

lemma inside_nonempty (h : ¬ ∀ t, f t = f 0) : (Inside f).Nonempty := by
  obtain ⟨t, ht⟩ := not_forall.mp h
  rcases lt_or_gt_of_ne ht with hl | hg
  · obtain ⟨s, hs, hs'⟩ := exists_between hl
    exact ⟨s, ⟨t, hs⟩, 0, hs'⟩
  · obtain ⟨s, hs, hs'⟩ := exists_between hg
    exact ⟨s, ⟨0, hs⟩, t, hs'⟩

private noncomputable def weight (a : ℝ → ℝ) (t : ℝ) := Real.exp (-(∫ x in (0 : ℝ)..t, a x))

private lemma weight_pos (a : ℝ → ℝ) (t : ℝ) : 0 < weight a t :=
  Real.exp_pos _

private lemma weighted_deriv (ha : Continuous a)
    (hd : ∀ t, HasDerivAt f (a t * f t + b t) t) (t : ℝ) :
    HasDerivAt (fun t => weight a t * f t) (weight a t * b t) t := by
  have hp := intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable 0 t)
    ha.aestronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt
  unfold weight
  convert! hp.neg.exp.mul (hd t) using 1
  simp only [Pi.neg_apply]
  ring

private lemma barrier (hr : Again f) (ha : Continuous a)
    (hd : ∀ t, HasDerivAt f (a t * f t + b t) t) (hm : 0 ∈ Inside f)
    (hb : ∀ t, 0 ≤ b t) : False := by
  obtain ⟨⟨s, hs⟩, t, ht⟩ := hm
  obtain ⟨φ, hφ, hz⟩ := hr s
  obtain ⟨n, hn, hn'⟩ := ((hφ.eventually (eventually_ge_atTop t)).and
    (hz.eventually (gt_mem_nhds hs))).exists
  have h := monotone_of_hasDerivAt_nonneg (weighted_deriv ha hd)
    (fun i => mul_nonneg (weight_pos a i).le (hb i)) hn
  exact (mul_pos (weight_pos a t) ht).not_ge
    (h.trans (mul_nonpos_of_nonneg_of_nonpos (weight_pos _ _).le (le_of_lt hn')))

/-- A level visited on both sides has forcing terms of both signs. -/
lemma force_inside (hr : Again f) (ha : Continuous a)
    (hd : ∀ t, HasDerivAt f (a t * f t + b t) t) (hm : 0 ∈ Inside f) :
    0 ∈ Inside b := by
  constructor
  · by_contra! h
    exact barrier hr ha hd hm h
  · by_contra! h
    obtain ⟨⟨s, hs⟩, t, ht⟩ := hm
    refine barrier (b := fun t => -b t) hr.neg ha ?_
      ⟨⟨t, neg_neg_of_pos ht⟩, s, neg_pos.mpr hs⟩ (fun i => neg_nonneg.mpr (h i))
    intro i
    convert! (hd i).neg using 1
    ring

/-- A recurrent, nontrivial deviation that vanishes once cannot have
constant-sign forcing unless that forcing is zero at the visit. -/
lemma force_changes (hr : Again f) (ha : Continuous a)
    (hd : ∀ t, HasDerivAt f (a t * f t + b t) t) {s : ℝ} (hs : f s = 0)
    (hf : ¬ ∀ t, f t = 0) (hb : ∀ t, b t = 0 ∨ b s ≠ 0) : 0 ∈ Inside b := by
  by_cases h : b s = 0
  · have hz (t : ℝ) : b t = 0 := (hb t).resolve_right (not_not.mpr h)
    have hc := is_const_of_deriv_eq_zero
      (fun t => (weighted_deriv ha hd t).differentiableAt)
      (fun t => (weighted_deriv ha hd t).deriv.trans (by rw [hz t, mul_zero]))
    apply False.elim
    apply hf
    intro t
    have he : weight a t * f t = weight a s * f s := hc t s
    rw [hs, mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (weight_pos a t).ne'
  apply force_inside hr ha hd
  have hne : a s * f s + b s ≠ 0 := by simpa [hs] using h
  constructor
  · by_contra! hi
    have hmin : IsLocalMin f s := Eventually.of_forall fun i => hs.le.trans (hi i)
    exact hne (hmin.hasDerivAt_eq_zero (hd s))
  · by_contra! hi
    have hmax : IsLocalMax f s := Eventually.of_forall fun i => (hi i).trans hs.ge
    exact hne (hmax.hasDerivAt_eq_zero (hd s))

lemma force_not_constant {y : ℝ → ℝ} {k : ℝ} (hr : Again f) (ha : Continuous a)
    (hd : ∀ t, HasDerivAt f (a t * f t + b t) t) {s : ℝ} (hs : f s = 0)
    (hf : ¬ ∀ t, f t = 0) (hy : ∀ t, 0 < y t) (he : ∀ t, b t = y t * k) : False := by
  have hb (t : ℝ) : b t = 0 ∨ b s ≠ 0 := by
    by_cases hk : k = 0
    · left
      rw [he t, hk, mul_zero]
    · right
      rw [he s]
      exact mul_ne_zero (hy s).ne' hk
  obtain ⟨⟨i, hi⟩, j, hj⟩ := force_changes hr ha hd hs hf hb
  rw [he i] at hi
  rw [he j] at hj
  rcases le_total k 0 with hk | hk
  · exact hj.not_ge (mul_nonpos_of_nonneg_of_nonpos (hy j).le hk)
  · exact hi.not_ge (mul_nonneg (hy i).le hk)

lemma inside_of_factored {y z : ℝ → ℝ} {k w : ℝ} (hm : 0 ∈ Inside b)
    (hy : ∀ t, 0 < y t) (he : ∀ t, b t = y t * (k * (z t - w))) :
    w ∈ Inside z := by
  obtain ⟨⟨i, hi⟩, j, hj⟩ := hm
  rw [he i] at hi
  rw [he j] at hj
  have hi' := mul_neg_iff.mp (neg_of_mul_neg_right hi (hy i).le)
  have hj' := mul_pos_iff.mp (pos_of_mul_pos_right hj (hy j).le)
  rcases hi' with ⟨hk, hi'⟩ | ⟨hk, hi'⟩
  · exact ⟨⟨i, sub_neg.mp hi'⟩, j, sub_pos.mp (hj'.resolve_right
      (fun h => hk.not_ge h.1.le)).2⟩
  · exact ⟨⟨j, sub_neg.mp (hj'.resolve_left (fun h => hk.not_ge h.1.le)).2⟩,
      i, sub_pos.mp hi'⟩

end ReactionFlow.Square

end PartSquareBarrier

section PartSquareSys

/-!
# Scalar equations at a level and affine factorizations

-/

namespace ReactionFlow.Square

open Filter Set Function
open scoped Topology

namespace Model

noncomputable def P (W : Model) (s : ℝ) := W.b.1 + (W.a.1 - W.d.1) * s - W.c.1 * s ^ 2
noncomputable def Q (W : Model) (s : ℝ) := W.b.2 + (W.a.2 - W.d.2) * s - W.c.2 * s ^ 2
noncomputable def H (W : Model) (s z : ℝ) :=
  ev W.b z + (ev W.a z - ev W.d z) * s - ev W.c z * s ^ 2
noncomputable def G (W : Model) (z s : ℝ) := ev W.m z * s + ev W.n z
noncomputable def h (W : Model) (s : ℝ) := -W.P s / W.Q s
noncomputable def g (W : Model) (z : ℝ) := -ev W.n z / ev W.m z

lemma affine (W : Model) (s z : ℝ) : W.H s z = W.P s + W.Q s * z := by
  unfold H P Q ev
  ring

lemma factorH {W : Model} {s : ℝ} (hs : W.Q s ≠ 0) (z : ℝ) :
    W.H s z = W.Q s * (z - W.h s) := by
  rw [W.affine]
  unfold h
  field_simp
  ring

lemma factorG {W : Model} {z : ℝ} (hz : ev W.m z ≠ 0) (s : ℝ) :
    W.G z s = ev W.m z * (s - W.g z) := by
  unfold G g
  field_simp
  ring

end Model

namespace Valid

variable {W : Model} (v : Valid W)
include v

lemma pu (t : ℝ) : 0 < W.u t := div_pos (v.px t) (v.py t)

lemma uy (t : ℝ) : W.u t * W.y t = W.x t := div_mul_cancel₀ _ (v.py t).ne'

lemma du (t : ℝ) : HasDerivAt W.u (W.H (W.u t) (W.z t)) t := by
  have hy := (v.py t).ne'
  unfold Model.u Model.H
  convert! (v.dx t).div (v.dy t) hy using 1
  field_simp
  ring

lemma dz' (t : ℝ) : HasDerivAt W.z (W.y t * W.G (W.z t) (W.u t)) t := by
  convert! v.dz t using 1
  unfold Model.G
  rw [← v.uy t]
  ring

lemma cx : Continuous W.x := continuous_iff_continuousAt.mpr fun t => (v.dx t).continuousAt

lemma cy : Continuous W.y := continuous_iff_continuousAt.mpr fun t => (v.dy t).continuousAt

lemma cz : Continuous W.z := continuous_iff_continuousAt.mpr fun t => (v.dz t).continuousAt

lemma cu : Continuous W.u := continuous_iff_continuousAt.mpr fun t => (v.du t).continuousAt

lemma levelU (s t : ℝ) :
    HasDerivAt (fun i => W.x i - s * W.y i)
      ((ev W.a (W.z t) - s * ev W.c (W.z t)) * (W.x t - s * W.y t)
        + W.y t * W.H s (W.z t)) t := by
  convert! (v.dx t).sub ((v.dy t).const_mul s) using 1
  unfold Model.H
  ring

lemma levelZ (s t : ℝ) :
    HasDerivAt (fun i => W.z i - s)
      ((W.m.2 * W.x t + W.n.2 * W.y t) * (W.z t - s) + W.y t * W.G s (W.u t)) t := by
  convert! (v.dz t).sub_const s using 1
  unfold Model.G ev
  rw [← v.uy t]
  ring

end Valid

end ReactionFlow.Square

end PartSquareSys

section PartSquareRoots

/-!
# The two nullclines on the observed ranges

-/

namespace ReactionFlow.Square

open Filter Set Function
open scoped Topology

variable {W : Model}

lemma ev_cont (p : ℝ × ℝ) : Continuous (ev p) := by unfold ev; fun_prop

lemma Model.contQ (W : Model) : Continuous W.Q := by unfold Q; fun_prop

lemma Model.contP (W : Model) : Continuous W.P := by unfold P; fun_prop

lemma uniform_sign {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hne : ∀ s ∈ range f, g s ≠ 0) :
    (∀ s ∈ range f, 0 < g s) ∨ ∀ s ∈ range f, g s < 0 := by
  by_contra! h
  obtain ⟨⟨_, ⟨i, rfl⟩, hi⟩, _, ⟨j, rfl⟩, hj⟩ := h
  have hzero : (0 : ℝ) ∈ range (g ∘ f) :=
    (isPreconnected_range (hg.comp hf)).ordConnected.out (mem_range_self i) (mem_range_self j)
      ⟨hi, hj⟩
  obtain ⟨k, hk⟩ := hzero
  exact hne _ (mem_range_self k) hk

namespace Valid

variable (v : Valid W)
include v

private lemma ca (s : ℝ) :
    Continuous (fun t => ev W.a (W.z t) - s * ev W.c (W.z t)) :=
  ((ev_cont _).comp v.cz).sub (continuous_const.mul ((ev_cont _).comp v.cz))

private lemma cm : Continuous (fun t => W.m.2 * W.x t + W.n.2 * W.y t) :=
  (continuous_const.mul v.cx).add (continuous_const.mul v.cy)

private lemma retU (s : ℝ) : Again (fun i => W.x i - s * W.y i) := by
  intro t
  obtain ⟨φ, hφ, hx, hy, _⟩ := v.ret t
  exact ⟨φ, hφ, hx.sub (tendsto_const_nhds.mul hy)⟩

private lemma retZ (s : ℝ) : Again (fun i => W.z i - s) := by
  intro t
  obtain ⟨φ, hφ, _, _, hz⟩ := v.ret t
  exact ⟨φ, hφ, hz.sub tendsto_const_nhds⟩

lemma qne (s : ℝ) (hs : s ∈ range W.u) : W.Q s ≠ 0 := by
  obtain ⟨t, rfl⟩ := hs
  intro hq
  refine force_not_constant (k := W.P (W.u t)) (v.retU _) (v.ca _)
    (v.levelU _) (s := t) (sub_eq_zero.mpr (v.uy t).symm) ?_ v.py ?_
  · intro he
    have hu (i : ℝ) : W.u i = W.u t :=
      (div_eq_iff (v.py i).ne').mpr (sub_eq_zero.mp (he i))
    exact v.nu (fun i => (hu i).trans (hu 0).symm)
  · intro i
    rw [W.affine, hq, zero_mul, add_zero]

lemma mne (s : ℝ) (hs : s ∈ range W.z) : ev W.m s ≠ 0 := by
  obtain ⟨t, rfl⟩ := hs
  intro hm
  refine force_not_constant (k := ev W.n (W.z t)) (v.retZ _) v.cm
    (v.levelZ (W.z t)) (s := t) (sub_self _) ?_ v.py ?_
  · intro he
    exact v.nz (fun i => (sub_eq_zero.mp (he i)).trans (sub_eq_zero.mp (he 0)).symm)
  · intro i
    unfold Model.G
    rw [hm, zero_mul, zero_add]

lemma mapH : MapsTo W.h (Inside W.u) (Inside W.z) := by
  intro s hs
  have hq := v.qne _ (inside_subset v.cu hs)
  have hand : 0 ∈ Inside (fun i => W.x i - s * W.y i) := by
    obtain ⟨⟨i, hi⟩, j, hj⟩ := hs
    exact ⟨⟨i, sub_neg.mpr ((div_lt_iff₀ (v.py i)).mp hi)⟩, j,
      sub_pos.mpr ((lt_div_iff₀ (v.py j)).mp hj)⟩
  refine inside_of_factored (k := W.Q s)
    (force_inside (v.retU s) (v.ca s) (v.levelU s) hand) v.py ?_
  intro i
  rw [Model.factorH hq]

lemma mapG : MapsTo W.g (Inside W.z) (Inside W.u) := by
  intro s hs
  have hm := v.mne _ (inside_subset v.cz hs)
  have hand : 0 ∈ Inside (fun i => W.z i - s) := by
    obtain ⟨⟨i, hi⟩, j, hj⟩ := hs
    exact ⟨⟨i, sub_neg.mpr hi⟩, j, sub_pos.mpr hj⟩
  refine inside_of_factored (k := ev W.m s)
    (force_inside (v.retZ s) v.cm (v.levelZ s) hand) v.py ?_
  intro i
  rw [Model.factorG hm]

lemma ch (s : ℝ) (hs : s ∈ range W.u) : ContinuousAt W.h s :=
  W.contP.neg.continuousAt.div W.contQ.continuousAt (v.qne _ hs)

lemma cg (s : ℝ) (hs : s ∈ range W.z) : ContinuousAt W.g s :=
  (ev_cont _).neg.continuousAt.div (ev_cont _).continuousAt (v.mne _ hs)

lemma u_pos {s : ℝ} (hs : s ∈ range W.u) : 0 < s := by
  obtain ⟨i, rfl⟩ := hs
  exact v.pu i

lemma z_pos {s : ℝ} (hs : s ∈ range W.z) : 0 < s := by
  obtain ⟨i, rfl⟩ := hs
  exact v.pz i

lemma hzero {s : ℝ} (hs : s ∈ range W.u) : W.H s (W.h s) = 0 := by
  rw [Model.factorH (v.qne _ hs), sub_self, mul_zero]

lemma gzero {s : ℝ} (hs : s ∈ range W.z) : W.G s (W.g s) = 0 := by
  rw [Model.factorG (v.mne _ hs), sub_self, mul_zero]

end Valid

end ReactionFlow.Square

end PartSquareRoots

section PartSquarePotential

/-!
# A recurrent potential excludes matching signs

-/

namespace ReactionFlow.Square

open Filter Set Function
open scoped Topology

open MeasureTheory

/-- A primitive need only be regular on the observed range. -/
noncomputable def prim (f : ℝ → ℝ) (a b : ℝ) := ∫ t in a..b, f t

variable {a b : ℝ} {f g : ℝ → ℝ}

lemma between_obs (hc : Continuous g) (ha : a ∈ range g) (hb : b ∈ range g) :
    uIcc a b ⊆ range g :=
  (isPreconnected_range hc).ordConnected.uIcc_subset ha hb

lemma prim_deriv (hc : Continuous g) (ha : a ∈ range g) (hb : b ∈ range g)
    (hm : Measurable f) (hf : ∀ t ∈ range g, ContinuousAt f t) :
    HasDerivAt (prim f a) (f b) b := by
  have h : ContinuousOn f (uIcc a b) :=
    fun t ht => (hf t (between_obs hc ha hb ht)).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right h.intervalIntegrable
    hm.aestronglyMeasurable.stronglyMeasurableAtFilter (hf b hb)

variable {W : Model}

/-- A choice of sign for the slope of the ratio equation. -/
def PositiveQ (W : Model) (σ : ℝ) : Prop := ∀ s ∈ range W.u, 0 < σ * W.Q s

/-- Opposite signs of the two off-diagonal terms. -/
def NegativeM (W : Model) (σ : ℝ) : Prop := ∀ z ∈ range W.z, σ * ev W.m z < 0

namespace Valid

variable (v : Valid W)
include v

private lemma dH (t : ℝ) :
    HasDerivAt (prim W.h (W.u 0)) (W.h (W.u t)) (W.u t) :=
  prim_deriv v.cu (mem_range_self _) (mem_range_self _)
    (W.contP.neg.measurable.div W.contQ.measurable) v.ch

private lemma dG (t : ℝ) :
    HasDerivAt (prim W.g (W.z 0)) (W.g (W.z t)) (W.z t) :=
  prim_deriv v.cz (mem_range_self _) (mem_range_self _)
    ((ev_cont _).neg.measurable.div (ev_cont _).measurable) v.cg

private noncomputable def potential (W : Model) (σ i : ℝ) :=
  σ * (W.u i * W.z i - prim W.h (W.u 0) (W.u i) - prim W.g (W.z 0) (W.z i))

private noncomputable def gain (W : Model) (σ i : ℝ) :=
  σ * W.Q (W.u i) * (W.z i - W.h (W.u i)) ^ 2 +
    W.y i * (σ * ev W.m (W.z i)) * (W.u i - W.g (W.z i)) ^ 2

private lemma rec_potential (σ : ℝ) : Again (potential W σ) := by
  intro t
  obtain ⟨φ, hφ, hx, hy, hz⟩ := v.ret t
  have hu : Tendsto (W.u ∘ φ) atTop (𝓝 (W.u t)) := hx.div hy (v.py t).ne'
  exact ⟨φ, hφ, tendsto_const_nhds.mul (((hu.mul hz).sub
    ((v.dH t).continuousAt.tendsto.comp hu)).sub ((v.dG t).continuousAt.tendsto.comp hz))⟩

private lemma dpotential (σ t : ℝ) :
    HasDerivAt (potential W σ) (gain W σ t) t := by
  have hu := v.du t
  have hz := v.dz' t
  rw [Model.factorH (v.qne _ (mem_range_self _))] at hu
  rw [Model.factorG (v.mne _ (mem_range_self _))] at hz
  unfold potential gain
  convert! (((hu.mul hz).sub ((v.dH t).comp t hu)).sub
    ((v.dG t).comp t hz)).const_mul σ using 1
  ring

lemma equal_sign {σ : ℝ} (hq : PositiveQ W σ)
    (hm : ∀ z ∈ range W.z, 0 < σ * ev W.m z) : False := by
  have hz (i : ℝ) : 0 ≤ W.y i * (σ * ev W.m (W.z i)) * (W.u i - W.g (W.z i)) ^ 2 :=
    mul_nonneg (mul_pos (v.py i) (hm _ (mem_range_self i))).le (sq_nonneg _)
  have hu (i : ℝ) : 0 ≤ σ * W.Q (W.u i) * (W.z i - W.h (W.u i)) ^ 2 :=
    mul_nonneg (hq _ (mem_range_self i)).le (sq_nonneg _)
  have hf := (v.rec_potential σ).flat (v.dpotential σ) fun i => add_nonneg (hu i) (hz i)
  apply v.nu
  refine fun t => is_const_of_deriv_eq_zero (fun i => (v.du i).differentiableAt) ?_ t 0
  intro i
  have hh := (add_eq_zero_iff_of_nonneg (hu i) (hz i)).mp (hf i)
  have he := (mul_eq_zero.mp hh.1).resolve_left (hq _ (mem_range_self i)).ne'
  rw [(v.du i).deriv, Model.factorH (v.qne _ (mem_range_self _)),
    sq_eq_zero_iff.mp he, mul_zero]

end Valid

end ReactionFlow.Square

end PartSquarePotential

section PartSquarePivot

/-!
# A crossing of the two nullclines for opposite signs

-/

namespace ReactionFlow.Square

open Filter Set Function
open scoped Topology

/-- The two nullclines intersect over the observed ranges. -/
structure Pivot (W : Model) (t w : ℝ) : Prop where
  ht : t ∈ range W.u
  hw : w ∈ range W.z
  root : W.H t w = 0
  gt : W.g w = t

variable {W : Model} {σ t w : ℝ}

lemma PositiveQ.ne (hq : PositiveQ W σ) : σ ≠ 0 :=
  left_ne_zero_of_mul (hq _ (mem_range_self 0)).ne'

lemma Model.root_identity (hr : W.H t w = 0) (s : ℝ) :
    t * W.H s w = (t - s) * (ev W.b w + ev W.c w * t * s) := by
  unfold H at *
  linear_combination s * hr

namespace Valid

variable (v : Valid W)
include v

lemma qsign : ∃ σ : ℝ, PositiveQ W σ := by
  rcases uniform_sign v.cu W.contQ v.qne with hp | hn
  · exact ⟨1, fun s hs => by simpa using hp s hs⟩
  · exact ⟨-1, fun s hs => by simpa using hn s hs⟩

lemma msign (hq : PositiveQ W σ) : NegativeM W σ := by
  have he : Continuous (fun z => σ * ev W.m z) := continuous_const.mul (ev_cont _)
  exact (uniform_sign v.cz he (fun z hz => mul_ne_zero hq.ne (v.mne z hz))).resolve_left
    (v.equal_sign hq)

private lemma hdifference (hq : PositiveQ W σ) {s : ℝ} (hs : s ∈ Inside W.u)
    (ht : t ∈ Inside W.u) (hle : s ≤ t) : 0 ≤ σ * (W.h t - W.h s) := by
  have hsr := inside_subset v.cu hs
  have htr := inside_subset v.cu ht
  have hw := v.z_pos (inside_subset v.cz (v.mapH ht))
  have han : 0 ≤ W.H s (W.h t) := by
    apply nonneg_of_mul_nonneg_right _ (v.u_pos htr)
    rw [Model.root_identity (v.hzero htr)]
    exact mul_nonneg (sub_nonneg.mpr hle) (add_nonneg (v.nb _ hw)
      (mul_nonneg (mul_nonneg (v.nc _ hw) (v.u_pos htr).le) (v.u_pos hsr).le))
  rw [Model.factorH (v.qne _ hsr)] at han
  apply nonneg_of_mul_nonneg_right _ (hq _ hsr)
  convert! mul_nonneg (sq_nonneg σ) han using 1
  ring

private lemma gdifference {z : ℝ} (hz : z ∈ range W.z) (hw : w ∈ range W.z) :
    w * ev W.m z * (W.g z - W.g w) = (z - w) * (W.m.1 * W.g w + W.n.1) := by
  have he := v.gzero hz
  have he' := v.gzero hw
  unfold Model.G ev at *
  linear_combination w * he - z * he'

private lemma gmonotone (hm : NegativeM W σ) {z : ℝ} (hz : z ∈ range W.z)
    (hw : w ∈ Inside W.z) (hle : 0 ≤ σ * (z - w)) : W.g z ≤ W.g w := by
  have hneg := mul_neg_of_pos_of_neg (v.z_pos (inside_subset v.cz hw)) (hm _ hz)
  have hg := v.u_pos (inside_subset v.cu (v.mapG hw))
  apply sub_nonpos.mp
  apply nonpos_of_mul_nonneg_right _ hneg
  rw [show w * (σ * ev W.m z) * (W.g z - W.g w) =
    σ * (w * ev W.m z * (W.g z - W.g w)) by ring,
    v.gdifference hz (inside_subset v.cz hw), ← mul_assoc]
  exact mul_nonneg hle (add_nonneg (mul_nonneg v.nm hg.le) v.nn)

lemma residual (hm : NegativeM W σ) (hp : Pivot W t w) {z : ℝ} (hz : z ∈ range W.z) :
    σ * (z - w) * (W.g z - t) ≤ 0 := by
  have hneg := mul_neg_of_pos_of_neg (v.z_pos hp.hw) (hm _ hz)
  have hid := v.gdifference hz hp.hw
  rw [hp.gt] at hid
  apply nonpos_of_mul_nonneg_right _ hneg
  rw [show w * (σ * ev W.m z) * (σ * (z - w) * (W.g z - t)) =
    σ ^ 2 * (z - w) * (w * ev W.m z * (W.g z - t)) by ring, hid]
  rw [show σ ^ 2 * (z - w) * ((z - w) * (W.m.1 * t + W.n.1)) =
    (σ * (z - w)) ^ 2 * (W.m.1 * t + W.n.1) by ring]
  exact mul_nonneg (sq_nonneg _) (add_nonneg (mul_nonneg v.nm (v.u_pos hp.ht).le) v.nn)

lemma pivot (hq : PositiveQ W σ) (hm : NegativeM W σ) : ∃ t w, Pivot W t w := by
  let F := W.g ∘ W.h
  have hc : ContinuousOn F (Inside W.u) := by
    intro s hs
    exact ((v.cg _ (inside_subset v.cz (v.mapH hs))).comp
      (v.ch _ (inside_subset v.cu hs))).continuousWithinAt
  have hanti : AntitoneOn F (Inside W.u) := fun _ hs _ ht hle =>
    v.gmonotone hm (inside_subset v.cz (v.mapH ht)) (v.mapH hs)
      (v.hdifference hq hs ht hle)
  obtain ⟨s, hs⟩ := inside_nonempty v.nu
  have hF : F s ∈ Inside W.u := v.mapG (v.mapH hs)
  have hfix : ∃ t ∈ Inside W.u, IsFixedPt F t := by
    rcases le_total s (F s) with h | h
    · have hsub := (inside_connected W.u).uIcc_subset hs hF
      obtain ⟨t, ht, hf⟩ := exists_mem_uIcc_isFixedPt (hc.mono hsub) h (hanti hs hF h)
      exact ⟨t, hsub ht, hf⟩
    · have hsub := (inside_connected W.u).uIcc_subset hF hs
      obtain ⟨t, ht, hf⟩ := exists_mem_uIcc_isFixedPt (hc.mono hsub) (hanti hF hs h) h
      exact ⟨t, hsub ht, hf⟩
  obtain ⟨t, ht, hf⟩ := hfix
  have htr := inside_subset v.cu ht
  exact ⟨t, W.h t, htr, inside_subset v.cz (v.mapH ht), v.hzero htr, hf⟩

lemma x_not_zero (hp : Pivot W t w) : ev W.a w * t + ev W.b w ≠ 0 := by
  intro he
  have hz := v.gzero hp.hw
  rw [hp.gt] at hz
  apply v.ne t w (v.u_pos hp.ht) (v.z_pos hp.hw) he _ hz
  have hr := hp.root
  unfold Model.H at hr
  apply (mul_eq_zero.mp (show t * (ev W.c w * t + ev W.d w) = 0 by
    linear_combination he - hr)).resolve_left (v.u_pos hp.ht).ne'

end Valid

end ReactionFlow.Square

end PartSquarePivot

section PartSquareDensity

/-!
# Strict sign of the integral density on each open segment

-/

namespace ReactionFlow.Square

open Filter Set Function
open scoped Topology

namespace Model

/-- Positive reciprocal weight, up to the common scale. -/
noncomputable def R (W : Model) (σ s : ℝ) := σ / W.Q s

noncomputable def vx (W : Model) (i : ℝ) :=
  ev W.a (W.z i) * W.x i + ev W.b (W.z i) * W.y i

noncomputable def vy (W : Model) (i : ℝ) :=
  ev W.c (W.z i) * W.x i + ev W.d (W.z i) * W.y i

/-- The first two derivatives after removing the mixed term. -/
noncomputable def density (W : Model) (σ w i s : ℝ) :=
  W.vx i * W.R σ s - W.vy i * (s * W.R σ s) - W.y i * (σ * (W.z i - w))

end Model

variable {W : Model} {σ s t w : ℝ}

private lemma affine_zero {p : ℝ × ℝ} (ha : ∀ z, 0 < z → ev p z ≤ 0)
    {z : ℝ} (hz : 0 < z) (he : ev p z = 0) (w : ℝ) : ev p w = 0 := by
  have hl := ha (z / 2) (half_pos hz)
  have hr := ha (2 * z) (by positivity)
  unfold ev at *
  have hmul : p.2 * z = 0 := by linarith
  have h : p.2 = 0 := (mul_eq_zero.mp hmul).resolve_right hz.ne'
  rw [h, zero_mul, add_zero] at he ⊢
  exact he

namespace Valid

variable (v : Valid W)
include v

private lemma strict_pair (hp : Pivot W t w) (ha : ∀ z, 0 < z → ev W.a z ≤ 0)
    {z : ℝ} (hz : 0 < z) :
    ev W.a z < 0 ∨ 0 < ev W.b w := by
  rcases (ha z hz).lt_or_eq with h | h
  · exact .inl h
  · right
    apply (v.nb w (v.z_pos hp.hw)).lt_of_ne
    intro hb
    apply v.x_not_zero hp
    rw [affine_zero ha hz h w, zero_mul, zero_add, hb]

private lemma core_sign (hp : Pivot W t w) (ha : ∀ z, 0 < z → ev W.a z ≤ 0)
    {z u δ : ℝ} (hz : 0 < z) (hs : 0 < s)
    (hu : 0 < δ * (u - s)) (ht : 0 < δ * (s - t)) :
    δ * ((ev W.a z - s * ev W.c z) * (u - s) + W.H s w) < 0 := by
  have ht' := v.u_pos hp.ht
  have hw := v.z_pos hp.hw
  have hc := mul_nonneg hs.le (v.nc _ hz)
  have hd := mul_nonneg (mul_nonneg (v.nc _ hw) ht'.le) hs.le
  apply neg_pos.mp
  apply pos_of_mul_pos_right _ ht'.le
  rw [show t * -(δ * ((ev W.a z - s * ev W.c z) * (u - s) + W.H s w)) =
    t * ((s * ev W.c z - ev W.a z) * (δ * (u - s))) - δ * (t * W.H s w) by ring,
    Model.root_identity hp.root]
  rw [show δ * ((t - s) * (ev W.b w + ev W.c w * t * s)) =
    -(δ * (s - t) * (ev W.b w + ev W.c w * t * s)) by ring, sub_neg_eq_add]
  rcases v.strict_pair hp ha hz with hl | hr
  · exact add_pos_of_pos_of_nonneg
      (mul_pos ht' (mul_pos (sub_pos.mpr (hl.trans_le hc)) hu))
      (mul_nonneg ht.le (add_nonneg (v.nb _ hw) hd))
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg ht'.le (mul_nonneg (sub_nonneg.mpr ((ha _ hz).trans hc)) hu.le))
      (mul_pos ht (add_pos_of_pos_of_nonneg hr hd))

private lemma density_formula (i : ℝ) (hs : s ∈ range W.u) (σ w : ℝ) :
    W.density σ w i s = (W.y i * W.R σ s) *
      ((ev W.a (W.z i) - s * ev W.c (W.z i)) * (W.u i - s) + W.H s w) := by
  have hq : W.R σ s * W.Q s = σ := div_mul_cancel₀ _ (v.qne _ hs)
  have he : W.H s (W.z i) = W.H s w + W.Q s * (W.z i - w) := by
    rw [W.affine, W.affine]
    ring
  unfold Model.density Model.vx Model.vy
  rw [← v.uy i]
  unfold Model.H at he ⊢
  linear_combination W.y i * W.R σ s * he + W.y i * (W.z i - w) * hq

lemma density_sign (hp : Pivot W t w) (ha : ∀ z, 0 < z → ev W.a z ≤ 0)
    (hq : PositiveQ W σ) (i : ℝ) (hs : s ∈ range W.u) {δ : ℝ}
    (hu : 0 < δ * (W.u i - s)) (ht : 0 < δ * (s - t)) :
    δ * W.density σ w i s < 0 := by
  have hR : 0 < W.R σ s := div_pos_iff.mpr (mul_pos_iff.mp (hq _ hs))
  rw [v.density_formula i hs, mul_left_comm]
  exact mul_neg_of_pos_of_neg (mul_pos (v.py i) hR)
    (v.core_sign hp ha (v.pz i) (v.u_pos hs) hu ht)

end Valid

end ReactionFlow.Square

end PartSquareDensity

section PartSquareIntegral

/-!
# The oriented integral and the remaining scalar term

-/

namespace ReactionFlow.Square

open Filter Set Function
open scoped Topology

open MeasureTheory

namespace Model

noncomputable def S (W : Model) (σ s : ℝ) := s * W.R σ s

noncomputable def Z (W : Model) (σ w z : ℝ) := σ * (z - w) / ev W.m z

noncomputable def loss (W : Model) (σ t w i : ℝ) :=
  prim (W.density σ w i) t (W.u i) +
    W.y i * (σ * (W.z i - w) * (W.g (W.z i) - t))

end Model

variable {W : Model} {σ t w : ℝ}

namespace Valid

variable (v : Valid W)
include v

lemma cR (σ : ℝ) (s : ℝ) (hs : s ∈ range W.u) : ContinuousAt (W.R σ) s :=
  continuousAt_const.div W.contQ.continuousAt (v.qne _ hs)

lemma cS (σ : ℝ) (s : ℝ) (hs : s ∈ range W.u) : ContinuousAt (W.S σ) s :=
  continuousAt_id.mul (v.cR σ s hs)

lemma cZ (σ w z : ℝ) (hz : z ∈ range W.z) : ContinuousAt (W.Z σ w) z :=
  (continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).div
    (ev_cont _).continuousAt (v.mne _ hz)

private lemma integralR (hp : Pivot W t w) (σ i : ℝ) :
    IntervalIntegrable (W.R σ) MeasureTheory.volume t (W.u i) := by
  apply ContinuousOn.intervalIntegrable
  intro s hs
  exact (v.cR σ s (between_obs v.cu hp.ht (mem_range_self _) hs)).continuousWithinAt

private lemma integralS (hp : Pivot W t w) (σ i : ℝ) :
    IntervalIntegrable (W.S σ) MeasureTheory.volume t (W.u i) := by
  apply ContinuousOn.intervalIntegrable
  intro s hs
  exact (v.cS σ s (between_obs v.cu hp.ht (mem_range_self _) hs)).continuousWithinAt

private lemma integralDensity (hp : Pivot W t w) (σ i : ℝ) :
    IntervalIntegrable (W.density σ w i) MeasureTheory.volume t (W.u i) :=
  (((v.integralR hp σ i).const_mul (W.vx i)).sub
    ((v.integralS hp σ i).const_mul (W.vy i))).sub intervalIntegrable_const

lemma loss_formula (hp : Pivot W t w) (σ i : ℝ) :
    W.loss σ t w i = W.vx i * prim (W.R σ) t (W.u i) -
      W.vy i * prim (W.S σ) t (W.u i) -
      W.y i * (σ * (W.z i - w) * (W.u i - W.g (W.z i))) := by
  have hR := (v.integralR hp σ i).const_mul (W.vx i)
  have hS := (v.integralS hp σ i).const_mul (W.vy i)
  unfold Model.loss prim Model.density
  change (∫ s in t..W.u i, W.vx i * W.R σ s - W.vy i * W.S σ s -
    W.y i * (σ * (W.z i - w))) + _ = _
  rw [intervalIntegral.integral_sub (hR.sub hS) intervalIntegrable_const,
    intervalIntegral.integral_sub hR hS, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma segment_neg (hp : Pivot W t w) (ha : ∀ z, 0 < z → ev W.a z ≤ 0)
    (hq : PositiveQ W σ) (i : ℝ) (hne : W.u i ≠ t) :
    prim (W.density σ w i) t (W.u i) < 0 := by
  have hsub := between_obs v.cu hp.ht (mem_range_self i)
  have hint := v.integralDensity hp σ i
  unfold prim
  rcases hne.lt_or_gt with hi | hi
  · rw [intervalIntegral.integral_symm, neg_lt_zero]
    apply intervalIntegral.intervalIntegral_pos_of_pos_on hint.symm _ hi
    intro s hs
    have hr := hsub (mem_uIcc.mpr (.inr ⟨hs.1.le, hs.2.le⟩))
    have hd := v.density_sign hp ha hq i hr (δ := -1) (by linarith [hs.1]) (by linarith [hs.2])
    simpa using hd
  · apply neg_pos.mp
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.intervalIntegral_pos_of_pos_on hint.neg _ hi
    intro s hs
    have hr := hsub (mem_uIcc.mpr (.inl ⟨hs.1.le, hs.2.le⟩))
    have hd := v.density_sign hp ha hq i hr (δ := 1)
      (by simpa using hs.2) (by simpa using hs.1)
    simpa using hd

lemma loss_nonpos (hp : Pivot W t w) (ha : ∀ z, 0 < z → ev W.a z ≤ 0)
    (hq : PositiveQ W σ) (i : ℝ) : W.loss σ t w i ≤ 0 := by
  apply add_nonpos _ (mul_nonpos_of_nonneg_of_nonpos (v.py i).le
    (v.residual (v.msign hq) hp (mem_range_self i)))
  by_cases he : W.u i = t
  · rw [he, prim, intervalIntegral.integral_same]
  exact (v.segment_neg hp ha hq i he).le

lemma loss_strict (hp : Pivot W t w) (ha : ∀ z, 0 < z → ev W.a z ≤ 0)
    (hq : PositiveQ W σ) (i : ℝ) (hne : W.u i ≠ t) : W.loss σ t w i < 0 :=
  add_neg_of_neg_of_nonpos (v.segment_neg hp ha hq i hne)
    (mul_nonpos_of_nonneg_of_nonpos (v.py i).le
      (v.residual (v.msign hq) hp (mem_range_self i)))

end Valid

end ReactionFlow.Square

end PartSquareIntegral

section PartSquareDiagonal

/-!
# The diagonal rectangle has no such recurrent orbit

-/

namespace ReactionFlow.Square

open Filter Set Function
open scoped Topology

variable {W : Model} {t w : ℝ}

namespace Valid

variable (v : Valid W)
include v

private lemma rec_log : Again (fun i => W.d.2 * Real.log (W.x i) -
    W.a.2 * Real.log (W.y i)) := by
  intro t
  obtain ⟨φ, hφ, hx, hy, _⟩ := v.ret t
  exact ⟨φ, hφ, (tendsto_const_nhds.mul (hx.log (v.px t).ne')).sub
    (tendsto_const_nhds.mul (hy.log (v.py t).ne'))⟩

private lemma dlog (hb : ∀ z, ev W.b z = 0 ∧ ev W.c z = 0) (w i : ℝ) :
    HasDerivAt (fun i => W.d.2 * Real.log (W.x i) - W.a.2 * Real.log (W.y i))
      (W.d.2 * ev W.a w - W.a.2 * ev W.d w) i := by
  have hx := (v.px i).ne'
  have hy := (v.py i).ne'
  convert! (((v.dx i).log hx).const_mul W.d.2).sub
    (((v.dy i).log hy).const_mul W.a.2) using 1
  rw [(hb _).1, (hb _).2, zero_mul, zero_mul, add_zero, zero_add,
    mul_div_cancel_right₀ _ hx, mul_div_cancel_right₀ _ hy]
  unfold ev
  ring

lemma diagonal (hp : Pivot W t w) (hb : ∀ z, ev W.b z = 0 ∧ ev W.c z = 0) : False := by
  have he : ev W.a w = ev W.d w := by
    have hr := hp.root
    unfold Model.H at hr
    rw [(hb _).1, (hb _).2, zero_mul, zero_add, sub_zero] at hr
    exact sub_eq_zero.mp ((mul_eq_zero.mp hr).resolve_right (v.u_pos hp.ht).ne')
  have ha : ev W.a w ≠ 0 := by
    intro hz
    apply v.x_not_zero hp
    rw [hz, zero_mul, (hb _).1, add_zero]
  have hd : W.d.2 * ev W.a w - W.a.2 * ev W.d w = 0 := by
    rcases le_total 0 (W.d.2 * ev W.a w - W.a.2 * ev W.d w) with h | h
    · exact v.rec_log.flat (v.dlog hb w) (fun _ => h) 0
    · exact v.rec_log.flat' (v.dlog hb w) (fun _ => h) 0
  rw [← he, ← sub_mul] at hd
  have hs := sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right ha)
  have hzero (z : ℝ) : W.H t z = 0 := by
    have h : ev W.a z = ev W.d z := by
      unfold ev at he ⊢
      rw [hs] at he ⊢
      exact congrArg (· + W.a.2 * z) (add_right_cancel he)
    unfold Model.H
    simp only [(hb z).1, (hb z).2, h, sub_self, zero_mul, add_zero]
  apply v.qne _ hp.ht
  have h0 := hzero 0
  have h1 := hzero 1
  rw [W.affine] at h0 h1
  linear_combination h1 - h0

end Valid

end ReactionFlow.Square

end PartSquareDiagonal

section PartSquare

/-!
# A full rectangle with no equilibrium cannot support the prescribed returns

-/

namespace ReactionFlow.Square

open Filter Set Function
open scoped Topology

variable {W : Model} {σ t w : ℝ}

namespace Valid

private noncomputable def energy (W : Model) (σ t w i : ℝ) :=
  W.x i * prim (W.R σ) t (W.u i) - W.y i * prim (W.S σ) t (W.u i) -
    prim (W.Z σ w) w (W.z i)

variable (v : Valid W)
include v

private lemma dR (hp : Pivot W t w) (σ i : ℝ) :
    HasDerivAt (prim (W.R σ) t) (W.R σ (W.u i)) (W.u i) :=
  prim_deriv v.cu hp.ht (mem_range_self _)
    (measurable_const.div W.contQ.measurable) (v.cR σ)

private lemma dS (hp : Pivot W t w) (σ i : ℝ) :
    HasDerivAt (prim (W.S σ) t) (W.S σ (W.u i)) (W.u i) :=
  prim_deriv v.cu hp.ht (mem_range_self _)
    (measurable_id.mul (measurable_const.div W.contQ.measurable)) (v.cS σ)

private lemma dZ (hp : Pivot W t w) (σ i : ℝ) :
    HasDerivAt (prim (W.Z σ w) w) (W.Z σ w (W.z i)) (W.z i) :=
  prim_deriv v.cz hp.hw (mem_range_self _)
    ((measurable_const.mul (measurable_id.sub measurable_const)).div (ev_cont _).measurable)
    (v.cZ σ w)

private lemma ret_energy (hp : Pivot W t w) (σ : ℝ) : Again (energy W σ t w) := by
  intro i
  obtain ⟨φ, hφ, hx, hy, hz⟩ := v.ret i
  have hu : Tendsto (W.u ∘ φ) atTop (𝓝 (W.u i)) := hx.div hy (v.py i).ne'
  exact ⟨φ, hφ, ((hx.mul ((v.dR hp σ i).continuousAt.tendsto.comp hu)).sub
    (hy.mul ((v.dS hp σ i).continuousAt.tendsto.comp hu))).sub
    ((v.dZ hp σ i).continuousAt.tendsto.comp hz)⟩

private lemma denergy (hp : Pivot W t w) (σ i : ℝ) :
    HasDerivAt (energy W σ t w) (W.loss σ t w i) i := by
  have hz := v.dz' i
  have hm := v.mne _ (mem_range_self i)
  rw [Model.factorG hm] at hz
  have hx : HasDerivAt W.x (W.vx i) i := v.dx i
  have hy : HasDerivAt W.y (W.vy i) i := v.dy i
  rw [v.loss_formula hp]
  unfold energy
  convert! ((hx.mul ((v.dR hp σ i).comp i (v.du i))).sub
    (hy.mul ((v.dS hp σ i).comp i (v.du i)))).sub
    ((v.dZ hp σ i).comp i hz) using 1
  rw [← v.uy i]
  unfold Model.S Model.Z
  simp only [Function.comp_apply]
  field_simp
  ring

lemma nonpositive (hp : Pivot W t w) (hq : PositiveQ W σ)
    (ha : ∀ z, 0 < z → ev W.a z ≤ 0) : False := by
  have hf := (v.ret_energy hp σ).flat' (v.denergy hp σ) (v.loss_nonpos hp ha hq)
  have he (i : ℝ) : W.u i = t := by
    by_contra hn
    exact (v.loss_strict hp ha hq i hn).ne (hf i)
  exact v.nu (fun i => (he i).trans (he 0).symm)

end Valid

/-- A positive recurrent orbit in a rectangular network with nonconstant ratio
and third coordinate requires a positive equilibrium. -/
theorem impossible (h : Valid W) : False := by
  obtain ⟨σ, hq⟩ := h.qsign
  obtain ⟨t, w, hp⟩ := h.pivot hq (h.msign hq)
  exact h.cases.elim (h.nonpositive hp hq) (h.diagonal hp)

end ReactionFlow.Square

end PartSquare

section PartTestPath

namespace ReactionFlow

open Function Equiv Matrix Real Finset OMA.S_chem_chaos_four_reactions_two_molecules
open Filter
open scoped NNReal

variable {A B : Fin 4 → Fin 3 → ℕ} {c r : Fin 4 → ℝ} {q : Fin 3 → ℝ}

variable {f : ℝ → Fin 3 → ℝ} {V : (Fin 3 → ℝ) → Fin 3 → ℝ}

/-- Properties of the entropy witness used in the quadratic case. -/
structure TestPath (V : (Fin 3 → ℝ) → Fin 3 → ℝ) (f : ℝ → Fin 3 → ℝ) : Prop where
  deriv : ∀ t, HasDerivAt f (V (f t)) t
  pos : ∀ t i, 0 < f t i
  recurs : ∀ s, Revisits fun t => f (t + s)
  turns : ∀ w : Fin 3 → ℝ, w ≠ 0 → ∃ t, ∑ i, w i * V (f t) i < 0

theorem Counter.testPath (H : Counter A B c r q) : ∃ f, TestPath (kinetics A B c r q) f := by
  obtain ⟨K, f, L, hk, hf, hl, hr, hi, hp⟩ := H.path
  exact ⟨f, fun t => (hf t).1, hp, hf.revisits_shift hl hr, hf.turns hk hl hr hi⟩

theorem Revisits.map {X Y : Type} [MetricSpace X] [MetricSpace Y] {f : ℝ → X}
    (hr : Revisits f) (g : X → Y) (hg : ContinuousAt g (f 0)) :
    Revisits (g ∘ f) := by
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hg ε hε
  exact (hr δ hδ).mono fun _ h => hd h

theorem TestPath.reindex (hf : TestPath (kinetics A B c r q) f)
    (p : Perm (Fin 3)) (s : Perm (Fin 4)) :
    TestPath (kinetics (fun k i => A (s k) (p i)) (fun k i => B (s k) (p i))
      (c ∘ s) (r ∘ s) (q ∘ p)) (fun t => f t ∘ p) := by
  let G := kinetics (fun k i => A (s k) (p i)) (fun k i => B (s k) (p i))
    (c ∘ s) (r ∘ s) (q ∘ p)
  have eq (x : Fin 3 → ℝ) (i) : G (x ∘ p) i = kinetics A B c r q x (p i) := by
    exact kinetics_reindex A B c r q p s x i
  refine ⟨fun t => hasDerivAt_pi.mpr fun i => ?_, fun t i => hf.pos t (p i), ?_, ?_⟩
  · change HasDerivAt (fun x => f x (p i)) (G (f t ∘ p) i) t
    rw [eq]
    exact hasDerivAt_pi.mp (hf.deriv t) (p i)
  · intro u
    exact (hf.recurs u).map (fun x => x ∘ p)
      (continuous_pi (fun j => continuous_apply (p j))).continuousAt
  · intro w hw
    obtain ⟨t, ht⟩ := hf.turns (w ∘ p.symm) (by
      intro he
      exact hw (funext fun i => by simpa using congrFun he (p i)))
    refine ⟨t, ?_⟩
    rw [← Equiv.sum_comp p] at ht
    change ∑ i, w i * G (f t ∘ p) i < 0
    simpa only [eq, Function.comp_apply, symm_apply_apply] using ht

theorem TestPath.again (hf : TestPath V f) (g : (Fin 3 → ℝ) → ℝ)
    (hg : Continuous g) : Square.Again (g ∘ f) := by
  intro s
  have h : MapClusterPt (f s) Filter.atTop (fun n : ℕ => f (n + s)) := by
    apply mapClusterPt_iff_frequently.mpr
    intro U hU
    obtain ⟨δ, hd, hb⟩ := Metric.mem_nhds_iff.mp hU
    refine (hf.recurs s δ hd).mono fun n hn => hb ?_
    simpa only [zero_add, Metric.mem_ball] using hn
  obtain ⟨φ,hf',hφ⟩ := h.exists_seq_tendsto
  exact ⟨fun n => (φ n : ℝ) + s, tendsto_atTop_add_const_right _ s
    (tendsto_natCast_atTop_atTop.comp hφ), (hg.tendsto _).comp hf'⟩

end ReactionFlow

end PartTestPath

section PartQuadData

namespace ReactionFlow.Quad

open Real

/-- A quadratic evaluated after replacing the second species by w+kx. -/
noncomputable def poly (a : Fin 4 → ℝ) (k u : ℝ) :=
  a 0 * u ^ 2 + a 1 * (u * (1 + k*u)) + a 2 * (1 + k*u) ^ 2

noncomputable def source (a z : Fin 4 → ℝ) (k u : ℝ) :=
  a 3 / (-z 3) * poly z k u

noncomputable def growth (a b : Fin 4 → ℝ) (k u : ℝ) := poly b k u - k * poly a k u

/-- Balance is restored by multiplying the mixed term by l and the Z term by m. -/
def balanced (a : Fin 4 → ℝ) (l m : ℝ) : Prop :=
  a 0 + l * a 1 + a 2 + m * a 3 = 0

structure Coeff (a b z : Fin 4 → ℝ) (k l m : ℝ) : Prop where
  hk : 0 ≤ k
  hkl : k < l
  hl : l < 1
  hm : 0 < m
  ha : 0 < a 3
  hb : b 3 = k * a 3
  hz : z 3 < 0
  a0 : a 0 ≤ 0
  a2 : 0 ≤ a 2
  b0 : 0 ≤ b 0
  b2 : b 2 ≤ 0
  z0 : 0 ≤ z 0
  z1 : 0 ≤ z 1
  z2 : 0 ≤ z 2
  ba : balanced a l m
  bb : balanced b l m
  bz : balanced z l m

/-- In transformed coordinates, the same equations cover both kinds of product. -/
structure Motion (a b z : Fin 4 → ℝ) (k : ℝ) (u v w : ℝ → ℝ) : Prop where
  hu : ∀ t, 0 < u t
  hv : ∀ t, 0 < v t
  hw : ∀ t, 0 < w t
  flow : ∀ t, let j := growth a b k (u t)
              let h := u t * j - poly a k (u t)
              HasDerivAt w (w t ^ 2 * j) t ∧
              HasDerivAt u (w t * (v t - h)) t ∧
              HasDerivAt v ((-z 3) * (source a z k (u t) - v t) - 2 * w t * v t * j) t
  ret : ∀ s : ℝ, Revisits fun t => (u (t+s), v (t+s), w (t+s))
  turn : (∃ t, growth a b k (u t) < 0) ∧ ∃ t, 0 < growth a b k (u t)

end ReactionFlow.Quad

end PartQuadData

section PartGain

namespace ReactionFlow

open Real Filter

/-- The two signs after collecting the derivative of the observable in the six
autocatalytic cases. Here s is the magnitude of the mixed coefficient. -/
private theorem gain_signs {a b d e l s h C T u : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hd : 0 < d) (he : 0 < e)
    (hl : 0 < l) (hl1 : l < 1) (hu : 0 < u) (hs : s * l = a + b)
    (hh : h * e = -a) (hc : (h - 1) * C * e = (2 - h) * l * e - (2 * a * l - s))
    (ht : h * T = (2 - h) * (d * l ^ 2 + s * l - b)) :
    let J := e * (u - l)
    let K := u * J + d * u ^ 2 + s * u - b
    let H := (a + d) * u ^ 2
    let ψ := T + (2 - h) * e * (u - l) ^ 2 / 2
    J * (h * ψ - (2 - h) * K) ≤ 0 ∧ H - K + (h - 1) * J * (u + C) < 0 := by
  intro J K H ψ
  have hh' : h < 0 := neg_of_mul_neg_left (hh.trans_lt (neg_neg_of_pos ha)) he.le
  have hl2 : 0 < 1 - l ^ 2 := by nlinarith [mul_pos (sub_pos.mpr hl1) (add_pos one_pos hl)]
  have hs' : 0 < s - a * l / 2 := by
    apply pos_of_mul_pos_left _ hl.le
    nlinarith only [hs, hb, ha, mul_pos ha hl2]
  constructor
  · have eq : h * ψ - (2 - h) * K =
        -(u - l) * (2 - h) * ((d + e + a / 2) * u + d * l + (s - a * l / 2)) := by
      unfold ψ K J
      linear_combination ht + (2 - h) * (u - l) ^ 2 / 2 * hh
    rw [eq]
    let B := (d + e + a / 2) * u + d * l + (s - a * l / 2)
    have hp : 0 < 2 - h := by linarith
    have hp' : 0 < B := by unfold B; positivity
    change e * (u - l) * (-(u - l) * (2 - h) * B) ≤ 0
    rw [show e * (u - l) * (-(u - l) * (2 - h) * B) =
      -(e * (u - l) ^ 2 * (2 - h) * B) by ring]
    exact neg_nonpos.mpr (by positivity)
  · have eq : H - K + (h - 1) * J * (u + C) =
        -(a * (1 - l ^ 2)) - 2 * e * (u - l) ^ 2 := by
      unfold H K J
      linear_combination (u - l) * hc + (u - l) ^ 2 * hh - hs
    rw [eq]
    exact lt_of_le_of_lt (sub_le_self _ (by positivity)) (neg_neg_of_pos (mul_pos ha hl2))

private theorem weight_deriv {w : ℝ → ℝ} {t J : ℝ} (hw : 0 < w t)
    (dw : HasDerivAt w (w t ^ 2 * J) t) (h : ℝ) :
    HasDerivAt (fun s => Real.exp (h * Real.log (w s)))
      (Real.exp (h * Real.log (w t)) * h * w t * J) t := by
  convert! ((dw.log hw.ne').const_mul h).exp using 1
  field_simp

private theorem gain_deriv {u v w : ℝ → ℝ} {t J K H r : ℝ} (h T C e l : ℝ)
    (hw : 0 < w t) (dw : HasDerivAt w (w t ^ 2 * J) t)
    (du : HasDerivAt u (w t * (v t - K)) t)
    (dv : HasDerivAt v (r * (H - v t) - 2 * w t * v t * J) t)
    (hj : J = e * (u t - l)) :
    let ψ := fun s => T + (2 - h) * e * (u s - l) ^ 2 / 2
    let W := fun s => Real.exp (h * Real.log (w s))
    HasDerivAt (fun s => W s * (v s + ψ s) +
      r * Real.exp ((h - 1) * Real.log (w s)) * (u s + C))
      (W t * w t * (J * (h * ψ t - (2 - h) * K)) +
        r * W t * (H - K + (h - 1) * J * (u t + C))) t := by
  intro ψ W
  have dψ : HasDerivAt ψ ((2 - h) * J * (w t * (v t - K))) t := by
    convert! ((((du.sub_const l).pow 2).const_mul ((2 - h) * e)).div_const 2).const_add T using 1
    rw [hj]
    ring
  have he : Real.exp ((h - 1) * Real.log (w t)) * w t = W t := by
    calc
      _ = Real.exp ((h - 1) * Real.log (w t)) * Real.exp (Real.log (w t)) := by
          rw [Real.exp_log hw]
      _ = W t := by rw [← Real.exp_add]; unfold W; congr 1; ring
  convert! ((weight_deriv hw dw h).mul (dv.add dψ)).add
    (((weight_deriv hw dw (h - 1)).const_mul r).mul (du.add_const C)) using 1
  simp only [Pi.add_apply]
  unfold W at *
  linear_combination -r * ((h - 1) * J * (u t + C) + (v t - K)) * he

private theorem no_revisit_decreasing {X : Type} [MetricSpace X] {f : ℝ → X}
    (hf : Revisits f) (P : X → ℝ) (hp : ContinuousAt P (f 0))
    (hd : ∀ t, ∃ v : ℝ, v < 0 ∧ HasDerivAt (P ∘ f) v t) : False := by
  choose v hv h using hd
  have hs := strictAnti_of_hasDerivAt_neg h hv
  have h1 : P (f 1) < P (f 0) := hs zero_lt_one
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp hp _ (sub_pos.mpr h1)
  obtain ⟨n, hn, hn'⟩ := ((hf δ hδ).and_eventually (eventually_ge_atTop 1)).exists
  have hle : P (f n) ≤ P (f 1) := hs.antitone (by exact_mod_cast hn')
  have he := hnear hn
  rw [Real.dist_eq, abs_lt] at he
  linarith only [he.1, hle]

/-- For the six exceptional product choices, the normalized system has no positive
recurrent trajectory. The coordinates are the ratio u, the rescaled Z level v,
and the concentration w of the second species. -/
theorem gain_no_return {a b d e l s r : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hd : 0 < d)
    (he : 0 < e) (hl : 0 < l) (hl1 : l < 1) (hs : s * l = a + b) (hr : 0 < r)
    {u v w : ℝ → ℝ} (hu : ∀ t, 0 < u t) (hw : ∀ t, 0 < w t)
    (flow : ∀ t, let J := e * (u t - l)
                 let K := u t * J + d * u t ^ 2 + s * u t - b
                 let H := (a + d) * u t ^ 2
                 HasDerivAt w (w t ^ 2 * J) t ∧
                 HasDerivAt u (w t * (v t - K)) t ∧
                 HasDerivAt v (r * (H - v t) - 2 * w t * v t * J) t) :
    ¬ Revisits (fun t => (u t, v t, w t)) := by
  intro hf
  let h := -a / e
  let T := (2 - h) * (d * l ^ 2 + s * l - b) / h
  let C := ((2 - h) * l * e - (2 * a * l - s)) / ((h - 1) * e)
  have hh : h * e = -a := div_mul_cancel₀ _ he.ne'
  have hh' : h < 0 := neg_of_mul_neg_left (hh.trans_lt (neg_neg_of_pos ha)) he.le
  have ht : h * T = (2 - h) * (d * l ^ 2 + s * l - b) := mul_div_cancel₀ _ hh'.ne
  have hc : (h - 1) * C * e = (2 - h) * l * e - (2 * a * l - s) := by
    rw [mul_right_comm]
    exact mul_div_cancel₀ _ (mul_ne_zero (by linarith) he.ne')
  let P := fun x : ℝ × ℝ × ℝ => Real.exp (h * Real.log x.2.2) *
    (x.2.1 + (T + (2 - h) * e * (x.1 - l) ^ 2 / 2)) +
      r * Real.exp ((h - 1) * Real.log x.2.2) * (x.1 + C)
  apply no_revisit_decreasing hf P
  · unfold P
    fun_prop (disch := exact (hw 0).ne')
  intro t
  obtain ⟨dw, du, dv⟩ := flow t
  refine ⟨_, ?_, gain_deriv h T C e l (hw t) dw du dv rfl⟩
  obtain ⟨h₁, h₂⟩ := gain_signs ha hb hd he hl hl1 (hu t) hs hh hc ht
  exact add_neg_of_nonpos_of_neg
    (mul_nonpos_of_nonneg_of_nonpos (mul_pos (Real.exp_pos _) (hw t)).le h₁)
    (mul_neg_of_pos_of_neg (mul_pos hr (Real.exp_pos _)) h₂)

end ReactionFlow

end PartGain

section PartQuadGain

/-!
# The gain obstruction for exceptional products in quadratic coordinates

-/

namespace ReactionFlow.Quad

variable {a b z : Fin 4 → ℝ} {k l m : ℝ} {u v w : ℝ → ℝ}

private lemma mixed_balance (h : Coeff a b z k l m) (hz1 : z 1 = 0) (hz2 : z 2 = 0) :
    -a 1 * l = a 0 + a 3 / (-z 3) * z 0 + a 2 := by
  have ha := h.ba
  have hz := h.bz
  unfold balanced at ha hz
  rw [hz1, hz2, mul_zero, add_zero, add_zero] at hz
  have he : a 3 / (-z 3) * z 0 = m * a 3 := by
    rw [show z 0 = m * (-z 3) by linarith only [hz]]
    have hn := h.hz.ne
    field_simp
  rw [he]
  linarith only [ha]

private lemma gain_flow (p : Motion a b z 0 u v w)
    (hb0 : b 0 = 0) (hb : l * b 1 + b 2 = 0) (hz1 : z 1 = 0) (hz2 : z 2 = 0)
    (t : ℝ) :
    let J := b 1 * (u t - l)
    let K := u t * J + -a 0 * u t ^ 2 + -a 1 * u t - a 2
    let H := (a 0 + a 3 / (-z 3) * z 0 + -a 0) * u t ^ 2
    HasDerivAt w (w t ^ 2 * J) t ∧
    HasDerivAt u (w t * (v t - K)) t ∧
    HasDerivAt v ((-z 3) * (H - v t) - 2 * w t * v t * J) t := by
  intro J K H
  have hj : growth a b 0 (u t) = J := by
    unfold growth poly J
    rw [hb0]
    linear_combination hb
  have hk : u t * J - poly a 0 (u t) = K := by
    unfold poly K
    ring
  have hh : source a z 0 (u t) = H := by
    unfold source poly H
    rw [hz1, hz2]
    ring
  simpa only [hj, hk, hh] using p.flow t

theorem exceptional (h : Coeff a b z k l m) (p : Motion a b z k u v w)
    (ha : 0 < a 0 + a 3 / (-z 3) * z 0) (hk : k = 0) (ha0 : a 0 < 0)
    (hb0 : b 0 = 0) (hb2 : b 2 < 0) (hz1 : z 1 = 0) (hz2 : z 2 = 0) : False := by
  subst k
  have hb := h.bb
  unfold balanced at hb
  rw [hb0, h.hb, zero_mul, mul_zero, zero_add, add_zero] at hb
  have he : 0 < b 1 := pos_of_mul_pos_right (by linarith only [hb, hb2] : 0 < l * b 1) h.hkl.le
  apply gain_no_return ha h.a2 (neg_pos.mpr ha0) he h.hkl h.hl (mixed_balance h hz1 hz2)
    (neg_pos.mpr h.hz) p.hu p.hw (gain_flow p hb0 hb hz1 hz2)
  simpa only [add_zero] using p.ret 0

end ReactionFlow.Quad

end PartQuadGain

section PartQuadSide

namespace ReactionFlow.Quad

open Function Equiv Matrix Real Finset Filter

variable {B : Fin 4 → Fin 3 → ℕ} {c r : Fin 4 → ℝ} {q : Fin 3 → ℝ}
  {f : ℝ → Fin 3 → ℝ} {a b z : Fin 4 → ℝ} {k l m : ℝ}

noncomputable def row (B : Fin 4 → Fin 3 → ℕ) (c r : Fin 4 → ℝ) (q : Fin 3 → ℝ) :=
  termC tripleInput B c r q

noncomputable def quad (a : Fin 4 → ℝ) (x : Fin 3 → ℝ) :=
  a 0 * x 0 ^ 2 + a 1 * (x 0 * x 1) + a 2 * x 1 ^ 2 + a 3 * x 2

theorem z_out (H : Counter tripleInput B c r q) :
    B 3 2 = 0 ∧ B 3 0 + B 3 1 = 2 := by
  obtain ⟨i, hi⟩ := H.loss 2
  obtain ⟨j, hj⟩ := H.increase
  have hz : B 3 2 = 0 := by
    fin_cases i <;> simp [tripleInput, four, input] at hi
    omega
  have h := H.dim j
  have h₃ := (H.dim 3).2
  have hj' := hj.trans_le h.2
  have hje : j = 3 := by
    fin_cases j <;> simp [Fin.sum_univ_three, tripleInput, four, input] at hj' ⊢
  subst j
  simp [Fin.sum_univ_three, tripleInput, four, input, hz] at hj h₃
  exact ⟨hz, by omega⟩

theorem row_z (H : Counter tripleInput B c r q) :
    row B c r q 2 3 < 0 := by
  unfold row termC
  exact mul_neg_of_pos_of_neg (H.pq 2) (mul_neg_of_neg_of_pos
    (by simp [tripleInput, four, input, (z_out H).1]) (mul_pos (H.pc 3) (exp_pos _)))

theorem in_pos (H : Counter tripleInput B c r q) :
    0 ≤ row B c r q 0 3 ∧ 0 ≤ row B c r q 1 3 ∧
      (0 < row B c r q 0 3 ∨ 0 < row B c r q 1 3) := by
  refine ⟨H.term_nonneg (Nat.zero_le _), H.term_nonneg (Nat.zero_le _), ?_⟩
  have h := (z_out H).2
  rcases (show 0 < B 3 0 ∨ 0 < B 3 1 by omega) with h | h
  · left
    exact mul_pos (H.pq _) (mul_pos (sub_pos.mpr (Nat.cast_lt.mpr h))
      (mul_pos (H.pc _) (exp_pos _)))
  · right
    exact mul_pos (H.pq _) (mul_pos (sub_pos.mpr (Nat.cast_lt.mpr h))
      (mul_pos (H.pc _) (exp_pos _)))

/-- A recurring deviation cannot cross zero with forcing proportional to a positive square. -/
private theorem deviation {x y : ℝ → ℝ} (a b : Fin 4 → ℝ) (k : ℝ)
    (hx : ∀ t, 0 < x t) (cx : Continuous x) (cy : Continuous y)
    (hr : Square.Again (fun t => y t - k * x t))
    (hd : ∀ t, HasDerivAt (fun t => y t - k * x t)
      ((b 0 - k * a 0) * x t ^ 2 + (b 1 - k * a 1) * (x t * y t) + (b 2 - k * a 2) * y t ^ 2) t)
    (hn : ¬ ∀ t, y t - k * x t = 0) (s : ℝ) : y s - k * x s ≠ 0 := by
  let P := (b 0 - k * a 0) + (b 1 - k * a 1) * k + (b 2 - k * a 2) * k ^ 2
  let D := fun t => (b 1 - k * a 1) * x t + (b 2 - k * a 2) * (y t + k * x t)
  have de (t) : HasDerivAt (fun t => y t - k * x t)
      (D t * (y t - k * x t) + P * x t ^ 2) t := by
    convert! hd t using 1
    unfold D P
    ring
  intro hs
  have hb (t) : P * x t ^ 2 = 0 ∨ P * x s ^ 2 ≠ 0 := by
    by_cases h : P = 0
    · exact Or.inl (by rw [h, zero_mul])
    exact Or.inr (mul_ne_zero h (pow_ne_zero _ (hx s).ne'))
  obtain ⟨⟨i, hi⟩, j, hj⟩ := Square.force_changes (b := fun t => P * x t ^ 2)
    hr (show Continuous D by unfold D; fun_prop) de hs hn hb
  rcases le_total P 0 with h | h
  · exact hj.not_ge (mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _))
  exact hi.not_ge (mul_nonneg h (sq_nonneg _))

def Oriented (a b : Fin 4 → ℝ) (f : ℝ → Fin 3 → ℝ) (k : ℝ) : Prop :=
  0 < a 3 ∧ b 3 = k * a 3 ∧ ∀ t, 0 < f t 1 - k * f t 0

private theorem deviation_nontrivial (hf : TestPath (kinetics tripleInput B c r q) f) (k : ℝ) :
    ¬ ∀ t, f t 1 - k * f t 0 = 0 := by
  intro h
  let w := fun t => f t 1 - k * f t 0
  obtain ⟨t, ht⟩ := hf.turns ![-k, 1, 0] (by intro hn; simpa using congrFun hn 1)
  have d := (hasDerivAt_pi.mp (hf.deriv t) 1).sub
    ((hasDerivAt_pi.mp (hf.deriv t) 0).const_mul k)
  have hzero : HasDerivAt w 0 t := by
    rw [show w = (fun _ => (0 : ℝ)) from funext h]
    exact hasDerivAt_const _ _
  have e := d.unique hzero
  simp [Fin.sum_univ_three] at ht
  linarith only [ht, e]

theorem from_start (H : Counter tripleInput B c r q)
    (hf : TestPath (kinetics tripleInput B c r q) f)
    (ha : a = row B c r q 0) (hb : b = row B c r q 1)
    (hs : b 3 * f 0 0 ≤ a 3 * f 0 1) : ∃ k, Oriented a b f k := by
  obtain ⟨hp, hq, hpq⟩ := in_pos H
  simp only [← ha, ← hb] at hp hq hpq
  have hp' : 0 < a 3 := by
    rcases hpq with h | h
    · exact h
    exact pos_of_mul_pos_left ((mul_pos h (hf.pos _ _)).trans_le hs) (hf.pos _ _).le
  let k := b 3 / a 3
  have he : b 3 = k * a 3 := (div_mul_cancel₀ _ hp'.ne').symm
  refine ⟨k, hp', he, ?_⟩
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf.deriv t).continuousAt
  let w := fun t => f t 1 - k * f t 0
  have nd (s) : w s ≠ 0 := by
    refine deviation (x := fun t => f t 0) (y := fun t => f t 1) a b k
      (fun t => hf.pos t _) (by fun_prop) (by fun_prop)
      (hf.again (fun x => x 1 - k * x 0) (by fun_prop)) ?_ ?_ s
    · intro t
      convert! (hasDerivAt_pi.mp (hf.deriv t) 1).sub
        ((hasDerivAt_pi.mp (hf.deriv t) 0).const_mul k) using 1
      rw [eval_triple, eval_triple]
      change _ = quad (row B c r q 1) (f t) - k * quad (row B c r q 0) (f t)
      rw [← ha, ← hb]
      unfold quad
      rw [he]
      ring
    · exact deviation_nontrivial hf k
  have hw : 0 < w 0 := lt_of_le_of_ne
    (sub_nonneg.mpr (by
      unfold k
      rw [div_mul_eq_mul_div, div_le_iff₀ hp', mul_comm (f 0 1)]
      exact hs))
    (nd 0).symm
  intro t
  by_contra! h
  have cw : Continuous w := by unfold w; fun_prop
  obtain ⟨s, heq⟩ := (isPreconnected_range cw).ordConnected.out
    (Set.mem_range_self t) (Set.mem_range_self 0)
    (show (0 : ℝ) ∈ Set.Icc (w t) (w 0) from ⟨h, hw.le⟩)
  exact nd s heq

theorem orient (H : Counter tripleInput B c r q) :
    ∃ B' c' r' q' f k, Counter tripleInput B' c' r' q' ∧
      TestPath (kinetics tripleInput B' c' r' q') f ∧
      Oriented (row B' c' r' q' 0) (row B' c' r' q' 1) f k := by
  obtain ⟨f, hf⟩ := H.testPath
  rcases le_total (row B c r q 1 3 * f 0 0) (row B c r q 0 3 * f 0 1) with hs | hs
  · obtain ⟨k, hk⟩ := from_start H hf rfl rfl hs
    exact ⟨_, _, _, _, _, _, H, hf, hk⟩
  · let p : Perm (Fin 3) := swap 0 1
    let s : Perm (Fin 4) := swap 0 2
    have e : (fun i j => tripleInput (s i) (p j)) = tripleInput :=
      funext fun i => funext fun j => (show ∀ i j, tripleInput (s i) (p j) =
        tripleInput i j by decide +revert) i j
    have H' := H.reindex p s
    have hf' := hf.reindex p s
    rw [e] at H' hf'
    obtain ⟨k, hk⟩ := from_start H' hf' rfl rfl (by
      simpa [p, s, row, termC, tripleInput, four, input, Equiv.swap_apply_def] using hs)
    exact ⟨_, _, _, _, _, _, H', hf', hk⟩

end ReactionFlow.Quad

end PartQuadSide

section PartQuadBalance

namespace ReactionFlow.Quad

open Function Equiv Matrix Real Finset Filter

variable {B : Fin 4 → Fin 3 → ℕ} {c r : Fin 4 → ℝ} {q : Fin 3 → ℝ}
  {f : ℝ → Fin 3 → ℝ} {a b z : Fin 4 → ℝ} {k l m : ℝ}

theorem endpoints (H : Counter tripleInput B c r q) : r 0 = r 2 := by
  have e := H.orth 0 ![1, -1, 0]
  simp [Fin.sum_univ_four, Fin.sum_univ_three, tripleInput, four, input] at e
  linarith

theorem lambda_bound (H : Counter tripleInput B c r q) : exp (r 0 - r 1) < 1 := by
  have e := strict_if_chaotic _ _ H.rank _ H.pc H.bal _ H.pq _ H.chaos
    0 2 1 (by decide) (by decide) (by decide) (by decide)
  rw [exp_lt_one_iff]
  linarith [endpoints H]

private theorem flux_lt (H : Counter tripleInput B c r q)
    (hf : TestPath (kinetics tripleInput B c r q) f) :
    ∃ t, f t 1 < exp (r 0 - r 1) * f t 0 := by
  let v := fun k (x : Fin 3 → ℝ) => exp (r k) * ∏ j, x j ^ tripleInput k j
  obtain ⟨w, hw, h⟩ := scaled_flux_difference _ H.rank _ H.pc H.bal _ H.pq v 1 0 (by decide)
  obtain ⟨t, ht⟩ := hf.turns w hw
  have e : ∑ i, w i * kinetics tripleInput B c r q (f t) i = v 1 (f t) - v 0 (f t) := by
    simpa only [kinetics, rates, v, mul_assoc] using h (f t)
  rw [e, sub_lt_zero] at ht
  have ht' : exp (r 1) * (f t 0 * f t 1) < exp (r 0) * (f t 0 ^ 2) := by
    simpa [v, tripleInput, four, input, Fin.prod_univ_three] using ht
  refine ⟨t, ?_⟩
  rw [exp_sub, div_mul_eq_mul_div, lt_div_iff₀ (exp_pos _)]
  apply lt_of_mul_lt_mul_right _ (hf.pos t 0).le
  convert! ht' using 1 <;> ring

theorem row_balanced (H : Counter tripleInput B c r q) (i : Fin 3) :
    balanced (row B c r q i) (exp (r 0 - r 1)) (exp (r 0 - r 3)) := by
  have he : ∑ k, changeM tripleInput B i k * c k = 0 := congrFun H.bal i
  rw [Fin.sum_univ_four] at he
  unfold balanced row termC
  rw [← endpoints H]
  simp only [changeM, of_apply] at he
  rw [exp_sub, exp_sub]
  have hp := (exp_pos (r 1)).ne'
  have hp' := (exp_pos (r 3)).ne'
  field_simp
  linear_combination q i * exp (r 0) * he

theorem make_coeff (H : Counter tripleInput B c r q)
    (hf : TestPath (kinetics tripleInput B c r q) f)
    (o : Oriented (row B c r q 0) (row B c r q 1) f k) :
    Coeff (row B c r q 0) (row B c r q 1) (row B c r q 2) k
      (exp (r 0 - r 1)) (exp (r 0 - r 3)) := by
  obtain ⟨t, ht⟩ := flux_lt H hf
  have hk : 0 ≤ k := nonneg_of_mul_nonneg_left
    (o.2.1 ▸ (in_pos H).2.1 : 0 ≤ k * row B c r q 0 3) o.1
  have hkl := lt_of_mul_lt_mul_right ((sub_pos.mp (o.2.2 t)).trans ht) (hf.pos t 0).le
  have h0 := (H.dim 0).2
  have h2 := (H.dim 2).2
  rw [Fin.sum_univ_three] at h0 h2
  refine ⟨hk, hkl, lambda_bound H, exp_pos _, o.1, o.2.1, row_z H,
    H.term_nonpos ?_, H.term_nonneg (Nat.zero_le _), H.term_nonneg (Nat.zero_le _),
    H.term_nonpos ?_, H.term_nonneg (Nat.zero_le _), H.term_nonneg (Nat.zero_le _),
    H.term_nonneg (Nat.zero_le _), row_balanced H _, row_balanced H _, row_balanced H _⟩
  · change B 0 0 ≤ 2
    omega
  · change B 2 1 ≤ 2
    omega

end ReactionFlow.Quad

end PartQuadBalance

section PartQuadProducts

/-!
# Product restrictions from a positive leading coefficient

-/

namespace ReactionFlow.Quad

open Real

variable {B : Fin 4 → Fin 3 → ℕ} {c r : Fin 4 → ℝ} {q : Fin 3 → ℝ}
  {k l m : ℝ} {u v w : ℝ → ℝ}

private lemma lead_count (H : Counter tripleInput B c r q)
    (ha : 0 < row B c r q 0 0 + row B c r q 0 3 / (-row B c r q 2 3) * row B c r q 2 0) :
    2 < B 0 0 + B 3 0 * B 0 2 := by
  have hid : row B c r q 0 0 + row B c r q 0 3 / (-row B c r q 2 3) * row B c r q 2 0 =
      q 0 * (c 0 * exp (r 0)) * ((B 0 0 : ℝ) + B 3 0 * (B 0 2 : ℝ) - 2) := by
    have hq := (H.pq 2).ne'
    have hc := (H.pc 3).ne'
    simp [row, termC, tripleInput, four, input, (z_out H).1]
    field_simp
    ring
  rw [hid] at ha
  have h := sub_pos.mp (pos_of_mul_pos_right ha
    (mul_pos (H.pq 0) (mul_pos (H.pc 0) (exp_pos _))).le)
  exact_mod_cast h

/-- Every input has weight two for the weights (1,1,2). -/
private lemma weight_loss (H : Counter tripleInput B c r q) :
    ∃ j, B j 0 + B j 1 + 2 * B j 2 < 2 := by
  obtain ⟨j, hj⟩ := H.neg ![1, 1, 2] (by intro he; simpa using congrFun he 0)
  have hin : tripleInput j 0 + tripleInput j 1 + 2 * tripleInput j 2 = 2 := by
    fin_cases j <;> decide
  have hi : (tripleInput j 0 : ℝ) + tripleInput j 1 + 2 * (tripleInput j 2 : ℝ) = 2 := by
    exact_mod_cast hin
  have hneg : (B j 0 : ℝ) - tripleInput j 0 + (B j 1 - (tripleInput j 1 : ℝ)) +
      2 * (B j 2 - (tripleInput j 2 : ℝ)) < 0 := by
    simpa [Fin.sum_univ_three, changeM] using hj
  have hout : (B j 0 : ℝ) + B j 1 + 2 * (B j 2 : ℝ) < 2 := by linarith only [hi, hneg]
  exact ⟨j, by exact_mod_cast hout⟩

private lemma forced_products (H : Counter tripleInput B c r q)
    (hg : 2 < B 0 0 + B 3 0 * B 0 2) :
    B 3 1 = 0 ∧ B 0 0 < 2 ∧ B 0 1 = 0 ∧ B 2 1 < 2 ∧ B 1 2 = 0 ∧ B 2 2 = 0 := by
  have h0 := (H.dim 0).2
  have h1 := (H.dim 1).2
  have h2 := (H.dim 2).2
  rw [Fin.sum_univ_three] at h0 h1 h2
  have h3 := (z_out H).2
  have hx : B 3 0 = 2 := by
    by_contra hn
    have h := Nat.mul_le_mul_right (B 0 2) (show B 3 0 ≤ 1 by omega)
    rw [one_mul] at h
    omega
  rw [hx] at hg
  have hy : B 1 1 = 2 := by
    obtain ⟨j, hj⟩ := H.gain 1
    fin_cases j <;> simp [tripleInput, four, input] at hj <;> omega
  obtain ⟨j, hj⟩ := weight_loss H
  fin_cases j <;> simp at hj <;> omega

theorem positive_lead (H : Counter tripleInput B c r q)
    (h : Coeff (row B c r q 0) (row B c r q 1) (row B c r q 2) k l m)
    (p : Motion (row B c r q 0) (row B c r q 1) (row B c r q 2) k u v w)
    (ha : 0 < row B c r q 0 0 + row B c r q 0 3 / (-row B c r q 2 3) * row B c r q 2 0) :
    False := by
  obtain ⟨h31, h00, h01, h21, h12, h22⟩ := forced_products H (lead_count H ha)
  have hk : k = 0 := by
    have he : row B c r q 1 3 = 0 := by simp [row, termC, tripleInput, four, input, h31]
    exact (mul_eq_zero.mp (h.hb.symm.trans he)).resolve_right h.ha.ne'
  apply exceptional h p ha hk
  · exact mul_neg_of_pos_of_neg (H.pq 0) (mul_neg_of_neg_of_pos
      (sub_neg.mpr (Nat.cast_lt.mpr h00)) (mul_pos (H.pc _) (exp_pos _)))
  · simp [row, termC, tripleInput, four, input, h01]
  · exact mul_neg_of_pos_of_neg (H.pq 1) (mul_neg_of_neg_of_pos
      (sub_neg.mpr (Nat.cast_lt.mpr h21)) (mul_pos (H.pc _) (exp_pos _)))
  · simp [row, termC, tripleInput, four, input, h12]
  · simp [row, termC, tripleInput, four, input, h22]

end ReactionFlow.Quad

end PartQuadProducts

section PartTripleCore

namespace ReactionFlow.Triple

open Real Set Filter Topology MeasureTheory

/-! Strict concavity in the rescaled concentration gives a pointwise comparison
for a family of observables. The offset and tangent correction will be obtained
by integration over the observed range of the ratio. -/

/-- Negative of the tangent slope at K of the function v ↦ (H−v)(1−b/√v). -/
noncomputable def correction (H K b : ℝ) : ℝ :=
  1 - b * H / (2 * (√K) ^ 3) - b / (2 * √K)

private theorem tangent_identity {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (H b : ℝ) :
    (H - t ^ 2) * (1 - b / t) -
      ((H - s ^ 2) * (1 - b / s) +
        (1 - b * H / (2 * t ^ 3) - b / (2 * t)) * (s ^ 2 - t ^ 2)) =
    b * (s - t) ^ 2 * (1 / (2 * t) + H * (s + 2 * t) / (2 * t ^ 3 * s)) := by
  field_simp
  ring

private theorem tangent_bound {H K v b : ℝ} (hh : 0 < H) (hk : 0 < K) (hv : 0 < v)
    (hb : 0 < b) (hs : (H - K) * (1 - b / √K) ≤ 0) :
    let D := (H - v) * (1 - b / √v) + correction H K b * (v - K)
    D ≤ 0 ∧ (v ≠ K → D < 0) := by
  intro D
  have hp := Real.sqrt_pos.mpr hk
  have hq := Real.sqrt_pos.mpr hv
  have he := tangent_identity hq hp H b
  rw [Real.sq_sqrt hk.le, Real.sq_sqrt hv.le] at he
  refine ⟨sub_nonneg.mp ?_ |>.trans hs, fun hn => lt_of_lt_of_le (sub_pos.mp ?_) hs⟩
  · unfold D correction
    rw [he]
    positivity
  · have hne : √v - √K ≠ 0 := sub_ne_zero.mpr fun h =>
      hn ((Real.sqrt_inj hv.le hk.le).mp h)
    unfold D correction
    rw [he]
    positivity

private theorem sqrt_product (v K : ℝ) : 0 ≤ (√v - √K) * (v - K) := by
  rcases le_total K v with h | h
  · exact mul_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt h)) (sub_nonneg.mpr h)
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Real.sqrt_le_sqrt h))
    (sub_nonpos.mpr h)

private theorem comparison_sign {H K v b db J E w r : ℝ} (hh : 0 < H)
    (hk : 0 < K) (hv : 0 < v) (hb : 0 < b) (hd : 0 ≤ db)
    (hw : 0 < w) (hr : 0 < r)
    (h₁ : (H - K) * (1 - b / √K) ≤ 0) (h₂ : J * (E - K) ≤ 0) :
    let T := r * w * ((H - v) * (1 - b / √v) + correction H K b * (v - K)) +
      w ^ 2 * (J * (E - K) - 2 * db * (√v - √K) * (v - K))
    T ≤ 0 ∧ (v ≠ K → T < 0) := by
  intro T
  obtain ⟨h, h'⟩ := tangent_bound hh hk hv hb h₁
  have he : J * (E - K) - 2 * db * (√v - √K) * (v - K) ≤ 0 := by
    rw [mul_assoc (2 * db)]
    exact sub_nonpos.mpr (h₂.trans (mul_nonneg (by positivity) (sqrt_product v K)))
  have hw' := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg w) he
  exact ⟨add_nonpos (mul_nonpos_of_nonneg_of_nonpos (mul_pos hr hw).le h) hw',
    fun hn => add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (mul_pos hr hw) (h' hn)) hw'⟩

private theorem derivative_identity {s : ℝ} (hs : 0 < s)
    (w r H J K b db E dc : ℝ) :
    w ^ 2 * J * (s ^ 2 - 2 * b * s + E) +
      w * ((r * (H - s ^ 2) - 2 * w * s ^ 2 * J -
        (2 * (db * (w * (s ^ 2 - K))) * s + 2 * b *
          ((r * (H - s ^ 2) - 2 * w * s ^ 2 * J) / (2 * s)))) +
          (J + 2 * db * √K) * (w * (s ^ 2 - K))) +
        r * (dc * (w * (s ^ 2 - K))) =
    r * w * ((H - s ^ 2) * (1 - b / s) + dc * (s ^ 2 - K)) +
      w ^ 2 * (J * (E - K) - 2 * db * (s - √K) * (s ^ 2 - K)) := by
  field_simp
  ring

private theorem comparison_deriv {u v w b ψ χ : ℝ → ℝ} {t J K H db r : ℝ}
    (dw : HasDerivAt w (w t ^ 2 * J) t)
    (du : HasDerivAt u (w t * (v t - K)) t)
    (dv : HasDerivAt v (r * (H - v t) - 2 * w t * v t * J) t)
    (hv : 0 < v t) (hb : HasDerivAt b db (u t))
    (hψ : HasDerivAt ψ (J + 2 * db * √K) (u t))
    (hχ : HasDerivAt χ (correction H K (b (u t))) (u t)) :
    HasDerivAt (fun s => w s * (v s - 2 * b (u s) * √(v s) + ψ (u s)) + r * χ (u s))
      (r * w t * ((H - v t) * (1 - b (u t) / √(v t)) +
        correction H K (b (u t)) * (v t - K)) +
      w t ^ 2 * (J * (ψ (u t) - K) - 2 * db * (√(v t) - √K) * (v t - K))) t := by
  have he := derivative_identity (Real.sqrt_pos.mpr hv) (w t) r H J K (b (u t)) db
    (ψ (u t)) (correction H K (b (u t)))
  rw [Real.sq_sqrt hv.le] at he
  rw [← he]
  exact (dw.mul ((dv.sub (((hb.comp t du).const_mul 2).mul (dv.sqrt hv.ne'))).add
    (hψ.comp t du))).add ((hχ.comp t du).const_mul r)

/-- Antitone observations are constant on a curve returning at every phase. -/
theorem recurrent_le {X : Type} [PseudoMetricSpace X] {f : ℝ → X}
    (hrec : ∀ s : ℝ, Revisits fun t => f (t + s)) {P : X → ℝ}
    (hP : ∀ s, ContinuousAt P (f s)) (hm : Antitone (P ∘ f)) (s t : ℝ) :
    P (f s) ≤ P (f t) := by
  by_contra! h
  obtain ⟨δ, hp, hn⟩ := Metric.continuousAt_iff.mp (hP s) _ (sub_pos.mpr h)
  obtain ⟨k, hk⟩ := exists_nat_gt (t - s)
  obtain ⟨n, hd, hl⟩ := ((hrec s δ hp).and_eventually (eventually_ge_atTop k)).exists
  simp only [zero_add] at hd
  have ht : t ≤ n + s := (sub_le_iff_le_add).mp (hk.le.trans (by exact_mod_cast hl))
  have hle : P (f (n + s)) ≤ P (f t) := hm ht
  have he := hn hd
  rw [Real.dist_eq, abs_lt] at he
  linarith only [he.1, hle]

/-- The transformed system in the original physical time. -/
structure Curve (u v w J K H : ℝ → ℝ) (r : ℝ) : Prop where
  rp : 0 < r
  up : ∀ t, 0 < u t
  vp : ∀ t, 0 < v t
  wp : ∀ t, 0 < w t
  kp : ∀ t, 0 < K (u t)
  hp : ∀ t, 0 < H (u t)
  dw : ∀ t, HasDerivAt w (w t ^ 2 * J (u t)) t
  du : ∀ t, HasDerivAt u (w t * (v t - K (u t))) t
  dv : ∀ t, HasDerivAt v (r * (H (u t) - v t) - 2 * w t * v t * J (u t)) t
  moving : ∃ t, v t ≠ K (u t)
  returns : ∀ s : ℝ, Revisits fun t => (u (t + s), v (t + s), w (t + s))

/-- If the two signs hold on the actual range, the observable is decreasing and
strictly so when the ratio moves. Recurrence forces it to be constant. -/
theorem Curve.exclude {u v w J K H b db ψ χ : ℝ → ℝ} {r : ℝ}
    (h : Curve u v w J K H r)
    (hb : ∀ x ∈ range u, HasDerivAt b (db x) x)
    (hp : ∀ x ∈ range u, 0 < b x)
    (hd : ∀ x ∈ range u, 0 ≤ db x)
    (hψ : ∀ x ∈ range u, HasDerivAt ψ (J x + 2 * db x * √(K x)) x)
    (hχ : ∀ x ∈ range u, HasDerivAt χ (correction (H x) (K x) (b x)) x)
    (hs : ∀ x ∈ range u, (H x - K x) * (1 - b x / √(K x)) ≤ 0)
    (ht : ∀ x ∈ range u, J x * (ψ x - K x) ≤ 0) : False := by
  let f := fun t => (u t, v t, w t)
  let P := fun x : ℝ × ℝ × ℝ =>
    x.2.2 * (x.2.1 - 2 * b x.1 * √x.2.1 + ψ x.1) + r * χ x.1
  have hc (t : ℝ) : ContinuousAt P (f t) := by
    have hu : ContinuousAt Prod.fst (f t) := continuous_fst.continuousAt
    have B := (hb _ (mem_range_self (f := u) t)).continuousAt.comp (x := f t) hu
    have C := (hχ _ (mem_range_self (f := u) t)).continuousAt.comp (x := f t) hu
    have E := (hψ _ (mem_range_self (f := u) t)).continuousAt.comp (x := f t) hu
    exact continuous_snd.continuousAt.snd.mul
      ((continuous_snd.continuousAt.fst.sub
        ((continuousAt_const.mul B).mul continuous_snd.continuousAt.fst.sqrt)).add E)
      |>.add (continuousAt_const.mul C)
  have D (t : ℝ) : ∃ y, HasDerivAt (P ∘ f) y t ∧ y ≤ 0 ∧ (v t ≠ K (u t) → y < 0) := by
    have hx := mem_range_self (f := u) t
    exact ⟨_, comparison_deriv (h.dw t) (h.du t) (h.dv t) (h.vp t)
      (hb _ hx) (hψ _ hx) (hχ _ hx), comparison_sign (h.hp t) (h.kp t) (h.vp t)
        (hp _ hx) (hd _ hx) (h.wp t) h.rp (hs _ hx) (ht _ hx)⟩
  choose g dg hg hs' using D
  have hm := antitone_of_hasDerivAt_nonpos dg hg
  obtain ⟨t, ht⟩ := h.moving
  have ht' : IsLocalMax (P ∘ f) t :=
    Filter.Eventually.of_forall fun s => recurrent_le (f := f) h.returns hc hm s t
  exact (hs' t ht).ne (ht'.hasDerivAt_eq_zero (dg t))

end ReactionFlow.Triple

end PartTripleCore

section PartTripleCalc

namespace ReactionFlow.Triple

open Real Set Filter Topology MeasureTheory

/-! Primitive construction on the exact observed interval. All derivatives are
taken at positive points of that interval. No bound at its endpoints is assumed. -/

variable {u v w J K H : ℝ → ℝ} {r a : ℝ}

theorem Curve.interval (h : Curve u v w J K H r) : OrdConnected (range u) :=
  (isPreconnected_range (continuous_iff_continuousAt.mpr fun t =>
    (h.du t).continuousAt)).ordConnected

theorem Curve.pos (h : Curve u v w J K H r) {x} (hx : x ∈ range u) : 0 < x := by
  obtain ⟨t, rfl⟩ := hx
  exact h.up t

theorem Curve.Kpos (h : Curve u v w J K H r) {x} (hx : x ∈ range u) : 0 < K x := by
  obtain ⟨t, rfl⟩ := hx
  exact h.kp t

private theorem primitive {D S : Set ℝ} {g : ℝ → ℝ}
    (hi : OrdConnected D) (ha : a ∈ D) (hs : IsOpen S) (hsub : D ⊆ S)
    (hg : ∀ x ∈ S, ContinuousAt g x) (z : ℝ) :
    ∃ ψ : ℝ → ℝ, ψ a = z ∧ ∀ x ∈ D, HasDerivAt ψ (g x) x := by
  refine ⟨fun x => z + ∫ t in a..x, g t, by simp, ?_⟩
  intro x hx
  have hc : ContinuousOn g (uIcc a x) := continuousOn_of_forall_continuousAt
    (fun t ht => hg t (hsub (hi.uIcc_subset ha hx ht)))
  exact (intervalIntegral.integral_hasDerivAt_right hc.intervalIntegrable
    (ContinuousAt.stronglyMeasurableAtFilter hs hg x (hsub hx))
    (hg x (hsub hx))).const_add z

/-- Use only the derivative of the weight, its sign and comparison with K.
The corrector derivative is continuous locally even if K tends to zero elsewhere. -/
theorem Curve.compare {b db : ℝ → ℝ} (h : Curve u v w J K H r)
    (ha : a ∈ range u) (cj : Continuous J) (ck : Continuous K) (ch : Continuous H)
    (hb : ∀ x, 0 < x → HasDerivAt b (db x) x)
    (hp : ∀ x, 0 < x → 0 < b x)
    (hd : ∀ x, 0 < x → 0 ≤ db x)
    (cd : ∀ x, 0 < x → ContinuousAt db x)
    (hs : ∀ x ∈ range u, (H x - K x) * (1 - b x / √(K x)) ≤ 0)
    (ht : ∀ ψ : ℝ → ℝ, ψ a = K a →
      (∀ x ∈ range u, HasDerivAt ψ (J x + 2 * db x * √(K x)) x) →
      ∀ x ∈ range u, J x * (ψ x - K x) ≤ 0) : False := by
  let S := {x | 0 < x ∧ 0 < K x}
  have hS : IsOpen S := isOpen_Ioi.inter (isOpen_lt continuous_const ck)
  have hdS : range u ⊆ S := fun _ hx => ⟨h.pos hx, h.Kpos hx⟩
  have hc (x) (hx : x ∈ S) : ContinuousAt (fun y => J y + 2 * db y * √(K y)) x :=
    cj.continuousAt.add ((continuousAt_const.mul (cd _ hx.1)).mul ck.continuousAt.sqrt)
  obtain ⟨ψ, hψ, dψ⟩ := primitive h.interval ha hS hdS hc (K a)
  have he (x) (hx : x ∈ S) :
      ContinuousAt (fun y => correction (H y) (K y) (b y)) x := by
    have hk := Real.sqrt_pos.mpr hx.2
    have hb' := (hb x hx.1).continuousAt
    unfold correction
    fun_prop (disch := positivity)
  obtain ⟨χ, -, dχ⟩ := primitive h.interval ha hS hdS he 0
  exact h.exclude (fun x hx => hb x (h.pos hx)) (fun x hx => hp x (h.pos hx))
    (fun x hx => hd x (h.pos hx)) dψ dχ hs (ht ψ hψ dψ)

/-- Endpoint comparison for a function whose derivative is nonnegative on an
observed subinterval. -/
theorem ordered {f : ℝ → ℝ} {x y : ℝ} (hxy : x ≤ y)
    (hd : ∀ s ∈ Icc x y, ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt f d s) : f x ≤ f y := by
  have hc : ContinuousOn f (Icc x y) := fun z hz =>
    (hd z hz).choose_spec.2.continuousAt.continuousWithinAt
  have hm : MonotoneOn f (Icc x y) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..) hc
    · intro z hz
      exact (hd z (interior_subset hz)).choose_spec.2.differentiableAt.differentiableWithinAt
    · intro z hz
      obtain ⟨_, h, h'⟩ := hd z (interior_subset hz)
      rwa [h'.deriv]
  exact hm (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy

end ReactionFlow.Triple

end PartTripleCalc

section PartTriplePoly

namespace ReactionFlow.Triple

open Real Set Filter Topology MeasureTheory

/-! Growth on rays for the three quadratics of the ordinary triple family. -/

/-- Quadratic with a nonnegative leading coefficient and nonpositive intercept. -/
def Up (f : ℝ → ℝ) : Prop :=
  ∃ a b c : ℝ, 0 ≤ a ∧ c ≤ 0 ∧ ∀ x, f x = a * x ^ 2 + b * x + c

/-- Quadratic with a nonpositive leading coefficient and nonnegative intercept. -/
def Down (f : ℝ → ℝ) : Prop :=
  ∃ a b c : ℝ, a ≤ 0 ∧ 0 ≤ c ∧ ∀ x, f x = a * x ^ 2 + b * x + c

/-- Quadratic with nonnegative coefficients. -/
def Source (f : ℝ → ℝ) : Prop :=
  ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ ∀ x, f x = a * x ^ 2 + b * x + c

variable {f : ℝ → ℝ} {x y : ℝ}

private theorem poly_deriv (a b c x : ℝ) :
    HasDerivAt (fun x => a * x ^ 2 + b * x + c) (2 * a * x + b) x := by
  convert! ((((hasDerivAt_id' x).pow 2).const_mul a).add
    ((hasDerivAt_id' x).const_mul b)).add_const c using 1
  ring

theorem Up.slope (h : Up f) (x : ℝ) : ∃ d, HasDerivAt f d x ∧ f x ≤ x * d := by
  obtain ⟨a, b, c, ha, hc, h⟩ := h
  rw [funext h]
  refine ⟨_, poly_deriv a b c x, ?_⟩
  nlinarith only [hc, mul_nonneg ha (sq_nonneg x)]

theorem Up.ray (h : Up f) (hx : 0 < x) (hxy : x ≤ y) : y * f x ≤ x * f y := by
  obtain ⟨a, b, c, ha, hc, h⟩ := h
  rw [h, h]
  have hy := hx.trans_le hxy
  have hp : 0 ≤ (y - x) * (a * x * y - c) :=
    mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr (hc.trans (by positivity)))
  linarith only [hp]

theorem Up.grows (h : Up f) (hx : 0 < x) (hxy : x ≤ y) (hf : 0 ≤ f x) : f x ≤ f y :=
  le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right hxy hf).trans (h.ray hx hxy)) hx

theorem Down.neg (h : Down f) : Up (fun x => -f x) := by
  obtain ⟨a, b, c, ha, hc, h⟩ := h
  exact ⟨-a, -b, -c, neg_nonneg.mpr ha, neg_nonpos.mpr hc, fun x => by simp only [h]; ring⟩

theorem Down.slope (h : Down f) (x : ℝ) : ∃ d, HasDerivAt f d x ∧ x * d ≤ f x := by
  obtain ⟨d, hd, hs⟩ := h.neg.slope x
  change HasDerivAt (-f) d x at hd
  exact ⟨-d, by simpa using hd.neg, by linarith only [hs]⟩

theorem Down.ray (h : Down f) (hx : 0 < x) (hxy : x ≤ y) : x * f y ≤ y * f x := by
  simpa only [mul_neg, neg_le_neg_iff] using h.neg.ray hx hxy

theorem Down.falls (h : Down f) (hx : 0 < x) (hxy : x ≤ y) (hf : f x ≤ 0) : f y ≤ f x :=
  neg_le_neg_iff.mp (h.neg.grows hx hxy (neg_nonneg.mpr hf))

theorem Down.earlier (h : Down f) (hx : 0 < x) (hxy : x ≤ y) (hf : 0 ≤ f y) :
    0 ≤ f x :=
  nonneg_of_mul_nonneg_right ((mul_nonneg hx.le hf).trans (h.ray hx hxy)) (hx.trans_le hxy)

theorem Down.cont (h : Down f) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x => (h.slope x).choose_spec.1.continuousAt

theorem Up.cont (h : Up f) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x => (h.slope x).choose_spec.1.continuousAt

theorem Source.derivative (h : Source f) : ∃ d : ℝ → ℝ, Continuous d ∧
    (∀ x, HasDerivAt f (d x) x) ∧ ∀ x, 0 < x → 0 ≤ d x ∧ x * d x ≤ 2 * f x := by
  obtain ⟨a, b, c, ha, hb, hc, h⟩ := h
  rw [funext h]
  refine ⟨fun x => 2 * a * x + b, by fun_prop, poly_deriv a b c, ?_⟩
  intro x hx
  exact ⟨by positivity, by nlinarith only [hc, mul_nonneg hb hx.le]⟩

theorem Source.cont (h : Source f) : Continuous f := by
  obtain ⟨d, -, hd, -⟩ := h.derivative
  exact continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt

/-- Coefficient conditions and identities at a positive growth root. -/
structure Model (J F H K : ℝ → ℝ) (a : ℝ) : Prop where
  j : Up J
  f : Down F
  h : Source H
  l : Down (fun x => F x + H x)
  hp : ∀ x, 0 < x → 0 < H x
  k : ∀ x, K x = x * J x - F x
  ap : 0 < a
  root : J a = 0
  ka : 0 < K a

namespace Model

variable {J F H K : ℝ → ℝ} {a : ℝ} (m : Model J F H K a)

include m

theorem contK : Continuous K := by
  rw [funext m.k]
  exact (continuous_id.mul m.j.cont).sub m.f.cont

theorem below (hx : 0 < x) (hxa : x ≤ a) : J x ≤ 0 := by
  have h := m.j.ray hx hxa
  rw [m.root, mul_zero] at h
  exact nonpos_of_mul_nonpos_right h m.ap

theorem above (hax : a ≤ x) : 0 ≤ J x := by
  have h := m.j.ray m.ap hax
  rw [m.root, mul_zero] at h
  exact nonneg_of_mul_nonneg_right h m.ap

theorem fa : F a = -K a := by rw [m.k, m.root, mul_zero, zero_sub, neg_neg]

end Model

end ReactionFlow.Triple

end PartTriplePoly

section PartTriplePositive

namespace ReactionFlow.Triple

open Real Set Filter Topology MeasureTheory

/-! Positive drift at the zero of J. The function (F+H)/x decreases on
positive arguments whereas J increases above its zero. Their crossing
gives a single constant weight. -/

namespace Model

variable {J F H K : ℝ → ℝ} {a x y : ℝ} (m : Model J F H K a)

include m

private theorem large {t : ℝ} (ht : 0 < t) (hj : 0 < J t) :
    ∃ y, a ≤ y ∧ H y ≤ K y := by
  have hat : a ≤ t := le_of_not_gt fun e => hj.not_ge (m.below ht e.le)
  let y := max t ((t * (F a + H a)) / (a * J t))
  have hty : t ≤ y := le_max_left ..
  have hy := ht.trans_le hty
  have h := (div_le_iff₀ (mul_pos m.ap hj)).mp
    (show t * (F a + H a) / (a * J t) ≤ y from le_max_right ..)
  have hyj := m.j.ray ht hty
  have haj : F a + H a ≤ a * J y := by
    apply le_of_mul_le_mul_left _ ht
    linarith only [h, mul_le_mul_of_nonneg_left hyj m.ap.le]
  refine ⟨y, hat.trans hty, ?_⟩
  rw [m.k]
  apply le_of_mul_le_mul_left _ m.ap
  linarith only [m.l.ray m.ap (hat.trans hty), mul_le_mul_of_nonneg_left haj hy.le]

private theorem crossing (hs : 0 < F a + H a) (hj : ∃ t, 0 < t ∧ 0 < J t) :
    ∃ y, a ≤ y ∧ H y = K y := by
  obtain ⟨t, ht, hj⟩ := hj
  obtain ⟨b, hb, h⟩ := m.large ht hj
  have ha : K a - H a ≤ 0 := by linarith only [hs, m.fa]
  obtain ⟨y, hy, he⟩ := intermediate_value_Icc hb (m.contK.sub m.h.cont).continuousOn
    (show (0 : ℝ) ∈ Icc (K a - H a) (K b - H b) from ⟨ha, sub_nonneg.mpr h⟩)
  exact ⟨y, hy.1, (sub_eq_zero.mp he).symm⟩

private theorem Ksmall (hx : 0 < x) (hxa : x ≤ a) : K x ≤ K a := by
  have hfx : F a ≤ F x := by
    rcases le_total (F x) 0 with h | h
    · exact m.f.falls hx hxa h
    rw [m.fa]
    exact (neg_nonpos.mpr m.ka.le).trans h
  rw [m.k x]
  linarith only [m.fa, hfx, mul_nonpos_of_nonneg_of_nonpos hx.le (m.below hx hxa)]

private theorem Kgrows (hax : a ≤ x) (hxy : x ≤ y) : K x ≤ K y := by
  have hfa : F a ≤ 0 := m.fa.trans_le (neg_nonpos.mpr m.ka.le)
  have hx := m.ap.trans_le hax
  have hj := m.above hax
  rw [m.k x, m.k y]
  exact sub_le_sub (mul_le_mul hxy (m.j.grows hx hxy hj) hj (hx.trans_le hxy).le)
    (m.f.falls hx hxy ((m.f.falls m.ap hax hfa).trans hfa))

private theorem crossing_left (hx : 0 < x) (hxy : x ≤ y) (hay : a ≤ y)
    (he : H y = K y) : K x ≤ H x := by
  have hy := m.ap.trans_le hay
  have hj : J x ≤ J y := by
    rcases le_total x a with h | h
    · exact (m.below hx h).trans (m.above hay)
    exact m.j.grows hx hxy (m.above h)
  have eq : F y + H y = y * J y := by rw [he, m.k]; ring
  have h := m.l.ray hx hxy
  change x * (F y + H y) ≤ _ at h
  rw [eq] at h
  rw [m.k]
  apply le_of_mul_le_mul_left _ hy
  linarith only [h, mul_le_mul_of_nonneg_left hj (mul_pos hx hy).le]

private theorem crossing_right (hay : a ≤ y) (hyx : y ≤ x)
    (he : H y = K y) : H x ≤ K x := by
  have hy := m.ap.trans_le hay
  have hj := m.j.grows hy hyx (m.above hay)
  have eq : F y + H y = y * J y := by rw [he, m.k]; ring
  have h := m.l.ray hy hyx
  change _ ≤ x * (F y + H y) at h
  rw [eq] at h
  rw [m.k]
  apply le_of_mul_le_mul_left _ hy
  linarith only [h, mul_le_mul_of_nonneg_left hj (mul_pos (hy.trans_le hyx) hy).le]

private theorem constant_sign (hay : a ≤ y) (he : H y = K y)
    (hx : 0 < x) (hk : 0 < K x) :
    (H x - K x) * (1 - √(K y) / √(K x)) ≤ 0 := by
  have hp := Real.sqrt_pos.mpr hk
  rcases le_total x y with hxy | hyx
  · have h : K x ≤ K y := by
      rcases le_total x a with h | h
      · exact (m.Ksmall hx h).trans (m.Kgrows le_rfl hay)
      exact m.Kgrows h hxy
    exact mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (m.crossing_left hx hxy hay he))
      (sub_nonpos.mpr ((one_le_div hp).mpr (Real.sqrt_le_sqrt h)))
  exact mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (m.crossing_right hay hyx he))
    (sub_nonneg.mpr ((div_le_one hp).mpr (Real.sqrt_le_sqrt (m.Kgrows hay hyx))))

private theorem Kder (hax : a ≤ x) :
    ∃ d, HasDerivAt K d x ∧ J x ≤ d := by
  obtain ⟨j, hj, hj'⟩ := m.j.slope x
  obtain ⟨f, hf, hf'⟩ := m.f.slope x
  have hx := m.ap.trans_le hax
  have hfa := m.fa.trans_le (neg_nonpos.mpr m.ka.le)
  have hfx := (m.f.falls m.ap hax hfa).trans hfa
  have hdf := nonpos_of_mul_nonpos_right (hf'.trans hfx) hx
  rw [funext m.k]
  refine ⟨_, ((hasDerivAt_id' x).mul hj).sub hf, ?_⟩
  linarith only [hj', m.above hax, hdf]

private theorem weight_sign {S : Set ℝ} (hi : OrdConnected S) (ha : a ∈ S)
    {ψ : ℝ → ℝ} (he : ψ a = K a) (hd : ∀ x ∈ S, HasDerivAt ψ (J x) x)
    (hx : 0 < x) (hs : x ∈ S) : J x * (ψ x - K x) ≤ 0 := by
  rcases le_total x a with hxa | hax
  · have hle : -ψ x ≤ -ψ a := by
      apply ordered (f := fun z => -ψ z) hxa
      exact fun z hz => ⟨_, neg_nonneg.mpr (m.below (hx.trans_le hz.1) hz.2),
        (hd z (hi.out hs ha hz)).neg⟩
    apply mul_nonpos_of_nonpos_of_nonneg (m.below hx hxa)
    exact sub_nonneg.mpr ((m.Ksmall hx hxa).trans (he ▸ neg_le_neg_iff.mp hle))
  have hle : K a - ψ a ≤ K x - ψ x := by
    apply ordered (f := fun z => K z - ψ z) hax
    intro z hz
    obtain ⟨_, h, h'⟩ := m.Kder hz.1
    exact ⟨_, sub_nonneg.mpr h', h.sub (hd z (hi.out ha hs hz))⟩
  rw [he, sub_self] at hle
  exact mul_nonpos_of_nonneg_of_nonpos (m.above hax) (sub_nonpos.mpr (sub_nonneg.mp hle))

/-- Above the growth zero, the unique crossing supplies a constant positive weight. -/
theorem positive {u v w : ℝ → ℝ} {r : ℝ} (h : Curve u v w J K H r)
    (ha : a ∈ range u) (hl : 0 < F a + H a) (hj : ∃ t, 0 < J (u t)) : False := by
  obtain ⟨t, ht⟩ := hj
  obtain ⟨y, hay, he⟩ := m.crossing hl ⟨u t, h.up t, ht⟩
  refine h.compare (b := fun _ => √(K y)) (db := fun _ => 0)
    ha m.j.cont m.contK m.h.cont (fun _ _ => hasDerivAt_const _ _)
    (fun _ _ => Real.sqrt_pos.mpr (he ▸ m.hp y (m.ap.trans_le hay)))
    (fun _ _ => le_rfl) (fun _ _ => continuousAt_const)
    (fun _ hx => m.constant_sign hay he (h.pos hx) (h.Kpos hx)) ?_
  intro ψ he' hψ x hx
  simp only [mul_zero, zero_mul, add_zero] at hψ
  exact m.weight_sign h.interval ha he' hψ (h.pos hx) hx

end Model

end ReactionFlow.Triple

end PartTriplePositive

section PartTripleNegative

namespace ReactionFlow.Triple

open Real Set Filter Topology MeasureTheory

/-! In the negative drift case we can use the square root of the source
quadratic as weight everywhere. On the upper interval the additional term
in the growth derivative absorbs the change of weight. -/

private theorem source_bound {x H K d D : ℝ} (hx : 0 < x) (hh : 0 < H) (hk : 0 < K)
    (hd : 0 ≤ d) (hd' : x * d ≤ 2 * H) (hD : 0 ≤ D) (hle : K ≤ H + D) :
    x * (2 * (d / (2 * √H)) * √K - d) ≤ D := by
  have hs := Real.sqrt_pos.mpr hh
  have he : 2 * (d / (2 * √H)) * √K - d = d * (2 * √H * √K - 2 * H) / (2 * H) := by
    have h : 2 * (d / (2 * √H)) * √K = d * (√H * √K) / H := by
      field_simp
      rw [Real.sq_sqrt hh.le]
    rw [h]
    field_simp
  have h : 2 * √H * √K - 2 * H ≤ D := by
    nlinarith only [sq_nonneg (√K - √H), Real.sq_sqrt hh.le, Real.sq_sqrt hk.le, hle]
  rw [he, ← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (2 : ℝ) * H)]
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hx.le hd),
    mul_le_mul_of_nonneg_right hd' hD]

private theorem source_low {H K d : ℝ} (hh : 0 < H) (hd : 0 ≤ d) (hle : K ≤ H) :
    2 * (d / (2 * √H)) * √K ≤ d := by
  have hs := Real.sqrt_pos.mpr hh
  calc
    _ ≤ 2 * (d / (2 * √H)) * √H :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) (by positivity)
    _ = d := by field_simp

private theorem source_sign {H K : ℝ} (hk : 0 < K) :
    (H - K) * (1 - √H / √K) ≤ 0 := by
  have hs := Real.sqrt_pos.mpr hk
  rcases le_total H K with h | h
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
      (sub_nonneg.mpr ((div_le_one hs).mpr (Real.sqrt_le_sqrt h)))
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h)
    (sub_nonpos.mpr ((one_le_div hs).mpr (Real.sqrt_le_sqrt h)))

namespace Model

variable {J F H K ψ : ℝ → ℝ} {a x d : ℝ} (m : Model J F H K a)

include m

private theorem pair_deriv (x : ℝ) (dh : HasDerivAt H d x) :
    ∃ f, HasDerivAt F f x ∧ x * (f + d) ≤ F x + H x := by
  obtain ⟨f, hf, -⟩ := m.f.slope x
  obtain ⟨l, hl, hl'⟩ := m.l.slope x
  rw [← (hf.add dh).unique hl] at hl'
  exact ⟨_, hf, hl'⟩

private theorem upper_deriv (hx : 0 < x) (hk : 0 < K x)
    (hl : F x + H x ≤ 0) (hj : 0 ≤ J x)
    (hd : 0 ≤ d) (hd' : x * d ≤ 2 * H x) (dh : HasDerivAt H d x)
    (dp : HasDerivAt ψ (J x + 2 * (d / (2 * √(H x))) * √(K x)) x) :
    ∃ e, 0 ≤ e ∧ HasDerivAt (fun z => K z - ψ z) e x := by
  obtain ⟨f, df, hf⟩ := m.pair_deriv x dh
  obtain ⟨j, dj, hj'⟩ := m.j.slope x
  have eq : K x - H x = x * J x - (F x + H x) := by rw [m.k]; ring
  have hD : 0 ≤ K x - H x := by
    rw [eq]
    exact sub_nonneg.mpr (hl.trans (mul_nonneg hx.le hj))
  have he := source_bound hx (m.hp x hx) hk hd hd' hD (by linarith)
  have dK : HasDerivAt K (1 * J x + x * j - f) x := by
    rw [funext m.k]
    exact ((hasDerivAt_id' x).mul dj).sub df
  refine ⟨_, ?_, dK.sub dp⟩
  apply nonneg_of_mul_nonneg_right _ hx
  linarith only [he, hf, eq, mul_le_mul_of_nonneg_left hj' hx.le]

private theorem lower_deriv (hx : 0 < x) (hk : 0 < K x)
    (hl : F x + H x ≤ 0) (hj : J x ≤ 0)
    (hd : 0 ≤ d) (hd' : x * d ≤ 2 * H x) (dh : HasDerivAt H d x)
    (dp : HasDerivAt ψ (J x + 2 * (d / (2 * √(H x))) * √(K x)) x) :
    ∃ e, 0 ≤ e ∧ HasDerivAt (fun z => -F z - ψ z) e x := by
  obtain ⟨f, df, hf⟩ := m.pair_deriv x dh
  have hxj := mul_nonpos_of_nonneg_of_nonpos hx.le hj
  have he := source_bound hx (m.hp x hx) hk hd hd' (neg_nonneg.mpr hl) (by
    rw [m.k]
    linarith only [hxj])
  refine ⟨_, ?_, df.neg.sub dp⟩
  apply nonneg_of_mul_nonneg_right _ hx
  linarith only [he, hf, hxj]

private theorem early_deriv (hx : 0 < x) (hl : 0 ≤ F x + H x) (hj : J x ≤ 0)
    (hd : 0 ≤ d) (dh : HasDerivAt H d x)
    (dp : HasDerivAt ψ (J x + 2 * (d / (2 * √(H x))) * √(K x)) x) :
    ∃ e, 0 ≤ e ∧ HasDerivAt (fun z => H z - ψ z) e x := by
  have he : K x ≤ H x := by
    rw [m.k]
    linarith only [hl, mul_nonpos_of_nonneg_of_nonpos hx.le hj]
  exact ⟨_, sub_nonneg.mpr ((add_le_of_nonpos_left hj).trans (source_low (m.hp x hx) hd he)),
    dh.sub dp⟩

variable {u v w d : ℝ → ℝ} {r : ℝ}

private theorem weight_low (h : Curve u v w J K H r)
    (dh : ∀ z, HasDerivAt H (d z) z)
    (hd : ∀ z, 0 < z → 0 ≤ d z ∧ z * d z ≤ 2 * H z)
    (ha : a ∈ range u) (hψ : ψ a = K a)
    (dp : ∀ z ∈ range u, HasDerivAt ψ (J z + 2 * (d z / (2 * √(H z))) * √(K z)) z)
    (hx : x ∈ range u) (hxa : x ≤ a) (hl : F x + H x ≤ 0) :
    -F x ≤ ψ x := by
  have hle : -F x - ψ x ≤ -F a - ψ a := by
    apply ordered (f := fun z => -F z - ψ z) hxa
    intro z hz
    have hs := h.interval.out hx ha hz
    have hp := h.pos hs
    obtain ⟨h₁, h₂⟩ := hd z hp
    have hz' := (m.l.falls (h.pos hx) hz.1 hl).trans hl
    exact m.lower_deriv hp (h.Kpos hs) hz' (m.below hp hz.2) h₁ h₂ (dh z) (dp z hs)
  rw [hψ, m.fa, neg_neg, sub_self] at hle
  exact sub_nonpos.mp hle

private theorem weight_early (h : Curve u v w J K H r)
    (dh : ∀ z, HasDerivAt H (d z) z)
    (hd : ∀ z, 0 < z → 0 ≤ d z ∧ z * d z ≤ 2 * H z)
    (ha : a ∈ range u) (hψ : ψ a = K a)
    (dp : ∀ z ∈ range u, HasDerivAt ψ (J z + 2 * (d z / (2 * √(H z))) * √(K z)) z)
    (hx : x ∈ range u) (hxa : x ≤ a) (hl : 0 ≤ F x + H x) (hl' : F a + H a ≤ 0) :
    H x ≤ ψ x := by
  obtain ⟨y, hy, he⟩ := intermediate_value_Icc' hxa (m.f.cont.add m.h.cont).continuousOn
    (show (0 : ℝ) ∈ Icc (F a + H a) (F x + H x) from ⟨hl', hl⟩)
  change F y + H y = 0 at he
  have hmem := h.interval.out hx ha hy
  have hψy := m.weight_low h dh hd ha hψ dp hmem hy.2 he.le
  have hle : H x - ψ x ≤ H y - ψ y := by
    apply ordered (f := fun z => H z - ψ z) hy.1
    intro z hz
    have hs := h.interval.out hx hmem hz
    have hp := h.pos hs
    have hz' := m.l.earlier hp hz.2 he.ge
    exact m.early_deriv hp hz' (m.below hp (hz.2.trans hy.2))
      (hd z hp).1 (dh z) (dp z hs)
  linarith only [hle, he, hψy]

private theorem weight_upper (h : Curve u v w J K H r)
    (dh : ∀ z, HasDerivAt H (d z) z)
    (hd : ∀ z, 0 < z → 0 ≤ d z ∧ z * d z ≤ 2 * H z)
    (ha : a ∈ range u) (hψ : ψ a = K a)
    (dp : ∀ z ∈ range u, HasDerivAt ψ (J z + 2 * (d z / (2 * √(H z))) * √(K z)) z)
    (hx : x ∈ range u) (hax : a ≤ x) (hl : F a + H a ≤ 0) :
    ψ x ≤ K x := by
  have hle : K a - ψ a ≤ K x - ψ x := by
    apply ordered (f := fun z => K z - ψ z) hax
    intro z hz
    have hs := h.interval.out ha hx hz
    have hp := h.pos hs
    obtain ⟨h₁, h₂⟩ := hd z hp
    have hz' := (m.l.falls m.ap hz.1 hl).trans hl
    exact m.upper_deriv hp (h.Kpos hs) hz' (m.above hz.1) h₁ h₂ (dh z) (dp z hs)
  rw [hψ, sub_self] at hle
  exact sub_nonneg.mp hle

/-- The source weight needs no joins. Below the zero of J compare the
offset with −F or H according to the sign of F+H. Above it compare with K. -/
theorem negative (h : Curve u v w J K H r) (ha : a ∈ range u)
    (hl : F a + H a ≤ 0) : False := by
  obtain ⟨d, cd, dh, hd⟩ := m.h.derivative
  refine h.compare (b := fun z => √(H z)) (db := fun z => d z / (2 * √(H z)))
    ha m.j.cont m.contK m.h.cont (fun x hx => (dh x).sqrt (m.hp x hx).ne')
    (fun x hx => Real.sqrt_pos.mpr (m.hp x hx))
    (fun x hx => div_nonneg (hd x hx).1 (by positivity))
    (fun x hx => cd.continuousAt.div (continuousAt_const.mul m.h.cont.continuousAt.sqrt)
      (mul_pos two_pos (Real.sqrt_pos.mpr (m.hp x hx))).ne')
    (fun _ hx => source_sign (h.Kpos hx)) ?_
  intro ψ he dp z hz
  rcases le_total a z with haz | hza
  · exact mul_nonpos_of_nonneg_of_nonpos (m.above haz)
      (sub_nonpos.mpr (m.weight_upper h dh hd ha he dp hz haz hl))
  have hj := m.below (h.pos hz) hza
  apply mul_nonpos_of_nonpos_of_nonneg hj
  rw [sub_nonneg, m.k]
  have hneg := mul_nonpos_of_nonneg_of_nonpos (h.pos hz).le hj
  rcases le_total (F z + H z) 0 with hlo | hhi
  · linarith only [hneg, m.weight_low h dh hd ha he dp hz hza hlo]
  linarith only [hneg, hhi, m.weight_early h dh hd ha he dp hz hza hhi hl]

end Model

end ReactionFlow.Triple

end PartTripleNegative

section PartTriple

namespace ReactionFlow.Triple

open Real Set Filter Topology MeasureTheory

/-! Bringing the ordinary comparison back to the actual orbit. A one-way level
of the ratio is excluded by the differential barrier theorem and returns. -/

variable {u v w J K : ℝ → ℝ}

private theorem hits_lower (hrec : ∀ s : ℝ, Revisits fun t => (u (t + s), v (t + s), w (t + s)))
    {s t : ℝ} (hst : u t < u s) : ∃ z, s ≤ z ∧ u z < u s := by
  obtain ⟨k, hk⟩ := exists_nat_gt (s - t)
  obtain ⟨n, hn, hn'⟩ := ((hrec t _ (sub_pos.mpr hst)).and_eventually
    (eventually_ge_atTop k)).exists
  refine ⟨n + t, (sub_le_iff_le_add).mp (hk.le.trans (by exact_mod_cast hn')), ?_⟩
  simp only [zero_add, Prod.dist_eq, max_lt_iff, Real.dist_eq] at hn
  linarith only [(abs_lt.mp hn.1).2]

private theorem Kpos (hv : ∀ t, 0 < v t) (hw : ∀ t, 0 < w t)
    (du : ∀ t, HasDerivAt u (w t * (v t - K (u t))) t)
    (hrec : ∀ s : ℝ, Revisits fun t => (u (t + s), v (t + s), w (t + s))) (s : ℝ) :
    0 < K (u s) := by
  by_contra! h
  have bound (x : ℝ) (he : u s = u x) : 0 < w x * (v x - K (u x)) := by
    rw [← he]
    exact mul_pos (hw x) (sub_pos.mpr (h.trans_lt (hv x)))
  have hmin : IsLocalMin u s := by
    apply Filter.Eventually.of_forall
    intro t
    by_contra! ht
    obtain ⟨z, hz, hu⟩ := hits_lower hrec ht
    have hle := image_le_of_deriv_right_lt_deriv_boundary (f := fun _ => u s)
      (f' := fun _ => 0) (a := s) (b := z) continuousOn_const
      (fun x _ => (hasDerivAt_const x (u s)).hasDerivWithinAt) le_rfl du
      (fun x _ => bound x) (right_mem_Icc.mpr hz)
    exact hu.not_ge hle
  exact (bound s rfl).ne (hmin.hasDerivAt_eq_zero (du s)).symm

private theorem moving (du : ∀ t, HasDerivAt u (w t * (v t - K (u t))) t)
    (hturn : (∃ t, J (u t) < 0) ∧ ∃ t, 0 < J (u t)) : ∃ t, v t ≠ K (u t) := by
  by_contra! h
  obtain ⟨⟨x, hx⟩, y, hy⟩ := hturn
  have he : u x = u y := is_const_of_deriv_eq_zero
    (fun t => (du t).differentiableAt) (fun t => (du t).deriv.trans (by rw [h t]; ring)) x y
  exact hx.not_ge (by rw [he]; exact hy.le)

end ReactionFlow.Triple

namespace ReactionFlow

open Triple Set

/-- For ordinary quadratic triples, growth of both signs precludes recurrence
at every phase of a positive solution, including when a common zero exists. -/
theorem ordinary_no_return {F H J u v w : ℝ → ℝ} {r : ℝ}
    (hF : ∃ a b c : ℝ, a ≤ 0 ∧ 0 ≤ c ∧ ∀ x, F x = a * x ^ 2 + b * x + c)
    (hH : ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ ∀ x, H x = a * x ^ 2 + b * x + c)
    (hHpos : ∀ x, 0 < x → 0 < H x)
    (hL : ∃ a b c : ℝ, a ≤ 0 ∧ 0 ≤ c ∧ ∀ x, F x + H x = a * x ^ 2 + b * x + c)
    (hJ : ∃ a b c : ℝ, 0 ≤ a ∧ c ≤ 0 ∧ ∀ x, J x = a * x ^ 2 + b * x + c)
    (hturn : (∃ t, J (u t) < 0) ∧ ∃ t, 0 < J (u t))
    (hr : 0 < r) (hu : ∀ t, 0 < u t) (hv : ∀ t, 0 < v t) (hw : ∀ t, 0 < w t)
    (flow : ∀ t, let j := J (u t)
                 let k := u t * j - F (u t)
                 HasDerivAt w (w t ^ 2 * j) t ∧
                 HasDerivAt u (w t * (v t - k)) t ∧
                 HasDerivAt v (r * (H (u t) - v t) - 2 * w t * v t * j) t)
    (hrec : ∀ s : ℝ, Revisits fun t => (u (t + s), v (t + s), w (t + s))) : False := by
  let K := fun x => x * J x - F x
  have du (t) : HasDerivAt u (w t * (v t - K (u t))) t := (flow t).2.1
  have hk := Triple.Kpos hv hw du hrec
  have h : Curve u v w J K H r :=
    ⟨hr, hu, hv, hw, hk, fun t => hHpos _ (hu t), fun t => (flow t).1,
      du, fun t => (flow t).2.2, Triple.moving du hturn, hrec⟩
  have jc : Up J := hJ
  have cont : Continuous (J ∘ u) :=
    jc.cont.comp (continuous_iff_continuousAt.mpr fun t => (du t).continuousAt)
  obtain ⟨x, hx⟩ := hturn.1
  obtain ⟨y, hy⟩ := hturn.2
  obtain ⟨t, ht⟩ := intermediate_value_univ x y cont
    (show (0 : ℝ) ∈ Icc (J (u x)) (J (u y)) from ⟨hx.le, hy.le⟩)
  have m : Model J F H K (u t) := ⟨hJ, hF, hH, hL, hHpos, fun _ => rfl, hu t, ht, hk t⟩
  rcases le_or_gt (F (u t) + H (u t)) 0 with hn | hp
  · exact m.negative h (mem_range_self t) hn
  exact m.positive h (mem_range_self t) hp hturn.2

end ReactionFlow

end PartTriple

section PartQuadOrdinary

namespace ReactionFlow.Quad

open Triple

variable {a b z : Fin 4 → ℝ} {k l m : ℝ} {u v w : ℝ → ℝ}

/-- A weighted balance inequality controls the quadratic after the change of variables. -/
private theorem down_poly {f : ℝ → ℝ} {x y d : ℝ}
    (hk : 0 ≤ k) (hkl : k < l) (hl : l < 1) (hx : x ≤ 0) (hd : 0 ≤ d)
    (hs : x + l * y + d ≤ 0)
    (hf : ∀ t, f t = x * t ^ 2 + y * (t * (1 + k * t)) + d * (1 + k * t) ^ 2) :
    Down f := by
  refine ⟨x + k * y + k ^ 2 * d, y + 2 * k * d, d, ?_, hd, fun t => by rw [hf]; ring⟩
  have h₀ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hkl.le) hx
  have h₁ := mul_nonpos_of_nonneg_of_nonpos hk hs
  have h₂ := mul_nonneg (mul_nonneg hk hd)
    (sub_nonneg.mpr (mul_le_one₀ hl.le hk (hkl.trans hl).le))
  apply le_of_mul_le_mul_left _ (hk.trans_lt hkl)
  linarith only [h₀, h₁, h₂]

private theorem down_force (h : Coeff a b z k l m) : Down (poly a k) := by
  apply down_poly h.hk h.hkl h.hl h.a0 h.a2 (y := a 1) _ (fun _ => rfl)
  have ha := h.ba
  unfold balanced at ha
  linarith only [ha, mul_pos h.hm h.ha]

private theorem up_growth (h : Coeff a b z k l m) : Up (growth a b k) := by
  have hb : k * a 0 - b 0 + l * (k * a 1 - b 1) + (k * a 2 - b 2) ≤ 0 := by
    have ha := h.ba
    have hb := h.bb
    unfold balanced at ha hb
    rw [h.hb] at hb
    exact le_of_eq (by linear_combination k * ha - hb)
  have down : Down (fun t => -growth a b k t) := by
    refine down_poly h.hk h.hkl h.hl
      (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos h.hk h.a0).trans h.b0))
      (sub_nonneg.mpr (h.b2.trans (mul_nonneg h.hk h.a2))) hb ?_
    intro t
    unfold growth poly
    ring
  simpa only [neg_neg] using down.neg

private theorem down_net (h : Coeff a b z k l m) (ha : a 0 + a 3 / (-z 3) * z 0 ≤ 0) :
    Down (fun t => poly a k t + source a z k t) := by
  let q := a 3 / (-z 3)
  have hq : 0 < q := div_pos h.ha (neg_pos.mpr h.hz)
  refine down_poly h.hk h.hkl h.hl ha (add_nonneg h.a2 (mul_nonneg hq.le h.z2))
    (y := a 1 + q * z 1) ?_ ?_
  · have h₁ := h.ba
    have h₂ := h.bz
    unfold balanced at h₁ h₂
    have h₃ : q * (-z 3) = a 3 := div_mul_cancel₀ _ (neg_pos.mpr h.hz).ne'
    change a 0 + q * z 0 + l * (a 1 + q * z 1) + (a 2 + q * z 2) ≤ 0
    exact le_of_eq (by linear_combination h₁ + q * h₂ + m * h₃)
  intro t
  unfold source poly q
  ring

private theorem source_coeff (h : Coeff a b z k l m) : Source (source a z k) := by
  let q := a 3 / (-z 3)
  have hq : 0 < q := div_pos h.ha (neg_pos.mpr h.hz)
  have hk := h.hk
  have h₀ := h.z0
  have h₁ := h.z1
  have h₂ := h.z2
  refine ⟨q * (z 0 + k * z 1 + k ^ 2 * z 2), q * (z 1 + 2 * k * z 2), q * z 2,
    by positivity, by positivity, by positivity, ?_⟩
  intro t
  unfold source poly q
  ring

private theorem source_pos (h : Coeff a b z k l m) (x : ℝ) (hx : 0 < x) :
    0 < source a z k x := by
  apply mul_pos (div_pos h.ha (neg_pos.mpr h.hz))
  have hn : 0 < z 0 ∨ 0 < z 1 ∨ 0 < z 2 := by
    by_contra! h₁
    have hz := h.bz
    unfold balanced at hz
    linarith only [hz, h₁.1, mul_nonpos_of_nonneg_of_nonpos (h.hk.trans h.hkl.le) h₁.2.1,
      h₁.2.2, mul_neg_of_pos_of_neg h.hm h.hz]
  unfold poly
  have hk := h.hk
  have h₀ := h.z0
  have h₁ := h.z1
  have h₂ := h.z2
  rcases hn with hp | hp | hp <;> positivity

/-- If the net quadratic has nonpositive first coefficient, the ordinary
comparison rules out all the prescribed positive motions. -/
theorem ordinary (h : Coeff a b z k l m) (p : Motion a b z k u v w)
    (ha : a 0 + a 3 / (-z 3) * z 0 ≤ 0) : False :=
  ordinary_no_return (down_force h) (source_coeff h) (source_pos h)
    (down_net h ha) (up_growth h) p.turn (neg_pos.mpr h.hz)
    p.hu p.hv p.hw p.flow p.ret

end ReactionFlow.Quad

end PartQuadOrdinary

section PartQuadMotion

namespace ReactionFlow.Quad

open Function Equiv Matrix Real Finset Filter

variable {B : Fin 4 → Fin 3 → ℕ} {c r : Fin 4 → ℝ} {q : Fin 3 → ℝ}
  {f : ℝ → Fin 3 → ℝ} {a b z : Fin 4 → ℝ} {k l m : ℝ}

noncomputable def level (f : ℝ → Fin 3 → ℝ) (k t : ℝ) := f t 1 - k * f t 0

noncomputable def ratioAt (f : ℝ → Fin 3 → ℝ) (k t : ℝ) := f t 0 / level f k t

noncomputable def thirdAt (f : ℝ → Fin 3 → ℝ) (a : Fin 4 → ℝ) (k t : ℝ) :=
  a 3 * f t 2 / (level f k t) ^ 2

private theorem eval_level (a : Fin 4 → ℝ) (t : ℝ) (hw : 0 < level f k t) :
    quad a (f t) = level f k t ^ 2 * poly a k (ratioAt f k t) + a 3 * f t 2 := by
  have hx : level f k t * ratioAt f k t = f t 0 := mul_div_cancel₀ _ hw.ne'
  have hy : level f k t * (1 + k * ratioAt f k t) = f t 1 := by
    rw [mul_add, mul_one, mul_left_comm, hx]
    unfold level
    ring
  unfold poly quad
  conv_lhs =>
    rw [← hx, ← hy]
  ring

private theorem change_level (t : ℝ) (hb : b 3 = k * a 3)
    (hw : 0 < level f k t) :
    quad b (f t) - k * quad a (f t) =
      level f k t ^ 2 * growth a b k (ratioAt f k t) := by
  rw [eval_level b t hw, eval_level a t hw, hb]
  unfold growth
  ring

private theorem ratio_deriv (t : ℝ) (j : ℝ) (hw : 0 < level f k t)
    (dw : HasDerivAt (level f k) (level f k t ^ 2 * j) t)
    (dx : HasDerivAt (fun t => f t 0) (quad a (f t)) t) :
    HasDerivAt (ratioAt f k)
      (level f k t * (thirdAt f a k t - (ratioAt f k t * j - poly a k (ratioAt f k t)))) t := by
  convert! dx.div dw hw.ne' using 1
  rw [eval_level a t hw]
  simp only [thirdAt, ratioAt]
  field_simp
  ring

private theorem third_deriv (a : Fin 4 → ℝ) (t : ℝ) (j : ℝ) (hw : 0 < level f k t)
    (hz : z 3 < 0) (dw : HasDerivAt (level f k) (level f k t ^ 2 * j) t)
    (dz : HasDerivAt (fun t => f t 2) (quad z (f t)) t) :
    HasDerivAt (thirdAt f a k)
      ((-z 3) * (source a z k (ratioAt f k t) - thirdAt f a k t) -
        2 * level f k t * thirdAt f a k t * j) t := by
  convert! ((dz.const_mul (a 3)).div (dw.pow 2) (pow_ne_zero _ hw.ne')) using 1
  rw [eval_level z t hw]
  simp only [thirdAt, source, Pi.pow_apply]
  have hn := hz.ne
  field_simp
  ring

private theorem turns_growth (hf : TestPath (kinetics tripleInput B c r q) f)
    (o : Oriented (row B c r q 0) (row B c r q 1) f k) :
    let g := fun t => growth (row B c r q 0) (row B c r q 1) k (ratioAt f k t)
    (∃ t, g t < 0) ∧ ∃ t, 0 < g t := by
  intro g
  have e (t) : kinetics tripleInput B c r q (f t) 1 - k * kinetics tripleInput B c r q (f t) 0 =
      level f k t ^ 2 * g t := by
    rw [eval_triple, eval_triple]
    exact change_level t o.2.1 (o.2.2 t)
  constructor
  · obtain ⟨t, ht⟩ := hf.turns ![-k, 1, 0] (by intro h; simpa using congrFun h 1)
    refine ⟨t, neg_of_mul_neg_right ?_ (sq_nonneg (level f k t))⟩
    rw [← e]
    simp [Fin.sum_univ_three] at ht
    linarith only [ht]
  · obtain ⟨t, ht⟩ := hf.turns ![k, -1, 0] (by intro h; simpa using congrFun h 1)
    refine ⟨t, pos_of_mul_pos_right ?_ (sq_nonneg (level f k t))⟩
    rw [← e]
    simp [Fin.sum_univ_three] at ht
    linarith only [ht]

theorem make_motion (H : Counter tripleInput B c r q)
    (hf : TestPath (kinetics tripleInput B c r q) f)
    (o : Oriented (row B c r q 0) (row B c r q 1) f k) :
    Motion (row B c r q 0) (row B c r q 1) (row B c r q 2) k
      (ratioAt f k) (thirdAt f (row B c r q 0) k) (level f k) := by
  have hw (t) : 0 < level f k t := o.2.2 t
  have d (t i) : HasDerivAt (fun t => f t i) (quad (row B c r q i) (f t)) t := by
    have h := hasDerivAt_pi.mp (hf.deriv t) i
    rw [eval_triple] at h
    exact h
  refine ⟨fun t => div_pos (hf.pos t _) (hw t),
    fun t => div_pos (mul_pos o.1 (hf.pos t _)) (pow_pos (hw t) _), hw, ?_, ?_, turns_growth hf o⟩
  · intro t j h
    have dw := (d t 1).sub ((d t 0).const_mul k)
    rw [change_level t o.2.1 (hw t)] at dw
    exact ⟨dw, ratio_deriv t j (hw t) dw (d t 0), third_deriv _ t j (hw t) (row_z H) dw (d t 2)⟩
  · intro s
    let P := fun y : Fin 3 → ℝ =>
      (y 0 / (y 1 - k * y 0), row B c r q 0 3 * y 2 / (y 1 - k * y 0)^2, y 1 - k*y 0)
    have hp : ContinuousAt P (f (0+s)) := by
      have hn := (o.2.2 (0+s)).ne'
      unfold P
      fun_prop (disch := first | exact hn | exact pow_ne_zero _ hn)
    exact (hf.recurs s).map P hp

end ReactionFlow.Quad

end PartQuadMotion

section PartComplete

namespace ReactionFlow

open Quad

theorem tripleExcluded : Exclude tripleInput := by
  intro B c r q H
  obtain ⟨B', c', r', q', f, k, H', hf, o⟩ := orient H
  have h := make_coeff H' hf o
  have p := make_motion H' hf o
  rcases le_or_gt (row B' c' r' q' 0 0 +
      row B' c' r' q' 0 3 / (-row B' c' r' q' 2 3) * row B' c' r' q' 2 0) 0 with h₀ | h₀
  · exact ordinary h p h₀
  · exact positive_lead H' h p h₀

end ReactionFlow

theorem OMA.solution : OMA.R_chem_chaos_four_reactions_two_molecules_R1_H3_R1.H2 := by
  refine ReactionFlow.reduce_systems ReactionFlow.chainExcluded ?_ ReactionFlow.tripleExcluded
  intro B c r q H
  obtain ⟨W, hW⟩ := ReactionFlow.rectangleModel H
  exact ReactionFlow.Square.impossible hW

end PartComplete
