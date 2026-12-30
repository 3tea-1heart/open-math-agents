import FormalConjectures.Paper.DeGiorgi

/-!
# From flatness at infinity to affine level sets

The first input gives slabs of arbitrarily small relative width along large
scales. The second propagates the same relative width to one smaller scale
as long as the absolute width has not dropped below a prescribed cutoff.
Neither the new radius nor the normal needs to be unique.

For any target ball we choose the initial relative width small enough that
even the last contraction still covers the ball. Compactness then gives a
single limiting normal. Strict vertical monotonicity gives local
crossings, so the level is relatively open as well as closed in the
plane. No end limits along vertical lines are needed.
-/

namespace OMA.R_DeGiorgi_DeGiorgi_eight_R3

open Filter Topology
open scoped RealInnerProductSpace

/-- Sublinear deviations from planes along a sequence of radii. -/
def H1 : Prop :=
  ∀ u : EuclideanSpace ℝ (Fin 8) → ℝ,
    (DeGiorgi.IsBoundedSolution u ∧ DeGiorgi.HasPositiveDeriv u) →
    ∀ p : EuclideanSpace ℝ (Fin 8), ∀ d > (0 : ℝ), ∀ T > (0 : ℝ),
    ∃ R ≥ T, (∃ v : EuclideanSpace ℝ (Fin 8), ‖v‖ = 1 ∧ ∀ x : EuclideanSpace ℝ (Fin 8), u x = u p →
        ‖x - p‖ ≤ R → |⟪v, x - p⟫| ≤ d * R)

/-- One step of flatness propagation above an absolute width cutoff.
The permitted scale factors stay in a compact subinterval of (0,1). -/
def H2 : Prop :=
  ∀ u : EuclideanSpace ℝ (Fin 8) → ℝ,
    (DeGiorgi.IsBoundedSolution u ∧ DeGiorgi.HasPositiveDeriv u) →
    ∀ p : EuclideanSpace ℝ (Fin 8), ∀ ε > (0 : ℝ),
    ∃ a b δ : ℝ, 0 < a ∧ a ≤ b ∧ b < 1 ∧ 0 < δ ∧
      ∀ d : ℝ, 0 < d → d ≤ δ → ∀ R : ℝ, 0 < R → ε ≤ d * R →
        (∃ v : EuclideanSpace ℝ (Fin 8), ‖v‖ = 1 ∧ ∀ x : EuclideanSpace ℝ (Fin 8), u x = u p →
        ‖x - p‖ ≤ R → |⟪v, x - p⟫| ≤ d * R) →
        ∃ r : ℝ, a * R ≤ r ∧ r ≤ b * R ∧
          (∃ v : EuclideanSpace ℝ (Fin 8), ‖v‖ = 1 ∧ ∀ x : EuclideanSpace ℝ (Fin 8), u x = u p →
          ‖x - p‖ ≤ r → |⟪v, x - p⟫| ≤ d * r)

/-- Iterate above a cutoff while keeping the target ball inside every new ball. -/
lemma narrow (large : H1) (step : H2) (u : EuclideanSpace ℝ (Fin 8) → ℝ)
    (hu : DeGiorgi.IsBoundedSolution u ∧ DeGiorgi.HasPositiveDeriv u)
    (p : EuclideanSpace ℝ (Fin 8)) (T ε : ℝ) (hT : 0 < T) (hε : 0 < ε) :
    ∃ v : EuclideanSpace ℝ (Fin 8), ‖v‖ = 1 ∧ ∀ x : EuclideanSpace ℝ (Fin 8), u x = u p →
      ‖x - p‖ ≤ T → |⟪v, x - p⟫| ≤ ε := by
  obtain ⟨a, b, δ, ha, hab, hb, hδ, reduce⟩ := step u hu p ε hε
  let d := min δ (a * ε / T)
  have hd : 0 < d := lt_min hδ (by positivity)
  have hsmall : d * T ≤ a * ε := (le_div_iff₀ hT).mp (min_le_right _ _)
  obtain ⟨R, hR, hflat⟩ := large u hu p d hd T hT
  by_contra hno
  have iter (n : ℕ) : ∃ r : ℝ, T ≤ r ∧ r ≤ b ^ n * R ∧
      (∃ v : EuclideanSpace ℝ (Fin 8), ‖v‖ = 1 ∧ ∀ x : EuclideanSpace ℝ (Fin 8), u x = u p →
          ‖x - p‖ ≤ r → |⟪v, x - p⟫| ≤ d * r) := by
    induction n with
    | zero => exact ⟨R, hR, by simp, hflat⟩
    | succ n ih =>
      obtain ⟨r, hr, hr', hf⟩ := ih
      have hwide : ε ≤ d * r := by
        by_contra! h
        obtain ⟨v, hv, hv'⟩ := hf
        exact hno ⟨v, hv, fun x hx hx' => (hv' x hx (hx'.trans hr)).trans h.le⟩
      obtain ⟨s, hs, hs', hfs⟩ :=
        reduce d hd (min_le_left _ _) r (hT.trans_le hr) hwide hf
      refine ⟨s, ?_, hs'.trans ?_, hfs⟩
      · apply le_of_mul_le_mul_left _ hd
        calc
          d * T ≤ a * ε := hsmall
          _ ≤ a * (d * r) := mul_le_mul_of_nonneg_left hwide ha.le
          _ = d * (a * r) := by ring
          _ ≤ d * s := mul_le_mul_of_nonneg_left hs hd.le
      · rw [pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_left hr' (ha.le.trans hab)
  have hlim : Tendsto (fun n : ℕ => b ^ n * R) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (ha.le.trans hab) hb).mul_const R
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hT)).exists
  obtain ⟨r, hr, hr', _⟩ := iter n
  exact (hr.trans hr').not_gt hn

/-- A single subsequential limit works for all points of the level. -/
lemma limiting_normal (large : H1) (step : H2) (u : EuclideanSpace ℝ (Fin 8) → ℝ)
    (hu : DeGiorgi.IsBoundedSolution u ∧ DeGiorgi.HasPositiveDeriv u)
    (p : EuclideanSpace ℝ (Fin 8)) :
    ∃ v : EuclideanSpace ℝ (Fin 8), ‖v‖ = 1 ∧ ∀ x : EuclideanSpace ℝ (Fin 8), u x = u p →
      ⟪v, x - p⟫ = 0 := by
  have slabs (n : ℕ) :
      ∃ v : EuclideanSpace ℝ (Fin 8), ‖v‖ = 1 ∧ ∀ x : EuclideanSpace ℝ (Fin 8), u x = u p →
        ‖x - p‖ ≤ (n + 1 : ℝ) → |⟪v, x - p⟫| ≤ 1 / (n + 1 : ℝ) :=
    narrow large step u hu p _ _ (by positivity) (by positivity)
  choose v hv hbound using slabs
  obtain ⟨w, hw, φ, hφ, hlim⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 8)) 1).tendsto_subseq
    (x := v) (fun n => by simpa using hv n)
  refine ⟨w, by simpa using hw, ?_⟩
  intro x hx
  have htop : Tendsto (fun n => (φ n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  have habs : Tendsto (fun n => |⟪v (φ n), x - p⟫|) atTop (𝓝 |⟪w, x - p⟫|) :=
    (hlim.inner tendsto_const_nhds).abs
  have hzero : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  apply abs_nonpos_iff.mp
  apply le_of_tendsto_of_tendsto habs hzero
  filter_upwards [htop.eventually (eventually_ge_atTop ‖x - p‖)] with n hn
  exact hbound (φ n) x hx (hn.trans (le_add_of_nonneg_right zero_le_one))

/-- A small perturbation of the base point preserves a vertical crossing. -/
lemma crossing (u : EuclideanSpace ℝ (Fin 8) → ℝ)
    (hu : DeGiorgi.IsBoundedSolution u ∧ DeGiorgi.HasPositiveDeriv u)
    (f : ℝ → EuclideanSpace ℝ (Fin 8)) (hf : Continuous f) (s : ℝ) :
    ∀ᶠ r in 𝓝 s, ∃ t : ℝ, u (f r + t • EuclideanSpace.single 0 1) = u (f s) := by
  let p := f s
  let e : EuclideanSpace ℝ (Fin 8) := EuclideanSpace.single 0 1
  have inc : StrictMono (fun t : ℝ => u (p + t • e)) := by
    apply strictMono_of_deriv_pos
    intro t
    have shift : (fun s : ℝ => u (p + (t + s) • e)) =
        (fun s : ℝ => u (p + t • e + s • e)) := by
      funext s
      rw [add_smul, add_assoc]
    have h := deriv_comp_const_add (fun s : ℝ => u (p + s • e)) t 0
    rw [add_zero, shift] at h
    rw [← h]
    exact hu.2 (p + t • e)
  have low : u (f s + (-1 : ℝ) • e) < u (f s) := by
    simpa [p] using inc (by norm_num : (-1 : ℝ) < 0)
  have high : u (f s) < u (f s + (1 : ℝ) • e) := by
    simpa [p] using inc (by norm_num : (0 : ℝ) < 1)
  have hc (t : ℝ) : Continuous (fun r => u (f r + t • e)) :=
    hu.1.regular.continuous.comp (hf.add continuous_const)
  have left := (hc (-1)).continuousAt.eventually_lt continuousAt_const low
  have right := continuousAt_const.eventually_lt (hc 1).continuousAt high
  filter_upwards [left, right] with r hr hr'
  have line : Continuous (fun t : ℝ => u (f r + t • e)) :=
    hu.1.regular.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  exact intermediate_value_univ (-1) 1 line ⟨le_of_lt hr, le_of_lt hr'⟩

/-- Transversality follows by moving the base point a little along the normal.
Then the level fills every line through the anchor in the candidate plane. -/
lemma plane (u : EuclideanSpace ℝ (Fin 8) → ℝ)
    (hu : DeGiorgi.IsBoundedSolution u ∧ DeGiorgi.HasPositiveDeriv u)
    (p v : EuclideanSpace ℝ (Fin 8)) (hv : ‖v‖ = 1)
    (perp : ∀ x : EuclideanSpace ℝ (Fin 8), u x = u p →
      ⟪v, x - p⟫ = 0) :
    ∃ S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 8)),
      u ⁻¹' {u p} = S ∧ Module.finrank ℝ S.direction = 8 - 1 := by
  let L : EuclideanSpace ℝ (Fin 8) →ₗ[ℝ] ℝ := innerₗ (EuclideanSpace ℝ (Fin 8)) v
  have unit : L v = 1 := by
    change ⟪v, v⟫ = 1
    rw [real_inner_self_eq_norm_sq, hv, one_pow]
  let e : EuclideanSpace ℝ (Fin 8) := EuclideanSpace.single 0 1
  have transverse : L e ≠ 0 := by
    intro he
    let f : ℝ → EuclideanSpace ℝ (Fin 8) := fun s => p + s • v
    have hf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
    have near := (crossing u hu f hf 0).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
    obtain ⟨r, ⟨t, ht⟩, hr⟩ := (near.and self_mem_nhdsWithin).exists
    have ht' : u (p + r • v + t • e) = u p := by simpa [f, e] using ht
    have hz : L (p + r • v + t • e - p) = 0 := perp _ ht'
    rw [map_sub, map_add, map_add, map_smul, map_smul, he, unit, smul_zero,
      smul_eq_mul, mul_one] at hz
    exact (show 0 < r from hr).ne' (by linarith)
  refine ⟨AffineSubspace.mk' p (LinearMap.ker L), ?_, ?_⟩
  · ext x
    rw [Set.mem_preimage, Set.mem_singleton_iff, AffineSubspace.mem_coe,
      AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker]
    refine ⟨perp x, fun hx => ?_⟩
    let g : ℝ → EuclideanSpace ℝ (Fin 8) := fun r => p + r • (x - p)
    have hg : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
    let A := {r : ℝ | u (g r) = u p}
    have closed : IsClosed A := isClosed_eq (hu.1.regular.continuous.comp hg) continuous_const
    have opened : IsOpen A := by
      apply isOpen_iff_mem_nhds.mpr
      intro s hs
      filter_upwards [crossing u hu g hg s] with r hr
      obtain ⟨t, ht⟩ := hr
      have hz : L (g r + t • e - p) = 0 := perp _ (ht.trans hs)
      dsimp only [g] at hz
      rw [map_sub, map_add, map_add, map_smul, map_smul, hx, smul_zero, smul_eq_mul] at hz
      have ht0 := (mul_eq_zero.mp (show t * L e = 0 by linarith)).resolve_right transverse
      change u (g r) = u p
      simpa [ht0] using ht.trans (show u (g s) = u p from hs)
    have all := (show IsClopen A from ⟨closed, opened⟩).eq_univ ⟨0, by simp [A, g]⟩
    have one : (1 : ℝ) ∈ A := all.symm ▸ Set.mem_univ _
    simpa [A, g, add_comm] using one
  · have surj : Function.Surjective L :=
      fun r => ⟨r • v, by rw [map_smul, unit, smul_eq_mul, mul_one]⟩
    have rank := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr surj, finrank_euclideanSpace_fin] at rank
    simp at rank
    rw [AffineSubspace.direction_mk']
    omega

theorem main : H1 → H2 → type_of% @DeGiorgi.DeGiorgi_eight := by
  intro large step u hu y hy
  obtain ⟨p, rfl⟩ := hy
  obtain ⟨v, hv, hperp⟩ := limiting_normal large step u hu p
  exact plane u hu p v hv hperp

end OMA.R_DeGiorgi_DeGiorgi_eight_R3
