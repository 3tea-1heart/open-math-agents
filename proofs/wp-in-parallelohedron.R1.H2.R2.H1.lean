import OMAReductions.R_wp_in_parallelohedron_R1_H2_R2
import Mathlib

/-!
# Central symmetry of parallelohedra (Minkowski 1897)

We prove that every parallelohedron `P ⊆ ℝ^d` (`d ≥ 6`) with `0 ∈ interior P` is centrally
symmetric: `∃ c, ∀ x ∈ P, c + c - x ∈ P`.

The proof has three parts:
1. For a lattice-tiling convex polytope `P`, the symmetrized difference body
   `Q = (1 / 2) • (P + (-P))` packs `ℝ^d` under the same lattice, so comparing against a
   fundamental domain yields `volume Q ≤ volume P`.
2. By induction on dimension via Fubini and monotone CDF transport, we prove the
   Brunn-Minkowski inequality for compact convex bodies with nonempty interior.
3. Translating `P` so its centroid is `0` (giving `A`), for any nonzero continuous linear
   functional `f` we apply a linear automorphism putting `f` in coordinate `0`. The
   equality `volume ((1 / 2) • A + (1 / 2) • (-A)) ≤ volume A` forces the CDF transport
   between `A` and `-A` along `f` to be a constant shift `c₀`, which zero centroid forces
   to be `0`, giving `sup_{x ∈ A} f x = sup_{x ∈ -A} f x`. Hahn-Banach separation then
   yields `-A = A`, i.e., central symmetry of `P` around its centroid.
-/

namespace OMA.P_wp_in_parallelohedron_R1_H2_R2_H1

open OMA.S_wp_in_parallelohedron
open MeasureTheory Set Filter
open scoped Pointwise Topology ENNReal

/- Part 1: Elementary weighted AM-GM with equality and ConvexBody utilities -/

private lemma rpow_geom_le_arith {t x y : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hx : 0 < x) (hy : 0 < y) :
    x ^ (1 - t) * y ^ t ≤ (1 - t) * x + t * y := by
  have hden : 0 < (1 - t) * x + t * y := by positivity
  have hu : 0 < x / ((1 - t) * x + t * y) := div_pos hx hden
  have hv : 0 < y / ((1 - t) * x + t * y) := div_pos hy hden
  have hlu : Real.log (x / ((1 - t) * x + t * y)) ≤ x / ((1 - t) * x + t * y) - 1 :=
    Real.log_le_sub_one_of_pos hu
  have hlv : Real.log (y / ((1 - t) * x + t * y)) ≤ y / ((1 - t) * x + t * y) - 1 :=
    Real.log_le_sub_one_of_pos hv
  have hcomb :
      (1 - t) * Real.log (x / ((1 - t) * x + t * y)) +
        t * Real.log (y / ((1 - t) * x + t * y)) ≤ 0 := by
    have h1 := mul_le_mul_of_nonneg_left hlu (by linarith : 0 ≤ 1 - t)
    have h2 := mul_le_mul_of_nonneg_left hlv ht0.le
    have hsum :
        (1 - t) * (x / ((1 - t) * x + t * y) - 1) +
          t * (y / ((1 - t) * x + t * y) - 1) = 0 := by
      field_simp [hden.ne']
      ring
    linarith
  have hlog :
      (1 - t) * Real.log x + t * Real.log y ≤ Real.log ((1 - t) * x + t * y) := by
    rw [Real.log_div hx.ne' hden.ne', Real.log_div hy.ne' hden.ne'] at hcomb
    linarith
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_add, Real.exp_log hden] at hexp
  have hxpow : Real.exp ((1 - t) * Real.log x) = x ^ (1 - t) := by
    rw [Real.rpow_def_of_pos hx, mul_comm]
  have hypow : Real.exp (t * Real.log y) = y ^ t := by
    rw [Real.rpow_def_of_pos hy, mul_comm]
  rwa [hxpow, hypow] at hexp

private lemma bm_product_ineq {m : ℕ} (hm : 0 < m) {t a b : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (ha : 0 < a) (hb : 0 < b) :
    1 ≤ ((1 - t) * a ^ (1 / (m : ℝ)) + t * b ^ (1 / (m : ℝ))) ^ m *
      ((1 - t) * a⁻¹ + t * b⁻¹) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have ha' : 0 < a ^ (1 / (m : ℝ)) := Real.rpow_pos_of_pos ha _
  have hb' : 0 < b ^ (1 / (m : ℝ)) := Real.rpow_pos_of_pos hb _
  have h1 : (a ^ (1 / (m : ℝ))) ^ (1 - t) * (b ^ (1 / (m : ℝ))) ^ t ≤
      (1 - t) * a ^ (1 / (m : ℝ)) + t * b ^ (1 / (m : ℝ)) :=
    rpow_geom_le_arith ht0 ht1 ha' hb'
  have h1p : ((a ^ (1 / (m : ℝ))) ^ (1 - t) * (b ^ (1 / (m : ℝ))) ^ t) ^ m ≤
      ((1 - t) * a ^ (1 / (m : ℝ)) + t * b ^ (1 / (m : ℝ))) ^ m :=
    pow_le_pow_left₀ (by positivity) h1 m
  have h1_simp : ((a ^ (1 / (m : ℝ))) ^ (1 - t) * (b ^ (1 / (m : ℝ))) ^ t) ^ m =
      a ^ (1 - t) * b ^ t := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul ha.le, ← Real.rpow_mul ha.le,
      ← Real.rpow_mul hb.le, ← Real.rpow_mul hb.le]
    congr 1 <;> congr 1 <;> field_simp [hmR.ne']
  rw [h1_simp] at h1p
  have h2 : (a⁻¹) ^ (1 - t) * (b⁻¹) ^ t ≤ (1 - t) * a⁻¹ + t * b⁻¹ :=
    rpow_geom_le_arith ht0 ht1 (inv_pos.mpr ha) (inv_pos.mpr hb)
  have hprod : (a ^ (1 - t) * b ^ t) * ((a⁻¹) ^ (1 - t) * (b⁻¹) ^ t) = 1 := by
    rw [Real.inv_rpow ha.le, Real.inv_rpow hb.le]
    have hpa : a ^ (1 - t) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
    have hpb : b ^ t ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
    field_simp [hpa, hpb]
  calc (1 : ℝ)
      = (a ^ (1 - t) * b ^ t) * ((a⁻¹) ^ (1 - t) * (b⁻¹) ^ t) := hprod.symm
    _ ≤ ((1 - t) * a ^ (1 / (m : ℝ)) + t * b ^ (1 / (m : ℝ))) ^ m *
        ((1 - t) * a⁻¹ + t * b⁻¹) :=
        mul_le_mul h1p h2 (by positivity) (by positivity)

private lemma bm_product_eq_one_imp_eq {m : ℕ} (hm : 0 < m) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (heq : ((1 / 2 : ℝ) * a ^ (1 / (m : ℝ)) + (1 / 2 : ℝ) * b ^ (1 / (m : ℝ))) ^ m *
      ((1 / 2 : ℝ) * a⁻¹ + (1 / 2 : ℝ) * b⁻¹) = 1) :
    a = b := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have ha' : 0 < a ^ (1 / (m : ℝ)) := Real.rpow_pos_of_pos ha _
  have hb' : 0 < b ^ (1 / (m : ℝ)) := Real.rpow_pos_of_pos hb _
  have h1 : a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) ≤
      ((1 / 2 : ℝ) * a ^ (1 / (m : ℝ)) + (1 / 2 : ℝ) * b ^ (1 / (m : ℝ))) ^ m := by
    have h0 := rpow_geom_le_arith (t := (1 / 2 : ℝ)) (by norm_num) (by norm_num) ha' hb'
    have hp := pow_le_pow_left₀ (by positivity) h0 m
    have hsimp : ((a ^ (1 / (m : ℝ))) ^ (1 - (1 / 2 : ℝ)) *
        (b ^ (1 / (m : ℝ))) ^ (1 / 2 : ℝ)) ^ m = a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul ha.le, ← Real.rpow_mul ha.le,
        ← Real.rpow_mul hb.le, ← Real.rpow_mul hb.le]
      congr 1 <;> congr 1 <;> (field_simp [hmR.ne']; try norm_num)
    rw [hsimp] at hp
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hhalf] at hp
    exact hp
  have h2 : (a⁻¹) ^ (1 / 2 : ℝ) * (b⁻¹) ^ (1 / 2 : ℝ) ≤
      (1 / 2 : ℝ) * a⁻¹ + (1 / 2 : ℝ) * b⁻¹ := by
    have h0 := rpow_geom_le_arith (t := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      (inv_pos.mpr ha) (inv_pos.mpr hb)
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hhalf] at h0
    exact h0
  have hprod : (a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ)) *
      ((a⁻¹) ^ (1 / 2 : ℝ) * (b⁻¹) ^ (1 / 2 : ℝ)) = 1 := by
    rw [Real.inv_rpow ha.le, Real.inv_rpow hb.le]
    have hpa : a ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
    have hpb : b ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
    field_simp [hpa, hpb]
  have h2eq : (a⁻¹) ^ (1 / 2 : ℝ) * (b⁻¹) ^ (1 / 2 : ℝ) =
      (1 / 2 : ℝ) * a⁻¹ + (1 / 2 : ℝ) * b⁻¹ := by
    by_contra hne
    have hlt : (a⁻¹) ^ (1 / 2 : ℝ) * (b⁻¹) ^ (1 / 2 : ℝ) <
        (1 / 2 : ℝ) * a⁻¹ + (1 / 2 : ℝ) * b⁻¹ := lt_of_le_of_ne h2 hne
    have hstrict : 1 < ((1 / 2 : ℝ) * a ^ (1 / (m : ℝ)) + (1 / 2 : ℝ) * b ^ (1 / (m : ℝ))) ^ m *
        ((1 / 2 : ℝ) * a⁻¹ + (1 / 2 : ℝ) * b⁻¹) := by
      calc (1 : ℝ)
          = (a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ)) *
            ((a⁻¹) ^ (1 / 2 : ℝ) * (b⁻¹) ^ (1 / 2 : ℝ)) := hprod.symm
        _ < (a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ)) *
            ((1 / 2 : ℝ) * a⁻¹ + (1 / 2 : ℝ) * b⁻¹) :=
            mul_lt_mul_of_pos_left hlt (by positivity)
        _ ≤ ((1 / 2 : ℝ) * a ^ (1 / (m : ℝ)) + (1 / 2 : ℝ) * b ^ (1 / (m : ℝ))) ^ m *
            ((1 / 2 : ℝ) * a⁻¹ + (1 / 2 : ℝ) * b⁻¹) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith
  have hsq : (Real.sqrt a⁻¹ - Real.sqrt b⁻¹) ^ 2 = 0 := by
    have ha_sq : Real.sqrt a⁻¹ ^ 2 = a⁻¹ := Real.sq_sqrt (inv_nonneg.mpr ha.le)
    have hb_sq : Real.sqrt b⁻¹ ^ 2 = b⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hb.le)
    have hrt : (a⁻¹) ^ (1 / 2 : ℝ) = Real.sqrt a⁻¹ := (Real.sqrt_eq_rpow a⁻¹).symm
    have hrt2 : (b⁻¹) ^ (1 / 2 : ℝ) = Real.sqrt b⁻¹ := (Real.sqrt_eq_rpow b⁻¹).symm
    rw [hrt, hrt2] at h2eq
    nlinarith
  have hsr : Real.sqrt a⁻¹ = Real.sqrt b⁻¹ := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hinv : a⁻¹ = b⁻¹ := by
    have := congrArg (fun z => z ^ 2) hsr
    rwa [Real.sq_sqrt (inv_nonneg.mpr ha.le), Real.sq_sqrt (inv_nonneg.mpr hb.le)] at this
  exact inv_injective hinv

private structure ConvexBody (d : ℕ) (K : Set (Fin d → ℝ)) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  nonempty_interior : (interior K).Nonempty

private lemma ConvexBody.isClosed {d : ℕ} {K : Set (Fin d → ℝ)} (hK : ConvexBody d K) :
    IsClosed K := hK.compact.isClosed

private lemma ConvexBody.measurableSet {d : ℕ} {K : Set (Fin d → ℝ)} (hK : ConvexBody d K) :
    MeasurableSet K := hK.isClosed.measurableSet

private lemma ConvexBody.nonempty {d : ℕ} {K : Set (Fin d → ℝ)} (hK : ConvexBody d K) :
    K.Nonempty := hK.nonempty_interior.mono interior_subset

private lemma ConvexBody.vol_pos {d : ℕ} {K : Set (Fin d → ℝ)} (hK : ConvexBody d K) :
    0 < volume K :=
  lt_of_lt_of_le (isOpen_interior.measure_pos volume hK.nonempty_interior)
    (measure_mono interior_subset)

private lemma ConvexBody.vol_lt_top {d : ℕ} {K : Set (Fin d → ℝ)} (hK : ConvexBody d K) :
    volume K < ⊤ := hK.compact.measure_lt_top

private lemma ConvexBody.vol_toReal_pos {d : ℕ} {K : Set (Fin d → ℝ)} (hK : ConvexBody d K) :
    0 < (volume K).toReal :=
  ENNReal.toReal_pos hK.vol_pos.ne' hK.vol_lt_top.ne

private lemma convex_segment_mem_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hconv : Convex ℝ K) {x y : E} (hx : x ∈ K) (hy : y ∈ interior K)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (1 - t) • x + t • y ∈ interior K := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
  refine mem_interior.mpr ⟨Metric.ball ((1 - t) • x + t • y) (t * δ), ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (mul_pos ht0 hδ)⟩
  intro z hz
  let w : E := t⁻¹ • (z - (1 - t) • x)
  have hw : w ∈ Metric.ball y δ := by
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    have hdiff : w - y = t⁻¹ • (z - ((1 - t) • x + t • y)) := by
      dsimp only [w]
      calc t⁻¹ • (z - (1 - t) • x) - y
          = t⁻¹ • (z - (1 - t) • x) - t⁻¹ • (t • y) := by rw [inv_smul_smul₀ ht0.ne' y]
        _ = t⁻¹ • (z - ((1 - t) • x + t • y)) := by rw [← smul_sub, sub_sub]
    rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht0.le)]
    calc t⁻¹ * ‖z - ((1 - t) • x + t • y)‖
        < t⁻¹ * (t * δ) := mul_lt_mul_of_pos_left hz (inv_pos.mpr ht0)
      _ = δ := by field_simp [ht0.ne']
  have hz_eq : z = (1 - t) • x + t • w := by
    dsimp only [w]
    rw [smul_smul, mul_inv_cancel₀ ht0.ne', one_smul, add_sub_cancel]
  rw [hz_eq]
  exact hconv hx (interior_subset (hball hw)) (by linarith) ht0.le (by ring)

private lemma ConvexBody.translate {d : ℕ} {K : Set (Fin d → ℝ)} (hK : ConvexBody d K)
    (c : Fin d → ℝ) : ConvexBody d ((fun x => x + c) '' K) where
  compact := hK.compact.image (continuous_id.add continuous_const)
  convex := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, hK.convex hx hy ha hb hab, ?_⟩
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * x i + b * y i + c i = a * x i + b * y i + (a + b) * c i := by rw [hab, one_mul]
      _ = a * (x i + c i) + b * (y i + c i) := by ring
  nonempty_interior := by
    obtain ⟨x₀, hx₀⟩ := hK.nonempty_interior
    refine ⟨x₀ + c, mem_interior.mpr ⟨(fun x => x + c) '' interior K,
      Set.image_mono interior_subset, ?_, ⟨x₀, hx₀, rfl⟩⟩⟩
    have heq : (fun x => x + c) '' interior K = (fun x => x - c) ⁻¹' interior K := by
      ext z
      simp only [mem_image, mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa using hx
      · intro hz
        exact ⟨z - c, hz, sub_add_cancel z c⟩
    rw [heq]
    exact isOpen_interior.preimage (continuous_id.sub continuous_const)

private lemma volume_translate {d : ℕ} (K : Set (Fin d → ℝ)) (c : Fin d → ℝ) :
    volume ((fun x => x + c) '' K) = volume K := by
  have heq : (fun x => x + c) '' K = (fun x => -c + x) ⁻¹' K := by
    ext z
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have : -c + (x + c) = x := by abel
      rwa [this]
    · intro hz
      exact ⟨-c + z, hz, by abel⟩
  rw [heq, measure_preimage_add]

private lemma ConvexBody.scale {d : ℕ} {K : Set (Fin d → ℝ)} (hK : ConvexBody d K)
    {r : ℝ} (hr : 0 < r) : ConvexBody d (r • K) where
  compact := hK.compact.image (continuous_const_smul r)
  convex := hK.convex.smul r
  nonempty_interior := by
    obtain ⟨x₀, hx₀⟩ := hK.nonempty_interior
    refine ⟨r • x₀, mem_interior.mpr ⟨r • interior K, Set.smul_set_mono interior_subset, ?_,
      ⟨x₀, hx₀, rfl⟩⟩⟩
    have heq : r • interior K = (fun x => r⁻¹ • x) ⁻¹' interior K := by
      ext z
      simp only [Set.mem_smul_set, mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rwa [inv_smul_smul₀ hr.ne']
      · intro hz
        exact ⟨r⁻¹ • z, hz, smul_inv_smul₀ hr.ne' z⟩
    rw [heq]
    exact isOpen_interior.preimage (continuous_const_smul r⁻¹)

private lemma volume_scale_toReal {d : ℕ} (K : Set (Fin d → ℝ)) {r : ℝ} (hr : 0 ≤ r) :
    (volume (r • K)).toReal = r ^ d * (volume K).toReal := by
  rw [Measure.addHaar_smul_of_nonneg volume hr K, Module.finrank_fin_fun,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr d)]

private lemma ConvexBody.neg {d : ℕ} {K : Set (Fin d → ℝ)} (hK : ConvexBody d K) :
    ConvexBody d (-K) where
  compact := hK.compact.neg
  convex := hK.convex.neg
  nonempty_interior := by
    obtain ⟨x₀, hx₀⟩ := hK.nonempty_interior
    refine ⟨-x₀, mem_interior.mpr ⟨-interior K, ?_, isOpen_interior.neg, by simpa using hx₀⟩⟩
    intro x hx
    change -x ∈ K
    exact interior_subset (by simpa using hx)

private lemma volume_neg {d : ℕ} (K : Set (Fin d → ℝ)) : volume (-K) = volume K := by
  have heq : -K = (-1 : ℝ) • K := by
    ext x
    simp [Set.mem_neg]
  rw [heq, Measure.addHaar_smul volume (-1 : ℝ) K]
  simp

private lemma ConvexBody.minkowski_comb {d : ℕ} {K L : Set (Fin d → ℝ)}
    (hK : ConvexBody d K) (hL : ConvexBody d L) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ConvexBody d (α • K + β • L) where
  compact := (hK.scale hα).compact.add (hL.scale hβ).compact
  convex := (hK.scale hα).convex.add (hL.scale hβ).convex
  nonempty_interior := by
    obtain ⟨x₀, hx₀⟩ := (hK.scale hα).nonempty_interior
    obtain ⟨y₀, hy₀⟩ := (hL.scale hβ).nonempty_interior
    refine ⟨x₀ + y₀, mem_interior.mpr ⟨(fun z => z + y₀) '' interior (α • K), ?_, ?_,
      ⟨x₀, hx₀, rfl⟩⟩⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact Set.add_mem_add (interior_subset hx) (interior_subset hy₀)
    · have heq : (fun z => z + y₀) '' interior (α • K) =
          (fun z => z - y₀) ⁻¹' interior (α • K) := by
        ext z
        simp only [mem_image, mem_preimage]
        constructor
        · rintro ⟨x, hx, rfl⟩
          simpa using hx
        · intro hz
          exact ⟨z - y₀, hz, sub_add_cancel z y₀⟩
      rw [heq]
      exact isOpen_interior.preimage (continuous_id.sub continuous_const)

private lemma ConvexBody.vol_eq_vol_interior {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : ConvexBody d K) : volume (interior K) = volume K := by
  refine le_antisymm (measure_mono interior_subset) ?_
  obtain ⟨x₀, hx₀⟩ := hK.nonempty_interior
  let K₀ : Set (Fin d → ℝ) := (fun x => x + (-x₀)) '' K
  have hK₀ : ConvexBody d K₀ := hK.translate (-x₀)
  have h0 : (0 : Fin d → ℝ) ∈ interior K₀ := by
    refine mem_interior.mpr ⟨(fun x => x + (-x₀)) '' interior K, Set.image_mono interior_subset,
      ?_, ⟨x₀, hx₀, by abel⟩⟩
    have heq : (fun x => x + (-x₀)) '' interior K =
        (fun x => x + x₀) ⁻¹' interior K := by
      ext z
      simp only [mem_image, mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have : x + -x₀ + x₀ = x := by abel
        rwa [this]
      · intro hz
        exact ⟨z + x₀, hz, by abel⟩
    rw [heq]
    exact isOpen_interior.preimage (continuous_id.add continuous_const)
  have hvolK : volume K₀ = volume K := volume_translate K (-x₀)
  have hvolI : volume (interior K₀) = volume (interior K) := by
    have heq : interior K₀ = (fun x => x + (-x₀)) '' interior K := by
      let f := Homeomorph.addRight (-x₀)
      change interior (f '' K) = f '' interior K
      exact f.image_interior K |>.symm
    rw [heq, volume_translate]
  rw [← hvolK, ← hvolI]
  have hle_r : ∀ r : ℝ, 0 < r → r < 1 →
      ENNReal.ofReal (r ^ d) * volume K₀ ≤ volume (interior K₀) := by
    intro r hr0 hr1
    have hsub : r • K₀ ⊆ interior K₀ := by
      rintro _ ⟨x, hx, rfl⟩
      have hseg := convex_segment_mem_interior hK₀.convex hx h0 (t := 1 - r) (by linarith) (by linarith)
      simpa [sub_sub_cancel] using hseg
    calc ENNReal.ofReal (r ^ d) * volume K₀
        = volume (r • K₀) := by
            rw [Measure.addHaar_smul_of_nonneg volume hr0.le K₀, Module.finrank_fin_fun]
      _ ≤ volume (interior K₀) := measure_mono hsub
  have htoReal : (volume K₀).toReal ≤ (volume (interior K₀)).toReal := by
    have hfinI : volume (interior K₀) < ⊤ :=
      lt_of_le_of_lt (measure_mono interior_subset) hK₀.vol_lt_top
    have hseq : ∀ n : ℕ, ((1 - 1 / ((n : ℝ) + 2)) ^ d) * (volume K₀).toReal ≤
        (volume (interior K₀)).toReal := by
      intro n
      have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hr0 : 0 < 1 - 1 / ((n : ℝ) + 2) := by
        rw [sub_pos, div_lt_one hn]
        linarith
      have hr1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
        have : 0 < 1 / ((n : ℝ) + 2) := by positivity
        linarith
      have h1 := hle_r (1 - 1 / ((n : ℝ) + 2)) hr0 hr1
      have h2 := ENNReal.toReal_mono hfinI.ne h1
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr0.le d)] at h2
      exact h2
    have htend : Tendsto (fun n : ℕ => ((1 - 1 / ((n : ℝ) + 2)) ^ d) * (volume K₀).toReal)
        atTop (𝓝 ((1 ^ d) * (volume K₀).toReal)) := by
      have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        refine h0.congr fun n => ?_
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
        ring
      have hsub : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hinv
      simpa using (hsub.pow d).mul_const (volume K₀).toReal
    simpa using le_of_tendsto htend (Eventually.of_forall hseq)
  have hfinI : volume (interior K₀) < ⊤ :=
    lt_of_le_of_lt (measure_mono interior_subset) hK₀.vol_lt_top
  exact (ENNReal.toReal_le_toReal hK₀.vol_lt_top.ne hfinI.ne).mp htoReal

private lemma ConvexBody.linearEquiv {d : ℕ} {K : Set (Fin d → ℝ)} (hK : ConvexBody d K)
    (T : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) : ConvexBody d (T '' K) where
  compact := hK.compact.image (LinearMap.continuous_of_finiteDimensional T.toLinearMap)
  convex := hK.convex.linear_image T.toLinearMap
  nonempty_interior := by
    obtain ⟨x₀, hx₀⟩ := hK.nonempty_interior
    let hT : (Fin d → ℝ) ≃ₜ (Fin d → ℝ) :=
      { toEquiv := T.toEquiv
        continuous_toFun := LinearMap.continuous_of_finiteDimensional T.toLinearMap
        continuous_invFun := LinearMap.continuous_of_finiteDimensional T.symm.toLinearMap }
    refine ⟨T x₀, ?_⟩
    change hT x₀ ∈ interior (hT '' K)
    rw [← hT.image_interior K]
    exact ⟨x₀, hx₀, rfl⟩

/- Part 2: Volume comparison for a parallelohedron via fundamental domain -/

private lemma parallelohedron_diff_body_vol_le {d : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsParallelohedron P) (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior P) :
    let P₀ : Set (Fin d → ℝ) := (MeasurableEquiv.toLp 2 (Fin d → ℝ)) ⁻¹' P
    ConvexBody d P₀ ∧
      (volume ((1 / 2 : ℝ) • P₀ + (1 / 2 : ℝ) • (-P₀))).toReal ≤ (volume P₀).toReal := by
  intro P₀
  rcases hP with ⟨⟨S, hPS⟩, hPint, b, hcover, hpack⟩
  let e : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearEquiv
  have he_eq : P₀ = e ⁻¹' P := rfl
  have hP_comp : IsCompact P := by
    rw [hPS]
    exact Set.Finite.isCompact_convexHull (𝕜 := ℝ) S.finite_toSet
  have hP_conv : Convex ℝ P := by
    rw [hPS]
    exact convex_convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))
  have hP₀ : ConvexBody d P₀ := by
    refine ⟨?_, ?_, ?_⟩
    · rw [he_eq]
      exact e.toHomeomorph.isCompact_preimage.mpr hP_comp
    · rw [he_eq]
      exact hP_conv.linear_preimage e.toLinearMap
    · refine ⟨0, ?_⟩
      have he0 : e 0 = 0 := map_zero e
      have hpre : e ⁻¹' interior P ⊆ P₀ := Set.preimage_mono interior_subset
      exact mem_interior.mpr ⟨e ⁻¹' interior P, hpre, isOpen_interior.preimage e.continuous,
        by simpa [he0] using h0⟩
  refine ⟨hP₀, ?_⟩
  let Q : Set (EuclideanSpace ℝ (Fin d)) := (1 / 2 : ℝ) • P + (1 / 2 : ℝ) • (-P)
  let Q₀ : Set (Fin d → ℝ) := (1 / 2 : ℝ) • P₀ + (1 / 2 : ℝ) • (-P₀)
  have hQ₀_cb : ConvexBody d Q₀ := hP₀.minkowski_comb hP₀.neg (by norm_num) (by norm_num)
  have hQ_eq : Q₀ = e ⁻¹' Q := by
    ext x
    simp only [Q₀, Q, he_eq, Set.mem_add, Set.mem_smul_set, Set.mem_neg, mem_preimage]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b', hb', rfl⟩, rfl⟩
      refine ⟨(1 / 2 : ℝ) • e a, ⟨e a, ha, rfl⟩, (1 / 2 : ℝ) • e b',
        ⟨e b', by simpa [← map_neg] using hb', rfl⟩, ?_⟩
      simp [map_add, map_smul]
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b', hb', rfl⟩, hx⟩
      refine ⟨(1 / 2 : ℝ) • e.symm a, ⟨e.symm a, by simpa using ha, rfl⟩,
        (1 / 2 : ℝ) • e.symm b', ⟨e.symm b', by
          show e (-(e.symm b')) ∈ P
          rwa [map_neg, e.apply_symm_apply], rfl⟩, ?_⟩
      apply e.injective
      rw [map_add, map_smul, map_smul, e.apply_symm_apply, e.apply_symm_apply]
      exact hx
  have hQint_sub : interior Q ⊆ (1 / 2 : ℝ) • interior P + (1 / 2 : ℝ) • (-interior P) := by
    intro z hz
    have hcont : Tendsto (fun r : ℝ => r • z) (𝓝 (1 : ℝ)) (𝓝 z) := by
      have : Continuous (fun r : ℝ => r • z) := by fun_prop
      simpa using (this.continuousAt (x := (1 : ℝ))).tendsto
    have hev : ∀ᶠ r in 𝓝 (1 : ℝ), r • z ∈ Q :=
      hcont.eventually (mem_interior_iff_mem_nhds.mp hz)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    let r : ℝ := 1 + δ / 2
    have hr1 : 1 < r := by dsimp [r]; linarith
    have hr0 : 0 < r := by dsimp [r]; linarith
    have hrz : r • z ∈ Q := hball (by
      rw [Real.dist_eq]
      have : r - 1 = δ / 2 := by dsimp [r]; ring
      rw [this, abs_of_pos (half_pos hδ)]
      linarith)
    rcases hrz with ⟨_, ⟨a, ha, rfl⟩, _, ⟨b', hb', rfl⟩, hEq⟩
    have hinv0 : 0 < r⁻¹ := inv_pos.mpr hr0
    have hinv1 : r⁻¹ < 1 := (inv_lt_one₀ hr0).mpr hr1
    have ha_int : r⁻¹ • a ∈ interior P := by
      have hseg := convex_segment_mem_interior hP_conv ha h0 (t := 1 - r⁻¹)
        (by linarith) (by linarith)
      simpa [sub_sub_cancel] using hseg
    have hb_int : r⁻¹ • (-b') ∈ interior P := by
      have hseg := convex_segment_mem_interior hP_conv (by simpa using hb') h0 (t := 1 - r⁻¹)
        (by linarith) (by linarith)
      simpa [sub_sub_cancel] using hseg
    refine ⟨(1 / 2 : ℝ) • (r⁻¹ • a), ⟨r⁻¹ • a, ha_int, rfl⟩,
      (1 / 2 : ℝ) • (-(r⁻¹ • (-b'))), ⟨-(r⁻¹ • (-b')), by simpa using hb_int, rfl⟩, ?_⟩
    have hz' : z = r⁻¹ • ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b') :=
      (inv_smul_smul₀ hr0.ne' z).symm.trans (congrArg (r⁻¹ • ·) hEq.symm)
    rw [hz', smul_add, smul_comm r⁻¹ (1 / 2 : ℝ), smul_comm r⁻¹ (1 / 2 : ℝ)]
    simp
  have hQ_pack : ∀ v ∈ lattice b, ∀ w ∈ lattice b, v ≠ w →
      Disjoint ((fun x => v + x) '' interior Q) ((fun x => w + x) '' interior Q) := by
    intro v hv w hw hne
    rw [Set.disjoint_left]
    rintro z ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
    rcases hQint_sub hx₁ with ⟨_, ⟨a₁, ha₁, rfl⟩, _, ⟨b₁, hb₁, rfl⟩, rfl⟩
    rcases hQint_sub hx₂ with ⟨_, ⟨a₂, ha₂, rfl⟩, _, ⟨b₂, hb₂, rfl⟩, rfl⟩
    have hp : (1 / 2 : ℝ) • a₂ + (1 / 2 : ℝ) • (-b₁) ∈ interior P :=
      hP_conv.interior ha₂ (by simpa using hb₁) (by norm_num) (by norm_num) (by norm_num)
    have hq : (1 / 2 : ℝ) • a₁ + (1 / 2 : ℝ) • (-b₂) ∈ interior P :=
      hP_conv.interior ha₁ (by simpa using hb₂) (by norm_num) (by norm_num) (by norm_num)
    have hmeet : w + ((1 / 2 : ℝ) • a₂ + (1 / 2 : ℝ) • (-b₁)) =
        v + ((1 / 2 : ℝ) • a₁ + (1 / 2 : ℝ) • (-b₂)) := by
      have h1 : w - v = ((1 / 2 : ℝ) • a₁ + (1 / 2 : ℝ) • b₁) -
          ((1 / 2 : ℝ) • a₂ + (1 / 2 : ℝ) • b₂) := by
        rw [sub_eq_sub_iff_add_eq_add, add_comm ((1 / 2 : ℝ) • a₁ + (1 / 2 : ℝ) • b₁) v]
        exact hEq
      rw [← sub_eq_zero]
      have h2 : (w + ((1 / 2 : ℝ) • a₂ + (1 / 2 : ℝ) • (-b₁))) -
          (v + ((1 / 2 : ℝ) • a₁ + (1 / 2 : ℝ) • (-b₂))) =
          (w - v) - (((1 / 2 : ℝ) • a₁ + (1 / 2 : ℝ) • b₁) -
            ((1 / 2 : ℝ) • a₂ + (1 / 2 : ℝ) • b₂)) := by
        simp only [smul_neg]
        abel
      rw [h2, h1, sub_self]
    exact Set.disjoint_left.mp (hpack v hv w hw hne)
      ⟨(1 / 2 : ℝ) • a₁ + (1 / 2 : ℝ) • (-b₂), hq, hmeet.symm⟩
      ⟨(1 / 2 : ℝ) • a₂ + (1 / 2 : ℝ) • (-b₁), hp, rfl⟩
  let F : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | ∀ i : Fin d, 0 ≤ b.repr x i ∧ b.repr x i < 1}
  have hF_meas : MeasurableSet F := by
    have heq : F = ⋂ i : Fin d, {x | 0 ≤ b.repr x i} ∩ {x | b.repr x i < 1} := by
      ext x; simp [F]
    rw [heq]
    refine MeasurableSet.iInter fun i => MeasurableSet.inter ?_ ?_
    · exact measurableSet_le measurable_const
        ((LinearMap.continuous_of_finiteDimensional (b.coord i)).measurable)
    · exact measurableSet_lt
        ((LinearMap.continuous_of_finiteDimensional (b.coord i)).measurable) measurable_const
  let latVec : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) := fun k => ∑ i : Fin d, (k i : ℝ) • b i
  have hsmul_int : ∀ (m : ℤ) (v : EuclideanSpace ℝ (Fin d)), (m : ℝ) • v = m • v := fun m v => by
    ext i
    simp [zsmul_eq_mul]
  have hlat_mem : ∀ k : Fin d → ℤ, latVec k ∈ lattice b := by
    intro k
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [hsmul_int]
    exact Submodule.smul_mem _ (k i) (Submodule.subset_span ⟨i, rfl⟩)
  have hlat_repr : ∀ (k : Fin d → ℤ) (i : Fin d), b.repr (latVec k) i = (k i : ℝ) := by
    intro k i
    simp [latVec, map_sum, map_smul, b.repr_self, Finset.sum_apply, Finsupp.single_apply]
  have hlat_inj : Function.Injective latVec := by
    intro k₁ k₂ hk
    ext i
    have hi := congrArg (fun x => b.repr x i) hk
    rw [hlat_repr, hlat_repr] at hi
    exact_mod_cast hi
  have hlat_surj : ∀ v ∈ lattice b, ∃ k : Fin d → ℤ, latVec k = v := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨i, rfl⟩
      refine ⟨fun j => if j = i then 1 else 0, ?_⟩
      simp [latVec]
    · exact ⟨0, by simp [latVec]⟩
    · rintro x y _ _ ⟨k₁, rfl⟩ ⟨k₂, rfl⟩
      refine ⟨k₁ + k₂, ?_⟩
      simp [latVec, add_smul, Finset.sum_add_distrib]
    · rintro c x _ ⟨k, rfl⟩
      refine ⟨c • k, ?_⟩
      dsimp only [latVec]
      rw [← hsmul_int, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [smul_smul, Int.cast_mul]
  have hF_part : ∀ x : EuclideanSpace ℝ (Fin d), ∃! k : Fin d → ℤ, x ∈ (fun z => latVec k + z) '' F := by
    intro x
    let k₀ : Fin d → ℤ := fun i => ⌊b.repr x i⌋
    refine ⟨k₀, ?_, ?_⟩
    · refine ⟨x - latVec k₀, ?_, add_sub_cancel _ _⟩
      intro i
      simp only [map_sub, Finsupp.coe_sub, Pi.sub_apply, hlat_repr, k₀]
      exact ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
    · rintro k ⟨r, hr, rfl⟩
      ext i
      have h1 : b.repr (latVec k + r) i = (k i : ℝ) + b.repr r i := by
        simp [map_add, hlat_repr]
      have h2 := hr i
      dsimp only [k₀]
      rw [h1]
      exact (Int.floor_eq_iff.mpr ⟨by linarith [h2.1], by linarith [h2.2]⟩).symm
  have hF_disj : Pairwise (fun k₁ k₂ : Fin d → ℤ =>
      Disjoint ((fun z => latVec k₁ + z) '' F) ((fun z => latVec k₂ + z) '' F)) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact hne ((hF_part x).unique hx1 hx2)
  have hF_univ : (⋃ k : Fin d → ℤ, (fun z => latVec k + z) '' F) = Set.univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    exact (hF_part x).exists
  have hvol_sum : ∀ S : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet S →
      volume S = ∑' k : Fin d → ℤ, volume (((fun z => z - latVec k) '' S) ∩ F) := by
    intro S hS
    have hsplit : S = ⋃ k : Fin d → ℤ, (S ∩ ((fun z => latVec k + z) '' F)) := by
      rw [← Set.inter_iUnion, hF_univ, Set.inter_univ]
    have hdisj : Pairwise (fun k₁ k₂ =>
        Disjoint (S ∩ ((fun z => latVec k₁ + z) '' F)) (S ∩ ((fun z => latVec k₂ + z) '' F))) :=
      fun k₁ k₂ hne => (hF_disj hne).mono Set.inter_subset_right Set.inter_subset_right
    have hmeas : ∀ k : Fin d → ℤ, MeasurableSet (S ∩ ((fun z => latVec k + z) '' F)) := by
      intro k
      have heq : (fun z => latVec k + z) '' F = (fun z => -latVec k + z) ⁻¹' F := by
        ext z; simp only [mem_image, mem_preimage]
        exact ⟨fun ⟨y, hy, h⟩ => by rw [← h]; simpa using hy,
          fun hz => ⟨-latVec k + z, hz, by abel⟩⟩
      rw [heq]
      exact hS.inter (hF_meas.preimage (measurable_const.add measurable_id))
    conv_lhs => rw [hsplit]
    rw [measure_iUnion hdisj hmeas]
    refine tsum_congr fun k => ?_
    have heq : S ∩ ((fun z => latVec k + z) '' F) =
        (fun z => -latVec k + z) ⁻¹' (((fun z => z - latVec k) '' S) ∩ F) := by
      ext z
      simp only [mem_inter_iff, mem_image, mem_preimage]
      constructor
      · rintro ⟨hzS, r, hrF, rfl⟩
        exact ⟨⟨latVec k + r, hzS, by abel⟩, by simpa using hrF⟩
      · rintro ⟨⟨y, hyS, hyEq⟩, hzF⟩
        have hyz : y = z := by
          have := congrArg (fun u => u + latVec k) hyEq
          simpa [sub_add_cancel, add_comm, add_assoc] using this
        subst hyz
        exact ⟨hyS, -latVec k + y, hzF, by abel⟩
    rw [heq, measure_preimage_add]
  have hQ_le_F : volume (interior Q) ≤ volume F := by
    rw [hvol_sum (interior Q) isOpen_interior.measurableSet]
    have hdisj : Pairwise (fun k₁ k₂ : Fin d → ℤ =>
        Disjoint (((fun z => z - latVec k₁) '' interior Q) ∩ F)
          (((fun z => z - latVec k₂) '' interior Q) ∩ F)) := by
      intro k₁ k₂ hne
      rw [Set.disjoint_left]
      rintro x ⟨⟨y₁, hy₁, hy₁eq⟩, _⟩ ⟨⟨y₂, hy₂, hy₂eq⟩, _⟩
      have h1 : latVec (-k₁) + y₁ = x := by
        have hneg : latVec (-k₁) = -latVec k₁ := by
          simp [latVec, Finset.sum_neg_distrib]
        rw [hneg, ← hy₁eq]
        abel
      have h2 : latVec (-k₂) + y₂ = x := by
        have hneg : latVec (-k₂) = -latVec k₂ := by
          simp [latVec, Finset.sum_neg_distrib]
        rw [hneg, ← hy₂eq]
        abel
      have hne' : latVec (-k₁) ≠ latVec (-k₂) := fun h =>
        hne (neg_injective (hlat_inj h))
      exact Set.disjoint_left.mp (hQ_pack _ (hlat_mem (-k₁)) _ (hlat_mem (-k₂)) hne')
        ⟨y₁, hy₁, h1⟩ ⟨y₂, hy₂, h2⟩
    have hmeas : ∀ k : Fin d → ℤ,
        MeasurableSet (((fun z => z - latVec k) '' interior Q) ∩ F) := by
      intro k
      have heq : (fun z => z - latVec k) '' interior Q =
          (fun z => z + latVec k) ⁻¹' interior Q := by
        ext z; simp only [mem_image, mem_preimage]
        exact ⟨fun ⟨y, hy, h⟩ => by rw [← h]; simpa [sub_add_cancel] using hy,
          fun hz => ⟨z + latVec k, hz, add_sub_cancel_right z _⟩⟩
      rw [heq]
      exact (isOpen_interior.preimage (continuous_id.add continuous_const)).measurableSet.inter hF_meas
    rw [← measure_iUnion hdisj hmeas]
    exact measure_mono (Set.iUnion_subset fun _ => Set.inter_subset_right)
  have hF_le_P : volume F ≤ volume P := by
    rw [hvol_sum P hP_comp.isClosed.measurableSet]
    have hcov : F ⊆ ⋃ k : Fin d → ℤ, (((fun z => z - latVec k) '' P) ∩ F) := by
      intro x hxF
      obtain ⟨v, hv, hxv⟩ := hcover x
      obtain ⟨k, rfl⟩ := hlat_surj v hv
      refine Set.mem_iUnion.mpr ⟨-k, ?_, hxF⟩
      have hneg : latVec (-k) = -latVec k := by simp [latVec, Finset.sum_neg_distrib]
      refine ⟨x - latVec k, hxv, ?_⟩
      rw [hneg]
      abel
    exact (measure_mono hcov).trans (measure_iUnion_le _)
  have hvolP : volume P₀ = volume P :=
    (PiLp.volume_preserving_toLp (ι := Fin d)).measure_preimage_equiv P
  have hvolQint : volume (interior Q₀) = volume (interior Q) := by
    have heq : interior Q₀ = (MeasurableEquiv.toLp 2 (Fin d → ℝ)) ⁻¹' interior Q := by
      rw [hQ_eq]
      exact e.toHomeomorph.preimage_interior Q |>.symm
    rw [heq]
    exact (PiLp.volume_preserving_toLp (ι := Fin d)).measure_preimage_equiv (interior Q)
  have hQ0_le_P0 : volume Q₀ ≤ volume P₀ := by
    rw [← hQ₀_cb.vol_eq_vol_interior, hvolQint, hvolP]
    exact hQ_le_F.trans hF_le_P
  exact ENNReal.toReal_mono hP₀.vol_lt_top.ne hQ0_le_P0

/- Part 3: Brunn-Minkowski inequality by induction on dimension -/

private lemma compact_convex_real_eq_Icc {I : Set ℝ} (hcomp : IsCompact I) (hconv : Convex ℝ I)
    (hne : I.Nonempty) : I = Set.Icc (sInf I) (sSup I) := by
  have hbddB : BddBelow I := hcomp.bddBelow
  have hbddA : BddAbove I := hcomp.bddAbove
  have hmin : sInf I ∈ I := hcomp.isClosed.csInf_mem hne hbddB
  have hmax : sSup I ∈ I := hcomp.isClosed.csSup_mem hne hbddA
  refine subset_antisymm (fun x hx => ⟨csInf_le hbddB hx, le_csSup hbddA hx⟩) ?_
  exact hconv.ordConnected.out hmin hmax

private lemma compact_convex_real_sInf_lt_sSup {I : Set ℝ} (hcomp : IsCompact I)
    (hint : (interior I).Nonempty) : sInf I < sSup I := by
  obtain ⟨x, hx⟩ := hint
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have h1 : x - ε / 2 ∈ I := interior_subset (hball (by
    rw [Metric.mem_ball, Real.dist_eq]
    have : |x - ε / 2 - x| = ε / 2 := by
      rw [show x - ε / 2 - x = -(ε / 2) by ring, abs_neg, abs_of_pos (half_pos hε)]
    linarith))
  have h2 : x + ε / 2 ∈ I := interior_subset (hball (by
    rw [Metric.mem_ball, Real.dist_eq]
    have : |x + ε / 2 - x| = ε / 2 := by
      rw [show x + ε / 2 - x = ε / 2 by ring, abs_of_pos (half_pos hε)]
    linarith))
  have hle1 : sInf I ≤ x - ε / 2 := csInf_le hcomp.bddBelow h1
  have hle2 : x + ε / 2 ≤ sSup I := le_csSup hcomp.bddAbove h2
  linarith

private lemma brunn_minkowski_base (K L : Set (Fin 1 → ℝ))
    (hK : ConvexBody 1 K) (hL : ConvexBody 1 L)
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    (1 - t) * (volume K).toReal ^ (1 / ((1 : ℕ) : ℝ)) +
      t * (volume L).toReal ^ (1 / ((1 : ℕ) : ℝ)) ≤
    (volume ((1 - t) • K + t • L)).toReal ^ (1 / ((1 : ℕ) : ℝ)) := by
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  let he : (Fin 1 → ℝ) ≃L[ℝ] ℝ := (LinearEquiv.funUnique (Fin 1) ℝ ℝ).toContinuousLinearEquiv
  have hvol_eq : ∀ {S : Set (Fin 1 → ℝ)}, MeasurableSet (e '' S) → volume S = volume (e '' S) := by
    intro S hmeas
    have hpre : e ⁻¹' (e '' S) = S := e.preimage_image S
    have hmp := (volume_preserving_funUnique (Fin 1) ℝ).measure_preimage hmeas.nullMeasurableSet
    conv_lhs => rw [← hpre]
    exact hmp
  have hI_eq : ∀ {S : Set (Fin 1 → ℝ)}, ConvexBody 1 S →
      ∃ a b : ℝ, a < b ∧ e '' S = Set.Icc a b ∧ (volume S).toReal = b - a := by
    intro S hS
    have hcomp : IsCompact (e '' S) := hS.compact.image he.continuous
    have hconv : Convex ℝ (e '' S) := hS.convex.linear_image he.toLinearMap
    have hint : (interior (e '' S)).Nonempty := by
      obtain ⟨x₀, hx₀⟩ := hS.nonempty_interior
      refine ⟨he x₀, ?_⟩
      change he x₀ ∈ interior (he.toHomeomorph '' S)
      rw [← he.toHomeomorph.image_interior S]
      exact ⟨x₀, hx₀, rfl⟩
    refine ⟨sInf (e '' S), sSup (e '' S), compact_convex_real_sInf_lt_sSup hcomp hint,
      compact_convex_real_eq_Icc hcomp hconv (hint.mono interior_subset), ?_⟩
    have hI := compact_convex_real_eq_Icc hcomp hconv (hint.mono interior_subset)
    conv_lhs => rw [hvol_eq hcomp.isClosed.measurableSet, hI, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (compact_convex_real_sInf_lt_sSup hcomp hint).le)]
  obtain ⟨a₁, b₁, hab₁, hK_eq, hK_vol⟩ := hI_eq hK
  obtain ⟨a₂, b₂, hab₂, hL_eq, hL_vol⟩ := hI_eq hL
  have hcomb_eq : e '' ((1 - t) • K + t • L) =
      Set.Icc ((1 - t) * a₁ + t * a₂) ((1 - t) * b₁ + t * b₂) := by
    ext r
    simp only [mem_image, Set.mem_add, Set.mem_smul_set, mem_Icc]
    constructor
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
      have hx' : a₁ ≤ x 0 ∧ x 0 ≤ b₁ := by
        have hmem : e x ∈ Set.Icc a₁ b₁ := by rw [← hK_eq]; exact ⟨x, hx, rfl⟩
        exact hmem
      have hy' : a₂ ≤ y 0 ∧ y 0 ≤ b₂ := by
        have hmem : e y ∈ Set.Icc a₂ b₂ := by rw [← hL_eq]; exact ⟨y, hy, rfl⟩
        exact hmem
      change (1 - t) * a₁ + t * a₂ ≤ (1 - t) * x 0 + t * y 0 ∧
        (1 - t) * x 0 + t * y 0 ≤ (1 - t) * b₁ + t * b₂
      constructor <;> nlinarith
    · rintro ⟨hr1, hr2⟩
      let s : ℝ := (r - ((1 - t) * a₁ + t * a₂)) / ((1 - t) * (b₁ - a₁) + t * (b₂ - a₂))
      have hden : 0 < (1 - t) * (b₁ - a₁) + t * (b₂ - a₂) := by nlinarith
      have hs0 : 0 ≤ s := div_nonneg (by linarith) hden.le
      have hs1 : s ≤ 1 := (div_le_one hden).mpr (by linarith)
      let r₁ : ℝ := a₁ + s * (b₁ - a₁)
      let r₂ : ℝ := a₂ + s * (b₂ - a₂)
      have hr₁ : r₁ ∈ Set.Icc a₁ b₁ := ⟨by nlinarith, by nlinarith⟩
      have hr₂ : r₂ ∈ Set.Icc a₂ b₂ := ⟨by nlinarith, by nlinarith⟩
      rw [← hK_eq] at hr₁
      rw [← hL_eq] at hr₂
      obtain ⟨x, hx, hxe⟩ := hr₁
      obtain ⟨y, hy, hye⟩ := hr₂
      refine ⟨(1 - t) • x + t • y, ⟨(1 - t) • x, ⟨x, hx, rfl⟩, t • y, ⟨y, hy, rfl⟩, rfl⟩, ?_⟩
      change (1 - t) * x 0 + t * y 0 = r
      have hx0 : x 0 = r₁ := hxe
      have hy0 : y 0 = r₂ := hye
      rw [hx0, hy0]
      dsimp only [r₁, r₂, s]
      field_simp [hden.ne']
      ring
  have hvolM : (volume ((1 - t) • K + t • L)).toReal =
      (1 - t) * (b₁ - a₁) + t * (b₂ - a₂) := by
    rw [hvol_eq (by rw [hcomb_eq]; exact measurableSet_Icc), hcomb_eq, Real.volume_Icc, ENNReal.toReal_ofReal (by nlinarith)]
    ring
  simp [hK_vol, hL_vol, hvolM]

private def splitCLE (n : ℕ) : (Fin (n + 2) → ℝ) ≃L[ℝ] ℝ × (Fin (n + 1) → ℝ) where
  toFun x := (x 0, Fin.tail x)
  invFun p := Fin.cons p.1 p.2
  left_inv x := Fin.cons_self_tail x
  right_inv p := Prod.ext (by simp) (by simp)
  map_add' _ _ := by ext <;> rfl
  map_smul' _ _ := by ext <;> rfl
  continuous_toFun := (continuous_apply 0).prodMk (continuous_pi fun i => continuous_apply i.succ)
  continuous_invFun := continuous_pi fun i => by
    refine Fin.cases ?_ ?_ i
    · exact continuous_fst
    · intro j; exact (continuous_apply j).comp continuous_snd

private def slice {n : ℕ} (S : Set (Fin (n + 2) → ℝ)) (s : ℝ) : Set (Fin (n + 1) → ℝ) :=
  {y | (splitCLE n).symm (s, y) ∈ S}

private noncomputable def sliceVol {n : ℕ} (S : Set (Fin (n + 2) → ℝ)) (s : ℝ) : ℝ :=
  (volume (slice S s)).toReal

private lemma slice_comb {n : ℕ} (S₁ S₂ : Set (Fin (n + 2) → ℝ)) (t s₁ s₂ : ℝ) :
    (1 - t) • slice S₁ s₁ + t • slice S₂ s₂ ⊆
      slice ((1 - t) • S₁ + t • S₂) ((1 - t) * s₁ + t * s₂) := by
  rintro _ ⟨_, ⟨y₁, hy₁, rfl⟩, _, ⟨y₂, hy₂, rfl⟩, rfl⟩
  change (splitCLE n).symm ((1 - t) * s₁ + t * s₂, (1 - t) • y₁ + t • y₂) ∈ (1 - t) • S₁ + t • S₂
  have heq : (splitCLE n).symm ((1 - t) * s₁ + t * s₂, (1 - t) • y₁ + t • y₂) =
      (1 - t) • (splitCLE n).symm (s₁, y₁) + t • (splitCLE n).symm (s₂, y₂) := by
    rw [← map_smul, ← map_smul, ← map_add]
    rfl
  rw [heq]
  exact Set.add_mem_add ⟨_, hy₁, rfl⟩ ⟨_, hy₂, rfl⟩

private lemma proj0_eq_Icc {n : ℕ} {S : Set (Fin (n + 2) → ℝ)} (hS : ConvexBody (n + 2) S) :
    ∃ a b : ℝ, a < b ∧ (fun x : Fin (n + 2) → ℝ => x 0) '' S = Set.Icc a b := by
  let π : (Fin (n + 2) → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0
  have hcomp : IsCompact (π '' S) := hS.compact.image (continuous_apply 0)
  have hconv : Convex ℝ (π '' S) := hS.convex.linear_image π
  have hint : (interior (π '' S)).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hS.nonempty_interior
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
    refine ⟨x₀ 0, mem_interior.mpr ⟨Metric.ball (x₀ 0) ε, ?_, Metric.isOpen_ball,
      Metric.mem_ball_self hε⟩⟩
    intro r hr
    let x : Fin (n + 2) → ℝ := Fin.cons r (Fin.tail x₀)
    have hx : x ∈ Metric.ball x₀ ε := by
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro i
      refine Fin.cases ?_ ?_ i
      · simpa [x] using hr
      · intro j; simpa [x, Fin.tail, dist_self] using hε
    exact ⟨x, interior_subset (hball hx), by simp [π, x]⟩
  exact ⟨sInf (π '' S), sSup (π '' S), compact_convex_real_sInf_lt_sSup hcomp hint,
    compact_convex_real_eq_Icc hcomp hconv (hint.mono interior_subset)⟩

private lemma slice_convexBody {n : ℕ} {S : Set (Fin (n + 2) → ℝ)} (hS : ConvexBody (n + 2) S)
    {a b : ℝ} (hproj : (fun x : Fin (n + 2) → ℝ => x 0) '' S = Set.Icc a b)
    {s : ℝ} (hs : s ∈ Set.Ioo a b) : ConvexBody (n + 1) (slice S s) := by
  have hclosed : IsClosed (slice S s) :=
    hS.isClosed.preimage ((splitCLE n).symm.continuous.comp (continuous_const.prodMk continuous_id))
  have hbdd : Bornology.IsBounded (slice S s) := by
    obtain ⟨R, hR⟩ := hS.compact.isBounded.subset_closedBall 0
    refine (Metric.isBounded_closedBall (x := (0 : Fin (n + 1) → ℝ)) (r := R)).subset ?_
    intro y hy
    have h1 : (splitCLE n).symm (s, y) ∈ Metric.closedBall 0 R := hR hy
    have h1' : ‖(splitCLE n).symm (s, y)‖ ≤ R := by rw [Metric.mem_closedBall, dist_zero_right] at h1; exact h1
    have hRnn : 0 ≤ R := le_trans (norm_nonneg _) h1'
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hRnn] at h1 ⊢
    intro j
    exact h1 j.succ
  have hcomp : IsCompact (slice S s) := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have hconv : Convex ℝ (slice S s) := by
    intro y₁ hy₁ y₂ hy₂ p q hp hq hpq
    change (splitCLE n).symm (s, p • y₁ + q • y₂) ∈ S
    have heq : (splitCLE n).symm (s, p • y₁ + q • y₂) =
        p • (splitCLE n).symm (s, y₁) + q • (splitCLE n).symm (s, y₂) := by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      ext
      · show s = p * s + q * s
        calc s = (p + q) * s := by rw [hpq, one_mul]
          _ = p * s + q * s := by ring
      · rfl
    rw [heq]
    exact hS.convex hy₁ hy₂ hp hq hpq
  have hint : (interior (slice S s)).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hS.nonempty_interior
    have ha_mem : a ∈ (fun x : Fin (n + 2) → ℝ => x 0) '' S :=
      hproj.symm ▸ ⟨le_rfl, (hs.1.trans hs.2).le⟩
    have hb_mem : b ∈ (fun x : Fin (n + 2) → ℝ => x 0) '' S :=
      hproj.symm ▸ ⟨(hs.1.trans hs.2).le, le_rfl⟩
    obtain ⟨xa, hxa, hxa0⟩ := ha_mem
    obtain ⟨xb, hxb, hxb0⟩ := hb_mem
    have hpt : ∃ z ∈ interior S, z 0 = s := by
      rcases lt_trichotomy s (x₀ 0) with hlt | heq | hgt
      · let t : ℝ := (s - a) / (x₀ 0 - a)
        have hden : 0 < x₀ 0 - a := by linarith [hs.1]
        have ht0 : 0 < t := div_pos (by linarith [hs.1]) hden
        have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
        refine ⟨(1 - t) • xa + t • x₀, convex_segment_mem_interior hS.convex hxa hx₀ ht0 ht1, ?_⟩
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hxa0, t]
        field_simp [hden.ne']
        ring
      · exact ⟨x₀, hx₀, heq.symm⟩
      · let t : ℝ := (b - s) / (b - x₀ 0)
        have hden : 0 < b - x₀ 0 := by linarith [hs.2]
        have ht0 : 0 < t := div_pos (by linarith [hs.2]) hden
        have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
        refine ⟨(1 - t) • xb + t • x₀, convex_segment_mem_interior hS.convex hxb hx₀ ht0 ht1, ?_⟩
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hxb0, t]
        field_simp [hden.ne']
        ring
    obtain ⟨z, hz, hz0⟩ := hpt
    refine ⟨Fin.tail z, mem_interior.mpr ⟨(fun y => (splitCLE n).symm (s, y)) ⁻¹' interior S,
      Set.preimage_mono interior_subset,
      isOpen_interior.preimage ((splitCLE n).symm.continuous.comp (continuous_const.prodMk continuous_id)), ?_⟩⟩
    change (splitCLE n).symm (s, Fin.tail z) ∈ interior S
    rw [← hz0]
    change Fin.cons (z 0) (Fin.tail z) ∈ interior S
    rwa [Fin.cons_self_tail]
  exact ⟨hcomp, hconv, hint⟩

private lemma sliceVol_continuousOn {n : ℕ}
    (hbm : ∀ (K L : Set (Fin (n + 1) → ℝ)), ConvexBody (n + 1) K → ConvexBody (n + 1) L →
      ∀ t : ℝ, 0 < t → t < 1 →
        (1 - t) * (volume K).toReal ^ (1 / ((n + 1 : ℕ) : ℝ)) +
          t * (volume L).toReal ^ (1 / ((n + 1 : ℕ) : ℝ)) ≤
        (volume ((1 - t) • K + t • L)).toReal ^ (1 / ((n + 1 : ℕ) : ℝ)))
    {S : Set (Fin (n + 2) → ℝ)} (hS : ConvexBody (n + 2) S)
    {a b : ℝ} (hproj : (fun x : Fin (n + 2) → ℝ => x 0) '' S = Set.Icc a b) :
    ContinuousOn (sliceVol S) (Set.Ioo a b) := by
  let g : ℝ → ℝ := fun s => (sliceVol S s) ^ (1 / ((n + 1 : ℕ) : ℝ))
  have hg_conc : ConcaveOn ℝ (Set.Ioo a b) g := by
    refine ⟨convex_Ioo a b, ?_⟩
    intro s₁ hs₁ s₂ hs₂ p q hp hq hpq
    rcases eq_or_lt_of_le hp with rfl | hp'
    · have hq1 : q = 1 := by linarith
      subst hq1; simp
    · rcases eq_or_lt_of_le hq with rfl | hq'
      · have hp1 : p = 1 := by linarith
        subst hp1; simp
      · have hp_eq : p = 1 - q := by linarith
        subst hp_eq
        have hcb1 := slice_convexBody hS hproj hs₁
        have hcb2 := slice_convexBody hS hproj hs₂
        have hcbm := slice_convexBody hS hproj (convex_Ioo a b hs₁ hs₂ hp hq hpq)
        have hbi := hbm (slice S s₁) (slice S s₂) hcb1 hcb2 q hq' (by linarith)
        have hsub : (1 - q) • slice S s₁ + q • slice S s₂ ⊆ slice S ((1 - q) * s₁ + q * s₂) := by
          refine (slice_comb S S q s₁ s₂).trans ?_
          intro y hy
          change (splitCLE n).symm ((1 - q) * s₁ + q * s₂, y) ∈ S
          rcases hy with ⟨_, ⟨x₁, hx₁, rfl⟩, _, ⟨x₂, hx₂, rfl⟩, hEq⟩
          rw [← hEq]
          exact hS.convex hx₁ hx₂ (by linarith) hq'.le (by ring)
        have hvol_le : (volume ((1 - q) • slice S s₁ + q • slice S s₂)).toReal ≤
            sliceVol S ((1 - q) * s₁ + q * s₂) :=
          ENNReal.toReal_mono hcbm.vol_lt_top.ne (measure_mono hsub)
        have hrpow_le := Real.rpow_le_rpow ENNReal.toReal_nonneg hvol_le (by positivity : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ))
        simpa [g, sliceVol, smul_eq_mul] using hbi.trans hrpow_le
  have hg_cont : ContinuousOn g (Set.Ioo a b) := hg_conc.continuousOn isOpen_Ioo
  have hA_eq : Set.EqOn (sliceVol S) (fun s => (g s) ^ (n + 1)) (Set.Ioo a b) := by
    intro s hs
    have hpos : 0 < sliceVol S s := (slice_convexBody hS hproj hs).vol_toReal_pos
    dsimp only [g]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le, one_div_mul_cancel (by positivity),
      Real.rpow_one]
  exact (hg_cont.pow (n + 1)).congr hA_eq

private lemma sliceVol_fubini {n : ℕ} {S : Set (Fin (n + 2) → ℝ)} (hS : ConvexBody (n + 2) S)
    {a b : ℝ} (hproj : (fun x : Fin (n + 2) → ℝ => x 0) '' S = Set.Icc a b) :
    IntervalIntegrable (sliceVol S) volume a b ∧ (volume S).toReal = ∫ s in a..b, sliceVol S s := by
  let φ : (Fin (n + 2) → ℝ) ≃ᵐ ℝ × (Fin (n + 1) → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) 0
  have hφ_symm_eq : ∀ p, φ.symm p = (splitCLE n).symm p := fun p => by
    ext i
    refine Fin.cases ?_ ?_ i
    · change Fin.insertNth (α := fun _ => ℝ) 0 p.1 p.2 0 = p.1
      exact Fin.insertNth_apply_same (α := fun _ : Fin (n + 2) => ℝ) 0 p.1 p.2
    · intro j
      change Fin.insertNth (α := fun _ => ℝ) 0 p.1 p.2 (Fin.succAbove 0 j) = p.2 j
      exact Fin.insertNth_apply_succAbove (α := fun _ : Fin (n + 2) => ℝ) 0 p.1 p.2 j
  have hab : a ≤ b := Set.nonempty_Icc.mp (hproj ▸ hS.nonempty.image _)
  have hpre_meas : MeasurableSet (φ.symm ⁻¹' S) := hS.measurableSet.preimage φ.symm.measurable
  have hslice_eq : ∀ s : ℝ, Prod.mk s ⁻¹' (φ.symm ⁻¹' S) = slice S s := fun s => by
    ext y; simp [slice, hφ_symm_eq]
  have hvol_lint : volume S = ∫⁻ s, volume (slice S s) := by
    have h1 : volume S = volume (φ.symm ⁻¹' S) := by
      have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) 0).measure_preimage_equiv
        (φ.symm ⁻¹' S)
      simpa [φ] using hmp
    rw [h1, Measure.volume_eq_prod, Measure.prod_apply hpre_meas]
    simp_rw [hslice_eq]
  have hzero_out : ∀ s ∉ Set.Icc a b, volume (slice S s) = 0 := by
    intro s hs
    have hemp : slice S s = ∅ := by
      ext y
      simp only [slice, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hy
      have hmem : s ∈ Set.Icc a b := by
        rw [← hproj]; exact ⟨(splitCLE n).symm (s, y), hy, rfl⟩
      exact hs hmem
    rw [hemp, measure_empty]
  have hmeas_l : Measurable (fun s => volume (slice S s)) := by
    have := measurable_measure_prodMk_left (ν := (volume : Measure (Fin (n + 1) → ℝ))) hpre_meas
    simpa [hslice_eq] using this
  have hmeas_A : Measurable (sliceVol S) := hmeas_l.ennreal_toReal
  have hfin_slice : ∀ s, volume (slice S s) < ⊤ := by
    intro s
    obtain ⟨R, hR⟩ := hS.compact.isBounded.subset_closedBall 0
    have hsub : slice S s ⊆ Metric.closedBall (0 : Fin (n + 1) → ℝ) R := by
      intro y hy
      have h1 : (splitCLE n).symm (s, y) ∈ Metric.closedBall 0 R := hR hy
      have h1' : ‖(splitCLE n).symm (s, y)‖ ≤ R := by rw [Metric.mem_closedBall, dist_zero_right] at h1; exact h1
      have hRnn : 0 ≤ R := le_trans (norm_nonneg _) h1'
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hRnn] at h1 ⊢
      intro j; exact h1 j.succ
    exact lt_of_le_of_lt (measure_mono hsub) (isCompact_closedBall _ _).measure_lt_top
  have hint_A : Integrable (sliceVol S) volume := by
    refine ⟨hmeas_A.aestronglyMeasurable, ?_⟩
    have hnn : 0 ≤ᵐ[volume] sliceVol S := Eventually.of_forall fun _ => ENNReal.toReal_nonneg
    rw [hasFiniteIntegral_iff_ofReal hnn]
    have heq : (fun s => ENNReal.ofReal (sliceVol S s)) = fun s => volume (slice S s) := by
      ext s; exact ENNReal.ofReal_toReal (hfin_slice s).ne
    rw [heq, ← hvol_lint]
    exact hS.vol_lt_top
  refine ⟨hint_A.intervalIntegrable, ?_⟩
  have hint_eq : ∫ s, sliceVol S s = (volume S).toReal := by
    have hnn : 0 ≤ᵐ[volume] sliceVol S := Eventually.of_forall fun _ => ENNReal.toReal_nonneg
    rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas_A.aestronglyMeasurable, hvol_lint]
    congr 1
    refine lintegral_congr fun s => ENNReal.ofReal_toReal (hfin_slice s).ne
  rw [← hint_eq, intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => ?_
  simp [sliceVol, hzero_out s hs]

private lemma sliceVol_cdf {n : ℕ}
    (hbm : ∀ (K L : Set (Fin (n + 1) → ℝ)), ConvexBody (n + 1) K → ConvexBody (n + 1) L →
      ∀ t : ℝ, 0 < t → t < 1 →
        (1 - t) * (volume K).toReal ^ (1 / ((n + 1 : ℕ) : ℝ)) +
          t * (volume L).toReal ^ (1 / ((n + 1 : ℕ) : ℝ)) ≤
        (volume ((1 - t) • K + t • L)).toReal ^ (1 / ((n + 1 : ℕ) : ℝ)))
    {S : Set (Fin (n + 2) → ℝ)} (hS : ConvexBody (n + 2) S)
    (hvol1 : (volume S).toReal = 1)
    {a b : ℝ} (hab : a < b) (hproj : (fun x : Fin (n + 2) → ℝ => x 0) '' S = Set.Icc a b) :
    ∃ τ : ℝ → ℝ,
      (∀ u ∈ Set.Icc (0 : ℝ) 1, τ u ∈ Set.Icc a b) ∧
      (∀ u ∈ Set.Ioo (0 : ℝ) 1, τ u ∈ Set.Ioo a b) ∧
      τ 0 = a ∧ τ 1 = b ∧
      StrictMonoOn τ (Set.Icc 0 1) ∧
      ContinuousOn τ (Set.Icc 0 1) ∧
      (∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt τ (sliceVol S (τ u))⁻¹ u) := by
  obtain ⟨hint, htot⟩ := sliceVol_fubini hS hproj
  rw [hvol1] at htot
  have hA_cont := sliceVol_continuousOn hbm hS hproj
  let F : ℝ → ℝ := fun t => ∫ s in a..t, sliceVol S s
  have hFa : F a = 0 := intervalIntegral.integral_same
  have hFb : F b = 1 := htot.symm
  have hF_cont : ContinuousOn F (Set.Icc a b) := by
    have := intervalIntegral.continuousOn_primitive_interval' hint Set.left_mem_uIcc
    simpa [Set.uIcc_of_le hab.le] using this
  have hF_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt F (sliceVol S t) t := by
    intro t ht
    have hint_t : IntervalIntegrable (sliceVol S) volume a t :=
      hint.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (by rw [Set.uIcc_of_le hab.le]; exact ⟨ht.1.le, ht.2.le⟩))
    have hcont_t : ContinuousAt (sliceVol S) t := hA_cont.continuousAt (Ioo_mem_nhds ht.1 ht.2)
    exact intervalIntegral.integral_hasDerivAt_right hint_t
      (hA_cont.stronglyMeasurableAtFilter isOpen_Ioo t ht) hcont_t
  have hF_smono : StrictMonoOn F (Set.Icc a b) := by
    intro s₁ hs₁ s₂ hs₂ hlt
    have hsub_int : F s₂ - F s₁ = ∫ s in s₁..s₂, sliceVol S s := by
      have h1 : IntervalIntegrable (sliceVol S) volume a s₁ :=
        hint.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rw [Set.uIcc_of_le hab.le]; exact hs₁))
      have h2 : IntervalIntegrable (sliceVol S) volume s₁ s₂ :=
        hint.mono_set (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le hab.le]; exact hs₁)
          (by rw [Set.uIcc_of_le hab.le]; exact hs₂))
      linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hpos : 0 < ∫ s in s₁..s₂, sliceVol S s := by
      let c₁ : ℝ := s₁ + (s₂ - s₁) / 4
      let c₂ : ℝ := s₂ - (s₂ - s₁) / 4
      have hc1 : s₁ < c₁ := by dsimp [c₁]; linarith
      have hc12 : c₁ < c₂ := by dsimp [c₁, c₂]; linarith
      have hc2 : c₂ < s₂ := by dsimp [c₂]; linarith
      have hsubI : Set.Icc c₁ c₂ ⊆ Set.Ioo a b := fun r hr =>
        ⟨by linarith [hs₁.1, hr.1], by linarith [hs₂.2, hr.2]⟩
      have hpos_mid : 0 < ∫ s in c₁..c₂, sliceVol S s := by
        refine intervalIntegral.integral_pos hc12 (hA_cont.mono hsubI)
          (fun r hr => (slice_convexBody hS hproj (hsubI ⟨hr.1.le, hr.2⟩)).vol_toReal_pos.le)
          ⟨c₁, ⟨le_rfl, hc12.le⟩, (slice_convexBody hS hproj (hsubI ⟨le_rfl, hc12.le⟩)).vol_toReal_pos⟩
      have hle_tot : ∫ s in c₁..c₂, sliceVol S s ≤ ∫ s in s₁..s₂, sliceVol S s := by
        have hi1 : IntervalIntegrable (sliceVol S) volume s₁ c₁ :=
          hint.mono_set (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le hab.le]; exact hs₁)
            (by rw [Set.uIcc_of_le hab.le]; exact ⟨by linarith [hs₁.1], by linarith [hs₂.2]⟩))
        have hi2 : IntervalIntegrable (sliceVol S) volume c₁ c₂ :=
          hint.mono_set (Set.uIcc_subset_uIcc
            (by rw [Set.uIcc_of_le hab.le]; exact ⟨by linarith [hs₁.1], by linarith [hs₂.2]⟩)
            (by rw [Set.uIcc_of_le hab.le]; exact ⟨by linarith [hs₁.1], by linarith [hs₂.2]⟩))
        have hi3 : IntervalIntegrable (sliceVol S) volume c₂ s₂ :=
          hint.mono_set (Set.uIcc_subset_uIcc
            (by rw [Set.uIcc_of_le hab.le]; exact ⟨by linarith [hs₁.1], by linarith [hs₂.2]⟩)
            (by rw [Set.uIcc_of_le hab.le]; exact hs₂))
        have hn1 : 0 ≤ ∫ s in s₁..c₁, sliceVol S s :=
          intervalIntegral.integral_nonneg hc1.le fun _ _ => ENNReal.toReal_nonneg
        have hn3 : 0 ≤ ∫ s in c₂..s₂, sliceVol S s :=
          intervalIntegral.integral_nonneg hc2.le fun _ _ => ENNReal.toReal_nonneg
        have hadj1 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
        have hadj2 := intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3
        linarith
      exact lt_of_lt_of_le hpos_mid hle_tot
    linarith
  have hsurj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∃ s ∈ Set.Icc a b, F s = u := by
    intro u hu
    have hmem : u ∈ Set.Icc (F a) (F b) := by rwa [hFa, hFb]
    exact intermediate_value_Icc hab.le hF_cont hmem
  let τ : ℝ → ℝ := fun u =>
    if h : u ∈ Set.Icc (0 : ℝ) 1 then Classical.choose (hsurj u h) else a
  have hτ_mem : ∀ u ∈ Set.Icc (0 : ℝ) 1, τ u ∈ Set.Icc a b := fun u hu => by
    simp only [τ, dif_pos hu]
    exact (Classical.choose_spec (hsurj u hu)).1
  have hFτ : ∀ u ∈ Set.Icc (0 : ℝ) 1, F (τ u) = u := fun u hu => by
    simp only [τ, dif_pos hu]
    exact (Classical.choose_spec (hsurj u hu)).2
  have hτF : ∀ s ∈ Set.Icc a b, τ (F s) = s := fun s hs => by
    have hFs : F s ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · rw [← hFa]
        exact hF_smono.monotoneOn ⟨le_rfl, hab.le⟩ hs hs.1
      · rw [← hFb]
        exact hF_smono.monotoneOn hs ⟨hab.le, le_rfl⟩ hs.2
    exact hF_smono.injOn (hτ_mem _ hFs) hs (hFτ _ hFs)
  have hτ0 : τ 0 = a := by rw [← hFa, hτF a ⟨le_rfl, hab.le⟩]
  have hτ1 : τ 1 = b := by rw [← hFb, hτF b ⟨hab.le, le_rfl⟩]
  have hτ_smono : StrictMonoOn τ (Set.Icc 0 1) := by
    intro u₁ hu₁ u₂ hu₂ hlt
    by_contra hge
    push Not at hge
    have := hF_smono.monotoneOn (hτ_mem u₂ hu₂) (hτ_mem u₁ hu₁) hge
    rw [hFτ u₁ hu₁, hFτ u₂ hu₂] at this
    linarith
  have hτ_Ioo : ∀ u ∈ Set.Ioo (0 : ℝ) 1, τ u ∈ Set.Ioo a b := by
    intro u hu
    have h1 := hτ_smono ⟨le_rfl, by norm_num⟩ ⟨hu.1.le, hu.2.le⟩ hu.1
    have h2 := hτ_smono ⟨hu.1.le, hu.2.le⟩ ⟨by norm_num, le_rfl⟩ hu.2
    rw [hτ0] at h1; rw [hτ1] at h2
    exact ⟨h1, h2⟩
  have hτ_cont : ContinuousOn τ (Set.Icc 0 1) := by
    intro u hu
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    by_cases h0 : u = 0
    · subst h0
      let s₂ := min b (a + ε / 2)
      have hs₂_gt : a < s₂ := lt_min hab (by linarith)
      have hs₂_le : s₂ ≤ b := min_le_left _ _
      have hFs₂ : 0 < F s₂ := by
        rw [← hFa]; exact hF_smono ⟨le_rfl, hab.le⟩ ⟨hs₂_gt.le, hs₂_le⟩ hs₂_gt
      refine ⟨F s₂, hFs₂, fun v hv hdist => ?_⟩
      have hv_lt : v < F s₂ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hv.1] at hdist
        exact hdist
      have hτv_le : τ v ≤ s₂ := by
        have hFs₂_mem : F s₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨hFs₂.le, by
          rw [← hFb]; exact hF_smono.monotoneOn ⟨hs₂_gt.le, hs₂_le⟩ ⟨hab.le, le_rfl⟩ hs₂_le⟩
        have := hτ_smono.monotoneOn hv hFs₂_mem hv_lt.le
        rwa [hτF s₂ ⟨hs₂_gt.le, hs₂_le⟩] at this
      have hτv_ge : a ≤ τ v := (hτ_mem v hv).1
      rw [hτ0, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hτv_ge)]
      have : s₂ ≤ a + ε / 2 := min_le_right _ _
      linarith
    · by_cases h1 : u = 1
      · subst h1
        let s₁ := max a (b - ε / 2)
        have hs₁_lt : s₁ < b := max_lt hab (by linarith)
        have hs₁_ge : a ≤ s₁ := le_max_left _ _
        have hFs₁ : F s₁ < 1 := by
          rw [← hFb]; exact hF_smono ⟨hs₁_ge, hs₁_lt.le⟩ ⟨hab.le, le_rfl⟩ hs₁_lt
        refine ⟨1 - F s₁, by linarith, fun v hv hdist => ?_⟩
        have hv_gt : F s₁ < v := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hv.2)] at hdist
          linarith
        have hτv_ge : s₁ ≤ τ v := by
          have hFs₁_mem : F s₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨by
            rw [← hFa]; exact hF_smono.monotoneOn ⟨le_rfl, hab.le⟩ ⟨hs₁_ge, hs₁_lt.le⟩ hs₁_ge,
            hFs₁.le⟩
          have := hτ_smono.monotoneOn hFs₁_mem hv hv_gt.le
          rwa [hτF s₁ ⟨hs₁_ge, hs₁_lt.le⟩] at this
        have hτv_le : τ v ≤ b := (hτ_mem v hv).2
        rw [hτ1, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hτv_le)]
        have : b - ε / 2 ≤ s₁ := le_max_right _ _
        linarith
      · have huIoo : u ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_ne hu.1 (Ne.symm h0), lt_of_le_of_ne hu.2 h1⟩
        have hτu := hτ_Ioo u huIoo
        let s₁ := max a (τ u - ε / 2)
        let s₂ := min b (τ u + ε / 2)
        have hs₁_lt : s₁ < τ u := max_lt hτu.1 (by linarith)
        have hs₂_gt : τ u < s₂ := lt_min hτu.2 (by linarith)
        have hs₁_mem : s₁ ∈ Set.Icc a b := ⟨le_max_left _ _, (hs₁_lt.trans hτu.2).le⟩
        have hs₂_mem : s₂ ∈ Set.Icc a b := ⟨(hτu.1.trans hs₂_gt).le, min_le_left _ _⟩
        have hF1 : F s₁ < u := by
          rw [← hFτ u hu]; exact hF_smono hs₁_mem (hτ_mem u hu) hs₁_lt
        have hF2 : u < F s₂ := by
          rw [← hFτ u hu]; exact hF_smono (hτ_mem u hu) hs₂_mem hs₂_gt
        refine ⟨min (u - F s₁) (F s₂ - u), lt_min (by linarith) (by linarith), fun v hv hdist => ?_⟩
        rw [Real.dist_eq, abs_lt] at hdist
        have hv1 : F s₁ < v := by linarith [min_le_left (u - F s₁) (F s₂ - u)]
        have hv2 : v < F s₂ := by linarith [min_le_right (u - F s₁) (F s₂ - u)]
        have hFs₁_mem : F s₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨by
          rw [← hFa]; exact hF_smono.monotoneOn ⟨le_rfl, hab.le⟩ hs₁_mem hs₁_mem.1,
          (hF1.trans huIoo.2).le⟩
        have hFs₂_mem : F s₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨(huIoo.1.trans hF2).le, by
          rw [← hFb]; exact hF_smono.monotoneOn hs₂_mem ⟨hab.le, le_rfl⟩ hs₂_mem.2⟩
        have hτv1 : s₁ ≤ τ v := by
          have := hτ_smono.monotoneOn hFs₁_mem hv hv1.le
          rwa [hτF s₁ hs₁_mem] at this
        have hτv2 : τ v ≤ s₂ := by
          have := hτ_smono.monotoneOn hv hFs₂_mem hv2.le
          rwa [hτF s₂ hs₂_mem] at this
        rw [Real.dist_eq, abs_lt]
        have : τ u - ε / 2 ≤ s₁ := le_max_right _ _
        have : s₂ ≤ τ u + ε / 2 := min_le_right _ _
        constructor <;> linarith
  have hτ_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt τ (sliceVol S (τ u))⁻¹ u := by
    intro u hu
    have hcont_at : ContinuousAt τ u :=
      hτ_cont.continuousAt (Icc_mem_nhds hu.1 hu.2)
    have hf' := hF_deriv (τ u) (hτ_Ioo u hu)
    have hne : sliceVol S (τ u) ≠ 0 := (slice_convexBody hS hproj (hτ_Ioo u hu)).vol_toReal_pos.ne'
    have hleft : ∀ᶠ v in 𝓝 u, F (τ v) = v :=
      Filter.eventually_of_mem (Icc_mem_nhds hu.1 hu.2) fun v hv => hFτ v hv
    exact HasDerivAt.of_local_left_inverse hcont_at hf' hne hleft
  exact ⟨τ, hτ_mem, hτ_Ioo, hτ0, hτ1, hτ_smono, hτ_cont, hτ_deriv⟩

private theorem brunn_minkowski_ineq : ∀ (n : ℕ) (K L : Set (Fin (n + 1) → ℝ)),
    ConvexBody (n + 1) K → ConvexBody (n + 1) L →
    ∀ t : ℝ, 0 < t → t < 1 →
      (1 - t) * (volume K).toReal ^ (1 / ((n + 1 : ℕ) : ℝ)) +
        t * (volume L).toReal ^ (1 / ((n + 1 : ℕ) : ℝ)) ≤
      (volume ((1 - t) • K + t • L)).toReal ^ (1 / ((n + 1 : ℕ) : ℝ)) := by
  intro n
  induction n with
  | zero => exact brunn_minkowski_base
  | succ n ih =>
    intro K L hK hL t ht0 ht1
    have hunit : ∀ (K' L' : Set (Fin (n + 2) → ℝ)),
        ConvexBody (n + 2) K' → ConvexBody (n + 2) L' →
        (volume K').toReal = 1 → (volume L').toReal = 1 →
        ∀ s : ℝ, 0 < s → s < 1 →
        1 ≤ (volume ((1 - s) • K' + s • L')).toReal := by
      intro K' L' hK' hL' hVK hVL s hs0 hs1
      obtain ⟨a₁, b₁, hab₁, hproj₁⟩ := proj0_eq_Icc hK'
      obtain ⟨a₂, b₂, hab₂, hproj₂⟩ := proj0_eq_Icc hL'
      obtain ⟨τ₁, _, hτ₁_Ioo, _, _, hτ₁_sm, hτ₁_cont, hτ₁_der⟩ :=
        sliceVol_cdf ih hK' hVK hab₁ hproj₁
      obtain ⟨τ₂, _, hτ₂_Ioo, _, _, hτ₂_sm, hτ₂_cont, hτ₂_der⟩ :=
        sliceVol_cdf ih hL' hVL hab₂ hproj₂
      let M' := (1 - s) • K' + s • L'
      have hM' : ConvexBody (n + 2) M' := hK'.minkowski_comb hL' (by linarith) hs0
      obtain ⟨aM, bM, habM, hprojM⟩ := proj0_eq_Icc hM'
      obtain ⟨hintM, hvolM⟩ := sliceVol_fubini hM' hprojM
      let τ : ℝ → ℝ := fun u => (1 - s) * τ₁ u + s * τ₂ u
      let τ' : ℝ → ℝ := fun u => (1 - s) * (sliceVol K' (τ₁ u))⁻¹ + s * (sliceVol L' (τ₂ u))⁻¹
      have hτ_in_M : ∀ u ∈ Set.Ioo (0 : ℝ) 1, τ u ∈ Set.Ioo aM bM := by
        intro u hu
        have h1 := hτ₁_Ioo u hu
        have h2 := hτ₂_Ioo u hu
        obtain ⟨xa1, hxa1, hxa10⟩ : a₁ ∈ (fun x : Fin (n + 2) → ℝ => x 0) '' K' := by rw [hproj₁]; exact ⟨le_rfl, hab₁.le⟩
        obtain ⟨xb1, hxb1, hxb10⟩ : b₁ ∈ (fun x : Fin (n + 2) → ℝ => x 0) '' K' := by rw [hproj₁]; exact ⟨hab₁.le, le_rfl⟩
        obtain ⟨xa2, hxa2, hxa20⟩ : a₂ ∈ (fun x : Fin (n + 2) → ℝ => x 0) '' L' := by rw [hproj₂]; exact ⟨le_rfl, hab₂.le⟩
        obtain ⟨xb2, hxb2, hxb20⟩ : b₂ ∈ (fun x : Fin (n + 2) → ℝ => x 0) '' L' := by rw [hproj₂]; exact ⟨hab₂.le, le_rfl⟩
        have haM_le : aM ≤ (1 - s) * a₁ + s * a₂ := by
          have hmem : (1 - s) * a₁ + s * a₂ ∈ Set.Icc aM bM := hprojM ▸
            ⟨(1 - s) • xa1 + s • xa2, Set.add_mem_add ⟨xa1, hxa1, rfl⟩ ⟨xa2, hxa2, rfl⟩,
              by simp [hxa10, hxa20]⟩
          exact hmem.1
        have hbM_ge : (1 - s) * b₁ + s * b₂ ≤ bM := by
          have hmem : (1 - s) * b₁ + s * b₂ ∈ Set.Icc aM bM := hprojM ▸
            ⟨(1 - s) • xb1 + s • xb2, Set.add_mem_add ⟨xb1, hxb1, rfl⟩ ⟨xb2, hxb2, rfl⟩,
              by simp [hxb10, hxb20]⟩
          exact hmem.2
        exact ⟨by dsimp [τ]; nlinarith [h1.1, h2.1], by dsimp [τ]; nlinarith [h1.2, h2.2]⟩
      have hge1 : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 1 ≤ sliceVol M' (τ u) * τ' u := by
        intro u hu
        have hcb1 := slice_convexBody hK' hproj₁ (hτ₁_Ioo u hu)
        have hcb2 := slice_convexBody hL' hproj₂ (hτ₂_Ioo u hu)
        have hcbM := slice_convexBody hM' hprojM (hτ_in_M u hu)
        have hbm := ih (slice K' (τ₁ u)) (slice L' (τ₂ u)) hcb1 hcb2 s hs0 hs1
        have hsub := slice_comb K' L' s (τ₁ u) (τ₂ u)
        have hvol_le : (volume ((1 - s) • slice K' (τ₁ u) + s • slice L' (τ₂ u))).toReal ≤
            sliceVol M' (τ u) := ENNReal.toReal_mono hcbM.vol_lt_top.ne (measure_mono hsub)
        have hpow : ((1 - s) * (sliceVol K' (τ₁ u)) ^ (1 / ((n + 1 : ℕ) : ℝ)) +
            s * (sliceVol L' (τ₂ u)) ^ (1 / ((n + 1 : ℕ) : ℝ))) ^ (n + 1) ≤ sliceVol M' (τ u) := by
          have h1 := Real.rpow_le_rpow ENNReal.toReal_nonneg hvol_le (by positivity : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ))
          have h3 := pow_le_pow_left₀ (by positivity) (hbm.trans h1) (n + 1)
          have h4 : (sliceVol M' (τ u) ^ (1 / ((n + 1 : ℕ) : ℝ))) ^ (n + 1) = sliceVol M' (τ u) := by
            have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
            rw [← Real.rpow_natCast, ← Real.rpow_mul (show 0 ≤ sliceVol M' (τ u) from ENNReal.toReal_nonneg),
              one_div_mul_cancel hne, Real.rpow_one]
          rwa [h4] at h3
        have hprod := bm_product_ineq (Nat.succ_pos n) hs0 hs1 hcb1.vol_toReal_pos hcb2.vol_toReal_pos
        have hτ'_pos : 0 ≤ τ' u := by
          dsimp only [τ']
          have := hcb1.vol_toReal_pos; have := hcb2.vol_toReal_pos; positivity
        exact hprod.trans (mul_le_mul_of_nonneg_right hpow hτ'_pos)
      have hle_eps : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → 1 - 2 * ε ≤ (volume M').toReal := by
        intro ε hε0 hε1
        have hle : ε ≤ 1 - ε := by linarith
        have hIcc_sub : Set.Icc ε (1 - ε) ⊆ Set.Ioo (0 : ℝ) 1 := fun u hu =>
          ⟨by linarith [hu.1], by linarith [hu.2]⟩
        have hτ_cont_eps : ContinuousOn τ (Set.uIcc ε (1 - ε)) := by
          rw [Set.uIcc_of_le hle]
          exact ((hτ₁_cont.mono fun u hu => ⟨(hIcc_sub hu).1.le, (hIcc_sub hu).2.le⟩).const_mul (1 - s)).add
            ((hτ₂_cont.mono fun u hu => ⟨(hIcc_sub hu).1.le, (hIcc_sub hu).2.le⟩).const_mul s)
        have hτ_der_eps : ∀ u ∈ Set.Ioo (min ε (1 - ε)) (max ε (1 - ε)), HasDerivAt τ (τ' u) u := by
          intro u hu
          rw [min_eq_left hle, max_eq_right hle] at hu
          exact ((hτ₁_der u (hIcc_sub ⟨hu.1.le, hu.2.le⟩)).const_mul (1 - s)).add
            ((hτ₂_der u (hIcc_sub ⟨hu.1.le, hu.2.le⟩)).const_mul s)
        have hτ'_nn : ∀ u ∈ Set.Ioo (min ε (1 - ε)) (max ε (1 - ε)), 0 ≤ τ' u := by
          intro u hu
          rw [min_eq_left hle, max_eq_right hle] at hu
          have hu' := hIcc_sub ⟨hu.1.le, hu.2.le⟩
          have h1 := (slice_convexBody hK' hproj₁ (hτ₁_Ioo u hu')).vol_toReal_pos
          have h2 := (slice_convexBody hL' hproj₂ (hτ₂_Ioo u hu')).vol_toReal_pos
          dsimp only [τ']; positivity
        have hcov := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := sliceVol M')
          hτ_cont_eps hτ_der_eps hτ'_nn
        have hcomp_cont : ContinuousOn (fun u => sliceVol M' (τ u) * τ' u) (Set.Icc ε (1 - ε)) := by
          have hA_comp : ContinuousOn (fun u => sliceVol M' (τ u)) (Set.Icc ε (1 - ε)) :=
            (sliceVol_continuousOn ih hM' hprojM).comp
              (by rwa [Set.uIcc_of_le hle] at hτ_cont_eps) (fun u hu => hτ_in_M u (hIcc_sub hu))
          have hA1_comp : ContinuousOn (fun u => (sliceVol K' (τ₁ u))⁻¹) (Set.Icc ε (1 - ε)) :=
            ((sliceVol_continuousOn ih hK' hproj₁).comp
              (hτ₁_cont.mono fun u hu => ⟨(hIcc_sub hu).1.le, (hIcc_sub hu).2.le⟩)
              (fun u hu => hτ₁_Ioo u (hIcc_sub hu))).inv₀
              (fun u hu => (slice_convexBody hK' hproj₁ (hτ₁_Ioo u (hIcc_sub hu))).vol_toReal_pos.ne')
          have hA2_comp : ContinuousOn (fun u => (sliceVol L' (τ₂ u))⁻¹) (Set.Icc ε (1 - ε)) :=
            ((sliceVol_continuousOn ih hL' hproj₂).comp
              (hτ₂_cont.mono fun u hu => ⟨(hIcc_sub hu).1.le, (hIcc_sub hu).2.le⟩)
              (fun u hu => hτ₂_Ioo u (hIcc_sub hu))).inv₀
              (fun u hu => (slice_convexBody hL' hproj₂ (hτ₂_Ioo u (hIcc_sub hu))).vol_toReal_pos.ne')
          exact hA_comp.mul ((hA1_comp.const_mul (1 - s)).add (hA2_comp.const_mul s))
        have hint_lhs : IntervalIntegrable (fun u => sliceVol M' (τ u) * τ' u) volume ε (1 - ε) :=
          hcomp_cont.intervalIntegrable_of_Icc hle
        have h1 : 1 - 2 * ε ≤ ∫ u in ε..(1 - ε), sliceVol M' (τ u) * τ' u := by
          have hconst : ∫ _ in ε..(1 - ε), (1 : ℝ) = 1 - 2 * ε := by simp; ring
          rw [← hconst]
          exact intervalIntegral.integral_mono_on hle intervalIntegrable_const hint_lhs
            fun u hu => hge1 u (hIcc_sub hu)
        have hτe_in := hτ_in_M ε ⟨hε0, by linarith⟩
        have hτ1e_in := hτ_in_M (1 - ε) ⟨by linarith, by linarith⟩
        have h2 : ∫ r in τ ε..τ (1 - ε), sliceVol M' r ≤ ∫ r in aM..bM, sliceVol M' r := by
          have hi1 : IntervalIntegrable (sliceVol M') volume aM (τ ε) :=
            hintM.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
              (by rw [Set.uIcc_of_le habM.le]; exact ⟨hτe_in.1.le, hτe_in.2.le⟩))
          have hi2 : IntervalIntegrable (sliceVol M') volume (τ ε) (τ (1 - ε)) :=
            hintM.mono_set (Set.uIcc_subset_uIcc
              (by rw [Set.uIcc_of_le habM.le]; exact ⟨hτe_in.1.le, hτe_in.2.le⟩)
              (by rw [Set.uIcc_of_le habM.le]; exact ⟨hτ1e_in.1.le, hτ1e_in.2.le⟩))
          have hi3 : IntervalIntegrable (sliceVol M') volume (τ (1 - ε)) bM :=
            hintM.mono_set (Set.uIcc_subset_uIcc
              (by rw [Set.uIcc_of_le habM.le]; exact ⟨hτ1e_in.1.le, hτ1e_in.2.le⟩)
              Set.right_mem_uIcc)
          have hn1 : 0 ≤ ∫ r in aM..τ ε, sliceVol M' r :=
            intervalIntegral.integral_nonneg hτe_in.1.le fun _ _ => ENNReal.toReal_nonneg
          have hn3 : 0 ≤ ∫ r in τ (1 - ε)..bM, sliceVol M' r :=
            intervalIntegral.integral_nonneg hτ1e_in.2.le fun _ _ => ENNReal.toReal_nonneg
          have hadj1 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
          have hadj2 := intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3
          linarith
        rw [hvolM]
        exact h1.trans (hcov.le.trans h2)
      by_contra hlt
      push Not at hlt
      let ε : ℝ := min ((1 - (volume M').toReal) / 4) (1 / 4)
      have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
      have hε1 : ε < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      have hbad := hle_eps ε hε0 hε1
      have hεle : ε ≤ (1 - (volume M').toReal) / 4 := min_le_left _ _
      linarith
    let dR : ℝ := ((n + 2 : ℕ) : ℝ)
    have hdR : 0 < dR := by positivity
    let α : ℝ := (volume K).toReal ^ (1 / dR)
    let β : ℝ := (volume L).toReal ^ (1 / dR)
    have hα : 0 < α := Real.rpow_pos_of_pos hK.vol_toReal_pos _
    have hβ : 0 < β := Real.rpow_pos_of_pos hL.vol_toReal_pos _
    let K' := α⁻¹ • K
    let L' := β⁻¹ • L
    have hK' : ConvexBody (n + 2) K' := hK.scale (inv_pos.mpr hα)
    have hL' : ConvexBody (n + 2) L' := hL.scale (inv_pos.mpr hβ)
    have hVK' : (volume K').toReal = 1 := by
      rw [volume_scale_toReal K (inv_nonneg.mpr hα.le), inv_pow]
      have hαd : α ^ (n + 2) = (volume K).toReal := by
        dsimp only [α, dR]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hK.vol_toReal_pos.le,
          one_div_mul_cancel hdR.ne', Real.rpow_one]
      rw [hαd, inv_mul_cancel₀ hK.vol_toReal_pos.ne']
    have hVL' : (volume L').toReal = 1 := by
      rw [volume_scale_toReal L (inv_nonneg.mpr hβ.le), inv_pow]
      have hβd : β ^ (n + 2) = (volume L).toReal := by
        dsimp only [β, dR]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL.vol_toReal_pos.le,
          one_div_mul_cancel hdR.ne', Real.rpow_one]
      rw [hβd, inv_mul_cancel₀ hL.vol_toReal_pos.ne']
    let S : ℝ := (1 - t) * α + t * β
    have hS : 0 < S := by positivity
    let s : ℝ := t * β / S
    have hs0 : 0 < s := div_pos (mul_pos ht0 hβ) hS
    have hs1 : s < 1 := (div_lt_one hS).mpr (by dsimp [S]; nlinarith)
    have h1ms : 1 - s = (1 - t) * α / S := by
      have hS' : (1 - t) * α + t * β ≠ 0 := hS.ne'
      dsimp only [s, S]; field_simp [hS']; ring
    have hcomb : (1 - s) • K' + s • L' = S⁻¹ • ((1 - t) • K + t • L) := by
      dsimp only [K', L']
      rw [smul_smul, smul_smul, h1ms,
        show s * β⁻¹ = S⁻¹ * t by dsimp [s]; field_simp [hS.ne', hβ.ne'],
        show (1 - t) * α / S * α⁻¹ = S⁻¹ * (1 - t) by field_simp [hS.ne', hα.ne']]
      ext x
      simp only [Set.mem_add, Set.mem_smul_set]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨(1 - t) • a + t • b, ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩,
          by rw [smul_add, smul_smul, smul_smul]⟩
      · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩
        exact ⟨(S⁻¹ * (1 - t)) • a, ⟨a, ha, rfl⟩, (S⁻¹ * t) • b, ⟨b, hb, rfl⟩,
          by rw [smul_add, smul_smul, smul_smul]⟩
    have hge := hunit K' L' hK' hL' hVK' hVL' s hs0 hs1
    rw [hcomb, volume_scale_toReal _ (inv_nonneg.mpr hS.le), inv_pow] at hge
    have hSd : S ^ (n + 2) ≤ (volume ((1 - t) • K + t • L)).toReal := by
      have := mul_le_mul_of_nonneg_left hge (pow_nonneg hS.le (n + 2))
      rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ (pow_pos hS (n + 2)).ne', one_mul] at this
    have hr := Real.rpow_le_rpow (pow_nonneg hS.le (n + 2)) hSd (by positivity : (0 : ℝ) ≤ 1 / dR)
    have hSpow : (S ^ (n + 2)) ^ (1 / dR) = S := by
      dsimp only [dR]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hS.le, mul_one_div_cancel hdR.ne', Real.rpow_one]
    rw [hSpow] at hr
    exact hr

/- Part 4: One-coordinate support symmetry from centroid 0 + Hahn-Banach finish -/

private lemma first_coord_integral_eq_slice_integral {n : ℕ}
    {S : Set (Fin (n + 2) → ℝ)} (hS : ConvexBody (n + 2) S)
    {a b : ℝ} (hproj : (fun x : Fin (n + 2) → ℝ => x 0) '' S = Set.Icc a b) :
    ∫ x in S, x 0 = ∫ s in a..b, s * sliceVol S s := by
  let φ : (Fin (n + 2) → ℝ) ≃ᵐ ℝ × (Fin (n + 1) → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) 0
  have hφ_symm_eq : ∀ p, φ.symm p = (splitCLE n).symm p := fun p => by
    ext i
    refine Fin.cases ?_ ?_ i
    · change Fin.insertNth (α := fun _ => ℝ) 0 p.1 p.2 0 = p.1
      exact Fin.insertNth_apply_same (α := fun _ : Fin (n + 2) => ℝ) 0 p.1 p.2
    · intro j
      change Fin.insertNth (α := fun _ => ℝ) 0 p.1 p.2 (Fin.succAbove 0 j) = p.2 j
      exact Fin.insertNth_apply_succAbove (α := fun _ : Fin (n + 2) => ℝ) 0 p.1 p.2 j
  have hab : a ≤ b := Set.nonempty_Icc.mp (hproj ▸ hS.nonempty.image _)
  have h1 : ∫ x in S, x 0 = ∫ x, S.indicator (fun x => x 0) x :=
    (MeasureTheory.integral_indicator hS.measurableSet).symm
  have hmp : MeasurePreserving φ.symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) 0).symm
  have h2 : ∫ x, S.indicator (fun x => x 0) x =
      ∫ p : ℝ × (Fin (n + 1) → ℝ), (φ.symm ⁻¹' S).indicator (fun q => q.1) p := by
    rw [← hmp.integral_comp' (g := S.indicator (fun x => x 0))]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    by_cases hp : φ.symm p ∈ S
    · have h0 : (φ.symm p) 0 = p.1 := by rw [hφ_symm_eq]; rfl
      simp [Set.indicator_of_mem hp, Set.indicator_of_mem (show p ∈ φ.symm ⁻¹' S from hp), h0]
    · simp [Set.indicator_of_notMem hp, Set.indicator_of_notMem (show p ∉ φ.symm ⁻¹' S from hp)]
  have hint_prod : Integrable (fun p : ℝ × (Fin (n + 1) → ℝ) =>
      (φ.symm ⁻¹' S).indicator (fun q => q.1) p) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    have hcont : ContinuousOn (fun x : Fin (n + 2) → ℝ => x 0) S :=
      (continuous_apply 0).continuousOn
    have hint_S : IntegrableOn (fun x : Fin (n + 2) → ℝ => x 0) S volume :=
      hcont.integrableOn_compact hS.compact
    have hint_ind : Integrable (S.indicator (fun x : Fin (n + 2) → ℝ => x 0)) volume :=
      (integrable_indicator_iff hS.measurableSet).mpr hint_S
    have hcomp := (hmp.integrable_comp_emb φ.symm.measurableEmbedding).mpr hint_ind
    refine hcomp.congr (Eventually.of_forall fun p => ?_)
    by_cases hp : φ.symm p ∈ S
    · have h0 : (φ.symm p) 0 = p.1 := by rw [hφ_symm_eq]; rfl
      simp [Set.indicator_of_mem hp, Set.indicator_of_mem (show p ∈ φ.symm ⁻¹' S from hp), h0]
    · simp [Set.indicator_of_notMem hp, Set.indicator_of_notMem (show p ∉ φ.symm ⁻¹' S from hp)]
  have h3 : ∫ p : ℝ × (Fin (n + 1) → ℝ), (φ.symm ⁻¹' S).indicator (fun q => q.1) p =
      ∫ s : ℝ, s * sliceVol S s := by
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ hint_prod]
    congr 1
    ext s
    have hind : (fun y : Fin (n + 1) → ℝ => (φ.symm ⁻¹' S).indicator (fun q => q.1) (s, y)) =
        (slice S s).indicator (fun _ => s) := by
      ext y
      by_cases hy : y ∈ slice S s
      · have hmem : (s, y) ∈ φ.symm ⁻¹' S := by simpa [slice, hφ_symm_eq] using hy
        simp [Set.indicator_of_mem hy, Set.indicator_of_mem hmem]
      · have hmem : (s, y) ∉ φ.symm ⁻¹' S := by simpa [slice, hφ_symm_eq] using hy
        simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem hmem]
    have hmeas_sl : MeasurableSet (slice S s) :=
      (hS.isClosed.preimage ((splitCLE n).symm.continuous.comp (continuous_const.prodMk continuous_id))).measurableSet
    rw [hind, integral_indicator_const _ hmeas_sl]
    simp [sliceVol, Measure.real, smul_eq_mul, mul_comm]
  rw [h1, h2, h3, intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => ?_
  have hemp : slice S s = ∅ := by
    ext y
    simp only [slice, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro hy
    have hmem : s ∈ Set.Icc a b := by
      rw [← hproj]; exact ⟨(splitCLE n).symm (s, y), hy, rfl⟩
    exact hs hmem
  simp [sliceVol, hemp]

private lemma first_coord_symm_of_bm_eq {n : ℕ}
    {K : Set (Fin (n + 2) → ℝ)} (hK : ConvexBody (n + 2) K)
    (hvol_le : (volume ((1 / 2 : ℝ) • K + (1 / 2 : ℝ) • (-K))).toReal ≤ (volume K).toReal)
    (hmean : ∫ x in K, x 0 = 0) :
    ∀ x ∈ K, ∃ y ∈ K, x 0 ≤ -y 0 := by
  let dR : ℝ := ((n + 2 : ℕ) : ℝ)
  have hdR : 0 < dR := by positivity
  let r : ℝ := (volume K).toReal ^ (1 / dR)
  have hr : 0 < r := Real.rpow_pos_of_pos hK.vol_toReal_pos _
  have hrd : r ^ (n + 2) = (volume K).toReal := by
    dsimp only [r, dR]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hK.vol_toReal_pos.le,
      one_div_mul_cancel hdR.ne', Real.rpow_one]
  let K' := r⁻¹ • K
  let L' := -K'
  have hK' : ConvexBody (n + 2) K' := hK.scale (inv_pos.mpr hr)
  have hL' : ConvexBody (n + 2) L' := hK'.neg
  have hVK' : (volume K').toReal = 1 := by
    rw [volume_scale_toReal K (inv_nonneg.mpr hr.le), inv_pow, hrd,
      inv_mul_cancel₀ hK.vol_toReal_pos.ne']
  have hVL' : (volume L').toReal = 1 := by
    dsimp only [L']; rw [volume_neg, hVK']
  let M' := (1 / 2 : ℝ) • K' + (1 / 2 : ℝ) • L'
  have hM' : ConvexBody (n + 2) M' := hK'.minkowski_comb hL' (by norm_num) (by norm_num)
  have hM'_eq : M' = r⁻¹ • ((1 / 2 : ℝ) • K + (1 / 2 : ℝ) • (-K)) := by
    dsimp only [M', K', L']
    ext x
    simp only [Set.mem_add, Set.mem_smul_set, Set.mem_neg]
    constructor
    · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      obtain ⟨b, hb, hby⟩ := hy
      have hy' : y = r⁻¹ • (-b) := by
        rw [smul_neg, hby, neg_neg]
      rw [hy']
      refine ⟨(1 / 2 : ℝ) • a + (1 / 2 : ℝ) • (-b),
        ⟨_, ⟨a, ha, rfl⟩, _, ⟨-b, by simpa using hb, rfl⟩, rfl⟩, ?_⟩
      rw [smul_add, smul_comm r⁻¹ (1 / 2 : ℝ), smul_comm r⁻¹ (1 / 2 : ℝ)]
    · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩
      refine ⟨(1 / 2 : ℝ) • (r⁻¹ • a), ⟨r⁻¹ • a, ⟨a, ha, rfl⟩, rfl⟩,
        (1 / 2 : ℝ) • (r⁻¹ • b), ⟨r⁻¹ • b, ⟨-b, by simpa using hb, by rw [smul_neg]⟩, rfl⟩, ?_⟩
      rw [smul_add, smul_comm (1 / 2 : ℝ) r⁻¹, smul_comm (1 / 2 : ℝ) r⁻¹]
  have hVM'_le : (volume M').toReal ≤ 1 := by
    rw [hM'_eq, volume_scale_toReal _ (inv_nonneg.mpr hr.le), inv_pow, hrd]
    have := mul_le_mul_of_nonneg_left hvol_le (inv_nonneg.mpr hK.vol_toReal_pos.le)
    rwa [inv_mul_cancel₀ hK.vol_toReal_pos.ne'] at this
  have ih := brunn_minkowski_ineq n
  obtain ⟨a₁, b₁, hab₁, hproj₁⟩ := proj0_eq_Icc hK'
  have hproj₂ : (fun x : Fin (n + 2) → ℝ => x 0) '' L' = Set.Icc (-b₁) (-a₁) := by
    ext s
    simp only [L', mem_image, Set.mem_neg, mem_Icc]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hmem : (-x) 0 ∈ Set.Icc a₁ b₁ := by rw [← hproj₁]; exact ⟨-x, hx, rfl⟩
      simp only [Pi.neg_apply, mem_Icc] at hmem
      exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
    · rintro ⟨hs1, hs2⟩
      have hmem : -s ∈ Set.Icc a₁ b₁ := ⟨by linarith, by linarith⟩
      rw [← hproj₁] at hmem
      obtain ⟨y, hy, hy0⟩ := hmem
      refine ⟨-y, by simpa using hy, by simp [hy0]⟩
  have hab₂ : -b₁ < -a₁ := by linarith
  obtain ⟨τ₁, _, hτ₁_Ioo, hτ₁0, hτ₁1, _, hτ₁_cont, hτ₁_der⟩ :=
    sliceVol_cdf ih hK' hVK' hab₁ hproj₁
  obtain ⟨τ₂, _, hτ₂_Ioo, hτ₂0, hτ₂1, _, hτ₂_cont, hτ₂_der⟩ :=
    sliceVol_cdf ih hL' hVL' hab₂ hproj₂
  obtain ⟨aM, bM, habM, hprojM⟩ := proj0_eq_Icc hM'
  obtain ⟨hintM, hvolM⟩ := sliceVol_fubini hM' hprojM
  let τ : ℝ → ℝ := fun u => (1 / 2 : ℝ) * τ₁ u + (1 / 2 : ℝ) * τ₂ u
  let τ' : ℝ → ℝ := fun u => (1 / 2 : ℝ) * (sliceVol K' (τ₁ u))⁻¹ + (1 / 2 : ℝ) * (sliceVol L' (τ₂ u))⁻¹
  have hτ_in_M : ∀ u ∈ Set.Ioo (0 : ℝ) 1, τ u ∈ Set.Ioo aM bM := by
    intro u hu
    have h1 := hτ₁_Ioo u hu
    have h2 := hτ₂_Ioo u hu
    obtain ⟨xa1, hxa1, hxa10⟩ : a₁ ∈ (fun x : Fin (n + 2) → ℝ => x 0) '' K' := by rw [hproj₁]; exact ⟨le_rfl, hab₁.le⟩
    obtain ⟨xb1, hxb1, hxb10⟩ : b₁ ∈ (fun x : Fin (n + 2) → ℝ => x 0) '' K' := by rw [hproj₁]; exact ⟨hab₁.le, le_rfl⟩
    obtain ⟨xa2, hxa2, hxa20⟩ : (-b₁) ∈ (fun x : Fin (n + 2) → ℝ => x 0) '' L' := by rw [hproj₂]; exact ⟨le_rfl, hab₂.le⟩
    obtain ⟨xb2, hxb2, hxb20⟩ : (-a₁) ∈ (fun x : Fin (n + 2) → ℝ => x 0) '' L' := by rw [hproj₂]; exact ⟨hab₂.le, le_rfl⟩
    have haM_le : aM ≤ (1 / 2 : ℝ) * a₁ + (1 / 2 : ℝ) * (-b₁) := by
      have hmem : (1 / 2 : ℝ) * a₁ + (1 / 2 : ℝ) * (-b₁) ∈ Set.Icc aM bM := hprojM ▸
        ⟨(1 / 2 : ℝ) • xa1 + (1 / 2 : ℝ) • xa2,
          Set.add_mem_add ⟨xa1, hxa1, rfl⟩ ⟨xa2, hxa2, rfl⟩, by simp [hxa10, hxa20]⟩
      exact hmem.1
    have hbM_ge : (1 / 2 : ℝ) * b₁ + (1 / 2 : ℝ) * (-a₁) ≤ bM := by
      have hmem : (1 / 2 : ℝ) * b₁ + (1 / 2 : ℝ) * (-a₁) ∈ Set.Icc aM bM := hprojM ▸
        ⟨(1 / 2 : ℝ) • xb1 + (1 / 2 : ℝ) • xb2,
          Set.add_mem_add ⟨xb1, hxb1, rfl⟩ ⟨xb2, hxb2, rfl⟩, by simp [hxb10, hxb20]⟩
      exact hmem.2
    exact ⟨by dsimp [τ]; linarith [h1.1, h2.1], by dsimp [τ]; linarith [h1.2, h2.2]⟩
  have hge1 : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      1 ≤ ((1 / 2 : ℝ) * (sliceVol K' (τ₁ u)) ^ (1 / ((n + 1 : ℕ) : ℝ)) +
        (1 / 2 : ℝ) * (sliceVol L' (τ₂ u)) ^ (1 / ((n + 1 : ℕ) : ℝ))) ^ (n + 1) * τ' u ∧
      ((1 / 2 : ℝ) * (sliceVol K' (τ₁ u)) ^ (1 / ((n + 1 : ℕ) : ℝ)) +
        (1 / 2 : ℝ) * (sliceVol L' (τ₂ u)) ^ (1 / ((n + 1 : ℕ) : ℝ))) ^ (n + 1) * τ' u ≤
        sliceVol M' (τ u) * τ' u := by
    intro u hu
    have hcb1 := slice_convexBody hK' hproj₁ (hτ₁_Ioo u hu)
    have hcb2 := slice_convexBody hL' hproj₂ (hτ₂_Ioo u hu)
    have hcbM := slice_convexBody hM' hprojM (hτ_in_M u hu)
    have hprod := bm_product_ineq (Nat.succ_pos n) (t := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      hcb1.vol_toReal_pos hcb2.vol_toReal_pos
    have hbm := ih (slice K' (τ₁ u)) (slice L' (τ₂ u)) hcb1 hcb2 (1 / 2) (by norm_num) (by norm_num)
    have hsub := slice_comb K' L' (1 / 2) (τ₁ u) (τ₂ u)
    have hvol_le : (volume ((1 / 2 : ℝ) • slice K' (τ₁ u) + (1 / 2 : ℝ) • slice L' (τ₂ u))).toReal ≤
        sliceVol M' (τ u) := by
      have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [hhalf] at hsub
      exact ENNReal.toReal_mono hcbM.vol_lt_top.ne (measure_mono hsub)
    have hpow : ((1 / 2 : ℝ) * (sliceVol K' (τ₁ u)) ^ (1 / ((n + 1 : ℕ) : ℝ)) +
        (1 / 2 : ℝ) * (sliceVol L' (τ₂ u)) ^ (1 / ((n + 1 : ℕ) : ℝ))) ^ (n + 1) ≤ sliceVol M' (τ u) := by
      have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [hhalf] at hbm
      have h1 := Real.rpow_le_rpow ENNReal.toReal_nonneg hvol_le (by positivity : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ))
      have h3 := pow_le_pow_left₀ (by positivity) (hbm.trans h1) (n + 1)
      have h4 : (sliceVol M' (τ u) ^ (1 / ((n + 1 : ℕ) : ℝ))) ^ (n + 1) = sliceVol M' (τ u) := by
        have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (show 0 ≤ sliceVol M' (τ u) from ENNReal.toReal_nonneg),
          one_div_mul_cancel hne, Real.rpow_one]
      rwa [h4] at h3
    have hτ'_pos : 0 ≤ τ' u := by
      dsimp only [τ']
      have := hcb1.vol_toReal_pos; have := hcb2.vol_toReal_pos; positivity
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hhalf] at hprod
    exact ⟨hprod, mul_le_mul_of_nonneg_right hpow hτ'_pos⟩
  have hprod_eq1 : ∀ u ∈ Set.Ioo (0 : ℝ) 1, sliceVol M' (τ u) * τ' u = 1 := by
    intro u₀ hu₀
    let ε : ℝ := min (u₀ / 2) ((1 - u₀) / 2)
    have hε0 : 0 < ε := lt_min (half_pos hu₀.1) (half_pos (by linarith [hu₀.2]))
    have hε_u₀ : u₀ ∈ Set.Icc ε (1 - ε) :=
      ⟨(min_le_left _ _).trans (by linarith [hu₀.1]),
       by linarith [min_le_right (u₀ / 2) ((1 - u₀) / 2), hu₀.2]⟩
    have hε_lt : ε < 1 - ε := by
      have h1 : ε ≤ u₀ / 2 := min_le_left _ _
      have h2 : ε ≤ (1 - u₀) / 2 := min_le_right _ _
      linarith
    have hcont_on : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
        ContinuousOn (fun u => sliceVol M' (τ u) * τ' u - 1) (Set.Icc δ (1 - δ)) := by
      intro δ hδ0 hδ1
      have hsub : Set.Icc δ (1 - δ) ⊆ Set.Ioo (0 : ℝ) 1 := fun u hu =>
        ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hτc : ContinuousOn τ (Set.Icc δ (1 - δ)) :=
        ((hτ₁_cont.mono fun u hu => ⟨(hsub hu).1.le, (hsub hu).2.le⟩).const_mul (1 / 2)).add
          ((hτ₂_cont.mono fun u hu => ⟨(hsub hu).1.le, (hsub hu).2.le⟩).const_mul (1 / 2))
      have hA_comp := (sliceVol_continuousOn ih hM' hprojM).comp hτc (fun u hu => hτ_in_M u (hsub hu))
      have hA1_comp := ((sliceVol_continuousOn ih hK' hproj₁).comp
        (hτ₁_cont.mono fun u hu => ⟨(hsub hu).1.le, (hsub hu).2.le⟩)
        (fun u hu => hτ₁_Ioo u (hsub hu))).inv₀
        (fun u hu => (slice_convexBody hK' hproj₁ (hτ₁_Ioo u (hsub hu))).vol_toReal_pos.ne')
      have hA2_comp := ((sliceVol_continuousOn ih hL' hproj₂).comp
        (hτ₂_cont.mono fun u hu => ⟨(hsub hu).1.le, (hsub hu).2.le⟩)
        (fun u hu => hτ₂_Ioo u (hsub hu))).inv₀
        (fun u hu => (slice_convexBody hL' hproj₂ (hτ₂_Ioo u (hsub hu))).vol_toReal_pos.ne')
      exact (hA_comp.mul ((hA1_comp.const_mul (1 / 2)).add (hA2_comp.const_mul (1 / 2)))).sub
        continuousOn_const
    have hint_le_2d : ∀ δ : ℝ, 0 < δ → δ ≤ ε →
        ∫ u in ε..(1 - ε), (sliceVol M' (τ u) * τ' u - 1) ≤ 2 * δ := by
      intro δ hδ0 hδe
      have hδ1 : δ < 1 / 2 := by linarith
      have hle_d : δ ≤ 1 - δ := by linarith
      have hsub_d : Set.Icc δ (1 - δ) ⊆ Set.Ioo (0 : ℝ) 1 := fun u hu =>
        ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hcf := hcont_on δ hδ0 hδ1
      have hif : IntervalIntegrable (fun u => sliceVol M' (τ u) * τ' u - 1) volume δ (1 - δ) :=
        hcf.intervalIntegrable_of_Icc hle_d
      have hsub1 : ∫ u in ε..(1 - ε), (sliceVol M' (τ u) * τ' u - 1) ≤
          ∫ u in δ..(1 - δ), (sliceVol M' (τ u) * τ' u - 1) := by
        have hi1 : IntervalIntegrable (fun u => sliceVol M' (τ u) * τ' u - 1) volume δ ε :=
          hif.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
            (by rw [Set.uIcc_of_le hle_d]; exact ⟨hδe, by linarith⟩))
        have hi2 : IntervalIntegrable (fun u => sliceVol M' (τ u) * τ' u - 1) volume ε (1 - ε) :=
          hif.mono_set (Set.uIcc_subset_uIcc
            (by rw [Set.uIcc_of_le hle_d]; exact ⟨hδe, by linarith⟩)
            (by rw [Set.uIcc_of_le hle_d]; exact ⟨by linarith, by linarith⟩))
        have hi3 : IntervalIntegrable (fun u => sliceVol M' (τ u) * τ' u - 1) volume (1 - ε) (1 - δ) :=
          hif.mono_set (Set.uIcc_subset_uIcc
            (by rw [Set.uIcc_of_le hle_d]; exact ⟨by linarith, by linarith⟩)
            Set.right_mem_uIcc)
        have hn1 : 0 ≤ ∫ u in δ..ε, (sliceVol M' (τ u) * τ' u - 1) :=
          intervalIntegral.integral_nonneg hδe fun u hu => by
            have h := hge1 u (hsub_d ⟨hu.1, by linarith [hu.2]⟩); linarith
        have hn3 : 0 ≤ ∫ u in (1 - ε)..(1 - δ), (sliceVol M' (τ u) * τ' u - 1) :=
          intervalIntegral.integral_nonneg (by linarith) fun u hu => by
            have h := hge1 u (hsub_d ⟨by linarith [hu.1], hu.2⟩); linarith
        have ha1 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
        have ha2 := intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3
        linarith
      have hτc_d : ContinuousOn τ (Set.uIcc δ (1 - δ)) := by
        rw [Set.uIcc_of_le hle_d]
        exact ((hτ₁_cont.mono fun u hu => ⟨(hsub_d hu).1.le, (hsub_d hu).2.le⟩).const_mul (1 / 2)).add
          ((hτ₂_cont.mono fun u hu => ⟨(hsub_d hu).1.le, (hsub_d hu).2.le⟩).const_mul (1 / 2))
      have hτd_d : ∀ u ∈ Set.Ioo (min δ (1 - δ)) (max δ (1 - δ)), HasDerivAt τ (τ' u) u := by
        intro u hu
        rw [min_eq_left hle_d, max_eq_right hle_d] at hu
        exact ((hτ₁_der u (hsub_d ⟨hu.1.le, hu.2.le⟩)).const_mul (1 / 2)).add
          ((hτ₂_der u (hsub_d ⟨hu.1.le, hu.2.le⟩)).const_mul (1 / 2))
      have hτnn_d : ∀ u ∈ Set.Ioo (min δ (1 - δ)) (max δ (1 - δ)), 0 ≤ τ' u := by
        intro u hu
        rw [min_eq_left hle_d, max_eq_right hle_d] at hu
        have hu' := hsub_d ⟨hu.1.le, hu.2.le⟩
        have h1 := (slice_convexBody hK' hproj₁ (hτ₁_Ioo u hu')).vol_toReal_pos
        have h2 := (slice_convexBody hL' hproj₂ (hτ₂_Ioo u hu')).vol_toReal_pos
        dsimp only [τ']; positivity
      have hcov := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := sliceVol M')
        hτc_d hτd_d hτnn_d
      dsimp only [Function.comp_apply] at hcov
      have hτd_in := hτ_in_M δ ⟨hδ0, by linarith⟩
      have hτ1d_in := hτ_in_M (1 - δ) ⟨by linarith, by linarith⟩
      have hle_vol : ∫ s in τ δ..τ (1 - δ), sliceVol M' s ≤ (volume M').toReal := by
        rw [hvolM]
        have hi1 : IntervalIntegrable (sliceVol M') volume aM (τ δ) :=
          hintM.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
            (by rw [Set.uIcc_of_le habM.le]; exact ⟨hτd_in.1.le, hτd_in.2.le⟩))
        have hi2 : IntervalIntegrable (sliceVol M') volume (τ δ) (τ (1 - δ)) :=
          hintM.mono_set (Set.uIcc_subset_uIcc
            (by rw [Set.uIcc_of_le habM.le]; exact ⟨hτd_in.1.le, hτd_in.2.le⟩)
            (by rw [Set.uIcc_of_le habM.le]; exact ⟨hτ1d_in.1.le, hτ1d_in.2.le⟩))
        have hi3 : IntervalIntegrable (sliceVol M') volume (τ (1 - δ)) bM :=
          hintM.mono_set (Set.uIcc_subset_uIcc
            (by rw [Set.uIcc_of_le habM.le]; exact ⟨hτ1d_in.1.le, hτ1d_in.2.le⟩)
            Set.right_mem_uIcc)
        have hn1 : 0 ≤ ∫ s in aM..τ δ, sliceVol M' s :=
          intervalIntegral.integral_nonneg hτd_in.1.le fun _ _ => ENNReal.toReal_nonneg
        have hn3 : 0 ≤ ∫ s in τ (1 - δ)..bM, sliceVol M' s :=
          intervalIntegral.integral_nonneg hτ1d_in.2.le fun _ _ => ENNReal.toReal_nonneg
        have ha1 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
        have ha2 := intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3
        linarith
      have hsub_int : ∫ u in δ..(1 - δ), (sliceVol M' (τ u) * τ' u - 1) =
          (∫ u in δ..(1 - δ), sliceVol M' (τ u) * τ' u) - (1 - 2 * δ) := by
        have hint_prod : IntervalIntegrable (fun u => sliceVol M' (τ u) * τ' u) volume δ (1 - δ) := by
          have := hif.add (intervalIntegrable_const (c := (1 : ℝ)))
          simpa using this
        rw [intervalIntegral.integral_sub hint_prod intervalIntegrable_const]
        simp; ring
      linarith
    have hint_le0 : ∫ u in ε..(1 - ε), (sliceVol M' (τ u) * τ' u - 1) ≤ 0 := by
      by_contra hpos
      push Not at hpos
      let δ := min ε ((∫ u in ε..(1 - ε), (sliceVol M' (τ u) * τ' u - 1)) / 4)
      have hδ0 : 0 < δ := lt_min hε0 (by linarith)
      have h1 := hint_le_2d δ hδ0 (min_le_left _ _)
      have h2 : δ ≤ (∫ u in ε..(1 - ε), (sliceVol M' (τ u) * τ' u - 1)) / 4 := min_le_right _ _
      linarith
    by_contra hne
    have hgt : 0 < sliceVol M' (τ u₀) * τ' u₀ - 1 := by
      have h := hge1 u₀ hu₀
      exact sub_pos.mpr (lt_of_le_of_ne (h.1.trans h.2) (Ne.symm hne))
    have hpos := intervalIntegral.integral_pos hε_lt (hcont_on ε hε0 (by linarith))
      (fun u hu => by
        have h := hge1 u ⟨by linarith [hu.1], by linarith [hu.2]⟩
        linarith)
      ⟨u₀, hε_u₀, hgt⟩
    linarith
  have hA_eq_u : ∀ u ∈ Set.Ioo (0 : ℝ) 1, sliceVol K' (τ₁ u) = sliceVol L' (τ₂ u) := by
    intro u hu
    have h1 := hge1 u hu
    have heq1 := hprod_eq1 u hu
    have hmid_eq : ((1 / 2 : ℝ) * (sliceVol K' (τ₁ u)) ^ (1 / ((n + 1 : ℕ) : ℝ)) +
        (1 / 2 : ℝ) * (sliceVol L' (τ₂ u)) ^ (1 / ((n + 1 : ℕ) : ℝ))) ^ (n + 1) *
        ((1 / 2 : ℝ) * (sliceVol K' (τ₁ u))⁻¹ + (1 / 2 : ℝ) * (sliceVol L' (τ₂ u))⁻¹) = 1 :=
      le_antisymm (h1.2.trans heq1.le) h1.1
    exact bm_product_eq_one_imp_eq (Nat.succ_pos n)
      (slice_convexBody hK' hproj₁ (hτ₁_Ioo u hu)).vol_toReal_pos
      (slice_convexBody hL' hproj₂ (hτ₂_Ioo u hu)).vol_toReal_pos hmid_eq
  have hτ_diff_const : ∀ u ∈ Set.Ioo (0 : ℝ) 1, τ₂ u - τ₁ u = τ₂ (1 / 2) - τ₁ (1 / 2) := by
    intro u hu
    by_cases heq : u = 1 / 2
    · subst heq; rfl
    · have hmvt : ∀ u₁ u₂ : ℝ, u₁ ∈ Set.Ioo (0 : ℝ) 1 → u₂ ∈ Set.Ioo (0 : ℝ) 1 → u₁ < u₂ →
          (τ₂ u₂ - τ₁ u₂) = (τ₂ u₁ - τ₁ u₁) := by
        intro u₁ u₂ hu₁ hu₂ hlt
        have hsub : Set.Icc u₁ u₂ ⊆ Set.Ioo (0 : ℝ) 1 := fun v hv =>
          ⟨by linarith [hu₁.1, hv.1], by linarith [hu₂.2, hv.2]⟩
        have hcont_diff : ContinuousOn (fun v => τ₂ v - τ₁ v) (Set.Icc u₁ u₂) :=
          (hτ₂_cont.mono fun v hv => ⟨(hsub hv).1.le, (hsub hv).2.le⟩).sub
            (hτ₁_cont.mono fun v hv => ⟨(hsub hv).1.le, (hsub hv).2.le⟩)
        have hder_diff : ∀ v ∈ Set.Ioo u₁ u₂, HasDerivAt (fun v => τ₂ v - τ₁ v) 0 v := by
          intro v hv
          have hv' : v ∈ Set.Ioo (0 : ℝ) 1 := hsub ⟨hv.1.le, hv.2.le⟩
          have hd := (hτ₂_der v hv').sub (hτ₁_der v hv')
          rw [hA_eq_u v hv', sub_self] at hd
          exact hd
        obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun v => τ₂ v - τ₁ v) (fun _ => 0)
          hlt hcont_diff hder_diff
        have : (τ₂ u₂ - τ₁ u₂) - (τ₂ u₁ - τ₁ u₁) = 0 := by
          have hne : u₂ - u₁ ≠ 0 := sub_ne_zero.mpr hlt.ne'
          exact (div_eq_zero_iff.mp hc.symm).resolve_right hne
        linarith
      rcases lt_or_gt_of_ne heq with hlt | hgt
      · exact (hmvt u (1 / 2) hu ⟨by norm_num, by norm_num⟩ hlt).symm
      · exact hmvt (1 / 2) u ⟨by norm_num, by norm_num⟩ hu hgt
  let c₀ : ℝ := τ₂ (1 / 2) - τ₁ (1 / 2)
  have hdiff_Icc : ∀ u ∈ Set.Icc (0 : ℝ) 1, τ₂ u - τ₁ u = c₀ := by
    have hcont : ContinuousOn (fun u => τ₂ u - τ₁ u) (Set.Icc 0 1) := hτ₂_cont.sub hτ₁_cont
    have hclo : Set.Icc (0 : ℝ) 1 ⊆ closure (Set.Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    intro u hu
    have hlim : Tendsto (fun v => τ₂ v - τ₁ v) (𝓝[Set.Ioo 0 1] u) (𝓝 (τ₂ u - τ₁ u)) :=
      (hcont u hu).mono_left (nhdsWithin_mono u Ioo_subset_Icc_self)
    have hlim2 : Tendsto (fun v => τ₂ v - τ₁ v) (𝓝[Set.Ioo 0 1] u) (𝓝 c₀) :=
      tendsto_const_nhds.congr' (Eventually.mono self_mem_nhdsWithin fun v hv => (hτ_diff_const v hv).symm)
    have : (𝓝[Set.Ioo (0 : ℝ) 1] u).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hclo hu)
    exact tendsto_nhds_unique hlim hlim2
  have hc₀_eq : -b₁ - a₁ = c₀ := by
    have := hdiff_Icc 0 ⟨le_rfl, by norm_num⟩
    rwa [hτ₁0, hτ₂0] at this
  have hA_shift : ∀ s ∈ Set.Ioo a₁ b₁, sliceVol L' (s + c₀) = sliceVol K' s := by
    intro s hs
    have hsurj_u : ∃ u ∈ Set.Ioo (0 : ℝ) 1, τ₁ u = s := by
      have hmem : s ∈ Set.Icc (τ₁ 0) (τ₁ 1) := by rw [hτ₁0, hτ₁1]; exact ⟨hs.1.le, hs.2.le⟩
      obtain ⟨u, hu, hus⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hτ₁_cont hmem
      have hu0 : u ≠ 0 := fun h => by subst h; rw [hτ₁0] at hus; linarith [hs.1]
      have hu1 : u ≠ 1 := fun h => by subst h; rw [hτ₁1] at hus; linarith [hs.2]
      exact ⟨u, ⟨lt_of_le_of_ne hu.1 (Ne.symm hu0), lt_of_le_of_ne hu.2 hu1⟩, hus⟩
    obtain ⟨u, hu, rfl⟩ := hsurj_u
    have hτ2 : τ₂ u = τ₁ u + c₀ := by linarith [hτ_diff_const u hu]
    rw [← hτ2, ← hA_eq_u u hu]
  have hmean_K' : ∫ s in a₁..b₁, s * sliceVol K' s = 0 := by
    rw [← first_coord_integral_eq_slice_integral hK' hproj₁]
    have hmap : Measure.map (r⁻¹ • LinearMap.id : (Fin (n + 2) → ℝ) →ₗ[ℝ] (Fin (n + 2) → ℝ)) volume =
        ENNReal.ofReal |(LinearMap.det (r⁻¹ • LinearMap.id : (Fin (n + 2) → ℝ) →ₗ[ℝ] (Fin (n + 2) → ℝ)))⁻¹| •
          volume := by
      refine Measure.map_linearMap_addHaar_eq_smul_addHaar volume ?_
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun]
      exact pow_ne_zero _ (inv_ne_zero hr.ne')
    have hscal : ∫ x in K', x 0 = r⁻¹ ^ (n + 3) * ∫ x in K, x 0 := by
      have h1 : ∫ x in K', x 0 = ∫ x, K'.indicator (fun x => x 0) x :=
        (MeasureTheory.integral_indicator hK'.measurableSet).symm
      have hdet : LinearMap.det (r⁻¹ • LinearMap.id : (Fin (n + 2) → ℝ) →ₗ[ℝ] (Fin (n + 2) → ℝ)) =
          r⁻¹ ^ (n + 2) := by
        rw [LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun]
      have hmeas_sm : AEMeasurable (r⁻¹ • LinearMap.id : (Fin (n + 2) → ℝ) →ₗ[ℝ] (Fin (n + 2) → ℝ)) volume :=
        (LinearMap.continuous_of_finiteDimensional _).measurable.aemeasurable
      have h2 := integral_map hmeas_sm
        ((continuous_apply 0).aestronglyMeasurable.indicator hK'.measurableSet)
      rw [hmap, hdet, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),
        abs_of_pos (inv_pos.mpr (pow_pos (inv_pos.mpr hr) (n + 2))), smul_eq_mul] at h2
      have h3 : (∫ x, K'.indicator (fun y => y 0) (r⁻¹ • x)) = r⁻¹ * ∫ x in K, x 0 := by
        have hind : (fun x => K'.indicator (fun y => y 0) (r⁻¹ • x)) =
            fun x => r⁻¹ * K.indicator (fun y => y 0) x := by
          ext x
          by_cases hx : x ∈ K
          · have hx' : r⁻¹ • x ∈ K' := ⟨x, hx, rfl⟩
            simp [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
          · have hx' : r⁻¹ • x ∉ K' := fun ⟨y, hy, hxy⟩ => hx (by
              have : y = x := smul_right_injective _ (inv_ne_zero hr.ne') hxy
              rwa [← this])
            simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
        rw [hind, integral_const_mul, MeasureTheory.integral_indicator hK.measurableSet]
      have h2' : (r⁻¹ ^ (n + 2))⁻¹ * ∫ x in K', x 0 = r⁻¹ * ∫ x in K, x 0 := by
        rw [← h1] at h2
        simpa [h3] using h2
      have hpos_p : r⁻¹ ^ (n + 2) ≠ 0 := (pow_pos (inv_pos.mpr hr) (n + 2)).ne'
      have h4 := congrArg (fun z => r⁻¹ ^ (n + 2) * z) h2'
      rw [← mul_assoc, mul_inv_cancel₀ hpos_p, one_mul, ← mul_assoc, ← pow_succ] at h4
      exact h4
    rw [hscal, hmean, mul_zero]
  have hmean_L' : ∫ s in (-b₁)..(-a₁), s * sliceVol L' s = 0 := by
    have hneg_slice : ∀ s : ℝ, sliceVol L' (-s) = sliceVol K' s := by
      intro s
      dsimp only [sliceVol]
      have hseq : slice L' (-s) = -slice K' s := by
        ext y
        simp only [slice, L', Set.mem_ofPred_eq, Set.mem_neg]
        have heq : -(splitCLE n).symm (-s, y) = (splitCLE n).symm (s, -y) := by
          rw [← map_neg]
          congr 1
          ext
          · simp
          · simp
        rw [heq]
      rw [hseq, volume_neg]
    have hcomp := intervalIntegral.integral_comp_neg (f := fun s => s * sliceVol L' s) (a := a₁) (b := b₁)
    have hneg_fn : (fun s => (-s) * sliceVol L' (-s)) = fun s => -(s * sliceVol K' s) := by
      ext s; rw [hneg_slice s]; ring
    rw [hneg_fn, intervalIntegral.integral_neg, hmean_K', neg_zero] at hcomp
    exact hcomp.symm
  have hmean_shift : ∫ s in (-b₁)..(-a₁), s * sliceVol L' s = c₀ := by
    have ha2 : a₁ + c₀ = -b₁ := by linarith [hc₀_eq]
    have hb2 : b₁ + c₀ = -a₁ := by linarith [hc₀_eq]
    rw [← ha2, ← hb2, ← intervalIntegral.integral_comp_add_right (fun s => s * sliceVol L' s) c₀]
    have hcongr : ∫ s in a₁..b₁, (s + c₀) * sliceVol L' (s + c₀) =
        ∫ s in a₁..b₁, (s * sliceVol K' s + c₀ * sliceVol K' s) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne_pts : ({a₁, b₁} : Set ℝ)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]
        exact (Set.toFinite ({a₁, b₁} : Set ℝ)).measure_zero volume
      filter_upwards [hne_pts] with s hs hmem
      rw [Set.uIoc_of_le hab₁.le] at hmem
      have hs_Ioo : s ∈ Set.Ioo a₁ b₁ := by
        refine ⟨hmem.1, lt_of_le_of_ne hmem.2 ?_⟩
        intro h; exact hs (Set.mem_insert_of_mem a₁ h)
      rw [hA_shift s hs_Ioo]
      ring
    rw [hcongr]
    obtain ⟨hintK, htotK⟩ := sliceVol_fubini hK' hproj₁
    have hint_sK : IntervalIntegrable (fun s => s * sliceVol K' s) volume a₁ b₁ :=
      hintK.continuousOn_mul continuousOn_id
    have hint_cK : IntervalIntegrable (fun s => c₀ * sliceVol K' s) volume a₁ b₁ :=
      hintK.const_mul c₀
    rw [intervalIntegral.integral_add hint_sK hint_cK, hmean_K', zero_add,
      intervalIntegral.integral_const_mul, ← htotK, hVK', mul_one]
  have hc₀_zero : c₀ = 0 := by linarith [hmean_L', hmean_shift]
  have hab_symm : a₁ = -b₁ := by linarith [hc₀_eq, hc₀_zero]
  intro x hx
  have hx' : r⁻¹ • x ∈ K' := ⟨x, hx, rfl⟩
  have hle_b : (r⁻¹ • x) 0 ≤ b₁ := (by rw [← hproj₁]; exact ⟨r⁻¹ • x, hx', rfl⟩ : (r⁻¹ • x) 0 ∈ Set.Icc a₁ b₁).2
  have ha_mem : a₁ ∈ (fun z : Fin (n + 2) → ℝ => z 0) '' K' := by rw [hproj₁]; exact ⟨le_rfl, hab₁.le⟩
  obtain ⟨y', hy', hy'0⟩ := ha_mem
  obtain ⟨y, hy, rfl⟩ := hy'
  refine ⟨y, hy, ?_⟩
  have h1 : r⁻¹ * x 0 ≤ -(r⁻¹ * y 0) := by
    have h0 : (r⁻¹ • x) 0 ≤ -((r⁻¹ • y) 0) := by
      dsimp only at hy'0
      rw [hy'0, hab_symm, neg_neg]
      exact hle_b
    simpa [Pi.smul_apply, smul_eq_mul] using h0
  have h2 := mul_le_mul_of_nonneg_left h1 hr.le
  rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul, ← mul_neg, ← mul_assoc,
    mul_inv_cancel₀ hr.ne', one_mul] at h2
  exact h2

private noncomputable def coordSwapEquiv {d : ℕ} (hd : 0 < d) (w : Fin d → ℝ) (i₀ : Fin d)
    (hw : w i₀ ≠ 0) : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
  let z0 : Fin d := ⟨0, hd⟩
  let toF : (Fin d → ℝ) → (Fin d → ℝ) := fun x j =>
    if j = z0 then ∑ i, w i * x i
    else if j = i₀ then x z0
    else x j
  let invF : (Fin d → ℝ) → (Fin d → ℝ) := fun y i =>
    if i = i₀ then
      (y z0 - ∑ j ∈ Finset.univ.erase i₀, w j * (if j = z0 then y i₀ else y j)) / w i₀
    else if i = z0 then y i₀
    else y i
  { toFun := toF
    invFun := invF
    map_add' := fun x y => by
      ext j
      change toF (x + y) j = toF x j + toF y j
      dsimp only [toF]
      split_ifs <;> simp [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    map_smul' := fun r x => by
      ext j
      change toF (r • x) j = r * toF x j
      dsimp only [toF]
      split_ifs <;> simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]
    left_inv := fun x => by
      ext i
      dsimp only [invF, toF]
      by_cases hi : i = i₀
      · subst hi
        simp only [if_true]
        have hsum : ∑ j ∈ Finset.univ.erase i,
            w j * (if j = z0 then (if i = z0 then ∑ k, w k * x k else x z0) else
              if j = z0 then ∑ k, w k * x k else if j = i then x z0 else x j) =
            ∑ j ∈ Finset.univ.erase i, w j * x j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          by_cases hj0 : j = z0
          · have hi0 : i ≠ z0 := fun h => hji (hj0.trans h.symm)
            rw [if_pos hj0, if_neg hi0, hj0]
          · rw [if_neg hj0, if_neg hj0, if_neg hji]
        rw [hsum, ← Finset.add_sum_erase Finset.univ (fun j => w j * x j) (Finset.mem_univ i),
          add_sub_cancel_right, mul_div_cancel_left₀ _ hw]
      · rw [if_neg hi]
        by_cases hi0 : i = z0
        · subst hi0
          rw [if_pos rfl, if_neg (Ne.symm hi), if_pos rfl]
        · rw [if_neg hi0, if_neg hi0, if_neg hi]
    right_inv := fun y => by
      ext j
      dsimp only [toF, invF]
      by_cases hj0 : j = z0
      · subst hj0
        rw [if_pos rfl, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
        rw [if_pos rfl, mul_div_cancel₀ _ hw]
        have hsum : ∑ k ∈ Finset.univ.erase i₀,
            w k * (if k = i₀ then
              (y z0 - ∑ j ∈ Finset.univ.erase i₀, w j * (if j = z0 then y i₀ else y j)) / w i₀
              else if k = z0 then y i₀ else y k) =
            ∑ k ∈ Finset.univ.erase i₀, w k * (if k = z0 then y i₀ else y k) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [if_neg (Finset.mem_erase.mp hk).1]
        rw [hsum, sub_add_cancel]
      · rw [if_neg hj0]
        by_cases hji : j = i₀
        · subst hji
          rw [if_pos rfl, if_neg (Ne.symm hj0), if_pos rfl]
        · rw [if_neg hji, if_neg hji, if_neg hj0] }

private lemma central_symm_of_diff_body_vol_le {n : ℕ}
    {P₀ : Set (Fin (n + 2) → ℝ)} (hP₀ : ConvexBody (n + 2) P₀)
    (hvol_le : (volume ((1 / 2 : ℝ) • P₀ + (1 / 2 : ℝ) • (-P₀))).toReal ≤ (volume P₀).toReal) :
    ∃ c₀ : Fin (n + 2) → ℝ, ∀ x ∈ P₀, c₀ + c₀ - x ∈ P₀ := by
  let c₀ : Fin (n + 2) → ℝ := (volume P₀).toReal⁻¹ • ∫ x in P₀, x
  let A : Set (Fin (n + 2) → ℝ) := (fun x => x + (-c₀)) '' P₀
  have hA : ConvexBody (n + 2) A := hP₀.translate (-c₀)
  have hvolA : volume A = volume P₀ := volume_translate P₀ (-c₀)
  have hdiff_eq : (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • (-A) =
      (1 / 2 : ℝ) • P₀ + (1 / 2 : ℝ) • (-P₀) := by
    ext z
    simp only [A, Set.mem_add, Set.mem_smul_set, Set.mem_neg, mem_image]
    constructor
    · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, _, ⟨y, ⟨b, hb, hby⟩, rfl⟩, rfl⟩
      have hy : y = -b + c₀ := by
        have := congrArg Neg.neg hby
        simpa [neg_add, add_comm] using this.symm
      refine ⟨(1 / 2 : ℝ) • a, ⟨a, ha, rfl⟩, (1 / 2 : ℝ) • (-b), ⟨-b, by simpa using hb, rfl⟩, ?_⟩
      ext i
      rw [hy]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      ring
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      refine ⟨(1 / 2 : ℝ) • (a + (-c₀)), ⟨a + (-c₀), ⟨a, ha, rfl⟩, rfl⟩,
        (1 / 2 : ℝ) • (b + c₀), ⟨b + c₀, ⟨-b, by simpa using hb, by abel⟩, rfl⟩, ?_⟩
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      ring
  have hvolA_le : (volume ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • (-A))).toReal ≤ (volume A).toReal := by
    rw [hdiff_eq, hvolA]
    exact hvol_le
  have hmeanA : ∫ x in A, x = 0 := by
    have hint_P₀ : IntegrableOn (fun x : Fin (n + 2) → ℝ => x) P₀ volume :=
      continuousOn_id.integrableOn_compact hP₀.compact
    have h1 : ∫ x in A, x = ∫ x, A.indicator (fun x => x) x :=
      (MeasureTheory.integral_indicator hA.measurableSet).symm
    have h2 : ∫ x, A.indicator (fun x => x) x = ∫ x, P₀.indicator (fun x => x + (-c₀)) x := by
      have hmp : MeasurePreserving (MeasurableEquiv.addRight (-c₀)) volume volume :=
        measurePreserving_add_right volume (-c₀)
      rw [← hmp.integral_comp']
      congr 1
      ext x
      by_cases hx : x ∈ P₀
      · have hxA : x + (-c₀) ∈ A := ⟨x, hx, rfl⟩
        simp [Set.indicator_of_mem hx, Set.indicator_of_mem hxA]
      · have hxA : x + (-c₀) ∉ A := fun ⟨y, hy, hyx⟩ => hx (by
          have : y = x := add_right_cancel hyx
          rwa [← this])
        simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem hxA]
    rw [h1, h2, MeasureTheory.integral_indicator hP₀.measurableSet,
      MeasureTheory.integral_add hint_P₀ (integrableOn_const hP₀.vol_lt_top.ne),
      MeasureTheory.setIntegral_const]
    simp only [c₀, Measure.real, smul_neg, smul_smul,
      mul_inv_cancel₀ hP₀.vol_toReal_pos.ne', one_smul, add_neg_cancel]
  have hA_symm : ∀ x ∈ A, -x ∈ A := by
    intro x hx
    by_contra hnx
    obtain ⟨f, u, hfx, hfu⟩ := geometric_hahn_banach_point_closed hA.convex hA.isClosed hnx
    let w : Fin (n + 2) → ℝ := fun i => f (Pi.single i 1)
    have hf_eq : ∀ z : Fin (n + 2) → ℝ, f z = ∑ i, w i * z i := by
      intro z
      have hz : z = ∑ i : Fin (n + 2), z i • Pi.single i (1 : ℝ) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hz]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hw_ne : ∃ i₀ : Fin (n + 2), w i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : ∀ z, f z = 0 := fun z => by simp [hf_eq, hall]
      have h1 := hfx
      have h2 := hfu x hx
      rw [h0 (-x)] at h1
      rw [h0 x] at h2
      linarith
    obtain ⟨i₀, hi₀⟩ := hw_ne
    let T : (Fin (n + 2) → ℝ) ≃ₗ[ℝ] (Fin (n + 2) → ℝ) :=
      coordSwapEquiv (Nat.succ_pos (n + 1)) w i₀ hi₀
    have hT0 : ∀ z : Fin (n + 2) → ℝ, (T z) 0 = f z := by
      intro z
      rw [hf_eq]
      simp [T, coordSwapEquiv]
    let K := T '' A
    have hK : ConvexBody (n + 2) K := hA.linearEquiv T
    have hdet_ne : LinearMap.det T.toLinearMap ≠ 0 := by
      have hmul : LinearMap.det T.symm.toLinearMap * LinearMap.det T.toLinearMap = 1 := by
        rw [← LinearMap.det_comp, show T.symm.toLinearMap.comp T.toLinearMap = LinearMap.id by
          ext z; simp, LinearMap.det_id]
      exact right_ne_zero_of_mul_eq_one hmul
    have hdet_pos : 0 < |LinearMap.det T.toLinearMap| := abs_pos.mpr hdet_ne
    have hK_vol_le : (volume ((1 / 2 : ℝ) • K + (1 / 2 : ℝ) • (-K))).toReal ≤ (volume K).toReal := by
      have himg : (1 / 2 : ℝ) • K + (1 / 2 : ℝ) • (-K) =
          T '' ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • (-A)) := by
        ext z
        simp only [K, Set.mem_add, Set.mem_smul_set, Set.mem_neg, mem_image]
        constructor
        · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, _, ⟨y, ⟨b, hb, hby⟩, rfl⟩, rfl⟩
          have hy : y = T (-b) := by rw [map_neg, hby, neg_neg]
          rw [hy]
          exact ⟨(1 / 2 : ℝ) • a + (1 / 2 : ℝ) • (-b),
            ⟨_, ⟨a, ha, rfl⟩, _, ⟨-b, by simpa using hb, rfl⟩, rfl⟩,
            by simp [map_add, map_smul]⟩
        · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩
          refine ⟨(1 / 2 : ℝ) • T a, ⟨T a, ⟨a, ha, rfl⟩, rfl⟩,
            (1 / 2 : ℝ) • T b, ⟨T b, ⟨-b, by simpa using hb, by rw [map_neg]⟩, rfl⟩,
            by simp [map_add, map_smul]⟩
      rw [himg]
      have hv1 : volume (T '' ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • (-A))) =
          ENNReal.ofReal |LinearMap.det T.toLinearMap| * volume ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • (-A)) :=
        Measure.addHaar_image_linearMap volume T.toLinearMap _
      have hv2 : volume K = ENNReal.ofReal |LinearMap.det T.toLinearMap| * volume A :=
        Measure.addHaar_image_linearMap volume T.toLinearMap A
      rw [hv1, hv2, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hdet_pos.le]
      exact mul_le_mul_of_nonneg_left hvolA_le hdet_pos.le
    have hK_mean : ∫ y in K, y 0 = 0 := by
      have hmap : Measure.map T.toLinearMap volume =
          ENNReal.ofReal |(LinearMap.det T.toLinearMap)⁻¹| • volume :=
        Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet_ne
      have hmeasT : AEMeasurable T.toLinearMap volume :=
        (LinearMap.continuous_of_finiteDimensional T.toLinearMap).measurable.aemeasurable
      have h2 := integral_map hmeasT
        ((continuous_apply 0).aestronglyMeasurable.indicator hK.measurableSet)
      rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul,
        MeasureTheory.integral_indicator hK.measurableSet] at h2
      have h3 : ∫ z, K.indicator (fun y => y 0) (T.toLinearMap z) = ∫ z in A, f z := by
        have hind : (fun z => K.indicator (fun y => y 0) (T.toLinearMap z)) = A.indicator (fun z => f z) := by
          ext z
          by_cases hz : z ∈ A
          · have hzK : T z ∈ K := ⟨z, hz, rfl⟩
            simp [Set.indicator_of_mem hz, Set.indicator_of_mem hzK, hT0]
          · have hzK : T z ∉ K := fun ⟨w', hw', hEq⟩ => hz (by rwa [← T.injective hEq])
            simp [Set.indicator_of_notMem hz, Set.indicator_of_notMem hzK]
        rw [hind, MeasureTheory.integral_indicator hA.measurableSet]
      have h4 : ∫ z in A, f z = 0 := by
        have hintA : IntegrableOn (fun z : Fin (n + 2) → ℝ => z) A volume :=
          continuousOn_id.integrableOn_compact hA.compact
        have := f.integral_comp_comm hintA
        rw [hmeanA, map_zero] at this
        exact this
      rw [h3, h4] at h2
      have hinv_ne : |(LinearMap.det T.toLinearMap)⁻¹| ≠ 0 :=
        abs_ne_zero.mpr (inv_ne_zero hdet_ne)
      exact (mul_eq_zero.mp h2).resolve_left hinv_ne
    obtain ⟨y, hyK, hxy⟩ := first_coord_symm_of_bm_eq hK hK_vol_le hK_mean (T x) ⟨x, hx, rfl⟩
    obtain ⟨a, haA, rfl⟩ := hyK
    rw [hT0 x, hT0 a] at hxy
    have h1 : u < f a := hfu a haA
    have h2 : f (-x) < u := hfx
    rw [map_neg] at h2
    linarith
  refine ⟨c₀, fun x hx => ?_⟩
  have h1 : -(x + (-c₀)) ∈ A := hA_symm (x + (-c₀)) ⟨x, hx, rfl⟩
  obtain ⟨y, hyP₀, hyEq⟩ := h1
  have h2 : c₀ + c₀ - x = y := by
    have := congrArg (fun z => z + c₀) hyEq
    simpa [add_assoc, neg_add_cancel, add_zero, sub_eq_add_neg, add_comm, add_left_comm] using this.symm
  rwa [h2]

theorem main :
    ∀ d : ℕ, 6 ≤ d → ∀ P : Set (EuclideanSpace ℝ (Fin d)),
      IsParallelohedron P → (0 : EuclideanSpace ℝ (Fin d)) ∈ interior P →
      ∃ c : EuclideanSpace ℝ (Fin d), ∀ x ∈ P, c + c - x ∈ P := by
  intro d hd P hP h0
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, d = n + 2 := ⟨d - 2, by omega⟩
  obtain ⟨hP₀, hvol_le⟩ := parallelohedron_diff_body_vol_le hP h0
  obtain ⟨c₀, hc₀⟩ := central_symm_of_diff_body_vol_le hP₀ hvol_le
  refine ⟨WithLp.toLp 2 c₀, fun x hx => ?_⟩
  have hx₀ : WithLp.ofLp x ∈ (MeasurableEquiv.toLp 2 (Fin (n + 2) → ℝ)) ⁻¹' P := by
    simpa using hx
  have hsym := hc₀ (WithLp.ofLp x) hx₀
  simpa using hsym

end OMA.P_wp_in_parallelohedron_R1_H2_R2_H1

theorem OMA.solution : OMA.R_wp_in_parallelohedron_R1_H2_R2.H1 :=
  OMA.P_wp_in_parallelohedron_R1_H2_R2_H1.main
