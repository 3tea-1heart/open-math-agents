import OMAStatements.S_exchange_only_lieb_oxford_constant

-- Reduction exchange-only-lieb-oxford-constant.R1 of Is one electron the worst case for the exchange-energy Lieb-Oxford bound?
-- Credit: @Katsurado
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_exchange_only_lieb_oxford_constant_R1

open OMA.S_exchange_only_lieb_oxford_constant MeasureTheory Filter Topology
open Metric
open scoped ENNReal ComplexOrder

/- Sharp discretization of exchange energy.

The unit cube construction and its fine mesh converse identify the least
constant of a scalar lattice inequality with twice the one-electron constant.
The factor two accounts for ordered pairs. The scalar argument also proves
finiteness, so the real supremum has its intended meaning.

Integrating the orbital Gram matrix over each cube gives positive matrix
weights adding up to at most the identity. Their trace products reproduce
the spin sum exactly on pairs of cubes. In a common eigenbasis each channel
satisfies the scalar bound. Spreading the residual matrix over arbitrarily
many sites leaves only noncommuting resolutions of the identity in H2. -/

/-- The weak Sobolev embedding on three-dimensional Euclidean space at
    the intermediate exponent 8/3, for a single complex-valued function. -/
def H1 : Prop :=
  ∀ (f : E3 → ℂ) (g : Fin 3 → E3 → ℂ), MemLp f 2 →
    (∀ a, MemLp (g a) 2) → IsWeakGrad f g → MemLp f (8 / 3)

/-- A discrete scalar-to-matrix comparison. Both tests use finite
    subsets of the same integer lattice and the same fixed weights.
    The matrix weights sum to the identity, with a noncommuting pair.
    There are no orbitals, integrals or unknown constants in this step. -/
def H2 : Prop :=
  let c := fun z : Fin 3 → ℤ => (WithLp.toLp 2 (fun j => (z j : ℝ)) : E3)
  let W := fun i j => if i = j then (0 : ℝ) else (dist (c i) (c j) + 4)⁻¹
  ∀ B : ℝ, 0 ≤ B →
    (∀ (T : Finset (Fin 3 → ℤ)) (q : (Fin 3 → ℤ) → ℝ),
      (∀ i ∈ T, 0 ≤ q i) → (∑ i ∈ T, q i) = 1 →
      (∑ i ∈ T, ∑ j ∈ T, W i j * (q i * q j)) ≤ B * ∑ i ∈ T, q i ^ (4 / 3 : ℝ)) →
    ∀ (N : ℕ) (S : Finset (Fin 3 → ℤ)) (A : (Fin 3 → ℤ) → Matrix (Fin N) (Fin N) ℂ),
      (∀ i ∈ S, (A i).PosSemidef) → (∑ i ∈ S, A i) = 1 →
      (∃ i ∈ S, ∃ j ∈ S, A i * A j ≠ A j * A i) →
      (∑ i ∈ S, ∑ j ∈ S, W i j * (Matrix.trace (A i * A j)).re) ≤
        B * ∑ i ∈ S, (Matrix.trace (A i)).re ^ (4 / 3 : ℝ)

/-- A scale-free pointwise Young inequality. -/
lemma cubic_young {p q t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (ht : 0 ≤ t) :
    t * (p * q) ≤ p ^ (4 / 3 : ℝ) * q ^ (4 / 3 : ℝ) +
      t ^ 2 * (p ^ (4 / 3 : ℝ) + q ^ (4 / 3 : ℝ)) := by
  let x := p ^ (1 / 3 : ℝ)
  let y := q ^ (1 / 3 : ℝ)
  have he (z : ℝ) (hz : 0 ≤ z) :
      z ^ (4 / 3 : ℝ) = (z ^ (1 / 3 : ℝ)) ^ 4 ∧ (z ^ (1 / 3 : ℝ)) ^ 3 = z := by
    rw [← Real.rpow_mul_natCast hz, ← Real.rpow_mul_natCast hz]
    norm_num
  obtain ⟨hx, hx'⟩ := he p hp
  obtain ⟨hy, hy'⟩ := he q hq
  rw [hx, hy]
  conv_lhs => rw [← show x ^ 3 = p from hx', ← show y ^ 3 = q from hy']
  change t * (x ^ 3 * y ^ 3) ≤ x ^ 4 * y ^ 4 + t ^ 2 * (x ^ 4 + y ^ 4)
  nlinarith only [sq_nonneg (x ^ 2 * y ^ 2 - t * x * y),
    mul_nonneg (sq_nonneg t) (sq_nonneg (x ^ 2 - y ^ 2)),
    sq_nonneg (t * x * y), mul_nonneg ht (show 0 ≤ x ^ 3 * y ^ 3 by positivity)]

lemma kernel_integrable :
    Integrable ((ball (0 : E3) 1).indicator (fun x => (‖x‖ ^ 2)⁻¹)) := by
  apply (integrable_indicator_iff measurableSet_ball).2
  refine integrableOn_ball_of_norm_le_rpow (C := (1 : ℝ)) (α := (2 : ℝ))
    (by simp [E3]) (by norm_num [E3]) ?_ ?_
  · refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_mul,
      Real.rpow_neg (norm_nonneg _), Real.rpow_two]
  · exact Measurable.aestronglyMeasurable (by fun_prop)

/-- Split at distance 1/a. The singular part is controlled by the
    integrable inverse square kernel on a three-dimensional ball. -/
lemma split_bound {p q a : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : 0 < a) (z : E3) :
    let w := (ball (0 : E3) 1).indicator (fun x => (‖x‖ ^ 2)⁻¹)
    a * (p * q / ‖z‖) ≤ a ^ 2 * (p * q) + p ^ (4 / 3 : ℝ) * q ^ (4 / 3 : ℝ) +
      a ^ 4 * (p ^ (4 / 3 : ℝ) * w (a • z) + q ^ (4 / 3 : ℝ) * w (a • z)) := by
  intro w
  by_cases h : a • z ∈ ball (0 : E3) 1
  · unfold w
    rw [Set.indicator_of_mem h, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    have hs : a ^ 4 * ((a * ‖z‖) ^ 2)⁻¹ = (a / ‖z‖) ^ 2 := by
      rw [mul_pow, mul_inv, ← mul_assoc, show a ^ 4 * (a ^ 2)⁻¹ = a ^ 2 by field_simp,
        div_pow, div_eq_mul_inv]
    have hy := cubic_young hp hq (div_nonneg ha.le (norm_nonneg z))
    rw [← hs] at hy
    rw [div_eq_mul_inv a] at hy
    rw [div_eq_mul_inv]
    linarith only [hy, mul_nonneg (sq_nonneg a) (mul_nonneg hp hq)]
  · unfold w
    rw [Set.indicator_of_notMem h, mul_zero, mul_zero, add_zero, mul_zero, add_zero]
    have ho : 1 ≤ a * ‖z‖ := by
      simpa only [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ha,
        not_lt] using h
    have hn : 0 < ‖z‖ := pos_of_mul_pos_right (zero_lt_one.trans_le ho) ha.le
    apply le_add_of_le_of_nonneg _ (by positivity)
    rw [sq, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ha.le
    rw [div_le_iff₀ hn]
    nlinarith only [mul_le_mul_of_nonneg_right ho (mul_nonneg hp hq)]

/-- Coulomb integrability and an explicit estimate valid at every
    positive splitting parameter. Scaling the singular majorant is
    what gives the same power of the density on both sides. -/
lemma coulomb_bound {ρ : E3 → ℝ} (hn : ∀ x, 0 ≤ ρ x)
    (hm : Integrable ρ) (hp : Integrable (fun x => ρ x ^ (4 / 3 : ℝ)))
    (a : ℝ) (ha : 0 < a) :
    let w := (ball (0 : E3) 1).indicator (fun x => (‖x‖ ^ 2)⁻¹)
    let P := fun x => ρ x ^ (4 / 3 : ℝ)
    Integrable (fun z : E3 × E3 => ρ z.1 * ρ z.2 / dist z.1 z.2) (volume.prod volume) ∧
      a * (∫ x, ∫ y, ρ x * ρ y / dist x y) ≤
        a ^ 2 * (∫ x, ρ x) ^ 2 + (∫ x, P x) ^ 2 + 2 * a * (∫ x, P x) * ∫ x, w x := by
  intro w P
  let W := fun z => w (a • z)
  have hW : Integrable W := kernel_integrable.comp_smul ha.ne'
  have hev (x : E3) : W (-x) = W x := by
    simp [W, w, Set.indicator, mem_ball]
  let G := fun z : E3 × E3 => P z.1 * W (z.2 - z.1)
  have hG : Integrable G (volume.prod volume) :=
    ((measurePreserving_prod_sub volume volume).integrable_comp
      (hp.mul_prod hW).aestronglyMeasurable).2 (hp.mul_prod hW)
  have hg : (∫ z, G z ∂volume.prod volume) = (∫ x, P x) * ((a ^ 3)⁻¹ * ∫ x, w x) := by
    rw [integral_prod _ hG]
    unfold G
    simp_rw [integral_const_mul, integral_sub_right_eq_self W]
    rw [integral_mul_const]
    have hw : (∫ x, W x) = (a ^ 3)⁻¹ * ∫ x, w x := by
      simpa only [W, E3, finrank_euclideanSpace_fin, smul_eq_mul] using
        Measure.integral_comp_smul_of_nonneg volume w a (hR := ha.le)
    rw [hw]
  let F := fun z : E3 × E3 => ρ z.1 * ρ z.2 / dist z.1 z.2
  let B := fun z : E3 × E3 => a ^ 2 * (ρ z.1 * ρ z.2) + P z.1 * P z.2 +
    a ^ 4 * (G z + G z.swap)
  have hB : Integrable B (volume.prod volume) :=
    (((hm.mul_prod hm).const_mul (a ^ 2)).add (hp.mul_prod hp)).add
      ((hG.add hG.swap).const_mul (a ^ 4))
  have hle (z : E3 × E3) : a * F z ≤ B z := by
    unfold F B G
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [dist_comm, dist_eq_norm, ← hev (z.1 - z.2), neg_sub]
    exact split_bound (hn z.1) (hn z.2) ha (z.2 - z.1)
  have hF : Integrable F (volume.prod volume) := by
    refine (hB.const_mul a⁻¹).mono' ?_ (Eventually.of_forall fun z => ?_)
    · exact (((hm.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
        (hm.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).div
        (measurable_fst.dist measurable_snd).aemeasurable).aestronglyMeasurable
    · have hn' : 0 ≤ F z := div_nonneg (mul_nonneg (hn _) (hn _)) dist_nonneg
      rw [Real.norm_eq_abs, abs_of_nonneg hn']
      exact (le_inv_mul_iff₀ ha).2 (hle z)
  refine ⟨hF, ?_⟩
  have hi := integral_mono (hF.const_mul a) hB hle
  rw [integral_const_mul, integral_prod _ hF] at hi
  have he : (∫ z, B z ∂volume.prod volume) =
      a ^ 2 * (∫ x, ρ x) ^ 2 + (∫ x, P x) ^ 2 + 2 * a * (∫ x, P x) * ∫ x, w x := by
    unfold B
    have hpp : Integrable P := hp
    have hsum := integral_add (((hm.mul_prod hm).const_mul (a ^ 2)).add (hpp.mul_prod hpp))
      ((hG.add hG.swap).const_mul (a ^ 4))
    simp only [Pi.add_apply, Function.comp_apply] at hsum
    have hsym : Integrable (fun z : E3 × E3 => G z.swap) (volume.prod volume) := hG.swap
    rw [hsum, integral_add ((hm.mul_prod hm).const_mul (a ^ 2)) (hpp.mul_prod hpp),
      integral_const_mul, integral_prod_mul, integral_prod_mul, integral_const_mul,
      integral_add hG hsym, integral_prod_swap, hg]
    field_simp
    ring
  exact hi.trans_eq he

lemma power_integrable {ρ : E3 → ℝ} (hn : ∀ x, 0 ≤ ρ x) (hp : MemLp ρ (4 / 3)) :
    Integrable (fun x => ρ x ^ (4 / 3 : ℝ)) := by
  have h := hp.integrable_norm_rpow (by norm_num) (ENNReal.div_ne_top (by norm_num) (by norm_num))
  simpa [Real.norm_eq_abs, abs_of_nonneg (hn _), ENNReal.toReal_div] using h

/-- Finiteness is essential to use the real supremum in the definition
    of the one-electron constant. No numerical estimate is needed. -/
lemma ratios_bounded :
    BddAbove {r : ℝ | ∃ ρ : E3 → ℝ, (∀ x, 0 ≤ ρ x) ∧ Integrable ρ ∧ (∫ x, ρ x) = 1 ∧
      MemLp ρ (4 / 3) ∧ r = hartree ρ / ∫ x, ρ x ^ (4 / 3 : ℝ)} := by
  let w := (ball (0 : E3) 1).indicator (fun x => (‖x‖ ^ 2)⁻¹)
  refine ⟨1 + ∫ x, w x, ?_⟩
  rintro _ ⟨ρ, hn, hm, hu, hp, rfl⟩
  let a := ∫ x, ρ x ^ (4 / 3 : ℝ)
  have hi := power_integrable hn hp
  have ha : 0 < a := by
    have h0 : 0 ≤ fun x => ρ x ^ (4 / 3 : ℝ) := fun x => Real.rpow_nonneg (hn x) _
    apply lt_of_le_of_ne (integral_nonneg h0)
    intro h
    have hh := (integral_eq_zero_iff_of_nonneg h0 hi).1 h.symm
    have he : ρ =ᵐ[volume] 0 := by
      filter_upwards [hh] with x hx
      exact (Real.rpow_eq_zero (hn x) (by norm_num : (4 / 3 : ℝ) ≠ 0)).1 hx
    rw [integral_congr_ae he] at hu
    simp at hu
  have hb := (coulomb_bound hn hm hi a ha).2
  rw [hu] at hb
  change a * (∫ x, ∫ y, ρ x * ρ y / dist x y) ≤ a ^ 2 * 1 ^ 2 + a ^ 2 +
    2 * a * a * ∫ x, w x at hb
  change hartree ρ / a ≤ _
  rw [div_le_iff₀ ha]
  apply le_of_mul_le_mul_left _ ha
  unfold hartree
  linarith only [hb]

lemma one_lower {ρ : E3 → ℝ} (hn : ∀ x, 0 ≤ ρ x) (hm : Integrable ρ)
    (hu : (∫ x, ρ x) = 1) (hp : MemLp ρ (4 / 3)) :
    hartree ρ / (∫ x, ρ x ^ (4 / 3 : ℝ)) ≤ C₁ :=
  le_csSup ratios_bounded ⟨ρ, hn, hm, hu, hp, rfl⟩

lemma constant_nonneg : 0 ≤ C₁ := by
  apply Real.sSup_nonneg
  rintro _ ⟨ρ, hn, _, _, _, rfl⟩
  exact div_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun x =>
    integral_nonneg fun y => div_nonneg (mul_nonneg (hn x) (hn y)) dist_nonneg))
      (integral_nonneg fun x => Real.rpow_nonneg (hn x) _)

/-- Half-open cubes indexed by the integer lattice. -/
lemma cube_measure (a : ℝ) (ha : 0 < a) (z : Fin 3 → ℤ) :
    let S := {x : E3 | (fun j => ⌊a * x j⌋) = z}
    MeasurableSet S ∧ volume S = ENNReal.ofReal ((a ^ 3)⁻¹) := by
  intro S
  let I := fun j => Set.Ico ((z j : ℝ) / a) (((z j : ℝ) + 1) / a)
  have he : S = WithLp.ofLp ⁻¹' (Set.univ.pi I) := by
    ext x
    simp only [S, Set.mem_ofPred_eq, funext_iff, Int.floor_eq_iff, Set.mem_preimage,
      Set.mem_univ_pi, I, Set.mem_Ico, div_le_iff₀ ha, lt_div_iff₀ ha]
    simp only [mul_comm a]
  rw [he]
  have hi : MeasurableSet (Set.univ.pi I) := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have mp := PiLp.volume_preserving_ofLp (Fin 3)
  refine ⟨hi.preimage mp.measurable, ?_⟩
  rw [mp.measure_preimage hi.nullMeasurableSet, volume_pi_pi]
  have hs (j : Fin 3) : volume (I j) = ENNReal.ofReal a⁻¹ := by
    rw [Real.volume_Ico]
    congr 1
    ring
  simp only [hs, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← inv_pow]
  rw [← ENNReal.ofReal_pow (by positivity), inv_pow]

lemma cube_error (x : E3) :
    dist x (WithLp.toLp 2 (fun j => (⌊x j⌋ : ℝ)) : E3) ≤ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sqrt_le_iff]
  refine ⟨by norm_num, le_trans (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) ?_) ?_⟩
  · intro j _
    change dist (x j) (⌊x j⌋ : ℝ) ^ 2 ≤ _
    rw [Real.dist_eq, sq_abs]
    nlinarith [Int.floor_le (x j), Int.lt_floor_add_one (x j)]
  · norm_num

lemma scaled_dist (a : ℝ) (ha : 0 < a) (x y : E3) :
    let g := fun x : E3 => fun j => ⌊a * x j⌋
    let c := fun z : Fin 3 → ℤ => (WithLp.toLp 2 (fun j => (z j : ℝ)) : E3)
    a * dist x y ≤ dist (c (g x)) (c (g y)) + 4 ∧
    dist (c (g x)) (c (g y)) ≤ a * dist x y + 4 := by
  intro g c
  have hx : dist (a • x) (c (g x)) ≤ 2 := cube_error (a • x)
  have hy : dist (a • y) (c (g y)) ≤ 2 := cube_error (a • y)
  have hd : dist (a • x) (a • y) = a * dist x y := by
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ha, dist_eq_norm]
  have h₁ := dist_triangle4 (a • x) (c (g x)) (c (g y)) (a • y)
  have h₂ := dist_triangle4 (c (g x)) (a • x) (a • y) (c (g y))
  rw [dist_comm (c (g y))] at h₁
  rw [dist_comm (c (g x)) (a • x)] at h₂
  constructor <;> linarith

/-- Omitting pairs within a cube keeps the lower approximation valid
    even on the diagonal, where Lean evaluates the reciprocal to zero. -/
lemma weight_le (a : ℝ) (ha : 0 < a) (S : Finset (Fin 3 → ℤ)) (x y : E3) :
    let g := fun x : E3 => fun j => ⌊a * x j⌋
    let c := fun z : Fin 3 → ℤ => (WithLp.toLp 2 (fun j => (z j : ℝ)) : E3)
    let W := fun i j => if i = j then (0 : ℝ) else (dist (c i) (c j) + 4)⁻¹
    let K := if g x ∈ S ∧ g y ∈ S then a * W (g x) (g y) else 0
    0 ≤ K ∧ K ≤ (dist x y)⁻¹ := by
  intro g c W K
  unfold K W
  split
  · split
    · simp only [mul_zero]
      exact ⟨le_rfl, by positivity⟩
    · next hne =>
      have hxy : x ≠ y := fun h => hne (congrArg g h)
      have hd := dist_pos.mpr hxy
      refine ⟨by positivity, ?_⟩
      rw [← div_eq_mul_inv, ← one_div (dist x y), div_le_div_iff₀ (by positivity) hd, one_mul]
      exact (scaled_dist a ha x y).1
  · exact ⟨le_rfl, by positivity⟩

lemma eventually_in_grid (x : E3) :
    ∀ᶠ n : ℕ in atTop, (fun j => ⌊(n : ℝ) * x j⌋) ∈
      Finset.Icc (fun _ : Fin 3 => -((n : ℤ) ^ 2)) (fun _ => (n : ℤ) ^ 2) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖x‖)] with n hn
  have hb (j : Fin 3) : |(n : ℝ) * x j| ≤ (n : ℝ) ^ 2 := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), sq]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le x j).trans hn
  rw [Finset.mem_Icc]
  constructor
  · intro j
    apply Int.le_floor.mpr
    push_cast
    exact (abs_le.mp (hb j)).1
  · intro j
    rw [← Int.lt_add_one_iff, Int.floor_lt]
    push_cast
    exact lt_add_of_le_of_pos (abs_le.mp (hb j)).2 zero_lt_one

lemma weight_limit (x y : E3) :
    let g := fun (n : ℕ) (x : E3) => fun j => ⌊(n : ℝ) * x j⌋
    let c := fun z : Fin 3 → ℤ => (WithLp.toLp 2 (fun j => (z j : ℝ)) : E3)
    let W := fun i j => if i = j then (0 : ℝ) else (dist (c i) (c j) + 4)⁻¹
    let S := fun n : ℕ => Finset.Icc (fun _ : Fin 3 => -((n : ℤ) ^ 2)) (fun _ => (n : ℤ) ^ 2)
    Tendsto (fun n => if g n x ∈ S n ∧ g n y ∈ S n then
      (n : ℝ) * W (g n x) (g n y) else 0) atTop (𝓝 (dist x y)⁻¹) := by
  intro g c W S
  by_cases he : x = y
  · subst y
    simp [W]
  have hd := dist_pos.mpr he
  have hz : Tendsto (fun n : ℕ => 8 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => (dist x y + 8 / (n : ℝ))⁻¹)
      atTop (𝓝 (dist x y)⁻¹) := by
    simpa only [add_zero] using (hz.const_add (dist x y)).inv₀ (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_in_grid x, eventually_in_grid y, eventually_gt_atTop 0,
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (4 / dist x y))]
      with n hx hy hn hn'
    have hp : 0 < (n : ℝ) := by exact_mod_cast hn
    have he' : g n x ≠ g n y := by
      intro hh
      have hs : (n : ℝ) * dist x y ≤ dist (c (g n x)) (c (g n y)) + 4 :=
        (scaled_dist n hp x y).1
      rw [hh, dist_self, zero_add] at hs
      exact (not_lt.mpr hs) ((div_lt_iff₀ hd).mp hn')
    rw [if_pos ⟨hx, hy⟩]
    unfold W
    rw [if_neg he', ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity),
      one_mul, mul_add, mul_div_cancel₀ _ hp.ne']
    have hs : dist (c (g n x)) (c (g n y)) ≤ (n : ℝ) * dist x y + 4 :=
      (scaled_dist n hp x y).2
    linarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (weight_le n (by exact_mod_cast hn) (S n) x y).2

/-- Integrate a kernel that only sees the two labels, with interactions
    outside the chosen finite set discarded. -/
lemma cell_integral {ι : Type} [DecidableEq ι] (g : E3 → ι)
    (hg : ∀ i, MeasurableSet {x | g x = i}) (S : Finset ι)
    (W : ι → ι → ℝ) (F : E3 × E3 → ℝ) (hF : Integrable F (volume.prod volume)) :
    let K := fun z : E3 × E3 =>
      if g z.1 ∈ S ∧ g z.2 ∈ S then W (g z.1) (g z.2) else 0
    Integrable (fun z => K z * F z) (volume.prod volume) ∧
      (∫ z, K z * F z ∂volume.prod volume) =
        ∑ i ∈ S, ∑ j ∈ S, W i j *
          ∫ z in {x | g x = i} ×ˢ {y | g y = j}, F z ∂volume.prod volume := by
  intro K
  classical
  let G := fun i j => ({x | g x = i} ×ˢ {y | g y = j}).indicator (fun z => W i j * F z)
  have hG (i j : ι) : Integrable (G i j) (volume.prod volume) :=
    (hF.const_mul _).indicator ((hg i).prod (hg j))
  have he : (fun z => K z * F z) = fun z => ∑ i ∈ S, ∑ j ∈ S, G i j z := by
    funext z
    have hh (i j : ι) : G i j z =
        if g z.1 = i then (if g z.2 = j then W i j * F z else 0) else 0 := by
      simp [G, Set.indicator, ite_and]
    simp only [hh, ← Finset.ite_sum_zero, Finset.sum_ite_eq]
    simp [K, ite_and]
  have hr (i : ι) := integrable_finsetSum S fun j _ => hG i j
  rw [he]
  refine ⟨integrable_finsetSum S (fun i _ => hr i), ?_⟩
  rw [integral_finsetSum S (fun i _ => hr i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum S (fun j _ => hG i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold G
  rw [integral_indicator ((hg i).prod (hg j)), integral_const_mul]

/-- A scalar weight on a finite lattice becomes a constant density
    in each unit cube, with no change of mass or power integral. -/
lemma unit_step (T : Finset (Fin 3 → ℤ)) (q : (Fin 3 → ℤ) → ℝ) :
    let g := fun x : E3 => fun j => ⌊(1 : ℝ) * x j⌋
    let ρ := fun x => if g x ∈ T then q (g x) else 0
    Integrable ρ ∧ MemLp ρ (4 / 3) ∧ (∫ x, ρ x) = ∑ i ∈ T, q i ∧
      ∀ i ∈ T, (∫ x in {x | g x = i}, ρ x) = q i := by
  intro g ρ
  let C := fun i => {x | g x = i}
  have hC (i) : MeasurableSet (C i) ∧ volume (C i) = 1 := by
    simpa only [C, g, one_pow, inv_one, ENNReal.ofReal_one] using cube_measure 1 one_pos i
  let H := fun i => (C i).indicator (fun _ => q i)
  have hc (p : ℝ≥0∞) (i) : MemLp (H i) p :=
    memLp_indicator_const p (hC i).1 _ (Or.inr (by rw [(hC i).2]; simp))
  have he : ρ = fun x => ∑ i ∈ T, H i x := by
    funext x
    have hi (i) : H i x = if g x = i then q i else 0 := by simp [H, C, Set.indicator]
    simp only [hi, Finset.sum_ite_eq]
    rfl
  have hu (i) : (∫ _x in C i, q i) = q i := by
    rw [setIntegral_const, Measure.real, (hC i).2, ENNReal.toReal_one, one_smul]
  have hh (p : ℝ≥0∞) : MemLp ρ p := by
    rw [he]
    exact memLp_finsetSum T fun i _ => hc p i
  refine ⟨memLp_one_iff_integrable.mp (hh 1), hh _, ?_, ?_⟩
  · rw [he, integral_finsetSum T (fun i _ => memLp_one_iff_integrable.mp (hc 1 i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold H
    rw [integral_indicator (hC i).1, hu]
  · intro i hi
    refine Eq.trans ?_ (hu i)
    apply setIntegral_congr_fun (hC i).1
    intro x hx
    change g x = i at hx
    simp only [ρ, hx, if_pos hi]

lemma scalar_grid (T : Finset (Fin 3 → ℤ)) (q : (Fin 3 → ℤ) → ℝ)
    (hq : ∀ i ∈ T, 0 ≤ q i) (ht : (∑ i ∈ T, q i) = 1) :
    let c := fun z : Fin 3 → ℤ => (WithLp.toLp 2 (fun j => (z j : ℝ)) : E3)
    let W := fun i j => if i = j then (0 : ℝ) else (dist (c i) (c j) + 4)⁻¹
    (∑ i ∈ T, ∑ j ∈ T, W i j * (q i * q j)) ≤ 2 * C₁ * ∑ i ∈ T, q i ^ (4 / 3 : ℝ) := by
  intro c W
  let g := fun x : E3 => fun j => ⌊(1 : ℝ) * x j⌋
  let ρ := fun x => if g x ∈ T then q (g x) else 0
  obtain ⟨hm, hp, hmass, hcell⟩ := unit_step T q
  have hn (x) : 0 ≤ ρ x := by unfold ρ; split; exact hq _ ‹_›; exact le_rfl
  have hu : (∫ x, ρ x) = 1 := hmass.trans ht
  have hi := power_integrable hn hp
  have hs : (∫ x, ρ x ^ (4 / 3 : ℝ)) = ∑ i ∈ T, q i ^ (4 / 3 : ℝ) := by
    refine Eq.trans ?_ (unit_step T (fun i => q i ^ (4 / 3 : ℝ))).2.2.1
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    change ρ x ^ (4 / 3 : ℝ) = if g x ∈ T then q (g x) ^ (4 / 3 : ℝ) else 0
    unfold ρ
    split <;> simp [Real.zero_rpow (by norm_num : (4 / 3 : ℝ) ≠ 0)]
  have hb := one_lower hn hm hu hp
  rw [hs] at hb
  have hpos : 0 < ∑ i ∈ T, q i ^ (4 / 3 : ℝ) := by
    have hex : ∃ i ∈ T, 0 < q i := by
      by_contra! h
      exact zero_lt_one.not_ge (ht ▸ Finset.sum_nonpos h : (1 : ℝ) ≤ 0)
    obtain ⟨i, hi', hq'⟩ := hex
    exact Finset.sum_pos' (fun j hj => Real.rpow_nonneg (hq j hj) _)
      ⟨i, hi', Real.rpow_pos_of_pos hq' _⟩
  have hb' := (div_le_iff₀ hpos).1 hb
  let F := fun z : E3 × E3 => ρ z.1 * ρ z.2
  let K := fun z : E3 × E3 => if g z.1 ∈ T ∧ g z.2 ∈ T then W (g z.1) (g z.2) else 0
  have hg (i) : MeasurableSet {x | g x = i} := (cube_measure 1 one_pos i).1
  obtain ⟨hK, he⟩ := cell_integral g hg T W F (hm.mul_prod hm)
  have hh := (coulomb_bound hn hm hi 1 one_pos).1
  calc
    _ = ∫ z, K z * F z ∂volume.prod volume := by
      refine Eq.trans ?_ he.symm
      refine Finset.sum_congr rfl fun i hi' => Finset.sum_congr rfl fun j hj => ?_
      rw [← hcell i hi', ← hcell j hj]
      exact congrArg (W i j * ·) (setIntegral_prod_mul ρ ρ _ _).symm
    _ ≤ ∫ z : E3 × E3, ρ z.1 * ρ z.2 / dist z.1 z.2 ∂volume.prod volume := by
      refine integral_mono hK hh fun z => ?_
      have hle : K z ≤ (dist z.1 z.2)⁻¹ := by
        simpa only [K, W, c, g, one_mul] using (weight_le 1 one_pos T z.1 z.2).2
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right hle (mul_nonneg (hn _) (hn _))
    _ ≤ _ := by
      rw [integral_prod _ hh]
      unfold hartree at hb'
      linarith only [hb']

lemma cell_jensen {a : ℝ} (ha : 0 < a) {s : Set E3}
    (hs : volume s = ENNReal.ofReal ((a ^ 3)⁻¹))
    {ρ : E3 → ℝ} (hn : ∀ x, 0 ≤ ρ x) (hm : Integrable ρ)
    (hp : Integrable (fun x => ρ x ^ (4 / 3 : ℝ))) :
    a * (∫ x in s, ρ x) ^ (4 / 3 : ℝ) ≤ ∫ x in s, ρ x ^ (4 / 3 : ℝ) := by
  have hfin : volume s ≠ ∞ := hs ▸ ENNReal.ofReal_ne_top
  have hpos : 0 < volume s := by rw [hs, ENNReal.ofReal_pos]; positivity
  let : IsFiniteMeasure (volume.restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin.lt_top⟩
  let : NeZero (volume.restrict s) := ⟨by
    intro h
    have hh := Measure.restrict_apply_univ (μ := volume) (s := s)
    rw [h, Measure.coe_zero, Pi.zero_apply] at hh
    exact hpos.ne hh⟩
  have hh := (convexOn_rpow (by norm_num : (1 : ℝ) ≤ 4 / 3)).map_average_le
    (by fun_prop (disch := norm_num)) isClosed_Ici
    (Eventually.of_forall fun x => hn x) (hm.restrict (s := s)) hp.restrict
  have he : volume.real s = (a ^ 3)⁻¹ := by
    rw [Measure.real, hs, ENNReal.toReal_ofReal (by positivity)]
  have hr : (a ^ 3) ^ (4 / 3 : ℝ) = a ^ 4 := by
    rw [← Real.rpow_natCast_mul ha.le, show (↑(3 : ℕ) : ℝ) * (4 / 3) = (↑(4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  rw [setAverage_eq, setAverage_eq, he, inv_inv, smul_eq_mul, smul_eq_mul,
    Real.mul_rpow (by positivity) (integral_nonneg hn), hr] at hh
  apply le_of_mul_le_mul_left _ (show 0 < a ^ 3 by positivity)
  simpa only [← mul_assoc, ← pow_succ] using hh

lemma grid_jensen {a : ℝ} (ha : 0 < a) (S : Finset (Fin 3 → ℤ))
    {ρ : E3 → ℝ} (hn : ∀ x, 0 ≤ ρ x) (hm : Integrable ρ)
    (hp : Integrable (fun x => ρ x ^ (4 / 3 : ℝ))) :
    let g := fun x : E3 => fun j => ⌊a * x j⌋
    a * (∑ i ∈ S, (∫ x in {x | g x = i}, ρ x) ^ (4 / 3 : ℝ)) ≤
      ∫ x, ρ x ^ (4 / 3 : ℝ) := by
  intro g
  let C := fun i => {x | g x = i}
  have hd : (S : Set (Fin 3 → ℤ)).Pairwise (fun i j => Disjoint (C i) (C j)) := by
    intro i _ j _ hij
    exact Set.disjoint_left.2 fun x hi hj => hij ((show g x = i from hi).symm.trans hj)
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun i _ => cell_jensen ha (cube_measure a ha i).2 hn hm hp)).trans ?_
  rw [← integral_biUnion_finset S (s := C) (fun i _ => (cube_measure a ha i).1)
    hd (fun _ _ => hp.integrableOn)]
  exact setIntegral_le_integral hp (Eventually.of_forall fun x => Real.rpow_nonneg (hn x) _)

/-- A uniform finite lattice estimate transfers with exactly the
    same constant. This works for both the scalar and spin kernels. -/
lemma lattice_transfer (F : E3 × E3 → ℝ) (ρ : E3 → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hn : ∀ x, 0 ≤ ρ x) (hm : Integrable ρ)
    (hp : Integrable (fun x => ρ x ^ (4 / 3 : ℝ)))
    (hf : ∀ z, 0 ≤ F z) (hi : Integrable F (volume.prod volume))
    (hd : Integrable (fun z => F z / dist z.1 z.2) (volume.prod volume))
    (hl : let c := fun z : Fin 3 → ℤ => (WithLp.toLp 2 (fun j => (z j : ℝ)) : E3)
          let W := fun i j => if i = j then (0 : ℝ) else (dist (c i) (c j) + 4)⁻¹
          ∀ (a : ℝ), 0 < a → ∀ S : Finset (Fin 3 → ℤ),
            let C := fun i => {x : E3 | (fun j => ⌊a * x j⌋) = i}
            (∑ i ∈ S, ∑ j ∈ S, W i j * ∫ z in C i ×ˢ C j, F z ∂volume.prod volume) ≤
              B * ∑ i ∈ S, (∫ x in C i, ρ x) ^ (4 / 3 : ℝ)) :
    (∫ z, F z / dist z.1 z.2 ∂volume.prod volume) ≤ B * ∫ x, ρ x ^ (4 / 3 : ℝ) := by
  let g := fun (n : ℕ) (x : E3) => fun j => ⌊(n : ℝ) * x j⌋
  let c := fun z : Fin 3 → ℤ => (WithLp.toLp 2 (fun j => (z j : ℝ)) : E3)
  let W := fun i j => if i = j then (0 : ℝ) else (dist (c i) (c j) + 4)⁻¹
  let S := fun n : ℕ => Finset.Icc (fun _ : Fin 3 => -((n : ℤ) ^ 2)) (fun _ => (n : ℤ) ^ 2)
  let K := fun n (z : E3 × E3) => if g n z.1 ∈ S n ∧ g n z.2 ∈ S n then
    (n : ℝ) * W (g n z.1) (g n z.2) else 0
  let D := fun z : E3 × E3 => F z / dist z.1 z.2
  have hh (n : ℕ) (ha : 0 < (n : ℝ)) := cell_integral (g n)
    (fun i => (cube_measure n ha i).1) (S n) (fun i j => (n : ℝ) * W i j) F hi
  have he : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop 0)
  have ht : Tendsto (fun n => ∫ z, K n z * F z ∂volume.prod volume) atTop
      (𝓝 (∫ z, D z ∂volume.prod volume)) := by
    refine tendsto_integral_filter_of_dominated_convergence D ?_ ?_ hd ?_
    · exact he.mono fun n ha => (hh n ha).1.aestronglyMeasurable
    · filter_upwards [he] with n ha
      refine Eventually.of_forall fun z => ?_
      have hk : 0 ≤ K n z ∧ K n z ≤ (dist z.1 z.2)⁻¹ := weight_le n ha (S n) z.1 z.2
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk.1 (hf z))]
      exact (mul_le_mul_of_nonneg_right hk.2 (hf z)).trans_eq (div_eq_inv_mul _ _).symm
    · refine Eventually.of_forall fun z => ?_
      unfold D
      rw [div_eq_inv_mul]
      exact (weight_limit z.1 z.2).mul_const (F z)
  apply le_of_tendsto ht
  filter_upwards [he] with n ha
  refine (hh n ha).2.trans_le ?_
  simp only [mul_assoc, ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (hl n ha (S n)) ha.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (grid_jensen ha (S n) hn hm hp) hB

lemma subprobability_test {ι : Type} (W : ι → ι → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (ht : ∀ (T : Finset ι) (q : ι → ℝ), (∀ i ∈ T, 0 ≤ q i) → (∑ i ∈ T, q i) = 1 →
      (∑ i ∈ T, ∑ j ∈ T, W i j * (q i * q j)) ≤ B * ∑ i ∈ T, q i ^ (4 / 3 : ℝ))
    (S : Finset ι) (p : ι → ℝ) (hn : ∀ i, 0 ≤ p i) (hm : (∑ i ∈ S, p i) ≤ 1) :
    (∑ i ∈ S, ∑ j ∈ S, W i j * (p i * p j)) ≤ B * ∑ i ∈ S, p i ^ (4 / 3 : ℝ) := by
  let a := ∑ i ∈ S, p i
  have ha : 0 ≤ a := Finset.sum_nonneg fun _ _ => hn _
  rcases ha.eq_or_lt with h | h
  · have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp
      (show (∑ i ∈ S, p i) = 0 from h.symm)
    apply le_trans (b := 0) _ (mul_nonneg hB (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hn i) _))
    exact Finset.sum_nonpos fun i hi => by simp [hzero i hi]
  let q := fun i => p i / a
  have hq (i) : 0 ≤ q i := div_nonneg (hn i) ha
  have hs : (∑ i ∈ S, q i) = 1 := by
    unfold q
    rw [← Finset.sum_div]
    exact div_self h.ne'
  have he (i) : p i = a * q i := (mul_div_cancel₀ _ h.ne').symm
  have hh : a ^ 2 ≤ a ^ (4 / 3 : ℝ) := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge h hm (by norm_num)
  calc
    _ = a ^ 2 * (∑ i ∈ S, ∑ j ∈ S, W i j * (q i * q j)) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [he i, he j]
      ring
    _ ≤ a ^ 2 * (B * ∑ i ∈ S, q i ^ (4 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_left (ht S q (fun i _ => hq i) hs) (sq_nonneg _)
    _ ≤ a ^ (4 / 3 : ℝ) * (B * ∑ i ∈ S, q i ^ (4 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_right hh
        (mul_nonneg hB (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hq i) _))
    _ = _ := by
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Real.mul_rpow ha (hq i), ← he i]

/-- There is no loss in the scalar benchmark. The least admissible
    lattice constant is exactly twice the one-electron constant, since
    the finite sums count ordered pairs without the Hartree half. -/
lemma scalar_sharp (B : ℝ) (hB : 0 ≤ B) :
    let c := fun z : Fin 3 → ℤ => (WithLp.toLp 2 (fun j => (z j : ℝ)) : E3)
    let W := fun i j => if i = j then (0 : ℝ) else (dist (c i) (c j) + 4)⁻¹
    (∀ (T : Finset (Fin 3 → ℤ)) (q : (Fin 3 → ℤ) → ℝ),
      (∀ i ∈ T, 0 ≤ q i) → (∑ i ∈ T, q i) = 1 →
      (∑ i ∈ T, ∑ j ∈ T, W i j * (q i * q j)) ≤ B * ∑ i ∈ T, q i ^ (4 / 3 : ℝ)) ↔
      2 * C₁ ≤ B := by
  intro c W
  constructor
  · intro hs
    rw [mul_comm, ← le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨ρ, hn, hm, hu, hp, rfl⟩
    have hi := power_integrable hn hp
    have hd := (coulomb_bound hn hm hi 1 one_pos).1
    let F := fun z : E3 × E3 => ρ z.1 * ρ z.2
    have hb : (∫ z, F z / dist z.1 z.2 ∂volume.prod volume) ≤ B * ∫ x, ρ x ^ (4 / 3 : ℝ) := by
      refine lattice_transfer F ρ B hB hn hm hi (fun z => mul_nonneg (hn _) (hn _))
        (hm.mul_prod hm) hd ?_
      intro _ _ a ha S C
      let q := fun i => ∫ x in C i, ρ x
      have hq : (∑ i ∈ S, q i) ≤ 1 := by
        have hd' : (S : Set (Fin 3 → ℤ)).Pairwise (fun i j => Disjoint (C i) (C j)) := by
          intro i _ j _ hij
          exact Set.disjoint_left.2 fun x hi' hj' =>
            hij ((show (fun j => ⌊a * x j⌋) = i from hi').symm.trans hj')
        unfold q
        rw [← integral_biUnion_finset S (s := C) (fun i _ => (cube_measure a ha i).1)
          hd' (fun _ _ => hm.integrableOn)]
        exact (setIntegral_le_integral hm (Eventually.of_forall hn)).trans_eq hu
      refine le_trans (le_of_eq ?_) (subprobability_test W B hB hs S q
        (fun _ => integral_nonneg hn) hq)
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        congrArg (W i j * ·) (setIntegral_prod_mul ρ ρ (C i) (C j))
    have ha : 0 ≤ ∫ x, ρ x ^ (4 / 3 : ℝ) := integral_nonneg fun x => Real.rpow_nonneg (hn x) _
    rcases ha.eq_or_lt with h | h
    · rw [← h, div_zero]
      positivity
    rw [div_le_iff₀ h]
    have he := integral_prod _ hd
    unfold F at hb
    rw [he] at hb
    unfold hartree
    linarith only [hb]
  · intro h T q hn hu
    exact (scalar_grid T q hn hu).trans (mul_le_mul_of_nonneg_right h
      (Finset.sum_nonneg fun i hi => Real.rpow_nonneg (hn i hi) _))

open Matrix

/-- Entrywise integration preserves the positive semidefinite cone. -/
lemma psd_integral {N : ℕ} (G : E3 → Matrix (Fin N) (Fin N) ℂ)
    (hg : ∀ i j, Integrable (fun x => G x i j)) (hp : ∀ x, (G x).PosSemidef)
    (s : Set E3) :
    (Matrix.of (fun i j => ∫ x in s, G x i j)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    simp only [Matrix.of_apply]
    change (starRingEnd ℂ) (∫ x in s, G x j i) = _
    rw [← integral_conj]
    exact integral_congr_ae (Eventually.of_forall fun x => (hp x).isHermitian.apply i j)
  · intro v
    have hi (i j : Fin N) : Integrable (fun x => star (v i) * (G x i j * v j))
        (volume.restrict s) := (((hg i j).restrict.mul_const _).const_mul _)
    have ht : 0 ≤ ∫ x in s, star v ⬝ᵥ G x *ᵥ v :=
      integral_nonneg fun x => (hp x).dotProduct_mulVec_nonneg v
    simp only [Matrix.mulVec, dotProduct, Pi.star_apply, Finset.mul_sum, Matrix.of_apply] at ht ⊢
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)] at ht
    have he (i : Fin N) :
        (∫ x in s, ∑ j, star (v i) * (G x i j * v j)) =
          ∑ j, star (v i) * ((∫ x in s, G x i j) * v j) := by
      rw [integral_finsetSum _ (fun j _ => hi i j)]
      simp_rw [integral_const_mul, integral_mul_const]
    simpa only [he] using ht

lemma cell_contraction {ι : Type} {N : ℕ} (G : E3 → Matrix (Fin N) (Fin N) ℂ)
    (hg : ∀ i j, Integrable (fun x => G x i j)) (hp : ∀ x, (G x).PosSemidef)
    (ho : ∀ i j, (∫ x, G x i j) = if i = j then 1 else 0)
    (g : E3 → ι) (hc : ∀ i, MeasurableSet {x | g x = i}) (S : Finset ι) :
    let A := fun i => Matrix.of fun k l => ∫ x in {x | g x = i}, G x k l
    (1 - ∑ i ∈ S, A i).PosSemidef := by
  intro A
  let U := ⋃ i ∈ S, {x | g x = i}
  have hu : MeasurableSet U := S.measurableSet_biUnion fun i _ => hc i
  have he : (1 - ∑ i ∈ S, A i) = Matrix.of (fun k l => ∫ x in Uᶜ, G x k l) := by
    ext k l
    rw [Matrix.sub_apply, Matrix.one_apply, Matrix.sum_apply, Matrix.of_apply,
      setIntegral_compl hu (hg k l), ho k l]
    congr 1
    symm
    refine integral_biUnion_finset S (fun i _ => hc i) ?_ (fun i _ => (hg k l).integrableOn)
    intro i _ j _ hij
    exact Set.disjoint_left.2 fun x hi hj => hij ((show g x = i from hi).symm.trans hj)
  rw [he]
  exact psd_integral G hg hp _

/-- Simultaneously diagonalize the family of commuting Hermitian
    matrices. A joint basis suffices, without any choice of phases. -/
lemma joint_basis {ι : Type} {N : ℕ} (A : ι → Matrix (Fin N) (Fin N) ℂ)
    (ha : ∀ i, (A i).IsHermitian) (hc : ∀ i j, A i * A j = A j * A i) :
    ∃ (b : Module.Basis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))) (r : Fin N → ι → ℂ),
      ∀ k i, (A i).toEuclideanLin (b k) = r k i • b k := by
  classical
  let T := fun i => (A i).toEuclideanLin
  have hs (i) : (T i).IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr (ha i)
  have hcomm (i j) (_ : i ≠ j) : Commute (T i) (T j) := by
    have hh := congrArg (Matrix.toLpLin 2 2) (hc i j)
    rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same] at hh
    exact hh
  have he := LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute hs hcomm
  let X := {x : EuclideanSpace ℂ (Fin N) | ∃ f : ι → ℂ, ∀ i, T i x = f i • x}
  have hspan : ⊤ ≤ Submodule.span ℂ X := by
    rw [← he]
    apply iSup_le
    intro f x hx
    exact Submodule.subset_span ⟨f, fun i => Module.End.mem_eigenspace_iff.mp
      ((Submodule.mem_iInf (fun i => Module.End.eigenspace (T i) (f i))).mp hx i)⟩
  obtain ⟨Y, hy, hy', hi⟩ := exists_linearIndependent ℂ X
  have hY : ⊤ ≤ Submodule.span ℂ (Set.range (Subtype.val : Y → EuclideanSpace ℂ (Fin N))) := by
    rw [Subtype.range_coe, hy']
    exact hspan
  let b := Module.Basis.mk hi hY
  let e := b.indexEquiv (PiLp.basisFun 2 ℂ (Fin N))
  have hmem (k : Fin N) : b.reindex e k ∈ X := by
    rw [Module.Basis.reindex_apply]
    simp only [b, Module.Basis.mk_apply]
    exact hy (e.symm k).property
  choose r hr using hmem
  exact ⟨b.reindex e, r, hr⟩

lemma trace_eigenbasis {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (b : Module.Basis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))) (r : Fin N → ℂ)
    (hr : ∀ k, A.toEuclideanLin (b k) = r k • b k) :
    A.trace = ∑ k, r k := by
  have he : LinearMap.trace ℂ _ A.toEuclideanLin = A.trace :=
    Matrix.trace_toLin_eq A (PiLp.basisFun 2 ℂ (Fin N))
  rw [← he, LinearMap.trace_eq_matrix_trace ℂ b]
  unfold Matrix.trace
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hr k]
  simp

lemma spectral_weight_nonneg {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.PosSemidef) {v : EuclideanSpace ℂ (Fin N)} (hv : v ≠ 0)
    {r : ℂ} (hr : A.toEuclideanLin v = r • v) : 0 ≤ r := by
  have h := (Matrix.isPositive_toEuclideanLin_iff.mpr hA).inner_nonneg_right v
  rw [hr, inner_smul_right, inner_self_eq_norm_sq_to_K] at h
  have hh : 0 ≤ r * (↑(‖v‖ ^ 2) : ℂ) := by rw [Complex.ofReal_pow]; exact h
  rw [Complex.nonneg_iff, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, mul_zero, zero_add] at hh
  have hp : 0 < ‖v‖ ^ 2 := by positivity
  exact Complex.nonneg_iff.2 ⟨nonneg_of_mul_nonneg_left hh.1 hp, by
    exact ((mul_eq_zero.mp hh.2.symm).resolve_right hp.ne').symm⟩

/-- In a common eigenbasis, each coordinate gives a scalar measure
    of mass at most one, including when the total matrix is singular. -/
lemma commuting_weights {ι : Type} {N : ℕ} (S : Finset ι)
    (A : ι → Matrix (Fin N) (Fin N) ℂ) (ha : ∀ i ∈ S, (A i).PosSemidef)
    (hm : (1 - ∑ i ∈ S, A i).PosSemidef)
    (hc : ∀ i ∈ S, ∀ j ∈ S, A i * A j = A j * A i) :
    ∃ q : Fin N → ι → ℝ, (∀ k i, 0 ≤ q k i) ∧ (∀ k, (∑ i ∈ S, q k i) ≤ 1) ∧
      (∀ i ∈ S, (A i).trace.re = ∑ k, q k i) ∧
      ∀ i ∈ S, ∀ j ∈ S, (A i * A j).trace.re = ∑ k, q k i * q k j := by
  classical
  obtain ⟨b, r, hr⟩ := joint_basis (fun i : S => A i)
    (fun i => (ha i i.property).isHermitian) (fun i j => hc i i.property j j.property)
  let w := fun k i => if h : i ∈ S then r k ⟨i, h⟩ else 0
  have he (i) (hi : i ∈ S) (k) : (A i).toEuclideanLin (b k) = w k i • b k := by
    unfold w
    rw [dif_pos hi]
    exact hr k ⟨i, hi⟩
  have hp (k i) : 0 ≤ w k i := by
    by_cases hi : i ∈ S
    · exact spectral_weight_nonneg (ha i hi) (b.ne_zero k) (he i hi k)
    · simp [w, hi]
  refine ⟨fun k i => (w k i).re, fun k i => (Complex.nonneg_iff.mp (hp k i)).1, ?_, ?_, ?_⟩
  · intro k
    have hx : (1 - ∑ i ∈ S, A i).toEuclideanLin (b k) = (1 - ∑ i ∈ S, w k i) • b k := by
      rw [map_sub, map_sum, LinearMap.sub_apply, LinearMap.sum_apply, sub_smul, one_smul,
        Finset.sum_smul]
      change Matrix.toLpLin 2 2 (1 : Matrix (Fin N) (Fin N) ℂ) (b k) - _ = _
      rw [Matrix.toLpLin_one, LinearMap.id_apply]
      exact congrArg (b k - ·) (Finset.sum_congr rfl fun i hi => he i hi k)
    have h := (Complex.nonneg_iff.mp (spectral_weight_nonneg hm (b.ne_zero k) hx)).1
    rwa [Complex.sub_re, Complex.one_re, Complex.re_sum, sub_nonneg] at h
  · intro i hi
    rw [trace_eigenbasis _ b _ (he i hi), Complex.re_sum]
  · intro i hi j hj
    have hx (k) : (A i * A j).toEuclideanLin (b k) = (w k i * w k j) • b k := by
      change Matrix.toLpLin 2 2 (A i * A j) (b k) = _
      rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply]
      change (A i).toEuclideanLin ((A j).toEuclideanLin (b k)) = _
      rw [he j hj k, map_smul, he i hi k, smul_smul, mul_comm]
    rw [trace_eigenbasis _ b _ hx, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.mul_re, ← (Complex.nonneg_iff.mp (hp k i)).2, zero_mul, sub_zero]

lemma power_sum {α : Type} (s : Finset α) (f : α → ℝ) (hf : ∀ k, 0 ≤ f k) :
    ∑ k ∈ s, f k ^ (4 / 3 : ℝ) ≤ (∑ k ∈ s, f k) ^ (4 / 3 : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow (by norm_num : (4 / 3 : ℝ) ≠ 0)]
  | @insert k s h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h]
    exact (add_le_add le_rfl ih).trans
      (Real.add_rpow_le_rpow_add (hf k) (Finset.sum_nonneg fun l _ => hf l) (by norm_num))

/-- The scalar inequality already implies the matrix inequality for every
    commuting family, even for an arbitrary pair of index set and kernel. -/
lemma commuting_test {ι : Type} (W : ι → ι → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (ht : ∀ (T : Finset ι) (q : ι → ℝ), (∀ i ∈ T, 0 ≤ q i) → (∑ i ∈ T, q i) = 1 →
      (∑ i ∈ T, ∑ j ∈ T, W i j * (q i * q j)) ≤ B * ∑ i ∈ T, q i ^ (4 / 3 : ℝ))
    {N : ℕ} (S : Finset ι) (A : ι → Matrix (Fin N) (Fin N) ℂ)
    (ha : ∀ i ∈ S, (A i).PosSemidef) (hm : (1 - ∑ i ∈ S, A i).PosSemidef)
    (hc : ∀ i ∈ S, ∀ j ∈ S, A i * A j = A j * A i) :
    (∑ i ∈ S, ∑ j ∈ S, W i j * (Matrix.trace (A i * A j)).re) ≤
      B * ∑ i ∈ S, (Matrix.trace (A i)).re ^ (4 / 3 : ℝ) := by
  obtain ⟨q, hq, hqsum, htr, hmul⟩ := commuting_weights S A ha hm hc
  calc
    _ = ∑ i ∈ S, ∑ j ∈ S, ∑ k, W i j * (q k i * q k j) := by
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
      rw [hmul i hi j hj, Finset.mul_sum]
    _ = ∑ i ∈ S, ∑ k, ∑ j ∈ S, W i j * (q k i * q k j) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k, ∑ i ∈ S, ∑ j ∈ S, W i j * (q k i * q k j) := Finset.sum_comm
    _ ≤ ∑ k, B * ∑ i ∈ S, q k i ^ (4 / 3 : ℝ) :=
      Finset.sum_le_sum fun k _ => subprobability_test W B hB ht S (q k) (hq k) (hqsum k)
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) hB
      rw [htr i hi]
      exact power_sum _ (fun k => q k i) (fun k => hq k i)

open scoped MatrixOrder in
lemma positive_trace_pair {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (ha : A.PosSemidef) (hb : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  obtain ⟨D, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  rw [Matrix.star_eq_conjTranspose, ← Matrix.trace_mul_cycle]
  exact (Complex.nonneg_iff.mp (hb.mul_mul_conjTranspose_same D).trace_nonneg).1

lemma split_cost {N : ℕ} {D : Matrix (Fin N) (Fin N) ℂ}
    (hd : D.PosSemidef) (n : ℕ) (hn : 0 < n) :
    ((n ^ 3 : ℕ) : ℝ) * (((((n ^ 3 : ℕ) : ℝ)⁻¹ • D).trace).re ^ (4 / 3 : ℝ)) =
      D.trace.re ^ (4 / 3 : ℝ) / (n : ℝ) := by
  have h : 0 < (n : ℝ) := by exact_mod_cast hn
  have ht := (Complex.nonneg_iff.mp hd.trace_nonneg).1
  rw [Matrix.trace_smul, Complex.smul_re, smul_eq_mul, Nat.cast_pow,
    Real.mul_rpow (by positivity) ht, Real.inv_rpow (by positivity),
    ← Real.rpow_natCast_mul h.le, show ((3 : ℕ) : ℝ) * (4 / 3 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]
  field_simp

/-- A finite subfamily can be completed to a resolution of the identity.
    Spread the missing effect evenly over n³ new sites. Nonnegativity of
    the kernel protects the numerator and the extra cost decays as 1/n. -/
lemma complete_weights {ι : Type} [Infinite ι] (W : ι → ι → ℝ)
    (hw : ∀ i j, 0 ≤ W i j) (B : ℝ) {N : ℕ}
    (ht : ∀ (T : Finset ι) (P : ι → Matrix (Fin N) (Fin N) ℂ),
      (∀ i ∈ T, (P i).PosSemidef) → (∑ i ∈ T, P i) = 1 →
      (∃ i ∈ T, ∃ j ∈ T, P i * P j ≠ P j * P i) →
      (∑ i ∈ T, ∑ j ∈ T, W i j * (Matrix.trace (P i * P j)).re) ≤
        B * ∑ i ∈ T, (Matrix.trace (P i)).re ^ (4 / 3 : ℝ))
    (S : Finset ι) (A : ι → Matrix (Fin N) (Fin N) ℂ)
    (ha : ∀ i ∈ S, (A i).PosSemidef) (hm : (1 - ∑ i ∈ S, A i).PosSemidef)
    (hnc : ∃ i ∈ S, ∃ j ∈ S, A i * A j ≠ A j * A i) :
    (∑ i ∈ S, ∑ j ∈ S, W i j * (Matrix.trace (A i * A j)).re) ≤
      B * ∑ i ∈ S, (Matrix.trace (A i)).re ^ (4 / 3 : ℝ) := by
  classical
  let D := 1 - ∑ i ∈ S, A i
  let R := ∑ i ∈ S, (A i).trace.re ^ (4 / 3 : ℝ)
  have hlim : Tendsto (fun n : ℕ => B * (R + D.trace.re ^ (4 / 3 : ℝ) / n))
      atTop (𝓝 (B * R)) := by
    simpa only [add_zero] using
      ((tendsto_const_nhds (x := R)).add
        (tendsto_const_div_atTop_nhds_zero_nat (D.trace.re ^ (4 / 3 : ℝ)))).const_mul B
  apply ge_of_tendsto hlim
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨T, hT, hcard⟩ := S.finite_toSet.infinite_compl.exists_subset_card_eq (n ^ 3)
  have hd : Disjoint S T := Finset.disjoint_left.mpr fun _ hi hj => hT hj hi
  let F := (((n ^ 3 : ℕ) : ℝ)⁻¹) • D
  let P := fun i => if i ∈ S then A i else F
  have hsub : S ⊆ S ∪ T := Finset.subset_union_left
  have hS (i) (hi : i ∈ S) : P i = A i := if_pos hi
  have hF (i) (hi : i ∈ T) : P i = F := if_neg (hT hi)
  have hp (i) (hi : i ∈ S ∪ T) : (P i).PosSemidef := by
    rcases Finset.mem_union.mp hi with hi | hi
    · rw [hS i hi]
      exact ha i hi
    · rw [hF i hi]
      exact hm.smul (show 0 ≤ ((n ^ 3 : ℕ) : ℝ)⁻¹ by positivity)
  have hu : (∑ i ∈ S ∪ T, P i) = 1 := by
    rw [Finset.sum_union hd, Finset.sum_congr rfl hS, Finset.sum_congr rfl hF,
      Finset.sum_const, hcard, ← Nat.cast_smul_eq_nsmul ℝ]
    unfold F
    rw [smul_inv_smul₀ (by positivity), add_sub_cancel]
  have hx : ∃ i ∈ S ∪ T, ∃ j ∈ S ∪ T, P i * P j ≠ P j * P i := by
    obtain ⟨i, hi, j, hj, h⟩ := hnc
    exact ⟨i, hsub hi, j, hsub hj, by rwa [hS i hi, hS j hj]⟩
  have hc : (∑ i ∈ S ∪ T, (P i).trace.re ^ (4 / 3 : ℝ)) =
      R + D.trace.re ^ (4 / 3 : ℝ) / n := by
    rw [Finset.sum_union hd]
    apply congrArg₂ (· + ·)
    · exact Finset.sum_congr rfl fun i hi => by rw [hS i hi]
    · rw [Finset.sum_congr rfl (fun i hi => congrArg
        (fun X : Matrix (Fin N) (Fin N) ℂ => X.trace.re ^ (4 / 3 : ℝ)) (hF i hi)),
        Finset.sum_const, hcard, nsmul_eq_mul]
      exact split_cost hm n hn
  have hpos (i) (hi : i ∈ S ∪ T) (j) (hj : j ∈ S ∪ T) :
      0 ≤ W i j * (P i * P j).trace.re :=
    mul_nonneg (hw i j) (positive_trace_pair (hp i hi) (hp j hj))
  rw [← hc]
  apply le_trans _ (ht _ P hp hu hx)
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun i hi _ => Finset.sum_nonneg (hpos i hi)))
  refine Finset.sum_le_sum fun i hi => ?_
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun j hj _ => hpos i (hsub hi) j hj))
  exact le_of_eq (Finset.sum_congr rfl fun j hj => by rw [hS i hi, hS j hj])

lemma gram_data {N : ℕ} (φ : Fin N → Fin 2 → E3 → ℂ) (hφ : Admissible φ) :
    let G := fun x => Matrix.of fun i j => ∑ σ, star (φ i σ x) * φ j σ x
    (∀ i j, Integrable (fun x => G x i j)) ∧ (∀ x, (G x).PosSemidef) ∧
      (∀ i j, (∫ x, G x i j) = if i = j then 1 else 0) := by
  intro G
  have hi (i j σ) : Integrable (fun x => star (φ i σ x) * φ j σ x) :=
    (hφ.1 i σ).1.star.integrable_mul (hφ.1 j σ).1
  refine ⟨fun i j => integrable_finsetSum Finset.univ (fun σ _ => hi i j σ), ?_, ?_⟩
  · intro x
    let v := fun σ i => star (φ i σ x)
    have he : G x = ∑ σ, Matrix.vecMulVec (v σ) (star (v σ)) := by
      ext i j
      simp only [G, Matrix.of_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, v,
        Pi.star_apply, star_star]
    rw [he]
    exact Matrix.posSemidef_sum _ fun σ _ => Matrix.posSemidef_vecMulVec_self_star _
  · intro i j
    simp only [G, Matrix.of_apply]
    rw [integral_finsetSum _ (fun σ _ => hi i j σ)]
    exact hφ.2 i j

lemma norm_star_sq (z : ℂ) : (↑(‖z‖ ^ 2) : ℂ) = star z * z := by
  rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self, starRingEnd_apply]

lemma gram_trace {N : ℕ} (φ : Fin N → Fin 2 → E3 → ℂ) (x : E3) :
    let G := Matrix.of fun i j => ∑ σ, star (φ i σ x) * φ j σ x
    (G.trace).re = density φ x := by
  intro G
  have he : (density φ x : ℂ) = G.trace := by
    simp only [G, Matrix.trace, Matrix.diag_apply, Matrix.of_apply, density,
      Complex.ofReal_sum, norm_star_sq]
  rw [← he, Complex.ofReal_re]

lemma trace_integral {N : ℕ} (G : E3 → Matrix (Fin N) (Fin N) ℂ)
    (hg : ∀ i j, Integrable (fun x => G x i j)) (s : Set E3) :
    (Matrix.trace (Matrix.of (fun i j => ∫ x in s, G x i j))).re =
      ∫ x in s, (G x).trace.re := by
  have ht : Integrable (fun x => ∑ i, G x i i) (volume.restrict s) :=
    integrable_finsetSum _ (fun i _ => (hg i i).restrict)
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
  rw [← integral_finsetSum _ (fun i _ => (hg i i).restrict)]
  exact (integral_re ht).symm

lemma reorder_pairs {α β : Type} [Fintype α] [Fintype β] (f : α → α → β → β → ℂ) :
    (∑ a, ∑ b, ∑ i, ∑ j, f a b i j) = ∑ i, ∑ j, ∑ a, ∑ b, f a b i j := by
  calc
    _ = ∑ a, ∑ i, ∑ b, ∑ j, f a b i j :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i, ∑ a, ∑ b, ∑ j, f a b i j := Finset.sum_comm
    _ = ∑ i, ∑ a, ∑ j, ∑ b, f a b i j :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The two spin sums combine into the trace pairing on the space
    of occupied orbitals. -/
lemma exchange_trace {N : ℕ} (φ : Fin N → Fin 2 → E3 → ℂ) (x y : E3) :
    let G := fun z => Matrix.of fun i j => ∑ σ, star (φ i σ z) * φ j σ z
    (∑ σ, ∑ τ, ‖gamma φ x σ y τ‖ ^ 2) = (Matrix.trace (G x * G y)).re := by
  intro G
  let f := fun σ τ i j =>
    (star (φ i σ x) * φ j σ x) * (star (φ j τ y) * φ i τ y)
  have he (σ τ) : (↑(‖gamma φ x σ y τ‖ ^ 2) : ℂ) = ∑ i, ∑ j, f σ τ i j := by
    rw [norm_star_sq]
    simp only [gamma, star_sum, star_mul, star_star, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold f
    ring
  have hi : (↑(∑ σ, ∑ τ, ‖gamma φ x σ y τ‖ ^ 2) : ℂ) = Matrix.trace (G x * G y) := by
    simp only [Complex.ofReal_sum, he]
    rw [reorder_pairs f]
    simp only [f, G, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
      Finset.sum_mul_sum]
  rw [← hi, Complex.ofReal_re]

lemma pair_integral {N : ℕ} (G : E3 → Matrix (Fin N) (Fin N) ℂ)
    (hg : ∀ i j, Integrable (fun x => G x i j)) (s t : Set E3) :
    let A := fun S : Set E3 => Matrix.of fun i j => ∫ x in S, G x i j
    (∫ z : E3 × E3 in s ×ˢ t, (Matrix.trace (G z.1 * G z.2)).re ∂volume.prod volume) =
      (Matrix.trace (A s * A t)).re := by
  intro A
  let μ := (volume.prod volume).restrict (s ×ˢ t)
  have hi (i j : Fin N) : Integrable (fun z : E3 × E3 => G z.1 i j * G z.2 j i) μ :=
    ((hg i j).mul_prod (hg j i)).restrict
  have ht (i) := integrable_finsetSum Finset.univ (fun j _ => hi i j)
  have hp := integrable_finsetSum Finset.univ (fun i _ => ht i)
  have hreal := integral_re hp
  have he (i : Fin N) : (∫ z, ∑ j, G z.1 i j * G z.2 j i ∂μ) =
      ∑ j, (∫ x in s, G x i j) * (∫ y in t, G y j i) := by
    rw [integral_finsetSum _ (fun j _ => hi i j)]
    exact Finset.sum_congr rfl fun j _ => setIntegral_prod_mul
      (fun x => G x i j) (fun y => G y j i) s t
  rw [integral_finsetSum _ (fun i _ => ht i)] at hreal
  simp_rw [he] at hreal
  exact hreal

lemma density_nonneg {N : ℕ} (φ : Fin N → Fin 2 → E3 → ℂ) (x : E3) :
    0 ≤ density φ x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma density_power_integrable (hf : H1) {N : ℕ} (φ : Fin N → Fin 2 → E3 → ℂ)
    (hφ : Admissible φ) : Integrable (fun x => density φ x ^ (4 / 3 : ℝ)) := by
  apply power_integrable (density_nonneg φ)
  unfold density
  refine memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun σ _ => ?_
  obtain ⟨h, g, hg, hw⟩ := hφ.1 i σ
  have ht := (hf _ g h hg hw).norm_rpow_div 2
  have he : (8 / 3 : ℝ≥0∞) / 2 = 4 / 3 := by
    rw [ENNReal.div_right_comm]
    congr 1
    apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.div_ne_top (by norm_num) (by norm_num))
      (by norm_num)).mp
    norm_num [ENNReal.toReal_div]
  rw [he] at ht
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using ht

lemma density_mass {N : ℕ} (φ : Fin N → Fin 2 → E3 → ℂ) (hφ : Admissible φ) :
    Integrable (density φ) := by
  unfold density
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun σ _ => ?_
  exact (memLp_two_iff_integrable_sq_norm (hφ.1 i σ).1.aestronglyMeasurable).1 (hφ.1 i σ).1

lemma gamma_bound {N : ℕ} (φ : Fin N → Fin 2 → E3 → ℂ) (x y : E3) (σ τ : Fin 2) :
    ‖gamma φ x σ y τ‖ ^ 2 ≤ density φ x * density φ y := by
  have hs (z : E3) (s : Fin 2) : (∑ i, ‖φ i s z‖ ^ 2) ≤ density φ z :=
    Finset.sum_le_sum fun i _ => Finset.single_le_sum (f := fun t => ‖φ i t z‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  have h : ‖gamma φ x σ y τ‖ ≤ ∑ i, ‖φ i σ x‖ * ‖φ i τ y‖ := by
    simpa only [norm_mul, norm_star, gamma] using
      norm_sum_le Finset.univ (fun i => φ i σ x * star (φ i τ y))
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ (fun i => ‖φ i σ x‖) (fun i => ‖φ i τ y‖)).trans ?_
  exact mul_le_mul (hs x σ) (hs y τ) (by positivity) (density_nonneg φ x)

/-- Both the bare spin kernel and its Coulomb-weighted version are
    integrable on the product space. -/
lemma gamma_integrable (hf : H1) {N : ℕ} (φ : Fin N → Fin 2 → E3 → ℂ)
    (hφ : Admissible φ) (σ τ : Fin 2) :
    let F := fun z : E3 × E3 => ‖gamma φ z.1 σ z.2 τ‖ ^ 2
    Integrable F (volume.prod volume) ∧
      Integrable (fun z => F z / dist z.1 z.2) (volume.prod volume) := by
  intro F
  have hm := density_mass φ hφ
  have hd := (coulomb_bound (density_nonneg φ) hm (density_power_integrable hf φ hφ) 1 one_pos).1
  have hg : AEMeasurable (fun z : E3 × E3 => gamma φ z.1 σ z.2 τ) (volume.prod volume) := by
    refine Finset.aemeasurable_fun_sum Finset.univ (fun i _ => ?_)
    exact ((hφ.1 i σ).1.aemeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).mul ((hφ.1 i τ).1.star.aemeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)
  have he : AEMeasurable F (volume.prod volume) := hg.norm.pow_const (2 : ℕ)
  have hn (z : E3 × E3) : 0 ≤ F z := sq_nonneg _
  refine ⟨(hm.mul_prod hm).mono' he.aestronglyMeasurable (Eventually.of_forall fun z => ?_),
    hd.mono' (he.div (measurable_fst.dist measurable_snd).aemeasurable).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)⟩
  · rw [Real.norm_eq_abs, abs_of_nonneg (hn z)]
    exact gamma_bound φ z.1 z.2 σ τ
  · rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hn z) dist_nonneg)]
    exact div_le_div_of_nonneg_right (gamma_bound φ z.1 z.2 σ τ) dist_nonneg

lemma spin_sums (hf : H1) {N : ℕ} (φ : Fin N → Fin 2 → E3 → ℂ) (hφ : Admissible φ) :
    let F := fun z : E3 × E3 => ∑ σ, ∑ τ, ‖gamma φ z.1 σ z.2 τ‖ ^ 2
    Integrable F (volume.prod volume) ∧
      Integrable (fun z => F z / dist z.1 z.2) (volume.prod volume) ∧
      (∫ z, F z / dist z.1 z.2 ∂volume.prod volume) =
        ∑ σ, ∑ τ, ∫ x, ∫ y, ‖gamma φ x σ y τ‖ ^ 2 / dist x y := by
  intro F
  let D := fun σ τ (z : E3 × E3) => ‖gamma φ z.1 σ z.2 τ‖ ^ 2 / dist z.1 z.2
  have hd (σ τ) : Integrable (D σ τ) (volume.prod volume) := (gamma_integrable hf φ hφ σ τ).2
  have hrow (σ) := integrable_finsetSum Finset.univ (fun τ _ => hd σ τ)
  have he : (fun z => F z / dist z.1 z.2) = fun z => ∑ σ, ∑ τ, D σ τ z := by
    funext z
    simp only [F, D, Finset.sum_div]
  rw [he]
  refine ⟨integrable_finsetSum Finset.univ (fun σ _ => integrable_finsetSum Finset.univ
    (fun τ _ => (gamma_integrable hf φ hφ σ τ).1)),
    integrable_finsetSum Finset.univ (fun σ _ => hrow σ), ?_⟩
  rw [integral_finsetSum _ (fun σ _ => hrow σ)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_finsetSum _ (fun τ _ => hd σ τ)]
  exact Finset.sum_congr rfl fun τ _ => integral_prod _ (hd σ τ)

theorem main : H1 → H2 → type_of% @OMA.S_exchange_only_lieb_oxford_constant.main := by
  intro hf hm N φ hφ
  let G := fun x => Matrix.of fun i j => ∑ σ, star (φ i σ x) * φ j σ x
  let F := fun z : E3 × E3 => ∑ σ, ∑ τ, ‖gamma φ z.1 σ z.2 τ‖ ^ 2
  obtain ⟨hi, hp, ho⟩ := gram_data φ hφ
  obtain ⟨hF, hd, he⟩ := spin_sums hf φ hφ
  have hB : 0 ≤ 2 * C₁ := mul_nonneg (by norm_num) constant_nonneg
  have hb : (∫ z, F z / dist z.1 z.2 ∂volume.prod volume) ≤
      2 * C₁ * ∫ x, density φ x ^ (4 / 3 : ℝ) := by
    refine lattice_transfer F (density φ) (2 * C₁) hB (density_nonneg φ)
      (density_mass φ hφ) (density_power_integrable hf φ hφ) (fun _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _) hF hd ?_
    intro c W a ha S C
    let g := fun x : E3 => fun j => ⌊a * x j⌋
    let A := fun i => Matrix.of fun k l => ∫ x in C i, G x k l
    have hc (i) : MeasurableSet (C i) := (cube_measure a ha i).1
    have ha₁ (i) : (A i).PosSemidef := psd_integral G hi hp _
    have ha₂ : (1 - ∑ i ∈ S, A i).PosSemidef := cell_contraction G hi hp ho g hc S
    have ht (i) : (A i).trace.re = ∫ x in C i, density φ x := by
      refine (trace_integral G hi (C i)).trans ?_
      exact integral_congr_ae (Eventually.of_forall (gram_trace φ))
    have hs (i j) : (∫ z in C i ×ˢ C j, F z ∂volume.prod volume) =
        (Matrix.trace (A i * A j)).re := by
      refine Eq.trans ?_ (pair_integral G hi (C i) (C j))
      exact integral_congr_ae (Eventually.of_forall fun z => exchange_trace φ z.1 z.2)
    have hcomp : (∑ i ∈ S, ∑ j ∈ S, W i j * (Matrix.trace (A i * A j)).re) ≤
        (2 * C₁) * ∑ i ∈ S, (Matrix.trace (A i)).re ^ (4 / 3 : ℝ) := by
      have hscl := (scalar_sharp _ hB).2 le_rfl
      by_cases hcomm : ∀ i ∈ S, ∀ j ∈ S, A i * A j = A j * A i
      · exact commuting_test W _ hB hscl S A (fun i _ => ha₁ i) ha₂ hcomm
      · push Not at hcomm
        have hw (i j) : 0 ≤ W i j := by
          unfold W
          split <;> positivity
        exact complete_weights W hw _ (hm _ hB hscl N) S A (fun i _ => ha₁ i) ha₂ hcomm
    simp only [ht] at hcomp
    exact le_trans (le_of_eq (Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => congrArg (W i j * ·) (hs i j))) hcomp
  rw [← he]
  change 1 / 2 * (∫ z, F z / dist z.1 z.2 ∂volume.prod volume) ≤ _
  linarith only [hb]

end OMA.R_exchange_only_lieb_oxford_constant_R1
