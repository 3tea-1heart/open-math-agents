import OMAStatements.S_mo_209416
import Mathlib

/- Adapted from Google DeepMind, PaperLib.Analysis.NonlinearKineticDecoupling,
   https://github.com/google-deepmind/formal-papers/tree/a83cc06f548cf3e81555fba2de928e8d66fbe8e5
   Apache-2.0. Combined six modules and restricted the final argument to the
   critical moment. Unused lemmas removed. -/

namespace MeasureTheory

noncomputable def zmodChar (Q:ℕ) (x: ZMod Q): ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((x.val:ℂ) / (Q:ℂ)))

set_option maxHeartbeats 3200000 in
@[simp] theorem zmodChar_zero (Q:ℕ): zmodChar Q 0 = 1 := by
  simp [zmodChar]

set_option maxHeartbeats 3200000 in
@[simp] theorem norm_zmodChar (Q:ℕ) (x: ZMod Q): ‖zmodChar Q x‖ = 1 := by
  rw [zmodChar]
  have hre: (2 * Real.pi * Complex.I * ((x.val:ℂ) / (Q:ℂ))).re = 0 := by
    simp [Complex.mul_re]
  rw [Complex.norm_exp, hre, Real.exp_zero]

set_option maxHeartbeats 3200000 in
theorem zmodChar_natCast (Q:ℕ) [NeZero Q] (n:ℕ) :
    zmodChar Q (n: ZMod Q) = Complex.exp (2 * Real.pi * Complex.I * ((n:ℂ) / (Q:ℂ))) := by
  rw [zmodChar, ZMod.val_natCast]
  have hQ: (Q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Q)
  have hdiv: ((n:ℕ):ℂ) = ((n % Q:ℕ):ℂ) + (Q:ℂ) * ((n / Q:ℕ):ℂ) := by
    exact_mod_cast (Nat.mod_add_div n Q).symm
  have harg :
      2 * Real.pi * Complex.I * (((n:ℕ):ℂ) / (Q:ℂ)) =
        2 * Real.pi * Complex.I * (((n % Q:ℕ):ℂ) / (Q:ℂ)) +
          ((n / Q:ℕ):ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hdiv, add_div, mul_div_cancel_left₀ _ hQ]
    ring
  rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

set_option maxHeartbeats 3200000 in
theorem zmodChar_add (Q:ℕ) [NeZero Q] (x y: ZMod Q) :
    zmodChar Q (x + y) = zmodChar Q x * zmodChar Q y := by
  have hxy: x + y = ((x.val + y.val:ℕ): ZMod Q) := by
    simp
  rw [hxy, zmodChar_natCast, zmodChar, zmodChar,← Complex.exp_add]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 3200000 in
theorem zmodChar_sum {ι: Type*} (Q:ℕ) [NeZero Q] (s: Finset ι) (f: ι → ZMod Q) :
    zmodChar Q (∑ i ∈ s, f i) = ∏ i ∈ s, zmodChar Q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, zmodChar_add, ih, Finset.prod_insert ha]

set_option maxHeartbeats 3200000 in
theorem zmodChar_neg (Q:ℕ) [NeZero Q] (x: ZMod Q) :
    zmodChar Q (-x) = starRingEnd ℂ (zmodChar Q x) := by
  have h1: zmodChar Q x * zmodChar Q (-x) = 1 := by
    rw [← zmodChar_add, add_neg_cancel, zmodChar_zero]
  have h2: zmodChar Q x * starRingEnd ℂ (zmodChar Q x) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_zmodChar]
    simp
  have hne: zmodChar Q x ≠ 0 := by
    intro h0
    have := norm_zmodChar Q x
    rw [h0, norm_zero] at this
    norm_num at this
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

set_option maxHeartbeats 3200000 in
theorem zmodChar_mul_scale {Q₁ Q₂: ℕ} [NeZero Q₁] [NeZero Q₂] (x:ℕ) :
    zmodChar (Q₁ * Q₂) ((Q₁ * x:ℕ): ZMod (Q₁ * Q₂)) = zmodChar Q₂ (x: ZMod Q₂) := by
  rw [zmodChar_natCast, zmodChar_natCast]
  have hQ₁: (Q₁:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Q₁)
  congr 1
  push_cast
  rw [mul_div_mul_left _ _ hQ₁]

set_option maxHeartbeats 3200000 in
theorem sum_zmodChar_mul (Q:ℕ) [NeZero Q] (a: ZMod Q) :
    ∑ x: ZMod Q, zmodChar Q (a * x) = if a = 0 then (Q:ℂ) else 0 := by
  by_cases ha: a = 0
  · simp [ha, ZMod.card]
  · simp only [ha, ↓reduceIte]
    have h1: zmodChar Q a ≠ 1 := by
      rw [zmodChar]
      intro heq
      rw [Complex.exp_eq_one_iff] at heq
      obtain ⟨m, hm⟩ := heq
      have h2pi: (2 * Real.pi * Complex.I:ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv: ((a.val:ℂ) / (Q:ℂ)) = (m:ℂ) := by
        apply mul_left_cancel₀ h2pi
        rw [hm]; ring
      have hdivR: (a.val:ℝ) / (Q:ℝ) = (m:ℝ) := by
        apply Complex.ofReal_injective
        push_cast
        exact hdiv
      have hQpos: (0:ℝ) < (Q:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))
      have haval_lt: (a.val:ℝ) < (Q:ℝ) := Nat.cast_lt.mpr (ZMod.val_lt a)
      have haval_pos: (0:ℝ) < (a.val:ℝ) := by
        apply Nat.cast_pos.mpr
        exact Nat.pos_of_ne_zero fun h0 ↦ ha ((ZMod.val_eq_zero a).mp h0)
      have hm_pos: (0:ℝ) < (m:ℝ) := by rw [← hdivR]; exact div_pos haval_pos hQpos
      have hm_lt: (m:ℝ) < 1 := by rw [← hdivR, div_lt_one hQpos]; exact haval_lt
      have hm1: (1:ℤ) ≤ m := by
        have: (0:ℤ) < m := by exact_mod_cast hm_pos
        omega
      have hm0: m < 1 := by exact_mod_cast hm_lt
      omega
    have hshift :
        zmodChar Q a * ∑ x: ZMod Q, zmodChar Q (a * x) =
          ∑ x: ZMod Q, zmodChar Q (a * x) := by
      rw [Finset.mul_sum]
      calc
        ∑ x: ZMod Q, zmodChar Q a * zmodChar Q (a * x)
            = ∑ x: ZMod Q, zmodChar Q (a * (x + 1)) := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [← zmodChar_add, mul_add, mul_one, add_comm]
        _ = ∑ x: ZMod Q, zmodChar Q (a * x) :=
              Fintype.sum_equiv (Equiv.addRight (1: ZMod Q)) _ _ (fun _ ↦ rfl)
    have hsub: (zmodChar Q a - 1) * ∑ x: ZMod Q, zmodChar Q (a * x) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr h1)

noncomputable def avgLpNorm {ι: Type*} [Fintype ι] (r:ℝ) (g: ι → ℂ): ℝ :=
  ((∑ x: ι, ‖g x‖^r) / (Fintype.card ι:ℝ))^(1 / r)

set_option maxHeartbeats 3200000 in
theorem avgLpNorm_nonneg {ι: Type*} [Fintype ι] (r:ℝ) (g: ι → ℂ) :
    0 ≤ avgLpNorm r g := by
  unfold avgLpNorm
  exact Real.rpow_nonneg
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (Nat.cast_nonneg _)) _

set_option maxHeartbeats 3200000 in
theorem avgLpNorm_rpow {ι: Type*} [Fintype ι] {r: ℝ} (hr: 0 < r) (g: ι → ℂ) :
    avgLpNorm r g^r = (∑ x: ι, ‖g x‖^r) / (Fintype.card ι:ℝ) := by
  unfold avgLpNorm
  rw [← Real.rpow_mul (div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    (Nat.cast_nonneg _)), one_div_mul_cancel hr.ne', Real.rpow_one]

set_option maxHeartbeats 3200000 in
theorem avgLpNorm_pow_nat {ι: Type*} [Fintype ι] {q: ℕ} (hq: 0 < q) (g: ι → ℂ) :
    avgLpNorm (q:ℝ) g^q = (∑ x: ι, ‖g x‖^q) / (Fintype.card ι:ℝ) := by
  rw [← Real.rpow_natCast, avgLpNorm_rpow (Nat.cast_pos.mpr hq)]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ Real.rpow_natCast _ _

set_option maxHeartbeats 3200000 in
theorem avgLpNorm_const {ι: Type*} [Fintype ι] [Nonempty ι] {r: ℝ} (hr: 0 < r) (z:ℂ) :
    avgLpNorm r (fun _: ι ↦ z) = ‖z‖ := by
  have hcard: (Fintype.card ι:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold avgLpNorm
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard,
    ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hr.ne', Real.rpow_one]

set_option maxHeartbeats 3200000 in
theorem finset_minkowski_le {ι κ: Type*} (s: Finset ι) (t: Finset κ) {p: ℝ} (hp: 1 ≤ p)
    (F: ι → κ → ℝ) (hF: ∀ i ∈ s, ∀ j ∈ t, 0 ≤ F i j) :
    (∑ j ∈ t, (∑ i ∈ s, F i j)^p)^(1 / p) ≤
      ∑ i ∈ s, (∑ j ∈ t, F i j^p)^(1 / p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hp0: p ≠ 0 := by linarith
    simp [Real.zero_rpow hp0, Real.zero_rpow (inv_ne_zero hp0)]
  | insert a s ha ih =>
    have hFa: ∀ j ∈ t, 0 ≤ F a j := fun j hj ↦ hF a (Finset.mem_insert_self a s) j hj
    have hFs: ∀ j ∈ t, 0 ≤ ∑ i ∈ s, F i j := fun j hj ↦
      Finset.sum_nonneg fun i hi ↦ hF i (Finset.mem_insert_of_mem hi) j hj
    calc
      (∑ j ∈ t, (∑ i ∈ insert a s, F i j)^p)^(1 / p)
          = (∑ j ∈ t, (F a j + ∑ i ∈ s, F i j)^p)^(1 / p) := by
            congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_insert ha]
      _ ≤ (∑ j ∈ t, F a j^p)^(1 / p) + (∑ j ∈ t, (∑ i ∈ s, F i j)^p)^(1 / p) :=
            Real.Lp_add_le_of_nonneg t hp hFa hFs
      _ ≤ (∑ j ∈ t, F a j^p)^(1 / p) + ∑ i ∈ s, (∑ j ∈ t, F i j^p)^(1 / p) := by
            gcongr
            exact ih fun i hi j hj ↦ hF i (Finset.mem_insert_of_mem hi) j hj
      _ = ∑ i ∈ insert a s, (∑ j ∈ t, F i j^p)^(1 / p) :=
            (Finset.sum_insert (f := fun i ↦ (∑ j ∈ t, F i j^p)^(1 / p)) ha).symm

set_option maxHeartbeats 3200000 in
theorem avg_minkowski_le {ι κ: Type*} [Fintype κ] [Nonempty κ] (s: Finset ι) {p: ℝ}
    (hp: 1 ≤ p) (F: ι → κ → ℝ) (hF: ∀ i ∈ s, ∀ x: κ, 0 ≤ F i x) :
    ((∑ x: κ, (∑ i ∈ s, F i x)^p) / (Fintype.card κ:ℝ))^(1 / p) ≤
      ∑ i ∈ s, ((∑ x: κ, F i x^p) / (Fintype.card κ:ℝ))^(1 / p) := by
  have hcard: (0:ℝ) < (Fintype.card κ:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc0: (0:ℝ) ≤ (Fintype.card κ:ℝ)^(1 / p) := Real.rpow_nonneg hcard.le _
  have h1 := finset_minkowski_le s Finset.univ hp F (fun i hi x _ ↦ hF i hi x)
  calc
    ((∑ x: κ, (∑ i ∈ s, F i x)^p) / (Fintype.card κ:ℝ))^(1 / p)
        = (∑ x: κ, (∑ i ∈ s, F i x)^p)^(1 / p) / (Fintype.card κ:ℝ)^(1 / p) :=
          Real.div_rpow (Finset.sum_nonneg fun x _ ↦
            Real.rpow_nonneg (Finset.sum_nonneg fun i hi ↦ hF i hi x) _) hcard.le _
    _ ≤ (∑ i ∈ s, (∑ x: κ, F i x^p)^(1 / p)) / (Fintype.card κ:ℝ)^(1 / p) :=
          div_le_div_of_nonneg_right h1 hc0
    _ = ∑ i ∈ s, ((∑ x: κ, F i x^p) / (Fintype.card κ:ℝ))^(1 / p) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Real.div_rpow (Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (hF i hi x) _) hcard.le]

set_option maxHeartbeats 3200000 in
theorem finset_sum_pow_le_card_pow_mul_sum_pow {ι: Type*} (s: Finset ι) {m: ℕ} (hm: 1 ≤ m)
    (a: ι → ℝ) (ha: ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, a i)^m ≤ (s.card:ℝ)^(m - 1) * ∑ i ∈ s, a i^m := by
  by_cases hm1: m = 1
  · subst hm1; simp
  have hmr: (1:ℝ) < (m:ℝ) := by exact_mod_cast (by omega: 1 < m)
  have hq: (m:ℝ).HolderConjugate ((m:ℝ) / ((m:ℝ) - 1)) :=
    Real.holderConjugate_iff.mpr ⟨hmr, by
      have hmne: (m:ℝ) ≠ 0 := by linarith
      have hm1ne: (m:ℝ) - 1 ≠ 0 := by linarith
      field_simp [hmne, hm1ne]; ring⟩
  have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg s hq ha (fun _ _ ↦ zero_le_one)
  simp only [mul_one, Real.one_rpow, Finset.sum_const, nsmul_eq_mul] at hhold
  have hpow := Real.rpow_le_rpow (Finset.sum_nonneg ha) hhold (by positivity: (0:ℝ) ≤ (m:ℝ))
  rw [Real.rpow_natCast, Real.mul_rpow
    (Real.rpow_nonneg (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (ha i hi) _) _)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    ← Real.rpow_mul (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (ha i hi) _),
    one_div_mul_cancel (by linarith: (m:ℝ) ≠ 0), Real.rpow_one,
    ← Real.rpow_mul (Nat.cast_nonneg _)] at hpow
  have hexp: 1 / ((m:ℝ) / ((m:ℝ) - 1)) * (m:ℝ) = ((m - 1:ℕ):ℝ) := by
    rw [Nat.cast_sub hm, Nat.cast_one]
    have hmne: (m:ℝ) ≠ 0 := by linarith
    field_simp [hmne]
  rw [hexp, Real.rpow_natCast, mul_comm] at hpow
  refine hpow.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Real.rpow_natCast _ _

set_option maxHeartbeats 3200000 in
theorem finset_sum_pow_le_pow_sum {ι: Type*} (s: Finset ι) {m: ℕ} (hm: 1 ≤ m)
    (a: ι → ℝ) (ha: ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s, a i^m ≤ (∑ i ∈ s, a i)^m := by
  have h1: ∑ i ∈ s, a i^m ≤ ∑ i ∈ s, a i * (∑ j ∈ s, a j)^(m - 1) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hle: a i ≤ ∑ j ∈ s, a j := Finset.single_le_sum ha hi
    have hai: 0 ≤ a i := ha i hi
    calc
      a i^m = a i * a i^(m - 1) := by
        cases m with
        | zero => omega
        | succ m' => simp [pow_succ']
      _ ≤ a i * (∑ j ∈ s, a j)^(m - 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hai hle _) hai
  rw [← Finset.sum_mul] at h1
  refine h1.trans_eq ?_
  cases m with
  | zero => omega
  | succ m' => simp [pow_succ']

set_option maxHeartbeats 3200000 in
theorem avg_holder_le {ι: Type*} [Fintype ι] [Nonempty ι] {θ: ℝ} (hθ0: 0 < θ) (hθ1: θ < 1)
    (a b: ι → ℝ) (ha: ∀ x, 0 ≤ a x) (hb: ∀ x, 0 ≤ b x) :
    (∑ x: ι, a x^θ * b x^(1 - θ)) / (Fintype.card ι:ℝ) ≤
      ((∑ x: ι, a x) / (Fintype.card ι:ℝ))^θ *
        ((∑ x: ι, b x) / (Fintype.card ι:ℝ))^(1 - θ) := by
  have hcard: (0:ℝ) < (Fintype.card ι:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hconj: (1 / θ).HolderConjugate (1 / (1 - θ)) :=
    Real.holderConjugate_iff.mpr ⟨one_lt_one_div hθ0 hθ1, by
      simp only [one_div, inv_inv]; ring⟩
  have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hconj
    (fun x _ ↦ Real.rpow_nonneg (ha x) θ) (fun x _ ↦ Real.rpow_nonneg (hb x) (1 - θ))
  simp only [one_div, inv_inv] at hhold
  have hA: ∑ x: ι, (a x^θ)^θ⁻¹ = ∑ x: ι, a x := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Real.rpow_mul (ha x), mul_inv_cancel₀ hθ0.ne', Real.rpow_one]
  have hB: ∑ x: ι, (b x^(1 - θ))^(1 - θ)⁻¹ = ∑ x: ι, b x := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Real.rpow_mul (hb x), mul_inv_cancel₀ (sub_pos.mpr hθ1).ne', Real.rpow_one]
  rw [hA, hB] at hhold
  rw [Real.div_rpow (Finset.sum_nonneg fun x _ ↦ ha x) hcard.le,
    Real.div_rpow (Finset.sum_nonneg fun x _ ↦ hb x) hcard.le,
    div_mul_div_comm,← Real.rpow_add hcard, add_sub_cancel, Real.rpow_one]
  exact div_le_div_of_nonneg_right hhold hcard.le

noncomputable def padicExt (p k N:ℕ) [NeZero p] (f: ZMod (p^(k * N)) → ℂ)
    (c: Fin k → ZMod (p^(k * N))): ℂ :=
  ∑ n: ZMod (p^(k * N)),
    f n * zmodChar (p^(k * N)) (∑ j: Fin k, c j * n^((j:ℕ) + 1))

def padicRestrict (p k N a:ℕ) (ξ: ZMod (p^a)) (f: ZMod (p^(k * N)) → ℂ)
    (n: ZMod (p^(k * N))): ℂ :=
  if n.val % p^a = ξ.val % p^a then f n else 0

set_option maxHeartbeats 3200000 in
@[simp] theorem padicExt_zero (p k N:ℕ) [NeZero p] (c: Fin k → ZMod (p^(k * N))) :
    padicExt p k N 0 c = 0 := by
  simp [padicExt]

set_option maxHeartbeats 3200000 in
@[simp] theorem padicRestrict_zero (p k N a:ℕ) (ξ: ZMod (p^a)) :
    padicRestrict p k N a ξ 0 = 0 := by
  ext n; simp [padicRestrict]

set_option maxHeartbeats 3200000 in
theorem padicExt_sum {ι: Type*} (p k N:ℕ) [NeZero p] (s: Finset ι)
    (F: ι → ZMod (p^(k * N)) → ℂ) (c: Fin k → ZMod (p^(k * N))) :
    padicExt p k N (fun n ↦ ∑ i ∈ s, F i n) c = ∑ i ∈ s, padicExt p k N (F i) c := by
  simp only [padicExt, Finset.sum_mul]
  rw [Finset.sum_comm]

set_option maxHeartbeats 3200000 in
theorem padicRestrict_partition (p k N a:ℕ) [NeZero p]
    (f: ZMod (p^(k * N)) → ℂ) (n: ZMod (p^(k * N))) :
    ∑ ξ: ZMod (p^a), padicRestrict p k N a ξ f n = f n := by
  let ξ₀: ZMod (p^a) := (n.val: ZMod (p^a))
  have hξ₀: ξ₀.val = n.val % p^a := ZMod.val_natCast (n := p^a) n.val
  rw [Finset.sum_eq_single ξ₀]
  · have hmod: n.val % p^a = ξ₀.val % p^a := by rw [hξ₀, Nat.mod_mod]
    simp only [padicRestrict, hmod, ↓reduceIte]
  · intro ξ _ hne
    simp only [padicRestrict, ite_eq_right_iff]
    intro hmod
    exfalso; apply hne
    have hξ: ξ.val % p^a = ξ.val := Nat.mod_eq_of_lt (ZMod.val_lt ξ)
    rw [hξ] at hmod
    exact ZMod.val_injective (p^a) (by omega)
  · intro h; exact absurd (Finset.mem_univ ξ₀) h

set_option maxHeartbeats 3200000 in
theorem padicRestrict_subdivide (p k N a a':ℕ) [NeZero p] (haa': a ≤ a')
    (ξ: ZMod (p^a)) (f: ZMod (p^(k * N)) → ℂ) (n: ZMod (p^(k * N))) :
    ∑ ξ' ∈ Finset.univ.filter (fun ξ': ZMod (p^a') ↦ ξ'.val % p^a = ξ.val % p^a),
      padicRestrict p k N a' ξ' f n = padicRestrict p k N a ξ f n := by
  have hdiv: p^a ∣ p^a' := pow_dvd_pow p haa'
  by_cases hn: n.val % p^a = ξ.val % p^a
  · simp only [padicRestrict, hn, ↓reduceIte]
    let ξ₀': ZMod (p^a') := (n.val: ZMod (p^a'))
    have hξ₀': ξ₀'.val = n.val % p^a' := ZMod.val_natCast (n := p^a') n.val
    have hmem: ξ₀' ∈ Finset.univ.filter
        (fun ξ': ZMod (p^a') ↦ ξ'.val % p^a = ξ.val % p^a) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hξ₀', Nat.mod_mod_of_dvd _ hdiv]
      exact hn
    rw [Finset.sum_eq_single ξ₀']
    · have hmod: n.val % p^a' = ξ₀'.val % p^a' := by rw [hξ₀', Nat.mod_mod]
      simp only [hmod, ↓reduceIte]
    · intro ξ' _ hne
      simp only [ite_eq_right_iff]
      intro hmod
      exfalso; apply hne
      have hξ': ξ'.val % p^a' = ξ'.val := Nat.mod_eq_of_lt (ZMod.val_lt ξ')
      rw [hξ'] at hmod
      exact ZMod.val_injective (p^a') (by omega)
    · intro h; exact absurd hmem h
  · simp only [padicRestrict, hn, ↓reduceIte]
    refine Finset.sum_eq_zero fun ξ' hξ' ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hξ'
    simp only [ite_eq_right_iff]
    intro hmod
    exfalso; apply hn
    have := congrArg (· % p^a) hmod
    simp only [Nat.mod_mod_of_dvd _ hdiv] at this
    exact this.trans hξ'

noncomputable def padicClassL2Norm (p k N a:ℕ) [NeZero p] (ξ: ZMod (p^a))
    (f: ZMod (p^(k * N)) → ℂ): ℝ :=
  (∑ u ∈ Finset.univ.filter (fun u: ZMod (p^N) ↦ u.val % p^a = ξ.val % p^a),
    avgLpNorm ((k * (k + 1):ℕ):ℝ) (padicExt p k N (padicRestrict p k N N u f))^2) ^
      ((1:ℝ) / 2)

noncomputable def padicFullL2Norm (p k N:ℕ) [NeZero p] (f: ZMod (p^(k * N)) → ℂ): ℝ :=
  (∑ u: ZMod (p^N),
    avgLpNorm ((k * (k + 1):ℕ):ℝ) (padicExt p k N (padicRestrict p k N N u f))^2) ^
      ((1:ℝ) / 2)

set_option maxHeartbeats 3200000 in
theorem padicClassL2Norm_nonneg (p k N a:ℕ) [NeZero p] (ξ: ZMod (p^a))
    (f: ZMod (p^(k * N)) → ℂ): 0 ≤ padicClassL2Norm p k N a ξ f := by
  unfold padicClassL2Norm
  exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _

set_option maxHeartbeats 3200000 in
theorem padicFullL2Norm_nonneg (p k N:ℕ) [NeZero p] (f: ZMod (p^(k * N)) → ℂ) :
    0 ≤ padicFullL2Norm p k N f := by
  unfold padicFullL2Norm
  exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _

set_option maxHeartbeats 3200000 in
theorem padicClassL2Norm_le_full (p k N a:ℕ) [NeZero p] (ξ: ZMod (p^a))
    (f: ZMod (p^(k * N)) → ℂ) :
    padicClassL2Norm p k N a ξ f ≤ padicFullL2Norm p k N f := by
  unfold padicClassL2Norm padicFullL2Norm
  exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _) (by norm_num)

set_option maxHeartbeats 3200000 in
theorem padicRestrict_idemp_finer (p k N a a':ℕ) (haa': a ≤ a')
    (ξ: ZMod (p^a)) (u: ZMod (p^a')) (f: ZMod (p^(k * N)) → ℂ) :
    padicRestrict p k N a' u (padicRestrict p k N a ξ f) =
      if u.val % p^a = ξ.val % p^a then padicRestrict p k N a' u f else 0 := by
  have hdiv: p^a ∣ p^a' := pow_dvd_pow p haa'
  ext n
  by_cases hu: u.val % p^a = ξ.val % p^a
  · simp only [hu, ↓reduceIte, padicRestrict]
    by_cases hn: n.val % p^a' = u.val % p^a'
    · have hn': n.val % p^a = ξ.val % p^a := by
        have := congrArg (· % p^a) hn
        simp only [Nat.mod_mod_of_dvd _ hdiv] at this
        exact this.trans hu
      simp [hn, hn']
    · simp [hn]
  · simp only [hu, ↓reduceIte, Pi.zero_apply, padicRestrict]
    by_cases hn: n.val % p^a' = u.val % p^a'
    · have hn': n.val % p^a ≠ ξ.val % p^a := by
        intro h
        apply hu
        have := congrArg (· % p^a) hn
        simp only [Nat.mod_mod_of_dvd _ hdiv] at this
        exact this.symm.trans h
      simp [hn, hn']
    · simp [hn]

set_option maxHeartbeats 3200000 in
theorem padicFullL2Norm_restrict_eq (p k N a:ℕ) [NeZero p] (hk: 1 ≤ k) (ha: a ≤ N)
    (ξ: ZMod (p^a)) (f: ZMod (p^(k * N)) → ℂ) :
    padicFullL2Norm p k N (padicRestrict p k N a ξ f) = padicClassL2Norm p k N a ξ f := by
  have hqpos: (0:ℝ) < ((k * (k + 1):ℕ):ℝ) := by
    exact_mod_cast Nat.mul_pos hk (Nat.succ_pos k)
  unfold padicFullL2Norm padicClassL2Norm
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [padicRestrict_idemp_finer p k N a N ha ξ u f]
  split_ifs with h
  · rfl
  · have hzero: padicExt p k N 0 = fun _ ↦ 0 := funext (padicExt_zero p k N)
    rw [hzero, avgLpNorm_const hqpos, norm_zero, zero_pow (by decide)]

noncomputable def padicDecouplingConst (p k N:ℕ) [NeZero p]: ℝ :=
  sInf { C: ℝ | 0 ≤ C ∧ ∀ f: ZMod (p^(k * N)) → ℂ,
    avgLpNorm ((k * (k + 1):ℕ):ℝ) (padicExt p k N f) ≤ C * padicFullL2Norm p k N f }

noncomputable def padicBilinearConst (p k r N a b:ℕ) [NeZero p]: ℝ :=
  sInf { C: ℝ | 0 ≤ C ∧ ∀ (f: ZMod (p^(k * N)) → ℂ)
    (ξ: ZMod (p^a)) (η: ZMod (p^b)),
    ξ.val % p ≠ η.val % p →
    ((∑ c: Fin k → ZMod (p^(k * N)),
        ‖padicExt p k N (padicRestrict p k N a ξ f) c‖^(r * (r + 1)) *
        ‖padicExt p k N (padicRestrict p k N b η f) c‖^(k * (k + 1) - r * (r + 1))) /
      (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ)) ^
        ((1:ℝ) / ((k * (k + 1):ℕ):ℝ)) ≤
      C *
        padicClassL2Norm p k N a ξ f^(((r * (r + 1):ℕ):ℝ) / ((k * (k + 1):ℕ):ℝ)) *
        padicClassL2Norm p k N b η f ^
          (((k * (k + 1) - r * (r + 1):ℕ):ℝ) / ((k * (k + 1):ℕ):ℝ)) }

set_option maxHeartbeats 3200000 in
private theorem padicExt_trivial_decoupling (p k N:ℕ) [NeZero p] (hk: 1 ≤ k)
    (f: ZMod (p^(k * N)) → ℂ) :
    avgLpNorm ((k * (k + 1):ℕ):ℝ) (padicExt p k N f) ≤
      (p:ℝ)^((N:ℝ) / 2) * padicFullL2Norm p k N f := by
  set q: ℕ := k * (k + 1)
  have hqpos: 0 < q := Nat.mul_pos hk (Nat.succ_pos k)
  have hq1: (1:ℝ) ≤ (q:ℝ) := by exact_mod_cast hqpos
  have hsplit: ∀ c: Fin k → ZMod (p^(k * N)),
      ‖padicExt p k N f c‖ ≤
        ∑ u: ZMod (p^N), ‖padicExt p k N (padicRestrict p k N N u f) c‖ := by
    intro c
    have hfun: f = fun n ↦ ∑ u: ZMod (p^N), padicRestrict p k N N u f n := by
      ext n; exact (padicRestrict_partition p k N N f n).symm
    conv_lhs => rw [hfun, padicExt_sum]
    exact norm_sum_le _ _
  have h1: avgLpNorm (q:ℝ) (padicExt p k N f) ≤
      ∑ u: ZMod (p^N), avgLpNorm (q:ℝ) (padicExt p k N (padicRestrict p k N N u f)) := by
    calc
      avgLpNorm (q:ℝ) (padicExt p k N f)
          ≤ ((∑ c: Fin k → ZMod (p^(k * N)),
              (∑ u: ZMod (p^N),
                ‖padicExt p k N (padicRestrict p k N N u f) c‖)^(q:ℝ)) /
              (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ))^(1 / (q:ℝ)) := by
            unfold avgLpNorm
            exact Real.rpow_le_rpow
              (div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
                (Nat.cast_nonneg _))
              (div_le_div_of_nonneg_right
                (Finset.sum_le_sum fun c _ ↦
                  Real.rpow_le_rpow (norm_nonneg _) (hsplit c) (by positivity))
                (Nat.cast_nonneg _))
              (by positivity)
      _ ≤ ∑ u: ZMod (p^N),
            avgLpNorm (q:ℝ) (padicExt p k N (padicRestrict p k N N u f)) :=
            avg_minkowski_le Finset.univ hq1 _ (fun _ _ _ ↦ norm_nonneg _)
  have hcs := finset_sum_pow_le_card_pow_mul_sum_pow Finset.univ (m := 2) (by decide)
    (fun u: ZMod (p^N) ↦ avgLpNorm (q:ℝ) (padicExt p k N (padicRestrict p k N N u f)))
    (fun _ _ ↦ avgLpNorm_nonneg _ _)
  simp only [Finset.card_univ, ZMod.card, show 2 - 1 = 1 from rfl, pow_one] at hcs
  have hcs_rpow := Real.rpow_le_rpow (sq_nonneg _) hcs (by norm_num: (0:ℝ) ≤ 1 / 2)
  rw [← Real.rpow_natCast,← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ avgLpNorm_nonneg _ _),
    show ((2:ℕ):ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one,
    Real.mul_rpow (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hcs_rpow
  have hcard: ((p^N:ℕ):ℝ)^((1:ℝ) / 2) = (p:ℝ)^((N:ℝ) / 2) := by
    rw [Nat.cast_pow,← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg p)]
    congr 1; ring
  rw [hcard] at hcs_rpow
  exact h1.trans hcs_rpow

set_option maxHeartbeats 3200000 in
theorem padicDecouplingConst_nonneg (p k N:ℕ) [NeZero p] :
    0 ≤ padicDecouplingConst p k N :=
  Real.sInf_nonneg fun _ hC ↦ hC.1

set_option maxHeartbeats 3200000 in
theorem padicDecouplingConst_le_pow_half (p k N:ℕ) [NeZero p] (hk: 1 ≤ k) :
    padicDecouplingConst p k N ≤ (p:ℝ)^((N:ℝ) / 2) :=
  csInf_le ⟨0, fun _ hC ↦ hC.1⟩ ⟨Real.rpow_nonneg (Nat.cast_nonneg p) _,
    fun f ↦ padicExt_trivial_decoupling p k N hk f⟩

set_option maxHeartbeats 3200000 in
theorem avgLpNorm_padicExt_le (p k N:ℕ) [NeZero p] (hk: 1 ≤ k)
    (f: ZMod (p^(k * N)) → ℂ) :
    avgLpNorm ((k * (k + 1):ℕ):ℝ) (padicExt p k N f) ≤
      padicDecouplingConst p k N * padicFullL2Norm p k N f := by
  have hne: { C: ℝ | 0 ≤ C ∧ ∀ g: ZMod (p^(k * N)) → ℂ,
      avgLpNorm ((k * (k + 1):ℕ):ℝ) (padicExt p k N g) ≤
        C * padicFullL2Norm p k N g }.Nonempty :=
    ⟨(p:ℝ)^((N:ℝ) / 2), Real.rpow_nonneg (Nat.cast_nonneg p) _,
      fun g ↦ padicExt_trivial_decoupling p k N hk g⟩
  by_cases h0: padicFullL2Norm p k N f = 0
  · have hC := padicExt_trivial_decoupling p k N hk f
    rw [h0, mul_zero] at hC
    rw [h0, mul_zero]; exact hC
  · have hpos: 0 < padicFullL2Norm p k N f :=
      lt_of_le_of_ne (padicFullL2Norm_nonneg p k N f) (Ne.symm h0)
    rw [← div_le_iff₀ hpos]
    exact le_csInf hne fun C hC ↦ (div_le_iff₀ hpos).mpr (hC.2 f)

set_option maxHeartbeats 3200000 in
theorem padicDecouplingConst_le_of_forall (p k N:ℕ) [NeZero p] {C: ℝ} (hC0: 0 ≤ C)
    (hC: ∀ f: ZMod (p^(k * N)) → ℂ,
      avgLpNorm ((k * (k + 1):ℕ):ℝ) (padicExt p k N f) ≤ C * padicFullL2Norm p k N f) :
    padicDecouplingConst p k N ≤ C :=
  csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hC0, hC⟩

set_option maxHeartbeats 3200000 in
theorem one_le_padicDecouplingConst (p k N:ℕ) [NeZero p] (hk: 1 ≤ k) :
    1 ≤ padicDecouplingConst p k N := by
  let f: ZMod (p^(k * N)) → ℂ := fun n ↦ if n = 0 then 1 else 0
  have hqpos: (0:ℝ) < ((k * (k + 1):ℕ):ℝ) := by
    exact_mod_cast Nat.mul_pos hk (Nat.succ_pos k)
  have hEf: ∀ c, padicExt p k N f c = 1 := by
    intro c
    simp [padicExt, f, zero_pow (Nat.succ_ne_zero _)]
  have hLHS: avgLpNorm ((k * (k + 1):ℕ):ℝ) (padicExt p k N f) = 1 := by
    have heq: padicExt p k N f = fun _ ↦ (1:ℂ) := funext hEf
    rw [heq, avgLpNorm_const hqpos, norm_one]
  have hRHS: padicFullL2Norm p k N f = 1 := by
    unfold padicFullL2Norm
    rw [Finset.sum_eq_single (0: ZMod (p^N))]
    · have hr0: padicRestrict p k N N 0 f = f := by
        ext n; by_cases hn: n = 0 <;> simp [padicRestrict, f, hn]
      rw [hr0, hLHS]; norm_num
    · intro u _ hu
      have hru: padicRestrict p k N N u f = 0 := by
        ext n
        by_cases hn: n = 0
        · subst hn
          have hu0: u.val % p^N ≠ 0 := by
            rw [Nat.mod_eq_of_lt (ZMod.val_lt u)]
            intro hv; exact hu ((ZMod.val_eq_zero u).mp hv)
          simp [padicRestrict, f, hu0.symm]
        · simp [padicRestrict, f, hn]
      rw [hru]
      have: padicExt p k N 0 = fun _ ↦ 0 := funext (padicExt_zero p k N)
      rw [this, avgLpNorm_const hqpos, norm_zero, zero_pow (by decide)]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h := avgLpNorm_padicExt_le p k N hk f
  rw [hLHS, hRHS, mul_one] at h
  exact h

set_option maxHeartbeats 3200000 in
theorem padicDecouplingConst_deg_one (p N:ℕ) [NeZero p] :
    padicDecouplingConst p 1 N ≤ 1 := by
  apply padicDecouplingConst_le_of_forall p 1 N zero_le_one
  intro f
  rw [one_mul (padicFullL2Norm p 1 N f)]
  have h1N: 1 * N = N := one_mul N
  have hsq: avgLpNorm ((1 * (1 + 1):ℕ):ℝ) (padicExt p 1 N f)^2 =
      padicFullL2Norm p 1 N f^2 := by
    rw [avgLpNorm_pow_nat (by decide)]
    have hfull: padicFullL2Norm p 1 N f^2 =
        ∑ u: ZMod (p^N),
          avgLpNorm ((1 * (1 + 1):ℕ):ℝ) (padicExt p 1 N (padicRestrict p 1 N N u f))^2 := by
      unfold padicFullL2Norm
      rw [← Real.rpow_natCast,← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        show (1 / 2:ℝ) * (2:ℕ) = 1 by norm_num, Real.rpow_one]
    rw [hfull]
    have hterm: ∀ u: ZMod (p^N),
        avgLpNorm ((1 * (1 + 1):ℕ):ℝ) (padicExt p 1 N (padicRestrict p 1 N N u f))^2 =
          ‖f (u.val: ZMod (p^(1 * N)))‖^2 := by
      intro u
      have hu_eq: ∀ c: Fin 1 → ZMod (p^(1 * N)),
          ‖padicExt p 1 N (padicRestrict p 1 N N u f) c‖ = ‖f (u.val: ZMod (p^(1 * N)))‖ := by
        intro c
        have hsum: padicExt p 1 N (padicRestrict p 1 N N u f) c =
            f (u.val: ZMod (p^(1 * N))) *
              zmodChar (p^(1 * N)) (c 0 * (u.val: ZMod (p^(1 * N)))) := by
          unfold padicExt
          rw [Finset.sum_eq_single (u.val: ZMod (p^(1 * N)))]
          · have hval: ((u.val: ZMod (p^(1 * N))).val) = u.val := by
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
              simpa [h1N] using ZMod.val_lt u
            simp only [padicRestrict, hval, ↓reduceIte]
            simp
          · intro n _ hne
            simp only [padicRestrict, ite_mul, zero_mul, ite_eq_right_iff]
            intro hmod
            exfalso; apply hne
            have hlt1: n.val < p^N := by simpa [h1N] using ZMod.val_lt n
            have hlt2: u.val < p^N := ZMod.val_lt u
            rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
            apply ZMod.val_injective (p^(1 * N))
            rw [hmod, ZMod.val_natCast, Nat.mod_eq_of_lt]
            simpa [h1N] using hlt2
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum, norm_mul, norm_zmodChar, mul_one]
      rw [avgLpNorm_pow_nat (by decide)]
      simp only [hu_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard: (Fintype.card (Fin 1 → ZMod (p^(1 * N))):ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      exact mul_div_cancel_left₀ _ hcard
    simp_rw [hterm]

    have hparseval :
        (∑ c: Fin 1 → ZMod (p^(1 * N)), (‖padicExt p 1 N f c‖^2:ℂ)) =
          (p^(1 * N):ℂ) * ∑ n: ZMod (p^(1 * N)), (‖f n‖^2:ℂ) := by
      have hexp: ∀ c: Fin 1 → ZMod (p^(1 * N)),
          (‖padicExt p 1 N f c‖^2:ℂ) =
            ∑ n: ZMod (p^(1 * N)), ∑ m: ZMod (p^(1 * N)),
              f n * starRingEnd ℂ (f m) * zmodChar (p^(1 * N)) ((n - m) * c 0) := by
        intro c
        rw [← Complex.mul_conj', padicExt, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [Fin.sum_univ_one, Fin.val_zero, zero_add, pow_one, map_mul,
          ← zmodChar_neg]
        calc
          f n * zmodChar (p^(1 * N)) (c 0 * n) *
              (starRingEnd ℂ (f m) * zmodChar (p^(1 * N)) (-(c 0 * m)))
              = f n * starRingEnd ℂ (f m) *
                  (zmodChar (p^(1 * N)) (c 0 * n) * zmodChar (p^(1 * N)) (-(c 0 * m))) := by
                ring
          _ = f n * starRingEnd ℂ (f m) * zmodChar (p^(1 * N)) (c 0 * n + -(c 0 * m)) := by
                rw [← zmodChar_add]
          _ = f n * starRingEnd ℂ (f m) * zmodChar (p^(1 * N)) ((n - m) * c 0) := by
                congr 2; ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      calc
        ∑ n: ZMod (p^(1 * N)), ∑ c: Fin 1 → ZMod (p^(1 * N)),
            ∑ m: ZMod (p^(1 * N)),
              f n * starRingEnd ℂ (f m) * zmodChar (p^(1 * N)) ((n - m) * c 0)
            = ∑ n: ZMod (p^(1 * N)), ∑ m: ZMod (p^(1 * N)),
                f n * starRingEnd ℂ (f m) *
                  ∑ c: Fin 1 → ZMod (p^(1 * N)), zmodChar (p^(1 * N)) ((n - m) * c 0) := by
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [← Finset.mul_sum]
        _ = ∑ n: ZMod (p^(1 * N)), ∑ m: ZMod (p^(1 * N)),
              f n * starRingEnd ℂ (f m) *
                (if n - m = 0 then ((p^(1 * N):ℕ):ℂ) else 0) := by
              refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
              congr 1
              have heq := Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ZMod (p^(1 * N))))
                (fun c: Fin 1 → ZMod (p^(1 * N)) ↦ zmodChar (p^(1 * N)) ((n - m) * c 0))
                (fun x: ZMod (p^(1 * N)) ↦ zmodChar (p^(1 * N)) ((n - m) * x))
                (fun _ ↦ rfl)
              rw [heq, sum_zmodChar_mul]
        _ = (p^(1 * N):ℂ) * ∑ n: ZMod (p^(1 * N)), (‖f n‖^2:ℂ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              rw [Finset.sum_eq_single n]
              · simp [Complex.mul_conj', mul_comm]
              · intro m _ hmn
                have: n - m ≠ 0 := sub_ne_zero.mpr hmn.symm
                simp [this]
              · intro h; exact absurd (Finset.mem_univ n) h
    have hparsevalR :
        ∑ c: Fin 1 → ZMod (p^(1 * N)), ‖padicExt p 1 N f c‖^2 =
          (p^(1 * N):ℝ) * ∑ n: ZMod (p^(1 * N)), ‖f n‖^2 := by
      exact Complex.ofReal_injective (by simpa using hparseval)
    rw [hparsevalR]
    have hcard: (Fintype.card (Fin 1 → ZMod (p^(1 * N))):ℝ) = (p^(1 * N):ℝ) := by
      simp [ZMod.card]
    have hpne: (p^(1 * N):ℝ) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne p))
    rw [hcard, mul_div_cancel_left₀ _ hpne]
    let e: ZMod (p^(1 * N)) ≃ ZMod (p^N) :=
      { toFun := fun n ↦ (n.val: ZMod (p^N))
        invFun := fun u ↦ (u.val: ZMod (p^(1 * N)))
        left_inv := fun n ↦ by
          apply ZMod.val_injective (p^(1 * N))
          have hlt: n.val < p^N := by simpa [h1N] using ZMod.val_lt n
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt,
            Nat.mod_eq_of_lt (ZMod.val_lt n)]
        right_inv := fun u ↦ by
          apply ZMod.val_injective (p^N)
          have hlt: u.val < p^(1 * N) := by simpa [h1N] using ZMod.val_lt u
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt,
            Nat.mod_eq_of_lt (ZMod.val_lt u)] }
    refine Fintype.sum_equiv e _ _ fun n ↦ ?_
    exact congrArg (fun x ↦ ‖f x‖^2) (e.left_inv n).symm
  nlinarith [avgLpNorm_nonneg ((1 * (1 + 1):ℕ):ℝ) (padicExt p 1 N f),
    padicFullL2Norm_nonneg p 1 N f]

set_option maxHeartbeats 3200000 in
private theorem padicBilinear_trivial_bound (p k r N a b:ℕ) [NeZero p]
    (hr1: 1 ≤ r) (hrk: r < k) (ha: a ≤ N) (hb: b ≤ N)
    (f: ZMod (p^(k * N)) → ℂ) (ξ: ZMod (p^a)) (η: ZMod (p^b)) :
    ((∑ c: Fin k → ZMod (p^(k * N)),
        ‖padicExt p k N (padicRestrict p k N a ξ f) c‖^(r * (r + 1)) *
        ‖padicExt p k N (padicRestrict p k N b η f) c‖^(k * (k + 1) - r * (r + 1))) /
      (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ)) ^
        ((1:ℝ) / ((k * (k + 1):ℕ):ℝ)) ≤
      padicDecouplingConst p k N *
        padicClassL2Norm p k N a ξ f^(((r * (r + 1):ℕ):ℝ) / ((k * (k + 1):ℕ):ℝ)) *
        padicClassL2Norm p k N b η f ^
          (((k * (k + 1) - r * (r + 1):ℕ):ℝ) / ((k * (k + 1):ℕ):ℝ)) := by
  set q: ℕ := k * (k + 1)
  set er: ℕ := r * (r + 1)
  have hk: 1 ≤ k := by omega
  have hqpos: 0 < q := Nat.mul_pos hk (Nat.succ_pos k)
  have her_pos: 0 < er := Nat.mul_pos hr1 (Nat.succ_pos r)
  have her_lt: er < q := by
    have: r + 1 ≤ k + 1 := Nat.add_le_add_right (Nat.le_of_lt hrk) 1
    exact Nat.mul_lt_mul_of_lt_of_le hrk this (Nat.succ_pos k)
  set θ: ℝ := (er:ℝ) / (q:ℝ)
  have hθ0: 0 < θ := div_pos (Nat.cast_pos.mpr her_pos) (Nat.cast_pos.mpr hqpos)
  have hθ1: θ < 1 := (div_lt_one (Nat.cast_pos.mpr hqpos)).mpr (Nat.cast_lt.mpr her_lt)
  have h1θ: 1 - θ = ((q - er:ℕ):ℝ) / (q:ℝ) := by
    rw [Nat.cast_sub her_lt.le, sub_div, div_self (Nat.cast_ne_zero.mpr hqpos.ne')]
  have hterm: ∀ c: Fin k → ZMod (p^(k * N)),
      ‖padicExt p k N (padicRestrict p k N a ξ f) c‖^er *
        ‖padicExt p k N (padicRestrict p k N b η f) c‖^(q - er) =
      (‖padicExt p k N (padicRestrict p k N a ξ f) c‖^q)^θ *
        (‖padicExt p k N (padicRestrict p k N b η f) c‖^q)^(1 - θ) := by
    intro c
    rw [← Real.rpow_natCast _ q,← Real.rpow_natCast _ q,
      ← Real.rpow_mul (norm_nonneg _),← Real.rpow_mul (norm_nonneg _),
      h1θ, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hqpos.ne'),
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hqpos.ne'),
      Real.rpow_natCast, Real.rpow_natCast]
  simp_rw [hterm]
  have hhold := avg_holder_le hθ0 hθ1
    (fun c ↦ ‖padicExt p k N (padicRestrict p k N a ξ f) c‖^q)
    (fun c ↦ ‖padicExt p k N (padicRestrict p k N b η f) c‖^q)
    (fun _ ↦ pow_nonneg (norm_nonneg _) _) (fun _ ↦ pow_nonneg (norm_nonneg _) _)
  have hpow := Real.rpow_le_rpow
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (Real.rpow_nonneg (pow_nonneg (norm_nonneg _) _) _)
        (Real.rpow_nonneg (pow_nonneg (norm_nonneg _) _) _)) (Nat.cast_nonneg _))
    hhold (by positivity: (0:ℝ) ≤ 1 / (q:ℝ))
  have havgA0: 0 ≤ (∑ x, ‖padicExt p k N (padicRestrict p k N a ξ f) x‖^q) /
      (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _) (Nat.cast_nonneg _)
  have havgB0: 0 ≤ (∑ x, ‖padicExt p k N (padicRestrict p k N b η f) x‖^q) /
      (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _) (Nat.cast_nonneg _)
  rw [Real.mul_rpow (Real.rpow_nonneg havgA0 _) (Real.rpow_nonneg havgB0 _),
    ← Real.rpow_mul havgA0,← Real.rpow_mul havgB0,
    mul_comm θ, mul_comm (1 - θ),
    Real.rpow_mul havgA0, Real.rpow_mul havgB0] at hpow
  have hA: ((∑ c, ‖padicExt p k N (padicRestrict p k N a ξ f) c‖^q) /
      (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ))^(1 / (q:ℝ)) =
      avgLpNorm (q:ℝ) (padicExt p k N (padicRestrict p k N a ξ f)) := by
    unfold avgLpNorm; congr 2; refine Finset.sum_congr rfl fun _ _ ↦ (Real.rpow_natCast _ _).symm
  have hB: ((∑ c, ‖padicExt p k N (padicRestrict p k N b η f) c‖^q) /
      (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ))^(1 / (q:ℝ)) =
      avgLpNorm (q:ℝ) (padicExt p k N (padicRestrict p k N b η f)) := by
    unfold avgLpNorm; congr 2; refine Finset.sum_congr rfl fun _ _ ↦ (Real.rpow_natCast _ _).symm
  rw [hA, hB] at hpow
  have hDa := avgLpNorm_padicExt_le p k N hk (padicRestrict p k N a ξ f)
  have hDb := avgLpNorm_padicExt_le p k N hk (padicRestrict p k N b η f)
  rw [padicFullL2Norm_restrict_eq p k N a hk ha ξ f] at hDa
  rw [padicFullL2Norm_restrict_eq p k N b hk hb η f] at hDb
  have h2: avgLpNorm (q:ℝ) (padicExt p k N (padicRestrict p k N a ξ f))^θ *
      avgLpNorm (q:ℝ) (padicExt p k N (padicRestrict p k N b η f))^(1 - θ) ≤
      (padicDecouplingConst p k N * padicClassL2Norm p k N a ξ f)^θ *
      (padicDecouplingConst p k N * padicClassL2Norm p k N b η f)^(1 - θ) :=
    mul_le_mul
      (Real.rpow_le_rpow (avgLpNorm_nonneg _ _) hDa hθ0.le)
      (Real.rpow_le_rpow (avgLpNorm_nonneg _ _) hDb (sub_nonneg.mpr hθ1.le))
      (Real.rpow_nonneg (avgLpNorm_nonneg _ _) _)
      (Real.rpow_nonneg (mul_nonneg (padicDecouplingConst_nonneg _ _ _)
        (padicClassL2Norm_nonneg _ _ _ _ _ _)) _)
  rw [Real.mul_rpow (padicDecouplingConst_nonneg p k N) (padicClassL2Norm_nonneg _ _ _ _ _ _),
    Real.mul_rpow (padicDecouplingConst_nonneg p k N) (padicClassL2Norm_nonneg _ _ _ _ _ _)] at h2
  have hDpow: padicDecouplingConst p k N^θ * padicDecouplingConst p k N^(1 - θ) =
      padicDecouplingConst p k N := by
    have hDpos: 0 < padicDecouplingConst p k N :=
      lt_of_lt_of_le zero_lt_one (one_le_padicDecouplingConst p k N hk)
    rw [← Real.rpow_add hDpos, add_sub_cancel, Real.rpow_one]
  calc
    _ ≤ _ := hpow.trans h2
    _ = (padicDecouplingConst p k N^θ * padicDecouplingConst p k N^(1 - θ)) *
        padicClassL2Norm p k N a ξ f^θ *
        padicClassL2Norm p k N b η f^(1 - θ) := by ring
    _ = padicDecouplingConst p k N *
        padicClassL2Norm p k N a ξ f^θ *
        padicClassL2Norm p k N b η f^(1 - θ) := by rw [hDpow]
    _ = _ := by rw [h1θ]

set_option maxHeartbeats 3200000 in
theorem padicBilinearConst_nonneg (p k r N a b:ℕ) [NeZero p] :
    0 ≤ padicBilinearConst p k r N a b :=
  Real.sInf_nonneg fun _ hC ↦ hC.1

set_option maxHeartbeats 3200000 in
theorem padicBilinearConst_le_of_forall (p k r N a b:ℕ) [NeZero p] {C: ℝ} (hC0: 0 ≤ C)
    (hC: ∀ (f: ZMod (p^(k * N)) → ℂ) (ξ: ZMod (p^a)) (η: ZMod (p^b)),
      ξ.val % p ≠ η.val % p →
      ((∑ c: Fin k → ZMod (p^(k * N)),
          ‖padicExt p k N (padicRestrict p k N a ξ f) c‖^(r * (r + 1)) *
          ‖padicExt p k N (padicRestrict p k N b η f) c‖^(k * (k + 1) - r * (r + 1))) /
        (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ)) ^
          ((1:ℝ) / ((k * (k + 1):ℕ):ℝ)) ≤
        C *
          padicClassL2Norm p k N a ξ f^(((r * (r + 1):ℕ):ℝ) / ((k * (k + 1):ℕ):ℝ)) *
          padicClassL2Norm p k N b η f ^
            (((k * (k + 1) - r * (r + 1):ℕ):ℝ) / ((k * (k + 1):ℕ):ℝ))) :
    padicBilinearConst p k r N a b ≤ C :=
  csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hC0, hC⟩

set_option maxHeartbeats 3200000 in
theorem padicBilinear_le_padicBilinearConst (p k r N a b:ℕ) [NeZero p]
    (hr1: 1 ≤ r) (hrk: r < k) (ha: a ≤ N) (hb: b ≤ N)
    (f: ZMod (p^(k * N)) → ℂ) (ξ: ZMod (p^a)) (η: ZMod (p^b))
    (hsep: ξ.val % p ≠ η.val % p) :
    ((∑ c: Fin k → ZMod (p^(k * N)),
        ‖padicExt p k N (padicRestrict p k N a ξ f) c‖^(r * (r + 1)) *
        ‖padicExt p k N (padicRestrict p k N b η f) c‖^(k * (k + 1) - r * (r + 1))) /
      (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ)) ^
        ((1:ℝ) / ((k * (k + 1):ℕ):ℝ)) ≤
      padicBilinearConst p k r N a b *
        padicClassL2Norm p k N a ξ f^(((r * (r + 1):ℕ):ℝ) / ((k * (k + 1):ℕ):ℝ)) *
        padicClassL2Norm p k N b η f ^
          (((k * (k + 1) - r * (r + 1):ℕ):ℝ) / ((k * (k + 1):ℕ):ℝ)) := by
  have hne: { C: ℝ | 0 ≤ C ∧ ∀ (g: ZMod (p^(k * N)) → ℂ)
      (ξ': ZMod (p^a)) (η': ZMod (p^b)),
      ξ'.val % p ≠ η'.val % p →
      ((∑ c: Fin k → ZMod (p^(k * N)),
          ‖padicExt p k N (padicRestrict p k N a ξ' g) c‖^(r * (r + 1)) *
          ‖padicExt p k N (padicRestrict p k N b η' g) c‖^(k * (k + 1) - r * (r + 1))) /
        (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ)) ^
          ((1:ℝ) / ((k * (k + 1):ℕ):ℝ)) ≤
        C *
          padicClassL2Norm p k N a ξ' g^(((r * (r + 1):ℕ):ℝ) / ((k * (k + 1):ℕ):ℝ)) *
          padicClassL2Norm p k N b η' g ^
            (((k * (k + 1) - r * (r + 1):ℕ):ℝ) / ((k * (k + 1):ℕ):ℝ)) }.Nonempty :=
    ⟨padicDecouplingConst p k N, padicDecouplingConst_nonneg p k N,
      fun g ξ' η' _ ↦ padicBilinear_trivial_bound p k r N a b hr1 hrk ha hb g ξ' η'⟩
  let R: ℝ := padicClassL2Norm p k N a ξ f^(((r * (r + 1):ℕ):ℝ) / ((k * (k + 1):ℕ):ℝ)) *
    padicClassL2Norm p k N b η f ^
      (((k * (k + 1) - r * (r + 1):ℕ):ℝ) / ((k * (k + 1):ℕ):ℝ))
  have hR0: 0 ≤ R := mul_nonneg (Real.rpow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _)
    (Real.rpow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _)
  rw [mul_assoc]
  change _ ≤ padicBilinearConst p k r N a b * R
  by_cases h0: R = 0
  · have htriv := padicBilinear_trivial_bound p k r N a b hr1 hrk ha hb f ξ η
    rw [mul_assoc] at htriv
    change _ ≤ padicDecouplingConst p k N * R at htriv
    rw [h0, mul_zero] at htriv ⊢; exact htriv
  · have hpos: 0 < R := lt_of_le_of_ne hR0 (Ne.symm h0)
    rw [← div_le_iff₀ hpos]
    exact le_csInf hne fun C hC ↦ (div_le_iff₀ hpos).mpr (by
      have h := hC.2 f ξ η hsep
      rw [mul_assoc] at h
      exact h)

set_option maxHeartbeats 3200000 in
theorem one_le_padicBilinearConst (p k r N a b:ℕ) [NeZero p] (hp: 2 ≤ p)
    (hr1: 1 ≤ r) (hrk: r < k) (ha1: 1 ≤ a) (hb1: 1 ≤ b) (ha: a ≤ N) (hb: b ≤ N) :
    1 ≤ padicBilinearConst p k r N a b := by
  have hk: 1 ≤ k := by omega
  have hqpos: (0:ℝ) < ((k * (k + 1):ℕ):ℝ) := by
    exact_mod_cast Nat.mul_pos hk (Nat.succ_pos k)
  let ξ: ZMod (p^a) := 0
  let η: ZMod (p^b) := 1
  have h1lt_b: 1 < p^b := one_lt_pow₀ (by omega: 1 < p) (by omega)
  have h1lt_kN: 1 < p^(k * N) := one_lt_pow₀ (by omega: 1 < p) (by nlinarith)
  have h1lt_N: 1 < p^N := one_lt_pow₀ (by omega: 1 < p) (by omega)
  have hξv: ξ.val = 0 := ZMod.val_zero
  have hηv: η.val = 1 := by
    have: (1: ZMod (p^b)) = ((1:ℕ): ZMod (p^b)) := Nat.cast_one.symm
    rw [show η = ((1:ℕ): ZMod (p^b)) from this, ZMod.val_natCast, Nat.mod_eq_of_lt h1lt_b]
  have hsep: ξ.val % p ≠ η.val % p := by
    rw [hξv, hηv, Nat.zero_mod, Nat.mod_eq_of_lt (by omega: 1 < p)]; omega
  let f: ZMod (p^(k * N)) → ℂ := fun n ↦ if n = 0 ∨ n = 1 then 1 else 0
  have hval1: (1: ZMod (p^(k * N))).val = 1 := by
    rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt h1lt_kN]
  have h1lt_a: 1 < p^a := one_lt_pow₀ (by omega: 1 < p) (by omega)
  have hEξ: ∀ c, ‖padicExt p k N (padicRestrict p k N a ξ f) c‖ = 1 := by
    intro c
    have hsum: padicExt p k N (padicRestrict p k N a ξ f) c = 1 := by
      unfold padicExt
      rw [Finset.sum_eq_single (0: ZMod (p^(k * N)))]
      · simp [padicRestrict, f, hξv, zero_pow (Nat.succ_ne_zero _)]
      · intro n _ hn0
        by_cases hn1: n = 1
        · subst hn1
          have hne: (1: ZMod (p^(k * N))).val % p^a ≠ ξ.val % p^a := by
            rw [hval1, hξv, Nat.zero_mod, Nat.mod_eq_of_lt h1lt_a]; omega
          simp [padicRestrict, hne]
        · simp [padicRestrict, f, hn0, hn1]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, norm_one]
  have hEη: ∀ c, ‖padicExt p k N (padicRestrict p k N b η f) c‖ = 1 := by
    intro c
    have hsum: padicExt p k N (padicRestrict p k N b η f) c =
        zmodChar (p^(k * N)) (∑ j: Fin k, c j) := by
      unfold padicExt
      rw [Finset.sum_eq_single (1: ZMod (p^(k * N)))]
      · simp [padicRestrict, f, hval1, hηv]
      · intro n _ hn1
        by_cases hn0: n = 0
        · subst hn0
          have hne: 0 ≠ η.val % p^b := by
            rw [hηv, Nat.mod_eq_of_lt h1lt_b]; omega
          simp [padicRestrict, hne]
        · simp [padicRestrict, f, hn0, hn1]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, norm_zmodChar]
  have hL2ξ: padicClassL2Norm p k N a ξ f = 1 := by
    unfold padicClassL2Norm
    rw [Finset.sum_eq_single (0: ZMod (p^N))]
    · have hr: ∀ c, ‖padicExt p k N (padicRestrict p k N N 0 f) c‖ = 1 := by
        intro c
        have hs: padicExt p k N (padicRestrict p k N N 0 f) c = 1 := by
          unfold padicExt
          rw [Finset.sum_eq_single (0: ZMod (p^(k * N)))]
          · simp [padicRestrict, f, zero_pow (Nat.succ_ne_zero _)]
          · intro n _ hn0
            by_cases hn1: n = 1
            · subst hn1
              have hne: (1: ZMod (p^(k * N))).val % p^N ≠ 0 := by
                rw [hval1, Nat.mod_eq_of_lt h1lt_N]; omega
              simp [padicRestrict, hne]
            · simp [padicRestrict, f, hn0, hn1]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hs, norm_one]
      have hnorm: avgLpNorm ((k * (k + 1):ℕ):ℝ)
          (padicExt p k N (padicRestrict p k N N 0 f)) = 1 := by
        unfold avgLpNorm
        simp only [hr, Real.one_rpow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        rw [div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), Real.one_rpow]
      rw [hnorm]; norm_num
    · intro u hu hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hξv, Nat.zero_mod] at hu
      have hru: padicRestrict p k N N u f = 0 := by
        ext n
        by_cases hn0: n = 0
        · subst hn0
          have hu0: u.val % p^N ≠ 0 := by
            rw [Nat.mod_eq_of_lt (ZMod.val_lt u)]
            intro hv; exact hne ((ZMod.val_eq_zero u).mp hv)
          simp [padicRestrict, f, hu0.symm]
        · by_cases hn1: n = 1
          · subst hn1
            have hu1: u.val % p^N ≠ 1 := by
              intro h1
              rw [Nat.mod_eq_of_lt (ZMod.val_lt u)] at h1
              rw [h1, Nat.mod_eq_of_lt h1lt_a] at hu; omega
            have: (1: ZMod (p^(k * N))).val % p^N ≠ u.val % p^N := by
              rw [hval1, Nat.mod_eq_of_lt h1lt_N]; exact hu1.symm
            simp [padicRestrict, f, this]
          · simp [padicRestrict, f, hn0, hn1]
      rw [hru]
      have: padicExt p k N 0 = fun _ ↦ 0 := funext (padicExt_zero p k N)
      rw [this, avgLpNorm_const hqpos, norm_zero, zero_pow (by decide)]
    · intro h
      exfalso; apply h
      simp [hξv]
  have hL2η: padicClassL2Norm p k N b η f = 1 := by
    unfold padicClassL2Norm
    have h1valN: (1: ZMod (p^N)).val = 1 := by
      rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt h1lt_N]
    rw [Finset.sum_eq_single (1: ZMod (p^N))]
    · have hr: ∀ c, ‖padicExt p k N (padicRestrict p k N N 1 f) c‖ = 1 := by
        intro c
        have hs: padicExt p k N (padicRestrict p k N N 1 f) c =
            zmodChar (p^(k * N)) (∑ j: Fin k, c j) := by
          unfold padicExt
          rw [Finset.sum_eq_single (1: ZMod (p^(k * N)))]
          · simp [padicRestrict, f, hval1, h1valN]
          · intro n _ hn1
            by_cases hn0: n = 0
            · subst hn0
              have hne: 0 ≠ (1: ZMod (p^N)).val % p^N := by
                rw [h1valN, Nat.mod_eq_of_lt h1lt_N]; omega
              simp [padicRestrict, hne]
            · simp [padicRestrict, f, hn0, hn1]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hs, norm_zmodChar]
      have hnorm: avgLpNorm ((k * (k + 1):ℕ):ℝ)
          (padicExt p k N (padicRestrict p k N N 1 f)) = 1 := by
        unfold avgLpNorm
        simp only [hr, Real.one_rpow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        rw [div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), Real.one_rpow]
      rw [hnorm]; norm_num
    · intro u hu hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hηv] at hu
      have hru: padicRestrict p k N N u f = 0 := by
        ext n
        by_cases hn0: n = 0
        · subst hn0
          have hu0: u.val % p^N ≠ 0 := by
            intro h0
            rw [Nat.mod_eq_of_lt (ZMod.val_lt u)] at h0
            rw [h0, Nat.zero_mod, Nat.mod_eq_of_lt h1lt_b] at hu; omega
          simp [padicRestrict, f, hu0.symm]
        · by_cases hn1: n = 1
          · subst hn1
            have hu1: u.val % p^N ≠ 1 := by
              rw [Nat.mod_eq_of_lt (ZMod.val_lt u)]
              intro h1
              exact hne (ZMod.val_injective (p^N) (by rw [h1, h1valN]))
            have: (1: ZMod (p^(k * N))).val % p^N ≠ u.val % p^N := by
              rw [hval1, Nat.mod_eq_of_lt h1lt_N]; exact hu1.symm
            simp [padicRestrict, f, this]
          · simp [padicRestrict, f, hn0, hn1]
      rw [hru]
      have: padicExt p k N 0 = fun _ ↦ 0 := funext (padicExt_zero p k N)
      rw [this, avgLpNorm_const hqpos, norm_zero, zero_pow (by decide)]
    · intro h
      exfalso; apply h
      simp [h1valN, hηv]
  have hmain := padicBilinear_le_padicBilinearConst p k r N a b hr1 hrk ha hb f ξ η hsep
  have hcard: (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [hEξ, hEη, one_pow, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    div_self hcard, Real.one_rpow, hL2ξ, hL2η] at hmain
  linarith

set_option maxHeartbeats 3200000 in
theorem avgLpNorm_eq {α: Type*} [Fintype α] (q:ℝ) (g: α → ℂ) :
    avgLpNorm q g = ((∑ x: α, ‖g x‖^q) / (Fintype.card α:ℝ))^(1 / q) :=
  rfl

set_option maxHeartbeats 3200000 in
theorem padicExt_apply (p k N:ℕ) [NeZero p] (f: ZMod (p^(k * N)) → ℂ)
    (c: Fin k → ZMod (p^(k * N))) :
    padicExt p k N f c =
      ∑ n: ZMod (p^(k * N)),
        f n * zmodChar (p^(k * N)) (∑ j: Fin k, c j * n^(j.val + 1)) :=
  rfl

set_option maxHeartbeats 3200000 in
theorem padicRestrict_apply (p k N a:ℕ) (ξ: ZMod (p^a))
    (f: ZMod (p^(k * N)) → ℂ) (n: ZMod (p^(k * N))) :
    padicRestrict p k N a ξ f n =
      if n.val % p^a = ξ.val % p^a then f n else 0 :=
  rfl

set_option maxHeartbeats 3200000 in
theorem padicClassL2Norm_sq (p k N a:ℕ) [NeZero p] (ξ: ZMod (p^a))
    (f: ZMod (p^(k * N)) → ℂ) :
    padicClassL2Norm p k N a ξ f^2 =
      ∑ u ∈ Finset.univ.filter (fun u: ZMod (p^N) ↦ u.val % p^a = ξ.val % p^a),
        avgLpNorm ((k * (k + 1):ℕ):ℝ)
          (padicExt p k N (padicRestrict p k N N u f))^2 := by
  unfold padicClassL2Norm
  rw [← Real.rpow_natCast,← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    show (1 / 2:ℝ) * (2:ℕ) = 1 by norm_num, Real.rpow_one]

set_option maxHeartbeats 3200000 in
theorem padicFullL2Norm_sq (p k N:ℕ) [NeZero p] (f: ZMod (p^(k * N)) → ℂ) :
    padicFullL2Norm p k N f^2 =
      ∑ u: ZMod (p^N),
        avgLpNorm ((k * (k + 1):ℕ):ℝ)
          (padicExt p k N (padicRestrict p k N N u f))^2 := by
  unfold padicFullL2Norm
  rw [← Real.rpow_natCast,← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    show (1 / 2:ℝ) * (2:ℕ) = 1 by norm_num, Real.rpow_one]

set_option maxHeartbeats 3200000 in
theorem card_filter_zmod_mod (p a₀ a:ℕ) [NeZero p] (ha: a₀ ≤ a) (ξ: ZMod (p^a₀)) :
    (Finset.univ.filter (fun ξ': ZMod (p^a) ↦ ξ'.val % p^a₀ = ξ.val % p^a₀)).card =
      p^(a - a₀) := by
  have hppos: 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hpa0: 0 < p^a₀ := pow_pos hppos a₀
  have hpow: p^a₀ * p^(a - a₀) = p^a := by rw [← pow_add, Nat.add_sub_cancel' ha]
  have hcard: p^(a - a₀) = (Finset.univ: Finset (ZMod (p^(a - a₀)))).card := by
    simp [ZMod.card]
  rw [hcard]
  symm
  refine Finset.card_bij (fun (v: ZMod (p^(a - a₀))) _ ↦
      ((ξ.val + p^a₀ * v.val:ℕ): ZMod (p^a))) ?_ ?_ ?_
  · intro v _
    have hlt: ξ.val + p^a₀ * v.val < p^a := by
      have h1: ξ.val < p^a₀ := ZMod.val_lt ξ
      have h2: v.val + 1 ≤ p^(a - a₀) := ZMod.val_lt v
      calc ξ.val + p^a₀ * v.val
          < p^a₀ + p^a₀ * v.val := Nat.add_lt_add_right h1 _
        _ = p^a₀ * (v.val + 1) := by ring
        _ ≤ p^a₀ * p^(a - a₀) := Nat.mul_le_mul_left _ h2
        _ = p^a := hpow
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ZMod.val_natCast,
      Nat.mod_eq_of_lt hlt, Nat.add_mul_mod_self_left]
  · intro v₁ _ v₂ _ heq
    have hlt1: ξ.val + p^a₀ * v₁.val < p^a := by
      calc ξ.val + p^a₀ * v₁.val
          < p^a₀ + p^a₀ * v₁.val := Nat.add_lt_add_right (ZMod.val_lt ξ) _
        _ = p^a₀ * (v₁.val + 1) := by ring
        _ ≤ p^a₀ * p^(a - a₀) := Nat.mul_le_mul_left _ (ZMod.val_lt v₁)
        _ = p^a := hpow
    have hlt2: ξ.val + p^a₀ * v₂.val < p^a := by
      calc ξ.val + p^a₀ * v₂.val
          < p^a₀ + p^a₀ * v₂.val := Nat.add_lt_add_right (ZMod.val_lt ξ) _
        _ = p^a₀ * (v₂.val + 1) := by ring
        _ ≤ p^a₀ * p^(a - a₀) := Nat.mul_le_mul_left _ (ZMod.val_lt v₂)
        _ = p^a := hpow
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
    have hmul: p^a₀ * v₁.val = p^a₀ * v₂.val := Nat.add_left_cancel hv
    exact ZMod.val_injective (p^(a - a₀)) (Nat.eq_of_mul_eq_mul_left hpa0 hmul)
  · intro ξ' hξ'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hξ'
    have hdiv_lt: ξ'.val / p^a₀ < p^(a - a₀) := by
      rw [Nat.div_lt_iff_lt_mul hpa0, mul_comm, hpow]
      exact ZMod.val_lt ξ'
    refine ⟨((ξ'.val / p^a₀:ℕ): ZMod (p^(a - a₀))), Finset.mem_univ _, ?_⟩
    apply ZMod.val_injective (p^a)
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
    have hξmod: ξ.val % p^a₀ = ξ.val := Nat.mod_eq_of_lt (ZMod.val_lt ξ)
    have hrecon: ξ.val + p^a₀ * (ξ'.val / p^a₀) = ξ'.val := by
      rw [← hξmod,← hξ', add_comm]
      exact Nat.div_add_mod ξ'.val (p^a₀)
    rw [hrecon, Nat.mod_eq_of_lt (ZMod.val_lt ξ')]

set_option maxHeartbeats 3200000 in
theorem padicClassL2Norm_partition (p k N a₀ a:ℕ) [NeZero p] (ha₀a: a₀ ≤ a)
    (ξ: ZMod (p^a₀)) (f: ZMod (p^(k * N)) → ℂ) :
    ∑ ξ' ∈ Finset.univ.filter (fun ξ': ZMod (p^a) ↦ ξ'.val % p^a₀ = ξ.val % p^a₀),
        padicClassL2Norm p k N a ξ' f^2 =
      padicClassL2Norm p k N a₀ ξ f^2 := by
  have hdiv: p^a₀ ∣ p^a := pow_dvd_pow p ha₀a
  simp_rw [padicClassL2Norm_sq]
  have hinner: ∀ ξ': ZMod (p^a),
      ∑ u ∈ Finset.univ.filter (fun u: ZMod (p^N) ↦ u.val % p^a = ξ'.val % p^a),
        avgLpNorm ((k * (k + 1):ℕ):ℝ) (padicExt p k N (padicRestrict p k N N u f))^2 =
      ∑ u: ZMod (p^N),
        if u.val % p^a = ξ'.val % p^a then
          avgLpNorm ((k * (k + 1):ℕ):ℝ) (padicExt p k N (padicRestrict p k N N u f))^2
        else 0 := fun _ ↦ Finset.sum_filter _ _
  simp_rw [hinner]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu: u.val % p^a₀ = ξ.val % p^a₀
  · simp only [hu, ↓reduceIte]
    let ξ₀: ZMod (p^a) := (u.val: ZMod (p^a))
    have hξ₀_val: ξ₀.val = u.val % p^a := ZMod.val_natCast (n := p^a) u.val
    rw [Finset.sum_eq_single ξ₀]
    · have hmod: u.val % p^a = ξ₀.val % p^a := by rw [hξ₀_val, Nat.mod_mod]
      simp only [hmod, ↓reduceIte]
    · intro ξ' _ hne
      rw [ite_eq_right_iff]
      intro hmod
      exfalso; apply hne
      apply ZMod.val_injective (p^a)
      rw [hξ₀_val,← Nat.mod_eq_of_lt (ZMod.val_lt ξ'),← hmod]
    · intro hnot
      exfalso; apply hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hξ₀_val,
        Nat.mod_mod_of_dvd _ hdiv, hu]
  · simp only [hu, ↓reduceIte]
    refine Finset.sum_eq_zero fun ξ' hξ' ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hξ'
    rw [ite_eq_right_iff]
    intro hmod
    exfalso; apply hu
    have := congrArg (· % p^a₀) hmod
    simp only [Nat.mod_mod_of_dvd _ hdiv] at this
    exact this.trans hξ'

end MeasureTheory

namespace MeasureTheory

set_option maxHeartbeats 3200000 in
private lemma bilinear_exponents_props {k r: ℕ} (hr1: 1 ≤ r) (hrk: r < k) :
    1 ≤ k ∧ 0 < k * (k + 1) ∧ 0 < r * (r + 1) ∧ r * (r + 1) < k * (k + 1) :=
  ⟨by omega, Nat.mul_pos (by omega) (Nat.succ_pos k), Nat.mul_pos hr1 (Nat.succ_pos r),
    Nat.mul_lt_mul_of_lt_of_le hrk (Nat.add_le_add_right hrk.le 1) (Nat.succ_pos k)⟩

set_option maxHeartbeats 3200000 in
theorem padicBilinearConst_subdivide (p k r N a₀ b₀ a b:ℕ) [NeZero p]
    (hr1: 1 ≤ r) (hrk: r < k) (ha₀1: 1 ≤ a₀) (hb₀1: 1 ≤ b₀)
    (ha₀a: a₀ ≤ a) (ha: a ≤ N) (hb₀b: b₀ ≤ b) (hb: b ≤ N) :
    padicBilinearConst p k r N a₀ b₀ ≤
      (p:ℝ)^((a - a₀) + (b - b₀)) * padicBilinearConst p k r N a b := by
  set q: ℕ := k * (k + 1)
  set er: ℕ := r * (r + 1)
  set dr: ℕ := q - er
  obtain ⟨hk, hqpos, her_pos, her_lt⟩ := bilinear_exponents_props hr1 hrk
  have hdr_pos: 0 < dr := Nat.sub_pos_of_lt her_lt
  have her_even: 2 ∣ er := Nat.even_mul_succ_self r |>.two_dvd
  have hq_even: 2 ∣ q := Nat.even_mul_succ_self k |>.two_dvd
  have hdr_even: 2 ∣ dr := Nat.dvd_sub hq_even her_even
  have her2: 1 ≤ er / 2 := by obtain ⟨m, hm⟩ := her_even; omega
  have hdr2: 1 ≤ dr / 2 := by obtain ⟨m, hm⟩ := hdr_even; omega
  have hdiv_pa0: p ∣ p^a₀ := dvd_pow_self p (by omega)
  have hdiv_pb0: p ∣ p^b₀ := dvd_pow_self p (by omega)
  apply padicBilinearConst_le_of_forall p k r N a₀ b₀
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg p) _) (padicBilinearConst_nonneg _ _ _ _ _ _))
  intro f ξ η hsep
  let Sa: Finset (ZMod (p^a)) :=
    Finset.univ.filter (fun ξ': ZMod (p^a) ↦ ξ'.val % p^a₀ = ξ.val % p^a₀)
  let Sb: Finset (ZMod (p^b)) :=
    Finset.univ.filter (fun η': ZMod (p^b) ↦ η'.val % p^b₀ = η.val % p^b₀)
  have hsplit: ∀ (m₀ m e:ℕ), m₀ ≤ m → 0 < e → ∀ (ζ: ZMod (p^m₀))
      (c: Fin k → ZMod (p^(k * N))),
      ‖padicExt p k N (padicRestrict p k N m₀ ζ f) c‖^e ≤
        ((p^(m - m₀):ℕ):ℝ)^(e - 1) *
          ∑ ζ' ∈ Finset.univ.filter (fun ζ': ZMod (p^m) ↦ ζ'.val % p^m₀ = ζ.val % p^m₀),
            ‖padicExt p k N (padicRestrict p k N m ζ' f) c‖^e := by
    intro m₀ m e hm₀m he ζ c
    have hfun: padicRestrict p k N m₀ ζ f = fun n ↦ ∑ ζ' ∈ Finset.univ.filter
        (fun ζ': ZMod (p^m) ↦ ζ'.val % p^m₀ = ζ.val % p^m₀),
        padicRestrict p k N m ζ' f n := by
      ext n; exact (padicRestrict_subdivide p k N m₀ m hm₀m ζ f n).symm
    have htri: ‖padicExt p k N (padicRestrict p k N m₀ ζ f) c‖ ≤
        ∑ ζ' ∈ Finset.univ.filter (fun ζ': ZMod (p^m) ↦ ζ'.val % p^m₀ = ζ.val % p^m₀),
          ‖padicExt p k N (padicRestrict p k N m ζ' f) c‖ := by
      rw [hfun, padicExt_sum]; exact norm_sum_le _ _
    calc ‖padicExt p k N (padicRestrict p k N m₀ ζ f) c‖^e
        ≤ _^e := pow_le_pow_left₀ (norm_nonneg _) htri e
      _ ≤ _ := finset_sum_pow_le_card_pow_mul_sum_pow _ he _ (fun _ _ ↦ norm_nonneg _)
      _ = _ := by rw [card_filter_zmod_mod p m₀ m hm₀m ζ]
  have hBpow: ∀ ξ' ∈ Sa, ∀ η' ∈ Sb,
      (∑ c: Fin k → ZMod (p^(k * N)),
          ‖padicExt p k N (padicRestrict p k N a ξ' f) c‖^er *
          ‖padicExt p k N (padicRestrict p k N b η' f) c‖^dr) /
        (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ) ≤
        padicBilinearConst p k r N a b^q *
          padicClassL2Norm p k N a ξ' f^er *
          padicClassL2Norm p k N b η' f^dr := by
    intro ξ' hξ' η' hη'
    simp only [Sa, Sb, Finset.mem_filter, Finset.mem_univ, true_and] at hξ' hη'
    have hsep': ξ'.val % p ≠ η'.val % p := by
      have h1: ξ'.val % p = ξ.val % p := by
        simpa only [Nat.mod_mod_of_dvd _ hdiv_pa0] using congrArg (· % p) hξ'
      have h2: η'.val % p = η.val % p := by
        simpa only [Nat.mod_mod_of_dvd _ hdiv_pb0] using congrArg (· % p) hη'
      rw [h1, h2]; exact hsep
    have hbil := padicBilinear_le_padicBilinearConst p k r N a b hr1 hrk ha hb f ξ' η' hsep'
    have hpow := Real.rpow_le_rpow
      (Real.rpow_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _))
        (Nat.cast_nonneg _)) _) hbil (Nat.cast_nonneg q)
    rw [← Real.rpow_mul (div_nonneg (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _))
      (Nat.cast_nonneg _)),
      one_div_mul_cancel (Nat.cast_ne_zero.mpr hqpos.ne'), Real.rpow_one,
      Real.mul_rpow (mul_nonneg (padicBilinearConst_nonneg _ _ _ _ _ _)
        (Real.rpow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _))
        (Real.rpow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _),
      Real.mul_rpow (padicBilinearConst_nonneg _ _ _ _ _ _)
        (Real.rpow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _),
      ← Real.rpow_mul (padicClassL2Norm_nonneg _ _ _ _ _ _),
      ← Real.rpow_mul (padicClassL2Norm_nonneg _ _ _ _ _ _),
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hqpos.ne'),
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hqpos.ne'),
      Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast] at hpow
    exact hpow
  have hsumL2: ∀ (m₀ m e:ℕ), m₀ ≤ m → 2 ∣ e → 1 ≤ e / 2 → ∀ (ζ: ZMod (p^m₀)),
      ∑ ζ' ∈ Finset.univ.filter (fun ζ': ZMod (p^m) ↦ ζ'.val % p^m₀ = ζ.val % p^m₀),
        padicClassL2Norm p k N m ζ' f^e ≤ padicClassL2Norm p k N m₀ ζ f^e := by
    intro m₀ m e hm₀m heven he2 ζ
    have heq: ∀ ζ', padicClassL2Norm p k N m ζ' f^e =
        (padicClassL2Norm p k N m ζ' f^2)^(e / 2) := fun ζ' ↦ by
      rw [← pow_mul, Nat.mul_div_cancel' heven]
    simp_rw [heq]
    calc ∑ ζ' ∈ Finset.univ.filter (fun ζ': ZMod (p^m) ↦ ζ'.val % p^m₀ = ζ.val % p^m₀),
          (padicClassL2Norm p k N m ζ' f^2)^(e / 2)
        ≤ _^(e / 2) := finset_sum_pow_le_pow_sum _ he2 _ (fun _ _ ↦ sq_nonneg _)
      _ = (padicClassL2Norm p k N m₀ ζ f^2)^(e / 2) := by
          rw [padicClassL2Norm_partition p k N m₀ m hm₀m ζ f]
      _ = padicClassL2Norm p k N m₀ ζ f^e := by rw [← pow_mul, Nat.mul_div_cancel' heven]
  have havg_le :
      (∑ c: Fin k → ZMod (p^(k * N)),
          ‖padicExt p k N (padicRestrict p k N a₀ ξ f) c‖^er *
          ‖padicExt p k N (padicRestrict p k N b₀ η f) c‖^dr) /
        (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ) ≤
        ((p^(a - a₀):ℕ):ℝ)^(er - 1) * ((p^(b - b₀):ℕ):ℝ)^(dr - 1) *
          padicBilinearConst p k r N a b^q *
          padicClassL2Norm p k N a₀ ξ f^er *
          padicClassL2Norm p k N b₀ η f^dr := by
    calc (∑ c: Fin k → ZMod (p^(k * N)),
            ‖padicExt p k N (padicRestrict p k N a₀ ξ f) c‖^er *
            ‖padicExt p k N (padicRestrict p k N b₀ η f) c‖^dr) /
          (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ)
        ≤ (∑ c: Fin k → ZMod (p^(k * N)),
            (((p^(a - a₀):ℕ):ℝ)^(er - 1) *
              ∑ ξ' ∈ Sa, ‖padicExt p k N (padicRestrict p k N a ξ' f) c‖^er) *
            (((p^(b - b₀):ℕ):ℝ)^(dr - 1) *
              ∑ η' ∈ Sb, ‖padicExt p k N (padicRestrict p k N b η' f) c‖^dr)) /
          (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun c _ ↦
            mul_le_mul (hsplit a₀ a er ha₀a her_pos ξ c) (hsplit b₀ b dr hb₀b hdr_pos η c)
              (pow_nonneg (norm_nonneg _) _)
              (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
                (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)))
            (Nat.cast_nonneg _)
      _ = ((p^(a - a₀):ℕ):ℝ)^(er - 1) * ((p^(b - b₀):ℕ):ℝ)^(dr - 1) *
            ∑ ξ' ∈ Sa, ∑ η' ∈ Sb,
              ((∑ c: Fin k → ZMod (p^(k * N)),
                  ‖padicExt p k N (padicRestrict p k N a ξ' f) c‖^er *
                  ‖padicExt p k N (padicRestrict p k N b η' f) c‖^dr) /
                (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ)) := by
          simp_rw [← Finset.sum_div]
          have hreorder: ∀ c: Fin k → ZMod (p^(k * N)),
              (((p^(a - a₀):ℕ):ℝ)^(er - 1) *
                ∑ ξ' ∈ Sa, ‖padicExt p k N (padicRestrict p k N a ξ' f) c‖^er) *
              (((p^(b - b₀):ℕ):ℝ)^(dr - 1) *
                ∑ η' ∈ Sb, ‖padicExt p k N (padicRestrict p k N b η' f) c‖^dr) =
              ((p^(a - a₀):ℕ):ℝ)^(er - 1) * ((p^(b - b₀):ℕ):ℝ)^(dr - 1) *
                ∑ ξ' ∈ Sa, ∑ η' ∈ Sb,
                  ‖padicExt p k N (padicRestrict p k N a ξ' f) c‖^er *
                  ‖padicExt p k N (padicRestrict p k N b η' f) c‖^dr := fun c ↦ by
            rw [← Finset.sum_mul_sum]; ring
          simp_rw [hreorder]
          rw [← Finset.mul_sum, mul_div_assoc]
          congr 2
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ ≤ ((p^(a - a₀):ℕ):ℝ)^(er - 1) * ((p^(b - b₀):ℕ):ℝ)^(dr - 1) *
            ∑ ξ' ∈ Sa, ∑ η' ∈ Sb,
              (padicBilinearConst p k r N a b^q *
                padicClassL2Norm p k N a ξ' f^er *
                padicClassL2Norm p k N b η' f^dr) := by
          refine mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (Nat.cast_nonneg _) _))
          exact Finset.sum_le_sum fun ξ' hξ' ↦ Finset.sum_le_sum fun η' hη' ↦
            hBpow ξ' hξ' η' hη'
      _ = ((p^(a - a₀):ℕ):ℝ)^(er - 1) * ((p^(b - b₀):ℕ):ℝ)^(dr - 1) *
            padicBilinearConst p k r N a b^q *
            (∑ ξ' ∈ Sa, padicClassL2Norm p k N a ξ' f^er) *
            (∑ η' ∈ Sb, padicClassL2Norm p k N b η' f^dr) := by
          simp_rw [← Finset.mul_sum,← Finset.sum_mul,← Finset.mul_sum]
          ring
      _ ≤ ((p^(a - a₀):ℕ):ℝ)^(er - 1) * ((p^(b - b₀):ℕ):ℝ)^(dr - 1) *
            padicBilinearConst p k r N a b^q *
            padicClassL2Norm p k N a₀ ξ f^er *
            padicClassL2Norm p k N b₀ η f^dr := by
          have hfac0: 0 ≤ ((p^(a - a₀):ℕ):ℝ)^(er - 1) *
              ((p^(b - b₀):ℕ):ℝ)^(dr - 1) * padicBilinearConst p k r N a b^q :=
            mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
              (pow_nonneg (Nat.cast_nonneg _) _))
              (pow_nonneg (padicBilinearConst_nonneg _ _ _ _ _ _) _)
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hsumL2 a₀ a er ha₀a her_even her2 ξ) hfac0)
            (hsumL2 b₀ b dr hb₀b hdr_even hdr2 η)
            (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _)
            (mul_nonneg hfac0 (pow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _))
  have hp1: (1:ℝ) ≤ (p:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hpre_le: ((p^(a - a₀):ℕ):ℝ)^(er - 1) * ((p^(b - b₀):ℕ):ℝ)^(dr - 1) ≤
      ((p:ℝ)^((a - a₀) + (b - b₀)))^q := by
    have hpa1: (1:ℝ) ≤ (p:ℝ)^(a - a₀) := one_le_pow₀ hp1
    have hpb1: (1:ℝ) ≤ (p:ℝ)^(b - b₀) := one_le_pow₀ hp1
    rw [Nat.cast_pow, Nat.cast_pow, pow_add, mul_pow]
    exact mul_le_mul (pow_le_pow_right₀ hpa1 (by omega)) (pow_le_pow_right₀ hpb1 (by omega))
      (pow_nonneg (by positivity) _) (pow_nonneg (by positivity) _)
  have havg_le2 :
      (∑ c: Fin k → ZMod (p^(k * N)),
          ‖padicExt p k N (padicRestrict p k N a₀ ξ f) c‖^er *
          ‖padicExt p k N (padicRestrict p k N b₀ η f) c‖^dr) /
        (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ) ≤
        (((p:ℝ)^((a - a₀) + (b - b₀)) * padicBilinearConst p k r N a b)^q) *
          padicClassL2Norm p k N a₀ ξ f^er *
          padicClassL2Norm p k N b₀ η f^dr := by
    refine havg_le.trans ?_
    rw [mul_pow]
    have hnonneg: 0 ≤ padicBilinearConst p k r N a b^q *
        padicClassL2Norm p k N a₀ ξ f^er * padicClassL2Norm p k N b₀ η f^dr :=
      mul_nonneg (mul_nonneg (pow_nonneg (padicBilinearConst_nonneg _ _ _ _ _ _) _)
        (pow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _))
        (pow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _)
    have hmul := mul_le_mul_of_nonneg_right hpre_le hnonneg
    simpa only [mul_assoc] using hmul
  have hroot := Real.rpow_le_rpow
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _))
      (Nat.cast_nonneg _))
    havg_le2 (by positivity: (0:ℝ) ≤ 1 / (q:ℝ))
  have hC0: 0 ≤ (p:ℝ)^((a - a₀) + (b - b₀)) * padicBilinearConst p k r N a b :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg p) _) (padicBilinearConst_nonneg _ _ _ _ _ _)
  rw [Real.mul_rpow (mul_nonneg (pow_nonneg hC0 _)
      (pow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _))
      (pow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _),
    Real.mul_rpow (pow_nonneg hC0 _) (pow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _),
    ← Real.rpow_natCast _ q,← Real.rpow_natCast _ er,← Real.rpow_natCast _ dr,
    ← Real.rpow_mul hC0,← Real.rpow_mul (padicClassL2Norm_nonneg _ _ _ _ _ _),
    ← Real.rpow_mul (padicClassL2Norm_nonneg _ _ _ _ _ _),
    mul_one_div_cancel (Nat.cast_ne_zero.mpr hqpos.ne'), Real.rpow_one,
    mul_one_div, mul_one_div] at hroot
  exact hroot

set_option maxHeartbeats 3200000 in
theorem padicBilinearConst_holder_step (p k r N a b:ℕ) [NeZero p]
    (hr2: 2 ≤ r) (hrk: r < k) (ha: a ≤ N) (hb: b ≤ N) :
    padicBilinearConst p k r N a b ≤
      padicBilinearConst p k (r - 1) N a b^(((k - r:ℕ):ℝ) / ((k - r + 1:ℕ):ℝ)) *
      padicBilinearConst p k (k - r) N b a^((1:ℝ) / ((k - r + 1:ℕ):ℝ)) := by
  set q: ℕ := k * (k + 1)
  set er: ℕ := r * (r + 1)
  set er1: ℕ := (r - 1) * (r - 1 + 1)
  set ekr: ℕ := (k - r) * (k - r + 1)
  have hk: 1 ≤ k := by omega
  have hqpos: 0 < q := Nat.mul_pos hk (Nat.succ_pos k)
  have hkr_pos: 0 < k - r := Nat.sub_pos_of_lt hrk
  have hkr1_pos: 0 < k - r + 1 := Nat.succ_pos _
  set α: ℝ := ((k - r:ℕ):ℝ) / ((k - r + 1:ℕ):ℝ)
  have hα0: 0 < α := div_pos (Nat.cast_pos.mpr hkr_pos) (Nat.cast_pos.mpr hkr1_pos)
  have hα1: α < 1 := (div_lt_one (Nat.cast_pos.mpr hkr1_pos)).mpr (by
    exact_mod_cast Nat.lt_succ_self (k - r))
  have h1α: 1 - α = (1:ℝ) / ((k - r + 1:ℕ):ℝ) := by
    have hne: ((k - r + 1:ℕ):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hkr1_pos.ne'
    simp only [α, Nat.cast_add, Nat.cast_one]
    field_simp [hne]; ring
  have her1_le: er1 ≤ q := Nat.mul_le_mul (by omega) (by omega)
  have hekr_le: ekr ≤ q := Nat.mul_le_mul (by omega) (by omega)
  have her_le: er ≤ q := Nat.mul_le_mul (by omega) (by omega)
  have hcomb1: α * (er1:ℝ) + (1 - α) * ((q - ekr:ℕ):ℝ) = (er:ℝ) := by
    rw [h1α, Nat.cast_sub hekr_le]
    have hkr_cast: ((k - r:ℕ):ℝ) = (k:ℝ) - (r:ℝ) := Nat.cast_sub hrk.le
    have hr1_cast: ((r - 1:ℕ):ℝ) = (r:ℝ) - 1 := by
      rw [Nat.cast_sub (by omega: 1 ≤ r), Nat.cast_one]
    have hne: (k:ℝ) - (r:ℝ) + 1 ≠ 0 := by
      have: (r:ℝ) < (k:ℝ) := Nat.cast_lt.mpr hrk
      linarith
    simp only [α, er, er1, ekr, q, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hkr_cast, hr1_cast]
    field_simp [hne]; ring
  have hcomb2: α * ((q - er1:ℕ):ℝ) + (1 - α) * (ekr:ℝ) = ((q - er:ℕ):ℝ) := by
    rw [Nat.cast_sub her1_le, Nat.cast_sub her_le]
    have h1 := hcomb1
    rw [Nat.cast_sub hekr_le] at h1
    linarith
  apply padicBilinearConst_le_of_forall p k r N a b
    (mul_nonneg (Real.rpow_nonneg (padicBilinearConst_nonneg _ _ _ _ _ _) _)
      (Real.rpow_nonneg (padicBilinearConst_nonneg _ _ _ _ _ _) _))
  intro f ξ η hsep
  have hterm: ∀ c: Fin k → ZMod (p^(k * N)),
      ‖padicExt p k N (padicRestrict p k N a ξ f) c‖^er *
      ‖padicExt p k N (padicRestrict p k N b η f) c‖^(q - er) =
      (‖padicExt p k N (padicRestrict p k N a ξ f) c‖^er1 *
        ‖padicExt p k N (padicRestrict p k N b η f) c‖^(q - er1))^α *
      (‖padicExt p k N (padicRestrict p k N b η f) c‖^ekr *
        ‖padicExt p k N (padicRestrict p k N a ξ f) c‖^(q - ekr))^(1 - α) := by
    intro c
    set A := ‖padicExt p k N (padicRestrict p k N a ξ f) c‖
    set B := ‖padicExt p k N (padicRestrict p k N b η f) c‖
    have hA0: 0 ≤ A := norm_nonneg _
    have hB0: 0 ≤ B := norm_nonneg _
    rw [Real.mul_rpow (pow_nonneg hA0 _) (pow_nonneg hB0 _),
      Real.mul_rpow (pow_nonneg hB0 _) (pow_nonneg hA0 _),
      ← Real.rpow_natCast A er1,← Real.rpow_natCast B (q - er1),
      ← Real.rpow_natCast B ekr,← Real.rpow_natCast A (q - ekr),
      ← Real.rpow_mul hA0,← Real.rpow_mul hB0,
      ← Real.rpow_mul hB0,← Real.rpow_mul hA0]
    by_cases hA: A = 0
    · rw [hA]
      have her_ne: er ≠ 0 := (Nat.mul_pos (by omega) (Nat.succ_pos r)).ne'
      have hqekr_pos: 0 < q - ekr :=
        Nat.sub_pos_of_lt (Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (Nat.succ_pos k))
      have hexp: ((q - ekr:ℕ):ℝ) * (1 - α) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr hqekr_pos.ne') (sub_ne_zero.mpr hα1.ne')
      rw [zero_pow her_ne, zero_mul, Real.zero_rpow hexp, mul_zero, mul_zero]
    · by_cases hB: B = 0
      · rw [hB]
        have hqer_pos: 0 < q - er :=
          Nat.sub_pos_of_lt (Nat.mul_lt_mul_of_lt_of_le hrk (by omega) (Nat.succ_pos k))
        have hekr_pos: 0 < ekr := Nat.mul_pos hkr_pos (Nat.succ_pos _)
        have hexp: (ekr:ℝ) * (1 - α) ≠ 0 :=
          mul_ne_zero (Nat.cast_ne_zero.mpr hekr_pos.ne') (sub_ne_zero.mpr hα1.ne')
        rw [zero_pow hqer_pos.ne', mul_zero, Real.zero_rpow hexp, zero_mul, mul_zero]
      · have hApos: 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
        have hBpos: 0 < B := lt_of_le_of_ne hB0 (Ne.symm hB)
        calc A^er * B^(q - er)
            = A^(er:ℝ) * B^((q - er:ℕ):ℝ) := by
              rw [Real.rpow_natCast, Real.rpow_natCast]
          _ = A^((er1:ℝ) * α + ((q - ekr:ℕ):ℝ) * (1 - α)) *
              B^(((q - er1:ℕ):ℝ) * α + (ekr:ℝ) * (1 - α)) := by
              congr 2 <;> linarith [hcomb1, hcomb2]
          _ = (A^((er1:ℝ) * α) * A^(((q - ekr:ℕ):ℝ) * (1 - α))) *
              (B^(((q - er1:ℕ):ℝ) * α) * B^((ekr:ℝ) * (1 - α))) := by
              rw [Real.rpow_add hApos, Real.rpow_add hBpos]
          _ = (A^((er1:ℝ) * α) * B^(((q - er1:ℕ):ℝ) * α)) *
              (B^((ekr:ℝ) * (1 - α)) * A^(((q - ekr:ℕ):ℝ) * (1 - α))) := by ring
  change ((∑ c: Fin k → ZMod (p^(k * N)),
      ‖padicExt p k N (padicRestrict p k N a ξ f) c‖^er *
      ‖padicExt p k N (padicRestrict p k N b η f) c‖^(q - er)) / _)^(1 / (q:ℝ)) ≤ _
  simp_rw [hterm]
  have hhold := avg_holder_le hα0 hα1
    (fun c ↦ ‖padicExt p k N (padicRestrict p k N a ξ f) c‖^er1 *
      ‖padicExt p k N (padicRestrict p k N b η f) c‖^(q - er1))
    (fun c ↦ ‖padicExt p k N (padicRestrict p k N b η f) c‖^ekr *
      ‖padicExt p k N (padicRestrict p k N a ξ f) c‖^(q - ekr))
    (fun _ ↦ mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _))
    (fun _ ↦ mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _))
  have hpow := Real.rpow_le_rpow
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (Real.rpow_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _)
        (pow_nonneg (norm_nonneg _) _)) _)
        (Real.rpow_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _)
          (pow_nonneg (norm_nonneg _) _)) _)) (Nat.cast_nonneg _))
    hhold (by positivity: (0:ℝ) ≤ 1 / (q:ℝ))
  set I1 := (∑ c: Fin k → ZMod (p^(k * N)),
      ‖padicExt p k N (padicRestrict p k N a ξ f) c‖^er1 *
      ‖padicExt p k N (padicRestrict p k N b η f) c‖^(q - er1)) /
    (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ)
  set I2 := (∑ c: Fin k → ZMod (p^(k * N)),
      ‖padicExt p k N (padicRestrict p k N b η f) c‖^ekr *
      ‖padicExt p k N (padicRestrict p k N a ξ f) c‖^(q - ekr)) /
    (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ)
  have hI1_0: 0 ≤ I1 := div_nonneg (Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _)) (Nat.cast_nonneg _)
  have hI2_0: 0 ≤ I2 := div_nonneg (Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _)) (Nat.cast_nonneg _)
  rw [Real.mul_rpow (Real.rpow_nonneg hI1_0 _) (Real.rpow_nonneg hI2_0 _),
    ← Real.rpow_mul hI1_0,← Real.rpow_mul hI2_0,
    mul_comm α, mul_comm (1 - α),
    Real.rpow_mul hI1_0, Real.rpow_mul hI2_0] at hpow
  have hB1 := padicBilinear_le_padicBilinearConst p k (r - 1) N a b (by omega) (by omega)
    ha hb f ξ η hsep
  have hB2 := padicBilinear_le_padicBilinearConst p k (k - r) N b a (by omega) (by omega)
    hb ha f η ξ hsep.symm
  have hmul := mul_le_mul
    (Real.rpow_le_rpow (Real.rpow_nonneg hI1_0 _) hB1 hα0.le)
    (Real.rpow_le_rpow (Real.rpow_nonneg hI2_0 _) hB2 (sub_nonneg.mpr hα1.le))
    (Real.rpow_nonneg (Real.rpow_nonneg hI2_0 _) _)
    (Real.rpow_nonneg (mul_nonneg (mul_nonneg (padicBilinearConst_nonneg _ _ _ _ _ _)
      (Real.rpow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _))
      (Real.rpow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _)) _)
  refine (hpow.trans hmul).trans_eq ?_
  set Lξ := padicClassL2Norm p k N a ξ f
  set Lη := padicClassL2Norm p k N b η f
  have hLξ0: 0 ≤ Lξ := padicClassL2Norm_nonneg _ _ _ _ _ _
  have hLη0: 0 ≤ Lη := padicClassL2Norm_nonneg _ _ _ _ _ _
  rw [Real.mul_rpow (mul_nonneg (padicBilinearConst_nonneg _ _ _ _ _ _) (Real.rpow_nonneg hLξ0 _))
      (Real.rpow_nonneg hLη0 _),
    Real.mul_rpow (padicBilinearConst_nonneg _ _ _ _ _ _) (Real.rpow_nonneg hLξ0 _),
    Real.mul_rpow (mul_nonneg (padicBilinearConst_nonneg _ _ _ _ _ _) (Real.rpow_nonneg hLη0 _))
      (Real.rpow_nonneg hLξ0 _),
    Real.mul_rpow (padicBilinearConst_nonneg _ _ _ _ _ _) (Real.rpow_nonneg hLη0 _),
    ← Real.rpow_mul hLξ0,← Real.rpow_mul hLη0,← Real.rpow_mul hLη0,← Real.rpow_mul hLξ0,
    h1α]
  have hLξ_comb: Lξ^((er1:ℝ) / (q:ℝ) * α) *
      Lξ^(((q - ekr:ℕ):ℝ) / (q:ℝ) * ((1:ℝ) / ((k - r + 1:ℕ):ℝ))) =
      Lξ^((er:ℝ) / (q:ℝ)) := by
    have hexp: (er1:ℝ) / (q:ℝ) * α +
        ((q - ekr:ℕ):ℝ) / (q:ℝ) * ((1:ℝ) / ((k - r + 1:ℕ):ℝ)) =
        (er:ℝ) / (q:ℝ) := by
      rw [← h1α,← hcomb1]; ring
    by_cases h0: Lξ = 0
    · rw [h0]
      have hqne: (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hqpos.ne'
      have h1: (er:ℝ) / (q:ℝ) ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr (by positivity)) hqne
      have hqekr_pos: 0 < q - ekr :=
        Nat.sub_pos_of_lt (Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (Nat.succ_pos k))
      have h2: ((q - ekr:ℕ):ℝ) / (q:ℝ) * ((1:ℝ) / ((k - r + 1:ℕ):ℝ)) ≠ 0 :=
        mul_ne_zero (div_ne_zero (Nat.cast_ne_zero.mpr hqekr_pos.ne') hqne)
          (one_div_ne_zero (Nat.cast_ne_zero.mpr hkr1_pos.ne'))
      rw [Real.zero_rpow h2, mul_zero, Real.zero_rpow h1]
    · rw [← Real.rpow_add (lt_of_le_of_ne hLξ0 (Ne.symm h0)), hexp]
  have hLη_comb: Lη^(((q - er1:ℕ):ℝ) / (q:ℝ) * α) *
      Lη^((ekr:ℝ) / (q:ℝ) * ((1:ℝ) / ((k - r + 1:ℕ):ℝ))) =
      Lη^(((q - er:ℕ):ℝ) / (q:ℝ)) := by
    have hexp: ((q - er1:ℕ):ℝ) / (q:ℝ) * α +
        (ekr:ℝ) / (q:ℝ) * ((1:ℝ) / ((k - r + 1:ℕ):ℝ)) =
        ((q - er:ℕ):ℝ) / (q:ℝ) := by
      rw [← h1α,← hcomb2]; ring
    by_cases h0: Lη = 0
    · rw [h0]
      have hqne: (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hqpos.ne'
      have hqer_pos: 0 < q - er :=
        Nat.sub_pos_of_lt (Nat.mul_lt_mul_of_lt_of_le hrk (by omega) (Nat.succ_pos k))
      have h1: ((q - er:ℕ):ℝ) / (q:ℝ) ≠ 0 :=
        div_ne_zero (Nat.cast_ne_zero.mpr hqer_pos.ne') hqne
      have hekr_pos: 0 < ekr := Nat.mul_pos hkr_pos (Nat.succ_pos _)
      have h2: (ekr:ℝ) / (q:ℝ) * ((1:ℝ) / ((k - r + 1:ℕ):ℝ)) ≠ 0 :=
        mul_ne_zero (div_ne_zero (Nat.cast_ne_zero.mpr hekr_pos.ne') hqne)
          (one_div_ne_zero (Nat.cast_ne_zero.mpr hkr1_pos.ne'))
      rw [Real.zero_rpow h2, mul_zero, Real.zero_rpow h1]
    · rw [← Real.rpow_add (lt_of_le_of_ne hLη0 (Ne.symm h0)), hexp]
  calc
    padicBilinearConst p k (r - 1) N a b^α * Lξ^((er1:ℝ) / (q:ℝ) * α) *
        Lη^(((q - er1:ℕ):ℝ) / (q:ℝ) * α) *
      (padicBilinearConst p k (k - r) N b a^((1:ℝ) / ((k - r + 1:ℕ):ℝ)) *
        Lη^((ekr:ℝ) / (q:ℝ) * ((1:ℝ) / ((k - r + 1:ℕ):ℝ))) *
        Lξ^(((q - ekr:ℕ):ℝ) / (q:ℝ) * ((1:ℝ) / ((k - r + 1:ℕ):ℝ))))
        = padicBilinearConst p k (r - 1) N a b^α *
          padicBilinearConst p k (k - r) N b a^((1:ℝ) / ((k - r + 1:ℕ):ℝ)) *
          (Lξ^((er1:ℝ) / (q:ℝ) * α) *
            Lξ^(((q - ekr:ℕ):ℝ) / (q:ℝ) * ((1:ℝ) / ((k - r + 1:ℕ):ℝ)))) *
          (Lη^(((q - er1:ℕ):ℝ) / (q:ℝ) * α) *
            Lη^((ekr:ℝ) / (q:ℝ) * ((1:ℝ) / ((k - r + 1:ℕ):ℝ)))) := by ring
    _ = _ := by rw [hLξ_comb, hLη_comb]

set_option maxHeartbeats 3200000 in
private theorem padicBilinear_one_holder_aux (p k N a b:ℕ) [NeZero p]
    (hk2: 2 ≤ k) (ha: a ≤ N) (hb: b ≤ N)
    (f: ZMod (p^(k * N)) → ℂ) (ξ: ZMod (p^a)) (η: ZMod (p^b))
    (hsep: ξ.val % p ≠ η.val % p) :
    ((∑ c: Fin k → ZMod (p^(k * N)),
        ‖padicExt p k N (padicRestrict p k N a ξ f) c‖^(1 * (1 + 1)) *
        ‖padicExt p k N (padicRestrict p k N b η f) c‖^(k * (k + 1) - 1 * (1 + 1))) /
      (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ)) ^
        ((1:ℝ) / ((k * (k + 1):ℕ):ℝ)) ≤
      avgLpNorm ((k * (k + 1):ℕ):ℝ) (padicExt p k N (padicRestrict p k N b η f)) ^
          (((k - 1:ℕ):ℝ) / (k:ℝ)) *
        (padicBilinearConst p k (k - 1) N b a *
          padicClassL2Norm p k N b η f ^
            ((((k - 1) * (k - 1 + 1):ℕ):ℝ) / ((k * (k + 1):ℕ):ℝ)) *
          padicClassL2Norm p k N a ξ f ^
            (((k * (k + 1) - (k - 1) * (k - 1 + 1):ℕ):ℝ) / ((k * (k + 1):ℕ):ℝ))) ^
          ((1:ℝ) / (k:ℝ)) := by
  set q: ℕ := k * (k + 1)
  set ek1: ℕ := (k - 1) * (k - 1 + 1)
  have hkpos: 0 < k := by omega
  have hqpos: 0 < q := Nat.mul_pos hkpos (Nat.succ_pos k)
  set α: ℝ := ((k - 1:ℕ):ℝ) / (k:ℝ)
  have hα0: 0 < α := div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hkpos)
  have hα1: α < 1 :=
    (div_lt_one (Nat.cast_pos.mpr hkpos)).mpr (by exact_mod_cast (by omega: k - 1 < k))
  have h1α: 1 - α = (1:ℝ) / (k:ℝ) := by
    have hk_ne: (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hkpos.ne'
    have hk1: ((k - 1:ℕ):ℝ) = (k:ℝ) - 1 := by
      rw [Nat.cast_sub (by omega: 1 ≤ k), Nat.cast_one]
    simp only [α, hk1]; field_simp [hk_ne]; ring
  have hek1_le: ek1 ≤ q := Nat.mul_le_mul (by omega) (by omega)
  have hq2_le: 2 ≤ q := by change 2 ≤ k * (k + 1); nlinarith
  have hcomb1: (1 - α) * ((q - ek1:ℕ):ℝ) = 2 := by
    rw [h1α, Nat.cast_sub hek1_le]
    have hk1: ((k - 1:ℕ):ℝ) = (k:ℝ) - 1 := by
      rw [Nat.cast_sub (by omega: 1 ≤ k), Nat.cast_one]
    have hk_ne: (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hkpos.ne'
    simp only [ek1, q, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hk1]
    field_simp [hk_ne]; ring
  have hcomb2: α * (q:ℝ) + (1 - α) * (ek1:ℝ) = ((q - 2:ℕ):ℝ) := by
    rw [Nat.cast_sub hq2_le, Nat.cast_ofNat]
    have h1 := hcomb1
    rw [Nat.cast_sub hek1_le] at h1
    linarith
  have hterm: ∀ c: Fin k → ZMod (p^(k * N)),
      ‖padicExt p k N (padicRestrict p k N a ξ f) c‖^(1 * (1 + 1)) *
      ‖padicExt p k N (padicRestrict p k N b η f) c‖^(q - 1 * (1 + 1)) =
      (‖padicExt p k N (padicRestrict p k N b η f) c‖^q)^α *
      (‖padicExt p k N (padicRestrict p k N b η f) c‖^ek1 *
        ‖padicExt p k N (padicRestrict p k N a ξ f) c‖^(q - ek1))^(1 - α) := by
    intro c
    set A := ‖padicExt p k N (padicRestrict p k N a ξ f) c‖
    set B := ‖padicExt p k N (padicRestrict p k N b η f) c‖
    have hA0: 0 ≤ A := norm_nonneg _
    have hB0: 0 ≤ B := norm_nonneg _
    rw [Real.mul_rpow (pow_nonneg hB0 _) (pow_nonneg hA0 _),
      ← Real.rpow_natCast B q,← Real.rpow_natCast B ek1,← Real.rpow_natCast A (q - ek1),
      ← Real.rpow_mul hB0,← Real.rpow_mul hB0,← Real.rpow_mul hA0]
    by_cases hA: A = 0
    · rw [hA]
      have hqek1_pos: 0 < q - ek1 :=
        Nat.sub_pos_of_lt (Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (Nat.succ_pos k))
      have hexp: ((q - ek1:ℕ):ℝ) * (1 - α) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr hqek1_pos.ne') (sub_ne_zero.mpr hα1.ne')
      rw [zero_pow (by decide), zero_mul, Real.zero_rpow hexp, mul_zero, mul_zero]
    · by_cases hB: B = 0
      · rw [hB]
        have hq2_pos: 0 < q - 2 := Nat.sub_pos_of_lt (by change 2 < k * (k + 1); nlinarith)
        have hek1_pos: 0 < ek1 := Nat.mul_pos (by omega) (by omega)
        have hexp: (ek1:ℝ) * (1 - α) ≠ 0 :=
          mul_ne_zero (Nat.cast_ne_zero.mpr hek1_pos.ne') (sub_ne_zero.mpr hα1.ne')
        rw [show 1 * (1 + 1) = 2 from rfl, zero_pow hq2_pos.ne', mul_zero,
          Real.zero_rpow hexp, zero_mul, mul_zero]
      · have hApos: 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
        have hBpos: 0 < B := lt_of_le_of_ne hB0 (Ne.symm hB)
        calc A^(1 * (1 + 1)) * B^(q - 1 * (1 + 1))
            = A^(2:ℝ) * B^((q - 2:ℕ):ℝ) := by
              rw [show 1 * (1 + 1) = 2 from rfl, Real.rpow_two, Real.rpow_natCast]
          _ = A^(((q - ek1:ℕ):ℝ) * (1 - α)) *
              B^((q:ℝ) * α + (ek1:ℝ) * (1 - α)) := by
              congr 2 <;> linarith [hcomb1, hcomb2]
          _ = A^(((q - ek1:ℕ):ℝ) * (1 - α)) *
              (B^((q:ℝ) * α) * B^((ek1:ℝ) * (1 - α))) := by
              rw [Real.rpow_add hBpos]
          _ = B^((q:ℝ) * α) *
              (B^((ek1:ℝ) * (1 - α)) * A^(((q - ek1:ℕ):ℝ) * (1 - α))) := by ring
  change ((∑ c: Fin k → ZMod (p^(k * N)),
      ‖padicExt p k N (padicRestrict p k N a ξ f) c‖^(1 * (1 + 1)) *
      ‖padicExt p k N (padicRestrict p k N b η f) c‖^(q - 1 * (1 + 1))) / _)^(1 / (q:ℝ)) ≤ _
  simp_rw [hterm]
  have hhold := avg_holder_le hα0 hα1
    (fun c ↦ ‖padicExt p k N (padicRestrict p k N b η f) c‖^q)
    (fun c ↦ ‖padicExt p k N (padicRestrict p k N b η f) c‖^ek1 *
      ‖padicExt p k N (padicRestrict p k N a ξ f) c‖^(q - ek1))
    (fun _ ↦ pow_nonneg (norm_nonneg _) _)
    (fun _ ↦ mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _))
  have hpow := Real.rpow_le_rpow
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (Real.rpow_nonneg (pow_nonneg (norm_nonneg _) _) _)
        (Real.rpow_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _)
          (pow_nonneg (norm_nonneg _) _)) _)) (Nat.cast_nonneg _))
    hhold (by positivity: (0:ℝ) ≤ 1 / (q:ℝ))
  set I1 := (∑ c: Fin k → ZMod (p^(k * N)),
      ‖padicExt p k N (padicRestrict p k N b η f) c‖^q) /
    (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ)
  set I2 := (∑ c: Fin k → ZMod (p^(k * N)),
      ‖padicExt p k N (padicRestrict p k N b η f) c‖^ek1 *
      ‖padicExt p k N (padicRestrict p k N a ξ f) c‖^(q - ek1)) /
    (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ)
  have hI1_0: 0 ≤ I1 := div_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
    (Nat.cast_nonneg _)
  have hI2_0: 0 ≤ I2 := div_nonneg (Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _)) (Nat.cast_nonneg _)
  rw [Real.mul_rpow (Real.rpow_nonneg hI1_0 _) (Real.rpow_nonneg hI2_0 _),
    ← Real.rpow_mul hI1_0,← Real.rpow_mul hI2_0,
    mul_comm α, mul_comm (1 - α),
    Real.rpow_mul hI1_0, Real.rpow_mul hI2_0] at hpow
  have hI1_eq: I1^((1:ℝ) / (q:ℝ)) =
      avgLpNorm (q:ℝ) (padicExt p k N (padicRestrict p k N b η f)) := by
    rw [avgLpNorm_eq]
    congr 1
    simp only [I1]
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ (Real.rpow_natCast _ _).symm
  rw [hI1_eq] at hpow
  have hB2 := padicBilinear_le_padicBilinearConst p k (k - 1) N b a (by omega) (by omega)
    hb ha f η ξ hsep.symm
  have hstep: (I2^(1 / (q:ℝ)))^(1 - α) ≤
      (padicBilinearConst p k (k - 1) N b a *
        padicClassL2Norm p k N b η f^((ek1:ℝ) / (q:ℝ)) *
        padicClassL2Norm p k N a ξ f^(((q - ek1:ℕ):ℝ) / (q:ℝ)))^((1:ℝ) / (k:ℝ)) := by
    rw [h1α]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hI2_0 _) hB2 (by positivity)
  exact hpow.trans (mul_le_mul_of_nonneg_left hstep
    (Real.rpow_nonneg (avgLpNorm_nonneg _ _) _))

private def parabolicShift (p k N h:ℕ) (ξ₀: ZMod (p^h))
    (w: Fin k → ZMod (p^(k * (N - h)))): Fin k → ZMod (p^(k * N)) :=
  fun j ↦ ∑ t: Fin k,
    if j.val ≤ t.val then
      ((p^((k - (t.val + 1)) * h):ℕ): ZMod (p^(k * N))) *
      ((w t).val: ZMod (p^(k * N))) *
      ((Nat.choose (t.val + 1) (j.val + 1):ℕ): ZMod (p^(k * N))) *
      (-(ξ₀.val: ZMod (p^(k * N))))^(t.val - j.val)
    else 0

private def parabolicConst (p k N h:ℕ) (ξ₀: ZMod (p^h))
    (w: Fin k → ZMod (p^(k * (N - h)))): ZMod (p^(k * N)) :=
  ∑ t: Fin k,
    ((p^((k - (t.val + 1)) * h):ℕ): ZMod (p^(k * N))) *
    ((w t).val: ZMod (p^(k * N))) *
    (-(ξ₀.val: ZMod (p^(k * N))))^(t.val + 1)

private noncomputable def parabolicPush (p k N h:ℕ) [NeZero p] (ξ₀: ZMod (p^h))
    (f: ZMod (p^(k * N)) → ℂ) (c: Fin k → ZMod (p^(k * N)))
    (m: ZMod (p^(k * (N - h)))): ℂ :=
  ∑ n ∈ Finset.univ.filter (fun n: ZMod (p^(k * N)) ↦
      n.val % p^h = ξ₀.val % p^h ∧ ((n.val / p^h:ℕ): ZMod (p^(k * (N - h)))) = m),
    f n * zmodChar (p^(k * N)) (∑ j: Fin k, c j * n^(j.val + 1))

set_option maxHeartbeats 3200000 in
private theorem parabolicShift_phase (p k N h:ℕ) [NeZero p] (hhN: h ≤ N)
    (ξ₀: ZMod (p^h)) (w: Fin k → ZMod (p^(k * (N - h))))
    (n: ZMod (p^(k * N))) (hn: n.val % p^h = ξ₀.val % p^h) :
    zmodChar (p^(k * N)) (∑ j: Fin k, parabolicShift p k N h ξ₀ w j * n^(j.val + 1)) =
      zmodChar (p^(k * N)) (-parabolicConst p k N h ξ₀ w) *
      zmodChar (p^(k * (N - h)))
        (∑ t: Fin k, w t * ((n.val / p^h:ℕ): ZMod (p^(k * (N - h))))^(t.val + 1)) := by
  let R := ZMod (p^(k * N))
  let x₀: R := (ξ₀.val: R)
  have hpoly :
      (∑ j: Fin k, parabolicShift p k N h ξ₀ w j * n^(j.val + 1)) +
        parabolicConst p k N h ξ₀ w =
      ∑ t: Fin k,
        ((p^((k - (t.val + 1)) * h):ℕ): R) *
        ((w t).val: R) * (n - x₀)^(t.val + 1) := by
    simp only [parabolicShift, parabolicConst, Finset.sum_mul]
    rw [Finset.sum_comm,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hbin: (n - x₀)^(t.val + 1) =
        (-x₀)^(t.val + 1) +
        ∑ j: Fin k, if j.val ≤ t.val then
          ((Nat.choose (t.val + 1) (j.val + 1):ℕ): R) *
            (-x₀)^(t.val - j.val) * n^(j.val + 1)
        else 0 := by
      have h1: (n - x₀)^(t.val + 1) = (n + (-x₀))^(t.val + 1) := by rw [sub_eq_add_neg]
      rw [h1, add_pow, Finset.sum_range_succ']
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
        add_comm]
      congr 1
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i ≤ t.val then
        ((Nat.choose (t.val + 1) (i + 1):ℕ): R) * (-x₀)^(t.val - i) * n^(i + 1) else 0) k]
      rw [← Finset.sum_filter]
      have hfilt: (Finset.range k).filter (· ≤ t.val) = Finset.range (t.val + 1) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [hfilt]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsub: t.val + 1 - (i + 1) = t.val - i := by omega
      rw [hsub]; ring
    rw [hbin, mul_add, Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  have hdiff: n - x₀ = ((p^h:ℕ): R) * ((n.val / p^h:ℕ): R) := by
    have hξmod: ξ₀.val % p^h = ξ₀.val := Nat.mod_eq_of_lt (ZMod.val_lt ξ₀)
    have hnat: n.val = ξ₀.val + p^h * (n.val / p^h) := by
      rw [← hξmod,← hn, add_comm]
      exact (Nat.div_add_mod n.val (p^h)).symm
    have hcast: (n: R) = x₀ + ((p^h:ℕ): R) * ((n.val / p^h:ℕ): R) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val n, hnat]
      push_cast; rfl
    exact sub_eq_of_eq_add' hcast
  set S: ℕ := ∑ t: Fin k, (w t).val * (n.val / p^h)^(t.val + 1)
  have hpoly2 :
      (∑ j: Fin k, parabolicShift p k N h ξ₀ w j * n^(j.val + 1)) +
        parabolicConst p k N h ξ₀ w =
      ((p^(k * h) * S:ℕ): R) := by
    rw [hpoly]
    unfold S; rw [Nat.cast_mul, Nat.cast_sum, Finset.mul_sum]
    simp only [Nat.cast_mul, Nat.cast_pow]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [hdiff, mul_pow, Nat.cast_pow,← pow_mul]
    have hexp: (k - (t.val + 1)) * h + h * (t.val + 1) = k * h := by
      have hle: t.val + 1 ≤ k := t.isLt
      calc (k - (t.val + 1)) * h + h * (t.val + 1)
          = (k - (t.val + 1) + (t.val + 1)) * h := by ring
        _ = k * h := by rw [Nat.sub_add_cancel hle]
    calc (p: R)^((k - (t.val + 1)) * h) * ((w t).val: R) *
          ((p: R)^(h * (t.val + 1)) * ((n.val / p^h:ℕ): R)^(t.val + 1))
        = (p: R)^((k - (t.val + 1)) * h + h * (t.val + 1)) *
            ((w t).val: R) * ((n.val / p^h:ℕ): R)^(t.val + 1) := by
          rw [pow_add]; ring
      _ = (p: R)^(k * h) * (((w t).val: R) * ((n.val / p^h:ℕ): R)^(t.val + 1)) := by
          rw [hexp]; ring
  have harg: (∑ j: Fin k, parabolicShift p k N h ξ₀ w j * n^(j.val + 1)) =
      -parabolicConst p k N h ξ₀ w + ((p^(k * h) * S:ℕ): R) := by
    rw [← hpoly2]; ring
  rw [harg, zmodChar_add]
  congr 1
  have hmul_eq: p^(k * h) * p^(k * (N - h)) = p^(k * N) := by
    rw [← pow_add,← Nat.mul_add, Nat.add_sub_cancel' hhN]
  have hscale := zmodChar_mul_scale (Q₁ := p^(k * h)) (Q₂ := p^(k * (N - h))) S
  have hLHS_eq :
      zmodChar (p^(k * N)) ((p^(k * h) * S:ℕ): ZMod (p^(k * N))) =
      zmodChar (p^(k * h) * p^(k * (N - h)))
        ((p^(k * h) * S:ℕ): ZMod (p^(k * h) * p^(k * (N - h)))) := by
    rw [zmodChar_natCast, zmodChar_natCast, hmul_eq]
  rw [hLHS_eq, hscale]
  congr 1
  simp only [S, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val]

set_option maxHeartbeats 3200000 in
private theorem mod_pow_iff_div_mod (p h a x y:ℕ) (hp: 0 < p) (hha: h ≤ a) :
    x % p^a = y % p^a ↔
      x % p^h = y % p^h ∧ (x / p^h) % p^(a - h) = (y / p^h) % p^(a - h) := by
  have hpow: p^a = p^h * p^(a - h) := by rw [← pow_add, Nat.add_sub_cancel' hha]
  have hph: 0 < p^h := pow_pos hp h
  have hdecomp: ∀ z: ℕ, z % p^a = z % p^h + p^h * ((z / p^h) % p^(a - h)) := by
    intro z
    have hlt: z % p^h + p^h * ((z / p^h) % p^(a - h)) < p^a := by
      have h1: z % p^h < p^h := Nat.mod_lt z hph
      have h2: (z / p^h) % p^(a - h) < p^(a - h) := Nat.mod_lt _ (pow_pos hp (a - h))
      calc z % p^h + p^h * ((z / p^h) % p^(a - h))
          < p^h + p^h * ((z / p^h) % p^(a - h)) := Nat.add_lt_add_right h1 _
        _ = p^h * ((z / p^h) % p^(a - h) + 1) := by ring
        _ ≤ p^h * p^(a - h) := Nat.mul_le_mul_left _ h2
        _ = p^a := hpow.symm
    have hEq: z = p^a * ((z / p^h) / p^(a - h)) +
        (z % p^h + p^h * ((z / p^h) % p^(a - h))) := by
      have hz1 := Nat.div_add_mod z (p^h)
      have hz2 := Nat.div_add_mod (z / p^h) (p^(a - h))
      calc z = p^h * (z / p^h) + z % p^h := hz1.symm
        _ = p^h * (p^(a - h) * ((z / p^h) / p^(a - h)) +
              (z / p^h) % p^(a - h)) + z % p^h := by rw [hz2]
        _ = (p^h * p^(a - h)) * ((z / p^h) / p^(a - h)) +
              (z % p^h + p^h * ((z / p^h) % p^(a - h))) := by ring
        _ = p^a * ((z / p^h) / p^(a - h)) +
              (z % p^h + p^h * ((z / p^h) % p^(a - h))) := by rw [hpow]
    conv_lhs => rw [hEq]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  constructor
  · intro heq
    have hdiv: p^h ∣ p^a := pow_dvd_pow p hha
    have h1: x % p^h = y % p^h := by
      have := congrArg (· % p^h) heq
      simpa only [Nat.mod_mod_of_dvd _ hdiv] using this
    rw [hdecomp x, hdecomp y, h1] at heq
    have h2: p^h * ((x / p^h) % p^(a - h)) = p^h * ((y / p^h) % p^(a - h)) :=
      Nat.add_left_cancel heq
    exact ⟨h1, Nat.eq_of_mul_eq_mul_left hph h2⟩
  · rintro ⟨h1, h2⟩
    rw [hdecomp x, hdecomp y, h1, h2]

set_option maxHeartbeats 3200000 in
private theorem norm_padicExt_parabolicShift (p k N h a:ℕ) [NeZero p]
    (hk: 1 ≤ k) (hha: h ≤ a) (haN: a ≤ N)
    (ξ₀: ZMod (p^h)) (ξ: ZMod (p^a)) (hξ: ξ.val % p^h = ξ₀.val % p^h)
    (f: ZMod (p^(k * N)) → ℂ) (c: Fin k → ZMod (p^(k * N)))
    (w: Fin k → ZMod (p^(k * (N - h)))) :
    ‖padicExt p k N (padicRestrict p k N a ξ f) (c + parabolicShift p k N h ξ₀ w)‖ =
      ‖padicExt p k (N - h)
        (padicRestrict p k (N - h) (a - h) ((ξ.val / p^h:ℕ): ZMod (p^(a - h)))
          (parabolicPush p k N h ξ₀ f c)) w‖ := by
  have hp: 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hhN: h ≤ N := hha.trans haN
  let ξ': ZMod (p^(a - h)) := ((ξ.val / p^h:ℕ): ZMod (p^(a - h)))
  have hdiv_ah: p^(a - h) ∣ p^(k * (N - h)) :=
    pow_dvd_pow p (le_trans (Nat.sub_le_sub_right haN h) (Nat.le_mul_of_pos_left _ hk))
  have hsum_eq :
      padicExt p k N (padicRestrict p k N a ξ f) (c + parabolicShift p k N h ξ₀ w) =
      zmodChar (p^(k * N)) (-parabolicConst p k N h ξ₀ w) *
        padicExt p k (N - h)
          (padicRestrict p k (N - h) (a - h) ξ' (parabolicPush p k N h ξ₀ f c)) w := by
    rw [padicExt_apply, padicExt_apply, Finset.mul_sum]
    simp_rw [padicRestrict_apply, parabolicPush, ite_mul, zero_mul, Finset.sum_mul]
    have hswap :
        ∑ m: ZMod (p^(k * (N - h))),
          zmodChar (p^(k * N)) (-parabolicConst p k N h ξ₀ w) *
          (if m.val % p^(a - h) = ξ'.val % p^(a - h) then
            ∑ n ∈ Finset.univ.filter (fun n: ZMod (p^(k * N)) ↦
                n.val % p^h = ξ₀.val % p^h ∧
                ((n.val / p^h:ℕ): ZMod (p^(k * (N - h)))) = m),
              f n * zmodChar (p^(k * N)) (∑ j: Fin k, c j * n^(j.val + 1)) *
                zmodChar (p^(k * (N - h))) (∑ t: Fin k, w t * m^(t.val + 1))
          else 0) =
        ∑ n: ZMod (p^(k * N)),
          ∑ m: ZMod (p^(k * (N - h))),
            if n.val % p^h = ξ₀.val % p^h ∧
                ((n.val / p^h:ℕ): ZMod (p^(k * (N - h)))) = m ∧
                m.val % p^(a - h) = ξ'.val % p^(a - h) then
              zmodChar (p^(k * N)) (-parabolicConst p k N h ξ₀ w) *
              (f n * zmodChar (p^(k * N)) (∑ j: Fin k, c j * n^(j.val + 1)) *
                zmodChar (p^(k * (N - h))) (∑ t: Fin k, w t * m^(t.val + 1)))
            else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_filter]
      by_cases hm: m.val % p^(a - h) = ξ'.val % p^(a - h)
      · simp only [hm, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        by_cases hn: n.val % p^h = ξ₀.val % p^h ∧
            ((n.val / p^h:ℕ): ZMod (p^(k * (N - h)))) = m
        · simp only [hn, and_self, ↓reduceIte]
        · simp only [hn, ↓reduceIte, mul_zero]
          symm
          rw [ite_eq_right_iff]
          exact fun h ↦ absurd ⟨h.1, h.2.1⟩ hn
      · simp only [hm, ↓reduceIte, mul_zero, and_false, Finset.sum_const_zero]
    rw [hswap]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    let m₀: ZMod (p^(k * (N - h))) := ((n.val / p^h:ℕ): ZMod (p^(k * (N - h))))
    have hcond: n.val % p^a = ξ.val % p^a ↔
        n.val % p^h = ξ₀.val % p^h ∧ m₀.val % p^(a - h) = ξ'.val % p^(a - h) := by
      rw [mod_pow_iff_div_mod p h a n.val ξ.val hp hha, hξ]
      have hm₀: m₀.val % p^(a - h) = (n.val / p^h) % p^(a - h) := by
        simp only [m₀, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hdiv_ah]
      have hξ': ξ'.val % p^(a - h) = (ξ.val / p^h) % p^(a - h) := by
        simp only [ξ', ZMod.val_natCast, Nat.mod_mod]
      rw [hm₀, hξ']
    rw [Finset.sum_eq_single m₀]
    · by_cases hna: n.val % p^a = ξ.val % p^a
      · have hpair := hcond.mp hna
        simp only [hna, hpair.1, hpair.2, m₀, and_true, ↓reduceIte]
        have hadd: (∑ j: Fin k, (c + parabolicShift p k N h ξ₀ w) j * n^(j.val + 1)) =
            (∑ j: Fin k, c j * n^(j.val + 1)) +
            (∑ j: Fin k, parabolicShift p k N h ξ₀ w j * n^(j.val + 1)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [add_mul]
        rw [hadd, zmodChar_add, parabolicShift_phase p k N h hhN ξ₀ w n hpair.1]
        ring
      · have hnot: ¬(n.val % p^h = ξ₀.val % p^h ∧ m₀.val % p^(a - h) =
            ξ'.val % p^(a - h)) := fun hpair ↦ hna (hcond.mpr hpair)
        simp only [hna, ↓reduceIte]
        symm
        rw [ite_eq_right_iff]
        rintro ⟨h1, _, h3⟩
        exact absurd ⟨h1, h3⟩ hnot
    · intro m _ hne
      rw [ite_eq_right_iff]
      rintro ⟨_, hm, _⟩
      exact absurd hm.symm hne
    · intro h; exact absurd (Finset.mem_univ m₀) h
  rw [hsum_eq, norm_mul, norm_zmodChar, one_mul]

set_option maxHeartbeats 3200000 in
private theorem avg_parabolicPush_classL2_le (p k N h a:ℕ) [NeZero p]
    (hk: 1 ≤ k) (hha: h ≤ a) (haN: a ≤ N)
    (ξ₀: ZMod (p^h)) (ξ: ZMod (p^a)) (hξ: ξ.val % p^h = ξ₀.val % p^h)
    (f: ZMod (p^(k * N)) → ℂ) :
    ((∑ c: Fin k → ZMod (p^(k * N)),
        padicClassL2Norm p k (N - h) (a - h) ((ξ.val / p^h:ℕ): ZMod (p^(a - h)))
          (parabolicPush p k N h ξ₀ f c)^(k * (k + 1))) /
      (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ)) ^
        ((1:ℝ) / ((k * (k + 1):ℕ):ℝ)) ≤
      padicClassL2Norm p k N a ξ f := by
  set q: ℕ := k * (k + 1)
  have hp: 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hhN: h ≤ N := hha.trans haN
  have hqpos: 0 < q := Nat.mul_pos hk (Nat.succ_pos k)
  have hq_even: 2 ∣ q := Nat.even_mul_succ_self k |>.two_dvd
  have hq2_ge1: (1:ℝ) ≤ ((q / 2:ℕ):ℝ) := by
    have: 1 ≤ q / 2 := by obtain ⟨m, hm⟩ := hq_even; omega
    exact_mod_cast this
  have hq2_eq: ((q / 2:ℕ):ℝ) = (q:ℝ) / 2 := by
    have: 2 * (q / 2) = q := Nat.mul_div_cancel' hq_even
    have hR: (2:ℝ) * ((q / 2:ℕ):ℝ) = (q:ℝ) := by exact_mod_cast this
    linarith
  let ξ': ZMod (p^(a - h)) := ((ξ.val / p^h:ℕ): ZMod (p^(a - h)))
  let Sv: Finset (ZMod (p^(N - h))) :=
    Finset.univ.filter (fun v: ZMod (p^(N - h)) ↦ v.val % p^(a - h) = ξ'.val % p^(a - h))
  let A: ZMod (p^(N - h)) → (Fin k → ZMod (p^(k * N))) → ℝ := fun v c ↦
    avgLpNorm (q:ℝ)
      (padicExt p k (N - h) (padicRestrict p k (N - h) (N - h) v
        (parabolicPush p k N h ξ₀ f c)))^2
  have hA0: ∀ v c, 0 ≤ A v c := fun _ _ ↦ sq_nonneg _
  have hpow_eq: ∀ c,
      padicClassL2Norm p k (N - h) (a - h) ξ' (parabolicPush p k N h ξ₀ f c)^q =
        (∑ v ∈ Sv, A v c)^((q / 2:ℕ):ℝ) := by
    intro c
    rw [Real.rpow_natCast,← padicClassL2Norm_sq,← pow_mul, Nat.mul_div_cancel' hq_even]
  have hmink := avg_minkowski_le Sv hq2_ge1 A (fun v _ c ↦ hA0 v c)
  have hpowN: p^h * p^(N - h) = p^N := by rw [← pow_add, Nat.add_sub_cancel' hhN]
  have hlt_v: ∀ v: ZMod (p^(N - h)), ξ₀.val + p^h * v.val < p^N := fun v ↦
    calc ξ₀.val + p^h * v.val
        < p^h + p^h * v.val := Nat.add_lt_add_right (ZMod.val_lt ξ₀) _
      _ = p^h * (v.val + 1) := by ring
      _ ≤ p^h * p^(N - h) := Nat.mul_le_mul_left _ (ZMod.val_lt v)
      _ = p^N := hpowN
  have hlift: ∀ v ∈ Sv,
      ((∑ c: Fin k → ZMod (p^(k * N)), A v c^((q / 2:ℕ):ℝ)) /
        (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ)) ^
          ((1:ℝ) / ((q / 2:ℕ):ℝ)) =
      avgLpNorm (q:ℝ) (padicExt p k N
        (padicRestrict p k N N ((ξ₀.val + p^h * v.val:ℕ): ZMod (p^N)) f))^2 := by
    intro v _
    let u: ZMod (p^N) := ((ξ₀.val + p^h * v.val:ℕ): ZMod (p^N))
    have hu_val: u.val = ξ₀.val + p^h * v.val := by
      simp only [u, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt_v v)]
    have hu_mod: u.val % p^h = ξ₀.val % p^h := by
      rw [hu_val, Nat.add_mul_mod_self_left]
    have hu_div: ((u.val / p^h:ℕ): ZMod (p^(N - h))) = v := by
      apply ZMod.val_injective (p^(N - h))
      have hdiv_eq: u.val / p^h = v.val := by
        rw [hu_val, Nat.add_mul_div_left _ _ (pow_pos hp h),
          Nat.div_eq_of_lt (ZMod.val_lt ξ₀), zero_add]
      rw [ZMod.val_natCast, hdiv_eq, Nat.mod_eq_of_lt (ZMod.val_lt v)]
    have hAv: ∀ c,
        A v c^((q / 2:ℕ):ℝ) =
        (∑ w: Fin k → ZMod (p^(k * (N - h))),
          ‖padicExt p k N (padicRestrict p k N N u f)
            (c + parabolicShift p k N h ξ₀ w)‖^q) /
        (Fintype.card (Fin k → ZMod (p^(k * (N - h)))):ℝ) := by
      intro c
      rw [Real.rpow_natCast, show A v c^(q / 2) =
        avgLpNorm (q:ℝ) (padicExt p k (N - h) (padicRestrict p k (N - h) (N - h) v
          (parabolicPush p k N h ξ₀ f c)))^q from by
        dsimp only [A]; rw [← pow_mul, Nat.mul_div_cancel' hq_even]]
      rw [avgLpNorm_pow_nat hqpos]
      congr 1
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hn := norm_padicExt_parabolicShift p k N h N hk hhN le_rfl ξ₀ u hu_mod f c w
      rw [hu_div] at hn
      rw [hn]
    have havg_eq :
        (∑ c: Fin k → ZMod (p^(k * N)), A v c^((q / 2:ℕ):ℝ)) /
          (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ) =
        avgLpNorm (q:ℝ) (padicExt p k N (padicRestrict p k N N u f))^q := by
      simp_rw [hAv,← Finset.sum_div]
      rw [div_div, mul_comm (Fintype.card (Fin k → ZMod (p^(k * (N - h)))):ℝ),
        Finset.sum_comm,← div_div]
      have htrans: ∀ w: Fin k → ZMod (p^(k * (N - h))),
          (∑ c: Fin k → ZMod (p^(k * N)),
            ‖padicExt p k N (padicRestrict p k N N u f)
              (c + parabolicShift p k N h ξ₀ w)‖^q) /
            (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ) =
          avgLpNorm (q:ℝ) (padicExt p k N (padicRestrict p k N N u f))^q := by
        intro w
        rw [avgLpNorm_pow_nat hqpos]
        congr 1
        exact Fintype.sum_equiv (Equiv.addRight (parabolicShift p k N h ξ₀ w)) _ _ (fun _ ↦ rfl)
      rw [Finset.sum_div]
      simp_rw [htrans]
      have hcard_w: (Fintype.card (Fin k → ZMod (p^(k * (N - h)))):ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard_w]
    rw [havg_eq,← Real.rpow_natCast,← Real.rpow_mul (avgLpNorm_nonneg _ _), hq2_eq]
    have hqne: (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hqpos.ne'
    have hexp: (q:ℝ) * (1 / ((q:ℝ) / 2)) = 2 := by field_simp [hqne]
    rw [hexp, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have hsum_bij :
      ∑ v ∈ Sv, avgLpNorm (q:ℝ) (padicExt p k N
        (padicRestrict p k N N ((ξ₀.val + p^h * v.val:ℕ): ZMod (p^N)) f))^2 =
      padicClassL2Norm p k N a ξ f^2 := by
    rw [padicClassL2Norm_sq]
    refine Finset.sum_bij (fun (v: ZMod (p^(N - h))) _ ↦
        ((ξ₀.val + p^h * v.val:ℕ): ZMod (p^N))) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro v hv
      simp only [Sv, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt_v v), mod_pow_iff_div_mod p h a _ _ hp hha, hξ,
        Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (pow_pos hp h),
        Nat.div_eq_of_lt (ZMod.val_lt ξ₀), zero_add]
      exact ⟨rfl,by simpa only [ξ', ZMod.val_natCast, Nat.mod_mod] using hv⟩
    · intro v₁ _ v₂ _ heq
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt_v v₁),
        Nat.mod_eq_of_lt (hlt_v v₂)] at hv
      exact ZMod.val_injective (p^(N - h))
        (Nat.eq_of_mul_eq_mul_left (pow_pos hp h) (Nat.add_left_cancel hv))
    · intro u hu
      simp only [Sv, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      have hpair := (mod_pow_iff_div_mod p h a u.val ξ.val hp hha).mp hu
      have hdiv_lt: u.val / p^h < p^(N - h) := by
        rw [Nat.div_lt_iff_lt_mul (pow_pos hp h), mul_comm, hpowN]
        exact ZMod.val_lt u
      refine ⟨((u.val / p^h:ℕ): ZMod (p^(N - h))), ?_, ?_⟩
      · simp only [ξ', ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt, Nat.mod_mod]
        exact hpair.2
      · apply ZMod.val_injective (p^N)
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
        have hξmod: ξ₀.val % p^h = ξ₀.val := Nat.mod_eq_of_lt (ZMod.val_lt ξ₀)
        have hrecon: ξ₀.val + p^h * (u.val / p^h) = u.val := by
          rw [← hξmod,← hξ,← hpair.1, add_comm]
          exact Nat.div_add_mod u.val (p^h)
        rw [hrecon, Nat.mod_eq_of_lt (ZMod.val_lt u)]
  have hsq_le :
      ((∑ c: Fin k → ZMod (p^(k * N)),
          padicClassL2Norm p k (N - h) (a - h) ξ' (parabolicPush p k N h ξ₀ f c)^q) /
        (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ)) ^
          ((1:ℝ) / ((q / 2:ℕ):ℝ)) ≤
        padicClassL2Norm p k N a ξ f^2 := by
    simp_rw [hpow_eq]
    calc ((∑ c, (∑ v ∈ Sv, A v c)^((q / 2:ℕ):ℝ)) /
            (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ)) ^
              ((1:ℝ) / ((q / 2:ℕ):ℝ))
        ≤ ∑ v ∈ Sv, ((∑ c, A v c^((q / 2:ℕ):ℝ)) /
            (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ)) ^
              ((1:ℝ) / ((q / 2:ℕ):ℝ)) := hmink
      _ = ∑ v ∈ Sv, avgLpNorm (q:ℝ) (padicExt p k N
            (padicRestrict p k N N ((ξ₀.val + p^h * v.val:ℕ): ZMod (p^N)) f))^2 :=
          Finset.sum_congr rfl fun v hv ↦ hlift v hv
      _ = padicClassL2Norm p k N a ξ f^2 := hsum_bij
  have hsqrt := Real.rpow_le_rpow
    (Real.rpow_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦
      pow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _) (Nat.cast_nonneg _)) _)
    hsq_le (by norm_num: (0:ℝ) ≤ 1 / 2)
  rw [← Real.rpow_mul (div_nonneg (Finset.sum_nonneg fun _ _ ↦
      pow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _) (Nat.cast_nonneg _)),
    ← Real.rpow_natCast _ 2,← Real.rpow_mul (padicClassL2Norm_nonneg _ _ _ _ _ _),
    show ((2:ℕ):ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one, hq2_eq] at hsqrt
  have hqne: (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hqpos.ne'
  have hexp: (1:ℝ) / ((q:ℝ) / 2) * (1 / 2) = 1 / (q:ℝ) := by field_simp [hqne]
  rw [hexp] at hsqrt
  exact hsqrt

set_option maxHeartbeats 3200000 in
theorem padicDecoupling_parabolic (p k N a:ℕ) [NeZero p] (hk: 1 ≤ k) (ha: a ≤ N)
    (ξ: ZMod (p^a)) (f: ZMod (p^(k * N)) → ℂ) :
    avgLpNorm ((k * (k + 1):ℕ):ℝ) (padicExt p k N (padicRestrict p k N a ξ f)) ≤
      padicDecouplingConst p k (N - a) * padicClassL2Norm p k N a ξ f := by
  set q: ℕ := k * (k + 1)
  have hqpos: 0 < q := Nat.mul_pos hk (Nat.succ_pos k)
  let ξ': ZMod (p^(a - a)) := ((ξ.val / p^a:ℕ): ZMod (p^(a - a)))
  have hres_id: ∀ g: ZMod (p^(k * (N - a))) → ℂ,
      padicRestrict p k (N - a) (a - a) ξ' g = g := by
    intro g; ext n
    simp [padicRestrict_apply, Nat.mod_one]
  have hL2_eq: ∀ g: ZMod (p^(k * (N - a))) → ℂ,
      padicClassL2Norm p k (N - a) (a - a) ξ' g = padicFullL2Norm p k (N - a) g := by
    intro g
    rw [← padicFullL2Norm_restrict_eq p k (N - a) (a - a) hk (by omega) ξ' g, hres_id]
  have havg :
      avgLpNorm (q:ℝ) (padicExt p k N (padicRestrict p k N a ξ f))^q =
        (∑ c: Fin k → ZMod (p^(k * N)),
          avgLpNorm (q:ℝ) (padicExt p k (N - a) (parabolicPush p k N a ξ f c))^q) /
        (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ) := by
    have hstep: ∀ w: Fin k → ZMod (p^(k * (N - a))),
        avgLpNorm (q:ℝ) (padicExt p k N (padicRestrict p k N a ξ f))^q =
        (∑ c: Fin k → ZMod (p^(k * N)),
          ‖padicExt p k N (padicRestrict p k N a ξ f) (c + parabolicShift p k N a ξ w)‖^q) /
          (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ) := by
      intro w
      rw [avgLpNorm_pow_nat hqpos]
      congr 1
      exact (Fintype.sum_equiv (Equiv.addRight (parabolicShift p k N a ξ w)) _ _ (fun _ ↦ rfl)).symm
    have hconst :
        avgLpNorm (q:ℝ) (padicExt p k N (padicRestrict p k N a ξ f))^q =
        (∑ w: Fin k → ZMod (p^(k * (N - a))),
          ((∑ c: Fin k → ZMod (p^(k * N)),
            ‖padicExt p k N (padicRestrict p k N a ξ f) (c + parabolicShift p k N a ξ w)‖^q) /
            (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ))) /
        (Fintype.card (Fin k → ZMod (p^(k * (N - a)))):ℝ) := by
      have hcard_w: (Fintype.card (Fin k → ZMod (p^(k * (N - a)))):ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp_rw [← hstep]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard_w]
    rw [hconst,← Finset.sum_div, Finset.sum_comm, div_div, mul_comm (Fintype.card _:ℝ),
      ← div_div, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [avgLpNorm_pow_nat hqpos]
    congr 1
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hn := norm_padicExt_parabolicShift p k N a a hk le_rfl ha ξ ξ rfl f c w
    rw [hres_id] at hn
    rw [hn]
  have hpoint: ∀ c: Fin k → ZMod (p^(k * N)),
      avgLpNorm (q:ℝ) (padicExt p k (N - a) (parabolicPush p k N a ξ f c))^q ≤
        padicDecouplingConst p k (N - a)^q *
          padicClassL2Norm p k (N - a) (a - a) ξ' (parabolicPush p k N a ξ f c)^q := by
    intro c
    rw [hL2_eq,← mul_pow]
    exact pow_le_pow_left₀ (avgLpNorm_nonneg _ _)
      (avgLpNorm_padicExt_le p k (N - a) hk (parabolicPush p k N a ξ f c)) q
  have hle_q :
      avgLpNorm (q:ℝ) (padicExt p k N (padicRestrict p k N a ξ f))^q ≤
        padicDecouplingConst p k (N - a)^q *
          ((∑ c: Fin k → ZMod (p^(k * N)),
            padicClassL2Norm p k (N - a) (a - a) ξ' (parabolicPush p k N a ξ f c)^q) /
          (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ)) := by
    rw [havg,← mul_div_assoc, Finset.mul_sum]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun c _ ↦ hpoint c) (Nat.cast_nonneg _)
  have hroot := Real.rpow_le_rpow (pow_nonneg (avgLpNorm_nonneg _ _) _) hle_q
    (by positivity: (0:ℝ) ≤ 1 / (q:ℝ))
  rw [← Real.rpow_natCast _ q,← Real.rpow_mul (avgLpNorm_nonneg _ _),
    mul_one_div_cancel (Nat.cast_ne_zero.mpr hqpos.ne'), Real.rpow_one,
    Real.mul_rpow (pow_nonneg (padicDecouplingConst_nonneg _ _ _) _)
      (div_nonneg (Finset.sum_nonneg fun _ _ ↦
        pow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _) (Nat.cast_nonneg _)),
    ← Real.rpow_natCast _ q,← Real.rpow_mul (padicDecouplingConst_nonneg _ _ _),
    mul_one_div_cancel (Nat.cast_ne_zero.mpr hqpos.ne'), Real.rpow_one] at hroot
  exact hroot.trans (mul_le_mul_of_nonneg_left
    (avg_parabolicPush_classL2_le p k N a a hk le_rfl ha ξ ξ rfl f)
    (padicDecouplingConst_nonneg _ _ _))

set_option maxHeartbeats 3200000 in
theorem padicBilinearConst_le_parabolic (p k r N a b:ℕ) [NeZero p]
    (hr1: 1 ≤ r) (hrk: r < k) (ha: a ≤ N) (hb: b ≤ N) :
    padicBilinearConst p k r N a b ≤
      padicDecouplingConst p k (N - a) ^
          (((r * (r + 1):ℕ):ℝ) / ((k * (k + 1):ℕ):ℝ)) *
      padicDecouplingConst p k (N - b) ^
          (((k * (k + 1) - r * (r + 1):ℕ):ℝ) / ((k * (k + 1):ℕ):ℝ)) := by
  set q: ℕ := k * (k + 1)
  set er: ℕ := r * (r + 1)
  obtain ⟨hk, hqpos, her_pos, her_lt⟩ := bilinear_exponents_props hr1 hrk
  set θ: ℝ := (er:ℝ) / (q:ℝ)
  have hθ0: 0 < θ := div_pos (Nat.cast_pos.mpr her_pos) (Nat.cast_pos.mpr hqpos)
  have hθ1: θ < 1 := (div_lt_one (Nat.cast_pos.mpr hqpos)).mpr (Nat.cast_lt.mpr her_lt)
  have h1θ: 1 - θ = ((q - er:ℕ):ℝ) / (q:ℝ) := by
    rw [Nat.cast_sub her_lt.le, sub_div, div_self (Nat.cast_ne_zero.mpr hqpos.ne')]
  apply padicBilinearConst_le_of_forall p k r N a b
    (mul_nonneg (Real.rpow_nonneg (padicDecouplingConst_nonneg _ _ _) _)
      (Real.rpow_nonneg (padicDecouplingConst_nonneg _ _ _) _))
  intro f ξ η _
  have hterm: ∀ c: Fin k → ZMod (p^(k * N)),
      ‖padicExt p k N (padicRestrict p k N a ξ f) c‖^er *
      ‖padicExt p k N (padicRestrict p k N b η f) c‖^(q - er) =
      (‖padicExt p k N (padicRestrict p k N a ξ f) c‖^q)^θ *
      (‖padicExt p k N (padicRestrict p k N b η f) c‖^q)^(1 - θ) := by
    intro c
    rw [← Real.rpow_natCast _ q,← Real.rpow_natCast _ q,
      ← Real.rpow_mul (norm_nonneg _),← Real.rpow_mul (norm_nonneg _),
      h1θ, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hqpos.ne'),
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hqpos.ne'),
      Real.rpow_natCast, Real.rpow_natCast]
  change ((∑ c: Fin k → ZMod (p^(k * N)),
      ‖padicExt p k N (padicRestrict p k N a ξ f) c‖^er *
      ‖padicExt p k N (padicRestrict p k N b η f) c‖^(q - er)) / _)^(1 / (q:ℝ)) ≤ _
  simp_rw [hterm]
  have hhold := avg_holder_le hθ0 hθ1
    (fun c ↦ ‖padicExt p k N (padicRestrict p k N a ξ f) c‖^q)
    (fun c ↦ ‖padicExt p k N (padicRestrict p k N b η f) c‖^q)
    (fun _ ↦ pow_nonneg (norm_nonneg _) _) (fun _ ↦ pow_nonneg (norm_nonneg _) _)
  have hpow := Real.rpow_le_rpow
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (Real.rpow_nonneg (pow_nonneg (norm_nonneg _) _) _)
        (Real.rpow_nonneg (pow_nonneg (norm_nonneg _) _) _)) (Nat.cast_nonneg _))
    hhold (by positivity: (0:ℝ) ≤ 1 / (q:ℝ))
  have havgA0: 0 ≤ (∑ x, ‖padicExt p k N (padicRestrict p k N a ξ f) x‖^q) /
      (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _) (Nat.cast_nonneg _)
  have havgB0: 0 ≤ (∑ x, ‖padicExt p k N (padicRestrict p k N b η f) x‖^q) /
      (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _) (Nat.cast_nonneg _)
  rw [Real.mul_rpow (Real.rpow_nonneg havgA0 _) (Real.rpow_nonneg havgB0 _),
    ← Real.rpow_mul havgA0,← Real.rpow_mul havgB0,
    mul_comm θ, mul_comm (1 - θ),
    Real.rpow_mul havgA0, Real.rpow_mul havgB0] at hpow
  have hA: ((∑ c, ‖padicExt p k N (padicRestrict p k N a ξ f) c‖^q) /
      (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ))^(1 / (q:ℝ)) =
      avgLpNorm (q:ℝ) (padicExt p k N (padicRestrict p k N a ξ f)) := by
    rw [avgLpNorm_eq]; congr 2; exact Finset.sum_congr rfl fun _ _ ↦ (Real.rpow_natCast _ _).symm
  have hB: ((∑ c, ‖padicExt p k N (padicRestrict p k N b η f) c‖^q) /
      (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ))^(1 / (q:ℝ)) =
      avgLpNorm (q:ℝ) (padicExt p k N (padicRestrict p k N b η f)) := by
    rw [avgLpNorm_eq]; congr 2; exact Finset.sum_congr rfl fun _ _ ↦ (Real.rpow_natCast _ _).symm
  rw [hA, hB] at hpow
  have hDa := padicDecoupling_parabolic p k N a hk ha ξ f
  have hDb := padicDecoupling_parabolic p k N b hk hb η f
  have h2 := mul_le_mul
    (Real.rpow_le_rpow (avgLpNorm_nonneg _ _) hDa hθ0.le)
    (Real.rpow_le_rpow (avgLpNorm_nonneg _ _) hDb (sub_nonneg.mpr hθ1.le))
    (Real.rpow_nonneg (avgLpNorm_nonneg _ _) _)
    (Real.rpow_nonneg (mul_nonneg (padicDecouplingConst_nonneg _ _ _)
      (padicClassL2Norm_nonneg _ _ _ _ _ _)) _)
  refine (hpow.trans h2).trans_eq ?_
  rw [Real.mul_rpow (padicDecouplingConst_nonneg _ _ _) (padicClassL2Norm_nonneg _ _ _ _ _ _),
    Real.mul_rpow (padicDecouplingConst_nonneg _ _ _) (padicClassL2Norm_nonneg _ _ _ _ _ _),
    h1θ]
  dsimp only [θ, er, q]
  ring

set_option maxHeartbeats 3200000 in
theorem padicBilinearConst_one_holder (p k N a b:ℕ) [NeZero p]
    (hk2: 2 ≤ k) (ha: a ≤ N) (hb: b ≤ N) :
    padicBilinearConst p k 1 N a b ≤
      padicDecouplingConst p k (N - b)^(((k - 1:ℕ):ℝ) / (k:ℝ)) *
      padicBilinearConst p k (k - 1) N b a^((1:ℝ) / (k:ℝ)) := by
  set q: ℕ := k * (k + 1)
  set ek1: ℕ := (k - 1) * (k - 1 + 1)
  have hkpos: 0 < k := by omega
  have hqpos: 0 < q := Nat.mul_pos hkpos (Nat.succ_pos k)
  apply padicBilinearConst_le_of_forall p k 1 N a b
    (mul_nonneg (Real.rpow_nonneg (padicDecouplingConst_nonneg _ _ _) _)
      (Real.rpow_nonneg (padicBilinearConst_nonneg _ _ _ _ _ _) _))
  intro f ξ η hsep
  have haux := padicBilinear_one_holder_aux p k N a b hk2 ha hb f ξ η hsep
  have hpar := padicDecoupling_parabolic p k N b (by omega) hb η f
  have hstep := mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (avgLpNorm_nonneg _ _) hpar
      (div_nonneg (Nat.cast_nonneg (k - 1)) (Nat.cast_nonneg k)))
    (Real.rpow_nonneg (mul_nonneg (mul_nonneg (padicBilinearConst_nonneg p k (k - 1) N b a)
      (Real.rpow_nonneg (padicClassL2Norm_nonneg p k N b η f) ((ek1:ℝ) / (q:ℝ))))
      (Real.rpow_nonneg (padicClassL2Norm_nonneg p k N a ξ f) (((q - ek1:ℕ):ℝ) / (q:ℝ))))
      ((1:ℝ) / (k:ℝ)))
  refine (haux.trans hstep).trans_eq ?_
  set Lξ := padicClassL2Norm p k N a ξ f
  set Lη := padicClassL2Norm p k N b η f
  have hLξ0: 0 ≤ Lξ := padicClassL2Norm_nonneg _ _ _ _ _ _
  have hLη0: 0 ≤ Lη := padicClassL2Norm_nonneg _ _ _ _ _ _
  rw [Real.mul_rpow (padicDecouplingConst_nonneg _ _ _) hLη0,
    Real.mul_rpow (mul_nonneg (padicBilinearConst_nonneg _ _ _ _ _ _) (Real.rpow_nonneg hLη0 _))
      (Real.rpow_nonneg hLξ0 _),
    Real.mul_rpow (padicBilinearConst_nonneg _ _ _ _ _ _) (Real.rpow_nonneg hLη0 _),
    ← Real.rpow_mul hLη0,← Real.rpow_mul hLξ0]
  have hek1_le: ek1 ≤ q := Nat.mul_le_mul (by omega) (by omega)
  have hq2_le: 2 ≤ q := by change 2 ≤ k * (k + 1); nlinarith
  have hk1: ((k - 1:ℕ):ℝ) = (k:ℝ) - 1 := by
    rw [Nat.cast_sub (by omega: 1 ≤ k), Nat.cast_one]
  have hqne: (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hqpos.ne'
  have hkne: (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hkpos.ne'
  have hexpξ: ((q - ek1:ℕ):ℝ) / (q:ℝ) * ((1:ℝ) / (k:ℝ)) =
      ((1 * (1 + 1):ℕ):ℝ) / (q:ℝ) := by
    rw [Nat.cast_sub hek1_le]
    simp only [q, ek1, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hk1]
    field_simp [hkne]; ring
  have hexpη: ((k - 1:ℕ):ℝ) / (k:ℝ) +
      (ek1:ℝ) / (q:ℝ) * ((1:ℝ) / (k:ℝ)) =
      ((q - 1 * (1 + 1):ℕ):ℝ) / (q:ℝ) := by
    rw [show 1 * (1 + 1) = 2 from rfl, Nat.cast_sub hq2_le]
    simp only [q, ek1, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, hk1]
    field_simp [hkne]; ring
  have hLη_comb: Lη^(((k - 1:ℕ):ℝ) / (k:ℝ)) *
      Lη^((ek1:ℝ) / (q:ℝ) * ((1:ℝ) / (k:ℝ))) =
      Lη^(((q - 1 * (1 + 1):ℕ):ℝ) / (q:ℝ)) := by
    by_cases h0: Lη = 0
    · rw [h0]
      have h1: ((k - 1:ℕ):ℝ) / (k:ℝ) ≠ 0 :=
        div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hkne
      have h2: ((q - 1 * (1 + 1):ℕ):ℝ) / (q:ℝ) ≠ 0 :=
        div_ne_zero (Nat.cast_ne_zero.mpr
          (Nat.sub_pos_of_lt (by change 2 < k * (k + 1); nlinarith)).ne') hqne
      rw [Real.zero_rpow h1, zero_mul, Real.zero_rpow h2]
    · rw [← Real.rpow_add (lt_of_le_of_ne hLη0 (Ne.symm h0)), hexpη]
  rw [hexpξ]
  calc
    padicDecouplingConst p k (N - b)^(((k - 1:ℕ):ℝ) / (k:ℝ)) *
        Lη^(((k - 1:ℕ):ℝ) / (k:ℝ)) *
      (padicBilinearConst p k (k - 1) N b a^((1:ℝ) / (k:ℝ)) *
        Lη^((ek1:ℝ) / (q:ℝ) * ((1:ℝ) / (k:ℝ))) *
        Lξ^(((1 * (1 + 1):ℕ):ℝ) / (q:ℝ)))
        = padicDecouplingConst p k (N - b)^(((k - 1:ℕ):ℝ) / (k:ℝ)) *
          padicBilinearConst p k (k - 1) N b a^((1:ℝ) / (k:ℝ)) *
          Lξ^(((1 * (1 + 1):ℕ):ℝ) / (q:ℝ)) *
          (Lη^(((k - 1:ℕ):ℝ) / (k:ℝ)) *
            Lη^((ek1:ℝ) / (q:ℝ) * ((1:ℝ) / (k:ℝ)))) := by ring
    _ = _ := by rw [hLη_comb]

end MeasureTheory

namespace MeasureTheory

set_option maxHeartbeats 3200000 in
private lemma hockey_stick_choose (n:ℕ) :
    ∀ j: ℕ, ∑ i ∈ Finset.range (j + 1), (n + i).choose i = (n + j + 1).choose j
  | 0 => by simp
  | j + 1 => by
    calc ∑ i ∈ Finset.range (j + 2), (n + i).choose i
        = (n + j + 1).choose j + (n + j + 1).choose (j + 1) := by
          rw [Finset.sum_range_succ, hockey_stick_choose n j,
            show n + (j + 1) = n + j + 1 by omega]
      _ = (n + (j + 1) + 1).choose (j + 1) := by
          rw [show n + (j + 1) + 1 = (n + j + 1) + 1 by omega]
          exact (Nat.choose_succ_succ (n + j + 1) j).symm

set_option maxHeartbeats 3200000 in
private lemma isUnit_zmod_prime_pow_of_not_dvd {p M: ℕ} (hp: p.Prime) {a: ℕ}
    (hndvd: ¬ p ∣ a): IsUnit (a: ZMod (p^M)) := by
  rw [ZMod.isUnit_iff_coprime]
  exact (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right M

set_option maxHeartbeats 3200000 in
private lemma isUnit_sub_zmod_prime_pow {p M a b: ℕ} [NeZero p] (hp: p.Prime) (hM: 1 ≤ M)
    (ξ: ZMod (p^a)) (η: ZMod (p^b)) (hsep: ξ.val % p ≠ η.val % p) :
    IsUnit ((ξ.val: ZMod (p^M)) - (η.val: ZMod (p^M))) := by
  set δ: ZMod (p^M) := (ξ.val: ZMod (p^M)) - (η.val: ZMod (p^M))
  rw [← ZMod.natCast_zmod_val δ]
  refine isUnit_zmod_prime_pow_of_not_dvd hp fun hdvd ↦ hsep ?_
  let π: ZMod (p^M) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
  have hπ0: π δ = 0 := by
    rw [← ZMod.natCast_zmod_val δ, map_natCast, ZMod.natCast_eq_zero_iff]
    exact hdvd
  have hπsub: π δ = (ξ.val: ZMod p) - (η.val: ZMod p) := by
    simp only [δ, map_sub, map_natCast]
  have heq: (ξ.val: ZMod p) = (η.val: ZMod p) := sub_eq_zero.mp (hπsub.symm.trans hπ0)
  have hval := congrArg ZMod.val heq
  simpa only [ZMod.val_natCast] using hval

set_option maxHeartbeats 3200000 in
private lemma prime_le_of_dvd_factorial {p: ℕ} (hp: p.Prime) :
    ∀ k: ℕ, p ∣ k.factorial → p ≤ k
  | 0, h => absurd (Nat.le_of_dvd Nat.zero_lt_one h) (by have := hp.two_le; omega)
  | k + 1, h => by
    rw [Nat.factorial_succ] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact Nat.le_of_dvd (Nat.succ_pos k) h1
    · exact (prime_le_of_dvd_factorial hp k h2).trans (Nat.le_succ k)

set_option maxHeartbeats 3200000 in
private lemma isUnit_choose_zmod_prime_pow {p M k r: ℕ} (hp: p.Prime) (hkp: k < p)
    (hrk: r ≤ k): IsUnit ((Nat.choose k r:ℕ): ZMod (p^M)) := by
  refine isUnit_zmod_prime_pow_of_not_dvd hp fun hdvd ↦ ?_
  have hfac: p ∣ k.factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial hrk]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
  have hle: p ≤ k := prime_le_of_dvd_factorial hp k hfac
  omega

private noncomputable def invTruncPoly {R: Type*} [CommRing R] (r:ℕ) (δinv: R) :
    Polynomial R :=
  ∑ j ∈ Finset.range (r + 1), Polynomial.C ((-1: R)^j * δinv^(j + 1)) * Polynomial.X^j

set_option maxHeartbeats 3200000 in
private lemma invTruncPoly_coeff {R: Type*} [CommRing R] (r:ℕ) (δinv: R) (j:ℕ) :
    (invTruncPoly r δinv).coeff j = if j ≤ r then (-1: R)^j * δinv^(j + 1) else 0 := by
  dsimp only [invTruncPoly]
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

set_option maxHeartbeats 3200000 in
private lemma mul_invTruncPoly {R: Type*} [CommRing R] (r:ℕ) {δ δinv: R}
    (hδ: δ * δinv = 1) :
    (Polynomial.C δ + Polynomial.X) * invTruncPoly r δinv =
      1 + Polynomial.C ((-1: R)^r * δinv^(r + 1)) * Polynomial.X^(r + 1) := by
  ext j
  rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_C_mul, Polynomial.coeff_one, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  cases j with
  | zero =>
    have hne: 0 ≠ r + 1 := (Nat.succ_ne_zero r).symm
    simp only [Polynomial.coeff_X_mul_zero, add_zero, invTruncPoly_coeff, Nat.zero_le, ↓reduceIte,
      pow_zero, zero_add, pow_one, one_mul, hne, hδ]
  | succ m =>
    rw [Polynomial.coeff_X_mul, invTruncPoly_coeff, invTruncPoly_coeff]
    simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add]
    by_cases hm: m + 1 ≤ r
    · have hm': m ≤ r := by omega
      have hne: m + 1 ≠ r + 1 := by omega
      simp only [hm, hm', hne, ↓reduceIte]
      calc δ * ((-1: R)^(m + 1) * δinv^(m + 1 + 1)) + (-1: R)^m * δinv^(m + 1)
          = (δ * δinv) * (-1: R)^(m + 1) * δinv^(m + 1) +
              (-1: R)^m * δinv^(m + 1) := by rw [pow_succ]; ring
        _ = 0 := by rw [hδ, pow_succ]; ring
    · by_cases hmr: m = r
      · subst hmr
        simp only [hm, le_rfl, ↓reduceIte, mul_zero, zero_add]
      · have hm': ¬ m ≤ r := by omega
        have hne: m + 1 ≠ r + 1 := by omega
        simp only [hm, hm', hne, ↓reduceIte, mul_zero, add_zero]

set_option maxHeartbeats 3200000 in
private lemma pow_mul_invTruncPoly_pow_coeff {R: Type*} [CommRing R] (r m:ℕ) {δ δinv: R}
    (hδ: δ * δinv = 1) {j: ℕ} (hj: j ≤ r) :
    ((Polynomial.C δ + Polynomial.X)^m * invTruncPoly r δinv^m).coeff j =
      if j = 0 then 1 else 0 := by
  rw [← mul_pow, mul_invTruncPoly r hδ, add_comm 1, add_pow,← Polynomial.lcoeff_apply,
    map_sum]
  simp only [Polynomial.lcoeff_apply]
  rw [Finset.sum_eq_single 0]
  · simp [Polynomial.coeff_one]
  · intro i _ hi0
    have hgt: j < (r + 1) * i := by
      have: 1 ≤ i := Nat.pos_of_ne_zero hi0
      nlinarith
    rw [one_pow, mul_one, mul_pow,← Polynomial.C_pow,← pow_mul, mul_assoc,
      Polynomial.coeff_C_mul, Polynomial.coeff_mul_natCast, Polynomial.coeff_X_pow]
    simp only [hgt.ne, ↓reduceIte, zero_mul, mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h

set_option maxHeartbeats 3200000 in
private lemma invTruncPoly_pow_coeff {R: Type*} [CommRing R] (r:ℕ) (δinv: R) :
    ∀ m: ℕ, 1 ≤ m → ∀ j ≤ r,
      (invTruncPoly r δinv^m).coeff j =
        (-1: R)^j * ((Nat.choose (m + j - 1) j:ℕ): R) * δinv^(m + j)
  | 0, hm, _, _ => absurd hm (by omega)
  | 1, _, j, hj => by
    rw [pow_one, invTruncPoly_coeff]
    simp only [hj, ↓reduceIte]
    rw [show 1 + j - 1 = j by omega, Nat.choose_self, Nat.cast_one, mul_one, add_comm 1 j]
  | m + 2, _, j, hj => by
    rw [pow_succ, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ (invTruncPoly r δinv^(m + 1)).coeff a * (invTruncPoly r δinv).coeff b) j]
    have hterm: ∀ i ∈ Finset.range (j + 1),
        (invTruncPoly r δinv^(m + 1)).coeff i * (invTruncPoly r δinv).coeff (j - i) =
          (-1: R)^j * δinv^(m + 2 + j) * ((Nat.choose (m + i) i:ℕ): R) := by
      intro i hi
      have hij: i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hir: i ≤ r := hij.trans hj
      have hjir: j - i ≤ r := (Nat.sub_le j i).trans hj
      rw [invTruncPoly_pow_coeff r δinv (m + 1) (by omega) i hir, invTruncPoly_coeff]
      simp only [hjir, ↓reduceIte, show m + 1 + i - 1 = m + i by omega]
      have hsign: (-1: R)^i * (-1: R)^(j - i) = (-1: R)^j := by
        rw [← pow_add, Nat.add_sub_of_le hij]
      have hpow: δinv^(m + 1 + i) * δinv^(j - i + 1) = δinv^(m + 2 + j) := by
        rw [← pow_add]; congr 1; omega
      calc (-1: R)^i * ((Nat.choose (m + i) i:ℕ): R) * δinv^(m + 1 + i) *
            ((-1: R)^(j - i) * δinv^(j - i + 1))
          = ((-1: R)^i * (-1: R)^(j - i)) *
              (δinv^(m + 1 + i) * δinv^(j - i + 1)) *
              ((Nat.choose (m + i) i:ℕ): R) := by ring
        _ = (-1: R)^j * δinv^(m + 2 + j) * ((Nat.choose (m + i) i:ℕ): R) := by
          rw [hsign, hpow]
    rw [Finset.sum_congr rfl hterm,← Finset.mul_sum,← Nat.cast_sum, hockey_stick_choose m j]
    rw [show m + 2 + j - 1 = m + j + 1 by omega]
    ring

set_option maxHeartbeats 3200000 in
private lemma exists_lift_poly (p k r N a a' b:ℕ) [NeZero p]
    (hp: p.Prime) (hkp: k < p) (hr1: 1 ≤ r) (hrk: r < k)
    (ha1: 1 ≤ a) (haa': a ≤ a') (ha'N: a' ≤ N)
    (hstep: r * a' ≤ (r + 1) * a) (hcond: r * a' ≤ (k - r + 1) * b)
    (ξ: ZMod (p^a)) (η: ZMod (p^b)) (hsep: ξ.val % p ≠ η.val % p)
    (w: Fin r → ZMod (p^(r * (a' - a)))) :
    ∃ (shift: Fin k → ZMod (p^(k * N))) (cξ cη: ZMod (p^(k * N))),
      (∀ n: ZMod (p^(k * N)), n.val % p^b = η.val % p^b →
        ∑ j: Fin k, shift j * n^(j.val + 1) = cη) ∧
      (∀ n: ZMod (p^(k * N)), n.val % p^a = ξ.val % p^a →
        zmodChar (p^(k * N)) (∑ j: Fin k, shift j * n^(j.val + 1)) =
          zmodChar (p^(k * N)) cξ *
          zmodChar (p^(r * (a' - a)))
            (∑ t: Fin r, w t *
              ((n.val / p^a:ℕ): ZMod (p^(r * (a' - a))))^(t.val + 1))) := by
  let R := ZMod (p^(k * N))
  set m: ℕ := k - r + 1
  have hm1: 1 ≤ m := by omega
  have hkm: m + (r - 1) = k := by omega
  have hkN_ge: r * a' ≤ k * N := Nat.mul_le_mul hrk.le ha'N
  have hkN_pos: 1 ≤ k * N := by nlinarith
  let ξ₀: R := (ξ.val: R)
  let η₀: R := (η.val: R)
  let δ: R := ξ₀ - η₀
  have hδ_unit: IsUnit δ := isUnit_sub_zmod_prime_pow hp hkN_pos ξ η hsep
  obtain ⟨δinv, hδ⟩ := hδ_unit.exists_right_inv
  let S: Polynomial R := invTruncPoly r δinv^m
  have hSr_eq: S.coeff r = (-1: R)^r * ((Nat.choose k r:ℕ): R) * δinv^(k + 1) := by
    have h := invTruncPoly_pow_coeff r δinv m hm1 r le_rfl
    have h1: m + r - 1 = k := by omega
    have h2: m + r = k + 1 := by omega
    dsimp only [S]
    rw [h1, h2] at h
    exact h
  have hSr_unit: IsUnit (S.coeff r) := by
    rw [hSr_eq]
    have hu1: IsUnit ((-1: R)^r) := isUnit_one.neg.pow r
    have hu2: IsUnit ((Nat.choose k r:ℕ): R) :=
      isUnit_choose_zmod_prime_pow hp hkp hrk.le
    have hu3: IsUnit (δinv^(k + 1)) :=
      (isUnit_iff_exists_inv.mpr ⟨δ,by rw [mul_comm, hδ]⟩).pow (k + 1)
    exact (hu1.mul hu2).mul hu3
  obtain ⟨u_inv, hu_inv⟩ := hSr_unit.exists_left_inv
  let D₀: Polynomial R :=
    ∑ t: Fin r,
      Polynomial.C (((p^((r - (t.val + 1)) * a):ℕ): R) * ((w t).val: R)) *
        Polynomial.X^(t.val + 1)
  let d₀: R := -(u_inv * (S * D₀).coeff r)
  let D: Polynomial R := Polynomial.C d₀ + D₀
  have hSD_r: (S * D).coeff r = 0 := by
    rw [show S * D = S * Polynomial.C d₀ + S * D₀ from mul_add _ _ _,
      Polynomial.coeff_add, Polynomial.coeff_mul_C]
    calc S.coeff r * d₀ + (S * D₀).coeff r
        = -(u_inv * S.coeff r) * (S * D₀).coeff r + (S * D₀).coeff r := by
          dsimp only [d₀]; ring
      _ = 0 := by rw [hu_inv]; ring
  let T: Polynomial R :=
    ∑ j ∈ Finset.range r, Polynomial.C ((S * D).coeff j) * Polynomial.X^j
  have hT_coeff: ∀ j: ℕ, T.coeff j = if j < r then (S * D).coeff j else 0 := by
    intro j
    dsimp only [T]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_range]
  have hT_eq: ∀ j ≤ r, T.coeff j = (S * D).coeff j := by
    intro j hj
    rw [hT_coeff]
    by_cases hlt: j < r
    · simp only [hlt, ↓reduceIte]
    · have hjeq: j = r := by omega
      subst hjeq
      simp only [lt_irrefl, ↓reduceIte, hSD_r]
  have hdiv: Polynomial.X^(r + 1) ∣ (Polynomial.C δ + Polynomial.X)^m * T - D := by
    rw [Polynomial.X_pow_dvd_iff]
    intro j hj
    have hjr: j ≤ r := Nat.lt_succ_iff.mp hj
    rw [Polynomial.coeff_sub, sub_eq_zero]
    have h1: ((Polynomial.C δ + Polynomial.X)^m * T).coeff j =
        ((Polynomial.C δ + Polynomial.X)^m * (S * D)).coeff j := by
      rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx2: x.2 ≤ r := by
        have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        omega
      rw [hT_eq x.2 hx2]
    rw [h1,← mul_assoc, Polynomial.coeff_mul]
    rw [Finset.sum_eq_single (0, j)]
    · rw [pow_mul_invTruncPoly_pow_coeff r m hδ (Nat.zero_le r)]
      simp
    · intro x hx hx0
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have hx1_ne: x.1 ≠ 0 := by
        intro h0
        apply hx0
        exact Prod.ext h0 (by omega)
      have hx1_le: x.1 ≤ r := by omega
      rw [pow_mul_invTruncPoly_pow_coeff r m hδ hx1_le]
      simp [hx1_ne]
    · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add j)) h
  obtain ⟨H, hH⟩ := hdiv
  have hpoly_id: (Polynomial.C δ + Polynomial.X)^m * T = D + Polynomial.X^(r + 1) * H :=
    eq_add_of_sub_eq' hH
  let P: Polynomial R :=
    (Polynomial.X - Polynomial.C η₀)^m * T.comp (Polynomial.X - Polynomial.C ξ₀)
  have hP_deg: P.natDegree ≤ k := by
    have hT_deg: T.natDegree ≤ r - 1 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj
      rw [hT_coeff]
      have: ¬ j < r := by omega
      simp only [this, ↓reduceIte]
    have hlin_deg: ∀ c: R, (Polynomial.X - Polynomial.C c).natDegree ≤ 1 := by
      intro c
      exact (Polynomial.natDegree_sub_le _ _).trans
        (max_le Polynomial.natDegree_X_le (by simp))
    have hcomp_deg: (T.comp (Polynomial.X - Polynomial.C ξ₀)).natDegree ≤ r - 1 := by
      calc (T.comp (Polynomial.X - Polynomial.C ξ₀)).natDegree
          ≤ T.natDegree * (Polynomial.X - Polynomial.C ξ₀).natDegree :=
            Polynomial.natDegree_comp_le
        _ ≤ (r - 1) * 1 := Nat.mul_le_mul hT_deg (hlin_deg ξ₀)
        _ = r - 1 := mul_one _
    have hpow_deg: ((Polynomial.X - Polynomial.C η₀)^m).natDegree ≤ m := by
      calc ((Polynomial.X - Polynomial.C η₀)^m).natDegree
          ≤ m * (Polynomial.X - Polynomial.C η₀).natDegree := Polynomial.natDegree_pow_le
        _ ≤ m * 1 := Nat.mul_le_mul_left m (hlin_deg η₀)
        _ = m := mul_one m
    calc P.natDegree
        ≤ ((Polynomial.X - Polynomial.C η₀)^m).natDegree +
            (T.comp (Polynomial.X - Polynomial.C ξ₀)).natDegree := Polynomial.natDegree_mul_le
      _ ≤ m + (r - 1) := Nat.add_le_add hpow_deg hcomp_deg
      _ = k := hkm
  have hP_eval: ∀ n: R,
      P.eval n = P.coeff 0 + ∑ j: Fin k, P.coeff (j.val + 1) * n^(j.val + 1) := by
    intro n
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP_deg), Finset.sum_range_succ',
      pow_zero, mul_one, add_comm]
    congr 1
    exact (Fin.sum_univ_eq_sum_range (fun j ↦ P.coeff (j + 1) * n^(j + 1)) k).symm
  let scale: R := ((p^(k * N - r * a'):ℕ): R)
  refine ⟨fun j ↦ scale * P.coeff (j.val + 1), scale * (d₀ - P.coeff 0), -(scale * P.coeff 0),
    ?_, ?_⟩
  · intro n hn
    have hsum: ∑ j: Fin k, scale * P.coeff (j.val + 1) * n^(j.val + 1) =
        scale * P.eval n - scale * P.coeff 0 := by
      have h1: ∑ j: Fin k, scale * P.coeff (j.val + 1) * n^(j.val + 1) =
          scale * ∑ j: Fin k, P.coeff (j.val + 1) * n^(j.val + 1) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1, hP_eval n]; ring
    rw [hsum]
    have hdiff_η: n - η₀ = ((p^b:ℕ): R) *
        (((n.val / p^b:ℕ): R) - ((η.val / p^b:ℕ): R)) := by
      have h1: (n: R) = ((p^b:ℕ): R) * ((n.val / p^b:ℕ): R) +
          ((n.val % p^b:ℕ): R) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val n,← Nat.div_add_mod n.val (p^b)]
        push_cast; rfl
      have h2: η₀ = ((p^b:ℕ): R) * ((η.val / p^b:ℕ): R) +
          ((η.val % p^b:ℕ): R) := by
        dsimp only [η₀]
        conv_lhs => rw [← Nat.div_add_mod η.val (p^b), Nat.cast_add, Nat.cast_mul]
      conv_lhs => rw [h1, h2, hn]
      ring
    have hzero: scale * (n - η₀)^m = 0 := by
      rw [hdiff_η, mul_pow,← mul_assoc]
      have hfac: scale * ((p^b:ℕ): R)^m = 0 := by
        have hpow: scale * ((p^b:ℕ): R)^m =
            ((p^(k * N - r * a' + b * m):ℕ): R) := by
          dsimp only [scale]; push_cast; rw [← pow_mul,← pow_add]
        rw [hpow, ZMod.natCast_eq_zero_iff]
        exact pow_dvd_pow p (by rw [mul_comm b m]; omega)
      rw [hfac, zero_mul]
    have hPeval: P.eval n = (n - η₀)^m * T.eval (n - ξ₀) := by
      simp only [P, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_comp]
    rw [hPeval,← mul_assoc, hzero, zero_mul, zero_sub]
  · intro n hn
    have hsum: ∑ j: Fin k, scale * P.coeff (j.val + 1) * n^(j.val + 1) =
        scale * P.eval n - scale * P.coeff 0 := by
      have h1: ∑ j: Fin k, scale * P.coeff (j.val + 1) * n^(j.val + 1) =
          scale * ∑ j: Fin k, P.coeff (j.val + 1) * n^(j.val + 1) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1, hP_eval n]; ring
    have hdiff_ξ: n - ξ₀ = ((p^a:ℕ): R) * ((n.val / p^a:ℕ): R) := by
      have hξmod: ξ.val % p^a = ξ.val := Nat.mod_eq_of_lt (ZMod.val_lt ξ)
      have hnat: n.val = ξ.val + p^a * (n.val / p^a) := by
        rw [← hξmod,← hn, add_comm]; exact (Nat.div_add_mod n.val (p^a)).symm
      have hcast: (n: R) = ξ₀ + ((p^a:ℕ): R) * ((n.val / p^a:ℕ): R) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val n, hnat]
        push_cast; rfl
      exact sub_eq_of_eq_add' hcast
    have hPeval: P.eval n = D.eval (n - ξ₀) + (n - ξ₀)^(r + 1) * H.eval (n - ξ₀) := by
      have h1: P.eval n = ((Polynomial.C δ + Polynomial.X)^m * T).eval (n - ξ₀) := by
        simp only [P, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_comp, δ]
        congr 2; ring
      rw [h1, hpoly_id]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    have hrem: scale * ((n - ξ₀)^(r + 1) * H.eval (n - ξ₀)) = 0 := by
      rw [hdiff_ξ, mul_pow,← mul_assoc,← mul_assoc]
      have hfac: scale * ((p^a:ℕ): R)^(r + 1) = 0 := by
        have hpow: scale * ((p^a:ℕ): R)^(r + 1) =
            ((p^(k * N - r * a' + a * (r + 1)):ℕ): R) := by
          dsimp only [scale]; push_cast; rw [← pow_mul,← pow_add]
        rw [hpow, ZMod.natCast_eq_zero_iff]
        exact pow_dvd_pow p (by rw [mul_comm a (r + 1)]; omega)
      rw [hfac, zero_mul, zero_mul]
    set S_nat: ℕ := ∑ t: Fin r, (w t).val * (n.val / p^a)^(t.val + 1)
    have hDeval: scale * D.eval (n - ξ₀) =
        scale * d₀ + ((p^(k * N - r * (a' - a)) * S_nat:ℕ): R) := by
      have hD0: D.eval (n - ξ₀) = d₀ + D₀.eval (n - ξ₀) := by
        simp only [D, Polynomial.eval_add, Polynomial.eval_C]
      rw [hD0, mul_add]
      congr 1
      have hD0_eval: D₀.eval (n - ξ₀) =
          ∑ t: Fin r, ((p^((r - (t.val + 1)) * a):ℕ): R) * ((w t).val: R) *
            (n - ξ₀)^(t.val + 1) := by
        dsimp only [D₀]
        rw [← Polynomial.coe_evalRingHom, map_sum]
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
      rw [hD0_eval, Finset.mul_sum]
      unfold S_nat; rw [Nat.cast_mul, Nat.cast_sum, Finset.mul_sum]
      simp only [Nat.cast_mul, Nat.cast_pow]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [hdiff_ξ, mul_pow, Nat.cast_pow,← pow_mul]
      have hexp: k * N - r * a' + (r - (t.val + 1)) * a + a * (t.val + 1) =
          k * N - r * (a' - a) := by
        have ht: t.val + 1 ≤ r := t.isLt
        have h1: (r - (t.val + 1)) * a + a * (t.val + 1) = r * a := by
          calc (r - (t.val + 1)) * a + a * (t.val + 1)
              = (r - (t.val + 1) + (t.val + 1)) * a := by ring
            _ = r * a := by rw [Nat.sub_add_cancel ht]
        have h2: r * a ≤ r * a' := Nat.mul_le_mul_left r haa'
        have h3: r * (a' - a) = r * a' - r * a := Nat.mul_sub r a' a
        omega
      dsimp only [scale]
      push_cast
      calc (p: R)^(k * N - r * a') *
            ((p: R)^((r - (t.val + 1)) * a) * ((w t).val: R) *
              ((p: R)^(a * (t.val + 1)) * ((n.val / p^a:ℕ): R)^(t.val + 1)))
          = (p: R)^(k * N - r * a' + (r - (t.val + 1)) * a + a * (t.val + 1)) *
              (((w t).val: R) * ((n.val / p^a:ℕ): R)^(t.val + 1)) := by
            rw [pow_add, pow_add]; ring
        _ = (p: R)^(k * N - r * (a' - a)) *
              (((w t).val: R) * ((n.val / p^a:ℕ): R)^(t.val + 1)) := by rw [hexp]
    have htotal: ∑ j: Fin k, scale * P.coeff (j.val + 1) * n^(j.val + 1) =
        scale * (d₀ - P.coeff 0) + ((p^(k * N - r * (a' - a)) * S_nat:ℕ): R) := by
      rw [hsum, hPeval, mul_add, hrem, add_zero, hDeval]; ring
    rw [htotal, zmodChar_add]
    congr 1
    have hmul_eq: p^(k * N - r * (a' - a)) * p^(r * (a' - a)) = p^(k * N) := by
      have hle: r * (a' - a) ≤ k * N := (Nat.mul_le_mul_left r (Nat.sub_le a' a)).trans hkN_ge
      rw [← pow_add, Nat.sub_add_cancel hle]
    have hscale := zmodChar_mul_scale
      (Q₁ := p^(k * N - r * (a' - a))) (Q₂ := p^(r * (a' - a))) S_nat
    have hLHS :
        zmodChar (p^(k * N)) ((p^(k * N - r * (a' - a)) * S_nat:ℕ): R) =
        zmodChar (p^(k * N - r * (a' - a)) * p^(r * (a' - a)))
          ((p^(k * N - r * (a' - a)) * S_nat:ℕ) :
            ZMod (p^(k * N - r * (a' - a)) * p^(r * (a' - a)))) := by
      rw [zmodChar_natCast, zmodChar_natCast, hmul_eq]
    rw [hLHS, hscale]
    congr 1
    simp only [S_nat, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val]

private noncomputable def liftPush (p k r N a a':ℕ) [NeZero p] (ξ: ZMod (p^a))
    (f: ZMod (p^(k * N)) → ℂ) (c: Fin k → ZMod (p^(k * N)))
    (m: ZMod (p^(r * (a' - a)))): ℂ :=
  ∑ n ∈ Finset.univ.filter (fun n: ZMod (p^(k * N)) ↦
      n.val % p^a = ξ.val % p^a ∧
      ((n.val / p^a:ℕ): ZMod (p^(r * (a' - a)))) = m),
    f n * zmodChar (p^(k * N)) (∑ j: Fin k, c j * n^(j.val + 1))

set_option maxHeartbeats 3200000 in
private lemma mod_pow_iff_div_mod' (p h a x y:ℕ) (hp: 0 < p) (hha: h ≤ a) :
    x % p^a = y % p^a ↔
      x % p^h = y % p^h ∧ (x / p^h) % p^(a - h) = (y / p^h) % p^(a - h) := by
  have hpow: p^a = p^h * p^(a - h) := by rw [← pow_add, Nat.add_sub_cancel' hha]
  have hph: 0 < p^h := pow_pos hp h
  have hdecomp: ∀ z: ℕ, z % p^a = z % p^h + p^h * ((z / p^h) % p^(a - h)) := by
    intro z
    have hlt: z % p^h + p^h * ((z / p^h) % p^(a - h)) < p^a := by
      have h1: z % p^h < p^h := Nat.mod_lt z hph
      have h2: (z / p^h) % p^(a - h) < p^(a - h) := Nat.mod_lt _ (pow_pos hp (a - h))
      calc z % p^h + p^h * ((z / p^h) % p^(a - h))
          < p^h + p^h * ((z / p^h) % p^(a - h)) := Nat.add_lt_add_right h1 _
        _ = p^h * ((z / p^h) % p^(a - h) + 1) := by ring
        _ ≤ p^h * p^(a - h) := Nat.mul_le_mul_left _ h2
        _ = p^a := hpow.symm
    have hEq: z = p^a * ((z / p^h) / p^(a - h)) +
        (z % p^h + p^h * ((z / p^h) % p^(a - h))) := by
      have hz1 := Nat.div_add_mod z (p^h)
      have hz2 := Nat.div_add_mod (z / p^h) (p^(a - h))
      calc z = p^h * (z / p^h) + z % p^h := hz1.symm
        _ = p^h * (p^(a - h) * ((z / p^h) / p^(a - h)) +
              (z / p^h) % p^(a - h)) + z % p^h := by rw [hz2]
        _ = (p^h * p^(a - h)) * ((z / p^h) / p^(a - h)) +
              (z % p^h + p^h * ((z / p^h) % p^(a - h))) := by ring
        _ = p^a * ((z / p^h) / p^(a - h)) +
              (z % p^h + p^h * ((z / p^h) % p^(a - h))) := by rw [hpow]
    conv_lhs => rw [hEq]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  constructor
  · intro heq
    have h1: x % p^h = y % p^h := by
      have := congrArg (· % p^h) heq
      simpa only [Nat.mod_mod_of_dvd _ (pow_dvd_pow p hha)] using this
    rw [hdecomp x, hdecomp y, h1] at heq
    exact ⟨h1, Nat.eq_of_mul_eq_mul_left hph (Nat.add_left_cancel heq)⟩
  · rintro ⟨h1, h2⟩
    rw [hdecomp x, hdecomp y, h1, h2]

set_option maxHeartbeats 3200000 in
private lemma norm_padicExt_liftPush_full (p k r N a a':ℕ) [NeZero p]
    (ξ: ZMod (p^a)) (f: ZMod (p^(k * N)) → ℂ)
    (c shift: Fin k → ZMod (p^(k * N))) (cξ: ZMod (p^(k * N)))
    (w: Fin r → ZMod (p^(r * (a' - a))))
    (hphase: ∀ n: ZMod (p^(k * N)), n.val % p^a = ξ.val % p^a →
      zmodChar (p^(k * N)) (∑ j: Fin k, shift j * n^(j.val + 1)) =
        zmodChar (p^(k * N)) cξ *
        zmodChar (p^(r * (a' - a)))
          (∑ t: Fin r, w t *
            ((n.val / p^a:ℕ): ZMod (p^(r * (a' - a))))^(t.val + 1))) :
    ‖padicExt p k N (padicRestrict p k N a ξ f) (c + shift)‖ =
      ‖padicExt p r (a' - a) (liftPush p k r N a a' ξ f c) w‖ := by
  have hsum: padicExt p k N (padicRestrict p k N a ξ f) (c + shift) =
      zmodChar (p^(k * N)) cξ *
        padicExt p r (a' - a) (liftPush p k r N a a' ξ f c) w := by
    rw [padicExt_apply, padicExt_apply, Finset.mul_sum]
    simp_rw [padicRestrict_apply, liftPush, ite_mul, zero_mul, Finset.sum_mul, Finset.mul_sum]
    have hswap :
        ∑ m: ZMod (p^(r * (a' - a))),
          ∑ n ∈ Finset.univ.filter (fun n: ZMod (p^(k * N)) ↦
              n.val % p^a = ξ.val % p^a ∧
              ((n.val / p^a:ℕ): ZMod (p^(r * (a' - a)))) = m),
            zmodChar (p^(k * N)) cξ *
              (f n * zmodChar (p^(k * N)) (∑ j: Fin k, c j * n^(j.val + 1)) *
                zmodChar (p^(r * (a' - a))) (∑ t: Fin r, w t * m^(t.val + 1))) =
        ∑ n: ZMod (p^(k * N)),
          ∑ m: ZMod (p^(r * (a' - a))),
            if n.val % p^a = ξ.val % p^a ∧
                ((n.val / p^a:ℕ): ZMod (p^(r * (a' - a)))) = m then
              zmodChar (p^(k * N)) cξ *
                (f n * zmodChar (p^(k * N)) (∑ j: Fin k, c j * n^(j.val + 1)) *
                  zmodChar (p^(r * (a' - a))) (∑ t: Fin r, w t * m^(t.val + 1)))
            else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_filter _ _
    rw [hswap]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    let m₀: ZMod (p^(r * (a' - a))) := ((n.val / p^a:ℕ): ZMod (p^(r * (a' - a))))
    rw [Finset.sum_eq_single m₀]
    · by_cases hna: n.val % p^a = ξ.val % p^a
      · simp only [hna, m₀, and_true, ↓reduceIte]
        have hadd: (∑ j: Fin k, (c + shift) j * n^(j.val + 1)) =
            (∑ j: Fin k, c j * n^(j.val + 1)) +
            (∑ j: Fin k, shift j * n^(j.val + 1)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by simp [add_mul]
        rw [hadd, zmodChar_add, hphase n hna]
        ring
      · simp only [hna, false_and, ↓reduceIte]
    · intro m _ hne
      rw [ite_eq_right_iff]
      rintro ⟨_, hm⟩
      exact absurd hm.symm hne
    · intro h; exact absurd (Finset.mem_univ m₀) h
  rw [hsum, norm_mul, norm_zmodChar, one_mul]

set_option maxHeartbeats 3200000 in
private lemma norm_padicExt_liftPush_sub (p k r N a a':ℕ) [NeZero p]
    (hr1: 1 ≤ r) (haa': a ≤ a')
    (ξ: ZMod (p^a)) (v: ZMod (p^(a' - a)))
    (f: ZMod (p^(k * N)) → ℂ)
    (c shift: Fin k → ZMod (p^(k * N))) (cξ: ZMod (p^(k * N)))
    (w: Fin r → ZMod (p^(r * (a' - a))))
    (hphase: ∀ n: ZMod (p^(k * N)), n.val % p^a = ξ.val % p^a →
      zmodChar (p^(k * N)) (∑ j: Fin k, shift j * n^(j.val + 1)) =
        zmodChar (p^(k * N)) cξ *
        zmodChar (p^(r * (a' - a)))
          (∑ t: Fin r, w t *
            ((n.val / p^a:ℕ): ZMod (p^(r * (a' - a))))^(t.val + 1))) :
    ‖padicExt p k N
        (padicRestrict p k N a' ((ξ.val + p^a * v.val:ℕ): ZMod (p^a')) f)
        (c + shift)‖ =
      ‖padicExt p r (a' - a)
        (padicRestrict p r (a' - a) (a' - a) v (liftPush p k r N a a' ξ f c)) w‖ := by
  have hp: 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hpow: p^a * p^(a' - a) = p^a' := by rw [← pow_add, Nat.add_sub_cancel' haa']
  let ξ': ZMod (p^a') := ((ξ.val + p^a * v.val:ℕ): ZMod (p^a'))
  have hlt: ξ.val + p^a * v.val < p^a' := by
    calc ξ.val + p^a * v.val
        < p^a + p^a * v.val := Nat.add_lt_add_right (ZMod.val_lt ξ) _
      _ = p^a * (v.val + 1) := by ring
      _ ≤ p^a * p^(a' - a) := Nat.mul_le_mul_left _ (ZMod.val_lt v)
      _ = p^a' := hpow
  have hξ'_val: ξ'.val = ξ.val + p^a * v.val := by
    simp only [ξ', ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hdiv_r: p^(a' - a) ∣ p^(r * (a' - a)) :=
    pow_dvd_pow p (Nat.le_mul_of_pos_left _ hr1)
  have hsum: padicExt p k N (padicRestrict p k N a' ξ' f) (c + shift) =
      zmodChar (p^(k * N)) cξ *
        padicExt p r (a' - a)
          (padicRestrict p r (a' - a) (a' - a) v (liftPush p k r N a a' ξ f c)) w := by
    rw [padicExt_apply, padicExt_apply, Finset.mul_sum]
    simp_rw [padicRestrict_apply, liftPush, ite_mul, zero_mul, Finset.sum_mul]
    have hswap :
        ∑ m: ZMod (p^(r * (a' - a))),
          zmodChar (p^(k * N)) cξ *
          (if m.val % p^(a' - a) = v.val % p^(a' - a) then
            ∑ n ∈ Finset.univ.filter (fun n: ZMod (p^(k * N)) ↦
                n.val % p^a = ξ.val % p^a ∧
                ((n.val / p^a:ℕ): ZMod (p^(r * (a' - a)))) = m),
              f n * zmodChar (p^(k * N)) (∑ j: Fin k, c j * n^(j.val + 1)) *
                zmodChar (p^(r * (a' - a))) (∑ t: Fin r, w t * m^(t.val + 1))
          else 0) =
        ∑ n: ZMod (p^(k * N)),
          ∑ m: ZMod (p^(r * (a' - a))),
            if n.val % p^a = ξ.val % p^a ∧
                ((n.val / p^a:ℕ): ZMod (p^(r * (a' - a)))) = m ∧
                m.val % p^(a' - a) = v.val % p^(a' - a) then
              zmodChar (p^(k * N)) cξ *
                (f n * zmodChar (p^(k * N)) (∑ j: Fin k, c j * n^(j.val + 1)) *
                  zmodChar (p^(r * (a' - a))) (∑ t: Fin r, w t * m^(t.val + 1)))
            else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_filter]
      by_cases hm: m.val % p^(a' - a) = v.val % p^(a' - a)
      · simp only [hm, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        by_cases hn: n.val % p^a = ξ.val % p^a ∧
            ((n.val / p^a:ℕ): ZMod (p^(r * (a' - a)))) = m
        · simp only [hn, and_self, ↓reduceIte]
        · simp only [hn, ↓reduceIte, mul_zero]
          symm
          rw [ite_eq_right_iff]
          exact fun h ↦ absurd ⟨h.1, h.2.1⟩ hn
      · simp only [hm, ↓reduceIte, mul_zero, and_false, Finset.sum_const_zero]
    rw [hswap]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    let m₀: ZMod (p^(r * (a' - a))) := ((n.val / p^a:ℕ): ZMod (p^(r * (a' - a))))
    have hcond: n.val % p^a' = ξ'.val % p^a' ↔
        n.val % p^a = ξ.val % p^a ∧ m₀.val % p^(a' - a) = v.val % p^(a' - a) := by
      rw [mod_pow_iff_div_mod' p a a' n.val ξ'.val hp haa', hξ'_val,
        Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (pow_pos hp a),
        Nat.div_eq_of_lt (ZMod.val_lt ξ), zero_add]
      have hm₀: m₀.val % p^(a' - a) = (n.val / p^a) % p^(a' - a) := by
        simp only [m₀, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hdiv_r]
      rw [hm₀]
    rw [Finset.sum_eq_single m₀]
    · by_cases hna': n.val % p^a' = ξ'.val % p^a'
      · have hpair := hcond.mp hna'
        simp only [hna', hpair.1, hpair.2, m₀, and_true, ↓reduceIte]
        have hadd: (∑ j: Fin k, (c + shift) j * n^(j.val + 1)) =
            (∑ j: Fin k, c j * n^(j.val + 1)) +
            (∑ j: Fin k, shift j * n^(j.val + 1)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by simp [add_mul]
        rw [hadd, zmodChar_add, hphase n hpair.1]
        ring
      · have hnot: ¬(n.val % p^a = ξ.val % p^a ∧
            m₀.val % p^(a' - a) = v.val % p^(a' - a)) := fun hp' ↦ hna' (hcond.mpr hp')
        simp only [hna', ↓reduceIte]
        symm
        rw [ite_eq_right_iff]
        rintro ⟨h1, _, h3⟩
        exact absurd ⟨h1, h3⟩ hnot
    · intro m _ hne
      rw [ite_eq_right_iff]
      rintro ⟨_, hm, _⟩
      exact absurd hm.symm hne
    · intro h; exact absurd (Finset.mem_univ m₀) h
  rw [hsum, norm_mul, norm_zmodChar, one_mul]

set_option maxHeartbeats 3200000 in
theorem padicBilinearConst_lower_decoupling (p k r N a a' b:ℕ) [NeZero p]
    (hp: p.Prime) (hkp: k < p) (hr1: 1 ≤ r) (hrk: r < k)
    (ha1: 1 ≤ a) (haa': a ≤ a') (ha'N: a' ≤ N) (hbN: b ≤ N)
    (hstep: r * a' ≤ (r + 1) * a) (hcond: r * a' ≤ (k - r + 1) * b) :
    padicBilinearConst p k r N a b ≤
      padicDecouplingConst p r (a' - a) ^
          (((r * (r + 1):ℕ):ℝ) / ((k * (k + 1):ℕ):ℝ)) *
        padicBilinearConst p k r N a' b := by
  set q: ℕ := k * (k + 1)
  set er: ℕ := r * (r + 1)
  have hk: 1 ≤ k := by omega
  have hqpos: 0 < q := Nat.mul_pos hk (Nat.succ_pos k)
  have her_pos: 0 < er := Nat.mul_pos hr1 (Nat.succ_pos r)
  have her_even: 2 ∣ er := Nat.even_mul_succ_self r |>.two_dvd
  have her2_ge1: (1:ℝ) ≤ ((er / 2:ℕ):ℝ) := by
    have: 1 ≤ er / 2 := by obtain ⟨m, hm⟩ := her_even; omega
    exact_mod_cast this
  have her2_eq: ((er / 2:ℕ):ℝ) = (er:ℝ) / 2 := by
    have h1: 2 * (er / 2) = er := Nat.mul_div_cancel' her_even
    have hR: (2:ℝ) * ((er / 2:ℕ):ℝ) = (er:ℝ) := by exact_mod_cast h1
    linarith
  have hp_pos: 0 < p := hp.pos
  apply padicBilinearConst_le_of_forall p k r N a b
    (mul_nonneg (Real.rpow_nonneg (padicDecouplingConst_nonneg _ _ _) _)
      (padicBilinearConst_nonneg _ _ _ _ _ _))
  intro f ξ η hsep
  choose shift cξ cη hη_shift hξ_shift using fun w: Fin r → ZMod (p^(r * (a' - a))) ↦
    exists_lift_poly p k r N a a' b hp hkp hr1 hrk ha1 haa' ha'N hstep hcond ξ η hsep w
  have hη_norm: ∀ (c: Fin k → ZMod (p^(k * N))) (w: Fin r → ZMod (p^(r * (a' - a)))),
      ‖padicExt p k N (padicRestrict p k N b η f) (c + shift w)‖ =
        ‖padicExt p k N (padicRestrict p k N b η f) c‖ := by
    intro c w
    have hsum: padicExt p k N (padicRestrict p k N b η f) (c + shift w) =
        zmodChar (p^(k * N)) (cη w) * padicExt p k N (padicRestrict p k N b η f) c := by
      rw [padicExt_apply, padicExt_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [padicRestrict_apply]
      by_cases hnb: n.val % p^b = η.val % p^b
      · simp only [hnb, ↓reduceIte]
        have hadd: (∑ j: Fin k, (c + shift w) j * n^(j.val + 1)) =
            (∑ j: Fin k, c j * n^(j.val + 1)) +
            (∑ j: Fin k, shift w j * n^(j.val + 1)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by simp [add_mul]
        rw [hadd, zmodChar_add, hη_shift w n hnb]
        ring
      · simp only [hnb, ↓reduceIte, zero_mul, mul_zero]
    rw [hsum, norm_mul, norm_zmodChar, one_mul]
  let ξv: ZMod (p^(a' - a)) → ZMod (p^a') :=
    fun v ↦ ((ξ.val + p^a * v.val:ℕ): ZMod (p^a'))
  have hξv_sep: ∀ v: ZMod (p^(a' - a)), (ξv v).val % p ≠ η.val % p := by
    intro v
    have hpow: p^a * p^(a' - a) = p^a' := by rw [← pow_add, Nat.add_sub_cancel' haa']
    have hlt: ξ.val + p^a * v.val < p^a' := by
      calc ξ.val + p^a * v.val
          < p^a + p^a * v.val := Nat.add_lt_add_right (ZMod.val_lt ξ) _
        _ = p^a * (v.val + 1) := by ring
        _ ≤ p^a * p^(a' - a) := Nat.mul_le_mul_left _ (ZMod.val_lt v)
        _ = p^a' := hpow
    have hdiv: p ∣ p^a := dvd_pow_self p (by omega)
    have hmod: (ξv v).val % p = ξ.val % p := by
      simp only [ξv, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      have h1 := congrArg (· % p) (Nat.add_mul_mod_self_left ξ.val (p^a) v.val)
      simpa only [Nat.mod_mod_of_dvd _ hdiv] using h1
    rw [hmod]; exact hsep
  let B: (Fin k → ZMod (p^(k * N))) → ℝ :=
    fun c ↦ ‖padicExt p k N (padicRestrict p k N b η f) c‖^(q - er)
  have hB0: ∀ c, 0 ≤ B c := fun _ ↦ pow_nonneg (norm_nonneg _) _
  let A: ZMod (p^(a' - a)) → (Fin k → ZMod (p^(k * N))) → ℝ := fun v c ↦
    B c^((1:ℝ) / ((er / 2:ℕ):ℝ)) *
      avgLpNorm (er:ℝ)
        (padicExt p r (a' - a)
          (padicRestrict p r (a' - a) (a' - a) v (liftPush p k r N a a' ξ f c)))^2
  have hA0: ∀ v c, 0 ≤ A v c := fun _ _ ↦
    mul_nonneg (Real.rpow_nonneg (hB0 _) _) (sq_nonneg _)
  have hpoint: ∀ c: Fin k → ZMod (p^(k * N)),
      ((∑ w: Fin r → ZMod (p^(r * (a' - a))),
          ‖padicExt p k N (padicRestrict p k N a ξ f) (c + shift w)‖^er *
          ‖padicExt p k N (padicRestrict p k N b η f) (c + shift w)‖^(q - er)) /
        (Fintype.card (Fin r → ZMod (p^(r * (a' - a)))):ℝ)) ≤
      padicDecouplingConst p r (a' - a)^er *
        (∑ v: ZMod (p^(a' - a)), A v c)^((er / 2:ℕ):ℝ) := by
    intro c
    have hrew :
        (∑ w: Fin r → ZMod (p^(r * (a' - a))),
            ‖padicExt p k N (padicRestrict p k N a ξ f) (c + shift w)‖^er *
            ‖padicExt p k N (padicRestrict p k N b η f) (c + shift w)‖^(q - er)) /
          (Fintype.card (Fin r → ZMod (p^(r * (a' - a)))):ℝ) =
        B c * avgLpNorm (er:ℝ) (padicExt p r (a' - a) (liftPush p k r N a a' ξ f c))^er := by
      rw [avgLpNorm_pow_nat her_pos,← mul_div_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [hη_norm c w,
        norm_padicExt_liftPush_full p k r N a a' ξ f c (shift w) (cξ w) w (hξ_shift w)]
      dsimp only [B]; ring
    rw [hrew]
    have hdec := pow_le_pow_left₀ (avgLpNorm_nonneg _ _)
      (avgLpNorm_padicExt_le p r (a' - a) hr1 (liftPush p k r N a a' ξ f c)) er
    rw [mul_pow] at hdec
    have hL2_pow: padicFullL2Norm p r (a' - a) (liftPush p k r N a a' ξ f c)^er =
        (∑ v: ZMod (p^(a' - a)),
          avgLpNorm (er:ℝ) (padicExt p r (a' - a)
            (padicRestrict p r (a' - a) (a' - a) v (liftPush p k r N a a' ξ f c)))^2) ^
          ((er / 2:ℕ):ℝ) := by
      rw [Real.rpow_natCast,← padicFullL2Norm_sq,← pow_mul, Nat.mul_div_cancel' her_even]
    have hmerge: B c * (∑ v: ZMod (p^(a' - a)),
          avgLpNorm (er:ℝ) (padicExt p r (a' - a)
            (padicRestrict p r (a' - a) (a' - a) v (liftPush p k r N a a' ξ f c)))^2) ^
          ((er / 2:ℕ):ℝ) =
        (∑ v: ZMod (p^(a' - a)), A v c)^((er / 2:ℕ):ℝ) := by
      have her2_ne: ((er / 2:ℕ):ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by obtain ⟨m, hm⟩ := her_even; omega)
      have hB_pow :
          (B c^((1:ℝ) / ((er / 2:ℕ):ℝ)))^((er / 2:ℕ):ℝ) = B c := by
        rw [← Real.rpow_mul (hB0 c), one_div_mul_cancel her2_ne, Real.rpow_one]
      rw [← Finset.mul_sum,
        Real.mul_rpow (Real.rpow_nonneg (hB0 c) _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        hB_pow]
    calc B c * avgLpNorm (er:ℝ) (padicExt p r (a' - a) (liftPush p k r N a a' ξ f c))^er
        ≤ B c * (padicDecouplingConst p r (a' - a)^er *
            padicFullL2Norm p r (a' - a) (liftPush p k r N a a' ξ f c)^er) :=
          mul_le_mul_of_nonneg_left hdec (hB0 c)
      _ = padicDecouplingConst p r (a' - a)^er *
            (B c * padicFullL2Norm p r (a' - a) (liftPush p k r N a a' ξ f c)^er) := by ring
      _ = padicDecouplingConst p r (a' - a)^er *
            (∑ v: ZMod (p^(a' - a)), A v c)^((er / 2:ℕ):ℝ) := by rw [hL2_pow, hmerge]
  have hLHS_eq :
      (∑ c: Fin k → ZMod (p^(k * N)),
          ‖padicExt p k N (padicRestrict p k N a ξ f) c‖^er *
          ‖padicExt p k N (padicRestrict p k N b η f) c‖^(q - er)) /
        (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ) =
      (∑ c: Fin k → ZMod (p^(k * N)),
          ((∑ w: Fin r → ZMod (p^(r * (a' - a))),
            ‖padicExt p k N (padicRestrict p k N a ξ f) (c + shift w)‖^er *
            ‖padicExt p k N (padicRestrict p k N b η f) (c + shift w)‖^(q - er)) /
          (Fintype.card (Fin r → ZMod (p^(r * (a' - a)))):ℝ))) /
        (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ) := by
    have htrans: ∀ w: Fin r → ZMod (p^(r * (a' - a))),
        (∑ c: Fin k → ZMod (p^(k * N)),
          ‖padicExt p k N (padicRestrict p k N a ξ f) c‖^er *
          ‖padicExt p k N (padicRestrict p k N b η f) c‖^(q - er)) =
        ∑ c: Fin k → ZMod (p^(k * N)),
          ‖padicExt p k N (padicRestrict p k N a ξ f) (c + shift w)‖^er *
          ‖padicExt p k N (padicRestrict p k N b η f) (c + shift w)‖^(q - er) := fun w ↦
      (Fintype.sum_equiv (Equiv.addRight (shift w)) _ _ (fun _ ↦ rfl)).symm
    have hcard_w: (Fintype.card (Fin r → ZMod (p^(r * (a' - a)))):ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hconst :
        (∑ c: Fin k → ZMod (p^(k * N)),
          ‖padicExt p k N (padicRestrict p k N a ξ f) c‖^er *
          ‖padicExt p k N (padicRestrict p k N b η f) c‖^(q - er)) /
          (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ) =
        (∑ w: Fin r → ZMod (p^(r * (a' - a))),
          ((∑ c: Fin k → ZMod (p^(k * N)),
            ‖padicExt p k N (padicRestrict p k N a ξ f) (c + shift w)‖^er *
            ‖padicExt p k N (padicRestrict p k N b η f) (c + shift w)‖^(q - er)) /
          (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ))) /
          (Fintype.card (Fin r → ZMod (p^(r * (a' - a)))):ℝ) := by
      simp_rw [← htrans]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard_w]
    rw [hconst,← Finset.sum_div, Finset.sum_comm, div_div,
      mul_comm (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ),← div_div, Finset.sum_div]
  have hAv_bound: ∀ v: ZMod (p^(a' - a)),
      ((∑ c: Fin k → ZMod (p^(k * N)), A v c^((er / 2:ℕ):ℝ)) /
        (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ)) ≤
      padicBilinearConst p k r N a' b^q *
        padicClassL2Norm p k N a' (ξv v) f^er *
        padicClassL2Norm p k N b η f^(q - er) := by
    intro v
    have hAv_eq: ∀ c, A v c^((er / 2:ℕ):ℝ) =
        (∑ w: Fin r → ZMod (p^(r * (a' - a))),
          ‖padicExt p k N (padicRestrict p k N a' (ξv v) f) (c + shift w)‖^er *
          ‖padicExt p k N (padicRestrict p k N b η f) (c + shift w)‖^(q - er)) /
        (Fintype.card (Fin r → ZMod (p^(r * (a' - a)))):ℝ) := by
      intro c
      have her2_ne: ((er / 2:ℕ):ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by obtain ⟨m, hm⟩ := her_even; omega)
      dsimp only [A]
      rw [Real.mul_rpow (Real.rpow_nonneg (hB0 c) _) (sq_nonneg _),
        ← Real.rpow_mul (hB0 c), one_div_mul_cancel her2_ne, Real.rpow_one,
        Real.rpow_natCast,← pow_mul, Nat.mul_div_cancel' her_even,
        avgLpNorm_pow_nat her_pos,← mul_div_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [hη_norm c w,
        norm_padicExt_liftPush_sub p k r N a a' hr1 haa' ξ v f c (shift w) (cξ w) w (hξ_shift w)]
      dsimp only [B]; ring
    have havg_eq :
        (∑ c: Fin k → ZMod (p^(k * N)), A v c^((er / 2:ℕ):ℝ)) /
          (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ) =
        (∑ c: Fin k → ZMod (p^(k * N)),
          ‖padicExt p k N (padicRestrict p k N a' (ξv v) f) c‖^er *
          ‖padicExt p k N (padicRestrict p k N b η f) c‖^(q - er)) /
          (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ) := by
      simp_rw [hAv_eq,← Finset.sum_div]
      rw [div_div, mul_comm (Fintype.card (Fin r → ZMod (p^(r * (a' - a)))):ℝ),
        Finset.sum_comm,← div_div, Finset.sum_div]
      have htrans: ∀ w: Fin r → ZMod (p^(r * (a' - a))),
          (∑ c: Fin k → ZMod (p^(k * N)),
            ‖padicExt p k N (padicRestrict p k N a' (ξv v) f) (c + shift w)‖^er *
            ‖padicExt p k N (padicRestrict p k N b η f) (c + shift w)‖^(q - er)) /
            (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ) =
          (∑ c: Fin k → ZMod (p^(k * N)),
            ‖padicExt p k N (padicRestrict p k N a' (ξv v) f) c‖^er *
            ‖padicExt p k N (padicRestrict p k N b η f) c‖^(q - er)) /
            (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ) := by
        intro w
        congr 1
        exact Fintype.sum_equiv (Equiv.addRight (shift w)) _ _ (fun _ ↦ rfl)
      simp_rw [htrans]
      have hcard_w: (Fintype.card (Fin r → ZMod (p^(r * (a' - a)))):ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard_w]
    rw [havg_eq]
    have hbil := padicBilinear_le_padicBilinearConst p k r N a' b hr1 hrk ha'N hbN f (ξv v) η
      (hξv_sep v)
    have hpow := Real.rpow_le_rpow
      (Real.rpow_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _))
        (Nat.cast_nonneg _)) _) hbil (Nat.cast_nonneg q)
    rw [← Real.rpow_mul (div_nonneg (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _))
      (Nat.cast_nonneg _)),
      one_div_mul_cancel (Nat.cast_ne_zero.mpr hqpos.ne'), Real.rpow_one,
      Real.mul_rpow (mul_nonneg (padicBilinearConst_nonneg _ _ _ _ _ _)
        (Real.rpow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _))
        (Real.rpow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _),
      Real.mul_rpow (padicBilinearConst_nonneg _ _ _ _ _ _)
        (Real.rpow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _),
      ← Real.rpow_mul (padicClassL2Norm_nonneg _ _ _ _ _ _),
      ← Real.rpow_mul (padicClassL2Norm_nonneg _ _ _ _ _ _),
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hqpos.ne'),
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hqpos.ne'),
      Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast] at hpow
    exact hpow
  have hsum_L2: ∑ v: ZMod (p^(a' - a)), padicClassL2Norm p k N a' (ξv v) f^2 =
      padicClassL2Norm p k N a ξ f^2 := by
    rw [← padicClassL2Norm_partition p k N a a' haa' ξ f]
    have hpow: p^a * p^(a' - a) = p^a' := by rw [← pow_add, Nat.add_sub_cancel' haa']
    refine Finset.sum_bij (fun (v: ZMod (p^(a' - a))) _ ↦ ξv v) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro v _
      have hlt: ξ.val + p^a * v.val < p^a' := by
        calc ξ.val + p^a * v.val
            < p^a + p^a * v.val := Nat.add_lt_add_right (ZMod.val_lt ξ) _
          _ = p^a * (v.val + 1) := by ring
          _ ≤ p^a * p^(a' - a) := Nat.mul_le_mul_left _ (ZMod.val_lt v)
          _ = p^a' := hpow
      simp only [ξv, Finset.mem_filter, Finset.mem_univ, true_and, ZMod.val_natCast,
        Nat.mod_eq_of_lt hlt, Nat.add_mul_mod_self_left]
    · intro v₁ _ v₂ _ heq
      have hlt1: ξ.val + p^a * v₁.val < p^a' := by
        calc ξ.val + p^a * v₁.val
            < p^a + p^a * v₁.val := Nat.add_lt_add_right (ZMod.val_lt ξ) _
          _ = p^a * (v₁.val + 1) := by ring
          _ ≤ p^a * p^(a' - a) := Nat.mul_le_mul_left _ (ZMod.val_lt v₁)
          _ = p^a' := hpow
      have hlt2: ξ.val + p^a * v₂.val < p^a' := by
        calc ξ.val + p^a * v₂.val
            < p^a + p^a * v₂.val := Nat.add_lt_add_right (ZMod.val_lt ξ) _
          _ = p^a * (v₂.val + 1) := by ring
          _ ≤ p^a * p^(a' - a) := Nat.mul_le_mul_left _ (ZMod.val_lt v₂)
          _ = p^a' := hpow
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
      exact ZMod.val_injective (p^(a' - a))
        (Nat.eq_of_mul_eq_mul_left (pow_pos hp_pos a) (Nat.add_left_cancel hv))
    · intro ξ' hξ'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hξ'
      have hdiv_lt: ξ'.val / p^a < p^(a' - a) := by
        rw [Nat.div_lt_iff_lt_mul (pow_pos hp_pos a), mul_comm, hpow]
        exact ZMod.val_lt ξ'
      refine ⟨((ξ'.val / p^a:ℕ): ZMod (p^(a' - a))), Finset.mem_univ _, ?_⟩
      apply ZMod.val_injective (p^a')
      simp only [ξv, ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
      have hξmod: ξ.val % p^a = ξ.val := Nat.mod_eq_of_lt (ZMod.val_lt ξ)
      have hrecon: ξ.val + p^a * (ξ'.val / p^a) = ξ'.val := by
        rw [← hξmod,← hξ', add_comm]; exact Nat.div_add_mod ξ'.val (p^a)
      rw [hrecon, Nat.mod_eq_of_lt (ZMod.val_lt ξ')]
  have hmink := avg_minkowski_le (Finset.univ: Finset (ZMod (p^(a' - a)))) her2_ge1 A
    (fun v _ c ↦ hA0 v c)
  have hmink_bound :
      ((∑ c: Fin k → ZMod (p^(k * N)),
          (∑ v: ZMod (p^(a' - a)), A v c)^((er / 2:ℕ):ℝ)) /
        (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ)) ^
          ((1:ℝ) / ((er / 2:ℕ):ℝ)) ≤
      (padicBilinearConst p k r N a' b^q * padicClassL2Norm p k N b η f^(q - er)) ^
          ((1:ℝ) / ((er / 2:ℕ):ℝ)) *
        padicClassL2Norm p k N a ξ f^2 := by
    have her2_pos: (0:ℝ) < ((er / 2:ℕ):ℝ) := by linarith
    refine hmink.trans ?_
    calc ∑ v: ZMod (p^(a' - a)),
            ((∑ c, A v c^((er / 2:ℕ):ℝ)) /
              (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ)) ^
                ((1:ℝ) / ((er / 2:ℕ):ℝ))
        ≤ ∑ v: ZMod (p^(a' - a)),
            (padicBilinearConst p k r N a' b^q *
              padicClassL2Norm p k N a' (ξv v) f^er *
              padicClassL2Norm p k N b η f^(q - er)) ^
                ((1:ℝ) / ((er / 2:ℕ):ℝ)) :=
          Finset.sum_le_sum fun v _ ↦ Real.rpow_le_rpow
            (div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (hA0 v _) _)
              (Nat.cast_nonneg _)) (hAv_bound v) (by positivity)
      _ = ∑ v: ZMod (p^(a' - a)),
            (padicBilinearConst p k r N a' b^q * padicClassL2Norm p k N b η f^(q - er)) ^
                ((1:ℝ) / ((er / 2:ℕ):ℝ)) *
              padicClassL2Norm p k N a' (ξv v) f^2 := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          have hrew: padicBilinearConst p k r N a' b^q *
              padicClassL2Norm p k N a' (ξv v) f^er *
              padicClassL2Norm p k N b η f^(q - er) =
              (padicBilinearConst p k r N a' b^q * padicClassL2Norm p k N b η f^(q - er)) *
              (padicClassL2Norm p k N a' (ξv v) f^2)^(er / 2) := by
            rw [← pow_mul, Nat.mul_div_cancel' her_even]; ring
          rw [hrew, Real.mul_rpow (mul_nonneg (pow_nonneg (padicBilinearConst_nonneg _ _ _ _ _ _) _)
              (pow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _)) (pow_nonneg (sq_nonneg _) _),
            ← Real.rpow_natCast _ (er / 2),← Real.rpow_mul (sq_nonneg _),
            mul_one_div_cancel her2_pos.ne', Real.rpow_one]
      _ = (padicBilinearConst p k r N a' b^q * padicClassL2Norm p k N b η f^(q - er)) ^
              ((1:ℝ) / ((er / 2:ℕ):ℝ)) *
            padicClassL2Norm p k N a ξ f^2 := by
          rw [← Finset.mul_sum, hsum_L2]
  have her2_pos: (0:ℝ) < ((er / 2:ℕ):ℝ) := by linarith
  have hsum_er2 :
      (∑ c: Fin k → ZMod (p^(k * N)),
          (∑ v: ZMod (p^(a' - a)), A v c)^((er / 2:ℕ):ℝ)) /
        (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ) ≤
      padicBilinearConst p k r N a' b^q *
        padicClassL2Norm p k N a ξ f^er *
        padicClassL2Norm p k N b η f^(q - er) := by
    have hpow := Real.rpow_le_rpow
      (Real.rpow_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦
        Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ hA0 _ _) _) (Nat.cast_nonneg _)) _)
      hmink_bound her2_pos.le
    rw [← Real.rpow_mul (div_nonneg (Finset.sum_nonneg fun _ _ ↦
        Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ hA0 _ _) _) (Nat.cast_nonneg _)),
      one_div_mul_cancel her2_pos.ne', Real.rpow_one,
      Real.mul_rpow (Real.rpow_nonneg (mul_nonneg
        (pow_nonneg (padicBilinearConst_nonneg _ _ _ _ _ _) _)
        (pow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _)) _) (sq_nonneg _),
      ← Real.rpow_mul (mul_nonneg (pow_nonneg (padicBilinearConst_nonneg _ _ _ _ _ _) _)
        (pow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _)),
      one_div_mul_cancel her2_pos.ne', Real.rpow_one,
      Real.rpow_natCast,← pow_mul, Nat.mul_div_cancel' her_even] at hpow
    linarith
  have hfull_q :
      (∑ c: Fin k → ZMod (p^(k * N)),
          ‖padicExt p k N (padicRestrict p k N a ξ f) c‖^er *
          ‖padicExt p k N (padicRestrict p k N b η f) c‖^(q - er)) /
        (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ) ≤
      padicDecouplingConst p r (a' - a)^er *
        padicBilinearConst p k r N a' b^q *
        padicClassL2Norm p k N a ξ f^er *
        padicClassL2Norm p k N b η f^(q - er) := by
    rw [hLHS_eq]
    calc _ ≤ (∑ c: Fin k → ZMod (p^(k * N)),
              padicDecouplingConst p r (a' - a)^er *
                (∑ v: ZMod (p^(a' - a)), A v c)^((er / 2:ℕ):ℝ)) /
            (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun c _ ↦ hpoint c) (Nat.cast_nonneg _)
      _ = padicDecouplingConst p r (a' - a)^er *
            ((∑ c: Fin k → ZMod (p^(k * N)),
              (∑ v: ZMod (p^(a' - a)), A v c)^((er / 2:ℕ):ℝ)) /
            (Fintype.card (Fin k → ZMod (p^(k * N))):ℝ)) := by
          rw [← Finset.mul_sum, mul_div_assoc]
      _ ≤ padicDecouplingConst p r (a' - a)^er *
            (padicBilinearConst p k r N a' b^q *
              padicClassL2Norm p k N a ξ f^er *
              padicClassL2Norm p k N b η f^(q - er)) :=
          mul_le_mul_of_nonneg_left hsum_er2 (pow_nonneg (padicDecouplingConst_nonneg _ _ _) _)
      _ = _ := by ring
  have hroot := Real.rpow_le_rpow
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _))
      (Nat.cast_nonneg _))
    hfull_q (by positivity: (0:ℝ) ≤ 1 / (q:ℝ))
  have hD0 := padicDecouplingConst_nonneg p r (a' - a)
  have hB'0 := padicBilinearConst_nonneg p k r N a' b
  have hLξ0 := padicClassL2Norm_nonneg p k N a ξ f
  have hLη0 := padicClassL2Norm_nonneg p k N b η f
  rw [Real.mul_rpow (mul_nonneg (mul_nonneg (pow_nonneg hD0 _) (pow_nonneg hB'0 _))
      (pow_nonneg hLξ0 _)) (pow_nonneg hLη0 _),
    Real.mul_rpow (mul_nonneg (pow_nonneg hD0 _) (pow_nonneg hB'0 _)) (pow_nonneg hLξ0 _),
    Real.mul_rpow (pow_nonneg hD0 _) (pow_nonneg hB'0 _),
    ← Real.rpow_natCast _ er,← Real.rpow_natCast _ q,
    ← Real.rpow_natCast _ er,← Real.rpow_natCast _ (q - er),
    ← Real.rpow_mul hD0,← Real.rpow_mul hB'0,← Real.rpow_mul hLξ0,← Real.rpow_mul hLη0,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr hqpos.ne'), Real.rpow_one,
    mul_one_div, mul_one_div] at hroot
  exact hroot

set_option maxHeartbeats 3200000 in
private lemma liftStep_iterate_ge (r:ℕ) (hr1: 1 ≤ r) :
    ∀ t x: ℕ, x + t * (x / r) ≤ (fun y ↦ y + y / r)^[t] x
  | 0, x => by simp
  | t + 1, x => by
    rw [Function.iterate_succ_apply']
    have hih := liftStep_iterate_ge r hr1 t x
    have hge: x ≤ (fun y ↦ y + y / r)^[t] x := le_trans (Nat.le_add_right _ _) hih
    have hdiv: x / r ≤ ((fun y ↦ y + y / r)^[t] x) / r := Nat.div_le_div_right hge
    calc x + (t + 1) * (x / r) = (x + t * (x / r)) + x / r := by ring
      _ ≤ (fun y ↦ y + y / r)^[t] x + ((fun y ↦ y + y / r)^[t] x) / r :=
          Nat.add_le_add hih hdiv

set_option maxHeartbeats 3200000 in
private lemma liftStep_double (r x:ℕ) (hr1: 1 ≤ r) (hrx: r ≤ x) :
    2 * x ≤ (fun y ↦ y + y / r)^[2 * r] x := by
  have h1 := liftStep_iterate_ge r hr1 (2 * r) x
  have hdiv1: 1 ≤ x / r := (Nat.le_div_iff_mul_le hr1).mpr (by simpa using hrx)
  have hmod: x % r < r := Nat.mod_lt x hr1
  have hdm := Nat.div_add_mod x r
  have h2: x ≤ 2 * r * (x / r) := by nlinarith
  omega

set_option maxHeartbeats 3200000 in
private lemma liftStep_pow_two (r:ℕ) (hr1: 1 ≤ r) :
    ∀ d x: ℕ, r ≤ x → 2^d * x ≤ (fun y ↦ y + y / r)^[2 * r * d] x
  | 0, x, _ => by simp
  | d + 1, x, hrx => by
    rw [show 2 * r * (d + 1) = 2 * r + 2 * r * d by ring, Function.iterate_add_apply]
    have hih := liftStep_pow_two r hr1 d x hrx
    have hge: r ≤ (fun y ↦ y + y / r)^[2 * r * d] x := by
      have: 1 ≤ 2^d := Nat.one_le_pow d 2 (by decide)
      nlinarith
    have hdbl := liftStep_double r _ hr1 hge
    calc 2^(d + 1) * x = 2 * (2^d * x) := by rw [pow_succ]; ring
      _ ≤ 2 * (fun y ↦ y + y / r)^[2 * r * d] x := Nat.mul_le_mul_left 2 hih
      _ ≤ _ := hdbl

set_option maxHeartbeats 3200000 in
theorem padicBilinearConst_iterated_lift (p k r N a a' b d:ℕ) [NeZero p]
    (hp: p.Prime) (hkp: k < p) (hr1: 1 ≤ r) (hrk: r < k)
    (ha_r: r ≤ a) (haa': a ≤ a') (ha'N: a' ≤ N) (hbN: b ≤ N)
    (hcond: r * a' ≤ (k - r + 1) * b) (hratio: a' ≤ 2^d * a)
    {C ε: ℝ} (hC: 1 ≤ C) (hε: 0 ≤ ε)
    (hDr: ∀ M: ℕ, padicDecouplingConst p r M ≤ C * (p:ℝ)^(ε * (M:ℝ))) :
    padicBilinearConst p k r N a b ≤
      C^(2 * r * d) * (p:ℝ)^(ε * ((a' - a:ℕ):ℝ)) *
        padicBilinearConst p k r N a' b := by
  have hp1: (1:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp.one_lt.le
  have hp0: (0:ℝ) < (p:ℝ) := by positivity
  have hθ_le: (((r * (r + 1):ℕ):ℝ) / ((k * (k + 1):ℕ):ℝ)) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr (Nat.mul_pos (by omega) (Nat.succ_pos k)))]
    exact_mod_cast Nat.mul_le_mul hrk.le (Nat.add_le_add_right hrk.le 1)
  have hsteps: ∀ s: ℕ, ∀ x: ℕ, 1 ≤ x → x ≤ a' →
      padicBilinearConst p k r N x b ≤
        C^s * (p:ℝ)^(ε * ((min a' ((fun y ↦ y + y / r)^[s] x) - x:ℕ):ℝ)) *
          padicBilinearConst p k r N (min a' ((fun y ↦ y + y / r)^[s] x)) b := by
    intro s
    induction s with
    | zero =>
      intro x _ hxa'
      simp [min_eq_right hxa']
    | succ s ih =>
      intro x hx1 hxa'
      set x₁: ℕ := min a' (x + x / r)
      have hxx₁: x ≤ x₁ := le_min hxa' (Nat.le_add_right _ _)
      have hx₁a': x₁ ≤ a' := min_le_left _ _
      have hstep_cond: r * x₁ ≤ (r + 1) * x := by
        have h1: x₁ ≤ x + x / r := min_le_right _ _
        have h2: r * (x / r) ≤ x := Nat.mul_div_le x r
        calc r * x₁ ≤ r * (x + x / r) := Nat.mul_le_mul_left r h1
          _ = r * x + r * (x / r) := by ring
          _ ≤ r * x + x := Nat.add_le_add_left h2 _
          _ = (r + 1) * x := by ring
      have hstep := padicBilinearConst_lower_decoupling p k r N x x₁ b hp hkp hr1 hrk hx1
        hxx₁ (hx₁a'.trans ha'N) hbN hstep_cond
        ((Nat.mul_le_mul_left r hx₁a').trans hcond)
      have hDpow: padicDecouplingConst p r (x₁ - x) ^
          (((r * (r + 1):ℕ):ℝ) / ((k * (k + 1):ℕ):ℝ)) ≤
          C * (p:ℝ)^(ε * ((x₁ - x:ℕ):ℝ)) := by
        have hbase_ge1: (1:ℝ) ≤ C * (p:ℝ)^(ε * ((x₁ - x:ℕ):ℝ)) :=
          one_le_mul_of_one_le_of_one_le hC (Real.one_le_rpow hp1 (by positivity))
        calc padicDecouplingConst p r (x₁ - x) ^
              (((r * (r + 1):ℕ):ℝ) / ((k * (k + 1):ℕ):ℝ))
            ≤ (C * (p:ℝ)^(ε * ((x₁ - x:ℕ):ℝ))) ^
                (((r * (r + 1):ℕ):ℝ) / ((k * (k + 1):ℕ):ℝ)) :=
              Real.rpow_le_rpow (padicDecouplingConst_nonneg _ _ _) (hDr (x₁ - x)) (by positivity)
          _ ≤ (C * (p:ℝ)^(ε * ((x₁ - x:ℕ):ℝ)))^(1:ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hbase_ge1 hθ_le
          _ = C * (p:ℝ)^(ε * ((x₁ - x:ℕ):ℝ)) := Real.rpow_one _
      have h1: padicBilinearConst p k r N x b ≤
          C * (p:ℝ)^(ε * ((x₁ - x:ℕ):ℝ)) * padicBilinearConst p k r N x₁ b :=
        hstep.trans (mul_le_mul_of_nonneg_right hDpow (padicBilinearConst_nonneg _ _ _ _ _ _))
      have hmono: ∀ t u v: ℕ, u ≤ v →
          (fun y ↦ y + y / r)^[t] u ≤ (fun y ↦ y + y / r)^[t] v := by
        intro t
        induction t with
        | zero => intro _ _ huv; exact huv
        | succ t iht =>
          intro u v huv
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          exact Nat.add_le_add (iht u v huv) (Nat.div_le_div_right (iht u v huv))
      have hmin_eq: min a' ((fun y ↦ y + y / r)^[s] x₁) =
          min a' ((fun y ↦ y + y / r)^[s + 1] x) := by
        rw [Function.iterate_succ_apply]
        by_cases hcap: a' ≤ x + x / r
        · have hx₁_eq: x₁ = a' := min_eq_left hcap
          have hge1: a' ≤ (fun y ↦ y + y / r)^[s] x₁ := by
            rw [hx₁_eq]; exact le_trans (Nat.le_add_right _ _) (liftStep_iterate_ge r hr1 s a')
          have hge2: a' ≤ (fun y ↦ y + y / r)^[s] (x + x / r) :=
            hge1.trans (hmono s _ _ (by rw [hx₁_eq]; exact hcap))
          rw [min_eq_left hge1, min_eq_left hge2]
        · have hx₁_eq: x₁ = x + x / r := min_eq_right (by omega)
          rw [hx₁_eq]
      have hih := ih x₁ (by omega) hx₁a'
      rw [hmin_eq] at hih
      set x₂: ℕ := min a' ((fun y ↦ y + y / r)^[s + 1] x)
      have hx₁x₂: x₁ ≤ x₂ := by
        rw [← hmin_eq]
        exact le_min hx₁a' (le_trans (Nat.le_add_right _ _) (liftStep_iterate_ge r hr1 s x₁))
      have hsub: (x₁ - x) + (x₂ - x₁) = x₂ - x := by omega
      have hmul := h1.trans (mul_le_mul_of_nonneg_left hih
        (mul_nonneg (by linarith) (Real.rpow_nonneg hp0.le _)))
      refine hmul.trans_eq ?_
      have hpow_add: (p:ℝ)^(ε * ((x₁ - x:ℕ):ℝ)) *
          (p:ℝ)^(ε * ((x₂ - x₁:ℕ):ℝ)) =
          (p:ℝ)^(ε * ((x₂ - x:ℕ):ℝ)) := by
        rw [← Real.rpow_add hp0,← mul_add,← Nat.cast_add, hsub]
      calc C * (p:ℝ)^(ε * ((x₁ - x:ℕ):ℝ)) *
            (C^s * (p:ℝ)^(ε * ((x₂ - x₁:ℕ):ℝ)) *
              padicBilinearConst p k r N x₂ b)
          = (C * C^s) * ((p:ℝ)^(ε * ((x₁ - x:ℕ):ℝ)) *
              (p:ℝ)^(ε * ((x₂ - x₁:ℕ):ℝ))) *
              padicBilinearConst p k r N x₂ b := by ring
        _ = C^(s + 1) * (p:ℝ)^(ε * ((x₂ - x:ℕ):ℝ)) *
              padicBilinearConst p k r N x₂ b := by rw [pow_succ', hpow_add]
  have hres := hsteps (2 * r * d) a (by omega) haa'
  have hreached: min a' ((fun y ↦ y + y / r)^[2 * r * d] a) = a' :=
    min_eq_left (hratio.trans (liftStep_pow_two r hr1 d a ha_r))
  rwa [hreached] at hres

end MeasureTheory

namespace MeasureTheory

set_option maxHeartbeats 3200000 in
private lemma integral_one_div_sq {a b: ℝ} (ha: 0 < a) (hab: a ≤ b) :
    ∫ u in a..b, (1:ℝ) / u^2 = 1 / a - 1 / b := by
  have hne: ∀ u ∈ Set.uIcc a b, u ≠ 0 := by
    intro u hu; rw [Set.uIcc_of_le hab] at hu; exact (lt_of_lt_of_le ha hu.1).ne'
  have hderiv: ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun x: ℝ ↦ (-1:ℝ) * x⁻¹) ((1:ℝ) / u^2) u := by
    intro u hu
    have h := (hasDerivAt_inv (hne u hu)).const_mul (-1:ℝ)
    rwa [mul_neg, neg_mul, one_mul, neg_neg,← one_div] at h
  have hint: IntervalIntegrable (fun u: ℝ ↦ (1:ℝ) / u^2) volume a b :=
    ContinuousOn.intervalIntegrable
      (continuousOn_const.div (continuousOn_id.pow 2) fun u hu ↦ pow_ne_zero 2 (hne u hu))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [one_div]; ring

set_option maxHeartbeats 3200000 in
private lemma integral_comp_mul_div_sq (g: ℝ → ℝ) {c a b: ℝ} (hc: 0 < c) :
    ∫ u in a..b, g (c * u) / u^2 = c * ∫ v in (c * a)..(c * b), g v / v^2 := by
  have hrew: (fun u: ℝ ↦ g (c * u) / u^2) =
      fun u: ℝ ↦ c^2 * (g (c * u) / (c * u)^2) := by
    ext u; by_cases hu: u = 0
    · subst hu; simp
    · field_simp [hc.ne']
  rw [hrew, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (f := fun v ↦ g v / v^2) hc.ne', smul_eq_mul]
  field_simp [hc.ne']

set_option maxHeartbeats 3200000 in
private lemma intervalIntegrable_floor_pair_div_sq (F: ℕ × ℕ → ℝ) (c₁ c₂:ℝ)
    (hc₁: 0 ≤ c₁) (hc₂: 0 ≤ c₂) {a b: ℝ} (ha: 0 < a) (hab: a ≤ b) :
    IntervalIntegrable
      (fun u: ℝ ↦ F (⌊c₁ * u⌋₊, ⌊c₂ * u⌋₊) / u^2) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hmeas: Measurable (fun u: ℝ ↦ F (⌊c₁ * u⌋₊, ⌊c₂ * u⌋₊) / u^2) :=
    ((measurable_of_countable F).comp
      ((Nat.measurable_floor.comp (measurable_const.mul measurable_id)).prodMk
        (Nat.measurable_floor.comp (measurable_const.mul measurable_id)))).div
      (measurable_id.pow_const 2)
  let S: Finset (ℕ × ℕ) :=
    Finset.range (⌊c₁ * b⌋₊ + 1) ×ˢ Finset.range (⌊c₂ * b⌋₊ + 1)
  let M: ℝ := ∑ p ∈ S, |F p|
  have hdom: IntegrableOn (fun _: ℝ ↦ M / a^2) (Set.Ioc a b) volume :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  refine Filter.Eventually.of_forall fun u hu ↦ ?_
  have hmem: (⌊c₁ * u⌋₊, ⌊c₂ * u⌋₊) ∈ S := Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.floor_mono (mul_le_mul_of_nonneg_left hu.2 hc₁))),
     Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.floor_mono (mul_le_mul_of_nonneg_left hu.2 hc₂)))⟩
  have hF_le: |F (⌊c₁ * u⌋₊, ⌊c₂ * u⌋₊)| ≤ M :=
    Finset.single_le_sum (f := fun p: ℕ × ℕ ↦ |F p|) (fun _ _ ↦ abs_nonneg _) hmem
  have ha2: 0 < a^2 := pow_pos ha 2
  have hu2: a^2 ≤ u^2 := by nlinarith only [ha, hu.1]
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_lt_of_le ha2 hu2)]
  calc |F (⌊c₁ * u⌋₊, ⌊c₂ * u⌋₊)| / u^2
      ≤ M / u^2 := div_le_div_of_nonneg_right hF_le (lt_of_lt_of_le ha2 hu2).le
    _ ≤ M / a^2 :=
        div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) ha2 hu2

set_option maxHeartbeats 3200000 in
private lemma sum_inv_mul_succ (k:ℕ) (hk2: 2 ≤ k) :
    ∑ m ∈ Finset.Icc 1 (k - 1), (1:ℝ) / ((m:ℝ) * ((m:ℝ) + 1)) =
      ((k - 1:ℕ):ℝ) / (k:ℝ) := by
  have hterm: ∀ m ∈ Finset.Icc 1 (k - 1),
      (1:ℝ) / ((m:ℝ) * ((m:ℝ) + 1)) = 1 / (m:ℝ) - 1 / ((m:ℝ) + 1) := by
    intro m hm
    have hm1: 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm0: (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm10: (m:ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring
  rw [Finset.sum_congr rfl hterm]
  have htele: ∀ n: ℕ, 1 ≤ n →
      ∑ m ∈ Finset.Icc 1 n, ((1:ℝ) / (m:ℝ) - 1 / ((m:ℝ) + 1)) =
        1 - 1 / ((n:ℝ) + 1) := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases h0: n = 0
      · subst h0; simp
      · have hn1: 1 ≤ n := by omega
        have hIcc: Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih hn1]
        push_cast; ring
  rw [htele (k - 1) (by omega)]
  have hkcast: ((k - 1:ℕ):ℝ) + 1 = (k:ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (by omega: 1 ≤ k)
  have hk0: (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hkcast]
  field_simp
  linarith

set_option maxHeartbeats 3200000 in
private lemma weighted_recurrence_sum_eq (k:ℕ) (hk2: 2 ≤ k) (ψ: ℕ → ℝ) :
    (1:ℝ) / (k:ℝ) * (((k:ℝ) / ((k - 1:ℕ):ℝ)) * ψ (k - 1)) +
      ∑ r ∈ Finset.Icc 2 (k - 1), (1:ℝ) / (r:ℝ) *
        ((((k - r:ℕ):ℝ) / ((k - r + 1:ℕ):ℝ)) *
            (((r:ℝ) / ((r - 1:ℕ):ℝ)) * ψ (r - 1)) +
         ((1:ℝ) / ((k - r + 1:ℕ):ℝ)) *
            ((((k - r + 1:ℕ):ℝ) / ((k - r:ℕ):ℝ)) * ψ (k - r))) =
    ∑ m ∈ Finset.Icc 1 (k - 1), (1:ℝ) / (m:ℝ) * ψ m := by
  have hk0: (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk10: ((k - 1:ℕ):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfirst: (1:ℝ) / (k:ℝ) * (((k:ℝ) / ((k - 1:ℕ):ℝ)) * ψ (k - 1)) =
      (1:ℝ) / ((k - 1:ℕ):ℝ) * ψ (k - 1) := by
    field_simp
  have hsplit: ∑ r ∈ Finset.Icc 2 (k - 1), (1:ℝ) / (r:ℝ) *
        ((((k - r:ℕ):ℝ) / ((k - r + 1:ℕ):ℝ)) *
            (((r:ℝ) / ((r - 1:ℕ):ℝ)) * ψ (r - 1)) +
         ((1:ℝ) / ((k - r + 1:ℕ):ℝ)) *
            ((((k - r + 1:ℕ):ℝ) / ((k - r:ℕ):ℝ)) * ψ (k - r))) =
      (∑ r ∈ Finset.Icc 2 (k - 1),
        (((k - r:ℕ):ℝ) /
          (((r - 1:ℕ):ℝ) * ((k - r + 1:ℕ):ℝ))) * ψ (r - 1)) +
      (∑ r ∈ Finset.Icc 2 (k - 1),
        ((1:ℝ) / ((r:ℝ) * ((k - r:ℕ):ℝ))) * ψ (k - r)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr2: 2 ≤ r := (Finset.mem_Icc.mp hr).1
    have hrk: r ≤ k - 1 := (Finset.mem_Icc.mp hr).2
    have hr0: (r:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hr10: ((r - 1:ℕ):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hkr0: ((k - r:ℕ):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hkr10: ((k - r + 1:ℕ):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have hS1: ∑ r ∈ Finset.Icc 2 (k - 1),
        (((k - r:ℕ):ℝ) /
          (((r - 1:ℕ):ℝ) * ((k - r + 1:ℕ):ℝ))) * ψ (r - 1) =
      ∑ m ∈ Finset.Icc 1 (k - 2),
        (((k - m - 1:ℕ):ℝ) / ((m:ℝ) * ((k - m:ℕ):ℝ))) * ψ m := by
    refine Finset.sum_nbij (fun r ↦ r - 1) ?_ ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
    · intro r₁ hr₁ r₂ hr₂ h
      simp only [Finset.mem_coe, Finset.mem_Icc] at hr₁ hr₂
      dsimp only at h; omega
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_Icc] at hm
      exact ⟨m + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega,by omega⟩),
        by dsimp only; omega⟩
    · intro r hr
      have hr2: 2 ≤ r := (Finset.mem_Icc.mp hr).1
      have hrk: r ≤ k - 1 := (Finset.mem_Icc.mp hr).2
      rw [show k - (r - 1) - 1 = k - r by omega, show k - (r - 1) = k - r + 1 by omega]
  have hS2: ∑ r ∈ Finset.Icc 2 (k - 1),
        ((1:ℝ) / ((r:ℝ) * ((k - r:ℕ):ℝ))) * ψ (k - r) =
      ∑ m ∈ Finset.Icc 1 (k - 2),
        ((1:ℝ) / (((k - m:ℕ):ℝ) * (m:ℝ))) * ψ m := by
    refine Finset.sum_nbij (fun r ↦ k - r) ?_ ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
    · intro r₁ hr₁ r₂ hr₂ h
      simp only [Finset.mem_coe, Finset.mem_Icc] at hr₁ hr₂
      dsimp only at h; omega
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_Icc] at hm
      exact ⟨k - m, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega,by omega⟩),
        by dsimp only; omega⟩
    · intro r hr
      have hr2: 2 ≤ r := (Finset.mem_Icc.mp hr).1
      have hrk: r ≤ k - 1 := (Finset.mem_Icc.mp hr).2
      rw [show k - (k - r) = r by omega]
  have hS12 :
      (∑ m ∈ Finset.Icc 1 (k - 2),
          (((k - m - 1:ℕ):ℝ) / ((m:ℝ) * ((k - m:ℕ):ℝ))) * ψ m) +
      (∑ m ∈ Finset.Icc 1 (k - 2),
          ((1:ℝ) / (((k - m:ℕ):ℝ) * (m:ℝ))) * ψ m) =
      ∑ m ∈ Finset.Icc 1 (k - 2), (1:ℝ) / (m:ℝ) * ψ m := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm1: 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmk: m ≤ k - 2 := (Finset.mem_Icc.mp hm).2
    have hm0: (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hkm0: ((k - m:ℕ):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub: ((k - m - 1:ℕ):ℝ) + 1 = ((k - m:ℕ):ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (show 1 ≤ k - m by omega)
    calc (((k - m - 1:ℕ):ℝ) / ((m:ℝ) * ((k - m:ℕ):ℝ))) * ψ m +
          ((1:ℝ) / (((k - m:ℕ):ℝ) * (m:ℝ))) * ψ m
        = ((((k - m - 1:ℕ):ℝ) + 1) / ((m:ℝ) * ((k - m:ℕ):ℝ))) * ψ m := by
          rw [mul_comm ((k - m:ℕ):ℝ) (m:ℝ)]; ring
      _ = (((k - m:ℕ):ℝ) / ((m:ℝ) * ((k - m:ℕ):ℝ))) * ψ m := by rw [hsub]
      _ = (1:ℝ) / (m:ℝ) * ψ m := by field_simp
  rw [hfirst, hsplit, hS1, hS2, hS12]
  have hIcc: Finset.Icc 1 (k - 1) = insert (k - 1) (Finset.Icc 1 (k - 2)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]

set_option maxHeartbeats 3200000 in
private lemma phi_lift_and_subdivide (p k m N a_cur a_tgt b:ℕ) [NeZero p]
    (hp: p.Prime) (hkp: k < p) (hm1: 1 ≤ m) (hmk: m < k)
    (hm_acur: m ≤ a_cur) (hacur_tgt: a_cur ≤ a_tgt) (hatgt_N: a_tgt ≤ N)
    (hb1: 1 ≤ b) (hb_N: b ≤ N)
    (hcur_cond: m * a_cur ≤ (k - m + 1) * b)
    (htgt_cond: m * a_tgt ≤ (k - m + 1) * b + k)
    (hratio: a_tgt ≤ 8 * a_cur)
    {C_low δ u: ℝ} (hC_low: 1 ≤ C_low) (hδ: 0 ≤ δ)
    (hatgt_u: (a_tgt:ℝ) ≤ 4 * (k:ℝ) * u)
    (hDm: ∀ M: ℕ, padicDecouplingConst p m M ≤ C_low * (p:ℝ)^(δ * (M:ℝ))) :
    Real.log (padicBilinearConst p k m N a_cur b) / Real.log (p:ℝ) ≤
      6 * (k:ℝ) * (Real.log C_low / Real.log (p:ℝ)) + ((k:ℝ) + 1) +
        4 * (k:ℝ) * δ * u +
        Real.log (padicBilinearConst p k m N a_tgt b) / Real.log (p:ℝ) := by
  have hp1: (1:ℝ) < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hlogp: 0 < Real.log (p:ℝ) := Real.log_pos hp1
  set a_lift: ℕ := min a_tgt ((k - m + 1) * b / m)
  have ha_cur_lift: a_cur ≤ a_lift :=
    le_min hacur_tgt ((Nat.le_div_iff_mul_le hm1).mpr (by rwa [mul_comm]))
  have ha_lift_tgt: a_lift ≤ a_tgt := min_le_left _ _
  have ha_lift_cond: m * a_lift ≤ (k - m + 1) * b :=
    (Nat.mul_le_mul_left m (min_le_right _ _)).trans (Nat.mul_div_le _ _)
  have ha_lift_ratio: a_lift ≤ 2^3 * a_cur := by
    have: 2^3 = 8 := by norm_num
    rw [this]; exact ha_lift_tgt.trans hratio
  have hgap: a_tgt - a_lift ≤ k + 1 := by
    by_cases hmin: a_tgt ≤ (k - m + 1) * b / m
    · rw [show a_lift = a_tgt from min_eq_left hmin, Nat.sub_self]; omega
    · push Not at hmin
      rw [show a_lift = (k - m + 1) * b / m from min_eq_right hmin.le]
      have hdiv := Nat.div_add_mod ((k - m + 1) * b) m
      have hmod := Nat.mod_lt ((k - m + 1) * b) hm1
      have hlt: m * a_tgt < m * ((k - m + 1) * b / m + k + 2) := by
        nlinarith only [htgt_cond, hdiv, hmod, hm1]
      have hle: a_tgt < (k - m + 1) * b / m + k + 2 := (Nat.mul_lt_mul_left hm1).mp hlt
      omega
  have hstep1 := padicBilinearConst_iterated_lift p k m N a_cur a_lift b 3 hp hkp hm1 hmk
    hm_acur ha_cur_lift (ha_lift_tgt.trans hatgt_N) hb_N ha_lift_cond ha_lift_ratio
    hC_low hδ hDm
  have hstep2 := padicBilinearConst_subdivide p k m N a_lift b a_tgt b hm1 hmk
    (by omega) hb1 ha_lift_tgt hatgt_N le_rfl hb_N
  have hB_tgt_pos: 0 < padicBilinearConst p k m N a_tgt b :=
    lt_of_lt_of_le zero_lt_one (one_le_padicBilinearConst p k m N a_tgt b hp.two_le hm1 hmk
      (by omega) hb1 hatgt_N hb_N)
  have hB_cur_pos: 0 < padicBilinearConst p k m N a_cur b :=
    lt_of_lt_of_le zero_lt_one (one_le_padicBilinearConst p k m N a_cur b hp.two_le hm1 hmk
      (by omega) hb1 (hacur_tgt.trans hatgt_N) hb_N)
  have hcomb: padicBilinearConst p k m N a_cur b ≤
      C_low^(2 * m * 3) * (p:ℝ)^(δ * ((a_lift - a_cur:ℕ):ℝ)) *
        ((p:ℝ)^(a_tgt - a_lift) * padicBilinearConst p k m N a_tgt b) := by
    rw [Nat.sub_self, add_zero] at hstep2
    exact hstep1.trans (mul_le_mul_of_nonneg_left hstep2
      (mul_nonneg (pow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)))
  have hlog := Real.log_le_log hB_cur_pos hcomb
  rw [Real.log_mul
        (mul_ne_zero (pow_ne_zero _ (by linarith)) (Real.rpow_pos_of_pos (by linarith) _).ne')
        (mul_ne_zero (pow_ne_zero _ (by linarith)) hB_tgt_pos.ne'),
    Real.log_mul (pow_ne_zero _ (by linarith)) (Real.rpow_pos_of_pos (by linarith) _).ne',
    Real.log_mul (pow_ne_zero _ (by linarith)) hB_tgt_pos.ne',
    Real.log_pow, Real.log_pow, Real.log_rpow (by linarith)] at hlog
  have hdiv := div_le_div_of_nonneg_right hlog hlogp.le
  have hsimp :
      (((2 * m * 3:ℕ):ℝ) * Real.log C_low +
          δ * ((a_lift - a_cur:ℕ):ℝ) * Real.log (p:ℝ) +
          (((a_tgt - a_lift:ℕ):ℝ) * Real.log (p:ℝ) +
            Real.log (padicBilinearConst p k m N a_tgt b))) / Real.log (p:ℝ) =
      ((2 * m * 3:ℕ):ℝ) * (Real.log C_low / Real.log (p:ℝ)) +
        δ * ((a_lift - a_cur:ℕ):ℝ) + ((a_tgt - a_lift:ℕ):ℝ) +
        Real.log (padicBilinearConst p k m N a_tgt b) / Real.log (p:ℝ) := by
    have hlp: Real.log (p:ℝ) ≠ 0 := hlogp.ne'
    field_simp
    ring
  rw [hsimp] at hdiv
  have h1: ((2 * m * 3:ℕ):ℝ) * (Real.log C_low / Real.log (p:ℝ)) ≤
      6 * (k:ℝ) * (Real.log C_low / Real.log (p:ℝ)) := by
    refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (Real.log_nonneg hC_low) hlogp.le)
    have: 2 * m * 3 ≤ 6 * k := by omega
    exact_mod_cast this
  have h2: δ * ((a_lift - a_cur:ℕ):ℝ) ≤ 4 * (k:ℝ) * δ * u := by
    have hsub: ((a_lift - a_cur:ℕ):ℝ) ≤ (a_tgt:ℝ) := by
      exact_mod_cast (Nat.sub_le a_lift a_cur).trans ha_lift_tgt
    calc δ * ((a_lift - a_cur:ℕ):ℝ)
        ≤ δ * (a_tgt:ℝ) := mul_le_mul_of_nonneg_left hsub hδ
      _ ≤ δ * (4 * (k:ℝ) * u) := mul_le_mul_of_nonneg_left hatgt_u hδ
      _ = 4 * (k:ℝ) * δ * u := by ring
  have h3: ((a_tgt - a_lift:ℕ):ℝ) ≤ (k:ℝ) + 1 := by exact_mod_cast hgap
  linarith only [hdiv, h1, h2, h3]

set_option maxHeartbeats 3200000 in
private lemma contraction_scales_range (k m N:ℕ)
    (hm1: 1 ≤ m) (hmk: m < k) {u: ℝ} (huA: 4 * (k:ℝ) ≤ u)
    (huB: (k:ℝ) * u ≤ (N:ℝ)) :
    k ≤ ⌊((k - m + 1:ℕ):ℝ) * u⌋₊ ∧
      ⌊((k - m + 1:ℕ):ℝ) * u⌋₊ ≤ N ∧
      k ≤ ⌊(m:ℝ) * u⌋₊ ∧ ⌊(m:ℝ) * u⌋₊ ≤ N := by
  have hkm1_ge1: (1:ℝ) ≤ ((k - m + 1:ℕ):ℝ) := by
    exact_mod_cast (show 1 ≤ k - m + 1 by omega)
  have hkm1_le: ((k - m + 1:ℕ):ℝ) ≤ (k:ℝ) := by
    exact_mod_cast (show k - m + 1 ≤ k by omega)
  have hm_ge1: (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm1
  have hm_le: (m:ℝ) ≤ (k:ℝ) := by exact_mod_cast hmk.le
  have hk0: (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
  have hu0: 0 ≤ u := by linarith only [huA, hk0]
  refine ⟨Nat.le_floor (by nlinarith only [hkm1_ge1, huA, hk0]),
    Nat.floor_le_of_le (le_trans (mul_le_mul_of_nonneg_right hkm1_le hu0) huB),
    Nat.le_floor (by nlinarith only [hm_ge1, huA, hk0]),
    Nat.floor_le_of_le (le_trans (mul_le_mul_of_nonneg_right hm_le hu0) huB)⟩

set_option maxHeartbeats 3200000 in
private lemma contraction_rec_one (p k N:ℕ) [NeZero p]
    (hp: p.Prime) (hk2: 2 ≤ k) (hkp: k < p)
    {C_low δ lam u: ℝ} (hC_low: 1 ≤ C_low) (hδ: 0 ≤ δ)
    (huA: 4 * (k:ℝ) ≤ u) (huB: 2 * (k:ℝ) * u ≤ (N:ℝ))
    (hD_low: ∀ M: ℕ,
      padicDecouplingConst p (k - 1) M ≤ C_low * (p:ℝ)^(δ * (M:ℝ))) :
    Real.log (padicBilinearConst p k 1 N
        ⌊((k - 1 + 1:ℕ):ℝ) * u⌋₊ ⌊((1:ℕ):ℝ) * u⌋₊) /
        Real.log (p:ℝ) - lam * (N:ℝ) ≤
      (((k - 1:ℕ):ℝ) / (k:ℝ)) *
          (Real.log (padicDecouplingConst p k (N - ⌊u⌋₊)) / Real.log (p:ℝ) -
            lam * (N:ℝ)) +
      ((1:ℝ) / (k:ℝ)) *
          (Real.log (padicBilinearConst p k (k - 1) N
              ⌊((k - (k - 1) + 1:ℕ):ℝ) *
                ((((k - 1 + 1:ℕ):ℝ) / ((k - 1:ℕ):ℝ)) * u)⌋₊
              ⌊((k - 1:ℕ):ℝ) *
                ((((k - 1 + 1:ℕ):ℝ) / ((k - 1:ℕ):ℝ)) * u)⌋₊) /
            Real.log (p:ℝ) - lam * (N:ℝ)) +
      (6 * (k:ℝ) * (Real.log C_low / Real.log (p:ℝ)) + ((k:ℝ) + 2) +
        4 * (k:ℝ) * δ * u) := by
  have hk: 1 ≤ k := by omega
  have hkm1_pos: (0:ℝ) < ((k - 1:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos: (0:ℝ) < (k:ℝ) := Nat.cast_pos.mpr (by omega)
  have hp1: (1:ℝ) < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hlogp: 0 < Real.log (p:ℝ) := Real.log_pos hp1
  have hu_pos: 0 < u := by linarith only [huA, hk_pos]
  have hksub: ((k - 1 + 1:ℕ):ℝ) = (k:ℝ) := by exact_mod_cast Nat.sub_add_cancel hk
  have hku: ((k - 1 + 1:ℕ):ℝ) * u = (k:ℝ) * u := by rw [hksub]
  set a := ⌊(k:ℝ) * u⌋₊
  set b := ⌊u⌋₊
  have ha_eq: ⌊((k - 1 + 1:ℕ):ℝ) * u⌋₊ = a := by rw [hku]
  have hb_eq: ⌊((1:ℕ):ℝ) * u⌋₊ = b := by simp [b]
  have ⟨ha_lo, ha_hi, hb_lo, hb_hi⟩ :=
    contraction_scales_range k 1 N le_rfl (by omega) huA
      (by nlinarith only [huB, hk_pos, hu_pos])
  rw [ha_eq] at ha_lo ha_hi
  rw [hb_eq] at hb_lo hb_hi
  set v: ℝ := (((k - 1 + 1:ℕ):ℝ) / ((k - 1:ℕ):ℝ)) * u
  have hk_div_le2: (k:ℝ) / ((k - 1:ℕ):ℝ) ≤ 2 := by
    rw [div_le_iff₀ hkm1_pos]
    exact_mod_cast (show k ≤ 2 * (k - 1) by omega)
  have hk_div_ge1: (1:ℝ) ≤ (k:ℝ) / ((k - 1:ℕ):ℝ) :=
    (one_le_div hkm1_pos).mpr (by exact_mod_cast Nat.sub_le k 1)
  have hv_le2u: v ≤ 2 * u := by
    dsimp only [v]; rw [hksub]
    exact mul_le_mul_of_nonneg_right hk_div_le2 hu_pos.le
  have hv_geu: u ≤ v := by
    dsimp only [v]; rw [hksub]
    exact le_mul_of_one_le_left hu_pos.le hk_div_ge1
  have ⟨hatgt_lo, hatgt_hi, _, _⟩ :=
    contraction_scales_range k (k - 1) N (by omega) (by omega) (huA.trans hv_geu)
      (by nlinarith only [hv_le2u, huB, hk_pos])
  set a_tgt := ⌊((k - (k - 1) + 1:ℕ):ℝ) * v⌋₊
  have hbtgt_eq: ⌊((k - 1:ℕ):ℝ) * v⌋₊ = a := by
    have h1: ((k - 1:ℕ):ℝ) * v = (k:ℝ) * u := by
      dsimp only [v]; rw [hksub]
      have hk10: ((k - 1:ℕ):ℝ) ≠ 0 := hkm1_pos.ne'
      field_simp
    rw [h1]
  have hhold := padicBilinearConst_one_holder p k N a b hk2 ha_hi hb_hi
  have hB1_pos: 0 < padicBilinearConst p k 1 N a b :=
    lt_of_lt_of_le zero_lt_one (one_le_padicBilinearConst p k 1 N a b hp.two_le le_rfl
      (by omega) (by omega) (by omega) ha_hi hb_hi)
  have hD_pos: 0 < padicDecouplingConst p k (N - b) :=
    lt_of_lt_of_le zero_lt_one (one_le_padicDecouplingConst p k (N - b) hk)
  have hBk1_pos: 0 < padicBilinearConst p k (k - 1) N b a :=
    lt_of_lt_of_le zero_lt_one (one_le_padicBilinearConst p k (k - 1) N b a hp.two_le
      (by omega) (by omega) (by omega) (by omega) hb_hi ha_hi)
  have hlog1 := Real.log_le_log hB1_pos hhold
  rw [Real.log_mul (Real.rpow_pos_of_pos hD_pos _).ne' (Real.rpow_pos_of_pos hBk1_pos _).ne',
    Real.log_rpow hD_pos, Real.log_rpow hBk1_pos] at hlog1
  have hPhi1: Real.log (padicBilinearConst p k 1 N a b) / Real.log (p:ℝ) ≤
      (((k - 1:ℕ):ℝ) / (k:ℝ)) *
        (Real.log (padicDecouplingConst p k (N - b)) / Real.log (p:ℝ)) +
      ((1:ℝ) / (k:ℝ)) *
        (Real.log (padicBilinearConst p k (k - 1) N b a) / Real.log (p:ℝ)) := by
    have hd := div_le_div_of_nonneg_right hlog1 hlogp.le
    have hsplit :
        ((((k - 1:ℕ):ℝ) / (k:ℝ)) * Real.log (padicDecouplingConst p k (N - b)) +
          ((1:ℝ) / (k:ℝ)) * Real.log (padicBilinearConst p k (k - 1) N b a)) /
            Real.log (p:ℝ) =
        (((k - 1:ℕ):ℝ) / (k:ℝ)) *
            (Real.log (padicDecouplingConst p k (N - b)) / Real.log (p:ℝ)) +
          ((1:ℝ) / (k:ℝ)) *
            (Real.log (padicBilinearConst p k (k - 1) N b a) / Real.log (p:ℝ)) := by ring
    linarith only [hd, hsplit]
  have h2_eq: k - (k - 1) + 1 = 2 := by omega
  have hv_eq: ((k - (k - 1) + 1:ℕ):ℝ) * v =
      (2:ℝ) * ((k:ℝ) / ((k - 1:ℕ):ℝ)) * u := by
    rw [h2_eq]; dsimp only [v]; rw [hksub]; push_cast; ring
  have ha_tgt_le_real: (a_tgt:ℝ) ≤ (2:ℝ) * ((k:ℝ) / ((k - 1:ℕ):ℝ)) * u := by
    rw [← hv_eq]; exact Nat.floor_le (by positivity)
  have hb_le_atgt: b ≤ a_tgt := by
    refine Nat.floor_mono ?_
    rw [hv_eq]
    nlinarith only [hk_div_ge1, hu_pos]
  have hcur_cond: (k - 1) * b ≤ (k - (k - 1) + 1) * a := by
    rw [h2_eq]
    have hbr: (b:ℝ) ≤ u := Nat.floor_le hu_pos.le
    have har: (k:ℝ) * u - 1 < (a:ℝ) := by
      linarith only [Nat.lt_floor_add_one ((k:ℝ) * u)]
    have hreal: (((k - 1) * b:ℕ):ℝ) ≤ ((2 * a:ℕ):ℝ) := by
      push_cast
      rw [Nat.cast_sub hk, Nat.cast_one]
      nlinarith only [hbr, har, huA, hk_pos]
    exact_mod_cast hreal
  have htgt_cond: (k - 1) * a_tgt ≤ (k - (k - 1) + 1) * a + k := by
    rw [h2_eq]
    have har: (k:ℝ) * u - 1 < (a:ℝ) := by
      linarith only [Nat.lt_floor_add_one ((k:ℝ) * u)]
    have hmul: ((k - 1:ℕ):ℝ) * (a_tgt:ℝ) ≤ 2 * (k:ℝ) * u := by
      have h1 := mul_le_mul_of_nonneg_left ha_tgt_le_real hkm1_pos.le
      have hk10: ((k - 1:ℕ):ℝ) ≠ 0 := hkm1_pos.ne'
      calc ((k - 1:ℕ):ℝ) * (a_tgt:ℝ)
          ≤ ((k - 1:ℕ):ℝ) * ((2:ℝ) * ((k:ℝ) / ((k - 1:ℕ):ℝ)) * u) := h1
        _ = 2 * (k:ℝ) * u := by field_simp
    have hreal: (((k - 1) * a_tgt:ℕ):ℝ) ≤ ((2 * a + k:ℕ):ℝ) := by
      push_cast
      have hk2r: (2:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk2
      linarith only [har, hmul, hk2r]
    exact_mod_cast hreal
  have hratio: a_tgt ≤ 8 * b := by
    have hu_b: u < (b:ℝ) + 1 := Nat.lt_floor_add_one u
    have hb1r: (1:ℝ) ≤ (b:ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
    have hreal: (a_tgt:ℝ) ≤ ((8 * b:ℕ):ℝ) := by
      push_cast
      nlinarith only [ha_tgt_le_real, hk_div_le2, hu_b, hb1r, hu_pos]
    exact_mod_cast hreal
  have hatgt_u: (a_tgt:ℝ) ≤ 4 * (k:ℝ) * u := by
    have hk2r: (2:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk2
    nlinarith only [ha_tgt_le_real, hk_div_le2, hk2r, hu_pos]
  have hlift := phi_lift_and_subdivide p k (k - 1) N b a_tgt a hp hkp (by omega) (by omega)
    (by omega) hb_le_atgt hatgt_hi (by omega) ha_hi hcur_cond htgt_cond hratio
    hC_low hδ hatgt_u hD_low
  have hfrac_le1: (1:ℝ) / (k:ℝ) ≤ 1 := by
    rw [div_le_one hk_pos]; exact_mod_cast hk
  have hfrac_sum: ((k - 1:ℕ):ℝ) / (k:ℝ) + (1:ℝ) / (k:ℝ) = 1 := by
    rw [← add_div,
      show ((k - 1:ℕ):ℝ) + 1 = (k:ℝ) by exact_mod_cast Nat.sub_add_cancel hk,
      div_self hk_pos.ne']
  have hc_low0: 0 ≤ Real.log C_low / Real.log (p:ℝ) :=
    div_nonneg (Real.log_nonneg hC_low) hlogp.le
  have herr_le: ((1:ℝ) / (k:ℝ)) *
      (6 * (k:ℝ) * (Real.log C_low / Real.log (p:ℝ)) + ((k:ℝ) + 1) +
        4 * (k:ℝ) * δ * u) ≤
      6 * (k:ℝ) * (Real.log C_low / Real.log (p:ℝ)) + ((k:ℝ) + 2) +
        4 * (k:ℝ) * δ * u := by
    have hnonneg: 0 ≤ 6 * (k:ℝ) * (Real.log C_low / Real.log (p:ℝ)) + ((k:ℝ) + 1) +
        4 * (k:ℝ) * δ * u := by positivity
    calc ((1:ℝ) / (k:ℝ)) * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hfrac_le1 hnonneg
      _ ≤ _ := by linarith only [hnonneg]
  have h1 := mul_le_mul_of_nonneg_left hlift (by positivity: (0:ℝ) ≤ (1:ℝ) / (k:ℝ))
  rw [ha_eq, hb_eq, hbtgt_eq]
  have hsub_lam: (((k - 1:ℕ):ℝ) / (k:ℝ)) *
      (Real.log (padicDecouplingConst p k (N - b)) / Real.log (p:ℝ) - lam * (N:ℝ)) +
      ((1:ℝ) / (k:ℝ)) *
      (Real.log (padicBilinearConst p k (k - 1) N a_tgt a) / Real.log (p:ℝ) - lam * (N:ℝ)) =
      (((k - 1:ℕ):ℝ) / (k:ℝ)) *
        (Real.log (padicDecouplingConst p k (N - b)) / Real.log (p:ℝ)) +
      ((1:ℝ) / (k:ℝ)) *
        (Real.log (padicBilinearConst p k (k - 1) N a_tgt a) / Real.log (p:ℝ)) -
      lam * (N:ℝ) := by
    linear_combination -(lam * (N:ℝ)) * hfrac_sum
  linarith only [hPhi1, h1, herr_le, hsub_lam]

set_option maxHeartbeats 3200000 in
private lemma contraction_rec_ge2 (p k r N:ℕ) [NeZero p]
    (hp: p.Prime) (hk2: 2 ≤ k) (hkp: k < p) (hr2: 2 ≤ r) (hrk: r < k)
    {C_low δ lam u: ℝ} (hC_low: 1 ≤ C_low) (hδ: 0 ≤ δ)
    (huA: 4 * (k:ℝ) ≤ u) (huB: 2 * (k:ℝ) * u ≤ (N:ℝ))
    (hD_r1: ∀ M: ℕ,
      padicDecouplingConst p (r - 1) M ≤ C_low * (p:ℝ)^(δ * (M:ℝ)))
    (hD_kr: ∀ M: ℕ,
      padicDecouplingConst p (k - r) M ≤ C_low * (p:ℝ)^(δ * (M:ℝ))) :
    Real.log (padicBilinearConst p k r N
        ⌊((k - r + 1:ℕ):ℝ) * u⌋₊ ⌊(r:ℝ) * u⌋₊) /
        Real.log (p:ℝ) - lam * (N:ℝ) ≤
      (((k - r:ℕ):ℝ) / ((k - r + 1:ℕ):ℝ)) *
        (Real.log (padicBilinearConst p k (r - 1) N
            ⌊((k - (r - 1) + 1:ℕ):ℝ) *
              ((((r - 1 + 1:ℕ):ℝ) / ((r - 1:ℕ):ℝ)) * u)⌋₊
            ⌊((r - 1:ℕ):ℝ) *
              ((((r - 1 + 1:ℕ):ℝ) / ((r - 1:ℕ):ℝ)) * u)⌋₊) /
          Real.log (p:ℝ) - lam * (N:ℝ)) +
      ((1:ℝ) / ((k - r + 1:ℕ):ℝ)) *
        (Real.log (padicBilinearConst p k (k - r) N
            ⌊((k - (k - r) + 1:ℕ):ℝ) *
              ((((k - r + 1:ℕ):ℝ) / ((k - r:ℕ):ℝ)) * u)⌋₊
            ⌊((k - r:ℕ):ℝ) *
              ((((k - r + 1:ℕ):ℝ) / ((k - r:ℕ):ℝ)) * u)⌋₊) /
          Real.log (p:ℝ) - lam * (N:ℝ)) +
      (6 * (k:ℝ) * (Real.log C_low / Real.log (p:ℝ)) + ((k:ℝ) + 2) +
        4 * (k:ℝ) * δ * u) := by
  have hk_pos: (0:ℝ) < (k:ℝ) := Nat.cast_pos.mpr (by omega)
  have hr1_pos: (0:ℝ) < ((r - 1:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have hkr_pos: (0:ℝ) < ((k - r:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have hp1: (1:ℝ) < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hlogp: 0 < Real.log (p:ℝ) := Real.log_pos hp1
  have hu_pos: 0 < u := by linarith only [huA, hk_pos]
  set a := ⌊((k - r + 1:ℕ):ℝ) * u⌋₊
  set b := ⌊(r:ℝ) * u⌋₊
  have ⟨ha_lo, ha_hi, hb_lo, hb_hi⟩ :=
    contraction_scales_range k r N (by omega) hrk huA
      (by nlinarith only [huB, hk_pos, hu_pos])
  have hhold := padicBilinearConst_holder_step p k r N a b hr2 hrk ha_hi hb_hi
  have hBr_pos: 0 < padicBilinearConst p k r N a b :=
    lt_of_lt_of_le zero_lt_one (one_le_padicBilinearConst p k r N a b hp.two_le (by omega)
      hrk (by omega) (by omega) ha_hi hb_hi)
  have hBr1_pos: 0 < padicBilinearConst p k (r - 1) N a b :=
    lt_of_lt_of_le zero_lt_one (one_le_padicBilinearConst p k (r - 1) N a b hp.two_le
      (by omega) (by omega) (by omega) (by omega) ha_hi hb_hi)
  have hBkr_pos: 0 < padicBilinearConst p k (k - r) N b a :=
    lt_of_lt_of_le zero_lt_one (one_le_padicBilinearConst p k (k - r) N b a hp.two_le
      (by omega) (by omega) (by omega) (by omega) hb_hi ha_hi)
  have hlog := Real.log_le_log hBr_pos hhold
  rw [Real.log_mul (Real.rpow_pos_of_pos hBr1_pos _).ne' (Real.rpow_pos_of_pos hBkr_pos _).ne',
    Real.log_rpow hBr1_pos, Real.log_rpow hBkr_pos] at hlog
  have hPhir: Real.log (padicBilinearConst p k r N a b) / Real.log (p:ℝ) ≤
      (((k - r:ℕ):ℝ) / ((k - r + 1:ℕ):ℝ)) *
        (Real.log (padicBilinearConst p k (r - 1) N a b) / Real.log (p:ℝ)) +
      ((1:ℝ) / ((k - r + 1:ℕ):ℝ)) *
        (Real.log (padicBilinearConst p k (k - r) N b a) / Real.log (p:ℝ)) := by
    have hd := div_le_div_of_nonneg_right hlog hlogp.le
    have hsplit :
        ((((k - r:ℕ):ℝ) / ((k - r + 1:ℕ):ℝ)) *
            Real.log (padicBilinearConst p k (r - 1) N a b) +
          ((1:ℝ) / ((k - r + 1:ℕ):ℝ)) *
            Real.log (padicBilinearConst p k (k - r) N b a)) / Real.log (p:ℝ) =
        (((k - r:ℕ):ℝ) / ((k - r + 1:ℕ):ℝ)) *
            (Real.log (padicBilinearConst p k (r - 1) N a b) / Real.log (p:ℝ)) +
          ((1:ℝ) / ((k - r + 1:ℕ):ℝ)) *
            (Real.log (padicBilinearConst p k (k - r) N b a) / Real.log (p:ℝ)) := by ring
    linarith only [hd, hsplit]

  have hrsub: ((r - 1 + 1:ℕ):ℝ) = (r:ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (by omega: 1 ≤ r)
  have hr_div_ge1: (1:ℝ) ≤ (r:ℝ) / ((r - 1:ℕ):ℝ) :=
    (one_le_div hr1_pos).mpr (by exact_mod_cast Nat.sub_le r 1)
  have hr_div_le2: (r:ℝ) / ((r - 1:ℕ):ℝ) ≤ 2 := by
    rw [div_le_iff₀ hr1_pos]
    exact_mod_cast (show r ≤ 2 * (r - 1) by omega)
  set v₁: ℝ := (((r - 1 + 1:ℕ):ℝ) / ((r - 1:ℕ):ℝ)) * u
  have hv₁_geu: u ≤ v₁ := by
    dsimp only [v₁]; rw [hrsub]
    exact le_mul_of_one_le_left hu_pos.le hr_div_ge1
  have hv₁_le2u: v₁ ≤ 2 * u := by
    dsimp only [v₁]; rw [hrsub]
    exact mul_le_mul_of_nonneg_right hr_div_le2 hu_pos.le
  have ⟨ha1_lo, ha1_hi, _, _⟩ :=
    contraction_scales_range k (r - 1) N (by omega) (by omega) (huA.trans hv₁_geu)
      (by nlinarith only [hv₁_le2u, huB, hk_pos])
  set a₁ := ⌊((k - (r - 1) + 1:ℕ):ℝ) * v₁⌋₊
  have hb1_eq: ⌊((r - 1:ℕ):ℝ) * v₁⌋₊ = b := by
    have h1: ((r - 1:ℕ):ℝ) * v₁ = (r:ℝ) * u := by
      dsimp only [v₁]; rw [hrsub]
      have hr10: ((r - 1:ℕ):ℝ) ≠ 0 := hr1_pos.ne'
      field_simp
    rw [h1]
  have hkm_r1: k - (r - 1) + 1 = k - r + 2 := by omega
  have hv₁_scale: ((k - (r - 1) + 1:ℕ):ℝ) * v₁ =
      ((k - r + 2:ℕ):ℝ) * ((r:ℝ) / ((r - 1:ℕ):ℝ)) * u := by
    rw [hkm_r1]; dsimp only [v₁]; rw [hrsub]; ring
  have ha1_le_real: (a₁:ℝ) ≤
      ((k - r + 2:ℕ):ℝ) * ((r:ℝ) / ((r - 1:ℕ):ℝ)) * u := by
    rw [← hv₁_scale]; exact Nat.floor_le (by positivity)
  have ha_le_a1: a ≤ a₁ := by
    refine Nat.floor_mono ?_
    rw [hv₁_scale]
    have h2: ((k - r + 1:ℕ):ℝ) ≤ ((k - r + 2:ℕ):ℝ) := by
      exact_mod_cast (show k - r + 1 ≤ k - r + 2 by omega)
    have h12: ((k - r + 1:ℕ):ℝ) ≤
        ((k - r + 2:ℕ):ℝ) * ((r:ℝ) / ((r - 1:ℕ):ℝ)) :=
      h2.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hr_div_ge1)
    exact mul_le_mul_of_nonneg_right h12 hu_pos.le
  have hcur1: (r - 1) * a ≤ (k - (r - 1) + 1) * b := by
    rw [hkm_r1]
    have har: (a:ℝ) ≤ ((k - r + 1:ℕ):ℝ) * u := Nat.floor_le (by positivity)
    have hbr: (r:ℝ) * u - 1 < (b:ℝ) := by
      linarith only [Nat.lt_floor_add_one ((r:ℝ) * u)]
    have hdiff: ((k - r + 2:ℕ):ℝ) * (r:ℝ) -
        ((r - 1:ℕ):ℝ) * ((k - r + 1:ℕ):ℝ) = (k:ℝ) + 1 := by
      have hc1: ((k - r + 2:ℕ):ℝ) = (k:ℝ) - (r:ℝ) + 2 := by
        rw [Nat.cast_add, Nat.cast_sub hrk.le]; push_cast; ring
      have hc2: ((k - r + 1:ℕ):ℝ) = (k:ℝ) - (r:ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hrk.le]; push_cast; ring
      have hc3: ((r - 1:ℕ):ℝ) = (r:ℝ) - 1 := by
        rw [Nat.cast_sub (by omega: 1 ≤ r)]; push_cast; ring
      rw [hc1, hc2, hc3]; ring
    have hreal: (((r - 1) * a:ℕ):ℝ) ≤ (((k - r + 2) * b:ℕ):ℝ) := by
      rw [Nat.cast_mul, Nat.cast_mul]
      have hle1: ((r - 1:ℕ):ℝ) * (a:ℝ) ≤
          ((r - 1:ℕ):ℝ) * (((k - r + 1:ℕ):ℝ) * u) :=
        mul_le_mul_of_nonneg_left har hr1_pos.le
      have hle2: ((k - r + 2:ℕ):ℝ) * ((r:ℝ) * u - 1) ≤
          ((k - r + 2:ℕ):ℝ) * (b:ℝ) :=
        mul_le_mul_of_nonneg_left hbr.le (Nat.cast_nonneg _)
      have hkr2_le: ((k - r + 2:ℕ):ℝ) ≤ (k:ℝ) := by
        exact_mod_cast (show k - r + 2 ≤ k by omega)
      nlinarith only [hle1, hle2, hdiff, hkr2_le, huA, hk_pos]
    exact_mod_cast hreal
  have htgt1: (r - 1) * a₁ ≤ (k - (r - 1) + 1) * b + k := by
    rw [hkm_r1]
    have hbr: (r:ℝ) * u - 1 < (b:ℝ) := by
      linarith only [Nat.lt_floor_add_one ((r:ℝ) * u)]
    have hmul: ((r - 1:ℕ):ℝ) * (a₁:ℝ) ≤
        ((k - r + 2:ℕ):ℝ) * (r:ℝ) * u := by
      have h1 := mul_le_mul_of_nonneg_left ha1_le_real hr1_pos.le
      have hr10: ((r - 1:ℕ):ℝ) ≠ 0 := hr1_pos.ne'
      calc ((r - 1:ℕ):ℝ) * (a₁:ℝ)
          ≤ ((r - 1:ℕ):ℝ) *
              (((k - r + 2:ℕ):ℝ) * ((r:ℝ) / ((r - 1:ℕ):ℝ)) * u) := h1
        _ = ((k - r + 2:ℕ):ℝ) * (r:ℝ) * u := by field_simp
    have hkr2_le: ((k - r + 2:ℕ):ℝ) ≤ (k:ℝ) := by
      exact_mod_cast (show k - r + 2 ≤ k by omega)
    have hle2: ((k - r + 2:ℕ):ℝ) * ((r:ℝ) * u - 1) ≤
        ((k - r + 2:ℕ):ℝ) * (b:ℝ) :=
      mul_le_mul_of_nonneg_left hbr.le (Nat.cast_nonneg _)
    have hreal: (((r - 1) * a₁:ℕ):ℝ) ≤ (((k - r + 2) * b + k:ℕ):ℝ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
      linarith only [hmul, hle2, hkr2_le]
    exact_mod_cast hreal
  have hratio1: a₁ ≤ 8 * a := by
    have h2: ((k - r + 2:ℕ):ℝ) ≤ 2 * ((k - r + 1:ℕ):ℝ) := by
      exact_mod_cast (show k - r + 2 ≤ 2 * (k - r + 1) by omega)
    have hau: ((k - r + 1:ℕ):ℝ) * u < (a:ℝ) + 1 := Nat.lt_floor_add_one _
    have ha1r: (1:ℝ) ≤ (a:ℝ) := by exact_mod_cast (show 1 ≤ a by omega)
    have hreal: (a₁:ℝ) ≤ ((8 * a:ℕ):ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      have h21: ((k - r + 2:ℕ):ℝ) * ((r:ℝ) / ((r - 1:ℕ):ℝ)) ≤
          4 * ((k - r + 1:ℕ):ℝ) := by
        nlinarith only [h2, hr_div_le2, Nat.cast_nonneg (α := ℝ) (k - r + 2)]
      have h3 := mul_le_mul_of_nonneg_right h21 hu_pos.le
      linarith only [ha1_le_real, h3, hau, ha1r]
    exact_mod_cast hreal
  have ha1_u: (a₁:ℝ) ≤ 4 * (k:ℝ) * u := by
    have h2: ((k - r + 2:ℕ):ℝ) ≤ (k:ℝ) := by
      exact_mod_cast (show k - r + 2 ≤ k by omega)
    have h21: ((k - r + 2:ℕ):ℝ) * ((r:ℝ) / ((r - 1:ℕ):ℝ)) ≤
        4 * (k:ℝ) := by
      nlinarith only [h2, hr_div_le2, hk_pos, Nat.cast_nonneg (α := ℝ) (k - r + 2)]
    exact ha1_le_real.trans (mul_le_mul_of_nonneg_right h21 hu_pos.le)
  have hlift1 := phi_lift_and_subdivide p k (r - 1) N a a₁ b hp hkp (by omega) (by omega)
    (by omega) ha_le_a1 ha1_hi (by omega) hb_hi hcur1 htgt1 hratio1
    hC_low hδ ha1_u hD_r1

  have hkr_div_ge1: (1:ℝ) ≤ ((k - r + 1:ℕ):ℝ) / ((k - r:ℕ):ℝ) :=
    (one_le_div hkr_pos).mpr (by exact_mod_cast Nat.le_succ (k - r))
  have hkr_div_le2: ((k - r + 1:ℕ):ℝ) / ((k - r:ℕ):ℝ) ≤ 2 := by
    rw [div_le_iff₀ hkr_pos]
    exact_mod_cast (show k - r + 1 ≤ 2 * (k - r) by omega)
  set v₂: ℝ := (((k - r + 1:ℕ):ℝ) / ((k - r:ℕ):ℝ)) * u
  have hv₂_geu: u ≤ v₂ := by
    dsimp only [v₂]
    exact le_mul_of_one_le_left hu_pos.le hkr_div_ge1
  have hv₂_le2u: v₂ ≤ 2 * u := by
    dsimp only [v₂]
    exact mul_le_mul_of_nonneg_right hkr_div_le2 hu_pos.le
  have ⟨ha2_lo, ha2_hi, _, _⟩ :=
    contraction_scales_range k (k - r) N (by omega) (by omega) (huA.trans hv₂_geu)
      (by nlinarith only [hv₂_le2u, huB, hk_pos])
  set a₂ := ⌊((k - (k - r) + 1:ℕ):ℝ) * v₂⌋₊
  have hb2_eq: ⌊((k - r:ℕ):ℝ) * v₂⌋₊ = a := by
    have h1: ((k - r:ℕ):ℝ) * v₂ = ((k - r + 1:ℕ):ℝ) * u := by
      dsimp only [v₂]
      have hkr0: ((k - r:ℕ):ℝ) ≠ 0 := hkr_pos.ne'
      field_simp
    rw [h1]
  have hkm_kr: k - (k - r) + 1 = r + 1 := by omega
  have hv₂_scale: ((k - (k - r) + 1:ℕ):ℝ) * v₂ =
      ((r + 1:ℕ):ℝ) * (((k - r + 1:ℕ):ℝ) / ((k - r:ℕ):ℝ)) * u := by
    rw [hkm_kr]; dsimp only [v₂]; ring
  have ha2_le_real: (a₂:ℝ) ≤
      ((r + 1:ℕ):ℝ) * (((k - r + 1:ℕ):ℝ) / ((k - r:ℕ):ℝ)) * u := by
    rw [← hv₂_scale]; exact Nat.floor_le (by positivity)
  have hb_le_a2: b ≤ a₂ := by
    refine Nat.floor_mono ?_
    rw [hv₂_scale]
    have h2: (r:ℝ) ≤ ((r + 1:ℕ):ℝ) := by exact_mod_cast Nat.le_succ r
    have h12: (r:ℝ) ≤
        ((r + 1:ℕ):ℝ) * (((k - r + 1:ℕ):ℝ) / ((k - r:ℕ):ℝ)) :=
      h2.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hkr_div_ge1)
    exact mul_le_mul_of_nonneg_right h12 hu_pos.le
  have hcur2: (k - r) * b ≤ (k - (k - r) + 1) * a := by
    rw [hkm_kr]
    have hbr: (b:ℝ) ≤ (r:ℝ) * u := Nat.floor_le (by positivity)
    have har: ((k - r + 1:ℕ):ℝ) * u - 1 < (a:ℝ) := by
      linarith only [Nat.lt_floor_add_one (((k - r + 1:ℕ):ℝ) * u)]
    have hdiff: ((r + 1:ℕ):ℝ) * ((k - r + 1:ℕ):ℝ) -
        ((k - r:ℕ):ℝ) * (r:ℝ) = (k:ℝ) + 1 := by
      have hc1: ((k - r + 1:ℕ):ℝ) = (k:ℝ) - (r:ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hrk.le]; push_cast; ring
      have hc2: ((k - r:ℕ):ℝ) = (k:ℝ) - (r:ℝ) := Nat.cast_sub hrk.le
      rw [hc1, hc2]; push_cast; ring
    have hreal: (((k - r) * b:ℕ):ℝ) ≤ (((r + 1) * a:ℕ):ℝ) := by
      rw [Nat.cast_mul, Nat.cast_mul]
      have hle1: ((k - r:ℕ):ℝ) * (b:ℝ) ≤ ((k - r:ℕ):ℝ) * ((r:ℝ) * u) :=
        mul_le_mul_of_nonneg_left hbr hkr_pos.le
      have hle2: ((r + 1:ℕ):ℝ) * (((k - r + 1:ℕ):ℝ) * u - 1) ≤
          ((r + 1:ℕ):ℝ) * (a:ℝ) :=
        mul_le_mul_of_nonneg_left har.le (Nat.cast_nonneg _)
      have hr1_le: ((r + 1:ℕ):ℝ) ≤ (k:ℝ) := by
        exact_mod_cast (show r + 1 ≤ k by omega)
      nlinarith only [hle1, hle2, hdiff, hr1_le, huA, hk_pos]
    exact_mod_cast hreal
  have htgt2: (k - r) * a₂ ≤ (k - (k - r) + 1) * a + k := by
    rw [hkm_kr]
    have har: ((k - r + 1:ℕ):ℝ) * u - 1 < (a:ℝ) := by
      linarith only [Nat.lt_floor_add_one (((k - r + 1:ℕ):ℝ) * u)]
    have hmul: ((k - r:ℕ):ℝ) * (a₂:ℝ) ≤
        ((r + 1:ℕ):ℝ) * ((k - r + 1:ℕ):ℝ) * u := by
      have h1 := mul_le_mul_of_nonneg_left ha2_le_real hkr_pos.le
      have hkr0: ((k - r:ℕ):ℝ) ≠ 0 := hkr_pos.ne'
      calc ((k - r:ℕ):ℝ) * (a₂:ℝ)
          ≤ ((k - r:ℕ):ℝ) *
              (((r + 1:ℕ):ℝ) *
                (((k - r + 1:ℕ):ℝ) / ((k - r:ℕ):ℝ)) * u) := h1
        _ = ((r + 1:ℕ):ℝ) * ((k - r + 1:ℕ):ℝ) * u := by field_simp
    have hr1_le: ((r + 1:ℕ):ℝ) ≤ (k:ℝ) := by
      exact_mod_cast (show r + 1 ≤ k by omega)
    have hle2: ((r + 1:ℕ):ℝ) * (((k - r + 1:ℕ):ℝ) * u - 1) ≤
        ((r + 1:ℕ):ℝ) * (a:ℝ) :=
      mul_le_mul_of_nonneg_left har.le (Nat.cast_nonneg _)
    have hreal: (((k - r) * a₂:ℕ):ℝ) ≤ (((r + 1) * a + k:ℕ):ℝ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
      linarith only [hmul, hle2, hr1_le]
    exact_mod_cast hreal
  have hratio2: a₂ ≤ 8 * b := by
    have h2: ((r + 1:ℕ):ℝ) ≤ 2 * (r:ℝ) := by
      exact_mod_cast (show r + 1 ≤ 2 * r by omega)
    have hbu: (r:ℝ) * u < (b:ℝ) + 1 := Nat.lt_floor_add_one _
    have hb1r: (1:ℝ) ≤ (b:ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
    have hreal: (a₂:ℝ) ≤ ((8 * b:ℕ):ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      have h21: ((r + 1:ℕ):ℝ) * (((k - r + 1:ℕ):ℝ) / ((k - r:ℕ):ℝ)) ≤
          4 * (r:ℝ) := by
        nlinarith only [h2, hkr_div_le2, Nat.cast_nonneg (α := ℝ) (r + 1)]
      have h3 := mul_le_mul_of_nonneg_right h21 hu_pos.le
      linarith only [ha2_le_real, h3, hbu, hb1r]
    exact_mod_cast hreal
  have ha2_u: (a₂:ℝ) ≤ 4 * (k:ℝ) * u := by
    have h2: ((r + 1:ℕ):ℝ) ≤ (k:ℝ) := by
      exact_mod_cast (show r + 1 ≤ k by omega)
    have h21: ((r + 1:ℕ):ℝ) * (((k - r + 1:ℕ):ℝ) / ((k - r:ℕ):ℝ)) ≤
        4 * (k:ℝ) := by
      nlinarith only [h2, hkr_div_le2, hk_pos, Nat.cast_nonneg (α := ℝ) (r + 1)]
    exact ha2_le_real.trans (mul_le_mul_of_nonneg_right h21 hu_pos.le)
  have hlift2 := phi_lift_and_subdivide p k (k - r) N b a₂ a hp hkp (by omega) (by omega)
    (by omega) hb_le_a2 ha2_hi (by omega) ha_hi hcur2 htgt2 hratio2
    hC_low hδ ha2_u hD_kr
  have hfrac_sum: ((k - r:ℕ):ℝ) / ((k - r + 1:ℕ):ℝ) +
      (1:ℝ) / ((k - r + 1:ℕ):ℝ) = 1 := by
    rw [← add_div, show ((k - r:ℕ):ℝ) + 1 = ((k - r + 1:ℕ):ℝ) by push_cast; ring,
      div_self (Nat.cast_ne_zero.mpr (by omega))]
  have h1 := mul_le_mul_of_nonneg_left hlift1
    (by positivity: (0:ℝ) ≤ ((k - r:ℕ):ℝ) / ((k - r + 1:ℕ):ℝ))
  have h2 := mul_le_mul_of_nonneg_left hlift2
    (by positivity: (0:ℝ) ≤ (1:ℝ) / ((k - r + 1:ℕ):ℝ))
  set E: ℝ :=
    6 * (k:ℝ) * (Real.log C_low / Real.log (p:ℝ)) + ((k:ℝ) + 1) + 4 * (k:ℝ) * δ * u
  have herr_comb :
      (((k - r:ℕ):ℝ) / ((k - r + 1:ℕ):ℝ)) * E +
        ((1:ℝ) / ((k - r + 1:ℕ):ℝ)) * E ≤ E + 1 := by
    rw [← add_mul, hfrac_sum, one_mul]; linarith only []
  have hE_eq: E + 1 = 6 * (k:ℝ) * (Real.log C_low / Real.log (p:ℝ)) + ((k:ℝ) + 2) +
      4 * (k:ℝ) * δ * u := by
    dsimp only [E]; ring
  rw [hb1_eq, hb2_eq]
  have hsub_lam :
      (((k - r:ℕ):ℝ) / ((k - r + 1:ℕ):ℝ)) *
          (Real.log (padicBilinearConst p k (r - 1) N a₁ b) / Real.log (p:ℝ) - lam * (N:ℝ)) +
      ((1:ℝ) / ((k - r + 1:ℕ):ℝ)) *
          (Real.log (padicBilinearConst p k (k - r) N a₂ a) / Real.log (p:ℝ) - lam * (N:ℝ)) =
      (((k - r:ℕ):ℝ) / ((k - r + 1:ℕ):ℝ)) *
        (Real.log (padicBilinearConst p k (r - 1) N a₁ b) / Real.log (p:ℝ)) +
      ((1:ℝ) / ((k - r + 1:ℕ):ℝ)) *
        (Real.log (padicBilinearConst p k (k - r) N a₂ a) / Real.log (p:ℝ)) -
      lam * (N:ℝ) := by
    linear_combination -(lam * (N:ℝ)) * hfrac_sum
  linarith only [hPhir, h1, h2, herr_comb, hE_eq, hsub_lam]

set_option maxHeartbeats 3200000 in
theorem padicBilinearConst_contraction_step (p k N:ℕ) [NeZero p]
    (hp: p.Prime) (hk2: 2 ≤ k) (hkp: k < p)
    {α₀ δ C₁ C_low: ℝ} (hα₀: 0 < α₀) (hδ: 0 < δ)
    (hC₁: 1 ≤ C₁) (hC_low: 1 ≤ C_low)
    (hδ_Hk: 8 * (k:ℝ) * (∑ r ∈ Finset.Icc 1 (k - 1), (1:ℝ) / (r:ℝ)) * δ ≤
      α₀ / 2)
    (hδ_R: δ ≤ 1 / (4 * Real.exp (12 * (k:ℝ) / α₀)))
    (hN: 8 * (k:ℝ) * (k:ℝ) * Real.exp (12 * (k:ℝ) / α₀) ≤ (N:ℝ))
    (hDk: ∀ M: ℕ,
      padicDecouplingConst p k M ≤ C₁ * (p:ℝ)^((α₀ + δ) * (M:ℝ)))
    (hD_low: ∀ r: ℕ, 1 ≤ r → r < k → ∀ M: ℕ,
      padicDecouplingConst p r M ≤ C_low * (p:ℝ)^(δ * (M:ℝ))) :
    ∃ m: ℕ, 1 ≤ m ∧ m < k ∧
      padicBilinearConst p k m N 1 1 ≤
        (p:ℝ)^(2 * (Real.log C₁ / Real.log (p:ℝ)) + (α₀ + δ) +
          2 * (∑ r ∈ Finset.Icc 1 (k - 1), (1:ℝ) / (r:ℝ)) *
            (6 * (k:ℝ) * (Real.log C_low / Real.log (p:ℝ)) + ((k:ℝ) + 2)) + 1) *
        (p:ℝ)^((α₀ - 1 / (2 * Real.exp (12 * (k:ℝ) / α₀))) * (N:ℝ)) := by
  have hk: 1 ≤ k := by omega
  have hk_pos: (0:ℝ) < (k:ℝ) := Nat.cast_pos.mpr (by omega)
  have hkm1_pos: (0:ℝ) < ((k - 1:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have hp1: (1:ℝ) < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hp0: (0:ℝ) < (p:ℝ) := lt_trans zero_lt_one hp1
  have hlogp: 0 < Real.log (p:ℝ) := Real.log_pos hp1
  set R: ℝ := Real.exp (12 * (k:ℝ) / α₀)
  have hR_gt1: 1 < R := Real.one_lt_exp_iff.mpr (by positivity)
  have hR_pos: 0 < R := lt_trans zero_lt_one hR_gt1
  have hlogR: Real.log R = 12 * (k:ℝ) / α₀ := Real.log_exp _
  set Hk: ℝ := ∑ r ∈ Finset.Icc 1 (k - 1), (1:ℝ) / (r:ℝ)
  have hHk_pos: 0 < Hk := by
    have h1mem: 1 ∈ Finset.Icc 1 (k - 1) := Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩
    have hterm: (1:ℝ) / ((1:ℕ):ℝ) ≤ Hk :=
      Finset.single_le_sum (f := fun r: ℕ ↦ (1:ℝ) / (r:ℝ))
        (fun r _ ↦ by positivity) h1mem
    have hle: (1:ℝ) ≤ Hk := by simpa using hterm
    linarith only [hle]
  set lam: ℝ := α₀ + δ
  have hlam0: 0 ≤ lam := by dsimp only [lam]; linarith only [hα₀, hδ]
  set c₁: ℝ := Real.log C₁ / Real.log (p:ℝ)
  have hc₁0: 0 ≤ c₁ := div_nonneg (Real.log_nonneg hC₁) hlogp.le
  set c_low: ℝ := Real.log C_low / Real.log (p:ℝ)
  have hc_low0: 0 ≤ c_low := div_nonneg (Real.log_nonneg hC_low) hlogp.le
  set C₀: ℝ := 6 * (k:ℝ) * c_low + ((k:ℝ) + 2)
  have hC₀0: 0 ≤ C₀ := by positivity
  set K_const: ℝ := 2 * c₁ + lam + 2 * Hk * C₀
  set β: ℝ := α₀ - 1 / (2 * R)
  have hN1: 1 ≤ N := by
    have hk2r: (2:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk2
    have hkk: (4:ℝ) ≤ (k:ℝ) * (k:ℝ) := by nlinarith only [hk2r]
    have h1: (1:ℝ) ≤ (N:ℝ) := by nlinarith only [hN, hkk, hR_gt1]
    exact_mod_cast h1
  set A: ℝ := (N:ℝ) / (2 * (k:ℝ) * R)
  set B: ℝ := (N:ℝ) / (2 * (k:ℝ))
  have hA_ge: 4 * (k:ℝ) ≤ A := by
    dsimp only [A]; rw [le_div_iff₀ (by positivity)]
    linarith only [hN]
  have hA_pos: 0 < A := by linarith only [hA_ge, hk_pos]
  have hB_eq: B = R * A := by
    dsimp only [A, B]
    have hR0: R ≠ 0 := hR_pos.ne'
    have hk0: (k:ℝ) ≠ 0 := hk_pos.ne'
    field_simp
  have hAB: A ≤ B := by rw [hB_eq]; exact le_mul_of_one_le_left hA_pos.le hR_gt1.le
  have hB_pos: 0 < B := lt_of_lt_of_le hA_pos hAB
  let Φ: ℕ → ℕ → ℕ → ℝ := fun m a b ↦
    Real.log (padicBilinearConst p k m N a b) / Real.log (p:ℝ)
  let Δ: ℕ → ℝ := fun M ↦ Real.log (padicDecouplingConst p k M) / Real.log (p:ℝ)
  have hΔ_le: ∀ M: ℕ, Δ M ≤ c₁ + lam * (M:ℝ) := by
    intro M
    have hDpos: 0 < padicDecouplingConst p k M :=
      lt_of_lt_of_le zero_lt_one (one_le_padicDecouplingConst p k M hk)
    have h1 := Real.log_le_log hDpos (hDk M)
    rw [Real.log_mul (by linarith only [hC₁]) (Real.rpow_pos_of_pos hp0 _).ne',
      Real.log_rpow hp0] at h1
    have h2 := div_le_div_of_nonneg_right h1 hlogp.le
    have h3: (Real.log C₁ + lam * (M:ℝ) * Real.log (p:ℝ)) / Real.log (p:ℝ) =
        c₁ + lam * (M:ℝ) := by
      dsimp only [c₁]; field_simp [hlogp.ne']
    rwa [h3] at h2
  let F: ℕ → ℝ → ℝ :=
    fun m u ↦ Φ m ⌊((k - m + 1:ℕ):ℝ) * u⌋₊ ⌊(m:ℝ) * u⌋₊
  let g: ℕ → ℝ → ℝ := fun m u ↦ F m u - lam * (N:ℝ)
  let cm: ℕ → ℝ := fun m ↦ ((m + 1:ℕ):ℝ) / (m:ℝ)
  have hcm_gt1: ∀ m ∈ Finset.Icc 1 (k - 1), 1 < cm m := by
    intro m hm
    have hm1: 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_pos: (0:ℝ) < (m:ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only [cm]; rw [one_lt_div hm_pos]
    exact_mod_cast Nat.lt_succ_self m
  have hcm_le2: ∀ m ∈ Finset.Icc 1 (k - 1), cm m ≤ 2 := by
    intro m hm
    have hm1: 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_pos: (0:ℝ) < (m:ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only [cm]; rw [div_le_iff₀ hm_pos]
    exact_mod_cast (show m + 1 ≤ 2 * m by omega)
  have h2kB: 2 * (k:ℝ) * B = (N:ℝ) := by
    dsimp only [B]
    have hk0: (k:ℝ) ≠ 0 := hk_pos.ne'
    field_simp
  have hg_top: ∀ m ∈ Finset.Icc 1 (k - 1), ∀ v: ℝ,
      A ≤ v → v ≤ cm m * B → g m v ≤ c₁ := by
    intro m hm v hvA hvB
    have hm1: 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmk: m < k := by have := (Finset.mem_Icc.mp hm).2; omega
    have hv_upper: (k:ℝ) * v ≤ (N:ℝ) := by
      have hv2B: v ≤ 2 * B :=
        hvB.trans (mul_le_mul_of_nonneg_right (hcm_le2 m hm) hB_pos.le)
      calc (k:ℝ) * v ≤ (k:ℝ) * (2 * B) := mul_le_mul_of_nonneg_left hv2B hk_pos.le
        _ = 2 * (k:ℝ) * B := by ring
        _ = (N:ℝ) := h2kB
    have ⟨ha_lo, ha_hi, hb_lo, hb_hi⟩ :=
      contraction_scales_range k m N hm1 hmk (hA_ge.trans hvA) hv_upper
    set a := ⌊((k - m + 1:ℕ):ℝ) * v⌋₊
    set b := ⌊(m:ℝ) * v⌋₊
    have hpar := padicBilinearConst_le_parabolic p k m N a b hm1 hmk ha_hi hb_hi
    have hBpos: 0 < padicBilinearConst p k m N a b :=
      lt_of_lt_of_le zero_lt_one (one_le_padicBilinearConst p k m N a b hp.two_le hm1 hmk
        (by omega) (by omega) ha_hi hb_hi)
    have hDa_pos: 0 < padicDecouplingConst p k (N - a) :=
      lt_of_lt_of_le zero_lt_one (one_le_padicDecouplingConst p k (N - a) hk)
    have hDb_pos: 0 < padicDecouplingConst p k (N - b) :=
      lt_of_lt_of_le zero_lt_one (one_le_padicDecouplingConst p k (N - b) hk)
    have hlog := Real.log_le_log hBpos hpar
    set q: ℕ := k * (k + 1)
    set em: ℕ := m * (m + 1)
    have hqpos: 0 < q := Nat.mul_pos hk (Nat.succ_pos k)
    have hem_lt: em < q := Nat.mul_lt_mul'' hmk (Nat.add_lt_add_right hmk 1)
    rw [Real.log_mul (Real.rpow_pos_of_pos hDa_pos _).ne'
          (Real.rpow_pos_of_pos hDb_pos _).ne',
      Real.log_rpow hDa_pos, Real.log_rpow hDb_pos] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog hlogp.le
    have hF_le: F m v ≤ ((em:ℝ) / (q:ℝ)) * Δ (N - a) +
        (((q - em:ℕ):ℝ) / (q:ℝ)) * Δ (N - b) := by
      dsimp only [F, Φ, Δ]
      have hsplit: (((em:ℝ) / (q:ℝ)) * Real.log (padicDecouplingConst p k (N - a)) +
            (((q - em:ℕ):ℝ) / (q:ℝ)) * Real.log (padicDecouplingConst p k (N - b))) /
            Real.log (p:ℝ) =
          ((em:ℝ) / (q:ℝ)) *
            (Real.log (padicDecouplingConst p k (N - a)) / Real.log (p:ℝ)) +
          (((q - em:ℕ):ℝ) / (q:ℝ)) *
            (Real.log (padicDecouplingConst p k (N - b)) / Real.log (p:ℝ)) := by ring
      linarith only [hdiv, hsplit]
    have hDa_le: Δ (N - a) ≤ c₁ + lam * (N:ℝ) := by
      have h1 := hΔ_le (N - a)
      have h2: ((N - a:ℕ):ℝ) ≤ (N:ℝ) := by exact_mod_cast Nat.sub_le N a
      have h3 := mul_le_mul_of_nonneg_left h2 hlam0
      linarith only [h1, h3]
    have hDb_le: Δ (N - b) ≤ c₁ + lam * (N:ℝ) := by
      have h1 := hΔ_le (N - b)
      have h2: ((N - b:ℕ):ℝ) ≤ (N:ℝ) := by exact_mod_cast Nat.sub_le N b
      have h3 := mul_le_mul_of_nonneg_left h2 hlam0
      linarith only [h1, h3]
    have hsum1: (em:ℝ) / (q:ℝ) + ((q - em:ℕ):ℝ) / (q:ℝ) = 1 := by
      rw [← add_div,← Nat.cast_add, Nat.add_sub_of_le hem_lt.le,
        div_self (Nat.cast_ne_zero.mpr hqpos.ne')]
    have hconv: ((em:ℝ) / (q:ℝ)) * Δ (N - a) +
        (((q - em:ℕ):ℝ) / (q:ℝ)) * Δ (N - b) ≤ c₁ + lam * (N:ℝ) := by
      calc _ ≤ ((em:ℝ) / (q:ℝ)) * (c₁ + lam * (N:ℝ)) +
            (((q - em:ℕ):ℝ) / (q:ℝ)) * (c₁ + lam * (N:ℝ)) :=
            add_le_add (mul_le_mul_of_nonneg_left hDa_le (by positivity))
              (mul_le_mul_of_nonneg_left hDb_le (by positivity))
        _ = ((em:ℝ) / (q:ℝ) + ((q - em:ℕ):ℝ) / (q:ℝ)) *
            (c₁ + lam * (N:ℝ)) := by ring
        _ = c₁ + lam * (N:ℝ) := by rw [hsum1, one_mul]
    dsimp only [g]; linarith only [hF_le, hconv]
  have hg_int: ∀ m: ℕ, ∀ x y: ℝ, 0 < x → x ≤ y →
      IntervalIntegrable (fun u: ℝ ↦ g m u / u^2) volume x y := by
    intro m x y hx hxy
    exact intervalIntegrable_floor_pair_div_sq
      (fun pr ↦ Φ m pr.1 pr.2 - lam * (N:ℝ))
      ((k - m + 1:ℕ):ℝ) (m:ℝ) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hx hxy
  have hg_comp_int: ∀ m ∈ Finset.Icc 1 (k - 1),
      IntervalIntegrable (fun u: ℝ ↦ g m (cm m * u) / u^2) volume A B := by
    intro m hm
    have hcm0: 0 ≤ cm m := (lt_trans zero_lt_one (hcm_gt1 m hm)).le
    have hEq: (fun u: ℝ ↦ g m (cm m * u) / u^2) =
        fun u: ℝ ↦
          (Φ m ⌊(((k - m + 1:ℕ):ℝ) * cm m) * u⌋₊ ⌊((m:ℝ) * cm m) * u⌋₊ -
            lam * (N:ℝ)) / u^2 := by
      ext u; dsimp only [g, F]; rw [mul_assoc, mul_assoc]
    rw [hEq]
    exact intervalIntegrable_floor_pair_div_sq
      (fun pr ↦ Φ m pr.1 pr.2 - lam * (N:ℝ))
      (((k - m + 1:ℕ):ℝ) * cm m) ((m:ℝ) * cm m)
      (mul_nonneg (Nat.cast_nonneg _) hcm0) (mul_nonneg (Nat.cast_nonneg _) hcm0) hA_pos hAB
  have hΔ_int: IntervalIntegrable
      (fun u: ℝ ↦ (Δ (N - ⌊u⌋₊) - lam * (N:ℝ)) / u^2) volume A B := by
    have hEq: (fun u: ℝ ↦ (Δ (N - ⌊u⌋₊) - lam * (N:ℝ)) / u^2) =
        fun u: ℝ ↦ (Δ (N - ⌊(1:ℝ) * u⌋₊) - lam * (N:ℝ)) / u^2 := by
      ext u; simp
    rw [hEq]
    exact intervalIntegrable_floor_pair_div_sq
      (fun pr ↦ Δ (N - pr.1) - lam * (N:ℝ)) 1 0 zero_le_one le_rfl hA_pos hAB
  have h1_div_sq_int: ∀ x y: ℝ, 0 < x → x ≤ y →
      IntervalIntegrable (fun u: ℝ ↦ (1:ℝ) / u^2) volume x y := by
    intro x y hx hxy
    exact intervalIntegrable_floor_pair_div_sq (fun _ ↦ 1) 0 0 le_rfl le_rfl hx hxy
  have h1_div_int: IntervalIntegrable (fun u: ℝ ↦ (1:ℝ) / u) volume A B := by
    have hcont: ContinuousOn (fun u: ℝ ↦ (1:ℝ) / u) (Set.uIcc A B) := by
      rw [Set.uIcc_of_le hAB]
      exact continuousOn_const.div continuousOn_id
        (fun u hu ↦ (lt_of_lt_of_le hA_pos hu.1).ne')
    exact hcont.intervalIntegrable
  have herr_eq: (fun u: ℝ ↦ (C₀ + 4 * (k:ℝ) * δ * u) / u^2) =
      fun u: ℝ ↦ C₀ * ((1:ℝ) / u^2) + (4 * (k:ℝ) * δ) * ((1:ℝ) / u) := by
    ext u
    by_cases hu: u = 0
    · subst hu; simp
    · field_simp
  have herr_int: IntervalIntegrable
      (fun u: ℝ ↦ (C₀ + 4 * (k:ℝ) * δ * u) / u^2) volume A B := by
    rw [herr_eq]
    exact ((h1_div_sq_int A B hA_pos hAB).const_mul C₀).add
      (h1_div_int.const_mul (4 * (k:ℝ) * δ))
  let I: ℕ → ℝ → ℝ → ℝ := fun m x y ↦ ∫ u in x..y, g m u / u^2
  have hcomp_split: ∀ m ∈ Finset.Icc 1 (k - 1),
      ∫ u in A..B, g m (cm m * u) / u^2 =
        cm m * (I m A B + I m B (cm m * B) - I m A (cm m * A)) := by
    intro m hm
    have hcm_pos: 0 < cm m := lt_trans zero_lt_one (hcm_gt1 m hm)
    rw [integral_comp_mul_div_sq (g m) hcm_pos]
    congr 1
    have hAcm: A ≤ cm m * A := le_mul_of_one_le_left hA_pos.le (hcm_gt1 m hm).le
    have hBcm: B ≤ cm m * B := le_mul_of_one_le_left hB_pos.le (hcm_gt1 m hm).le
    have h1: I m A (cm m * A) + I m (cm m * A) (cm m * B) = I m A (cm m * B) :=
      intervalIntegral.integral_add_adjacent_intervals
        (hg_int m A (cm m * A) hA_pos hAcm)
        (hg_int m (cm m * A) (cm m * B) (mul_pos hcm_pos hA_pos)
          (mul_le_mul_of_nonneg_left hAB hcm_pos.le))
    have h2: I m A B + I m B (cm m * B) = I m A (cm m * B) :=
      intervalIntegral.integral_add_adjacent_intervals
        (hg_int m A B hA_pos hAB)
        (hg_int m B (cm m * B) hB_pos hBcm)
    dsimp only [I] at h1 h2 ⊢; linarith only [h1, h2]
  have hI1_le: I 1 A B ≤
      (((k - 1:ℕ):ℝ) / (k:ℝ)) *
          (∫ u in A..B, (Δ (N - ⌊u⌋₊) - lam * (N:ℝ)) / u^2) +
      ((1:ℝ) / (k:ℝ)) *
          (cm (k - 1) * (I (k - 1) A B + I (k - 1) B (cm (k - 1) * B) -
            I (k - 1) A (cm (k - 1) * A))) +
      ∫ u in A..B, (C₀ + 4 * (k:ℝ) * δ * u) / u^2 := by
    have hk1mem: k - 1 ∈ Finset.Icc 1 (k - 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hrhs_int: IntervalIntegrable
        (fun u: ℝ ↦
          (((k - 1:ℕ):ℝ) / (k:ℝ)) * ((Δ (N - ⌊u⌋₊) - lam * (N:ℝ)) / u^2) +
          ((1:ℝ) / (k:ℝ)) * (g (k - 1) (cm (k - 1) * u) / u^2) +
          (C₀ + 4 * (k:ℝ) * δ * u) / u^2) volume A B :=
      ((hΔ_int.const_mul _).add ((hg_comp_int (k - 1) hk1mem).const_mul _)).add herr_int
    have hmono := intervalIntegral.integral_mono_on hAB (hg_int 1 A B hA_pos hAB) hrhs_int
      fun u hu ↦ by
        have h2ku: 2 * (k:ℝ) * u ≤ (N:ℝ) :=
          (mul_le_mul_of_nonneg_left hu.2 (by positivity)).trans_eq h2kB
        have hle: g 1 u ≤
            (((k - 1:ℕ):ℝ) / (k:ℝ)) * (Δ (N - ⌊u⌋₊) - lam * (N:ℝ)) +
            ((1:ℝ) / (k:ℝ)) * g (k - 1) (cm (k - 1) * u) +
            (C₀ + 4 * (k:ℝ) * δ * u) := by
          dsimp only [g, F, Φ, Δ, cm, C₀, c_low]
          exact contraction_rec_one p k N hp hk2 hkp hC_low hδ.le (hA_ge.trans hu.1)
            h2ku (hD_low (k - 1) (by omega) (by omega))
        have hu2: 0 < u^2 := pow_pos (lt_of_lt_of_le hA_pos hu.1) 2
        calc g 1 u / u^2
            ≤ ((((k - 1:ℕ):ℝ) / (k:ℝ)) * (Δ (N - ⌊u⌋₊) - lam * (N:ℝ)) +
                ((1:ℝ) / (k:ℝ)) * g (k - 1) (cm (k - 1) * u) +
                (C₀ + 4 * (k:ℝ) * δ * u)) / u^2 :=
              div_le_div_of_nonneg_right hle hu2.le
          _ = (((k - 1:ℕ):ℝ) / (k:ℝ)) *
                ((Δ (N - ⌊u⌋₊) - lam * (N:ℝ)) / u^2) +
              ((1:ℝ) / (k:ℝ)) * (g (k - 1) (cm (k - 1) * u) / u^2) +
              (C₀ + 4 * (k:ℝ) * δ * u) / u^2 := by ring
    rw [intervalIntegral.integral_add
          ((hΔ_int.const_mul _).add ((hg_comp_int (k - 1) hk1mem).const_mul _)) herr_int,
        intervalIntegral.integral_add (hΔ_int.const_mul _)
          ((hg_comp_int (k - 1) hk1mem).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hcomp_split (k - 1) hk1mem] at hmono
    exact hmono
  have hIr_le: ∀ r ∈ Finset.Icc 2 (k - 1), I r A B ≤
      (((k - r:ℕ):ℝ) / ((k - r + 1:ℕ):ℝ)) *
          (cm (r - 1) * (I (r - 1) A B + I (r - 1) B (cm (r - 1) * B) -
            I (r - 1) A (cm (r - 1) * A))) +
      ((1:ℝ) / ((k - r + 1:ℕ):ℝ)) *
          (cm (k - r) * (I (k - r) A B + I (k - r) B (cm (k - r) * B) -
            I (k - r) A (cm (k - r) * A))) +
      ∫ u in A..B, (C₀ + 4 * (k:ℝ) * δ * u) / u^2 := by
    intro r hr
    have hr2: 2 ≤ r := (Finset.mem_Icc.mp hr).1
    have hrk1: r ≤ k - 1 := (Finset.mem_Icc.mp hr).2
    have hr1mem: r - 1 ∈ Finset.Icc 1 (k - 1) := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    have hkrmem: k - r ∈ Finset.Icc 1 (k - 1) := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    have hrhs_int: IntervalIntegrable
        (fun u: ℝ ↦
          (((k - r:ℕ):ℝ) / ((k - r + 1:ℕ):ℝ)) *
              (g (r - 1) (cm (r - 1) * u) / u^2) +
          ((1:ℝ) / ((k - r + 1:ℕ):ℝ)) * (g (k - r) (cm (k - r) * u) / u^2) +
          (C₀ + 4 * (k:ℝ) * δ * u) / u^2) volume A B :=
      (((hg_comp_int (r - 1) hr1mem).const_mul _).add
        ((hg_comp_int (k - r) hkrmem).const_mul _)).add herr_int
    have hmono := intervalIntegral.integral_mono_on hAB (hg_int r A B hA_pos hAB) hrhs_int
      fun u hu ↦ by
        have h2ku: 2 * (k:ℝ) * u ≤ (N:ℝ) :=
          (mul_le_mul_of_nonneg_left hu.2 (by positivity)).trans_eq h2kB
        have hle: g r u ≤
            (((k - r:ℕ):ℝ) / ((k - r + 1:ℕ):ℝ)) * g (r - 1) (cm (r - 1) * u) +
            ((1:ℝ) / ((k - r + 1:ℕ):ℝ)) * g (k - r) (cm (k - r) * u) +
            (C₀ + 4 * (k:ℝ) * δ * u) := by
          dsimp only [g, F, Φ, cm, C₀, c_low]
          exact contraction_rec_ge2 p k r N hp hk2 hkp hr2 (by omega) hC_low hδ.le
            (hA_ge.trans hu.1) h2ku
            (hD_low (r - 1) (by omega) (by omega)) (hD_low (k - r) (by omega) (by omega))
        have hu2: 0 < u^2 := pow_pos (lt_of_lt_of_le hA_pos hu.1) 2
        calc g r u / u^2
            ≤ ((((k - r:ℕ):ℝ) / ((k - r + 1:ℕ):ℝ)) *
                  g (r - 1) (cm (r - 1) * u) +
                ((1:ℝ) / ((k - r + 1:ℕ):ℝ)) * g (k - r) (cm (k - r) * u) +
                (C₀ + 4 * (k:ℝ) * δ * u)) / u^2 :=
              div_le_div_of_nonneg_right hle hu2.le
          _ = (((k - r:ℕ):ℝ) / ((k - r + 1:ℕ):ℝ)) *
                (g (r - 1) (cm (r - 1) * u) / u^2) +
              ((1:ℝ) / ((k - r + 1:ℕ):ℝ)) * (g (k - r) (cm (k - r) * u) / u^2) +
              (C₀ + 4 * (k:ℝ) * δ * u) / u^2 := by ring
    rw [intervalIntegral.integral_add
          (((hg_comp_int (r - 1) hr1mem).const_mul _).add
            ((hg_comp_int (k - r) hkrmem).const_mul _)) herr_int,
        intervalIntegral.integral_add ((hg_comp_int (r - 1) hr1mem).const_mul _)
          ((hg_comp_int (k - r) hkrmem).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hcomp_split (r - 1) hr1mem, hcomp_split (k - r) hkrmem] at hmono
    exact hmono

  let ψ: ℕ → ℝ := fun m ↦ I m A B + I m B (cm m * B) - I m A (cm m * A)
  have hbot_le :
      ∑ m ∈ Finset.Icc 1 (k - 1), (1:ℝ) / (m:ℝ) * I m A (cm m * A) ≤
        ∑ m ∈ Finset.Icc 1 (k - 1), (1:ℝ) / (m:ℝ) * I m B (cm m * B) +
        (((k - 1:ℕ):ℝ) / (k:ℝ)) *
          (∫ u in A..B, (Δ (N - ⌊u⌋₊) - lam * (N:ℝ)) / u^2) +
        Hk * ∫ u in A..B, (C₀ + 4 * (k:ℝ) * δ * u) / u^2 := by
    have hIcc1: Finset.Icc 1 (k - 1) = insert 1 (Finset.Icc 2 (k - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hLHS_split :
        ∑ m ∈ Finset.Icc 1 (k - 1), (1:ℝ) / (m:ℝ) * I m A B =
          I 1 A B + ∑ r ∈ Finset.Icc 2 (k - 1), (1:ℝ) / (r:ℝ) * I r A B := by
      rw [hIcc1, Finset.sum_insert (by simp)]; simp
    have hHk_split: Hk = 1 + ∑ r ∈ Finset.Icc 2 (k - 1), (1:ℝ) / (r:ℝ) := by
      dsimp only [Hk]; rw [hIcc1, Finset.sum_insert (by simp)]; simp
    have hsum_ge2 :
        ∑ r ∈ Finset.Icc 2 (k - 1), (1:ℝ) / (r:ℝ) * I r A B ≤
          (∑ r ∈ Finset.Icc 2 (k - 1), (1:ℝ) / (r:ℝ) *
            ((((k - r:ℕ):ℝ) / ((k - r + 1:ℕ):ℝ)) * (cm (r - 1) * ψ (r - 1)) +
             ((1:ℝ) / ((k - r + 1:ℕ):ℝ)) * (cm (k - r) * ψ (k - r)))) +
          (∑ r ∈ Finset.Icc 2 (k - 1), (1:ℝ) / (r:ℝ)) *
            ∫ u in A..B, (C₀ + 4 * (k:ℝ) * δ * u) / u^2 := by
      rw [Finset.sum_mul,← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun r hr ↦ ?_
      have h1 := mul_le_mul_of_nonneg_left (hIr_le r hr)
        (by positivity: (0:ℝ) ≤ (1:ℝ) / (r:ℝ))
      dsimp only [ψ]; linarith only [h1]
    have hcancel := weighted_recurrence_sum_eq k hk2 ψ
    have hcm_k1: cm (k - 1) = (k:ℝ) / ((k - 1:ℕ):ℝ) := by
      dsimp only [cm]
      rw [show ((k - 1 + 1:ℕ):ℝ) = (k:ℝ) by exact_mod_cast Nat.sub_add_cancel hk]
    have hcm_r1: ∀ r ∈ Finset.Icc 2 (k - 1),
        cm (r - 1) = (r:ℝ) / ((r - 1:ℕ):ℝ) := by
      intro r hr
      have hr2: 2 ≤ r := (Finset.mem_Icc.mp hr).1
      dsimp only [cm]
      rw [show ((r - 1 + 1:ℕ):ℝ) = (r:ℝ) by
        exact_mod_cast Nat.sub_add_cancel (by omega: 1 ≤ r)]
    have hsum_eq :
        (1:ℝ) / (k:ℝ) * (cm (k - 1) * ψ (k - 1)) +
        ∑ r ∈ Finset.Icc 2 (k - 1), (1:ℝ) / (r:ℝ) *
          ((((k - r:ℕ):ℝ) / ((k - r + 1:ℕ):ℝ)) * (cm (r - 1) * ψ (r - 1)) +
           ((1:ℝ) / ((k - r + 1:ℕ):ℝ)) * (cm (k - r) * ψ (k - r))) =
        ∑ m ∈ Finset.Icc 1 (k - 1), (1:ℝ) / (m:ℝ) * ψ m := by
      rw [← hcancel, hcm_k1]
      congr 1
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [hcm_r1 r hr]
    have hψ_split :
        ∑ m ∈ Finset.Icc 1 (k - 1), (1:ℝ) / (m:ℝ) * ψ m =
          (∑ m ∈ Finset.Icc 1 (k - 1), (1:ℝ) / (m:ℝ) * I m A B) +
          (∑ m ∈ Finset.Icc 1 (k - 1), (1:ℝ) / (m:ℝ) * I m B (cm m * B)) -
          (∑ m ∈ Finset.Icc 1 (k - 1), (1:ℝ) / (m:ℝ) * I m A (cm m * A)) := by
      rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [ψ]; ring
    dsimp only [ψ] at hI1_le hsum_eq hψ_split hsum_ge2
    have hHk_mul: Hk * ∫ u in A..B, (C₀ + 4 * (k:ℝ) * δ * u) / u^2 =
        (∫ u in A..B, (C₀ + 4 * (k:ℝ) * δ * u) / u^2) +
        (∑ r ∈ Finset.Icc 2 (k - 1), (1:ℝ) / (r:ℝ)) *
          ∫ u in A..B, (C₀ + 4 * (k:ℝ) * δ * u) / u^2 := by
      rw [hHk_split]; ring
    linarith only [hLHS_split, hI1_le, hsum_ge2, hsum_eq, hψ_split, hHk_mul]
  have hinv_int: ∫ u in A..B, (1:ℝ) / u = Real.log R := by
    have hne: ∀ u ∈ Set.uIcc A B, u ≠ 0 := by
      intro u hu; rw [Set.uIcc_of_le hAB] at hu; exact (lt_of_lt_of_le hA_pos hu.1).ne'
    have hderiv: ∀ u ∈ Set.uIcc A B, HasDerivAt Real.log ((1:ℝ) / u) u := by
      intro u hu; have h := Real.hasDerivAt_log (hne u hu); rwa [← one_div] at h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv h1_div_int,
      ← Real.log_div hB_pos.ne' hA_pos.ne', hB_eq, mul_div_cancel_right₀ R hA_pos.ne']
  have htop_bound :
      ∑ m ∈ Finset.Icc 1 (k - 1), (1:ℝ) / (m:ℝ) * I m B (cm m * B) ≤
        c₁ * (((k - 1:ℕ):ℝ) / (k:ℝ)) / A := by
    have hterm: ∀ m ∈ Finset.Icc 1 (k - 1),
        I m B (cm m * B) ≤ c₁ / (B * ((m:ℝ) + 1)) := by
      intro m hm
      have hBcm: B ≤ cm m * B := le_mul_of_one_le_left hB_pos.le (hcm_gt1 m hm).le
      have hm1: 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hm0: (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hmono := intervalIntegral.integral_mono_on hBcm
        (hg_int m B (cm m * B) hB_pos hBcm)
        ((h1_div_sq_int B (cm m * B) hB_pos hBcm).const_mul c₁)
        fun v hv ↦ by
          have hgv := hg_top m hm v (hAB.trans hv.1) hv.2
          have hv2: 0 < v^2 := pow_pos (lt_of_lt_of_le hB_pos hv.1) 2
          calc g m v / v^2 ≤ c₁ / v^2 := div_le_div_of_nonneg_right hgv hv2.le
            _ = c₁ * (1 / v^2) := by ring
      rw [intervalIntegral.integral_const_mul, integral_one_div_sq hB_pos hBcm] at hmono
      refine hmono.trans_eq ?_
      dsimp only [cm]; push_cast
      have hB0: B ≠ 0 := hB_pos.ne'
      have hm10: (m:ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring
    calc ∑ m ∈ Finset.Icc 1 (k - 1), (1:ℝ) / (m:ℝ) * I m B (cm m * B)
        ≤ ∑ m ∈ Finset.Icc 1 (k - 1),
            (1:ℝ) / (m:ℝ) * (c₁ / (B * ((m:ℝ) + 1))) :=
          Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left (hterm m hm) (by positivity)
      _ = (c₁ / B) *
            ∑ m ∈ Finset.Icc 1 (k - 1), (1:ℝ) / ((m:ℝ) * ((m:ℝ) + 1)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ by simp only [div_eq_mul_inv, mul_inv]; ring
      _ = c₁ * (((k - 1:ℕ):ℝ) / (k:ℝ)) / B := by rw [sum_inv_mul_succ k hk2]; ring
      _ ≤ c₁ * (((k - 1:ℕ):ℝ) / (k:ℝ)) / A :=
          div_le_div_of_nonneg_left (by positivity) hA_pos hAB
  have hsaving_bound :
      ∫ u in A..B, (Δ (N - ⌊u⌋₊) - lam * (N:ℝ)) / u^2 ≤
        (c₁ + lam) / A - lam * Real.log R := by
    have hrhs_int: IntervalIntegrable
        (fun u: ℝ ↦ (c₁ + lam) * ((1:ℝ) / u^2) - lam * ((1:ℝ) / u)) volume A B :=
      ((h1_div_sq_int A B hA_pos hAB).const_mul (c₁ + lam)).sub (h1_div_int.const_mul lam)
    have hmono := intervalIntegral.integral_mono_on hAB hΔ_int hrhs_int fun u hu ↦ by
      have hu_pos: 0 < u := lt_of_lt_of_le hA_pos hu.1
      have hu2: 0 < u^2 := pow_pos hu_pos 2
      have hfloor_le_N: ⌊u⌋₊ ≤ N := by
        refine Nat.floor_le_of_le ?_
        have hk2r: (2:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk2
        have hB_le_N: B ≤ (N:ℝ) := by
          dsimp only [B]; exact div_le_self (Nat.cast_nonneg N) (by linarith only [hk2r])
        exact hu.2.trans hB_le_N
      have hfloor_gt: u - 1 < (⌊u⌋₊:ℝ) := by linarith only [Nat.lt_floor_add_one u]
      have hsub_le: ((N - ⌊u⌋₊:ℕ):ℝ) ≤ (N:ℝ) - u + 1 := by
        rw [Nat.cast_sub hfloor_le_N]; linarith only [hfloor_gt]
      have hΔu: Δ (N - ⌊u⌋₊) - lam * (N:ℝ) ≤ (c₁ + lam) - lam * u := by
        have h1 := hΔ_le (N - ⌊u⌋₊)
        have h2 := mul_le_mul_of_nonneg_left hsub_le hlam0
        linarith only [h1, h2]
      calc (Δ (N - ⌊u⌋₊) - lam * (N:ℝ)) / u^2
          ≤ ((c₁ + lam) - lam * u) / u^2 := div_le_div_of_nonneg_right hΔu hu2.le
        _ = (c₁ + lam) * ((1:ℝ) / u^2) - lam * ((1:ℝ) / u) := by
            have hu0: u ≠ 0 := hu_pos.ne'
            field_simp
    rw [intervalIntegral.integral_sub ((h1_div_sq_int A B hA_pos hAB).const_mul _)
          (h1_div_int.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_one_div_sq hA_pos hAB, hinv_int] at hmono
    have h1B: 0 ≤ (c₁ + lam) * (1 / B) := by positivity
    have hsplit: (c₁ + lam) * (1 / A - 1 / B) - lam * Real.log R =
        (c₁ + lam) / A - lam * Real.log R - (c₁ + lam) * (1 / B) := by ring
    linarith only [hmono, h1B, hsplit]
  have herr_bound :
      ∫ u in A..B, (C₀ + 4 * (k:ℝ) * δ * u) / u^2 ≤
        C₀ / A + 4 * (k:ℝ) * δ * Real.log R := by
    rw [herr_eq, intervalIntegral.integral_add ((h1_div_sq_int A B hA_pos hAB).const_mul _)
          (h1_div_int.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_one_div_sq hA_pos hAB, hinv_int]
    have hC0B: 0 ≤ C₀ * (1 / B) := by positivity
    have hsplit: C₀ * (1 / A - 1 / B) + 4 * (k:ℝ) * δ * Real.log R =
        C₀ / A + 4 * (k:ℝ) * δ * Real.log R - C₀ * (1 / B) := by ring
    linarith only [hC0B, hsplit]
  let W: ℝ := (((k - 1:ℕ):ℝ) / (k:ℝ)) / A
  have hW_pos: 0 < W := by positivity
  have hW_eq: ∑ m ∈ Finset.Icc 1 (k - 1),
        (1:ℝ) / (m:ℝ) * (∫ v in A..(cm m * A), (1:ℝ) / v^2) = W := by
    have hterm: ∀ m ∈ Finset.Icc 1 (k - 1),
        (1:ℝ) / (m:ℝ) * (∫ v in A..(cm m * A), (1:ℝ) / v^2) =
          (1 / A) * ((1:ℝ) / ((m:ℝ) * ((m:ℝ) + 1))) := by
      intro m hm
      have hAcm: A ≤ cm m * A := le_mul_of_one_le_left hA_pos.le (hcm_gt1 m hm).le
      rw [integral_one_div_sq hA_pos hAcm]
      dsimp only [cm]; push_cast
      have hm1: 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hm0: (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hm10: (m:ℝ) + 1 ≠ 0 := by positivity
      have hA0: A ≠ 0 := hA_pos.ne'
      field_simp; ring
    rw [Finset.sum_congr rfl hterm,← Finset.mul_sum, sum_inv_mul_succ k hk2]
    dsimp only [W]; ring
  have hRHS_le :
      ∑ m ∈ Finset.Icc 1 (k - 1), (1:ℝ) / (m:ℝ) * I m A (cm m * A) ≤
        (K_const - 6 * (k:ℝ) * A) * W := by
    have hfrac_pos: (0:ℝ) < ((k - 1:ℕ):ℝ) / (k:ℝ) := by positivity
    have hfrac_ge_half: (1:ℝ) / 2 ≤ ((k - 1:ℕ):ℝ) / (k:ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hk_pos]
      exact_mod_cast (show 1 * k ≤ (k - 1) * 2 by omega)
    have hstep1 := hbot_le.trans (add_le_add
      (add_le_add htop_bound (mul_le_mul_of_nonneg_left hsaving_bound hfrac_pos.le))
      (mul_le_mul_of_nonneg_left herr_bound hHk_pos.le))
    refine hstep1.trans ?_
    have hHk_C0: Hk * (C₀ / A) ≤ 2 * Hk * C₀ * W := by
      have h1: (1:ℝ) ≤ 2 * (((k - 1:ℕ):ℝ) / (k:ℝ)) := by
        linarith only [hfrac_ge_half]
      have h2: Hk * (C₀ / A) = (Hk * C₀) * (1 / A) := by ring
      have h3: 2 * Hk * C₀ * W =
          (Hk * C₀) * (2 * (((k - 1:ℕ):ℝ) / (k:ℝ))) * (1 / A) := by
        dsimp only [W]; ring
      rw [h2, h3]
      have hHC0: 0 ≤ Hk * C₀ := mul_nonneg hHk_pos.le hC₀0
      have hA1: 0 ≤ (1:ℝ) / A := by positivity
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hHC0 h1) hA1
    have hlog_comb :
        (((k - 1:ℕ):ℝ) / (k:ℝ)) * (-lam * Real.log R) +
          Hk * (4 * (k:ℝ) * δ * Real.log R) ≤
        (-6 * (k:ℝ) * A) * W := by
      have hlogR0: 0 ≤ Real.log R := by rw [hlogR]; positivity
      have h1: Hk * (4 * (k:ℝ) * δ * Real.log R) ≤
          (((k - 1:ℕ):ℝ) / (k:ℝ)) * ((α₀ / 2) * Real.log R) := by
        have ha: Hk * (4 * (k:ℝ) * δ) ≤ (1 / 2) * (α₀ / 2) := by
          have heq: 8 * (k:ℝ) * Hk * δ = 2 * (Hk * (4 * (k:ℝ) * δ)) := by ring
          linarith only [hδ_Hk, heq]
        have hb: (1 / 2) * (α₀ / 2) ≤ (((k - 1:ℕ):ℝ) / (k:ℝ)) * (α₀ / 2) :=
          mul_le_mul_of_nonneg_right hfrac_ge_half (by positivity)
        have hc := mul_le_mul_of_nonneg_right (ha.trans hb) hlogR0
        have heq1: Hk * (4 * (k:ℝ) * δ) * Real.log R =
            Hk * (4 * (k:ℝ) * δ * Real.log R) := by ring
        have heq2: (((k - 1:ℕ):ℝ) / (k:ℝ)) * (α₀ / 2) * Real.log R =
            (((k - 1:ℕ):ℝ) / (k:ℝ)) * ((α₀ / 2) * Real.log R) := by ring
        linarith only [hc, heq1, heq2]
      have h2: (((k - 1:ℕ):ℝ) / (k:ℝ)) * (-lam * Real.log R) +
          (((k - 1:ℕ):ℝ) / (k:ℝ)) * ((α₀ / 2) * Real.log R) ≤
          (((k - 1:ℕ):ℝ) / (k:ℝ)) * (-(α₀ / 2) * Real.log R) := by
        have hcoef: -lam + α₀ / 2 ≤ -(α₀ / 2) := by
          dsimp only [lam]; linarith only [hδ]
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcoef hfrac_pos.le) hlogR0
        have heq1: (((k - 1:ℕ):ℝ) / (k:ℝ)) * (-lam + α₀ / 2) * Real.log R =
            (((k - 1:ℕ):ℝ) / (k:ℝ)) * (-lam * Real.log R) +
            (((k - 1:ℕ):ℝ) / (k:ℝ)) * ((α₀ / 2) * Real.log R) := by ring
        have heq2: (((k - 1:ℕ):ℝ) / (k:ℝ)) * (-(α₀ / 2)) * Real.log R =
            (((k - 1:ℕ):ℝ) / (k:ℝ)) * (-(α₀ / 2) * Real.log R) := by ring
        linarith only [hmul, heq1, heq2]
      have h3: (((k - 1:ℕ):ℝ) / (k:ℝ)) * (-(α₀ / 2) * Real.log R) =
          (-6 * (k:ℝ) * A) * W := by
        rw [hlogR]; dsimp only [W]
        have hα0: α₀ ≠ 0 := hα₀.ne'
        have hA0: A ≠ 0 := hA_pos.ne'
        field_simp; ring
      linarith only [h1, h2, h3]
    have htop_sav :
        c₁ * (((k - 1:ℕ):ℝ) / (k:ℝ)) / A +
          (((k - 1:ℕ):ℝ) / (k:ℝ)) * ((c₁ + lam) / A) =
        (2 * c₁ + lam) * W := by
      dsimp only [W]; ring
    have hexpand :
        c₁ * (((k - 1:ℕ):ℝ) / (k:ℝ)) / A +
          (((k - 1:ℕ):ℝ) / (k:ℝ)) * ((c₁ + lam) / A - lam * Real.log R) +
          Hk * (C₀ / A + 4 * (k:ℝ) * δ * Real.log R) =
        (c₁ * (((k - 1:ℕ):ℝ) / (k:ℝ)) / A +
          (((k - 1:ℕ):ℝ) / (k:ℝ)) * ((c₁ + lam) / A)) +
        ((((k - 1:ℕ):ℝ) / (k:ℝ)) * (-lam * Real.log R) +
          Hk * (4 * (k:ℝ) * δ * Real.log R)) +
        Hk * (C₀ / A) := by ring
    have hrhs_eq: (K_const - 6 * (k:ℝ) * A) * W =
        (2 * c₁ + lam) * W + (-6 * (k:ℝ) * A) * W + 2 * Hk * C₀ * W := by
      dsimp only [K_const]; ring
    linarith only [hexpand, htop_sav, hlog_comb, hHk_C0, hrhs_eq]
  have hexists_pt: ∃ m ∈ Finset.Icc 1 (k - 1), ∃ u ∈ Set.Icc A (cm m * A),
      g m u ≤ K_const - 6 * (k:ℝ) * A + 1 := by
    by_contra hall
    push Not at hall
    have hge: (K_const - 6 * (k:ℝ) * A + 1) * W ≤
        ∑ m ∈ Finset.Icc 1 (k - 1), (1:ℝ) / (m:ℝ) * I m A (cm m * A) := by
      rw [← hW_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm ↦ ?_
      have hAcm: A ≤ cm m * A := le_mul_of_one_le_left hA_pos.le (hcm_gt1 m hm).le
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hAcm
        ((h1_div_sq_int A (cm m * A) hA_pos hAcm).const_mul _)
        (hg_int m A (cm m * A) hA_pos hAcm) fun u hu ↦ ?_
      have hu2: 0 < u^2 := pow_pos (lt_of_lt_of_le hA_pos hu.1) 2
      calc (K_const - 6 * (k:ℝ) * A + 1) * (1 / u^2)
          = (K_const - 6 * (k:ℝ) * A + 1) / u^2 := by ring
        _ ≤ g m u / u^2 := div_le_div_of_nonneg_right (hall m hm u hu).le hu2.le
    have hlt := mul_lt_mul_of_pos_right
      (by linarith only []: K_const - 6 * (k:ℝ) * A < K_const - 6 * (k:ℝ) * A + 1)
      hW_pos
    linarith only [hRHS_le, hge, hlt]
  obtain ⟨m, hm, u, hu, hgu⟩ := hexists_pt
  have hm1: 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hmk: m < k := by have := (Finset.mem_Icc.mp hm).2; omega
  have hu_le_2A: u ≤ 2 * A :=
    hu.2.trans (mul_le_mul_of_nonneg_right (hcm_le2 m hm) hA_pos.le)
  have hu_upper: (k:ℝ) * u ≤ (N:ℝ) := by
    have hu2B: u ≤ 2 * B := hu_le_2A.trans (by linarith only [hAB])
    calc (k:ℝ) * u ≤ (k:ℝ) * (2 * B) := mul_le_mul_of_nonneg_left hu2B hk_pos.le
      _ = 2 * (k:ℝ) * B := by ring
      _ = (N:ℝ) := h2kB
  have ⟨ha_lo, ha_hi, hb_lo, hb_hi⟩ :=
    contraction_scales_range k m N hm1 hmk (hA_ge.trans hu.1) hu_upper
  set a := ⌊((k - m + 1:ℕ):ℝ) * u⌋₊
  set b := ⌊(m:ℝ) * u⌋₊
  have hsubdiv := padicBilinearConst_subdivide p k m N 1 1 a b hm1 hmk le_rfl le_rfl
    (by omega) ha_hi (by omega) hb_hi
  have hB11_pos: 0 < padicBilinearConst p k m N 1 1 :=
    lt_of_lt_of_le zero_lt_one (one_le_padicBilinearConst p k m N 1 1 hp.two_le hm1 hmk
      le_rfl le_rfl hN1 hN1)
  have hBab_pos: 0 < padicBilinearConst p k m N a b :=
    lt_of_lt_of_le zero_lt_one (one_le_padicBilinearConst p k m N a b hp.two_le hm1 hmk
      (by omega) (by omega) ha_hi hb_hi)
  have hlog_sub := Real.log_le_log hB11_pos hsubdiv
  rw [Real.log_mul (pow_ne_zero _ hp0.ne') hBab_pos.ne', Real.log_pow] at hlog_sub
  have hΦ11_le: Φ m 1 1 ≤ (((a - 1) + (b - 1):ℕ):ℝ) + F m u := by
    have hd := div_le_div_of_nonneg_right hlog_sub hlogp.le
    have hr: ((((a - 1) + (b - 1):ℕ):ℝ) * Real.log (p:ℝ) +
        Real.log (padicBilinearConst p k m N a b)) / Real.log (p:ℝ) =
        (((a - 1) + (b - 1):ℕ):ℝ) + Φ m a b := by
      dsimp only [Φ]; field_simp [hlogp.ne']
    rw [hr] at hd; exact hd
  have hab_le: (((a - 1) + (b - 1):ℕ):ℝ) ≤ 4 * (k:ℝ) * A := by
    have hu0: 0 ≤ u := (lt_of_lt_of_le hA_pos hu.1).le
    have h1: (((a - 1) + (b - 1):ℕ):ℝ) ≤ (a:ℝ) + (b:ℝ) := by
      exact_mod_cast (show (a - 1) + (b - 1) ≤ a + b by omega)
    have h2: (a:ℝ) ≤ ((k - m + 1:ℕ):ℝ) * u := Nat.floor_le (by positivity)
    have h3: (b:ℝ) ≤ (m:ℝ) * u := Nat.floor_le (by positivity)
    have hsum: ((k - m + 1:ℕ):ℝ) + (m:ℝ) = (k:ℝ) + 1 := by
      exact_mod_cast (show k - m + 1 + m = k + 1 by omega)
    have hk1_le: (k:ℝ) + 1 ≤ 2 * (k:ℝ) := by
      have hk2r: (2:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk2
      linarith only [hk2r]
    calc (((a - 1) + (b - 1):ℕ):ℝ) ≤ (((k - m + 1:ℕ):ℝ) + (m:ℝ)) * u := by
          linarith only [h1, h2, h3]
      _ = ((k:ℝ) + 1) * u := by rw [hsum]
      _ ≤ (2 * (k:ℝ)) * (2 * A) := mul_le_mul hk1_le hu_le_2A hu0 (by positivity)
      _ = 4 * (k:ℝ) * A := by ring
  have h2kA: 2 * (k:ℝ) * A = (N:ℝ) / R := by
    dsimp only [A]; field_simp [hk_pos.ne', hR_pos.ne']
  have hΦ11_final: Φ m 1 1 ≤ (K_const + 1) + β * (N:ℝ) := by
    have h1: Φ m 1 1 - lam * (N:ℝ) ≤ (K_const + 1) - 2 * (k:ℝ) * A := by
      dsimp only [g] at hgu; linarith only [hΦ11_le, hab_le, hgu]
    have h2: lam - 1 / R ≤ β := by
      dsimp only [lam, β]
      have h42: 1 / (4 * R) ≤ 1 / (2 * R) :=
        one_div_le_one_div_of_le (by positivity) (by linarith only [hR_pos])
      have heq: 1 / (2 * R) = 1 / R - 1 / (2 * R) := by ring
      linarith only [hδ_R, h42, heq]
    have h3 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg N)
    have h4: lam * (N:ℝ) - (N:ℝ) / R = (lam - 1 / R) * (N:ℝ) := by ring
    linarith only [h1, h2kA, h3, h4]
  refine ⟨m, hm1, hmk, (Real.log_le_log_iff hB11_pos
    (mul_pos (Real.rpow_pos_of_pos hp0 _) (Real.rpow_pos_of_pos hp0 _))).mp ?_⟩
  rw [Real.log_mul (Real.rpow_pos_of_pos hp0 _).ne' (Real.rpow_pos_of_pos hp0 _).ne',
    Real.log_rpow hp0, Real.log_rpow hp0]
  have hmul := (div_le_iff₀ hlogp).mp hΦ11_final
  linarith only [hmul, (by ring: ((K_const + 1) + β * (N:ℝ)) * Real.log (p:ℝ) =
    (K_const + 1) * Real.log (p:ℝ) + β * (N:ℝ) * Real.log (p:ℝ))]

end MeasureTheory

namespace MeasureTheory

set_option maxHeartbeats 3200000 in
theorem padicDecouplingConst_step_broad_narrow (p k r N:ℕ) [NeZero p]
    (hr1: 1 ≤ r) (hrk: r < k) (hN: 1 ≤ N) :
    padicDecouplingConst p k N ≤
      padicDecouplingConst p k (N - 1) + (p:ℝ)^2 * padicBilinearConst p k r N 1 1 := by
  set q: ℕ := k * (k + 1)
  set er: ℕ := r * (r + 1)
  have hk: 1 ≤ k := by omega
  have hqpos: 0 < q := Nat.mul_pos hk (Nat.succ_pos k)
  have hq2: (2:ℝ) ≤ (q:ℝ) := by
    have hge2: 2 ≤ q := by
      have := Nat.mul_le_mul hk (show 2 ≤ k + 1 by omega)
      omega
    exact_mod_cast hge2
  have hq1: (1:ℝ) ≤ (q:ℝ) := by linarith only [hq2]
  have her_lt: er < q := Nat.mul_lt_mul'' hrk (Nat.add_lt_add_right hrk 1)
  have her_pos: 0 < er := Nat.mul_pos hr1 (Nat.succ_pos r)
  have hqer_pos: 0 < q - er := Nat.sub_pos_of_lt her_lt
  have hα_pos: (0:ℝ) < (er:ℝ) / (q:ℝ) := by positivity
  have hβ_pos: (0:ℝ) < ((q - er:ℕ):ℝ) / (q:ℝ) := by positivity
  have hαβ: (er:ℝ) / (q:ℝ) + ((q - er:ℕ):ℝ) / (q:ℝ) = 1 := by
    rw [← add_div,← Nat.cast_add, Nat.add_sub_of_le her_lt.le,
      div_self (Nat.cast_ne_zero.mpr hqpos.ne')]
  have hC0: 0 ≤ padicDecouplingConst p k (N - 1) +
      (p:ℝ)^2 * padicBilinearConst p k r N 1 1 :=
    add_nonneg (padicDecouplingConst_nonneg _ _ _)
      (mul_nonneg (sq_nonneg _) (padicBilinearConst_nonneg _ _ _ _ _ _))
  apply padicDecouplingConst_le_of_forall p k N hC0
  intro f
  let G := Fin k → ZMod (p^(k * N))
  have hcardG: (0:ℝ) < (Fintype.card G:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let a: ZMod (p^1) → G → ℝ :=
    fun ξ c ↦ ‖padicExt p k N (padicRestrict p k N 1 ξ f) c‖
  have ha0: ∀ ξ c, 0 ≤ a ξ c := fun _ _ ↦ norm_nonneg _
  let M: G → ℝ := fun c ↦ (∑ ξ: ZMod (p^1), a ξ c^q)^((1:ℝ) / (q:ℝ))
  have hM0: ∀ c, 0 ≤ M c := fun c ↦
    Real.rpow_nonneg (Finset.sum_nonneg fun ξ _ ↦ pow_nonneg (ha0 ξ c) q) _
  let pairs: Finset (ZMod (p^1) × ZMod (p^1)) :=
    Finset.univ.filter (fun z: ZMod (p^1) × ZMod (p^1) ↦ z.1 ≠ z.2)
  let Bterm: (ZMod (p^1) × ZMod (p^1)) → G → ℝ :=
    fun z c ↦ a z.1 c^((er:ℝ) / (q:ℝ)) * a z.2 c^(((q - er:ℕ):ℝ) / (q:ℝ))
  have hBterm0: ∀ z c, 0 ≤ Bterm z c := fun z c ↦
    mul_nonneg (Real.rpow_nonneg (ha0 z.1 c) _) (Real.rpow_nonneg (ha0 z.2 c) _)
  have hpoint: ∀ c: G,
      ‖padicExt p k N f c‖ ≤ M c + ∑ z ∈ pairs, Bterm z c := by
    intro c
    have hsplit: padicExt p k N f c =
        ∑ ξ: ZMod (p^1), padicExt p k N (padicRestrict p k N 1 ξ f) c := by
      have hf_eq: f = fun n ↦ ∑ ξ: ZMod (p^1), padicRestrict p k N 1 ξ f n := by
        ext n; exact (padicRestrict_partition p k N 1 f n).symm
      conv_lhs => rw [hf_eq]
      exact padicExt_sum p k N Finset.univ (fun ξ ↦ padicRestrict p k N 1 ξ f) c
    have htri: ‖padicExt p k N f c‖ ≤ ∑ ξ: ZMod (p^1), a ξ c := by
      rw [hsplit]; exact norm_sum_le _ _
    have hne: (Finset.univ: Finset (ZMod (p^1))).Nonempty := ⟨0, Finset.mem_univ _⟩
    obtain ⟨ξ₀, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun ξ ↦ a ξ c) hne
    have hsum_split: ∑ ξ: ZMod (p^1), a ξ c =
        a ξ₀ c + ∑ ξ ∈ Finset.univ.erase ξ₀, a ξ c :=
      (Finset.add_sum_erase Finset.univ (fun ξ ↦ a ξ c) (Finset.mem_univ ξ₀)).symm
    have hfirst: a ξ₀ c ≤ M c := by
      calc a ξ₀ c = (a ξ₀ c^q)^((1:ℝ) / (q:ℝ)) := by
            rw [← Real.rpow_natCast,← Real.rpow_mul (ha0 ξ₀ c),
              mul_one_div_cancel (Nat.cast_ne_zero.mpr hqpos.ne'), Real.rpow_one]
        _ ≤ M c := Real.rpow_le_rpow (pow_nonneg (ha0 ξ₀ c) q)
            (Finset.single_le_sum (fun ξ _ ↦ pow_nonneg (ha0 ξ c) q) (Finset.mem_univ ξ₀))
            (by positivity)
    have hsecond: ∑ ξ ∈ Finset.univ.erase ξ₀, a ξ c ≤ ∑ z ∈ pairs, Bterm z c := by
      calc ∑ ξ ∈ Finset.univ.erase ξ₀, a ξ c
          ≤ ∑ ξ ∈ Finset.univ.erase ξ₀, Bterm (ξ, ξ₀) c := by
            refine Finset.sum_le_sum fun ξ _ ↦ ?_
            have hle: a ξ c ≤ a ξ₀ c := hmax ξ (Finset.mem_univ ξ)
            calc a ξ c
                = a ξ c^((er:ℝ) / (q:ℝ)) *
                    a ξ c^(((q - er:ℕ):ℝ) / (q:ℝ)) := by
                  by_cases h0: a ξ c = 0
                  · rw [h0, Real.zero_rpow hα_pos.ne', zero_mul]
                  · rw [← Real.rpow_add (lt_of_le_of_ne (ha0 ξ c) (Ne.symm h0)), hαβ,
                      Real.rpow_one]
              _ ≤ a ξ c^((er:ℝ) / (q:ℝ)) *
                    a ξ₀ c^(((q - er:ℕ):ℝ) / (q:ℝ)) :=
                  mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow (ha0 ξ c) hle hβ_pos.le)
                    (Real.rpow_nonneg (ha0 ξ c) _)
        _ ≤ ∑ z ∈ pairs, Bterm z c := by
            have hinj: ∑ ξ ∈ Finset.univ.erase ξ₀, Bterm (ξ, ξ₀) c =
                ∑ z ∈ (Finset.univ.erase ξ₀).image (fun ξ ↦ (ξ, ξ₀)), Bterm z c := by
              rw [Finset.sum_image]
              intro x _ y _ hxy; exact (Prod.mk.inj hxy).1
            rw [hinj]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ ↦ hBterm0 z c)
            intro z hz
            rcases Finset.mem_image.mp hz with ⟨ξ, hξ, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.ne_of_mem_erase hξ⟩
    linarith only [htri, hsum_split, hfirst, hsecond]
  have hLHS_le: avgLpNorm (q:ℝ) (padicExt p k N f) ≤
      ((∑ c: G, (M c + ∑ z ∈ pairs, Bterm z c)^(q:ℝ)) / (Fintype.card G:ℝ)) ^
        ((1:ℝ) / (q:ℝ)) := by
    rw [avgLpNorm_eq]
    refine Real.rpow_le_rpow
      (div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hcardG.le)
      (div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun c _ ↦ Real.rpow_le_rpow (norm_nonneg _) (hpoint c) (by positivity))
        hcardG.le)
      (by positivity)
  let F2: Fin 2 → G → ℝ := fun i c ↦ if i = 0 then M c else ∑ z ∈ pairs, Bterm z c
  have hMink2 :
      ((∑ c: G, (M c + ∑ z ∈ pairs, Bterm z c)^(q:ℝ)) / (Fintype.card G:ℝ)) ^
          ((1:ℝ) / (q:ℝ)) ≤
        ((∑ c: G, M c^(q:ℝ)) / (Fintype.card G:ℝ))^((1:ℝ) / (q:ℝ)) +
        ((∑ c: G, (∑ z ∈ pairs, Bterm z c)^(q:ℝ)) / (Fintype.card G:ℝ)) ^
          ((1:ℝ) / (q:ℝ)) := by
    have hm := avg_minkowski_le (Finset.univ: Finset (Fin 2)) hq1 F2 (fun i _ c ↦ by
      fin_cases i
      · exact hM0 c
      · exact Finset.sum_nonneg fun z _ ↦ hBterm0 z c)
    simpa [F2, Fin.sum_univ_two] using hm
  have hMinkPairs :
      ((∑ c: G, (∑ z ∈ pairs, Bterm z c)^(q:ℝ)) / (Fintype.card G:ℝ)) ^
          ((1:ℝ) / (q:ℝ)) ≤
        ∑ z ∈ pairs, ((∑ c: G, Bterm z c^(q:ℝ)) / (Fintype.card G:ℝ)) ^
          ((1:ℝ) / (q:ℝ)) :=
    avg_minkowski_le pairs hq1 Bterm (fun z _ c ↦ hBterm0 z c)
  have hMain :
      ((∑ c: G, M c^(q:ℝ)) / (Fintype.card G:ℝ))^((1:ℝ) / (q:ℝ)) ≤
        padicDecouplingConst p k (N - 1) * padicFullL2Norm p k N f := by
    have hMq: ∀ c: G, M c^(q:ℝ) = ∑ ξ: ZMod (p^1), a ξ c^q := by
      intro c
      dsimp only [M]
      rw [← Real.rpow_mul (Finset.sum_nonneg fun ξ _ ↦ pow_nonneg (ha0 ξ c) q),
        one_div_mul_cancel (Nat.cast_ne_zero.mpr hqpos.ne'), Real.rpow_one]
    have hswap: (∑ c: G, M c^(q:ℝ)) / (Fintype.card G:ℝ) =
        ∑ ξ: ZMod (p^1),
          avgLpNorm (q:ℝ) (padicExt p k N (padicRestrict p k N 1 ξ f))^q := by
      simp_rw [hMq]
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      rw [avgLpNorm_eq,← Real.rpow_natCast _ q,
        ← Real.rpow_mul (div_nonneg
          (Finset.sum_nonneg fun c _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hcardG.le),
        one_div_mul_cancel (Nat.cast_ne_zero.mpr hqpos.ne'), Real.rpow_one]
      congr 1
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Real.rpow_natCast]
    have hparab: ∑ ξ: ZMod (p^1),
          avgLpNorm (q:ℝ) (padicExt p k N (padicRestrict p k N 1 ξ f))^q ≤
        padicDecouplingConst p k (N - 1)^q *
          ∑ ξ: ZMod (p^1), padicClassL2Norm p k N 1 ξ f^q := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ξ _ ↦ ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (avgLpNorm_nonneg _ _)
        (padicDecoupling_parabolic p k N 1 hk hN ξ f) q
    have hL2q: ∑ ξ: ZMod (p^1), padicClassL2Norm p k N 1 ξ f^q ≤
        padicFullL2Norm p k N f^q := by
      have hq_even: 2 ∣ q := (Nat.even_mul_succ_self k).two_dvd
      have hq_eq: 2 * (q / 2) = q := Nat.mul_div_cancel' hq_even
      have hq2_ge1: 1 ≤ q / 2 := by omega
      have hsum_L2: ∑ ξ: ZMod (p^1), padicClassL2Norm p k N 1 ξ f^2 =
          padicFullL2Norm p k N f^2 := by
        have hpart := padicClassL2Norm_partition p k N 0 1 (Nat.zero_le 1) 0 f
        have hfilt: Finset.univ.filter
            (fun ξ: ZMod (p^1) ↦ ξ.val % p^0 = (0: ZMod (p^0)).val % p^0) =
            Finset.univ := by
          ext ξ; simp [pow_zero, Nat.mod_one]
        rw [hfilt] at hpart
        rw [hpart]
        have h0: padicClassL2Norm p k N 0 0 f = padicFullL2Norm p k N f := by
          rw [← padicFullL2Norm_restrict_eq p k N 0 hk (Nat.zero_le N) 0 f]
          congr 1; ext n; simp [padicRestrict_apply, pow_zero, Nat.mod_one]
        rw [h0]
      calc ∑ ξ: ZMod (p^1), padicClassL2Norm p k N 1 ξ f^q
          = ∑ ξ: ZMod (p^1), (padicClassL2Norm p k N 1 ξ f^2)^(q / 2) := by
            refine Finset.sum_congr rfl fun ξ _ ↦ ?_
            rw [← pow_mul, hq_eq]
        _ ≤ (∑ ξ: ZMod (p^1), padicClassL2Norm p k N 1 ξ f^2)^(q / 2) :=
            finset_sum_pow_le_pow_sum Finset.univ hq2_ge1
              (fun ξ ↦ padicClassL2Norm p k N 1 ξ f^2) (fun _ _ ↦ sq_nonneg _)
        _ = (padicFullL2Norm p k N f^2)^(q / 2) := by rw [hsum_L2]
        _ = padicFullL2Norm p k N f^q := by rw [← pow_mul, hq_eq]
    have hprod: (∑ c: G, M c^(q:ℝ)) / (Fintype.card G:ℝ) ≤
        (padicDecouplingConst p k (N - 1) * padicFullL2Norm p k N f)^q := by
      rw [hswap, mul_pow]
      exact hparab.trans (mul_le_mul_of_nonneg_left hL2q
        (pow_nonneg (padicDecouplingConst_nonneg _ _ _) q))
    calc ((∑ c: G, M c^(q:ℝ)) / (Fintype.card G:ℝ))^((1:ℝ) / (q:ℝ))
        ≤ ((padicDecouplingConst p k (N - 1) * padicFullL2Norm p k N f)^q) ^
            ((1:ℝ) / (q:ℝ)) :=
          Real.rpow_le_rpow
            (div_nonneg (Finset.sum_nonneg fun c _ ↦ Real.rpow_nonneg (hM0 c) _) hcardG.le)
            hprod (by positivity)
      _ = padicDecouplingConst p k (N - 1) * padicFullL2Norm p k N f := by
          rw [← Real.rpow_natCast,
            ← Real.rpow_mul (mul_nonneg (padicDecouplingConst_nonneg _ _ _)
              (padicFullL2Norm_nonneg _ _ _ _)),
            mul_one_div_cancel (Nat.cast_ne_zero.mpr hqpos.ne'), Real.rpow_one]
  have hPair: ∀ z ∈ pairs,
      ((∑ c: G, Bterm z c^(q:ℝ)) / (Fintype.card G:ℝ))^((1:ℝ) / (q:ℝ)) ≤
        padicBilinearConst p k r N 1 1 * padicFullL2Norm p k N f := by
    intro z hz
    have hne: z.1 ≠ z.2 := (Finset.mem_filter.mp hz).2
    have hsep: z.1.val % p ≠ z.2.val % p := by
      intro heq
      have h1: z.1.val < p := by simpa only [pow_one] using ZMod.val_lt z.1
      have h2: z.2.val < p := by simpa only [pow_one] using ZMod.val_lt z.2
      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq
      exact hne (ZMod.val_injective (p^1) heq)
    have hpow: ∀ c: G, Bterm z c^(q:ℝ) = a z.1 c^er * a z.2 c^(q - er) := by
      intro c
      dsimp only [Bterm]
      rw [Real.mul_rpow (Real.rpow_nonneg (ha0 z.1 c) _) (Real.rpow_nonneg (ha0 z.2 c) _),
        ← Real.rpow_mul (ha0 z.1 c),← Real.rpow_mul (ha0 z.2 c),
        div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hqpos.ne'),
        div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hqpos.ne'),
        Real.rpow_natCast, Real.rpow_natCast]
    simp_rw [hpow]
    have hbil := padicBilinear_le_padicBilinearConst p k r N 1 1 hr1 hrk hN hN f z.1 z.2 hsep
    have hL1 := padicClassL2Norm_le_full p k N 1 z.1 f
    have hL2 := padicClassL2Norm_le_full p k N 1 z.2 f
    have hfull0 := padicFullL2Norm_nonneg p k N f
    calc ((∑ c: G, a z.1 c^er * a z.2 c^(q - er)) / (Fintype.card G:ℝ)) ^
            ((1:ℝ) / (q:ℝ))
        ≤ padicBilinearConst p k r N 1 1 *
            padicClassL2Norm p k N 1 z.1 f^((er:ℝ) / (q:ℝ)) *
            padicClassL2Norm p k N 1 z.2 f^(((q - er:ℕ):ℝ) / (q:ℝ)) := hbil
      _ ≤ padicBilinearConst p k r N 1 1 *
            padicFullL2Norm p k N f^((er:ℝ) / (q:ℝ)) *
            padicFullL2Norm p k N f^(((q - er:ℕ):ℝ) / (q:ℝ)) := by
          have hL1p := Real.rpow_le_rpow (padicClassL2Norm_nonneg _ _ _ _ _ _) hL1 hα_pos.le
          have hL2p := Real.rpow_le_rpow (padicClassL2Norm_nonneg _ _ _ _ _ _) hL2 hβ_pos.le
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left hL1p (padicBilinearConst_nonneg _ _ _ _ _ _))
            hL2p
            (Real.rpow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _)
            (mul_nonneg (padicBilinearConst_nonneg _ _ _ _ _ _) (Real.rpow_nonneg hfull0 _))
      _ = padicBilinearConst p k r N 1 1 * padicFullL2Norm p k N f := by
          rw [mul_assoc]
          congr 1
          by_cases h0: padicFullL2Norm p k N f = 0
          · rw [h0, Real.zero_rpow hα_pos.ne', zero_mul]
          · rw [← Real.rpow_add (lt_of_le_of_ne hfull0 (Ne.symm h0)), hαβ, Real.rpow_one]
  have hPairSum: ∑ z ∈ pairs,
        ((∑ c: G, Bterm z c^(q:ℝ)) / (Fintype.card G:ℝ))^((1:ℝ) / (q:ℝ)) ≤
      (p:ℝ)^2 * padicBilinearConst p k r N 1 1 * padicFullL2Norm p k N f := by
    have hcard_le: (pairs.card:ℝ) ≤ (p:ℝ)^2 := by
      have h1: pairs.card ≤ (Finset.univ: Finset (ZMod (p^1) × ZMod (p^1))).card :=
        Finset.card_filter_le _ _
      have h2: (Finset.univ: Finset (ZMod (p^1) × ZMod (p^1))).card = p^2 := by
        rw [Finset.card_univ, Fintype.card_prod, ZMod.card, pow_one, sq]
      exact_mod_cast h1.trans_eq h2
    calc ∑ z ∈ pairs,
          ((∑ c: G, Bterm z c^(q:ℝ)) / (Fintype.card G:ℝ))^((1:ℝ) / (q:ℝ))
        ≤ ∑ _z ∈ pairs, padicBilinearConst p k r N 1 1 * padicFullL2Norm p k N f :=
          Finset.sum_le_sum hPair
      _ = (pairs.card:ℝ) * (padicBilinearConst p k r N 1 1 * padicFullL2Norm p k N f) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (p:ℝ)^2 * (padicBilinearConst p k r N 1 1 * padicFullL2Norm p k N f) :=
          mul_le_mul_of_nonneg_right hcard_le
            (mul_nonneg (padicBilinearConst_nonneg _ _ _ _ _ _) (padicFullL2Norm_nonneg _ _ _ _))
      _ = (p:ℝ)^2 * padicBilinearConst p k r N 1 1 * padicFullL2Norm p k N f := by ring
  calc avgLpNorm (q:ℝ) (padicExt p k N f)
      ≤ ((∑ c: G, M c^(q:ℝ)) / (Fintype.card G:ℝ))^((1:ℝ) / (q:ℝ)) +
          ∑ z ∈ pairs, ((∑ c: G, Bterm z c^(q:ℝ)) / (Fintype.card G:ℝ)) ^
            ((1:ℝ) / (q:ℝ)) := hLHS_le.trans (hMink2.trans (add_le_add le_rfl hMinkPairs))
    _ ≤ padicDecouplingConst p k (N - 1) * padicFullL2Norm p k N f +
          (p:ℝ)^2 * padicBilinearConst p k r N 1 1 * padicFullL2Norm p k N f :=
        add_le_add hMain hPairSum
    _ = (padicDecouplingConst p k (N - 1) + (p:ℝ)^2 * padicBilinearConst p k r N 1 1) *
          padicFullL2Norm p k N f := by ring

set_option maxHeartbeats 3200000 in
theorem padicDecouplingConst_bound (p k:ℕ) [NeZero p] (hp: p.Prime)
    (hk: 1 ≤ k) (hkp: k < p) {ε: ℝ} (hε: 0 < ε) :
    ∃ C: ℝ, 0 < C ∧
      ∀ N: ℕ, padicDecouplingConst p k N ≤ C * (p:ℝ)^(ε * (N:ℝ)) := by
  induction k using Nat.strong_induction_on generalizing ε with
  | h k ih =>
    have hp1: (1:ℝ) < (p:ℝ) := by exact_mod_cast hp.one_lt
    have hp0: (0:ℝ) < (p:ℝ) := lt_trans zero_lt_one hp1
    have hlogp: 0 < Real.log (p:ℝ) := Real.log_pos hp1
    by_cases hk1: k = 1
    · subst hk1
      refine ⟨1, zero_lt_one, fun N ↦ ?_⟩
      rw [one_mul]
      exact (padicDecouplingConst_deg_one p N).trans
        (Real.one_le_rpow hp1.le (mul_nonneg hε.le (Nat.cast_nonneg N)))
    have hk2: 2 ≤ k := by omega
    have hk_pos: (0:ℝ) < (k:ℝ) := Nat.cast_pos.mpr (by omega)
    let S: Set ℝ :=
      { α: ℝ | ∃ C: ℝ, 0 < C ∧ ∀ N: ℕ,
          padicDecouplingConst p k N ≤ C * (p:ℝ)^(α * (N:ℝ)) }
    have hS_ne: S.Nonempty := by
      refine ⟨1 / 2, 1, zero_lt_one, fun N ↦ ?_⟩
      rw [one_mul, show (1 / 2:ℝ) * (N:ℝ) = (N:ℝ) / 2 by ring]
      exact padicDecouplingConst_le_pow_half p k N hk
    have hS_nonneg: ∀ α ∈ S, 0 ≤ α := by
      intro α hα
      by_contra hlt
      push Not at hlt
      rcases hα with ⟨C, _, hC⟩
      have hpos: 0 < (-α) * Real.log (p:ℝ) := mul_pos (neg_pos.mpr hlt) hlogp
      obtain ⟨N, hN⟩ := exists_nat_gt (C / ((-α) * Real.log (p:ℝ)))
      have h1 := one_le_padicDecouplingConst p k N hk
      have h2 := hC N
      have hexp: C < (p:ℝ)^((-α) * (N:ℝ)) := by
        have hmul: C < (N:ℝ) * ((-α) * Real.log (p:ℝ)) := (div_lt_iff₀ hpos).mp hN
        have heq: (p:ℝ)^((-α) * (N:ℝ)) =
            Real.exp ((N:ℝ) * ((-α) * Real.log (p:ℝ))) := by
          rw [Real.rpow_def_of_pos hp0]; congr 1; ring
        rw [heq]
        linarith only [hmul, Real.add_one_le_exp ((N:ℝ) * ((-α) * Real.log (p:ℝ)))]
      have h3: C * (p:ℝ)^(α * (N:ℝ)) < 1 := by
        have hinv: (p:ℝ)^(α * (N:ℝ)) = ((p:ℝ)^((-α) * (N:ℝ)))⁻¹ := by
          rw [← Real.rpow_neg hp0.le]; congr 1; ring
        rw [hinv,← div_eq_mul_inv, div_lt_one (Real.rpow_pos_of_pos hp0 _)]
        exact hexp
      linarith only [h1, h2, h3]
    have hS_bdd: BddBelow S := ⟨0, hS_nonneg⟩
    set α₀: ℝ := sInf S
    have hα₀_nonneg: 0 ≤ α₀ := le_csInf hS_ne hS_nonneg
    have hα₀_zero: α₀ = 0 := by
      by_contra hne
      have hα₀_pos: 0 < α₀ := lt_of_le_of_ne hα₀_nonneg (Ne.symm hne)
      let Hk: ℝ := ∑ r ∈ Finset.Icc 1 (k - 1), (1:ℝ) / (r:ℝ)
      have hHk_pos: 0 < Hk := by
        have h1mem: 1 ∈ Finset.Icc 1 (k - 1) := Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩
        have hterm: (1:ℝ) / ((1:ℕ):ℝ) ≤ Hk :=
          Finset.single_le_sum (f := fun r: ℕ ↦ (1:ℝ) / (r:ℝ))
            (fun r _ ↦ by positivity) h1mem
        have hle: (1:ℝ) ≤ Hk := by simpa using hterm
        linarith only [hle]
      let R: ℝ := Real.exp (12 * (k:ℝ) / α₀)
      have hR_gt1: 1 < R := Real.one_lt_exp_iff.mpr (by positivity)
      have hR_pos: 0 < R := lt_trans zero_lt_one hR_gt1
      have hR_large: 12 * (k:ℝ) / α₀ < R := by
        linarith only [Real.add_one_le_exp (12 * (k:ℝ) / α₀)]
      let δ: ℝ := min (α₀ / (16 * (k:ℝ) * Hk)) (1 / (4 * R))
      have hδ_pos: 0 < δ := lt_min (by positivity) (by positivity)
      have hδ_Hk: 8 * (k:ℝ) * Hk * δ ≤ α₀ / 2 := by
        have h1: δ ≤ α₀ / (16 * (k:ℝ) * Hk) := min_le_left _ _
        have hden: 0 < 16 * (k:ℝ) * Hk := by positivity
        have h2 := (le_div_iff₀ hden).mp h1
        have heq: δ * (16 * (k:ℝ) * Hk) = 2 * (8 * (k:ℝ) * Hk * δ) := by ring
        linarith only [h2, heq]
      have hδ_R: δ ≤ 1 / (4 * R) := min_le_right _ _
      obtain ⟨α₁, hα₁S, hα₁_lt⟩ := Real.lt_sInf_add_pos hS_ne hδ_pos
      rcases hα₁S with ⟨C₁', _, hC₁'⟩
      let C₁: ℝ := max 1 C₁'
      have hC₁_ge1: 1 ≤ C₁ := le_max_left _ _
      have hD_k_bound: ∀ M: ℕ,
          padicDecouplingConst p k M ≤ C₁ * (p:ℝ)^((α₀ + δ) * (M:ℝ)) := by
        intro M
        calc padicDecouplingConst p k M
            ≤ C₁' * (p:ℝ)^(α₁ * (M:ℝ)) := hC₁' M
          _ ≤ C₁ * (p:ℝ)^((α₀ + δ) * (M:ℝ)) :=
              mul_le_mul (le_max_right _ _)
                (Real.rpow_le_rpow_of_exponent_le hp1.le
                  (mul_le_mul_of_nonneg_right hα₁_lt.le (Nat.cast_nonneg M)))
                (Real.rpow_nonneg hp0.le _) (by linarith only [hC₁_ge1])
      have hC_low_exists: ∃ C_low: ℝ, 1 ≤ C_low ∧
          ∀ r: ℕ, 1 ≤ r → r < k → ∀ M: ℕ,
            padicDecouplingConst p r M ≤ C_low * (p:ℝ)^(δ * (M:ℝ)) := by
        let C_of: ℕ → ℝ := fun r ↦
          if h: 1 ≤ r ∧ r < k then
            max 1 (Classical.choose (ih r h.2 h.1 (lt_trans h.2 hkp) hδ_pos))
          else 1
        refine ⟨1 + ∑ r ∈ Finset.Icc 1 (k - 1), C_of r, ?_, ?_⟩
        · have hnonneg: 0 ≤ ∑ r ∈ Finset.Icc 1 (k - 1), C_of r :=
            Finset.sum_nonneg fun r _ ↦ by
              dsimp only [C_of]
              split_ifs
              · exact le_trans zero_le_one (le_max_left _ _)
              · exact zero_le_one
          linarith only [hnonneg]
        · intro r hr1 hrk M
          have hmem: r ∈ Finset.Icc 1 (k - 1) := Finset.mem_Icc.mpr ⟨hr1,by omega⟩
          have hspec := Classical.choose_spec (ih r hrk hr1 (lt_trans hrk hkp) hδ_pos)
          have hle_Cof :
              Classical.choose (ih r hrk hr1 (lt_trans hrk hkp) hδ_pos) ≤ C_of r := by
            have hcond: 1 ≤ r ∧ r < k := ⟨hr1, hrk⟩
            simp only [C_of, hcond]
            exact le_max_right _ _
          have hCof_le: C_of r ≤ 1 + ∑ s ∈ Finset.Icc 1 (k - 1), C_of s := by
            have h1 := Finset.single_le_sum (f := C_of) (fun s _ ↦ by
              dsimp only [C_of]
              split_ifs
              · exact le_trans zero_le_one (le_max_left _ _)
              · exact zero_le_one) hmem
            linarith only [h1]
          exact (hspec.2 M).trans (mul_le_mul_of_nonneg_right (hle_Cof.trans hCof_le)
            (Real.rpow_nonneg hp0.le _))
      obtain ⟨C_low, hC_low_ge1, hD_low⟩ := hC_low_exists
      let K_const: ℝ :=
        2 * (Real.log C₁ / Real.log (p:ℝ)) + (α₀ + δ) +
          2 * Hk * (6 * (k:ℝ) * (Real.log C_low / Real.log (p:ℝ)) + ((k:ℝ) + 2))
      let N₀: ℕ := ⌈8 * (k:ℝ) * (k:ℝ) * R⌉₊ + 1
      let β: ℝ := α₀ - 1 / (2 * R)
      have hβ_pos: 0 < β := by
        have h1: 1 / (2 * R) < α₀ / (24 * (k:ℝ)) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          have hmul := (div_lt_iff₀ hα₀_pos).mp hR_large
          linarith only [hmul]
        have h2: α₀ / (24 * (k:ℝ)) ≤ α₀ / 2 := by
          refine div_le_div_of_nonneg_left hα₀_pos.le (by norm_num) ?_
          have hk2': (2:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk2
          linarith only [hk2']
        dsimp only [β]; linarith only [h1, h2, hα₀_pos]
      have hstep_N: ∀ N: ℕ, N₀ ≤ N →
          ∃ m: ℕ, 1 ≤ m ∧ m < k ∧
            padicBilinearConst p k m N 1 1 ≤
              (p:ℝ)^(K_const + 1) * (p:ℝ)^(β * (N:ℝ)) := by
        intro N hN
        have hN_ge: 8 * (k:ℝ) * (k:ℝ) * R ≤ (N:ℝ) := by
          have hceil :
              8 * (k:ℝ) * (k:ℝ) * R ≤ (⌈8 * (k:ℝ) * (k:ℝ) * R⌉₊:ℝ) :=
            Nat.le_ceil _
          have hleN: (⌈8 * (k:ℝ) * (k:ℝ) * R⌉₊:ℝ) ≤ (N:ℝ) := by
            exact_mod_cast (show ⌈8 * (k:ℝ) * (k:ℝ) * R⌉₊ ≤ N by omega)
          exact hceil.trans hleN
        exact padicBilinearConst_contraction_step p k N hp hk2 hkp hα₀_pos hδ_pos
          hC₁_ge1 hC_low_ge1 hδ_Hk hδ_R hN_ge hD_k_bound hD_low
      let K₂: ℝ := (p:ℝ)^2 * (p:ℝ)^(K_const + 1)
      have hK₂_pos: 0 < K₂ := mul_pos (pow_pos hp0 2) (Real.rpow_pos_of_pos hp0 _)
      have hrec_all: ∀ N: ℕ,
          padicDecouplingConst p k N ≤
            (p:ℝ)^((N₀:ℝ) / 2) + K₂ * (N:ℝ) * (p:ℝ)^(β * (N:ℝ)) := by
        intro N
        induction N with
        | zero =>
          have h0 := padicDecouplingConst_le_pow_half p k 0 hk
          have h1: (p:ℝ)^((0:ℝ) / 2) ≤ (p:ℝ)^((N₀:ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_le hp1.le
              (div_le_div_of_nonneg_right (Nat.cast_nonneg N₀) zero_le_two)
          simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero] at h0 ⊢
          exact h0.trans h1
        | succ N ihN =>
          by_cases hle: N + 1 ≤ N₀
          · have h1 := padicDecouplingConst_le_pow_half p k (N + 1) hk
            have h2: (p:ℝ)^(((N + 1:ℕ):ℝ) / 2) ≤ (p:ℝ)^((N₀:ℝ) / 2) :=
              Real.rpow_le_rpow_of_exponent_le hp1.le (by
                have hcast: ((N + 1:ℕ):ℝ) ≤ (N₀:ℝ) := by exact_mod_cast hle
                linarith only [hcast])
            have h3 :
                0 ≤ K₂ * ((N + 1:ℕ):ℝ) * (p:ℝ)^(β * ((N + 1:ℕ):ℝ)) := by
              positivity
            linarith only [h1, h2, h3]
          · push Not at hle
            obtain ⟨m, hm1, hmk, hBm⟩ := hstep_N (N + 1) hle.le
            have hbn := padicDecouplingConst_step_broad_narrow p k m (N + 1) hm1 hmk
              (Nat.succ_pos N)
            rw [Nat.add_sub_cancel] at hbn
            have hpow_mono :
                (p:ℝ)^(β * (N:ℝ)) ≤ (p:ℝ)^(β * ((N + 1:ℕ):ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hp1.le
                (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ N) hβ_pos.le)
            have hBm': (p:ℝ)^2 * padicBilinearConst p k m (N + 1) 1 1 ≤
                K₂ * (p:ℝ)^(β * ((N + 1:ℕ):ℝ)) := by
              calc (p:ℝ)^2 * padicBilinearConst p k m (N + 1) 1 1
                  ≤ (p:ℝ)^2 * ((p:ℝ)^(K_const + 1) *
                      (p:ℝ)^(β * ((N + 1:ℕ):ℝ))) :=
                    mul_le_mul_of_nonneg_left hBm (sq_nonneg _)
                _ = K₂ * (p:ℝ)^(β * ((N + 1:ℕ):ℝ)) := by dsimp only [K₂]; ring
            have hN_cast: ((N + 1:ℕ):ℝ) = (N:ℝ) + 1 := by push_cast; ring
            have hmul_le: K₂ * (N:ℝ) * (p:ℝ)^(β * (N:ℝ)) ≤
                K₂ * (N:ℝ) * (p:ℝ)^(β * ((N + 1:ℕ):ℝ)) :=
              mul_le_mul_of_nonneg_left hpow_mono (mul_nonneg hK₂_pos.le (Nat.cast_nonneg N))
            have hsum_eq: K₂ * (N:ℝ) * (p:ℝ)^(β * ((N + 1:ℕ):ℝ)) +
                K₂ * (p:ℝ)^(β * ((N + 1:ℕ):ℝ)) =
                K₂ * ((N + 1:ℕ):ℝ) * (p:ℝ)^(β * ((N + 1:ℕ):ℝ)) := by
              rw [hN_cast]; ring
            linarith only [hbn, ihN, hBm', hmul_le, hsum_eq]
      let η: ℝ := 1 / (4 * R)
      have hη_pos: 0 < η := by positivity
      let β₁: ℝ := β + η
      have hβ₁_lt: β₁ < α₀ := by
        dsimp only [β₁, β, η]
        have h4: (1:ℝ) / (4 * R) < 1 / (2 * R) :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith only [hR_pos])
        linarith only [h4]
      have hβ₁_mem: β₁ ∈ S := by
        refine ⟨(p:ℝ)^((N₀:ℝ) / 2) + K₂ / (η * Real.log (p:ℝ)),by positivity,
          fun N ↦ ?_⟩
        have hN_abs :
            (N:ℝ) ≤ (1 / (η * Real.log (p:ℝ))) * (p:ℝ)^(η * (N:ℝ)) := by
          have hexp: η * Real.log (p:ℝ) * (N:ℝ) ≤ (p:ℝ)^(η * (N:ℝ)) := by
            have heq: (p:ℝ)^(η * (N:ℝ)) =
                Real.exp (η * Real.log (p:ℝ) * (N:ℝ)) := by
              rw [Real.rpow_def_of_pos hp0]; congr 1; ring
            rw [heq]
            linarith only [Real.add_one_le_exp (η * Real.log (p:ℝ) * (N:ℝ))]
          have hpos: 0 < η * Real.log (p:ℝ) := mul_pos hη_pos hlogp
          calc (N:ℝ)
              = (1 / (η * Real.log (p:ℝ))) * (η * Real.log (p:ℝ) * (N:ℝ)) := by
                field_simp [hpos.ne']
            _ ≤ (1 / (η * Real.log (p:ℝ))) * (p:ℝ)^(η * (N:ℝ)) :=
                mul_le_mul_of_nonneg_left hexp (by positivity)
        have hpow_ge1: (1:ℝ) ≤ (p:ℝ)^(β₁ * (N:ℝ)) :=
          Real.one_le_rpow hp1.le
            (mul_nonneg (by dsimp only [β₁]; linarith only [hβ_pos, hη_pos])
              (Nat.cast_nonneg N))
        have hpow_add: (p:ℝ)^(η * (N:ℝ)) * (p:ℝ)^(β * (N:ℝ)) =
            (p:ℝ)^(β₁ * (N:ℝ)) := by
          rw [← Real.rpow_add hp0]; congr 1; dsimp only [β₁]; ring
        calc padicDecouplingConst p k N
            ≤ (p:ℝ)^((N₀:ℝ) / 2) + K₂ * (N:ℝ) * (p:ℝ)^(β * (N:ℝ)) :=
              hrec_all N
          _ ≤ (p:ℝ)^((N₀:ℝ) / 2) * (p:ℝ)^(β₁ * (N:ℝ)) +
              K₂ * ((1 / (η * Real.log (p:ℝ))) * (p:ℝ)^(η * (N:ℝ))) *
                (p:ℝ)^(β * (N:ℝ)) :=
              add_le_add
                (le_mul_of_one_le_right (Real.rpow_nonneg hp0.le _) hpow_ge1)
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hN_abs hK₂_pos.le) (Real.rpow_nonneg hp0.le _))
          _ = ((p:ℝ)^((N₀:ℝ) / 2) + K₂ / (η * Real.log (p:ℝ))) *
                (p:ℝ)^(β₁ * (N:ℝ)) := by
              have hterm2 :
                  K₂ * ((1 / (η * Real.log (p:ℝ))) * (p:ℝ)^(η * (N:ℝ))) *
                    (p:ℝ)^(β * (N:ℝ)) =
                    (K₂ / (η * Real.log (p:ℝ))) * (p:ℝ)^(β₁ * (N:ℝ)) := by
                rw [← hpow_add]; ring
              rw [hterm2]; ring
      have hcontra: α₀ ≤ β₁ := csInf_le hS_bdd hβ₁_mem
      linarith only [hβ₁_lt, hcontra]
    obtain ⟨α, hαS, hα_lt⟩ := Real.lt_sInf_add_pos hS_ne hε
    change α < α₀ + ε at hα_lt
    rw [hα₀_zero, zero_add] at hα_lt
    rcases hαS with ⟨C, hCpos, hC⟩
    refine ⟨C, hCpos, fun N ↦ (hC N).trans ?_⟩
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hp1.le
        (mul_le_mul_of_nonneg_right hα_lt.le (Nat.cast_nonneg N)))
      hCpos.le

set_option maxHeartbeats 3200000 in
theorem vinogradovPowerSumCount_le_padicDecoupling (p k N:ℕ) [NeZero p]
    (hp: p.Prime) (hk2: 2 ≤ k) (hkp: k < p) :
    ((Finset.univ.filter fun xy: (Fin (k * (k + 1) / 2) → Fin (p^N)) ×
        (Fin (k * (k + 1) / 2) → Fin (p^N)) ↦
      ∀ j: Fin k,
        ∑ i: Fin (k * (k + 1) / 2), ((xy.1 i:ℕ) + 1)^((j:ℕ) + 1) =
          ∑ i: Fin (k * (k + 1) / 2), ((xy.2 i:ℕ) + 1)^((j:ℕ) + 1)).card:ℝ) ≤
      padicDecouplingConst p k (N + 1)^(k * (k + 1)) *
        ((p^N:ℕ):ℝ)^(k * (k + 1) / 2) := by
  set s₀: ℕ := k * (k + 1) / 2
  set q: ℕ := k * (k + 1)
  set M: ℕ := p^N
  let Q: ℕ := p^(k * (N + 1))
  have hk: 1 ≤ k := by omega
  have h2s₀: 2 * s₀ = q := Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
  have hqpos: 0 < q := Nat.mul_pos hk (Nat.succ_pos k)
  have hp_pos: 0 < p := hp.pos
  have hM_pos: 1 ≤ M := Nat.one_le_pow N p hp_pos
  have hM_lt_pN1: M < p^(N + 1) := by
    dsimp only [M]; rw [pow_succ]; exact lt_mul_of_one_lt_right (pow_pos hp_pos N) hp.one_lt
  have hpN1_le_Q: p^(N + 1) ≤ Q :=
    Nat.pow_le_pow_right hp_pos (Nat.le_mul_of_pos_left (N + 1) hk)
  have hM_lt_Q: M < Q := lt_of_lt_of_le hM_lt_pN1 hpN1_le_Q
  have hsum_lt_Q: ∀ (x: Fin s₀ → Fin M) (j: Fin k),
      ∑ i: Fin s₀, ((x i:ℕ) + 1)^((j:ℕ) + 1) < Q := by
    intro x j
    have hterm: ∀ i: Fin s₀, ((x i:ℕ) + 1)^((j:ℕ) + 1) ≤ M^k := by
      intro i
      have h1: (x i:ℕ) + 1 ≤ M := (x i).isLt
      have h2: (j:ℕ) + 1 ≤ k := j.isLt
      calc ((x i:ℕ) + 1)^((j:ℕ) + 1) ≤ M^((j:ℕ) + 1) := Nat.pow_le_pow_left h1 _
        _ ≤ M^k := Nat.pow_le_pow_right hM_pos h2
    have hsum_le: ∑ i: Fin s₀, ((x i:ℕ) + 1)^((j:ℕ) + 1) ≤ s₀ * M^k := by
      calc ∑ i: Fin s₀, ((x i:ℕ) + 1)^((j:ℕ) + 1)
          ≤ ∑ _i: Fin s₀, M^k := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = s₀ * M^k := by simp
    have hs₀_lt: s₀ < p^k := by
      have h1: 2 * s₀ ≤ 2 * (k * k) := by
        calc 2 * s₀ = q := h2s₀
          _ ≤ k * (2 * k) := Nat.mul_le_mul_left k (by omega)
          _ = 2 * (k * k) := by ring
      have h2: k * k < p * p := Nat.mul_lt_mul'' hkp hkp
      have h3: p * p ≤ p^k := by rw [← sq]; exact Nat.pow_le_pow_right hp_pos hk2
      omega
    have hMk_eq: M^k = p^(k * N) := by dsimp only [M]; rw [← pow_mul, mul_comm]
    calc ∑ i: Fin s₀, ((x i:ℕ) + 1)^((j:ℕ) + 1)
        ≤ s₀ * p^(k * N) := by rwa [← hMk_eq]
      _ < p^k * p^(k * N) := Nat.mul_lt_mul_of_pos_right hs₀_lt (pow_pos hp_pos _)
      _ = Q := by dsimp only [Q]; rw [← pow_add, mul_add, mul_one, add_comm]
  let f: ZMod Q → ℂ := fun n ↦ if 1 ≤ n.val ∧ n.val ≤ M then 1 else 0
  have hext_eq: ∀ c: Fin k → ZMod Q,
      padicExt p k (N + 1) f c =
        ∑ x: Fin M,
          zmodChar Q (∑ j: Fin k, c j * (((x:ℕ) + 1:ℕ): ZMod Q)^((j:ℕ) + 1)) := by
    intro c
    rw [padicExt_apply]
    have hfilt :
        ∑ n: ZMod Q, f n * zmodChar Q (∑ j: Fin k, c j * n^((j:ℕ) + 1)) =
        ∑ n ∈ Finset.univ.filter (fun n: ZMod Q ↦ 1 ≤ n.val ∧ n.val ≤ M),
          zmodChar Q (∑ j: Fin k, c j * n^((j:ℕ) + 1)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp only [f]; split_ifs <;> simp
    rw [hfilt]
    refine (Finset.sum_nbij (fun x: Fin M ↦ (((x:ℕ) + 1:ℕ): ZMod Q)) ?_ ?_ ?_ ?_).symm
    · intro x _
      have hlt: (x:ℕ) + 1 < Q := lt_of_le_of_lt x.isLt hM_lt_Q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        ZMod.val_natCast_of_lt hlt]
      exact ⟨Nat.succ_pos _, x.isLt⟩
    · intro x₁ _ x₂ _ h
      have hlt1: (x₁:ℕ) + 1 < Q := lt_of_le_of_lt x₁.isLt hM_lt_Q
      have hlt2: (x₂:ℕ) + 1 < Q := lt_of_le_of_lt x₂.isLt hM_lt_Q
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
      exact Fin.ext (by omega)
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hn
      refine ⟨⟨n.val - 1,by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
      simp only [Nat.sub_add_cancel hn.1, ZMod.natCast_zmod_val]
    · intro _ _; rfl
  let S_nat: (Fin s₀ → Fin M) → Fin k → ℕ :=
    fun x j ↦ ∑ i: Fin s₀, ((x i:ℕ) + 1)^((j:ℕ) + 1)
  have hmoment_complex :
      ((∑ c: Fin k → ZMod Q, ‖padicExt p k (N + 1) f c‖^q:ℝ):ℂ) =
        ((Fintype.card (Fin k → ZMod Q):ℕ):ℂ) *
          (((Finset.univ.filter fun xy: (Fin s₀ → Fin M) × (Fin s₀ → Fin M) ↦
            ∀ j: Fin k, S_nat xy.1 j = S_nat xy.2 j).card:ℕ):ℂ) := by
    have hpow_expand: ∀ c: Fin k → ZMod Q,
        ((‖padicExt p k (N + 1) f c‖^q:ℝ):ℂ) =
          ∑ xy: (Fin s₀ → Fin M) × (Fin s₀ → Fin M),
            zmodChar Q (∑ j: Fin k, c j * (((S_nat xy.1 j:ℕ): ZMod Q) -
              ((S_nat xy.2 j:ℕ): ZMod Q))) := by
      intro c
      have h1: ((‖padicExt p k (N + 1) f c‖^q:ℝ):ℂ) =
          padicExt p k (N + 1) f c^s₀ *
            (starRingEnd ℂ (padicExt p k (N + 1) f c))^s₀ := by
        rw [← h2s₀, pow_mul, Complex.ofReal_pow, Complex.ofReal_pow,← Complex.mul_conj', mul_pow]
      have h2: padicExt p k (N + 1) f c^s₀ =
          ∑ x: Fin s₀ → Fin M,
            zmodChar Q (∑ j: Fin k, c j * ((S_nat x j:ℕ): ZMod Q)) := by
        rw [hext_eq c, Fintype.sum_pow]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← zmodChar_sum Q]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.mul_sum]
        congr 1
        dsimp only [S_nat]; push_cast; rfl
      have h3: (starRingEnd ℂ (padicExt p k (N + 1) f c))^s₀ =
          ∑ y: Fin s₀ → Fin M,
            zmodChar Q (-(∑ j: Fin k, c j * ((S_nat y j:ℕ): ZMod Q))) := by
        rw [← map_pow, h2, map_sum]
        refine Finset.sum_congr rfl fun y _ ↦ (zmodChar_neg Q _).symm
      rw [h1, h2, h3, Finset.sum_mul_sum,← Fintype.sum_prod_type']
      refine Finset.sum_congr rfl fun xy _ ↦ ?_
      rw [← zmodChar_add Q]
      congr 1
      rw [← sub_eq_add_neg,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [Complex.ofReal_sum]
    simp_rw [hpow_expand]
    rw [Finset.sum_comm]
    have hinner: ∀ xy: (Fin s₀ → Fin M) × (Fin s₀ → Fin M),
        ∑ c: Fin k → ZMod Q,
            zmodChar Q (∑ j: Fin k, c j * (((S_nat xy.1 j:ℕ): ZMod Q) -
              ((S_nat xy.2 j:ℕ): ZMod Q))) =
          if ∀ j: Fin k, S_nat xy.1 j = S_nat xy.2 j then
            ((Fintype.card (Fin k → ZMod Q):ℕ):ℂ) else 0 := by
      intro xy
      have hprod :
          ∑ c: Fin k → ZMod Q,
              zmodChar Q (∑ j: Fin k, c j * (((S_nat xy.1 j:ℕ): ZMod Q) -
                ((S_nat xy.2 j:ℕ): ZMod Q))) =
            ∏ j: Fin k, ∑ t: ZMod Q,
              zmodChar Q
                ((((S_nat xy.1 j:ℕ): ZMod Q) - ((S_nat xy.2 j:ℕ): ZMod Q)) * t) := by
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [zmodChar_sum Q]
        refine Finset.prod_congr rfl fun j _ ↦ by congr 1; ring
      rw [hprod]
      simp_rw [sum_zmodChar_mul Q]
      have hcard_eq: ((Fintype.card (Fin k → ZMod Q):ℕ):ℂ) = (Q:ℂ)^k := by
        rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow]
      rw [hcard_eq]
      by_cases hall: ∀ j: Fin k, S_nat xy.1 j = S_nat xy.2 j
      · simp only [hall, implies_true, ↓reduceIte, sub_self, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
      · simp only [hall, ↓reduceIte]
        push Not at hall
        obtain ⟨j, hj⟩ := hall
        have hne: ((S_nat xy.1 j:ℕ): ZMod Q) - ((S_nat xy.2 j:ℕ): ZMod Q) ≠ 0 := by
          intro h0
          have heq := sub_eq_zero.mp h0
          have hv := congrArg ZMod.val heq
          rw [ZMod.val_natCast_of_lt (hsum_lt_Q xy.1 j),
            ZMod.val_natCast_of_lt (hsum_lt_Q xy.2 j)] at hv
          exact hj hv
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hne])
    simp_rw [hinner]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have havg_pow: avgLpNorm (q:ℝ) (padicExt p k (N + 1) f)^q =
      ((Finset.univ.filter fun xy: (Fin s₀ → Fin M) × (Fin s₀ → Fin M) ↦
        ∀ j: Fin k, S_nat xy.1 j = S_nat xy.2 j).card:ℝ) := by
    have hcard_pos: (0:ℝ) < (Fintype.card (Fin k → ZMod Q):ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hreal: (∑ c: Fin k → ZMod Q, ‖padicExt p k (N + 1) f c‖^q) =
        (Fintype.card (Fin k → ZMod Q):ℝ) *
          ((Finset.univ.filter fun xy: (Fin s₀ → Fin M) × (Fin s₀ → Fin M) ↦
            ∀ j: Fin k, S_nat xy.1 j = S_nat xy.2 j).card:ℝ) := by
      exact_mod_cast hmoment_complex
    rw [avgLpNorm_eq,← Real.rpow_natCast _ q,
      ← Real.rpow_mul (div_nonneg
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hcard_pos.le),
      one_div_mul_cancel (Nat.cast_ne_zero.mpr hqpos.ne'), Real.rpow_one]
    simp_rw [Real.rpow_natCast]
    rw [hreal, mul_div_cancel_left₀ _ hcard_pos.ne']
  have hL2_sq: padicFullL2Norm p k (N + 1) f^2 = (M:ℝ) := by
    rw [padicFullL2Norm_sq]
    have hterm: ∀ u: ZMod (p^(N + 1)),
        avgLpNorm ((k * (k + 1):ℕ):ℝ)
            (padicExt p k (N + 1) (padicRestrict p k (N + 1) (N + 1) u f))^2 =
          if 1 ≤ u.val ∧ u.val ≤ M then (1:ℝ) else 0 := by
      intro u
      have hu_lt: u.val < p^(N + 1) := ZMod.val_lt u
      have hu_mod: u.val % p^(N + 1) = u.val := Nat.mod_eq_of_lt hu_lt
      by_cases hu: 1 ≤ u.val ∧ u.val ≤ M
      · simp only [hu, and_self, ↓reduceIte]
        let n₀: ZMod Q := (u.val: ZMod Q)
        have hn₀_val: n₀.val = u.val :=
          ZMod.val_natCast_of_lt (lt_of_lt_of_le hu_lt hpN1_le_Q)
        have hnorm1: ∀ c: Fin k → ZMod Q,
            ‖padicExt p k (N + 1) (padicRestrict p k (N + 1) (N + 1) u f) c‖ = 1 := by
          intro c
          rw [padicExt_apply, Finset.sum_eq_single n₀]
          · simp only [padicRestrict_apply, f, hn₀_val, hu_mod, hu, and_self, ↓reduceIte,
              one_mul, norm_zmodChar]
          · intro n _ hn
            simp only [padicRestrict_apply, f]
            split_ifs with h1 h2
            · exfalso; apply hn
              have hn_lt: n.val < p^(N + 1) := lt_of_le_of_lt h2.2 hM_lt_pN1
              rw [Nat.mod_eq_of_lt hn_lt, hu_mod] at h1
              exact ZMod.val_injective Q (h1.trans hn₀_val.symm)
            · simp
            · simp
          · intro h; exact absurd (Finset.mem_univ n₀) h
        have hcard_ne: (Fintype.card (Fin k → ZMod (p^(k * (N + 1)))):ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        rw [avgLpNorm_eq]
        simp only [hnorm1, Real.one_rpow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_one, div_self hcard_ne, one_pow]
      · simp only [hu, ↓reduceIte]
        have hzero: padicRestrict p k (N + 1) (N + 1) u f = 0 := by
          ext n
          simp only [padicRestrict_apply, Pi.zero_apply, f]
          split_ifs with h1 h2
          · exfalso; apply hu
            have hn_lt: n.val < p^(N + 1) := lt_of_le_of_lt h2.2 hM_lt_pN1
            rw [Nat.mod_eq_of_lt hn_lt, hu_mod] at h1
            rwa [← h1]
          · rfl
          · rfl
        have hnorm0: ∀ c: Fin k → ZMod Q,
            ‖padicExt p k (N + 1) (padicRestrict p k (N + 1) (N + 1) u f) c‖ = 0 := by
          intro c; rw [hzero, padicExt_apply]; simp
        have hq_ne: ((k * (k + 1):ℕ):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hqpos.ne'
        rw [avgLpNorm_eq]
        simp only [hnorm0, Real.zero_rpow hq_ne, Finset.sum_const_zero, zero_div,
          Real.zero_rpow (one_div_ne_zero hq_ne), sq, mul_zero]
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard: (Finset.univ.filter
        (fun u: ZMod (p^(N + 1)) ↦ 1 ≤ u.val ∧ u.val ≤ M)).card = M := by
      have hbij := Finset.card_nbij (fun x: Fin M ↦ (((x:ℕ) + 1:ℕ): ZMod (p^(N + 1))))
        (s := Finset.univ)
        (t := Finset.univ.filter (fun u: ZMod (p^(N + 1)) ↦ 1 ≤ u.val ∧ u.val ≤ M))
        (fun x _ ↦ by
          have hlt: (x:ℕ) + 1 < p^(N + 1) := lt_of_le_of_lt x.isLt hM_lt_pN1
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            ZMod.val_natCast_of_lt hlt]
          exact ⟨Nat.succ_pos _, x.isLt⟩)
        (fun x₁ _ x₂ _ h ↦ by
          have hlt1: (x₁:ℕ) + 1 < p^(N + 1) := lt_of_le_of_lt x₁.isLt hM_lt_pN1
          have hlt2: (x₂:ℕ) + 1 < p^(N + 1) := lt_of_le_of_lt x₂.isLt hM_lt_pN1
          have hv := congrArg ZMod.val h
          rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
          exact Fin.ext (by omega))
        (fun u hu ↦ by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          refine ⟨⟨u.val - 1,by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
          simp only [Nat.sub_add_cancel hu.1, ZMod.natCast_zmod_val])
      simpa using hbij.symm
    exact_mod_cast hcard
  have hdec := avgLpNorm_padicExt_le p k (N + 1) hk f
  have hpow := pow_le_pow_left₀ (avgLpNorm_nonneg _ _) hdec q
  have hL2q: padicFullL2Norm p k (N + 1) f^q = (M:ℝ)^s₀ := by
    rw [← h2s₀, pow_mul, hL2_sq]
  rw [havg_pow, mul_pow, hL2q] at hpow
  exact hpow

end MeasureTheory

namespace MeasureTheory

def vinogradovCount (s k N:ℕ): ℕ :=
  (Finset.univ.filter fun p: (Fin s → Fin N) × (Fin s → Fin N) ↦
    ∀ j: Fin k,
      ∑ i: Fin s, ((p.1 i:ℕ) + 1)^((j:ℕ) + 1) =
        ∑ i: Fin s, ((p.2 i:ℕ) + 1)^((j:ℕ) + 1)).card

set_option maxHeartbeats 3200000 in
theorem vinogradovCount_def (s k N:ℕ) :
    vinogradovCount s k N =
      (Finset.univ.filter fun p: (Fin s → Fin N) × (Fin s → Fin N) ↦
        ∀ j: Fin k,
          ∑ i: Fin s, ((p.1 i:ℕ) + 1)^((j:ℕ) + 1) =
            ∑ i: Fin s, ((p.2 i:ℕ) + 1)^((j:ℕ) + 1)).card :=
  rfl

def vinogradovCritical (k:ℕ): ℕ :=
  k * (k + 1) / 2

set_option maxHeartbeats 3200000 in
theorem vinogradovCritical_def (k:ℕ): vinogradovCritical k = k * (k + 1) / 2 :=
  rfl

set_option maxHeartbeats 3200000 in
theorem vinogradovCritical_one: vinogradovCritical 1 = 1 := rfl

set_option maxHeartbeats 3200000 in
theorem vinogradovCount_mono_right {s k N₁ N₂: ℕ} (hN: N₁ ≤ N₂) :
    vinogradovCount s k N₁ ≤ vinogradovCount s k N₂ := by
  rw [vinogradovCount_def, vinogradovCount_def]
  let f: (Fin s → Fin N₁) × (Fin s → Fin N₁) → (Fin s → Fin N₂) × (Fin s → Fin N₂) :=
    fun p ↦ (fun i ↦ Fin.castLE hN (p.1 i), fun i ↦ Fin.castLE hN (p.2 i))
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    intro j
    simpa [f] using hp j
  · intro p _ q _ hpq
    ext i
    · simpa [f] using congr_arg Fin.val (congr_fun (congr_arg Prod.fst hpq) i)
    · simpa [f] using congr_arg Fin.val (congr_fun (congr_arg Prod.snd hpq) i)

set_option maxHeartbeats 3200000 in
theorem vinogradovCount_one {k: ℕ} (hk: 1 ≤ k) (N:ℕ): vinogradovCount 1 k N = N := by
  rw [vinogradovCount_def]
  have hfilter :
      (Finset.univ.filter fun p: (Fin 1 → Fin N) × (Fin 1 → Fin N) ↦
        ∀ j: Fin k,
          ∑ i: Fin 1, ((p.1 i:ℕ) + 1)^((j:ℕ) + 1) =
            ∑ i: Fin 1, ((p.2 i:ℕ) + 1)^((j:ℕ) + 1)) =
        Finset.univ.image (fun n: Fin N ↦ (fun _: Fin 1 ↦ n, fun _: Fin 1 ↦ n)) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      have h0 := h ⟨0, hk⟩
      simp only [Fin.sum_univ_one, zero_add, pow_one, Nat.add_right_cancel_iff] at h0
      refine ⟨x 0, ?_⟩
      ext i
      · fin_cases i; rfl
      · fin_cases i; exact h0
    · rintro ⟨n, hxy⟩ j
      rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
      rfl
  rw [hfilter, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    exact congr_fun (congr_arg Prod.fst hab) 0

set_option maxHeartbeats 3200000 in
theorem vinogradovCount_critical_bound {k: ℕ} (hk: 1 ≤ k) {ε: ℝ} (hε: 0 < ε) :
    ∃ C: ℝ, 0 < C ∧ ∀ N: ℕ, 1 ≤ N →
      (vinogradovCount (vinogradovCritical k) k N:ℝ) ≤
        C * (N:ℝ)^((vinogradovCritical k:ℝ) + ε) := by
  by_cases hk1: k = 1
  · subst hk1
    refine ⟨1, zero_lt_one, fun N hN ↦ ?_⟩
    rw [vinogradovCritical_one, vinogradovCount_one le_rfl, one_mul, Nat.cast_one]
    have hN1: (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
    calc (N:ℝ) = (N:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
      _ ≤ (N:ℝ)^((1:ℝ) + ε) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [hε])
  have hk2: 2 ≤ k := by omega
  obtain ⟨p, hkp', hp⟩ := Nat.exists_infinite_primes (k + 1)
  have hkp: k < p := by omega
  have hp1: (1:ℝ) < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hp0: (0:ℝ) < (p:ℝ) := lt_trans zero_lt_one hp1
  set q: ℕ := k * (k + 1)
  set s₀: ℕ := vinogradovCritical k
  have hq_pos: 0 < q := Nat.mul_pos hk (Nat.succ_pos k)
  have hq_ne: (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  have hεq: 0 < ε / (q:ℝ) := by positivity
  obtain ⟨C₀, hC₀_pos, hD⟩ :=
    @padicDecouplingConst_bound p k ⟨hp.ne_zero⟩ hp hk hkp (ε / (q:ℝ)) hεq
  refine ⟨(C₀ * (p:ℝ)^(ε / (q:ℝ)))^q * (p:ℝ)^((s₀:ℝ) + ε),
    by positivity, fun N hN ↦ ?_⟩
  set m: ℕ := Nat.log p N + 1
  have hN_le_pm: N ≤ p^m := (Nat.lt_pow_succ_log_self hp.one_lt N).le
  have hpm_le_pN: p^m ≤ p * N := by
    dsimp only [m]; rw [pow_succ']
    exact Nat.mul_le_mul_left p (Nat.pow_log_le_self p (by omega))
  have hpm_le_pN_r: (p:ℝ)^m ≤ (p:ℝ) * (N:ℝ) := by exact_mod_cast hpm_le_pN
  have h1: (vinogradovCount s₀ k N:ℝ) ≤ (vinogradovCount s₀ k (p^m):ℝ) := by
    exact_mod_cast vinogradovCount_mono_right hN_le_pm
  have h2: (vinogradovCount s₀ k (p^m):ℝ) ≤
      @padicDecouplingConst p k (m + 1) ⟨hp.ne_zero⟩^q * ((p^m:ℕ):ℝ)^s₀ := by
    dsimp only [s₀, q]
    rw [vinogradovCritical_def, vinogradovCount_def]
    exact @vinogradovPowerSumCount_le_padicDecoupling p k m ⟨hp.ne_zero⟩ hp hk2 hkp
  have h3: @padicDecouplingConst p k (m + 1) ⟨hp.ne_zero⟩^q ≤
      (C₀ * (p:ℝ)^((ε / (q:ℝ)) * ((m + 1:ℕ):ℝ)))^q :=
    pow_le_pow_left₀ (@padicDecouplingConst_nonneg p k (m + 1) ⟨hp.ne_zero⟩) (hD (m + 1)) q
  have h4: (C₀ * (p:ℝ)^((ε / (q:ℝ)) * ((m + 1:ℕ):ℝ)))^q *
        ((p^m:ℕ):ℝ)^s₀ =
      (C₀ * (p:ℝ)^(ε / (q:ℝ)))^q * ((p:ℝ)^m)^((s₀:ℝ) + ε) := by
    have hr1: (p:ℝ)^((ε / (q:ℝ)) * ((m + 1:ℕ):ℝ)) =
        (p:ℝ)^(ε / (q:ℝ)) * (p:ℝ)^((ε / (q:ℝ)) * (m:ℝ)) := by
      rw [← Real.rpow_add hp0]; congr 1; push_cast; ring
    have hr2: ((p:ℝ)^((ε / (q:ℝ)) * (m:ℝ)))^q = ((p:ℝ)^m)^ε := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hp0.le,← Real.rpow_natCast (p:ℝ) m,
        ← Real.rpow_mul hp0.le]
      congr 1; field_simp [hq_ne]
    have hr3: ((p^m:ℕ):ℝ)^s₀ = ((p:ℝ)^m)^(s₀:ℝ) := by
      rw [Nat.cast_pow, Real.rpow_natCast]
    have hr4: ((p:ℝ)^m)^ε * ((p:ℝ)^m)^(s₀:ℝ) =
        ((p:ℝ)^m)^((s₀:ℝ) + ε) := by
      rw [← Real.rpow_add (pow_pos hp0 m), add_comm]
    rw [hr1,← mul_assoc, mul_pow, hr2, hr3, mul_assoc, hr4]
  have h5: ((p:ℝ)^m)^((s₀:ℝ) + ε) ≤
      (p:ℝ)^((s₀:ℝ) + ε) * (N:ℝ)^((s₀:ℝ) + ε) := by
    rw [← Real.mul_rpow hp0.le (Nat.cast_nonneg N)]
    exact Real.rpow_le_rpow (pow_nonneg hp0.le m) hpm_le_pN_r (by positivity)
  calc (vinogradovCount s₀ k N:ℝ)
      ≤ (vinogradovCount s₀ k (p^m):ℝ) := h1
    _ ≤ @padicDecouplingConst p k (m + 1) ⟨hp.ne_zero⟩^q *
          ((p^m:ℕ):ℝ)^s₀ := h2
    _ ≤ (C₀ * (p:ℝ)^((ε / (q:ℝ)) * ((m + 1:ℕ):ℝ)))^q *
          ((p^m:ℕ):ℝ)^s₀ := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = (C₀ * (p:ℝ)^(ε / (q:ℝ)))^q * ((p:ℝ)^m)^((s₀:ℝ) + ε) := h4
    _ ≤ (C₀ * (p:ℝ)^(ε / (q:ℝ)))^q *
          ((p:ℝ)^((s₀:ℝ) + ε) * (N:ℝ)^((s₀:ℝ) + ε)) :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = (C₀ * (p:ℝ)^(ε / (q:ℝ)))^q * (p:ℝ)^((s₀:ℝ) + ε) *
          (N:ℝ)^((s₀:ℝ) + ε) := by ring

end MeasureTheory

open OMA.S_mo_209416

namespace PrimeNinth

theorem trivial_bound {x: ℝ} (hx: 2 ≤ x) (α:ℝ) :
    ‖ninthPrimeWeylSum x α‖ ≤ 2 * x := by
  unfold ninthPrimeWeylSum
  refine (norm_sum_le _ _).trans ?_
  simp only [Complex.norm_exp_ofReal_mul_I, Finset.sum_const, nsmul_eq_mul, mul_one]
  refine le_trans (Nat.cast_le.mpr (Finset.card_filter_le _ _)) ?_
  rw [Nat.card_Ioc]
  exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by linarith))

theorem large_epsilon {ε: ℝ} (hε: σ₉ / 3 ≤ ε) {x: ℝ} (hx: 2 ≤ x) (α:ℝ) :
    ‖ninthPrimeWeylSum x α‖ ≤ 2 * x^(1 - σ₉ / 3 + ε) := by
  refine (trivial_bound hx α).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact Real.self_le_rpow_of_one_le (by linarith) (by linarith)

open Finset ArithmeticFunction

noncomputable def phase (α:ℝ) (p:ℕ): ℂ :=
  Complex.exp (((2 * Real.pi * α * (p:ℝ)^(9:ℕ):ℝ):ℂ) * Complex.I)

theorem phase_norm (α:ℝ) (n:ℕ): ‖phase α n‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem abel_bound {m n: ℕ} (hmn: m ≤ n) (w: ℕ → ℝ) (f: ℕ → ℂ)
    (hp: ∀ i, m ≤ i → 0 ≤ w i) (hw: ∀ i, m ≤ i → w (i+1) ≤ w i)
    (B:ℝ) (hf: ∀ t, m ≤ t → t ≤ n → ‖∑ i ∈ Ioc m t, f i‖ ≤ B) :
    ‖∑ i ∈ Ioc m n, w i • f i‖ ≤ w m * B := by
  have aux (k:ℕ) (hk: m ≤ k) (hkn: k ≤ n) :
      ‖(∑ i ∈ Ioc m k, w i • f i) - w k • ∑ i ∈ Ioc m k, f i‖ ≤ (w m - w k) * B := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k h ih =>
      have ih' := ih (by omega)
      rw [sum_Ioc_succ_top h, sum_Ioc_succ_top h, smul_add, add_sub_add_right_eq_sub]
      rw [show (∑ i ∈ Ioc m k, w i • f i) - w (k+1) • ∑ i ∈ Ioc m k, f i =
          ((∑ i ∈ Ioc m k, w i • f i) - w k • ∑ i ∈ Ioc m k, f i) +
            (w k - w (k+1)) • ∑ i ∈ Ioc m k, f i by rw [sub_smul]; abel]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (hw k h))]
      exact (add_le_add ih' (mul_le_mul_of_nonneg_left (hf k h (by omega))
        (sub_nonneg.mpr (hw k h)))).trans_eq (by ring)
  have h := norm_add_le ((∑ i ∈ Ioc m n, w i • f i) - w n • ∑ i ∈ Ioc m n, f i)
    (w n • ∑ i ∈ Ioc m n, f i)
  rw [sub_add_cancel, norm_smul, Real.norm_of_nonneg (hp n hmn)] at h
  exact h.trans ((add_le_add (aux n hmn le_rfl)
    (mul_le_mul_of_nonneg_left (hf n hmn le_rfl) (hp n hmn))).trans_eq (by ring))

noncomputable def unitPhase (Q:ℕ) (α:ℝ) (n:ℕ): ℂ :=
  if n.Coprime Q then phase α n else 0

theorem unitPhase_le (Q:ℕ) (α:ℝ) (n:ℕ): ‖unitPhase Q α n‖ ≤ 1 := by
  unfold unitPhase
  split <;> simp [phase_norm]

noncomputable def weighted (x α:ℝ) (Q t:ℕ): ℂ :=
  ∑ n ∈ Ioc ⌊x⌋₊ t, vonMangoldt n • unitPhase Q α n

theorem remove_weights {x α B: ℝ} (hx: 2 ≤ x) {Q: ℕ}
    (hQ: 1 ≤ Q) (hQx: Q ≤ ⌊x⌋₊) (hB: 0 ≤ B)
    (h: ∀ t, ⌊x⌋₊ ≤ t → t ≤ ⌊2 * x⌋₊ → ‖weighted x α Q t‖ ≤ B) :
    ‖ninthPrimeWeylSum x α‖ ≤
      (Real.log 2)⁻¹ * (B + (Chebyshev.psi (2*x) - Chebyshev.theta (2*x))) := by
  let m := ⌊x⌋₊
  let N := ⌊2*x⌋₊
  have hm: 2 ≤ m := Nat.le_floor (by norm_num; exact hx)
  have hmn: m ≤ N := Nat.floor_mono (by linarith)
  let w := fun i: ℕ => (Real.log i)⁻¹
  let f := fun i: ℕ => if i.Prime then vonMangoldt i • unitPhase Q α i else (0:ℂ)
  have hi2 (i:ℕ) (hi: m ≤ i): (2:ℝ) ≤ i := by exact_mod_cast hm.trans hi
  have hl (i:ℕ) (hi: m ≤ i): 0 < Real.log i :=
    Real.log_pos (lt_of_lt_of_le (by norm_num) (hi2 i hi))
  have hp (i) (hi: m ≤ i): 0 ≤ w i := inv_nonneg.mpr (hl i hi).le
  have hw (i) (hi: m ≤ i): w (i+1) ≤ w i :=
    inv_anti₀ (hl i hi) (Real.log_le_log (by linarith [hi2 i hi]) (by norm_cast; omega))
  have heq: ninthPrimeWeylSum x α = ∑ i ∈ Ioc m N, w i • f i := by
    unfold ninthPrimeWeylSum
    rw [sum_filter]
    refine sum_congr rfl fun i hi => ?_
    by_cases hpr: i.Prime
    · have hlog := hl i (mem_Ioc.mp hi).1.le
      have hc: i.Coprime Q := Nat.coprime_of_lt_prime (by omega)
        (hQx.trans_lt (mem_Ioc.mp hi).1) hpr
      simp only [f, w, if_pos hpr, vonMangoldt_apply_prime hpr, smul_smul,
        inv_mul_cancel₀ hlog.ne', one_smul, unitPhase, if_pos hc, phase]
    · simp [f, hpr]
  rw [heq]
  have hd: 0 ≤ Chebyshev.psi (2*x) - Chebyshev.theta (2*x) :=
    sub_nonneg.mpr (Chebyshev.theta_le_psi _)
  refine (abel_bound hmn w f hp hw (B + (Chebyshev.psi (2*x) - Chebyshev.theta (2*x))) ?_).trans
    (mul_le_mul_of_nonneg_right (inv_anti₀ (Real.log_pos (by norm_num))
      (Real.log_le_log (by norm_num) (hi2 m le_rfl))) (by positivity))
  intro t ht htN
  let g := fun i => vonMangoldt i • unitPhase Q α i
  have hs: (∑ i ∈ Ioc m t, f i) = weighted x α Q t -
      ∑ i ∈ (Ioc m t).filter (fun i => ¬i.Prime), g i := by
    rw [eq_sub_iff_add_eq]
    unfold f
    rw [← sum_filter]
    exact sum_filter_add_sum_filter_not _ Nat.Prime g
  rw [hs]
  refine (norm_sub_le _ _).trans (add_le_add (h t ht htN) ?_)
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (b := ∑ i ∈ (Ioc m t).filter (fun i => ¬i.Prime), vonMangoldt i) ?_ ?_
  · refine sum_le_sum fun i _ => ?_
    rw [show g i = vonMangoldt i • unitPhase Q α i from rfl, norm_smul,
      Real.norm_of_nonneg vonMangoldt_nonneg]
    exact mul_le_of_le_one_right vonMangoldt_nonneg (unitPhase_le _ _ _)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    simp only [mem_filter, mem_Ioc] at hi ⊢
    exact ⟨⟨(Nat.zero_le m).trans_lt hi.1.1, hi.1.2.trans htN⟩, hi.2⟩
  · exact fun _ _ _ => vonMangoldt_nonneg

def Separated (x α D:ℝ): Prop :=
  ∀ (a:ℤ) (q:ℕ), 1 ≤ q → Int.gcd a q = 1 →
    D ≤ (q:ℝ) + x^(9:ℕ) * |(q:ℝ) * α - (a:ℝ)|

def MangoldtBound: Prop :=
  ∀ ε: ℝ, 0 < ε → ε < σ₉ / 3 →
  ∃ C: ℝ, 0 < C ∧ ∀ x α D: ℝ, 2 ≤ x → 0 < D → D ≤ x^(2 * σ₉ / 3) →
    Separated x α D → ∃ Q: ℕ, 1 ≤ Q ∧ Q ≤ ⌊x⌋₊ ∧ ∀ t, ⌊x⌋₊ ≤ t → t ≤ ⌊2 * x⌋₊ →
      ‖weighted x α Q t‖ ≤ C * x^(1 + ε) / Real.sqrt D

theorem normalize {x ε: ℝ} (hx: 2 ≤ x) :
    x^(1 + ε) / Real.sqrt (x^(2 * σ₉ / 3)) = x^(1 - σ₉ / 3 + ε) := by
  have hx': 0 < x := by linarith
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul hx'.le,← Real.rpow_sub hx']
  congr 1
  ring

theorem transfer (H: MangoldtBound) {ε: ℝ} (he: 0 < ε) (hes: ε < σ₉ / 3) :
    ∃ K: ℝ, 0 < K ∧ ∀ x α D: ℝ, 2 ≤ x → 0 < D → D ≤ x^(2 * σ₉ / 3) →
      Separated x α D →
      ‖ninthPrimeWeylSum x α‖ ≤ K * x^(1 + ε) / Real.sqrt D := by
  obtain ⟨C, hC, hc⟩ := H ε he hes
  obtain ⟨A, ha⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hl: 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(Real.log 2)⁻¹ * (C + |A| * Real.sqrt 2),by positivity, ?_⟩
  intro x α D hx hD hDx hs
  have hx': 0 < x := by linarith
  have hroot: Real.sqrt x ≤ x^(1 + ε) / Real.sqrt D := by
    calc
      Real.sqrt x ≤ x^(1 - σ₉ / 3 + ε) := by
        rw [Real.sqrt_eq_rpow]
        apply Real.rpow_le_rpow_of_exponent_le (by linarith)
        unfold σ₉
        norm_num
        linarith
      _ = x^(1 + ε) / Real.sqrt (x^(2 * σ₉ / 3)) := (normalize hx).symm
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) (Real.sqrt_le_sqrt hDx)
  have herr: Chebyshev.psi (2*x) - Chebyshev.theta (2*x) ≤
      |A| * Real.sqrt 2 * (x^(1 + ε) / Real.sqrt D) := by
    refine (ha _).trans ?_
    rw [Real.sqrt_mul (by norm_num: (0:ℝ) ≤ 2),← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
      hroot (by positivity) (by positivity)
  obtain ⟨Q, hQ, hQx, h⟩ := hc x α D hx hD hDx hs
  refine (remove_weights hx hQ hQx (by positivity) h).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) herr)
    (inv_nonneg.mpr hl.le)).trans_eq (by ring)

theorem of_mangoldt (H: MangoldtBound): type_of% @OMA.S_mo_209416.main := by
  intro ε he
  by_cases hes: σ₉ / 3 ≤ ε
  · exact ⟨2,by norm_num, fun _ _ α hx _ _ => Or.inl (large_epsilon hes hx α)⟩
  obtain ⟨K, hK, hk⟩ := transfer H he (lt_of_not_ge hes)
  refine ⟨2 * K,by positivity, ?_⟩
  intro x P α hx hP _
  have hx': 0 < x := by linarith
  let S := ‖ninthPrimeWeylSum x α‖
  let L := 2 * K * x^(1 + ε)
  have hL: 0 < L := by unfold L; positivity
  by_cases h: S ≤ 2 * K * x^(1 - σ₉ / 3 + ε)
  · exact Or.inl h
  right
  have hsmall: L / Real.sqrt (x^(2 * σ₉ / 3)) < S := by
    unfold L
    rw [mul_div_assoc, normalize hx]
    exact lt_of_not_ge h
  have hS: 0 < S := lt_trans (by positivity) hsmall
  let D := (L / S)^2
  have hD: 0 < D := by unfold D; positivity
  have hDx: D ≤ x^(2 * σ₉ / 3) := by
    have hu: L / S ≤ Real.sqrt (x^(2 * σ₉ / 3)) :=
      (div_le_iff₀ hS).mpr (by rw [mul_comm]; exact (div_lt_iff₀ (by positivity)).mp hsmall |>.le)
    exact (pow_le_pow_left₀ (by positivity) hu 2).trans_eq (Real.sq_sqrt (by positivity))
  have hsep: ¬ Separated x α D := by
    intro hs
    have hm: S ≤ K * x^(1 + ε) / Real.sqrt D := hk _ _ _ hx hD hDx hs
    rw [show Real.sqrt D = L / S from Real.sqrt_sq (by positivity),
      le_div_iff₀ (by positivity), mul_div_cancel₀ _ hS.ne'] at hm
    unfold L at hm
    linarith [show 0 < K * x^(1 + ε) by positivity]
  unfold Separated at hsep
  push Not at hsep
  obtain ⟨a, q, hq, hcop, ha⟩ := hsep
  have ht := ha.le.trans (hDx.trans hP)
  have hq': (1:ℝ) ≤ (q:ℝ) := by exact_mod_cast hq
  refine ⟨a, q, hq, (le_add_of_nonneg_right (by positivity)).trans ht, hcop, ?_, ?_⟩
  · rw [Real.rpow_neg hx'.le,← div_eq_mul_inv, Real.rpow_ofNat]
    exact (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; linarith)
  · have hsq := Real.sqrt_le_sqrt ha.le
    rw [show Real.sqrt D = L / S from Real.sqrt_sq (by positivity)] at hsq
    exact (le_div_iff₀ (by positivity)).mpr (by
      rw [mul_comm]; exact (le_div_iff₀ hS).mp hsq)

end PrimeNinth
/- Adapted from Google DeepMind, PaperLib.NumberTheory.Analytic.VaughanIdentity,
   Apache-2.0, https://github.com/google-deepmind/formal-papers/tree/a83cc06f548cf3e81555fba2de928e8d66fbe8e5
   Specialization to the summatory identity, with no custom grind attributes. -/
namespace ArithmeticFunction

noncomputable def moebiusTrunc (V:ℝ): ArithmeticFunction ℝ :=
  ⟨fun n ↦ if (n:ℝ) ≤ V then (moebius n:ℝ) else 0,by simp⟩

@[simp]
lemma moebiusTrunc_apply (V:ℝ) (n:ℕ) :
    moebiusTrunc V n = if (n:ℝ) ≤ V then (moebius n:ℝ) else 0 := by
  rfl

noncomputable def vonMangoldtTrunc (U:ℝ): ArithmeticFunction ℝ :=
  ⟨fun n ↦ if (n:ℝ) ≤ U then vonMangoldt n else 0,by simp⟩

@[simp]
lemma vonMangoldtTrunc_apply (U:ℝ) (n:ℕ) :
    vonMangoldtTrunc U n = if (n:ℝ) ≤ U then vonMangoldt n else 0 := by
  rfl

noncomputable def moebiusRem (V:ℝ): ArithmeticFunction ℝ :=
  (moebius: ArithmeticFunction ℝ) - moebiusTrunc V

lemma moebiusRem_def (V:ℝ) :
    moebiusRem V = (moebius: ArithmeticFunction ℝ) - moebiusTrunc V := by
  rfl

@[simp]
lemma moebiusRem_apply (V:ℝ) (n:ℕ) :
    moebiusRem V n = if V < (n:ℝ) then (moebius n:ℝ) else 0 := by
  rw [moebiusRem_def, sub_eq_add_neg, add_apply, neg_apply,← sub_eq_add_neg, intCoe_apply, moebiusTrunc_apply]
  split_ifs with h1 h2
  · linarith
  · exact sub_self _
  · exact sub_zero _
  · linarith

noncomputable def vonMangoldtRem (U:ℝ): ArithmeticFunction ℝ :=
  vonMangoldt - vonMangoldtTrunc U

lemma vonMangoldtRem_def (U:ℝ) :
    vonMangoldtRem U = vonMangoldt - vonMangoldtTrunc U := by
  rfl

@[simp]
lemma vonMangoldtRem_apply (U:ℝ) (n:ℕ) :
    vonMangoldtRem U n = if U < (n:ℝ) then vonMangoldt n else 0 := by
  rw [vonMangoldtRem_def, sub_eq_add_neg, add_apply, neg_apply,← sub_eq_add_neg, vonMangoldtTrunc_apply]
  split_ifs with h1 h2
  · linarith
  · exact sub_self _
  · exact sub_zero _
  · linarith

noncomputable def vaughanWeightA (U V:ℝ): ArithmeticFunction ℝ :=
  moebiusTrunc V * vonMangoldtTrunc U

lemma vaughanWeightA_def (U V:ℝ) :
    vaughanWeightA U V = moebiusTrunc V * vonMangoldtTrunc U := by
  rfl

@[simp]
lemma vaughanWeightA_apply (U V:ℝ) (d:ℕ) :
    vaughanWeightA U V d =
      ∑ x ∈ d.divisorsAntidiagonal, moebiusTrunc V x.1 * vonMangoldtTrunc U x.2 := by
  rfl

noncomputable def vaughanWeightB (V:ℝ): ArithmeticFunction ℝ :=
  (zeta: ArithmeticFunction ℝ) * moebiusRem V

lemma vaughanWeightB_def (V:ℝ) :
    vaughanWeightB V = (zeta: ArithmeticFunction ℝ) * moebiusRem V := by
  rfl

@[simp]
lemma vaughanWeightB_apply (V:ℝ) (m:ℕ) :
    vaughanWeightB V m = ∑ d ∈ m.divisors.filter (fun d: ℕ ↦ V < (d:ℝ)), (moebius d:ℝ) := by
  rw [vaughanWeightB_def, coe_zeta_mul_apply, Finset.sum_filter]
  exact Finset.sum_congr rfl fun d _ ↦ moebiusRem_apply V d

private lemma abs_moebiusTrunc_le_one (V:ℝ) (n:ℕ): |moebiusTrunc V n| ≤ 1 := by
  rw [moebiusTrunc_apply]
  split_ifs
  · exact_mod_cast abs_moebius_le_one
  · simp

private lemma vonMangoldtTrunc_nonneg (U:ℝ) (n:ℕ): 0 ≤ vonMangoldtTrunc U n := by
  rw [vonMangoldtTrunc_apply]
  split_ifs
  · exact vonMangoldt_nonneg
  · exact le_rfl

private lemma vonMangoldtTrunc_le_vonMangoldt (U:ℝ) (n:ℕ) :
    vonMangoldtTrunc U n ≤ vonMangoldt n := by
  rw [vonMangoldtTrunc_apply]
  split_ifs
  · exact le_rfl
  · exact vonMangoldt_nonneg

theorem abs_vaughanWeightA_le_log (U V:ℝ) {d: ℕ} (hd: 1 ≤ d) :
    |vaughanWeightA U V d| ≤ Real.log d := by
  have hd0: d ≠ 0 := Nat.ne_of_gt hd
  rw [vaughanWeightA_apply]
  calc
    |∑ x ∈ d.divisorsAntidiagonal, moebiusTrunc V x.1 * vonMangoldtTrunc U x.2|
      ≤ ∑ x ∈ d.divisorsAntidiagonal, |moebiusTrunc V x.1 * vonMangoldtTrunc U x.2| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ d.divisorsAntidiagonal, vonMangoldt x.2 := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (vonMangoldtTrunc_nonneg U x.2)]
      calc
        |moebiusTrunc V x.1| * vonMangoldtTrunc U x.2
          ≤ 1 * vonMangoldt x.2 :=
          mul_le_mul (abs_moebiusTrunc_le_one V x.1) (vonMangoldtTrunc_le_vonMangoldt U x.2)
            (vonMangoldtTrunc_nonneg U x.2) zero_le_one
        _ = vonMangoldt x.2 := one_mul _
    _ = ∑ r ∈ d.divisors, vonMangoldt r := by
      refine Finset.sum_bij (fun x _ ↦ x.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro x hx
        exact Nat.mem_divisors.mpr ⟨⟨x.1,by rw [← (Nat.mem_divisorsAntidiagonal.mp hx).1,
          mul_comm]⟩, hd0⟩
      · intro x₁ hx₁ x₂ hx₂ h
        have h1 := (Nat.mem_divisorsAntidiagonal.mp hx₁).1
        have h2 := (Nat.mem_divisorsAntidiagonal.mp hx₂).1
        have hr0: x₂.2 ≠ 0 := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hx₂
        ext
        · exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hr0)
            (by simpa [h] using h1.trans h2.symm)
        · exact h
      · intro r hr
        exact ⟨(d / r, r),
          Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hr), hd0⟩,
          rfl⟩
    _ = Real.log d := vonMangoldt_sum

theorem vaughanWeightA_eq_zero_of_gt {U V: ℝ} (hU: 1 ≤ U) (hV: 1 ≤ V) {d: ℕ}
    (hd: U * V < (d:ℝ)): vaughanWeightA U V d = 0 := by
  rw [vaughanWeightA_apply]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [moebiusTrunc_apply, vonMangoldtTrunc_apply]
  split_ifs with hx1 hx2
  · exfalso
    have hm: x.1 ≤ ⌊V⌋₊ := Nat.le_floor hx1
    have hr: x.2 ≤ ⌊U⌋₊ := Nat.le_floor hx2
    have hmul_nat: d ≤ ⌊U⌋₊ * ⌊V⌋₊ := by
      rw [← (Nat.mem_divisorsAntidiagonal.mp hx).1, mul_comm]
      exact Nat.mul_le_mul hr hm
    have hmul_real: (d:ℝ) ≤ U * V := calc
      (d:ℝ) ≤ ((⌊U⌋₊ * ⌊V⌋₊:ℕ):ℝ) := Nat.cast_le.mpr hmul_nat
      _ = (⌊U⌋₊:ℝ) * (⌊V⌋₊:ℝ) := Nat.cast_mul _ _
      _ ≤ U * V := mul_le_mul (Nat.floor_le (zero_le_one.trans hU))
          (Nat.floor_le (zero_le_one.trans hV)) (Nat.cast_nonneg _) (zero_le_one.trans hU)
    linarith
  · exact mul_zero _
  · exact zero_mul _
  · exact zero_mul _

theorem abs_vaughanWeightB_le_card_divisors (V:ℝ) (m:ℕ) :
    |vaughanWeightB V m| ≤ (m.divisors.card:ℝ) := by
  rw [vaughanWeightB_apply]
  calc
    |∑ d ∈ m.divisors.filter (fun d: ℕ ↦ V < (d:ℝ)), (moebius d:ℝ)|
      ≤ ∑ d ∈ m.divisors.filter (fun d: ℕ ↦ V < (d:ℝ)), |(moebius d:ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ m.divisors.filter (fun d: ℕ ↦ V < (d:ℝ)), (1:ℝ) :=
      Finset.sum_le_sum fun d _ ↦ by exact_mod_cast abs_moebius_le_one
    _ ≤ ∑ _d ∈ m.divisors, (1:ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ zero_le_one
    _ = (m.divisors.card:ℝ) := by simp

theorem vaughanWeightB_eq_zero_of_le {V: ℝ} {m: ℕ} (hm: (m:ℝ) ≤ V) :
    vaughanWeightB V m = 0 := by
  rw [vaughanWeightB_apply]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  rw [Finset.mem_filter] at hd
  have hdm: (d:ℝ) ≤ (m:ℝ) := Nat.cast_le.mpr (Nat.divisor_le hd.1)
  linarith

private lemma sum_Icc_sum_divisorsAntidiagonal {M: Type*} [AddCommMonoid M]
    {X: ℝ} (hX: 0 ≤ X) (g: ℕ → ℕ → M) :
    ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ∑ x ∈ n.divisorsAntidiagonal, g x.1 x.2 =
      ∑ d ∈ Finset.Icc 1 ⌊X⌋₊, ∑ k ∈ Finset.Icc 1 ⌊X / d⌋₊, g d k := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p ↦ ⟨p.2.1, p.2.2⟩) (fun q ↦ ⟨q.1 * q.2, (q.1, q.2)⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n, d, k⟩ hp
    rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal] at hp
    rcases hp with ⟨⟨_, hnX⟩, hdk, hn0⟩
    have hd0: 0 < d := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hdk.symm ▸ hn0))
    have hk0: 0 < k := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hdk.symm ▸ hn0))
    have hdX: d ≤ ⌊X⌋₊ := (hdk ▸ Nat.le_mul_of_pos_right d hk0).trans hnX
    have hkX: k ≤ ⌊X / d⌋₊ := by
      refine Nat.le_floor ((le_div_iff₀' (Nat.cast_pos.mpr hd0)).mpr ?_)
      calc
        (d:ℝ) * (k:ℝ) = (n:ℝ) := by exact_mod_cast hdk
        _ ≤ (⌊X⌋₊:ℝ) := Nat.cast_le.mpr hnX
        _ ≤ X := Nat.floor_le hX
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd0, hdX⟩, Finset.mem_Icc.mpr ⟨hk0, hkX⟩⟩
  · rintro ⟨d, k⟩ hq
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hq
    rcases hq with ⟨⟨hd1, _⟩, hk1, hkX⟩
    have hdk_pos: 1 ≤ d * k := Nat.mul_pos hd1 hk1
    have hdkX: d * k ≤ ⌊X⌋₊ := by
      refine Nat.le_floor ?_
      rw [Nat.cast_mul]
      refine (le_div_iff₀' (Nat.cast_pos.mpr hd1)).mp ?_
      exact (Nat.cast_le.mpr hkX).trans (Nat.floor_le (div_nonneg hX (Nat.cast_nonneg d)))
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hdk_pos, hdkX⟩,
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, Nat.ne_of_gt hdk_pos⟩⟩
  · rintro ⟨n, d, k⟩ hp
    rw [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal] at hp
    ext <;> simp [hp.2.1]
  · rintro ⟨d, k⟩ _
    rfl
  · rintro ⟨n, d, k⟩ _
    rfl

theorem vonMangoldt_eq_vaughan_decomp (U V:ℝ) :
    vonMangoldt =
      vonMangoldtTrunc U - vaughanWeightA U V * (zeta: ArithmeticFunction ℝ) +
        moebiusTrunc V * ArithmeticFunction.log + vaughanWeightB V * vonMangoldtRem U := by
  have hzeta_moeb: (zeta: ArithmeticFunction ℝ) * (moebius: ArithmeticFunction ℝ) = 1 :=
    coe_zeta_mul_coe_moebius
  have hlog: vonMangoldt * (zeta: ArithmeticFunction ℝ) = ArithmeticFunction.log :=
    vonMangoldt_mul_zeta
  rw [vaughanWeightA_def, vaughanWeightB_def, moebiusRem_def, vonMangoldtRem_def]
  linear_combination -(vonMangoldt - vonMangoldtTrunc U) * hzeta_moeb + moebiusTrunc V * hlog

section Summatory

variable {E: Type*} [AddCommGroup E] [Module ℝ E]

noncomputable def vaughanSumZero (U N:ℝ) (f: ℕ → E): E :=
  ∑ n ∈ Finset.Icc 1 ⌊min N U⌋₊, vonMangoldt n • f n

lemma vaughanSumZero_def (U N:ℝ) (f: ℕ → E) :
    vaughanSumZero U N f = ∑ n ∈ Finset.Icc 1 ⌊min N U⌋₊, vonMangoldt n • f n := by
  rfl

noncomputable def vaughanSumTypeIOne (U V N:ℝ) (f: ℕ → E): E :=
  ∑ d ∈ Finset.Icc 1 ⌊U * V⌋₊, vaughanWeightA U V d • ∑ k ∈ Finset.Icc 1 ⌊N / d⌋₊, f (d * k)

lemma vaughanSumTypeIOne_def (U V N:ℝ) (f: ℕ → E) :
    vaughanSumTypeIOne U V N f =
      ∑ d ∈ Finset.Icc 1 ⌊U * V⌋₊,
        vaughanWeightA U V d • ∑ k ∈ Finset.Icc 1 ⌊N / d⌋₊, f (d * k) := by
  rfl

noncomputable def vaughanSumTypeITwo (V N:ℝ) (f: ℕ → E): E :=
  ∑ m ∈ Finset.Icc 1 ⌊V⌋₊, (moebius m:ℝ) • ∑ k ∈ Finset.Icc 1 ⌊N / m⌋₊, Real.log k • f (m * k)

lemma vaughanSumTypeITwo_def (V N:ℝ) (f: ℕ → E) :
    vaughanSumTypeITwo V N f =
      ∑ m ∈ Finset.Icc 1 ⌊V⌋₊,
        (moebius m:ℝ) • ∑ k ∈ Finset.Icc 1 ⌊N / m⌋₊, Real.log k • f (m * k) := by
  rfl

noncomputable def vaughanSumTypeII (U V N:ℝ) (f: ℕ → E): E :=
  ∑ m ∈ Finset.Ioc ⌊V⌋₊ ⌊N / U⌋₊,
    vaughanWeightB V m • ∑ r ∈ Finset.Ioc ⌊U⌋₊ ⌊N / m⌋₊, vonMangoldt r • f (m * r)

lemma vaughanSumTypeII_def (U V N:ℝ) (f: ℕ → E) :
    vaughanSumTypeII U V N f =
      ∑ m ∈ Finset.Ioc ⌊V⌋₊ ⌊N / U⌋₊,
        vaughanWeightB V m • ∑ r ∈ Finset.Ioc ⌊U⌋₊ ⌊N / m⌋₊, vonMangoldt r • f (m * r) := by
  rfl

private lemma sum_Icc_conv_smul_eq {N: ℝ} (hN: 0 ≤ N)
    (a b: ArithmeticFunction ℝ) (f: ℕ → E) :
    ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, ((a * b) n) • f n =
      ∑ d ∈ Finset.Icc 1 ⌊N⌋₊, a d • ∑ k ∈ Finset.Icc 1 ⌊N / d⌋₊, b k • f (d * k) := by
  calc
    ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, ((a * b) n) • f n
      = ∑ n ∈ Finset.Icc 1 ⌊N⌋₊,
          ∑ x ∈ n.divisorsAntidiagonal, a x.1 • (b x.2 • f (x.1 * x.2)) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [ArithmeticFunction.mul_apply, Finset.sum_smul]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [mul_smul, (Nat.mem_divisorsAntidiagonal.mp hx).1]
    _ = ∑ d ∈ Finset.Icc 1 ⌊N⌋₊, ∑ k ∈ Finset.Icc 1 ⌊N / d⌋₊, a d • (b k • f (d * k)) :=
      sum_Icc_sum_divisorsAntidiagonal hN (fun d k ↦ a d • (b k • f (d * k)))
    _ = ∑ d ∈ Finset.Icc 1 ⌊N⌋₊, a d • ∑ k ∈ Finset.Icc 1 ⌊N / d⌋₊, b k • f (d * k) := by
      refine Finset.sum_congr rfl fun d _ ↦ Finset.smul_sum.symm

private lemma Icc_one_floor_div_eq_empty_of_gt {N: ℝ} {d: ℕ} (hd: ⌊N⌋₊ < d) :
    Finset.Icc 1 ⌊N / d⌋₊ = ∅ := by
  have hd0: 0 < d := Nat.zero_lt_of_lt hd
  have hNd: N < (d:ℝ) := (Nat.lt_floor_add_one N).trans_le (by exact_mod_cast hd)
  have hdiv: N / (d:ℝ) < 1 := (div_lt_one (Nat.cast_pos.mpr hd0)).mpr hNd
  have hfl: ⌊N / d⌋₊ = 0 := Nat.floor_eq_zero.mpr hdiv
  simp [hfl]

private lemma sum_Icc_vonMangoldtTrunc_smul_eq {U N: ℝ} (hU: 0 ≤ U) (hN: 0 ≤ N)
    (f: ℕ → E) :
    ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, vonMangoldtTrunc U n • f n = vaughanSumZero U N f := by
  rw [vaughanSumZero_def]
  have hsub: Finset.Icc 1 ⌊min N U⌋₊ ⊆ Finset.Icc 1 ⌊N⌋₊ :=
    Finset.Icc_subset_Icc_right (Nat.floor_mono (min_le_left N U))
  refine (Finset.sum_subset hsub fun n hn hnot ↦ ?_).symm.trans ?_
  · rw [Finset.mem_Icc] at hn hnot
    have hnN: (n:ℝ) ≤ N := (Nat.cast_le.mpr hn.2).trans (Nat.floor_le hN)
    have hnU: ¬ (n:ℝ) ≤ U := fun hle ↦ hnot ⟨hn.1, Nat.le_floor (le_min hnN hle)⟩
    rw [vonMangoldtTrunc_apply, if_neg hnU, zero_smul]
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    have hnU: (n:ℝ) ≤ U :=
      (Nat.cast_le.mpr hn.2).trans ((Nat.floor_le (le_min hN hU)).trans (min_le_right N U))
    rw [vonMangoldtTrunc_apply, if_pos hnU]

private lemma sum_Icc_vaughanWeightA_zeta_smul_eq {U V N: ℝ}
    (hU: 1 ≤ U) (hV: 1 ≤ V) (hN: 0 ≤ N) (f: ℕ → E) :
    ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, ((vaughanWeightA U V * (zeta: ArithmeticFunction ℝ)) n) • f n =
      vaughanSumTypeIOne U V N f := by
  rw [sum_Icc_conv_smul_eq hN, vaughanSumTypeIOne_def]
  have hinner: ∀ d: ℕ,
      (∑ k ∈ Finset.Icc 1 ⌊N / d⌋₊, ((zeta: ArithmeticFunction ℝ) k) • f (d * k)) =
        ∑ k ∈ Finset.Icc 1 ⌊N / d⌋₊, f (d * k) := fun d ↦
    Finset.sum_congr rfl fun k hk ↦ by
      rw [natCoe_apply, zeta_apply_ne (Nat.ne_of_gt (Finset.mem_Icc.mp hk).1),
        Nat.cast_one, one_smul]
  simp_rw [hinner]
  rcases le_total ⌊N⌋₊ ⌊U * V⌋₊ with hle | hle
  · refine Finset.sum_subset (Finset.Icc_subset_Icc_right hle) fun d hd hnot ↦ ?_
    rw [Finset.mem_Icc] at hd hnot
    have hgt: ⌊N⌋₊ < d := lt_of_not_ge (fun h ↦ hnot ⟨hd.1, h⟩)
    rw [Icc_one_floor_div_eq_empty_of_gt hgt, Finset.sum_empty, smul_zero]
  · refine (Finset.sum_subset (Finset.Icc_subset_Icc_right hle) fun d hd hnot ↦ ?_).symm
    rw [Finset.mem_Icc] at hd hnot
    have hgt: ⌊U * V⌋₊ < d := lt_of_not_ge (fun h ↦ hnot ⟨hd.1, h⟩)
    have hUV: U * V < (d:ℝ) := (Nat.lt_floor_add_one (U * V)).trans_le (by exact_mod_cast hgt)
    rw [vaughanWeightA_eq_zero_of_gt hU hV hUV, zero_smul]

private lemma sum_Icc_moebiusTrunc_log_smul_eq {V N: ℝ}
    (hV: 0 ≤ V) (hN: 0 ≤ N) (f: ℕ → E) :
    ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, ((moebiusTrunc V * ArithmeticFunction.log) n) • f n =
      vaughanSumTypeITwo V N f := by
  rw [sum_Icc_conv_smul_eq hN, vaughanSumTypeITwo_def]
  simp_rw [log_apply]
  have heq :
      ∑ m ∈ Finset.Icc 1 ⌊N⌋₊,
        moebiusTrunc V m • ∑ k ∈ Finset.Icc 1 ⌊N / m⌋₊, Real.log k • f (m * k) =
      ∑ m ∈ Finset.Icc 1 ⌊V⌋₊,
        moebiusTrunc V m • ∑ k ∈ Finset.Icc 1 ⌊N / m⌋₊, Real.log k • f (m * k) := by
    rcases le_total ⌊N⌋₊ ⌊V⌋₊ with hle | hle
    · refine Finset.sum_subset (Finset.Icc_subset_Icc_right hle) fun m hm hnot ↦ ?_
      rw [Finset.mem_Icc] at hm hnot
      have hgt: ⌊N⌋₊ < m := lt_of_not_ge (fun h ↦ hnot ⟨hm.1, h⟩)
      rw [Icc_one_floor_div_eq_empty_of_gt hgt, Finset.sum_empty, smul_zero]
    · refine (Finset.sum_subset (Finset.Icc_subset_Icc_right hle) fun m hm hnot ↦ ?_).symm
      rw [Finset.mem_Icc] at hm hnot
      have hgt: ⌊V⌋₊ < m := lt_of_not_ge (fun h ↦ hnot ⟨hm.1, h⟩)
      have hVm: ¬ (m:ℝ) ≤ V :=
        not_le.mpr ((Nat.lt_floor_add_one V).trans_le (by exact_mod_cast hgt))
      rw [moebiusTrunc_apply, if_neg hVm, zero_smul]
  rw [heq]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  have hmV: (m:ℝ) ≤ V := (Nat.cast_le.mpr hm.2).trans (Nat.floor_le hV)
  rw [moebiusTrunc_apply, if_pos hmV]

private lemma sum_Icc_vaughanWeightB_vonMangoldtRem_smul_eq {U V N: ℝ}
    (hU: 1 ≤ U) (hV: 1 ≤ V) (hN: 0 ≤ N) (f: ℕ → E) :
    ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, ((vaughanWeightB V * vonMangoldtRem U) n) • f n =
      vaughanSumTypeII U V N f := by
  have hU0: 0 ≤ U := zero_le_one.trans hU
  have hV0: 0 ≤ V := zero_le_one.trans hV
  have hUfl: 1 ≤ ⌊U⌋₊ := Nat.le_floor (by simpa only [Nat.cast_one] using hU)
  have hVfl: 1 ≤ ⌊V⌋₊ := Nat.le_floor (by simpa only [Nat.cast_one] using hV)
  rw [sum_Icc_conv_smul_eq hN, vaughanSumTypeII_def]
  have hinner: ∀ m: ℕ,
      (∑ r ∈ Finset.Icc 1 ⌊N / m⌋₊, vonMangoldtRem U r • f (m * r)) =
        ∑ r ∈ Finset.Ioc ⌊U⌋₊ ⌊N / m⌋₊, vonMangoldt r • f (m * r) := fun m ↦ by
    have hsub: Finset.Ioc ⌊U⌋₊ ⌊N / m⌋₊ ⊆ Finset.Icc 1 ⌊N / m⌋₊ := fun r hr ↦ by
      rw [Finset.mem_Ioc] at hr
      exact Finset.mem_Icc.mpr ⟨hUfl.trans hr.1.le, hr.2⟩
    refine (Finset.sum_subset hsub fun r hr hnot ↦ ?_).symm.trans ?_
    · rw [Finset.mem_Icc] at hr
      rw [Finset.mem_Ioc] at hnot
      have hrU: r ≤ ⌊U⌋₊ := le_of_not_gt (fun h ↦ hnot ⟨h, hr.2⟩)
      have hle: ¬ U < (r:ℝ) := not_lt.mpr ((Nat.cast_le.mpr hrU).trans (Nat.floor_le hU0))
      rw [vonMangoldtRem_apply, if_neg hle, zero_smul]
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_Ioc] at hr
      have hgt: U < (r:ℝ) := (Nat.lt_floor_add_one U).trans_le (by exact_mod_cast hr.1)
      rw [vonMangoldtRem_apply, if_pos hgt]
  simp_rw [hinner]
  have houter: Finset.Ioc ⌊V⌋₊ ⌊N / U⌋₊ ⊆ Finset.Icc 1 ⌊N⌋₊ := fun m hm ↦ by
    rw [Finset.mem_Ioc] at hm
    exact Finset.mem_Icc.mpr ⟨hVfl.trans hm.1.le,
      hm.2.trans (Nat.floor_mono (div_le_self hN hU))⟩
  refine (Finset.sum_subset houter fun m hm hnot ↦ ?_).symm
  rw [Finset.mem_Icc] at hm
  rw [Finset.mem_Ioc] at hnot
  rcases le_or_gt m ⌊V⌋₊ with hmV | hmV
  · have hle: (m:ℝ) ≤ V := (Nat.cast_le.mpr hmV).trans (Nat.floor_le hV0)
    rw [vaughanWeightB_eq_zero_of_le hle, zero_smul]
  · have hmNU: ⌊N / U⌋₊ < m := lt_of_not_ge (fun h ↦ hnot ⟨hmV, h⟩)
    have hgt: N / U < (m:ℝ) :=
      (Nat.lt_floor_add_one (N / U)).trans_le (by exact_mod_cast hmNU)
    have hN_lt: N < (m:ℝ) * U := (div_lt_iff₀ (zero_lt_one.trans_le hU)).mp hgt
    have hNm_lt: N / (m:ℝ) < U := (div_lt_iff₀' (Nat.cast_pos.mpr hm.1)).mpr hN_lt
    have hfl_le: ⌊N / m⌋₊ ≤ ⌊U⌋₊ := Nat.floor_mono hNm_lt.le
    rw [Finset.Ioc_eq_empty_of_le hfl_le, Finset.sum_empty, smul_zero]

theorem sum_Icc_vonMangoldt_smul_eq_vaughan {U V N: ℝ}
    (hU: 1 ≤ U) (hV: 1 ≤ V) (hN: 1 ≤ N) (f: ℕ → E) :
    ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, vonMangoldt n • f n =
      vaughanSumZero U N f - vaughanSumTypeIOne U V N f +
        vaughanSumTypeITwo V N f + vaughanSumTypeII U V N f := by
  have hN0: 0 ≤ N := zero_le_one.trans hN
  have hU0: 0 ≤ U := zero_le_one.trans hU
  have hV0: 0 ≤ V := zero_le_one.trans hV
  have hdecomp := vonMangoldt_eq_vaughan_decomp U V
  calc
    ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, vonMangoldt n • f n
      = ∑ n ∈ Finset.Icc 1 ⌊N⌋₊,
          (vonMangoldtTrunc U n • f n -
            ((vaughanWeightA U V * (zeta: ArithmeticFunction ℝ)) n) • f n +
            ((moebiusTrunc V * ArithmeticFunction.log) n) • f n +
            ((vaughanWeightB V * vonMangoldtRem U) n) • f n) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hn := DFunLike.congr_fun hdecomp n
      rw [hn, add_apply, add_apply, sub_eq_add_neg, add_apply, neg_apply,← sub_eq_add_neg, add_smul, add_smul, sub_smul]
    _ = (∑ n ∈ Finset.Icc 1 ⌊N⌋₊, vonMangoldtTrunc U n • f n) -
          (∑ n ∈ Finset.Icc 1 ⌊N⌋₊,
            ((vaughanWeightA U V * (zeta: ArithmeticFunction ℝ)) n) • f n) +
          (∑ n ∈ Finset.Icc 1 ⌊N⌋₊,
            ((moebiusTrunc V * ArithmeticFunction.log) n) • f n) +
          (∑ n ∈ Finset.Icc 1 ⌊N⌋₊,
            ((vaughanWeightB V * vonMangoldtRem U) n) • f n) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = vaughanSumZero U N f - vaughanSumTypeIOne U V N f +
          vaughanSumTypeITwo V N f + vaughanSumTypeII U V N f := by
      rw [sum_Icc_vonMangoldtTrunc_smul_eq hU0 hN0,
        sum_Icc_vaughanWeightA_zeta_smul_eq hU hV hN0,
        sum_Icc_moebiusTrunc_log_smul_eq hV0 hN0,
        sum_Icc_vaughanWeightB_vonMangoldtRem_smul_eq hU hV hN0]

end Summatory
end ArithmeticFunction

namespace PrimeNinth
open ArithmeticFunction Finset

noncomputable def cutoff (x:ℝ) := x^(1 / 100:ℝ)

noncomputable def window (x α:ℝ) (Q t:ℕ) (n:ℕ): ℂ :=
  if n ∈ Ioc ⌊x⌋₊ t then unitPhase Q α n else 0

theorem weighted_eq_vaughan {x: ℝ} (hx: 2 ≤ x) (α:ℝ) (Q t:ℕ) (ht: t ≤ ⌊2*x⌋₊) :
    weighted x α Q t =
      -vaughanSumTypeIOne (cutoff x) (cutoff x) (2*x) (window x α Q t) +
       vaughanSumTypeITwo (cutoff x) (2*x) (window x α Q t) +
       vaughanSumTypeII (cutoff x) (cutoff x) (2*x) (window x α Q t) := by
  have h1: 1 ≤ x := by linarith
  have hu: 1 ≤ cutoff x := Real.one_le_rpow h1 (by norm_num)
  have hux: cutoff x ≤ x := by
    unfold cutoff
    exact Real.rpow_le_self_of_one_le h1 (by norm_num)
  have h0: vaughanSumZero (cutoff x) (2*x) (window x α Q t) = 0 := by
    refine sum_eq_zero fun n hn => ?_
    have hnx := (mem_Icc.mp hn).2.trans (Nat.floor_mono ((min_le_right _ _).trans hux))
    simp [window, not_lt_of_ge hnx]
  have hs: weighted x α Q t = ∑ n ∈ Icc 1 ⌊2*x⌋₊, vonMangoldt n • window x α Q t n := by
    have hf: (Icc 1 ⌊2*x⌋₊).filter (fun n => n ∈ Ioc ⌊x⌋₊ t) = Ioc ⌊x⌋₊ t := by
      ext i
      simp only [mem_filter, mem_Icc, mem_Ioc]
      omega
    simp only [weighted, window, smul_ite, smul_zero,← sum_filter, hf]
  rw [hs, sum_Icc_vonMangoldt_smul_eq_vaughan hu hu (by linarith), h0, zero_sub]

end PrimeNinth

namespace PrimeNinth

open ArithmeticFunction

noncomputable def height (x α:ℝ) (a:ℤ) (q:ℕ): ℝ :=
  (q:ℝ) + x^(9:ℕ) * |(q:ℝ) * α - (a:ℝ)|

def Approximation (x α:ℝ) (a:ℤ) (q:ℕ): Prop :=
  1 ≤ q ∧ Int.gcd a q = 1 ∧ height x α a q ≤ x^(12/25:ℝ)

noncomputable def typeI (x α:ℝ) (Q t:ℕ): ℝ :=
  ‖vaughanSumTypeIOne (cutoff x) (cutoff x) (2*x) (window x α Q t)‖ +
  ‖vaughanSumTypeITwo (cutoff x) (2*x) (window x α Q t)‖

noncomputable def typeII (x α:ℝ) (Q t:ℕ): ℝ :=
  ‖vaughanSumTypeII (cutoff x) (cutoff x) (2*x) (window x α Q t)‖

theorem weighted_le {x: ℝ} (hx: 2 ≤ x) (α:ℝ) (Q t:ℕ) (ht: t ≤ ⌊2*x⌋₊) :
    ‖weighted x α Q t‖ ≤ typeI x α Q t + typeII x α Q t := by
  rw [weighted_eq_vaughan hx α Q t ht]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  exact (norm_add_le _ _).trans_eq (by rw [norm_neg]; rfl)

def MajorBound (T: ℝ → ℝ → ℕ → ℕ → ℝ): Prop :=
  ∀ ε: ℝ, 0 < ε → ε < σ₉ / 3 →
    ∃ C: ℝ, 0 < C ∧ ∀ x α: ℝ, 2 ≤ x → ∀ a q, Approximation x α a q →
      ∀ t, ⌊x⌋₊ ≤ t → t ≤ ⌊2*x⌋₊ →
        T x α q t ≤ C * x^(1 - σ₉ / 3 + ε) +
          C * x^(1 + ε) / Real.sqrt (height x α a q)

def MinorBound (T: ℝ → ℝ → ℕ → ℕ → ℝ): Prop :=
  ∀ ε: ℝ, 0 < ε → ε < σ₉ / 3 →
    ∃ C: ℝ, 0 < C ∧ ∀ x α: ℝ, 2 ≤ x → (∀ a q, ¬ Approximation x α a q) →
      ∀ t, ⌊x⌋₊ ≤ t → t ≤ ⌊2*x⌋₊ →
        T x α 1 t ≤ C * x^(1 - σ₉ / 3 + ε)

theorem combine_bounds (ma: MajorBound typeI) (mb: MajorBound typeII)
    (na: MinorBound typeI) (nb: MinorBound typeII): MangoldtBound := by
  intro ε he hes
  obtain ⟨A,hA,ha⟩ := ma ε he hes
  obtain ⟨B,hB,hb⟩ := mb ε he hes
  obtain ⟨E,hE,he'⟩ := na ε he hes
  obtain ⟨F,hF,hf⟩ := nb ε he hes
  refine ⟨2 * (A+B) + E + F,by positivity, ?_⟩
  intro x α D hx hD hDx hs
  have hx': 0 < x := by linarith
  have hw (d:ℝ) (hd: D ≤ d): x^(1 + ε) / Real.sqrt d ≤ x^(1 + ε) / Real.sqrt D :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (Real.sqrt_le_sqrt hd)
  have heq: x^(1 - σ₉ / 3 + ε) ≤ x^(1 + ε) / Real.sqrt D :=
    (normalize hx).symm.le.trans (hw _ hDx)
  by_cases hm: ∃ a q, Approximation x α a q
  · obtain ⟨a,q,hq⟩ := hm
    have hqx: (q:ℝ) ≤ x := calc
      _ ≤ height x α a q := le_add_of_nonneg_right (by positivity)
      _ ≤ x^(12 / 25:ℝ) := hq.2.2
      _ ≤ x := Real.rpow_le_self_of_one_le (by linarith) (by norm_num)
    refine ⟨q, hq.1, Nat.le_floor hqx, ?_⟩
    intro t ht ht'
    have hqD := hw (height x α a q) (hs a q hq.1 hq.2.1)
    refine (weighted_le hx α q t ht').trans
      ((add_le_add (ha x α hx a q hq t ht ht') (hb x α hx a q hq t ht ht')).trans ?_)
    simp only [mul_div_assoc]
    nlinarith only [mul_le_mul_of_nonneg_left heq hA.le, mul_le_mul_of_nonneg_left heq hB.le,
      mul_le_mul_of_nonneg_left hqD hA.le, mul_le_mul_of_nonneg_left hqD hB.le,
      show 0 ≤ (E + F) * (x^(1 + ε) / Real.sqrt D) by positivity]
  · push Not at hm
    refine ⟨1, le_rfl, Nat.le_floor (by norm_num; linarith), ?_⟩
    intro t ht ht'
    refine (weighted_le hx α 1 t ht').trans
      ((add_le_add (he' x α hx hm t ht ht') (hf x α hx hm t ht ht')).trans ?_)
    rw [mul_div_assoc]
    nlinarith only [mul_le_mul_of_nonneg_left heq hE.le, mul_le_mul_of_nonneg_left heq hF.le,
      show 0 ≤ (A + B) * (x^(1 + ε) / Real.sqrt D) by positivity]

end PrimeNinth

namespace PrimeNinth

open Finset
open scoped ComplexConjugate

theorem energy_fiber {ι κ: Type*} [Fintype ι] [DecidableEq κ]
    (f: ι → κ) (B: Finset κ) (hf: ∀ i, f i ∈ B) :
    (∑ b ∈ B, ((univ.filter (fun i => f i = b)).card:ℝ)^2) =
      ((univ.filter (fun p: ι × ι => f p.1 = f p.2)).card:ℝ) := by
  let g := fun i => ((univ.filter (fun j => f j = f i)).card:ℝ)
  have h: ∑ i, g i = ((univ.filter (fun p: ι × ι => f p.1 = f p.2)).card:ℝ) := by
    unfold g
    simp_rw [← sum_boole]
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp [eq_comm]
  rw [← h,← sum_fiberwise_of_maps_to (fun i _ => hf i) g]
  refine sum_congr rfl fun b _ => ?_
  have hconst: ∀ i ∈ univ.filter (fun i => f i = b),
      g i = ((univ.filter (fun j => f j = b)).card:ℝ) := by
    intro i hi
    simp only [g, (mem_filter.mp hi).2]
  rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul, sq]

theorem fiber_cs {ι κ: Type*} [Fintype ι] [DecidableEq κ]
    (f: ι → κ) (B: Finset κ) (hf: ∀ i, f i ∈ B)
    (a: ι → ℂ) (ha: ∀ i, ‖a i‖ ≤ 1) (z: κ → ℂ) :
    ‖∑ i, a i * z (f i)‖^2 ≤
      ((univ.filter (fun p: ι × ι => f p.1 = f p.2)).card:ℝ) *
        ∑ b ∈ B, ‖z b‖^2 := by
  rw [← energy_fiber f B hf]
  refine le_trans ?_ (sum_mul_sq_le_sq_mul_sq B
    (fun b => ((univ.filter (fun i => f i = b)).card:ℝ)) (fun b => ‖z b‖))
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [← sum_fiberwise_of_maps_to (fun i _ => hf i)]
  refine (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i hi => ?_
  rw [norm_mul, (mem_filter.mp hi).2]
  exact mul_le_of_le_one_left (norm_nonneg _) (ha i)

theorem gram_bound {ι κ: Type*} (T: Finset ι) (B: Finset κ)
    (u: ι → ℂ) (hu: ∀ i ∈ T, ‖u i‖ ≤ 1) (v: ι → κ → ℂ) :
    ∑ b ∈ B, ‖∑ t ∈ T, u t * v t b‖^2 ≤
      ∑ t ∈ T, ∑ s ∈ T, ‖∑ b ∈ B, v t b * conj (v s b)‖ := by
  let F := fun b => ∑ t ∈ T, u t * v t b
  have h: ((∑ b ∈ B, ‖F b‖^2:ℝ):ℂ) =
      ∑ t ∈ T, ∑ s ∈ T, u t * conj (u s) * ∑ b ∈ B, v t b * conj (v s b) := by
    simp only [Complex.ofReal_sum,← Complex.normSq_eq_norm_sq,← Complex.mul_conj, F,
      map_sum, map_mul, mul_sum, sum_mul]
    conv_rhs => rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun s _ => sum_congr rfl fun b _ => ?_
    ring
  have h' := congrArg norm h
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h'
  refine h'.le.trans ((norm_sum_le _ _).trans (sum_le_sum fun t ht => ?_))
  refine (norm_sum_le _ _).trans (sum_le_sum fun s hs => ?_)
  rw [norm_mul, norm_mul, Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (hu t ht) (norm_nonneg _) (hu s hs))

noncomputable def e (t:ℝ): ℂ :=
  Complex.exp (((2 * Real.pi * t:ℝ):ℂ) * Complex.I)

theorem e_norm (t:ℝ): ‖e t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem e_add (t u:ℝ): e (t+u) = e t * e u := by
  unfold e
  rw [mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem e_sub (t u:ℝ): e t * conj (e u) = e (t-u) := by
  apply mul_left_cancel₀ (show e u ≠ 0 from Complex.exp_ne_zero _)
  rw [← e_add u, show u + (t-u) = t by ring, mul_left_comm, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, e_norm]
  simp

theorem e_sum {ι: Type*} (s: Finset ι) (f: ι → ℝ) :
    e (∑ i ∈ s, f i) = ∏ i ∈ s, e (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [e]
  | insert i s hi ih => rw [sum_insert hi, e_add, ih, prod_insert hi]

end PrimeNinth
namespace PrimeNinth
open Finset
open scoped ComplexConjugate

def moments {s N: ℕ} (p: Fin s → Fin N) (j: Fin 8) :=
  ∑ i, ((p i).val + 1)^(j.val + 1)

def box (s N:ℕ): Finset (Fin 8 → ℕ) :=
  Fintype.piFinset fun j: Fin 8 => range (s * N^(j.val+1) + 1)

theorem moments_mem {s N: ℕ} (p: Fin s → Fin N): moments p ∈ box s N := by
  refine Fintype.mem_piFinset.mpr fun j => mem_range.mpr (Nat.lt_succ_of_le ?_)
  unfold moments
  calc
    _ ≤ ∑ _: Fin s, N^(j.val+1) :=
      sum_le_sum fun i _ => Nat.pow_le_pow_left (p i).isLt _
    _ = _ := by simp

noncomputable def coeff (α:ℝ) (u:ℕ) (j: Fin 8): ℝ :=
  α * (Nat.choose 9 (j.val+1):ℝ) * (u:ℝ)^(8 - j.val)

noncomputable def packet (α:ℝ) (u:ℕ) (b: Fin 8 → ℕ): ℂ :=
  e (∑ j, coeff α u j * (b j:ℝ))

noncomputable def shiftSum (α:ℝ) (N u:ℕ): ℂ :=
  ∑ i: Fin N, e (α * (((i.val + 1:ℕ):ℝ) + u)^9)

theorem expand_ninth (α:ℝ) (n u:ℕ) :
    α * ((n:ℝ) + u)^9 =
      α * (n:ℝ)^9 + α * (u:ℝ)^9 + ∑ j, coeff α u j * (n:ℝ)^(j.val+1) := by
  norm_num [coeff, Fin.sum_univ_succ, Nat.choose]
  ring

theorem shift_power (α:ℝ) (s N u:ℕ) :
    shiftSum α N u^s = e (s * α * (u:ℝ)^9) *
      ∑ p: Fin s → Fin N, e (∑ i, α * (((p i).val + 1:ℕ):ℝ)^9) *
        packet α u (moments p) := by
  rw [shiftSum, Fintype.sum_pow, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [← e_sum, packet,← e_add,← e_add]
  congr 1
  simp_rw [expand_ninth, sum_add_distrib, moments, Nat.cast_sum, Nat.cast_pow, mul_sum]
  rw [sum_comm (s := (univ: Finset (Fin s))) (t := (univ: Finset (Fin 8)))]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

noncomputable def geom (β:ℝ) (L:ℕ): ℂ :=
  ∑ n ∈ range L, e (β * n)

theorem packet_inner (α:ℝ) (s N u v:ℕ) :
    (∑ b ∈ box s N, packet α u b * conj (packet α v b)) =
      ∏ j: Fin 8, geom (coeff α u j - coeff α v j) (s * N^(j.val+1)+1) := by
  unfold geom
  rw [prod_univ_sum (fun j: Fin 8 => range (s * N^(j.val+1)+1))
    (fun j n => e ((coeff α u j - coeff α v j) * (n:ℝ)))]
  refine sum_congr rfl fun b _ => ?_
  rw [packet, packet, e_sub,← sum_sub_distrib, e_sum]
  simp only [sub_mul]

theorem geom_norm (β:ℝ) (L:ℕ): ‖geom β L‖ ≤ L := by
  refine (norm_sum_le _ _).trans ?_
  simp [e_norm]

end PrimeNinth

namespace PrimeNinth
open Finset
open scoped ComplexConjugate

def momentCount (s N:ℕ): ℕ :=
  (univ.filter (fun p: (Fin s → Fin N) × (Fin s → Fin N) => moments p.1 = moments p.2)).card

theorem packet_inner_norm (α:ℝ) (s N u v:ℕ) (hN: 1 ≤ N) :
    ‖∑ b ∈ box s N, packet α u b * conj (packet α v b)‖ ≤
      ((s:ℝ) + 1)^7 * (N:ℝ)^28 *
        ‖geom (9 * α * ((u:ℝ) - v)) (s * N^8 + 1)‖ := by
  rw [packet_inner, norm_prod, Fin.prod_univ_castSucc]
  have last: coeff α u (Fin.last 7) - coeff α v (Fin.last 7) =
      9 * α * ((u:ℝ) - v) := by
    norm_num [coeff, Fin.last, Nat.choose]
    ring
  rw [last]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ ∏ j: Fin 7, ((s:ℝ) + 1) * (N:ℝ)^(j.val+1) := by
      refine prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => (geom_norm _ _).trans ?_)
      simp only [Fin.val_castSucc, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
      rw [add_mul, one_mul]
      exact add_le_add_right (one_le_pow₀ (by exact_mod_cast hN)) _
    _ = _ := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_pow_eq_pow_sum]
      norm_num [Fin.sum_univ_succ]

theorem shift_cs (α:ℝ) (s N:ℕ) (hN: 1 ≤ N) (T: Finset ℕ)
    (d: ℕ → ℂ) (hd: ∀ n ∈ T, ‖d n‖ ≤ 1) :
    ‖∑ u ∈ T, d u * shiftSum α N u^s‖^2 ≤
      (momentCount s N:ℝ) * (((s:ℝ) + 1)^7 * (N:ℝ)^28 *
        ∑ u ∈ T, ∑ v ∈ T, ‖geom (9 * α * ((u:ℝ) - v)) (s * N^8 + 1)‖) := by
  let a := fun (p: Fin s → Fin N) => e (∑ i, α * (((p i).val + 1:ℕ):ℝ)^9)
  let c := fun (u:ℕ) => d u * e (s * α * (u:ℝ)^9)
  have hc: ∀ u ∈ T, ‖c u‖ ≤ 1 := by
    intro u hu
    simpa only [c, norm_mul, e_norm, mul_one] using hd u hu
  have ha: ∀ p, ‖a p‖ ≤ 1 := fun p => (e_norm _).le
  have eq: (∑ u ∈ T, d u * shiftSum α N u^s) =
      ∑ p: Fin s → Fin N, a p * ∑ u ∈ T, c u * packet α u (moments p) := by
    simp only [shift_power, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun p _ => sum_congr rfl fun u _ => by unfold a c; ring
  rw [eq]
  refine (fiber_cs moments (box s N) moments_mem a ha
    (fun b => ∑ u ∈ T, c u * packet α u b)).trans ?_
  refine mul_le_mul_of_nonneg_left ((gram_bound T _ c hc (packet α)).trans ?_) (by positivity)
  rw [mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [mul_sum]
  exact sum_le_sum fun v _ => packet_inner_norm α s N u v hN

end PrimeNinth

namespace PrimeNinth
open Finset
open scoped ComplexConjugate

theorem e_int (a:ℤ): e a = 1 := by
  unfold e
  push_cast
  rw [show (2:ℂ) * Real.pi * a * Complex.I = a * (2 * Real.pi * Complex.I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I _

theorem e_lower (x:ℝ): 4 * |x - (round x:ℝ)| ≤ ‖e x - 1‖ := by
  let y := x - (round x:ℝ)
  have hy: |y| ≤ 1/2 := abs_sub_round x
  have h: e x = e y := by
    rw [show e y = e x * conj (e ↑(round x)) from (e_sub _ _).symm, e_int, map_one, mul_one]
  rw [h, e, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * Real.pi * y / 2 = Real.pi * y by ring, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num: (0:ℝ)<2)]
  have hp := Real.pi_pos
  have hsin := Real.mul_abs_le_abs_sin (x := Real.pi * y) (by
    rw [abs_mul, abs_of_pos hp]
    nlinarith)
  rw [abs_mul, abs_of_pos hp,← mul_assoc, div_mul_cancel₀ _ hp.ne'] at hsin
  change 4 * |y| ≤ _
  linarith

theorem geom_small (x:ℝ) (L:ℕ) :
    ‖geom x L‖ * |x - (round x:ℝ)| ≤ 1 := by
  have hp (n:ℕ): e (x * n) = e x^n := by
    induction n with
    | zero => simp [e]
    | succ n ih => rw [Nat.cast_succ, mul_add, mul_one, e_add, ih, pow_succ]
  have he: geom x L * (e x - 1) = e (x * L) - 1 := by
    unfold geom
    simp_rw [hp]
    exact geom_sum_mul _ _
  have ht: ‖geom x L‖ * ‖e x - 1‖ ≤ 2 := by
    rw [← norm_mul, he]
    exact (norm_sub_le _ _).trans_eq (by rw [e_norm, norm_one]; norm_num)
  linarith [mul_le_mul_of_nonneg_left (e_lower x) (norm_nonneg (geom x L))]

theorem geom_neg (x:ℝ) (L:ℕ): ‖geom (-x) L‖ = ‖geom x L‖ := by
  rw [← Complex.norm_conj (geom x L)]
  unfold geom
  rw [map_sum]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  simpa [show e 0 = 1 by simp [e]] using (e_sub 0 (x * n)).symm

end PrimeNinth

namespace PrimeNinth
open Finset

theorem eq_fraction {β: ℝ} {u v: ℕ} {a b: ℤ} (hu: 0 < u) (hv: 0 < v)
    (h: (v:ℝ) * |β * ↑u - a| + (u:ℝ) * |β * ↑v - b| < 1) :
    Rat.divInt a u = Rat.divInt b v := by
  have hx: |((a * (v:ℤ) - b * (u:ℤ):ℤ):ℝ)| < 1 := by
    push_cast
    rw [show (a:ℝ) * v - b * u = u * (β * v - b) - v * (β * u - a) by ring]
    apply lt_of_le_of_lt (abs_sub _ _) _
    rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast, add_comm]
    exact h
  have hx': |a * (v:ℤ) - b * (u:ℤ)| < 1 := by exact_mod_cast hx
  apply (Rat.divInt_eq_divInt_iff (by positivity) (by positivity)).mpr
  rw [abs_lt] at hx'
  omega

theorem clear_fraction {r: ℚ} {u: ℕ} {a: ℤ} (hu: 0 < u)
    (h: Rat.divInt a u = r) :
    ∃ k: ℕ, 1 ≤ k ∧ k ≤ u ∧ u = k * r.den ∧ a = (k:ℤ) * r.num := by
  have hd: r.den ∣ u := by
    rw [← Int.natCast_dvd_natCast,← h]
    exact Rat.den_dvd _ _
  have hmul: a * (r.den:ℤ) = r.num * (u:ℤ) := by
    apply (Rat.divInt_eq_divInt_iff (by positivity) (by exact_mod_cast r.den_ne_zero)).mp
    rwa [Rat.num_divInt_den]
  obtain ⟨k,hk⟩ := hd
  have hk': 0 < k := Nat.pos_of_mul_pos_left (hk ▸ hu: 0 < r.den * k)
  refine ⟨k,hk', Nat.le_of_dvd hu ⟨r.den, hk.trans (mul_comm _ _)⟩, hk.trans (mul_comm _ _), ?_⟩
  rw [hk, Nat.cast_mul] at hmul
  apply mul_right_cancel₀ (show (r.den:ℤ) ≠ 0 by exact_mod_cast r.den_ne_zero)
  rw [hmul]
  ring

def short (β:ℝ) (N j:ℕ): Prop :=
  1 ≤ j ∧ j ≤ N ∧ 4 * N * |β * j - (round (β * j):ℝ)| ≤ 1

theorem common_denominator (β:ℝ) (N:ℕ) :
    ∃ r: ℚ, ∀ j: ℕ, short β N j →
      ∃ k: ℕ, 1 ≤ k ∧ k ≤ N ∧ j = k * r.den ∧ round (β * j) = (k:ℤ) * r.num := by
  by_cases h: ∃ i, short β N i
  · obtain ⟨i, hi, hiN, hi'⟩ := h
    refine ⟨Rat.divInt (round (β * i)) i, ?_⟩
    rintro j ⟨hj,hjN,hj'⟩
    have hf: Rat.divInt (round (β * j)) j = Rat.divInt (round (β * i)) i := by
      refine eq_fraction (β := β) hj hi ?_
      have hiR: (i:ℝ) ≤ N := by exact_mod_cast hiN
      have hjR: (j:ℝ) ≤ N := by exact_mod_cast hjN
      linarith only [hi',hj',
        mul_le_mul_of_nonneg_right hiR (abs_nonneg (β * j - (round (β * j):ℝ))),
        mul_le_mul_of_nonneg_right hjR (abs_nonneg (β * i - (round (β * i):ℝ)))]
    obtain ⟨k,hk,hkj,hk',he⟩ := clear_fraction hj hf
    exact ⟨k,hk,hkj.trans hjN,hk',he⟩
  exact ⟨0, fun j hj => (h ⟨j,hj⟩).elim⟩

end PrimeNinth

namespace PrimeNinth
open Finset

def NoSmall (β Y:ℝ) (N:ℕ): Prop :=
  ∀ r: ℚ, Y ≤ (r.den:ℝ) + (N:ℝ)^9 * |β * r.den - r.num|

theorem spaced_geom {β Y: ℝ} {N: ℕ} (hYN: Y ≤ N)
    (hn: NoSmall β Y N) (L:ℕ) :
    Y * ∑ j ∈ Icc 1 N, ‖geom (β * j) L‖ ≤
      (N * (L:ℝ) + (N:ℝ)^9) * (1 + Real.log N) + 4 * (N:ℝ)^3 := by
  classical
  obtain ⟨r, hr⟩ := common_denominator β N
  let J := (Icc 1 N).filter (short β N)
  let k := fun j: ℕ => j / r.den
  have hd := r.den_pos
  have hk (j) (hj: j ∈ J): k j ∈ Icc 1 N ∧ j = k j * r.den ∧
      round (β * j) = (k j:ℤ) * r.num := by
    obtain ⟨i,hi,hi',he,ha⟩ := hr j (mem_filter.mp hj).2
    have hki: k j = i := by unfold k; rw [he, Nat.mul_div_cancel _ hd]
    rw [hki]
    exact ⟨mem_Icc.mpr ⟨hi,hi'⟩, he, ha⟩
  have hk': Set.InjOn k J := by
    intro i hi j hj he
    exact (hk _ hi).2.1.trans ((congrArg (· * r.den) he).trans (hk _ hj).2.1.symm)
  have hm (j) (hj: j ∈ J) :
      Y * ‖geom (β * j) L‖ ≤ (N * (L:ℝ) + (N:ℝ)^9) * (k j:ℝ)⁻¹ := by
    obtain ⟨hkj,he,ha⟩ := hk j hj
    have hk0: 0 < (k j:ℝ) := by exact_mod_cast (mem_Icc.mp hkj).1
    have hh: |β * j - (round (β*j):ℝ)| =
        k j * |β * r.den - r.num| := by
      rw [ha, Int.cast_mul, Int.cast_natCast]
      rw [show (j:ℝ) = (k j:ℝ) * r.den by exact_mod_cast he]
      rw [show β * (k j * (r.den:ℝ)) - k j * (r.num:ℝ) =
        k j * (β * (r.den:ℝ) - r.num) by ring, abs_mul, Nat.abs_cast]
    have hm := geom_small (β*j) L
    rw [hh] at hm
    have hjN: (k j:ℝ) * r.den ≤ N := by
      exact_mod_cast he ▸ (mem_Icc.mp (mem_filter.mp hj).1).2
    rw [← div_eq_mul_inv, le_div_iff₀ hk0]
    calc
      _ ≤ ((r.den:ℝ) + (N:ℝ)^9 * |β * r.den - r.num|) * ‖geom (β * j) L‖ * k j :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hn r) (norm_nonneg _)) hk0.le
      _ = (k j * (r.den:ℝ)) * ‖geom (β*j) L‖ +
          (N:ℝ)^9 * (‖geom (β*j) L‖ * (k j * |β * r.den - r.num|)) := by ring
      _ ≤ _ := add_le_add (mul_le_mul hjN (geom_norm _ _) (norm_nonneg _) (by positivity))
        (mul_le_of_le_one_right (by positivity) hm)
  rw [mul_sum,← sum_filter_add_sum_filter_not _ (short β N)]
  refine add_le_add ((sum_le_sum hm).trans ?_) ?_
  · rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      _ = ∑ i ∈ J.image k, (i:ℝ)⁻¹ := (sum_image hk').symm
      _ ≤ ∑ i ∈ Icc 1 N, (i:ℝ)⁻¹ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro i hi
          obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
          exact (hk j hj).1
        · intros; positivity
      _ ≤ _ := by
        simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
          using harmonic_le_one_add_log N
  · let A := (Icc 1 N).filter (fun j => ¬short β N j)
    calc
      _ ≤ ∑ _ ∈ A, (N:ℝ) * (4 * (N:ℝ)) := by
        apply sum_le_sum
        intro j hj
        obtain ⟨h,h'⟩ := mem_filter.mp hj
        have hd': 1 < 4 * (N:ℝ) * |β * j - (round (β * j):ℝ)| :=
          lt_of_not_ge fun h'' => h' ⟨(mem_Icc.mp h).1, (mem_Icc.mp h).2, h''⟩
        refine mul_le_mul hYN ?_ (norm_nonneg _) (by positivity)
        by_contra! hbad
        exact hd'.not_ge ((mul_le_mul_of_nonneg_right hbad.le (abs_nonneg _)).trans
          (geom_small _ _))
      _ = A.card * ((N:ℝ) * (4 * (N:ℝ))) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ (N:ℝ) * ((N:ℝ) * (4 * (N:ℝ))) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast (card_filter_le _ _).trans (show (Icc 1 N).card ≤ N by simp)
      _ = _ := by ring

end PrimeNinth

namespace PrimeNinth
open Finset
open scoped ComplexConjugate

theorem geom_row (β:ℝ) (N L:ℕ) (T: Finset ℕ) (u:ℕ)
    (hu: ∀ v ∈ T, u ≤ v + N ∧ v ≤ u + N) :
    (∑ v ∈ T, ‖geom (β * ((u:ℝ) - v)) L‖) ≤
      2 * (L + ∑ j ∈ Icc 1 N, ‖geom (β * j) L‖) := by
  let g (j:ℕ) := ‖geom (β * j) L‖
  have aux (A: Finset ℕ) (f: ℕ → ℕ) (hin: Set.InjOn f A) (hb: ∀ v ∈ A, f v ≤ N)
      (he: ∀ v ∈ A, ‖geom (β * ((u:ℝ) - v)) L‖ = g (f v)) :
      ∑ v ∈ A, ‖geom (β * ((u:ℝ) - v)) L‖ ≤ L + ∑ j ∈ Icc 1 N, g j := by
    rw [sum_congr rfl he,← sum_image hin]
    have hsub: A.image f ⊆ insert 0 (Icc 1 N) := by
      intro j hj
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
      simp only [mem_insert,mem_Icc]
      have := hb v hv
      omega
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => norm_nonneg _)).trans ?_
    rw [sum_insert (by simp)]
    exact add_le_add (geom_norm _ _) le_rfl
  rw [two_mul,← sum_filter_add_sum_filter_not T (fun v => v ≤ u)]
  apply add_le_add
  · apply aux _ (fun v => u - v)
    · intro i hi j hj he
      simp only [mem_coe, mem_filter] at hi hj he
      omega
    · intro i hi
      have := (hu i (mem_filter.mp hi).1).1
      omega
    · intro i hi
      simp only [g, Nat.cast_sub (mem_filter.mp hi).2]
  · apply aux _ (fun v => v - u)
    · intro i hi j hj he
      simp only [mem_coe, mem_filter] at hi hj he
      omega
    · intro i hi
      have := (hu i (mem_filter.mp hi).1).2
      omega
    · intro i hi
      have hii := le_of_not_ge (mem_filter.mp hi).2
      unfold g
      rw [Nat.cast_sub hii,← neg_sub (i:ℝ) u, mul_neg, geom_neg]

theorem align (z:ℂ): ∃ c: ℂ, ‖c‖ ≤ 1 ∧ c * z = (‖z‖:ℂ) := by
  by_cases hz: z = 0
  · exact ⟨0,by simp,by simp [hz]⟩
  refine ⟨conj z / (‖z‖:ℂ), ?_, ?_⟩
  · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hz)]
  · rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr hz)]

theorem shift_moment (α:ℝ) (s N:ℕ) (hN: 1 ≤ N) (T: Finset ℕ)
    (hd: ∀ u ∈ T, ∀ v ∈ T, u ≤ v + N) :
    (∑ u ∈ T, ‖shiftSum α N u‖^s)^2 ≤
      (momentCount s N:ℝ) * (((s:ℝ) + 1)^7 * (N:ℝ)^28 *
        (T.card * (2 * (((s * N^8 + 1:ℕ):ℝ) +
          ∑ j ∈ Icc 1 N, ‖geom (9 * α * j) (s * N^8 + 1)‖)))) := by
  choose d hd' he using fun u => align (shiftSum α N u^s)
  have h := shift_cs α s N hN T d (fun i _ => hd' i)
  simp only [he, norm_pow,← Complex.ofReal_sum, Complex.norm_real,
    Real.norm_of_nonneg (show 0 ≤ ∑ u ∈ T, ‖shiftSum α N u‖^s by positivity)] at h
  refine h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
    (by positivity)) (by positivity))
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun u hu => geom_row _ _ _ _ _ fun v hv => ⟨hd u hu v hv, hd v hv u hu⟩

theorem shift_interval (α:ℝ) (N a:ℕ) :
    shiftSum α N a = ∑ n ∈ Ico a (a+N), e (α * ((n:ℝ) + 1)^9) := by
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  push_cast
  rw [add_comm (a:ℝ), add_right_comm]

theorem shift_step (α:ℝ) (N a:ℕ) :
    ‖shiftSum α N a‖ ≤ ‖shiftSum α N (a+1)‖ + 2 := by
  let f (n:ℕ) := e (α * ((n:ℝ) + 1)^9)
  have he: shiftSum α N a + f (a+N) = f a + shiftSum α N (a+1) := by
    rw [shift_interval, shift_interval, show a+1+N = a+N+1 by omega]
    exact (sum_Ico_succ_top (Nat.le_add_right a N) f).symm.trans
      (sum_eq_sum_Ico_succ_bot (show a < a+N+1 by omega) f)
  have hh := norm_sub_le (f a + shiftSum α N (a+1)) (f (a+N))
  rw [← he, add_sub_cancel_right, he] at hh
  have hh' := norm_add_le (f a) (shiftSum α N (a+1))
  simp only [f, e_norm] at hh hh'
  linarith

theorem shift_le (α:ℝ) (N a u:ℕ) (h: a ≤ u) :
    ‖shiftSum α N a‖ ≤ ‖shiftSum α N u‖ + 2 * ((u:ℝ) - a) := by
  induction u, h using Nat.le_induction with
  | base => simp
  | succ u _ ih =>
    push_cast
    linarith [shift_step α N u]

end PrimeNinth

namespace PrimeNinth
open Finset

theorem row_total {α Y: ℝ} {N: ℕ} (hN: 1 ≤ N) (hYN: Y ≤ N)
    (hn: NoSmall (9 * α) Y N) :
    Y * (((36 * N^8 + 1:ℕ):ℝ) +
      ∑ j ∈ Icc 1 N, ‖geom (9 * α * j) (36 * N^8 + 1)‖) ≤
        80 * (N:ℝ)^9 * (1 + Real.log N) := by
  have h := spaced_geom hYN hn (36*N^8 + 1)
  have h1: 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hh: 0 ≤ Real.log N := Real.log_nonneg h1
  have ht: (N:ℝ) * ((36 * N^8+1:ℕ):ℝ) ≤ 37 * (N:ℝ)^9 := by
    push_cast
    linarith [pow_le_pow_right₀ h1 (show 1 ≤ 9 by decide)]
  have hu: Y * ((36 * N^8+1:ℕ):ℝ) ≤ 37 * (N:ℝ)^9 :=
    (mul_le_mul_of_nonneg_right hYN (by positivity)).trans ht
  have hv := mul_le_mul_of_nonneg_right ht (show 0 ≤ 1 + Real.log N by positivity)
  have hw := pow_le_pow_right₀ h1 (show 3 ≤ 9 by decide)
  rw [mul_add]
  linarith only [hu,hv,hw,h,show 0 ≤ (N:ℝ)^9 * Real.log N by positivity,
    show 0 ≤ (N:ℝ)^9 by positivity]

theorem shift_norm_le (α:ℝ) (N a:ℕ): ‖shiftSum α N a‖ ≤ N := by
  refine (norm_sum_le _ _).trans ?_
  simp [e_norm]

set_option maxHeartbeats 1600000 in
theorem weyl_power {α Y: ℝ} {N: ℕ} (hN: 1 ≤ N) (hY: 0 ≤ Y) (hYN: Y ≤ N)
    (hn: NoSmall (9 * α) Y N) (a:ℕ) :
    Y * ‖shiftSum α N a‖^73 ≤
      (2^74 * 37^7 * 160:ℝ) * momentCount 36 N * (N:ℝ)^37 * (1 + Real.log N) := by
  let S := ‖shiftSum α N a‖
  have hS: 0 ≤ S := norm_nonneg _
  let H := ⌊S / 4⌋₊ + 1
  have hH0: 0 < (H:ℝ) := by unfold H; positivity
  have hH: S / 4 ≤ (H:ℝ) := by
    unfold H
    push_cast
    exact (Nat.lt_floor_add_one _).le
  let T := Ico a (a+H)
  have hcard: T.card = H := by simp [T]
  have hHN: H ≤ N := by
    have hN': (0:ℝ) < N := by positivity
    have hH': (⌊S/4⌋₊:ℝ) < N :=
      (Nat.floor_le (by positivity)).trans_lt (by have: S ≤ N := shift_norm_le _ _ _; linarith)
    exact Nat.succ_le_of_lt (by exact_mod_cast hH')
  have hm := shift_moment α 36 N hN T (by
    intro u hu v hv
    simp only [T, mem_Ico] at hu hv
    omega)
  have hlow: (H:ℝ) * (S / 2)^36 ≤ ∑ u ∈ T, ‖shiftSum α N u‖^36 := by
    rw [← hcard,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun u hu => pow_le_pow_left₀ (by positivity) ?_ _
    obtain ⟨hu1, hu2⟩ := mem_Ico.mp hu
    have hu3: u ≤ a + ⌊S/4⌋₊ := by unfold H at hu2; omega
    have hu4: (u:ℝ) ≤ a + (⌊S/4⌋₊:ℝ) := by exact_mod_cast hu3
    have hs: S ≤ ‖shiftSum α N u‖ + 2 * ((u:ℝ) - a) := shift_le α N a u hu1
    linarith [Nat.floor_le (show 0 ≤ S/4 by positivity)]
  rw [hcard] at hm
  have hle := mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (by positivity) hlow 2).trans hm) hY
  have hr := row_total hN hYN hn
  have hr' := mul_le_mul_of_nonneg_left hr
    (show 0 ≤ (momentCount 36 N:ℝ) * (((36:ℕ):ℝ) + 1)^7 * (N:ℝ)^28 * H * 2 by positivity)
  apply le_of_mul_le_mul_left _ hH0
  change (H:ℝ) * (Y * S^73) ≤ _
  calc
    _ = (2:ℝ)^74 * (S/4) * (Y * H * ((S/2)^36)^2) := by ring
    _ ≤ (2:ℝ)^74 * H * (Y * H * ((S/2)^36)^2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH (by positivity)) (by positivity)
    _ ≤ _ := by
      push_cast at hle hr'
      linear_combination 2^74 * hle + 2^74 * hr'

end PrimeNinth

namespace PrimeNinth

def Critical: Prop := ∀ η: ℝ, 0 < η → ∃ C: ℝ, 0 < C ∧ ∀ N: ℕ, 1 ≤ N →
  (momentCount 36 N:ℝ) ≤ C * (N:ℝ)^((36:ℝ) + η)

theorem log_bound {x η: ℝ} (hx: 1 ≤ x) (hη: 0 < η) :
    1 + Real.log x ≤ (1 + 1 / η) * x^η := by
  calc
    _ ≤ x^η + x^η / η :=
      add_le_add (Real.one_le_rpow hx hη.le) (Real.log_le_rpow_div (by linarith) hη)
    _ = _ := by ring

theorem weyl_estimate (hc: Critical) (η:ℝ) (hη: 0 < η) :
    ∃ C: ℝ, 0 < C ∧ ∀ (α Y:ℝ) (N a:ℕ), 1 ≤ N → 0 ≤ Y → Y ≤ N →
      NoSmall (9 * α) Y N →
        Y * ‖shiftSum α N a‖^73 ≤ C * (N:ℝ)^((73:ℝ) + η) := by
  have hη' := half_pos hη
  obtain ⟨K,hK,hk⟩ := hc _ hη'
  refine ⟨(2^74 * 37^7 * 160) * K * (1+1/(η/2)),by positivity, ?_⟩
  intro α Y N a hN hY hYN hn
  have hN': 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hNp: 0 < (N:ℝ) := by positivity
  refine (weyl_power hN hY hYN hn a).trans ?_
  have hl := Real.log_nonneg hN'
  refine (mul_le_mul
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hk _ hN)
      (by positivity: (0:ℝ) ≤ 2^74 * 37^7 * 160)) (by positivity: 0 ≤ (N:ℝ)^37))
    (log_bound hN' hη') (by positivity) (by positivity)).trans_eq ?_
  rw [show (73:ℝ) + η = (36 + η/2) + 37 + η/2 by ring,
    Real.rpow_add hNp (36 + η/2 + 37), Real.rpow_add hNp (36 + η/2), Real.rpow_ofNat]
  ring

end PrimeNinth

namespace PrimeNinth

open Finset

theorem minor_all {x α: ℝ} (hx: 2 ≤ x) (hm: ∀ a q, ¬Approximation x α a q)
    (a:ℤ) (q:ℕ) (hq: 0 < q) :
    x^(12/25:ℝ) ≤ height x α a q := by
  let r := Rat.divInt a q
  have hp: 0 < x := by linarith
  have hr: 1 ≤ r.den := r.den_pos
  have hg: Int.gcd r.num r.den = 1 := by
    rw [Int.gcd, Int.natAbs_natCast]
    exact r.reduced
  have hl: x^(12/25:ℝ) < height x α r.num r.den :=
    lt_of_not_ge fun h => hm _ _ ⟨hr,hg,h⟩
  obtain ⟨k,hk,_,he,ha⟩ := clear_fraction (r := r) hq rfl
  have heq: height x α a q = (k:ℝ) * height x α r.num r.den := by
    unfold height
    rw [he,ha, Nat.cast_mul,Int.cast_mul,Int.cast_natCast, mul_assoc,← mul_sub,
      abs_mul, Nat.abs_cast]
    ring
  rw [heq]
  exact hl.le.trans (le_mul_of_one_le_left (by unfold height; positivity) (by exact_mod_cast hk))

noncomputable def scale (x:ℝ) (N:ℕ): ℝ :=
  x^(12/25:ℝ) * ((N:ℝ) / (2*x))^9 / 9

theorem scale_le {x: ℝ} (hx: 2 ≤ x) {N: ℕ} (h: (N:ℝ) ≤ 2*x): scale x N ≤ N := by
  have hp: 0 < x := by linarith
  have hu: (N:ℝ) / (2*x) ≤ 1 := (div_le_one (by positivity)).mpr h
  have hv := pow_le_of_le_one (by positivity: 0 ≤ (N:ℝ)/(2*x)) hu (by decide: (9:ℕ) ≠ 0)
  have hw := Real.rpow_le_self_of_one_le (by linarith: 1 ≤ x) (by norm_num: (12/25:ℝ) ≤ 1)
  have ht := mul_le_mul (hw.trans (by linarith: x ≤ 2*x)) hv (by positivity) (by positivity)
  rw [mul_div_cancel₀ _ (by positivity: 2*x ≠ 0)] at ht
  unfold scale
  linarith [Nat.cast_nonneg (α := ℝ) N]

set_option maxHeartbeats 800000 in
theorem minor_nosmall {x α: ℝ} (hx: 2 ≤ x) (hm: ∀ a q, ¬Approximation x α a q)
    (d N:ℕ) (hd: 1 ≤ d) (hN: 1 ≤ N) (hdN: (d:ℝ) * N ≤ 2*x) :
    NoSmall (9 * (α * (d:ℝ)^9)) (scale x N) N := by
  intro r
  have hp: 0 < x := by linarith
  have hpN: 0 < (N:ℝ) := by positivity
  have hd': 0 < (d:ℝ) := by positivity
  have hr := r.den_pos
  have hh := minor_all hx hm r.num (9 * d^9 * r.den) (by positivity)
  unfold height at hh
  push_cast at hh
  let v: ℝ := 9 * (α * (d:ℝ)^9) * r.den - r.num
  rw [show (9:ℝ) * (d:ℝ)^9 * r.den * α - r.num = v by unfold v; ring] at hh
  have hdn := pow_le_pow_left₀ (by positivity) hdN 9
  rw [mul_pow] at hdn
  have ha := mul_le_mul_of_nonneg_right hdn (Nat.cast_nonneg (α := ℝ) r.den)
  have hb := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hp.le (by linarith: x ≤ 2*x) 9) (abs_nonneg v)
  change scale x N ≤ (r.den:ℝ) + (N:ℝ)^9 * |v|
  unfold scale
  rw [div_pow,← mul_div_assoc]
  field_simp
  nlinarith only [ha, mul_le_mul_of_nonneg_right hh (show 0 ≤ (N:ℝ)^9 by positivity),
    mul_le_mul_of_nonneg_right hb (show 0 ≤ (N:ℝ)^9 by positivity),
    show 0 ≤ (N:ℝ)^9 * (2*x)^9 * |v| by positivity]

end PrimeNinth

namespace PrimeNinth
set_option maxHeartbeats 2400000 in
theorem minor_weyl (hc: Critical) :
    ∃ K: ℝ, 0 < K ∧ ∀ x α: ℝ, 2 ≤ x → (∀ a q, ¬Approximation x α a q) →
      ∀ d: ℕ, 1 ≤ d → (d:ℝ) ≤ x^(1/50:ℝ) →
      ∀ N a: ℕ, (d:ℝ) * N ≤ 2*x →
        d * ‖shiftSum (α * (d:ℝ)^9) N a‖ ≤ K * x^(1 - 1/260:ℝ) := by
  obtain ⟨C,hC,hc'⟩ := weyl_estimate hc (1/100) (by norm_num)
  let K := 1 + 9 * C * 2^74
  have hK: 1 ≤ K := by unfold K; linarith
  have hk: 0 < K := by linarith
  refine ⟨K,hk,?_⟩
  intro x α hx hm d hd hdx N a hdN
  have hp: 0 < x := by linarith
  have h1: (1:ℝ) ≤ x := by linarith
  by_cases hN: N = 0
  · subst N
    simp [shiftSum]
    positivity
  have hn: 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
  have hn': 0 < (N:ℝ) := by positivity
  have hd': 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hn2: (N:ℝ) ≤ 2 * x := (le_mul_of_one_le_left hn'.le hd').trans hdN
  let S := ‖shiftSum (α * (d:ℝ)^9) N a‖
  have hw: scale x N * S^73 ≤ C * (N:ℝ)^((73:ℝ) + 1/100) :=
    hc' _ _ _ _ hn (by unfold scale; positivity) (scale_le hx hn2) (minor_nosmall hx hm d N hd hn hdN)
  have hu: x^(12/25:ℝ) * S^73 ≤
      9 * C * (2*x)^9 * (N:ℝ)^64 * (N:ℝ)^(1/100:ℝ) := by
    unfold scale at hw
    rw [Real.rpow_add hn', Real.rpow_ofNat, div_pow] at hw
    field_simp at hw
    linarith only [hw]
  have hd9: (d:ℝ)^9 ≤ x^(9/50:ℝ) := by
    refine (pow_le_pow_left₀ (by positivity) hdx 9).trans_eq ?_
    rw [← Real.rpow_mul_natCast hp.le]
    norm_num
  have ha: (N:ℝ)^(1/100:ℝ) ≤ 2 * x^(1/100:ℝ) := by
    refine (Real.rpow_le_rpow hn'.le hn2 (by norm_num: (0:ℝ) ≤ 1/100)).trans ?_
    rw [Real.mul_rpow (by norm_num) hp.le]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num))
      (by positivity)
  apply le_of_pow_le_pow_left₀ (by decide: (73:ℕ) ≠ 0) (by positivity)
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hp (12/25))
  have hb: 9 * C * 2^74 ≤ K^73 :=
    (show 9 * C * 2^74 ≤ K by unfold K; linarith).trans (le_self_pow₀ hK (by decide))
  calc
    x^(12/25:ℝ) * ((d:ℝ)*S)^73 = (x^(12/25:ℝ) * S^73) * (d:ℝ)^73 := by ring
    _ ≤ (9 * C * (2*x)^9 * (N:ℝ)^64 * (N:ℝ)^(1/100:ℝ)) * (d:ℝ)^73 :=
      mul_le_mul_of_nonneg_right hu (by positivity)
    _ = 9 * C * (2*x)^9 * ((d:ℝ)*N)^64 * (d:ℝ)^9 * (N:ℝ)^(1/100:ℝ) := by ring
    _ ≤ 9 * C * (2*x)^9 * (2*x)^64 * x^(9/50:ℝ) * (2 * x^(1/100:ℝ)) := by gcongr
    _ = 9 * C * 2^74 * x^((73:ℝ) + 9/50 + 1/100) := by
      rw [Real.rpow_add hp, Real.rpow_add hp, Real.rpow_ofNat]
      ring
    _ ≤ K^73 * x^(12/25 + (1-1/260)*(73:ℕ):ℝ) :=
      mul_le_mul hb (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)) (by positivity) (by positivity)
    _ = x^(12/25:ℝ) * (K * x^(1-1/260:ℝ))^73 := by
      rw [Real.rpow_add hp, Real.rpow_mul_natCast hp.le]
      ring

end PrimeNinth

namespace PrimeNinth
open Finset ArithmeticFunction

theorem window_unit_sum {x α: ℝ} {t d k: ℕ} (hd: 1 ≤ d) :
    (∑ i ∈ Icc 1 k, window x α 1 t (d*i)) =
      shiftSum (α * (d:ℝ)^9) (min k (t/d) - ⌊x⌋₊/d) (⌊x⌋₊/d) := by
  let a := ⌊x⌋₊ / d
  let b := min k (t/d)
  have he: (Icc 1 k).filter (fun i => d*i ∈ Ioc ⌊x⌋₊ t) = Ioc a b := by
    ext i
    simp only [a,b,mem_filter,mem_Icc,mem_Ioc,le_min_iff,Nat.div_lt_iff_lt_mul hd,
      Nat.le_div_iff_mul_le hd, mul_comm i d]
    constructor
    · exact fun h => ⟨h.2.1,h.1.2,h.2.2⟩
    · rintro ⟨hi,hi',hit⟩
      exact ⟨⟨Nat.pos_of_ne_zero (by intro h; simp [h] at hi),hi'⟩,hi,hit⟩
  simp only [window,← sum_filter,he]
  simp only [unitPhase, if_pos (Nat.coprime_one_right _)]
  rw [← Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sum_range, Nat.add_sub_add_right,
    ← Fin.sum_univ_eq_sum_range, shiftSum]
  refine sum_congr rfl fun i _ => ?_
  unfold phase e
  push_cast
  apply congrArg Complex.exp
  unfold a
  ring

theorem abel_log {k: ℕ} {L B: ℝ} (hL: 0 ≤ L) (hk: Real.log k ≤ L)
    (_hB: 0 ≤ B) (f: ℕ → ℂ) (hf: ∀ j ≤ k, ‖∑ i ∈ Icc 1 j, f i‖ ≤ B) :
    ‖∑ i ∈ Icc 1 k, Real.log i • f i‖ ≤ 2 * L * B := by
  let w: ℕ → ℝ := fun i => max (L - Real.log (max (i:ℝ) 1)) 0
  have hw (i:ℕ) (_: 0 ≤ i): w (i+1) ≤ w i := by
    refine max_le_max (sub_le_sub_left (Real.log_le_log (by positivity) ?_) _) le_rfl
    exact max_le_max (by norm_cast; omega) le_rfl
  have he (j:ℕ): Ioc 0 j = Icc 1 j := by ext i; simp; omega
  have h := abel_bound (Nat.zero_le k) w f (fun _ _ => le_max_right _ _) hw B (by
    intro j _ hj
    rw [he]
    exact hf j hj)
  rw [he, show w 0 = L by simp [w,hL]] at h
  have hs: (∑ i ∈ Icc 1 k, Real.log i • f i) =
      L • (∑ i ∈ Icc 1 k, f i) - (∑ i ∈ Icc 1 k, w i • f i) := by
    rw [smul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hi': (1:ℝ) ≤ i := by exact_mod_cast (mem_Icc.mp hi).1
    have hiL := (Real.log_le_log (by linarith: 0 < (i:ℝ))
      (Nat.cast_le.mpr (mem_Icc.mp hi).2)).trans hk
    rw [← sub_smul, show w i = L - Real.log i by
      unfold w; rw [max_eq_left hi', max_eq_left (sub_nonneg.mpr hiL)],
      sub_sub_cancel]
  rw [hs]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hL]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hf k le_rfl) hL) h).trans_eq (by ring)

end PrimeNinth

namespace PrimeNinth
open Finset ArithmeticFunction

theorem typeI_sum_le {x α B: ℝ} {t Q: ℕ} (hx: 2 ≤ x) (hB: 0 ≤ B)
    (h: ∀ d: ℕ, 1 ≤ d → (d:ℝ) ≤ x^(1/50:ℝ) →
       ∀ k ≤ ⌊2*x/d⌋₊, ‖∑ i ∈ Icc 1 k, window x α Q t (d*i)‖ ≤ B * (d:ℝ)⁻¹) :
    typeI x α Q t ≤ 3 * B * (1 + Real.log (2*x))^2 := by
  let L := 1 + Real.log (2*x)
  have h1: 1 ≤ x := by linarith
  have hp: 0 < x := by linarith
  have h2 := Real.log_nonneg (show 1 ≤ 2*x by linarith)
  have hL: 0 ≤ L := by unfold L; linarith
  have hu: 1 ≤ cutoff x := Real.one_le_rpow h1 (by norm_num)
  have hus: cutoff x * cutoff x = x^(1/50:ℝ) := by
    unfold cutoff
    rw [← Real.rpow_add hp]
    norm_num
  have hu': cutoff x ≤ x^(1/50:ℝ) :=
    (le_mul_of_one_le_right (by linarith) hu).trans_eq hus
  have hux: x^(1/50:ℝ) ≤ 2*x :=
    (Real.rpow_le_self_of_one_le h1 (by norm_num)).trans (by linarith)
  have hlog (n:ℕ) (hn: (n:ℝ) ≤ 2*x): Real.log n ≤ L := by
    by_cases hn0: n = 0
    · simpa [hn0] using hL
    exact (Real.log_le_log (by positivity) hn).trans (by unfold L; linarith)
  have hsum (M:ℝ) (hM: 1 ≤ M) (hMx: M ≤ x^(1/50:ℝ)) :
      (∑ i ∈ Icc 1 ⌊M⌋₊, (i:ℝ)⁻¹) ≤ L := by
    have hn: 1 ≤ ⌊M⌋₊ := Nat.le_floor (by simpa using hM)
    have ht := harmonic_le_one_add_log ⌊M⌋₊
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at ht
    exact ht.trans (add_le_add le_rfl (Real.log_le_log (by positivity)
      ((Nat.floor_le (by linarith)).trans (hMx.trans hux))))
  have ha: ‖vaughanSumTypeIOne (cutoff x) (cutoff x) (2*x) (window x α Q t)‖ ≤ L * B * L := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (hsum _ (one_le_mul_of_one_le_of_one_le hu hu) hus.le) (by positivity: 0 ≤ L*B))
    rw [mul_sum]
    refine sum_le_sum fun d hd => ?_
    obtain ⟨hd1,hd2⟩ := mem_Icc.mp hd
    have hdx := (Nat.cast_le.mpr hd2).trans
      ((Nat.floor_le (by positivity: 0 ≤ cutoff x * cutoff x)).trans hus.le)
    rw [norm_smul,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul ((abs_vaughanWeightA_le_log _ _ hd1).trans (hlog d (hdx.trans hux)))
      (h _ hd1 hdx _ le_rfl) (norm_nonneg _) hL
  have hb: ‖vaughanSumTypeITwo (cutoff x) (2*x) (window x α Q t)‖ ≤ 2 * L * B * L := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hsum _ hu hu') (by positivity: 0 ≤ 2*L*B))
    rw [mul_sum]
    refine sum_le_sum fun d hd => ?_
    obtain ⟨hd1,hd2⟩ := mem_Icc.mp hd
    have hdx := (Nat.cast_le.mpr hd2).trans ((Nat.floor_le (by linarith)).trans hu')
    have hd': (1:ℝ) ≤ d := by exact_mod_cast hd1
    have hdz: 0 < (d:ℝ) := by linarith
    rw [norm_smul,Real.norm_eq_abs,mul_assoc (2 * L)]
    have hm: |(moebius d:ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
    refine (mul_le_of_le_one_left (norm_nonneg _) hm).trans ?_
    apply abel_log hL _ (by positivity) _ (h d hd1 hdx)
    exact hlog _ ((Nat.floor_le (by positivity)).trans (div_le_self (by positivity) hd'))
  exact (add_le_add ha hb).trans_eq (by unfold L; ring)

theorem minorI_of_critical (hc: Critical): MinorBound typeI := by
  obtain ⟨K,hK,h⟩ := minor_weyl hc
  intro ε he _
  refine ⟨3 * K * (6002:ℝ)^2,by positivity, ?_⟩
  intro x α hx hm t _ _
  have hp: 0 < x := by linarith
  have h1: 1 ≤ x := by linarith
  have hg: 1 + Real.log (2*x) ≤ 6002 * x^(1/3000:ℝ) := by
    refine (log_bound (by linarith: 1 ≤ 2*x) (by norm_num: (0:ℝ) < 1/3000)).trans ?_
    rw [Real.mul_rpow (by norm_num) hp.le,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hh := Real.rpow_le_self_of_one_le (by norm_num: (1:ℝ) ≤ 2)
      (by norm_num: (1/3000:ℝ) ≤ 1)
    linarith
  have hl := Real.log_nonneg (show 1 ≤ 2*x by linarith)
  refine (typeI_sum_le (B := K * x^(1-1/260:ℝ)) hx (by positivity) ?_).trans ?_
  · intro d hd hdx k hk
    rw [window_unit_sum hd,← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    apply h x α hx hm d hd hdx
    have hk': (k:ℝ) ≤ 2*x/d := (Nat.cast_le.mpr hk).trans (Nat.floor_le (by positivity))
    rw [mul_comm]
    apply (le_div_iff₀ (by positivity)).mp
    exact (Nat.cast_le.mpr ((Nat.sub_le _ _).trans (min_le_left _ _))).trans hk'
  · calc
      _ ≤ 3 * (K * x^(1 - 1/260:ℝ)) * (6002 * x^(1/3000:ℝ))^2 := by gcongr
      _ = 3 * K * (6002:ℝ)^2 * x^(1-1/260+1/3000+1/3000:ℝ) := by
        rw [Real.rpow_add hp (1-1/260+1/3000),Real.rpow_add hp (1-1/260)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 (by
        unfold σ₉; norm_num; linarith)) (by positivity)

end PrimeNinth

namespace PrimeNinth
open Finset

def torsion (G: Type*) [CommGroup G] [DecidableEq G] [Fintype G]: Finset G :=
  univ.filter fun x => x^9 = 1

theorem torsion_prod {G H K: Type*} [CommGroup G] [CommGroup H] [CommGroup K]
    [DecidableEq G] [DecidableEq H] [DecidableEq K] [Fintype G] [Fintype H] [Fintype K]
    (e: G ≃* H × K) :
    (torsion G).card ≤ (torsion H).card * (torsion K).card := by
  rw [← card_product]
  apply card_le_card_of_injOn e _ e.injective.injOn
  intro x hx
  have h: (e x)^9 = 1 := by rw [← map_pow, (mem_filter.mp hx).2, map_one]
  exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, congrArg Prod.fst h⟩,
    mem_filter.mpr ⟨mem_univ _, congrArg Prod.snd h⟩⟩

theorem torsion_two (n:ℕ) :
    (torsion (ZMod (2^(n+1)))ˣ).card ≤ 9 := by
  have hc: (Nat.card (ZMod (2^(n+1)))ˣ).Coprime 9 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow_succ Nat.prime_two, show 2 - 1 = (1:ℕ) by decide, mul_one]
    exact (show Nat.Coprime 2 9 by decide).pow_left _
  have hs: torsion (ZMod (2^(n+1)))ˣ ⊆ {1} := by
    intro x hx
    exact mem_singleton.mpr (hc.pow_left_bijective.injective
      ((mem_filter.mp hx).2.trans (one_pow 9).symm))
  exact (card_le_card hs).trans (by simp)

theorem torsion_card (q:ℕ) [NeZero q] :
    (torsion (ZMod q)ˣ).card ≤ 9^q.primeFactors.card := by
  revert q
  apply Nat.recOnPosPrimePosCoprime
  · intro p n hp hn _
    rw [Nat.primeFactors_prime_pow hn.ne' hp, card_singleton, pow_one]
    by_cases h: p = 2
    · subst p
      cases n with
      | zero => omega
      | succ m => exact torsion_two m
    have := ZMod.isCyclic_units_of_prime_pow p hp h n
    exact IsCyclic.card_pow_eq_one_le (by decide)
  · intro h; exact (h.out rfl).elim
  · intro _
    exact (card_filter_le _ _).trans (by simp)
  · intro a b ha hb hc ia ib _
    have: NeZero a := ⟨by omega⟩
    have: NeZero b := ⟨by omega⟩
    rw [hc.primeFactors_mul,card_union_of_disjoint hc.disjoint_primeFactors,pow_add]
    let e := (Units.mapEquiv (ZMod.chineseRemainder hc).toMulEquiv).trans .prodUnits
    exact (torsion_prod e).trans (Nat.mul_le_mul ia ib)

theorem torsion_slow {ε: ℝ} (he: 0 < ε) :
    ∃ C: ℝ, 0 < C ∧ ∀ (q:ℕ) [NeZero q],
      ((torsion (ZMod q)ˣ).card:ℝ) ≤ C * (q:ℝ)^ε := by
  obtain ⟨B,hB⟩ := exists_nat_gt ((9:ℝ)^ε⁻¹)
  refine ⟨9^B,by positivity, ?_⟩
  intro q hq
  have h: ((torsion (ZMod q)ˣ).card:ℝ) ≤ (9:ℝ)^q.primeFactors.card := by
    exact_mod_cast torsion_card q
  let A := q.primeFactors.filter (fun p => p < B)
  let D := q.primeFactors.filter (fun p => ¬p < B)
  have hAD: A.card + D.card = q.primeFactors.card := card_filter_add_card_filter_not _
  have hA: A.card ≤ B := by
    have hs: A ⊆ range B := fun i hi => mem_range.mpr (mem_filter.mp hi).2
    exact (card_le_card hs).trans_eq (card_range _)
  have hd (p) (hp: p ∈ D): 9 ≤ (p:ℝ)^ε := by
    have h1: (B:ℝ) ≤ p := by exact_mod_cast le_of_not_gt (mem_filter.mp hp).2
    simpa [← Real.rpow_mul (by norm_num: (0:ℝ) ≤ 9), he.ne'] using
      Real.rpow_le_rpow (by positivity) (hB.le.trans h1) he.le
  have hD: ∏ p ∈ D, p ≤ q := by
    refine Nat.le_of_dvd (NeZero.pos _) ?_
    exact (prod_dvd_prod_of_subset D q.primeFactors (fun p => p) (filter_subset _ _)).trans q.prod_primeFactors_dvd
  apply h.trans
  rw [← hAD, pow_add]
  refine mul_le_mul (pow_le_pow_right₀ (by norm_num) hA) ?_ (by positivity) (by positivity)
  calc
    (9:ℝ)^D.card = ∏ _ ∈ D, (9:ℝ) := (prod_const _).symm
    _ ≤ ∏ p ∈ D, (p:ℝ)^ε := prod_le_prod (fun _ _ => by norm_num) hd
    _ = (↑(∏ p ∈ D, p):ℝ)^ε := by
      rw [Real.finsetProd_rpow D (fun p => (p:ℝ)) (by intros; positivity),Nat.cast_prod]
    _ ≤ (q:ℝ)^ε := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hD) he.le

end PrimeNinth

namespace PrimeNinth
open Finset MeasureTheory
open scoped ComplexConjugate

theorem sum_pow_nine_le {G: Type*} [CommGroup G] [DecidableEq G] [Fintype G]
    (f: G → ℝ) (hf: ∀ a, 0 ≤ f a) :
    (∑ x, f (x^9)) ≤ (torsion G).card * ∑ y, f y := by
  rw [← sum_fiberwise univ (fun x: G => x^9) (fun x => f (x^9)), mul_sum]
  refine sum_le_sum fun y _ => ?_
  let A := univ.filter fun x: G => x^9 = y
  have hg: ∀ x ∈ A, f (x^9) = f y := fun _ hx => congrArg _ (mem_filter.mp hx).2
  have hA: A.card ≤ (torsion G).card := by
    by_cases he: A.Nonempty
    · obtain ⟨z,hz⟩ := he
      apply card_le_card_of_injOn (fun x => x / z)
      · intro x hx
        exact mem_filter.mpr ⟨mem_univ _, by
          rw [div_pow,(mem_filter.mp hx).2,(mem_filter.mp hz).2,div_self']⟩
      · exact (Equiv.divRight z).injective.injOn
    · simp [not_nonempty_iff_eq_empty.mp he]
  rw [sum_congr rfl hg, sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hA) (hf y)

noncomputable def complete (q:ℕ) [NeZero q] (a: ZMod q): ℂ :=
  ∑ u: (ZMod q)ˣ, zmodChar q (a * (u: ZMod q)^9)

theorem complete_invariance {q: ℕ} [NeZero q] (a: ZMod q) (u: (ZMod q)ˣ) :
    complete q (a * (u: ZMod q)^9) = complete q a := by
  refine Fintype.sum_equiv (Equiv.mulLeft u) _ _ (fun v => ?_)
  simp only [show Equiv.mulLeft u v = u * v from rfl,Units.val_mul,mul_pow,mul_assoc]

theorem complete_parseval (q:ℕ) [NeZero q] :
    ∑ a, ‖complete q a‖^2 =
      (q:ℝ) * (Fintype.card (ZMod q)ˣ:ℝ) * (torsion (ZMod q)ˣ).card := by
  let G := (ZMod q)ˣ
  have hf (x: G) :
      ∑ y: G, (if (x: ZMod q)^9 = (y: ZMod q)^9 then (q:ℂ) else 0) =
        (torsion G).card * (q:ℂ) := by
    calc
      _ = ∑ z: G, (if z^9 = 1 then (q:ℂ) else 0) := by
        refine (Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun z => ?_).symm
        have he: (x: ZMod q)^9 = ((↑(x * z): ZMod q))^9 ↔ z^9 = 1 := by
          rw [← Units.val_pow_eq_pow_val,← Units.val_pow_eq_pow_val, Units.val_inj,mul_pow]
          exact ⟨fun h => mul_left_cancel ((mul_one _).trans h).symm, fun h => by rw [h,mul_one]⟩
        simp only [show Equiv.mulLeft x z = x * z from rfl,he]
      _ = _ := by rw [← sum_filter, sum_const,nsmul_eq_mul]; rfl
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,← Complex.normSq_eq_norm_sq,← Complex.mul_conj, complete,
    map_sum, mul_sum, sum_mul]
  rw [sum_comm]
  push_cast
  have rhs: (q:ℂ) * (Fintype.card G:ℂ) * (torsion G).card =
      ∑ _x: G, (torsion G).card * (q:ℂ) := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    ring
  rw [rhs]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm,← hf x]
  refine sum_congr rfl fun y _ => ?_
  simp only [← zmodChar_neg,← zmodChar_add,← sub_eq_add_neg,← mul_sub]
  simp_rw [mul_comm _ ((y: ZMod q)^9 - (x: ZMod q)^9)]
  simp only [sum_zmodChar_mul, sub_eq_zero, eq_comm]

theorem complete_sq {q: ℕ} [NeZero q] (a: (ZMod q)ˣ) :
    ‖complete q a‖^2 ≤ (q:ℝ) * ((torsion (ZMod q)ˣ).card:ℝ)^2 := by
  let G := (ZMod q)ˣ
  let F := fun x: G => ‖complete q ((a: ZMod q) * x)‖^2
  have h := sum_pow_nine_le F (fun _ => sq_nonneg _)
  have he (x: G): F (x^9) = ‖complete q a‖^2 := by
    unfold F
    rw [Units.val_pow_eq_pow_val, complete_invariance]
  simp_rw [he] at h
  rw [sum_const, nsmul_eq_mul, card_univ] at h
  have inj: Function.Injective (fun x: G => (a: ZMod q) * (x: ZMod q)) := by
    intro x y heq
    exact mul_left_cancel (a := a) (Units.ext heq)
  have hh: (∑ x: G, F x) ≤ ∑ b, ‖complete q b‖^2 := by
    unfold F
    refine le_trans (b := ∑ b ∈ (univ.image (fun x: G => (a: ZMod q) * (x: ZMod q))),
      ‖complete q b‖^2) ?_ ?_
    · rw [sum_image inj.injOn]
    · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card G by positivity)
  refine h.trans ((mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_)
  rw [complete_parseval]
  unfold G
  ring

end PrimeNinth

namespace PrimeNinth
open Finset MeasureTheory

noncomputable def modphase (q:ℕ) (a: ZMod q) (j:ℕ): ℂ :=
  if j.Coprime q then zmodChar q (a * (j:ZMod q)^9) else 0

theorem modphase_norm {q: ℕ} (a: ZMod q) (j:ℕ): ‖modphase q a j‖ ≤ 1 := by
  unfold modphase
  split <;> simp

theorem modphase_period {q: ℕ} (a: ZMod q) (j:ℕ) :
    modphase q a (q+j) = modphase q a j := by
  simp [modphase, Nat.coprime_add_self_left, add_comm q j]

theorem modphase_sum {q: ℕ} [NeZero q] (a: ZMod q) :
    ∑ j ∈ range q, modphase q a j = complete q a := by
  unfold modphase complete
  rw [← sum_filter]
  symm
  refine sum_bij (fun u _ => (u: ZMod q).val) ?_ ?_ ?_ ?_
  · intro u _
    exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), (ZMod.unitsEquivCoprime u).property⟩
  · intro u _ v _ h
    exact Units.ext (ZMod.val_injective q h)
  · intro j hj
    obtain ⟨h,hj⟩ := mem_filter.mp hj
    exact ⟨ZMod.unitOfCoprime j hj,mem_univ _,by
      rw [ZMod.coe_unitOfCoprime,ZMod.val_natCast_of_lt (mem_range.mp h)]⟩
  · intro u _
    rw [ZMod.natCast_zmod_val]

theorem norm_mean_le_one {q: ℕ} [NeZero q] (a: ZMod q) :
    ‖complete q a / (q:ℂ)‖ ≤ 1 := by
  have hq := NeZero.pos q
  rw [norm_div,Complex.norm_natCast,div_le_one (by positivity),← modphase_sum]
  exact (norm_sum_le _ _).trans ((sum_le_sum (fun j _ => modphase_norm a j)).trans_eq (by simp))

theorem residue_bound {q: ℕ} [NeZero q] (a: ZMod q) (n:ℕ) :
    ‖∑ j ∈ range n, (modphase q a j - complete q a / (q:ℂ))‖ ≤ 2 * (q:ℝ) := by
  have hq := NeZero.pos q
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn: n < q
    · refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _ ∈ range n, (1 + 1:ℝ) := sum_le_sum fun i _ =>
          (norm_sub_le _ _).trans (add_le_add (modphase_norm _ _) (norm_mean_le_one _))
        _ ≤ _ := by
          rw [sum_const,card_range,nsmul_eq_mul]
          linarith [show (n:ℝ) < q by exact_mod_cast hn]
    · have hz: (∑ j ∈ range q, (modphase q a j - complete q a / (q:ℂ))) = 0 := by
        rw [sum_sub_distrib,modphase_sum,sum_const,nsmul_eq_mul,card_range,
          mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne q): (q:ℂ) ≠ 0), sub_self]
      conv_lhs => arg 1; arg 1; rw [show n = q + (n-q) by omega]
      rw [sum_range_add,hz,zero_add]
      simp_rw [modphase_period]
      exact ih (n-q) (by omega)

end PrimeNinth

namespace PrimeNinth
open Finset
open scoped ComplexConjugate

theorem e_lip (s t:ℝ): ‖e s - e t‖ ≤ 8 * |s-t| := by
  have h: e s - e t = (e (s-t) - 1) * e t := by
    rw [sub_mul, one_mul,← e_add, sub_add_cancel]
  rw [h,norm_mul,e_norm,mul_one,e, mul_comm _ Complex.I]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity: 0 < 2 * Real.pi)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)

theorem partial_weight {m n: ℕ} (hmn: m ≤ n) (w f: ℕ → ℂ) (V: ℕ → ℝ)
    (hV: ∀ i, m ≤ i → i < n → ‖w (i+1) - w i‖ ≤ V (i+1) - V i)
    (B:ℝ) (_hB: 0 ≤ B) (hf: ∀ t, m ≤ t → t ≤ n → ‖∑ i ∈ Ioc m t, f i‖ ≤ B) :
    ‖∑ i ∈ Ioc m n, w i * f i‖ ≤ (‖w n‖ + (V n - V m)) * B := by
  have aux (k:ℕ) (hk: m ≤ k) (hkn: k ≤ n) :
      ‖(∑ i ∈ Ioc m k, w i * f i) - w k * ∑ i ∈ Ioc m k, f i‖ ≤ (V k - V m) * B := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k h ih =>
      have ih' := ih (by omega)
      rw [sum_Ioc_succ_top h, sum_Ioc_succ_top h, mul_add, add_sub_add_right_eq_sub]
      rw [show (∑ i ∈ Ioc m k, w i * f i) - w (k+1) * ∑ i ∈ Ioc m k, f i =
          ((∑ i ∈ Ioc m k, w i * f i) - w k * ∑ i ∈ Ioc m k, f i) +
            (w k - w (k+1)) * ∑ i ∈ Ioc m k, f i by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_sub_rev (w k) (w (k+1))]
      have ht := hV k h hkn
      exact (add_le_add ih' (mul_le_mul ht (hf k h (by omega))
        (norm_nonneg _) ((norm_nonneg _).trans ht))).trans_eq (by ring)
  have h := norm_add_le ((∑ i ∈ Ioc m n, w i * f i) - w n * ∑ i ∈ Ioc m n, f i)
    (w n * ∑ i ∈ Ioc m n, f i)
  rw [sub_add_cancel, norm_mul] at h
  exact h.trans ((add_le_add (aux n hmn le_rfl)
    (mul_le_mul_of_nonneg_left (hf n hmn le_rfl) (norm_nonneg _))).trans_eq (by ring))

theorem partial_monotone {m n: ℕ} (hmn: m ≤ n) (w f: ℕ → ℂ) (V: ℕ → ℝ)
    (hV: ∀ i, m < i → i < n → ‖w (i+1) - w i‖ ≤ V (i+1) - V i)
    (B:ℝ) (hB: 0 ≤ B) (hf: ∀ t, m ≤ t → t ≤ n → ‖∑ i ∈ Ioc m t, f i‖ ≤ B)
    (hmn': m < n) :
    ‖∑ i ∈ Ioc m n, w i * f i‖ ≤ (‖w n‖ + (V n - V (m+1))) * B := by
  let W := fun i => w (max i (m+1))
  let U := fun i => V (max i (m+1))
  have h: ∀ i, m ≤ i → i < n → ‖W (i+1) - W i‖ ≤ U (i+1) - U i := by
    intro i hi hin
    rcases hi.eq_or_lt with rfl|hi'
    · simp [W,U]
    simpa only [W,U,max_eq_left (show m+1 ≤ i by omega),max_eq_left (show m+1 ≤ i+1 by omega)]
      using hV i hi' hin
  have hw := partial_weight hmn W f U h B hB hf
  have he: (∑ i ∈ Ioc m n, W i * f i) = ∑ i ∈ Ioc m n, w i * f i := by
    exact sum_congr rfl fun i hi => by simp only [W, max_eq_left (show m+1 ≤ i from (mem_Ioc.mp hi).1)]
  rw [he] at hw
  simpa only [U,W,max_eq_left (show m + 1 ≤ n from hmn'),max_eq_right (Nat.le_succ m)] using hw

end PrimeNinth

namespace PrimeNinth
open Finset

theorem e_lower_small {x: ℝ} (hx: |x| < 1/2): |x| ≤ ‖e x - 1‖ := by
  have hr: round x = 0 := round_eq_zero_iff.mpr ⟨(abs_lt.mp hx).1.le,(abs_lt.mp hx).2⟩
  have h := e_lower x
  rw [hr, Int.cast_zero, sub_zero] at h
  linarith [abs_nonneg x]

theorem reciprocal_lip {s t: ℝ} (hs: 0 < |s|) (hst: |t - s| = |t| - |s|) (ht: |t| < 1/2) :
    ‖(e t - 1)⁻¹ - (e s - 1)⁻¹‖ ≤ -8 / |t| - -8 / |s| := by
  have hle: |s| ≤ |t| := sub_nonneg.mp (hst ▸ abs_nonneg (t-s))
  have hs' := e_lower_small (hle.trans_lt ht)
  have ht' := e_lower_small ht
  have htp := hs.trans_le hle
  have hs0 := norm_pos_iff.mp (hs.trans_le hs')
  have ht0 := norm_pos_iff.mp (htp.trans_le ht')
  rw [show (e t - 1)⁻¹ - (e s - 1)⁻¹ = (e s - e t) / ((e t - 1) * (e s - 1)) by
    field_simp; ring, norm_div, norm_mul]
  refine (div_le_div_of_nonneg_right (e_lip s t) (by positivity)).trans ?_
  refine (div_le_div_of_nonneg_left (by positivity) (mul_pos htp hs)
    (mul_le_mul ht' hs' hs.le (norm_nonneg _))).trans_eq ?_
  rw [abs_sub_comm, hst]
  field_simp
  ring

theorem monotone_phase_sum (m n:ℕ) (f d: ℕ → ℝ) (hmn: m < n)
    (hf: ∀ i, f (i+1) = f i + d i)
    (hp: 0 < |d (m+1)|) (hsmall: |d n| < 1/2)
    (hd: ∀ i j, m < i → i ≤ j → j ≤ n → |d j - d i| = |d j| - |d i|) :
    ‖∑ i ∈ Ioc m n, e (f i)‖ ≤ 18 / |d (m+1)| := by
  have hm (i j) (hi: m < i) (hij: i ≤ j) (hj: j ≤ n): |d i| ≤ |d j| := by
    linarith only [hd i j hi hij hj, abs_nonneg (d j - d i)]
  have hs (i) (hi: m < i) (hin: i ≤ n): |d i| < 1/2 :=
    (hm i n hi hin le_rfl).trans_lt hsmall
  have hpos (i) (hi: m < i) (hin: i ≤ n): 0 < |d i| :=
    hp.trans_le (hm (m+1) i (by omega) hi hin)
  let w (i:ℕ) := (e (d i) - 1)⁻¹
  let g (i:ℕ) := e (f (i+1)) - e (f i)
  let V (i:ℕ) := -8 / |d i|
  have he: (∑ i ∈ Ioc m n, e (f i)) = ∑ i ∈ Ioc m n, w i * g i := by
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    have hn := norm_pos_iff.mp ((hpos i hl hu).trans_le (e_lower_small (hs i hl hu)))
    rw [show g i = (e (d i) - 1) * e (f i) by
      unfold g; rw [hf, e_add, sub_mul,one_mul,mul_comm]]
    exact (inv_mul_cancel_left₀ hn _).symm
  rw [he]
  have hv (i) (hi: m < i) (hin: i < n): ‖w (i+1) - w i‖ ≤ V (i+1) - V i :=
    reciprocal_lip (hpos i hi hin.le) (hd i (i+1) hi (by omega) hin) (hs _ (by omega) hin)
  have hg (t) (ht: m ≤ t) (_: t ≤ n): ‖∑ i ∈ Ioc m t, g i‖ ≤ 2 := by
    have hsum: ∑ i ∈ Ioc m t, g i = e (f (t+1)) - e (f (m+1)) := by
      induction t, ht using Nat.le_induction with
      | base => simp
      | succ k h ih =>
        rw [sum_Ioc_succ_top h, ih (by omega)]
        unfold g
        abel
    rw [hsum]
    exact (norm_sub_le _ _).trans_eq (by rw [e_norm,e_norm]; norm_num)
  refine (partial_monotone hmn.le w g V hv 2 (by norm_num) hg hmn).trans ?_
  have hd' := hpos n hmn le_rfl
  have hw: ‖w n‖ ≤ 1 / |d n| := by
    unfold w; rw [norm_inv, one_div]
    exact inv_anti₀ hd' (e_lower_small hsmall)
  unfold V
  rw [neg_div, neg_div]
  simp only [div_eq_mul_inv] at hw ⊢
  linarith only [hw,inv_pos.mpr hd', inv_pos.mpr hp]

end PrimeNinth

namespace PrimeNinth
open Finset

noncomputable def diff9 (x:ℝ) := (x+1)^9-x^9

theorem diff9_expand (x:ℝ) :
    diff9 x = 9*x^8 + 36*x^7 + 84*x^6 + 126*x^5 + 126*x^4 + 84*x^3 + 36*x^2 + 9*x + 1 := by
  unfold diff9; ring

theorem diff9_mono {x y: ℝ} (h: 0 ≤ x) (hh: x ≤ y): diff9 x ≤ diff9 y := by
  rw [diff9_expand,diff9_expand]
  gcongr

theorem diff9_lo {x: ℝ} (h: 0 ≤ x): x^8 ≤ diff9 x := by
  rw [diff9_expand]
  linarith [show 0 ≤ 8*x^8 + 36*x^7 + 84*x^6 + 126*x^5 + 126*x^4 + 84*x^3 + 36*x^2 + 9*x + 1
    by positivity]

theorem diff9_hi {R y: ℝ} (hr: 1 ≤ R) (hy: 0 ≤ y) (h: y ≤ 4*R) :
    diff9 y ≤ 40000000 * R^8 := by
  have hp: 0 < R := by linarith
  have h4: (1:ℝ) ≤ 4*R := by linarith
  refine (diff9_mono hy h).trans ?_
  rw [diff9_expand]
  have hh (k:ℕ) (hk: k ≤ 8) := pow_le_pow_right₀ h4 hk
  linarith only [hh 0 (by decide),hh 1 (by decide),hh 2 (by decide),hh 3 (by decide),
    hh 4 (by decide),hh 5 (by decide),hh 6 (by decide),hh 7 (by decide),pow_pos hp 8]

theorem oscillation {R β: ℝ} {m n: ℕ} (hr: 1 ≤ R)
    (hl: R ≤ (m:ℝ) + 1) (hu: (n:ℝ) ≤ 4*R) :
    ‖∑ i ∈ Ioc m n, e (β * (i:ℝ)^9)‖ ≤
      24 * R / (1 + |β| *R^9) + 400000000 * (|β| *R^9) := by
  have hp: 0 < R := by linarith
  let S := ‖∑ i ∈ Ioc m n, e (β * (i:ℝ)^9)‖
  have ht: S ≤ 4*R := by
    refine (norm_sum_le _ _).trans ?_
    simp only [e_norm,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc]
    exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hu
  by_cases hm: m < n
  · by_cases hb: 0 < |β|
    · let d := fun i: ℕ => β * diff9 i
      have hd (i): |d i| = |β| * diff9 i :=
        (abs_mul β _).trans (by rw [abs_of_nonneg ((show (0:ℝ) ≤ (i:ℝ)^8 by positivity).trans
          (diff9_lo (by positivity)))])
      have hl': |β| *R^8 ≤ |d (m+1)| := by
        rw [hd]
        exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hp.le
          (by push_cast; exact hl: R ≤ ((m+1:ℕ):ℝ)) 8).trans (diff9_lo (by positivity))) hb.le
      by_cases hs: |d n| < 1/2
      · have h := monotone_phase_sum m n (fun i => β * (i:ℝ)^9) d hm
          (by intro i; unfold d diff9; push_cast; ring)
          ((by positivity: 0 < |β| *R^8).trans_le hl') hs (by
            intro i j _ hij _
            rw [hd,hd]
            unfold d
            rw [← mul_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr
              (diff9_mono (by positivity: 0 ≤ (i:ℝ)) (by exact_mod_cast hij))),mul_sub])
        have hh: S * (|β| *R^8) ≤ 18 :=
          (le_div_iff₀ (by positivity)).mp (h.trans
            (div_le_div_of_nonneg_left (by norm_num) (by positivity) hl'))
        refine le_add_of_le_of_nonneg ((le_div_iff₀ (by positivity)).mpr ?_) (by positivity)
        change S * _ ≤ _
        linarith only [ht, mul_le_mul_of_nonneg_right hh hp.le,hp]
      · have hh: 1/2 ≤ |β| * (40000000 * R^8) := (le_of_not_gt hs).trans
          ((hd n).le.trans (mul_le_mul_of_nonneg_left (diff9_hi hr (by positivity) hu) hb.le))
        refine le_add_of_nonneg_of_le (by positivity) (ht.trans ?_)
        linarith only [mul_le_mul_of_nonneg_right hh hp.le, hp]
    · have hz := le_antisymm (le_of_not_gt hb) (abs_nonneg β)
      rw [hz,zero_mul,add_zero,div_one,mul_zero,add_zero]
      exact ht.trans (by linarith)
  · rw [Ioc_eq_empty_of_le (le_of_not_gt hm),sum_empty,norm_zero]
    positivity

end PrimeNinth

namespace PrimeNinth
open Finset MeasureTheory
open scoped ComplexConjugate

theorem unit_int {q: ℕ} {a: ℤ} (ha: Int.gcd a q = 1): IsUnit (a: ZMod q) := by
  have h := (Int.isCoprime_iff_gcd_eq_one.mpr ha).map (Int.castRingHom (ZMod q))
  simp only [Int.coe_castRingHom,Int.cast_natCast,ZMod.natCast_self] at h
  exact h.isUnit_of_dvd (dvd_zero _)

theorem zmod_e_nat {q: ℕ} [NeZero q] (j:ℕ): zmodChar q j = e (j / (q:ℝ)) := by
  rw [zmodChar_natCast,e]
  push_cast
  congr 1
  ring

theorem zmod_e_int {q: ℕ} [NeZero q] (j:ℤ): zmodChar q j = e (j / (q:ℝ)) := by
  obtain ⟨n,rfl|rfl⟩ := j.eq_nat_or_neg
  · simp only [Int.cast_natCast,zmod_e_nat]
  · simp only [Int.cast_neg,Int.cast_natCast,zmodChar_neg,zmod_e_nat,neg_div]
    simpa [show e 0 = 1 by simp [e]] using e_sub 0 ((n:ℝ) / q)

theorem split_phase {q: ℕ} [NeZero q] (a:ℤ) (α:ℝ) (d n:ℕ) :
    phase α (d*n) =
      e ((α - a/(q:ℝ)) * (d:ℝ)^9 * (n:ℝ)^9) *
        zmodChar q ((a:ZMod q) * (d:ZMod q)^9 * (n:ZMod q)^9) := by
  rw [show (a:ZMod q) * (d:ZMod q)^9 * (n:ZMod q)^9 =
      ((a * (d:ℤ)^9 * (n:ℤ)^9:ℤ): ZMod q) by push_cast; rfl, zmod_e_int,← e_add]
  unfold phase e
  push_cast
  apply congrArg Complex.exp
  ring

theorem mean_decay {q: ℕ} [NeZero q] (a: ZMod q) (ha: IsUnit a) :
    ‖complete q a / (q:ℂ)‖ ≤ (torsion (ZMod q)ˣ).card / Real.sqrt (q:ℝ) := by
  obtain ⟨u,rfl⟩ := ha
  have hq := NeZero.pos q
  rw [norm_div,Complex.norm_natCast]
  apply le_of_pow_le_pow_left₀ (by decide: (2:ℕ) ≠ 0) (by positivity)
  rw [div_pow,div_pow,Real.sq_sqrt (by positivity)]
  exact (div_le_div_of_nonneg_right (complete_sq u) (by positivity)).trans_eq
    (by field_simp)

theorem completion_error {q: ℕ} [NeZero q] (a: ZMod q) (β:ℝ) {n m: ℕ} (hmn: m ≤ n) :
    ‖∑ j ∈ Ioc m n, e (β * (j:ℝ)^9) * (modphase q a j - complete q a / (q:ℂ))‖ ≤
      (1 + 8 * |β| * (n:ℝ)^9) * (4 * q) := by
  let V (i:ℕ) := 8 * |β| * (i:ℝ)^9
  have h: ∀ i: ℕ, m ≤ i → i < n →
      ‖e (β * ((i+1:ℕ):ℝ)^9) - e (β * (i:ℝ)^9)‖ ≤ V (i+1) - V i := by
    intro i _ _
    refine (e_lip _ _).trans_eq ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr
      (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (Nat.le_succ i)) 9))]
    unfold V
    ring
  refine (partial_weight hmn _ _ V h (4*q) (by positivity) ?_).trans ?_
  · intro t ht _
    rw [← Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sub _ (show m+1 ≤ t+1 by omega)]
    exact (norm_sub_le _ _).trans ((add_le_add (residue_bound a _) (residue_bound a _)).trans_eq
      (by ring))
  · rw [e_norm]
    exact mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (sub_le_self _ (by unfold V; positivity))) (by positivity)

end PrimeNinth

namespace PrimeNinth
open Finset MeasureTheory

theorem major_interval {q: ℕ} [NeZero q] (a: ZMod q) (ha: IsUnit a)
    {R β: ℝ} {m n: ℕ} (hr: 1 ≤ R)
    (hl: R ≤ (m:ℝ) + 1) (hu: (n:ℝ) ≤ 4*R) :
    ‖∑ j ∈ Ioc m n, e (β * (j:ℝ)^9) * modphase q a j‖ ≤
      24 * (torsion (ZMod q)ˣ).card * R / Real.sqrt (q * (1+|β| *R^9)) +
      500000000 * (q * (1+|β| *R^9)) := by
  have hq := NeZero.pos q
  have hq1: (1:ℝ) ≤ q := by exact_mod_cast hq
  have hr': 0 < R := by linarith
  by_cases hm: m ≤ n
  · let μ := complete q a / (q:ℂ)
    let f := fun j: ℕ => e (β * (j:ℝ)^9)
    let b := |β| * R^9
    have hb: 0 ≤ b := by unfold b; positivity
    have ht: (1:ℝ) ≤ 1+b := by linarith
    have h1 := completion_error a β hm
    have h2 := oscillation (β := β) hr hl hu
    have he: (∑ j ∈ Ioc m n, f j * modphase q a j) =
        (∑ j ∈ Ioc m n, f j * (modphase q a j - μ)) +
        (∑ j ∈ Ioc m n, f j) * μ := by
      simp_rw [mul_sub, sum_sub_distrib, sum_mul]
      abel
    change ‖∑ j ∈ Ioc m n, f j * modphase q a j‖ ≤ _
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    refine (add_le_add h1 (mul_le_mul_of_nonneg_right h2 (norm_nonneg μ))).trans ?_
    have hl1: 24*R/(1+b) * ‖μ‖ ≤ 24 * (torsion (ZMod q)ˣ).card * R /
        Real.sqrt (q * (1+b)) := by
      rw [Real.sqrt_mul (by positivity)]
      calc
        _ ≤ 24*R/(1+b) * ((torsion (ZMod q)ˣ).card / Real.sqrt (q:ℝ)) :=
          mul_le_mul_of_nonneg_left (mean_decay a ha) (by positivity)
        _ = 24 * (torsion (ZMod q)ˣ).card * R / (Real.sqrt q * (1+b)) := by rw [div_mul_div_comm, mul_comm (1+b)]; ring
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.mpr (Or.inr ht)) (by positivity))
    have hl2: 400000000 * b * ‖μ‖ ≤ 400000000 * b * q :=
      mul_le_mul_of_nonneg_left ((norm_mean_le_one _).trans hq1) (by positivity)
    have hl3: |β| * (n:ℝ)^9 ≤ 4^9 * b := by
      unfold b
      rw [mul_left_comm,← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu _) (by positivity)
    change (1 + 8 * |β| * (n:ℝ)^9) * (4 * q) +
        (24 * R / (1 + b) + 400000000 * b) * ‖μ‖ ≤
      24 * (torsion (ZMod q)ˣ).card * R / Real.sqrt (q * (1+b)) + 500000000 * (q * (1+b))
    simp only [div_eq_mul_inv] at hl1 ⊢
    linarith only [hl1,hl2,mul_le_mul_of_nonneg_right hl3 (Nat.cast_nonneg (α := ℝ) q),
      mul_nonneg hb (Nat.cast_nonneg (α := ℝ) q),hq1]
  · rw [Ioc_eq_empty_of_le (le_of_not_ge hm),sum_empty,norm_zero]
    positivity

end PrimeNinth

namespace PrimeNinth
open Finset

theorem height_split {q d: ℕ} (a:ℤ) (α x:ℝ) (hq: 1 ≤ q) (hd: 1 ≤ d) :
    (q:ℝ) * (1 + |(α - a / (q:ℝ)) * (d:ℝ)^9| * (x / d)^9) = height x α a q := by
  have hd0: 0 < (d:ℝ) := by positivity
  have hq0: 0 < (q:ℝ) := by positivity
  rw [abs_mul,abs_of_pos (pow_pos hd0 9)]
  have h: |(q:ℝ) * α - a| = q * |α - a / (q:ℝ)| := by
    rw [show (q:ℝ)*α-a = q*(α-a/(q:ℝ)) by rw [mul_sub,mul_div_cancel₀ _ hq0.ne'],
      abs_mul,abs_of_pos hq0]
  unfold height
  rw [h]
  field_simp

theorem interval_window {x α: ℝ} {a: ℤ} {q: ℕ} [NeZero q] (hx: 2 ≤ x)
    (hap: Approximation x α a q)
    (t d k:ℕ) (hd: 1 ≤ d) (hdx: (d:ℝ) ≤ x^(1/50:ℝ)) (hk: k ≤ ⌊2*x/d⌋₊) :
    (d:ℝ) * ‖∑ i ∈ Icc 1 k, window x α q t (d*i)‖ ≤
      24 * (torsion (ZMod q)ˣ).card * x / Real.sqrt (height x α a q) +
      500000000 * x^(1/2:ℝ) := by
  have hp: 0 < x := by linarith
  have h1: (1:ℝ) ≤ x := by linarith
  have hd': 0 < (d:ℝ) := by positivity
  have hq := hap.1
  by_cases hc: d.Coprime q
  · let m := ⌊x⌋₊ / d
    let n := min k (t/d)
    let β := (α - a/(q:ℝ)) * (d:ℝ)^9
    let b := (a:ZMod q) * (d:ZMod q)^9
    have hb: IsUnit b := (unit_int hap.2.1).mul (((ZMod.isUnit_iff_coprime d q).mpr hc).pow 9)
    have hr: 1 ≤ x / d := (one_le_div hd').mpr
      (hdx.trans (Real.rpow_le_self_of_one_le h1 (by norm_num)))
    have hm: x / d ≤ (m:ℝ)+1 := by
      apply (div_le_iff₀ hd').mpr
      have hh: ⌊x⌋₊ < (m+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
      exact (Nat.lt_floor_add_one x).le.trans (by exact_mod_cast hh)
    have hn: (n:ℝ) ≤ 4*(x/d) := by
      refine (Nat.cast_le.mpr ((min_le_left _ _).trans hk)).trans
        ((Nat.floor_le (by positivity: 0 ≤ 2*x/d)).trans ?_)
      rw [mul_div_assoc]
      linarith
    have he: (Icc 1 k).filter (fun i => d*i ∈ Ioc ⌊x⌋₊ t) = Ioc m n := by
      ext i
      simp only [m,n,mem_filter,mem_Icc,mem_Ioc,le_min_iff,Nat.div_lt_iff_lt_mul hd,
        Nat.le_div_iff_mul_le hd, mul_comm i d]
      constructor
      · exact fun h => ⟨h.2.1,h.1.2,h.2.2⟩
      · rintro ⟨hi,hi',hit⟩
        exact ⟨⟨Nat.pos_of_ne_zero (by intro h; simp [h] at hi),hi'⟩,hi,hit⟩
    have heq: (∑ i ∈ Icc 1 k, window x α q t (d*i)) =
        ∑ i ∈ Ioc m n, e (β * (i:ℝ)^9) * modphase q b i := by
      simp only [window,← sum_filter,he]
      refine sum_congr rfl fun i hi => ?_
      unfold unitPhase modphase
      by_cases hiq: i.Coprime q
      · rw [if_pos (hc.mul_left hiq), if_pos hiq]
        exact split_phase (q := q) a α d i
      · rw [if_neg (fun h => hiq (Nat.coprime_mul_iff_left.mp h).2),if_neg hiq,mul_zero]
    rw [heq]
    have h := major_interval b hb (β := β) hr hm hn
    unfold β at h
    rw [height_split a α x hq hd] at h
    refine (mul_le_mul_of_nonneg_left h hd'.le).trans ?_
    have hh: (d:ℝ) * height x α a q ≤ x^(1/2:ℝ) := by
      refine (mul_le_mul hdx hap.2.2 (by unfold height; positivity) (by positivity)).trans_eq ?_
      rw [← Real.rpow_add hp]
      norm_num
    rw [mul_add]
    apply add_le_add
    · exact le_of_eq (by rw [← mul_div_assoc, mul_left_comm, mul_div_cancel₀ _ hd'.ne'])
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hh (by norm_num)
  · simp only [window,unitPhase,Nat.coprime_mul_iff_left,hc,false_and,if_false,ite_self,
      sum_const_zero,norm_zero,mul_zero]
    positivity

end PrimeNinth

namespace PrimeNinth
open OMA.S_mo_209416 Finset

theorem log_2x {x η: ℝ} (hx: 2 ≤ x) (hη: 0 < η) :
    1 + Real.log (2*x) ≤ ((1+1/η) * (2:ℝ)^η) * x^η := by
  refine (log_bound (by linarith: 1 ≤ 2*x) hη).trans_eq ?_
  rw [Real.mul_rpow (by norm_num) (by linarith),mul_assoc]

theorem majorI: MajorBound typeI := by
  intro ε he _
  let η := ε / 3
  have he': 0 < η := by unfold η; positivity
  obtain ⟨K,hK,hk⟩ := torsion_slow he'
  let A := (1+1/η) * (2:ℝ)^η
  have hA: 0 < A := by unfold A; positivity
  let C := 24 * K + 500000000
  have hC: 0 < C := by unfold C; positivity
  refine ⟨3 * C * A^2,by positivity,?_⟩
  intro x α hx a q h t _ _
  have hq := h.1
  have: NeZero q := ⟨by omega⟩
  have h1: 1 ≤ x := by linarith
  have hp: 0 < x := by linarith
  let H := height x α a q
  have hqh: (q:ℝ) ≤ H := le_add_of_nonneg_right (by positivity)
  have hH: 0 < H := lt_of_lt_of_le (by positivity) hqh
  have hHx: H ≤ x := h.2.2.trans (Real.rpow_le_self_of_one_le h1 (by norm_num))
  have hh: x^(1/2:ℝ) ≤ x / Real.sqrt H := by
    rw [← Real.sqrt_eq_rpow,le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hHx)
      (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hp.le)
  have hpp: ((torsion (ZMod q)ˣ).card:ℝ) ≤ K * x^η :=
    (hk q).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (hqh.trans hHx) he'.le) hK.le)
  let B := 24 * (torsion (ZMod q)ˣ).card * x / Real.sqrt H + 500000000 * x^(1/2:ℝ)
  have hB: 0 ≤ B := by unfold B; positivity
  have hb: B ≤ C * x^η * (x / Real.sqrt H) := by
    unfold B C
    have h₁ := mul_le_mul_of_nonneg_right hpp (show 0 ≤ x / Real.sqrt H by positivity)
    have h₂ := hh.trans (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow h1 he'.le))
    simp only [div_eq_mul_inv] at h₁ h₂ ⊢
    linarith only [h₁,h₂]
  have hl: 0 ≤ Real.log (2*x) := Real.log_nonneg (by linarith)
  refine le_add_of_nonneg_of_le (by positivity) ?_
  refine (typeI_sum_le hx hB ?_).trans ?_
  · intro d hd hdx k hkd
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
    exact interval_window hx h t d k hd hdx hkd
  · calc
      _ ≤ 3 * (C * x^η * (x / Real.sqrt H)) * (A * x^η)^2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hb (by norm_num))
          (pow_le_pow_left₀ (by positivity) (log_2x hx he') 2) (sq_nonneg _) (by positivity)
      _ = 3 * C * A^2 * x^(1 + ε) / Real.sqrt H := by
        rw [show 1+ε = 1+η+η+η by unfold η; ring,Real.rpow_add hp (1+η+η),
          Real.rpow_add hp (1+η),Real.rpow_add hp 1,Real.rpow_one]
        ring

end PrimeNinth
/- Adapted from Google DeepMind, PaperLib.NumberTheory.SmoothNumbers.DivisorTotient.
   Apache-2.0, https://github.com/google-deepmind/formal-papers/tree/a83cc06f548cf3e81555fba2de928e8d66fbe8e5
   Extracted the subpower divisor estimate. -/
namespace Nat

noncomputable def divisorRpowBoundConst (ε:ℝ): ℝ :=
  ((2:ℝ)^ε / ((2:ℝ)^ε - 1))^(⌊(2:ℝ)^(1 / ε)⌋₊ + 1)

lemma divisorRpowBoundConst_def (ε:ℝ) :
    divisorRpowBoundConst ε =
      ((2:ℝ)^ε / ((2:ℝ)^ε - 1))^(⌊(2:ℝ)^(1 / ε)⌋₊ + 1) :=
  rfl

lemma divisorRpowBoundConst_pos {ε: ℝ} (hε: 0 < ε) :
    0 < divisorRpowBoundConst ε := by
  rw [divisorRpowBoundConst_def]
  have hb: 1 < (2:ℝ)^ε := Real.one_lt_rpow (by norm_num) hε
  have hsub: 0 < (2:ℝ)^ε - 1 := _root_.sub_pos.mpr hb
  positivity

private lemma prime_factor_divisor_count_le_explicit {ε: ℝ} (hε: 0 < ε) {P: ℕ}
    (hP: ∀ p: ℕ, P ≤ p → 2 ≤ (p:ℝ)^ε) {n p: ℕ} (hp: p ∈ n.primeFactors) :
    (n.factorization p + 1:ℝ) ≤
      (if p < P then (2:ℝ)^ε / ((2:ℝ)^ε - 1) else 1) *
        ((p:ℝ)^ε)^n.factorization p := by
  let b: ℝ := (2:ℝ)^ε
  have hb: 1 < b := Real.one_lt_rpow (by norm_num) hε
  split_ifs with h
  · have he := one_add_mul_le_pow (a := b - 1) (by linarith: -2 ≤ b - 1)
      (n.factorization p)
    rw [add_sub_cancel] at he
    have hpow: 1 ≤ b^n.factorization p := one_le_pow₀ hb.le
    have hmul: (n.factorization p + 1:ℝ) * (b - 1) ≤ b * b^n.factorization p := by
      nlinarith
    calc
      (n.factorization p + 1:ℝ) ≤ b / (b - 1) * b^n.factorization p := by
        simpa only [div_mul_eq_mul_div] using (le_div_iff₀ (_root_.sub_pos.mpr hb)).mpr hmul
      _ ≤ b / (b - 1) * ((p:ℝ)^ε)^n.factorization p := by
        gcongr
        exact Real.rpow_le_rpow (by norm_num)
          (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le) hε.le
  · rw [one_mul]
    have htwo := hP p (by omega)
    have he: n.factorization p + 1 ≤ 2^n.factorization p := Nat.lt_two_pow_self
    exact (by exact_mod_cast he: (n.factorization p + 1:ℝ) ≤
      (2:ℝ)^n.factorization p).trans (pow_le_pow_left₀ (by norm_num) htwo _)

theorem card_divisors_le_divisorRpowBoundConst_mul_rpow {ε: ℝ} (hε: 0 < ε) (n:ℕ) :
    (n.divisors.card:ℝ) ≤ divisorRpowBoundConst ε * (n:ℝ)^ε := by
  let P: ℕ := ⌊(2:ℝ)^(1 / ε)⌋₊ + 1
  have hP: ∀ p: ℕ, P ≤ p → 2 ≤ (p:ℝ)^ε := by
    intro p hp
    have hgt: (2:ℝ)^(1 / ε) < (p:ℝ) :=
      (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hp)
    calc
      (2:ℝ) = ((2:ℝ)^(1 / ε))^ε := by
        rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one]
      _ ≤ (p:ℝ)^ε :=
        Real.rpow_le_rpow (by positivity) hgt.le hε.le
  let A: ℝ := (2:ℝ)^ε / ((2:ℝ)^ε - 1)
  have hb: 1 < (2:ℝ)^ε := Real.one_lt_rpow (by norm_num) hε
  have hA: 1 ≤ A := (le_div_iff₀ (_root_.sub_pos.mpr hb)).mpr (by linarith)
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow hε.ne']
  have hprod: (∏ p ∈ n.primeFactors, (if p < P then A else 1)) ≤ A^P := by
    rw [← Finset.prod_filter]
    simpa using Finset.prod_le_prod_of_subset_of_one_le
      (s := n.primeFactors.filter (· < P)) (t := Finset.range P) (f := fun _ ↦ A) (fun p hp ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
      (fun _ _ ↦ hA.trans' zero_le_one) (fun _ _ _ ↦ hA)
  have hfactor: (∏ p ∈ n.primeFactors, ((p:ℝ)^ε)^n.factorization p) =
      (n:ℝ)^ε := by
    simp_rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _), mul_comm ε,
      Real.rpow_natCast_mul (Nat.cast_nonneg _)]
    rw [Real.finsetProd_rpow _ _ (fun p _ ↦ by positivity)]
    norm_cast
    rw [← Nat.prod_primeFactors_pow_factorization hn]
  have hcard: (n.divisors.card:ℝ) = ∏ p ∈ n.primeFactors, (n.factorization p + 1:ℝ) := by
    rw [Nat.card_divisors hn, Nat.cast_prod]
    simp
  rw [divisorRpowBoundConst_def]
  calc
    (n.divisors.card:ℝ) = ∏ p ∈ n.primeFactors, (n.factorization p + 1:ℝ) := hcard
    _ ≤ ∏ p ∈ n.primeFactors,
        (if p < P then A else 1) * ((p:ℝ)^ε)^n.factorization p :=
      Finset.prod_le_prod (fun _ _ ↦ by positivity)
        (fun _ hp ↦ prime_factor_divisor_count_le_explicit hε hP hp)
    _ = (∏ p ∈ n.primeFactors, (if p < P then A else 1)) * (n:ℝ)^ε := by
      rw [Finset.prod_mul_distrib, hfactor]
    _ ≤ A^P * (n:ℝ)^ε := mul_le_mul_of_nonneg_right hprod (by positivity)

end Nat

namespace PrimeNinth
open Finset ArithmeticFunction Filter

structure Sizes (x M R:ℝ): Prop where
  hx: 2 ≤ x
  hM: 1 ≤ M
  hR: 1 ≤ R
  eq: M * R = x
  small: M ≤ 2 * R
  large: cutoff x ≤ M

def Band (M:ℝ) (S: Finset ℕ): Prop :=
  ∀ m ∈ S, M / 2 ≤ (m:ℝ) ∧ (m:ℝ) ≤ M

noncomputable def rect (x α:ℝ) (q t:ℕ) (S T: Finset ℕ) (a b: ℕ → ℂ) :=
  ∑ m ∈ S, a m * ∑ n ∈ T, b n * window x α q t (m*n)

def RectBound (x α:ℝ) (q t:ℕ) (B:ℝ): Prop :=
  ∀ M R: ℝ, Sizes x M R → ∀ S T, Band M S →
    T ⊆ Icc 1 ⌊4 * R⌋₊ → ∀ a b: ℕ → ℂ, (∀ m ∈ S, ‖a m‖ ≤ 1) →
    (∀ n ∈ T, ‖b n‖ ≤ 1) → ‖rect x α q t S T a b‖ ≤ B

lemma band_pos {M: ℝ} {S: Finset ℕ} (hp: 1 ≤ M) (hs: Band M S) {m} (hm: m ∈ S) :
    0 < m := by
  exact_mod_cast (show (0:ℝ) < m by linarith [(hs m hm).1])

lemma card_le_real {M: ℝ} {S: Finset ℕ} (hp: 0 ≤ M)
    (h: ∀ m ∈ S, 0 < m ∧ (m:ℝ) ≤ M): (S.card:ℝ) ≤ M := by
  have he: S ⊆ Icc 1 ⌊M⌋₊ := fun m hm => mem_Icc.mpr ⟨(h m hm).1,Nat.le_floor (h m hm).2⟩
  have hc := card_le_card he
  simp at hc
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le hp)

lemma norm_window (x α:ℝ) (q t n:ℕ): ‖window x α q t n‖ ≤ 1 := by
  unfold window
  split
  · exact unitPhase_le _ _ _
  · simp

lemma rect_trivial {x: ℝ} (hx: 2 ≤ x) (α:ℝ) (q t:ℕ) :
    RectBound x α q t (4*x) := by
  intro M R h S T hs ht a b ha hb
  have hp: 0 < R := by linarith [h.hR]
  have hS := card_le_real (show 0 ≤ M by linarith [h.hM])
    (fun m hm => ⟨band_pos h.hM hs hm,(hs m hm).2⟩)
  have hT: (T.card:ℝ) ≤ 4*R := card_le_real (by positivity) fun n hn =>
    ⟨(mem_Icc.mp (ht hn)).1,(Nat.cast_le.mpr (mem_Icc.mp (ht hn)).2).trans
      (Nat.floor_le (by positivity))⟩
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => 4*R) ?_).trans ?_)
  · intro m hm
    rw [norm_mul]
    refine (mul_le_of_le_one_left (by positivity) (ha m hm)).trans ((norm_sum_le _ _).trans ?_)
    refine (sum_le_sum (g := fun _ => (1:ℝ)) ?_).trans (by simpa using hT)
    intro n hn
    rw [norm_mul]
    exact (mul_le_of_le_one_left (by positivity) (hb n hn)).trans (norm_window ..)
  · rw [sum_const,nsmul_eq_mul,← h.eq]
    exact (mul_le_mul_of_nonneg_right hS (by positivity: 0 ≤ 4*R)).trans_eq (by ring)

lemma window_prod {x α: ℝ} {q t m n: ℕ} (hx: 2 ≤ x) (ht: t ≤ ⌊2*x⌋₊)
    (hne: window x α q t (m*n) ≠ 0): (m:ℝ) * n ≤ 2*x := by
  have hk: m*n ∈ Ioc ⌊x⌋₊ t := by
    by_contra h
    simp [window,h] at hne
  rw [← Nat.cast_mul]
  exact (Nat.cast_le.mpr ((mem_Ioc.mp hk).2.trans ht)).trans (Nat.floor_le (by linarith))

lemma rect_symm (x α:ℝ) (q t:ℕ) (S T: Finset ℕ) (a b: ℕ → ℂ) :
    rect x α q t S T a b = rect x α q t T S b a := by
  simp only [rect,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun n _ => sum_congr rfl fun m _ => by rw [mul_left_comm,Nat.mul_comm]

lemma full_rect {x α: ℝ} {q t: ℕ} (hx: 2 ≤ x) (ht: t ≤ ⌊2*x⌋₊) :
    typeII x α q t =
      ‖rect x α q t (Ioc ⌊cutoff x⌋₊ ⌊2*x⌋₊) (Ioc ⌊cutoff x⌋₊ ⌊2*x⌋₊)
        (fun m => vaughanWeightB (cutoff x) m) (fun n => vonMangoldt n)‖ := by
  let U := cutoff x
  have hu: 1 ≤ U := Real.one_le_rpow (by linarith) (by norm_num)
  have hup: 0 < U := by linarith
  have hN: 0 ≤ 2*x := by linarith
  unfold typeII vaughanSumTypeII rect
  simp only [Complex.real_smul]
  congr 1
  have hsub {d: ℝ} (hd: 1 ≤ d): Ioc ⌊U⌋₊ ⌊2*x/d⌋₊ ⊆ Ioc ⌊U⌋₊ ⌊2*x⌋₊ :=
    Ioc_subset_Ioc_right (Nat.floor_mono (div_le_self hN hd))
  refine (sum_congr rfl ?_).trans (sum_subset (hsub hu) ?_)
  · intro m hm
    have hm': U < (m:ℝ) := (Nat.floor_lt hup.le).mp (mem_Ioc.mp hm).1
    congr 1
    refine sum_subset (hsub (by linarith: 1 ≤ (m:ℝ))) ?_
    intro n hn hne
    by_cases hz: window x α q t (m*n) = 0
    · rw [hz,mul_zero]
    exfalso
    apply hne
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1,Nat.le_floor ((le_div_iff₀ (by linarith: 0 < (m:ℝ))).mpr
      (by rw [mul_comm]; exact window_prod hx ht hz))⟩
  · intro m hm hne
    apply mul_eq_zero_of_right
    apply sum_eq_zero
    intro n hn
    by_cases hz: window x α q t (m*n) = 0
    · rw [hz,mul_zero]
    exfalso
    apply hne
    have hn': U < (n:ℝ) := (Nat.floor_lt hup.le).mp (mem_Ioc.mp hn).1
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp hm).1,Nat.le_floor ((le_div_iff₀ hup).mpr
      ((mul_le_mul_of_nonneg_left hn'.le (by positivity)).trans (window_prod hx ht hz)))⟩

lemma rect_rescale {x α M R B A: ℝ} {q t: ℕ} {S T: Finset ℕ} {a b: ℕ → ℂ}
    (h: Sizes x M R) (ht: t ≤ ⌊2*x⌋₊) (hA: 0 < A) (hs: Band M S)
    (hT: ∀ n ∈ T, 1 ≤ n) (ha: ∀ m ∈ S, ‖a m‖ ≤ A) (hb: ∀ n ∈ T, ‖b n‖ ≤ A)
    (hrect: RectBound x α q t B): ‖rect x α q t S T a b‖ ≤ A^2 * B := by
  let T' := T.filter (· ∈ Icc 1 ⌊4*R⌋₊)
  have hT': T' ⊆ Icc 1 ⌊4*R⌋₊ := fun _ hn => (mem_filter.mp hn).2
  have ht': T' ⊆ T := filter_subset _ _
  have h1: rect x α q t S T a b = rect x α q t S T' a b := by
    refine sum_congr rfl fun m hm => congrArg (a m * ·) (Eq.symm (sum_subset ht' ?_))
    intro n hn hne
    by_cases hz: window x α q t (m*n) = 0
    · rw [hz,mul_zero]
    exfalso
    apply hne
    refine mem_filter.mpr ⟨hn,mem_Icc.mpr ⟨hT n hn,Nat.le_floor ?_⟩⟩
    have hl := mul_le_mul_of_nonneg_right (hs m hm).1 (Nat.cast_nonneg (α := ℝ) n)
    have hp: 0 < M := by linarith [h.hM]
    apply le_of_mul_le_mul_left _ hp
    linarith only [h.eq,hl,window_prod h.hx ht hz]
  have hne: (A:ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have he: rect x α q t S T' a b = (A:ℂ)^2 *
      rect x α q t S T' (fun m => a m / A) (fun n => b n / A) := by
    simp only [rect,mul_sum]
    exact sum_congr rfl fun m _ => sum_congr rfl fun n _ => by field_simp
  rw [h1,he,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hA]
  refine mul_le_mul_of_nonneg_left (hrect M R h S T' hs hT' _ _ ?_ ?_) (sq_nonneg _)
  · intro m hm
    simpa [norm_div,abs_of_pos hA,div_le_one hA] using (ha m hm)
  · intro n hn
    simpa [norm_div,abs_of_pos hA,div_le_one hA] using (hb n (ht' hn))

end PrimeNinth

namespace PrimeNinth
open Finset ArithmeticFunction

lemma dyad_bound {x α B A: ℝ} {q t: ℕ} {S T: Finset ℕ} {a b: ℕ → ℂ}
    (hx: 2 ≤ x) (ht: t ≤ ⌊2*x⌋₊) (hA: 0 < A) (hB: 0 ≤ B)
    (hs: ∀ m ∈ S, cutoff x < (m:ℝ) ∧ (m:ℝ) ≤ Real.sqrt (2*x))
    (hT: ∀ n ∈ T, 1 ≤ n) (ha: ∀ m ∈ S, ‖a m‖ ≤ A) (hb: ∀ n ∈ T, ‖b n‖ ≤ A)
    (hrect: RectBound x α q t B) :
    ‖rect x α q t S T a b‖ ≤ ((Nat.log 2 ⌊2*x⌋₊:ℝ)+1) * (A^2 * B) := by
  let Z := Real.sqrt (2*x)
  have hp: 0 < x := by linarith
  have hz: Z^2 = 2*x := Real.sq_sqrt (by linarith)
  have hzx: Z ≤ x := by nlinarith
  have hu: 1 ≤ cutoff x := Real.one_le_rpow (by linarith) (by norm_num)
  have hm: ∀ m ∈ S, Nat.log 2 m ∈ range (Nat.log 2 ⌊2*x⌋₊ + 1) :=
    fun m h => mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right
      (Nat.le_floor (((hs m h).2.trans hzx).trans (by linarith)))))
  unfold rect
  rw [← sum_fiberwise_of_maps_to hm]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => A^2 * B) ?_).trans_eq
    (by simp [nsmul_eq_mul]))
  intro k _
  let D := S.filter (fun m => Nat.log 2 m = k)
  change ‖rect x α q t D T a b‖ ≤ _
  rcases D.eq_empty_or_nonempty with hd | ⟨m,hm⟩
  · simp [rect,hd]; positivity
  let M := min Z ((2:ℝ)^(k+1))
  have hband: Band M D := by
    intro i hi
    obtain ⟨hi,hk⟩ := mem_filter.mp hi
    have hhi := hs i hi
    have hi0: 0 < (i:ℝ) := by linarith [hhi.1]
    have h₁ := Nat.pow_log_le_self 2 (x := i) (by exact_mod_cast hi0.ne')
    have h₂ := Nat.lt_pow_succ_log_self (b := 2) (by decide) i
    rw [hk] at h₁ h₂
    have he: (2:ℝ)^k ≤ i := by exact_mod_cast h₁
    refine ⟨?_,le_min hhi.2 (by exact_mod_cast h₂.le)⟩
    have hh: M ≤ (2:ℝ)^(k+1) := min_le_right _ _
    rw [pow_succ] at hh
    linarith
  have huM := (hs m (mem_filter.mp hm).1).1.le.trans (hband m hm).2
  have hMp: 0 < M := by linarith
  have hMZ: M ≤ Z := min_le_left _ _
  have h: Sizes x M (x/M) := by
    refine ⟨hx,hu.trans huM,(one_le_div hMp).mpr (hMZ.trans hzx),
      mul_div_cancel₀ _ hMp.ne',?_,huM⟩
    rw [← mul_div_assoc,le_div_iff₀ hMp]
    nlinarith
  exact rect_rescale h ht hA hband hT (fun i hi => ha i (mem_filter.mp hi).1) hb hrect

lemma split_rect {x α B A: ℝ} {q t: ℕ} {S: Finset ℕ} {a b: ℕ → ℂ}
    (hx: 2 ≤ x) (ht: t ≤ ⌊2*x⌋₊) (hA: 0 < A) (hB: 0 ≤ B)
    (hs: ∀ m ∈ S, cutoff x < (m:ℝ))
    (ha: ∀ m ∈ S, ‖a m‖ ≤ A) (hb: ∀ n ∈ S, ‖b n‖ ≤ A)
    (hrect: RectBound x α q t B) :
    ‖rect x α q t S S a b‖ ≤ 2 * ((Nat.log 2 ⌊2*x⌋₊:ℝ)+1) * (A^2 * B) := by
  let Z := Real.sqrt (2*x)
  let D := S.filter (fun m: ℕ => (m:ℝ) ≤ Z)
  let E := S.filter (fun m: ℕ => ¬ (m:ℝ) ≤ Z)
  have hd: D ⊆ S := filter_subset _ _
  have he: E ⊆ S := filter_subset _ _
  have hzero: rect x α q t E E b a = 0 := by
    apply sum_eq_zero
    intro m hm
    apply mul_eq_zero_of_right
    apply sum_eq_zero
    intro n hn
    apply mul_eq_zero_of_right
    by_contra h
    have h1 := lt_of_not_ge (mem_filter.mp hm).2
    have h2 := lt_of_not_ge (mem_filter.mp hn).2
    have hz: 0 ≤ Z := Real.sqrt_nonneg _
    nlinarith [show Z^2 = 2*x from Real.sq_sqrt (by linarith),window_prod hx ht h]
  have heq (T: Finset ℕ) (c d: ℕ → ℂ) :
      rect x α q t S T c d = rect x α q t D T c d + rect x α q t E T c d :=
    (sum_filter_add_sum_filter_not S (fun m: ℕ => (m:ℝ) ≤ Z) _).symm
  have hu: 1 ≤ cutoff x := Real.one_le_rpow (by linarith) (by norm_num)
  have hp: ∀ m ∈ S, 1 ≤ m := fun m hm => by
    exact_mod_cast (hu.trans (hs m hm).le)
  have hd' := fun m (hm: m ∈ D) => And.intro (hs m (hd hm)) (mem_filter.mp hm).2
  rw [heq,rect_symm x α q t E S,heq E,hzero,add_zero,mul_assoc 2,two_mul]
  exact (norm_add_le _ _).trans (add_le_add
    (dyad_bound hx ht hA hB hd' hp (fun m hm => ha m (hd hm)) hb hrect)
    (dyad_bound hx ht hA hB hd' (fun n hn => hp n (he hn)) (fun m hm => hb m (hd hm))
      (fun n hn => ha n (he hn)) hrect))

end PrimeNinth

namespace PrimeNinth
open Finset Filter ArithmeticFunction

lemma index_bound {x: ℝ} (hx: 2 ≤ x) :
    (Nat.log 2 ⌊2*x⌋₊:ℝ)+1 ≤ (1+(Real.log 2)⁻¹) * (1 + Real.log (2*x)) := by
  let k := Nat.log 2 ⌊2*x⌋₊
  have hn: 1 ≤ ⌊2*x⌋₊ := Nat.le_floor (by norm_num; linarith)
  have he: (2:ℝ)^k ≤ 2*x :=
    (show (2:ℝ)^k ≤ ⌊2*x⌋₊ by exact_mod_cast Nat.pow_log_le_self 2 (by omega: ⌊2*x⌋₊ ≠ 0)).trans
      (Nat.floor_le (by linarith))
  have h := Real.log_le_log (by positivity) he
  rw [Real.log_pow] at h
  have hp: 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl := Real.log_nonneg (by linarith: 1 ≤ 2*x)
  have h' := (le_div_iff₀ hp).mpr h
  rw [div_eq_mul_inv] at h'
  change (k:ℝ)+1 ≤ _
  linarith [inv_pos.mpr hp]

lemma rect_cost {η: ℝ} (he: 0 < η) :
    ∃ C: ℝ, 0 < C ∧ ∀ x α: ℝ, 2 ≤ x → ∀ (q t:ℕ), t ≤ ⌊2*x⌋₊ →
      ∀ B: ℝ, 0 ≤ B → RectBound x α q t B → typeII x α q t ≤ C * (x^η)^3 * B := by
  let L := (1+1/η) * (2:ℝ)^η
  let K := L + Nat.divisorRpowBoundConst η * (2:ℝ)^η
  have hL: 0 < L := by unfold L; positivity
  have hd := Nat.divisorRpowBoundConst_pos he
  have hK: 0 < K := by unfold K; positivity
  have hp: 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2 * (1+(Real.log 2)⁻¹) * L * K^2,by positivity,?_⟩
  intro x α hx q t ht B hB hr
  have hxp: 0 < x := by linarith
  have hu: 1 ≤ cutoff x := Real.one_le_rpow (by linarith) (by norm_num)
  let S := Ioc ⌊cutoff x⌋₊ ⌊2*x⌋₊
  have hs (m) (hm: m ∈ S): cutoff x < (m:ℝ) :=
    (Nat.floor_lt (by linarith: 0 ≤ cutoff x)).mp (mem_Ioc.mp hm).1
  have hs' (m) (hm: m ∈ S): (m:ℝ) ≤ 2*x :=
    (Nat.cast_le.mpr (mem_Ioc.mp hm).2).trans (Nat.floor_le (by positivity))
  have hl: 1 + Real.log (2*x) ≤ L*x^η := by
    refine (log_bound (by linarith: 1 ≤ 2*x) he).trans_eq ?_
    rw [Real.mul_rpow (by norm_num) (by linarith),←mul_assoc]
  have hi := (index_bound hx).trans (mul_le_mul_of_nonneg_left hl (by positivity))
  rw [full_rect hx ht]
  refine (split_rect hx ht (show 0 < K*x^η by positivity) hB hs ?_ ?_ hr).trans ?_
  · intro m hm
    rw [Complex.norm_real,Real.norm_eq_abs]
    refine (abs_vaughanWeightB_le_card_divisors _ _).trans
      ((Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow he m).trans ?_)
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (hs' m hm) he.le)
      hd.le).trans ?_
    rw [Real.mul_rpow (by norm_num) hxp.le,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hL.le) (by positivity)
  · intro n hn
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg]
    refine vonMangoldt_le_log.trans ((Real.log_le_log (by linarith [hs n hn]) (hs' n hn)).trans ?_)
    have hlk: L ≤ K := le_add_of_nonneg_right (by positivity)
    exact (by linarith: Real.log (2*x) ≤ L*x^η).trans
      (mul_le_mul_of_nonneg_right hlk (by positivity))
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by norm_num: (0:ℝ) ≤ 2))
      (show 0 ≤ (K*x^η)^2 * B by positivity)).trans_eq (by ring)

def Arc (x α:ℝ) (q:ℕ) (D:ℝ): Prop :=
  (q = 1 ∧ ∀ a r, ¬ Approximation x α a r) ∨
  (∃ a, Approximation x α a q ∧ D ≤ height x α a q)

def BothRects: Prop :=
  ∀ η: ℝ, 0 < η → ∀ᶠ x: ℝ in atTop, ∀ (α:ℝ) (q t:ℕ) (D:ℝ),
    t ≤ ⌊2*x⌋₊ → 0 < D → D ≤ x^(2*σ₉/3) → Arc x α q D →
    RectBound x α q t (x^(1+η) / Real.sqrt D)

theorem typeII_both (hr: BothRects) {ε: ℝ} (he: 0 < ε) :
    ∃ C: ℝ, 0 < C ∧ ∀ x α: ℝ, 2 ≤ x → ∀ (q t:ℕ) (D:ℝ),
      t ≤ ⌊2*x⌋₊ → 0 < D → D ≤ x^(2*σ₉/3) → Arc x α q D →
      typeII x α q t ≤ C * x^(1+ε) / Real.sqrt D := by
  let η := ε/4
  have he': 0 < η := by unfold η; positivity
  obtain ⟨A,hA,ha⟩ := rect_cost he'
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hr η he')
  let B := 1 + |N|
  have hb: 1 ≤ B := le_add_of_nonneg_right (abs_nonneg _)
  have hp: 0 < B := by linarith
  refine ⟨A * (4*B),by positivity,?_⟩
  intro x α hx q t D ht hD hDx harc
  have hxp: 0 < x := by linarith
  have hrect: RectBound x α q t (4*B*(x^(1+η) / Real.sqrt D)) := by
    intro M R h S T hs hT a b h₁ h₂
    by_cases hl: N ≤ x
    · exact (hN x hl α q t D ht hD hDx harc M R h S T hs hT a b h₁ h₂).trans
        (le_mul_of_one_le_left (by positivity) (by linarith))
    refine (rect_trivial hx α q t M R h S T hs hT a b h₁ h₂).trans ?_
    have hdx: Real.sqrt D ≤ x := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨hxp.le,hDx.trans ?_⟩
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold σ₉; norm_num)
    have hu := Real.self_le_rpow_of_one_le (by linarith: 1 ≤ x) (by linarith: 1 ≤ 1+η)
    have h1 := (one_le_div (by positivity: 0 < Real.sqrt D)).mpr (hdx.trans hu)
    exact (show 4*x ≤ 4*B by unfold B; linarith [le_abs_self N]).trans
      (le_mul_of_one_le_right (by positivity) h1)
  refine (ha x α hx q t ht _ (by positivity) hrect).trans_eq ?_
  rw [show 1+ε = η+η+η+(1+η) by unfold η; ring,Real.rpow_add hxp (η+η+η),
    Real.rpow_add hxp (η+η),Real.rpow_add hxp η]
  ring

theorem finish_rects (hc: Critical) (hr: BothRects) (ma: MajorBound typeI) :
    MangoldtBound := by
  refine combine_bounds ma ?_ (minorI_of_critical hc) ?_
  · intro ε he _
    obtain ⟨C,hC,h⟩ := typeII_both hr he
    refine ⟨C,hC,?_⟩
    intro x α hx a q hq t _ ht
    have hp: 0 < x := by linarith
    have hpq := hq.1
    have hh: 0 < height x α a q := by unfold height; positivity
    by_cases hm: height x α a q ≤ x^(2*σ₉/3)
    · exact le_add_of_nonneg_of_le (by positivity) (h x α hx q t _ ht hh hm (.inr ⟨a,hq,le_rfl⟩))
    have h' := h x α hx q t _ ht (by positivity) le_rfl (.inr ⟨a,hq,le_of_not_ge hm⟩)
    rw [mul_div_assoc,normalize hx] at h'
    exact le_add_of_le_of_nonneg h' (by positivity)
  · intro ε he _
    obtain ⟨C,hC,h⟩ := typeII_both hr he
    refine ⟨C,hC,?_⟩
    intro x α hx hm t _ ht
    have hp: 0 < x := by linarith
    have h' := h x α hx 1 t _ ht (by positivity) le_rfl (.inl ⟨rfl,hm⟩)
    rwa [mul_div_assoc,normalize hx] at h'

end PrimeNinth

namespace PrimeNinth
open Finset
open scoped ComplexConjugate

lemma cs_sum {ι: Type*} (S: Finset ι) (b f: ι → ℂ) (hb: ∀ i ∈ S, ‖b i‖ ≤ 1) :
    ‖∑ i ∈ S, b i * f i‖^2 ≤ (S.card:ℝ) * ∑ i ∈ S, ‖f i‖^2 := by
  have hc := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun i => ‖f i‖)
  simp only [one_pow,sum_const,nsmul_eq_mul,mul_one,one_mul] at hc
  refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans ?_) 2).trans hc
  exact sum_le_sum fun i hi => by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hb i hi)

noncomputable def energy (x α R:ℝ) (q t:ℕ) (S: Finset ℕ) (a: ℕ → ℂ) :=
  ∑ n ∈ Icc 1 ⌊4*R⌋₊, ‖∑ m ∈ S, a m * window x α q t (m*n)‖^2

lemma rect_cs {x α R: ℝ} {q t: ℕ} {S T: Finset ℕ} {a b: ℕ → ℂ} (hr: 1 ≤ R)
    (ht: T ⊆ Icc 1 ⌊4*R⌋₊) (hb: ∀ n ∈ T, ‖b n‖ ≤ 1) :
    ‖rect x α q t S T a b‖^2 ≤ 4*R * energy x α R q t S a := by
  rw [rect_symm]
  simp only [rect,Nat.mul_comm]
  have hp: 0 < R := by linarith
  have hc: (T.card:ℝ) ≤ 4*R := by
    have h := card_le_card ht
    simp at h
    exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))
  refine (cs_sum _ _ _ hb).trans (mul_le_mul hc ?_ (by positivity) (by positivity))
  unfold energy
  simp only [Nat.mul_comm]
  exact sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => sq_nonneg _)

noncomputable def low (x:ℝ) (i j:ℕ) := max (⌊x⌋₊ / i) (⌊x⌋₊ / j)
def high (t i j:ℕ) := min (t / i) (t / j)

lemma pair_range {x M R: ℝ} {S: Finset ℕ} {t i j: ℕ} (h: Sizes x M R)
    (hs: Band M S) (hi: i ∈ S) (hj: j ∈ S) (ht: t ≤ ⌊2*x⌋₊) :
    R ≤ (low x i j:ℝ) + 1 ∧ (high t i j:ℝ) ≤ 4*R := by
  have hi' := band_pos h.hM hs hi
  have hir: 0 < (i:ℝ) := by positivity
  have hr: 0 < R := by linarith [h.hR]
  have he: ⌊x⌋₊ < (low x i j + 1)*i :=
    (Nat.div_lt_iff_lt_mul hi').mp (Nat.lt_succ_of_le (le_max_left _ _))
  have he' := (Nat.floor_lt (by linarith [h.hx]: 0 ≤ x)).mp he
  push_cast at he'
  have hf: high t i j * i ≤ ⌊2*x⌋₊ :=
    ((Nat.le_div_iff_mul_le hi').mp (min_le_left _ _)).trans ht
  have hf': (high t i j:ℝ)*i ≤ 2*x := by
    rw [← Nat.cast_mul]
    exact (Nat.cast_le.mpr hf).trans (Nat.floor_le (by linarith [h.hx]))
  constructor
  · apply le_of_mul_le_mul_right _ hir
    linarith only [he',h.eq,mul_le_mul_of_nonneg_left (hs i hi).2 hr.le]
  · apply le_of_mul_le_mul_right _ hir
    linarith only [hf',h.eq,mul_le_mul_of_nonneg_left (hs i hi).1 hr.le]

lemma pair_filter {x R: ℝ} {t i j: ℕ} (hi: 0 < i) (hj: 0 < j)
    (hu: (high t i j:ℝ) ≤ 4*R) :
    (Icc 1 ⌊4*R⌋₊).filter (fun n => i*n ∈ Ioc ⌊x⌋₊ t ∧ j*n ∈ Ioc ⌊x⌋₊ t) =
      Ioc (low x i j) (high t i j) := by
  ext n
  have he := Nat.le_floor hu
  unfold high at he
  simp only [mem_filter,mem_Icc,mem_Ioc,low,high,max_lt_iff,le_min_iff,
    Nat.div_lt_iff_lt_mul hi,Nat.div_lt_iff_lt_mul hj,Nat.le_div_iff_mul_le hi,
    Nat.le_div_iff_mul_le hj,mul_comm n i,mul_comm n j]
  constructor
  · exact fun h => ⟨⟨h.2.1.1,h.2.2.1⟩,h.2.1.2,h.2.2.2⟩
  · rintro ⟨⟨h1,h2⟩,h3,h4⟩
    have h0: 0 < n := Nat.pos_of_ne_zero (by intro hn; simp [hn] at h1)
    have hn: n ≤ t/i := (Nat.le_div_iff_mul_le hi).mpr (by rwa [mul_comm])
    have hn': n ≤ t/j := (Nat.le_div_iff_mul_le hj).mpr (by rwa [mul_comm])
    exact ⟨⟨h0,(le_min hn hn').trans he⟩,⟨h1,h3⟩,h2,h4⟩

noncomputable def freq (θ:ℝ) (i j:ℕ) := θ * ((i:ℝ)^9 - (j:ℝ)^9)
noncomputable def waves (x θ:ℝ) (t i j:ℕ) :=
  ∑ n ∈ Ioc (low x i j) (high t i j), e (freq θ i j * (n:ℝ)^9)

lemma bare_pair {x α R: ℝ} {t i j: ℕ} (hi: 0 < i) (hj: 0 < j)
    (hu: (high t i j:ℝ) ≤ 4*R) :
    (∑ n ∈ Icc 1 ⌊4*R⌋₊, window x α 1 t (i*n) * conj (window x α 1 t (j*n))) =
      waves x α t i j := by
  unfold waves
  rw [← pair_filter hi hj hu,sum_filter]
  refine sum_congr rfl fun n _ => ?_
  simp only [window,unitPhase,if_pos (Nat.coprime_one_right _),phase]
  split_ifs <;> simp_all only [and_self,not_true_eq_false,and_false,false_and,
    not_false_eq_true,map_zero,mul_zero,zero_mul]
  rw [mul_assoc (2 * Real.pi) α,mul_assoc (2 * Real.pi) α]
  change e (α * ((i*n:ℕ):ℝ)^9) * conj (e (α * ((j*n:ℕ):ℝ)^9)) = _
  rw [e_sub,freq]
  push_cast
  congr 1
  ring

end PrimeNinth

namespace PrimeNinth
open Finset

lemma dist_real (i j:ℕ): (Nat.dist i j:ℝ) = |(i:ℝ)-j| := by
  rcases le_total i j with h | h
  · rw [Nat.dist_eq_sub_of_le h,Nat.cast_sub h,abs_sub_comm,abs_of_nonneg
      (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · rw [Nat.dist_eq_sub_of_le_right h,Nat.cast_sub h,abs_of_nonneg
      (sub_nonneg.mpr (Nat.cast_le.mpr h))]

lemma ninth_gap {M: ℝ} {i j: ℕ} (hp: 1 ≤ M) (hi: M/2 ≤ i) (hj: M/2 ≤ j) :
    (Nat.dist i j:ℝ) * M^8 ≤ 256 * |(i:ℝ)^9 - (j:ℝ)^9| := by
  have aux (u v:ℝ) (hu: M/2 ≤ u) (hv: v ≤ u) (hv': 0 ≤ v) :
      (u-v)*M^8 ≤ 256 * |u^9-v^9| := by
    have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith: 0 ≤ M/2) hu 8)
      (sub_nonneg.mpr hv)
    have hf := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv' hv 8) hv'
    linarith only [he,hf,le_abs_self (u^9-v^9)]
  rw [dist_real]
  rcases le_total (i:ℝ) j with h | h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h),abs_sub_comm ((i:ℝ)^9)]
    exact aux _ _ hj h (by positivity)
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact aux _ _ hi h (by positivity)

lemma dist_bound {M: ℝ} {i j: ℕ} (hi: (i:ℝ) ≤ M) (hj: (j:ℝ) ≤ M) :
    (Nat.dist i j:ℝ) ≤ M := by
  rw [dist_real,abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i,Nat.cast_nonneg (α := ℝ) j]

lemma band_card {x M R: ℝ} {S: Finset ℕ} (h: Sizes x M R) (hs: Band M S) :
    (S.card:ℝ) ≤ M := card_le_real (by linarith [h.hM])
      (fun i hi => ⟨band_pos h.hM hs hi,(hs i hi).2⟩)

end PrimeNinth

namespace PrimeNinth
open Finset Filter

lemma eventually_torsion {η: ℝ} (hη: 0 < η) :
    ∀ᶠ x: ℝ in atTop, ∀ (q:ℕ) [NeZero q], (q:ℝ) ≤ x →
      ((torsion (ZMod q)ˣ).card:ℝ) ≤ x^η := by
  obtain ⟨C,hC,h⟩ := torsion_slow (half_pos hη)
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (half_pos hη)).eventually (eventually_ge_atTop C)] with x hx hc
  intro q _ hq
  refine (h q).trans ?_
  conv_rhs => rw [← add_halves η,Real.rpow_add (by linarith: 0 < x)]
  exact mul_le_mul hc (Real.rpow_le_rpow (by positivity) hq (half_pos hη).le)
    (by positivity) (by positivity)

lemma eventually_divisors {η: ℝ} (hη: 0 < η) :
    ∀ᶠ x: ℝ in atTop, ∀ n: ℕ, (n:ℝ) ≤ x^6 → (n.divisors.card:ℝ) ≤ x^η := by
  have hp: 0 < η/12 := by positivity
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (half_pos hη)).eventually
      (eventually_ge_atTop (Nat.divisorRpowBoundConst (η/12)))] with x hx hc
  intro n hn
  have hxp: 0 < x := by linarith
  refine (Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hp n).trans
    ((mul_le_mul hc (Real.rpow_le_rpow (by positivity) hn hp.le) (by positivity) (by positivity)).trans_eq ?_)
  change x^(η/2) * ((x^6)^((η/12:ℝ))) = _
  rw [←Real.rpow_natCast_mul hxp.le,←Real.rpow_add hxp]
  congr 1
  norm_num
  ring

def MajorRects: Prop :=
  ∀ η: ℝ, 0 < η → ∀ᶠ x: ℝ in atTop, ∀ (α:ℝ) (q t:ℕ) (D:ℝ),
    t ≤ ⌊2*x⌋₊ → 0 < D → D ≤ x^(2*σ₉/3) →
    ∀ a, Approximation x α a q → D ≤ height x α a q →
    RectBound x α q t (x^(1+η) / Real.sqrt D)

def MinorRects: Prop :=
  ∀ᶠ x: ℝ in atTop, ∀ (α:ℝ) (t:ℕ), t ≤ ⌊2*x⌋₊ → (∀ a r, ¬ Approximation x α a r) →
    RectBound x α 1 t (x^(1-σ₉/3))

end PrimeNinth

/- 主弧上先作平方和，再对单位群中的九次幂应用正交性。 -/
namespace PrimeNinth
open Finset MeasureTheory
open scoped ComplexConjugate

noncomputable def model {q: ℕ} (x θ:ℝ) (a: ZMod q) (t m n:ℕ) (v: ZMod q): ℂ :=
  if m*n ∈ Ioc ⌊x⌋₊ t then
    e (θ * (m:ℝ)^9 * (n:ℝ)^9) * zmodChar q (a * (m:ZMod q)^9 * v)
  else 0

noncomputable def modeFreq {q: ℕ} (a: ZMod q) (i j:ℕ) :=
  a * ((i:ZMod q)^9 - (j:ZMod q)^9)

lemma model_pair {q: ℕ} [NeZero q] (x θ:ℝ) (a: ZMod q) (t i j n:ℕ) (v: ZMod q) :
    model x θ a t i n v * conj (model x θ a t j n v) =
    if i*n ∈ Ioc ⌊x⌋₊ t ∧ j*n ∈ Ioc ⌊x⌋₊ t then
      e (freq θ i j * (n:ℝ)^9) * zmodChar q (modeFreq a i j * v)
    else 0 := by
  unfold model
  by_cases hi: i*n ∈ Ioc ⌊x⌋₊ t <;> by_cases hj: j*n ∈ Ioc ⌊x⌋₊ t <;> simp only
    [hi,hj,if_true,if_false,and_self,true_and,false_and,and_false,map_zero,mul_zero,zero_mul]
  rw [map_mul,mul_mul_mul_comm,e_sub,← zmodChar_neg,← zmodChar_add]
  unfold freq modeFreq
  congr 2 <;> ring

lemma model_all {q: ℕ} [NeZero q] {x θ R: ℝ} {a: ZMod q} (ha: IsUnit a)
    {t i j: ℕ} (hi: 0 < i) (hj: 0 < j) (hu: (high t i j:ℝ) ≤ 4*R) :
    (∑ p ∈ (Icc 1 ⌊4*R⌋₊) ×ˢ (univ: Finset (ZMod q)),
      model x θ a t i p.1 p.2 * conj (model x θ a t j p.1 p.2)) =
    if (i:ZMod q)^9 = (j:ZMod q)^9 then waves x θ t i j * (q:ℂ) else 0 := by
  have he: modeFreq a i j = 0 ↔ (i:ZMod q)^9 = (j:ZMod q)^9 := by
    rw [modeFreq,← mul_zero a,ha.mul_right_inj,sub_eq_zero]
  rw [sum_product]
  simp_rw [model_pair]
  unfold waves
  rw [← pair_filter hi hj hu,sum_filter,sum_mul]
  by_cases h: (i:ZMod q)^9 = (j:ZMod q)^9
  · rw [if_pos h]
    refine sum_congr rfl fun n _ => ?_
    split <;> simp [*,← mul_sum,sum_zmodChar_mul,he]
  · rw [if_neg h]
    refine sum_eq_zero fun n _ => ?_
    split <;> simp [*,← mul_sum,sum_zmodChar_mul,he]

lemma model_unit {q: ℕ} [NeZero q] {x α R: ℝ} {a: ℤ}
    {t i j: ℕ} (hi: 0 < i) (hj: 0 < j) (hu: (high t i j:ℝ) ≤ 4*R)
    (hci: i.Coprime q) (hcj: j.Coprime q) :
    let θ := α - a/(q:ℝ)
    (∑ n ∈ Icc 1 ⌊4*R⌋₊, window x α q t (i*n) * conj (window x α q t (j*n))) -
    (∑ p ∈ (Icc 1 ⌊4*R⌋₊) ×ˢ (univ: Finset (ZMod q)ˣ),
      model x θ (a:ZMod q) t i p.1 ((p.2:ZMod q)^9) *
        conj (model x θ (a:ZMod q) t j p.1 ((p.2:ZMod q)^9))) / (q:ℂ) =
    ∑ n ∈ Ioc (low x i j) (high t i j), e (freq θ i j * (n:ℝ)^9) *
      (modphase q (modeFreq (a:ZMod q) i j) n - complete q (modeFreq (a:ZMod q) i j) / (q:ℂ)) := by
  intro θ
  rw [sum_product,sum_div,← sum_sub_distrib,← pair_filter hi hj hu,sum_filter]
  refine sum_congr rfl fun n _ => ?_
  have hw (m:ℕ) (hc: m.Coprime q) :
      window x α q t (m*n) =
      if n.Coprime q then model x θ (a:ZMod q) t m n ((n:ZMod q)^9) else 0 := by
    simp only [window,unitPhase,Nat.coprime_mul_iff_left,hc,true_and,model,split_phase (q := q) a]
    split_ifs <;> first | rfl | tauto
  rw [hw i hci,hw j hcj]
  unfold modphase complete
  by_cases hn: n.Coprime q
  · simp only [if_pos hn,model_pair]
    by_cases h: i*n ∈ Ioc ⌊x⌋₊ t ∧ j*n ∈ Ioc ⌊x⌋₊ t
    · simp only [if_pos h,← mul_sum]; ring
    · simp only [if_neg h,sum_const_zero,zero_div,sub_zero]
  · simp only [if_neg hn,model_pair,map_zero,zero_mul]
    by_cases h: i*n ∈ Ioc ⌊x⌋₊ t ∧ j*n ∈ Ioc ⌊x⌋₊ t
    · simp only [if_pos h,← mul_sum]; ring
    · simp only [if_neg h,sum_const_zero,zero_div,sub_zero]

lemma energy_eq {ι: Type*} (S: Finset ℕ) (T: Finset ι) (c: ℕ → ℂ) (F: ℕ → ι → ℂ) :
    ((∑ n ∈ T, ‖∑ m ∈ S, c m * F m n‖^2:ℝ):ℂ) =
      ∑ i ∈ S, ∑ j ∈ S, c i * conj (c j) * ∑ n ∈ T, F i n * conj (F j n) := by
  simp only [Complex.ofReal_sum,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,
    map_sum, map_mul, mul_sum, sum_mul]
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun n _ => ?_
  ring

end PrimeNinth

namespace PrimeNinth
open Finset MeasureTheory
open scoped ComplexConjugate

lemma freq_bound {x M R: ℝ} {S: Finset ℕ} {i j: ℕ} (θ:ℝ) (h: Sizes x M R)
    (hs: Band M S) (hi: i ∈ S) (hj: j ∈ S) :
    |freq θ i j| * R^9 ≤ |θ| * x^9 := by
  have hr: 0 < R := by linarith [h.hR]
  have he: |(i:ℝ)^9 - (j:ℝ)^9| ≤ M^9 := by
    rw [abs_le]
    constructor <;> linarith only [pow_le_pow_left₀ (by positivity) (hs i hi).2 9,
      pow_le_pow_left₀ (by positivity) (hs j hj).2 9,show 0 ≤ (i:ℝ)^9 by positivity,
      show 0 ≤ (j:ℝ)^9 by positivity]
  rw [freq,abs_mul,← h.eq,mul_pow,←mul_assoc]
  gcongr

lemma wave_error {q: ℕ} [NeZero q] {x α M R: ℝ} {a: ℤ} {t i j: ℕ} {S: Finset ℕ}
    (h: Sizes x M R) (hs: Band M S) (hi: i ∈ S) (hj: j ∈ S) (ht: t ≤ ⌊2*x⌋₊)
    (u: ZMod q) :
    let θ := α - a/(q:ℝ)
    ‖∑ n ∈ Ioc (low x i j) (high t i j), e (freq θ i j * (n:ℝ)^9) *
      (modphase q u n - complete q u / (q:ℂ))‖ ≤ 10000000 * height x α a q := by
  intro θ
  have hp := NeZero.pos q
  have hx: 0 < x := by linarith [h.hx]
  have hh: 0 < height x α a q := by unfold height; positivity
  by_cases hle: low x i j ≤ high t i j
  · have he: (q:ℝ) * (1 + |θ| * x^9) = height x α a q := by
      simpa [θ] using height_split a α x hp (show 1 ≤ (1:ℕ) from le_rfl)
    have hb := (pair_range h hs hi hj ht).2
    have hg := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb 9)
      (abs_nonneg (freq θ i j))
    have hf := freq_bound θ h hs hi hj
    refine (completion_error u (freq θ i j) hle).trans ?_
    rw [←he]
    have hu: (1 + 8 * |freq θ i j| * (high t i j:ℝ)^9) * 4 ≤
        10000000 * (1 + |θ| * x^9) := by
      linarith only [hg,hf,show 0 ≤ |θ| * x^9 by positivity]
    exact (by convert mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) q) using 1 <;> ring)
  · rw [Ioc_eq_empty_of_le (le_of_not_ge hle),sum_empty,norm_zero]
    positivity

noncomputable def meanEnergy {q: ℕ} [NeZero q] (x θ R:ℝ) (a: ZMod q)
    (t:ℕ) (S: Finset ℕ) (c: ℕ → ℂ) :=
  (∑ p ∈ (Icc 1 ⌊4*R⌋₊) ×ˢ (univ: Finset (ZMod q)ˣ),
    ‖∑ i ∈ S, c i * model x θ a t i p.1 ((p.2: ZMod q)^9)‖^2) / (q:ℝ)

lemma energy_error {q: ℕ} [NeZero q] {x α M R: ℝ} {a: ℤ} {t: ℕ} {S: Finset ℕ}
    {c: ℕ → ℂ} (h: Sizes x M R) (hs: Band M S) (ht: t ≤ ⌊2*x⌋₊)
    (hc: ∀ i ∈ S, ‖c i‖ ≤ 1) (hu: ∀ i ∈ S, i.Coprime q) :
    energy x α R q t S c ≤ meanEnergy x (α-a/(q:ℝ)) R (a:ZMod q) t S c +
      M^2 * (10000000 * height x α a q) := by
  let θ := α-a/(q:ℝ)
  have hp := NeZero.pos q
  have hx: 0 < x := by linarith [h.hx]
  have hh: 0 < height x α a q := by unfold height; positivity
  have hS: (S.card:ℝ) ≤ M := card_le_real (by linarith [h.hM])
    (fun i hi => ⟨band_pos h.hM hs hi,(hs i hi).2⟩)
  rw [← sub_le_iff_le_add']
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub]
  unfold energy meanEnergy
  rw [Complex.ofReal_div,Complex.ofReal_natCast,
    energy_eq S _ c (fun i n => window x α q t (i*n)),
    energy_eq S _ c (fun i (p: ℕ × (ZMod q)ˣ) => model x θ (a:ZMod q) t i p.1 ((p.2:ZMod q)^9))]
  rw [sum_div,←sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ =>
      (S.card:ℝ) * (10000000 * height x α a q)) ?_).trans ?_)
  · intro i hi
    rw [sum_div,←sum_sub_distrib,← nsmul_eq_mul,← sum_const]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
    rw [mul_div_assoc,←mul_sub,norm_mul,norm_mul,Complex.norm_conj,model_unit (a := a) (α := α)
      (band_pos h.hM hs hi) (band_pos h.hM hs hj) (pair_range h hs hi hj ht).2 (hu i hi) (hu j hj)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (hc i hi) (norm_nonneg _) (hc j hj))).trans
      (wave_error (a := a) h hs hi hj ht _)
  · rw [sum_const,nsmul_eq_mul,←mul_assoc,←sq]
    gcongr

end PrimeNinth

namespace PrimeNinth
open Finset MeasureTheory
open scoped ComplexConjugate

lemma lift_energy {q: ℕ} [NeZero q] (f: ZMod q → ℝ) (hf: ∀ u, 0 ≤ f u) :
    ∑ u: (ZMod q)ˣ, f ((u:ZMod q)^9) ≤ (torsion (ZMod q)ˣ).card * ∑ u, f u := by
  have he := sum_pow_nine_le (fun u: (ZMod q)ˣ => f u) (fun u => hf _)
  simp only [Units.val_pow_eq_pow_val] at he
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hin: Function.Injective (fun u: (ZMod q)ˣ => (u:ZMod q)) := Units.val_injective
  apply le_trans (b := ∑ v ∈ univ.image (fun u: (ZMod q)ˣ => (u:ZMod q)), f v)
  · rw [sum_image hin.injOn]
  · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hf i)

def cluster (q i:ℕ) (S: Finset ℕ) :=
  S.filter fun j: ℕ => (i:ZMod q)^9 = (j:ZMod q)^9

lemma ortho_mean {q: ℕ} [NeZero q] {x θ M R: ℝ} {a: ZMod q} {t: ℕ} {S: Finset ℕ}
    {c: ℕ → ℂ} (h: Sizes x M R) (hs: Band M S) (ht: t ≤ ⌊2*x⌋₊)
    (hc: ∀ i ∈ S, ‖c i‖ ≤ 1) (ha: IsUnit a) :
    meanEnergy x θ R a t S c ≤ (torsion (ZMod q)ˣ).card *
      ∑ i ∈ S, ∑ j ∈ cluster q i S, ‖waves x θ t i j‖ := by
  have hp := NeZero.pos q
  let T := Icc 1 ⌊4*R⌋₊
  let F (i:ℕ) (p: ℕ × ZMod q) := model x θ a t i p.1 p.2
  let E (n:ℕ) (u: ZMod q) := ‖∑ i ∈ S, c i * F i (n,u)‖^2
  have hE: (∑ n ∈ T, ∑ u: (ZMod q)ˣ, E n ((u:ZMod q)^9)) ≤
      (torsion (ZMod q)ˣ).card * ∑ p ∈ T ×ˢ (univ: Finset (ZMod q)), E p.1 p.2 := by
    rw [sum_product,mul_sum]
    exact sum_le_sum (fun n _ => lift_energy (E n) (fun _ => sq_nonneg _))
  unfold meanEnergy
  rw [div_le_iff₀ (by positivity),sum_product,mul_assoc]
  refine hE.trans (mul_le_mul_of_nonneg_left
    ((gram_bound S (T ×ˢ univ) c hc F).trans ?_) (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [cluster,sum_filter,sum_mul]
  refine sum_le_sum fun j hj => ?_
  unfold F T
  rw [model_all ha (band_pos h.hM hs hi) (band_pos h.hM hs hj) (pair_range h hs hi hj ht).2]
  split <;> simp [norm_mul]

lemma clean_band {x α: ℝ} {q t: ℕ} {S T: Finset ℕ} {a b: ℕ → ℂ} :
    rect x α q t S T a b = rect x α q t (S.filter (fun m => m.Coprime q)) T a b := by
  symm
  refine sum_subset (filter_subset _ _) (fun m hm hne => ?_)
  have h: ¬m.Coprime q := fun h => hne (mem_filter.mpr ⟨hm,h⟩)
  simp [window,unitPhase,Nat.coprime_mul_iff_left,h]

end PrimeNinth

namespace PrimeNinth
open Finset

lemma class_card {q i k: ℕ} [NeZero q] {S: Finset ℕ}
    (hu: ∀ j ∈ S, j.Coprime q) (hi: i ∈ S) :
    ((cluster q i S).filter (fun j => Nat.dist i j / q = k)).card ≤
      2 * (torsion (ZMod q)ˣ).card := by
  let G := (ZMod q)ˣ
  let v (j:ℕ): G := if h: j.Coprime q then ZMod.unitOfCoprime j h else 1
  have hv (j) (hj: j ∈ S): (v j:ZMod q) = j := by
    rw [show v j = _ from dif_pos (hu j hj),ZMod.coe_unitOfCoprime]
  let f (j:ℕ) := (decide (i ≤ j),v j / v i)
  have hcard: ((univ: Finset Bool) ×ˢ torsion G).card = 2 * (torsion G).card := by simp
  rw [←hcard]
  apply card_le_card_of_injOn f
  · intro j hj
    obtain ⟨hj,_⟩ := mem_filter.mp hj
    obtain ⟨hj,he⟩ := mem_filter.mp hj
    refine mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    change (v j / v i)^9 = 1
    rw [div_pow,div_eq_one]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,hv j hj,hv i hi,he]
  · intro j hj l hl he
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    obtain ⟨hl,hl'⟩ := mem_filter.mp hl
    have h1: (i ≤ j) ↔ (i ≤ l) := by simpa [f] using congrArg Prod.fst he
    have h2: v j = v l := (Equiv.divRight (v i)).injective (show v j / v i = v l / v i from congrArg Prod.snd he)
    have h3: (j:ZMod q) = l := by
      rw [←hv j (mem_filter.mp hj).1,←hv l (mem_filter.mp hl).1,h2]
    have h4: (Nat.dist i j:ZMod q) = Nat.dist i l := by
      by_cases h: i ≤ j
      · have h' := h1.mp h
        rw [Nat.dist_eq_sub_of_le h,Nat.dist_eq_sub_of_le h',Nat.cast_sub h,Nat.cast_sub h',h3]
      · have h': l ≤ i := by omega
        have h'': j ≤ i := by omega
        rw [Nat.dist_eq_sub_of_le_right h'',Nat.dist_eq_sub_of_le_right h',
          Nat.cast_sub h'',Nat.cast_sub h',h3]
    have h5 := (ZMod.natCast_eq_natCast_iff' ..).mp h4
    have h6 := Nat.div_add_mod (Nat.dist i j) q
    have h7 := Nat.div_add_mod (Nat.dist i l) q
    rw [hj',h5,←hl',h7] at h6
    unfold Nat.dist at h6
    omega

end PrimeNinth

namespace PrimeNinth
open Finset

lemma scale_size {x D H M R: ℝ} (h: Sizes x M R) (hD: 0 < D)
    (hd: D ≤ x^(2*σ₉/3)) (hh: H ≤ x^(12/25:ℝ)): D ≤ M ∧ D*H ≤ 2*R := by
  have hx: 1 ≤ x := by linarith [h.hx]
  have hp: 0 < x := by linarith
  have hr: 1 ≤ R := h.hR
  constructor
  · exact hd.trans ((Real.rpow_le_rpow_of_exponent_le hx
      (by unfold σ₉; norm_num: 2*σ₉/3 ≤ 1/100)).trans h.large)
  have hs: x ≤ 2*R^2 := by nlinarith [h.eq,h.small]
  calc
    D*H ≤ D * x^(12/25:ℝ) := mul_le_mul_of_nonneg_left hh hD.le
    _ ≤ x^(2*σ₉/3) * x^(12/25:ℝ) := mul_le_mul_of_nonneg_right hd (by positivity)
    _ ≤ x^(1/2:ℝ) := by rw [← Real.rpow_add hp]; exact Real.rpow_le_rpow_of_exponent_le hx
                           (by unfold σ₉; norm_num)
    _ ≤ 2*R := by rw [←Real.sqrt_eq_rpow]; exact Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩

lemma class_wave {q i j t k: ℕ} {x θ D M R H: ℝ} {S: Finset ℕ}
    (h: Sizes x M R) (hs: Band M S) (hi: i ∈ S) (hj: j ∈ S) (ht: t ≤ ⌊2*x⌋₊)
    (hD: 0 < D) (hDM: D ≤ M) (hDH: D*H ≤ 2*R) (hd: D ≤ H)
    (he: H = q * (1 + |θ| * x^9)) (hq: 1 ≤ q) (hk: Nat.dist i j / q = k) :
    ‖waves x θ t i j‖ ≤ 2000000000 * x / D * ((k:ℝ)+1)⁻¹ := by
  have hr: 0 < R := by linarith [h.hR]
  have hx: 0 < x := by linarith [h.hx]
  have hm: 0 < M := by linarith
  have hq': (1:ℝ) ≤ q := by exact_mod_cast hq
  let B := |freq θ i j| * R^9
  have hb: 0 ≤ B := by unfold B; positivity
  have hdM := dist_bound (hs i hi).2 (hs j hj).2
  have hk': (k:ℝ) * q ≤ Nat.dist i j := by
    exact_mod_cast
      (Nat.le_div_iff_mul_le hq).mp hk.ge
  have hkM: (k:ℝ)+1 ≤ 2*M := by nlinarith [h.hM]
  have hg: (Nat.dist i j:ℝ) * (|θ| * x^9) ≤ 256 * M * B := by
    have hf := ninth_gap h.hM (hs i hi).1 (hs j hj).1
    have hn: 0 ≤ M * |θ| * R^9 := by positivity
    unfold B
    rw [freq,abs_mul,← h.eq,mul_pow]
    linarith only [mul_le_mul_of_nonneg_right hf hn]
  have hkD: ((k:ℝ)+1) * D ≤ 256 * M * (1+B) := by
    have h1 := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) k)
    rw [he] at h1
    linarith only [h1,hg,hk',hDM,hdM,hm,
      mul_le_mul_of_nonneg_right hk' (show 0 ≤ |θ| * x^9 by positivity)]
  have hbH: B ≤ H := (freq_bound θ h hs hi hj).trans (by
    rw [he]; nlinarith [show 0 ≤ |θ| * x^9 by positivity])
  obtain ⟨hl,hu⟩ := pair_range h hs hi hj ht
  have h1: 24 * R / (1+B) * ((k:ℝ)+1) * D ≤ 6144*x := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hkD hr.le,
      congrArg (fun z: ℝ => z * (1+B)) h.eq]
  have h2: ((k:ℝ)+1) * (D*B) ≤ 4*x := by
    have hu' := (mul_le_mul_of_nonneg_left hbH hD.le).trans hDH
    exact (mul_le_mul hkM hu' (by positivity) (by positivity)).trans_eq (by rw [←h.eq];ring)
  refine (oscillation h.hR hl hu (β := freq θ i j)).trans ?_
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),le_div_iff₀ hD]
  change (24*R/(1+B)+400000000*B)*((k:ℝ)+1)*D ≤ _
  linarith only [h1,h2,hx]

lemma cluster_sum {q i t: ℕ} [NeZero q] {x θ D M R H: ℝ} {S: Finset ℕ}
    (h: Sizes x M R) (hs: Band M S) (hi: i ∈ S) (ht: t ≤ ⌊2*x⌋₊)
    (hD: 0 < D) (hDM: D ≤ M) (hDH: D*H ≤ 2*R) (hd: D ≤ H)
    (he: H = q * (1 + |θ| * x^9)) (hu: ∀ j ∈ S, j.Coprime q) :
    ∑ j ∈ cluster q i S, ‖waves x θ t i j‖ ≤
      2 * (torsion (ZMod q)ˣ).card * (2000000000 * x / D) * (1+Real.log (2*x)) := by
  have hx: 0 < x := by linarith [h.hx]
  have hm: M ≤ x := by nlinarith [h.hM,h.hR,h.eq]
  let N := ⌊2*x⌋₊
  have hn: 1 ≤ N := Nat.le_floor (by norm_num; linarith [h.hx])
  have hf (j) (hj: j ∈ cluster q i S): Nat.dist i j / q ∈ range N := by
    have h1 := (dist_bound (hs i hi).2 (hs j (mem_filter.mp hj).1).2).trans hm
    have h2: Nat.dist i j + 1 ≤ N := Nat.le_floor (by push_cast; linarith [h.hx])
    exact mem_range.mpr ((Nat.div_le_self _ _).trans_lt h2)
  have hl: ∑ k ∈ range N, ((k:ℝ)+1)⁻¹ ≤ 1+Real.log (2*x) := by
    have heq: ∑ k ∈ range N, ((k:ℝ)+1)⁻¹ = harmonic N := by
      simp [harmonic]
    rw [heq]
    exact (harmonic_le_one_add_log N).trans (by
      gcongr
      exact Nat.floor_le (by positivity))
  rw [← sum_fiberwise_of_maps_to hf]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity :
    0 ≤ 2 * ((torsion (ZMod q)ˣ).card:ℝ) * (2000000000 * x / D)))
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  refine (sum_le_sum fun j hj => class_wave h hs hi (mem_filter.mp (mem_filter.mp hj).1).1
    ht hD hDM hDH hd he (NeZero.pos q) (mem_filter.mp hj).2).trans ?_
  rw [sum_const,nsmul_eq_mul,←mul_assoc]
  have hc := Nat.cast_le (α := ℝ) |>.mpr (class_card (k := k) hu hi)
  push_cast at hc
  gcongr; exact hc

end PrimeNinth

namespace PrimeNinth
open Finset Filter

lemma major_square {x α D M R: ℝ} {q t: ℕ} [NeZero q] {a: ℤ} {S T: Finset ℕ} {c b: ℕ → ℂ}
    (h: Sizes x M R) (ht: t ≤ ⌊2*x⌋₊) (hD: 0 < D) (hd: D ≤ x^(2*σ₉/3))
    (hq: Approximation x α a q) (hda: D ≤ height x α a q)
    (hs: Band M S) (hT: T ⊆ Icc 1 ⌊4*R⌋₊) (hc: ∀ i ∈ S, ‖c i‖ ≤ 1)
    (hb: ∀ n ∈ T, ‖b n‖ ≤ 1) (hu: ∀ i ∈ S, i.Coprime q) :
    ‖rect x α q t S T c b‖^2 * D ≤
      (16000000000 * ((torsion (ZMod q)ˣ).card:ℝ)^2 * (1+Real.log (2*x)) + 80000000) * x^2 := by
  have hx: 0 < x := by linarith [h.hx]
  have hl: 0 ≤ Real.log (2*x) := Real.log_nonneg (by linarith [h.hx])
  have hm: 0 < M := by linarith [h.hM]
  have hr: 0 < R := by linarith [h.hR]
  let θ := α-a/(q:ℝ)
  let H := height x α a q
  let K: ℝ := (torsion (ZMod q)ˣ).card
  have hK: 0 ≤ K := by unfold K; positivity
  have he: H = q * (1 + |θ| * x^9) := by
    simpa [θ,H] using (height_split a α x hq.1 (show 1 ≤ (1:ℕ) from le_rfl)).symm
  obtain ⟨h1,h2⟩ := scale_size h hD hd hq.2.2
  let B := 2 * K * (2000000000 * x / D) * (1+Real.log (2*x))
  have hB: 0 ≤ B := by unfold B; positivity
  have h3: meanEnergy x θ R (a:ZMod q) t S c ≤ K * (M * B) := by
    refine (ortho_mean h hs ht hc (unit_int hq.2.1)).trans (mul_le_mul_of_nonneg_left ?_ hK)
    refine (sum_le_sum (g := fun _ => B) fun i hi => cluster_sum h hs hi ht hD h1 h2 hda he hu).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (band_card h hs) hB
  have hc' := (energy_error (a := a) (α := α) h hs ht hc hu).trans (add_le_add h3 le_rfl)
  refine (mul_le_mul_of_nonneg_right ((rect_cs h.hR hT hb).trans
    (mul_le_mul_of_nonneg_left hc' (by positivity))) hD.le).trans ?_
  rw [mul_add,add_mul,add_mul]
  refine add_le_add ?_ ?_
  · unfold B
    change 4*R*(K*(M*(2*K*(2000000000*x/D)*(1+Real.log (2*x)))))*D ≤ 16000000000 * K^2 * (1+Real.log (2*x)) * x^2
    rw [←h.eq]
    field_simp
    <;> ring_nf <;> exact le_rfl
  · have he' := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 40000000*R*M^2 by positivity)
    conv_rhs => rw [←h.eq]
    linarith only [he']

theorem major_rects: MajorRects := by
  intro ε he
  let η := ε/2
  have hη: 0 < η := half_pos he
  let C := (1+1/(η/2)) * (2:ℝ)^(η/2)
  filter_upwards [eventually_ge_atTop (2:ℝ), eventually_torsion hη,
    (tendsto_rpow_atTop (half_pos hη)).eventually (eventually_ge_atTop C),
    (tendsto_rpow_atTop hη).eventually (eventually_ge_atTop 17000000000)]
      with x hx hk hC hx'
  intro α q t D ht hD hd a hq hda M R h S T hs hT c b hc hb
  have hxp: 0 < x := by linarith
  have hp := hq.1
  have: NeZero q := ⟨by omega⟩
  have hqx: (q:ℝ) ≤ x := (show (q:ℝ) ≤ height x α a q by
      unfold height; exact le_add_of_nonneg_right (by positivity)).trans
    (hq.2.2.trans (Real.rpow_le_self_of_one_le (by linarith) (by norm_num)))
  have hl: 1 + Real.log (2*x) ≤ x^η := by
    refine (log_2x hx (half_pos hη)).trans ?_
    conv_rhs => rw [← add_halves η,Real.rpow_add hxp]
    exact mul_le_mul_of_nonneg_right hC (by positivity)
  have hl': 0 ≤ Real.log (2*x) := Real.log_nonneg (by linarith)
  have hl'': 17000000000 ≤ x^η := hx'
  rw [clean_band]
  apply le_of_pow_le_pow_left₀ (by decide: (2:ℕ) ≠ 0) (by positivity)
  rw [div_pow,Real.sq_sqrt hD.le,le_div_iff₀ hD]
  refine (major_square h ht hD hd hq hda (fun i hi => hs i (mem_filter.mp hi).1)
      hT (fun i hi => hc i (mem_filter.mp hi).1) hb (fun i hi => (mem_filter.mp hi).2)).trans ?_
  have hu: 1 ≤ (x^η)^3 := one_le_pow₀ (by linarith)
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (hk q hqx) 2) (by norm_num: (0:ℝ) ≤ 16000000000))
    hl (by positivity) (by positivity)
  rw [show 1+ε = 1+(η+η) by unfold η;ring,Real.rpow_add hxp,Real.rpow_add hxp,Real.rpow_one]
  refine (mul_le_mul_of_nonneg_right (show
    16000000000 * ((torsion (ZMod q)ˣ).card:ℝ)^2 * (1+Real.log (2*x)) + 80000000 ≤
    (x^η)^4 from ?_) (sq_nonneg x)).trans_eq (by ring)
  linarith only [hu,h1,mul_le_mul_of_nonneg_right hl'' (show 0 ≤ (x^η)^3 by positivity)]

end PrimeNinth

/- 次弧上的逆定理。先用均值估计找逼近，再分最大公因数处理非互素的剩余类。 -/
namespace PrimeNinth
open Finset MeasureTheory

lemma mult_cover {q d: ℕ} [NeZero q] (hd: 0 < d) (a: ZMod q) (ha: IsUnit a)
    (f: ZMod q → ℝ) (hf: ∀ i, 0 ≤ f i) :
    ∑ x: (ZMod q)ˣ, f (a * d * (x:ZMod q)) ≤ d * ∑ y, f y := by
  let F (x: (ZMod q)ˣ) := (d * (x:ZMod q).val / q, a * d * (x:ZMod q))
  have hi: Function.Injective F := by
    intro x y he
    have h₁: d * (x:ZMod q).val / q = d * (y:ZMod q).val / q := congrArg Prod.fst he
    have h₂: a * d * (x:ZMod q) = a * d * (y:ZMod q) := congrArg Prod.snd he
    rw [mul_assoc,mul_assoc,ha.mul_right_inj] at h₂
    have h₃: d * (x:ZMod q).val % q = d * (y:ZMod q).val % q := by
      rw [←ZMod.natCast_eq_natCast_iff',Nat.cast_mul,Nat.cast_mul,
        ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,h₂]
    have h := Nat.div_add_mod (d * (x:ZMod q).val) q
    rw [h₁,h₃,Nat.div_add_mod] at h
    exact Units.ext (ZMod.val_injective q (Nat.eq_of_mul_eq_mul_left hd h.symm))
  have hs: univ.image F ⊆ (range d) ×ˢ univ := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul (NeZero.pos q)).mpr
      (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hd)),mem_univ _⟩
  have h := sum_le_sum_of_subset_of_nonneg (f := fun p: ℕ × ZMod q => f p.2) hs
    (fun p _ _ => hf _)
  simp only [sum_image hi.injOn,sum_product,sum_const,card_range,nsmul_eq_mul] at h
  exact h

lemma complete_nonunit {q g: ℕ} [NeZero q] (hg: 0 < g) (a: ZMod q) (ha: IsUnit a) :
    ‖complete q (a * (g:ZMod q)^8)‖ ≤ Real.sqrt q * (g:ℝ)^4 * (torsion (ZMod q)ˣ).card := by
  let G := (ZMod q)ˣ
  let F := fun x: G => ‖complete q (a * (g:ZMod q)^8 * (x:ZMod q))‖^2
  have h := sum_pow_nine_le F (fun _ => sq_nonneg _)
  have he (x: G): F (x^9) = ‖complete q (a * (g:ZMod q)^8)‖^2 := by
    unfold F
    rw [Units.val_pow_eq_pow_val, complete_invariance]
  simp_rw [he] at h
  rw [sum_const, nsmul_eq_mul, card_univ] at h
  have hh := mult_cover (pow_pos hg 8) a ha (fun v => ‖complete q v‖^2) (fun _ => sq_nonneg _)
  rw [complete_parseval] at hh
  push_cast at hh
  apply le_of_pow_le_pow_left₀ (by decide: (2:ℕ) ≠ 0) (by positivity)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card G by positivity)
  refine h.trans ((mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  unfold G
  ring

noncomputable def rationalPhase (q:ℕ) (a:ℤ) (j:ℕ): ℂ :=
  zmodChar q ((a:ZMod q) * (j:ZMod q)^9)

noncomputable def allComplete (q:ℕ) (a:ℤ) :=
  ∑ j ∈ range q, rationalPhase q a j

lemma gcd_block (g s:ℕ) [NeZero g] [NeZero s] (a:ℤ) :
    (∑ j ∈ (range (g*s)).filter (fun j => j.gcd (g*s) = g), rationalPhase (g*s) a j) =
    complete s ((a:ZMod s) * (g:ZMod s)^8) := by
  have hg := NeZero.pos g
  rw [← modphase_sum]
  unfold modphase
  rw [←sum_filter]
  symm
  refine sum_bij (fun n _ => g*n) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨h1,h2⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp h1) hg),
      by rw [Nat.gcd_mul_left,h2.gcd_eq_one,mul_one]⟩
  · intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_left hg he
  · intro j hj
    obtain ⟨h1,h2⟩ := mem_filter.mp hj
    have hd: g ∣ j := h2 ▸ Nat.gcd_dvd_left j (g*s)
    obtain ⟨n,rfl⟩ := hd
    rw [Nat.gcd_mul_left] at h2
    refine ⟨n,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_of_mul_lt_mul_left (mem_range.mp h1)),?_⟩,rfl⟩
    exact Nat.eq_of_mul_eq_mul_left hg (by rw [h2,mul_one])
  · intro n _
    unfold rationalPhase
    rw [show (a:ZMod s) * (g:ZMod s)^8 * (n:ZMod s)^9 =
        ((a * (g:ℤ)^8 * (n:ℤ)^9:ℤ): ZMod s) by push_cast; rfl,
      show (a:ZMod (g*s)) * ((g*n:ℕ):ZMod (g*s))^9 =
        ((a*((g*n:ℕ):ℤ)^9:ℤ):ZMod (g*s)) by push_cast; rfl,zmod_e_int,zmod_e_int]
    have hp: 0 < (g:ℝ) := by positivity
    have hs := NeZero.pos s
    push_cast
    congr 1
    field_simp
    <;> ring

lemma all_complete_bound {q: ℕ} [NeZero q] (a:ℤ) (ha: Int.gcd a q = 1)
    {G K: ℝ} (hg: 0 < G) (hk: 0 < K)
    (hK: ∀ (s:ℕ) [NeZero s], s ≤ q → ((torsion (ZMod s)ˣ).card:ℝ) ≤ K) :
    ‖allComplete q a / (q:ℂ)‖ ≤ (q.divisors.card:ℝ) *
      (1/G + K * G^4 / Real.sqrt q) := by
  have hq := NeZero.pos q
  have hf (j:ℕ) (_: j ∈ range q): j.gcd q ∈ q.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,NeZero.ne _⟩
  rw [allComplete,←sum_fiberwise_of_maps_to hf,sum_div,←nsmul_eq_mul,←sum_const]
  refine (norm_sum_le _ _).trans (sum_le_sum fun g h => ?_)
  obtain ⟨s,hgs⟩ := (Nat.mem_divisors.mp h).1
  have hg': 0 < g := Nat.pos_of_mul_pos_right (hgs ▸ hq)
  have hs: 0 < s := Nat.pos_of_mul_pos_left (hgs ▸ hq)
  have: NeZero s := ⟨hs.ne'⟩
  have: NeZero g := ⟨hg'.ne'⟩
  have hA: Int.gcd a s = 1 := by
    rw [Int.gcd,Int.natAbs_natCast] at ha ⊢
    exact Nat.Coprime.of_dvd_right (show s ∣ q from ⟨g,by rw [mul_comm];exact hgs⟩) ha
  have hKs := hK s (by rw [hgs];exact Nat.le_mul_of_pos_left _ hg')
  have hh: (q:ℝ) = g * (s:ℝ) := by exact_mod_cast hgs
  have hsq: (s:ℝ) ≤ q := by rw [hh];exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hg')
  rw [norm_div,Complex.norm_natCast]
  conv_lhs => arg 1; arg 1; rw [hgs,gcd_block]
  by_cases hG: G ≤ g
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    have hle := norm_mean_le_one ((a:ZMod s) * (g:ZMod s)^8)
    rw [norm_div,Complex.norm_natCast,div_le_one (by positivity)] at hle
    rw [div_le_div_iff₀ (by positivity) hg,one_mul,hh]
    exact (mul_le_mul hle hG hg.le (by positivity)).trans_eq (mul_comm _ _)
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hle := (complete_nonunit hg' _ (unit_int hA)).trans
      (show _ ≤ Real.sqrt q * G^4 * K by gcongr <;> linarith)
    refine (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _)).trans_eq ?_
    calc
      _ = K * G^4 * Real.sqrt q ^2 := by ring
      _ = _ := by rw [Real.sq_sqrt (by positivity)]

end PrimeNinth

namespace PrimeNinth
open Finset MeasureTheory

lemma rational_norm {q: ℕ} (a:ℤ) (j:ℕ): ‖rationalPhase q a j‖ ≤ 1 := by
  simp [rationalPhase]

lemma rational_period {q: ℕ} (a:ℤ) (j:ℕ) :
    rationalPhase q a (q+j) = rationalPhase q a j := by simp [rationalPhase]

lemma rational_sum {q: ℕ} (a:ℤ) :
    ∑ j ∈ range q, rationalPhase q a j = allComplete q a := rfl

theorem norm_all_le {q: ℕ} [NeZero q] (a:ℤ) :
    ‖allComplete q a / (q:ℂ)‖ ≤ 1 := by
  have hq := NeZero.pos q
  rw [norm_div,Complex.norm_natCast,div_le_one (by positivity),← rational_sum]
  exact (norm_sum_le _ _).trans ((sum_le_sum (fun j _ => rational_norm a j)).trans_eq (by simp))

theorem all_residue_bound {q: ℕ} [NeZero q] (a:ℤ) (n:ℕ) :
    ‖∑ j ∈ range n, (rationalPhase q a j - allComplete q a / (q:ℂ))‖ ≤ 2 * (q:ℝ) := by
  have hq := NeZero.pos q
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn: n < q
    · refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _ ∈ range n, (1 + 1:ℝ) := sum_le_sum fun i _ =>
          (norm_sub_le _ _).trans (add_le_add (rational_norm _ _) (norm_all_le (q := q) _))
        _ ≤ _ := by
          rw [sum_const,card_range,nsmul_eq_mul]
          linarith [show (n:ℝ) < q by exact_mod_cast hn]
    · have hz: (∑ j ∈ range q, (rationalPhase q a j - allComplete q a / (q:ℂ))) = 0 := by
        rw [sum_sub_distrib,rational_sum,sum_const,nsmul_eq_mul,card_range,
          mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne q): (q:ℂ) ≠ 0), sub_self]
      conv_lhs => arg 1; arg 1; rw [show n = q + (n-q) by omega]
      rw [sum_range_add,hz,zero_add]
      simp_rw [rational_period]
      exact ih (n-q) (by omega)

theorem all_error {q: ℕ} [NeZero q] (a:ℤ) (β:ℝ) {n m: ℕ} (hmn: m ≤ n) :
    ‖∑ j ∈ Ioc m n, e (β * (j:ℝ)^9) * (rationalPhase q a j - allComplete q a / (q:ℂ))‖ ≤
      (1 + 8 * |β| * (n:ℝ)^9) * (4 * q) := by
  let V (i:ℕ) := 8 * |β| * (i:ℝ)^9
  have h: ∀ i: ℕ, m ≤ i → i < n →
      ‖e (β * ((i+1:ℕ):ℝ)^9) - e (β * (i:ℝ)^9)‖ ≤ V (i+1) - V i := by
    intro i _ _
    refine (e_lip _ _).trans_eq ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr
      (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (Nat.le_succ i)) 9))]
    unfold V
    ring
  refine (partial_weight hmn _ _ V h (4*q) (by positivity) ?_).trans ?_
  · intro t ht _
    rw [← Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sub _ (show m+1 ≤ t+1 by omega)]
    exact (norm_sub_le _ _).trans ((add_le_add (all_residue_bound a _) (all_residue_bound a _)).trans_eq
      (by ring))
  · rw [e_norm]
    exact mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (sub_le_self _ (by unfold V; positivity))) (by positivity)

end PrimeNinth

namespace PrimeNinth
open Finset MeasureTheory

theorem all_interval {q: ℕ} [NeZero q] (a:ℤ) (ha: Int.gcd a q = 1)
    {G K: ℝ} (hg: 0 < G) (hk: 0 < K)
    (hK: ∀ (s:ℕ) [NeZero s], s ≤ q → ((torsion (ZMod s)ˣ).card:ℝ) ≤ K)
    {R β: ℝ} {m n: ℕ} (hr: 1 ≤ R)
    (hl: R ≤ (m:ℝ) + 1) (hu: (n:ℝ) ≤ 4*R) :
    ‖∑ j ∈ Ioc m n, e (β * (j:ℝ)^9) * rationalPhase q a j‖ ≤
      24 * R * q.divisors.card * (1/G + K * G^4 / Real.sqrt (q * (1+|β| *R^9))) +
      500000000 * (q * (1+|β| *R^9)) := by
  have hq := NeZero.pos q
  have hq1: (1:ℝ) ≤ q := by exact_mod_cast hq
  have hr': 0 < R := by linarith
  by_cases hm: m ≤ n
  · let μ := allComplete q a / (q:ℂ)
    let f := fun j: ℕ => e (β * (j:ℝ)^9)
    let b := |β| * R^9
    have hb: 0 ≤ b := by unfold b; positivity
    have ht: (1:ℝ) ≤ 1+b := by linarith
    have h1 := all_error (q := q) a β hm
    have h2 := oscillation (β := β) hr hl hu
    have he: (∑ j ∈ Ioc m n, f j * rationalPhase q a j) =
        (∑ j ∈ Ioc m n, f j * (rationalPhase q a j - μ)) +
        (∑ j ∈ Ioc m n, f j) * μ := by
      simp_rw [mul_sub, sum_sub_distrib, sum_mul]
      abel
    change ‖∑ j ∈ Ioc m n, f j * rationalPhase q a j‖ ≤ _
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    refine (add_le_add h1 (mul_le_mul_of_nonneg_right h2 (norm_nonneg μ))).trans ?_
    have hl1: 24*R/(1+b) * ‖μ‖ ≤
        24 * R * q.divisors.card * (1/G + K * G^4 / Real.sqrt (q * (1+b))) := by
      rw [Real.sqrt_mul (by positivity)]
      refine (mul_le_mul_of_nonneg_left (all_complete_bound a ha hg hk hK)
        (by positivity: 0 ≤ 24*R/(1+b))).trans ?_
      have hh: Real.sqrt (1+b) ≤ 1+b := Real.sqrt_le_self_iff.mpr (Or.inr ht)
      calc
        _ = 24 * R * q.divisors.card * (1/(G*(1+b)) + K * G^4 / (Real.sqrt q * (1+b))) := by
          field_simp
          <;> ring
        _ ≤ _ := by
          have hle: G ≤ G*(1+b) := le_mul_of_one_le_right hg.le ht
          gcongr
    have hl2: 400000000 * b * ‖μ‖ ≤ 400000000 * b * q :=
      mul_le_mul_of_nonneg_left ((norm_all_le (q := q) _).trans hq1) (by positivity)
    have hl3: |β| * (n:ℝ)^9 ≤ 4^9 * b := by
      unfold b
      rw [mul_left_comm,← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu _) (by positivity)
    change (1 + 8 * |β| * (n:ℝ)^9) * (4 * q) +
        (24 * R / (1 + b) + 400000000 * b) * ‖μ‖ ≤
      24 * R * q.divisors.card * (1/G + K * G^4 / Real.sqrt (q * (1+b))) + 500000000 * (q * (1+b))
    simp only [div_eq_mul_inv] at hl1 ⊢
    linarith only [hl1,hl2,mul_le_mul_of_nonneg_right hl3 (Nat.cast_nonneg (α := ℝ) q),
      mul_nonneg hb (Nat.cast_nonneg (α := ℝ) q),hq1]
  · rw [Ioc_eq_empty_of_le (le_of_not_ge hm),sum_empty,norm_zero]
    positivity

end PrimeNinth

namespace PrimeNinth
open Finset Filter

structure Growth (x u:ℝ): Prop where
  large: 10^50 ≤ u
  eq: x = u^10000
  divs: ∀ d: ℕ, (d:ℝ) ≤ x^6 → (d.divisors.card:ℝ) ≤ u
  tor: ∀ (q:ℕ) [NeZero q], (q:ℝ) ≤ x → ((torsion (ZMod q)ˣ).card:ℝ) ≤ u

lemma Growth.one {x u: ℝ} (h: Growth x u): 1 ≤ u := by linarith [h.large]
lemma Growth.pos {x u: ℝ} (h: Growth x u): 0 < u := by linarith [h.one]
lemma Growth.lt {x u: ℝ} (h: Growth x u): 1 < u := by linarith [h.large]

lemma grow (C:ℝ) :
    ∀ᶠ x: ℝ in atTop, ∃ u: ℝ, Growth x u ∧ C ≤ u := by
  have hp: 0 < (1/10000:ℝ) := by norm_num
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_divisors hp,eventually_torsion hp,
    (tendsto_rpow_atTop hp).eventually (eventually_ge_atTop (max (10^50) C))]
    with x hx hd ht hu
  refine ⟨x^(1/10000:ℝ),⟨(le_max_left _ _).trans hu,?_,hd,ht⟩,(le_max_right _ _).trans hu⟩
  rw [←Real.rpow_mul_natCast (by linarith: 0 ≤ x)]
  norm_num

lemma sizes_growth {x M R u: ℝ} (h: Sizes x M R) (g: Growth x u) :
    u^100 ≤ M ∧ u^4999 ≤ R ∧ 4*R ≤ x ∧ M ≤ x ∧ u^4800 = x^(12/25:ℝ) := by
  have hu := g.pos
  have hm: u^100 ≤ M := by
    refine le_trans ?_ h.large
    rw [cutoff,g.eq,←Real.rpow_natCast_mul hu.le]
    norm_num
  have hM: 4 ≤ M := by linarith [g.large,le_self_pow₀ g.one (by decide: (100:ℕ) ≠ 0)]
  have hr: u^4999 ≤ R := by
    apply le_of_pow_le_pow_left₀ (by decide: (2:ℕ) ≠ 0) (by linarith [h.hR])
    have hf: 2 * (u^4999)^2 ≤ x := by
      rw [g.eq]
      calc
        _ ≤ u^2 * (u^4999)^2 := by
          exact mul_le_mul_of_nonneg_right (by nlinarith [g.large]) (sq_nonneg _)
        _ = _ := by ring
    nlinarith [h.eq,h.small,h.hR]
  refine ⟨hm,hr,by nlinarith [h.eq,h.hR],by nlinarith [h.hM,h.hR,h.eq],?_⟩
  rw [g.eq,←Real.rpow_natCast_mul hu.le]
  norm_num

lemma split_all {q: ℕ} [NeZero q] (a:ℤ) (β:ℝ) (n:ℕ) :
    e (β * (n:ℝ)^9) = e ((β-a/(q:ℝ)) * (n:ℝ)^9) * rationalPhase q a n := by
  rw [show e (β * (n:ℝ)^9) = phase β (1*n) by simp [phase,e,mul_assoc],
    split_phase (q := q) a]
  simp [rationalPhase]

lemma sharpen {x M R u β: ℝ} {m n: ℕ} {r: ℚ}
    (h: Sizes x M R) (g: Growth x u)
    (hl: R ≤ (m:ℝ) + 1) (hn: (n:ℝ) ≤ 4*R)
    (hh: height R β r.num r.den ≤ u^4700)
    (hw: R/u^63 < ‖∑ j ∈ Ioc m n, e (β * (j:ℝ)^9)‖) :
    height R β r.num r.den ≤ u^750 := by
  by_contra! hlow
  have hu := g.pos
  have hr: 0 < R := by linarith [h.hR]
  have hq := r.den_pos
  have: NeZero r.den := ⟨hq.ne'⟩
  have ha: Int.gcd r.num r.den = 1 := by rw [Int.gcd,Int.natAbs_natCast];exact r.reduced
  have hqx: (r.den:ℝ) ≤ x := by
    refine (show (r.den:ℝ) ≤ height R β r.num r.den from
      le_add_of_nonneg_right (by positivity)).trans (hh.trans ?_)
    rw [g.eq]
    exact pow_le_pow_right₀ g.one (by decide)
  have hk (s:ℕ) [NeZero s] (hs: s ≤ r.den) := g.tor s ((Nat.cast_le.mpr hs).trans hqx)
  have hd := g.divs r.den (hqx.trans (le_self_pow₀ (by linarith [h.hx]) (by decide: (6:ℕ) ≠ 0)))
  have he: (r.den:ℝ) * (1+|β - r.num/(r.den:ℝ)| * R^9) = height R β r.num r.den := by
    simpa using height_split r.num β R hq (show 1 ≤ (1:ℕ) from le_rfl)
  simp_rw [split_all (q := r.den) r.num β] at hw
  have he' := hw.trans_le (all_interval r.num ha (pow_pos hu 70) hu hk h.hR hl hn)
  rw [he] at he'
  have hpos: 0 < height R β r.num r.den := lt_trans (by positivity) hlow
  have hb: u * (u^70)^4 / Real.sqrt (height R β r.num r.den) ≤ 1/u^70 := by
    rw [div_le_div_iff₀ (by positivity: 0 < Real.sqrt (height R β r.num r.den)) (by positivity),one_mul]
    apply Real.le_sqrt_of_sq_le
    refine le_trans ?_ hlow.le
    rw [show (u * (u^70)^4 * u^70)^2 = u^702 by ring]
    exact pow_le_pow_right₀ g.one (by decide)
  have h1: 24 * R * (r.den.divisors.card:ℝ) *
      (1/u^70 + u * (u^70)^4 / Real.sqrt (height R β r.num r.den)) ≤ R/u^63/2 := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hd (by positivity: 0 ≤ 24*R))
      (add_le_add le_rfl hb) (by positivity) (by positivity)).trans ?_
    field_simp
    linarith [g.large,le_self_pow₀ g.one (by decide: (6:ℕ) ≠ 0)]
  have h2: 500000000 * height R β r.num r.den ≤ R/u^63/2 := by
    rw [le_div_iff₀ (by norm_num: (0:ℝ) < 2),le_div_iff₀ (by positivity)]
    refine le_trans ?_ (sizes_growth h g).2.1
    calc
      _ ≤ 500000000 * u^4700 * 2 * u^63 := by gcongr
      _ ≤ u * u^4700 * u^63 := by
        linarith only [mul_le_mul_of_nonneg_right (show 1000000000 ≤ u by linarith [g.large])
          (show 0 ≤ u^4700 * u^63 by positivity)]
      _ = u^4764 := by ring
      _ ≤ _ := pow_le_pow_right₀ g.one (by decide)
  linarith only [h1,h2,he']

end PrimeNinth

namespace PrimeNinth
open Finset Filter

def Strong (x u:ℝ): Prop :=
  ∀ (β Y:ℝ) (N a:ℕ), 1 ≤ N → (N:ℝ) ≤ x → 0 ≤ Y → Y ≤ N →
    NoSmall (9*β) Y N → Y * ‖shiftSum β N a‖^73 ≤ u^2 * (N:ℝ)^73

lemma strong_scale (hc: Critical) :
    ∀ᶠ x: ℝ in atTop, ∃ u: ℝ, Growth x u ∧ Strong x u := by
  obtain ⟨C,hC,h⟩ := weyl_estimate hc (1/10000) (by norm_num)
  filter_upwards [grow C] with x hx
  obtain ⟨u,g,hcu⟩ := hx
  have hu := g.pos
  refine ⟨u,g,?_⟩
  intro β Y N a hN hNx hy hyn hn
  refine (h β Y N a hN hy hyn hn).trans ?_
  have h1: (N:ℝ)^(1/10000:ℝ) ≤ u := by
    refine (Real.rpow_le_rpow (by positivity) hNx (by norm_num: (0:ℝ) ≤ 1/10000)).trans_eq ?_
    rw [g.eq,←Real.rpow_natCast_mul hu.le]
    norm_num
  rw [Real.rpow_add (by positivity: 0 < (N:ℝ)),Real.rpow_ofNat]
  exact (mul_le_mul hcu (mul_le_mul_of_nonneg_left h1 (by positivity: 0 ≤ (N:ℝ)^73))
    (by positivity) hu.le).trans_eq (by ring)

lemma reduce_height {x β: ℝ} (hx: 0 < x) {q: ℕ} {a: ℤ} (hq: 0 < q)
    {r: ℚ} (h: Rat.divInt a q = r) :
    height x β r.num r.den ≤ height x β a q := by
  obtain ⟨k,hk,_,he,ha⟩ := clear_fraction hq h
  have eq: height x β a q = (k:ℝ) * height x β r.num r.den := by
    unfold height
    rw [he,ha, Nat.cast_mul,Int.cast_mul,Int.cast_natCast,mul_assoc,←mul_sub,abs_mul,Nat.abs_cast]
    ring
  rw [eq]
  exact le_mul_of_one_le_left (by unfold height; positivity) (by exact_mod_cast hk)

lemma preliminary {x M R u β: ℝ} {N m: ℕ} (h: Sizes x M R) (g: Growth x u)
    (hs: Strong x u) (hn: (N:ℝ) ≤ 4*R) (hw: R/u^63 < ‖shiftSum β N m‖) :
    ∃ r: ℚ, height R β r.num r.den ≤ u^4700 := by
  have hr: 0 < R := by linarith [h.hR]
  have hu := g.pos
  have hu1 := g.one
  have hN: 0 < (N:ℝ) := lt_trans (by positivity) (hw.trans_le (shift_norm_le β N m))
  let Y := u^4650 * (N:ℝ)^9 / (4*R)^9
  have hr' := (sizes_growth h g).2.1
  have hyn: Y ≤ N := by
    unfold Y
    rw [div_le_iff₀ (by positivity)]
    have he: u^4650 ≤ 4*R := by
      linarith [pow_le_pow_right₀ hu1 (show 4650 ≤ (4999:ℕ) by decide)]
    calc
      _ = u^4650 * (N:ℝ)^8 * N := by ring
      _ ≤ 4*R * (4*R)^8 * N := by gcongr
      _ = _ := by ring
  have hn': ¬NoSmall (9*β) Y N := by
    intro hy
    have hf := hs β Y N m (by exact_mod_cast hN) (hn.trans (sizes_growth h g).2.2.1)
      (by unfold Y; positivity) hyn hy
    have hlt := (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hw (by positivity)
      (by decide: (73:ℕ) ≠ 0)) (by unfold Y; positivity: 0 < Y)).trans_le hf
    have hlast: u^2 * (N:ℝ)^73 ≤ u^2 * ((N:ℝ)^9 * (4*R)^64) := by
      rw [show (N:ℝ)^73 = (N:ℝ)^9 * (N:ℝ)^64 by ring]
      gcongr
    have hbad := hlt.trans_le hlast
    unfold Y at hbad
    field_simp at hbad
    have hl: (4:ℝ)^73 ≤ u := by linarith [g.large]
    linarith [le_self_pow₀ hu1 (by decide: (49:ℕ) ≠ 0)]
  unfold NoSmall at hn'
  push Not at hn'
  obtain ⟨r,hrat⟩ := hn'
  let q := 9*r.den
  have hq: 0 < q := Nat.mul_pos (by decide) r.den_pos
  refine ⟨Rat.divInt r.num q,(reduce_height hr hq rfl).trans ?_⟩
  let E := |9*β*r.den-r.num|
  have hd: (r.den:ℝ) ≤ u^4650 := by
    have he: Y ≤ u^4650 := by
      unfold Y
      rw [div_le_iff₀ (by positivity)]
      gcongr
    exact le_trans (le_add_of_nonneg_right (by positivity)) (hrat.le.trans he)
  have he: R^9 * E ≤ u^4650 := by
    have hf: (N:ℝ)^9 * E ≤ Y := le_trans (le_add_of_nonneg_left (by positivity)) hrat.le
    unfold Y at hf
    rw [le_div_iff₀ (by positivity),mul_assoc,mul_comm _ ((N:ℝ)^9)] at hf
    have hle := le_of_mul_le_mul_left hf (pow_pos hN 9)
    rw [mul_comm] at hle
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le (by linarith: R ≤ 4*R) 9)
      (abs_nonneg _)).trans hle
  unfold height q
  rw [Nat.cast_mul,Nat.cast_ofNat,show 9*(r.den:ℝ)*β = 9*β*r.den by ring]
  change 9*(r.den:ℝ) + R^9 * E ≤ _
  calc
    _ ≤ 10*u^4650 := by linarith
    _ ≤ u*u^4650 := mul_le_mul_of_nonneg_right (by linarith [g.large]) (by positivity)
    _ = u^4651 := by ring
    _ ≤ _ := pow_le_pow_right₀ hu1 (by decide)

lemma inverse_sum {x M R u β: ℝ} {n m: ℕ} (h: Sizes x M R) (g: Growth x u)
    (hs: Strong x u) (hl: R ≤ (m:ℝ)+1) (hn: (n:ℝ) ≤ 4*R)
    (hw: R/u^63 < ‖∑ j ∈ Ioc m n, e (β * (j:ℝ)^9)‖) :
    ∃ r: ℚ, height R β r.num r.den ≤ u^750 := by
  have he: ∑ j ∈ Ioc m n, e (β * (j:ℝ)^9) = shiftSum β (n-m) m := by
    rw [← Ico_add_one_add_one_eq_Ioc,sum_Ico_eq_sum_range,Nat.add_sub_add_right,
      ← Fin.sum_univ_eq_sum_range,shiftSum]
    refine sum_congr rfl fun i _ => ?_
    push_cast
    ring_nf
  obtain ⟨r,hr⟩ := preliminary h g hs ((Nat.cast_le.mpr (Nat.sub_le n m)).trans hn)
    (show R/u^63 < ‖shiftSum β (n-m) m‖ by rwa [←he])
  exact ⟨r,sharpen h g hl hn hr hw⟩

end PrimeNinth

/- 近距离相关给出共同分母，Vandermonde 行列式控制其大小。远距离相关再控制逼近误差。 -/
namespace PrimeNinth
open Finset

lemma short_card {S: Finset ℕ} {W: ℝ} (hw: 1 ≤ W)
    (hs: ∀ i ∈ S, ∀ j ∈ S, (Nat.dist i j:ℝ) ≤ W): (S.card:ℝ) ≤ 2*W := by
  rcases S.eq_empty_or_nonempty with h | hn
  · simp [h];linarith
  let m := S.min' hn
  have hsub: S ⊆ Icc m (m + ⌊W⌋₊) := by
    intro i hi
    have hmi: m ≤ i := S.min'_le _ hi
    have h' := hs m (S.min'_mem hn) i hi
    rw [Nat.dist_eq_sub_of_le hmi] at h'
    exact mem_Icc.mpr ⟨hmi,by have := Nat.le_floor h'; omega⟩
  have h := card_le_card hsub
  rw [Nat.card_Icc] at h
  have h': S.card ≤ ⌊W⌋₊+1 := by omega
  exact (Nat.cast_le (α := ℝ) |>.mpr h').trans (by
    push_cast;linarith [Nat.floor_le (by linarith: 0 ≤ W)])

def Good (x α R u:ℝ) (t i j:ℕ): Prop :=
  i ≠ j ∧ R/u^63 < ‖waves x α t i j‖

lemma weak_block {x α M R W u: ℝ} {t: ℕ} {S T: Finset ℕ} {a b: ℕ → ℂ}
    (h: Sizes x M R) (g: Growth x u) (hs: Band M S) (ht: t ≤ ⌊2*x⌋₊)
    (hT: T ⊆ Icc 1 ⌊4*R⌋₊) (ha: ∀ i ∈ S, ‖a i‖ ≤ 1) (hb: ∀ n ∈ T, ‖b n‖ ≤ 1)
    (hw: u^67 ≤ W) (hS: (S.card:ℝ) ≤ 2*W)
    (hbad: ∀ i ∈ S, ∀ L: Finset ℕ, L ⊆ S → (∀ j ∈ L, Good x α R u t i j) →
      (L.card:ℝ) ≤ W/u^63) :
    ‖rect x α 1 t S T a b‖^2 * u^63 ≤ 100 * W^2 * R^2 := by
  classical
  have hu := g.pos
  have hr: 0 < R := by linarith [h.hR]
  have hw': 0 < W := lt_of_lt_of_le (by positivity) hw
  have h1: 1 ≤ W/u^63 := (one_le_div (by positivity)).mpr
    ((pow_le_pow_right₀ g.one (by decide: 63 ≤ (67:ℕ))).trans hw)
  have hrow (i) (hi: i ∈ S): ∑ j ∈ S, ‖waves x α t i j‖ ≤ 10 * W * R / u^63 := by
    let P := fun j => R/u^63 < ‖waves x α t i j‖
    let A := S.filter P
    have he := hbad i hi (A.erase i) ((erase_subset _ _).trans (filter_subset _ _))
      (fun j hj => ⟨(mem_erase.mp hj).1.symm,(mem_filter.mp (mem_erase.mp hj).2).2⟩)
    have hc: (A.card:ℝ) ≤ 2*(W/u^63) := by
      have hle: A.card ≤ (A.erase i).card + 1 := by
        by_cases hi: i ∈ A
        · rw [card_erase_of_mem hi];omega
        · rw [erase_eq_of_notMem hi];omega
      have := Nat.cast_le (α := ℝ) |>.mpr hle
      push_cast at this
      linarith
    have hhigh: ∑ j ∈ A, ‖waves x α t i j‖ ≤ 2*(W/u^63)*(4*R) := by
      refine (sum_le_sum (g := fun _ => 4*R) ?_).trans (by
        rw [sum_const,nsmul_eq_mul];exact mul_le_mul_of_nonneg_right hc (by positivity))
      intro j hj
      refine (norm_sum_le _ _).trans ?_
      simp only [e_norm,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc]
      exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (pair_range h hs hi (mem_filter.mp hj).1 ht).2
    have hlow: ∑ j ∈ S.filter (fun j => ¬P j), ‖waves x α t i j‖ ≤ 2*W*(R/u^63) := by
      refine (sum_le_sum (g := fun _ => R/u^63) (fun j hj => le_of_not_gt (mem_filter.mp hj).2)).trans ?_
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_filter_le _ _)).trans hS) (by positivity)
    rw [←sum_filter_add_sum_filter_not S P]
    exact (add_le_add hhigh hlow).trans_eq (by ring)
  have he: energy x α R 1 t S a ≤ 2*W*(10*W*R/u^63) := by
    refine (gram_bound S (Icc 1 ⌊4*R⌋₊) a ha (fun i n => window x α 1 t (i*n))).trans ?_
    refine (sum_le_sum (g := fun _ => 10*W*R/u^63) ?_).trans ?_
    · intro i hi
      refine le_trans (le_of_eq (sum_congr rfl fun j hj => congrArg norm
        (bare_pair (α := α) (band_pos h.hM hs hi) (band_pos h.hM hs hj)
          (pair_range h hs hi hj ht).2))) (hrow i hi)
    · rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hS (by positivity)
  refine (mul_le_mul_of_nonneg_right ((rect_cs h.hR hT hb).trans
    (mul_le_mul_of_nonneg_left he (by positivity))) (by positivity: 0 ≤ u^63)).trans ?_
  field_simp
  <;> norm_num

lemma many_good {x α M R W u: ℝ} {t: ℕ} {S T: Finset ℕ} {a b: ℕ → ℂ}
    (h: Sizes x M R) (g: Growth x u) (hs: Band M S) (ht: t ≤ ⌊2*x⌋₊)
    (hT: T ⊆ Icc 1 ⌊4*R⌋₊) (ha: ∀ i ∈ S, ‖a i‖ ≤ 1) (hb: ∀ n ∈ T, ‖b n‖ ≤ 1)
    (hw: u^67 ≤ W) (hwm: W ≤ M)
    (hbig: 400*x^2 < ‖rect x α 1 t S T a b‖^2 * u^63) :
    ∃ i ∈ S, ∃ L: Finset ℕ, L ⊆ S ∧ W/u^63 < L.card ∧
      ∀ j ∈ L, Good x α R u t i j ∧ (Nat.dist i j:ℝ) ≤ W := by
  by_contra! hbad
  have hu := g.pos
  have hw1 := (one_le_pow₀ g.one).trans hw
  have hp: 0 < W := by linarith
  have hmp: 0 < M := by linarith
  have hr: 0 < R := by linarith [h.hR]
  let F := fun m: ℕ => ⌊(m:ℝ)/W⌋₊
  let B := range (⌊M/W⌋₊+1)
  let S' := fun k => S.filter (fun i => F i = k)
  have hF (i) (hi: i ∈ S): F i ∈ B :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right (hs i hi).2 hp.le)))
  have hB: (B.card:ℝ) ≤ 2*M/W := by
    unfold B
    rw [card_range,Nat.cast_add,Nat.cast_one,mul_div_assoc]
    linarith [Nat.floor_le (div_nonneg (by linarith: 0 ≤ M) hp.le),(one_le_div hp).mpr hwm]
  have hwl (k:ℕ): ‖rect x α 1 t (S' k) T a b‖^2 * u^63 ≤ 100 * W^2 * R^2 := by
    have hs': S' k ⊆ S := filter_subset _ _
    have hi (i) (hi: i ∈ S' k): k * W ≤ (i:ℝ) ∧ (i:ℝ) ≤ (k+1:ℝ)*W := by
      rw [←(mem_filter.mp hi).2]
      exact ⟨(le_div_iff₀ hp).mp (Nat.floor_le (by positivity)),
        ((div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)).le⟩
    have hdist (i) (h1: i ∈ S' k) (j) (h2: j ∈ S' k): (Nat.dist i j:ℝ) ≤ W := by
      rw [dist_real,abs_le]
      constructor <;> linarith [(hi i h1).1,(hi i h1).2,(hi j h2).1,(hi j h2).2]
    refine weak_block h g (fun i h => hs i (hs' h)) ht hT (fun i h => ha i (hs' h)) hb
      hw (short_card hw1 hdist) ?_
    intro i hii L hL hg
    by_contra! hgt
    obtain ⟨j,hj,hj'⟩ := hbad i (hs' hii) L (hL.trans hs') hgt
    exact (not_lt_of_ge (hdist i hii j (hL hj))) (hj' (hg j hj))
  have he: rect x α 1 t S T a b = ∑ k ∈ B, (1:ℂ)*rect x α 1 t (S' k) T a b := by
    simp only [one_mul,rect]
    rw [←sum_fiberwise_of_maps_to hF]
  rw [he] at hbig
  have hcs := cs_sum B (fun _ => (1:ℂ)) (fun k => rect x α 1 t (S' k) T a b) (by simp)
  have hf := hbig.trans_le (mul_le_mul_of_nonneg_right hcs (by positivity))
  rw [mul_assoc,sum_mul] at hf
  have hss := (sum_le_sum (s := B) (fun k _ => hwl k))
  rw [sum_const,nsmul_eq_mul] at hss
  have hh := hf.trans_le (mul_le_mul_of_nonneg_left hss (by positivity))
  have hf': (B.card:ℝ)*((B.card:ℝ)*(100*W^2*R^2)) ≤ 400*x^2 := by
    calc
      _ ≤ (2*M/W)*((2*M/W)*(100*W^2*R^2)) := by gcongr
      _ = _ := by rw [←h.eq];field_simp;ring
  exact (not_lt_of_ge hf') hh

end PrimeNinth

namespace PrimeNinth
open Finset Matrix

set_option maxHeartbeats 1000000 in
lemma vander_bound {d: ℕ} {W: ℝ} (hW: 0 ≤ W)
    (v: Fin 10 → ℕ) (hv: Function.Injective v) (a: ZMod d)
    (ha: ∀ i, (v i:ZMod d)^9 = a) (hd: ∀ i j, (Nat.dist (v i) (v j):ℝ) ≤ W) :
    (d:ℝ) ≤ W^45 := by
  let A := vandermonde (fun i => (v i:ℤ))
  have hz: A.det ≠ 0 := det_vandermonde_ne_zero_iff.mpr
    (fun i j h => hv (by exact_mod_cast h))
  have hdet: (d:ℤ) ∣ A.det := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_det]
    let B := A.map (fun x => (x:ZMod d))
    have he: a • (fun i => B i 0) = (fun i => B i 9) := by
      ext i
      simp [B,A,vandermonde_apply,ha]
    have he' := det_updateCol_smul B 9 a (fun k => B k 0)
    rw [he,updateCol_eq_self,det_updateCol_eq_zero (by decide: (0:Fin 10) ≠ 9),mul_zero] at he'
    exact he'
  have hle: (d:ℝ) ≤ |(A.det:ℝ)| := by
    have h := Int.le_of_dvd (abs_pos.mpr hz) (show (d:ℤ) ∣ |A.det| by rcases abs_choice A.det with he | he <;> rw [he] <;> simp [hdet])
    exact_mod_cast h
  refine hle.trans ?_
  unfold A
  rw [det_vandermonde]
  simp only [Int.cast_prod,Int.cast_sub,Int.cast_natCast,Finset.abs_prod]
  calc
    _ ≤ ∏ i: Fin 10, ∏ _j ∈ Ioi i, W := by
      refine prod_le_prod (fun _ _ => by positivity) (fun i _ =>
        prod_le_prod (fun _ _ => by positivity) (fun j _ => ?_))
      rw [←dist_real]
      exact hd j i
    _ = W^45 := by
      simp only [prod_const,prod_pow_eq_pow_sum]
      congr 1

lemma vander_set {d i: ℕ} {S: Finset ℕ} {W: ℝ} (hw: 0 ≤ W)
    (hs: 10 ≤ S.card) (he: ∀ j ∈ S, (i:ZMod d)^9 = (j:ZMod d)^9)
    (hd: ∀ j ∈ S, (Nat.dist i j:ℝ) ≤ W) :
    (d:ℝ) ≤ (2*W)^45 := by
  obtain ⟨T,ht,heq⟩ := exists_subset_card_eq hs
  let v := T.orderEmbOfFin heq
  have hv (j): v j ∈ S := ht (T.orderEmbOfFin_mem heq _)
  refine vander_bound (by positivity) v v.injective ((i:ZMod d)^9)
    (fun j => (he _ (hv j)).symm) ?_
  intro j k
  have h1 := hd _ (hv j)
  have h2 := hd _ (hv k)
  rw [dist_real,abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]

end PrimeNinth

namespace PrimeNinth
open Finset

def gap (i j:ℕ) := Nat.dist (i^9) (j^9)

lemma gap_cast (i j:ℕ): (gap i j:ℝ) = |(i:ℝ)^9-(j:ℝ)^9| := by
  rw [gap,dist_real];push_cast;rfl

lemma gap_pos {i j: ℕ} (h: i ≠ j): 0 < gap i j := by
  apply Nat.pos_of_ne_zero
  intro he
  exact h (Nat.pow_left_injective (by decide: 9 ≠ 0) (Nat.eq_of_dist_eq_zero he))

lemma gap_mod {i j d: ℕ} (hd: d ∣ gap i j): (i:ZMod d)^9 = (j:ZMod d)^9 := by
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  unfold gap at hz
  rcases le_total (i^9) (j^9) with h | h
  · rw [Nat.dist_eq_sub_of_le h,Nat.cast_sub h,sub_eq_zero,Nat.cast_pow,Nat.cast_pow] at hz
    exact hz.symm
  · rw [Nat.dist_eq_sub_of_le_right h,Nat.cast_sub h,sub_eq_zero,Nat.cast_pow,Nat.cast_pow] at hz
    exact hz

lemma gap_ub {M: ℝ} {i j: ℕ} (hi: (i:ℝ) ≤ M) (hj: (j:ℝ) ≤ M) :
    (gap i j:ℝ) ≤ M^9 ∧ (gap i j:ℝ) ≤ (Nat.dist i j:ℝ) * 9 * M^8 := by
  constructor
  · exact dist_bound (by rw [Nat.cast_pow];gcongr) (by rw [Nat.cast_pow];gcongr)
  · rw [gap_cast,dist_real]
    have hh := abs_pow_sub_pow_le (i:ℝ) (j:ℝ) 9
    simp only [Nat.abs_cast, Nat.cast_ofNat] at hh
    refine hh.trans ?_
    norm_num
    gcongr
    exact max_le hi hj

noncomputable def err (α:ℝ) (r:ℚ) := |α * r.den - r.num|

structure Witness (α R u:ℝ) (J:ℕ) (r:ℚ): Prop where
  bound: (r.den:ℝ) ≤ u^750 * J
  factor: (r.den:ℝ) ≤ u^750 * (r.den.gcd J)
  error: R^9 * err α r ≤ u^750
  sharp: R^9 * err α r * J ≤ u^750 * r.den

lemma make_witness {α R u: ℝ} {J: ℕ} (hr: 0 < R) (hu: 0 < u) (hj: 0 < J)
    {q: ℕ} (hq: 0 < q) {a: ℤ}
    (ha: (q:ℝ) + R^9 * |α * (J:ℝ) * q - a| ≤ u^750) :
    ∃ r: ℚ, Witness α R u J r := by
  let r := Rat.divInt a (q*J)
  obtain ⟨k,hk,_,he,he'⟩ := clear_fraction (r := r) (Nat.mul_pos hq hj) rfl
  have hqp: (q:ℝ) ≤ u^750 := le_trans (le_add_of_nonneg_right (by positivity)) ha
  have heq: (q:ℝ)*J = k*(r.den:ℝ) := by exact_mod_cast he
  have hee: |α * (J:ℝ) * q - a| = k*err α r := by
    rw [he',Int.cast_mul,Int.cast_natCast,show α * (J:ℝ) * q = (k:ℝ)*(α * r.den) by
      rw [mul_assoc,mul_comm (J:ℝ),heq];ring,←mul_sub,abs_mul,Nat.abs_cast,err]
  rw [hee] at ha
  have hE: R^9*err α r*k ≤ u^750 := by linarith [Nat.cast_nonneg (α := ℝ) q]
  have hd: r.den ∣ q * J := ⟨k,by rw [mul_comm r.den];exact he⟩
  have hd': r.den ∣ q * r.den.gcd J := by
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (dvd_mul_left _ _) hd
  have hpos := r.den_pos
  have hf: 0 < r.den.gcd J := Nat.gcd_pos_of_pos_right _ hj
  have hk': (1:ℝ) ≤ k := by exact_mod_cast hk
  have her: 0 ≤ err α r := abs_nonneg _
  refine ⟨r,?_,?_,?_,?_⟩
  · exact (show (r.den:ℝ) ≤ q * (J:ℝ) by exact_mod_cast Nat.le_of_dvd (Nat.mul_pos hq hj) hd).trans
      (mul_le_mul_of_nonneg_right hqp (by positivity))
  · exact (show (r.den:ℝ) ≤ q * (r.den.gcd J:ℝ) by exact_mod_cast Nat.le_of_dvd (Nat.mul_pos hq hf) hd').trans
      (mul_le_mul_of_nonneg_right hqp (by positivity))
  · exact (le_mul_of_one_le_right (by positivity) hk').trans hE
  · have h₁: (J:ℝ) ≤ k * (r.den:ℝ) := heq ▸
      (le_mul_of_one_le_left (Nat.cast_nonneg J) (show (1:ℝ) ≤ q by exact_mod_cast hq))
    exact (mul_le_mul_of_nonneg_left h₁ (by positivity: 0 ≤ R^9 * err α r)).trans
      (by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right hE (by positivity))

lemma from_freq {α R u: ℝ} {i j: ℕ} (hr: 0 < R) (hu: 0 < u) (hij: i ≠ j)
    {r: ℚ} (hh: height R (freq α i j) r.num r.den ≤ u^750) :
    ∃ s: ℚ, Witness α R u (gap i j) s := by
  unfold height freq at hh
  rw [mul_comm (r.den:ℝ)] at hh
  rcases le_total ((j:ℝ)^9) ((i:ℝ)^9) with h|h
  · refine make_witness (a := r.num) hr hu (gap_pos hij) r.den_pos ?_
    rwa [gap_cast,abs_of_nonneg (sub_nonneg.mpr h)]
  · refine make_witness (a := -r.num) hr hu (gap_pos hij) r.den_pos ?_
    rw [gap_cast,abs_of_nonpos (sub_nonpos.mpr h),mul_neg,neg_mul,Int.cast_neg,
      neg_sub_neg,abs_sub_comm]
    exact hh

end PrimeNinth

namespace PrimeNinth
open Finset

lemma agree {α R: ℝ} {r s: ℚ} (hr: 0 < R)
    (h1: (s.den:ℝ)*(R^9 * err α r) < R^9 / 2)
    (h2: (r.den:ℝ)*(R^9 * err α s) < R^9 / 2): r = s := by
  have he: (s.den:ℝ) * err α r + (r.den:ℝ) * err α s < 1 := by
    apply lt_of_mul_lt_mul_left _ (pow_nonneg hr.le 9)
    linarith only [h1,h2]
  simpa only [Rat.num_divInt_den] using eq_fraction r.den_pos s.den_pos he

lemma near_small {x α M R u: ℝ} {S: Finset ℕ} {i j: ℕ} {r: ℚ}
    (h: Sizes x M R) (g: Growth x u) (hs: Band M S) (hi: i ∈ S)
    (hj: j ∈ S) (hd: (Nat.dist i j:ℝ) ≤ u^67) (hw: Witness α R u (gap i j) r) :
    (r.den:ℝ) ≤ u^818 * R^8 := by
  have hu := g.pos
  have hm: 0 < M := by linarith [h.hM]
  have hr: 0 < R := by linarith [h.hR]
  refine hw.bound.trans (mul_le_mul_of_nonneg_left
    (gap_ub (hs i hi).2 (hs j hj).2).2 (by positivity) |>.trans ?_)
  calc
    _ ≤ u^750 * (u^67 * 9 * (2*R)^8) := by have := h.small;gcongr
    _ = 2304 * (u^817 * R^8) := by ring
    _ ≤ u * (u^817 * R^8) := by gcongr;linarith [g.large]
    _ = _ := by ring

lemma near_cross {x M R u A B: ℝ} (h: Sizes x M R) (g: Growth x u)
    (ha: 0 ≤ A) (hb: 0 ≤ B) (ha': A ≤ u^818 * R^8) (hb': B ≤ u^750) :
    A * B < R^9/2 := by
  have hu := g.pos
  have hr: 0 < R := by linarith [h.hR]
  have he: 2 * u^1568 < R := by
    calc
      _ < u * u^1568 := by gcongr;linarith [g.large]
      _ = u^1569 := by ring
      _ ≤ u^4999 := pow_le_pow_right₀ g.one (by decide)
      _ ≤ _ := (sizes_growth h g).2.1
  refine (mul_le_mul ha' hb' hb (by positivity)).trans_lt ?_
  linarith only [mul_lt_mul_of_pos_right he (pow_pos hr 8)]

lemma common_near {x α M R u: ℝ} {S L: Finset ℕ} {i: ℕ}
    (h: Sizes x M R) (g: Growth x u) (hs: Band M S) (hi: i ∈ S)
    (hL: L ⊆ S) (hc: u^4 < (L.card:ℝ))
    (hd: ∀ j ∈ L, (Nat.dist i j:ℝ) ≤ u^67)
    (hw: ∀ j ∈ L, ∃ r, Witness α R u (gap i j) r) :
    ∃ r: ℚ, (r.den:ℝ) ≤ u^3810 ∧ ∀ j ∈ L, Witness α R u (gap i j) r := by
  have hu := g.pos
  have hr: 0 < R := by linarith [h.hR]
  have hne: L.Nonempty := card_pos.mp (by exact_mod_cast (show 0 < (L.card:ℝ) by
    exact lt_trans (by positivity) hc))
  obtain ⟨j,hj⟩ := hne
  obtain ⟨r,hrj⟩ := hw j hj
  have hsml := near_small h g hs hi (hL hj) (hd j hj) hrj
  have he (k) (hk: k ∈ L): Witness α R u (gap i k) r := by
    obtain ⟨s,hsk⟩ := hw k hk
    have hsml' := near_small h g hs hi (hL hk) (hd k hk) hsk
    have heq: r = s := agree hr
      (near_cross h g (by positivity) (by unfold err;positivity) hsml' hrj.error)
      (near_cross h g (by positivity) (by unfold err;positivity) hsml hsk.error)
    rwa [heq]
  refine ⟨r,?_,he⟩
  have hmx: M^2 ≤ u^10002 := by
    have h2: M^2 ≤ 2*x := by nlinarith [h.small,h.eq,h.hM]
    rw [g.eq] at h2
    refine h2.trans ?_
    rw [show u^10002 = u^2*u^10000 by ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith [g.large]) (by positivity)
  have hdv: (r.den:ℝ) ≤ x^6 := by
    have hm: M ≤ u^5001 := by
      apply le_of_pow_le_pow_left₀ (by decide: (2:ℕ) ≠ 0) (by positivity)
      exact hmx.trans_eq (by ring)
    refine hrj.bound.trans ?_
    calc
      _ ≤ u^750 * (u^5001)^9 := mul_le_mul_of_nonneg_left
        ((gap_ub (hs i hi).2 (hs j (hL hj)).2).1.trans
        (pow_le_pow_left₀ (by linarith [h.hM]) hm 9)) (by positivity)
      _ = u^45759 := by ring
      _ ≤ u^60000 := pow_le_pow_right₀ g.one (by decide)
      _ = x^6 := by rw [g.eq];ring
  let f (k:ℕ) := r.den.gcd (gap i k)
  have hf (k) (_: k ∈ L): f k ∈ r.den.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,r.den_ne_zero⟩
  have hc': r.den.divisors.card * 9 < L.card := by
    have hx := g.divs _ hdv
    have hl: u * 9 < u^4 := by
      have h1: 9 < u^3 := by linarith [g.large,le_self_pow₀ g.one (show (3:ℕ) ≠ 0 by decide)]
      exact (mul_lt_mul_of_pos_left h1 hu).trans_eq (by ring)
    exact_mod_cast (show (r.den.divisors.card:ℝ) * 9 < L.card by linarith)
  obtain ⟨d,_,ht⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hf hc'
  let T := L.filter fun k => f k = d
  have hT: T ⊆ L := filter_subset _ _
  have hdd: (d:ℝ) ≤ (2*u^67)^45 :=
    vander_set (by positivity) ht (fun k hk => gap_mod (by
      rw [←(mem_filter.mp hk).2];exact Nat.gcd_dvd_right _ _)) (fun k hk => hd k (hT hk))
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < T.card by exact lt_trans (by decide) ht)
  have hk': (r.den:ℝ) ≤ u^750 * (d:ℝ) := by
    rw [←(mem_filter.mp hk).2];exact (he k (hT hk)).factor
  calc
    _ ≤ u^750 * (u*u^67)^45 := by
      refine hk'.trans (mul_le_mul_of_nonneg_left (hdd.trans ?_) (by positivity))
      gcongr
      linarith [g.large]
    _ = _ := by ring

end PrimeNinth

namespace PrimeNinth
open Finset

lemma far_match {x α M R u: ℝ} {S: Finset ℕ} {i j k l: ℕ} {r s: ℚ}
    (h: Sizes x M R) (g: Growth x u) (hs: Band M S) (hi: i ∈ S)
    (hj: j ∈ S) (hk: k ∈ S) (hl: l ∈ S) (hne: i ≠ j)
    (hw: Witness α R u (gap i j) r) (hw': Witness α R u (gap k l) s)
    (hd: (r.den:ℝ) ≤ u^3810): r = s := by
  have hu := g.pos
  have hr: 0 < R := by linarith [h.hR]
  have hm: 0 < M := by linarith [h.hM]
  have hr' := (sizes_growth h g).2.1
  have h1: M^8 ≤ 256 * (gap i j:ℝ) := by
    rw [gap_cast]
    have hp: (1:ℝ) ≤ Nat.dist i j := by
      exact_mod_cast (show 1 ≤ Nat.dist i j from Nat.pos_of_ne_zero fun e =>
        hne (Nat.eq_of_dist_eq_zero e))
    exact (le_mul_of_one_le_left (by positivity) hp).trans
      (ninth_gap h.hM (hs i hi).1 (hs j hj).1)
  have h2: (s.den:ℝ) ≤ u^750 * M^9 := hw'.bound.trans
    (mul_le_mul_of_nonneg_left (gap_ub (hs k hk).2 (hs l hl).2).1 (by positivity))
  have hp: 0 ≤ err α r := abs_nonneg _
  have hp': 0 ≤ err α s := abs_nonneg _
  apply agree hr
  · calc
      _ ≤ u^750 * M^9 * (R^9 * err α r) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = u^750 * M * (R^9 * err α r * M^8) := by ring
      _ ≤ u^750 * M * (256 * (u^750 * u^3810)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ R^9 * err α r by positivity),
          hw.sharp,mul_le_mul_of_nonneg_left hd (show 0 ≤ u^750 by positivity)]
      _ ≤ u^750 * (2*R) * (256 * (u^750 * u^3810)) := by have := h.small;gcongr
      _ < R^9/2 := by
        have hh: 1024 * u^5310 < R^8 := by
          calc
            _ < u * u^5310 := by gcongr;linarith [g.large]
            _ = u^5311 := by ring
            _ ≤ u^39992 := pow_le_pow_right₀ g.one (by decide)
            _ = (u^4999)^8 := by ring
            _ ≤ R^8 := by gcongr
        linarith only [mul_lt_mul_of_pos_left hh hr]
  · have hh: 2*u^4560 < R := by
      calc
        _ < u*u^4560 := by gcongr;linarith [g.large]
        _ = u^4561 := by ring
        _ ≤ u^4999 := pow_le_pow_right₀ g.one (by decide)
        _ ≤ R := hr'
    have hle := mul_le_mul hd hw'.error (by positivity) (by positivity)
    linarith only [hle,hh,le_self_pow₀ h.hR (by decide: (9:ℕ) ≠ 0)]

lemma far_height {x α M R u: ℝ} {S: Finset ℕ} {k l: ℕ} {r: ℚ}
    (h: Sizes x M R) (g: Growth x u) (hs: Band M S) (hk: k ∈ S) (hl: l ∈ S)
    (hw: Witness α R u (gap k l) r) (hd: (r.den:ℝ) ≤ u^3810)
    (hfar: M/u^65 ≤ (Nat.dist k l:ℝ)): Approximation x α r.num r.den := by
  have hu := g.pos
  have hr: 0 < R := by linarith [h.hR]
  have hm: 0 < M := by linarith [h.hM]
  have he: M^9 ≤ u^65 * (256 * (gap k l:ℝ)) := by
    rw [gap_cast]
    have he := (div_le_iff₀ (by positivity)).mp hfar
    linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ M^8 by positivity),
      mul_le_mul_of_nonneg_left (ninth_gap h.hM (hs k hk).1 (hs l hl).1)
        (show 0 ≤ u^65 by positivity)]
  have hp: 0 ≤ err α r := abs_nonneg _
  have herr: x^9 * err α r ≤ 256*u^4625 := by
    rw [←h.eq,mul_pow]
    linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ R^9 * err α r by positivity),
      mul_le_mul_of_nonneg_left (hw.sharp.trans (mul_le_mul_of_nonneg_left hd (by positivity)))
        (show 0 ≤ u^65 by positivity)]
  refine ⟨r.den_pos,by rw [Int.gcd,Int.natAbs_natCast];exact r.reduced,?_⟩
  rw [height,mul_comm (r.den:ℝ),← (sizes_growth h g).2.2.2.2]
  calc
    _ ≤ u^4625 + 256*u^4625 := add_le_add (hd.trans (pow_le_pow_right₀ g.one (by decide))) herr
    _ ≤ u*u^4625 := by
      linarith only [mul_le_mul_of_nonneg_right (show 257 ≤ u by linarith [g.large])
        (show 0 ≤ u^4625 by positivity)]
    _ = u^4626 := by ring
    _ ≤ _ := pow_le_pow_right₀ g.one (by decide)

lemma far_pair {M u: ℝ} {L: Finset ℕ} {k: ℕ}
    (hu: 10^50 ≤ u) (hm: u^100 ≤ M) (hc: M/u^63 < (L.card:ℝ)) :
    ∃ l ∈ L, M/u^65 ≤ (Nat.dist k l:ℝ) := by
  have hp: 0 < u := by linarith
  have hm': 1 ≤ M/u^65 := (one_le_div (by positivity)).mpr
    ((pow_le_pow_right₀ (by linarith: 1 ≤ u) (show 65 ≤ (100:ℕ) by decide)).trans hm)
  by_contra! h
  have hle: (L.card:ℝ) ≤ 2 * (2 * (M/u^65)) := by
    apply short_card (by linarith)
    intro i hi j hj
    have h1 := h i hi
    have h2 := h j hj
    rw [dist_real,abs_lt] at h1 h2
    rw [dist_real,abs_le]
    constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]
  have hlt := hc.trans_le hle
  have hM: 0 < M := lt_of_lt_of_le (by positivity) hm
  field_simp at hlt
  nlinarith

end PrimeNinth

namespace PrimeNinth
open Finset Filter

lemma large_square {x u A: ℝ} (g: Growth x u) (ha: x^(1-σ₉/3) < A) :
    400*x^2 < A^2 * u^63 := by
  have hu := g.pos
  have hx: 0 < x := by rw [g.eq];positivity
  have hl: 400 < u^(1/2:ℝ) := by
    rw [←Real.sqrt_eq_rpow]
    exact Real.lt_sqrt_of_sq_lt (by linarith [g.large])
  calc
    _ < u^(1/2:ℝ) * x^2 := mul_lt_mul_of_pos_right hl (by positivity)
    _ ≤ (x^(1-σ₉/3))^2 * u^63 := by
      rw [g.eq,←Real.rpow_natCast_mul hu.le,←Real.rpow_mul_natCast hu.le,
        show (u^10000)^2 = u^(20000:ℝ) by rw [Real.rpow_ofNat];ring,
        show u^63 = u^(63:ℝ) by rw [Real.rpow_ofNat],←Real.rpow_add hu,←Real.rpow_add hu]
      exact Real.rpow_le_rpow_of_exponent_le g.one (by unfold σ₉;norm_num)
    _ ≤ _ := by gcongr

theorem minor_rects (hc: Critical): MinorRects := by
  filter_upwards [strong_scale hc] with x hscale
  obtain ⟨u,g,hstrong⟩ := hscale
  intro α t ht hm M R h S T hs hT a b ha hb
  by_contra! hbig
  have hsq := large_square g hbig
  have hu := g.pos
  have hr: 0 < R := by linarith [h.hR]
  have hw: u^67 ≤ M := (pow_le_pow_right₀ g.one (by decide: 67 ≤ (100:ℕ))).trans
    (sizes_growth h g).1
  have obtain_witness (i j:ℕ) (hi: i ∈ S) (hj: j ∈ S) (hg: Good x α R u t i j) :
      ∃ r, Witness α R u (gap i j) r := by
    obtain ⟨hl,hn⟩ := pair_range h hs hi hj ht
    obtain ⟨r,hr'⟩ := inverse_sum h g hstrong hl hn (β := freq α i j) hg.2
    exact from_freq hr hu hg.1 hr'
  obtain ⟨i,hi,L,hL,hcL,hl⟩ := many_good h g hs ht hT ha hb le_rfl hw hsq
  have hcL': u^4 < (L.card:ℝ) := by
    refine lt_of_eq_of_lt ?_ hcL
    rw [eq_div_iff (by positivity)]
    ring
  obtain ⟨r,hdr,hr'⟩ := common_near h g hs hi hL hcL' (fun j hj => (hl j hj).2)
    (fun j hj => obtain_witness i j hi (hL hj) (hl j hj).1)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < L.card by
    exact_mod_cast (lt_of_lt_of_le (by positivity: 0 < u^4) hcL'.le))
  obtain ⟨k,hk,F,hF,hcF,hf⟩ := many_good h g hs ht hT ha hb hw le_rfl hsq
  obtain ⟨l,hl',hfar⟩ := far_pair (k := k) g.large (sizes_growth h g).1 hcF
  obtain ⟨s,hs'⟩ := obtain_witness k l hk (hF hl') (hf l hl').1
  have heq := far_match h g hs hi (hL hj) hk (hF hl') (hl j hj).1.1 (hr' j hj) hs' hdr
  rw [←heq] at hs'
  exact hm _ _ (far_height h g hs hk (hF hl') hs' hdr hfar)

end PrimeNinth

namespace PrimeNinth
open Filter

theorem all_rects (hc: Critical): BothRects := by
  intro η hη
  filter_upwards [eventually_ge_atTop (2:ℝ),major_rects η hη,minor_rects hc] with x hx ha hn
  intro α q t D ht hD hDx harc
  rcases harc with ⟨rfl,hm⟩ | ⟨a,hq,hq'⟩
  · intro M R h S T hs hT c b hc' hb
    have hp: 0 < x := by linarith
    refine (hn α t ht hm M R h S T hs hT c b hc' hb).trans ?_
    calc
      _ ≤ x^(1-σ₉/3+η) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = x^(1+η) / Real.sqrt (x^(2*σ₉/3)) := (normalize hx).symm
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) (Real.sqrt_le_sqrt hDx)
  · exact ha α q t D ht hD hDx a hq hq'

end PrimeNinth

namespace PrimeNinth

theorem critical_eight: Critical := by
  intro η hη
  obtain ⟨C,hC,h⟩ := MeasureTheory.vinogradovCount_critical_bound (k := 8) (by decide) hη
  refine ⟨C,hC,fun N hN => ?_⟩
  have heq: momentCount 36 N = MeasureTheory.vinogradovCount 36 8 N := by
    unfold momentCount MeasureTheory.vinogradovCount
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro p _
    exact funext_iff
  rw [heq]
  have hn := h N hN
  rw [show MeasureTheory.vinogradovCritical 8 = 36 by rfl, Nat.cast_ofNat] at hn
  exact hn

end PrimeNinth

open PrimeNinth

theorem OMA.solution : type_of% @OMA.S_mo_209416.main :=
  of_mangoldt (finish_rects critical_eight (all_rects critical_eight) majorI)
