import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R4_H2_R1
import Mathlib.Analysis.PSeries
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Int.Basic

open scoped Polynomial NumberField

namespace BSDSub2

/- ### Section 1: Analytic summability of `d(n) * √n / n^σ` for `σ > 3 / 2` -/

private lemma card_divisorsAntidiagonal_eq (n : ℕ) :
    n.divisorsAntidiagonal.card = n.divisors.card := by
  refine Finset.card_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun d hd ↦ ?_)
  · obtain ⟨hmul, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    exact Nat.mem_divisors.mpr ⟨⟨p.2, hmul.symm⟩, hn⟩
  · obtain ⟨h1, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hp₁
    obtain ⟨h2, _⟩ := Nat.mem_divisorsAntidiagonal.mp hp₂
    have hp1 : p₁.1 ≠ 0 := fun h0 ↦ hn (by simp [h0] at h1; omega)
    exact Prod.ext h (mul_left_cancel₀ hp1 (h1.trans (h ▸ h2).symm))
  · obtain ⟨⟨k, hk⟩, hn⟩ := Nat.mem_divisors.mp hd
    exact ⟨(d, k), Nat.mem_divisorsAntidiagonal.mpr ⟨hk.symm, hn⟩, rfl⟩

private lemma summable_divisors_mul_sqrt_div_rpow {σ : ℝ} (hσ : 3 / 2 < σ) :
    Summable (fun n : ℕ ↦ ((Nat.divisors n).card : ℝ) * Real.sqrt (n : ℝ) / (n : ℝ) ^ σ) := by
  let a : ℕ → ℝ := fun k ↦ 1 / (k : ℝ) ^ (σ - 1 / 2)
  have ha_sum : Summable a := by
    simpa [a] using Real.summable_one_div_nat_rpow.mpr (show 1 < σ - 1 / 2 by linarith)
  have ha_nonneg : ∀ k : ℕ, 0 ≤ a k := fun k ↦ by positivity
  have hnonneg : ∀ n : ℕ, 0 ≤ ((Nat.divisors n).card : ℝ) * Real.sqrt (n : ℝ) / (n : ℝ) ^ σ :=
    fun n ↦ by positivity
  refine summable_of_sum_le hnonneg (c := (∑' k, a k) * (∑' k, a k)) (fun s ↦ ?_)
  let N : ℕ := s.sup id
  have hterm : ∀ n : ℕ,
      ((Nat.divisors n).card : ℝ) * Real.sqrt (n : ℝ) / (n : ℝ) ^ σ =
        ∑ p ∈ n.divisorsAntidiagonal, a p.1 * a p.2 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hterm_eq : ∀ p ∈ n.divisorsAntidiagonal,
          a p.1 * a p.2 = Real.sqrt (n : ℝ) / (n : ℝ) ^ σ := by
        intro p hp
        have hmul : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
        have hp1 : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg _
        have hp2 : (0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_nonneg _
        have hmulR : (p.1 : ℝ) * (p.2 : ℝ) = (n : ℝ) := by exact_mod_cast hmul
        simp only [a, one_div, ← mul_inv, ← Real.mul_rpow hp1 hp2, hmulR]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hn_pos, ← Real.rpow_neg hn_pos.le]
        congr 1
        ring
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul,
        card_divisorsAntidiagonal_eq]
      ring
  calc ∑ n ∈ s, ((Nat.divisors n).card : ℝ) * Real.sqrt (n : ℝ) / (n : ℝ) ^ σ
      = ∑ n ∈ s, ∑ p ∈ n.divisorsAntidiagonal, a p.1 * a p.2 :=
        Finset.sum_congr rfl fun n _ ↦ hterm n
    _ = ∑ p ∈ s.biUnion Nat.divisorsAntidiagonal, a p.1 * a p.2 := by
        rw [Finset.sum_biUnion]
        intro x _ y _ hxy
        change Disjoint x.divisorsAntidiagonal y.divisorsAntidiagonal
        rw [Finset.disjoint_left]
        intro p hpx hpy
        exact hxy ((Nat.mem_divisorsAntidiagonal.mp hpx).1.symm.trans
          (Nat.mem_divisorsAntidiagonal.mp hpy).1)
    _ ≤ ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), a p.1 * a p.2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ ↦ mul_nonneg (ha_nonneg _) (ha_nonneg _))
        intro p hp
        rcases Finset.mem_biUnion.mp hp with ⟨n, hns, hpn⟩
        have hmul := (Nat.mem_divisorsAntidiagonal.mp hpn).1
        have hn0 := (Nat.mem_divisorsAntidiagonal.mp hpn).2
        have hnN : n ≤ N := Finset.le_sup (f := id) hns
        have hp1_pos : 0 < p.1 := Nat.pos_of_ne_zero fun h ↦ hn0 (by simp [h] at hmul; omega)
        have hp2_pos : 0 < p.2 := Nat.pos_of_ne_zero fun h ↦ hn0 (by simp [h] at hmul; omega)
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨Nat.lt_succ_of_le ((Nat.le_mul_of_pos_right p.1 hp2_pos).trans (hmul ▸ hnN)),
               Nat.lt_succ_of_le ((Nat.le_mul_of_pos_left p.2 hp1_pos).trans (hmul ▸ hnN))⟩
    _ = (∑ i ∈ Finset.range (N + 1), a i) * (∑ j ∈ Finset.range (N + 1), a j) := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simpa using (Finset.mul_sum (Finset.range (N + 1)) a (a i)).symm
    _ ≤ (∑' k, a k) * (∑' k, a k) :=
        mul_le_mul (ha_sum.sum_le_tsum _ fun _ _ ↦ ha_nonneg _)
          (ha_sum.sum_le_tsum _ fun _ _ ↦ ha_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ ha_nonneg _)
          (tsum_nonneg ha_nonneg)

/- ### Section 2: Power series coefficient bounds for local Euler factors -/

private lemma coeff_invOfUnit_one (k : ℕ) :
    |((PowerSeries.coeff k (PowerSeries.invOfUnit (1 : PowerSeries ℤ) 1) : ℤ) : ℝ)| ≤ 1 := by
  have h1 : PowerSeries.invOfUnit (1 : PowerSeries ℤ) 1 = 1 := by
    have hmul := PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 (by simp)
    simpa using hmul
  rw [h1]
  cases k with
  | zero => simp
  | succ k => simp

private lemma coeff_invOfUnit_sub_X (k : ℕ) :
    |((PowerSeries.coeff k (PowerSeries.invOfUnit ((1 - Polynomial.X : ℤ[X]) : PowerSeries ℤ) 1) : ℤ) : ℝ)| ≤ 1 := by
  set f : PowerSeries ℤ := PowerSeries.invOfUnit ((1 - Polynomial.X : ℤ[X]) : PowerSeries ℤ) 1
  have hmul : ((1 - Polynomial.X : ℤ[X]) : PowerSeries ℤ) * f = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  have hcoeff : ∀ n, PowerSeries.coeff n f = 1 := by
    intro n
    induction n with
    | zero =>
      have h0 := congr_arg (PowerSeries.coeff 0) hmul
      simpa [PowerSeries.coeff_mul] using h0
    | succ n ih =>
      have hn := congr_arg (PowerSeries.coeff (n + 1)) hmul
      have hlhs : PowerSeries.coeff (n + 1) (((1 - Polynomial.X : ℤ[X]) : PowerSeries ℤ) * f) =
          PowerSeries.coeff (n + 1) f - PowerSeries.coeff n f := by
        rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X, sub_mul, one_mul,
          map_sub, PowerSeries.coeff_succ_X_mul]
      rw [hlhs, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n)] at hn
      linarith
  rw [hcoeff k]
  simp

private lemma coeff_invOfUnit_add_X (k : ℕ) :
    |((PowerSeries.coeff k (PowerSeries.invOfUnit ((1 + Polynomial.X : ℤ[X]) : PowerSeries ℤ) 1) : ℤ) : ℝ)| ≤ 1 := by
  set f : PowerSeries ℤ := PowerSeries.invOfUnit ((1 + Polynomial.X : ℤ[X]) : PowerSeries ℤ) 1
  have hmul : ((1 + Polynomial.X : ℤ[X]) : PowerSeries ℤ) * f = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  have hcoeff : ∀ n, PowerSeries.coeff n f = (-1 : ℤ) ^ n := by
    intro n
    induction n with
    | zero =>
      have h0 := congr_arg (PowerSeries.coeff 0) hmul
      simpa [PowerSeries.coeff_mul] using h0
    | succ n ih =>
      have hn := congr_arg (PowerSeries.coeff (n + 1)) hmul
      have hlhs : PowerSeries.coeff (n + 1) (((1 + Polynomial.X : ℤ[X]) : PowerSeries ℤ) * f) =
          PowerSeries.coeff (n + 1) f + PowerSeries.coeff n f := by
        rw [Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X, add_mul, one_mul,
          map_add, PowerSeries.coeff_succ_X_mul]
      rw [hlhs, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n)] at hn
      rw [pow_succ']
      linarith
  rw [hcoeff k]
  simp

private lemma coeff_invOfUnit_quad_bound {a q : ℤ} (_hq : 0 ≤ q) (hhasse : a ^ 2 ≤ 4 * q) (k : ℕ) :
    |((PowerSeries.coeff k
        (PowerSeries.invOfUnit ((1 - Polynomial.C a * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2 : ℤ[X]) : PowerSeries ℤ) 1) : ℤ) : ℝ)| ≤
      ((k : ℝ) + 1) * Real.sqrt (q : ℝ) ^ k := by
  set P : PowerSeries ℤ :=
    ((1 - Polynomial.C a * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2 : ℤ[X]) : PowerSeries ℤ)
  set f : PowerSeries ℤ := PowerSeries.invOfUnit P 1
  have hP0 : PowerSeries.constantCoeff P = 1 := by
    simp [P]
  have hmul : P * f = 1 := PowerSeries.mul_invOfUnit P 1 (by simpa using hP0)
  have hc0 : PowerSeries.coeff 0 f = 1 := by
    have h0 := congr_arg (PowerSeries.coeff 0) hmul
    simpa [P, PowerSeries.coeff_mul] using h0
  have hP_eq : P = 1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2 := by
    simp only [P, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul,
      Polynomial.coe_one, Polynomial.coe_X, Polynomial.coe_pow, Polynomial.coe_C]
  have hc1 : PowerSeries.coeff 1 f = a := by
    have h1 := congr_arg (PowerSeries.coeff 1) hmul
    rw [hP_eq, add_mul, sub_mul, one_mul, map_add, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, mul_assoc, PowerSeries.coeff_C_mul, sq, mul_assoc,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul, mul_zero, add_zero, hc0, mul_one,
      PowerSeries.coeff_one, if_neg one_ne_zero] at h1
    linarith
  have hc_rec : ∀ n, PowerSeries.coeff (n + 2) f =
      a * PowerSeries.coeff (n + 1) f - q * PowerSeries.coeff n f := by
    intro n
    have hn := congr_arg (PowerSeries.coeff (n + 2)) hmul
    rw [hP_eq, add_mul, sub_mul, one_mul, map_add, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, mul_assoc, PowerSeries.coeff_C_mul, sq, mul_assoc,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one,
      if_neg (Nat.succ_ne_zero _)] at hn
    linarith
  have hdisc : (0 : ℝ) ≤ 4 * (q : ℝ) - (a : ℝ) ^ 2 := by
    have : ((a : ℝ) ^ 2) ≤ 4 * (q : ℝ) := by exact_mod_cast hhasse
    linarith
  set D : ℝ := Real.sqrt (4 * (q : ℝ) - (a : ℝ) ^ 2)
  set α : ℂ := ((a : ℂ) + (D : ℂ) * Complex.I) / 2
  set β : ℂ := ((a : ℂ) - (D : ℂ) * Complex.I) / 2
  have hD_sq : D ^ 2 = 4 * (q : ℝ) - (a : ℝ) ^ 2 := Real.sq_sqrt hdisc
  have hsum : α + β = (a : ℂ) := by
    simp only [α, β]
    ring
  have hprod : α * β = (q : ℂ) := by
    have hD_sqC : (D : ℂ) ^ 2 = 4 * (q : ℂ) - (a : ℂ) ^ 2 := by exact_mod_cast hD_sq
    simp only [α, β]
    calc (((a : ℂ) + (D : ℂ) * Complex.I) / 2) * (((a : ℂ) - (D : ℂ) * Complex.I) / 2)
        = ((a : ℂ) ^ 2 - (D : ℂ) ^ 2 * Complex.I ^ 2) / 4 := by ring
      _ = ((a : ℂ) ^ 2 + (D : ℂ) ^ 2) / 4 := by rw [Complex.I_sq]; ring
      _ = (q : ℂ) := by rw [hD_sqC]; ring
  have hnorm_α : ‖α‖ = Real.sqrt (q : ℝ) := by
    have hns : Complex.normSq α = (q : ℝ) := by
      simp only [α, Complex.normSq_div, Complex.normSq_ofNat]
      rw [Complex.normSq_apply]
      have hre : ((a : ℂ) + (D : ℂ) * Complex.I).re = (a : ℝ) := by simp
      have him : ((a : ℂ) + (D : ℂ) * Complex.I).im = D := by simp
      rw [hre, him]
      nlinarith [hD_sq]
    rw [Complex.norm_def, hns]
  have hnorm_β : ‖β‖ = Real.sqrt (q : ℝ) := by
    have hns : Complex.normSq β = (q : ℝ) := by
      simp only [β, Complex.normSq_div, Complex.normSq_ofNat]
      rw [Complex.normSq_apply]
      have hre : ((a : ℂ) - (D : ℂ) * Complex.I).re = (a : ℝ) := by simp
      have him : ((a : ℂ) - (D : ℂ) * Complex.I).im = -D := by simp
      rw [hre, him]
      nlinarith [hD_sq]
    rw [Complex.norm_def, hns]
  have hformula : ∀ n : ℕ,
      ((PowerSeries.coeff n f : ℤ) : ℂ) = ∑ i ∈ Finset.range (n + 1), α ^ i * β ^ (n - i) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      match n with
      | 0 => simp [hc0]
      | 1 =>
        simp only [hc1, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
          pow_one, one_mul, mul_one, Nat.sub_self, Nat.sub_zero]
        rw [add_comm, hsum]
      | m + 2 =>
        rw [hc_rec m, Int.cast_sub, Int.cast_mul, Int.cast_mul,
          ih (m + 1) (by omega), ih m (by omega), ← hsum, ← hprod]
        have h1 : (α + β) * ∑ i ∈ Finset.range (m + 2), α ^ i * β ^ (m + 1 - i) =
            (∑ i ∈ Finset.range (m + 2), α ^ (i + 1) * β ^ (m + 1 - i)) +
            (∑ i ∈ Finset.range (m + 2), α ^ i * β ^ (m + 2 - i)) := by
          rw [add_mul, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [pow_succ']; ring
          · refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hi' : i ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [show m + 2 - i = (m + 1 - i) + 1 by omega, pow_succ']; ring
        have h2 : α * β * ∑ i ∈ Finset.range (m + 1), α ^ i * β ^ (m - i) =
            ∑ i ∈ Finset.range (m + 1), α ^ (i + 1) * β ^ (m + 1 - i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [pow_succ', show m + 1 - i = (m - i) + 1 by omega, pow_succ']; ring
        rw [h1, h2, Finset.sum_range_succ (fun i ↦ α ^ (i + 1) * β ^ (m + 1 - i)) (m + 1),
          Nat.sub_self, pow_zero, mul_one]
        rw [Finset.sum_range_succ (fun i ↦ α ^ i * β ^ (m + 2 - i)) (m + 2),
          Nat.sub_self, pow_zero, mul_one]
        ring
  have hnormC : ‖((PowerSeries.coeff k f : ℤ) : ℂ)‖ = |((PowerSeries.coeff k f : ℤ) : ℝ)| := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  rw [← hnormC, hformula k]
  calc ‖∑ i ∈ Finset.range (k + 1), α ^ i * β ^ (k - i)‖
      ≤ ∑ i ∈ Finset.range (k + 1), ‖α ^ i * β ^ (k - i)‖ := norm_sum_le _ _
    _ = ∑ i ∈ Finset.range (k + 1), Real.sqrt (q : ℝ) ^ k := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [norm_mul, norm_pow, norm_pow, hnorm_α, hnorm_β, ← pow_add, Nat.add_sub_of_le hi']
    _ = ((k : ℝ) + 1) * Real.sqrt (q : ℝ) ^ k := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

/- ### Section 3: Residue fields of `ℚ`, Euler product bound, and reduction to Hasse -/

/- ### Section 4: Hasse's Theorem over prime fields (Manin 1956) -/

private lemma card_point_bounds {F : Type*} [Field F] [Fintype F]
    (W : WeierstrassCurve F) [W.IsElliptic] :
    1 ≤ Nat.card W.toAffine.Point ∧ Nat.card W.toAffine.Point ≤ 1 + 2 * Fintype.card F := by
  classical
  have heq : Nat.card W.toAffine.Point =
      1 + Nat.card {q : F × F // W.toAffine.Equation q.1 q.2} := by
    let e0 : W.toAffine.Point ≃ Option {xy : F × F // W.toAffine.Equation xy.1 xy.2} :=
      W.toAffine.pointEquiv.trans (Equiv.refl _)
    rw [Nat.card_congr e0, Nat.card_eq_fintype_card, Fintype.card_option,
      Nat.card_eq_fintype_card, add_comm]
  rw [heq]
  refine ⟨by omega, ?_⟩
  have hle : Nat.card {q : F × F // W.toAffine.Equation q.1 q.2} ≤ 2 * Fintype.card F := by
    rw [Nat.card_eq_fintype_card]
    have hcard_eq : Fintype.card {q : F × F // W.toAffine.Equation q.1 q.2} =
        ∑ x : F, (Finset.univ.filter fun y : F ↦ W.toAffine.Equation x y).card := by
      have h1 : Fintype.card {q : F × F // W.toAffine.Equation q.1 q.2} =
          (Finset.univ.filter fun q : F × F ↦ W.toAffine.Equation q.1 q.2).card :=
        Fintype.card_subtype _
      rw [h1, Finset.card_eq_sum_ones]
      let emb : F → F ↪ F × F := fun x ↦ ⟨fun y ↦ (x, y), fun _ _ h ↦ congr_arg Prod.snd h⟩
      have h2 : (Finset.univ.filter fun q : F × F ↦ W.toAffine.Equation q.1 q.2) =
          Finset.univ.biUnion fun x : F ↦
            (Finset.univ.filter fun y : F ↦ W.toAffine.Equation x y).map (emb x) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_map]
        constructor
        · intro h
          exact ⟨x, y, h, rfl⟩
        · rintro ⟨a, b, h, hab⟩
          have ha : a = x := congr_arg Prod.fst hab
          have hb : b = y := congr_arg Prod.snd hab
          exact ha ▸ hb ▸ h
      rw [h2, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_map, Finset.sum_const, smul_eq_mul, mul_one]
      · intro x₁ _ x₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro ⟨x, y⟩ h1 h2
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        obtain ⟨b₁, _, hb₁⟩ := h1
        obtain ⟨b₂, _, hb₂⟩ := h2
        have h1x : x₁ = x := congr_arg Prod.fst hb₁
        have h2x : x₂ = x := congr_arg Prod.fst hb₂
        exact hne (h1x.trans h2x.symm)
    rw [hcard_eq]
    calc ∑ x : F, (Finset.univ.filter fun y : F ↦ W.toAffine.Equation x y).card
        ≤ ∑ _x : F, 2 := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          set S := Finset.univ.filter fun y : F ↦ W.toAffine.Equation x y
          by_contra! hgt
          have h3 : 2 < S.card := hgt
          obtain ⟨y₁, hy₁, y₂, hy₂, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
          have hcard_erase : 0 < ((S.erase y₁).erase y₂).card := by
            have h1 : (S.erase y₁).card = S.card - 1 := Finset.card_erase_of_mem hy₁
            have h2 : y₂ ∈ S.erase y₁ := Finset.mem_erase.mpr ⟨h12.symm, hy₂⟩
            have h3' : ((S.erase y₁).erase y₂).card = (S.erase y₁).card - 1 :=
              Finset.card_erase_of_mem h2
            omega
          obtain ⟨y₃, hy₃⟩ := Finset.card_pos.mp hcard_erase
          have h32 : y₃ ≠ y₂ := (Finset.mem_erase.mp hy₃).1
          have hy₃' : y₃ ∈ S.erase y₁ := (Finset.mem_erase.mp hy₃).2
          have h31 : y₃ ≠ y₁ := (Finset.mem_erase.mp hy₃').1
          have hy₃S : y₃ ∈ S := (Finset.mem_erase.mp hy₃').2
          have heq1 : W.toAffine.Equation x y₁ := (Finset.mem_filter.mp hy₁).2
          have heq2 : W.toAffine.Equation x y₂ := (Finset.mem_filter.mp hy₂).2
          have heq3 : W.toAffine.Equation x y₃ := (Finset.mem_filter.mp hy₃S).2
          rw [WeierstrassCurve.Affine.equation_iff] at heq1 heq2 heq3
          have hprod12 : (y₁ - y₂) * (y₁ + y₂ + W.a₁ * x + W.a₃) = 0 := by linear_combination heq1 - heq2
          have hprod13 : (y₁ - y₃) * (y₁ + y₃ + W.a₁ * x + W.a₃) = 0 := by linear_combination heq1 - heq3
          have hsum12 : y₁ + y₂ + W.a₁ * x + W.a₃ = 0 :=
            (mul_eq_zero.mp hprod12).resolve_left (sub_ne_zero.mpr h12)
          have hsum13 : y₁ + y₃ + W.a₁ * x + W.a₃ = 0 :=
            (mul_eq_zero.mp hprod13).resolve_left (sub_ne_zero.mpr h31.symm)
          exact h32 (by linear_combination hsum13 - hsum12)
      _ = 2 * Fintype.card F := by simp [mul_comm]
  omega

private lemma short_weierstrass_reduction {F : Type*} [Field F] [Fintype F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (W : WeierstrassCurve F) [W.IsElliptic] :
    ∃ A B : F, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 ∧
      Nat.card W.toAffine.Point =
        1 + Nat.card {q : F × F // q.2 ^ 2 = q.1 ^ 3 + A * q.1 + B} := by
  let A : F := -W.c₄ / 48
  let B : F := -W.c₆ / 864
  have h12 : (12 : F) ≠ 0 := by
    have : (12 : F) = 2 * 2 * 3 := by norm_num
    rw [this]
    exact mul_ne_zero (mul_ne_zero h2 h2) h3
  have h48 : (48 : F) ≠ 0 := by
    have : (48 : F) = 2 * 2 * 12 := by norm_num
    rw [this]
    exact mul_ne_zero (mul_ne_zero h2 h2) h12
  have h864 : (864 : F) ≠ 0 := by
    have : (864 : F) = 2 * 3 * 3 * 48 := by norm_num
    rw [this]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h3) h3) h48
  have h16 : (16 : F) ≠ 0 := by
    have : (16 : F) = 2 * 2 * 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) h2) h2
  refine ⟨A, B, ?_, ?_⟩
  · have hdisc : 4 * A ^ 3 + 27 * B ^ 2 = -W.Δ / 16 := by
      simp only [A, B]
      field_simp [h48, h864, h16]
      simp only [WeierstrassCurve.Δ, WeierstrassCurve.c₄, WeierstrassCurve.c₆,
        WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    rw [hdisc]
    have hΔ : W.Δ ≠ 0 := W.isElliptic_iff.mp inferInstance |>.ne_zero
    exact div_ne_zero (neg_ne_zero.mpr hΔ) h16
  · classical
    let e0 : W.toAffine.Point ≃ Option {xy : F × F // W.toAffine.Equation xy.1 xy.2} :=
      W.toAffine.pointEquiv.trans (Equiv.refl _)
    rw [Nat.card_congr e0, Nat.card_eq_fintype_card, Fintype.card_option,
      add_comm, ← Nat.card_eq_fintype_card]
    congr 1
    let fwd : F × F → F × F := fun q ↦ (q.1 + W.b₂ / 12, q.2 + (W.a₁ * q.1 + W.a₃) / 2)
    let bwd : F × F → F × F := fun q ↦
      (q.1 - W.b₂ / 12, q.2 - (W.a₁ * (q.1 - W.b₂ / 12) + W.a₃) / 2)
    have heq_iff : ∀ q : F × F, W.toAffine.Equation q.1 q.2 ↔
        (fwd q).2 ^ 2 = (fwd q).1 ^ 3 + A * (fwd q).1 + B := by
      intro ⟨x, y⟩
      rw [WeierstrassCurve.Affine.equation_iff]
      simp only [fwd, A, B]
      have hpoly :
          (y + (W.a₁ * x + W.a₃) / 2) ^ 2 -
            ((x + W.b₂ / 12) ^ 3 + (-W.c₄ / 48) * (x + W.b₂ / 12) + (-W.c₆ / 864)) =
          (y ^ 2 + W.a₁ * x * y + W.a₃ * y) -
            (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) := by
        field_simp [h2, h12, h48, h864]
        simp only [WeierstrassCurve.c₄, WeierstrassCurve.c₆,
          WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
        ring
      change y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ ↔ _
      constructor
      · intro h
        have h0 : (y + (W.a₁ * x + W.a₃) / 2) ^ 2 -
            ((x + W.b₂ / 12) ^ 3 + (-W.c₄ / 48) * (x + W.b₂ / 12) + (-W.c₆ / 864)) = 0 := by
          rw [hpoly, h, sub_self]
        exact sub_eq_zero.mp h0
      · intro h
        have h0 : (y ^ 2 + W.a₁ * x * y + W.a₃ * y) -
            (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) = 0 := by
          rw [← hpoly, h, sub_self]
        exact sub_eq_zero.mp h0
    refine Nat.card_congr
      { toFun := fun q ↦ ⟨fwd q.1, (heq_iff q.1).mp q.2⟩
        invFun := fun q ↦ ⟨bwd q.1, (heq_iff (bwd q.1)).mpr (by
          have hfb : fwd (bwd q.1) = q.1 := by
            rcases q.1 with ⟨x', y'⟩
            ext <;> simp [fwd, bwd]
          rw [hfb]
          exact q.2)⟩
        left_inv := fun ⟨⟨x, y⟩, _⟩ ↦ by ext <;> simp [fwd, bwd]
        right_inv := fun ⟨⟨x', y'⟩, _⟩ ↦ by ext <;> simp [fwd, bwd] }

private noncomputable def ratDeg {F : Type*} [Field F] (r : RatFunc F) : ℕ :=
  max r.num.natDegree r.denom.natDegree

private lemma natDegree_eq_of_associated {F : Type*} [Field F] {p q : F[X]} (h : Associated p q) :
    p.natDegree = q.natDegree := by
  obtain ⟨u, rfl⟩ := h
  have hu : u.1 ≠ 0 := u.ne_zero
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · rw [Polynomial.natDegree_mul hp hu, Polynomial.natDegree_eq_zero_of_isUnit u.isUnit, add_zero]

private lemma ratDeg_div_eq_of_isCoprime {F : Type*} [Field F] {u v : F[X]}
    (hv : v ≠ 0) (hcop : IsCoprime u v) :
    ratDeg (algebraMap F[X] (RatFunc F) u / algebraMap F[X] (RatFunc F) v) =
      max u.natDegree v.natDegree := by
  set r : RatFunc F := algebraMap F[X] (RatFunc F) u / algebraMap F[X] (RatFunc F) v
  have hv_map : algebraMap F[X] (RatFunc F) v ≠ 0 :=
    RatFunc.algebraMap_ne_zero hv
  have hd_map : algebraMap F[X] (RatFunc F) r.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r)
  have hcross_rf : algebraMap F[X] (RatFunc F) (u * r.denom) =
      algebraMap F[X] (RatFunc F) (r.num * v) := by
    rw [map_mul, map_mul]
    have h1 : algebraMap F[X] (RatFunc F) u / algebraMap F[X] (RatFunc F) v =
        algebraMap F[X] (RatFunc F) r.num / algebraMap F[X] (RatFunc F) r.denom :=
      (RatFunc.num_div_denom r).symm
    exact (div_eq_div_iff hv_map hd_map).mp h1
  have hcross : u * r.denom = r.num * v :=
    RatFunc.algebraMap_injective F hcross_rf
  have hu_dvd : u ∣ r.num := hcop.dvd_of_dvd_mul_right ⟨r.denom, hcross.symm⟩
  have hnum_dvd : r.num ∣ u := (RatFunc.isCoprime_num_denom r).dvd_of_dvd_mul_right ⟨v, hcross⟩
  have hv_dvd : v ∣ r.denom := hcop.symm.dvd_of_dvd_mul_left ⟨r.num, by linear_combination hcross⟩
  have hden_dvd : r.denom ∣ v :=
    (RatFunc.isCoprime_num_denom r).symm.dvd_of_dvd_mul_left ⟨u, by linear_combination -hcross⟩
  have hu_assoc : Associated u r.num := associated_of_dvd_dvd hu_dvd hnum_dvd
  have hv_assoc : Associated v r.denom := associated_of_dvd_dvd hv_dvd hden_dvd
  rw [ratDeg, ← natDegree_eq_of_associated hu_assoc, ← natDegree_eq_of_associated hv_assoc]

private lemma max_natDegree_symm_eq {F : Type*} [Field F] {a₁ b₁ a₂ b₂ : F[X]}
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    max (b₁ * b₂).natDegree (max (a₁ * b₂ + a₂ * b₁).natDegree (a₁ * a₂).natDegree) =
      max a₁.natDegree b₁.natDegree + max a₂.natDegree b₂.natDegree := by
  have hle : max (b₁ * b₂).natDegree (max (a₁ * b₂ + a₂ * b₁).natDegree (a₁ * a₂).natDegree) ≤
      max a₁.natDegree b₁.natDegree + max a₂.natDegree b₂.natDegree := by
    refine max_le ?_ (max_le ?_ ?_)
    · exact (Polynomial.natDegree_mul_le).trans (add_le_add (le_max_right _ _) (le_max_right _ _))
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_mul_le).trans (add_le_add (le_max_left _ _) (le_max_right _ _))
      · exact (Polynomial.natDegree_mul_le).trans (by
          rw [add_comm a₂.natDegree b₁.natDegree]
          exact add_le_add (le_max_right _ _) (le_max_left _ _))
    · exact (Polynomial.natDegree_mul_le).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  have hge : max a₁.natDegree b₁.natDegree + max a₂.natDegree b₂.natDegree ≤
      max (b₁ * b₂).natDegree (max (a₁ * b₂ + a₂ * b₁).natDegree (a₁ * a₂).natDegree) := by
    by_cases h1 : b₁.natDegree < a₁.natDegree
    · have ha₁ : a₁ ≠ 0 := by intro h0; simp [h0] at h1
      by_cases h2 : b₂.natDegree < a₂.natDegree
      · have ha₂ : a₂ ≠ 0 := by intro h0; simp [h0] at h2
        have hdeg : (a₁ * a₂).natDegree = a₁.natDegree + a₂.natDegree :=
          Polynomial.natDegree_mul ha₁ ha₂
        have : max a₁.natDegree b₁.natDegree + max a₂.natDegree b₂.natDegree =
            (a₁ * a₂).natDegree := by rw [hdeg]; omega
        rw [this]
        exact (le_max_right _ _).trans (le_max_right _ _)
      · have hdeg1 : (a₁ * b₂).natDegree = a₁.natDegree + b₂.natDegree :=
          Polynomial.natDegree_mul ha₁ hb₂
        have hdeg2 : (a₂ * b₁).natDegree < (a₁ * b₂).natDegree := by
          calc (a₂ * b₁).natDegree ≤ a₂.natDegree + b₁.natDegree := Polynomial.natDegree_mul_le
            _ < a₁.natDegree + b₂.natDegree := by omega
            _ = (a₁ * b₂).natDegree := hdeg1.symm
        have hsum : (a₁ * b₂ + a₂ * b₁).natDegree = a₁.natDegree + b₂.natDegree := by
          rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg2, hdeg1]
        have : max a₁.natDegree b₁.natDegree + max a₂.natDegree b₂.natDegree =
            (a₁ * b₂ + a₂ * b₁).natDegree := by rw [hsum]; omega
        rw [this]
        exact (le_max_left _ _).trans (le_max_right _ _)
    · by_cases h2 : b₂.natDegree < a₂.natDegree
      · have ha₂ : a₂ ≠ 0 := by intro h0; simp [h0] at h2
        have hdeg2 : (a₂ * b₁).natDegree = a₂.natDegree + b₁.natDegree :=
          Polynomial.natDegree_mul ha₂ hb₁
        have hdeg1 : (a₁ * b₂).natDegree < (a₂ * b₁).natDegree := by
          calc (a₁ * b₂).natDegree ≤ a₁.natDegree + b₂.natDegree := Polynomial.natDegree_mul_le
            _ < a₂.natDegree + b₁.natDegree := by omega
            _ = (a₂ * b₁).natDegree := hdeg2.symm
        have hsum : (a₁ * b₂ + a₂ * b₁).natDegree = a₂.natDegree + b₁.natDegree := by
          rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hdeg1, hdeg2]
        have : max a₁.natDegree b₁.natDegree + max a₂.natDegree b₂.natDegree =
            (a₁ * b₂ + a₂ * b₁).natDegree := by rw [hsum]; omega
        rw [this]
        exact (le_max_left _ _).trans (le_max_right _ _)
      · have hdeg : (b₁ * b₂).natDegree = b₁.natDegree + b₂.natDegree :=
          Polynomial.natDegree_mul hb₁ hb₂
        have : max a₁.natDegree b₁.natDegree + max a₂.natDegree b₂.natDegree =
            (b₁ * b₂).natDegree := by rw [hdeg]; omega
        rw [this]
        exact le_max_left _ _
  exact le_antisymm hle hge

private lemma sum_prod_ratDeg_eq {F : Type*} [Field F] {r₁ r₂ : RatFunc F}
    {P₀ P₁ P₂ : F[X]} (hP₀ : P₀ ≠ 0)
    (hsum : r₁ + r₂ = algebraMap F[X] (RatFunc F) P₁ / algebraMap F[X] (RatFunc F) P₀)
    (hprod : r₁ * r₂ = algebraMap F[X] (RatFunc F) P₂ / algebraMap F[X] (RatFunc F) P₀)
    (hnc : ∀ π : F[X], Irreducible π → ¬ (π ∣ P₀ ∧ π ∣ P₁ ∧ π ∣ P₂)) :
    ratDeg r₁ + ratDeg r₂ = max P₀.natDegree (max P₁.natDegree P₂.natDegree) := by
  classical
  let a₁ := r₁.num; let b₁ := r₁.denom
  let a₂ := r₂.num; let b₂ := r₂.denom
  have hb₁ : b₁ ≠ 0 := RatFunc.denom_ne_zero r₁
  have hb₂ : b₂ ≠ 0 := RatFunc.denom_ne_zero r₂
  have hc₁ : IsCoprime a₁ b₁ := RatFunc.isCoprime_num_denom r₁
  have hc₂ : IsCoprime a₂ b₂ := RatFunc.isCoprime_num_denom r₂
  let q := b₁ * b₂
  let p₁ := a₁ * b₂ + a₂ * b₁
  let p₂ := a₁ * a₂
  have hq : q ≠ 0 := mul_ne_zero hb₁ hb₂
  have hmap_ne : ∀ w : F[X], w ≠ 0 → algebraMap F[X] (RatFunc F) w ≠ 0 :=
    fun _ hw ↦ RatFunc.algebraMap_ne_zero hw
  have hcross1 : p₁ * P₀ = P₁ * q := by
    have h1 : algebraMap F[X] (RatFunc F) p₁ / algebraMap F[X] (RatFunc F) q =
        algebraMap F[X] (RatFunc F) P₁ / algebraMap F[X] (RatFunc F) P₀ := by
      rw [← hsum, ← RatFunc.num_div_denom r₁, ← RatFunc.num_div_denom r₂]
      simp only [p₁, q, a₁, b₁, a₂, b₂, map_add, map_mul]
      rw [div_add_div _ _ (hmap_ne _ hb₁) (hmap_ne _ hb₂)]
      ring
    have heq := (div_eq_div_iff (hmap_ne _ hq) (hmap_ne _ hP₀)).mp h1
    rw [← map_mul, ← map_mul] at heq
    exact RatFunc.algebraMap_injective F heq
  have hcross2 : p₂ * P₀ = P₂ * q := by
    have h2 : algebraMap F[X] (RatFunc F) p₂ / algebraMap F[X] (RatFunc F) q =
        algebraMap F[X] (RatFunc F) P₂ / algebraMap F[X] (RatFunc F) P₀ := by
      rw [← hprod, ← RatFunc.num_div_denom r₁, ← RatFunc.num_div_denom r₂]
      simp only [p₂, q, a₁, b₁, a₂, b₂, map_mul, div_mul_div_comm]
    have heq := (div_eq_div_iff (hmap_ne _ hq) (hmap_ne _ hP₀)).mp h2
    rw [← map_mul, ← map_mul] at heq
    exact RatFunc.algebraMap_injective F heq
  -- Show no irreducible divides all three of q, p₁, p₂
  have hnc_q : ∀ π : F[X], Irreducible π → ¬ (π ∣ q ∧ π ∣ p₁ ∧ π ∣ p₂) := by
    intro π hπ ⟨hdq, hdp₁, hdp₂⟩
    have hprime : Prime π := hπ.prime
    rcases hprime.dvd_or_dvd hdq with hdb₁ | hdb₂
    · have hna₁ : ¬ π ∣ a₁ := fun hda₁ ↦ hπ.not_isUnit (hc₁.isUnit_of_dvd' hda₁ hdb₁)
      have hda₂ : π ∣ a₂ := (hprime.dvd_or_dvd hdp₂).resolve_left hna₁
      have hnb₂ : ¬ π ∣ b₂ := fun hdb₂' ↦ hπ.not_isUnit (hc₂.isUnit_of_dvd' hda₂ hdb₂')
      have hd_prod : π ∣ a₁ * b₂ := by
        have hsub : a₁ * b₂ = p₁ - a₂ * b₁ := by simp only [p₁]; ring
        rw [hsub]
        exact dvd_sub hdp₁ (dvd_mul_of_dvd_right hdb₁ a₂)
      exact (hprime.dvd_or_dvd hd_prod).elim hna₁ hnb₂
    · have hna₂ : ¬ π ∣ a₂ := fun hda₂ ↦ hπ.not_isUnit (hc₂.isUnit_of_dvd' hda₂ hdb₂)
      have hda₁ : π ∣ a₁ := (hprime.dvd_or_dvd hdp₂).resolve_right hna₂
      have hnb₁ : ¬ π ∣ b₁ := fun hdb₁' ↦ hπ.not_isUnit (hc₁.isUnit_of_dvd' hda₁ hdb₁')
      have hd_prod : π ∣ a₂ * b₁ := by
        have hsub : a₂ * b₁ = p₁ - a₁ * b₂ := by simp only [p₁]; ring
        rw [hsub]
        exact dvd_sub hdp₁ (dvd_mul_of_dvd_right hdb₂ a₁)
      exact (hprime.dvd_or_dvd hd_prod).elim hna₂ hnb₁
  -- Factor out d = gcd P₀ q
  let d : F[X] := EuclideanDomain.gcd P₀ q
  have hd_ne : d ≠ 0 := fun h0 ↦ hP₀ ((EuclideanDomain.gcd_eq_zero_iff.mp h0).1)
  obtain ⟨P₀', hP₀'⟩ := EuclideanDomain.gcd_dvd_left P₀ q
  obtain ⟨q', hq'⟩ := EuclideanDomain.gcd_dvd_right P₀ q
  have hP₀'_ne : P₀' ≠ 0 := fun h0 ↦ hP₀ (by rw [hP₀', h0, mul_zero])
  have hq'_ne : q' ≠ 0 := fun h0 ↦ hq (by rw [hq', h0, mul_zero])
  have hcop' : IsCoprime P₀' q' := by
    refine EuclideanDomain.isCoprime_of_dvd (fun h ↦ hP₀'_ne h.1) ?_
    intro π hπ_nu _ h1 h2
    have hdvd_P₀ : d * π ∣ P₀ := hP₀' ▸ mul_dvd_mul_left d h1
    have hdvd_q : d * π ∣ q := hq' ▸ mul_dvd_mul_left d h2
    have hdvd_d : d * π ∣ d := EuclideanDomain.dvd_gcd hdvd_P₀ hdvd_q
    obtain ⟨w, hw⟩ := hdvd_d
    have hw1 : π * w = 1 := mul_left_cancel₀ hd_ne (by linear_combination hw.symm)
    exact hπ_nu (isUnit_iff_exists_inv.mpr ⟨w, hw1⟩)
  have hc1' : p₁ * P₀' = P₁ * q' := by
    apply mul_left_cancel₀ hd_ne
    linear_combination hcross1 - p₁ * hP₀' + P₁ * hq'
  have hc2' : p₂ * P₀' = P₂ * q' := by
    apply mul_left_cancel₀ hd_ne
    linear_combination hcross2 - p₂ * hP₀' + P₂ * hq'
  have hP₀'_unit : IsUnit P₀' := by
    by_contra hnu
    obtain ⟨π, hπ, hπ_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hP₀'_ne
    have hd0 : π ∣ P₀ := dvd_trans hπ_dvd ⟨d, by rw [hP₀', mul_comm]⟩
    have hd1 : π ∣ P₁ := dvd_trans hπ_dvd (hcop'.dvd_of_dvd_mul_right ⟨p₁, by linear_combination -hc1'⟩)
    have hd2 : π ∣ P₂ := dvd_trans hπ_dvd (hcop'.dvd_of_dvd_mul_right ⟨p₂, by linear_combination -hc2'⟩)
    exact hnc π hπ ⟨hd0, hd1, hd2⟩
  have hq'_unit : IsUnit q' := by
    by_contra hnu
    obtain ⟨π, hπ, hπ_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hq'_ne
    have hd0 : π ∣ q := dvd_trans hπ_dvd ⟨d, by rw [hq', mul_comm]⟩
    have hd1 : π ∣ p₁ := dvd_trans hπ_dvd (hcop'.symm.dvd_of_dvd_mul_right ⟨P₁, by linear_combination hc1'⟩)
    have hd2 : π ∣ p₂ := dvd_trans hπ_dvd (hcop'.symm.dvd_of_dvd_mul_right ⟨P₂, by linear_combination hc2'⟩)
    exact hnc_q π hπ ⟨hd0, hd1, hd2⟩
  obtain ⟨u0, hu0⟩ := hP₀'_unit
  obtain ⟨u1, hu1⟩ := hq'_unit
  have hassoc0 : Associated P₀ q := ⟨u0⁻¹ * u1, by
    calc P₀ * ((u0⁻¹ * u1 : F[X]ˣ) : F[X])
        = d * (u0 : F[X]) * (u0⁻¹ : F[X]ˣ) * (u1 : F[X]) := by
          rw [hP₀', ← hu0]; simp only [Units.val_mul]; ring
      _ = d * (u1 : F[X]) := by rw [mul_assoc d (u0 : F[X]), Units.mul_inv, mul_one]
      _ = q := by rw [hu1, ← hq']⟩
  have hassoc1 : Associated P₁ p₁ := by
    refine ⟨u1 * u0⁻¹, ?_⟩
    have hmul : P₁ * (u1 : F[X]) = p₁ * (u0 : F[X]) := by rw [hu0, hu1]; exact hc1'.symm
    calc P₁ * ((u1 * u0⁻¹ : F[X]ˣ) : F[X])
        = (P₁ * (u1 : F[X])) * (u0⁻¹ : F[X]ˣ) := by simp [mul_assoc]
      _ = (p₁ * (u0 : F[X])) * (u0⁻¹ : F[X]ˣ) := by rw [hmul]
      _ = p₁ := by rw [mul_assoc, Units.mul_inv, mul_one]
  have hassoc2 : Associated P₂ p₂ := by
    refine ⟨u1 * u0⁻¹, ?_⟩
    have hmul : P₂ * (u1 : F[X]) = p₂ * (u0 : F[X]) := by rw [hu0, hu1]; exact hc2'.symm
    calc P₂ * ((u1 * u0⁻¹ : F[X]ˣ) : F[X])
        = (P₂ * (u1 : F[X])) * (u0⁻¹ : F[X]ˣ) := by simp [mul_assoc]
      _ = (p₂ * (u0 : F[X])) * (u0⁻¹ : F[X]ˣ) := by rw [hmul]
      _ = p₂ := by rw [mul_assoc, Units.mul_inv, mul_one]
  rw [natDegree_eq_of_associated hassoc0, natDegree_eq_of_associated hassoc1,
    natDegree_eq_of_associated hassoc2, max_natDegree_symm_eq hb₁ hb₂]
  rfl

private lemma bezout_cubic {F : Type*} [Field F] {A B : F}
    (hdisc : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    let f : F[X] := Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B
    let f' : F[X] := Polynomial.C 3 * Polynomial.X ^ 2 + Polynomial.C A
    let g2 : F[X] := (Polynomial.X ^ 2 - Polynomial.C A) ^ 2 - Polynomial.C (8 * B) * Polynomial.X
    IsCoprime f f' ∧ IsCoprime f g2 := by
  intro f f' g2
  have h1 : IsCoprime f f' := by
    let invD := (4 * A ^ 3 + 27 * B ^ 2)⁻¹
    refine ⟨Polynomial.C invD * (Polynomial.C (27 * B) - Polynomial.C (18 * A) * Polynomial.X),
      Polynomial.C invD * (Polynomial.C (6 * A) * Polynomial.X ^ 2 -
        Polynomial.C (9 * B) * Polynomial.X + Polynomial.C (4 * A ^ 2)), ?_⟩
    have hid :
        (Polynomial.C (27 * B) - Polynomial.C (18 * A) * Polynomial.X) * f +
        (Polynomial.C (6 * A) * Polynomial.X ^ 2 -
          Polynomial.C (9 * B) * Polynomial.X + Polynomial.C (4 * A ^ 2)) * f' =
        Polynomial.C (4 * A ^ 3 + 27 * B ^ 2) := by
      simp only [f, f', map_add, map_mul, map_pow, map_ofNat]
      ring
    calc Polynomial.C invD * (Polynomial.C (27 * B) - Polynomial.C (18 * A) * Polynomial.X) * f +
          Polynomial.C invD * (Polynomial.C (6 * A) * Polynomial.X ^ 2 -
            Polynomial.C (9 * B) * Polynomial.X + Polynomial.C (4 * A ^ 2)) * f'
        = Polynomial.C invD *
            ((Polynomial.C (27 * B) - Polynomial.C (18 * A) * Polynomial.X) * f +
            (Polynomial.C (6 * A) * Polynomial.X ^ 2 -
              Polynomial.C (9 * B) * Polynomial.X + Polynomial.C (4 * A ^ 2)) * f') := by ring
      _ = Polynomial.C invD * Polynomial.C (4 * A ^ 3 + 27 * B ^ 2) := by rw [hid]
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hdisc, map_one]
  refine ⟨h1, ?_⟩
  have hsq : IsCoprime f (f' ^ 2) := h1.pow_right
  have hg2 : g2 = f' ^ 2 - Polynomial.C 8 * Polynomial.X * f := by
    simp only [g2, f', f, map_mul, map_ofNat]
    ring
  rw [hg2]
  obtain ⟨s, t, hst⟩ := hsq
  exact ⟨s + t * Polynomial.C 8 * Polynomial.X, t, by linear_combination hst⟩

private lemma manin_poly_step {F : Type*} [Field F] {A B : F}
    (h2 : (2 : F) ≠ 0) (hdisc : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    {u v : F[X]} (hv : v ≠ 0) (hcop : IsCoprime u v) :
    let P₀ : F[X] := (u - Polynomial.X * v) ^ 2
    let P₁ : F[X] := Polynomial.C 2 *
      (u * Polynomial.X * (u + Polynomial.X * v) +
        Polynomial.C A * v * (u + Polynomial.X * v) + Polynomial.C (2 * B) * v ^ 2)
    let P₂ : F[X] := (u * Polynomial.X - Polynomial.C A * v) ^ 2 -
      Polynomial.C (4 * B) * v * (u + Polynomial.X * v)
    (∀ π : F[X], Irreducible π → ¬ (π ∣ P₀ ∧ π ∣ P₁ ∧ π ∣ P₂)) ∧
      max P₀.natDegree (max P₁.natDegree P₂.natDegree) =
        2 * max u.natDegree v.natDegree + 2 := by
  intro P₀ P₁ P₂
  let f : F[X] := Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B
  let g2 : F[X] := (Polynomial.X ^ 2 - Polynomial.C A) ^ 2 - Polynomial.C (8 * B) * Polynomial.X
  have hfg2 : IsCoprime f g2 := (bezout_cubic hdisc).2
  constructor
  · intro π hπ ⟨hd0, hd1, hd2⟩
    have hprime : Prime π := hπ.prime
    have hdw : π ∣ u - Polynomial.X * v := hprime.dvd_of_dvd_pow hd0
    have hnv : ¬ π ∣ v := by
      intro hdv
      have hdu : π ∣ u := by
        have : u = (u - Polynomial.X * v) + Polynomial.X * v := by ring
        rw [this]
        exact dvd_add hdw (dvd_mul_of_dvd_right hdv _)
      exact hπ.not_isUnit (hcop.isUnit_of_dvd' hdu hdv)
    have hid1 : P₁ = Polynomial.C 4 * v ^ 2 * f +
        Polynomial.C 2 * (u - Polynomial.X * v) *
          (Polynomial.X * u + Polynomial.C 2 * Polynomial.X ^ 2 * v + Polynomial.C A * v) := by
      simp only [P₁, f, map_mul, map_ofNat]
      ring
    have hid2 : P₂ = v ^ 2 * g2 +
        (u - Polynomial.X * v) *
          (Polynomial.X ^ 2 * (u + Polynomial.X * v) -
            Polynomial.C (2 * A) * Polynomial.X * v - Polynomial.C (4 * B) * v) := by
      simp only [P₂, g2, map_mul, map_ofNat]
      ring
    have hd_4v2f : π ∣ (Polynomial.C 4 : F[X]) * v ^ 2 * f := by
      have : (Polynomial.C 4 : F[X]) * v ^ 2 * f = P₁ -
          Polynomial.C 2 * (u - Polynomial.X * v) *
            (Polynomial.X * u + Polynomial.C 2 * Polynomial.X ^ 2 * v + Polynomial.C A * v) := by
        linear_combination -hid1
      rw [this]
      exact dvd_sub hd1 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdw _) _)
    have hd_v2g2 : π ∣ v ^ 2 * g2 := by
      have : v ^ 2 * g2 = P₂ -
          (u - Polynomial.X * v) *
            (Polynomial.X ^ 2 * (u + Polynomial.X * v) -
              Polynomial.C (2 * A) * Polynomial.X * v - Polynomial.C (4 * B) * v) := by
        linear_combination -hid2
      rw [this]
      exact dvd_sub hd2 (dvd_mul_of_dvd_left hdw _)
    have h4 : (4 : F) ≠ 0 := by
      have : (4 : F) = 2 * 2 := by norm_num
      rw [this]
      exact mul_ne_zero h2 h2
    have hn4 : ¬ π ∣ Polynomial.C 4 := fun h ↦
      hπ.not_isUnit (isUnit_of_dvd_unit h (Polynomial.isUnit_C.mpr h4.isUnit))
    have hnv2 : ¬ π ∣ v ^ 2 := fun h ↦ hnv (hprime.dvd_of_dvd_pow h)
    have hdf : π ∣ f := by
      rcases hprime.dvd_or_dvd hd_4v2f with h4v | hf
      · exact ((hprime.dvd_or_dvd h4v).elim hn4 hnv2).elim
      · exact hf
    have hdg2 : π ∣ g2 := (hprime.dvd_or_dvd hd_v2g2).resolve_left hnv2
    exact hπ.not_isUnit (hfg2.isUnit_of_dvd' hdf hdg2)
  · set M : ℕ := max u.natDegree v.natDegree
    have huM : u.natDegree ≤ M := le_max_left _ _
    have hvM : v.natDegree ≤ M := le_max_right _ _
    have hXv : (Polynomial.X * v).natDegree = v.natDegree + 1 := by
      rw [Polynomial.natDegree_X_mul hv]
    have hle : max P₀.natDegree (max P₁.natDegree P₂.natDegree) ≤ 2 * M + 2 := by
      refine max_le ?_ (max_le ?_ ?_)
      · calc P₀.natDegree ≤ 2 * (u - Polynomial.X * v).natDegree := Polynomial.natDegree_pow_le
          _ ≤ 2 * max u.natDegree (Polynomial.X * v).natDegree :=
              Nat.mul_le_mul_left 2 (Polynomial.natDegree_sub_le _ _)
          _ ≤ 2 * (M + 1) := by rw [hXv]; omega
          _ = 2 * M + 2 := by omega
      · have hd_uXv : (u + Polynomial.X * v).natDegree ≤ M + 1 :=
          (Polynomial.natDegree_add_le _ _).trans (by rw [hXv]; omega)
        have hd_uX : (u * Polynomial.X).natDegree ≤ M + 1 :=
          (Polynomial.natDegree_mul_le).trans (by rw [Polynomial.natDegree_X]; omega)
        have hd_Av : (Polynomial.C A * v).natDegree ≤ M :=
          (Polynomial.natDegree_mul_le).trans (by rw [Polynomial.natDegree_C]; omega)
        have hd_t1 : (u * Polynomial.X * (u + Polynomial.X * v)).natDegree ≤ 2 * M + 2 :=
          (Polynomial.natDegree_mul_le).trans (by omega)
        have hd_t2 : (Polynomial.C A * v * (u + Polynomial.X * v)).natDegree ≤ 2 * M + 2 :=
          (Polynomial.natDegree_mul_le).trans (by omega)
        have hd_t3 : (Polynomial.C (2 * B) * v ^ 2).natDegree ≤ 2 * M + 2 := by
          have hv2 : (v ^ 2).natDegree ≤ 2 * M := Polynomial.natDegree_pow_le.trans (by omega)
          exact (Polynomial.natDegree_mul_le).trans (by rw [Polynomial.natDegree_C]; omega)
        have hd_sum12 : (u * Polynomial.X * (u + Polynomial.X * v) +
            Polynomial.C A * v * (u + Polynomial.X * v)).natDegree ≤ 2 * M + 2 :=
          (Polynomial.natDegree_add_le _ _).trans (max_le hd_t1 hd_t2)
        have hd_sum123 : (u * Polynomial.X * (u + Polynomial.X * v) +
            Polynomial.C A * v * (u + Polynomial.X * v) +
            Polynomial.C (2 * B) * v ^ 2).natDegree ≤ 2 * M + 2 :=
          (Polynomial.natDegree_add_le _ _).trans (max_le hd_sum12 hd_t3)
        exact (Polynomial.natDegree_mul_le (p := Polynomial.C 2)).trans
          (by rw [Polynomial.natDegree_C]; omega)
      · have hd1 : ((u * Polynomial.X - Polynomial.C A * v) ^ 2).natDegree ≤ 2 * M + 2 := by
          have hd_uX : (u * Polynomial.X).natDegree ≤ M + 1 :=
            (Polynomial.natDegree_mul_le).trans (by rw [Polynomial.natDegree_X]; omega)
          have hd_Av : (Polynomial.C A * v).natDegree ≤ M :=
            (Polynomial.natDegree_mul_le).trans (by rw [Polynomial.natDegree_C]; omega)
          have hb : (u * Polynomial.X - Polynomial.C A * v).natDegree ≤ M + 1 :=
            (Polynomial.natDegree_sub_le _ _).trans (max_le hd_uX (by omega))
          exact Polynomial.natDegree_pow_le.trans (by omega)
        have hd2 : (Polynomial.C (4 * B) * v * (u + Polynomial.X * v)).natDegree ≤ 2 * M + 2 := by
          have hd_uXv : (u + Polynomial.X * v).natDegree ≤ M + 1 :=
            (Polynomial.natDegree_add_le _ _).trans (by rw [hXv]; omega)
          have hd_cv : (Polynomial.C (4 * B) * v).natDegree ≤ M :=
            (Polynomial.natDegree_mul_le).trans (by rw [Polynomial.natDegree_C]; omega)
          exact (Polynomial.natDegree_mul_le).trans (by omega)
        exact (Polynomial.natDegree_sub_le _ _).trans (max_le hd1 hd2)
    have hge : 2 * M + 2 ≤ max P₀.natDegree (max P₁.natDegree P₂.natDegree) := by
      by_cases huv : u.natDegree ≤ v.natDegree
      · have hMv : M = v.natDegree := max_eq_right huv
        have hlt : u.natDegree < (Polynomial.X * v).natDegree := by rw [hXv]; omega
        have hsub : (u - Polynomial.X * v).natDegree = M + 1 := by
          rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt hlt, hXv, hMv]
        have hP₀_deg : P₀.natDegree = 2 * M + 2 := by
          simp only [P₀, Polynomial.natDegree_pow, hsub]
          omega
        rw [← hP₀_deg]
        exact le_max_left _ _
      · have huv' : v.natDegree < u.natDegree := Nat.lt_of_not_ge huv
        have hMu : M = u.natDegree := max_eq_left huv'.le
        have hu_ne : u ≠ 0 := by intro h0; simp [h0] at huv'
        have huX : (u * Polynomial.X).natDegree = M + 1 := by
          rw [Polynomial.natDegree_mul_X hu_ne, hMu]
        have hlt1 : (Polynomial.C A * v).natDegree < (u * Polynomial.X).natDegree :=
          (Polynomial.natDegree_mul_le).trans_lt (by rw [Polynomial.natDegree_C]; omega)
        have hsq_deg : ((u * Polynomial.X - Polynomial.C A * v) ^ 2).natDegree = 2 * M + 2 := by
          rw [Polynomial.natDegree_pow,
            Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt1, huX]
          omega
        have hlt2 : (Polynomial.C (4 * B) * v * (u + Polynomial.X * v)).natDegree <
            ((u * Polynomial.X - Polynomial.C A * v) ^ 2).natDegree := by
          have hd_sum : (u + Polynomial.X * v).natDegree ≤ M :=
            (Polynomial.natDegree_add_le _ _).trans (by rw [hXv]; omega)
          have hd_cv : (Polynomial.C (4 * B) * v).natDegree ≤ v.natDegree :=
            (Polynomial.natDegree_mul_le).trans (by rw [Polynomial.natDegree_C]; omega)
          have hd_all := (Polynomial.natDegree_mul_le (p := Polynomial.C (4 * B) * v)
            (q := u + Polynomial.X * v)).trans (add_le_add hd_cv hd_sum)
          omega
        have hP₂_deg : P₂.natDegree = 2 * M + 2 := by
          rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt2, hsq_deg]
        rw [← hP₂_deg]
        exact (le_max_right _ _).trans (le_max_right _ _)
    exact le_antisymm hle hge

private lemma charP_of_card_eq_prime {F : Type*} [Field F] [Fintype F] {p : ℕ}
    (hp : p.Prime) (hcard : Fintype.card F = p) : CharP F p := by
  obtain ⟨q, hq⟩ := CharP.exists F
  have hq_pos : q ≠ 0 := by
    intro h0
    rw [h0] at hq
    have : CharZero F := CharP.charP_to_charZero F
    exact not_finite F
  have hq_prime : q.Prime := (CharP.char_is_prime_or_zero F q).resolve_right hq_pos
  obtain ⟨n, _, hcard_q⟩ := FiniteField.card F q
  have hqp : q ∣ p := by
    rw [← hcard, hcard_q]
    exact dvd_pow_self q n.ne_zero
  have hqp_eq : q = p := (Nat.prime_dvd_prime_iff_eq hq_prime hp).mp hqp
  exact hqp_eq ▸ hq

private lemma frob_add_ratDeg {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hcard : Fintype.card F = p) {A B : F}
    (hdisc : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) {ε : F} (hε : ε = 1 ∨ ε = -1) :
    let f : F[X] := Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B
    let N : F[X] := (f ^ ((p - 1) / 2) + Polynomial.C ε) ^ 2 * f -
      (Polynomial.X ^ p + Polynomial.X) * (Polynomial.X ^ p - Polynomial.X) ^ 2
    let D : F[X] := (Polynomial.X ^ p - Polynomial.X) ^ 2
    let m : F → ℕ := fun α ↦
      if f.eval α = 0 then 1
      else if (f.eval α) ^ ((p - 1) / 2) + ε = 0 then 2 else 0
    ratDeg (algebraMap F[X] (RatFunc F) N / algebraMap F[X] (RatFunc F) D) =
      2 * p + 1 - ∑ α : F, m α := by
  intro f N D m
  have : CharP F p := charP_of_card_eq_prime hp hcard
  have : Fact p.Prime := ⟨hp⟩
  have h2k : 2 * ((p - 1) / 2) = p - 1 := by
    obtain ⟨t, ht⟩ := hp.odd_of_ne_two (by omega)
    omega
  have hfk_eq : (f ^ ((p - 1) / 2)) ^ 2 * f = f ^ p := by
    rw [← pow_mul, mul_comm ((p - 1) / 2) 2, h2k, ← pow_succ]
    congr 1; omega
  have hf_pow_p : f ^ p = Polynomial.X ^ (3 * p) + Polynomial.C A * Polynomial.X ^ p + Polynomial.C B := by
    have hpow : ∀ c : F, c ^ p = c := fun c ↦ by
      rw [← hcard]; exact FiniteField.pow_card c
    simp only [f]
    rw [add_pow_char, add_pow_char, mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow,
      hpow A, hpow B, ← pow_mul]
  have hf_deg : f.natDegree = 3 := by
    have h1 : (Polynomial.X ^ 3 : F[X]).natDegree = 3 := Polynomial.natDegree_X_pow 3
    have h2' : (Polynomial.C A * Polynomial.X + Polynomial.C B).natDegree < 3 := by
      refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · exact (Polynomial.natDegree_mul_le).trans_lt (by simp)
      · simp
    have hf_eq : f = Polynomial.X ^ 3 + (Polynomial.C A * Polynomial.X + Polynomial.C B) := by
      simp only [f]; ring
    rw [hf_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt (h1.symm ▸ h2'), h1]
  have hN_deg : N.natDegree = 2 * p + 1 := by
    have hN_expand : N = Polynomial.X ^ (2 * p + 1) +
        (Polynomial.C (2 * ε) * f ^ ((p - 1) / 2 + 1) +
          Polynomial.X ^ (p + 2) +
          Polynomial.C (ε ^ 2 - 1) * Polynomial.X ^ 3 +
          Polynomial.C A * Polynomial.X ^ p +
          Polynomial.C (ε ^ 2 * A) * Polynomial.X +
          Polynomial.C (B + ε ^ 2 * B)) := by
      have hsq : (f ^ ((p - 1) / 2) + Polynomial.C ε) ^ 2 * f =
          f ^ p + Polynomial.C (2 * ε) * f ^ ((p - 1) / 2 + 1) + Polynomial.C (ε ^ 2) * f := by
        have h1 : (f ^ ((p - 1) / 2) + Polynomial.C ε) ^ 2 * f =
            (f ^ ((p - 1) / 2)) ^ 2 * f + Polynomial.C 2 * Polynomial.C ε * (f ^ ((p - 1) / 2) * f) +
              Polynomial.C ε ^ 2 * f := by
          simp only [map_ofNat]; ring
        rw [h1, hfk_eq, ← pow_succ, ← map_mul, ← map_pow]
      have hsub : (Polynomial.X ^ p + Polynomial.X : F[X]) * (Polynomial.X ^ p - Polynomial.X) ^ 2 =
          Polynomial.X ^ (3 * p) - Polynomial.X ^ (2 * p + 1) -
            Polynomial.X ^ (p + 2) + Polynomial.X ^ 3 := by
        have h3p : (Polynomial.X : F[X]) ^ (3 * p) = Polynomial.X ^ p * Polynomial.X ^ p * Polynomial.X ^ p := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        have h2p1 : (Polynomial.X : F[X]) ^ (2 * p + 1) = Polynomial.X ^ p * Polynomial.X ^ p * Polynomial.X := by
          rw [← pow_add, ← pow_succ]; congr 1; omega
        have hp2 : (Polynomial.X : F[X]) ^ (p + 2) = Polynomial.X ^ p * Polynomial.X ^ 2 := pow_add _ _ _
        rw [h3p, h2p1, hp2]; ring
      simp only [N]
      rw [hsq, hf_pow_p, hsub]
      simp only [f, map_add, map_sub, map_mul, map_one, map_pow]
      ring
    rw [hN_expand, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow (2 * p + 1)
    · rw [Polynomial.natDegree_X_pow]
      have hd1 : (Polynomial.C (2 * ε) * f ^ ((p - 1) / 2 + 1)).natDegree < 2 * p + 1 := by
        have hp_le : (f ^ ((p - 1) / 2 + 1)).natDegree ≤ ((p - 1) / 2 + 1) * f.natDegree :=
          Polynomial.natDegree_pow_le
        have hm_le := Polynomial.natDegree_mul_le (p := Polynomial.C (2 * ε))
          (q := f ^ ((p - 1) / 2 + 1))
        rw [Polynomial.natDegree_C] at hm_le
        rw [hf_deg] at hp_le
        omega
      have hd2 : (Polynomial.X ^ (p + 2) : F[X]).natDegree < 2 * p + 1 := by
        rw [Polynomial.natDegree_X_pow]; omega
      have hd3 : (Polynomial.C (ε ^ 2 - 1) * Polynomial.X ^ 3).natDegree < 2 * p + 1 :=
        (Polynomial.natDegree_mul_le).trans_lt (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; omega)
      have hd4 : (Polynomial.C A * Polynomial.X ^ p).natDegree < 2 * p + 1 :=
        (Polynomial.natDegree_mul_le).trans_lt (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; omega)
      have hd5 : (Polynomial.C (ε ^ 2 * A) * Polynomial.X).natDegree < 2 * p + 1 :=
        (Polynomial.natDegree_mul_le).trans_lt (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X]; omega)
      have hd6 : (Polynomial.C (B + ε ^ 2 * B) : F[X]).natDegree < 2 * p + 1 := by
        rw [Polynomial.natDegree_C]; omega
      refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ hd6)
      refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ hd5)
      refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ hd4)
      refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ hd3)
      exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt hd1 hd2)
  have hXp_prod : (Polynomial.X ^ p - Polynomial.X : F[X]) =
      ∏ α : F, (Polynomial.X - Polynomial.C α) := by
    have hroots : (Polynomial.X ^ p - Polynomial.X : F[X]).roots = Finset.univ.val := by
      rw [← hcard]; exact FiniteField.roots_X_pow_card_sub_X F
    have hmonic : (Polynomial.X ^ p - Polynomial.X : F[X]).Monic := by
      have hlt : (Polynomial.X : F[X]).natDegree < (Polynomial.X ^ p : F[X]).natDegree := by
        simp; omega
      exact (Polynomial.monic_X_pow p).sub_of_left (Polynomial.degree_lt_degree hlt)
    have hcard_roots : (Polynomial.X ^ p - Polynomial.X : F[X]).roots.card =
        (Polynomial.X ^ p - Polynomial.X : F[X]).natDegree := by
      rw [hroots, Finset.card_val, Finset.card_univ, hcard,
        FiniteField.X_pow_card_sub_X_natDegree_eq F (by omega)]
    have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic hcard_roots
    rw [hroots] at hprod
    exact hprod.symm
  let g : F[X] := ∏ α : F, (Polynomial.X - Polynomial.C α) ^ m α
  let h : F[X] := ∏ α : F, (Polynomial.X - Polynomial.C α) ^ (2 - m α)
  have hm_le : ∀ α : F, m α ≤ 2 := fun α ↦ by
    simp only [m]; split_ifs <;> omega
  have hD_eq : D = g * h := by
    simp only [D, g, h, hXp_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun α _ ↦ ?_
    rw [← pow_add, Nat.add_sub_of_le (hm_le α)]
  have hlin_cop : ∀ α β : F, α ≠ β →
      IsCoprime (Polynomial.X - Polynomial.C α) (Polynomial.X - Polynomial.C β) := by
    intro α β hne
    refine ⟨Polynomial.C ((β - α)⁻¹), -Polynomial.C ((β - α)⁻¹), ?_⟩
    have hsub : β - α ≠ 0 := sub_ne_zero.mpr hne.symm
    calc Polynomial.C (β - α)⁻¹ * (Polynomial.X - Polynomial.C α) +
          -Polynomial.C (β - α)⁻¹ * (Polynomial.X - Polynomial.C β)
        = Polynomial.C (β - α)⁻¹ * Polynomial.C (β - α) := by simp only [map_sub]; ring
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hsub, map_one]
  have hpow_dvd_D : ∀ α : F, (Polynomial.X - Polynomial.C α) ^ 2 ∣ D := fun α ↦ by
    rw [hD_eq]
    have hd1 : (Polynomial.X - Polynomial.C α) ^ m α ∣ g :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ α)
    have hd2 : (Polynomial.X - Polynomial.C α) ^ (2 - m α) ∣ h :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ α)
    have hmul := mul_dvd_mul hd1 hd2
    rwa [← pow_add, Nat.add_sub_of_le (hm_le α)] at hmul
  have hg_dvd_N : g ∣ N := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro α _ β _ hne
      exact (hlin_cop α β hne).pow
    · intro α _
      have hdD : (Polynomial.X - Polynomial.C α) ^ m α ∣
          (Polynomial.X ^ p + Polynomial.X) * (Polynomial.X ^ p - Polynomial.X) ^ 2 :=
        dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ (hm_le α)) (hpow_dvd_D α)) _
      refine dvd_sub ?_ hdD
      simp only [m]
      split_ifs with h0 h1
      · rw [pow_one]
        exact dvd_mul_of_dvd_right (Polynomial.dvd_iff_isRoot.mpr h0) _
      · have hroot : Polynomial.IsRoot (f ^ ((p - 1) / 2) + Polynomial.C ε) α := by
          simp [Polynomial.IsRoot, h1]
        exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (Polynomial.dvd_iff_isRoot.mpr hroot) 2) _
      · simp
  obtain ⟨q, hNq⟩ := hg_dvd_N
  have hcop_qh : IsCoprime q h := by
    refine IsCoprime.prod_right fun α _ ↦ ?_
    by_cases hm2 : 2 - m α = 0
    · rw [hm2, pow_zero]
      exact isCoprime_one_right
    · refine IsCoprime.pow_right ?_
      have hlin_irred : Irreducible (Polynomial.X - Polynomial.C α) :=
        Polynomial.irreducible_X_sub_C α
      refine (hlin_irred.coprime_iff_not_dvd.mpr ?_).symm
      intro hdq
      have hpow_dvd : (Polynomial.X - Polynomial.C α) ^ (m α + 1) ∣ N := by
        rw [hNq, pow_succ]
        exact mul_dvd_mul (Finset.dvd_prod_of_mem _ (Finset.mem_univ α)) hdq
      by_cases hfα : f.eval α = 0
      · have hm1 : m α = 1 := by simp [m, hfα]
        rw [hm1] at hpow_dvd
        have hd_term1 : (Polynomial.X - Polynomial.C α) ^ 2 ∣
            (f ^ ((p - 1) / 2) + Polynomial.C ε) ^ 2 * f := by
          have hdD : (Polynomial.X - Polynomial.C α) ^ 2 ∣
              (Polynomial.X ^ p + Polynomial.X) * (Polynomial.X ^ p - Polynomial.X) ^ 2 :=
            dvd_mul_of_dvd_right (hpow_dvd_D α) _
          have : (f ^ ((p - 1) / 2) + Polynomial.C ε) ^ 2 * f =
              N + (Polynomial.X ^ p + Polynomial.X) * (Polynomial.X ^ p - Polynomial.X) ^ 2 := by
            simp only [N]; ring
          rw [this]
          exact dvd_add hpow_dvd hdD
        have hnotdvd_sq : ¬ (Polynomial.X - Polynomial.C α) ∣
            (f ^ ((p - 1) / 2) + Polynomial.C ε) ^ 2 := by
          intro hdiv
          have hev := Polynomial.dvd_iff_isRoot.mp hdiv
          simp only [Polynomial.IsRoot, Polynomial.eval_pow, Polynomial.eval_add,
            Polynomial.eval_C, hfα, zero_pow (show (p - 1) / 2 ≠ 0 by omega), zero_add] at hev
          have hε_ne : ε ≠ 0 := hε.elim (fun h ↦ h ▸ one_ne_zero) (fun h ↦ h ▸ neg_ne_zero.mpr one_ne_zero)
          exact pow_ne_zero 2 hε_ne hev
        have hcop_sq : IsCoprime ((Polynomial.X - Polynomial.C α) ^ 2)
            ((f ^ ((p - 1) / 2) + Polynomial.C ε) ^ 2) :=
          (hlin_irred.coprime_iff_not_dvd.mpr hnotdvd_sq).pow_left
        have hsq_dvd_f : (Polynomial.X - Polynomial.C α) ^ 2 ∣ f :=
          hcop_sq.dvd_of_dvd_mul_left hd_term1
        obtain ⟨r, hr⟩ := hsq_dvd_f
        have hd_deriv : (Polynomial.X - Polynomial.C α) ∣ Polynomial.derivative f := by
          rw [hr, Polynomial.derivative_mul, Polynomial.derivative_pow,
            Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero]
          refine dvd_add ?_ (dvd_mul_of_dvd_left (dvd_pow_self _ (by norm_num)) _)
          simp only [Nat.cast_ofNat, mul_one]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ (by norm_num)) _) _
        have hderiv_eq : Polynomial.derivative f = Polynomial.C 3 * Polynomial.X ^ 2 + Polynomial.C A := by
          simp only [f, Polynomial.derivative_add, Polynomial.derivative_pow,
            Polynomial.derivative_mul, Polynomial.derivative_X, Polynomial.derivative_C,
            Nat.cast_ofNat, mul_one, zero_mul, add_zero, zero_add]
        rw [hderiv_eq] at hd_deriv
        exact hlin_irred.not_isUnit ((bezout_cubic hdisc).1.isUnit_of_dvd'
          (Polynomial.dvd_iff_isRoot.mpr hfα) hd_deriv)
      · have hval_ne : (f.eval α) ^ ((p - 1) / 2) + ε ≠ 0 := by
          intro h0
          have : m α = 2 := by simp [m, hfα, h0]
          omega
        have hm0 : m α = 0 := by simp [m, hfα, hval_ne]
        rw [hm0, zero_add, pow_one] at hpow_dvd
        have hroot := Polynomial.dvd_iff_isRoot.mp hpow_dvd
        have hαp : α ^ p = α := by rw [← hcard]; exact FiniteField.pow_card α
        simp only [Polynomial.IsRoot, N, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
          hαp, sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero] at hroot
        exact (mul_ne_zero (pow_ne_zero 2 hval_ne) hfα) hroot
  have hg_monic : g.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun α _ ↦ (Polynomial.monic_X_sub_C α).pow (m α)
  have hh_monic : h.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun α _ ↦ (Polynomial.monic_X_sub_C α).pow (2 - m α)
  have hg_ne : g ≠ 0 := hg_monic.ne_zero
  have hh_ne : h ≠ 0 := hh_monic.ne_zero
  have hg_deg : g.natDegree = ∑ α : F, m α := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun α _ ↦ (Polynomial.monic_X_sub_C α).pow (m α)]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hh_deg : h.natDegree = 2 * p - ∑ α : F, m α := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun α _ ↦ (Polynomial.monic_X_sub_C α).pow (2 - m α)]
    have hsum : ∑ α : F, ((Polynomial.X - Polynomial.C α) ^ (2 - m α)).natDegree =
        ∑ α : F, (2 - m α) := by
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    rw [hsum]
    have hadd : (∑ α : F, (2 - m α)) + (∑ α : F, m α) = 2 * p := by
      rw [← Finset.sum_add_distrib]
      calc ∑ α : F, (2 - m α + m α) = ∑ _α : F, 2 :=
            Finset.sum_congr rfl fun α _ ↦ Nat.sub_add_cancel (hm_le α)
        _ = 2 * p := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcard, mul_comm]
    omega
  have hN_ne : N ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hN_deg; omega
  have hq_ne : q ≠ 0 := fun h0 ↦ hN_ne (by simp [hNq, h0])
  have hq_deg : q.natDegree = 2 * p + 1 - ∑ α : F, m α := by
    have := congr_arg Polynomial.natDegree hNq
    rw [Polynomial.natDegree_mul hg_ne hq_ne, hN_deg, hg_deg] at this
    omega
  have hfrac_eq : algebraMap F[X] (RatFunc F) N / algebraMap F[X] (RatFunc F) D =
      algebraMap F[X] (RatFunc F) q / algebraMap F[X] (RatFunc F) h := by
    rw [hNq, hD_eq, map_mul, map_mul]
    have hg_rf : algebraMap F[X] (RatFunc F) g ≠ 0 := RatFunc.algebraMap_ne_zero hg_ne
    exact mul_div_mul_left _ _ hg_rf
  rw [hfrac_eq, ratDeg_div_eq_of_isCoprime hh_ne hcop_qh, hq_deg, hh_deg]
  omega

private lemma short_weierstrass_point_count {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hcardF : Fintype.card F = p) (h2 : (2 : F) ≠ 0)
    (A B : F) :
    let f : F[X] := Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B
    let m_pos : F → ℕ := fun α ↦
      if f.eval α = 0 then 1
      else if (f.eval α) ^ ((p - 1) / 2) + (-1 : F) = 0 then 2 else 0
    let m_neg : F → ℕ := fun α ↦
      if f.eval α = 0 then 1
      else if (f.eval α) ^ ((p - 1) / 2) + (1 : F) = 0 then 2 else 0
    let N_aff : ℕ := Nat.card {q : F × F // q.2 ^ 2 = q.1 ^ 3 + A * q.1 + B}
    N_aff = ∑ α : F, m_pos α ∧ ∑ α : F, m_neg α = 2 * p - N_aff ∧ N_aff ≤ 2 * p := by
  intro f m_pos m_neg N_aff
  have : CharP F p := charP_of_card_eq_prime hp hcardF
  have hring_ne2 : ringChar F ≠ 2 := by
    rw [CharP.ringChar_of_prime_eq_zero hp (CharP.cast_eq_zero F p)]; omega
  have hpow_pm1 : ∀ c : F, c ≠ 0 → c ^ ((p - 1) / 2) = 1 ∨ c ^ ((p - 1) / 2) = -1 := by
    intro c hc
    have hsq : (c ^ ((p - 1) / 2)) ^ 2 = 1 := by
      have h2k : 2 * ((p - 1) / 2) = p - 1 := by
        obtain ⟨t, ht⟩ := hp.odd_of_ne_two (by omega)
        omega
      rw [← pow_mul, mul_comm ((p - 1) / 2) 2, h2k, ← hcardF]
      exact FiniteField.pow_card_sub_one_eq_one c hc
    exact sq_eq_one_iff.mp hsq
  have hsq_iff : ∀ c : F, c ≠ 0 → (IsSquare c ↔ c ^ ((p - 1) / 2) = 1) := by
    intro c hc
    have h := FiniteField.isSquare_iff hring_ne2 hc
    have hdiv : p / 2 = (p - 1) / 2 := by
      obtain ⟨t, ht⟩ := hp.odd_of_ne_two (by omega)
      omega
    rwa [hcardF, hdiv] at h
  have hm_sum_2 : ∀ α : F, m_pos α + m_neg α = 2 := by
    intro α
    simp only [m_pos, m_neg]
    by_cases h0 : f.eval α = 0
    · simp [h0]
    · rcases hpow_pm1 (f.eval α) h0 with h1 | hm1
      · have hne2 : (1 : F) + 1 ≠ 0 := by rwa [one_add_one_eq_two]
        simp [h0, h1, hne2]
      · have hne2 : (-1 : F) + -1 ≠ 0 := by
          intro heq
          exact h2 (by linear_combination -heq)
        simp [h0, hm1, hne2]
  have hN_aff_eq : N_aff = ∑ α : F, m_pos α := by
    rw [show N_aff = Fintype.card {q : F × F // q.2 ^ 2 = q.1 ^ 3 + A * q.1 + B} from
      Nat.card_eq_fintype_card]
    have h1 : Fintype.card {q : F × F // q.2 ^ 2 = q.1 ^ 3 + A * q.1 + B} =
        (Finset.univ.filter fun q : F × F ↦ q.2 ^ 2 = q.1 ^ 3 + A * q.1 + B).card :=
      Fintype.card_subtype _
    rw [h1, Finset.card_eq_sum_ones]
    let emb : F → F ↪ F × F := fun x ↦ ⟨fun y ↦ (x, y), fun _ _ h ↦ congr_arg Prod.snd h⟩
    have h2' : (Finset.univ.filter fun q : F × F ↦ q.2 ^ 2 = q.1 ^ 3 + A * q.1 + B) =
        Finset.univ.biUnion fun x : F ↦
          (Finset.univ.filter fun y : F ↦ y ^ 2 = f.eval x).map (emb x) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map]
      constructor
      · intro h
        refine ⟨x, y, ?_, rfl⟩
        simpa [f, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C] using h
      · rintro ⟨a, b, h, hab⟩
        have ha : a = x := congr_arg Prod.fst hab
        have hb : b = y := congr_arg Prod.snd hab
        rw [← ha, ← hb]
        simpa [f, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C] using h
    rw [h2', Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.sum_map, Finset.sum_const, smul_eq_mul, mul_one]
      simp only [m_pos]
      by_cases h0 : f.eval α = 0
      · rw [if_pos h0]
        have hset : (Finset.univ.filter fun y : F ↦ y ^ 2 = f.eval α) = {0} := by
          ext y; simp [h0]
        rw [hset, Finset.card_singleton]
      · rw [if_neg h0]
        by_cases hsq : IsSquare (f.eval α)
        · have hp1 : (f.eval α) ^ ((p - 1) / 2) = 1 := (hsq_iff _ h0).mp hsq
          rw [if_pos (by rw [hp1, add_neg_cancel])]
          obtain ⟨r, hr⟩ := hsq
          have hr_sq : r ^ 2 = f.eval α := by rw [sq, hr]
          have hr_ne : r ≠ 0 := fun h ↦ h0 (by rw [← hr_sq, h, zero_pow (by norm_num)])
          have hr_ne_neg : r ≠ -r := fun h ↦ h2 (by
            have : (2 : F) * r = 0 := by linear_combination h
            exact (mul_eq_zero.mp this).resolve_right hr_ne)
          have hset : (Finset.univ.filter fun y : F ↦ y ^ 2 = f.eval α) = {r, -r} := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, ← hr_sq, sq_eq_sq_iff_eq_or_eq_neg]
          rw [hset, Finset.card_pair hr_ne_neg]
        · have hne1 : (f.eval α) ^ ((p - 1) / 2) ≠ 1 := fun h ↦ hsq ((hsq_iff _ h0).mpr h)
          have hm1 : (f.eval α) ^ ((p - 1) / 2) = -1 := (hpow_pm1 _ h0).resolve_left hne1
          have hne0 : (f.eval α) ^ ((p - 1) / 2) + -1 ≠ 0 := by
            rw [hm1]; intro h; exact h2 (by linear_combination -h)
          rw [if_neg hne0]
          have hset : (Finset.univ.filter fun y : F ↦ y ^ 2 = f.eval α) = ∅ := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            intro hy
            exact hsq ⟨y, by rw [← sq, hy]⟩
          rw [hset, Finset.card_empty]
    · intro x₁ _ x₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro ⟨x, y⟩ h1 h2
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      obtain ⟨_, _, hb₁⟩ := h1
      obtain ⟨_, _, hb₂⟩ := h2
      exact hne ((congr_arg Prod.fst hb₁).trans (congr_arg Prod.fst hb₂).symm)
  have htot : (∑ α : F, m_pos α) + (∑ α : F, m_neg α) = 2 * p := by
    rw [← Finset.sum_add_distrib]
    calc ∑ α : F, (m_pos α + m_neg α) = ∑ _α : F, 2 := Finset.sum_congr rfl fun α _ ↦ hm_sum_2 α
      _ = 2 * p := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcardF, mul_comm]
  exact ⟨hN_aff_eq, by omega, by omega⟩

private lemma manin_generic_step {F : Type*} [Field F] {A B : F}
    (h2 : (2 : F) ≠ 0) (hdisc : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    {r s : RatFunc F}
    (hrX : r ≠ algebraMap F[X] (RatFunc F) Polynomial.X)
    (hs2f : s ^ 2 * algebraMap F[X] (RatFunc F)
        (Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B) =
      r ^ 3 + algebraMap F[X] (RatFunc F) (Polynomial.C A) * r +
        algebraMap F[X] (RatFunc F) (Polynomial.C B)) :
    let X_L : RatFunc F := algebraMap F[X] (RatFunc F) Polynomial.X
    let f_L : RatFunc F := algebraMap F[X] (RatFunc F)
      (Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B)
    let r₁ : RatFunc F := ((s - 1) / (r - X_L)) ^ 2 * f_L - r - X_L
    let r₂ : RatFunc F := ((s + 1) / (r - X_L)) ^ 2 * f_L - r - X_L
    ratDeg r₁ + ratDeg r₂ = 2 * ratDeg r + 2 := by
  intro X_L f_L r₁ r₂
  let C_L : F → RatFunc F := fun c ↦ algebraMap F[X] (RatFunc F) (Polynomial.C c)
  have hfL_eval : f_L = X_L ^ 3 + C_L A * X_L + C_L B := by
    simp only [f_L, X_L, C_L, map_add, map_mul, map_pow]
  let u := r.num; let v := r.denom
  have hv : v ≠ 0 := RatFunc.denom_ne_zero r
  have hcop : IsCoprime u v := RatFunc.isCoprime_num_denom r
  let P₀ : F[X] := (u - Polynomial.X * v) ^ 2
  let P₁ : F[X] := Polynomial.C 2 *
    (u * Polynomial.X * (u + Polynomial.X * v) +
      Polynomial.C A * v * (u + Polynomial.X * v) + Polynomial.C (2 * B) * v ^ 2)
  let P₂ : F[X] := (u * Polynomial.X - Polynomial.C A * v) ^ 2 -
    Polynomial.C (4 * B) * v * (u + Polynomial.X * v)
  have huv_ne : u - Polynomial.X * v ≠ 0 := by
    intro h0
    apply hrX
    have h1 : algebraMap F[X] (RatFunc F) u = X_L * algebraMap F[X] (RatFunc F) v := by
      have := congr_arg (algebraMap F[X] (RatFunc F)) (sub_eq_zero.mp h0)
      rw [map_mul] at this
      exact this
    rw [← RatFunc.num_div_denom r]
    change algebraMap F[X] (RatFunc F) u / algebraMap F[X] (RatFunc F) v = X_L
    rw [h1, mul_div_cancel_right₀ _ (RatFunc.algebraMap_ne_zero hv)]
  have hP₀_ne : P₀ ≠ 0 := pow_ne_zero 2 huv_ne
  have hr_ne_X : r - X_L ≠ 0 := sub_ne_zero.mpr hrX
  have hvL : algebraMap F[X] (RatFunc F) v ≠ 0 := RatFunc.algebraMap_ne_zero hv
  have hden2 : algebraMap F[X] (RatFunc F) u - X_L * algebraMap F[X] (RatFunc F) v ≠ 0 := by
    intro h0
    exact huv_ne (RatFunc.algebraMap_injective F (by rw [map_sub, map_mul, map_zero]; exact h0))
  have hr_eq : r = algebraMap F[X] (RatFunc F) u / algebraMap F[X] (RatFunc F) v :=
    (RatFunc.num_div_denom r).symm
  have hP₀_m : algebraMap F[X] (RatFunc F) P₀ =
      (algebraMap F[X] (RatFunc F) u - X_L * algebraMap F[X] (RatFunc F) v) ^ 2 := by
    simp only [P₀, X_L, map_pow, map_sub, map_mul]
  have hsum_id : r₁ + r₂ = algebraMap F[X] (RatFunc F) P₁ / algebraMap F[X] (RatFunc F) P₀ := by
    have h1 : r₁ + r₂ = 2 * (r * X_L * (r + X_L) + C_L A * (r + X_L) + 2 * C_L B) / (r - X_L) ^ 2 := by
      simp only [r₁, r₂]
      field_simp [hr_ne_X]
      linear_combination 2 * (hs2f + hfL_eval)
    rw [h1, hr_eq]
    have hP₁_m : algebraMap F[X] (RatFunc F) P₁ = 2 *
        (algebraMap F[X] (RatFunc F) u * X_L *
            (algebraMap F[X] (RatFunc F) u + X_L * algebraMap F[X] (RatFunc F) v) +
          C_L A * algebraMap F[X] (RatFunc F) v *
            (algebraMap F[X] (RatFunc F) u + X_L * algebraMap F[X] (RatFunc F) v) +
          (2 * C_L B) * algebraMap F[X] (RatFunc F) v ^ 2) := by
      simp only [P₁, X_L, C_L, map_mul, map_add, map_pow, map_ofNat]
    rw [hP₀_m, hP₁_m]
    field_simp [hvL, hden2]
  have hprod_id : r₁ * r₂ = algebraMap F[X] (RatFunc F) P₂ / algebraMap F[X] (RatFunc F) P₀ := by
    have hr1 : r₁ = ((s - 1) ^ 2 * f_L - (r + X_L) * (r - X_L) ^ 2) / (r - X_L) ^ 2 := by
      simp only [r₁]; field_simp [hr_ne_X]; ring
    have hr2 : r₂ = ((s + 1) ^ 2 * f_L - (r + X_L) * (r - X_L) ^ 2) / (r - X_L) ^ 2 := by
      simp only [r₂]; field_simp [hr_ne_X]; ring
    have h2' : r₁ * r₂ = ((r * X_L - C_L A) ^ 2 - 4 * C_L B * (r + X_L)) / (r - X_L) ^ 2 := by
      rw [hr1, hr2, div_mul_div_comm]
      have hnum : ((s - 1) ^ 2 * f_L - (r + X_L) * (r - X_L) ^ 2) *
          ((s + 1) ^ 2 * f_L - (r + X_L) * (r - X_L) ^ 2) =
          (r - X_L) ^ 2 * ((r * X_L - C_L A) ^ 2 - 4 * C_L B * (r + X_L)) := by
        have hstep : ((s - 1) ^ 2 * f_L - (r + X_L) * (r - X_L) ^ 2) *
            ((s + 1) ^ 2 * f_L - (r + X_L) * (r - X_L) ^ 2) =
            ((s ^ 2 * f_L + f_L) - (r + X_L) * (r - X_L) ^ 2) ^ 2 -
              4 * (s ^ 2 * f_L) * f_L := by ring
        rw [hstep, hs2f, hfL_eval]
        ring
      rw [hnum, mul_div_mul_left _ _ (pow_ne_zero 2 hr_ne_X)]
    rw [h2', hr_eq]
    have hP₂_m : algebraMap F[X] (RatFunc F) P₂ =
        (algebraMap F[X] (RatFunc F) u * X_L - C_L A * algebraMap F[X] (RatFunc F) v) ^ 2 -
          (4 * C_L B) * algebraMap F[X] (RatFunc F) v *
            (algebraMap F[X] (RatFunc F) u + X_L * algebraMap F[X] (RatFunc F) v) := by
      simp only [P₂, X_L, C_L, map_sub, map_add, map_mul, map_pow, map_ofNat]
    rw [hP₀_m, hP₂_m]
    field_simp [hvL, hden2]
  have ⟨hnc, hmax⟩ := manin_poly_step h2 hdisc hv hcop
  rw [sum_prod_ratDeg_eq hP₀_ne hsum_id hprod_id hnc, hmax]
  rfl

private lemma manin_quadratic_solve {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {a_p : ℤ} {d : ℤ → ℕ}
    (hd0 : (d 0 : ℤ) = (p : ℤ))
    (hd1 : (d 1 : ℤ) = 1 + a_p + (p : ℤ))
    (hdm1 : (d (-1) : ℤ) = 1 - a_p + (p : ℤ))
    (hrec : ∀ n : ℤ, d (n + 1) + d (n - 1) = 2 * d n + 2) :
    a_p ^ 2 ≤ 4 * (p : ℤ) := by
  have hrecZ : ∀ n : ℤ, (d (n + 1) : ℤ) + (d (n - 1) : ℤ) = 2 * (d n : ℤ) + 2 := fun n ↦ by
    exact_mod_cast hrec n
  have hpos : ∀ k : ℕ, (d (k : ℤ) : ℤ) = (k : ℤ) ^ 2 + a_p * (k : ℤ) + (p : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      match k with
      | 0 => simpa using hd0
      | 1 => simpa using hd1
      | m + 2 =>
        have hr := hrecZ (m + 1 : ℤ)
        have h1 := ih (m + 1) (by omega)
        have h0 := ih m (by omega)
        push_cast at hr h1 h0 ⊢
        have hsub : ((m : ℤ) + 1 - 1) = (m : ℤ) := by ring
        have hadd : ((m : ℤ) + 1 + 1) = (m : ℤ) + 2 := by ring
        rw [hsub, hadd] at hr
        linarith
  have hneg : ∀ k : ℕ, (d (-(k : ℤ)) : ℤ) = (-(k : ℤ)) ^ 2 + a_p * (-(k : ℤ)) + (p : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      match k with
      | 0 => simpa using hd0
      | 1 =>
        simp only [Nat.cast_one]
        linarith [hdm1]
      | m + 2 =>
        have hr := hrecZ (-(m + 1 : ℤ))
        have h1 := ih (m + 1) (by omega)
        have h0 := ih m (by omega)
        push_cast at hr h1 h0 ⊢
        have hadd : (-(m : ℤ) - 1 + 1) = -(m : ℤ) := by ring
        have hsub : (-(m : ℤ) - 1 - 1) = -((m : ℤ) + 2) := by ring
        have heq1 : -((m : ℤ) + 1) = -(m : ℤ) - 1 := by ring
        rw [heq1] at hr h1
        rw [hadd, hsub] at hr
        linarith
  have hnonneg : ∀ n : ℤ, 0 ≤ n ^ 2 + a_p * n + (p : ℤ) := by
    intro n
    have hq : (d n : ℤ) = n ^ 2 + a_p * n + (p : ℤ) := by
      rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
      · exact hpos k
      · exact hneg k
    rw [← hq]
    exact Nat.cast_nonneg _
  rcases Int.even_or_odd a_p with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hval := hnonneg (-k)
    rw [hk] at hval ⊢
    nlinarith
  · have hval := hnonneg (-k)
    rw [hk] at hval ⊢
    have hle : k * (k + 1) ≤ (p : ℤ) := by nlinarith
    have hne : k * (k + 1) ≠ (p : ℤ) := by
      intro heq
      have heven : Even (k * (k + 1)) := by
        rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
        · exact ⟨m * (k + 1), by rw [hm]; ring⟩
        · exact ⟨k * (m + 1), by rw [hm]; ring⟩
      rw [heq] at heven
      obtain ⟨m, hm⟩ := heven
      obtain ⟨r, hr⟩ := hp.odd_of_ne_two (by omega)
      omega
    have hlt : k * (k + 1) + 1 ≤ (p : ℤ) := by omega
    nlinarith

private lemma irred_X_sq_sub_cubic {F : Type*} [Field F] (A B : F) :
    let f : F[X] := Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B
    let f_L : RatFunc F := algebraMap F[X] (RatFunc F) f
    Irreducible (Polynomial.X ^ 2 - Polynomial.C f_L : (RatFunc F)[X]) := by
  intro f f_L
  let Qpoly : (RatFunc F)[X] := Polynomial.X ^ 2 - Polynomial.C f_L
  have hf_deg : f.natDegree = 3 := by
    have h1 : (Polynomial.X ^ 3 : F[X]).natDegree = 3 := Polynomial.natDegree_X_pow 3
    have h2' : (Polynomial.C A * Polynomial.X + Polynomial.C B).natDegree < 3 := by
      refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · exact (Polynomial.natDegree_mul_le).trans_lt (by simp)
      · simp
    have hf_eq : f = Polynomial.X ^ 3 + (Polynomial.C A * Polynomial.X + Polynomial.C B) := by
      simp only [f]; ring
    rw [hf_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt (h1.symm ▸ h2'), h1]
  have hf_ne : f ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hf_deg; omega
  have hf_not_sq : ∀ r : RatFunc F, r ^ 2 ≠ f_L := by
    intro r hr
    have hr_eq : (algebraMap F[X] (RatFunc F) r.num / algebraMap F[X] (RatFunc F) r.denom) ^ 2 = f_L := by
      rwa [RatFunc.num_div_denom]
    have hd_ne : r.denom ≠ 0 := RatFunc.denom_ne_zero r
    have hd_map : algebraMap F[X] (RatFunc F) r.denom ≠ 0 := RatFunc.algebraMap_ne_zero hd_ne
    have hpoly : r.num ^ 2 = f * r.denom ^ 2 := by
      apply RatFunc.algebraMap_injective F
      rw [map_pow, map_mul, map_pow]
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hd_map)] at hr_eq
      exact hr_eq
    have hnum_ne : r.num ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by norm_num)] at hpoly
      exact (mul_ne_zero hf_ne (pow_ne_zero 2 hd_ne)) hpoly.symm
    have hdeg := congr_arg Polynomial.natDegree hpoly
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul hf_ne (pow_ne_zero 2 hd_ne),
      Polynomial.natDegree_pow, hf_deg] at hdeg
    omega
  have hQ_monic : Qpoly.Monic := by
    have hlt : (Polynomial.C f_L).natDegree < (Polynomial.X ^ 2 : (RatFunc F)[X]).natDegree := by simp
    exact (Polynomial.monic_X_pow 2).sub_of_left (Polynomial.degree_lt_degree hlt)
  have hQ_deg : Qpoly.natDegree = 2 := by
    have hlt : (Polynomial.C f_L).natDegree < (Polynomial.X ^ 2 : (RatFunc F)[X]).natDegree := by simp
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  refine ⟨fun hu ↦ by have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu; rw [hQ_deg] at h0; omega, ?_⟩
  intro a b hab
  have hQ_ab : Qpoly = a * b := hab
  by_contra hneither
  have hna : ¬ IsUnit a := fun ha ↦ hneither (Or.inl ha)
  have hnb : ¬ IsUnit b := fun hb ↦ hneither (Or.inr hb)
  have ha0 : a ≠ 0 := fun h0 ↦ hQ_monic.ne_zero (by rw [hQ_ab, h0, zero_mul])
  have hb0 : b ≠ 0 := fun h0 ↦ hQ_monic.ne_zero (by rw [hQ_ab, h0, mul_zero])
  have ha_pos : 0 < a.natDegree := by
    by_contra! ha0'
    have : a.natDegree = 0 := Nat.eq_zero_of_le_zero ha0'
    exact hna (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree ha0, this]; rfl))
  have hb_pos : 0 < b.natDegree := by
    by_contra! hb0'
    have : b.natDegree = 0 := Nat.eq_zero_of_le_zero hb0'
    exact hnb (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree hb0, this]; rfl))
  have hsum_deg : a.natDegree + b.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hQ_ab, hQ_deg]
  have ha1 : a.natDegree = 1 := by omega
  obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one
    (by rw [Polynomial.degree_eq_natDegree ha0, ha1]; rfl)
  have hQr : Qpoly.eval r = 0 := by rw [hQ_ab, Polynomial.eval_mul, hr, zero_mul]
  have hQr' : r ^ 2 - f_L = 0 := by
    simpa [Qpoly] using hQr
  exact hf_not_sq r (sub_eq_zero.mp hQr')

private lemma manin_double_ratDeg {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) {A B : F} (hdisc : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    let f : F[X] := Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B
    let g2 : F[X] := (Polynomial.X ^ 2 - Polynomial.C A) ^ 2 - Polynomial.C (8 * B) * Polynomial.X
    ratDeg (algebraMap F[X] (RatFunc F) g2 / algebraMap F[X] (RatFunc F) (Polynomial.C 4 * f)) = 4 := by
  intro f g2
  have hf_deg : f.natDegree = 3 := by
    have h1 : (Polynomial.X ^ 3 : F[X]).natDegree = 3 := Polynomial.natDegree_X_pow 3
    have h2' : (Polynomial.C A * Polynomial.X + Polynomial.C B).natDegree < 3 := by
      refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · exact (Polynomial.natDegree_mul_le).trans_lt (by simp)
      · simp
    have hf_eq : f = Polynomial.X ^ 3 + (Polynomial.C A * Polynomial.X + Polynomial.C B) := by
      simp only [f]; ring
    rw [hf_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt (h1.symm ▸ h2'), h1]
  have hf_ne : f ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hf_deg; omega
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have h4f_ne : Polynomial.C 4 * f ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr h4) hf_ne
  have hcop_g2 : IsCoprime g2 (Polynomial.C 4 * f) :=
    IsCoprime.mul_right
      ⟨0, Polynomial.C (4 : F)⁻¹, by rw [zero_mul, zero_add, ← map_mul, inv_mul_cancel₀ h4, map_one]⟩
      (bezout_cubic hdisc).2.symm
  have hg2_deg : g2.natDegree = 4 := by
    have hsq : ((Polynomial.X ^ 2 - Polynomial.C A) ^ 2 : F[X]).natDegree = 4 := by
      have hlt : (Polynomial.C A).natDegree < (Polynomial.X ^ 2 : F[X]).natDegree := by simp
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt,
        Polynomial.natDegree_X_pow]
    have hlt2 : (Polynomial.C (8 * B) * Polynomial.X).natDegree <
        ((Polynomial.X ^ 2 - Polynomial.C A) ^ 2).natDegree :=
      (Polynomial.natDegree_mul_le).trans_lt
        (by rw [hsq, Polynomial.natDegree_C, Polynomial.natDegree_X]; omega)
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt2, hsq]
  rw [ratDeg_div_eq_of_isCoprime h4f_ne hcop_g2, hg2_deg, Polynomial.natDegree_C_mul h4, hf_deg]
  norm_num

private lemma map_frob_num {F : Type*} [Field F] {K : Type*} [Field K]
    (φ : F[X] →+* K) (f : F[X]) (p : ℕ) (c : F) :
    φ ((f ^ ((p - 1) / 2) + Polynomial.C c) ^ 2 * f -
        (Polynomial.X ^ p + Polynomial.X) * (Polynomial.X ^ p - Polynomial.X) ^ 2) =
      (φ f ^ ((p - 1) / 2) + φ (Polynomial.C c)) ^ 2 * φ f -
        (φ Polynomial.X ^ p + φ Polynomial.X) * (φ Polynomial.X ^ p - φ Polynomial.X) ^ 2 := by
  simp only [map_sub, map_mul, map_pow, map_add]

private lemma map_frob_den {F : Type*} [Field F] {K : Type*} [Field K]
    (φ : F[X] →+* K) (p : ℕ) :
    φ ((Polynomial.X ^ p - Polynomial.X) ^ 2) = (φ Polynomial.X ^ p - φ Polynomial.X) ^ 2 := by
  simp only [map_pow, map_sub]

private lemma manin_frob_alg_eq {K : Type*} [Field K]
    (x1 x2 y fK gK sgn : K) (hy : y ^ 2 = fK) (hne : x1 ≠ x2) :
    ((gK * y - sgn * y) / (x1 - x2)) ^ 2 - x1 - x2 =
      ((gK - sgn) ^ 2 * fK - (x1 + x2) * (x1 - x2) ^ 2) / (x1 - x2) ^ 2 := by
  have hden : x1 - x2 ≠ 0 := sub_ne_zero.mpr hne
  have hden2 : (x1 - x2) ^ 2 ≠ 0 := pow_ne_zero 2 hden
  rw [div_pow, eq_div_iff hden2, sub_mul, sub_mul, div_mul_cancel₀ _ hden2]
  have hfac : (gK * y - sgn * y) ^ 2 = (gK - sgn) ^ 2 * y ^ 2 := by ring
  rw [hfac, hy]
  ring

private lemma manin_generic_alg_eq {K : Type*} [Field K]
    (rK xK sK y fK sgn : K) (hy : y ^ 2 = fK) (hne : rK ≠ xK) :
    ((sK * y - sgn * y) / (rK - xK)) ^ 2 - rK - xK =
      ((sK - sgn) / (rK - xK)) ^ 2 * fK - rK - xK := by
  have hden : rK - xK ≠ 0 := sub_ne_zero.mpr hne
  have hsub : (rK - xK) ^ 2 ≠ 0 := pow_ne_zero 2 hden
  rw [div_pow, div_pow]
  apply mul_right_cancel₀ hsub
  have hfac : (sK * y - sgn * y) ^ 2 = (sK - sgn) ^ 2 * y ^ 2 := by ring
  calc
    ((sK * y - sgn * y) ^ 2 / (rK - xK) ^ 2 - rK - xK) * (rK - xK) ^ 2
      = (sK * y - sgn * y) ^ 2 - (rK + xK) * (rK - xK) ^ 2 := by
        rw [sub_mul, sub_mul, div_mul_cancel₀ _ hsub]; ring
    _ = (sK - sgn) ^ 2 * fK - (rK + xK) * (rK - xK) ^ 2 := by rw [hfac, hy]
    _ = ((sK - sgn) ^ 2 / (rK - xK) ^ 2 * fK - rK - xK) * (rK - xK) ^ 2 := by
        rw [sub_mul, sub_mul, mul_right_comm, div_mul_cancel₀ _ hsub]; ring

private lemma manin_deg_rec {F : Type*} [Field F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) {A B : F} (hdisc : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (K : Type*) [Field K] [DecidableEq K] [Algebra (RatFunc F) K]
    (y : K)
    (hy_sq : y ^ 2 = algebraMap (RatFunc F) K
      (algebraMap F[X] (RatFunc F) (Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B)))
    (hy_ne : y ≠ 0) (h2K : (2 : K) ≠ 0)
    (W_K : WeierstrassCurve.Affine K) [W_K.IsElliptic]
    (hEq_iff : ∀ x' y' : K, W_K.Equation x' y' ↔
      y' ^ 2 = x' ^ 3 + algebraMap (RatFunc F) K (algebraMap F[X] (RatFunc F) (Polynomial.C A)) * x' +
        algebraMap (RatFunc F) K (algebraMap F[X] (RatFunc F) (Polynomial.C B)))
    (hnegY : ∀ x' y' : K, W_K.negY x' y' = -y')
    (haddX_eq : ∀ x₁ x₂ ℓ : K, W_K.addX x₁ x₂ ℓ = ℓ ^ 2 - x₁ - x₂)
    (hslope_double : ∀ x' y' : K, y' ≠ W_K.negY x' y' →
      W_K.slope x' x' y' y' =
        (3 * x' ^ 2 + algebraMap (RatFunc F) K (algebraMap F[X] (RatFunc F) (Polynomial.C A))) / (2 * y'))
    (P Q : W_K.Point)
    (hP_eq : W_K.Equation (algebraMap (RatFunc F) K (algebraMap F[X] (RatFunc F) Polynomial.X)) y)
    (hP_def : P = WeierstrassCurve.Affine.Point.mk hP_eq)
    (d : ℤ → ℕ)
    (hPn_coords : ∀ (n : ℤ) (x' y' : K) (h' : W_K.Nonsingular x' y'),
      Q + n • P = WeierstrassCurve.Affine.Point.some x' y' h' →
      ∃ r s : RatFunc F, x' = algebraMap (RatFunc F) K r ∧ y' = algebraMap (RatFunc F) K s * y)
    (hd_zero : ∀ n : ℤ, Q + n • P = 0 → d n = 0)
    (hd_some : ∀ (n : ℤ) (r : RatFunc F) (y' : K) (h' : W_K.Nonsingular (algebraMap (RatFunc F) K r) y'),
      Q + n • P = WeierstrassCurve.Affine.Point.some (algebraMap (RatFunc F) K r) y' h' → d n = ratDeg r) :
    ∀ n : ℤ, d (n + 1) + d (n - 1) = 2 * d n + 2 := by
  let L := RatFunc F
  let f : F[X] := Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B
  let X_L : L := algebraMap F[X] L Polynomial.X
  let C_L : F → L := fun c ↦ algebraMap F[X] L (Polynomial.C c)
  let f_L : L := algebraMap F[X] L f
  let ι : L →+* K := algebraMap L K
  have hy_sq' : y ^ 2 = ι f_L := hy_sq
  have hfL_eval : f_L = X_L ^ 3 + C_L A * X_L + C_L B := by
    simp only [f_L, f, X_L, C_L, map_add, map_mul, map_pow]
  have hf_deg : f.natDegree = 3 := by
    have h1 : (Polynomial.X ^ 3 : F[X]).natDegree = 3 := Polynomial.natDegree_X_pow 3
    have h2' : (Polynomial.C A * Polynomial.X + Polynomial.C B).natDegree < 3 := by
      refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · exact (Polynomial.natDegree_mul_le).trans_lt (by simp)
      · simp
    have hf_eq : f = Polynomial.X ^ 3 + (Polynomial.C A * Polynomial.X + Polynomial.C B) := by
      simp only [f]; ring
    rw [hf_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt (h1.symm ▸ h2'), h1]
  have hf_ne : f ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hf_deg; omega
  have hd_some_eq : ∀ (n : ℤ) (x' y' : K) (h' : W_K.Nonsingular x' y') (r : L),
      Q + n • P = WeierstrassCurve.Affine.Point.some x' y' h' → x' = ι r → d n = ratDeg r := by
    intro n x' y' h' r hPn hxr; subst hxr; exact hd_some n r y' h' hPn
  have hratDeg_X : ratDeg X_L = 1 := by
    have h1 : X_L = algebraMap F[X] L Polynomial.X / algebraMap F[X] L 1 := by rw [map_one, div_one]
    rw [h1, ratDeg_div_eq_of_isCoprime one_ne_zero isCoprime_one_right,
      Polynomial.natDegree_X, Polynomial.natDegree_one, max_eq_left (by omega)]
  have hP2_deg : ∀ n : ℤ, Q + n • P = P + P ∨ Q + n • P = -(P + P) → d n = 4 := by
    intro n hcases
    have hy_ne_neg : y ≠ W_K.negY (ι X_L) y := by
      rw [hnegY]; intro h
      exact (mul_eq_zero.mp (show (2 : K) * y = 0 by linear_combination h)).elim h2K hy_ne
    have ⟨yPP, hPP_ns, hPP⟩ : ∃ yPP hPP_ns, P + P = WeierstrassCurve.Affine.Point.some
        (W_K.addX (ι X_L) (ι X_L) (W_K.slope (ι X_L) (ι X_L) y y)) yPP hPP_ns :=
      ⟨_, _, by rw [hP_def]; exact WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_ne_neg⟩
    let g2 : F[X] := (Polynomial.X ^ 2 - Polynomial.C A) ^ 2 - Polynomial.C (8 * B) * Polynomial.X
    have hxPP : W_K.addX (ι X_L) (ι X_L) (W_K.slope (ι X_L) (ι X_L) y y) =
        ι (algebraMap F[X] L g2 / algebraMap F[X] L (Polynomial.C 4 * f)) := by
      rw [haddX_eq, hslope_double (ι X_L) y hy_ne_neg]
      have h4K : (4 : K) ≠ 0 := by
        have : (4 : K) = 2 * 2 := by norm_num
        rw [this]; exact mul_ne_zero h2K h2K
      have h4f : (4 : K) * ι f_L ≠ 0 := mul_ne_zero h4K
        (fun h0 ↦ RatFunc.algebraMap_ne_zero hf_ne (ι.injective (by rw [map_zero]; exact h0)))
      have h2y_sq : ((2 : K) * y) ^ 2 = 4 * ι f_L := by rw [mul_pow, hy_sq']; ring
      have hg2_map : ι (algebraMap F[X] L g2) =
          (ι X_L ^ 2 - ι (C_L A)) ^ 2 - 8 * ι (C_L B) * ι X_L := by
        simp only [g2, X_L, C_L, map_sub, map_pow, map_mul, map_ofNat]
      have h4f_map : ι (algebraMap F[X] L (Polynomial.C 4 * f)) = 4 * ι f_L := by
        simp only [f_L, map_mul, map_ofNat]
      rw [map_div₀, hg2_map, h4f_map, div_pow, h2y_sq, eq_div_iff h4f, sub_mul, sub_mul,
        div_mul_cancel₀ _ h4f, hfL_eval, map_add, map_add, map_mul, map_pow]
      ring
    have hdeg4 : ratDeg (algebraMap F[X] L g2 / algebraMap F[X] L (Polynomial.C 4 * f)) = 4 :=
      manin_double_ratDeg h2 hdisc
    rcases hcases with hpos | hneg
    · rw [hPP] at hpos; exact (hd_some_eq n _ _ _ _ hpos hxPP).trans hdeg4
    · rw [hPP, WeierstrassCurve.Affine.Point.neg_some] at hneg
      exact (hd_some_eq n _ _ _ _ hneg hxPP).trans hdeg4
  intro n
  have hPn_succ : Q + (n + 1) • P = (Q + n • P) + P := by simp only [add_zsmul, one_zsmul, add_assoc]
  have hPn_pred : Q + (n - 1) • P = (Q + n • P) + (-P) := by
    simp only [sub_eq_add_neg, add_zsmul, neg_zsmul, one_zsmul, add_assoc]
  rcases hR : Q + n • P with _ | ⟨x', y', h'⟩
  · change Q + n • P = 0 at hR
    have hp1 : d (n + 1) = 1 := by
      have ⟨h1', h1⟩ : ∃ h1', Q + (n + 1) • P = WeierstrassCurve.Affine.Point.some (ι X_L) y h1' :=
        ⟨_, by rw [hPn_succ, hR, zero_add, hP_def]; rfl⟩
      exact (hd_some (n + 1) X_L y h1' h1).trans hratDeg_X
    have hm1 : d (n - 1) = 1 := by
      have ⟨h2', h2⟩ : ∃ h2', Q + (n - 1) • P = WeierstrassCurve.Affine.Point.some (ι X_L) (W_K.negY (ι X_L) y) h2' :=
        ⟨_, by rw [hPn_pred, hR, zero_add, hP_def]; rfl⟩
      exact (hd_some (n - 1) X_L _ h2' h2).trans hratDeg_X
    rw [hp1, hm1, hd_zero n hR]
  · obtain ⟨r, s, rfl, rfl⟩ := hPn_coords n x' y' h' hR
    by_cases hrX : r = X_L
    · subst hrX
      have hEqR : W_K.Equation (ι X_L) (ι s * y) := h'.1
      have hfL_K : ι f_L = ι X_L ^ 3 + ι (C_L A) * ι X_L + ι (C_L B) := by
        rw [hfL_eval, map_add, map_add, map_mul, map_pow]
      rw [hEq_iff, mul_pow, hy_sq', ← hfL_K] at hEqR
      have hs_sq : s ^ 2 = 1 := by
        have : ι (s ^ 2) * ι f_L = 1 * ι f_L := by rw [map_pow, one_mul]; exact hEqR
        have hfL_ne : ι f_L ≠ 0 :=
          fun h0 ↦ RatFunc.algebraMap_ne_zero hf_ne (ι.injective (by rw [map_zero]; exact h0))
        exact ι.injective (by rw [map_one]; exact mul_right_cancel₀ hfL_ne this)
      rcases sq_eq_one_iff.mp hs_sq with rfl | rfl
      · have hRP : Q + n • P = P := by
          rw [hR, hP_def]; simp only [WeierstrassCurve.Affine.Point.mk, map_one, one_mul, X_L]; rfl
        rw [hP2_deg (n + 1) (Or.inl (by rw [hPn_succ, hRP])),
          hd_zero (n - 1) (by rw [hPn_pred, hRP, add_neg_cancel]),
          hd_some n X_L _ _ hR, hratDeg_X]
      · have hRmP : Q + n • P = -P := by
          rw [hR, hP_def]; simp only [WeierstrassCurve.Affine.Point.mk,
            WeierstrassCurve.Affine.Point.neg_some, map_neg, map_one, neg_one_mul, hnegY, X_L]; rfl
        rw [hd_zero (n + 1) (by rw [hPn_succ, hRmP, neg_add_cancel]),
          hP2_deg (n - 1) (Or.inr (by rw [hPn_pred, hRmP, neg_add])),
          hd_some n X_L _ _ hR, hratDeg_X]
    · have hneK : ι r ≠ ι X_L := fun h ↦ hrX (ι.injective h)
      let r₁ : L := ((s - 1) / (r - X_L)) ^ 2 * f_L - r - X_L
      let r₂ : L := ((s + 1) / (r - X_L)) ^ 2 * f_L - r - X_L
      have ⟨y₁, h₁, hadd1⟩ : ∃ y₁ h₁, Q + (n + 1) • P = WeierstrassCurve.Affine.Point.some
          (W_K.addX (ι r) (ι X_L) (W_K.slope (ι r) (ι X_L) (ι s * y) y)) y₁ h₁ :=
        ⟨_, _, by
          rw [hPn_succ, hR, hP_def]
          simp only [WeierstrassCurve.Affine.Point.mk]
          exact WeierstrassCurve.Affine.Point.add_of_X_ne hneK⟩
      have ⟨y₂, h₂, hadd2⟩ : ∃ y₂ h₂, Q + (n - 1) • P = WeierstrassCurve.Affine.Point.some
          (W_K.addX (ι r) (ι X_L)
            (W_K.slope (ι r) (ι X_L) (ι s * y) (W_K.negY (ι X_L) y))) y₂ h₂ :=
        ⟨_, _, by
          rw [hPn_pred, hR, hP_def]
          simp only [WeierstrassCurve.Affine.Point.mk, WeierstrassCurve.Affine.Point.neg_some]
          exact WeierstrassCurve.Affine.Point.add_of_X_ne hneK⟩
      have hx1 : W_K.addX (ι r) (ι X_L) (W_K.slope (ι r) (ι X_L) (ι s * y) y) = ι r₁ := by
        rw [haddX_eq, WeierstrassCurve.Affine.slope, if_neg hneK]
        have hsub_y : ι s * y - y = ι s * y - 1 * y := by rw [one_mul]
        rw [hsub_y, manin_generic_alg_eq _ _ _ _ _ 1 hy_sq' hneK]
        simp only [r₁, map_sub, map_mul, map_pow, map_div₀, map_one]
      have hx2 : W_K.addX (ι r) (ι X_L)
          (W_K.slope (ι r) (ι X_L) (ι s * y) (W_K.negY (ι X_L) y)) = ι r₂ := by
        rw [haddX_eq, WeierstrassCurve.Affine.slope, if_neg hneK, hnegY]
        have hm1y : ι s * y - -y = ι s * y - (-1 : K) * y := by ring
        rw [hm1y, manin_generic_alg_eq _ _ _ _ _ (-1) hy_sq' hneK]
        simp only [r₂, map_sub, map_mul, map_pow, map_div₀, map_add, map_one, sub_neg_eq_add]
      rw [hd_some_eq (n + 1) _ _ _ _ hadd1 hx1, hd_some_eq (n - 1) _ _ _ _ hadd2 hx2,
        hd_some n r _ _ hR]
      have hs2f : s ^ 2 * f_L = r ^ 3 + C_L A * r + C_L B := by
        have hEqR : W_K.Equation (ι r) (ι s * y) := h'.1
        rw [hEq_iff, mul_pow, hy_sq'] at hEqR
        exact ι.injective (by rw [map_mul, map_pow, map_add, map_add, map_pow, map_mul]; exact hEqR)
      exact manin_generic_step h2 hdisc hrX hs2f

private lemma manin_short_weierstrass_core {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hcardF : Fintype.card F = p)
    (h2 : (2 : F) ≠ 0) {A B : F} (hdisc : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (K : Type*) [Field K] [DecidableEq K] [Algebra (RatFunc F) K]
    (y : K) (σ : K →ₐ[RatFunc F] K)
    (hy_sq : y ^ 2 = algebraMap (RatFunc F) K
      (algebraMap F[X] (RatFunc F) (Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B)))
    (hy_ne : y ≠ 0)
    (hσ_y : σ y = -y)
    (hfix_pos : ∀ z : K, σ z = z → ∃ r : RatFunc F, z = algebraMap (RatFunc F) K r)
    (hfix_neg : ∀ z : K, σ z = -z → ∃ s : RatFunc F, z = algebraMap (RatFunc F) K s * y) :
    let N_aff : ℕ := Nat.card {q : F × F // q.2 ^ 2 = q.1 ^ 3 + A * q.1 + B}
    ((p : ℤ) - (N_aff : ℤ)) ^ 2 ≤ 4 * (p : ℤ) := by
  intro N_aff
  have : CharP F p := charP_of_card_eq_prime hp hcardF
  have : Fact p.Prime := ⟨hp⟩
  let f : F[X] := Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B
  have ⟨hN_aff_eq, hsum_neg, _⟩ := short_weierstrass_point_count hp hp5 hcardF h2 A B
  let L := RatFunc F
  let X_L : L := algebraMap F[X] L Polynomial.X
  let C_L : F → L := fun c ↦ algebraMap F[X] L (Polynomial.C c)
  let f_L : L := algebraMap F[X] L f
  let ι : L →+* K := algebraMap L K
  have hσ_ι : ∀ r : L, σ (ι r) = ι r := fun r ↦ AlgHom.commutes σ r
  have hf_deg : f.natDegree = 3 := by
    have h1 : (Polynomial.X ^ 3 : F[X]).natDegree = 3 := Polynomial.natDegree_X_pow 3
    have h2' : (Polynomial.C A * Polynomial.X + Polynomial.C B).natDegree < 3 := by
      refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · exact (Polynomial.natDegree_mul_le).trans_lt (by simp)
      · simp
    have hf_eq : f = Polynomial.X ^ 3 + (Polynomial.C A * Polynomial.X + Polynomial.C B) := by
      simp only [f]; ring
    rw [hf_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt (h1.symm ▸ h2'), h1]
  have hf_ne : f ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hf_deg; omega
  have hC_inj : Function.Injective C_L := fun a b h ↦
    Polynomial.C_injective (RatFunc.algebraMap_injective F h)
  have h2K : (2 : K) ≠ 0 := by
    have : (2 : K) = ι (C_L 2) := by
      simp only [C_L, map_ofNat]
    rw [this]
    intro h0
    exact h2 (hC_inj (ι.injective (by rw [show C_L 0 = 0 by simp only [C_L, map_zero], map_zero]; exact h0)))
  let W_L : WeierstrassCurve.Affine L := ⟨0, 0, 0, C_L A, C_L B⟩
  let W_K : WeierstrassCurve.Affine K := W_L.baseChange K
  have hW_K_ell : W_K.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
    have hΔ : W_K.Δ = ι (C_L (-16 * (4 * A ^ 3 + 27 * B ^ 2))) := by
      have hΔL : W_L.Δ = C_L (-16 * (4 * A ^ 3 + 27 * B ^ 2)) := by
        simp only [W_L, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
          WeierstrassCurve.b₆, WeierstrassCurve.b₈, C_L, map_neg, map_mul, map_add, map_pow,
          map_ofNat]
        ring
      have hΔK : W_K.Δ = algebraMap L K W_L.Δ := by
        simp only [W_K, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
      rw [hΔK, hΔL]
    rw [hΔ]
    have h16 : (16 : F) ≠ 0 := by
      have : (16 : F) = 2 * 2 * 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) h2) h2
    intro h0
    exact (mul_ne_zero (neg_ne_zero.mpr h16) hdisc)
      (hC_inj (ι.injective (by rw [show C_L 0 = 0 by simp only [C_L, map_zero], map_zero]; exact h0)))
  have : W_K.IsElliptic := hW_K_ell
  have hEq_iff : ∀ x' y' : K, W_K.Equation x' y' ↔
      y' ^ 2 = x' ^ 3 + ι (C_L A) * x' + ι (C_L B) := by
    intro x' y'
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [W_K, W_L, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
      WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
      WeierstrassCurve.map_a₆, map_zero, zero_mul, add_zero]
    rfl
  have hnegY : ∀ x' y' : K, W_K.negY x' y' = -y' := by
    intro x' y'
    simp only [WeierstrassCurve.Affine.negY, W_K, W_L, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃, map_zero, zero_mul, sub_zero]
  have hfL_eval : f_L = X_L ^ 3 + C_L A * X_L + C_L B := by
    simp only [f_L, f, X_L, C_L, map_add, map_mul, map_pow]
  have hy_sq' : y ^ 2 = ι f_L := hy_sq
  have hP_eq : W_K.Equation (ι X_L) y := by
    rw [hEq_iff, hy_sq', hfL_eval, map_add, map_add, map_mul, map_pow]
  have hQ_eq : W_K.Equation (ι (X_L ^ p)) (ι (f_L ^ ((p - 1) / 2)) * y) := by
    rw [hEq_iff, mul_pow, hy_sq', ← map_pow, ← map_mul, ← pow_mul]
    have h2k : 2 * ((p - 1) / 2) = p - 1 := by
      obtain ⟨t, ht⟩ := hp.odd_of_ne_two (by omega)
      omega
    rw [mul_comm ((p - 1) / 2) 2, h2k, ← pow_succ, show p - 1 + 1 = p by omega]
    have hf_pow_p : f ^ p = Polynomial.X ^ (3 * p) + Polynomial.C A * Polynomial.X ^ p + Polynomial.C B := by
      have hpow : ∀ c : F, c ^ p = c := fun c ↦ by rw [← hcardF]; exact FiniteField.pow_card c
      simp only [f]
      rw [add_pow_char, add_pow_char, mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow,
        hpow A, hpow B, ← pow_mul]
    have hfLp : f_L ^ p = (X_L ^ p) ^ 3 + C_L A * X_L ^ p + C_L B := by
      have : f_L ^ p = algebraMap F[X] L (f ^ p) := (map_pow _ _ _).symm
      rw [this, hf_pow_p, map_add, map_add, map_mul, map_pow, map_pow, mul_comm 3 p, pow_mul]
    rw [hfLp, map_add, map_add, map_mul, map_pow]
  let P : W_K.Point := WeierstrassCurve.Affine.Point.mk hP_eq
  let Q : W_K.Point := WeierstrassCurve.Affine.Point.mk hQ_eq
  let P_n : ℤ → W_K.Point := fun n ↦ Q + n • P
  have hmap_P : WeierstrassCurve.Affine.Point.map σ P = -P := by
    change WeierstrassCurve.Affine.Point.some (σ (ι X_L)) (σ y) _ =
      WeierstrassCurve.Affine.Point.some (ι X_L) (W_K.negY (ι X_L) y) _
    rw [WeierstrassCurve.Affine.Point.some.injEq, hσ_ι, hσ_y, hnegY]
    exact ⟨rfl, rfl⟩
  have hmap_Q : WeierstrassCurve.Affine.Point.map σ Q = -Q := by
    change WeierstrassCurve.Affine.Point.some (σ (ι (X_L ^ p)))
      (σ (ι (f_L ^ ((p - 1) / 2)) * y)) _ =
      WeierstrassCurve.Affine.Point.some (ι (X_L ^ p))
        (W_K.negY (ι (X_L ^ p)) (ι (f_L ^ ((p - 1) / 2)) * y)) _
    rw [WeierstrassCurve.Affine.Point.some.injEq, map_mul, hσ_ι, hσ_ι, hσ_y, hnegY, mul_neg]
    exact ⟨rfl, rfl⟩
  have hmap_Pn : ∀ n : ℤ, WeierstrassCurve.Affine.Point.map σ (P_n n) = -(P_n n) := fun n ↦ by
    simp only [P_n, map_add, map_zsmul, hmap_Q, hmap_P, smul_neg, neg_add]
  have hPn_coords : ∀ (n : ℤ) (x' y' : K) (h' : W_K.Nonsingular x' y'),
      P_n n = WeierstrassCurve.Affine.Point.some x' y' h' →
      ∃ r s : L, x' = ι r ∧ y' = ι s * y := by
    intro n x' y' h' hPn
    have hmap := hmap_Pn n
    rw [hPn] at hmap
    change WeierstrassCurve.Affine.Point.some (σ x') (σ y') _ =
      WeierstrassCurve.Affine.Point.some x' (W_K.negY x' y') _ at hmap
    simp only [WeierstrassCurve.Affine.Point.some.injEq, hnegY] at hmap
    obtain ⟨r, hr⟩ := hfix_pos x' hmap.1
    obtain ⟨s, hs⟩ := hfix_neg y' hmap.2
    exact ⟨r, s, hr, hs⟩
  classical
  let d : ℤ → ℕ := fun n ↦
    match P_n n with
    | 0 => 0
    | WeierstrassCurve.Affine.Point.some x' _ _ =>
        if h : ∃ r : L, x' = ι r then ratDeg h.choose else 0
  have hd_zero : ∀ n : ℤ, P_n n = 0 → d n = 0 := fun n h0 ↦ by simp [d, h0]
  have hd_some : ∀ (n : ℤ) (r : L) (y' : K) (h' : W_K.Nonsingular (ι r) y'),
      P_n n = WeierstrassCurve.Affine.Point.some (ι r) y' h' → d n = ratDeg r := by
    intro n r y' h' hPn
    have hex : ∃ r' : L, ι r = ι r' := ⟨r, rfl⟩
    simp only [d, hPn]
    rw [dif_pos hex, ι.injective hex.choose_spec.symm]
  have hd_some_eq : ∀ (n : ℤ) (x' y' : K) (h' : W_K.Nonsingular x' y') (r : L),
      P_n n = WeierstrassCurve.Affine.Point.some x' y' h' → x' = ι r → d n = ratDeg r := by
    intro n x' y' h' r hPn hxr
    subst hxr
    exact hd_some n r y' h' hPn
  have haddX_eq : ∀ x₁ x₂ ℓ : K, W_K.addX x₁ x₂ ℓ = ℓ ^ 2 - x₁ - x₂ := by
    intro x₁ x₂ ℓ
    simp only [WeierstrassCurve.Affine.addX, W_K, W_L, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, map_zero, zero_mul, add_zero, sub_zero]
  have hratDeg_X : ratDeg X_L = 1 := by
    have h1 : X_L = algebraMap F[X] L Polynomial.X / algebraMap F[X] L 1 := by
      rw [map_one, div_one]
    rw [h1, ratDeg_div_eq_of_isCoprime one_ne_zero isCoprime_one_right,
      Polynomial.natDegree_X, Polynomial.natDegree_one, max_eq_left (by omega)]
  have hratDeg_Xp : ratDeg (X_L ^ p) = p := by
    have h1 : X_L ^ p = algebraMap F[X] L (Polynomial.X ^ p) / algebraMap F[X] L 1 := by
      rw [map_one, div_one, map_pow]
    rw [h1, ratDeg_div_eq_of_isCoprime one_ne_zero isCoprime_one_right,
      Polynomial.natDegree_X_pow, Polynomial.natDegree_one, max_eq_left (by omega)]
  have hd0 : d 0 = p := by
    have h0 : P_n 0 = Q := by simp only [P_n, zero_zsmul, add_zero]
    exact (hd_some 0 (X_L ^ p) _ _ h0).trans hratDeg_Xp
  have hXp_ne_X : X_L ^ p ≠ X_L := by
    intro h
    have hpoly : (Polynomial.X ^ p : F[X]) = Polynomial.X :=
      RatFunc.algebraMap_injective F (by rw [map_pow]; exact h)
    have hdeg := congr_arg Polynomial.natDegree hpoly
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at hdeg
    omega
  have hQp_ne : ι (X_L ^ p) ≠ ι X_L := fun h ↦ hXp_ne_X (ι.injective h)
  have hd1 : d 1 = 2 * p + 1 - N_aff := by
    have h1 : P_n 1 = Q + P := by simp only [P_n, one_zsmul]
    have hadd : Q + P = WeierstrassCurve.Affine.Point.some
        (W_K.addX (ι (X_L ^ p)) (ι X_L)
          (W_K.slope (ι (X_L ^ p)) (ι X_L) (ι (f_L ^ ((p - 1) / 2)) * y) y)) _ _ :=
      WeierstrassCurve.Affine.Point.add_of_X_ne hQp_ne
    rw [hadd] at h1
    let N : F[X] := (f ^ ((p - 1) / 2) + Polynomial.C (-1 : F)) ^ 2 * f -
      (Polynomial.X ^ p + Polynomial.X) * (Polynomial.X ^ p - Polynomial.X) ^ 2
    let D : F[X] := (Polynomial.X ^ p - Polynomial.X) ^ 2
    have hx_eq : W_K.addX (ι (X_L ^ p)) (ι X_L)
        (W_K.slope (ι (X_L ^ p)) (ι X_L) (ι (f_L ^ ((p - 1) / 2)) * y) y) =
        ι (algebraMap F[X] L N / algebraMap F[X] L D) := by
      rw [haddX_eq, WeierstrassCurve.Affine.slope, if_neg hQp_ne]
      have hsub_y : ι (f_L ^ ((p - 1) / 2)) * y - y = ι (f_L ^ ((p - 1) / 2)) * y - 1 * y := by rw [one_mul]
      rw [hsub_y, manin_frob_alg_eq _ _ _ _ _ 1 hy_sq' hQp_ne, map_div₀]
      congr 1
      · have h := map_frob_num (ι.comp (algebraMap F[X] L)) f p (-1 : F)
        rw [RingHom.comp_apply] at h
        rw [h, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
          Polynomial.C_neg, Polynomial.C_1, map_neg, map_one, map_neg, map_one]
        simp only [f_L, X_L, map_pow, sub_eq_add_neg]
      · have h := map_frob_den (ι.comp (algebraMap F[X] L)) p
        rw [RingHom.comp_apply] at h
        rw [h, RingHom.comp_apply]
        simp only [X_L, map_pow]
    rw [hd_some_eq 1 _ _ _ _ h1 hx_eq, frob_add_ratDeg hp hp5 hcardF hdisc (Or.inr rfl), ← hN_aff_eq]
  have hdm1 : d (-1) = 2 * p + 1 - (2 * p - N_aff) := by
    have hm1 : P_n (-1) = Q + (-P) := by simp only [P_n, neg_one_zsmul]
    have hadd : Q + (-P) = WeierstrassCurve.Affine.Point.some
        (W_K.addX (ι (X_L ^ p)) (ι X_L)
          (W_K.slope (ι (X_L ^ p)) (ι X_L) (ι (f_L ^ ((p - 1) / 2)) * y)
            (W_K.negY (ι X_L) y))) _ _ :=
      WeierstrassCurve.Affine.Point.add_of_X_ne hQp_ne
    rw [hadd] at hm1
    let N : F[X] := (f ^ ((p - 1) / 2) + Polynomial.C (1 : F)) ^ 2 * f -
      (Polynomial.X ^ p + Polynomial.X) * (Polynomial.X ^ p - Polynomial.X) ^ 2
    let D : F[X] := (Polynomial.X ^ p - Polynomial.X) ^ 2
    have hx_eq : W_K.addX (ι (X_L ^ p)) (ι X_L)
        (W_K.slope (ι (X_L ^ p)) (ι X_L) (ι (f_L ^ ((p - 1) / 2)) * y)
          (W_K.negY (ι X_L) y)) =
        ι (algebraMap F[X] L N / algebraMap F[X] L D) := by
      rw [haddX_eq, WeierstrassCurve.Affine.slope, if_neg hQp_ne, hnegY]
      have hm1y : ι (f_L ^ ((p - 1) / 2)) * y - -y = ι (f_L ^ ((p - 1) / 2)) * y - (-1 : K) * y := by ring
      rw [hm1y, manin_frob_alg_eq _ _ _ _ _ (-1) hy_sq' hQp_ne, map_div₀]
      congr 1
      · have h := map_frob_num (ι.comp (algebraMap F[X] L)) f p (1 : F)
        rw [RingHom.comp_apply] at h
        rw [h, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
          Polynomial.C_1, map_one, map_one]
        simp only [f_L, X_L, map_pow, sub_neg_eq_add]
      · have h := map_frob_den (ι.comp (algebraMap F[X] L)) p
        rw [RingHom.comp_apply] at h
        rw [h, RingHom.comp_apply]
        simp only [X_L, map_pow]
    rw [hd_some_eq (-1) _ _ _ _ hm1 hx_eq, frob_add_ratDeg hp hp5 hcardF hdisc (Or.inl rfl), hsum_neg]
  have hslope_double : ∀ x' y' : K, y' ≠ W_K.negY x' y' →
      W_K.slope x' x' y' y' = (3 * x' ^ 2 + ι (C_L A)) / (2 * y') := by
    intro x' y' hne
    rw [WeierstrassCurve.Affine.slope, if_pos rfl, if_neg hne, hnegY]
    simp only [W_K, W_L, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
      WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₄, map_zero, zero_mul, sub_zero]
    change (3 * x' ^ 2 + 2 * 0 * x' + ι (C_L A)) / (y' - -y') = _
    ring
  have hd_rec : ∀ n : ℤ, d (n + 1) + d (n - 1) = 2 * d n + 2 :=
    manin_deg_rec h2 hdisc K y hy_sq hy_ne h2K W_K hEq_iff hnegY haddX_eq hslope_double
      P Q hP_eq rfl d hPn_coords hd_zero hd_some
  refine manin_quadratic_solve hp hp5 (a_p := (p : ℤ) - (N_aff : ℤ)) (d := d)
    (by exact_mod_cast hd0) ?_ ?_ hd_rec
  · rw [hd1]; omega
  · rw [hdm1]; omega

private lemma manin_short_weierstrass_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hcardF : Fintype.card F = p)
    (h2 : (2 : F) ≠ 0) {A B : F} (hdisc : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    let N_aff : ℕ := Nat.card {q : F × F // q.2 ^ 2 = q.1 ^ 3 + A * q.1 + B}
    ((p : ℤ) - (N_aff : ℤ)) ^ 2 ≤ 4 * (p : ℤ) := by
  classical
  let f : F[X] := Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B
  let L := RatFunc F
  let C_L : F → L := fun c ↦ algebraMap F[X] L (Polynomial.C c)
  let f_L : L := algebraMap F[X] L f
  let Qpoly : L[X] := Polynomial.X ^ 2 - Polynomial.C f_L
  have hQ_irred : Irreducible Qpoly := irred_X_sq_sub_cubic A B
  have : Fact (Irreducible Qpoly) := ⟨hQ_irred⟩
  have hf_deg : f.natDegree = 3 := by
    have h1 : (Polynomial.X ^ 3 : F[X]).natDegree = 3 := Polynomial.natDegree_X_pow 3
    have h2' : (Polynomial.C A * Polynomial.X + Polynomial.C B).natDegree < 3 := by
      refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · exact (Polynomial.natDegree_mul_le).trans_lt (by simp)
      · simp
    have hf_eq : f = Polynomial.X ^ 3 + (Polynomial.C A * Polynomial.X + Polynomial.C B) := by
      simp only [f]; ring
    rw [hf_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt (h1.symm ▸ h2'), h1]
  have hf_ne : f ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hf_deg; omega
  have hQ_monic : Qpoly.Monic := by
    have hlt : (Polynomial.C f_L).natDegree < (Polynomial.X ^ 2 : L[X]).natDegree := by simp
    exact (Polynomial.monic_X_pow 2).sub_of_left (Polynomial.degree_lt_degree hlt)
  have hQ_deg : Qpoly.natDegree = 2 := by
    have hlt : (Polynomial.C f_L).natDegree < (Polynomial.X ^ 2 : L[X]).natDegree := by simp
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  let K := AdjoinRoot Qpoly
  let ι : L →+* K := AdjoinRoot.of Qpoly
  let y : K := AdjoinRoot.root Qpoly
  have hy_sq : y ^ 2 = ι f_L := by
    have h0 := AdjoinRoot.eval₂_root Qpoly
    simp only [Qpoly, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
      sub_eq_zero] at h0
    exact h0
  have hy_ne : y ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hy_sq
    exact RatFunc.algebraMap_ne_zero hf_ne (ι.injective (by rw [← hy_sq, map_zero]))
  let σ : K →ₐ[L] K := AdjoinRoot.liftAlgHom Qpoly (Algebra.ofId L K) (-y) (by
    change Polynomial.eval₂ (Algebra.ofId L K) (-y) (Polynomial.X ^ 2 - Polynomial.C f_L) = 0
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, even_two.neg_pow]
    exact sub_eq_zero.mpr hy_sq)
  have hσ_ι : ∀ r : L, σ (ι r) = ι r := fun r ↦ AlgHom.commutes σ r
  have hσ_y : σ y = -y := AdjoinRoot.liftAlgHom_root Qpoly _ _ _
  have hK_decomp : ∀ z : K, ∃ u v : L, z = ι u + ι v * y := by
    intro z
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective z
    let r := g %ₘ Qpoly
    have hmod : AdjoinRoot.mk Qpoly g = AdjoinRoot.mk Qpoly r := by
      have hdiv := Polynomial.modByMonic_add_div g Qpoly
      have := congr_arg (AdjoinRoot.mk Qpoly) hdiv
      simp only [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero] at this
      exact this.symm
    have hr_deg : r.natDegree < 2 := by
      by_cases hr0 : r = 0
      · simp [hr0]
      · have hlt := Polynomial.degree_modByMonic_lt g hQ_monic
        rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hQ_monic.ne_zero,
          hQ_deg] at hlt
        exact_mod_cast hlt
    have hr_eq : r = Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X := by
      ext i
      match i with
      | 0 => simp
      | 1 => simp
      | i + 2 =>
        have hgi : r.coeff (i + 2) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp [hgi]
    refine ⟨r.coeff 0, r.coeff 1, ?_⟩
    rw [hmod]
    nth_rw 1 [hr_eq]
    rw [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  have hC_inj : Function.Injective C_L := fun a b h ↦
    Polynomial.C_injective (RatFunc.algebraMap_injective F h)
  have h2K : (2 : K) ≠ 0 := by
    have : (2 : K) = ι (C_L 2) := by
      simp only [C_L, map_ofNat]
    rw [this]
    intro h0
    exact h2 (hC_inj (ι.injective (by rw [show C_L 0 = 0 by simp only [C_L, map_zero], map_zero]; exact h0)))
  have hfix_pos : ∀ z : K, σ z = z → ∃ r : L, z = ι r := by
    intro z hz
    obtain ⟨u, v, rfl⟩ := hK_decomp z
    rw [map_add, map_mul, hσ_ι, hσ_ι, hσ_y] at hz
    have h2vy : (2 : K) * (ι v * y) = 0 := by linear_combination -hz
    have hvy : ι v * y = 0 := (mul_eq_zero.mp h2vy).resolve_left h2K
    have hv0 : ι v = 0 := (mul_eq_zero.mp hvy).resolve_right hy_ne
    exact ⟨u, by rw [hv0, zero_mul, add_zero]⟩
  have hfix_neg : ∀ z : K, σ z = -z → ∃ s : L, z = ι s * y := by
    intro z hz
    obtain ⟨u, v, rfl⟩ := hK_decomp z
    rw [map_add, map_mul, hσ_ι, hσ_ι, hσ_y] at hz
    have h2u : (2 : K) * ι u = 0 := by linear_combination hz
    have hu0 : ι u = 0 := (mul_eq_zero.mp h2u).resolve_left h2K
    exact ⟨v, by rw [hu0, zero_add]⟩
  exact manin_short_weierstrass_core hp hp5 hcardF h2 hdisc K y σ hy_sq hy_ne hσ_y hfix_pos hfix_neg

private lemma hasse_bound_prime_field
    {F : Type*} [Field F] [Finite F] {p : ℕ} (hp : p.Prime)
    (hcard : Nat.card F = p)
    (W : WeierstrassCurve F) [W.IsElliptic] :
    ((p : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ)) ^ 2 ≤ 4 * (p : ℤ) := by
  classical
  let : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = p := by rwa [← Nat.card_eq_fintype_card]
  by_cases hp5 : p < 5
  · have ⟨hlo, hhi⟩ := card_point_bounds W
    rw [hcardF] at hhi
    have hloZ : (1 : ℤ) ≤ (Nat.card W.toAffine.Point : ℤ) := by exact_mod_cast hlo
    have hhiZ : (Nat.card W.toAffine.Point : ℤ) ≤ 1 + 2 * (p : ℤ) := by exact_mod_cast hhi
    have hp4 : (p : ℤ) ≤ 4 := by omega
    have hp0 : (0 : ℤ) ≤ (p : ℤ) := by omega
    nlinarith
  push Not at hp5
  have : CharP F p := charP_of_card_eq_prime hp hcardF
  have h2 : (2 : F) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using h0)
    have : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have h3 : (3 : F) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 3 := (CharP.cast_eq_zero_iff F p 3).mp (by simpa using h0)
    have : p ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  obtain ⟨A, B, hdisc, hcardW⟩ := short_weierstrass_reduction h2 h3 W
  have heq : (p : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ) =
      (p : ℤ) - (Nat.card {q : F × F // q.2 ^ 2 = q.1 ^ 3 + A * q.1 + B} : ℤ) := by
    rw [hcardW]; push_cast; ring
  rw [heq]
  exact manin_short_weierstrass_bound hp hp5 hcardF h2 hdisc

private lemma residueField_adicCompletionIntegers_equiv (p : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    Nonempty ((𝓞 ℚ ⧸ p.asIdeal) ≃+* IsLocalRing.ResidueField (p.adicCompletionIntegers ℚ)) := by
  let R := p.adicCompletionIntegers ℚ
  let φ : 𝓞 ℚ →+* IsLocalRing.ResidueField R :=
    (IsLocalRing.residue R).comp (algebraMap (𝓞 ℚ) R)
  have hker : RingHom.ker φ = p.asIdeal := by
    ext x
    simp only [RingHom.mem_ker, φ, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff]
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
    have hval_le : Valued.v (algebraMap (𝓞 ℚ) R x : p.adicCompletion ℚ) ≤ 1 :=
      (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 ℚ) ℚ p).mp (algebraMap (𝓞 ℚ) R x).2
    have hval_rat : ∀ r : ℚ, Valued.v (algebraMap ℚ (p.adicCompletion ℚ) r) = p.valuation ℚ r := by
      intro r
      exact p.valuedAdicCompletion_eq_valuation' r
    have hval_eq : Valued.v (algebraMap (𝓞 ℚ) R x : p.adicCompletion ℚ) = p.intValuation x := by
      change Valued.v (algebraMap (𝓞 ℚ) (p.adicCompletion ℚ) x) = p.intValuation x
      rw [IsScalarTower.algebraMap_apply (𝓞 ℚ) ℚ (p.adicCompletion ℚ), hval_rat,
        IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    rw [hval_eq] at hval_le ⊢
    rw [← IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem]
    exact ⟨fun hne ↦ lt_of_le_of_ne hval_le hne, fun hlt ↦ hlt.ne⟩
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective y
    have hdense : DenseRange (algebraMap ℚ (p.adicCompletion ℚ)) :=
      p.denseRange_algebraMap ℚ
    have hopen : IsOpen {w : p.adicCompletion ℚ | Valued.v (w - z.1) < 1} := by
      have hsub : {w : p.adicCompletion ℚ | Valued.v (w - z.1) < 1} =
          (fun w ↦ w - z.1) ⁻¹' {u : p.adicCompletion ℚ | Valued.v u < 1} := rfl
      rw [hsub]
      refine IsOpen.preimage (continuous_sub_right z.1) ?_
      have h1 : ({u : p.adicCompletion ℚ | Valued.v u < 1} : Set (p.adicCompletion ℚ)) =
          Metric.ball 0 1 := by
        ext u
        simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right,
          NumberField.FinitePlace.norm_def]
        exact_mod_cast (WithZeroMulInt.toNNReal_lt_one_iff
          (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal p)).symm
      rw [h1]
      exact Metric.isOpen_ball
    have hne : ({w : p.adicCompletion ℚ | Valued.v (w - z.1) < 1}).Nonempty :=
      ⟨z.1, by simp⟩
    obtain ⟨q, hq⟩ := hdense.exists_mem_open hopen hne
    have hval_rat : ∀ r : ℚ, Valued.v (algebraMap ℚ (p.adicCompletion ℚ) r) = p.valuation ℚ r :=
      fun r ↦ p.valuedAdicCompletion_eq_valuation' r
    have hq_val_le : p.valuation ℚ q ≤ 1 := by
      have hz_le : Valued.v z.1 ≤ 1 :=
        (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 ℚ) ℚ p).mp z.2
      rw [← hval_rat q]
      have heq : algebraMap ℚ (p.adicCompletion ℚ) q =
          (algebraMap ℚ (p.adicCompletion ℚ) q - z.1) + z.1 := by ring
      rw [heq]
      exact (Valued.v.map_add _ _).trans (max_le hq.le hz_le)
    have hden_not_mem : (q.den : 𝓞 ℚ) ∉ p.asIdeal :=
      (Rat.valuation_le_one_iff_den (R := 𝓞 ℚ)).mp hq_val_le
    have : p.asIdeal.IsMaximal := p.isMaximal
    let : Field (𝓞 ℚ ⧸ p.asIdeal) := Ideal.Quotient.field p.asIdeal
    have hden_unit : IsUnit (Ideal.Quotient.mk p.asIdeal (q.den : 𝓞 ℚ)) := by
      rw [isUnit_iff_ne_zero, ne_eq, Ideal.Quotient.eq_zero_iff_mem]
      exact hden_not_mem
    obtain ⟨u_bar, hu_bar⟩ := hden_unit.exists_left_inv
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u_bar
    have h1 : u * (q.den : 𝓞 ℚ) - 1 ∈ p.asIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, hu_bar, sub_self]
    refine ⟨(q.num : 𝓞 ℚ) * u, ?_⟩
    change IsLocalRing.residue R (algebraMap (𝓞 ℚ) R ((q.num : 𝓞 ℚ) * u)) = IsLocalRing.residue R z
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff,
      IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
    have hlt : Valued.v ((algebraMap (𝓞 ℚ) R ((q.num : 𝓞 ℚ) * u) - z : R) : p.adicCompletion ℚ) < 1 := by
      change Valued.v (algebraMap (𝓞 ℚ) (p.adicCompletion ℚ) ((q.num : 𝓞 ℚ) * u) - z.1) < 1
      have hdiff : algebraMap (𝓞 ℚ) (p.adicCompletion ℚ) ((q.num : 𝓞 ℚ) * u) - z.1 =
          (algebraMap (𝓞 ℚ) (p.adicCompletion ℚ) ((q.num : 𝓞 ℚ) * u) -
            algebraMap ℚ (p.adicCompletion ℚ) q) +
          (algebraMap ℚ (p.adicCompletion ℚ) q - z.1) := by ring
      rw [hdiff]
      refine (Valued.v.map_add _ _).trans_lt (max_lt ?_ hq)
      have hq_rat : (algebraMap (𝓞 ℚ) ℚ ((q.num : 𝓞 ℚ) * u)) - q =
          (q.num : ℚ) * (algebraMap (𝓞 ℚ) ℚ (u * (q.den : 𝓞 ℚ) - 1)) / (q.den : ℚ) := by
        have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
        have hqdef : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
        calc (algebraMap (𝓞 ℚ) ℚ ((q.num : 𝓞 ℚ) * u)) - q
            = (q.num : ℚ) * (algebraMap (𝓞 ℚ) ℚ u) - (q.num : ℚ) / (q.den : ℚ) := by
              rw [map_mul, map_intCast, hqdef]
          _ = (q.num : ℚ) * ((algebraMap (𝓞 ℚ) ℚ u) * (q.den : ℚ) - 1) / (q.den : ℚ) := by
              field_simp [hden0]
          _ = (q.num : ℚ) * (algebraMap (𝓞 ℚ) ℚ (u * (q.den : 𝓞 ℚ) - 1)) / (q.den : ℚ) := by
              simp only [map_sub, map_mul, map_one, map_natCast]
      have hcast : algebraMap (𝓞 ℚ) (p.adicCompletion ℚ) ((q.num : 𝓞 ℚ) * u) -
          algebraMap ℚ (p.adicCompletion ℚ) q =
          algebraMap ℚ (p.adicCompletion ℚ) (algebraMap (𝓞 ℚ) ℚ ((q.num : 𝓞 ℚ) * u) - q) := by
        rw [map_sub, ← IsScalarTower.algebraMap_apply (𝓞 ℚ) ℚ (p.adicCompletion ℚ)]
      rw [hcast, hval_rat, hq_rat, map_div₀, map_mul,
        IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
      have hnum_le : p.valuation ℚ (q.num : ℚ) ≤ 1 := by
        rw [show (q.num : ℚ) = algebraMap (𝓞 ℚ) ℚ (q.num : 𝓞 ℚ) by simp,
          IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
        exact p.intValuation_le_one (q.num : 𝓞 ℚ)
      have hden_eq : p.valuation ℚ (q.den : ℚ) = 1 := by
        have hle : p.valuation ℚ (q.den : ℚ) ≤ 1 := by
          rw [show (q.den : ℚ) = algebraMap (𝓞 ℚ) ℚ (q.den : 𝓞 ℚ) by simp,
            IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
          exact p.intValuation_le_one (q.den : 𝓞 ℚ)
        have hnotlt : ¬ p.valuation ℚ (q.den : ℚ) < 1 := by
          rw [show (q.den : ℚ) = algebraMap (𝓞 ℚ) ℚ (q.den : 𝓞 ℚ) by simp,
            IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
            IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem]
          exact hden_not_mem
        exact le_antisymm hle (le_of_not_gt hnotlt)
      have hmem_lt : p.intValuation (u * (q.den : 𝓞 ℚ) - 1) < 1 :=
        (IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem p _).mpr h1
      rw [hden_eq, div_one]
      calc p.valuation ℚ (q.num : ℚ) * p.intValuation (u * (q.den : 𝓞 ℚ) - 1)
          ≤ 1 * p.intValuation (u * (q.den : 𝓞 ℚ) - 1) :=
            mul_le_mul_left hnum_le _
        _ < 1 := by simpa using hmem_lt
    exact hlt.ne
  refine ⟨(Ideal.quotientEquivAlgOfEq ℤ hker.symm).toRingEquiv.trans
    (RingHom.quotientKerEquivOfSurjective hsurj)⟩

private lemma heightOneSpectrum_rat_prime_and_card
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    let q := Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers ℚ))
    q.Prime ∧ Finite (IsLocalRing.ResidueField (p.adicCompletionIntegers ℚ)) ∧
      p.asIdeal.map Rat.ringOfIntegersEquiv.toRingHom = Ideal.span {(q : ℤ)} := by
  let e : 𝓞 ℚ ≃+* ℤ := Rat.ringOfIntegersEquiv
  let I : Ideal ℤ := p.asIdeal.map e.toRingHom
  have hI_prime : I.IsPrime := Ideal.map_isPrime_of_equiv e
  have hI_ne_bot : I ≠ ⊥ := by
    intro hbot
    apply p.ne_bot
    ext x
    simp only [Ideal.mem_bot]
    constructor
    · intro hx
      have hmem : e x ∈ I := Ideal.mem_map_of_mem e.toRingHom hx
      rw [hbot, Ideal.mem_bot] at hmem
      exact e.injective (by simpa using hmem)
    · rintro rfl
      exact p.asIdeal.zero_mem
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal I
  have hg_span : I = Ideal.span {g} := hg
  have hg_ne_zero : g ≠ 0 := by
    intro h0
    apply hI_ne_bot
    rw [hg_span, h0, Ideal.span_singleton_zero]
  have hg_prime : Prime g := (Ideal.span_singleton_prime hg_ne_zero).mp (hg_span ▸ hI_prime)
  have hnat_prime : g.natAbs.Prime := Int.prime_iff_natAbs_prime.mp hg_prime
  have hI_eq : I = Ideal.span {(g.natAbs : ℤ)} := by
    rw [hg_span]
    exact Ideal.span_singleton_eq_span_singleton.mpr (Int.associated_natAbs g)
  obtain ⟨e_res⟩ := residueField_adicCompletionIntegers_equiv p
  have e_quot : (𝓞 ℚ ⧸ p.asIdeal) ≃+* (ℤ ⧸ I) :=
    Ideal.quotientEquiv p.asIdeal I e rfl
  have e_zmod : (ℤ ⧸ I) ≃+* ZMod g.natAbs := by
    rw [hI_eq]
    exact Int.quotientSpanNatEquivZMod g.natAbs
  let e_all := e_res.symm.trans (e_quot.trans e_zmod)
  have : NeZero g.natAbs := ⟨hnat_prime.ne_zero⟩
  have hfin : Finite (IsLocalRing.ResidueField (p.adicCompletionIntegers ℚ)) :=
    Finite.of_equiv (ZMod g.natAbs) e_all.symm.toEquiv
  have hcard : Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers ℚ)) = g.natAbs := by
    rw [Nat.card_congr e_all.toEquiv, Nat.card_zmod]
  refine ⟨hcard ▸ hnat_prime, hfin, hcard ▸ hI_eq⟩

private lemma heightOneSpectrum_rat_card_injective :
    Function.Injective (fun p : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) ↦
      Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers ℚ))) := by
  intro p₁ p₂ h
  dsimp only at h
  have h1 := (heightOneSpectrum_rat_prime_and_card p₁).2.2
  have h2 := (heightOneSpectrum_rat_prime_and_card p₂).2.2
  rw [h] at h1
  have hmap : p₁.asIdeal.map Rat.ringOfIntegersEquiv.toRingHom =
      p₂.asIdeal.map Rat.ringOfIntegersEquiv.toRingHom := h1.trans h2.symm
  apply IsDedekindDomain.HeightOneSpectrum.ext
  ext x
  have hmem : ∀ I : Ideal (𝓞 ℚ),
      Rat.ringOfIntegersEquiv x ∈ Ideal.map Rat.ringOfIntegersEquiv.toRingHom I ↔ x ∈ I := by
    intro I
    rw [Ideal.mem_map_iff_of_surjective Rat.ringOfIntegersEquiv.toRingHom Rat.ringOfIntegersEquiv.surjective]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ Rat.ringOfIntegersEquiv.injective hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  rw [← hmem p₁.asIdeal, ← hmem p₂.asIdeal, hmap]

private lemma localPowerSeries_coeff_bound
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) (k : ℕ) :
    let R := p.adicCompletionIntegers ℚ
    let q := Nat.card (IsLocalRing.ResidueField R)
    |((PowerSeries.coeff k ((E.baseChange (p.adicCompletion ℚ)).localPowerSeries R) : ℤ) : ℝ)| ≤
      ((k : ℝ) + 1) * Real.sqrt (q : ℝ) ^ k := by
  intro R q
  have ⟨hq_prime, hfin, _⟩ := heightOneSpectrum_rat_prime_and_card p
  have : Finite (IsLocalRing.ResidueField R) := hfin
  have hq_ge1 : (1 : ℝ) ≤ Real.sqrt (q : ℝ) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hq_prime.one_lt.le
  have h1_le : (1 : ℝ) ≤ ((k : ℝ) + 1) * Real.sqrt (q : ℝ) ^ k := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hpow : (1 : ℝ) ≤ Real.sqrt (q : ℝ) ^ k := one_le_pow₀ hq_ge1
    nlinarith
  simp only [WeierstrassCurve.localPowerSeries, WeierstrassCurve.localPolynomial]
  set W' := (E.baseChange (p.adicCompletion ℚ)).minimal R
  split_ifs with hgood hsplit hmult
  · have : W'.HasGoodReduction R := hgood
    have : (W'.reduction R).IsElliptic :=
      (WeierstrassCurve.hasGoodReduction_iff_isElliptic_reduction R).mp hgood
    have hhasse := hasse_bound_prime_field hq_prime rfl (W'.reduction R)
    exact coeff_invOfUnit_quad_bound (Nat.cast_nonneg q) hhasse k
  · exact (coeff_invOfUnit_sub_X k).trans h1_le
  · exact (coeff_invOfUnit_add_X k).trans h1_le
  · simpa [Polynomial.coe_one] using (coeff_invOfUnit_one k).trans h1_le

private lemma ofPowerSeries_prime_pow_eq_zero_of_ne {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hne : q ≠ r) (f : PowerSeries ℤ) {j : ℕ} (hj : 0 < j) :
    ArithmeticFunction.ofPowerSeries q f (r ^ j) = 0 := by
  rw [ArithmeticFunction.ofPowerSeries_apply hq.one_lt, Function.extend_apply']
  · rfl
  · rintro ⟨m, hm⟩
    have hm_pos : 0 < m := by
      by_contra! hm0
      have hm0' : m = 0 := Nat.eq_zero_of_le_zero hm0
      rw [hm0', pow_zero] at hm
      exact (Nat.one_lt_pow hj.ne' hr.one_lt).ne hm
    have hdvd : q ∣ r ^ j := hm ▸ dvd_pow_self q hm_pos.ne'
    have hqr : q ∣ r := hq.dvd_of_dvd_pow hdvd
    exact hne ((Nat.prime_dvd_prime_iff_eq hq hr).mp hqr)

private lemma finset_prod_ofPowerSeries_eval_prime_pow
    {ι : Type*} (s : Finset ι) (q : ι → ℕ) (g : ι → PowerSeries ℤ)
    (hq : ∀ i ∈ s, (q i).Prime) (hg : ∀ i ∈ s, PowerSeries.constantCoeff (g i) = 1)
    {r : ℕ} (hr : r.Prime) (hno : ∀ i ∈ s, q i ≠ r) (k : ℕ) :
    (∏ i ∈ s, ArithmeticFunction.ofPowerSeries (q i) (g i)) (r ^ k) =
      if k = 0 then 1 else 0 := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    rw [Finset.prod_empty]
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      exact ArithmeticFunction.one_apply_ne (Nat.one_lt_pow (Nat.succ_ne_zero k) hr.one_lt).ne'
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, ArithmeticFunction.mul_apply]
    have ha_prime : (q a).Prime := hq a (Finset.mem_insert_self a t)
    have ha_ne : q a ≠ r := hno a (Finset.mem_insert_self a t)
    have ha_const : PowerSeries.constantCoeff (g a) = 1 := hg a (Finset.mem_insert_self a t)
    have hih : ∀ m, (∏ i ∈ t, ArithmeticFunction.ofPowerSeries (q i) (g i)) (r ^ m) =
        if m = 0 then 1 else 0 :=
      fun m ↦ ih (fun i hi ↦ hq i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hno i (Finset.mem_insert_of_mem hi)) m
    have hterm : ∀ x ∈ (r ^ k).divisorsAntidiagonal,
        ArithmeticFunction.ofPowerSeries (q a) (g a) x.1 *
          (∏ i ∈ t, ArithmeticFunction.ofPowerSeries (q i) (g i)) x.2 =
          if x = (1, 1) then 1 else 0 := by
      intro x hx
      obtain ⟨hmul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
      have hx1_dvd : x.1 ∣ r ^ k := ⟨x.2, hmul.symm⟩
      have hx2_dvd : x.2 ∣ r ^ k := ⟨x.1, by linarith [mul_comm x.1 x.2]⟩
      obtain ⟨j1, _, hj1⟩ := (Nat.dvd_prime_pow hr).mp hx1_dvd
      obtain ⟨j2, _, hj2⟩ := (Nat.dvd_prime_pow hr).mp hx2_dvd
      rw [hj1, hj2, hih j2]
      cases j1 with
      | zero =>
        cases j2 with
        | zero =>
          have hx11 : x = (1, 1) := Prod.ext (by simpa using hj1) (by simpa using hj2)
          simp [hx11, ha_const]
        | succ j2 =>
          have hxne : x ≠ (1, 1) := by
            intro h
            have := congr_arg Prod.snd h
            rw [hj2] at this
            exact (Nat.one_lt_pow (Nat.succ_ne_zero j2) hr.one_lt).ne' this
          simp [hxne]
      | succ j1 =>
        have hxne : x ≠ (1, 1) := by
          intro h
          have := congr_arg Prod.fst h
          rw [hj1] at this
          exact (Nat.one_lt_pow (Nat.succ_ne_zero j1) hr.one_lt).ne' this
        rw [ofPowerSeries_prime_pow_eq_zero_of_ne ha_prime hr ha_ne (g a) (Nat.succ_pos j1),
          zero_mul, if_neg hxne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    cases k with
    | zero => simp
    | succ k =>
      have h11 : (1, 1) ∉ (r ^ (k + 1)).divisorsAntidiagonal := by
        rw [Nat.mem_divisorsAntidiagonal]
        rintro ⟨h1, _⟩
        exact (Nat.one_lt_pow (Nat.succ_ne_zero k) hr.one_lt).ne (by simpa using h1)
      simp [h11]

private lemma lFunction_bound
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (n : ℕ) :
    |(E.LFunction n : ℝ)| ≤ ((Nat.divisors n).card : ℝ) * Real.sqrt (n : ℝ) := by
  classical
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  let q : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → ℕ :=
    fun p ↦ Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers ℚ))
  let g : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → PowerSeries ℤ :=
    fun p ↦ (E.baseChange (p.adicCompletion ℚ)).localPowerSeries (p.adicCompletionIntegers ℚ)
  have hq_prime : ∀ p, (q p).Prime := fun p ↦ (heightOneSpectrum_rat_prime_and_card p).1
  have hq_inj : Function.Injective q := heightOneSpectrum_rat_card_injective
  have hg_const : ∀ p, PowerSeries.constantCoeff (g p) = 1 := by
    intro p
    have hpc : PowerSeries.constantCoeff
        (((E.baseChange (p.adicCompletion ℚ)).localPolynomial (p.adicCompletionIntegers ℚ) : ℤ[X]) : PowerSeries ℤ) = 1 := by
      simp only [WeierstrassCurve.localPolynomial]
      split_ifs <;> simp
    have hmul := PowerSeries.mul_invOfUnit
      (((E.baseChange (p.adicCompletion ℚ)).localPolynomial (p.adicCompletionIntegers ℚ) : ℤ[X]) : PowerSeries ℤ)
      1 (by simpa using hpc)
    have h0 := congr_arg PowerSeries.constantCoeff hmul
    simp only [map_mul, map_one, hpc, one_mul] at h0
    exact h0
  have hmult : E.LFunction.IsMultiplicative := by
    apply ArithmeticFunction.isMultiplicative_eulerProduct
    intro p
    exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow
      (q p) (hq_prime p).isPrimePow (g p) (hg_const p)
  have : Northcott q := ⟨fun B ↦ (Set.finite_Iic B).preimage hq_inj.injOn⟩
  have hprime_pow : ∀ (r : ℕ), r.Prime → ∀ k : ℕ,
      |(E.LFunction (r ^ k) : ℝ)| ≤ ((k : ℝ) + 1) * Real.sqrt (r : ℝ) ^ k := by
    intro r hr k
    have hev := ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries q g hg_const (r ^ k)
    rcases Filter.eventually_atTop.mp hev with ⟨s₀, hs₀⟩
    by_cases hex : ∃ p, q p = r
    · obtain ⟨p₀, hp₀⟩ := hex
      let s := insert p₀ s₀
      have hprod_eq : E.LFunction (r ^ k) =
          (∏ p ∈ s, ArithmeticFunction.ofPowerSeries (q p) (g p)) (r ^ k) :=
        (hs₀ s (Finset.subset_insert p₀ s₀)).symm
      have hp₀_mem : p₀ ∈ s := Finset.mem_insert_self p₀ s₀
      have hsplit_prod : ∏ p ∈ s, ArithmeticFunction.ofPowerSeries (q p) (g p) =
          ArithmeticFunction.ofPowerSeries (q p₀) (g p₀) *
            ∏ p ∈ s.erase p₀, ArithmeticFunction.ofPowerSeries (q p) (g p) :=
        (Finset.mul_prod_erase s _ hp₀_mem).symm
      have hno : ∀ p ∈ s.erase p₀, q p ≠ r := by
        intro p hp heq
        exact (Finset.ne_of_mem_erase hp) (hq_inj (heq.trans hp₀.symm))
      have heval_eq : E.LFunction (r ^ k) = PowerSeries.coeff k (g p₀) := by
        rw [hprod_eq, hsplit_prod, ArithmeticFunction.mul_apply]
        have hterm : ∀ x ∈ (r ^ k).divisorsAntidiagonal,
            ArithmeticFunction.ofPowerSeries (q p₀) (g p₀) x.1 *
              (∏ p ∈ s.erase p₀, ArithmeticFunction.ofPowerSeries (q p) (g p)) x.2 =
              if x = (r ^ k, 1) then PowerSeries.coeff k (g p₀) else 0 := by
          intro x hx
          obtain ⟨hmul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
          have hx2_dvd : x.2 ∣ r ^ k := ⟨x.1, by linarith [mul_comm x.1 x.2]⟩
          obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hr).mp hx2_dvd
          rw [hj, finset_prod_ofPowerSeries_eval_prime_pow (s.erase p₀) q g
            (fun p _ ↦ hq_prime p) (fun p _ ↦ hg_const p) hr hno j]
          cases j with
          | zero =>
            have hx2 : x.2 = 1 := by simpa using hj
            have hx1 : x.1 = r ^ k := by simpa [hx2] using hmul
            have hxeq : x = (r ^ k, 1) := Prod.ext hx1 hx2
            rw [if_pos rfl, mul_one, if_pos hxeq, hx1, ← hp₀,
              ArithmeticFunction.ofPowerSeries_apply_pow (hq_prime p₀).one_lt]
          | succ j =>
            have hxne : x ≠ (r ^ k, 1) := by
              intro h
              have := congr_arg Prod.snd h
              rw [hj] at this
              exact (Nat.one_lt_pow (Nat.succ_ne_zero j) hr.one_lt).ne' this
            simp [hxne]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos]
        rw [Nat.mem_divisorsAntidiagonal]
        exact ⟨mul_one _, pow_ne_zero k hr.ne_zero⟩
      rw [heval_eq]
      simpa [g, q, hp₀] using localPowerSeries_coeff_bound E p₀ k
    · have hprod_eq : E.LFunction (r ^ k) =
          (∏ p ∈ s₀, ArithmeticFunction.ofPowerSeries (q p) (g p)) (r ^ k) :=
        (hs₀ s₀ le_rfl).symm
      have hno : ∀ p ∈ s₀, q p ≠ r := fun p _ heq ↦ hex ⟨p, heq⟩
      rw [hprod_eq, finset_prod_ofPowerSeries_eval_prime_pow s₀ q g
        (fun p _ ↦ hq_prime p) (fun p _ ↦ hg_const p) hr hno k]
      cases k with
      | zero => simp
      | succ k => simp; positivity
  -- Combine prime-power bounds via multiplicativity of E.LFunction, d(n), and √n
  induction n using Nat.recOnPrimeCoprime with
  | zero => exact absurd rfl hn
  | prime_pow r k hr =>
    have hcard_div : (r ^ k).divisors.card = k + 1 := by
      rw [Nat.divisors_prime_pow hr, Finset.card_map, Finset.card_range]
    have hsqrt : Real.sqrt ((r ^ k : ℕ) : ℝ) = Real.sqrt (r : ℝ) ^ k := by
      rw [Nat.cast_pow]
      clear hn hcard_div
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg (Nat.cast_nonneg r) k), ih, pow_succ]
    rw [hcard_div, Nat.cast_add, Nat.cast_one, hsqrt]
    exact hprime_pow r hr k
  | coprime a b ha hb hcop iha ihb =>
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    have hgcd_split : ∀ d, d ∣ a * b → d = d.gcd a * d.gcd b := by
      intro d hd
      have h1 : d.gcd (a * b) = d := Nat.gcd_eq_left hd
      have h2 : d.gcd (a * b) = d.gcd a * d.gcd b := by
        rw [Nat.Coprime.gcd_mul d hcop]
      exact h1.symm.trans h2
    have hcard_mul : (a * b).divisors.card = a.divisors.card * b.divisors.card := by
      rw [← Finset.card_product]
      refine Finset.card_bij (fun d _ ↦ (d.gcd a, d.gcd b)) (fun d hd ↦ ?_)
        (fun d₁ hd₁ d₂ hd₂ h ↦ ?_) (fun p hp ↦ ?_)
      · rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors]
        exact ⟨⟨Nat.gcd_dvd_right d a, ha0⟩, ⟨Nat.gcd_dvd_right d b, hb0⟩⟩
      · have hf := congr_arg Prod.fst h
        have hs := congr_arg Prod.snd h
        dsimp only at hf hs
        rw [hgcd_split d₁ (Nat.mem_divisors.mp hd₁).1, hgcd_split d₂ (Nat.mem_divisors.mp hd₂).1,
          hf, hs]
      · rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hp
        refine ⟨p.1 * p.2, Nat.mem_divisors.mpr ⟨mul_dvd_mul hp.1.1 hp.2.1, mul_ne_zero ha0 hb0⟩, ?_⟩
        have hcp1 : p.2.Coprime a := (hcop.coprime_dvd_right hp.2.1).symm
        have hcp2 : p.1.Coprime b := hcop.coprime_dvd_left hp.1.1
        ext
        · dsimp only
          rw [Nat.Coprime.gcd_mul_right_cancel p.1 hcp1, Nat.gcd_eq_left hp.1.1]
        · dsimp only
          rw [mul_comm p.1 p.2, Nat.Coprime.gcd_mul_right_cancel p.2 hcp2, Nat.gcd_eq_left hp.2.1]
    rw [hmult.map_mul_of_coprime hcop, Int.cast_mul, abs_mul,
      hcard_mul, Nat.cast_mul, Nat.cast_mul,
      Real.sqrt_mul (Nat.cast_nonneg a)]
    calc |(E.LFunction a : ℝ)| * |(E.LFunction b : ℝ)|
        ≤ (((Nat.divisors a).card : ℝ) * Real.sqrt (a : ℝ)) *
            (((Nat.divisors b).card : ℝ) * Real.sqrt (b : ℝ)) :=
          mul_le_mul (iha ha0) (ihb hb0) (abs_nonneg _) (by positivity)
      _ = ((Nat.divisors a).card : ℝ) * ((Nat.divisors b).card : ℝ) *
            (Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ)) := by ring

end BSDSub2

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R4_H2_R1.H1 := by
  intro E hE σ hσ
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    (BSDSub2.summable_divisors_mul_sqrt_div_rpow hσ)
  have hnorm : ‖(E.LFunction n : ℂ)‖ = |(E.LFunction n : ℝ)| := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  exact div_le_div_of_nonneg_right (BSDSub2.lFunction_bound E n) (by positivity)
