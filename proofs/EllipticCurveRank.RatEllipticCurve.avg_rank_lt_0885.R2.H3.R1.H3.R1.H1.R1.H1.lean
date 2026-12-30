import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @benfavre

/-! A finite residue sieve and integral bound for the positive discriminant locus. -/

-- Credit: @bigdegenenergy

noncomputable section

open EllipticCurveRank Filter

namespace OMA.P_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H3_R1_H1_R1_H1

instance {Y : ℕ} (p : Nat.primesBelow Y) : NeZero p.1 :=
  ⟨(Nat.prime_of_mem_primesBelow p.2).ne_zero⟩

def pp (Y : ℕ) : ℕ := ∏ p ∈ Nat.primesBelow Y, p

lemma crt (Y k a b : ℕ) (hq : a / pp Y ^ k = b / pp Y ^ k)
    (hr : ∀ p : Nat.primesBelow Y, (a : ZMod (p.1 ^ k)) = b) : a = b := by
  rw [pp, ← Finset.prod_coe_sort, ← Finset.prod_pow] at hq
  refine Nat.ext_div_modEq hq ((ZMod.natCast_eq_natCast_iff _ _ _).mp ((ZMod.prodEquivPi _
    fun p q h => Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primesBelow p.2)
      (Nat.prime_of_mem_primesBelow q.2) (Subtype.coe_injective.ne h)).injective
    (funext fun p => ?_)))
  rw [map_natCast, map_natCast]
  exact hr p

def sl : ℝ := 2 * 3 ^ (-3 / 2 : ℝ)

def cols (i : ℕ) := ⌊sl * (1 + (i : ℝ)) ^ (3 / 2 : ℝ)⌋₊ + 1

lemma col_lt (d a b : ℕ) (hd : 0 < d) (hab : 27 * b ^ 2 ≤ 4 * a ^ 3) :
    b / d ^ 6 < cols (a / d ^ 4) := by
  have h : 27 * (b / d ^ 6) ^ 2 ≤ 4 * (1 + a / d ^ 4) ^ 3 := by
    refine Nat.le_of_mul_le_mul_right ?_ (pow_pos hd 12)
    calc _ = 27 * (b / d ^ 6 * d ^ 6) ^ 2 := by ring
      _ ≤ 27 * b ^ 2 := by gcongr; exact Nat.div_mul_le_self _ _
      _ ≤ 4 * a ^ 3 := hab
      _ ≤ 4 * (d ^ 4 * (a / d ^ 4 + 1)) ^ 3 := by
        gcongr; exact (Nat.lt_mul_div_succ _ (pow_pos hd 4)).le
      _ = _ := by ring
  refine Nat.lt_succ_of_le (Nat.le_floor
    (le_of_pow_le_pow_left₀ two_ne_zero (by unfold sl; positivity) ?_))
  rw [sl, mul_pow, mul_pow, ← Real.rpow_mul_natCast (by norm_num),
    ← Real.rpow_mul_natCast (by positivity)]
  norm_num
  rw [← @Nat.cast_le ℝ] at h
  push_cast at h
  linarith

lemma grid (ε : ℝ) (hε : 0 < ε) : ∀ᶠ X : ℝ in atTop,
    ∑ i ∈ Finset.range (⌊X⌋₊ + 1), (cols i : ℝ) ≤ (1 + ε) * (sl * (2 / 5)) * X ^ (5 / 2 : ℝ) := by
  have hs : 0 < sl := by unfold sl; positivity
  have h := (((((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_id).const_add 1).rpow_const
    (p := 5 / 2) (Or.inr (by norm_num))).const_mul (sl * (2 / 5))).add
    (tendsto_rpow_neg_atTop (y := 3 / 2) (by norm_num)) |>.add
    (tendsto_rpow_neg_atTop (y := 5 / 2) (by norm_num))
  norm_num at h
  filter_upwards [h.eventually_le_const (u := (1 + ε) * (sl * (2 / 5)))
    (by nlinarith [mul_pos hε hs]), eventually_gt_atTop 0] with X hX h0
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hX (Real.rpow_nonneg h0.le _))
  have e : (1 + 2 / X) * X = X + 2 := by field_simp
  rw [add_mul, add_mul, mul_assoc, ← Real.mul_rpow (by positivity) h0.le, ← Real.rpow_add h0,
    ← Real.rpow_add h0, e]
  norm_num
  have hsum := MonotoneOn.sum_le_integral (x₀ := 1) (a := ⌊X⌋₊ + 1)
    ((Real.monotoneOn_rpow_Ici_of_exponent_nonneg (r := 3 / 2) (by norm_num)).mono
      fun x hx => zero_le_one.trans hx.1)
  rw [integral_rpow (Or.inl (by norm_num))] at hsum
  have hf := Nat.floor_le h0.le
  have hpow : (1 + (⌊X⌋₊ + 1 : ℝ)) ^ (5 / 2 : ℝ) ≤ (X + 2) ^ (5 / 2 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  refine (Finset.sum_le_sum (g := fun i : ℕ => sl * (1 + (i : ℝ)) ^ (3 / 2 : ℝ) + 1)
    fun i _ => ?_).trans ?_
  · rw [cols, Nat.cast_add_one]
    exact add_le_add_left (Nat.floor_le (by positivity)) 1
  · norm_num [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum ⊢
    nlinarith [mul_le_mul_of_nonneg_left hsum hs.le,
      mul_le_mul_of_nonneg_left hpow (show 0 ≤ sl * (2 / 5) by positivity)]

end OMA.P_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H3_R1_H1_R1_H1

open OMA.P_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H3_R1_H1_R1_H1 in
theorem OMA.solution :
    OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H3_R1_H1_R1.H1 := by
  intro Y ε hε
  let X (H : ℕ) : ℝ := ((H : ℝ) / 4) ^ (3⁻¹ : ℝ) / (pp Y : ℝ) ^ 4
  have hpp : 0 < pp Y := Finset.prod_pos fun _ h => (Nat.prime_of_mem_primesBelow h).pos
  have ht : Tendsto X atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num)).comp
      (tendsto_natCast_atTop_atTop.atTop_div_const four_pos)).atTop_div_const (by positivity)
  have neg : ∀ E : RatEllipticCurve, 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0 → E.A < 0 := fun E h =>
    (Odd.pow_neg_iff (n := 3) (by decide)).1 (by nlinarith [sq_nonneg E.B])
  filter_upwards [ht.eventually (grid ε hε)] with H hH
  refine (Nat.cast_le.2 (Set.ncard_le_ncard_of_injOn
    (t := SetLike.coe (((Finset.univ : Finset Bool) ×ˢ (Finset.range (⌊X H⌋₊ + 1)).sigma
      fun i => Finset.range (cols i)) ×ˢ Fintype.piFinset fun p : Nat.primesBelow Y =>
        ({0}ᶜ : Finset (ZMod (p.1 ^ 4) × ZMod (p.1 ^ 6)))))
    (fun E => ((decide (0 ≤ E.B), ⟨E.A.natAbs / pp Y ^ 4, E.B.natAbs / pp Y ^ 6⟩),
      fun p => (E.A.natAbs, E.B.natAbs)))
    ?_ ?_)).trans ?_
  · rintro E ⟨hE, -, -, hΔ⟩
    have hA := neg E hΔ
    have hab : 27 * E.B.natAbs ^ 2 ≤ 4 * E.A.natAbs ^ 3 := by
      zify
      rw [sq_abs, abs_of_neg hA]
      nlinarith
    have ha : 4 * E.A.natAbs ^ 3 ≤ H := (le_max_left _ _).trans hE
    refine Finset.mk_mem_product (Finset.mk_mem_product (Finset.mem_univ _) (Finset.mem_sigma.2
      ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor (Nat.cast_div_le.trans ?_))),
        Finset.mem_range.2 (col_lt _ _ _ hpp hab)⟩))
      (Fintype.mem_piFinset.2 fun p => Finset.mem_compl.2 fun h => E.reduced p.1 (Nat.prime_of_mem_primesBelow p.2) ?_)
    · push_cast
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) three_pos,
        le_div_iff₀' four_pos]
      exact_mod_cast ha
    · simp only [Finset.mem_singleton, Prod.mk_eq_zero, ZMod.natCast_eq_zero_iff,
        ← Int.natCast_dvd] at h
      exact_mod_cast h
  · rintro E ⟨-, -, -, hE⟩ F ⟨-, -, -, hF⟩ h
    simp only [Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq, decide_eq_decide] at h
    obtain ⟨⟨hs, ha, hb⟩, hr⟩ := h
    have := crt Y 4 _ _ ha fun p => congrArg Prod.fst (congrFun hr p)
    have := crt Y 6 _ _ hb fun p => congrArg Prod.snd (congrFun hr p)
    have := neg E hE
    have := neg F hF
    obtain ⟨h1, h2⟩ : E.A = F.A ∧ E.B = F.B := by omega
    cases E
    cases F
    congr
  · rw [Set.ncard_coe_finset]
    simp [Finset.card_compl, ← pow_add]
    have hC : ∏ p ∈ (Nat.primesBelow Y).attach, ((p.1 ^ 10 - 1 : ℕ) : ℝ) =
        (pp Y : ℝ) ^ 10 * ∏ p ∈ Nat.primesBelow Y, (1 - ((p : ℝ) ^ 10)⁻¹) := by
      rw [pp, Nat.cast_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib,
        ← Finset.prod_attach (Nat.primesBelow Y)]
      refine Finset.prod_congr rfl fun p _ => ?_
      have := NeZero.pos p.1
      rw [Nat.cast_pred (by positivity)]
      push_cast
      field_simp
    have hX : X H ^ (5 / 2 : ℝ) = (H : ℝ) ^ (5 / 6 : ℝ) / 4 ^ (5 / 6 : ℝ) / (pp Y : ℝ) ^ 10 := by
      dsimp only [X]
      rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast_mul (Nat.cast_nonneg _),
        Real.div_rpow (Nat.cast_nonneg _) (by norm_num)]
      norm_num
    have h8 : (2 : ℝ) ^ (4 / 3 : ℝ) = 8 / 4 ^ (5 / 6 : ℝ) := by
      rw [eq_div_iff (by positivity), show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num,
        ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
      norm_num
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH zero_le_two)
      (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)).trans_eq ?_
    rw [hC, hX, sl, h8]
    field_simp
    ring

end
