import OMAReductions.R_mo_48669_c2_R1

/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Authors: Jason Hickey, Claude
Released under the Apache License 2.0 as described in the repository LICENSE.
选自 https://github.com/jyh/salt/tree/eb3349e44a748f605c99826d5140cfdf061c75e8
按引理依赖裁剪和重组，调整了证明及其接口，以适配 Lean 4.33.1。
-/

section
open DirichletCharacter

def OMA_H1_H1_prop : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 →
      ∀ {β : ℝ}, LFunction χ (β : ℂ) = 0 → β < 1 → β ≤ 1 - C / (q : ℝ) ^ ε

def OMA_H1_H2_prop : Prop :=
  let psi1Chi := fun {q : ℕ} (x : ℝ) (χ : DirichletCharacter ℂ q) =>
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) * ((x : ℂ) - n)
  (∃ c₄ K₄ : ℝ, 0 < c₄ ∧ 0 < K₄ ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ≠ 1 →
        ∀ {x T : ℝ}, 3 ≤ x → T = Real.exp (Real.sqrt (Real.log x)) →
          Real.log ((q : ℝ) * (T + 4)) ≤ 2 * Real.sqrt (Real.log x) →
          (‖psi1Chi x χ‖ ≤ K₄ * x ^ 2 * Real.exp (-(c₄ * Real.sqrt (Real.log x))))
          ∨ (∃ β₁ : ℝ, LFunction χ (β₁ : ℂ) = 0 ∧
              analyticOrderAt (LFunction χ) (β₁ : ℂ) = 1 ∧ χ ^ 2 = 1 ∧
              (9 / 10 ≤ β₁ ∧ β₁ < 1) ∧
              1 - (1 / 5000) / Real.log (4 * (q : ℝ)) ≤ β₁ ∧
              ‖psi1Chi x χ + (x : ℂ) ^ ((β₁ : ℂ) + 1) / ((β₁ : ℂ) * ((β₁ : ℂ) + 1))‖
                ≤ K₄ * x ^ 2 * Real.exp (-(c₄ * Real.sqrt (Real.log x))))) ∧
  (∃ c₄ K₄ : ℝ, 0 < c₄ ∧ 0 < K₄ ∧
      ∀ (q : ℕ) [NeZero q], ∀ {x T : ℝ}, 3 ≤ x → T = Real.exp (Real.sqrt (Real.log x)) →
        Real.log ((q : ℝ) * (T + 4)) ≤ 2 * Real.sqrt (Real.log x) →
        ‖psi1Chi x (1 : DirichletCharacter ℂ q) - (x : ℂ) ^ 2 / 2‖
          ≤ K₄ * x ^ 2 * Real.exp (-(c₄ * Real.sqrt (Real.log x))))
end

-- Salt.LS.PsiDefs
section
namespace Salt.LS
open ArithmeticFunction
noncomputable def psiChi {q : ℕ} (x : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Finset.Icc 1 x, (vonMangoldt n : ℂ) * χ (n : ZMod q)
noncomputable def psiAP (x q a : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 x).filter (fun n => n % q = a % q), vonMangoldt n
noncomputable def psiTot (x : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 x, vonMangoldt n
end Salt.LS
end

-- Salt.SW.Defs
section
namespace Salt.SW
open Salt.LS ArithmeticFunction Finset ComplexConjugate
noncomputable def psi1Chi {q : ℕ} (x : ℝ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ (n : ZMod q) * ((x : ℂ) - n)
noncomputable def psi1AP (x : ℝ) (q a : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % q = a % q), vonMangoldt n * (x - n)
noncomputable def psiAPr (x : ℝ) (q a : ℕ) : ℝ := psiAP ⌊x⌋₊ q a
theorem psi1Chi_eq_sum_psi1AP {q : ℕ} [NeZero q] (x : ℝ) (χ : DirichletCharacter ℂ q) :
    psi1Chi x χ
      = ∑ a ∈ (Finset.range q).filter (Nat.Coprime q), χ (a : ZMod q) * (psi1AP x q a : ℂ) := by
  set S := (Finset.range q).filter (Nat.Coprime q) with hS
  have hmaps : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, n % q ∈ Finset.range q := fun n _ =>
    Finset.mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne q)))
  have step1 : psi1Chi x χ = ∑ a ∈ Finset.range q, χ (a : ZMod q) * (psi1AP x q a : ℂ) := by
    rw [psi1Chi, ← Finset.sum_fiberwise_of_maps_to hmaps
      (fun n => (vonMangoldt n : ℂ) * χ (n : ZMod q) * ((x : ℂ) - n))]
    refine Finset.sum_congr rfl (fun a ha => ?_)
    have ha' : a % q = a := Nat.mod_eq_of_lt (Finset.mem_range.mp ha)
    have hcast : (psi1AP x q a : ℂ) = ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % q = a),
        (vonMangoldt n : ℂ) * ((x : ℂ) - n) := by
      unfold psi1AP
      rw [ha', Complex.ofReal_sum]
      refine Finset.sum_congr rfl (fun n _ => by push_cast; ring)
    rw [hcast, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    simp only [Finset.mem_filter] at hn
    have hnq : (n : ZMod q) = (a : ZMod q) := by rw [← ZMod.natCast_mod n q, hn.2]
    rw [hnq]; ring
  have step2 : ∑ a ∈ S, χ (a : ZMod q) * (psi1AP x q a : ℂ)
      = ∑ a ∈ Finset.range q, χ (a : ZMod q) * (psi1AP x q a : ℂ) := by
    rw [hS, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases hc : Nat.Coprime q a
    · simp [hc]
    · have hnu : ¬ IsUnit (a : ZMod q) := by
        rw [ZMod.isUnit_iff_coprime]; exact fun h => hc h.symm
      simp [hc, MulChar.map_nonunit χ hnu]
  rw [step1, ← step2]
theorem psi1_fold {q : ℕ} [NeZero q] (x : ℝ) {a : ℕ} (ha : a < q) (hcop : Nat.Coprime q a) :
    (∑ χ : DirichletCharacter ℂ q, (starRingEnd ℂ) (χ (a : ZMod q)) * psi1Chi x χ)
      = (q.totient : ℂ) * (psi1AP x q a : ℂ) := by
  set S := (Finset.range q).filter (Nat.Coprime q) with hS
  have haS : a ∈ S := by
    rw [hS, Finset.mem_filter, Finset.mem_range]; exact ⟨ha, hcop⟩
  have hau : IsUnit (a : ZMod q) := by rw [ZMod.isUnit_iff_coprime]; exact hcop.symm
  have conj_a : ∀ χ : DirichletCharacter ℂ q,
      (starRingEnd ℂ) (χ (a : ZMod q)) = χ ((a : ZMod q)⁻¹) := by
    intro χ
    have hmul : χ ((a : ZMod q)⁻¹) * χ (a : ZMod q) = 1 := by
      rw [← map_mul, (ZMod.inv_mul_eq_one_of_isUnit hau (a : ZMod q)).mpr rfl, map_one]
    have hne : χ (a : ZMod q) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hmul; exact one_ne_zero hmul.symm
    have hinv : (χ (a : ZMod q))⁻¹ * χ (a : ZMod q) = 1 := inv_mul_cancel₀ hne
    have final : χ ((a : ZMod q)⁻¹) = (χ (a : ZMod q))⁻¹ :=
      mul_right_cancel₀ hne (hmul.trans hinv.symm)
    rw [starRingEnd_apply, MulChar.star_apply', MulChar.inv_apply_eq_inv']
    exact final.symm
  calc ∑ χ : DirichletCharacter ℂ q, (starRingEnd ℂ) (χ (a : ZMod q)) * psi1Chi x χ
      = ∑ χ : DirichletCharacter ℂ q,
          χ ((a : ZMod q)⁻¹) * ∑ b ∈ S, χ (b : ZMod q) * (psi1AP x q b : ℂ) := by
        refine Finset.sum_congr rfl (fun χ _ => ?_)
        rw [conj_a χ, psi1Chi_eq_sum_psi1AP x χ]
    _ = ∑ χ : DirichletCharacter ℂ q, ∑ b ∈ S,
          (psi1AP x q b : ℂ) * (χ ((a : ZMod q)⁻¹) * χ (b : ZMod q)) := by
        refine Finset.sum_congr rfl (fun χ _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun b _ => by ring)
    _ = ∑ b ∈ S, (psi1AP x q b : ℂ) * ∑ χ : DirichletCharacter ℂ q,
          χ ((a : ZMod q)⁻¹) * χ (b : ZMod q) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun b _ => by rw [Finset.mul_sum])
    _ = ∑ b ∈ S, (psi1AP x q b : ℂ) *
          (if (a : ZMod q) = (b : ZMod q) then (q.totient : ℂ) else 0) := by
        refine Finset.sum_congr rfl (fun b _ => ?_)
        rw [DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) hau (b : ZMod q)]
    _ = ∑ b ∈ S, (psi1AP x q b : ℂ) * (if a = b then (q.totient : ℂ) else 0) := by
        refine Finset.sum_congr rfl (fun b hb => ?_)
        have hbb : b < q := Finset.mem_range.mp (Finset.mem_filter.mp (hS ▸ hb)).1
        have hcongr : ((a : ZMod q) = (b : ZMod q)) = (a = b) := by
          rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hbb]
        simp only [hcongr]
    _ = (q.totient : ℂ) * (psi1AP x q a : ℂ) := by
        rw [Finset.sum_eq_single a
          (fun b _ hne => by rw [if_neg (Ne.symm hne), mul_zero])
          (fun h => absurd haS h)]
        rw [if_pos rfl]; ring
theorem psi1AP_nonneg {x : ℝ} (hx : 0 ≤ x) (q a : ℕ) : 0 ≤ psi1AP x q a := by
  unfold psi1AP
  refine Finset.sum_nonneg (fun n hn => ?_)
  rw [Finset.mem_filter, Finset.mem_Icc] at hn
  have hnx : (n : ℝ) ≤ x := le_trans (by exact_mod_cast hn.1.2) (Nat.floor_le hx)
  exact mul_nonneg vonMangoldt_nonneg (by linarith)
theorem psi1AP_sandwich {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (q a : ℕ) :
    (y - x) * psiAPr x q a ≤ psi1AP y q a - psi1AP x q a
      ∧ psi1AP y q a - psi1AP x q a ≤ (y - x) * psiAPr y q a := by
  have hy : 0 ≤ y := le_trans hx hxy
  set Fx := (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % q = a % q) with hFx
  set Fy := (Finset.Icc 1 ⌊y⌋₊).filter (fun n => n % q = a % q) with hFy
  have hfloor : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_mono hxy
  have hsub : Fx ⊆ Fy := by
    intro n hn
    rw [hFx, Finset.mem_filter, Finset.mem_Icc] at hn
    rw [hFy, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hn.1.1, le_trans hn.1.2 hfloor⟩, hn.2⟩
  have hpsiAPr_x : psiAPr x q a = ∑ n ∈ Fx, vonMangoldt n := by rw [psiAPr, psiAP, ← hFx]
  have hpsiAPr_y : psiAPr y q a = ∑ n ∈ Fy, vonMangoldt n := by rw [psiAPr, psiAP, ← hFy]
  have hsplit : ∑ n ∈ Fy, vonMangoldt n * (y - n)
      = ∑ n ∈ Fx, vonMangoldt n * (y - n) + ∑ n ∈ Fy \ Fx, vonMangoldt n * (y - n) := by
    rw [← Finset.sum_sdiff hsub]; ring
  have hLamsplit : ∑ n ∈ Fy, vonMangoldt n
      = ∑ n ∈ Fx, vonMangoldt n + ∑ n ∈ Fy \ Fx, vonMangoldt n := by
    rw [← Finset.sum_sdiff hsub]; ring
  have hdiff : psi1AP y q a - psi1AP x q a
      = (y - x) * psiAPr x q a + ∑ n ∈ Fy \ Fx, vonMangoldt n * (y - n) := by
    have e1 : psi1AP y q a = ∑ n ∈ Fx, vonMangoldt n * (y - n)
        + ∑ n ∈ Fy \ Fx, vonMangoldt n * (y - n) := by rw [psi1AP, ← hFy]; exact hsplit
    have e2 : psi1AP x q a = ∑ n ∈ Fx, vonMangoldt n * (x - n) := by rw [psi1AP, ← hFx]
    have e3 : ∑ n ∈ Fx, vonMangoldt n * (y - n) - ∑ n ∈ Fx, vonMangoldt n * (x - n)
        = (y - x) * psiAPr x q a := by
      rw [hpsiAPr_x, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun n _ => by ring)
    rw [e1, e2]; linarith [e3]
  have hpsiAPr_diff : psiAPr y q a - psiAPr x q a = ∑ n ∈ Fy \ Fx, vonMangoldt n := by
    rw [hpsiAPr_x, hpsiAPr_y, hLamsplit]; ring
  refine ⟨?_, ?_⟩
  ·
    have hrem_nonneg : 0 ≤ ∑ n ∈ Fy \ Fx, vonMangoldt n * (y - n) := by
      refine Finset.sum_nonneg (fun n hn => ?_)
      rw [Finset.mem_sdiff, hFy, Finset.mem_filter, Finset.mem_Icc] at hn
      have hnx : (n : ℝ) ≤ y := le_trans (by exact_mod_cast hn.1.1.2) (Nat.floor_le hy)
      exact mul_nonneg vonMangoldt_nonneg (by linarith)
    linarith [hdiff]
  ·
    have hR_le : ∑ n ∈ Fy \ Fx, vonMangoldt n * (y - n)
        ≤ (y - x) * ∑ n ∈ Fy \ Fx, vonMangoldt n := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun n hn => ?_)
      rw [Finset.mem_sdiff] at hn
      obtain ⟨hnFy, hnFx⟩ := hn
      rw [hFy, Finset.mem_filter, Finset.mem_Icc] at hnFy
      have hnx_up : ⌊x⌋₊ < n := by
        by_contra h
        exact hnFx (by
          rw [hFx, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨hnFy.1.1, not_lt.mp h⟩, hnFy.2⟩)
      have hxn : (x : ℝ) ≤ n := by
        have h1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
        have h2 : (⌊x⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hnx_up)
        linarith
      have hle : y - (n : ℝ) ≤ y - x := by linarith
      calc vonMangoldt n * (y - n) ≤ vonMangoldt n * (y - x) :=
            mul_le_mul_of_nonneg_left hle vonMangoldt_nonneg
        _ = (y - x) * vonMangoldt n := by ring
    rw [hdiff]
    have : (y - x) * ∑ n ∈ Fy \ Fx, vonMangoldt n = (y - x) * (psiAPr y q a - psiAPr x q a) := by
      rw [hpsiAPr_diff]
    nlinarith [hR_le, this]
theorem psi1AP_sub_lower {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (q a : ℕ) :
    (y - x) * psiAPr x q a ≤ psi1AP y q a - psi1AP x q a :=
  (psi1AP_sandwich hx hxy q a).1
theorem psi1AP_sub_upper {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (q a : ℕ) :
    psi1AP y q a - psi1AP x q a ≤ (y - x) * psiAPr y q a :=
  (psi1AP_sandwich hx hxy q a).2

theorem neg_logDeriv_LSeries_eq_LSeries_twist {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 1 < s.re) :
    -deriv (LSeries (fun u : ℕ ↦ (χ u : ℂ))) s / LSeries (fun u : ℕ ↦ (χ u : ℂ)) s = LSeries ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) s :=
  (DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs).symm
end Salt.SW
end

-- Salt.SW.ZeroCount
section
namespace Salt.SW
open Complex Metric DirichletCharacter

theorem LFunction_center_lower {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 2 ≤ s.re) : (1 : ℝ) / 4 ≤ ‖LFunction χ s‖ := by
  have hs1 : 1 < s.re := by linarith
  have hLS : LFunction χ s = LSeries (χ ·) s := LFunction_eq_LSeries χ hs1
  have hsum : LSeriesSummable (χ ·) s := LSeriesSummable_of_one_lt_re χ hs1
  set g : ℕ → ℂ := LSeries.term (χ ·) s with hg
  have hgsum : Summable g := hsum
  set T : ℂ := ∑' n, g (n + 2) with hT
  have hg0 : g 0 = 0 := LSeries.term_zero _ _
  have hg1 : g 1 = 1 := by rw [hg, LSeries.term_of_ne_zero (by norm_num)]; simp
  have hrange2 : (∑ i ∈ Finset.range 2, g i) = 1 := by
    simp [Finset.sum_range_succ, hg0, hg1]
  have hsum_eq : (∑ i ∈ Finset.range 2, g i) + T = ∑' n, g n := by
    rw [hT]; exact hgsum.sum_add_tsum_nat_add 2
  have hL1T : LFunction χ s = 1 + T := by
    rw [hLS]
    have hdef : LSeries (χ ·) s = ∑' n, g n := rfl
    rw [hdef, ← hsum_eq, hrange2]
  have hterm_le : ∀ n : ℕ, ‖g (n + 2)‖ ≤ 1 / ((n : ℝ) + 2) ^ 2 := by
    intro n
    have hcast : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
    have hbase : (1 : ℝ) ≤ (n : ℝ) + 2 := by
      have := Nat.cast_nonneg (α := ℝ) n; linarith
    have hpow : ((n : ℝ) + 2) ^ (2 : ℝ) ≤ ((n : ℝ) + 2) ^ s.re :=
      Real.rpow_le_rpow_of_exponent_le hbase hs
    have hstep1 : ‖g (n + 2)‖ ≤ 1 / ((n : ℝ) + 2) ^ s.re := by
      rw [hg, LSeries.norm_term_eq, if_neg (by omega), hcast]
      have hnb : ‖χ ((n + 2 : ℕ) : ZMod q)‖ ≤ 1 := χ.norm_le_one _
      gcongr
    have hstep2 : (1 : ℝ) / ((n : ℝ) + 2) ^ s.re ≤ 1 / ((n : ℝ) + 2) ^ 2 := by
      rw [← Real.rpow_two]
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) 2) hpow
    exact le_trans hstep1 hstep2
  have hzsum : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := hasSum_zeta_two.summable
  have htailsum : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2) ^ 2) := by
    have h := (summable_nat_add_iff 2).mpr hzsum
    refine h.congr (fun n => ?_); congr 1; push_cast; ring
  have htailVal : (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 2) ^ 2) = Real.pi ^ 2 / 6 - 1 := by
    have hz : (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2) = Real.pi ^ 2 / 6 := hasSum_zeta_two.tsum_eq
    have hshift := hzsum.sum_add_tsum_nat_add 2
    have hr2 : (∑ i ∈ Finset.range 2, (1 : ℝ) / (i : ℝ) ^ 2) = 1 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num
    have hcong : (∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2)
        = ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 2) ^ 2 := by
      refine tsum_congr (fun n => ?_); congr 1; push_cast; ring
    rw [hr2, hcong, hz] at hshift
    linarith
  have hnormsum : Summable (fun n : ℕ => ‖g (n + 2)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le htailsum
  have hTnorm : ‖T‖ ≤ Real.pi ^ 2 / 6 - 1 := by
    calc ‖T‖ = ‖∑' n, g (n + 2)‖ := by rw [hT]
      _ ≤ ∑' n, ‖g (n + 2)‖ := norm_tsum_le_tsum_norm hnormsum
      _ ≤ ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 2) ^ 2 := hnormsum.tsum_le_tsum hterm_le htailsum
      _ = Real.pi ^ 2 / 6 - 1 := htailVal
  have heq : (1 : ℂ) + T + -T = 1 := by ring
  have hle := norm_add_le ((1 : ℂ) + T) (-T)
  rw [heq, norm_neg, norm_one] at hle
  rw [hL1T]
  have hpisq : Real.pi ^ 2 < 10.5 := by nlinarith only [Real.pi_lt_d2, Real.pi_pos]
  linarith [hle, hTnorm]
open MeromorphicOn in
theorem LFunction_zero_count_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (t₀ : ℝ) {r R M : ℝ} (hr : 0 < r) (hrR : r < R) (hM : 1 ≤ M)
    (hbnd : ∀ z ∈ sphere (2 + (t₀ : ℂ) * I) R, ‖LFunction χ z‖ ≤ M) :
    ((∑ᶠ u, divisor (LFunction χ) (closedBall (2 + (t₀ : ℂ) * I) r) u : ℤ) : ℝ)
      ≤ Real.log (4 * M) / Real.log (R / r) := by
  set c : ℂ := 2 + (t₀ : ℂ) * I with hc
  have hcre : c.re = 2 := by rw [hc]; simp
  have hRpos : 0 < R := hr.trans hrR
  have habsr : |r| = r := abs_of_pos hr
  have habsR : |R| = R := abs_of_pos hRpos
  have hcenter : (1 : ℝ) / 4 ≤ ‖LFunction χ c‖ := LFunction_center_lower χ (le_of_eq hcre.symm)
  have hcnorm : (0 : ℝ) < ‖LFunction χ c‖ := by linarith
  have hcne : LFunction χ c ≠ 0 := by
    intro h; rw [h, norm_zero] at hcnorm; exact lt_irrefl 0 hcnorm
  have hdiff : DifferentiableOn ℂ (LFunction χ) Set.univ :=
    (differentiable_LFunction hχ).differentiableOn
  have hana : AnalyticOnNhd ℂ (LFunction χ) (closedBall c |R|) :=
    (hdiff.analyticOnNhd isOpen_univ).mono (Set.subset_univ _)
  have hjensen := hana.sum_divisor_le (by rw [habsr]; exact hr) (by rw [habsr, habsR]; exact hrR)
    hM hcne (by rw [habsR]; exact hbnd)
  rw [habsr] at hjensen
  refine le_trans hjensen ?_
  have hRr : 1 < R / r := (one_lt_div hr).mpr hrR
  have hlogpos : 0 < Real.log (R / r) := Real.log_pos hRr
  have hMpos : (0 : ℝ) < M := by linarith
  have hle1 : M / ‖LFunction χ c‖ ≤ 4 * M := by
    rw [div_le_iff₀ hcnorm]; nlinarith only [hM, hcenter]
  have hlog : Real.log (M / ‖LFunction χ c‖) ≤ Real.log (4 * M) :=
    Real.log_le_log (div_pos hMpos hcnorm) hle1
  rw [div_le_div_iff_of_pos_right hlogpos]
  exact hlog
theorem norm_deriv_le_of_re_le {g : ℂ → ℂ} {M R ρ s : ℝ} {w : ℂ}
    (hM : 0 < M) (hdiff : DifferentiableOn ℂ g (ball 0 R))
    (hg0 : g 0 = 0) (hgM : ∀ z ∈ ball (0 : ℂ) R, (g z).re ≤ M)
    (hs : 0 < s) (hw : ‖w‖ ≤ ρ) (hlt : ρ + s < R) :
    ‖deriv g w‖ ≤ 2 * M * (ρ + s) / (s * (R - ρ - s)) := by
  have hρ : 0 ≤ ρ := le_trans (norm_nonneg w) hw
  have hRpos : 0 < R := by linarith
  have hmaps : Set.MapsTo g (ball (0 : ℂ) R) {z | z.re ≤ M} := fun z hz => hgM z hz
  have hsub : closedBall w s ⊆ ball (0 : ℂ) R := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball, dist_zero_right]
    have h1 : ‖z‖ ≤ ‖w‖ + ‖z - w‖ := by
      have := norm_add_le w (z - w); rwa [show w + (z - w) = z by ring] at this
    linarith
  have hdcc : DiffContOnCl ℂ g (ball w s) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball w hs.ne']
    exact hdiff.mono hsub
  have hC : ∀ z ∈ sphere w s, ‖g z‖ ≤ 2 * M * (ρ + s) / (R - ρ - s) := by
    intro z hz
    rw [mem_sphere, dist_eq_norm] at hz
    have hzball : z ∈ ball (0 : ℂ) R :=
      hsub (by rw [mem_closedBall, dist_eq_norm]; exact le_of_eq hz)
    have hbc := Complex.borelCaratheodory_zero hM hdiff hmaps hRpos hzball hg0
    have hznorm : ‖z‖ ≤ ρ + s := by
      have h1 : ‖z‖ ≤ ‖w‖ + ‖z - w‖ := by
        have := norm_add_le w (z - w); rwa [show w + (z - w) = z by ring] at this
      linarith
    have hzlt : ‖z‖ < R := by rw [mem_ball, dist_zero_right] at hzball; exact hzball
    have hd1 : (0 : ℝ) < R - ‖z‖ := by linarith
    have hd2 : (0 : ℝ) < R - ρ - s := by linarith
    calc ‖g z‖ ≤ 2 * M * ‖z‖ / (R - ‖z‖) := hbc
      _ ≤ 2 * M * (ρ + s) / (R - ρ - s) := by
          rw [div_le_div_iff₀ hd1 hd2]
          have hprod : (0 : ℝ) ≤ 2 * M * R * (ρ + s - ‖z‖) :=
            mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM.le) hRpos.le) (by linarith)
          linarith only [hprod]
  have hfin := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hs hdcc hC
  calc ‖deriv g w‖ ≤ 2 * M * (ρ + s) / (R - ρ - s) / s := hfin
    _ = 2 * M * (ρ + s) / (s * (R - ρ - s)) := by rw [div_div, mul_comm (R - ρ - s) s]
end Salt.SW
end

-- Salt.LS.Defs
section
namespace Salt.LS
open scoped BigOperators
noncomputable def e (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)
noncomputable def expSum (N : ℕ) (a : ℕ → ℂ) (α : ℝ) : ℂ :=
  ∑ n ∈ Finset.range N, a n * e (n * α)
@[simp] lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  have : e x = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
    unfold e; congr 1; push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]
@[simp] lemma e_zero : e 0 = 1 := by
  unfold e; simp
lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast; ring
@[simp] lemma e_one : e 1 = 1 := by
  have : e 1 = Complex.exp (2 * (Real.pi : ℂ) * Complex.I) := by
    unfold e; congr 1; push_cast; ring
  rw [this, Complex.exp_two_pi_mul_I]
lemma e_add_one (x : ℝ) : e (x + 1) = e x := by
  rw [e_add, e_one, mul_one]
lemma conj_e (x : ℝ) : (starRingEnd ℂ) (e x) = e (-x) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring
lemma continuous_e : Continuous e := by
  unfold e; fun_prop
lemma continuous_expSum (N : ℕ) (a : ℕ → ℂ) : Continuous (expSum N a) := by
  unfold expSum
  apply continuous_finsetSum
  intro n _
  unfold e
  fun_prop
end Salt.LS
end

-- Salt.LS.GaussSum
section
namespace Salt.LS
open scoped BigOperators
open AddChar DirichletCharacter ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
theorem gaussSum_normSq_of_primitive (hχ : χ.IsPrimitive)
    {ψ : AddChar (ZMod q) ℂ} (hψ : ψ.IsPrimitive) :
    ‖gaussSum χ ψ‖ ^ 2 = (q : ℝ) := by
  have hR : 0 < ringChar (ZMod q) := by
    rw [ZMod.ringChar_zmod_n]; exact Nat.pos_of_ne_zero (NeZero.ne q)
  have hψconj : ∀ x : ZMod q, conj (ψ x) = ψ (-x) := fun x => by
    rw [AddChar.starComp_apply hR, AddChar.inv_apply]
  have hconj : ∀ n : ZMod q, conj (χ n) = χ⁻¹ n := fun n => by
    rw [starRingEnd_apply, MulChar.star_apply']
  have hnn : ∀ n : ZMod q, χ⁻¹ n * conj (χ⁻¹ n) = χ n * conj (χ n) := fun n => by
    rw [← hconj n, Complex.conj_conj]; ring
  have hG : ∀ n : ZMod q, gaussSum χ (ψ.mulShift n) = χ⁻¹ n * gaussSum χ ψ :=
    fun n => gaussSum_mulShift_of_isPrimitive ψ hχ n
  have hexp : ∀ n : ZMod q,
      gaussSum χ (ψ.mulShift n) = ∑ a : ZMod q, χ a * ψ (n * a) := fun _ => rfl
  have Gn_conj : ∀ n : ZMod q,
      gaussSum χ (ψ.mulShift n) * conj (gaussSum χ (ψ.mulShift n))
        = ∑ a : ZMod q, ∑ b : ZMod q, χ a * conj (χ b) * ψ (n * (a - b)) := by
    intro n
    rw [hexp n, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul (starRingEnd ℂ), hψconj (n * b)]
    have hcomb : ψ (n * a) * ψ (-(n * b)) = ψ (n * (a - b)) := by
      rw [← AddChar.map_add_eq_mul, show n * a + -(n * b) = n * (a - b) from by ring]
    calc χ a * ψ (n * a) * (conj (χ b) * ψ (-(n * b)))
        = χ a * conj (χ b) * (ψ (n * a) * ψ (-(n * b))) := by ring
      _ = χ a * conj (χ b) * ψ (n * (a - b)) := by rw [hcomb]
  have hI : ∑ n : ZMod q, gaussSum χ (ψ.mulShift n) * conj (gaussSum χ (ψ.mulShift n))
      = (q : ℂ) * ∑ a : ZMod q, χ a * conj (χ a) := by
    simp_rw [Gn_conj]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    have hstep : ∀ b : ZMod q,
        ∑ n : ZMod q, χ a * conj (χ b) * ψ (n * (a - b))
          = χ a * conj (χ b) * (if a = b then (q : ℂ) else 0) := fun b => by
      rw [← Finset.mul_sum, AddChar.sum_mulShift (a - b) hψ, ZMod.card]
      congr 1
      simp only [Nat.cast_ite, Nat.cast_zero, sub_eq_zero]
    simp_rw [hstep, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq Finset.univ a (fun b => χ a * conj (χ b) * (q : ℂ))]
    rw [if_pos (Finset.mem_univ a)]
    ring
  have hII : ∑ n : ZMod q, gaussSum χ (ψ.mulShift n) * conj (gaussSum χ (ψ.mulShift n))
      = (∑ a : ZMod q, χ a * conj (χ a)) * (gaussSum χ ψ * conj (gaussSum χ ψ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hG n, map_mul, ← hnn n]
    ring
  have key : (∑ a : ZMod q, χ a * conj (χ a)) * (gaussSum χ ψ * conj (gaussSum χ ψ))
      = (q : ℂ) * ∑ a : ZMod q, χ a * conj (χ a) := by rw [← hII, hI]
  have hSumCast : (∑ a : ZMod q, χ a * conj (χ a))
      = ((∑ a : ZMod q, ‖χ a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.mul_conj']; norm_cast
  have hτ : gaussSum χ ψ * conj (gaussSum χ ψ) = ((‖gaussSum χ ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj']; norm_cast
  rw [hSumCast, hτ] at key
  have keyR : (∑ a : ZMod q, ‖χ a‖ ^ 2) * ‖gaussSum χ ψ‖ ^ 2
      = (q : ℝ) * ∑ a : ZMod q, ‖χ a‖ ^ 2 := by exact_mod_cast key
  have hS : (∑ a : ZMod q, ‖χ a‖ ^ 2) ≠ 0 := by
    have hpos : 0 < ∑ a : ZMod q, ‖χ a‖ ^ 2 := by
      apply Finset.sum_pos'
      · intro a _; positivity
      · refine ⟨1, Finset.mem_univ 1, ?_⟩
        rw [MulChar.map_one, norm_one]; norm_num
    exact ne_of_gt hpos
  have hcancel : (∑ a : ZMod q, ‖χ a‖ ^ 2) * ‖gaussSum χ ψ‖ ^ 2
      = (∑ a : ZMod q, ‖χ a‖ ^ 2) * (q : ℝ) := by rw [keyR]; ring
  exact mul_left_cancel₀ hS hcancel
theorem gaussSum_normSq (hχ : χ.IsPrimitive) :
    ‖gaussSum χ (ZMod.stdAddChar : AddChar (ZMod q) ℂ)‖ ^ 2 = (q : ℝ) :=
  gaussSum_normSq_of_primitive χ hχ (ZMod.isPrimitive_stdAddChar q)
theorem gaussSum_ne_zero (hχ : χ.IsPrimitive) :
    gaussSum χ (ZMod.stdAddChar : AddChar (ZMod q) ℂ) ≠ 0 := by
  have hnorm := gaussSum_normSq χ hχ
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  intro h
  rw [h, norm_zero] at hnorm
  have hq0 : (q : ℝ) = 0 := by rw [← hnorm]; norm_num
  linarith
omit [NeZero q] in
theorem isPrimitive_inv (hχ : χ.IsPrimitive) : χ⁻¹.IsPrimitive := by
  have h : χ⁻¹.conductor = q := by rw [DirichletCharacter.conductor_inv]; exact hχ
  exact h
theorem dirichlet_inversion (hχ : χ.IsPrimitive) (n : ZMod q) :
    ∑ a : ZMod q, χ⁻¹ a * ZMod.stdAddChar (n * a)
      = χ n * gaussSum χ⁻¹ (ZMod.stdAddChar : AddChar (ZMod q) ℂ) := by
  have hχ' : χ⁻¹.IsPrimitive := isPrimitive_inv χ hχ
  calc ∑ a : ZMod q, χ⁻¹ a * ZMod.stdAddChar (n * a)
      = gaussSum χ⁻¹ ((ZMod.stdAddChar : AddChar (ZMod q) ℂ).mulShift n) := by
        simp only [gaussSum, AddChar.mulShift_apply]
    _ = χ n * gaussSum χ⁻¹ (ZMod.stdAddChar : AddChar (ZMod q) ℂ) := by
        rw [gaussSum_mulShift_of_isPrimitive _ hχ', inv_inv]
theorem dirichlet_inversion' (hχ : χ.IsPrimitive) (n : ZMod q) :
    χ n = (gaussSum χ⁻¹ (ZMod.stdAddChar : AddChar (ZMod q) ℂ))⁻¹
        * ∑ a : ZMod q, χ⁻¹ a * ZMod.stdAddChar (n * a) := by
  have hχ' : χ⁻¹.IsPrimitive := isPrimitive_inv χ hχ
  rw [dirichlet_inversion χ hχ n, mul_comm (χ n),
    ← mul_assoc, inv_mul_cancel₀ (gaussSum_ne_zero χ⁻¹ hχ'), one_mul]
theorem stdAddChar_eq_e (a : ZMod q) :
    (ZMod.stdAddChar a : ℂ) = e ((a.val : ℝ) / q) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_eq_circleExp, Circle.coe_exp]
  unfold e
  congr 1
  push_cast
  ring
end Salt.LS
end

-- Salt.LS.Dist
section
namespace Salt.LS
noncomputable def dist₁ (x y : ℝ) : ℝ := |x - y - round (x - y)|
@[simp]
theorem dist₁_self (x : ℝ) : dist₁ x x = 0 := by simp [dist₁]
theorem dist₁_nonneg (x y : ℝ) : 0 ≤ dist₁ x y := abs_nonneg _
theorem dist₁_le_half (x y : ℝ) : dist₁ x y ≤ 1 / 2 := abs_sub_round (x - y)
theorem dist₁_le_abs (x y : ℝ) : dist₁ x y ≤ |x - y| := by
  unfold dist₁
  simpa using round_le (x - y) 0
theorem dist₁_comm (x y : ℝ) : dist₁ x y = dist₁ y x := by
  have h1 : dist₁ x y ≤ dist₁ y x := by
    have := round_le (x - y) (-round (y - x))
    have he : x - y - ((-round (y - x) : ℤ) : ℝ) = -(y - x - round (y - x)) := by
      push_cast; ring
    rw [he, abs_neg] at this
    exact this
  have h2 : dist₁ y x ≤ dist₁ x y := by
    have := round_le (y - x) (-round (x - y))
    have he : y - x - ((-round (x - y) : ℤ) : ℝ) = -(x - y - round (x - y)) := by
      push_cast; ring
    rw [he, abs_neg] at this
    exact this
  exact le_antisymm h1 h2
theorem dist₁_add_int_left (x y : ℝ) (n : ℤ) : dist₁ (x + n) y = dist₁ x y := by
  unfold dist₁
  have hxy : x + (n : ℝ) - y = (x - y) + (n : ℝ) := by ring
  rw [hxy, round_add_intCast]
  congr 1
  push_cast
  ring
theorem dist₁_add_int_right (x y : ℝ) (n : ℤ) : dist₁ x (y + n) = dist₁ x y := by
  rw [dist₁_comm x (y + n), dist₁_add_int_left y x n, dist₁_comm]
theorem dist₁_triangle (x y z : ℝ) : dist₁ x z ≤ dist₁ x y + dist₁ y z := by
  unfold dist₁
  have h1 : |x - z - round (x - z)|
      ≤ |x - z - ((round (x - y) + round (y - z) : ℤ) : ℝ)| :=
    round_le (x - z) (round (x - y) + round (y - z))
  have h2 : x - z - ((round (x - y) + round (y - z) : ℤ) : ℝ)
      = (x - y - round (x - y)) + (y - z - round (y - z)) := by push_cast; ring
  calc |x - z - round (x - z)|
      ≤ |x - z - ((round (x - y) + round (y - z) : ℤ) : ℝ)| := h1
    _ = |(x - y - round (x - y)) + (y - z - round (y - z))| := by rw [h2]
    _ ≤ |x - y - round (x - y)| + |y - z - round (y - z)| := abs_add_le _ _
theorem dist₁_eq_zero_iff (x y : ℝ) : dist₁ x y = 0 ↔ ∃ n : ℤ, x - y = n := by
  unfold dist₁
  rw [abs_eq_zero, sub_eq_zero]
  constructor
  · intro h
    exact ⟨round (x - y), h⟩
  · rintro ⟨n, hn⟩
    rw [hn, round_intCast]
end Salt.LS
end

-- Salt.BV.PolyaVinogradov
section
namespace Salt.BV
open scoped BigOperators
open Salt.LS
lemma chord (θ : ℝ) : 4 * dist₁ θ 0 ≤ ‖e θ - 1‖ := by
  have hdd : dist₁ θ 0 = |θ - (round θ : ℝ)| := by
    unfold dist₁; simp only [sub_zero]
  have hnorm : ‖e θ - 1‖ = 2 * |Real.sin (Real.pi * θ)| := by
    have he : e θ = Complex.exp (Complex.I * ((2 * Real.pi * θ : ℝ) : ℂ)) := by
      unfold e; congr 1; push_cast; ring
    rw [he, Complex.norm_exp_I_mul_ofReal_sub_one,
        show (2 * Real.pi * θ) / 2 = Real.pi * θ from by ring,
        Real.norm_eq_abs, abs_mul, abs_two]
  have hsin_eq :
      |Real.sin (Real.pi * (θ - (round θ : ℝ)))| = |Real.sin (Real.pi * θ)| := by
    rw [show Real.pi * (θ - (round θ : ℝ)) = Real.pi * θ - (round θ : ℝ) * Real.pi from by ring,
        Real.sin_sub_int_mul_pi, abs_mul, abs_zpow]
    simp
  have hsin : 2 * dist₁ θ 0 ≤ |Real.sin (Real.pi * θ)| := by
    rw [hdd, ← hsin_eq]
    have hle : |Real.pi * (θ - (round θ : ℝ))| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      have hh : |θ - (round θ : ℝ)| ≤ 1 / 2 := by rw [← hdd]; exact dist₁_le_half θ 0
      nlinarith [Real.pi_pos, hh]
    have hj := Real.mul_abs_le_abs_sin hle
    have hcompute :
        2 / Real.pi * |Real.pi * (θ - (round θ : ℝ))| = 2 * |θ - (round θ : ℝ)| := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      rw [abs_mul, abs_of_pos Real.pi_pos]
      field_simp
    rw [hcompute] at hj
    exact hj
  rw [hnorm]; linarith [hsin]
lemma geom_e_bound (θ : ℝ) (t : ℕ) (hd : 0 < dist₁ θ 0) :
    ‖∑ m ∈ Finset.range t, (e θ) ^ m‖ ≤ 1 / (2 * dist₁ θ 0) := by
  have hchord : 4 * dist₁ θ 0 ≤ ‖e θ - 1‖ := chord θ
  have hpos : 0 < ‖e θ - 1‖ := lt_of_lt_of_le (by linarith) hchord
  have hzne : e θ ≠ 1 := by
    intro h; rw [h, sub_self, norm_zero] at hpos; exact lt_irrefl 0 hpos
  have hnum : ‖(e θ) ^ t - 1‖ ≤ 2 := by
    calc ‖(e θ) ^ t - 1‖ ≤ ‖(e θ) ^ t‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_e, one_pow, norm_one]; norm_num
  have hdpos2 : (0 : ℝ) < 2 * dist₁ θ 0 := by linarith
  rw [geom_sum_eq hzne t, norm_div, div_le_iff₀ hpos]
  calc ‖(e θ) ^ t - 1‖ ≤ 2 := hnum
    _ = 1 / (2 * dist₁ θ 0) * (4 * dist₁ θ 0) := by
        rw [eq_comm, div_mul_eq_mul_div, one_mul, div_eq_iff hdpos2.ne']; ring
    _ ≤ 1 / (2 * dist₁ θ 0) * ‖e θ - 1‖ := by
        apply mul_le_mul_of_nonneg_left hchord
        exact le_of_lt (one_div_pos.mpr hdpos2)
lemma dist_lb (f k : ℕ) (hk : 0 < k) (hkf : k < f) :
    (k : ℝ) * ((f : ℝ) - k) / (f : ℝ) ^ 2 ≤ dist₁ ((k : ℝ) / (f : ℝ)) 0 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkfR : (k : ℝ) < f := by exact_mod_cast hkf
  have hf0 : (0 : ℝ) < f := by linarith
  have hfne : (f : ℝ) ≠ 0 := hf0.ne'
  have hkfpos : (0 : ℝ) < (k : ℝ) / (f : ℝ) := div_pos hkR hf0
  have key : ∀ n : ℤ,
      (k : ℝ) * ((f : ℝ) - k) / (f : ℝ) ^ 2 ≤ |(k : ℝ) / (f : ℝ) - (n : ℝ)| := by
    intro n
    have h1 : (k : ℝ) * ((f : ℝ) - k) / (f : ℝ) ^ 2 ≤ (k : ℝ) / (f : ℝ) := by
      rw [div_le_div_iff₀ (pow_pos hf0 2) hf0]
      nlinarith [mul_nonneg (sq_nonneg (k : ℝ)) hf0.le]
    have h2 : (k : ℝ) * ((f : ℝ) - k) / (f : ℝ) ^ 2 ≤ ((f : ℝ) - k) / (f : ℝ) := by
      rw [div_le_div_iff₀ (pow_pos hf0 2) hf0]
      nlinarith [mul_nonneg (sq_nonneg ((f : ℝ) - k)) hf0.le]
    rcases le_or_gt (n : ℝ) 0 with hn | hn
    · rw [abs_of_nonneg (by linarith)]
      linarith
    · have hnZ : (0 : ℤ) < n := by exact_mod_cast hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnZ
      have hkf1 : (k : ℝ) / (f : ℝ) < 1 := by rw [div_lt_one hf0]; exact hkfR
      rw [abs_of_nonpos (by linarith)]
      have hfk_eq : ((f : ℝ) - k) / (f : ℝ) = 1 - (k : ℝ) / (f : ℝ) := by field_simp
      linarith
  have hdd : dist₁ ((k : ℝ) / (f : ℝ)) 0
      = |(k : ℝ) / (f : ℝ) - (round ((k : ℝ) / (f : ℝ)) : ℝ)| := by
    unfold dist₁; simp only [sub_zero]
  rw [hdd]
  exact key (round ((k : ℝ) / (f : ℝ)))
lemma dist_pos (f k : ℕ) (hk : 0 < k) (hkf : k < f) :
    0 < dist₁ ((k : ℝ) / (f : ℝ)) 0 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkfR : (k : ℝ) < f := by exact_mod_cast hkf
  have hfkR : (0 : ℝ) < (f : ℝ) - k := by linarith
  have hf0 : (0 : ℝ) < f := by linarith
  have hBpos : (0 : ℝ) < (k : ℝ) * ((f : ℝ) - k) / (f : ℝ) ^ 2 :=
    div_pos (mul_pos hkR hfkR) (pow_pos hf0 2)
  exact lt_of_lt_of_le hBpos (dist_lb f k hk hkf)
lemma term_le (f k : ℕ) (hk : 0 < k) (hkf : k < f) :
    1 / (2 * dist₁ ((k : ℝ) / (f : ℝ)) 0)
      ≤ ((f : ℝ) / 2) * (1 / (k : ℝ) + 1 / ((f : ℝ) - k)) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkfR : (k : ℝ) < f := by exact_mod_cast hkf
  have hfkR : (0 : ℝ) < (f : ℝ) - k := by linarith
  have hf0 : (0 : ℝ) < f := by linarith
  have hlb := dist_lb f k hk hkf
  have hBpos : (0 : ℝ) < (k : ℝ) * ((f : ℝ) - k) / (f : ℝ) ^ 2 :=
    div_pos (mul_pos hkR hfkR) (pow_pos hf0 2)
  have step1 : 1 / (2 * dist₁ ((k : ℝ) / (f : ℝ)) 0)
      ≤ 1 / (2 * ((k : ℝ) * ((f : ℝ) - k) / (f : ℝ) ^ 2)) := by
    apply one_div_le_one_div_of_le
    · linarith
    · linarith
  have step2 : 1 / (2 * ((k : ℝ) * ((f : ℝ) - k) / (f : ℝ) ^ 2))
      = ((f : ℝ) / 2) * (1 / (k : ℝ) + 1 / ((f : ℝ) - k)) := by
    rw [eq_comm]
    field_simp
    ring
  rw [step2] at step1
  exact step1
lemma sum_H_le (f : ℕ) (hf : 2 ≤ f) :
    ∑ k ∈ Finset.range f,
        (if k = 0 then (0 : ℝ) else 1 / (2 * dist₁ ((k : ℝ) / (f : ℝ)) 0))
      ≤ (f : ℝ) * (1 + Real.log f) := by
  have hEq : ((harmonic (f - 1) : ℚ) : ℝ) = ∑ k ∈ Finset.Icc 1 (f - 1), (1 : ℝ) / k := by
    rw [harmonic_eq_sum_Icc]; push_cast
    apply Finset.sum_congr rfl; intro k _; rw [one_div]
  have hA : ∑ k ∈ Finset.Ico 1 f, (1 : ℝ) / k ≤ 1 + Real.log f := by
    have hIco : Finset.Ico 1 f = Finset.Icc 1 (f - 1) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [hIco, ← hEq]
    calc ((harmonic (f - 1) : ℚ) : ℝ) ≤ 1 + Real.log ((f - 1 : ℕ) : ℝ) :=
          harmonic_le_one_add_log (f - 1)
      _ ≤ 1 + Real.log f := by
          have h01 : (0 : ℝ) < ((f - 1 : ℕ) : ℝ) := by
            have : 0 < f - 1 := by omega
            exact_mod_cast this
          have hle : ((f - 1 : ℕ) : ℝ) ≤ (f : ℝ) := by exact_mod_cast Nat.sub_le f 1
          have := Real.log_le_log h01 hle
          linarith
  have hBA : ∑ k ∈ Finset.Ico 1 f, (1 : ℝ) / ((f : ℝ) - k)
      = ∑ k ∈ Finset.Ico 1 f, (1 : ℝ) / k := by
    apply Finset.sum_nbij' (fun k => f - k) (fun k => f - k)
    · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
    · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
    · intro k hk; rw [Finset.mem_Ico] at hk; omega
    · intro k hk; rw [Finset.mem_Ico] at hk; omega
    · intro k hk; rw [Finset.mem_Ico] at hk; rw [Nat.cast_sub hk.2.le]
  have hB : ∑ k ∈ Finset.Ico 1 f, (1 : ℝ) / ((f : ℝ) - k) ≤ 1 + Real.log f := by
    rw [hBA]; exact hA
  have hconv : ∀ k : ℕ,
      (if k = 0 then (0 : ℝ) else 1 / (2 * dist₁ ((k : ℝ) / (f : ℝ)) 0))
        = (if k ≠ 0 then 1 / (2 * dist₁ ((k : ℝ) / (f : ℝ)) 0) else 0) := by
    intro k; by_cases h : k = 0 <;> simp [h]
  have hrange :
      ∑ k ∈ Finset.range f,
          (if k = 0 then (0 : ℝ) else 1 / (2 * dist₁ ((k : ℝ) / (f : ℝ)) 0))
        = ∑ k ∈ Finset.Ico 1 f, 1 / (2 * dist₁ ((k : ℝ) / (f : ℝ)) 0) := by
    rw [Finset.sum_congr rfl (fun k _ => hconv k), ← Finset.sum_filter]
    congr 1
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hrange]
  calc ∑ k ∈ Finset.Ico 1 f, 1 / (2 * dist₁ ((k : ℝ) / (f : ℝ)) 0)
      ≤ ∑ k ∈ Finset.Ico 1 f, ((f : ℝ) / 2) * (1 / (k : ℝ) + 1 / ((f : ℝ) - k)) := by
        apply Finset.sum_le_sum; intro k hk
        rw [Finset.mem_Ico] at hk
        exact term_le f k hk.1 hk.2
    _ = ((f : ℝ) / 2)
        * ((∑ k ∈ Finset.Ico 1 f, (1 : ℝ) / k)
            + (∑ k ∈ Finset.Ico 1 f, (1 : ℝ) / ((f : ℝ) - k))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ ((f : ℝ) / 2) * (2 * (1 + Real.log f)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [hA, hB]
    _ = (f : ℝ) * (1 + Real.log f) := by ring
theorem polya_vinogradov {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)
    (hχ : χ.IsPrimitive) (hf : 2 ≤ f) (t : ℕ) :
    ‖∑ m ∈ Finset.range t, χ (m : ZMod f)‖ ≤ Real.sqrt f * (1 + Real.log f) := by
  haveI : Fact (1 < f) := ⟨hf⟩
  set ψ : AddChar (ZMod f) ℂ := ZMod.stdAddChar with hψ
  have hχ' : χ⁻¹.IsPrimitive := isPrimitive_inv χ hχ
  have hf0 : (0 : ℝ) < f := by
    have : 0 < f := by omega
    exact_mod_cast this
  have hA : ∑ m ∈ Finset.range t, χ (m : ZMod f)
      = (gaussSum χ⁻¹ ψ)⁻¹
        * ∑ a : ZMod f, χ⁻¹ a * (∑ m ∈ Finset.range t, ψ ((m : ZMod f) * a)) := by
    have expand : ∀ m : ℕ, χ (m : ZMod f)
        = (gaussSum χ⁻¹ ψ)⁻¹ * ∑ a : ZMod f, χ⁻¹ a * ψ ((m : ZMod f) * a) := by
      intro m
      rw [hψ]
      exact dirichlet_inversion' χ hχ (m : ZMod f)
    rw [Finset.sum_congr rfl (fun m _ => expand m), ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
  have hτnorm : ‖gaussSum χ⁻¹ ψ‖ = Real.sqrt f := by
    rw [hψ, ← Real.sqrt_sq (norm_nonneg _), gaussSum_normSq χ⁻¹ hχ']
  have hterm : ∀ a : ZMod f,
      ‖χ⁻¹ a‖ * ‖∑ m ∈ Finset.range t, ψ ((m : ZMod f) * a)‖
        ≤ (if a.val = 0 then (0 : ℝ) else 1 / (2 * dist₁ ((a.val : ℝ) / (f : ℝ)) 0)) := by
    intro a
    by_cases ha : a.val = 0
    · rw [if_pos ha]
      have ha0 : a = 0 := (ZMod.val_eq_zero a).mp ha
      have hz : χ⁻¹ a = 0 := ha0 ▸ MulChar.map_nonunit χ⁻¹ not_isUnit_zero
      simp [hz]
    · rw [if_neg ha]
      have hval_pos : 0 < a.val := Nat.pos_of_ne_zero ha
      have hval_lt : a.val < f := ZMod.val_lt a
      have hnorm_le : ‖χ⁻¹ a‖ ≤ 1 := χ⁻¹.norm_le_one a
      have hGeq : (∑ m ∈ Finset.range t, ψ ((m : ZMod f) * a))
          = ∑ m ∈ Finset.range t, (e ((a.val : ℝ) / (f : ℝ))) ^ m := by
        apply Finset.sum_congr rfl; intro m _
        rw [show ((m : ZMod f) * a) = m • a from by rw [nsmul_eq_mul],
            AddChar.map_nsmul_eq_pow, hψ, stdAddChar_eq_e]
      rw [hGeq]
      have hdpos : 0 < dist₁ ((a.val : ℝ) / (f : ℝ)) 0 := dist_pos f a.val hval_pos hval_lt
      have hgeom : ‖∑ m ∈ Finset.range t, (e ((a.val : ℝ) / (f : ℝ))) ^ m‖
          ≤ 1 / (2 * dist₁ ((a.val : ℝ) / (f : ℝ)) 0) :=
        geom_e_bound ((a.val : ℝ) / (f : ℝ)) t hdpos
      calc ‖χ⁻¹ a‖ * ‖∑ m ∈ Finset.range t, (e ((a.val : ℝ) / (f : ℝ))) ^ m‖
          ≤ 1 * (1 / (2 * dist₁ ((a.val : ℝ) / (f : ℝ)) 0)) :=
            mul_le_mul hnorm_le hgeom (norm_nonneg _) (by norm_num)
        _ = 1 / (2 * dist₁ ((a.val : ℝ) / (f : ℝ)) 0) := one_mul _
  have hinner :
      ‖∑ a : ZMod f, χ⁻¹ a * (∑ m ∈ Finset.range t, ψ ((m : ZMod f) * a))‖
        ≤ (f : ℝ) * (1 + Real.log f) := by
    calc ‖∑ a : ZMod f, χ⁻¹ a * (∑ m ∈ Finset.range t, ψ ((m : ZMod f) * a))‖
        ≤ ∑ a : ZMod f, ‖χ⁻¹ a * (∑ m ∈ Finset.range t, ψ ((m : ZMod f) * a))‖ :=
          norm_sum_le _ _
      _ = ∑ a : ZMod f, ‖χ⁻¹ a‖ * ‖∑ m ∈ Finset.range t, ψ ((m : ZMod f) * a)‖ := by
          simp_rw [norm_mul]
      _ ≤ ∑ a : ZMod f,
            (if a.val = 0 then (0 : ℝ) else 1 / (2 * dist₁ ((a.val : ℝ) / (f : ℝ)) 0)) := by
          apply Finset.sum_le_sum; intro a _; exact hterm a
      _ = ∑ k ∈ Finset.range f,
            (if k = 0 then (0 : ℝ) else 1 / (2 * dist₁ ((k : ℝ) / (f : ℝ)) 0)) := by
          apply Finset.sum_nbij' (fun a : ZMod f => a.val) (fun k : ℕ => (k : ZMod f))
          · intro a _; exact Finset.mem_range.mpr (ZMod.val_lt a)
          · intro k _; exact Finset.mem_univ _
          · intro a _; exact ZMod.natCast_zmod_val a
          · intro k hk; exact ZMod.val_cast_of_lt (Finset.mem_range.mp hk)
          · intro a _; rfl
      _ ≤ (f : ℝ) * (1 + Real.log f) := sum_H_le f hf
  have hspos : 0 < Real.sqrt f := Real.sqrt_pos.mpr hf0
  have hs : Real.sqrt f * Real.sqrt f = f := Real.mul_self_sqrt hf0.le
  have hsinv : (Real.sqrt f)⁻¹ * (f : ℝ) = Real.sqrt f := by
    rw [inv_mul_eq_div, div_eq_iff hspos.ne']; exact hs.symm
  rw [hA, norm_mul, norm_inv, hτnorm]
  calc (Real.sqrt f)⁻¹
        * ‖∑ a : ZMod f, χ⁻¹ a * (∑ m ∈ Finset.range t, ψ ((m : ZMod f) * a))‖
      ≤ (Real.sqrt f)⁻¹ * ((f : ℝ) * (1 + Real.log f)) := by
        apply mul_le_mul_of_nonneg_left hinner
        exact le_of_lt (inv_pos.mpr hspos)
    _ = Real.sqrt f * (1 + Real.log f) := by
        rw [← mul_assoc, hsinv]
theorem polya_vinogradov_sup' {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)
    (hχ : χ.IsPrimitive) (hf : 2 ≤ f) (T : ℕ) :
    (Finset.range (T + 1)).sup' Finset.nonempty_range_add_one
        (fun t => ‖∑ m ∈ Finset.range t, χ (m : ZMod f)‖)
      ≤ Real.sqrt f * (1 + Real.log f) := by
  rw [Finset.sup'_le_iff]
  intro t _
  exact polya_vinogradov χ hχ hf t
end Salt.BV
end

-- Salt.SW.Growth
section
namespace Salt.SW
open Complex Metric Filter Finset MeasureTheory DirichletCharacter Salt.BV
open scoped Topology
noncomputable def growthTerm {f : ℕ} (χ : DirichletCharacter ℂ f) (s : ℂ) (i : ℕ) : ℂ :=
  (∑ k ∈ Finset.range (i + 1), χ (k : ZMod f)) * ((i : ℂ) ^ (-s) - ((i : ℂ) + 1) ^ (-s))
lemma sqrtlog_nonneg {f : ℕ} (hf : 2 ≤ f) : (0 : ℝ) ≤ Real.sqrt f * (1 + Real.log f) := by
  have hlog : (0 : ℝ) ≤ Real.log f := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ f))
  exact mul_nonneg (Real.sqrt_nonneg _) (by linarith)
variable {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)
lemma cpow_diff_bound (s : ℂ) (hσ : 0 < s.re) {i : ℕ} (hi : 1 ≤ i) :
    ‖(i : ℂ) ^ (-s) - ((i : ℂ) + 1) ^ (-s)‖ ≤ ‖s‖ * (i : ℝ) ^ (-(s.re + 1)) := by
  have hi0 : (0 : ℝ) < i := by exact_mod_cast hi
  have hs0 : s ≠ 0 := by intro h; rw [h] at hσ; simp at hσ
  have hsne : (-s) ≠ 0 := neg_ne_zero.mpr hs0
  set φ : ℝ → ℂ := fun t => (t : ℂ) ^ (-s) with hφ
  have hderiv : ∀ t ∈ Set.Icc (i : ℝ) ((i : ℝ) + 1),
      HasDerivWithinAt φ ((-s) * (t : ℂ) ^ (-s - 1)) (Set.Icc (i : ℝ) ((i : ℝ) + 1)) t := by
    intro t ht
    have htpos : (0 : ℝ) < t := lt_of_lt_of_le hi0 (Set.mem_Icc.mp ht).1
    exact (hasDerivAt_ofReal_cpow_const htpos.ne' hsne).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc (i : ℝ) ((i : ℝ) + 1),
      ‖(-s) * (t : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * (i : ℝ) ^ (-(s.re + 1)) := by
    intro t ht
    have htpos : (0 : ℝ) < t := lt_of_lt_of_le hi0 (Set.mem_Icc.mp ht).1
    have hti : (i : ℝ) ≤ t := (Set.mem_Icc.mp ht).1
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos htpos]
    have hre : (-s - 1).re = -(s.re + 1) := by
      rw [Complex.sub_re, Complex.neg_re, Complex.one_re]; ring
    rw [hre]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg s)
    exact Real.rpow_le_rpow_of_nonpos hi0 hti (by linarith)
  have hmvt := (convex_Icc (i : ℝ) ((i : ℝ) + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
  have e1 : φ ((i : ℝ) + 1) = ((i : ℂ) + 1) ^ (-s) := by
    change ((((i : ℝ) + 1 : ℝ)) : ℂ) ^ (-s) = ((i : ℂ) + 1) ^ (-s)
    push_cast; ring_nf
  have e2 : φ (i : ℝ) = (i : ℂ) ^ (-s) := by
    change (((i : ℝ) : ℝ) : ℂ) ^ (-s) = (i : ℂ) ^ (-s)
    rw [Complex.ofReal_natCast]
  rw [e1, e2] at hmvt
  simp only [show ((i : ℝ) + 1) - (i : ℝ) = 1 from by ring, norm_one, mul_one] at hmvt
  rw [norm_sub_rev]
  exact hmvt
lemma growthTerm_norm_le (hχ : χ.IsPrimitive) (hf : 2 ≤ f) (s : ℂ) (hσ : 0 < s.re) (i : ℕ) :
    ‖growthTerm χ s i‖ ≤ Real.sqrt f * (1 + Real.log f) * ‖s‖ * (i : ℝ) ^ (-(s.re + 1)) := by
  haveI : Fact (1 < f) := ⟨by omega⟩
  rcases Nat.eq_zero_or_pos i with hi | hi
  · subst hi
    have h0 : (∑ k ∈ Finset.range (0 + 1), χ (k : ZMod f)) = 0 := by
      have hchi0 : χ (0 : ZMod f) = 0 := MulChar.map_nonunit χ not_isUnit_zero
      simp [hchi0]
    have hRHS : Real.sqrt (f : ℝ) * (1 + Real.log f) * ‖s‖
        * ((0 : ℕ) : ℝ) ^ (-(s.re + 1)) = 0 := by
      rw [Nat.cast_zero, Real.zero_rpow (by intro h; nlinarith [hσ]), mul_zero]
    rw [hRHS]
    simp only [growthTerm, h0, zero_mul, norm_zero, le_refl]
  · have hb := cpow_diff_bound s hσ hi
    have hpc := polya_vinogradov χ hχ hf (i + 1)
    rw [growthTerm, norm_mul]
    calc ‖∑ k ∈ Finset.range (i + 1), χ (k : ZMod f)‖
            * ‖(i : ℂ) ^ (-s) - ((i : ℂ) + 1) ^ (-s)‖
        ≤ (Real.sqrt f * (1 + Real.log f)) * (‖s‖ * (i : ℝ) ^ (-(s.re + 1))) :=
          mul_le_mul hpc hb (norm_nonneg _) (sqrtlog_nonneg hf)
      _ = Real.sqrt f * (1 + Real.log f) * ‖s‖ * (i : ℝ) ^ (-(s.re + 1)) := by ring
lemma growthTerm_summable (hχ : χ.IsPrimitive) (hf : 2 ≤ f) (s : ℂ) (hσ : 0 < s.re) :
    Summable (growthTerm χ s) := by
  have hdom : Summable
      (fun i : ℕ => Real.sqrt (f : ℝ) * (1 + Real.log f) * ‖s‖ * (i : ℝ) ^ (-(s.re + 1))) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left _
  have hns : Summable (fun i => ‖growthTerm χ s i‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun i => growthTerm_norm_le χ hχ hf s hσ i) hdom
  exact hns.of_norm
lemma dser_tsum_le (s : ℂ) (hσ : 0 < s.re) :
    ∑' (i : ℕ), (i : ℝ) ^ (-(s.re + 1)) ≤ 1 + 1 / s.re := by
  set σ := s.re with hσdef
  set g : ℕ → ℝ := fun i => (i : ℝ) ^ (-(σ + 1)) with hg
  have hexp : -(σ + 1) < -1 := by linarith
  have hsummable : Summable g := Real.summable_nat_rpow.mpr hexp
  have hshift := hsummable.sum_add_tsum_nat_add 2
  have hr2 : (∑ i ∈ Finset.range 2, g i) = 1 := by
    rw [hg]
    rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.cast_zero, Nat.cast_one,
      Real.zero_rpow (by linarith), Real.one_rpow]
    ring
  have hpartial : ∀ n : ℕ, ∑ i ∈ Finset.range n, g (i + 2) ≤ 1 / σ := by
    intro n
    have hanti : AntitoneOn (fun x : ℝ => x ^ (-(σ + 1))) (Set.Icc (1 : ℝ) (1 + (n : ℝ))) :=
      (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by linarith)).mono (by
        intro x hx; exact lt_of_lt_of_le one_pos (Set.mem_Icc.mp hx).1)
    have hcmp := hanti.sum_le_integral
    have hL : (∑ i ∈ Finset.range n, g (i + 2))
        = ∑ i ∈ Finset.range n, (fun x : ℝ => x ^ (-(σ + 1))) (1 + ((i + 1 : ℕ) : ℝ)) := by
      apply Finset.sum_congr rfl; intro i _
      change ((i + 2 : ℕ) : ℝ) ^ (-(σ + 1)) = (1 + ((i + 1 : ℕ) : ℝ)) ^ (-(σ + 1))
      congr 1; push_cast; ring
    rw [hL]
    refine le_trans hcmp ?_
    have h1n : (1 : ℝ) ≤ 1 + (n : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg n)
    rw [intervalIntegral.integral_of_le h1n]
    have hIoi : IntegrableOn (fun x : ℝ => x ^ (-(σ + 1))) (Set.Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt hexp one_pos
    have hmono : ∫ x in Set.Ioc (1 : ℝ) (1 + (n : ℝ)), x ^ (-(σ + 1))
        ≤ ∫ x in Set.Ioi (1 : ℝ), x ^ (-(σ + 1)) := by
      apply setIntegral_mono_set hIoi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        exact Real.rpow_nonneg (le_of_lt (lt_trans one_pos hx)) _
      · exact Filter.Eventually.of_forall (fun x hx => Set.Ioc_subset_Ioi_self hx)
    refine le_trans hmono (le_of_eq ?_)
    rw [integral_Ioi_rpow_of_lt hexp one_pos, show -(σ + 1) + 1 = -σ from by ring, Real.one_rpow]
    field_simp
  have htail : ∑' (i : ℕ), g (i + 2) ≤ 1 / σ :=
    Real.tsum_le_of_sum_range_le (fun i => Real.rpow_nonneg (by positivity) _) hpartial
  rw [hr2] at hshift
  rw [← hshift]
  linarith [htail]
lemma norm_growthSum_le (hχ : χ.IsPrimitive) (hf : 2 ≤ f) (s : ℂ) (hσ : 0 < s.re) :
    ‖∑' i, growthTerm χ s i‖ ≤ Real.sqrt f * (1 + Real.log f) * ‖s‖ * (1 + 1 / s.re) := by
  have hdom : Summable
      (fun i : ℕ => Real.sqrt (f : ℝ) * (1 + Real.log f) * ‖s‖ * (i : ℝ) ^ (-(s.re + 1))) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left _
  have hns : Summable (fun i => ‖growthTerm χ s i‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun i => growthTerm_norm_le χ hχ hf s hσ i) hdom
  have hBnn : (0 : ℝ) ≤ Real.sqrt (f : ℝ) * (1 + Real.log f) := sqrtlog_nonneg hf
  calc ‖∑' i, growthTerm χ s i‖
      ≤ ∑' i, ‖growthTerm χ s i‖ := norm_tsum_le_tsum_norm hns
    _ ≤ ∑' (i : ℕ), Real.sqrt (f : ℝ) * (1 + Real.log f) * ‖s‖ * (i : ℝ) ^ (-(s.re + 1)) :=
        hns.tsum_le_tsum (fun i => growthTerm_norm_le χ hχ hf s hσ i) hdom
    _ = Real.sqrt (f : ℝ) * (1 + Real.log f) * ‖s‖ * ∑' (i : ℕ), (i : ℝ) ^ (-(s.re + 1)) :=
        tsum_mul_left
    _ ≤ Real.sqrt (f : ℝ) * (1 + Real.log f) * ‖s‖ * (1 + 1 / s.re) :=
        mul_le_mul_of_nonneg_left (dser_tsum_le s hσ) (mul_nonneg hBnn (norm_nonneg s))
lemma growthSum_differentiableOn (hχ : χ.IsPrimitive) (hf : 2 ≤ f) :
    DifferentiableOn ℂ (fun s => ∑' i, growthTerm χ s i) {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hσ0 : 0 < s₀.re := hs₀
  set d := s₀.re / 2 with hd
  have hdpos : 0 < d := by rw [hd]; linarith
  have hballsub : ∀ w ∈ Metric.ball s₀ d, d < w.re := by
    intro w hw
    rw [Metric.mem_ball, Complex.dist_eq] at hw
    have h1 : |w.re - s₀.re| ≤ ‖w - s₀‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - s₀)
    have h2 : -‖w - s₀‖ ≤ w.re - s₀.re := neg_le_of_abs_le h1
    linarith [hw, h2, hd]
  have hwne : ∀ w ∈ Metric.ball s₀ d, w ≠ 0 := by
    intro w hw h
    have hb := hballsub w hw
    rw [h] at hb; simp only [Complex.zero_re] at hb; linarith [hdpos]
  have huniform : DifferentiableOn ℂ (fun s => ∑' i, growthTerm χ s i) (Metric.ball s₀ d) := by
    apply differentiableOn_tsum_of_summable_norm
      (F := fun i w => growthTerm χ w i)
      (u := fun i => Real.sqrt (f : ℝ) * (1 + Real.log f) * (‖s₀‖ + d) * (i : ℝ) ^ (-(d + 1)))
    · exact (Real.summable_nat_rpow.mpr (by linarith)).mul_left _
    · intro i
      change DifferentiableOn ℂ (fun w : ℂ =>
        (∑ k ∈ Finset.range (i + 1), χ (k : ZMod f)) * ((i : ℂ) ^ (-w) - ((i : ℂ) + 1) ^ (-w)))
        (Metric.ball s₀ d)
      have hneg : DifferentiableOn ℂ (fun w : ℂ => -w) (Metric.ball s₀ d) :=
        (differentiable_id.neg).differentiableOn
      have hd1 : DifferentiableOn ℂ (fun w : ℂ => (i : ℂ) ^ (-w)) (Metric.ball s₀ d) :=
        hneg.const_cpow (Or.inr (fun w hw => neg_ne_zero.mpr (hwne w hw)))
      have hd2 : DifferentiableOn ℂ (fun w : ℂ => ((i : ℂ) + 1) ^ (-w)) (Metric.ball s₀ d) :=
        hneg.const_cpow (Or.inr (fun w hw => neg_ne_zero.mpr (hwne w hw)))
      exact (hd1.sub hd2).const_mul _
    · exact Metric.isOpen_ball
    · intro i w hw
      have hwre : d < w.re := hballsub w hw
      have hσw : 0 < w.re := lt_trans hdpos hwre
      have hwnorm : ‖w‖ ≤ ‖s₀‖ + d := by
        rw [Metric.mem_ball, Complex.dist_eq] at hw
        calc ‖w‖ = ‖s₀ + (w - s₀)‖ := by ring_nf
          _ ≤ ‖s₀‖ + ‖w - s₀‖ := norm_add_le _ _
          _ ≤ ‖s₀‖ + d := by linarith [hw.le]
      have hpow : (i : ℝ) ^ (-(w.re + 1)) ≤ (i : ℝ) ^ (-(d + 1)) := by
        rcases Nat.eq_zero_or_pos i with hi | hi
        · subst hi; rw [Nat.cast_zero, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
        · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hi) (by linarith)
      calc ‖growthTerm χ w i‖
          ≤ Real.sqrt (f : ℝ) * (1 + Real.log f) * ‖w‖ * (i : ℝ) ^ (-(w.re + 1)) :=
            growthTerm_norm_le χ hχ hf w hσw i
        _ ≤ Real.sqrt (f : ℝ) * (1 + Real.log f) * (‖s₀‖ + d) * (i : ℝ) ^ (-(d + 1)) := by
            have hBnn : (0 : ℝ) ≤ Real.sqrt (f : ℝ) * (1 + Real.log f) := sqrtlog_nonneg hf
            have e1 : Real.sqrt (f : ℝ) * (1 + Real.log f) * ‖w‖ * (i : ℝ) ^ (-(w.re + 1))
                = (Real.sqrt (f : ℝ) * (1 + Real.log f) * ‖w‖) * (i : ℝ) ^ (-(w.re + 1)) := by ring
            have e2 : Real.sqrt (f : ℝ) * (1 + Real.log f) * (‖s₀‖ + d) * (i : ℝ) ^ (-(d + 1))
                = (Real.sqrt (f : ℝ) * (1 + Real.log f) * (‖s₀‖ + d)) * (i : ℝ) ^ (-(d + 1)) := by
              ring
            rw [e1, e2]
            apply mul_le_mul _ hpow (Real.rpow_nonneg (Nat.cast_nonneg i) _) (by positivity)
            exact mul_le_mul_of_nonneg_left hwnorm hBnn
  exact (huniform.differentiableAt (Metric.ball_mem_nhds s₀ hdpos)).differentiableWithinAt
lemma ne_one_of_isPrimitive (hχ : χ.IsPrimitive) (hf : 2 ≤ f) : χ ≠ 1 := by
  intro h
  have h1 : conductor χ = 1 := h ▸ conductor_one
  have h2 : conductor χ = f := hχ
  omega
lemma LFunction_eq_growthSum_of_one_lt (hχ : χ.IsPrimitive) (hf : 2 ≤ f) (s : ℂ) (hs1 : 1 < s.re) :
    LFunction χ s = ∑' i, growthTerm χ s i := by
  haveI : Fact (1 < f) := ⟨by omega⟩
  have hσ : 0 < s.re := by linarith
  have hs0 : s ≠ 0 := by intro h; rw [h] at hσ; simp at hσ
  have hchi0 : χ (0 : ZMod f) = 0 := MulChar.map_nonunit χ not_isUnit_zero
  have hterm_eq : ∀ i : ℕ, (i : ℂ) ^ (-s) * χ (i : ZMod f) = LSeries.term (fun u : ℕ ↦ (χ u : ℂ)) s i := by
    intro i
    rcases Nat.eq_zero_or_pos i with hi | hi
    · subst hi; simp [LSeries.term_zero, hchi0]
    · rw [LSeries.term_of_ne_zero hi.ne' (fun u : ℕ ↦ (χ u : ℂ)) s, Complex.cpow_neg, div_eq_mul_inv, mul_comm]
  have hLsum : Summable (LSeries.term (fun u : ℕ ↦ (χ u : ℂ)) s) := LSeriesSummable_of_one_lt_re χ hs1
  have hLFeq : LFunction χ s = LSeries (fun u : ℕ ↦ (χ u : ℂ)) s := LFunction_eq_LSeries χ hs1
  have hAtendsto : Tendsto (fun n => ∑ i ∈ Finset.range n, LSeries.term (fun u : ℕ ↦ (χ u : ℂ)) s i)
      atTop (𝓝 (LFunction χ s)) := by
    rw [hLFeq]; exact hLsum.hasSum.tendsto_sum_nat
  have hSBP : ∀ n : ℕ, (∑ i ∈ Finset.range (n + 1), LSeries.term (fun u : ℕ ↦ (χ u : ℂ)) s i)
      = (n : ℂ) ^ (-s) * (∑ i ∈ Finset.range (n + 1), χ (i : ZMod f))
        + ∑ i ∈ Finset.range n, growthTerm χ s i := by
    intro n
    have hbp := Finset.sum_range_by_parts (fun i => (i : ℂ) ^ (-s))
      (fun i => χ (i : ZMod f)) (n + 1)
    simp only [smul_eq_mul, Nat.add_sub_cancel] at hbp
    have hpt : ∀ i : ℕ, ((↑(i + 1) : ℂ) ^ (-s) - (i : ℂ) ^ (-s))
        * (∑ j ∈ Finset.range (i + 1), χ (j : ZMod f)) = -growthTerm χ s i := by
      intro i; simp only [growthTerm]; push_cast; ring
    have hdiffsum : (∑ i ∈ Finset.range n, ((↑(i + 1) : ℂ) ^ (-s) - (i : ℂ) ^ (-s))
        * (∑ j ∈ Finset.range (i + 1), χ (j : ZMod f)))
        = -∑ i ∈ Finset.range n, growthTerm χ s i := by
      rw [Finset.sum_congr rfl (fun i _ => hpt i)]
      exact Finset.sum_neg_distrib _
    calc (∑ i ∈ Finset.range (n + 1), LSeries.term (fun u : ℕ ↦ (χ u : ℂ)) s i)
        = ∑ i ∈ Finset.range (n + 1), (i : ℂ) ^ (-s) * χ (i : ZMod f) :=
          Finset.sum_congr rfl (fun i _ => (hterm_eq i).symm)
      _ = (n : ℂ) ^ (-s) * (∑ i ∈ Finset.range (n + 1), χ (i : ZMod f))
          - ∑ i ∈ Finset.range n, ((↑(i + 1) : ℂ) ^ (-s) - (i : ℂ) ^ (-s))
            * (∑ j ∈ Finset.range (i + 1), χ (j : ZMod f)) := hbp
      _ = (n : ℂ) ^ (-s) * (∑ i ∈ Finset.range (n + 1), χ (i : ZMod f))
          + ∑ i ∈ Finset.range n, growthTerm χ s i := by rw [hdiffsum, sub_neg_eq_add]
  have hnormcpow : ∀ n : ℕ, ‖(n : ℂ) ^ (-s)‖ = (n : ℝ) ^ (-s.re) := by
    intro n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp only [Nat.cast_zero]
      rw [Complex.zero_cpow (neg_ne_zero.mpr hs0), norm_zero,
        Real.zero_rpow (neg_ne_zero.mpr hσ.ne')]
    · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast h
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnpos, Complex.neg_re]
  have hbdry : Tendsto
      (fun n : ℕ => (n : ℂ) ^ (-s) * (∑ i ∈ Finset.range (n + 1), χ (i : ZMod f)))
      atTop (𝓝 0) := by
    have hg_tendsto : Tendsto
        (fun n : ℕ => (n : ℝ) ^ (-s.re) * (Real.sqrt (f : ℝ) * (1 + Real.log f)))
        atTop (𝓝 0) := by
      have h0 := (tendsto_rpow_neg_atTop hσ).comp tendsto_natCast_atTop_atTop
      simpa using h0.mul_const (Real.sqrt (f : ℝ) * (1 + Real.log f))
    have hbnd : ∀ n : ℕ,
        ‖(n : ℂ) ^ (-s) * (∑ i ∈ Finset.range (n + 1), χ (i : ZMod f))‖
          ≤ (n : ℝ) ^ (-s.re) * (Real.sqrt (f : ℝ) * (1 + Real.log f)) := by
      intro n
      rw [norm_mul, hnormcpow n]
      exact mul_le_mul_of_nonneg_left (polya_vinogradov χ hχ hf (n + 1))
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    exact squeeze_zero_norm hbnd hg_tendsto
  have hpart : Tendsto (fun n => ∑ i ∈ Finset.range n, growthTerm χ s i)
      atTop (𝓝 (∑' i, growthTerm χ s i)) :=
    (growthTerm_summable χ hχ hf s hσ).hasSum.tendsto_sum_nat
  have hshift_tendsto : Tendsto (fun n => ∑ i ∈ Finset.range (n + 1), LSeries.term (fun u : ℕ ↦ (χ u : ℂ)) s i)
      atTop (𝓝 (LFunction χ s)) := hAtendsto.comp (tendsto_add_atTop_nat 1)
  have hcombined : Tendsto (fun n => ∑ i ∈ Finset.range (n + 1), LSeries.term (fun u : ℕ ↦ (χ u : ℂ)) s i)
      atTop (𝓝 (0 + ∑' i, growthTerm χ s i)) :=
    (hbdry.add hpart).congr (fun n => (hSBP n).symm)
  have huniq := tendsto_nhds_unique hshift_tendsto hcombined
  rwa [zero_add] at huniq
lemma LFunction_eq_growthSum (hχ : χ.IsPrimitive) (hf : 2 ≤ f) (s : ℂ) (hσ : 0 < s.re) :
    LFunction χ s = ∑' i, growthTerm χ s i := by
  have hne : χ ≠ 1 := ne_one_of_isPrimitive χ hχ hf
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hconv : Convex ℝ {z : ℂ | 0 < z.re} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_setOf_eq, Complex.add_re, Complex.smul_re, smul_eq_mul] at hx hy ⊢
    have hm : (0 : ℝ) < min x.re y.re := lt_min hx hy
    calc (0 : ℝ) < min x.re y.re := hm
      _ = (a + b) * min x.re y.re := by rw [hab, one_mul]
      _ = a * min x.re y.re + b * min x.re y.re := by ring
      _ ≤ a * x.re + b * y.re := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left (min_le_left _ _) ha
          · exact mul_le_mul_of_nonneg_left (min_le_right _ _) hb
  have hana_L : AnalyticOnNhd ℂ (LFunction χ) {z : ℂ | 0 < z.re} :=
    (differentiable_LFunction hne).differentiableOn.analyticOnNhd hopen
  have hana_G : AnalyticOnNhd ℂ (fun z => ∑' i, growthTerm χ z i) {z : ℂ | 0 < z.re} :=
    (growthSum_differentiableOn χ hχ hf).analyticOnNhd hopen
  have h2 : (2 : ℂ) ∈ {z : ℂ | 0 < z.re} := by
    simp only [Set.mem_setOf_eq, Complex.re_ofNat]; norm_num
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), LFunction χ z = ∑' i, growthTerm χ z i := by
    have hgt : ∀ᶠ z in 𝓝 (2 : ℂ), LFunction χ z = ∑' i, growthTerm χ z i := by
      have hopen1 : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      have h2' : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by
        simp only [Set.mem_setOf_eq, Complex.re_ofNat]; norm_num
      filter_upwards [hopen1.mem_nhds h2'] with z hz
      exact LFunction_eq_growthSum_of_one_lt χ hχ hf z hz
    exact (hgt.filter_mono nhdsWithin_le_nhds).frequently
  have heqOn := hana_L.eqOn_of_preconnected_of_frequently_eq hana_G hconv.isPreconnected h2 hfreq
  exact heqOn hσ
theorem LFunction_growth (χ : DirichletCharacter ℂ f)
    (hχ : χ.IsPrimitive) (hf : 2 ≤ f) {s : ℂ} (hs : (1 : ℝ) / 2 ≤ s.re) (_hs2 : s.re ≤ 4) :
    ‖LFunction χ s‖ ≤ 3 * (1 + ‖s‖) * Real.sqrt f * (1 + Real.log f) := by
  have hσ : 0 < s.re := by linarith
  rw [LFunction_eq_growthSum χ hχ hf s hσ]
  have hbound := norm_growthSum_le χ hχ hf s hσ
  set P := Real.sqrt (f : ℝ) * (1 + Real.log f) with hP
  have hPnn : (0 : ℝ) ≤ P := by rw [hP]; exact sqrtlog_nonneg hf
  have h1 : 1 + 1 / s.re ≤ 3 := by
    have : 1 / s.re ≤ 2 := by rw [div_le_iff₀ hσ]; linarith
    linarith
  rw [show (3 : ℝ) * (1 + ‖s‖) * Real.sqrt f * (1 + Real.log f) = 3 * (1 + ‖s‖) * P from by
    rw [hP]; ring]
  refine le_trans hbound ?_
  have hSr : ‖s‖ * (1 + 1 / s.re) ≤ 3 * (1 + ‖s‖) := by nlinarith [h1, norm_nonneg s]
  calc P * ‖s‖ * (1 + 1 / s.re) = P * (‖s‖ * (1 + 1 / s.re)) := by ring
    _ ≤ P * (3 * (1 + ‖s‖)) := mul_le_mul_of_nonneg_left hSr hPnn
    _ = 3 * (1 + ‖s‖) * P := by ring
theorem LFunction_growth_sphere (χ : DirichletCharacter ℂ f)
    (hχ : χ.IsPrimitive) (hf : 2 ≤ f) (t₀ : ℝ) :
    ∀ z ∈ Metric.sphere (2 + (t₀ : ℂ) * I) (7 / 4),
      ‖LFunction χ z‖ ≤ 5 * (4 + |t₀|) * Real.sqrt f * (1 + Real.log f) := by
  intro z hz
  rw [Metric.mem_sphere, Complex.dist_eq] at hz
  have hcre : (2 + (t₀ : ℂ) * I).re = 2 := by simp
  have hzc : |z.re - 2| ≤ 7 / 4 := by
    have := Complex.abs_re_le_norm (z - (2 + (t₀ : ℂ) * I))
    rw [Complex.sub_re, hcre, hz] at this
    exact this
  have hzre : (1 : ℝ) / 4 ≤ z.re := by
    have := abs_le.mp hzc; linarith [this.1]
  have hσ : 0 < z.re := by linarith
  rw [LFunction_eq_growthSum χ hχ hf z hσ]
  have hbound := norm_growthSum_le χ hχ hf z hσ
  set P := Real.sqrt (f : ℝ) * (1 + Real.log f) with hP
  have hPnn : (0 : ℝ) ≤ P := by rw [hP]; exact sqrtlog_nonneg hf
  have h1 : 1 + 1 / z.re ≤ 5 := by
    have : 1 / z.re ≤ 4 := by rw [div_le_iff₀ hσ]; linarith
    linarith
  have hznorm : ‖z‖ ≤ 4 + |t₀| := by
    have hcnorm : ‖(2 : ℂ) + (t₀ : ℂ) * I‖ ≤ 2 + |t₀| := by
      calc ‖(2 : ℂ) + (t₀ : ℂ) * I‖ ≤ ‖(2 : ℂ)‖ + ‖(t₀ : ℂ) * I‖ := norm_add_le _ _
        _ = 2 + |t₀| := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
            norm_num
    calc ‖z‖ = ‖(2 + (t₀ : ℂ) * I) + (z - (2 + (t₀ : ℂ) * I))‖ := by ring_nf
      _ ≤ ‖(2 + (t₀ : ℂ) * I)‖ + ‖z - (2 + (t₀ : ℂ) * I)‖ := norm_add_le _ _
      _ ≤ (2 + |t₀|) + 7 / 4 := by rw [hz]; linarith [hcnorm]
      _ ≤ 4 + |t₀| := by linarith
  rw [show (5 : ℝ) * (4 + |t₀|) * Real.sqrt f * (1 + Real.log f) = 5 * (4 + |t₀|) * P from by
    rw [hP]; ring]
  refine le_trans hbound ?_
  have hznn : (0 : ℝ) ≤ ‖z‖ := norm_nonneg z
  have hsr : ‖z‖ * (1 + 1 / z.re) ≤ (4 + |t₀|) * 5 :=
    mul_le_mul hznorm h1 (by positivity) (by positivity)
  calc P * ‖z‖ * (1 + 1 / z.re) = P * (‖z‖ * (1 + 1 / z.re)) := by ring
    _ ≤ P * ((4 + |t₀|) * 5) := mul_le_mul_of_nonneg_left hsr hPnn
    _ = 5 * (4 + |t₀|) * P := by ring
end Salt.SW
end

-- Salt.SW.PartialFractions
section
namespace Salt.SW
open Complex Metric MeromorphicOn Function DirichletCharacter Set Filter
open scoped Topology
lemma logDeriv_prod_pow (Z : Finset ℂ) (m : ℂ → ℕ) {s : ℂ} (hs : ∀ ρ ∈ Z, s ≠ ρ) :
    logDeriv (fun z => ∏ ρ ∈ Z, (z - ρ) ^ (m ρ)) s = ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ) := by
  rw [logDeriv_prod]
  · apply Finset.sum_congr rfl
    intro ρ _
    have hd : DifferentiableAt ℂ (fun z : ℂ => z - ρ) s := by fun_prop
    rw [logDeriv_fun_pow hd]
    have hid : logDeriv (fun z : ℂ => z - ρ) s = 1 / (s - ρ) := by
      rw [logDeriv_apply, deriv_sub_const]; simp
    rw [hid]; ring
  · intro ρ hρ
    exact pow_ne_zero _ (sub_ne_zero.mpr (hs ρ hρ))
  · intro ρ _
    fun_prop
theorem LFunction_exists_factorization {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (c : ℂ) {R : ℝ} (hR : 0 < R) (hc : LFunction χ c ≠ 0) :
    ∃ (Z : Finset ℂ) (m : ℂ → ℕ) (h : ℂ → ℂ),
      (∀ ρ ∈ Z, ρ ∈ ball c R ∧ LFunction χ ρ = 0) ∧
      AnalyticOnNhd ℂ h (ball c R) ∧ (∀ z ∈ ball c R, h z ≠ 0) ∧
      Set.EqOn (LFunction χ) (fun z => (∏ ρ ∈ Z, (z - ρ) ^ (m ρ)) * h z) (ball c R) ∧
      ((∑ ρ ∈ Z, (m ρ : ℤ)) = ∑ᶠ u, divisor (LFunction χ) (ball c R) u) ∧
      (∀ s ∈ ball c R, LFunction χ s ≠ 0 →
        logDeriv (LFunction χ) s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ) = logDeriv h s) := by
  set U : Set ℂ := ball c R with hU
  have hUo : IsOpen U := isOpen_ball
  have hpre : IsPreconnected U := (convex_ball c R).isPreconnected
  have hcU : c ∈ U := mem_ball_self hR
  have hana_univ : AnalyticOnNhd ℂ (LFunction χ) univ :=
    (differentiable_LFunction hχ).differentiableOn.analyticOnNhd isOpen_univ
  have hana : AnalyticOnNhd ℂ (LFunction χ) U := hana_univ.mono (subset_univ _)
  have h₂f : ∀ u : U, meromorphicOrderAt (LFunction χ) (u : ℂ) ≠ ⊤ := by
    intro u htop
    rw [meromorphicOrderAt_eq_top_iff] at htop
    have hfreq : ∃ᶠ z in 𝓝[≠] (u : ℂ), LFunction χ z = 0 := htop.frequently
    have hz : Set.EqOn (LFunction χ) 0 U :=
      hana.eqOn_zero_of_preconnected_of_frequently_eq_zero hpre u.2 hfreq
    exact hc (hz hcU)
  have h₃f : (divisor (LFunction χ) U).support.Finite :=
    divisor_ball_support_finite (hana_univ.mono (subset_univ _)).meromorphicOn
  obtain ⟨g, hg_ana, hg_ne, hg_eq⟩ := hana.meromorphicOn.extract_zeros_poles h₂f h₃f
  set Zfin : Finset ℂ := h₃f.toFinset with hZfin
  set m : ℂ → ℕ := fun ρ => ((divisor (LFunction χ) U) ρ).toNat with hm
  set P : ℂ → ℂ := fun z => ∏ ρ ∈ Zfin, (z - ρ) ^ (m ρ) with hP
  have hdivnn : ∀ u, 0 ≤ (divisor (LFunction χ) U) u := hana.divisor_nonneg
  have hsub : mulSupport (fun u : ℂ => ((· - u) ^ (divisor (LFunction χ) U u) : ℂ → ℂ))
      ⊆ ↑Zfin := by
    intro u hu
    simp only [hZfin, Finite.coe_toFinset, Function.mem_support]
    intro hd0
    apply hu
    simp [hd0]
  have hfun : (∏ᶠ u, ((· - u) ^ (divisor (LFunction χ) U u) : ℂ → ℂ)) = P := by
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub]
    funext z
    rw [hP]
    simp only [Finset.prod_apply, Pi.pow_apply]
    apply Finset.prod_congr rfl
    intro u _
    rw [← Int.toNat_of_nonneg (hdivnn u), zpow_natCast]
  have hg_eq2 : LFunction χ =ᶠ[codiscreteWithin U] (fun z => P z * g z) := by
    filter_upwards [hg_eq] with z hz
    rw [hz, hfun]
    simp [Pi.smul_apply', smul_eq_mul]
  have hP_ana : AnalyticOnNhd ℂ P U := by
    rw [hP]
    exact Finset.analyticOnNhd_fun_prod Zfin (fun ρ _ => by
      apply AnalyticOnNhd.pow
      exact (analyticOnNhd_id.sub analyticOnNhd_const))
  have hPg_ana : AnalyticOnNhd ℂ (fun z => P z * g z) U := hP_ana.mul hg_ana
  have hev : ∀ᶠ z in 𝓝[≠] c, LFunction χ z = P z * g z := by
    have h1 : ({z | LFunction χ z = P z * g z} ∪ Uᶜ) ∈ 𝓝[≠] c :=
      mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp hg_eq2 c hcU
    have h2 : U ∈ 𝓝[≠] c := mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hcU)
    filter_upwards [h1, h2] with z hz hzU
    rcases hz with hz | hz
    · exact hz
    · exact absurd hzU hz
  have hEqOn : Set.EqOn (LFunction χ) (fun z => P z * g z) U :=
    hana.eqOn_of_preconnected_of_frequently_eq hPg_ana hpre hcU hev.frequently
  have hg_ne' : ∀ z ∈ U, g z ≠ 0 := fun z hz => hg_ne ⟨z, hz⟩
  have hmem : ∀ ρ ∈ Zfin, (divisor (LFunction χ) U) ρ ≠ 0 ∧ ρ ∈ U := by
    intro ρ hρ
    have hρsupp : (divisor (LFunction χ) U) ρ ≠ 0 := by
      rw [hZfin, Finite.mem_toFinset, Function.mem_support] at hρ; exact hρ
    have hρU : ρ ∈ U := by
      by_contra hnU
      exact hρsupp (Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hnU)
    exact ⟨hρsupp, hρU⟩
  have hmemZ : ∀ ρ ∈ Zfin, ρ ∈ U ∧ LFunction χ ρ = 0 := by
    intro ρ hρ
    obtain ⟨hρsupp, hρU⟩ := hmem ρ hρ
    refine ⟨hρU, ?_⟩
    by_contra hne0
    apply hρsupp
    rw [hana.divisor_apply hρU, (hana ρ hρU).analyticOrderAt_eq_zero.mpr hne0]
    simp
  have hmZ : ∀ ρ ∈ Zfin, (m ρ : ℤ) = divisor (LFunction χ) U ρ := by
    intro ρ _
    rw [hm]
    exact Int.toNat_of_nonneg (hdivnn ρ)
  have hsupp_sub : Function.support (fun u => (divisor (LFunction χ) U) u) ⊆ ↑Zfin := by
    rw [hZfin, Set.Finite.coe_toFinset]
  have hcard : (∑ ρ ∈ Zfin, (m ρ : ℤ)) = ∑ᶠ u, divisor (LFunction χ) U u := by
    rw [finsum_eq_finsetSum_of_support_subset _ hsupp_sub]
    exact Finset.sum_congr rfl fun ρ hρ => hmZ ρ hρ
  refine ⟨Zfin, m, g, hmemZ, hg_ana, hg_ne', hEqOn, hcard, ?_⟩
  intro s hsU hsne
  have hsρ : ∀ ρ ∈ Zfin, s ≠ ρ := by
    intro ρ hρ hsρ
    exact hsne (hsρ ▸ (hmemZ ρ hρ).2)
  have hPs : P s ≠ 0 := by
    rw [hP]
    exact Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (sub_ne_zero.mpr (hsρ ρ hρ))
  have hgs : g s ≠ 0 := hg_ne' s hsU
  have hlocal : LFunction χ =ᶠ[𝓝 s] (fun z => P z * g z) := by
    filter_upwards [hUo.mem_nhds hsU] with z hz; exact hEqOn hz
  have hPdiff : DifferentiableAt ℂ P s := (hP_ana s hsU).differentiableAt
  have hgdiff : DifferentiableAt ℂ g s := (hg_ana s hsU).differentiableAt
  have hlogL : logDeriv (LFunction χ) s = logDeriv (fun z => P z * g z) s := by
    rw [logDeriv_apply, logDeriv_apply, hlocal.deriv_eq, hlocal.eq_of_nhds]
  have hlogPg : logDeriv (fun z => P z * g z) s = logDeriv P s + logDeriv g s :=
    logDeriv_mul s hPs hgs hPdiff hgdiff
  have hlogP : logDeriv P s = ∑ ρ ∈ Zfin, (m ρ : ℂ) / (s - ρ) := by
    rw [hP]; exact logDeriv_prod_pow Zfin m hsρ
  rw [hlogL, hlogPg, hlogP]; ring
theorem LFunction_partialFraction {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)
    (hχ : χ.IsPrimitive) (hf : 2 ≤ f) (t₀ : ℝ) :
    ∃ (Z : Finset ℂ) (m : ℂ → ℕ) (h : ℂ → ℂ),
      (∀ ρ ∈ Z, ρ ∈ ball (2 + (t₀ : ℂ) * I) (3 / 2) ∧ LFunction χ ρ = 0) ∧
      ((∑ ρ ∈ Z, (m ρ : ℝ)) ≤
        Real.log (4 * (5 * (4 + |t₀|) * Real.sqrt f * (1 + Real.log f))) / Real.log (7 / 6)) ∧
      AnalyticOnNhd ℂ h (ball (2 + (t₀ : ℂ) * I) (3 / 2)) ∧
      (∀ z ∈ ball (2 + (t₀ : ℂ) * I) (3 / 2), h z ≠ 0) ∧
      Set.EqOn (LFunction χ) (fun z => (∏ ρ ∈ Z, (z - ρ) ^ (m ρ)) * h z)
        (ball (2 + (t₀ : ℂ) * I) (3 / 2)) ∧
      (∀ s ∈ ball (2 + (t₀ : ℂ) * I) (3 / 2), LFunction χ s ≠ 0 →
        logDeriv (LFunction χ) s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ) = logDeriv h s) := by
  have hne : χ ≠ 1 := ne_one_of_isPrimitive χ hχ hf
  set c : ℂ := 2 + (t₀ : ℂ) * I with hc
  have hcre : c.re = 2 := by rw [hc]; simp
  have hc0 : LFunction χ c ≠ 0 := by
    have hcl := LFunction_center_lower χ (le_of_eq hcre.symm)
    intro h0; rw [h0, norm_zero] at hcl; linarith
  obtain ⟨Z, m, h, hmemZ, hana_h, hne_h, hEqOn, hcard, hident⟩ :=
    LFunction_exists_factorization χ hne c (R := 3 / 2) (by norm_num) hc0
  refine ⟨Z, m, h, hmemZ, ?_, hana_h, hne_h, hEqOn, hident⟩
  set M₀ : ℝ := 5 * (4 + |t₀|) * Real.sqrt f * (1 + Real.log f) with hM₀
  have hlog2 : (0 : ℝ) ≤ Real.log f := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ f))
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt f := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    apply Real.sqrt_le_sqrt; exact_mod_cast (by omega : 1 ≤ f)
  have hM₀1 : 1 ≤ M₀ := by
    have ha : (4 : ℝ) ≤ 4 + |t₀| := by linarith [abs_nonneg t₀]
    have hll : (1 : ℝ) ≤ 1 + Real.log f := by linarith [hlog2]
    have p1 : (20 : ℝ) ≤ 5 * (4 + |t₀|) := by linarith
    have hp1nn : (0 : ℝ) ≤ 5 * (4 + |t₀|) := by linarith
    have p2 : (20 : ℝ) ≤ 5 * (4 + |t₀|) * Real.sqrt f := by
      linarith only [ha, mul_nonneg hp1nn (by linarith [hsqrt1] : (0 : ℝ) ≤ Real.sqrt f - 1)]
    have hp2nn : (0 : ℝ) ≤ 5 * (4 + |t₀|) * Real.sqrt f := by linarith
    have p3 : (20 : ℝ) ≤ 5 * (4 + |t₀|) * Real.sqrt f * (1 + Real.log f) := by
      linarith only [p2, mul_nonneg hp2nn (by linarith [hll] : (0 : ℝ) ≤ (1 + Real.log f) - 1)]
    rw [hM₀]; linarith [p3]
  have hsphere := LFunction_growth_sphere χ hχ hf t₀
  have hcount := LFunction_zero_count_le χ hne t₀ (r := 3 / 2) (R := 7 / 4) (M := M₀)
    (by norm_num) (by norm_num) hM₀1 hsphere
  have hana_ball : AnalyticOnNhd ℂ (LFunction χ) (ball c (3 / 2)) :=
    ((differentiable_LFunction hne).differentiableOn.analyticOnNhd isOpen_univ).mono (subset_univ _)
  have hana_cb : AnalyticOnNhd ℂ (LFunction χ) (closedBall c (3 / 2)) :=
    ((differentiable_LFunction hne).differentiableOn.analyticOnNhd isOpen_univ).mono (subset_univ _)
  have hdle : ∀ u : ℂ, divisor (LFunction χ) (ball c (3 / 2)) u
      ≤ divisor (LFunction χ) (closedBall c (3 / 2)) u := by
    intro u
    by_cases hu : u ∈ ball c (3 / 2)
    · exact le_of_eq (by rw [hana_ball.divisor_apply hu,
        hana_cb.divisor_apply (ball_subset_closedBall hu)])
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
      exact hana_cb.divisor_nonneg u
  have hfin_ball : (Function.support (fun u => divisor (LFunction χ) (ball c (3 / 2)) u)).Finite :=
    divisor_ball_support_finite hana_cb.meromorphicOn
  have hfin_cb :
      (Function.support (fun u => divisor (LFunction χ) (closedBall c (3 / 2)) u)).Finite :=
    (divisor (LFunction χ) (closedBall c (3 / 2))).finiteSupport (isCompact_closedBall _ _)
  have hmono : ∑ᶠ u, divisor (LFunction χ) (ball c (3 / 2)) u
      ≤ ∑ᶠ u, divisor (LFunction χ) (closedBall c (3 / 2)) u :=
    finsum_le_finsum' hfin_ball hfin_cb hdle
  have key : (∑ ρ ∈ Z, (m ρ : ℤ)) ≤ ∑ᶠ u, divisor (LFunction χ) (closedBall c (3 / 2)) u :=
    hcard ▸ hmono
  calc ∑ ρ ∈ Z, (m ρ : ℝ) = ((∑ ρ ∈ Z, (m ρ : ℤ) : ℤ) : ℝ) := by push_cast; ring
    _ ≤ ((∑ᶠ u, divisor (LFunction χ) (closedBall c (3 / 2)) u : ℤ) : ℝ) := by exact_mod_cast key
    _ ≤ Real.log (4 * M₀) / Real.log (7 / 4 / (3 / 2)) := hcount
    _ = Real.log (4 * M₀) / Real.log (7 / 6) := by
        rw [show (7 : ℝ) / 4 / (3 / 2) = 7 / 6 by norm_num]
theorem norm_logDeriv_sub_sum_le {L h : ℂ → ℂ} {Z : Finset ℂ} {m : ℂ → ℕ} {s : ℂ} {B : ℝ}
    (hident : logDeriv L s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ) = logDeriv h s)
    (hbound : ‖logDeriv h s‖ ≤ B) :
    ‖logDeriv L s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖ ≤ B := by
  rw [hident]; exact hbound
end Salt.SW
end

-- Salt.SW.BCBound
section
namespace Salt.SW
open Complex Metric MeromorphicOn Function DirichletCharacter Set Filter
open scoped Topology
noncomputable def reflectedFactor (c ρ : ℂ) : ℂ → ℂ :=
  fun z => ((9 : ℂ) / 4 - (starRingEnd ℂ) (ρ - c) * (z - c)) / ((3 : ℂ) / 2)
lemma hasDerivAt_reflectedFactor (c ρ z : ℂ) :
    HasDerivAt (reflectedFactor c ρ) (-(starRingEnd ℂ) (ρ - c) / ((3 : ℂ) / 2)) z := by
  have h1 : HasDerivAt (fun z : ℂ => (starRingEnd ℂ) (ρ - c) * (z - c))
      ((starRingEnd ℂ) (ρ - c)) z := by
    simpa only [mul_one, id_eq] using
      ((hasDerivAt_id z).sub_const c).const_mul ((starRingEnd ℂ) (ρ - c))
  have h2 : HasDerivAt (fun z : ℂ => (9 : ℂ) / 4 - (starRingEnd ℂ) (ρ - c) * (z - c))
      (-(starRingEnd ℂ) (ρ - c)) z := h1.const_sub ((9 : ℂ) / 4)
  exact h2.div_const ((3 : ℂ) / 2)
lemma reflectedFactor_ne_zero {c ρ z : ℂ} (hρ : ‖ρ - c‖ < 3 / 2) (hz : ‖z - c‖ < 3 / 2) :
    reflectedFactor c ρ z ≠ 0 := by
  rw [reflectedFactor, div_ne_zero_iff]
  refine ⟨fun hnum => ?_, by norm_num⟩
  have heq : ((9 : ℂ) / 4) = (starRingEnd ℂ) (ρ - c) * (z - c) := sub_eq_zero.mp hnum
  have hlt : ‖(starRingEnd ℂ) (ρ - c) * (z - c)‖ < 9 / 4 := by
    rw [norm_mul, Complex.norm_conj]
    nlinarith only [hρ, hz, norm_nonneg (z - c)]
  rw [← heq] at hlt
  have hn : ‖(9 : ℂ) / 4‖ = 9 / 4 := by norm_num
  rw [hn] at hlt; linarith
lemma norm_logDeriv_reflectedFactor_le {c ρ s : ℂ} (hρ : ‖ρ - c‖ < 3 / 2) (hs : ‖s - c‖ ≤ 23 / 20) :
    ‖logDeriv (reflectedFactor c ρ) s‖ ≤ 20 / 7 := by
  have hval : logDeriv (reflectedFactor c ρ) s
      = -(starRingEnd ℂ) (ρ - c) / ((9 : ℂ) / 4 - (starRingEnd ℂ) (ρ - c) * (s - c)) := by
    rw [logDeriv_apply, (hasDerivAt_reflectedFactor c ρ s).deriv]
    rw [show reflectedFactor c ρ s
        = ((9 : ℂ) / 4 - (starRingEnd ℂ) (ρ - c) * (s - c)) / ((3 : ℂ) / 2) from rfl]
    rw [div_div_div_cancel_right₀ (by norm_num : ((3 : ℂ) / 2) ≠ 0)]
  rw [hval, norm_div, norm_neg, Complex.norm_conj]
  have hden : (21 : ℝ) / 40 ≤ ‖(9 : ℂ) / 4 - (starRingEnd ℂ) (ρ - c) * (s - c)‖ := by
    have h1 : ‖(starRingEnd ℂ) (ρ - c) * (s - c)‖ ≤ 69 / 40 := by
      rw [norm_mul, Complex.norm_conj]
      nlinarith only [hρ, hs, norm_nonneg (s - c)]
    have h2 := norm_sub_norm_le ((9 : ℂ) / 4) ((starRingEnd ℂ) (ρ - c) * (s - c))
    have h3 : ‖(9 : ℂ) / 4‖ = 9 / 4 := by norm_num
    rw [h3] at h2; linarith
  have hdenpos : (0 : ℝ) < ‖(9 : ℂ) / 4 - (starRingEnd ℂ) (ρ - c) * (s - c)‖ := by linarith
  rw [div_le_iff₀ hdenpos]
  linarith only [hden, hρ]
lemma logDeriv_reflected_prod (Z : Finset ℂ) (m : ℂ → ℕ) (c : ℂ) {s : ℂ}
    (hs : ∀ ρ ∈ Z, reflectedFactor c ρ s ≠ 0) :
    logDeriv (fun z => ∏ ρ ∈ Z, (reflectedFactor c ρ z) ^ (m ρ)) s
      = ∑ ρ ∈ Z, (m ρ : ℂ) * logDeriv (reflectedFactor c ρ) s := by
  rw [logDeriv_prod]
  · apply Finset.sum_congr rfl
    intro ρ _
    rw [logDeriv_fun_pow (hasDerivAt_reflectedFactor c ρ s).differentiableAt]
  · intro ρ hρ
    exact pow_ne_zero _ (hs ρ hρ)
  · intro ρ _
    exact ((hasDerivAt_reflectedFactor c ρ s).differentiableAt).pow _
theorem norm_logDeriv_sub_sum_of_blaschke {L h : ℂ → ℂ} {c : ℂ} {M₀ : ℝ} {Z : Finset ℂ} {m : ℂ → ℕ}
    (hM₀ : 1 ≤ M₀)
    (hLc : (1 : ℝ) / 4 ≤ ‖L c‖)
    (hmemZ : ∀ ρ ∈ Z, ρ ∈ ball c (3 / 2))
    (hcount : (∑ ρ ∈ Z, (m ρ : ℝ)) ≤ Real.log (4 * M₀) / Real.log (7 / 6))
    (hana_h : AnalyticOnNhd ℂ h (ball c (3 / 2)))
    (hne_h : ∀ z ∈ ball c (3 / 2), h z ≠ 0)
    (hEqOn : Set.EqOn L (fun z => (∏ ρ ∈ Z, (z - ρ) ^ (m ρ)) * h z) (ball c (3 / 2)))
    (hident : ∀ s ∈ ball c (3 / 2), L s ≠ 0 →
      logDeriv L s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ) = logDeriv h s)
    (hsup : ∀ z ∈ ball c (3 / 2),
      ‖h z * ∏ ρ ∈ Z, (reflectedFactor c ρ z) ^ (m ρ)‖ ≤ M₀)
    {s : ℂ} (hs : ‖s - c‖ ≤ 23 / 20) (hLs : L s ≠ 0) :
    ‖logDeriv L s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖ ≤ 120 * Real.log (4 * M₀) := by
  set Q : ℂ → ℂ := fun z => ∏ ρ ∈ Z, (reflectedFactor c ρ z) ^ (m ρ) with hQdef
  set g : ℂ → ℂ := fun z => h z * Q z with hgdef
  have hLM_nonneg : 0 ≤ Real.log (4 * M₀) := Real.log_nonneg (by linarith only [hM₀])
  have hLM_pos : 0 < Real.log (4 * M₀) := Real.log_pos (by linarith only [hM₀])
  have hsball : s ∈ ball c (3 / 2) := by rw [mem_ball, dist_eq_norm]; linarith
  have hcball : c ∈ ball c (3 / 2) := mem_ball_self (by norm_num)
  have hrf_ana : ∀ ρ, AnalyticOnNhd ℂ (reflectedFactor c ρ) (ball c (3 / 2)) := by
    intro ρ
    have hden : AnalyticOnNhd ℂ (fun _ : ℂ => (3 : ℂ) / 2) (ball c (3 / 2)) := analyticOnNhd_const
    have hnum : AnalyticOnNhd ℂ (fun z : ℂ => (9 : ℂ) / 4 - (starRingEnd ℂ) (ρ - c) * (z - c))
        (ball c (3 / 2)) :=
      analyticOnNhd_const.sub (analyticOnNhd_const.mul (analyticOnNhd_id.sub analyticOnNhd_const))
    exact hnum.div hden (fun z _ => by norm_num)
  have hQ_ana : AnalyticOnNhd ℂ Q (ball c (3 / 2)) := by
    rw [hQdef]
    exact Finset.analyticOnNhd_fun_prod Z (fun ρ _ => (hrf_ana ρ).pow _)
  have hg_ana : AnalyticOnNhd ℂ g (ball c (3 / 2)) := hana_h.mul hQ_ana
  have hrf_ne : ∀ ρ ∈ Z, ∀ z ∈ ball c (3 / 2), reflectedFactor c ρ z ≠ 0 := by
    intro ρ hρ z hz
    refine reflectedFactor_ne_zero ?_ ?_
    · have := hmemZ ρ hρ; rwa [mem_ball, dist_eq_norm] at this
    · rwa [mem_ball, dist_eq_norm] at hz
  have hQ_ne : ∀ z ∈ ball c (3 / 2), Q z ≠ 0 := by
    intro z hz
    rw [hQdef]
    exact Finset.prod_ne_zero_iff.mpr (fun ρ hρ => pow_ne_zero _ (hrf_ne ρ hρ z hz))
  have hg_ne : ∀ z ∈ ball c (3 / 2), g z ≠ 0 := fun z hz => mul_ne_zero (hne_h z hz) (hQ_ne z hz)
  have hgc_ne : g c ≠ 0 := hg_ne c hcball
  have hgc_lb : (1 : ℝ) / 4 ≤ ‖g c‖ := by
    have hLcfact : L c = (∏ ρ ∈ Z, (c - ρ) ^ (m ρ)) * h c := hEqOn hcball
    set Pc : ℂ := ∏ ρ ∈ Z, (c - ρ) ^ (m ρ) with hPc
    have hQc_val : Q c = ∏ ρ ∈ Z, ((3 : ℂ) / 2) ^ (m ρ) := by
      rw [hQdef]; apply Finset.prod_congr rfl; intro ρ _
      rw [show reflectedFactor c ρ c = (3 : ℂ) / 2 by
        rw [reflectedFactor, sub_self, mul_zero, sub_zero]; norm_num]
    have hnormQc : ‖Q c‖ = ∏ ρ ∈ Z, (3 / 2 : ℝ) ^ (m ρ) := by
      rw [hQc_val, norm_prod]; apply Finset.prod_congr rfl; intro ρ _; rw [norm_pow]; norm_num
    have hnormPc_le : ‖Pc‖ ≤ ∏ ρ ∈ Z, (3 / 2 : ℝ) ^ (m ρ) := by
      rw [hPc, norm_prod]
      apply Finset.prod_le_prod (fun ρ _ => norm_nonneg _)
      intro ρ hρ
      rw [norm_pow]
      have hb : ‖c - ρ‖ ≤ 3 / 2 := by
        have := hmemZ ρ hρ; rw [mem_ball, dist_eq_norm] at this
        rw [norm_sub_rev]; linarith
      gcongr
    have hgcPc : g c * Pc = Q c * L c := by rw [hgdef, hLcfact, hPc]; ring
    have hPc_ne : Pc ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hLcfact
      rw [hLcfact, norm_zero] at hLc
      linarith
    have hnorms : ‖g c‖ * ‖Pc‖ = ‖Q c‖ * ‖L c‖ := by rw [← norm_mul, ← norm_mul, hgcPc]
    have hPcpos : 0 < ‖Pc‖ := norm_pos_iff.mpr hPc_ne
    have hfinal : ‖Pc‖ * ‖L c‖ ≤ ‖g c‖ * ‖Pc‖ := by
      rw [hnorms, hnormQc]
      exact mul_le_mul_of_nonneg_right hnormPc_le (norm_nonneg _)
    have hle : ‖L c‖ ≤ ‖g c‖ := by
      have h' : ‖L c‖ * ‖Pc‖ ≤ ‖g c‖ * ‖Pc‖ := by rw [mul_comm ‖L c‖ ‖Pc‖]; exact hfinal
      exact le_of_mul_le_mul_right h' hPcpos
    linarith
  have hlogg_diff : DifferentiableOn ℂ (logDeriv g) (ball c (3 / 2)) := by
    have hderiv_ana : AnalyticOnNhd ℂ (deriv g) (ball c (3 / 2)) := hg_ana.deriv
    have hdiv : DifferentiableOn ℂ (fun z => deriv g z / g z) (ball c (3 / 2)) :=
      hderiv_ana.differentiableOn.div hg_ana.differentiableOn hg_ne
    have heq : logDeriv g = fun z => deriv g z / g z := by funext z; exact logDeriv_apply g z
    rw [heq]; exact hdiv
  obtain ⟨G, hGc, hGderiv⟩ := (hlogg_diff.isExactOn_ball).with_val_at c 0
  have hg_diffOn : DifferentiableOn ℂ g (ball c (3 / 2)) := hg_ana.differentiableOn
  have hψ_diff : DifferentiableOn ℂ (fun z => Complex.exp (G z)) (ball c (3 / 2)) :=
    fun z hz => ((hGderiv z hz).cexp).differentiableAt.differentiableWithinAt
  have hψ_ne : ∀ z ∈ ball c (3 / 2), Complex.exp (G z) ≠ 0 := fun z _ => Complex.exp_ne_zero _
  have hlogEq : Set.EqOn (logDeriv (fun z => Complex.exp (G z))) (logDeriv g) (ball c (3 / 2)) := by
    intro z hz
    have hd : HasDerivAt (fun w => Complex.exp (G w)) (Complex.exp (G z) * logDeriv g z) z :=
      (hGderiv z hz).cexp
    rw [logDeriv_apply, hd.deriv]
    change Complex.exp (G z) * logDeriv g z / Complex.exp (G z) = logDeriv g z
    rw [mul_comm, mul_div_assoc, div_self (Complex.exp_ne_zero (G z)), mul_one]
  obtain ⟨z₀, hz₀ne, hz₀eq⟩ :=
    (logDeriv_eqOn_iff hψ_diff hg_diffOn isOpen_ball (convex_ball c (3 / 2)).isPreconnected
      hg_ne hψ_ne).mp hlogEq
  have hzeq : (1 : ℂ) = z₀ * g c := by
    have h := hz₀eq hcball
    simpa [Pi.smul_apply, smul_eq_mul, hGc, Complex.exp_zero] using h
  have hz₀norm : ‖z₀‖ = ‖g c‖⁻¹ := by
    have h1 : ‖z₀‖ * ‖g c‖ = 1 := by rw [← norm_mul, ← hzeq, norm_one]
    rw [inv_eq_one_div, eq_div_iff (norm_ne_zero_iff.mpr hgc_ne)]
    exact h1
  have hRe : ∀ z ∈ ball c (3 / 2), (G z).re = Real.log (‖g z‖ / ‖g c‖) := by
    intro z hz
    have h1 : Complex.exp (G z) = z₀ * g z := by
      have := hz₀eq hz; simpa [Pi.smul_apply, smul_eq_mul] using this
    have h2 : Real.exp ((G z).re) = ‖g z‖ / ‖g c‖ := by
      have h3 := congrArg norm h1
      rw [Complex.norm_exp, norm_mul, hz₀norm] at h3
      rw [h3]; ring
    rw [← Real.log_exp ((G z).re), h2]
  have hmap : ∀ ζ ∈ ball (0 : ℂ) (3 / 2), c + ζ ∈ ball c (3 / 2) := by
    intro ζ hζ; rw [mem_ball_zero_iff] at hζ; rw [mem_ball, dist_eq_norm]
    simpa [add_sub_cancel_left] using hζ
  have hgt0 : (fun ζ => G (c + ζ)) 0 = 0 := by simpa using hGc
  have hgt_diff : DifferentiableOn ℂ (fun ζ => G (c + ζ)) (ball (0 : ℂ) (3 / 2)) := by
    intro ζ hζ
    exact ((hGderiv (c + ζ) (hmap ζ hζ)).comp_const_add c ζ).differentiableAt.differentiableWithinAt
  have hgtM : ∀ ζ ∈ ball (0 : ℂ) (3 / 2), (G (c + ζ)).re ≤ Real.log (4 * M₀) := by
    intro ζ hζ
    have hcζ := hmap ζ hζ
    have hgcpos : (0 : ℝ) < ‖g c‖ := norm_pos_iff.mpr hgc_ne
    rw [hRe (c + ζ) hcζ]
    apply Real.log_le_log (div_pos (norm_pos_iff.mpr (hg_ne (c + ζ) hcζ)) hgcpos)
    rw [div_le_iff₀ hgcpos]
    have h1 : ‖g (c + ζ)‖ ≤ M₀ := by
      have := hsup (c + ζ) hcζ; simpa [hgdef, hQdef] using this
    linarith only [h1, mul_nonneg
        (by linarith [hgc_lb] : (0 : ℝ) ≤ ‖g c‖ - 1 / 4)
        (by linarith [hM₀] : (0 : ℝ) ≤ M₀)]
  have hsc_ball : s - c ∈ ball (0 : ℂ) (3 / 2) := by rw [mem_ball_zero_iff]; linarith
  have hbc := norm_deriv_le_of_re_le (M := Real.log (4 * M₀)) (R := 3 / 2) (ρ := 23 / 20)
    (s := 1 / 10) (w := s - c) hLM_pos hgt_diff hgt0 hgtM (by norm_num) hs (by norm_num)
  have hderiv_eq : deriv (fun ζ => G (c + ζ)) (s - c) = logDeriv g s := by
    have h : deriv (fun ζ => G (c + ζ)) (s - c) = deriv G (c + (s - c)) :=
      deriv_comp_const_add G c (s - c)
    rw [h, show c + (s - c) = s by ring, (hGderiv s hsball).deriv]
  rw [hderiv_eq] at hbc
  have hBC : ‖logDeriv g s‖ ≤ 100 * Real.log (4 * M₀) := by
    refine le_trans hbc (le_of_eq ?_)
    rw [div_eq_iff (by norm_num : ((1 : ℝ) / 10) * (3 / 2 - 23 / 20 - 1 / 10) ≠ 0)]
    ring
  have hlogQ : logDeriv Q s = ∑ ρ ∈ Z, (m ρ : ℂ) * logDeriv (reflectedFactor c ρ) s := by
    rw [hQdef]
    exact logDeriv_reflected_prod Z m c (fun ρ hρ => hrf_ne ρ hρ s hsball)
  have hlog76 : (1 : ℝ) / 7 ≤ Real.log (7 / 6) := by
    have h1 : Real.log (6 / 7) ≤ 6 / 7 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have h2 : Real.log (7 / 6) = -Real.log (6 / 7) := by
      rw [show (7 : ℝ) / 6 = (6 / 7)⁻¹ by norm_num, Real.log_inv]
    rw [h2]; linarith
  have hReflected : ‖logDeriv Q s‖ ≤ 20 * Real.log (4 * M₀) := by
    have hstep1 : ‖logDeriv Q s‖ ≤ ∑ ρ ∈ Z, (m ρ : ℝ) * (20 / 7) := by
      rw [hlogQ]
      refine le_trans (norm_sum_le _ _) ?_
      apply Finset.sum_le_sum
      intro ρ hρ
      rw [norm_mul, Complex.norm_natCast]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact norm_logDeriv_reflectedFactor_le (by
        have := hmemZ ρ hρ; rwa [mem_ball, dist_eq_norm] at this) hs
    have hstep2 : (∑ ρ ∈ Z, (m ρ : ℝ) * (20 / 7)) = (20 / 7) * (∑ ρ ∈ Z, (m ρ : ℝ)) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ρ _; ring
    rw [hstep2] at hstep1
    have hSum_le : (20 / 7) * (∑ ρ ∈ Z, (m ρ : ℝ))
        ≤ (20 / 7) * (Real.log (4 * M₀) / Real.log (7 / 6)) :=
      mul_le_mul_of_nonneg_left hcount (by norm_num)
    have hDiv_le : (20 / 7) * (Real.log (4 * M₀) / Real.log (7 / 6)) ≤ 20 * Real.log (4 * M₀) := by
      rw [mul_div_assoc']
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < Real.log (7 / 6))]
      nlinarith only [hLM_nonneg, hlog76]
    linarith
  rw [hident s hsball hLs]
  have hsplit : logDeriv h s = logDeriv g s - logDeriv Q s := by
    have hmul : logDeriv g s = logDeriv h s + logDeriv Q s := by
      rw [hgdef]
      exact logDeriv_mul s (hne_h s hsball) (hQ_ne s hsball)
        (hana_h.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hsball))
        (hQ_ana.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hsball))
    rw [hmul]; ring
  rw [hsplit]
  calc ‖logDeriv g s - logDeriv Q s‖ ≤ ‖logDeriv g s‖ + ‖logDeriv Q s‖ := norm_sub_le _ _
    _ ≤ 100 * Real.log (4 * M₀) + 20 * Real.log (4 * M₀) := add_le_add hBC hReflected
    _ = 120 * Real.log (4 * M₀) := by ring
theorem LFunction_norm_logDeriv_sub_sum {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)
    (hχ : χ.IsPrimitive) (hf : 2 ≤ f) (t₀ : ℝ) :
    ∃ (Z : Finset ℂ) (m : ℂ → ℕ) (h : ℂ → ℂ),
      (∀ ρ ∈ Z, ρ ∈ ball (2 + (t₀ : ℂ) * I) (3 / 2) ∧ LFunction χ ρ = 0) ∧
      AnalyticOnNhd ℂ h (ball (2 + (t₀ : ℂ) * I) (3 / 2)) ∧
      (∀ z ∈ ball (2 + (t₀ : ℂ) * I) (3 / 2), h z ≠ 0) ∧
      Set.EqOn (LFunction χ) (fun z => (∏ ρ ∈ Z, (z - ρ) ^ (m ρ)) * h z)
        (ball (2 + (t₀ : ℂ) * I) (3 / 2)) ∧
      (∀ s ∈ ball (2 + (t₀ : ℂ) * I) (3 / 2), LFunction χ s ≠ 0 →
        logDeriv (LFunction χ) s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ) = logDeriv h s) ∧
      ((∀ z ∈ ball (2 + (t₀ : ℂ) * I) (3 / 2),
          ‖h z * ∏ ρ ∈ Z, (reflectedFactor (2 + (t₀ : ℂ) * I) ρ z) ^ (m ρ)‖
            ≤ 5 * (4 + |t₀|) * Real.sqrt f * (1 + Real.log f)) →
        ∀ s, ‖s - (2 + (t₀ : ℂ) * I)‖ ≤ 23 / 20 → LFunction χ s ≠ 0 →
          ‖logDeriv (LFunction χ) s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖
            ≤ 120 * Real.log (4 * (5 * (4 + |t₀|) * Real.sqrt f * (1 + Real.log f)))) := by
  set c : ℂ := 2 + (t₀ : ℂ) * I with hc
  set M₀ : ℝ := 5 * (4 + |t₀|) * Real.sqrt f * (1 + Real.log f) with hM₀
  have hcre : c.re = 2 := by rw [hc]; simp
  have hLc : (1 : ℝ) / 4 ≤ ‖LFunction χ c‖ := LFunction_center_lower χ (le_of_eq hcre.symm)
  have hlog2 : (0 : ℝ) ≤ Real.log f := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ f))
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt f := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    apply Real.sqrt_le_sqrt; exact_mod_cast (by omega : 1 ≤ f)
  have hM₀1 : 1 ≤ M₀ := by
    have ha : (4 : ℝ) ≤ 4 + |t₀| := by linarith [abs_nonneg t₀]
    have hp1nn : (0 : ℝ) ≤ 5 * (4 + |t₀|) := by linarith
    have p2 : (20 : ℝ) ≤ 5 * (4 + |t₀|) * Real.sqrt f := by
      linarith only [ha, mul_nonneg hp1nn (by linarith [hsqrt1] : (0 : ℝ) ≤ Real.sqrt f - 1)]
    have hp2nn : (0 : ℝ) ≤ 5 * (4 + |t₀|) * Real.sqrt f := by linarith
    have p3 : (20 : ℝ) ≤ 5 * (4 + |t₀|) * Real.sqrt f * (1 + Real.log f) := by
      linarith only [p2, mul_nonneg hp2nn (by linarith [hlog2] : (0 : ℝ) ≤ (1 + Real.log f) - 1)]
    rw [hM₀]; linarith [p3]
  obtain ⟨Z, m, h, hmemZ, hcount, hana_h, hne_h, hEqOn, hident⟩ :=
    LFunction_partialFraction χ hχ hf t₀
  refine ⟨Z, m, h, hmemZ, hana_h, hne_h, hEqOn, hident, ?_⟩
  intro hsup s hs hLs
  exact norm_logDeriv_sub_sum_of_blaschke hM₀1 hLc (fun ρ hρ => (hmemZ ρ hρ).1) hcount hana_h hne_h
    hEqOn hident hsup hs hLs
theorem neg_re_logDeriv_le {L : ℂ → ℂ} {Z : Finset ℂ} {m : ℂ → ℕ} {s : ℂ} {B : ℝ}
    (hbound : ‖logDeriv L s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖ ≤ B) :
    (-(logDeriv L s)).re ≤ B - ∑ ρ ∈ Z, (m ρ : ℝ) * (1 / (s - ρ)).re := by
  set w : ℂ := logDeriv L s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ) with hw
  have hre : -B ≤ w.re := by
    have h2 : |w.re| ≤ B := le_trans (Complex.abs_re_le_norm w) hbound
    linarith [abs_le.mp h2]
  have hsum_re : (∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)).re = ∑ ρ ∈ Z, (m ρ : ℝ) * (1 / (s - ρ)).re := by
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro ρ _
    rw [show (m ρ : ℂ) / (s - ρ) = (m ρ : ℂ) * (1 / (s - ρ)) by ring, Complex.mul_re]
    simp [Complex.natCast_re, Complex.natCast_im]
  have hwre : w.re = (logDeriv L s).re - (∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)).re := by
    rw [hw, Complex.sub_re]
  rw [hwre, hsum_re] at hre
  rw [Complex.neg_re]
  linarith
end Salt.SW
end

-- Salt.SW.MaxModulus
section
namespace Salt.SW
open Complex Metric MeromorphicOn Function DirichletCharacter Set Filter
open scoped Topology
lemma norm_reflectedFactor_eq_on_sphere (c ρ : ℂ) {z : ℂ} (hz : ‖z - c‖ = 3 / 2) :
    ‖reflectedFactor c ρ z‖ = ‖z - ρ‖ := by
  have hns : (Complex.normSq (z - c) : ℂ) = 9 / 4 := by
    rw [Complex.normSq_eq_norm_sq, hz]; push_cast; norm_num
  have hmc : (z - c) * (starRingEnd ℂ) (z - c) = (9 : ℂ) / 4 := by
    rw [Complex.mul_conj]; exact hns
  have hkey : (9 : ℂ) / 4 - (starRingEnd ℂ) (ρ - c) * (z - c)
      = (z - c) * (starRingEnd ℂ) (z - ρ) := by
    have hconj : (starRingEnd ℂ) (z - ρ) = (starRingEnd ℂ) (z - c) - (starRingEnd ℂ) (ρ - c) := by
      rw [← map_sub]; congr 1; ring
    rw [hconj]
    conv_rhs => rw [mul_sub, hmc]
    ring
  rw [reflectedFactor, norm_div, hkey, norm_mul, Complex.norm_conj, hz]
  norm_num
theorem LFunction_norm_logDeriv_sub_sum' {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)
    (hχ : χ.IsPrimitive) (hf : 2 ≤ f) (t₀ : ℝ) :
    ∃ (Z : Finset ℂ) (m : ℂ → ℕ) (h : ℂ → ℂ),
      (∀ ρ ∈ Z, ρ ∈ ball (2 + (t₀ : ℂ) * I) (3 / 2) ∧ LFunction χ ρ = 0) ∧
      AnalyticOnNhd ℂ h (ball (2 + (t₀ : ℂ) * I) (3 / 2)) ∧
      (∀ z ∈ ball (2 + (t₀ : ℂ) * I) (3 / 2), h z ≠ 0) ∧
      Set.EqOn (LFunction χ) (fun z => (∏ ρ ∈ Z, (z - ρ) ^ (m ρ)) * h z)
        (ball (2 + (t₀ : ℂ) * I) (3 / 2)) ∧
      (∀ s ∈ ball (2 + (t₀ : ℂ) * I) (3 / 2), LFunction χ s ≠ 0 →
        logDeriv (LFunction χ) s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ) = logDeriv h s) ∧
      (∀ s, ‖s - (2 + (t₀ : ℂ) * I)‖ ≤ 23 / 20 → LFunction χ s ≠ 0 →
        ‖logDeriv (LFunction χ) s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖
          ≤ 120 * Real.log (4 * (5 * (4 + |t₀|) * Real.sqrt f * (1 + Real.log f)))) := by
  classical
  set c : ℂ := 2 + (t₀ : ℂ) * I with hc
  set M₀ : ℝ := 5 * (4 + |t₀|) * Real.sqrt f * (1 + Real.log f) with hM₀def
  have hne : χ ≠ 1 := ne_one_of_isPrimitive χ hχ hf
  have hcre : c.re = 2 := by rw [hc]; simp
  have hLc : (1 : ℝ) / 4 ≤ ‖LFunction χ c‖ := LFunction_center_lower χ (le_of_eq hcre.symm)
  have hc0 : LFunction χ c ≠ 0 := by intro h0; rw [h0, norm_zero] at hLc; linarith
  have hlog2 : (0 : ℝ) ≤ Real.log f := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ f))
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt f := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    apply Real.sqrt_le_sqrt; exact_mod_cast (by omega : 1 ≤ f)
  have hM₀1 : 1 ≤ M₀ := by
    have ha : (4 : ℝ) ≤ 4 + |t₀| := by linarith [abs_nonneg t₀]
    have hp1nn : (0 : ℝ) ≤ 5 * (4 + |t₀|) := by linarith
    have p2 : (20 : ℝ) ≤ 5 * (4 + |t₀|) * Real.sqrt f := by
      linarith only [ha, mul_nonneg hp1nn (by linarith [hsqrt1] : (0 : ℝ) ≤ Real.sqrt f - 1)]
    have hp2nn : (0 : ℝ) ≤ 5 * (4 + |t₀|) * Real.sqrt f := by linarith
    have p3 : (20 : ℝ) ≤ 5 * (4 + |t₀|) * Real.sqrt f * (1 + Real.log f) := by
      linarith only [p2, mul_nonneg hp2nn (by linarith [hlog2] : (0 : ℝ) ≤ (1 + Real.log f) - 1)]
    rw [hM₀def]; linarith [p3]
  set U : Set ℂ := ball c (8 / 5) with hU
  have hUo : IsOpen U := isOpen_ball
  have hpre : IsPreconnected U := (convex_ball c (8 / 5)).isPreconnected
  have hcU : c ∈ U := mem_ball_self (by norm_num)
  have hana_univ : AnalyticOnNhd ℂ (LFunction χ) univ :=
    (differentiable_LFunction hne).differentiableOn.analyticOnNhd isOpen_univ
  have hana : AnalyticOnNhd ℂ (LFunction χ) U := hana_univ.mono (subset_univ _)
  have h₂f : ∀ u : U, meromorphicOrderAt (LFunction χ) (u : ℂ) ≠ ⊤ := by
    intro u htop
    rw [meromorphicOrderAt_eq_top_iff] at htop
    have hfreq : ∃ᶠ z in 𝓝[≠] (u : ℂ), LFunction χ z = 0 := htop.frequently
    have hz : Set.EqOn (LFunction χ) 0 U :=
      hana.eqOn_zero_of_preconnected_of_frequently_eq_zero hpre u.2 hfreq
    exact hc0 (hz hcU)
  have h₃f : (divisor (LFunction χ) U).support.Finite :=
    divisor_ball_support_finite (hana_univ.mono (subset_univ _)).meromorphicOn
  obtain ⟨g₈, hg₈_ana, hg₈_ne, hg₈_eq⟩ := hana.meromorphicOn.extract_zeros_poles h₂f h₃f
  set Z₈ : Finset ℂ := h₃f.toFinset with hZ₈
  set m₈ : ℂ → ℕ := fun ρ => ((divisor (LFunction χ) U) ρ).toNat with hm₈
  have hdivnn : ∀ u, 0 ≤ (divisor (LFunction χ) U) u := hana.divisor_nonneg
  set P₈ : ℂ → ℂ := fun z => ∏ ρ ∈ Z₈, (z - ρ) ^ (m₈ ρ) with hP₈
  have hsub : mulSupport (fun u : ℂ => ((· - u) ^ (divisor (LFunction χ) U u) : ℂ → ℂ)) ⊆ ↑Z₈ := by
    intro u hu
    simp only [hZ₈, Finite.coe_toFinset, Function.mem_support]
    intro hd0; apply hu; simp [hd0]
  have hfun : (∏ᶠ u, ((· - u) ^ (divisor (LFunction χ) U u) : ℂ → ℂ)) = P₈ := by
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub]
    funext z; rw [hP₈]
    simp only [Finset.prod_apply, Pi.pow_apply]
    apply Finset.prod_congr rfl; intro u _
    rw [← Int.toNat_of_nonneg (hdivnn u), zpow_natCast]
  have hg_eq2 : LFunction χ =ᶠ[codiscreteWithin U] (fun z => P₈ z * g₈ z) := by
    filter_upwards [hg₈_eq] with z hz
    rw [hz, hfun]
    simp [Pi.smul_apply', smul_eq_mul]
  have hP₈_ana : AnalyticOnNhd ℂ P₈ U := by
    rw [hP₈]
    exact Finset.analyticOnNhd_fun_prod Z₈ (fun ρ _ => by
      apply AnalyticOnNhd.pow; exact (analyticOnNhd_id.sub analyticOnNhd_const))
  have hP₈g_ana : AnalyticOnNhd ℂ (fun z => P₈ z * g₈ z) U := hP₈_ana.mul hg₈_ana
  have hev : ∀ᶠ z in 𝓝[≠] c, LFunction χ z = P₈ z * g₈ z := by
    have h1 : ({z | LFunction χ z = P₈ z * g₈ z} ∪ Uᶜ) ∈ 𝓝[≠] c :=
      mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp hg_eq2 c hcU
    have h2 : U ∈ 𝓝[≠] c := mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hcU)
    filter_upwards [h1, h2] with z hz hzU
    rcases hz with hz | hz
    · exact hz
    · exact absurd hzU hz
  have hEqOn₈ : Set.EqOn (LFunction χ) (fun z => P₈ z * g₈ z) U :=
    hana.eqOn_of_preconnected_of_frequently_eq hP₈g_ana hpre hcU hev.frequently
  have hg₈_ne' : ∀ z ∈ U, g₈ z ≠ 0 := fun z hz => hg₈_ne ⟨z, hz⟩
  have hmemZ₈ : ∀ ρ ∈ Z₈, ρ ∈ U ∧ LFunction χ ρ = 0 := by
    intro ρ hρ
    have hρsupp : (divisor (LFunction χ) U) ρ ≠ 0 := by
      rw [hZ₈, Finite.mem_toFinset, Function.mem_support] at hρ; exact hρ
    have hρU : ρ ∈ U := by
      by_contra hnU
      exact hρsupp (Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hnU)
    refine ⟨hρU, ?_⟩
    by_contra hne0
    apply hρsupp
    rw [hana.divisor_apply hρU, (hana ρ hρU).analyticOrderAt_eq_zero.mpr hne0]; simp
  set Z' : Finset ℂ := Z₈.filter (fun ρ => ρ ∈ ball c (3 / 2)) with hZ'
  set Zout : Finset ℂ := Z₈.filter (fun ρ => ρ ∉ ball c (3 / 2)) with hZout
  set Pout : ℂ → ℂ := fun z => ∏ ρ ∈ Zout, (z - ρ) ^ (m₈ ρ) with hPout
  set h' : ℂ → ℂ := fun z => g₈ z * Pout z with hh'
  have hZ'mem : ∀ ρ ∈ Z', ρ ∈ ball c (3 / 2) := fun ρ hρ => (Finset.mem_filter.mp hρ).2
  have hZ'sub : ∀ ρ ∈ Z', ρ ∈ Z₈ := fun ρ hρ => (Finset.mem_filter.mp hρ).1
  have hZoutmem : ∀ ρ ∈ Zout, ρ ∉ ball c (3 / 2) := fun ρ hρ => (Finset.mem_filter.mp hρ).2
  have hball32_U : ball c (3 / 2) ⊆ U := by rw [hU]; exact ball_subset_ball (by norm_num)
  have hcb32_U : closedBall c (3 / 2) ⊆ U := by rw [hU]; exact closedBall_subset_ball (by norm_num)
  have inv_memb : ∀ ρ ∈ Z', ρ ∈ ball c (3 / 2) ∧ LFunction χ ρ = 0 :=
    fun ρ hρ => ⟨hZ'mem ρ hρ, (hmemZ₈ ρ (hZ'sub ρ hρ)).2⟩
  have hPout_ana : AnalyticOnNhd ℂ Pout U := by
    rw [hPout]
    exact Finset.analyticOnNhd_fun_prod Zout (fun ρ _ => by
      apply AnalyticOnNhd.pow; exact (analyticOnNhd_id.sub analyticOnNhd_const))
  have hh'_ana_U : AnalyticOnNhd ℂ h' U := by rw [hh']; exact hg₈_ana.mul hPout_ana
  have inv_ana : AnalyticOnNhd ℂ h' (ball c (3 / 2)) := hh'_ana_U.mono hball32_U
  have hPout_ne : ∀ z ∈ ball c (3 / 2), Pout z ≠ 0 := by
    intro z hz
    rw [hPout]; apply Finset.prod_ne_zero_iff.mpr
    intro ρ hρ; apply pow_ne_zero; rw [sub_ne_zero]
    intro heq; exact (hZoutmem ρ hρ) (heq ▸ hz)
  have inv_ne : ∀ z ∈ ball c (3 / 2), h' z ≠ 0 := by
    intro z hz; rw [hh']; exact mul_ne_zero (hg₈_ne' z (hball32_U hz)) (hPout_ne z hz)
  have hP'_ana : AnalyticOnNhd ℂ (fun z => ∏ ρ ∈ Z', (z - ρ) ^ (m₈ ρ)) U :=
    Finset.analyticOnNhd_fun_prod Z' (fun ρ _ => by
      apply AnalyticOnNhd.pow; exact (analyticOnNhd_id.sub analyticOnNhd_const))
  have hsplit_prod : ∀ z : ℂ, P₈ z = (∏ ρ ∈ Z', (z - ρ) ^ (m₈ ρ)) * Pout z := by
    intro z
    rw [hP₈, hPout, hZ', hZout]
    exact (Finset.prod_filter_mul_prod_filter_not Z₈ (fun ρ => ρ ∈ ball c (3 / 2))
      (fun ρ => (z - ρ) ^ (m₈ ρ))).symm
  have inv_eqon : Set.EqOn (LFunction χ) (fun z => (∏ ρ ∈ Z', (z - ρ) ^ (m₈ ρ)) * h' z)
      (ball c (3 / 2)) := by
    intro z hz
    have hEz : LFunction χ z = P₈ z * g₈ z := hEqOn₈ (hball32_U hz)
    rw [hEz, hsplit_prod z]
    change (∏ ρ ∈ Z', (z - ρ) ^ (m₈ ρ)) * Pout z * g₈ z
      = (∏ ρ ∈ Z', (z - ρ) ^ (m₈ ρ)) * (g₈ z * Pout z)
    ring
  have inv_ident : ∀ s ∈ ball c (3 / 2), LFunction χ s ≠ 0 →
      logDeriv (LFunction χ) s - ∑ ρ ∈ Z', (m₈ ρ : ℂ) / (s - ρ) = logDeriv h' s := by
    intro s hsU hsne
    have hsρ : ∀ ρ ∈ Z', s ≠ ρ := by
      intro ρ hρ hsρ; exact hsne (hsρ ▸ (hmemZ₈ ρ (hZ'sub ρ hρ)).2)
    have hP's : (∏ ρ ∈ Z', (s - ρ) ^ (m₈ ρ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (sub_ne_zero.mpr (hsρ ρ hρ))
    have hh's : h' s ≠ 0 := inv_ne s hsU
    have hlocal : LFunction χ =ᶠ[𝓝 s]
        (fun z => (∏ ρ ∈ Z', (z - ρ) ^ (m₈ ρ)) * h' z) := by
      filter_upwards [(isOpen_ball (x := c) (ε := 3 / 2)).mem_nhds hsU] with z hz
      exact inv_eqon hz
    have hlogL : logDeriv (LFunction χ) s
        = logDeriv (fun z => (∏ ρ ∈ Z', (z - ρ) ^ (m₈ ρ)) * h' z) s := by
      rw [logDeriv_apply, logDeriv_apply, hlocal.deriv_eq, hlocal.eq_of_nhds]
    have hlogmul : logDeriv (fun z => (∏ ρ ∈ Z', (z - ρ) ^ (m₈ ρ)) * h' z) s
        = logDeriv (fun z => ∏ ρ ∈ Z', (z - ρ) ^ (m₈ ρ)) s + logDeriv h' s :=
      logDeriv_mul s hP's hh's ((hP'_ana s (hball32_U hsU)).differentiableAt)
        ((hh'_ana_U s (hball32_U hsU)).differentiableAt)
    have hlogP' : logDeriv (fun z => ∏ ρ ∈ Z', (z - ρ) ^ (m₈ ρ)) s
        = ∑ ρ ∈ Z', (m₈ ρ : ℂ) / (s - ρ) := logDeriv_prod_pow Z' m₈ hsρ
    rw [hlogL, hlogmul, hlogP']; ring
  have hana32 : AnalyticOnNhd ℂ (LFunction χ) (ball c (3 / 2)) := hana_univ.mono (subset_univ _)
  have hana_cb : AnalyticOnNhd ℂ (LFunction χ) (closedBall c (3 / 2)) :=
    hana_univ.mono (subset_univ _)
  have hloc : ∀ ρ ∈ Z',
      (divisor (LFunction χ) U) ρ = (divisor (LFunction χ) (ball c (3 / 2))) ρ := by
    intro ρ hρ
    rw [hana.meromorphicOn.divisor_apply (hball32_U (hZ'mem ρ hρ)),
        hana32.meromorphicOn.divisor_apply (hZ'mem ρ hρ)]
  have hsupp32 : (Function.support (fun u => divisor (LFunction χ) (ball c (3 / 2)) u)) ⊆ ↑Z' := by
    intro ρ hρ
    rw [Function.mem_support] at hρ
    have hρ32 : ρ ∈ ball c (3 / 2) := by
      by_contra hn
      exact hρ (Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hn)
    have hloc' : (divisor (LFunction χ) U) ρ = (divisor (LFunction χ) (ball c (3 / 2))) ρ := by
      rw [hana.meromorphicOn.divisor_apply (hball32_U hρ32),
          hana32.meromorphicOn.divisor_apply hρ32]
    have hUne : (divisor (LFunction χ) U) ρ ≠ 0 := by rw [hloc']; exact hρ
    have hρZ₈ : ρ ∈ Z₈ := by rw [hZ₈, Finite.mem_toFinset, Function.mem_support]; exact hUne
    rw [hZ', Finset.coe_filter]; exact ⟨hρZ₈, hρ32⟩
  have hcount : (∑ ρ ∈ Z', (m₈ ρ : ℝ)) ≤ Real.log (4 * M₀) / Real.log (7 / 6) := by
    have e1 : (∑ ρ ∈ Z', (m₈ ρ : ℤ)) = ∑ ρ ∈ Z', divisor (LFunction χ) (ball c (3 / 2)) ρ := by
      apply Finset.sum_congr rfl; intro ρ hρ
      have hcast : ((m₈ ρ : ℤ)) = divisor (LFunction χ) U ρ := Int.toNat_of_nonneg (hdivnn ρ)
      rw [hcast, hloc ρ hρ]
    have e2 : (∑ ρ ∈ Z', divisor (LFunction χ) (ball c (3 / 2)) ρ)
        = ∑ᶠ u, divisor (LFunction χ) (ball c (3 / 2)) u :=
      (finsum_eq_finsetSum_of_support_subset _ hsupp32).symm
    have hdle : ∀ u : ℂ, divisor (LFunction χ) (ball c (3 / 2)) u
        ≤ divisor (LFunction χ) (closedBall c (3 / 2)) u := by
      intro u
      by_cases hu : u ∈ ball c (3 / 2)
      · exact le_of_eq (by rw [hana32.divisor_apply hu,
          hana_cb.divisor_apply (ball_subset_closedBall hu)])
      · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
        exact hana_cb.divisor_nonneg u
    have hfin_ball :
        (Function.support (fun u => divisor (LFunction χ) (ball c (3 / 2)) u)).Finite :=
      divisor_ball_support_finite hana_cb.meromorphicOn
    have hfin_cb :
        (Function.support (fun u => divisor (LFunction χ) (closedBall c (3 / 2)) u)).Finite :=
      (divisor (LFunction χ) (closedBall c (3 / 2))).finiteSupport (isCompact_closedBall _ _)
    have hmono : ∑ᶠ u, divisor (LFunction χ) (ball c (3 / 2)) u
        ≤ ∑ᶠ u, divisor (LFunction χ) (closedBall c (3 / 2)) u :=
      finsum_le_finsum' hfin_ball hfin_cb hdle
    have hsphere := LFunction_growth_sphere χ hχ hf t₀
    have hcountJ := LFunction_zero_count_le χ hne t₀ (r := 3 / 2) (R := 7 / 4) (M := M₀)
      (by norm_num) (by norm_num) hM₀1 hsphere
    calc ∑ ρ ∈ Z', (m₈ ρ : ℝ)
        = ((∑ ρ ∈ Z', (m₈ ρ : ℤ) : ℤ) : ℝ) := by push_cast; ring
      _ = ((∑ᶠ u, divisor (LFunction χ) (ball c (3 / 2)) u : ℤ) : ℝ) := by rw [e1, e2]
      _ ≤ ((∑ᶠ u, divisor (LFunction χ) (closedBall c (3 / 2)) u : ℤ) : ℝ) := by
          exact_mod_cast hmono
      _ ≤ Real.log (4 * M₀) / Real.log (7 / 4 / (3 / 2)) := hcountJ
      _ = Real.log (4 * M₀) / Real.log (7 / 6) := by
          rw [show (7 : ℝ) / 4 / (3 / 2) = 7 / 6 by norm_num]
  have hsup : ∀ z ∈ ball c (3 / 2),
      ‖h' z * ∏ ρ ∈ Z', (reflectedFactor c ρ z) ^ (m₈ ρ)‖ ≤ M₀ := by
    set G : ℂ → ℂ := fun z => h' z * ∏ ρ ∈ Z', (reflectedFactor c ρ z) ^ (m₈ ρ) with hG
    have hrefl_ana : ∀ ρ, AnalyticOnNhd ℂ (reflectedFactor c ρ) U := by
      intro ρ
      have hden : AnalyticOnNhd ℂ (fun _ : ℂ => (3 : ℂ) / 2) U := analyticOnNhd_const
      have hnum : AnalyticOnNhd ℂ
          (fun z : ℂ => (9 : ℂ) / 4 - (starRingEnd ℂ) (ρ - c) * (z - c)) U :=
        analyticOnNhd_const.sub (analyticOnNhd_const.mul (analyticOnNhd_id.sub analyticOnNhd_const))
      exact hnum.div hden (fun z _ => by norm_num)
    have hrefprod_ana :
        AnalyticOnNhd ℂ (fun z => ∏ ρ ∈ Z', (reflectedFactor c ρ z) ^ (m₈ ρ)) U :=
      Finset.analyticOnNhd_fun_prod Z' (fun ρ _ => (hrefl_ana ρ).pow _)
    have hG_ana : AnalyticOnNhd ℂ G U := by rw [hG]; exact hh'_ana_U.mul hrefprod_ana
    have hdcc : DiffContOnCl ℂ G (ball c (3 / 2)) :=
      hG_ana.differentiableOn.diffContOnCl_ball hcb32_U
    have hbdry : ∀ w ∈ frontier (ball c (3 / 2)), ‖G w‖ ≤ M₀ := by
      intro w hw
      rw [frontier_ball c (by norm_num : (3 / 2 : ℝ) ≠ 0), mem_sphere, dist_eq_norm] at hw
      have hwU : w ∈ U := by rw [hU, mem_ball, dist_eq_norm, hw]; norm_num
      have hEw : LFunction χ w = P₈ w * g₈ w := hEqOn₈ hwU
      have hnorm_refl : ‖∏ ρ ∈ Z', (reflectedFactor c ρ w) ^ (m₈ ρ)‖
          = ∏ ρ ∈ Z', ‖w - ρ‖ ^ (m₈ ρ) := by
        rw [norm_prod]; apply Finset.prod_congr rfl; intro ρ _
        rw [norm_pow, norm_reflectedFactor_eq_on_sphere c ρ hw]
      have hnorm_Pout : ‖Pout w‖ = ∏ ρ ∈ Zout, ‖w - ρ‖ ^ (m₈ ρ) := by
        change ‖∏ ρ ∈ Zout, (w - ρ) ^ (m₈ ρ)‖ = _
        rw [norm_prod]; apply Finset.prod_congr rfl; intro ρ _; rw [norm_pow]
      have hnorm_P₈ : ‖P₈ w‖ = ∏ ρ ∈ Z₈, ‖w - ρ‖ ^ (m₈ ρ) := by
        change ‖∏ ρ ∈ Z₈, (w - ρ) ^ (m₈ ρ)‖ = _
        rw [norm_prod]; apply Finset.prod_congr rfl; intro ρ _; rw [norm_pow]
      have hsplit_norm : (∏ ρ ∈ Z', ‖w - ρ‖ ^ (m₈ ρ)) * (∏ ρ ∈ Zout, ‖w - ρ‖ ^ (m₈ ρ))
          = ∏ ρ ∈ Z₈, ‖w - ρ‖ ^ (m₈ ρ) := by
        rw [hZ', hZout]
        exact Finset.prod_filter_mul_prod_filter_not Z₈ (fun ρ => ρ ∈ ball c (3 / 2)) _
      have hkey_norm : ‖Pout w * ∏ ρ ∈ Z', (reflectedFactor c ρ w) ^ (m₈ ρ)‖ = ‖P₈ w‖ := by
        rw [norm_mul, hnorm_Pout, hnorm_refl, hnorm_P₈, ← hsplit_norm]; ring
      have hGnorm : ‖G w‖ = ‖LFunction χ w‖ := by
        have hGw : G w = g₈ w * (Pout w * ∏ ρ ∈ Z', (reflectedFactor c ρ w) ^ (m₈ ρ)) := by
          change h' w * (∏ ρ ∈ Z', (reflectedFactor c ρ w) ^ (m₈ ρ)) = _
          rw [show h' w = g₈ w * Pout w from rfl]; ring
        rw [hGw, norm_mul, hkey_norm, mul_comm, ← norm_mul, ← hEw]
      have hLw_bound : ‖LFunction χ w‖ ≤ M₀ := by
        have hzc : |w.re - 2| ≤ 3 / 2 := by
          have h := Complex.abs_re_le_norm (w - c)
          rw [Complex.sub_re, hcre, hw] at h; exact h
        have hre_lb : (1 : ℝ) / 2 ≤ w.re := by have := abs_le.mp hzc; linarith [this.1]
        have hre_ub : w.re ≤ 4 := by have := abs_le.mp hzc; linarith [this.2]
        have hgrow := LFunction_growth χ hχ hf hre_lb hre_ub
        have hcnorm : ‖c‖ ≤ 2 + |t₀| := by
          rw [hc]
          calc ‖(2 : ℂ) + (t₀ : ℂ) * I‖ ≤ ‖(2 : ℂ)‖ + ‖(t₀ : ℂ) * I‖ := norm_add_le _ _
            _ = 2 + |t₀| := by
                rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
                norm_num
        have hwnorm : ‖w‖ ≤ 7 / 2 + |t₀| := by
          calc ‖w‖ = ‖c + (w - c)‖ := by ring_nf
            _ ≤ ‖c‖ + ‖w - c‖ := norm_add_le _ _
            _ ≤ (2 + |t₀|) + 3 / 2 := by rw [hw]; linarith [hcnorm]
            _ = 7 / 2 + |t₀| := by ring
        have hPnn : (0 : ℝ) ≤ Real.sqrt f * (1 + Real.log f) := sqrtlog_nonneg hf
        have hfac : 3 * (1 + ‖w‖) ≤ 5 * (4 + |t₀|) := by linarith [hwnorm, abs_nonneg t₀]
        rw [hM₀def]
        calc ‖LFunction χ w‖ ≤ 3 * (1 + ‖w‖) * Real.sqrt f * (1 + Real.log f) := hgrow
          _ = (3 * (1 + ‖w‖)) * (Real.sqrt f * (1 + Real.log f)) := by ring
          _ ≤ (5 * (4 + |t₀|)) * (Real.sqrt f * (1 + Real.log f)) :=
              mul_le_mul_of_nonneg_right hfac hPnn
          _ = 5 * (4 + |t₀|) * Real.sqrt f * (1 + Real.log f) := by ring
      calc ‖G w‖ = ‖LFunction χ w‖ := hGnorm
        _ ≤ M₀ := hLw_bound
    intro z hz
    have hzcl : z ∈ closure (ball c (3 / 2)) := by
      rw [closure_ball c (by norm_num : (3 / 2 : ℝ) ≠ 0)]; exact ball_subset_closedBall hz
    exact norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdcc hbdry hzcl
  refine ⟨Z', m₈, h', inv_memb, inv_ana, inv_ne, inv_eqon, inv_ident, ?_⟩
  intro s hs hLs
  exact norm_logDeriv_sub_sum_of_blaschke hM₀1 hLc (fun ρ hρ => (inv_memb ρ hρ).1) hcount
    inv_ana inv_ne inv_eqon inv_ident hsup hs hLs
end Salt.SW
end

-- Salt.SW.ThreeFourOne
section
open Complex ArithmeticFunction

noncomputable section
namespace Salt.SW
private lemma term_char_eq {q : ℕ} (ψ : DirichletCharacter ℂ q) (σ a : ℝ) {n : ℕ} (hn : n ≠ 0) :
    LSeries.term ((fun u : ℕ ↦ (ψ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) ((σ : ℂ) + (a : ℂ) * I) n
      = ((vonMangoldt n / (n : ℝ) ^ σ : ℝ) : ℂ)
          * (ψ (n : ZMod q) * (n : ℂ) ^ (-((a : ℂ) * I))) := by
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hA : (n : ℂ) ^ (σ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hnc)
  have hB : (n : ℂ) ^ ((a : ℂ) * I) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hnc)
  rw [LSeries.term_of_ne_zero hn, Pi.mul_apply, Complex.cpow_add _ _ hnc, Complex.cpow_neg,
    Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
  field_simp
theorem three_four_one_termwise {q : ℕ} (χ : DirichletCharacter ℂ q) (σ t : ℝ) (n : ℕ) :
    0 ≤ 3 * (LSeries.term ((fun u : ℕ ↦ ((1 : DirichletCharacter ℂ q) u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ) n).re
      + 4 * (LSeries.term ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) ((σ : ℂ) + (t : ℂ) * I) n).re
      + (LSeries.term ((fun u : ℕ ↦ ((χ ^ 2) u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) ((σ : ℂ) + 2 * (t : ℂ) * I) n).re := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [LSeries.term_zero]
  by_cases hu : IsUnit (n : ZMod q)
  ·
    have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    have hr0 : (0 : ℝ) ≤ vonMangoldt n / (n : ℝ) ^ σ :=
      div_nonneg vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) σ)
    set r : ℝ := vonMangoldt n / (n : ℝ) ^ σ with hr
    set w : ℂ := χ (n : ZMod q) * (n : ℂ) ^ (-((t : ℂ) * I)) with hw
    have hwnorm : w.re * w.re + w.im * w.im = 1 := by
      have hn1 : ‖w‖ = 1 := by
        rw [hw, norm_mul, ← hu.unit_spec, DirichletCharacter.unit_norm_eq_one χ hu.unit, one_mul,
          ← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos
            (show (0 : ℝ) < (n : ℝ) by exact_mod_cast Nat.pos_of_ne_zero hn0)]
        simp
      have hns := Complex.normSq_eq_norm_sq w
      rw [hn1, Complex.normSq_apply] at hns
      simpa using hns
    have e0 : LSeries.term ((fun u : ℕ ↦ ((1 : DirichletCharacter ℂ q) u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ) n = (r : ℂ) := by
      rw [LSeries.term_of_ne_zero hn0, Pi.mul_apply, MulChar.one_apply hu, one_mul, hr,
        Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
    have e1 : LSeries.term ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) ((σ : ℂ) + (t : ℂ) * I) n = (r : ℂ) * w := by
      rw [term_char_eq χ σ t hn0, hr, hw]
    have e2 : LSeries.term ((fun u : ℕ ↦ ((χ ^ 2) u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) ((σ : ℂ) + 2 * (t : ℂ) * I) n
        = (r : ℂ) * w ^ 2 := by
      have h := term_char_eq (χ ^ 2) σ (2 * t) hn0
      rw [show ((2 * t : ℝ) : ℂ) = 2 * (t : ℂ) by push_cast; ring] at h
      rw [h, hr]
      congr 1
      rw [hw, mul_pow, MulChar.pow_apply' χ (by norm_num : (2 : ℕ) ≠ 0),
        show -(2 * (t : ℂ) * I) = ((2 : ℕ) : ℂ) * (-((t : ℂ) * I)) by push_cast; ring,
        Complex.cpow_nat_mul]
    rw [e0, e1, e2, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    have hw2 : (w ^ 2).re = w.re * w.re - w.im * w.im := by rw [sq, Complex.mul_re]
    rw [hw2]
    have hwim : w.im * w.im = 1 - w.re * w.re := by linarith [hwnorm]
    rw [hwim]
    nlinarith [hr0, mul_nonneg hr0 (sq_nonneg (w.re + 1))]
  ·
    simp only [LSeries.term_of_ne_zero hn0, Pi.mul_apply, MulChar.map_nonunit _ hu, zero_mul,
      zero_div, Complex.zero_re, mul_zero, add_zero, le_refl]
theorem three_four_one {q : ℕ} (χ : DirichletCharacter ℂ q) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (LSeries ((fun u : ℕ ↦ ((1 : DirichletCharacter ℂ q) u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ)).re
      + 4 * (LSeries ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) ((σ : ℂ) + (t : ℂ) * I)).re
      + (LSeries ((fun u : ℕ ↦ ((χ ^ 2) u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) ((σ : ℂ) + 2 * (t : ℂ) * I)).re := by
  have hσ0 : (1 : ℝ) < (σ : ℂ).re := by simpa using hσ
  have hσ1 : (1 : ℝ) < ((σ : ℂ) + (t : ℂ) * I).re := by
    have : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp
    rw [this]; exact hσ
  have hσ2 : (1 : ℝ) < ((σ : ℂ) + 2 * (t : ℂ) * I).re := by
    have : ((σ : ℂ) + 2 * (t : ℂ) * I).re = σ := by simp
    rw [this]; exact hσ
  have S₀ : Summable (LSeries.term ((fun u : ℕ ↦ ((1 : DirichletCharacter ℂ q) u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ)) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt 1 hσ0
  have S₁ : Summable (LSeries.term ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) ((σ : ℂ) + (t : ℂ) * I)) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hσ1
  have S₂ : Summable (LSeries.term ((fun u : ℕ ↦ ((χ ^ 2) u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) ((σ : ℂ) + 2 * (t : ℂ) * I)) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt (χ ^ 2) hσ2
  have hre₀ : (LSeries ((fun u : ℕ ↦ ((1 : DirichletCharacter ℂ q) u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ)).re
      = ∑' n, (LSeries.term ((fun u : ℕ ↦ ((1 : DirichletCharacter ℂ q) u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ) n).re :=
    Complex.re_tsum S₀
  have hre₁ : (LSeries ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) ((σ : ℂ) + (t : ℂ) * I)).re
      = ∑' n, (LSeries.term ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) ((σ : ℂ) + (t : ℂ) * I) n).re :=
    Complex.re_tsum S₁
  have hre₂ : (LSeries ((fun u : ℕ ↦ ((χ ^ 2) u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) ((σ : ℂ) + 2 * (t : ℂ) * I)).re
      = ∑' n, (LSeries.term ((fun u : ℕ ↦ ((χ ^ 2) u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) ((σ : ℂ) + 2 * (t : ℂ) * I) n).re :=
    Complex.re_tsum S₂
  have hsum₀ := (Complex.hasSum_re S₀.hasSum).summable.mul_left 3
  have hsum₁ := (Complex.hasSum_re S₁.hasSum).summable.mul_left 4
  have hsum₂ := (Complex.hasSum_re S₂.hasSum).summable
  rw [hre₀, hre₁, hre₂, ← tsum_mul_left, ← tsum_mul_left,
    ← hsum₀.tsum_add hsum₁, ← (hsum₀.add hsum₁).tsum_add hsum₂]
  exact tsum_nonneg fun n => three_four_one_termwise χ σ t n
theorem three_four_one_logDeriv {q : ℕ} (χ : DirichletCharacter ℂ q) {σ : ℝ} (hσ : 1 < σ)
    (t : ℝ) :
    0 ≤ 3 * (-deriv (LSeries (fun u : ℕ ↦ ((1 : DirichletCharacter ℂ q) u : ℂ))) (σ : ℂ)
              / LSeries (fun u : ℕ ↦ ((1 : DirichletCharacter ℂ q) u : ℂ)) (σ : ℂ)).re
      + 4 * (-deriv (LSeries (fun u : ℕ ↦ (χ u : ℂ))) ((σ : ℂ) + (t : ℂ) * I)
              / LSeries (fun u : ℕ ↦ (χ u : ℂ)) ((σ : ℂ) + (t : ℂ) * I)).re
      + (-deriv (LSeries (fun u : ℕ ↦ ((χ ^ 2) u : ℂ))) ((σ : ℂ) + 2 * (t : ℂ) * I)
              / LSeries (fun u : ℕ ↦ ((χ ^ 2) u : ℂ)) ((σ : ℂ) + 2 * (t : ℂ) * I)).re := by
  have hσ0 : (1 : ℝ) < (σ : ℂ).re := by simpa using hσ
  have hσ1 : (1 : ℝ) < ((σ : ℂ) + (t : ℂ) * I).re := by
    have : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp
    rw [this]; exact hσ
  have hσ2 : (1 : ℝ) < ((σ : ℂ) + 2 * (t : ℂ) * I).re := by
    have : ((σ : ℂ) + 2 * (t : ℂ) * I).re = σ := by simp
    rw [this]; exact hσ
  rw [neg_logDeriv_LSeries_eq_LSeries_twist (1 : DirichletCharacter ℂ q) hσ0,
    neg_logDeriv_LSeries_eq_LSeries_twist χ hσ1,
    neg_logDeriv_LSeries_eq_LSeries_twist (χ ^ 2) hσ2]
  exact three_four_one χ hσ t
end Salt.SW
end
end

-- Salt.LogExp
section
namespace Salt
theorem le_log_of_exp_le {c x : ℝ} (h : Real.exp c ≤ x) : c ≤ Real.log x :=
  (Real.le_log_iff_exp_le ((Real.exp_pos c).trans_le h)).2 h
end Salt
end

-- Salt.SW.ZetaPole
section

open Filter Topology MeasureTheory
namespace Salt.SW
private lemma zf_antitone {σ : ℝ} (hσ0 : 0 ≤ σ) :
    AntitoneOn (fun x : ℝ => x ^ (-σ)) (Set.Ici 1) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  simp only
  rw [Real.rpow_neg (by linarith : (0:ℝ) ≤ a), Real.rpow_neg (by linarith : (0:ℝ) ≤ b)]
  exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) σ)
    (Real.rpow_le_rpow (by linarith) hab hσ0)
private lemma glogf_antitone {σ : ℝ} (hσ : 1 < σ) :
    AntitoneOn (fun t : ℝ => Real.log t * t ^ (-σ)) (Set.Ici 3) := by
  have hlog3gt1 : (1:ℝ) < Real.log 3 := by
    rw [show (1:ℝ) = Real.log (Real.exp 1) by rw [Real.log_exp]]
    exact Real.log_lt_log (Real.exp_pos 1) (lt_trans Real.exp_one_lt_d9 (by norm_num))
  apply antitoneOn_of_deriv_nonpos (convex_Ici 3)
  ·
    intro x hx
    simp only [Set.mem_Ici] at hx
    exact ((Real.continuousAt_log (by linarith : x ≠ 0)).mul
      (Real.continuousAt_rpow_const x (-σ) (Or.inl (by linarith)))).continuousWithinAt
  ·
    intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    have hx0 : x ≠ 0 := by linarith
    exact ((Real.hasDerivAt_log hx0).mul
      (Real.hasDerivAt_rpow_const (Or.inl hx0))).differentiableAt.differentiableWithinAt
  ·
    intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    have hxpos : 0 < x := by linarith
    have hd : HasDerivAt (fun t => Real.log t * t ^ (-σ))
        (x⁻¹ * x ^ (-σ) + Real.log x * (-σ * x ^ ((-σ) - 1))) x :=
      (Real.hasDerivAt_log hxpos.ne').mul (Real.hasDerivAt_rpow_const (Or.inl hxpos.ne'))
    rw [hd.deriv]
    have key1 : x⁻¹ * x ^ (-σ) = x ^ ((-σ) - 1) := by
      rw [Real.rpow_sub hxpos, Real.rpow_one, div_eq_mul_inv, mul_comm]
    have hfac : x⁻¹ * x ^ (-σ) + Real.log x * (-σ * x ^ ((-σ) - 1))
        = x ^ ((-σ) - 1) * (1 - σ * Real.log x) := by rw [key1]; ring
    rw [hfac]
    have hpos : 0 < x ^ ((-σ) - 1) := Real.rpow_pos_of_pos hxpos _
    have hlogx : 1 < Real.log x :=
      lt_of_lt_of_le hlog3gt1 (Real.log_le_log (by norm_num) (by linarith))
    have hsig : 1 ≤ σ * Real.log x := by nlinarith only [hσ, hlogx]
    exact mul_nonpos_of_nonneg_of_nonpos hpos.le (by linarith)
private lemma zf_intervalIntegrable {σ : ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun t : ℝ => t ^ (-σ)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro x hx
  have hx0 : 0 < x := by
    rcases le_total a b with hab | hab
    · rw [Set.uIcc_of_le hab] at hx; exact lt_of_lt_of_le ha hx.1
    · rw [Set.uIcc_of_ge hab] at hx; exact lt_of_lt_of_le hb hx.1
  exact (Real.continuousAt_rpow_const x (-σ) (Or.inl hx0.ne')).continuousWithinAt
private lemma glogf_intervalIntegrable {σ : ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun t : ℝ => Real.log t * t ^ (-σ)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro x hx
  have hx0 : 0 < x := by
    rcases le_total a b with hab | hab
    · rw [Set.uIcc_of_le hab] at hx; exact lt_of_lt_of_le ha hx.1
    · rw [Set.uIcc_of_ge hab] at hx; exact lt_of_lt_of_le hb hx.1
  exact ((Real.continuousAt_log hx0.ne').mul
    (Real.continuousAt_rpow_const x (-σ) (Or.inl hx0.ne'))).continuousWithinAt
private lemma integral_zf {σ : ℝ} (hσ : 1 < σ) (M : ℝ) (hM : 1 ≤ M) :
    ∫ x in (1:ℝ)..M, x ^ (-σ) = M ^ (1 - σ) / (1 - σ) - 1 / (1 - σ) := by
  have h1σ : (1:ℝ) - σ ≠ 0 := by linarith
  have hderiv : ∀ x ∈ Set.uIcc (1:ℝ) M,
      HasDerivAt (fun t => t ^ (1 - σ) / (1 - σ)) (x ^ (-σ)) x := by
    intro x hx
    rw [Set.uIcc_of_le hM] at hx
    have hxpos : 0 < x := lt_of_lt_of_le one_pos hx.1
    have h := (Real.hasDerivAt_rpow_const (x := x) (p := 1 - σ)
      (Or.inl hxpos.ne')).div_const (1 - σ)
    have hval : (1 - σ) * x ^ ((1 - σ) - 1) / (1 - σ) = x ^ (-σ) := by
      rw [show (1 - σ) - 1 = -σ by ring]; field_simp
    rwa [hval] at h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (zf_intervalIntegrable (by norm_num) (by linarith)), Real.one_rpow]
private lemma integral_glogf_le {σ : ℝ} (hσ : 1 < σ) (M : ℝ) (hM : 1 ≤ M) :
    ∫ x in (1:ℝ)..M, Real.log x * x ^ (-σ) ≤ 1 / (σ - 1) ^ 2 := by
  have hσ1 : σ - 1 ≠ 0 := by linarith
  let F : ℝ → ℝ := fun t => (-(((σ - 1) * Real.log t + 1) * t ^ (1 - σ))) / (σ - 1) ^ 2
  have hderiv : ∀ x ∈ Set.uIcc (1:ℝ) M, HasDerivAt F (Real.log x * x ^ (-σ)) x := by
    intro x hx
    rw [Set.uIcc_of_le hM] at hx
    have hxpos : 0 < x := lt_of_lt_of_le one_pos hx.1
    have hu : HasDerivAt (fun t => (σ - 1) * Real.log t + 1) ((σ - 1) * x⁻¹) x :=
      ((Real.hasDerivAt_log hxpos.ne').const_mul (σ - 1)).add_const 1
    have hv : HasDerivAt (fun t : ℝ => t ^ (1 - σ)) ((1 - σ) * x ^ ((1 - σ) - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hxpos.ne')
    have hdiv := (((hu.mul hv).neg).div_const ((σ - 1) ^ 2))
    have hpow : x ^ (1 - σ) = x * x ^ (-σ) := by
      rw [Real.rpow_sub hxpos, Real.rpow_one, Real.rpow_neg hxpos.le, div_eq_mul_inv]
    have hval : (-((σ - 1) * x⁻¹ * x ^ (1 - σ)
          + ((σ - 1) * Real.log x + 1) * ((1 - σ) * x ^ ((1 - σ) - 1)))) / (σ - 1) ^ 2
        = Real.log x * x ^ (-σ) := by
      rw [show (1 - σ) - 1 = -σ by ring, hpow]
      field_simp
      ring
    rw [hval] at hdiv
    exact hdiv
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (glogf_intervalIntegrable (by norm_num) (by linarith))
  rw [hFTC]
  have hF1 : F 1 = -(1 / (σ - 1) ^ 2) := by
    change (-(((σ - 1) * Real.log 1 + 1) * (1:ℝ) ^ (1 - σ))) / (σ - 1) ^ 2 = -(1 / (σ - 1) ^ 2)
    rw [Real.log_one, Real.one_rpow]; ring
  have hFM : F M ≤ 0 := by
    change (-(((σ - 1) * Real.log M + 1) * M ^ (1 - σ))) / (σ - 1) ^ 2 ≤ 0
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    rw [neg_nonpos]
    have hnn : 0 ≤ (σ - 1) * Real.log M + 1 := by nlinarith [Real.log_nonneg hM]
    exact mul_nonneg hnn (Real.rpow_pos_of_pos (by linarith) _).le
  rw [hF1]; linarith
private lemma ofReal_zeta_term (n : ℕ) (σ : ℝ) :
    ((((n : ℝ) ^ (-σ)) : ℝ) : ℂ) = 1 / (n : ℂ) ^ (σ : ℂ) := by
  rw [Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast, Complex.ofReal_neg,
    Complex.cpow_neg, ← one_div]
private lemma term_log_eq (n : ℕ) (σ : ℝ) :
    LSeries.term ((fun u : ℕ ↦ (Complex.log u : ℂ))) (σ : ℂ) n = ((Real.log (n : ℝ) * (n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
  rw [LSeries.term_def₀ (by simp) (σ : ℂ) n, Complex.ofReal_mul, ← Complex.natCast_log]
  congr 1
  rw [Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast, Complex.ofReal_neg]
theorem neg_logDeriv_zeta_le {σ : ℝ} (h1 : 1 < σ) (h2 : σ ≤ 2) :
    (-deriv riemannZeta σ / riemannZeta σ).re ≤ 1 / (σ - 1) + 1 := by
  have hσC : (1 : ℝ) < (σ : ℂ).re := by rw [Complex.ofReal_re]; exact h1
  have hσ0 : (0 : ℝ) ≤ σ := by linarith
  have hp : 0 < σ - 1 := by linarith
  set Z : ℝ := ∑' n : ℕ, (n : ℝ) ^ (-σ) with hZ_def
  have hZsummable : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
    have : (fun n : ℕ => (n : ℝ) ^ (-σ)) = (fun n : ℕ => 1 / (n : ℝ) ^ σ) := by
      funext n; rw [Real.rpow_neg (Nat.cast_nonneg n), one_div]
    rw [this]; exact Real.summable_one_div_nat_rpow.mpr h1
  have hzeta : riemannZeta (σ : ℂ) = (Z : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hσC, hZ_def, Complex.ofReal_tsum]
    exact tsum_congr (fun n => (ofReal_zeta_term n σ).symm)
  have hZlb : 1 / (σ - 1) ≤ Z := by
    have key : ∀ M : ℕ, 1 ≤ M → (M : ℝ) ^ (1 - σ) / (1 - σ) - 1 / (1 - σ) ≤ Z := by
      intro M hM
      have hle : ∫ x in (1:ℝ)..(M : ℝ), x ^ (-σ) ≤ ∑ k ∈ Finset.Ico 1 M, ((k : ℝ)) ^ (-σ) := by
        have hanti : AntitoneOn (fun x : ℝ => x ^ (-σ)) (Set.Icc (↑(1 : ℕ)) (↑M)) :=
          (zf_antitone hσ0).mono (by rw [Nat.cast_one]; exact Set.Icc_subset_Ici_self)
        have := AntitoneOn.integral_le_sum_Ico hM hanti
        rwa [Nat.cast_one] at this
      have hsum : ∑ k ∈ Finset.Ico 1 M, ((k : ℝ)) ^ (-σ) ≤ Z :=
        Summable.sum_le_tsum _ (fun i _ => Real.rpow_nonneg (Nat.cast_nonneg i) _) hZsummable
      rw [integral_zf h1 (M : ℝ) (by exact_mod_cast hM)] at hle
      linarith
    have htend0 : Tendsto (fun M : ℕ => (M : ℝ) ^ (1 - σ)) atTop (𝓝 0) := by
      have hrw : (fun M : ℕ => (M : ℝ) ^ (1 - σ)) = (fun M : ℕ => (M : ℝ) ^ (-(σ - 1))) := by
        funext M; rw [show (1:ℝ) - σ = -(σ - 1) by ring]
      rw [hrw]
      exact (tendsto_rpow_neg_atTop hp).comp tendsto_natCast_atTop_atTop
    have h1σ : (1 : ℝ) - σ ≠ 0 := by linarith
    have hσ1' : σ - 1 ≠ 0 := by linarith
    have htend : Tendsto (fun M : ℕ => (M : ℝ) ^ (1 - σ) / (1 - σ) - 1 / (1 - σ)) atTop
        (𝓝 (1 / (σ - 1))) := by
      have h := (htend0.div_const (1 - σ)).sub_const (1 / (1 - σ))
      have heq : (0 : ℝ) / (1 - σ) - 1 / (1 - σ) = 1 / (σ - 1) := by field_simp; ring
      rwa [heq] at h
    exact le_of_tendsto htend (by filter_upwards [eventually_ge_atTop 1] with M hM using key M hM)
  have hZpos : 0 < Z := lt_of_lt_of_le (one_div_pos.mpr hp) hZlb
  set g : ℕ → ℝ := fun n => Real.log (n : ℝ) * (n : ℝ) ^ (-σ) with hg_def
  have hg_nonneg : ∀ n, 0 ≤ g n := by
    intro n; rw [hg_def]
    exact mul_nonneg (Real.log_natCast_nonneg n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hLSS : LSeriesSummable ((fun u : ℕ ↦ (Complex.log u : ℂ))) (σ : ℂ) := by
    have h := LSeriesSummable_logMul_of_lt_re (f := (1 : ℕ → ℂ)) (s := (σ : ℂ))
      (by rw [LSeries.abscissaOfAbsConv_one]; exact_mod_cast h1)
    have heq : LSeries.logMul (1 : ℕ → ℂ) = (fun u : ℕ ↦ (Complex.log u : ℂ)) := by
      funext n; simp [LSeries.logMul]
    rwa [heq] at h
  have hg_summable : Summable g := by
    rw [← Complex.summable_ofReal]
    exact Summable.congr hLSS (fun n => term_log_eq n σ)
  set Slog : ℝ := ∑' n, g n with hSlog_def
  have hlog_eq : LSeries ((fun u : ℕ ↦ (Complex.log u : ℂ))) (σ : ℂ) = (Slog : ℂ) := by
    change ∑' n, LSeries.term ((fun u : ℕ ↦ (Complex.log u : ℂ))) (σ : ℂ) n = (Slog : ℂ)
    rw [hSlog_def, Complex.ofReal_tsum]
    exact tsum_congr (fun n => term_log_eq n σ)
  have htail : ∑' n : ℕ, g (n + 4) ≤ 1 / (σ - 1) ^ 2 := by
    apply Real.tsum_le_of_sum_range_le (fun i => hg_nonneg _)
    intro N
    have hcmp := AntitoneOn.sum_le_integral (x₀ := (3 : ℝ)) (a := N)
      (f := fun t => Real.log t * t ^ (-σ))
      ((glogf_antitone h1).mono (by
        intro y hy; simp only [Set.mem_Icc] at hy; exact Set.mem_Ici.mpr hy.1))
    have hL : ∀ i : ℕ, (fun t => Real.log t * t ^ (-σ)) ((3 : ℝ) + ↑(i + 1)) = g (i + 4) := by
      intro i
      have hcast : (3 : ℝ) + ↑(i + 1) = ↑(i + 4) := by push_cast; ring
      simp only [hg_def, hcast]
    have hI : ∫ t in (3:ℝ)..(3 + ↑N), Real.log t * t ^ (-σ) ≤ 1 / (σ - 1) ^ 2 := by
      have hsplit : ∫ t in (1:ℝ)..(3 + ↑N), Real.log t * t ^ (-σ)
          = (∫ t in (1:ℝ)..(3:ℝ), Real.log t * t ^ (-σ))
            + ∫ t in (3:ℝ)..(3 + ↑N), Real.log t * t ^ (-σ) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (glogf_intervalIntegrable (by norm_num) (by norm_num))
          (glogf_intervalIntegrable (by norm_num) (by positivity))).symm
      have hnn13 : 0 ≤ ∫ t in (1:ℝ)..(3:ℝ), Real.log t * t ^ (-σ) := by
        apply intervalIntegral.integral_nonneg (by norm_num)
        intro t ht
        simp only [Set.mem_Icc] at ht
        exact mul_nonneg (Real.log_nonneg ht.1) (Real.rpow_nonneg (by linarith) _)
      have hbig := integral_glogf_le h1 (3 + ↑N) (by have := Nat.cast_nonneg (α := ℝ) N; linarith)
      linarith
    calc ∑ i ∈ Finset.range N, g (i + 4)
        = ∑ i ∈ Finset.range N, (fun t => Real.log t * t ^ (-σ)) ((3 : ℝ) + ↑(i + 1)) :=
          Finset.sum_congr rfl (fun i _ => (hL i).symm)
      _ ≤ ∫ t in (3:ℝ)..(3 + ↑N), Real.log t * t ^ (-σ) := hcmp
      _ ≤ 1 / (σ - 1) ^ 2 := hI
  have hg23 : g 2 + g 3 ≤ 1 := by
    have hg2 : g 2 ≤ 1 / 2 := by
      rw [hg_def]
      have h2p : (2 : ℝ) ^ (-σ) ≤ 1 / 2 := by
        rw [show (1:ℝ)/2 = (2:ℝ) ^ (-1:ℝ) by rw [Real.rpow_neg_one]; norm_num]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hl2 : Real.log ((2:ℕ) : ℝ) ≤ 1 := by
        rw [Nat.cast_ofNat]; linarith [Real.log_two_lt_d9]
      have hlnn : 0 ≤ Real.log ((2:ℕ) : ℝ) := Real.log_natCast_nonneg 2
      have hrnn : 0 ≤ (2 : ℝ) ^ (-σ) := Real.rpow_nonneg (by norm_num) _
      calc Real.log ((2:ℕ) : ℝ) * ((2:ℕ) : ℝ) ^ (-σ)
          = Real.log ((2:ℕ) : ℝ) * (2 : ℝ) ^ (-σ) := by rw [Nat.cast_ofNat]
        _ ≤ 1 * (1 / 2) := by
            apply mul_le_mul hl2 h2p hrnn (by norm_num)
        _ = 1 / 2 := by ring
    have hg3 : g 3 ≤ 1 / 2 := by
      rw [hg_def]
      have h3p : (3 : ℝ) ^ (-σ) ≤ 1 / 3 := by
        rw [show (1:ℝ)/3 = (3:ℝ) ^ (-1:ℝ) by rw [Real.rpow_neg_one]; norm_num]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hlog3 : Real.log ((3:ℕ) : ℝ) ≤ 2 * Real.log 2 := by
        rw [Nat.cast_ofNat, show (2:ℝ) * Real.log 2 = Real.log ((2:ℝ) ^ (2:ℕ)) by
          rw [Real.log_pow]; push_cast; ring]
        exact Real.log_le_log (by norm_num) (by norm_num)
      have hlnn : 0 ≤ Real.log ((3:ℕ) : ℝ) := Real.log_natCast_nonneg 3
      have hrnn : 0 ≤ (3 : ℝ) ^ (-σ) := Real.rpow_nonneg (by norm_num) _
      calc Real.log ((3:ℕ) : ℝ) * ((3:ℕ) : ℝ) ^ (-σ)
          = Real.log ((3:ℕ) : ℝ) * (3 : ℝ) ^ (-σ) := by rw [Nat.cast_ofNat]
        _ ≤ (2 * Real.log 2) * (1 / 3) := by
            apply mul_le_mul hlog3 h3p hrnn (by positivity)
        _ ≤ 1 / 2 := by linarith only [Real.log_two_lt_d9]
    linarith
  have hSlog : Slog ≤ 1 / (σ - 1) ^ 2 + 1 := by
    have hsplit : Slog = (∑ i ∈ Finset.range 4, g i) + ∑' n, g (n + 4) := by
      rw [hSlog_def]; exact (Summable.sum_add_tsum_nat_add 4 hg_summable).symm
    have hg0 : g 0 = 0 := by rw [hg_def]; simp [Real.log_zero]
    have hg1 : g 1 = 0 := by rw [hg_def]; simp [Real.log_one]
    have hsum4 : (∑ i ∈ Finset.range 4, g i) = g 2 + g 3 := by
      simp [Finset.sum_range_succ, hg0, hg1]
    rw [hsplit, hsum4]
    linarith [htail, hg23]
  have hval : (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re = Slog / Z := by
    have hderiv : -deriv riemannZeta (σ : ℂ) = (Slog : ℂ) := by
      have hz_eq : deriv riemannZeta (σ : ℂ) = deriv (LSeries (1 : ℕ → ℂ)) (σ : ℂ) := by
        apply Filter.EventuallyEq.deriv_eq
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hσC] with z hz
        exact (LSeries_one_eq_riemannZeta hz).symm
      rw [hz_eq, LSeries_deriv (by rw [LSeries.abscissaOfAbsConv_one]; exact_mod_cast h1), neg_neg]
      rw [show LSeries.logMul (1 : ℕ → ℂ) = (fun u : ℕ ↦ (Complex.log u : ℂ)) by funext n; simp [LSeries.logMul]]
      exact hlog_eq
    rw [hderiv, hzeta, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [hval]
  have hZinv : 1 / Z ≤ σ - 1 := by
    rw [div_le_iff₀ hZpos]
    have h := mul_le_mul_of_nonneg_left hZlb hp.le
    rwa [mul_one_div, div_self hp.ne'] at h
  calc Slog / Z = Slog * (1 / Z) := by rw [mul_one_div]
    _ ≤ (1 / (σ - 1) ^ 2 + 1) * (σ - 1) := by
        exact mul_le_mul hSlog hZinv (one_div_nonneg.mpr hZpos.le) (by positivity)
    _ = 1 / (σ - 1) + (σ - 1) := by field_simp
    _ ≤ 1 / (σ - 1) + 1 := by linarith
theorem neg_logDeriv_LFunction_trivChar_le (q : ℕ) [NeZero q] {σ : ℝ}
    (h1 : 1 < σ) (h2 : σ ≤ 2) :
    (-logDeriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q)) (σ : ℂ)).re
      ≤ 1 / (σ - 1) + 1 := by
  have hσC : (1 : ℝ) < (σ : ℂ).re := by rw [Complex.ofReal_re]; exact h1
  have hσ1 : (σ : ℂ) ≠ 1 := fun h => by
    have := congrArg Complex.re h; rw [Complex.ofReal_re, Complex.one_re] at this; linarith
  have hrp : ∀ p ∈ q.primeFactors, (0 : ℝ) < (p : ℝ) ^ (-σ) ∧ (p : ℝ) ^ (-σ) < 1 := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    exact ⟨Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < p)) _,
      Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < p)) (by linarith)⟩
  have hpcpow : ∀ p ∈ q.primeFactors,
      (p : ℂ) ^ (-(σ : ℂ)) = (((p : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    intro p hp
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow (by positivity)]
  have hfac_ne : ∀ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-(σ : ℂ))) ≠ 0 := by
    intro p hp
    rw [hpcpow p hp, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_ne_zero]
    exact ne_of_gt (by linarith [(hrp p hp).2])
  have hp_ne : ∀ p ∈ q.primeFactors, (p : ℂ) ≠ 0 := fun p hp => by
    exact_mod_cast (Nat.pos_of_mem_primeFactors hp).ne'
  set P : ℂ → ℂ := fun s => ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s)) with hP_def
  have hP0 : P (σ : ℂ) ≠ 0 := by rw [hP_def]; exact Finset.prod_ne_zero_iff.mpr hfac_ne
  have hζ0 : riemannZeta (σ : ℂ) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hσC
  have hfac_diff : ∀ p ∈ q.primeFactors,
      DifferentiableAt ℂ (fun s : ℂ => 1 - (p : ℂ) ^ (-s)) (σ : ℂ) := fun p hp =>
    (differentiableAt_const 1).sub ((differentiableAt_id.neg).const_cpow (Or.inl (hp_ne p hp)))
  have hPdiff : DifferentiableAt ℂ P (σ : ℂ) := by
    rw [hP_def]; exact DifferentiableAt.fun_finsetProd hfac_diff
  have hζdiff : DifferentiableAt ℂ riemannZeta (σ : ℂ) := differentiableAt_riemannZeta hσ1
  have hLmul : logDeriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q)) (σ : ℂ)
      = logDeriv P (σ : ℂ) + logDeriv riemannZeta (σ : ℂ) := by
    have hEq : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) =ᶠ[𝓝 (σ : ℂ)]
        fun s => P s * riemannZeta s := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hσ1] with s hs
      rw [hP_def]
      exact DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (by simpa using hs)
    have hcong : logDeriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q)) (σ : ℂ)
        = logDeriv (fun s => P s * riemannZeta s) (σ : ℂ) := by
      simp only [logDeriv_apply, hEq.deriv_eq, hEq.eq_of_nhds]
    rw [hcong, logDeriv_mul (σ : ℂ) hP0 hζ0 hPdiff hζdiff]
  have hPfacval : ∀ p ∈ q.primeFactors,
      logDeriv (fun s : ℂ => 1 - (p : ℂ) ^ (-s)) (σ : ℂ)
        = ((Real.log p * (p : ℝ) ^ (-σ) / (1 - (p : ℝ) ^ (-σ)) : ℝ) : ℂ) := by
    intro p hp
    have hg : HasDerivAt (fun s : ℂ => -s) (-1 : ℂ) (σ : ℂ) := (hasDerivAt_id (σ : ℂ)).neg
    have hcp : HasDerivAt (fun s : ℂ => (p : ℂ) ^ (-s))
        ((p : ℂ) ^ (-(σ : ℂ)) * Complex.log p * (-1)) (σ : ℂ) :=
      hg.const_cpow (Or.inl (hp_ne p hp))
    have hfp : HasDerivAt (fun s : ℂ => 1 - (p : ℂ) ^ (-s))
        (Complex.log p * (p : ℂ) ^ (-(σ : ℂ))) (σ : ℂ) := by
      have h := hcp.const_sub 1
      rw [show -((p : ℂ) ^ (-(σ : ℂ)) * Complex.log p * (-1))
        = Complex.log p * (p : ℂ) ^ (-(σ : ℂ)) by ring] at h
      exact h
    rw [logDeriv_apply, hfp.deriv, hpcpow p hp, ← Complex.natCast_log, ← Complex.ofReal_mul,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div]
  have hPre : 0 ≤ (logDeriv P (σ : ℂ)).re := by
    have hsum : logDeriv P (σ : ℂ)
        = ∑ p ∈ q.primeFactors, logDeriv (fun s : ℂ => 1 - (p : ℂ) ^ (-s)) (σ : ℂ) := by
      rw [hP_def]; exact logDeriv_prod hfac_ne hfac_diff
    rw [hsum, Complex.re_sum]
    refine Finset.sum_nonneg (fun p hp => ?_)
    rw [hPfacval p hp, Complex.ofReal_re]
    exact div_nonneg
      (mul_nonneg (Real.log_natCast_nonneg p) (Real.rpow_nonneg (by positivity) _))
      (by linarith [(hrp p hp).2])
  have hζbound : (-(logDeriv riemannZeta (σ : ℂ))).re ≤ 1 / (σ - 1) + 1 := by
    rw [logDeriv_apply, ← neg_div]
    exact neg_logDeriv_zeta_le h1 h2
  rw [hLmul, neg_add, Complex.add_re]
  have hPneg : (-(logDeriv P (σ : ℂ))).re ≤ 0 := by rw [Complex.neg_re]; linarith [hPre]
  linarith [hζbound, hPneg]
end Salt.SW
end

-- Salt.SW.EulerBridge
section
namespace Salt.SW
open Complex DirichletCharacter Finset Filter
open scoped Topology
instance instNeZeroConductor {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} :
    NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
noncomputable def eulerFactor {M : ℕ} (ψ : DirichletCharacter ℂ M) (p : ℕ) : ℂ → ℂ :=
  fun s => 1 - ψ p * (p : ℂ) ^ (-s)
noncomputable def eulerCorr {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  ∏ p ∈ q.primeFactors, eulerFactor χ.primitiveCharacter p s
theorem hasDerivAt_eulerFactor {M : ℕ} (ψ : DirichletCharacter ℂ M) {p : ℕ} (hp : p.Prime)
    (s : ℂ) :
    HasDerivAt (eulerFactor ψ p) (ψ p * (p : ℂ) ^ (-s) * Complex.log p) s := by
  have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hc : HasDerivAt (fun z : ℂ => (p : ℂ) ^ (-z))
      ((p : ℂ) ^ (-s) * Complex.log p * (-1)) s :=
    ((hasDerivAt_id s).neg).const_cpow (Or.inl hpc)
  have key := (hasDerivAt_const s (1 : ℂ)).sub (hc.const_mul (ψ p))
  have hval : (0 : ℂ) - ψ p * ((p : ℂ) ^ (-s) * Complex.log p * (-1))
      = ψ p * (p : ℂ) ^ (-s) * Complex.log p := by ring
  rw [hval] at key
  exact key
theorem differentiableAt_eulerFactor {M : ℕ} (ψ : DirichletCharacter ℂ M) {p : ℕ} (hp : p.Prime)
    (s : ℂ) : DifferentiableAt ℂ (eulerFactor ψ p) s :=
  (hasDerivAt_eulerFactor ψ hp s).differentiableAt
theorem eulerFactor_ne_zero {M : ℕ} (ψ : DirichletCharacter ℂ M) {p : ℕ} (hp : p.Prime)
    {s : ℂ} (hs : 0 < s.re) : eulerFactor ψ p s ≠ 0 := by
  have hP0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hP1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hcpow : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
    rw [show (p : ℂ) = ((p : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos hP0, Complex.neg_re]
  have hlt1 : (p : ℝ) ^ (-s.re) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hP1 (by linarith)
  have hnorm : ‖ψ p * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul, hcpow]
    calc ‖ψ p‖ * (p : ℝ) ^ (-s.re) ≤ 1 * (p : ℝ) ^ (-s.re) := by
          gcongr; exact ψ.norm_le_one _
      _ = (p : ℝ) ^ (-s.re) := one_mul _
      _ < 1 := hlt1
  intro h
  rw [eulerFactor, sub_eq_zero] at h
  rw [← h, norm_one] at hnorm
  exact lt_irrefl 1 hnorm
theorem eulerCorr_ne_zero {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re) :
    eulerCorr χ s ≠ 0 := by
  rw [eulerCorr, Finset.prod_ne_zero_iff]
  exact fun p hp => eulerFactor_ne_zero _ (Nat.prime_of_mem_primeFactors hp) hs
theorem LFunction_eq_primitive_mul {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (h1 : χ ≠ 1 ∨ s ≠ 1) :
    LFunction χ s = LFunction χ.primitiveCharacter s * eulerCorr χ s := by
  have h1' : χ.primitiveCharacter ≠ 1 ∨ s ≠ 1 := by
    rcases h1 with hχ | hs1
    · exact Or.inl fun hp => hχ (by
        rw [← changeLevel_primitiveCharacter χ, hp, changeLevel_one])
    · exact Or.inr hs1
  have h := LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter h1'
  rw [changeLevel_primitiveCharacter] at h
  rw [h]; rfl
theorem logDeriv_LFunction_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 0 < s.re) (hL₁ : LFunction χ.primitiveCharacter s ≠ 0) (h1 : χ ≠ 1 ∨ s ≠ 1) :
    logDeriv (LFunction χ) s
      = logDeriv (LFunction χ.primitiveCharacter) s
        + ∑ p ∈ q.primeFactors, logDeriv (eulerFactor χ.primitiveCharacter p) s := by
  have h1' : χ.primitiveCharacter ≠ 1 ∨ s ≠ 1 := by
    rcases h1 with hχ | hs1
    · exact Or.inl fun hp => hχ (by
        rw [← changeLevel_primitiveCharacter χ, hp, changeLevel_one])
    · exact Or.inr hs1
  have hev : LFunction χ =ᶠ[𝓝 s] (fun z => LFunction χ.primitiveCharacter z * eulerCorr χ z) := by
    rcases h1 with hχ | hs1
    · exact Filter.Eventually.of_forall
        (fun z => LFunction_eq_primitive_mul χ (Or.inl hχ))
    · refine Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds (by simpa using hs1))
        (fun z (hz : z ∈ ({1}ᶜ : Set ℂ)) => ?_)
      exact LFunction_eq_primitive_mul χ (Or.inr (by simpa using hz))
  have hlog_eq : logDeriv (LFunction χ) s
      = logDeriv (fun z => LFunction χ.primitiveCharacter z * eulerCorr χ z) s := by
    rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  have hdL₁ : DifferentiableAt ℂ (LFunction χ.primitiveCharacter) s :=
    differentiableAt_LFunction _ _ h1'.symm
  have hdcorr : DifferentiableAt ℂ (eulerCorr χ) s :=
    DifferentiableAt.fun_finsetProd
      (fun p hp => differentiableAt_eulerFactor _ (Nat.prime_of_mem_primeFactors hp) s)
  have hcorr_ne : eulerCorr χ s ≠ 0 := eulerCorr_ne_zero χ hs
  have hprod : logDeriv (eulerCorr χ) s
      = ∑ p ∈ q.primeFactors, logDeriv (eulerFactor χ.primitiveCharacter p) s :=
    logDeriv_prod (fun p hp => eulerFactor_ne_zero _ (Nat.prime_of_mem_primeFactors hp) hs)
      (fun p hp => differentiableAt_eulerFactor _ (Nat.prime_of_mem_primeFactors hp) s)
  rw [hlog_eq, logDeriv_mul s hL₁ hcorr_ne hdL₁ hdcorr, hprod]
theorem LFunction_eq_zero_iff_primitive {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 0 < s.re) (h1 : χ ≠ 1 ∨ s ≠ 1) :
    LFunction χ s = 0 ↔ LFunction χ.primitiveCharacter s = 0 := by
  rw [LFunction_eq_primitive_mul χ h1, mul_eq_zero]
  refine ⟨fun h => h.resolve_right (eulerCorr_ne_zero χ hs), Or.inl⟩
theorem norm_logDeriv_eulerFactor_le {M : ℕ} (ψ : DirichletCharacter ℂ M) {p : ℕ} (hp : p.Prime)
    {s : ℂ} (hs : 1 ≤ s.re) : ‖logDeriv (eulerFactor ψ p) s‖ ≤ Real.log p := by
  have hP0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hP1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have hP2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hLnn : 0 ≤ Real.log p := Real.log_nonneg hP1
  have hcast : (p : ℂ) = ((p : ℝ) : ℂ) := (Complex.ofReal_natCast p).symm
  set pσ : ℝ := (p : ℝ) ^ (-s.re) with hpσ
  have hpσ0 : 0 < pσ := Real.rpow_pos_of_pos hP0 _
  have hge : (2 : ℝ) ≤ (p : ℝ) ^ s.re :=
    le_trans hP2 (by simpa using Real.rpow_le_rpow_of_exponent_le hP1 hs)
  have hprod1 : pσ * (p : ℝ) ^ s.re = 1 := by
    rw [hpσ, ← Real.rpow_add hP0, neg_add_cancel, Real.rpow_zero]
  have hpσ_half : pσ ≤ 1 / 2 := by
    linarith only [hprod1, mul_le_mul_of_nonneg_left hge hpσ0.le]
  have hden : 0 < 1 - pσ := by linarith
  have hderiv : deriv (eulerFactor ψ p) s = ψ p * (p : ℂ) ^ (-s) * Complex.log p :=
    (hasDerivAt_eulerFactor ψ hp s).deriv
  have hcpow : ‖(p : ℂ) ^ (-s)‖ = pσ := by
    rw [hpσ, hcast, Complex.norm_cpow_eq_rpow_re_of_pos hP0, Complex.neg_re]
  have hlogp : ‖Complex.log (p : ℂ)‖ = Real.log p := by
    rw [hcast, ← Complex.ofReal_log hP0.le, Complex.norm_of_nonneg (Real.log_nonneg hP1)]
  have hnum : ‖deriv (eulerFactor ψ p) s‖ ≤ pσ * Real.log p := by
    rw [hderiv, norm_mul, norm_mul, hcpow, hlogp]
    calc ‖ψ p‖ * pσ * Real.log p ≤ 1 * pσ * Real.log p := by gcongr; exact ψ.norm_le_one _
      _ = pσ * Real.log p := by ring
  have hfac : 1 - pσ ≤ ‖eulerFactor ψ p s‖ := by
    have hX : ‖ψ p * (p : ℂ) ^ (-s)‖ ≤ pσ := by
      rw [norm_mul, hcpow]
      calc ‖ψ p‖ * pσ ≤ 1 * pσ := by gcongr; exact ψ.norm_le_one _
        _ = pσ := one_mul _
    have hsub : ‖(1 : ℂ)‖ - ‖ψ p * (p : ℂ) ^ (-s)‖ ≤ ‖eulerFactor ψ p s‖ := by
      rw [eulerFactor]; exact norm_sub_norm_le _ _
    rw [norm_one] at hsub
    linarith
  have hfac0 : 0 < ‖eulerFactor ψ p s‖ := lt_of_lt_of_le hden hfac
  rw [logDeriv_apply, norm_div, div_le_iff₀ hfac0]
  calc ‖deriv (eulerFactor ψ p) s‖
      ≤ pσ * Real.log p := hnum
    _ ≤ Real.log p * (1 - pσ) := by
        linarith only [mul_nonneg hLnn (show (0 : ℝ) ≤ 1 - 2 * pσ by linarith)]
    _ ≤ Real.log p * ‖eulerFactor ψ p s‖ := mul_le_mul_of_nonneg_left hfac hLnn
theorem norm_logDeriv_LFunction_sub_primitive_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 ≤ s.re) (hL₁ : LFunction χ.primitiveCharacter s ≠ 0) (h1 : χ ≠ 1 ∨ s ≠ 1) :
    ‖logDeriv (LFunction χ) s - logDeriv (LFunction χ.primitiveCharacter) s‖ ≤ Real.log q := by
  have hsre : (0 : ℝ) < s.re := lt_of_lt_of_le one_pos hs
  rw [logDeriv_LFunction_eq χ hsre hL₁ h1, add_sub_cancel_left]
  calc ‖∑ p ∈ q.primeFactors, logDeriv (eulerFactor χ.primitiveCharacter p) s‖
      ≤ ∑ p ∈ q.primeFactors, ‖logDeriv (eulerFactor χ.primitiveCharacter p) s‖ :=
        norm_sum_le _ _
    _ ≤ ∑ p ∈ q.primeFactors, Real.log p :=
        Finset.sum_le_sum
          (fun p hp => norm_logDeriv_eulerFactor_le _ (Nat.prime_of_mem_primeFactors hp) hs)
    _ = Real.log (∏ p ∈ q.primeFactors, (p : ℝ)) := by
        rw [Real.log_prod]
        intro p hp
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos.ne'
    _ ≤ Real.log q := by
        apply Real.log_le_log
        · apply Finset.prod_pos
          exact fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
        · rw [← Nat.cast_prod]
          exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q))
            (Nat.prod_primeFactors_dvd q)
end Salt.SW
end

-- Salt.SW.ZeroFree
section
namespace Salt.SW
open Complex DirichletCharacter Filter Metric
open scoped Topology
lemma neg_logDeriv_LSeries_eq {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 1 < s.re) :
    -deriv (LSeries (fun u : ℕ ↦ (ψ u : ℂ))) s / LSeries (fun u : ℕ ↦ (ψ u : ℂ)) s = -logDeriv (LFunction ψ) s := by
  have h1 : LFunction ψ s = LSeries (fun u : ℕ ↦ (ψ u : ℂ)) s := LFunction_eq_LSeries ψ hs
  have h2 : deriv (LFunction ψ) s = deriv (LSeries (fun u : ℕ ↦ (ψ u : ℂ))) s := deriv_LFunction_eq_deriv_LSeries ψ hs
  rw [logDeriv_apply, h1, h2, neg_div]
lemma log_four_M0_le {f q : ℕ} {t γ : ℝ} (hf2 : 2 ≤ f) (hfq : f ≤ q) (hq2 : 2 ≤ q)
    (ht : |t| ≤ 2 * |γ|) :
    Real.log (4 * (5 * (4 + |t|) * Real.sqrt (f : ℝ) * (1 + Real.log (f : ℝ))))
      ≤ 6 * Real.log ((q : ℝ) * (|γ| + 2)) := by
  have hγ0 : (0 : ℝ) ≤ |γ| := abs_nonneg γ
  have hq2R : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have hf2R : (2 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf2
  have hfqR : (f : ℝ) ≤ (q : ℝ) := by exact_mod_cast hfq
  have hfpos : (0 : ℝ) < (f : ℝ) := by linarith
  set Q : ℝ := (q : ℝ) * (|γ| + 2) with hQ
  have hQ4 : (4 : ℝ) ≤ Q := by
    rw [hQ]; linarith only [hq2R, mul_nonneg (show (0 : ℝ) ≤ (q : ℝ) by linarith) hγ0]
  have hQpos : (0 : ℝ) < Q := by linarith
  have hqQ : (q : ℝ) ≤ Q := by rw [hQ]; nlinarith only [hγ0, hQ4, (Nat.cast_nonneg _ : 0 ≤ ↑q)]
  have hfQ : (f : ℝ) ≤ Q := le_trans hfqR hqQ
  have hlogf_nn : (0 : ℝ) ≤ Real.log (f : ℝ) := Real.log_nonneg (by linarith)
  have hb20 : (20 : ℝ) ≤ Q ^ 3 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hQ4 3)
  have hb1 : (4 + |t|) ≤ Q := by
    rw [hQ]
    linarith only [ht, mul_nonneg (show (0 : ℝ) ≤ (q : ℝ) - 2 by linarith)
        (show (0 : ℝ) ≤ |γ| + 2 by linarith)]
  have hQQ2 : Q ≤ Q ^ 2 := by nlinarith only [hQ4]
  have hb2 : Real.sqrt (f : ℝ) ≤ Q := by
    rw [show Q = Real.sqrt (Q ^ 2) from (Real.sqrt_sq hQpos.le).symm]
    exact Real.sqrt_le_sqrt (by linarith only [hQQ2, hqQ, hfqR])
  have hb3 : (1 + Real.log (f : ℝ)) ≤ Q := by
    have hle : Real.log (f : ℝ) + 1 ≤ (f : ℝ) := by
      have h := Real.add_one_le_exp (Real.log (f : ℝ)); rwa [Real.exp_log hfpos] at h
    linarith [hfQ]
  have hn1 : (0 : ℝ) ≤ 4 + |t| := by positivity
  have hn2 : (0 : ℝ) ≤ Real.sqrt (f : ℝ) := Real.sqrt_nonneg _
  have hn3 : (0 : ℝ) ≤ 1 + Real.log (f : ℝ) := by linarith [hlogf_nn]
  have hnQ3 : (0 : ℝ) ≤ Q ^ 3 := by positivity
  have hprod : 4 * (5 * (4 + |t|) * Real.sqrt (f : ℝ) * (1 + Real.log (f : ℝ))) ≤ Q ^ 6 := by
    calc 4 * (5 * (4 + |t|) * Real.sqrt (f : ℝ) * (1 + Real.log (f : ℝ)))
        = 20 * (4 + |t|) * Real.sqrt (f : ℝ) * (1 + Real.log (f : ℝ)) := by ring
      _ ≤ Q ^ 3 * Q * Q * Q :=
          mul_le_mul (mul_le_mul (mul_le_mul hb20 hb1 hn1 hnQ3) hb2 hn2
            (mul_nonneg hnQ3 hQpos.le)) hb3 hn3
            (mul_nonneg (mul_nonneg hnQ3 hQpos.le) hQpos.le)
      _ = Q ^ 6 := by ring
  have hposarg : (0 : ℝ) < 4 * (5 * (4 + |t|) * Real.sqrt (f : ℝ) * (1 + Real.log (f : ℝ))) := by
    have : (0 : ℝ) < Real.sqrt (f : ℝ) := Real.sqrt_pos.mpr hfpos
    positivity
  calc Real.log (4 * (5 * (4 + |t|) * Real.sqrt (f : ℝ) * (1 + Real.log (f : ℝ))))
      ≤ Real.log (Q ^ 6) := Real.log_le_log hposarg hprod
    _ = 6 * Real.log Q := by rw [Real.log_pow]; push_cast; ring
lemma mem_zeros_of_factorization {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    {c : ℂ} {r : ℝ} {Z : Finset ℂ} {m : ℂ → ℕ} {h : ℂ → ℂ}
    (hne_h : ∀ z ∈ ball c r, h z ≠ 0)
    (hEqOn : Set.EqOn (LFunction χ) (fun z => (∏ ρ' ∈ Z, (z - ρ') ^ (m ρ')) * h z) (ball c r))
    {ρ : ℂ} (hρball : ρ ∈ ball c r) (hρ0 : LFunction χ ρ = 0) :
    ρ ∈ Z ∧ 1 ≤ m ρ := by
  have hval : LFunction χ ρ = (∏ ρ' ∈ Z, (ρ - ρ') ^ (m ρ')) * h ρ := hEqOn hρball
  rw [hρ0] at hval
  have hhρ : h ρ ≠ 0 := hne_h ρ hρball
  have hP0 : (∏ ρ' ∈ Z, (ρ - ρ') ^ (m ρ')) = 0 :=
    (mul_eq_zero.mp hval.symm).resolve_right hhρ
  rw [Finset.prod_eq_zero_iff] at hP0
  obtain ⟨ρ', hρ'Z, hpow⟩ := hP0
  rw [pow_eq_zero_iff'] at hpow
  obtain ⟨hsub, hm⟩ := hpow
  have hρeq : ρ = ρ' := by rwa [sub_eq_zero] at hsub
  subst hρeq
  exact ⟨hρ'Z, Nat.one_le_iff_ne_zero.mpr hm⟩
lemma term_re_nonneg {Z : Finset ℂ} (m : ℂ → ℕ) {s : ℂ}
    (hpos : ∀ ρ' ∈ Z, 0 < (s - ρ').re) :
    ∀ ρ' ∈ Z, 0 ≤ (m ρ' : ℝ) * (1 / (s - ρ')).re := by
  intro ρ' hρ'
  refine mul_nonneg (by positivity) ?_
  rw [one_div, Complex.inv_re]
  exact div_nonneg (hpos ρ' hρ').le (Complex.normSq_nonneg _)
lemma zero_free_extraction {Lq β C dd : ℝ}
    (hL : 0 < Lq) (hdd : 0 < dd) (hCdd : C * dd = 1 / 2) (hβ : β < 1)
    (hchain : 4 / (dd / Lq + (1 - β)) ≤ 3 / (dd / Lq) + C * Lq) :
    dd / (7 * Lq) ≤ 1 - β := by
  set B : ℝ := dd / Lq with hBdef
  have hBpos : 0 < B := div_pos hdd hL
  have hBne : B ≠ 0 := ne_of_gt hBpos
  set u : ℝ := 1 - β with hudef
  have hupos : 0 < u := by rw [hudef]; linarith
  have hBupos : 0 < B + u := by linarith
  have hLB : Lq * B = dd := by rw [hBdef]; field_simp
  have hrw : 3 / B + C * Lq = (3 + C * Lq * B) / B := by field_simp
  rw [hrw, div_le_div_iff₀ hBupos hBpos] at hchain
  have hCLB : C * Lq * B = 1 / 2 := by rw [mul_assoc, hLB]; exact hCdd
  rw [hCLB] at hchain
  have hfin : B ≤ 7 * u := by linarith only [hchain]
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 7 * Lq)]
  rw [hBdef, div_le_iff₀ hL] at hfin
  linarith only [hfin]
lemma neg_reLogDeriv_le_drop {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (hψ : ψ.IsPrimitive) (hf : 2 ≤ q) (t : ℝ) {s : ℂ}
    (hsc : ‖s - (2 + (t : ℂ) * I)‖ ≤ 23 / 20) (hσ1 : 1 < s.re) :
    (-logDeriv (LFunction ψ) s).re
      ≤ 120 * Real.log (4 * (5 * (4 + |t|) * Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ)))) := by
  obtain ⟨Z, m, h, hZmem, -, -, -, -, hnum⟩ := LFunction_norm_logDeriv_sub_sum' ψ hψ hf t
  have hψ1 : ψ ≠ 1 := ne_one_of_isPrimitive ψ hψ hf
  have hLs : LFunction ψ s ≠ 0 := LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ1) (le_of_lt hσ1)
  have hre := neg_re_logDeriv_le (hnum s hsc hLs)
  have hpos : ∀ ρ' ∈ Z, 0 < (s - ρ').re := by
    intro ρ' hρ'
    have hρ'0 : LFunction ψ ρ' = 0 := (hZmem ρ' hρ').2
    have hlt : ρ'.re < 1 := by
      by_contra hc
      exact LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ1) (not_lt.mp hc) hρ'0
    rw [Complex.sub_re]; linarith
  have hsum_nn : 0 ≤ ∑ ρ' ∈ Z, (m ρ' : ℝ) * (1 / (s - ρ')).re :=
    Finset.sum_nonneg (term_re_nonneg m hpos)
  linarith [hre, hsum_nn]
lemma neg_reLogDeriv_le_keep {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (hψ : ψ.IsPrimitive) (hf : 2 ≤ q) {ρ : ℂ} (hρ0 : LFunction ψ ρ = 0)
    (hβlt : 1 / 2 < ρ.re) (hβ1 : ρ.re < 1) {σ : ℝ} (hσ1 : 1 < σ) (hσ2 : σ < 2) :
    (-logDeriv (LFunction ψ) ((σ : ℂ) + (ρ.im : ℂ) * I)).re
      ≤ 120 * Real.log (4 * (5 * (4 + |ρ.im|) * Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ))))
        - 1 / (σ - ρ.re) := by
  have hψ1 : ψ ≠ 1 := ne_one_of_isPrimitive ψ hψ hf
  obtain ⟨Z, m, h, hZmem, -, hne_h, hEqOn, -, hnum⟩ :=
    LFunction_norm_logDeriv_sub_sum' ψ hψ hf ρ.im
  set c : ℂ := 2 + (ρ.im : ℂ) * I with hcdef
  set s : ℂ := (σ : ℂ) + (ρ.im : ℂ) * I with hsdef
  have hsc : ‖s - c‖ ≤ 23 / 20 := by
    have hsub : s - c = ((σ - 2 : ℝ) : ℂ) := by rw [hsdef, hcdef]; push_cast; ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith : σ - 2 ≤ 0)]
    linarith
  have hsre : (1 : ℝ) < s.re := by rw [hsdef]; simpa using hσ1
  have hLs : LFunction ψ s ≠ 0 := LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ1) (le_of_lt hsre)
  have hre := neg_re_logDeriv_le (hnum s hsc hLs)
  have hρball : ρ ∈ ball c (3 / 2) := by
    rw [mem_ball, dist_eq_norm]
    have hsub : ρ - c = ((ρ.re - 2 : ℝ) : ℂ) := by
      rw [hcdef]; apply Complex.ext <;>
        simp [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith : ρ.re - 2 ≤ 0)]
    linarith
  obtain ⟨hρZ, hmρ⟩ := mem_zeros_of_factorization hne_h hEqOn hρball hρ0
  have hpos : ∀ ρ' ∈ Z, 0 < (s - ρ').re := by
    intro ρ' hρ'
    have hρ'0 : LFunction ψ ρ' = 0 := (hZmem ρ' hρ').2
    have hlt : ρ'.re < 1 := by
      by_contra hc
      exact LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ1) (not_lt.mp hc) hρ'0
    rw [Complex.sub_re]; linarith [hsre]
  have hsρ : s - ρ = ((σ - ρ.re : ℝ) : ℂ) := by
    rw [hsdef]; apply Complex.ext <;>
      simp [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
  have hσρpos : 0 < σ - ρ.re := by linarith
  have hterm_re : (1 / (s - ρ)).re = 1 / (σ - ρ.re) := by
    rw [hsρ, show (1 : ℂ) / ((σ - ρ.re : ℝ) : ℂ) = (((1 / (σ - ρ.re)) : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
  have hsingle : (m ρ : ℝ) * (1 / (s - ρ)).re ≤ ∑ ρ' ∈ Z, (m ρ' : ℝ) * (1 / (s - ρ')).re :=
    Finset.single_le_sum (term_re_nonneg m hpos) hρZ
  have hlow : 1 / (σ - ρ.re) ≤ ∑ ρ' ∈ Z, (m ρ' : ℝ) * (1 / (s - ρ')).re := by
    have h1 : (1 : ℝ) ≤ (m ρ : ℝ) := by exact_mod_cast hmρ
    have h2 : (0 : ℝ) ≤ 1 / (σ - ρ.re) := by positivity
    have h3 : 1 / (σ - ρ.re) ≤ (m ρ : ℝ) * (1 / (s - ρ)).re := by rw [hterm_re]; nlinarith [h1, h2]
    linarith [h3, hsingle]
  linarith [hre, hlow]
theorem zero_free_region_primitive_at :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      χ ^ 2 ≠ 1 → ∀ {ρ : ℂ}, LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re →
        ρ.re ≤ 1 - 1 / 50456 / Real.log ((q : ℝ) * (|ρ.im| + 2)) := by
  intro q hNe χ hχ hsq ρ hzero _hre
  have hχ1 : χ ≠ 1 := fun h => hsq (by rw [h, one_pow])
  have hcond : χ.conductor = q := hχ
  have hq2 : 2 ≤ q := by
    have hc1 : χ.conductor ≠ 1 := fun h => hχ1 (eq_one_iff_conductor_eq_one.mpr h)
    rw [hcond] at hc1
    have hqne0 : q ≠ 0 := NeZero.ne q
    omega
  have hqR2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  set Lval : ℝ := Real.log ((q : ℝ) * (|ρ.im| + 2)) with hLdef
  have hQ4 : (4 : ℝ) ≤ (q : ℝ) * (|ρ.im| + 2) := by
    linarith only [hqR2, mul_nonneg (show (0 : ℝ) ≤ (q : ℝ) by linarith) (abs_nonneg ρ.im)]
  have hexp4 : Real.exp 1 ≤ 4 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
  have h4 : (1 : ℝ) ≤ Real.log 4 := le_log_of_exp_le hexp4
  have hL1 : (1 : ℝ) ≤ Lval := le_trans h4 (Real.log_le_log (by norm_num) hQ4)
  have hLpos : (0 : ℝ) < Lval := by linarith
  have hLne : Lval ≠ 0 := ne_of_gt hLpos
  have hβ1 : ρ.re < 1 := by
    by_contra h
    exact LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) (not_lt.mp h) hzero
  rcases le_or_gt ρ.re (1 / 2) with hβle | hβgt
  ·
    have hc0 : (1 / 50456 : ℝ) / Lval ≤ 1 / 50456 := by
      rw [div_le_iff₀ hLpos]; linarith only [hL1]
    linarith [hc0, hβle]
  ·
    set dd : ℝ := 1 / 7208 with hdddef
    have hddpos : (0 : ℝ) < dd := by norm_num
    have hddlt1 : dd < 1 := by rw [hdddef]; norm_num
    set σ : ℝ := 1 + dd / Lval with hσdef
    have hddL : dd / Lval ≤ dd := by rw [div_le_iff₀ hLpos]; nlinarith only [hL1, hddpos]
    have hσ1 : 1 < σ := by
      rw [hσdef]
      have hpos : 0 < dd / Lval := div_pos hddpos hLpos
      linarith
    have hσ2 : σ < 2 := by rw [hσdef]; linarith [hddL, hddlt1]
    have h341 := three_four_one_logDeriv χ hσ1 ρ.im
    set s1 : ℂ := (σ : ℂ) + (ρ.im : ℂ) * I with hs1def
    set s2 : ℂ := (σ : ℂ) + 2 * (ρ.im : ℂ) * I with hs2def
    have hσ0C : (1 : ℝ) < (σ : ℂ).re := by rw [Complex.ofReal_re]; exact hσ1
    have hσ1C : (1 : ℝ) < s1.re := by rw [hs1def]; simpa using hσ1
    have hσ2C : (1 : ℝ) < s2.re := by rw [hs2def]; simpa using hσ1
    rw [neg_logDeriv_LSeries_eq (1 : DirichletCharacter ℂ q) hσ0C,
        neg_logDeriv_LSeries_eq χ hσ1C, neg_logDeriv_LSeries_eq (χ ^ 2) hσ2C] at h341
    have hA0 : (-logDeriv (LFunction (1 : DirichletCharacter ℂ q)) (σ : ℂ)).re ≤ 1 / (σ - 1) + 1 :=
      neg_logDeriv_LFunction_trivChar_le q hσ1 hσ2.le
    have hA1 : (-logDeriv (LFunction χ) s1).re
        ≤ 120 * Real.log (4 * (5 * (4 + |ρ.im|) * Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ))))
          - 1 / (σ - ρ.re) := by
      have h := neg_reLogDeriv_le_keep χ hχ hq2 hzero hβgt hβ1 hσ1 hσ2
      rw [← hs1def] at h; exact h
    have hf2q : (χ ^ 2).conductor ≤ q :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) (conductor_dvd_level (χ ^ 2))
    have hf22 : 2 ≤ (χ ^ 2).conductor := by
      have hc1 : (χ ^ 2).conductor ≠ 1 := fun h => hsq (eq_one_iff_conductor_eq_one.mpr h)
      have hc0' : (χ ^ 2).conductor ≠ 0 := (χ ^ 2).conductor_ne_zero
      omega
    have hprim : ((χ ^ 2).primitiveCharacter).IsPrimitive := primitiveCharacter_isPrimitive (χ ^ 2)
    have hχ2'ne1 : (χ ^ 2).primitiveCharacter ≠ 1 := ne_one_of_isPrimitive _ hprim hf22
    have hL1s2 : LFunction (χ ^ 2).primitiveCharacter s2 ≠ 0 :=
      LFunction_ne_zero_of_one_le_re (χ ^ 2).primitiveCharacter (Or.inl hχ2'ne1) hσ2C.le
    have hsc2 : ‖s2 - (2 + ((2 * ρ.im : ℝ) : ℂ) * I)‖ ≤ 23 / 20 := by
      have he : s2 - (2 + ((2 * ρ.im : ℝ) : ℂ) * I) = ((σ - 2 : ℝ) : ℂ) := by
        rw [hs2def]; push_cast; ring
      rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith : σ - 2 ≤ 0)]
      linarith
    have hdrop := neg_reLogDeriv_le_drop (χ ^ 2).primitiveCharacter hprim hf22 (2 * ρ.im) hsc2 hσ2C
    have hbr := norm_logDeriv_LFunction_sub_primitive_le (χ ^ 2) hσ2C.le hL1s2 (Or.inl hsq)
    have hA2 : (-logDeriv (LFunction (χ ^ 2)) s2).re
        ≤ (-logDeriv (LFunction (χ ^ 2).primitiveCharacter) s2).re + Real.log (q : ℝ) := by
      have habs := (Complex.abs_re_le_norm _).trans hbr
      rw [Complex.sub_re] at habs
      rw [Complex.neg_re, Complex.neg_re]
      linarith [abs_le.mp habs |>.1]
    have hA2full : (-logDeriv (LFunction (χ ^ 2)) s2).re
        ≤ 120 * Real.log (4 * (5 * (4 + |2 * ρ.im|) * Real.sqrt ((χ ^ 2).conductor : ℝ)
            * (1 + Real.log ((χ ^ 2).conductor : ℝ)))) + Real.log (q : ℝ) := by
      linarith [hA2, hdrop]
    have hB1 : 120 * Real.log (4 * (5 * (4 + |ρ.im|) * Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ))))
        ≤ 720 * Lval := by
      have := log_four_M0_le (f := q) (q := q) (t := ρ.im) (γ := ρ.im) hq2 le_rfl hq2
        (by linarith [abs_nonneg ρ.im])
      rw [← hLdef] at this; linarith [this]
    have hB2 : 120 * Real.log (4 * (5 * (4 + |2 * ρ.im|) * Real.sqrt ((χ ^ 2).conductor : ℝ)
          * (1 + Real.log ((χ ^ 2).conductor : ℝ)))) ≤ 720 * Lval := by
      have := log_four_M0_le (f := (χ ^ 2).conductor) (q := q) (t := 2 * ρ.im) (γ := ρ.im)
        hf22 hf2q hq2 (by rw [abs_mul, show |(2 : ℝ)| = 2 from by norm_num])
      rw [← hLdef] at this; linarith [this]
    have hlogq : Real.log (q : ℝ) ≤ Lval := by
      rw [hLdef]
      apply Real.log_le_log (by linarith)
      linarith only [hσ1, hddL, hQ4,
          mul_nonneg (show (0 : ℝ) ≤ (q : ℝ) by linarith) (abs_nonneg ρ.im)]
    have hrel1 : (4 : ℝ) / (σ - ρ.re) = 4 * (1 / (σ - ρ.re)) := by ring
    have hrel2 : (3 : ℝ) / (σ - 1) = 3 * (1 / (σ - 1)) := by ring
    have hchain : 4 / (σ - ρ.re) ≤ 3 / (σ - 1) + 3604 * Lval := by
      rw [hrel1, hrel2]
      linarith [h341, hA0, hA1, hA2full, hB1, hB2, hlogq, hL1]
    have hCdd : (3604 : ℝ) * dd = 1 / 2 := by rw [hdddef]; norm_num
    have hchain' : 4 / (dd / Lval + (1 - ρ.re)) ≤ 3 / (dd / Lval) + 3604 * Lval := by
      have e1 : σ - ρ.re = dd / Lval + (1 - ρ.re) := by rw [hσdef]; ring
      have e2 : σ - 1 = dd / Lval := by rw [hσdef]; ring
      rw [e1, e2] at hchain; exact hchain
    have hfinal := zero_free_extraction hLpos hddpos hCdd hβ1 hchain'
    have heq : (1 / 50456 : ℝ) / Lval = dd / (7 * Lval) := by rw [hdddef]; field_simp; ring
    rw [heq]; linarith [hfinal]
theorem zero_free_region_primitive :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      χ ^ 2 ≠ 1 → ∀ {ρ : ℂ}, LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re →
        ρ.re ≤ 1 - c₀ / Real.log ((q : ℝ) * (|ρ.im| + 2)) :=
  ⟨1 / 50456, by norm_num, zero_free_region_primitive_at⟩
theorem zero_free_region :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.primitiveCharacter ^ 2 ≠ 1 → ∀ {ρ : ℂ}, LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re →
        ρ.re ≤ 1 - c₀ / Real.log ((q : ℝ) * (|ρ.im| + 2)) := by
  obtain ⟨c₀, hc₀pos, hc₀⟩ := zero_free_region_primitive
  refine ⟨c₀, hc₀pos, ?_⟩
  intro q hNe χ hsq ρ hzero hre
  have hχ1 : χ ≠ 1 := fun h => hsq (by rw [h, primitiveCharacter_one, one_pow])
  have hρre_pos : 0 < ρ.re := by linarith
  have hzero1 : LFunction χ.primitiveCharacter ρ = 0 :=
    (LFunction_eq_zero_iff_primitive χ hρre_pos (Or.inl hχ1)).mp hzero
  have hf1 : χ.primitiveCharacter.IsPrimitive := primitiveCharacter_isPrimitive χ
  have hbound := hc₀ χ.conductor χ.primitiveCharacter hf1 hsq hzero1 hre
  have hf1q : χ.conductor ≤ q :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) (conductor_dvd_level χ)
  have hf1_2 : 2 ≤ χ.conductor := by
    have hχ1ne1 : χ.primitiveCharacter ≠ 1 := fun h => hsq (by rw [h, one_pow])
    have hfeq : χ.primitiveCharacter.conductor = χ.conductor := hf1
    have hne1 : χ.primitiveCharacter.conductor ≠ 1 :=
      fun h => hχ1ne1 (eq_one_iff_conductor_eq_one.mpr h)
    rw [hfeq] at hne1
    have h0 : χ.conductor ≠ 0 := χ.conductor_ne_zero
    omega
  set Lf : ℝ := Real.log ((χ.conductor : ℝ) * (|ρ.im| + 2)) with hLfdef
  set Lq : ℝ := Real.log ((q : ℝ) * (|ρ.im| + 2)) with hLqdef
  have hf1_2R : (2 : ℝ) ≤ (χ.conductor : ℝ) := by exact_mod_cast hf1_2
  have hcondR : (χ.conductor : ℝ) ≤ (q : ℝ) := by exact_mod_cast hf1q
  have hLf_pos : 0 < Lf := by
    rw [hLfdef]; apply Real.log_pos; nlinarith [abs_nonneg ρ.im, hf1_2R]
  have hLq_pos : 0 < Lq := by
    rw [hLqdef]; apply Real.log_pos; nlinarith [abs_nonneg ρ.im, hf1_2R, hcondR]
  have hLfq : Lf ≤ Lq := by
    rw [hLfdef, hLqdef]
    apply Real.log_le_log (by nlinarith [abs_nonneg ρ.im, hf1_2R])
    exact mul_le_mul_of_nonneg_right hcondR (by positivity)
  have hmono : c₀ / Lq ≤ c₀ / Lf := by
    rw [div_le_div_iff₀ hLq_pos hLf_pos]
    exact mul_le_mul_of_nonneg_left hLfq hc₀pos.le
  linarith [hbound, hmono]
end Salt.SW
end

-- Salt.Tactic.ExpLogNum
section
namespace Salt.Tactic
theorem exp_nat_eq_pow (n : ℕ) : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
  rw [← Real.exp_nat_mul, mul_one]
theorem le_exp_nat_of_le_pow (n : ℕ) {c : ℝ} (h : c ≤ (2.7182818283 : ℝ) ^ n) :
    c ≤ Real.exp (n : ℝ) := by
  rw [exp_nat_eq_pow]
  exact le_trans h (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le n)
theorem lt_exp_nat_of_lt_pow (n : ℕ) {c : ℝ} (h : c < (2.7182818283 : ℝ) ^ n) :
    c < Real.exp (n : ℝ) :=
  lt_of_lt_of_le h (le_exp_nat_of_le_pow n le_rfl)
theorem exp_nat_le_of_pow_le (n : ℕ) {c : ℝ} (h : (2.7182818286 : ℝ) ^ n ≤ c) :
    Real.exp (n : ℝ) ≤ c := by
  rw [exp_nat_eq_pow]
  exact le_trans (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le n) h
theorem exp_nat_lt_of_pow_lt (n : ℕ) {c : ℝ} (h : (2.7182818286 : ℝ) ^ n < c) :
    Real.exp (n : ℝ) < c :=
  lt_of_le_of_lt (exp_nat_le_of_pow_le n le_rfl) h
theorem log_le_nat_of_le_pow (k : ℕ) {d : ℝ} (hd : 0 < d) (h : d ≤ (2.7182818283 : ℝ) ^ k) :
    Real.log d ≤ (k : ℝ) :=
  (Real.log_le_iff_le_exp hd).mpr (le_exp_nat_of_le_pow k h)
theorem nat_le_log_of_pow_le (k : ℕ) {d : ℝ} (hd : 0 < d) (h : (2.7182818286 : ℝ) ^ k ≤ d) :
    (k : ℝ) ≤ Real.log d :=
  (Real.le_log_iff_exp_le hd).mpr (exp_nat_le_of_pow_le k h)
end Salt.Tactic
end

-- Salt.SW.LandauPage
section
namespace Salt.SW
open Complex Metric DirichletCharacter ArithmeticFunction Filter Set
open scoped Topology
private lemma landau_extraction {Lq x₁ x₂ : ℝ} (hL : 2 ≤ Lq)
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (hx₁4 : x₁ ≤ (4 / 5000) / Lq) (hx₂4 : x₂ ≤ (4 / 5000) / Lq)
    (hchain : 1 / x₁ + 1 / x₂ ≤ Lq / (3 / 5000) + 1 + 720 * Lq) : False := by
  have hLpos : (0 : ℝ) < Lq := by linarith
  have h₁ : 1250 * Lq ≤ 1 / x₁ := by
    rw [le_div_iff₀ hx₁]
    have h4 : x₁ * Lq ≤ 4 / 5000 := (le_div_iff₀ hLpos).mp hx₁4
    nlinarith [h4]
  have h₂ : 1250 * Lq ≤ 1 / x₂ := by
    rw [le_div_iff₀ hx₂]
    have h4 : x₂ * Lq ≤ 4 / 5000 := (le_div_iff₀ hLpos).mp hx₂4
    nlinarith [h4]
  have hval : Lq / (3 / 5000) = (5000 / 3) * Lq := by ring
  rw [hval] at hchain
  linarith [hchain, h₁, h₂]
lemma term_vonMangoldt_eq (σ : ℝ) (n : ℕ) :
    LSeries.term (fun u : ℕ ↦ (vonMangoldt u : ℂ)) (σ : ℂ) n
      = ((vonMangoldt n / (n : ℝ) ^ σ : ℝ) : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn, Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg n),
      Complex.ofReal_natCast]
lemma landau_neg_logDeriv_re_lower {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (h1 : 1 < σ) (h2 : σ ≤ 2) :
    -(1 / (σ - 1) + 1) ≤ (-logDeriv (LFunction χ) (σ : ℂ)).re := by
  have hσC : (1 : ℝ) < ((σ : ℂ)).re := by rw [Complex.ofReal_re]; exact h1
  have hbridge : -logDeriv (LFunction χ) (σ : ℂ) = LSeries ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ) :=
    (neg_logDeriv_LSeries_eq χ hσC).symm.trans (neg_logDeriv_LSeries_eq_LSeries_twist χ hσC)
  rw [hbridge]
  have hSχ : Summable (LSeries.term ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ)) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hσC
  have hSΛ : Summable (LSeries.term (fun u : ℕ ↦ (vonMangoldt u : ℂ)) (σ : ℂ)) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hσC
  have hterm : ∀ n : ℕ, -(LSeries.term (fun u : ℕ ↦ (vonMangoldt u : ℂ)) (σ : ℂ) n).re
      ≤ (LSeries.term ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ) n).re := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · set a : ℝ := vonMangoldt n / (n : ℝ) ^ σ with ha
      have ha0 : 0 ≤ a :=
        div_nonneg vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) σ)
      have hΛval : LSeries.term (fun u : ℕ ↦ (vonMangoldt u : ℂ)) (σ : ℂ) n = (a : ℂ) := term_vonMangoldt_eq σ n
      have hΛre : (LSeries.term (fun u : ℕ ↦ (vonMangoldt u : ℂ)) (σ : ℂ) n).re = a := by
        rw [hΛval, Complex.ofReal_re]
      have hnorm : ‖LSeries.term ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ) n‖ ≤ a := by
        have hfac : ‖LSeries.term ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ) n‖
            = ‖χ (n : ZMod q)‖ * ‖LSeries.term (fun u : ℕ ↦ (vonMangoldt u : ℂ)) (σ : ℂ) n‖ := by
          rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, Pi.mul_apply,
            mul_div_assoc, norm_mul]
        rw [hfac, hΛval, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha0]
        have := DirichletCharacter.norm_le_one χ (n : ZMod q)
        nlinarith [ha0]
      have hre := Complex.abs_re_le_norm (LSeries.term ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ) n)
      rw [hΛre]
      have := abs_le.mp (le_trans hre hnorm)
      linarith [this.1]
  have hre₁ : (LSeries ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ)).re
      = ∑' n, (LSeries.term ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ) n).re := Complex.re_tsum hSχ
  have hre₀ : (LSeries (fun u : ℕ ↦ (vonMangoldt u : ℂ)) (σ : ℂ)).re
      = ∑' n, (LSeries.term (fun u : ℕ ↦ (vonMangoldt u : ℂ)) (σ : ℂ) n).re := Complex.re_tsum hSΛ
  have hs₁ := (Complex.hasSum_re hSχ.hasSum).summable
  have hs₀ := (Complex.hasSum_re hSΛ.hasSum).summable
  have hcmp : -(LSeries (fun u : ℕ ↦ (vonMangoldt u : ℂ)) (σ : ℂ)).re ≤ (LSeries ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ)).re := by
    rw [hre₀, hre₁, ← tsum_neg]
    exact hs₀.neg.tsum_le_tsum hterm hs₁
  have hζ : (LSeries (fun u : ℕ ↦ (vonMangoldt u : ℂ)) (σ : ℂ)).re ≤ 1 / (σ - 1) + 1 := by
    rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hσC]
    exact neg_logDeriv_zeta_le h1 h2
  linarith [hcmp, hζ]
lemma analyticOrderAt_eq_of_factorization {f h : ℂ → ℂ} {c : ℂ} {r : ℝ}
    {Z : Finset ℂ} {m : ℂ → ℕ}
    (hana_h : AnalyticOnNhd ℂ h (ball c r))
    (hne_h : ∀ z ∈ ball c r, h z ≠ 0)
    (hEqOn : Set.EqOn f (fun z => (∏ ρ' ∈ Z, (z - ρ') ^ (m ρ')) * h z) (ball c r))
    {ρ : ℂ} (hρZ : ρ ∈ Z) (hρball : ρ ∈ ball c r) :
    analyticOrderAt f ρ = (m ρ : ℕ∞) := by
  classical
  set g : ℂ → ℂ := fun z => (∏ ρ' ∈ Z.erase ρ, (z - ρ') ^ (m ρ')) * h z with hg
  have hprod_ana : AnalyticOnNhd ℂ (fun z => ∏ ρ' ∈ Z.erase ρ, (z - ρ') ^ (m ρ')) (ball c r) :=
    Finset.analyticOnNhd_fun_prod (Z.erase ρ) (fun ρ' _ => by
      apply AnalyticOnNhd.pow; exact (analyticOnNhd_id.sub analyticOnNhd_const))
  have hg_ana : AnalyticAt ℂ g ρ := (hprod_ana ρ hρball).mul (hana_h ρ hρball)
  have hg_ne : g ρ ≠ 0 := by
    have hgρ : g ρ = (∏ ρ' ∈ Z.erase ρ, (ρ - ρ') ^ (m ρ')) * h ρ := rfl
    rw [hgρ]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun ρ' hρ' => ?_) (hne_h ρ hρball)
    exact pow_ne_zero _ (sub_ne_zero.mpr (Finset.ne_of_mem_erase hρ').symm)
  have hev : f =ᶠ[𝓝 ρ] fun z => (z - ρ) ^ (m ρ) • g z := by
    filter_upwards [isOpen_ball.mem_nhds hρball] with z hz
    have hval : f z = (∏ ρ' ∈ Z, (z - ρ') ^ (m ρ')) * h z := hEqOn hz
    have hgz : g z = (∏ ρ' ∈ Z.erase ρ, (z - ρ') ^ (m ρ')) * h z := rfl
    rw [hval, smul_eq_mul, hgz, ← Finset.mul_prod_erase Z _ hρZ]
    ring
  have hrhs_ana : AnalyticAt ℂ (fun z => (z - ρ) ^ (m ρ) • g z) ρ := by
    simp only [smul_eq_mul]
    exact ((analyticAt_id.sub analyticAt_const).pow _).mul hg_ana
  have hf_ana : AnalyticAt ℂ f ρ := hrhs_ana.congr hev.symm
  exact hf_ana.analyticOrderAt_eq_natCast.mpr ⟨g, hg_ana, hg_ne, hev⟩
theorem landau_one_exceptional_at {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hχ1 : χ ≠ 1)
    {β₁ β₂ : ℝ} (hz₁ : LFunction χ β₁ = 0) (hz₂ : LFunction χ β₂ = 0)
    (hw₁ : 1 - (1 / 5000) / Real.log (4 * (q : ℝ)) ≤ β₁)
    (hw₂ : 1 - (1 / 5000) / Real.log (4 * (q : ℝ)) ≤ β₂) :
    β₁ = β₂ ∧ analyticOrderAt (LFunction χ) (β₁ : ℂ) = 1 := by
  have hq2 : 2 ≤ q := by
    have hcond : χ.conductor = q := hχ
    have hc1 : χ.conductor ≠ 1 := fun h => hχ1 (eq_one_iff_conductor_eq_one.mpr h)
    rw [hcond] at hc1
    have hqne0 : q ≠ 0 := NeZero.ne q
    omega
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  set Lq : ℝ := Real.log (4 * (q : ℝ)) with hLdef
  have hL2 : (2 : ℝ) ≤ Lq := by
    have hexp2 : Real.exp 2 ≤ 8 := by
      exact_mod_cast Salt.Tactic.exp_nat_le_of_pow_le 2 (c := 8) (by norm_num)
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log (4 * (q : ℝ)) :=
          Real.log_le_log (Real.exp_pos 2) (by linarith [hexp2, hqR])
  have hLpos : (0 : ℝ) < Lq := by linarith
  have hwin : (1 / 5000 : ℝ) / Lq ≤ 1 / 10000 := by
    rw [div_le_iff₀ hLpos]; linarith
  have hβ₁1 : β₁ < 1 := by
    by_contra hc
    exact LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1)
      (by rw [Complex.ofReal_re]; linarith) hz₁
  have hβ₂1 : β₂ < 1 := by
    by_contra hc
    exact LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1)
      (by rw [Complex.ofReal_re]; linarith) hz₂
  have hβ₁gt : (1 / 2 : ℝ) < β₁ := by linarith [hw₁, hwin]
  have hβ₂gt : (1 / 2 : ℝ) < β₂ := by linarith [hw₂, hwin]
  obtain ⟨Z, m, h, hZmem, hana_h, hne_h, hEqOn, -, hnum⟩ :=
    LFunction_norm_logDeriv_sub_sum' χ hχ hq2 0
  simp only [Complex.ofReal_zero, zero_mul, add_zero, abs_zero]
    at hZmem hana_h hne_h hEqOn hnum
  set σ : ℝ := 1 + (3 / 5000) / Lq with hσdef
  have hσgap : (0 : ℝ) < (3 / 5000) / Lq := by positivity
  have hσ1 : 1 < σ := by rw [hσdef]; linarith
  have hσlt : σ < 2 := by
    have h3 : (3 / 5000 : ℝ) / Lq ≤ 3 / 10000 := by rw [div_le_iff₀ hLpos]; linarith
    rw [hσdef]; linarith
  have hσre : ((σ : ℂ)).re = σ := Complex.ofReal_re σ
  have hLs : LFunction χ (σ : ℂ) ≠ 0 :=
    LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) (by rw [hσre]; linarith)
  have hsc : ‖(σ : ℂ) - 2‖ ≤ 23 / 20 := by
    have he : ((σ : ℂ) - 2) = ((σ - 2 : ℝ) : ℂ) := by push_cast; ring
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  have hre := neg_re_logDeriv_le (hnum (σ : ℂ) hsc hLs)
  have hlow := landau_neg_logDeriv_re_lower χ hσ1 hσlt.le
  have hM : 120 * Real.log (4 * (5 * 4 * Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ))))
      ≤ 720 * Lq := by
    have h6 := log_four_M0_le (f := q) (q := q) (t := 0) (γ := 0) hq2 le_rfl hq2 (by simp)
    simp only [abs_zero, add_zero, zero_add] at h6
    have hmono : Real.log ((q : ℝ) * 2) ≤ Lq := by
      rw [hLdef]
      exact Real.log_le_log (by linarith) (by linarith)
    linarith [h6, hmono]
  have hSum : (∑ ρ ∈ Z, (m ρ : ℝ) * (1 / ((σ : ℂ) - ρ)).re)
      ≤ 1 / (σ - 1) + 1 + 720 * Lq := by
    have hstep : (∑ ρ ∈ Z, (m ρ : ℝ) * (1 / ((σ : ℂ) - ρ)).re)
        ≤ 120 * Real.log (4 * (5 * 4 * Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ))))
          + (1 / (σ - 1) + 1) := by linarith [hre, hlow]
    calc (∑ ρ ∈ Z, (m ρ : ℝ) * (1 / ((σ : ℂ) - ρ)).re)
        ≤ 120 * Real.log (4 * (5 * 4 * Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ))))
          + (1 / (σ - 1) + 1) := hstep
      _ ≤ 720 * Lq + (1 / (σ - 1) + 1) := add_le_add hM le_rfl
      _ = 1 / (σ - 1) + 1 + 720 * Lq := by ring
  have hpos : ∀ ρ' ∈ Z, 0 < ((σ : ℂ) - ρ').re := by
    intro ρ' hρ'
    have hρ'0 : LFunction χ ρ' = 0 := (hZmem ρ' hρ').2
    have hlt : ρ'.re < 1 := by
      by_contra hc
      exact LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) (not_lt.mp hc) hρ'0
    rw [Complex.sub_re, hσre]; linarith
  have hball : ∀ {β : ℝ}, 1 / 2 < β → β < 1 → (β : ℂ) ∈ ball (2 : ℂ) (3 / 2) := by
    intro β hβgt hβlt
    rw [mem_ball, dist_eq_norm]
    have he : ((β : ℂ) - 2) = ((β - 2 : ℝ) : ℂ) := by push_cast; ring
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  obtain ⟨hβ₁Z, hm₁⟩ := mem_zeros_of_factorization hne_h hEqOn (hball hβ₁gt hβ₁1) hz₁
  obtain ⟨hβ₂Z, hm₂⟩ := mem_zeros_of_factorization hne_h hEqOn (hball hβ₂gt hβ₂1) hz₂
  have hterm_re : ∀ β : ℝ, (1 / ((σ : ℂ) - (β : ℂ))).re = 1 / (σ - β) := by
    intro β
    have he : ((σ : ℂ) - (β : ℂ)) = ((σ - β : ℝ) : ℂ) := by push_cast; ring
    rw [he, show (1 : ℂ) / ((σ - β : ℝ) : ℂ) = (((1 / (σ - β)) : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
  have hx₁pos : (0 : ℝ) < σ - β₁ := by linarith
  have hx₂pos : (0 : ℝ) < σ - β₂ := by linarith
  have hgapsum : (3 / 5000 : ℝ) / Lq + (1 / 5000) / Lq = (4 / 5000) / Lq := by
    rw [← add_div]; norm_num
  have hx₁4 : σ - β₁ ≤ (4 / 5000) / Lq := by rw [hσdef]; linarith [hw₁, hgapsum]
  have hx₂4 : σ - β₂ ≤ (4 / 5000) / Lq := by rw [hσdef]; linarith [hw₂, hgapsum]
  have hσ1val : 1 / (σ - 1) = Lq / (3 / 5000) := by
    rw [show σ - 1 = (3 / 5000) / Lq by rw [hσdef]; ring, one_div_div]
  have hβeq : β₁ = β₂ := by
    by_contra hne
    have hneC : (β₁ : ℂ) ≠ (β₂ : ℂ) := fun hc => hne (by exact_mod_cast hc)
    have hsub : ({(β₁ : ℂ), (β₂ : ℂ)} : Finset ℂ) ⊆ Z := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hβ₁Z
      · rw [Finset.mem_singleton.mp hx]; exact hβ₂Z
    have hpairsum : ∑ ρ' ∈ ({(β₁ : ℂ), (β₂ : ℂ)} : Finset ℂ),
          (m ρ' : ℝ) * (1 / ((σ : ℂ) - ρ')).re
        = (m (β₁ : ℂ) : ℝ) * (1 / ((σ : ℂ) - (β₁ : ℂ))).re
          + (m (β₂ : ℂ) : ℝ) * (1 / ((σ : ℂ) - (β₂ : ℂ))).re :=
      Finset.sum_pair hneC
    have hmono := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun ρ' hρ' _ => term_re_nonneg m hpos ρ' hρ')
    have h₁ : 1 / (σ - β₁) ≤ (m (β₁ : ℂ) : ℝ) * (1 / ((σ : ℂ) - (β₁ : ℂ))).re := by
      rw [hterm_re]
      have hm : (1 : ℝ) ≤ (m (β₁ : ℂ) : ℝ) := by exact_mod_cast hm₁
      nlinarith [one_div_pos.mpr hx₁pos]
    have h₂ : 1 / (σ - β₂) ≤ (m (β₂ : ℂ) : ℝ) * (1 / ((σ : ℂ) - (β₂ : ℂ))).re := by
      rw [hterm_re]
      have hm : (1 : ℝ) ≤ (m (β₂ : ℂ) : ℝ) := by exact_mod_cast hm₂
      nlinarith [one_div_pos.mpr hx₂pos]
    exact landau_extraction hL2 hx₁pos hx₂pos hx₁4 hx₂4
      (by rw [← hσ1val]; linarith [hpairsum, hmono, hSum, h₁, h₂])
  have hm1 : m (β₁ : ℂ) = 1 := by
    by_contra hnem
    have hm2 : 2 ≤ m (β₁ : ℂ) := by omega
    have hone : 1 / (σ - β₁) + 1 / (σ - β₁)
        ≤ (m (β₁ : ℂ) : ℝ) * (1 / ((σ : ℂ) - (β₁ : ℂ))).re := by
      rw [hterm_re]
      have hm : (2 : ℝ) ≤ (m (β₁ : ℂ) : ℝ) := by exact_mod_cast hm2
      nlinarith [one_div_pos.mpr hx₁pos]
    have hsingle := Finset.single_le_sum (term_re_nonneg m hpos) hβ₁Z
    exact landau_extraction hL2 hx₁pos hx₁pos hx₁4 hx₁4
      (by rw [← hσ1val]; linarith [hone, hsingle, hSum])
  have horder : analyticOrderAt (LFunction χ) (β₁ : ℂ) = (m (β₁ : ℂ) : ℕ∞) :=
    analyticOrderAt_eq_of_factorization hana_h hne_h hEqOn hβ₁Z (hball hβ₁gt hβ₁1)
  refine ⟨hβeq, ?_⟩
  rw [horder, hm1, Nat.cast_one]
theorem landau_one_exceptional :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 →
      ∀ {β₁ β₂ : ℝ}, LFunction χ β₁ = 0 → LFunction χ β₂ = 0 →
        1 - c₁ / Real.log (4 * q) ≤ β₁ → 1 - c₁ / Real.log (4 * q) ≤ β₂ → β₁ = β₂ := by
  refine ⟨1 / 5000, by norm_num, ?_⟩
  intro q hNe χ hχ _hsq hχ1 β₁ β₂ hz₁ hz₂ hw₁ hw₂
  exact (landau_one_exceptional_at hχ hχ1 hz₁ hz₂ hw₁ hw₂).1
theorem landau_one_exceptional_simple :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 →
      ∀ {β : ℝ}, LFunction χ β = 0 → 1 - c₁ / Real.log (4 * q) ≤ β →
        analyticOrderAt (LFunction χ) (β : ℂ) = 1 := by
  refine ⟨1 / 5000, by norm_num, ?_⟩
  intro q hNe χ hχ _hsq hχ1 β hz hw
  exact (landau_one_exceptional_at hχ hχ1 hz hz hw hw).2
end Salt.SW
end

-- Salt.SW.ZetaPartialFractions
section
namespace Salt.SW
open Complex Metric MeromorphicOn Function DirichletCharacter Set Filter
open scoped Topology
noncomputable def Zc : ℂ → ℂ := Function.update (fun s => (s - 1) * riemannZeta s) 1 1
lemma Zc_one : Zc 1 = 1 := Function.update_self 1 1 _
lemma Zc_eq_of_ne {s : ℂ} (hs : s ≠ 1) : Zc s = (s - 1) * riemannZeta s :=
  Function.update_of_ne hs _ _
lemma Zc_differentiableAt_of_ne {s : ℂ} (hs : s ≠ 1) : DifferentiableAt ℂ Zc s := by
  have hprod : DifferentiableAt ℂ (fun z => (z - 1) * riemannZeta z) s :=
    (differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hs)
  have hloc : Zc =ᶠ[𝓝 s] (fun z => (z - 1) * riemannZeta z) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hs] with z hz
    exact Zc_eq_of_ne (by simpa using hz)
  exact hprod.congr_of_eventuallyEq hloc
lemma Zc_continuousAt_one : ContinuousAt Zc 1 := by
  rw [← continuousWithinAt_compl_self]
  have hEq : (fun s => (s - 1) * riemannZeta s) =ᶠ[𝓝[≠] 1] Zc := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (Zc_eq_of_ne hz).symm
  have : Tendsto Zc (𝓝[≠] 1) (𝓝 1) := riemannZeta_residue_one.congr' hEq
  simpa [ContinuousWithinAt, Zc_one] using this
lemma Zc_analyticAt_one : AnalyticAt ℂ Zc 1 := by
  apply analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ Zc_continuousAt_one
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact Zc_differentiableAt_of_ne hz
lemma Zc_differentiable : Differentiable ℂ Zc := by
  intro s
  rcases eq_or_ne s 1 with rfl | hs
  · exact Zc_analyticAt_one.differentiableAt
  · exact Zc_differentiableAt_of_ne hs
lemma logDeriv_zeta_eq {s : ℂ} (hs : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    logDeriv riemannZeta s = logDeriv Zc s - 1 / (s - 1) := by
  have hs1 : (s : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hs
  have hloc : Zc =ᶠ[𝓝 s] (fun z => (z - 1) * riemannZeta z) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hs] with z hz'
    exact Zc_eq_of_ne (by simpa using hz')
  have hlogZc : logDeriv Zc s = logDeriv (fun z => (z - 1) * riemannZeta z) s := by
    simp only [logDeriv_apply, hloc.deriv_eq, hloc.eq_of_nhds]
  have hd1 : DifferentiableAt ℂ (fun z : ℂ => z - 1) s := differentiableAt_id.sub_const 1
  have hd2 : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs
  have hmul : logDeriv (fun z => (z - 1) * riemannZeta z) s
      = logDeriv (fun z : ℂ => z - 1) s + logDeriv riemannZeta s :=
    logDeriv_mul s hs1 hz hd1 hd2
  have hlin : logDeriv (fun z : ℂ => z - 1) s = 1 / (s - 1) := by
    rw [logDeriv_apply, deriv_sub_const]; simp
  rw [hlogZc, hmul, hlin]; ring
lemma neg_logDeriv_zeta_split {s : ℂ} (hs : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    (-logDeriv riemannZeta s).re = (1 / (s - 1)).re + (-logDeriv Zc s).re := by
  rw [logDeriv_zeta_eq hs hz,
    show -(logDeriv Zc s - 1 / (s - 1)) = 1 / (s - 1) - logDeriv Zc s by ring,
    Complex.sub_re, Complex.neg_re]; ring
lemma zeta_norm_ge {s : ℂ} (hs : 2 ≤ s.re) : (1 : ℝ) / 4 ≤ ‖riemannZeta s‖ := by
  have h := LFunction_center_lower (q := 1) (1 : DirichletCharacter ℂ 1) hs
  simpa only [LFunction_modOne_eq] using h
lemma Zc_center_lower (t₀ : ℝ) : (1 : ℝ) / 4 ≤ ‖Zc (2 + (t₀ : ℂ) * I)‖ := by
  set c : ℂ := 2 + (t₀ : ℂ) * I with hc
  have hcre : c.re = 2 := by rw [hc]; simp
  have hcne : c ≠ 1 := fun h => by rw [h, Complex.one_re] at hcre; norm_num at hcre
  have hZcc : Zc c = (c - 1) * riemannZeta c := Zc_eq_of_ne hcne
  have hz : (1 : ℝ) / 4 ≤ ‖riemannZeta c‖ := zeta_norm_ge (le_of_eq hcre.symm)
  have hc1 : (1 : ℝ) ≤ ‖c - 1‖ := by
    have h := Complex.abs_re_le_norm (c - 1)
    have hre : (c - 1).re = 1 := by rw [Complex.sub_re, hcre, Complex.one_re]; norm_num
    rw [hre] at h; simpa using h
  rw [hZcc, norm_mul]
  calc (1 : ℝ) / 4 = 1 * (1 / 4) := by ring
    _ ≤ ‖c - 1‖ * ‖riemannZeta c‖ := mul_le_mul hc1 hz (by norm_num) (by linarith [hc1])
theorem entire_zero_count_le {F : ℂ → ℂ} (hF : Differentiable ℂ F) {c : ℂ}
    (hFc : (1 : ℝ) / 4 ≤ ‖F c‖) {r R M : ℝ} (hr : 0 < r) (hrR : r < R) (hM : 1 ≤ M)
    (hbnd : ∀ z ∈ sphere c R, ‖F z‖ ≤ M) :
    ((∑ᶠ u, divisor F (closedBall c r) u : ℤ) : ℝ) ≤ Real.log (4 * M) / Real.log (R / r) := by
  have hRpos : 0 < R := hr.trans hrR
  have habsr : |r| = r := abs_of_pos hr
  have habsR : |R| = R := abs_of_pos hRpos
  have hcnorm : (0 : ℝ) < ‖F c‖ := by linarith
  have hcne : F c ≠ 0 := by intro h; rw [h, norm_zero] at hcnorm; exact lt_irrefl 0 hcnorm
  have hana : AnalyticOnNhd ℂ F (closedBall c |R|) :=
    (hF.differentiableOn.analyticOnNhd isOpen_univ).mono (Set.subset_univ _)
  have hjensen := hana.sum_divisor_le (by rw [habsr]; exact hr) (by rw [habsr, habsR]; exact hrR)
    hM hcne (by rw [habsR]; exact hbnd)
  rw [habsr] at hjensen
  refine le_trans hjensen ?_
  have hRr : 1 < R / r := (one_lt_div hr).mpr hrR
  have hlogpos : 0 < Real.log (R / r) := Real.log_pos hRr
  have hMpos : (0 : ℝ) < M := by linarith
  have hle1 : M / ‖F c‖ ≤ 4 * M := by rw [div_le_iff₀ hcnorm]; nlinarith only [hFc, hM]
  have hlog : Real.log (M / ‖F c‖) ≤ Real.log (4 * M) :=
    Real.log_le_log (div_pos hMpos hcnorm) hle1
  rw [div_le_div_iff_of_pos_right hlogpos]
  exact hlog
theorem entire_norm_logDeriv_sub_sum' {F : ℂ → ℂ} (hF : Differentiable ℂ F) {c : ℂ} {M₀ : ℝ}
    (hM₀ : 1 ≤ M₀) (hFc : (1 : ℝ) / 4 ≤ ‖F c‖)
    (hsphere74 : ∀ z ∈ sphere c (7 / 4), ‖F z‖ ≤ M₀)
    (hsphere32 : ∀ z ∈ sphere c (3 / 2), ‖F z‖ ≤ M₀) :
    ∃ (Z : Finset ℂ) (m : ℂ → ℕ) (h : ℂ → ℂ),
      (∀ ρ ∈ Z, ρ ∈ ball c (3 / 2) ∧ F ρ = 0) ∧
      AnalyticOnNhd ℂ h (ball c (3 / 2)) ∧
      (∀ z ∈ ball c (3 / 2), h z ≠ 0) ∧
      Set.EqOn F (fun z => (∏ ρ ∈ Z, (z - ρ) ^ (m ρ)) * h z) (ball c (3 / 2)) ∧
      (∀ s ∈ ball c (3 / 2), F s ≠ 0 →
        logDeriv F s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ) = logDeriv h s) ∧
      (∀ s, ‖s - c‖ ≤ 23 / 20 → F s ≠ 0 →
        ‖logDeriv F s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖ ≤ 120 * Real.log (4 * M₀)) := by
  classical
  have hFc0 : F c ≠ 0 := by intro h0; rw [h0, norm_zero] at hFc; linarith
  set U : Set ℂ := ball c (8 / 5) with hU
  have hUo : IsOpen U := isOpen_ball
  have hpre : IsPreconnected U := (convex_ball c (8 / 5)).isPreconnected
  have hcU : c ∈ U := mem_ball_self (by norm_num)
  have hana_univ : AnalyticOnNhd ℂ F univ := hF.differentiableOn.analyticOnNhd isOpen_univ
  have hana : AnalyticOnNhd ℂ F U := hana_univ.mono (subset_univ _)
  have h₂f : ∀ u : U, meromorphicOrderAt F (u : ℂ) ≠ ⊤ := by
    intro u htop
    rw [meromorphicOrderAt_eq_top_iff] at htop
    have hfreq : ∃ᶠ z in 𝓝[≠] (u : ℂ), F z = 0 := htop.frequently
    have hz : Set.EqOn F 0 U :=
      hana.eqOn_zero_of_preconnected_of_frequently_eq_zero hpre u.2 hfreq
    exact hFc0 (hz hcU)
  have h₃f : (divisor F U).support.Finite :=
    divisor_ball_support_finite (hana_univ.mono (subset_univ _)).meromorphicOn
  obtain ⟨g₈, hg₈_ana, hg₈_ne, hg₈_eq⟩ := hana.meromorphicOn.extract_zeros_poles h₂f h₃f
  set Z₈ : Finset ℂ := h₃f.toFinset with hZ₈
  set m₈ : ℂ → ℕ := fun ρ => ((divisor F U) ρ).toNat with hm₈
  have hdivnn : ∀ u, 0 ≤ (divisor F U) u := hana.divisor_nonneg
  set P₈ : ℂ → ℂ := fun z => ∏ ρ ∈ Z₈, (z - ρ) ^ (m₈ ρ) with hP₈
  have hsub : mulSupport (fun u : ℂ => ((· - u) ^ (divisor F U u) : ℂ → ℂ)) ⊆ ↑Z₈ := by
    intro u hu
    simp only [hZ₈, Finite.coe_toFinset, Function.mem_support]
    intro hd0; apply hu; simp [hd0]
  have hfun : (∏ᶠ u, ((· - u) ^ (divisor F U u) : ℂ → ℂ)) = P₈ := by
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub]
    funext z; rw [hP₈]
    simp only [Finset.prod_apply, Pi.pow_apply]
    apply Finset.prod_congr rfl; intro u _
    rw [← Int.toNat_of_nonneg (hdivnn u), zpow_natCast]
  have hg_eq2 : F =ᶠ[codiscreteWithin U] (fun z => P₈ z * g₈ z) := by
    filter_upwards [hg₈_eq] with z hz
    rw [hz, hfun]; simp [Pi.smul_apply', smul_eq_mul]
  have hP₈_ana : AnalyticOnNhd ℂ P₈ U := by
    rw [hP₈]
    exact Finset.analyticOnNhd_fun_prod Z₈ (fun ρ _ => by
      apply AnalyticOnNhd.pow; exact (analyticOnNhd_id.sub analyticOnNhd_const))
  have hP₈g_ana : AnalyticOnNhd ℂ (fun z => P₈ z * g₈ z) U := hP₈_ana.mul hg₈_ana
  have hev : ∀ᶠ z in 𝓝[≠] c, F z = P₈ z * g₈ z := by
    have h1 : ({z | F z = P₈ z * g₈ z} ∪ Uᶜ) ∈ 𝓝[≠] c :=
      mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp hg_eq2 c hcU
    have h2 : U ∈ 𝓝[≠] c := mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hcU)
    filter_upwards [h1, h2] with z hz hzU
    rcases hz with hz | hz
    · exact hz
    · exact absurd hzU hz
  have hEqOn₈ : Set.EqOn F (fun z => P₈ z * g₈ z) U :=
    hana.eqOn_of_preconnected_of_frequently_eq hP₈g_ana hpre hcU hev.frequently
  have hg₈_ne' : ∀ z ∈ U, g₈ z ≠ 0 := fun z hz => hg₈_ne ⟨z, hz⟩
  have hmemZ₈ : ∀ ρ ∈ Z₈, ρ ∈ U ∧ F ρ = 0 := by
    intro ρ hρ
    have hρsupp : (divisor F U) ρ ≠ 0 := by
      rw [hZ₈, Finite.mem_toFinset, Function.mem_support] at hρ; exact hρ
    have hρU : ρ ∈ U := by
      by_contra hnU
      exact hρsupp (Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hnU)
    refine ⟨hρU, ?_⟩
    by_contra hne0
    apply hρsupp
    rw [hana.divisor_apply hρU, (hana ρ hρU).analyticOrderAt_eq_zero.mpr hne0]; simp
  set Z' : Finset ℂ := Z₈.filter (fun ρ => ρ ∈ ball c (3 / 2)) with hZ'
  set Zout : Finset ℂ := Z₈.filter (fun ρ => ρ ∉ ball c (3 / 2)) with hZout
  set Pout : ℂ → ℂ := fun z => ∏ ρ ∈ Zout, (z - ρ) ^ (m₈ ρ) with hPout
  set h' : ℂ → ℂ := fun z => g₈ z * Pout z with hh'
  have hZ'mem : ∀ ρ ∈ Z', ρ ∈ ball c (3 / 2) := fun ρ hρ => (Finset.mem_filter.mp hρ).2
  have hZ'sub : ∀ ρ ∈ Z', ρ ∈ Z₈ := fun ρ hρ => (Finset.mem_filter.mp hρ).1
  have hZoutmem : ∀ ρ ∈ Zout, ρ ∉ ball c (3 / 2) := fun ρ hρ => (Finset.mem_filter.mp hρ).2
  have hball32_U : ball c (3 / 2) ⊆ U := by rw [hU]; exact ball_subset_ball (by norm_num)
  have hcb32_U : closedBall c (3 / 2) ⊆ U := by rw [hU]; exact closedBall_subset_ball (by norm_num)
  have inv_memb : ∀ ρ ∈ Z', ρ ∈ ball c (3 / 2) ∧ F ρ = 0 :=
    fun ρ hρ => ⟨hZ'mem ρ hρ, (hmemZ₈ ρ (hZ'sub ρ hρ)).2⟩
  have hPout_ana : AnalyticOnNhd ℂ Pout U := by
    rw [hPout]
    exact Finset.analyticOnNhd_fun_prod Zout (fun ρ _ => by
      apply AnalyticOnNhd.pow; exact (analyticOnNhd_id.sub analyticOnNhd_const))
  have hh'_ana_U : AnalyticOnNhd ℂ h' U := by rw [hh']; exact hg₈_ana.mul hPout_ana
  have inv_ana : AnalyticOnNhd ℂ h' (ball c (3 / 2)) := hh'_ana_U.mono hball32_U
  have hPout_ne : ∀ z ∈ ball c (3 / 2), Pout z ≠ 0 := by
    intro z hz
    rw [hPout]; apply Finset.prod_ne_zero_iff.mpr
    intro ρ hρ; apply pow_ne_zero; rw [sub_ne_zero]
    intro heq; exact (hZoutmem ρ hρ) (heq ▸ hz)
  have inv_ne : ∀ z ∈ ball c (3 / 2), h' z ≠ 0 := by
    intro z hz; rw [hh']; exact mul_ne_zero (hg₈_ne' z (hball32_U hz)) (hPout_ne z hz)
  have hP'_ana : AnalyticOnNhd ℂ (fun z => ∏ ρ ∈ Z', (z - ρ) ^ (m₈ ρ)) U :=
    Finset.analyticOnNhd_fun_prod Z' (fun ρ _ => by
      apply AnalyticOnNhd.pow; exact (analyticOnNhd_id.sub analyticOnNhd_const))
  have hsplit_prod : ∀ z : ℂ, P₈ z = (∏ ρ ∈ Z', (z - ρ) ^ (m₈ ρ)) * Pout z := by
    intro z
    rw [hP₈, hPout, hZ', hZout]
    exact (Finset.prod_filter_mul_prod_filter_not Z₈ (fun ρ => ρ ∈ ball c (3 / 2))
      (fun ρ => (z - ρ) ^ (m₈ ρ))).symm
  have inv_eqon : Set.EqOn F (fun z => (∏ ρ ∈ Z', (z - ρ) ^ (m₈ ρ)) * h' z) (ball c (3 / 2)) := by
    intro z hz
    have hEz : F z = P₈ z * g₈ z := hEqOn₈ (hball32_U hz)
    rw [hEz, hsplit_prod z]
    change (∏ ρ ∈ Z', (z - ρ) ^ (m₈ ρ)) * Pout z * g₈ z
      = (∏ ρ ∈ Z', (z - ρ) ^ (m₈ ρ)) * (g₈ z * Pout z)
    ring
  have inv_ident : ∀ s ∈ ball c (3 / 2), F s ≠ 0 →
      logDeriv F s - ∑ ρ ∈ Z', (m₈ ρ : ℂ) / (s - ρ) = logDeriv h' s := by
    intro s hsU hsne
    have hsρ : ∀ ρ ∈ Z', s ≠ ρ := by
      intro ρ hρ hsρ; exact hsne (hsρ ▸ (hmemZ₈ ρ (hZ'sub ρ hρ)).2)
    have hP's : (∏ ρ ∈ Z', (s - ρ) ^ (m₈ ρ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (sub_ne_zero.mpr (hsρ ρ hρ))
    have hh's : h' s ≠ 0 := inv_ne s hsU
    have hlocal : F =ᶠ[𝓝 s] (fun z => (∏ ρ ∈ Z', (z - ρ) ^ (m₈ ρ)) * h' z) := by
      filter_upwards [(isOpen_ball (x := c) (ε := 3 / 2)).mem_nhds hsU] with z hz
      exact inv_eqon hz
    have hlogL : logDeriv F s
        = logDeriv (fun z => (∏ ρ ∈ Z', (z - ρ) ^ (m₈ ρ)) * h' z) s := by
      rw [logDeriv_apply, logDeriv_apply, hlocal.deriv_eq, hlocal.eq_of_nhds]
    have hlogmul : logDeriv (fun z => (∏ ρ ∈ Z', (z - ρ) ^ (m₈ ρ)) * h' z) s
        = logDeriv (fun z => ∏ ρ ∈ Z', (z - ρ) ^ (m₈ ρ)) s + logDeriv h' s :=
      logDeriv_mul s hP's hh's ((hP'_ana s (hball32_U hsU)).differentiableAt)
        ((hh'_ana_U s (hball32_U hsU)).differentiableAt)
    have hlogP' : logDeriv (fun z => ∏ ρ ∈ Z', (z - ρ) ^ (m₈ ρ)) s
        = ∑ ρ ∈ Z', (m₈ ρ : ℂ) / (s - ρ) := logDeriv_prod_pow Z' m₈ hsρ
    rw [hlogL, hlogmul, hlogP']; ring
  have hana32 : AnalyticOnNhd ℂ F (ball c (3 / 2)) := hana_univ.mono (subset_univ _)
  have hana_cb : AnalyticOnNhd ℂ F (closedBall c (3 / 2)) := hana_univ.mono (subset_univ _)
  have hloc : ∀ ρ ∈ Z', (divisor F U) ρ = (divisor F (ball c (3 / 2))) ρ := by
    intro ρ hρ
    rw [hana.meromorphicOn.divisor_apply (hball32_U (hZ'mem ρ hρ)),
        hana32.meromorphicOn.divisor_apply (hZ'mem ρ hρ)]
  have hsupp32 : (Function.support (fun u => divisor F (ball c (3 / 2)) u)) ⊆ ↑Z' := by
    intro ρ hρ
    rw [Function.mem_support] at hρ
    have hρ32 : ρ ∈ ball c (3 / 2) := by
      by_contra hn
      exact hρ (Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hn)
    have hloc' : (divisor F U) ρ = (divisor F (ball c (3 / 2))) ρ := by
      rw [hana.meromorphicOn.divisor_apply (hball32_U hρ32),
          hana32.meromorphicOn.divisor_apply hρ32]
    have hUne : (divisor F U) ρ ≠ 0 := by rw [hloc']; exact hρ
    have hρZ₈ : ρ ∈ Z₈ := by rw [hZ₈, Finite.mem_toFinset, Function.mem_support]; exact hUne
    rw [hZ', Finset.coe_filter]; exact ⟨hρZ₈, hρ32⟩
  have hcount : (∑ ρ ∈ Z', (m₈ ρ : ℝ)) ≤ Real.log (4 * M₀) / Real.log (7 / 6) := by
    have e1 : (∑ ρ ∈ Z', (m₈ ρ : ℤ)) = ∑ ρ ∈ Z', divisor F (ball c (3 / 2)) ρ := by
      apply Finset.sum_congr rfl; intro ρ hρ
      have hcast : ((m₈ ρ : ℤ)) = divisor F U ρ := Int.toNat_of_nonneg (hdivnn ρ)
      rw [hcast, hloc ρ hρ]
    have e2 : (∑ ρ ∈ Z', divisor F (ball c (3 / 2)) ρ)
        = ∑ᶠ u, divisor F (ball c (3 / 2)) u :=
      (finsum_eq_finsetSum_of_support_subset _ hsupp32).symm
    have hdle : ∀ u : ℂ, divisor F (ball c (3 / 2)) u ≤ divisor F (closedBall c (3 / 2)) u := by
      intro u
      by_cases hu : u ∈ ball c (3 / 2)
      · exact le_of_eq (by rw [hana32.divisor_apply hu,
          hana_cb.divisor_apply (ball_subset_closedBall hu)])
      · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
        exact hana_cb.divisor_nonneg u
    have hfin_ball : (Function.support (fun u => divisor F (ball c (3 / 2)) u)).Finite :=
      divisor_ball_support_finite hana_cb.meromorphicOn
    have hfin_cb : (Function.support (fun u => divisor F (closedBall c (3 / 2)) u)).Finite :=
      (divisor F (closedBall c (3 / 2))).finiteSupport (isCompact_closedBall _ _)
    have hmono : ∑ᶠ u, divisor F (ball c (3 / 2)) u
        ≤ ∑ᶠ u, divisor F (closedBall c (3 / 2)) u :=
      finsum_le_finsum' hfin_ball hfin_cb hdle
    have hcountJ := entire_zero_count_le hF hFc (r := 3 / 2) (R := 7 / 4) (M := M₀)
      (by norm_num) (by norm_num) hM₀ hsphere74
    calc ∑ ρ ∈ Z', (m₈ ρ : ℝ)
        = ((∑ ρ ∈ Z', (m₈ ρ : ℤ) : ℤ) : ℝ) := by push_cast; ring
      _ = ((∑ᶠ u, divisor F (ball c (3 / 2)) u : ℤ) : ℝ) := by rw [e1, e2]
      _ ≤ ((∑ᶠ u, divisor F (closedBall c (3 / 2)) u : ℤ) : ℝ) := by exact_mod_cast hmono
      _ ≤ Real.log (4 * M₀) / Real.log (7 / 4 / (3 / 2)) := hcountJ
      _ = Real.log (4 * M₀) / Real.log (7 / 6) := by
          rw [show (7 : ℝ) / 4 / (3 / 2) = 7 / 6 by norm_num]
  have hsup : ∀ z ∈ ball c (3 / 2),
      ‖h' z * ∏ ρ ∈ Z', (reflectedFactor c ρ z) ^ (m₈ ρ)‖ ≤ M₀ := by
    set G : ℂ → ℂ := fun z => h' z * ∏ ρ ∈ Z', (reflectedFactor c ρ z) ^ (m₈ ρ) with hG
    have hrefl_ana : ∀ ρ, AnalyticOnNhd ℂ (reflectedFactor c ρ) U := by
      intro ρ
      have hden : AnalyticOnNhd ℂ (fun _ : ℂ => (3 : ℂ) / 2) U := analyticOnNhd_const
      have hnum : AnalyticOnNhd ℂ
          (fun z : ℂ => (9 : ℂ) / 4 - (starRingEnd ℂ) (ρ - c) * (z - c)) U :=
        analyticOnNhd_const.sub (analyticOnNhd_const.mul (analyticOnNhd_id.sub analyticOnNhd_const))
      exact hnum.div hden (fun z _ => by norm_num)
    have hrefprod_ana :
        AnalyticOnNhd ℂ (fun z => ∏ ρ ∈ Z', (reflectedFactor c ρ z) ^ (m₈ ρ)) U :=
      Finset.analyticOnNhd_fun_prod Z' (fun ρ _ => (hrefl_ana ρ).pow _)
    have hG_ana : AnalyticOnNhd ℂ G U := by rw [hG]; exact hh'_ana_U.mul hrefprod_ana
    have hdcc : DiffContOnCl ℂ G (ball c (3 / 2)) :=
      hG_ana.differentiableOn.diffContOnCl_ball hcb32_U
    have hbdry : ∀ w ∈ frontier (ball c (3 / 2)), ‖G w‖ ≤ M₀ := by
      intro w hw
      rw [frontier_ball c (by norm_num : (3 / 2 : ℝ) ≠ 0), mem_sphere, dist_eq_norm] at hw
      have hwU : w ∈ U := by rw [hU, mem_ball, dist_eq_norm, hw]; norm_num
      have hEw : F w = P₈ w * g₈ w := hEqOn₈ hwU
      have hnorm_refl : ‖∏ ρ ∈ Z', (reflectedFactor c ρ w) ^ (m₈ ρ)‖
          = ∏ ρ ∈ Z', ‖w - ρ‖ ^ (m₈ ρ) := by
        rw [norm_prod]; apply Finset.prod_congr rfl; intro ρ _
        rw [norm_pow, norm_reflectedFactor_eq_on_sphere c ρ hw]
      have hnorm_Pout : ‖Pout w‖ = ∏ ρ ∈ Zout, ‖w - ρ‖ ^ (m₈ ρ) := by
        change ‖∏ ρ ∈ Zout, (w - ρ) ^ (m₈ ρ)‖ = _
        rw [norm_prod]; apply Finset.prod_congr rfl; intro ρ _; rw [norm_pow]
      have hnorm_P₈ : ‖P₈ w‖ = ∏ ρ ∈ Z₈, ‖w - ρ‖ ^ (m₈ ρ) := by
        change ‖∏ ρ ∈ Z₈, (w - ρ) ^ (m₈ ρ)‖ = _
        rw [norm_prod]; apply Finset.prod_congr rfl; intro ρ _; rw [norm_pow]
      have hsplit_norm : (∏ ρ ∈ Z', ‖w - ρ‖ ^ (m₈ ρ)) * (∏ ρ ∈ Zout, ‖w - ρ‖ ^ (m₈ ρ))
          = ∏ ρ ∈ Z₈, ‖w - ρ‖ ^ (m₈ ρ) := by
        rw [hZ', hZout]
        exact Finset.prod_filter_mul_prod_filter_not Z₈ (fun ρ => ρ ∈ ball c (3 / 2)) _
      have hkey_norm : ‖Pout w * ∏ ρ ∈ Z', (reflectedFactor c ρ w) ^ (m₈ ρ)‖ = ‖P₈ w‖ := by
        rw [norm_mul, hnorm_Pout, hnorm_refl, hnorm_P₈, ← hsplit_norm]; ring
      have hGnorm : ‖G w‖ = ‖F w‖ := by
        have hGw : G w = g₈ w * (Pout w * ∏ ρ ∈ Z', (reflectedFactor c ρ w) ^ (m₈ ρ)) := by
          change h' w * (∏ ρ ∈ Z', (reflectedFactor c ρ w) ^ (m₈ ρ)) = _
          rw [show h' w = g₈ w * Pout w from rfl]; ring
        rw [hGw, norm_mul, hkey_norm, mul_comm, ← norm_mul, ← hEw]
      have hLw_bound : ‖F w‖ ≤ M₀ := hsphere32 w (by rw [mem_sphere, dist_eq_norm]; exact hw)
      calc ‖G w‖ = ‖F w‖ := hGnorm
        _ ≤ M₀ := hLw_bound
    intro z hz
    have hzcl : z ∈ closure (ball c (3 / 2)) := by
      rw [closure_ball c (by norm_num : (3 / 2 : ℝ) ≠ 0)]; exact ball_subset_closedBall hz
    exact norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdcc hbdry hzcl
  refine ⟨Z', m₈, h', inv_memb, inv_ana, inv_ne, inv_eqon, inv_ident, ?_⟩
  intro s hs hLs
  exact norm_logDeriv_sub_sum_of_blaschke hM₀ hFc (fun ρ hρ => (inv_memb ρ hρ).1) hcount
    inv_ana inv_ne inv_eqon inv_ident hsup hs hLs
section ZcGrowth
open MeasureTheory intervalIntegral
noncomputable def dTerm (s : ℂ) (m : ℕ) : ℂ :=
  ∫ u in (m : ℝ)..((m : ℝ) + 1), ((m : ℂ) ^ (-s) - (u : ℂ) ^ (-s))
lemma cpow_diff_pt (s : ℂ) (hσ : 0 < s.re) {m : ℕ} (hm : 1 ≤ m) {u : ℝ}
    (hu1 : (m : ℝ) ≤ u) (hu2 : u ≤ (m : ℝ) + 1) :
    ‖(m : ℂ) ^ (-s) - (u : ℂ) ^ (-s)‖ ≤ ‖s‖ * (m : ℝ) ^ (-(s.re + 1)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hs0 : s ≠ 0 := fun h => by rw [h] at hσ; simp at hσ
  have hsne : (-s) ≠ 0 := neg_ne_zero.mpr hs0
  set φ : ℝ → ℂ := fun t => (t : ℂ) ^ (-s) with hφ
  have hderiv : ∀ t ∈ Set.Icc (m : ℝ) u,
      HasDerivWithinAt φ ((-s) * (t : ℂ) ^ (-s - 1)) (Set.Icc (m : ℝ) u) t := by
    intro t ht
    have htpos : (0 : ℝ) < t := lt_of_lt_of_le hm0 (Set.mem_Icc.mp ht).1
    exact (hasDerivAt_ofReal_cpow_const htpos.ne' hsne).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc (m : ℝ) u,
      ‖(-s) * (t : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * (m : ℝ) ^ (-(s.re + 1)) := by
    intro t ht
    have htpos : (0 : ℝ) < t := lt_of_lt_of_le hm0 (Set.mem_Icc.mp ht).1
    have hmt : (m : ℝ) ≤ t := (Set.mem_Icc.mp ht).1
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos htpos]
    have hre : (-s - 1).re = -(s.re + 1) := by
      rw [Complex.sub_re, Complex.neg_re, Complex.one_re]; ring
    rw [hre]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg s)
    exact Real.rpow_le_rpow_of_nonpos hm0 hmt (by linarith)
  have hmvt := (convex_Icc (m : ℝ) u).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (Set.left_mem_Icc.mpr hu1) (Set.right_mem_Icc.mpr hu1)
  have e2 : φ (m : ℝ) = (m : ℂ) ^ (-s) := by
    change (((m : ℝ) : ℝ) : ℂ) ^ (-s) = (m : ℂ) ^ (-s); rw [Complex.ofReal_natCast]
  have e1 : φ u = (u : ℂ) ^ (-s) := rfl
  rw [e1, e2] at hmvt
  rw [norm_sub_rev]
  have hum : ‖u - (m : ℝ)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
  calc ‖(u : ℂ) ^ (-s) - (m : ℂ) ^ (-s)‖
      ≤ ‖s‖ * (m : ℝ) ^ (-(s.re + 1)) * ‖u - (m : ℝ)‖ := hmvt
    _ ≤ ‖s‖ * (m : ℝ) ^ (-(s.re + 1)) * 1 := by
        apply mul_le_mul_of_nonneg_left hum; positivity
    _ = ‖s‖ * (m : ℝ) ^ (-(s.re + 1)) := by ring
lemma dTerm_norm_le (s : ℂ) (hσ : 0 < s.re) {m : ℕ} (hm : 1 ≤ m) :
    ‖dTerm s m‖ ≤ ‖s‖ * (m : ℝ) ^ (-(s.re + 1)) := by
  rw [dTerm]
  have hle : (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
  have hC : ∀ u ∈ Set.uIoc (m : ℝ) ((m : ℝ) + 1),
      ‖(m : ℂ) ^ (-s) - (u : ℂ) ^ (-s)‖ ≤ ‖s‖ * (m : ℝ) ^ (-(s.re + 1)) := by
    intro u hu
    rw [Set.uIoc_of_le hle, Set.mem_Ioc] at hu
    exact cpow_diff_pt s hσ hm hu.1.le hu.2
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const hC
  rw [show (m : ℝ) + 1 - (m : ℝ) = 1 by ring, abs_one, mul_one] at hb
  exact hb
lemma dser_shift_le (s : ℂ) (hσ : 0 < s.re) :
    ∑' (n : ℕ), ((n : ℝ) + 1) ^ (-(s.re + 1)) ≤ 1 + 1 / s.re := by
  have hexp : -(s.re + 1) < -1 := by linarith
  have hsummable : Summable (fun i : ℕ => (i : ℝ) ^ (-(s.re + 1))) :=
    Real.summable_nat_rpow.mpr hexp
  have hshift := hsummable.sum_add_tsum_nat_add 1
  have hr1 : (∑ i ∈ Finset.range 1, (i : ℝ) ^ (-(s.re + 1))) = 0 := by
    rw [Finset.sum_range_one, Nat.cast_zero, Real.zero_rpow (by linarith)]
  rw [hr1, zero_add] at hshift
  have hcong : (∑' n : ℕ, ((n : ℝ) + 1) ^ (-(s.re + 1)))
      = ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(s.re + 1)) := by
    apply tsum_congr; intro n; congr 1; push_cast; ring
  rw [hcong, hshift]
  exact dser_tsum_le s hσ
lemma dom_summable (s : ℂ) (hσ : 0 < s.re) :
    Summable (fun n : ℕ => ‖s‖ * ((n : ℝ) + 1) ^ (-(s.re + 1))) := by
  have h1 : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-(s.re + 1))) := by
    have hbase : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(s.re + 1))) :=
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith : -(s.re + 1) < -1))
    refine hbase.congr (fun n => ?_); push_cast; ring
  exact h1.mul_left _
lemma dTerm_norm_le' (s : ℂ) (hσ : 0 < s.re) (n : ℕ) :
    ‖dTerm s (n + 1)‖ ≤ ‖s‖ * ((n : ℝ) + 1) ^ (-(s.re + 1)) := by
  have := dTerm_norm_le s hσ (m := n + 1) (by omega)
  rwa [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring] at this
lemma dTerm_norm_summable (s : ℂ) (hσ : 0 < s.re) :
    Summable (fun n : ℕ => ‖dTerm s (n + 1)‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => dTerm_norm_le' s hσ n)
    (dom_summable s hσ)
lemma dTerm_summable_shift (s : ℂ) (hσ : 0 < s.re) : Summable (fun n : ℕ => dTerm s (n + 1)) :=
  (dTerm_norm_summable s hσ).of_norm
lemma norm_R_le (s : ℂ) (hσ : 0 < s.re) :
    ‖∑' n : ℕ, dTerm s (n + 1)‖ ≤ ‖s‖ * (1 + 1 / s.re) := by
  calc ‖∑' n : ℕ, dTerm s (n + 1)‖
      ≤ ∑' n : ℕ, ‖dTerm s (n + 1)‖ := norm_tsum_le_tsum_norm (dTerm_norm_summable s hσ)
    _ ≤ ∑' n : ℕ, ‖s‖ * ((n : ℝ) + 1) ^ (-(s.re + 1)) :=
        (dTerm_norm_summable s hσ).tsum_le_tsum (fun n => dTerm_norm_le' s hσ n)
          (dom_summable s hσ)
    _ = ‖s‖ * ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(s.re + 1)) := tsum_mul_left
    _ ≤ ‖s‖ * (1 + 1 / s.re) := mul_le_mul_of_nonneg_left (dser_shift_le s hσ) (norm_nonneg s)
lemma cont_ucpow (y : ℂ) {m : ℕ} (hm : 1 ≤ m) :
    ContinuousOn (fun u : ℝ => (u : ℂ) ^ (-y)) (Set.uIcc (m : ℝ) ((m : ℝ) + 1)) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [Set.uIcc_of_le (by linarith)]
  intro u hu
  have hu0 : (0 : ℝ) < u := lt_of_lt_of_le (by linarith) (Set.mem_Icc.mp hu).1
  exact (continuousAt_ofReal_cpow_const u (-y) (Or.inr hu0.ne')).continuousWithinAt
lemma cont_ulog {m : ℕ} (hm : 1 ≤ m) :
    ContinuousOn (fun u : ℝ => Complex.log (u : ℂ)) (Set.uIcc (m : ℝ) ((m : ℝ) + 1)) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [Set.uIcc_of_le (by linarith)]
  intro u hu
  have hu0 : (0 : ℝ) < u := lt_of_lt_of_le (by linarith) (Set.mem_Icc.mp hu).1
  have hslit : (u : ℂ) ∈ Complex.slitPlane := Or.inl (by rw [Complex.ofReal_re]; exact hu0)
  exact ((continuousAt_clog hslit).comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
lemma dTerm_differentiableAt {m : ℕ} (hm : 1 ≤ m) {x : ℂ} (hx : 0 < x.re) :
    DifferentiableAt ℂ (fun s => dTerm s m) x := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmc0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hle : (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
  set δ : ℝ := x.re / 2 with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  set S : Set ℂ := Metric.ball x δ with hS
  have hSnhds : S ∈ 𝓝 x := Metric.ball_mem_nhds x hδpos
  have hReS : ∀ y ∈ S, 0 < y.re := by
    intro y hy
    rw [hS, Metric.mem_ball, Complex.dist_eq] at hy
    have h1 : |y.re - x.re| ≤ ‖y - x‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (y - x)
    have h2 : -‖y - x‖ ≤ y.re - x.re := neg_le_of_abs_le h1
    rw [hδ] at hy; linarith
  set F : ℂ → ℝ → ℂ := fun y u => (m : ℂ) ^ (-y) - (u : ℂ) ^ (-y) with hF
  set F' : ℂ → ℝ → ℂ := fun y u =>
    (m : ℂ) ^ (-y) * Complex.log (m : ℂ) * (-1) - (u : ℂ) ^ (-y) * Complex.log (u : ℂ) * (-1)
    with hF'
  have hcontF : ∀ y : ℂ, ContinuousOn (F y) (Set.uIcc (m : ℝ) ((m : ℝ) + 1)) := fun y =>
    continuousOn_const.sub (cont_ucpow y hm)
  have hcontF' : ContinuousOn (F' x) (Set.uIcc (m : ℝ) ((m : ℝ) + 1)) := by
    refine continuousOn_const.sub (ContinuousOn.mul (ContinuousOn.mul (cont_ucpow x hm) ?_) ?_)
    · exact cont_ulog hm
    · exact continuousOn_const
  have hbound : ∀ᵐ u ∂(volume : Measure ℝ), u ∈ Set.uIoc (m : ℝ) ((m : ℝ) + 1) →
      ∀ y ∈ S, ‖F' y u‖ ≤ 2 * Real.log ((m : ℝ) + 1) := by
    refine ae_of_all _ (fun u hu y hy => ?_)
    rw [Set.uIoc_of_le hle, Set.mem_Ioc] at hu
    have hu0 : (0 : ℝ) < u := by linarith
    have hyre : 0 < y.re := hReS y hy
    have hmn : ‖(m : ℂ) ^ (-y)‖ ≤ 1 := by
      rw [norm_natCast_cpow_of_pos (by omega : 0 < m)]
      rw [Complex.neg_re]
      exact Real.rpow_le_one_of_one_le_of_nonpos hm1 (by linarith)
    have hun : ‖(u : ℂ) ^ (-y)‖ ≤ 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hu0, Complex.neg_re]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have hlogm : ‖Complex.log (m : ℂ)‖ ≤ Real.log ((m : ℝ) + 1) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity), Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hm1)]
      exact Real.log_le_log (by linarith) (by linarith)
    have hlogu : ‖Complex.log (u : ℂ)‖ ≤ Real.log ((m : ℝ) + 1) := by
      rw [← Complex.ofReal_log hu0.le, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg (by linarith))]
      exact Real.log_le_log hu0 (by linarith)
    have ht1 : ‖(m : ℂ) ^ (-y) * Complex.log (m : ℂ) * (-1)‖ ≤ Real.log ((m : ℝ) + 1) := by
      rw [norm_mul, norm_mul, norm_neg, norm_one, mul_one]
      calc ‖(m : ℂ) ^ (-y)‖ * ‖Complex.log (m : ℂ)‖
          ≤ 1 * Real.log ((m : ℝ) + 1) :=
            mul_le_mul hmn hlogm (norm_nonneg _) (by norm_num)
        _ = Real.log ((m : ℝ) + 1) := by ring
    have ht2 : ‖(u : ℂ) ^ (-y) * Complex.log (u : ℂ) * (-1)‖ ≤ Real.log ((m : ℝ) + 1) := by
      rw [norm_mul, norm_mul, norm_neg, norm_one, mul_one]
      calc ‖(u : ℂ) ^ (-y)‖ * ‖Complex.log (u : ℂ)‖
          ≤ 1 * Real.log ((m : ℝ) + 1) :=
            mul_le_mul hun hlogu (norm_nonneg _) (by norm_num)
        _ = Real.log ((m : ℝ) + 1) := by ring
    calc ‖F' y u‖ ≤ ‖(m : ℂ) ^ (-y) * Complex.log (m : ℂ) * (-1)‖
          + ‖(u : ℂ) ^ (-y) * Complex.log (u : ℂ) * (-1)‖ := norm_sub_le _ _
      _ ≤ Real.log ((m : ℝ) + 1) + Real.log ((m : ℝ) + 1) := add_le_add ht1 ht2
      _ = 2 * Real.log ((m : ℝ) + 1) := by ring
  have hdiff : ∀ᵐ u ∂(volume : Measure ℝ), u ∈ Set.uIoc (m : ℝ) ((m : ℝ) + 1) →
      ∀ y ∈ S, HasDerivAt (fun y => F y u) (F' y u) y := by
    refine ae_of_all _ (fun u hu y hy => ?_)
    rw [Set.uIoc_of_le hle, Set.mem_Ioc] at hu
    have hu0 : (0 : ℝ) < u := by linarith
    have huc0 : (u : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_zero, Ne, Complex.ofReal_inj]; linarith
    have hd1 : HasDerivAt (fun y => (m : ℂ) ^ (-y))
        ((m : ℂ) ^ (-y) * Complex.log (m : ℂ) * (-1)) y :=
      ((hasDerivAt_id y).neg).const_cpow (Or.inl hmc0)
    have hd2 : HasDerivAt (fun y => (u : ℂ) ^ (-y))
        ((u : ℂ) ^ (-y) * Complex.log (u : ℂ) * (-1)) y :=
      ((hasDerivAt_id y).neg).const_cpow (Or.inl huc0)
    exact hd1.sub hd2
  have hHDA := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ => 2 * Real.log ((m : ℝ) + 1)) (F := F) (F' := F') hSnhds
    (Filter.Eventually.of_forall (fun y =>
      ((hcontF y).mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc))
    ((hcontF x).intervalIntegrable)
    (((hcontF' ).mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    hbound (intervalIntegrable_const) hdiff).2
  exact hHDA.differentiableAt
lemma R_differentiableOn :
    DifferentiableOn ℂ (fun s => ∑' n : ℕ, dTerm s (n + 1)) {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hσ0 : 0 < s₀.re := hs₀
  set d := s₀.re / 2 with hd
  have hdpos : 0 < d := by rw [hd]; linarith
  have hballsub : ∀ w ∈ Metric.ball s₀ d, d < w.re := by
    intro w hw
    rw [Metric.mem_ball, Complex.dist_eq] at hw
    have h1 : |w.re - s₀.re| ≤ ‖w - s₀‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - s₀)
    have h2 : -‖w - s₀‖ ≤ w.re - s₀.re := neg_le_of_abs_le h1
    rw [hd]; linarith
  have huniform : DifferentiableOn ℂ (fun s => ∑' n : ℕ, dTerm s (n + 1)) (Metric.ball s₀ d) := by
    apply differentiableOn_tsum_of_summable_norm
      (F := fun n w => dTerm w (n + 1))
      (u := fun n => (‖s₀‖ + d) * ((n : ℝ) + 1) ^ (-(d + 1)))
    · have h1 : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-(d + 1))) := by
        have hbase : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(d + 1))) :=
          (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith : -(d + 1) < -1))
        refine hbase.congr (fun n => ?_); push_cast; ring
      exact h1.mul_left _
    · intro n w hw
      exact (dTerm_differentiableAt (by omega)
        (lt_trans hdpos (hballsub w hw))).differentiableWithinAt
    · exact Metric.isOpen_ball
    · intro n w hw
      have hwre : d < w.re := hballsub w hw
      have hσw : 0 < w.re := lt_trans hdpos hwre
      have hwnorm : ‖w‖ ≤ ‖s₀‖ + d := by
        rw [Metric.mem_ball, Complex.dist_eq] at hw
        calc ‖w‖ = ‖s₀ + (w - s₀)‖ := by ring_nf
          _ ≤ ‖s₀‖ + ‖w - s₀‖ := norm_add_le _ _
          _ ≤ ‖s₀‖ + d := by linarith [hw.le]
      have hpow : ((n : ℝ) + 1) ^ (-(w.re + 1)) ≤ ((n : ℝ) + 1) ^ (-(d + 1)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
      calc ‖dTerm w (n + 1)‖
          ≤ ‖w‖ * ((n : ℝ) + 1) ^ (-(w.re + 1)) := dTerm_norm_le' w hσw n
        _ ≤ (‖s₀‖ + d) * ((n : ℝ) + 1) ^ (-(d + 1)) := by
            apply mul_le_mul hwnorm hpow (Real.rpow_nonneg (by positivity) _)
            have : (0 : ℝ) ≤ ‖s₀‖ := norm_nonneg _; linarith
  exact (huniform.differentiableAt (Metric.ball_mem_nhds s₀ hdpos)).differentiableWithinAt
lemma intPow_ii (s : ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (-s)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro u hu
  have hu0 : 0 < u := by
    rcases le_total a b with hab | hab
    · rw [Set.uIcc_of_le hab] at hu; exact lt_of_lt_of_le ha (Set.mem_Icc.mp hu).1
    · rw [Set.uIcc_of_ge hab] at hu; exact lt_of_lt_of_le hb (Set.mem_Icc.mp hu).1
  exact (continuousAt_ofReal_cpow_const u (-s) (Or.inr hu0.ne')).continuousWithinAt
lemma dTerm_split (s : ℂ) {m : ℕ} (hm : 1 ≤ m) :
    dTerm s m = (m : ℂ) ^ (-s) - ∫ u in (m : ℝ)..((m : ℝ) + 1), (u : ℂ) ^ (-s) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hIc : IntervalIntegrable (fun _ : ℝ => (m : ℂ) ^ (-s)) volume (m : ℝ) ((m : ℝ) + 1) :=
    _root_.intervalIntegrable_const
  have hsub := intervalIntegral.integral_sub (μ := volume) (a := (m : ℝ)) (b := (m : ℝ) + 1)
    (f := fun _ : ℝ => (m : ℂ) ^ (-s)) (g := fun u : ℝ => (u : ℂ) ^ (-s))
    hIc (intPow_ii s hm0 (by positivity))
  rw [dTerm, hsub, intervalIntegral.integral_const,
    show (m : ℝ) + 1 - (m : ℝ) = 1 by ring, one_smul]
lemma intPow_ftc (s : ℂ) (hs1 : s ≠ 1) {X : ℝ} (hX : 1 ≤ X) :
    ∫ u in (1 : ℝ)..X, (u : ℂ) ^ (-s) = ((X : ℂ) ^ (1 - s) - 1) / (1 - s) := by
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (fun h => hs1 h.symm)
  have hderiv : ∀ u ∈ Set.uIcc (1 : ℝ) X,
      HasDerivAt (fun t : ℝ => (t : ℂ) ^ (1 - s) / (1 - s)) ((u : ℂ) ^ (-s)) u := by
    intro u hu
    rw [Set.uIcc_of_le hX] at hu
    have hu0 : (0 : ℝ) < u := lt_of_lt_of_le one_pos (Set.mem_Icc.mp hu).1
    have h := (hasDerivAt_ofReal_cpow_const hu0.ne' h1s).div_const (1 - s)
    have heq : (1 - s) * (u : ℂ) ^ (1 - s - 1) / (1 - s) = (u : ℂ) ^ (-s) := by
      rw [show (1 : ℂ) - s - 1 = -s by ring, mul_div_cancel_left₀ _ h1s]
    rw [heq] at h
    exact h
  have hint : IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (-s)) volume 1 X :=
    intPow_ii s one_pos (by linarith)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  rw [Complex.ofReal_one, Complex.one_cpow]
  ring
lemma zeta_shift (s : ℂ) (hs1 : 1 < s.re) :
    ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (-s) = riemannZeta s := by
  have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs1; linarith
  have hsummable : Summable (fun k : ℕ => (k : ℂ) ^ (-s)) := by
    have h : Summable (fun k : ℕ => 1 / (k : ℂ) ^ s) := Complex.summable_one_div_nat_cpow.mpr hs1
    refine h.congr (fun k => ?_); rw [Complex.cpow_neg, one_div]
  have hshift := hsummable.sum_add_tsum_nat_add 1
  have hr1 : (∑ k ∈ Finset.range 1, (k : ℂ) ^ (-s)) = 0 := by
    rw [Finset.sum_range_one, Nat.cast_zero, Complex.zero_cpow (neg_ne_zero.mpr hs0)]
  rw [hr1, zero_add] at hshift
  rw [zeta_eq_tsum_one_div_nat_cpow hs1, hshift]
  exact tsum_congr (fun k => by rw [Complex.cpow_neg, one_div])
lemma Zc_eq_series_gt (s : ℂ) (hs1 : 1 < s.re) :
    Zc s = 1 + (s - 1) * ∑' n : ℕ, dTerm s (n + 1) := by
  have hs0 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at hs1; linarith
  have hs1ne : (s : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hs0
  have hσ0 : 0 < s.re := by linarith
  have hsummable : Summable (fun k : ℕ => (k : ℂ) ^ (-s)) := by
    have h : Summable (fun k : ℕ => 1 / (k : ℂ) ^ s) := Complex.summable_one_div_nat_cpow.mpr hs1
    refine h.congr (fun k => ?_); rw [Complex.cpow_neg, one_div]
  have hsum_shift : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ (-s)) :=
    (summable_nat_add_iff 1).mpr hsummable
  have hPeq : ∀ N : ℕ, (∑ n ∈ Finset.range N, dTerm s (n + 1))
      = (∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) ^ (-s))
        - ∫ u in (1 : ℝ)..((N : ℝ) + 1), (u : ℂ) ^ (-s) := by
    intro N
    rw [Finset.sum_congr rfl (fun n _ => dTerm_split s (Nat.le_add_left 1 n)),
      Finset.sum_sub_distrib]
    congr 1
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (a := fun k => (k : ℝ) + 1)
      (f := fun u : ℝ => (u : ℂ) ^ (-s)) (n := N)
      (fun k _ => by exact intPow_ii s (by positivity) (by positivity))
    simp only [Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_one] at hadj
    rw [← hadj]
    apply Finset.sum_congr rfl
    intro k _
    congr 1 <;> push_cast <;> ring
  have hzeta_partial : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) ^ (-s))
      atTop (𝓝 (riemannZeta s)) := by
    have h := hsum_shift.hasSum.tendsto_sum_nat
    rw [zeta_shift s hs1] at h
    exact h
  have hint_lim : Tendsto (fun N : ℕ => ∫ u in (1 : ℝ)..((N : ℝ) + 1), (u : ℂ) ^ (-s))
      atTop (𝓝 (1 / (s - 1))) := by
    have hval : ∀ N : ℕ, (∫ u in (1 : ℝ)..((N : ℝ) + 1), (u : ℂ) ^ (-s))
        = (((N : ℝ) + 1 : ℂ) ^ (1 - s) - 1) / (1 - s) := by
      intro N
      rw [intPow_ftc s hs0 (by linarith [Nat.cast_nonneg (α := ℝ) N] : (1 : ℝ) ≤ (N : ℝ) + 1)]
      push_cast; ring
    have hpow0 : Tendsto (fun N : ℕ => (((N : ℝ) + 1 : ℂ) ^ (1 - s))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnormeq : ∀ N : ℕ, ‖(((N : ℝ) + 1 : ℂ) ^ (1 - s))‖ = ((N : ℝ) + 1) ^ (-(s.re - 1)) := by
        intro N
        rw [show ((N : ℝ) + 1 : ℂ) = (((N : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.sub_re, Complex.one_re,
          show (1 : ℝ) - s.re = -(s.re - 1) by ring]
      simp_rw [hnormeq]
      exact (tendsto_rpow_neg_atTop (show 0 < s.re - 1 by linarith)).comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    have hlim : Tendsto (fun N : ℕ => (((N : ℝ) + 1 : ℂ) ^ (1 - s) - 1) / (1 - s))
        atTop (𝓝 ((0 - 1) / (1 - s))) :=
      ((hpow0.sub_const 1).div_const (1 - s))
    have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs0)
    have heq : ((0 : ℂ) - 1) / (1 - s) = 1 / (s - 1) := by
      rw [zero_sub, div_eq_div_iff h1s hs1ne]; ring
    rw [heq] at hlim
    exact hlim.congr (fun N => (hval N).symm)
  have hPtends1 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, dTerm s (n + 1)) atTop
      (𝓝 (∑' n : ℕ, dTerm s (n + 1))) := (dTerm_summable_shift s hσ0).hasSum.tendsto_sum_nat
  have hPtends2 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, dTerm s (n + 1)) atTop
      (𝓝 (riemannZeta s - 1 / (s - 1))) := by
    refine (hzeta_partial.sub hint_lim).congr (fun N => (hPeq N).symm)
  have hReq : ∑' n : ℕ, dTerm s (n + 1) = riemannZeta s - 1 / (s - 1) :=
    tendsto_nhds_unique hPtends1 hPtends2
  rw [hReq, Zc_eq_of_ne hs0]
  field_simp
  ring
lemma Zc_eq_series (s : ℂ) (hσ : 0 < s.re) :
    Zc s = 1 + (s - 1) * ∑' n : ℕ, dTerm s (n + 1) := by
  set G : ℂ → ℂ := fun z => 1 + (z - 1) * ∑' n : ℕ, dTerm z (n + 1) with hG
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hconv : Convex ℝ {z : ℂ | 0 < z.re} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_setOf_eq, Complex.add_re, Complex.smul_re, smul_eq_mul] at hx hy ⊢
    have hm : (0 : ℝ) < min x.re y.re := lt_min hx hy
    calc (0 : ℝ) < min x.re y.re := hm
      _ = (a + b) * min x.re y.re := by rw [hab, one_mul]
      _ = a * min x.re y.re + b * min x.re y.re := by ring
      _ ≤ a * x.re + b * y.re := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left (min_le_left _ _) ha
          · exact mul_le_mul_of_nonneg_left (min_le_right _ _) hb
  have hana_Z : AnalyticOnNhd ℂ Zc {z : ℂ | 0 < z.re} :=
    Zc_differentiable.differentiableOn.analyticOnNhd hopen
  have hana_G : AnalyticOnNhd ℂ G {z : ℂ | 0 < z.re} := by
    have hdiff : DifferentiableOn ℂ G {z : ℂ | 0 < z.re} := by
      apply DifferentiableOn.add (differentiableOn_const 1)
      exact (differentiableOn_id.sub (differentiableOn_const 1)).mul R_differentiableOn
    exact hdiff.analyticOnNhd hopen
  have h2 : (2 : ℂ) ∈ {z : ℂ | 0 < z.re} := by
    simp only [Set.mem_setOf_eq, Complex.re_ofNat]; norm_num
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), Zc z = G z := by
    have hgt : ∀ᶠ z in 𝓝 (2 : ℂ), Zc z = G z := by
      have hopen1 : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      have h2' : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by
        simp only [Set.mem_setOf_eq, Complex.re_ofNat]; norm_num
      filter_upwards [hopen1.mem_nhds h2'] with z hz
      exact Zc_eq_series_gt z hz
    exact (hgt.filter_mono nhdsWithin_le_nhds).frequently
  have heqOn := hana_Z.eqOn_of_preconnected_of_frequently_eq hana_G hconv.isPreconnected h2 hfreq
  exact heqOn hσ
theorem Zc_growth {s : ℂ} (hs : 0 < s.re) :
    ‖Zc s‖ ≤ 1 + ‖s - 1‖ * (‖s‖ * (1 + 1 / s.re)) := by
  rw [Zc_eq_series s hs]
  calc ‖1 + (s - 1) * ∑' n : ℕ, dTerm s (n + 1)‖
      ≤ ‖(1 : ℂ)‖ + ‖(s - 1) * ∑' n : ℕ, dTerm s (n + 1)‖ := norm_add_le _ _
    _ = 1 + ‖s - 1‖ * ‖∑' n : ℕ, dTerm s (n + 1)‖ := by rw [norm_one, norm_mul]
    _ ≤ 1 + ‖s - 1‖ * (‖s‖ * (1 + 1 / s.re)) := by
        gcongr
        exact norm_R_le s hs
end ZcGrowth
noncomputable def M0zeta (t₀ : ℝ) : ℝ := 1 + 5 * (19 / 4 + |t₀|) * (15 / 4 + |t₀|)
lemma one_le_M0zeta (t₀ : ℝ) : 1 ≤ M0zeta t₀ := by
  have := abs_nonneg t₀; rw [M0zeta]; nlinarith only [this]
lemma log_4M0zeta_le (γ : ℝ) :
    Real.log (4 * M0zeta (2 * γ)) ≤ 9 * Real.log (|γ| + 2) := by
  have hx : (0 : ℝ) ≤ |γ| := abs_nonneg γ
  have h2γ : |2 * γ| = 2 * |γ| := by rw [abs_mul]; norm_num
  have hbound4 : 4 * M0zeta (2 * γ) ≤ 100 * (|γ| + 2) ^ 2 := by
    rw [M0zeta, h2γ]; nlinarith only [hx]
  have hM0pos : (0 : ℝ) < 4 * M0zeta (2 * γ) := by have := one_le_M0zeta (2 * γ); linarith
  have hlog2le : Real.log 2 ≤ Real.log (|γ| + 2) := Real.log_le_log (by norm_num) (by linarith)
  have hlog100 : Real.log 100 ≤ 7 * Real.log (|γ| + 2) := by
    have h128 : Real.log 100 ≤ 7 * Real.log 2 := by
      rw [show (7 : ℝ) * Real.log 2 = Real.log (2 ^ (7 : ℕ)) by rw [Real.log_pow]; push_cast; ring]
      exact Real.log_le_log (by norm_num) (by norm_num)
    linarith
  calc Real.log (4 * M0zeta (2 * γ)) ≤ Real.log (100 * (|γ| + 2) ^ 2) :=
        Real.log_le_log hM0pos hbound4
    _ = Real.log 100 + 2 * Real.log (|γ| + 2) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
    _ ≤ 9 * Real.log (|γ| + 2) := by linarith [hlog100]
lemma Zc_sphere_bound (t₀ : ℝ) {R : ℝ} (hR : R ≤ 7 / 4) {z : ℂ}
    (hz : ‖z - (2 + (t₀ : ℂ) * I)‖ = R) : ‖Zc z‖ ≤ M0zeta t₀ := by
  set c : ℂ := 2 + (t₀ : ℂ) * I with hc
  have hcre : c.re = 2 := by rw [hc]; simp
  have hzc_re : (2 : ℝ) - R ≤ z.re := by
    have h := Complex.abs_re_le_norm (z - c)
    rw [Complex.sub_re, hcre, hz] at h
    have := abs_le.mp h; linarith [this.1]
  have hre_pos : 0 < z.re := by linarith [hR]
  have hcnorm : ‖c‖ ≤ 2 + |t₀| := by
    rw [hc]
    calc ‖(2 : ℂ) + (t₀ : ℂ) * I‖ ≤ ‖(2 : ℂ)‖ + ‖(t₀ : ℂ) * I‖ := norm_add_le _ _
      _ = 2 + |t₀| := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; norm_num
  have hznorm : ‖z‖ ≤ 15 / 4 + |t₀| := by
    calc ‖z‖ = ‖c + (z - c)‖ := by ring_nf
      _ ≤ ‖c‖ + ‖z - c‖ := norm_add_le _ _
      _ ≤ (2 + |t₀|) + R := by rw [hz]; linarith [hcnorm]
      _ ≤ 15 / 4 + |t₀| := by linarith [hR]
  have hz1norm : ‖z - 1‖ ≤ 19 / 4 + |t₀| := by
    calc ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖z‖ + 1 := by rw [norm_one]
      _ ≤ 19 / 4 + |t₀| := by linarith [hznorm]
  have h1re : (0 : ℝ) ≤ 1 / z.re := div_nonneg zero_le_one hre_pos.le
  have hinv : 1 + 1 / z.re ≤ 5 := by
    have h4 : 1 / z.re ≤ 4 := by rw [div_le_iff₀ hre_pos]; linarith [hzc_re, hR]
    linarith
  have habs : (0 : ℝ) ≤ |t₀| := abs_nonneg t₀
  have hA : ‖z‖ * (1 + 1 / z.re) ≤ (15 / 4 + |t₀|) * 5 :=
    mul_le_mul hznorm hinv (by linarith [h1re]) (by linarith [habs])
  have hAnn : (0 : ℝ) ≤ ‖z‖ * (1 + 1 / z.re) := mul_nonneg (norm_nonneg _) (by linarith [h1re])
  have hB : ‖z - 1‖ * (‖z‖ * (1 + 1 / z.re)) ≤ (19 / 4 + |t₀|) * ((15 / 4 + |t₀|) * 5) :=
    mul_le_mul hz1norm hA hAnn (by linarith [habs])
  rw [M0zeta]
  calc ‖Zc z‖ ≤ 1 + ‖z - 1‖ * (‖z‖ * (1 + 1 / z.re)) := Zc_growth hre_pos
    _ ≤ 1 + (19 / 4 + |t₀|) * ((15 / 4 + |t₀|) * 5) := by linarith [hB]
    _ = 1 + 5 * (19 / 4 + |t₀|) * (15 / 4 + |t₀|) := by ring
theorem zeta_neg_re_logDeriv_le {σ γ : ℝ} (h1 : 1 < σ) (h2 : σ ≤ 2) :
    (-logDeriv riemannZeta ((σ : ℂ) + 2 * (γ : ℂ) * I)).re
      ≤ (1 / (((σ : ℂ) + 2 * (γ : ℂ) * I) - 1)).re + 1080 * Real.log (|γ| + 2) := by
  set t₀ : ℝ := 2 * γ with ht₀
  set s : ℂ := (σ : ℂ) + 2 * (γ : ℂ) * I with hs
  set c : ℂ := 2 + (t₀ : ℂ) * I with hc
  have hsceq : s = (σ : ℂ) + (t₀ : ℂ) * I := by rw [hs, ht₀]; push_cast; ring
  have hsre : s.re = σ := by
    rw [hsceq]; simp [Complex.add_re, Complex.mul_re]
  have hσC : (1 : ℝ) < s.re := by rw [hsre]; exact h1
  have hs_ne1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at hσC; norm_num at hσC
  have hζs : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re (le_of_lt hσC)
  have hsplit := neg_logDeriv_zeta_split hs_ne1 hζs
  have hsphere74 : ∀ z ∈ sphere c (7 / 4), ‖Zc z‖ ≤ M0zeta t₀ := by
    intro z hz; rw [mem_sphere, dist_eq_norm] at hz
    exact Zc_sphere_bound t₀ (le_refl _) hz
  have hsphere32 : ∀ z ∈ sphere c (3 / 2), ‖Zc z‖ ≤ M0zeta t₀ := by
    intro z hz; rw [mem_sphere, dist_eq_norm] at hz
    exact Zc_sphere_bound t₀ (by norm_num) hz
  obtain ⟨Z, m, h, hmemb, -, -, -, -, hnum⟩ :=
    entire_norm_logDeriv_sub_sum' Zc_differentiable (one_le_M0zeta t₀) (Zc_center_lower t₀)
      hsphere74 hsphere32
  have hscnorm : ‖s - c‖ ≤ 23 / 20 := by
    have hsub : s - c = ((σ - 2 : ℝ) : ℂ) := by rw [hsceq, hc]; push_cast; ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith : σ - 2 ≤ 0)]
    linarith
  have hZcs : Zc s ≠ 0 := by
    rw [Zc_eq_of_ne hs_ne1]
    exact mul_ne_zero (sub_ne_zero.mpr hs_ne1) hζs
  have hbound := hnum s hscnorm hZcs
  have hdrop : 0 ≤ ∑ ρ ∈ Z, (m ρ : ℝ) * (1 / (s - ρ)).re := by
    refine Finset.sum_nonneg (fun ρ hρ => ?_)
    have hρ0 : Zc ρ = 0 := (hmemb ρ hρ).2
    have hρ1 : ρ ≠ 1 := fun h => by rw [h, Zc_one] at hρ0; exact one_ne_zero hρ0
    have hζρ : riemannZeta ρ = 0 := by
      rw [Zc_eq_of_ne hρ1] at hρ0
      exact (mul_eq_zero.mp hρ0).resolve_left (sub_ne_zero.mpr hρ1)
    have hρre : ρ.re < 1 := by
      by_contra hcn; exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hcn) hζρ
    refine mul_nonneg (by positivity) ?_
    rw [one_div, Complex.inv_re]
    refine div_nonneg ?_ (Complex.normSq_nonneg _)
    rw [Complex.sub_re]; linarith [hσC, hρre]
  have hZcnum : (-logDeriv Zc s).re ≤ 120 * Real.log (4 * M0zeta t₀) := by
    have h := neg_re_logDeriv_le hbound
    linarith [h, hdrop]
  have hlog : 120 * Real.log (4 * M0zeta t₀) ≤ 1080 * Real.log (|γ| + 2) := by
    have := log_4M0zeta_le γ; rw [ht₀]
    linarith only [this]
  rw [hsplit]
  linarith [hZcnum, hlog]
end Salt.SW
end

-- Salt.SW.ZeroFreeReal
section
namespace Salt.SW
open Complex DirichletCharacter Filter Metric
open scoped Topology
lemma conj_apply_eq_of_sq_eq_one {q : ℕ} {χ : DirichletCharacter ℂ q} (hsq : χ ^ 2 = 1)
    (a : ZMod q) : (starRingEnd ℂ) (χ a) = χ a := by
  by_cases hu : IsUnit a
  · have hsq' : χ a ^ 2 = 1 := by
      have h1 : (χ ^ 2) a = 1 := by rw [hsq, MulChar.one_apply hu]
      rw [← h1, MulChar.pow_apply' χ (by norm_num : (2 : ℕ) ≠ 0) a]
    have hfac : (χ a - 1) * (χ a + 1) = 0 := by linear_combination hsq'
    rcases mul_eq_zero.mp hfac with h | h
    · rw [sub_eq_zero.mp h, map_one]
    · rw [eq_neg_of_add_eq_zero_left h]; simp
  · rw [MulChar.map_nonunit χ hu, map_zero]
lemma conj_natCast_cpow (n : ℕ) (s : ℂ) :
    (starRingEnd ℂ) ((n : ℂ) ^ ((starRingEnd ℂ) s)) = (n : ℂ) ^ s := by
  have harg : ((n : ℂ)).arg ≠ Real.pi := by
    rw [Complex.natCast_arg]; exact Ne.symm Real.pi_ne_zero
  rw [Complex.cpow_conj _ _ harg, Complex.conj_conj, map_natCast]
lemma LFunction_conj {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ1 : χ ≠ 1)
    (hsq : χ ^ 2 = 1) (s : ℂ) :
    LFunction χ ((starRingEnd ℂ) s) = (starRingEnd ℂ) (LFunction χ s) := by
  have hLdiff : Differentiable ℂ (LFunction χ) := differentiable_LFunction hχ1
  have hFdiff : Differentiable ℂ
      (fun z => (starRingEnd ℂ) (LFunction χ ((starRingEnd ℂ) z))) := by
    intro z
    have h1 : DifferentiableAt ℂ (LFunction χ) ((starRingEnd ℂ) z) := hLdiff _
    have h2 := h1.conj_conj
    rw [Complex.conj_conj] at h2
    exact h2
  have hser : ∀ z : ℂ, 1 < z.re →
      (starRingEnd ℂ) (LFunction χ ((starRingEnd ℂ) z)) = LFunction χ z := by
    intro z hz
    have hzc : 1 < ((starRingEnd ℂ) z).re := by rwa [Complex.conj_re]
    have hterm : ∀ n : ℕ, (starRingEnd ℂ) (LSeries.term (fun u : ℕ ↦ (χ u : ℂ)) ((starRingEnd ℂ) z) n)
        = LSeries.term (fun u : ℕ ↦ (χ u : ℂ)) z n := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, map_div₀,
          conj_apply_eq_of_sq_eq_one hsq, conj_natCast_cpow]
    rw [LFunction_eq_LSeries χ hzc, LFunction_eq_LSeries χ hz]
    calc (starRingEnd ℂ) (LSeries (fun u : ℕ ↦ (χ u : ℂ)) ((starRingEnd ℂ) z))
        = ∑' n, (starRingEnd ℂ) (LSeries.term (fun u : ℕ ↦ (χ u : ℂ)) ((starRingEnd ℂ) z) n) := by
          rw [show LSeries (fun u : ℕ ↦ (χ u : ℂ)) ((starRingEnd ℂ) z)
              = ∑' n, LSeries.term (fun u : ℕ ↦ (χ u : ℂ)) ((starRingEnd ℂ) z) n from rfl, Complex.conj_tsum]
      _ = ∑' n, LSeries.term (fun u : ℕ ↦ (χ u : ℂ)) z n := tsum_congr hterm
      _ = LSeries (fun u : ℕ ↦ (χ u : ℂ)) z := rfl
  have hana_F : AnalyticOnNhd ℂ
      (fun z => (starRingEnd ℂ) (LFunction χ ((starRingEnd ℂ) z))) Set.univ :=
    hFdiff.differentiableOn.analyticOnNhd isOpen_univ
  have hana_L : AnalyticOnNhd ℂ (LFunction χ) Set.univ :=
    hLdiff.differentiableOn.analyticOnNhd isOpen_univ
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ),
      (starRingEnd ℂ) (LFunction χ ((starRingEnd ℂ) z)) = LFunction χ z := by
    have hopen1 : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2' : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by
      simp only [Set.mem_setOf_eq, Complex.re_ofNat]; norm_num
    have hgt : ∀ᶠ z in 𝓝 (2 : ℂ),
        (starRingEnd ℂ) (LFunction χ ((starRingEnd ℂ) z)) = LFunction χ z := by
      filter_upwards [hopen1.mem_nhds h2'] with z hz
      exact hser z hz
    exact (hgt.filter_mono nhdsWithin_le_nhds).frequently
  have heqOn := hana_F.eqOn_of_preconnected_of_frequently_eq hana_L
    isPreconnected_univ (Set.mem_univ (2 : ℂ)) hfreq
  have hFs : (starRingEnd ℂ) (LFunction χ ((starRingEnd ℂ) s)) = LFunction χ s :=
    heqOn (Set.mem_univ s)
  have hconj := congrArg (starRingEnd ℂ) hFs
  rwa [Complex.conj_conj] at hconj
lemma LFunction_conj_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ1 : χ ≠ 1)
    (hsq : χ ^ 2 = 1) {ρ : ℂ} (hρ : LFunction χ ρ = 0) :
    LFunction χ ((starRingEnd ℂ) ρ) = 0 := by
  rw [LFunction_conj hχ1 hsq ρ, hρ, map_zero]
lemma eulerFactor_one_eq (p : ℕ) :
    eulerFactor (1 : DirichletCharacter ℂ 1) p = fun s : ℂ => 1 - (p : ℂ) ^ (-s) := by
  funext s
  rw [eulerFactor, MulChar.one_apply (isUnit_of_subsingleton _), one_mul]
lemma neg_re_logDeriv_trivChar_complex_le (q : ℕ) [NeZero q] {σ γ : ℝ}
    (h1 : 1 < σ) (h2 : σ ≤ 2) :
    (-logDeriv (LFunction (1 : DirichletCharacter ℂ q)) ((σ : ℂ) + 2 * (γ : ℂ) * I)).re
      ≤ (1 / (((σ : ℂ) + 2 * (γ : ℂ) * I) - 1)).re + 1080 * Real.log (|γ| + 2)
        + Real.log (q : ℝ) := by
  set s : ℂ := (σ : ℂ) + 2 * (γ : ℂ) * I with hs
  have hsre : s.re = σ := by
    rw [hs]; simp [Complex.add_re, Complex.mul_re]
  have hσC : (1 : ℝ) < s.re := by rw [hsre]; exact h1
  have hs1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at hσC; norm_num at hσC
  have hζ0 : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hσC.le
  have hspos : (0 : ℝ) < s.re := by linarith
  have hfac_ne : ∀ p ∈ q.primeFactors, (1 : ℂ) - (p : ℂ) ^ (-s) ≠ 0 := by
    intro p hp
    have h := eulerFactor_ne_zero (1 : DirichletCharacter ℂ 1)
      (Nat.prime_of_mem_primeFactors hp) hspos
    rwa [eulerFactor_one_eq p] at h
  have hfac_diff : ∀ p ∈ q.primeFactors,
      DifferentiableAt ℂ (fun z : ℂ => 1 - (p : ℂ) ^ (-z)) s := by
    intro p hp
    have h := differentiableAt_eulerFactor (1 : DirichletCharacter ℂ 1)
      (Nat.prime_of_mem_primeFactors hp) s
    rwa [eulerFactor_one_eq p] at h
  set P : ℂ → ℂ := fun z => ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-z)) with hPdef
  have hP0 : P s ≠ 0 := Finset.prod_ne_zero_iff.mpr hfac_ne
  have hPdiff : DifferentiableAt ℂ P s := DifferentiableAt.fun_finsetProd hfac_diff
  have hζdiff : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs1
  have hLmul : logDeriv (LFunction (1 : DirichletCharacter ℂ q)) s
      = logDeriv P s + logDeriv riemannZeta s := by
    have hEq : LFunction (1 : DirichletCharacter ℂ q) =ᶠ[𝓝 s]
        fun z => P z * riemannZeta z := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hs1] with z hz
      rw [hPdef]
      exact DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (by simpa using hz)
    have hcong : logDeriv (LFunction (1 : DirichletCharacter ℂ q)) s
        = logDeriv (fun z => P z * riemannZeta z) s := by
      simp only [logDeriv_apply, hEq.deriv_eq, hEq.eq_of_nhds]
    rw [hcong, logDeriv_mul s hP0 hζ0 hPdiff hζdiff]
  have hPsum : logDeriv P s
      = ∑ p ∈ q.primeFactors, logDeriv (fun z : ℂ => 1 - (p : ℂ) ^ (-z)) s := by
    rw [hPdef]
    exact logDeriv_prod hfac_ne hfac_diff
  have hPbound : ‖logDeriv P s‖ ≤ Real.log (q : ℝ) := by
    rw [hPsum]
    calc ‖∑ p ∈ q.primeFactors, logDeriv (fun z : ℂ => 1 - (p : ℂ) ^ (-z)) s‖
        ≤ ∑ p ∈ q.primeFactors, ‖logDeriv (fun z : ℂ => 1 - (p : ℂ) ^ (-z)) s‖ :=
          norm_sum_le _ _
      _ ≤ ∑ p ∈ q.primeFactors, Real.log p := by
          apply Finset.sum_le_sum
          intro p hp
          have h := norm_logDeriv_eulerFactor_le (1 : DirichletCharacter ℂ 1)
            (Nat.prime_of_mem_primeFactors hp) (le_of_lt hσC)
          rwa [eulerFactor_one_eq p] at h
      _ = Real.log (∏ p ∈ q.primeFactors, (p : ℝ)) := by
          rw [Real.log_prod]
          intro p hp
          exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos.ne'
      _ ≤ Real.log (q : ℝ) := by
          apply Real.log_le_log
          · apply Finset.prod_pos
            exact fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
          · rw [← Nat.cast_prod]
            exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q))
              (Nat.prod_primeFactors_dvd q)
  have hζbound : (-logDeriv riemannZeta s).re
      ≤ (1 / (s - 1)).re + 1080 * Real.log (|γ| + 2) := by
    have h := zeta_neg_re_logDeriv_le h1 h2 (γ := γ)
    rw [← hs] at h
    exact h
  have hPre : (-logDeriv P s).re ≤ Real.log (q : ℝ) := by
    have h := (Complex.abs_re_le_norm (logDeriv P s)).trans hPbound
    rw [Complex.neg_re]
    linarith [(abs_le.mp h).1]
  have hsplit : (-logDeriv (LFunction (1 : DirichletCharacter ℂ q)) s).re
      = (-logDeriv riemannZeta s).re + (-logDeriv P s).re := by
    rw [hLmul, neg_add, Complex.add_re, Complex.neg_re, Complex.neg_re]
    ring
  rw [hsplit]
  linarith [hζbound, hPre]
lemma neg_reLogDeriv_le_keep_two {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (hψ : ψ.IsPrimitive) (hf : 2 ≤ q) {ρ : ℂ} (hρ0 : LFunction ψ ρ = 0)
    (hρc0 : LFunction ψ ((starRingEnd ℂ) ρ) = 0)
    (hβge : 3 / 4 ≤ ρ.re) (hβ1 : ρ.re < 1) (hγ0 : ρ.im ≠ 0) (hγ4 : |ρ.im| ≤ 1 / 4)
    {σ : ℝ} (hσ1 : 1 < σ) (hσ2 : σ < 2) :
    (-logDeriv (LFunction ψ) ((σ : ℂ) + (ρ.im : ℂ) * I)).re
      ≤ 120 * Real.log (4 * (5 * (4 + |ρ.im|) * Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ))))
        - 1 / (σ - ρ.re)
        - (σ - ρ.re) / ((σ - ρ.re) ^ 2 + 4 * ρ.im ^ 2) := by
  have hψ1 : ψ ≠ 1 := ne_one_of_isPrimitive ψ hψ hf
  obtain ⟨Z, m, h, hZmem, -, hne_h, hEqOn, -, hnum⟩ :=
    LFunction_norm_logDeriv_sub_sum' ψ hψ hf ρ.im
  set c : ℂ := 2 + (ρ.im : ℂ) * I with hcdef
  set s : ℂ := (σ : ℂ) + (ρ.im : ℂ) * I with hsdef
  have hsc : ‖s - c‖ ≤ 23 / 20 := by
    have hsub : s - c = ((σ - 2 : ℝ) : ℂ) := by rw [hsdef, hcdef]; push_cast; ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith : σ - 2 ≤ 0)]
    linarith
  have hsre : (1 : ℝ) < s.re := by rw [hsdef]; simpa using hσ1
  have hLs : LFunction ψ s ≠ 0 := LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ1) (le_of_lt hsre)
  have hre := neg_re_logDeriv_le (hnum s hsc hLs)
  have hρball : ρ ∈ ball c (3 / 2) := by
    rw [mem_ball, dist_eq_norm]
    have hsub : ρ - c = ((ρ.re - 2 : ℝ) : ℂ) := by
      rw [hcdef]; apply Complex.ext <;>
        simp [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith : ρ.re - 2 ≤ 0)]
    linarith
  have hρcball : (starRingEnd ℂ) ρ ∈ ball c (3 / 2) := by
    rw [mem_ball, dist_eq_norm]
    have hre' : ((starRingEnd ℂ) ρ - c).re = ρ.re - 2 := by
      rw [hcdef]
      simp [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re]
    have him' : ((starRingEnd ℂ) ρ - c).im = -ρ.im - ρ.im := by
      rw [hcdef]
      simp [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.conj_im]
    have hsq' : ‖(starRingEnd ℂ) ρ - c‖ ^ 2 ≤ 29 / 16 := by
      have hns := Complex.normSq_eq_norm_sq ((starRingEnd ℂ) ρ - c)
      rw [Complex.normSq_apply, hre', him'] at hns
      rw [← hns]
      have hγsq : ρ.im * ρ.im ≤ 1 / 16 := by
        have h1 := mul_self_le_mul_self (abs_nonneg ρ.im) hγ4
        rw [abs_mul_abs_self] at h1
        linarith
      nlinarith only [hβge, hβ1, hγsq]
    nlinarith only [hsq']
  obtain ⟨hρZ, hmρ⟩ := mem_zeros_of_factorization hne_h hEqOn hρball hρ0
  obtain ⟨hρcZ, hmρc⟩ := mem_zeros_of_factorization hne_h hEqOn hρcball hρc0
  have hpos : ∀ ρ' ∈ Z, 0 < (s - ρ').re := by
    intro ρ' hρ'
    have hρ'0 : LFunction ψ ρ' = 0 := (hZmem ρ' hρ').2
    have hlt : ρ'.re < 1 := by
      by_contra hc
      exact LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ1) (not_lt.mp hc) hρ'0
    rw [Complex.sub_re]; linarith [hsre]
  have hρne : ρ ≠ (starRingEnd ℂ) ρ := by
    intro heq
    exact hγ0 (Complex.conj_eq_iff_im.mp heq.symm)
  have hσρpos : 0 < σ - ρ.re := by linarith
  have hsρ : s - ρ = ((σ - ρ.re : ℝ) : ℂ) := by
    rw [hsdef]; apply Complex.ext <;>
      simp [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
  have hterm1 : (1 / (s - ρ)).re = 1 / (σ - ρ.re) := by
    rw [hsρ, show (1 : ℂ) / ((σ - ρ.re : ℝ) : ℂ) = (((1 / (σ - ρ.re)) : ℝ) : ℂ) by
      push_cast; ring, Complex.ofReal_re]
  have hterm2 : (1 / (s - (starRingEnd ℂ) ρ)).re
      = (σ - ρ.re) / ((σ - ρ.re) ^ 2 + 4 * ρ.im ^ 2) := by
    have hre2 : (s - (starRingEnd ℂ) ρ).re = σ - ρ.re := by
      rw [hsdef]
      simp [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re]
    have him2 : (s - (starRingEnd ℂ) ρ).im = 2 * ρ.im := by
      rw [hsdef]
      simp [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.conj_im]
      ring
    rw [one_div, Complex.inv_re, Complex.normSq_apply, hre2, him2]
    ring
  have hpairsub : ({ρ, (starRingEnd ℂ) ρ} : Finset ℂ) ⊆ Z := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hρZ
    · rw [Finset.mem_singleton] at hx; subst hx; exact hρcZ
  have hpair_le : ∑ ρ' ∈ ({ρ, (starRingEnd ℂ) ρ} : Finset ℂ), (m ρ' : ℝ) * (1 / (s - ρ')).re
      ≤ ∑ ρ' ∈ Z, (m ρ' : ℝ) * (1 / (s - ρ')).re :=
    Finset.sum_le_sum_of_subset_of_nonneg hpairsub
      (fun x hxZ _ => term_re_nonneg m hpos x hxZ)
  have hpair_eq : ∑ ρ' ∈ ({ρ, (starRingEnd ℂ) ρ} : Finset ℂ), (m ρ' : ℝ) * (1 / (s - ρ')).re
      = (m ρ : ℝ) * (1 / (s - ρ)).re
        + (m ((starRingEnd ℂ) ρ) : ℝ) * (1 / (s - (starRingEnd ℂ) ρ)).re := by
    rw [Finset.sum_insert (by simpa using hρne), Finset.sum_singleton]
  have hv1 : 1 / (σ - ρ.re) ≤ (m ρ : ℝ) * (1 / (s - ρ)).re := by
    have h1 : (1 : ℝ) ≤ (m ρ : ℝ) := by exact_mod_cast hmρ
    have h2 : (0 : ℝ) ≤ 1 / (σ - ρ.re) := by positivity
    rw [hterm1]; nlinarith only [h1, h2, hβ1, hβge]
  have hv2 : (σ - ρ.re) / ((σ - ρ.re) ^ 2 + 4 * ρ.im ^ 2)
      ≤ (m ((starRingEnd ℂ) ρ) : ℝ) * (1 / (s - (starRingEnd ℂ) ρ)).re := by
    have h1 : (1 : ℝ) ≤ (m ((starRingEnd ℂ) ρ) : ℝ) := by exact_mod_cast hmρc
    have hden : (0 : ℝ) < (σ - ρ.re) ^ 2 + 4 * ρ.im ^ 2 := by
      linarith only [pow_pos hσρpos 2, sq_nonneg ρ.im]
    have h2 : (0 : ℝ) ≤ (σ - ρ.re) / ((σ - ρ.re) ^ 2 + 4 * ρ.im ^ 2) :=
      le_of_lt (div_pos hσρpos hden)
    rw [hterm2]; nlinarith only [h1, h2, hβ1, hβge]
  have hlow : 1 / (σ - ρ.re) + (σ - ρ.re) / ((σ - ρ.re) ^ 2 + 4 * ρ.im ^ 2)
      ≤ ∑ ρ' ∈ Z, (m ρ' : ℝ) * (1 / (s - ρ')).re := by
    rw [hpair_eq] at hpair_le
    linarith [hv1, hv2, hpair_le]
  linarith [hre, hlow]
lemma zero_free_extraction2 {θ β A B : ℝ} (hθ : 0 < θ) (hB : 0 < B) (hβ : β < 1)
    (hchain : A / (θ + (1 - β)) ≤ B / θ) :
    (A - B) / B * θ ≤ 1 - β := by
  have hη : 0 < θ + (1 - β) := by linarith
  rw [div_le_div_iff₀ hη hθ] at hchain
  rw [div_mul_eq_mul_div, div_le_iff₀ hB]
  linarith only [hchain]
set_option maxHeartbeats 800000 in
theorem zero_free_region_real_at :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      χ ^ 2 = 1 → χ ≠ 1 → ∀ {ρ : ℂ}, LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re → ρ.im ≠ 0 →
        ρ.re ≤ 1 - 1 / 126848 / Real.log ((q : ℝ) * (|ρ.im| + 2)) := by
  intro q hNe χ hχ hsq hχ1 ρ hzero _hre hγ0
  have hcond : χ.conductor = q := hχ
  have hq2 : 2 ≤ q := by
    have hc1 : χ.conductor ≠ 1 := fun h => hχ1 (eq_one_iff_conductor_eq_one.mpr h)
    rw [hcond] at hc1
    have hqne0 : q ≠ 0 := NeZero.ne q
    omega
  have hqR2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  set Lval : ℝ := Real.log ((q : ℝ) * (|ρ.im| + 2)) with hLdef
  have hQ4 : (4 : ℝ) ≤ (q : ℝ) * (|ρ.im| + 2) := by
    linarith only [hqR2,
        mul_nonneg (show (0 : ℝ) ≤ (q : ℝ) by linarith) (abs_nonneg ρ.im)]
  have hexp4 : Real.exp 1 ≤ 4 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
  have h4 : (1 : ℝ) ≤ Real.log 4 := le_log_of_exp_le hexp4
  have hL1 : (1 : ℝ) ≤ Lval := le_trans h4 (Real.log_le_log (by norm_num) hQ4)
  have hLpos : (0 : ℝ) < Lval := by linarith
  have hβ1 : ρ.re < 1 := by
    by_contra h
    exact LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) (not_lt.mp h) hzero
  rcases le_or_gt ρ.re (3 / 4) with hβle | hβgt
  ·
    have hc0 : (1 / 126848 : ℝ) / Lval ≤ 1 / 126848 := by
      rw [div_le_iff₀ hLpos]; linarith only [hL1]
    linarith [hc0, hβle]
  ·
    set dd : ℝ := 1 / 15856 with hdddef
    have hddpos : (0 : ℝ) < dd := by norm_num
    have hddlt1 : dd < 1 := by rw [hdddef]; norm_num
    set σ : ℝ := 1 + dd / Lval with hσdef
    have hddL : dd / Lval ≤ dd := by rw [div_le_iff₀ hLpos]; nlinarith only [hL1, hddpos]
    have hθpos : 0 < dd / Lval := div_pos hddpos hLpos
    have hσ1 : 1 < σ := by rw [hσdef]; linarith
    have hσ2 : σ < 2 := by rw [hσdef]; linarith [hddL, hddlt1]
    have h341 := three_four_one_logDeriv χ hσ1 ρ.im
    rw [hsq] at h341
    set s1 : ℂ := (σ : ℂ) + (ρ.im : ℂ) * I with hs1def
    set s2 : ℂ := (σ : ℂ) + 2 * (ρ.im : ℂ) * I with hs2def
    have hσ0C : (1 : ℝ) < ((σ : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; exact hσ1
    have hσ1C : (1 : ℝ) < s1.re := by rw [hs1def]; simpa using hσ1
    have hσ2C : (1 : ℝ) < s2.re := by rw [hs2def]; simpa using hσ1
    rw [neg_logDeriv_LSeries_eq (1 : DirichletCharacter ℂ q) hσ0C,
        neg_logDeriv_LSeries_eq χ hσ1C,
        neg_logDeriv_LSeries_eq (1 : DirichletCharacter ℂ q) hσ2C] at h341
    set T0 : ℝ := (-logDeriv (LFunction (1 : DirichletCharacter ℂ q)) ((σ : ℝ) : ℂ)).re
      with hT0def
    set T1 : ℝ := (-logDeriv (LFunction χ) s1).re with hT1def
    set T2 : ℝ := (-logDeriv (LFunction (1 : DirichletCharacter ℂ q)) s2).re with hT2def
    have hA0 : T0 ≤ 1 / (σ - 1) + 1 := by
      have h := neg_logDeriv_LFunction_trivChar_le q hσ1 hσ2.le
      rwa [← hT0def] at h
    have hpole_eval : (1 / (s2 - 1)).re = (σ - 1) / ((σ - 1) ^ 2 + 4 * ρ.im ^ 2) := by
      have hre2 : (s2 - 1).re = σ - 1 := by
        rw [hs2def]
        simp [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
      have him2 : (s2 - 1).im = 2 * ρ.im := by
        rw [hs2def]
        simp [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
      rw [one_div, Complex.inv_re, Complex.normSq_apply, hre2, him2]
      ring
    have hA2 : T2 ≤ (σ - 1) / ((σ - 1) ^ 2 + 4 * ρ.im ^ 2)
        + 1080 * Real.log (|ρ.im| + 2) + Real.log (q : ℝ) := by
      have h := neg_re_logDeriv_trivChar_complex_le q hσ1 hσ2.le (γ := ρ.im)
      rw [← hs2def, hpole_eval] at h
      rwa [← hT2def] at h
    clear_value T0 T1 T2
    have hB1 : 120 * Real.log (4 * (5 * (4 + |ρ.im|) * Real.sqrt (q : ℝ)
        * (1 + Real.log (q : ℝ)))) ≤ 720 * Lval := by
      have := log_four_M0_le (f := q) (q := q) (t := ρ.im) (γ := ρ.im) hq2 le_rfl hq2
        (by linarith [abs_nonneg ρ.im])
      rw [← hLdef] at this; linarith [this]
    have hlogq : Real.log (q : ℝ) ≤ Lval := by
      rw [hLdef]
      apply Real.log_le_log (by linarith)
      linarith only [hθpos, hddL, hQ4,
          mul_nonneg (show (0 : ℝ) ≤ (q : ℝ) by linarith) (abs_nonneg ρ.im)]
    have hlogγ : Real.log (|ρ.im| + 2) ≤ Lval := by
      rw [hLdef]
      apply Real.log_le_log (by positivity)
      nlinarith [abs_nonneg ρ.im, hqR2]
    have hθL : σ - 1 = dd / Lval := by rw [hσdef]; ring
    have hσ1' : (0 : ℝ) < σ - 1 := by linarith
    have hLB : Lval * (σ - 1) = dd := by
      rw [hθL]; field_simp
    have hLdd' : 3964 * Lval = 1 / 4 * (1 / (σ - 1)) := by
      rw [mul_one_div, eq_div_iff (ne_of_gt hσ1')]
      calc 3964 * Lval * (σ - 1) = 3964 * (Lval * (σ - 1)) := by ring
        _ = 3964 * dd := by rw [hLB]
        _ = 1 / 4 := by rw [hdddef]; norm_num
    rcases le_or_gt (σ - 1) |ρ.im| with hcase | hcase
    ·
      have hA1 : T1 ≤ 120 * Real.log (4 * (5 * (4 + |ρ.im|) * Real.sqrt (q : ℝ)
          * (1 + Real.log (q : ℝ)))) - 1 / (σ - ρ.re) := by
        have h := neg_reLogDeriv_le_keep χ hχ hq2 hzero (by linarith : 1 / 2 < ρ.re)
          hβ1 hσ1 hσ2
        rw [← hs1def] at h
        rwa [← hT1def] at h
      have hγsq : (σ - 1) * (σ - 1) ≤ ρ.im * ρ.im := by
        have h1 := mul_self_le_mul_self hσ1'.le hcase
        rwa [abs_mul_abs_self] at h1
      have hpole : (σ - 1) / ((σ - 1) ^ 2 + 4 * ρ.im ^ 2) ≤ 1 / 4 * (1 / (σ - 1)) := by
        have hden : (0 : ℝ) < (σ - 1) ^ 2 + 4 * ρ.im ^ 2 := by
          linarith only [hγsq, pow_pos hσ1' 2]
        rw [mul_one_div, div_le_div_iff₀ hden hσ1']
        linarith only [hden, hγsq]
      have hA2' : T2 ≤ 1 / 4 * (1 / (σ - 1)) + 1080 * Real.log (|ρ.im| + 2)
          + Real.log (q : ℝ) := by
        linarith [hA2, hpole]
      have hstep : 4 * (1 / (σ - ρ.re))
          ≤ 3 * (1 / (σ - 1)) + 1 / 4 * (1 / (σ - 1))
            + (3 + 1080 * Real.log (|ρ.im| + 2) + Real.log (q : ℝ)
              + 4 * (120 * Real.log (4 * (5 * (4 + |ρ.im|) * Real.sqrt (q : ℝ)
                  * (1 + Real.log (q : ℝ)))))) := by
        linarith [h341, hA0, hA1, hA2']
      have hcollapse : (3 : ℝ) + 1080 * Real.log (|ρ.im| + 2) + Real.log (q : ℝ)
          + 4 * (120 * Real.log (4 * (5 * (4 + |ρ.im|) * Real.sqrt (q : ℝ)
              * (1 + Real.log (q : ℝ))))) ≤ 3964 * Lval := by
        linarith [hB1, hlogq, hlogγ, hL1]
      have hchain : 4 * (1 / (σ - ρ.re)) ≤ 7 / 2 * (1 / (σ - 1)) := by
        linarith [hstep, hcollapse, hLdd']
      have hchain' : 4 / (dd / Lval + (1 - ρ.re)) ≤ (7 / 2) / (dd / Lval) := by
        rw [mul_one_div, mul_one_div] at hchain
        have e1 : σ - ρ.re = dd / Lval + (1 - ρ.re) := by rw [hσdef]; ring
        rw [e1, hθL] at hchain
        exact hchain
      have hext := zero_free_extraction2 hθpos (by norm_num : (0:ℝ) < 7 / 2) hβ1 hchain'
      rw [hdddef] at hext
      have hh : (1 / 126848 : ℝ) / Lval ≤ (4 - 7 / 2) / (7 / 2) * (1 / 15856 / Lval) := by
        have heq : (4 - 7 / 2 : ℝ) / (7 / 2) * (1 / 15856 / Lval) = 1 / 110992 / Lval := by
          ring
        rw [heq, div_le_div_iff_of_pos_right hLpos]
        norm_num
      linarith [hext, hh]
    ·
      have hγ4 : |ρ.im| ≤ 1 / 4 := by
        have hddq : σ - 1 ≤ dd := by rw [hθL]; exact hddL
        rw [hdddef] at hddq
        linarith [hcase]
      have hρc0 : LFunction χ ((starRingEnd ℂ) ρ) = 0 := LFunction_conj_zero hχ1 hsq hzero
      have hA1 : T1 ≤ 120 * Real.log (4 * (5 * (4 + |ρ.im|) * Real.sqrt (q : ℝ)
          * (1 + Real.log (q : ℝ)))) - 1 / (σ - ρ.re)
            - (σ - ρ.re) / ((σ - ρ.re) ^ 2 + 4 * ρ.im ^ 2) := by
        have h := neg_reLogDeriv_le_keep_two χ hχ hq2 hzero hρc0 (le_of_lt hβgt) hβ1
          hγ0 hγ4 hσ1 hσ2
        rw [← hs1def] at h
        rwa [← hT1def] at h
      have hηpos : (0 : ℝ) < σ - ρ.re := by linarith
      have hγsq : ρ.im * ρ.im ≤ (σ - 1) * (σ - 1) := by
        have h1 : |ρ.im| * |ρ.im| ≤ (σ - 1) * (σ - 1) :=
          mul_self_le_mul_self (abs_nonneg ρ.im) hcase.le
        rwa [abs_mul_abs_self] at h1
      have hθη : σ - 1 ≤ σ - ρ.re := by linarith
      have hconj_ge : 1 / (5 * (σ - ρ.re))
          ≤ (σ - ρ.re) / ((σ - ρ.re) ^ 2 + 4 * ρ.im ^ 2) := by
        have hden : (0 : ℝ) < (σ - ρ.re) ^ 2 + 4 * ρ.im ^ 2 := by
          linarith only [pow_pos hηpos 2, mul_self_nonneg ρ.im]
        rw [div_le_div_iff₀ (by linarith : (0:ℝ) < 5 * (σ - ρ.re)) hden]
        linarith only [hγsq, mul_self_le_mul_self hσ1'.le hθη]
      have hbridge : (1 : ℝ) / 5 * (1 / (σ - ρ.re)) = 1 / (5 * (σ - ρ.re)) := by
        rw [div_mul_div_comm, one_mul]
      have hpole : (σ - 1) / ((σ - 1) ^ 2 + 4 * ρ.im ^ 2) ≤ 1 / (σ - 1) := by
        have hden : (0 : ℝ) < (σ - 1) ^ 2 + 4 * ρ.im ^ 2 := by
          linarith only [pow_pos hσ1' 2, mul_self_nonneg ρ.im]
        rw [div_le_div_iff₀ hden hσ1']
        linarith only [mul_self_nonneg ρ.im]
      have hA2' : T2 ≤ 1 / (σ - 1) + 1080 * Real.log (|ρ.im| + 2)
          + Real.log (q : ℝ) := by
        linarith [hA2, hpole]
      have hstep : 24 / 5 * (1 / (σ - ρ.re))
          ≤ 4 * (1 / (σ - 1))
            + (3 + 1080 * Real.log (|ρ.im| + 2) + Real.log (q : ℝ)
              + 4 * (120 * Real.log (4 * (5 * (4 + |ρ.im|) * Real.sqrt (q : ℝ)
                  * (1 + Real.log (q : ℝ)))))) := by
        linarith [h341, hA0, hA1, hA2', hconj_ge, hbridge]
      have hcollapse : (3 : ℝ) + 1080 * Real.log (|ρ.im| + 2) + Real.log (q : ℝ)
          + 4 * (120 * Real.log (4 * (5 * (4 + |ρ.im|) * Real.sqrt (q : ℝ)
              * (1 + Real.log (q : ℝ))))) ≤ 3964 * Lval := by
        linarith [hB1, hlogq, hlogγ, hL1]
      have hchain : 24 / 5 * (1 / (σ - ρ.re)) ≤ 17 / 4 * (1 / (σ - 1)) := by
        linarith [hstep, hcollapse, hLdd']
      have hchain' : (24 / 5) / (dd / Lval + (1 - ρ.re)) ≤ (17 / 4) / (dd / Lval) := by
        rw [mul_one_div, mul_one_div] at hchain
        have e1 : σ - ρ.re = dd / Lval + (1 - ρ.re) := by rw [hσdef]; ring
        rw [e1, hθL] at hchain
        exact hchain
      have hext := zero_free_extraction2 hθpos (by norm_num : (0:ℝ) < 17 / 4) hβ1 hchain'
      rw [hdddef] at hext
      have hh : (1 / 126848 : ℝ) / Lval
          ≤ (24 / 5 - 17 / 4) / (17 / 4) * (1 / 15856 / Lval) := by
        have heq : (24 / 5 - 17 / 4 : ℝ) / (17 / 4) * (1 / 15856 / Lval)
            = 11 / 1347760 / Lval := by
          ring
        rw [heq, div_le_div_iff_of_pos_right hLpos]
        norm_num
      linarith [hext, hh]
theorem zero_free_region_real :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      χ ^ 2 = 1 → χ ≠ 1 → ∀ {ρ : ℂ}, LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re → ρ.im ≠ 0 →
        ρ.re ≤ 1 - c₀ / Real.log ((q : ℝ) * (|ρ.im| + 2)) :=
  ⟨1 / 126848, by norm_num, zero_free_region_real_at⟩
theorem zero_free_region_all :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      χ ≠ 1 → ∀ {ρ : ℂ}, LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re → (χ ^ 2 ≠ 1 ∨ ρ.im ≠ 0) →
        ρ.re ≤ 1 - c₀ / Real.log ((q : ℝ) * (|ρ.im| + 2)) := by
  obtain ⟨c₁, hc₁, h₁⟩ := zero_free_region_primitive
  obtain ⟨c₂, hc₂, h₂⟩ := zero_free_region_real
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, ?_⟩
  intro q hNe χ hχ hχ1 ρ hzero hre hor
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
    have := Nat.pos_of_ne_zero (NeZero.ne q)
    exact_mod_cast this
  have hLpos : 0 < Real.log ((q : ℝ) * (|ρ.im| + 2)) := by
    apply Real.log_pos
    nlinarith only [hq1, abs_nonneg ρ.im, (Nat.cast_nonneg _ : 0 ≤ ↑q)]
  by_cases hsq : χ ^ 2 = 1
  · have hγ : ρ.im ≠ 0 := by
      rcases hor with h | h
      · exact absurd hsq h
      · exact h
    have hb := h₂ q χ hχ hsq hχ1 hzero hre hγ
    have hmin : min c₁ c₂ / Real.log ((q : ℝ) * (|ρ.im| + 2))
        ≤ c₂ / Real.log ((q : ℝ) * (|ρ.im| + 2)) := by
      rw [div_le_div_iff_of_pos_right hLpos]
      exact min_le_right c₁ c₂
    linarith [hb, hmin]
  · have hb := h₁ q χ hχ hsq hzero hre
    have hmin : min c₁ c₂ / Real.log ((q : ℝ) * (|ρ.im| + 2))
        ≤ c₁ / Real.log ((q : ℝ) * (|ρ.im| + 2)) := by
      rw [div_le_div_iff_of_pos_right hLpos]
      exact min_le_left c₁ c₂
    linarith [hb, hmin]
theorem zero_free_region_all' :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ {ρ : ℂ}, LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re →
        (χ.primitiveCharacter ^ 2 ≠ 1 ∨ ρ.im ≠ 0) →
        ρ.re ≤ 1 - c₀ / Real.log ((q : ℝ) * (|ρ.im| + 2)) := by
  obtain ⟨c₀, hc₀pos, hc₀⟩ := zero_free_region_all
  refine ⟨c₀, hc₀pos, ?_⟩
  intro q hNe χ hχ1 ρ hzero hre hor
  have hρre_pos : 0 < ρ.re := by linarith
  have hzero1 : LFunction χ.primitiveCharacter ρ = 0 :=
    (LFunction_eq_zero_iff_primitive χ hρre_pos (Or.inl hχ1)).mp hzero
  have hf1 : χ.primitiveCharacter.IsPrimitive := primitiveCharacter_isPrimitive χ
  have hχ1' : χ.primitiveCharacter ≠ 1 := fun h =>
    hχ1 (by rw [← changeLevel_primitiveCharacter χ, h, changeLevel_one])
  have hbound := hc₀ χ.conductor χ.primitiveCharacter hf1 hχ1' hzero1 hre hor
  have hf1q : χ.conductor ≤ q :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) (conductor_dvd_level χ)
  have hf1_1 : 1 ≤ χ.conductor := Nat.pos_of_ne_zero χ.conductor_ne_zero
  set Lf : ℝ := Real.log ((χ.conductor : ℝ) * (|ρ.im| + 2)) with hLfdef
  set Lq : ℝ := Real.log ((q : ℝ) * (|ρ.im| + 2)) with hLqdef
  have hf1R : (1 : ℝ) ≤ (χ.conductor : ℝ) := by exact_mod_cast hf1_1
  have hcondR : (χ.conductor : ℝ) ≤ (q : ℝ) := by exact_mod_cast hf1q
  have hLf_pos : 0 < Lf := by
    rw [hLfdef]; apply Real.log_pos; nlinarith [abs_nonneg ρ.im, hf1R]
  have hLq_pos : 0 < Lq := by
    rw [hLqdef]; apply Real.log_pos; nlinarith [abs_nonneg ρ.im, hf1R, hcondR]
  have hLfq : Lf ≤ Lq := by
    rw [hLfdef, hLqdef]
    apply Real.log_le_log (by nlinarith [abs_nonneg ρ.im, hf1R])
    exact mul_le_mul_of_nonneg_right hcondR (by positivity)
  have hmono : c₀ / Lq ≤ c₀ / Lf := by
    rw [div_le_div_iff₀ hLq_pos hLf_pos]
    exact mul_le_mul_of_nonneg_left hLfq hc₀pos.le
  linarith [hbound, hmono]
end Salt.SW
end

-- Salt.SW.FourFold
section
namespace Salt.SW
open Complex DirichletCharacter ArithmeticFunction
open scoped ComplexOrder ArithmeticFunction ArithmeticFunction.zeta
variable {N : ℕ}
lemma quadratic_apply_mem {χ : DirichletCharacter ℂ N} (hχ : χ ^ 2 = 1) (n : ℕ) :
    χ n = 0 ∨ χ n = 1 ∨ χ n = -1 :=
  MulChar.isQuadratic_iff_sq_eq_one.mpr hχ (n : ZMod N)
theorem fourfold_vonMangoldt_nonneg {χ₁ χ₂ : DirichletCharacter ℂ N}
    (hχ₁ : χ₁ ^ 2 = 1) (hχ₂ : χ₂ ^ 2 = 1) (n : ℕ) :
    0 ≤ Λ n * (1 + (χ₁ n).re + (χ₂ n).re + ((χ₁ * χ₂) n).re) := by
  refine mul_nonneg vonMangoldt_nonneg ?_
  rw [MulChar.mul_apply]
  rcases quadratic_apply_mem hχ₁ n with h1 | h1 | h1 <;>
    rcases quadratic_apply_mem hχ₂ n with h2 | h2 | h2 <;>
    rw [h1, h2] <;> norm_num
noncomputable def fourfoldCoeff (χ₁ χ₂ : DirichletCharacter ℂ N) : ArithmeticFunction ℂ :=
  zetaMul χ₁ * toArithmeticFunction (χ₂ ·) * toArithmeticFunction ((χ₁ * χ₂) ·)
lemma isMultiplicative_fourfoldCoeff (χ₁ χ₂ : DirichletCharacter ℂ N) :
    (fourfoldCoeff χ₁ χ₂).IsMultiplicative :=
  ((isMultiplicative_zetaMul χ₁).mul (isMultiplicative_toArithmeticFunction χ₂)).mul
    (isMultiplicative_toArithmeticFunction (χ₁ * χ₂))
@[simp]
lemma fourfoldCoeff_apply_one (χ₁ χ₂ : DirichletCharacter ℂ N) :
    fourfoldCoeff χ₁ χ₂ 1 = 1 :=
  (isMultiplicative_fourfoldCoeff χ₁ χ₂).map_one
lemma mul_apply_prime_pow {f g : ArithmeticFunction ℂ} {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (f * g) (p ^ k) = ∑ i ∈ Finset.range (k + 1), f (p ^ i) * g (p ^ (k - i)) := by
  rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun d e => f d * g e),
    Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hp.pos]
lemma zetaMul_prime_pow_eq (χ : DirichletCharacter ℂ N) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    zetaMul χ (p ^ k) = ∑ i ∈ Finset.range (k + 1), (χ p) ^ i := by
  rw [zetaMul, coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← χ.apply_eq_toArithmeticFunction_apply (pow_ne_zero i hp.ne_zero), Nat.cast_pow, map_pow]
lemma toArithmeticFunction_prime_pow (χ : DirichletCharacter ℂ N) {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (toArithmeticFunction (χ ·)) (p ^ a) = (χ p) ^ a := by
  rw [← χ.apply_eq_toArithmeticFunction_apply (pow_ne_zero a hp.ne_zero), Nat.cast_pow, map_pow]
lemma h_prime_pow (χ₁ χ₂ : DirichletCharacter ℂ N) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    (toArithmeticFunction (χ₂ ·) * toArithmeticFunction ((χ₁ * χ₂) ·)) (p ^ j)
      = (χ₂ p) ^ j * zetaMul χ₁ (p ^ j) := by
  rw [mul_apply_prime_pow hp]
  have step : ∀ a ∈ Finset.range (j + 1),
      (toArithmeticFunction (χ₂ ·)) (p ^ a) * (toArithmeticFunction ((χ₁ * χ₂) ·)) (p ^ (j - a))
        = (χ₂ p) ^ j * (χ₁ p) ^ (j - a) := by
    intro a ha
    have hle : a + (j - a) = j := Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
    rw [toArithmeticFunction_prime_pow χ₂ hp, toArithmeticFunction_prime_pow (χ₁ * χ₂) hp,
      MulChar.mul_apply, mul_pow,
      show (χ₂ (p : ZMod N)) ^ a * ((χ₁ (p : ZMod N)) ^ (j - a) * (χ₂ (p : ZMod N)) ^ (j - a))
          = (χ₂ (p : ZMod N)) ^ (a + (j - a)) * (χ₁ (p : ZMod N)) ^ (j - a) by ring, hle]
  rw [Finset.sum_congr rfl step, ← Finset.mul_sum, zetaMul_prime_pow_eq χ₁ hp]
  congr 1
  exact Finset.sum_range_reflect (fun a => (χ₁ (p : ZMod N)) ^ a) (j + 1)
lemma fourfoldCoeff_prime_pow (χ₁ χ₂ : DirichletCharacter ℂ N) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    fourfoldCoeff χ₁ χ₂ (p ^ k)
      = ∑ i ∈ Finset.range (k + 1),
          zetaMul χ₁ (p ^ i) * (χ₂ p) ^ (k - i) * zetaMul χ₁ (p ^ (k - i)) := by
  rw [fourfoldCoeff, mul_assoc, mul_apply_prime_pow hp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h_prime_pow χ₁ χ₂ hp, ← mul_assoc]
private lemma neg_one_two_mul (n : ℕ) : (-1 : ℂ) ^ (2 * n) = 1 :=
  Even.neg_one_pow ⟨n, by ring⟩
private noncomputable def Rval (k : ℕ) : ℂ := ∑ i ∈ Finset.range (k + 1), (-1) ^ i * ((i : ℂ) + 1)
private noncomputable def Tval (k : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (k + 1), (-1) ^ i * ((i : ℂ) + 1) * ((k : ℂ) + 1 - (i : ℂ))
private lemma Rval_succ (k : ℕ) : Rval (k + 1) = Rval k + (-1) ^ (k + 1) * ((k : ℂ) + 2) := by
  simp only [Rval]; rw [Finset.sum_range_succ]; push_cast; ring
private lemma Tval_succ (k : ℕ) : Tval (k + 1) = Tval k + Rval (k + 1) := by
  have pt : ∀ i : ℕ, (-1 : ℂ) ^ i * ((i : ℂ) + 1) * (((k + 1 : ℕ) : ℂ) + 1 - (i : ℂ))
      = (-1) ^ i * ((i : ℂ) + 1) * ((k : ℂ) + 1 - (i : ℂ)) + (-1) ^ i * ((i : ℂ) + 1) := by
    intro i; push_cast; ring
  rw [Rval_succ, Tval, Finset.sum_range_succ (n := k + 1),
    Finset.sum_congr rfl (fun i (_ : i ∈ Finset.range (k + 1)) => pt i),
    Finset.sum_add_distrib]
  simp only [Tval, Rval]
  push_cast; ring
private lemma Rval_closed (t : ℕ) :
    Rval (2 * t) = (t : ℂ) + 1 ∧ Rval (2 * t + 1) = -((t : ℂ) + 1) := by
  induction t with
  | zero =>
    refine ⟨?_, ?_⟩ <;> simp only [Rval, Nat.mul_zero, Nat.zero_add] <;>
      rw [Finset.sum_range_succ] <;> simp
  | succ t ih =>
    obtain ⟨_, ih2⟩ := ih
    have heven : Rval (2 * (t + 1)) = ((t : ℂ) + 1) + 1 := by
      rw [show 2 * (t + 1) = (2 * t + 1) + 1 by ring, Rval_succ, ih2,
        show 2 * t + 1 + 1 = 2 * (t + 1) by ring, neg_one_two_mul]
      push_cast; ring
    refine ⟨by rw [heven]; push_cast; ring, ?_⟩
    rw [Rval_succ, heven]
    have : (-1 : ℂ) ^ (2 * (t + 1) + 1) = -1 := by rw [pow_succ, neg_one_two_mul]; ring
    rw [this]; push_cast; ring
private lemma Tval_closed (t : ℕ) : Tval (2 * t) = (t : ℂ) + 1 ∧ Tval (2 * t + 1) = 0 := by
  induction t with
  | zero =>
    refine ⟨?_, ?_⟩ <;> simp only [Tval, Nat.mul_zero, Nat.zero_add] <;>
      rw [Finset.sum_range_succ] <;> simp
  | succ t ih =>
    obtain ⟨_, ih2⟩ := ih
    refine ⟨?_, ?_⟩
    · rw [show 2 * (t + 1) = (2 * t + 1) + 1 by ring, Tval_succ, ih2, zero_add,
        show 2 * t + 1 + 1 = 2 * (t + 1) by ring, (Rval_closed (t + 1)).1]
    · rw [show 2 * (t + 1) + 1 = (2 * (t + 1)) + 1 by ring, Tval_succ,
        show 2 * (t + 1) = (2 * t + 1) + 1 by ring, Tval_succ, ih2, zero_add,
        show 2 * t + 1 + 1 = 2 * (t + 1) by ring, (Rval_closed (t + 1)).1, Rval_succ,
        (Rval_closed (t + 1)).1]
      have : (-1 : ℂ) ^ (2 * (t + 1) + 1) = -1 := by rw [pow_succ, neg_one_two_mul]; ring
      rw [this]; push_cast; ring
private lemma altconv_one (k : ℕ) :
    0 ≤ ∑ i ∈ Finset.range (k + 1),
      ((i : ℂ) + 1) * (-1) ^ (k - i) * ((↑(k - i) : ℂ) + 1) := by
  have hbridge : (∑ i ∈ Finset.range (k + 1),
      ((i : ℂ) + 1) * (-1) ^ (k - i) * ((↑(k - i) : ℂ) + 1)) = Tval k := by
    rw [Tval, ← Finset.sum_range_reflect
      (fun i => (-1 : ℂ) ^ i * ((i : ℂ) + 1) * ((k : ℂ) + 1 - (i : ℂ))) (k + 1)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 : k + 1 - 1 - i = k - i := by omega
    have h2 : (↑(k - i) : ℂ) = (k : ℂ) - (i : ℂ) := by rw [Nat.cast_sub hik]
    rw [h1, h2]; ring
  rw [hbridge]
  rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
  · rw [ht, show t + t = 2 * t by ring, (Tval_closed t).1]
    exact add_nonneg (by exact_mod_cast Nat.zero_le t) zero_le_one
  · rw [ht, (Tval_closed t).2]
lemma altconv_nonneg (W : ℕ → ℂ) (c : ℂ) (hc : c = 0 ∨ c = 1 ∨ c = -1)
    (hW : ∀ i, W i = ∑ r ∈ Finset.range (i + 1), c ^ r) (k : ℕ) :
    0 ≤ ∑ i ∈ Finset.range (k + 1), W i * (-1) ^ (k - i) * W (k - i) := by
  rcases hc with rfl | rfl | rfl
  ·
    have hW1 : ∀ i, W i = 1 := by
      intro i; rw [hW i, Finset.sum_range_succ' _ i]; simp
    simp only [hW1, one_mul, mul_one]
    rw [← Finset.sum_range_reflect (fun i => (-1 : ℂ) ^ (k - i)) (k + 1)]
    have : ∀ i ∈ Finset.range (k + 1), (-1 : ℂ) ^ (k - (k + 1 - 1 - i)) = (-1) ^ i := by
      intro i hi
      have hik : i < k + 1 := Finset.mem_range.mp hi
      have : k - (k + 1 - 1 - i) = i := by omega
      rw [this]
    rw [Finset.sum_congr rfl this, neg_one_geom_sum]
    split_ifs <;> simp
  ·
    have hW1 : ∀ i, W i = (i : ℂ) + 1 := by
      intro i; rw [hW i]; simp [one_pow, Finset.sum_const, Finset.card_range]
    simp only [hW1]
    exact altconv_one k
  ·
    have hWnn : ∀ j, (0 : ℂ) ≤ W j := by
      intro j; rw [hW j, neg_one_geom_sum]; split_ifs <;> simp
    refine Finset.sum_nonneg fun i hi => ?_
    rcases Nat.even_or_odd (k - i) with he | ho
    · rw [he.neg_one_pow, mul_one]
      exact mul_nonneg (hWnn i) (hWnn (k - i))
    · have h0 : W (k - i) = 0 := by rw [hW (k - i), neg_one_geom_sum, if_pos ho.add_one]
      rw [h0]; simp
lemma fourfoldCoeff_prime_pow_nonneg {χ₁ χ₂ : DirichletCharacter ℂ N}
    (hχ₁ : χ₁ ^ 2 = 1) (hχ₂ : χ₂ ^ 2 = 1) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    0 ≤ fourfoldCoeff χ₁ χ₂ (p ^ k) := by
  rw [fourfoldCoeff_prime_pow χ₁ χ₂ hp]
  rcases quadratic_apply_mem hχ₂ p with hb | hb | hb
  · rw [hb]
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (zetaMul_nonneg hχ₁ _) (pow_nonneg (le_refl 0) _))
        (zetaMul_nonneg hχ₁ _)
  · rw [hb]
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (zetaMul_nonneg hχ₁ _) (pow_nonneg zero_le_one _))
        (zetaMul_nonneg hχ₁ _)
  · rw [hb]
    exact altconv_nonneg (fun i => zetaMul χ₁ (p ^ i)) (χ₁ p) (quadratic_apply_mem hχ₁ p)
      (fun i => zetaMul_prime_pow_eq χ₁ hp i) k
theorem fourfoldCoeff_nonneg {χ₁ χ₂ : DirichletCharacter ℂ N}
    (hχ₁ : χ₁ ^ 2 = 1) (hχ₂ : χ₂ ^ 2 = 1) (n : ℕ) :
    0 ≤ fourfoldCoeff χ₁ χ₂ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [(isMultiplicative_fourfoldCoeff χ₁ χ₂).multiplicative_factorization _ hn]
    exact Finset.prod_nonneg fun p hp =>
      fourfoldCoeff_prime_pow_nonneg hχ₁ hχ₂ (Nat.prime_of_mem_primeFactors hp) _
variable [NeZero N]
lemma LSeriesSummable_toArithmeticFunction (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) : LSeriesSummable (toArithmeticFunction (χ ·)) s :=
  (LSeriesSummable_congr _ fun h ↦ (χ.apply_eq_toArithmeticFunction_apply h).symm).mpr <|
    ZMod.LSeriesSummable_of_one_lt_re χ hs
lemma LSeries_toArithmeticFunction_eq (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    LSeries (toArithmeticFunction (χ ·)) s = LFunction χ s := by
  rw [χ.LFunction_eq_LSeries hs]
  exact LSeries_congr (fun h ↦ (χ.apply_eq_toArithmeticFunction_apply h).symm) s
lemma LSeriesSummable_fourfoldCoeff (χ₁ χ₂ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fourfoldCoeff χ₁ χ₂) s :=
  ArithmeticFunction.LSeriesSummable_mul
    (ArithmeticFunction.LSeriesSummable_mul (LSeriesSummable_zetaMul χ₁ hs)
      (LSeriesSummable_toArithmeticFunction χ₂ hs))
    (LSeriesSummable_toArithmeticFunction (χ₁ * χ₂) hs)
lemma LSeries_zetaMul_eq (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    LSeries (zetaMul χ) s = riemannZeta s * LFunction χ s := by
  rw [zetaMul, ← coe_mul, LSeries_convolution']
  · rw [LSeries_toArithmeticFunction_eq χ hs]
    congr 1
    rw [← LSeries_zeta_eq_riemannZeta hs]
    exact LSeries_congr (fun _ ↦ natCoe_apply) s
  · exact LSeriesSummable_zeta_iff.mpr hs
  · exact LSeriesSummable_toArithmeticFunction χ hs
theorem LSeries_fourfoldCoeff_eq (χ₁ χ₂ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fourfoldCoeff χ₁ χ₂) s
      = riemannZeta s * LFunction χ₁ s * LFunction χ₂ s * LFunction (χ₁ * χ₂) s := by
  have h12 := LSeriesSummable_toArithmeticFunction (χ₁ * χ₂) hs
  have h2 := LSeriesSummable_toArithmeticFunction χ₂ hs
  have hz := LSeriesSummable_zetaMul χ₁ hs
  rw [fourfoldCoeff,
    ArithmeticFunction.LSeries_mul' (ArithmeticFunction.LSeriesSummable_mul hz h2) h12,
    ArithmeticFunction.LSeries_mul' hz h2,
    LSeries_zetaMul_eq χ₁ hs, LSeries_toArithmeticFunction_eq χ₂ hs,
    LSeries_toArithmeticFunction_eq (χ₁ * χ₂) hs]
lemma changeLevel_quadratic {q m : ℕ} (hm : q ∣ m) {χ : DirichletCharacter ℂ q}
    (hχ : χ ^ 2 = 1) : (changeLevel (R := ℂ) hm χ) ^ 2 = 1 := by
  rw [← map_pow, hχ, map_one]
end Salt.SW
end

-- Salt.SW.Siegel
section
namespace Salt.SW
open Complex DirichletCharacter ArithmeticFunction
open scoped ComplexOrder
theorem LFunction_pos_of_one_lt {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ^ 2 = 1) {x : ℝ} (hx : 1 < x) : 0 < LFunction χ (x : ℂ) := by
  have hxC : (1 : ℝ) < ((x : ℂ)).re := by rw [Complex.ofReal_re]; exact hx
  have habsc : LSeries.abscissaOfAbsConv (⇑(zetaMul χ)) < (x : EReal) := by
    refine lt_of_le_of_lt
      (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
        (x := 1) (fun y hy => LSeriesSummable_zetaMul χ (by rwa [Complex.ofReal_re]))) ?_
    exact_mod_cast hx
  have hP : (0 : ℂ) < LSeries (⇑(zetaMul χ)) (x : ℂ) := by
    refine ArithmeticFunction.LSeries_positive (fun n => zetaMul_nonneg hχ n) ?_ habsc
    rw [(isMultiplicative_zetaMul χ).map_one]; exact zero_lt_one
  rw [LSeries_zetaMul_eq χ hxC] at hP
  have hZ : (0 : ℂ) < riemannZeta (x : ℂ) := riemannZeta_pos_of_one_lt hx
  obtain ⟨hZre, hZim⟩ := Complex.pos_iff.mp hZ
  obtain ⟨hPre, hPim⟩ := Complex.pos_iff.mp hP
  set Lv : ℂ := LFunction χ (x : ℂ) with hLv
  have hPre' : (riemannZeta (x : ℂ)).re * Lv.re = (riemannZeta (x : ℂ) * Lv).re := by
    rw [Complex.mul_re, ← hZim]; ring
  have hPim' : (riemannZeta (x : ℂ)).re * Lv.im = (riemannZeta (x : ℂ) * Lv).im := by
    rw [Complex.mul_im, ← hZim]; ring
  refine Complex.pos_iff.mpr ⟨?_, ?_⟩
  · have hkey : 0 < (riemannZeta (x : ℂ)).re * Lv.re := by rw [hPre']; exact hPre
    exact (mul_pos_iff_of_pos_left hZre).mp hkey
  · have hkey : (riemannZeta (x : ℂ)).re * Lv.im = 0 := by rw [hPim']; exact hPim.symm
    exact ((mul_eq_zero.mp hkey).resolve_left (ne_of_gt hZre)).symm
theorem LFunction_apply_one_pos {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ1 : χ ≠ 1) (hsq : χ ^ 2 = 1) : 0 < LFunction χ 1 := by
  set L1 : ℂ := LFunction χ 1 with hL1
  have hreal : L1.im = 0 := by
    have h := LFunction_conj hχ1 hsq 1
    rw [map_one] at h
    exact (Complex.conj_eq_iff_im.mp h.symm)
  have hne : L1 ≠ 0 := LFunction_apply_one_ne_zero hχ1
  have hcont : Continuous (fun σ : ℝ => (LFunction χ (σ : ℂ)).re) :=
    Complex.continuous_re.comp ((differentiable_LFunction hχ1).continuous.comp
      Complex.continuous_ofReal)
  have hge : 0 ≤ (LFunction χ (1 : ℂ)).re := by
    have hcwa : ContinuousWithinAt (fun σ : ℝ => (LFunction χ (σ : ℂ)).re) (Set.Ioi 1) 1 :=
      (hcont.continuousAt).continuousWithinAt
    have hev : ∀ᶠ σ : ℝ in nhdsWithin (1 : ℝ) (Set.Ioi 1), 0 ≤ (LFunction χ (σ : ℂ)).re :=
      Filter.eventually_of_mem self_mem_nhdsWithin
        (fun σ hσ => le_of_lt (Complex.pos_iff.mp (LFunction_pos_of_one_lt hsq hσ)).1)
    have h := ge_of_tendsto hcwa hev
    simpa using h
  have hre_pos : 0 < L1.re := by
    rcases lt_or_eq_of_le hge with h | h
    · rw [hL1]; exact h
    · exfalso; apply hne; rw [hL1] at *; exact Complex.ext h.symm hreal
  exact Complex.pos_iff.mpr ⟨hre_pos, hreal.symm⟩
theorem fourfold_pos_of_one_lt {N : ℕ} [NeZero N] (χ₁ χ₂ : DirichletCharacter ℂ N)
    (hχ₁ : χ₁ ^ 2 = 1) (hχ₂ : χ₂ ^ 2 = 1) {x : ℝ} (hx : 1 < x) :
    0 < LSeries (fourfoldCoeff χ₁ χ₂) (x : ℂ) := by
  have habsc : LSeries.abscissaOfAbsConv (⇑(fourfoldCoeff χ₁ χ₂)) < (x : EReal) := by
    refine lt_of_le_of_lt
      (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
        (x := 1) (fun y hy => LSeriesSummable_fourfoldCoeff χ₁ χ₂ (by rwa [Complex.ofReal_re]))) ?_
    exact_mod_cast hx
  refine ArithmeticFunction.LSeries_positive (fun n => fourfoldCoeff_nonneg hχ₁ hχ₂ n) ?_ habsc
  rw [fourfoldCoeff_apply_one]; exact zero_lt_one
theorem lambda_pos {N : ℕ} [NeZero N] {χ₁ χ₂ : DirichletCharacter ℂ N}
    (hsq1 : χ₁ ^ 2 = 1) (hsq2 : χ₂ ^ 2 = 1) (hχ₁1 : χ₁ ≠ 1) (hχ₂1 : χ₂ ≠ 1)
    (hprod : χ₁ * χ₂ ≠ 1) :
    0 < LFunction χ₁ 1 * LFunction χ₂ 1 * LFunction (χ₁ * χ₂) 1 := by
  have hsqp : (χ₁ * χ₂) ^ 2 = 1 := by rw [mul_pow, hsq1, hsq2, mul_one]
  have h1 : 0 < LFunction χ₁ 1 := LFunction_apply_one_pos hχ₁1 hsq1
  have h2 : 0 < LFunction χ₂ 1 := LFunction_apply_one_pos hχ₂1 hsq2
  have h3 : 0 < LFunction (χ₁ * χ₂) 1 := LFunction_apply_one_pos hprod hsqp
  exact mul_pos (mul_pos h1 h2) h3
open scoped ComplexOrder in
def EstermannPositivity : Prop :=
  ∀ (f : ℂ → ℂ) (r : ℕ → ℂ) (M : ℝ), 1 ≤ M → Differentiable ℂ f →
    (∀ z ∈ Metric.ball (2 : ℂ) (3 / 2), ‖f z‖ ≤ M) →
    (0 ≤ r) → r 1 = 1 → LSeries.abscissaOfAbsConv r < 2 →
    (∀ s : ℂ, 1 < s.re → riemannZeta s * f s = LSeries r s) →
    ∀ {σ : ℝ}, (19 / 20 : ℝ) ≤ σ → σ < 1 → (0 : ℂ) ≤ f (σ : ℂ) →
      (1 - σ) / 4 * M ^ (-(3 * (1 - σ))) ≤ (f 1).re
theorem estermann_fourfold (hEst : EstermannPositivity) {N : ℕ} [NeZero N]
    (χ₁ χ₂ : DirichletCharacter ℂ N) (hsq1 : χ₁ ^ 2 = 1) (hsq2 : χ₂ ^ 2 = 1)
    (h1 : χ₁ ≠ 1) (h2 : χ₂ ≠ 1) (hp : χ₁ * χ₂ ≠ 1)
    {M : ℝ} (hM : 1 ≤ M)
    (hMbnd : ∀ z ∈ Metric.ball (2 : ℂ) (3 / 2),
      ‖LFunction χ₁ z * LFunction χ₂ z * LFunction (χ₁ * χ₂) z‖ ≤ M)
    {σ : ℝ} (hσlo : (19 / 20 : ℝ) ≤ σ) (hσhi : σ < 1) (hzero : LFunction χ₁ (σ : ℂ) = 0) :
    (1 - σ) / 4 * M ^ (-(3 * (1 - σ))) ≤
      (LFunction χ₁ 1 * LFunction χ₂ 1 * LFunction (χ₁ * χ₂) 1).re := by
  set f : ℂ → ℂ := fun s => LFunction χ₁ s * LFunction χ₂ s * LFunction (χ₁ * χ₂) s with hf
  have hfdiff : Differentiable ℂ f :=
    ((differentiable_LFunction h1).mul (differentiable_LFunction h2)).mul
      (differentiable_LFunction hp)
  have hr0 : (0 : ℕ → ℂ) ≤ ⇑(fourfoldCoeff χ₁ χ₂) := fun n => fourfoldCoeff_nonneg hsq1 hsq2 n
  have hr1 : (fourfoldCoeff χ₁ χ₂) 1 = 1 := fourfoldCoeff_apply_one χ₁ χ₂
  have hident : ∀ s : ℂ, 1 < s.re →
      riemannZeta s * f s = LSeries (⇑(fourfoldCoeff χ₁ χ₂)) s := by
    intro s hs
    rw [hf, LSeries_fourfoldCoeff_eq χ₁ χ₂ hs]; ring
  have hfσ : (0 : ℂ) ≤ f (σ : ℂ) := by
    have : f (σ : ℂ) = 0 := by simp only [hf, hzero, zero_mul]
    rw [this]
  have habsc : LSeries.abscissaOfAbsConv (⇑(fourfoldCoeff χ₁ χ₂)) < 2 := by
    refine lt_of_le_of_lt
      (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
        (x := 1) (fun y hy => LSeriesSummable_fourfoldCoeff χ₁ χ₂ (by rwa [Complex.ofReal_re]))) ?_
    have h12 : ((1 : ℝ) : EReal) < ((2 : ℝ) : EReal) := by exact_mod_cast (one_lt_two : (1 : ℝ) < 2)
    simpa using h12
  exact hEst f (⇑(fourfoldCoeff χ₁ χ₂)) M hM hfdiff hMbnd hr0 hr1 habsc hident hσlo hσhi hfσ
theorem siegel_dichotomy (ε : ℝ) :
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 →
      ∀ {β : ℝ}, LFunction χ β = 0 → ¬ (1 - ε ≤ β ∧ β < 1))
    ∨
    (∃ (q₁ : ℕ) (_ : NeZero q₁) (χ₁ : DirichletCharacter ℂ q₁) (β₁ : ℝ),
      χ₁.IsPrimitive ∧ χ₁ ^ 2 = 1 ∧ χ₁ ≠ 1 ∧ LFunction χ₁ β₁ = 0 ∧ 1 - ε ≤ β₁ ∧ β₁ < 1) := by
  rcases em (∃ (q₁ : ℕ) (_ : NeZero q₁) (χ₁ : DirichletCharacter ℂ q₁) (β₁ : ℝ),
      χ₁.IsPrimitive ∧ χ₁ ^ 2 = 1 ∧ χ₁ ≠ 1 ∧ LFunction χ₁ β₁ = 0 ∧ 1 - ε ≤ β₁ ∧ β₁ < 1) with h | h
  · exact Or.inr h
  · refine Or.inl ?_
    intro q _ χ hprim hsq hne β hzero ⟨hw1, hw2⟩
    exact h ⟨q, ‹NeZero q›, χ, β, hprim, hsq, hne, hzero, hw1, hw2⟩
theorem siegel_L_one_extract {N : ℕ} [NeZero N] {χ₁ χ₂ : DirichletCharacter ℂ N}
    (hsq1 : χ₁ ^ 2 = 1) (hsq2 : χ₂ ^ 2 = 1) (h1 : χ₁ ≠ 1) (h2 : χ₂ ≠ 1) (hp : χ₁ * χ₂ ≠ 1)
    {A B₁ B₂ : ℝ} (hA : A ≤ (LFunction χ₁ 1 * LFunction χ₂ 1 * LFunction (χ₁ * χ₂) 1).re)
    (hB₁ : (LFunction χ₁ 1).re ≤ B₁) (hB₂ : (LFunction (χ₁ * χ₂) 1).re ≤ B₂)
    (hB₁pos : 0 < B₁) (hB₂pos : 0 < B₂) :
    A / (B₁ * B₂) ≤ (LFunction χ₂ 1).re := by
  have hsqp : (χ₁ * χ₂) ^ 2 = 1 := by rw [mul_pow, hsq1, hsq2, mul_one]
  obtain ⟨r1, i1⟩ := Complex.pos_iff.mp (LFunction_apply_one_pos h1 hsq1)
  obtain ⟨r2, i2⟩ := Complex.pos_iff.mp (LFunction_apply_one_pos h2 hsq2)
  obtain ⟨r3, i3⟩ := Complex.pos_iff.mp (LFunction_apply_one_pos hp hsqp)
  set a : ℝ := (LFunction χ₁ 1).re
  set b : ℝ := (LFunction χ₂ 1).re
  set c : ℝ := (LFunction (χ₁ * χ₂) 1).re
  have hab_im : (LFunction χ₁ 1 * LFunction χ₂ 1).im = 0 := by
    rw [Complex.mul_im, ← i1, ← i2]; ring
  have hab_re : (LFunction χ₁ 1 * LFunction χ₂ 1).re = a * b := by
    rw [Complex.mul_re, ← i1]; ring
  have hre : (LFunction χ₁ 1 * LFunction χ₂ 1 * LFunction (χ₁ * χ₂) 1).re = a * b * c := by
    rw [Complex.mul_re, hab_re, hab_im, ← i3]; ring
  rw [hre] at hA
  rw [div_le_iff₀ (mul_pos hB₁pos hB₂pos)]
  have step : a * b * c ≤ b * (B₁ * B₂) := by
    have hac : a * c ≤ B₁ * B₂ := mul_le_mul hB₁ hB₂ r3.le hB₁pos.le
    calc a * b * c = b * (a * c) := by ring
      _ ≤ b * (B₁ * B₂) := mul_le_mul_of_nonneg_left hac r2.le
  linarith [hA, step]
theorem goldfeld_L_one_lower (hEst : EstermannPositivity) {N : ℕ} [NeZero N]
    (χ₁ χ₂ : DirichletCharacter ℂ N) (hsq1 : χ₁ ^ 2 = 1) (hsq2 : χ₂ ^ 2 = 1)
    (h1 : χ₁ ≠ 1) (h2 : χ₂ ≠ 1) (hp : χ₁ * χ₂ ≠ 1)
    {M : ℝ} (hM : 1 ≤ M)
    (hMbnd : ∀ z ∈ Metric.ball (2 : ℂ) (3 / 2),
      ‖LFunction χ₁ z * LFunction χ₂ z * LFunction (χ₁ * χ₂) z‖ ≤ M)
    {B₁ B₂ : ℝ} (hB₁ : (LFunction χ₁ 1).re ≤ B₁) (hB₂ : (LFunction (χ₁ * χ₂) 1).re ≤ B₂)
    (hB₁pos : 0 < B₁) (hB₂pos : 0 < B₂)
    {σ : ℝ} (hσlo : (19 / 20 : ℝ) ≤ σ) (hσhi : σ < 1) (hzero : LFunction χ₁ (σ : ℂ) = 0) :
    (1 - σ) / 4 * M ^ (-(3 * (1 - σ))) / (B₁ * B₂) ≤ (LFunction χ₂ 1).re :=
  siegel_L_one_extract hsq1 hsq2 h1 h2 hp
    (estermann_fourfold hEst χ₁ χ₂ hsq1 hsq2 h1 h2 hp hM hMbnd hσlo hσhi hzero)
    hB₁ hB₂ hB₁pos hB₂pos
theorem siegel_zero_free_of_exceptional_case
    (hHard : ∀ ε : ℝ, 0 < ε →
      (∃ (q₁ : ℕ) (_ : NeZero q₁) (χ₁ : DirichletCharacter ℂ q₁) (β₁ : ℝ),
        χ₁.IsPrimitive ∧ χ₁ ^ 2 = 1 ∧ χ₁ ≠ 1 ∧ LFunction χ₁ β₁ = 0 ∧ 1 - ε ≤ β₁ ∧ β₁ < 1) →
      ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 →
        ∀ {β : ℝ}, LFunction χ β = 0 → β < 1 → β ≤ 1 - C / (q : ℝ) ^ ε) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 →
      ∀ {β : ℝ}, LFunction χ β = 0 → β < 1 → β ≤ 1 - C / (q : ℝ) ^ ε := by
  intro ε hε
  rcases siegel_dichotomy ε with hno | hyes
  ·
    refine ⟨ε, hε, ?_⟩
    intro q _ χ hprim hsq hne β hzero hβ1
    have hnot := hno q χ hprim hsq hne hzero
    have hβlt : β < 1 - ε := by
      by_contra hc; exact hnot ⟨not_lt.mp hc, hβ1⟩
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
    have hqε : (1 : ℝ) ≤ (q : ℝ) ^ ε := Real.one_le_rpow hq1 hε.le
    have hle : ε / (q : ℝ) ^ ε ≤ ε := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [hqε, hε.le]
    linarith [hβlt, hle]
  · exact hHard ε hε hyes
end Salt.SW
end

-- Salt.SW.Estermann
section
open scoped BigOperators ComplexOrder
namespace Salt.SW
set_option maxHeartbeats 1200000 in
theorem landau_truncation {a : ℕ → ℝ} {L B M y : ℝ}
    (ha : ∀ k, 0 ≤ a k) (ha0 : 1 ≤ a 0)
    (hy1 : 1 < y) (hy2 : y ≤ 21 / 20)
    (hM : 1 ≤ M) (hBlo : 2 ≤ B) (hBM : B ≤ 29 / 2 * M)
    (hcauchy : ∀ k, |a k - L| ≤ B * (2 / 3) ^ k)
    (hle : ∑' k, (a k - L) * y ^ k ≤ L / (y - 1)) :
    (y - 1) / 4 * M ^ (-(3 * (y - 1))) ≤ L := by
  set q : ℝ := 2 * y / 3 with hq
  have hy0 : (0:ℝ) < y := by linarith
  have hδ : (0:ℝ) ≤ y - 1 := by linarith
  have hδ2 : y - 1 ≤ 1 / 20 := by linarith
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hqle : q ≤ 7 / 10 := by rw [hq]; linarith
  have hq1 : q < 1 := by linarith
  have hBpos : 0 < B := by linarith
  have hMpos : (0:ℝ) < M := by linarith
  set term : ℕ → ℝ := fun k => (a k - L) * y ^ k with hterm
  have hcomp : ∀ k, |term k| ≤ B * q ^ k := by
    intro k
    simp only [hterm]
    have hyk : (0:ℝ) ≤ y ^ k := by positivity
    calc |(a k - L) * y ^ k| = |a k - L| * y ^ k := by rw [abs_mul, abs_of_nonneg hyk]
      _ ≤ B * (2/3) ^ k * y ^ k := mul_le_mul_of_nonneg_right (hcauchy k) hyk
      _ = B * q ^ k := by rw [hq, show (2*y/3:ℝ) = 2/3*y from by ring, mul_pow]; ring
  have hgeom : Summable (fun k => B * q ^ k) := (summable_geometric_of_lt_one hq0 hq1).mul_left B
  have hsummable : Summable term :=
    Summable.of_norm_bounded hgeom (fun k => by rw [Real.norm_eq_abs]; exact hcomp k)
  set c7 : ℝ := Real.log (10 / 7) with hc7def
  have hc7 : 0 < c7 := by rw [hc7def]; exact Real.log_pos (by norm_num)
  set L₀ : ℝ := Real.log (40 * B / 3) / c7 with hL₀
  have h40Bpos : (0:ℝ) < 40 * B / 3 := by positivity
  have hL₀0 : 0 ≤ L₀ := by
    rw [hL₀]; apply div_nonneg _ hc7.le
    apply Real.log_nonneg; rw [le_div_iff₀ (by norm_num : (0:ℝ) < 3)]; nlinarith [hBlo]
  set K : ℕ := ⌈L₀⌉₊ with hK
  have hK_ge : L₀ ≤ (K : ℝ) := Nat.le_ceil L₀
  have hK_lt : (K : ℝ) < L₀ + 1 := Nat.ceil_lt_add_one hL₀0
  have hK1 : 1 ≤ K := by
    rw [hK]; apply Nat.one_le_ceil_iff.mpr
    rw [hL₀]; apply div_pos _ hc7
    apply Real.log_pos; rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 3)]; nlinarith [hBlo]
  have ha_fact : 1 ≤ 3 * c7 := by
    have h3 : (3:ℝ) * c7 = Real.log ((10/7:ℝ)^3) := by rw [hc7def, Real.log_pow]; push_cast; ring
    rw [h3, Real.le_log_iff_exp_le (by norm_num)]
    calc Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
      _ ≤ (10/7:ℝ)^3 := by norm_num
  have hc_fact : 1 ≤ Real.log 3 := by
    exact_mod_cast Salt.Tactic.nat_le_log_of_pow_le 1 (by norm_num) (by norm_num)
  have hb_fact : Real.log (580 / 3) ≤ 19 * c7 := by
    have h19 : (19:ℝ) * c7 = Real.log ((10/7:ℝ)^19) := by
      rw [hc7def, Real.log_pow]; push_cast; ring
    rw [h19]; apply Real.log_le_log (by norm_num); norm_num
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM
  have hlogy : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy0
  have hlog40 : Real.log (40 * B / 3) ≤ Real.log (580 / 3) + Real.log M := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    apply Real.log_le_log h40Bpos
    rw [show (580 / 3 * M : ℝ) = 580 * M / 3 from by ring,
        div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 3)]
    nlinarith [hBM]
  have hE : L₀ ≤ 19 + 3 * Real.log M := by
    have hnum : Real.log (40 * B / 3) ≤ 19 * c7 + Real.log M := by linarith [hlog40, hb_fact]
    have hmm : Real.log M ≤ 3 * (Real.log M * c7) := by
      nlinarith [mul_nonneg hlogM (by linarith [ha_fact] : (0:ℝ) ≤ 3 * c7 - 1)]
    rw [hL₀, div_le_iff₀ hc7,
        show (19 + 3 * Real.log M) * c7 = 19 * c7 + 3 * (Real.log M * c7) from by ring]
    linarith [hnum, hmm]
  have hcrux : Real.log y * (K : ℝ) ≤ Real.log 3 + 3 * (y - 1) * Real.log M := by
    have hK0 : 0 ≤ (K : ℝ) := Nat.cast_nonneg K
    have h1 : Real.log y * (K : ℝ) ≤ (y - 1) * (K : ℝ) := mul_le_mul_of_nonneg_right hlogy hK0
    have h2 : (y - 1) * (K : ℝ) ≤ (y - 1) * (L₀ + 1) :=
      mul_le_mul_of_nonneg_left (le_of_lt hK_lt) hδ
    have h3 : (y - 1) * (L₀ + 1) ≤ (y - 1) * (20 + 3 * Real.log M) :=
      mul_le_mul_of_nonneg_left (by linarith [hE]) hδ
    have h5 : 20 * (y - 1) ≤ Real.log 3 := by nlinarith [hδ2, hc_fact]
    calc Real.log y * (K:ℝ) ≤ (y - 1) * (20 + 3 * Real.log M) := le_trans h1 (le_trans h2 h3)
      _ = 20 * (y - 1) + 3 * (y - 1) * Real.log M := by ring
      _ ≤ Real.log 3 + 3 * (y - 1) * Real.log M := by linarith [h5]
  have hyK_le : y ^ K ≤ 3 * M ^ (3 * (y - 1)) := by
    have e1 : (y:ℝ) ^ K = Real.exp (Real.log y * (K:ℝ)) := by
      rw [← Real.rpow_natCast y K, Real.rpow_def_of_pos hy0]
    have e2 : Real.exp (Real.log 3 + 3 * (y - 1) * Real.log M) = (3:ℝ) * M ^ (3 * (y - 1)) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 3), Real.rpow_def_of_pos hMpos,
          show 3 * (y - 1) * Real.log M = Real.log M * (3 * (y - 1)) from by ring]
    rw [e1, ← e2]; exact Real.exp_le_exp.mpr hcrux
  have hsummable_shift : Summable (fun i => term (i + K)) := (summable_nat_add_iff K).mpr hsummable
  have hgeom_shift : Summable (fun i => B * q ^ (i + K)) := (summable_nat_add_iff K).mpr hgeom
  have hbnd_shift : ∀ i, |term (i + K)| ≤ B * q ^ (i + K) := fun i => hcomp (i + K)
  have htail_abs : |∑' i, term (i + K)| ≤ B * q ^ K / (1 - q) := by
    have hnormbnd : |∑' i, term (i + K)| ≤ ∑' i, |term (i + K)| := by
      have h := norm_tsum_le_tsum_norm (f := fun i => term (i+K))
                  (by simpa only [Real.norm_eq_abs] using hsummable_shift.abs)
      simpa only [Real.norm_eq_abs] using h
    calc |∑' i, term (i + K)| ≤ ∑' i, |term (i + K)| := hnormbnd
      _ ≤ ∑' i, B * q ^ (i + K) := hsummable_shift.abs.tsum_le_tsum hbnd_shift hgeom_shift
      _ = B * q ^ K * ∑' i, q ^ i := by
          rw [← tsum_mul_left]; apply tsum_congr; intro i; rw [pow_add]; ring
      _ = B * q ^ K / (1 - q) := by rw [tsum_geometric_of_lt_one hq0 hq1]; ring
  have htail_le : B * q ^ K / (1 - q) ≤ 1 / 4 := by
    have hqK : q ^ K ≤ (7/10:ℝ) ^ K := pow_le_pow_left₀ hq0 hqle K
    have hkey : 40 * B / 3 ≤ (10/7:ℝ) ^ K := by
      have h1 : (10/7:ℝ) ^ (L₀:ℝ) ≤ (10/7:ℝ) ^ (K:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hK_ge
      have h2 : (10/7:ℝ) ^ (L₀:ℝ) = 40 * B / 3 := by
        rw [Real.rpow_def_of_pos (by norm_num),
            show Real.log (10/7) * L₀ = Real.log (40*B/3) from by rw [hL₀, hc7def]; field_simp]
        exact Real.exp_log h40Bpos
      rw [Real.rpow_natCast] at h1; linarith [h1, h2.le, h2.ge]
    have h710K : (7/10:ℝ) ^ K ≤ 3/(40*B) := by
      rw [show (7/10:ℝ)^K = ((10/7:ℝ)^K)⁻¹ from by rw [← inv_pow]; norm_num,
          show (3/(40*B):ℝ) = (40*B/3)⁻¹ from by rw [inv_div]]
      exact inv_anti₀ (by positivity) hkey
    have hinv : (1-q)⁻¹ ≤ 10/3 := by
      rw [show (10/3:ℝ) = (3/10)⁻¹ from by norm_num]
      exact inv_anti₀ (by norm_num) (by linarith [hqle])
    have hBqK : (0:ℝ) ≤ B * q^K := by positivity
    have hB0 : B ≠ 0 := ne_of_gt hBpos
    calc B * q ^ K / (1 - q)
        = B * q^K * (1-q)⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ B * q^K * (10/3) := mul_le_mul_of_nonneg_left hinv hBqK
      _ ≤ B * (7/10:ℝ)^K * (10/3) := by
          apply mul_le_mul_of_nonneg_right _ (by norm_num)
          exact mul_le_mul_of_nonneg_left hqK hBpos.le
      _ ≤ B * (3/(40*B)) * (10/3) := by
          apply mul_le_mul_of_nonneg_right _ (by norm_num)
          exact mul_le_mul_of_nonneg_left h710K hBpos.le
      _ = 1/4 := by field_simp; ring
  have htail_ge : -(1/4:ℝ) ≤ ∑' i, term (i + K) := (abs_le.mp (htail_abs.trans htail_le)).1
  set G : ℝ := ∑ k ∈ Finset.range K, y ^ k with hG
  have hhead_eq : ∑ k ∈ Finset.range K, term k
      = (∑ k ∈ Finset.range K, a k * y ^ k) - L * G := by
    rw [hG, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k _; simp only [hterm]; ring
  have hayk_ge : 1 ≤ ∑ k ∈ Finset.range K, a k * y ^ k := by
    have hmem : (0:ℕ) ∈ Finset.range K := Finset.mem_range.mpr hK1
    have hnn : ∀ k ∈ Finset.range K, 0 ≤ a k * y ^ k := fun k _ => mul_nonneg (ha k) (by positivity)
    have hsingle := Finset.single_le_sum hnn hmem
    simp only [pow_zero, mul_one] at hsingle; linarith [ha0, hsingle]
  have hhead_ge : 1 - L * G ≤ ∑ k ∈ Finset.range K, term k := by
    rw [hhead_eq]; linarith [hayk_ge]
  have hsplit := hsummable.sum_add_tsum_nat_add K
  have hden' : (0:ℝ) < y - 1 := by linarith
  have hGval : G + 1/(y-1) = y^K/(y-1) := by
    rw [hG, geom_sum_eq (by linarith : y ≠ 1) K]; ring
  have hSle : (∑ k ∈ Finset.range K, term k) + (∑' i, term (i + K)) ≤ L/(y-1) := by
    rw [hsplit]; exact hle
  have hcombine : (3:ℝ)/4 ≤ L * G + L / (y - 1) := by
    linarith [hhead_ge, htail_ge, hSle]
  have hcombine2 : (3:ℝ)/4 ≤ L * (y^K/(y-1)) := by
    have heq : L * (y^K/(y-1)) = L * G + L/(y-1) := by rw [← hGval]; ring
    rw [heq]; exact hcombine
  have hyKpos : (0:ℝ) < y^K := by positivity
  have hLyK : (3/4)*(y-1) ≤ L * y^K := by
    have h := hcombine2
    rw [show L * (y^K/(y-1)) = (L*y^K)/(y-1) from by ring] at h
    rwa [le_div_iff₀ hden'] at h
  have hLlb : (3/4)*(y-1)/y^K ≤ L := by rw [div_le_iff₀ hyKpos]; linarith [hLyK]
  have hL0 : 0 ≤ L := le_trans (div_nonneg (mul_nonneg (by norm_num) hδ) hyKpos.le) hLlb
  rw [Real.rpow_neg hMpos.le]
  have hPpos : (0:ℝ) < M^(3*(y-1)) := Real.rpow_pos_of_pos hMpos _
  rw [show (y-1)/4 * (M^(3*(y-1)))⁻¹ = ((y-1)/4)/(M^(3*(y-1))) from by ring,
      div_le_iff₀ hPpos]
  have hprod : 0 ≤ L * (3 * M^(3*(y-1)) - y^K) := mul_nonneg hL0 (by linarith [hyK_le])
  nlinarith [hLyK, hprod]
theorem estermannPositivity_core (f : ℂ → ℂ) {M : ℝ} (hM : 1 ≤ M) {σ : ℝ}
    (hσlo : (19 / 20 : ℝ) ≤ σ) (hσhi : σ < 1) (hfσ : (0 : ℂ) ≤ f (σ : ℂ))
    (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) (ha0 : 1 ≤ a 0)
    (B : ℝ) (hBlo : 2 ≤ B) (hBM : B ≤ 29 / 2 * M)
    (hcauchy : ∀ k, |a k - (f 1).re| ≤ B * (2 / 3) ^ k)
    (hζneg : riemannZeta (σ : ℂ) ≤ 0)
    (hseries : ∑' k, (a k - (f 1).re) * (2 - σ) ^ k
        = (riemannZeta (σ : ℂ) * f (σ : ℂ)).re + (f 1).re / (1 - σ)) :
    (1 - σ) / 4 * M ^ (-(3 * (1 - σ))) ≤ (f 1).re := by
  set L : ℝ := (f 1).re with hLdef
  have hFnonpos : (riemannZeta (σ : ℂ) * f (σ : ℂ)).re ≤ 0 := by
    obtain ⟨hζre, hζim⟩ := Complex.le_def.mp hζneg
    obtain ⟨hfre, _⟩ := Complex.le_def.mp hfσ
    simp only [Complex.zero_re, Complex.zero_im] at hζre hζim hfre
    rw [Complex.mul_re, hζim]
    nlinarith [mul_nonneg hfre (neg_nonneg.mpr hζre)]
  have hle : ∑' k, (a k - L) * ((2 : ℝ) - σ) ^ k ≤ L / (((2 : ℝ) - σ) - 1) := by
    rw [show ((2 : ℝ) - σ) - 1 = 1 - σ from by ring, hseries]
    linarith [hFnonpos]
  have hmain := landau_truncation (a := a) (L := L) (B := B) (M := M) (y := 2 - σ)
    ha ha0 (by linarith : (1 : ℝ) < 2 - σ) (by linarith : (2 : ℝ) - σ ≤ 21 / 20)
    hM hBlo hBM hcauchy hle
  rwa [show (2 : ℝ) - σ - 1 = 1 - σ from by ring] at hmain
def EstermannInterface : Prop :=
  ∀ (f : ℂ → ℂ) (r : ℕ → ℂ) (M : ℝ), 1 ≤ M → Differentiable ℂ f →
    (∀ z ∈ Metric.ball (2 : ℂ) (3 / 2), ‖f z‖ ≤ M) →
    (0 ≤ r) → r 1 = 1 → LSeries.abscissaOfAbsConv r < 2 →
    (∀ s : ℂ, 1 < s.re → riemannZeta s * f s = LSeries r s) →
    ∀ {σ : ℝ}, (19 / 20 : ℝ) ≤ σ → σ < 1 → (0 : ℂ) ≤ f (σ : ℂ) →
      ∃ (a : ℕ → ℝ) (B : ℝ), (∀ k, 0 ≤ a k) ∧ 1 ≤ a 0 ∧ 2 ≤ B ∧ B ≤ 29 / 2 * M ∧
        (∀ k, |a k - (f 1).re| ≤ B * (2 / 3) ^ k) ∧ riemannZeta (σ : ℂ) ≤ 0 ∧
        ∑' k, (a k - (f 1).re) * (2 - σ) ^ k
          = (riemannZeta (σ : ℂ) * f (σ : ℂ)).re + (f 1).re / (1 - σ)
theorem estermannPositivity_of_interface (H : EstermannInterface) : EstermannPositivity := by
  intro f r M hM hf hfM hr0 hr1 habsc hζf σ hσlo hσhi hfσ
  obtain ⟨a, B, ha, ha0, hBlo, hBM, hcauchy, hζneg, hseries⟩ :=
    H f r M hM hf hfM hr0 hr1 habsc hζf (σ := σ) hσlo hσhi hfσ
  exact estermannPositivity_core f hM hσlo hσhi hfσ a ha ha0 B hBlo hBM hcauchy hζneg hseries
end Salt.SW
end

-- Salt.SW.EstermannInterface
section
open scoped BigOperators ComplexOrder Nat
open Complex
namespace Salt.SW
theorem no_estermann_data_for_zero {a : ℕ → ℝ} {B σ : ℝ}
    (hσ1 : 1 < 2 - σ) (hσ2 : 2 - σ ≤ 21 / 20)
    (ha : ∀ k, 0 ≤ a k) (ha0 : 1 ≤ a 0)
    (hcauchy : ∀ k, |a k| ≤ B * (2 / 3) ^ k)
    (hid : ∑' k, a k * (2 - σ) ^ k = 0) : False := by
  set y : ℝ := 2 - σ with hy
  have hy0 : 0 < y := by linarith
  set q : ℝ := 2 * y / 3 with hq
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hq1 : q < 1 := by rw [hq]; linarith [hσ2]
  have hBpos : 0 < B := by
    have := hcauchy 0; simp only [pow_zero, mul_one] at this
    have h0 : 0 ≤ |a 0| := abs_nonneg _
    have : 1 ≤ |a 0| := by rw [abs_of_nonneg (ha 0)]; exact ha0
    linarith [this, hcauchy 0]
  have hbound : ∀ k, a k * y ^ k ≤ B * q ^ k := by
    intro k
    have hyk : (0 : ℝ) ≤ y ^ k := by positivity
    calc a k * y ^ k ≤ |a k| * y ^ k := mul_le_mul_of_nonneg_right (le_abs_self (a k)) hyk
      _ ≤ B * (2 / 3) ^ k * y ^ k := mul_le_mul_of_nonneg_right (hcauchy k) hyk
      _ = B * q ^ k := by rw [hq, show (2 * y / 3 : ℝ) = 2 / 3 * y from by ring, mul_pow]; ring
  have hgeom : Summable (fun k => B * q ^ k) := (summable_geometric_of_lt_one hq0 hq1).mul_left B
  have hterm_nn : ∀ k, 0 ≤ a k * y ^ k := fun k => mul_nonneg (ha k) (by positivity)
  have hsummable : Summable (fun k => a k * y ^ k) :=
    Summable.of_nonneg_of_le hterm_nn hbound hgeom
  have hge : 1 ≤ ∑' k, a k * y ^ k := by
    calc (1 : ℝ) ≤ a 0 * y ^ 0 := by rw [pow_zero, mul_one]; exact ha0
      _ ≤ ∑' k, a k * y ^ k := hsummable.le_tsum 0 (fun i _ => hterm_nn i)
  rw [hid] at hge
  linarith
lemma dTerm_im (σ : ℝ) {m : ℕ} (hm : 1 ≤ m) : (dTerm (σ : ℂ) m).im = 0 := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hcoe : dTerm (σ : ℂ) m
      = (((∫ u in (m : ℝ)..(m : ℝ) + 1, ((m : ℝ) ^ (-σ) - u ^ (-σ))) : ℝ) : ℂ) := by
    rw [dTerm, ← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le (by linarith)] at hu
    have hu0 : (0 : ℝ) < u := lt_of_lt_of_le (by linarith) (Set.mem_Icc.mp hu).1
    change (m : ℂ) ^ (-(σ : ℂ)) - (u : ℂ) ^ (-(σ : ℂ))
        = (((m : ℝ) ^ (-σ) - u ^ (-σ) : ℝ) : ℂ)
    rw [Complex.ofReal_sub, Complex.ofReal_cpow (by linarith : (0 : ℝ) ≤ (m : ℝ)) (-σ),
        Complex.ofReal_cpow hu0.le (-σ), Complex.ofReal_neg, Complex.ofReal_natCast]
  rw [hcoe, Complex.ofReal_im]
theorem zeta_nonpos {σ : ℝ} (h1 : (19 : ℝ) / 20 ≤ σ) (h2 : σ < 1) :
    riemannZeta (σ : ℂ) ≤ 0 := by
  have hσ0 : (0 : ℝ) < σ := by linarith
  have hσC : 0 < ((σ : ℂ)).re := by rw [Complex.ofReal_re]; exact hσ0
  set R : ℂ := ∑' n : ℕ, dTerm (σ : ℂ) (n + 1) with hR
  have hZc : Zc (σ : ℂ) = 1 + ((σ : ℂ) - 1) * R := Zc_eq_series (σ : ℂ) hσC
  have hRim : R.im = 0 := by
    have hhs := (dTerm_summable_shift (σ : ℂ) hσC).hasSum
    have heq : (fun n : ℕ => (dTerm (σ : ℂ) (n + 1)).im) = fun _ => (0 : ℝ) :=
      funext (fun n => dTerm_im σ (Nat.le_add_left 1 n))
    have hz : HasSum (fun n : ℕ => (dTerm (σ : ℂ) (n + 1)).im) 0 := by rw [heq]; exact hasSum_zero
    exact (Complex.hasSum_im hhs).unique hz
  have hnorm : ‖((σ : ℂ) - 1) * R‖ ≤ 1 / 10 := by
    rw [norm_mul]
    have hR_le : ‖R‖ ≤ σ + 1 := by
      have hbase := norm_R_le (σ : ℂ) hσC
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσ0, Complex.ofReal_re] at hbase
      calc ‖R‖ ≤ σ * (1 + 1 / σ) := hbase
        _ = σ + 1 := by rw [mul_add, mul_one, mul_one_div, div_self (ne_of_gt hσ0)]
    have hσ1_norm : ‖(σ : ℂ) - 1‖ = 1 - σ := by
      have hrw : (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [hrw, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith : σ - 1 < 0)]; ring
    rw [hσ1_norm]
    nlinarith only [h1, h2, mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - σ)
        (by linarith [hR_le] : (0 : ℝ) ≤ σ + 1 - ‖R‖)]
  have hZcpos : 0 < (Zc (σ : ℂ)).re := by
    rw [hZc, Complex.add_re, Complex.one_re]
    have hh := abs_le.mp (le_trans (Complex.abs_re_le_norm (((σ : ℂ) - 1) * R)) hnorm)
    linarith [hh.1]
  have hZcim : (Zc (σ : ℂ)).im = 0 := by
    rw [hZc, Complex.add_im, Complex.one_im, zero_add, Complex.mul_im]
    have h1' : ((σ : ℂ) - 1).im = 0 := by
      rw [Complex.sub_im, Complex.ofReal_im, Complex.one_im]; ring
    rw [h1', hRim]; ring
  have hσne : (σ : ℂ) ≠ 1 := by
    intro h; rw [Complex.ext_iff, Complex.ofReal_re, Complex.one_re] at h; linarith [h.1]
  have hZceq : Zc (σ : ℂ) = ((σ : ℂ) - 1) * riemannZeta (σ : ℂ) := Zc_eq_of_ne hσne
  have hd : ((σ : ℂ) - 1).re = σ - 1 := by rw [Complex.sub_re, Complex.ofReal_re, Complex.one_re]
  have hd' : ((σ : ℂ) - 1).im = 0 := by rw [Complex.sub_im, Complex.ofReal_im, Complex.one_im]; ring
  have hre_eq : (Zc (σ : ℂ)).re = (σ - 1) * (riemannZeta (σ : ℂ)).re := by
    rw [hZceq, Complex.mul_re, hd, hd']; ring
  have him_eq : (Zc (σ : ℂ)).im = (σ - 1) * (riemannZeta (σ : ℂ)).im := by
    rw [hZceq, Complex.mul_im, hd, hd']; ring
  have hζim : (riemannZeta (σ : ℂ)).im = 0 := by
    have hz : (σ - 1) * (riemannZeta (σ : ℂ)).im = 0 := by rw [← him_eq]; exact hZcim
    exact (mul_eq_zero.mp hz).resolve_left (ne_of_lt (by linarith : σ - 1 < 0))
  have hζre : (riemannZeta (σ : ℂ)).re < 0 := by
    have hpos : 0 < (σ - 1) * (riemannZeta (σ : ℂ)).re := hre_eq ▸ hZcpos
    by_contra hc
    have hc' : 0 ≤ (riemannZeta (σ : ℂ)).re := not_lt.mp hc
    linarith only [hre_eq, hZcpos, mul_nonpos_of_nonpos_of_nonneg (by linarith : σ - 1 ≤ 0) hc']
  refine Complex.le_def.mpr ⟨?_, ?_⟩
  · rw [Complex.zero_re]; linarith [hζre]
  · rw [Complex.zero_im]; exact hζim
private lemma iteratedDeriv_pole (k : ℕ) :
    iteratedDeriv k (fun s : ℂ => (s - 1)⁻¹) 2 = (-1) ^ k * (k ! : ℂ) := by
  have key : ∀ n, Set.EqOn (iteratedDeriv n (fun s : ℂ => (s - 1)⁻¹))
      (fun s => (-1) ^ n * (n ! : ℂ) * ((s - 1)⁻¹) ^ (n + 1)) {s : ℂ | s ≠ 1} := by
    intro n
    induction n with
    | zero => intro s _; simp
    | succ m ih =>
      intro s hs
      have hsne : (s : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hs
      have hmem : {s : ℂ | s ≠ 1} ∈ nhds s := isOpen_ne.mem_nhds hs
      rw [iteratedDeriv_succ]
      have hcongr : deriv (iteratedDeriv m (fun s : ℂ => (s - 1)⁻¹)) s
          = deriv (fun s => (-1) ^ m * (m ! : ℂ) * ((s - 1)⁻¹) ^ (m + 1)) s := by
        apply Filter.EventuallyEq.deriv_eq
        filter_upwards [hmem] with t ht using ih ht
      rw [hcongr]
      have h1 : HasDerivAt (fun t : ℂ => t - 1) 1 s := (hasDerivAt_id s).sub_const 1
      have hp : HasDerivAt (fun t : ℂ => (t - 1)⁻¹) (-1 / (s - 1) ^ 2) s := h1.inv hsne
      have hfull := (hp.pow (m + 1)).const_mul ((-1 : ℂ) ^ m * (m ! : ℂ))
      simp only [Pi.pow_apply] at hfull
      rw [hfull.deriv, Nat.factorial_succ]
      have hexp : m + 1 - 1 = m := by omega
      rw [hexp]
      have hinv2 : (-1 / (((s : ℂ) - 1)) ^ 2) = -(((s - 1)⁻¹) ^ 2) := by
        rw [inv_pow]; ring
      rw [hinv2]; push_cast; ring
  have hmem2 : (2 : ℂ) ∈ {s : ℂ | s ≠ 1} := by norm_num
  have h2 := key k hmem2
  rw [h2]; norm_num
def EstermannInterface' : Prop :=
  ∀ (f : ℂ → ℂ) (r : ℕ → ℂ) (M : ℝ), 1 ≤ M → Differentiable ℂ f →
    (∀ z ∈ Metric.ball (2 : ℂ) (3 / 2), ‖f z‖ ≤ M) →
    (0 ≤ r) → r 1 = 1 → LSeries.abscissaOfAbsConv r < 2 →
    (∀ s : ℂ, 1 < s.re → riemannZeta s * f s = LSeries r s) →
    ∀ {σ : ℝ}, (19 / 20 : ℝ) ≤ σ → σ < 1 → (0 : ℂ) ≤ f (σ : ℂ) →
      ∃ (a : ℕ → ℝ) (B : ℝ), (∀ k, 0 ≤ a k) ∧ 1 ≤ a 0 ∧ 2 ≤ B ∧ B ≤ 29 / 2 * M ∧
        (∀ k, |a k - (f 1).re| ≤ B * (2 / 3) ^ k) ∧ riemannZeta (σ : ℂ) ≤ 0 ∧
        ∑' k, (a k - (f 1).re) * (2 - σ) ^ k
          = (riemannZeta (σ : ℂ) * f (σ : ℂ)).re + (f 1).re / (1 - σ)
theorem estermannInterface' : EstermannInterface' := by
  intro f r M hM hf hfM hr0 hr1 habsc hζf σ hσlo hσhi hfσ
  have hζneg : riemannZeta (σ : ℂ) ≤ 0 := zeta_nonpos hσlo hσhi
  set F : ℂ → ℂ := fun s => riemannZeta s * f s with hFdef
  set g : ℂ → ℂ := fun s => Zc s * f s - f 1 with hgdef
  set ψ : ℂ → ℂ := dslope g 1 with hψdef
  have hg1 : g 1 = 0 := by rw [hgdef]; simp [Zc_one]
  have hgdiff : Differentiable ℂ g := (Zc_differentiable.mul hf).sub_const (f 1)
  have hψdiff : Differentiable ℂ ψ :=
    differentiableOn_univ.mp
      ((differentiableOn_dslope (c := (1 : ℂ)) Filter.univ_mem).mpr hgdiff.differentiableOn)
  have hψ_eq : ∀ {s : ℂ}, s ≠ 1 → ψ s = F s - f 1 * (s - 1)⁻¹ := by
    intro s hs
    have hs1 : (s : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hs
    rw [hψdef, dslope_of_ne g hs, slope_def_field, hg1, sub_zero]
    simp only [hgdef, hFdef]
    rw [Zc_eq_of_ne hs]
    field_simp
  set c : ℕ → ℂ := fun k => iteratedDeriv k ψ 2 / (k ! : ℂ) with hcdef
  set a : ℕ → ℝ := fun k => (-1) ^ k * (c k).re + (f 1).re with hadef
  have hσne : (σ : ℂ) ≠ 1 := by
    intro h; rw [Complex.ext_iff, Complex.ofReal_re, Complex.one_re] at h; linarith [h.1]
  have hζana : AnalyticAt ℂ riemannZeta 2 := by
    have hdon : DifferentiableOn ℂ riemannZeta {s : ℂ | s ≠ 1} :=
      fun z hz => (differentiableAt_riemannZeta hz).differentiableWithinAt
    exact hdon.analyticOnNhd isOpen_ne 2 (by norm_num)
  have hfana : AnalyticAt ℂ f 2 :=
    (hf.differentiableOn.analyticOnNhd isOpen_univ) 2 (Set.mem_univ _)
  have hFcd : ∀ k : ℕ, ContDiffAt ℂ k F 2 := fun k => (hζana.contDiffAt).mul hfana.contDiffAt
  have hinvcd : ∀ k : ℕ, ContDiffAt ℂ k (fun s : ℂ => (s - 1)⁻¹) 2 := by
    intro k
    have h1 : ContDiffAt ℂ k (fun s : ℂ => s - 1) 2 := contDiffAt_id.sub contDiffAt_const
    exact h1.inv (by norm_num)
  have hhcd : ∀ k : ℕ, ContDiffAt ℂ k (fun s : ℂ => f 1 * (s - 1)⁻¹) 2 :=
    fun k => contDiffAt_const.mul (hinvcd k)
  have hbridge : ∀ k, iteratedDeriv k ψ 2 = iteratedDeriv k F 2 - f 1 * ((-1) ^ k * (k ! : ℂ)) := by
    intro k
    have hev : ψ =ᶠ[nhds (2 : ℂ)] (fun s => F s - f 1 * (s - 1)⁻¹) := by
      filter_upwards [isOpen_ne.mem_nhds (show (2 : ℂ) ≠ 1 by norm_num)] with s hs
      exact hψ_eq hs
    rw [Filter.EventuallyEq.iteratedDeriv_eq k hev, iteratedDeriv_fun_sub (hFcd k) (hhcd k),
        iteratedDeriv_const_mul_field (f 1) (fun s => (s - 1)⁻¹)]
    rw [iteratedDeriv_pole k]
  have hFLS : ∀ k, iteratedDeriv k F 2 = iteratedDeriv k (LSeries r) 2 := by
    intro k
    have hev : F =ᶠ[nhds (2 : ℂ)] LSeries r := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (1 : ℝ) < (2 : ℂ).re by rw [Complex.re_ofNat]; norm_num)] with s hs
      exact hζf s hs
    exact Filter.EventuallyEq.iteratedDeriv_eq k hev
  have hak : ∀ k, a k = ((-1 : ℂ) ^ k * iteratedDeriv k (LSeries r) 2 / (k ! : ℂ)).re := by
    intro k
    have hkf : (k ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have hneg1 : (-1 : ℂ) ^ k = (((-1 : ℝ) ^ k : ℝ) : ℂ) := by push_cast; ring
    have hsq : (-1 : ℝ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
    have hck : c k = iteratedDeriv k (LSeries r) 2 / (k ! : ℂ) - (-1) ^ k * f 1 := by
      simp only [hcdef]; rw [hbridge k, hFLS k]; field_simp
    simp only [hadef]
    rw [hck, Complex.sub_re, hneg1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, mul_div_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    linear_combination (-(f 1).re) * hsq
  have habsc2 : LSeries.abscissaOfAbsConv r < ((2 : ℝ) : EReal) := by exact_mod_cast habsc
  have hnonneg : ∀ k, 0 ≤ a k := by
    intro k
    have hD : (0 : ℂ) ≤ (-1) ^ k * iteratedDeriv k (LSeries r) 2 := by
      have h := LSeries.iteratedDeriv_alternating hr0 habsc2 k
      rwa [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num] at h
    obtain ⟨hwre, hwim⟩ := Complex.le_def.mp hD
    simp only [Complex.zero_re, Complex.zero_im] at hwre hwim
    have hkinv : (k ! : ℂ)⁻¹ = (((k ! : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [Complex.ofReal_inv, Complex.ofReal_natCast]
    rw [hak k, div_eq_mul_inv, hkinv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
    exact mul_nonneg hwre (by positivity)
  have ha0 : 1 ≤ a 0 := by
    have hs : LSeriesSummable r 2 := by
      apply LSeriesSummable_of_abscissaOfAbsConv_lt_re
      rw [Complex.re_ofNat]; exact_mod_cast habsc
    have hnn : ∀ n, 0 ≤ (LSeries.term r 2 n).re := by
      intro n
      have h := LSeries.term_nonneg (hr0 n) (2 : ℝ)
      rw [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num] at h
      simpa using (Complex.le_def.mp h).1
    have hsum_re : Summable (fun n => (LSeries.term r 2 n).re) :=
      (Complex.hasSum_re hs.hasSum).summable
    have h1term : (LSeries.term r 2 1).re = 1 := by
      rw [LSeries.term_of_ne_zero one_ne_zero, hr1]; simp
    have hle : 1 ≤ (LSeries r 2).re := by
      have hval : (LSeries r 2).re = ∑' n, (LSeries.term r 2 n).re :=
        (Complex.hasSum_re hs.hasSum).tsum_eq.symm
      rw [hval, ← h1term]
      exact hsum_re.le_tsum 1 (fun j _ => hnn j)
    have h00 : a 0 = (LSeries r 2).re := by
      rw [hak 0]; simp [iteratedDeriv_zero]
    rw [h00]; exact hle
  have hf1M : ‖f 1‖ ≤ M := hfM 1 (by
    rw [Metric.mem_ball, Complex.dist_eq, show (1 : ℂ) - 2 = -1 by ring, norm_neg, norm_one]
    norm_num)
  have hfcb : ∀ z ∈ Metric.closedBall (2 : ℂ) (3 / 2), ‖f z‖ ≤ M := by
    have hcl : IsClosed {z : ℂ | ‖f z‖ ≤ M} := isClosed_le hf.continuous.norm continuous_const
    have hsub : Metric.closedBall (2 : ℂ) (3 / 2) ⊆ {z | ‖f z‖ ≤ M} := by
      rw [← closure_ball (2 : ℂ) (by norm_num : (3 / 2 : ℝ) ≠ 0)]
      exact closure_minimal hfM hcl
    exact hsub
  have hn2 : ‖(2 : ℂ)‖ = 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real]; norm_num
  have hψ_sphere : ∀ z ∈ Metric.sphere (2 : ℂ) (3 / 2), ‖ψ z‖ ≤ 29 / 2 * M := by
    intro z hz
    rw [Metric.mem_sphere, Complex.dist_eq] at hz
    have hz1lo : (1 : ℝ) / 2 ≤ ‖z - 1‖ := by
      have h := norm_sub_norm_le (z - 2) (-1 : ℂ)
      rw [show (z - 2) - (-1) = z - 1 by ring, norm_neg, norm_one, hz] at h
      linarith
    have hzne1 : z ≠ 1 := by
      intro h; rw [h] at hz1lo; simp only [sub_self, norm_zero] at hz1lo; linarith
    have hRe : (1 : ℝ) / 2 ≤ z.re := by
      have h := Complex.abs_re_le_norm (z - 2)
      rw [Complex.sub_re, Complex.re_ofNat, hz] at h
      have := abs_le.mp h; linarith [this.1]
    have hRePos : 0 < z.re := by linarith
    have hzn : ‖z‖ ≤ 7 / 2 := by
      calc ‖z‖ = ‖(z - 2) + 2‖ := by ring_nf
        _ ≤ ‖z - 2‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
        _ = 3 / 2 + 2 := by rw [hz, hn2]
        _ = 7 / 2 := by norm_num
    have hfz : ‖f z‖ ≤ M := hfcb z (by
      rw [Metric.mem_closedBall, Complex.dist_eq]; exact le_of_eq hz)
    have hzne1' : (z : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hzne1
    have hd : (0 : ℝ) < ‖z - 1‖ := by linarith
    have hinv2 : ‖z - 1‖⁻¹ ≤ 2 := by
      have := inv_anti₀ (show (0 : ℝ) < 1 / 2 by norm_num) hz1lo
      rwa [show ((1 : ℝ) / 2)⁻¹ = 2 by norm_num] at this
    have hzre2 : 1 / z.re ≤ 2 := by rw [div_le_iff₀ hRePos]; linarith
    have hζz : riemannZeta z = Zc z * (z - 1)⁻¹ := by
      rw [Zc_eq_of_ne hzne1, mul_comm ((z : ℂ) - 1), mul_assoc, mul_inv_cancel₀ hzne1', mul_one]
    have hζznorm : ‖riemannZeta z‖ ≤ 25 / 2 := by
      rw [hζz, norm_mul, norm_inv]
      have hZcz := Zc_growth hRePos
      have e2 : (1 + ‖z - 1‖ * (‖z‖ * (1 + 1 / z.re))) * ‖z - 1‖⁻¹
          = ‖z - 1‖⁻¹ + ‖z‖ * (1 + 1 / z.re) := by field_simp
      have e3 : ‖z‖ * (1 + 1 / z.re) ≤ 21 / 2 := by
        have h1z : (0 : ℝ) ≤ 1 / z.re := by positivity
        calc ‖z‖ * (1 + 1 / z.re) ≤ (7 / 2) * (1 + 2) :=
              mul_le_mul hzn (by linarith) (by linarith) (by norm_num)
          _ = 21 / 2 := by norm_num
      calc ‖Zc z‖ * ‖z - 1‖⁻¹ ≤ (1 + ‖z - 1‖ * (‖z‖ * (1 + 1 / z.re))) * ‖z - 1‖⁻¹ :=
            mul_le_mul_of_nonneg_right hZcz (by positivity)
        _ = ‖z - 1‖⁻¹ + ‖z‖ * (1 + 1 / z.re) := e2
        _ ≤ 2 + 21 / 2 := by linarith
        _ = 25 / 2 := by norm_num
    have hψz : ψ z = riemannZeta z * f z - f 1 * (z - 1)⁻¹ := by
      have := hψ_eq hzne1; rwa [hFdef] at this
    calc ‖ψ z‖ = ‖riemannZeta z * f z - f 1 * (z - 1)⁻¹‖ := by rw [hψz]
      _ ≤ ‖riemannZeta z * f z‖ + ‖f 1 * (z - 1)⁻¹‖ := norm_sub_le _ _
      _ = ‖riemannZeta z‖ * ‖f z‖ + ‖f 1‖ * ‖z - 1‖⁻¹ := by rw [norm_mul, norm_mul, norm_inv]
      _ ≤ 25 / 2 * M + M * 2 := by
          have hA : ‖riemannZeta z‖ * ‖f z‖ ≤ 25 / 2 * M :=
            mul_le_mul hζznorm hfz (norm_nonneg _) (by norm_num)
          have hB : ‖f 1‖ * ‖z - 1‖⁻¹ ≤ M * 2 :=
            mul_le_mul hf1M hinv2 (by positivity) (by linarith)
          linarith
      _ = 29 / 2 * M := by ring
  have hc_bound : ∀ k, ‖c k‖ ≤ 29 / 2 * M * (2 / 3) ^ k := by
    intro k
    have hb := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k
      (by norm_num : (0 : ℝ) < 3 / 2) hψdiff.diffContOnCl hψ_sphere
    have hkfac : (0 : ℝ) < (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos k
    simp only [hcdef, norm_div, Complex.norm_natCast]
    rw [div_le_iff₀ hkfac]
    calc ‖iteratedDeriv k ψ 2‖ ≤ (k ! : ℝ) * (29 / 2 * M) / (3 / 2) ^ k := hb
      _ = 29 / 2 * M * (2 / 3) ^ k * (k ! : ℝ) := by
          rw [div_eq_mul_inv, ← inv_pow, show ((3 : ℝ) / 2)⁻¹ = 2 / 3 by norm_num]; ring
  have hcauchy : ∀ k, |a k - (f 1).re| ≤ 29 / 2 * M * (2 / 3) ^ k := by
    intro k
    have haL : a k - (f 1).re = (-1) ^ k * (c k).re := by simp only [hadef]; ring
    rw [haL]
    calc |(-1) ^ k * (c k).re| = |(c k).re| := by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      _ ≤ ‖c k‖ := Complex.abs_re_le_norm (c k)
      _ ≤ 29 / 2 * M * (2 / 3) ^ k := hc_bound k
  have htaylor : HasSum (fun k => c k * ((σ : ℂ) - 2) ^ k) (ψ (σ : ℂ)) := by
    have h := Complex.hasSum_taylorSeries_of_entire hψdiff 2 (σ : ℂ)
    have heq : (fun k => (k ! : ℂ)⁻¹ • ((σ : ℂ) - 2) ^ k • iteratedDeriv k ψ 2)
        = (fun k => c k * ((σ : ℂ) - 2) ^ k) := by
      funext k; simp only [hcdef, smul_eq_mul]; ring
    rwa [heq] at h
  have hterm_eq : ∀ k, (c k * ((σ : ℂ) - 2) ^ k).re = (a k - (f 1).re) * (2 - σ) ^ k := by
    intro k
    have hw : ((σ : ℂ) - 2) ^ k = (((σ - 2) ^ k : ℝ) : ℂ) := by
      rw [show (σ : ℂ) - 2 = ((σ - 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_pow]
    have haL : a k - (f 1).re = (-1) ^ k * (c k).re := by simp only [hadef]; ring
    have h2σ : (2 - σ : ℝ) ^ k = (-1) ^ k * (σ - 2) ^ k := by
      rw [show (2 - σ : ℝ) = -(σ - 2) by ring, neg_pow]
    have hsq : (-1 : ℝ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
    rw [hw, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, haL, h2σ]
    linear_combination (-(c k).re * (σ - 2) ^ k) * hsq
  have hseries : ∑' k, (a k - (f 1).re) * (2 - σ) ^ k
      = (riemannZeta (σ : ℂ) * f (σ : ℂ)).re + (f 1).re / (1 - σ) := by
    have hhs : HasSum (fun k => (a k - (f 1).re) * (2 - σ) ^ k) (ψ (σ : ℂ)).re := by
      have heq : (fun k => (a k - (f 1).re) * (2 - σ) ^ k)
          = (fun k => (c k * ((σ : ℂ) - 2) ^ k).re) := funext (fun k => (hterm_eq k).symm)
      rw [heq]; exact Complex.hasSum_re htaylor
    rw [hhs.tsum_eq]
    have hψσ : ψ (σ : ℂ) = riemannZeta (σ : ℂ) * f (σ : ℂ) - f 1 * ((σ : ℂ) - 1)⁻¹ := by
      have := hψ_eq hσne; rwa [hFdef] at this
    have hinv : ((σ : ℂ) - 1)⁻¹ = (((σ - 1)⁻¹ : ℝ) : ℂ) := by
      rw [show (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_inv]
    have hii : ((σ : ℝ) - 1)⁻¹ = -(1 - σ)⁻¹ := by rw [neg_inv]; congr 1; ring
    have hpole_re : (f 1 * ((σ : ℂ) - 1)⁻¹).re = -((f 1).re / (1 - σ)) := by
      rw [hinv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hii,
          div_eq_mul_inv]; ring
    rw [hψσ, Complex.sub_re, hpole_re]; ring
  exact ⟨a, 29 / 2 * M, hnonneg, ha0, by nlinarith [hM], le_refl _, hcauchy, hζneg, hseries⟩
theorem estermannInterface : EstermannInterface := estermannInterface'
theorem estermannPositivity : EstermannPositivity :=
  estermannPositivity_of_interface estermannInterface
end Salt.SW
end

-- Salt.SW.Page
section
namespace Salt.SW
open Complex DirichletCharacter Filter Metric ArithmeticFunction
open scoped Topology
private lemma page_extraction {Lq x₁ x₂ : ℝ} (hL : 2 ≤ Lq)
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (hx₁4 : x₁ ≤ (4 / 13000) / Lq) (hx₂4 : x₂ ≤ (4 / 13000) / Lq)
    (hchain : 1 / x₁ + 1 / x₂ ≤ Lq / (3 / 13000) + 1 + 2163 * Lq) : False := by
  have hLpos : (0 : ℝ) < Lq := by linarith
  have h₁ : 3250 * Lq ≤ 1 / x₁ := by
    rw [le_div_iff₀ hx₁]
    have h4 : x₁ * Lq ≤ 4 / 13000 := (le_div_iff₀ hLpos).mp hx₁4
    nlinarith [h4]
  have h₂ : 3250 * Lq ≤ 1 / x₂ := by
    rw [le_div_iff₀ hx₂]
    have h4 : x₂ * Lq ≤ 4 / 13000 := (le_div_iff₀ hLpos).mp hx₂4
    nlinarith [h4]
  have hval : Lq / (3 / 13000) = (13000 / 3) * Lq := by ring
  rw [hval] at hchain
  linarith [hchain, h₁, h₂]
lemma neg_reLogDeriv_changeLevel_le {q Q : ℕ} [NeZero q] [NeZero Q] (hqQ : q ∣ Q)
    {χ : DirichletCharacter ℂ q} (hχ1 : χ ≠ 1) {σ : ℝ} (h1 : 1 < σ) :
    (-logDeriv (LFunction (changeLevel hqQ χ)) (σ : ℂ)).re
      ≤ (-logDeriv (LFunction χ) (σ : ℂ)).re + Real.log (Q : ℝ) := by
  set s : ℂ := (σ : ℂ) with hs
  have hsre : s.re = σ := by rw [hs, Complex.ofReal_re]
  have hσC : (1 : ℝ) < s.re := by rw [hsre]; exact h1
  have hs1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at hσC; norm_num at hσC
  have hspos : (0 : ℝ) < s.re := by linarith
  have hLχ0 : LFunction χ s ≠ 0 := LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) hσC.le
  have hfac_ne : ∀ p ∈ Q.primeFactors, eulerFactor χ p s ≠ 0 :=
    fun p hp => eulerFactor_ne_zero χ (Nat.prime_of_mem_primeFactors hp) hspos
  have hfac_diff : ∀ p ∈ Q.primeFactors, DifferentiableAt ℂ (eulerFactor χ p) s :=
    fun p hp => differentiableAt_eulerFactor χ (Nat.prime_of_mem_primeFactors hp) s
  set P : ℂ → ℂ := fun z => ∏ p ∈ Q.primeFactors, eulerFactor χ p z with hPdef
  have hP0 : P s ≠ 0 := Finset.prod_ne_zero_iff.mpr hfac_ne
  have hPdiff : DifferentiableAt ℂ P s := DifferentiableAt.fun_finsetProd hfac_diff
  have hLχdiff : DifferentiableAt ℂ (LFunction χ) s := differentiableAt_LFunction χ s (Or.inr hχ1)
  have hLmul : logDeriv (LFunction (changeLevel hqQ χ)) s
      = logDeriv (LFunction χ) s + logDeriv P s := by
    have hEq : LFunction (changeLevel hqQ χ) =ᶠ[𝓝 s] fun z => LFunction χ z * P z := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hs1] with z hz
      rw [hPdef]
      exact LFunction_changeLevel hqQ χ (Or.inr (by simpa using hz))
    have hcong : logDeriv (LFunction (changeLevel hqQ χ)) s
        = logDeriv (fun z => LFunction χ z * P z) s := by
      simp only [logDeriv_apply, hEq.deriv_eq, hEq.eq_of_nhds]
    rw [hcong, logDeriv_mul s hLχ0 hP0 hLχdiff hPdiff]
  have hPsum : logDeriv P s = ∑ p ∈ Q.primeFactors, logDeriv (eulerFactor χ p) s := by
    rw [hPdef]; exact logDeriv_prod hfac_ne hfac_diff
  have hPbound : ‖logDeriv P s‖ ≤ Real.log (Q : ℝ) := by
    rw [hPsum]
    calc ‖∑ p ∈ Q.primeFactors, logDeriv (eulerFactor χ p) s‖
        ≤ ∑ p ∈ Q.primeFactors, ‖logDeriv (eulerFactor χ p) s‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ Q.primeFactors, Real.log p :=
          Finset.sum_le_sum (fun p hp =>
            norm_logDeriv_eulerFactor_le χ (Nat.prime_of_mem_primeFactors hp) hσC.le)
      _ = Real.log (∏ p ∈ Q.primeFactors, (p : ℝ)) := by
          rw [Real.log_prod]
          intro p hp
          exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos.ne'
      _ ≤ Real.log (Q : ℝ) := by
          apply Real.log_le_log
          · apply Finset.prod_pos
            exact fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
          · rw [← Nat.cast_prod]
            exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne Q))
              (Nat.prod_primeFactors_dvd Q)
  have hPre : (-logDeriv P s).re ≤ Real.log (Q : ℝ) := by
    have h := (Complex.abs_re_le_norm (logDeriv P s)).trans hPbound
    rw [Complex.neg_re]; linarith [(abs_le.mp h).1]
  have hsplit : (-logDeriv (LFunction (changeLevel hqQ χ)) s).re
      = (-logDeriv (LFunction χ) s).re + (-logDeriv P s).re := by
    rw [hLmul, neg_add, Complex.add_re]
  rw [hsplit]; linarith [hPre]
lemma product_ne_one {q₁ q₂ Q : ℕ} [NeZero Q] (h₁ : q₁ ∣ Q) (h₂ : q₂ ∣ Q)
    {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂}
    (hp₁ : χ₁.IsPrimitive) (hp₂ : χ₂.IsPrimitive) (hsq₂ : χ₂ ^ 2 = 1)
    (hdist : ∀ (h : q₁ = q₂), (h ▸ χ₁) ≠ χ₂) :
    changeLevel h₁ χ₁ * changeLevel h₂ χ₂ ≠ 1 := by
  intro hψ
  have hsq2' : (changeLevel h₂ χ₂) ^ 2 = 1 := by rw [← map_pow, hsq₂, changeLevel_one]
  have haa : changeLevel h₂ χ₂ * changeLevel h₂ χ₂ = 1 := by rw [← sq]; exact hsq2'
  have hself : changeLevel h₂ χ₂ = (changeLevel h₂ χ₂)⁻¹ := mul_eq_one_iff_eq_inv.mp haa
  have hcong : changeLevel h₁ χ₁ = changeLevel h₂ χ₂ :=
    (mul_eq_one_iff_eq_inv.mp hψ).trans hself.symm
  have hq : q₁ = q₂ := by
    have e1 : (changeLevel h₁ χ₁).conductor = χ₁.conductor := conductor_changeLevel χ₁ h₁
    have e2 : (changeLevel h₂ χ₂).conductor = χ₂.conductor := conductor_changeLevel χ₂ h₂
    have hcond₁ : χ₁.conductor = q₁ := hp₁
    have hcond₂ : χ₂.conductor = q₂ := hp₂
    rw [hcong, e2, hcond₂] at e1
    rw [hcond₁] at e1
    exact e1.symm
  subst hq
  have hh : h₂ = h₁ := Subsingleton.elim h₂ h₁
  rw [hh] at hcong
  exact hdist rfl (changeLevel_injective h₁ hcong)
private lemma term_char_real_eq {Q : ℕ} (ψ : DirichletCharacter ℂ Q) (σ : ℝ) {n : ℕ} (hn : n ≠ 0) :
    LSeries.term ((fun u : ℕ ↦ (ψ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ) n
      = ((vonMangoldt n / (n : ℝ) ^ σ : ℝ) : ℂ) * ψ (n : ZMod Q) := by
  rw [LSeries.term_of_ne_zero hn, Pi.mul_apply, Complex.ofReal_div,
    Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
  ring
theorem page_termwise {Q : ℕ} (χ₁ χ₂ : DirichletCharacter ℂ Q)
    (hsq1 : χ₁ ^ 2 = 1) (hsq2 : χ₂ ^ 2 = 1) (σ : ℝ) (n : ℕ) :
    0 ≤ (LSeries.term (fun u : ℕ ↦ (vonMangoldt u : ℂ)) (σ : ℂ) n).re
      + (LSeries.term ((fun u : ℕ ↦ (χ₁ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ) n).re
      + (LSeries.term ((fun u : ℕ ↦ (χ₂ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ) n).re
      + (LSeries.term ((fun u : ℕ ↦ ((χ₁ * χ₂) u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ) n).re := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [LSeries.term_zero]
  · have hr0 : (0 : ℝ) ≤ vonMangoldt n / (n : ℝ) ^ σ :=
      div_nonneg vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) σ)
    set r : ℝ := vonMangoldt n / (n : ℝ) ^ σ with hr
    have e0 : (LSeries.term (fun u : ℕ ↦ (vonMangoldt u : ℂ)) (σ : ℂ) n).re = r := by
      rw [term_vonMangoldt_eq σ n, Complex.ofReal_re]
    by_cases hu : IsUnit (n : ZMod Q)
    · set a : ℂ := χ₁ (n : ZMod Q) with ha
      set b : ℂ := χ₂ (n : ZMod Q) with hb
      have haim : a.im = 0 := by
        have h := conj_apply_eq_of_sq_eq_one hsq1 (n : ZMod Q)
        rw [← ha] at h
        exact Complex.conj_eq_iff_im.mp h
      have hbim : b.im = 0 := by
        have h := conj_apply_eq_of_sq_eq_one hsq2 (n : ZMod Q)
        rw [← hb] at h
        exact Complex.conj_eq_iff_im.mp h
      have haa : a * a = 1 := by
        have h1 : (χ₁ ^ 2) (n : ZMod Q) = 1 := by rw [hsq1, MulChar.one_apply hu]
        rw [MulChar.pow_apply' χ₁ (by norm_num : (2 : ℕ) ≠ 0) (n : ZMod Q)] at h1
        rw [ha, ← pow_two]; exact h1
      have hbb : b * b = 1 := by
        have h1 : (χ₂ ^ 2) (n : ZMod Q) = 1 := by rw [hsq2, MulChar.one_apply hu]
        rw [MulChar.pow_apply' χ₂ (by norm_num : (2 : ℕ) ≠ 0) (n : ZMod Q)] at h1
        rw [hb, ← pow_two]; exact h1
      have hare : a.re * a.re = 1 := by
        have h := congrArg Complex.re haa
        rwa [Complex.mul_re, haim, mul_zero, sub_zero, Complex.one_re] at h
      have hbre : b.re * b.re = 1 := by
        have h := congrArg Complex.re hbb
        rwa [Complex.mul_re, hbim, mul_zero, sub_zero, Complex.one_re] at h
      have e1 : (LSeries.term ((fun u : ℕ ↦ (χ₁ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ) n).re = r * a.re := by
        rw [term_char_real_eq χ₁ σ hn0, ← ha, ← hr, Complex.re_ofReal_mul]
      have e2 : (LSeries.term ((fun u : ℕ ↦ (χ₂ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ) n).re = r * b.re := by
        rw [term_char_real_eq χ₂ σ hn0, ← hb, ← hr, Complex.re_ofReal_mul]
      have hab : (χ₁ * χ₂) (n : ZMod Q) = a * b := by rw [MulChar.mul_apply, ha, hb]
      have e3 : (LSeries.term ((fun u : ℕ ↦ ((χ₁ * χ₂) u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ) n).re
          = r * (a.re * b.re) := by
        rw [term_char_real_eq (χ₁ * χ₂) σ hn0, hab, ← hr, Complex.re_ofReal_mul, Complex.mul_re,
          haim, zero_mul, sub_zero]
      rw [e0, e1, e2, e3]
      have h1a : (0 : ℝ) ≤ 1 + a.re := by nlinarith [sq_nonneg (a.re + 1), hare]
      have h1b : (0 : ℝ) ≤ 1 + b.re := by nlinarith [sq_nonneg (b.re + 1), hbre]
      nlinarith [mul_nonneg (mul_nonneg hr0 h1a) h1b]
    · have hz1 : (LSeries.term ((fun u : ℕ ↦ (χ₁ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ) n).re = 0 := by
        rw [term_char_real_eq χ₁ σ hn0, MulChar.map_nonunit χ₁ hu, mul_zero, Complex.zero_re]
      have hz2 : (LSeries.term ((fun u : ℕ ↦ (χ₂ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ) n).re = 0 := by
        rw [term_char_real_eq χ₂ σ hn0, MulChar.map_nonunit χ₂ hu, mul_zero, Complex.zero_re]
      have hz3 : (LSeries.term ((fun u : ℕ ↦ ((χ₁ * χ₂) u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ) n).re = 0 := by
        rw [term_char_real_eq (χ₁ * χ₂) σ hn0, MulChar.map_nonunit (χ₁ * χ₂) hu, mul_zero,
          Complex.zero_re]
      rw [e0, hz1, hz2, hz3]; linarith [hr0]
theorem page_positivity {Q : ℕ} [NeZero Q] (χ₁ χ₂ : DirichletCharacter ℂ Q)
    (hsq1 : χ₁ ^ 2 = 1) (hsq2 : χ₂ ^ 2 = 1) {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (LSeries (fun u : ℕ ↦ (vonMangoldt u : ℂ)) (σ : ℂ)).re
      + (LSeries ((fun u : ℕ ↦ (χ₁ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ)).re
      + (LSeries ((fun u : ℕ ↦ (χ₂ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ)).re
      + (LSeries ((fun u : ℕ ↦ ((χ₁ * χ₂) u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ)).re := by
  have hσ0 : (1 : ℝ) < (σ : ℂ).re := by simpa using hσ
  have SΛ : Summable (LSeries.term (fun u : ℕ ↦ (vonMangoldt u : ℂ)) (σ : ℂ)) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hσ0
  have S₁ : Summable (LSeries.term ((fun u : ℕ ↦ (χ₁ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ)) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ₁ hσ0
  have S₂ : Summable (LSeries.term ((fun u : ℕ ↦ (χ₂ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ)) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ₂ hσ0
  have Sψ : Summable (LSeries.term ((fun u : ℕ ↦ ((χ₁ * χ₂) u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ)) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt (χ₁ * χ₂) hσ0
  have hreΛ : (LSeries (fun u : ℕ ↦ (vonMangoldt u : ℂ)) (σ : ℂ)).re
      = ∑' n, (LSeries.term (fun u : ℕ ↦ (vonMangoldt u : ℂ)) (σ : ℂ) n).re := Complex.re_tsum SΛ
  have hre₁ : (LSeries ((fun u : ℕ ↦ (χ₁ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ)).re
      = ∑' n, (LSeries.term ((fun u : ℕ ↦ (χ₁ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ) n).re := Complex.re_tsum S₁
  have hre₂ : (LSeries ((fun u : ℕ ↦ (χ₂ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ)).re
      = ∑' n, (LSeries.term ((fun u : ℕ ↦ (χ₂ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ) n).re := Complex.re_tsum S₂
  have hreψ : (LSeries ((fun u : ℕ ↦ ((χ₁ * χ₂) u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ)).re
      = ∑' n, (LSeries.term ((fun u : ℕ ↦ ((χ₁ * χ₂) u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ) n).re := Complex.re_tsum Sψ
  have hsΛ := (Complex.hasSum_re SΛ.hasSum).summable
  have hs₁ := (Complex.hasSum_re S₁.hasSum).summable
  have hs₂ := (Complex.hasSum_re S₂.hasSum).summable
  have hsψ := (Complex.hasSum_re Sψ.hasSum).summable
  rw [hreΛ, hre₁, hre₂, hreψ, ← hsΛ.tsum_add hs₁, ← (hsΛ.add hs₁).tsum_add hs₂,
    ← ((hsΛ.add hs₁).add hs₂).tsum_add hsψ]
  exact tsum_nonneg (fun n => page_termwise χ₁ χ₂ hsq1 hsq2 σ n)
set_option maxHeartbeats 1000000 in
theorem page_cross_modulus : ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂),
    χ₁.IsPrimitive → χ₂.IsPrimitive → χ₁ ^ 2 = 1 → χ₂ ^ 2 = 1 → χ₁ ≠ 1 → χ₂ ≠ 1 →
    (∀ (h : q₁ = q₂), (h ▸ χ₁) ≠ χ₂) →
    ∀ {β₁ β₂ : ℝ}, LFunction χ₁ β₁ = 0 → LFunction χ₂ β₂ = 0 →
      1 - c₂ / Real.log (4 * q₁ * q₂) ≤ β₁ → ¬ (1 - c₂ / Real.log (4 * q₁ * q₂) ≤ β₂) := by
  refine ⟨1 / 13000, by norm_num, ?_⟩
  intro q₁ q₂ _ _ χ₁ χ₂ hp₁ hp₂ hsq₁ hsq₂ hχ₁1 hχ₂1 hdist β₁ β₂ hz₁ hz₂ hw₁ hw₂
  have hq₁2 : 2 ≤ q₁ := by
    have hc1 : χ₁.conductor ≠ 1 := fun h => hχ₁1 (eq_one_iff_conductor_eq_one.mpr h)
    have hcond : χ₁.conductor = q₁ := hp₁
    rw [hcond] at hc1
    have := NeZero.ne q₁; omega
  have hq₂2 : 2 ≤ q₂ := by
    have hc1 : χ₂.conductor ≠ 1 := fun h => hχ₂1 (eq_one_iff_conductor_eq_one.mpr h)
    have hcond : χ₂.conductor = q₂ := hp₂
    rw [hcond] at hc1
    have := NeZero.ne q₂; omega
  have hq₁R : (2 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq₁2
  have hq₂R : (2 : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast hq₂2
  set Q : ℕ := q₁ * q₂ with hQdef
  haveI : NeZero Q := ⟨by rw [hQdef]; exact Nat.mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
  have h₁dvd : q₁ ∣ Q := ⟨q₂, hQdef⟩
  have h₂dvd : q₂ ∣ Q := ⟨q₁, by rw [hQdef]; ring⟩
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hQ2 : 2 ≤ Q := by
    have h4 : 4 ≤ Q := by rw [hQdef]; exact Nat.mul_le_mul hq₁2 hq₂2
    omega
  set χ₁' : DirichletCharacter ℂ Q := changeLevel h₁dvd χ₁ with hχ₁'def
  set χ₂' : DirichletCharacter ℂ Q := changeLevel h₂dvd χ₂ with hχ₂'def
  have hsq1' : χ₁' ^ 2 = 1 := by rw [hχ₁'def, ← map_pow, hsq₁, changeLevel_one]
  have hsq2' : χ₂' ^ 2 = 1 := by rw [hχ₂'def, ← map_pow, hsq₂, changeLevel_one]
  set Lq : ℝ := Real.log (4 * (q₁ : ℝ) * (q₂ : ℝ)) with hLdef
  have hL2 : (2 : ℝ) ≤ Lq := by
    have hexp2 : Real.exp 2 ≤ 8 := by
      exact_mod_cast Salt.Tactic.exp_nat_le_of_pow_le 2 (c := 8) (by norm_num)
    have h16 : (16 : ℝ) ≤ 4 * (q₁ : ℝ) * (q₂ : ℝ) := by nlinarith [hq₁R, hq₂R]
    rw [hLdef]
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log (4 * (q₁ : ℝ) * (q₂ : ℝ)) :=
          Real.log_le_log (Real.exp_pos 2) (by linarith [hexp2, h16])
  have hLpos : (0 : ℝ) < Lq := by linarith [hL2]
  have hwin : (1 / 13000 : ℝ) / Lq ≤ 1 / 26000 := by rw [div_le_iff₀ hLpos]; nlinarith [hL2]
  have hβ₁1 : β₁ < 1 := by
    by_contra hc
    exact LFunction_ne_zero_of_one_le_re χ₁ (Or.inl hχ₁1)
      (by rw [Complex.ofReal_re]; linarith) hz₁
  have hβ₂1 : β₂ < 1 := by
    by_contra hc
    exact LFunction_ne_zero_of_one_le_re χ₂ (Or.inl hχ₂1)
      (by rw [Complex.ofReal_re]; linarith) hz₂
  have hβ₁half : (1 / 2 : ℝ) < β₁ := by linarith [hw₁, hwin]
  have hβ₂half : (1 / 2 : ℝ) < β₂ := by linarith [hw₂, hwin]
  set σ : ℝ := 1 + (3 / 13000) / Lq with hσdef
  have hσgap : (0 : ℝ) < (3 / 13000) / Lq := by positivity
  have hσ1 : 1 < σ := by rw [hσdef]; linarith [hσgap]
  have hσ2 : σ < 2 := by
    have h3 : (3 / 13000 : ℝ) / Lq ≤ 3 / 26000 := by rw [div_le_iff₀ hLpos]; nlinarith [hL2]
    rw [hσdef]; linarith [h3]
  have hσC : (1 : ℝ) < ((σ : ℂ)).re := by rw [Complex.ofReal_re]; exact hσ1
  have heq1 : LSeries ((fun u : ℕ ↦ (χ₁' u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ) = -logDeriv (LFunction χ₁') (σ : ℂ) :=
    (neg_logDeriv_LSeries_eq_LSeries_twist χ₁' hσC).symm.trans (neg_logDeriv_LSeries_eq χ₁' hσC)
  have heq2 : LSeries ((fun u : ℕ ↦ (χ₂' u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ) = -logDeriv (LFunction χ₂') (σ : ℂ) :=
    (neg_logDeriv_LSeries_eq_LSeries_twist χ₂' hσC).symm.trans (neg_logDeriv_LSeries_eq χ₂' hσC)
  have heqψ : LSeries ((fun u : ℕ ↦ ((χ₁' * χ₂') u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (σ : ℂ)
      = -logDeriv (LFunction (χ₁' * χ₂')) (σ : ℂ) :=
    (neg_logDeriv_LSeries_eq_LSeries_twist (χ₁' * χ₂') hσC).symm.trans
      (neg_logDeriv_LSeries_eq (χ₁' * χ₂') hσC)
  have hpos := page_positivity χ₁' χ₂' hsq1' hsq2' hσ1
  rw [heq1, heq2, heqψ] at hpos
  have hζ : (LSeries (fun u : ℕ ↦ (vonMangoldt u : ℂ)) (σ : ℂ)).re ≤ 1 / (σ - 1) + 1 := by
    rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hσC]
    exact neg_logDeriv_zeta_le hσ1 hσ2.le
  have hlogQ : Real.log (Q : ℝ) ≤ Lq := by
    rw [hLdef]
    apply Real.log_le_log hQpos
    rw [hQdef]; push_cast
    nlinarith [hq₁R, hq₂R, mul_nonneg (show (0 : ℝ) ≤ (q₁ : ℝ) by linarith)
      (show (0 : ℝ) ≤ (q₂ : ℝ) by linarith)]
  have hkeep1 := neg_reLogDeriv_le_keep χ₁ hp₁ hq₁2 hz₁
    (by rw [Complex.ofReal_re]; exact hβ₁half) (by rw [Complex.ofReal_re]; exact hβ₁1) hσ1 hσ2
  simp only [Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_zero, zero_mul,
    add_zero] at hkeep1
  have hcl1 : (-logDeriv (LFunction χ₁') (σ : ℂ)).re
      ≤ (-logDeriv (LFunction χ₁) (σ : ℂ)).re + Real.log (Q : ℝ) := by
    rw [hχ₁'def]; exact neg_reLogDeriv_changeLevel_le h₁dvd hχ₁1 hσ1
  have hM1 : 120 * Real.log (4 * (5 * (4 + |(0 : ℝ)|) * Real.sqrt (q₁ : ℝ)
      * (1 + Real.log (q₁ : ℝ)))) ≤ 720 * Lq := by
    have h6 := log_four_M0_le (f := q₁) (q := q₁) (t := 0) (γ := 0) hq₁2 le_rfl hq₁2 (by simp)
    have hmono : Real.log ((q₁ : ℝ) * (|(0 : ℝ)| + 2)) ≤ Lq := by
      rw [hLdef, abs_zero]
      apply Real.log_le_log (by nlinarith [hq₁R])
      nlinarith [hq₁R, hq₂R, mul_nonneg (show (0 : ℝ) ≤ (q₁ : ℝ) by linarith)
        (show (0 : ℝ) ≤ 2 * (q₂ : ℝ) - 1 by linarith)]
    linarith [h6, hmono]
  have hkeep2 := neg_reLogDeriv_le_keep χ₂ hp₂ hq₂2 hz₂
    (by rw [Complex.ofReal_re]; exact hβ₂half) (by rw [Complex.ofReal_re]; exact hβ₂1) hσ1 hσ2
  simp only [Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_zero, zero_mul,
    add_zero] at hkeep2
  have hcl2 : (-logDeriv (LFunction χ₂') (σ : ℂ)).re
      ≤ (-logDeriv (LFunction χ₂) (σ : ℂ)).re + Real.log (Q : ℝ) := by
    rw [hχ₂'def]; exact neg_reLogDeriv_changeLevel_le h₂dvd hχ₂1 hσ1
  have hM2 : 120 * Real.log (4 * (5 * (4 + |(0 : ℝ)|) * Real.sqrt (q₂ : ℝ)
      * (1 + Real.log (q₂ : ℝ)))) ≤ 720 * Lq := by
    have h6 := log_four_M0_le (f := q₂) (q := q₂) (t := 0) (γ := 0) hq₂2 le_rfl hq₂2 (by simp)
    have hmono : Real.log ((q₂ : ℝ) * (|(0 : ℝ)| + 2)) ≤ Lq := by
      rw [hLdef, abs_zero]
      apply Real.log_le_log (by nlinarith [hq₂R])
      nlinarith [hq₁R, hq₂R, mul_nonneg (show (0 : ℝ) ≤ (q₂ : ℝ) by linarith)
        (show (0 : ℝ) ≤ 2 * (q₁ : ℝ) - 1 by linarith)]
    linarith [h6, hmono]
  have hψ1 : χ₁' * χ₂' ≠ 1 := by
    rw [hχ₁'def, hχ₂'def]; exact product_ne_one h₁dvd h₂dvd hp₁ hp₂ hsq₂ hdist
  have hfψ2 : 2 ≤ (χ₁' * χ₂').conductor := by
    have hc1 : (χ₁' * χ₂').conductor ≠ 1 := fun h => hψ1 (eq_one_iff_conductor_eq_one.mpr h)
    have := (χ₁' * χ₂').conductor_ne_zero
    omega
  have hψp1 : (χ₁' * χ₂').primitiveCharacter ≠ 1 := fun h => hψ1 (by
    rw [← changeLevel_primitiveCharacter (χ₁' * χ₂'), h, changeLevel_one])
  have hLψp0 : LFunction (χ₁' * χ₂').primitiveCharacter (σ : ℂ) ≠ 0 :=
    LFunction_ne_zero_of_one_le_re (χ₁' * χ₂').primitiveCharacter (Or.inl hψp1) hσC.le
  have hsc0 : ‖(σ : ℂ) - (2 + ((0 : ℝ) : ℂ) * I)‖ ≤ 23 / 20 := by
    have hsub : (σ : ℂ) - (2 + ((0 : ℝ) : ℂ) * I) = ((σ - 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith : σ - 2 ≤ 0)]
    linarith
  have hdrop := neg_reLogDeriv_le_drop (χ₁' * χ₂').primitiveCharacter
    (primitiveCharacter_isPrimitive (χ₁' * χ₂')) hfψ2 0 hsc0 hσC
  have hbridgeψ := norm_logDeriv_LFunction_sub_primitive_le (χ₁' * χ₂') hσC.le hLψp0 (Or.inl hψ1)
  have hCψ : (-logDeriv (LFunction (χ₁' * χ₂')) (σ : ℂ)).re
      ≤ 120 * Real.log (4 * (5 * (4 + |(0 : ℝ)|) * Real.sqrt ((χ₁' * χ₂').conductor : ℝ)
          * (1 + Real.log ((χ₁' * χ₂').conductor : ℝ)))) + Real.log (Q : ℝ) := by
    have hdle : -(logDeriv (LFunction (χ₁' * χ₂')) (σ : ℂ)
        - logDeriv (LFunction (χ₁' * χ₂').primitiveCharacter) (σ : ℂ)).re ≤ Real.log (Q : ℝ) := by
      have h := (Complex.abs_re_le_norm _).trans hbridgeψ
      linarith [(abs_le.mp h).1]
    have heqd : -(logDeriv (LFunction (χ₁' * χ₂')) (σ : ℂ))
        = -(logDeriv (LFunction (χ₁' * χ₂').primitiveCharacter) (σ : ℂ))
          - (logDeriv (LFunction (χ₁' * χ₂')) (σ : ℂ)
            - logDeriv (LFunction (χ₁' * χ₂').primitiveCharacter) (σ : ℂ)) := by ring
    rw [heqd, Complex.sub_re]
    linarith [hdrop, hdle]
  have hMψ : 120 * Real.log (4 * (5 * (4 + |(0 : ℝ)|) * Real.sqrt ((χ₁' * χ₂').conductor : ℝ)
      * (1 + Real.log ((χ₁' * χ₂').conductor : ℝ)))) ≤ 720 * Lq := by
    have hfψQ : (χ₁' * χ₂').conductor ≤ Q :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne Q)) (conductor_dvd_level _)
    have h6 := log_four_M0_le (f := (χ₁' * χ₂').conductor) (q := Q) (t := 0) (γ := 0)
      hfψ2 hfψQ hQ2 (by simp)
    have hmono : Real.log ((Q : ℝ) * (|(0 : ℝ)| + 2)) ≤ Lq := by
      rw [hLdef, abs_zero]
      apply Real.log_le_log (by positivity)
      rw [hQdef]; push_cast
      nlinarith [hq₁R, hq₂R, mul_nonneg (show (0 : ℝ) ≤ (q₁ : ℝ) by linarith)
        (show (0 : ℝ) ≤ (q₂ : ℝ) by linarith)]
    linarith [h6, hmono]
  set T0 : ℝ := (LSeries (fun u : ℕ ↦ (vonMangoldt u : ℂ)) (σ : ℂ)).re
  set T1 : ℝ := (-logDeriv (LFunction χ₁') (σ : ℂ)).re
  set T2 : ℝ := (-logDeriv (LFunction χ₂') (σ : ℂ)).re
  set U1 : ℝ := (-logDeriv (LFunction χ₁) (σ : ℂ)).re
  set U2 : ℝ := (-logDeriv (LFunction χ₂) (σ : ℂ)).re
  set Tψ : ℝ := (-logDeriv (LFunction (χ₁' * χ₂')) (σ : ℂ)).re
  set M1 : ℝ := 120 * Real.log (4 * (5 * (4 + |(0 : ℝ)|) * Real.sqrt (q₁ : ℝ)
    * (1 + Real.log (q₁ : ℝ))))
  set M2 : ℝ := 120 * Real.log (4 * (5 * (4 + |(0 : ℝ)|) * Real.sqrt (q₂ : ℝ)
    * (1 + Real.log (q₂ : ℝ))))
  set Mψ : ℝ := 120 * Real.log (4 * (5 * (4 + |(0 : ℝ)|) * Real.sqrt ((χ₁' * χ₂').conductor : ℝ)
    * (1 + Real.log ((χ₁' * χ₂').conductor : ℝ))))
  set LQ : ℝ := Real.log (Q : ℝ)
  clear_value T0 T1 T2 U1 U2 Tψ M1 M2 Mψ LQ
  have hx₁pos : (0 : ℝ) < σ - β₁ := by rw [hσdef]; linarith [hβ₁1, hσgap]
  have hx₂pos : (0 : ℝ) < σ - β₂ := by rw [hσdef]; linarith [hβ₂1, hσgap]
  have hgapsum : (3 / 13000 : ℝ) / Lq + (1 / 13000) / Lq = (4 / 13000) / Lq := by
    rw [← add_div]; norm_num
  have hx₁4 : σ - β₁ ≤ (4 / 13000) / Lq := by rw [hσdef]; linarith [hw₁, hgapsum]
  have hx₂4 : σ - β₂ ≤ (4 / 13000) / Lq := by rw [hσdef]; linarith [hw₂, hgapsum]
  have hσ1val : (1 : ℝ) / (σ - 1) = Lq / (3 / 13000) := by
    rw [show σ - 1 = (3 / 13000) / Lq by rw [hσdef]; ring, one_div_div]
  apply page_extraction hL2 hx₁pos hx₂pos hx₁4 hx₂4
  rw [← hσ1val]
  linarith [hpos, hζ, hcl1, hkeep1, hM1, hlogQ, hcl2, hkeep2, hM2, hCψ, hMψ]
end Salt.SW
end

-- Salt.SW.SiegelFinal
section
namespace Salt.SW
open Complex Metric DirichletCharacter MeasureTheory
open scoped ComplexOrder
noncomputable def diskConst (N : ℕ) : ℝ := 27 / 2 * Real.sqrt N * (1 + Real.log N) * N
theorem norm_deriv_LFunction_le {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)
    (hχ : χ.IsPrimitive) (hf : 2 ≤ f) {σ : ℝ} (hσlo : 3 / 4 ≤ σ) (hσhi : σ ≤ 1) :
    ‖deriv (LFunction χ) (σ : ℂ)‖ ≤ 27 * Real.sqrt f * (1 + Real.log f) := by
  have hχ1 : χ ≠ 1 := ne_one_of_isPrimitive χ hχ hf
  set C : ℝ := 27 / 4 * Real.sqrt f * (1 + Real.log f) with hCdef
  have hsphere : ∀ z ∈ sphere (σ : ℂ) (1 / 4), ‖LFunction χ z‖ ≤ C := by
    intro z hz
    rw [mem_sphere, Complex.dist_eq] at hz
    have hzre_lo : (1 : ℝ) / 2 ≤ z.re := by
      have h := Complex.abs_re_le_norm (z - (σ : ℂ))
      rw [Complex.sub_re, Complex.ofReal_re, hz] at h
      have := abs_le.mp h; linarith [this.1]
    have hzre_hi : z.re ≤ 4 := by
      have h := Complex.abs_re_le_norm (z - (σ : ℂ))
      rw [Complex.sub_re, Complex.ofReal_re, hz] at h
      have := abs_le.mp h; linarith [this.2]
    have hznorm : ‖z‖ ≤ 5 / 4 := by
      calc ‖z‖ = ‖(σ : ℂ) + (z - (σ : ℂ))‖ := by ring_nf
        _ ≤ ‖(σ : ℂ)‖ + ‖z - (σ : ℂ)‖ := norm_add_le _ _
        _ ≤ 1 + 1 / 4 := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith), hz]; linarith
        _ = 5 / 4 := by norm_num
    have hg := LFunction_growth χ hχ hf hzre_lo hzre_hi
    have hsqrtlog : (0 : ℝ) ≤ Real.sqrt f * (1 + Real.log f) := sqrtlog_nonneg hf
    calc ‖LFunction χ z‖ ≤ 3 * (1 + ‖z‖) * Real.sqrt f * (1 + Real.log f) := hg
      _ ≤ 3 * (1 + 5 / 4) * Real.sqrt f * (1 + Real.log f) := by
          have : 3 * (1 + ‖z‖) ≤ 3 * (1 + 5 / 4) := by linarith [hznorm]
          nlinarith [hsqrtlog, norm_nonneg z, Real.sqrt_nonneg (f : ℝ),
            Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ f) : (1:ℝ) ≤ f)]
      _ = C := by rw [hCdef]; ring
  have hdcc : DiffContOnCl ℂ (LFunction χ) (ball (σ : ℂ) (1 / 4)) :=
    (differentiable_LFunction hχ1).diffContOnCl
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ) < 1/4)
    hdcc hsphere
  calc ‖deriv (LFunction χ) (σ : ℂ)‖ ≤ C / (1 / 4) := hcauchy
    _ = 27 * Real.sqrt f * (1 + Real.log f) := by rw [hCdef]; ring
theorem LFunction_one_re_le_mvt {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)
    (hχ : χ.IsPrimitive) (hf : 2 ≤ f) {β : ℝ} (hzero : LFunction χ (β : ℂ) = 0)
    (hβlo : 3 / 4 ≤ β) (hβhi : β < 1) :
    (LFunction χ 1).re ≤ (1 - β) * (27 * Real.sqrt f * (1 + Real.log f)) := by
  have hχ1 : χ ≠ 1 := ne_one_of_isPrimitive χ hχ hf
  set K : ℝ := 27 * Real.sqrt f * (1 + Real.log f) with hKdef
  set F' : ℝ → ℂ := fun σ => deriv (LFunction χ) (σ : ℂ) with hF'def
  have hderiv : ∀ σ ∈ Set.uIcc β (1 : ℝ),
      HasDerivAt (fun t : ℝ => LFunction χ (t : ℂ)) (F' σ) σ := by
    intro σ _
    exact (differentiable_LFunction hχ1 (σ : ℂ)).hasDerivAt.comp_ofReal
  have hana : AnalyticOnNhd ℂ (LFunction χ) Set.univ :=
    (differentiable_LFunction hχ1).differentiableOn.analyticOnNhd isOpen_univ
  have hcont : Continuous (deriv (LFunction χ)) :=
    continuousOn_univ.mp hana.deriv.continuousOn
  have hcontF' : Continuous F' := by
    rw [hF'def]; exact hcont.comp Complex.continuous_ofReal
  have hint : IntervalIntegrable F' volume β 1 := hcontF'.intervalIntegrable _ _
  have hFTC : (∫ σ in β..(1 : ℝ), F' σ) = LFunction χ 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    rw [show ((1 : ℝ) : ℂ) = (1 : ℂ) by norm_num, hzero, sub_zero]
  have hnorm_int : ‖(∫ σ in β..(1 : ℝ), F' σ)‖ ≤ (1 - β) * K := by
    have hbnd : ∀ σ ∈ Set.uIoc β (1 : ℝ), ‖F' σ‖ ≤ K := by
      intro σ hσ
      rw [Set.uIoc_of_le hβhi.le, Set.mem_Ioc] at hσ
      exact norm_deriv_LFunction_le χ hχ hf (by linarith [hσ.1]) hσ.2
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hbnd
    rwa [abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - β), mul_comm] at h
  calc (LFunction χ 1).re ≤ ‖LFunction χ 1‖ := Complex.re_le_norm _
    _ = ‖(∫ σ in β..(1 : ℝ), F' σ)‖ := by rw [hFTC]
    _ ≤ (1 - β) * K := hnorm_int
lemma norm_eulerFactor_ball_le {N : ℕ} (ψ : DirichletCharacter ℂ N) {p : ℕ} (hp : p.Prime)
    {z : ℂ} (hz : (0 : ℝ) ≤ z.re) : ‖eulerFactor ψ.primitiveCharacter p z‖ ≤ 2 := by
  have hP0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hP1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have hcpow : ‖(p : ℂ) ^ (-z)‖ = (p : ℝ) ^ (-z.re) := by
    rw [show (p : ℂ) = ((p : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos hP0, Complex.neg_re]
  have hle1 : (p : ℝ) ^ (-z.re) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith)
  have hstep : ‖ψ.primitiveCharacter p‖ * (p : ℝ) ^ (-z.re) ≤ 1 := by
    calc ‖ψ.primitiveCharacter p‖ * (p : ℝ) ^ (-z.re)
        ≤ 1 * 1 := mul_le_mul (ψ.primitiveCharacter.norm_le_one _) hle1
          (Real.rpow_nonneg hP0.le _) (by norm_num)
      _ = 1 := by norm_num
  rw [eulerFactor]
  calc ‖(1 : ℂ) - ψ.primitiveCharacter p * (p : ℂ) ^ (-z)‖
      ≤ ‖(1 : ℂ)‖ + ‖ψ.primitiveCharacter p * (p : ℂ) ^ (-z)‖ := norm_sub_le _ _
    _ = 1 + ‖ψ.primitiveCharacter p‖ * (p : ℝ) ^ (-z.re) := by rw [norm_one, norm_mul, hcpow]
    _ ≤ 1 + 1 := by linarith [hstep]
    _ = 2 := by norm_num
lemma norm_eulerCorr_ball_le {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N) {z : ℂ}
    (hz : (0 : ℝ) ≤ z.re) : ‖eulerCorr ψ z‖ ≤ (N : ℝ) := by
  rw [eulerCorr, norm_prod]
  calc ∏ p ∈ N.primeFactors, ‖eulerFactor ψ.primitiveCharacter p z‖
      ≤ ∏ p ∈ N.primeFactors, (2 : ℝ) :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _)
          (fun p hp => norm_eulerFactor_ball_le ψ (Nat.prime_of_mem_primeFactors hp) hz)
    _ ≤ ∏ p ∈ N.primeFactors, (p : ℝ) :=
        Finset.prod_le_prod (fun _ _ => by norm_num)
          (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le)
    _ = ((∏ p ∈ N.primeFactors, p : ℕ) : ℝ) := by rw [Nat.cast_prod]
    _ ≤ (N : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N))
          (Nat.prod_primeFactors_dvd N)
lemma norm_LFunction_ball_le {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N) (hψ1 : ψ ≠ 1)
    {z : ℂ} (hz : z ∈ ball (2 : ℂ) (3 / 2)) :
    ‖LFunction ψ z‖ ≤ 27 / 2 * Real.sqrt N * (1 + Real.log N) * N := by
  rw [mem_ball, Complex.dist_eq] at hz
  have hzre_lo : (1 : ℝ) / 2 ≤ z.re := by
    have h := Complex.abs_re_le_norm (z - 2)
    rw [Complex.sub_re, Complex.re_ofNat] at h
    have := abs_le.mp (le_of_lt (lt_of_le_of_lt h hz)); linarith [this.1]
  have hzre_hi : z.re ≤ 4 := by
    have h := Complex.abs_re_le_norm (z - 2)
    rw [Complex.sub_re, Complex.re_ofNat] at h
    have := abs_le.mp (le_of_lt (lt_of_le_of_lt h hz)); linarith [this.2]
  have hn2 : ‖(2 : ℂ)‖ = 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real]; norm_num
  have hznorm : ‖z‖ ≤ 7 / 2 := by
    calc ‖z‖ = ‖(2 : ℂ) + (z - 2)‖ := by ring_nf
      _ ≤ ‖(2 : ℂ)‖ + ‖z - 2‖ := norm_add_le _ _
      _ ≤ 2 + 3 / 2 := by rw [hn2]; linarith [hz.le]
      _ = 7 / 2 := by norm_num
  have hprim1 : ψ.primitiveCharacter ≠ 1 := fun h =>
    hψ1 (by rw [← changeLevel_primitiveCharacter ψ, h, changeLevel_one])
  have hcond2 : 2 ≤ ψ.conductor := by
    have hc1 : ψ.conductor ≠ 1 := fun h => hψ1 (eq_one_iff_conductor_eq_one.mpr h)
    have := ψ.conductor_ne_zero; omega
  have hcondN : ψ.conductor ≤ N :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) (conductor_dvd_level ψ)
  have hsplit : LFunction ψ z = LFunction ψ.primitiveCharacter z * eulerCorr ψ z :=
    LFunction_eq_primitive_mul ψ (Or.inl hψ1)
  have hgprim : ‖LFunction ψ.primitiveCharacter z‖
      ≤ 3 * (1 + ‖z‖) * Real.sqrt ψ.conductor * (1 + Real.log ψ.conductor) :=
    LFunction_growth ψ.primitiveCharacter (primitiveCharacter_isPrimitive ψ) hcond2
      hzre_lo hzre_hi
  have hcorr : ‖eulerCorr ψ z‖ ≤ (N : ℝ) := norm_eulerCorr_ball_le ψ (by linarith)
  have hcondR : (ψ.conductor : ℝ) ≤ N := by exact_mod_cast hcondN
  have hcond1R : (1 : ℝ) ≤ (ψ.conductor : ℝ) := by exact_mod_cast (by omega : 1 ≤ ψ.conductor)
  have hN1R : (1 : ℝ) ≤ (N : ℝ) := le_trans hcond1R hcondR
  have hsqrt : Real.sqrt ψ.conductor ≤ Real.sqrt N := Real.sqrt_le_sqrt hcondR
  have hlog : Real.log ψ.conductor ≤ Real.log N := Real.log_le_log (by linarith) hcondR
  have hlognn : (0 : ℝ) ≤ Real.log ψ.conductor := Real.log_nonneg hcond1R
  have hsqrtnn : (0 : ℝ) ≤ Real.sqrt ψ.conductor := Real.sqrt_nonneg _
  have hgprim' : ‖LFunction ψ.primitiveCharacter z‖
      ≤ 27 / 2 * Real.sqrt N * (1 + Real.log N) := by
    calc ‖LFunction ψ.primitiveCharacter z‖
        ≤ 3 * (1 + ‖z‖) * Real.sqrt ψ.conductor * (1 + Real.log ψ.conductor) := hgprim
      _ ≤ 3 * (1 + 7 / 2) * Real.sqrt N * (1 + Real.log N) := by gcongr
      _ = 27 / 2 * Real.sqrt N * (1 + Real.log N) := by ring
  have hA : (0 : ℝ) ≤ 27 / 2 * Real.sqrt N * (1 + Real.log N) := by
    have : (0 : ℝ) ≤ Real.log N := Real.log_nonneg hN1R
    positivity
  rw [hsplit, norm_mul]
  calc ‖LFunction ψ.primitiveCharacter z‖ * ‖eulerCorr ψ z‖
      ≤ (27 / 2 * Real.sqrt N * (1 + Real.log N)) * (N : ℝ) :=
        mul_le_mul hgprim' hcorr (norm_nonneg _) hA
    _ = 27 / 2 * Real.sqrt N * (1 + Real.log N) * N := by ring
lemma one_le_diskConst {N : ℕ} [NeZero N] :
    (1 : ℝ) ≤ 27 / 2 * Real.sqrt N * (1 + Real.log N) * N := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt N := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hN1
  have hlog0 : (0 : ℝ) ≤ Real.log N := Real.log_nonneg hN1
  have p1 : (1 : ℝ) ≤ 27 / 2 * Real.sqrt N := by nlinarith [hsqrt1]
  calc (1 : ℝ) ≤ 27 / 2 * Real.sqrt N := p1
    _ ≤ 27 / 2 * Real.sqrt N * (1 + Real.log N) :=
        le_mul_of_one_le_right (by linarith [p1]) (by linarith [hlog0])
    _ ≤ 27 / 2 * Real.sqrt N * (1 + Real.log N) * N :=
        le_mul_of_one_le_right (by nlinarith [p1, hlog0]) hN1
theorem fourfold_disk_bound {N : ℕ} [NeZero N] (χ₁ χ₂ : DirichletCharacter ℂ N)
    (h1 : χ₁ ≠ 1) (h2 : χ₂ ≠ 1) (hp : χ₁ * χ₂ ≠ 1) {z : ℂ} (hz : z ∈ ball (2 : ℂ) (3 / 2)) :
    ‖LFunction χ₁ z * LFunction χ₂ z * LFunction (χ₁ * χ₂) z‖
      ≤ (27 / 2 * Real.sqrt N * (1 + Real.log N) * N) ^ 3 := by
  set B : ℝ := 27 / 2 * Real.sqrt N * (1 + Real.log N) * N with hBdef
  have hBnn : (0 : ℝ) ≤ B := le_trans zero_le_one one_le_diskConst
  have b1 := norm_LFunction_ball_le χ₁ h1 hz
  have b2 := norm_LFunction_ball_le χ₂ h2 hz
  have b3 := norm_LFunction_ball_le (χ₁ * χ₂) hp hz
  rw [← hBdef] at b1 b2 b3
  rw [norm_mul, norm_mul]
  calc ‖LFunction χ₁ z‖ * ‖LFunction χ₂ z‖ * ‖LFunction (χ₁ * χ₂) z‖
      ≤ B * B * B :=
        mul_le_mul (mul_le_mul b1 b2 (norm_nonneg _) hBnn) b3 (norm_nonneg _) (by positivity)
    _ = B ^ 3 := by ring
private lemma mem_ball_one : (1 : ℂ) ∈ ball (2 : ℂ) (3 / 2) := by
  rw [mem_ball, Complex.dist_eq, show (1 : ℂ) - 2 = -1 by ring, norm_neg, norm_one]; norm_num
lemma changeLevel_ne_one {q N : ℕ} [NeZero q] [NeZero N] (hqN : q ∣ N)
    {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) (hχ1 : χ ≠ 1) :
    changeLevel hqN χ ≠ 1 := by
  intro he
  have hc : (changeLevel hqN χ).conductor = χ.conductor := conductor_changeLevel χ hqN
  rw [he, conductor_one, (hprim : χ.conductor = q)] at hc
  have hq2 : 2 ≤ q := by
    have hc1 : χ.conductor ≠ 1 := fun h => hχ1 (eq_one_iff_conductor_eq_one.mpr h)
    rw [(hprim : χ.conductor = q)] at hc1; have := NeZero.ne q; omega
  omega
theorem siegel_L_one_exceptional {q₁ q : ℕ} [NeZero q₁] [NeZero q]
    (χ₁ : DirichletCharacter ℂ q₁) (χ : DirichletCharacter ℂ q)
    (hp₁ : χ₁.IsPrimitive) (hpχ : χ.IsPrimitive)
    (hsq₁ : χ₁ ^ 2 = 1) (hsqχ : χ ^ 2 = 1) (hχ₁1 : χ₁ ≠ 1) (hχ1 : χ ≠ 1)
    (hdist : ∀ (h : q₁ = q), (h ▸ χ₁) ≠ χ)
    {β₁ : ℝ} (hz₁ : LFunction χ₁ (β₁ : ℂ) = 0) (hβlo : (19 / 20 : ℝ) ≤ β₁) (hβhi : β₁ < 1) :
    (1 - β₁) / 4 * (diskConst (q₁ * q) ^ 3) ^ (-(3 * (1 - β₁)))
        / (diskConst (q₁ * q) * diskConst (q₁ * q))
      ≤ (LFunction (changeLevel (dvd_mul_left q q₁) χ) 1).re := by
  set N : ℕ := q₁ * q with hNdef
  haveI : NeZero N := ⟨Nat.mul_ne_zero (NeZero.ne q₁) (NeZero.ne q)⟩
  have h₁dvd : q₁ ∣ N := dvd_mul_right q₁ q
  have hdvd : q ∣ N := dvd_mul_left q q₁
  set χ₁' : DirichletCharacter ℂ N := changeLevel h₁dvd χ₁ with hχ₁'
  set χ' : DirichletCharacter ℂ N := changeLevel hdvd χ with hχ'
  have hsq1' : χ₁' ^ 2 = 1 := changeLevel_quadratic h₁dvd hsq₁
  have hsq2' : χ' ^ 2 = 1 := changeLevel_quadratic hdvd hsqχ
  have h1 : χ₁' ≠ 1 := changeLevel_ne_one h₁dvd hp₁ hχ₁1
  have h2 : χ' ≠ 1 := changeLevel_ne_one hdvd hpχ hχ1
  have hp' : χ₁' * χ' ≠ 1 := product_ne_one h₁dvd hdvd hp₁ hpχ hsqχ hdist
  have hzero' : LFunction χ₁' (β₁ : ℂ) = 0 := by
    rw [hχ₁', LFunction_changeLevel h₁dvd χ₁ (Or.inl hχ₁1), hz₁, zero_mul]
  set D : ℝ := diskConst N with hDdef
  have hD1 : (1 : ℝ) ≤ D := one_le_diskConst
  have hDpos : (0 : ℝ) < D := by linarith
  have hM : (1 : ℝ) ≤ D ^ 3 := by
    calc (1 : ℝ) = 1 ^ 3 := by norm_num
      _ ≤ D ^ 3 := by gcongr
  have hMbnd : ∀ z ∈ ball (2 : ℂ) (3 / 2),
      ‖LFunction χ₁' z * LFunction χ' z * LFunction (χ₁' * χ') z‖ ≤ D ^ 3 :=
    fun z hz => fourfold_disk_bound χ₁' χ' h1 h2 hp' hz
  have hB₁ : (LFunction χ₁' 1).re ≤ D :=
    le_trans (Complex.re_le_norm _) (norm_LFunction_ball_le χ₁' h1 mem_ball_one)
  have hB₂ : (LFunction (χ₁' * χ') 1).re ≤ D :=
    le_trans (Complex.re_le_norm _) (norm_LFunction_ball_le (χ₁' * χ') hp' mem_ball_one)
  exact goldfeld_L_one_lower estermannPositivity χ₁' χ' hsq1' hsq2' h1 h2 hp' hM hMbnd
    hB₁ hB₂ hDpos hDpos hβlo hβhi hzero'
theorem norm_deriv_LFunction_imprim_le {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N)
    (hψ1 : ψ ≠ 1) {σ : ℝ} (hσlo : 7 / 8 ≤ σ) (hσhi : σ ≤ 1) :
    ‖deriv (LFunction ψ) (σ : ℂ)‖ ≤ 8 * diskConst N := by
  have hdC : diskConst N = 27 / 2 * Real.sqrt N * (1 + Real.log N) * N := rfl
  have hsphere : ∀ z ∈ sphere (σ : ℂ) (1 / 8), ‖LFunction ψ z‖ ≤ diskConst N := by
    intro z hz
    rw [mem_sphere, Complex.dist_eq] at hz
    have hzball : z ∈ ball (2 : ℂ) (3 / 2) := by
      rw [mem_ball, Complex.dist_eq]
      calc ‖z - 2‖ = ‖(z - (σ : ℂ)) + ((σ : ℂ) - 2)‖ := by ring_nf
        _ ≤ ‖z - (σ : ℂ)‖ + ‖(σ : ℂ) - 2‖ := norm_add_le _ _
        _ ≤ 1 / 8 + 9 / 8 := by
            rw [hz, show (σ : ℂ) - 2 = ((σ - 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonpos (by linarith)]
            linarith
        _ < 3 / 2 := by norm_num
    exact norm_LFunction_ball_le ψ hψ1 hzball
  have hdcc : DiffContOnCl ℂ (LFunction ψ) (ball (σ : ℂ) (1 / 8)) :=
    (differentiable_LFunction hψ1).diffContOnCl
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ) < 1/8)
    hdcc hsphere
  calc ‖deriv (LFunction ψ) (σ : ℂ)‖ ≤ diskConst N / (1 / 8) := hcauchy
    _ = 8 * diskConst N := by rw [div_div_eq_mul_div]; ring
theorem LFunction_one_re_le_mvt_imprim {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N)
    (hψ1 : ψ ≠ 1) {β : ℝ} (hzero : LFunction ψ (β : ℂ) = 0) (hβlo : 7 / 8 ≤ β) (hβhi : β < 1) :
    (LFunction ψ 1).re ≤ (1 - β) * (8 * diskConst N) := by
  set F' : ℝ → ℂ := fun σ => deriv (LFunction ψ) (σ : ℂ) with hF'def
  have hderiv : ∀ σ ∈ Set.uIcc β (1 : ℝ),
      HasDerivAt (fun t : ℝ => LFunction ψ (t : ℂ)) (F' σ) σ :=
    fun σ _ => (differentiable_LFunction hψ1 (σ : ℂ)).hasDerivAt.comp_ofReal
  have hana : AnalyticOnNhd ℂ (LFunction ψ) Set.univ :=
    (differentiable_LFunction hψ1).differentiableOn.analyticOnNhd isOpen_univ
  have hcontF' : Continuous F' :=
    (continuousOn_univ.mp hana.deriv.continuousOn).comp Complex.continuous_ofReal
  have hint : IntervalIntegrable F' volume β 1 := hcontF'.intervalIntegrable _ _
  have hFTC : (∫ σ in β..(1 : ℝ), F' σ) = LFunction ψ 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
      show ((1 : ℝ) : ℂ) = (1 : ℂ) by norm_num, hzero, sub_zero]
  have hnorm_int : ‖(∫ σ in β..(1 : ℝ), F' σ)‖ ≤ (1 - β) * (8 * diskConst N) := by
    have hbnd : ∀ σ ∈ Set.uIoc β (1 : ℝ), ‖F' σ‖ ≤ 8 * diskConst N := by
      intro σ hσ
      rw [Set.uIoc_of_le hβhi.le, Set.mem_Ioc] at hσ
      exact norm_deriv_LFunction_imprim_le ψ hψ1 (by linarith [hσ.1]) hσ.2
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hbnd
    rwa [abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - β), mul_comm] at h
  calc (LFunction ψ 1).re ≤ ‖LFunction ψ 1‖ := Complex.re_le_norm _
    _ = ‖(∫ σ in β..(1 : ℝ), F' σ)‖ := by rw [hFTC]
    _ ≤ (1 - β) * (8 * diskConst N) := hnorm_int
theorem siegel_zero_free_exceptional {q₁ q : ℕ} [NeZero q₁] [NeZero q]
    (χ₁ : DirichletCharacter ℂ q₁) (χ : DirichletCharacter ℂ q)
    (hp₁ : χ₁.IsPrimitive) (hpχ : χ.IsPrimitive)
    (hsq₁ : χ₁ ^ 2 = 1) (hsqχ : χ ^ 2 = 1) (hχ₁1 : χ₁ ≠ 1) (hχ1 : χ ≠ 1)
    (hdist : ∀ (h : q₁ = q), (h ▸ χ₁) ≠ χ)
    {β₁ : ℝ} (hz₁ : LFunction χ₁ (β₁ : ℂ) = 0) (hβ₁lo : (19 / 20 : ℝ) ≤ β₁) (hβ₁hi : β₁ < 1)
    {β : ℝ} (hzβ : LFunction χ (β : ℂ) = 0) (hβlo : (7 / 8 : ℝ) ≤ β) (hβhi : β < 1) :
    β ≤ 1 - ((1 - β₁) / 4 * (diskConst (q₁ * q) ^ 3) ^ (-(3 * (1 - β₁)))
        / (diskConst (q₁ * q) * diskConst (q₁ * q))) / (8 * diskConst (q₁ * q)) := by
  set N : ℕ := q₁ * q with hNdef
  haveI : NeZero N := ⟨Nat.mul_ne_zero (NeZero.ne q₁) (NeZero.ne q)⟩
  have hdvd : q ∣ N := dvd_mul_left q q₁
  set χ' : DirichletCharacter ℂ N := changeLevel hdvd χ with hχ'
  have h2 : χ' ≠ 1 := changeLevel_ne_one hdvd hpχ hχ1
  set D : ℝ := diskConst N with hDdef
  have hDpos : (0 : ℝ) < D := lt_of_lt_of_le zero_lt_one one_le_diskConst
  set G : ℝ := (1 - β₁) / 4 * (D ^ 3) ^ (-(3 * (1 - β₁))) / (D * D) with hGdef
  have hlow : G ≤ (LFunction χ' 1).re :=
    siegel_L_one_exceptional χ₁ χ hp₁ hpχ hsq₁ hsqχ hχ₁1 hχ1 hdist hz₁ hβ₁lo hβ₁hi
  have hzβ' : LFunction χ' (β : ℂ) = 0 := by
    rw [hχ', LFunction_changeLevel hdvd χ (Or.inl hχ1), hzβ, zero_mul]
  have hup : (LFunction χ' 1).re ≤ (1 - β) * (8 * D) :=
    LFunction_one_re_le_mvt_imprim χ' h2 hzβ' hβlo hβhi
  have hcomb : G ≤ (1 - β) * (8 * D) := le_trans hlow hup
  have h8D : (0 : ℝ) < 8 * D := by positivity
  have hfin : G / (8 * D) ≤ 1 - β := by rw [div_le_iff₀ h8D]; linarith [hcomb]
  linarith [hfin]
end Salt.SW
end

-- Salt.Maynard.Mertens
section
open Finset ArithmeticFunction
namespace Salt.Maynard
theorem divisors_eq_filter_Ioc {n N : ℕ} (hn : 0 < n) (hnN : n ≤ N) :
    n.divisors = (Finset.Ioc 0 N).filter (· ∣ n) := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨hd, _⟩
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hn
    have hdn : d ≤ n := Nat.le_of_dvd hn hd
    exact ⟨⟨hdpos, hdn.trans hnN⟩, hd⟩
  · rintro ⟨⟨_, _⟩, hd⟩
    exact ⟨hd, hn.ne'⟩
theorem sum_log_eq_sum_vonMangoldt_mul_div (N : ℕ) :
    ∑ n ∈ Finset.Ioc 0 N, Real.log n
      = ∑ d ∈ Finset.Ioc 0 N, Λ d * ((N / d : ℕ) : ℝ) := by
  have hstep : ∑ n ∈ Finset.Ioc 0 N, Real.log n
      = ∑ n ∈ Finset.Ioc 0 N, ∑ d ∈ Finset.Ioc 0 N,
          (if d ∣ n then Λ d else 0) := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [Finset.mem_Ioc] at hn
    rw [← ArithmeticFunction.vonMangoldt_sum (n := n),
      divisors_eq_filter_Ioc hn.1 hn.2, Finset.sum_filter]
  rw [hstep, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.sum_filter, Finset.sum_const, Nat.Ioc_filter_dvd_card_eq_div,
    nsmul_eq_mul, mul_comm]
theorem sum_log_le (N : ℕ) :
    ∑ n ∈ Finset.Ioc 0 N, Real.log n ≤ (N : ℝ) * Real.log N := by
  have hle : ∑ n ∈ Finset.Ioc 0 N, Real.log n
      ≤ ∑ _n ∈ Finset.Ioc 0 N, Real.log N := by
    apply Finset.sum_le_sum
    intro n hn
    rw [Finset.mem_Ioc] at hn
    apply Real.log_le_log (by exact_mod_cast hn.1)
    exact_mod_cast hn.2
  rw [Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul] at hle
  exact hle
theorem cast_div_ge {N d : ℕ} (hd : 0 < d) :
    (N : ℝ) / d - 1 ≤ ((N / d : ℕ) : ℝ) := by
  have hdm := Nat.div_add_mod N d
  have hlt := Nat.mod_lt N hd
  have hnat : N ≤ d * (N / d) + d := by omega
  have hcast : (N : ℝ) ≤ (d : ℝ) * ((N / d : ℕ) : ℝ) + d := by exact_mod_cast hnat
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  rw [sub_le_iff_le_add]
  rw [div_le_iff₀ hdr]
  nlinarith [hcast]
theorem sum_vonMangoldt_eq_psi (N : ℕ) :
    ∑ d ∈ Finset.Ioc 0 N, Λ d = Chebyshev.psi (N : ℝ) := by
  rw [Chebyshev.psi, Nat.floor_natCast]
theorem sum_vonMangoldt_div_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ d ∈ Finset.Ioc 0 N, Λ d / d ≤ Real.log N + (Real.log 4 + 4) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hlow : (N : ℝ) * (∑ d ∈ Finset.Ioc 0 N, Λ d / d)
        - (∑ d ∈ Finset.Ioc 0 N, Λ d)
      ≤ ∑ d ∈ Finset.Ioc 0 N, Λ d * ((N / d : ℕ) : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro d hd
    rw [Finset.mem_Ioc] at hd
    have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
    have hge : (N : ℝ) / d - 1 ≤ ((N / d : ℕ) : ℝ) := cast_div_ge hd.1
    have hdr : (0 : ℝ) < d := by exact_mod_cast hd.1
    have : (N : ℝ) * (Λ d / d) - Λ d = Λ d * ((N : ℝ) / d - 1) := by
      have hdne : (d : ℝ) ≠ 0 := hdr.ne'
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hge hΛ
  have hstep1 : ∑ d ∈ Finset.Ioc 0 N, Λ d * ((N / d : ℕ) : ℝ) ≤ (N : ℝ) * Real.log N := by
    rw [← sum_log_eq_sum_vonMangoldt_mul_div]
    exact sum_log_le N
  have hpsi : ∑ d ∈ Finset.Ioc 0 N, Λ d ≤ (Real.log 4 + 4) * N := by
    rw [sum_vonMangoldt_eq_psi]
    exact Chebyshev.psi_le_const_mul_self hNr.le
  have hcomb : (N : ℝ) * (∑ d ∈ Finset.Ioc 0 N, Λ d / d)
      ≤ (N : ℝ) * Real.log N + (Real.log 4 + 4) * N := by
    calc (N : ℝ) * (∑ d ∈ Finset.Ioc 0 N, Λ d / d)
        = ((N : ℝ) * (∑ d ∈ Finset.Ioc 0 N, Λ d / d)
            - ∑ d ∈ Finset.Ioc 0 N, Λ d) + ∑ d ∈ Finset.Ioc 0 N, Λ d := by ring
      _ ≤ (N : ℝ) * Real.log N + (Real.log 4 + 4) * N := by
            have := hlow.trans hstep1
            linarith [hpsi]
  rw [← le_div_iff₀' hNr] at hcomb
  have heq : ((N : ℝ) * Real.log N + (Real.log 4 + 4) * N) / N
      = Real.log N + (Real.log 4 + 4) := by
    field_simp
  exact hcomb.trans (le_of_eq heq)
theorem filter_prime_range_eq_Ioc (N : ℕ) :
    (Finset.range (N + 1)).filter Nat.Prime = (Finset.Ioc 0 N).filter Nat.Prime := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
  constructor
  · rintro ⟨hlt, hp⟩; exact ⟨⟨hp.pos, by omega⟩, hp⟩
  · rintro ⟨⟨_, hle⟩, hp⟩; exact ⟨by omega, hp⟩
theorem sum_log_div_prime_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log p / p
      ≤ Real.log N + (Real.log 4 + 4) := by
  rw [filter_prime_range_eq_Ioc]
  refine le_trans ?_ (sum_vonMangoldt_div_le hN)
  have hsub : (Finset.Ioc 0 N).filter Nat.Prime ⊆ Finset.Ioc 0 N := Finset.filter_subset _ _
  have hcongr : ∑ p ∈ (Finset.Ioc 0 N).filter Nat.Prime, Real.log p / p
      = ∑ p ∈ (Finset.Ioc 0 N).filter Nat.Prime, Λ p / p := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp.2]
  rw [hcongr]
  apply Finset.sum_le_sum_of_subset_of_nonneg hsub
  intro d _ _
  have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
  positivity
open MeasureTheory Set intervalIntegral
noncomputable def mF (t : ℝ) : ℝ := (Real.log t)⁻¹
noncomputable def mC (k : ℕ) : ℝ := if k.Prime then Real.log k / k else 0
theorem mC_zero : mC 0 = 0 := by simp [mC, Nat.not_prime_zero]
theorem mC_one : mC 1 = 0 := by simp [mC, Nat.not_prime_one]
theorem mC_nonneg (k : ℕ) : 0 ≤ mC k := by
  unfold mC
  split
  · rename_i hp
    have : (1 : ℝ) ≤ k := by exact_mod_cast hp.one_lt.le
    have h0 : (0 : ℝ) ≤ Real.log k := Real.log_nonneg this
    positivity
  · exact le_refl 0
theorem hasDerivAt_mF {x : ℝ} (hx : 2 ≤ x) :
    HasDerivAt mF (-(x * Real.log x ^ 2)⁻¹) x := by
  have hx0 : x ≠ 0 := by positivity
  have hxlog : Real.log x ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by linarith) (by linarith)
  have h1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0
  have h2 : HasDerivAt (fun t => (Real.log t)⁻¹) (-x⁻¹ / (Real.log x) ^ 2) x := h1.inv hxlog
  have heq : -x⁻¹ / (Real.log x) ^ 2 = -(x * Real.log x ^ 2)⁻¹ := by
    field_simp
  rw [heq] at h2
  exact h2
theorem differentiableAt_mF {x : ℝ} (hx : 2 ≤ x) : DifferentiableAt ℝ mF x :=
  (hasDerivAt_mF hx).differentiableAt
theorem deriv_mF {x : ℝ} (hx : 2 ≤ x) : deriv mF x = -(x * Real.log x ^ 2)⁻¹ :=
  (hasDerivAt_mF hx).deriv
theorem integrableOn_deriv_mF (N : ℕ) :
    IntegrableOn (deriv mF) (Set.Icc 2 (N : ℝ)) := by
  have hne0 : ∀ t ∈ Set.Icc (2 : ℝ) N, t ≠ 0 := by
    intro t ht; simp only [Set.mem_Icc] at ht; linarith [ht.1]
  have hcont : ContinuousOn (fun t : ℝ => -(t * Real.log t ^ 2)⁻¹) (Set.Icc 2 (N : ℝ)) := by
    have hlogcont : ContinuousOn (fun t : ℝ => Real.log t) (Set.Icc 2 (N : ℝ)) :=
      continuousOn_id.log hne0
    have hbase : ContinuousOn (fun t : ℝ => t * Real.log t ^ 2) (Set.Icc 2 (N : ℝ)) :=
      continuousOn_id.mul (hlogcont.pow 2)
    apply ContinuousOn.neg
    apply hbase.inv₀
    intro t ht
    simp only [Set.mem_Icc] at ht
    have hlog : Real.log t ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one (by linarith [ht.1]) (by linarith [ht.1])
    have ht0 : (0 : ℝ) < t := by linarith [ht.1]
    positivity
  have hint : IntegrableOn (fun t : ℝ => -(t * Real.log t ^ 2)⁻¹) (Set.Icc 2 (N : ℝ)) :=
    hcont.integrableOn_compact isCompact_Icc
  apply hint.congr_fun _ measurableSet_Icc
  intro t ht
  simp only [Set.mem_Icc] at ht
  rw [deriv_mF ht.1]
theorem sum_mC_Icc_eq (M : ℕ) :
    ∑ k ∈ Finset.Icc 0 M, mC k
      = ∑ p ∈ (Finset.range (M + 1)).filter Nat.Prime, Real.log p / p := by
  have hset : (Finset.Icc 0 M) = Finset.range (M + 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_range]; omega
  rw [hset]
  unfold mC
  rw [Finset.sum_filter]
theorem sum_mC_Icc_nonneg (M : ℕ) : 0 ≤ ∑ k ∈ Finset.Icc 0 M, mC k :=
  Finset.sum_nonneg (fun k _ => mC_nonneg k)
theorem sum_mC_Icc_le {M : ℕ} (hM : 1 ≤ M) :
    ∑ k ∈ Finset.Icc 0 M, mC k ≤ Real.log M + (Real.log 4 + 4) := by
  rw [sum_mC_Icc_eq]
  exact sum_log_div_prime_le hM
theorem continuousOn_inv_tlog {N : ℕ} (hN : 2 ≤ N) :
    ContinuousOn (fun t : ℝ => (t * Real.log t)⁻¹) (Set.uIcc 2 (N : ℝ)) := by
  have hle : (2 : ℝ) ≤ N := by exact_mod_cast hN
  rw [Set.uIcc_of_le hle]
  have hne0 : ∀ t ∈ Set.Icc (2 : ℝ) N, t ≠ 0 := by
    intro t ht; simp only [Set.mem_Icc] at ht; linarith [ht.1]
  apply ContinuousOn.inv₀ (continuousOn_id.mul (continuousOn_id.log hne0))
  intro t ht
  simp only [Set.mem_Icc] at ht
  have hlog : Real.log t ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by linarith [ht.1]) (by linarith [ht.1])
  have ht0 : (0 : ℝ) < t := by linarith [ht.1]
  exact mul_ne_zero ht0.ne' hlog
theorem continuousOn_inv_tlogsq {N : ℕ} (hN : 2 ≤ N) :
    ContinuousOn (fun t : ℝ => (t * Real.log t ^ 2)⁻¹) (Set.uIcc 2 (N : ℝ)) := by
  have hle : (2 : ℝ) ≤ N := by exact_mod_cast hN
  rw [Set.uIcc_of_le hle]
  have hne0 : ∀ t ∈ Set.Icc (2 : ℝ) N, t ≠ 0 := by
    intro t ht; simp only [Set.mem_Icc] at ht; linarith [ht.1]
  apply ContinuousOn.inv₀ (continuousOn_id.mul ((continuousOn_id.log hne0).pow 2))
  intro t ht
  simp only [Set.mem_Icc] at ht
  have hlog : Real.log t ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by linarith [ht.1]) (by linarith [ht.1])
  have ht0 : (0 : ℝ) < t := by linarith [ht.1]
  exact mul_ne_zero ht0.ne' (pow_ne_zero 2 hlog)
theorem integral_inv_tlog {N : ℕ} (hN : 2 ≤ N) :
    ∫ t in (2 : ℝ)..N, (t * Real.log t)⁻¹
      = Real.log (Real.log N) - Real.log (Real.log 2) := by
  have hle : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hcont := continuousOn_inv_tlog hN
  have hderiv : ∀ x ∈ Set.uIcc (2 : ℝ) N,
      HasDerivAt (fun t => Real.log (Real.log t)) ((x * Real.log x)⁻¹) x := by
    intro x hx
    rw [Set.uIcc_of_le hle, Set.mem_Icc] at hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have hlogpos : 0 < Real.log x := Real.log_pos (by linarith [hx.1])
    have hlogne : Real.log x ≠ 0 := ne_of_gt hlogpos
    have hinner : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0
    have houter : HasDerivAt Real.log (Real.log x)⁻¹ (Real.log x) := Real.hasDerivAt_log hlogne
    have hcomp := houter.comp x hinner
    have hval : (Real.log x)⁻¹ * x⁻¹ = (x * Real.log x)⁻¹ := by rw [mul_inv]; ring
    rw [hval] at hcomp
    exact hcomp
  have key := integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  simpa using key
theorem integral_inv_tlogsq {N : ℕ} (hN : 2 ≤ N) :
    ∫ t in (2 : ℝ)..N, (t * Real.log t ^ 2)⁻¹
      = (Real.log 2)⁻¹ - (Real.log N)⁻¹ := by
  have hle : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hcont := continuousOn_inv_tlogsq hN
  have hderiv : ∀ x ∈ Set.uIcc (2 : ℝ) N,
      HasDerivAt (fun t => -(Real.log t)⁻¹) ((x * Real.log x ^ 2)⁻¹) x := by
    intro x hx
    rw [Set.uIcc_of_le hle, Set.mem_Icc] at hx
    have hx2 : (2 : ℝ) ≤ x := hx.1
    have h := (hasDerivAt_mF hx2).neg
    rwa [neg_neg] at h
  have key := integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [key]; ring
theorem sum_inv_prime_le_aux {N : ℕ} (hN : 2 ≤ N) :
    ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (1 : ℝ) / p
      ≤ Real.log (Real.log N)
        + (1 + 2 * (Real.log 4 + 4) / Real.log 2 - Real.log (Real.log 2)) := by
  have hle : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogNpos : 0 < Real.log N := Real.log_pos (by linarith)
  have hlog2N : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hle
  set c₀ : ℝ := Real.log 4 + 4 with hc₀
  have hc₀nn : 0 ≤ c₀ := by
    rw [hc₀]; have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4); linarith
  have habel := sum_mul_eq_sub_integral_mul₁ mC mC_zero mC_one (N : ℝ)
    (fun t ht => differentiableAt_mF (by simp only [Set.mem_Icc] at ht; exact ht.1))
    (integrableOn_deriv_mF N)
  rw [Nat.floor_natCast] at habel
  have hLHS : ∑ k ∈ Finset.Icc 0 N, mF k * mC k
      = ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (1 : ℝ) / p := by
    have hIcc : (Finset.Icc 0 N) = Finset.range (N + 1) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_range]; omega
    rw [hIcc, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    unfold mF mC
    by_cases hk : k.Prime
    · simp only [hk, if_true]
      have hk2 : (1 : ℝ) < k := by exact_mod_cast hk.one_lt
      have hlogk : Real.log k ≠ 0 := ne_of_gt (Real.log_pos hk2)
      field_simp
    · simp only [hk, if_false, mul_zero]
  rw [hLHS] at habel
  rw [habel]
  set B : ℝ := ∑ k ∈ Finset.Icc 0 N, mC k with hB
  have hBle : B ≤ Real.log N + c₀ := sum_mC_Icc_le (by omega)
  have hBnn : 0 ≤ B := sum_mC_Icc_nonneg N
  have hT1 : mF (N : ℝ) * B ≤ 1 + c₀ / Real.log 2 := by
    have hmul : mF (N : ℝ) * B ≤ (Real.log N)⁻¹ * (Real.log N + c₀) := by
      rw [mF]; exact mul_le_mul_of_nonneg_left hBle (by positivity)
    have hsimp : (Real.log N)⁻¹ * (Real.log N + c₀) = 1 + c₀ / Real.log N := by
      field_simp
    have hfrac : c₀ / Real.log N ≤ c₀ / Real.log 2 :=
      div_le_div_of_nonneg_left hc₀nn hlog2pos hlog2N
    rw [hsimp] at hmul; linarith
  set S : ℝ → ℝ := fun t => ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, mC k with hS
  have hgint : IntegrableOn (fun t => deriv mF t * S t) (Set.Ioc 2 (N : ℝ)) :=
    (integrableOn_mul_sum_Icc mC (m := 0) (by norm_num) (integrableOn_deriv_mF N)).mono_set
      Set.Ioc_subset_Icc_self
  have hUcont : ContinuousOn
      (fun t : ℝ => (t * Real.log t ^ 2)⁻¹ * (Real.log t + c₀)) (Set.Icc 2 (N : ℝ)) := by
    have h1 : ContinuousOn (fun t : ℝ => (t * Real.log t ^ 2)⁻¹) (Set.Icc 2 (N : ℝ)) := by
      have := continuousOn_inv_tlogsq hN; rwa [Set.uIcc_of_le hle] at this
    have hne0 : ∀ t ∈ Set.Icc (2 : ℝ) N, t ≠ 0 := by
      intro t ht; simp only [Set.mem_Icc] at ht; linarith [ht.1]
    exact h1.mul ((continuousOn_id.log hne0).add continuousOn_const)
  have hUint : IntegrableOn
      (fun t : ℝ => (t * Real.log t ^ 2)⁻¹ * (Real.log t + c₀)) (Set.Ioc 2 (N : ℝ)) :=
    (hUcont.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hpt : ∀ t ∈ Set.Ioc 2 (N : ℝ),
      -((t * Real.log t ^ 2)⁻¹ * (Real.log t + c₀)) ≤ deriv mF t * S t := by
    intro t ht
    simp only [Set.mem_Ioc] at ht
    have ht2 : (2 : ℝ) ≤ t := le_of_lt ht.1
    have ht0 : (0 : ℝ) < t := by linarith
    have hlogt : 0 < Real.log t := Real.log_pos (by linarith)
    have hinvnn : (0 : ℝ) ≤ (t * Real.log t ^ 2)⁻¹ := by positivity
    have hfloor1 : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by exact_mod_cast (by linarith : (1 : ℝ) ≤ t))
    have hfloorpos : (0 : ℝ) < (⌊t⌋₊ : ℝ) := by exact_mod_cast hfloor1
    have hSbound : S t ≤ Real.log t + c₀ := by
      rw [hS]
      refine (sum_mC_Icc_le hfloor1).trans ?_
      have : Real.log (⌊t⌋₊ : ℝ) ≤ Real.log t :=
        Real.log_le_log hfloorpos (Nat.floor_le ht0.le)
      linarith
    have hderiv : deriv mF t = -(t * Real.log t ^ 2)⁻¹ := deriv_mF ht2
    rw [hderiv]
    have hkey : (t * Real.log t ^ 2)⁻¹ * S t
        ≤ (t * Real.log t ^ 2)⁻¹ * (Real.log t + c₀) :=
      mul_le_mul_of_nonneg_left hSbound hinvnn
    nlinarith [hkey]
  have hmono : (∫ t in Set.Ioc 2 (N : ℝ), -((t * Real.log t ^ 2)⁻¹ * (Real.log t + c₀)))
      ≤ ∫ t in Set.Ioc 2 (N : ℝ), deriv mF t * S t := by
    refine setIntegral_mono_on ?_ hgint measurableSet_Ioc hpt
    exact hUint.neg
  rw [MeasureTheory.integral_neg] at hmono
  have hUeval : ∫ t in Set.Ioc 2 (N : ℝ), (t * Real.log t ^ 2)⁻¹ * (Real.log t + c₀)
      = (Real.log (Real.log N) - Real.log (Real.log 2))
        + c₀ * ((Real.log 2)⁻¹ - (Real.log N)⁻¹) := by
    rw [← intervalIntegral.integral_of_le hle]
    have hsplit : ∫ t in (2 : ℝ)..N, (t * Real.log t ^ 2)⁻¹ * (Real.log t + c₀)
        = ∫ t in (2 : ℝ)..N, ((t * Real.log t)⁻¹ + c₀ * (t * Real.log t ^ 2)⁻¹) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hle, Set.mem_Icc] at ht
      have ht0 : (0 : ℝ) < t := by linarith [ht.1]
      have hlog : Real.log t ≠ 0 :=
        Real.log_ne_zero_of_pos_of_ne_one (by linarith [ht.1]) (by linarith [ht.1])
      field_simp
    rw [hsplit, intervalIntegral.integral_add (continuousOn_inv_tlog hN).intervalIntegrable
      ((continuousOn_inv_tlogsq hN).intervalIntegrable.const_mul c₀),
      intervalIntegral.integral_const_mul, integral_inv_tlog hN, integral_inv_tlogsq hN]
  have hIbound : -(∫ t in Set.Ioc 2 (N : ℝ), deriv mF t * S t)
      ≤ (Real.log (Real.log N) - Real.log (Real.log 2))
        + c₀ * ((Real.log 2)⁻¹ - (Real.log N)⁻¹) := by
    rw [← hUeval]; linarith [hmono]
  have hcNpos : 0 ≤ c₀ * (Real.log N)⁻¹ := by positivity
  have hc2 : c₀ * (Real.log 2)⁻¹ = c₀ / Real.log 2 := by rw [div_eq_mul_inv]
  have hmix : c₀ * ((Real.log 2)⁻¹ - (Real.log N)⁻¹) ≤ c₀ / Real.log 2 := by
    rw [mul_sub, hc2]; linarith [hcNpos]
  have hInt_eq : (∫ t in Set.Ioc 2 (N : ℝ),
        deriv mF t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, mC k)
      = ∫ t in Set.Ioc 2 (N : ℝ), deriv mF t * S t := rfl
  rw [hInt_eq, mul_div_assoc]
  linarith [hT1, hIbound, hmix]
theorem sum_inv_prime_le :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 : ℝ) / p
        ≤ Real.log (Real.log n) + C :=
  ⟨1 + 2 * (Real.log 4 + 4) / Real.log 2 - Real.log (Real.log 2),
    fun _n hn => sum_inv_prime_le_aux hn⟩
theorem sum_Icc_telescope {m : ℕ} (hm : 2 ≤ m) :
    ∑ k ∈ Finset.Icc 2 m, ((1 : ℝ) / ((k : ℝ) - 1) - 1 / k) = 1 - 1 / m := by
  induction m, hm using Nat.le_induction with
  | base => rw [Finset.Icc_self, Finset.sum_singleton]; norm_num
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have hm0 : (0 : ℝ) < m := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have hm0' : (m : ℝ) ≠ 0 := ne_of_gt hm0
    have hm1' : (m : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    rw [show ((m : ℝ) + 1 - 1) = (m : ℝ) by ring]
    field_simp
    ring
theorem sum_inv_prime_sub_one_le :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 : ℝ) / (p - 1)
        ≤ Real.log (Real.log n) + C := by
  obtain ⟨C, hC⟩ := sum_inv_prime_le
  refine ⟨C + 1, fun n hn => ?_⟩
  have hmain := hC n hn
  have hsplit : ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 : ℝ) / (p - 1)
      = (∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 : ℝ) / p)
        + ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime,
            ((1 : ℝ) / ((p : ℝ) - 1) - 1 / p) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun p _ => by ring)
  rw [hsplit]
  have htail : ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime,
      ((1 : ℝ) / ((p : ℝ) - 1) - 1 / p) ≤ 1 := by
    have hsub : (Finset.range (n + 1)).filter Nat.Prime ⊆ Finset.Icc 2 n := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_range] at hp
      rw [Finset.mem_Icc]
      exact ⟨hp.2.two_le, by omega⟩
    have hnn : ∀ k ∈ Finset.Icc 2 n, 0 ≤ (1 : ℝ) / ((k : ℝ) - 1) - 1 / k := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk.1
      have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
      have hkk : (k : ℝ) - 1 ≤ k := by linarith
      have := one_div_le_one_div_of_le hk1 hkk
      linarith
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k hk _ => hnn k hk)).trans ?_
    rw [sum_Icc_telescope hn]
    have hnpos : (0 : ℝ) < n := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    linarith
  linarith [hmain, htail]
end Salt.Maynard
end

-- Salt.BrunLower.MertensWindow
section
open Finset ArithmeticFunction MeasureTheory Set intervalIntegral
namespace Salt.BrunLower
open Salt.Maynard
theorem sum_log_eq_log_factorial (N : ℕ) :
    ∑ n ∈ Finset.Ioc 0 N, Real.log n = Real.log (Nat.factorial N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le N), ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity)]
    ring
theorem sum_vonMangoldt_div_ge {N : ℕ} (hN : 1 ≤ N) :
    Real.log N - 1 ≤ ∑ d ∈ Finset.Ioc 0 N, Λ d / d := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hstir : (N : ℝ) * Real.log N - N ≤ Real.log (Nat.factorial N : ℝ) := by
    have h := Stirling.le_log_factorial_stirling (n := N) (by omega)
    have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
    have hpi : 0 ≤ Real.log (2 * Real.pi) := by
      apply Real.log_nonneg
      have := Real.pi_gt_three; linarith
    linarith
  rw [← sum_log_eq_log_factorial, sum_log_eq_sum_vonMangoldt_mul_div] at hstir
  have hup : ∑ d ∈ Finset.Ioc 0 N, Λ d * ((N / d : ℕ) : ℝ)
      ≤ (N : ℝ) * ∑ d ∈ Finset.Ioc 0 N, Λ d / d := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d hd
    rw [Finset.mem_Ioc] at hd
    have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
    have hdr : (0 : ℝ) < d := by exact_mod_cast hd.1
    have hfloor : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := Nat.cast_div_le
    calc Λ d * ((N / d : ℕ) : ℝ) ≤ Λ d * ((N : ℝ) / d) :=
          mul_le_mul_of_nonneg_left hfloor hΛ
      _ = (N : ℝ) * (Λ d / d) := by ring
  have hcomb : (N : ℝ) * Real.log N - N ≤ (N : ℝ) * ∑ d ∈ Finset.Ioc 0 N, Λ d / d :=
    le_trans hstir hup
  have hfac : (N : ℝ) * (Real.log N - 1) ≤ (N : ℝ) * ∑ d ∈ Finset.Ioc 0 N, Λ d / d := by
    linarith only [hup, hstir]
  exact le_of_mul_le_mul_left hfac hNr
private noncomputable def lsF (t : ℝ) : ℝ := Real.log t / t ^ 2
private noncomputable def lsG (t : ℝ) : ℝ := -(1 + Real.log t) / t
private theorem hasDerivAt_lsG {x : ℝ} (hx : 0 < x) : HasDerivAt lsG (lsF x) x := by
  have hx0 : x ≠ 0 := hx.ne'
  have h1 : HasDerivAt (fun t => -(1 + Real.log t)) (-x⁻¹) x :=
    ((Real.hasDerivAt_log hx0).const_add (1 : ℝ)).neg
  have h2 : HasDerivAt (fun t : ℝ => t⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx0
  have hprod := h1.mul h2
  have heq : -x⁻¹ * x⁻¹ + -(1 + Real.log x) * -(x ^ 2)⁻¹ = lsF x := by
    rw [lsF]; field_simp; ring
  have hmain : HasDerivAt (fun t => -(1 + Real.log t) * t⁻¹) (lsF x) x := by
    rw [← heq]; exact hprod
  have hg : lsG = fun t => -(1 + Real.log t) * t⁻¹ := by
    funext t; rw [lsG]; ring
  rw [hg]; exact hmain
private theorem hasDerivAt_lsF {x : ℝ} (hx : 0 < x) :
    HasDerivAt lsF ((x⁻¹ * x ^ 2 - Real.log x * (2 * x)) / (x ^ 2) ^ 2) x := by
  have hc : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'
  have hd : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hd0 : x ^ 2 ≠ 0 := by positivity
  exact hc.div hd hd0
private theorem antitoneOn_lsF {b : ℝ} : AntitoneOn lsF (Set.Icc 2 b) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc 2 b)
  · apply ContinuousOn.div (continuousOn_id.log ?_) (continuousOn_id.pow 2) ?_
    · intro t ht; simp only [Set.mem_Icc] at ht
      exact (by linarith [ht.1] : (0:ℝ) < t).ne'
    · intro t ht; simp only [Set.mem_Icc] at ht
      have : (0:ℝ) < t := by linarith [ht.1]
      exact pow_ne_zero 2 this.ne'
  · rw [interior_Icc]
    intro x hx
    rw [Set.mem_Ioo] at hx
    have hx0 : (0:ℝ) < x := by linarith [hx.1]
    exact (hasDerivAt_lsF hx0).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc, Set.mem_Ioo] at hx
    have hx0 : (0:ℝ) < x := by linarith [hx.1]
    rw [(hasDerivAt_lsF hx0).deriv]
    apply div_nonpos_of_nonpos_of_nonneg
    · have hlog : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx.1.le
      have hl2 : (0.6931471803:ℝ) < Real.log 2 := Real.log_two_gt_d9
      have hxx : x⁻¹ * x ^ 2 = x := by field_simp
      rw [hxx]
      linarith only [mul_pos hx0 (by linarith [hlog, hl2] : (0 : ℝ) < 2 * Real.log x - 1)]
    · positivity
private theorem continuousOn_lsF {b : ℝ} (hb : 2 ≤ b) :
    ContinuousOn lsF (Set.uIcc 2 b) := by
  rw [Set.uIcc_of_le hb]
  apply ContinuousOn.div (continuousOn_id.log ?_) (continuousOn_id.pow 2) ?_
  · intro t ht; simp only [Set.mem_Icc] at ht
    exact (by linarith [ht.1] : (0:ℝ) < t).ne'
  · intro t ht; simp only [Set.mem_Icc] at ht
    have : (0:ℝ) < t := by linarith [ht.1]
    exact pow_ne_zero 2 this.ne'
private theorem integral_lsF {b : ℝ} (hb : 2 ≤ b) :
    ∫ x in (2:ℝ)..b, lsF x = lsG b - lsG 2 := by
  have hderiv : ∀ x ∈ Set.uIcc (2:ℝ) b, HasDerivAt lsG (lsF x) x := by
    intro x hx
    rw [Set.uIcc_of_le hb, Set.mem_Icc] at hx
    exact hasDerivAt_lsG (by linarith [hx.1])
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (continuousOn_lsF hb).intervalIntegrable
theorem sum_lsF_le (N : ℕ) : ∑ n ∈ Finset.Ioc 1 N, lsF n ≤ 5/4 := by
  have hlog2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hlsF2 : lsF ((2:ℕ):ℝ) ≤ 1/4 := by
    rw [lsF]; push_cast
    rw [div_le_iff₀ (by norm_num)]; linarith only [hlog2]
  rcases le_or_gt N 2 with hN | hN
  · interval_cases N
    · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]; norm_num
    · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]; norm_num
    · rw [show Finset.Ioc 1 2 = {2} by rfl, Finset.sum_singleton]; linarith
  · have hsplit : ∑ n ∈ Finset.Ioc 1 N, lsF n
        = lsF ((2:ℕ):ℝ) + ∑ n ∈ Finset.Ioc 2 N, lsF n := by
      rw [← Finset.sum_Ioc_consecutive (fun i => lsF (i:ℝ))
        (by norm_num : (1:ℕ) ≤ 2) (by omega : (2:ℕ) ≤ N)]
      rw [show Finset.Ioc 1 2 = {2} by rfl, Finset.sum_singleton]
    have hmap : Finset.Ioc 2 N
        = (Finset.Ico 2 N).map ⟨fun i => i + 1, fun a b h => by simpa using h⟩ := by
      ext n
      simp only [Finset.mem_Ioc, Finset.mem_map, Finset.mem_Ico]
      change 2 < n ∧ n ≤ N ↔ ∃ i : ℕ, (2 ≤ i ∧ i < N) ∧ i + 1 = n
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨n - 1, ⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨i, ⟨h1, h2⟩, rfl⟩; omega
    have hreindex : ∑ n ∈ Finset.Ioc 2 N, lsF (n:ℝ)
        = ∑ i ∈ Finset.Ico 2 N, lsF ((i + 1 : ℕ) : ℝ) := by
      rw [hmap, Finset.sum_map]; rfl
    have hcomp : ∑ i ∈ Finset.Ico 2 N, lsF ((i + 1 : ℕ) : ℝ) ≤ ∫ x in (2:ℝ)..(N:ℝ), lsF x :=
      AntitoneOn.sum_le_integral_Ico (by omega : (2:ℕ) ≤ N) antitoneOn_lsF
    have hint : (∫ x in (2:ℝ)..(N:ℝ), lsF x) ≤ (1 + Real.log 2)/2 := by
      rw [integral_lsF (by exact_mod_cast (by omega : (2:ℕ) ≤ N))]
      have hN2 : (2:ℝ) ≤ N := by exact_mod_cast (by omega : (2:ℕ) ≤ N)
      have hlsGN : lsG (N:ℝ) ≤ 0 := by
        rw [lsG]
        apply div_nonpos_of_nonpos_of_nonneg
        · have := Real.log_nonneg (by linarith : (1:ℝ) ≤ N); linarith
        · linarith
      have hg2 : lsG 2 = -(1 + Real.log 2)/2 := by rw [lsG]
      rw [hg2]; linarith
    rw [hsplit, hreindex]
    linarith [hcomp.trans hint, hlsF2]
theorem sum_vonMangoldt_div_le_prime (N : ℕ) :
    ∑ d ∈ Finset.Ioc 0 N, Λ d / d
      ≤ (∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log p / p) + 5/2 := by
  set P := (Finset.range (N + 1)).filter Nat.Prime with hP
  have hsplit : ∑ d ∈ Finset.Ioc 0 N, Λ d / d
      = (∑ d ∈ (Finset.Ioc 0 N).filter Nat.Prime, Λ d / d)
        + ∑ d ∈ (Finset.Ioc 0 N).filter (fun d => ¬ Nat.Prime d), Λ d / d :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hprime : ∑ d ∈ (Finset.Ioc 0 N).filter Nat.Prime, Λ d / d
      = ∑ p ∈ P, Real.log p / p := by
    rw [hP, ← filter_prime_range_eq_Ioc]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp.2]
  rw [hsplit, hprime]
  suffices hstrip : ∑ d ∈ (Finset.Ioc 0 N).filter (fun d => ¬ Nat.Prime d), Λ d / d ≤ 5/2 by
    linarith [hstrip]
  set S' := (Finset.Ioc 0 N).filter (fun d => ¬ Nat.Prime d) with hS'
  set T := P ×ˢ Finset.Icc 2 N with hT
  set φ : ℕ × ℕ → ℕ := fun pk => pk.1 ^ pk.2 with hφ
  have hzero : ∑ d ∈ S', Λ d / d = ∑ d ∈ S'.filter (fun d => Λ d ≠ 0), Λ d / d := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro d hd hd'
    simp only [Finset.mem_filter, not_and, not_not] at hd'
    rw [hd' hd, zero_div]
  have hsub : S'.filter (fun d => Λ d ≠ 0) ⊆ T.image φ := by
    intro d hd
    rw [Finset.mem_filter, hS', Finset.mem_filter, Finset.mem_Ioc] at hd
    obtain ⟨⟨⟨hd0, hdN⟩, hdnp⟩, hdΛ⟩ := hd
    have hpp : IsPrimePow d := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hdΛ
    have hd1 : d ≠ 1 := by
      rintro rfl; exact hdΛ (by simp [ArithmeticFunction.vonMangoldt_apply_one])
    have hpprime : (d.minFac).Prime := Nat.minFac_prime hd1
    have hpk : d.minFac ^ (d.factorization d.minFac) = d := hpp.minFac_pow_factorization_eq
    have hk2 : 2 ≤ d.factorization d.minFac := by
      rcases Nat.lt_or_ge (d.factorization d.minFac) 2 with h | h
      · interval_cases hkk : d.factorization d.minFac
        · rw [pow_zero] at hpk; exact absurd hpk.symm hd1
        · rw [pow_one] at hpk; rw [hpk] at hpprime; exact absurd hpprime hdnp
      · exact h
    have hkN : d.factorization d.minFac ≤ N := by
      have h1 : d.factorization d.minFac < 2 ^ (d.factorization d.minFac) :=
        (d.factorization d.minFac).lt_two_pow_self
      have h2 : 2 ^ (d.factorization d.minFac) ≤ d.minFac ^ (d.factorization d.minFac) :=
        Nat.pow_le_pow_left hpprime.two_le _
      omega
    rw [Finset.mem_image]
    refine ⟨(d.minFac, d.factorization d.minFac), ?_, hpk⟩
    rw [hT, Finset.mem_product, hP, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    have hpN : d.minFac ≤ N := le_trans (Nat.minFac_le hd0) hdN
    exact ⟨⟨by omega, hpprime⟩, hk2, hkN⟩
  have hle1 : ∑ d ∈ S'.filter (fun d => Λ d ≠ 0), Λ d / d ≤ ∑ d ∈ T.image φ, Λ d / d :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun d _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg d))
  have hsumimg : ∑ d ∈ T.image φ, Λ d / d = ∑ pk ∈ T, Λ (φ pk) / (φ pk) := by
    rw [Finset.sum_image]
    intro x hx y hy hxy
    simp only [Finset.mem_coe, hT, Finset.mem_product, hP, Finset.mem_filter, Finset.mem_range,
      Finset.mem_Icc] at hx hy
    obtain ⟨⟨_, hxp⟩, hxk2, _⟩ := hx
    obtain ⟨⟨_, hyp⟩, hyk2, _⟩ := hy
    simp only [hφ] at hxy
    have hp1 : (x.1 ^ x.2).minFac = x.1 := hxp.pow_minFac (by omega)
    have hp2 : (y.1 ^ y.2).minFac = y.1 := hyp.pow_minFac (by omega)
    have heqbase : x.1 = y.1 := by rw [← hp1, ← hp2, hxy]
    have heqexp : x.2 = y.2 :=
      Nat.pow_right_injective hxp.two_le (by rw [hxy, ← heqbase] : x.1 ^ x.2 = x.1 ^ y.2)
    exact Prod.ext heqbase heqexp
  have hval : ∑ pk ∈ T, Λ (φ pk) / (φ pk) = ∑ pk ∈ T, Real.log pk.1 / (pk.1:ℝ) ^ pk.2 := by
    apply Finset.sum_congr rfl
    intro pk hpk
    rw [hT, Finset.mem_product, hP, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hpk
    obtain ⟨⟨_, hprime⟩, hk2, _⟩ := hpk
    simp only [hφ]
    rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega : pk.2 ≠ 0),
      ArithmeticFunction.vonMangoldt_apply_prime hprime, Nat.cast_pow]
  have hprod : ∑ pk ∈ T, Real.log pk.1 / (pk.1:ℝ) ^ pk.2
      = ∑ p ∈ P, ∑ k ∈ Finset.Icc 2 N, Real.log p / (p:ℝ) ^ k := by
    rw [hT, Finset.sum_product]
  have hgeom : ∀ p ∈ P, ∑ k ∈ Finset.Icc 2 N, Real.log p / (p:ℝ) ^ k
      ≤ 2 * (Real.log p / (p:ℝ) ^ 2) := by
    intro p hp
    rw [hP, Finset.mem_filter, Finset.mem_range] at hp
    have hp2 : 2 ≤ p := hp.2.two_le
    have hpR : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp2
    have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
    have hfac : ∑ k ∈ Finset.Icc 2 N, Real.log p / (p:ℝ) ^ k
        = Real.log p * ∑ k ∈ Finset.Icc 2 N, ((p:ℝ)⁻¹) ^ k := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; rw [inv_pow]; ring
    rw [hfac]
    have hq0 : (0:ℝ) ≤ (p:ℝ)⁻¹ := by positivity
    have hqhalf : (p:ℝ)⁻¹ ≤ 1/2 := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hb : (0:ℝ) < 1 - (p:ℝ)⁻¹ := by linarith
    have hq : ∑ k ∈ Finset.Icc 2 N, ((p:ℝ)⁻¹) ^ k ≤ 2 * ((p:ℝ)⁻¹) ^ 2 := by
      rw [← Finset.Ico_add_one_right_eq_Icc]
      have h1 := geom_sum_Ico_le_of_lt_one (m := 2) (n := N + 1) (x := (p:ℝ)⁻¹) hq0 (by linarith)
      have hq1 : ((p:ℝ)⁻¹) ^ 2 / (1 - (p:ℝ)⁻¹) ≤ 2 * ((p:ℝ)⁻¹) ^ 2 := by
        rw [div_le_iff₀ hb]
        nlinarith [mul_nonneg (sq_nonneg ((p:ℝ)⁻¹)) (by linarith : (0:ℝ) ≤ 1 - 2 * (p:ℝ)⁻¹)]
      linarith [h1, hq1]
    calc Real.log p * ∑ k ∈ Finset.Icc 2 N, ((p:ℝ)⁻¹) ^ k
        ≤ Real.log p * (2 * ((p:ℝ)⁻¹) ^ 2) := mul_le_mul_of_nonneg_left hq hlogp
      _ = 2 * (Real.log p / (p:ℝ) ^ 2) := by rw [inv_pow]; ring
  have hPsub : P ⊆ Finset.Ioc 1 N := by
    intro p hp
    rw [hP, Finset.mem_filter, Finset.mem_range] at hp
    rw [Finset.mem_Ioc]
    exact ⟨hp.2.one_lt, by omega⟩
  have hlsFsum : (2:ℝ) * ∑ p ∈ P, lsF p ≤ 2 * ∑ n ∈ Finset.Ioc 1 N, lsF n := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.sum_le_sum_of_subset_of_nonneg hPsub
    intro n hn _
    rw [Finset.mem_Ioc] at hn
    rw [lsF]
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (by positivity)
  calc ∑ d ∈ S', Λ d / d
      = ∑ d ∈ S'.filter (fun d => Λ d ≠ 0), Λ d / d := hzero
    _ ≤ ∑ d ∈ T.image φ, Λ d / d := hle1
    _ = ∑ pk ∈ T, Λ (φ pk) / (φ pk) := hsumimg
    _ = ∑ pk ∈ T, Real.log pk.1 / (pk.1:ℝ) ^ pk.2 := hval
    _ = ∑ p ∈ P, ∑ k ∈ Finset.Icc 2 N, Real.log p / (p:ℝ) ^ k := hprod
    _ ≤ ∑ p ∈ P, 2 * (Real.log p / (p:ℝ) ^ 2) := Finset.sum_le_sum hgeom
    _ = 2 * ∑ p ∈ P, lsF p := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; rw [lsF]
    _ ≤ 2 * ∑ n ∈ Finset.Ioc 1 N, lsF n := hlsFsum
    _ ≤ 2 * (5/4) := by linarith [sum_lsF_le N]
    _ = 5/2 := by norm_num
noncomputable def Sfun (t : ℝ) : ℝ := ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, mC k
theorem abs_Sfun_sub_log_le {t : ℝ} (ht : 2 ≤ t) : |Sfun t - Real.log t| ≤ 6 := by
  have hM2 : 2 ≤ ⌊t⌋₊ := Nat.le_floor (by push_cast; linarith : ((2:ℕ):ℝ) ≤ t)
  have hMt : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by linarith)
  have htM1 : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
  have hM2R : (2:ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast hM2
  have hMpos : (0:ℝ) < (⌊t⌋₊ : ℝ) := by linarith
  have hSeq : Sfun t = ∑ p ∈ (Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime, Real.log p / p := by
    rw [Sfun, sum_mC_Icc_eq]
  have hlogtM : Real.log t ≤ Real.log ⌊t⌋₊ + 1/2 := by
    have h1 : Real.log t ≤ Real.log ((⌊t⌋₊ : ℝ) + 1) :=
      Real.log_le_log (by linarith) (by linarith)
    have h2 : Real.log ((⌊t⌋₊ : ℝ) + 1) - Real.log ⌊t⌋₊ ≤ 1/2 := by
      rw [← Real.log_div (by positivity) (by positivity)]
      have heq : ((⌊t⌋₊ : ℝ) + 1) / ⌊t⌋₊ = 1 + 1 / ⌊t⌋₊ := by field_simp
      rw [heq]
      have hle := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 1 + 1 / (⌊t⌋₊ : ℝ))
      have hMhalf : 1 / (⌊t⌋₊ : ℝ) ≤ 1/2 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hM2)
      linarith
    linarith
  have hUp : Sfun t ≤ Real.log t + (Real.log 4 + 4) := by
    rw [hSeq]
    have h := sum_log_div_prime_le (N := ⌊t⌋₊) (by omega)
    have hlogMt : Real.log ⌊t⌋₊ ≤ Real.log t := Real.log_le_log hMpos hMt
    linarith
  have hLow : Real.log t - 4 ≤ Sfun t := by
    rw [hSeq]
    have hge := sum_vonMangoldt_div_ge (N := ⌊t⌋₊) (by omega)
    have hstrip := sum_vonMangoldt_div_le_prime ⌊t⌋₊
    linarith [hge, hstrip, hlogtM]
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_lt_d9; push_cast; linarith only [this]
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩
theorem integrableOn_deriv_mF_real {b : ℝ} (_hb : 2 ≤ b) :
    IntegrableOn (deriv mF) (Set.Icc 2 b) := by
  have hne0 : ∀ t ∈ Set.Icc (2:ℝ) b, t ≠ 0 := by
    intro t ht; simp only [Set.mem_Icc] at ht; linarith [ht.1]
  have hcont : ContinuousOn (fun t : ℝ => -(t * Real.log t ^ 2)⁻¹) (Set.Icc 2 b) := by
    have hlogcont : ContinuousOn (fun t : ℝ => Real.log t) (Set.Icc 2 b) :=
      continuousOn_id.log hne0
    have hbase : ContinuousOn (fun t : ℝ => t * Real.log t ^ 2) (Set.Icc 2 b) :=
      continuousOn_id.mul (hlogcont.pow 2)
    apply ContinuousOn.neg
    apply hbase.inv₀
    intro t ht
    simp only [Set.mem_Icc] at ht
    have hlog : Real.log t ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one (by linarith [ht.1]) (by linarith [ht.1])
    have ht0 : (0:ℝ) < t := by linarith [ht.1]
    positivity
  have hint : IntegrableOn (fun t : ℝ => -(t * Real.log t ^ 2)⁻¹) (Set.Icc 2 b) :=
    hcont.integrableOn_compact isCompact_Icc
  apply hint.congr_fun _ measurableSet_Icc
  intro t ht
  simp only [Set.mem_Icc] at ht
  rw [deriv_mF ht.1]
theorem continuousOn_inv_tlog_real {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ContinuousOn (fun t : ℝ => (t * Real.log t)⁻¹) (Set.uIcc a b) := by
  rw [Set.uIcc_of_le hab]
  have hne0 : ∀ t ∈ Set.Icc a b, t ≠ 0 := by
    intro t ht; simp only [Set.mem_Icc] at ht; linarith [ht.1]
  apply ContinuousOn.inv₀ (continuousOn_id.mul (continuousOn_id.log hne0))
  intro t ht
  simp only [Set.mem_Icc] at ht
  have hlog : Real.log t ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by linarith [ht.1]) (by linarith [ht.1])
  have ht0 : (0:ℝ) < t := by linarith [ht.1]
  exact mul_ne_zero ht0.ne' hlog
theorem continuousOn_inv_tlogsq_real {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ContinuousOn (fun t : ℝ => (t * Real.log t ^ 2)⁻¹) (Set.uIcc a b) := by
  rw [Set.uIcc_of_le hab]
  have hne0 : ∀ t ∈ Set.Icc a b, t ≠ 0 := by
    intro t ht; simp only [Set.mem_Icc] at ht; linarith [ht.1]
  apply ContinuousOn.inv₀ (continuousOn_id.mul ((continuousOn_id.log hne0).pow 2))
  intro t ht
  simp only [Set.mem_Icc] at ht
  have hlog : Real.log t ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by linarith [ht.1]) (by linarith [ht.1])
  have ht0 : (0:ℝ) < t := by linarith [ht.1]
  exact mul_ne_zero ht0.ne' (pow_ne_zero 2 hlog)
theorem integral_inv_tlog_real {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, (t * Real.log t)⁻¹ = Real.log (Real.log b) - Real.log (Real.log a) := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t => Real.log (Real.log t)) ((x * Real.log x)⁻¹) x := by
    intro x hx
    rw [Set.uIcc_of_le hab, Set.mem_Icc] at hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have hlogpos : 0 < Real.log x := Real.log_pos (by linarith [hx.1])
    have hinner : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0
    have houter : HasDerivAt Real.log (Real.log x)⁻¹ (Real.log x) :=
      Real.hasDerivAt_log (ne_of_gt hlogpos)
    have hcomp := houter.comp x hinner
    have hval : (Real.log x)⁻¹ * x⁻¹ = (x * Real.log x)⁻¹ := by rw [mul_inv]; ring
    rw [hval] at hcomp
    exact hcomp
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (continuousOn_inv_tlog_real ha hab).intervalIntegrable
  simpa using key
theorem integral_inv_tlogsq_real {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, (t * Real.log t ^ 2)⁻¹ = (Real.log a)⁻¹ - (Real.log b)⁻¹ := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t => -(Real.log t)⁻¹) ((x * Real.log x ^ 2)⁻¹) x := by
    intro x hx
    rw [Set.uIcc_of_le hab, Set.mem_Icc] at hx
    have hx2 : (2:ℝ) ≤ x := by linarith [hx.1]
    have h := (hasDerivAt_mF hx2).neg
    rwa [neg_neg] at h
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (continuousOn_inv_tlogsq_real ha hab).intervalIntegrable
  rw [key]; ring
theorem window_core {w z : ℝ} (hw : 2 ≤ w) (hwz : w ≤ z) :
    (∑ k ∈ Finset.Icc 0 ⌊z⌋₊, mF k * mC k) - (∑ k ∈ Finset.Icc 0 ⌊w⌋₊, mF k * mC k)
      ≤ Real.log (Real.log z / Real.log w) + 18 / Real.log w := by
  have hz : (2:ℝ) ≤ z := le_trans hw hwz
  have hlogw : 0 < Real.log w := Real.log_pos (by linarith)
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
  have hlwne : Real.log w ≠ 0 := ne_of_gt hlogw
  have hlzne : Real.log z ≠ 0 := ne_of_gt hlogz
  have hlogwz : Real.log w ≤ Real.log z := Real.log_le_log (by linarith) hwz
  have hinvzw : (Real.log z)⁻¹ ≤ (Real.log w)⁻¹ := by
    rw [← one_div, ← one_div]; exact one_div_le_one_div_of_le hlogw hlogwz
  have hinvz0 : (0:ℝ) ≤ (Real.log z)⁻¹ := by positivity
  have hinvw0 : (0:ℝ) ≤ (Real.log w)⁻¹ := by positivity
  have hGint_z : IntegrableOn (fun t => deriv mF t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, mC k)
      (Set.Icc 2 z) :=
    integrableOn_mul_sum_Icc mC (m := 0) (by norm_num) (integrableOn_deriv_mF_real hz)
  have hII_2w : IntervalIntegrable (fun t => deriv mF t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, mC k)
      volume 2 w := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hw]
    exact hGint_z.mono_set (Set.Icc_subset_Icc le_rfl hwz)
  have hII_wz : IntervalIntegrable (fun t => deriv mF t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, mC k)
      volume w z := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hwz]
    exact hGint_z.mono_set (Set.Icc_subset_Icc hw le_rfl)
  have habelz := sum_mul_eq_sub_integral_mul₁ mC mC_zero mC_one z
    (fun s hs => differentiableAt_mF (by simp only [Set.mem_Icc] at hs; exact hs.1))
    (integrableOn_deriv_mF_real hz)
  have habelw := sum_mul_eq_sub_integral_mul₁ mC mC_zero mC_one w
    (fun s hs => differentiableAt_mF (by simp only [Set.mem_Icc] at hs; exact hs.1))
    (integrableOn_deriv_mF_real hw)
  rw [← intervalIntegral.integral_of_le hz,
    show (∑ k ∈ Finset.Icc 0 ⌊z⌋₊, mC k) = Sfun z from rfl] at habelz
  rw [← intervalIntegral.integral_of_le hw,
    show (∑ k ∈ Finset.Icc 0 ⌊w⌋₊, mC k) = Sfun w from rfl] at habelw
  have hadd : (∫ t in (2:ℝ)..w, deriv mF t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, mC k)
      + (∫ t in w..z, deriv mF t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, mC k)
      = ∫ t in (2:ℝ)..z, deriv mF t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, mC k :=
    intervalIntegral.integral_add_adjacent_intervals hII_2w hII_wz
  have hpt : ∀ t ∈ Set.Icc w z,
      -(t * Real.log t)⁻¹ - 6 * (t * Real.log t ^ 2)⁻¹
        ≤ deriv mF t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, mC k := by
    intro t ht
    simp only [Set.mem_Icc] at ht
    have ht2 : (2:ℝ) ≤ t := le_trans hw ht.1
    have hlogt : 0 < Real.log t := Real.log_pos (by linarith)
    have hinvnn : (0:ℝ) ≤ (t * Real.log t ^ 2)⁻¹ := by positivity
    have hSt : (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, mC k) ≤ Real.log t + 6 := by
      have := abs_Sfun_sub_log_le ht2
      rw [abs_le] at this
      have hSeq : Sfun t = ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, mC k := rfl
      linarith [this.2]
    rw [deriv_mF ht2]
    have hkey : (t * Real.log t ^ 2)⁻¹ * (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, mC k)
        ≤ (t * Real.log t ^ 2)⁻¹ * (Real.log t + 6) :=
      mul_le_mul_of_nonneg_left hSt hinvnn
    have hsplit : (t * Real.log t ^ 2)⁻¹ * (Real.log t + 6)
        = (t * Real.log t)⁻¹ + 6 * (t * Real.log t ^ 2)⁻¹ := by
      have hne : Real.log t ≠ 0 := ne_of_gt hlogt
      field_simp
    linarith only [hsplit, hkey]
  have hIntA : (∫ t in w..z, -(t * Real.log t)⁻¹)
      = -(Real.log (Real.log z) - Real.log (Real.log w)) := by
    rw [intervalIntegral.integral_neg, integral_inv_tlog_real hw hwz]
  have hIntB : (∫ t in w..z, 6 * (t * Real.log t ^ 2)⁻¹)
      = 6 * ((Real.log w)⁻¹ - (Real.log z)⁻¹) := by
    rw [intervalIntegral.integral_const_mul, integral_inv_tlogsq_real hw hwz]
  have hAintble : IntervalIntegrable (fun t => -(t * Real.log t)⁻¹) volume w z :=
    ((continuousOn_inv_tlog_real hw hwz).intervalIntegrable).neg
  have hBintble : IntervalIntegrable (fun t => 6 * (t * Real.log t ^ 2)⁻¹) volume w z :=
    ((continuousOn_inv_tlogsq_real hw hwz).intervalIntegrable).const_mul 6
  have hLint : (∫ t in w..z, (-(t * Real.log t)⁻¹ - 6 * (t * Real.log t ^ 2)⁻¹))
      = -(Real.log (Real.log z) - Real.log (Real.log w))
        - 6 * ((Real.log w)⁻¹ - (Real.log z)⁻¹) := by
    rw [intervalIntegral.integral_sub hAintble hBintble, hIntA, hIntB]
  have hmono : (∫ t in w..z, (-(t * Real.log t)⁻¹ - 6 * (t * Real.log t ^ 2)⁻¹))
      ≤ ∫ t in w..z, deriv mF t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, mC k :=
    intervalIntegral.integral_mono_on hwz (hAintble.sub hBintble) hII_wz hpt
  have hSz := abs_Sfun_sub_log_le hz
  have hSw := abs_Sfun_sub_log_le hw
  rw [abs_le] at hSz hSw
  have hAbound : mF z * Sfun z ≤ 1 + 6 * (Real.log w)⁻¹ := by
    have hmFz : mF z = (Real.log z)⁻¹ := rfl
    calc mF z * Sfun z = (Real.log z)⁻¹ * Sfun z := by rw [hmFz]
      _ ≤ (Real.log z)⁻¹ * (Real.log z + 6) := by
          apply mul_le_mul_of_nonneg_left _ hinvz0; linarith [hSz.2]
      _ = 1 + 6 * (Real.log z)⁻¹ := by rw [mul_add, inv_mul_cancel₀ hlzne]; ring
      _ ≤ 1 + 6 * (Real.log w)⁻¹ := by linarith [hinvzw]
  have hBbound : 1 - 6 * (Real.log w)⁻¹ ≤ mF w * Sfun w := by
    have hmFw : mF w = (Real.log w)⁻¹ := rfl
    calc 1 - 6 * (Real.log w)⁻¹ = (Real.log w)⁻¹ * (Real.log w - 6) := by
          rw [mul_sub, inv_mul_cancel₀ hlwne]; ring
      _ ≤ (Real.log w)⁻¹ * Sfun w := by
          apply mul_le_mul_of_nonneg_left _ hinvw0; linarith [hSw.1]
      _ = mF w * Sfun w := by rw [hmFw]
  rw [Real.log_div hlzne hlwne, div_eq_mul_inv]
  linarith [habelz, habelw, hadd, hmono, hLint, hAbound, hBbound]
theorem sum_mF_mul_mC_eq (b : ℝ) :
    ∑ k ∈ Finset.Icc 0 ⌊b⌋₊, mF k * mC k
      = ∑ p ∈ (Finset.range (⌊b⌋₊ + 1)).filter Nat.Prime, (1:ℝ) / p := by
  have hIcc : Finset.Icc 0 ⌊b⌋₊ = Finset.range (⌊b⌋₊ + 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_range]; omega
  rw [hIcc, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  unfold mF mC
  by_cases hk : k.Prime
  · simp only [hk, if_true]
    have hk2 : (1:ℝ) < k := by exact_mod_cast hk.one_lt
    have hlogk : Real.log k ≠ 0 := ne_of_gt (Real.log_pos hk2)
    field_simp
  · simp only [hk, if_false, mul_zero]
noncomputable def primesInWindow (w z : ℝ) : Finset ℕ :=
  (Finset.range ⌈z⌉₊).filter (fun p => Nat.Prime p ∧ w ≤ (p : ℝ))
theorem sum_inv_le_of_prime_window {w z : ℝ} (hw : 2 ≤ w) (hwz : w ≤ z)
    {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < z) :
    ∑ p ∈ S, (1 : ℝ) / p ≤ Real.log (Real.log z / Real.log w) + 19 / Real.log w := by
  have hz : (2:ℝ) ≤ z := le_trans hw hwz
  have hlogw : 0 < Real.log w := Real.log_pos (by linarith)
  have hfloorwz : ⌊w⌋₊ ≤ ⌊z⌋₊ := Nat.floor_le_floor hwz
  set Wz := (Finset.range (⌊z⌋₊ + 1)).filter Nat.Prime with hWz
  set Ww := (Finset.range (⌊w⌋₊ + 1)).filter Nat.Prime with hWw
  have hWwWz : Ww ⊆ Wz := by
    rw [hWw, hWz]; apply Finset.filter_subset_filter
    intro x hx; rw [Finset.mem_range] at hx ⊢; omega
  have hSsub : S ⊆ insert ⌊w⌋₊ (Wz \ Ww) := by
    intro p hp
    obtain ⟨hpp, hwp, hpz⟩ := hS p hp
    rw [Finset.mem_insert]
    by_cases hpw : (p : ℝ) ≤ w
    · left
      have heq : (p : ℝ) = w := le_antisymm hpw hwp
      rw [← heq, Nat.floor_natCast]
    · right
      rw [not_le] at hpw
      have hfloorw_lt : ⌊w⌋₊ < p := by
        have h1 : (⌊w⌋₊ : ℝ) ≤ w := Nat.floor_le (by linarith)
        have : (⌊w⌋₊ : ℝ) < p := by linarith
        exact_mod_cast this
      have hpfloorz : p ≤ ⌊z⌋₊ := Nat.le_floor hpz.le
      rw [Finset.mem_sdiff, hWz, hWw, Finset.mem_filter, Finset.mem_filter, Finset.mem_range,
        Finset.mem_range, not_and]
      exact ⟨⟨by omega, hpp⟩, fun hlt _ => by omega⟩
  have hnn : ∀ p ∈ insert ⌊w⌋₊ (Wz \ Ww), p ∉ S → 0 ≤ (1 : ℝ) / p := fun p _ _ => by positivity
  have hstep1 : ∑ p ∈ S, (1 : ℝ) / p ≤ ∑ p ∈ insert ⌊w⌋₊ (Wz \ Ww), (1 : ℝ) / p :=
    Finset.sum_le_sum_of_subset_of_nonneg hSsub hnn
  have hins : ∑ p ∈ insert ⌊w⌋₊ (Wz \ Ww), (1 : ℝ) / p
      ≤ 1 / (⌊w⌋₊ : ℝ) + ∑ p ∈ Wz \ Ww, (1 : ℝ) / p := by
    by_cases hmem : ⌊w⌋₊ ∈ Wz \ Ww
    · rw [Finset.insert_eq_self.mpr hmem]
      have : (0:ℝ) ≤ 1 / (⌊w⌋₊ : ℝ) := by positivity
      linarith
    · rw [Finset.sum_insert hmem]
  have hsdiff : ∑ p ∈ Wz \ Ww, (1 : ℝ) / p
      = (∑ p ∈ Wz, (1 : ℝ) / p) - ∑ p ∈ Ww, (1 : ℝ) / p := by
    rw [eq_sub_iff_add_eq]; exact Finset.sum_sdiff hWwWz
  have hcore := window_core hw hwz
  rw [sum_mF_mul_mC_eq z, sum_mF_mul_mC_eq w, ← hWz, ← hWw] at hcore
  have hfloorlog : Real.log w ≤ (⌊w⌋₊ : ℝ) := by
    have h1 : Real.log w ≤ w - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have h2 : w < (⌊w⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one w
    linarith
  have hfloorinv : 1 / (⌊w⌋₊ : ℝ) ≤ 1 / Real.log w := one_div_le_one_div_of_le hlogw hfloorlog
  have hsplit : (1:ℝ) / Real.log w + 18 / Real.log w = 19 / Real.log w := by
    rw [← add_div]; norm_num
  calc ∑ p ∈ S, (1 : ℝ) / p
      ≤ ∑ p ∈ insert ⌊w⌋₊ (Wz \ Ww), (1 : ℝ) / p := hstep1
    _ ≤ 1 / (⌊w⌋₊ : ℝ) + ∑ p ∈ Wz \ Ww, (1 : ℝ) / p := hins
    _ = 1 / (⌊w⌋₊ : ℝ) + ((∑ p ∈ Wz, (1 : ℝ) / p) - ∑ p ∈ Ww, (1 : ℝ) / p) := by rw [hsdiff]
    _ ≤ 1 / Real.log w + (Real.log (Real.log z / Real.log w) + 18 / Real.log w) := by
        linarith [hcore, hfloorinv]
    _ = Real.log (Real.log z / Real.log w) + 19 / Real.log w := by linarith [hsplit]
theorem sum_inv_prime_window_le {w z : ℝ} (hw : 2 ≤ w) (hwz : w ≤ z) :
    ∑ p ∈ primesInWindow w z, (1 : ℝ) / p
      ≤ Real.log (Real.log z / Real.log w) + 19 / Real.log w := by
  apply sum_inv_le_of_prime_window hw hwz
  intro p hp
  rw [primesInWindow, Finset.mem_filter, Finset.mem_range] at hp
  exact ⟨hp.2.1, hp.2.2, Nat.lt_ceil.mp hp.1⟩
theorem sum_inv_le_of_subset_window {w z : ℝ} (hw : 2 ≤ w) (hwz : w ≤ z)
    {S : Finset ℕ} (hS : S ⊆ primesInWindow w z) :
    ∑ p ∈ S, (1 : ℝ) / p ≤ Real.log (Real.log z / Real.log w) + 19 / Real.log w := by
  apply sum_inv_le_of_prime_window hw hwz
  intro p hp
  have hmem := hS hp
  rw [primesInWindow, Finset.mem_filter, Finset.mem_range] at hmem
  exact ⟨hmem.2.1, hmem.2.2, Nat.lt_ceil.mp hmem.1⟩
end Salt.BrunLower
end

-- Salt.SW.SiegelClose
section
namespace Salt.SW
open Complex Metric Filter Finset MeasureTheory DirichletCharacter
open scoped Topology ComplexOrder
noncomputable def eulerC : ℝ := Real.exp (19 / Real.log 2) / Real.log 2
lemma eulerC_pos : 0 < eulerC := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  unfold eulerC; positivity
theorem prod_norm_one_sub_le {N : ℕ} (hN : 2 ≤ N) (a : ℕ → ℂ) (ha : ∀ p, ‖a p‖ ≤ 1) :
    ‖∏ p ∈ N.primeFactors, (1 - a p * (p : ℂ) ^ (-(1 : ℂ)))‖ ≤ eulerC * (1 + Real.log N) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hNR : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1R : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hterm : ∀ p ∈ N.primeFactors, ‖(1 : ℂ) - a p * (p : ℂ) ^ (-(1 : ℂ))‖ ≤ 1 + 1 / (p : ℝ) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hP0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
    have hcpow : ‖(p : ℂ) ^ (-(1 : ℂ))‖ = 1 / (p : ℝ) := by
      rw [show (p : ℂ) = ((p : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_cpow_eq_rpow_re_of_pos hP0]
      rw [show ((-(1 : ℂ)).re) = (-1 : ℝ) by simp, Real.rpow_neg_one, one_div]
    calc ‖(1 : ℂ) - a p * (p : ℂ) ^ (-(1 : ℂ))‖
        ≤ ‖(1 : ℂ)‖ + ‖a p * (p : ℂ) ^ (-(1 : ℂ))‖ := norm_sub_le _ _
      _ = 1 + ‖a p‖ * (1 / (p : ℝ)) := by rw [norm_one, norm_mul, hcpow]
      _ ≤ 1 + 1 * (1 / (p : ℝ)) := by
          have : ‖a p‖ * (1 / (p : ℝ)) ≤ 1 * (1 / (p : ℝ)) :=
            mul_le_mul_of_nonneg_right (ha p) (by positivity)
          linarith
      _ = 1 + 1 / (p : ℝ) := by ring
  have hstep1 : ‖∏ p ∈ N.primeFactors, ((1 : ℂ) - a p * (p : ℂ) ^ (-(1 : ℂ)))‖
      ≤ ∏ p ∈ N.primeFactors, (1 + 1 / (p : ℝ)) := by
    rw [norm_prod]
    exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) hterm
  have hstep2 : ∏ p ∈ N.primeFactors, (1 + 1 / (p : ℝ))
      ≤ Real.exp (∑ p ∈ N.primeFactors, 1 / (p : ℝ)) := by
    rw [Real.exp_sum]
    apply Finset.prod_le_prod
    · intro p hp; have := Nat.prime_of_mem_primeFactors hp; positivity
    · intro p _
      have h := Real.add_one_le_exp (1 / (p : ℝ))
      linarith
  have hmertens : ∑ p ∈ N.primeFactors, 1 / (p : ℝ)
      ≤ Real.log (Real.log ((N : ℝ) + 1) / Real.log 2) + 19 / Real.log 2 := by
    apply Salt.BrunLower.sum_inv_le_of_prime_window (w := 2) (z := (N : ℝ) + 1) (by norm_num)
      (by linarith)
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpN : p ∣ N := Nat.dvd_of_mem_primeFactors hp
    have hpleN : p ≤ N := Nat.le_of_dvd (by omega) hpN
    refine ⟨hpp, ?_, ?_⟩
    · exact_mod_cast hpp.two_le
    · have : (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast hpleN
      linarith
  have hXpos : (0 : ℝ) < Real.log ((N : ℝ) + 1) / Real.log 2 := by
    apply div_pos _ hlog2
    apply Real.log_pos; linarith
  have hexpmono : Real.exp (∑ p ∈ N.primeFactors, 1 / (p : ℝ))
      ≤ Real.exp (Real.log (Real.log ((N : ℝ) + 1) / Real.log 2)) * Real.exp (19 / Real.log 2) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hmertens
  have hexplog : Real.exp (Real.log (Real.log ((N : ℝ) + 1) / Real.log 2))
      = Real.log ((N : ℝ) + 1) / Real.log 2 := Real.exp_log hXpos
  have hlogN1 : Real.log ((N : ℝ) + 1) ≤ 1 + Real.log N := by
    have h1 : Real.log ((N : ℝ) + 1) ≤ Real.log (2 * (N : ℝ)) :=
      Real.log_le_log (by linarith) (by linarith)
    have h2 : Real.log (2 * (N : ℝ)) = Real.log 2 + Real.log N := by
      rw [Real.log_mul (by norm_num) (by linarith)]
    have hlog2le : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    linarith
  have hlogNnn : 0 ≤ Real.log N := Real.log_nonneg hN1R
  calc ‖∏ p ∈ N.primeFactors, ((1 : ℂ) - a p * (p : ℂ) ^ (-(1 : ℂ)))‖
      ≤ ∏ p ∈ N.primeFactors, (1 + 1 / (p : ℝ)) := hstep1
    _ ≤ Real.exp (∑ p ∈ N.primeFactors, 1 / (p : ℝ)) := hstep2
    _ ≤ Real.log ((N : ℝ) + 1) / Real.log 2 * Real.exp (19 / Real.log 2) := by
        rw [hexplog] at hexpmono; exact hexpmono
    _ ≤ (1 + Real.log N) / Real.log 2 * Real.exp (19 / Real.log 2) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        gcongr
    _ = eulerC * (1 + Real.log N) := by unfold eulerC; ring
theorem norm_eulerCorr_one_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hq : 2 ≤ q) :
    ‖eulerCorr χ 1‖ ≤ eulerC * (1 + Real.log q) := by
  have heq : eulerCorr χ 1
      = ∏ p ∈ q.primeFactors, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-(1 : ℂ))) := by
    rw [eulerCorr]; apply Finset.prod_congr rfl; intro p _; rfl
  rw [heq]
  exact prod_norm_one_sub_le hq (fun p => χ.primitiveCharacter p)
    (fun p => χ.primitiveCharacter.norm_le_one _)
lemma sum_range_inv_le {f : ℕ} (hf : 1 ≤ f) :
    ∑ i ∈ Finset.range f, (i : ℝ)⁻¹ ≤ 1 + Real.log f := by
  have hIco : ∑ i ∈ Finset.range f, (i : ℝ)⁻¹ = ∑ i ∈ Finset.Ico 1 f, (i : ℝ)⁻¹ := by
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive (fun i => (i : ℝ)⁻¹) (Nat.zero_le 1) hf,
      show (Finset.Ico 0 1 : Finset ℕ) = {0} by decide, Finset.sum_singleton]
    simp
  rw [hIco]
  have hIcc : Finset.Ico 1 f = Finset.Icc 1 (f - 1) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  have hEq : ((harmonic (f - 1) : ℚ) : ℝ) = ∑ k ∈ Finset.Icc 1 (f - 1), (k : ℝ)⁻¹ := by
    rw [harmonic_eq_sum_Icc]; push_cast; rfl
  rw [hIcc, ← hEq]
  calc ((harmonic (f - 1) : ℚ) : ℝ) ≤ 1 + Real.log ((f - 1 : ℕ) : ℝ) :=
        harmonic_le_one_add_log (f - 1)
    _ ≤ 1 + Real.log f := by
        have hle : ((f - 1 : ℕ) : ℝ) ≤ (f : ℝ) := by exact_mod_cast Nat.sub_le f 1
        rcases Nat.eq_zero_or_pos (f - 1) with h0 | h0
        · rw [h0, Nat.cast_zero, Real.log_zero]
          have : (0 : ℝ) ≤ Real.log f := Real.log_nonneg (by exact_mod_cast hf)
          linarith
        · have h01 : (0 : ℝ) < ((f - 1 : ℕ) : ℝ) := by exact_mod_cast h0
          linarith [Real.log_le_log h01 hle]
lemma head_sum_le {f : ℕ} (hf : 2 ≤ f) {σ : ℝ} (hσ : 1 - 1 / (1 + Real.log f) ≤ σ) :
    ∑ i ∈ Finset.range f, (i : ℝ) ^ (-σ) ≤ Real.exp 1 * (1 + Real.log f) := by
  have hlogfpos : (0 : ℝ) < Real.log f := Real.log_pos (by exact_mod_cast hf)
  have h1logf : (1 : ℝ) < 1 + Real.log f := by linarith
  have hσ0 : 0 < σ := by
    have : 1 / (1 + Real.log f) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hexpbnd : (1 - σ) * Real.log f ≤ 1 := by
    have h1 : 1 - σ ≤ 1 / (1 + Real.log f) := by linarith
    calc (1 - σ) * Real.log f ≤ (1 / (1 + Real.log f)) * Real.log f :=
          mul_le_mul_of_nonneg_right h1 hlogfpos.le
      _ = Real.log f / (1 + Real.log f) := by rw [div_mul_eq_mul_div, one_mul]
      _ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hterm : ∀ i ∈ Finset.range f, (i : ℝ) ^ (-σ) ≤ Real.exp 1 * (i : ℝ)⁻¹ := by
    intro i hi
    rw [Finset.mem_range] at hi
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0; rw [Nat.cast_zero, Real.zero_rpow (by linarith), inv_zero, mul_zero]
    · have hiR : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hpos
      have hi0 : (0 : ℝ) < (i : ℝ) := by linarith
      have hlogi0 : 0 ≤ Real.log i := Real.log_nonneg hiR
      have hle1 : (1 - σ) * Real.log i ≤ 1 := by
        rcases le_total σ 1 with hs1 | hs1
        · have hlogi : Real.log i ≤ Real.log f :=
            Real.log_le_log hi0 (by exact_mod_cast (by omega : i ≤ f))
          calc (1 - σ) * Real.log i ≤ (1 - σ) * Real.log f :=
                mul_le_mul_of_nonneg_left hlogi (by linarith)
            _ ≤ 1 := hexpbnd
        · have : (1 - σ) * Real.log i ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith) hlogi0
          linarith
      have hpow : (i : ℝ) ^ (1 - σ) ≤ Real.exp 1 := by
        calc (i : ℝ) ^ (1 - σ) = Real.exp (Real.log i * (1 - σ)) := Real.rpow_def_of_pos hi0 _
          _ = Real.exp ((1 - σ) * Real.log i) := by rw [mul_comm]
          _ ≤ Real.exp 1 := Real.exp_le_exp.mpr hle1
      have hsplit : (i : ℝ) ^ (-σ) = (i : ℝ) ^ (1 - σ) * (i : ℝ)⁻¹ := by
        rw [← Real.rpow_neg_one (i : ℝ), ← Real.rpow_add hi0]; ring_nf
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right hpow (by positivity)
  calc ∑ i ∈ Finset.range f, (i : ℝ) ^ (-σ)
      ≤ ∑ i ∈ Finset.range f, Real.exp 1 * (i : ℝ)⁻¹ := Finset.sum_le_sum hterm
    _ = Real.exp 1 * ∑ i ∈ Finset.range f, (i : ℝ)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ Real.exp 1 * (1 + Real.log f) :=
        mul_le_mul_of_nonneg_left (sum_range_inv_le (by omega)) (Real.exp_pos _).le
lemma growthTerm_norm_le_triv {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f) (hf : 2 ≤ f) (s : ℂ)
    (hσ : 0 < s.re) (i : ℕ) :
    ‖growthTerm χ s i‖ ≤ 2 * ‖s‖ * (i : ℝ) ^ (-s.re) := by
  haveI : Fact (1 < f) := ⟨by omega⟩
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · subst h0
    have hchi0 : χ (0 : ZMod f) = 0 := MulChar.map_nonunit χ not_isUnit_zero
    have h0sum : (∑ k ∈ Finset.range (0 + 1), χ (k : ZMod f)) = 0 := by simp [hchi0]
    rw [growthTerm, h0sum, zero_mul, norm_zero]
    positivity
  · have hi0 : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hpos
    have hiR : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hpos
    have hS : ‖∑ k ∈ Finset.range (i + 1), χ (k : ZMod f)‖ ≤ (i : ℝ) + 1 := by
      calc ‖∑ k ∈ Finset.range (i + 1), χ (k : ZMod f)‖
          ≤ ∑ k ∈ Finset.range (i + 1), ‖χ (k : ZMod f)‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.range (i + 1), (1 : ℝ) := Finset.sum_le_sum (fun k _ => χ.norm_le_one _)
        _ = (i : ℝ) + 1 := by rw [Finset.sum_const, Finset.card_range]; ring
    have hdiff := cpow_diff_bound s hσ hpos
    have hrw : (i : ℝ) ^ (-(s.re + 1)) = (i : ℝ) ^ (-s.re) * (i : ℝ)⁻¹ := by
      rw [show -(s.re + 1) = -s.re + (-1) by ring, Real.rpow_add hi0, Real.rpow_neg_one]
    have hinv : ((i : ℝ) + 1) * (i : ℝ)⁻¹ ≤ 2 := by
      rw [add_mul, mul_inv_cancel₀ hi0.ne', one_mul]
      have hle1 : (i : ℝ)⁻¹ ≤ 1 := by
        have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hiR
        simpa using this
      linarith
    rw [growthTerm, norm_mul]
    calc ‖∑ k ∈ Finset.range (i + 1), χ (k : ZMod f)‖ * ‖(i : ℂ) ^ (-s) - ((i : ℂ) + 1) ^ (-s)‖
        ≤ ((i : ℝ) + 1) * (‖s‖ * (i : ℝ) ^ (-(s.re + 1))) :=
          mul_le_mul hS hdiff (norm_nonneg _) (by positivity)
      _ = (‖s‖ * (i : ℝ) ^ (-s.re)) * (((i : ℝ) + 1) * (i : ℝ)⁻¹) := by rw [hrw]; ring
      _ ≤ (‖s‖ * (i : ℝ) ^ (-s.re)) * 2 :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 2 * ‖s‖ * (i : ℝ) ^ (-s.re) := by ring
lemma tsum_tail_le {f : ℕ} (hf : 1 ≤ f) {σ : ℝ} (hσ : (1 : ℝ) / 2 ≤ σ) :
    ∑' i : ℕ, ((i + f : ℕ) : ℝ) ^ (-(σ + 1)) ≤ (f : ℝ) ^ ((1 : ℝ) / 2 - σ) * 3 := by
  have hf0 : (0 : ℝ) < f := by exact_mod_cast hf
  have hgsum : Summable (fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hS3 : ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 3 := by
    have hds := dser_tsum_le ((1 / 2 : ℝ) : ℂ) (by rw [Complex.ofReal_re]; norm_num)
    rw [Complex.ofReal_re] at hds
    have he : ∀ i : ℕ, (i : ℝ) ^ (-((1 : ℝ) / 2 + 1)) = (i : ℝ) ^ (-(3 / 2 : ℝ)) := fun i => by
      rw [show -((1 : ℝ) / 2 + 1) = -(3 / 2 : ℝ) by norm_num]
    rw [tsum_congr he] at hds
    refine le_trans hds ?_; norm_num
  have htailsum32 : Summable (fun i : ℕ => ((i + f : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
    (summable_nat_add_iff f).mpr hgsum
  have htailsumσ : Summable (fun i : ℕ => ((i + f : ℕ) : ℝ) ^ (-(σ + 1))) :=
    (summable_nat_add_iff f).mpr (Real.summable_nat_rpow.mpr (by linarith))
  have htail3 : ∑' i : ℕ, ((i + f : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 3 := by
    have hshift := hgsum.sum_add_tsum_nat_add f
    have hnn : 0 ≤ ∑ i ∈ Finset.range f, (i : ℝ) ^ (-(3 / 2 : ℝ)) :=
      Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (Nat.cast_nonneg i) _)
    linarith [hS3, hnn, hshift]
  have hterm : ∀ i : ℕ, ((i + f : ℕ) : ℝ) ^ (-(σ + 1))
      ≤ (f : ℝ) ^ ((1 : ℝ) / 2 - σ) * ((i + f : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro i
    have hb : (0 : ℝ) < ((i + f : ℕ) : ℝ) := by
      have : 0 < i + f := by omega
      exact_mod_cast this
    have hfle : (f : ℝ) ≤ ((i + f : ℕ) : ℝ) := by
      have : f ≤ i + f := by omega
      exact_mod_cast this
    have hbase : ((i + f : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - σ) ≤ (f : ℝ) ^ ((1 : ℝ) / 2 - σ) :=
      Real.rpow_le_rpow_of_nonpos hf0 hfle (by linarith)
    have hsplit : ((i + f : ℕ) : ℝ) ^ (-(σ + 1))
        = ((i + f : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) * ((i + f : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - σ) := by
      rw [← Real.rpow_add hb]; congr 1; ring
    rw [hsplit]
    calc ((i + f : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) * ((i + f : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - σ)
        ≤ ((i + f : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) * (f : ℝ) ^ ((1 : ℝ) / 2 - σ) :=
          mul_le_mul_of_nonneg_left hbase (Real.rpow_nonneg hb.le _)
      _ = (f : ℝ) ^ ((1 : ℝ) / 2 - σ) * ((i + f : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by ring
  calc ∑' i : ℕ, ((i + f : ℕ) : ℝ) ^ (-(σ + 1))
      ≤ ∑' i : ℕ, (f : ℝ) ^ ((1 : ℝ) / 2 - σ) * ((i + f : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
        htailsumσ.tsum_le_tsum hterm (htailsum32.mul_left _)
    _ = (f : ℝ) ^ ((1 : ℝ) / 2 - σ) * ∑' i : ℕ, ((i + f : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := tsum_mul_left
    _ ≤ (f : ℝ) ^ ((1 : ℝ) / 2 - σ) * 3 :=
        mul_le_mul_of_nonneg_left htail3 (Real.rpow_nonneg hf0.le _)
theorem LFunction_norm_le_near_one {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)
    (hχ : χ.IsPrimitive) (hf : 2 ≤ f) {s : ℂ}
    (hσlo : 1 - 1 / (1 + Real.log f) ≤ s.re) (hσhalf : (1 : ℝ) / 2 ≤ s.re) :
    ‖LFunction χ s‖ ≤ 5 * Real.exp 1 * (1 + Real.log f) * ‖s‖ := by
  have hσ : 0 < s.re := by linarith
  have hf0 : (0 : ℝ) < f := by exact_mod_cast (by omega : 0 < f)
  have hlog0 : (0 : ℝ) ≤ Real.log f := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ f))
  have hlogfpos : (0 : ℝ) < Real.log f := Real.log_pos (by exact_mod_cast hf)
  rw [LFunction_eq_growthSum χ hχ hf s hσ]
  have hdom : Summable
      (fun i : ℕ => Real.sqrt (f : ℝ) * (1 + Real.log f) * ‖s‖ * (i : ℝ) ^ (-(s.re + 1))) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left _
  have hns : Summable (fun i => ‖growthTerm χ s i‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun i => growthTerm_norm_le χ hχ hf s hσ i) hdom
  have hstep0 : ‖∑' i, growthTerm χ s i‖ ≤ ∑' i, ‖growthTerm χ s i‖ := norm_tsum_le_tsum_norm hns
  have hsplit := hns.sum_add_tsum_nat_add f
  have hhead : ∑ i ∈ Finset.range f, ‖growthTerm χ s i‖
      ≤ 2 * ‖s‖ * (Real.exp 1 * (1 + Real.log f)) := by
    calc ∑ i ∈ Finset.range f, ‖growthTerm χ s i‖
        ≤ ∑ i ∈ Finset.range f, 2 * ‖s‖ * (i : ℝ) ^ (-s.re) :=
          Finset.sum_le_sum (fun i _ => growthTerm_norm_le_triv χ hf s hσ i)
      _ = 2 * ‖s‖ * ∑ i ∈ Finset.range f, (i : ℝ) ^ (-s.re) := by rw [← Finset.mul_sum]
      _ ≤ 2 * ‖s‖ * (Real.exp 1 * (1 + Real.log f)) :=
          mul_le_mul_of_nonneg_left (head_sum_le hf hσlo) (by positivity)
  have hexpb : (1 - s.re) * Real.log f ≤ 1 := by
    have h1 : 1 - s.re ≤ 1 / (1 + Real.log f) := by linarith
    calc (1 - s.re) * Real.log f ≤ (1 / (1 + Real.log f)) * Real.log f :=
          mul_le_mul_of_nonneg_right h1 hlog0
      _ = Real.log f / (1 + Real.log f) := by rw [div_mul_eq_mul_div, one_mul]
      _ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hfe : Real.sqrt f * (f : ℝ) ^ ((1 : ℝ) / 2 - s.re) ≤ Real.exp 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hf0,
      show (1 : ℝ) / 2 + ((1 : ℝ) / 2 - s.re) = 1 - s.re by ring]
    calc (f : ℝ) ^ (1 - s.re) = Real.exp (Real.log f * (1 - s.re)) := Real.rpow_def_of_pos hf0 _
      _ = Real.exp ((1 - s.re) * Real.log f) := by rw [mul_comm]
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr hexpb
  have htail : ∑' i, ‖growthTerm χ s (i + f)‖ ≤ 3 * Real.exp 1 * (1 + Real.log f) * ‖s‖ := by
    have htbnd : ∀ i, ‖growthTerm χ s (i + f)‖
        ≤ Real.sqrt f * (1 + Real.log f) * ‖s‖ * ((i + f : ℕ) : ℝ) ^ (-(s.re + 1)) :=
      fun i => growthTerm_norm_le χ hχ hf s hσ (i + f)
    have htsum1 : Summable
        (fun i => Real.sqrt (f : ℝ) * (1 + Real.log f) * ‖s‖ * ((i + f : ℕ) : ℝ) ^ (-(s.re + 1))) :=
      ((summable_nat_add_iff f).mpr (Real.summable_nat_rpow.mpr (by linarith))).mul_left _
    have htail_sum : Summable (fun i => ‖growthTerm χ s (i + f)‖) :=
      (summable_nat_add_iff f).mpr hns
    have hSFnn : (0 : ℝ) ≤ Real.sqrt (f : ℝ) * (1 + Real.log f) * ‖s‖ := by
      apply mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by linarith)) (norm_nonneg s)
    have h3nn : (0 : ℝ) ≤ 3 * (1 + Real.log f) * ‖s‖ :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (norm_nonneg s)
    calc ∑' i, ‖growthTerm χ s (i + f)‖
        ≤ ∑' i, Real.sqrt (f : ℝ) * (1 + Real.log f) * ‖s‖ * ((i + f : ℕ) : ℝ) ^ (-(s.re + 1)) :=
          htail_sum.tsum_le_tsum htbnd htsum1
      _ = Real.sqrt (f : ℝ) * (1 + Real.log f) * ‖s‖ * ∑' i, ((i + f : ℕ) : ℝ) ^ (-(s.re + 1)) :=
          tsum_mul_left
      _ ≤ Real.sqrt (f : ℝ) * (1 + Real.log f) * ‖s‖ * ((f : ℝ) ^ ((1 : ℝ) / 2 - s.re) * 3) :=
          mul_le_mul_of_nonneg_left (tsum_tail_le (by omega) hσhalf) hSFnn
      _ = (Real.sqrt (f : ℝ) * (f : ℝ) ^ ((1 : ℝ) / 2 - s.re)) * (3 * (1 + Real.log f) * ‖s‖) := by
          ring
      _ ≤ Real.exp 1 * (3 * (1 + Real.log f) * ‖s‖) := mul_le_mul_of_nonneg_right hfe h3nn
      _ = 3 * Real.exp 1 * (1 + Real.log f) * ‖s‖ := by ring
  calc ‖∑' i, growthTerm χ s i‖
      ≤ ∑' i, ‖growthTerm χ s i‖ := hstep0
    _ = ∑ i ∈ Finset.range f, ‖growthTerm χ s i‖ + ∑' i, ‖growthTerm χ s (i + f)‖ := hsplit.symm
    _ ≤ 2 * ‖s‖ * (Real.exp 1 * (1 + Real.log f)) + 3 * Real.exp 1 * (1 + Real.log f) * ‖s‖ :=
        add_le_add hhead htail
    _ = 5 * Real.exp 1 * (1 + Real.log f) * ‖s‖ := by ring
theorem LFunction_apply_one_norm_le {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)
    (hχ : χ.IsPrimitive) (hf : 2 ≤ f) :
    ‖LFunction χ 1‖ ≤ 5 * Real.exp 1 * (1 + Real.log f) := by
  have hlog0 : (0 : ℝ) ≤ Real.log f := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ f))
  have h1logf : (0 : ℝ) < 1 + Real.log f := by linarith
  have hre : ((1 : ℂ)).re = 1 := Complex.one_re
  have hσlo : 1 - 1 / (1 + Real.log f) ≤ ((1 : ℂ)).re := by
    rw [hre]; linarith [le_of_lt (div_pos one_pos h1logf)]
  have hσhalf : (1 : ℝ) / 2 ≤ ((1 : ℂ)).re := by rw [hre]; norm_num
  have h := LFunction_norm_le_near_one χ hχ hf (s := (1 : ℂ)) hσlo hσhalf
  rwa [norm_one, mul_one] at h
theorem norm_deriv_LFunction_near_one {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)
    (hχ : χ.IsPrimitive) (hf : 2 ≤ f) {σ : ℝ}
    (hσlo : 1 - 1 / (4 * (1 + Real.log f)) ≤ σ) (hσhi : σ ≤ 1) :
    ‖deriv (LFunction χ) (σ : ℂ)‖ ≤ 25 * Real.exp 1 * (1 + Real.log f) ^ 2 := by
  have hχ1 : χ ≠ 1 := ne_one_of_isPrimitive χ hχ hf
  have hlog0 : (0 : ℝ) ≤ Real.log f := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ f))
  have h1logf : (0 : ℝ) < 1 + Real.log f := by linarith
  have hden : (0 : ℝ) < 4 * (1 + Real.log f) := by linarith
  have hne : (1 + Real.log f) ≠ 0 := ne_of_gt h1logf
  set r : ℝ := 1 / (4 * (1 + Real.log f)) with hr
  have hrpos : 0 < r := by rw [hr]; exact div_pos one_pos hden
  have hrle : r ≤ 1 / 4 := by
    rw [hr]; exact one_div_le_one_div_of_le (by norm_num) (by nlinarith [hlog0])
  have hσlo' : 1 - r ≤ σ := by rw [hr]; exact hσlo
  have h2r_eq : 2 * r = 1 / (2 * (1 + Real.log f)) := by rw [hr]; field_simp; ring
  have h2rlog : 2 * r ≤ 1 / (1 + Real.log f) := by
    rw [h2r_eq]; exact one_div_le_one_div_of_le h1logf (by linarith)
  set C : ℝ := 5 * Real.exp 1 * (1 + Real.log f) * (5 / 4) with hCdef
  have hCcoef : (0 : ℝ) ≤ 5 * Real.exp 1 * (1 + Real.log f) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos 1).le) (by linarith)
  have hsphere : ∀ z ∈ sphere (σ : ℂ) r, ‖LFunction χ z‖ ≤ C := by
    intro z hz
    rw [mem_sphere, Complex.dist_eq] at hz
    have hzsub : |z.re - σ| ≤ r := by
      have h := Complex.abs_re_le_norm (z - (σ : ℂ))
      rw [Complex.sub_re, Complex.ofReal_re, hz] at h; exact h
    have hzre : σ - r ≤ z.re := by have := abs_le.mp hzsub; linarith [this.1]
    have hσ0 : (0 : ℝ) ≤ σ := by linarith [hσlo', hrle]
    have hznorm : ‖z‖ ≤ σ + r := by
      calc ‖z‖ = ‖(σ : ℂ) + (z - (σ : ℂ))‖ := by ring_nf
        _ ≤ ‖(σ : ℂ)‖ + ‖z - (σ : ℂ)‖ := norm_add_le _ _
        _ ≤ σ + r := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hσ0, hz]
    have hzlo : 1 - 1 / (1 + Real.log f) ≤ z.re := by linarith [hzre, hσlo', h2rlog]
    have hzhalf : (1 : ℝ) / 2 ≤ z.re := by linarith [hzre, hσlo', hrle]
    have hg := LFunction_norm_le_near_one χ hχ hf hzlo hzhalf
    calc ‖LFunction χ z‖ ≤ 5 * Real.exp 1 * (1 + Real.log f) * ‖z‖ := hg
      _ ≤ 5 * Real.exp 1 * (1 + Real.log f) * (5 / 4) :=
          mul_le_mul_of_nonneg_left (by linarith [hznorm, hσhi, hrle]) hCcoef
      _ = C := by rw [hCdef]
  have hdcc : DiffContOnCl ℂ (LFunction χ) (ball (σ : ℂ) r) :=
    (differentiable_LFunction hχ1).diffContOnCl
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hrpos hdcc hsphere
  have hCr : C / r = 25 * Real.exp 1 * (1 + Real.log f) ^ 2 := by
    rw [hCdef, hr]; field_simp; ring
  calc ‖deriv (LFunction χ) (σ : ℂ)‖ ≤ C / r := hcauchy
    _ = 25 * Real.exp 1 * (1 + Real.log f) ^ 2 := hCr
theorem LFunction_one_re_le_mvt_sharp {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)
    (hχ : χ.IsPrimitive) (hf : 2 ≤ f) {β : ℝ} (hzero : LFunction χ (β : ℂ) = 0)
    (hβlo : 1 - 1 / (4 * (1 + Real.log f)) ≤ β) (hβhi : β < 1) :
    (LFunction χ 1).re ≤ (1 - β) * (25 * Real.exp 1 * (1 + Real.log f) ^ 2) := by
  have hχ1 : χ ≠ 1 := ne_one_of_isPrimitive χ hχ hf
  set K : ℝ := 25 * Real.exp 1 * (1 + Real.log f) ^ 2 with hKdef
  set F' : ℝ → ℂ := fun σ => deriv (LFunction χ) (σ : ℂ) with hF'def
  have hderiv : ∀ σ ∈ Set.uIcc β (1 : ℝ),
      HasDerivAt (fun t : ℝ => LFunction χ (t : ℂ)) (F' σ) σ :=
    fun σ _ => (differentiable_LFunction hχ1 (σ : ℂ)).hasDerivAt.comp_ofReal
  have hana : AnalyticOnNhd ℂ (LFunction χ) Set.univ :=
    (differentiable_LFunction hχ1).differentiableOn.analyticOnNhd isOpen_univ
  have hcontF' : Continuous F' :=
    (continuousOn_univ.mp hana.deriv.continuousOn).comp Complex.continuous_ofReal
  have hint : IntervalIntegrable F' volume β 1 := hcontF'.intervalIntegrable _ _
  have hFTC : (∫ σ in β..(1 : ℝ), F' σ) = LFunction χ 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
      show ((1 : ℝ) : ℂ) = (1 : ℂ) by norm_num, hzero, sub_zero]
  have hnorm_int : ‖(∫ σ in β..(1 : ℝ), F' σ)‖ ≤ (1 - β) * K := by
    have hbnd : ∀ σ ∈ Set.uIoc β (1 : ℝ), ‖F' σ‖ ≤ K := by
      intro σ hσ
      rw [Set.uIoc_of_le hβhi.le, Set.mem_Ioc] at hσ
      exact norm_deriv_LFunction_near_one χ hχ hf (by linarith [hσ.1]) hσ.2
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hbnd
    rwa [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - β), mul_comm] at h
  calc (LFunction χ 1).re ≤ ‖LFunction χ 1‖ := Complex.re_le_norm _
    _ = ‖(∫ σ in β..(1 : ℝ), F' σ)‖ := by rw [hFTC]
    _ ≤ (1 - β) * K := hnorm_int
lemma log_le_rpow_div {x : ℝ} (hx : 0 < x) {d : ℝ} (hd : 0 < d) : Real.log x ≤ x ^ d / d := by
  have h1 : d * Real.log x ≤ x ^ d - 1 := by
    rw [← Real.log_rpow hx]; exact Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx d)
  rw [le_div_iff₀ hd, mul_comm]
  linarith [Real.rpow_pos_of_pos hx d]
lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hsx
  have h2 : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt hx.le
  linarith
lemma diskConst_le {N : ℕ} (hN : 1 ≤ N) : diskConst N ≤ 81 / 2 * (N : ℝ) ^ 2 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt N := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hN1
  have h3sqrt : 1 + Real.log N ≤ 3 * Real.sqrt N := by linarith [log_le_two_sqrt hN0, hsqrt1]
  have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
  unfold diskConst
  calc 27 / 2 * Real.sqrt N * (1 + Real.log N) * N
      ≤ 27 / 2 * Real.sqrt N * (3 * Real.sqrt N) * N := by
        apply mul_le_mul_of_nonneg_right _ hN0.le
        exact mul_le_mul_of_nonneg_left h3sqrt (by positivity)
    _ = 81 / 2 * (Real.sqrt N * Real.sqrt N) * N := by ring
    _ = 81 / 2 * (N : ℝ) * N := by rw [hsq]
    _ = 81 / 2 * (N : ℝ) ^ 2 := by ring
theorem norm_LFunction_one_imprim_le {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N) (hN : 2 ≤ N)
    (hψ1 : ψ ≠ 1) :
    ‖LFunction ψ 1‖ ≤ 5 * Real.exp 1 * (1 + Real.log N) * (eulerC * (1 + Real.log N)) := by
  have hlogNnn : (0 : ℝ) ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hsplit : LFunction ψ 1 = LFunction ψ.primitiveCharacter 1 * eulerCorr ψ 1 :=
    LFunction_eq_primitive_mul ψ (Or.inl hψ1)
  have hprim1 : ψ.primitiveCharacter ≠ 1 := fun h =>
    hψ1 (by rw [← changeLevel_primitiveCharacter ψ, h, changeLevel_one])
  have hcond2 : 2 ≤ ψ.conductor := by
    have hc1 : ψ.conductor ≠ 1 := fun h => hψ1 (eq_one_iff_conductor_eq_one.mpr h)
    have := ψ.conductor_ne_zero; omega
  have hcondN : ψ.conductor ≤ N :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) (conductor_dvd_level ψ)
  have hgprim : ‖LFunction ψ.primitiveCharacter 1‖ ≤ 5 * Real.exp 1 * (1 + Real.log ψ.conductor) :=
    LFunction_apply_one_norm_le ψ.primitiveCharacter (primitiveCharacter_isPrimitive ψ) hcond2
  have hcorr : ‖eulerCorr ψ 1‖ ≤ eulerC * (1 + Real.log N) := norm_eulerCorr_one_le ψ hN
  have hcondR : (ψ.conductor : ℝ) ≤ N := by exact_mod_cast hcondN
  have hcond1R : (1 : ℝ) ≤ (ψ.conductor : ℝ) := by exact_mod_cast (by omega : 1 ≤ ψ.conductor)
  have hlog : Real.log ψ.conductor ≤ Real.log N := Real.log_le_log (by linarith) hcondR
  have hgprim' : ‖LFunction ψ.primitiveCharacter 1‖ ≤ 5 * Real.exp 1 * (1 + Real.log N) :=
    le_trans hgprim (mul_le_mul_of_nonneg_left (by linarith)
      (by positivity))
  have h5eNnn : (0 : ℝ) ≤ 5 * Real.exp 1 * (1 + Real.log N) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos 1).le) (by linarith)
  rw [hsplit, norm_mul]
  exact mul_le_mul hgprim' hcorr (norm_nonneg _) h5eNnn
noncomputable def oneB (N : ℕ) : ℝ :=
  5 * Real.exp 1 * (1 + Real.log N) * (eulerC * (1 + Real.log N))
lemma oneB_pos {N : ℕ} (hN : 1 ≤ N) : 0 < oneB N := by
  have : (0 : ℝ) ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  unfold oneB; have := eulerC_pos; positivity
theorem siegel_L_one_lower_near {q₁ q : ℕ} [NeZero q₁] [NeZero q]
    (χ₁ : DirichletCharacter ℂ q₁) (χ : DirichletCharacter ℂ q)
    (hp₁ : χ₁.IsPrimitive) (hpχ : χ.IsPrimitive)
    (hsq₁ : χ₁ ^ 2 = 1) (hsqχ : χ ^ 2 = 1) (hχ₁1 : χ₁ ≠ 1) (hχ1 : χ ≠ 1)
    (hdist : ∀ (h : q₁ = q), (h ▸ χ₁) ≠ χ)
    {β₁ : ℝ} (hz₁ : LFunction χ₁ (β₁ : ℂ) = 0) (hβlo : (19 / 20 : ℝ) ≤ β₁) (hβhi : β₁ < 1) :
    (1 - β₁) / 4 * (diskConst (q₁ * q) ^ 3) ^ (-(3 * (1 - β₁)))
        / (oneB (q₁ * q) * oneB (q₁ * q)) / (eulerC * (1 + Real.log ((q₁ * q : ℕ) : ℝ)))
      ≤ (LFunction χ 1).re := by
  set N : ℕ := q₁ * q with hNdef
  haveI : NeZero N := ⟨Nat.mul_ne_zero (NeZero.ne q₁) (NeZero.ne q)⟩
  have hq₁2 : 2 ≤ q₁ := by
    have hc1 : χ₁.conductor ≠ 1 := fun h => hχ₁1 (eq_one_iff_conductor_eq_one.mpr h)
    rw [(hp₁ : χ₁.conductor = q₁)] at hc1; have := NeZero.ne q₁; omega
  have hN2 : 2 ≤ N := by
    rw [hNdef]; calc 2 ≤ q₁ := hq₁2
      _ = q₁ * 1 := (mul_one _).symm
      _ ≤ q₁ * q := by
          apply Nat.mul_le_mul_left; exact Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h₁dvd : q₁ ∣ N := dvd_mul_right q₁ q
  have hdvd : q ∣ N := dvd_mul_left q q₁
  set χ₁' : DirichletCharacter ℂ N := changeLevel h₁dvd χ₁ with hχ₁'
  set χ' : DirichletCharacter ℂ N := changeLevel hdvd χ with hχ'
  have hsq1' : χ₁' ^ 2 = 1 := changeLevel_quadratic h₁dvd hsq₁
  have hsq2' : χ' ^ 2 = 1 := changeLevel_quadratic hdvd hsqχ
  have h1 : χ₁' ≠ 1 := changeLevel_ne_one h₁dvd hp₁ hχ₁1
  have h2 : χ' ≠ 1 := changeLevel_ne_one hdvd hpχ hχ1
  have hp' : χ₁' * χ' ≠ 1 := product_ne_one h₁dvd hdvd hp₁ hpχ hsqχ hdist
  have hzero' : LFunction χ₁' (β₁ : ℂ) = 0 := by
    rw [hχ₁', LFunction_changeLevel h₁dvd χ₁ (Or.inl hχ₁1), hz₁, zero_mul]
  set D : ℝ := diskConst N with hDdef
  have hD1 : (1 : ℝ) ≤ D := one_le_diskConst
  have hM : (1 : ℝ) ≤ D ^ 3 := by
    calc (1 : ℝ) = 1 ^ 3 := by norm_num
      _ ≤ D ^ 3 := by gcongr
  have hMbnd : ∀ z ∈ ball (2 : ℂ) (3 / 2),
      ‖LFunction χ₁' z * LFunction χ' z * LFunction (χ₁' * χ') z‖ ≤ D ^ 3 :=
    fun z hz => fourfold_disk_bound χ₁' χ' h1 h2 hp' hz
  have hBpos : 0 < oneB N := oneB_pos (by omega)
  have hB₁ : (LFunction χ₁' 1).re ≤ oneB N :=
    le_trans (Complex.re_le_norm _) (norm_LFunction_one_imprim_le χ₁' hN2 h1)
  have hB₂ : (LFunction (χ₁' * χ') 1).re ≤ oneB N :=
    le_trans (Complex.re_le_norm _) (norm_LFunction_one_imprim_le (χ₁' * χ') hN2 hp')
  have hgold := goldfeld_L_one_lower estermannPositivity χ₁' χ' hsq1' hsq2' h1 h2 hp' hM hMbnd
    hB₁ hB₂ hBpos hBpos hβlo hβhi hzero'
  have hPrel : LFunction χ' 1
      = LFunction χ 1 * ∏ p ∈ N.primeFactors, (1 - χ p * (p : ℂ) ^ (-(1 : ℂ))) := by
    rw [hχ']; exact LFunction_changeLevel hdvd χ (Or.inl hχ1)
  have hPbnd : ‖∏ p ∈ N.primeFactors, (1 - χ p * (p : ℂ) ^ (-(1 : ℂ)))‖
      ≤ eulerC * (1 + Real.log N) :=
    prod_norm_one_sub_le hN2 (fun p => χ p) (fun p => χ.norm_le_one _)
  have hlogNnn : (0 : ℝ) ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hEpos : (0 : ℝ) < eulerC * (1 + Real.log N) := by have := eulerC_pos; positivity
  have hLχ1pos : (0 : ℂ) < LFunction χ 1 := LFunction_apply_one_pos hχ1 hsqχ
  obtain ⟨hLχ1re, hLχ1im⟩ := Complex.pos_iff.mp hLχ1pos
  set P : ℂ := ∏ p ∈ N.primeFactors, (1 - χ p * (p : ℂ) ^ (-(1 : ℂ))) with hP
  have hre : (LFunction χ' 1).re = (LFunction χ 1).re * P.re := by
    rw [hPrel, Complex.mul_re, ← hLχ1im]; ring
  have hPre : P.re ≤ eulerC * (1 + Real.log N) := le_trans (Complex.re_le_norm P) hPbnd
  have hup : (LFunction χ' 1).re ≤ (LFunction χ 1).re * (eulerC * (1 + Real.log N)) := by
    rw [hre]; exact mul_le_mul_of_nonneg_left hPre hLχ1re.le
  have hchain : (1 - β₁) / 4 * (D ^ 3) ^ (-(3 * (1 - β₁))) / (oneB N * oneB N)
      ≤ (LFunction χ 1).re * (eulerC * (1 + Real.log N)) := le_trans hgold hup
  exact (div_le_iff₀ hEpos).mpr hchain
lemma diskConst_cube_rpow_lower {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 0 ≤ t) :
    ((81 / 2 : ℝ) * (N : ℝ) ^ 2) ^ (-(9 * t)) ≤ (diskConst N ^ 3) ^ (-(3 * t)) := by
  haveI : NeZero N := ⟨by omega⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hd0 : 0 < diskConst N := lt_of_lt_of_le zero_lt_one one_le_diskConst
  have hY0 : (0 : ℝ) < (81 / 2) * (N : ℝ) ^ 2 := by positivity
  have hle : diskConst N ≤ (81 / 2) * (N : ℝ) ^ 2 := diskConst_le hN
  have hcube : (diskConst N) ^ 3 ≤ ((81 / 2) * (N : ℝ) ^ 2) ^ 3 := by
    apply pow_le_pow_left₀ hd0.le hle
  have hYcube_eq : (((81 / 2 : ℝ) * (N : ℝ) ^ 2) ^ 3) ^ (-(3 * t))
      = ((81 / 2 : ℝ) * (N : ℝ) ^ 2) ^ (-(9 * t)) := by
    rw [← Real.rpow_natCast ((81 / 2 : ℝ) * (N : ℝ) ^ 2) 3, ← Real.rpow_mul hY0.le]
    congr 1; push_cast; ring
  rw [← hYcube_eq]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) hcube (by linarith)
lemma poly_lower {q₁ q : ℕ} (hq₁ : 1 ≤ q₁) (hq : 1 ≤ q) {t ε : ℝ} (ht : 0 < t) (_hε : 0 < ε)
    (htε : 18 * t ≤ ε / 2) :
    (81 / 2 : ℝ) ^ (-(9 * t)) * (q₁ : ℝ) ^ (-(ε / 2)) * (q : ℝ) ^ (-(ε / 2))
      ≤ (diskConst (q₁ * q) ^ 3) ^ (-(3 * t)) := by
  have hN1 : 1 ≤ q₁ * q := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hN0 : (0 : ℝ) < ((q₁ * q : ℕ) : ℝ) := by exact_mod_cast hN1
  have hlow := diskConst_cube_rpow_lower (N := q₁ * q) hN1 ht.le
  refine le_trans ?_ hlow
  have hsplit : ((81 / 2 : ℝ) * ((q₁ * q : ℕ) : ℝ) ^ 2) ^ (-(9 * t))
      = (81 / 2 : ℝ) ^ (-(9 * t)) * ((q₁ * q : ℕ) : ℝ) ^ (-(18 * t)) := by
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast (((q₁ * q : ℕ) : ℝ)) 2, ← Real.rpow_mul hN0.le]
    congr 1; push_cast; ring
  rw [hsplit]
  have hNexp : ((q₁ * q : ℕ) : ℝ) ^ (-(ε / 2)) ≤ ((q₁ * q : ℕ) : ℝ) ^ (-(18 * t)) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by linarith)
  have hNsplit : ((q₁ * q : ℕ) : ℝ) ^ (-(ε / 2))
      = (q₁ : ℝ) ^ (-(ε / 2)) * (q : ℝ) ^ (-(ε / 2)) := by
    rw [show ((q₁ * q : ℕ) : ℝ) = (q₁ : ℝ) * (q : ℝ) by push_cast; ring,
      Real.mul_rpow (by positivity) (by positivity)]
  calc (81 / 2 : ℝ) ^ (-(9 * t)) * (q₁ : ℝ) ^ (-(ε / 2)) * (q : ℝ) ^ (-(ε / 2))
      = (81 / 2 : ℝ) ^ (-(9 * t)) * ((q₁ : ℝ) ^ (-(ε / 2)) * (q : ℝ) ^ (-(ε / 2))) := by ring
    _ = (81 / 2 : ℝ) ^ (-(9 * t)) * ((q₁ * q : ℕ) : ℝ) ^ (-(ε / 2)) := by rw [← hNsplit]
    _ ≤ (81 / 2 : ℝ) ^ (-(9 * t)) * ((q₁ * q : ℕ) : ℝ) ^ (-(18 * t)) :=
        mul_le_mul_of_nonneg_left hNexp (Real.rpow_nonneg (by norm_num) _)
lemma one_add_log_le_rpow {x : ℝ} (hx : 1 ≤ x) {d : ℝ} (hd : 0 < d) :
    1 + Real.log x ≤ (1 + 1 / d) * x ^ d := by
  have hx0 : 0 < x := by linarith
  have h1 : Real.log x ≤ x ^ d / d := log_le_rpow_div hx0 hd
  have hxd1 : 1 ≤ x ^ d := Real.one_le_rpow hx hd.le
  have heq : (1 + 1 / d) * x ^ d = x ^ d + x ^ d / d := by ring
  rw [heq]; linarith
lemma LB_ratio_lower {q₁ : ℕ} (hq₁ : 2 ≤ q₁) {β₁ ε : ℝ} (hβ₁lo : (19 / 20 : ℝ) ≤ β₁)
    (hβ₁hi : β₁ < 1) (hε : 0 < ε) (htε : 18 * (1 - β₁) ≤ ε / 2) :
    ∃ C > 0, ∀ (q : ℕ), 2 ≤ q →
      C * (q : ℝ) ^ (-ε) ≤
        (1 - β₁) / 4 * (diskConst (q₁ * q) ^ 3) ^ (-(3 * (1 - β₁)))
          / (oneB (q₁ * q) * oneB (q₁ * q)) / (eulerC * (1 + Real.log ((q₁ * q : ℕ) : ℝ)))
          / (25 * Real.exp 1 * (1 + Real.log q) ^ 2) := by
  set t : ℝ := 1 - β₁ with ht
  have ht0 : 0 < t := by rw [ht]; linarith
  have hlogq₁nn : (0 : ℝ) ≤ Real.log q₁ := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q₁))
  have heC : 0 < eulerC := eulerC_pos
  have hε14 : (0 : ℝ) < ε / 14 := by positivity
  have h14inv : (1 : ℝ) + 1 / (ε / 14) = 1 + 14 / ε := by rw [one_div_div]
  set A₀ : ℝ := (81 / 2 : ℝ) ^ (-(9 * t)) * (q₁ : ℝ) ^ (-(ε / 2)) with hA₀
  have hA₀pos : 0 < A₀ := by
    rw [hA₀]
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < q₁)) _)
  set A₁ : ℝ :=
    625 * Real.exp 1 ^ 3 * eulerC ^ 3 * (1 + Real.log q₁) ^ 5 * (1 + 14 / ε) ^ 7 with hA₁
  have h1logq₁ : (0 : ℝ) < 1 + Real.log q₁ := by linarith
  have h114ε : (0 : ℝ) < 1 + 14 / ε := by
    have : 0 < 14 / ε := by positivity
    linarith
  have hA₁pos : 0 < A₁ := by
    rw [hA₁]
    have h1 : (0 : ℝ) < 625 * Real.exp 1 ^ 3 * eulerC ^ 3 * (1 + Real.log q₁) ^ 5 :=
      mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos (Real.exp_pos 1) 3)) (pow_pos heC 3))
        (pow_pos h1logq₁ 5)
    exact mul_pos h1 (pow_pos h114ε 7)
  refine ⟨t / 4 * A₀ / A₁, div_pos (mul_pos (by linarith) hA₀pos) hA₁pos, ?_⟩
  intro q hq
  have hq1 : 1 ≤ q := by omega
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hqpos : (0 : ℝ) < q := by linarith
  have hlogqnn : (0 : ℝ) ≤ Real.log q := Real.log_nonneg hqR
  have h1logq : (0 : ℝ) < 1 + Real.log q := by linarith
  have hlogN : Real.log ((q₁ * q : ℕ) : ℝ) = Real.log q₁ + Real.log q := by
    rw [Nat.cast_mul,
      Real.log_mul (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))]
  have hpoly : A₀ * (q : ℝ) ^ (-(ε / 2)) ≤ (diskConst (q₁ * q) ^ 3) ^ (-(3 * t)) := by
    rw [hA₀]; exact poly_lower (by omega) hq1 ht0 hε htε
  have hden_eq : oneB (q₁ * q) * oneB (q₁ * q) * (eulerC * (1 + Real.log ((q₁ * q : ℕ) : ℝ)))
      * (25 * Real.exp 1 * (1 + Real.log q) ^ 2)
      = 625 * Real.exp 1 ^ 3 * eulerC ^ 3 * (1 + Real.log ((q₁ * q : ℕ) : ℝ)) ^ 5
          * (1 + Real.log q) ^ 2 := by
    unfold oneB; ring
  have hlogNle : 1 + Real.log ((q₁ * q : ℕ) : ℝ) ≤ (1 + Real.log q₁) * (1 + Real.log q) := by
    rw [hlogN]; nlinarith [mul_nonneg hlogq₁nn hlogqnn]
  have hlogNnn : (0 : ℝ) ≤ 1 + Real.log ((q₁ * q : ℕ) : ℝ) := by rw [hlogN]; linarith
  have hlogN5 : (1 + Real.log ((q₁ * q : ℕ) : ℝ)) ^ 5
      ≤ ((1 + Real.log q₁) * (1 + Real.log q)) ^ 5 :=
    pow_le_pow_left₀ hlogNnn hlogNle 5
  have hu7 : (1 + Real.log q) ^ 7 ≤ (1 + 14 / ε) ^ 7 * (q : ℝ) ^ (ε / 2) := by
    have h1 := one_add_log_le_rpow hqR hε14
    rw [h14inv] at h1
    calc (1 + Real.log q) ^ 7 ≤ ((1 + 14 / ε) * (q : ℝ) ^ (ε / 14)) ^ 7 :=
          pow_le_pow_left₀ (by linarith) h1 7
      _ = (1 + 14 / ε) ^ 7 * ((q : ℝ) ^ (ε / 14)) ^ (7 : ℕ) := by rw [mul_pow]
      _ = (1 + 14 / ε) ^ 7 * (q : ℝ) ^ (ε / 2) := by
          congr 1
          rw [← Real.rpow_natCast ((q : ℝ) ^ (ε / 14)) 7, ← Real.rpow_mul hqpos.le,
            show (ε / 14) * ((7 : ℕ) : ℝ) = ε / 2 by push_cast; ring]
  have hden_le : oneB (q₁ * q) * oneB (q₁ * q) * (eulerC * (1 + Real.log ((q₁ * q : ℕ) : ℝ)))
      * (25 * Real.exp 1 * (1 + Real.log q) ^ 2) ≤ A₁ * (q : ℝ) ^ (ε / 2) := by
    rw [hden_eq, hA₁]
    have hconst : (0 : ℝ) ≤ 625 * Real.exp 1 ^ 3 * eulerC ^ 3 := by positivity
    calc 625 * Real.exp 1 ^ 3 * eulerC ^ 3 * (1 + Real.log ((q₁ * q : ℕ) : ℝ)) ^ 5
            * (1 + Real.log q) ^ 2
        ≤ 625 * Real.exp 1 ^ 3 * eulerC ^ 3 * ((1 + Real.log q₁) * (1 + Real.log q)) ^ 5
            * (1 + Real.log q) ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hlogN5 hconst
      _ = 625 * Real.exp 1 ^ 3 * eulerC ^ 3 * (1 + Real.log q₁) ^ 5 * (1 + Real.log q) ^ 7 := by
          ring
      _ ≤ 625 * Real.exp 1 ^ 3 * eulerC ^ 3 * (1 + Real.log q₁) ^ 5
            * ((1 + 14 / ε) ^ 7 * (q : ℝ) ^ (ε / 2)) := by
          apply mul_le_mul_of_nonneg_left hu7 (by positivity)
      _ = 625 * Real.exp 1 ^ 3 * eulerC ^ 3 * (1 + Real.log q₁) ^ 5 * (1 + 14 / ε) ^ 7
            * (q : ℝ) ^ (ε / 2) := by
          ring
  have hN1 : 1 ≤ q₁ * q := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hden_pos : (0 : ℝ) < oneB (q₁ * q) * oneB (q₁ * q)
      * (eulerC * (1 + Real.log ((q₁ * q : ℕ) : ℝ)))
      * (25 * Real.exp 1 * (1 + Real.log q) ^ 2) := by
    have hb : 0 < oneB (q₁ * q) := oneB_pos hN1
    have hEp : (0 : ℝ) < 1 + Real.log ((q₁ * q : ℕ) : ℝ) := by rw [hlogN]; linarith
    have hMv : (0 : ℝ) < 25 * Real.exp 1 * (1 + Real.log q) ^ 2 := by positivity
    exact mul_pos (mul_pos (mul_pos hb hb) (mul_pos heC hEp)) hMv
  rw [div_div]
  rw [div_div]
  rw [show oneB (q₁ * q) * oneB (q₁ * q)
        * (eulerC * (1 + Real.log ((q₁ * q : ℕ) : ℝ)) * (25 * Real.exp 1 * (1 + Real.log q) ^ 2))
      = oneB (q₁ * q) * oneB (q₁ * q) * (eulerC * (1 + Real.log ((q₁ * q : ℕ) : ℝ)))
        * (25 * Real.exp 1 * (1 + Real.log q) ^ 2) by ring]
  rw [le_div_iff₀ hden_pos]
  have hCpos : 0 < t / 4 * A₀ / A₁ := div_pos (mul_pos (by linarith) hA₀pos) hA₁pos
  have hCqnn : 0 ≤ t / 4 * A₀ / A₁ * (q : ℝ) ^ (-ε) :=
    mul_nonneg hCpos.le (Real.rpow_nonneg hqpos.le _)
  have hqcomb : (q : ℝ) ^ (-ε) * (q : ℝ) ^ (ε / 2) = (q : ℝ) ^ (-(ε / 2)) := by
    rw [← Real.rpow_add hqpos]; congr 1; ring
  calc t / 4 * A₀ / A₁ * (q : ℝ) ^ (-ε)
        * (oneB (q₁ * q) * oneB (q₁ * q) * (eulerC * (1 + Real.log ((q₁ * q : ℕ) : ℝ)))
          * (25 * Real.exp 1 * (1 + Real.log q) ^ 2))
      ≤ t / 4 * A₀ / A₁ * (q : ℝ) ^ (-ε) * (A₁ * (q : ℝ) ^ (ε / 2)) :=
        mul_le_mul_of_nonneg_left hden_le hCqnn
    _ = t / 4 * (A₀ * ((q : ℝ) ^ (-ε) * (q : ℝ) ^ (ε / 2))) := by
        field_simp
    _ = t / 4 * (A₀ * (q : ℝ) ^ (-(ε / 2))) := by rw [hqcomb]
    _ ≤ t / 4 * (diskConst (q₁ * q) ^ 3) ^ (-(3 * t)) :=
        mul_le_mul_of_nonneg_left hpoly (by linarith)
theorem siegel_theorem : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 →
      ∀ {β : ℝ}, LFunction χ (β : ℂ) = 0 → β < 1 → β ≤ 1 - C / (q : ℝ) ^ ε := by
  intro ε hε
  set dl : ℝ := min (ε / 36) (1 / 20) with hdldef
  have hdlpos : 0 < dl := by rw [hdldef]; exact lt_min (by positivity) (by norm_num)
  have hdl20 : dl ≤ 1 / 20 := min_le_right _ _
  have hdlε : dl ≤ ε / 36 := min_le_left _ _
  rcases siegel_dichotomy dl with hno | ⟨q₁, hq₁ne, χ₁, β₁, hp₁, hsq₁, hχ₁1, hz₁, hβ₁lo, hβ₁hi⟩
  ·
    refine ⟨dl, hdlpos, ?_⟩
    intro q _ χ hprim hsq hne β hzero hβ1
    have hnot := hno q χ hprim hsq hne hzero
    have hβlt : β < 1 - dl := by by_contra hc; exact hnot ⟨not_lt.mp hc, hβ1⟩
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
    have hqε : (1 : ℝ) ≤ (q : ℝ) ^ ε := Real.one_le_rpow hq1 hε.le
    have hle : dl / (q : ℝ) ^ ε ≤ dl := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [hqε, hdlpos.le]
    linarith [hβlt, hle]
  ·
    haveI : NeZero q₁ := hq₁ne
    have hq₁2 : 2 ≤ q₁ := by
      have hc1 : χ₁.conductor ≠ 1 := fun h => hχ₁1 (eq_one_iff_conductor_eq_one.mpr h)
      rw [(hp₁ : χ₁.conductor = q₁)] at hc1; have := NeZero.ne q₁; omega
    have hβ₁19 : (19 / 20 : ℝ) ≤ β₁ := by linarith [hβ₁lo, hdl20]
    have h18 : 18 * (1 - β₁) ≤ ε / 2 := by linarith [hβ₁lo, hdlε]
    obtain ⟨Cnear, hCnearpos, hCnear⟩ := LB_ratio_lower hq₁2 hβ₁19 hβ₁hi hε h18
    have hL1ne : LFunction χ₁ 1 ≠ 0 := LFunction_apply_one_ne_zero hχ₁1
    have hcont : ContinuousAt (fun t : ℝ => LFunction χ₁ (t : ℂ)) 1 :=
      ((differentiable_LFunction hχ₁1).continuous.comp Complex.continuous_ofReal).continuousAt
    have hf1 : (fun t : ℝ => LFunction χ₁ (t : ℂ)) 1 ≠ 0 := by
      simp only; rw [show ((1 : ℝ) : ℂ) = 1 by norm_num]; exact hL1ne
    have hev := hcont.eventually_ne hf1
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨r, hrpos, hgap⟩ := hev
    set Cfar : ℝ := 1 / (4 * (1 + 1 / ε)) with hCfardef
    have h1e : (0 : ℝ) < 1 + 1 / ε := by
      have hpos : 0 < 1 / ε := by positivity
      linarith
    have hCfarpos : 0 < Cfar := by rw [hCfardef]; positivity
    set C : ℝ := min Cnear (min Cfar (r * (q₁ : ℝ) ^ ε)) with hCdef
    have hCq₁pos : 0 < r * (q₁ : ℝ) ^ ε :=
      mul_pos hrpos (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < q₁)) _)
    have hCpos : 0 < C := by rw [hCdef]; exact lt_min hCnearpos (lt_min hCfarpos hCq₁pos)
    have hCle_near : C ≤ Cnear := by rw [hCdef]; exact min_le_left _ _
    have hCle_far : C ≤ Cfar := le_trans (by rw [hCdef]; exact min_le_right _ _) (min_le_left _ _)
    have hCle_q₁ : C ≤ r * (q₁ : ℝ) ^ ε :=
      le_trans (by rw [hCdef]; exact min_le_right _ _) (min_le_right _ _)
    refine ⟨C, hCpos, ?_⟩
    intro q _ χ hprim hsq hne β hzero hβ1
    have hq2 : 2 ≤ q := by
      have hc1 : χ.conductor ≠ 1 := fun h => hne (eq_one_iff_conductor_eq_one.mpr h)
      rw [(hprim : χ.conductor = q)] at hc1; have := NeZero.ne q; omega
    have hqR : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
    have hqpos : (0 : ℝ) < q := by linarith
    have hqεpos : (0 : ℝ) < (q : ℝ) ^ ε := Real.rpow_pos_of_pos hqpos _
    have hqneg : (q : ℝ) ^ (-ε) = ((q : ℝ) ^ ε)⁻¹ := Real.rpow_neg hqpos.le ε
    by_cases hdist : ∀ (h : q₁ = q), (h ▸ χ₁) ≠ χ
    ·
      by_cases hβnear : 1 - 1 / (4 * (1 + Real.log q)) ≤ β
      ·
        have hLB := siegel_L_one_lower_near χ₁ χ hp₁ hprim hsq₁ hsq hχ₁1 hne hdist hz₁ hβ₁19 hβ₁hi
        have hMVT := LFunction_one_re_le_mvt_sharp χ hprim hq2 hzero hβnear hβ1
        have hmvtpos : (0 : ℝ) < 25 * Real.exp 1 * (1 + Real.log q) ^ 2 := by
          have : (0 : ℝ) ≤ Real.log q := Real.log_nonneg hqR; positivity
        have hcomb : (1 - β₁) / 4 * (diskConst (q₁ * q) ^ 3) ^ (-(3 * (1 - β₁)))
            / (oneB (q₁ * q) * oneB (q₁ * q)) / (eulerC * (1 + Real.log ((q₁ * q : ℕ) : ℝ)))
            ≤ (1 - β) * (25 * Real.exp 1 * (1 + Real.log q) ^ 2) := le_trans hLB hMVT
        have hdivle : (1 - β₁) / 4 * (diskConst (q₁ * q) ^ 3) ^ (-(3 * (1 - β₁)))
            / (oneB (q₁ * q) * oneB (q₁ * q)) / (eulerC * (1 + Real.log ((q₁ * q : ℕ) : ℝ)))
            / (25 * Real.exp 1 * (1 + Real.log q) ^ 2) ≤ 1 - β :=
          (div_le_iff₀ hmvtpos).mpr hcomb
        have hCn := le_trans (hCnear q hq2) hdivle
        have hstep : C / (q : ℝ) ^ ε ≤ Cnear * (q : ℝ) ^ (-ε) := by
          rw [hqneg, ← div_eq_mul_inv]
          exact div_le_div_of_nonneg_right hCle_near hqεpos.le
        linarith [hCn, hstep]
      ·
        replace hβnear := not_le.mp hβnear
        have hlogbound : 1 + Real.log q ≤ (1 + 1 / ε) * (q : ℝ) ^ ε :=
          one_add_log_le_rpow hqR hε
        have hfar : Cfar / (q : ℝ) ^ ε ≤ 1 / (4 * (1 + Real.log q)) := by
          have h4log : (0 : ℝ) < 4 * (1 + Real.log q) := by
            have : (0 : ℝ) ≤ Real.log q := Real.log_nonneg hqR; positivity
          rw [div_le_div_iff₀ hqεpos h4log]
          have heq : Cfar * (4 * (1 + Real.log q)) = (1 + Real.log q) / (1 + 1 / ε) := by
            rw [hCfardef]; field_simp
          rw [one_mul, heq, div_le_iff₀ h1e]; nlinarith [hlogbound]
        have hCfle : C / (q : ℝ) ^ ε ≤ Cfar / (q : ℝ) ^ ε :=
          div_le_div_of_nonneg_right hCle_far hqεpos.le
        linarith [hβnear, hfar, hCfle]
    ·
      simp only [not_forall, not_not] at hdist
      obtain ⟨hqeq, hχeq⟩ := hdist
      subst hqeq
      rw [← hχeq] at hzero
      have hnotgap : ¬ dist β (1 : ℝ) < r := fun hlt => hgap hlt hzero
      have hdist_ge : r ≤ dist β 1 := not_lt.mp hnotgap
      have hβr : β ≤ 1 - r := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith : β - 1 ≤ 0)] at hdist_ge
        linarith
      have hq₁εpos : (0 : ℝ) < (q₁ : ℝ) ^ ε :=
        Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < q₁)) _
      have hCr : C / (q₁ : ℝ) ^ ε ≤ r := by
        rw [div_le_iff₀ hq₁εpos]; linarith [hCle_q₁]
      linarith [hβr, hCr]
end Salt.SW
end


-- Salt.SW.Kernel
section
open MeasureTheory Complex Set
noncomputable section
namespace Salt.SW
def kern : ℝ → ℂ := fun t => ((max 0 (1 - t) : ℝ) : ℂ)
lemma continuous_kern : Continuous kern :=
  Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.sub continuous_id))
lemma kern_eq_indicator_diff {t : ℝ} (ht : 0 < t) :
    kern t = Set.indicator (Ioc 0 1) (fun _ => (1 : ℂ)) t
           - Set.indicator (Ioc 0 1) (fun u : ℝ => (u : ℂ)) t := by
  simp only [kern]
  by_cases h : t ≤ 1
  · have hmem : t ∈ Ioc (0:ℝ) 1 := ⟨ht, h⟩
    rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem,
      max_eq_right (by linarith : (0:ℝ) ≤ 1 - t)]
    push_cast; ring
  · rw [not_le] at h
    have hnot : t ∉ Ioc (0:ℝ) 1 := by
      simp only [Set.mem_Ioc, not_and, not_le]; intro _; exact h
    rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hnot,
      max_eq_left (by linarith : (1:ℝ) - t ≤ 0)]
    push_cast; ring
lemma hasMellin_kern {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent kern s ∧ mellin kern s = 1 / (s * (s + 1)) := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hs1 : s + 1 ≠ 0 := by
    intro h
    have hre : (s + 1).re = 0 := by rw [h]; simp
    simp only [Complex.add_re, Complex.one_re] at hre
    linarith
  have h1 := hasMellin_one_Ioc hs
  have h2 := hasMellin_cpow_Ioc (s := s) (1 : ℂ) (by rw [Complex.one_re]; linarith)
  simp only [Complex.cpow_one] at h2
  have hsub := hasMellin_sub h1.1 h2.1
  rw [h1.2, h2.2] at hsub
  refine ⟨?_, ?_⟩
  · rw [MellinConvergent]
    refine hsub.1.congr_fun ?_ measurableSet_Ioi
    intro t ht
    simp only [kern_eq_indicator_diff ht]
  · have hmel : mellin kern s = mellin (fun t => Set.indicator (Ioc 0 1) (fun _ => (1:ℂ)) t
        - Set.indicator (Ioc 0 1) (fun u : ℝ => (u:ℂ)) t) s := by
      simp only [mellin]
      refine setIntegral_congr_fun measurableSet_Ioi ?_
      intro t ht
      simp only [kern_eq_indicator_diff ht]
    rw [hmel, hsub.2]
    field_simp
    ring
lemma s_ne_zero {c : ℝ} (hc : 0 < c) (t : ℝ) : ((c:ℂ) + (t:ℂ) * I) ≠ 0 := by
  have hre : ((c:ℂ) + (t:ℂ) * I).re = c := by simp
  intro h; rw [h] at hre; simp at hre; linarith
lemma s1_ne_zero {c : ℝ} (hc : 0 < c) (t : ℝ) : ((c:ℂ) + (t:ℂ) * I + 1) ≠ 0 := by
  have hre : ((c:ℂ) + (t:ℂ) * I + 1).re = c + 1 := by simp
  intro h; rw [h] at hre; simp at hre; linarith
lemma integrable_inv_c_sq_add_sq {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ => (c ^ 2 + t ^ 2)⁻¹) := by
  have hg : Integrable (fun u : ℝ => (c ^ 2)⁻¹ * (1 + u ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul ((c ^ 2)⁻¹)
  have hcomp : Integrable (fun t : ℝ => (c ^ 2)⁻¹ * (1 + (c⁻¹ * t) ^ 2)⁻¹) :=
    (integrable_comp_mul_left_iff (fun u => (c ^ 2)⁻¹ * (1 + u ^ 2)⁻¹)
      (inv_ne_zero hc.ne')).2 hg
  refine hcomp.congr ?_
  filter_upwards with t
  have hcne : c ≠ 0 := hc.ne'
  have hne : c ^ 2 + t ^ 2 ≠ 0 := by positivity
  field_simp
lemma norm_inv_denom_le {c : ℝ} (hc : 0 < c) (t : ℝ) :
    ‖(((c:ℂ) + (t:ℂ) * I) * ((c:ℂ) + (t:ℂ) * I + 1))⁻¹‖ ≤ (c ^ 2 + t ^ 2)⁻¹ := by
  have hns : ‖(c:ℂ) + (t:ℂ) * I‖ = Real.sqrt (c ^ 2 + t ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]; congr 1; simp
  have hns1 : ‖(c:ℂ) + (t:ℂ) * I + 1‖ = Real.sqrt ((c + 1) ^ 2 + t ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]; congr 1; simp
  have hle : c ^ 2 + t ^ 2 ≤ ‖(c:ℂ) + (t:ℂ) * I‖ * ‖(c:ℂ) + (t:ℂ) * I + 1‖ := by
    rw [hns, hns1]
    calc c ^ 2 + t ^ 2
        = Real.sqrt ((c ^ 2 + t ^ 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt ((c ^ 2 + t ^ 2) * ((c + 1) ^ 2 + t ^ 2)) := by
            apply Real.sqrt_le_sqrt; nlinarith [sq_nonneg t, hc.le, sq_nonneg c]
      _ = Real.sqrt (c ^ 2 + t ^ 2) * Real.sqrt ((c + 1) ^ 2 + t ^ 2) :=
            Real.sqrt_mul (by positivity) _
  rw [norm_inv, norm_mul]
  gcongr
lemma integrable_inv_denom {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ => (((c:ℂ) + (t:ℂ) * I) * ((c:ℂ) + (t:ℂ) * I + 1))⁻¹) := by
  refine (integrable_inv_c_sq_add_sq hc).mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    apply Continuous.inv₀
    · fun_prop
    · intro t; exact mul_ne_zero (s_ne_zero hc t) (s1_ne_zero hc t)
  · filter_upwards with t; exact norm_inv_denom_le hc t
lemma verticalIntegrable_mellin_kern {c : ℝ} (hc : 0 < c) :
    Complex.VerticalIntegrable (mellin kern) c := by
  rw [Complex.VerticalIntegrable]
  refine (integrable_inv_denom hc).congr ?_
  filter_upwards with t
  have hsre : 0 < ((c:ℂ) + (t:ℂ) * I).re := by simp; linarith
  rw [(hasMellin_kern hsre).2, one_div]
lemma reflect {y : ℝ} (hy : 0 < y) (s : ℂ) :
    ((1 / y : ℝ) : ℂ) ^ (-s) = (y : ℂ) ^ s := by
  have h1 : ((1 / y : ℝ) : ℂ) = ((y : ℂ))⁻¹ := by push_cast; ring
  have harg : ((y : ℂ)).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hy.le]; exact Real.pi_pos.ne
  rw [h1, Complex.cpow_neg, Complex.inv_cpow (y : ℂ) s harg, inv_inv]
lemma kern_value {y : ℝ} (hy : 0 < y) :
    kern (1 / y) = if 1 ≤ y then (1 - 1 / (y : ℂ)) else 0 := by
  simp only [kern]
  by_cases h : 1 ≤ y
  · rw [if_pos h]
    have hle : (1 : ℝ) / y ≤ 1 := by rw [div_le_one hy]; exact h
    rw [max_eq_right (by linarith : (0:ℝ) ≤ 1 - 1 / y)]
    push_cast; ring
  · rw [if_neg h]
    rw [not_le] at h
    have hge : (1 : ℝ) ≤ 1 / y := by rw [le_div_iff₀ hy]; linarith
    rw [max_eq_left (by linarith : (1:ℝ) - 1 / y ≤ 0)]
    simp
theorem kernel_identity {y : ℝ} (hy : 0 < y) {c : ℝ} (hc : 0 < c) :
    (1 / (2 * Real.pi)) • ∫ t : ℝ,
        (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) /
          (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1))
      = if 1 ≤ y then (1 - 1 / (y : ℂ)) else 0 := by
  have hx : (0 : ℝ) < 1 / y := by positivity
  have hcre : 0 < ((c : ℂ)).re := by simpa using hc
  have hMC : MellinConvergent kern (↑c) := (hasMellin_kern hcre).1
  have hVI : Complex.VerticalIntegrable (mellin kern) c := verticalIntegrable_mellin_kern hc
  have hCont : ContinuousAt kern (1 / y) := continuous_kern.continuousAt
  have key := mellinInv_mellin_eq c kern hx hMC hVI hCont
  rw [kern_value hy] at key
  rw [← key, mellinInv]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall (fun t => ?_))
  dsimp only
  set s : ℂ := (c : ℂ) + (t : ℂ) * I with hs_def
  have hsre : 0 < s.re := by rw [hs_def]; simpa using hc
  rw [(hasMellin_kern hsre).2, reflect hy s, smul_eq_mul, mul_one_div]
lemma norm_ofReal_cpow_vert {b : ℝ} (hb : 0 ≤ b) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    ‖(b : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)‖ = b ^ c := by
  rcases eq_or_lt_of_le hb with h | h
  · rw [← h, Complex.ofReal_zero, Complex.zero_cpow (s_ne_zero hc t), norm_zero,
      Real.zero_rpow hc.ne']
  · rw [Complex.norm_cpow_eq_rpow_re_of_pos h]; simp
lemma integrable_Fterm (w : ℂ) {b : ℝ} (hb : 0 ≤ b) {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ => w * (b : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)
        / (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1))) := by
  rcases eq_or_lt_of_le hb with hb0 | hbpos
  · have : (fun t : ℝ => w * (b : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)
        / (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1))) = fun _ => 0 := by
      funext t
      rw [← hb0, Complex.ofReal_zero, Complex.zero_cpow (s_ne_zero hc t)]; ring
    rw [this]; exact integrable_zero _ _ _
  · refine ((integrable_inv_c_sq_add_sq hc).const_mul (‖w‖ * b ^ c)).mono' ?_ ?_
    · apply Continuous.aestronglyMeasurable
      refine Continuous.div (continuous_const.mul (Continuous.const_cpow (by fun_prop)
        (Or.inl (Complex.ofReal_ne_zero.mpr hbpos.ne')))) (by fun_prop) ?_
      intro t; exact mul_ne_zero (s_ne_zero hc t) (s1_ne_zero hc t)
    · filter_upwards with t
      calc ‖w * (b : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)
              / (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1))‖
          = (‖w‖ * b ^ c) * ‖(((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1))⁻¹‖ := by
            rw [norm_div, norm_mul, norm_ofReal_cpow_vert hbpos.le hc, norm_inv]; ring
        _ ≤ (‖w‖ * b ^ c) * (c ^ 2 + t ^ 2)⁻¹ := by
            gcongr; exact norm_inv_denom_le hc t
theorem kernel_sum_swap (a : ℕ → ℂ) {x : ℝ} (hx : 0 < x) {c : ℝ} (hc : 0 < c)
    (hsum : Summable (fun n : ℕ => ‖a n‖ * (x / n) ^ c)) :
    ∑' n : ℕ, (∫ t : ℝ, a n * ((x / n : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)
        / (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)))
      = ∫ t : ℝ, (∑' n : ℕ, a n * ((x / n : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I))
        / (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)) := by
  have hb : ∀ n : ℕ, (0 : ℝ) ≤ x / n := fun n => by positivity
  have hInt : ∀ n : ℕ, Integrable (fun t : ℝ => a n * ((x / n : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)
      / (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1))) :=
    fun n => integrable_Fterm (a n) (hb n) hc
  have hSum : Summable (fun n : ℕ => ∫ t : ℝ, ‖a n * ((x / n : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)
      / (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1))‖) := by
    have heq : (fun n : ℕ => ∫ t : ℝ, ‖a n * ((x / n : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)
        / (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1))‖)
        = fun n : ℕ => (‖a n‖ * (x / n) ^ c)
            * ∫ t : ℝ, ‖(((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1))⁻¹‖ := by
      funext n
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall (fun t => ?_))
      dsimp only
      rw [norm_div, norm_mul, norm_ofReal_cpow_vert (hb n) hc, norm_inv]; ring
    rw [heq]; exact hsum.mul_right _
  rw [integral_tsum_of_summable_integral_norm hInt hSum]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun t => ?_))
  dsimp only
  rw [tsum_div_const]
end Salt.SW
end
end

-- Salt.SW.Psi1Identity
section
open MeasureTheory Complex Set ArithmeticFunction

noncomputable section
namespace Salt.SW
lemma ofReal_div_cpow_eq {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : n ≠ 0) (s : ℂ) :
    ((x / n : ℝ) : ℂ) ^ s = (x : ℂ) ^ s / (n : ℂ) ^ s := by
  have harg : ((n : ℂ)).arg ≠ Real.pi := by
    rw [Complex.natCast_arg]; exact (Real.pi_pos).ne
  rw [show (x / (n : ℝ) : ℝ) = x * (n : ℝ)⁻¹ by ring, Complex.ofReal_mul,
    mul_cpow_ofReal_nonneg hx (by positivity), Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.inv_cpow _ _ harg, div_eq_mul_inv]
lemma integral_term_eq {x c : ℝ} {n : ℕ} (w : ℂ) :
    (∫ t : ℝ, w * ((x / n : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)
        / (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)))
      = w * ∫ t : ℝ, ((x / n : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)
        / (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)) := by
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun t => ?_))
  dsimp only
  rw [mul_div_assoc]
lemma riesz_tsum_eq (f : ℕ → ℂ) {x : ℝ} (hx : 0 ≤ x) {s : ℂ} (hs : s ≠ 0) :
    ∑' n : ℕ, f n * ((x / n : ℝ) : ℂ) ^ s = (x : ℂ) ^ s * LSeries f s := by
  rw [LSeries, ← tsum_mul_left]
  refine tsum_congr (fun n => ?_)
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Complex.zero_cpow hs]
  · rw [LSeries.term_of_ne_zero hn, ofReal_div_cpow_eq hx hn s]; ring
lemma riesz_summable_dom {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 0 ≤ x)
    {c : ℝ} (hc : 1 < c) :
    Summable (fun n : ℕ => ‖((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) n‖ * (x / n) ^ c) := by
  have hcre : 1 < ((c : ℂ)).re := by simpa using hc
  have hLS : LSeriesSummable ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (c : ℂ) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hcre
  have hnorm : Summable (fun n : ℕ => ‖LSeries.term ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (c : ℂ) n‖) :=
    summable_norm_iff.mpr hLS
  have hEq : (fun n : ℕ => ‖((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) n‖ * (x / n) ^ c)
      = fun n : ℕ => x ^ c * ‖LSeries.term ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) (c : ℂ) n‖ := by
    funext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.norm_term_eq, if_neg hn, Complex.ofReal_re,
        Real.div_rpow hx (Nat.cast_nonneg n)]
      ring
  rw [hEq]
  exact hnorm.mul_left (x ^ c)
theorem psi1_eq_integral {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 1 ≤ x)
    {c : ℝ} (hc : 1 < c) :
    psi1Chi x χ
      = (x : ℂ) * ((1 / (2 * Real.pi)) • ∫ t : ℝ,
          ((x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) /
              (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)))
            * LSeries ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) ((c : ℂ) + (t : ℂ) * I)) := by
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le one_pos hx
  have hc0 : (0 : ℝ) < c := lt_trans one_pos hc
  have hsum := riesz_summable_dom χ hx0.le hc
  have hInt : (∫ t : ℝ,
        ((x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) /
            (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)))
          * LSeries ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) ((c : ℂ) + (t : ℂ) * I))
      = ∑' n : ℕ, ∫ t : ℝ, ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) n * ((x / n : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)
          / (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)) := by
    rw [kernel_sum_swap ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) hx0 hc0 hsum]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun t => ?_))
    dsimp only
    rw [riesz_tsum_eq ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) hx0.le (s_ne_zero hc0 t)]
    ring
  have htail : ∀ n ∉ Finset.Icc 1 ⌊x⌋₊,
      (∫ t : ℝ, ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) n * ((x / n : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)
        / (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1))) = 0 := by
    intro n hn
    rw [integral_term_eq (((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) n)]
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
    rcases hn with h | h
    · have hn0 : n = 0 := Nat.lt_one_iff.mp h
      subst hn0
      rw [show ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ)) : ℕ → ℂ) 0 = 0 by simp, zero_mul]
    · have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (by omega : n ≠ 0)
      have hypos : (0 : ℝ) < x / n := div_pos hx0 hnR
      have hylt : x / n < 1 := by
        rw [div_lt_one hnR]
        have h1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
        have h2 : ((⌊x⌋₊ : ℝ) + 1) ≤ n := by exact_mod_cast Nat.succ_le_of_lt h
        linarith
      have hker := kernel_identity hypos hc0
      rw [if_neg (not_le.mpr hylt), Complex.real_smul] at hker
      have hJ0 := (mul_eq_zero.mp hker).resolve_left (by
        simp only [Complex.ofReal_eq_zero]
        exact (by positivity : (0 : ℝ) < 1 / (2 * Real.pi)).ne')
      rw [hJ0, mul_zero]
  rw [hInt, tsum_eq_sum htail, Finset.smul_sum, Finset.mul_sum]
  simp only [psi1Chi]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  rw [Finset.mem_Icc] at hn
  obtain ⟨hn1, hn2⟩ := hn
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn1
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hxn : (n : ℝ) ≤ x := le_trans (by exact_mod_cast hn2) (Nat.floor_le hx0.le)
  have hypos : (0 : ℝ) < x / n := div_pos hx0 hnR
  have hyge : 1 ≤ x / n := by rw [le_div_iff₀ hnR]; linarith
  have hker := kernel_identity hypos hc0
  rw [if_pos hyge] at hker
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  rw [integral_term_eq (((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) n), ← mul_smul_comm, hker]
  simp only [Pi.mul_apply]
  push_cast
  field_simp
theorem psi1_eq_integral_logDeriv {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 1 ≤ x)
    {c : ℝ} (hc : 1 < c) :
    psi1Chi x χ
      = (x : ℂ) * ((1 / (2 * Real.pi)) • ∫ t : ℝ,
          ((x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) /
              (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)))
            * (-deriv (LSeries (fun u : ℕ ↦ (χ u : ℂ))) ((c : ℂ) + (t : ℂ) * I)
                / LSeries (fun u : ℕ ↦ (χ u : ℂ)) ((c : ℂ) + (t : ℂ) * I))) := by
  rw [psi1_eq_integral χ hx hc]
  refine congrArg (fun z : ℂ => (x : ℂ) * ((1 / (2 * Real.pi)) • z)) ?_
  refine integral_congr_ae (Filter.Eventually.of_forall (fun t => ?_))
  dsimp only
  have hre : ((c : ℂ) + (t : ℂ) * I).re = c := by simp
  have hs : 1 < ((c : ℂ) + (t : ℂ) * I).re := by rw [hre]; exact hc
  rw [neg_logDeriv_LSeries_eq_LSeries_twist χ hs]
end Salt.SW
end
end

-- Salt.SW.ContourShift
section
open Complex Set MeasureTheory intervalIntegral
open scoped Topology Interval
noncomputable section
namespace Salt.SW
def rectBI (z w : ℂ) (f : ℂ → ℂ) : ℂ :=
  (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, f (x + w.im * I))
    + I * (∫ y : ℝ in z.im..w.im, f (w.re + y * I)) - I * (∫ y : ℝ in z.im..w.im, f (z.re + y * I))
def closedRect (z w : ℂ) : Set ℂ := [[z.re, w.re]] ×ℂ [[z.im, w.im]]
def openRect (z w : ℂ) : Set ℂ :=
  Ioo (min z.re w.re) (max z.re w.re) ×ℂ Ioo (min z.im w.im) (max z.im w.im)
lemma isOpen_openRect (z w : ℂ) : IsOpen (openRect z w) :=
  isOpen_Ioo.reProdIm isOpen_Ioo
lemma openRect_subset_closedRect (z w : ℂ) : openRect z w ⊆ closedRect z w := by
  intro s hs
  obtain ⟨hre, him⟩ := hs
  exact ⟨Set.Ioo_subset_Icc_self hre, Set.Ioo_subset_Icc_self him⟩
lemma closedRect_mem_nhds {z w p : ℂ} (hp : p ∈ openRect z w) : closedRect z w ∈ 𝓝 p :=
  Filter.mem_of_superset ((isOpen_openRect z w).mem_nhds hp) (openRect_subset_closedRect z w)
lemma rectBI_eq_zero_off_countable {z w : ℂ} {f : ℂ → ℂ} {s : Set ℂ} (hs : s.Countable)
    (Hc : ContinuousOn f (closedRect z w))
    (Hd : ∀ p ∈ openRect z w \ s, DifferentiableAt ℂ f p) :
    rectBI z w f = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable f z w s hs
    Hc Hd
  simpa only [rectBI, smul_eq_mul] using h
lemma rectBI_eq_zero_of_differentiableOn {z w : ℂ} {f : ℂ → ℂ}
    (H : DifferentiableOn ℂ f (closedRect z w)) : rectBI z w f = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f z w H
  simpa only [rectBI, smul_eq_mul] using h
lemma rectBI_dslope_eq_zero {z w p : ℂ} {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (closedRect z w)) (hp : p ∈ openRect z w) :
    rectBI z w (dslope φ p) = 0 := by
  have hpc : closedRect z w ∈ 𝓝 p := closedRect_mem_nhds hp
  have hφp : DifferentiableAt ℂ φ p := hφ.differentiableAt hpc
  refine rectBI_eq_zero_off_countable (s := {p}) (countable_singleton p) ?_ ?_
  · exact (continuousOn_dslope hpc).mpr ⟨hφ.continuousOn, hφp⟩
  · intro x hx
    have hxp : x ≠ p := fun h => hx.2 (mem_singleton_iff.mpr h)
    exact (differentiableAt_dslope_of_ne hxp).mpr (hφ.differentiableAt (closedRect_mem_nhds hx.1))
private lemma edge_split {a b : ℝ} {F g h : ℝ → ℂ} (φp : ℂ)
    (hg : IntervalIntegrable g volume a b) (hh : IntervalIntegrable h volume a b)
    (hpt : Set.EqOn F (fun t => g t + φp * h t) (Set.uIcc a b)) :
    (∫ t in a..b, F t) = (∫ t in a..b, g t) + φp * ∫ t in a..b, h t := by
  rw [intervalIntegral.integral_congr hpt,
    intervalIntegral.integral_add hg (hh.const_mul φp), intervalIntegral.integral_const_mul]
private lemma rect_edge {z w p : ℂ} {φ : ℂ → ℂ} {a b : ℝ}
    (hds : ContinuousOn (dslope φ p) (closedRect z w))
    (γ : ℝ → ℂ) (hγ : Continuous γ)
    (hmaps : Set.MapsTo γ (Set.uIcc a b) (closedRect z w))
    (hne : ∀ t ∈ Set.uIcc a b, γ t ≠ p) :
    (∫ t in a..b, φ (γ t) / (γ t - p))
      = (∫ t in a..b, dslope φ p (γ t)) + φ p * ∫ t in a..b, (γ t - p)⁻¹ := by
  refine edge_split (φ p) ((hds.comp hγ.continuousOn hmaps).intervalIntegrable)
    (((hγ.continuousOn.sub continuousOn_const).inv₀
      (fun t ht => sub_ne_zero.mpr (hne t ht))).intervalIntegrable) ?_
  intro t ht
  have hd : γ t - p ≠ 0 := sub_ne_zero.mpr (hne t ht)
  change φ (γ t) / (γ t - p) = dslope φ p (γ t) + φ p * (γ t - p)⁻¹
  rw [dslope_of_ne φ (hne t ht), slope_def_field]
  field_simp
  ring
theorem rectBI_cif {z w p : ℂ} {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (closedRect z w))
    (hzw_re : z.re < w.re) (hzw_im : z.im < w.im)
    (hp_re : z.re < p.re ∧ p.re < w.re) (hp_im : z.im < p.im ∧ p.im < w.im) :
    rectBI z w (fun s => φ s / (s - p)) = φ p * rectBI z w (fun s => (s - p)⁻¹) := by
  have hp : p ∈ openRect z w := by
    rw [openRect, mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo,
      min_eq_left hzw_re.le, max_eq_right hzw_re.le,
      min_eq_left hzw_im.le, max_eq_right hzw_im.le]
    exact ⟨hp_re, hp_im⟩
  have hpc : closedRect z w ∈ 𝓝 p := closedRect_mem_nhds hp
  have hφc : ContinuousOn φ (closedRect z w) := hφ.continuousOn
  have hds : ContinuousOn (dslope φ p) (closedRect z w) :=
    (continuousOn_dslope hpc).mpr ⟨hφc, hφ.differentiableAt hpc⟩
  have hmem : ∀ {x y : ℝ}, x ∈ Set.uIcc z.re w.re → y ∈ Set.uIcc z.im w.im →
      (↑x + ↑y * I) ∈ closedRect z w := by
    intro x y hx hy
    rw [closedRect, mem_reProdIm]
    refine ⟨?_, ?_⟩
    · simpa using hx
    · simpa using hy
  have hbot : ∀ t ∈ Set.uIcc z.re w.re, (↑t + ↑z.im * I : ℂ) ≠ p := fun t _ he => by
    have h2 := congrArg Complex.im he; simp at h2; linarith [hp_im.1]
  have htop : ∀ t ∈ Set.uIcc z.re w.re, (↑t + ↑w.im * I : ℂ) ≠ p := fun t _ he => by
    have h2 := congrArg Complex.im he; simp at h2; linarith [hp_im.2]
  have hrgt : ∀ t ∈ Set.uIcc z.im w.im, (↑w.re + ↑t * I : ℂ) ≠ p := fun t _ he => by
    have h2 := congrArg Complex.re he; simp at h2; linarith [hp_re.2]
  have hlft : ∀ t ∈ Set.uIcc z.im w.im, (↑z.re + ↑t * I : ℂ) ≠ p := fun t _ he => by
    have h2 := congrArg Complex.re he; simp at h2; linarith [hp_re.1]
  have Ebot := rect_edge hds (fun x => ↑x + ↑z.im * I) (by fun_prop)
    (fun x hx => hmem hx left_mem_uIcc) hbot
  have Etop := rect_edge hds (fun x => ↑x + ↑w.im * I) (by fun_prop)
    (fun x hx => hmem hx right_mem_uIcc) htop
  have Ergt := rect_edge hds (fun y => ↑w.re + ↑y * I) (by fun_prop)
    (fun y hy => hmem right_mem_uIcc hy) hrgt
  have Elft := rect_edge hds (fun y => ↑z.re + ↑y * I) (by fun_prop)
    (fun y hy => hmem left_mem_uIcc hy) hlft
  have h0 := rectBI_dslope_eq_zero hφ hp
  simp only [rectBI] at h0 ⊢
  rw [Ebot, Etop, Ergt, Elft]
  linear_combination h0
private lemma log_sub_log_neg_im_pos {w : ℂ} (hw : 0 < w.im) :
    Complex.log w - Complex.log (-w) = ↑Real.pi * I := by
  apply Complex.ext
  · simp [Complex.log_re, norm_neg]
  · simp [Complex.log_im, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hw]
private lemma log_sub_log_neg_im_neg {w : ℂ} (hw : w.im < 0) :
    Complex.log w - Complex.log (-w) = -(↑Real.pi * I) := by
  apply Complex.ext
  · simp [Complex.log_re, norm_neg]
  · simp [Complex.log_im, Complex.arg_neg_eq_arg_add_pi_of_im_neg hw]
private lemma winding_horiz (yc : ℝ) (p : ℂ) {a b : ℝ}
    (hs : ∀ t ∈ Set.uIcc a b, ((↑t + ↑yc * I) - p) ∈ slitPlane) :
    (∫ t in a..b, ((↑t + ↑yc * I) - p)⁻¹)
      = Complex.log ((↑b + ↑yc * I) - p) - Complex.log ((↑a + ↑yc * I) - p) := by
  have hcont : ContinuousOn (fun t : ℝ => ((↑t + ↑yc * I) - p)⁻¹) (Set.uIcc a b) :=
    ContinuousOn.inv₀
      ((Complex.continuous_ofReal.add continuous_const).sub continuous_const).continuousOn
      (fun t ht => slitPlane_ne_zero (hs t ht))
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => Complex.log ((↑t + ↑yc * I) - p)) (((↑t + ↑yc * I) - p)⁻¹) t := by
    intro t ht
    have e : HasDerivAt (fun v : ℂ => (v + ↑yc * I) - p) 1 (↑t : ℂ) := by
      simpa using ((hasDerivAt_id (↑t : ℂ)).add_const (↑yc * I)).sub_const p
    have h := (e.comp_ofReal).clog_real (hs t ht)
    rwa [one_div] at h
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
private lemma winding_vert (xc : ℝ) (p : ℂ) {a b : ℝ}
    (hs : ∀ t ∈ Set.uIcc a b, ((↑xc + ↑t * I) - p) ∈ slitPlane) :
    (∫ t in a..b, ((↑xc + ↑t * I) - p)⁻¹) * I
      = Complex.log ((↑xc + ↑b * I) - p) - Complex.log ((↑xc + ↑a * I) - p) := by
  have hcont : ContinuousOn (fun t : ℝ => ((↑xc + ↑t * I) - p)⁻¹ * I) (Set.uIcc a b) :=
    (ContinuousOn.inv₀
      ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub
        continuous_const).continuousOn
      (fun t ht => slitPlane_ne_zero (hs t ht))).mul continuousOn_const
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => Complex.log ((↑xc + ↑t * I) - p))
        (((↑xc + ↑t * I) - p)⁻¹ * I) t := by
    intro t ht
    have e : HasDerivAt (fun v : ℂ => (↑xc + v * I) - p) I (↑t : ℂ) := by
      simpa using (((hasDerivAt_id (↑t : ℂ)).mul_const I).const_add (↑xc : ℂ)).sub_const p
    have h := (e.comp_ofReal).clog_real (hs t ht)
    rwa [div_eq_inv_mul] at h
  rw [← intervalIntegral.integral_mul_const]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
private lemma winding_vert_left (xc : ℝ) (p : ℂ) {a b : ℝ}
    (hs : ∀ t ∈ Set.uIcc a b, (p - (↑xc + ↑t * I)) ∈ slitPlane) :
    (∫ t in a..b, ((↑xc + ↑t * I) - p)⁻¹) * I
      = Complex.log (p - (↑xc + ↑b * I)) - Complex.log (p - (↑xc + ↑a * I)) := by
  have hne : ∀ t ∈ Set.uIcc a b, ((↑xc + ↑t * I) - p) ≠ 0 := fun t ht h =>
    slitPlane_ne_zero (hs t ht)
      (by rw [show p - (↑xc + ↑t * I) = -(((↑xc + ↑t * I) - p)) by ring, h, neg_zero])
  have hcont : ContinuousOn (fun t : ℝ => ((↑xc + ↑t * I) - p)⁻¹ * I) (Set.uIcc a b) :=
    (ContinuousOn.inv₀
      ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub
        continuous_const).continuousOn hne).mul continuousOn_const
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => Complex.log (p - (↑xc + ↑t * I)))
        (((↑xc + ↑t * I) - p)⁻¹ * I) t := by
    intro t ht
    have e : HasDerivAt (fun v : ℂ => p - (↑xc + v * I)) (-I) (↑t : ℂ) := by
      simpa using (((hasDerivAt_id (↑t : ℂ)).mul_const I).const_add (↑xc : ℂ)).const_sub p
    have h := (e.comp_ofReal).clog_real (hs t ht)
    have hEq : (p - (↑xc + ↑t * I))⁻¹ * (-I) = ((↑xc + ↑t * I) - p)⁻¹ * I := by
      rw [show p - (↑xc + ↑t * I) = -(((↑xc + ↑t * I) - p)) by ring, inv_neg]; ring
    rw [div_eq_inv_mul, hEq] at h
    exact h
  rw [← intervalIntegral.integral_mul_const]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
theorem rectBI_inv_eq_two_pi_I {z w p : ℂ}
    (hp_re : z.re < p.re ∧ p.re < w.re) (hp_im : z.im < p.im ∧ p.im < w.im) :
    rectBI z w (fun s => (s - p)⁻¹) = 2 * ↑Real.pi * I := by
  have him : ∀ (t yc : ℝ), ((↑t + ↑yc * I) - p).im = yc - p.im := fun t yc => by simp
  have hre : ∀ (xc t : ℝ), ((↑xc + ↑t * I) - p).re = xc - p.re := fun xc t => by simp
  have hreL : ∀ (xc t : ℝ), (p - (↑xc + ↑t * I)).re = p.re - xc := fun xc t => by simp
  have hs_bot : ∀ t ∈ Set.uIcc z.re w.re, ((↑t + ↑z.im * I) - p) ∈ slitPlane := fun t _ =>
    mem_slitPlane_iff.mpr (Or.inr (by rw [him]; intro h; linarith [hp_im.1]))
  have hs_top : ∀ t ∈ Set.uIcc z.re w.re, ((↑t + ↑w.im * I) - p) ∈ slitPlane := fun t _ =>
    mem_slitPlane_iff.mpr (Or.inr (by rw [him]; intro h; linarith [hp_im.2]))
  have hs_rgt : ∀ t ∈ Set.uIcc z.im w.im, ((↑w.re + ↑t * I) - p) ∈ slitPlane := fun t _ =>
    mem_slitPlane_iff.mpr (Or.inl (by rw [hre]; linarith [hp_re.2]))
  have hs_lft : ∀ t ∈ Set.uIcc z.im w.im, (p - (↑z.re + ↑t * I)) ∈ slitPlane := fun t _ =>
    mem_slitPlane_iff.mpr (Or.inl (by rw [hreL]; linarith [hp_re.1]))
  have Ebot := winding_horiz z.im p hs_bot
  have Etop := winding_horiz w.im p hs_top
  have Ergt := winding_vert w.re p hs_rgt
  have Elft := winding_vert_left z.re p hs_lft
  have hbTL : Complex.log ((↑z.re + ↑w.im * I) - p) - Complex.log (-((↑z.re + ↑w.im * I) - p))
      = ↑Real.pi * I := log_sub_log_neg_im_pos (by rw [him]; linarith [hp_im.2])
  have hbBL : Complex.log ((↑z.re + ↑z.im * I) - p) - Complex.log (-((↑z.re + ↑z.im * I) - p))
      = -(↑Real.pi * I) := log_sub_log_neg_im_neg (by rw [him]; linarith [hp_im.1])
  rw [show p - (↑z.re + ↑w.im * I) = -(((↑z.re + ↑w.im * I) - p)) by ring,
      show p - (↑z.re + ↑z.im * I) = -(((↑z.re + ↑z.im * I) - p)) by ring] at Elft
  simp only [rectBI]
  rw [Ebot, Etop, mul_comm I _, mul_comm I _, Ergt, Elft]
  linear_combination hbTL - hbBL
theorem rectBI_cif_eq {z w p : ℂ} {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (closedRect z w))
    (hzw_re : z.re < w.re) (hzw_im : z.im < w.im)
    (hp_re : z.re < p.re ∧ p.re < w.re) (hp_im : z.im < p.im ∧ p.im < w.im) :
    rectBI z w (fun s => φ s / (s - p)) = 2 * ↑Real.pi * I * φ p := by
  rw [rectBI_cif hφ hzw_re hzw_im hp_re hp_im, rectBI_inv_eq_two_pi_I hp_re hp_im]
  ring
theorem kernel_residue {z w : ℂ} {x : ℝ} (hx : 0 < x) {β : ℂ}
    (hz0 : 0 < z.re) (hzw_re : z.re < w.re) (hzw_im : z.im < w.im)
    (hβ_re : z.re < β.re ∧ β.re < w.re) (hβ_im : z.im < β.im ∧ β.im < w.im) :
    rectBI z w (fun s => (x : ℂ) ^ (s + 1) / (s * (s + 1)) / (s - β))
      = 2 * ↑Real.pi * I * ((x : ℂ) ^ (β + 1) / (β * (β + 1))) := by
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hφ : DifferentiableOn ℂ (fun s => (x : ℂ) ^ (s + 1) / (s * (s + 1))) (closedRect z w) := by
    intro s hs
    have hsre : 0 < s.re := by
      have hmem : s.re ∈ Set.Icc z.re w.re := by
        rw [← Set.uIcc_of_le hzw_re.le]; exact hs.1
      exact lt_of_lt_of_le hz0 hmem.1
    have hs0 : s ≠ 0 := fun h => by rw [h] at hsre; simp at hsre
    have hs1 : s + 1 ≠ 0 := fun h => by
      have : (s + 1).re = 0 := by rw [h]; simp
      rw [Complex.add_re, Complex.one_re] at this; linarith
    have hd : DifferentiableAt ℂ (fun s => (x : ℂ) ^ (s + 1) / (s * (s + 1))) s := by
      apply DifferentiableAt.div
      · exact (differentiableAt_id.add_const 1).const_cpow (Or.inl hxC)
      · exact differentiableAt_id.mul (differentiableAt_id.add_const 1)
      · exact mul_ne_zero hs0 hs1
    exact hd.differentiableWithinAt
  exact rectBI_cif_eq hφ hzw_re hzw_im hβ_re hβ_im
end Salt.SW
end
end

-- Salt.SW.ShiftAssembly
section
open Complex DirichletCharacter ArithmeticFunction Filter Set Metric MeromorphicOn Function
  MeasureTheory
open scoped Topology
namespace Salt.SW
lemma norm_logDeriv_le_of_re {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (h1 : 1 < s.re) (h2 : s.re ≤ 2) :
    ‖logDeriv (LFunction χ) s‖ ≤ 1 / (s.re - 1) + 1 := by
  set σ : ℝ := s.re with hσ
  have hσC : (1 : ℝ) < ((σ : ℂ)).re := by rw [Complex.ofReal_re]; exact h1
  have hbridge : -logDeriv (LFunction χ) s = LSeries ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) s :=
    (neg_logDeriv_LSeries_eq χ h1).symm.trans (neg_logDeriv_LSeries_eq_LSeries_twist χ h1)
  rw [← norm_neg, hbridge]
  have hSχ : Summable (fun n => ‖LSeries.term ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) s n‖) :=
    summable_norm_iff.mpr (LSeriesSummable_twist_vonMangoldt χ h1)
  have hSΛ : Summable (LSeries.term (fun u : ℕ ↦ (vonMangoldt u : ℂ)) (σ : ℂ)) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hσC
  have hΛre : ∀ n, ‖LSeries.term (fun u : ℕ ↦ (vonMangoldt u : ℂ)) (σ : ℂ) n‖
      = (LSeries.term (fun u : ℕ ↦ (vonMangoldt u : ℂ)) (σ : ℂ) n).re := by
    intro n
    rw [term_vonMangoldt_eq σ n, Complex.norm_real, Complex.ofReal_re, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) σ))]
  have hSΛnorm : Summable (fun n => ‖LSeries.term (fun u : ℕ ↦ (vonMangoldt u : ℂ)) (σ : ℂ) n‖) :=
    summable_norm_iff.mpr hSΛ
  have hterm_le : ∀ n, ‖LSeries.term ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) s n‖
      ≤ ‖LSeries.term (fun u : ℕ ↦ (vonMangoldt u : ℂ)) (σ : ℂ) n‖ := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.norm_term_eq, LSeries.norm_term_eq, if_neg hn, if_neg hn, Complex.ofReal_re, ← hσ]
      have hχn : ‖((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) n‖ ≤ ‖((fun u : ℕ ↦ (vonMangoldt u : ℂ))) n‖ := by
        rw [Pi.mul_apply, norm_mul]
        have h := DirichletCharacter.norm_le_one χ (n : ZMod q)
        have hΛnn : (0 : ℝ) ≤ ‖((fun u : ℕ ↦ (vonMangoldt u : ℂ))) n‖ := norm_nonneg _
        nlinarith only [h, hΛnn]
      gcongr
  calc ‖LSeries ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) s‖
      ≤ ∑' n, ‖LSeries.term ((fun u : ℕ ↦ (χ u : ℂ)) * (fun u : ℕ ↦ (vonMangoldt u : ℂ))) s n‖ := norm_tsum_le_tsum_norm hSχ
    _ ≤ ∑' n, ‖LSeries.term (fun u : ℕ ↦ (vonMangoldt u : ℂ)) (σ : ℂ) n‖ := hSχ.tsum_le_tsum hterm_le hSΛnorm
    _ = (LSeries (fun u : ℕ ↦ (vonMangoldt u : ℂ)) (σ : ℂ)).re := by
        rw [show LSeries (fun u : ℕ ↦ (vonMangoldt u : ℂ)) (σ : ℂ) = ∑' n, LSeries.term (fun u : ℕ ↦ (vonMangoldt u : ℂ)) (σ : ℂ) n from rfl,
          Complex.re_tsum hSΛ]
        exact tsum_congr hΛre
    _ ≤ 1 / (σ - 1) + 1 := by
        rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hσC]
        exact neg_logDeriv_zeta_le h1 h2
lemma norm_neg_logDeriv_le_shifted {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)
    (hχ : χ.IsPrimitive) (hf : 2 ≤ f) {T σ₀ w : ℝ}
    (hw : 0 < w) (hσ₀w : 9 / 10 ≤ σ₀ - w)
    (hzf : ∀ ρ : ℂ, LFunction χ ρ = 0 → σ₀ - w ≤ ρ.re → ρ.re ≤ 1 → |ρ.im| ≤ T + 2 → False)
    {s : ℂ} (hslb : σ₀ ≤ s.re) (hsub : s.re ≤ 2) (hsim : |s.im| ≤ T)
    (hLs : LFunction χ s ≠ 0) :
    ‖logDeriv (LFunction χ) s‖
      ≤ 120 * Real.log (4 * (5 * (4 + T) * Real.sqrt f * (1 + Real.log f)))
        + (Real.log (4 * (5 * (4 + T) * Real.sqrt f * (1 + Real.log f))) / Real.log (7 / 6))
          / w := by
  classical
  have hχ1 : χ ≠ 1 := ne_one_of_isPrimitive χ hχ hf
  set c₀ : ℂ := 2 + (s.im : ℂ) * I with hc₀
  set M₀ : ℝ := 5 * (4 + |s.im|) * Real.sqrt f * (1 + Real.log f) with hM₀
  set M₀T : ℝ := 5 * (4 + T) * Real.sqrt f * (1 + Real.log f) with hM₀T
  have hlogf : (0 : ℝ) ≤ Real.log f := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ f))
  have hsqrtf : (1 : ℝ) ≤ Real.sqrt f := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ f))
  have hsqrtfnn : (0 : ℝ) ≤ Real.sqrt f := by linarith
  have hM₀1 : 1 ≤ M₀ := by
    have ha : (4 : ℝ) ≤ 4 + |s.im| := by linarith [abs_nonneg s.im]
    have hp1nn : (0 : ℝ) ≤ 5 * (4 + |s.im|) := by linarith
    have p2 : (20 : ℝ) ≤ 5 * (4 + |s.im|) * Real.sqrt f := by
      linarith only [ha, mul_nonneg hp1nn (by linarith [hsqrtf] : (0 : ℝ) ≤ Real.sqrt f - 1)]
    have hp2nn : (0 : ℝ) ≤ 5 * (4 + |s.im|) * Real.sqrt f := by linarith
    have p3 : (20 : ℝ) ≤ 5 * (4 + |s.im|) * Real.sqrt f * (1 + Real.log f) := by
      linarith only [p2, mul_nonneg hp2nn (by linarith [hlogf] : (0 : ℝ) ≤ (1 + Real.log f) - 1)]
    rw [hM₀]; linarith [p3]
  have hM₀TgeM₀ : M₀ ≤ M₀T := by
    rw [hM₀, hM₀T]
    have : |s.im| ≤ T := hsim
    gcongr
  have hM₀T1 : 1 ≤ M₀T := le_trans hM₀1 hM₀TgeM₀
  have hlog4M₀pos : 0 < Real.log (4 * M₀) := Real.log_pos (by linarith)
  have hlog4M₀Tpos : 0 < Real.log (4 * M₀T) := Real.log_pos (by linarith)
  have hlog4mono : Real.log (4 * M₀) ≤ Real.log (4 * M₀T) :=
    Real.log_le_log (by linarith) (by linarith)
  obtain ⟨Z, m, h, hZmem, hana_h, hne_h, hEqOn, hident, hnum⟩ :=
    LFunction_norm_logDeriv_sub_sum' χ hχ hf s.im
  have hsc : ‖s - c₀‖ ≤ 23 / 20 := by
    have hre : (s - c₀).re = s.re - 2 := by rw [hc₀]; simp
    have him : (s - c₀).im = 0 := by rw [hc₀]; simp
    have hnorm : ‖s - c₀‖ = |s.re - 2| := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, hre, him, show (0 : ℝ) ^ 2 = 0 by ring, add_zero,
        Real.sqrt_sq_eq_abs]
    rw [hnorm, abs_of_nonpos (by linarith : s.re - 2 ≤ 0)]
    have : (9 : ℝ) / 10 ≤ σ₀ := by linarith [hw]
    linarith
  have hana_univ : AnalyticOnNhd ℂ (LFunction χ) univ :=
    (differentiable_LFunction hχ1).differentiableOn.analyticOnNhd isOpen_univ
  have hana32 : AnalyticOnNhd ℂ (LFunction χ) (ball c₀ (3 / 2)) := hana_univ.mono (subset_univ _)
  have hana_cb : AnalyticOnNhd ℂ (LFunction χ) (closedBall c₀ (3 / 2)) :=
    hana_univ.mono (subset_univ _)
  have hloc : ∀ ρ ∈ Z, (divisor (LFunction χ) (ball c₀ (3 / 2))) ρ = (m ρ : ℤ) := by
    intro ρ hρ
    have hρball := (hZmem ρ hρ).1
    have horder : analyticOrderAt (LFunction χ) ρ = (m ρ : ℕ∞) :=
      analyticOrderAt_eq_of_factorization hana_h hne_h hEqOn hρ hρball
    rw [hana32.divisor_apply hρball, horder]; simp
  have hsupp : (Function.support (fun u => divisor (LFunction χ) (ball c₀ (3 / 2)) u)) ⊆ ↑Z := by
    intro ρ hρ
    rw [Function.mem_support] at hρ
    have hρball : ρ ∈ ball c₀ (3 / 2) := by
      by_contra hn
      exact hρ (Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hn)
    have hρ0 : LFunction χ ρ = 0 := by
      by_contra hne0
      apply hρ
      rw [hana32.divisor_apply hρball, (hana32 ρ hρball).analyticOrderAt_eq_zero.mpr hne0]; simp
    exact (mem_zeros_of_factorization hne_h hEqOn hρball hρ0).1
  have hcount : (∑ ρ ∈ Z, (m ρ : ℝ)) ≤ Real.log (4 * M₀) / Real.log (7 / 6) := by
    have e1 : (∑ ρ ∈ Z, (m ρ : ℤ)) = ∑ ρ ∈ Z, divisor (LFunction χ) (ball c₀ (3 / 2)) ρ := by
      apply Finset.sum_congr rfl; intro ρ hρ; rw [hloc ρ hρ]
    have e2 : (∑ ρ ∈ Z, divisor (LFunction χ) (ball c₀ (3 / 2)) ρ)
        = ∑ᶠ u, divisor (LFunction χ) (ball c₀ (3 / 2)) u :=
      (finsum_eq_finsetSum_of_support_subset _ hsupp).symm
    have hdle : ∀ u : ℂ, divisor (LFunction χ) (ball c₀ (3 / 2)) u
        ≤ divisor (LFunction χ) (closedBall c₀ (3 / 2)) u := by
      intro u
      by_cases hu : u ∈ ball c₀ (3 / 2)
      · exact le_of_eq
          (by rw [hana32.divisor_apply hu, hana_cb.divisor_apply (ball_subset_closedBall hu)])
      · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
        exact hana_cb.divisor_nonneg u
    have hfin_ball :
        (Function.support (fun u => divisor (LFunction χ) (ball c₀ (3 / 2)) u)).Finite :=
      divisor_ball_support_finite hana_cb.meromorphicOn
    have hfin_cb :
        (Function.support (fun u => divisor (LFunction χ) (closedBall c₀ (3 / 2)) u)).Finite :=
      (divisor (LFunction χ) (closedBall c₀ (3 / 2))).finiteSupport (isCompact_closedBall _ _)
    have hmono : ∑ᶠ u, divisor (LFunction χ) (ball c₀ (3 / 2)) u
        ≤ ∑ᶠ u, divisor (LFunction χ) (closedBall c₀ (3 / 2)) u :=
      finsum_le_finsum' hfin_ball hfin_cb hdle
    have hsphere := LFunction_growth_sphere χ hχ hf s.im
    have hcountJ := LFunction_zero_count_le χ hχ1 s.im (r := 3 / 2) (R := 7 / 4) (M := M₀)
      (by norm_num) (by norm_num) hM₀1 hsphere
    calc (∑ ρ ∈ Z, (m ρ : ℝ))
        = ((∑ ρ ∈ Z, (m ρ : ℤ) : ℤ) : ℝ) := by push_cast; ring
      _ = ((∑ᶠ u, divisor (LFunction χ) (ball c₀ (3 / 2)) u : ℤ) : ℝ) := by rw [e1, e2]
      _ ≤ ((∑ᶠ u, divisor (LFunction χ) (closedBall c₀ (3 / 2)) u : ℤ) : ℝ) := by
          exact_mod_cast hmono
      _ ≤ Real.log (4 * M₀) / Real.log (7 / 4 / (3 / 2)) := hcountJ
      _ = Real.log (4 * M₀) / Real.log (7 / 6) := by
          rw [show (7 : ℝ) / 4 / (3 / 2) = 7 / 6 by norm_num]
  have hdist : ∀ ρ ∈ Z, w ≤ ‖s - ρ‖ := by
    intro ρ hρ
    have hρball := (hZmem ρ hρ).1
    have hρ0 := (hZmem ρ hρ).2
    have hρre1 : ρ.re < 1 := by
      by_contra hc; exact LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) (not_lt.mp hc) hρ0
    have hρim : |ρ.im| ≤ T + 2 := by
      have himdist : |ρ.im - s.im| ≤ 3 / 2 := by
        have h := Complex.abs_im_le_norm (ρ - c₀)
        have hival : (ρ - c₀).im = ρ.im - s.im := by
          rw [hc₀]; simp [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.I_re,
            Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
        rw [hival] at h
        have hb : ‖ρ - c₀‖ < 3 / 2 := by rw [← dist_eq_norm]; exact hρball
        linarith
      have hh1 := abs_le.mp himdist
      have hh2 := abs_le.mp hsim
      rw [abs_le]; constructor <;> linarith
    have hρre2 : ρ.re ≤ σ₀ - w := by
      by_contra hc
      exact hzf ρ hρ0 (le_of_lt (not_le.mp hc)) hρre1.le hρim
    have hre := Complex.abs_re_le_norm (s - ρ)
    rw [Complex.sub_re] at hre
    have hgap : w ≤ s.re - ρ.re := by linarith
    calc w ≤ s.re - ρ.re := hgap
      _ = |s.re - ρ.re| := (abs_of_nonneg (by linarith)).symm
      _ ≤ ‖s - ρ‖ := hre
  have hnumbound := hnum s hsc hLs
  have hSumNorm : ‖∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖ ≤ (∑ ρ ∈ Z, (m ρ : ℝ)) / w := by
    calc ‖∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖
        ≤ ∑ ρ ∈ Z, ‖(m ρ : ℂ) / (s - ρ)‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ Z, (m ρ : ℝ) / w := by
          apply Finset.sum_le_sum; intro ρ hρ
          rw [norm_div, Complex.norm_natCast]
          have hd := hdist ρ hρ
          have hdpos : 0 < ‖s - ρ‖ := lt_of_lt_of_le hw hd
          rw [div_le_div_iff₀ hdpos hw]
          nlinarith only [hd, (Nat.cast_nonneg _ : 0 ≤ ↑(m ρ))]
      _ = (∑ ρ ∈ Z, (m ρ : ℝ)) / w := by rw [Finset.sum_div]
  have hsplit : ‖logDeriv (LFunction χ) s‖
      ≤ ‖logDeriv (LFunction χ) s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖
        + ‖∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖ := by
    calc ‖logDeriv (LFunction χ) s‖
        = ‖(logDeriv (LFunction χ) s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ))
            + ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  have h76 : 0 < Real.log (7 / 6) := Real.log_pos (by norm_num)
  have hcount' : (∑ ρ ∈ Z, (m ρ : ℝ)) / w ≤ (Real.log (4 * M₀T) / Real.log (7 / 6)) / w := by
    rw [div_le_div_iff_of_pos_right hw]
    apply le_trans hcount
    rw [div_le_div_iff_of_pos_right h76]
    exact hlog4mono
  have hnum' : ‖logDeriv (LFunction χ) s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖
      ≤ 120 * Real.log (4 * M₀T) := by
    calc ‖logDeriv (LFunction χ) s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖
        ≤ 120 * Real.log (4 * M₀) := hnumbound
      _ ≤ 120 * Real.log (4 * M₀T) := by linarith [hlog4mono]
  calc ‖logDeriv (LFunction χ) s‖
      ≤ 120 * Real.log (4 * M₀T) + (∑ ρ ∈ Z, (m ρ : ℝ)) / w := by
        linarith [hsplit, hnum', hSumNorm]
    _ ≤ 120 * Real.log (4 * M₀T) + (Real.log (4 * M₀T) / Real.log (7 / 6)) / w := by
        linarith [hcount']
lemma rectBI_right_split {z w : ℂ} {F : ℂ → ℂ}
    (H : DifferentiableOn ℂ F (closedRect z w)) :
    I * (∫ v in z.im..w.im, F (w.re + v * I))
      = (∫ u in z.re..w.re, F (u + w.im * I)) - (∫ u in z.re..w.re, F (u + z.im * I))
        + I * (∫ v in z.im..w.im, F (z.re + v * I)) := by
  have h0 := rectBI_eq_zero_of_differentiableOn H
  rw [rectBI] at h0
  linear_combination h0
lemma integral_inv_sq_add {c : ℝ} (hc : 0 < c) :
    ∫ v : ℝ, (c ^ 2 + v ^ 2)⁻¹ = Real.pi / c := by
  have hcne : c ≠ 0 := hc.ne'
  have hpt : (fun v : ℝ => (c ^ 2 + v ^ 2)⁻¹) = fun v : ℝ => (c ^ 2)⁻¹ * (1 + (v / c) ^ 2)⁻¹ := by
    funext v
    rw [div_pow, ← mul_inv]
    congr 1
    field_simp
  have hcomp : (∫ v : ℝ, (1 + (v / c) ^ 2)⁻¹) = |c| • ∫ u : ℝ, (1 + u ^ 2)⁻¹ :=
    MeasureTheory.Measure.integral_comp_div (fun u : ℝ => (1 + u ^ 2)⁻¹) c
  rw [hpt, MeasureTheory.integral_const_mul, hcomp, integral_univ_inv_one_add_sq,
    smul_eq_mul, abs_of_pos hc]
  field_simp
lemma psi1_eq_contour_integral {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {x : ℝ}
    (hx : 1 ≤ x) {c : ℝ} (hc : 1 < c) :
    psi1Chi x χ = (1 / (2 * Real.pi)) • ∫ v : ℝ,
      (x : ℂ) ^ (((c : ℂ) + v * I) + 1) / (((c : ℂ) + v * I) * (((c : ℂ) + v * I) + 1))
        * (-logDeriv (LFunction χ) ((c : ℂ) + v * I)) := by
  have hxC : (x : ℂ) ≠ 0 := by
    exact_mod_cast (by linarith : (0 : ℝ) < x).ne'
  rw [psi1_eq_integral_logDeriv χ hx hc]
  simp only [Complex.real_smul]
  rw [show (x : ℂ) * (↑(1 / (2 * Real.pi)) * ∫ t : ℝ,
        (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1))
          * (-deriv (LSeries (fun u : ℕ ↦ (χ u : ℂ))) ((c : ℂ) + (t : ℂ) * I) / LSeries (fun u : ℕ ↦ (χ u : ℂ)) ((c : ℂ) + (t : ℂ) * I)))
      = ↑(1 / (2 * Real.pi)) * ((x : ℂ) * ∫ t : ℝ,
        (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1))
          * (-deriv (LSeries (fun u : ℕ ↦ (χ u : ℂ))) ((c : ℂ) + (t : ℂ) * I) / LSeries (fun u : ℕ ↦ (χ u : ℂ)) ((c : ℂ) + (t : ℂ) * I))) by
      ring]
  congr 1
  rw [← MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with v
  have hre : (1 : ℝ) < ((c : ℂ) + (v : ℂ) * I).re := by simp; linarith
  rw [neg_logDeriv_LSeries_eq χ hre]
  rw [Complex.cpow_add ((c : ℂ) + (v : ℂ) * I) 1 hxC, Complex.cpow_one]
  ring
lemma tail_lorentzian_le {c T : ℝ} (hc : 0 < c) (hT : 0 < T) :
    ∫ v in (Set.Ioc (-T) T)ᶜ, (c ^ 2 + v ^ 2)⁻¹ ≤ 2 / T := by
  have hcompl : (Set.Ioc (-T) T)ᶜ = Set.Iic (-T) ∪ Set.Ioi T := by
    ext v; simp only [Set.mem_compl_iff, Set.mem_Ioc, Set.mem_union, Set.mem_Iic, Set.mem_Ioi]
    constructor
    · intro h; rw [not_and_or, not_lt, not_le] at h; exact h
    · rintro (h | h) ⟨h1, h2⟩ <;> linarith
  have hdisj : Disjoint (Set.Iic (-T)) (Set.Ioi T) := by
    rw [Set.disjoint_left]; intro v hv hv'; simp only [Set.mem_Iic] at hv
    simp only [Set.mem_Ioi] at hv'; linarith
  have hInt : IntegrableOn (fun v : ℝ => (c ^ 2 + v ^ 2)⁻¹) (Set.Ioc (-T) T)ᶜ :=
    (integrable_inv_c_sq_add_sq hc).integrableOn
  have hInt_Ioi : IntegrableOn (fun v : ℝ => v ^ (-2 : ℝ)) (Set.Ioi T) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hT
  have hsubR : Set.Ioi T ⊆ (Set.Ioc (-T) T)ᶜ := by rw [hcompl]; exact Set.subset_union_right
  have hsubL : Set.Iic (-T) ⊆ (Set.Ioc (-T) T)ᶜ := by rw [hcompl]; exact Set.subset_union_left
  have hle_Ioi : ∫ v in Set.Ioi T, (c ^ 2 + v ^ 2)⁻¹ ≤ 1 / T := by
    calc ∫ v in Set.Ioi T, (c ^ 2 + v ^ 2)⁻¹
        ≤ ∫ v in Set.Ioi T, v ^ (-2 : ℝ) := by
          refine setIntegral_mono_on (hInt.mono_set hsubR) hInt_Ioi measurableSet_Ioi ?_
          intro v hv
          simp only [Set.mem_Ioi] at hv
          have hvpos : 0 < v := by linarith
          rw [Real.rpow_neg hvpos.le, Real.rpow_two, inv_le_inv₀ (by positivity) (by positivity)]
          linarith only [sq_nonneg c]
      _ = 1 / T := by
          rw [integral_Ioi_rpow_of_lt (by norm_num) hT, show (-2 : ℝ) + 1 = -1 by norm_num,
            Real.rpow_neg_one]
          field_simp
  have hle_Iic : ∫ v in Set.Iic (-T), (c ^ 2 + v ^ 2)⁻¹ ≤ 1 / T := by
    have href : ∫ v in Set.Iic (-T), (c ^ 2 + v ^ 2)⁻¹
        = ∫ v in Set.Ioi T, (c ^ 2 + v ^ 2)⁻¹ := by
      have h1 : ∫ v in Set.Iic (-T), (c ^ 2 + v ^ 2)⁻¹
          = ∫ v in Set.Iic (-T), (fun u => (c ^ 2 + u ^ 2)⁻¹) (-v) := by
        refine setIntegral_congr_fun measurableSet_Iic (fun v _ => ?_)
        change (c ^ 2 + v ^ 2)⁻¹ = (c ^ 2 + (-v) ^ 2)⁻¹; rw [neg_sq]
      rw [h1, integral_comp_neg_Iic (-T) (fun u => (c ^ 2 + u ^ 2)⁻¹)]
      simp only [neg_neg]
    rw [href]; exact hle_Ioi
  calc ∫ v in (Set.Ioc (-T) T)ᶜ, (c ^ 2 + v ^ 2)⁻¹
      = ∫ v in Set.Iic (-T) ∪ Set.Ioi T, (c ^ 2 + v ^ 2)⁻¹ := by rw [hcompl]
    _ = (∫ v in Set.Iic (-T), (c ^ 2 + v ^ 2)⁻¹) + ∫ v in Set.Ioi T, (c ^ 2 + v ^ 2)⁻¹ := by
        rw [setIntegral_union hdisj measurableSet_Ioi (hInt.mono_set hsubL) (hInt.mono_set hsubR)]
    _ ≤ 1 / T + 1 / T := add_le_add hle_Iic hle_Ioi
    _ = 2 / T := by ring
lemma contour_integrand_integrable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ1 : χ ≠ 1)
    {x : ℝ} (hx : 1 ≤ x) {c : ℝ} (hc1 : 1 < c) (hc2 : c ≤ 2) :
    Integrable (fun v : ℝ =>
      (x : ℂ) ^ (((c : ℂ) + v * I) + 1) / (((c : ℂ) + v * I) * (((c : ℂ) + v * I) + 1))
        * (-logDeriv (LFunction χ) ((c : ℂ) + v * I))) := by
  have hxpos : (0 : ℝ) < x := by linarith
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hxpos.ne'
  have hcpos : (0 : ℝ) < c := by linarith
  have hLcont : Continuous (LFunction χ) := (differentiable_LFunction hχ1).continuous
  have hdL_ana : AnalyticOnNhd ℂ (deriv (LFunction χ)) univ :=
    ((differentiable_LFunction hχ1).differentiableOn.analyticOnNhd isOpen_univ).deriv
  have hdLcont : Continuous (deriv (LFunction χ)) := continuousOn_univ.mp hdL_ana.continuousOn
  have hline : Continuous (fun v : ℝ => (c : ℂ) + v * I) := by fun_prop
  have hLne : ∀ v : ℝ, LFunction χ ((c : ℂ) + v * I) ≠ 0 := fun v =>
    LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) (by simp; linarith)
  have hdenne : ∀ v : ℝ, ((c : ℂ) + v * I) * (((c : ℂ) + v * I) + 1) ≠ 0 := fun v =>
    mul_ne_zero (s_ne_zero hcpos v) (s1_ne_zero hcpos v)
  have hFcont : Continuous (fun v : ℝ =>
      (x : ℂ) ^ (((c : ℂ) + v * I) + 1) / (((c : ℂ) + v * I) * (((c : ℂ) + v * I) + 1))
        * (-logDeriv (LFunction χ) ((c : ℂ) + v * I))) := by
    apply Continuous.mul
    · apply Continuous.div
      · exact (by fun_prop : Continuous fun v : ℝ => ((c : ℂ) + v * I) + 1).const_cpow (Or.inl hxC)
      · fun_prop
      · exact hdenne
    · have hrw : (fun v : ℝ => -logDeriv (LFunction χ) ((c : ℂ) + v * I))
          = fun v : ℝ =>
            -(deriv (LFunction χ) ((c : ℂ) + v * I) / LFunction χ ((c : ℂ) + v * I)) := by
        funext v; rw [logDeriv_apply]
      rw [hrw]
      exact ((hdLcont.comp hline).div (hLcont.comp hline) hLne).neg
  refine (Integrable.mono'
    ((integrable_inv_c_sq_add_sq hcpos).const_mul (x ^ (c + 1) * (1 / (c - 1) + 1)))
    hFcont.aestronglyMeasurable ?_)
  filter_upwards with v
  have h1 : ‖(x : ℂ) ^ (((c : ℂ) + v * I) + 1)‖ = x ^ (c + 1) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos]; congr 1; simp
  have h2 : ‖(((c : ℂ) + v * I) * (((c : ℂ) + v * I) + 1))⁻¹‖ ≤ (c ^ 2 + v ^ 2)⁻¹ :=
    norm_inv_denom_le hcpos v
  have hre_v : ((c : ℂ) + (v : ℂ) * I).re = c := by simp
  have h3 : ‖logDeriv (LFunction χ) ((c : ℂ) + v * I)‖ ≤ 1 / (c - 1) + 1 := by
    have hh := norm_logDeriv_le_of_re χ (s := (c : ℂ) + v * I)
      (by rw [hre_v]; linarith) (by rw [hre_v]; linarith)
    rwa [hre_v] at hh
  have h3nn : (0 : ℝ) ≤ 1 / (c - 1) + 1 := by positivity
  have hxc1nn : (0 : ℝ) ≤ x ^ (c + 1) := by positivity
  calc ‖(x : ℂ) ^ (((c : ℂ) + v * I) + 1) / (((c : ℂ) + v * I) * (((c : ℂ) + v * I) + 1))
          * (-logDeriv (LFunction χ) ((c : ℂ) + v * I))‖
      = ‖(x : ℂ) ^ (((c : ℂ) + v * I) + 1)‖ * ‖(((c : ℂ) + v * I) * (((c : ℂ) + v * I) + 1))⁻¹‖
          * ‖logDeriv (LFunction χ) ((c : ℂ) + v * I)‖ := by
        rw [norm_mul, norm_neg, norm_div, norm_inv, div_eq_mul_inv]
    _ ≤ x ^ (c + 1) * (c ^ 2 + v ^ 2)⁻¹ * (1 / (c - 1) + 1) := by rw [h1]; gcongr
    _ = x ^ (c + 1) * (1 / (c - 1) + 1) * (c ^ 2 + v ^ 2)⁻¹ := by ring
set_option maxHeartbeats 1600000 in
theorem psi1_contour_shift {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)
    (hχ : χ.IsPrimitive) (hf : 2 ≤ f) {x : ℝ} (hx : 3 ≤ x) {T σ₀ w : ℝ}
    (hT : 2 ≤ T) (hw : 0 < w) (hσ₀w : 9 / 10 ≤ σ₀ - w) (hσ₀1 : σ₀ < 1)
    (hzf : ∀ ρ : ℂ, LFunction χ ρ = 0 → σ₀ - w ≤ ρ.re → ρ.re ≤ 1 → |ρ.im| ≤ T + 2 → False) :
    ‖psi1Chi x χ‖ ≤ (1 / (2 * Real.pi)) *
      (2 * ((1 + 1 / Real.log x) - σ₀)
          * (120 * Real.log (4 * (5 * (4 + T) * Real.sqrt f * (1 + Real.log f)))
             + Real.log (4 * (5 * (4 + T) * Real.sqrt f * (1 + Real.log f))) / Real.log (7 / 6) / w)
          * x ^ ((1 + 1 / Real.log x) + 1) / T ^ 2
        + (120 * Real.log (4 * (5 * (4 + T) * Real.sqrt f * (1 + Real.log f)))
             + Real.log (4 * (5 * (4 + T) * Real.sqrt f * (1 + Real.log f))) / Real.log (7 / 6) / w)
          * x ^ (σ₀ + 1) * (Real.pi / σ₀)
        + (Real.log x + 1) * x ^ ((1 + 1 / Real.log x) + 1) * (2 / T)) := by
  classical
  have hχ1 : χ ≠ 1 := ne_one_of_isPrimitive χ hχ hf
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hxpos : (0 : ℝ) < x := by linarith
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hxpos.ne'
  have hlogx1 : (1 : ℝ) < Real.log x := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log x := Real.log_lt_log (Real.exp_pos 1)
          (lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) hx)
  have hlogxpos : (0 : ℝ) < Real.log x := by linarith
  set c : ℝ := 1 + 1 / Real.log x with hcdef
  have hc1 : 1 < c := by
    have h : (0 : ℝ) < 1 / Real.log x := by positivity
    rw [hcdef]; linarith
  have hc2 : c < 2 := by
    have h : 1 / Real.log x < 1 := by rw [div_lt_one hlogxpos]; linarith
    rw [hcdef]; linarith
  have hcpos : (0 : ℝ) < c := by linarith
  have hc_sub : c - 1 = 1 / Real.log x := by rw [hcdef]; ring
  have hσ₀gt : (9 : ℝ) / 10 < σ₀ := by linarith
  have hσ₀pos : (0 : ℝ) < σ₀ := by linarith
  have hσ₀c : σ₀ < c := by linarith
  set L4 : ℝ := Real.log (4 * (5 * (4 + T) * Real.sqrt f * (1 + Real.log f))) with hL4
  set B : ℝ := 120 * L4 + L4 / Real.log (7 / 6) / w with hBdef
  have hlogf : (0 : ℝ) ≤ Real.log f := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ f))
  have hsqrtf1 : (1 : ℝ) ≤ Real.sqrt f := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ f))
  have hM₀T1 : (1 : ℝ) ≤ 5 * (4 + T) * Real.sqrt f * (1 + Real.log f) := by
    have hp1 : (30 : ℝ) ≤ 5 * (4 + T) := by linarith
    have hp2 : (30 : ℝ) ≤ 5 * (4 + T) * Real.sqrt f := by
      calc (30 : ℝ) = 30 * 1 := by ring
        _ ≤ 5 * (4 + T) * Real.sqrt f := mul_le_mul hp1 hsqrtf1 (by norm_num) (by linarith)
    calc (1 : ℝ) ≤ 30 * 1 := by norm_num
      _ ≤ 5 * (4 + T) * Real.sqrt f * (1 + Real.log f) :=
          mul_le_mul hp2 (by linarith) (by norm_num) (by linarith)
  have hL4nn : (0 : ℝ) ≤ L4 := by rw [hL4]; exact Real.log_nonneg (by nlinarith [hM₀T1])
  have h76 : (0 : ℝ) < Real.log (7 / 6) := Real.log_pos (by norm_num)
  have hBnn : (0 : ℝ) ≤ B := by rw [hBdef]; positivity
  have hLne_box : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ c → |s.im| ≤ T → LFunction χ s ≠ 0 := by
    intro s hsl hsu hsi
    by_cases h1 : 1 ≤ s.re
    · exact LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) h1
    · intro hs0; exact hzf s hs0 (by linarith) (not_le.mp h1).le (by linarith)
  set F : ℂ → ℂ := fun s => (x : ℂ) ^ (s + 1) / (s * (s + 1)) * (-logDeriv (LFunction χ) s) with hF
  have hFnorm : ∀ s : ℂ, ‖F s‖
      = x ^ (s.re + 1) * ‖(s * (s + 1))⁻¹‖ * ‖logDeriv (LFunction χ) s‖ := by
    intro s
    simp only [hF]
    rw [norm_mul, norm_neg, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hxpos, Complex.add_re,
      Complex.one_re, div_eq_mul_inv, ← norm_inv]
  have hana_univ : AnalyticOnNhd ℂ (LFunction χ) univ :=
    (differentiable_LFunction hχ1).differentiableOn.analyticOnNhd isOpen_univ
  have hdL_diff : Differentiable ℂ (deriv (LFunction χ)) :=
    differentiableOn_univ.mp hana_univ.deriv.differentiableOn
  have hlogD_diff : ∀ s : ℂ, LFunction χ s ≠ 0 →
      DifferentiableAt ℂ (fun z => -logDeriv (LFunction χ) z) s := by
    intro s hs
    have hrw : (fun z => -logDeriv (LFunction χ) z)
        = fun z => -(deriv (LFunction χ) z / LFunction χ z) := by
      funext z; rw [logDeriv_apply]
    rw [hrw]
    exact (((hdL_diff s).div ((differentiable_LFunction hχ1) s) hs)).neg
  set zc : ℂ := (σ₀ : ℂ) - (T : ℂ) * I with hzc
  set wc : ℂ := (c : ℂ) + (T : ℂ) * I with hwc
  have hzc_re : zc.re = σ₀ := by rw [hzc]; simp
  have hzc_im : zc.im = -T := by rw [hzc]; simp
  have hwc_re : wc.re = c := by rw [hwc]; simp
  have hwc_im : wc.im = T := by rw [hwc]; simp
  have hFana : DifferentiableOn ℂ F (closedRect zc wc) := by
    intro s hs
    rw [closedRect, hzc_re, hzc_im, hwc_re, hwc_im, mem_reProdIm] at hs
    rw [Set.uIcc_of_le hσ₀c.le] at hs
    rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at hs
    obtain ⟨hsre, hsim⟩ := hs
    simp only [Set.mem_Icc] at hsre hsim
    have hsim' : |s.im| ≤ T := by rw [abs_le]; exact ⟨hsim.1, hsim.2⟩
    have hs0 : s ≠ 0 := fun h => by rw [h] at hsre; simp at hsre; linarith [hsre.1]
    have hs1 : s + 1 ≠ 0 := fun h => by
      have : (s + 1).re = 0 := by rw [h]; simp
      rw [Complex.add_re, Complex.one_re] at this; linarith [hsre.1]
    have hLs : LFunction χ s ≠ 0 := hLne_box s hsre.1 hsre.2 hsim'
    have hker : DifferentiableAt ℂ (fun z => (x : ℂ) ^ (z + 1) / (z * (z + 1))) s := by
      apply DifferentiableAt.div
      · exact (differentiableAt_id.add_const 1).const_cpow (Or.inl hxC)
      · exact differentiableAt_id.mul (differentiableAt_id.add_const 1)
      · exact mul_ne_zero hs0 hs1
    have hFs : DifferentiableAt ℂ F s := by
      rw [hF]; exact hker.mul (hlogD_diff s hLs)
    exact hFs.differentiableWithinAt
  have hgour := rectBI_right_split hFana
  rw [hzc_re, hzc_im, hwc_re, hwc_im] at hgour
  set RIGHT : ℂ := ∫ v in (-T)..T, F ((c : ℂ) + v * I) with hRIGHT
  set TOPI : ℂ := ∫ u in σ₀..c, F ((u : ℂ) + (T : ℂ) * I) with hTOPI
  set BOTI : ℂ := ∫ u in σ₀..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I) with hBOTI
  set LEFT : ℂ := ∫ v in (-T)..T, F ((σ₀ : ℂ) + v * I) with hLEFT
  have hRnorm : ‖RIGHT‖ ≤ ‖TOPI‖ + ‖BOTI‖ + ‖LEFT‖ := by
    have heq : ‖RIGHT‖ = ‖TOPI - BOTI + I * LEFT‖ := by
      rw [← hgour, norm_mul, Complex.norm_I, one_mul]
    rw [heq]
    calc ‖TOPI - BOTI + I * LEFT‖
        ≤ ‖TOPI - BOTI‖ + ‖I * LEFT‖ := norm_add_le _ _
      _ ≤ ‖TOPI‖ + ‖BOTI‖ + ‖LEFT‖ := by
          rw [norm_mul, Complex.norm_I, one_mul]; linarith [norm_sub_le TOPI BOTI]
  have hFint : Integrable (fun v : ℝ => F ((c : ℂ) + v * I)) := by
    simp only [hF]; exact contour_integrand_integrable χ hχ1 hx1 hc1 hc2.le
  have hbridge : psi1Chi x χ = (1 / (2 * Real.pi)) • ∫ v : ℝ, F ((c : ℂ) + v * I) := by
    rw [psi1_eq_contour_integral χ hx1 hc1]
  have htrunc : (∫ v : ℝ, F ((c : ℂ) + v * I))
      = RIGHT + ∫ v in (Set.Ioc (-T) T)ᶜ, F ((c : ℂ) + v * I) := by
    rw [hRIGHT, intervalIntegral.integral_of_le (by linarith : (-T : ℝ) ≤ T),
      integral_add_compl measurableSet_Ioc hFint]
  set Cbnd : ℝ := x ^ (c + 1) * B / T ^ 2 with hCbnd
  have hTpos : (0 : ℝ) < T := by linarith
  have hxc1pos : (0 : ℝ) < x ^ (c + 1) := by positivity
  have hCbnd_nn : (0 : ℝ) ≤ Cbnd := by rw [hCbnd]; positivity
  have hhoriz : ∀ (τ : ℝ), |τ| = T → ∀ u ∈ Set.uIoc σ₀ c, ‖F ((u : ℂ) + (τ : ℂ) * I)‖ ≤ Cbnd := by
    intro τ hτ u hu
    rw [Set.uIoc_of_le hσ₀c.le, Set.mem_Ioc] at hu
    have hsre : ((u : ℂ) + (τ : ℂ) * I).re = u := by simp
    have hsim : ((u : ℂ) + (τ : ℂ) * I).im = τ := by simp
    have hupos : (0 : ℝ) < u := by linarith [hu.1, hσ₀gt]
    have hLs : LFunction χ ((u : ℂ) + (τ : ℂ) * I) ≠ 0 :=
      hLne_box _ (by rw [hsre]; linarith [hu.1]) (by rw [hsre]; linarith [hu.2]) (by rw [hsim, hτ])
    have hlogb : ‖logDeriv (LFunction χ) ((u : ℂ) + (τ : ℂ) * I)‖ ≤ B := by
      rw [hBdef, hL4]
      exact norm_neg_logDeriv_le_shifted χ hχ hf hw hσ₀w hzf (s := (u : ℂ) + (τ : ℂ) * I)
        (by rw [hsre]; linarith [hu.1]) (by rw [hsre]; linarith [hu.2]) (by rw [hsim, hτ]) hLs
    have hden : ‖(((u : ℂ) + (τ : ℂ) * I) * (((u : ℂ) + (τ : ℂ) * I) + 1))⁻¹‖ ≤ (u ^ 2 + τ ^ 2)⁻¹ :=
      norm_inv_denom_le hupos τ
    have hττ : τ ^ 2 = T ^ 2 := by rw [← sq_abs, hτ]
    have hxexp : x ^ (u + 1) ≤ x ^ (c + 1) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hu.2])
    have hinvle : (u ^ 2 + τ ^ 2)⁻¹ ≤ (T ^ 2)⁻¹ :=
      (inv_le_inv₀ (by positivity) (by positivity)).mpr (by linarith only [hττ, sq_nonneg u])
    rw [hFnorm, hsre]
    calc x ^ (u + 1) * ‖(((u : ℂ) + (τ : ℂ) * I) * (((u : ℂ) + (τ : ℂ) * I) + 1))⁻¹‖
            * ‖logDeriv (LFunction χ) ((u : ℂ) + (τ : ℂ) * I)‖
        ≤ x ^ (u + 1) * (u ^ 2 + τ ^ 2)⁻¹ * B :=
          mul_le_mul (mul_le_mul_of_nonneg_left hden (by positivity)) hlogb
            (norm_nonneg _) (by positivity)
      _ ≤ x ^ (c + 1) * (T ^ 2)⁻¹ * B :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hxexp hinvle (by positivity) (by positivity)) hBnn
      _ = Cbnd := by rw [hCbnd]; ring
  have hTOPb : ‖TOPI‖ ≤ (c - σ₀) * Cbnd := by
    rw [hTOPI]
    calc ‖∫ u in σ₀..c, F ((u : ℂ) + (T : ℂ) * I)‖
        ≤ Cbnd * |c - σ₀| :=
          intervalIntegral.norm_integral_le_of_norm_le_const (hhoriz T (abs_of_pos hTpos))
      _ = (c - σ₀) * Cbnd := by rw [abs_of_nonneg (by linarith)]; ring
  have hBOTb : ‖BOTI‖ ≤ (c - σ₀) * Cbnd := by
    rw [hBOTI]
    have hnegT : |(-T : ℝ)| = T := by rw [abs_neg, abs_of_pos hTpos]
    calc ‖∫ u in σ₀..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I)‖
        ≤ Cbnd * |c - σ₀| :=
          intervalIntegral.norm_integral_le_of_norm_le_const (hhoriz (-T) hnegT)
      _ = (c - σ₀) * Cbnd := by rw [abs_of_nonneg (by linarith)]; ring
  have hLEFTb : ‖LEFT‖ ≤ B * x ^ (σ₀ + 1) * (Real.pi / σ₀) := by
    rw [hLEFT]
    have hg_int : Integrable (fun v : ℝ => B * x ^ (σ₀ + 1) * (σ₀ ^ 2 + v ^ 2)⁻¹) :=
      (integrable_inv_c_sq_add_sq hσ₀pos).const_mul _
    have hre : ∀ v : ℝ, ((σ₀ : ℂ) + v * I).re = σ₀ := fun v => by simp
    have him : ∀ v : ℝ, ((σ₀ : ℂ) + v * I).im = v := fun v => by simp
    have hmapsto : Set.MapsTo (fun v : ℝ => (σ₀ : ℂ) + v * I) (Set.uIcc (-T) T)
        (closedRect zc wc) := by
      intro v hv
      rw [Set.uIcc_of_le (by linarith : (-T : ℝ) ≤ T), Set.mem_Icc] at hv
      rw [closedRect, hzc_re, hzc_im, hwc_re, hwc_im, mem_reProdIm,
        Set.uIcc_of_le hσ₀c.le, Set.uIcc_of_le (by linarith : (-T : ℝ) ≤ T)]
      refine ⟨?_, ?_⟩
      · rw [Set.mem_Icc, hre v]; exact ⟨le_refl σ₀, hσ₀c.le⟩
      · rw [Set.mem_Icc, him v]; exact hv
    have hFleft_ii : IntervalIntegrable (fun v : ℝ => F ((σ₀ : ℂ) + v * I)) volume (-T) T :=
      (hFana.continuousOn.comp
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn)
        hmapsto).intervalIntegrable
    have hgnn : ∀ v : ℝ, (0 : ℝ) ≤ B * x ^ (σ₀ + 1) * (σ₀ ^ 2 + v ^ 2)⁻¹ :=
      fun v => mul_nonneg (mul_nonneg hBnn (by positivity)) (by positivity)
    have hpt : ∀ v ∈ Set.Icc (-T) T,
        ‖F ((σ₀ : ℂ) + v * I)‖ ≤ B * x ^ (σ₀ + 1) * (σ₀ ^ 2 + v ^ 2)⁻¹ := by
      intro v hv
      simp only [Set.mem_Icc] at hv
      have hvT : |v| ≤ T := by rw [abs_le]; exact ⟨hv.1, hv.2⟩
      have hsre : ((σ₀ : ℂ) + v * I).re = σ₀ := by simp
      have hsim : ((σ₀ : ℂ) + v * I).im = v := by simp
      have hLs : LFunction χ ((σ₀ : ℂ) + v * I) ≠ 0 :=
        hLne_box _ hsre.ge (by rw [hsre]; linarith) (by rw [hsim]; exact hvT)
      have hlogb : ‖logDeriv (LFunction χ) ((σ₀ : ℂ) + v * I)‖ ≤ B := by
        rw [hBdef, hL4]
        exact norm_neg_logDeriv_le_shifted χ hχ hf hw hσ₀w hzf (s := (σ₀ : ℂ) + v * I)
          hsre.ge (by rw [hsre]; linarith) (by rw [hsim]; exact hvT) hLs
      have hden : ‖(((σ₀ : ℂ) + v * I) * (((σ₀ : ℂ) + v * I) + 1))⁻¹‖ ≤ (σ₀ ^ 2 + v ^ 2)⁻¹ :=
        norm_inv_denom_le hσ₀pos v
      rw [hFnorm, hsre]
      calc x ^ (σ₀ + 1) * ‖(((σ₀ : ℂ) + v * I) * (((σ₀ : ℂ) + v * I) + 1))⁻¹‖
              * ‖logDeriv (LFunction χ) ((σ₀ : ℂ) + v * I)‖
          ≤ x ^ (σ₀ + 1) * (σ₀ ^ 2 + v ^ 2)⁻¹ * B :=
            mul_le_mul (mul_le_mul_of_nonneg_left hden (by positivity)) hlogb
              (norm_nonneg _) (by positivity)
        _ = B * x ^ (σ₀ + 1) * (σ₀ ^ 2 + v ^ 2)⁻¹ := by ring
    calc ‖∫ v in (-T)..T, F ((σ₀ : ℂ) + v * I)‖
        ≤ ∫ v in (-T)..T, ‖F ((σ₀ : ℂ) + v * I)‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ ≤ ∫ v in (-T)..T, B * x ^ (σ₀ + 1) * (σ₀ ^ 2 + v ^ 2)⁻¹ :=
          intervalIntegral.integral_mono_on (by linarith)
            hFleft_ii.norm hg_int.intervalIntegrable hpt
      _ ≤ ∫ v : ℝ, B * x ^ (σ₀ + 1) * (σ₀ ^ 2 + v ^ 2)⁻¹ := by
          rw [intervalIntegral.integral_of_le (by linarith : (-T : ℝ) ≤ T)]
          exact setIntegral_le_integral hg_int (Filter.Eventually.of_forall hgnn)
      _ = B * x ^ (σ₀ + 1) * (Real.pi / σ₀) := by
          rw [integral_const_mul, integral_inv_sq_add hσ₀pos]
  have hcompl_meas : MeasurableSet (Set.Ioc (-T) T)ᶜ := measurableSet_Ioc.compl
  have hTAILb : ‖∫ v in (Set.Ioc (-T) T)ᶜ, F ((c : ℂ) + v * I)‖
      ≤ (Real.log x + 1) * x ^ (c + 1) * (2 / T) := by
    have hFint_on : IntegrableOn (fun v : ℝ => F ((c : ℂ) + v * I)) (Set.Ioc (-T) T)ᶜ :=
      hFint.integrableOn
    have hg_int : IntegrableOn
        (fun v : ℝ => (Real.log x + 1) * x ^ (c + 1) * (c ^ 2 + v ^ 2)⁻¹) (Set.Ioc (-T) T)ᶜ :=
      ((integrable_inv_c_sq_add_sq hcpos).const_mul _).integrableOn
    calc ‖∫ v in (Set.Ioc (-T) T)ᶜ, F ((c : ℂ) + v * I)‖
        ≤ ∫ v in (Set.Ioc (-T) T)ᶜ, ‖F ((c : ℂ) + v * I)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ v in (Set.Ioc (-T) T)ᶜ, (Real.log x + 1) * x ^ (c + 1) * (c ^ 2 + v ^ 2)⁻¹ := by
          refine setIntegral_mono_on hFint_on.norm hg_int hcompl_meas ?_
          intro v _
          have hsre : ((c : ℂ) + v * I).re = c := by simp
          have hLs : LFunction χ ((c : ℂ) + v * I) ≠ 0 :=
            LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) (by rw [hsre]; linarith)
          have hlogb : ‖logDeriv (LFunction χ) ((c : ℂ) + v * I)‖ ≤ Real.log x + 1 := by
            have hle := norm_logDeriv_le_of_re χ (s := (c : ℂ) + v * I)
              (by rw [hsre]; exact hc1) (by rw [hsre]; linarith)
            rw [hsre, hc_sub, one_div_one_div] at hle
            exact hle
          have hden : ‖(((c : ℂ) + v * I) * (((c : ℂ) + v * I) + 1))⁻¹‖ ≤ (c ^ 2 + v ^ 2)⁻¹ :=
            norm_inv_denom_le hcpos v
          rw [hFnorm, hsre]
          calc x ^ (c + 1) * ‖(((c : ℂ) + v * I) * (((c : ℂ) + v * I) + 1))⁻¹‖
                  * ‖logDeriv (LFunction χ) ((c : ℂ) + v * I)‖
              ≤ x ^ (c + 1) * (c ^ 2 + v ^ 2)⁻¹ * (Real.log x + 1) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hden (by positivity)) hlogb
                  (norm_nonneg _) (by positivity)
            _ = (Real.log x + 1) * x ^ (c + 1) * (c ^ 2 + v ^ 2)⁻¹ := by ring
      _ = (Real.log x + 1) * x ^ (c + 1) * ∫ v in (Set.Ioc (-T) T)ᶜ, (c ^ 2 + v ^ 2)⁻¹ := by
          rw [integral_const_mul]
      _ ≤ (Real.log x + 1) * x ^ (c + 1) * (2 / T) :=
          mul_le_mul_of_nonneg_left (tail_lorentzian_le hcpos hTpos)
            (by positivity)
  have hcombine : ‖TOPI‖ + ‖BOTI‖ + ‖LEFT‖
      ≤ 2 * (c - σ₀) * B * x ^ (c + 1) / T ^ 2 + B * x ^ (σ₀ + 1) * (Real.pi / σ₀) := by
    have hstep : ‖TOPI‖ + ‖BOTI‖ + ‖LEFT‖
        ≤ (c - σ₀) * Cbnd + (c - σ₀) * Cbnd + B * x ^ (σ₀ + 1) * (Real.pi / σ₀) := by
      linarith [hTOPb, hBOTb, hLEFTb]
    calc ‖TOPI‖ + ‖BOTI‖ + ‖LEFT‖
        ≤ (c - σ₀) * Cbnd + (c - σ₀) * Cbnd + B * x ^ (σ₀ + 1) * (Real.pi / σ₀) := hstep
      _ = 2 * (c - σ₀) * B * x ^ (c + 1) / T ^ 2 + B * x ^ (σ₀ + 1) * (Real.pi / σ₀) := by
          rw [hCbnd]; ring
  rw [hbridge, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [htrunc]
  calc ‖RIGHT + ∫ v in (Set.Ioc (-T) T)ᶜ, F ((c : ℂ) + v * I)‖
      ≤ ‖RIGHT‖ + ‖∫ v in (Set.Ioc (-T) T)ᶜ, F ((c : ℂ) + v * I)‖ := norm_add_le _ _
    _ ≤ (2 * (c - σ₀) * B * x ^ (c + 1) / T ^ 2 + B * x ^ (σ₀ + 1) * (Real.pi / σ₀))
          + (Real.log x + 1) * x ^ (c + 1) * (2 / T) := by
        have h1 : ‖RIGHT‖
            ≤ 2 * (c - σ₀) * B * x ^ (c + 1) / T ^ 2 + B * x ^ (σ₀ + 1) * (Real.pi / σ₀) :=
          le_trans hRnorm hcombine
        linarith [h1, hTAILb]
    _ = 2 * (c - σ₀) * B * x ^ (c + 1) / T ^ 2 + B * x ^ (σ₀ + 1) * (Real.pi / σ₀)
          + (Real.log x + 1) * x ^ (c + 1) * (2 / T) := by ring
end Salt.SW
end

-- Salt.SW.ZetaZeroFree
section
namespace Salt.SW
open Complex DirichletCharacter Filter Metric
open scoped Topology
lemma mem_zeros_of_factorization_gen {F h : ℂ → ℂ} {c : ℂ} {r : ℝ} {Z : Finset ℂ} {m : ℂ → ℕ}
    (hne_h : ∀ z ∈ ball c r, h z ≠ 0)
    (hEqOn : Set.EqOn F (fun z => (∏ ρ' ∈ Z, (z - ρ') ^ (m ρ')) * h z) (ball c r))
    {ρ : ℂ} (hρball : ρ ∈ ball c r) (hρ0 : F ρ = 0) :
    ρ ∈ Z ∧ 1 ≤ m ρ := by
  have hval : F ρ = (∏ ρ' ∈ Z, (ρ - ρ') ^ (m ρ')) * h ρ := hEqOn hρball
  rw [hρ0] at hval
  have hhρ : h ρ ≠ 0 := hne_h ρ hρball
  have hP0 : (∏ ρ' ∈ Z, (ρ - ρ') ^ (m ρ')) = 0 :=
    (mul_eq_zero.mp hval.symm).resolve_right hhρ
  rw [Finset.prod_eq_zero_iff] at hP0
  obtain ⟨ρ', hρ'Z, hpow⟩ := hP0
  rw [pow_eq_zero_iff'] at hpow
  obtain ⟨hsub, hm⟩ := hpow
  have hρeq : ρ = ρ' := by rwa [sub_eq_zero] at hsub
  subst hρeq
  exact ⟨hρ'Z, Nat.one_le_iff_ne_zero.mpr hm⟩
lemma log_4M0zeta_le_self (t₀ : ℝ) :
    Real.log (4 * M0zeta t₀) ≤ 9 * Real.log (|t₀| + 2) := by
  have hx : (0 : ℝ) ≤ |t₀| := abs_nonneg t₀
  have hbound4 : 4 * M0zeta t₀ ≤ 100 * (|t₀| + 2) ^ 2 := by rw [M0zeta]; nlinarith [hx]
  have hM0pos : (0 : ℝ) < 4 * M0zeta t₀ := by have := one_le_M0zeta t₀; linarith
  have hlog2le : Real.log 2 ≤ Real.log (|t₀| + 2) := Real.log_le_log (by norm_num) (by linarith)
  have hlog100 : Real.log 100 ≤ 7 * Real.log (|t₀| + 2) := by
    have h128 : Real.log 100 ≤ 7 * Real.log 2 := by
      rw [show (7 : ℝ) * Real.log 2 = Real.log (2 ^ (7 : ℕ)) by rw [Real.log_pow]; push_cast; ring]
      exact Real.log_le_log (by norm_num) (by norm_num)
    linarith
  calc Real.log (4 * M0zeta t₀) ≤ Real.log (100 * (|t₀| + 2) ^ 2) :=
        Real.log_le_log hM0pos hbound4
    _ = Real.log 100 + 2 * Real.log (|t₀| + 2) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
    _ ≤ 9 * Real.log (|t₀| + 2) := by linarith [hlog100]
theorem zeta_neg_re_logDeriv_le_keep {ρ : ℂ} (hρ0 : riemannZeta ρ = 0)
    (hβlt : 1 / 2 < ρ.re) (hβ1 : ρ.re < 1) {σ : ℝ} (h1 : 1 < σ) (h2 : σ < 2) :
    (-logDeriv riemannZeta ((σ : ℂ) + (ρ.im : ℂ) * I)).re
      ≤ (1 / (((σ : ℂ) + (ρ.im : ℂ) * I) - 1)).re + 1080 * Real.log (|ρ.im| + 2)
        - 1 / (σ - ρ.re) := by
  set γ : ℝ := ρ.im with hγ
  set s : ℂ := (σ : ℂ) + (γ : ℂ) * I with hs
  set c : ℂ := 2 + (γ : ℂ) * I with hc
  have hsre : s.re = σ := by rw [hs]; simp [Complex.add_re, Complex.mul_re]
  have hσC : (1 : ℝ) < s.re := by rw [hsre]; exact h1
  have hs_ne1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at hσC; norm_num at hσC
  have hζs : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re (le_of_lt hσC)
  have hsplit := neg_logDeriv_zeta_split hs_ne1 hζs
  have hsphere74 : ∀ z ∈ sphere c (7 / 4), ‖Zc z‖ ≤ M0zeta γ := by
    intro z hz; rw [mem_sphere, dist_eq_norm] at hz; exact Zc_sphere_bound γ (le_refl _) hz
  have hsphere32 : ∀ z ∈ sphere c (3 / 2), ‖Zc z‖ ≤ M0zeta γ := by
    intro z hz; rw [mem_sphere, dist_eq_norm] at hz; exact Zc_sphere_bound γ (by norm_num) hz
  obtain ⟨Z, m, h, hmemb, -, hne_h, hEqOn, -, hnum⟩ :=
    entire_norm_logDeriv_sub_sum' Zc_differentiable (one_le_M0zeta γ) (Zc_center_lower γ)
      hsphere74 hsphere32
  have hscnorm : ‖s - c‖ ≤ 23 / 20 := by
    have hsub : s - c = ((σ - 2 : ℝ) : ℂ) := by rw [hs, hc]; push_cast; ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith : σ - 2 ≤ 0)]
    linarith
  have hZcs : Zc s ≠ 0 := by
    rw [Zc_eq_of_ne hs_ne1]; exact mul_ne_zero (sub_ne_zero.mpr hs_ne1) hζs
  have hre := neg_re_logDeriv_le (hnum s hscnorm hZcs)
  have hρ1 : ρ ≠ 1 := fun h => by rw [h, Complex.one_re] at hβ1; norm_num at hβ1
  have hZcρ : Zc ρ = 0 := by rw [Zc_eq_of_ne hρ1, hρ0, mul_zero]
  have hρball : ρ ∈ ball c (3 / 2) := by
    rw [mem_ball, dist_eq_norm]
    have hsub : ρ - c = ((ρ.re - 2 : ℝ) : ℂ) := by
      rw [hc, hγ]; apply Complex.ext <;>
        simp [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith : ρ.re - 2 ≤ 0)]
    linarith
  obtain ⟨hρZ, hmρ⟩ := mem_zeros_of_factorization_gen hne_h hEqOn hρball hZcρ
  have hpos : ∀ ρ' ∈ Z, 0 < (s - ρ').re := by
    intro ρ' hρ'
    have hρ'0 : Zc ρ' = 0 := (hmemb ρ' hρ').2
    have hρ'1 : ρ' ≠ 1 := fun h => by rw [h, Zc_one] at hρ'0; exact one_ne_zero hρ'0
    have hζρ' : riemannZeta ρ' = 0 := by
      rw [Zc_eq_of_ne hρ'1] at hρ'0
      exact (mul_eq_zero.mp hρ'0).resolve_left (sub_ne_zero.mpr hρ'1)
    have hlt : ρ'.re < 1 := by
      by_contra hcn; exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hcn) hζρ'
    rw [Complex.sub_re]; linarith [hσC]
  have hsρ : s - ρ = ((σ - ρ.re : ℝ) : ℂ) := by
    rw [hs, hγ]; apply Complex.ext <;>
      simp [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
  have hσρpos : 0 < σ - ρ.re := by linarith
  have hterm_re : (1 / (s - ρ)).re = 1 / (σ - ρ.re) := by
    rw [hsρ, show (1 : ℂ) / ((σ - ρ.re : ℝ) : ℂ) = (((1 / (σ - ρ.re)) : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
  have hsingle : (m ρ : ℝ) * (1 / (s - ρ)).re ≤ ∑ ρ' ∈ Z, (m ρ' : ℝ) * (1 / (s - ρ')).re :=
    Finset.single_le_sum (term_re_nonneg m hpos) hρZ
  have hlow : 1 / (σ - ρ.re) ≤ ∑ ρ' ∈ Z, (m ρ' : ℝ) * (1 / (s - ρ')).re := by
    have hm1 : (1 : ℝ) ≤ (m ρ : ℝ) := by exact_mod_cast hmρ
    have hnn : (0 : ℝ) ≤ 1 / (σ - ρ.re) := by positivity
    have h3 : 1 / (σ - ρ.re) ≤ (m ρ : ℝ) * (1 / (s - ρ)).re := by rw [hterm_re]; nlinarith
    linarith [h3, hsingle]
  have hcollapse : 120 * Real.log (4 * M0zeta γ) ≤ 1080 * Real.log (|γ| + 2) := by
    linarith [log_4M0zeta_le_self γ]
  rw [hsplit]
  linarith [hre, hlow, hcollapse]
theorem zeta_zero_free_strip :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {ρ : ℂ}, riemannZeta ρ = 0 → |ρ.im| ≤ 1 → ρ.re ≤ 1 - ε₀ := by
  have hZne : riemannZetaZeros.Nonempty := by
    refine ⟨-2, ?_⟩
    rw [mem_riemannZetaZeros]
    have h := riemannZeta_neg_two_mul_nat_add_one 0
    simpa using h
  set L₀ : Set ℂ := (fun t : ℝ => (1 : ℂ) + (t : ℂ) * I) '' Set.Icc (-1 : ℝ) 1 with hL₀
  have hL₀compact : IsCompact L₀ :=
    isCompact_Icc.image (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  have hL₀ne : L₀.Nonempty := (Set.nonempty_Icc.mpr (by norm_num)).image _
  have hpos : ∀ x ∈ L₀, 0 < infDist x riemannZetaZeros := by
    intro x hx
    obtain ⟨t, _, rfl⟩ := hx
    have hxre : ((1 : ℂ) + (t : ℂ) * I).re = 1 := by simp
    have hne : (1 : ℂ) + (t : ℂ) * I ∉ riemannZetaZeros := by
      rw [mem_riemannZetaZeros]
      exact riemannZeta_ne_zero_of_one_le_re (le_of_eq hxre.symm)
    exact (isClosed_riemannZetaZeros.notMem_iff_infDist_pos hZne).mp hne
  obtain ⟨x₀, hx₀L, hx₀min⟩ := hL₀compact.exists_isMinOn hL₀ne
    (continuous_infDist_pt (s := riemannZetaZeros)).continuousOn
  refine ⟨infDist x₀ riemannZetaZeros, hpos x₀ hx₀L, ?_⟩
  intro ρ hρ0 hγ
  have hρZ : ρ ∈ riemannZetaZeros := mem_riemannZetaZeros.mpr hρ0
  have hxL : (1 : ℂ) + (ρ.im : ℂ) * I ∈ L₀ := ⟨ρ.im, Set.mem_Icc.mpr (abs_le.mp hγ), rfl⟩
  have hmin : infDist x₀ riemannZetaZeros ≤ infDist ((1 : ℂ) + (ρ.im : ℂ) * I) riemannZetaZeros :=
    isMinOn_iff.mp hx₀min _ hxL
  have hle : infDist ((1 : ℂ) + (ρ.im : ℂ) * I) riemannZetaZeros
      ≤ dist ((1 : ℂ) + (ρ.im : ℂ) * I) ρ := infDist_le_dist_of_mem hρZ
  have hρre : ρ.re < 1 := by
    by_contra h; exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hρ0
  have hdist : dist ((1 : ℂ) + (ρ.im : ℂ) * I) ρ = 1 - ρ.re := by
    rw [Complex.dist_eq]
    have hsub : ((1 : ℂ) + (ρ.im : ℂ) * I) - ρ = ((1 - ρ.re : ℝ) : ℂ) := by
      apply Complex.ext <;>
        simp [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - ρ.re)]
  rw [hdist] at hle
  linarith [hmin, hle]
set_option maxHeartbeats 800000 in
theorem zeta_zero_free_region :
    ∃ c₃ : ℝ, 0 < c₃ ∧ ∀ {ρ : ℂ}, riemannZeta ρ = 0 → 1 / 2 ≤ ρ.re →
      ρ.re ≤ 1 - c₃ / Real.log (|ρ.im| + 2) := by
  obtain ⟨ε₀, hε₀pos, hstrip⟩ := zeta_zero_free_strip
  refine ⟨min (1 / 75712) (ε₀ * Real.log 2),
    lt_min (by norm_num) (mul_pos hε₀pos (Real.log_pos (by norm_num))), ?_⟩
  intro ρ hzero hre
  set c₃ : ℝ := min (1 / 75712) (ε₀ * Real.log 2) with hc₃
  set Lv : ℝ := Real.log (|ρ.im| + 2) with hLdef
  have hLlog2 : Real.log 2 ≤ Lv := by
    rw [hLdef]; exact Real.log_le_log (by norm_num) (by linarith [abs_nonneg ρ.im])
  have hLpos : 0 < Lv := lt_of_lt_of_le (Real.log_pos (by norm_num)) hLlog2
  have hβ1 : ρ.re < 1 := by
    by_contra h; exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hzero
  rcases le_or_gt 1 |ρ.im| with hγ1 | hγ1
  ·
    have hL1 : (1 : ℝ) ≤ Lv := by
      rw [hLdef]
      have hexp : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
      have h3 : (1 : ℝ) ≤ Real.log 3 := le_log_of_exp_le hexp
      exact le_trans h3 (Real.log_le_log (by norm_num) (by linarith [hγ1]))
    rcases le_or_gt ρ.re (1 / 2) with hβ | hβ
    ·
      have hc₃Lv : c₃ / Lv ≤ 1 / 2 := by
        have hc1 : c₃ ≤ 1 / 75712 := min_le_left _ _
        rw [div_le_iff₀ hLpos]; nlinarith [hL1, hc1]
      linarith [hβ, hc₃Lv]
    ·
      set dd : ℝ := 1 / 10816 with hdddef
      have hddpos : (0 : ℝ) < dd := by norm_num
      have hddlt1 : dd < 1 := by rw [hdddef]; norm_num
      set σ : ℝ := 1 + dd / Lv with hσdef
      have hddL : dd / Lv ≤ dd := by rw [div_le_iff₀ hLpos]; nlinarith [hL1, hddpos]
      have hσ1 : 1 < σ := by
        rw [hσdef]; have : 0 < dd / Lv := div_pos hddpos hLpos; linarith
      have hσ2 : σ < 2 := by rw [hσdef]; linarith [hddL, hddlt1]
      have h341 := three_four_one_logDeriv (1 : DirichletCharacter ℂ 1) hσ1 ρ.im
      rw [show ((1 : DirichletCharacter ℂ 1) ^ 2) = 1 from one_pow 2] at h341
      set s1 : ℂ := (σ : ℂ) + (ρ.im : ℂ) * I with hs1def
      set s2 : ℂ := (σ : ℂ) + 2 * (ρ.im : ℂ) * I with hs2def
      have hσ0C : (1 : ℝ) < ((σ : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; exact hσ1
      have hσ1C : (1 : ℝ) < s1.re := by rw [hs1def]; simpa using hσ1
      have hσ2C : (1 : ℝ) < s2.re := by rw [hs2def]; simpa using hσ1
      rw [neg_logDeriv_LSeries_eq (1 : DirichletCharacter ℂ 1) hσ0C,
          neg_logDeriv_LSeries_eq (1 : DirichletCharacter ℂ 1) hσ1C,
          neg_logDeriv_LSeries_eq (1 : DirichletCharacter ℂ 1) hσ2C] at h341
      simp only [LFunction_modOne_eq] at h341
      have hA0 : (-logDeriv riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + 1 := by
        rw [logDeriv_apply, ← neg_div]; exact neg_logDeriv_zeta_le hσ1 hσ2.le
      have hA1 : (-logDeriv riemannZeta s1).re
          ≤ (1 / (s1 - 1)).re + 1080 * Real.log (|ρ.im| + 2) - 1 / (σ - ρ.re) := by
        have h := zeta_neg_re_logDeriv_le_keep hzero hβ hβ1 hσ1 hσ2
        rw [← hs1def] at h; exact h
      have hA2 : (-logDeriv riemannZeta s2).re
          ≤ (1 / (s2 - 1)).re + 1080 * Real.log (|ρ.im| + 2) := by
        have h := zeta_neg_re_logDeriv_le hσ1 hσ2.le (γ := ρ.im)
        rw [← hs2def] at h; exact h
      have hP1 : (1 / (s1 - 1)).re ≤ 1 := by
        have him : (s1 - 1).im = ρ.im := by
          rw [hs1def]; simp [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.I_re,
            Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
        have hn : (1 : ℝ) ≤ ‖s1 - 1‖ := by
          have h := Complex.abs_im_le_norm (s1 - 1); rw [him] at h; linarith [hγ1]
        calc (1 / (s1 - 1)).re ≤ ‖1 / (s1 - 1)‖ :=
              le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
          _ = 1 / ‖s1 - 1‖ := by rw [norm_div, norm_one]
          _ ≤ 1 := by rw [div_le_one (by linarith : (0 : ℝ) < ‖s1 - 1‖)]; exact hn
      have hP2 : (1 / (s2 - 1)).re ≤ 1 := by
        have him : (s2 - 1).im = 2 * ρ.im := by
          rw [hs2def]; simp [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.I_re,
            Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
        have hn : (1 : ℝ) ≤ ‖s2 - 1‖ := by
          have h := Complex.abs_im_le_norm (s2 - 1); rw [him] at h
          have h2 : (2 : ℝ) * |ρ.im| = |2 * ρ.im| := by rw [abs_mul]; norm_num
          nlinarith [hγ1, h, h2, abs_nonneg (2 * ρ.im)]
        calc (1 / (s2 - 1)).re ≤ ‖1 / (s2 - 1)‖ :=
              le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
          _ = 1 / ‖s2 - 1‖ := by rw [norm_div, norm_one]
          _ ≤ 1 := by rw [div_le_one (by linarith : (0 : ℝ) < ‖s2 - 1‖)]; exact hn
      have e8 : (8 : ℝ) ≤ 8 * Lv := by nlinarith [hL1]
      have key : 4 * (1 / (σ - ρ.re)) ≤ 3 * (1 / (σ - 1)) + 5408 * Lv := by
        linarith [h341, hA0, hA1, hA2, hP1, hP2, e8, hLdef]
      have hchain' : 4 / (dd / Lv + (1 - ρ.re)) ≤ 3 / (dd / Lv) + 5408 * Lv := by
        rw [mul_one_div, mul_one_div] at key
        have e1 : σ - ρ.re = dd / Lv + (1 - ρ.re) := by rw [hσdef]; ring
        have e2 : σ - 1 = dd / Lv := by rw [hσdef]; ring
        rw [e1, e2] at key; exact key
      have hCdd : (5408 : ℝ) * dd = 1 / 2 := by rw [hdddef]; norm_num
      have hext := zero_free_extraction hLpos hddpos hCdd hβ1 hchain'
      have hfin : c₃ / Lv ≤ dd / (7 * Lv) := by
        rw [show dd / (7 * Lv) = dd / 7 / Lv from (div_div dd 7 Lv).symm,
            div_le_div_iff_of_pos_right hLpos]
        have hval : dd / 7 = 1 / 75712 := by rw [hdddef]; norm_num
        rw [hval]; exact min_le_left _ _
      linarith [hext, hfin]
  ·
    have hst := hstrip hzero (le_of_lt hγ1)
    have hc₃le : c₃ ≤ ε₀ * Lv :=
      le_trans (min_le_right _ _) (mul_le_mul_of_nonneg_left hLlog2 hε₀pos.le)
    have hc₃Lv : c₃ / Lv ≤ ε₀ := by rw [div_le_iff₀ hLpos]; linarith [hc₃le]
    linarith [hst, hc₃Lv]
end Salt.SW
end

-- Salt.SW.ShiftTrivChar
section
open Complex DirichletCharacter ArithmeticFunction Filter Set Metric MeromorphicOn Function
  MeasureTheory
open scoped Topology
namespace Salt.SW
theorem norm_logDeriv_eulerFactor_le_threshold {M : ℕ} (ψ : DirichletCharacter ℂ M) {p : ℕ}
    (hp : p.Prime) {s : ℂ} (hs : 9 / 10 ≤ s.re) :
    ‖logDeriv (eulerFactor ψ p) s‖ ≤ 2 * Real.log p := by
  have hP0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hP1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have hP2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hLnn : 0 ≤ Real.log p := Real.log_nonneg hP1
  have hcast : (p : ℂ) = ((p : ℝ) : ℂ) := (Complex.ofReal_natCast p).symm
  set pσ : ℝ := (p : ℝ) ^ (-s.re) with hpσ
  have hpσ0 : 0 < pσ := Real.rpow_pos_of_pos hP0 _
  have h2910 : (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (9 / 10 : ℝ) := by
    have e : ((2 : ℝ) ^ (9 / 10 : ℝ)) ^ (10 : ℕ) = 512 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (9 / 10 : ℝ)) 10,
        ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
        show (9 / 10 : ℝ) * ((10 : ℕ) : ℝ) = 9 by norm_num,
        show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    apply le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (Real.rpow_nonneg (by norm_num) _)
    rw [e]; norm_num
  have hpσσ : (3 / 2 : ℝ) ≤ (p : ℝ) ^ s.re := by
    have hb1 : (2 : ℝ) ^ (9 / 10 : ℝ) ≤ (2 : ℝ) ^ s.re :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hs
    have hb2 : (2 : ℝ) ^ s.re ≤ (p : ℝ) ^ s.re :=
      Real.rpow_le_rpow (by norm_num) hP2 (by linarith)
    linarith
  have hpσ_23 : pσ ≤ 2 / 3 := by
    have h1 : (1 : ℝ) / ((p : ℝ) ^ s.re) ≤ 1 / (3 / 2) :=
      one_div_le_one_div_of_le (by norm_num) hpσσ
    rw [hpσ, Real.rpow_neg hP0.le, ← one_div]
    linarith [h1, show (1 : ℝ) / (3 / 2) = 2 / 3 by norm_num]
  have hden : 0 < 1 - pσ := by linarith
  have hderiv : deriv (eulerFactor ψ p) s = ψ p * (p : ℂ) ^ (-s) * Complex.log p :=
    (hasDerivAt_eulerFactor ψ hp s).deriv
  have hcpow : ‖(p : ℂ) ^ (-s)‖ = pσ := by
    rw [hpσ, hcast, Complex.norm_cpow_eq_rpow_re_of_pos hP0, Complex.neg_re]
  have hlogp : ‖Complex.log (p : ℂ)‖ = Real.log p := by
    rw [hcast, ← Complex.ofReal_log hP0.le, Complex.norm_of_nonneg (Real.log_nonneg hP1)]
  have hnum : ‖deriv (eulerFactor ψ p) s‖ ≤ pσ * Real.log p := by
    rw [hderiv, norm_mul, norm_mul, hcpow, hlogp]
    calc ‖ψ p‖ * pσ * Real.log p ≤ 1 * pσ * Real.log p := by gcongr; exact ψ.norm_le_one _
      _ = pσ * Real.log p := by ring
  have hfac : 1 - pσ ≤ ‖eulerFactor ψ p s‖ := by
    have hX : ‖ψ p * (p : ℂ) ^ (-s)‖ ≤ pσ := by
      rw [norm_mul, hcpow]
      calc ‖ψ p‖ * pσ ≤ 1 * pσ := by gcongr; exact ψ.norm_le_one _
        _ = pσ := one_mul _
    have hsub : ‖(1 : ℂ)‖ - ‖ψ p * (p : ℂ) ^ (-s)‖ ≤ ‖eulerFactor ψ p s‖ := by
      rw [eulerFactor]; exact norm_sub_norm_le _ _
    rw [norm_one] at hsub
    linarith
  have hfac0 : 0 < ‖eulerFactor ψ p s‖ := lt_of_lt_of_le hden hfac
  rw [logDeriv_apply, norm_div, div_le_iff₀ hfac0]
  calc ‖deriv (eulerFactor ψ p) s‖
      ≤ pσ * Real.log p := hnum
    _ ≤ 2 * Real.log p * (1 - pσ) := by
        linarith only [mul_nonneg hLnn (show (0 : ℝ) ≤ 2 - 3 * pσ by linarith)]
    _ ≤ 2 * Real.log p * ‖eulerFactor ψ p s‖ := by
        apply mul_le_mul_of_nonneg_left hfac; positivity
theorem norm_logDeriv_eulerCorr_trivChar_le (q : ℕ) [NeZero q] {s : ℂ} (hs : 9 / 10 ≤ s.re) :
    ‖logDeriv (fun z : ℂ => ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-z))) s‖
      ≤ 2 * Real.log (q : ℝ) := by
  have hspos : (0 : ℝ) < s.re := by linarith
  have hfac_ne : ∀ p ∈ q.primeFactors, (1 : ℂ) - (p : ℂ) ^ (-s) ≠ 0 := by
    intro p hp
    have h := eulerFactor_ne_zero (1 : DirichletCharacter ℂ 1)
      (Nat.prime_of_mem_primeFactors hp) hspos
    rwa [eulerFactor_one_eq p] at h
  have hfac_diff : ∀ p ∈ q.primeFactors,
      DifferentiableAt ℂ (fun z : ℂ => 1 - (p : ℂ) ^ (-z)) s := by
    intro p hp
    have h := differentiableAt_eulerFactor (1 : DirichletCharacter ℂ 1)
      (Nat.prime_of_mem_primeFactors hp) s
    rwa [eulerFactor_one_eq p] at h
  have hPsum : logDeriv (fun z : ℂ => ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-z))) s
      = ∑ p ∈ q.primeFactors, logDeriv (fun z : ℂ => 1 - (p : ℂ) ^ (-z)) s :=
    logDeriv_prod hfac_ne hfac_diff
  rw [hPsum]
  calc ‖∑ p ∈ q.primeFactors, logDeriv (fun z : ℂ => 1 - (p : ℂ) ^ (-z)) s‖
      ≤ ∑ p ∈ q.primeFactors, ‖logDeriv (fun z : ℂ => 1 - (p : ℂ) ^ (-z)) s‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ q.primeFactors, 2 * Real.log p := by
        apply Finset.sum_le_sum
        intro p hp
        have h := norm_logDeriv_eulerFactor_le_threshold (1 : DirichletCharacter ℂ 1)
          (Nat.prime_of_mem_primeFactors hp) hs
        rwa [eulerFactor_one_eq p] at h
    _ = 2 * Real.log (∏ p ∈ q.primeFactors, (p : ℝ)) := by
        rw [Real.log_prod, Finset.mul_sum]
        intro p hp
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos.ne'
    _ ≤ 2 * Real.log (q : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.log_le_log
        · apply Finset.prod_pos
          exact fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
        · rw [← Nat.cast_prod]
          exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q))
            (Nat.prod_primeFactors_dvd q)
lemma M0zeta_le_of_abs_le {a b : ℝ} (hab : |a| ≤ b) : M0zeta a ≤ M0zeta b := by
  have hTnn : (0 : ℝ) ≤ b := le_trans (abs_nonneg a) hab
  rw [M0zeta, M0zeta, abs_of_nonneg hTnn]
  nlinarith only [hab, hTnn, abs_nonneg a]
lemma norm_logDeriv_Zc_le_of_ball_dist {T w : ℝ} (hw : 0 < w) {s : ℂ}
    (hslb : 9 / 10 ≤ s.re) (hsub : s.re ≤ 2) (hsim : |s.im| ≤ T) (hZcs : Zc s ≠ 0)
    (hdist : ∀ ρ : ℂ, Zc ρ = 0 → ρ ∈ Metric.ball (2 + (s.im : ℂ) * I) (3 / 2) → w ≤ ‖s - ρ‖) :
    ‖logDeriv Zc s‖
      ≤ 120 * Real.log (4 * M0zeta T)
        + (Real.log (4 * M0zeta T) / Real.log (7 / 6)) / w := by
  classical
  set c₀ : ℂ := 2 + (s.im : ℂ) * I with hc₀
  set M₀ : ℝ := M0zeta s.im with hM₀
  set M₀T : ℝ := M0zeta T with hM₀T
  have hM₀1 : 1 ≤ M₀ := one_le_M0zeta s.im
  have hM₀TgeM₀ : M₀ ≤ M₀T := M0zeta_le_of_abs_le hsim
  have hM₀T1 : 1 ≤ M₀T := le_trans hM₀1 hM₀TgeM₀
  have hlog4M₀pos : 0 < Real.log (4 * M₀) := Real.log_pos (by linarith)
  have hlog4M₀Tpos : 0 < Real.log (4 * M₀T) := Real.log_pos (by linarith)
  have hlog4mono : Real.log (4 * M₀) ≤ Real.log (4 * M₀T) :=
    Real.log_le_log (by linarith) (by linarith)
  have hsphere74 : ∀ z ∈ sphere c₀ (7 / 4), ‖Zc z‖ ≤ M₀ := by
    intro z hz; rw [mem_sphere, dist_eq_norm] at hz; exact Zc_sphere_bound s.im (le_refl _) hz
  have hsphere32 : ∀ z ∈ sphere c₀ (3 / 2), ‖Zc z‖ ≤ M₀ := by
    intro z hz; rw [mem_sphere, dist_eq_norm] at hz; exact Zc_sphere_bound s.im (by norm_num) hz
  obtain ⟨Z, m, h, hZmem, hana_h, hne_h, hEqOn, hident, hnum⟩ :=
    entire_norm_logDeriv_sub_sum' Zc_differentiable hM₀1 (Zc_center_lower s.im) hsphere74 hsphere32
  have hsc : ‖s - c₀‖ ≤ 23 / 20 := by
    have hre : (s - c₀).re = s.re - 2 := by rw [hc₀]; simp
    have him : (s - c₀).im = 0 := by rw [hc₀]; simp
    have hnorm : ‖s - c₀‖ = |s.re - 2| := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, hre, him, show (0 : ℝ) ^ 2 = 0 by ring, add_zero,
        Real.sqrt_sq_eq_abs]
    rw [hnorm, abs_of_nonpos (by linarith : s.re - 2 ≤ 0)]; linarith
  have hana_univ : AnalyticOnNhd ℂ Zc univ :=
    Zc_differentiable.differentiableOn.analyticOnNhd isOpen_univ
  have hana32 : AnalyticOnNhd ℂ Zc (ball c₀ (3 / 2)) := hana_univ.mono (subset_univ _)
  have hana_cb : AnalyticOnNhd ℂ Zc (closedBall c₀ (3 / 2)) := hana_univ.mono (subset_univ _)
  have hloc : ∀ ρ ∈ Z, (divisor Zc (ball c₀ (3 / 2))) ρ = (m ρ : ℤ) := by
    intro ρ hρ
    have hρball := (hZmem ρ hρ).1
    have horder : analyticOrderAt Zc ρ = (m ρ : ℕ∞) :=
      analyticOrderAt_eq_of_factorization hana_h hne_h hEqOn hρ hρball
    rw [hana32.divisor_apply hρball, horder]; simp
  have hsupp : (Function.support (fun u => divisor Zc (ball c₀ (3 / 2)) u)) ⊆ ↑Z := by
    intro ρ hρ
    rw [Function.mem_support] at hρ
    have hρball : ρ ∈ ball c₀ (3 / 2) := by
      by_contra hn
      exact hρ (Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hn)
    have hρ0 : Zc ρ = 0 := by
      by_contra hne0
      apply hρ
      rw [hana32.divisor_apply hρball, (hana32 ρ hρball).analyticOrderAt_eq_zero.mpr hne0]; simp
    exact (mem_zeros_of_factorization_gen hne_h hEqOn hρball hρ0).1
  have hcount : (∑ ρ ∈ Z, (m ρ : ℝ)) ≤ Real.log (4 * M₀) / Real.log (7 / 6) := by
    have e1 : (∑ ρ ∈ Z, (m ρ : ℤ)) = ∑ ρ ∈ Z, divisor Zc (ball c₀ (3 / 2)) ρ := by
      apply Finset.sum_congr rfl; intro ρ hρ; rw [hloc ρ hρ]
    have e2 : (∑ ρ ∈ Z, divisor Zc (ball c₀ (3 / 2)) ρ)
        = ∑ᶠ u, divisor Zc (ball c₀ (3 / 2)) u :=
      (finsum_eq_finsetSum_of_support_subset _ hsupp).symm
    have hdle : ∀ u : ℂ, divisor Zc (ball c₀ (3 / 2)) u
        ≤ divisor Zc (closedBall c₀ (3 / 2)) u := by
      intro u
      by_cases hu : u ∈ ball c₀ (3 / 2)
      · exact le_of_eq
          (by rw [hana32.divisor_apply hu, hana_cb.divisor_apply (ball_subset_closedBall hu)])
      · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
        exact hana_cb.divisor_nonneg u
    have hfin_ball :
        (Function.support (fun u => divisor Zc (ball c₀ (3 / 2)) u)).Finite :=
      divisor_ball_support_finite hana_cb.meromorphicOn
    have hfin_cb :
        (Function.support (fun u => divisor Zc (closedBall c₀ (3 / 2)) u)).Finite :=
      (divisor Zc (closedBall c₀ (3 / 2))).finiteSupport (isCompact_closedBall _ _)
    have hmono : ∑ᶠ u, divisor Zc (ball c₀ (3 / 2)) u
        ≤ ∑ᶠ u, divisor Zc (closedBall c₀ (3 / 2)) u :=
      finsum_le_finsum' hfin_ball hfin_cb hdle
    have hcountJ := entire_zero_count_le Zc_differentiable (Zc_center_lower s.im) (r := 3 / 2)
      (R := 7 / 4) (M := M₀) (by norm_num) (by norm_num) hM₀1 hsphere74
    calc (∑ ρ ∈ Z, (m ρ : ℝ))
        = ((∑ ρ ∈ Z, (m ρ : ℤ) : ℤ) : ℝ) := by push_cast; ring
      _ = ((∑ᶠ u, divisor Zc (ball c₀ (3 / 2)) u : ℤ) : ℝ) := by rw [e1, e2]
      _ ≤ ((∑ᶠ u, divisor Zc (closedBall c₀ (3 / 2)) u : ℤ) : ℝ) := by exact_mod_cast hmono
      _ ≤ Real.log (4 * M₀) / Real.log (7 / 4 / (3 / 2)) := hcountJ
      _ = Real.log (4 * M₀) / Real.log (7 / 6) := by
          rw [show (7 : ℝ) / 4 / (3 / 2) = 7 / 6 by norm_num]
  have hdist' : ∀ ρ ∈ Z, w ≤ ‖s - ρ‖ :=
    fun ρ hρ => hdist ρ (hZmem ρ hρ).2 (hZmem ρ hρ).1
  have hnumbound := hnum s hsc hZcs
  have hSumNorm : ‖∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖ ≤ (∑ ρ ∈ Z, (m ρ : ℝ)) / w := by
    calc ‖∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖
        ≤ ∑ ρ ∈ Z, ‖(m ρ : ℂ) / (s - ρ)‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ Z, (m ρ : ℝ) / w := by
          apply Finset.sum_le_sum; intro ρ hρ
          rw [norm_div, Complex.norm_natCast]
          have hd := hdist' ρ hρ
          have hdpos : 0 < ‖s - ρ‖ := lt_of_lt_of_le hw hd
          rw [div_le_div_iff₀ hdpos hw]
          nlinarith only [hd, (Nat.cast_nonneg _ : 0 ≤ ↑(m ρ))]
      _ = (∑ ρ ∈ Z, (m ρ : ℝ)) / w := by rw [Finset.sum_div]
  have hsplit : ‖logDeriv Zc s‖
      ≤ ‖logDeriv Zc s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖
        + ‖∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖ := by
    calc ‖logDeriv Zc s‖
        = ‖(logDeriv Zc s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ))
            + ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  have h76 : 0 < Real.log (7 / 6) := Real.log_pos (by norm_num)
  have hcount' : (∑ ρ ∈ Z, (m ρ : ℝ)) / w ≤ (Real.log (4 * M₀T) / Real.log (7 / 6)) / w := by
    rw [div_le_div_iff_of_pos_right hw]
    apply le_trans hcount
    rw [div_le_div_iff_of_pos_right h76]; exact hlog4mono
  have hnum' : ‖logDeriv Zc s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖ ≤ 120 * Real.log (4 * M₀T) := by
    calc ‖logDeriv Zc s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖
        ≤ 120 * Real.log (4 * M₀) := hnumbound
      _ ≤ 120 * Real.log (4 * M₀T) := by linarith [hlog4mono]
  calc ‖logDeriv Zc s‖
      ≤ 120 * Real.log (4 * M₀T) + (∑ ρ ∈ Z, (m ρ : ℝ)) / w := by
        linarith [hsplit, hnum', hSumNorm]
    _ ≤ 120 * Real.log (4 * M₀T) + (Real.log (4 * M₀T) / Real.log (7 / 6)) / w := by
        linarith [hcount']
lemma contour_integrand_integrable_trivChar (q : ℕ) [NeZero q] {x : ℝ} (hx : 1 ≤ x)
    {c : ℝ} (hc1 : 1 < c) (hc2 : c ≤ 2) :
    Integrable (fun v : ℝ =>
      (x : ℂ) ^ (((c : ℂ) + v * I) + 1) / (((c : ℂ) + v * I) * (((c : ℂ) + v * I) + 1))
        * (-logDeriv (LFunction (1 : DirichletCharacter ℂ q)) ((c : ℂ) + v * I))) := by
  have hxpos : (0 : ℝ) < x := by linarith
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hxpos.ne'
  have hcpos : (0 : ℝ) < c := by linarith
  set Lf : ℂ → ℂ := LFunction (1 : DirichletCharacter ℂ q) with hLdef
  have hUopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hLana : AnalyticOnNhd ℂ Lf {s : ℂ | 1 < s.re} := by
    apply DifferentiableOn.analyticOnNhd _ hUopen
    intro s hs
    have hsne1 : s ≠ 1 := by intro h; rw [h] at hs; simp at hs
    exact (differentiableAt_LFunction _ s (Or.inl hsne1)).differentiableWithinAt
  have hLcontU : ContinuousOn Lf {s : ℂ | 1 < s.re} := hLana.continuousOn
  have hdLcontU : ContinuousOn (deriv Lf) {s : ℂ | 1 < s.re} := hLana.deriv.continuousOn
  have hline : Continuous (fun v : ℝ => (c : ℂ) + v * I) := by fun_prop
  have hmaps : ∀ v : ℝ, ((c : ℂ) + v * I) ∈ {s : ℂ | 1 < s.re} := by
    intro v; simp only [Set.mem_setOf_eq]; rw [Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    simp; linarith
  have hLne : ∀ v : ℝ, Lf ((c : ℂ) + v * I) ≠ 0 := fun v => by
    have hre : ((c : ℂ) + (v : ℂ) * I).re = c := by simp
    exact LFunction_ne_zero_of_one_le_re (1 : DirichletCharacter ℂ q)
      (Or.inr (by intro h; rw [h] at hre; simp at hre; linarith)) (by rw [hre]; linarith)
  have hdenne : ∀ v : ℝ, ((c : ℂ) + v * I) * (((c : ℂ) + v * I) + 1) ≠ 0 := fun v =>
    mul_ne_zero (s_ne_zero hcpos v) (s1_ne_zero hcpos v)
  have hFcont : Continuous (fun v : ℝ =>
      (x : ℂ) ^ (((c : ℂ) + v * I) + 1) / (((c : ℂ) + v * I) * (((c : ℂ) + v * I) + 1))
        * (-logDeriv Lf ((c : ℂ) + v * I))) := by
    apply Continuous.mul
    · apply Continuous.div
      · exact (by fun_prop : Continuous fun v : ℝ => ((c : ℂ) + v * I) + 1).const_cpow (Or.inl hxC)
      · fun_prop
      · exact hdenne
    · have hrw : (fun v : ℝ => -logDeriv Lf ((c : ℂ) + v * I))
          = fun v : ℝ => -(deriv Lf ((c : ℂ) + v * I) / Lf ((c : ℂ) + v * I)) := by
        funext v; rw [logDeriv_apply]
      rw [hrw]
      exact (((hdLcontU.comp_continuous hline hmaps).div
        (hLcontU.comp_continuous hline hmaps) hLne)).neg
  refine (Integrable.mono'
    ((integrable_inv_c_sq_add_sq hcpos).const_mul (x ^ (c + 1) * (1 / (c - 1) + 1)))
    hFcont.aestronglyMeasurable ?_)
  filter_upwards with v
  have h1 : ‖(x : ℂ) ^ (((c : ℂ) + v * I) + 1)‖ = x ^ (c + 1) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos]; congr 1; simp
  have h2 : ‖(((c : ℂ) + v * I) * (((c : ℂ) + v * I) + 1))⁻¹‖ ≤ (c ^ 2 + v ^ 2)⁻¹ :=
    norm_inv_denom_le hcpos v
  have hre_v : ((c : ℂ) + (v : ℂ) * I).re = c := by simp
  have h3 : ‖logDeriv Lf ((c : ℂ) + v * I)‖ ≤ 1 / (c - 1) + 1 := by
    have hh := norm_logDeriv_le_of_re (1 : DirichletCharacter ℂ q) (s := (c : ℂ) + v * I)
      (by rw [hre_v]; linarith) (by rw [hre_v]; linarith)
    rwa [hre_v] at hh
  have h3nn : (0 : ℝ) ≤ 1 / (c - 1) + 1 := by positivity
  have hxc1nn : (0 : ℝ) ≤ x ^ (c + 1) := by positivity
  calc ‖(x : ℂ) ^ (((c : ℂ) + v * I) + 1) / (((c : ℂ) + v * I) * (((c : ℂ) + v * I) + 1))
          * (-logDeriv Lf ((c : ℂ) + v * I))‖
      = ‖(x : ℂ) ^ (((c : ℂ) + v * I) + 1)‖ * ‖(((c : ℂ) + v * I) * (((c : ℂ) + v * I) + 1))⁻¹‖
          * ‖logDeriv Lf ((c : ℂ) + v * I)‖ := by
        rw [norm_mul, norm_neg, norm_div, norm_inv, div_eq_mul_inv]
    _ ≤ x ^ (c + 1) * (c ^ 2 + v ^ 2)⁻¹ * (1 / (c - 1) + 1) := by rw [h1]; gcongr
    _ = x ^ (c + 1) * (1 / (c - 1) + 1) * (c ^ 2 + v ^ 2)⁻¹ := by ring
lemma rectBI_add_of_edge_eq {z w : ℂ} {F A B : ℂ → ℂ}
    (hA_bot : IntervalIntegrable (fun x : ℝ => A (↑x + ↑z.im * I)) volume z.re w.re)
    (hA_top : IntervalIntegrable (fun x : ℝ => A (↑x + ↑w.im * I)) volume z.re w.re)
    (hA_rgt : IntervalIntegrable (fun y : ℝ => A (↑w.re + ↑y * I)) volume z.im w.im)
    (hA_lft : IntervalIntegrable (fun y : ℝ => A (↑z.re + ↑y * I)) volume z.im w.im)
    (hB_bot : IntervalIntegrable (fun x : ℝ => B (↑x + ↑z.im * I)) volume z.re w.re)
    (hB_top : IntervalIntegrable (fun x : ℝ => B (↑x + ↑w.im * I)) volume z.re w.re)
    (hB_rgt : IntervalIntegrable (fun y : ℝ => B (↑w.re + ↑y * I)) volume z.im w.im)
    (hB_lft : IntervalIntegrable (fun y : ℝ => B (↑z.re + ↑y * I)) volume z.im w.im)
    (hbot : Set.EqOn (fun x : ℝ => F (↑x + ↑z.im * I))
      (fun x : ℝ => A (↑x + ↑z.im * I) + B (↑x + ↑z.im * I)) (Set.uIcc z.re w.re))
    (htop : Set.EqOn (fun x : ℝ => F (↑x + ↑w.im * I))
      (fun x : ℝ => A (↑x + ↑w.im * I) + B (↑x + ↑w.im * I)) (Set.uIcc z.re w.re))
    (hrgt : Set.EqOn (fun y : ℝ => F (↑w.re + ↑y * I))
      (fun y : ℝ => A (↑w.re + ↑y * I) + B (↑w.re + ↑y * I)) (Set.uIcc z.im w.im))
    (hlft : Set.EqOn (fun y : ℝ => F (↑z.re + ↑y * I))
      (fun y : ℝ => A (↑z.re + ↑y * I) + B (↑z.re + ↑y * I)) (Set.uIcc z.im w.im)) :
    rectBI z w F = rectBI z w A + rectBI z w B := by
  simp only [rectBI]
  rw [intervalIntegral.integral_congr hbot, intervalIntegral.integral_congr htop,
      intervalIntegral.integral_congr hrgt, intervalIntegral.integral_congr hlft,
      intervalIntegral.integral_add hA_bot hB_bot, intervalIntegral.integral_add hA_top hB_top,
      intervalIntegral.integral_add hA_rgt hB_rgt, intervalIntegral.integral_add hA_lft hB_lft]
  ring
set_option maxHeartbeats 2000000 in
theorem psi1_contour_shift_trivchar (q : ℕ) [NeZero q] {x : ℝ} (hx : 3 ≤ x) {T σ₀ w B₀ : ℝ}
    (hT : 2 ≤ T) (hw : 0 < w) (hσ₀w : 9 / 10 ≤ σ₀ - w) (hσ₀1 : σ₀ < 1)
    (hzfζ : ∀ ρ : ℂ, riemannZeta ρ = 0 → σ₀ - w ≤ ρ.re → ρ.re ≤ 1 → |ρ.im| ≤ T + 2 → False)
    (hedge : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ 2 → |s.im| ≤ T → (s.re = σ₀ ∨ |s.im| = T) →
      ‖logDeriv (LFunction (1 : DirichletCharacter ℂ q)) s‖ ≤ B₀) :
    ‖psi1Chi x (1 : DirichletCharacter ℂ q) - (x : ℂ) ^ 2 / 2‖ ≤ (1 / (2 * Real.pi)) *
      (2 * ((1 + 1 / Real.log x) - σ₀) * B₀ * x ^ ((1 + 1 / Real.log x) + 1) / T ^ 2
        + B₀ * x ^ (σ₀ + 1) * (Real.pi / σ₀)
        + (Real.log x + 1) * x ^ ((1 + 1 / Real.log x) + 1) * (2 / T)) := by
  classical
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hxpos : (0 : ℝ) < x := by linarith
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hxpos.ne'
  have hlogx1 : (1 : ℝ) < Real.log x := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log x := Real.log_lt_log (Real.exp_pos 1)
          (lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) hx)
  have hlogxpos : (0 : ℝ) < Real.log x := by linarith
  set c : ℝ := 1 + 1 / Real.log x with hcdef
  have hc1 : 1 < c := by
    have h : (0 : ℝ) < 1 / Real.log x := by positivity
    rw [hcdef]; linarith
  have hc2 : c < 2 := by
    have h : 1 / Real.log x < 1 := by rw [div_lt_one hlogxpos]; linarith
    rw [hcdef]; linarith
  have hcpos : (0 : ℝ) < c := by linarith
  have hc_sub : c - 1 = 1 / Real.log x := by rw [hcdef]; ring
  have hσ₀gt : (9 : ℝ) / 10 < σ₀ := by linarith
  have hσ₀pos : (0 : ℝ) < σ₀ := by linarith
  have hσ₀c : σ₀ < c := lt_trans hσ₀1 hc1
  have hTpos : (0 : ℝ) < T := by linarith
  have hB₀nn : (0 : ℝ) ≤ B₀ := by
    have hpt_re : ((σ₀ : ℂ) + (T : ℂ) * I).re = σ₀ := by simp
    have hpt_im : ((σ₀ : ℂ) + (T : ℂ) * I).im = T := by simp
    have := hedge ((σ₀ : ℂ) + (T : ℂ) * I) hpt_re.ge (by rw [hpt_re]; linarith)
      (by rw [hpt_im]; exact le_of_eq (abs_of_pos hTpos)) (Or.inl hpt_re)
    linarith [norm_nonneg (logDeriv (LFunction (1 : DirichletCharacter ℂ q))
      ((σ₀ : ℂ) + (T : ℂ) * I))]
  set Wf : ℂ → ℂ := LFunctionTrivChar₁ q with hWfdef
  have hWf_diff : Differentiable ℂ Wf := by rw [hWfdef]; exact differentiable_LFunctionTrivChar₁ q
  have hWf1 : Wf 1 ≠ 0 := by rw [hWfdef]; exact LFunctionTrivChar₁_apply_one_ne_zero q
  have hWf_eq : ∀ s : ℂ, s ≠ 1 → Wf s = (s - 1) * LFunction (1 : DirichletCharacter ℂ q) s := by
    intro s hs; rw [hWfdef, LFunctionTrivChar₁, Function.update_of_ne hs]
  have hWne_box : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ c → |s.im| ≤ T → Wf s ≠ 0 := by
    intro s hsl hsu hsi
    by_cases hs1 : s = 1
    · rw [hs1]; exact hWf1
    · rw [hWf_eq s hs1]
      refine mul_ne_zero (sub_ne_zero.mpr hs1) ?_
      by_cases h1 : 1 ≤ s.re
      · exact LFunction_ne_zero_of_one_le_re _ (Or.inr hs1) h1
      · intro h0
        have hspos : (0 : ℝ) < s.re := by linarith
        have hζ : riemannZeta s = 0 := by
          have hmul := LFunctionTrivChar_eq_mul_riemannZeta (N := q) hs1
          rw [show LFunctionTrivChar q s = LFunction (1 : DirichletCharacter ℂ q) s from rfl,
            h0] at hmul
          have hP : (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))) ≠ 0 := by
            apply Finset.prod_ne_zero_iff.mpr
            intro p hp
            have h := eulerFactor_ne_zero (1 : DirichletCharacter ℂ 1)
              (Nat.prime_of_mem_primeFactors hp) hspos
            rwa [eulerFactor_one_eq p] at h
          exact (mul_eq_zero.mp hmul.symm).resolve_left hP
        exact hzfζ s hζ (by linarith) (not_le.mp h1).le (by linarith)
  have hlogL_split : ∀ s : ℂ, s ≠ 1 → Wf s ≠ 0 →
      logDeriv (LFunction (1 : DirichletCharacter ℂ q)) s = logDeriv Wf s - 1 / (s - 1) := by
    intro s hs hWs
    have hs1 : (s : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hs
    have hloc : LFunction (1 : DirichletCharacter ℂ q) =ᶠ[𝓝 s] (fun z => Wf z / (z - 1)) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hs] with z hz
      have hz1 : z ≠ 1 := by simpa using hz
      rw [hWf_eq z hz1]; field_simp
    have hlogeq : logDeriv (LFunction (1 : DirichletCharacter ℂ q)) s
        = logDeriv (fun z => Wf z / (z - 1)) s := by
      rw [logDeriv_apply, logDeriv_apply, hloc.deriv_eq, hloc.eq_of_nhds]
    rw [hlogeq]
    have hd1 : DifferentiableAt ℂ Wf s := hWf_diff s
    have hd2 : DifferentiableAt ℂ (fun z : ℂ => z - 1) s := differentiableAt_id.sub_const 1
    rw [logDeriv_div s hWs hs1 hd1 hd2]
    congr 1
    rw [logDeriv_apply, deriv_sub_const]; simp
  have hWf_deriv_diff : Differentiable ℂ (deriv Wf) :=
    differentiableOn_univ.mp
      (hWf_diff.differentiableOn.analyticOnNhd isOpen_univ).deriv.differentiableOn
  have hGt_diff : ∀ s : ℂ, Wf s ≠ 0 → DifferentiableAt ℂ (fun z => -logDeriv Wf z) s := by
    intro s hs
    have hrw : (fun z => -logDeriv Wf z) = fun z => -(deriv Wf z / Wf z) := by
      funext z; rw [logDeriv_apply]
    rw [hrw]; exact (((hWf_deriv_diff s).div (hWf_diff s) hs)).neg
  have hkerAt : ∀ s : ℂ, s ≠ 0 → s + 1 ≠ 0 →
      DifferentiableAt ℂ (fun z => (x : ℂ) ^ (z + 1) / (z * (z + 1))) s := by
    intro s hs0 hs1
    apply DifferentiableAt.div
    · exact (differentiableAt_id.add_const 1).const_cpow (Or.inl hxC)
    · exact differentiableAt_id.mul (differentiableAt_id.add_const 1)
    · exact mul_ne_zero hs0 hs1
  have hLana_ne1 : AnalyticOnNhd ℂ (LFunction (1 : DirichletCharacter ℂ q)) {s : ℂ | s ≠ 1} := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_ne
    intro s hs
    exact (differentiableAt_LFunction _ s (Or.inl hs)).differentiableWithinAt
  have hLcont_ne1 : ContinuousOn (LFunction (1 : DirichletCharacter ℂ q)) {s : ℂ | s ≠ 1} :=
    hLana_ne1.continuousOn
  have hdLcont_ne1 :
      ContinuousOn (deriv (LFunction (1 : DirichletCharacter ℂ q))) {s : ℂ | s ≠ 1} :=
    hLana_ne1.deriv.continuousOn
  set F : ℂ → ℂ :=
    fun s => (x : ℂ) ^ (s + 1) / (s * (s + 1))
      * (-logDeriv (LFunction (1 : DirichletCharacter ℂ q)) s) with hF
  set A : ℂ → ℂ := fun s => (x : ℂ) ^ (s + 1) / (s * (s + 1)) * (-logDeriv Wf s) with hA
  set Bfun : ℂ → ℂ := fun s => (x : ℂ) ^ (s + 1) / (s * (s + 1)) / (s - (1 : ℂ)) with hBfun
  set κ : ℂ := (x : ℂ) ^ ((1 : ℂ) + 1) / ((1 : ℂ) * ((1 : ℂ) + 1)) with hκ
  have hκ_eq : κ = (x : ℂ) ^ 2 / 2 := by
    rw [hκ, show (1 : ℂ) + 1 = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; norm_num
  have hFnorm : ∀ s : ℂ, ‖F s‖
      = x ^ (s.re + 1) * ‖(s * (s + 1))⁻¹‖
        * ‖logDeriv (LFunction (1 : DirichletCharacter ℂ q)) s‖ := by
    intro s
    simp only [hF]
    rw [norm_mul, norm_neg, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hxpos, Complex.add_re,
      Complex.one_re, div_eq_mul_inv, ← norm_inv]
  have hAFB : ∀ s : ℂ, s ≠ 1 → Wf s ≠ 0 → F s = A s + Bfun s := by
    intro s hs hWs
    have hsplit := hlogL_split s hs hWs
    simp only [hF, hA, hBfun]
    rw [hsplit]; ring
  have him_ne : ∀ (a τ : ℝ), τ ≠ 0 → ((a : ℂ) + (τ : ℂ) * I) ≠ (1 : ℂ) :=
    fun a τ hτ h => hτ (by simpa using congrArg Complex.im h)
  have hre_ne : ∀ (a b : ℝ), a ≠ 1 → ((a : ℂ) + (b : ℂ) * I) ≠ (1 : ℂ) :=
    fun a b ha h => ha (by simpa using congrArg Complex.re h)
  set zc : ℂ := (σ₀ : ℂ) - (T : ℂ) * I with hzc
  set wc : ℂ := (c : ℂ) + (T : ℂ) * I with hwc
  have hzc_re : zc.re = σ₀ := by rw [hzc]; simp
  have hzc_im : zc.im = -T := by rw [hzc]; simp
  have hwc_re : wc.re = c := by rw [hwc]; simp
  have hwc_im : wc.im = T := by rw [hwc]; simp
  have hA_diff : DifferentiableOn ℂ A (closedRect zc wc) := by
    intro s hs
    rw [closedRect, hzc_re, hzc_im, hwc_re, hwc_im, mem_reProdIm] at hs
    rw [Set.uIcc_of_le hσ₀c.le] at hs
    rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at hs
    obtain ⟨hsre, hsim⟩ := hs
    simp only [Set.mem_Icc] at hsre hsim
    have hsim' : |s.im| ≤ T := by rw [abs_le]; exact ⟨hsim.1, hsim.2⟩
    have hs0 : s ≠ 0 := by intro h; rw [h, Complex.zero_re] at hsre; linarith [hsre.1, hσ₀pos]
    have hs1 : s + 1 ≠ 0 := by
      intro h; have : (s + 1).re = 0 := by rw [h]; simp
      rw [Complex.add_re, Complex.one_re] at this; linarith [hsre.1, hσ₀pos]
    have hWs : Wf s ≠ 0 := hWne_box s hsre.1 hsre.2 hsim'
    have hAs : DifferentiableAt ℂ A s := by
      rw [hA]; exact (hkerAt s hs0 hs1).mul (hGt_diff s hWs)
    exact hAs.differentiableWithinAt
  have hA0 : rectBI zc wc A = 0 := rectBI_eq_zero_of_differentiableOn hA_diff
  have hBres : rectBI zc wc Bfun = 2 * ↑Real.pi * I * κ := by
    have hres := kernel_residue (z := zc) (w := wc) (x := x) hxpos (β := (1 : ℂ))
      (by rw [hzc_re]; exact hσ₀pos)
      (by rw [hzc_re, hwc_re]; exact hσ₀c)
      (by rw [hzc_im, hwc_im]; linarith)
      ⟨show zc.re < (1 : ℂ).re by rw [hzc_re, Complex.one_re]; exact hσ₀1,
        show (1 : ℂ).re < wc.re by rw [hwc_re, Complex.one_re]; exact hc1⟩
      ⟨show zc.im < (1 : ℂ).im by rw [hzc_im, Complex.one_im]; linarith,
        show (1 : ℂ).im < wc.im by rw [hwc_im, Complex.one_im]; linarith⟩
    rw [hBfun, hκ]; exact hres
  have hedge_int : ∀ (γ : ℝ → ℂ) (a b : ℝ), Continuous γ →
      Set.MapsTo γ (Set.uIcc a b) (closedRect zc wc) →
      (∀ t ∈ Set.uIcc a b, γ t ≠ (1 : ℂ)) →
      IntervalIntegrable (fun t => A (γ t)) volume a b ∧
        IntervalIntegrable (fun t => Bfun (γ t)) volume a b := by
    intro γ a b hγ hmaps hne
    refine ⟨(hA_diff.continuousOn.comp hγ.continuousOn hmaps).intervalIntegrable, ?_⟩
    apply ContinuousOn.intervalIntegrable
    intro t ht
    have hmem := hmaps ht
    rw [closedRect, hzc_re, hzc_im, hwc_re, hwc_im, mem_reProdIm, Set.uIcc_of_le hσ₀c.le,
        Set.uIcc_of_le (by linarith : -T ≤ T)] at hmem
    obtain ⟨hre, _⟩ := hmem
    simp only [Set.mem_Icc] at hre
    have h0 : γ t ≠ 0 := by intro h; rw [h, Complex.zero_re] at hre; linarith [hre.1, hσ₀pos]
    have h1 : γ t + 1 ≠ 0 := by
      intro h; have : (γ t + 1).re = 0 := by rw [h]; simp
      rw [Complex.add_re, Complex.one_re] at this; linarith [hre.1, hσ₀pos]
    have hβ : γ t ≠ (1 : ℂ) := hne t ht
    have hBd : DifferentiableAt ℂ Bfun (γ t) := by
      rw [hBfun]
      exact (hkerAt (γ t) h0 h1).div (differentiableAt_id.sub_const _) (sub_ne_zero.mpr hβ)
    exact ((hBd.continuousAt).comp hγ.continuousAt).continuousWithinAt
  have hmaps_bot : Set.MapsTo (fun x : ℝ => (↑x + ↑zc.im * I : ℂ)) (Set.uIcc zc.re wc.re)
      (closedRect zc wc) := by
    intro u hu; rw [closedRect, mem_reProdIm]
    refine ⟨?_, ?_⟩
    · rw [show (↑u + ↑zc.im * I : ℂ).re = u by simp]; exact hu
    · rw [show (↑u + ↑zc.im * I : ℂ).im = zc.im by simp]; exact left_mem_uIcc
  have hmaps_top : Set.MapsTo (fun x : ℝ => (↑x + ↑wc.im * I : ℂ)) (Set.uIcc zc.re wc.re)
      (closedRect zc wc) := by
    intro u hu; rw [closedRect, mem_reProdIm]
    refine ⟨?_, ?_⟩
    · rw [show (↑u + ↑wc.im * I : ℂ).re = u by simp]; exact hu
    · rw [show (↑u + ↑wc.im * I : ℂ).im = wc.im by simp]; exact right_mem_uIcc
  have hmaps_rgt : Set.MapsTo (fun y : ℝ => (↑wc.re + ↑y * I : ℂ)) (Set.uIcc zc.im wc.im)
      (closedRect zc wc) := by
    intro v hv; rw [closedRect, mem_reProdIm]
    refine ⟨?_, ?_⟩
    · rw [show (↑wc.re + ↑v * I : ℂ).re = wc.re by simp]; exact right_mem_uIcc
    · rw [show (↑wc.re + ↑v * I : ℂ).im = v by simp]; exact hv
  have hmaps_lft : Set.MapsTo (fun y : ℝ => (↑zc.re + ↑y * I : ℂ)) (Set.uIcc zc.im wc.im)
      (closedRect zc wc) := by
    intro v hv; rw [closedRect, mem_reProdIm]
    refine ⟨?_, ?_⟩
    · rw [show (↑zc.re + ↑v * I : ℂ).re = zc.re by simp]; exact left_mem_uIcc
    · rw [show (↑zc.re + ↑v * I : ℂ).im = v by simp]; exact hv
  have hne_bot : ∀ t ∈ Set.uIcc zc.re wc.re, (↑t + ↑zc.im * I : ℂ) ≠ (1 : ℂ) :=
    fun t _ => him_ne t zc.im (by rw [hzc_im]; linarith)
  have hne_top : ∀ t ∈ Set.uIcc zc.re wc.re, (↑t + ↑wc.im * I : ℂ) ≠ (1 : ℂ) :=
    fun t _ => him_ne t wc.im (by rw [hwc_im]; linarith)
  have hne_rgt : ∀ t ∈ Set.uIcc zc.im wc.im, (↑wc.re + ↑t * I : ℂ) ≠ (1 : ℂ) :=
    fun t _ => hre_ne wc.re t (by rw [hwc_re]; linarith)
  have hne_lft : ∀ t ∈ Set.uIcc zc.im wc.im, (↑zc.re + ↑t * I : ℂ) ≠ (1 : ℂ) :=
    fun t _ => hre_ne zc.re t (by rw [hzc_re]; linarith)
  have hWne_edge : ∀ s : ℂ, s ∈ closedRect zc wc → s ≠ (1 : ℂ) → Wf s ≠ 0 := by
    intro s hs _
    rw [closedRect, hzc_re, hzc_im, hwc_re, hwc_im, mem_reProdIm, Set.uIcc_of_le hσ₀c.le,
        Set.uIcc_of_le (by linarith : -T ≤ T)] at hs
    obtain ⟨hre, him⟩ := hs
    simp only [Set.mem_Icc] at hre him
    exact hWne_box s hre.1 hre.2 (by rw [abs_le]; exact ⟨him.1, him.2⟩)
  have hAFB_bot : ∀ t ∈ Set.uIcc zc.re wc.re,
      F (↑t + ↑zc.im * I) = A (↑t + ↑zc.im * I) + Bfun (↑t + ↑zc.im * I) := fun t ht =>
    hAFB _ (hne_bot t ht) (hWne_edge _ (hmaps_bot ht) (hne_bot t ht))
  have hAFB_top : ∀ t ∈ Set.uIcc zc.re wc.re,
      F (↑t + ↑wc.im * I) = A (↑t + ↑wc.im * I) + Bfun (↑t + ↑wc.im * I) := fun t ht =>
    hAFB _ (hne_top t ht) (hWne_edge _ (hmaps_top ht) (hne_top t ht))
  have hAFB_rgt : ∀ t ∈ Set.uIcc zc.im wc.im,
      F (↑wc.re + ↑t * I) = A (↑wc.re + ↑t * I) + Bfun (↑wc.re + ↑t * I) := fun t ht =>
    hAFB _ (hne_rgt t ht) (hWne_edge _ (hmaps_rgt ht) (hne_rgt t ht))
  have hAFB_lft : ∀ t ∈ Set.uIcc zc.im wc.im,
      F (↑zc.re + ↑t * I) = A (↑zc.re + ↑t * I) + Bfun (↑zc.re + ↑t * I) := fun t ht =>
    hAFB _ (hne_lft t ht) (hWne_edge _ (hmaps_lft ht) (hne_lft t ht))
  obtain ⟨hA_bot, hB_bot⟩ := hedge_int _ zc.re wc.re (by fun_prop) hmaps_bot hne_bot
  obtain ⟨hA_top, hB_top⟩ := hedge_int _ zc.re wc.re (by fun_prop) hmaps_top hne_top
  obtain ⟨hA_rgt, hB_rgt⟩ := hedge_int _ zc.im wc.im (by fun_prop) hmaps_rgt hne_rgt
  obtain ⟨hA_lft, hB_lft⟩ := hedge_int _ zc.im wc.im (by fun_prop) hmaps_lft hne_lft
  have hlin : rectBI zc wc F = rectBI zc wc A + rectBI zc wc Bfun :=
    rectBI_add_of_edge_eq hA_bot hA_top hA_rgt hA_lft hB_bot hB_top hB_rgt hB_lft
      hAFB_bot hAFB_top hAFB_rgt hAFB_lft
  have hrectF : rectBI zc wc F = (2 * ↑Real.pi * I) * κ := by
    rw [hlin, hA0, hBres]; ring
  rw [rectBI, hzc_re, hzc_im, hwc_re, hwc_im] at hrectF
  set RIGHT : ℂ := ∫ v in (-T)..T, F ((c : ℂ) + v * I) with hRIGHT
  set TOPI : ℂ := ∫ u in σ₀..c, F ((u : ℂ) + (T : ℂ) * I) with hTOPI
  set BOTI : ℂ := ∫ u in σ₀..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I) with hBOTI
  set LEFT : ℂ := ∫ v in (-T)..T, F ((σ₀ : ℂ) + v * I) with hLEFT
  have hgour2 : I * (RIGHT - (2 * ↑Real.pi : ℂ) * κ) = TOPI - BOTI + I * LEFT := by
    linear_combination hrectF
  have hRnorm : ‖RIGHT - (2 * ↑Real.pi : ℂ) * κ‖ ≤ ‖TOPI‖ + ‖BOTI‖ + ‖LEFT‖ := by
    have heq : ‖RIGHT - (2 * ↑Real.pi : ℂ) * κ‖ = ‖TOPI - BOTI + I * LEFT‖ := by
      rw [← hgour2, norm_mul, Complex.norm_I, one_mul]
    rw [heq]
    calc ‖TOPI - BOTI + I * LEFT‖
        ≤ ‖TOPI - BOTI‖ + ‖I * LEFT‖ := norm_add_le _ _
      _ ≤ ‖TOPI‖ + ‖BOTI‖ + ‖LEFT‖ := by
          rw [norm_mul, Complex.norm_I, one_mul]; linarith [norm_sub_le TOPI BOTI]
  have hFint : Integrable (fun v : ℝ => F ((c : ℂ) + v * I)) := by
    simp only [hF]; exact contour_integrand_integrable_trivChar q hx1 hc1 hc2.le
  have hbridge : psi1Chi x (1 : DirichletCharacter ℂ q)
      = (1 / (2 * Real.pi)) • ∫ v : ℝ, F ((c : ℂ) + v * I) := by
    rw [psi1_eq_contour_integral (1 : DirichletCharacter ℂ q) hx1 hc1]
  have htrunc : (∫ v : ℝ, F ((c : ℂ) + v * I))
      = RIGHT + ∫ v in (Set.Ioc (-T) T)ᶜ, F ((c : ℂ) + v * I) := by
    rw [hRIGHT, intervalIntegral.integral_of_le (by linarith : (-T : ℝ) ≤ T),
      integral_add_compl measurableSet_Ioc hFint]
  set Cbnd : ℝ := x ^ (c + 1) * B₀ / T ^ 2 with hCbnd
  have hxc1pos : (0 : ℝ) < x ^ (c + 1) := by positivity
  have hCbnd_nn : (0 : ℝ) ≤ Cbnd := by rw [hCbnd]; positivity
  have hhoriz : ∀ (τ : ℝ), |τ| = T → ∀ u ∈ Set.uIoc σ₀ c, ‖F ((u : ℂ) + (τ : ℂ) * I)‖ ≤ Cbnd := by
    intro τ hτ u hu
    rw [Set.uIoc_of_le hσ₀c.le, Set.mem_Ioc] at hu
    have hsre : ((u : ℂ) + (τ : ℂ) * I).re = u := by simp
    have hsim : ((u : ℂ) + (τ : ℂ) * I).im = τ := by simp
    have hupos : (0 : ℝ) < u := by linarith [hu.1, hσ₀gt]
    have hlogb : ‖logDeriv (LFunction (1 : DirichletCharacter ℂ q)) ((u : ℂ) + (τ : ℂ) * I)‖ ≤ B₀ :=
      hedge _ (by rw [hsre]; linarith [hu.1]) (by rw [hsre]; linarith [hu.2])
        (by rw [hsim]; exact le_of_eq hτ) (Or.inr (by rw [hsim]; exact hτ))
    have hden : ‖(((u : ℂ) + (τ : ℂ) * I) * (((u : ℂ) + (τ : ℂ) * I) + 1))⁻¹‖ ≤ (u ^ 2 + τ ^ 2)⁻¹ :=
      norm_inv_denom_le hupos τ
    have hττ : τ ^ 2 = T ^ 2 := by rw [← sq_abs, hτ]
    have hxexp : x ^ (u + 1) ≤ x ^ (c + 1) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hu.2])
    have hinvle : (u ^ 2 + τ ^ 2)⁻¹ ≤ (T ^ 2)⁻¹ :=
      (inv_le_inv₀ (by positivity) (by positivity)).mpr (by linarith only [hττ, sq_nonneg u])
    rw [hFnorm, hsre]
    calc x ^ (u + 1) * ‖(((u : ℂ) + (τ : ℂ) * I) * (((u : ℂ) + (τ : ℂ) * I) + 1))⁻¹‖
            * ‖logDeriv (LFunction (1 : DirichletCharacter ℂ q)) ((u : ℂ) + (τ : ℂ) * I)‖
        ≤ x ^ (u + 1) * (u ^ 2 + τ ^ 2)⁻¹ * B₀ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hden (by positivity)) hlogb
            (norm_nonneg _) (by positivity)
      _ ≤ x ^ (c + 1) * (T ^ 2)⁻¹ * B₀ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hxexp hinvle (by positivity) (by positivity)) hB₀nn
      _ = Cbnd := by rw [hCbnd]; ring
  have hTOPb : ‖TOPI‖ ≤ (c - σ₀) * Cbnd := by
    rw [hTOPI]
    calc ‖∫ u in σ₀..c, F ((u : ℂ) + (T : ℂ) * I)‖
        ≤ Cbnd * |c - σ₀| :=
          intervalIntegral.norm_integral_le_of_norm_le_const (hhoriz T (abs_of_pos hTpos))
      _ = (c - σ₀) * Cbnd := by rw [abs_of_nonneg (by linarith)]; ring
  have hBOTb : ‖BOTI‖ ≤ (c - σ₀) * Cbnd := by
    rw [hBOTI]
    have hnegT : |(-T : ℝ)| = T := by rw [abs_neg, abs_of_pos hTpos]
    calc ‖∫ u in σ₀..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I)‖
        ≤ Cbnd * |c - σ₀| :=
          intervalIntegral.norm_integral_le_of_norm_le_const (hhoriz (-T) hnegT)
      _ = (c - σ₀) * Cbnd := by rw [abs_of_nonneg (by linarith)]; ring
  have hLEFTb : ‖LEFT‖ ≤ B₀ * x ^ (σ₀ + 1) * (Real.pi / σ₀) := by
    rw [hLEFT]
    have hg_int : Integrable (fun v : ℝ => B₀ * x ^ (σ₀ + 1) * (σ₀ ^ 2 + v ^ 2)⁻¹) :=
      (integrable_inv_c_sq_add_sq hσ₀pos).const_mul _
    have hline_left : Continuous (fun v : ℝ => (σ₀ : ℂ) + v * I) := by fun_prop
    have hmaps_ne1 : ∀ v : ℝ, ((σ₀ : ℂ) + v * I) ∈ {s : ℂ | s ≠ 1} := fun v =>
      hre_ne σ₀ v (by linarith)
    have hL_line_cont :
        Continuous (fun v : ℝ => LFunction (1 : DirichletCharacter ℂ q) ((σ₀ : ℂ) + v * I)) :=
      hLcont_ne1.comp_continuous hline_left hmaps_ne1
    have hdL_line_cont : Continuous
        (fun v : ℝ => deriv (LFunction (1 : DirichletCharacter ℂ q)) ((σ₀ : ℂ) + v * I)) :=
      hdLcont_ne1.comp_continuous hline_left hmaps_ne1
    have hFleft_ii : IntervalIntegrable (fun v : ℝ => F ((σ₀ : ℂ) + v * I)) volume (-T) T := by
      simp only [hF]
      apply ContinuousOn.intervalIntegrable
      have hLne : ∀ v ∈ Set.uIcc (-T) T,
          LFunction (1 : DirichletCharacter ℂ q) ((σ₀ : ℂ) + v * I) ≠ 0 := by
        intro v hv
        rw [Set.uIcc_of_le (by linarith : -T ≤ T), Set.mem_Icc] at hv
        have hsre : ((σ₀ : ℂ) + v * I).re = σ₀ := by simp
        have hsim : ((σ₀ : ℂ) + v * I).im = v := by simp
        have hWs := hWne_box _ hsre.ge (by rw [hsre]; linarith)
          (by rw [hsim, abs_le]; exact ⟨hv.1, hv.2⟩)
        intro h0; apply hWs
        rw [hWf_eq _ (hre_ne σ₀ v (by linarith)), h0, mul_zero]
      have hden : ∀ v ∈ Set.uIcc (-T) T,
          ((σ₀ : ℂ) + v * I) * (((σ₀ : ℂ) + v * I) + 1) ≠ 0 := by
        intro v _
        have hsre : ((σ₀ : ℂ) + v * I).re = σ₀ := by simp
        refine mul_ne_zero ?_ ?_
        · intro h; rw [h, Complex.zero_re] at hsre; linarith [hσ₀pos]
        · intro h; have : (((σ₀ : ℂ) + v * I) + 1).re = 0 := by rw [h]; simp
          rw [Complex.add_re, Complex.one_re, hsre] at this; linarith [hσ₀pos]
      apply ContinuousOn.mul
      · apply ContinuousOn.div
        · exact ((by fun_prop : Continuous fun v : ℝ => ((σ₀ : ℂ) + v * I) + 1).const_cpow
            (Or.inl hxC)).continuousOn
        · exact (by fun_prop :
            Continuous fun v : ℝ => ((σ₀ : ℂ) + v * I) * (((σ₀ : ℂ) + v * I) + 1)).continuousOn
        · exact hden
      · have hrw : (fun v : ℝ =>
            -logDeriv (LFunction (1 : DirichletCharacter ℂ q)) ((σ₀ : ℂ) + v * I))
            = fun v : ℝ =>
              -(deriv (LFunction (1 : DirichletCharacter ℂ q)) ((σ₀ : ℂ) + v * I)
                / LFunction (1 : DirichletCharacter ℂ q) ((σ₀ : ℂ) + v * I)) := by
          funext v; rw [logDeriv_apply]
        rw [hrw]
        exact ((hdL_line_cont.continuousOn.div hL_line_cont.continuousOn hLne)).neg
    have hgnn : ∀ v : ℝ, (0 : ℝ) ≤ B₀ * x ^ (σ₀ + 1) * (σ₀ ^ 2 + v ^ 2)⁻¹ :=
      fun v => mul_nonneg (mul_nonneg hB₀nn (by positivity)) (by positivity)
    have hpt : ∀ v ∈ Set.Icc (-T) T,
        ‖F ((σ₀ : ℂ) + v * I)‖ ≤ B₀ * x ^ (σ₀ + 1) * (σ₀ ^ 2 + v ^ 2)⁻¹ := by
      intro v hv
      simp only [Set.mem_Icc] at hv
      have hvT : |v| ≤ T := by rw [abs_le]; exact ⟨hv.1, hv.2⟩
      have hsre : ((σ₀ : ℂ) + v * I).re = σ₀ := by simp
      have hsim : ((σ₀ : ℂ) + v * I).im = v := by simp
      have hlogb : ‖logDeriv (LFunction (1 : DirichletCharacter ℂ q)) ((σ₀ : ℂ) + v * I)‖ ≤ B₀ :=
        hedge _ hsre.ge (by rw [hsre]; linarith) (by rw [hsim]; exact hvT) (Or.inl hsre)
      have hden : ‖(((σ₀ : ℂ) + v * I) * (((σ₀ : ℂ) + v * I) + 1))⁻¹‖ ≤ (σ₀ ^ 2 + v ^ 2)⁻¹ :=
        norm_inv_denom_le hσ₀pos v
      rw [hFnorm, hsre]
      calc x ^ (σ₀ + 1) * ‖(((σ₀ : ℂ) + v * I) * (((σ₀ : ℂ) + v * I) + 1))⁻¹‖
              * ‖logDeriv (LFunction (1 : DirichletCharacter ℂ q)) ((σ₀ : ℂ) + v * I)‖
          ≤ x ^ (σ₀ + 1) * (σ₀ ^ 2 + v ^ 2)⁻¹ * B₀ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hden (by positivity)) hlogb
              (norm_nonneg _) (by positivity)
        _ = B₀ * x ^ (σ₀ + 1) * (σ₀ ^ 2 + v ^ 2)⁻¹ := by ring
    calc ‖∫ v in (-T)..T, F ((σ₀ : ℂ) + v * I)‖
        ≤ ∫ v in (-T)..T, ‖F ((σ₀ : ℂ) + v * I)‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ ≤ ∫ v in (-T)..T, B₀ * x ^ (σ₀ + 1) * (σ₀ ^ 2 + v ^ 2)⁻¹ :=
          intervalIntegral.integral_mono_on (by linarith)
            hFleft_ii.norm hg_int.intervalIntegrable hpt
      _ ≤ ∫ v : ℝ, B₀ * x ^ (σ₀ + 1) * (σ₀ ^ 2 + v ^ 2)⁻¹ := by
          rw [intervalIntegral.integral_of_le (by linarith : (-T : ℝ) ≤ T)]
          exact setIntegral_le_integral hg_int (Filter.Eventually.of_forall hgnn)
      _ = B₀ * x ^ (σ₀ + 1) * (Real.pi / σ₀) := by
          rw [integral_const_mul, integral_inv_sq_add hσ₀pos]
  have hcompl_meas : MeasurableSet (Set.Ioc (-T) T)ᶜ := measurableSet_Ioc.compl
  have hTAILb : ‖∫ v in (Set.Ioc (-T) T)ᶜ, F ((c : ℂ) + v * I)‖
      ≤ (Real.log x + 1) * x ^ (c + 1) * (2 / T) := by
    have hFint_on : IntegrableOn (fun v : ℝ => F ((c : ℂ) + v * I)) (Set.Ioc (-T) T)ᶜ :=
      hFint.integrableOn
    have hg_int : IntegrableOn
        (fun v : ℝ => (Real.log x + 1) * x ^ (c + 1) * (c ^ 2 + v ^ 2)⁻¹) (Set.Ioc (-T) T)ᶜ :=
      ((integrable_inv_c_sq_add_sq hcpos).const_mul _).integrableOn
    calc ‖∫ v in (Set.Ioc (-T) T)ᶜ, F ((c : ℂ) + v * I)‖
        ≤ ∫ v in (Set.Ioc (-T) T)ᶜ, ‖F ((c : ℂ) + v * I)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ v in (Set.Ioc (-T) T)ᶜ, (Real.log x + 1) * x ^ (c + 1) * (c ^ 2 + v ^ 2)⁻¹ := by
          refine setIntegral_mono_on hFint_on.norm hg_int hcompl_meas ?_
          intro v _
          have hsre : ((c : ℂ) + v * I).re = c := by simp
          have hLs : LFunction (1 : DirichletCharacter ℂ q) ((c : ℂ) + v * I) ≠ 0 :=
            LFunction_ne_zero_of_one_le_re _ (Or.inr (hre_ne c v (by linarith)))
              (by rw [hsre]; linarith)
          have hlogb : ‖logDeriv (LFunction (1 : DirichletCharacter ℂ q)) ((c : ℂ) + v * I)‖
              ≤ Real.log x + 1 := by
            have hle := norm_logDeriv_le_of_re (1 : DirichletCharacter ℂ q) (s := (c : ℂ) + v * I)
              (by rw [hsre]; exact hc1) (by rw [hsre]; linarith)
            rw [hsre, hc_sub, one_div_one_div] at hle
            exact hle
          have hden : ‖(((c : ℂ) + v * I) * (((c : ℂ) + v * I) + 1))⁻¹‖ ≤ (c ^ 2 + v ^ 2)⁻¹ :=
            norm_inv_denom_le hcpos v
          rw [hFnorm, hsre]
          calc x ^ (c + 1) * ‖(((c : ℂ) + v * I) * (((c : ℂ) + v * I) + 1))⁻¹‖
                  * ‖logDeriv (LFunction (1 : DirichletCharacter ℂ q)) ((c : ℂ) + v * I)‖
              ≤ x ^ (c + 1) * (c ^ 2 + v ^ 2)⁻¹ * (Real.log x + 1) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hden (by positivity)) hlogb
                  (norm_nonneg _) (by positivity)
            _ = (Real.log x + 1) * x ^ (c + 1) * (c ^ 2 + v ^ 2)⁻¹ := by ring
      _ = (Real.log x + 1) * x ^ (c + 1) * ∫ v in (Set.Ioc (-T) T)ᶜ, (c ^ 2 + v ^ 2)⁻¹ := by
          rw [integral_const_mul]
      _ ≤ (Real.log x + 1) * x ^ (c + 1) * (2 / T) :=
          mul_le_mul_of_nonneg_left (tail_lorentzian_le hcpos hTpos) (by positivity)
  have hcombine : ‖TOPI‖ + ‖BOTI‖ + ‖LEFT‖
      ≤ 2 * (c - σ₀) * B₀ * x ^ (c + 1) / T ^ 2 + B₀ * x ^ (σ₀ + 1) * (Real.pi / σ₀) := by
    have hstep : ‖TOPI‖ + ‖BOTI‖ + ‖LEFT‖
        ≤ (c - σ₀) * Cbnd + (c - σ₀) * Cbnd + B₀ * x ^ (σ₀ + 1) * (Real.pi / σ₀) := by
      linarith [hTOPb, hBOTb, hLEFTb]
    calc ‖TOPI‖ + ‖BOTI‖ + ‖LEFT‖
        ≤ (c - σ₀) * Cbnd + (c - σ₀) * Cbnd + B₀ * x ^ (σ₀ + 1) * (Real.pi / σ₀) := hstep
      _ = 2 * (c - σ₀) * B₀ * x ^ (c + 1) / T ^ 2 + B₀ * x ^ (σ₀ + 1) * (Real.pi / σ₀) := by
          rw [hCbnd]; ring
  have hπℂ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hkappa : (1 / (2 * Real.pi) : ℝ) • ((2 * ↑Real.pi : ℂ) * κ) = κ := by
    rw [Complex.real_smul]; push_cast; field_simp
  have hcollect : psi1Chi x (1 : DirichletCharacter ℂ q) - κ
      = (1 / (2 * Real.pi)) • ((RIGHT - (2 * ↑Real.pi : ℂ) * κ)
          + ∫ v in (Set.Ioc (-T) T)ᶜ, F ((c : ℂ) + v * I)) := by
    have e1 : (1 / (2 * Real.pi) : ℝ) • ((RIGHT - (2 * ↑Real.pi : ℂ) * κ)
          + ∫ v in (Set.Ioc (-T) T)ᶜ, F ((c : ℂ) + v * I))
        = (1 / (2 * Real.pi)) • (RIGHT + ∫ v in (Set.Ioc (-T) T)ᶜ, F ((c : ℂ) + v * I))
          - (1 / (2 * Real.pi)) • ((2 * ↑Real.pi : ℂ) * κ) := by
      simp only [Complex.real_smul]; ring
    rw [e1, hkappa, ← htrunc, ← hbridge]
  rw [← hκ_eq, hcollect, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc ‖(RIGHT - (2 * ↑Real.pi : ℂ) * κ) + ∫ v in (Set.Ioc (-T) T)ᶜ, F ((c : ℂ) + v * I)‖
      ≤ ‖RIGHT - (2 * ↑Real.pi : ℂ) * κ‖
          + ‖∫ v in (Set.Ioc (-T) T)ᶜ, F ((c : ℂ) + v * I)‖ := norm_add_le _ _
    _ ≤ (2 * (c - σ₀) * B₀ * x ^ (c + 1) / T ^ 2 + B₀ * x ^ (σ₀ + 1) * (Real.pi / σ₀))
          + (Real.log x + 1) * x ^ (c + 1) * (2 / T) := by
        have h1 : ‖RIGHT - (2 * ↑Real.pi : ℂ) * κ‖
            ≤ 2 * (c - σ₀) * B₀ * x ^ (c + 1) / T ^ 2 + B₀ * x ^ (σ₀ + 1) * (Real.pi / σ₀) :=
          le_trans hRnorm hcombine
        linarith [h1, hTAILb]
    _ = 2 * (c - σ₀) * B₀ * x ^ (c + 1) / T ^ 2 + B₀ * x ^ (σ₀ + 1) * (Real.pi / σ₀)
          + (Real.log x + 1) * x ^ (c + 1) * (2 / T) := by ring
set_option maxHeartbeats 800000 in
theorem psi1_contour_shift_trivchar_full (q : ℕ) [NeZero q] {x : ℝ} (hx : 3 ≤ x) {T σ₀ w : ℝ}
    (hT : 2 ≤ T) (hw : 0 < w) (hσ₀w : 9 / 10 ≤ σ₀ - w) (hσ₀1 : σ₀ < 1) (hσ₀w1 : σ₀ + w ≤ 1)
    (hzfζ : ∀ ρ : ℂ, riemannZeta ρ = 0 → σ₀ - w ≤ ρ.re → ρ.re ≤ 1 → |ρ.im| ≤ T + 2 → False) :
    ‖psi1Chi x (1 : DirichletCharacter ℂ q) - (x : ℂ) ^ 2 / 2‖ ≤ (1 / (2 * Real.pi)) *
      (2 * ((1 + 1 / Real.log x) - σ₀)
          * (120 * Real.log (4 * M0zeta T)
             + Real.log (4 * M0zeta T) / Real.log (7 / 6) / w + 2 * Real.log (q : ℝ) + 1 / w)
          * x ^ ((1 + 1 / Real.log x) + 1) / T ^ 2
        + (120 * Real.log (4 * M0zeta T)
             + Real.log (4 * M0zeta T) / Real.log (7 / 6) / w + 2 * Real.log (q : ℝ) + 1 / w)
          * x ^ (σ₀ + 1) * (Real.pi / σ₀)
        + (Real.log x + 1) * x ^ ((1 + 1 / Real.log x) + 1) * (2 / T)) := by
  have hTpos : (0 : ℝ) < T := by linarith
  have hσ₀gt : (9 : ℝ) / 10 < σ₀ := by linarith
  have hσ₀pos : (0 : ℝ) < σ₀ := by linarith
  have hwsmall : w < 1 / 10 := by linarith
  set P : ℂ → ℂ := fun z => ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-z)) with hPdef
  refine psi1_contour_shift_trivchar q hx hT hw hσ₀w hσ₀1 hzfζ
    (B₀ := 120 * Real.log (4 * M0zeta T)
      + Real.log (4 * M0zeta T) / Real.log (7 / 6) / w + 2 * Real.log (q : ℝ) + 1 / w) ?_
  intro s hsl hsu hsi hor
  have hs1 : s ≠ 1 := by
    rcases hor with hre | him
    · intro h; rw [h, Complex.one_re] at hre; linarith
    · intro h; rw [h] at him; simp only [Complex.one_im, abs_zero] at him; linarith
  have hspos : (0 : ℝ) < s.re := by linarith
  have hs90 : (9 : ℝ) / 10 ≤ s.re := by linarith
  have hζ0 : riemannZeta s ≠ 0 := by
    by_cases h1 : 1 ≤ s.re
    · exact riemannZeta_ne_zero_of_one_le_re h1
    · intro hz; exact hzfζ s hz (by linarith) (not_le.mp h1).le (by linarith)
  have hZcs : Zc s ≠ 0 := by
    rw [Zc_eq_of_ne hs1]; exact mul_ne_zero (sub_ne_zero.mpr hs1) hζ0
  have hP0 : P s ≠ 0 := by
    rw [hPdef]; apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have h := eulerFactor_ne_zero (1 : DirichletCharacter ℂ 1)
      (Nat.prime_of_mem_primeFactors hp) hspos
    rwa [eulerFactor_one_eq p] at h
  have hPdiff : DifferentiableAt ℂ P s := by
    rw [hPdef]
    exact DifferentiableAt.fun_finsetProd (fun p hp => by
      have h := differentiableAt_eulerFactor (1 : DirichletCharacter ℂ 1)
        (Nat.prime_of_mem_primeFactors hp) s
      rwa [eulerFactor_one_eq p] at h)
  have hζdiff : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs1
  have hLmul : logDeriv (LFunction (1 : DirichletCharacter ℂ q)) s
      = logDeriv P s + logDeriv riemannZeta s := by
    have hEq : LFunction (1 : DirichletCharacter ℂ q) =ᶠ[𝓝 s] fun z => P z * riemannZeta z := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hs1] with z hz
      rw [hPdef]; exact LFunctionTrivChar_eq_mul_riemannZeta (by simpa using hz)
    have hcong : logDeriv (LFunction (1 : DirichletCharacter ℂ q)) s
        = logDeriv (fun z => P z * riemannZeta z) s := by
      simp only [logDeriv_apply, hEq.deriv_eq, hEq.eq_of_nhds]
    rw [hcong, logDeriv_mul s hP0 hζ0 hPdiff hζdiff]
  have hdecomp : logDeriv (LFunction (1 : DirichletCharacter ℂ q)) s
      = logDeriv Zc s + logDeriv P s - 1 / (s - 1) := by
    rw [hLmul, logDeriv_zeta_eq hs1 hζ0]; ring
  have hdist : ∀ ρ : ℂ, Zc ρ = 0 → ρ ∈ Metric.ball (2 + (s.im : ℂ) * I) (3 / 2) → w ≤ ‖s - ρ‖ := by
    intro ρ hρ0 hρball
    have hρ1 : ρ ≠ 1 := fun h => by rw [h, Zc_one] at hρ0; exact one_ne_zero hρ0
    have hζρ : riemannZeta ρ = 0 := by
      rw [Zc_eq_of_ne hρ1] at hρ0
      exact (mul_eq_zero.mp hρ0).resolve_left (sub_ne_zero.mpr hρ1)
    have hρre1 : ρ.re < 1 := by
      by_contra hc; exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hc) hζρ
    have hρim : |ρ.im| ≤ T + 2 := by
      have himdist : |ρ.im - s.im| ≤ 3 / 2 := by
        have h := Complex.abs_im_le_norm (ρ - (2 + (s.im : ℂ) * I))
        have hival : (ρ - (2 + (s.im : ℂ) * I)).im = ρ.im - s.im := by simp
        rw [hival] at h
        have hb : ‖ρ - (2 + (s.im : ℂ) * I)‖ < 3 / 2 := by rw [← dist_eq_norm]; exact hρball
        linarith
      have hh1 := abs_le.mp himdist
      have hh2 := abs_le.mp hsi
      rw [abs_le]; constructor <;> linarith
    have hρre2 : ρ.re ≤ σ₀ - w := by
      by_contra hc
      exact hzfζ ρ hζρ (le_of_lt (not_le.mp hc)) hρre1.le hρim
    have hre := Complex.abs_re_le_norm (s - ρ)
    rw [Complex.sub_re] at hre
    calc w ≤ s.re - ρ.re := by linarith
      _ = |s.re - ρ.re| := (abs_of_nonneg (by linarith)).symm
      _ ≤ ‖s - ρ‖ := hre
  have hZcbound : ‖logDeriv Zc s‖
      ≤ 120 * Real.log (4 * M0zeta T) + Real.log (4 * M0zeta T) / Real.log (7 / 6) / w :=
    norm_logDeriv_Zc_le_of_ball_dist hw hs90 hsu hsi hZcs hdist
  have hPbound : ‖logDeriv P s‖ ≤ 2 * Real.log (q : ℝ) := by
    rw [hPdef]; exact norm_logDeriv_eulerCorr_trivChar_le q hs90
  have hs1norm : w ≤ ‖s - 1‖ := by
    rcases hor with hre | him
    · have h := Complex.abs_re_le_norm (s - 1)
      rw [Complex.sub_re, Complex.one_re, hre] at h
      rw [show |σ₀ - 1| = 1 - σ₀ from by rw [abs_of_nonpos (by linarith)]; ring] at h
      linarith
    · have h := Complex.abs_im_le_norm (s - 1)
      rw [Complex.sub_im, Complex.one_im, sub_zero, him] at h
      linarith
  have hpolebound : ‖(1 : ℂ) / (s - 1)‖ ≤ 1 / w := by
    rw [norm_div, norm_one]; exact one_div_le_one_div_of_le hw hs1norm
  calc ‖logDeriv (LFunction (1 : DirichletCharacter ℂ q)) s‖
      = ‖logDeriv Zc s + logDeriv P s - 1 / (s - 1)‖ := by rw [hdecomp]
    _ ≤ ‖logDeriv Zc s‖ + ‖logDeriv P s‖ + ‖(1 : ℂ) / (s - 1)‖ := by
        calc ‖logDeriv Zc s + logDeriv P s - 1 / (s - 1)‖
            ≤ ‖logDeriv Zc s + logDeriv P s‖ + ‖(1 : ℂ) / (s - 1)‖ := norm_sub_le _ _
          _ ≤ ‖logDeriv Zc s‖ + ‖logDeriv P s‖ + ‖(1 : ℂ) / (s - 1)‖ := by
              linarith [norm_add_le (logDeriv Zc s) (logDeriv P s)]
    _ ≤ 120 * Real.log (4 * M0zeta T) + Real.log (4 * M0zeta T) / Real.log (7 / 6) / w
          + 2 * Real.log (q : ℝ) + 1 / w := by linarith [hZcbound, hPbound, hpolebound]
end Salt.SW
end

-- Salt.SW.ShiftVariants
section
open Complex DirichletCharacter ArithmeticFunction Filter Set Metric MeromorphicOn Function
  MeasureTheory
open scoped Topology
namespace Salt.SW
lemma norm_logDeriv_le_of_ball_dist {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)
    (hχ : χ.IsPrimitive) (hf : 2 ≤ f) {T σ₀ w : ℝ}
    (hw : 0 < w) (hσ₀w : 9 / 10 ≤ σ₀ - w)
    {s : ℂ} (hslb : σ₀ ≤ s.re) (hsub : s.re ≤ 2) (hsim : |s.im| ≤ T)
    (hLs : LFunction χ s ≠ 0)
    (hdist : ∀ ρ : ℂ, LFunction χ ρ = 0 →
      ρ ∈ Metric.ball (2 + (s.im : ℂ) * I) (3 / 2) → w ≤ ‖s - ρ‖) :
    ‖logDeriv (LFunction χ) s‖
      ≤ 120 * Real.log (4 * (5 * (4 + T) * Real.sqrt f * (1 + Real.log f)))
        + (Real.log (4 * (5 * (4 + T) * Real.sqrt f * (1 + Real.log f))) / Real.log (7 / 6))
          / w := by
  classical
  have hχ1 : χ ≠ 1 := ne_one_of_isPrimitive χ hχ hf
  set c₀ : ℂ := 2 + (s.im : ℂ) * I with hc₀
  set M₀ : ℝ := 5 * (4 + |s.im|) * Real.sqrt f * (1 + Real.log f) with hM₀
  set M₀T : ℝ := 5 * (4 + T) * Real.sqrt f * (1 + Real.log f) with hM₀T
  have hlogf : (0 : ℝ) ≤ Real.log f := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ f))
  have hsqrtf : (1 : ℝ) ≤ Real.sqrt f := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ f))
  have hsqrtfnn : (0 : ℝ) ≤ Real.sqrt f := by linarith
  have hM₀1 : 1 ≤ M₀ := by
    have ha : (4 : ℝ) ≤ 4 + |s.im| := by linarith [abs_nonneg s.im]
    have hp1nn : (0 : ℝ) ≤ 5 * (4 + |s.im|) := by linarith
    have p2 : (20 : ℝ) ≤ 5 * (4 + |s.im|) * Real.sqrt f := by
      linarith only [ha, mul_nonneg hp1nn (by linarith [hsqrtf] : (0 : ℝ) ≤ Real.sqrt f - 1)]
    have hp2nn : (0 : ℝ) ≤ 5 * (4 + |s.im|) * Real.sqrt f := by linarith
    have p3 : (20 : ℝ) ≤ 5 * (4 + |s.im|) * Real.sqrt f * (1 + Real.log f) := by
      linarith only [p2, mul_nonneg hp2nn (by linarith [hlogf] : (0 : ℝ) ≤ (1 + Real.log f) - 1)]
    rw [hM₀]; linarith [p3]
  have hM₀TgeM₀ : M₀ ≤ M₀T := by
    rw [hM₀, hM₀T]
    have : |s.im| ≤ T := hsim
    gcongr
  have hM₀T1 : 1 ≤ M₀T := le_trans hM₀1 hM₀TgeM₀
  have hlog4M₀pos : 0 < Real.log (4 * M₀) := Real.log_pos (by linarith)
  have hlog4M₀Tpos : 0 < Real.log (4 * M₀T) := Real.log_pos (by linarith)
  have hlog4mono : Real.log (4 * M₀) ≤ Real.log (4 * M₀T) :=
    Real.log_le_log (by linarith) (by linarith)
  obtain ⟨Z, m, h, hZmem, hana_h, hne_h, hEqOn, hident, hnum⟩ :=
    LFunction_norm_logDeriv_sub_sum' χ hχ hf s.im
  have hsc : ‖s - c₀‖ ≤ 23 / 20 := by
    have hre : (s - c₀).re = s.re - 2 := by rw [hc₀]; simp
    have him : (s - c₀).im = 0 := by rw [hc₀]; simp
    have hnorm : ‖s - c₀‖ = |s.re - 2| := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, hre, him, show (0 : ℝ) ^ 2 = 0 by ring, add_zero,
        Real.sqrt_sq_eq_abs]
    rw [hnorm, abs_of_nonpos (by linarith : s.re - 2 ≤ 0)]
    have : (9 : ℝ) / 10 ≤ σ₀ := by linarith [hw]
    linarith
  have hana_univ : AnalyticOnNhd ℂ (LFunction χ) univ :=
    (differentiable_LFunction hχ1).differentiableOn.analyticOnNhd isOpen_univ
  have hana32 : AnalyticOnNhd ℂ (LFunction χ) (ball c₀ (3 / 2)) := hana_univ.mono (subset_univ _)
  have hana_cb : AnalyticOnNhd ℂ (LFunction χ) (closedBall c₀ (3 / 2)) :=
    hana_univ.mono (subset_univ _)
  have hloc : ∀ ρ ∈ Z, (divisor (LFunction χ) (ball c₀ (3 / 2))) ρ = (m ρ : ℤ) := by
    intro ρ hρ
    have hρball := (hZmem ρ hρ).1
    have horder : analyticOrderAt (LFunction χ) ρ = (m ρ : ℕ∞) :=
      analyticOrderAt_eq_of_factorization hana_h hne_h hEqOn hρ hρball
    rw [hana32.divisor_apply hρball, horder]; simp
  have hsupp : (Function.support (fun u => divisor (LFunction χ) (ball c₀ (3 / 2)) u)) ⊆ ↑Z := by
    intro ρ hρ
    rw [Function.mem_support] at hρ
    have hρball : ρ ∈ ball c₀ (3 / 2) := by
      by_contra hn
      exact hρ (Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hn)
    have hρ0 : LFunction χ ρ = 0 := by
      by_contra hne0
      apply hρ
      rw [hana32.divisor_apply hρball, (hana32 ρ hρball).analyticOrderAt_eq_zero.mpr hne0]; simp
    exact (mem_zeros_of_factorization hne_h hEqOn hρball hρ0).1
  have hcount : (∑ ρ ∈ Z, (m ρ : ℝ)) ≤ Real.log (4 * M₀) / Real.log (7 / 6) := by
    have e1 : (∑ ρ ∈ Z, (m ρ : ℤ)) = ∑ ρ ∈ Z, divisor (LFunction χ) (ball c₀ (3 / 2)) ρ := by
      apply Finset.sum_congr rfl; intro ρ hρ; rw [hloc ρ hρ]
    have e2 : (∑ ρ ∈ Z, divisor (LFunction χ) (ball c₀ (3 / 2)) ρ)
        = ∑ᶠ u, divisor (LFunction χ) (ball c₀ (3 / 2)) u :=
      (finsum_eq_finsetSum_of_support_subset _ hsupp).symm
    have hdle : ∀ u : ℂ, divisor (LFunction χ) (ball c₀ (3 / 2)) u
        ≤ divisor (LFunction χ) (closedBall c₀ (3 / 2)) u := by
      intro u
      by_cases hu : u ∈ ball c₀ (3 / 2)
      · exact le_of_eq
          (by rw [hana32.divisor_apply hu, hana_cb.divisor_apply (ball_subset_closedBall hu)])
      · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
        exact hana_cb.divisor_nonneg u
    have hfin_ball :
        (Function.support (fun u => divisor (LFunction χ) (ball c₀ (3 / 2)) u)).Finite :=
      divisor_ball_support_finite hana_cb.meromorphicOn
    have hfin_cb :
        (Function.support (fun u => divisor (LFunction χ) (closedBall c₀ (3 / 2)) u)).Finite :=
      (divisor (LFunction χ) (closedBall c₀ (3 / 2))).finiteSupport (isCompact_closedBall _ _)
    have hmono : ∑ᶠ u, divisor (LFunction χ) (ball c₀ (3 / 2)) u
        ≤ ∑ᶠ u, divisor (LFunction χ) (closedBall c₀ (3 / 2)) u :=
      finsum_le_finsum' hfin_ball hfin_cb hdle
    have hsphere := LFunction_growth_sphere χ hχ hf s.im
    have hcountJ := LFunction_zero_count_le χ hχ1 s.im (r := 3 / 2) (R := 7 / 4) (M := M₀)
      (by norm_num) (by norm_num) hM₀1 hsphere
    calc (∑ ρ ∈ Z, (m ρ : ℝ))
        = ((∑ ρ ∈ Z, (m ρ : ℤ) : ℤ) : ℝ) := by push_cast; ring
      _ = ((∑ᶠ u, divisor (LFunction χ) (ball c₀ (3 / 2)) u : ℤ) : ℝ) := by rw [e1, e2]
      _ ≤ ((∑ᶠ u, divisor (LFunction χ) (closedBall c₀ (3 / 2)) u : ℤ) : ℝ) := by
          exact_mod_cast hmono
      _ ≤ Real.log (4 * M₀) / Real.log (7 / 4 / (3 / 2)) := hcountJ
      _ = Real.log (4 * M₀) / Real.log (7 / 6) := by
          rw [show (7 : ℝ) / 4 / (3 / 2) = 7 / 6 by norm_num]
  have hdist' : ∀ ρ ∈ Z, w ≤ ‖s - ρ‖ :=
    fun ρ hρ => hdist ρ (hZmem ρ hρ).2 (hZmem ρ hρ).1
  have hnumbound := hnum s hsc hLs
  have hSumNorm : ‖∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖ ≤ (∑ ρ ∈ Z, (m ρ : ℝ)) / w := by
    calc ‖∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖
        ≤ ∑ ρ ∈ Z, ‖(m ρ : ℂ) / (s - ρ)‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ Z, (m ρ : ℝ) / w := by
          apply Finset.sum_le_sum; intro ρ hρ
          rw [norm_div, Complex.norm_natCast]
          have hd := hdist' ρ hρ
          have hdpos : 0 < ‖s - ρ‖ := lt_of_lt_of_le hw hd
          rw [div_le_div_iff₀ hdpos hw]
          nlinarith only [hd, (Nat.cast_nonneg _ : 0 ≤ ↑(m ρ))]
      _ = (∑ ρ ∈ Z, (m ρ : ℝ)) / w := by rw [Finset.sum_div]
  have hsplit : ‖logDeriv (LFunction χ) s‖
      ≤ ‖logDeriv (LFunction χ) s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖
        + ‖∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖ := by
    calc ‖logDeriv (LFunction χ) s‖
        = ‖(logDeriv (LFunction χ) s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ))
            + ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  have h76 : 0 < Real.log (7 / 6) := Real.log_pos (by norm_num)
  have hcount' : (∑ ρ ∈ Z, (m ρ : ℝ)) / w ≤ (Real.log (4 * M₀T) / Real.log (7 / 6)) / w := by
    rw [div_le_div_iff_of_pos_right hw]
    apply le_trans hcount
    rw [div_le_div_iff_of_pos_right h76]
    exact hlog4mono
  have hnum' : ‖logDeriv (LFunction χ) s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖
      ≤ 120 * Real.log (4 * M₀T) := by
    calc ‖logDeriv (LFunction χ) s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖
        ≤ 120 * Real.log (4 * M₀) := hnumbound
      _ ≤ 120 * Real.log (4 * M₀T) := by linarith [hlog4mono]
  calc ‖logDeriv (LFunction χ) s‖
      ≤ 120 * Real.log (4 * M₀T) + (∑ ρ ∈ Z, (m ρ : ℝ)) / w := by
        linarith [hsplit, hnum', hSumNorm]
    _ ≤ 120 * Real.log (4 * M₀T) + (Real.log (4 * M₀T) / Real.log (7 / 6)) / w := by
        linarith [hcount']
lemma rectBI_sub_of_edge_eq {z w : ℂ} {F A B : ℂ → ℂ}
    (hA_bot : IntervalIntegrable (fun x : ℝ => A (↑x + ↑z.im * I)) volume z.re w.re)
    (hA_top : IntervalIntegrable (fun x : ℝ => A (↑x + ↑w.im * I)) volume z.re w.re)
    (hA_rgt : IntervalIntegrable (fun y : ℝ => A (↑w.re + ↑y * I)) volume z.im w.im)
    (hA_lft : IntervalIntegrable (fun y : ℝ => A (↑z.re + ↑y * I)) volume z.im w.im)
    (hB_bot : IntervalIntegrable (fun x : ℝ => B (↑x + ↑z.im * I)) volume z.re w.re)
    (hB_top : IntervalIntegrable (fun x : ℝ => B (↑x + ↑w.im * I)) volume z.re w.re)
    (hB_rgt : IntervalIntegrable (fun y : ℝ => B (↑w.re + ↑y * I)) volume z.im w.im)
    (hB_lft : IntervalIntegrable (fun y : ℝ => B (↑z.re + ↑y * I)) volume z.im w.im)
    (hbot : Set.EqOn (fun x : ℝ => F (↑x + ↑z.im * I))
      (fun x : ℝ => A (↑x + ↑z.im * I) - B (↑x + ↑z.im * I)) (Set.uIcc z.re w.re))
    (htop : Set.EqOn (fun x : ℝ => F (↑x + ↑w.im * I))
      (fun x : ℝ => A (↑x + ↑w.im * I) - B (↑x + ↑w.im * I)) (Set.uIcc z.re w.re))
    (hrgt : Set.EqOn (fun y : ℝ => F (↑w.re + ↑y * I))
      (fun y : ℝ => A (↑w.re + ↑y * I) - B (↑w.re + ↑y * I)) (Set.uIcc z.im w.im))
    (hlft : Set.EqOn (fun y : ℝ => F (↑z.re + ↑y * I))
      (fun y : ℝ => A (↑z.re + ↑y * I) - B (↑z.re + ↑y * I)) (Set.uIcc z.im w.im)) :
    rectBI z w F = rectBI z w A - rectBI z w B := by
  simp only [rectBI]
  rw [intervalIntegral.integral_congr hbot, intervalIntegral.integral_congr htop,
      intervalIntegral.integral_congr hrgt, intervalIntegral.integral_congr hlft,
      intervalIntegral.integral_sub hA_bot hB_bot, intervalIntegral.integral_sub hA_top hB_top,
      intervalIntegral.integral_sub hA_rgt hB_rgt, intervalIntegral.integral_sub hA_lft hB_lft]
  ring
set_option maxHeartbeats 1600000 in
theorem psi1_contour_shift_exceptional {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)
    (hχ : χ.IsPrimitive) (hf : 2 ≤ f) {x : ℝ} (hx : 3 ≤ x) {T σ₀ w β₁ : ℝ}
    (hT : 2 ≤ T) (hw : 0 < w) (hσ₀w : 9 / 10 ≤ σ₀ - w) (hσ₀1 : σ₀ < 1)
    (hβsep : σ₀ + w ≤ β₁) (hβ1 : β₁ < 1)
    (hβ_simple : analyticOrderAt (LFunction χ) (β₁ : ℂ) = 1)
    (hzf : ∀ ρ : ℂ, LFunction χ ρ = 0 → σ₀ - w ≤ ρ.re → ρ.re ≤ 1 → |ρ.im| ≤ T + 2 →
      ρ = (β₁ : ℂ)) :
    ‖psi1Chi x χ + (x : ℂ) ^ ((β₁ : ℂ) + 1) / ((β₁ : ℂ) * ((β₁ : ℂ) + 1))‖ ≤ (1 / (2 * Real.pi)) *
      (2 * ((1 + 1 / Real.log x) - σ₀)
          * (120 * Real.log (4 * (5 * (4 + T) * Real.sqrt f * (1 + Real.log f)))
             + Real.log (4 * (5 * (4 + T) * Real.sqrt f * (1 + Real.log f))) / Real.log (7 / 6) / w)
          * x ^ ((1 + 1 / Real.log x) + 1) / T ^ 2
        + (120 * Real.log (4 * (5 * (4 + T) * Real.sqrt f * (1 + Real.log f)))
             + Real.log (4 * (5 * (4 + T) * Real.sqrt f * (1 + Real.log f))) / Real.log (7 / 6) / w)
          * x ^ (σ₀ + 1) * (Real.pi / σ₀)
        + (Real.log x + 1) * x ^ ((1 + 1 / Real.log x) + 1) * (2 / T)) := by
  classical
  have hχ1 : χ ≠ 1 := ne_one_of_isPrimitive χ hχ hf
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hxpos : (0 : ℝ) < x := by linarith
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hxpos.ne'
  have hlogx1 : (1 : ℝ) < Real.log x := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log x := Real.log_lt_log (Real.exp_pos 1)
          (lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) hx)
  have hlogxpos : (0 : ℝ) < Real.log x := by linarith
  set c : ℝ := 1 + 1 / Real.log x with hcdef
  have hc1 : 1 < c := by
    have h : (0 : ℝ) < 1 / Real.log x := by positivity
    rw [hcdef]; linarith
  have hc2 : c < 2 := by
    have h : 1 / Real.log x < 1 := by rw [div_lt_one hlogxpos]; linarith
    rw [hcdef]; linarith
  have hcpos : (0 : ℝ) < c := by linarith
  have hc_sub : c - 1 = 1 / Real.log x := by rw [hcdef]; ring
  have hσ₀gt : (9 : ℝ) / 10 < σ₀ := by linarith
  have hσ₀pos : (0 : ℝ) < σ₀ := by linarith
  have hσ₀c : σ₀ < c := lt_trans hσ₀1 hc1
  set L4 : ℝ := Real.log (4 * (5 * (4 + T) * Real.sqrt f * (1 + Real.log f))) with hL4
  set B : ℝ := 120 * L4 + L4 / Real.log (7 / 6) / w with hBdef
  have hlogf : (0 : ℝ) ≤ Real.log f := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ f))
  have hsqrtf1 : (1 : ℝ) ≤ Real.sqrt f := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ f))
  have hM₀T1 : (1 : ℝ) ≤ 5 * (4 + T) * Real.sqrt f * (1 + Real.log f) := by
    have hp1 : (30 : ℝ) ≤ 5 * (4 + T) := by linarith
    have hp2 : (30 : ℝ) ≤ 5 * (4 + T) * Real.sqrt f := by
      calc (30 : ℝ) = 30 * 1 := by ring
        _ ≤ 5 * (4 + T) * Real.sqrt f := mul_le_mul hp1 hsqrtf1 (by norm_num) (by linarith)
    calc (1 : ℝ) ≤ 30 * 1 := by norm_num
      _ ≤ 5 * (4 + T) * Real.sqrt f * (1 + Real.log f) :=
          mul_le_mul hp2 (by linarith) (by norm_num) (by linarith)
  have hL4nn : (0 : ℝ) ≤ L4 := by rw [hL4]; exact Real.log_nonneg (by nlinarith [hM₀T1])
  have h76 : (0 : ℝ) < Real.log (7 / 6) := Real.log_pos (by norm_num)
  have hBnn : (0 : ℝ) ≤ B := by rw [hBdef]; positivity
  have hwT : w ≤ T := by linarith
  have hTpos : (0 : ℝ) < T := by linarith
  have hana_β : AnalyticAt ℂ (LFunction χ) (β₁ : ℂ) :=
    ((differentiable_LFunction hχ1).differentiableOn.analyticOnNhd isOpen_univ) _ (mem_univ _)
  obtain ⟨hfac, hfac_ana, hfac_ne, hfac_eq⟩ :=
    (hana_β.analyticOrderAt_eq_natCast (n := 1)).mp (by exact_mod_cast hβ_simple)
  set G : ℂ → ℂ := fun s => -logDeriv (LFunction χ) s + 1 / (s - (β₁ : ℂ)) with hG
  set Gtrue : ℂ → ℂ := Function.update G (β₁ : ℂ) (-logDeriv hfac (β₁ : ℂ)) with hGtrue
  have hGtrue_β : DifferentiableAt ℂ Gtrue (β₁ : ℂ) := by
    have hh_diff : DifferentiableAt ℂ (fun s => -logDeriv hfac s) (β₁ : ℂ) := by
      simp only [logDeriv_apply]
      exact ((hfac_ana.deriv.differentiableAt).div hfac_ana.differentiableAt hfac_ne).neg
    have hpunct : ∀ᶠ z in 𝓝 (β₁ : ℂ), z ≠ (β₁ : ℂ) → G z = -logDeriv hfac z := by
      obtain ⟨U, hU_eq, hU_open, hβU⟩ := _root_.eventually_nhds_iff.mp hfac_eq
      have hh_ne_nhds : ∀ᶠ z in 𝓝 (β₁ : ℂ), hfac z ≠ 0 :=
        hfac_ana.continuousAt.eventually_ne hfac_ne
      obtain ⟨V, hV_ne, hV_open, hβV⟩ := _root_.eventually_nhds_iff.mp hh_ne_nhds
      obtain ⟨W, hW_ana, hW_open, hβW⟩ :=
        _root_.eventually_nhds_iff.mp hfac_ana.eventually_analyticAt
      refine _root_.eventually_nhds_iff.mpr
        ⟨U ∩ V ∩ W, ?_, (hU_open.inter hV_open).inter hW_open, ⟨⟨hβU, hβV⟩, hβW⟩⟩
      intro z hz hzβ
      have hz_ne : hfac z ≠ 0 := hV_ne z hz.1.2
      have hz_diff : DifferentiableAt ℂ hfac z := (hW_ana z hz.2).differentiableAt
      have hzβ' : z - (β₁ : ℂ) ≠ 0 := sub_ne_zero.mpr hzβ
      have hlocal : LFunction χ =ᶠ[𝓝 z] (fun w => (w - (β₁ : ℂ)) * hfac w) := by
        filter_upwards [((hU_open.inter hV_open).inter hW_open).mem_nhds hz] with w hw
        have := hU_eq w hw.1.1; rw [this, pow_one, smul_eq_mul]
      have hlogL : logDeriv (LFunction χ) z = logDeriv (fun w => (w - (β₁ : ℂ)) * hfac w) z := by
        rw [logDeriv_apply, logDeriv_apply, hlocal.deriv_eq, hlocal.eq_of_nhds]
      have hd1 : DifferentiableAt ℂ (fun w : ℂ => w - (β₁ : ℂ)) z := differentiableAt_id.sub_const _
      have hmul : logDeriv (fun w => (w - (β₁ : ℂ)) * hfac w) z
          = logDeriv (fun w : ℂ => w - (β₁ : ℂ)) z + logDeriv hfac z :=
        logDeriv_mul z hzβ' hz_ne hd1 hz_diff
      have hlin : logDeriv (fun w : ℂ => w - (β₁ : ℂ)) z = 1 / (z - (β₁ : ℂ)) := by
        rw [logDeriv_apply, deriv_sub_const]; simp
      rw [hG]; simp only; rw [hlogL, hmul, hlin]; ring
    have hev : Gtrue =ᶠ[𝓝 (β₁ : ℂ)] (fun s => -logDeriv hfac s) := by
      filter_upwards [hpunct] with z hz
      by_cases hzβ : z = (β₁ : ℂ)
      · rw [hzβ, hGtrue, Function.update_self]
      · rw [hGtrue, Function.update_of_ne hzβ]; exact hz hzβ
    exact hh_diff.congr_of_eventuallyEq hev
  have hLne_box_exc : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ c → |s.im| ≤ T → s ≠ (β₁ : ℂ) →
      LFunction χ s ≠ 0 := by
    intro s hsl hsu hsi hsβ
    by_cases h1 : 1 ≤ s.re
    · exact LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) h1
    · intro hs0; exact hsβ (hzf s hs0 (by linarith) (not_le.mp h1).le (by linarith))
  have hana_univ : AnalyticOnNhd ℂ (LFunction χ) univ :=
    (differentiable_LFunction hχ1).differentiableOn.analyticOnNhd isOpen_univ
  have hdL_diff : Differentiable ℂ (deriv (LFunction χ)) :=
    differentiableOn_univ.mp hana_univ.deriv.differentiableOn
  have hlogD_diff : ∀ s : ℂ, LFunction χ s ≠ 0 →
      DifferentiableAt ℂ (fun z => -logDeriv (LFunction χ) z) s := by
    intro s hs
    have hrw : (fun z => -logDeriv (LFunction χ) z)
        = fun z => -(deriv (LFunction χ) z / LFunction χ z) := by
      funext z; rw [logDeriv_apply]
    rw [hrw]
    exact (((hdL_diff s).div ((differentiable_LFunction hχ1) s) hs)).neg
  have hkerAt : ∀ s : ℂ, s ≠ 0 → s + 1 ≠ 0 →
      DifferentiableAt ℂ (fun z => (x : ℂ) ^ (z + 1) / (z * (z + 1))) s := by
    intro s hs0 hs1
    apply DifferentiableAt.div
    · exact (differentiableAt_id.add_const 1).const_cpow (Or.inl hxC)
    · exact differentiableAt_id.mul (differentiableAt_id.add_const 1)
    · exact mul_ne_zero hs0 hs1
  have hGtrue_diff : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ c → |s.im| ≤ T →
      DifferentiableAt ℂ Gtrue s := by
    intro s hsl hsu hsi
    by_cases hsβ : s = (β₁ : ℂ)
    · rw [hsβ]; exact hGtrue_β
    · have hGeq : Gtrue =ᶠ[𝓝 s] G := by
        filter_upwards [compl_singleton_mem_nhds hsβ] with z hz
        rw [hGtrue, Function.update_of_ne (show z ≠ (β₁ : ℂ) from by simpa using hz)]
      have hLs : LFunction χ s ≠ 0 := hLne_box_exc s hsl hsu hsi hsβ
      have hGd : DifferentiableAt ℂ G s := by
        rw [hG]
        exact (hlogD_diff s hLs).add
          ((differentiableAt_const 1).div (differentiableAt_id.sub_const _) (sub_ne_zero.mpr hsβ))
      exact hGd.congr_of_eventuallyEq hGeq
  set F : ℂ → ℂ := fun s => (x : ℂ) ^ (s + 1) / (s * (s + 1)) * (-logDeriv (LFunction χ) s) with hF
  set A : ℂ → ℂ := fun s => (x : ℂ) ^ (s + 1) / (s * (s + 1)) * Gtrue s with hA
  set Bfun : ℂ → ℂ := fun s => (x : ℂ) ^ (s + 1) / (s * (s + 1)) / (s - (β₁ : ℂ)) with hBfun
  set κ : ℂ := (x : ℂ) ^ ((β₁ : ℂ) + 1) / ((β₁ : ℂ) * ((β₁ : ℂ) + 1)) with hκ
  have hFnorm : ∀ s : ℂ, ‖F s‖
      = x ^ (s.re + 1) * ‖(s * (s + 1))⁻¹‖ * ‖logDeriv (LFunction χ) s‖ := by
    intro s
    simp only [hF]
    rw [norm_mul, norm_neg, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hxpos, Complex.add_re,
      Complex.one_re, div_eq_mul_inv, ← norm_inv]
  have hAFB : ∀ s : ℂ, s ≠ (β₁ : ℂ) → F s = A s - Bfun s := by
    intro s hsβ
    have hGt : Gtrue s = -logDeriv (LFunction χ) s + 1 / (s - (β₁ : ℂ)) := by
      rw [hGtrue, Function.update_of_ne hsβ, hG]
    simp only [hF, hA, hBfun]
    rw [hGt]; ring
  have him_ne : ∀ (a τ : ℝ), τ ≠ 0 → ((a : ℂ) + (τ : ℂ) * I) ≠ (β₁ : ℂ) :=
    fun a τ hτ h => hτ (by simpa using congrArg Complex.im h)
  have hre_ne : ∀ (a b : ℝ), a ≠ β₁ → ((a : ℂ) + (b : ℂ) * I) ≠ (β₁ : ℂ) :=
    fun a b ha h => ha (by simpa using congrArg Complex.re h)
  set zc : ℂ := (σ₀ : ℂ) - (T : ℂ) * I with hzc
  set wc : ℂ := (c : ℂ) + (T : ℂ) * I with hwc
  have hzc_re : zc.re = σ₀ := by rw [hzc]; simp
  have hzc_im : zc.im = -T := by rw [hzc]; simp
  have hwc_re : wc.re = c := by rw [hwc]; simp
  have hwc_im : wc.im = T := by rw [hwc]; simp
  have hA_diff : DifferentiableOn ℂ A (closedRect zc wc) := by
    intro s hs
    rw [closedRect, hzc_re, hzc_im, hwc_re, hwc_im, mem_reProdIm] at hs
    rw [Set.uIcc_of_le hσ₀c.le] at hs
    rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at hs
    obtain ⟨hsre, hsim⟩ := hs
    simp only [Set.mem_Icc] at hsre hsim
    have hsim' : |s.im| ≤ T := by rw [abs_le]; exact ⟨hsim.1, hsim.2⟩
    have hs0 : s ≠ 0 := by intro h; rw [h, Complex.zero_re] at hsre; linarith [hsre.1, hσ₀pos]
    have hs1 : s + 1 ≠ 0 := by
      intro h; have : (s + 1).re = 0 := by rw [h]; simp
      rw [Complex.add_re, Complex.one_re] at this; linarith [hsre.1, hσ₀pos]
    have hAs : DifferentiableAt ℂ A s := by
      rw [hA]; exact (hkerAt s hs0 hs1).mul (hGtrue_diff s hsre.1 hsre.2 hsim')
    exact hAs.differentiableWithinAt
  have hA0 : rectBI zc wc A = 0 := rectBI_eq_zero_of_differentiableOn hA_diff
  have hBres : rectBI zc wc Bfun = 2 * ↑Real.pi * I * κ := by
    have hres := kernel_residue (z := zc) (w := wc) (x := x) hxpos (β := (β₁ : ℂ))
      (by rw [hzc_re]; exact hσ₀pos)
      (by rw [hzc_re, hwc_re]; exact hσ₀c)
      (by rw [hzc_im, hwc_im]; linarith)
      ⟨show zc.re < (β₁ : ℂ).re by rw [hzc_re, Complex.ofReal_re]; linarith,
        show (β₁ : ℂ).re < wc.re by rw [hwc_re, Complex.ofReal_re]; linarith⟩
      ⟨show zc.im < (β₁ : ℂ).im by rw [hzc_im, Complex.ofReal_im]; linarith,
        show (β₁ : ℂ).im < wc.im by rw [hwc_im, Complex.ofReal_im]; linarith⟩
    rw [hBfun, hκ]; exact hres
  have hedge_int : ∀ (γ : ℝ → ℂ) (a b : ℝ), Continuous γ →
      Set.MapsTo γ (Set.uIcc a b) (closedRect zc wc) →
      (∀ t ∈ Set.uIcc a b, γ t ≠ (β₁ : ℂ)) →
      IntervalIntegrable (fun t => A (γ t)) volume a b ∧
        IntervalIntegrable (fun t => Bfun (γ t)) volume a b := by
    intro γ a b hγ hmaps hne
    refine ⟨(hA_diff.continuousOn.comp hγ.continuousOn hmaps).intervalIntegrable, ?_⟩
    apply ContinuousOn.intervalIntegrable
    intro t ht
    have hmem := hmaps ht
    rw [closedRect, hzc_re, hzc_im, hwc_re, hwc_im, mem_reProdIm, Set.uIcc_of_le hσ₀c.le,
        Set.uIcc_of_le (by linarith : -T ≤ T)] at hmem
    obtain ⟨hre, _⟩ := hmem
    simp only [Set.mem_Icc] at hre
    have h0 : γ t ≠ 0 := by intro h; rw [h, Complex.zero_re] at hre; linarith [hre.1, hσ₀pos]
    have h1 : γ t + 1 ≠ 0 := by
      intro h; have : (γ t + 1).re = 0 := by rw [h]; simp
      rw [Complex.add_re, Complex.one_re] at this; linarith [hre.1, hσ₀pos]
    have hβ : γ t ≠ (β₁ : ℂ) := hne t ht
    have hBd : DifferentiableAt ℂ Bfun (γ t) := by
      rw [hBfun]
      exact (hkerAt (γ t) h0 h1).div (differentiableAt_id.sub_const _) (sub_ne_zero.mpr hβ)
    exact ((hBd.continuousAt).comp hγ.continuousAt).continuousWithinAt
  have hmaps_bot : Set.MapsTo (fun x : ℝ => (↑x + ↑zc.im * I : ℂ)) (Set.uIcc zc.re wc.re)
      (closedRect zc wc) := by
    intro u hu
    rw [closedRect, mem_reProdIm]
    refine ⟨?_, ?_⟩
    · rw [show (↑u + ↑zc.im * I : ℂ).re = u by simp]; exact hu
    · rw [show (↑u + ↑zc.im * I : ℂ).im = zc.im by simp]; exact left_mem_uIcc
  have hmaps_top : Set.MapsTo (fun x : ℝ => (↑x + ↑wc.im * I : ℂ)) (Set.uIcc zc.re wc.re)
      (closedRect zc wc) := by
    intro u hu
    rw [closedRect, mem_reProdIm]
    refine ⟨?_, ?_⟩
    · rw [show (↑u + ↑wc.im * I : ℂ).re = u by simp]; exact hu
    · rw [show (↑u + ↑wc.im * I : ℂ).im = wc.im by simp]; exact right_mem_uIcc
  have hmaps_rgt : Set.MapsTo (fun y : ℝ => (↑wc.re + ↑y * I : ℂ)) (Set.uIcc zc.im wc.im)
      (closedRect zc wc) := by
    intro v hv
    rw [closedRect, mem_reProdIm]
    refine ⟨?_, ?_⟩
    · rw [show (↑wc.re + ↑v * I : ℂ).re = wc.re by simp]; exact right_mem_uIcc
    · rw [show (↑wc.re + ↑v * I : ℂ).im = v by simp]; exact hv
  have hmaps_lft : Set.MapsTo (fun y : ℝ => (↑zc.re + ↑y * I : ℂ)) (Set.uIcc zc.im wc.im)
      (closedRect zc wc) := by
    intro v hv
    rw [closedRect, mem_reProdIm]
    refine ⟨?_, ?_⟩
    · rw [show (↑zc.re + ↑v * I : ℂ).re = zc.re by simp]; exact left_mem_uIcc
    · rw [show (↑zc.re + ↑v * I : ℂ).im = v by simp]; exact hv
  have hne_bot : ∀ t ∈ Set.uIcc zc.re wc.re, (↑t + ↑zc.im * I : ℂ) ≠ (β₁ : ℂ) :=
    fun t _ => him_ne t zc.im (by rw [hzc_im]; linarith)
  have hne_top : ∀ t ∈ Set.uIcc zc.re wc.re, (↑t + ↑wc.im * I : ℂ) ≠ (β₁ : ℂ) :=
    fun t _ => him_ne t wc.im (by rw [hwc_im]; linarith)
  have hne_rgt : ∀ t ∈ Set.uIcc zc.im wc.im, (↑wc.re + ↑t * I : ℂ) ≠ (β₁ : ℂ) :=
    fun t _ => hre_ne wc.re t (by rw [hwc_re]; linarith)
  have hne_lft : ∀ t ∈ Set.uIcc zc.im wc.im, (↑zc.re + ↑t * I : ℂ) ≠ (β₁ : ℂ) :=
    fun t _ => hre_ne zc.re t (by rw [hzc_re]; linarith)
  obtain ⟨hA_bot, hB_bot⟩ :=
    hedge_int _ zc.re wc.re (by fun_prop) hmaps_bot hne_bot
  obtain ⟨hA_top, hB_top⟩ :=
    hedge_int _ zc.re wc.re (by fun_prop) hmaps_top hne_top
  obtain ⟨hA_rgt, hB_rgt⟩ :=
    hedge_int _ zc.im wc.im (by fun_prop) hmaps_rgt hne_rgt
  obtain ⟨hA_lft, hB_lft⟩ :=
    hedge_int _ zc.im wc.im (by fun_prop) hmaps_lft hne_lft
  have hlin : rectBI zc wc F = rectBI zc wc A - rectBI zc wc Bfun :=
    rectBI_sub_of_edge_eq hA_bot hA_top hA_rgt hA_lft hB_bot hB_top hB_rgt hB_lft
      (fun t ht => hAFB _ (hne_bot t ht)) (fun t ht => hAFB _ (hne_top t ht))
      (fun t ht => hAFB _ (hne_rgt t ht)) (fun t ht => hAFB _ (hne_lft t ht))
  have hrectF : rectBI zc wc F = -(2 * ↑Real.pi * I) * κ := by
    rw [hlin, hA0, hBres]; ring
  rw [rectBI, hzc_re, hzc_im, hwc_re, hwc_im] at hrectF
  set RIGHT : ℂ := ∫ v in (-T)..T, F ((c : ℂ) + v * I) with hRIGHT
  set TOPI : ℂ := ∫ u in σ₀..c, F ((u : ℂ) + (T : ℂ) * I) with hTOPI
  set BOTI : ℂ := ∫ u in σ₀..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I) with hBOTI
  set LEFT : ℂ := ∫ v in (-T)..T, F ((σ₀ : ℂ) + v * I) with hLEFT
  have hgour2 : I * (RIGHT + (2 * ↑Real.pi : ℂ) * κ) = TOPI - BOTI + I * LEFT := by
    linear_combination hrectF
  have hRnorm : ‖RIGHT + (2 * ↑Real.pi : ℂ) * κ‖ ≤ ‖TOPI‖ + ‖BOTI‖ + ‖LEFT‖ := by
    have heq : ‖RIGHT + (2 * ↑Real.pi : ℂ) * κ‖ = ‖TOPI - BOTI + I * LEFT‖ := by
      rw [← hgour2, norm_mul, Complex.norm_I, one_mul]
    rw [heq]
    calc ‖TOPI - BOTI + I * LEFT‖
        ≤ ‖TOPI - BOTI‖ + ‖I * LEFT‖ := norm_add_le _ _
      _ ≤ ‖TOPI‖ + ‖BOTI‖ + ‖LEFT‖ := by
          rw [norm_mul, Complex.norm_I, one_mul]; linarith [norm_sub_le TOPI BOTI]
  have hFint : Integrable (fun v : ℝ => F ((c : ℂ) + v * I)) := by
    simp only [hF]; exact contour_integrand_integrable χ hχ1 hx1 hc1 hc2.le
  have hbridge : psi1Chi x χ = (1 / (2 * Real.pi)) • ∫ v : ℝ, F ((c : ℂ) + v * I) := by
    rw [psi1_eq_contour_integral χ hx1 hc1]
  have htrunc : (∫ v : ℝ, F ((c : ℂ) + v * I))
      = RIGHT + ∫ v in (Set.Ioc (-T) T)ᶜ, F ((c : ℂ) + v * I) := by
    rw [hRIGHT, intervalIntegral.integral_of_le (by linarith : (-T : ℝ) ≤ T),
      integral_add_compl measurableSet_Ioc hFint]
  have hdist_edge : ∀ (s : ℂ), (s.re = σ₀ ∨ |s.im| = T) → σ₀ ≤ s.re → |s.im| ≤ T →
      ∀ ρ : ℂ, LFunction χ ρ = 0 → ρ ∈ Metric.ball (2 + (s.im : ℂ) * I) (3 / 2) →
        w ≤ ‖s - ρ‖ := by
    intro s hedge hsl hsi ρ hρ0 hρball
    have hρre1 : ρ.re < 1 := by
      by_contra hc; exact LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) (not_lt.mp hc) hρ0
    have hρim : |ρ.im| ≤ T + 2 := by
      have himdist : |ρ.im - s.im| ≤ 3 / 2 := by
        have h := Complex.abs_im_le_norm (ρ - (2 + (s.im : ℂ) * I))
        have hival : (ρ - (2 + (s.im : ℂ) * I)).im = ρ.im - s.im := by simp
        rw [hival] at h
        have hb : ‖ρ - (2 + (s.im : ℂ) * I)‖ < 3 / 2 := by rw [← dist_eq_norm]; exact hρball
        linarith
      have hh1 := abs_le.mp himdist
      have hh2 := abs_le.mp hsi
      rw [abs_le]; constructor <;> linarith
    by_cases hρβ : ρ = (β₁ : ℂ)
    · subst hρβ
      rcases hedge with hre | him
      · have h := Complex.abs_re_le_norm (s - (β₁ : ℂ))
        rw [Complex.sub_re, hre, Complex.ofReal_re] at h
        have hb : |σ₀ - β₁| = β₁ - σ₀ := by rw [abs_of_nonpos (by linarith)]; ring
        rw [hb] at h; linarith
      · have h := Complex.abs_im_le_norm (s - (β₁ : ℂ))
        rw [Complex.sub_im, Complex.ofReal_im, sub_zero, him] at h
        linarith
    · have hρre2 : ρ.re ≤ σ₀ - w := by
        by_contra hc
        exact hρβ (hzf ρ hρ0 (le_of_lt (not_le.mp hc)) hρre1.le hρim)
      have hre := Complex.abs_re_le_norm (s - ρ)
      rw [Complex.sub_re] at hre
      calc w ≤ s.re - ρ.re := by linarith
        _ = |s.re - ρ.re| := (abs_of_nonneg (by linarith)).symm
        _ ≤ ‖s - ρ‖ := hre
  set Cbnd : ℝ := x ^ (c + 1) * B / T ^ 2 with hCbnd
  have hxc1pos : (0 : ℝ) < x ^ (c + 1) := by positivity
  have hCbnd_nn : (0 : ℝ) ≤ Cbnd := by rw [hCbnd]; positivity
  have hhoriz : ∀ (τ : ℝ), |τ| = T → ∀ u ∈ Set.uIoc σ₀ c, ‖F ((u : ℂ) + (τ : ℂ) * I)‖ ≤ Cbnd := by
    intro τ hτ u hu
    rw [Set.uIoc_of_le hσ₀c.le, Set.mem_Ioc] at hu
    have hsre : ((u : ℂ) + (τ : ℂ) * I).re = u := by simp
    have hsim : ((u : ℂ) + (τ : ℂ) * I).im = τ := by simp
    have hupos : (0 : ℝ) < u := by linarith [hu.1, hσ₀gt]
    have hτ0 : τ ≠ 0 := by intro h; rw [h, abs_zero] at hτ; linarith
    have hsβ : ((u : ℂ) + (τ : ℂ) * I) ≠ (β₁ : ℂ) := him_ne u τ hτ0
    have hLs : LFunction χ ((u : ℂ) + (τ : ℂ) * I) ≠ 0 :=
      hLne_box_exc _ (by rw [hsre]; linarith [hu.1]) (by rw [hsre]; linarith [hu.2])
        (by rw [hsim]; exact le_of_eq hτ) hsβ
    have hlogb : ‖logDeriv (LFunction χ) ((u : ℂ) + (τ : ℂ) * I)‖ ≤ B := by
      rw [hBdef, hL4]
      exact norm_logDeriv_le_of_ball_dist χ hχ hf hw hσ₀w
        (by rw [hsre]; linarith [hu.1]) (by rw [hsre]; linarith [hu.2])
        (by rw [hsim]; exact le_of_eq hτ) hLs
        (hdist_edge _ (Or.inr (by rw [hsim]; exact hτ)) (by rw [hsre]; linarith [hu.1])
          (by rw [hsim]; exact le_of_eq hτ))
    have hden : ‖(((u : ℂ) + (τ : ℂ) * I) * (((u : ℂ) + (τ : ℂ) * I) + 1))⁻¹‖ ≤ (u ^ 2 + τ ^ 2)⁻¹ :=
      norm_inv_denom_le hupos τ
    have hττ : τ ^ 2 = T ^ 2 := by rw [← sq_abs, hτ]
    have hxexp : x ^ (u + 1) ≤ x ^ (c + 1) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hu.2])
    have hinvle : (u ^ 2 + τ ^ 2)⁻¹ ≤ (T ^ 2)⁻¹ :=
      (inv_le_inv₀ (by positivity) (by positivity)).mpr (by linarith only [hττ, sq_nonneg u])
    rw [hFnorm, hsre]
    calc x ^ (u + 1) * ‖(((u : ℂ) + (τ : ℂ) * I) * (((u : ℂ) + (τ : ℂ) * I) + 1))⁻¹‖
            * ‖logDeriv (LFunction χ) ((u : ℂ) + (τ : ℂ) * I)‖
        ≤ x ^ (u + 1) * (u ^ 2 + τ ^ 2)⁻¹ * B :=
          mul_le_mul (mul_le_mul_of_nonneg_left hden (by positivity)) hlogb
            (norm_nonneg _) (by positivity)
      _ ≤ x ^ (c + 1) * (T ^ 2)⁻¹ * B :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hxexp hinvle (by positivity) (by positivity)) hBnn
      _ = Cbnd := by rw [hCbnd]; ring
  have hTOPb : ‖TOPI‖ ≤ (c - σ₀) * Cbnd := by
    rw [hTOPI]
    calc ‖∫ u in σ₀..c, F ((u : ℂ) + (T : ℂ) * I)‖
        ≤ Cbnd * |c - σ₀| :=
          intervalIntegral.norm_integral_le_of_norm_le_const (hhoriz T (abs_of_pos hTpos))
      _ = (c - σ₀) * Cbnd := by rw [abs_of_nonneg (by linarith)]; ring
  have hBOTb : ‖BOTI‖ ≤ (c - σ₀) * Cbnd := by
    rw [hBOTI]
    have hnegT : |(-T : ℝ)| = T := by rw [abs_neg, abs_of_pos hTpos]
    calc ‖∫ u in σ₀..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I)‖
        ≤ Cbnd * |c - σ₀| :=
          intervalIntegral.norm_integral_le_of_norm_le_const (hhoriz (-T) hnegT)
      _ = (c - σ₀) * Cbnd := by rw [abs_of_nonneg (by linarith)]; ring
  have hLEFTb : ‖LEFT‖ ≤ B * x ^ (σ₀ + 1) * (Real.pi / σ₀) := by
    rw [hLEFT]
    have hg_int : Integrable (fun v : ℝ => B * x ^ (σ₀ + 1) * (σ₀ ^ 2 + v ^ 2)⁻¹) :=
      (integrable_inv_c_sq_add_sq hσ₀pos).const_mul _
    have hFleft_ii : IntervalIntegrable (fun v : ℝ => F ((σ₀ : ℂ) + v * I)) volume (-T) T := by
      simp only [hF]
      apply ContinuousOn.intervalIntegrable
      have hLcont : Continuous (LFunction χ) := (differentiable_LFunction hχ1).continuous
      have hdLcont : Continuous (deriv (LFunction χ)) := hdL_diff.continuous
      have hline : Continuous (fun v : ℝ => (σ₀ : ℂ) + v * I) := by fun_prop
      have hLne : ∀ v ∈ Set.uIcc (-T) T, LFunction χ ((σ₀ : ℂ) + v * I) ≠ 0 := by
        intro v hv
        rw [Set.uIcc_of_le (by linarith : -T ≤ T), Set.mem_Icc] at hv
        have hsre : ((σ₀ : ℂ) + v * I).re = σ₀ := by simp
        have hsim : ((σ₀ : ℂ) + v * I).im = v := by simp
        exact hLne_box_exc _ hsre.ge (by rw [hsre]; linarith)
          (by rw [hsim, abs_le]; exact ⟨hv.1, hv.2⟩) (hre_ne σ₀ v (by linarith))
      have hden : ∀ v ∈ Set.uIcc (-T) T,
          ((σ₀ : ℂ) + v * I) * (((σ₀ : ℂ) + v * I) + 1) ≠ 0 := by
        intro v _
        have hsre : ((σ₀ : ℂ) + v * I).re = σ₀ := by simp
        refine mul_ne_zero ?_ ?_
        · intro h; rw [h, Complex.zero_re] at hsre; linarith [hσ₀pos]
        · intro h; have : (((σ₀ : ℂ) + v * I) + 1).re = 0 := by rw [h]; simp
          rw [Complex.add_re, Complex.one_re, hsre] at this; linarith [hσ₀pos]
      apply ContinuousOn.mul
      · apply ContinuousOn.div
        · exact ((by fun_prop : Continuous fun v : ℝ => ((σ₀ : ℂ) + v * I) + 1).const_cpow
            (Or.inl hxC)).continuousOn
        · exact (by fun_prop :
            Continuous fun v : ℝ => ((σ₀ : ℂ) + v * I) * (((σ₀ : ℂ) + v * I) + 1)).continuousOn
        · exact hden
      · have hrw : (fun v : ℝ => -logDeriv (LFunction χ) ((σ₀ : ℂ) + v * I))
            = fun v : ℝ =>
              -(deriv (LFunction χ) ((σ₀ : ℂ) + v * I) / LFunction χ ((σ₀ : ℂ) + v * I)) := by
          funext v; rw [logDeriv_apply]
        rw [hrw]
        exact (((hdLcont.comp hline).continuousOn.div (hLcont.comp hline).continuousOn hLne)).neg
    have hgnn : ∀ v : ℝ, (0 : ℝ) ≤ B * x ^ (σ₀ + 1) * (σ₀ ^ 2 + v ^ 2)⁻¹ :=
      fun v => mul_nonneg (mul_nonneg hBnn (by positivity)) (by positivity)
    have hpt : ∀ v ∈ Set.Icc (-T) T,
        ‖F ((σ₀ : ℂ) + v * I)‖ ≤ B * x ^ (σ₀ + 1) * (σ₀ ^ 2 + v ^ 2)⁻¹ := by
      intro v hv
      simp only [Set.mem_Icc] at hv
      have hvT : |v| ≤ T := by rw [abs_le]; exact ⟨hv.1, hv.2⟩
      have hsre : ((σ₀ : ℂ) + v * I).re = σ₀ := by simp
      have hsim : ((σ₀ : ℂ) + v * I).im = v := by simp
      have hsβ : ((σ₀ : ℂ) + v * I) ≠ (β₁ : ℂ) := hre_ne σ₀ v (by linarith)
      have hLs : LFunction χ ((σ₀ : ℂ) + v * I) ≠ 0 :=
        hLne_box_exc _ hsre.ge (by rw [hsre]; linarith) (by rw [hsim]; exact hvT) hsβ
      have hlogb : ‖logDeriv (LFunction χ) ((σ₀ : ℂ) + v * I)‖ ≤ B := by
        rw [hBdef, hL4]
        exact norm_logDeriv_le_of_ball_dist χ hχ hf hw hσ₀w hsre.ge (by rw [hsre]; linarith)
          (by rw [hsim]; exact hvT) hLs
          (hdist_edge _ (Or.inl hsre) hsre.ge (by rw [hsim]; exact hvT))
      have hden : ‖(((σ₀ : ℂ) + v * I) * (((σ₀ : ℂ) + v * I) + 1))⁻¹‖ ≤ (σ₀ ^ 2 + v ^ 2)⁻¹ :=
        norm_inv_denom_le hσ₀pos v
      rw [hFnorm, hsre]
      calc x ^ (σ₀ + 1) * ‖(((σ₀ : ℂ) + v * I) * (((σ₀ : ℂ) + v * I) + 1))⁻¹‖
              * ‖logDeriv (LFunction χ) ((σ₀ : ℂ) + v * I)‖
          ≤ x ^ (σ₀ + 1) * (σ₀ ^ 2 + v ^ 2)⁻¹ * B :=
            mul_le_mul (mul_le_mul_of_nonneg_left hden (by positivity)) hlogb
              (norm_nonneg _) (by positivity)
        _ = B * x ^ (σ₀ + 1) * (σ₀ ^ 2 + v ^ 2)⁻¹ := by ring
    calc ‖∫ v in (-T)..T, F ((σ₀ : ℂ) + v * I)‖
        ≤ ∫ v in (-T)..T, ‖F ((σ₀ : ℂ) + v * I)‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ ≤ ∫ v in (-T)..T, B * x ^ (σ₀ + 1) * (σ₀ ^ 2 + v ^ 2)⁻¹ :=
          intervalIntegral.integral_mono_on (by linarith)
            hFleft_ii.norm hg_int.intervalIntegrable hpt
      _ ≤ ∫ v : ℝ, B * x ^ (σ₀ + 1) * (σ₀ ^ 2 + v ^ 2)⁻¹ := by
          rw [intervalIntegral.integral_of_le (by linarith : (-T : ℝ) ≤ T)]
          exact setIntegral_le_integral hg_int (Filter.Eventually.of_forall hgnn)
      _ = B * x ^ (σ₀ + 1) * (Real.pi / σ₀) := by
          rw [integral_const_mul, integral_inv_sq_add hσ₀pos]
  have hcompl_meas : MeasurableSet (Set.Ioc (-T) T)ᶜ := measurableSet_Ioc.compl
  have hTAILb : ‖∫ v in (Set.Ioc (-T) T)ᶜ, F ((c : ℂ) + v * I)‖
      ≤ (Real.log x + 1) * x ^ (c + 1) * (2 / T) := by
    have hFint_on : IntegrableOn (fun v : ℝ => F ((c : ℂ) + v * I)) (Set.Ioc (-T) T)ᶜ :=
      hFint.integrableOn
    have hg_int : IntegrableOn
        (fun v : ℝ => (Real.log x + 1) * x ^ (c + 1) * (c ^ 2 + v ^ 2)⁻¹) (Set.Ioc (-T) T)ᶜ :=
      ((integrable_inv_c_sq_add_sq hcpos).const_mul _).integrableOn
    calc ‖∫ v in (Set.Ioc (-T) T)ᶜ, F ((c : ℂ) + v * I)‖
        ≤ ∫ v in (Set.Ioc (-T) T)ᶜ, ‖F ((c : ℂ) + v * I)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ v in (Set.Ioc (-T) T)ᶜ, (Real.log x + 1) * x ^ (c + 1) * (c ^ 2 + v ^ 2)⁻¹ := by
          refine setIntegral_mono_on hFint_on.norm hg_int hcompl_meas ?_
          intro v _
          have hsre : ((c : ℂ) + v * I).re = c := by simp
          have hLs : LFunction χ ((c : ℂ) + v * I) ≠ 0 :=
            LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) (by rw [hsre]; linarith)
          have hlogb : ‖logDeriv (LFunction χ) ((c : ℂ) + v * I)‖ ≤ Real.log x + 1 := by
            have hle := norm_logDeriv_le_of_re χ (s := (c : ℂ) + v * I)
              (by rw [hsre]; exact hc1) (by rw [hsre]; linarith)
            rw [hsre, hc_sub, one_div_one_div] at hle
            exact hle
          have hden : ‖(((c : ℂ) + v * I) * (((c : ℂ) + v * I) + 1))⁻¹‖ ≤ (c ^ 2 + v ^ 2)⁻¹ :=
            norm_inv_denom_le hcpos v
          rw [hFnorm, hsre]
          calc x ^ (c + 1) * ‖(((c : ℂ) + v * I) * (((c : ℂ) + v * I) + 1))⁻¹‖
                  * ‖logDeriv (LFunction χ) ((c : ℂ) + v * I)‖
              ≤ x ^ (c + 1) * (c ^ 2 + v ^ 2)⁻¹ * (Real.log x + 1) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hden (by positivity)) hlogb
                  (norm_nonneg _) (by positivity)
            _ = (Real.log x + 1) * x ^ (c + 1) * (c ^ 2 + v ^ 2)⁻¹ := by ring
      _ = (Real.log x + 1) * x ^ (c + 1) * ∫ v in (Set.Ioc (-T) T)ᶜ, (c ^ 2 + v ^ 2)⁻¹ := by
          rw [integral_const_mul]
      _ ≤ (Real.log x + 1) * x ^ (c + 1) * (2 / T) :=
          mul_le_mul_of_nonneg_left (tail_lorentzian_le hcpos hTpos)
            (by positivity)
  have hcombine : ‖TOPI‖ + ‖BOTI‖ + ‖LEFT‖
      ≤ 2 * (c - σ₀) * B * x ^ (c + 1) / T ^ 2 + B * x ^ (σ₀ + 1) * (Real.pi / σ₀) := by
    have hstep : ‖TOPI‖ + ‖BOTI‖ + ‖LEFT‖
        ≤ (c - σ₀) * Cbnd + (c - σ₀) * Cbnd + B * x ^ (σ₀ + 1) * (Real.pi / σ₀) := by
      linarith [hTOPb, hBOTb, hLEFTb]
    calc ‖TOPI‖ + ‖BOTI‖ + ‖LEFT‖
        ≤ (c - σ₀) * Cbnd + (c - σ₀) * Cbnd + B * x ^ (σ₀ + 1) * (Real.pi / σ₀) := hstep
      _ = 2 * (c - σ₀) * B * x ^ (c + 1) / T ^ 2 + B * x ^ (σ₀ + 1) * (Real.pi / σ₀) := by
          rw [hCbnd]; ring
  have hπℂ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hkappa : (1 / (2 * Real.pi) : ℝ) • ((2 * ↑Real.pi : ℂ) * κ) = κ := by
    rw [Complex.real_smul]; push_cast; field_simp
  have hcollect : psi1Chi x χ + κ
      = (1 / (2 * Real.pi)) • ((RIGHT + (2 * ↑Real.pi : ℂ) * κ)
          + ∫ v in (Set.Ioc (-T) T)ᶜ, F ((c : ℂ) + v * I)) := by
    have e1 : (1 / (2 * Real.pi) : ℝ) • ((RIGHT + (2 * ↑Real.pi : ℂ) * κ)
          + ∫ v in (Set.Ioc (-T) T)ᶜ, F ((c : ℂ) + v * I))
        = (1 / (2 * Real.pi)) • (RIGHT + ∫ v in (Set.Ioc (-T) T)ᶜ, F ((c : ℂ) + v * I))
          + (1 / (2 * Real.pi)) • ((2 * ↑Real.pi : ℂ) * κ) := by
      simp only [Complex.real_smul]; ring
    rw [e1, hkappa, ← htrunc, ← hbridge]
  rw [hcollect, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc ‖(RIGHT + (2 * ↑Real.pi : ℂ) * κ) + ∫ v in (Set.Ioc (-T) T)ᶜ, F ((c : ℂ) + v * I)‖
      ≤ ‖RIGHT + (2 * ↑Real.pi : ℂ) * κ‖
          + ‖∫ v in (Set.Ioc (-T) T)ᶜ, F ((c : ℂ) + v * I)‖ := norm_add_le _ _
    _ ≤ (2 * (c - σ₀) * B * x ^ (c + 1) / T ^ 2 + B * x ^ (σ₀ + 1) * (Real.pi / σ₀))
          + (Real.log x + 1) * x ^ (c + 1) * (2 / T) := by
        have h1 : ‖RIGHT + (2 * ↑Real.pi : ℂ) * κ‖
            ≤ 2 * (c - σ₀) * B * x ^ (c + 1) / T ^ 2 + B * x ^ (σ₀ + 1) * (Real.pi / σ₀) :=
          le_trans hRnorm hcombine
        linarith [h1, hTAILb]
    _ = 2 * (c - σ₀) * B * x ^ (c + 1) / T ^ 2 + B * x ^ (σ₀ + 1) * (Real.pi / σ₀)
          + (Real.log x + 1) * x ^ (c + 1) * (2 / T) := by ring
end Salt.SW
end

-- Salt.SW.CharDispatch
section
open Complex DirichletCharacter Filter
open scoped Topology
namespace Salt.SW
theorem sq_le_C_exp (β : ℝ) (hβ : 0 < β) (s : ℝ) (hs : 1 ≤ s) :
    s ^ 2 ≤ 27 / β ^ 3 * Real.exp (β * s) := by
  have hs0 : 0 ≤ s := by linarith
  have hstep : (1 + β * s / 3) ≤ Real.exp (β * s / 3) := by
    have := Real.add_one_le_exp (β * s / 3); linarith
  have hnn : 0 ≤ 1 + β * s / 3 := by positivity
  have hcube : (1 + β * s / 3) ^ 3 ≤ (Real.exp (β * s / 3)) ^ 3 :=
    pow_le_pow_left₀ hnn hstep 3
  have hexp3 : (Real.exp (β * s / 3)) ^ 3 = Real.exp (β * s) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hlb : (β * s / 3) ^ 3 ≤ (1 + β * s / 3) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 3
  have hchain : β ^ 3 * s ^ 3 / 27 ≤ Real.exp (β * s) := by
    have hEq : (β * s / 3) ^ 3 = β ^ 3 * s ^ 3 / 27 := by ring
    rw [← hEq]
    calc (β * s / 3) ^ 3 ≤ (1 + β * s / 3) ^ 3 := hlb
      _ ≤ (Real.exp (β * s / 3)) ^ 3 := hcube
      _ = Real.exp (β * s) := hexp3
  have hs3 : s ^ 3 ≤ 27 / β ^ 3 * Real.exp (β * s) := by
    have hβ3 : (0:ℝ) < β ^ 3 := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hβ3]; linarith only [hlb, hexp3, hcube]
  nlinarith only [hs, hs3, sq_nonneg (1 * s)]
theorem E_shape_bound {a Kb : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hKb : 0 < Kb) :
    ∃ K₄ : ℝ, 0 < K₄ ∧ ∀ {x T σ' B : ℝ}, 3 ≤ x →
      T = Real.exp (Real.sqrt (Real.log x)) →
      9 / 10 ≤ σ' → σ' ≤ 1 - a / Real.sqrt (Real.log x) → 0 ≤ B → B ≤ Kb * Real.log x →
      (1 / (2 * Real.pi)) *
        (2 * ((1 + 1 / Real.log x) - σ') * B * x ^ ((1 + 1 / Real.log x) + 1) / T ^ 2
          + B * x ^ (σ' + 1) * (Real.pi / σ')
          + (Real.log x + 1) * x ^ ((1 + 1 / Real.log x) + 1) * (2 / T))
        ≤ K₄ * x ^ 2 * Real.exp (-(a / 2 * Real.sqrt (Real.log x))) := by
  set C0 : ℝ := 216 / a ^ 3 with hC0def
  have hC0pos : 0 < C0 := by rw [hC0def]; positivity
  set e := Real.exp 1 with he
  have hepos : 0 < e := Real.exp_pos 1
  set M1 : ℝ := (11 / 5) * Kb * C0 * e with hM1
  set M2 : ℝ := (10 * Real.pi / 9) * Kb * C0 with hM2
  set M3 : ℝ := 4 * e * C0 with hM3
  refine ⟨(1 / (2 * Real.pi)) * (M1 + M2 + M3), by positivity, ?_⟩
  intro x T σ' B hx hT hσ'lo hσ'dec hB0 hBs
  have hxpos : 0 < x := by linarith
  have hlogx1 : (1:ℝ) < Real.log x := by
    have : Real.log (Real.exp 1) < Real.log x :=
      Real.log_lt_log (Real.exp_pos 1)
        (lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) hx)
    rwa [Real.log_exp] at this
  set L := Real.log x with hL
  set s := Real.sqrt L with hs
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hspos : 0 < s := Real.sqrt_pos.mpr hLpos
  have hs1 : 1 ≤ s := by
    rw [hs, show (1:ℝ) = Real.sqrt 1 from (Real.sqrt_one).symm]
    exact Real.sqrt_le_sqrt hL1
  have hss : s ^ 2 = L := Real.sq_sqrt hLpos.le
  have hab : ∀ γ : ℝ, a ≤ γ → s ^ 2 * Real.exp (-(γ * s)) ≤ C0 * Real.exp (-(a / 2 * s)) := by
    intro γ hγ
    have hC0e : s ^ 2 ≤ C0 * Real.exp (a / 2 * s) := by
      have h := sq_le_C_exp (a / 2) (by positivity) s hs1
      have heq : (27 : ℝ) / (a / 2) ^ 3 = C0 := by rw [hC0def, div_pow]; field_simp; ring
      rwa [heq] at h
    calc s ^ 2 * Real.exp (-(γ * s))
        ≤ (C0 * Real.exp (a / 2 * s)) * Real.exp (-(γ * s)) :=
          mul_le_mul_of_nonneg_right hC0e (Real.exp_pos _).le
      _ = C0 * Real.exp (a / 2 * s - γ * s) := by rw [mul_assoc, ← Real.exp_add]; congr 2
      _ ≤ C0 * Real.exp (-(a / 2 * s)) := by
          apply mul_le_mul_of_nonneg_left _ hC0pos.le
          exact Real.exp_le_exp.mpr (by nlinarith only [hspos, hγ])
  have hxc1 : x ^ ((1 + 1 / L) + 1) = e * x ^ 2 := by
    have hL0 : L ≠ 0 := by positivity
    rw [show (1 + 1 / L) + 1 = (2:ℝ) + 1 / L by ring, Real.rpow_add hxpos, Real.rpow_two]
    have hxL : x ^ (1 / L) = e := by rw [he, Real.rpow_def_of_pos hxpos, mul_one_div, div_self hL0]
    rw [hxL]; ring
  have hxσ : x ^ (σ' + 1) ≤ Real.exp (-(a * s)) * x ^ 2 := by
    have hsplit : x ^ (σ' + 1) = x ^ (2:ℝ) * x ^ (σ' - 1) := by
      rw [← Real.rpow_add hxpos]; congr 1; ring
    have hx2 : x ^ (2:ℝ) = x ^ 2 := by rw [Real.rpow_two]
    have hexp : x ^ (σ' - 1) = Real.exp ((σ' - 1) * L) := by
      rw [Real.rpow_def_of_pos hxpos, ← hL]; congr 1; ring
    have hle : (σ' - 1) * L ≤ -(a * s) := by
      have h1 : σ' - 1 ≤ -(a / s) := by linarith [hσ'dec]
      have hstep : (σ' - 1) * L ≤ -(a / s) * L := mul_le_mul_of_nonneg_right h1 hLpos.le
      have heq : -(a / s) * L = -(a * s) := by rw [← hss]; field_simp
      linarith [hstep, heq.le, heq.ge]
    rw [hsplit, hx2, hexp, mul_comm (x^2) _]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hle) (by positivity)
  have hT2 : T ^ 2 = Real.exp (2 * s) := by rw [hT, sq, ← Real.exp_add]; congr 1; ring
  have hc2 : (1 + 1 / L) - σ' ≤ 11 / 10 := by
    have : 1 / L ≤ 1 := by rw [div_le_one hLpos]; linarith
    linarith [hσ'lo]
  have hπσ : Real.pi / σ' ≤ 10 * Real.pi / 9 := by
    have hσ'pos : 0 < σ' := by linarith
    rw [div_le_div_iff₀ hσ'pos (by norm_num)]
    nlinarith only [hσ'lo, Real.pi_pos]
  set W : ℝ := x ^ 2 * Real.exp (-(a / 2 * s)) with hW
  have hx2nn : (0:ℝ) ≤ x ^ 2 := by positivity
  have hP1 : 2 * ((1 + 1 / L) - σ') * B * x ^ ((1 + 1 / L) + 1) / T ^ 2 ≤ M1 * W := by
    rw [hxc1, hT2, div_eq_mul_inv, ← Real.exp_neg]
    have hprod : 2 * ((1 + 1 / L) - σ') * B ≤ (11 / 5) * (Kb * s ^ 2) := by
      have hb : B ≤ Kb * s ^ 2 := by rw [hss]; exact hBs
      calc 2 * ((1 + 1 / L) - σ') * B = 2 * (((1 + 1 / L) - σ') * B) := by ring
        _ ≤ 2 * ((11 / 10) * B) := by linarith [mul_le_mul_of_nonneg_right hc2 hB0]
        _ = (11 / 5) * B := by ring
        _ ≤ (11 / 5) * (Kb * s ^ 2) := by
            linarith [mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 11 / 5)]
    calc 2 * ((1 + 1 / L) - σ') * B * (e * x ^ 2) * Real.exp (-(2 * s))
        ≤ (11 / 5) * (Kb * s ^ 2) * (e * x ^ 2) * Real.exp (-(2 * s)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          apply mul_le_mul_of_nonneg_right hprod (by positivity)
      _ = (11 / 5) * Kb * e * x ^ 2 * (s ^ 2 * Real.exp (-(2 * s))) := by ring
      _ ≤ (11 / 5) * Kb * e * x ^ 2 * (C0 * Real.exp (-(a / 2 * s))) := by
          apply mul_le_mul_of_nonneg_left (hab 2 (by linarith)) (by positivity)
      _ = M1 * W := by rw [hM1, hW]; ring
  have hP2 : B * x ^ (σ' + 1) * (Real.pi / σ') ≤ M2 * W := by
    calc B * x ^ (σ' + 1) * (Real.pi / σ')
        ≤ (Kb * s ^ 2) * (Real.exp (-(a * s)) * x ^ 2) * (10 * Real.pi / 9) := by
          have hb : B ≤ Kb * s ^ 2 := by rw [hss]; exact hBs
          apply mul_le_mul (mul_le_mul hb hxσ (by positivity) (by positivity)) hπσ
            (by positivity) (by positivity)
      _ = (10 * Real.pi / 9) * Kb * x ^ 2 * (s ^ 2 * Real.exp (-(a * s))) := by ring
      _ ≤ (10 * Real.pi / 9) * Kb * x ^ 2 * (C0 * Real.exp (-(a / 2 * s))) := by
          apply mul_le_mul_of_nonneg_left (hab a (le_refl a)) (by positivity)
      _ = M2 * W := by rw [hM2, hW]; ring
  have hP3 : (L + 1) * x ^ ((1 + 1 / L) + 1) * (2 / T) ≤ M3 * W := by
    rw [hxc1, hT, div_eq_mul_inv, ← Real.exp_neg]
    have hs2 : L + 1 ≤ 2 * s ^ 2 := by rw [hss]; linarith [hL1]
    calc (L + 1) * (e * x ^ 2) * (2 * Real.exp (-s))
        ≤ (2 * s ^ 2) * (e * x ^ 2) * (2 * Real.exp (-s)) := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs2 (by positivity))
            (by positivity)
      _ = 4 * e * x ^ 2 * (s ^ 2 * Real.exp (-(1 * s))) := by rw [one_mul]; ring
      _ ≤ 4 * e * x ^ 2 * (C0 * Real.exp (-(a / 2 * s))) := by
          apply mul_le_mul_of_nonneg_left (hab 1 ha1) (by positivity)
      _ = M3 * W := by rw [hM3, hW]; ring
  have hsum : (2 * ((1 + 1 / L) - σ') * B * x ^ ((1 + 1 / L) + 1) / T ^ 2
      + B * x ^ (σ' + 1) * (Real.pi / σ') + (L + 1) * x ^ ((1 + 1 / L) + 1) * (2 / T))
      ≤ (M1 + M2 + M3) * W := by
    have := add_le_add (add_le_add hP1 hP2) hP3; linarith [this]
  calc (1 / (2 * Real.pi)) *
        (2 * ((1 + 1 / L) - σ') * B * x ^ ((1 + 1 / L) + 1) / T ^ 2
          + B * x ^ (σ' + 1) * (Real.pi / σ') + (L + 1) * x ^ ((1 + 1 / L) + 1) * (2 / T))
      ≤ (1 / (2 * Real.pi)) * ((M1 + M2 + M3) * W) := by
        apply mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (1 / (2 * Real.pi)) * (M1 + M2 + M3) * x ^ 2 * Real.exp (-(a / 2 * s)) := by
        rw [hW]; ring
theorem logL4_le (q : ℕ) {s T : ℝ} (hq1 : 1 ≤ q) (hs1 : 1 ≤ s) (hT : T = Real.exp s)
    (hlogq : Real.log (q : ℝ) ≤ 2 * s) :
    Real.log (4 * (5 * (4 + T) * Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ)))) ≤ 9 * s := by
  have hqR : (1:ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hqpos : (0:ℝ) < (q : ℝ) := by linarith
  have hlogqnn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hqR
  have hexps : 0 < Real.exp s := Real.exp_pos s
  have hTpos : 0 < T := by rw [hT]; exact hexps
  have hT1 : 1 ≤ T := by
    rw [hT]; calc (1:ℝ) = Real.exp 0 := (Real.exp_zero).symm
                  _ ≤ Real.exp s := Real.exp_le_exp.mpr (by linarith)
  have hb1 : 4 + T ≤ 5 * Real.exp s := by rw [hT]; linarith only [hT1, hT]
  have hsqrtq : Real.sqrt (q : ℝ) ≤ Real.exp s := by
    have hqle : (q : ℝ) ≤ (Real.exp s) ^ 2 := by
      calc (q : ℝ) = Real.exp (Real.log (q : ℝ)) := (Real.exp_log hqpos).symm
        _ ≤ Real.exp (2 * s) := Real.exp_le_exp.mpr hlogq
        _ = (Real.exp s) ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
    calc Real.sqrt (q : ℝ) ≤ Real.sqrt ((Real.exp s) ^ 2) := Real.sqrt_le_sqrt hqle
      _ = Real.exp s := Real.sqrt_sq hexps.le
  have hb3 : 1 + Real.log (q : ℝ) ≤ 3 * s := by linarith [hlogq, hs1]
  have harg : 4 * (5 * (4 + T) * Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ)))
      ≤ 300 * s * Real.exp (2 * s) := by
    have he2 : Real.exp s * Real.exp s = Real.exp (2 * s) := by rw [← Real.exp_add]; congr 1; ring
    calc 4 * (5 * (4 + T) * Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ)))
        ≤ 4 * (5 * (5 * Real.exp s) * Real.exp s * (3 * s)) := by gcongr
      _ = 300 * s * (Real.exp s * Real.exp s) := by ring
      _ = 300 * s * Real.exp (2 * s) := by rw [he2]
  have hargpos : 0 < 4 * (5 * (4 + T) * Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ))) := by
    have h1 : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hqpos
    have h2 : 0 < 4 + T := by linarith
    positivity
  calc Real.log (4 * (5 * (4 + T) * Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ))))
      ≤ Real.log (300 * s * Real.exp (2 * s)) := Real.log_le_log hargpos harg
    _ = Real.log 300 + Real.log s + 2 * s := by
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
          Real.log_mul (by norm_num) (by linarith), Real.log_exp]
    _ ≤ 9 * s := by
        have h300 : Real.log 300 ≤ 6 := by
          exact_mod_cast Salt.Tactic.log_le_nat_of_le_pow 6 (by norm_num) (by norm_num)
        have hlogs : Real.log s ≤ s := by
          have := Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < s); linarith
        linarith only [hlogs, h300, hs1]
theorem logM0_le {s T : ℝ} (hs1 : 1 ≤ s) (hT : T = Real.exp s) :
    Real.log (4 * M0zeta T) ≤ 9 * s := by
  have hexps : 0 < Real.exp s := Real.exp_pos s
  have hTpos : 0 < T := by rw [hT]; exact hexps
  have h2es : (2:ℝ) ≤ Real.exp s :=
    le_trans (le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)) (Real.exp_le_exp.mpr hs1)
  have hM0eq : M0zeta T = 1 + 5 * (19 / 4 + T) * (15 / 4 + T) := by
    unfold M0zeta; rw [abs_of_pos hTpos]
  rw [hM0eq]
  have hes2 : (Real.exp s) ^ 2 = Real.exp (2 * s) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hb1 : 19 / 4 + T ≤ 5 * Real.exp s := by rw [hT]; linarith only [h2es]
  have hb2 : 15 / 4 + T ≤ 5 * Real.exp s := by rw [hT]; linarith only [h2es]
  have hprod : (19 / 4 + T) * (15 / 4 + T) ≤ 25 * (Real.exp s) ^ 2 := by
    linarith only [mul_le_mul hb1 hb2 (by positivity) (by positivity)]
  have harg : 4 * (1 + 5 * (19 / 4 + T) * (15 / 4 + T)) ≤ 504 * Real.exp (2 * s) := by
    rw [← hes2]; nlinarith only [hT, hexps, hprod, h2es]
  have hargpos : 0 < 4 * (1 + 5 * (19 / 4 + T) * (15 / 4 + T)) := by
    have : 0 < 19 / 4 + T := by linarith
    have : 0 < 15 / 4 + T := by linarith
    positivity
  calc Real.log (4 * (1 + 5 * (19 / 4 + T) * (15 / 4 + T)))
      ≤ Real.log (504 * Real.exp (2 * s)) := Real.log_le_log hargpos harg
    _ = Real.log 504 + 2 * s := by
        rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    _ ≤ 9 * s := by
        have h504 : Real.log 504 ≤ 7 := by
          exact_mod_cast Salt.Tactic.log_le_nat_of_le_pow 7 (by norm_num) (by norm_num)
        linarith [h504, hs1]
theorem dispatch_zero_re_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {c₀ s T : ℝ}
    (hc₀pos : 0 < c₀)
    (hc₀ : ∀ {ρ : ℂ}, LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re → (χ ^ 2 ≠ 1 ∨ ρ.im ≠ 0) →
      ρ.re ≤ 1 - c₀ / Real.log ((q : ℝ) * (|ρ.im| + 2)))
    (hq1 : 1 ≤ q) (hspos : 0 < s) (hq : Real.log ((q : ℝ) * (T + 4)) ≤ 2 * s)
    {ρ : ℂ} (hρ0 : LFunction χ ρ = 0) (hρhalf : 1 / 2 ≤ ρ.re) (hρim : |ρ.im| ≤ T + 2)
    (hor : χ ^ 2 ≠ 1 ∨ ρ.im ≠ 0) :
    ρ.re ≤ 1 - c₀ / (2 * s) := by
  have hqR1 : (1:ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hqpos : (0:ℝ) < (q : ℝ) := by linarith
  have hb := hc₀ hρ0 hρhalf hor
  have hlogρ : Real.log ((q : ℝ) * (|ρ.im| + 2)) ≤ 2 * s := by
    have hmono : Real.log ((q : ℝ) * (|ρ.im| + 2)) ≤ Real.log ((q : ℝ) * (T + 4)) := by
      apply Real.log_le_log (by positivity)
      have : |ρ.im| + 2 ≤ T + 4 := by linarith [hρim]
      linarith only [mul_le_mul_of_nonneg_left this hqpos.le]
    linarith [hmono, hq]
  have hlogρpos : 0 < Real.log ((q : ℝ) * (|ρ.im| + 2)) := by
    apply Real.log_pos; nlinarith only [hqR1, abs_nonneg ρ.im, (Nat.cast_nonneg _ : 0 ≤ ↑q)]
  have hc0div : c₀ / (2 * s) ≤ c₀ / Real.log ((q : ℝ) * (|ρ.im| + 2)) := by
    rw [div_le_div_iff_of_pos_left hc₀pos (by positivity) hlogρpos]; exact hlogρ
  linarith [hb, hc0div]
set_option maxHeartbeats 4000000 in
theorem psi1_char_bound :
    ∃ c₄ K₄ : ℝ, 0 < c₄ ∧ 0 < K₄ ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ≠ 1 →
        ∀ {x T : ℝ}, 3 ≤ x → T = Real.exp (Real.sqrt (Real.log x)) →
          Real.log ((q : ℝ) * (T + 4)) ≤ 2 * Real.sqrt (Real.log x) →
          (‖psi1Chi x χ‖ ≤ K₄ * x ^ 2 * Real.exp (-(c₄ * Real.sqrt (Real.log x))))
          ∨ (∃ β₁ : ℝ, LFunction χ (β₁ : ℂ) = 0 ∧
              analyticOrderAt (LFunction χ) (β₁ : ℂ) = 1 ∧ χ ^ 2 = 1 ∧
              (9 / 10 ≤ β₁ ∧ β₁ < 1) ∧
              1 - (1 / 5000) / Real.log (4 * (q : ℝ)) ≤ β₁ ∧
              ‖psi1Chi x χ + (x : ℂ) ^ ((β₁ : ℂ) + 1) / ((β₁ : ℂ) * ((β₁ : ℂ) + 1))‖
                ≤ K₄ * x ^ 2 * Real.exp (-(c₄ * Real.sqrt (Real.log x)))) := by
  obtain ⟨c₀, hc₀pos, hc₀⟩ := zero_free_region_all
  obtain ⟨c₃, hc₃pos, _hc₃⟩ := zeta_zero_free_region
  set c₀' : ℝ := min (min c₀ c₃) (1 / 3750) with hc₀'def
  have hc₀'pos : 0 < c₀' := lt_min (lt_min hc₀pos hc₃pos) (by norm_num)
  have hc₀'c₀ : c₀' ≤ c₀ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hc₀'3750 : c₀' ≤ 1 / 3750 := min_le_right _ _
  set a : ℝ := c₀' / 8 with hadef
  have ha : 0 < a := by rw [hadef]; positivity
  have ha30000 : a ≤ 1 / 30000 := by rw [hadef]; linarith [hc₀'3750]
  have ha1 : a ≤ 1 := by linarith [ha30000]
  set Kb : ℝ := 1080 + 18 / (a * Real.log (7 / 6)) with hKbdef
  have hlog76 : 0 < Real.log (7 / 6) := Real.log_pos (by norm_num)
  have hden : 0 < a * Real.log (7 / 6) := by positivity
  have hKbpos : 0 < Kb := by rw [hKbdef]; positivity
  obtain ⟨K₄, hK₄pos, hE⟩ := E_shape_bound ha ha1 hKbpos
  refine ⟨a / 2, K₄, by positivity, hK₄pos, ?_⟩
  intro q iq χ hχprim hχ1 x T hx hT hq
  have hxpos : 0 < x := by linarith
  have hlogx1 : (1:ℝ) < Real.log x := by
    have : Real.log (Real.exp 1) < Real.log x :=
      Real.log_lt_log (Real.exp_pos 1)
        (lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) hx)
    rwa [Real.log_exp] at this
  set L := Real.log x with hL
  set s := Real.sqrt L with hs
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hspos : 0 < s := Real.sqrt_pos.mpr hLpos
  have hs1 : 1 ≤ s := by
    rw [hs, show (1:ℝ) = Real.sqrt 1 from (Real.sqrt_one).symm]; exact Real.sqrt_le_sqrt hL1
  have hss : s ^ 2 = L := Real.sq_sqrt hLpos.le
  have hsL : s ≤ L := by rw [← hss]; nlinarith only [hspos, hs1]
  have hT_eq : T = Real.exp s := hT
  have hexps : 0 < Real.exp s := Real.exp_pos s
  have hTpos : 0 < T := by rw [hT_eq]; exact hexps
  have hTge2 : (2:ℝ) ≤ T := by
    rw [hT_eq]
    exact le_trans (le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)) (Real.exp_le_exp.mpr hs1)
  have hq2 : 2 ≤ q := by
    have hcond : χ.conductor = q := hχprim
    have hc1 : χ.conductor ≠ 1 := fun h => hχ1 (eq_one_iff_conductor_eq_one.mpr h)
    rw [hcond] at hc1; have := NeZero.ne q; omega
  have hq1 : 1 ≤ q := by omega
  have hqR1 : (1:ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hqpos : (0:ℝ) < (q : ℝ) := by linarith
  set w : ℝ := a / (2 * s) with hwdef
  set σ₀ : ℝ := 1 - a / s with hσ₀def
  have hwpos : 0 < w := by rw [hwdef]; positivity
  have h2w : 2 * w = a / s := by rw [hwdef]; field_simp
  have h2ws : 2 * w * s = a := by rw [hwdef]; field_simp
  have hasa : a / s ≤ a := div_le_self ha.le hs1
  have hw_bound : w ≤ 1 / 60000 := by linarith only [hasa, h2w, hadef, hc₀'3750]
  have hσ₀_2w : σ₀ = 1 - 2 * w := by rw [hσ₀def, ← h2w]
  have hσ₀1 : σ₀ < 1 := by rw [hσ₀_2w]; linarith [hwpos]
  have hσ₀lo : 9 / 10 ≤ σ₀ := by rw [hσ₀_2w]; linarith [hw_bound]
  have hσ₀w : 9 / 10 ≤ σ₀ - w := by rw [hσ₀_2w]; linarith [hw_bound]
  have hσ₀dec : σ₀ ≤ 1 - a / s := le_of_eq hσ₀def
  have hlogq : Real.log (q : ℝ) ≤ 2 * s := by
    have hmono : Real.log (q : ℝ) ≤ Real.log ((q : ℝ) * (T + 4)) := by
      apply Real.log_le_log hqpos
      linarith only [mul_nonneg hqpos.le (show (0 : ℝ) ≤ T + 3 by linarith)]
    linarith [hmono, hq]
  set L4 : ℝ := Real.log (4 * (5 * (4 + T) * Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ))))
    with hL4def
  have hL4_9s : L4 ≤ 9 * s := logL4_le q hq1 hs1 hT_eq hlogq
  have hL4nn : 0 ≤ L4 := by
    rw [hL4def]; apply Real.log_nonneg
    have hp1 : (4:ℝ) ≤ 4 + T := by linarith [hTpos]
    have hsq1 : (1:ℝ) ≤ Real.sqrt (q : ℝ) := by
      rw [show (1:ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hqR1
    have hlq : (1:ℝ) ≤ 1 + Real.log (q : ℝ) := by linarith [Real.log_nonneg hqR1]
    have h1 : (4:ℝ) ≤ (4 + T) * Real.sqrt (q : ℝ) := by
      calc (4:ℝ) = 4 * 1 := by ring
        _ ≤ (4 + T) * Real.sqrt (q : ℝ) := mul_le_mul hp1 hsq1 (by norm_num) (by linarith [hp1])
    have step : (1:ℝ) ≤ (4 + T) * Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ)) := by
      calc (1:ℝ) ≤ 4 * 1 := by norm_num
        _ ≤ (4 + T) * Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ)) :=
            mul_le_mul h1 hlq (by norm_num) (by linarith [h1])
    linarith only [step]
  set Bexpr : ℝ := 120 * L4 + L4 / Real.log (7 / 6) / w with hBexprdef
  have hB0 : 0 ≤ Bexpr := by rw [hBexprdef]; positivity
  have hBs : Bexpr ≤ Kb * L := by
    have hBform : Bexpr = 120 * L4 + 2 * s * L4 / (a * Real.log (7 / 6)) := by
      rw [hBexprdef, hwdef]; field_simp
    have hnum : 2 * s * L4 ≤ 18 * L := by rw [← hss]; nlinarith [hL4_9s, hs1, hL4nn]
    have hd2 : 2 * s * L4 / (a * Real.log (7 / 6)) ≤ 18 * L / (a * Real.log (7 / 6)) := by
      rw [div_le_div_iff_of_pos_right hden]; exact hnum
    have ht1 : 120 * L4 ≤ 1080 * L := by linarith only [hL4_9s, hsL]
    rw [hBform, hKbdef]
    have hsplit : (1080 + 18 / (a * Real.log (7 / 6))) * L
        = 1080 * L + 18 * L / (a * Real.log (7 / 6)) := by field_simp
    rw [hsplit]; linarith [ht1, hd2]
  by_cases hbox : ∃ ρ : ℂ, LFunction χ ρ = 0 ∧ σ₀ - w ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T + 2
  ·
    obtain ⟨ρ₀, hρ₀0, hρ₀re1, hρ₀re2, hρ₀im⟩ := hbox
    have hρ₀half : 1 / 2 ≤ ρ₀.re := by linarith [hρ₀re1, hσ₀w]
    have hforce : χ ^ 2 = 1 ∧ ρ₀.im = 0 := by
      by_contra hcon
      have hor : χ ^ 2 ≠ 1 ∨ ρ₀.im ≠ 0 := by
        rcases not_and_or.mp hcon with h | h
        · exact Or.inl h
        · exact Or.inr h
      have hb2 : ρ₀.re ≤ 1 - c₀ / (2 * s) :=
        dispatch_zero_re_le χ hc₀pos (hc₀ q χ hχprim hχ1) hq1 hspos hq hρ₀0 hρ₀half hρ₀im hor
      have hc0_3a : 3 * a < c₀ := by rw [hadef]; linarith only [hc₀'c₀, hc₀pos]
      have h3ac : 3 * a / (2 * s) < c₀ / (2 * s) := by
        rw [div_lt_div_iff_of_pos_right (by positivity : (0:ℝ) < 2 * s)]; exact hc0_3a
      have hσ₀wval : σ₀ - w = 1 - 3 * a / (2 * s) := by
        rw [hσ₀def, hwdef]; ring
      linarith [hρ₀re1, hb2, hσ₀wval, h3ac]
    obtain ⟨hsq, hρ₀im0⟩ := hforce
    set β₁ : ℝ := ρ₀.re with hβ₁def
    have hρ₀eq : ρ₀ = (β₁ : ℂ) := by
      apply Complex.ext
      · rw [Complex.ofReal_re]
      · rw [Complex.ofReal_im]; exact hρ₀im0
    have hz : LFunction χ (β₁ : ℂ) = 0 := hρ₀eq ▸ hρ₀0
    have hβ1lt : β₁ < 1 := by
      by_contra hc
      exact LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1)
        (by rw [Complex.ofReal_re]; exact not_lt.mp hc) hz
    have hβ90 : 9 / 10 ≤ β₁ := by linarith [hρ₀re1, hσ₀w]
    have hlog4q : 0 < Real.log (4 * (q : ℝ)) := by apply Real.log_pos; linarith only [hqR1]
    have hlog4q_le : Real.log (4 * (q : ℝ)) ≤ 2 * s := by
      have hmono : Real.log (4 * (q : ℝ)) ≤ Real.log ((q : ℝ) * (T + 4)) := by
        apply Real.log_le_log (by positivity)
        linarith only [mul_nonneg hqpos.le hTpos.le]
      linarith [hmono, hq]
    have hβ1_ge : 1 - 3 * w ≤ β₁ := by
      have hσ₀wval : σ₀ - w = 1 - 3 * w := by rw [hσ₀_2w]; ring
      linarith [hρ₀re1, hσ₀wval]
    have hβwin : 1 - (1 / 5000) / Real.log (4 * (q : ℝ)) ≤ β₁ := by
      have hkey : 3 * w ≤ (1 / 5000) / Real.log (4 * (q : ℝ)) := by
        rw [le_div_iff₀ hlog4q]
        linarith only [hasa, h2ws, h2w, hwpos, hadef, hc₀'3750,
            mul_le_mul_of_nonneg_left hlog4q_le (show (0 : ℝ) ≤ 3 * w by positivity)]
      linarith [hβ1_ge, hkey]
    have hsimple : analyticOrderAt (LFunction χ) (β₁ : ℂ) = 1 :=
      (landau_one_exceptional_at hχprim hχ1 hz hz hβwin hβwin).2
    set σ₀'' : ℝ := min σ₀ (β₁ - 2 * w) with hσ''def
    have hσ''le : σ₀'' ≤ σ₀ := min_le_left _ _
    have hσ''le2 : σ₀'' ≤ β₁ - 2 * w := min_le_right _ _
    have hσ''βsep : σ₀'' + w ≤ β₁ := by linarith [hσ''le2, hwpos]
    have hσ''dec : σ₀'' ≤ 1 - a / s := le_trans hσ''le hσ₀dec
    have hσ''1 : σ₀'' < 1 := lt_of_le_of_lt hσ''le hσ₀1
    have hσ''w : 9 / 10 ≤ σ₀'' - w := by
      have hA : 9 / 10 + w ≤ σ₀ := by rw [hσ₀_2w]; linarith [hw_bound]
      have hB : 9 / 10 + w ≤ β₁ - 2 * w := by linarith [hβ1_ge, hw_bound]
      have := le_min hA hB; rw [hσ''def]; linarith [this]
    have hσ''lo : 9 / 10 ≤ σ₀'' := by linarith [hσ''w, hwpos]
    have hzfexc : ∀ ρ : ℂ, LFunction χ ρ = 0 → σ₀'' - w ≤ ρ.re → ρ.re ≤ 1 → |ρ.im| ≤ T + 2 →
        ρ = (β₁ : ℂ) := by
      intro ρ hρ0 hρre1 _hρre2 hρim
      have hρhalf : 1 / 2 ≤ ρ.re := by linarith [hρre1, hσ''w]
      have hσ''w_ge : 1 - 6 * w ≤ σ₀'' - w := by
        have hA : 1 - 6 * w + w ≤ σ₀ := by rw [hσ₀_2w]; linarith
        have hB : 1 - 6 * w + w ≤ β₁ - 2 * w := by linarith [hβ1_ge]
        have := le_min hA hB; rw [hσ''def]; linarith [this]
      have hρim0 : ρ.im = 0 := by
        by_contra hne
        have hor : χ ^ 2 ≠ 1 ∨ ρ.im ≠ 0 := Or.inr hne
        have hb2 : ρ.re ≤ 1 - c₀ / (2 * s) :=
          dispatch_zero_re_le χ hc₀pos (hc₀ q χ hχprim hχ1) hq1 hspos hq hρ0 hρhalf hρim hor
        have hc0_6a : 6 * a < c₀ := by rw [hadef]; linarith only [hc₀'c₀, hc₀pos]
        have h6as : 6 * w < c₀ / (2 * s) := by
          rw [lt_div_iff₀ (by positivity : (0:ℝ) < 2 * s)]; nlinarith [hc0_6a, h2ws]
        linarith [hρre1, hb2, hσ''w_ge, h6as]
      have hρeq : ρ = (ρ.re : ℂ) := by
        apply Complex.ext
        · rw [Complex.ofReal_re]
        · rw [Complex.ofReal_im]; exact hρim0
      have hzρ : LFunction χ (ρ.re : ℂ) = 0 := hρeq ▸ hρ0
      have hρwin : 1 - (1 / 5000) / Real.log (4 * (q : ℝ)) ≤ ρ.re := by
        have hρ_ge : 1 - 6 * w ≤ ρ.re := by linarith [hρre1, hσ''w_ge]
        have hkey : 6 * w ≤ (1 / 5000) / Real.log (4 * (q : ℝ)) := by
          rw [le_div_iff₀ hlog4q]
          linarith only [h2ws, hadef, hc₀'3750, mul_le_mul_of_nonneg_left
              hlog4q_le (show (0 : ℝ) ≤ 6 * w by positivity)]
        linarith [hρ_ge, hkey]
      have heqβ : ρ.re = β₁ := (landau_one_exceptional_at hχprim hχ1 hzρ hz hρwin hβwin).1
      rw [hρeq, heqβ]
    refine Or.inr ⟨β₁, hz, hsimple, hsq, ⟨hβ90, hβ1lt⟩, hβwin, ?_⟩
    exact le_trans
      (psi1_contour_shift_exceptional χ hχprim hq2 hx hTge2 hwpos hσ''w hσ''1 hσ''βsep hβ1lt
        hsimple hzfexc)
      (hE hx hT hσ''lo hσ''dec hB0 hBs)
  ·
    have hzf : ∀ ρ : ℂ, LFunction χ ρ = 0 → σ₀ - w ≤ ρ.re → ρ.re ≤ 1 → |ρ.im| ≤ T + 2 → False :=
      fun ρ h1 h2 h3 h4 => hbox ⟨ρ, h1, h2, h3, h4⟩
    refine Or.inl (le_trans (psi1_contour_shift χ hχprim hq2 hx hTge2 hwpos hσ₀w hσ₀1 hzf) ?_)
    exact hE hx hT hσ₀lo hσ₀dec hB0 hBs
theorem dispatch_zeta_re_le {c₃ s T : ℝ} (hc₃pos : 0 < c₃)
    (hc₃ : ∀ {ρ : ℂ}, riemannZeta ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re ≤ 1 - c₃ / Real.log (|ρ.im| + 2))
    (q : ℕ) (hq1 : 1 ≤ q) (hspos : 0 < s) (hq : Real.log ((q : ℝ) * (T + 4)) ≤ 2 * s)
    {ρ : ℂ} (hρ0 : riemannZeta ρ = 0) (hρhalf : 1 / 2 ≤ ρ.re) (hρim : |ρ.im| ≤ T + 2) :
    ρ.re ≤ 1 - c₃ / (2 * s) := by
  have hqR1 : (1:ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hb := hc₃ hρ0 hρhalf
  have himnn : (0:ℝ) ≤ |ρ.im| := abs_nonneg _
  have hlogρ : Real.log (|ρ.im| + 2) ≤ 2 * s := by
    have hmono : Real.log (|ρ.im| + 2) ≤ Real.log ((q : ℝ) * (T + 4)) := by
      apply Real.log_le_log (by positivity)
      have hle1 : |ρ.im| + 2 ≤ T + 4 := by linarith [hρim]
      have hqm1 : (0:ℝ) ≤ (q : ℝ) - 1 := by linarith
      have hT4 : (0:ℝ) ≤ T + 4 := by linarith
      linarith only [hρim, mul_nonneg hqm1 hT4]
    linarith [hmono, hq]
  have hlogρpos : 0 < Real.log (|ρ.im| + 2) := by apply Real.log_pos; linarith
  have hc3div : c₃ / (2 * s) ≤ c₃ / Real.log (|ρ.im| + 2) := by
    rw [div_le_div_iff_of_pos_left hc₃pos (by positivity) hlogρpos]; exact hlogρ
  linarith [hb, hc3div]
set_option maxHeartbeats 4000000 in
theorem psi1_trivchar_bound :
    ∃ c₄ K₄ : ℝ, 0 < c₄ ∧ 0 < K₄ ∧
      ∀ (q : ℕ) [NeZero q], ∀ {x T : ℝ}, 3 ≤ x → T = Real.exp (Real.sqrt (Real.log x)) →
        Real.log ((q : ℝ) * (T + 4)) ≤ 2 * Real.sqrt (Real.log x) →
        ‖psi1Chi x (1 : DirichletCharacter ℂ q) - (x : ℂ) ^ 2 / 2‖
          ≤ K₄ * x ^ 2 * Real.exp (-(c₄ * Real.sqrt (Real.log x))) := by
  obtain ⟨c₀, hc₀pos, _hc₀⟩ := zero_free_region_all
  obtain ⟨c₃, hc₃pos, hc₃⟩ := zeta_zero_free_region
  set c₀' : ℝ := min (min c₀ c₃) (1 / 3750) with hc₀'def
  have hc₀'pos : 0 < c₀' := lt_min (lt_min hc₀pos hc₃pos) (by norm_num)
  have hc₀'c₃ : c₀' ≤ c₃ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hc₀'3750 : c₀' ≤ 1 / 3750 := min_le_right _ _
  set a : ℝ := c₀' / 8 with hadef
  have ha : 0 < a := by rw [hadef]; positivity
  have ha30000 : a ≤ 1 / 30000 := by rw [hadef]; linarith [hc₀'3750]
  have ha1 : a ≤ 1 := by linarith [ha30000]
  have hlog76 : 0 < Real.log (7 / 6) := Real.log_pos (by norm_num)
  have hden : 0 < a * Real.log (7 / 6) := by positivity
  set Kb₀ : ℝ := 1080 + 18 / (a * Real.log (7 / 6)) + 4 + 2 / a with hKb₀def
  have hKb₀pos : 0 < Kb₀ := by rw [hKb₀def]; positivity
  obtain ⟨K₄, hK₄pos, hE⟩ := E_shape_bound ha ha1 hKb₀pos
  refine ⟨a / 2, K₄, by positivity, hK₄pos, ?_⟩
  intro q iq x T hx hT hq
  have hxpos : 0 < x := by linarith
  have hlogx1 : (1:ℝ) < Real.log x := by
    have : Real.log (Real.exp 1) < Real.log x :=
      Real.log_lt_log (Real.exp_pos 1)
        (lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) hx)
    rwa [Real.log_exp] at this
  set L := Real.log x with hL
  set s := Real.sqrt L with hs
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hspos : 0 < s := Real.sqrt_pos.mpr hLpos
  have hs1 : 1 ≤ s := by
    rw [hs, show (1:ℝ) = Real.sqrt 1 from (Real.sqrt_one).symm]; exact Real.sqrt_le_sqrt hL1
  have hss : s ^ 2 = L := Real.sq_sqrt hLpos.le
  have hsL : s ≤ L := by rw [← hss]; nlinarith only [hspos, hs1]
  have hT_eq : T = Real.exp s := hT
  have hexps : 0 < Real.exp s := Real.exp_pos s
  have hTpos : 0 < T := by rw [hT_eq]; exact hexps
  have hTge2 : (2:ℝ) ≤ T := by
    rw [hT_eq]
    exact le_trans (le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)) (Real.exp_le_exp.mpr hs1)
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hqR1 : (1:ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hqpos : (0:ℝ) < (q : ℝ) := by linarith
  set w : ℝ := a / (2 * s) with hwdef
  set σ₀ : ℝ := 1 - a / s with hσ₀def
  have hwpos : 0 < w := by rw [hwdef]; positivity
  have h2w : 2 * w = a / s := by rw [hwdef]; field_simp
  have hasa : a / s ≤ a := div_le_self ha.le hs1
  have hw_bound : w ≤ 1 / 60000 := by linarith only [hasa, h2w, hadef, hc₀'3750]
  have hσ₀_2w : σ₀ = 1 - 2 * w := by rw [hσ₀def, ← h2w]
  have hσ₀1 : σ₀ < 1 := by rw [hσ₀_2w]; linarith [hwpos]
  have hσ₀lo : 9 / 10 ≤ σ₀ := by rw [hσ₀_2w]; linarith [hw_bound]
  have hσ₀w : 9 / 10 ≤ σ₀ - w := by rw [hσ₀_2w]; linarith [hw_bound]
  have hσ₀dec : σ₀ ≤ 1 - a / s := le_of_eq hσ₀def
  have hσ₀w1 : σ₀ + w ≤ 1 := by rw [hσ₀_2w]; linarith [hwpos]
  have hlogq : Real.log (q : ℝ) ≤ 2 * s := by
    have hmono : Real.log (q : ℝ) ≤ Real.log ((q : ℝ) * (T + 4)) := by
      apply Real.log_le_log hqpos
      linarith only [mul_nonneg hqpos.le (show (0 : ℝ) ≤ T + 3 by linarith)]
    linarith [hmono, hq]
  have hzfζ : ∀ ρ : ℂ, riemannZeta ρ = 0 → σ₀ - w ≤ ρ.re → ρ.re ≤ 1 → |ρ.im| ≤ T + 2 → False := by
    intro ρ hρ0 hρre1 _hρre2 hρim
    have hρhalf : 1 / 2 ≤ ρ.re := by linarith [hρre1, hσ₀w]
    have hb2 := dispatch_zeta_re_le hc₃pos hc₃ q hq1 hspos hq hρ0 hρhalf hρim
    have hc3_3a : 3 * a < c₃ := by rw [hadef]; linarith only [hc₀'c₃, hc₃pos]
    have h3ac : 3 * a / (2 * s) < c₃ / (2 * s) := by
      rw [div_lt_div_iff_of_pos_right (by positivity : (0:ℝ) < 2 * s)]; exact hc3_3a
    have hσ₀wval : σ₀ - w = 1 - 3 * a / (2 * s) := by rw [hσ₀def, hwdef]; ring
    linarith [hρre1, hb2, hσ₀wval, h3ac]
  set L0 : ℝ := Real.log (4 * M0zeta T) with hL0def
  have hL0_9s : L0 ≤ 9 * s := logM0_le hs1 hT_eq
  have hL0nn : 0 ≤ L0 := by
    rw [hL0def]; apply Real.log_nonneg
    have : (1:ℝ) ≤ M0zeta T := one_le_M0zeta T
    linarith
  set B0 : ℝ := 120 * L0 + L0 / Real.log (7 / 6) / w + 2 * Real.log (q : ℝ) + 1 / w with hB0def
  have hB0nn : 0 ≤ B0 := by
    rw [hB0def]
    have hlq : (0:ℝ) ≤ Real.log (q : ℝ) := Real.log_nonneg hqR1
    positivity
  have hB0s : B0 ≤ Kb₀ * L := by
    have hB0form : B0 = 120 * L0 + 2 * s * L0 / (a * Real.log (7 / 6)) + 2 * Real.log (q : ℝ)
        + 2 * s / a := by rw [hB0def, hwdef]; field_simp
    have ht1 : 120 * L0 ≤ 1080 * L := by linarith only [hL0_9s, hsL]
    have ht2 : 2 * s * L0 / (a * Real.log (7 / 6)) ≤ 18 * L / (a * Real.log (7 / 6)) := by
      rw [div_le_div_iff_of_pos_right hden]; rw [← hss]; nlinarith [hL0_9s, hs1, hL0nn]
    have ht3 : 2 * Real.log (q : ℝ) ≤ 4 * L := by linarith only [hlogq, hsL]
    have ht4 : 2 * s / a ≤ 2 * L / a := by
      rw [div_le_div_iff_of_pos_right ha]; linarith [hsL]
    rw [hB0form, hKb₀def]
    have hsplit : (1080 + 18 / (a * Real.log (7 / 6)) + 4 + 2 / a) * L
        = 1080 * L + 18 * L / (a * Real.log (7 / 6)) + 4 * L + 2 * L / a := by field_simp
    rw [hsplit]; linarith [ht1, ht2, ht3, ht4]
  exact le_trans
    (psi1_contour_shift_trivchar_full q hx hTge2 hwpos hσ₀w hσ₀1 hσ₀w1 hzfζ)
    (hE hx hT hσ₀lo hσ₀dec hB0nn hB0s)
end Salt.SW
end


-- Salt.SW.Psi1Transfer
section
namespace Salt.SW
open Salt.LS ArithmeticFunction Finset
theorem sum_vonMangoldt_multiples_le_log {p : ℕ} (hp : p.Prime) {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (if p ∣ n then vonMangoldt n else 0) ≤ Real.log x := by
  set m := ⌊x⌋₊ with hm
  have hxpos : (0 : ℝ) ≤ x := le_trans zero_le_one hx
  have hm1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast hx)
  have hm0 : m ≠ 0 := by omega
  set K := Nat.log p m with hK
  have hpK_le : p ^ K ≤ m := Nat.pow_log_le_self p hm0
  have hsub : (p ^ K).divisors ⊆ Finset.Icc 1 m := by
    intro d hd
    rw [Finset.mem_Icc]
    refine ⟨Nat.pos_of_mem_divisors hd, ?_⟩
    exact le_trans (Nat.le_of_dvd (pow_pos hp.pos K) (Nat.dvd_of_mem_divisors hd)) hpK_le
  have hzero : ∀ n ∈ Finset.Icc 1 m, n ∉ (p ^ K).divisors →
      (if p ∣ n then vonMangoldt n else 0) = 0 := by
    intro n hn hnd
    by_cases hpn : p ∣ n
    · rw [if_pos hpn]
      by_contra hΛ
      apply hnd
      obtain ⟨r, k, hr, hk, hrk⟩ := vonMangoldt_ne_zero_iff.mp hΛ
      have hrp : r.Prime := Nat.prime_iff.mpr hr
      have hpr : p = r :=
        (Nat.prime_dvd_prime_iff_eq hp hrp).mp (hp.dvd_of_dvd_pow (hrk ▸ hpn))
      have hnpk : n = p ^ k := by rw [hpr, hrk]
      have hkK : k ≤ K := by
        rw [hK]
        exact (Nat.le_log_iff_pow_le hp.one_lt hm0).mpr (hnpk ▸ (Finset.mem_Icc.mp hn).2)
      exact (Nat.mem_divisors_prime_pow hp K).mpr ⟨k, hkK, hnpk⟩
    · rw [if_neg hpn]
  rw [← Finset.sum_subset hsub hzero]
  have hcongr : ∑ d ∈ (p ^ K).divisors, (if p ∣ d then vonMangoldt d else 0)
      = ∑ d ∈ (p ^ K).divisors, vonMangoldt d := by
    refine Finset.sum_congr rfl (fun d hd => ?_)
    obtain ⟨j, hjK, rfl⟩ := (Nat.mem_divisors_prime_pow hp K).mp hd
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · rw [pow_zero, if_neg (by simp [Nat.dvd_one, hp.ne_one]), vonMangoldt_apply_one]
    · rw [if_pos (dvd_pow_self p hjpos.ne')]
  rw [hcongr, vonMangoldt_sum]
  have hle : ((p ^ K : ℕ) : ℝ) ≤ x :=
    le_trans (by exact_mod_cast hpK_le) (Nat.floor_le hxpos)
  exact Real.log_le_log (by exact_mod_cast pow_pos hp.pos K) hle
theorem norm_char_sub_primitiveCharacter_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (n : ℕ) :
    ‖χ (n : ZMod q) - χ.primitiveCharacter (n : ZMod χ.conductor)‖
      ≤ (if Nat.Coprime n q then (0 : ℝ) else 1) := by
  by_cases hcop : Nat.Coprime n q
  · rw [if_pos hcop]
    have h := χ.primitiveCharacter_apply_of_isCoprime (a := (n : ℤ)) hcop.isCoprime
    simp only [Int.cast_natCast] at h
    rw [← h, sub_self, norm_zero]
  · rw [if_neg hcop]
    have hnu : ¬ IsUnit (n : ZMod q) := fun h => hcop ((ZMod.isUnit_iff_coprime n q).mp h)
    rw [MulChar.map_nonunit χ hnu, zero_sub, norm_neg]
    exact χ.primitiveCharacter.norm_le_one _
theorem sum_vonMangoldt_not_coprime_le {q : ℕ} [NeZero q] {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (if Nat.Coprime n q then (0 : ℝ) else vonMangoldt n)
      ≤ (q.primeFactors.card : ℝ) * Real.log x := by
  have hq0 : q ≠ 0 := NeZero.ne q
  have hnn : ∀ (p' k : ℕ), (0 : ℝ) ≤ if p' ∣ k then vonMangoldt k else 0 := by
    intro p' k; split_ifs with h
    · exact vonMangoldt_nonneg
    · exact le_refl 0
  have hpt : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
      (if Nat.Coprime n q then (0 : ℝ) else vonMangoldt n)
        ≤ ∑ p ∈ q.primeFactors, (if p ∣ n then vonMangoldt n else 0) := by
    intro n _
    by_cases hcop : Nat.Coprime n q
    · rw [if_pos hcop]
      exact Finset.sum_nonneg (fun p _ => hnn p n)
    · rw [if_neg hcop]
      have hg1 : Nat.gcd n q ≠ 1 := hcop
      have hpp : (Nat.gcd n q).minFac.Prime := Nat.minFac_prime hg1
      have hpg : (Nat.gcd n q).minFac ∣ Nat.gcd n q := Nat.minFac_dvd _
      have hpn : (Nat.gcd n q).minFac ∣ n := hpg.trans (Nat.gcd_dvd_left n q)
      have hpq : (Nat.gcd n q).minFac ∣ q := hpg.trans (Nat.gcd_dvd_right n q)
      have hpmem : (Nat.gcd n q).minFac ∈ q.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hpp, hpq, hq0⟩
      calc vonMangoldt n
          = (if (Nat.gcd n q).minFac ∣ n then vonMangoldt n else 0) := (if_pos hpn).symm
        _ ≤ ∑ p ∈ q.primeFactors, (if p ∣ n then vonMangoldt n else 0) :=
            Finset.single_le_sum (fun p _ => hnn p n) hpmem
  calc ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (if Nat.Coprime n q then (0 : ℝ) else vonMangoldt n)
      ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ p ∈ q.primeFactors, (if p ∣ n then vonMangoldt n else 0) :=
        Finset.sum_le_sum hpt
    _ = ∑ p ∈ q.primeFactors, ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (if p ∣ n then vonMangoldt n else 0) :=
        Finset.sum_comm
    _ ≤ ∑ _p ∈ q.primeFactors, Real.log x :=
        Finset.sum_le_sum (fun p hp =>
          sum_vonMangoldt_multiples_le_log (Nat.prime_of_mem_primeFactors hp) hx)
    _ = (q.primeFactors.card : ℝ) * Real.log x := by
        rw [Finset.sum_const, nsmul_eq_mul]
theorem psi1_transfer {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 1 ≤ x) :
    ‖psi1Chi x χ - psi1Chi x χ.primitiveCharacter‖
      ≤ (q.primeFactors.card : ℝ) * Real.log x * x := by
  have hxpos : (0 : ℝ) ≤ x := le_trans zero_le_one hx
  have hcomb : psi1Chi x χ - psi1Chi x χ.primitiveCharacter
      = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          (vonMangoldt n : ℂ) * (χ (n : ZMod q) - χ.primitiveCharacter (n : ZMod χ.conductor))
            * ((x : ℂ) - n) := by
    simp only [psi1Chi]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun n _ => by ring)
  rw [hcomb]
  calc ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          (vonMangoldt n : ℂ) * (χ (n : ZMod q) - χ.primitiveCharacter (n : ZMod χ.conductor))
            * ((x : ℂ) - n)‖
      ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ‖(vonMangoldt n : ℂ) * (χ (n : ZMod q) - χ.primitiveCharacter (n : ZMod χ.conductor))
            * ((x : ℂ) - n)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          vonMangoldt n * (if Nat.Coprime n q then (0 : ℝ) else 1) * x := by
        refine Finset.sum_le_sum (fun n hn => ?_)
        have hnx : (n : ℝ) ≤ x :=
          le_trans (by exact_mod_cast (Finset.mem_Icc.mp hn).2) (Nat.floor_le hxpos)
        have hxn0 : 0 ≤ x - (n : ℝ) := by linarith
        rw [norm_mul, norm_mul]
        have hΛnorm : ‖(vonMangoldt n : ℂ)‖ = vonMangoldt n := by
          rw [Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
        have hxnnorm : ‖((x : ℂ) - (n : ℂ))‖ = x - n := by
          rw [show ((x : ℂ) - (n : ℂ)) = (((x - n : ℝ)) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_of_nonneg hxn0]
        rw [hΛnorm, hxnnorm]
        have hind : 0 ≤ (if Nat.Coprime n q then (0 : ℝ) else 1) := by
          split_ifs <;> norm_num
        have h1 : vonMangoldt n
              * ‖χ (n : ZMod q) - χ.primitiveCharacter (n : ZMod χ.conductor)‖ * (x - n)
            ≤ vonMangoldt n * (if Nat.Coprime n q then (0 : ℝ) else 1) * (x - n) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (norm_char_sub_primitiveCharacter_le χ n)
              vonMangoldt_nonneg) hxn0
        exact le_trans h1 (mul_le_mul_of_nonneg_left (by linarith)
          (mul_nonneg vonMangoldt_nonneg hind))
    _ = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (if Nat.Coprime n q then (0 : ℝ) else vonMangoldt n) * x := by
        refine Finset.sum_congr rfl (fun n _ => ?_)
        split_ifs <;> ring
    _ = (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (if Nat.Coprime n q then (0 : ℝ) else vonMangoldt n)) * x := by
        rw [Finset.sum_mul]
    _ ≤ (q.primeFactors.card : ℝ) * Real.log x * x :=
        mul_le_mul_of_nonneg_right (sum_vonMangoldt_not_coprime_le hx) hxpos
theorem psi1Chi_one_primitive {q : ℕ} [NeZero q] (x : ℝ) :
    psi1Chi x ((1 : DirichletCharacter ℂ q).primitiveCharacter)
      = psi1Chi x (1 : DirichletCharacter ℂ 1) := by
  have key : ∀ (m : ℕ), m = 1 →
      psi1Chi x (1 : DirichletCharacter ℂ m) = psi1Chi x (1 : DirichletCharacter ℂ 1) := by
    intro m h; subst h; rfl
  rw [DirichletCharacter.primitiveCharacter_one]
  exact key _ DirichletCharacter.conductor_one
theorem psi1_transfer_one {q : ℕ} [NeZero q] {x : ℝ} (hx : 1 ≤ x) :
    ‖psi1Chi x (1 : DirichletCharacter ℂ q) - psi1Chi x (1 : DirichletCharacter ℂ 1)‖
      ≤ (q.primeFactors.card : ℝ) * Real.log x * x := by
  have h := psi1_transfer (1 : DirichletCharacter ℂ q) hx
  rwa [psi1Chi_one_primitive] at h
end Salt.SW
end

-- Salt.BV.Defs
section
open Salt.LS
namespace Salt.BV
def SiegelWalfisz : Prop :=
  ∀ A C : ℝ, 0 < A → 0 < C → ∃ K : ℝ, 0 ≤ K ∧ ∀ x q a : ℕ, 2 ≤ x →
    0 < q → ((q : ℝ) ≤ (Real.log x) ^ C) → Nat.Coprime a q →
    |psiAP x q a - (x : ℝ) / q.totient| ≤ K * x / (Real.log x) ^ A
lemma siegelWalfisz_mono (hSW : SiegelWalfisz) {A C A' : ℝ} (hA : 0 < A)
    (hC : 0 < C) (_hA' : 0 < A') (hle : A' ≤ A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x q a : ℕ, 2 ≤ x → 1 ≤ Real.log x → 0 < q →
      ((q : ℝ) ≤ (Real.log x) ^ C) → Nat.Coprime a q →
      |psiAP x q a - (x : ℝ) / q.totient| ≤ K * x / (Real.log x) ^ A' := by
  obtain ⟨K, hK0, hK⟩ := hSW A C hA hC
  refine ⟨K, hK0, fun x q a hx hlogx hq hqc hcop => ?_⟩
  have hbound := hK x q a hx hq hqc hcop
  have hlogxpos : 0 < Real.log x := by linarith
  have hmono : (Real.log x) ^ A' ≤ (Real.log x) ^ A :=
    Real.rpow_le_rpow_of_exponent_le hlogx hle
  have hnum : 0 ≤ K * (x : ℝ) := mul_nonneg hK0 (by positivity)
  exact hbound.trans (div_le_div_of_nonneg_left hnum (Real.rpow_pos_of_pos hlogxpos A') hmono)
lemma psiAP_one (x a : ℕ) : psiAP x 1 a = psiTot x := by
  unfold psiAP psiTot
  congr 1
  apply Finset.filter_true_of_mem
  intro n _
  simp [Nat.mod_one]
lemma siegelWalfisz_psiTot (hSW : SiegelWalfisz) {A : ℝ} (hA : 0 < A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℕ, 3 ≤ x →
      |psiTot x - (x : ℝ)| ≤ K * x / (Real.log x) ^ A := by
  obtain ⟨K, hK0, hK⟩ := hSW A 1 hA one_pos
  refine ⟨K, hK0, fun x hx => ?_⟩
  have hx2 : 2 ≤ x := by omega
  have hxR : (3 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hlog1 : 1 ≤ Real.log x := by
    rw [show (1 : ℝ) = Real.log (Real.exp 1) by rw [Real.log_exp]]
    apply Real.log_le_log (Real.exp_pos 1)
    calc Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
      _ ≤ (x : ℝ) := hxR
  have hqcond : ((1 : ℕ) : ℝ) ≤ (Real.log x) ^ (1 : ℝ) := by
    simp only [Nat.cast_one, Real.rpow_one]
    exact hlog1
  have hbound := hK x 1 0 hx2 one_pos hqcond (Nat.coprime_one_right 0)
  simpa [psiAP_one, Nat.totient_one] using hbound
lemma coprime_mod_left (a q : ℕ) : Nat.Coprime a q ↔ Nat.Coprime (a % q) q :=
  (ZMod.coprime_mod_iff_coprime a q).symm
end Salt.BV
end

-- Salt.SW.Fold
section
open Complex Filter DirichletCharacter Asymptotics
open scoped Topology
namespace Salt.SW
theorem log_rpow_mul_exp_neg_sqrt_tendsto (p b : ℝ) (hb : 0 < b) :
    Tendsto (fun x : ℝ => (Real.log x) ^ p * Real.exp (-(b * Real.sqrt (Real.log x))))
      atTop (𝓝 0) := by
  have hsqrtlog : Tendsto (fun x : ℝ => Real.sqrt (Real.log x)) atTop atTop := by
    have hsqrt : Tendsto (fun x : ℝ => Real.sqrt x) atTop atTop := by
      have := tendsto_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)
      simpa only [← Real.sqrt_eq_rpow] using this
    exact hsqrt.comp Real.tendsto_log_atTop
  have h0 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * p) b hb
  refine (h0.comp hsqrtlog).congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have hLnn : (0:ℝ) ≤ Real.log x := Real.log_nonneg hx
  simp only [Function.comp_apply]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hLnn, neg_mul]
  congr 2
  ring
theorem log_rpow_div_tendsto (p : ℝ) :
    Tendsto (fun x : ℝ => (Real.log x) ^ p / x) atTop (𝓝 0) := by
  have h0 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p 1 (by norm_num)
  refine (h0.comp Real.tendsto_log_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  simp only [Function.comp_apply]
  rw [neg_one_mul, Real.exp_neg, Real.exp_log hx, div_eq_mul_inv]
theorem smallness_base {C : ℝ} (hC : 0 < C) :
    ∀ᶠ L : ℝ in atTop, C * Real.log L + Real.log 2 ≤ Real.sqrt L := by
  have hlit : (Real.log : ℝ → ℝ) =o[atTop] (fun x => x ^ (1/2 : ℝ)) :=
    isLittleO_log_rpow_atTop (by norm_num)
  have h1 : ∀ᶠ L : ℝ in atTop, ‖Real.log L‖ ≤ (1/(2*C)) * ‖L ^ (1/2:ℝ)‖ :=
    hlit.def (by positivity)
  have h2 : ∀ᶠ L : ℝ in atTop, Real.log 2 ≤ (1/2) * Real.sqrt L := by
    have hst : Tendsto (fun L : ℝ => (1/2) * Real.sqrt L) atTop atTop := by
      have hsqrt : Tendsto (fun x : ℝ => Real.sqrt x) atTop atTop := by
        have := tendsto_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)
        simpa only [← Real.sqrt_eq_rpow] using this
      exact hsqrt.const_mul_atTop (by norm_num)
    exact hst.eventually_ge_atTop _
  filter_upwards [h1, h2, eventually_ge_atTop (1:ℝ)] with L hL1 hL2 hLge
  have hsqeq : L ^ (1/2:ℝ) = Real.sqrt L := (Real.sqrt_eq_rpow L).symm
  have hlognn : 0 ≤ Real.log L := Real.log_nonneg hLge
  have hsqnn : 0 ≤ Real.sqrt L := Real.sqrt_nonneg L
  rw [Real.norm_of_nonneg hlognn, hsqeq, Real.norm_of_nonneg hsqnn] at hL1
  have hkey : C * Real.log L ≤ (1/2) * Real.sqrt L := by
    have h3 := mul_le_mul_of_nonneg_left hL1 hC.le
    rw [← mul_assoc] at h3
    have hCC : C * (1/(2*C)) = 1/2 := by field_simp
    rw [hCC] at h3
    linarith
  linarith
theorem primeFactors_card_le_self (q : ℕ) [NeZero q] : (q.primeFactors.card : ℝ) ≤ q := by
  have hsub : q.primeFactors ⊆ Finset.Icc 1 q := by
    intro p hp
    rw [Finset.mem_Icc]
    have hpp := Nat.prime_of_mem_primeFactors hp
    exact ⟨hpp.one_lt.le,
      Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) (Nat.dvd_of_mem_primeFactors hp)⟩
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hc
  have hle : q.primeFactors.card ≤ q := by omega
  exact_mod_cast hle
theorem card_dirichletCharacter_le (q : ℕ) [NeZero q] :
    (Fintype.card (DirichletCharacter ℂ q) : ℝ) ≤ q := by
  have h1 : Nat.card (DirichletCharacter ℂ q) = q.totient :=
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  rw [Nat.card_eq_fintype_card] at h1
  rw [show Fintype.card (DirichletCharacter ℂ q) = q.totient from h1]
  exact_mod_cast Nat.totient_le q
theorem norm_exc_term (x β : ℝ) (hx : 0 < x) (hβ : 0 < β) :
    ‖(x : ℂ) ^ ((β : ℂ) + 1) / ((β : ℂ) * ((β : ℂ) + 1))‖
      = x ^ (β + 1) / (β * (β + 1)) := by
  have hnum : ‖(x:ℂ)^((β:ℂ)+1)‖ = x^(β+1) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp
  have hden : ‖(β:ℂ)*((β:ℂ)+1)‖ = β*(β+1) := by
    rw [norm_mul]
    have h1 : ‖(β:ℂ)‖ = β := by rw [Complex.norm_real, Real.norm_of_nonneg hβ.le]
    have h2 : ‖(β:ℂ)+1‖ = β+1 := by
      rw [show (β:ℂ)+1 = ((β+1:ℝ):ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    rw [h1, h2]
  rw [norm_div, hnum, hden]
set_option maxHeartbeats 1600000 in
theorem psi1AP_main_bound (hs : _root_.OMA_H1_H1_prop) (hc : _root_.OMA_H1_H2_prop) : ∀ A C : ℝ, 0 < A → 0 < C → ∃ K x₀ : ℝ, 0 < K ∧
    ∀ (q : ℕ) [NeZero q] {a : ℕ}, a < q → Nat.Coprime q a → ∀ {x : ℝ}, x₀ ≤ x →
      (q : ℝ) ≤ (Real.log x) ^ C →
      |(q.totient : ℝ) * psi1AP x q a - x ^ 2 / 2| ≤ K * x ^ 2 / (Real.log x) ^ A := by
  intro A C hA hC
  have hCne : C ≠ 0 := ne_of_gt hC
  set ε : ℝ := 1 / (4 * C) with hεdef
  have hεpos : 0 < ε := by rw [hεdef]; positivity
  have hCε : C * ε = 1 / 4 := by rw [hεdef]; field_simp
  obtain ⟨Cₛ, hCₛpos, hCₛ⟩ := hs ε hεpos
  obtain ⟨cc, Kc, hccpos, hKcpos, hchar⟩ := hc.1
  obtain ⟨ct, Kt, hctpos, hKtpos, htriv⟩ := hc.2
  set c5 : ℝ := min (min cc ct) Cₛ with hc5def
  have hc5pos : 0 < c5 := lt_min (lt_min hccpos hctpos) hCₛpos
  have hc5cc : c5 ≤ cc := le_trans (min_le_left _ _) (min_le_left _ _)
  have hc5ct : c5 ≤ ct := le_trans (min_le_left _ _) (min_le_right _ _)
  have hc5Cs : c5 ≤ Cₛ := min_le_right _ _
  set Kbig : ℝ := max Kc Kt with hKbigdef
  have hKbigpos : 0 < Kbig := lt_of_lt_of_le hKcpos (le_max_left _ _)
  have hKcKbig : Kc ≤ Kbig := le_max_left _ _
  have hKtKbig : Kt ≤ Kbig := le_max_right _ _
  have hTA : Tendsto (fun x : ℝ => (2 * Kbig + 1) * (Real.log x) ^ (C + A)
      * Real.exp (-(c5 * Real.sqrt (Real.log x)))) atTop (𝓝 0) := by
    have := (log_rpow_mul_exp_neg_sqrt_tendsto (C + A) c5 hc5pos).const_mul (2 * Kbig + 1)
    simpa only [mul_zero, mul_assoc] using this
  have hEvA : ∀ᶠ x : ℝ in atTop, (2 * Kbig + 1) * (Real.log x) ^ (C + A)
      * Real.exp (-(c5 * Real.sqrt (Real.log x))) ≤ 1 / 2 :=
    ((tendsto_order.1 hTA).2 (1/2) (by norm_num)).mono (fun x h => h.le)
  have hEvB : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ (2 * C + 1 + A) / x ≤ 1 / 2 :=
    ((tendsto_order.1 (log_rpow_div_tendsto (2 * C + 1 + A))).2 (1/2) (by norm_num)).mono
      (fun x h => h.le)
  have hSmallEv : ∀ᶠ x : ℝ in atTop,
      C * Real.log (Real.log x) + Real.log 2 ≤ Real.sqrt (Real.log x) :=
    Real.tendsto_log_atTop.eventually (smallness_base hC)
  have hLog4Ev : ∀ᶠ x : ℝ in atTop, (4:ℝ) ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (4:ℝ))
  obtain ⟨x₀, hx₀⟩ := (hEvA.and (hEvB.and (hSmallEv.and (hLog4Ev.and (eventually_ge_atTop (3:ℝ)))))
    ).exists_forall_of_atTop
  refine ⟨1, x₀, one_pos, ?_⟩
  intro q iq a ha hcop x hxx hqLC
  obtain ⟨hEvA', hEvB', hSmall', hLog4', hX3'⟩ := hx₀ x hxx
  have hxpos : 0 < x := by linarith
  have hLogpos : 0 < Real.log x := by linarith
  have hLognn : 0 ≤ Real.log x := le_of_lt hLogpos
  have hLog1 : 1 ≤ Real.log x := by linarith
  have hspos : 0 < Real.sqrt (Real.log x) := Real.sqrt_pos.mpr hLogpos
  have hLApos : 0 < (Real.log x) ^ A := Real.rpow_pos_of_pos hLogpos A
  have hLC1 : 1 ≤ (Real.log x) ^ C := by
    have := Real.rpow_le_rpow (zero_le_one) hLog1 hC.le; rwa [Real.one_rpow] at this
  have hqpos_nat : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hq1 : 1 ≤ q := hqpos_nat
  have hqpos : 0 < (q:ℝ) := by exact_mod_cast hqpos_nat
  have hqR1 : (1:ℝ) ≤ (q:ℝ) := by exact_mod_cast hq1
  set T : ℝ := Real.exp (Real.sqrt (Real.log x)) with hTdef
  have hTpos : 0 < T := by rw [hTdef]; exact Real.exp_pos _
  have hs2 : (2:ℝ) ≤ Real.sqrt (Real.log x) := by
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num]; exact Real.sqrt_sq (by norm_num)
    calc (2:ℝ) = Real.sqrt 4 := h4.symm
      _ ≤ Real.sqrt (Real.log x) := Real.sqrt_le_sqrt (by linarith)
  have hexp2 : (4:ℝ) ≤ Real.exp 2 := by
    have h := Real.exp_one_gt_d9
    have he : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [h, Real.exp_pos 1]
  have hTge4 : (4:ℝ) ≤ T := by
    rw [hTdef]
    exact le_trans hexp2 (Real.exp_le_exp.mpr hs2)
  have hsmall : Real.log ((q:ℝ) * (T + 4)) ≤ 2 * Real.sqrt (Real.log x) := by
    have hlogmul : Real.log ((q:ℝ) * (T + 4)) = Real.log q + Real.log (T + 4) :=
      Real.log_mul hqpos.ne' (by positivity)
    have hlogq : Real.log q ≤ C * Real.log (Real.log x) := by
      calc Real.log q ≤ Real.log ((Real.log x) ^ C) := Real.log_le_log hqpos hqLC
        _ = C * Real.log (Real.log x) := Real.log_rpow hLogpos C
    have hlogT4 : Real.log (T + 4) ≤ Real.log 2 + Real.sqrt (Real.log x) := by
      have hT2T : T + 4 ≤ 2 * T := by linarith
      calc Real.log (T + 4) ≤ Real.log (2 * T) := Real.log_le_log (by positivity) hT2T
        _ = Real.log 2 + Real.log T := Real.log_mul (by norm_num) (ne_of_gt hTpos)
        _ = Real.log 2 + Real.sqrt (Real.log x) := by rw [hTdef, Real.log_exp]
    rw [hlogmul]; linarith [hlogq, hlogT4, hSmall']
  have hau : IsUnit (a : ZMod q) := by rw [ZMod.isUnit_iff_coprime]; exact hcop.symm
  have hLC2 : ((Real.log x) ^ C) ^ 2 = (Real.log x) ^ (2 * C) := by
    rw [← Real.rpow_natCast ((Real.log x) ^ C) 2, ← Real.rpow_mul hLognn]
    congr 1; push_cast; ring
  have hpsi1_bound : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖psi1Chi x χ‖ ≤ (Kbig + 1) * x ^ 2 * Real.exp (-(c5 * Real.sqrt (Real.log x)))
        + (q:ℝ) * Real.log x * x := by
    intro χ hχ1
    haveI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    have hχp_prim : χ.primitiveCharacter.IsPrimitive := χ.primitiveCharacter_isPrimitive
    have hχp_ne1 : χ.primitiveCharacter ≠ 1 := fun h =>
      hχ1 (by rw [← changeLevel_primitiveCharacter χ, h, changeLevel_one])
    have hcond_le : χ.conductor ≤ q := Nat.le_of_dvd hqpos_nat χ.conductor_dvd_level
    have hcondR : (χ.conductor : ℝ) ≤ (q:ℝ) := by exact_mod_cast hcond_le
    have hcondpos : 0 < (χ.conductor : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne χ.conductor)
    have hsmall_p : Real.log ((χ.conductor : ℝ) * (T + 4)) ≤ 2 * Real.sqrt (Real.log x) := by
      have hmono : Real.log ((χ.conductor : ℝ) * (T + 4)) ≤ Real.log ((q:ℝ) * (T + 4)) :=
        Real.log_le_log (mul_pos hcondpos (by linarith [hTge4]))
          (mul_le_mul_of_nonneg_right hcondR (by linarith [hTge4]))
      linarith [hmono, hsmall]
    have hdisp := hchar χ.conductor χ.primitiveCharacter hχp_prim hχp_ne1 hX3' hTdef hsmall_p
    have hchip_bound : ‖psi1Chi x χ.primitiveCharacter‖
        ≤ (Kbig + 1) * x ^ 2 * Real.exp (-(c5 * Real.sqrt (Real.log x))) := by
      rcases hdisp with hclean | ⟨β₁, hz, _horder, hsq, ⟨hβlo, hβhi⟩, _hβwin, hbnd⟩
      ·
        calc ‖psi1Chi x χ.primitiveCharacter‖
            ≤ Kc * x ^ 2 * Real.exp (-(cc * Real.sqrt (Real.log x))) := hclean
          _ ≤ (Kbig + 1) * x ^ 2 * Real.exp (-(c5 * Real.sqrt (Real.log x))) := by
              apply mul_le_mul
              · apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              · exact Real.exp_le_exp.mpr (by nlinarith [hc5cc, hspos])
              · positivity
              · positivity
      ·
        have hβpos : 0 < β₁ := by linarith
        have hsieg := hCₛ χ.conductor χ.primitiveCharacter hχp_prim hsq hχp_ne1 hz hβhi
        have h1mβ : Cₛ / (χ.conductor : ℝ) ^ ε ≤ 1 - β₁ := by linarith [hsieg]
        have hcondge1 : (1:ℝ) ≤ (χ.conductor : ℝ) := by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne χ.conductor)
        have hfεpos : 0 < (χ.conductor : ℝ) ^ ε := Real.rpow_pos_of_pos (by linarith) ε
        have hfε : (χ.conductor : ℝ) ^ ε ≤ (Real.log x) ^ ((1:ℝ)/4) := by
          calc (χ.conductor : ℝ) ^ ε ≤ (q:ℝ) ^ ε :=
                Real.rpow_le_rpow (by linarith) hcondR hεpos.le
            _ ≤ ((Real.log x) ^ C) ^ ε := Real.rpow_le_rpow (by positivity) hqLC hεpos.le
            _ = (Real.log x) ^ (C * ε) := (Real.rpow_mul hLognn C ε).symm
            _ = (Real.log x) ^ ((1:ℝ)/4) := by rw [hCε]
        have hL14pos : 0 < (Real.log x) ^ ((1:ℝ)/4) := Real.rpow_pos_of_pos hLogpos _
        have h1mβ2 : Cₛ / (Real.log x) ^ ((1:ℝ)/4) ≤ 1 - β₁ := by
          have hle : Cₛ / (Real.log x) ^ ((1:ℝ)/4) ≤ Cₛ / (χ.conductor : ℝ) ^ ε := by
            gcongr
          linarith [hle, h1mβ]
        have hsLL : Real.log x / (Real.log x) ^ ((1:ℝ)/4) = (Real.log x) ^ ((3:ℝ)/4) := by
          rw [show (3:ℝ)/4 = 1 - 1/4 by norm_num, Real.rpow_sub hLogpos, Real.rpow_one]
        have hCₛL : Cₛ / (Real.log x) ^ ((1:ℝ)/4) * Real.log x
            = Cₛ * (Real.log x) ^ ((3:ℝ)/4) := by
          rw [div_mul_eq_mul_div, mul_div_assoc, hsLL]
        have h34 : Real.sqrt (Real.log x) ≤ (Real.log x) ^ ((3:ℝ)/4) := by
          rw [Real.sqrt_eq_rpow]
          exact Real.rpow_le_rpow_of_exponent_le hLog1 (by norm_num)
        have hstep : Cₛ * Real.sqrt (Real.log x) ≤ (1 - β₁) * Real.log x := by
          calc Cₛ * Real.sqrt (Real.log x)
              ≤ Cₛ * (Real.log x) ^ ((3:ℝ)/4) := mul_le_mul_of_nonneg_left h34 hCₛpos.le
            _ = Cₛ / (Real.log x) ^ ((1:ℝ)/4) * Real.log x := hCₛL.symm
            _ ≤ (1 - β₁) * Real.log x := mul_le_mul_of_nonneg_right h1mβ2 hLognn
        have hden1 : (1:ℝ) ≤ β₁ * (β₁ + 1) := by nlinarith [hβlo]
        have hnorm_exc : ‖(x:ℂ) ^ ((β₁:ℂ) + 1) / ((β₁:ℂ) * ((β₁:ℂ) + 1))‖
            = x ^ (β₁ + 1) / (β₁ * (β₁ + 1)) := norm_exc_term x β₁ hxpos hβpos
        have hexc1 : ‖(x:ℂ) ^ ((β₁:ℂ) + 1) / ((β₁:ℂ) * ((β₁:ℂ) + 1))‖ ≤ x ^ (β₁ + 1) := by
          rw [hnorm_exc]; exact div_le_self (Real.rpow_nonneg hxpos.le _) hden1
        have hxβ : x ^ (β₁ + 1) = x ^ 2 * Real.exp (-((1 - β₁) * Real.log x)) := by
          rw [show β₁ + 1 = (2:ℝ) + (β₁ - 1) by ring, Real.rpow_add hxpos]
          congr 1
          · rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
          · rw [Real.rpow_def_of_pos hxpos]; congr 1; ring
        have hexc_le : ‖(x:ℂ) ^ ((β₁:ℂ) + 1) / ((β₁:ℂ) * ((β₁:ℂ) + 1))‖
            ≤ x ^ 2 * Real.exp (-(c5 * Real.sqrt (Real.log x))) := by
          have hxβ_le : x ^ (β₁ + 1) ≤ x ^ 2 * Real.exp (-(Cₛ * Real.sqrt (Real.log x))) := by
            rw [hxβ]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact Real.exp_le_exp.mpr (by linarith [hstep])
          have hstep2 : x ^ 2 * Real.exp (-(Cₛ * Real.sqrt (Real.log x)))
              ≤ x ^ 2 * Real.exp (-(c5 * Real.sqrt (Real.log x))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact Real.exp_le_exp.mpr (by nlinarith [hc5Cs, hspos])
          linarith [hexc1, hxβ_le, hstep2]
        have heq2 : psi1Chi x χ.primitiveCharacter
            = (psi1Chi x χ.primitiveCharacter
                + (x:ℂ) ^ ((β₁:ℂ) + 1) / ((β₁:ℂ) * ((β₁:ℂ) + 1)))
              - (x:ℂ) ^ ((β₁:ℂ) + 1) / ((β₁:ℂ) * ((β₁:ℂ) + 1)) := by abel
        calc ‖psi1Chi x χ.primitiveCharacter‖
            = ‖(psi1Chi x χ.primitiveCharacter
                  + (x:ℂ) ^ ((β₁:ℂ) + 1) / ((β₁:ℂ) * ((β₁:ℂ) + 1)))
                - (x:ℂ) ^ ((β₁:ℂ) + 1) / ((β₁:ℂ) * ((β₁:ℂ) + 1))‖ := by rw [← heq2]
          _ ≤ ‖psi1Chi x χ.primitiveCharacter
                  + (x:ℂ) ^ ((β₁:ℂ) + 1) / ((β₁:ℂ) * ((β₁:ℂ) + 1))‖
                + ‖(x:ℂ) ^ ((β₁:ℂ) + 1) / ((β₁:ℂ) * ((β₁:ℂ) + 1))‖ := norm_sub_le _ _
          _ ≤ Kc * x ^ 2 * Real.exp (-(cc * Real.sqrt (Real.log x)))
                + x ^ 2 * Real.exp (-(c5 * Real.sqrt (Real.log x))) := add_le_add hbnd hexc_le
          _ ≤ (Kbig + 1) * x ^ 2 * Real.exp (-(c5 * Real.sqrt (Real.log x))) := by
              have hkc : Kc * x ^ 2 * Real.exp (-(cc * Real.sqrt (Real.log x)))
                  ≤ Kbig * x ^ 2 * Real.exp (-(c5 * Real.sqrt (Real.log x))) := by
                apply mul_le_mul
                · exact mul_le_mul_of_nonneg_right hKcKbig (by positivity)
                · exact Real.exp_le_exp.mpr (by nlinarith [hc5cc, hspos])
                · positivity
                · positivity
              nlinarith [hkc]
    have htransfer := psi1_transfer χ (by linarith : (1:ℝ) ≤ x)
    have htr2 : ‖psi1Chi x χ - psi1Chi x χ.primitiveCharacter‖ ≤ (q:ℝ) * Real.log x * x := by
      calc ‖psi1Chi x χ - psi1Chi x χ.primitiveCharacter‖
          ≤ (q.primeFactors.card : ℝ) * Real.log x * x := htransfer
        _ ≤ (q:ℝ) * Real.log x * x := by
            apply mul_le_mul_of_nonneg_right _ hxpos.le
            exact mul_le_mul_of_nonneg_right (primeFactors_card_le_self q) hLognn
    have heq1 : psi1Chi x χ.primitiveCharacter
        + (psi1Chi x χ - psi1Chi x χ.primitiveCharacter) = psi1Chi x χ := by abel
    calc ‖psi1Chi x χ‖
        = ‖psi1Chi x χ.primitiveCharacter
            + (psi1Chi x χ - psi1Chi x χ.primitiveCharacter)‖ := by rw [heq1]
      _ ≤ ‖psi1Chi x χ.primitiveCharacter‖
            + ‖psi1Chi x χ - psi1Chi x χ.primitiveCharacter‖ := norm_add_le _ _
      _ ≤ (Kbig + 1) * x ^ 2 * Real.exp (-(c5 * Real.sqrt (Real.log x)))
            + (q:ℝ) * Real.log x * x := add_le_add hchip_bound htr2
  have hχ0bound : ‖psi1Chi x (1 : DirichletCharacter ℂ q) - (x:ℂ) ^ 2 / 2‖
      ≤ Kbig * x ^ 2 * Real.exp (-(c5 * Real.sqrt (Real.log x))) := by
    calc ‖psi1Chi x (1 : DirichletCharacter ℂ q) - (x:ℂ) ^ 2 / 2‖
        ≤ Kt * x ^ 2 * Real.exp (-(ct * Real.sqrt (Real.log x))) := htriv q hX3' hTdef hsmall
      _ ≤ Kbig * x ^ 2 * Real.exp (-(c5 * Real.sqrt (Real.log x))) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_right hKtKbig (by positivity)
          · exact Real.exp_le_exp.mpr (by nlinarith [hc5ct, hspos])
          · positivity
          · positivity
  set Gval : ℝ := (Kbig + 1) * x ^ 2 * Real.exp (-(c5 * Real.sqrt (Real.log x)))
    + (q:ℝ) * Real.log x * x with hGvaldef
  have hGnn : 0 ≤ Gval := by rw [hGvaldef]; positivity
  have hsumbound : ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
        (starRingEnd ℂ) (χ (a : ZMod q)) * psi1Chi x χ‖ ≤ (q:ℝ) * Gval := by
    have hper : ∀ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
        ‖(starRingEnd ℂ) (χ (a : ZMod q)) * psi1Chi x χ‖ ≤ Gval := by
      intro χ hχ
      have hχ1 : χ ≠ 1 := Finset.ne_of_mem_erase hχ
      have hcoef : ‖(starRingEnd ℂ) (χ (a : ZMod q))‖ ≤ 1 := by
        rw [Complex.norm_conj]; exact DirichletCharacter.norm_le_one χ _
      calc ‖(starRingEnd ℂ) (χ (a : ZMod q)) * psi1Chi x χ‖
          = ‖(starRingEnd ℂ) (χ (a : ZMod q))‖ * ‖psi1Chi x χ‖ := norm_mul _ _
        _ ≤ 1 * ‖psi1Chi x χ‖ := mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
        _ = ‖psi1Chi x χ‖ := one_mul _
        _ ≤ Gval := hpsi1_bound χ hχ1
    calc ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
            (starRingEnd ℂ) (χ (a : ZMod q)) * psi1Chi x χ‖
        ≤ ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
            ‖(starRingEnd ℂ) (χ (a : ZMod q)) * psi1Chi x χ‖ := norm_sum_le _ _
      _ ≤ ∑ _χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), Gval := Finset.sum_le_sum hper
      _ = ((Finset.univ.erase (1 : DirichletCharacter ℂ q)).card : ℝ) * Gval := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (q:ℝ) * Gval := by
          apply mul_le_mul_of_nonneg_right _ hGnn
          calc ((Finset.univ.erase (1 : DirichletCharacter ℂ q)).card : ℝ)
              ≤ (Fintype.card (DirichletCharacter ℂ q) : ℝ) := by
                exact_mod_cast le_trans (Finset.card_erase_le)
                  (le_of_eq (Finset.card_univ))
            _ ≤ (q:ℝ) := card_dirichletCharacter_le q
  have hf1val : (starRingEnd ℂ) ((1 : DirichletCharacter ℂ q) (a : ZMod q))
      * psi1Chi x (1 : DirichletCharacter ℂ q) = psi1Chi x (1 : DirichletCharacter ℂ q) := by
    rw [MulChar.one_apply hau, map_one, one_mul]
  have hDnorm : |(q.totient : ℝ) * psi1AP x q a - x ^ 2 / 2|
      = ‖(q.totient : ℂ) * (psi1AP x q a : ℂ) - (x:ℂ) ^ 2 / 2‖ := by
    rw [show (q.totient : ℂ) * (psi1AP x q a : ℂ) - (x:ℂ) ^ 2 / 2
          = (((q.totient : ℝ) * psi1AP x q a - x ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
  have hmaster : ‖(q.totient : ℂ) * (psi1AP x q a : ℂ) - (x:ℂ) ^ 2 / 2‖
      ≤ Kbig * x ^ 2 * Real.exp (-(c5 * Real.sqrt (Real.log x))) + (q:ℝ) * Gval := by
    rw [← psi1_fold x ha hcop]
    calc ‖(∑ χ : DirichletCharacter ℂ q, (starRingEnd ℂ) (χ (a : ZMod q)) * psi1Chi x χ)
            - (x:ℂ) ^ 2 / 2‖
        = ‖(psi1Chi x (1 : DirichletCharacter ℂ q) - (x:ℂ) ^ 2 / 2)
            + ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
                (starRingEnd ℂ) (χ (a : ZMod q)) * psi1Chi x χ‖ := by
          rw [← Finset.add_sum_erase Finset.univ
            (fun χ => (starRingEnd ℂ) (χ (a : ZMod q)) * psi1Chi x χ)
            (Finset.mem_univ (1 : DirichletCharacter ℂ q))]
          rw [hf1val]; ring_nf
      _ ≤ ‖psi1Chi x (1 : DirichletCharacter ℂ q) - (x:ℂ) ^ 2 / 2‖
            + ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
                (starRingEnd ℂ) (χ (a : ZMod q)) * psi1Chi x χ‖ := norm_add_le _ _
      _ ≤ Kbig * x ^ 2 * Real.exp (-(c5 * Real.sqrt (Real.log x))) + (q:ℝ) * Gval :=
          add_le_add hχ0bound hsumbound
  rw [hDnorm]
  refine le_trans hmaster ?_
  have hbound1 : Kbig * x ^ 2 * Real.exp (-(c5 * Real.sqrt (Real.log x))) + (q:ℝ) * Gval
      ≤ (2 * Kbig + 1) * (Real.log x) ^ C * x ^ 2 * Real.exp (-(c5 * Real.sqrt (Real.log x)))
        + (Real.log x) ^ (2 * C + 1) * x := by
    have he : 0 ≤ Real.exp (-(c5 * Real.sqrt (Real.log x))) := (Real.exp_pos _).le
    have hx2 : 0 ≤ x ^ 2 := by positivity
    have ht1 : Kbig * x ^ 2 * Real.exp (-(c5 * Real.sqrt (Real.log x)))
        ≤ Kbig * (Real.log x) ^ C * x ^ 2 * Real.exp (-(c5 * Real.sqrt (Real.log x))) := by
      have hkb : Kbig ≤ Kbig * (Real.log x) ^ C := by nlinarith [hLC1, hKbigpos]
      nlinarith [hkb, mul_nonneg hx2 he]
    have ht2 : (q:ℝ) * ((Kbig + 1) * x ^ 2 * Real.exp (-(c5 * Real.sqrt (Real.log x))))
        ≤ (Real.log x) ^ C * (Kbig + 1) * x ^ 2 * Real.exp (-(c5 * Real.sqrt (Real.log x))) := by
      have hM : 0 ≤ (Kbig + 1) * x ^ 2 * Real.exp (-(c5 * Real.sqrt (Real.log x))) := by positivity
      calc (q:ℝ) * ((Kbig + 1) * x ^ 2 * Real.exp (-(c5 * Real.sqrt (Real.log x))))
          ≤ (Real.log x) ^ C * ((Kbig + 1) * x ^ 2 * Real.exp (-(c5 * Real.sqrt (Real.log x)))) :=
            mul_le_mul_of_nonneg_right hqLC hM
        _ = (Real.log x) ^ C * (Kbig + 1) * x ^ 2
            * Real.exp (-(c5 * Real.sqrt (Real.log x))) := by ring
    have ht3 : (q:ℝ) * ((q:ℝ) * Real.log x * x) ≤ (Real.log x) ^ (2 * C + 1) * x := by
      have hq2 : (q:ℝ) * (q:ℝ) ≤ (Real.log x) ^ (2 * C) := by
        calc (q:ℝ) * (q:ℝ) ≤ (Real.log x) ^ C * (Real.log x) ^ C := by nlinarith [hqLC, hqpos, hLC1]
          _ = ((Real.log x) ^ C) ^ 2 := by ring
          _ = (Real.log x) ^ (2 * C) := hLC2
      have hLprod : (Real.log x) ^ (2 * C) * Real.log x = (Real.log x) ^ (2 * C + 1) := by
        rw [show (2 * C + 1 : ℝ) = 2 * C + 1 by ring, Real.rpow_add hLogpos, Real.rpow_one]
      calc (q:ℝ) * ((q:ℝ) * Real.log x * x) = ((q:ℝ) * (q:ℝ)) * Real.log x * x := by ring
        _ ≤ (Real.log x) ^ (2 * C) * Real.log x * x := by
            apply mul_le_mul_of_nonneg_right _ hxpos.le
            exact mul_le_mul_of_nonneg_right hq2 hLognn
        _ = (Real.log x) ^ (2 * C + 1) * x := by rw [hLprod]
    have hGexp : (q:ℝ) * Gval
        = (q:ℝ) * ((Kbig + 1) * x ^ 2 * Real.exp (-(c5 * Real.sqrt (Real.log x))))
          + (q:ℝ) * ((q:ℝ) * Real.log x * x) := by rw [hGvaldef]; ring
    rw [hGexp]
    nlinarith [ht1, ht2, ht3]
  refine le_trans hbound1 ?_
  have hLApos2 : (0:ℝ) < 2 * (Real.log x) ^ A := by positivity
  have hA1 : (2 * Kbig + 1) * (Real.log x) ^ C * x ^ 2
        * Real.exp (-(c5 * Real.sqrt (Real.log x)))
      ≤ x ^ 2 / (2 * (Real.log x) ^ A) := by
    rw [le_div_iff₀ hLApos2]
    calc (2 * Kbig + 1) * (Real.log x) ^ C * x ^ 2
            * Real.exp (-(c5 * Real.sqrt (Real.log x))) * (2 * (Real.log x) ^ A)
        = ((2 * Kbig + 1) * ((Real.log x) ^ C * (Real.log x) ^ A)
            * Real.exp (-(c5 * Real.sqrt (Real.log x)))) * (2 * x ^ 2) := by ring
      _ = ((2 * Kbig + 1) * (Real.log x) ^ (C + A)
            * Real.exp (-(c5 * Real.sqrt (Real.log x)))) * (2 * x ^ 2) := by
            rw [← Real.rpow_add hLogpos]
      _ ≤ (1/2) * (2 * x ^ 2) := by
            apply mul_le_mul_of_nonneg_right hEvA' (by positivity)
      _ = x ^ 2 := by ring
  have hB1 : (Real.log x) ^ (2 * C + 1) * x ≤ x ^ 2 / (2 * (Real.log x) ^ A) := by
    rw [le_div_iff₀ hLApos2]
    calc (Real.log x) ^ (2 * C + 1) * x * (2 * (Real.log x) ^ A)
        = (2 * ((Real.log x) ^ (2 * C + 1) * (Real.log x) ^ A)) * x := by ring
      _ = (2 * (Real.log x) ^ (2 * C + 1 + A)) * x := by rw [← Real.rpow_add hLogpos]
      _ ≤ x * x := by
          apply mul_le_mul_of_nonneg_right _ hxpos.le
          have hb := hEvB'
          rw [div_le_iff₀ hxpos] at hb
          linarith [hb]
      _ = x ^ 2 := by ring
  have hhalf : x ^ 2 / (2 * (Real.log x) ^ A) + x ^ 2 / (2 * (Real.log x) ^ A)
      = 1 * x ^ 2 / (Real.log x) ^ A := by
    field_simp
    ring
  rw [← hhalf]
  linarith [hA1, hB1]
end Salt.SW
end

-- Salt.SW.Gate
section
open Salt.LS ArithmeticFunction
namespace Salt.SW
set_option maxHeartbeats 1200000 in
lemma gate_arith (N h P Q φ K₀ D S pp p0 pm Km : ℝ)
    (hh : 0 < h) (hP : 0 < P) (hQ : 0 < Q) (hφ : 1 ≤ φ)
    (hK₀ : 0 < K₀) (hD : (16 : ℝ) ≤ D)
    (hPQ : Q ≤ P) (hP1 : 1 ≤ P)
    (hNhP : N = h * P)
    (hKm : Km = 1 / 2 + K₀ * (1 + D))
    (hS1 : h * S ≤ pp - p0)
    (hS2 : p0 - pm ≤ h * S)
    (hpp : φ * pp ≤ (N + h) ^ 2 / 2 + K₀ * (N + h) ^ 2 / P ^ 2)
    (hp0l : N ^ 2 / 2 - K₀ * N ^ 2 / P ^ 2 ≤ φ * p0)
    (hpm : φ * pm ≤ (N - h) ^ 2 / 2 + K₀ * (N - h) ^ 2 * D / P ^ 2) :
    |S - N / φ| ≤ Km * N / Q := by
  have hφ0 : 0 < φ := by linarith
  have hN0 : 0 ≤ N := by nlinarith [hNhP, hh.le, hP.le]
  have hP2 : 0 < P ^ 2 := by positivity
  have hhN_P : h * N / P = h ^ 2 := by
    have h1 : h * N = h ^ 2 * P := by rw [hNhP]; ring
    rw [h1, mul_div_assoc, div_self (ne_of_gt hP), mul_one]
  have hKmh2 : Km * h ^ 2 = h ^ 2 / 2 + K₀ * (1 + D) * h ^ 2 := by rw [hKm]; ring
  have hKmnn : 0 ≤ Km * h ^ 2 := by rw [hKm]; positivity
  have hφKm : Km * h ^ 2 ≤ φ * (Km * h ^ 2) := le_mul_of_one_le_left hKmnn hφ
  have hKh2 : 0 ≤ K₀ * h ^ 2 := mul_nonneg hK₀.le (sq_nonneg h)
  have hDfact : 0 ≤ K₀ * (D - 4) * h ^ 2 :=
    mul_nonneg (mul_nonneg hK₀.le (by linarith)) (sq_nonneg h)
  have hEp : K₀ * (N + h) ^ 2 / P ^ 2 ≤ 4 * K₀ * h ^ 2 := by
    have hNplus : (N + h) ^ 2 = h ^ 2 * (P + 1) ^ 2 := by rw [hNhP]; ring
    rw [hNplus, div_le_iff₀ hP2]
    have hPsq : (P + 1) ^ 2 ≤ 4 * P ^ 2 := by nlinarith [hP1]
    have e : K₀ * (h ^ 2 * (P + 1) ^ 2) = (K₀ * h ^ 2) * (P + 1) ^ 2 := by ring
    rw [e]
    calc (K₀ * h ^ 2) * (P + 1) ^ 2 ≤ (K₀ * h ^ 2) * (4 * P ^ 2) :=
          mul_le_mul_of_nonneg_left hPsq hKh2
      _ = 4 * K₀ * h ^ 2 * P ^ 2 := by ring
  have hE0 : K₀ * N ^ 2 / P ^ 2 ≤ K₀ * h ^ 2 := by
    have hE0eq : K₀ * N ^ 2 / P ^ 2 = K₀ * h ^ 2 := by
      rw [hNhP, show K₀ * (h * P) ^ 2 = (K₀ * h ^ 2) * P ^ 2 by ring, mul_div_assoc,
        div_self (ne_of_gt hP2), mul_one]
    rw [hE0eq]
  have hEm : K₀ * (N - h) ^ 2 * D / P ^ 2 ≤ K₀ * D * h ^ 2 := by
    have hNminus : (N - h) ^ 2 = h ^ 2 * (P - 1) ^ 2 := by rw [hNhP]; ring
    rw [hNminus, div_le_iff₀ hP2]
    have hPmd : (P - 1) ^ 2 ≤ P ^ 2 := by nlinarith [hP1]
    have e : K₀ * (h ^ 2 * (P - 1) ^ 2) * D = (K₀ * D * h ^ 2) * (P - 1) ^ 2 := by ring
    rw [e]
    calc (K₀ * D * h ^ 2) * (P - 1) ^ 2 ≤ (K₀ * D * h ^ 2) * P ^ 2 :=
          mul_le_mul_of_nonneg_left hPmd (by positivity)
      _ = K₀ * D * h ^ 2 * P ^ 2 := by ring
  have hUpP : S ≤ N / φ + Km * N / P := by
    have hstep : pp - p0 ≤ h * N / φ + Km * h ^ 2 := by
      rw [← sub_nonneg]
      have hφc : φ * (h * N / φ + Km * h ^ 2 - (pp - p0))
          = h * N + φ * (Km * h ^ 2) - φ * (pp - p0) := by field_simp
      have hpos' : 0 ≤ h * N + Km * h ^ 2 - φ * (pp - p0) := by
        rw [hKmh2]; nlinarith [hpp, hp0l, hEp, hE0, hDfact]
      have hpos : 0 ≤ h * N + φ * (Km * h ^ 2) - φ * (pp - p0) := by linarith [hpos', hφKm]
      have := (mul_nonneg_iff_of_pos_left hφ0).mp (by rw [hφc]; exact hpos)
      linarith [this]
    have hmul : h * S ≤ h * (N / φ + Km * N / P) := by
      have hrw : h * (N / φ + Km * N / P) = h * N / φ + Km * (h * N / P) := by ring
      rw [hrw, hhN_P]; linarith [hS1, hstep]
    exact le_of_mul_le_mul_left hmul hh
  have hLoP : N / φ - Km * N / P ≤ S := by
    have hstep : h * N / φ - Km * h ^ 2 ≤ p0 - pm := by
      rw [← sub_nonneg]
      have hφc : φ * (p0 - pm - (h * N / φ - Km * h ^ 2))
          = φ * (p0 - pm) - h * N + φ * (Km * h ^ 2) := by field_simp; ring
      have hpos' : 0 ≤ φ * (p0 - pm) - h * N + Km * h ^ 2 := by
        rw [hKmh2]; nlinarith [hp0l, hpm, hE0, hEm, hDfact]
      have hpos : 0 ≤ φ * (p0 - pm) - h * N + φ * (Km * h ^ 2) := by linarith [hpos', hφKm]
      have := (mul_nonneg_iff_of_pos_left hφ0).mp (by rw [hφc]; exact hpos)
      linarith [this]
    have hmul : h * (N / φ - Km * N / P) ≤ h * S := by
      have hrw : h * (N / φ - Km * N / P) = h * N / φ - Km * (h * N / P) := by ring
      rw [hrw, hhN_P]; linarith [hS2, hstep]
    exact le_of_mul_le_mul_left hmul hh
  have hrelax : Km * N / P ≤ Km * N / Q := by
    have hKN : 0 ≤ Km * N := mul_nonneg (by rw [hKm]; positivity) hN0
    gcongr
  rw [abs_le]
  exact ⟨by linarith [hLoP, hrelax], by linarith [hUpP, hrelax]⟩
set_option maxHeartbeats 1200000 in
theorem siegelWalfisz_holds (hs : _root_.OMA_H1_H1_prop) (hc : _root_.OMA_H1_H2_prop) : Salt.BV.SiegelWalfisz := by
  intro A C hA hC
  obtain ⟨K₀, x₀, hK₀pos, hmain⟩ :=
    psi1AP_main_bound hs hc (2 * A + 4) (C + 1) (by positivity) (by linarith)
  set D : ℝ := (2 : ℝ) ^ (2 * A + 4) with hDdef
  have hD16 : (16 : ℝ) ≤ D := by
    rw [hDdef]
    calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
      _ ≤ (2 : ℝ) ^ (2 * A + 4) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  set Km : ℝ := 1 / 2 + K₀ * (1 + D) with hKmdef
  have hKmpos : 0 < Km := by rw [hKmdef]; positivity
  set Mlog : ℝ := max 2 ((2 : ℝ) ^ (C + 1)) with hMdef
  set X₁ : ℝ := max (2 * x₀) (Real.exp Mlog) with hX1def
  have hX1pos : 0 < X₁ := lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
  set Kinit : ℝ := (Real.log X₁ + 1) * (Real.log X₁) ^ A with hKinitdef
  set K : ℝ := max Km Kinit with hKdef
  have hK0 : 0 ≤ K := le_trans hKmpos.le (le_max_left _ _)
  refine ⟨K, hK0, ?_⟩
  intro x q a hx2 hq hqlog hcop
  have hxpos_nat : 0 < x := by omega
  have hxpos : 0 < (x : ℝ) := by exact_mod_cast hxpos_nat
  have hN0 : 0 ≤ (x : ℝ) := le_of_lt hxpos
  set L : ℝ := Real.log (x : ℝ) with hLdef
  have hLpos : 0 < L := by
    rw [hLdef]; exact Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hL0 : 0 ≤ L := le_of_lt hLpos
  have hLApos : 0 < L ^ A := Real.rpow_pos_of_pos hLpos A
  haveI : NeZero q := ⟨hq.ne'⟩
  set φ : ℝ := (q.totient : ℝ) with hφdef
  have hφ1 : 1 ≤ φ := by
    rw [hφdef]; exact_mod_cast (Nat.totient_pos.mpr hq)
  have hr : a % q < q := Nat.mod_lt a hq
  have hcopr : Nat.Coprime q (a % q) := ((Salt.BV.coprime_mod_left a q).mp hcop).symm
  have hmm : a % q % q = a % q := Nat.mod_mod_of_dvd a (dvd_refl q)
  have hpsiEq : psiAP x q a = psiAP x q (a % q) := by
    unfold psiAP; simp only [hmm]
  rw [hpsiEq]
  by_cases hbig : X₁ ≤ (x : ℝ)
  ·
    have hexpN : Real.exp Mlog ≤ (x : ℝ) := le_trans (le_max_right _ _) hbig
    have hM_le_L : Mlog ≤ L := by rw [hLdef]; exact (Real.le_log_iff_exp_le hxpos).mpr hexpN
    have hL2 : (2 : ℝ) ≤ L := le_trans (le_max_left _ _) hM_le_L
    have hLC1 : (2 : ℝ) ^ (C + 1) ≤ L := le_trans (le_max_right _ _) hM_le_L
    have hL1 : (1 : ℝ) ≤ L := by linarith
    have hx0N : 2 * x₀ ≤ (x : ℝ) := le_trans (le_max_left _ _) hbig
    set P : ℝ := L ^ (A + 2) with hPdef
    have hPpos : 0 < P := Real.rpow_pos_of_pos hLpos _
    have hP1 : (1 : ℝ) ≤ P := by
      rw [hPdef]
      calc (1 : ℝ) = (1 : ℝ) ^ (A + 2) := (Real.one_rpow _).symm
        _ ≤ L ^ (A + 2) := Real.rpow_le_rpow zero_le_one hL1 (by positivity)
    have hPQ : L ^ A ≤ P := by
      rw [hPdef]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have hP2ge : (2 : ℝ) ≤ P := by
      rw [hPdef]
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ ≤ (2 : ℝ) ^ (A + 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ ≤ L ^ (A + 2) := Real.rpow_le_rpow (by norm_num) hL2 (by positivity)
    set h : ℝ := (x : ℝ) / P with hhdef
    have hhpos : 0 < h := div_pos hxpos hPpos
    have hNhP : (x : ℝ) = h * P := by rw [hhdef, div_mul_cancel₀ _ (ne_of_gt hPpos)]
    have hh_le_half : h ≤ (x : ℝ) / 2 := by
      rw [hhdef]; exact div_le_div_of_nonneg_left hN0 (by norm_num) hP2ge
    have hNhalf : (x : ℝ) / 2 ≤ (x : ℝ) - h := by linarith [hh_le_half]
    have hNmh_pos : 0 ≤ (x : ℝ) - h := by linarith [hNhalf, hN0]
    have hx0half : x₀ ≤ (x : ℝ) / 2 := by linarith [hx0N]
    have hxge_N : x₀ ≤ (x : ℝ) := by linarith [hx0half, hN0]
    have hxge_Nph : x₀ ≤ (x : ℝ) + h := by linarith [hxge_N, hhpos]
    have hxge_Nmh : x₀ ≤ (x : ℝ) - h := by linarith [hNhalf, hx0half]
    have hlogNph : L ≤ Real.log ((x : ℝ) + h) := by
      rw [hLdef]; exact Real.log_le_log hxpos (by linarith [hhpos])
    have hlogNmh_ge : L / 2 ≤ Real.log ((x : ℝ) - h) := by
      have hlog_half : Real.log ((x : ℝ) / 2) ≤ Real.log ((x : ℝ) - h) :=
        Real.log_le_log (by positivity) hNhalf
      have hlogN2 : Real.log ((x : ℝ) / 2) = L - Real.log 2 := by
        rw [Real.log_div (ne_of_gt hxpos) (by norm_num), ← hLdef]
      have hlog2_1 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
      have hlog2_small : Real.log 2 ≤ L / 2 := le_trans hlog2_1 (by linarith [hL2])
      linarith [hlog_half, hlogN2, hlog2_small]
    have hlogNmh_pos : 0 < Real.log ((x : ℝ) - h) := by linarith [hlogNmh_ge, hL2]
    have hLP2 : L ^ (2 * A + 4) = P ^ 2 := by
      rw [hPdef, sq, ← Real.rpow_add hLpos]; congr 1; ring
    have hP2pos : 0 < P ^ 2 := by positivity
    have hLogNph_pow : P ^ 2 ≤ (Real.log ((x : ℝ) + h)) ^ (2 * A + 4) := by
      rw [← hLP2]; exact Real.rpow_le_rpow hL0 hlogNph (by positivity)
    have hL2pow : (L / 2) ^ (2 * A + 4) = P ^ 2 / D := by
      rw [Real.div_rpow hL0 (by norm_num), hLP2, hDdef]
    have hDpos : 0 < D := by rw [hDdef]; positivity
    have hP2DW : P ^ 2 ≤ D * (Real.log ((x : ℝ) - h)) ^ (2 * A + 4) := by
      have hL2W : (L / 2) ^ (2 * A + 4) ≤ (Real.log ((x : ℝ) - h)) ^ (2 * A + 4) :=
        Real.rpow_le_rpow (by linarith [hLpos]) hlogNmh_ge (by positivity)
      have hP2eqD : P ^ 2 = D * (L / 2) ^ (2 * A + 4) := by
        rw [hL2pow, mul_div_cancel₀ _ (ne_of_gt hDpos)]
      rw [hP2eqD]; exact mul_le_mul_of_nonneg_left hL2W hDpos.le
    have hqL : (q : ℝ) ≤ L ^ C := by rw [hLdef]; exact hqlog
    have hqcond_N : (q : ℝ) ≤ L ^ (C + 1) :=
      le_trans hqL (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
    have hqcond_Nph : (q : ℝ) ≤ (Real.log ((x : ℝ) + h)) ^ (C + 1) :=
      le_trans hqcond_N (Real.rpow_le_rpow hL0 hlogNph (by positivity))
    have hqcond_Nmh : (q : ℝ) ≤ (Real.log ((x : ℝ) - h)) ^ (C + 1) := by
      have hLC1_pow : L ^ (C + 1) = L ^ C * L := by rw [Real.rpow_add hLpos, Real.rpow_one]
      have hL2C : (L / 2) ^ (C + 1) = L ^ (C + 1) / 2 ^ (C + 1) := Real.div_rpow hL0 (by norm_num) _
      have hLCLe : L ^ C ≤ (L / 2) ^ (C + 1) := by
        rw [hL2C, le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _), hLC1_pow]
        exact mul_le_mul_of_nonneg_left hLC1 (Real.rpow_nonneg hL0 C)
      exact le_trans hqL (le_trans hLCLe
        (Real.rpow_le_rpow (by linarith [hLpos]) hlogNmh_ge (by positivity)))
    have hqN' : (q : ℝ) ≤ (Real.log (x : ℝ)) ^ (C + 1) := by rw [← hLdef]; exact hqcond_N
    have hb0 := hmain q (a := a % q) hr hcopr (x := (x : ℝ)) hxge_N hqN'
    have hbp := hmain q (a := a % q) hr hcopr (x := (x : ℝ) + h) hxge_Nph hqcond_Nph
    have hbm := hmain q (a := a % q) hr hcopr (x := (x : ℝ) - h) hxge_Nmh hqcond_Nmh
    rw [← hLdef, hLP2] at hb0
    have hp0l : (x : ℝ) ^ 2 / 2 - K₀ * (x : ℝ) ^ 2 / P ^ 2 ≤ φ * psi1AP (x : ℝ) q (a % q) := by
      have := (abs_le.mp hb0).1; rw [← hφdef] at this; linarith [this]
    have hppbound : K₀ * ((x : ℝ) + h) ^ 2 / (Real.log ((x : ℝ) + h)) ^ (2 * A + 4)
        ≤ K₀ * ((x : ℝ) + h) ^ 2 / P ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) hP2pos hLogNph_pow
    have hpp : φ * psi1AP ((x : ℝ) + h) q (a % q)
        ≤ ((x : ℝ) + h) ^ 2 / 2 + K₀ * ((x : ℝ) + h) ^ 2 / P ^ 2 := by
      have := (abs_le.mp hbp).2; rw [← hφdef] at this; linarith [this, hppbound]
    have hden_pos : 0 < (Real.log ((x : ℝ) - h)) ^ (2 * A + 4) :=
      Real.rpow_pos_of_pos hlogNmh_pos _
    have hmbound : K₀ * ((x : ℝ) - h) ^ 2 / (Real.log ((x : ℝ) - h)) ^ (2 * A + 4)
        ≤ K₀ * ((x : ℝ) - h) ^ 2 * D / P ^ 2 := by
      rw [div_le_div_iff₀ hden_pos hP2pos]
      calc K₀ * ((x : ℝ) - h) ^ 2 * P ^ 2
          ≤ K₀ * ((x : ℝ) - h) ^ 2 * (D * (Real.log ((x : ℝ) - h)) ^ (2 * A + 4)) :=
            mul_le_mul_of_nonneg_left hP2DW (by positivity)
        _ = K₀ * ((x : ℝ) - h) ^ 2 * D * (Real.log ((x : ℝ) - h)) ^ (2 * A + 4) := by ring
    have hpm : φ * psi1AP ((x : ℝ) - h) q (a % q)
        ≤ ((x : ℝ) - h) ^ 2 / 2 + K₀ * ((x : ℝ) - h) ^ 2 * D / P ^ 2 := by
      have := (abs_le.mp hbm).2; rw [← hφdef] at this; linarith [this, hmbound]
    have hpsiAPr : psiAPr (x : ℝ) q (a % q) = psiAP x q (a % q) := by
      rw [psiAPr, Nat.floor_natCast]
    have hS1 : h * psiAP x q (a % q)
        ≤ psi1AP ((x : ℝ) + h) q (a % q) - psi1AP (x : ℝ) q (a % q) := by
      have hlow := psi1AP_sub_lower (x := (x : ℝ)) (y := (x : ℝ) + h) hN0 (by linarith [hhpos])
        q (a % q)
      rw [hpsiAPr, show (x : ℝ) + h - (x : ℝ) = h by ring] at hlow
      exact hlow
    have hS2 : psi1AP (x : ℝ) q (a % q) - psi1AP ((x : ℝ) - h) q (a % q)
        ≤ h * psiAP x q (a % q) := by
      have hup := psi1AP_sub_upper (x := (x : ℝ) - h) (y := (x : ℝ)) hNmh_pos (by linarith [hhpos])
        q (a % q)
      rw [hpsiAPr, show (x : ℝ) - ((x : ℝ) - h) = h by ring] at hup
      exact hup
    have hcore := gate_arith (x : ℝ) h P (L ^ A) φ K₀ D (psiAP x q (a % q))
      (psi1AP ((x : ℝ) + h) q (a % q)) (psi1AP (x : ℝ) q (a % q))
      (psi1AP ((x : ℝ) - h) q (a % q)) Km hhpos hPpos hLApos hφ1 hK₀pos hD16 hPQ hP1 hNhP
      hKmdef hS1 hS2 hpp hp0l hpm
    calc |psiAP x q (a % q) - (x : ℝ) / φ|
        ≤ Km * (x : ℝ) / L ^ A := hcore
      _ ≤ K * (x : ℝ) / L ^ A :=
          (div_le_div_iff_of_pos_right hLApos).mpr
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hN0)
  ·
    have hxX1 : (x : ℝ) < X₁ := lt_of_not_ge hbig
    have hLlog : L ≤ Real.log X₁ := by rw [hLdef]; exact Real.log_le_log hxpos (le_of_lt hxX1)
    have hcrude : psiAP x q (a % q) ≤ (x : ℝ) * L := by
      rw [hLdef]
      calc psiAP x q (a % q)
          ≤ ∑ _n ∈ Finset.Icc 1 x, Real.log (x : ℝ) := by
            unfold psiAP
            refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun n _ _ => vonMangoldt_nonneg)) ?_
            refine Finset.sum_le_sum (fun n hn => ?_)
            rw [Finset.mem_Icc] at hn
            exact le_trans vonMangoldt_le_log
              (Real.log_le_log (by exact_mod_cast hn.1) (by exact_mod_cast hn.2))
        _ = (x : ℝ) * Real.log (x : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            push_cast [Nat.add_sub_cancel]; ring
    have hAP0 : 0 ≤ psiAP x q (a % q) := Finset.sum_nonneg (fun _ _ => vonMangoldt_nonneg)
    have hφpos : 0 < φ := by linarith [hφ1]
    have hdivle : (x : ℝ) / φ ≤ (x : ℝ) := div_le_self hN0 hφ1
    have hdiv0 : 0 ≤ (x : ℝ) / φ := div_nonneg hN0 (by linarith [hφ1])
    have habs : |psiAP x q (a % q) - (x : ℝ) / φ| ≤ (x : ℝ) * L + (x : ℝ) := by
      rw [abs_le]
      constructor
      · linarith [hAP0, hdivle, hdiv0]
      · linarith [hcrude, hdiv0]
    have hKL : (L + 1) * L ^ A ≤ K := by
      calc (L + 1) * L ^ A ≤ (Real.log X₁ + 1) * (Real.log X₁) ^ A := by
            apply mul_le_mul (by linarith [hLlog])
              (Real.rpow_le_rpow hL0 hLlog hA.le) hLApos.le (by linarith [hLlog, hL0])
        _ = Kinit := (hKinitdef).symm
        _ ≤ K := le_max_right _ _
    refine le_trans habs ?_
    rw [le_div_iff₀ hLApos]
    calc ((x : ℝ) * L + (x : ℝ)) * L ^ A
        = (x : ℝ) * ((L + 1) * L ^ A) := by ring
      _ ≤ (x : ℝ) * K := mul_le_mul_of_nonneg_left hKL hN0
      _ = K * (x : ℝ) := mul_comm _ _
end Salt.SW
end



theorem OMA.solution : OMA.R_mo_48669_c2_R1.H1 :=
  Salt.SW.siegelWalfisz_holds Salt.SW.siegel_theorem ⟨Salt.SW.psi1_char_bound, Salt.SW.psi1_trivchar_bound⟩
