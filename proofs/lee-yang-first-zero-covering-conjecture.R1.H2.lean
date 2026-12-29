-- Adapted from the boundary Lee-Yang / pinned-phase simplicity argument in
-- Y. Watanabe, arXiv:2612.02542 (Sec. 2), combined with Asano contraction.
-- Author: Xavier Butler (with AI research assistance).
import OMAReductions.R_lee_yang_first_zero_covering_conjecture_R1

namespace LeeYangR1H2

open OMA.S_lee_yang_first_zero_covering_conjecture
open Filter Topology

/- Section 1: Elementary complex, spin, and edge-spin helpers -/

private lemma exists_sq_eq (w : ℂ) : ∃ s : ℂ, s * s = w := by
  let a : ℝ := w.re
  let b : ℝ := w.im
  let r : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have ha_le : |a| ≤ r := by
    have h1 : a ^ 2 ≤ a ^ 2 + b ^ 2 := le_add_of_nonneg_right (sq_nonneg b)
    have h2 : Real.sqrt (a ^ 2) ≤ r := Real.sqrt_le_sqrt h1
    simpa [Real.sqrt_sq_eq_abs] using h2
  have hra_nonneg : 0 ≤ (r + a) / 2 := by linarith [neg_abs_le a]
  have hrm_nonneg : 0 ≤ (r - a) / 2 := by linarith [le_abs_self a]
  let x : ℝ := Real.sqrt ((r + a) / 2)
  let y0 : ℝ := Real.sqrt ((r - a) / 2)
  let y : ℝ := if 0 ≤ b then y0 else -y0
  refine ⟨⟨x, y⟩, ?_⟩
  have hx2 : x ^ 2 = (r + a) / 2 := Real.sq_sqrt hra_nonneg
  have hy02 : y0 ^ 2 = (r - a) / 2 := Real.sq_sqrt hrm_nonneg
  have hy2 : y ^ 2 = (r - a) / 2 := by
    dsimp [y]
    split_ifs <;> simp [hy02]
  have hr2 : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hxy0_sq : (2 * x * y0) ^ 2 = b ^ 2 := by
    calc (2 * x * y0) ^ 2 = 4 * x ^ 2 * y0 ^ 2 := by ring
      _ = 4 * ((r + a) / 2) * ((r - a) / 2) := by rw [hx2, hy02]
      _ = r ^ 2 - a ^ 2 := by ring
      _ = b ^ 2 := by linarith
  have hxy0_nonneg : 0 ≤ 2 * x * y0 := by
    have hx0 : 0 ≤ x := Real.sqrt_nonneg _
    have hy00 : 0 ≤ y0 := Real.sqrt_nonneg _
    positivity
  have h2xy : 2 * x * y = b := by
    have habs : 2 * x * y0 = |b| := by
      have hsq := congrArg Real.sqrt hxy0_sq
      rwa [Real.sqrt_sq hxy0_nonneg, Real.sqrt_sq_eq_abs] at hsq
    dsimp [y]
    split_ifs with hb
    · rw [habs, abs_of_nonneg hb]
    · push Not at hb
      have hneg : 2 * x * (-y0) = -(2 * x * y0) := by ring
      rw [hneg, habs, abs_of_neg hb, neg_neg]
  apply Complex.ext
  · simp only [Complex.mul_re]
    change x * x - y * y = a
    nlinarith [hx2, hy2]
  · simp only [Complex.mul_im]
    change x * y + y * x = b
    linarith

private lemma spin_not (b : Bool) : spin (!b) = -spin b := by
  cases b <;> simp [spin]

private lemma spin_mul_self (b : Bool) : spin b * spin b = 1 := by
  cases b <;> simp [spin]

private lemma spin_eq_two_ite (b : Bool) : spin b = (if b then (2 : ℝ) else 0) - 1 := by
  cases b <;> norm_num [spin]

private def edgeSpin {V : Type} (σ : V → Bool) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u v => spin (σ u) * spin (σ v), fun _ _ => mul_comm _ _⟩ e

private lemma edgeSpin_mk {V : Type} (σ : V → Bool) (u v : V) :
    edgeSpin σ s(u, v) = spin (σ u) * spin (σ v) := rfl

private lemma edgeSpin_not {V : Type} (σ : V → Bool) (e : Sym2 V) :
    edgeSpin (fun v => !(σ v)) e = edgeSpin σ e := by
  induction e using Sym2.inductionOn with
  | _ u v => simp [edgeSpin_mk, spin_not]

private lemma edgeSpin_diag {V : Type} (σ : V → Bool) {e : Sym2 V} (h : e.IsDiag) :
    edgeSpin σ e = 1 := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    rw [Sym2.mk_isDiag_iff] at h
    subst h
    simp [edgeSpin_mk, spin_mul_self]

private lemma re_one_sub_div_one_add_pos {ρ : ℂ} (h : ‖ρ‖ < 1) :
    0 < ((1 - ρ) / (1 + ρ)).re := by
  have hns : Complex.normSq ρ < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg ρ]
  have h1 : (1 : ℂ) + ρ ≠ 0 := by
    intro h0
    have hρ : ρ = -1 := eq_neg_of_add_eq_zero_right h0
    rw [hρ, norm_neg, norm_one] at h
    exact lt_irrefl 1 h
  have hden : 0 < Complex.normSq (1 + ρ) := Complex.normSq_pos.mpr h1
  rw [Complex.div_re]
  have hnum : (1 - ρ).re * (1 + ρ).re + (1 - ρ).im * (1 + ρ).im = 1 - Complex.normSq ρ := by
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.sub_im, Complex.add_im,
      Complex.one_im, Complex.normSq_apply]
    ring
  rw [← add_div, hnum]
  exact div_pos (by linarith) hden

private lemma re_sub_div_add_pos {a b : ℂ} (h : ‖b‖ < ‖a‖) :
    0 < ((a - b) / (a + b)).re := by
  have ha0 : a ≠ 0 := by
    intro ha
    rw [ha, norm_zero] at h
    linarith [norm_nonneg b]
  have hρ : ‖b / a‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr ha0)]
    exact h
  have heq : (a - b) / (a + b) = (1 - b / a) / (1 + b / a) := by
    field_simp [ha0]
  rw [heq]
  exact re_one_sub_div_one_add_pos hρ

/- Section 2: Multiaffine polynomial evalPoly and Asano contraction -/

private def evalPoly {V : Type} [Fintype V] [DecidableEq V] (c : (V → Bool) → ℂ) (z : V → ℂ) : ℂ :=
  ∑ σ : V → Bool, c σ * ∏ v : V, if σ v then z v else 1

private lemma evalPoly_equiv {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (e : V₁ ≃ V₂)
    (c : (V₂ → Bool) → ℂ) (z : V₂ → ℂ) :
    evalPoly (fun σ : V₁ → Bool => c (σ ∘ e.symm)) (z ∘ e) = evalPoly c z := by
  unfold evalPoly
  refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl Bool)) _ _ ?_
  intro σ
  congr 1
  refine Fintype.prod_equiv e _ _ ?_
  intro v
  simp

private lemma evalPoly_const_one {V : Type} [Fintype V] [DecidableEq V] (z : V → ℂ) :
    evalPoly (fun _ => (1 : ℂ)) z = ∏ v : V, (1 + z v) := by
  unfold evalPoly
  simp only [one_mul]
  have h := (Fintype.prod_sum (fun (v : V) (b : Bool) => if b then z v else (1 : ℂ))).symm
  rw [h]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Fintype.sum_bool]
  simp [add_comm]

private lemma evalPoly_ne_zero_const_one {V : Type} [Fintype V] [DecidableEq V] {z : V → ℂ}
    (hz : ∀ v, ‖z v‖ < 1) : evalPoly (fun _ => (1 : ℂ)) z ≠ 0 := by
  rw [evalPoly_const_one, Finset.prod_ne_zero_iff]
  intro v _ h0
  have hzv : z v = -1 := eq_neg_of_add_eq_zero_right h0
  have := hz v
  rw [hzv, norm_neg, norm_one] at this
  exact lt_irrefl 1 this

private lemma evalPoly_prod {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂]
    (c₁ : (V₁ → Bool) → ℂ) (c₂ : (V₂ → Bool) → ℂ) (z₁ : V₁ → ℂ) (z₂ : V₂ → ℂ) :
    evalPoly (fun τ : V₁ ⊕ V₂ → Bool => c₁ (τ ∘ Sum.inl) * c₂ (τ ∘ Sum.inr))
      (Sum.elim z₁ z₂) = evalPoly c₁ z₁ * evalPoly c₂ z₂ := by
  unfold evalPoly
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow V₁ V₂ Bool) _ _ ?_
  intro τ
  dsimp only [Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_mk]
  rw [Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have h1 : (∏ x : V₁, if (τ ∘ Sum.inl) x = true then z₁ x else 1) =
      ∏ x : V₁, if τ (Sum.inl x) = true then z₁ x else 1 := rfl
  have h2 : (∏ x : V₂, if (τ ∘ Sum.inr) x = true then z₂ x else 1) =
      ∏ x : V₂, if τ (Sum.inr x) = true then z₂ x else 1 := rfl
  rw [h1, h2]
  ring

private noncomputable def edgeCoeff (j : ℝ) (τ : Bool → Bool) : ℂ :=
  Complex.exp ((j * (spin (τ false) * spin (τ true)) : ℝ) : ℂ)

private lemma single_edge_ne_zero {j : ℝ} (hj : 0 ≤ j) {z : Bool → ℂ}
    (hz : ∀ b, ‖z b‖ < 1) : evalPoly (edgeCoeff j) z ≠ 0 := by
  let z₁ := z false
  let z₂ := z true
  let b : ℝ := Real.exp (-2 * j)
  have hb_pos : 0 < b := Real.exp_pos _
  have hb_le : b ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hexp_eval : evalPoly (edgeCoeff j) z =
      Complex.exp (j : ℂ) * ((1 + (b : ℂ) * z₁) + z₂ * (z₁ + (b : ℂ))) := by
    unfold evalPoly edgeCoeff
    have hsum : ∑ τ : Bool → Bool,
        Complex.exp ((j * (spin (τ false) * spin (τ true)) : ℝ) : ℂ) *
        ∏ v : Bool, (if τ v then z v else 1) =
        Complex.exp (j : ℂ) * (1 : ℂ) +
        Complex.exp ((-j : ℝ) : ℂ) * z₁ +
        Complex.exp ((-j : ℝ) : ℂ) * z₂ +
        Complex.exp (j : ℂ) * (z₁ * z₂) := by
      let e : (Bool → Bool) ≃ Bool × Bool :=
        { toFun := fun τ => (τ false, τ true)
          invFun := fun p b => if b then p.2 else p.1
          left_inv := fun τ => by ext b; cases b <;> rfl
          right_inv := fun p => by cases p; rfl }
      rw [Fintype.sum_equiv e _ (fun p : Bool × Bool =>
        Complex.exp ((j * (spin p.1 * spin p.2) : ℝ) : ℂ) *
        ((if p.2 then z₂ else 1) * (if p.1 then z₁ else 1))) (by
          intro τ
          simp [e, z₁, z₂])]
      rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
      simp only [spin, ite_true]
      norm_num
      ring
    rw [hsum]
    have hmb : Complex.exp (j : ℂ) * (b : ℂ) = Complex.exp ((-j : ℝ) : ℂ) := by
      rw [show (b : ℂ) = Complex.exp ((-2 * j : ℝ) : ℂ) from Complex.ofReal_exp _,
        ← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc Complex.exp (j : ℂ) * 1 + Complex.exp ((-j : ℝ) : ℂ) * z₁ +
          Complex.exp ((-j : ℝ) : ℂ) * z₂ + Complex.exp (j : ℂ) * (z₁ * z₂)
        = Complex.exp (j : ℂ) * 1 + (Complex.exp (j : ℂ) * (b : ℂ)) * z₁ +
          (Complex.exp (j : ℂ) * (b : ℂ)) * z₂ + Complex.exp (j : ℂ) * (z₁ * z₂) := by rw [hmb]
      _ = Complex.exp (j : ℂ) * ((1 + (b : ℂ) * z₁) + z₂ * (z₁ + (b : ℂ))) := by ring
  rw [hexp_eval]
  apply mul_ne_zero (Complex.exp_ne_zero _)
  have hz₁ : ‖z₁‖ < 1 := hz false
  have hz₂ : ‖z₂‖ < 1 := hz true
  have h1bz : (1 : ℂ) + (b : ℂ) * z₁ ≠ 0 := by
    intro h0
    have heq : (b : ℂ) * z₁ = -1 := eq_neg_of_add_eq_zero_right h0
    have hn : ‖(b : ℂ) * z₁‖ = 1 := by rw [heq, norm_neg, norm_one]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb_pos.le] at hn
    nlinarith [norm_nonneg z₁]
  have hns_le : Complex.normSq (z₁ + (b : ℂ)) ≤ Complex.normSq (1 + (b : ℂ) * z₁) := by
    have hdiff : Complex.normSq (1 + (b : ℂ) * z₁) - Complex.normSq (z₁ + (b : ℂ)) =
        (1 - b ^ 2) * (1 - Complex.normSq z₁) := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
        Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have h1b : 0 ≤ 1 - b ^ 2 := by nlinarith
    have h1z : 0 ≤ 1 - Complex.normSq z₁ := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg z₁]
    linarith [mul_nonneg h1b h1z]
  have hnorm_le : ‖z₁ + (b : ℂ)‖ ≤ ‖1 + (b : ℂ) * z₁‖ := by
    have hsq : ‖z₁ + (b : ℂ)‖ ^ 2 ≤ ‖1 + (b : ℂ) * z₁‖ ^ 2 := by
      simpa [Complex.normSq_eq_norm_sq] using hns_le
    nlinarith [norm_nonneg (z₁ + (b : ℂ)), norm_nonneg (1 + (b : ℂ) * z₁)]
  have hlt : ‖z₂ * (z₁ + (b : ℂ))‖ < ‖1 + (b : ℂ) * z₁‖ := by
    rw [norm_mul]
    have hpos : 0 < ‖1 + (b : ℂ) * z₁‖ := norm_pos_iff.mpr h1bz
    calc ‖z₂‖ * ‖z₁ + (b : ℂ)‖ ≤ ‖z₂‖ * ‖1 + (b : ℂ) * z₁‖ :=
          mul_le_mul_of_nonneg_left hnorm_le (norm_nonneg z₂)
      _ < 1 * ‖1 + (b : ℂ) * z₁‖ := mul_lt_mul_of_pos_right hz₂ hpos
      _ = ‖1 + (b : ℂ) * z₁‖ := one_mul _
  intro h0
  have heq : z₂ * (z₁ + (b : ℂ)) = -(1 + (b : ℂ) * z₁) := eq_neg_of_add_eq_zero_right h0
  rw [heq, norm_neg] at hlt
  exact lt_irrefl _ hlt

private lemma quadratic_asano {A B C D w : ℂ}
    (hquad : ∀ t : ℂ, ‖t‖ < 1 → A + (B + C) * t + D * t ^ 2 ≠ 0) (hw : ‖w‖ < 1) :
    A + D * w ≠ 0 := by
  have hA0 : A ≠ 0 := by
    have h0 := hquad 0 (by simp)
    simpa using h0
  by_cases hD0 : D = 0
  · simpa [hD0] using hA0
  · obtain ⟨s, hs⟩ := exists_sq_eq ((B + C) ^ 2 - 4 * D * A)
    have hs2 : s ^ 2 = (B + C) ^ 2 - 4 * D * A := by rw [sq]; exact hs
    let r₁ : ℂ := (-(B + C) + s) / (2 * D)
    let r₂ : ℂ := (-(B + C) - s) / (2 * D)
    have h2D : (2 : ℂ) * D ≠ 0 := mul_ne_zero (by norm_num) hD0
    have hr₁_eq : A + (B + C) * r₁ + D * r₁ ^ 2 = 0 := by
      dsimp [r₁]
      field_simp [h2D]
      calc 2 * (A * 2 * D + (B + C) * (-(B + C) + s)) + (-(B + C) + s) ^ 2
          = s ^ 2 - ((B + C) ^ 2 - 4 * D * A) := by ring
        _ = 2 ^ 2 * D * 0 := by rw [hs2]; ring
    have hr₂_eq : A + (B + C) * r₂ + D * r₂ ^ 2 = 0 := by
      dsimp [r₂]
      field_simp [h2D]
      calc 2 * (A * 2 * D + (B + C) * (-(B + C) - s)) + (-(B + C) - s) ^ 2
          = s ^ 2 - ((B + C) ^ 2 - 4 * D * A) := by ring
        _ = 2 ^ 2 * D * 0 := by rw [hs2]; ring
    have hr₁ : 1 ≤ ‖r₁‖ := le_of_not_gt fun hlt => hquad r₁ hlt hr₁_eq
    have hr₂ : 1 ≤ ‖r₂‖ := le_of_not_gt fun hlt => hquad r₂ hlt hr₂_eq
    have hprod : r₁ * r₂ = A / D := by
      dsimp [r₁, r₂]
      field_simp [h2D]
      calc (-(B + C) + s) * (-(B + C) - s) = (B + C) ^ 2 - s ^ 2 := by ring
        _ = 2 ^ 2 * D * A := by rw [hs2]; ring
    have hDA : ‖D‖ ≤ ‖A‖ := by
      have h1 : (1 : ℝ) ≤ ‖r₁‖ * ‖r₂‖ := by nlinarith
      rw [← norm_mul, hprod, norm_div, one_le_div (norm_pos_iff.mpr hD0)] at h1
      exact h1
    have hlt : ‖D * w‖ < ‖A‖ := by
      rw [norm_mul]
      calc ‖D‖ * ‖w‖ < ‖D‖ * 1 := mul_lt_mul_of_pos_left hw (norm_pos_iff.mpr hD0)
        _ = ‖D‖ := mul_one _
        _ ≤ ‖A‖ := hDA
    intro h0
    have heq : D * w = -A := eq_neg_of_add_eq_zero_right h0
    rw [heq, norm_neg] at hlt
    exact lt_irrefl _ hlt

private lemma asano_contract {V : Type} [Fintype V] [DecidableEq V]
    {c : (V → Bool) → ℂ} (hc : ∀ z : V → ℂ, (∀ v, ‖z v‖ < 1) → evalPoly c z ≠ 0)
    {u₁ u₂ : V} (hne : u₁ ≠ u₂) :
    ∀ z' : {v : V // v ≠ u₂} → ℂ, (∀ v', ‖z' v'‖ < 1) →
      evalPoly (fun σ' : {v : V // v ≠ u₂} → Bool =>
        c (fun v => if h : v = u₂ then σ' ⟨u₁, hne⟩ else σ' ⟨v, h⟩)) z' ≠ 0 := by
  intro z' hz'
  let V' := {v : V // v ≠ u₂}
  let lift : (V' → Bool) → (V → Bool) :=
    fun σ' v => if h : v = u₂ then σ' ⟨u₁, hne⟩ else σ' ⟨v, h⟩
  let zExt : ℂ → ℂ → V → ℂ :=
    fun t₁ t₂ v => if v = u₁ then t₁ else if h : v = u₂ then t₂ else z' ⟨v, h⟩
  let rest : Finset V := (Finset.univ.erase u₁).erase u₂
  let S : Bool → Bool → ℂ := fun b₁ b₂ =>
    ∑ σ : V → Bool, if σ u₁ = b₁ ∧ σ u₂ = b₂ then
      c σ * ∏ v ∈ rest, (if σ v then zExt 0 0 v else 1) else 0
  have hmem_u₂ : u₂ ∈ Finset.univ.erase u₁ :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  have hprod_split : ∀ (t₁ t₂ : ℂ) (σ : V → Bool),
      (∏ v : V, if σ v then zExt t₁ t₂ v else 1) =
      (if σ u₁ then t₁ else 1) * (if σ u₂ then t₂ else 1) *
      ∏ v ∈ rest, (if σ v then zExt 0 0 v else 1) := by
    intro t₁ t₂ σ
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u₁)]
    rw [← Finset.mul_prod_erase (Finset.univ.erase u₁) _ hmem_u₂]
    have hu₁ : zExt t₁ t₂ u₁ = t₁ := by simp [zExt]
    have hu₂ : zExt t₁ t₂ u₂ = t₂ := by simp [zExt, hne.symm]
    rw [hu₁, hu₂, ← mul_assoc]
    congr 1
    refine Finset.prod_congr rfl fun v hv => ?_
    have hv₂ : v ≠ u₂ := (Finset.mem_erase.mp hv).1
    have hv₁ : v ≠ u₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
    simp [zExt, hv₁, hv₂]
  have heval_ext : ∀ t₁ t₂ : ℂ, evalPoly c (zExt t₁ t₂) =
      S false false + S true false * t₁ + S false true * t₂ + S true true * (t₁ * t₂) := by
    intro t₁ t₂
    unfold evalPoly
    have hsplit : ∀ σ : V → Bool,
        c σ * ∏ v : V, (if σ v then zExt t₁ t₂ v else 1) =
        (if σ u₁ = false ∧ σ u₂ = false then
          c σ * ∏ v ∈ rest, (if σ v then zExt 0 0 v else 1) else 0) +
        (if σ u₁ = true ∧ σ u₂ = false then
          c σ * ∏ v ∈ rest, (if σ v then zExt 0 0 v else 1) else 0) * t₁ +
        (if σ u₁ = false ∧ σ u₂ = true then
          c σ * ∏ v ∈ rest, (if σ v then zExt 0 0 v else 1) else 0) * t₂ +
        (if σ u₁ = true ∧ σ u₂ = true then
          c σ * ∏ v ∈ rest, (if σ v then zExt 0 0 v else 1) else 0) * (t₁ * t₂) := by
      intro σ
      rw [hprod_split t₁ t₂ σ]
      cases h1 : σ u₁ <;> cases h2 : σ u₂ <;> simp <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul]
    rfl
  have heval_contract : evalPoly (fun σ' => c (lift σ')) z' =
      S false false + S true true * z' ⟨u₁, hne⟩ := by
    have hbi : ∀ b : Bool,
        S b b = ∑ σ' : V' → Bool, if σ' ⟨u₁, hne⟩ = b then
          c (lift σ') * ∏ v' ∈ Finset.univ.erase (⟨u₁, hne⟩ : V'),
            (if σ' v' then z' v' else 1) else 0 := by
      intro b
      dsimp [S]
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_bij (fun σ hσ => fun v' : V' => σ v'.1) ?_ ?_ ?_ ?_
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        exact hσ.1
      · intro σ₁ h₁ σ₂ h₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        funext v
        by_cases hv : v = u₂
        · subst hv; rw [h₁.2, h₂.2]
        · exact congrFun heq ⟨v, hv⟩
      · intro σ' hσ'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ'
        refine ⟨lift σ', ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by simp [lift, hne, hσ'], by simp [lift, hσ']⟩
        · funext v'
          simp [lift, v'.2]
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        have hlift : lift (fun v' : V' => σ v'.1) = σ := by
          funext v
          by_cases hv : v = u₂
          · subst hv; simp [lift, hσ.1, hσ.2]
          · simp [lift, hv]
        rw [hlift]
        congr 1
        refine Finset.prod_bij (fun v hv => ⟨v, (Finset.mem_erase.mp hv).1⟩) ?_ ?_ ?_ ?_
        · intro v hv
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          intro heq
          have hv₁ : v ≠ u₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
          exact hv₁ (congrArg Subtype.val heq)
        · intro v₁ _ v₂ _ heq
          exact congrArg Subtype.val heq
        · intro v' hv'
          refine ⟨v'.1, ?_, by ext; rfl⟩
          simp only [rest, Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨v'.2, fun h1 => (Finset.mem_erase.mp hv').1 (Subtype.ext h1)⟩
        · intro v hv
          have hv₂ : v ≠ u₂ := (Finset.mem_erase.mp hv).1
          have hv₁ : v ≠ u₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
          simp [zExt, hv₁, hv₂]
    rw [hbi false, hbi true]
    unfold evalPoly
    have hsplit' : ∀ σ' : V' → Bool,
        c (lift σ') * ∏ v' : V', (if σ' v' then z' v' else 1) =
        (if σ' ⟨u₁, hne⟩ = false then
          c (lift σ') * ∏ v' ∈ Finset.univ.erase (⟨u₁, hne⟩ : V'),
            (if σ' v' then z' v' else 1) else 0) +
        (if σ' ⟨u₁, hne⟩ = true then
          c (lift σ') * ∏ v' ∈ Finset.univ.erase (⟨u₁, hne⟩ : V'),
            (if σ' v' then z' v' else 1) else 0) * z' ⟨u₁, hne⟩ := by
      intro σ'
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨u₁, hne⟩ : V'))]
      cases h : σ' ⟨u₁, hne⟩ <;> (simp; try ring)
    simp_rw [hsplit', Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [heval_contract]
  refine quadratic_asano (B := S true false) (C := S false true) ?_ (hz' ⟨u₁, hne⟩)
  intro t ht
  have h1 : evalPoly c (zExt t t) =
      S false false + (S true false + S false true) * t + S true true * t ^ 2 := by
    rw [heval_ext t t]
    ring
  rw [← h1]
  apply hc
  intro v
  dsimp [zExt]
  split_ifs with h1 h2
  · exact ht
  · exact ht
  · exact hz' ⟨v, h2⟩

/- Section 3: Open polydisk Lee-Yang theorem -/

private noncomputable def weight {V E : Type} (ends : E → Sym2 V) (J : E → ℝ)
    (S : Finset E) (σ : V → Bool) : ℂ :=
  Complex.exp ((∑ e ∈ S, J e * edgeSpin σ (ends e) : ℝ) : ℂ)

private lemma evalPoly_weight_ne_zero_open {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (J : E → ℝ) (S : Finset E)
    (hnd : ∀ e ∈ S, ¬ (ends e).IsDiag) (hJ : ∀ e ∈ S, 0 ≤ J e) :
    ∀ z : V → ℂ, (∀ v, ‖z v‖ < 1) → evalPoly (weight ends J S) z ≠ 0 := by
  induction S using Finset.induction_on with
  | empty =>
    intro z hz
    have hw : weight ends J ∅ = fun _ => (1 : ℂ) := by
      ext σ; simp [weight]
    rw [hw]
    exact evalPoly_ne_zero_const_one hz
  | @insert e S he ih =>
    have hnd_e : ¬ (ends e).IsDiag := hnd e (Finset.mem_insert_self _ _)
    have hJ_e : 0 ≤ J e := hJ e (Finset.mem_insert_self _ _)
    have ih' := ih (fun b hb => hnd b (Finset.mem_insert_of_mem hb))
      (fun b hb => hJ b (Finset.mem_insert_of_mem hb))
    obtain ⟨u, v, huv_eq⟩ : ∃ u v : V, ends e = s(u, v) := by
      induction h : ends e using Sym2.inductionOn with
      | _ u v => exact ⟨u, v, rfl⟩
    have huv : u ≠ v := by
      intro hEq
      subst hEq
      exact hnd_e (huv_eq ▸ Sym2.mk_isDiag_iff.mpr rfl)
    let c₀ : (V ⊕ Bool → Bool) → ℂ :=
      fun τ => weight ends J S (τ ∘ Sum.inl) * edgeCoeff (J e) (τ ∘ Sum.inr)
    have hc₀ : ∀ z₀ : V ⊕ Bool → ℂ, (∀ x, ‖z₀ x‖ < 1) → evalPoly c₀ z₀ ≠ 0 := by
      intro z₀ hz₀
      have hsum : z₀ = Sum.elim (z₀ ∘ Sum.inl) (z₀ ∘ Sum.inr) := by
        ext x; cases x <;> rfl
      rw [hsum, evalPoly_prod]
      exact mul_ne_zero (ih' _ fun w => hz₀ (Sum.inl w))
        (single_edge_ne_zero hJ_e fun b => hz₀ (Sum.inr b))
    have hc₁ := asano_contract hc₀ (u₁ := Sum.inl u) (u₂ := Sum.inr false) (by simp)
    let e₁ : Option V ≃ {x : V ⊕ Bool // x ≠ Sum.inr false} :=
      { toFun := fun
          | none => ⟨Sum.inr true, by simp⟩
          | some w => ⟨Sum.inl w, by simp⟩
        invFun := fun
          | ⟨Sum.inl w, _⟩ => some w
          | ⟨Sum.inr true, _⟩ => none
          | ⟨Sum.inr false, h⟩ => absurd rfl h
        left_inv := fun o => by cases o <;> rfl
        right_inv := fun x => by
          rcases x with ⟨x, hx⟩
          cases x with
          | inl w => rfl
          | inr b => cases b with
            | false => exact absurd rfl hx
            | true => rfl }
    let c₁ : (Option V → Bool) → ℂ := fun σ₁ =>
      c₀ (fun x => if h : x = Sum.inr false then σ₁ (some u) else σ₁ (e₁.symm ⟨x, h⟩))
    have hc₁' : ∀ z₁ : Option V → ℂ, (∀ x, ‖z₁ x‖ < 1) → evalPoly c₁ z₁ ≠ 0 := by
      intro z₁ hz₁
      have htr := evalPoly_equiv e₁
        (fun σ' : {x : V ⊕ Bool // x ≠ Sum.inr false} → Bool =>
          c₀ (fun x => if h : x = Sum.inr false then σ' ⟨Sum.inl u, by simp⟩ else σ' ⟨x, h⟩))
        (z₁ ∘ e₁.symm)
      have h1 : (fun σ₁ : Option V → Bool =>
          c₀ (fun x => if h : x = Sum.inr false then (σ₁ ∘ e₁.symm) ⟨Sum.inl u, by simp⟩
            else (σ₁ ∘ e₁.symm) ⟨x, h⟩)) = c₁ := by
        ext σ₁
        rfl
      have h2 : (z₁ ∘ e₁.symm) ∘ e₁ = z₁ := by ext x; simp
      rw [h1, h2] at htr
      rw [htr]
      exact hc₁ (z₁ ∘ e₁.symm) fun x => hz₁ (e₁.symm x)
    have hc₂ := asano_contract hc₁' (u₁ := some v) (u₂ := none) (by simp)
    let e₂ : V ≃ {x : Option V // x ≠ none} :=
      { toFun := fun w => ⟨some w, by simp⟩
        invFun := fun
          | ⟨some w, _⟩ => w
          | ⟨none, h⟩ => absurd rfl h
        left_inv := fun _ => rfl
        right_inv := fun x => by
          rcases x with ⟨o, ho⟩
          cases o with
          | none => exact absurd rfl ho
          | some w => rfl }
    intro z hz
    have htr2 := evalPoly_equiv e₂
      (fun σ' : {x : Option V // x ≠ none} → Bool =>
        c₁ (fun x => if h : x = none then σ' ⟨some v, by simp⟩ else σ' ⟨x, h⟩))
      (z ∘ e₂.symm)
    have hcoef : (fun σ : V → Bool =>
        c₁ (fun x => if h : x = none then (σ ∘ e₂.symm) ⟨some v, by simp⟩
          else (σ ∘ e₂.symm) ⟨x, h⟩)) = weight ends J (insert e S) := by
      ext σ
      dsimp only [c₁, c₀, weight, edgeCoeff]
      have hcomp_l : (fun w : V =>
          if h : (Sum.inl w : V ⊕ Bool) = Sum.inr false then
            (if h' : (some u : Option V) = none then (σ ∘ e₂.symm) ⟨some v, by simp⟩
              else (σ ∘ e₂.symm) ⟨some u, h'⟩)
          else
            (if h' : e₁.symm ⟨Sum.inl w, h⟩ = none then (σ ∘ e₂.symm) ⟨some v, by simp⟩
              else (σ ∘ e₂.symm) ⟨e₁.symm ⟨Sum.inl w, h⟩, h'⟩)) = σ := by
        ext w
        simp [e₁, e₂]
      have hf : (if h : (Sum.inr false : V ⊕ Bool) = Sum.inr false then
          (if h' : (some u : Option V) = none then (σ ∘ e₂.symm) ⟨some v, by simp⟩
            else (σ ∘ e₂.symm) ⟨some u, h'⟩)
        else
          (if h' : e₁.symm ⟨Sum.inr false, h⟩ = none then (σ ∘ e₂.symm) ⟨some v, by simp⟩
            else (σ ∘ e₂.symm) ⟨e₁.symm ⟨Sum.inr false, h⟩, h'⟩)) = σ u := by
        simp [e₂]
      have ht : (if h : (Sum.inr true : V ⊕ Bool) = Sum.inr false then
          (if h' : (some u : Option V) = none then (σ ∘ e₂.symm) ⟨some v, by simp⟩
            else (σ ∘ e₂.symm) ⟨some u, h'⟩)
        else
          (if h' : e₁.symm ⟨Sum.inr true, h⟩ = none then (σ ∘ e₂.symm) ⟨some v, by simp⟩
            else (σ ∘ e₂.symm) ⟨e₁.symm ⟨Sum.inr true, h⟩, h'⟩)) = σ v := by
        simp [e₁, e₂]
      change Complex.exp ((∑ b ∈ S, J b * edgeSpin (fun w =>
          if h : (Sum.inl w : V ⊕ Bool) = Sum.inr false then
            (if h' : (some u : Option V) = none then (σ ∘ e₂.symm) ⟨some v, by simp⟩
              else (σ ∘ e₂.symm) ⟨some u, h'⟩)
          else
            (if h' : e₁.symm ⟨Sum.inl w, h⟩ = none then (σ ∘ e₂.symm) ⟨some v, by simp⟩
              else (σ ∘ e₂.symm) ⟨e₁.symm ⟨Sum.inl w, h⟩, h'⟩)) (ends b) : ℝ) : ℂ) *
        Complex.exp ((J e * (spin (if h : (Sum.inr false : V ⊕ Bool) = Sum.inr false then
            (if h' : (some u : Option V) = none then (σ ∘ e₂.symm) ⟨some v, by simp⟩
              else (σ ∘ e₂.symm) ⟨some u, h'⟩)
          else
            (if h' : e₁.symm ⟨Sum.inr false, h⟩ = none then (σ ∘ e₂.symm) ⟨some v, by simp⟩
              else (σ ∘ e₂.symm) ⟨e₁.symm ⟨Sum.inr false, h⟩, h'⟩)) *
          spin (if h : (Sum.inr true : V ⊕ Bool) = Sum.inr false then
            (if h' : (some u : Option V) = none then (σ ∘ e₂.symm) ⟨some v, by simp⟩
              else (σ ∘ e₂.symm) ⟨some u, h'⟩)
          else
            (if h' : e₁.symm ⟨Sum.inr true, h⟩ = none then (σ ∘ e₂.symm) ⟨some v, by simp⟩
              else (σ ∘ e₂.symm) ⟨e₁.symm ⟨Sum.inr true, h⟩, h'⟩))) : ℝ) : ℂ) = _
      rw [hcomp_l, hf, ht, ← Complex.exp_add, Finset.sum_insert he, huv_eq, edgeSpin_mk]
      congr 1
      push_cast
      ring
    have hz_eq : (z ∘ e₂.symm) ∘ e₂ = z := by ext w; simp
    rw [hcoef, hz_eq] at htr2
    rw [htr2]
    exact hc₂ (z ∘ e₂.symm) fun x => hz (e₂.symm x)

/- Section 4: Connected-component factorization and loop stripping -/

private lemma common_edge' {V E : Type} {ends : E → Sym2 V} {e : E} {u v : V}
    (hu : u ∈ ends e) (hv : v ∈ ends e) : (adj ends).Reachable u v := by
  by_cases h : u = v
  · subst h; exact .refl _
  obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hu
  rw [hw, Sym2.mem_iff] at hv
  have hadj : (adj ends).Adj u v := by
    rw [adj, SimpleGraph.fromRel_adj]
    exact ⟨h, Or.inl ⟨e, by rw [hv.resolve_left (Ne.symm h)]; exact hw⟩⟩
  exact hadj.reachable

private lemma sym2Subtype_exists {V : Type} {p : V → Prop} (s : Sym2 V)
    (hs : ∀ v ∈ s, p v) : ∃ s' : Sym2 {v : V // p v}, Sym2.map Subtype.val s' = s := by
  induction s using Sym2.inductionOn with
  | _ u v =>
    exact ⟨s(⟨u, hs u (Sym2.mem_mk_left _ _)⟩, ⟨v, hs v (Sym2.mem_mk_right _ _)⟩),
      Sym2.map_mk _ _ _⟩

private noncomputable def sym2Subtype {V : Type} {p : V → Prop} (s : Sym2 V)
    (hs : ∀ v ∈ s, p v) : Sym2 {v : V // p v} :=
  Classical.choose (sym2Subtype_exists s hs)

private lemma sym2Subtype_map {V : Type} {p : V → Prop} (s : Sym2 V) (hs : ∀ v ∈ s, p v) :
    Sym2.map Subtype.val (sym2Subtype s hs) = s :=
  Classical.choose_spec (sym2Subtype_exists s hs)

private abbrev compVert {V E : Type} (ends : E → Sym2 V)
    (C : (adj ends).ConnectedComponent) : Type :=
  {v : V // (adj ends).connectedComponentMk v = C}

private abbrev compEdge {V E : Type} (ends : E → Sym2 V)
    (C : (adj ends).ConnectedComponent) : Type :=
  {e : E // ∀ v ∈ ends e, (adj ends).connectedComponentMk v = C}

private noncomputable def compEnds {V E : Type} (ends : E → Sym2 V)
    (C : (adj ends).ConnectedComponent) (e : compEdge ends C) : Sym2 (compVert ends C) :=
  sym2Subtype (ends e.1) e.2

private lemma compEnds_map {V E : Type} (ends : E → Sym2 V)
    (C : (adj ends).ConnectedComponent) (e : compEdge ends C) :
    Sym2.map Subtype.val (compEnds ends C e) = ends e.1 :=
  sym2Subtype_map (ends e.1) e.2

private lemma compEnds_not_isDiag {V E : Type} (ends : E → Sym2 V)
    (C : (adj ends).ConnectedComponent) (e : compEdge ends C)
    (hnd : ¬ (ends e.1).IsDiag) : ¬ (compEnds ends C e).IsDiag := by
  intro hd
  apply hnd
  rw [← compEnds_map ends C e]
  exact Sym2.IsDiag.map hd

private lemma edgeSpin_comp {V E : Type} (ends : E → Sym2 V)
    (C : (adj ends).ConnectedComponent) (σ : V → Bool) (e : compEdge ends C) :
    edgeSpin (fun v : compVert ends C => σ v.1) (compEnds ends C e) =
      edgeSpin σ (ends e.1) := by
  have h := compEnds_map ends C e
  generalize compEnds ends C e = s at h
  induction s using Sym2.inductionOn with
  | _ u v =>
    rw [← h, Sym2.map_mk]
    rfl

private lemma comp_connected {V E : Type} (ends : E → Sym2 V)
    (C : (adj ends).ConnectedComponent) : (adj (compEnds ends C)).Connected := by
  have hne : Nonempty (compVert ends C) := by
    induction C using SimpleGraph.ConnectedComponent.ind with
    | _ w => exact ⟨⟨w, rfl⟩⟩
  refine ⟨fun u v => ?_⟩
  have hreach : (adj ends).Reachable u.1 v.1 :=
    SimpleGraph.ConnectedComponent.exact (u.2.trans v.2.symm)
  obtain ⟨w⟩ := hreach
  have hlift : ∀ {a b : V} (p : (adj ends).Walk a b)
      (ha : (adj ends).connectedComponentMk a = C)
      (hb : (adj ends).connectedComponentMk b = C),
      (adj (compEnds ends C)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b p
    induction p with
    | nil => intro ha hb; exact .refl _
    | @cons a b c hadj p' ih =>
      intro ha hc
      have hb : (adj ends).connectedComponentMk b = C :=
        (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm.trans ha
      rw [adj, SimpleGraph.fromRel_adj] at hadj
      obtain ⟨e, he⟩ : ∃ e, ends e = s(a, b) := by
        rcases hadj.2 with h1 | ⟨e, h2⟩
        · exact h1
        · exact ⟨e, h2.trans Sym2.eq_swap⟩
      have heC : ∀ x ∈ ends e, (adj ends).connectedComponentMk x = C := by
        intro x hx
        rw [he, Sym2.mem_iff] at hx
        rcases hx with rfl | rfl
        · exact ha
        · exact hb
      have hstep : (adj (compEnds ends C)).Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
        rw [adj, SimpleGraph.fromRel_adj]
        refine ⟨fun hEq => hadj.1 (congrArg Subtype.val hEq), Or.inl ⟨⟨e, heC⟩, ?_⟩⟩
        apply Sym2.map.injective Subtype.val_injective
        rw [compEnds_map, Sym2.map_mk, he]
      exact hstep.reachable.trans (ih hb hc)
  exact hlift w u.2 v.2

private lemma edge_has_comp {V E : Type} (ends : E → Sym2 V) (e : E) :
    ∃! C : (adj ends).ConnectedComponent, ∀ v ∈ ends e, (adj ends).connectedComponentMk v = C := by
  induction h : ends e using Sym2.inductionOn with
  | _ u v =>
    refine ⟨(adj ends).connectedComponentMk u, ?_, ?_⟩
    · intro x hx
      rw [Sym2.mem_iff] at hx
      rcases hx with rfl | rfl
      · rfl
      · exact (SimpleGraph.ConnectedComponent.sound
          (common_edge' (e := e) (h ▸ Sym2.mem_mk_left _ _)
            (h ▸ Sym2.mem_mk_right _ _))).symm
    · intro C hC
      exact (hC u (Sym2.mem_mk_left _ _)).symm

private lemma evalPoly_factor_components {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (ends : E → Sym2 V) (J : E → ℝ) (z : V → ℂ)
    [Fintype (adj ends).ConnectedComponent]
    [∀ C, Fintype (compVert ends C)]
    [∀ C, Fintype (compEdge ends C)]
    [∀ C, DecidableEq (compVert ends C)] :
    evalPoly (weight ends J Finset.univ) z =
      ∏ C : (adj ends).ConnectedComponent,
        evalPoly (weight (compEnds ends C) (fun e => J e.1) Finset.univ)
          (fun v : compVert ends C => z v.1) := by
  classical
  let Comp := (adj ends).ConnectedComponent
  let eVert : (Σ C : Comp, compVert ends C) ≃ V :=
    { toFun := fun x => x.2.1
      invFun := fun v => ⟨(adj ends).connectedComponentMk v, ⟨v, rfl⟩⟩
      left_inv := fun ⟨C, ⟨v, hv⟩⟩ => by subst hv; rfl
      right_inv := fun _ => rfl }
  let eEdge : (Σ C : Comp, compEdge ends C) ≃ E :=
    { toFun := fun x => x.2.1
      invFun := fun e =>
        let C := Classical.choose (edge_has_comp ends e)
        ⟨C, ⟨e, (Classical.choose_spec (edge_has_comp ends e)).1⟩⟩
      left_inv := fun ⟨C, ⟨e, he⟩⟩ => by
        have hEq : Classical.choose (edge_has_comp ends e) = C :=
          (Classical.choose_spec (edge_has_comp ends e)).2 C he |>.symm
        cases hEq
        rfl
      right_inv := fun _ => rfl }
  let eSpin : (V → Bool) ≃ ((C : Comp) → compVert ends C → Bool) :=
    { toFun := fun σ C v => σ v.1
      invFun := fun τ v => τ ((adj ends).connectedComponentMk v) ⟨v, rfl⟩
      left_inv := fun _ => rfl
      right_inv := fun τ => by
        funext C ⟨v, hv⟩
        subst hv
        rfl }
  unfold evalPoly
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv eSpin _ _ ?_
  intro σ
  rw [Finset.prod_mul_distrib]
  congr 1
  · unfold weight
    rw [← Complex.exp_sum]
    congr 1
    rw [← Complex.ofReal_sum]
    congr 1
    rw [← Fintype.sum_equiv eEdge (fun x => J x.2.1 * edgeSpin σ (ends x.2.1))
      (fun e => J e * edgeSpin σ (ends e)) (fun _ => rfl)]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun e _ => ?_
    simp only [eSpin, Equiv.coe_fn_mk]
    rw [edgeSpin_comp]
  · rw [← Fintype.prod_equiv eVert (fun x => if σ x.2.1 then z x.2.1 else 1)
      (fun v => if σ v then z v else 1) (fun _ => rfl)]
    rw [Fintype.prod_sigma]
    rfl

private lemma Z_eq_exp_mul_evalPoly {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (ends : E → Sym2 V) (J : E → ℝ) (t : ℝ) :
    Z ends J t = Complex.exp (-Complex.I * (Fintype.card V : ℂ) * (t : ℂ)) *
      evalPoly (weight ends J Finset.univ) (fun _ => Complex.exp (2 * Complex.I * (t : ℂ))) := by
  unfold Z evalPoly weight
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← mul_assoc, mul_comm (Complex.exp _) (Complex.exp _), mul_assoc, ← Complex.exp_add]
  have hprod : ∏ v : V, (if σ v then Complex.exp (2 * Complex.I * (t : ℂ)) else (1 : ℂ)) =
      Complex.exp (Complex.I * (t : ℂ) * ((∑ v : V, spin (σ v) : ℝ) : ℂ) +
        Complex.I * (Fintype.card V : ℂ) * (t : ℂ)) := by
    have hterm : ∀ v : V, (if σ v then Complex.exp (2 * Complex.I * (t : ℂ)) else (1 : ℂ)) =
        Complex.exp (Complex.I * (t : ℂ) * ((spin (σ v) : ℂ) + 1)) := by
      intro v
      cases σ v <;> simp [spin]
      · congr 1; ring
    simp_rw [hterm, ← Complex.exp_sum]
    congr 1
    simp only [Complex.ofReal_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, mul_add, ← Finset.mul_sum]
    ring
  rw [hprod, ← Complex.exp_add]
  congr 1
  simp only [edgeSpin]
  ring

private lemma Z_factor_components {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (ends : E → Sym2 V) (J : E → ℝ) (t : ℝ)
    [Fintype (adj ends).ConnectedComponent]
    [∀ C, Fintype (compVert ends C)]
    [∀ C, Fintype (compEdge ends C)]
    [∀ C, DecidableEq (compVert ends C)] :
    Z ends J t = ∏ C : (adj ends).ConnectedComponent,
      Z (compEnds ends C) (fun e => J e.1) t := by
  let Comp := (adj ends).ConnectedComponent
  rw [Z_eq_exp_mul_evalPoly, evalPoly_factor_components]
  simp_rw [Z_eq_exp_mul_evalPoly]
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
  congr 1
  congr 1
  have hcard : Fintype.card V = ∑ C : Comp, Fintype.card (compVert ends C) := by
    let eVert : (Σ C : Comp, compVert ends C) ≃ V :=
      { toFun := fun x => x.2.1
        invFun := fun v => ⟨(adj ends).connectedComponentMk v, ⟨v, rfl⟩⟩
        left_inv := fun ⟨C, ⟨v, hv⟩⟩ => by subst hv; rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.card_congr eVert, Fintype.card_sigma]
  rw [hcard, Nat.cast_sum]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => by ring

private lemma adj_strip_loops {V E : Type} (ends : E → Sym2 V) :
    adj (fun e : {e : E // ¬ (ends e).IsDiag} => ends e.1) = adj ends := by
  ext u v
  simp only [adj, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, ⟨e, he⟩ | ⟨e, he⟩⟩
    · exact ⟨hne, Or.inl ⟨e.1, he⟩⟩
    · exact ⟨hne, Or.inr ⟨e.1, he⟩⟩
  · rintro ⟨hne, ⟨e, he⟩ | ⟨e, he⟩⟩
    · have hnd : ¬ (ends e).IsDiag := by rw [he, Sym2.mk_isDiag_iff]; exact hne
      exact ⟨hne, Or.inl ⟨⟨e, hnd⟩, he⟩⟩
    · have hnd : ¬ (ends e).IsDiag := by rw [he, Sym2.mk_isDiag_iff]; exact hne.symm
      exact ⟨hne, Or.inr ⟨⟨e, hnd⟩, he⟩⟩

private lemma Z_strip_loops {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (ends : E → Sym2 V) (J : E → ℝ) (t : ℝ)
    [DecidablePred (fun e : E => (ends e).IsDiag)]
    [Fintype {e : E // ¬ (ends e).IsDiag}] :
    Z ends J t =
      ((Real.exp (∑ e ∈ Finset.univ.filter (fun e => (ends e).IsDiag), J e) : ℝ) : ℂ) *
      Z (fun e : {e : E // ¬ (ends e).IsDiag} => ends e.1) (fun e => J e.1) t := by
  unfold Z
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  rw [← add_assoc, ← Complex.ofReal_add]
  congr 1
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : E => (ends e).IsDiag)]
  congr 1
  · refine Finset.sum_congr rfl fun e he => ?_
    have hd : (ends e).IsDiag := (Finset.mem_filter.mp he).2
    have hsp : Sym2.lift ⟨fun u v => spin (σ u) * spin (σ v), fun u v => mul_comm _ _⟩ (ends e) = 1 :=
      edgeSpin_diag σ hd
    rw [hsp, mul_one]
  · refine Finset.sum_bij (fun e he => ⟨e, (Finset.mem_filter.mp he).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun e _ => ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩, rfl⟩)
      (fun _ _ => rfl)

/- Section 5: Boundary Lee-Yang theorem on connected loopless graphs -/

private lemma walk_exit_vertex {V E : Type} [DecidableEq V] (ends : E → Sym2 V) (p : V) :
    let V' := {v : V // v ≠ p}
    let E' := {e : E // p ∉ ends e}
    let ends' : E' → Sym2 V' := fun e => sym2Subtype (ends e.1) (fun x hx h => e.2 (h ▸ hx))
    ∀ {a b : V}, (adj ends).Walk a b → (hb : b ≠ p) →
      (a = p → ∃ (u : V) (hu : u ≠ p), (adj ends).Adj p u ∧
        (adj ends').Reachable ⟨u, hu⟩ ⟨b, hb⟩) ∧
      (∀ (ha : a ≠ p), (adj ends').Reachable ⟨a, ha⟩ ⟨b, hb⟩ ∨
        ∃ (u : V) (hu : u ≠ p), (adj ends).Adj p u ∧
          (adj ends').Reachable ⟨u, hu⟩ ⟨b, hb⟩) := by
  intro V' E' ends' a b w
  have hends'_map : ∀ e : E', Sym2.map Subtype.val (ends' e) = ends e.1 :=
    fun e => sym2Subtype_map (ends e.1) _
  induction w with
  | nil =>
    intro hb
    exact ⟨fun ha => absurd ha hb, fun _ => Or.inl (.refl _)⟩
  | @cons a c b hadj w' ih =>
    intro hb
    obtain ⟨ih1, ih2⟩ := ih hb
    by_cases hc : c = p
    · subst hc
      obtain ⟨u, hu, hadj_pu, hreach⟩ := ih1 rfl
      exact ⟨fun ha => absurd ha hadj.ne, fun _ => Or.inr ⟨u, hu, hadj_pu, hreach⟩⟩
    · rcases ih2 hc with hcb | ⟨u, hu, hadj_pu, hreach⟩
      · refine ⟨fun ha => ⟨c, hc, ha ▸ hadj, hcb⟩, fun ha => Or.inl ?_⟩
        have hadj' : (adj ends').Adj ⟨a, ha⟩ ⟨c, hc⟩ := by
          rw [adj, SimpleGraph.fromRel_adj] at hadj ⊢
          obtain ⟨e, he⟩ : ∃ e, ends e = s(a, c) := by
            rcases hadj.2 with h1 | ⟨e, h2⟩
            · exact h1
            · exact ⟨e, h2.trans Sym2.eq_swap⟩
          have hp_not : p ∉ ends e := by
            rw [he, Sym2.mem_iff]
            rintro (rfl | rfl)
            · exact ha rfl
            · exact hc rfl
          refine ⟨fun hEq => hadj.1 (congrArg Subtype.val hEq), Or.inl ⟨⟨e, hp_not⟩, ?_⟩⟩
          apply Sym2.map.injective Subtype.val_injective
          rw [hends'_map ⟨e, hp_not⟩, Sym2.map_mk, he]
        exact hadj'.reachable.trans hcb
      · exact ⟨fun _ => ⟨u, hu, hadj_pu, hreach⟩, fun _ => Or.inr ⟨u, hu, hadj_pu, hreach⟩⟩

private lemma evalPoly_weight_ne_zero_boundary :
    ∀ (n : ℕ) (V E : Type) [Fintype V] [DecidableEq V] [Fintype E]
      (ends : E → Sym2 V) (J : E → ℝ),
      Fintype.card V = n →
      (∀ e, ¬ (ends e).IsDiag) → (adj ends).Connected → (∀ e, 0 < J e) →
      ∀ (z : V → ℂ), (∀ v, ‖z v‖ ≤ 1) → (∃ p : V, ‖z p‖ < 1) →
      evalPoly (weight ends J Finset.univ) z ≠ 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V E _ _ _ ends J hcard hnd hconn hJ z hz ⟨p, hp⟩
    classical
    let V' := {v : V // v ≠ p}
    let E' := {e : E // p ∉ ends e}
    let ends' : E' → Sym2 V' := fun e => sym2Subtype (ends e.1) (fun x hx h => e.2 (h ▸ hx))
    have hends'_map : ∀ e : E', Sym2.map Subtype.val (ends' e) = ends e.1 :=
      fun e => sym2Subtype_map (ends e.1) _
    have hends'_nd : ∀ e : E', ¬ (ends' e).IsDiag := by
      intro e hd
      apply hnd e.1
      rw [← hends'_map e]
      exact Sym2.IsDiag.map hd
    -- Split evalPoly into A + B * z p
    let Afun : ℝ → ℂ := fun r =>
      ∑ σ : V → Bool, if σ p = false then
        weight ends J Finset.univ σ *
        ∏ v ∈ Finset.univ.erase p, (if σ v then (r : ℂ) * z v else 1) else 0
    let Bfun : ℝ → ℂ := fun r =>
      ∑ σ : V → Bool, if σ p = true then
        weight ends J Finset.univ σ *
        ∏ v ∈ Finset.univ.erase p, (if σ v then (r : ℂ) * z v else 1) else 0
    have hAB : ∀ (r : ℝ) (ζ : ℂ),
        evalPoly (weight ends J Finset.univ) (fun v => if v = p then ζ else (r : ℂ) * z v) =
        Afun r + Bfun r * ζ := by
      intro r ζ
      unfold evalPoly
      have hterm : ∀ σ : V → Bool,
          weight ends J Finset.univ σ *
            (∏ v : V, if σ v then (if v = p then ζ else (r : ℂ) * z v) else 1) =
          (if σ p = false then weight ends J Finset.univ σ *
            ∏ v ∈ Finset.univ.erase p, (if σ v then (r : ℂ) * z v else 1) else 0) +
          (if σ p = true then weight ends J Finset.univ σ *
            ∏ v ∈ Finset.univ.erase p, (if σ v then (r : ℂ) * z v else 1) else 0) * ζ := by
        intro σ
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)]
        have hprod_eq : (∏ v ∈ Finset.univ.erase p,
            if σ v then (if v = p then ζ else (r : ℂ) * z v) else 1) =
            ∏ v ∈ Finset.univ.erase p, (if σ v then (r : ℂ) * z v else 1) := by
          refine Finset.prod_congr rfl fun v hv => ?_
          simp [(Finset.mem_erase.mp hv).1]
        rw [hprod_eq]
        cases h : σ p <;> (simp; try ring)
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
      rfl
    have heval_z : evalPoly (weight ends J Finset.univ) z = Afun 1 + Bfun 1 * z p := by
      rw [← hAB 1 (z p)]
      congr 1
      ext v
      split_ifs with hv
      · subst hv; rfl
      · simp
    -- Step A: Afun 1 ≠ 0 via pinning p and decomposing G - p into connected components
    let z' : V' → ℂ := fun u =>
      z u.1 * ∏ e ∈ Finset.univ.filter (fun e : E => ends e = s(p, u.1)),
        Complex.exp ((-2 * J e : ℝ) : ℂ)
    have hA_eq : Afun 1 =
        (∏ e ∈ Finset.univ.filter (fun e : E => p ∈ ends e), Complex.exp (J e : ℂ)) *
        evalPoly (weight ends' (fun e => J e.1) Finset.univ) z' := by
      dsimp only [Afun]
      unfold evalPoly
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_bij (fun σ _ => fun u : V' => σ u.1) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro σ₁ h₁ σ₂ h₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        funext v
        by_cases hv : v = p
        · subst hv; rw [h₁, h₂]
        · exact congrFun heq ⟨v, hv⟩
      · intro τ _
        refine ⟨fun v => if hv : v = p then false else τ ⟨v, hv⟩, ?_, ?_⟩
        · simp
        · funext u; simp [u.2]
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        -- Split edge sum into p ∈ ends e and p ∉ ends e
        have hweight_split : weight ends J Finset.univ σ =
            (∏ e ∈ Finset.univ.filter (fun e : E => p ∈ ends e),
              Complex.exp (J e : ℂ) *
                Complex.exp ((J e * (edgeSpin σ (ends e) - 1) : ℝ) : ℂ)) *
            weight ends' (fun e => J e.1) Finset.univ (fun u : V' => σ u.1) := by
          unfold weight
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : E => p ∈ ends e),
            Complex.ofReal_add, Complex.exp_add]
          congr 1
          · rw [Complex.ofReal_sum, Complex.exp_sum]
            refine Finset.prod_congr rfl fun e _ => ?_
            rw [← Complex.exp_add]
            congr 1
            push_cast
            ring
          · congr 1
            congr 1
            have hsub : (∑ e ∈ Finset.univ.filter (fun e : E => p ∉ ends e),
                J e * edgeSpin σ (ends e)) =
                ∑ e : E', J e.1 * edgeSpin σ (ends e.1) := by
              refine Finset.sum_bij (fun e he => ⟨e, (Finset.mem_filter.mp he).2⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => congrArg Subtype.val h)
                (fun e _ => ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩, rfl⟩)
                (fun _ _ => rfl)
            rw [hsub]
            refine Finset.sum_congr rfl fun e _ => ?_
            congr 1
            have hm := hends'_map e
            generalize ends' e = s at hm
            induction s using Sym2.inductionOn with
            | _ u v =>
              rw [← hm, Sym2.map_mk]
              rfl
        rw [hweight_split, Finset.prod_mul_distrib]
        -- Group incident-edge exponentials by the other endpoint u : V'
        have hinc_group : (∏ e ∈ Finset.univ.filter (fun e : E => p ∈ ends e),
            Complex.exp ((J e * (edgeSpin σ (ends e) - 1) : ℝ) : ℂ)) =
            ∏ u : V', if σ u.1 then
              ∏ e ∈ Finset.univ.filter (fun e : E => ends e = s(p, u.1)),
                Complex.exp ((-2 * J e : ℝ) : ℂ) else 1 := by
          have hfiber : ∀ e ∈ Finset.univ.filter (fun e : E => p ∈ ends e),
              ∃ u : V', ends e = s(p, u.1) := by
            intro e he
            have hpe : p ∈ ends e := (Finset.mem_filter.mp he).2
            obtain ⟨u, hu⟩ := Sym2.mem_iff_exists.mp hpe
            have hup : u ≠ p := by
              intro hEq
              subst hEq
              exact hnd e (hu ▸ Sym2.mk_isDiag_iff.mpr rfl)
            exact ⟨⟨u, hup⟩, hu⟩
          have hpart : (∏ e ∈ Finset.univ.filter (fun e : E => p ∈ ends e),
              Complex.exp ((J e * (edgeSpin σ (ends e) - 1) : ℝ) : ℂ)) =
              ∏ u : V', ∏ e ∈ Finset.univ.filter (fun e : E => ends e = s(p, u.1)),
                Complex.exp ((J e * (edgeSpin σ (ends e) - 1) : ℝ) : ℂ) := by
            rw [← Finset.prod_biUnion]
            · congr 1
              ext e
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
              constructor
              · intro hpe
                obtain ⟨u, hu⟩ := hfiber e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpe⟩)
                exact ⟨u, hu⟩
              · rintro ⟨u, hu⟩
                rw [hu]
                exact Sym2.mem_mk_left _ _
            · intro u₁ _ u₂ _ hne
              simp only [Function.onFun, Finset.disjoint_left]
              intro e h₁ h₂
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
              have hEq : s(p, u₁.1) = s(p, u₂.1) := h₁.symm.trans h₂
              rw [Sym2.eq_iff] at hEq
              rcases hEq with ⟨_, h12⟩ | ⟨h1, _⟩
              · exact hne (Subtype.ext h12)
              · exact u₂.2 h1.symm
          rw [hpart]
          refine Finset.prod_congr rfl fun u _ => ?_
          cases hu : σ u.1 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine Finset.prod_eq_one fun e he => ?_
            have heq : ends e = s(p, u.1) := (Finset.mem_filter.mp he).2
            rw [heq, edgeSpin_mk, hσ, hu]
            simp [spin]
          | true =>
            simp only [↓reduceIte]
            refine Finset.prod_congr rfl fun e he => ?_
            have heq : ends e = s(p, u.1) := (Finset.mem_filter.mp he).2
            rw [heq, edgeSpin_mk, hσ, hu]
            congr 1
            simp only [spin, ite_true]
            push_cast
            ring
        have hprod_z' : (∏ u : V', if σ u.1 then z' u else 1) =
            (∏ v ∈ Finset.univ.erase p, if σ v then (1 : ℂ) * z v else 1) *
            (∏ u : V', if σ u.1 then
              ∏ e ∈ Finset.univ.filter (fun e : E => ends e = s(p, u.1)),
                Complex.exp ((-2 * J e : ℝ) : ℂ) else 1) := by
          have heq1 : (∏ v ∈ Finset.univ.erase p, if σ v then (1 : ℂ) * z v else 1) =
              ∏ u : V', if σ u.1 then z u.1 else 1 := by
            refine Finset.prod_bij (fun v hv => ⟨v, (Finset.mem_erase.mp hv).1⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun u _ => ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩, by ext; rfl⟩)
              (fun _ _ => by simp)
          rw [heq1, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun u _ => ?_
          cases σ u.1 <;> simp [z']
        rw [hinc_group]
        calc (∏ e ∈ Finset.univ.filter (fun e : E => p ∈ ends e), Complex.exp (J e : ℂ)) *
              (∏ u : V', if σ u.1 then
                ∏ e ∈ Finset.univ.filter (fun e : E => ends e = s(p, u.1)),
                  Complex.exp ((-2 * J e : ℝ) : ℂ) else 1) *
              weight ends' (fun e => J e.1) Finset.univ (fun u : V' => σ u.1) *
              (∏ v ∈ Finset.univ.erase p, if σ v then (1 : ℂ) * z v else 1)
            = (∏ e ∈ Finset.univ.filter (fun e : E => p ∈ ends e), Complex.exp (J e : ℂ)) *
              (weight ends' (fun e => J e.1) Finset.univ (fun u : V' => σ u.1) *
                ((∏ v ∈ Finset.univ.erase p, if σ v then (1 : ℂ) * z v else 1) *
                 (∏ u : V', if σ u.1 then
                   ∏ e ∈ Finset.univ.filter (fun e : E => ends e = s(p, u.1)),
                     Complex.exp ((-2 * J e : ℝ) : ℂ) else 1))) := by ring
          _ = (∏ e ∈ Finset.univ.filter (fun e : E => p ∈ ends e), Complex.exp (J e : ℂ)) *
              (weight ends' (fun e => J e.1) Finset.univ (fun u : V' => σ u.1) *
                ∏ u : V', if σ u.1 then z' u else 1) := by rw [← hprod_z']
    have hA_ne : Afun 1 ≠ 0 := by
      rw [hA_eq]
      apply mul_ne_zero
      · rw [Finset.prod_ne_zero_iff]
        intro e _
        exact Complex.exp_ne_zero _
      · let _ : Fintype (adj ends').ConnectedComponent := Fintype.ofFinite _
        let _ : ∀ C, Fintype (compVert ends' C) := fun _ => Fintype.ofFinite _
        let _ : ∀ C, Fintype (compEdge ends' C) := fun _ => Fintype.ofFinite _
        let _ : ∀ C, DecidableEq (compVert ends' C) := fun _ => Classical.decEq _
        rw [evalPoly_factor_components]
        rw [Finset.prod_ne_zero_iff]
        intro C _
        have hC_card_lt : Fintype.card (compVert ends' C) < n := by
          rw [← hcard]
          have h1 : Fintype.card (compVert ends' C) ≤ Fintype.card V' :=
            Fintype.card_le_of_injective Subtype.val Subtype.val_injective
          have h2 : Fintype.card V' < Fintype.card V := by
            have heq : Fintype.card V' = (Finset.univ.erase p).card := by
              rw [← Fintype.card_coe]
              exact Fintype.card_congr
                { toFun := fun v => ⟨v.1, Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩⟩
                  invFun := fun v => ⟨v.1, (Finset.mem_erase.mp v.2).1⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
            rw [heq]
            exact Finset.card_erase_lt_of_mem (Finset.mem_univ p)
          exact lt_of_le_of_lt h1 h2
        have hz'_le : ∀ u : V', ‖z' u‖ ≤ 1 := by
          intro u
          dsimp only [z']
          rw [norm_mul, norm_prod]
          have hpr : ∏ e ∈ Finset.univ.filter (fun e : E => ends e = s(p, u.1)),
              ‖Complex.exp ((-2 * J e : ℝ) : ℂ)‖ ≤ 1 := by
            refine Finset.prod_le_one (fun _ _ => norm_nonneg _) fun e _ => ?_
            rw [← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
            exact Real.exp_le_one_iff.mpr (by linarith [hJ e])
          exact (mul_le_mul (hz u.1) hpr (Finset.prod_nonneg fun _ _ => norm_nonneg _)
            zero_le_one).trans (by norm_num)
        have hC_strict : ∃ w : compVert ends' C, ‖z' w.1‖ < 1 := by
          obtain ⟨x⟩ := (comp_connected ends' C).nonempty
          obtain ⟨w_walk⟩ := hconn.preconnected p x.1.1
          obtain ⟨u, hu, hadj_pu, hreach_ux⟩ := (walk_exit_vertex ends p w_walk x.1.2).1 rfl
          have huC : (adj ends').connectedComponentMk ⟨u, hu⟩ = C :=
            (SimpleGraph.ConnectedComponent.sound hreach_ux).trans x.2
          refine ⟨⟨⟨u, hu⟩, huC⟩, ?_⟩
          rw [adj, SimpleGraph.fromRel_adj] at hadj_pu
          obtain ⟨e₀, he₀⟩ : ∃ e₀, ends e₀ = s(p, u) := by
            rcases hadj_pu.2 with h1 | ⟨e₀, h2⟩
            · exact h1
            · exact ⟨e₀, h2.trans Sym2.eq_swap⟩
          dsimp only [z']
          rw [norm_mul, norm_prod]
          have hmem : e₀ ∈ Finset.univ.filter (fun e : E => ends e = s(p, u)) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₀⟩
          have hpr_lt : ∏ e ∈ Finset.univ.filter (fun e : E => ends e = s(p, u)),
              ‖Complex.exp ((-2 * J e : ℝ) : ℂ)‖ < 1 := by
            rw [← Finset.mul_prod_erase _ _ hmem]
            have h1 : ‖Complex.exp ((-2 * J e₀ : ℝ) : ℂ)‖ < 1 := by
              rw [← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
              exact Real.exp_lt_one_iff.mpr (by linarith [hJ e₀])
            have h2 : ∏ e ∈ (Finset.univ.filter (fun e : E => ends e = s(p, u))).erase e₀,
                ‖Complex.exp ((-2 * J e : ℝ) : ℂ)‖ ≤ 1 := by
              refine Finset.prod_le_one (fun _ _ => norm_nonneg _) fun e _ => ?_
              rw [← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
              exact Real.exp_le_one_iff.mpr (by linarith [hJ e])
            have h2_nn : 0 ≤ ∏ e ∈ (Finset.univ.filter (fun e : E => ends e = s(p, u))).erase e₀,
                ‖Complex.exp ((-2 * J e : ℝ) : ℂ)‖ :=
              Finset.prod_nonneg fun _ _ => norm_nonneg _
            nlinarith [norm_nonneg (Complex.exp ((-2 * J e₀ : ℝ) : ℂ))]
          have hpr_nn : 0 ≤ ∏ e ∈ Finset.univ.filter (fun e : E => ends e = s(p, u)),
              ‖Complex.exp ((-2 * J e : ℝ) : ℂ)‖ :=
            Finset.prod_nonneg fun _ _ => norm_nonneg _
          calc ‖z u‖ * ∏ e ∈ Finset.univ.filter (fun e : E => ends e = s(p, u)),
                ‖Complex.exp ((-2 * J e : ℝ) : ℂ)‖
              ≤ 1 * ∏ e ∈ Finset.univ.filter (fun e : E => ends e = s(p, u)),
                ‖Complex.exp ((-2 * J e : ℝ) : ℂ)‖ := mul_le_mul_of_nonneg_right (hz u) hpr_nn
            _ < 1 := by linarith
        exact ih (Fintype.card (compVert ends' C)) hC_card_lt
          (compVert ends' C) (compEdge ends' C) (compEnds ends' C) (fun e => J e.1.1) rfl
          (fun e => compEnds_not_isDiag ends' C e (hends'_nd e.1))
          (comp_connected ends' C) (fun e => hJ e.1.1) (fun v => z' v.1)
          (fun v => hz'_le v.1) hC_strict
    -- Step B: ‖Bfun 1‖ ≤ ‖Afun 1‖ by scaling r → 1⁻ and using open polydisk
    have hBA_r : ∀ r : ℝ, 0 < r → r < 1 → ‖Bfun r‖ ≤ ‖Afun r‖ := by
      intro r hr0 hr1
      by_contra hlt
      push Not at hlt
      have hB0 : Bfun r ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hlt
        linarith [norm_nonneg (Afun r)]
      let ζ : ℂ := -Afun r / Bfun r
      have hζ : ‖ζ‖ < 1 := by
        dsimp only [ζ]
        rw [norm_div, norm_neg, div_lt_one (norm_pos_iff.mpr hB0)]
        exact hlt
      have hzero : evalPoly (weight ends J Finset.univ)
          (fun v => if v = p then ζ else (r : ℂ) * z v) = 0 := by
        rw [hAB r ζ]
        dsimp only [ζ]
        field_simp [hB0]
        ring
      refine evalPoly_weight_ne_zero_open ends J Finset.univ
        (fun e _ => hnd e) (fun e _ => (hJ e).le) _ (fun v => ?_) hzero
      split_ifs with hv
      · exact hζ
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        calc r * ‖z v‖ ≤ r * 1 := mul_le_mul_of_nonneg_left (hz v) hr0.le
          _ < 1 := by linarith
    have hA_cont : Continuous (fun r : ℝ => ‖Afun r‖) := by
      refine Continuous.norm (continuous_finsetSum _ fun σ _ => ?_)
      by_cases hσ : σ p = false
      · simp only [hσ, ↓reduceIte]
        refine continuous_const.mul (continuous_finsetProd _ fun v _ => ?_)
        cases σ v <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact continuous_const
        · exact Complex.continuous_ofReal.mul continuous_const
      · simp only [hσ]
        exact continuous_const
    have hB_cont : Continuous (fun r : ℝ => ‖Bfun r‖) := by
      refine Continuous.norm (continuous_finsetSum _ fun σ _ => ?_)
      by_cases hσ : σ p = true
      · simp only [hσ, ↓reduceIte]
        refine continuous_const.mul (continuous_finsetProd _ fun v _ => ?_)
        cases σ v <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact continuous_const
        · exact Complex.continuous_ofReal.mul continuous_const
      · simp only [hσ]
        exact continuous_const
    let seq : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 2)
    have hseq_tendsto : Tendsto seq atTop (𝓝 (1 : ℝ)) := by
      have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
        have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
        refine h0.congr fun k => ?_
        push_cast
        ring_nf
      simpa [seq] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
    have hBA : ‖Bfun 1‖ ≤ ‖Afun 1‖ := by
      refine le_of_tendsto_of_tendsto ((hB_cont.tendsto 1).comp hseq_tendsto)
        ((hA_cont.tendsto 1).comp hseq_tendsto) (Eventually.of_forall fun k => ?_)
      have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hpos : 0 < seq k := by
        dsimp only [seq]
        have : 1 / ((k : ℝ) + 2) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) hk2
        linarith
      have hlt1 : seq k < 1 := by
        dsimp only [seq]
        have : 0 < 1 / ((k : ℝ) + 2) := by positivity
        linarith
      exact hBA_r (seq k) hpos hlt1
    -- Step C: Afun 1 + Bfun 1 * z p ≠ 0
    rw [heval_z]
    intro h0
    have heq : Bfun 1 * z p = -Afun 1 := eq_neg_of_add_eq_zero_right h0
    have hlt : ‖Bfun 1 * z p‖ < ‖Afun 1‖ := by
      rw [norm_mul]
      calc ‖Bfun 1‖ * ‖z p‖ ≤ ‖Afun 1‖ * ‖z p‖ := mul_le_mul_of_nonneg_right hBA (norm_nonneg _)
        _ < ‖Afun 1‖ * 1 := mul_lt_mul_of_pos_left hp (norm_pos_iff.mpr hA_ne)
        _ = ‖Afun 1‖ := mul_one _
    rw [heq, norm_neg] at hlt
    exact lt_irrefl _ hlt

/- Section 6: Simplicity of every real zero on a connected loopless graph -/

private lemma Z_im_eq_zero {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (ends : E → Sym2 V) (J : E → ℝ) (t : ℝ) : (Z ends J t).im = 0 := by
  have hconj : starRingEnd ℂ (Z ends J t) = Z ends J t := by
    unfold Z
    rw [map_sum]
    let eFlip : (V → Bool) ≃ (V → Bool) :=
      { toFun := fun σ v => !(σ v)
        invFun := fun σ v => !(σ v)
        left_inv := fun σ => by ext v; simp
        right_inv := fun σ => by ext v; simp }
    refine Fintype.sum_equiv eFlip _ _ ?_
    intro σ
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, neg_mul]
    have h1 : (∑ e, J e * Sym2.lift ⟨fun u v => spin (σ u) * spin (σ v), fun u v => mul_comm _ _⟩
        (ends e)) =
        ∑ e, J e * Sym2.lift ⟨fun u v => spin (!(σ u)) * spin (!(σ v)), fun u v => mul_comm _ _⟩
          (ends e) := by
      refine Finset.sum_congr rfl fun e _ => ?_
      congr 1
      exact (edgeSpin_not σ (ends e)).symm
    have h2 : (∑ v : V, spin (!(σ v))) = -(∑ v : V, spin (σ v)) := by
      simp only [spin_not, Finset.sum_neg_distrib]
    simp only [eFlip, Equiv.coe_fn_mk]
    rw [h1, h2]
    push_cast
    ring
  exact Complex.conj_eq_iff_im.mp hconj

private lemma Z_zero_ne_zero {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (ends : E → Sym2 V) (J : E → ℝ) : Z ends J 0 ≠ 0 := by
  intro h0
  have hre : (Z ends J 0).re = 0 := by rw [h0]; simp
  have hpos : 0 < (Z ends J 0).re := by
    unfold Z
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, add_zero, Complex.re_sum,
      ← Complex.ofReal_exp, Complex.ofReal_re]
    exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  linarith

private lemma Z_deriv_ne_zero_of_zero {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (ends : E → Sym2 V) (J : E → ℝ) (hnd : ∀ e, ¬ (ends e).IsDiag)
    (hconn : (adj ends).Connected) (hJ : ∀ e, 0 < J e)
    (t₀ : ℝ) (hz : Z ends J t₀ = 0) :
    ∃ d : ℝ, d ≠ 0 ∧ HasDerivAt (fun t : ℝ => (Z ends J t).re) d t₀ := by
  classical
  obtain ⟨v₀⟩ := hconn.nonempty
  let w : (V → Bool) → ℂ := weight ends J Finset.univ
  let spinSum : (V → Bool) → ℝ := fun σ => ∑ v : V, spin (σ v)
  let R : ℝ → ℂ := fun t =>
    ∑ σ : V → Bool, if σ v₀ = false then
      w σ * Complex.exp (Complex.I * (t : ℂ) * (spinSum σ : ℂ)) else 0
  let R' : ℝ → ℂ := fun t =>
    ∑ σ : V → Bool, if σ v₀ = false then
      w σ * (Complex.exp (Complex.I * (t : ℂ) * (spinSum σ : ℂ)) *
        (Complex.I * (spinSum σ : ℂ))) else 0
  -- 1. Z ends J t = 2 * (R t).re
  have hZR : ∀ t : ℝ, (Z ends J t).re = 2 * (R t).re := by
    intro t
    have hsplit : Z ends J t = R t + starRingEnd ℂ (R t) := by
      unfold Z
      have hterm : ∀ σ : V → Bool,
          Complex.exp (((∑ e, J e * Sym2.lift ⟨fun u v => spin (σ u) * spin (σ v),
            fun u v => mul_comm _ _⟩ (ends e) : ℝ) : ℂ) +
            Complex.I * (t : ℂ) * ((∑ v, spin (σ v) : ℝ) : ℂ)) =
          w σ * Complex.exp (Complex.I * (t : ℂ) * (spinSum σ : ℂ)) := by
        intro σ
        rw [Complex.exp_add]
        rfl
      simp_rw [hterm]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ : V → Bool => σ v₀ = false)]
      congr 1
      · simp [R, Finset.sum_filter]
      · dsimp only [R]
        rw [map_sum]
        simp_rw [apply_ite (starRingEnd ℂ), map_zero]
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun σ _ => fun v => !(σ v)) ?_ ?_ ?_ ?_
        · intro σ hσ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
          cases h : σ v₀ <;> simp_all
        · intro σ₁ _ σ₂ _ h
          funext v
          have hv := congrFun h v
          cases h1 : σ₁ v <;> cases h2 : σ₂ v <;> simp_all
        · intro τ hτ
          refine ⟨fun v => !(τ v), ?_, by funext v; simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
          simp [hτ]
        · intro σ _
          rw [map_mul, ← Complex.exp_conj]
          congr 1
          · dsimp only [w, weight]
            rw [← Complex.exp_conj, Complex.conj_ofReal]
            congr 1
            congr 1
            refine Finset.sum_congr rfl fun e _ => ?_
            congr 1
            exact (edgeSpin_not σ (ends e)).symm
          · congr 1
            simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
            have hss : spinSum (fun v => !(σ v)) = -spinSum σ := by
              dsimp only [spinSum]
              simp only [spin_not, Finset.sum_neg_distrib]
            rw [hss]
            push_cast
            ring
    rw [hsplit, Complex.add_re, Complex.conj_re]
    ring
  -- 2. Relate R t to evalPoly at z(v₀) = 0, z(u) = exp(2 I t)
  have hR_eval : ∀ (t : ℝ),
      R t = Complex.exp (-Complex.I * (Fintype.card V : ℂ) * (t : ℂ)) *
        evalPoly w (fun v => if v = v₀ then 0 else Complex.exp (2 * Complex.I * (t : ℂ))) := by
    intro t
    dsimp only [R, evalPoly]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    cases hσ : σ v₀ with
    | true =>
      simp only [Bool.true_eq_false, ↓reduceIte]
      have h0 : (∏ v : V, if σ v then (if v = v₀ then (0 : ℂ) else
          Complex.exp (2 * Complex.I * (t : ℂ))) else 1) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ v₀) (by simp [hσ])
      rw [h0, mul_zero, mul_zero]
    | false =>
      simp only [↓reduceIte]
      have hprod : (∏ v : V, if σ v then (if v = v₀ then (0 : ℂ) else
          Complex.exp (2 * Complex.I * (t : ℂ))) else 1) =
          Complex.exp (Complex.I * (t : ℂ) * (spinSum σ : ℂ) +
            Complex.I * (Fintype.card V : ℂ) * (t : ℂ)) := by
        have hterm : ∀ v : V, (if σ v then (if v = v₀ then (0 : ℂ) else
            Complex.exp (2 * Complex.I * (t : ℂ))) else 1) =
            Complex.exp (Complex.I * (t : ℂ) * ((spin (σ v) : ℂ) + 1)) := by
          intro v
          by_cases hv : v = v₀
          · subst hv; simp [hσ, spin]
          · cases σ v <;> simp [hv, spin]
            congr 1; ring
        simp_rw [hterm, ← Complex.exp_sum]
        congr 1
        dsimp only [spinSum]
        simp only [Complex.ofReal_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, mul_one, mul_add, ← Finset.mul_sum]
        ring
      rw [hprod]
      calc w σ * Complex.exp (Complex.I * (t : ℂ) * (spinSum σ : ℂ))
          = w σ * (Complex.exp (-Complex.I * (Fintype.card V : ℂ) * (t : ℂ)) *
              Complex.exp (Complex.I * (t : ℂ) * (spinSum σ : ℂ) +
                Complex.I * (Fintype.card V : ℂ) * (t : ℂ))) := by
              rw [← Complex.exp_add]; congr 2; ring
        _ = Complex.exp (-Complex.I * (Fintype.card V : ℂ) * (t : ℂ)) *
              (w σ * Complex.exp (Complex.I * (t : ℂ) * (spinSum σ : ℂ) +
                Complex.I * (Fintype.card V : ℂ) * (t : ℂ))) := by ring
  have hR_ne : R t₀ ≠ 0 := by
    rw [hR_eval t₀]
    refine mul_ne_zero (Complex.exp_ne_zero _) ?_
    refine evalPoly_weight_ne_zero_boundary (Fintype.card V) V E ends J rfl hnd hconn hJ
      (fun v => if v = v₀ then 0 else Complex.exp (2 * Complex.I * (t₀ : ℂ))) ?_ ⟨v₀, by simp⟩
    intro v
    split_ifs
    · simp
    · rw [show 2 * Complex.I * (t₀ : ℂ) = ((2 * t₀ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
  -- 3. HasDerivAt for R
  have hderiv_R : HasDerivAt R (R' t₀) t₀ := by
    have hsum : HasDerivAt
        (fun t : ℝ => ∑ σ : V → Bool, if σ v₀ = false then
          w σ * Complex.exp (Complex.I * (t : ℂ) * (spinSum σ : ℂ)) else 0)
        (∑ σ : V → Bool, if σ v₀ = false then
          w σ * (Complex.exp (Complex.I * (t₀ : ℂ) * (spinSum σ : ℂ)) *
            (Complex.I * (spinSum σ : ℂ))) else 0) t₀ := by
      refine HasDerivAt.fun_sum (u := Finset.univ) fun σ _ => ?_
      by_cases hσ : σ v₀ = false
      · simp only [hσ, ↓reduceIte]
        have hlin : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ) * (spinSum σ : ℂ))
            (Complex.I * (spinSum σ : ℂ)) t₀ := by
          have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) t₀ := Complex.ofRealCLM.hasDerivAt
          have h2 := (h1.const_mul Complex.I).mul_const (spinSum σ : ℂ)
          simpa [mul_one] using h2
        exact (hlin.cexp).const_mul (w σ)
      · simp only [hσ]
        exact hasDerivAt_const t₀ (0 : ℂ)
    exact hsum
  -- 4. Compute (R' t₀ / (I * R t₀)).re ≤ -1 < 0
  have hquot_re : (R' t₀ / (Complex.I * R t₀)).re ≤ -1 := by
    -- Express R' t₀ = I * ∑ v, S_v
    let Av : V → ℂ := fun v =>
      ∑ σ : V → Bool, if σ v₀ = false ∧ σ v = false then
        w σ * Complex.exp (Complex.I * (t₀ : ℂ) * (spinSum σ : ℂ)) else 0
    let Bv : V → ℂ := fun v =>
      ∑ σ : V → Bool, if σ v₀ = false ∧ σ v = true then
        w σ * Complex.exp (Complex.I * (t₀ : ℂ) * (spinSum σ : ℂ)) else 0
    have hAB_sum : ∀ v : V, Av v + Bv v = R t₀ := by
      intro v
      dsimp only [Av, Bv, R]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      cases σ v₀ <;> cases σ v <;> simp
    have hR'_eq : R' t₀ = Complex.I * (-R t₀ + ∑ v ∈ Finset.univ.erase v₀, (Bv v - Av v)) := by
      have h1 : R' t₀ = Complex.I * ∑ v : V,
          ∑ σ : V → Bool, if σ v₀ = false then
            (spin (σ v) : ℂ) * (w σ * Complex.exp (Complex.I * (t₀ : ℂ) * (spinSum σ : ℂ)))
            else 0 := by
        rw [Finset.sum_comm, Finset.mul_sum]
        dsimp only [R']
        refine Finset.sum_congr rfl fun σ _ => ?_
        by_cases hσ : σ v₀ = false
        · simp only [hσ, ↓reduceIte]
          rw [← Finset.sum_mul, ← Complex.ofReal_sum]
          dsimp only [spinSum]
          ring
        · simp [hσ]
      rw [h1]
      congr 1
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₀)]
      congr 1
      · dsimp only [R]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun σ _ => ?_
        by_cases hσ : σ v₀ = false
        · simp [hσ, spin]
        · simp [hσ]
      · refine Finset.sum_congr rfl fun v _ => ?_
        dsimp only [Av, Bv]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun σ _ => ?_
        cases σ v₀ <;> cases σ v <;> simp [spin]
    have hdiv_eq : R' t₀ / (Complex.I * R t₀) =
        -1 - ∑ v ∈ Finset.univ.erase v₀, (Av v - Bv v) / (Av v + Bv v) := by
      rw [hR'_eq]
      have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
      rw [mul_div_mul_left _ _ hI, add_div, neg_div, div_self hR_ne, Finset.sum_div]
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [hAB_sum v, ← neg_div]
      congr 1
      ring
    -- For each v ≠ v₀, ‖Bv v‖ < ‖Av v‖
    have hBv_lt : ∀ v ∈ Finset.univ.erase v₀, ‖Bv v‖ < ‖Av v‖ := by
      intro v hv
      have hvv₀ : v ≠ v₀ := (Finset.mem_erase.mp hv).1
      -- For every ζ with ‖ζ‖ ≤ 1, Av v + Bv v * ζ ≠ 0
      have hlin_ne : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → Av v + Bv v * ζ ≠ 0 := by
        intro ζ hζ
        let ω : ℂ := ζ * Complex.exp (2 * Complex.I * (t₀ : ℂ))
        have hω : ‖ω‖ ≤ 1 := by
          dsimp only [ω]
          rw [norm_mul,
            show 2 * Complex.I * (t₀ : ℂ) = ((2 * t₀ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hζ
        let zω : V → ℂ := fun u =>
          if u = v₀ then 0 else if u = v then ω else Complex.exp (2 * Complex.I * (t₀ : ℂ))
        have heval_ω : Complex.exp (-Complex.I * (Fintype.card V : ℂ) * (t₀ : ℂ)) *
            evalPoly w zω = Av v + Bv v * ζ := by
          dsimp only [evalPoly, Av, Bv]
          rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun σ _ => ?_
          cases hσ₀ : σ v₀ with
          | true =>
            have h0 : (∏ u : V, if σ u then zω u else 1) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ v₀) (by simp [zω, hσ₀])
            simp [h0]
          | false =>
            have hprod : (∏ u : V, if σ u then zω u else 1) =
                (if σ v then ζ else 1) *
                Complex.exp (Complex.I * (t₀ : ℂ) * (spinSum σ : ℂ) +
                  Complex.I * (Fintype.card V : ℂ) * (t₀ : ℂ)) := by
              have hterm : ∀ u : V, (if σ u then zω u else 1) =
                  (if u = v ∧ σ v = true then ζ else 1) *
                  Complex.exp (Complex.I * (t₀ : ℂ) * ((spin (σ u) : ℂ) + 1)) := by
                intro u
                by_cases hu0 : u = v₀
                · subst hu0; simp [zω, hσ₀, hvv₀.symm, spin]
                · by_cases huv : u = v
                  · subst huv
                    cases hσv : σ u <;> simp [zω, hu0, spin, ω]
                    · left; congr 1; ring
                  · cases hσu : σ u <;> simp [zω, hu0, huv, spin]
                    congr 1; ring
              simp_rw [hterm, Finset.prod_mul_distrib, ← Complex.exp_sum]
              congr 1
              · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
                have hrest : (∏ u ∈ Finset.univ.erase v,
                    if u = v ∧ σ v = true then ζ else (1 : ℂ)) = 1 :=
                  Finset.prod_eq_one fun u hu => by simp [(Finset.mem_erase.mp hu).1]
                rw [hrest, mul_one]
                cases σ v <;> simp
              · congr 1
                dsimp only [spinSum]
                simp only [Complex.ofReal_sum, Finset.sum_add_distrib, Finset.sum_const,
                  Finset.card_univ, nsmul_eq_mul, mul_one, mul_add, ← Finset.mul_sum]
                ring
            rw [hprod]
            cases hσv : σ v <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
              and_true, and_false, zero_add, add_zero, zero_mul, one_mul]
            · rw [← mul_assoc, mul_comm (Complex.exp _) (w σ), mul_assoc, ← Complex.exp_add]
              congr 2; ring
            · calc Complex.exp (-Complex.I * (Fintype.card V : ℂ) * (t₀ : ℂ)) *
                    (w σ * (ζ * Complex.exp (Complex.I * (t₀ : ℂ) * (spinSum σ : ℂ) +
                      Complex.I * (Fintype.card V : ℂ) * (t₀ : ℂ))))
                  = w σ * (Complex.exp (-Complex.I * (Fintype.card V : ℂ) * (t₀ : ℂ)) *
                      Complex.exp (Complex.I * (t₀ : ℂ) * (spinSum σ : ℂ) +
                        Complex.I * (Fintype.card V : ℂ) * (t₀ : ℂ))) * ζ := by ring
                _ = w σ * Complex.exp (Complex.I * (t₀ : ℂ) * (spinSum σ : ℂ)) * ζ := by
                      rw [← Complex.exp_add]; congr 3; ring
        rw [← heval_ω]
        refine mul_ne_zero (Complex.exp_ne_zero _) ?_
        refine evalPoly_weight_ne_zero_boundary (Fintype.card V) V E ends J rfl hnd hconn hJ
          zω ?_ ⟨v₀, by simp [zω]⟩
        intro u
        dsimp only [zω]
        split_ifs
        · simp
        · exact hω
        · rw [show 2 * Complex.I * (t₀ : ℂ) = ((2 * t₀ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
      by_contra hge
      push Not at hge
      have hB0 : Bv v ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hge
        have hA0 : Av v = 0 := norm_le_zero_iff.mp hge
        exact hlin_ne 0 (by simp) (by simp [hA0])
      let ζ : ℂ := -Av v / Bv v
      have hζ : ‖ζ‖ ≤ 1 := by
        dsimp only [ζ]
        rw [norm_div, norm_neg, div_le_one (norm_pos_iff.mpr hB0)]
        exact hge
      refine hlin_ne ζ hζ ?_
      dsimp only [ζ]
      field_simp [hB0]
      ring
    rw [hdiv_eq, Complex.sub_re, Complex.neg_re, Complex.one_re, Complex.re_sum]
    have hsum_nn : 0 ≤ ∑ v ∈ Finset.univ.erase v₀, ((Av v - Bv v) / (Av v + Bv v)).re :=
      Finset.sum_nonneg fun v hv => (re_sub_div_add_pos (hBv_lt v hv)).le
    linarith
  -- 5. Deduce (R' t₀).re ≠ 0 and thus deriv of (Z ends J ·).re ≠ 0
  have hR_re : (R t₀).re = 0 := by
    have h0 : (Z ends J t₀).re = 0 := by rw [hz]; simp
    linarith [hZR t₀]
  have hR_im : (R t₀).im ≠ 0 := by
    intro him
    apply hR_ne
    exact Complex.ext hR_re him
  have hR_eq_im : Complex.I * R t₀ = (-(R t₀).im : ℝ) := by
    apply Complex.ext
    · simp [hR_re]
    · simp [hR_re]
  have hR'_re_ne : (R' t₀).re ≠ 0 := by
    intro h0
    rw [hR_eq_im, Complex.div_ofReal_re, h0, zero_div] at hquot_re
    linarith
  refine ⟨2 * (R' t₀).re, mul_ne_zero (by norm_num) hR'_re_ne, ?_⟩
  have hfun : (fun t : ℝ => (Z ends J t).re) = fun t : ℝ => 2 * (R t).re := funext hZR
  rw [hfun]
  have hre_deriv : HasDerivAt (fun t : ℝ => (R t).re) (R' t₀).re t₀ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ hderiv_R
  exact hre_deriv.const_mul 2

/- Section 7: Lower bound on [0, T) for a single connected loopless component -/

private lemma single_component_bound {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (ends : E → Sym2 V) (J : E → ℝ)
    (hnd : ∀ e, ¬ (ends e).IsDiag) (hconn : (adj ends).Connected) (hJ : ∀ e, 0 < J e)
    (T : ℝ) (hT : 0 < T) (hfree : ∀ x : ℝ, 0 < x → x < T → Z ends J (2 * Real.arctan x) ≠ 0) :
    ∃ k : ℕ, k ≤ 1 ∧ (0 < k → Z ends J (2 * Real.arctan T) = 0) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 0 ≤ x → x < T →
        c * (T - x) ^ k ≤ ‖Z ends J (2 * Real.arctan x)‖ := by
  have hcont : Continuous (fun x : ℝ => ‖Z ends J (2 * Real.arctan x)‖) := by
    unfold Z
    fun_prop
  have hpos_lt : ∀ x : ℝ, 0 ≤ x → x < T → 0 < ‖Z ends J (2 * Real.arctan x)‖ := by
    intro x hx0 hxT
    rw [norm_pos_iff]
    rcases eq_or_lt_of_le hx0 with rfl | hxpos
    · simpa using Z_zero_ne_zero ends J
    · exact hfree x hxpos hxT
  by_cases hZT : Z ends J (2 * Real.arctan T) = 0
  · -- k = 1 via simplicity of the zero at 2 * arctan T
    obtain ⟨d, hd_ne, hd_deriv⟩ :=
      Z_deriv_ne_zero_of_zero ends J hnd hconn hJ (2 * Real.arctan T) hZT
    let g : ℝ → ℝ := fun x => (Z ends J (2 * Real.arctan x)).re
    have hg_norm : ∀ x : ℝ, ‖Z ends J (2 * Real.arctan x)‖ = |g x| := by
      intro x
      dsimp only [g]
      have him : (Z ends J (2 * Real.arctan x)).im = 0 := Z_im_eq_zero ends J _
      have heq : Z ends J (2 * Real.arctan x) = ((Z ends J (2 * Real.arctan x)).re : ℂ) :=
        Complex.ext rfl (by simp [him])
      conv_lhs => rw [heq]
      exact Complex.norm_real _
    have hgT : g T = 0 := by dsimp only [g]; rw [hZT]; simp
    have htan : HasDerivAt (fun x : ℝ => 2 * Real.arctan x) (2 * (1 / (1 + T ^ 2))) T :=
      (Real.hasDerivAt_arctan T).const_mul 2
    let d' : ℝ := d * (2 * (1 / (1 + T ^ 2)))
    have hd'_deriv : HasDerivAt g d' T := by
      simpa [g, d', Function.comp_def] using hd_deriv.comp T htan
    have hd'_ne : d' ≠ 0 := by
      dsimp only [d']
      refine mul_ne_zero hd_ne (mul_ne_zero (by norm_num) (one_div_ne_zero (by positivity)))
    have hslope := hasDerivAt_iff_tendsto_slope.mp hd'_deriv
    have hball : ∀ᶠ x in 𝓝[≠] T, dist (slope g T x) d' < |d'| / 2 :=
      hslope.eventually (Metric.ball_mem_nhds d' (by positivity))
    have hball' : {x : ℝ | dist (slope g T x) d' < |d'| / 2} ∈ 𝓝[≠] T := hball
    rw [Metric.mem_nhdsWithin_iff] at hball'
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hball'
    let δ : ℝ := min (δ₀ / 2) (T / 2)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    have hδ_lt_T : δ < T := (min_le_right _ _).trans_lt (by linarith)
    have hδ_lt_δ₀ : δ < δ₀ := (min_le_left _ _).trans_lt (by linarith)
    -- Near T: for x ∈ (T - δ, T), (|d'| / 2) * (T - x) ≤ |g x|
    have hnear : ∀ x : ℝ, T - δ < x → x < T → |d'| / 2 * (T - x) ≤ |g x| := by
      intro x hx1 hx2
      have hmem : x ∈ Metric.ball T δ₀ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
        linarith
      have hne : x ≠ T := hx2.ne
      have hdist : dist (slope g T x) d' < |d'| / 2 := hδ₀ ⟨hmem, hne⟩
      rw [Real.dist_eq, slope_def_field, hgT, sub_zero] at hdist
      have htri : |d'| - |g x / (x - T)| ≤ |g x / (x - T) - d'| := by
        have := abs_sub_abs_le_abs_sub d' (g x / (x - T))
        rw [abs_sub_comm] at this
        exact this
      have hge : |d'| / 2 ≤ |g x / (x - T)| := by linarith
      rw [abs_div, abs_of_neg (by linarith : x - T < 0), neg_sub] at hge
      exact (le_div_iff₀ (by linarith : 0 < T - x)).mp hge
    -- Far from T: compactness on [0, T - δ]
    have hcomp : IsCompact (Set.Icc (0 : ℝ) (T - δ)) := isCompact_Icc
    have hne_icc : (Set.Icc (0 : ℝ) (T - δ)).Nonempty := ⟨0, le_rfl, by linarith⟩
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := hcomp.exists_isMinOn hne_icc hcont.continuousOn
    let m : ℝ := ‖Z ends J (2 * Real.arctan x₀)‖
    have hm_pos : 0 < m := hpos_lt x₀ hx₀_mem.1 (hx₀_mem.2.trans_lt (by linarith))
    let c : ℝ := min (|d'| / 2) (m / T)
    have hc_pos : 0 < c := lt_min (by positivity) (div_pos hm_pos hT)
    refine ⟨1, le_rfl, fun _ => hZT, c, hc_pos, fun x hx0 hxT => ?_⟩
    rw [pow_one, hg_norm x]
    by_cases hx_near : T - δ < x
    · calc c * (T - x) ≤ |d'| / 2 * (T - x) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
        _ ≤ |g x| := hnear x hx_near hxT
    · push Not at hx_near
      have hm_le : m ≤ |g x| := by
        rw [← hg_norm x]
        exact hx₀_min ⟨hx0, hx_near⟩
      calc c * (T - x) ≤ (m / T) * (T - x) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
        _ ≤ (m / T) * T := mul_le_mul_of_nonneg_left (by linarith) (div_pos hm_pos hT).le
        _ = m := div_mul_cancel₀ m hT.ne'
        _ ≤ |g x| := hm_le
  · -- k = 0 via compactness on [0, T]
    have hcomp : IsCompact (Set.Icc (0 : ℝ) T) := isCompact_Icc
    have hne_icc : (Set.Icc (0 : ℝ) T).Nonempty := ⟨0, le_rfl, hT.le⟩
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := hcomp.exists_isMinOn hne_icc hcont.continuousOn
    let c : ℝ := ‖Z ends J (2 * Real.arctan x₀)‖
    have hc_pos : 0 < c := by
      rcases eq_or_lt_of_le hx₀_mem.2 with hEq | hlt
      · dsimp only [c]; rw [hEq]; exact norm_pos_iff.mpr hZT
      · exact hpos_lt x₀ hx₀_mem.1 hlt
    refine ⟨0, Nat.zero_le 1, fun h => absurd h (Nat.not_lt_zero 0), c, hc_pos, fun x hx0 hxT => ?_⟩
    rw [pow_zero, mul_one]
    exact hx₀_min ⟨hx0, hxT.le⟩

end LeeYangR1H2

theorem OMA.solution : OMA.R_lee_yang_first_zero_covering_conjecture_R1.H2 := by
  classical
  intro W D _ _ _ d K hK T hT hfree
  -- Step 1: Strip diagonal / self-loop edges
  let D' := {b : D // ¬ (d b).IsDiag}
  let _ : Fintype D' := Fintype.ofFinite _
  let d' : D' → Sym2 W := fun b => d b.1
  let K' : D' → ℝ := fun b => K b.1
  let Eloop : ℝ := Real.exp (∑ b ∈ Finset.univ.filter (fun b : D => (d b).IsDiag), K b)
  have hEloop_pos : 0 < Eloop := Real.exp_pos _
  have hZ_strip : ∀ t : ℝ, OMA.S_lee_yang_first_zero_covering_conjecture.Z d K t =
      (Eloop : ℂ) * OMA.S_lee_yang_first_zero_covering_conjecture.Z d' K' t :=
    fun t => LeeYangR1H2.Z_strip_loops d K t
  have hadj_eq : OMA.S_lee_yang_first_zero_covering_conjecture.adj d' =
      OMA.S_lee_yang_first_zero_covering_conjecture.adj d :=
    LeeYangR1H2.adj_strip_loops d
  have hfree' : ∀ x : ℝ, 0 < x → x < T →
      OMA.S_lee_yang_first_zero_covering_conjecture.Z d' K' (2 * Real.arctan x) ≠ 0 := by
    intro x hx0 hxT h0
    apply hfree x hx0 hxT
    rw [hZ_strip, h0, mul_zero]
  -- Step 2: Factor over connected components of adj d'
  let Comp := (OMA.S_lee_yang_first_zero_covering_conjecture.adj d').ConnectedComponent
  let _ : Fintype Comp := Fintype.ofFinite _
  let _ : ∀ C : Comp, Fintype (LeeYangR1H2.compVert d' C) := fun _ => Fintype.ofFinite _
  let _ : ∀ C : Comp, Fintype (LeeYangR1H2.compEdge d' C) := fun _ => Fintype.ofFinite _
  let _ : ∀ C : Comp, DecidableEq (LeeYangR1H2.compVert d' C) := fun _ => Classical.decEq _
  have hZ_fac : ∀ t : ℝ, OMA.S_lee_yang_first_zero_covering_conjecture.Z d' K' t =
      ∏ C : Comp, OMA.S_lee_yang_first_zero_covering_conjecture.Z
        (LeeYangR1H2.compEnds d' C) (fun e => K' e.1) t :=
    fun t => LeeYangR1H2.Z_factor_components d' K' t
  have hcomp_bound : ∀ C : Comp,
      ∃ kC : ℕ, kC ≤ 1 ∧
        (0 < kC → OMA.S_lee_yang_first_zero_covering_conjecture.Z
          (LeeYangR1H2.compEnds d' C) (fun e => K' e.1) (2 * Real.arctan T) = 0) ∧
        ∃ cC : ℝ, 0 < cC ∧ ∀ x : ℝ, 0 ≤ x → x < T →
          cC * (T - x) ^ kC ≤ ‖OMA.S_lee_yang_first_zero_covering_conjecture.Z
            (LeeYangR1H2.compEnds d' C) (fun e => K' e.1) (2 * Real.arctan x)‖ := by
    intro C
    refine LeeYangR1H2.single_component_bound (LeeYangR1H2.compEnds d' C) (fun e => K' e.1)
      (fun e => LeeYangR1H2.compEnds_not_isDiag d' C e e.1.2)
      (LeeYangR1H2.comp_connected d' C)
      (fun e => hK e.1.1) T hT (fun x hx0 hxT h0 => ?_)
    apply hfree' x hx0 hxT
    rw [hZ_fac]
    exact Finset.prod_eq_zero (Finset.mem_univ C) h0
  choose kC hkC_le hkC_zero cC hcC_pos hcC_bound using hcomp_bound
  refine ⟨∑ C : Comp, kC C, ?_, ?_, Eloop * ∏ C : Comp, cC C, ?_, ?_⟩
  · have h1 : (∑ C : Comp, kC C) ≤ ∑ _C : Comp, (1 : ℕ) :=
      Finset.sum_le_sum fun C _ => hkC_le C
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h1
    rw [← Nat.card_eq_fintype_card] at h1
    exact h1.trans_eq (congrArg (fun G : SimpleGraph W => Nat.card G.ConnectedComponent) hadj_eq)
  · intro hk_pos
    obtain ⟨C, _, hC_pos⟩ : ∃ C ∈ Finset.univ, 0 < kC C := by
      by_contra h
      push Not at h
      have h0 : ∑ C : Comp, kC C = 0 := Finset.sum_eq_zero fun C hC => Nat.eq_zero_of_le_zero (h C hC)
      omega
    rw [hZ_strip, hZ_fac, Finset.prod_eq_zero (Finset.mem_univ C) (hkC_zero C hC_pos), mul_zero]
  · exact mul_pos hEloop_pos (Finset.prod_pos fun C _ => hcC_pos C)
  · intro x hx0 hxT
    rw [hZ_strip, norm_mul, Complex.norm_real, Real.norm_of_nonneg hEloop_pos.le, hZ_fac,
      norm_prod, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hEloop_pos.le
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod
      (fun C _ => mul_nonneg (hcC_pos C).le (pow_nonneg (by linarith) _))
      (fun C _ => hcC_bound C x hx0 hxT)
