import OMAReductions.R_OeisA217785_conjecture_4_R2_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @GearoidDC
-- Child of @walterreade's interval split. Finite arithmetic certificate.
/-!
Put m = n+2. Each root z of the monic reciprocal satisfies z^m = 1 + m(z-1).
For each nonconstant monic factor let c be the product of its roots and
t the sum of 1-z over them. We prove that |c| > 1, t > 0, and
  c^m ≡ c mod (m-1),    c^m ≡ 1-mt mod m².
The two t values sum to m. The smaller absolute constant is at most 17.
A finite check shows its residue 1 modulo m always lifts to 1 modulo m²,
forcing m to divide t, which is impossible for 0 < t < m.
-/

open Polynomial
namespace Cert217

private theorem root_growth (r : ℝ) (hr : 1 < r) (hr2 : 2 ≤ r^2) (m : ℕ) (hm : 17 ≤ m) :
    2 * (m : ℝ) * r < r ^ m := by
  have hr' : 4/3 < r := by nlinarith
  induction m, hm using Nat.le_induction with
  | base =>
    rw [show 17 = 2*8+1 from rfl, pow_succ, pow_mul]
    apply mul_lt_mul_of_pos_right _ (by linarith)
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hr2 8
    norm_num at h ⊢
    linarith
  | succ k hk ih =>
    rw [pow_succ, Nat.cast_succ]
    have hk' : (17 : ℝ) ≤ k := by exact_mod_cast hk
    calc
      _ < 2 * (k : ℝ) * r * r := by
        apply mul_lt_mul_of_pos_right _ (by linarith)
        nlinarith
      _ < _ := mul_lt_mul_of_pos_right ih (by linarith)

theorem root_bounds (m : ℕ) (hm : 17 ≤ m) (z : ℂ) (hne : z ≠ 1)
    (hz : z^m = (m:ℂ) * (z-1) + 1) : 1 < ‖z‖ ∧ ‖z‖ ^ 2 < 2 := by
  have hsum : ∑ i ∈ Finset.range m, z ^ i = (m : ℂ) := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
    rw [geom_sum_mul, hz, add_sub_cancel_right]
  have hlow : 1 < ‖z‖ := by
    by_contra! h
    have hzre : z.re < 1 := by
      by_contra! hr
      have hr1 : z.re = 1 := le_antisymm (Complex.re_le_norm z |>.trans h) hr
      have him : z.im = 0 := by
        have hsq := Complex.sq_norm z
        rw [Complex.normSq_apply, hr1] at hsq
        nlinarith [norm_nonneg z]
      exact hne (Complex.ext hr1 him)
    have hlt : ∑ i ∈ Finset.range m, (z ^ i).re < ∑ _i ∈ Finset.range m, (1 : ℝ) := by
      apply Finset.sum_lt_sum
      · intro i hi
        refine (Complex.re_le_norm _).trans ?_
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg z) h
      · exact ⟨1, Finset.mem_range.mpr (by omega), by simpa using hzre⟩
    rw [← Complex.re_sum, hsum] at hlt
    simp at hlt
  refine ⟨hlow, ?_⟩
  by_contra! h
  have hbig := root_growth ‖z‖ hlow h m hm
  have hu : ‖z‖^m ≤ (m : ℝ) * (‖z‖ + 1) + 1 := by
    rw [← norm_pow, hz]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_natCast, norm_one]
    gcongr
    simpa using norm_sub_le z 1
  have hm' : (17 : ℝ) ≤ m := by exact_mod_cast hm
  nlinarith

end Cert217

open Polynomial
namespace Cert217

private theorem trace_prod_lt (s : Multiset ℂ)
    (hb : ∀ z ∈ s, ‖z‖ ^ 2 < 2) (hd : 0 < s.card) :
    ‖(s.map (fun z => 1 - z)).prod‖ ^ 2 <
      Real.exp (2 * ((s.card : ℝ) - s.sum.re)) := by
  induction s using Multiset.induction_on with
  | empty => simp at hd
  | @cons a s ih =>
    have ha := hb a (Multiset.mem_cons_self _ _)
    have h₁ : ‖1 - a‖ ^ 2 < Real.exp (2 * (1 - a.re)) := by
      apply lt_of_lt_of_le _ (Real.add_one_le_exp _)
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at ha ⊢
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
      nlinarith
    have h₂ : ‖(s.map (fun z => 1 - z)).prod‖ ^ 2 ≤
        Real.exp (2 * ((s.card : ℝ) - s.sum.re)) := by
      by_cases h : s = 0
      · simp [h]
      · exact (ih (fun z hz => hb z (Multiset.mem_cons_of_mem hz))
          (Multiset.card_pos.mpr h)).le
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, mul_pow,
        Multiset.card_cons, Nat.cast_add, Nat.cast_one, Multiset.sum_cons, Complex.add_re,
        show 2 * ((s.card : ℝ) + 1 - (a.re + s.sum.re)) =
          2 * (1 - a.re) + 2 * ((s.card : ℝ) - s.sum.re) by ring, Real.exp_add]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _))
      (mul_lt_mul_of_pos_right h₁ (Real.exp_pos _))

theorem trace_neg (g : ℤ[X]) (hg : g.Monic) (hd : 0 < g.natDegree) (ho : g.eval 1 ≠ 0)
    (hb : ∀ z ∈ (g.map (Int.castRingHom ℂ)).roots, ‖z‖ ^ 2 < 2) :
    0 < g.nextCoeff + (g.natDegree : ℤ) := by
  let f := Int.castRingHom ℂ
  have hf : Function.Injective f := Int.cast_injective
  have hs : (g.map f).Splits := IsAlgClosed.splits _
  have hm := hg.map f
  have hcard : (g.map f).roots.card = g.natDegree := by
    rw [← hs.natDegree_eq_card_roots, natDegree_map_eq_of_injective hf]
  have h := trace_prod_lt (g.map f).roots hb (by omega)
  rw [← hs.eval_eq_prod_roots_of_monic hm 1, hcard,
      ← neg_neg (g.map f).roots.sum, ← hs.nextCoeff_eq_neg_sum_roots_of_monic hm,
      nextCoeff_map hf] at h
  have he : (g.map f).eval 1 = ((g.eval 1 : ℤ) : ℂ) := by
    change _ = f (g.eval 1)
    rw [← eval_map_apply, map_one]
  rw [he] at h
  have hnorm : 1 ≤ ‖((g.eval 1 : ℤ) : ℂ)‖ := by
    rw [Complex.norm_intCast]
    have h₀ : (1 : ℤ) ≤ |g.eval 1| := by
      have := abs_pos.mpr ho
      omega
    exact_mod_cast h₀
  have hp := lt_of_le_of_lt (one_le_pow₀ hnorm (n := 2)) h
  rw [Real.one_lt_exp_iff] at hp
  simp [f] at hp
  have hn : (0 : ℝ) < (g.nextCoeff : ℝ) + (g.natDegree : ℝ) := by linarith
  exact_mod_cast hn
end Cert217

open Polynomial
namespace Cert217

private theorem const_product (g : ℤ[X]) (hg : g.Monic) :
    (-1 : ℂ)^g.natDegree * ((g.eval 0 : ℤ) : ℂ) = (g.map (Int.castRingHom ℂ)).roots.prod := by
  have h := (IsAlgClosed.splits (g.map (Int.castRingHom ℂ))).coeff_zero_eq_prod_roots_of_monic
    (hg.map (Int.castRingHom ℂ))
  rw [coeff_map, hg.natDegree_map, coeff_zero_eq_eval_zero] at h
  change ((g.eval 0 : ℤ) : ℂ) = _ at h
  rw [h, ← mul_assoc, ← mul_pow]
  simp

private theorem pow_roots (s : Multiset ℂ) (m : ℕ) (hm : 0 < m)
    (hz : ∀ z ∈ s, z^m = (m:ℂ)*(z-1)+1) :
    s.prod^m = (-1 : ℂ)^s.card * (m:ℂ)^s.card *
      (s.map (fun z => ((m:ℂ)-1)/m - z)).prod := by
  have h0 : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have ha : a^m = (-1:ℂ) * m * (((m:ℂ)-1)/m - a) := by
      rw [hz a (by simp)]
      field_simp
      ring
    rw [Multiset.prod_cons, mul_pow, ha, ih (fun z h => hz z (by simp [h])),
      Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, pow_succ, pow_succ]
    ring

theorem norm_identity (g : ℤ[X]) (hg : g.Monic) (m : ℕ) (hm : 0 < m)
    (hz : ∀ z ∈ (g.map (Int.castRingHom ℂ)).roots, z^m = (m:ℂ)*(z-1)+1) :
    ((-1 : ℤ)^g.natDegree * g.eval 0)^m =
    (-1 : ℤ)^g.natDegree * ∑ i ∈ Finset.range (g.natDegree+1),
      g.coeff i * ((m:ℤ)-1)^i * (m:ℤ)^(g.natDegree-i) := by
  have hs := IsAlgClosed.splits (g.map (Int.castRingHom ℂ))
  have h := pow_roots _ m hm hz
  rw [← hs.eval_eq_prod_roots_of_monic (hg.map (Int.castRingHom ℂ)),
    ← hs.natDegree_eq_card_roots, eval_eq_sum_range, hg.natDegree_map] at h
  apply Int.cast_injective (α := ℂ)
  push_cast
  rw [const_product g hg, h, mul_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hle : i ≤ g.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h0 : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [coeff_map, Int.coe_castRingHom, div_pow, pow_sub₀ _ h0 hle]
  ring

private theorem prod_gt (s : Multiset ℂ) (hs : 0 < s.card)
    (hb : ∀ z ∈ s, 1 < ‖z‖) : 1 < ‖s.prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp at hs
  | @cons a s ih =>
    have ha := hb a (by simp)
    rw [Multiset.prod_cons, norm_mul]
    by_cases h : s = 0
    · simpa [h] using ha
    exact one_lt_mul_of_lt_of_le ha (ih (Multiset.card_pos.mpr h) (fun z hz => hb z (by simp [hz]))).le

theorem big_const (g : ℤ[X]) (hg : g.Monic) (hd : 0 < g.natDegree)
    (hb : ∀ z ∈ (g.map (Int.castRingHom ℂ)).roots, 1 < ‖z‖) :
    1 < (g.eval 0).natAbs := by
  have hd' : 0 < (g.map (Int.castRingHom ℂ)).roots.card := by
    rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, hg.natDegree_map]
    exact hd
  have h := prod_gt _ hd' hb
  rw [← const_product g hg, norm_mul, norm_pow] at h
  simp only [norm_neg, norm_one, one_pow, one_mul, Complex.norm_intCast] at h
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at h
  exact_mod_cast h

end Cert217

open Polynomial
namespace Cert217

private lemma linear_power (M : ℤ) (d : ℕ) :
    (1-M)^d ≡ 1 - M * (d : ℤ) [ZMOD M^2] := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ (1-M)]
    refine (ih.mul_right (1-M)).trans ?_
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-(d : ℤ), ?_⟩
    push_cast
    ring

private lemma first_residue (g : ℤ[X]) (M : ℤ) :
    (-1 : ℤ)^g.natDegree * (∑ i ∈ Finset.range (g.natDegree+1),
      g.coeff i * (M-1)^i * M^(g.natDegree-i)) ≡
      (-1 : ℤ)^g.natDegree * g.eval 0 [ZMOD M-1] := by
  apply Int.ModEq.mul_left
  rw [Finset.sum_range_succ']
  have hz : (∑ i ∈ Finset.range g.natDegree,
      g.coeff (i+1) * (M-1)^(i+1) * M^(g.natDegree-(i+1))) ≡ 0 [ZMOD M-1] := by
    apply Int.modEq_zero_iff_dvd.mpr
    apply Finset.dvd_sum
    intro i _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ (Nat.succ_ne_zero i)) _) _
  have h1 : M ≡ 1 [ZMOD M-1] := (Int.modEq_iff_dvd.mpr (dvd_refl (M-1))).symm
  have hc := (h1.pow g.natDegree).mul_left (g.coeff 0)
  simpa [Polynomial.coeff_zero_eq_eval_zero] using hz.add hc

private lemma second_residue (g : ℤ[X]) (hg : g.Monic) (hd : 0 < g.natDegree) (M : ℤ) :
    (-1 : ℤ)^g.natDegree * (∑ i ∈ Finset.range (g.natDegree+1),
      g.coeff i * (M-1)^i * M^(g.natDegree-i)) ≡
      1 - M * (g.nextCoeff + (g.natDegree : ℤ)) [ZMOD M^2] := by
  obtain ⟨d,h⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [Nat.succ_eq_add_one] at h
  have hc : g.coeff (d+1) = 1 := by rw [← h, hg.coeff_natDegree]
  rw [nextCoeff_of_natDegree_pos hd, h, Finset.sum_range_succ, Finset.sum_range_succ,
    hc, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, one_mul,
    show d+1-d = 1 by omega, pow_one]
  have hz : (∑ i ∈ Finset.range d,
      g.coeff i * (M-1)^i * M^(d+1-i)) ≡ 0 [ZMOD M^2] := by
    apply Int.modEq_zero_iff_dvd.mpr
    apply Finset.dvd_sum
    intro i hi
    have := Finset.mem_range.mp hi
    exact dvd_mul_of_dvd_right (pow_dvd_pow M (by omega)) _
  refine (((hz.add_right _).add_right _).mul_left _).trans ?_
  rw [zero_add, mul_add, ← mul_pow, show (-1:ℤ)*(M-1) = 1-M by ring,
    show (-1:ℤ)^(d+1) * (g.coeff d * (M-1)^d * M) = -(g.coeff d * M) * (1-M)^d by
      rw [show 1-M = (-1:ℤ)*(M-1) by ring, mul_pow, pow_succ (-1 : ℤ)]; ring]
  refine (((linear_power M d).mul_left _).add (linear_power M (d+1))).trans ?_
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-g.coeff d * d, ?_⟩
  push_cast
  ring

end Cert217

namespace Cert217

private abbrev check_divisor (n : ℕ) (c : ℤ) : Prop :=
  c^(n+2) ≡ c [ZMOD ((n:ℤ)+1)] → c^(n+2) ≡ 1 [ZMOD ((n:ℤ)+2)] →
  c^(n+2) ≡ 1 [ZMOD ((n:ℤ)+2)^2]

private instance check_divisor_dec (n : ℕ) (c : ℤ) : Decidable (check_divisor n c) := by
  unfold check_divisor
  infer_instance

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem certificate :
    ∀ i : Fin 305, let n := i.val; 4 ≤ n → n % 2 = 1 → ¬ n.Prime → ¬ ((n+1)/2).Prime →
    17 ≤ n+2 ∧ ∀ j : Fin 18, let t := j.val; 1 < t → t ∣ n+1 →
    check_divisor n t ∧ check_divisor n (-(t:ℤ)) := by
  decide +kernel

theorem finite_check (n : ℕ) (hn : 4 ≤ n) (hu : n ≤ 304) (ho : Odd n) (hp : ¬ n.Prime)
    (hq : ¬ ∃ p : ℕ, p.Prime ∧ n+1 = 2*p) :
    17 ≤ n+2 ∧ ∀ c : ℤ, 1 < c.natAbs → c.natAbs ≤ 17 → c.natAbs ∣ n+1 →
    c^(n+2) ≡ c [ZMOD ((n:ℤ)+1)] → c^(n+2) ≡ 1 [ZMOD ((n:ℤ)+2)] →
    c^(n+2) ≡ 1 [ZMOD ((n:ℤ)+2)^2] := by
  have hodd : n % 2 = 1 := by obtain ⟨k,hk⟩ := ho; omega
  have hhalf : ¬ ((n+1)/2).Prime := fun h => hq ⟨_,h,by omega⟩
  obtain ⟨h1,h2⟩ := certificate ⟨n,by omega⟩ hn hodd hp hhalf
  refine ⟨h1, ?_⟩
  intro c hc hct hcd
  obtain ⟨hpos,hneg⟩ := h2 ⟨c.natAbs,by omega⟩ hc hcd
  change check_divisor n (c.natAbs : ℤ) at hpos
  change check_divisor n (-(c.natAbs : ℤ)) at hneg
  by_cases h : 0 ≤ c
  · have e : (c.natAbs : ℤ) = c := by omega
    rw [e] at hpos
    exact hpos
  · have e : -(c.natAbs : ℤ) = c := by omega
    rw [e] at hneg
    exact hneg

end Cert217


-- Credit: @kent234535, @kamyururi and TheSil
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379881
-- Only the reciprocal identities and irreducibility transfer are used here.
-- These lemmas are placed in Cert217. The general irreducibility argument
-- is replaced by the finite arithmetic certificate above and its application below.
/-
SPDX-License-Identifier: Apache-2.0
Adapted from @kamyururi's Lean formalization (Goldbach PR 11746), archived by
OurGoldbachProofs under the Apache License 2.0, reproduced below.
https://github.com/OurGoldbachProofs/zhi-wei-sun-conjectures/tree/b91c537bd7e024e829f2de4cfc4220640de391c1/Conjectures/Oeis
Original files: A217785Goal3/Shells.lean, A217785Goal3/Bounds.lean, A217785Goal3.lean.
Historical changes in PR 379881: combine the three modules, use the upstream polyS throughout
the polynomial argument, and target OeisA217785.conjecture_3 directly.
The conditional and product lemmas and Taylor computations are ported to
the pinned version of Mathlib.
The mathematical strategy is due to TheSil (https://github.com/TheSil/mse_3218248).
-/
namespace Cert217
open Polynomial Finset OeisA217785
noncomputable def tri (K : Type*) [CommRing K] (n : ℕ) : K[X] :=
  X^(n+1) - C ((n:K)+1)*X + C (n : K)

lemma series_coeff (n i : ℕ) :
    (polyS n).coeff i = if i ≤ n then (i:ℤ)+1 else 0 := by
  unfold polyS
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow,Finset.sum_ite_eq,mem_range,Nat.lt_succ_iff]

lemma series_deg (n : ℕ) : (polyS n).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [series_coeff,if_neg (not_le.mpr hi)]
  · rw [series_coeff,if_pos le_rfl]
    omega

lemma rev_coeff (n i : ℕ) :
    (polyS n).reverse.coeff i = if i ≤ n then (n:ℤ)+1-i else 0 := by
  rw [coeff_reverse,series_deg,series_coeff]
  by_cases hi : i ≤ n
  · rw [revAt_le hi,if_pos (Nat.sub_le _ _),if_pos hi]
    omega
  · rw [revAt_eq_self_of_lt (lt_of_not_ge hi),if_neg hi,if_neg hi]

lemma rev_deg (n : ℕ) : (polyS n).reverse.natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact (reverse_natDegree_le _).trans_eq (series_deg n)
  · rw [rev_coeff,if_pos le_rfl]
    omega

lemma rev_monic (n : ℕ) : (polyS n).reverse.Monic := by
  rw [Monic,leadingCoeff,rev_deg,rev_coeff,if_pos le_rfl]
  omega

lemma rev_eq (n : ℕ) : tri ℤ (n+1) = (X-C 1)^2 * (polyS n).reverse := by
  have hex (p : ℤ[X]) : (X-C 1)^2 * p = X^2 * p - C 2 * (X * p) + p := by
    simp only [map_one,map_ofNat]
    ring
  rw [hex]
  ext i
  rw [tri,coeff_add,coeff_add,coeff_sub,coeff_sub,coeff_X_pow,coeff_C_mul_X,coeff_C,
    coeff_X_pow_mul',coeff_C_mul,show (X:ℤ[X])*(polyS n).reverse =
      X^1 * (polyS n).reverse by rw [pow_one],coeff_X_pow_mul',rev_coeff,rev_coeff,rev_coeff]
  split_ifs <;> omega

lemma reverse_base_unit {p : ℚ[X]} (hp : p.coeff 0 ≠ 0) (hr : IsUnit p.reverse) :
    IsUnit p := by
  have h0 : p ≠ 0 := by intro he; simp [he] at hp
  have hdeg := natDegree_eq_zero_of_isUnit hr
  rw [reverse_natDegree,natTrailingDegree_eq_zero.mpr (.inr hp),Nat.sub_zero] at hdeg
  rw [isUnit_iff_degree_eq_zero,degree_eq_natDegree h0,hdeg]
  rfl

lemma irreducible_of_rev {p : ℚ[X]} (hp : p.coeff 0 ≠ 0) (hr : Irreducible p.reverse) :
    Irreducible p := by
  refine ⟨fun hu => ?_,fun a b ha => ?_⟩
  · apply hr.not_isUnit
    rw [eq_C_of_degree_eq_zero (degree_eq_zero_of_isUnit hu),reverse_C]
    rwa [← eq_C_of_degree_eq_zero (degree_eq_zero_of_isUnit hu)]
  · rw [ha] at hp hr
    rw [reverse_mul_of_domain] at hr
    have h0 : constantCoeff a * constantCoeff b ≠ 0 := by
      rw [← map_mul]
      exact hp
    have h' := mul_ne_zero_iff.mp h0
    exact (hr.isUnit_or_isUnit rfl).imp (reverse_base_unit h'.1) (reverse_base_unit h'.2)

end Cert217

open Polynomial Finset OeisA217785
namespace Cert217

-- For a monic factor, c is its signed constant coefficient and t is the
-- sum of 1 - z over its roots, counted with multiplicity.
private def admissible (n : ℕ) (c t : ℤ) : Prop :=
  1 < c.natAbs ∧ 0 < t ∧
  c^(n+2) ≡ c [ZMOD (n : ℤ)+1] ∧
  c^(n+2) ≡ 1 - ((n : ℤ)+2)*t [ZMOD ((n : ℤ)+2)^2]

private lemma no_small_factor (n : ℕ) (hn : 4 ≤ n) (hu : n ≤ 304)
    (ho : Odd n) (hp : ¬ n.Prime) (hq : ¬ ∃ p : ℕ, p.Prime ∧ n+1 = 2*p)
    {c t : ℤ} (ha : admissible n c t) (hd : c.natAbs ∣ n+1)
    (ht : t < (n : ℤ)+2) : 18 ≤ c.natAbs := by
  obtain ⟨hl,ht0,hc,hm⟩ := ha
  by_contra! hsmall
  let M := (n : ℤ) + 2
  have hnz : M ≠ 0 := by unfold M; omega
  have hbase : c^(n+2) ≡ 1 [ZMOD M] := by
    refine (hm.of_dvd (show M ∣ M^2 by exact dvd_pow_self M (by decide))).trans ?_
    apply Int.modEq_iff_dvd.mpr
    change M ∣ 1 - (1 - M*t)
    rw [sub_sub_cancel]
    exact dvd_mul_right _ _
  have hstrong := (finite_check n hn hu ho hp hq).2 c hl (by omega) hd hc hbase
  have hh : M^2 ∣ M*t := by
    have H := (hm.symm.trans hstrong).dvd
    rw [sub_sub_cancel] at H
    exact H
  rw [sq] at hh
  have hdiv : M ∣ t := (mul_dvd_mul_iff_left hnz).mp hh
  exact (not_le_of_gt ht) (Int.le_of_dvd ht0 hdiv)

private lemma at_one (n : ℕ) : (polyS n).reverse.eval 1 ≠ 0 := by
  rw [eval_eq_sum_range,rev_deg]
  apply ne_of_gt
  apply Finset.sum_pos
  · intro i hi
    have hi' : i ≤ n := by simpa using hi
    rw [rev_coeff, if_pos hi',one_pow,mul_one]
    omega
  · exact ⟨0, Finset.mem_range.mpr (by omega)⟩

private lemma root_eq (n : ℕ) (g : ℤ[X]) (h : g ∣ (polyS n).reverse)
    (z : ℂ) (hz : z ∈ (g.map (Int.castRingHom ℂ)).roots) :
    z^(n+2) = ((n+2 : ℕ) : ℂ) * (z-1)+1 := by
  obtain ⟨b,hb⟩ := h
  have he := rev_eq n
  rw [hb] at he
  have he' := congrArg (eval z) (congrArg (Polynomial.map (Int.castRingHom ℂ)) he)
  have hez := (mem_roots'.mp hz).2
  rw [IsRoot.def] at hez
  simp [tri, Polynomial.map_mul, eval_mul, hez] at he'
  push_cast
  linear_combination he'

private def signed (g : ℤ[X]) : ℤ := (-1)^g.natDegree * g.eval 0

private lemma signed_abs (g : ℤ[X]) : (signed g).natAbs = (g.eval 0).natAbs := by
  simp [signed, Int.natAbs_mul, Int.natAbs_pow]

private lemma factor_constraints (n : ℕ) (hn : 17 ≤ n+2)
    (g : ℤ[X]) (hg : g.Monic) (hd : 0 < g.natDegree) (h : g ∣ (polyS n).reverse) :
    admissible n (signed g) (g.nextCoeff + g.natDegree) := by
  have h1 : g.eval 1 ≠ 0 := by
    obtain ⟨u,hu⟩ := h
    intro he
    apply at_one n
    rw [hu, eval_mul, he, zero_mul]
  have hb (z : ℂ) (hz : z ∈ (g.map (Int.castRingHom ℂ)).roots) :
      1 < ‖z‖ ∧ ‖z‖ ^ 2 < 2 := by
    apply root_bounds (n+2) hn z _ (root_eq n g h z hz)
    rintro rfl
    have he := (mem_roots'.mp hz).2
    rw [IsRoot.def, ← map_one (Int.castRingHom ℂ), eval_map_apply] at he
    simpa using h1 (by simpa using he)
  have he := norm_identity g hg (n+2) (by omega) (root_eq n g h)
  refine ⟨?_, trace_neg g hg hd h1 (fun z hz => (hb z hz).2), ?_, ?_⟩
  · rw [signed_abs]
    exact big_const g hg hd (fun z hz => (hb z hz).1)
  · unfold signed
    rw [he, show (n : ℤ) + 1 = ((n+2 : ℕ) : ℤ) - 1 by omega]
    exact first_residue g _
  · unfold signed
    rw [he, show (n : ℤ) + 2 = ((n+2 : ℕ) : ℤ) by omega]
    exact second_residue g hg hd _

theorem finite_irreducible (n : ℕ) (hn : 4 ≤ n) (hu : n ≤ 304)
    (ho : Odd n) (hp : ¬ n.Prime) (hq : ¬ ∃ p : ℕ, p.Prime ∧ n+1 = 2*p) :
    Irreducible ((polyS n).map (Int.castRingHom ℚ)) := by
  have hm := rev_monic n
  have hm' := (finite_check n hn hu ho hp hq).1
  apply irreducible_of_rev
  · simp [coeff_map,series_coeff]
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  unfold reverse
  rw [natDegree_map_eq_of_injective hinj,reflect_map]
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp
  have hne : (polyS n).reverse ≠ 1 := hm.natDegree_pos.mp (by rw [rev_deg]; omega)
  rw [irreducible_of_monic hm hne]
  intro a b ha hb he
  by_contra! h
  have hA := factor_constraints n hm' a ha (ha.natDegree_pos.mpr h.1) ⟨b,he.symm⟩
  have hB := factor_constraints n hm' b hb (hb.natDegree_pos.mpr h.2) ⟨a,he.symm.trans (mul_comm ..)⟩
  have hprod : (signed a).natAbs * (signed b).natAbs = n+1 := by
    rw [signed_abs,signed_abs,← Int.natAbs_mul,← eval_mul,he,
      ← coeff_zero_eq_eval_zero, rev_coeff, if_pos (Nat.zero_le n)]
    omega
  have hdeg := natDegree_mul ha.ne_zero hb.ne_zero
  rw [he,rev_deg] at hdeg
  have hsum := ha.nextCoeff_mul hb
  rw [he,nextCoeff_of_natDegree_pos (by rw [rev_deg]; omega),rev_deg,
    rev_coeff,if_pos (Nat.sub_le ..)] at hsum
  have hta := hA.2.1
  have htb := hB.2.1
  have la := no_small_factor n hn hu ho hp hq hA ⟨_,hprod.symm⟩ (by omega)
  have lb := no_small_factor n hn hu ho hp hq hB ⟨_,hprod.symm.trans (mul_comm ..)⟩ (by omega)
  have hmin := Nat.mul_le_mul la lb
  omega

end Cert217

theorem OMA.solution : OMA.R_OeisA217785_conjecture_4_R2_H1_R1_H2_R1_H1_R1.H1 :=
  Cert217.finite_irreducible


/-

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
