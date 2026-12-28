import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/NumberField/InfinitePlace/Basic.lean#L444-L480

open NumberField
open Ideal (span)
open scoped Classical

private lemma twoRealEmbeddings (K : Type) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (hr : Nonempty (K →+* ℝ)) :
    Nat.card (K →+* ℝ) = 2 := by
  let E : (K →+* ℝ) ≃ {φ : K →+* ℂ // ComplexEmbedding.IsReal φ} :=
    { toFun := fun e => ⟨Complex.ofRealHom.comp e, by
        apply ComplexEmbedding.isReal_iff.mpr
        apply RingHom.ext
        intro a
        rw [ComplexEmbedding.conjugate_coe_eq, RingHom.comp_apply,
          Complex.ofRealHom_eq_coe, Complex.conj_ofReal]⟩
      invFun := fun φ => ComplexEmbedding.IsReal.embedding φ.2
      left_inv := fun _ => RingHom.ext fun _ => rfl
      right_inv := fun φ => Subtype.ext <| RingHom.ext fun a =>
        ComplexEmbedding.IsReal.coe_embedding_apply φ.2 a }
  have hs : Fintype.card (K →+* ℝ) + 2 * InfinitePlace.nrComplexPlaces K = 2 := by
    rw [Fintype.card_congr E, InfinitePlace.card_real_embeddings,
      InfinitePlace.card_add_two_mul_card_eq_rank, hK]
  have hp : 0 < Fintype.card (K →+* ℝ) := Fintype.card_pos_iff.mpr hr
  rw [Nat.card_eq_fintype_card]
  omega

set_option maxHeartbeats 600000 in
theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro K _ _ hK N _ ψ hpos hneg
  by_cases hr : Nonempty (K →+* ℝ)
  case neg =>
    refine ⟨fun _ => false, fun e _ _ => (hr ⟨e⟩).elim, ?_⟩
    intro a ha hd
    have hempty : ¬ ∃ e : K →+* ℝ, false = true ∧ e (a : K) < 0 :=
      fun h => hr ⟨h.choose⟩
    rw [if_neg hempty]
    exact hpos a ha hd (fun e => (hr ⟨e⟩).elim)
  have hcard := twoRealEmbeddings K hK hr
  obtain ⟨c, hc, hdc, hnc, hψc⟩ := hneg hr
  let A (a : 𝓞 K) := a ≠ 0 ∧ (N : 𝓞 K) ∣ a - 1
  have hAc : A c := ⟨hc, hdc⟩
  have prod (a b : 𝓞 K) (ha : A a) (hb : A b) : A (a * b) := by
    refine ⟨mul_ne_zero ha.1 hb.1, ?_⟩
    rw [show a * b - 1 = a * (b - 1) + (a - 1) by ring]
    exact dvd_add (dvd_mul_of_dvd_right hb.2 _) ha.2
  have ev (e : K →+* ℝ) (a b : 𝓞 K) :
      e ((a * b : 𝓞 K) : K) = e (a : K) * e (b : K) :=
    map_mul e (a : K) (b : K)
  have nz (a : 𝓞 K) (ha : A a) (e : K →+* ℝ) : e (a : K) ≠ 0 :=
    (map_ne_zero_iff e e.injective).mpr (RingOfIntegers.coe_ne_zero_iff.mpr ha.1)
  have mul (a b : 𝓞 K) : ψ (span {a * b}) = ψ (span {a}) * ψ (span {b}) := by
    rw [← Ideal.span_singleton_mul_span_singleton, map_mul]
  have one (a : 𝓞 K) (ha : A a) (hp : ∀ e : K →+* ℝ, 0 < e (a : K)) :
      ψ (span {a}) = 1 := hpos a ha.1 ha.2 hp
  have minus (a : 𝓞 K) (ha : A a) (h : ψ (span {a}) ≠ 1) : ψ (span {a}) = -1 := by
    have hs : ψ (span {a}) ^ 2 = 1 := by
      rw [sq, ← mul]
      apply one _ (prod a a ha ha)
      intro e
      rw [ev]
      exact mul_self_pos.mpr (nz a ha e)
    exact (sq_eq_one_iff.mp hs).resolve_left h
  -- If neither place sufficed, the two counterexamples would have opposite
  -- mixed signs. Their product times c is totally positive with value -1.
  have place : ∃ i : K →+* ℝ, ∀ a : 𝓞 K, A a → 0 < i (a : K) → ψ (span {a}) = 1 := by
    by_contra h
    push Not at h
    obtain ⟨x⟩ := hr
    obtain ⟨y, -, hy⟩ := (Nat.card_eq_two_iff' x).mp hcard
    have both (a : 𝓞 K) (ha : A a) (hx : 0 < x (a : K)) (hy' : 0 < y (a : K)) :
        ψ (span {a}) = 1 := by
      apply one a ha
      intro e
      by_cases he : e = x
      · rwa [he]
      · rwa [hy e he]
    obtain ⟨a, ha, hxa, hψa⟩ := h x
    obtain ⟨b, hb, hyb, hψb⟩ := h y
    have hya := (lt_or_gt_of_ne (nz a ha y)).resolve_right (fun p => hψa (both a ha hxa p))
    have hxb := (lt_or_gt_of_ne (nz b hb x)).resolve_right (fun p => hψb (both b hb p hyb))
    have ht : ψ (span {a * b * c}) = 1 := by
      apply both _ (prod _ c (prod a b ha hb) hAc)
      · rw [ev, ev]
        exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hxa hxb) (hnc x)
      · rw [ev, ev]
        exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hya hyb) (hnc y)
    rw [mul, mul, minus a ha hψa, minus b hb hψb, hψc] at ht
    norm_num at ht
  obtain ⟨i, hi⟩ := place
  let ν : (K →+* ℝ) → Bool := fun e => decide (e = i)
  have selected (e : K →+* ℝ) : ν e = true ↔ e = i := by simp [ν]
  refine ⟨ν, ?_, ?_⟩
  · intro e f hef
    have hiff : e = i ↔ f = i := by rw [← selected e, ← selected f, hef]
    by_cases he : e = i
    · exact he.trans (hiff.mp he).symm
    · exact ExistsUnique.unique ((Nat.card_eq_two_iff' i).mp hcard) he (mt hiff.mpr he)
  · intro a ha hd
    have hA : A a := ⟨ha, hd⟩
    have cut : (∃ e : K →+* ℝ, ν e = true ∧ e (a : K) < 0) ↔ i (a : K) < 0 := by
      simp [ν]
    rcases lt_or_gt_of_ne (nz a hA i) with hn | hp
    · rw [if_pos (cut.mpr hn)]
      have ht := hi (a * c) (prod a c hA hAc) (by
        rw [ev]
        exact mul_pos_of_neg_of_neg hn (hnc i))
      rw [mul, hψc, mul_neg_one] at ht
      exact neg_eq_iff_eq_neg.mp ht
    · rw [if_neg (mt cut.mp hp.not_gt)]
      exact hi a hA hp
