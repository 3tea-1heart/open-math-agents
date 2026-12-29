import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R1_H3_R3
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Data.Fin.VecNotation

/-
Reduce the reflected critical point count to a four-dimensional moment system.
On the fixed plane a new axial pair adds its weight to both the value and
the scaled normal curvature, without affecting either tangential equation.
One choice works simultaneously for an arbitrary finite sample. Thus there is
no need for a uniform lower bound as the profiles approach the boundary.
-/

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R1_H3_R3_H1_R1
open InnerProductSpace
open scoped ENat

/-- Bound the regular points with a one-signed tangential quadratic form (extrema). -/
def H1 : Prop :=
  let E := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3))
  ∃ D d : ℕ, ∀ (k : ℕ) (w : Fin k → ℝ) (c : Fin k → E), (∀ i, ‖c i‖ < 1) →
    {x : E | ‖x‖ < 1 ∧ ∃ t : Fin k → ℝ,
      (∀ i, 0 < t i ∧ (1 - inner ℝ (c i) x) * t i ^ 2 = 1) ∧
      0 < ∑ i, w i * t i ∧
      0 < ∑ i, w i * t i ^ 5 * (1 - ‖c i‖ ^ 2) ∧
      (∀ v : E, ∑ i, w i * t i ^ 3 * inner ℝ (c i) v = 0) ∧
      (∀ u : E, (∀ v : E, ∑ i, w i * t i ^ 5 * inner ℝ (c i) u * inner ℝ (c i) v = 0) →
        u = 0) ∧
      ((∀ z : E, 0 ≤ (∑ i, w i * t i ^ 5 * (inner ℝ (c i) z) ^ 2)) ∨
        (∀ z : E, (∑ i, w i * t i ^ 5 * (inner ℝ (c i) z) ^ 2) ≤ 0))}.encard ≤ (D * k ^ d : ℕ)

/-- Bound the regular points with an indefinite tangential quadratic form (saddles). -/
def H2 : Prop :=
  let E := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3))
  ∃ D d : ℕ, ∀ (k : ℕ) (w : Fin k → ℝ) (c : Fin k → E), (∀ i, ‖c i‖ < 1) →
    {x : E | ‖x‖ < 1 ∧ ∃ t : Fin k → ℝ,
      (∀ i, 0 < t i ∧ (1 - inner ℝ (c i) x) * t i ^ 2 = 1) ∧
      0 < ∑ i, w i * t i ∧
      0 < ∑ i, w i * t i ^ 5 * (1 - ‖c i‖ ^ 2) ∧
      (∀ v : E, ∑ i, w i * t i ^ 3 * inner ℝ (c i) v = 0) ∧
      (∀ u : E, (∀ v : E, ∑ i, w i * t i ^ 5 * inner ℝ (c i) u * inner ℝ (c i) v = 0) →
        u = 0) ∧
      ((∃ z : E, (∑ i, w i * t i ^ 5 * (inner ℝ (c i) z) ^ 2) < 0) ∧
        (∃ z : E, 0 < (∑ i, w i * t i ^ 5 * (inner ℝ (c i) z) ^ 2)))}.encard ≤ (D * k ^ d : ℕ)

open Filter ContinuousLinearMap
open scoped Topology

/- Derivative identities adapted from Newton715's merged R1.H3.R3.H2. -/
section Derivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem hasFDerivAt_power (L : E →L[ℝ] ℝ) (p : ℝ) (x : E) (hx : 0 < 1 - L x) :
    HasFDerivAt (fun y => (1 - L y) ^ p) ((-p * (1 - L x) ^ (p - 1)) • L) x := by
  refine ((L.hasFDerivAt.const_sub (1 : ℝ)).rpow_const (p := p) (Or.inl hx.ne')).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro y
  simp [smul_eq_mul]

private theorem hasFDerivAt_powerGradient (L : E →L[ℝ] ℝ) (p : ℝ) (x : E)
    (hx : 0 < 1 - L x) :
    HasFDerivAt (fun y => (-p * (1 - L y) ^ (p - 1)) • L)
      ((p * (p - 1) * (1 - L x) ^ (p - 2)) • (L.smulRight L)) x := by
  have hCoeff := (hasFDerivAt_power L (p - 1) x hx).const_smul (-p)
  have hPow : p - 1 - 1 = p - 2 := by ring
  refine (hCoeff.smul_const L).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  simp [hPow, smul_eq_mul]
  ring

/-- The derivative of the sum at a point where its affine profiles are positive. -/
private theorem fderiv_potential {ι : Type*} [Fintype ι] (p : ℝ) (q : ι → ℝ)
    (L : ι → E →L[ℝ] ℝ) (x : E) (hx : ∀ i, 0 < 1 - L i x) :
    fderiv ℝ (fun z => ∑ i, q i * (1 - L i z) ^ p) x = ∑ i, (q i * (-p * (1 - L i x) ^ (p - 1))) • L i := by
  have hTerm (i : ι) : HasFDerivAt (fun y => q i * (1 - L i y) ^ p)
      ((q i * (-p * (1 - L i x) ^ (p - 1))) • L i) x := by
    simpa only [Pi.smul_def, smul_eq_mul, smul_smul] using
      (hasFDerivAt_power (L i) p x (hx i)).const_smul (q i)
  exact (HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => hTerm i)).fderiv

/-- The Hessian is a weighted sum of the squares of the slope covectors. -/
private theorem fderiv_fderiv_potential {ι : Type*} [Fintype ι] (p : ℝ) (q : ι → ℝ)
    (L : ι → E →L[ℝ] ℝ) (x : E) (hx : ∀ i, 0 < 1 - L i x) :
    fderiv ℝ (fderiv ℝ (fun z => ∑ i, q i * (1 - L i z) ^ p)) x =
      ∑ i, (q i * (p * (p - 1) * (1 - L i x) ^ (p - 2))) • ((L i).smulRight (L i)) := by
  have hPositive (i : ι) : ∀ᶠ y in 𝓝 x, 0 < 1 - L i y :=
    (continuousAt_const.sub (L i).continuous.continuousAt).eventually (Ioi_mem_nhds (hx i))
  have hEvent : fderiv ℝ (fun z => ∑ i, q i * (1 - L i z) ^ p) =ᶠ[𝓝 x]
      fun y => ∑ i, (q i * (-p * (1 - L i y) ^ (p - 1))) • L i :=
    (eventually_all.mpr hPositive).mono fun y hy => fderiv_potential p q L y hy
  have hTerm (i : ι) : HasFDerivAt (fun y => (q i * (-p * (1 - L i y) ^ (p - 1))) • L i)
      ((q i * (p * (p - 1) * (1 - L i x) ^ (p - 2))) • ((L i).smulRight (L i))) x := by
    simpa only [Pi.smul_def, smul_smul] using
      (hasFDerivAt_powerGradient (L i) p x (hx i)).const_smul (q i)
  rw [hEvent.fderiv_eq (𝕜 := ℝ)]
  exact (HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => hTerm i)).fderiv

end Derivatives

set_option maxHeartbeats 1600000 in
private theorem project :
  let E := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3))
  let F := WithLp 2 (E × ℝ)
  ∀ (k : ℕ) (w : Fin k → ℝ) (c : Fin k → E), (∀ i, ‖c i‖ < 1) →
    let U (y : F) : ℝ := ∑ i : Fin k × Bool,
      (w i.1 / 2) * (1 - inner ℝ (WithLp.toLp 2 (c i.1,
        if i.2 then Real.sqrt (1 - ‖c i.1‖ ^ 2) else -Real.sqrt (1 - ‖c i.1‖ ^ 2))) y) ^ (-(1 / 2) : ℝ)
    ∀ y : F, ‖y‖ < 1 → y.snd = 0 → fderiv ℝ U y = 0 →
      (fderiv ℝ (fderiv ℝ U) y).IsInvertible →
      ∃ t : Fin k → ℝ,
        (∀ i, 0 < t i ∧ (1 - inner ℝ (c i) y.fst) * t i ^ 2 = 1) ∧
        (∀ v : E, ∑ i, w i * t i ^ 3 * inner ℝ (c i) v = 0) ∧
        (∀ u : E, (∀ v : E, ∑ i, w i * t i ^ 5 * inner ℝ (c i) u * inner ℝ (c i) v = 0) →
          u = 0) := by
  intro _ _ k w c hc _ y hy hy0 hg hh
  let E := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3))
  let F := WithLp 2 (E × ℝ)
  let L (i : Fin k × Bool) : F →L[ℝ] ℝ :=
    innerSL ℝ (WithLp.toLp 2 (c i.1, if i.2 then Real.sqrt (1 - ‖c i.1‖ ^ 2)
      else -Real.sqrt (1 - ‖c i.1‖ ^ 2)))
  let q (i : Fin k × Bool) := w i.1 / 2
  let p : ℝ := -(1 / 2)
  let b (i : Fin k) := 1 - inner ℝ (c i) y.fst
  let t (i : Fin k) := b i ^ p
  have hb (i : Fin k) : 0 < b i := by
    apply sub_pos.mpr
    exact (real_inner_le_norm _ _).trans_lt
      ((mul_le_of_le_one_right (norm_nonneg _) ((WithLp.norm_fst_le E y).trans hy.le)).trans_lt (hc i))
  have hL (i : Fin k × Bool) (v : F) :
      L i v = inner ℝ (c i.1) v.fst + (if i.2 then Real.sqrt (1 - ‖c i.1‖ ^ 2)
        else -Real.sqrt (1 - ‖c i.1‖ ^ 2)) * v.snd := by
    change inner ℝ (c i.1) v.fst + inner ℝ (if i.2 then Real.sqrt (1 - ‖c i.1‖ ^ 2) else -Real.sqrt (1 - ‖c i.1‖ ^ 2)) v.snd = _
    rw [Real.inner_apply]
  have he (i : Fin k × Bool) : 1 - L i y = b i.1 := by simp [hL, hy0, b]
  have hp (i : Fin k × Bool) : 0 < 1 - L i y := by rw [he]; exact hb i.1
  have ht3 (i : Fin k) : b i ^ (p - 1) = t i ^ 3 := by
    unfold t
    rw [← Real.rpow_mul_natCast (hb i).le]
    norm_num [p]
  have ht5 (i : Fin k) : b i ^ (p - 2) = t i ^ 5 := by
    unfold t
    rw [← Real.rpow_mul_natCast (hb i).le]
    norm_num [p]
  refine ⟨t, ?_, ?_, ?_⟩
  · intro i
    refine ⟨Real.rpow_pos_of_pos (hb i) _, ?_⟩
    change b i * (b i ^ p) ^ 2 = 1
    rw [← Real.rpow_mul_natCast (hb i).le, show p * (↑(2 : ℕ) : ℝ) = -1 by norm_num [p],
      Real.rpow_neg_one, mul_inv_cancel₀ (hb i).ne']
  · intro v
    have h := fderiv_potential p q L y hp
    rw [show fderiv ℝ (fun z => ∑ i, q i * (1 - L i z) ^ p) y = 0 from hg] at h
    let V : F := WithLp.toLp 2 (v, 0)
    have hv := DFunLike.congr_fun h.symm V
    apply (mul_eq_zero.mp (show (1/2 : ℝ) * (∑ i, w i * t i ^ 3 * inner ℝ (c i) v) = 0 from ?_)).resolve_left (by norm_num)
    rw [Finset.mul_sum, ← show (∑ i, (q i * (-p * (1 - L i y) ^ (p - 1))) • L i) V = 0 from hv]
    simp only [sum_apply, Fintype.sum_prod_type, Fintype.sum_bool, he, ht3]
    apply Finset.sum_congr rfl
    intro i _
    simp only [V, q, p]
    simp [hL]
    ring
  · intro u hu
    let U : F := WithLp.toLp 2 (u, 0)
    have h := fderiv_fderiv_potential p q L y hp
    have hz : U = 0 := by
      apply hh.injective
      rw [map_zero]
      change fderiv ℝ (fderiv ℝ (fun z => ∑ i, q i * (1 - L i z) ^ p)) y U = 0
      rw [h]
      apply ContinuousLinearMap.ext
      intro v
      change _ = (0 : ℝ)
      rw [← show (3/4 : ℝ) * (∑ i, w i * t i ^ 5 * inner ℝ (c i) u * inner ℝ (c i) v.fst) = 0 by rw [hu, mul_zero], Finset.mul_sum]
      simp only [sum_apply, Fintype.sum_prod_type, Fintype.sum_bool,
        he, ht5]
      apply Finset.sum_congr rfl
      intro i _
      simp only [U, q, p]
      simp [hL]
      ring
    exact congrArg (fun z : F => z.fst) hz

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 →
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R1_H3_R3.H1 := by
  classical
  intro hExt hSad
  have hProject := project
  have hCount :
    let E := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3))
    ∃ D d : ℕ, ∀ (k : ℕ) (w : Fin k → ℝ) (c : Fin k → E), (∀ i, ‖c i‖ < 1) →
      {x : E | ‖x‖ < 1 ∧ ∃ t : Fin k → ℝ,
        (∀ i, 0 < t i ∧ (1 - inner ℝ (c i) x) * t i ^ 2 = 1) ∧
        0 < ∑ i, w i * t i ∧
        0 < ∑ i, w i * t i ^ 5 * (1 - ‖c i‖ ^ 2) ∧
        (∀ v : E, ∑ i, w i * t i ^ 3 * inner ℝ (c i) v = 0) ∧
        (∀ u : E, (∀ v : E, ∑ i, w i * t i ^ 5 * inner ℝ (c i) u * inner ℝ (c i) v = 0) →
          u = 0)}.encard ≤ (D * k ^ d : ℕ) := by
    obtain ⟨A, a, ha⟩ := hExt
    obtain ⟨B, b, hb⟩ := hSad
    refine ⟨A + B, max a b, ?_⟩
    intro k w c hc
    let E := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3))
    let X : Set E := {x : E | ‖x‖ < 1 ∧ ∃ t : Fin k → ℝ,
          (∀ i, 0 < t i ∧ (1 - inner ℝ (c i) x) * t i ^ 2 = 1) ∧
          0 < ∑ i, w i * t i ∧
          0 < ∑ i, w i * t i ^ 5 * (1 - ‖c i‖ ^ 2) ∧
          (∀ v : E, ∑ i, w i * t i ^ 3 * inner ℝ (c i) v = 0) ∧
          (∀ u : E, (∀ v : E, ∑ i, w i * t i ^ 5 * inner ℝ (c i) u * inner ℝ (c i) v = 0) →
            u = 0) ∧
          ((∀ z : E, 0 ≤ (∑ i, w i * t i ^ 5 * (inner ℝ (c i) z) ^ 2)) ∨
            (∀ z : E, (∑ i, w i * t i ^ 5 * (inner ℝ (c i) z) ^ 2) ≤ 0))}
    let Y : Set E := {x : E | ‖x‖ < 1 ∧ ∃ t : Fin k → ℝ,
          (∀ i, 0 < t i ∧ (1 - inner ℝ (c i) x) * t i ^ 2 = 1) ∧
          0 < ∑ i, w i * t i ∧
          0 < ∑ i, w i * t i ^ 5 * (1 - ‖c i‖ ^ 2) ∧
          (∀ v : E, ∑ i, w i * t i ^ 3 * inner ℝ (c i) v = 0) ∧
          (∀ u : E, (∀ v : E, ∑ i, w i * t i ^ 5 * inner ℝ (c i) u * inner ℝ (c i) v = 0) →
            u = 0) ∧
          ((∃ z : E, (∑ i, w i * t i ^ 5 * (inner ℝ (c i) z) ^ 2) < 0) ∧
            (∃ z : E, 0 < (∑ i, w i * t i ^ 5 * (inner ℝ (c i) z) ^ 2)))}
    have hx : X.encard ≤ (A * k ^ a : ℕ) := ha k w c hc
    have hy : Y.encard ≤ (B * k ^ b : ℕ) := hb k w c hc
    by_cases hk : k = 0
    · subst k
      apply le_trans _ (bot_le : (⊥ : ℕ∞) ≤ _)
      rw [show (⊥ : ℕ∞) = (∅ : Set E).encard by simp]
      apply Set.encard_mono
      rintro x ⟨_, t, _, h, _⟩
      simp at h
    have hn : A * k ^ a + B * k ^ b ≤ (A + B) * k ^ max a b := by
      rw [add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hk) (le_max_left _ _)))
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hk) (le_max_right _ _)))
    refine le_trans (Set.encard_mono (b := X ∪ Y) ?_) ((Set.encard_union_le X Y).trans
      ((add_le_add hx hy).trans (by exact_mod_cast hn)))
    rintro x ⟨h, t, ht, hv, hn', hg, hh⟩
    by_cases hq : ((∀ z : E, 0 ≤ (∑ i, w i * t i ^ 5 * (inner ℝ (c i) z) ^ 2)) ∨
            (∀ z : E, (∑ i, w i * t i ^ 5 * (inner ℝ (c i) z) ^ 2) ≤ 0))
    · exact Or.inl ⟨h, t, ht, hv, hn', hg, hh, hq⟩
    · push Not at hq
      exact Or.inr ⟨h, t, ht, hv, hn', hg, hh, hq⟩
  obtain ⟨D, d, hCount⟩ := hCount
  refine ⟨D * 2 ^ d, d, ?_⟩
  intro k w c hc
  let E := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3))
  let F := WithLp 2 (E × ℝ)
  let U (y : F) : ℝ := ∑ i : Fin k × Bool,
    (w i.1 / 2) * (1 - inner ℝ (WithLp.toLp 2 (c i.1,
      if i.2 then Real.sqrt (1 - ‖c i.1‖ ^ 2) else -Real.sqrt (1 - ‖c i.1‖ ^ 2))) y) ^ (-(1 / 2) : ℝ)
  let S := {y : F | ‖y‖ < 1 ∧ y.snd = 0 ∧ fderiv ℝ U y = 0 ∧
    (fderiv ℝ (fderiv ℝ U) y).IsInvertible}
  let K := D * 2 ^ d * k ^ d
  change S.encard ≤ (K : ℕ∞)
  by_contra! h
  have hSucc : ((K + 1 : ℕ) : ℕ∞) ≤ S.encard := by
    rw [Nat.cast_add, Nat.cast_one, ENat.natCast_add_one_le_iff]
    exact h
  obtain ⟨s, hs, hCard⟩ := Set.exists_subset_encard_eq hSucc
  let _ : Fintype s := (Set.finite_of_encard_eq_coe hCard).fintype
  have hy (j : s) := hs j.property
  choose t ht hg hh using fun j : s =>
    hProject k w c hc j.val (hy j).1 (hy j).2.1 (hy j).2.2.1 (hy j).2.2.2
  have hk : 0 < k := by
    by_contra! hz
    have hzero : k = 0 := by omega
    have hne : s.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
      intro hempty
      rw [hempty, Set.encard_empty] at hCard
      exact (Nat.succ_ne_zero K) (by exact_mod_cast hCard.symm))
    obtain ⟨x, hx⟩ := hne
    subst k
    obtain ⟨u, hu⟩ := exists_ne (0 : E)
    exact hu (hh ⟨x, hx⟩ u (by simp))
  let V (j : s) := ∑ i, w i * t j i
  let N (j : s) := ∑ i, w i * t j i ^ 5 * (1 - ‖c i‖ ^ 2)
  obtain ⟨M, hM⟩ := (Set.finite_range (fun j : s => max (-V j) (-N j))).bddAbove
  let a := M + 1
  let W : Fin (k + 1) → ℝ := Fin.cons a w
  let C : Fin (k + 1) → E := Fin.cons 0 c
  have hC : ∀ i, ‖C i‖ < 1 := by
    intro i
    cases i using Fin.cases with
    | zero => simp [C]
    | succ i => simpa [C] using hc i
  have hb := hCount (k + 1) W C hC
  have hNat : D * (k + 1) ^ d ≤ K := by
    calc
      _ ≤ D * (2 * k) ^ d := by gcongr; omega
      _ = K := by simp [K, mul_pow, mul_assoc]
  have hinj : Function.Injective (fun j : s => j.val.fst) := by
    intro i j hij
    apply Subtype.ext
    exact (WithLp.ext_iff 2).mpr (Prod.ext hij ((hy i).2.1.trans (hy j).2.1.symm))
  have hle : s.encard ≤ (K : ℕ∞) := by
    refine le_trans ?_ (hb.trans (by exact_mod_cast hNat))
    refine Function.Embedding.encard_le ⟨fun j => ⟨j.val.fst, ?_⟩,
      fun _ _ he => hinj (congrArg Subtype.val he)⟩
    have hm := hM (Set.mem_range_self j)
    obtain ⟨hv, hn⟩ := max_le_iff.mp hm
    refine ⟨lt_of_le_of_lt (WithLp.norm_fst_le E j.val) (hy j).1,
      Fin.cons 1 (t j), ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simp [C]
      | succ i => simpa [C] using ht j i
    · simp only [Fin.sum_univ_succ, W, Fin.cons_zero, Fin.cons_succ, mul_one]
      change 0 < M + 1 + V j
      linarith
    · simp [Fin.sum_univ_succ, W, C]
      change 0 < M + 1 + N j
      linarith
    · intro v
      simpa [Fin.sum_univ_succ, W, C] using hg j v
    · intro u hu
      apply hh j u
      intro v
      simpa [Fin.sum_univ_succ, W, C] using hu v
  rw [hCard] at hle
  exact (by omega : ¬ K + 1 ≤ K) (by exact_mod_cast hle)

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R1_H3_R3_H1_R1
