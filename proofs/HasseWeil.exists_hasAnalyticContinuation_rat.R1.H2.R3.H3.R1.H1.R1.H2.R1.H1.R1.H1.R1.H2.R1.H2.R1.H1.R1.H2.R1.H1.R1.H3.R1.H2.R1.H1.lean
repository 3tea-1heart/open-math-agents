import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e43b86d078e2356dab086602c17ec7ecbda6f417/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H4.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e43b86d078e2356dab086602c17ec7ecbda6f417/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e43b86d078e2356dab086602c17ec7ecbda6f417/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e43b86d078e2356dab086602c17ec7ecbda6f417/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e43b86d078e2356dab086602c17ec7ecbda6f417/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H4.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e43b86d078e2356dab086602c17ec7ecbda6f417/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e43b86d078e2356dab086602c17ec7ecbda6f417/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e43b86d078e2356dab086602c17ec7ecbda6f417/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e43b86d078e2356dab086602c17ec7ecbda6f417/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e43b86d078e2356dab086602c17ec7ecbda6f417/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e43b86d078e2356dab086602c17ec7ecbda6f417/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean



/-!
# Cyclic cancellation via ordinary convergence at one

Exploit the common logarithmic term of the two Dedekind zeta functions
to rule out vanishing. Finite Fourier inversion then reduces the analytic
input to convergence of ordinary ideal series for characters at one.
-/

open NumberField Filter
open scoped Classical Topology

namespace OctPackPrimesmooth

/-
 Extending unit-norm prime values multiplicatively

For a nonzero ideal use the product over the multiset of prime factors.
The trivial unit group of ideals removes the normalisation ambiguity.
-/

open NumberField UniqueFactorizationMonoid
open scoped Classical

private theorem extendChar :
  ∀ (D : Type) [Field D] [NumberField D] (u : Ideal (𝓞 D) → ℂ),
    (∀ P : Ideal (𝓞 D), Prime P → ‖u P‖ = 1) →
    ∃ c : Ideal (𝓞 D) →*₀ ℂ, (∀ I, ‖c I‖ ≤ 1) ∧
      ∀ P : Ideal (𝓞 D), Prime P → c P = u P := by
  intro D _ _ u hu
  let f := fun I : Ideal (𝓞 D) =>
    if I = 0 then (0 : ℂ) else ((normalizedFactors I).map u).prod
  have hf (I J) : f (I*J) = f I * f J := by
    by_cases hi : I = 0
    · simp [f, hi]
    by_cases hj : J = 0
    · simp [f, hj]
    simp only [f, hi, hj, mul_ne_zero hi hj, ↓reduceIte, normalizedFactors_mul hi hj,
      Multiset.map_add, Multiset.prod_add]
  let c : Ideal (𝓞 D) →*₀ ℂ :=
    { toFun := f
      map_zero' := by simp [f]
      map_one' := by simp only [f, one_ne_zero, ↓reduceIte, normalizedFactors_one, Multiset.map_zero, Multiset.prod_zero]
      map_mul' := hf }
  have hn (s : Multiset (Ideal (𝓞 D))) (hs : ∀ P ∈ s, Prime P) : ‖(s.map u).prod‖ = 1 := by
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons P s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, hu P (hs P (Multiset.mem_cons_self _ _)),
        ih (fun Q hQ => hs Q (Multiset.mem_cons_of_mem hQ)), one_mul]
  refine ⟨c, ?_, ?_⟩
  · intro I
    by_cases h : I = 0
    · rw [h, map_zero, norm_zero]
      exact zero_le_one
    change ‖f I‖ ≤ 1
    unfold f
    rw [if_neg h]
    exact (hn _ (fun P hP => prime_of_normalized_factor P hP)).le
  · intro P hp
    change f P = u P
    unfold f
    rw [if_neg hp.ne_zero, normalizedFactors_irreducible hp.irreducible, normalize_eq]
    simp

/-
 A lower bound for the product of the nontrivial Euler functions

Orthogonality evaluates the sum of the first-order terms over all
nontrivial characters. The errors are at most the squared weights.
-/

namespace EulerFourier

open scoped Classical

private lemma log_bound {z : ℂ} (h : ‖z‖ ≤ 1/2) :
    Real.log ‖1-z‖ ≤ ‖z‖^2 - z.re := by
  have ht := Complex.norm_log_one_add_sub_self_le (z := -z) (by rw [norm_neg]; linarith)
  rw [norm_neg, sub_neg_eq_add, ← sub_eq_add_neg] at ht
  have hi : (1 - ‖z‖)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    linarith
  have hb := (Complex.re_le_norm (Complex.log (1-z) + z)).trans ht
  rw [Complex.add_re, Complex.log_re] at hb
  linarith [mul_le_mul_of_nonneg_left hi (sq_nonneg ‖z‖)]

private lemma ortho {G : Type} [AddCommGroup G] [Fintype G] (g : G) :
    (∑ ψ ∈ (Finset.univ : Finset (AddChar G ℂ)).erase 0, (ψ g).re) =
      (if g = 0 then (Nat.card G : ℝ) else 0) - 1 := by
  have h := AddChar.sum_apply_eq_ite g
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : AddChar G ℂ))] at h
  have e := congrArg Complex.re h
  rw [Complex.add_re, Complex.re_sum] at e
  rw [eq_sub_iff_add_eq, add_comm, Nat.card_eq_fintype_card]
  by_cases hg : g = 0 <;> simpa only [hg, ↓reduceIte, AddChar.zero_apply,
    Complex.one_re, Complex.zero_re, Complex.natCast_re] using e

end EulerFourier

open EulerFourier
open scoped Classical

private theorem fourier :
  ∀ (G I : Type) [AddCommGroup G] [Fintype G]
    (s : Finset I) (a : I → G) (w : I → ℝ) (C : ℝ),
    (∀ i ∈ s, w i ∈ Set.Icc (0 : ℝ) (1/2)) →
    (∑ i ∈ s, w i) - (Nat.card G : ℝ) * (∑ i ∈ s with a i = 0, w i) ≤ C →
    (∑ i ∈ s, (w i)^2) ≤ C →
    let U := (Finset.univ : Finset (AddChar G ℂ)).erase 0
    Real.exp (-(C + (U.card : ℝ)*C)) ≤
      ∏ χ ∈ U, ‖(∏ i ∈ s, (1 - χ (a i) * (w i : ℂ)))⁻¹‖ := by
  intro G I _ _ s a w C hw hsum hsquare
  let U := (Finset.univ : Finset (AddChar G ℂ)).erase 0
  let z := fun (ψ : AddChar G ℂ) (i : I) => ψ (a i) * (w i : ℂ)
  let L := fun ψ i => Real.log ‖1 - z ψ i‖
  have hz (ψ) (i) (hi : i ∈ s) : ‖z ψ i‖ = w i := by
    unfold z
    rw [norm_mul, AddChar.norm_apply, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hw i hi).1]
  have hpart (ψ) : ‖(∏ i ∈ s, (1 - z ψ i))⁻¹‖ = Real.exp (-(∑ i ∈ s, L ψ i)) := by
    rw [norm_inv, norm_prod, Real.exp_neg, Real.exp_sum]
    congr 1
    refine Finset.prod_congr rfl fun i hi => (Real.exp_log (norm_pos_iff.mpr ?_)).symm
    apply sub_ne_zero.mpr
    intro h
    have hx := (hz ψ i hi).trans_le (hw i hi).2
    rw [← h, norm_one] at hx
    norm_num at hx
  have hreal :
      (∑ ψ ∈ U, ∑ i ∈ s, (z ψ i).re) =
      (Nat.card G : ℝ) * (∑ i ∈ s with a i = 0, w i) - ∑ i ∈ s, w i := by
    rw [Finset.sum_comm, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [z, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      ← Finset.sum_mul, U, ortho]
    split <;> ring
  have hall : (∑ ψ ∈ U, ∑ i ∈ s, L ψ i) ≤ C + (U.card : ℝ)*C := by
    have hsingle (ψ) :
        (∑ i ∈ s, L ψ i) ≤ C - (∑ i ∈ s, (z ψ i).re) := by
      refine le_trans ?_ (sub_le_sub hsquare le_rfl)
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i hi => ?_
      have h := log_bound ((hz ψ i hi).trans_le (hw i hi).2)
      rw [hz ψ i hi] at h
      exact h
    refine (Finset.sum_le_sum (s := U) fun ψ _ => hsingle ψ).trans ?_
    rw [Finset.sum_sub_distrib, hreal, Finset.sum_const, nsmul_eq_mul]
    linarith
  change _ ≤ ∏ ψ ∈ U, ‖(∏ i ∈ s, (1 - z ψ i))⁻¹‖
  simp_rw [hpart]
  rw [← Real.exp_sum, Finset.sum_neg_distrib]
  exact Real.exp_le_exp.mpr (neg_le_neg hall)

/-
 Nonzero limits of a finite family

Use the filter that first lets the truncation tend to infinity and then
lets the real parameter decrease to zero. The product of the limiting
norms cannot vanish. Inversion is therefore continuous at every limit.
-/

open Filter Set
open scoped Topology

private theorem preserve :
  ∀ (J : Type) (s : Finset J) (L : J → ℕ → ℝ → ℂ),
    (∀ j ∈ s, ∃ l : ℂ, ∀ ε : ℝ, 0 < ε → ∃ A ∈ Set.Ioc (0 : ℝ) 1,
      ∀ b ∈ Set.Ioc (0 : ℝ) A, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc b A,
        ‖L j n t - l‖ ≤ ε) →
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop,
      c ≤ ∏ j ∈ s, ‖L j n t‖) →
    ∀ j ∈ s, ∃ A ∈ Set.Ioc (0 : ℝ) 1, ∃ c : ℂ, c ≠ 0 ∧
      ∀ b ∈ Set.Ioc (0 : ℝ) A, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc b A,
        ‖(L j n t)⁻¹ / c - 1‖ ≤ 1/2 := by
  intro J s L hl hb j hj
  classical
  choose! l h using hl
  let F := (𝓝[>] (0 : ℝ)).curry (atTop : Filter ℕ)
  have ht (i) (hi : i ∈ s) : Tendsto (fun x : ℝ × ℕ => L i x.2 x.1) F (𝓝 (l i)) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    obtain ⟨A, hA, hlim⟩ := h i hi (ε/2) (half_pos hε)
    unfold F
    rw [eventually_curry_iff]
    filter_upwards [Ioc_mem_nhdsGT hA.1] with t ht
    filter_upwards [hlim t ht] with n hn
    rw [dist_eq_norm]
    exact (hn t ⟨le_rfl, ht.2⟩).trans_lt (half_lt_self hε)
  have hprod := tendsto_finsetProd s (fun i hi => (ht i hi).norm)
  have hn : (∏ i ∈ s, ‖l i‖) ≠ 0 := by
    intro hz
    obtain ⟨c, hc, hlow⟩ := hb
    rw [hz] at hprod
    have hlt := hprod.eventually (gt_mem_nhds hc)
    unfold F at hlt
    rw [eventually_curry_iff] at hlt
    obtain ⟨t, ht1, ht2⟩ := (hlt.and hlow).exists
    obtain ⟨n, hn1, hn2⟩ := (ht1.and ht2).exists
    exact (not_lt.mpr hn2) hn1
  have hj0 : l j ≠ 0 := fun he => hn (Finset.prod_eq_zero hj (norm_eq_zero.mpr he))
  have hcont : ContinuousAt (fun z : ℂ => ‖z⁻¹ / (l j)⁻¹ - 1‖) (l j) :=
    (((continuousAt_id.inv₀ hj0).div_const _).sub continuousAt_const).norm
  have hnear : ∀ᶠ z : ℂ in 𝓝 (l j), ‖z⁻¹ / (l j)⁻¹ - 1‖ < 1/2 :=
    hcont.eventually (gt_mem_nhds (by norm_num [hj0]))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnear
  obtain ⟨A, hA, hlim⟩ := h j hj (ε/2) (half_pos hε)
  refine ⟨A, hA, (l j)⁻¹, inv_ne_zero hj0, ?_⟩
  intro b hb
  filter_upwards [hlim b hb] with n hn
  intro t ht
  apply le_of_lt
  apply hball
  rw [Metric.mem_ball, dist_eq_norm]
  exact (hn t ht).trans_lt (half_lt_self hε)

def H1 : Prop :=
  ∀ (D E : Type) [Field D] [NumberField D] [Field E] [NumberField E]
    [Algebra D E] [IsGalois D E] [IsCyclic Gal(E/D)]
    (a : Ideal (𝓞 D) → Gal(E/D)),
    (∀ P : Ideal (𝓞 D), Prime P → ∃ Q : Ideal (𝓞 E),
        Q.IsMaximal ∧ Q.LiesOver P ∧ ∀ x : 𝓞 E, a P • x - x ^ P.absNorm ∈ Q) →
    ∀ χ : AddChar (Additive Gal(E/D)) ℂ, χ ≠ 0 →
    ∀ (c : Ideal (𝓞 D) →*₀ ℂ), (∀ I, ‖c I‖ ≤ 1) →
    (∀ P : Ideal (𝓞 D), Prime P → c P = χ (Additive.ofMul (a P))) →
    ∃ l : ℂ, Tendsto (fun n : ℕ =>
      ∑ I ∈ ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset), c I * (((I.absNorm : ℝ)⁻¹ : ℝ) : ℂ))
        atTop (𝓝 l)

def H2 : Prop :=
  ∀ (D E : Type) [Field D] [NumberField D] [Field E] [NumberField E]
    [Algebra D E] [IsGalois D E] [IsCyclic Gal(E/D)]
    (a : Ideal (𝓞 D) → Gal(E/D)),
    (∀ P : Ideal (𝓞 D), Prime P → ∃ Q : Ideal (𝓞 E),
        Q.IsMaximal ∧ Q.LiesOver P ∧ ∀ x : 𝓞 E, a P • x - x ^ P.absNorm ∈ Q) →
    let s := fun n : ℕ => ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset.filter Prime)
    let w := fun (t : ℝ) (P : Ideal (𝓞 D)) =>
      (P.absNorm : ℝ)⁻¹ * Real.exp (-(t * Real.log P.absNorm))
    ∃ C : ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop,
      (∑ P ∈ s n, w t P) - (Nat.card Gal(E/D) : ℝ) * (∑ P ∈ s n with a P = 1, w t P) ≤ C ∧
      (∑ P ∈ s n, (w t P)^2) ≤ C

def H3 : Prop :=
  ∀ (D : Type) [Field D] [NumberField D] (u : Ideal (𝓞 D) → ℂ),
    (∀ P : Ideal (𝓞 D), Prime P → ‖u P‖ ≤ 1) →
      let z := fun (t : ℝ) (P : Ideal (𝓞 D)) =>
        u P *
          (((P.absNorm : ℝ)⁻¹ * Real.exp (-(t * Real.log P.absNorm)) : ℝ) : ℂ)
      (∃ A : ℝ, A ∈ Set.Ioc (0 : ℝ) 1 ∧ ∃ c : ℂ, c ≠ 0 ∧
        ∀ b ∈ Set.Ioc (0 : ℝ) A, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc b A,
          ‖(∏ P ∈ ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset.filter Prime),
            (1 - z t P)) / c - 1‖ ≤ 1/2) →
      ∃ B : ℝ, ∀ n : ℕ,
        ‖∑ P ∈ ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset.filter Prime),
          u P * (((P.absNorm : ℝ)⁻¹ : ℝ) : ℂ)‖ ≤ B

def H4 : Prop :=
  ∀ (D : Type) [Field D] [NumberField D] (u : Ideal (𝓞 D) → ℂ),
    ∀ (c : Ideal (𝓞 D) →*₀ ℂ), (∀ I, ‖c I‖ ≤ 1) →
    (∀ P : Ideal (𝓞 D), Prime P → c P = u P) →
    (∃ l : ℂ, Tendsto (fun n : ℕ =>
      ∑ I ∈ ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset), c I * (((I.absNorm : ℝ)⁻¹ : ℝ) : ℂ))
        atTop (𝓝 l)) →
      let z := fun (t : ℝ) (P : Ideal (𝓞 D)) =>
        u P *
          (((P.absNorm : ℝ)⁻¹ * Real.exp (-(t * Real.log P.absNorm)) : ℝ) : ℂ)
      ∃ l : ℂ, ∀ ε : ℝ, 0 < ε → ∃ A ∈ Set.Ioc (0 : ℝ) 1,
        ∀ b ∈ Set.Ioc (0 : ℝ) A, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc b A,
          ‖(∏ P ∈ ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset.filter Prime),
            (1 - z t P))⁻¹ - l‖ ≤ ε

theorem main : H1 → H2 → H3 → H4 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro ordered splitMass sharpen boundary D E _ _ _ _ _ _ _ a ha χ hχ
  letI : CommGroup Gal(E/D) := IsCyclic.commGroup
  let G := Additive Gal(E/D)
  letI : Fintype G := Fintype.ofFinite G
  let U := (Finset.univ : Finset (AddChar G ℂ)).erase 0
  let s := fun n : ℕ => ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset.filter Prime)
  let w := fun (t : ℝ) (P : Ideal (𝓞 D)) =>
    (P.absNorm : ℝ)⁻¹ * Real.exp (-(t * Real.log P.absNorm))
  let L := fun (ψ : AddChar G ℂ) (n : ℕ) (t : ℝ) =>
    (∏ P ∈ s n, (1 - ψ (Additive.ofMul (a P)) * (w t P : ℂ)))⁻¹
  obtain ⟨C, hC⟩ := splitMass D E a ha
  have hb : ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop,
      c ≤ ∏ ψ ∈ U, ‖L ψ n t‖ := by
    refine ⟨Real.exp (-(C + (U.card : ℝ)*C)), Real.exp_pos _, ?_⟩
    filter_upwards [hC, self_mem_nhdsWithin] with t ht ht0
    filter_upwards [ht] with n hn
    have he : (s n).filter (fun P => Additive.ofMul (a P) = (0 : G)) =
        (s n).filter (fun P => a P = 1) := by
      ext P
      simp only [Finset.mem_filter] <;> rfl
    have hm : (∑ P ∈ s n, w t P) - (Nat.card G : ℝ) *
        (∑ P ∈ s n with Additive.ofMul (a P) = (0 : G), w t P) ≤ C := by
      rw [he]
      exact hn.1
    refine fourier G _ (s n) (fun P => Additive.ofMul (a P)) (w t) C ?_ hm hn.2
    intro P hp
    have hP : Prime P := (Finset.mem_filter.mp hp).2
    have h0 := Ideal.absNorm_eq_zero_iff.not.mpr hP.ne_zero
    have h1 := Ideal.absNorm_eq_one_iff.not.mpr (Ideal.isPrime_of_prime hP).ne_top
    have hN : (2 : ℝ) ≤ P.absNorm := by exact_mod_cast (show 2 ≤ P.absNorm by omega)
    have hlog := Real.log_nonneg (show (1 : ℝ) ≤ P.absNorm by linarith)
    have he : Real.exp (-(t * Real.log P.absNorm)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (le_of_lt ht0) hlog))
    refine ⟨by unfold w; positivity, (mul_le_of_le_one_right (by positivity) he).trans ?_⟩
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hN
  have h := preserve _ U L (by
    intro ψ hψ
    let u := fun P => ψ (Additive.ofMul (a P))
    obtain ⟨c, hc, hcp⟩ := extendChar D u (fun P _ => ψ.norm_apply _)
    exact boundary D u c hc hcp (ordered D E a ha ψ (Finset.mem_erase.mp hψ).1 c hc hcp))
    hb χ (Finset.mem_erase.mpr ⟨hχ, Finset.mem_univ _⟩)
  refine sharpen D (fun P => χ (Additive.ofMul (a P))) (fun P _ => (χ.norm_apply _).le) ?_
  simpa only [L, s, w, inv_inv] using h

end OctPackPrimesmooth

open NumberField Filter
open scoped Classical Topology

namespace OctPackRaycompact

open UniqueFactorizationMonoid

def H1 : Prop :=
  ∀ (D E : Type) [Field D] [NumberField D] [Field E] [NumberField E]
    [Algebra D E] [IsGalois D E] [IsCyclic Gal(E/D)]
    (a : Ideal (𝓞 D) → Gal(E/D)),
    (∀ P : Ideal (𝓞 D), Prime P → ∃ Q : Ideal (𝓞 E),
        Q.IsMaximal ∧ Q.LiesOver P ∧ ∀ x : 𝓞 E, a P • x - x ^ P.absNorm ∈ Q) →
    ∀ χ : AddChar (Additive Gal(E/D)) ℂ, χ ≠ 0 →
    ∀ (c : Ideal (𝓞 D) →*₀ ℂ), (∀ I, ‖c I‖ ≤ 1) →
    (∀ P : Ideal (𝓞 D), Prime P → c P = χ (Additive.ofMul (a P))) →
    ∃ M : Ideal (𝓞 D), M ≠ 0 ∧
    let good := fun I : Ideal (𝓞 D) => I ≠ 0 ∧
      ∀ P ∈ (normalizedFactors M).toFinset, ¬ P ∣ I
    let principal := fun x : 𝓞 D => x ≠ 0 ∧ x - 1 ∈ M ∧
      ∀ σ : D →+* ℝ, 0 < σ (x : D)
    (∃ J, good J ∧ c J ≠ 1) ∧ ∀ x, principal x → c (Ideal.span {x}) = 1

end OctPackRaycompact

namespace OctPackDensityrecip

open NumberField Ideal UniqueFactorizationMonoid
open scoped Classical

def H1 : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] [IsCyclic Gal(L/K)]
    (a : Ideal (𝓞 K) → Gal(L/K)),
  (∀ P : Ideal (𝓞 K), Prime P → ∃ Q : Ideal (𝓞 L),
      Q.IsMaximal ∧ Q.LiesOver P ∧ ∀ x : 𝓞 L, a P • x - x ^ P.absNorm ∈ Q) →
  ∀ θ : Gal(L/K) →* ℂ, ∃ m : ℕ, 0 < m ∧
    ∀ x : 𝓞 K, x ≠ 0 → (m : 𝓞 K) ∣ x - 1 → (∀ e : K →+* ℝ, 0 < e (x : K)) →
      ((normalizedFactors (span {x})).map (fun P => θ (a P))).prod = 1

def H2 : Prop :=
  ∀ (D E : Type) [Field D] [NumberField D] [Field E] [NumberField E]
    [Algebra D E] [IsGalois D E] [IsCyclic Gal(E/D)]
    (a : Ideal (𝓞 D) → Gal(E/D)),
    (∀ P : Ideal (𝓞 D), Prime P → ∃ Q : Ideal (𝓞 E),
        Q.IsMaximal ∧ Q.LiesOver P ∧ ∀ x : 𝓞 E, a P • x - x ^ P.absNorm ∈ Q) →
    ∀ χ : AddChar (Additive Gal(E/D)) ℂ, χ ≠ 0 →
    ∀ (c : Ideal (𝓞 D) →*₀ ℂ), (∀ I, ‖c I‖ ≤ 1) →
    (∀ P : Ideal (𝓞 D), Prime P → c P = χ (Additive.ofMul (a P))) →
    ∀ M : Ideal (𝓞 D), M ≠ 0 →
    let good := fun I : Ideal (𝓞 D) => I ≠ 0 ∧
      ∀ P ∈ (normalizedFactors M).toFinset, ¬ P ∣ I
    ∃ J, good J ∧ c J ≠ 1

theorem main : H1 → H2 → OctPackRaycompact.H1 := by
  intro principal witness D E _ _ _ _ _ _ _ a ha χ hχ c hc hp
  let ψ : Gal(E/D) →* ℂ :=
    { toFun := fun x => χ (Additive.ofMul x)
      map_one' := χ.map_zero_eq_one
      map_mul' := fun x y => χ.map_add_eq_mul (Additive.ofMul x) (Additive.ofMul y) }
  obtain ⟨m, hm, hprod⟩ := principal D E a ha ψ
  let M := span {(m : 𝓞 D)}
  have hM : M ≠ 0 := Ideal.span_singleton_eq_bot.not.mpr
    (Nat.cast_ne_zero.mpr hm.ne')
  refine ⟨M, hM, witness D E a ha χ hχ c hc hp M hM, ?_⟩
  rintro x ⟨hx, hd, hpos⟩
  have hs : span {x} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hx
  have eq : (normalizedFactors (span {x})).map c =
      (normalizedFactors (span {x})).map (fun P => ψ (a P)) :=
    Multiset.map_congr rfl (fun P hP => hp P (prime_of_normalized_factor P hP))
  calc
    c (span {x}) = c (normalizedFactors (span {x})).prod := by
      rw [Ideal.prod_normalizedFactors_eq_self hs]
    _ = 1 := by
      rw [map_multiset_prod, eq]
      exact hprod x hx (Ideal.mem_span_singleton.mp hd) hpos

end OctPackDensityrecip

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9e8a71d596fde646be0a7abb6c13e8fd620d805f/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean

namespace PowerCorrection
open NumberField Ideal UniqueFactorizationMonoid
open scoped Classical

def Simultaneous : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] [IsCyclic Gal(L/K)]
    (a : Ideal (𝓞 K) → Gal(L/K)),
  (∀ P : Ideal (𝓞 K), Prime P → ∃ Q : Ideal (𝓞 L),
      Q.IsMaximal ∧ Q.LiesOver P ∧ ∀ x : 𝓞 L, a P • x - x ^ P.absNorm ∈ Q) →
  ∃ d : ℕ, 0 < d ∧ ∀ (m t u v : ℕ), 0 < m → 0 < t → m.Coprime t →
    m.Coprime d → t.Coprime d → u.Coprime m → v.Coprime t →
    ∀ (g : Gal(L/K)) (B : ℕ), 0 < B →
    ∃ Q : Ideal (𝓞 K), Prime Q ∧ Q.absNorm.Coprime B ∧
      ∃ i : ℕ, i.Coprime (Nat.card Gal(L/K)) ∧ a Q = g ^ i ∧
        Q.absNorm ≡ u ^ i [MOD m] ∧ Q.absNorm ≡ v ^ i [MOD t]

def Witness : Prop :=
  ∀ (D E : Type) [Field D] [NumberField D] [Field E] [NumberField E]
    [Algebra D E] [IsGalois D E] [IsCyclic Gal(E/D)]
    (a : Ideal (𝓞 D) → Gal(E/D)),
    (∀ P : Ideal (𝓞 D), Prime P → ∃ Q : Ideal (𝓞 E),
        Q.IsMaximal ∧ Q.LiesOver P ∧ ∀ x : 𝓞 E, a P • x - x ^ P.absNorm ∈ Q) →
    ∀ χ : AddChar (Additive Gal(E/D)) ℂ, χ ≠ 0 →
    ∀ (c : Ideal (𝓞 D) →*₀ ℂ), (∀ I, ‖c I‖ ≤ 1) →
    (∀ P : Ideal (𝓞 D), Prime P → c P = χ (Additive.ofMul (a P))) →
    ∀ M : Ideal (𝓞 D), M ≠ 0 →
    let good := fun I : Ideal (𝓞 D) => I ≠ 0 ∧
      ∀ P ∈ (normalizedFactors M).toFinset, ¬ P ∣ I
    ∃ J, good J ∧ c J ≠ 1

theorem witness (density : Simultaneous) : Witness := by
  intro D E _ _ _ _ _ _ _ a ha χ hχ c _ hp M hM good
  let ψ : Gal(E/D) →* ℂ :=
    { toFun := fun x => χ (Additive.ofMul x)
      map_one' := χ.map_zero_eq_one
      map_mul' := fun x y => χ.map_add_eq_mul (Additive.ofMul x) (Additive.ofMul y) }
  have hψ : ∃ x, ψ x ≠ 1 := by
    by_contra! h
    apply hχ
    exact AddChar.ext _ _ fun x => h x.toMul
  obtain ⟨g, hg⟩ := hψ
  obtain ⟨d, _, hprime⟩ := density D E a ha
  obtain ⟨P, hP, hc, i, hi, he, _, _⟩ :=
    hprime 1 1 1 1 one_pos one_pos (by simp) (by simp) (by simp) (by simp) (by simp)
      g M.absNorm (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hM))
  obtain ⟨j, hj⟩ :=
    exists_pow_eq_self_of_coprime (x := g) (hi.of_dvd_right (orderOf_dvd_natCard g))
  have hpg : a P ^ j = g := by rw [he]; exact hj
  refine ⟨P, ⟨hP.ne_zero, ?_⟩, ?_⟩
  · intro F hF hd
    have hf := Multiset.mem_toFinset.mp hF
    have hpr : Prime F := prime_of_normalized_factor F hf
    have hdiv : P ∣ M :=
      (hpr.irreducible.dvd_symm hP.irreducible hd).trans (dvd_of_mem_normalizedFactors hf)
    have hdN := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hdiv)
    have hdiv1 := Nat.dvd_gcd (dvd_refl P.absNorm) hdN
    rw [hc.gcd_eq_one] at hdiv1
    have h1 : P.absNorm = 1 := Nat.eq_one_of_dvd_one hdiv1
    exact hP.not_isUnit (Ideal.isUnit_iff.mpr (Ideal.absNorm_eq_one_iff.mp h1))
  · rw [hp P hP]
    intro h
    change ψ (a P) = 1 at h
    apply hg
    rw [← hpg, map_pow, h, one_pow]

end PowerCorrection

namespace OctPackEulerdisc

/-!
# Replacing the smoothing by a sharp prime cutoff

Control the change of the partial logarithm by the quadratic error and
a continuous branch on a disc. A dyadic estimate then bounds the cost
of changing the weights at the reciprocal logarithmic scale.
-/

open NumberField Filter
open scoped Classical Topology

/-
 A uniform smoothed Chebyshev bound

The weight decreases with the norm. Each rational prime has at most
[ D : ℚ ] primes above it, so we may estimate over rational primes.
Chebyshev's estimate on each dyadic interval gives a geometric series.
The initial factor t cancels the loss in summing that series.
-/

namespace EulerWeight

open NumberField Ideal Set
open scoped Classical

private noncomputable def weight (t : ℝ) (x : ℝ) : ℝ :=
  t * (1 + Real.log x) * (x⁻¹ * Real.exp (-(t * Real.log x)))

private lemma nonneg (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : 1 ≤ x) :
    0 ≤ weight t x := by
  have hl := Real.log_nonneg hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  unfold weight
  positivity

private lemma anti (t : ℝ) (ht : 0 < t) (x y : ℝ) (hx : 1 ≤ x) (hxy : x ≤ y) :
    weight t y ≤ weight t x := by
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have hy' := hx'.trans_le hxy
  have hratio := (one_le_div hx').mpr hxy
  have hlog := Real.log_le_sub_one_of_pos (div_pos hy' hx')
  rw [Real.log_div hy'.ne' hx'.ne'] at hlog
  have h : (1 + Real.log y) * y⁻¹ ≤ (1 + Real.log x) * x⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ hy']
    have hm := mul_nonneg (Real.log_nonneg hx) (sub_nonneg.mpr hratio)
    rw [div_eq_mul_inv] at hm hlog
    nlinarith
  have he : Real.exp (-(t * Real.log y)) ≤ Real.exp (-(t * Real.log x)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (Real.log_le_log hx' hxy) ht.le))
  unfold weight
  rw [mul_assoc t, ← mul_assoc (1 + Real.log y), mul_assoc t, ← mul_assoc (1 + Real.log x)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul h he (Real.exp_pos _).le
      (mul_nonneg (add_nonneg zero_le_one (Real.log_nonneg hx)) (inv_nonneg.mpr hx'.le))) ht.le

private lemma log_two : 1/2 ≤ Real.log 2 := by
  simpa only [show 1 - (2 : ℝ)⁻¹ = 1/2 by norm_num] using
    Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)

private lemma ratio (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
    t ≤ 3 * (1 - Real.exp (-(t * Real.log 2))) := by
  have hl := log_two
  have ht' := ht.1
  let q := Real.exp (-(t * Real.log 2))
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg ht'.le (by linarith)))
  have hq : q * (t / 2 + 1) ≤ 1 := by
    calc
      _ ≤ q * Real.exp (t * Real.log 2) := mul_le_mul_of_nonneg_left
        (le_trans (by nlinarith [mul_le_mul_of_nonneg_left hl ht'.le])
          (Real.add_one_le_exp _)) hq0
      _ = 1 := by unfold q; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  change t ≤ 3 * (1 - q)
  nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hq1)]

private lemma shell (t : ℝ) (ht : 0 < t) (k : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 2^k < p ∧ p ≤ 2^(k+1)) :
    ∑ p ∈ s, weight t p ≤ 6 * Real.log 4 * t * Real.exp (-(t * Real.log 2)) ^ k := by
  let q := Real.exp (-(t * Real.log 2))
  let x : ℝ := 2^k
  have hx : 0 < x := by unfold x; positivity
  have hq : 0 < q := Real.exp_pos _
  have hlog :
      ∑ p ∈ s, Real.log p ≤ Real.log 4 * (2^(k+1) : ℝ) := by
    have hsub : s ⊆ Nat.primesLE (2^(k+1)) := fun p hp =>
      Nat.mem_primesLE.mpr ⟨(hs p hp).2.2, (hs p hp).1⟩
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun p _ _ => Real.log_natCast_nonneg p)) ?_
    rw [← Chebyshev.theta_eq_sum_primesLE_log]
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      (Chebyshev.theta_le_log4_mul_x (x := ((2^(k+1) : ℕ) : ℝ)) (by positivity))
  let c := 3*t * (x⁻¹ * q^k)
  have hw (p) (hp : p ∈ s) : weight t p ≤ c * Real.log p := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hs p hp).1.two_le
    have hxp : x ≤ p := by unfold x; exact_mod_cast (hs p hp).2.1.le
    have hlogp := (Real.log_le_log (by norm_num) hp2)
    have hlog3 : 1 + Real.log p ≤ 3 * Real.log p := by linarith [log_two]
    have he : Real.exp (-(t * Real.log p)) ≤ q^k := by
      calc
        _ ≤ Real.exp (-(t * Real.log x)) := Real.exp_le_exp.mpr
          (neg_le_neg (mul_le_mul_of_nonneg_left (Real.log_le_log hx hxp) ht.le))
        _ = q^k := by
          unfold q x
          rw [Real.log_pow, ← Real.exp_nat_mul]
          congr 1
          ring
    calc
      _ ≤ t * (3 * Real.log p) * (x⁻¹ * q^k) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hlog3 ht.le)
          (mul_le_mul (inv_anti₀ hx hxp) he (Real.exp_pos _).le (by positivity))
        · positivity
        · exact mul_nonneg ht.le (mul_nonneg (by norm_num) (Real.log_natCast_nonneg p))
      _ = _ := by unfold c; ring
  calc
    _ ≤ ∑ p ∈ s, c * Real.log p := Finset.sum_le_sum hw
    _ = c * ∑ p ∈ s, Real.log p := (Finset.mul_sum _ _ _).symm
    _ ≤ c * (Real.log 4 * 2^(k+1)) := mul_le_mul_of_nonneg_left hlog (by unfold c; positivity)
    _ = _ := by
      rw [pow_succ]
      unfold c q x
      field_simp
      <;> ring

private lemma rational_bound (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    ∑ p ∈ s, weight t p ≤ 18 * Real.log 4 := by
  let q := Real.exp (-(t * Real.log 2))
  have hq : 0 < q := Real.exp_pos _
  have h4 := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)
  have aux (k : ℕ) : ∀ U : Finset ℕ, (∀ p ∈ U, p.Prime ∧ p ≤ 2^k) →
      ∑ p ∈ U, weight t p ≤ 18 * Real.log 4 * (1 - q^k) := by
    induction k with
    | zero =>
      intro U hu
      have hempty : U = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro p hp
        exact (hu p hp).1.one_lt.not_ge (by simpa using (hu p hp).2)
      simp [hempty]
    | succ k ih =>
      intro U hu
      rw [← Finset.sum_filter_add_sum_filter_not U (fun p => p ≤ 2^k)]
      have hlo := ih (U.filter (fun p => p ≤ 2^k)) (fun p hp =>
        ⟨(hu p (Finset.mem_filter.mp hp).1).1, (Finset.mem_filter.mp hp).2⟩)
      have hhi := shell t ht.1 k (U.filter (fun p => ¬ p ≤ 2^k)) (fun p hp =>
        ⟨(hu p (Finset.mem_filter.mp hp).1).1, lt_of_not_ge (Finset.mem_filter.mp hp).2,
          (hu p (Finset.mem_filter.mp hp).1).2⟩)
      refine (add_le_add hlo hhi).trans ?_
      have hr : t ≤ 3 * (1 - q) := ratio t ht
      have hr' := mul_le_mul_of_nonneg_left hr
        (show 0 ≤ 6 * Real.log 4 * q^k by positivity)
      change 18 * Real.log 4 * (1 - q^k) + 6 * Real.log 4 * t * q^k ≤ _
      rw [pow_succ]
      linarith
  let k := s.sup id
  have h := aux k s (fun p hp => ⟨hs p hp,
    (show p ≤ k from Finset.le_sup (f := id) hp).trans k.lt_two_pow_self.le⟩)
  exact h.trans (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity)))

variable (D : Type) [Field D] [NumberField D]

private lemma placeCount (p : Ideal ℤ) [p.IsMaximal] :
    Fintype.card (p.primesOver (𝓞 D)) ≤ Module.finrank ℤ (𝓞 D) := by
  rw [← Ideal.sum_ramification_inertia_eq_finrank p (𝓞 D)]
  calc
    _ = ∑ _ : p.primesOver (𝓞 D), (1 : ℕ) := by simp
    _ ≤ _ := Finset.sum_le_sum (fun P _ =>
      Nat.mul_pos (P.val.ramificationIdx_pos ℤ) (P.val.inertiaDeg_pos ℤ))

private noncomputable def below (P : Ideal (𝓞 D)) := (P.under ℤ).absNorm

theorem bound : ∃ C : ℝ, ∀ s : Finset (Ideal (𝓞 D)), (∀ P ∈ s, Prime P) →
    ∀ t ∈ Ioc (0 : ℝ) 1, ∑ P ∈ s, weight t P.absNorm ≤ C := by
  let d := Module.finrank ℤ (𝓞 D)
  refine ⟨(d : ℝ) * (18 * Real.log 4), ?_⟩
  intro s hs t ht
  have him : ∀ P ∈ s, below D P ∈ s.image (below D) := fun _ h => Finset.mem_image_of_mem _ h
  have hp (p) (h : p ∈ s.image (below D)) : p.Prime := by
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp h
    letI : P.IsPrime := Ideal.isPrime_of_prime (hs P hP)
    letI : NeZero P := ⟨(hs P hP).ne_zero⟩
    exact Nat.absNorm_under_prime P
  rw [← Finset.sum_fiberwise_of_maps_to him]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (rational_bound t ht (s.image (below D)) hp)
    (Nat.cast_nonneg d))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro p hps
  have hprime := hp p hps
  letI : (span {(p : ℤ)}).IsMaximal :=
    (Nat.prime_iff_prime_int.mp hprime).isMaximal_span_singleton
  let U := s.filter (fun P => below D P = p)
  have hoverPrime (P) (hP : P ∈ U) : P.IsPrime ∧ P.LiesOver (span {(p : ℤ)}) := by
    obtain ⟨hsP, he⟩ := Finset.mem_filter.mp hP
    rw [← he]
    exact ⟨Ideal.isPrime_of_prime (hs P hsP), Int.liesOver_span_absNorm P⟩
  have hc : U.card ≤ d := by
    let j : U → (span {(p : ℤ)}).primesOver (𝓞 D) := fun P => ⟨P.val, hoverPrime _ P.property⟩
    have hi : Function.Injective j := by
      intro x y h
      exact Subtype.ext (congrArg (fun z : (span {(p : ℤ)}).primesOver (𝓞 D) => z.val) h)
    rw [← Fintype.card_coe]
    exact (Fintype.card_le_of_injective j hi).trans (placeCount D _)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hprime.pos
  have hw (P) (hP : P ∈ U) : weight t P.absNorm ≤ weight t p := by
    obtain ⟨hpP, hov⟩ := hoverPrime P hP
    have he := Nat.pow_le_pow_right hprime.pos (show 1 ≤ P.inertiaDeg ℤ from P.inertiaDeg_pos ℤ)
    rw [pow_one, Ideal.pow_inertiaDeg p P] at he
    exact anti t ht.1 _ _ hp1 (Nat.cast_le.mpr he)
  calc
    _ ≤ ∑ _ ∈ U, weight t p := Finset.sum_le_sum hw
    _ = (U.card : ℝ) * weight t p := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (nonneg t ht.1 p hp1)

end EulerWeight

/-
 A finite Euler product in a disc

The sum of the factor logarithms and a single logarithm of the product
differ by an integral period. This period is constant on a real interval.
The linear term of each factor logarithm has quadratic error.
-/

namespace EulerDisc

open Set

private lemma variation (b A : ℝ) (hb : b ≤ A) (c : ℂ) (hc : c ≠ 0) (L : ℝ → ℂ)
    (hL : ContinuousOn L (Icc b A))
    (h : ∀ t ∈ Icc b A, ‖Complex.exp (L t) / c - 1‖ ≤ 1/2) :
    ‖L b - L A‖ ≤ 2 := by
  let q := fun t => Complex.exp (L t) / c
  have hq (t) (ht : t ∈ Icc b A) : q t ∈ Complex.slitPlane := by
    have hx : ‖q t - 1‖ < 1 := (h t ht).trans_lt (by norm_num)
    simpa only [show 1 + (q t - 1) = q t by abel] using Complex.mem_slitPlane_of_norm_lt_one hx
  have hlog (t) (ht : t ∈ Icc b A) : ‖Complex.log (q t)‖ ≤ 1 := by
    have hx : ‖q t - 1‖ ≤ 1/2 := h t ht
    have hy := Complex.norm_log_one_add_half_le_self hx
    rw [show 1 + (q t - 1) = q t by abel] at hy
    linarith
  let f := fun t => L t - (Complex.log (q t) + Complex.log c)
  have hcont : ContinuousOn f (Icc b A) :=
    hL.sub (((hL.cexp.div_const c).clog hq).add continuousOn_const)
  let T := AddSubgroup.zmultiples (2 * Real.pi * Complex.I)
  have hT : IsDiscrete (T : Set ℂ) :=
    isDiscrete_iff_discreteTopology.mpr (NormedSpace.discreteTopology_zmultiples _)
  have hmap : MapsTo f (Icc b A) (T : Set ℂ) := by
    intro t ht
    have hft : Complex.exp (f t) = 1 := by
      unfold f
      rw [Complex.exp_sub, Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hq t ht)),
        Complex.exp_log hc, show q t * c = Complex.exp (L t) from div_mul_cancel₀ _ hc,
        div_self (Complex.exp_ne_zero _)]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hft
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, by rw [zsmul_eq_mul, hk]⟩
  have hb' : b ∈ Icc b A := ⟨le_rfl, hb⟩
  have ha' : A ∈ Icc b A := ⟨hb, le_rfl⟩
  have he := isPreconnected_Icc.constant_of_mapsTo hT hcont hmap hb' ha'
  have hdiff : L b - L A = Complex.log (q b) - Complex.log (q A) := by
    unfold f at he
    linear_combination he
  rw [hdiff]
  exact (norm_sub_le _ _).trans (by linarith [hlog b hb', hlog A ha'])

private lemma error (x : ℂ) (hx : ‖x‖ ≤ 1/2) : ‖Complex.log (1-x) + x‖ ≤ ‖x‖^2 := by
  have h := Complex.norm_log_one_add_sub_self_le
    (z := -x) (by rw [norm_neg]; linarith)
  rw [norm_neg, sub_neg_eq_add, ← sub_eq_add_neg] at h
  have hi : (1 - ‖x‖)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    linarith
  exact h.trans (by nlinarith [mul_le_mul_of_nonneg_left hi (sq_nonneg ‖x‖)])

theorem linearise (ι : Type) (s : Finset ι) (z : ℝ → ι → ℂ) (r : ι → ℝ)
    (b A : ℝ) (hb : b ≤ A) (c : ℂ) (hc : c ≠ 0)
    (hz : ∀ i ∈ s, ContinuousOn (fun t => z t i) (Icc b A) ∧
      r i ≤ 1/2 ∧ ∀ t ∈ Icc b A, ‖z t i‖ ≤ r i)
    (hp : ∀ t ∈ Icc b A, ‖(∏ i ∈ s, (1 - z t i)) / c - 1‖ ≤ 1/2) :
    ‖(∑ i ∈ s, z b i) - ∑ i ∈ s, z A i‖ ≤ 2 + 2 * ∑ i ∈ s, (r i)^2 := by
  let L := fun t => ∑ i ∈ s, Complex.log (1 - z t i)
  let Z := fun t => ∑ i ∈ s, z t i
  have hhalf (i) (hi : i ∈ s) (t) (ht : t ∈ Icc b A) : ‖z t i‖ ≤ 1/2 :=
    ((hz i hi).2.2 t ht).trans (hz i hi).2.1
  have hslit (i) (hi : i ∈ s) (t) (ht : t ∈ Icc b A) : 1 - z t i ∈ Complex.slitPlane := by
    rw [sub_eq_add_neg]
    exact Complex.mem_slitPlane_of_norm_lt_one (by rw [norm_neg]; linarith [hhalf i hi t ht])
  have hL : ContinuousOn L (Icc b A) :=
    continuousOn_finsetSum _ fun i hi =>
      (continuousOn_const.sub (hz i hi).1).clog (hslit i hi)
  have he (t) (ht : t ∈ Icc b A) : Complex.exp (L t) = ∏ i ∈ s, (1 - z t i) := by
    rw [show L t = ∑ i ∈ s, Complex.log (1 - z t i) from rfl, Complex.exp_sum]
    exact Finset.prod_congr rfl fun i hi => Complex.exp_log (Complex.slitPlane_ne_zero (hslit i hi t ht))
  have hv := variation b A hb c hc L hL (fun t ht => by rw [he t ht]; exact hp t ht)
  have herr (t) (ht : t ∈ Icc b A) : ‖L t + Z t‖ ≤ ∑ i ∈ s, (r i)^2 := by
    unfold L Z
    rw [← Finset.sum_add_distrib]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi =>
      (error _ (hhalf i hi t ht)).trans
        (pow_le_pow_left₀ (norm_nonneg _) ((hz i hi).2.2 t ht) 2))
  change ‖Z b - Z A‖ ≤ _
  rw [show Z b - Z A = (L b + Z b) - (L A + Z A) - (L b - L A) by abel]
  exact (norm_sub_le _ _).trans (by
    linarith [norm_sub_le (L b + Z b) (L A + Z A), herr b ⟨le_rfl, hb⟩, herr A ⟨hb, le_rfl⟩])

end EulerDisc

/-
 Passing from exponential smoothing to a cutoff

Take the smoothing parameter to be the reciprocal logarithm of the
cutoff. The difference of the weights on either side of the cutoff is
bounded by a constant times the differentiated weight. At parameter
one the same estimate controls the squared reciprocal norms.
-/

namespace EulerCut

open Set Filter

private noncomputable def w (x : ℕ) (t : ℝ) : ℝ :=
  (x : ℝ)⁻¹ * Real.exp (-(t * Real.log x))

private lemma pos (x : ℕ) (t : ℝ) : 0 ≤ w x t := by
  unfold w
  positivity

private lemma compare (x n : ℕ) (hx : 2 ≤ x) (hn : 0 < (n : ℝ))
    (t : ℝ) (ht : 0 < t) (he : t * Real.log n = 1) :
    |(if x ≤ n then (x : ℝ)⁻¹ else 0) - w x t| ≤
      Real.exp 1 * (t * (1 + Real.log x) * w x t) := by
  have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ x by linarith)
  let y := t * Real.log x
  have hy : 0 ≤ y := mul_nonneg ht.le hl
  have he' : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr (by norm_num)
  have hw := pos x t
  have hty : y ≤ t * (1 + Real.log x) := by unfold y; linarith
  by_cases hxn : x ≤ n
  · have hy1 : y ≤ 1 := by
      calc
        _ ≤ t * Real.log n := mul_le_mul_of_nonneg_left
          (Real.log_le_log (by linarith) (Nat.cast_le.mpr hxn)) ht.le
        _ = _ := he
    have he0 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy)
    have hw0 : w x t ≤ (x : ℝ)⁻¹ := mul_le_of_le_one_right (by positivity) he0
    rw [if_pos hxn, abs_of_nonneg (sub_nonneg.mpr hw0)]
    have hi : (x : ℝ)⁻¹ ≤ Real.exp 1 * w x t := by
      change _ ≤ Real.exp 1 * ((x : ℝ)⁻¹ * Real.exp (-y))
      rw [mul_left_comm, ← Real.exp_add]
      exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr (by linarith))
    calc
      _ = (x : ℝ)⁻¹ * (1 - Real.exp (-y)) := by unfold w y; ring
      _ ≤ (x : ℝ)⁻¹ * y := mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp (-y)]) (by positivity)
      _ ≤ (Real.exp 1 * w x t) * (t * (1 + Real.log x)) :=
        mul_le_mul hi hty hy (mul_nonneg (Real.exp_pos _).le hw)
      _ = _ := by ring
  · have hy1 : 1 ≤ y := by
      rw [← he]
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log hn (Nat.cast_le.mpr (le_of_not_ge hxn))) ht.le
    rw [if_neg hxn, zero_sub, abs_neg, abs_of_nonneg hw]
    exact (le_mul_of_one_le_left hw (hy1.trans hty)).trans
      (le_mul_of_one_le_left (mul_nonneg (hy.trans hty) hw) he')

theorem sharpen (ι : Type) (s : ℕ → Finset ι) (N : ι → ℕ) (u : ι → ℂ)
    (hs : ∀ n, ∀ i ∈ s n, 2 ≤ N i ∧ ‖u i‖ ≤ 1)
    (hnest : ∀ m n : ℕ, m ≤ n → (s n).filter (fun i => N i ≤ m) = s m)
    (C : ℝ) (hc : ∀ n : ℕ, ∀ t ∈ Ioc (0 : ℝ) 1,
      ∑ i ∈ s n, t * (1 + Real.log (N i)) * w (N i) t ≤ C)
    (A : ℝ) (hA : A ∈ Ioc (0 : ℝ) 1)
    (hd : ∀ b ∈ Ioc (0 : ℝ) A, ∀ᶠ n : ℕ in atTop,
      ‖(∑ i ∈ s n, u i * (w (N i) b : ℂ)) - ∑ i ∈ s n, u i * (w (N i) A : ℂ)‖ ≤
        2 + 2 * ∑ i ∈ s n, ((N i : ℝ)⁻¹)^2) :
    ∃ B : ℝ, ∀ n : ℕ, ‖∑ i ∈ s n, u i * (((N i : ℝ)⁻¹ : ℝ) : ℂ)‖ ≤ B := by
  let Z := fun k t => ∑ i ∈ s k, u i * (w (N i) t : ℂ)
  have hmass (k : ℕ) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
      ∑ i ∈ s k, w (N i) t ≤ C / t := by
    rw [le_div_iff₀' ht.1, Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum ?_) (hc k t ht)
    intro i hi
    have h2 : (2 : ℝ) ≤ N i := by exact_mod_cast (hs k i hi).1
    have hl := Real.log_nonneg (show (1 : ℝ) ≤ N i by linarith)
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right ht.1.le (le_add_of_nonneg_right hl)) (pos _ _)
  have hsquare (k : ℕ) : ∑ i ∈ s k, ((N i : ℝ)⁻¹)^2 ≤ C := by
    have hh := hmass k 1 ⟨zero_lt_one, le_rfl⟩
    rw [div_one] at hh
    refine le_trans (Finset.sum_le_sum ?_) hh
    intro i hi
    have h2 : (2 : ℝ) ≤ N i := by exact_mod_cast (hs k i hi).1
    rw [w, one_mul, Real.exp_neg, Real.exp_log (by linarith), sq]
  have hanchor (k : ℕ) : ‖Z k A‖ ≤ C / A := by
    refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum ?_) (hmass k A hA))
    intro i hi
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pos _ _)]
    exact mul_le_of_le_one_left (pos _ _) (hs k i hi).2
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.exp A⁻¹)
  let B := ∑ i ∈ s m, (N i : ℝ)⁻¹
  refine ⟨max B (Real.exp 1 * C + (2 + 2*C) + C/A), fun n => ?_⟩
  by_cases hn : n ≤ m
  · apply le_max_of_le_left
    rw [← hnest n m hn]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (Finset.sum_le_sum ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ (s m))
        (f := fun i => (N i : ℝ)⁻¹) (fun _ _ _ => by positivity))
    intro i hi
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (by positivity) (hs m i (Finset.mem_filter.mp hi).1).2
  apply le_max_of_le_right
  have hlarge := hm.trans_le (Nat.cast_le.mpr (le_of_not_ge hn))
  have hnpos := (Real.exp_pos _).trans hlarge
  have hl : A⁻¹ < Real.log n := by
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hlarge
  have hlog := (inv_pos.mpr hA.1).trans hl
  let b := (Real.log n)⁻¹
  have hb : b ∈ Ioc (0 : ℝ) A := ⟨inv_pos.mpr hlog, by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hA.1) hl.le⟩
  obtain ⟨k, hnk, hk⟩ := ((eventually_ge_atTop n).and (hd b hb)).exists
  have hz : ‖Z k b‖ ≤ (2 + 2*C) + C / A := by
    have hdiff : ‖Z k b - Z k A‖ ≤ 2 + 2*C := hk.trans (by linarith [hsquare k])
    exact (norm_le_norm_sub_add (Z k b) (Z k A)).trans (add_le_add hdiff (hanchor k))
  have herr :
      ‖(∑ i ∈ s n, u i * (((N i : ℝ)⁻¹ : ℝ) : ℂ)) - Z k b‖ ≤ Real.exp 1 * C := by
    unfold Z
    rw [← hnest n k hnk, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hc k b ⟨hb.1, hb.2.trans hA.2⟩)
      (Real.exp_pos _).le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    let y : ℝ := if N i ≤ n then (N i : ℝ)⁻¹ else 0
    have hy : (if N i ≤ n then u i * (((N i : ℝ)⁻¹ : ℝ) : ℂ) else 0) = u i * (y : ℂ) := by
      unfold y
      split <;> simp
    rw [hy, ← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hs k i hi).2).trans
      (compare (N i) n (hs k i hi).1 hnpos b hb.1 (inv_mul_cancel₀ hlog.ne'))
  exact (norm_le_norm_sub_add _ (Z k b)).trans ((add_le_add herr hz).trans_eq
    (by ring))

end EulerCut

theorem prove : OctPackPrimesmooth.H3 := by
  intro D _ _ u hu
  dsimp only
  intro hdisc
  let s := fun n : ℕ => ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset.filter Prime)
  let N := fun P : Ideal (𝓞 D) => P.absNorm
  let z := fun (t : ℝ) (P : Ideal (𝓞 D)) =>
    u P * (((N P : ℝ)⁻¹ * Real.exp (-(t * Real.log (N P))) : ℝ) : ℂ)
  have hp (n : ℕ) (P : Ideal (𝓞 D)) (h : P ∈ s n) : Prime P := (Finset.mem_filter.mp h).2
  have hspec (n : ℕ) (P : Ideal (𝓞 D)) (h : P ∈ s n) : 2 ≤ N P ∧ ‖u P‖ ≤ 1 := by
    have h0 := Ideal.absNorm_eq_zero_iff.not.mpr (hp n P h).ne_zero
    have h1 := Ideal.absNorm_eq_one_iff.not.mpr (Ideal.isPrime_of_prime (hp n P h)).ne_top
    exact ⟨show 2 ≤ P.absNorm by omega, hu P (hp n P h)⟩
  have nested (m n : ℕ) (h : m ≤ n) : (s n).filter (fun i => N i ≤ m) = s m := by
    ext P
    simp only [s, N, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    exact ⟨fun z => ⟨z.2, z.1.2⟩, fun z => ⟨⟨z.1.trans h, z.2⟩, z.1⟩⟩
  obtain ⟨A, hA, c, hc, ht⟩ := hdisc
  obtain ⟨C, hC⟩ := EulerWeight.bound D
  refine EulerCut.sharpen _ s N u hspec nested C (fun n => hC (s n) (hp n)) A hA ?_
  intro b hb
  filter_upwards [ht b hb] with n hn
  refine EulerDisc.linearise _ (s n) z (fun P => (N P : ℝ)⁻¹) b A hb.2 c hc ?_ hn
  intro P hP
  obtain ⟨hNp, hu⟩ := hspec n P hP
  have hN : (2 : ℝ) ≤ N P := by exact_mod_cast hNp
  refine ⟨by unfold z; fun_prop, ?_, ?_⟩
  · rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hN
  intro t htb
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ N P by linarith)
  have he : Real.exp (-(t * Real.log (N P))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (hb.1.le.trans htb.1) hlog))
  unfold z
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_left (by positivity) hu).trans
    (mul_le_of_le_one_right (by positivity) he)

end OctPackEulerdisc

namespace CyclicInputsRecipanchor

open NumberField Ideal UniqueFactorizationMonoid
open scoped Classical

def H1 : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] [IsCyclic Gal(L/K)]
    (a : Ideal (𝓞 K) → Gal(L/K)),
  (∀ P : Ideal (𝓞 K), Prime P → ∃ Q : Ideal (𝓞 L),
      Q.IsMaximal ∧ Q.LiesOver P ∧ ∀ x : 𝓞 L, a P • x - x ^ P.absNorm ∈ Q) →
  let n := Nat.card Gal(L/K)
  ∃ (N : ℕ) (A : Type) (_ : CommGroup A) (_ : Finite A) (r : Ideal (𝓞 K) → A),
    0 < N ∧ Nat.card A = n ∧
    let good := fun P : Ideal (𝓞 K) => Prime P ∧ P.absNorm.Coprime N
    Subgroup.closure (r '' {P | good P}) = ⊤ ∧
    (∀ x : 𝓞 K, x ≠ 0 → (N : 𝓞 K) ∣ x - 1 → (∀ e : K →+* ℝ, 0 < e (x : K)) →
      ((normalizedFactors (span {x})).map r).prod = 1) ∧
    ∀ P, good P → ∀ m : ℕ, 1 < m → m.Coprime N → m.Coprime P.absNorm →
      (∀ k : ℕ, P.absNorm ^ k ≡ 1 [MOD m] → n ∣ k) →
    ∃ B : ℕ, 0 < B ∧
      ∀ Q : Ideal (𝓞 K), Prime Q → Q.absNorm.Coprime B →
      ∀ k : ℕ, a Q = a P ^ k → Q.absNorm ≡ P.absNorm ^ k [MOD m] → r Q = r P ^ k

def H2 : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] [IsCyclic Gal(L/K)]
    (a : Ideal (𝓞 K) → Gal(L/K)),
  (∀ P : Ideal (𝓞 K), Prime P → ∃ Q : Ideal (𝓞 L),
      Q.IsMaximal ∧ Q.LiesOver P ∧ ∀ x : 𝓞 L, a P • x - x ^ P.absNorm ∈ Q) →
  ∃ d : ℕ, 0 < d ∧ ∀ (m t u v : ℕ), 0 < m → 0 < t → m.Coprime t →
    m.Coprime d → t.Coprime d → u.Coprime m → v.Coprime t →
    ∀ (g : Gal(L/K)) (B : ℕ), 0 < B →
    ∃ Q : Ideal (𝓞 K), Prime Q ∧ Q.absNorm.Coprime B ∧
      ∃ i : ℕ, i.Coprime (Nat.card Gal(L/K)) ∧ a Q = g ^ i ∧
        Q.absNorm ≡ u ^ i [MOD m] ∧ Q.absNorm ≡ v ^ i [MOD t]

def H3 : Prop :=
  ∀ (q n B : ℕ), 1 < q → 0 < n → 0 < B →
    ∃ m : ℕ, 1 < m ∧ m.Coprime B ∧ m.Coprime q ∧ ∀ k : ℕ, q ^ k ≡ 1 [MOD m] → n ∣ k

def H4 : Prop :=
  ∀ (I G A : Type) [Group G] [Finite G] [CommGroup A] [Finite A],
    Nat.card A = Nat.card G → ∀ (a : I → G) (r : I → A) (good : I → Prop) (P : I),
    Subgroup.closure (r '' {x | good x}) = ⊤ →
    (∀ x, good x → ∃ k i : ℕ, a x = a P ^ k ∧ i.Coprime (Nat.card G) ∧
       r x ^ i = (r P ^ k) ^ i) →
    ∀ (θ : G →* ℂ) (s : Multiset I), (∀ x ∈ s, good x) → (s.map r).prod = 1 →
      (s.map (fun x => θ (a x))).prod = 1

private lemma coprime_span {K : Type} [Field K] [NumberField K] {a : 𝓞 K}
    {N : ℕ} (ha : (N : 𝓞 K) ∣ a - 1) : (absNorm (span {a})).Coprime N := by
  by_contra h
  obtain ⟨p, hp, hd, hpN⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  obtain ⟨Q, hQ, hu, hdQ⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp _ hd
  have hpQ : (p : ℤ) ∈ Q.under ℤ := by
    rw [hu]
    exact Ideal.mem_span_singleton_self _
  rw [Ideal.mem_under] at hpQ
  have hpQ' : (p : 𝓞 K) ∈ Q := by simpa only [map_natCast] using hpQ
  have hNQ := Q.mem_of_dvd (Nat.cast_dvd_cast hpN) hpQ'
  have haQ : a ∈ Q := Ideal.dvd_iff_le.mp hdQ (Ideal.mem_span_singleton_self a)
  have hone := Q.sub_mem haQ (Q.mem_of_dvd ha hNQ)
  rw [sub_sub_cancel] at hone
  exact hQ.isPrime.one_notMem hone

private lemma norm_gt {K : Type} [Field K] [NumberField K]
    {P : Ideal (𝓞 K)} (hP : Prime P) : 1 < P.absNorm := by
  have h₀ := Ideal.absNorm_eq_zero_iff.not.mpr hP.ne_zero
  have h₁ : P.absNorm ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr
    (fun e => hP.not_isUnit (Ideal.isUnit_iff.mpr e))
  omega

set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → H3 → H4 → OctPackDensityrecip.H1 := by
  intro index density aux compare K L _ _ _ _ _ _ _ a ha θ
  let G := Gal(L/K)
  let n := Nat.card G
  have hn : 0 < n := Nat.card_pos
  obtain ⟨N, A, cA, fA, r, hN, hcard, hgen, hprod, htest⟩ := index K L a ha
  obtain ⟨d, hd, hprime⟩ := density K L a ha
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := G)
  obtain ⟨P, hP, hPN, i, hi, hp, _, _⟩ :=
    hprime 1 1 1 1 one_pos one_pos (by simp) (by simp) (by simp) (by simp) (by simp) g N hN
  obtain ⟨j, hj⟩ :=
    exists_pow_eq_self_of_coprime (x := g) (hi.of_dvd_right (orderOf_dvd_natCard g))
  have hpg : a P ^ j = g := by rw [hp]; exact hj
  obtain ⟨m, hm, hmc, hmp, hper⟩ :=
    aux P.absNorm n (N * d) (norm_gt hP) hn (Nat.mul_pos hN hd)
  obtain ⟨hmN, hmd⟩ := Nat.coprime_mul_iff_right.mp hmc
  obtain ⟨B, hB, hcmp⟩ := htest P ⟨hP, hPN⟩ m hm hmN hmp hper
  let good := fun Q : Ideal (𝓞 K) => Prime Q ∧ Q.absNorm.Coprime N
  have bridge (Q : Ideal (𝓞 K)) (hq : good Q) :
      ∃ k u : ℕ, a Q = a P ^ k ∧ u.Coprime n ∧ r Q ^ u = (r P ^ k) ^ u := by
    obtain ⟨k₀, hk₀⟩ := (Submonoid.mem_powers_iff _ _).mp (hg (a Q))
    let k := j * k₀
    have hk : a Q = a P ^ k := by unfold k; rw [pow_mul, hpg, hk₀]
    obtain ⟨t, ht, htc, htq, htp⟩ :=
      aux Q.absNorm n (N * d * m) (norm_gt hq.1) hn
        (Nat.mul_pos (Nat.mul_pos hN hd) (by omega))
    obtain ⟨htnd, htm⟩ := Nat.coprime_mul_iff_right.mp htc
    obtain ⟨htN, htd⟩ := Nat.coprime_mul_iff_right.mp htnd
    obtain ⟨C, hC, hcmp'⟩ := htest Q hq t ht htN htq htp
    obtain ⟨R, hR, hbc, u, hu, hf, hmR, htR⟩ :=
      hprime m t (P.absNorm ^ k) Q.absNorm (by omega) (by omega) htm.symm
        hmd htd (hmp.symm.pow_left k) htq.symm (a Q) (B * C) (Nat.mul_pos hB hC)
    obtain ⟨hRB, hRC⟩ := Nat.coprime_mul_iff_right.mp hbc
    refine ⟨k, u, hk, hu, ?_⟩
    rw [← hcmp' R hR hRC u hf htR, ← pow_mul]
    exact hcmp R hR hRB (k * u) (by rw [pow_mul, ← hk, hf]) (by rw [pow_mul]; exact hmR)
  refine ⟨N, hN, ?_⟩
  intro x hx hdx he
  refine compare _ G A hcard a r good P hgen bridge θ _ ?_ (hprod x hx hdx he)
  intro Q hQ
  exact ⟨prime_of_normalized_factor Q hQ,
    (coprime_span hdx).of_dvd_left (Ideal.absNorm_dvd_absNorm_of_le
      (Ideal.dvd_iff_le.mp (dvd_of_mem_normalizedFactors hQ)))⟩

end CyclicInputsRecipanchor



/-!
# Comparing Frobenius classes through norm indices

In a cyclotomic extension take the fixed field of the cyclic group
generated by the norm of P. Over that field the twist by the symbol
of P has degree n. Its norm quotient T receives the norm quotient X
of the compositum. The two index bounds leave room for just the
cyclotomic order in the kernel. This determines all its elements by
their cyclotomic coordinates.
-/

namespace CyclicInputsNormdiagram

open NumberField Ideal UniqueFactorizationMonoid
open scoped Classical

def H1 : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] [IsCyclic Gal(L/K)]
    (a : Ideal (𝓞 K) → Gal(L/K)),
  (∀ P : Ideal (𝓞 K), Prime P → ∃ Q : Ideal (𝓞 L),
      Q.IsMaximal ∧ Q.LiesOver P ∧ ∀ x : 𝓞 L, a P • x - x ^ P.absNorm ∈ Q) →
  let n := Nat.card Gal(L/K)
  ∃ (N : ℕ) (A : Type) (_ : CommGroup A) (_ : Finite A) (r : Ideal (𝓞 K) → A),
    0 < N ∧ Nat.card A = n ∧
    let good := fun P : Ideal (𝓞 K) => Prime P ∧ P.absNorm.Coprime N
    Subgroup.closure (r '' {P | good P}) = ⊤ ∧
    (∀ x : 𝓞 K, x ≠ 0 → (N : 𝓞 K) ∣ x - 1 → (∀ e : K →+* ℝ, 0 < e (x : K)) →
      ((normalizedFactors (span {x})).map r).prod = 1) ∧
    ∀ P, good P → ∀ m : ℕ, 1 < m → m.Coprime N → m.Coprime P.absNorm →
      (∀ k : ℕ, P.absNorm ^ k ≡ 1 [MOD m] → n ∣ k) →
    ∃ (B : ℕ) (X T : Type) (_ : CommGroup X) (_ : Finite X) (_ : CommGroup T)
      (_ : Finite T) (ρ : X →* A) (π : X →* T) (z : X →* (ZMod m)ˣ) (c : X),
      0 < B ∧ n ≤ Nat.card T ∧ Nat.card X ≤ n * orderOf (z c) ∧ Function.Surjective π ∧
      π c = 1 ∧ ρ c = r P ∧ (z c : ZMod m) = P.absNorm ∧
      ∀ Q : Ideal (𝓞 K), Prime Q → Q.absNorm.Coprime B →
        ∀ k : ℕ, a Q = a P ^ k → Q.absNorm ≡ P.absNorm ^ k [MOD m] →
        ∃ x : X, π x = 1 ∧ ρ x = r Q ∧ (z x : ZMod m) = Q.absNorm

def H2 : Prop :=
  ∀ (X T C : Type) [Group X] [Finite X] [Group T] [Finite T] [Group C] [Finite C]
    (π : X →* T) (z : X →* C) (c : X) (n : ℕ),
    n ≤ Nat.card T → Nat.card X ≤ n * orderOf (z c) → Function.Surjective π → π c = 1 →
    ∀ x : X, π x = 1 → ∀ k : ℕ, z x = z c ^ k → x = c ^ k

theorem main : H1 → H2 → CyclicInputsRecipanchor.H1 := by
  intro diagram detect K L _ _ _ _ _ _ _ a ha n
  obtain ⟨N, A, cA, fA, r, hN, hn, hg, hprod, hcmp⟩ := diagram K L a ha
  refine ⟨N, A, cA, fA, r, hN, hn, hg, hprod, ?_⟩
  intro P hp m hm hmN hmP hper
  letI : NeZero m := ⟨by omega⟩
  obtain ⟨B, X, T, gX, fX, gT, fT, ρ, π, z, c, hB, ht, hx, hs, hπ, hρ, hz, hcl⟩ :=
    hcmp P hp m hm hmN hmP hper
  refine ⟨B, hB, ?_⟩
  intro Q hQ hb k hq hk
  obtain ⟨x, hxπ, hxρ, hxz⟩ := hcl Q hQ hb k hq hk
  have hzx : z x = z c ^ k := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, hxz, hz, ← Nat.cast_pow]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hk
  rw [← hxρ, detect X T _ π z c n ht hx hs hπ x hxπ k hzx, map_pow, hρ]

end CyclicInputsNormdiagram


-- Apache-2.0. Adapted the signed ideal and inertia conditions for this comparison.
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/ArtinReciprocity/NumberFieldIsGaloisCondition.lean
/-
Alpöge–Anonymous–Claude Lean proofs: readable edition

Original source (the archives in original/, the Lean code derived from them in projects/, and the published
statements in statements/):
Copyright 2026 Levent Alpöge

Readable edition (renaming, edits, directory layout, tools), the explorer (explorer/), and the standalone statements
and bridges in further/ (whose definitions are copied from the original source; the bridges in
further/formal-conjectures/ also contain statements copied from Formal Conjectures,
https://github.com/google-deepmind/formal-conjectures, Apache License 2.0):
Copyright 2026 Andrew V. Sutherland

Licensed under the Apache License, Version 2.0 (see LICENSE). You may not use these files except in compliance
with the License. Unless required by applicable law or agreed to in writing, software distributed under the
License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
implied. See the License for the specific language governing permissions and limitations under the License.

The projects depend on Mathlib (https://github.com/leanprover-community/mathlib4), which is not included and is
licensed separately under the Apache License 2.0.
-/

namespace CyclicInputsNormmain

open NumberField NumberField.InfinitePlace Ideal UniqueFactorizationMonoid
open scoped Classical

def H1 : Prop :=
  ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] [IsGalois K M],
  IsCyclic Gal(M/K) → ∃ m₀ : Ideal (𝓞 K), m₀ ≠ ⊥ ∧
    (∀ p : Ideal (𝓞 K), p.IsMaximal → (m₀ ≤ p ↔
      ∃ Q : Ideal (𝓞 M), Q.IsMaximal ∧ Q.under (𝓞 K) = p ∧ Q.inertia Gal(M/K) ≠ ⊥)) ∧
    ∀ m : Ideal (𝓞 K), m ≠ ⊥ → m ≤ m₀ →
    let V : Finset {v : InfinitePlace K // v.IsReal} :=
      Finset.univ.filter fun v => ∃ w : InfinitePlace M, w.comap (algebraMap K M) = v.1 ∧ w.IsComplex
    let s := fun a : 𝓞 K => a ≠ 0 ∧ a - 1 ∈ m ∧ ∀ v ∈ V, 0 < embedding_of_isReal v.2 (a : K)
    let t := fun A : Ideal (𝓞 M) => A ≠ ⊥ ∧ IsCoprime A (m.map (algebraMap (𝓞 K) (𝓞 M)))
    ∃ (G : Type) (_ : CommGroup G) (_ : Finite G) (f : Ideal (𝓞 K) → G),
      Nat.card Gal(M/K) ≤ Nat.card G ∧ Function.Surjective f ∧ f 0 = 1 ∧ f 1 = 1 ∧
      (∀ I J, I ≠ 0 → J ≠ 0 → f (I * J) = f I * f J) ∧
      (∀ P, Prime P → ¬ IsCoprime P m → f P = 1) ∧
      (∀ a, s a → f (Ideal.span {a}) = 1) ∧
      ∀ J, t J → Ideal.relNorm (𝓞 K) J ≠ ⊥ → IsCoprime (Ideal.relNorm (𝓞 K) J) m →
        f (Ideal.relNorm (𝓞 K) J) = 1

def H2 : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E] (B : ℕ), 0 < B →
    ∀ (G : Type) [CommGroup G] [Finite G] (f : Ideal (𝓞 F) → G),
    f 1 = 1 →
    (∀ I J : Ideal (𝓞 F), I ≠ 0 → J ≠ 0 → I.absNorm.Coprime B → J.absNorm.Coprime B →
      f (I * J) = f I * f J) →
    (∀ x : 𝓞 F, x ≠ 0 → x - 1 ∈ Ideal.span {(B : 𝓞 F)} → (∀ e : F →+* ℝ, 0 < e (x : F)) →
      f (Ideal.span {x}) = 1) →
    (∀ J : Ideal (𝓞 E), J.IsMaximal → Prime (Ideal.relNorm (𝓞 F) J) →
      J.absNorm.Coprime B → f (Ideal.relNorm (𝓞 F) J) = 1) →
    ∃ H : Subgroup G, Nat.card H ≤ Nat.card Gal(E/F) ∧
      ∀ I : Ideal (𝓞 F), I ≠ 0 → I.absNorm.Coprime B → f I ∈ H

def H3 : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] [IsCyclic Gal(L/K)]
    (a : Ideal (𝓞 K) → Gal(L/K)),
    (∀ P : Ideal (𝓞 K), Prime P → ∃ Q : Ideal (𝓞 L),
      Q.IsMaximal ∧ Q.LiesOver P ∧ ∀ x : 𝓞 L, a P • x - x ^ P.absNorm ∈ Q) →
  ∃ b : Ideal (𝓞 K), b ≠ ⊥ ∧ ∀ N : ℕ, 0 < N → Ideal.span {(N : 𝓞 K)} ≤ b →
    ∀ P : Ideal (𝓞 K), Prime P → P.absNorm.Coprime N →
    ∀ m : ℕ, 1 < m → m.Coprime N → m.Coprime P.absNorm →
    (∀ k : ℕ, P.absNorm ^ k ≡ 1 [MOD m] → Nat.card Gal(L/K) ∣ k) →
    ∃ (F D E : Type) (_ : Field F) (_ : NumberField F) (_ : Field D) (_ : NumberField D)
      (_ : Field E) (_ : NumberField E) (_ : Algebra K F) (_ : Algebra F D)
      (_ : Algebra F E) (_ : IsGalois F D) (_ : IsCyclic Gal(D/F)) (_ : IsGalois F E),
      Nat.card Gal(D/F) ∣ Nat.card Gal(L/K) ∧
      (∀ y : (ZMod m)ˣ, (y : ZMod m) = P.absNorm →
        Nat.card Gal(E/F) ≤ Nat.card Gal(D/F) * orderOf y) ∧
      (∀ R : Ideal (𝓞 F), R.IsMaximal → (∃ J : Ideal (𝓞 D), J.IsMaximal ∧ J.under (𝓞 F) = R ∧ J.inertia Gal(D/F) ≠ ⊥) →
        R.absNorm.Coprime P.absNorm) ∧
      (∀ J : Ideal (𝓞 E), J.IsMaximal → Prime (Ideal.relNorm (𝓞 F) J) →
        J.absNorm.Coprime (N*m) →
        (∃ U : Ideal (𝓞 L), Ideal.relNorm (𝓞 K) U = Ideal.relNorm (𝓞 K) (Ideal.relNorm (𝓞 F) J)) ∧
        (∃ V : Ideal (𝓞 D), Ideal.relNorm (𝓞 F) V = Ideal.relNorm (𝓞 F) J) ∧
        (J.absNorm : ZMod m) = 1) ∧
      ∀ Q : Ideal (𝓞 K), Prime Q → Q.absNorm.Coprime (N*m) →
        ∀ k : ℕ, a Q = a P ^ k → Q.absNorm ≡ P.absNorm ^ k [MOD m] →
          ∃ J : Ideal (𝓞 D), Ideal.relNorm (𝓞 K) (Ideal.relNorm (𝓞 F) J) = Q

def H4 : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    (N m : ℕ) (x : 𝓞 F), x ≠ 0 → x - 1 ∈ Ideal.span {((N*m : ℕ) : 𝓞 F)} →
    (∀ e : F →+* ℝ, 0 < e (x : F)) →
    let y := Algebra.intNorm (𝓞 K) (𝓞 F) x
    y ≠ 0 ∧ y - 1 ∈ Ideal.span {(N : 𝓞 K)} ∧ (∀ e : K →+* ℝ, 0 < e (y : K)) ∧
      ((Ideal.span {x}).absNorm : ZMod m) = 1

/-- A cyclic factor on both sides of the surjection scales the two
cardinality bounds equally and leaves the comparison witnesses intact. -/
theorem padDiagram {K : Type} [Field K] [NumberField K]
    {A U : Type} [CommGroup A] [Group U]
    {r : Ideal (𝓞 K) → A} {a : Ideal (𝓞 K) → U}
    {P : Ideal (𝓞 K)} {m h n : ℕ} (hn : 0 < n) (hd : h ∣ n)
    (small :
    ∃ (B : ℕ) (X T : Type) (_ : CommGroup X) (_ : Finite X) (_ : CommGroup T)
      (_ : Finite T) (ρ : X →* A) (π : X →* T) (z : X →* (ZMod m)ˣ) (c : X),
      0 < B ∧ h ≤ Nat.card T ∧ Nat.card X ≤ h * orderOf (z c) ∧ Function.Surjective π ∧
      π c = 1 ∧ ρ c = r P ∧ (z c : ZMod m) = P.absNorm ∧
      ∀ Q : Ideal (𝓞 K), Prime Q → Q.absNorm.Coprime B →
        ∀ k : ℕ, a Q = a P ^ k → Q.absNorm ≡ P.absNorm ^ k [MOD m] →
        ∃ x : X, π x = 1 ∧ ρ x = r Q ∧ (z x : ZMod m) = Q.absNorm) :
    ∃ (B : ℕ) (X T : Type) (_ : CommGroup X) (_ : Finite X) (_ : CommGroup T)
      (_ : Finite T) (ρ : X →* A) (π : X →* T) (z : X →* (ZMod m)ˣ) (c : X),
      0 < B ∧ n ≤ Nat.card T ∧ Nat.card X ≤ n * orderOf (z c) ∧ Function.Surjective π ∧
      π c = 1 ∧ ρ c = r P ∧ (z c : ZMod m) = P.absNorm ∧
      ∀ Q : Ideal (𝓞 K), Prime Q → Q.absNorm.Coprime B →
        ∀ k : ℕ, a Q = a P ^ k → Q.absNorm ≡ P.absNorm ^ k [MOD m] →
        ∃ x : X, π x = 1 ∧ ρ x = r Q ∧ (z x : ZMod m) = Q.absNorm := by
  classical
  obtain ⟨d, rfl⟩ := hd
  haveI : NeZero d := ⟨fun he => by rw [he, mul_zero] at hn; exact (lt_irrefl 0) hn⟩
  let W := Multiplicative (ZMod d)
  have hw : Nat.card W = d := by
    change Nat.card (ZMod d) = d
    rw [Nat.card_eq_fintype_card, ZMod.card]
  obtain ⟨B, X, T, gX, fX, gT, fT, ρ, π, z, c, hB, ht, hx, hs, hc, hr, hz, hq⟩ := small
  let ρ' : X × W →* A := ρ.comp (MonoidHom.fst _ _)
  let z' : X × W →* (ZMod m)ˣ := z.comp (MonoidHom.fst _ _)
  let π' : X × W →* T × W :=
    { toFun := fun y => (π y.1, y.2)
      map_one' := Prod.ext (map_one π) rfl
      map_mul' := fun y t => Prod.ext (map_mul π y.1 t.1) rfl }
  refine ⟨B, X × W, T × W, inferInstance, inferInstance, inferInstance, inferInstance,
    ρ', π', z', (c, 1), hB, ?_, ?_, ?_, Prod.ext hc rfl, hr, hz, ?_⟩
  · rw [Nat.card_prod, hw]
    exact Nat.mul_le_mul_right d ht
  · change Nat.card (X × W) ≤ h * d * orderOf (z c)
    rw [Nat.card_prod, hw, mul_right_comm h d]
    exact Nat.mul_le_mul_right d hx
  · rintro ⟨t, w⟩
    obtain ⟨x, he⟩ := hs t
    exact ⟨(x, w), Prod.ext he rfl⟩
  · intro Q hp hb k ha hm
    obtain ⟨x, he, hu, hv⟩ := hq Q hp hb k ha hm
    exact ⟨(x, 1), Prod.ext he rfl, hu, hv⟩


section
variable {K : Type} [Field K] [NumberField K] {A : Type} [CommGroup A]

theorem rational_support {N : ℕ} (hN : 0 < N) {P : Ideal (𝓞 K)} (hp : Prime P)
    (hc : IsCoprime P (Ideal.span {(N : 𝓞 K)})) : P.absNorm.Coprime N := by
  haveI : P.IsMaximal := Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime hp) hp.ne_zero
  obtain ⟨p, n, hn, hmem, hpr, he⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  rw [he, Nat.coprime_pow_left_iff hn, hpr.coprime_iff_not_dvd]
  rintro ⟨k, rfl⟩
  apply hp.not_unit
  apply hc.isUnit_of_dvd
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem, Nat.cast_mul]
  exact P.mul_mem_right _ hmem

lemma goodCover {N : ℕ} (hn : 0 < N) (f : Ideal (𝓞 K) → A)
    (hs : Function.Surjective f) (hz : f 0 = 1) (ho : f 1 = 1)
    (hm : ∀ I J, I ≠ 0 → J ≠ 0 → f (I*J) = f I * f J)
    (hb : ∀ P, Prime P → ¬ IsCoprime P (Ideal.span {(N : 𝓞 K)}) → f P = 1) :
    ∀ g, ∃ I : Ideal (𝓞 K), I ≠ 0 ∧ I.absNorm.Coprime N ∧ f I = g := by
  intro g
  obtain ⟨I,rfl⟩ := hs g
  refine induction_on_prime I ?_ ?_ ?_
  · exact ⟨1,one_ne_zero,by rw [map_one]; exact Nat.coprime_one_left _,ho.trans hz.symm⟩
  · intro J hj
    rw [show J = 1 from (Ideal.isUnit_iff.mp hj).trans Ideal.one_eq_top.symm]
    exact ⟨1,one_ne_zero,by rw [map_one]; exact Nat.coprime_one_left _,rfl⟩
  intro J P hj hp ih
  obtain ⟨U,hu,huN,eu⟩ := ih
  rw [hm P J hp.ne_zero hj]
  by_cases hc : IsCoprime P (Ideal.span {(N : 𝓞 K)})
  · refine ⟨P * U, mul_ne_zero hp.ne_zero hu, ?_, ?_⟩
    · rw [map_mul, Nat.coprime_mul_iff_left]
      exact ⟨rational_support hn hp hc, huN⟩
    rw [hm P U hp.ne_zero hu, eu]
  rw [hb P hp hc,one_mul]
  exact ⟨U,hu,huN,eu⟩

lemma factors (f : Ideal (𝓞 K) → A) (hz : f 0 = 1) (ho : f 1 = 1)
    (hm : ∀ I J, I ≠ 0 → J ≠ 0 → f (I*J) = f I * f J) (I : Ideal (𝓞 K)) :
    ((normalizedFactors I).map f).prod = f I := by
  refine induction_on_prime I ?_ ?_ ?_
  · rw [normalizedFactors_zero, Multiset.map_zero, Multiset.prod_zero, hz]
  · intro J hj
    have he : J = 1 := (Ideal.isUnit_iff.mp hj).trans Ideal.one_eq_top.symm
    rw [he, normalizedFactors_one, Multiset.map_zero, Multiset.prod_zero, ho]
  intro J P hj hp ih
  have hfac : normalizedFactors P = {P} := by
    simpa only [Multiset.prod_singleton] using
      (normalizedFactors_prod_of_prime (m := {P}) (by simpa using hp))
  rw [normalizedFactors_mul hp.ne_zero hj, hfac, Multiset.map_add, Multiset.prod_add,
    Multiset.map_singleton, Multiset.prod_singleton, ih, hm _ _ hp.ne_zero hj]


end
section
variable {F : Type} [Field F] [NumberField F]

lemma coprime_modulus {I : Ideal (𝓞 F)} {B : ℕ} (h : I.absNorm.Coprime B) :
    IsCoprime I (Ideal.span {(B : 𝓞 F)}) := by
  obtain ⟨u, v, he⟩ := h.cast (R := 𝓞 F)
  exact Ideal.isCoprime_iff_exists.mpr
    ⟨_, I.mul_mem_left u I.absNorm_mem, _, (Ideal.span {(B : 𝓞 F)}).mul_mem_left v
      (Ideal.mem_span_singleton_self _), he⟩

lemma norm_coprime {K : Type} [Field K] [NumberField K] [Algebra K F]
    {J : Ideal (𝓞 F)} {M : Ideal (𝓞 K)}
    (hc : IsCoprime (Ideal.relNorm (𝓞 K) J) M) :
    IsCoprime J (M.map (algebraMap (𝓞 K) (𝓞 F))) := by
  obtain ⟨x, hx, y, hy, e⟩ := Ideal.isCoprime_iff_exists.mp hc
  let i := algebraMap (𝓞 K) (𝓞 F)
  refine Ideal.isCoprime_iff_exists.mpr ⟨i x, Ideal.relNorm_le_comap (𝓞 K) J hx,
    i y, Ideal.mem_map_of_mem i hy, ?_⟩
  rw [← map_add, e, map_one]

end

lemma killNorm {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] {G : Type} [CommGroup G] {N : ℕ}
    (f : Ideal (𝓞 K) → G)
    (hn : ∀ J, (J ≠ ⊥ ∧ IsCoprime J ((Ideal.span {(N : 𝓞 K)}).map (algebraMap (𝓞 K) (𝓞 L)))) →
      Ideal.relNorm (𝓞 K) J ≠ ⊥ → IsCoprime (Ideal.relNorm (𝓞 K) J) (Ideal.span {(N : 𝓞 K)}) →
      f (Ideal.relNorm (𝓞 K) J) = 1)
    (J : Ideal (𝓞 L)) (hj : Ideal.relNorm (𝓞 K) J ≠ 0)
    (hc : (Ideal.relNorm (𝓞 K) J).absNorm.Coprime N) : f (Ideal.relNorm (𝓞 K) J) = 1 := by
  have h := coprime_modulus hc
  exact hn J ⟨Ideal.relNorm_eq_bot_iff.not.mp hj, norm_coprime h⟩ hj h

lemma conductorAvoid (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (q : ℕ)
    (hr : ∀ R : Ideal (𝓞 K), R.IsMaximal → (∃ J : Ideal (𝓞 L), J.IsMaximal ∧ J.under (𝓞 K) = R ∧ J.inertia Gal(L/K) ≠ ⊥) →
      R.absNorm.Coprime q)
    (M : Ideal (𝓞 K)) (hm : M ≠ ⊥)
    (hs : ∀ R : Ideal (𝓞 K), R.IsMaximal → (M ≤ R ↔ (∃ J : Ideal (𝓞 L), J.IsMaximal ∧ J.under (𝓞 K) = R ∧ J.inertia Gal(L/K) ≠ ⊥))) :
    M.absNorm.Coprime q := by
  suffices ∀ I : Ideal (𝓞 K), I ∣ M → I.absNorm.Coprime q from this M (dvd_refl _)
  intro I
  refine induction_on_prime I ?_ ?_ ?_
  · intro h
    exact (hm (zero_dvd_iff.mp h)).elim
  · intro J hj _
    rw [show J = 1 from (Ideal.isUnit_iff.mp hj).trans Ideal.one_eq_top.symm, map_one]
    exact Nat.coprime_one_left _
  intro J P hj hp ih hd
  have hmax := Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime hp) hp.ne_zero
  have hle := Ideal.dvd_iff_le.mp ((dvd_mul_right P J).trans hd)
  rw [map_mul, Nat.coprime_mul_iff_left]
  exact ⟨hr P hmax ((hs P hmax).mp hle), ih ((dvd_mul_left J P).trans hd)⟩

set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → H3 → H4 → CyclicInputsNormdiagram.H1 := by
  intro packet upper fields principal K L _ _ _ _ _ _ _ a ha n
  obtain ⟨b,hb,tower⟩ := fields K L a ha
  obtain ⟨Y,hY,_,base⟩ := packet K L inferInstance
  let N := Ideal.absNorm (b * Y)
  have hN : 0 < N := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (mul_ne_zero hb hY))
  let M := Ideal.span {(N : 𝓞 K)}
  have hMY : M ≤ b * Y :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.absNorm_mem _)
  have hM : M ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hN.ne')
  obtain ⟨A,gA,fA,r,hl,hs,hz,ho,hmul,hbad,hray,hnorm⟩ := base M hM (hMY.trans Ideal.mul_le_right)
  have ray (x : 𝓞 K) (hx : x ≠ 0) (he : x - 1 ∈ M) (hp : ∀ e : K →+* ℝ, 0 < e (x : K)) :
      r (Ideal.span {x}) = 1 :=
    hray x ⟨hx,he,fun v _ => hp (embedding_of_isReal v.2)⟩
  obtain ⟨H,hh,hin⟩ := upper K L N hN A r ho (fun I J hi hj _ _ => hmul I J hi hj) ray
    (fun J _ hp hc => killNorm (N := N) r hnorm J hp.ne_zero (by rw [Ideal.absNorm_relNorm]; exact hc))
  have cover := goodCover hN r hs hz ho hmul hbad
  refine ⟨N,A,gA,fA,r,hN,le_antisymm ?_ hl,?_,?_,?_⟩
  · refine le_trans (Nat.card_le_card_of_surjective (fun y : H => (y : A)) ?_) hh
    intro x
    obtain ⟨I,hi,hc,rfl⟩ := cover x
    exact ⟨⟨r I,hin I hi hc⟩,rfl⟩
  · apply top_unique
    intro x _
    obtain ⟨I,rfl⟩ := hs x
    rw [← factors r hz ho hmul I]
    apply Subgroup.multiset_prod_mem
    intro y hy
    obtain ⟨P,hp,rfl⟩ := Multiset.mem_map.mp hy
    have hp' := prime_of_normalized_factor P hp
    by_cases hc : IsCoprime P M
    · exact Subgroup.subset_closure ⟨P,⟨hp',rational_support hN hp' hc⟩,rfl⟩
    rw [hbad P hp' hc]
    exact one_mem _
  · intro x hx he hp
    rw [factors r hz ho hmul]
    exact ray x hx (Ideal.mem_span_singleton.mpr he) hp
  intro P hP m hm hmN hmP hper
  letI : NeZero m := ⟨by omega⟩
  obtain ⟨F,D,E,fF,nF,fD,nD,fE,nE,kF,fD',fE',gFD,cyc,gFE,hd,hdeg,hr,transfer,lift⟩ :=
    tower N hN (hMY.trans Ideal.mul_le_left) P hP.1 hP.2 m hm hmN hmP hper
  obtain ⟨Z,hZ,hcond,aux⟩ := packet F D cyc
  have havoid := conductorAvoid F D P.absNorm hr Z hZ hcond
  let B := N * m * Z.absNorm
  have hB : 0 < B := mul_pos (mul_pos hN (by omega)) (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hZ))
  have hPB : P.absNorm.Coprime B :=
    Nat.coprime_mul_iff_right.mpr ⟨Nat.coprime_mul_iff_right.mpr ⟨hP.2,hmP.symm⟩,havoid.symm⟩
  have hdiv : N*m ∣ B := dvd_mul_right _ _
  let W := Ideal.span {(B : 𝓞 F)}
  have hW : W ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hB.ne')
  have hWZ : W ≤ Z := by
    unfold W B
    rw [Ideal.span_singleton_le_iff_mem, Nat.cast_mul]
    exact Z.mul_mem_left _ Z.absNorm_mem
  obtain ⟨T,gT,fT,v,ht,vs,vz,vo,vm,vbad,vr,vn⟩ := aux W hW hWZ
  let w := fun I : Ideal (𝓞 F) => if h : I.absNorm.Coprime m then ZMod.unitOfCoprime _ h else 1
  have wval {I : Ideal (𝓞 F)} (h : I.absNorm.Coprime m) : (w I : ZMod m) = I.absNorm := by
    unfold w
    rw [dif_pos h, ZMod.coe_unitOfCoprime]
  let u := fun I : Ideal (𝓞 F) => (r (Ideal.relNorm (𝓞 K) I),v I,w I)
  have u1 : u 1 = 1 := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change r (Ideal.relNorm (𝓞 K) 1) = 1
      rw [map_one,ho]
    · exact vo
    · change w 1 = 1
      apply Units.ext
      rw [wval (I := 1) (by rw [map_one]; exact Nat.coprime_one_left _),map_one,Nat.cast_one,Units.val_one]
  have cp {I : Ideal (𝓞 F)} (h : I.absNorm.Coprime B) : I.absNorm.Coprime m :=
    (Nat.coprime_mul_iff_right.mp (h.of_dvd_right hdiv)).2
  have um (I J : Ideal (𝓞 F)) (hi : I ≠ 0) (hj : J ≠ 0)
      (ci : I.absNorm.Coprime B) (cj : J.absNorm.Coprime B) : u (I*J) = u I * u J := by
    refine Prod.ext ?_ (Prod.ext (vm I J hi hj) ?_)
    · change r (Ideal.relNorm (𝓞 K) (I*J)) = r (Ideal.relNorm (𝓞 K) I) * r (Ideal.relNorm (𝓞 K) J)
      rw [map_mul, hmul _ _ (Ideal.relNorm_eq_bot_iff.not.mpr hi) (Ideal.relNorm_eq_bot_iff.not.mpr hj)]
    · change w (I*J) = w I * w J
      apply Units.ext
      have cij : (I*J).absNorm.Coprime m := by
        rw [map_mul]
        exact Nat.coprime_mul_iff_left.mpr ⟨cp ci,cp cj⟩
      rw [Units.val_mul,wval cij,wval (cp ci),wval (cp cj),map_mul,Nat.cast_mul]
  have ur (x : 𝓞 F) (hx : x ≠ 0) (he : x - 1 ∈ W) (hp : ∀ e : F →+* ℝ, 0 < e (x : F)) :
      u (Ideal.span {x}) = 1 := by
    have incl : W ≤ Ideal.span {((N*m : ℕ) : 𝓞 F)} :=
      Ideal.span_singleton_le_span_singleton.mpr (Nat.cast_dvd_cast hdiv)
    obtain ⟨hn,he',hp',hz'⟩ := principal K F N m x hx (incl he) hp
    refine Prod.ext ?_ (Prod.ext (vr x ⟨hx,he,fun e _ => hp (embedding_of_isReal e.2)⟩) ?_)
    · change r (Ideal.relNorm (𝓞 K) (Ideal.span {x})) = 1
      rw [Ideal.relNorm_singleton]
      exact ray _ hn he' hp'
    · change w (Ideal.span {x}) = 1
      apply Units.ext
      have hc : (Ideal.span {x}).absNorm.Coprime m := by
        rw [← ZMod.isUnit_iff_coprime, hz']
        exact isUnit_one
      rw [wval hc,hz',Units.val_one]
  have un (J : Ideal (𝓞 E)) (hJ : J.IsMaximal) (hi : Prime (Ideal.relNorm (𝓞 F) J))
      (hc : J.absNorm.Coprime B) : u (Ideal.relNorm (𝓞 F) J) = 1 := by
    obtain ⟨⟨U,hu⟩,⟨V,hv⟩,he⟩ := transfer J hJ hi (hc.of_dvd_right hdiv)
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change r (Ideal.relNorm (𝓞 K) (Ideal.relNorm (𝓞 F) J)) = 1
      rw [← hu]
      apply killNorm (N := N) r hnorm
      · rw [hu]
        exact Ideal.relNorm_eq_bot_iff.not.mpr hi.ne_zero
      rw [hu,Ideal.absNorm_relNorm,Ideal.absNorm_relNorm]
      exact (Nat.coprime_mul_iff_right.mp (hc.of_dvd_right hdiv)).1
    · change v (Ideal.relNorm (𝓞 F) J) = 1
      rw [← hv]
      apply killNorm (N := B) v vn
      · rw [hv]; exact hi.ne_zero
      rw [hv,Ideal.absNorm_relNorm]
      exact hc
    · change w (Ideal.relNorm (𝓞 F) J) = 1
      apply Units.ext
      have hw : (Ideal.relNorm (𝓞 F) J).absNorm.Coprime m := by rw [Ideal.absNorm_relNorm]; exact (Nat.coprime_mul_iff_right.mp (hc.of_dvd_right hdiv)).2
      rw [wval hw,Ideal.absNorm_relNorm,he,Units.val_one]
  obtain ⟨X,hX,inside⟩ := upper F E B hB _ u u1 um ur un
  let ρ : X →* A := (MonoidHom.fst _ _).comp X.subtype
  let π : X →* T := (MonoidHom.fst _ _).comp ((MonoidHom.snd _ _).comp X.subtype)
  let z : X →* (ZMod m)ˣ := (MonoidHom.snd _ _).comp ((MonoidHom.snd _ _).comp X.subtype)
  have hit (Q : Ideal (𝓞 K)) (hq : Prime Q) (hbq : Q.absNorm.Coprime B)
      (k : ℕ) (he : a Q = a P ^ k) (hk : Q.absNorm ≡ P.absNorm ^ k [MOD m]) :
      ∃ x : X, π x = 1 ∧ ρ x = r Q ∧ (z x : ZMod m) = Q.absNorm := by
    obtain ⟨J,hj⟩ := lift Q hq (hbq.of_dvd_right hdiv) k he hk
    let I := Ideal.relNorm (𝓞 F) J
    have hi : I ≠ 0 := fun h0 => hq.ne_zero (hj.symm.trans (Ideal.relNorm_eq_bot_iff.mpr h0))
    have heq : I.absNorm = Q.absNorm := by
      rw [← hj]
      symm
      apply Ideal.absNorm_relNorm
    have hib : I.absNorm.Coprime B := heq.symm ▸ hbq
    refine ⟨⟨u I, inside I hi hib⟩, killNorm (N := B) v vn J hi hib, congrArg r hj, ?_⟩
    change (w I : ZMod m) = Q.absNorm
    rw [wval (cp hib),heq]
  obtain ⟨c,hπ,hρ,hz'⟩ := hit P hP.1 hPB 1 (pow_one _).symm (by rw [pow_one])
  apply padDiagram (h := Nat.card Gal(D/F)) (n := n) Nat.card_pos hd
  refine ⟨B,X,T,inferInstance,inferInstance,gT,fT,ρ,π,z,c,hB,ht,hX.trans (hdeg (z c) hz'),?_,hπ,hρ,hz',hit⟩
  intro t
  obtain ⟨I,hi,hc,he⟩ := goodCover hB v vs vz vo vm vbad t
  exact ⟨⟨u I,inside I hi hc⟩,he⟩

end CyclicInputsNormmain

namespace CyclicInputsNormdirect

-- Apache-2.0. Quotient compatibility changes, scopes isolated, unused declarations trimmed.
/-
Alpöge–Anonymous–Claude Lean proofs: readable edition

Original source (the archives in original/, the Lean code derived from them in projects/, and the published
statements in statements/):
Copyright 2026 Levent Alpöge

Readable edition (renaming, edits, directory layout, tools), the explorer (explorer/), and the standalone statements
and bridges in further/ (whose definitions are copied from the original source; the bridges in
further/formal-conjectures/ also contain statements copied from Formal Conjectures,
https://github.com/google-deepmind/formal-conjectures, Apache License 2.0):
Copyright 2026 Andrew V. Sutherland

Licensed under the Apache License, Version 2.0 (see LICENSE). You may not use these files except in compliance
with the License. Unless required by applicable law or agreed to in writing, software distributed under the
License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
implied. See the License for the specific language governing permissions and limitations under the License.

The projects depend on Mathlib (https://github.com/leanprover-community/mathlib4), which is not included and is
licensed separately under the Apache License 2.0.
-/
private theorem nonzeroWithZeroLift {α : Type*} {x : WithZero α} (hx : x ≠ 0) :
    ∃ a : α, (a : WithZero α) = x := by
  induction x using WithZero.recZeroCoe with
  | zero => exact (hx rfl).elim
  | coe a => exact ⟨a, rfl⟩

-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/ArtinReciprocity/NumberFieldIsGaloisCondition.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
open NumberField NumberField.InfinitePlace
noncomputable section
open scoped Classical
variable (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
def IdealIsMaximalCondition (p : Ideal (𝓞 K)) : Prop :=
  ∃ Q : Ideal (𝓞 M), Q.IsMaximal ∧ Q.under (𝓞 K) = p ∧ Q.inertia Gal(M/K) ≠ ⊥
def infinitePlaceIsReal_2 : Finset {v : InfinitePlace K // v.IsReal} :=
  Finset.univ.filter fun v => ∃ w : InfinitePlace M, w.comap (algebraMap K M) = v.1 ∧ w.IsComplex
def EmbeddingOfIsRealCondition (m : Ideal (𝓞 K)) (a : 𝓞 K) : Prop :=
  a ≠ 0 ∧ a - 1 ∈ m ∧ ∀ v ∈ infinitePlaceIsReal_2 K M, 0 < embedding_of_isReal v.2 (a : K)
def IdealIsCoprimeCondition (m I J : Ideal (𝓞 K)) : Prop :=
  ∃ (a b : 𝓞 K) (A B : Ideal (𝓞 M)), EmbeddingOfIsRealCondition K M m a ∧ EmbeddingOfIsRealCondition K M m b ∧ A ≠ ⊥ ∧ B ≠ ⊥ ∧
    IsCoprime A (m.map (algebraMap (𝓞 K) (𝓞 M))) ∧ IsCoprime B (m.map (algebraMap (𝓞 K) (𝓞 M))) ∧
    Ideal.span {a} * Ideal.relNorm (𝓞 K) A * I = Ideal.span {b} * Ideal.relNorm (𝓞 K) B * J
def IsCommMonObjPointConditionCondition (m : Ideal (𝓞 K)) : Type _ := {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ IsCoprime I m}
def cardQuotInProof (m : Ideal (𝓞 K)) : ℕ :=
  Nat.card (Quot fun I J : IsCommMonObjPointConditionCondition K m => IdealIsCoprimeCondition K M m I.1 J.1)
def NumberFieldIsGaloisCondition_5 : Prop :=
  ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M] [IsGalois K M],
    IsCyclic Gal(M/K) → ∃ m₀ : Ideal (𝓞 K), m₀ ≠ ⊥ ∧
      (∀ p : Ideal (𝓞 K), p.IsMaximal → (m₀ ≤ p ↔ IdealIsMaximalCondition K M p)) ∧
      ∀ m : Ideal (𝓞 K), m ≠ ⊥ → m ≤ m₀ → Module.finrank K M ≤ cardQuotInProof K M m
end
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/KummerIndexBounds/LocalIndex.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
open NumberField NumberField.InfinitePlace
noncomputable section
open scoped Classical
variable (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
def hqGrp_20 (p : Ideal (𝓞 K)) (k : ℕ) : Subgroup Kˣ :=
  Subgroup.closure {a | ∃ x y : 𝓞 K, x ∉ p ∧ y ∉ p ∧ (a : K) * (y : K) = (x : K) ∧ x - y ∈ p ^ k}
def hqGrp_48 : Subgroup Kˣ := (Units.map (Algebra.norm K : M →* K)).range
def localIndexImpl (p : Ideal (𝓞 K)) (k : ℕ) : ℕ := (hqGrp_20 K p k ⊔ hqGrp_48 K M).index
def hqGrp_57 : Subgroup Kˣ :=
  Subgroup.closure {a | ∀ v ∈ infinitePlaceIsReal_2 K M, 0 < embedding_of_isReal v.2 (a : K)}
def subgroupInProof_31 (S : Finset (Ideal (𝓞 K))) : Subgroup Kˣ :=
  ⨅ (q : Ideal (𝓞 K)) (_ : q.IsMaximal ∧ q ∉ S), hqGrp_20 K q 0
def subgroupInProof_39 (S : Finset (Ideal (𝓞 K))) (k : Ideal (𝓞 K) → ℕ) : Subgroup Kˣ :=
  hqGrp_57 K M ⊓ ⨅ p ∈ S, (hqGrp_20 K p (k p) ⊔ hqGrp_48 K M)
def cardIdeal (p : Ideal (𝓞 K)) : ℕ :=
  Nat.card {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p}
def IdealSpanCondition_4 (F : Type) [Field F] [NumberField F] (P : Ideal (𝓞 F) → Prop) : Prop :=
  ∀ I : Ideal (𝓞 F), I ≠ ⊥ → ∃ (J : Ideal (𝓞 F)) (a b : 𝓞 F), a ≠ 0 ∧ b ≠ 0 ∧ J ≠ ⊥ ∧
    Ideal.span {a} * I = Ideal.span {b} * J ∧ ∀ Q : Ideal (𝓞 F), Q.IsMaximal → J ≤ Q → P Q
def finInf (m p : Ideal (𝓞 K)) : ℕ :=
  Multiset.count p (UniqueFactorizationMonoid.normalizedFactors m)
def valueEqZero_7 (m : Ideal (𝓞 K)) : Finset (Ideal (𝓞 K)) :=
  (UniqueFactorizationMonoid.normalizedFactors m).toFinset
end
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/KummerIndexBounds/IndexIdentity.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
theorem indexIdentity_3 {G ι : Type*} [CommGroup G] (s : Finset ι) (H : ι → Subgroup G)
    (hsurj : ∀ g : ι → G, ∃ x : G, ∀ i ∈ s, x * (g i)⁻¹ ∈ H i) :
    (⨅ i ∈ s, H i).index = ∏ i ∈ s, (H i).index := by
  classical
  let φ : G →* ((i : s) → G ⧸ H i) := MonoidHom.pi (fun i => QuotientGroup.mk' (H i))
  have hkerImpl : φ.ker = ⨅ i ∈ s, H i := by
    ext x
    simp only [MonoidHom.mem_ker, φ, funext_iff, MonoidHom.pi_apply, Pi.one_apply,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_iInf, Subtype.forall]
  have hs : Function.Surjective φ := by
    intro y
    obtain ⟨x, hx⟩ := hsurj (fun i => if h : i ∈ s then (y ⟨i, h⟩).out else 1)
    refine ⟨x, funext fun i => ?_⟩
    have h1 := hx i.1 i.2
    rw [dite_cond_eq_true (eq_true i.2)] at h1
    have e : (QuotientGroup.mk x : G ⧸ H i) =
        QuotientGroup.mk (x * ((y ⟨i.1, i.2⟩).out)⁻¹) * QuotientGroup.mk ((y ⟨i.1, i.2⟩).out) := by
      rw [← QuotientGroup.mk_mul, inv_mul_cancel_right]
    show (QuotientGroup.mk x : G ⧸ H i) = y i
    rw [e, (QuotientGroup.eq_one_iff _).2 h1, one_mul]
    exact Quotient.out_eq _
  rw [← hkerImpl, Subgroup.index,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hs).toEquiv, Nat.card_pi]
  exact Finset.prod_coe_sort s (fun i => Nat.card (G ⧸ H i))
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/KummerIndexBounds/EmbeddingOfIsRealIff.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
theorem powIff (p : Ideal (𝓞 K)) [p.IsPrime] (k : ℕ) (a : Kˣ) :
    a ∈ hqGrp_20 K p k ↔
      ∃ x y : 𝓞 K, x ∉ p ∧ y ∉ p ∧ (a : K) * (y : K) = (x : K) ∧ x - y ∈ p ^ k := by
  unfold hqGrp_20
  constructor
  · intro h
    induction h using Subgroup.closure_induction with
    | mem x hx => exact hx
    | one =>
      refine ⟨1, 1, ?_, ?_, by simp, by simp⟩ <;>
        exact (Ideal.ne_top_iff_one p).1 (Ideal.IsPrime.ne_top ‹_›)
    | mul a b _ _ iha ihb =>
      obtain ⟨x, y, hx, hy, he, hm⟩ := iha
      obtain ⟨x', y', hx', hy', heImpl, hm'⟩ := ihb
      refine ⟨x * x', y * y', fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim hx hx',
        fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim hy hy', ?_, ?_⟩
      · calc ((a * b : Kˣ) : K) * ((y * y' : 𝓞 K) : K) = ((a : K) * (y : K)) * ((b : K) * (y' : K)) := by
              push_cast; ring
          _ = ((x * x' : 𝓞 K) : K) := by rw [he, heImpl]; push_cast; ring
      · have e : x * x' - y * y' = x * (x' - y') + y' * (x - y) := by ring
        rw [e]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hm') (Ideal.mul_mem_left _ _ hm)
    | inv a _ iha =>
      obtain ⟨x, y, hx, hy, he, hm⟩ := iha
      refine ⟨y, x, hy, hx, ?_, ?_⟩
      · rw [← he, Units.val_inv_eq_inv_val, ← mul_assoc, inv_mul_cancel₀ a.ne_zero, one_mul]
      · have := neg_mem hm
        rwa [neg_sub] at this
  · intro h
    exact Subgroup.subset_closure h
theorem unfoldSubgroupLe (p : Ideal (𝓞 K)) [p.IsPrime] {k k' : ℕ} (h : k ≤ k') :
    hqGrp_20 K p k' ≤ hqGrp_20 K p k := by
  unfold hqGrp_20
  apply Subgroup.closure_mono
  rintro a ⟨x, y, hx, hy, he, hm⟩
  exact ⟨x, y, hx, hy, he, Ideal.pow_le_pow_right h hm⟩
theorem embeddingOfIsRealIff (a : Kˣ) :
    a ∈ hqGrp_57 K M ↔ ∀ v ∈ infinitePlaceIsReal_2 K M, 0 < embedding_of_isReal v.2 (a : K) := by
  unfold hqGrp_57
  constructor
  · intro h
    induction h using Subgroup.closure_induction with
    | mem x hx => exact hx
    | one => intro v _; simp
    | mul a b _ _ iha ihb =>
      intro v hvImpl
      rw [Units.val_mul, map_mul]
      exact mul_pos (iha v hvImpl) (ihb v hvImpl)
    | inv a _ iha =>
      intro v hvImpl
      rw [Units.val_inv_eq_inv_val, map_inv₀]
      exact inv_pos.mpr (iha v hvImpl)
  · intro h
    exact Subgroup.subset_closure h
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/KummerIndexBounds/TendstoIdentity.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
private lemma mulPos_16 {a b c : ℝ} (h1 : 0 < a * b) (h2 : 0 < b * c) : 0 < a * c := by
  by_contra h
  push Not at h
  nlinarith [mul_pos h1 h2, mul_self_nonneg b]
private lemma mulPos_19 {x y : ℝ} (h : |y - x| < |y|) : 0 < x * y := by
  rcases lt_trichotomy y 0 with hy | hy | hy
  · rw [abs_of_neg hy] at h
    have h' := abs_lt.1 h
    nlinarith [h'.1, h'.2]
  · subst hy
    simp at h
    exact absurd h (not_lt.2 (abs_nonneg _))
  · rw [abs_of_pos hy] at h
    have h' := abs_lt.1 h
    nlinarith [h'.1, h'.2]
private lemma infinitePlaceLtEmbeddingOfIsReal_2 (z : InfinitePlace K → K) (hz : ∀ v, z v ≠ 0) :
    ∃ t : K, ∀ v : {v : InfinitePlace K // v.IsReal},
      0 < embedding_of_isReal v.2 t * embedding_of_isReal v.2 (z v) := by
  obtain ⟨v₀, hv₀⟩ := Finite.exists_min (fun v : InfinitePlace K => v (z v))
  have hr : 0 < v₀ (z v₀) := v₀.pos_iff.2 (hz v₀)
  obtain ⟨t, ht⟩ := Metric.denseRange_iff.1 (denseRange_algebraMap_pi K)
    (fun v => WithAbs.toAbs v.1 (z v)) _ hr
  refine ⟨t, fun v => ?_⟩
  have h1 := (dist_le_pi_dist _ _ v.1).trans_lt ht
  have h2 : v.1 (z v.1 - t) < v.1 (z v.1) := by
    have e : dist (WithAbs.toAbs v.1.1 (z v.1))
        ((algebraMap K ((w : InfinitePlace K) → WithAbs w.1) t) v.1) = v.1 (z v.1 - t) := by
      rw [dist_eq_norm]
      exact WithAbs.norm_toAbs_eq _ _
    rw [e] at h1
    exact h1.trans_le (hv₀ v.1)
  rw [← norm_embedding_of_isReal v.2, ← norm_embedding_of_isReal v.2, map_sub,
    Real.norm_eq_abs, Real.norm_eq_abs] at h2
  exact mulPos_19 h2
private lemma infinitePlaceLtEmbeddingOfIsReal (z : InfinitePlace K → K) (hz : ∀ v, z v ≠ 0) :
    ∃ t : 𝓞 K, ∀ v : {v : InfinitePlace K // v.IsReal},
      0 < embedding_of_isReal v.2 (algebraMap (𝓞 K) K t) * embedding_of_isReal v.2 (z v) := by
  obtain ⟨t, ht⟩ := infinitePlaceLtEmbeddingOfIsReal_2 z hz
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (𝓞 K) t
  have hy0 : algebraMap (𝓞 K) K y ≠ 0 := fun h =>
    nonZeroDivisors.ne_zero hy ((IsFractionRing.injective (𝓞 K) K) (by rw [h, map_zero]))
  refine ⟨x * y, fun v => ?_⟩
  have hNeInProof : embedding_of_isReal v.2 (algebraMap (𝓞 K) K y) ≠ 0 := (map_ne_zero _).2 hy0
  have hsq : 0 < embedding_of_isReal v.2 (algebraMap (𝓞 K) K y) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hNeInProof))
  have e : algebraMap (𝓞 K) K (x * y) =
      (algebraMap (𝓞 K) K x / algebraMap (𝓞 K) K y) * (algebraMap (𝓞 K) K y) ^ 2 := by
    rw [map_mul]
    field_simp
  rw [e, map_mul, map_pow, mul_right_comm]
  exact mul_pos (ht v) hsq
private lemma powIdentity_564 (p : Ideal (𝓞 K)) [hp : p.IsMaximal] (k : ℕ) (c : 𝓞 K)
    (hc : c ≠ 0) :
    ∃ n : ℕ, ∀ X : 𝓞 K, X - c ∈ p ^ n →
      ∃ x y : 𝓞 K, x ∉ p ∧ y ∉ p ∧ X * y = c * x ∧ x - y ∈ p ^ k := by
  have hspanImpl : Ideal.span {c} ≠ 0 := by
    rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  have hpu : ¬ IsUnit p := by
    rw [Ideal.isUnit_iff]
    exact hp.ne_top
  obtain ⟨v, J, hJImpl, hcJ⟩ := WfDvdMonoid.max_power_factor' hspanImpl hpu
  rw [Ideal.dvd_iff_le, SetLike.not_le_iff_exists] at hJImpl
  obtain ⟨z, hzJ, hPowEqPolynomial_2⟩ := hJImpl
  refine ⟨v + (k + 1), fun X hX => ?_⟩
  rw [pow_add] at hX
  have hmem : z * (X - c) ∈ Ideal.span {c} * p ^ (k + 1) := by
    have e : Ideal.span {c} * p ^ (k + 1) = J * (p ^ v * p ^ (k + 1)) := by
      rw [hcJ]
      ring
    rw [e]
    exact Ideal.mul_mem_mul hzJ hX
  obtain ⟨f, hf, hfe⟩ := Ideal.mem_span_singleton_mul.1 hmem
  have hfp : f ∈ p := Ideal.pow_le_self (Nat.succ_ne_zero k) hf
  refine ⟨z + f, z, fun h => hPowEqPolynomial_2 ((Ideal.add_mem_iff_left p hfp).1 h), hPowEqPolynomial_2, ?_, ?_⟩
  · linear_combination -hfe
  · rw [add_sub_cancel_left]
    exact Ideal.pow_le_pow_right (Nat.le_succ k) hf
private lemma mulMembership_48 (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (k : Ideal (𝓞 K) → ℕ) (a : Ideal (𝓞 K) → Kˣ) :
    ∃ b : Kˣ, ∀ p ∈ S, b * (a p)⁻¹ ∈ hqGrp_20 K p (k p) := by
  have hp0 : ∀ p ∈ S, p ≠ ⊥ := fun p hp =>
    haveI := hS p hp
    (Ideal.bot_lt_of_maximal p (RingOfIntegers.not_isField K)).ne'
  obtain ⟨D, hD⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (𝓞 K)) S
    (fun p => (a p : K))
  choose! c hc using fun p (hp : p ∈ S) => RingHom.mem_rangeS.1 (hD p hp)
  have algebraMapInProof_152 : algebraMap (𝓞 K) K D ≠ 0 := fun h =>
    nonZeroDivisors.ne_zero D.2 ((IsFractionRing.injective (𝓞 K) K) (by rw [h, map_zero]))
  have hcKImpl : ∀ p ∈ S, algebraMap (𝓞 K) K (c p) = algebraMap (𝓞 K) K D * (a p : K) :=
    fun p hp => by rw [hc p hp, Algebra.smul_def]
  have hc0 : ∀ p ∈ S, c p ≠ 0 := fun p hp h => by
    have := hcKImpl p hp
    rw [h, map_zero] at this
    exact mul_ne_zero algebraMapInProof_152 (a p).ne_zero this.symm
  have hloc : ∀ p ∈ S, ∃ n : ℕ, ∀ X : 𝓞 K, X - c p ∈ p ^ n →
      ∃ x y : 𝓞 K, x ∉ p ∧ y ∉ p ∧ X * y = c p * x ∧ x - y ∈ p ^ k p := fun p hp =>
    haveI := hS p hp
    powIdentity_564 p (k p) (c p) (hc0 p hp)
  choose! n hn using hloc
  obtain ⟨X, hX⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := S) id n
    (fun p hp => Ideal.prime_of_isPrime (hp0 p hp) (hS p hp).isPrime)
    (fun i _ j _ hij => hij) (fun p => c p.1)
  by_cases hClosedBallMembership : X = 0
  · refine ⟨1, fun p hp => ?_⟩
    exfalso
    obtain ⟨x, y, hx, hy, hxy, -⟩ := hn p hp X (hX p hp)
    rw [hClosedBallMembership, zero_mul, eq_comm, mul_eq_zero] at hxy
    rcases hxy with h | h
    · exact hc0 p hp h
    · exact hx (h ▸ p.zero_mem)
  · have uniformPoints_20 : algebraMap (𝓞 K) K X ≠ 0 := fun h =>
      hClosedBallMembership ((IsFractionRing.injective (𝓞 K) K) (by rw [h, map_zero]))
    refine ⟨Units.mk0 _ (div_ne_zero uniformPoints_20 algebraMapInProof_152), fun p hp => ?_⟩
    obtain ⟨x, y, hx, hy, hxy, hk⟩ := hn p hp X (hX p hp)
    apply Subgroup.subset_closure
    refine ⟨x, y, hx, hy, ?_, hk⟩
    have e := congrArg (algebraMap (𝓞 K) K) hxy
    rw [map_mul, map_mul, hcKImpl p hp] at e
    have hap := (a p).ne_zero
    show algebraMap (𝓞 K) K X / algebraMap (𝓞 K) K D * ((a p)⁻¹ : Kˣ) * algebraMap (𝓞 K) K y =
      algebraMap (𝓞 K) K x
    rw [Units.val_inv_eq_inv_val]
    field_simp
    linear_combination e
theorem tendstoIdentity (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (k : Ideal (𝓞 K) → ℕ) (a : Ideal (𝓞 K) → Kˣ) (s : {v : InfinitePlace K // v.IsReal} → Kˣ) :
    ∃ b : Kˣ, (∀ p ∈ S, b * (a p)⁻¹ ∈ hqGrp_20 K p (k p)) ∧
      ∀ v : {v : InfinitePlace K // v.IsReal},
        (0 < embedding_of_isReal v.2 (b : K) ↔ 0 < embedding_of_isReal v.2 (s v : K)) := by
  classical
  have hp0 : ∀ p ∈ S, p ≠ ⊥ := fun p hp =>
    haveI := hS p hp
    (Ideal.bot_lt_of_maximal p (RingOfIntegers.not_isField K)).ne'
  obtain ⟨B, hB⟩ := mulMembership_48 S hS k a
  let z : InfinitePlace K → K := fun v => if h : v.IsReal then (s ⟨v, h⟩ : K) / (B : K) else 1
  have hz : ∀ v, z v ≠ 0 := by
    intro v
    simp only [z]
    split_ifs
    · exact div_ne_zero (s _).ne_zero B.ne_zero
    · exact one_ne_zero
  obtain ⟨t, ht⟩ := infinitePlaceLtEmbeddingOfIsReal z hz
  set N : ℕ := ∏ q ∈ S, Ideal.absNorm (q ^ (k q + 1)) with hXIdentity_2
  have inlInr : N ≠ 0 := Finset.prod_ne_zero_iff.2 fun q hq => by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact pow_ne_zero _ (hp0 q hq)
  have hIdealIdentity_22 : ∀ p ∈ S, (N : 𝓞 K) ∈ p ^ (k p + 1) := fun p hp => by
    rw [hXIdentity_2, Nat.cast_prod]
    exact Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ hp) (Ideal.absNorm_mem _)
  have hσ : ∀ v : {v : InfinitePlace K // v.IsReal},
      embedding_of_isReal v.2 (algebraMap (𝓞 K) K t) ≠ 0 := fun v h => by
    have := ht v
    rw [h, zero_mul] at this
    exact lt_irrefl _ this
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero inlInr
  have logHeightLeFinrank : ∀ᶠ m : ℕ in Filter.atTop, ∀ v : {v : InfinitePlace K // v.IsReal},
      1 < (m : ℝ) * N * |embedding_of_isReal v.2 (algebraMap (𝓞 K) K t)| := by
    rw [Filter.eventually_all]
    intro v
    have hpos : 0 < (N : ℝ) * |embedding_of_isReal v.2 (algebraMap (𝓞 K) K t)| :=
      mul_pos hNpos (abs_pos.2 (hσ v))
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt ((N : ℝ) * |embedding_of_isReal v.2 (algebraMap (𝓞 K) K t)|)⁻¹
    refine Filter.eventually_atTop.2 ⟨m₀, fun m hm => ?_⟩
    have hlt : ((N : ℝ) * |embedding_of_isReal v.2 (algebraMap (𝓞 K) K t)|)⁻¹ < m :=
      hm₀.trans_le (by exact_mod_cast hm)
    calc (1 : ℝ) = ((N : ℝ) * |embedding_of_isReal v.2 (algebraMap (𝓞 K) K t)|)⁻¹ *
          ((N : ℝ) * |embedding_of_isReal v.2 (algebraMap (𝓞 K) K t)|) :=
          (inv_mul_cancel₀ hpos.ne').symm
      _ < m * ((N : ℝ) * |embedding_of_isReal v.2 (algebraMap (𝓞 K) K t)|) :=
          mul_lt_mul_of_pos_right hlt hpos
      _ = m * N * |embedding_of_isReal v.2 (algebraMap (𝓞 K) K t)| := by ring
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.1 logHeightLeFinrank
  have key : ∃ m : ℕ, (∀ v : {v : InfinitePlace K // v.IsReal},
      1 < (m : ℝ) * N * |embedding_of_isReal v.2 (algebraMap (𝓞 K) K t)|) ∧
      (1 + (N : 𝓞 K) * m * t) ≠ 0 := by
    by_cases h : (1 + (N : 𝓞 K) * m₀ * t) = 0
    · refine ⟨2 * m₀, hm₀ _ (by omega), fun h2 => ?_⟩
      have e : (1 : 𝓞 K) + N * ((2 * m₀ : ℕ) : 𝓞 K) * t = 2 * (1 + N * m₀ * t) - 1 := by
        push_cast
        ring
      rw [e, h] at h2
      simp at h2
    · exact ⟨m₀, hm₀ _ le_rfl, h⟩
  obtain ⟨m, hm, hw0⟩ := key
  set w : 𝓞 K := 1 + (N : 𝓞 K) * m * t with hw
  have hwK : algebraMap (𝓞 K) K w ≠ 0 := fun h =>
    hw0 ((IsFractionRing.injective (𝓞 K) K) (by rw [h, map_zero]))
  refine ⟨B * Units.mk0 _ hwK, fun p hp => ?_, fun v => ?_⟩
  · have hw1 : w - 1 ∈ p ^ (k p + 1) := by
      have e : w - 1 = (N : 𝓞 K) * (m * t) := by
        rw [hw]
        ring
      rw [e]
      exact Ideal.mul_mem_right _ _ (hIdealIdentity_22 p hp)
    have hSubEqIdeal : w - 1 ∈ p := Ideal.pow_le_self (Nat.succ_ne_zero _) hw1
    have hIcoEqLeRfl : (1 : 𝓞 K) ∉ p := fun h => (hS p hp).ne_top ((Ideal.eq_top_iff_one _).2 h)
    have hwc : Units.mk0 _ hwK ∈ hqGrp_20 K p (k p) := by
      apply Subgroup.subset_closure
      refine ⟨w, 1, fun h => hIcoEqLeRfl ?_, hIcoEqLeRfl, ?_, Ideal.pow_le_pow_right (Nat.le_succ _) hw1⟩
      · have := p.sub_mem h hSubEqIdeal
        rwa [sub_sub_cancel] at this
      · show algebraMap (𝓞 K) K w * algebraMap (𝓞 K) K 1 = algebraMap (𝓞 K) K w
        rw [map_one, mul_one]
    rw [mul_comm B, mul_assoc]
    exact mul_mem hwc (hB p hp)
  · have algebraMapInProof_169 : embedding_of_isReal v.2 (algebraMap (𝓞 K) K w) =
        1 + N * m * embedding_of_isReal v.2 (algebraMap (𝓞 K) K t) := by
      rw [hw]
      simp
    have h1 : 0 < embedding_of_isReal v.2 (algebraMap (𝓞 K) K w) *
        embedding_of_isReal v.2 (algebraMap (𝓞 K) K t) := by
      rw [algebraMapInProof_169]
      have habs := abs_pos.2 (hσ v)
      have hq : (m : ℝ) * N * |embedding_of_isReal v.2 (algebraMap (𝓞 K) K t)| *
          |embedding_of_isReal v.2 (algebraMap (𝓞 K) K t)| =
          (m : ℝ) * N * (embedding_of_isReal v.2 (algebraMap (𝓞 K) K t) *
            embedding_of_isReal v.2 (algebraMap (𝓞 K) K t)) := by
        rw [mul_assoc _ |_|, abs_mul_abs_self]
      nlinarith [mul_lt_mul_of_pos_right (hm v) habs,
        neg_abs_le (embedding_of_isReal v.2 (algebraMap (𝓞 K) K t))]
    have h2 := ht v
    have hzvImpl : z v.1 = (s v : K) / (B : K) := by
      simp [z, v.2]
    rw [hzvImpl, map_div₀] at h2
    have h3 := mulPos_16 h1 h2
    have hB0 : embedding_of_isReal v.2 (B : K) ≠ 0 := (map_ne_zero _).2 B.ne_zero
    apply pos_iff_pos_of_mul_pos
    have e : embedding_of_isReal v.2 ((B * Units.mk0 _ hwK : Kˣ) : K) *
        embedding_of_isReal v.2 (s v : K) =
        embedding_of_isReal v.2 (B : K) ^ 2 * (embedding_of_isReal v.2 (algebraMap (𝓞 K) K w) *
          (embedding_of_isReal v.2 (s v : K) / embedding_of_isReal v.2 (B : K))) := by
      rw [Units.val_mul, Units.val_mk0, map_mul]
      field_simp
    rw [e]
    exact mul_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hB0))) h3
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/KummerIndexBounds/SubgroupEqCard.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
private lemma mulIdentity_1013 (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    (if 0 < x * y then (1 : ℤˣ) else -1) =
      (if 0 < x then (1 : ℤˣ) else -1) * (if 0 < y then (1 : ℤˣ) else -1) := by
  rcases hx.lt_or_gt with hx | hx <;> rcases hy.lt_or_gt with hy | hy
  · rw [if_pos (mul_pos_of_neg_of_neg hx hy), if_neg (not_lt.mpr hx.le), if_neg (not_lt.mpr hy.le)]
    decide
  · rw [if_neg (not_lt.mpr (mul_neg_of_neg_of_pos hx hy).le), if_neg (not_lt.mpr hx.le),
      if_pos hy]
    decide
  · rw [if_neg (not_lt.mpr (mul_neg_of_pos_of_neg hx hy).le), if_pos hx,
      if_neg (not_lt.mpr hy.le)]
    decide
  · rw [if_pos (mul_pos hx hy), if_pos hx, if_pos hy]
    decide
private noncomputable def toFunEmbeddingOfIsReal (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] : Kˣ →* (↥(infinitePlaceIsReal_2 K M) → ℤˣ) where
  toFun a v := if 0 < embedding_of_isReal v.1.2 (a : K) then 1 else -1
  map_one' := by
    funext v
    simp
  map_mul' a b := by
    funext v
    simp only [Units.val_mul, map_mul, Pi.mul_apply]
    exact mulIdentity_1013 _ _ (by simp) (by simp)
omit [IsGalois K M] in
private lemma embeddingOfIsRealIdentity_2 (a : Kˣ) (v : ↥(infinitePlaceIsReal_2 K M)) :
    toFunEmbeddingOfIsReal K M a v = if 0 < embedding_of_isReal v.1.2 (a : K) then 1 else -1 := rfl
private lemma kerEqSubgroup_2 : (toFunEmbeddingOfIsReal K M).ker = hqGrp_57 K M := by
  ext a
  rw [MonoidHom.mem_ker, embeddingOfIsRealIff, funext_iff]
  constructor
  · intro h v hvImpl
    have := h ⟨v, hvImpl⟩
    rw [embeddingOfIsRealIdentity_2, Pi.one_apply] at this
    by_contra hc
    rw [if_neg hc] at this
    exact absurd this (by decide : (-1 : ℤˣ) ≠ 1)
  · intro h v
    rw [embeddingOfIsRealIdentity_2, Pi.one_apply, if_pos (h v.1 v.2)]
private lemma surjectiveInProof_56 : Function.Surjective (toFunEmbeddingOfIsReal K M) := by
  classical
  intro f
  let s : {v : InfinitePlace K // v.IsReal} → Kˣ := fun v =>
    if h : v ∈ infinitePlaceIsReal_2 K M then (if f ⟨v, h⟩ = 1 then 1 else -1) else 1
  obtain ⟨b, -, hb⟩ := tendstoIdentity (K := K) ∅ (by simp) (fun _ => 0) (fun _ => 1) s
  refine ⟨b, ?_⟩
  funext v
  rw [embeddingOfIsRealIdentity_2]
  have hsvImpl : s v.1 = if f v = 1 then 1 else -1 := by
    simp only [s, dif_pos v.2]
  have hb' := hb v.1
  rw [hsvImpl] at hb'
  rcases Int.units_eq_one_or (f v) with h1 | h1
  · rw [if_pos h1] at hb'
    rw [h1, if_pos (hb'.mpr (by simp))]
  · have hNeInProof : f v ≠ 1 := by rw [h1]; decide
    rw [if_neg hNeInProof] at hb'
    rw [h1, if_neg]
    rw [hb']
    simp
theorem subgroupEqCard : (hqGrp_57 K M).index = 2 ^ (infinitePlaceIsReal_2 K M).card := by
  rw [← kerEqSubgroup_2, Subgroup.index_ker,
    (MonoidHom.range_eq_top (f := toFunEmbeddingOfIsReal K M)).mpr surjectiveInProof_56, Subgroup.card_top,
    Nat.card_fun, Nat.card_eq_fintype_card (α := ℤˣ), Fintype.card_units_int,
    Nat.card_eq_fintype_card, Fintype.card_coe]
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/KummerIndexBounds/LocalIndexLeIndex.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
theorem localIndexLeIndex (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (k : Ideal (𝓞 K) → ℕ) :
    (∏ p ∈ S, localIndexImpl K M p (k p)) * 2 ^ (infinitePlaceIsReal_2 K M).card ≤ (subgroupInProof_39 K M S k).index := by
  classical
  set H : Option (Ideal (𝓞 K)) → Subgroup Kˣ :=
    fun i => Option.elim i (hqGrp_57 K M) (fun p => hqGrp_20 K p (k p) ⊔ hqGrp_48 K M) with hH
  set e : Ideal (𝓞 K) ↪ Option (Ideal (𝓞 K)) := ⟨some, Option.some_injective _⟩ with he
  set s : Finset (Option (Ideal (𝓞 K))) := insert none (S.map e) with hs
  have hnone : none ∉ S.map e := by simp [he]
  have hinf : (⨅ i ∈ s, H i) = subgroupInProof_39 K M S k := by
    ext x
    simp [hs, he, hH, subgroupInProof_39, Subgroup.mem_iInf, Subgroup.mem_inf]
  have hsurj : ∀ g : Option (Ideal (𝓞 K)) → Kˣ, ∃ x : Kˣ, ∀ i ∈ s, x * (g i)⁻¹ ∈ H i := by
    intro g
    obtain ⟨b, hb1, hb2⟩ := tendstoIdentity S hS k (fun p => g (some p)) (fun _ => g none)
    refine ⟨b, ?_⟩
    intro i hi
    rcases i with _ | p
    · show b * (g none)⁻¹ ∈ hqGrp_57 K M
      rw [embeddingOfIsRealIff]
      intro v _
      have hvImpl := hb2 v
      have hbx : embedding_of_isReal v.2 (b : K) ≠ 0 :=
        (map_ne_zero _).mpr (Units.ne_zero b)
      have hgx : embedding_of_isReal v.2 ((g none : Kˣ) : K) ≠ 0 :=
        (map_ne_zero _).mpr (Units.ne_zero _)
      rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, ← div_eq_mul_inv, div_pos_iff]
      rcases lt_or_gt_of_ne hgx with hg | hg
      · right
        refine ⟨?_, hg⟩
        rcases lt_or_gt_of_ne hbx with h | h
        · exact h
        · exact absurd (hvImpl.mp h) (not_lt.mpr hg.le)
      · left
        exact ⟨hvImpl.mpr hg, hg⟩
    · have hp : p ∈ S := by simpa [hs, he] using hi
      exact Subgroup.mem_sup_left (hb1 p hp)
  have hidx := indexIdentity_3 s H hsurj
  rw [hinf, hs, Finset.prod_insert hnone, Finset.prod_map] at hidx
  rw [hidx]
  have h0 : (H none).index = 2 ^ (infinitePlaceIsReal_2 K M).card := subgroupEqCard
  rw [h0, mul_comm]
  apply le_of_eq
  congr 1
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/ArtinReciprocity/RelNormSpanSingletonMulSpanSingleton.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace AlgebraMapCondition_5
open NumberField NumberField.InfinitePlace Filter Topology
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}
theorem oneNeZeroInProof_4 (m : Ideal (𝓞 K)) : EmbeddingOfIsRealCondition K M m 1 := by
  refine ⟨one_ne_zero, by simp, fun v _ => ?_⟩
  simp
theorem EmbeddingOfIsRealCondition.mul {a b : 𝓞 K} (ha : EmbeddingOfIsRealCondition K M m a) (hb : EmbeddingOfIsRealCondition K M m b) :
    EmbeddingOfIsRealCondition K M m (a * b) := by
  obtain ⟨ha0, ha1Impl, hBMembershipEqLtOfLtOfLe⟩ := ha
  obtain ⟨hb0Impl, hb1, hNormEqLtOfLeOfLt_2⟩ := hb
  refine ⟨mul_ne_zero ha0 hb0Impl, ?_, fun v hvImpl => ?_⟩
  · have e : a * b - 1 = (a - 1) * b + (b - 1) := by ring
    rw [e]
    exact add_mem (Ideal.mul_mem_right _ _ ha1Impl) hb1
  · have := mul_pos (hBMembershipEqLtOfLtOfLe v hvImpl) (hNormEqLtOfLeOfLt_2 v hvImpl)
    simpa [map_mul] using this
theorem topNeBotIdeal (I : Ideal (𝓞 K)) : IdealIsCoprimeCondition K M m I I := by
  refine ⟨1, 1, ⊤, ⊤, oneNeZeroInProof_4 m, oneNeZeroInProof_4 m, top_ne_bot, top_ne_bot, ?_, ?_, rfl⟩ <;>
  · rw [← Ideal.one_eq_top]; exact isCoprime_one_left
theorem relNormInProof {I J : Ideal (𝓞 K)} (h : IdealIsCoprimeCondition K M m I J) : IdealIsCoprimeCondition K M m J I := by
  obtain ⟨a, b, A, B, ha, hb, hA, hB, hCNotMemAdjoin, hCBound_2, he⟩ := h
  exact ⟨b, a, B, A, hb, ha, hB, hA, hCBound_2, hCNotMemAdjoin, he.symm⟩
theorem heMulNeZero {I J L : Ideal (𝓞 K)} (h₁ : IdealIsCoprimeCondition K M m I J)
    (h₂ : IdealIsCoprimeCondition K M m J L) : IdealIsCoprimeCondition K M m I L := by
  obtain ⟨a, b, A, B, ha, hb, hA, hB, hCNotMemAdjoin, hCBound_2, he⟩ := h₁
  obtain ⟨c, d, C, D, hc, hd, hC, hD, hcCImpl, hComputableGt, heImpl⟩ := h₂
  refine ⟨a * c, b * d, A * C, B * D, EmbeddingOfIsRealCondition.mul ha hc, EmbeddingOfIsRealCondition.mul hb hd, mul_ne_zero hA hC, mul_ne_zero hB hD,
    hCNotMemAdjoin.mul_left hcCImpl, hCBound_2.mul_left hComputableGt, ?_⟩
  rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
    map_mul, map_mul]
  calc Ideal.span {a} * Ideal.span {c} * (Ideal.relNorm (𝓞 K) A * Ideal.relNorm (𝓞 K) C) * I
      = (Ideal.span {a} * Ideal.relNorm (𝓞 K) A * I) * (Ideal.span {c} * Ideal.relNorm (𝓞 K) C) := by
        ring
    _ = (Ideal.span {b} * Ideal.relNorm (𝓞 K) B * J) * (Ideal.span {c} * Ideal.relNorm (𝓞 K) C) := by
        rw [he]
    _ = (Ideal.span {b} * Ideal.relNorm (𝓞 K) B) * (Ideal.span {c} * Ideal.relNorm (𝓞 K) C * J) := by
        ring
    _ = (Ideal.span {b} * Ideal.relNorm (𝓞 K) B) * (Ideal.span {d} * Ideal.relNorm (𝓞 K) D * L) := by
        rw [heImpl]
    _ = Ideal.span {b} * Ideal.span {d} * (Ideal.relNorm (𝓞 K) B * Ideal.relNorm (𝓞 K) D) * L := by
        ring
theorem heMulNeZero_2 {I J I' J' : Ideal (𝓞 K)} (h : IdealIsCoprimeCondition K M m I J)
    (h' : IdealIsCoprimeCondition K M m I' J') : IdealIsCoprimeCondition K M m (I * I') (J * J') := by
  obtain ⟨a, b, A, B, ha, hb, hA, hB, hCNotMemAdjoin, hCBound_2, he⟩ := h
  obtain ⟨c, d, C, D, hc, hd, hC, hD, hcCImpl, hComputableGt, heImpl⟩ := h'
  refine ⟨a * c, b * d, A * C, B * D, EmbeddingOfIsRealCondition.mul ha hc, EmbeddingOfIsRealCondition.mul hb hd, mul_ne_zero hA hC, mul_ne_zero hB hD,
    hCNotMemAdjoin.mul_left hcCImpl, hCBound_2.mul_left hComputableGt, ?_⟩
  rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
    map_mul, map_mul]
  calc Ideal.span {a} * Ideal.span {c} * (Ideal.relNorm (𝓞 K) A * Ideal.relNorm (𝓞 K) C) * (I * I')
      = (Ideal.span {a} * Ideal.relNorm (𝓞 K) A * I) * (Ideal.span {c} * Ideal.relNorm (𝓞 K) C * I') := by
        ring
    _ = (Ideal.span {b} * Ideal.relNorm (𝓞 K) B * J) * (Ideal.span {d} * Ideal.relNorm (𝓞 K) D * J') := by
        rw [he, heImpl]
    _ = Ideal.span {b} * Ideal.span {d} * (Ideal.relNorm (𝓞 K) B * Ideal.relNorm (𝓞 K) D) * (J * J') := by
        ring
theorem mulAssocMulRightCancel {I J L : Ideal (𝓞 K)} (hL : L ≠ ⊥)
    (h : IdealIsCoprimeCondition K M m (I * L) (J * L)) : IdealIsCoprimeCondition K M m I J := by
  obtain ⟨a, b, A, B, ha, hb, hA, hB, hCNotMemAdjoin, hCBound_2, he⟩ := h
  refine ⟨a, b, A, B, ha, hb, hA, hB, hCNotMemAdjoin, hCBound_2, ?_⟩
  rw [← mul_assoc, ← mul_assoc] at he
  exact mul_right_cancel₀ hL he
theorem mulNeIsCoprime {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥ ∧ IsCoprime I m) (hJImpl : J ≠ ⊥ ∧ IsCoprime J m) :
    I * J ≠ ⊥ ∧ IsCoprime (I * J) m :=
  ⟨mul_ne_zero hI.1 hJImpl.1, hI.2.mul_left hJImpl.2⟩
theorem idealNeIsCoprime (m : Ideal (𝓞 K)) : (⊤ : Ideal (𝓞 K)) ≠ ⊥ ∧ IsCoprime (⊤ : Ideal (𝓞 K)) m := by
  refine ⟨top_ne_bot, ?_⟩
  rw [← Ideal.one_eq_top]
  exact isCoprime_one_left
theorem idealNeIsCoprime_2 {a : 𝓞 K} (ha : a ≠ 0) (h1 : a - 1 ∈ m) :
    Ideal.span {a} ≠ ⊥ ∧ IsCoprime (Ideal.span {a}) m := by
  refine ⟨by simpa [Ideal.span_singleton_eq_bot] using ha, ?_⟩
  rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
  have e : (1 : 𝓞 K) = a + -(a - 1) := by ring
  rw [e]
  exact Submodule.mem_sup.mpr ⟨a, Ideal.mem_span_singleton_self a, -(a - 1), m.neg_mem h1, rfl⟩
end AlgebraMapCondition_5
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/ArtinReciprocity/QuotientCarrier.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace AlgebraMapCondition_5
open NumberField NumberField.InfinitePlace Filter Topology
variable (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] (m : Ideal (𝓞 K))
def submonoidIdeal : Submonoid (Ideal (𝓞 K)) where
  carrier := {I | I ≠ ⊥ ∧ IsCoprime I m}
  mul_mem' := fun ha hb => mulNeIsCoprime ha hb
  one_mem' := by
    rw [Ideal.one_eq_top]
    exact idealNeIsCoprime m
def conSubmonoidIdeal : Con (submonoidIdeal K m) where
  r I J := IdealIsCoprimeCondition K M m I.1 J.1
  iseqv := ⟨fun I => topNeBotIdeal I.1, fun h => relNormInProof h,
    fun h₁ h₂ => heMulNeZero h₁ h₂⟩
  mul' := fun h h' => heMulNeZero_2 h h'
abbrev QuotientCarrier : Type := (conSubmonoidIdeal K M m).Quotient
variable {K M m}
def quotientCarrier_3 {I : Ideal (𝓞 K)} (hI : I ≠ ⊥ ∧ IsCoprime I m) : QuotientCarrier K M m :=
  (conSubmonoidIdeal K M m).mk' ⟨I, hI⟩
variable (K M m) in
theorem cardIdentity_23 : Nat.card (QuotientCarrier K M m) = cardQuotInProof K M m := by
  unfold cardQuotInProof
  symm
  apply Nat.card_congr
  exact Quot.congr
    { toFun := fun I => ⟨I.1, I.2⟩
      invFun := fun I => ⟨I.1, I.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } (fun _ _ => Iff.rfl)
variable (K M m) in
theorem isCancelMulQuotientCarrier : IsCancelMul (QuotientCarrier K M m) := by
  have hl : ∀ a b c : QuotientCarrier K M m, a * b = a * c → b = c := by
    intro a b c
    induction a using Con.induction_on with
    | H x =>
    induction b using Con.induction_on with
    | H y =>
    induction c using Con.induction_on with
    | H z =>
    intro h
    rw [← Con.coe_mul, ← Con.coe_mul, Con.eq] at h
    rw [Con.eq]
    have h' : IdealIsCoprimeCondition K M m (y.1 * x.1) (z.1 * x.1) := by
      rw [mul_comm y.1, mul_comm z.1]
      exact h
    exact mulAssocMulRightCancel x.2.1 h'
  exact
    { mul_left_cancel := fun a b c h => hl a b c h
      mul_right_cancel := fun a b c h => by
        have h' : a * b = a * c := by
          rw [mul_comm a b, mul_comm a c]
          exact h
        exact hl a b c h' }
theorem quotientCarrier_5 {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥ ∧ IsCoprime I m) (hJImpl : J ≠ ⊥ ∧ IsCoprime J m) :
    quotientCarrier_3 (M := M) hI = quotientCarrier_3 hJImpl ↔ IdealIsCoprimeCondition K M m I J := by
  exact (conSubmonoidIdeal K M m).eq
theorem quotientCarrier_4 {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥ ∧ IsCoprime I m) (hJImpl : J ≠ ⊥ ∧ IsCoprime J m) :
    quotientCarrier_3 (M := M) (mulNeIsCoprime hI hJImpl) = quotientCarrier_3 hI * quotientCarrier_3 hJImpl := by
  unfold quotientCarrier_3
  rw [← map_mul]
  rfl
theorem quotientCarrier_2 : quotientCarrier_3 (M := M) (idealNeIsCoprime m) = 1 := by
  unfold quotientCarrier_3
  rw [← map_one ((conSubmonoidIdeal K M m).mk')]
  congr 1
  exact Subtype.ext Ideal.one_eq_top.symm
theorem quotientCarrierEqX (x : QuotientCarrier K M m) :
    ∃ (I : Ideal (𝓞 K)) (hI : I ≠ ⊥ ∧ IsCoprime I m), quotientCarrier_3 hI = x := by
  obtain ⟨y, hy⟩ := Con.mk'_surjective x
  exact ⟨y.1, y.2, hy⟩
end AlgebraMapCondition_5
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/ArtinReciprocity/ValuePos.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
open NumberField NumberField.InfinitePlace
open scoped nonZeroDivisors
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
private lemma quotInProof_3 {α β : Type} [Finite β] (r : α → α → Prop) (f : α → β)
    (h : ∀ a b, f a = f b → r a b) : Finite (Quot r) := by
  classical
  let g : Set.range f → Quot r := fun y => Quot.mk r y.2.choose
  refine Finite.of_surjective g ?_
  intro q
  induction q using Quot.ind with
  | mk a =>
    refine ⟨⟨f a, a, rfl⟩, ?_⟩
    have hs : f (⟨f a, a, rfl⟩ : Set.range f).2.choose = f a :=
      (⟨f a, a, rfl⟩ : Set.range f).2.choose_spec
    exact Quot.sound (h _ _ hs)
private lemma jNeIsCoprime (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (c : ClassGroup (𝓞 K)) :
    ∃ J : Ideal (𝓞 K), J ≠ ⊥ ∧ IsCoprime J m ∧
      ∀ (I : Ideal (𝓞 K)) (hI : I ∈ (Ideal (𝓞 K))⁰), ClassGroup.mk0 ⟨I, hI⟩ = c →
        (I * J).IsPrincipal := by
  obtain ⟨R, rfl⟩ := ClassGroup.mk0_surjective c
  have hR : (R : Ideal (𝓞 K)) ≠ ⊥ := nonZeroDivisors.coe_ne_zero R
  have key : ∃ y : 𝓞 K, y ≠ 0 ∧ y ∈ (R : Ideal (𝓞 K)) ∧
      (m = ⊤ ∨ (R : Ideal (𝓞 K)) * m ⊔ Ideal.span {y} = R) := by
    by_cases hmt : m = ⊤
    · obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hR
      exact ⟨y, hy0, hy, Or.inl hmt⟩
    · obtain ⟨y, hy⟩ := IsDedekindDomain.exists_sup_span_eq
        (Ideal.mul_le_left : (R : Ideal (𝓞 K)) * m ≤ R) (mul_ne_zero hR hm)
      have hyR : y ∈ (R : Ideal (𝓞 K)) :=
        hy ▸ (le_sup_right : Ideal.span {y} ≤ _) (Ideal.mem_span_singleton_self y)
      refine ⟨y, ?_, hyR, Or.inr hy⟩
      rintro rfl
      apply hmt
      rw [Ideal.span_singleton_eq_bot.mpr rfl, sup_bot_eq] at hy
      apply mul_left_cancel₀ hR
      rw [Ideal.mul_top, hy]
  obtain ⟨y, hy0, hyR, hcop⟩ := key
  obtain ⟨J, hJImpl⟩ := Ideal.dvd_span_singleton.mpr hyR
  have hJ0Impl : J ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hJImpl
    exact hy0 hJImpl
  have hJ' : J ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_of_ne_zero hJ0Impl
  refine ⟨J, hJ0Impl, ?_, ?_⟩
  · rcases hcop with h | h
    · rw [h, Ideal.isCoprime_iff_sup_eq, sup_top_eq]
    · rw [Ideal.isCoprime_iff_sup_eq, sup_comm]
      apply mul_left_cancel₀ hR
      rw [Ideal.mul_sup, Ideal.mul_top, ← hJImpl, h]
  · intro I hI hc
    have hIJ : I * J ∈ (Ideal (𝓞 K))⁰ := Submonoid.mul_mem _ hI hJ'
    rw [← ClassGroup.mk0_eq_one_iff hIJ]
    have e : (⟨I * J, hIJ⟩ : (Ideal (𝓞 K))⁰) = ⟨I, hI⟩ * ⟨J, hJ'⟩ := rfl
    rw [e, map_mul, hc, ← map_mul]
    have hIdealEqSubmonoid : (R : Ideal (𝓞 K)) * J ∈ (Ideal (𝓞 K))⁰ := Submonoid.mul_mem _ R.2 hJ'
    refine (ClassGroup.mk0_eq_one_iff hIdealEqSubmonoid).mpr ?_
    rw [← hJImpl]
    exact ⟨⟨y, rfl⟩⟩
private lemma toNatEqPow (m : Ideal (𝓞 K)) (a : 𝓞 K) (h : IsCoprime (Ideal.span {a}) m) :
    ∃ g : 𝓞 K, g ≠ 0 ∧ a * g - 1 ∈ m := by
  rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one, Submodule.mem_sup] at h
  obtain ⟨y, hy, z, hz, hyz⟩ := h
  obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  by_cases hg : g = 0
  · refine ⟨1, one_ne_zero, ?_⟩
    have hz1Impl : z = 1 := by simpa [hg] using hyz
    rw [(Ideal.eq_top_iff_one m).mpr (hz1Impl ▸ hz)]
    exact Submodule.mem_top
  · refine ⟨g, hg, ?_⟩
    have e : a * g - 1 = -z := by linear_combination hyz
    rw [e]
    exact m.neg_mem hz
omit [IsGalois K M] in
private lemma subMemAddMem (m : Ideal (𝓞 K)) (x y g : 𝓞 K) (hx : x ≠ 0) (hy : y ≠ 0) (hg : g ≠ 0)
    (hxg : x * g - 1 ∈ m) (hxy : x - y ∈ m)
    (hs : ∀ v : {v : InfinitePlace K // v.IsReal},
      (0 < embedding_of_isReal v.2 (x : K) ↔ 0 < embedding_of_isReal v.2 (y : K))) :
    EmbeddingOfIsRealCondition K M m (x * y * g ^ 2) := by
  refine ⟨by simp [hx, hy, hg], ?_, ?_⟩
  · have e : x * y * g ^ 2 - 1 = (x * g - 1) * (y * g) + (x * g - 1) - (x - y) * g := by ring
    rw [e]
    exact m.sub_mem (m.add_mem (m.mul_mem_right _ hxg) hxg) (m.mul_mem_right _ hxy)
  · intro v _
    have hx' : embedding_of_isReal v.2 (x : K) ≠ 0 :=
      (map_ne_zero _).mpr (by simpa using hx)
    have hy' : embedding_of_isReal v.2 (y : K) ≠ 0 :=
      (map_ne_zero _).mpr (by simpa using hy)
    have hg' : embedding_of_isReal v.2 (g : K) ≠ 0 :=
      (map_ne_zero _).mpr (by simpa using hg)
    have polynomialEqMvPolynomial : ((x * y * g ^ 2 : 𝓞 K) : K) = (x : K) * (y : K) * (g : K) ^ 2 := by push_cast; ring
    rw [polynomialEqMvPolynomial, map_mul, map_mul, map_pow]
    have hxy' : 0 < embedding_of_isReal v.2 (x : K) * embedding_of_isReal v.2 (y : K) := by
      rcases lt_or_gt_of_ne hx' with h | h
      · have hynImpl : embedding_of_isReal v.2 (y : K) < 0 := by
          rcases lt_or_gt_of_ne hy' with h' | h'
          · exact h'
          · exact absurd ((hs v).mpr h') (not_lt.mpr h.le)
        exact mul_pos_of_neg_of_neg h hynImpl
      · exact mul_pos h ((hs v).mp h)
    exact mul_pos hxy' (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hg')))
theorem valuePos_75 (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) : 0 < cardQuotInProof K M m := by
  classical
  have : Finite (𝓞 K ⧸ m) := Ideal.finiteQuotientOfFreeOfNeBot m hm
  choose J hJ0Impl hJLeIsLocalRing hJpImpl using fun c : ClassGroup (𝓞 K) => jNeIsCoprime m hm c
  have hP : ∀ I : IsCommMonObjPointConditionCondition K m, ∃ a : 𝓞 K,
      I.1 * J (ClassGroup.mk0 ⟨I.1, mem_nonZeroDivisors_of_ne_zero I.2.1⟩) = Ideal.span {a} :=
    fun I => (hJpImpl _ I.1 _ rfl).principal
  choose α hα using hP
  let f : IsCommMonObjPointConditionCondition K m → ClassGroup (𝓞 K) × (𝓞 K ⧸ m) × ({v : InfinitePlace K // v.IsReal} → Bool) :=
    fun I => (ClassGroup.mk0 ⟨I.1, mem_nonZeroDivisors_of_ne_zero I.2.1⟩, Ideal.Quotient.mk m (α I),
      fun v => decide (0 < embedding_of_isReal v.2 ((α I : 𝓞 K) : K)))
  have hNeInProof : ∀ I : IsCommMonObjPointConditionCondition K m, α I ≠ 0 := by
    intro I h0
    have h1 := hα I
    rw [h0, Ideal.span_singleton_eq_bot.mpr rfl] at h1
    rcases Ideal.mul_eq_bot.mp h1 with h | h
    · exact I.2.1 h
    · exact hJ0Impl _ h
  have : Finite (Quot fun I J : IsCommMonObjPointConditionCondition K m => IdealIsCoprimeCondition K M m I.1 J.1) := by
    refine quotInProof_3 _ f ?_
    intro I I' hf
    simp only [f, Prod.mk.injEq] at hf
    obtain ⟨hc, hq, hs⟩ := hf
    have h1 := hα I
    have h2 := hα I'
    rw [← hc] at h2
    have hcop : IsCoprime (Ideal.span {α I}) m := by
      rw [← h1]
      exact I.2.2.mul_left (hJLeIsLocalRing _)
    obtain ⟨γ, hValueNonneg_24, hγ⟩ := toNatEqPow m (α I) hcop
    have hmodImpl : α I - α I' ∈ m := Ideal.Quotient.eq.mp hq
    have hsvImpl : ∀ v : {v : InfinitePlace K // v.IsReal},
        (0 < embedding_of_isReal v.2 ((α I : 𝓞 K) : K) ↔
          0 < embedding_of_isReal v.2 ((α I' : 𝓞 K) : K)) :=
      fun v => decide_eq_decide.mp (congrFun hs v)
    have htop : IsCoprime (⊤ : Ideal (𝓞 M)) (m.map (algebraMap (𝓞 K) (𝓞 M))) :=
      Ideal.isCoprime_iff_sup_eq.mpr (top_sup_eq _)
    refine ⟨α I * α I' * γ ^ 2, α I * α I * γ ^ 2, ⊤, ⊤,
      subMemAddMem m (α I) (α I') γ (hNeInProof I) (hNeInProof I') hValueNonneg_24 hγ hmodImpl hsvImpl,
      subMemAddMem m (α I) (α I) γ (hNeInProof I) (hNeInProof I) hValueNonneg_24 hγ (by simp) (fun v => Iff.rfl),
      top_ne_bot, top_ne_bot, htop, htop, ?_⟩
    rw [Ideal.relNorm_top, Ideal.mul_top, Ideal.mul_top]
    have e1 : Ideal.span {α I * α I' * γ ^ 2} =
        Ideal.span {α I} * Ideal.span {α I'} * Ideal.span {γ ^ 2} := by
      rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton]
    have e2 : Ideal.span {α I * α I * γ ^ 2} =
        Ideal.span {α I} * Ideal.span {α I} * Ideal.span {γ ^ 2} := by
      rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton]
    rw [e1, e2, ← h2]
    nth_rewrite 2 [← h1]
    ring
  have : Nonempty (Quot fun I J : IsCommMonObjPointConditionCondition K m => IdealIsCoprimeCondition K M m I.1 J.1) :=
    ⟨Quot.mk _ (⟨⊤, AlgebraMapCondition_5.idealNeIsCoprime m⟩ : {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ IsCoprime I m})⟩
  exact Nat.card_pos
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/ArtinReciprocity/Ideal.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
noncomputable def idealInProof_38 (S : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) : Ideal (𝓞 K) :=
  (Multiset.filter (· ∉ S) (UniqueFactorizationMonoid.normalizedFactors I)).prod
theorem idealNeIsCoprime_3 (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (S : Finset (Ideal (𝓞 K))) (hS : valueEqZero_7 K m ⊆ S)
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) : idealInProof_38 S I ≠ ⊥ ∧ IsCoprime (idealInProof_38 S I) m := by
  constructor
  · intro h
    have hd : idealInProof_38 S I ∣ I := by
      have h1 : idealInProof_38 S I ∣ (UniqueFactorizationMonoid.normalizedFactors I).prod :=
        Multiset.prod_dvd_prod_of_le (Multiset.filter_le _ _)
      exact h1.trans (UniqueFactorizationMonoid.prod_normalizedFactors hI).dvd
    rw [h, ← Ideal.zero_eq_bot, zero_dvd_iff] at hd
    exact hI (by rw [hd, Ideal.zero_eq_bot])
  · refine Multiset.prod_induction (fun x => IsCoprime x m) _ (fun a b ha hb => ha.mul_left hb)
      isCoprime_one_left ?_
    intro q hq
    rw [Multiset.mem_filter] at hq
    obtain ⟨hqf, hqS⟩ := hq
    have hqp : Prime q := UniqueFactorizationMonoid.prime_of_normalized_factor q hqf
    have hq0Impl : q ≠ ⊥ := by
      intro h0
      apply UniqueFactorizationMonoid.zero_notMem_normalizedFactors I
      rw [Ideal.zero_eq_bot, ← h0]
      exact hqf
    have hqPImpl : q.IsPrime := (Ideal.prime_iff_isPrime hq0Impl).mp hqp
    have hMStrictBound : q.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hq0Impl hqPImpl
    have hnot : ¬ m ≤ q := by
      intro hle
      have hdvd : q ∣ m := Ideal.dvd_iff_le.mpr hle
      have hm0 : m ≠ 0 := by rw [Ideal.zero_eq_bot]; exact hm
      obtain ⟨q', hPolynomialIdentity_10, hMulEqLinearCombination⟩ :=
        UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hm0 hqp.irreducible hdvd
      rw [associated_iff_eq] at hMulEqLinearCombination
      apply hqS
      apply hS
      unfold valueEqZero_7
      rw [Multiset.mem_toFinset, hMulEqLinearCombination]
      exact hPolynomialIdentity_10
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hNeInProof
    exact hnot ((hMStrictBound.eq_of_le hNeInProof le_sup_left).symm ▸ le_sup_right)
private theorem idealIdentity_129 (S : Finset (Ideal (𝓞 K))) (I J : Ideal (𝓞 K)) (hI : I ≠ ⊥)
    (hJImpl : J ≠ ⊥) : idealInProof_38 S (I * J) = idealInProof_38 S I * idealInProof_38 S J := by
  unfold idealInProof_38
  rw [UniqueFactorizationMonoid.normalizedFactors_mul (by rwa [Ideal.zero_eq_bot])
    (by rwa [Ideal.zero_eq_bot]), Multiset.filter_add, Multiset.prod_add]
private theorem idealEqTop_9 (S : Finset (Ideal (𝓞 K))) : idealInProof_38 S (⊤ : Ideal (𝓞 K)) = ⊤ := by
  unfold idealInProof_38
  rw [← Ideal.one_eq_top, UniqueFactorizationMonoid.normalizedFactors_one]
  simp
private theorem quotientCarrier_12 (m : Ideal (𝓞 K)) (I J : Ideal (𝓞 K)) (hI : I ≠ ⊥ ∧ IsCoprime I m)
    (hJImpl : J ≠ ⊥ ∧ IsCoprime J m) (h : I = J) : AlgebraMapCondition_5.quotientCarrier_3 (M := M) hI = AlgebraMapCondition_5.quotientCarrier_3 hJImpl := by
  subst h
  rfl
private theorem isUnitInProof_77 (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (x : AlgebraMapCondition_5.QuotientCarrier K M m) :
    IsUnit x := by
  have : IsCancelMul (AlgebraMapCondition_5.QuotientCarrier K M m) := AlgebraMapCondition_5.isCancelMulQuotientCarrier K M m
  have : Finite (AlgebraMapCondition_5.QuotientCarrier K M m) := by
    apply Nat.finite_of_card_ne_zero
    rw [AlgebraMapCondition_5.cardIdentity_23]
    exact (valuePos_75 (K := K) (M := M) m hm).ne'
  have hinj : Function.Injective (fun y : AlgebraMapCondition_5.QuotientCarrier K M m => x * y) :=
    fun a b h => mul_left_cancel h
  obtain ⟨y, hy⟩ := Finite.injective_iff_surjective.mp hinj 1
  exact isUnit_iff_exists_inv.mpr ⟨y, hy⟩
theorem quotientCarrierIdentity (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (S : Finset (Ideal (𝓞 K)))
    (hS : valueEqZero_7 K m ⊆ S) :
    ∃ Φ : Kˣ →* (AlgebraMapCondition_5.QuotientCarrier K M m)ˣ, ∀ (a : Kˣ) (x : 𝓞 K) (hx : x ≠ 0), (a : K) = x →
      (Φ a : AlgebraMapCondition_5.QuotientCarrier K M m) =
        AlgebraMapCondition_5.quotientCarrier_3 (idealNeIsCoprime_3 m hm S hS _ (Ideal.span_singleton_eq_bot.not.mpr hx)) := by
  classical
  let U : AlgebraMapCondition_5.QuotientCarrier K M m →* (AlgebraMapCondition_5.QuotientCarrier K M m)ˣ :=
    IsUnit.liftRight (MonoidHom.id _) (fun x => isUnitInProof_77 m hm x)
  let c : 𝓞 K → (AlgebraMapCondition_5.QuotientCarrier K M m)ˣ := fun x => if hx : x = 0 then 1 else
    U (AlgebraMapCondition_5.quotientCarrier_3 (idealNeIsCoprime_3 m hm S hS _ (Ideal.span_singleton_eq_bot.not.mpr hx)))
  have hc1 : c 1 = 1 := by
    simp only [c, dif_neg (one_ne_zero (α := 𝓞 K))]
    rw [← map_one U]
    congr 1
    rw [← AlgebraMapCondition_5.quotientCarrier_2 (K := K) (M := M) (m := m)]
    apply quotientCarrier_12
    rw [Ideal.span_singleton_one, idealEqTop_9]
  have hMulLeMulOfNonnegLeftIdentity_15 : ∀ x y : 𝓞 K, x ≠ 0 → y ≠ 0 → c (x * y) = c x * c y := by
    intro x y hx hy
    simp only [c, dif_neg hx, dif_neg hy, dif_neg (mul_ne_zero hx hy)]
    rw [← map_mul]
    congr 1
    rw [← AlgebraMapCondition_5.quotientCarrier_4]
    apply quotientCarrier_12
    rw [← Ideal.span_singleton_mul_span_singleton]
    exact idealIdentity_129 S _ _ (Ideal.span_singleton_eq_bot.not.mpr hx)
      (Ideal.span_singleton_eq_bot.not.mpr hy)
  have key : ∀ x y x' y' : 𝓞 K, x ≠ 0 → y ≠ 0 → x' ≠ 0 → y' ≠ 0 → x * y' = x' * y →
      c x / c y = c x' / c y' := by
    intro x y x' y' hx hy hx' hy' h
    refine (@div_eq_div_iff_mul_eq_mul (AlgebraMapCondition_5.QuotientCarrier K M m)ˣ _
      (c x) (c y) (c x') (c y')).mpr ?_
    rw [← hMulLeMulOfNonnegLeftIdentity_15 x y' hx hy', ← hMulLeMulOfNonnegLeftIdentity_15 x' y hx' hy, h]
  have hInjectiveEqIsLocalization : Function.Injective (algebraMap (𝓞 K) K) := IsFractionRing.injective (𝓞 K) K
  have hrep : ∀ a : Kˣ, ∃ x y : 𝓞 K, x ≠ 0 ∧ y ≠ 0 ∧
      algebraMap (𝓞 K) K x / algebraMap (𝓞 K) K y = a := by
    intro a
    obtain ⟨x, y, hy, h⟩ := IsFractionRing.div_surjective (𝓞 K) (a : K)
    refine ⟨x, y, ?_, nonZeroDivisors.ne_zero hy, h⟩
    rintro rfl
    rw [map_zero, zero_div] at h
    exact a.ne_zero h.symm
  choose num den hnum hden hrep using hrep
  have hWLeD : ∀ (a : Kˣ) (x y : 𝓞 K), x ≠ 0 → y ≠ 0 →
      algebraMap (𝓞 K) K x / algebraMap (𝓞 K) K y = a → c (num a) / c (den a) = c x / c y := by
    intro a x y hx hy h
    apply key _ _ _ _ (hnum a) (hden a) hx hy
    apply hInjectiveEqIsLocalization
    have hd' : algebraMap (𝓞 K) K (den a) ≠ 0 := (map_ne_zero_iff _ hInjectiveEqIsLocalization).mpr (hden a)
    have hy' : algebraMap (𝓞 K) K y ≠ 0 := (map_ne_zero_iff _ hInjectiveEqIsLocalization).mpr hy
    have e := (hrep a).trans h.symm
    rw [div_eq_div_iff hd' hy'] at e
    rw [map_mul, map_mul]
    exact e
  let Φ : Kˣ →* (AlgebraMapCondition_5.QuotientCarrier K M m)ˣ :=
    { toFun := fun a => c (num a) / c (den a)
      map_one' := by
        rw [hWLeD 1 1 1 one_ne_zero one_ne_zero (by simp), div_self']
      map_mul' := by
        intro a b
        rw [hWLeD (a * b) (num a * num b) (den a * den b) (mul_ne_zero (hnum a) (hnum b))
          (mul_ne_zero (hden a) (hden b))
          (by rw [map_mul, map_mul, mul_div_mul_comm, hrep a, hrep b, Units.val_mul]),
          hMulLeMulOfNonnegLeftIdentity_15 _ _ (hnum a) (hnum b), hMulLeMulOfNonnegLeftIdentity_15 _ _ (hden a) (hden b)]
        exact @mul_div_mul_comm (AlgebraMapCondition_5.QuotientCarrier K M m)ˣ _
          (c (num a)) (c (num b)) (c (den a)) (c (den b)) }
  refine ⟨Φ, fun a x hx hax => ?_⟩
  change ((c (num a) / c (den a) : (AlgebraMapCondition_5.QuotientCarrier K M m)ˣ) : AlgebraMapCondition_5.QuotientCarrier K M m) = _
  rw [hWLeD a x 1 hx one_ne_zero (by rw [map_one, div_one, hax]), hc1, div_one]
  simp only [c, dif_neg hx]
  rfl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/ArtinReciprocity/SubgroupIffAsIdeal.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
private noncomputable def logLeFinrank (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (x : K) : ℤ :=
  FractionalIdeal.count K v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) x)
private theorem hqFracId (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {x y : K} (hx : x ≠ 0)
    (hy : y ≠ 0) : logLeFinrank v (x * y) = logLeFinrank v x + logLeFinrank v y := by
  unfold logLeFinrank
  rw [← FractionalIdeal.spanSingleton_mul_spanSingleton,
    FractionalIdeal.count_mul K v (by rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff])
      (by rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff])]
private theorem algebraMapEqAssociates (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {r : 𝓞 K}
    (hr : r ≠ 0) : logLeFinrank v (algebraMap (𝓞 K) K r) =
      ((Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {r})).factors : ℤ) := by
  unfold logLeFinrank
  rw [← FractionalIdeal.coeIdeal_span_singleton,
    FractionalIdeal.count_coe K v (by simpa using hr)]
private theorem algebraMapEqZero_37 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {r : 𝓞 K}
    (hr : r ∉ v.asIdeal) : logLeFinrank v (algebraMap (𝓞 K) K r) = 0 := by
  have hr0 : r ≠ 0 := fun h => hr (h ▸ v.asIdeal.zero_mem)
  rw [algebraMapEqAssociates v hr0, Nat.cast_eq_zero]
  by_contra h
  have hs : Ideal.span {r} ≠ 0 := by simpa using hr0
  have := (Associates.count_ne_zero_iff_dvd hs v.irreducible).1 h
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] at this
  exact hr this
private theorem isMaximalBound_2 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (J : Ideal (𝓞 M))
    (hJImpl : J ≠ ⊥) : ∃ m : ℕ, FractionalIdeal.count K v
      ((Ideal.relNorm (𝓞 K) J : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
      ((v.asIdeal.inertiaDegIn (𝓞 M) : ℕ) : ℤ) * m ∧
      (m ≠ 0 → ∃ Q : Ideal (𝓞 M), Q.IsMaximal ∧ Q.LiesOver v.asIdeal ∧ J ≤ Q) := by
  induction J using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hJImpl
  | h₂ x hx =>
    rw [Ideal.isUnit_iff] at hx
    subst hx
    refine ⟨0, ?_, fun h => absurd rfl h⟩
    rw [Ideal.relNorm_top, FractionalIdeal.coeIdeal_top, FractionalIdeal.count_one]
    simp
  | h₃ a p ha hp ih =>
    obtain ⟨m, hm, hMLeIntermediateField⟩ := ih ha
    have hp0 : p ≠ ⊥ := hp.ne_zero
    have hpr : p.IsPrime := (Ideal.prime_iff_isPrime hp0).1 hp
    have hpmImpl : p.IsMaximal := hpr.isMaximal hp0
    have : p.LiesOver (p.under (𝓞 K)) := ⟨rfl⟩
    have hu0 : p.under (𝓞 K) ≠ ⊥ := by
      intro h
      have : p.LiesOver (⊥ : Ideal (𝓞 K)) := ⟨h.symm⟩
      exact hp0 (Ideal.eq_bot_of_liesOver_bot (𝓞 K) p)
    let w : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨p.under (𝓞 K), inferInstance, hu0⟩
    have hrel : Ideal.relNorm (𝓞 K) p = w.asIdeal ^ p.inertiaDeg (𝓞 K) :=
      Ideal.relNorm_eq_pow_of_isMaximal p (p.under (𝓞 K))
    have hne1 : ((Ideal.relNorm (𝓞 K) p : Ideal (𝓞 K)) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 := by
      rw [FractionalIdeal.coeIdeal_ne_zero, Ne, Ideal.relNorm_eq_bot_iff]; exact hp0
    have hne2 : ((Ideal.relNorm (𝓞 K) a : Ideal (𝓞 K)) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 := by
      rw [FractionalIdeal.coeIdeal_ne_zero, Ne, Ideal.relNorm_eq_bot_iff]; exact ha
    rw [map_mul, FractionalIdeal.coeIdeal_mul, FractionalIdeal.count_mul K v hne1 hne2, hm,
      hrel, FractionalIdeal.coeIdeal_pow, FractionalIdeal.count_pow]
    classical
    rw [FractionalIdeal.count_maximal K v w]
    by_cases hw : w = v
    · have : p.LiesOver v.asIdeal := ⟨by rw [← hw]⟩
      have hf : v.asIdeal.inertiaDegIn (𝓞 M) = p.inertiaDeg (𝓞 K) :=
        Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal p Gal(M/K)
      refine ⟨m + 1, ?_, fun _ => ⟨p, hpmImpl, inferInstance, Ideal.mul_le_left⟩⟩
      simp only [hw, ↓reduceIte]
      rw [hf]
      push_cast
      ring
    · refine ⟨m, ?_, fun h => ?_⟩
      · simp [hw]
      · obtain ⟨Q, hQ, comapAlgebraMap_11, fixInProof_2⟩ := hMLeIntermediateField h
        exact ⟨Q, hQ, comapAlgebraMap_11, le_trans Ideal.mul_le_right fixInProof_2⟩
private theorem powEqMul_35 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (x : Kˣ) (n : ℤ) :
    logLeFinrank v ((x ^ n : Kˣ) : K) = n * logLeFinrank v (x : K) := by
  unfold logLeFinrank
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val,
      ← FractionalIdeal.spanSingleton_pow, FractionalIdeal.count_pow]
  | negSucc n =>
    rw [zpow_negSucc, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
      ← FractionalIdeal.spanSingleton_inv, ← FractionalIdeal.spanSingleton_pow,
      FractionalIdeal.count_inv, FractionalIdeal.count_pow, Int.negSucc_eq]
    push_cast
    ring
private theorem isMaximalMembership_2 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {r : 𝓞 M}
    (hr : r ≠ 0) : ∃ m : ℕ,
      logLeFinrank v (algebraMap (𝓞 K) K (Algebra.intNorm (𝓞 K) (𝓞 M) r)) =
        ((v.asIdeal.inertiaDegIn (𝓞 M) : ℕ) : ℤ) * m ∧
      (m ≠ 0 → ∃ Q : Ideal (𝓞 M), Q.IsMaximal ∧ Q.LiesOver v.asIdeal ∧ r ∈ Q) := by
  unfold logLeFinrank
  rw [← FractionalIdeal.coeIdeal_span_singleton, ← Ideal.relNorm_singleton]
  obtain ⟨m, hm, hQ⟩ := isMaximalBound_2 (M := M) v (Ideal.span {r}) (by simpa using hr)
  refine ⟨m, hm, fun h => ?_⟩
  obtain ⟨Q, h1, h2, h3⟩ := hQ h
  exact ⟨Q, h1, h2, (Ideal.span_singleton_le_iff_mem Q).1 h3⟩
omit [IsGalois K M] in
private theorem normEqAlgebraMap (r : 𝓞 M) :
    Algebra.norm K (algebraMap (𝓞 M) M r) =
      algebraMap (𝓞 K) K (Algebra.intNorm (𝓞 K) (𝓞 M) r) :=
  (Algebra.algebraMap_intNorm (L := M) r).symm
private theorem asIdealDvdNorm (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (y : Mˣ) :
    ((v.asIdeal.inertiaDegIn (𝓞 M) : ℕ) : ℤ) ∣ logLeFinrank v (Algebra.norm K (y : M)) := by
  obtain ⟨x, z, hz, hxz⟩ := IsFractionRing.div_surjective (𝓞 M) (y : M)
  have hz0Impl : z ≠ 0 := nonZeroDivisors.ne_zero hz
  have hzMImpl : algebraMap (𝓞 M) M z ≠ 0 := by simpa using hz0Impl
  have hAlgebraMapIdentity_242 : (y : M) * algebraMap (𝓞 M) M z = algebraMap (𝓞 M) M x := by
    rw [← hxz]; field_simp
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hAlgebraMapIdentity_242
    exact mul_ne_zero y.ne_zero hzMImpl hAlgebraMapIdentity_242
  have hN := congrArg (Algebra.norm K) hAlgebraMapIdentity_242
  rw [map_mul, normEqAlgebraMap, normEqAlgebraMap] at hN
  have hc := hqFracId v (x := Algebra.norm K (y : M))
    (y := algebraMap (𝓞 K) K (Algebra.intNorm (𝓞 K) (𝓞 M) z))
    (Algebra.norm_ne_zero_iff.2 y.ne_zero)
    (by rw [← normEqAlgebraMap]; exact Algebra.norm_ne_zero_iff.2 hzMImpl)
  rw [hN] at hc
  obtain ⟨m1, hm1, -⟩ := isMaximalMembership_2 (M := M) v hx0
  obtain ⟨prodEqMul, hm2Impl, -⟩ := isMaximalMembership_2 (M := M) v hz0Impl
  rw [hm1, hm2Impl] at hc
  exact ⟨m1 - prodEqMul, by linarith⟩
private theorem bMemSubgroup_2 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (b : Kˣ)
    (hb : logLeFinrank v (b : K) = 0) : b ∈ hqGrp_20 K v.asIdeal 0 := by
  obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (𝓞 K) (b : K)
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  have hIsIntegralIdentity : algebraMap (𝓞 K) K y ≠ 0 := by simpa using hy0
  have hAlgebraMapIdentity_191 : (b : K) * algebraMap (𝓞 K) K y = algebraMap (𝓞 K) K x := by
    rw [← hxy]; field_simp
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hAlgebraMapIdentity_191
    exact mul_ne_zero b.ne_zero hIsIntegralIdentity hAlgebraMapIdentity_191
  have hc := hqFracId v b.ne_zero hIsIntegralIdentity
  rw [hAlgebraMapIdentity_191, hb, zero_add, algebraMapEqAssociates v hx0, algebraMapEqAssociates v hy0, Nat.cast_inj] at hc
  have hvalImpl : v.valuation K (b : K) = 1 := by
    have h1 := congrArg (v.valuation K) hAlgebraMapIdentity_191
    rw [map_mul, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_if_neg hx0,
      v.intValuation_if_neg hy0, hc] at h1
    exact (mul_eq_right₀ (by simp)).1 h1
  obtain ⟨n, d, hnd⟩ := v.exists_primeCompl_mul_eq_of_integer (b : K) hvalImpl.le
  have hd : (d : 𝓞 K) ∉ v.asIdeal := d.2
  have hn : n ∉ v.asIdeal := by
    rw [← IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (K := K), ← hnd, map_mul,
      hvalImpl, one_mul, IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem]
    exact hd
  exact (powIff v.asIdeal 0 b).2 ⟨n, d, hn, hd, hnd, by simp⟩
theorem subgroupIffAsIdeal (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (a : Kˣ) :
    a ∈ hqGrp_20 K v.asIdeal 0 ⊔ hqGrp_48 K M ↔
      ((v.asIdeal.inertiaDegIn (𝓞 M) : ℕ) : ℤ) ∣
        FractionalIdeal.count K v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (a : K)) := by
  classical
  have hvm : v.asIdeal.IsMaximal := v.isMaximal
  constructor
  · intro h
    obtain ⟨x, hx, z, hz, rfl⟩ := Subgroup.mem_sup.1 h
    obtain ⟨y, rfl⟩ := hz
    obtain ⟨r, s, hr, hs, hrs, -⟩ := (powIff v.asIdeal 0 x).1 hx
    have hs0 : s ≠ 0 := fun h0 => hs (h0 ▸ v.asIdeal.zero_mem)
    have hsK : algebraMap (𝓞 K) K s ≠ 0 := by simpa using hs0
    have hx0 : logLeFinrank v (x : K) = 0 := by
      have := hqFracId v x.ne_zero hsK
      rw [hrs, algebraMapEqZero_37 v hr, algebraMapEqZero_37 v hs] at this
      linarith
    have hN : (Units.map (Algebra.norm K : M →* K) y : K) = Algebra.norm K (y : M) := rfl
    change _ ∣ logLeFinrank v ((x * Units.map (Algebra.norm K : M →* K) y : Kˣ) : K)
    rw [Units.val_mul, hqFracId v x.ne_zero (Units.ne_zero _), hx0, zero_add, hN]
    exact asIdealDvdNorm v y
  · rintro ⟨j, hj⟩
    change logLeFinrank v (a : K) = _ at hj
    obtain ⟨Q, isMaximalInProof_12, comapAlgebraMap_11⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) v.asIdeal
    have hAevalGtElim : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q
    have hQ1Impl : Q ≠ ⊤ := isMaximalInProof_12.ne_top
    obtain ⟨π, primrecSuccPolynomial, hAsIdealNotMem⟩ := Ideal.exists_mem_pow_notMem_pow_succ Q hAevalGtElim hQ1Impl 1
    rw [pow_one] at primrecSuccPolynomial
    let S : Finset (Ideal (𝓞 M)) := (v.asIdeal.primesOver (𝓞 M)).toFinset
    have hSp : ∀ P ∈ S, P.IsPrime ∧ P.LiesOver v.asIdeal := fun P hP =>
      (Set.mem_toFinset (s := v.asIdeal.primesOver (𝓞 M))).1 hP
    have hAddLeS : Q ∈ S := by
      simp only [S, Set.mem_toFinset]
      exact ⟨isMaximalInProof_12.isPrime, comapAlgebraMap_11⟩
    obtain ⟨α, hα⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := S) id
      (fun P => if P = Q then 2 else 1)
      (fun P hP => by
        obtain ⟨h1, h2⟩ := hSp P hP
        exact (Ideal.prime_iff_isPrime (Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P)).2 h1)
      (fun i _ j _ h => h) (fun P => if P.1 = Q then π else 1)
    have hPowIdentity_656 : α - π ∈ Q ^ 2 := by simpa using hα Q hAddLeS
    have hFinsuppIdentity_3 : α ∈ Q := by
      have := Ideal.pow_le_self two_ne_zero hPowIdentity_656
      simpa using Q.add_mem this primrecSuccPolynomial
    have hPowEqBy_757 : α ∉ Q ^ 2 := by
      intro h
      apply hAsIdealNotMem
      simpa using (Q ^ 2).sub_mem h hPowIdentity_656
    have hIdealIdentity_33 : ∀ P ∈ S, P ≠ Q → α ∉ P := by
      intro P hP hPQ h
      have h1 : α - 1 ∈ P := by simpa [hPQ] using hα P hP
      have : (1 : 𝓞 M) ∈ P := by simpa using P.sub_mem h h1
      exact (hSp P hP).1.ne_top ((Ideal.eq_top_iff_one P).2 this)
    have hα0 : α ≠ 0 := by
      rintro rfl
      exact hPowEqBy_757 (Q ^ 2).zero_mem
    obtain ⟨J, hJImpl⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem Q).2 hFinsuppIdentity_3)
    have hJ0Impl : J ≠ ⊥ := by
      rintro rfl
      rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hJImpl
      exact hα0 hJImpl
    obtain ⟨m, hm, hMLeIntermediateField⟩ := isMaximalBound_2 (M := M) v J hJ0Impl
    have hm0 : m = 0 := by
      by_contra hNeInProof
      obtain ⟨Q', hMvPolynomialIdentity_31, hQInProof_4, hPowIdentity_390⟩ := hMLeIntermediateField hNeInProof
      have hByIdentity_134 : Q' ∈ S := by
        simp only [S, Set.mem_toFinset]
        exact ⟨hMvPolynomialIdentity_31.isPrime, hQInProof_4⟩
      by_cases hAddBound_19 : Q' = Q
      · subst hAddBound_19
        apply hPowEqBy_757
        have : Ideal.span {α} ≤ Q' ^ 2 := by
          rw [hJImpl, pow_two]; exact Ideal.mul_mono_right hPowIdentity_390
        exact (Ideal.span_singleton_le_iff_mem _).1 this
      · apply hIdealIdentity_33 Q' hByIdentity_134 hAddBound_19
        have : Ideal.span {α} ≤ Q' := by
          rw [hJImpl]; exact le_trans Ideal.mul_le_right hPowIdentity_390
        exact (Ideal.span_singleton_le_iff_mem _).1 this
    have hf : v.asIdeal.inertiaDegIn (𝓞 M) = Q.inertiaDeg (𝓞 K) :=
      Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal Q Gal(M/K)
    have hrel : Ideal.relNorm (𝓞 K) Q = v.asIdeal ^ Q.inertiaDeg (𝓞 K) :=
      Ideal.relNorm_eq_pow_of_isMaximal Q v.asIdeal
    have hValueEqZero_28 : logLeFinrank v (algebraMap (𝓞 K) K (Algebra.intNorm (𝓞 K) (𝓞 M) α)) =
        ((v.asIdeal.inertiaDegIn (𝓞 M) : ℕ) : ℤ) := by
      unfold logLeFinrank
      have hne1 : ((Ideal.relNorm (𝓞 K) Q : Ideal (𝓞 K)) :
          FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 := by
        rw [FractionalIdeal.coeIdeal_ne_zero, Ne, Ideal.relNorm_eq_bot_iff]; exact hAevalGtElim
      have hne2 : ((Ideal.relNorm (𝓞 K) J : Ideal (𝓞 K)) :
          FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 := by
        rw [FractionalIdeal.coeIdeal_ne_zero, Ne, Ideal.relNorm_eq_bot_iff]; exact hJ0Impl
      rw [← FractionalIdeal.coeIdeal_span_singleton, ← Ideal.relNorm_singleton, hJImpl, map_mul,
        FractionalIdeal.coeIdeal_mul, FractionalIdeal.count_mul K v hne1 hne2, hm, hm0, hrel,
        FractionalIdeal.coeIdeal_pow, FractionalIdeal.count_pow, FractionalIdeal.count_self, hf]
      simp
    have hMMembership : algebraMap (𝓞 M) M α ≠ 0 := by simpa using hα0
    let u : Mˣ := Units.mk0 (algebraMap (𝓞 M) M α) hMMembership
    let nu : Kˣ := Units.map (Algebra.norm K : M →* K) u
    have hnuImpl : (nu : K) = algebraMap (𝓞 K) K (Algebra.intNorm (𝓞 K) (𝓞 M) α) :=
      normEqAlgebraMap α
    have hSubgroupIdentity_21 : nu ∈ hqGrp_48 K M := ⟨u, rfl⟩
    let b : Kˣ := a * (nu ^ j)⁻¹
    have hab : a = b * nu ^ j := by simp [b]
    have hb : logLeFinrank v (b : K) = 0 := by
      have h1 := hqFracId v b.ne_zero (nu ^ j).ne_zero
      rw [← Units.val_mul, ← hab, hj, powEqMul_35, hnuImpl, hValueEqZero_28] at h1
      linarith
    rw [hab]
    exact Subgroup.mul_mem_sup (bMemSubgroup_2 v b hb) (Subgroup.zpow_mem _ hSubgroupIdentity_21 j)
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/IdealLSeries/NotMemEmptyIffFalse.lean
section
namespace DeductionImpl
namespace IicPrimeCardCondition
open NumberField NumberField.InfinitePlace IsDedekindDomain Complex
noncomputable section
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]
theorem algebraMapEqEmbedding (v : {v : InfinitePlace K // v.IsReal}) :
    ∃ (φ : L →+* ℂ) (τ : Gal(L/K)),
      φ.comp (algebraMap K L) = v.1.embedding ∧ ComplexEmbedding.IsConj φ τ := by
  let castAddEqEval : K →+* ℂ := v.1.embedding
  have h1 : (ComplexEmbedding.lift L castAddEqEval).comp (algebraMap K L) = castAddEqEval :=
    ComplexEmbedding.lift_comp_algebraMap L castAddEqEval
  have hRealEqTrue : ComplexEmbedding.conjugate castAddEqEval = castAddEqEval :=
    ComplexEmbedding.isReal_iff.mp (isReal_iff.mp v.2)
  have h2 : (ComplexEmbedding.conjugate (ComplexEmbedding.lift L castAddEqEval)).comp (algebraMap K L) =
      (ComplexEmbedding.lift L castAddEqEval).comp (algebraMap K L) := by
    rw [ComplexEmbedding.conjugate_comp, h1, hRealEqTrue]
  obtain ⟨σ, hσ⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := K)
    (ComplexEmbedding.lift L castAddEqEval) (ComplexEmbedding.conjugate (ComplexEmbedding.lift L castAddEqEval)) h2.symm
  exact ⟨ComplexEmbedding.lift L castAddEqEval, σ.symm, h1, hσ.symm⟩
end
end IicPrimeCardCondition
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/ArtinReciprocity/IffInfinitePlaceComap.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NumberFieldFinrankCondition_12
open NumberField NumberField.InfinitePlace
noncomputable section
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
theorem iffInfinitePlaceComap (v : {v : InfinitePlace K // v.IsReal}) (φ : M →+* ℂ) (τ : Gal(M/K))
    (hφ : φ.comp (algebraMap K M) = v.1.embedding) (hτ : ComplexEmbedding.IsConj φ τ) :
    v ∈ infinitePlaceIsReal_2 K M ↔ τ ≠ 1 := by
  classical
  have hw0 : (InfinitePlace.mk φ).comap (algebraMap K M) = v.1 := by
    rw [InfinitePlace.comap_mk, hφ, InfinitePlace.mk_embedding]
  rw [ComplexEmbedding.isConj_ne_one_iff hτ, ← InfinitePlace.isReal_mk_iff,
    InfinitePlace.not_isReal_iff_isComplex]
  simp only [infinitePlaceIsReal_2, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨w, hw, hc⟩
    obtain ⟨σ, hσ⟩ := InfinitePlace.exists_smul_eq_of_comap_eq (k := K) (hw.trans hw0.symm)
    rw [← hσ]
    exact (InfinitePlace.isComplex_smul_iff).2 hc
  · intro hc
    exact ⟨_, hw0, hc⟩
end
end NumberFieldFinrankCondition_12
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/ArtinReciprocity/EmbeddingOfIsRealPos2.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
theorem embeddingOfIsRealPos_5 (v : {v : InfinitePlace K // v.IsReal}) (hvImpl : v ∈ infinitePlaceIsReal_2 K M) (z : M)
    (hz : z ≠ 0) : 0 < embedding_of_isReal v.2 (Algebra.norm K z) := by
  obtain ⟨φ, τ, hφ, hτ⟩ := DeductionImpl.IicPrimeCardCondition.algebraMapEqEmbedding (L := M) v
  have hτ1 : τ ≠ 1 := (DeductionImpl.ArtinReciprocity.NumberFieldFinrankCondition_12.iffInfinitePlaceComap v φ τ hφ hτ).mp hvImpl
  have hdiagInProof : τ * τ = 1 := AlgEquiv.ext fun x => by
    rw [AlgEquiv.mul_apply, ComplexEmbedding.isConj_apply_apply hτ]; rfl
  have hu : ∀ σ : Gal(M/K), φ (σ z) ≠ 0 := fun σ => by simp [hz]
  have hcoe : ((embedding_of_isReal v.2 (Algebra.norm K z) : ℝ) : ℂ) =
      ∏ σ : Gal(M/K), φ (σ z) := by
    rw [embedding_of_isReal_apply, ← hφ, RingHom.comp_apply,
      Algebra.norm_eq_prod_automorphisms, map_prod]
  have hf : ∏ σ : Gal(M/K), (φ (σ z) / (‖φ (σ z)‖ : ℂ)) = 1 := by
    refine Finset.prod_involution (fun σ _ => τ * σ) ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
    · intro σ _
      have h0 := hu σ
      simp only [AlgEquiv.mul_apply, hτ.eq]
      generalize φ (σ z) = u at h0 ⊢
      have hn : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      rw [norm_star, div_mul_div_comm, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, div_eq_one_iff_eq (mul_ne_zero hn hn)]
      push_cast
      ring
    · intro σ _ _ h
      exact hτ1 (mul_right_cancel (h.trans (one_mul σ).symm))
    · intro σ _
      rw [← mul_assoc, hdiagInProof, one_mul]
  have hprodImpl : ∏ σ : Gal(M/K), φ (σ z) = ((∏ σ : Gal(M/K), ‖φ (σ z)‖ : ℝ) : ℂ) := by
    have hs : ∀ σ : Gal(M/K), φ (σ z) = φ (σ z) / (‖φ (σ z)‖ : ℂ) * (‖φ (σ z)‖ : ℂ) :=
      fun σ => (div_mul_cancel₀ _
        (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hu σ)))).symm
    rw [Finset.prod_congr rfl (fun σ _ => hs σ), Finset.prod_mul_distrib, hf, one_mul,
      Complex.ofReal_prod]
  have hRealEqTrue : embedding_of_isReal v.2 (Algebra.norm K z) = ∏ σ : Gal(M/K), ‖φ (σ z)‖ :=
    Complex.ofReal_injective (hcoe.trans hprodImpl)
  rw [hRealEqTrue]
  exact Finset.prod_pos fun σ _ => norm_pos_iff.mpr (hu σ)
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/ArtinReciprocity/IsMaximalEqQ.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
theorem isMaximalEqQ (J : Ideal (𝓞 M)) (hJImpl : J ≠ ⊥) (q : Ideal (𝓞 K)) (hq : q.IsPrime)
    (h : Ideal.relNorm (𝓞 K) J ≤ q) :
    ∃ Q : Ideal (𝓞 M), Q.IsMaximal ∧ J ≤ Q ∧ Q.under (𝓞 K) = q := by
  have := hq
  induction J using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hJImpl
  | h₂ x hx =>
    exfalso
    rw [Ideal.isUnit_iff.mp hx, Ideal.relNorm_top] at h
    exact hq.ne_top (top_le_iff.mp h)
  | h₃ a P ha hP ih =>
    rw [map_mul] at h
    rcases hq.mul_le.mp h with h1 | h2
    · have hPb : P ≠ ⊥ := hP.ne_zero
      have hPp : P.IsPrime := (Ideal.prime_iff_isPrime hPb).mp hP
      have hSubringGtMvPolynomial : P.IsMaximal := hPp.isMaximal hPb
      have : P.IsMaximal := hSubringGtMvPolynomial
      have : (P.under (𝓞 K)).IsMaximal := inferInstance
      have : P.LiesOver (P.under (𝓞 K)) := inferInstance
      obtain ⟨s, hs⟩ := Ideal.exists_relNorm_eq_pow_of_isPrime P (P.under (𝓞 K))
      rw [hs] at h1
      have hle : P.under (𝓞 K) ≤ q := Ideal.IsPrime.le_of_pow_le h1
      refine ⟨P, hSubringGtMvPolynomial, Ideal.mul_le_left, ?_⟩
      exact Ideal.IsMaximal.eq_of_le inferInstance hq.ne_top hle
    · obtain ⟨Q, isMaximalInProof_12, hQ, hQq⟩ := ih ha h2
      exact ⟨Q, isMaximalInProof_12, le_trans Ideal.mul_le_right hQ, hQq⟩
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/ArtinReciprocity/AsIdealDvdFractionalIdeal.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
theorem asIdealDvdFractionalIdeal (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (C : Ideal (𝓞 M)) (hC : C ≠ ⊥) :
    ((v.asIdeal.inertiaDegIn (𝓞 M) : ℕ) : ℤ) ∣
      FractionalIdeal.count K v ((Ideal.relNorm (𝓞 K) C : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
  classical
  induction C using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hC
  | h₂ x hx =>
    rw [Ideal.isUnit_iff.mp hx, Ideal.relNorm_top, FractionalIdeal.coeIdeal_top,
      FractionalIdeal.count_one]
    exact dvd_zero _
  | h₃ a P ha hP ih =>
    have hP0 : P ≠ ⊥ := hP.ne_zero
    rw [map_mul, FractionalIdeal.coeIdeal_mul, FractionalIdeal.count_mul K v
      (FractionalIdeal.coeIdeal_ne_zero.mpr ((Ideal.relNorm_eq_bot_iff).not.mpr hP0))
      (FractionalIdeal.coeIdeal_ne_zero.mpr ((Ideal.relNorm_eq_bot_iff).not.mpr ha))]
    refine dvd_add ?_ (ih ha)
    have hPp : P.IsPrime := (Ideal.prime_iff_isPrime hP0).mp hP
    have hSubringGtMvPolynomial : P.IsMaximal := hPp.isMaximal hP0
    have hp0 : P.under (𝓞 K) ≠ ⊥ := Ideal.under_ne_bot (𝓞 K) hP0
    obtain ⟨w, hw⟩ : ∃ w : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
        w.asIdeal = P.under (𝓞 K) := ⟨⟨P.under (𝓞 K), inferInstance, hp0⟩, rfl⟩
    have hrel : Ideal.relNorm (𝓞 K) P = w.asIdeal ^ P.inertiaDeg (𝓞 K) := by
      rw [hw]
      exact Ideal.relNorm_eq_pow_of_isMaximal P (P.under (𝓞 K))
    rw [hrel, FractionalIdeal.coeIdeal_pow, FractionalIdeal.count_pow]
    by_cases hwv : w = v
    · subst hwv
      rw [FractionalIdeal.count_self, mul_one]
      have : P.LiesOver w.asIdeal := by rw [hw]; infer_instance
      rw [Ideal.inertiaDegIn_eq_inertiaDeg w.asIdeal P Gal(M/K)]
    · rw [FractionalIdeal.count_maximal_coprime K v hwv, mul_zero]
      exact dvd_zero _
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/ArtinReciprocity/SubgroupBound.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
private lemma aMemSubgroup_2 (q : Ideal (𝓞 K)) (hq : q.IsPrime) (a : Kˣ) (X Y : 𝓞 K)
    (hY : Y ≠ 0) (intNormInProof_2 : (a : K) * (Y : K) = (X : K)) (A₁ B₁ : Ideal (𝓞 K))
    (hAB : Ideal.span {X} * A₁ = Ideal.span {Y} * B₁) (hA : ¬ A₁ ≤ q) (hB : ¬ B₁ ≤ q) :
    a ∈ hqGrp_20 K q 0 := by
  obtain ⟨t, htA, cardLeOfAddLeRight⟩ := Set.not_subset.mp hA
  have algebraicClosureInProof_18 : X * t ∈ Ideal.span {Y} := by
    have : X * t ∈ Ideal.span {X} * A₁ := Ideal.mul_mem_mul (Ideal.mem_span_singleton_self X) htA
    rw [hAB] at this
    exact Ideal.mul_le_left this
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp algebraicClosureInProof_18
  have hspanImpl : Ideal.span {Y} * (Ideal.span {u} * A₁) = Ideal.span {Y} * (Ideal.span {t} * B₁) := by
    calc Ideal.span {Y} * (Ideal.span {u} * A₁) = Ideal.span {u * Y} * A₁ := by
          rw [← Ideal.span_singleton_mul_span_singleton, ← mul_assoc, mul_comm (Ideal.span {Y})]
      _ = Ideal.span {X * t} * A₁ := by rw [hu]
      _ = Ideal.span {t} * (Ideal.span {X} * A₁) := by
          rw [← Ideal.span_singleton_mul_span_singleton, mul_comm (Ideal.span {X}), mul_assoc]
      _ = Ideal.span {Y} * (Ideal.span {t} * B₁) := by rw [hAB, mul_left_comm]
  have hY' : Ideal.span {Y} ≠ 0 := by
    rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]; exact hY
  have hcan := mul_left_cancel₀ hY' hspanImpl
  have huqImpl : u ∉ q := by
    intro huqImpl
    have h1 : Ideal.span {t} * B₁ ≤ q := by
      rw [← hcan]
      exact Ideal.mul_le_left.trans ((Ideal.span_singleton_le_iff_mem q).mpr huqImpl)
    rcases (hq.mul_le).mp h1 with h | h
    · exact cardLeOfAddLeRight ((Ideal.span_singleton_le_iff_mem q).mp h)
    · exact hB h
  rw [powIff q 0 a]
  refine ⟨u, t, huqImpl, cardLeOfAddLeRight, ?_, by simp⟩
  have hAddIdentity_21 : (Y : K) ≠ 0 := by exact_mod_cast hY
  have hu' : (u : K) * (Y : K) = (X : K) * (t : K) := by
    exact_mod_cast congrArg (fun z : 𝓞 K => (z : K)) hu
  apply mul_right_cancel₀ hAddIdentity_21
  rw [hu', ← intNormInProof_2]
  ring
private lemma fractionalIdealEqZero_3 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (s : Multiset (Ideal (𝓞 K))) (hs : ∀ P ∈ s, Prime P ∧ P ≠ v.asIdeal) :
    FractionalIdeal.count K v ((s.prod : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = 0 := by
  induction s using Multiset.induction_on with
  | empty => simp [FractionalIdeal.coeIdeal_top, FractionalIdeal.count_one]
  | cons P s ih =>
    have hP := hs P (Multiset.mem_cons_self P s)
    have ih' := ih (fun Q hQ => hs Q (Multiset.mem_cons_of_mem hQ))
    have hs0 : s.prod ≠ 0 := by
      refine Multiset.prod_ne_zero fun h0 => ?_
      exact (hs 0 (Multiset.mem_cons_of_mem h0)).1.ne_zero rfl
    rw [Multiset.prod_cons, FractionalIdeal.coeIdeal_mul,
      FractionalIdeal.count_mul K v (FractionalIdeal.coeIdeal_ne_zero.mpr hP.1.ne_zero)
        (FractionalIdeal.coeIdeal_ne_zero.mpr hs0), ih', add_zero]
    let w : IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
      ⟨P, Ideal.isPrime_of_prime hP.1, hP.1.ne_zero⟩
    have hw : w ≠ v := fun h => hP.2 (by rw [← h])
    exact FractionalIdeal.count_maximal_coprime K v hw
private lemma iEqIdeal (S : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    I = idealInProof_38 S I *
      (Multiset.filter (fun J => ¬ J ∉ S) (UniqueFactorizationMonoid.normalizedFactors I)).prod := by
  classical
  unfold idealInProof_38
  rw [← Multiset.prod_add]
  conv_rhs => rw [Multiset.filter_add_not]
  exact (associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hI)).symm
private lemma qMemS_2 (S : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) (q : Ideal (𝓞 K))
    (hq : q.IsPrime)
    (h : (Multiset.filter (fun J => ¬ J ∉ S) (UniqueFactorizationMonoid.normalizedFactors I)).prod ≤ q) :
    q ∈ S := by
  classical
  obtain ⟨J, hJImpl, hJq⟩ := (hq.multiset_prod_le).mp h
  rw [Multiset.mem_filter] at hJImpl
  have hJpImpl : Prime J := UniqueFactorizationMonoid.prime_of_normalized_factor J hJImpl.1
  have hJmaxImpl : J.IsMaximal := (Ideal.isPrime_of_prime hJpImpl).isMaximal hJpImpl.ne_zero
  rw [← hJmaxImpl.eq_of_le hq.ne_top hJq]
  exact not_not.mp hJImpl.2
private lemma mLeFinInf (m p : Ideal (𝓞 K)) (hm : m ≠ ⊥) : m ≤ p ^ finInf K m p := by
  classical
  apply Ideal.le_of_dvd
  have h1 : Multiset.replicate (finInf K m p) p ≤ UniqueFactorizationMonoid.normalizedFactors m := by
    rw [← Multiset.le_count_iff_replicate_le]
    unfold finInf
    exact le_of_eq (by congr)
  have h2 := Multiset.prod_dvd_prod_of_le h1
  rw [Multiset.prod_replicate] at h2
  exact h2.trans (associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hm)).dvd
omit [NumberField K] in
private lemma mulIdentity_1326 (mvPolynomialBound_2 subIsSymm Rx SingleSubAddCancelCondition sα sβ n1 m1 n2Impl prodEqMul MulIdentityElimBoundCondition mulIdentityEqMatrix mulIdentityIdeal mulIdentityIdeal_2 : Ideal (𝓞 K))
    (hrel : sα * MulIdentityElimBoundCondition * mvPolynomialBound_2 = sβ * mulIdentityEqMatrix * subIsSymm) (h1 : n1 * MulIdentityElimBoundCondition = m1 * mulIdentityIdeal) (h2 : n2Impl * mulIdentityEqMatrix = prodEqMul * mulIdentityIdeal_2) :
    mvPolynomialBound_2 * Rx * sα * m1 * n2Impl * (SingleSubAddCancelCondition * mulIdentityIdeal) * (MulIdentityElimBoundCondition * mulIdentityEqMatrix) =
      subIsSymm * SingleSubAddCancelCondition * sβ * n1 * prodEqMul * (Rx * mulIdentityIdeal_2) * (MulIdentityElimBoundCondition * mulIdentityEqMatrix) := by
  calc mvPolynomialBound_2 * Rx * sα * m1 * n2Impl * (SingleSubAddCancelCondition * mulIdentityIdeal) * (MulIdentityElimBoundCondition * mulIdentityEqMatrix)
        = (sα * MulIdentityElimBoundCondition * mvPolynomialBound_2) * (n2Impl * mulIdentityEqMatrix) * (Rx * SingleSubAddCancelCondition * m1 * mulIdentityIdeal) := by ring
    _ = (sβ * mulIdentityEqMatrix * subIsSymm) * (prodEqMul * mulIdentityIdeal_2) * (Rx * SingleSubAddCancelCondition * m1 * mulIdentityIdeal) := by rw [hrel, h2]
    _ = (m1 * mulIdentityIdeal) * (sβ * mulIdentityEqMatrix * subIsSymm * prodEqMul * mulIdentityIdeal_2 * Rx * SingleSubAddCancelCondition) := by ring
    _ = (n1 * MulIdentityElimBoundCondition) * (sβ * mulIdentityEqMatrix * subIsSymm * prodEqMul * mulIdentityIdeal_2 * Rx * SingleSubAddCancelCondition) := by rw [h1]
    _ = subIsSymm * SingleSubAddCancelCondition * sβ * n1 * prodEqMul * (Rx * mulIdentityIdeal_2) * (MulIdentityElimBoundCondition * mulIdentityEqMatrix) := by ring
theorem subgroupBound_4 (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (T : Finset (Ideal (𝓞 K)))
    (hT : ∀ p ∈ T, p.IsMaximal ∧ ¬ m ≤ p) (hM : IdealSpanCondition_4 M fun Q => Q.under (𝓞 K) ∈ T) :
    (subgroupInProof_39 K M (T ∪ valueEqZero_7 K m) (finInf K m) ⊔ subgroupInProof_31 K (T ∪ valueEqZero_7 K m)).index ≤
      cardQuotInProof K M m := by
  classical
  have hS : valueEqZero_7 K m ⊆ T ∪ valueEqZero_7 K m := Finset.subset_union_right
  obtain ⟨Φ, hΦ⟩ := quotientCarrierIdentity (M := M) m hm (T ∪ valueEqZero_7 K m) hS
  have hpos := valuePos_75 (M := M) m hm
  have hfin : Finite (AlgebraMapCondition_5.QuotientCarrier K M m) := by
    apply Nat.finite_of_card_ne_zero
    rw [AlgebraMapCondition_5.cardIdentity_23]
    exact hpos.ne'
  have hkerImpl : Φ.ker.index ≤ cardQuotInProof K M m := by
    rw [Subgroup.index_ker, ← AlgebraMapCondition_5.cardIdentity_23]
    calc Nat.card Φ.range ≤ Nat.card (AlgebraMapCondition_5.QuotientCarrier K M m)ˣ := Subgroup.card_le_card_group _
      _ ≤ Nat.card (AlgebraMapCondition_5.QuotientCarrier K M m) :=
        Nat.card_le_card_of_injective _ Units.val_injective
  have hKerEqBy_2 : 0 < Φ.ker.index := by
    rw [Subgroup.index_ker]
    exact Nat.card_pos
  suffices lenInProof_12 : Φ.ker ≤ subgroupInProof_39 K M (T ∪ valueEqZero_7 K m) (finInf K m) ⊔ subgroupInProof_31 K (T ∪ valueEqZero_7 K m) from
    (Nat.le_of_dvd hKerEqBy_2 (Subgroup.index_dvd_of_le lenInProof_12)).trans hkerImpl
  intro a ha
  rw [MonoidHom.mem_ker] at ha
  obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (𝓞 K) (a : K)
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  have hIsIntegralIdentity : (y : K) ≠ 0 := by exact_mod_cast hy0
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_div] at hxy
    exact a.ne_zero hxy.symm
  have hxK : (x : K) ≠ 0 := by exact_mod_cast hx0
  have haK : (a : K) = (x : K) / (y : K) := hxy.symm
  have hAEqUnits : a = Units.mk0 (x : K) hxK * (Units.mk0 (y : K) hIsIntegralIdentity)⁻¹ := by
    ext
    simp [haK, div_eq_mul_inv]
  have hUnitsIdentity_10 : Φ (Units.mk0 (x : K) hxK) = Φ (Units.mk0 (y : K) hIsIntegralIdentity) := by
    rw [hAEqUnits, map_mul, map_inv, mul_inv_eq_one] at ha
    exact ha
  have hAevalIdentity_7 := congrArg Units.val hUnitsIdentity_10
  rw [hΦ _ x hx0 rfl, hΦ _ y hy0 rfl, AlgebraMapCondition_5.quotientCarrier_5] at hAevalIdentity_7
  obtain ⟨α, β, A, B, hα, hβ, hA, hB, -, -, hrel⟩ := hAevalIdentity_7
  obtain ⟨adjoinMembership_3, a₁, b₁, ha₁, hb₁, hJA, hMvPolynomialIdentity_6, hAdjoinMembership_9⟩ := hM A hA
  obtain ⟨JB, a₂, b₂, ha₂, hb₂, hJB, hBeq, hIntNorm_4⟩ := hM B hB
  have extInProof_15 : ∀ b : 𝓞 M, Algebra.norm K (b : M) = ((Algebra.intNorm (𝓞 K) (𝓞 M) b : 𝓞 K) : K) :=
    fun b => (Algebra.algebraMap_intNorm (L := M) b).symm
  have inlInr : ∀ b : 𝓞 M, b ≠ 0 → Algebra.intNorm (𝓞 K) (𝓞 M) b ≠ 0 :=
    fun b hb => Algebra.intNorm_ne_zero.mpr hb
  have hIdealIdentity_41 : ∀ (c d : 𝓞 M) (I J : Ideal (𝓞 M)), Ideal.span {c} * I = Ideal.span {d} * J →
      Ideal.span {Algebra.intNorm (𝓞 K) (𝓞 M) c} * Ideal.relNorm (𝓞 K) I =
        Ideal.span {Algebra.intNorm (𝓞 K) (𝓞 M) d} * Ideal.relNorm (𝓞 K) J := by
    intro c d I J h
    rw [← Ideal.relNorm_singleton, ← Ideal.relNorm_singleton, ← map_mul, ← map_mul, h]
  have hN1 := hIdealIdentity_41 a₁ b₁ A adjoinMembership_3 hMvPolynomialIdentity_6
  have hN2 := hIdealIdentity_41 a₂ b₂ B JB hBeq
  have hx' : Ideal.span {x} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hy' : Ideal.span {y} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hxs := iEqIdeal (T ∪ valueEqZero_7 K m) _ hx'
  have hysImpl := iEqIdeal (T ∪ valueEqZero_7 K m) _ hy'
  obtain ⟨Rx, castAddInProof_7⟩ : ∃ R, R = (Multiset.filter (fun J => ¬ J ∉ T ∪ valueEqZero_7 K m)
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {x}))).prod := ⟨_, rfl⟩
  obtain ⟨SingleSubAddCancelCondition, natAddInProof_5⟩ : ∃ R, R = (Multiset.filter (fun J => ¬ J ∉ T ∪ valueEqZero_7 K m)
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {y}))).prod := ⟨_, rfl⟩
  rw [← castAddInProof_7] at hxs
  rw [← natAddInProof_5] at hysImpl
  have hUnionIdentity_17 : ∀ q : Ideal (𝓞 K), q.IsPrime → Rx ≤ q → q ∈ T ∪ valueEqZero_7 K m :=
    fun q hq h => qMemS_2 _ _ q hq (castAddInProof_7 ▸ h)
  have hUnionIdentity_10 : ∀ q : Ideal (𝓞 K), q.IsPrime → SingleSubAddCancelCondition ≤ q → q ∈ T ∪ valueEqZero_7 K m :=
    fun q hq h => qMemS_2 _ _ q hq (natAddInProof_5 ▸ h)
  have hIdealDistinct_17 : Ideal.relNorm (𝓞 K) A * Ideal.relNorm (𝓞 K) B ≠ 0 :=
    mul_ne_zero ((Ideal.relNorm_eq_bot_iff).not.mpr hA) ((Ideal.relNorm_eq_bot_iff).not.mpr hB)
  have hXY : Ideal.span {x * α * Algebra.intNorm (𝓞 K) (𝓞 M) b₁ * Algebra.intNorm (𝓞 K) (𝓞 M) a₂} *
      (SingleSubAddCancelCondition * Ideal.relNorm (𝓞 K) adjoinMembership_3) =
      Ideal.span {y * β * Algebra.intNorm (𝓞 K) (𝓞 M) a₁ * Algebra.intNorm (𝓞 K) (𝓞 M) b₂} *
      (Rx * Ideal.relNorm (𝓞 K) JB) := by
    apply mul_right_cancel₀ hIdealDistinct_17
    simp only [← Ideal.span_singleton_mul_span_singleton]
    rw [hxs, hysImpl]
    exact mulIdentity_1326 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrel hN1 hN2
  have hDegreeEqLeTrans : (α : K) ≠ 0 := by exact_mod_cast hα.1
  have realInProof_93 : (β : K) ≠ 0 := by exact_mod_cast hβ.1
  have hNeIdentity : ∀ c : 𝓞 M, c ≠ 0 → (c : M) ≠ 0 := fun c hc => by exact_mod_cast hc
  let y₀ : Mˣ := Units.mk0 (((b₁ : M) * (a₂ : M)) / ((a₁ : M) * (b₂ : M)))
    (div_ne_zero (mul_ne_zero (hNeIdentity _ hb₁) (hNeIdentity _ ha₂)) (mul_ne_zero (hNeIdentity _ ha₁) (hNeIdentity _ hb₂)))
  let n : Kˣ := Units.map (Algebra.norm K : M →* K) y₀
  have hy₀ : ((y₀ : Mˣ) : M) * ((a₁ : M) * (b₂ : M)) = (b₁ : M) * (a₂ : M) := by
    simp only [y₀, Units.val_mk0]
    field_simp [hNeIdentity _ ha₁, hNeIdentity _ hb₂]
  have hn : (n : K) * (((Algebra.intNorm (𝓞 K) (𝓞 M) a₁ : 𝓞 K) : K) *
      ((Algebra.intNorm (𝓞 K) (𝓞 M) b₂ : 𝓞 K) : K)) =
      ((Algebra.intNorm (𝓞 K) (𝓞 M) b₁ : 𝓞 K) : K) * ((Algebra.intNorm (𝓞 K) (𝓞 M) a₂ : 𝓞 K) : K) := by
    rw [← extInProof_15, ← extInProof_15, ← extInProof_15, ← extInProof_15]
    calc (n : K) * (Algebra.norm K (a₁ : M) * Algebra.norm K (b₂ : M))
        = Algebra.norm K (((y₀ : Mˣ) : M) * ((a₁ : M) * (b₂ : M))) := by
          rw [map_mul, map_mul]; rfl
      _ = Algebra.norm K ((b₁ : M) * (a₂ : M)) := by rw [hy₀]
      _ = Algebra.norm K (b₁ : M) * Algebra.norm K (a₂ : M) := map_mul _ _ _
  have hn_mem : n ∈ hqGrp_48 K M := ⟨y₀, rfl⟩
  let w : Kˣ := Units.mk0 (β : K) realInProof_93 * (Units.mk0 (α : K) hDegreeEqLeTrans)⁻¹ * n⁻¹
  have computableGtIdentity : a = w * (a * w⁻¹) := by rw [mul_comm a w⁻¹, mul_inv_cancel_left]
  rw [computableGtIdentity]
  refine Subgroup.mul_mem_sup ?_ ?_
  · rw [subgroupInProof_39, Subgroup.mem_inf]
    constructor
    · rw [embeddingOfIsRealIff]
      intro v hvImpl
      have h1 := hα.2.2 v hvImpl
      have h2 := hβ.2.2 v hvImpl
      have h3 : 0 < embedding_of_isReal v.2 (n : K) := embeddingOfIsRealPos_5 v hvImpl _ y₀.ne_zero
      simp only [w, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, map_mul, map_inv₀]
      exact mul_pos (mul_pos h2 (inv_pos.mpr h1)) (inv_pos.mpr h3)
    · rw [Subgroup.mem_iInf]
      intro p
      rw [Subgroup.mem_iInf]
      intro hpS
      refine Subgroup.mul_mem _ ?_ (le_sup_right (a := hqGrp_20 K p (finInf K m p))
        (Subgroup.inv_mem _ hn_mem))
      by_cases hpmImpl : p ∈ valueEqZero_7 K m
      · refine le_sup_left (b := hqGrp_48 K M) ?_
        have hUniqueFactorizationMonoidEq : p ∈ UniqueFactorizationMonoid.normalizedFactors m := Multiset.mem_toFinset.mp hpmImpl
        have hpP : Prime p := UniqueFactorizationMonoid.prime_of_normalized_factor p hUniqueFactorizationMonoidEq
        have hpI : p.IsPrime := Ideal.isPrime_of_prime hpP
        have hmp : m ≤ p := Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hUniqueFactorizationMonoidEq)
        have hmkImpl := mLeFinInf m p hm
        have hnot : ∀ c : 𝓞 K, c - 1 ∈ m → c ∉ p := by
          intro c hc hcp
          apply hpI.ne_top
          rw [Ideal.eq_top_iff_one]
          have := p.sub_mem hcp (hmp hc)
          rwa [sub_sub_cancel] at this
        rw [powIff p (finInf K m p)]
        refine ⟨β, α, hnot β hβ.2.1, hnot α hα.2.1, ?_, ?_⟩
        · simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
          field_simp
        · apply hmkImpl
          have := m.sub_mem hβ.2.1 hα.2.1
          rwa [sub_sub_sub_cancel_right] at this
      · have hpT : p ∈ T := by
          rcases Finset.mem_union.mp hpS with h | h
          · exact h
          · exact absurd h hpmImpl
        have hmult : finInf K m p = 0 :=
          Multiset.count_eq_zero.mpr (fun h => hpmImpl (Multiset.mem_toFinset.mpr h))
        rw [hmult]
        have hIsMaximalEqIdeal := (hT p hpT).1
        let v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
          ⟨p, hIsMaximalEqIdeal.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hIsMaximalEqIdeal (RingOfIntegers.not_isField K)⟩
        refine (subgroupIffAsIdeal (M := M) v _).mpr ?_
        have hspImpl : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K))
            ((Units.mk0 (β : K) realInProof_93 * (Units.mk0 (α : K) hDegreeEqLeTrans)⁻¹ : Kˣ) : K) =
            FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K β) *
              (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K α))⁻¹ := by
          rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.spanSingleton_mul_spanSingleton]
          simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
        have hsα : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K α) ≠ 0 :=
          FractionalIdeal.spanSingleton_ne_zero_iff.mpr hDegreeEqLeTrans
        have hSDistinct : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K β) ≠ 0 :=
          FractionalIdeal.spanSingleton_ne_zero_iff.mpr realInProof_93
        rw [hspImpl, FractionalIdeal.count_mul K v hSDistinct (inv_ne_zero hsα), FractionalIdeal.count_inv]
        have hf := congrArg (fun I : Ideal (𝓞 K) => (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)) hrel
        simp only [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton] at hf
        have hCNotMemAdjoin : ((Ideal.relNorm (𝓞 K) A : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 :=
          FractionalIdeal.coeIdeal_ne_zero.mpr ((Ideal.relNorm_eq_bot_iff).not.mpr hA)
        have hCBound_2 : ((Ideal.relNorm (𝓞 K) B : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 :=
          FractionalIdeal.coeIdeal_ne_zero.mpr ((Ideal.relNorm_eq_bot_iff).not.mpr hB)
        have hcx : ((idealInProof_38 (T ∪ valueEqZero_7 K m) (Ideal.span {x}) : Ideal (𝓞 K)) :
            FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 :=
          FractionalIdeal.coeIdeal_ne_zero.mpr (idealNeIsCoprime_3 m hm _ hS _ hx').1
        have hcyImpl : ((idealInProof_38 (T ∪ valueEqZero_7 K m) (Ideal.span {y}) : Ideal (𝓞 K)) :
            FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 :=
          FractionalIdeal.coeIdeal_ne_zero.mpr (idealNeIsCoprime_3 m hm _ hS _ hy').1
        have hc := congrArg (FractionalIdeal.count K v) hf
        rw [FractionalIdeal.count_mul K v (mul_ne_zero hsα hCNotMemAdjoin) hcx,
          FractionalIdeal.count_mul K v hsα hCNotMemAdjoin,
          FractionalIdeal.count_mul K v (mul_ne_zero hSDistinct hCBound_2) hcyImpl,
          FractionalIdeal.count_mul K v hSDistinct hCBound_2] at hc
        have hzeroImpl : ∀ I : Ideal (𝓞 K), FractionalIdeal.count K v
            ((idealInProof_38 (T ∪ valueEqZero_7 K m) I : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = 0 := by
          intro I
          apply fractionalIdealEqZero_3
          intro P hP
          rw [Multiset.mem_filter] at hP
          refine ⟨UniqueFactorizationMonoid.prime_of_normalized_factor P hP.1, ?_⟩
          rintro rfl
          exact hP.2 hpS
        rw [hzeroImpl, hzeroImpl] at hc
        have hdA := asIdealDvdFractionalIdeal (M := M) v A hA
        have hdB := asIdealDvdFractionalIdeal (M := M) v B hB
        have heq : FractionalIdeal.count K v
              (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K β)) +
            -FractionalIdeal.count K v
              (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K α)) =
            FractionalIdeal.count K v
              ((Ideal.relNorm (𝓞 K) A : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) -
            FractionalIdeal.count K v
              ((Ideal.relNorm (𝓞 K) B : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
          linarith
        rw [heq]
        exact dvd_sub hdA hdB
  · rw [subgroupInProof_31, Subgroup.mem_iInf]
    intro q
    rw [Subgroup.mem_iInf]
    rintro ⟨hIsMaximalIdentity, hqS⟩
    refine aMemSubgroup_2 q hIsMaximalIdentity.isPrime _ _ _ ?_ ?_ _ _ hXY ?_ ?_
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hy0 hβ.1) (inlInr _ ha₁)) (inlInr _ hb₂)
    · have hwK : ((a * w⁻¹ : Kˣ) : K) = (x : K) * (α : K) * (n : K) / ((y : K) * (β : K)) := by
        simp only [w, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, haK]
        field_simp
      rw [hwK, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hIsIntegralIdentity realInProof_93)]
      push_cast
      linear_combination ((x : K) * (α : K) * (y : K) * (β : K)) * hn
    · intro h
      rcases (hIsMaximalIdentity.isPrime.mul_le).mp h with h | h
      · exact hqS (hUnionIdentity_10 q hIsMaximalIdentity.isPrime h)
      · obtain ⟨Q, hQ, isCoprimeIdeal_4, hQq⟩ := isMaximalEqQ adjoinMembership_3 hJA q hIsMaximalIdentity.isPrime h
        exact hqS (Finset.mem_union_left _ (hQq ▸ hAdjoinMembership_9 Q hQ isCoprimeIdeal_4))
    · intro h
      rcases (hIsMaximalIdentity.isPrime.mul_le).mp h with h | h
      · exact hqS (hUnionIdentity_17 q hIsMaximalIdentity.isPrime h)
      · obtain ⟨Q, hQ, isCoprimeIdeal_4, hQq⟩ := isMaximalEqQ JB hJB q hIsMaximalIdentity.isPrime h
        exact hqS (Finset.mem_union_left _ (hQq ▸ hIntNorm_4 Q hQ isCoprimeIdeal_4))
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/ArtinReciprocity/LocalIndexLeSubgroup.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
theorem localIndexLeSubgroup (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (T : Finset (Ideal (𝓞 K)))
    (hT : ∀ p ∈ T, p.IsMaximal ∧ ¬ m ≤ p)
    (isDedekindDomainHeightOneSpectrum_8 : ∀ p : Ideal (𝓞 K), p.IsMaximal → IdealIsMaximalCondition K M p → m ≤ p)
    (hM : IdealSpanCondition_4 M fun Q => Q.under (𝓞 K) ∈ T) :
    (∏ p ∈ T ∪ valueEqZero_7 K m, localIndexImpl K M p (finInf K m p)) * 2 ^ (infinitePlaceIsReal_2 K M).card ≤
      cardQuotInProof K M m *
        (subgroupInProof_39 K M (T ∪ valueEqZero_7 K m) (finInf K m)).relIndex (subgroupInProof_31 K (T ∪ valueEqZero_7 K m)) := by
  classical
  set S := T ∪ valueEqZero_7 K m with hSdef
  set W := subgroupInProof_39 K M S (finInf K m) with hW
  set E := subgroupInProof_31 K S with hE
  have hS : ∀ p ∈ S, p.IsMaximal := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact (hT p h).1
    · have hp' : p ∈ UniqueFactorizationMonoid.normalizedFactors m := Multiset.mem_toFinset.mp h
      have hpr : Prime p := UniqueFactorizationMonoid.prime_of_normalized_factor p hp'
      have hpi : p.IsPrime := (Ideal.prime_iff_isPrime hpr.ne_zero).mp hpr
      exact hpi.isMaximal hpr.ne_zero
  have h1 := localIndexLeIndex (M := M) S hS (finInf K m)
  have h2 := subgroupBound_4 (M := M) m hm T (fun p h => ⟨(hT p h).1, (hT p h).2⟩) hM
  have h3 : W.relIndex (W ⊔ E) * (W ⊔ E).index = W.index :=
    Subgroup.relIndex_mul_index le_sup_left
  have h4 : W.relIndex (W ⊔ E) = W.relIndex E := Subgroup.relIndex_sup_left E W
  rw [h4] at h3
  calc (∏ p ∈ S, localIndexImpl K M p (finInf K m p)) * 2 ^ (infinitePlaceIsReal_2 K M).card ≤ W.index := h1
    _ = W.relIndex E * (W ⊔ E).index := h3.symm
    _ ≤ W.relIndex E * cardQuotInProof K M m := Nat.mul_le_mul_left _ h2
    _ = cardQuotInProof K M m * W.relIndex E := Nat.mul_comm _ _
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/SubmoduleFieldCondition.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace HQEnd
noncomputable section
variable {A : Type*} [AddCommGroup A]
def hqEnd (σ : AddMonoid.End A) (n : ℕ) : AddMonoid.End A := ∑ i ∈ Finset.range n, σ ^ i
def submoduleField (σ : AddMonoid.End A) (n : ℕ) : Type _ :=
  (1 - σ).ker ⧸ (hqEnd σ n).range.addSubgroupOf (1 - σ).ker
def kerObj (σ : AddMonoid.End A) (n : ℕ) : Type _ :=
  (hqEnd σ n).ker ⧸ (1 - σ).range.addSubgroupOf (hqEnd σ n).ker
def hqCardSub (σ : AddMonoid.End A) (n : ℕ) : ℚ := (Nat.card (submoduleField σ n) : ℚ) / Nat.card (kerObj σ n)
instance (σ : AddMonoid.End A) (n : ℕ) : AddCommGroup (submoduleField σ n) :=
  inferInstanceAs (AddCommGroup (_ ⧸ _))
instance (σ : AddMonoid.End A) (n : ℕ) : AddCommGroup (kerObj σ n) :=
  inferInstanceAs (AddCommGroup (_ ⧸ _))
def hqEnd_6 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d : ℕ) :
    AddMonoid.End (Fin d → B) where
  toFun f i := if h : i.val + 1 < d then f ⟨i.val + 1, h⟩ else τ (f ⟨0, Fin.pos i⟩)
  map_zero' := by
    funext i
    by_cases h : i.val + 1 < d <;> simp [h]
  map_add' f g := by
    funext i
    by_cases h : i.val + 1 < d <;> simp [h]
def hqEnd_5 {G : Type*} [CommGroup G] (φ : G →* G) : AddMonoid.End (Additive G) :=
  MonoidHom.toAdditive φ
def hqField (σ : AddMonoid.End A) (n : ℕ) : Prop := Finite (submoduleField σ n) ∧ Finite (kerObj σ n)
end
end HQEnd
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/RangeLeKer.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace HQEnd
variable {A : Type*} [AddCommGroup A]
theorem mulIdentity_1437 (σ : AddMonoid.End A) (n : ℕ) : hqEnd σ n * σ = σ * hqEnd σ n := by
  unfold hqEnd
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (pow_mul_comm' σ i)
theorem mulEqPow_61 (σ : AddMonoid.End A) (n : ℕ) : (1 - σ) * hqEnd σ n = 1 - σ ^ n := by
  unfold hqEnd
  exact mul_neg_geom_sum σ n
theorem rangeLeKer (σ : AddMonoid.End A) (n : ℕ) (hσ : σ ^ n = 1) :
    (hqEnd σ n).range ≤ (1 - σ).ker := by
  rintro _ ⟨a, rfl⟩
  change ((1 - σ) * hqEnd σ n) a = 0
  rw [mulEqPow_61, hσ, sub_self]
  rfl
theorem rangeLeKer_2 (σ : AddMonoid.End A) (n : ℕ) (hσ : σ ^ n = 1) :
    (1 - σ).range ≤ (hqEnd σ n).ker := by
  rintro _ ⟨a, rfl⟩
  change (hqEnd σ n * (1 - σ)) a = 0
  have h : hqEnd σ n * (1 - σ) = (1 - σ) * hqEnd σ n := by
    rw [mul_sub, sub_mul, mul_one, one_mul, mulIdentity_1437]
  rw [h, mulEqPow_61, hσ, sub_self]
  rfl
end HQEnd
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/ExistsSubmoduleFieldExact.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace HQEnd
variable {A : Type*} [AddCommGroup A]
private structure RealDepData (X Y Z : Type*) [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] where
  f : X →+ Y
  g : Y →+ Z
  hf : Function.Injective f
  hg : Function.Surjective g
  hfg : Function.Exact f g
  InrGtCondition : X →+ X
  FixMemMvPolynomialSymplecticGroup : X →+ X
  PB : Y →+ Y
  valuationSubringOver : Y →+ Y
  submoduleInProof_14 : Z →+ Z
  IntermediateFieldCondition_2 : Z →+ Z
  mvPolynomialPowerSeries : ∀ a, f (InrGtCondition a) = PB (f a)
  mvPolynomialEval_2 : ∀ a, f (FixMemMvPolynomialSymplecticGroup a) = valuationSubringOver (f a)
  constInProof_2 : ∀ b, g (PB b) = submoduleInProof_14 (g b)
  matrixGeneralLinearGroup_3 : ∀ b, g (valuationSubringOver b) = IntermediateFieldCondition_2 (g b)
  hValueEqZero_13 : ∀ b, PB (valuationSubringOver b) = 0
  hValueEqZero_14 : ∀ b, valuationSubringOver (PB b) = 0
namespace RealDepData
private def swap {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) : RealDepData X Y Z where
  f := K.f
  g := K.g
  hf := K.hf
  hg := K.hg
  hfg := K.hfg
  InrGtCondition := K.FixMemMvPolynomialSymplecticGroup
  FixMemMvPolynomialSymplecticGroup := K.InrGtCondition
  PB := K.valuationSubringOver
  valuationSubringOver := K.PB
  submoduleInProof_14 := K.IntermediateFieldCondition_2
  IntermediateFieldCondition_2 := K.submoduleInProof_14
  mvPolynomialPowerSeries := K.mvPolynomialEval_2
  mvPolynomialEval_2 := K.mvPolynomialPowerSeries
  constInProof_2 := K.matrixGeneralLinearGroup_3
  matrixGeneralLinearGroup_3 := K.constInProof_2
  hValueEqZero_13 := K.hValueEqZero_14
  hValueEqZero_14 := K.hValueEqZero_13
private def kerInProof_3 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) : K.InrGtCondition.ker →+ K.PB.ker :=
  AddMonoidHom.mk' (fun x => ⟨K.f (x : X), by
    rw [AddMonoidHom.mem_ker, ← K.mvPolynomialPowerSeries, AddMonoidHom.mem_ker.mp x.2, map_zero]⟩)
    (fun x y => Subtype.ext (map_add K.f (x : X) y))
private def kerSubmodule {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) : K.PB.ker →+ K.submoduleInProof_14.ker :=
  AddMonoidHom.mk' (fun x => ⟨K.g (x : Y), by
    rw [AddMonoidHom.mem_ker, ← K.constInProof_2, AddMonoidHom.mem_ker.mp x.2, map_zero]⟩)
    (fun x y => Subtype.ext (map_add K.g (x : Y) y))
private def kerRange {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) :
    (K.InrGtCondition.ker ⧸ K.FixMemMvPolynomialSymplecticGroup.range.addSubgroupOf K.InrGtCondition.ker) →+
      (K.PB.ker ⧸ K.valuationSubringOver.range.addSubgroupOf K.PB.ker) :=
  QuotientAddGroup.map _ _ K.kerInProof_3 (by
    intro x hx
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf]
    rw [AddSubgroup.mem_addSubgroupOf] at hx
    obtain ⟨a, ha⟩ := hx
    exact ⟨K.f a, by rw [← K.mvPolynomialEval_2, ha]; rfl⟩)
private def kerRange_2 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) :
    (K.PB.ker ⧸ K.valuationSubringOver.range.addSubgroupOf K.PB.ker) →+
      (K.submoduleInProof_14.ker ⧸ K.IntermediateFieldCondition_2.range.addSubgroupOf K.submoduleInProof_14.ker) :=
  QuotientAddGroup.map _ _ K.kerSubmodule (by
    intro x hx
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf]
    rw [AddSubgroup.mem_addSubgroupOf] at hx
    obtain ⟨a, ha⟩ := hx
    exact ⟨K.g a, by rw [← K.matrixGeneralLinearGroup_3, ha]; rfl⟩)
private theorem exists_liftImpl {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) (c : K.submoduleInProof_14.ker) :
    ∃ p : X × Y, K.g p.2 = c ∧ K.f p.1 = K.PB p.2 := by
  obtain ⟨b, hb⟩ := K.hg c
  have h0 : K.g (K.PB b) = 0 := by rw [K.constInProof_2, hb, AddMonoidHom.mem_ker.mp c.2]
  obtain ⟨a, ha⟩ := (K.hfg (K.PB b)).mp h0
  exact ⟨(a, b), hb, ha⟩
private theorem aMemKer_2 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) (a : X) (b : Y) (h : K.f a = K.PB b) :
    a ∈ K.FixMemMvPolynomialSymplecticGroup.ker := by
  rw [AddMonoidHom.mem_ker]
  apply K.hf
  rw [K.mvPolynomialEval_2, h, K.hValueEqZero_14, map_zero]
private theorem subMemRange {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) (a a' : X) (b b' : Y) (hb : K.g b = K.g b')
    (ha : K.f a = K.PB b) (ha' : K.f a' = K.PB b') : a - a' ∈ K.InrGtCondition.range := by
  have h0 : K.g (b - b') = 0 := by rw [map_sub, hb, sub_self]
  obtain ⟨x, hx⟩ := (K.hfg (b - b')).mp h0
  refine ⟨x, K.hf ?_⟩
  rw [K.mvPolynomialPowerSeries, hx, map_sub, map_sub, ha, ha']
private noncomputable def kerRange_3 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) (c : K.submoduleInProof_14.ker) :
    K.FixMemMvPolynomialSymplecticGroup.ker ⧸ K.InrGtCondition.range.addSubgroupOf K.FixMemMvPolynomialSymplecticGroup.ker :=
  QuotientAddGroup.mk ⟨(Classical.choose (K.exists_liftImpl c)).1,
    K.aMemKer_2 _ _ (Classical.choose_spec (K.exists_liftImpl c)).2⟩
private theorem kerRangeEqQuotientAddGroup {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) (c : K.submoduleInProof_14.ker) (a : X) (b : Y) (hb : K.g b = c)
    (ha : K.f a = K.PB b) :
    K.kerRange_3 c = QuotientAddGroup.mk ⟨a, K.aMemKer_2 a b ha⟩ := by
  have hs := Classical.choose_spec (K.exists_liftImpl c)
  unfold kerRange_3
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
  have := K.subMemRange a _ b _ (hb.trans hs.1.symm) ha hs.2
  have e : (↑(-(⟨(Classical.choose (K.exists_liftImpl c)).1,
      K.aMemKer_2 _ _ hs.2⟩ : K.FixMemMvPolynomialSymplecticGroup.ker) + ⟨a, K.aMemKer_2 a b ha⟩) : X) =
      a - (Classical.choose (K.exists_liftImpl c)).1 := by
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg]
    abel
  rw [e]
  exact this
private noncomputable def submoduleKer {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) :
    K.submoduleInProof_14.ker →+ (K.FixMemMvPolynomialSymplecticGroup.ker ⧸ K.InrGtCondition.range.addSubgroupOf K.FixMemMvPolynomialSymplecticGroup.ker) :=
  AddMonoidHom.mk' K.kerRange_3 (fun c c' => by
    have h1 := Classical.choose_spec (K.exists_liftImpl c)
    have h2 := Classical.choose_spec (K.exists_liftImpl c')
    rw [K.kerRangeEqQuotientAddGroup (c + c') ((Classical.choose (K.exists_liftImpl c)).1 +
      (Classical.choose (K.exists_liftImpl c')).1)
      ((Classical.choose (K.exists_liftImpl c)).2 + (Classical.choose (K.exists_liftImpl c')).2)
      (by rw [map_add, h1.1, h2.1]; rfl) (by rw [map_add, map_add, h1.2, h2.2])]
    rfl)
private theorem submoduleKerEqKerRange {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) (c : K.submoduleInProof_14.ker) : K.submoduleKer c = K.kerRange_3 c := rfl
private noncomputable def delta {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) :
    (K.submoduleInProof_14.ker ⧸ K.IntermediateFieldCondition_2.range.addSubgroupOf K.submoduleInProof_14.ker) →+
      (K.FixMemMvPolynomialSymplecticGroup.ker ⧸ K.InrGtCondition.range.addSubgroupOf K.FixMemMvPolynomialSymplecticGroup.ker) :=
  QuotientAddGroup.lift _ K.submoduleKer (by
    intro c hc
    rw [AddSubgroup.mem_addSubgroupOf] at hc
    obtain ⟨c', hc'⟩ := hc
    obtain ⟨b', hb'⟩ := K.hg c'
    rw [AddMonoidHom.mem_ker, submoduleKerEqKerRange,
      K.kerRangeEqQuotientAddGroup c 0 (K.valuationSubringOver b') (by rw [K.matrixGeneralLinearGroup_3, hb', hc']) (by rw [map_zero, K.hValueEqZero_13])]
    rfl)
private theorem kerRangeEqQuotientAddGroup_3 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) (x : K.InrGtCondition.ker) :
    K.kerRange (QuotientAddGroup.mk x) = QuotientAddGroup.mk (K.kerInProof_3 x) := rfl
private theorem kerRangeEqQuotientAddGroup_2 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) (x : K.PB.ker) :
    K.kerRange_2 (QuotientAddGroup.mk x) = QuotientAddGroup.mk (K.kerSubmodule x) := rfl
private theorem deltaEqKerRange {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) (c : K.submoduleInProof_14.ker) :
    K.delta (QuotientAddGroup.mk c) = K.kerRange_3 c := rfl
private theorem exactKerRange {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) : Function.Exact K.kerRange K.kerRange_2 := by
  intro y
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  constructor
  · intro h
    rw [kerRangeEqQuotientAddGroup_2, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h
    obtain ⟨c', hc'⟩ := h
    have hc2Impl : K.IntermediateFieldCondition_2 c' = K.g (x : Y) := hc'
    obtain ⟨b', hb'⟩ := K.hg c'
    have h0 : K.g ((x : Y) - K.valuationSubringOver b') = 0 := by rw [map_sub, K.matrixGeneralLinearGroup_3, hb', hc2Impl, sub_self]
    obtain ⟨a, ha⟩ := (K.hfg _).mp h0
    have hPa : K.InrGtCondition a = 0 := K.hf (by
      rw [K.mvPolynomialPowerSeries, ha, map_sub, K.hValueEqZero_13, AddMonoidHom.mem_ker.mp x.2, sub_zero, map_zero])
    refine ⟨QuotientAddGroup.mk ⟨a, hPa⟩, ?_⟩
    rw [kerRangeEqQuotientAddGroup_3, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
    refine ⟨b', ?_⟩
    show K.valuationSubringOver b' = -(K.f a) + (x : Y)
    rw [ha]
    abel
  · rintro ⟨z, hz⟩
    rw [← hz]
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [kerRangeEqQuotientAddGroup_3, kerRangeEqQuotientAddGroup_2, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    refine ⟨0, ?_⟩
    show K.IntermediateFieldCondition_2 0 = K.g (K.f (a : X))
    rw [map_zero, (K.hfg (K.f (a : X))).mpr ⟨a, rfl⟩]
private theorem exactKerRange_2 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) : Function.Exact K.kerRange_2 K.delta := by
  intro y
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective y
  have hs := Classical.choose_spec (K.exists_liftImpl c)
  constructor
  · intro h
    rw [deltaEqKerRange, K.kerRangeEqQuotientAddGroup c _ _ hs.1 hs.2, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf] at h
    obtain ⟨a'', ha''⟩ := h
    have ha2Impl : K.InrGtCondition a'' = (Classical.choose (K.exists_liftImpl c)).1 := ha''
    have hkerImpl : (Classical.choose (K.exists_liftImpl c)).2 - K.f a'' ∈ K.PB.ker := by
      rw [AddMonoidHom.mem_ker, map_sub, ← K.mvPolynomialPowerSeries, ha2Impl, hs.2, sub_self]
    refine ⟨QuotientAddGroup.mk ⟨_, hkerImpl⟩, ?_⟩
    rw [kerRangeEqQuotientAddGroup_2]
    congr 1
    apply Subtype.ext
    show K.g ((Classical.choose (K.exists_liftImpl c)).2 - K.f a'') = c
    rw [map_sub, hs.1, (K.hfg _).mpr ⟨a'', rfl⟩, sub_zero]
  · rintro ⟨z, hz⟩
    rw [← hz]
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [kerRangeEqQuotientAddGroup_2, deltaEqKerRange,
      K.kerRangeEqQuotientAddGroup _ 0 (b : Y) rfl (by rw [map_zero, AddMonoidHom.mem_ker.mp b.2])]
    rfl
private theorem exactDelta {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) : Function.Exact K.delta K.swap.kerRange := by
  intro y
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  constructor
  · intro h
    have h2 := (kerRangeEqQuotientAddGroup_3 K.swap a).symm.trans h
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h2
    obtain ⟨b, hb⟩ := h2
    have hb' : K.f (a : X) = K.PB b := hb.symm
    have hc : K.g b ∈ K.submoduleInProof_14.ker := by
      rw [AddMonoidHom.mem_ker, ← K.constInProof_2, ← hb', (K.hfg _).mpr ⟨_, rfl⟩]
    refine ⟨QuotientAddGroup.mk ⟨K.g b, hc⟩, ?_⟩
    rw [deltaEqKerRange, K.kerRangeEqQuotientAddGroup _ (a : X) b rfl hb']
  · rintro ⟨z, hz⟩
    rw [← hz]
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective z
    have hs := Classical.choose_spec (K.exists_liftImpl c)
    rw [deltaEqKerRange, K.kerRangeEqQuotientAddGroup c _ _ hs.1 hs.2]
    refine (kerRangeEqQuotientAddGroup_3 K.swap ⟨(Classical.choose (K.exists_liftImpl c)).1,
      K.aMemKer_2 _ _ hs.2⟩).trans ?_
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    exact ⟨(Classical.choose (K.exists_liftImpl c)).2, hs.2.symm⟩
end RealDepData
theorem existsSubmoduleFieldExact {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (σA : AddMonoid.End A) (hqEnd_9 : AddMonoid.End B) (hqEnd_11 : AddMonoid.End C) (n : ℕ)
    (f : A →+ B) (g : B →+ C) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) (hfσ : ∀ a, f (σA a) = hqEnd_9 (f a)) (finiteIndexInProof_21 : ∀ b, g (hqEnd_9 b) = hqEnd_11 (g b))
    (hA : σA ^ n = 1) (hB : hqEnd_9 ^ n = 1) (hC : hqEnd_11 ^ n = 1) :
    ∃ (f₀ : submoduleField σA n →+ submoduleField hqEnd_9 n) (f₁ : submoduleField hqEnd_9 n →+ submoduleField hqEnd_11 n) (f₂ : submoduleField hqEnd_11 n →+ kerObj σA n)
      (f₃ : kerObj σA n →+ kerObj hqEnd_9 n) (f₄ : kerObj hqEnd_9 n →+ kerObj hqEnd_11 n) (f₅ : kerObj hqEnd_11 n →+ submoduleField σA n),
      Function.Exact f₀ f₁ ∧ Function.Exact f₁ f₂ ∧ Function.Exact f₂ f₃ ∧
      Function.Exact f₃ f₄ ∧ Function.Exact f₄ f₅ ∧ Function.Exact f₅ f₀ := by
  have hpf : ∀ (i : ℕ) (a : A), f ((σA ^ i) a) = (hqEnd_9 ^ i) (f a) := by
    intro i
    induction i with
    | zero => intro a; rfl
    | succ i ih =>
      intro a
      rw [pow_succ', pow_succ']
      exact (hfσ _).trans (congrArg hqEnd_9 (ih a))
  have hpg : ∀ (i : ℕ) (b : B), g ((hqEnd_9 ^ i) b) = (hqEnd_11 ^ i) (g b) := by
    intro i
    induction i with
    | zero => intro b; rfl
    | succ i ih =>
      intro b
      rw [pow_succ', pow_succ']
      exact (finiteIndexInProof_21 _).trans (congrArg hqEnd_11 (ih b))
  have hsfImpl : ∀ (m : ℕ) (x : _), f ((∑ i ∈ Finset.range m, σA ^ i) x) =
      (∑ i ∈ Finset.range m, hqEnd_9 ^ i) (f x) := by
    intro m
    induction m with
    | zero =>
      intro x
      rw [Finset.sum_range_zero, Finset.sum_range_zero]
      exact map_zero f
    | succ m ih =>
      intro x
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      show f ((∑ i ∈ Finset.range m, σA ^ i) x + (σA ^ m) x) =
        (∑ i ∈ Finset.range m, hqEnd_9 ^ i) (f x) + (hqEnd_9 ^ m) (f x)
      rw [map_add, ih, hpf]
  have hsg : ∀ (m : ℕ) (x : _), g ((∑ i ∈ Finset.range m, hqEnd_9 ^ i) x) =
      (∑ i ∈ Finset.range m, hqEnd_11 ^ i) (g x) := by
    intro m
    induction m with
    | zero =>
      intro x
      rw [Finset.sum_range_zero, Finset.sum_range_zero]
      exact map_zero g
    | succ m ih =>
      intro x
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      show g ((∑ i ∈ Finset.range m, hqEnd_9 ^ i) x + (hqEnd_9 ^ m) x) =
        (∑ i ∈ Finset.range m, hqEnd_11 ^ i) (g x) + (hqEnd_11 ^ m) (g x)
      rw [map_add, ih, hpg]
  let K : RealDepData A B C :=
    { f := f, g := g, hf := hf, hg := hg, hfg := hfg
      InrGtCondition := ((1 - σA : AddMonoid.End A) : A →+ A)
      FixMemMvPolynomialSymplecticGroup := (hqEnd σA n : A →+ A)
      PB := ((1 - hqEnd_9 : AddMonoid.End B) : B →+ B)
      valuationSubringOver := (hqEnd hqEnd_9 n : B →+ B)
      submoduleInProof_14 := ((1 - hqEnd_11 : AddMonoid.End C) : C →+ C)
      IntermediateFieldCondition_2 := (hqEnd hqEnd_11 n : C →+ C)
      mvPolynomialPowerSeries := fun a => by
        show f (a - σA a) = f a - hqEnd_9 (f a)
        rw [map_sub, hfσ]
      mvPolynomialEval_2 := fun a => hsfImpl n a
      constInProof_2 := fun b => by
        show g (b - hqEnd_9 b) = g b - hqEnd_11 (g b)
        rw [map_sub, finiteIndexInProof_21]
      matrixGeneralLinearGroup_3 := fun b => hsg n b
      hValueEqZero_13 := fun b => rangeLeKer hqEnd_9 n hB ⟨b, rfl⟩
      hValueEqZero_14 := fun b => rangeLeKer_2 hqEnd_9 n hB ⟨b, rfl⟩ }
  exact ⟨K.kerRange, K.kerRange_2, K.delta, K.swap.kerRange, K.swap.kerRange_2, K.swap.delta, K.exactKerRange,
    K.exactKerRange_2, K.exactDelta, K.swap.exactKerRange, K.swap.exactKerRange_2, K.swap.exactDelta⟩
end HQEnd
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/RangeOfSurjective.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace HQEnd
variable {A : Type*} [AddCommGroup A]
private lemma cardIdentity_163 {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) : Nat.card G = Nat.card f.ker * Nat.card f.range := by
  rw [← AddSubgroup.index_ker, AddSubgroup.card_mul_index]
private lemma kerEqRange {G₀ G₁ G₂ : Type*} [AddCommGroup G₀] [AddCommGroup G₁]
    [AddCommGroup G₂] (f : G₀ →+ G₁) (g : G₁ →+ G₂) (h : Function.Exact f g) :
    g.ker = f.range := by
  ext y
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range, h y, Set.mem_range]
theorem cardIdentity_94 {G₀ G₁ G₂ G₃ computableInProof_173 cardIdentity_212 : Type*} [AddCommGroup G₀] [AddCommGroup G₁]
    [AddCommGroup G₂] [AddCommGroup G₃] [AddCommGroup computableInProof_173] [AddCommGroup cardIdentity_212]
    [Finite G₀] [Finite G₁] [Finite G₂] [Finite G₃] [Finite computableInProof_173] [Finite cardIdentity_212]
    (f₀ : G₀ →+ G₁) (f₁ : G₁ →+ G₂) (f₂ : G₂ →+ G₃) (f₃ : G₃ →+ computableInProof_173) (f₄ : computableInProof_173 →+ cardIdentity_212)
    (f₅ : cardIdentity_212 →+ G₀) (h₀ : Function.Exact f₀ f₁) (h₁ : Function.Exact f₁ f₂)
    (h₂ : Function.Exact f₂ f₃) (h₃ : Function.Exact f₃ f₄) (h₄ : Function.Exact f₄ f₅)
    (h₅ : Function.Exact f₅ f₀) :
    Nat.card G₀ * Nat.card G₂ * Nat.card computableInProof_173 = Nat.card G₁ * Nat.card G₃ * Nat.card cardIdentity_212 := by
  rw [cardIdentity_163 f₀, cardIdentity_163 f₁,
    cardIdentity_163 f₂, cardIdentity_163 f₃,
    cardIdentity_163 f₄, cardIdentity_163 f₅,
    kerEqRange f₅ f₀ h₅, kerEqRange f₀ f₁ h₀,
    kerEqRange f₁ f₂ h₁, kerEqRange f₂ f₃ h₂,
    kerEqRange f₃ f₄ h₃, kerEqRange f₄ f₅ h₄]
  ring
theorem rangeOfSurjective {G₀ G₁ G₂ : Type*} [AddCommGroup G₀] [AddCommGroup G₁] [AddCommGroup G₂]
    [Finite G₀] [Finite G₂] (f : G₀ →+ G₁) (g : G₁ →+ G₂) (h : Function.Exact f g) :
    Finite G₁ := by
  have : Finite f.range := Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have h1 : Nat.card g.ker ≠ 0 := by
    rw [kerEqRange f g h]
    exact Nat.card_pos.ne'
  have h2 : Nat.card g.range ≠ 0 := Nat.card_pos.ne'
  apply Nat.finite_of_card_ne_zero
  rw [cardIdentity_163 g]
  exact mul_ne_zero h1 h2
end HQEnd
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/MulIdentity.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace HQEnd
variable {A : Type*} [AddCommGroup A]
private lemma mulIdentity_1068 {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (σA : AddMonoid.End A) (hqEnd_9 : AddMonoid.End B) (hqEnd_11 : AddMonoid.End C) (n : ℕ)
    (hA : hqField σA n) (hB : hqField hqEnd_9 n) (hC : hqField hqEnd_11 n)
    (f₀ : submoduleField σA n →+ submoduleField hqEnd_9 n) (f₁ : submoduleField hqEnd_9 n →+ submoduleField hqEnd_11 n) (f₂ : submoduleField hqEnd_11 n →+ kerObj σA n)
    (f₃ : kerObj σA n →+ kerObj hqEnd_9 n) (f₄ : kerObj hqEnd_9 n →+ kerObj hqEnd_11 n) (f₅ : kerObj hqEnd_11 n →+ submoduleField σA n)
    (e₀ : Function.Exact f₀ f₁) (e₁ : Function.Exact f₁ f₂) (e₂ : Function.Exact f₂ f₃)
    (e₃ : Function.Exact f₃ f₄) (e₄ : Function.Exact f₄ f₅) (e₅ : Function.Exact f₅ f₀) :
    hqCardSub hqEnd_9 n = hqCardSub σA n * hqCardSub hqEnd_11 n := by
  have := hA.1; have := hA.2; have := hB.1; have := hB.2; have := hC.1; have := hC.2
  have key := cardIdentity_94 f₀ f₁ f₂ f₃ f₄ f₅ e₀ e₁ e₂ e₃ e₄ e₅
  have p1 : (0 : ℚ) < Nat.card (kerObj σA n) := by exact_mod_cast Nat.card_pos
  have p2 : (0 : ℚ) < Nat.card (kerObj hqEnd_9 n) := by exact_mod_cast Nat.card_pos
  have p3Impl : (0 : ℚ) < Nat.card (kerObj hqEnd_11 n) := by exact_mod_cast Nat.card_pos
  have hCardIdentity_121 : (Nat.card (submoduleField σA n) : ℚ) * Nat.card (submoduleField hqEnd_11 n) * Nat.card (kerObj hqEnd_9 n) =
      (Nat.card (submoduleField hqEnd_9 n) : ℚ) * Nat.card (kerObj σA n) * Nat.card (kerObj hqEnd_11 n) := by
    exact_mod_cast key
  unfold hqCardSub
  rw [div_mul_div_comm, div_eq_div_iff p2.ne' (mul_pos p1 p3Impl).ne']
  linear_combination -hCardIdentity_121
theorem mulIdentity_185 {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (σA : AddMonoid.End A) (hqEnd_9 : AddMonoid.End B) (hqEnd_11 : AddMonoid.End C) (n : ℕ)
    (f : A →+ B) (g : B →+ C) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) (hfσ : ∀ a, f (σA a) = hqEnd_9 (f a)) (finiteIndexInProof_21 : ∀ b, g (hqEnd_9 b) = hqEnd_11 (g b))
    (hA : σA ^ n = 1) (hB : hqEnd_9 ^ n = 1) (hC : hqEnd_11 ^ n = 1) :
    (hqField σA n → hqField hqEnd_11 n → hqField hqEnd_9 n ∧ hqCardSub hqEnd_9 n = hqCardSub σA n * hqCardSub hqEnd_11 n) ∧
    (hqField σA n → hqField hqEnd_9 n → hqField hqEnd_11 n ∧ hqCardSub hqEnd_9 n = hqCardSub σA n * hqCardSub hqEnd_11 n) ∧
    (hqField hqEnd_9 n → hqField hqEnd_11 n → hqField σA n ∧ hqCardSub hqEnd_9 n = hqCardSub σA n * hqCardSub hqEnd_11 n) := by
  obtain ⟨f₀, f₁, f₂, f₃, f₄, f₅, e₀, e₁, e₂, e₃, e₄, e₅⟩ :=
    existsSubmoduleFieldExact σA hqEnd_9 hqEnd_11 n f g hf hg hfg hfσ finiteIndexInProof_21 hA hB hC
  refine ⟨fun a c => ?_, fun a b => ?_, fun b c => ?_⟩
  · have := a.1; have := a.2; have := c.1; have := c.2
    have hb : hqField hqEnd_9 n := ⟨rangeOfSurjective f₀ f₁ e₀, rangeOfSurjective f₃ f₄ e₃⟩
    exact ⟨hb, mulIdentity_1068 σA hqEnd_9 hqEnd_11 n a hb c f₀ f₁ f₂ f₃ f₄ f₅ e₀ e₁ e₂ e₃ e₄ e₅⟩
  · have := a.1; have := a.2; have := b.1; have := b.2
    have hc : hqField hqEnd_11 n := ⟨rangeOfSurjective f₁ f₂ e₁, rangeOfSurjective f₄ f₅ e₄⟩
    exact ⟨hc, mulIdentity_1068 σA hqEnd_9 hqEnd_11 n a b hc f₀ f₁ f₂ f₃ f₄ f₅ e₀ e₁ e₂ e₃ e₄ e₅⟩
  · have := b.1; have := b.2; have := c.1; have := c.2
    have ha : hqField σA n := ⟨rangeOfSurjective f₅ f₀ e₅, rangeOfSurjective f₂ f₃ e₂⟩
    exact ⟨ha, mulIdentity_1068 σA hqEnd_9 hqEnd_11 n ha b c f₀ f₁ f₂ f₃ f₄ f₅ e₀ e₁ e₂ e₃ e₄ e₅⟩
end HQEnd
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/AddMonoidEnd.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace HQField
open NumberField NumberField.InfinitePlace HQEnd
noncomputable section
open scoped Classical
variable (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
def hqGrp_45 (S : Finset (Ideal (𝓞 K))) : Subgroup Mˣ :=
  ⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) ∉ S), hqGrp_20 M Q 0
def hqGrp_41 : Subgroup Mˣ := (Units.map (algebraMap (𝓞 M) M : 𝓞 M →* M)).range
def equivPerm_15 (σ : Gal(M/K)) : Equiv.Perm (InfinitePlace M) := MulAction.toPerm σ⁻¹
def unitsInProof (σ : Gal(M/K)) : Mˣ →* Mˣ := Units.map (σ : M →* M)
end
noncomputable def hqEnd_3 {G : Type*} [CommGroup G] (φ : G →* G) (H : Subgroup G)
    (h : ∀ x ∈ H, φ x ∈ H) : AddMonoid.End (Additive H) :=
  hqEnd_5 ((φ.comp H.subtype).codRestrict H fun x => h x x.2)
noncomputable def hqEnd_7 {G : Type*} [CommGroup G] (φ : G →* G) (H N : Subgroup G)
    (hH : ∀ x ∈ H, φ x ∈ H) (hN : ∀ x ∈ N, φ x ∈ N) :
    AddMonoid.End (Additive (H ⧸ N.subgroupOf H)) :=
  hqEnd_5 (QuotientGroup.map (N.subgroupOf H) (N.subgroupOf H)
    ((φ.comp H.subtype).codRestrict H fun x => hH x x.2) (by
      intro x hx
      rw [Subgroup.mem_comap, Subgroup.mem_subgroupOf]
      exact hN _ hx))
def hqEnd_4 {A : Type*} [AddCommGroup A] (φ : AddMonoid.End A) (H : AddSubgroup A)
    (h : ∀ x ∈ H, φ x ∈ H) : AddMonoid.End H :=
  (φ.comp H.subtype).codRestrict H fun x => h x x.2
def hqAdd_24 (X : Type*) [Fintype X] : AddSubgroup (X → ℤ) :=
  (AddMonoidHom.mk' (fun f : X → ℤ => ∑ x, f x) fun f g => by
    simp [Finset.sum_add_distrib]).ker
def hqEnd_2 {X : Type*} (π : Equiv.Perm X) : AddMonoid.End (X → ℤ) where
  toFun f := f ∘ π
  map_zero' := rfl
  map_add' _ _ := rfl
end HQField
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/ArtinReciprocity/EmbeddingOfIsRealPos3.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace HQField
open NumberField NumberField.InfinitePlace
open scoped ComplexOrder
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
private theorem prodPos_2 {α : Type} [DecidableEq α] (g : α → α) (f : α → ℂ)
    (hg : ∀ a, g (g a) = a) (hfix : ∀ a, g a ≠ a) (hf : ∀ a, f (g a) = star (f a))
    (hNeInProof : ∀ a, f a ≠ 0) :
    ∀ (n : ℕ) (s : Finset α), s.card = n → (∀ a ∈ s, g a ∈ s) → 0 < ∏ a ∈ s, f a := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hs hclImpl
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  have hga : g a ∈ s.erase a := Finset.mem_erase.2 ⟨hfix a, hclImpl a ha⟩
  have hc1 := Finset.card_erase_of_mem ha
  have hc2Impl := Finset.card_erase_of_mem hga
  have hpos : 0 < s.card := Finset.card_pos.2 ⟨a, ha⟩
  have htcl : ∀ b ∈ (s.erase a).erase (g a), g b ∈ (s.erase a).erase (g a) := by
    intro b hb
    simp only [Finset.mem_erase] at hb ⊢
    obtain ⟨hb1, hb2, coeffInProof_53⟩ := hb
    refine ⟨?_, ?_, hclImpl b coeffInProof_53⟩
    · intro h
      apply hb2
      have := congrArg g h
      rwa [hg, hg] at this
    · intro h
      apply hb1
      rw [← h, hg]
  rw [← Finset.mul_prod_erase s f ha, ← Finset.mul_prod_erase _ f hga, ← mul_assoc]
  apply mul_pos
  · rw [hf a, ← starRingEnd_apply, Complex.mul_conj]
    exact Complex.zero_lt_real.2 (Complex.normSq_pos.2 (hNeInProof a))
  · exact ih _ (by omega) _ rfl htcl
theorem embeddingOfIsRealPos_4 (x : M) (hx : x ≠ 0) (v : {v : InfinitePlace K // v.IsReal})
    (hvImpl : v ∈ infinitePlaceIsReal_2 K M) : 0 < embedding_of_isReal v.2 (Algebra.norm K x) := by
  classical
  obtain ⟨φ, τ, hφ, hτ⟩ := DeductionImpl.IicPrimeCardCondition.algebraMapEqEmbedding (L := M) v
  have hτ1 : τ ≠ 1 := (DeductionImpl.ArtinReciprocity.NumberFieldFinrankCondition_12.iffInfinitePlaceComap v φ τ hφ hτ).1 hvImpl
  have hinv : ∀ σ : Gal(M/K), τ * (τ * σ) = σ := by
    intro σ
    ext y
    apply φ.injective
    simp only [AlgEquiv.mul_apply, hτ.eq, star_star]
  have hfix : ∀ σ : Gal(M/K), τ * σ ≠ σ := fun σ h => hτ1 (mul_eq_right.1 h)
  have hf : ∀ σ : Gal(M/K), φ ((τ * σ) x) = star (φ (σ x)) := fun σ => by
    rw [AlgEquiv.mul_apply, hτ.eq]
  have hNeInProof : ∀ σ : Gal(M/K), φ (σ x) ≠ 0 := fun σ =>
    (map_ne_zero φ).2 ((map_ne_zero σ).2 hx)
  have hP := prodPos_2 (fun σ : Gal(M/K) => τ * σ) (fun σ => φ (σ x)) hinv hfix hf
    hNeInProof _ Finset.univ rfl (fun a _ => Finset.mem_univ _)
  have heq : ((embedding_of_isReal v.2 (Algebra.norm K x) : ℝ) : ℂ) = ∏ σ : Gal(M/K), φ (σ x) := by
    rw [embedding_of_isReal_apply, ← hφ, RingHom.comp_apply, Algebra.norm_eq_prod_automorphisms,
      map_prod]
  rw [← heq] at hP
  exact Complex.zero_lt_real.1 hP
end HQField
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/UnitsMemSubgroup.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace HQField
open NumberField NumberField.InfinitePlace HQEnd
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
private theorem subgroupIffMul_2 (F : Type) [Field F] [NumberField F] (p : Ideal (𝓞 F))
    [p.IsPrime] (a : Fˣ) :
    a ∈ hqGrp_20 F p 0 ↔ ∃ x y : 𝓞 F, x ∉ p ∧ y ∉ p ∧ (a : F) * (y : F) = (x : F) := by
  rw [powIff]
  simp
private theorem galRestrictIdentity (σ : Gal(M/K)) (y : 𝓞 M) :
    ((galRestrict (𝓞 K) K M (𝓞 M) σ y : 𝓞 M) : M) = σ (y : M) :=
  algebraMap_galRestrict_apply (𝓞 K) σ y
private theorem comapEqUnder (σ : Gal(M/K)) (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) :
    (Q.comap (galRestrict (𝓞 K) K M (𝓞 M) σ)).IsMaximal ∧
      (Q.comap (galRestrict (𝓞 K) K M (𝓞 M) σ)).under (𝓞 K) = Q.under (𝓞 K) := by
  refine ⟨Ideal.comap_isMaximal_of_surjective _ (galRestrict (𝓞 K) K M (𝓞 M) σ).surjective, ?_⟩
  ext c
  simp [Ideal.under, Ideal.mem_comap]
theorem unitsGalRestrictMem (σ : Gal(M/K)) : ∀ x ∈ hqGrp_41 M, unitsInProof K M σ x ∈ hqGrp_41 M := by
  rintro x ⟨u, rfl⟩
  refine ⟨Units.map ((galRestrict (𝓞 K) K M (𝓞 M) σ : 𝓞 M ≃ₐ[𝓞 K] 𝓞 M) : 𝓞 M →* 𝓞 M) u, ?_⟩
  ext
  simp [unitsInProof, galRestrictIdentity]
theorem subgroupMemIInfMem (S : Finset (Ideal (𝓞 K))) (σ : Gal(M/K)) :
    ∀ x ∈ hqGrp_45 K M S, unitsInProof K M σ x ∈ hqGrp_45 K M S := by
  intro x hx
  simp only [hqGrp_45, Subgroup.mem_iInf] at hx ⊢
  rintro Q ⟨isMaximalInProof_12, hAddLeS⟩
  obtain ⟨h1, h2⟩ := comapEqUnder σ Q isMaximalInProof_12
  have hx' := hx _ ⟨h1, h2 ▸ hAddLeS⟩
  have := isMaximalInProof_12.isPrime
  have := h1.isPrime
  rw [subgroupIffMul_2] at hx' ⊢
  obtain ⟨a, b, ha, hb, hab⟩ := hx'
  refine ⟨galRestrict (𝓞 K) K M (𝓞 M) σ a, galRestrict (𝓞 K) K M (𝓞 M) σ b, ha, hb, ?_⟩
  rw [galRestrictIdentity, galRestrictIdentity, ← hab]
  simp [unitsInProof]
theorem subgroupMemIInfLe (S : Finset (Ideal (𝓞 K))) : hqGrp_41 M ≤ hqGrp_45 K M S := by
  rintro x ⟨u, rfl⟩
  simp only [hqGrp_45, Subgroup.mem_iInf]
  rintro Q ⟨isMaximalInProof_12, -⟩
  have := isMaximalInProof_12.isPrime
  rw [subgroupIffMul_2]
  refine ⟨u, 1, fun h => isMaximalInProof_12.ne_top (Ideal.eq_top_of_isUnit_mem _ h u.isUnit),
    fun h => isMaximalInProof_12.ne_top ((Ideal.eq_top_iff_one _).2 h), ?_⟩
  simp
private theorem ringOfIntegersNotMemQ (q : Ideal (𝓞 K)) (Q₀ : Ideal (𝓞 M)) (inrInProof_38 : Q₀.IsMaximal)
    (underInProof : Q₀.under (𝓞 K) = q) (c : 𝓞 M)
    (hc : ∀ σ : Gal(M/K), c ∉ Q₀.comap (galRestrict (𝓞 K) K M (𝓞 M) σ)) :
    RingOfIntegers.norm K c ∉ q := by
  intro hn
  have := inrInProof_38.isPrime
  have hmem : algebraMap (𝓞 K) (𝓞 M) (RingOfIntegers.norm K c) ∈ Q₀ := by
    rw [← underInProof] at hn
    exact hn
  have heq : algebraMap (𝓞 K) (𝓞 M) (RingOfIntegers.norm K c) =
      ∏ σ : Gal(M/K), galRestrict (𝓞 K) K M (𝓞 M) σ c := by
    apply RingOfIntegers.coe_injective
    refine (RingOfIntegers.coe_algebraMap_norm K c).trans ?_
    rw [Algebra.norm_eq_prod_automorphisms]
    change _ = algebraMap (𝓞 M) M (∏ σ : Gal(M/K), galRestrict (𝓞 K) K M (𝓞 M) σ c)
    rw [map_prod]
    exact Finset.prod_congr rfl fun σ _ => (galRestrictIdentity σ c).symm
  rw [heq] at hmem
  obtain ⟨σ, -, hσ⟩ := Ideal.IsPrime.prod_mem_iff.mp hmem
  exact hc σ hσ
theorem unitsMemSubgroup_2 (S : Finset (Ideal (𝓞 K))) (x : Mˣ) (hx : x ∈ hqGrp_45 K M S) :
    Units.map (Algebra.norm K : M →* K) x ∈ subgroupInProof_31 K S := by
  simp only [hqGrp_45, Subgroup.mem_iInf] at hx
  simp only [subgroupInProof_31, Subgroup.mem_iInf]
  rintro q ⟨hqm, hqS⟩
  have := hqm.isPrime
  rw [subgroupIffMul_2]
  have hkerImpl : RingHom.ker (algebraMap (𝓞 K) (𝓞 M)) ≤ q := by
    rw [(RingHom.injective_iff_ker_eq_bot (algebraMap (𝓞 K) (𝓞 M))).mp
      (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 M))]
    exact bot_le
  obtain ⟨Q₀, hIdealExistsMaximalIdealLiesOverOf, underInProof⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral q hkerImpl
  change Q₀.under (𝓞 K) = q at underInProof
  set f : Gal(M/K) → Ideal (𝓞 M) := fun σ => Q₀.comap (galRestrict (𝓞 K) K M (𝓞 M) σ) with hf
  have hfm : ∀ σ, (f σ).IsMaximal := fun σ => (comapEqUnder σ Q₀ hIdealExistsMaximalIdealLiesOverOf).1
  have hxf : ∀ σ, ∃ u v : 𝓞 M, u ∉ f σ ∧ v ∉ f σ ∧ (x : M) * (v : M) = (u : M) := by
    intro σ
    have := (hfm σ).isPrime
    have h := hx (f σ) ⟨hfm σ, by rw [(comapEqUnder σ Q₀ hIdealExistsMaximalIdealLiesOverOf).2, underInProof]; exact hqS⟩
    rwa [subgroupIffMul_2] at h
  let I : Ideal (𝓞 M) :=
    { carrier := {b | ∃ c : 𝓞 M, (b : M) * (x : M) = (c : M)}
      add_mem' := by
        rintro b₁ b₂ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
        exact ⟨c₁ + c₂, by push_cast; rw [add_mul, h₁, h₂]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c b ⟨c₁, h₁⟩
        exact ⟨c * c₁, by simp only [smul_eq_mul]; push_cast; rw [mul_assoc, h₁]⟩ }
  have hnot : ¬ ((I : Set (𝓞 M)) ⊆ ⋃ σ ∈ (↑(Finset.univ : Finset Gal(M/K)) : Set Gal(M/K)), f σ) := by
    rw [Ideal.subset_union_prime 1 1 (fun σ _ _ _ => (hfm σ).isPrime)]
    rintro ⟨σ, -, hσ⟩
    obtain ⟨u, v, -, hvImpl, huv⟩ := hxf σ
    exact hvImpl (hσ ⟨u, by rw [mul_comm]; exact huv⟩)
  rw [Set.not_subset] at hnot
  obtain ⟨b, ⟨a, hab⟩, hb⟩ := hnot
  simp only [Finset.coe_univ, Set.mem_univ, Set.iUnion_true, Set.mem_iUnion, SetLike.mem_coe,
    not_exists] at hb
  have ha : ∀ σ, a ∉ f σ := by
    intro σ hIndexEqResolveLeft
    have := (hfm σ).isPrime
    obtain ⟨u, v, hu, hvImpl, huv⟩ := hxf σ
    have hbu : b * u = a * v := by
      have e : ((b * u : 𝓞 M) : M) = ((a * v : 𝓞 M) : M) := by
        change algebraMap (𝓞 M) M (b * u) = algebraMap (𝓞 M) M (a * v)
        rw [map_mul, map_mul]
        linear_combination (-(b : M)) * huv + (v : M) * hab
      exact RingOfIntegers.coe_injective e
    have : b * u ∈ f σ := hbu ▸ Ideal.mul_mem_right _ _ hIndexEqResolveLeft
    rcases (hfm σ).isPrime.mem_or_mem this with h | h
    · exact hb σ h
    · exact hu h
  refine ⟨RingOfIntegers.norm K a, RingOfIntegers.norm K b, ringOfIntegersNotMemQ q Q₀ hIdealExistsMaximalIdealLiesOverOf underInProof a ha,
    ringOfIntegersNotMemQ q Q₀ hIdealExistsMaximalIdealLiesOverOf underInProof b hb, ?_⟩
  simp only [Units.coe_map, MonoidHom.coe_coe, RingOfIntegers.coe_norm]
  rw [← map_mul, mul_comm, hab]
theorem unitsMemSubgroup (S : Finset (Ideal (𝓞 K))) (k : Ideal (𝓞 K) → ℕ) (x : Mˣ) :
    Units.map (Algebra.norm K : M →* K) x ∈ subgroupInProof_39 K M S k := by
  refine Subgroup.mem_inf.2 ⟨Subgroup.subset_closure fun v hvImpl => ?_, ?_⟩
  · simpa using embeddingOfIsRealPos_4 (x : M) x.ne_zero v hvImpl
  · simp only [Subgroup.mem_iInf]
    intro p _
    exact Subgroup.mem_sup_right ⟨x, rfl⟩
end HQField
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/OneIdentity.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace HQEnd
variable {A : Type*} [AddCommGroup A]
private theorem cardIdentity_204 {B : Type*} [AddCommGroup B] [Finite B] (K R : AddSubgroup B)
    (h : R ≤ K) : Nat.card (K ⧸ R.addSubgroupOf K) * Nat.card R = Nat.card K := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (R.addSubgroupOf K)]
  rw [Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe h).toEquiv]
private theorem cardIdentity_172 {B : Type*} [AddCommGroup B] [Finite B] (f : AddMonoid.End B) :
    Nat.card f.ker * Nat.card f.range = Nat.card B := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv, mul_comm]
theorem cardIdentity_192 [Finite A] (σ : AddMonoid.End A) (n : ℕ) (hσ : σ ^ n = 1) :
    Nat.card (submoduleField σ n) = Nat.card (kerObj σ n) := by
  have h1 := cardIdentity_204 (1 - σ).ker (hqEnd σ n).range (rangeLeKer σ n hσ)
  have h2 := cardIdentity_204 (hqEnd σ n).ker (1 - σ).range (rangeLeKer_2 σ n hσ)
  have h3 := cardIdentity_172 (1 - σ)
  have h4 := cardIdentity_172 (hqEnd σ n)
  have p1 : 0 < Nat.card (1 - σ).range := Nat.card_pos
  have p2 : 0 < Nat.card (hqEnd σ n).range := Nat.card_pos
  change Nat.card ((1 - σ).ker ⧸ (hqEnd σ n).range.addSubgroupOf (1 - σ).ker) =
    Nat.card ((hqEnd σ n).ker ⧸ (1 - σ).range.addSubgroupOf (hqEnd σ n).ker)
  have key : Nat.card ((1 - σ).ker ⧸ (hqEnd σ n).range.addSubgroupOf (1 - σ).ker) *
      (Nat.card (hqEnd σ n).range * Nat.card (1 - σ).range) =
      Nat.card ((hqEnd σ n).ker ⧸ (1 - σ).range.addSubgroupOf (hqEnd σ n).ker) *
      (Nat.card (hqEnd σ n).range * Nat.card (1 - σ).range) := by
    calc _ = Nat.card A := by rw [← mul_assoc, h1, h3]
      _ = _ := by rw [← h4, ← h2]; ring
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos p2 p1) key
theorem oneIdentity_73 [Finite A] (σ : AddMonoid.End A) (n : ℕ) (hσ : σ ^ n = 1) :
    hqField σ n ∧ hqCardSub σ n = 1 := by
  have pairIdentity : Finite (submoduleField σ n) :=
    inferInstanceAs (Finite ((1 - σ).ker ⧸ (hqEnd σ n).range.addSubgroupOf (1 - σ).ker))
  have f1 : Finite (kerObj σ n) :=
    inferInstanceAs (Finite ((hqEnd σ n).ker ⧸ (1 - σ).range.addSubgroupOf (hqEnd σ n).ker))
  refine ⟨⟨pairIdentity, f1⟩, ?_⟩
  have p : 0 < Nat.card (submoduleField σ n) :=
    haveI : Nonempty (submoduleField σ n) := ⟨0⟩
    Nat.card_pos
  unfold hqCardSub
  rw [← cardIdentity_192 σ n hσ]
  have : (Nat.card (submoduleField σ n) : ℚ) ≠ 0 := by exact_mod_cast p.ne'
  exact div_self this
end HQEnd
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/IffComapAddMonoid.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace HQEnd
variable {A : Type*} [AddCommGroup A]
private lemma cardIff_8 (G : Type*) [AddCommGroup G] :
    Nat.card G = 0 ↔ ¬ Finite G := by
  constructor
  · intro h hG
    have := Nat.card_pos (α := G)
    omega
  · intro h
    have := not_finite_iff_infinite.mp h
    exact Nat.card_eq_zero_of_infinite
theorem iffComapAddMonoid (σ : AddMonoid.End A) (n : ℕ) (hσ : σ ^ n = 1) (H : AddSubgroup A)
    [H.FiniteIndex] (hqEnd_10 : AddMonoid.End H) (quotientAddGroup : ∀ h : H, (hqEnd_10 h : A) = σ h) :
    (hqField hqEnd_10 n ↔ hqField σ n) ∧ hqCardSub hqEnd_10 n = hqCardSub σ n := by
  have hle : H ≤ H.comap σ := by
    intro x hx
    have := (hqEnd_10 ⟨x, hx⟩).2
    rw [quotientAddGroup] at this
    exact this
  let hqEnd_12 : AddMonoid.End (A ⧸ H) := QuotientAddGroup.map H H σ hle
  have hQuotientAddGroupIdentity : ∀ a : A, hqEnd_12 (QuotientAddGroup.mk a) = QuotientAddGroup.mk (σ a) := fun a => rfl
  have hSemiconjQuotientAddGroup : Function.Semiconj (QuotientAddGroup.mk : A → A ⧸ H) σ hqEnd_12 :=
    fun a => (hQuotientAddGroupIdentity a).symm
  have hSemiconjSubtype : Function.Semiconj (Subtype.val : H → A) hqEnd_10 σ := fun h => quotientAddGroup h
  have hQ : hqEnd_12 ^ n = 1 := by
    ext x
    induction x using QuotientAddGroup.induction_on with
    | H a =>
      show (⇑(hqEnd_12 ^ n)) (QuotientAddGroup.mk a) = QuotientAddGroup.mk a
      rw [AddMonoid.End.coe_pow, ← (hSemiconjQuotientAddGroup.iterate_right n) a, ← AddMonoid.End.coe_pow, hσ]
      rfl
  have hHn : hqEnd_10 ^ n = 1 := by
    ext h
    show ((⇑(hqEnd_10 ^ n)) h : A) = h
    rw [AddMonoid.End.coe_pow, (hSemiconjSubtype.iterate_right n) h, ← AddMonoid.End.coe_pow, hσ]
    rfl
  have hexact : Function.Exact H.subtype (QuotientAddGroup.mk' H) := by
    intro y
    simp [QuotientAddGroup.eq_zero_iff]
  have hinj : Function.Injective H.subtype := Subtype.val_injective
  have hsurj : Function.Surjective (QuotientAddGroup.mk' H) := QuotientAddGroup.mk'_surjective H
  have hfσ : ∀ a : H, H.subtype (hqEnd_10 a) = σ (H.subtype a) := fun a => quotientAddGroup a
  have finiteIndexInProof_21 : ∀ b : A, QuotientAddGroup.mk' H (σ b) = hqEnd_12 (QuotientAddGroup.mk' H b) := fun b => rfl
  obtain ⟨hFiniteOfEncardLeCoeIdentity, hQq⟩ := oneIdentity_73 hqEnd_12 n hQ
  obtain ⟨hAevalGtElim, hQ1Impl⟩ := hFiniteOfEncardLeCoeIdentity
  obtain ⟨f₀, f₁, f₂, f₃, f₄, f₅, e₀, e₁, e₂, e₃, e₄, e₅⟩ :=
    existsSubmoduleFieldExact hqEnd_10 σ hqEnd_12 n H.subtype (QuotientAddGroup.mk' H) hinj hsurj hexact hfσ finiteIndexInProof_21 hHn hσ hQ
  have ex := mulIdentity_185 hqEnd_10 σ hqEnd_12 n H.subtype (QuotientAddGroup.mk' H) hinj hsurj hexact hfσ finiteIndexInProof_21
    hHn hσ hQ
  have i0 : Finite (submoduleField hqEnd_10 n) ↔ Finite (submoduleField σ n) := by
    constructor
    · intro h
      exact rangeOfSurjective f₀ f₁ e₀
    · intro h
      exact rangeOfSurjective f₅ f₀ e₅
  have i1Impl : Finite (kerObj hqEnd_10 n) ↔ Finite (kerObj σ n) := by
    constructor
    · intro h
      exact rangeOfSurjective f₃ f₄ e₃
    · intro h
      exact rangeOfSurjective f₂ f₃ e₂
  have iff : hqField hqEnd_10 n ↔ hqField σ n := by
    unfold hqField
    rw [i0, i1Impl]
  refine ⟨iff, ?_⟩
  by_cases hfin : hqField hqEnd_10 n
  · obtain ⟨_, heq⟩ := ex.1 hfin ⟨hAevalGtElim, hQ1Impl⟩
    rw [heq, hQq, mul_one]
  · have hfin' : ¬ hqField σ n := fun h => hfin (iff.mpr h)
    unfold hqField at hfin hfin'
    unfold hqCardSub
    by_cases h0 : Finite (submoduleField hqEnd_10 n)
    · have h1 : ¬ Finite (kerObj hqEnd_10 n) := fun h => hfin ⟨h0, h⟩
      have h1Impl : ¬ Finite (kerObj σ n) := fun h => h1 (i1Impl.mpr h)
      rw [(cardIff_8 _).mpr h1, (cardIff_8 _).mpr h1Impl]
      simp
    · have h0Impl : ¬ Finite (submoduleField σ n) := fun h => h0 (i0.mpr h)
      rw [(cardIff_8 _).mpr h0, (cardIff_8 _).mpr h0Impl]
      simp
end HQEnd
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/SubmoduleFieldEquiv.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace HQEnd
variable {A : Type*} [AddCommGroup A]
private theorem addSubgroupOfEquiv {Q : Type*} [AddCommGroup Q] (K R : AddSubgroup A)
    (φ : K →+ Q) (hs : Function.Surjective φ) (hk : ∀ x : K, φ x = 0 ↔ (x : A) ∈ R) :
    Nonempty ((K ⧸ R.addSubgroupOf K) ≃+ Q) := by
  have h : R.addSubgroupOf K = φ.ker := by
    ext x
    rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_ker, hk]
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq h).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hs)⟩
private theorem powIdentity_446 {B : Type*} [AddCommGroup B] (σA : AddMonoid.End A)
    (hqEnd_9 : AddMonoid.End B) (e : A →+ B) (he : ∀ a, e (σA a) = hqEnd_9 (e a)) (i : ℕ) (a : A) :
    e ((σA ^ i) a) = (hqEnd_9 ^ i) (e a) := by
  induction i generalizing a with
  | zero => simp only [pow_zero, AddMonoid.End.one_apply]
  | succ i ih =>
    rw [pow_succ, pow_succ]
    change e ((σA ^ i) (σA a)) = (hqEnd_9 ^ i) (hqEnd_9 (e a))
    rw [ih, he]
private theorem rangeIdentity_192 {C : Type*} [AddCommGroup C] (τ : AddMonoid.End C) (n : ℕ) (c : C) :
    hqEnd τ n c = ∑ i ∈ Finset.range n, (τ ^ i) c :=
  AddMonoidHom.finsetSum_apply _ _ _
private theorem rangeIdentityMapSumEq {B : Type*} [AddCommGroup B] (σA : AddMonoid.End A)
    (hqEnd_9 : AddMonoid.End B) (e : A →+ B) (he : ∀ a, e (σA a) = hqEnd_9 (e a)) (n : ℕ) (a : A) :
    e (hqEnd σA n a) = hqEnd hqEnd_9 n (e a) := by
  rw [rangeIdentity_192, rangeIdentity_192, map_sum]
  exact Finset.sum_congr rfl fun i _ => powIdentity_446 σA hqEnd_9 e he i a
private theorem subIdentity_272 {B : Type*} [AddCommGroup B] (σA : AddMonoid.End A)
    (hqEnd_9 : AddMonoid.End B) (e : A →+ B) (he : ∀ a, e (σA a) = hqEnd_9 (e a)) (a : A) :
    e ((1 - σA) a) = (1 - hqEnd_9) (e a) := by
  change e (a - σA a) = e a - hqEnd_9 (e a)
  rw [map_sub, he]
private theorem kerEquiv {B : Type*} [AddCommGroup B] (f g : AddMonoid.End A)
    (f' g' : AddMonoid.End B) (e : A ≃+ B) (hf : ∀ a, e (f a) = f' (e a))
    (hg : ∀ a, e (g a) = g' (e a)) :
    Nonempty ((f.ker ⧸ g.range.addSubgroupOf f.ker) ≃+
      (f'.ker ⧸ g'.range.addSubgroupOf f'.ker)) := by
  have hmem : ∀ x : f.ker, e x ∈ f'.ker := fun x => by
    show f' (e x) = 0
    rw [← hf, show f x = 0 from x.2, map_zero]
  let ψ : f.ker →+ f'.ker :=
    AddMonoidHom.codRestrict ((e : A →+ B).comp f.ker.subtype) f'.ker hmem
  refine addSubgroupOfEquiv f.ker g.range ((QuotientAddGroup.mk' _).comp ψ) ?_ ?_
  · intro q
    induction q using QuotientAddGroup.induction_on with
    | H y =>
      have hy : e.symm y ∈ f.ker := by
        show f (e.symm y) = 0
        apply e.injective
        rw [hf, e.apply_symm_apply, map_zero]
        exact y.2
      exact ⟨⟨e.symm y, hy⟩,
        congrArg (QuotientAddGroup.mk' _) (Subtype.ext (e.apply_symm_apply (y : B)))⟩
  · intro x
    change (QuotientAddGroup.mk (ψ x) : f'.ker ⧸ g'.range.addSubgroupOf f'.ker) = 0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    change (∃ b, g' b = e x) ↔ ∃ a, g a = (x : A)
    constructor
    · rintro ⟨b, hb⟩
      exact ⟨e.symm b, e.injective (by rw [hg, e.apply_symm_apply, hb])⟩
    · rintro ⟨a, ha⟩
      exact ⟨e a, by rw [← hg, ha]⟩
private theorem kerEquiv_3 {B : Type*} [AddCommGroup B] (f1 g1 : AddMonoid.End A)
    (f2 g2 : AddMonoid.End B) (f g : AddMonoid.End (A × B)) (hf : ∀ x, f x = (f1 x.1, f2 x.2))
    (hg : ∀ x, g x = (g1 x.1, g2 x.2)) :
    Nonempty ((f.ker ⧸ g.range.addSubgroupOf f.ker) ≃+
      (f1.ker ⧸ g1.range.addSubgroupOf f1.ker) × (f2.ker ⧸ g2.range.addSubgroupOf f2.ker)) := by
  have h1 : ∀ x : f.ker, (x : A × B).1 ∈ f1.ker := fun x => by
    show f1 (x : A × B).1 = 0
    exact congrArg Prod.fst ((hf x).symm.trans (show f x = 0 from x.2))
  have h2 : ∀ x : f.ker, (x : A × B).2 ∈ f2.ker := fun x => by
    show f2 (x : A × B).2 = 0
    exact congrArg Prod.snd ((hf x).symm.trans (show f x = 0 from x.2))
  let natAddIdentity : f.ker →+ f1.ker :=
    AddMonoidHom.codRestrict ((AddMonoidHom.fst A B).comp f.ker.subtype) f1.ker h1
  let natAddIdentity_2 : f.ker →+ f2.ker :=
    AddMonoidHom.codRestrict ((AddMonoidHom.snd A B).comp f.ker.subtype) f2.ker h2
  refine addSubgroupOfEquiv f.ker g.range
    (((QuotientAddGroup.mk' _).comp natAddIdentity).prod ((QuotientAddGroup.mk' _).comp natAddIdentity_2)) ?_ ?_
  · rintro ⟨q1Impl, q2Impl⟩
    induction q1Impl using QuotientAddGroup.induction_on with
    | H y1Impl =>
      induction q2Impl using QuotientAddGroup.induction_on with
      | H y2 =>
        have hy : ((y1Impl : A), (y2 : B)) ∈ f.ker := by
          show f ((y1Impl : A), (y2 : B)) = 0
          rw [hf]
          exact Prod.ext (show f1 y1Impl = 0 from y1Impl.2) (show f2 y2 = 0 from y2.2)
        exact ⟨⟨_, hy⟩, rfl⟩
  · intro x
    change ((QuotientAddGroup.mk (natAddIdentity x) : f1.ker ⧸ g1.range.addSubgroupOf f1.ker),
      (QuotientAddGroup.mk (natAddIdentity_2 x) : f2.ker ⧸ g2.range.addSubgroupOf f2.ker)) = 0 ↔ _
    rw [Prod.mk_eq_zero, QuotientAddGroup.eq_zero_iff, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_addSubgroupOf]
    change ((∃ a, g1 a = (x : A × B).1) ∧ ∃ b, g2 b = (x : A × B).2) ↔
      ∃ c, g c = (x : A × B)
    constructor
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      exact ⟨(a, b), by rw [hg]; exact Prod.ext ha hb⟩
    · rintro ⟨⟨a, b⟩, h⟩
      rw [hg] at h
      exact ⟨⟨a, congrArg Prod.fst h⟩, ⟨b, congrArg Prod.snd h⟩⟩
theorem submoduleFieldEquiv_2 {B : Type*} [AddCommGroup B] (σA : AddMonoid.End A) (hqEnd_9 : AddMonoid.End B)
    (σ : AddMonoid.End (A × B)) (hσ : ∀ x, σ x = (σA x.1, hqEnd_9 x.2)) (n : ℕ) :
    Nonempty (submoduleField σ n ≃+ submoduleField σA n × submoduleField hqEnd_9 n) ∧ Nonempty (kerObj σ n ≃+ kerObj σA n × kerObj hqEnd_9 n) := by
  have h1 : ∀ x, (AddMonoidHom.fst A B) (σ x) = σA ((AddMonoidHom.fst A B) x) :=
    fun x => congrArg Prod.fst (hσ x)
  have h2 : ∀ x, (AddMonoidHom.snd A B) (σ x) = hqEnd_9 ((AddMonoidHom.snd A B) x) :=
    fun x => congrArg Prod.snd (hσ x)
  have hN : ∀ x, hqEnd σ n x = (hqEnd σA n x.1, hqEnd hqEnd_9 n x.2) := fun x =>
    Prod.ext (rangeIdentityMapSumEq σ σA (AddMonoidHom.fst A B) h1 n x)
      (rangeIdentityMapSumEq σ hqEnd_9 (AddMonoidHom.snd A B) h2 n x)
  have hS : ∀ x, (1 - σ) x = ((1 - σA) x.1, (1 - hqEnd_9) x.2) := fun x =>
    Prod.ext (subIdentity_272 σ σA (AddMonoidHom.fst A B) h1 x)
      (subIdentity_272 σ hqEnd_9 (AddMonoidHom.snd A B) h2 x)
  exact ⟨kerEquiv_3 (1 - σA) (hqEnd σA n) (1 - hqEnd_9) (hqEnd hqEnd_9 n) (1 - σ) (hqEnd σ n) hS hN,
    kerEquiv_3 (hqEnd σA n) (1 - σA) (hqEnd hqEnd_9 n) (1 - hqEnd_9) (hqEnd σ n) (1 - σ) hN hS⟩
theorem submoduleFieldEquiv {B : Type*} [AddCommGroup B] (σA : AddMonoid.End A) (hqEnd_9 : AddMonoid.End B)
    (n : ℕ) (e : A ≃+ B) (he : ∀ a, e (σA a) = hqEnd_9 (e a)) :
    Nonempty (submoduleField σA n ≃+ submoduleField hqEnd_9 n) ∧ Nonempty (kerObj σA n ≃+ kerObj hqEnd_9 n) := by
  have hN : ∀ a, e (hqEnd σA n a) = hqEnd hqEnd_9 n (e a) :=
    rangeIdentityMapSumEq σA hqEnd_9 e.toAddMonoidHom he n
  have hS : ∀ a, e ((1 - σA) a) = (1 - hqEnd_9) (e a) :=
    subIdentity_272 σA hqEnd_9 e.toAddMonoidHom he
  exact ⟨kerEquiv (1 - σA) (hqEnd σA n) (1 - hqEnd_9) (hqEnd hqEnd_9 n) e hS hN,
    kerEquiv (hqEnd σA n) (1 - σA) (hqEnd hqEnd_9 n) (1 - hqEnd_9) e hN hS⟩
end HQEnd
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/ProdIdentity.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace HQField
open NumberField NumberField.InfinitePlace HQEnd
private theorem kerEquiv_2 {ι : Type*} {A : ι → Type*} [∀ i, AddCommGroup (A i)]
    (α β : ∀ i, A i →+ A i) (α' β' : (∀ i, A i) →+ (∀ i, A i))
    (hα : ∀ f i, α' f i = α i (f i)) (hβ : ∀ f i, β' f i = β i (f i)) :
    Nonempty ((α'.ker ⧸ β'.range.addSubgroupOf α'.ker) ≃+
      ∀ i, ((α i).ker ⧸ (β i).range.addSubgroupOf (α i).ker)) := by
  classical
  let r : ∀ i, α'.ker →+ (α i).ker := fun i =>
    AddMonoidHom.mk' (fun x => ⟨x.1 i, by
      rw [AddMonoidHom.mem_ker, ← hα]; exact congrFun (AddMonoidHom.mem_ker.mp x.2) i⟩)
      (fun x y => rfl)
  let φ : α'.ker →+ ∀ i, ((α i).ker ⧸ (β i).range.addSubgroupOf (α i).ker) :=
    AddMonoidHom.pi (fun i => (QuotientAddGroup.mk' _).comp (r i))
  have hsurj : Function.Surjective φ := by
    intro q
    choose y hy using fun i => QuotientAddGroup.mk_surjective (q i)
    refine ⟨⟨fun i => (y i).1, ?_⟩, ?_⟩
    · rw [AddMonoidHom.mem_ker]
      funext i
      rw [hα]
      exact AddMonoidHom.mem_ker.mp (y i).2
    · funext i
      exact hy i
  have hkerImpl : φ.ker = β'.range.addSubgroupOf α'.ker := by
    ext x
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_range]
    constructor
    · intro h
      have hx : ∀ i, ∃ g, β i g = x.1 i := by
        intro i
        have h1 := congrFun h i
        change (QuotientAddGroup.mk (r i x) : (α i).ker ⧸ (β i).range.addSubgroupOf (α i).ker) = 0
          at h1
        rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf,
          AddMonoidHom.mem_range] at h1
        exact h1
      choose g hg using hx
      exact ⟨g, funext fun i => by rw [hβ, hg]⟩
    · rintro ⟨g, hg⟩
      funext i
      change (QuotientAddGroup.mk (r i x) : (α i).ker ⧸ (β i).range.addSubgroupOf (α i).ker) = 0
      rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_range]
      exact ⟨g i, by rw [← hβ, hg]; rfl⟩
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hkerImpl.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)⟩
theorem prodIdentity_75 {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, AddCommGroup (A i)]
    (σ : ∀ i, AddMonoid.End (A i)) (τ : AddMonoid.End (∀ i, A i)) (hτ : ∀ f i, τ f i = σ i (f i))
    (n : ℕ) (hfin : ∀ i, hqField (σ i) n) : hqField τ n ∧ hqCardSub τ n = ∏ i, hqCardSub (σ i) n := by
  classical
  have hpowImpl : ∀ (k : ℕ) (f : ∀ i, A i) (i : ι), (τ ^ k) f i = (σ i ^ k) (f i) := by
    intro k
    induction k with
    | zero => intro f i; rfl
    | succ k ih =>
      intro f i
      rw [pow_succ, pow_succ]
      show (τ ^ k) (τ f) i = (σ i ^ k) (σ i (f i))
      rw [ih, hτ]
  have hsum : ∀ (m : ℕ) (f : ∀ i, A i) (i : ι),
      (∑ k ∈ Finset.range m, τ ^ k) f i = (∑ k ∈ Finset.range m, σ i ^ k) (f i) := by
    intro m
    induction m with
    | zero => intro f i; rfl
    | succ m ih =>
      intro f i
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      change (∑ k ∈ Finset.range m, τ ^ k) f i + (τ ^ m) f i =
        (∑ k ∈ Finset.range m, σ i ^ k) (f i) + (σ i ^ m) (f i)
      rw [ih, hpowImpl]
  have hnorm : ∀ (f : ∀ i, A i) (i : ι), hqEnd τ n f i = hqEnd (σ i) n (f i) :=
    hsum n
  have hsub : ∀ (f : ∀ i, A i) (i : ι), (1 - τ) f i = (1 - σ i) (f i) := by
    intro f i
    change f i - τ f i = f i - σ i (f i)
    rw [hτ]
  obtain ⟨e0⟩ := kerEquiv_2 (fun i => (1 - σ i : AddMonoid.End (A i)))
    (fun i => hqEnd (σ i) n) (1 - τ : AddMonoid.End (∀ i, A i)) (hqEnd τ n) hsub hnorm
  obtain ⟨e1⟩ := kerEquiv_2 (fun i => hqEnd (σ i) n)
    (fun i => (1 - σ i : AddMonoid.End (A i))) (hqEnd τ n) (1 - τ : AddMonoid.End (∀ i, A i))
    hnorm hsub
  have e0Impl : submoduleField τ n ≃+ ∀ i, submoduleField (σ i) n := e0
  have e1' : kerObj τ n ≃+ ∀ i, kerObj (σ i) n := e1
  have : ∀ i, Finite (submoduleField (σ i) n) := fun i => (hfin i).1
  have : ∀ i, Finite (kerObj (σ i) n) := fun i => (hfin i).2
  refine ⟨⟨Finite.of_equiv _ e0Impl.symm.toEquiv, Finite.of_equiv _ e1'.symm.toEquiv⟩, ?_⟩
  unfold hqCardSub
  rw [Nat.card_congr e0Impl.toEquiv, Nat.card_congr e1'.toEquiv, Nat.card_pi, Nat.card_pi]
  push_cast
  rw [Finset.prod_div_distrib]
end HQField
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/PowEqSubmoduleField.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace HQEnd
variable {A : Type*} [AddCommGroup A]
private theorem mulIdentity_887 {M : Type*} [AddCommGroup M] (f g : AddMonoid.End M) (x : M) :
    (f * g) x = f (g x) := rfl
private theorem subIdentity_268 {M : Type*} [AddCommGroup M] (f g : AddMonoid.End M) (x : M) :
    (f - g) x = f x - g x := rfl
private theorem sumIdentity_638 {M : Type*} [AddCommGroup M] {ι : Type*} (s : Finset ι)
    (f : ι → AddMonoid.End M) (x : M) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  AddMonoidHom.finsetSum_apply f s x
private theorem shiftEqMonomial {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d : ℕ)
    (f : Fin d → B) (i : Fin d) :
    hqEnd_6 τ d f i = if h : i.val + 1 < d then f ⟨i.val + 1, h⟩ else τ (f ⟨0, Fin.pos i⟩) := rfl
private theorem powEqAdd_26 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d : ℕ) :
    ∀ (r : ℕ) (g : Fin d → B) (i : Fin d) (h : i.val + r < d),
      ((hqEnd_6 τ d) ^ r) g i = g ⟨i.val + r, h⟩ := by
  intro r
  induction r with
  | zero =>
    intro g i h
    rw [pow_zero, AddMonoid.End.one_apply]
    rfl
  | succ r ih =>
    intro g i h
    rw [pow_succ, mulIdentity_887, ih _ i (by omega), shiftEqMonomial,
      dif_pos (by (try simp only [Fin.val_mk]); omega)]
    exact congrArg g (Fin.ext (by (try simp only [Fin.val_mk]); omega))
private theorem powEqF_3 {M : Type*} [AddCommGroup M] (σ : AddMonoid.End M) (f : M)
    (hf : σ f = f) : ∀ j : ℕ, (σ ^ j) f = f := by
  intro j
  induction j with
  | zero => rw [pow_zero, AddMonoid.End.one_apply]
  | succ j ih => rw [pow_succ, mulIdentity_887, hf, ih]
private theorem powIdentity_1118 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d : ℕ)
    (g : Fin d → B) (i : Fin d) : ((hqEnd_6 τ d) ^ d) g i = τ (g i) := by
  have hi := i.isLt
  rw [show (hqEnd_6 τ d) ^ d = hqEnd_6 τ d ^ (d - 1 - i.val) * hqEnd_6 τ d * hqEnd_6 τ d ^ i.val by
    rw [← pow_succ, ← pow_add]; congr 1; omega]
  rw [mulIdentity_887, mulIdentity_887, powEqAdd_26 τ d _ _ i (by omega), shiftEqMonomial,
    dif_neg (by (try simp only [Fin.val_mk]); omega),
    powEqAdd_26 τ d _ g ⟨0, by omega⟩ (by (try simp only [Fin.val_mk]); omega)]
  exact congrArg (fun x => τ (g x)) (Fin.ext (by simp))
private theorem powIdentityEq {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d : ℕ)
    (hd : 0 < d) (f : Fin d → B) (hf : hqEnd_6 τ d f = f) :
    (∀ i, f i = f ⟨0, hd⟩) ∧ τ (f ⟨0, hd⟩) = f ⟨0, hd⟩ := by
  have hp := powEqF_3 (hqEnd_6 τ d) f hf
  refine ⟨fun i => ?_, ?_⟩
  · have h1 := powEqAdd_26 τ d i.val f ⟨0, hd⟩ (by simp)
    rw [hp] at h1
    rw [h1]
    exact congrArg f (Fin.ext (by simp))
  · have h2 := powIdentity_1118 τ d f ⟨0, hd⟩
    rw [hp] at h2
    exact h2.symm
private theorem powIdentity_1145 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d : ℕ) :
    ∀ (q : ℕ) (g : Fin d → B) (i : Fin d),
      (((hqEnd_6 τ d) ^ d) ^ q) g i = (τ ^ q) (g i) := by
  intro q
  induction q with
  | zero =>
    intro g i
    rw [pow_zero, pow_zero]
    rfl
  | succ q ih =>
    intro g i
    rw [pow_succ, pow_succ, mulIdentity_887, mulIdentity_887, ih, powIdentity_1118]
private theorem powEqOne_42 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d e : ℕ)
    (hτ : τ ^ e = 1) : hqEnd_6 τ d ^ (d * e) = 1 := by
  refine DFunLike.ext _ _ fun f => funext fun i => ?_
  rw [pow_mul, powIdentity_1145, hτ]
  rfl
private theorem mulEqRange_3 {M : Type*} [AddCommGroup M] (σ : AddMonoid.End M) (d : ℕ) :
    ∀ e : ℕ, hqEnd σ (d * e) =
      (∑ q ∈ Finset.range e, (σ ^ d) ^ q) * ∑ r ∈ Finset.range d, σ ^ r := by
  intro e
  induction e with
  | zero => simp [hqEnd]
  | succ e ih =>
    rw [Finset.sum_range_succ, add_mul, ← ih]
    unfold hqEnd
    rw [show d * (e + 1) = d * e + d by ring, Finset.sum_range_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [pow_add, pow_mul]
private theorem mulGeomSumSubSelfEq {M : Type*} [AddCommGroup M] (σ : AddMonoid.End M) (n : ℕ)
    (h : σ ^ n = 1) (f : M) : σ (hqEnd σ n f) = hqEnd σ n f := by
  have h1 := mul_geom_sum σ n
  rw [h, sub_self] at h1
  have h2 : ((σ - 1) * hqEnd σ n) f = 0 := by
    rw [hqEnd, h1]
    rfl
  rw [mulIdentity_887, subIdentity_268, AddMonoid.End.one_apply, sub_eq_zero] at h2
  exact h2
private theorem mulEqSum_27 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d e : ℕ)
    (hd : 0 < d) (hτ : τ ^ e = 1) (f : Fin d → B) :
    hqEnd (hqEnd_6 τ d) (d * e) f = fun _ => hqEnd τ e (∑ j, f j) := by
  have hfix := (powIdentityEq τ d hd _ (mulGeomSumSubSelfEq _ _ (powEqOne_42 τ d e hτ) f)).1
  funext i
  rw [hfix i, mulEqRange_3]
  simp only [hqEnd, mulIdentity_887, sumIdentity_638, Finset.sum_apply, powIdentity_1145]
  refine Finset.sum_congr rfl fun q _ => congrArg (fun x => (τ ^ q) x) ?_
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [powEqAdd_26 τ d j.val f ⟨0, hd⟩ (by simp)]
  exact congrArg f (Fin.ext (by simp))
private theorem kerIff {M : Type*} [AddCommGroup M] (σ : AddMonoid.End M) (x : M) :
    x ∈ σ.ker ↔ σ x = 0 := AddMonoidHom.mem_ker
private theorem rangeIff_26 {M : Type*} [AddCommGroup M] (σ : AddMonoid.End M) (x : M) :
    x ∈ σ.range ↔ ∃ y, σ y = x := AddMonoidHom.mem_range
private theorem kerIff_2 {M : Type*} [AddCommGroup M] (σ : AddMonoid.End M) (x : M) :
    x ∈ (1 - σ).ker ↔ σ x = x := by
  rw [kerIff, subIdentity_268, AddMonoid.End.one_apply, sub_eq_zero, eq_comm]
private theorem rangeIff_25 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d e : ℕ)
    (hd : 0 < d) (hτ : τ ^ e = 1) (b : B) :
    (fun _ => b) ∈ (hqEnd (hqEnd_6 τ d) (d * e)).range ↔ b ∈ (hqEnd τ e).range := by
  rw [rangeIff_26, rangeIff_26]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨∑ j, f j, ?_⟩
    have h := congrFun ((mulEqSum_27 τ d e hd hτ f).symm.trans hf) ⟨0, hd⟩
    exact h
  · rintro ⟨c, hc⟩
    refine ⟨Pi.single ⟨0, hd⟩ c, ?_⟩
    rw [mulEqSum_27 τ d e hd hτ]
    funext i
    simp [hc]
private noncomputable def kerInProof_2 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d : ℕ)
    (hd : 0 < d) : (1 - hqEnd_6 τ d).ker ≃+ (1 - τ).ker where
  toFun f := ⟨f.1 ⟨0, hd⟩, (kerIff_2 τ _).2
    (powIdentityEq τ d hd f.1 ((kerIff_2 _ _).1 f.2)).2⟩
  invFun b := ⟨fun _ => b.1, (kerIff_2 _ _).2 (by
    funext i
    rw [shiftEqMonomial]
    split_ifs
    · rfl
    · exact (kerIff_2 τ b.1).1 b.2)⟩
  left_inv f := Subtype.ext (funext fun i =>
    ((powIdentityEq τ d hd f.1 ((kerIff_2 _ _).1 f.2)).1 i).symm)
  right_inv b := rfl
  map_add' f g := rfl
private theorem infinitePlaceIdentity {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (m : ℕ)
    (g : Fin (m + 1) → B) :
    ∑ j, hqEnd_6 τ (m + 1) g j = ∑ j, g j - g 0 + τ (g 0) := by
  have h1 : ∀ i : Fin m, hqEnd_6 τ (m + 1) g i.castSucc = g i.succ := by
    intro i
    have hi := i.isLt
    rw [shiftEqMonomial, dif_pos (by simp only [Fin.val_castSucc]; omega)]
    exact congrArg g (Fin.ext (by simp))
  have h2 : hqEnd_6 τ (m + 1) g (Fin.last m) = τ (g 0) := by
    rw [shiftEqMonomial, dif_neg (by simp)]
    exact congrArg (fun x => τ (g x)) (Fin.ext (by simp))
  rw [Fin.sum_univ_castSucc, Finset.sum_congr rfl (fun i _ => h1 i), h2, Fin.sum_univ_succ g]
  abel
private theorem sumEqSub_7 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (m : ℕ)
    (g : Fin (m + 1) → B) :
    ∑ j, ((1 - hqEnd_6 τ (m + 1)) g) j = (1 - τ) (g 0) := by
  simp only [subIdentity_268, AddMonoid.End.one_apply, Pi.sub_apply, Finset.sum_sub_distrib,
    infinitePlaceIdentity]
  abel
private theorem addLeMultiplicative {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (m : ℕ)
    (f : Fin (m + 1) → B) (hf : ∑ j, f j = 0) : ∃ g, (1 - hqEnd_6 τ (m + 1)) g = f := by
  let F : ℕ → B := fun k => if h : k < m + 1 then f ⟨k, h⟩ else 0
  refine ⟨fun i => -∑ k ∈ Finset.range i.val, F k, ?_⟩
  funext i
  rw [subIdentity_268, AddMonoid.End.one_apply, Pi.sub_apply, shiftEqMonomial]
  split_ifs with h
  · show -∑ k ∈ Finset.range i.val, F k - -∑ k ∈ Finset.range (i.val + 1), F k = f i
    rw [Finset.sum_range_succ]
    have hF : F i.val = f i := dif_pos i.isLt
    rw [hF]
    abel
  · have hi : i.val = m := by omega
    show -∑ k ∈ Finset.range i.val, F k - τ (-∑ k ∈ Finset.range 0, F k) = f i
    rw [Finset.sum_range_zero, neg_zero, map_zero, sub_zero]
    have hsum : ∑ k ∈ Finset.range (m + 1), F k = ∑ j, f j := by
      rw [Finset.sum_range]
      exact Finset.sum_congr rfl fun j _ => dif_pos j.isLt
    rw [hf, Finset.sum_range_succ] at hsum
    have monicInProof_34 : F m = f i := by
      show (if h : m < m + 1 then f ⟨m, h⟩ else 0) = f i
      rw [dif_pos (Nat.lt_succ_self m)]
      exact congrArg f (Fin.ext hi.symm)
    rw [hi, ← monicInProof_34, neg_eq_iff_add_eq_zero]
    exact hsum
private theorem rangeIff_29 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (m : ℕ)
    (f : Fin (m + 1) → B) :
    f ∈ (1 - hqEnd_6 τ (m + 1)).range ↔ ∑ j, f j ∈ (1 - τ).range := by
  rw [rangeIff_26, rangeIff_26]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g 0, (sumEqSub_7 τ m g).symm⟩
  · rintro ⟨b, hb⟩
    have hs0 : ∑ j, (f - (1 - hqEnd_6 τ (m + 1)) (Pi.single 0 b)) j = 0 := by
      simp only [Pi.sub_apply]
      rw [Finset.sum_sub_distrib, sumEqSub_7, ← hb, Pi.single_eq_same, sub_self]
    obtain ⟨g, hg⟩ := addLeMultiplicative τ m _ hs0
    refine ⟨g + Pi.single 0 b, ?_⟩
    rw [map_add, hg, sub_add_cancel]
private def kerInProof_6 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (m e : ℕ)
    (hτ : τ ^ e = 1) :
    (hqEnd (hqEnd_6 τ (m + 1)) ((m + 1) * e)).ker →+ (hqEnd τ e).ker where
  toFun f := ⟨∑ j, f.1 j, by
    have h := congrFun ((mulEqSum_27 τ (m + 1) e (Nat.succ_pos m) hτ f.1).symm.trans
      (AddMonoidHom.mem_ker.1 f.2)) 0
    exact AddMonoidHom.mem_ker.2 h⟩
  map_zero' := Subtype.ext (by simp)
  map_add' f g := Subtype.ext (by simp [Finset.sum_add_distrib])
theorem powEqSubmoduleField {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d e : ℕ)
    (hd : 0 < d) (hτ : τ ^ e = 1) :
    (hqEnd_6 τ d) ^ (d * e) = 1 ∧ Nonempty (submoduleField (hqEnd_6 τ d) (d * e) ≃+ submoduleField τ e) ∧
      Nonempty (kerObj (hqEnd_6 τ d) (d * e) ≃+ kerObj τ e) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  refine ⟨powEqOne_42 τ (m + 1) e hτ, ⟨?_⟩, ⟨?_⟩⟩
  · refine QuotientAddGroup.congr
      ((hqEnd (hqEnd_6 τ (m + 1)) ((m + 1) * e)).range.addSubgroupOf (1 - hqEnd_6 τ (m + 1)).ker)
      ((hqEnd τ e).range.addSubgroupOf (1 - τ).ker) (kerInProof_2 τ (m + 1) hd) ?_
    rw [AddSubgroup.map_equiv_eq_comap_symm]
    ext y
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_addSubgroupOf]
    exact rangeIff_25 τ (m + 1) e hd hτ y.1
  · let φ := (QuotientAddGroup.mk' ((1 - τ).range.addSubgroupOf (hqEnd τ e).ker)).comp
      (kerInProof_6 τ m e hτ)
    have hsurj : Function.Surjective φ := by
      intro y
      obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
      have hb := AddMonoidHom.mem_ker.1 b.2
      have hmem : (Pi.single 0 b.1 : Fin (m + 1) → B) ∈
          (hqEnd (hqEnd_6 τ (m + 1)) ((m + 1) * e)).ker := by
        rw [kerIff, mulEqSum_27 τ (m + 1) e hd hτ]
        funext i
        simp only [Finset.sum_pi_single', Finset.mem_univ, ite_true, Pi.zero_apply]
        exact hb
      refine ⟨⟨Pi.single 0 b.1, hmem⟩, ?_⟩
      simp only [φ, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply]
      congr 1
      exact Subtype.ext (by show ∑ j, (Pi.single 0 b.1 : Fin (m + 1) → B) j = b.1; simp)
    have hkerImpl : (1 - hqEnd_6 τ (m + 1)).range.addSubgroupOf
        (hqEnd (hqEnd_6 τ (m + 1)) ((m + 1) * e)).ker = φ.ker := by
      ext f
      rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_ker]
      simp only [φ, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
        QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
      exact rangeIff_29 τ m f.1
    exact (QuotientAddGroup.quotientAddEquivOfEq hkerImpl).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)
end HQEnd
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/AddMonoidEqN.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace HQEnd
variable {A : Type*} [AddCommGroup A]
theorem addMonoidEqN (n : ℕ) (hn : 0 < n) :
    hqField (1 : AddMonoid.End ℤ) n ∧ hqCardSub (1 : AddMonoid.End ℤ) n = n := by
  have hkerImpl : (1 - (1 : AddMonoid.End ℤ)).ker = ⊤ := by
    rw [sub_self]
    ext x
    simp only [AddSubgroup.mem_top, iff_true]
    exact AddMonoidHom.mem_ker.mpr rfl
  have hN : ∀ x : ℤ, hqEnd (1 : AddMonoid.End ℤ) n x = (n : ℤ) * x := by
    intro x
    simp [hqEnd, Finset.sum_apply]
  have hrange : (hqEnd (1 : AddMonoid.End ℤ) n).range = AddSubgroup.zmultiples (n : ℤ) := by
    ext x
    simp only [AddMonoidHom.mem_range, hN, Int.mem_zmultiples_iff]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y, hN y⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y, hN y⟩
  have hAddMonoidEqBot : (hqEnd (1 : AddMonoid.End ℤ) n).ker = ⊥ := by
    ext x
    rw [AddSubgroup.mem_bot]
    show hqEnd (1 : AddMonoid.End ℤ) n x = 0 ↔ x = 0
    rw [hN]
    have : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
    simp [this]
    intro h
    omega
  have c0 : Nat.card (submoduleField (1 : AddMonoid.End ℤ) n) = n := by
    show AddSubgroup.relIndex _ _ = n
    rw [hkerImpl, AddSubgroup.relIndex_top_right, hrange, Int.index_zmultiples, Int.natAbs_natCast]
  have c1 : Nat.card (kerObj (1 : AddMonoid.End ℤ) n) = 1 := by
    show AddSubgroup.relIndex _ _ = 1
    rw [hAddMonoidEqBot, AddSubgroup.relIndex_bot_right]
  refine ⟨⟨Nat.finite_of_card_ne_zero (by rw [c0]; omega),
    Nat.finite_of_card_ne_zero (by rw [c1]; omega)⟩, ?_⟩
  unfold hqCardSub
  rw [c0, c1]
  simp
end HQEnd
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/AddMonoidHomMemKerMem.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace HQField
open NumberField NumberField.InfinitePlace HQEnd
private lemma powIdentity_1044 {X : Type*} (π : Equiv.Perm X) (k : ℕ) (f : X → ℤ) :
    (hqEnd_2 π ^ k) f = f ∘ ⇑(π ^ k) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ]
    show (hqEnd_2 π ^ k) (hqEnd_2 π f) = _
    rw [ih]
    funext x
    simp only [Function.comp_apply, pow_succ', Equiv.Perm.mul_apply]
    rfl
private lemma powIdentity_458 {X ι : Type*} (π : Equiv.Perm X) (c : X → ι) (hc : ∀ x, c (π x) = c x)
    (k : ℕ) (x : X) : c ((π ^ k) x) = c x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hc, ih]
private lemma deductionOfEquivEq {A B : Type*} [AddCommGroup A] [AddCommGroup B] (σA : AddMonoid.End A)
    (hqEnd_9 : AddMonoid.End B) (n : ℕ) (e : A ≃+ B) (he : ∀ a, e (σA a) = hqEnd_9 (e a)) :
    (hqField hqEnd_9 n → hqField σA n) ∧ hqCardSub σA n = hqCardSub hqEnd_9 n := by
  obtain ⟨⟨subalgebraInProof_4⟩, ⟨E1Impl⟩⟩ := DeductionImpl.ArtinReciprocity.HQEnd.submoduleFieldEquiv σA hqEnd_9 n e he
  refine ⟨fun h => ?_, ?_⟩
  · have := h.1
    have := h.2
    exact ⟨Finite.of_equiv _ subalgebraInProof_4.toEquiv.symm, Finite.of_equiv _ E1Impl.toEquiv.symm⟩
  · unfold hqCardSub
    rw [Nat.card_congr subalgebraInProof_4.toEquiv, Nat.card_congr E1Impl.toEquiv]
private lemma addMonoidIdentity (d n : ℕ) (hd : 0 < d) (hn : 0 < n) (hdn : d ∣ n) :
    hqField (hqEnd_6 (1 : AddMonoid.End ℤ) d) n ∧
      hqCardSub (hqEnd_6 (1 : AddMonoid.End ℤ) d) n = (n : ℚ) / d := by
  obtain ⟨e, rfl⟩ := hdn
  have he : 0 < e := Nat.pos_of_mul_pos_left hn
  obtain ⟨_, ⟨subalgebraInProof_4⟩, ⟨E1Impl⟩⟩ :=
    DeductionImpl.ArtinReciprocity.HQEnd.powEqSubmoduleField (1 : AddMonoid.End ℤ) d e hd (one_pow e)
  obtain ⟨⟨pairIdentity, f1⟩, hq⟩ := DeductionImpl.ArtinReciprocity.HQEnd.addMonoidEqN e he
  refine ⟨⟨Finite.of_equiv _ subalgebraInProof_4.toEquiv.symm, Finite.of_equiv _ E1Impl.toEquiv.symm⟩, ?_⟩
  unfold hqCardSub
  rw [Nat.card_congr subalgebraInProof_4.toEquiv, Nat.card_congr E1Impl.toEquiv]
  rw [show ((Nat.card (submoduleField (1 : AddMonoid.End ℤ) e) : ℚ) / Nat.card (kerObj (1 : AddMonoid.End ℤ) e))
    = hqCardSub (1 : AddMonoid.End ℤ) e from rfl, hq]
  have : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  push_cast
  field_simp
theorem powEqCard_4 {X ι : Type*} [Finite X] [Fintype ι] (π : Equiv.Perm X) (n : ℕ)
    (hn : 0 < n) (hπ : π ^ n = 1) (c : X → ι) (hc : ∀ x, c (π x) = c x)
    (hsurj : Function.Surjective c) (htrans : ∀ x y, c x = c y → ∃ i : ℕ, (π ^ i) x = y) :
    hqEnd_2 π ^ n = 1 ∧ hqField (hqEnd_2 π) n ∧
      hqCardSub (hqEnd_2 π) n = ∏ i : ι, ((n : ℚ) / Nat.card {x // c x = i}) := by
  have hpowImpl : hqEnd_2 π ^ n = 1 := by
    ext f x
    rw [powIdentity_1044, hπ]
    rfl
  refine ⟨hpowImpl, ?_⟩
  set x₀ : ι → X := Function.surjInv hsurj with surjInvHsurj
  have hx₀ : ∀ i, c (x₀ i) = i := Function.surjInv_eq hsurj
  set p : ι → ℕ := fun i => Function.minimalPeriod (⇑π) (x₀ i) with hSpanIdentity
  have hper : ∀ i, Function.IsPeriodicPt (⇑π) n (x₀ i) := by
    intro i
    show (⇑π)^[n] (x₀ i) = x₀ i
    rw [Equiv.Perm.iterate_eq_pow, hπ]
    rfl
  have hp_pos : ∀ i, 0 < p i := fun i => (hper i).minimalPeriod_pos hn
  have hMinimalPeriodDvdIdentity : ∀ i, p i ∣ n := fun i => (hper i).minimalPeriod_dvd
  have hPowEqIterateMinimalPeriod : ∀ i, (π ^ p i) (x₀ i) = x₀ i := fun i => Function.iterate_minimalPeriod
  have hmodImpl : ∀ i k, (π ^ (k % p i)) (x₀ i) = (π ^ k) (x₀ i) := fun i k =>
    Function.iterate_mod_minimalPeriod_eq
  have hinj : ∀ i (j j' : ℕ), j < p i → j' < p i → (π ^ j) (x₀ i) = (π ^ j') (x₀ i) → j = j' :=
    fun i j j' hj hj' h => Function.iterate_injOn_Iio_minimalPeriod hj hj' h
  have hSLeUniv : ∀ i, Nat.card {x // c x = i} = p i := by
    intro i
    let g : Fin (p i) → {x // c x = i} := fun j =>
      ⟨(π ^ (j : ℕ)) (x₀ i), by rw [powIdentity_458 π c hc, hx₀]⟩
    have hg : Function.Bijective g := by
      constructor
      · intro j j' h
        exact Fin.ext (hinj i j j' j.2 j'.2 (congrArg Subtype.val h))
      · rintro ⟨x, hx⟩
        obtain ⟨k, hk⟩ := htrans (x₀ i) x (by rw [hx₀, hx])
        refine ⟨⟨k % p i, Nat.mod_lt _ (hp_pos i)⟩, ?_⟩
        apply Subtype.ext
        show (π ^ (k % p i)) (x₀ i) = x
        rw [hmodImpl, hk]
    rw [← Nat.card_eq_of_bijective g hg, Nat.card_eq_fintype_card, Fintype.card_fin]
  let ψ : (Σ i, Fin (p i)) → X := fun s => (π ^ (s.2 : ℕ)) (x₀ s.1)
  have hψ : Function.Bijective ψ := by
    constructor
    · rintro ⟨i, j⟩ ⟨i', j'⟩ h
      have hii : i = i' := by
        have := congrArg c h
        simp only [ψ, powIdentity_458 π c hc, hx₀] at this
        exact this
      subst hii
      have := Fin.ext (hinj i j j' j.2 j'.2 h)
      subst this
      rfl
    · intro x
      obtain ⟨k, hk⟩ := htrans (x₀ (c x)) x (by rw [hx₀])
      exact ⟨⟨c x, ⟨k % p (c x), Nat.mod_lt _ (hp_pos _)⟩⟩, by
        show (π ^ (k % p (c x))) (x₀ (c x)) = x
        rw [hmodImpl, hk]⟩
  let Ψ := Equiv.ofBijective ψ hψ
  let E : (X → ℤ) ≃+ (∀ i, Fin (p i) → ℤ) :=
    { toFun := fun f i j => f (ψ ⟨i, j⟩)
      invFun := fun g x => g (Ψ.symm x).1 (Ψ.symm x).2
      left_inv := fun f => by
        funext x
        show f (Ψ (Ψ.symm x)) = f x
        rw [Ψ.apply_symm_apply]
      right_inv := fun g => by
        funext i j
        show g (Ψ.symm (Ψ ⟨i, j⟩)).1 (Ψ.symm (Ψ ⟨i, j⟩)).2 = g i j
        rw [Ψ.symm_apply_apply]
      map_add' := fun f g => rfl }
  let τ : AddMonoid.End (∀ i, Fin (p i) → ℤ) :=
    { toFun := fun f i => hqEnd_6 (1 : AddMonoid.End ℤ) (p i) (f i)
      map_zero' := by funext i; simp
      map_add' := fun f g => by funext i; simp }
  have hE : ∀ f, E (hqEnd_2 π f) = τ (E f) := by
    intro f
    funext i j
    show f (π ((π ^ (j : ℕ)) (x₀ i))) =
      hqEnd_6 (1 : AddMonoid.End ℤ) (p i) (fun j => f ((π ^ (j : ℕ)) (x₀ i))) j
    show _ = if h : (j : ℕ) + 1 < p i then f ((π ^ ((j : ℕ) + 1)) (x₀ i))
      else (1 : AddMonoid.End ℤ) (f ((π ^ (0 : ℕ)) (x₀ i)))
    split_ifs with h
    · rw [← Equiv.Perm.mul_apply, ← pow_succ']
    · have hj : (j : ℕ) + 1 = p i := by have := j.2; omega
      rw [← Equiv.Perm.mul_apply, ← pow_succ', hj, hPowEqIterateMinimalPeriod]
      rfl
  obtain ⟨hProdIdentityAddMonoid, hτ⟩ := prodIdentity_75 (fun i => hqEnd_6 (1 : AddMonoid.End ℤ) (p i)) τ
    (fun f i => rfl) n (fun i => (addMonoidIdentity (p i) n (hp_pos i) hn (hMinimalPeriodDvdIdentity i)).1)
  obtain ⟨hback, heq⟩ := deductionOfEquivEq (hqEnd_2 π) τ n E hE
  refine ⟨hback hProdIdentityAddMonoid, ?_⟩
  rw [heq, hτ]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [(addMonoidIdentity (p i) n (hp_pos i) hn (hMinimalPeriodDvdIdentity i)).2, hSLeUniv]
theorem addMonoidHomMemKerMem {X : Type*} [Fintype X] (π : Equiv.Perm X) :
    ∀ f ∈ hqAdd_24 X, hqEnd_2 π f ∈ hqAdd_24 X := by
  intro f hf
  rw [hqAdd_24, AddMonoidHom.mem_ker] at hf ⊢
  simp only [AddMonoidHom.mk'_apply] at hf ⊢
  show ∑ x, f (π x) = 0
  rw [Equiv.sum_comp π f]
  exact hf
end HQField
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/InfinitePlaceEqCard.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace HQField
open NumberField NumberField.InfinitePlace HQEnd
private theorem powIdentity_211_infinitePlace {A : Type*} [AddCommGroup A] (φ : AddMonoid.End A)
    (H : AddSubgroup A) (h : ∀ x ∈ H, φ x ∈ H) (k : ℕ) (x : H) :
    (((hqEnd_4 φ H h) ^ k) x : A) = (φ ^ k) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact ih (hqEnd_4 φ H h x)
private theorem powIdentity_742 (K M : Type) [Field K] [NumberField K] [Field M]
    [NumberField M] [Algebra K M] [IsGalois K M] (σ : Gal(M/K)) (k : ℕ) (w : InfinitePlace M) :
    ((equivPerm_15 K M σ) ^ k) w = (σ⁻¹ ^ k) • w := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih, pow_succ, mul_smul]
    rfl
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
theorem infinitePlaceEqCard (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) :
    hqField (hqEnd_4 (hqEnd_2 (equivPerm_15 K M σ)) (hqAdd_24 (InfinitePlace M))
        (addMonoidHomMemKerMem _)) (Module.finrank K M) ∧
      hqCardSub (hqEnd_4 (hqEnd_2 (equivPerm_15 K M σ)) (hqAdd_24 (InfinitePlace M))
        (addMonoidHomMemKerMem _)) (Module.finrank K M) =
        (2 ^ (infinitePlaceIsReal_2 K M).card : ℚ) / Module.finrank K M := by
  classical
  have hn : 0 < Module.finrank K M := Module.finrank_pos
  have hcard : Nat.card Gal(M/K) = Module.finrank K M := IsGalois.card_aut_eq_finrank K M
  have hRingHomIdentity_6 : equivPerm_15 K M σ ^ Module.finrank K M = 1 := by
    ext w
    rw [powIdentity_742, ← hcard, pow_card_eq_one', one_smul]
    rfl
  have hc : ∀ w : InfinitePlace M, (equivPerm_15 K M σ w).comap (algebraMap K M) =
      w.comap (algebraMap K M) := fun w =>
    ((mem_orbit_iff (k := K)).mp (MulAction.mem_orbit w σ⁻¹)).symm
  have hsurj : Function.Surjective fun w : InfinitePlace M => w.comap (algebraMap K M) :=
    comap_surjective
  have htrans : ∀ x y : InfinitePlace M, x.comap (algebraMap K M) = y.comap (algebraMap K M) →
      ∃ i : ℕ, (equivPerm_15 K M σ ^ i) x = y := by
    intro x y hxy
    obtain ⟨g, hg⟩ := exists_smul_eq_of_comap_eq (k := K) hxy
    have hg' : g ∈ Submonoid.powers σ⁻¹ := by
      rw [mem_powers_iff_mem_zpowers, Subgroup.zpowers_inv]
      exact hσ g
    obtain ⟨i, hi⟩ := hg'
    subst hi
    exact ⟨i, by rw [powIdentity_742]; exact hg⟩
  obtain ⟨hPowEqPowLePowRight_83, hCardinalIdentity, hQExpansionIdentity⟩ := powEqCard_4 (equivPerm_15 K M σ) (Module.finrank K M) hn hRingHomIdentity_6
    (fun w => w.comap (algebraMap K M)) hc hsurj htrans
  have hFinrankIdentity_72 : hqCardSub (hqEnd_2 (equivPerm_15 K M σ)) (Module.finrank K M) =
      ∏ v : InfinitePlace K, ((Module.finrank K M : ℕ) : ℚ) /
        Nat.card {w : InfinitePlace M // w.comap (algebraMap K M) = v} := hQExpansionIdentity
  have hmem : ∀ b : InfinitePlace M → ℤ, b ∈ hqAdd_24 (InfinitePlace M) ↔ ∑ x, b x = 0 :=
    fun b => Iff.rfl
  let fEqRange : (InfinitePlace M → ℤ) →+ ℤ :=
    AddMonoidHom.mk' (fun f => ∑ x, f x) fun a b => by simp [Finset.sum_add_distrib]
  have hLogEqBy_10 : ∀ b, fEqRange b = ∑ x, b x := fun b => rfl
  have hex := mulIdentity_185
    (hqEnd_4 (hqEnd_2 (equivPerm_15 K M σ)) (hqAdd_24 (InfinitePlace M))
      (addMonoidHomMemKerMem _)) (hqEnd_2 (equivPerm_15 K M σ)) (1 : AddMonoid.End ℤ)
    (Module.finrank K M) (hqAdd_24 (InfinitePlace M)).subtype fEqRange Subtype.val_injective
    (by
      intro k
      obtain ⟨w₀⟩ : Nonempty (InfinitePlace M) := inferInstance
      exact ⟨Pi.single w₀ k, by simp [hLogEqBy_10]⟩)
    (by
      intro b
      rw [hLogEqBy_10]
      constructor
      · intro hb
        exact ⟨⟨b, (hmem b).mpr hb⟩, rfl⟩
      · rintro ⟨a, rfl⟩
        exact (hmem a).mp a.2)
    (fun a => rfl)
    (fun b => by
      show ∑ x, b (equivPerm_15 K M σ x) = ∑ x, b x
      exact Equiv.sum_comp _ b)
    (by
      refine AddMonoidHom.ext fun a => Subtype.ext ?_
      have h := powIdentity_211_infinitePlace (hqEnd_2 (equivPerm_15 K M σ)) (hqAdd_24 (InfinitePlace M))
        (addMonoidHomMemKerMem _) (Module.finrank K M) a
      rw [hPowEqPowLePowRight_83] at h
      exact h)
    hPowEqPowLePowRight_83 (one_pow _)
  obtain ⟨hFinrankIdentity_6, hq⟩ := hex.2.2 hCardinalIdentity (addMonoidEqN _ hn).1
  refine ⟨hFinrankIdentity_6, ?_⟩
  rw [(addMonoidEqN _ hn).2, hFinrankIdentity_72] at hq
  have key : ∀ v : InfinitePlace K, ((Module.finrank K M : ℕ) : ℚ) /
      Nat.card {w : InfinitePlace M // w.comap (algebraMap K M) = v} =
      if (v.IsReal ∧ ∃ w : InfinitePlace M, w.comap (algebraMap K M) = v ∧ w.IsComplex)
      then 2 else 1 := by
    intro v
    obtain ⟨w, hw⟩ := hsurj v
    subst hw
    have hSLeUniv : Nat.card {w' : InfinitePlace M //
        w'.comap (algebraMap K M) = w.comap (algebraMap K M)} =
        Nat.card (MulAction.orbit Gal(M/K) w) :=
      Nat.card_congr (Equiv.subtypeEquivRight fun w' => by rw [mem_orbit_iff (k := K), eq_comm])
    have heightOneSpectrum_6 : Nat.card (MulAction.stabilizer Gal(M/K) w) *
        Nat.card (MulAction.orbit Gal(M/K) w) = Module.finrank K M := by
      rw [Nat.card_coe_set_eq, ← MulAction.index_stabilizer, Subgroup.card_mul_index, hcard]
    have hst := card_stabilizer (k := K) (w := w)
    have hiff : (IsReal (w.comap (algebraMap K M)) ∧ ∃ w' : InfinitePlace M,
        w'.comap (algebraMap K M) = w.comap (algebraMap K M) ∧ w'.IsComplex) ↔
        IsRamified K w := by
      rw [isRamified_iff]
      constructor
      · rintro ⟨hr, w', hw', hc'⟩
        obtain ⟨g, rfl⟩ := exists_smul_eq_of_comap_eq (k := K) hw'.symm
        exact ⟨isComplex_smul_iff.mp hc', hr⟩
      · rintro ⟨hc', hr⟩
        exact ⟨hr, w, rfl, hc'⟩
    show ((Module.finrank K M : ℕ) : ℚ) / Nat.card {w' : InfinitePlace M //
        w'.comap (algebraMap K M) = w.comap (algebraMap K M)} = _
    rw [hSLeUniv]
    by_cases hu : IsUnramified K w
    · have h1 : ¬ (IsReal (w.comap (algebraMap K M)) ∧ ∃ w' : InfinitePlace M,
          w'.comap (algebraMap K M) = w.comap (algebraMap K M) ∧ w'.IsComplex) :=
        fun h => (hiff.mp h) hu
      simp only [h1, reduceIte]
      simp only [hst, hu, reduceIte, one_mul] at heightOneSpectrum_6
      rw [heightOneSpectrum_6, div_self (Nat.cast_ne_zero.mpr hn.ne')]
    · simp only [hiff.mpr hu, and_self, reduceIte]
      simp only [hst, hu, reduceIte] at heightOneSpectrum_6
      have h0 : (Nat.card (MulAction.orbit Gal(M/K) w) : ℚ) ≠ 0 := by
        rw [Nat.cast_ne_zero]
        intro h0
        rw [h0] at heightOneSpectrum_6
        omega
      have h2 : ((Module.finrank K M : ℕ) : ℚ) = 2 * (Nat.card (MulAction.orbit Gal(M/K) w) : ℚ) := by
        exact_mod_cast heightOneSpectrum_6.symm
      rw [h2, mul_div_assoc, div_self h0, mul_one]
  have hprodImpl : ∏ v : InfinitePlace K, ((Module.finrank K M : ℕ) : ℚ) /
      Nat.card {w : InfinitePlace M // w.comap (algebraMap K M) = v} =
      2 ^ (infinitePlaceIsReal_2 K M).card := by
    rw [Finset.prod_congr rfl fun v _ => key v, Finset.prod_ite, Finset.prod_const,
      Finset.prod_const_one, mul_one]
    congr 1
    rw [← Finset.card_map (Function.Embedding.subtype fun v : InfinitePlace K => v.IsReal)]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨hr, hw⟩
      refine ⟨⟨v, hr⟩, ?_, rfl⟩
      simp only [infinitePlaceIsReal_2, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hw
    · rintro ⟨v', hv', rfl⟩
      simp only [infinitePlaceIsReal_2, Finset.mem_filter, Finset.mem_univ, true_and] at hv'
      exact ⟨v'.2, hv'⟩
  rw [hprodImpl] at hq
  rw [eq_div_iff (Nat.cast_ne_zero.mpr hn.ne'), hq]
end HQField
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/ExistsInfinitePlaceLog.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace HQField
open NumberField NumberField.InfinitePlace HQEnd
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
theorem existsInfinitePlaceLog (w₀ : InfinitePlace M) :
    ∃ u : (𝓞 M)ˣ, (∀ w : InfinitePlace M, w ≠ w₀ → Real.log (w ((u : 𝓞 M) : M)) < 0) ∧
      ∀ g : Gal(M/K), g • w₀ = w₀ → g ((u : 𝓞 M) : M) = ((u : 𝓞 M) : M) := by
  classical
  have hfin : Module.Finite K M := Module.Finite.of_restrictScalars_finite ℚ K M
  obtain ⟨u₁, hu₁⟩ := NumberField.Units.dirichletUnitTheorem.exists_unit M w₀
  let φ : Gal(M/K) → (𝓞 M)ˣ := fun g =>
    Units.map (RingOfIntegers.mapRingEquiv (g : M ≃+* M)).toMonoidHom u₁
  have hφ : ∀ g : Gal(M/K), (((φ g : 𝓞 M)) : M) = g ((u₁ : 𝓞 M) : M) := fun g => rfl
  let D : Finset Gal(M/K) := Finset.univ.filter (fun g => g • w₀ = w₀)
  have hD : ∀ g : Gal(M/K), g ∈ D ↔ g • w₀ = w₀ := fun g => by simp [D]
  have hcoe : (((∏ g ∈ D, φ g : (𝓞 M)ˣ) : 𝓞 M) : M) = ∏ g ∈ D, g ((u₁ : 𝓞 M) : M) := by
    rw [Units.coe_prod]
    exact (map_prod (algebraMap (𝓞 M) M) _ _).trans (Finset.prod_congr rfl fun g _ => hφ g)
  refine ⟨∏ g ∈ D, φ g, ?_, ?_⟩
  · intro w hw
    rw [hcoe, map_prod, Real.log_prod]
    · have hNeInProof : D.Nonempty := ⟨1, (hD 1).2 (one_smul _ _)⟩
      have hlt := Finset.sum_lt_sum_of_nonempty hNeInProof (g := fun _ => (0 : ℝ))
        (f := fun g => Real.log (w (g ((u₁ : 𝓞 M) : M)))) (fun g hg => by
          have hg' := (hD g).1 hg
          have hne' : g⁻¹ • w ≠ w₀ := by
            intro h
            apply hw
            calc w = g • (g⁻¹ • w) := (smul_inv_smul g w).symm
              _ = g • w₀ := by rw [h]
              _ = w₀ := hg'
          have := hu₁ (g⁻¹ • w) hne'
          simpa [InfinitePlace.smul_apply, AlgEquiv.aut_inv] using this)
      simpa using hlt
    · intro g _
      exact (map_ne_zero w).2 ((map_ne_zero g).2 (NumberField.Units.coe_ne_zero u₁))
  · intro g hg
    rw [hcoe, map_prod]
    refine Finset.prod_nbij' (fun d => g * d) (fun d => g⁻¹ * d) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_coe, hD] at hd ⊢
      rw [mul_smul, hd, hg]
    · intro d hd
      simp only [Finset.mem_coe, hD] at hd ⊢
      rw [mul_smul, hd]
      calc g⁻¹ • w₀ = g⁻¹ • (g • w₀) := by rw [hg]
        _ = w₀ := inv_smul_smul g w₀
    · intro d _
      simp
    · intro d _
      simp
    · intro d _
      rfl
end HQField
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/XEqZero.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace HQField
open NumberField NumberField.InfinitePlace HQEnd
theorem xEqZero_38 {X : Type*} [Fintype X] (A : X → X → ℝ)
    (hA : ∀ i j, i ≠ j → A i j < 0) (hcol : ∀ j, ∑ i, A i j = 0) (x : X → ℝ)
    (hx : ∑ j, x j = 0) (hAx : ∀ i, ∑ j, A i j * x j = 0) : x = 0 := by
  classical
  by_contra hNeInProof
  have hex : ∃ j, x j ≠ 0 := by
    by_contra h
    push Not at h
    exact hNeInProof (funext h)
  have hPNeBot : ∃ p, 0 < x p := by
    by_contra h
    push Not at h
    have h0 := (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => h j)).1 hx
    obtain ⟨j, hj⟩ := hex
    exact hj (h0 j (Finset.mem_univ j))
  obtain ⟨p, hp⟩ := hPNeBot
  have hQne : ∃ q, x q ≤ 0 := by
    by_contra h
    push Not at h
    have h0 : 0 < ∑ j, x j := Finset.sum_pos (fun j _ => h j) ⟨p, Finset.mem_univ p⟩
    linarith
  obtain ⟨q, hq⟩ := hQne
  have hsum : ∑ j, x j * ∑ i ∈ Finset.univ.filter (fun i => 0 < x i), A i j = 0 := by
    have h0 : ∑ i ∈ Finset.univ.filter (fun i => 0 < x i), ∑ j, A i j * x j = 0 :=
      Finset.sum_eq_zero (fun i _ => hAx i)
    rw [Finset.sum_comm] at h0
    refine Eq.trans ?_ h0
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have hcpos : ∀ j, 0 < x j → 0 < ∑ i ∈ Finset.univ.filter (fun i => 0 < x i), A i j := by
    intro j hj
    have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 0 < x i) (fun i => A i j)
    rw [hcol j] at h1
    have h2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ 0 < x i), A i j < 0 := by
      apply Finset.sum_neg
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact hA i j (fun h => hi (by rw [h]; exact hj))
      · exact ⟨q, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact not_lt.2 hq⟩
    linarith
  have hUnivEqBy_5 : ∀ j, ¬ 0 < x j → ∑ i ∈ Finset.univ.filter (fun i => 0 < x i), A i j < 0 := by
    intro j hj
    apply Finset.sum_neg
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hA i j (fun h => hj (by rw [← h]; exact hi))
    · exact ⟨p, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hp⟩
  have htermImpl : ∀ j, 0 ≤ x j * ∑ i ∈ Finset.univ.filter (fun i => 0 < x i), A i j := by
    intro j
    by_cases hj : 0 < x j
    · exact le_of_lt (mul_pos hj (hcpos j hj))
    · exact mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hj) (le_of_lt (hUnivEqBy_5 j hj))
  have hpos : 0 < ∑ j, x j * ∑ i ∈ Finset.univ.filter (fun i => 0 < x i), A i j :=
    Finset.sum_pos' (fun j _ => htermImpl j) ⟨p, Finset.mem_univ p, mul_pos hp (hcpos p hp)⟩
  linarith
end HQField
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/FEqZero.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace HQField
open NumberField NumberField.InfinitePlace HQEnd
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
private theorem unitsIdentity_10 (σ : Gal(M/K)) (x : Mˣ) :
    ((unitsInProof K M σ x : Mˣ) : M) = σ (x : M) := rfl
private noncomputable def infinitePlaceInProof_12 (w : InfinitePlace M) : InfinitePlace M :=
  (Quotient.mk (MulAction.orbitRel Gal(M/K) (InfinitePlace M)) w).out
private theorem existsGalInfinitePlace (w : InfinitePlace M) :
    ∃ g : Gal(M/K), g • infinitePlaceInProof_12 (K := K) w = w := by
  have h := Quotient.mk_out (s := MulAction.orbitRel Gal(M/K) (InfinitePlace M)) w
  rw [MulAction.orbitRel_apply] at h
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp h
  refine ⟨g⁻¹, ?_⟩
  simp only [infinitePlaceInProof_12, ← hg, inv_smul_smul]
private theorem infinitePlaceInProof_36 (σ : Gal(M/K)) (w : InfinitePlace M) :
    infinitePlaceInProof_12 (K := K) (σ • w) = infinitePlaceInProof_12 (K := K) w := by
  unfold infinitePlaceInProof_12
  congr 1
  exact Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit w σ))
private noncomputable def galInProof_2 (w : InfinitePlace M) : Gal(M/K) :=
  (existsGalInfinitePlace (K := K) w).choose
private theorem galInProof_7 (w : InfinitePlace M) : galInProof_2 (K := K) w • infinitePlaceInProof_12 (K := K) w = w :=
  (existsGalInfinitePlace (K := K) w).choose_spec
private noncomputable def unitsAlgebraMap_2 (v : InfinitePlace M) : Mˣ :=
  Units.map (algebraMap (𝓞 M) M : 𝓞 M →* M) (existsInfinitePlaceLog (K := K) v).choose
private theorem logInProof_128 (v w : InfinitePlace M) (h : w ≠ v) :
    Real.log (w ((unitsAlgebraMap_2 (K := K) v : Mˣ) : M)) < 0 :=
  (existsInfinitePlaceLog (K := K) v).choose_spec.1 w h
private theorem galInProof_8 (v : InfinitePlace M) (g : Gal(M/K)) (h : g • v = v) :
    g ((unitsAlgebraMap_2 (K := K) v : Mˣ) : M) = (unitsAlgebraMap_2 (K := K) v : Mˣ) :=
  (existsInfinitePlaceLog (K := K) v).choose_spec.2 g h
private noncomputable def inlEqOne (w : InfinitePlace M) : Mˣ :=
  unitsInProof K M (galInProof_2 (K := K) w) (unitsAlgebraMap_2 (K := K) (infinitePlaceInProof_12 (K := K) w))
private theorem hqGrp_91 (w : InfinitePlace M) : inlEqOne (K := K) w ∈ hqGrp_41 M :=
  unitsGalRestrictMem _ _ ⟨_, rfl⟩
private theorem infinitePlaceUnits (w : InfinitePlace M) (g : Gal(M/K)) (hg : g • infinitePlaceInProof_12 (K := K) w = w) :
    inlEqOne (K := K) w = unitsInProof K M g (unitsAlgebraMap_2 (K := K) (infinitePlaceInProof_12 (K := K) w)) := by
  apply Units.ext
  rw [inlEqOne, unitsIdentity_10, unitsIdentity_10]
  have hfix : (g⁻¹ * galInProof_2 (K := K) w) • infinitePlaceInProof_12 (K := K) w = infinitePlaceInProof_12 (K := K) w := by
    rw [mul_smul, galInProof_7, inv_smul_eq_iff]
    exact hg.symm
  have h1 := congrArg g (galInProof_8 (K := K) _ _ hfix)
  rw [AlgEquiv.mul_apply] at h1
  simpa [AlgEquiv.aut_inv] using h1
private theorem galInfinitePlace (σ : Gal(M/K)) (w : InfinitePlace M) :
    unitsInProof K M σ (inlEqOne (K := K) w) = inlEqOne (K := K) (σ • w) := by
  rw [infinitePlaceUnits (σ • w) (σ * galInProof_2 (K := K) w) (by rw [infinitePlaceInProof_36, mul_smul, galInProof_7]), infinitePlaceInProof_36]
  apply Units.ext
  rw [inlEqOne, unitsIdentity_10, unitsIdentity_10, unitsIdentity_10, AlgEquiv.mul_apply]
private theorem logInProof_136 (w w' : InfinitePlace M) (h : w' ≠ w) :
    Real.log (w' ((inlEqOne (K := K) w : Mˣ) : M)) < 0 := by
  have hNeInProof : (galInProof_2 (K := K) w)⁻¹ • w' ≠ infinitePlaceInProof_12 (K := K) w := by
    intro h'
    apply h
    rw [← galInProof_7 (K := K) w, ← h', smul_inv_smul]
  have := logInProof_128 (K := K) (infinitePlaceInProof_12 (K := K) w) _ hNeInProof
  rw [InfinitePlace.smul_apply] at this
  simpa [inlEqOne, unitsIdentity_10, AlgEquiv.aut_inv] using this
private noncomputable def galInProof_10 (f : InfinitePlace M → ℤ) : Mˣ := ∏ w, inlEqOne (K := K) w ^ f w
private theorem subgroupProdMem (f : InfinitePlace M → ℤ) : galInProof_10 (K := K) f ∈ hqGrp_41 M :=
  Subgroup.prod_mem _ fun w _ => zpow_mem (hqGrp_91 w) _
private noncomputable def toAffinePoint_21 : hqAdd_24 (InfinitePlace M) →+ Additive (hqGrp_41 M) :=
  AddMonoidHom.mk' (fun f => Additive.ofMul ⟨galInProof_10 (K := K) (f : InfinitePlace M → ℤ), subgroupProdMem (K := K) _⟩) (by
    intro f g
    apply Additive.toMul.injective
    apply Subtype.ext
    change galInProof_10 (K := K) ((f : InfinitePlace M → ℤ) + (g : InfinitePlace M → ℤ)) =
      galInProof_10 (K := K) (f : InfinitePlace M → ℤ) * galInProof_10 (K := K) (g : InfinitePlace M → ℤ)
    simp only [galInProof_10, Pi.add_apply, zpow_add, Finset.prod_mul_distrib])
private theorem additiveToMul_2 (f : hqAdd_24 (InfinitePlace M)) :
    ((Additive.toMul (toAffinePoint_21 (K := K) f) : hqGrp_41 M) : Mˣ) = galInProof_10 (K := K) (f : InfinitePlace M → ℤ) := rfl
private theorem logInProof_133 (f : InfinitePlace M → ℤ) (w' : InfinitePlace M) :
    Real.log (w' ((galInProof_10 (K := K) (f : InfinitePlace M → ℤ) : Mˣ) : M)) =
      ∑ w, (f w : ℝ) * Real.log (w' ((inlEqOne (K := K) w : Mˣ) : M)) := by
  rw [galInProof_10, Units.coe_prod, map_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, Real.log_zpow]
  · intro w _
    exact (InfinitePlace.pos_iff.mpr (Units.ne_zero _)).ne'
theorem fEqZero_24 (σ : Gal(M/K)) :
    ∃ ψ : hqAdd_24 (InfinitePlace M) →+ Additive (hqGrp_41 M),
      (∀ f, ψ (hqEnd_4 (hqEnd_2 (equivPerm_15 K M σ)) (hqAdd_24 (InfinitePlace M))
          (addMonoidHomMemKerMem _) f) =
        hqEnd_3 (unitsInProof K M σ) (hqGrp_41 M) (unitsGalRestrictMem σ) (ψ f)) ∧
      ∀ f, IsOfFinAddOrder (ψ f) → f = 0 := by
  refine ⟨toAffinePoint_21 (K := K), ?_, ?_⟩
  · intro f
    apply Additive.toMul.injective
    apply Subtype.ext
    change galInProof_10 (K := K) (fun w => (f : InfinitePlace M → ℤ) (equivPerm_15 K M σ w)) =
      unitsInProof K M σ (galInProof_10 (K := K) (f : InfinitePlace M → ℤ))
    rw [galInProof_10, galInProof_10, map_prod]
    simp only [map_zpow, galInfinitePlace]
    symm
    refine Fintype.prod_equiv (MulAction.toPerm σ) _ _ fun w => ?_
    simp [equivPerm_15, MulAction.toPerm_apply]
  · intro f hfin
    have h1 : IsOfFinOrder (galInProof_10 (K := K) (f : InfinitePlace M → ℤ)) := by
      have h0 : IsOfFinOrder (Additive.toMul (toAffinePoint_21 (K := K) f)) :=
        (isOfFinAddOrder_ofMul_iff (x := Additive.toMul (toAffinePoint_21 (K := K) f))).mp hfin
      exact (hqGrp_41 M).subtype.isOfFinOrder h0
    obtain ⟨n, hn, hxn⟩ := h1.exists_pow_eq_one
    have hw : ∀ w' : InfinitePlace M, Real.log (w' ((galInProof_10 (K := K) (f : InfinitePlace M → ℤ) : Mˣ) : M)) = 0 := by
      intro w'
      have hp : w' ((galInProof_10 (K := K) (f : InfinitePlace M → ℤ) : Mˣ) : M) ^ n = 1 := by
        rw [← map_pow, ← Units.val_pow_eq_pow_val, hxn, Units.val_one, map_one]
      rw [(pow_eq_one_iff_of_nonneg (apply_nonneg w' _) hn.ne').mp hp, Real.log_one]
    have hsum : ∑ w, (f : InfinitePlace M → ℤ) w = 0 := f.2
    have hx := xEqZero_38
      (fun w' w => (w'.mult : ℝ) * Real.log (w' ((inlEqOne (K := K) w : Mˣ) : M)))
      (fun w' w h => mul_neg_of_pos_of_neg (by exact_mod_cast InfinitePlace.mult_pos)
        (logInProof_136 w w' h))
      (fun w => by
        obtain ⟨v, hvImpl⟩ := hqGrp_91 (K := K) w
        rw [← hvImpl]
        exact NumberField.Units.sum_mult_mul_log v)
      (fun w => ((f : InfinitePlace M → ℤ) w : ℝ))
      (by exact_mod_cast hsum)
      (fun w' => by
        have h2 := logInProof_133 (K := K) (f : InfinitePlace M → ℤ) w'
        rw [hw w'] at h2
        calc ∑ w, (w'.mult : ℝ) * Real.log (w' ((inlEqOne (K := K) w : Mˣ) : M)) *
              ((f : InfinitePlace M → ℤ) w : ℝ)
            = (w'.mult : ℝ) * ∑ w, ((f : InfinitePlace M → ℤ) w : ℝ) *
              Real.log (w' ((inlEqOne (K := K) w : Mˣ) : M)) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun w _ => by ring
          _ = 0 := by rw [← h2, mul_zero])
    apply Subtype.ext
    funext w
    have := congrFun hx w
    simpa using this
end HQField
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/RangeTorsion.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace HQField
open NumberField NumberField.InfinitePlace HQEnd
variable {M : Type} [Field M] [NumberField M]
private noncomputable def additiveInProof : Additive (𝓞 M)ˣ ≃+ Additive (hqGrp_41 M) :=
  MulEquiv.toAdditive (MonoidHom.ofInjective (f := Units.map (algebraMap (𝓞 M) M : 𝓞 M →* M))
    (Units.map_injective (FaithfulSMul.algebraMap_injective (𝓞 M) M)))
private instance instAdditive : Module.Finite ℤ (Additive (hqGrp_41 M)) :=
  Module.Finite.equiv (additiveInProof (M := M)).toIntLinearEquiv
private theorem finrankEqCard_11 :
    Module.finrank ℤ (Additive (hqGrp_41 M)) = Fintype.card (InfinitePlace M) - 1 := by
  rw [← (additiveInProof (M := M)).toIntLinearEquiv.finrank_eq, NumberField.Units.finrank_eq]
  rfl
theorem torsionAdditive : Finite (AddCommGroup.torsion (Additive (hqGrp_41 M))) := by
  refine Finite.of_injective (β := NumberField.Units.torsion M)
    (fun x => ⟨Additive.toMul ((additiveInProof (M := M)).symm x.1), ?_⟩) ?_
  · have h0 : IsOfFinAddOrder x.1 := x.2
    have h : IsOfFinAddOrder ((additiveInProof (M := M)).symm x.1) :=
      (additiveInProof (M := M)).symm.toAddMonoidHom.isOfFinAddOrder h0
    exact isOfFinAddOrder_ofMul_iff.mp h
  · intro x y hxy
    have h := congrArg (fun z : NumberField.Units.torsion M => Additive.ofMul z.1) hxy
    simp only [ofMul_toMul] at h
    exact Subtype.ext ((additiveInProof (M := M)).symm.injective h)
private theorem finrankEqCard_12 (W : Type) [Fintype W] [Nonempty W] :
    Module.finrank ℤ (hqAdd_24 W) = Fintype.card W - 1 := by
  classical
  let s : (W → ℤ) →ₗ[ℤ] ℤ := (AddMonoidHom.mk' (fun f : W → ℤ => ∑ x, f x) fun f g => by
    simp [Finset.sum_add_distrib]).toIntLinearMap
  have hs : Function.Surjective s := by
    intro n
    obtain ⟨w⟩ := ‹Nonempty W›
    refine ⟨Pi.single w n, ?_⟩
    simp [s]
  have h1 := (LinearMap.ker s).finrank_quotient_add_finrank
  rw [(s.quotKerEquivOfSurjective hs).finrank_eq, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card] at h1
  have hk : (LinearMap.ker s).toAddSubgroup = hqAdd_24 W := by
    ext f
    simp [s, hqAdd_24]
  have e : hqAdd_24 W ≃+ LinearMap.ker s := AddEquiv.addSubgroupCongr hk.symm
  rw [e.toIntLinearEquiv.finrank_eq]
  omega
theorem rangeTorsion (ψ : hqAdd_24 (InfinitePlace M) →+ Additive (hqGrp_41 M))
    (hψ : ∀ f, IsOfFinAddOrder (ψ f) → f = 0) :
    (ψ.range ⊔ AddCommGroup.torsion (Additive (hqGrp_41 M))).FiniteIndex := by
  have hinj : Function.Injective ψ.toIntLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    exact hψ f (by simp only [AddMonoidHom.coe_toIntLinearMap] at hf; rw [hf]; exact IsOfFinAddOrder.zero)
  let N := LinearMap.range ψ.toIntLinearMap
  have hN : Module.finrank ℤ N = Module.finrank ℤ (Additive (hqGrp_41 M)) := by
    rw [← (LinearEquiv.ofInjective _ hinj).finrank_eq, finrankEqCard_12, finrankEqCard_11]
  have hq := N.finrank_quotient_add_finrank
  rw [hN] at hq
  have hq0Impl : Module.finrank ℤ (Additive (hqGrp_41 M) ⧸ N) = 0 := by omega
  have hfin : Finite (Additive (hqGrp_41 M) ⧸ N) :=
    Module.finite_of_fg_torsion _ (Module.finrank_eq_zero_iff_isTorsion.mp hq0Impl)
  have hR : N.toAddSubgroup = ψ.range := by
    ext x
    simp [N]
  have hfin' : Finite (Additive (hqGrp_41 M) ⧸ N.toAddSubgroup) := hfin
  rw [hR] at hfin'
  have : ψ.range.FiniteIndex := (AddSubgroup.finiteIndex_iff_finite_quotient).mpr hfin'
  exact AddSubgroup.finiteIndex_of_le le_sup_left
end HQField
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/FinrankEqCard.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace HQField
open NumberField NumberField.InfinitePlace HQEnd
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
private lemma powIdentity_211 {A : Type*} [AddCommGroup A] (φ : AddMonoid.End A)
    (H : AddSubgroup A) (h : ∀ x ∈ H, φ x ∈ H) (k : ℕ) (x : H) :
    (((hqEnd_4 φ H h) ^ k) x : A) = (φ ^ k) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    calc (((hqEnd_4 φ H h) ^ (k + 1)) x : A)
        = (((hqEnd_4 φ H h) ^ k) (hqEnd_4 φ H h x) : A) := by rw [pow_succ]; rfl
      _ = (φ ^ k) (φ x) := ih _
      _ = (φ ^ (k + 1)) x := by rw [pow_succ]; rfl
private lemma toMulIdentity_2 (σ : Gal(M/K)) (k : ℕ) (x : Additive (hqGrp_41 M)) :
    ((((((hqEnd_3 (unitsInProof K M σ) (hqGrp_41 M) (unitsGalRestrictMem σ)) ^ k) x).toMul :
      hqGrp_41 M) : Mˣ) : M) = (σ ^ k) (((x.toMul : hqGrp_41 M) : Mˣ) : M) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    calc ((((((hqEnd_3 (unitsInProof K M σ) (hqGrp_41 M) (unitsGalRestrictMem σ)) ^ (k + 1)) x).toMul :
          hqGrp_41 M) : Mˣ) : M)
        = ((((((hqEnd_3 (unitsInProof K M σ) (hqGrp_41 M) (unitsGalRestrictMem σ)) ^ k)
            (hqEnd_3 (unitsInProof K M σ) (hqGrp_41 M) (unitsGalRestrictMem σ) x)).toMul :
            hqGrp_41 M) : Mˣ) : M) := by rw [pow_succ]; rfl
      _ = (σ ^ k) (σ (((x.toMul : hqGrp_41 M) : Mˣ) : M)) := ih _
      _ = (σ ^ (k + 1)) (((x.toMul : hqGrp_41 M) : Mˣ) : M) := by rw [pow_succ]; rfl
theorem finrankEqCard_7 (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) :
    hqField (hqEnd_3 (unitsInProof K M σ) (hqGrp_41 M) (unitsGalRestrictMem σ)) (Module.finrank K M) ∧
      hqCardSub (hqEnd_3 (unitsInProof K M σ) (hqGrp_41 M) (unitsGalRestrictMem σ))
        (Module.finrank K M) = (2 ^ (infinitePlaceIsReal_2 K M).card : ℚ) / Module.finrank K M := by
  classical
  set n := Module.finrank K M with denInProof_13
  set σA := hqEnd_3 (unitsInProof K M σ) (hqGrp_41 M) (unitsGalRestrictMem σ) with hMulEqSubMem
  set σS := hqEnd_4 (hqEnd_2 (equivPerm_15 K M σ)) (hqAdd_24 (InfinitePlace M))
    (addMonoidHomMemKerMem _) with ballInProof_13
  have hn : σ ^ n = 1 := by
    rw [denInProof_13, ← IsGalois.card_aut_eq_finrank]
    exact pow_card_eq_one'
  have hA : σA ^ n = 1 := by
    refine AddMonoidHom.ext fun x => ?_
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    exact (toMulIdentity_2 σ n x).trans (by rw [hn]; rfl)
  obtain ⟨ψ, hContinuousOnGt_3, hψ⟩ := fEqZero_24 σ
  set T := AddCommGroup.torsion (Additive (hqGrp_41 M)) with hSubmatrixSucc
  have hT : ∀ x ∈ T, σA x ∈ T := fun x hx => by
    exact AddMonoidHom.isOfFinAddOrder σA hx
  set isOpenBallConvexBall := hqEnd_4 σA T hT with cardInProof_130
  have : Finite T := torsionAdditive
  have hMaxIdentity : isOpenBallConvexBall ^ n = 1 := by
    refine AddMonoidHom.ext fun t => Subtype.ext ?_
    exact (powIdentity_211 σA T hT n t).trans (by rw [hA]; rfl)
  set hqEnd_13 : AddMonoid.End (hqAdd_24 (InfinitePlace M) × T) := AddMonoidHom.prodMap σS isOpenBallConvexBall with hCardIdentity_12
  set Φ : hqAdd_24 (InfinitePlace M) × T →+ Additive (hqGrp_41 M) := ψ.coprod T.subtype with cellsInProof_29
  have hΦ : ∀ p, Φ (hqEnd_13 p) = σA (Φ p) := by
    rintro ⟨f, t⟩
    show ψ (σS f) + ((isOpenBallConvexBall t : T) : Additive (hqGrp_41 M)) = σA (ψ f + (t : Additive (hqGrp_41 M)))
    rw [map_add, hContinuousOnGt_3 f]
    rfl
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨f, t⟩ h
    have h' : ψ f + (t : Additive (hqGrp_41 M)) = 0 := h
    have h1 : ψ f = -(t : Additive (hqGrp_41 M)) := eq_neg_of_add_eq_zero_left h'
    have hf : f = 0 := hψ f (by
      rw [h1]
      have ht : IsOfFinAddOrder (t : Additive (hqGrp_41 M)) := t.2
      exact ht.neg)
    subst hf
    rw [map_zero, zero_add] at h'
    exact Prod.ext rfl (Subtype.ext h')
  set H := Φ.range with idxInProof_2
  have hH : ∀ x ∈ H, σA x ∈ H := by
    rintro _ ⟨p, rfl⟩
    exact ⟨hqEnd_13 p, hΦ p⟩
  set hqEnd_10 := hqEnd_4 σA H hH with quotientAddGroup
  have : H.FiniteIndex := by
    have := rangeTorsion ψ hψ
    refine AddSubgroup.finiteIndex_of_le (H := ψ.range ⊔ T) (sup_le ?_ ?_)
    · rintro _ ⟨f, rfl⟩
      exact ⟨(f, 0), by simp [cellsInProof_29]⟩
    · intro t ht
      exact ⟨(0, ⟨t, ht⟩), by simp [cellsInProof_29]⟩
  obtain ⟨hLogHeightEqBy_16, hMvPolynomialDivisibility⟩ := iffComapAddMonoid σA n hA H hqEnd_10 (fun _ => rfl)
  let e : (hqAdd_24 (InfinitePlace M) × T) ≃+ H := AddMonoidHom.ofInjective hinj
  have he : ∀ a, e (hqEnd_13 a) = hqEnd_10 (e a) := fun a => Subtype.ext (hΦ a)
  obtain ⟨⟨e0⟩, ⟨e1⟩⟩ := submoduleFieldEquiv hqEnd_13 hqEnd_10 n e he
  obtain ⟨⟨p0⟩, ⟨p1⟩⟩ := submoduleFieldEquiv_2 σS isOpenBallConvexBall hqEnd_13 (fun _ => rfl) n
  obtain ⟨⟨hT0Impl, coefficientNormInProof⟩, hLogLePow_13⟩ := oneIdentity_73 isOpenBallConvexBall n hMaxIdentity
  obtain ⟨⟨hS0, hS1⟩, hqS⟩ := infinitePlaceEqCard σ hσ
  let pairIdentity : submoduleField hqEnd_10 n ≃ submoduleField σS n × submoduleField isOpenBallConvexBall n := (e0.symm.trans p0).toEquiv
  let f1 : kerObj hqEnd_10 n ≃ kerObj σS n × kerObj isOpenBallConvexBall n := (e1.symm.trans p1).toEquiv
  have hfH : hqField hqEnd_10 n := ⟨Finite.of_equiv _ pairIdentity.symm, Finite.of_equiv _ f1.symm⟩
  refine ⟨hLogHeightEqBy_16.mp hfH, ?_⟩
  rw [← hMvPolynomialDivisibility, ← hqS]
  have c0 : Nat.card (submoduleField hqEnd_10 n) = Nat.card (submoduleField σS n) * Nat.card (submoduleField isOpenBallConvexBall n) := by
    rw [Nat.card_congr pairIdentity, Nat.card_prod]
  have c1 : Nat.card (kerObj hqEnd_10 n) = Nat.card (kerObj σS n) * Nat.card (kerObj isOpenBallConvexBall n) := by
    rw [Nat.card_congr f1, Nat.card_prod]
  have hd : (Nat.card (kerObj isOpenBallConvexBall n) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := kerObj isOpenBallConvexBall n)).ne'
  have hb : (Nat.card (submoduleField isOpenBallConvexBall n) : ℚ) = Nat.card (kerObj isOpenBallConvexBall n) := (div_eq_one_iff_eq hd).mp hLogLePow_13
  unfold hqCardSub
  rw [c0, c1]
  push_cast
  rw [hb]
  exact mul_div_mul_right _ _ hd
end HQField
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/ArtinReciprocity/OneLeCardIdeal.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
private lemma qDvdDifferentIdeal (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal)
    (hI : Q.inertia Gal(M/K) ≠ ⊥) : Q ∣ differentIdeal (𝓞 K) (𝓞 M) := by
  by_contra h
  have : Algebra.IsUnramifiedAt (𝓞 K) Q := (not_dvd_differentIdeal_iff (A := 𝓞 K)).1 h
  have he : Q.ramificationIdx (𝓞 K) = 1 := Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
  apply hI
  rw [← Subgroup.card_eq_one,
    Ideal.card_inertia_eq_ramificationIdxIn (Q.under (𝓞 K)) Q,
    Ideal.ramificationIdxIn_eq_ramificationIdx (Q.under (𝓞 K)) Q Gal(M/K), he]
theorem finitePlaceIsUnramifiedIn :
    ∃ R : Finset (Ideal (𝓞 K)), ∀ p, p ∈ R ↔ p.IsMaximal ∧ IdealIsMaximalCondition K M p := by
  classical
  have hD : differentIdeal (𝓞 K) (𝓞 M) ≠ 0 := by
    rw [Ideal.zero_eq_bot]; exact differentIdeal_ne_bot
  have hfin : {p : Ideal (𝓞 K) | p.IsMaximal ∧ IdealIsMaximalCondition K M p}.Finite := by
    refine ((Ideal.finite_factors hD).image
      (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 M) => v.asIdeal.under (𝓞 K))).subset ?_
    rintro p ⟨_, Q, hQ, hQp, hI⟩
    refine ⟨⟨Q, hQ.isPrime,
      Ring.ne_bot_of_isMaximal_of_not_isField hQ (RingOfIntegers.not_isField M)⟩, ?_, hQp⟩
    exact qDvdDifferentIdeal Q hQ hI
  exact ⟨hfin.toFinset, fun p => by simp⟩
theorem oneLeCardIdeal (p : Ideal (𝓞 K)) (hp : p.IsMaximal) :
    1 ≤ cardIdeal K M p ∧ cardIdeal K M p ≤ Module.finrank K M := by
  classical
  have hsetImpl : {Q : Ideal (𝓞 M) | Q.IsMaximal ∧ Q.under (𝓞 K) = p} = p.primesOver (𝓞 M) := by
    ext Q
    constructor
    · rintro ⟨hQ, hQp⟩
      exact ⟨hQ.isPrime, ⟨hQp.symm⟩⟩
    · rintro ⟨hQ, hl⟩
      exact ⟨Ideal.IsMaximal.of_liesOver_isMaximal Q p, hl.over.symm⟩
  have hnum : cardIdeal K M p = (p.primesOver (𝓞 M)).ncard := by
    rw [cardIdeal, ← hsetImpl, ← Nat.card_coe_set_eq]
    rfl
  rw [hnum]
  refine ⟨IsDedekindDomain.one_le_primesOver_ncard p (𝓞 M), ?_⟩
  obtain ⟨P, hSubringGtMvPolynomial, hPl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) p
  have H := Ideal.ncard_primesOver_mul_card_inertia_mul_finrank (G := Gal(M/K)) p P
  rw [IsGalois.card_aut_eq_finrank] at H
  rw [← H, mul_assoc]
  refine Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun h0 => ?_)
  rw [mul_assoc, h0, mul_zero] at H
  exact Module.finrank_pos.ne' H.symm
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/FinrankIdentity.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace HQField
open NumberField NumberField.InfinitePlace HQEnd IsDedekindDomain
open scoped Pointwise
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
private lemma qNeBot (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) : Q ≠ ⊥ :=
  Ring.ne_bot_of_isMaximal_of_not_isField hQ (RingOfIntegers.not_isField M)
private noncomputable def htsImpl (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) : HeightOneSpectrum (𝓞 M) :=
  ⟨Q, hQ.isPrime, qNeBot Q hQ⟩
private lemma valuationOfNeZeroEqOne_2 (v : HeightOneSpectrum (𝓞 M)) (x : Mˣ)
    (hx : x ∈ hqGrp_20 M v.asIdeal 0) : v.valuationOfNeZero x = 1 := by
  have := v.isPrime
  rw [powIff] at hx
  obtain ⟨a, b, ha, hb, he, -⟩ := hx
  rw [← WithZero.coe_inj, HeightOneSpectrum.valuationOfNeZero_eq, WithZero.coe_one]
  have h1 : v.valuation M (algebraMap (𝓞 M) M a) = 1 :=
    (HeightOneSpectrum.valuation_eq_one_iff_notMem _).2 ha
  have h2 : v.valuation M (algebraMap (𝓞 M) M b) = 1 :=
    (HeightOneSpectrum.valuation_eq_one_iff_notMem _).2 hb
  have h3 := congrArg (v.valuation M) he
  rw [map_mul] at h3
  change _ * v.valuation M (algebraMap (𝓞 M) M b) = v.valuation M (algebraMap (𝓞 M) M a) at h3
  rw [h1, h2, mul_one] at h3
  exact h3
private lemma xMembership_46 (x : Mˣ)
    (h : ∀ v : HeightOneSpectrum (𝓞 M), v.valuationOfNeZero x = 1) : x ∈ hqGrp_41 M := by
  have hvImpl : ∀ v : HeightOneSpectrum (𝓞 M), v.valuation M (x : M) = 1 := fun v => by
    rw [← HeightOneSpectrum.valuationOfNeZero_eq, h v, WithZero.coe_one]
  have hv' : ∀ v : HeightOneSpectrum (𝓞 M), v.valuation M ((x⁻¹ : Mˣ) : M) = 1 := fun v => by
    rw [← HeightOneSpectrum.valuationOfNeZero_eq, map_inv, h v, inv_one, WithZero.coe_one]
  obtain ⟨a, ha⟩ :=
    HeightOneSpectrum.mem_integers_of_valuation_le_one M (x : M) fun v => (hvImpl v).le
  obtain ⟨b, hb⟩ :=
    HeightOneSpectrum.mem_integers_of_valuation_le_one M ((x⁻¹ : Mˣ) : M) fun v => (hv' v).le
  have hab : a * b = 1 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 M) M
    rw [map_mul, ha, hb, map_one, Units.mul_inv]
  refine ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, ?_⟩
  ext
  exact ha
private lemma valuationOfNeZeroEqOne (v : HeightOneSpectrum (𝓞 M)) (x : Mˣ) (hx : x ∈ hqGrp_41 M) :
    v.valuationOfNeZero x = 1 := by
  obtain ⟨u, rfl⟩ := hx
  exact HeightOneSpectrum.valuation_of_unit_eq v u
omit [NumberField K] [IsGalois K M] in
private lemma intValuationIdentity_3 (σ : Gal(M/K)) (v w : HeightOneSpectrum (𝓞 M))
    (hw : w.asIdeal = σ • v.asIdeal) (r : 𝓞 M) :
    w.intValuation (σ • r) = v.intValuation r := by
  by_cases hr : r = 0
  · subst hr; simp
  have hr' : σ • r ≠ 0 := (smul_eq_zero_iff_eq σ).not.mpr hr
  have key : ∀ n : ℕ, w.intValuation (σ • r) ≤ WithZero.exp (-(n : ℤ)) ↔
      v.intValuation r ≤ WithZero.exp (-(n : ℤ)) := by
    intro n
    rw [HeightOneSpectrum.intValuation_le_pow_iff_mem, HeightOneSpectrum.intValuation_le_pow_iff_mem,
      hw, ← smul_pow', Ideal.smul_mem_pointwise_smul_iff]
  rw [w.intValuation_eq_exp_neg_multiplicity hr', v.intValuation_eq_exp_neg_multiplicity hr] at key ⊢
  have h1 := (key (multiplicity v.asIdeal (Ideal.span {r}))).2 le_rfl
  have h2 := (key (multiplicity w.asIdeal (Ideal.span {σ • r}))).1 le_rfl
  rw [WithZero.exp_le_exp] at h1 h2
  rw [le_antisymm h1 h2]
omit [NumberField K] [IsGalois K M] in
private lemma algebraMapIdentity_12 (σ : Gal(M/K)) (v w : HeightOneSpectrum (𝓞 M))
    (hw : w.asIdeal = σ • v.asIdeal) (x : Mˣ) :
    w.valuationOfNeZero (unitsInProof K M σ x) = v.valuationOfNeZero x := by
  rw [← WithZero.coe_inj, HeightOneSpectrum.valuationOfNeZero_eq,
    HeightOneSpectrum.valuationOfNeZero_eq]
  obtain ⟨a, b, -, he⟩ := IsFractionRing.div_surjective (𝓞 M) (x : M)
  have hσ : ((unitsInProof K M σ x : Mˣ) : M) =
      algebraMap (𝓞 M) M (σ • a) / algebraMap (𝓞 M) M (σ • b) := by
    change σ (x : M) = _
    rw [← he, map_div₀]
    rfl
  rw [hσ, ← he, map_div₀, map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, intValuationIdentity_3 σ v w hw a, intValuationIdentity_3 σ v w hw b]
private lemma finiteIndexInProof_12 {X : Type*} [Fintype X] [DecidableEq X]
    (R : AddSubgroup (X → ℤ)) (c : X → ℤ) (hc : ∀ x, c x ≠ 0)
    (hR : ∀ x, (Pi.single x (c x) : X → ℤ) ∈ R) : R.FiniteIndex := by
  set N : ℤ := ∏ x, c x with hN
  have inlInr : N ≠ 0 := Finset.prod_ne_zero_iff.2 fun x _ => hc x
  have hmem : ∀ f : X → ℤ, (fun x => N * f x) ∈ R := by
    intro f
    have he : (fun x => N * f x) = ∑ x, (Pi.single x (N * f x) : X → ℤ) := by
      ext y
      simp [Finset.sum_apply, Pi.single_apply]
    rw [he]
    refine AddSubgroup.sum_mem _ fun x _ => ?_
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem c (Finset.mem_univ x)
    have hs : (Pi.single x (N * f x) : X → ℤ) = (k * f x) • (Pi.single x (c x) : X → ℤ) := by
      rw [hN, hk]
      ext y
      by_cases hy : y = x
      · subst hy; simp; ring
      · simp [Pi.single_apply, hy]
    rw [hs]
    exact AddSubgroup.zsmul_mem _ (hR x) _
  have hsurj : Function.Surjective
      (fun g : X → Fin N.natAbs => (QuotientAddGroup.mk (fun x => ((g x : ℕ) : ℤ)) :
        (X → ℤ) ⧸ R)) := by
    intro q
    obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective q
    refine ⟨fun x => ⟨(f x % N).toNat, ?_⟩, ?_⟩
    · have h1 := Int.emod_nonneg (f x) inlInr
      have h2 := Int.emod_lt (f x) inlInr
      omega
    · rw [QuotientAddGroup.eq]
      have he : -(fun x => (((f x % N).toNat : ℕ) : ℤ)) + f = fun x => N * (f x / N) := by
        ext x
        have h1 := Int.emod_nonneg (f x) inlInr
        have h2 := Int.emod_def (f x) N
        simp only [Pi.add_apply, Pi.neg_apply, Int.toNat_of_nonneg h1]
        linarith
      rw [he]
      exact hmem _
  have : Finite ((X → ℤ) ⧸ R) := Finite.of_surjective _ hsurj
  exact AddSubgroup.finiteIndex_of_finite_quotient
private lemma iffOfEquivToEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (σA : AddMonoid.End A) (hqEnd_9 : AddMonoid.End B) (n : ℕ) (e : A ≃+ B)
    (he : ∀ a, e (σA a) = hqEnd_9 (e a)) :
    (hqField σA n ↔ hqField hqEnd_9 n) ∧ hqCardSub σA n = hqCardSub hqEnd_9 n := by
  obtain ⟨⟨e0⟩, ⟨e1⟩⟩ := submoduleFieldEquiv σA hqEnd_9 n e he
  refine ⟨⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩, ?_⟩
  · have := h.1; exact Finite.of_equiv _ e0.toEquiv
  · have := h.2; exact Finite.of_equiv _ e1.toEquiv
  · have := h.1; exact Finite.of_equiv _ e0.toEquiv.symm
  · have := h.2; exact Finite.of_equiv _ e1.toEquiv.symm
  · unfold hqCardSub
    rw [Nat.card_congr e0.toEquiv, Nat.card_congr e1.toEquiv]
private lemma appIdentity_2 (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) :
    ∃ a : 𝓞 M, a ≠ 0 ∧ a ∈ Q ∧ ∀ Q' : Ideal (𝓞 M), Q'.IsPrime → Q' ≠ Q → a ∉ Q' := by
  have hAevalGtElim : Q ∈ nonZeroDivisors (Ideal (𝓞 M)) := mem_nonZeroDivisors_of_ne_zero (qNeBot Q hQ)
  obtain ⟨k, hk, hpowImpl⟩ := (isOfFinOrder_of_finite (ClassGroup.mk0 ⟨Q, hAevalGtElim⟩)).exists_pow_eq_one
  have realInProof_53 : Q ^ k ≠ ⊥ := pow_ne_zero k (qNeBot Q hQ)
  have hNonZeroDivisorsEqMemNonZero : Q ^ k ∈ nonZeroDivisors (Ideal (𝓞 M)) := mem_nonZeroDivisors_of_ne_zero realInProof_53
  have hJImpl : (⟨Q ^ k, hNonZeroDivisorsEqMemNonZero⟩ : nonZeroDivisors (Ideal (𝓞 M))) = ⟨Q, hAevalGtElim⟩ ^ k :=
    Subtype.ext (by simp)
  have hmkImpl : ClassGroup.mk0 (⟨Q ^ k, hNonZeroDivisorsEqMemNonZero⟩ : nonZeroDivisors (Ideal (𝓞 M))) = 1 := by
    rw [hJImpl, map_pow, hpowImpl]
  obtain ⟨a, ha⟩ := ((ClassGroup.mk0_eq_one_iff hNonZeroDivisorsEqMemNonZero).1 hmkImpl).principal
  have ha' : Q ^ k = Ideal.span {a} := ha
  refine ⟨a, ?_, ?_, ?_⟩
  · rintro rfl
    apply realInProof_53
    rw [ha', Ideal.span_singleton_eq_bot]
  · have : a ∈ Q ^ k := by rw [ha']; exact Ideal.mem_span_singleton_self a
    exact Ideal.pow_le_self hk.ne' this
  · intro Q' hQ' hNeInProof hmem
    have hle : Q ^ k ≤ Q' := by rw [ha', Ideal.span_le, Set.singleton_subset_iff]; exact hmem
    exact hNeInProof (hQ.eq_of_le hQ'.ne_top (hQ'.le_of_pow_le hle)).symm
private abbrev IdealIsMaximalCarrier (K M : Type) [Field K] [Field M] [NumberField M] [Algebra K M]
    (S : Finset (Ideal (𝓞 K))) : Type :=
  {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) ∈ S}
omit [NumberField K] [NumberField M] [IsGalois K M] in
private lemma isMaximalInProof_3 (σ : Gal(M/K)) (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) :
    (σ • Q).IsMaximal := by
  rw [Ideal.pointwise_smul_eq_comap]
  exact Ideal.comap_isMaximal_of_surjective _ (RingEquiv.surjective _)
private lemma underIdentity (σ : Gal(M/K)) (Q : Ideal (𝓞 M)) :
    (σ • Q).under (𝓞 K) = Q.under (𝓞 K) := by
  ext r
  rw [Ideal.under_def, Ideal.under_def, Ideal.mem_comap, Ideal.mem_comap,
    Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_algebraMap]
omit [NumberField K] [IsGalois K M] in
private lemma idealIsMaximal_3 (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal) :
    Finite (IdealIsMaximalCarrier K M S) := by
  have hsub : {Q : Ideal (𝓞 M) | Q.IsMaximal ∧ Q.under (𝓞 K) ∈ S} ⊆
      ⋃ p ∈ (S : Set (Ideal (𝓞 K))), p.primesOver (𝓞 M) := by
    rintro Q ⟨hQ, hAddLeS⟩
    exact Set.mem_biUnion (x := Q.under (𝓞 K)) hAddLeS ⟨hQ.isPrime, ⟨rfl⟩⟩
  have hfin : (⋃ p ∈ (S : Set (Ideal (𝓞 K))), p.primesOver (𝓞 M)).Finite :=
    S.finite_toSet.biUnion fun p hp => by
      have := hS p hp
      exact IsDedekindDomain.primesOver_finite p (𝓞 M)
  exact (hfin.subset hsub).to_subtype
private lemma finrankDivisibility (p : Ideal (𝓞 K)) (hp : p.IsMaximal) :
    cardIdeal K M p ∣ Module.finrank K M := by
  have hsetImpl : {Q : Ideal (𝓞 M) | Q.IsMaximal ∧ Q.under (𝓞 K) = p} = p.primesOver (𝓞 M) := by
    ext Q
    constructor
    · rintro ⟨hQ, hQp⟩
      exact ⟨hQ.isPrime, ⟨hQp.symm⟩⟩
    · rintro ⟨hQ, hl⟩
      exact ⟨Ideal.IsMaximal.of_liesOver_isMaximal Q p, hl.over.symm⟩
  have hnum : cardIdeal K M p = (p.primesOver (𝓞 M)).ncard := by
    rw [cardIdeal, ← hsetImpl, ← Nat.card_coe_set_eq]
    rfl
  rw [hnum, ← IsGalois.card_aut_eq_finrank,
    ← Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p (𝓞 M) Gal(M/K)]
  exact Dvd.intro _ rfl
private noncomputable def equivPerm_52 (S : Finset (Ideal (𝓞 K))) (σ : Gal(M/K)) :
    Equiv.Perm (IdealIsMaximalCarrier K M S) where
  toFun Q := ⟨σ⁻¹ • Q.1, isMaximalInProof_3 σ⁻¹ Q.1 Q.2.1, by rw [underIdentity]; exact Q.2.2⟩
  invFun Q := ⟨σ • Q.1, isMaximalInProof_3 σ Q.1 Q.2.1, by rw [underIdentity]; exact Q.2.2⟩
  left_inv Q := Subtype.ext (smul_inv_smul σ Q.1)
  right_inv Q := Subtype.ext (inv_smul_smul σ Q.1)
private lemma equivPermEqPow_12 (S : Finset (Ideal (𝓞 K))) (σ : Gal(M/K)) (i : ℕ) (Q : IdealIsMaximalCarrier K M S) :
    ((equivPerm_52 S σ ^ i) Q).1 = (σ⁻¹ ^ i) • Q.1 := by
  induction i generalizing Q with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih, pow_succ, mul_smul]
    rfl
theorem finrankIdentity_53 (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) (S : Finset (Ideal (𝓞 K)))
    (hS : ∀ p ∈ S, p.IsMaximal) :
    hqField (A := Additive (hqGrp_45 K M S ⧸ (hqGrp_41 M).subgroupOf (hqGrp_45 K M S))) (hqEnd_7 (unitsInProof K M σ) (hqGrp_45 K M S) (hqGrp_41 M) (subgroupMemIInfMem S σ)
        (unitsGalRestrictMem σ)) (Module.finrank K M) ∧
      hqCardSub (A := Additive (hqGrp_45 K M S ⧸ (hqGrp_41 M).subgroupOf (hqGrp_45 K M S))) (hqEnd_7 (unitsInProof K M σ) (hqGrp_45 K M S) (hqGrp_41 M) (subgroupMemIInfMem S σ)
        (unitsGalRestrictMem σ)) (Module.finrank K M) =
        ((∏ p ∈ S, Module.finrank K M / cardIdeal K M p : ℕ) : ℚ) := by
  classical
  have hn : 0 < Module.finrank K M := Module.finrank_pos
  have : Finite (IdealIsMaximalCarrier K M S) := idealIsMaximal_3 S hS
  have : Fintype (IdealIsMaximalCarrier K M S) := Fintype.ofFinite _
  have hkerImpl : ∀ Q : IdealIsMaximalCarrier K M S, (hqGrp_41 M).subgroupOf (hqGrp_45 K M S) ≤
      ((htsImpl Q.1 Q.2.1).valuationOfNeZero.comp (hqGrp_45 K M S).subtype).ker := by
    intro Q x hx
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
    exact valuationOfNeZeroEqOne _ _ (Subgroup.mem_subgroupOf.1 hx)
  let L : IdealIsMaximalCarrier K M S → (hqGrp_45 K M S ⧸ (hqGrp_41 M).subgroupOf (hqGrp_45 K M S) →*
      Multiplicative ℤ) := fun Q => QuotientGroup.lift _ _ (hkerImpl Q)
  let F : Additive (hqGrp_45 K M S ⧸ (hqGrp_41 M).subgroupOf (hqGrp_45 K M S)) →+
      (IdealIsMaximalCarrier K M S → ℤ) :=
    { toFun := fun q Q => Multiplicative.toAdd (L Q (Additive.toMul q))
      map_zero' := by funext Q; simp
      map_add' := by intro a b; funext Q; simp [toMul_add] }
  have hInjOnGtElimInr : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (Additive.toMul q)
    have hq' : q = Additive.ofMul (QuotientGroup.mk y) := by rw [hy]; rfl
    subst hq'
    rw [← ofMul_one]
    congr 1
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    apply xMembership_46
    intro v
    by_cases hvSImpl : v.asIdeal.under (𝓞 K) ∈ S
    · have h0 := congrFun hq ⟨v.asIdeal, v.isMaximal, hvSImpl⟩
      exact toAdd_eq_zero.1 h0
    · have hy2 := y.2
      simp only [hqGrp_45, Subgroup.mem_iInf] at hy2
      exact valuationOfNeZeroEqOne_2 v _ (hy2 v.asIdeal ⟨v.isMaximal, hvSImpl⟩)
  have hequiv : ∀ q, F (hqEnd_7 (unitsInProof K M σ) (hqGrp_45 K M S) (hqGrp_41 M)
      (subgroupMemIInfMem S σ) (unitsGalRestrictMem σ) q) = hqEnd_2 (equivPerm_52 S σ) (F q) := by
    intro q
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (Additive.toMul q)
    have hq' : q = Additive.ofMul (QuotientGroup.mk y) := by rw [hy]; rfl
    subst hq'
    funext Q
    exact congrArg Multiplicative.toAdd (algebraMapIdentity_12 σ (htsImpl (σ⁻¹ • Q.1) (isMaximalInProof_3 σ⁻¹ Q.1 Q.2.1))
      (htsImpl Q.1 Q.2.1) (smul_inv_smul σ Q.1).symm (y : Mˣ))
  let rangeF := AddMonoidHom.range (G := Additive (hqGrp_45 K M S ⧸ (hqGrp_41 M).subgroupOf (hqGrp_45 K M S))) (N := IdealIsMaximalCarrier K M S → ℤ) F
  have hR : ∀ f ∈ rangeF, hqEnd_2 (equivPerm_52 S σ) f ∈ rangeF := by
    rintro _ ⟨q, rfl⟩
    exact ⟨_, hequiv q⟩
  let e := AddMonoidHom.ofInjective (G := Additive (hqGrp_45 K M S ⧸ (hqGrp_41 M).subgroupOf (hqGrp_45 K M S))) (N := IdealIsMaximalCarrier K M S → ℤ) (f := F) hInjOnGtElimInr
  have he : ∀ a, e (hqEnd_7 (unitsInProof K M σ) (hqGrp_45 K M S) (hqGrp_41 M)
      (subgroupMemIInfMem S σ) (unitsGalRestrictMem σ) a) =
        hqEnd_4 (hqEnd_2 (equivPerm_52 S σ)) rangeF hR (e a) := fun a =>
    Subtype.ext (hequiv a)
  have hfi : rangeF.FiniteIndex := by
    choose a ha0 fixInProof_2 appIdentity_66 using fun Q : IdealIsMaximalCarrier K M S => appIdentity_2 Q.1 Q.2.1
    have hNeInProof : ∀ Q, algebraMap (𝓞 M) M (a Q) ≠ 0 := fun Q =>
      (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 M) M)).2 (ha0 Q)
    let u : IdealIsMaximalCarrier K M S → Mˣ := fun Q => Units.mk0 _ (hNeInProof Q)
    have hValuationBound : ∀ (Q : IdealIsMaximalCarrier K M S) (v : HeightOneSpectrum (𝓞 M)), v.asIdeal ≠ Q.1 →
        v.valuationOfNeZero (u Q) = 1 := by
      intro Q v hvImpl
      rw [← WithZero.coe_inj, HeightOneSpectrum.valuationOfNeZero_eq, Units.val_mk0,
        WithZero.coe_one]
      exact (HeightOneSpectrum.valuation_eq_one_iff_notMem _).2 (appIdentity_66 Q v.asIdeal v.isPrime hvImpl)
    have hval2 : ∀ Q : IdealIsMaximalCarrier K M S, (htsImpl Q.1 Q.2.1).valuationOfNeZero (u Q) ≠ 1 := by
      intro Q h
      have h' := congrArg (fun t : Multiplicative ℤ => (t : WithZero (Multiplicative ℤ))) h
      simp only [HeightOneSpectrum.valuationOfNeZero_eq, Units.val_mk0, WithZero.coe_one, u] at h'
      have hlt : (htsImpl Q.1 Q.2.1).valuation M (algebraMap (𝓞 M) M (a Q)) < 1 :=
        (HeightOneSpectrum.valuation_lt_one_iff_mem _ _).2 (fixInProof_2 Q)
      rw [h'] at hlt
      exact lt_irrefl _ hlt
    have humem : ∀ Q, u Q ∈ hqGrp_45 K M S := by
      intro Q
      simp only [hqGrp_45, Subgroup.mem_iInf]
      rintro Q' ⟨hMvPolynomialIdentity_31, hByIdentity_134⟩
      have hne' : Q' ≠ Q.1 := fun h => hByIdentity_134 (h ▸ Q.2.2)
      exact Subgroup.subset_closure ⟨a Q, 1, appIdentity_66 Q Q' hMvPolynomialIdentity_31.isPrime hne',
        (Ideal.ne_top_iff_one _).1 hMvPolynomialIdentity_31.ne_top, by simp [u], by simp⟩
    let c : IdealIsMaximalCarrier K M S → ℤ := fun Q =>
      Multiplicative.toAdd ((htsImpl Q.1 Q.2.1).valuationOfNeZero (u Q))
    refine finiteIndexInProof_12 rangeF c (fun Q h => hval2 Q (toAdd_eq_zero.1 h)) fun Q => ?_
    refine ⟨Additive.ofMul (QuotientGroup.mk ⟨u Q, humem Q⟩), ?_⟩
    funext Q'
    by_cases h : Q' = Q
    · subst h
      rw [Pi.single_eq_same]
      rfl
    · rw [Pi.single_eq_of_ne h]
      exact toAdd_eq_zero.2 (hValuationBound Q (htsImpl Q'.1 Q'.2.1) fun e => h (Subtype.ext e))
  let c' : IdealIsMaximalCarrier K M S → S := fun Q => ⟨Q.1.under (𝓞 K), Q.2.2⟩
  have hc' : ∀ Q, c' (equivPerm_52 S σ Q) = c' Q := fun Q => Subtype.ext (underIdentity σ⁻¹ Q.1)
  have hRingHomIdentity_6 : equivPerm_52 S σ ^ Module.finrank K M = 1 := by
    have hOrderOfIdentity : σ ^ Module.finrank K M = 1 := by
      rw [← IsGalois.card_aut_eq_finrank]
      exact pow_card_eq_one'
    ext Q
    rw [equivPermEqPow_12, inv_pow, hOrderOfIdentity, inv_one, one_smul]
    rfl
  have hsurj : Function.Surjective c' := by
    intro p
    have := hS p.1 p.2
    obtain ⟨P, hSubringGtMvPolynomial, hPl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) p.1
    exact ⟨⟨P, hSubringGtMvPolynomial, by rw [← hPl.over]; exact p.2⟩, Subtype.ext hPl.over.symm⟩
  have htrans : ∀ Q Q', c' Q = c' Q' → ∃ i : ℕ, (equivPerm_52 S σ ^ i) Q = Q' := by
    intro Q Q' hQQ'
    have hu : Q.1.under (𝓞 K) = Q'.1.under (𝓞 K) := congrArg Subtype.val hQQ'
    have := Q.2.1.isPrime
    have := Q'.2.1.isPrime
    have : Q.1.LiesOver (Q.1.under (𝓞 K)) := ⟨rfl⟩
    have : Q'.1.LiesOver (Q.1.under (𝓞 K)) := ⟨hu⟩
    obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (Q.1.under (𝓞 K)) Q.1 Q'.1 Gal(M/K)
    have hSubgroupIdentity : τ ∈ Subgroup.zpowers σ⁻¹ := by rw [Subgroup.zpowers_inv]; exact hσ τ
    obtain ⟨i, hi⟩ := (Submonoid.mem_powers_iff _ _).1 (mem_powers_iff_mem_zpowers.2 hSubgroupIdentity)
    exact ⟨i, Subtype.ext (by rw [equivPermEqPow_12, hi, hτ])⟩
  have hSLeUniv : ∀ p : S, Nat.card {Q : IdealIsMaximalCarrier K M S // c' Q = p} = cardIdeal K M p.1 := by
    intro p
    rw [cardIdeal]
    exact Nat.card_congr
      { toFun := fun Q => ⟨Q.1.1, Q.1.2.1, congrArg Subtype.val Q.2⟩
        invFun := fun Q => ⟨⟨Q.1, Q.2.1, by rw [Q.2.2]; exact p.2⟩, Subtype.ext Q.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  obtain ⟨hEquivPermFinrank, hFiniteDimensionalIdentity_7, hKaehlerDifferential⟩ := powEqCard_4 (equivPerm_52 S σ) (Module.finrank K M) hn hRingHomIdentity_6 c' hc'
    hsurj htrans
  have hEquivPermIdentity_10 := iffComapAddMonoid (hqEnd_2 (equivPerm_52 S σ)) (Module.finrank K M) hEquivPermFinrank rangeF
    (hqEnd_4 (hqEnd_2 (equivPerm_52 S σ)) rangeF hR) (fun _ => rfl)
  have hcong := iffOfEquivToEquiv
    (A := Additive (hqGrp_45 K M S ⧸ (hqGrp_41 M).subgroupOf (hqGrp_45 K M S))) (B := ↥rangeF)
    (hqEnd_7 (unitsInProof K M σ) (hqGrp_45 K M S) (hqGrp_41 M)
      (subgroupMemIInfMem S σ) (unitsGalRestrictMem σ))
    (hqEnd_4 (hqEnd_2 (equivPerm_52 S σ)) rangeF hR) (Module.finrank K M) e he
  refine ⟨hcong.1.2 (hEquivPermIdentity_10.1.2 hFiniteDimensionalIdentity_7), ?_⟩
  rw [hcong.2, hEquivPermIdentity_10.2, hKaehlerDifferential, Nat.cast_prod, ← Finset.prod_coe_sort S]
  refine Finset.prod_congr rfl fun p _ => ?_
  have hp := hS p.1 p.2
  rw [hSLeUniv p, Nat.cast_div (finrankDivisibility p.1 hp)]
  exact_mod_cast (Nat.pos_of_ne_zero (by have := (oneLeCardIdeal (M := M) p.1 hp).1; omega)).ne'
end HQField
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/FinrankIdentity2.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace HQField
open NumberField NumberField.InfinitePlace HQEnd
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
private theorem exactMiddle {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (σA : AddMonoid.End A) (hqEnd_9 : AddMonoid.End B) (hqEnd_11 : AddMonoid.End C)
    (n : ℕ) (f : A →+ B) (g : B →+ C) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) (hfσ : ∀ a, f (σA a) = hqEnd_9 (f a))
    (finiteIndexInProof_21 : ∀ b, g (hqEnd_9 b) = hqEnd_11 (g b)) (hB : hqEnd_9 ^ n = 1)
    (u v : ℚ) (ha : hqField σA n ∧ hqCardSub σA n = u / n)
    (hc : hqField hqEnd_11 n ∧ hqCardSub hqEnd_11 n = v) :
    hqField hqEnd_9 n ∧ hqCardSub hqEnd_9 n = v * u / n := by
  have hA : σA ^ n = 1 := by
    refine AddMonoidHom.ext fun a => hf ?_
    change f ((⇑σA)^[n] a) = f a
    rw [(Function.Semiconj.iterate_right (f := f) hfσ (n)) a]
    change (hqEnd_9 ^ n) (f a) = f a
    rw [hB]
    rfl
  have hC : hqEnd_11 ^ n = 1 := by
    refine AddMonoidHom.ext fun c => ?_
    obtain ⟨b, rfl⟩ := hg c
    change (⇑hqEnd_11)^[n] (g b) = g b
    rw [← (Function.Semiconj.iterate_right (f := g) finiteIndexInProof_21 (n)) b]
    change g ((hqEnd_9 ^ n) b) = g b
    rw [hB]
    rfl
  obtain ⟨h, he⟩ := (mulIdentity_185 σA hqEnd_9 hqEnd_11 n f g hf hg hfg hfσ
    finiteIndexInProof_21 hA hB hC).1 ha.1 hc.1
  exact ⟨h, he.trans (by rw [ha.2, hc.2]; ring)⟩

private theorem nestedExact {G : Type*} [CommGroup G]
    (N H : Subgroup G) (hle : N ≤ H) :
    Function.Exact (MonoidHom.toAdditive (Subgroup.inclusion hle))
      (MonoidHom.toAdditive (QuotientGroup.mk' (N.subgroupOf H))) := by
  intro y
  change QuotientGroup.mk' (N.subgroupOf H) (Additive.toMul y) = 1 ↔ _
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  constructor
  · intro h
    exact ⟨Additive.ofMul ⟨_, h⟩, rfl⟩
  · rintro ⟨a, rfl⟩
    exact (Additive.toMul a).2

private theorem ratioOnSubgroup {G : Type*} [CommGroup G]
    (φ : G →* G) (N H : Subgroup G) (hle : N ≤ H)
    (hN : ∀ x ∈ N, φ x ∈ N) (hH : ∀ x ∈ H, φ x ∈ H)
    (n : ℕ) (u v : ℚ) (hB : hqEnd_3 φ H hH ^ n = 1)
    (ha : hqField (hqEnd_3 φ N hN) n ∧ hqCardSub (hqEnd_3 φ N hN) n = u / n)
    (hc : hqField (A := Additive (H ⧸ N.subgroupOf H)) (hqEnd_7 φ H N hH hN) n ∧
      hqCardSub (A := Additive (H ⧸ N.subgroupOf H)) (hqEnd_7 φ H N hH hN) n = v) :
    hqField (hqEnd_3 φ H hH) n ∧ hqCardSub (hqEnd_3 φ H hH) n = v * u / n := by
  let f : Additive N →+ Additive H := MonoidHom.toAdditive (Subgroup.inclusion hle)
  let g : Additive H →+ Additive (H ⧸ N.subgroupOf H) :=
    MonoidHom.toAdditive (QuotientGroup.mk' (N.subgroupOf H))
  have hf : Function.Injective f := fun a b h => Subgroup.inclusion_injective hle h
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨b, hb⟩ := QuotientGroup.mk'_surjective (N.subgroupOf H) (Additive.toMul y)
    exact ⟨Additive.ofMul b, hb⟩
  exact exactMiddle (A := Additive N) (B := Additive H) (C := Additive (H ⧸ N.subgroupOf H))
    (hqEnd_3 φ N hN) (hqEnd_3 φ H hH) (hqEnd_7 φ H N hH hN)
    n f g hf hg (nestedExact N H hle) (fun _ => rfl) (fun _ => rfl) hB u v ha hc

private theorem unitsRestrictedPower (σ : Gal(M/K)) (H : Subgroup Mˣ)
    (hH : ∀ x ∈ H, unitsInProof K M σ x ∈ H) :
    hqEnd_3 (unitsInProof K M σ) H hH ^ Module.finrank K M = 1 := by
  classical
  have hOrderOfIdentity : σ ^ Module.finrank K M = 1 := by
    rw [← IsGalois.card_aut_eq_finrank]
    exact pow_card_eq_one'
  let hqEnd_9 := hqEnd_3 (unitsInProof K M σ) H hH
  have hiterImpl : ∀ (k : ℕ) (b : Additive (H)),
      ((Additive.toMul ((⇑hqEnd_9)^[k] b) : H) : Mˣ) =
        unitsInProof K M (σ ^ k) (Additive.toMul b : H) := by
    intro k b
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      change unitsInProof K M σ ((Additive.toMul ((⇑hqEnd_9)^[k] b) : H) : Mˣ) = _
      rw [ih]
      rfl
  have hB : hqEnd_9 ^ Module.finrank K M = 1 := by
    refine AddMonoidHom.ext fun b => ?_
    change (⇑hqEnd_9)^[Module.finrank K M] b = b
    apply Additive.toMul.injective
    apply Subtype.ext
    rw [hiterImpl, hOrderOfIdentity]
    rfl
  exact hB

set_option maxHeartbeats 800000 in
theorem finrankIdentity_42 (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal) :
    hqField (hqEnd_3 (unitsInProof K M σ) (hqGrp_45 K M S) (subgroupMemIInfMem S σ)) (Module.finrank K M) ∧
      hqCardSub (hqEnd_3 (unitsInProof K M σ) (hqGrp_45 K M S) (subgroupMemIInfMem S σ)) (Module.finrank K M) =
        ((∏ p ∈ S, Module.finrank K M / cardIdeal K M p : ℕ) : ℚ) * 2 ^ (infinitePlaceIsReal_2 K M).card /
          Module.finrank K M := by
  exact ratioOnSubgroup (G := Mˣ) (unitsInProof K M σ) (hqGrp_41 M) (hqGrp_45 K M S)
    (subgroupMemIInfLe S) (unitsGalRestrictMem σ) (subgroupMemIInfMem S σ)
    (Module.finrank K M) (2 ^ (infinitePlaceIsReal_2 K M).card)
    ((∏ p ∈ S, Module.finrank K M / cardIdeal K M p : ℕ) : ℚ)
    (unitsRestrictedPower σ (hqGrp_45 K M S) (subgroupMemIInfMem S σ))
    (finrankEqCard_7 σ hσ) (finrankIdentity_53 σ hσ S hS)
end HQField
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/KummerIndexBounds/SubgroupIffFractionalIdeal.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace HQField
open NumberField IsDedekindDomain
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
private lemma hqFracId_11 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : 𝓞 F) :
    FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F)) =
      FractionalIdeal.count F v ((Ideal.span {x} : Ideal (𝓞 F)) :
        FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := by
  rw [FractionalIdeal.coeIdeal_span_singleton]
private lemma fractionalIdealNonneg {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : 𝓞 F) :
    0 ≤ FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F)) := by
  rw [hqFracId_11]
  exact FractionalIdeal.count_coe_nonneg F v _
private lemma asIdealIffFractionalIdeal {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (k : ℕ) (x : 𝓞 F) (hx : x ≠ 0) :
    x ∈ v.asIdeal ^ k ↔
      (k : ℤ) ≤ FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F)) := by
  classical
  have hspanImpl : (Ideal.span {x} : Ideal (𝓞 F)) ≠ 0 := by simp [hx]
  rw [hqFracId_11, FractionalIdeal.count_coe F v hspanImpl, Nat.cast_le,
    ← Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr hspanImpl) v.associates_irreducible,
    ← Associates.mk_pow, Associates.mk_le_mk_iff_dvd, Ideal.dvd_span_singleton]
private lemma hqFracId_10 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (b c : F) (hb : b ≠ 0) (hc : c ≠ 0) :
    FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (b * c)) =
      FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) b) +
      FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) c) := by
  rw [← FractionalIdeal.spanSingleton_mul_spanSingleton,
    FractionalIdeal.count_mul F v (by rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff])
      (by rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff])]
private lemma fractionalIdealIffAsIdeal {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : 𝓞 F) (hx : x ≠ 0) :
    FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F)) = 0 ↔
      x ∉ v.asIdeal := by
  have h1 := asIdealIffFractionalIdeal v 1 x hx
  rw [pow_one] at h1
  have h0 := fractionalIdealNonneg v x
  rw [h1]
  push_cast
  omega
theorem subgroupIffFractionalIdeal {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (a : Fˣ) :
    a ∈ hqGrp_20 F v.asIdeal 0 ↔
      FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (a : F)) = 0 := by
  classical
  have hNeInProof : ∀ x : 𝓞 F, x ∉ v.asIdeal → x ≠ 0 := fun x hx h => hx (h ▸ v.asIdeal.zero_mem)
  have hAddDistinct_9 : ∀ x : 𝓞 F, x ≠ 0 → (x : F) ≠ 0 := fun x hx h =>
    hx (FaithfulSMul.algebraMap_injective (𝓞 F) F (by simpa using h))
  constructor
  · intro h
    change a ∈ Subgroup.closure _ at h
    induction h using Subgroup.closure_induction with
    | mem b hb =>
      obtain ⟨x, y, hx, hy, hxy, -⟩ := hb
      have h1 := hqFracId_10 v (b : F) (y : F) b.ne_zero (hAddDistinct_9 y (hNeInProof y hy))
      rw [hxy, (fractionalIdealIffAsIdeal v x (hNeInProof x hx)).mpr hx,
        (fractionalIdealIffAsIdeal v y (hNeInProof y hy)).mpr hy] at h1
      omega
    | one => simp [FractionalIdeal.spanSingleton_one, FractionalIdeal.count_one]
    | mul b c _ _ hb hc =>
      rw [Units.val_mul, hqFracId_10 v _ _ b.ne_zero c.ne_zero, hb, hc, add_zero]
    | inv b _ hb =>
      rw [Units.val_inv_eq_inv_val, ← FractionalIdeal.spanSingleton_inv, FractionalIdeal.count_inv,
        hb, neg_zero]
  · intro h
    obtain ⟨n, d, hd, hnd⟩ := IsFractionRing.div_surjective (A := 𝓞 F) (a : F)
    have hd0Impl : d ≠ 0 := nonZeroDivisors.ne_zero hd
    have hHcoordEachIdentity : (d : F) ≠ 0 := hAddDistinct_9 d hd0Impl
    have hna : (n : F) = (a : F) * (d : F) := by
      rw [← hnd]
      field_simp
    have hn0Impl : n ≠ 0 := by
      rintro rfl
      have : (a : F) * (d : F) = 0 := by rw [← hna]; simp
      exact mul_ne_zero a.ne_zero hHcoordEachIdentity this
    obtain ⟨e, he⟩ : ∃ e : ℕ, FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (d : F)) = e :=
      ⟨_, (Int.toNat_of_nonneg (fractionalIdealNonneg v d)).symm⟩
    have hcnImpl : FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (n : F)) = e := by
      rw [hna, hqFracId_10 v _ _ a.ne_zero hHcoordEachIdentity, h, he, zero_add]
    have hdP : d ∈ v.asIdeal ^ e := (asIdealIffFractionalIdeal v e d hd0Impl).mpr he.ge
    have hNatDegreeIdentity_27 : d ∉ v.asIdeal ^ (e + 1) := by
      intro h'
      have := (asIdealIffFractionalIdeal v (e + 1) d hd0Impl).mp h'
      rw [he] at this
      push_cast at this
      omega
    have hnPImpl : n ∈ v.asIdeal ^ e := (asIdealIffFractionalIdeal v e n hn0Impl).mpr hcnImpl.ge
    obtain ⟨J, hJImpl⟩ := Ideal.dvd_span_singleton.mpr hdP
    have hJP : ¬ J ≤ v.asIdeal := by
      intro hle
      apply hNatDegreeIdentity_27
      rw [← Ideal.dvd_span_singleton, hJImpl, pow_succ]
      exact mul_dvd_mul_left _ (Ideal.dvd_iff_le.mpr hle)
    obtain ⟨y, hyJImpl, hyP⟩ := SetLike.not_le_iff_exists.mp hJP
    have hny : n * y ∈ Ideal.span {d} := hJImpl ▸ Ideal.mul_mem_mul hnPImpl hyJImpl
    obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.mp hny
    have hxF : (x : F) * (d : F) = (n : F) * (y : F) := by
      have := congrArg (fun t : 𝓞 F => (t : F)) hx
      simpa using this
    have hay : (a : F) * (y : F) = (x : F) := by
      apply mul_right_cancel₀ hHcoordEachIdentity
      rw [hxF, hna]
      ring
    have hy0 : y ≠ 0 := hNeInProof y hyP
    have hx0 : x ≠ 0 := by
      rintro rfl
      have : (a : F) * (y : F) = 0 := by rw [hay]; simp
      exact mul_ne_zero a.ne_zero (hAddDistinct_9 y hy0) this
    have hxP : x ∉ v.asIdeal := by
      rw [← fractionalIdealIffAsIdeal v x hx0, ← hay, hqFracId_10 v _ _ a.ne_zero (hAddDistinct_9 y hy0), h,
        (fractionalIdealIffAsIdeal v y hy0).mpr hyP, add_zero]
    refine Subgroup.subset_closure ⟨x, y, hxP, hyP, hay, ?_⟩
    rw [pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
end HQField
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/ArtinReciprocity/ComapIdentity.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace HQField
open NumberField IsDedekindDomain
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
omit [NumberField K] [IsGalois K M] in
private lemma multiplicityIdentity_2 (σ : Gal(M/K)) (v w : HeightOneSpectrum (𝓞 M))
    (hvw : w.asIdeal = v.asIdeal.comap (MulSemiringAction.toRingHom Gal(M/K) (𝓞 M) σ))
    (x : 𝓞 M) (hx : x ≠ 0) :
    multiplicity w.asIdeal (Ideal.span {x}) =
      multiplicity v.asIdeal (Ideal.span {σ • x}) := by
  have hsx : σ • x ≠ 0 := by
    intro h
    apply hx
    simpa using congrArg (fun y => σ⁻¹ • y) h
  have h1 : Ideal.span {x} ≠ ⊥ := by simpa using hx
  have h2 : Ideal.span {σ • x} ≠ ⊥ := by simpa using hsx
  have hf1 : FiniteMultiplicity w.asIdeal (Ideal.span {x}) :=
    FiniteMultiplicity.of_prime_left w.prime h1
  have hf2 : FiniteMultiplicity v.asIdeal (Ideal.span {σ • x}) :=
    FiniteMultiplicity.of_prime_left v.prime h2
  have key : emultiplicity w.asIdeal (Ideal.span {x}) =
      emultiplicity v.asIdeal (Ideal.span {σ • x}) := by
    rw [emultiplicity_eq_emultiplicity_iff]
    intro n
    rw [Ideal.dvd_span_singleton, Ideal.dvd_span_singleton, hvw]
    let e : 𝓞 M ≃+* 𝓞 M := MulSemiringAction.toRingEquiv Gal(M/K) (𝓞 M) σ
    have hc : v.asIdeal.comap (MulSemiringAction.toRingHom Gal(M/K) (𝓞 M) σ) =
        v.asIdeal.comap e := rfl
    rw [hc, ← Ideal.map_symm, ← Ideal.map_pow, Ideal.map_symm]
    rfl
  rw [hf1.emultiplicity_eq_multiplicity, hf2.emultiplicity_eq_multiplicity] at key
  exact_mod_cast key
omit [NumberField K] [IsGalois K M] in
private lemma associatesEqMultiplicity (u : HeightOneSpectrum (𝓞 M)) (r : 𝓞 M) (hr : r ≠ 0) :
    ((Associates.mk u.asIdeal).count (Associates.mk (Ideal.span {r} : Ideal (𝓞 M))).factors : ℤ) =
      (multiplicity u.asIdeal (Ideal.span {r}) : ℤ) := by
  have h := u.intValuation_if_neg hr
  rw [u.intValuation_eq_exp_neg_multiplicity hr, WithZero.exp_inj, neg_inj] at h
  exact h.symm
omit [NumberField K] [IsGalois K M] in
private lemma hqFracId_9 (p q : 𝓞 M) :
    FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M))
        (algebraMap (𝓞 M) M p / algebraMap (𝓞 M) M q) =
      FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) ((algebraMap (𝓞 M) M q)⁻¹) *
        ((Ideal.span {p} : Ideal (𝓞 M)) : FractionalIdeal (nonZeroDivisors (𝓞 M)) M) := by
  rw [FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_mul_spanSingleton,
    div_eq_inv_mul]
theorem hqFracId_6 (σ : Gal(M/K)) (v w : HeightOneSpectrum (𝓞 M))
    (hvw : w.asIdeal = v.asIdeal.comap (MulSemiringAction.toRingHom Gal(M/K) (𝓞 M) σ)) (a : M) :
    FractionalIdeal.count M w (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) a) =
      FractionalIdeal.count M v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (σ a)) := by
  classical
  rcases eq_or_ne a 0 with rfl | ha
  · simp [FractionalIdeal.spanSingleton_zero, FractionalIdeal.count_zero]
  obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 M) a
  have hd0Impl : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hn0Impl : n ≠ 0 := by
    rintro rfl
    simp at ha
  have hσ : ∀ y : 𝓞 M, σ (algebraMap (𝓞 M) M y) = algebraMap (𝓞 M) M (σ • y) := fun y => rfl
  have hNeInProof : ∀ y : 𝓞 M, y ≠ 0 → σ • y ≠ 0 := by
    intro y hy h
    apply hy
    simpa using congrArg (fun z => σ⁻¹ • z) h
  have hsdImpl := hNeInProof d hd0Impl
  have hsn := hNeInProof n hn0Impl
  have hI1 : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M))
      (algebraMap (𝓞 M) M n / algebraMap (𝓞 M) M d) ≠ 0 := by
    rw [ne_eq, FractionalIdeal.spanSingleton_eq_zero_iff]
    exact ha
  have hI2 : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M))
      (algebraMap (𝓞 M) M (σ • n) / algebraMap (𝓞 M) M (σ • d)) ≠ 0 := by
    rw [ne_eq, FractionalIdeal.spanSingleton_eq_zero_iff]
    refine div_ne_zero ?_ ?_
    · exact (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 M) M)).mpr hsn
    · exact (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 M) M)).mpr hsdImpl
  rw [map_div₀, hσ, hσ]
  rw [FractionalIdeal.count_well_defined (K := M) (v := w) hI1 (hqFracId_9 n d),
    FractionalIdeal.count_well_defined (K := M) (v := v) hI2
      (hqFracId_9 (σ • n) (σ • d)),
    associatesEqMultiplicity w n hn0Impl, associatesEqMultiplicity w d hd0Impl,
    associatesEqMultiplicity v _ hsn, associatesEqMultiplicity v _ hsdImpl,
    multiplicityIdentity_2 σ v w hvw n hn0Impl, multiplicityIdentity_2 σ v w hvw d hd0Impl]
theorem comapIdentity_19 (Q Q' : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (hQ' : Q'.IsMaximal)
    (h : Q.under (𝓞 K) = Q'.under (𝓞 K)) :
    ∃ τ : Gal(M/K), Q' = Q.comap (MulSemiringAction.toRingHom Gal(M/K) (𝓞 M) τ) := by
  classical
  have : IsGaloisGroup Gal(M/K) (𝓞 K) (𝓞 M) := IsGaloisGroup.of_isFractionRing _ _ _ K M
  have hQp : Q.IsPrime := hQ.isPrime
  have hIsPrimeEqHQ : Q'.IsPrime := hQ'.isPrime
  have h1 : Q.LiesOver (Q.under (𝓞 K)) := ⟨rfl⟩
  have h2 : Q'.LiesOver (Q.under (𝓞 K)) := ⟨h⟩
  obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (Q.under (𝓞 K)) Q Q' Gal(M/K)
  refine ⟨τ⁻¹, ?_⟩
  open scoped Pointwise in
  rw [← hτ, Ideal.pointwise_smul_eq_comap]
  rfl
end HQField
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/ArtinReciprocity/FractionalIdealIdentity.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace HQField
open NumberField IsDedekindDomain
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
private theorem fractionalIdealEqMultiplicity {R F : Type} [CommRing R] [IsDedekindDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F] (v : HeightOneSpectrum R) {x : R} (hx : x ≠ 0) :
    FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors R) (algebraMap R F x)) =
      (multiplicity v.asIdeal (Ideal.span {x}) : ℤ) := by
  have hJImpl : Ideal.span {x} ≠ 0 := by simpa [Ideal.zero_eq_bot] using hx
  rw [← FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.count_coe F v hJImpl,
    Ideal.count_associates_factors_eq hJImpl v.isPrime v.ne_bot,
    HeightOneSpectrum.count_normalizedFactors_eq_multiplicity hJImpl v]
private theorem fractionalIdealEqMultiplicity_2 {R F : Type} [CommRing R] [IsDedekindDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F] (v : HeightOneSpectrum R) {n d : R} (hn : n ≠ 0)
    (hd : d ≠ 0) :
    FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors R)
      (algebraMap R F n / algebraMap R F d)) =
      (multiplicity v.asIdeal (Ideal.span {n}) : ℤ) - (multiplicity v.asIdeal (Ideal.span {d}) : ℤ) := by
  have hn' : algebraMap R F n ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R F)).2 hn
  have hd' : algebraMap R F d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R F)).2 hd
  rw [div_eq_mul_inv, ← FractionalIdeal.spanSingleton_mul_spanSingleton,
    FractionalIdeal.count_mul F v (FractionalIdeal.spanSingleton_ne_zero_iff.2 hn')
      (FractionalIdeal.spanSingleton_ne_zero_iff.2 (inv_ne_zero hd')),
    ← FractionalIdeal.spanSingleton_inv, FractionalIdeal.count_inv,
    fractionalIdealEqMultiplicity v hn, fractionalIdealEqMultiplicity v hd, sub_eq_add_neg]
theorem hqFracId_8 (p : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 M))
    (hw : w.asIdeal.under (𝓞 K) = p.asIdeal) (hp : ¬ IdealIsMaximalCondition K M p.asIdeal) (t : K) :
    FractionalIdeal.count M w (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (algebraMap K M t)) =
      FractionalIdeal.count K p (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) t) := by
  have hlo : w.asIdeal.LiesOver p.asIdeal := ⟨hw.symm⟩
  have hI : w.asIdeal.inertia Gal(M/K) = ⊥ := by
    by_contra h
    exact hp ⟨w.asIdeal, w.isMaximal, hw, h⟩
  have he : p.asIdeal.ramificationIdx' w.asIdeal = 1 := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx p.asIdeal w.asIdeal p.ne_bot,
      ← Ideal.ramificationIdxIn_eq_ramificationIdx p.asIdeal w.asIdeal Gal(M/K),
      ← Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(M/K)) p.asIdeal w.asIdeal, hI]
    exact Subgroup.card_bot
  have hmul : ∀ x : 𝓞 K, x ≠ 0 →
      multiplicity w.asIdeal (Ideal.span {algebraMap (𝓞 K) (𝓞 M) x}) =
        multiplicity p.asIdeal (Ideal.span {x}) := by
    intro x hx
    have hx' : Ideal.span {x} ≠ ⊥ := by simpa using hx
    refine multiplicity_eq_of_emultiplicity_eq_some ?_
    rw [← Set.image_singleton, ← Ideal.map_span,
      Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul hx' p.irreducible w.irreducible w.ne_bot, he,
      Nat.cast_one, one_mul, (FiniteMultiplicity.of_prime_left p.prime hx').emultiplicity_eq_multiplicity]
  rcases eq_or_ne t 0 with rfl | ht
  · simp [FractionalIdeal.count_zero]
  obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) t
  have hd0Impl : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hn0Impl : n ≠ 0 := by
    rintro rfl
    simp at ht
  have hinj : Function.Injective (algebraMap (𝓞 K) (𝓞 M)) :=
    FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 M)
  rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 M) M n, IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 M) M d,
    fractionalIdealEqMultiplicity_2 w ((map_ne_zero_iff _ hinj).2 hn0Impl) ((map_ne_zero_iff _ hinj).2 hd0Impl),
    fractionalIdealEqMultiplicity_2 p hn0Impl hd0Impl, hmul n hn0Impl, hmul d hd0Impl]
end HQField
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/ArtinReciprocity/HeightOneSpectrumEqFractionalIdeal.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace HQField
open NumberField IsDedekindDomain
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
theorem heightOneSpectrumEqFractionalIdeal (S : Finset (Ideal (𝓞 K))) (hK : IdealSpanCondition_4 K (· ∈ S))
    (b : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) (hb : b ≠ 0) :
    ∃ t : Kˣ, ∀ p : HeightOneSpectrum (𝓞 K), p.asIdeal ∉ S →
      FractionalIdeal.count K p (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (t : K)) =
        FractionalIdeal.count K p b := by
  classical
  obtain ⟨c, I, hc, hbIImpl⟩ := FractionalIdeal.exists_eq_spanSingleton_mul b
  have hI : I ≠ ⊥ := FractionalIdeal.ideal_factor_ne_zero hb hbIImpl
  obtain ⟨J, α, β, hα, hβ, hJImpl, heq, hsupp⟩ := hK I hI
  have hα' : algebraMap (𝓞 K) K α ≠ 0 := by
    simpa using (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hα
  have hβ' : algebraMap (𝓞 K) K β ≠ 0 := by
    simpa using (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hβ
  have hc' : algebraMap (𝓞 K) K c ≠ 0 := by
    simpa using (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hc
  set a : K := algebraMap (𝓞 K) K α * algebraMap (𝓞 K) K c with mvPowerSeriesSlice
  have ha : a ≠ 0 := mul_ne_zero hα' hc'
  refine ⟨Units.mk0 (algebraMap (𝓞 K) K β / a) (div_ne_zero hβ' ha), ?_⟩
  intro p hp
  set A := FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) a with toFinsetInProof_2
  have hA : A ≠ 0 := by
    rw [toFinsetInProof_2, ne_eq, FractionalIdeal.spanSingleton_eq_zero_iff]; exact ha
  have hJ0Impl : (J : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 := by
    rw [ne_eq, FractionalIdeal.coeIdeal_eq_zero]; exact hJImpl
  have hB0 : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K β) ≠ 0 := by
    rw [ne_eq, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hβ'
  have hT0Impl : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K))
      ((Units.mk0 (algebraMap (𝓞 K) K β / a) (div_ne_zero hβ' ha) : Kˣ) : K) ≠ 0 := by
    rw [ne_eq, FractionalIdeal.spanSingleton_eq_zero_iff]; exact div_ne_zero hβ' ha
  have h1 : A * b = FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K β) *
      (J : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
    have heq' := congrArg (fun X : Ideal (𝓞 K) => (X : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)) heq
    simp only [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton] at heq'
    rw [← heq', hbIImpl, toFinsetInProof_2, ← mul_assoc, FractionalIdeal.spanSingleton_mul_spanSingleton, mvPowerSeriesSlice,
      mul_assoc, mul_inv_cancel₀ hc', mul_one]
  have h2 : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K))
      ((Units.mk0 (algebraMap (𝓞 K) K β / a) (div_ne_zero hβ' ha) : Kˣ) : K) * A =
      FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K β) := by
    rw [toFinsetInProof_2, FractionalIdeal.spanSingleton_mul_spanSingleton, Units.val_mk0, div_mul_cancel₀ _ ha]
  have hJpImpl : FractionalIdeal.count K p (J : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = 0 := by
    rw [FractionalIdeal.count_coe K p hJImpl, Nat.cast_eq_zero]
    by_contra hNeInProof
    have hdvd := (Associates.count_ne_zero_iff_dvd hJImpl p.irreducible).mp hNeInProof
    rw [Ideal.dvd_iff_le] at hdvd
    exact hp (hsupp p.asIdeal p.isMaximal hdvd)
  have e1 := congrArg (FractionalIdeal.count K p) h1
  have e2 := congrArg (FractionalIdeal.count K p) h2
  rw [FractionalIdeal.count_mul K p hA hb, FractionalIdeal.count_mul K p hB0 hJ0Impl, hJpImpl] at e1
  rw [FractionalIdeal.count_mul K p hT0Impl hA] at e2
  linarith
end HQField
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/CardEqOne.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace HQField
open NumberField NumberField.InfinitePlace HQEnd
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
open IsDedekindDomain
private def heightOneSpectrum_6 {F : Type} [Field F] [NumberField F] (Q : Ideal (𝓞 F)) (hQ : Q.IsMaximal) :
    HeightOneSpectrum (𝓞 F) :=
  ⟨Q, hQ.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hQ (RingOfIntegers.not_isField F)⟩
private lemma hqFracId {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (a b : F)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (a * b)) =
      FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) a) +
        FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) b) := by
  rw [← FractionalIdeal.spanSingleton_mul_spanSingleton, FractionalIdeal.count_mul]
  · simpa [FractionalIdeal.spanSingleton_eq_zero_iff] using ha
  · simpa [FractionalIdeal.spanSingleton_eq_zero_iff] using hb
private lemma toMulIdentity (σ : Gal(M/K)) (S : Finset (Ideal (𝓞 K))) (i : ℕ)
    (z : Additive (hqGrp_45 K M S)) :
    (((((hqEnd_3 (unitsInProof K M σ) (hqGrp_45 K M S) (subgroupMemIInfMem S σ)) ^ i) z).toMul :
      hqGrp_45 K M S) : Mˣ) = unitsInProof K M (σ ^ i) ((z.toMul : hqGrp_45 K M S) : Mˣ) := by
  induction i with
  | zero => ext; simp [unitsInProof]
  | succ i ih =>
    rw [pow_succ']
    change unitsInProof K M σ ((((hqEnd_3 (unitsInProof K M σ) (hqGrp_45 K M S)
      (subgroupMemIInfMem S σ)) ^ i) z).toMul : Mˣ) = _
    rw [ih]
    ext
    simp [unitsInProof, pow_succ', AlgEquiv.mul_apply]
private lemma toMulEqRange (σ : Gal(M/K)) (S : Finset (Ideal (𝓞 K))) (n : ℕ)
    (z : Additive (hqGrp_45 K M S)) :
    ((((hqEnd (hqEnd_3 (unitsInProof K M σ) (hqGrp_45 K M S) (subgroupMemIInfMem S σ)) n)
      z).toMul : hqGrp_45 K M S) : Mˣ) =
      ∏ i ∈ Finset.range n, unitsInProof K M (σ ^ i) ((z.toMul : hqGrp_45 K M S) : Mˣ) := by
  have hsum : ∀ s : Finset ℕ, (∑ i ∈ s, (hqEnd_3 (unitsInProof K M σ) (hqGrp_45 K M S)
      (subgroupMemIInfMem S σ)) ^ i) z = ∑ i ∈ s, ((hqEnd_3 (unitsInProof K M σ) (hqGrp_45 K M S)
      (subgroupMemIInfMem S σ)) ^ i) z := fun s => by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
  rw [hqEnd, hsum, toMul_sum, Subgroup.val_finsetProd]
  simp only [toMulIdentity]
private lemma rangeEqAlgebraMap_2 (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) (m : M) :
    ∏ i ∈ Finset.range (Module.finrank K M), (σ ^ i) m = algebraMap K M (Algebra.norm K m) := by
  rw [Algebra.norm_eq_prod_automorphisms]
  have hordImpl : orderOf σ = Module.finrank K M := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hσ]
    simpa [Nat.card_eq_fintype_card] using IsGalois.card_aut_eq_finrank K M
  rw [← hordImpl, ← Fin.prod_univ_eq_prod_range (fun i => (σ ^ i) m)]
  refine Fintype.prod_bijective (fun i : Fin (orderOf σ) => σ ^ (i : ℕ)) ?_ _ _ (fun _ => rfl)
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b hab => Fin.ext (pow_injOn_Iio_orderOf (Set.mem_Iio.2 a.2) (Set.mem_Iio.2 b.2) hab), ?_⟩
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, orderOf_eq_card_of_forall_mem_zpowers hσ]
private lemma fractionalIdealEqZero_2 (S : Finset (Ideal (𝓞 K))) (Q : HeightOneSpectrum (𝓞 M))
    (hQ : Q.asIdeal.under (𝓞 K) ∉ S) (u : Mˣ) (hu : u ∈ hqGrp_45 K M S) :
    FractionalIdeal.count M Q (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (u : M)) = 0 := by
  have h : u ∈ hqGrp_20 M Q.asIdeal 0 := by
    simp only [hqGrp_45, Subgroup.mem_iInf] at hu
    exact hu Q.asIdeal ⟨Q.isMaximal, hQ⟩
  exact (subgroupIffFractionalIdeal Q u).1 h
private lemma xIdentity_169 (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ)
    (S : Finset (Ideal (𝓞 K))) (hK : IdealSpanCondition_4 K (· ∈ S))
    (isDedekindDomainHeightOneSpectrum_8 : ∀ p : Ideal (𝓞 K), p.IsMaximal → IdealIsMaximalCondition K M p → p ∈ S)
    (x : Mˣ) (hx : x ∈ hqGrp_45 K M S)
    (hN : ∏ i ∈ Finset.range (Module.finrank K M), unitsInProof K M (σ ^ i) x = 1) :
    ∃ y ∈ hqGrp_45 K M S, y / unitsInProof K M σ y = x := by
  classical
  have hnorm : Algebra.norm K (x : M) = 1 := by
    have h1 := congrArg (fun u : Mˣ => (u : M)) hN
    simp only [Units.coe_prod, unitsInProof, Units.coe_map, MonoidHom.coe_coe, Units.val_one] at h1
    rw [rangeEqAlgebraMap_2 σ hσ] at h1
    exact (algebraMap K M).injective (by rw [h1, map_one])
  have : IsCyclic Gal(M/K) := ⟨⟨σ, fun g => Subgroup.mem_zpowers_iff.1 (hσ g)⟩⟩
  obtain ⟨y, hy⟩ := groupCohomology.exists_div_of_norm_eq_one hσ hnorm
  have hyx : (y : M) = (x : M) * σ (y : M) := by
    rw [← hy]; field_simp
  have hinv : ∀ (k : ℕ) (Q : HeightOneSpectrum (𝓞 M)), Q.asIdeal.under (𝓞 K) ∉ S →
      FractionalIdeal.count M Q (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M))
        ((σ ^ k) (y : M))) =
      FractionalIdeal.count M Q (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M)) := by
    intro k Q hQ
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← ih]
      have e : (σ ^ k) (y : M) = (σ ^ k) (x : M) * (σ ^ (k + 1)) (y : M) := by
        rw [pow_succ, AlgEquiv.mul_apply, ← map_mul, ← hyx]
      have hxk : unitsInProof K M (σ ^ k) x ∈ hqGrp_45 K M S := subgroupMemIInfMem S (σ ^ k) x hx
      have h0 := fractionalIdealEqZero_2 S Q hQ _ hxk
      simp only [unitsInProof, Units.coe_map, MonoidHom.coe_coe] at h0
      rw [e, hqFracId Q _ _ ((map_ne_zero (σ ^ k)).2 x.ne_zero) ((map_ne_zero (σ ^ (k + 1))).2 y.ne_zero), h0, zero_add]
  have htrans : ∀ Q Q' : HeightOneSpectrum (𝓞 M), Q.asIdeal.under (𝓞 K) = Q'.asIdeal.under (𝓞 K) →
      Q.asIdeal.under (𝓞 K) ∉ S →
      FractionalIdeal.count M Q' (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M)) =
      FractionalIdeal.count M Q (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M)) := by
    intro Q Q' h hQ
    obtain ⟨τ, hτ⟩ := comapIdentity_19 Q.asIdeal Q'.asIdeal Q.isMaximal Q'.isMaximal h
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, σ ^ k = τ := mem_powers_iff_mem_zpowers.2 (hσ τ)
    rw [hqFracId_6 (σ ^ k) Q Q' hτ, hinv k Q hQ]
  let c : HeightOneSpectrum (𝓞 K) → ℤ := fun p =>
    if h : ∃ Q : HeightOneSpectrum (𝓞 M), Q.asIdeal.under (𝓞 K) = p.asIdeal then
      (if p.asIdeal ∈ S then 0 else
        FractionalIdeal.count M h.choose
          (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M)))
    else 0
  have hValuedStrictBound : ∀ᶠ p : HeightOneSpectrum (𝓞 K) in Filter.cofinite, c p = 0 := by
    have hfin := FractionalIdeal.finite_factors (K := M)
      (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M))
    rw [Filter.eventually_cofinite] at hfin ⊢
    refine (hfin.biUnion fun Q _ =>
      (show ({p : HeightOneSpectrum (𝓞 K) | p.asIdeal = Q.asIdeal.under (𝓞 K)}).Subsingleton from
        fun p1 h1 p2 h2 => HeightOneSpectrum.ext (h1.trans h2.symm)).finite).subset ?_
    intro p hp
    have hp : ¬ c p = 0 := hp
    by_cases h : ∃ Q : HeightOneSpectrum (𝓞 M), Q.asIdeal.under (𝓞 K) = p.asIdeal
    · by_cases hS' : p.asIdeal ∈ S
      · exact absurd (by simp only [c, dif_pos h, if_pos hS']) hp
      · have hp' : ¬ FractionalIdeal.count M h.choose
            (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M)) = 0 := by
          simpa only [c, dif_pos h, if_neg hS'] using hp
        exact Set.mem_iUnion₂.2 ⟨h.choose, hp', h.choose_spec.symm⟩
    · exact absurd (by simp only [c, dif_neg h]) hp
  let b : FractionalIdeal (nonZeroDivisors (𝓞 K)) K :=
    ∏ᶠ p : HeightOneSpectrum (𝓞 K), (p.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ^ c p
  have hcb : ∀ p, FractionalIdeal.count K p b = c p := fun p =>
    FractionalIdeal.count_finprod K p c hValuedStrictBound
  obtain ⟨t, ht⟩ : ∃ t : Kˣ, ∀ p : HeightOneSpectrum (𝓞 K), p.asIdeal ∉ S →
      FractionalIdeal.count K p (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (t : K)) =
        c p := by
    by_cases hb0Impl : b = 0
    · refine ⟨1, fun p _ => ?_⟩
      rw [← hcb p, hb0Impl, FractionalIdeal.count_zero, Units.val_one,
        FractionalIdeal.spanSingleton_one, FractionalIdeal.count_one]
    · obtain ⟨t, ht⟩ := heightOneSpectrumEqFractionalIdeal S hK b hb0Impl
      exact ⟨t, fun p hp => (ht p hp).trans (hcb p)⟩
  have htne : algebraMap K M (t : K) ≠ 0 := (map_ne_zero _).2 t.ne_zero
  let lamGt_4 : Mˣ := Units.mk0 (algebraMap K M (t : K)) htne
  have onePoint_32 : σ (algebraMap K M (t : K)) = algebraMap K M (t : K) := σ.commutes _
  refine ⟨y / lamGt_4, ?_, ?_⟩
  · simp only [hqGrp_45, Subgroup.mem_iInf]
    rintro Q ⟨isMaximalInProof_12, hAddLeS⟩
    have hpmImpl : (Q.under (𝓞 K)).IsMaximal := by
      haveI := isMaximalInProof_12
      first | infer_instance | exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal | exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal Q
    let v := heightOneSpectrum_6 Q isMaximalInProof_12
    let p := heightOneSpectrum_6 (Q.under (𝓞 K)) hpmImpl
    refine (subgroupIffFractionalIdeal v (y / lamGt_4)).2 ?_
    have e1 : (y : M) = ((y / lamGt_4 : Mˣ) : M) * algebraMap K M (t : K) := by
      simp [lamGt_4, Units.val_div_eq_div_val, htne]
    have h1 := hqFracId v ((y / lamGt_4 : Mˣ) : M) (algebraMap K M (t : K)) (Units.ne_zero _) htne
    rw [← e1] at h1
    have h2 := hqFracId_8 p v rfl (fun h => hAddLeS (isDedekindDomainHeightOneSpectrum_8 _ hpmImpl h)) (t : K)
    have h3 := ht p hAddLeS
    have hex : ∃ Q' : HeightOneSpectrum (𝓞 M), Q'.asIdeal.under (𝓞 K) = p.asIdeal := ⟨v, rfl⟩
    have h4 : c p = FractionalIdeal.count M v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M)) := by
      simp only [c, dif_pos hex]
      rw [if_neg (show p.asIdeal ∉ S from hAddLeS)]
      exact htrans v hex.choose hex.choose_spec.symm hAddLeS
    linarith
  · apply Units.ext
    simp only [Units.val_div_eq_div_val, unitsInProof, Units.coe_map, MonoidHom.coe_coe, map_div₀,
      lamGt_4, Units.val_mk0, onePoint_32]
    rw [← hy]
    have : σ (y : M) ≠ 0 := (map_ne_zero σ).2 y.ne_zero
    field_simp
theorem cardEqOne_4 (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal) (hK : IdealSpanCondition_4 K (· ∈ S))
    (isDedekindDomainHeightOneSpectrum_8 : ∀ p : Ideal (𝓞 K), p.IsMaximal → IdealIsMaximalCondition K M p → p ∈ S) :
    Nat.card (kerObj (hqEnd_3 (unitsInProof K M σ) (hqGrp_45 K M S) (subgroupMemIInfMem S σ)) (Module.finrank K M)) = 1 := by
  classical
  have key : (hqEnd (hqEnd_3 (unitsInProof K M σ) (hqGrp_45 K M S) (subgroupMemIInfMem S σ))
      (Module.finrank K M)).ker ≤
      (1 - hqEnd_3 (unitsInProof K M σ) (hqGrp_45 K M S) (subgroupMemIInfMem S σ)).range := by
    intro z hz
    have hN : ∏ i ∈ Finset.range (Module.finrank K M),
        unitsInProof K M (σ ^ i) ((z.toMul : hqGrp_45 K M S) : Mˣ) = 1 := by
      have h0 : (hqEnd (hqEnd_3 (unitsInProof K M σ) (hqGrp_45 K M S) (subgroupMemIInfMem S σ))
          (Module.finrank K M)) z = 0 := hz
      rw [← toMulEqRange, h0]
      rfl
    obtain ⟨y, hy, hyx⟩ := xIdentity_169 σ hσ S hK isDedekindDomainHeightOneSpectrum_8 _ (z.toMul).2 hN
    refine ⟨Additive.ofMul ⟨y, hy⟩, ?_⟩
    apply Additive.toMul.injective
    apply Subtype.ext
    rw [← hyx]
    rfl
  have hsub : Subsingleton (kerObj (hqEnd_3 (unitsInProof K M σ) (hqGrp_45 K M S)
      (subgroupMemIInfMem S σ)) (Module.finrank K M)) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective b
    exact QuotientAddGroup.eq.2 (by rw [AddSubgroup.mem_addSubgroupOf]; exact key (-a + b).2)
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨hsub, ⟨0⟩⟩
end HQField
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/SubgroupLeCard.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace HQField
open NumberField NumberField.InfinitePlace HQEnd
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
private theorem dNotMemAlgebraMap (q : Ideal (𝓞 K)) (hq : q.IsPrime) (hq0Impl : q ≠ ⊥) (a : K)
    (ha : a ≠ 0) : ∃ D N : 𝓞 K, D ∉ q ∧
      (a * algebraMap (𝓞 K) K D = algebraMap (𝓞 K) K N ∨
        a⁻¹ * algebraMap (𝓞 K) K D = algebraMap (𝓞 K) K N) := by
  obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (A := 𝓞 K) a
  have hy0 : algebraMap (𝓞 K) K y ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hy
  have hx0 : algebraMap (𝓞 K) K x ≠ 0 := by
    intro h; rw [h, zero_div] at hxy; exact ha hxy.symm
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 K) hq0Impl
    (Localization.AtPrime q)
  have hnot : ∀ (t w : q.primeCompl), (t : 𝓞 K) * w ∉ q := fun t w h =>
    (hq.mem_or_mem h).elim t.2 w.2
  rcases (ValuationRing.iff_dvd_total.mp inferInstance).total
      (algebraMap (𝓞 K) (Localization.AtPrime q) x)
      (algebraMap (𝓞 K) (Localization.AtPrime q) y) with ⟨c, hc⟩ | ⟨c, hc⟩
  · obtain ⟨⟨s, t⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl c
    have h1 : algebraMap (𝓞 K) (Localization.AtPrime q) (y * t) =
        algebraMap (𝓞 K) (Localization.AtPrime q) (x * s) := by
      simp only at hc
      rw [map_mul, map_mul, hc, mul_assoc, IsLocalization.mk'_spec]
    obtain ⟨w, hw⟩ := (IsLocalization.eq_iff_exists q.primeCompl _).mp h1
    have hw' := congrArg (algebraMap (𝓞 K) K) hw
    simp only [map_mul] at hw'
    refine ⟨t * w, s * w, hnot t w, Or.inr ?_⟩
    rw [← hxy, map_mul, map_mul, inv_div, div_mul_eq_mul_div, div_eq_iff hx0]
    linear_combination hw'
  · obtain ⟨⟨s, t⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl c
    have h1 : algebraMap (𝓞 K) (Localization.AtPrime q) (x * t) =
        algebraMap (𝓞 K) (Localization.AtPrime q) (y * s) := by
      simp only at hc
      rw [map_mul, map_mul, hc, mul_assoc, IsLocalization.mk'_spec]
    obtain ⟨w, hw⟩ := (IsLocalization.eq_iff_exists q.primeCompl _).mp h1
    have hw' := congrArg (algebraMap (𝓞 K) K) hw
    simp only [map_mul] at hw'
    refine ⟨t * w, s * w, hnot t w, Or.inl ?_⟩
    rw [← hxy, map_mul, map_mul, div_mul_eq_mul_div, div_eq_iff hy0]
    linear_combination hw'
omit [NumberField K] [NumberField M] [IsGalois K M] in
private theorem nNotMemQ (q : Ideal (𝓞 K)) (Q : Ideal (𝓞 M)) (hQ : Q.IsPrime)
    (hQq : Q.under (𝓞 K) = q) (b : K) (D N : 𝓞 K) (hD : D ∉ q)
    (algebraMapInProof_157 : b * algebraMap (𝓞 K) K D = algebraMap (𝓞 K) K N) (X Y : 𝓞 M) (hX : X ∉ Q)
    (hXY : algebraMap K M b * (Y : M) = (X : M)) : N ∉ q := by
  intro hN
  rw [← hQq] at hN hD
  have h1 : algebraMap (𝓞 K) (𝓞 M) N ∈ Q := hN
  have h2 : algebraMap (𝓞 K) (𝓞 M) D ∉ Q := hD
  have h3 : X * algebraMap (𝓞 K) (𝓞 M) D = Y * algebraMap (𝓞 K) (𝓞 M) N := by
    apply RingOfIntegers.ext
    push_cast
    change (X : M) * algebraMap K M (algebraMap (𝓞 K) K D) =
      (Y : M) * algebraMap K M (algebraMap (𝓞 K) K N)
    rw [← algebraMapInProof_157, map_mul, ← hXY]
    ring
  have h4 : X * algebraMap (𝓞 K) (𝓞 M) D ∈ Q := h3 ▸ Q.mul_mem_left Y h1
  rcases hQ.mem_or_mem h4 with h | h
  · exact hX h
  · exact h2 h
omit [IsGalois K M] in
private theorem aMemSubgroup (q : Ideal (𝓞 K)) (hq : q.IsMaximal) (Q : Ideal (𝓞 M))
    (hQ : Q.IsMaximal) (hQq : Q.under (𝓞 K) = q) (a : Kˣ)
    (ha : Units.map (algebraMap K M : K →* M) a ∈ hqGrp_20 M Q 0) : a ∈ hqGrp_20 K q 0 := by
  have hqPImpl : q.IsPrime := hq.isPrime
  have hQP : Q.IsPrime := hQ.isPrime
  rw [powIff] at ha ⊢
  obtain ⟨X, Y, hX, hY, hXY, -⟩ := ha
  have hIndepEqIndepIff : algebraMap K M (a : K) * (Y : M) = (X : M) := hXY
  have hq0Impl : q ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hq (RingOfIntegers.not_isField K)
  obtain ⟨D, N, hD, h | h⟩ := dNotMemAlgebraMap q hqPImpl hq0Impl (a : K) a.ne_zero
  · have hN := nNotMemQ q Q hQP hQq (a : K) D N hD h X Y hX hIndepEqIndepIff
    exact ⟨N, D, hN, hD, h.symm ▸ rfl, by simp⟩
  · have hYX : algebraMap K M ((a : K)⁻¹) * (X : M) = (Y : M) := by
      rw [← hIndepEqIndepIff, map_inv₀, ← mul_assoc, inv_mul_cancel₀ (by simp), one_mul]
    have hN := nNotMemQ q Q hQP hQq _ D N hD h Y X hY hYX
    refine ⟨D, N, hD, hN, ?_, by simp⟩
    change (a : K) * algebraMap (𝓞 K) K N = algebraMap (𝓞 K) K D
    rw [← h, ← mul_assoc, mul_inv_cancel₀ a.ne_zero, one_mul]
omit [IsGalois K M] in
private theorem unitsMembership_2 (S : Finset (Ideal (𝓞 K))) (a : Kˣ) (ha : a ∈ subgroupInProof_31 K S) :
    Units.map (algebraMap K M : K →* M) a ∈ hqGrp_45 K M S := by
  simp only [hqGrp_45, Subgroup.mem_iInf]
  rintro Q ⟨hQ, hAddLeS⟩
  have hq : (Q.under (𝓞 K)).IsMaximal := by have := hQ; infer_instance
  simp only [subgroupInProof_31, Subgroup.mem_iInf] at ha
  have h := ha (Q.under (𝓞 K)) ⟨hq, hAddLeS⟩
  have hqPImpl := hq.isPrime
  have hQP := hQ.isPrime
  rw [powIff] at h ⊢
  obtain ⟨x, y, hx, hy, hxy, -⟩ := h
  refine ⟨algebraMap (𝓞 K) (𝓞 M) x, algebraMap (𝓞 K) (𝓞 M) y, hx, hy, ?_, by simp⟩
  change algebraMap K M (a : K) * algebraMap K M (y : K) = algebraMap K M (x : K)
  rw [← map_mul, hxy]
private theorem unitsEqU (S : Finset (Ideal (𝓞 K))) (σ : Gal(M/K))
    (hσ : ∀ g, g ∈ Subgroup.zpowers σ) (u : Mˣ) (hu : u ∈ hqGrp_45 K M S)
    (hfix : σ (u : M) = u) : ∃ a ∈ subgroupInProof_31 K S, Units.map (algebraMap K M : K →* M) a = u := by
  have hallImpl : ∀ g : Gal(M/K), g (u : M) = u := by
    have hs : σ ∈ MulAction.stabilizer Gal(M/K) (u : M) := hfix
    intro g
    exact (Subgroup.zpowers_le.mpr hs) (hσ g)
  obtain ⟨a0, ha0⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (u : M)).mpr hallImpl
  have h0 : a0 ≠ 0 := by
    rintro rfl
    simp only [map_zero] at ha0
    exact u.ne_zero ha0.symm
  have hmapImpl : Units.map (algebraMap K M : K →* M) (Units.mk0 a0 h0) = u :=
    Units.ext (by simpa using ha0)
  refine ⟨Units.mk0 a0 h0, ?_, hmapImpl⟩
  simp only [subgroupInProof_31, Subgroup.mem_iInf]
  rintro q ⟨hq, hqS⟩
  have := hq
  obtain ⟨Q, hQ, hQq⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 M) q (by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 M))]
    exact bot_le)
  apply aMemSubgroup q hq Q hQ hQq
  rw [hmapImpl]
  simp only [hqGrp_45, Subgroup.mem_iInf] at hu
  change Q.under (𝓞 K) = q at hQq
  exact hu Q ⟨hQ, by rw [hQq]; exact hqS⟩
private theorem rangeEqAlgebraMap_2_subgroup (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) (y : M) :
    ∏ i ∈ Finset.range (Module.finrank K M), (σ ^ i) y = algebraMap K M (Algebra.norm K y) := by
  classical
  rw [Algebra.norm_eq_prod_automorphisms, ← IsGalois.card_aut_eq_finrank,
    ← IsCyclic.image_range_card hσ, Finset.prod_image]
  intro i hi j hj hij
  have ho := orderOf_eq_card_of_forall_mem_zpowers hσ
  exact pow_injOn_Iio_orderOf (by simpa [ho] using hi) (by simpa [ho] using hj) hij
private theorem additiveEqToMul (S : Finset (Ideal (𝓞 K))) (σ : Gal(M/K))
    (z : Additive (hqGrp_45 K M S)) (i : ℕ) :
    (((Additive.toMul ((hqEnd_3 (unitsInProof K M σ) (hqGrp_45 K M S)
      (subgroupMemIInfMem S σ) ^ i) z) : hqGrp_45 K M S) : Mˣ) : M) =
      (σ ^ i) (((z.toMul : hqGrp_45 K M S) : Mˣ) : M) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', pow_succ', AlgEquiv.mul_apply, ← ih]
    rfl
private theorem additiveEqAlgebraMap (S : Finset (Ideal (𝓞 K))) (σ : Gal(M/K))
    (hσ : ∀ g, g ∈ Subgroup.zpowers σ) (z : Additive (hqGrp_45 K M S)) :
    (((Additive.toMul (hqEnd (hqEnd_3 (unitsInProof K M σ) (hqGrp_45 K M S)
      (subgroupMemIInfMem S σ)) (Module.finrank K M) z) : hqGrp_45 K M S) : Mˣ) : M) =
      algebraMap K M (Algebra.norm K (((z.toMul : hqGrp_45 K M S) : Mˣ) : M)) := by
  rw [← rangeEqAlgebraMap_2_subgroup σ hσ]
  unfold hqEnd
  induction Module.finrank K M with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ, ← ih, ← additiveEqToMul S σ z n]
    rfl
private theorem fixedUnitsEquiv (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ)
    (S : Finset (Ideal (𝓞 K))) :
    let φ := hqEnd_3 (unitsInProof K M σ) (hqGrp_45 K M S) (subgroupMemIInfMem S σ)
    ∃ e : Additive (subgroupInProof_31 K S) ≃+ (1 - φ).ker, ∀ a : subgroupInProof_31 K S,
      (((Additive.toMul ((e (Additive.ofMul a)).val) : hqGrp_45 K M S) : Mˣ) : M) =
        algebraMap K M ((a : Kˣ) : K) := by
  classical
  intro φ
  have hkerImpl : ∀ x : Additive (hqGrp_45 K M S), x ∈ (1 - φ).ker ↔ φ x = x := by
    intro x
    change x - φ x = 0 ↔ _
    rw [sub_eq_zero, eq_comm]
  have fIdentity : ∀ z w : Additive (hqGrp_45 K M S),
      (((Additive.toMul z : hqGrp_45 K M S) : Mˣ) : M) =
        (((Additive.toMul w : hqGrp_45 K M S) : Mˣ) : M) → z = w := by
    intro z w h
    exact Additive.toMul.injective (Subtype.ext (Units.ext h))
  let ι : subgroupInProof_31 K S →* hqGrp_45 K M S :=
    ((Units.map (algebraMap K M : K →* M)).comp (subgroupInProof_31 K S).subtype).codRestrict _
      (fun a => unitsMembership_2 S a a.2)
  have hMonoidHomEqBy : ∀ x : Additive (subgroupInProof_31 K S), MonoidHom.toAdditive ι x ∈ (1 - φ).ker := by
    intro x
    rw [hkerImpl]
    apply fIdentity
    change σ (algebraMap K M ((Additive.toMul x : subgroupInProof_31 K S) : Kˣ)) =
      algebraMap K M ((Additive.toMul x : subgroupInProof_31 K S) : Kˣ)
    exact AlgEquiv.commutes σ _
  let ψ : Additive (subgroupInProof_31 K S) →+ (1 - φ).ker := (MonoidHom.toAdditive ι).codRestrict _ hMonoidHomEqBy
  have hψ : Function.Bijective ψ := by
    constructor
    · intro a b h
      have h' := congrArg (fun y : (1 - φ).ker =>
        (((Additive.toMul (y : Additive (hqGrp_45 K M S)) : hqGrp_45 K M S) : Mˣ) : M)) h
      apply Additive.toMul.injective
      apply Subtype.ext
      apply Units.ext
      exact (algebraMap K M).injective h'
    · rintro ⟨y, hy⟩
      rw [hkerImpl] at hy
      obtain ⟨a, ha, hay⟩ := unitsEqU S σ hσ ((Additive.toMul y : hqGrp_45 K M S) : Mˣ)
        (Additive.toMul y).2 (congrArg (fun w : Additive (hqGrp_45 K M S) =>
          (((Additive.toMul w : hqGrp_45 K M S) : Mˣ) : M)) hy)
      refine ⟨Additive.ofMul ⟨a, ha⟩, ?_⟩
      apply Subtype.ext
      apply fIdentity
      exact congrArg (fun v : Mˣ => (v : M)) hay
  exact ⟨AddEquiv.ofBijective ψ hψ, fun _ => rfl⟩

private theorem cardBoundOfSurj {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (H : AddSubgroup A) (F : A →+ B) (hFs : Function.Surjective F) (hN : H ≤ F.ker)
    (hf : Finite (A ⧸ H)) : Nat.card B ≤ Nat.card (A ⧸ H) := by
  let G := QuotientAddGroup.lift H F hN
  apply Nat.card_le_card_of_surjective G
  intro t
  obtain ⟨y, rfl⟩ := hFs t
  exact ⟨QuotientAddGroup.mk y, rfl⟩

set_option maxHeartbeats 800000 in
theorem subgroupLeCard_2 (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal) (k : Ideal (𝓞 K) → ℕ)
    (hfin : Finite (submoduleField (hqEnd_3 (unitsInProof K M σ) (hqGrp_45 K M S) (subgroupMemIInfMem S σ)) (Module.finrank K M))) :
    (subgroupInProof_39 K M S k).relIndex (subgroupInProof_31 K S) ≤
      Nat.card (submoduleField (hqEnd_3 (unitsInProof K M σ) (hqGrp_45 K M S) (subgroupMemIInfMem S σ)) (Module.finrank K M)) := by
  classical
  set φ := hqEnd_3 (unitsInProof K M σ) (hqGrp_45 K M S) (subgroupMemIInfMem S σ) with hφ
  have fIdentity : ∀ z w : Additive (hqGrp_45 K M S),
      (((Additive.toMul z : hqGrp_45 K M S) : Mˣ) : M) =
        (((Additive.toMul w : hqGrp_45 K M S) : Mˣ) : M) → z = w := by
    intro z w h
    exact Additive.toMul.injective (Subtype.ext (Units.ext h))
  obtain ⟨e, he⟩ := fixedUnitsEquiv σ hσ S
  let L := (subgroupInProof_39 K M S k).subgroupOf (subgroupInProof_31 K S)
  let F : (1 - φ).ker →+ Additive (subgroupInProof_31 K S ⧸ L) :=
    (MonoidHom.toAdditive (QuotientGroup.mk' L)).comp e.symm.toAddMonoidHom
  have hFs : Function.Surjective F := by
    intro t
    obtain ⟨s, hs⟩ := QuotientGroup.mk'_surjective L (Additive.toMul t)
    refine ⟨e (Additive.ofMul s), ?_⟩
    change Additive.ofMul (QuotientGroup.mk' L (Additive.toMul (e.symm (e (Additive.ofMul s))))) = t
    rw [AddEquiv.symm_apply_apply, toMul_ofMul, hs, ofMul_toMul]
  have hN : (hqEnd φ (Module.finrank K M)).range.addSubgroupOf (1 - φ).ker ≤ F.ker := by
    intro y hy
    rw [AddSubgroup.mem_addSubgroupOf] at hy
    obtain ⟨z, hz⟩ := AddMonoidHom.mem_range.mp hy
    let nz : subgroupInProof_31 K S := ⟨Units.map (Algebra.norm K : M →* K)
      ((Additive.toMul z : hqGrp_45 K M S) : Mˣ), unitsMemSubgroup_2 S _ (Additive.toMul z).2⟩
    have hValueEqZero_24 : e (Additive.ofMul nz) = y := by
      apply Subtype.ext
      apply fIdentity
      rw [he nz, ← hz]
      exact (additiveEqAlgebraMap S σ hσ z).symm
    have hsy : e.symm y = Additive.ofMul nz := by rw [← hValueEqZero_24, AddEquiv.symm_apply_apply]
    rw [AddMonoidHom.mem_ker]
    change Additive.ofMul (QuotientGroup.mk' L (Additive.toMul (e.symm y))) = 0
    rw [hsy, toMul_ofMul, ← ofMul_one]
    congr 1
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    exact unitsMemSubgroup S k _
  exact cardBoundOfSurj (A := ↥((1 - φ).ker)) (B := Additive (subgroupInProof_31 K S ⧸ L))
    ((hqEnd φ (Module.finrank K M)).range.addSubgroupOf (1 - φ).ker) F hFs hN hfin
end HQField
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/FinrankBound.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
theorem finrankBound_56 (hcyc : IsCyclic Gal(M/K)) (S : Finset (Ideal (𝓞 K)))
    (hS : ∀ p ∈ S, p.IsMaximal) (hK : IdealSpanCondition_4 K (· ∈ S))
    (isDedekindDomainHeightOneSpectrum_8 : ∀ p : Ideal (𝓞 K), p.IsMaximal → IdealIsMaximalCondition K M p → p ∈ S) (k : Ideal (𝓞 K) → ℕ) :
    Module.finrank K M * (subgroupInProof_39 K M S k).relIndex (subgroupInProof_31 K S) ≤
      (∏ p ∈ S, Module.finrank K M / cardIdeal K M p) * 2 ^ (infinitePlaceIsReal_2 K M).card := by
  obtain ⟨σ, hσ⟩ := hcyc.exists_generator
  have hn : 0 < Module.finrank K M := Module.finrank_pos
  obtain ⟨hfin, hq⟩ := HQField.finrankIdentity_42 σ hσ S hS
  have h2 := HQField.cardEqOne_4 σ hσ S hS hK isDedekindDomainHeightOneSpectrum_8
  have h3 := HQField.subgroupLeCard_2 σ hσ S hS k hfin.1
  unfold HQEnd.hqCardSub at hq
  rw [h2, Nat.cast_one, div_one] at hq
  have hn' : (Module.finrank K M : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have key : Module.finrank K M * Nat.card (HQEnd.submoduleField (HQField.hqEnd_3 (HQField.unitsInProof K M σ)
      (HQField.hqGrp_45 K M S) (HQField.subgroupMemIInfMem S σ)) (Module.finrank K M)) =
      (∏ p ∈ S, Module.finrank K M / cardIdeal K M p) * 2 ^ (infinitePlaceIsReal_2 K M).card := by
    have : ((Module.finrank K M : ℕ) : ℚ) * (Nat.card (HQEnd.submoduleField (HQField.hqEnd_3 (HQField.unitsInProof K M σ)
      (HQField.hqGrp_45 K M S) (HQField.subgroupMemIInfMem S σ)) (Module.finrank K M)) : ℚ) =
      ((∏ p ∈ S, Module.finrank K M / cardIdeal K M p : ℕ) : ℚ) * 2 ^ (infinitePlaceIsReal_2 K M).card := by
      rw [hq]; field_simp
    exact_mod_cast this
  rw [← key]
  exact Nat.mul_le_mul_left _ h3
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/ArtinReciprocity/InertiaIffRamificationIdx.lean
section
namespace DeductionImpl
namespace IicPrimeCardCondition
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]
theorem mulInvMemInertiaSubgroupEq {σ τ : Gal(L/K)} {Q : Ideal (𝓞 L)}
    (hI : Q.inertia Gal(L/K) = ⊥) (h1 : IsArithFrobAt (𝓞 K) σ Q)
    (h2 : IsArithFrobAt (𝓞 K) τ Q) : σ = τ := by
  have h := h1.mul_inv_mem_inertia h2
  rw [hI, Subgroup.mem_bot] at h
  exact mul_inv_eq_one.mp h
private theorem orderOfEqInertiaDeg_2 {σ : Gal(L/K)} {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    (hI : Q.inertia Gal(L/K) = ⊥) (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    orderOf σ = Q.inertiaDeg (𝓞 K) := by
  classical
  have : (Q.under (𝓞 K)).IsMaximal := Ideal.IsMaximal.under (𝓞 K) Q
  let : Field ((𝓞 K) ⧸ Q.under (𝓞 K)) := Ideal.Quotient.field _
  let : Field ((𝓞 L) ⧸ Q) := Ideal.Quotient.field Q
  have : Finite ((𝓞 K) ⧸ Q.under (𝓞 K)) :=
    Finite.of_injective _ Ideal.algebraMap_quotient_injective
  let : Fintype ((𝓞 K) ⧸ Q.under (𝓞 K)) := Fintype.ofFinite _
  let φ := Ideal.Quotient.stabilizerHom Q (Q.under (𝓞 K)) Gal(L/K)
  have hinj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff, Ideal.Quotient.ker_stabilizerHom]
    ext g
    constructor
    · intro hg
      have hg' : (g : Gal(L/K)) ∈ Q.inertia Gal(L/K) := fun x => hg x
      rw [hI, Subgroup.mem_bot] at hg'
      exact (Subgroup.mem_bot).mpr (Subtype.ext hg')
    · intro hg
      rw [Subgroup.mem_bot] at hg
      rw [hg]
      exact Subgroup.one_mem _
  have hφ : φ ⟨σ, hσ.mem_stabilizer⟩ =
      FiniteField.frobeniusAlgEquivOfAlgebraic ((𝓞 K) ⧸ Q.under (𝓞 K)) ((𝓞 L) ⧸ Q) := by
    ext x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
    have h := hσ.mk_apply x
    rw [Nat.card_eq_fintype_card] at h
    exact h
  have hc : orderOf σ =
      orderOf (⟨σ, hσ.mem_stabilizer⟩ : MulAction.stabilizer Gal(L/K) Q) :=
    Subgroup.orderOf_coe (⟨σ, hσ.mem_stabilizer⟩ : MulAction.stabilizer Gal(L/K) Q)
  rw [hc, ← orderOf_injective φ hinj, hφ, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic,
    Ideal.inertiaDeg_eq_of_isMaximal (Q.under (𝓞 K)) Q]
theorem mulActionEqSubgroup {σ : Gal(L/K)} {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    (hI : Q.inertia Gal(L/K) = ⊥) (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    MulAction.stabilizer Gal(L/K) Q = Subgroup.zpowers σ := by
  have hcard := Ideal.card_stabilizer_eq_card_inertia_mul_finrank (G := Gal(L/K))
    (Q.under (𝓞 K)) Q
  rw [hI, Subgroup.card_bot, one_mul] at hcard
  symm
  apply Subgroup.eq_of_le_of_card_ge
  · exact (Subgroup.zpowers_le (G := Gal(L/K))).mpr hσ.mem_stabilizer
  · rw [hcard, Nat.card_zpowers, orderOfEqInertiaDeg_2 hI hσ]
theorem orderOfEqInertiaDeg {σ : Gal(L/K)} {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    (hI : Q.inertia Gal(L/K) = ⊥) (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    orderOf σ = Q.inertiaDeg (𝓞 K) :=
  orderOfEqInertiaDeg_2 hI hσ
theorem inertiaIffRamificationIdx {Q : Ideal (𝓞 L)} [Q.IsMaximal] :
    Q.inertia Gal(L/K) = ⊥ ↔ Q.ramificationIdx (𝓞 K) = 1 := by
  rw [← Subgroup.card_eq_one,
    Ideal.card_inertia_eq_ramificationIdxIn (Q.under (𝓞 K)) Q,
    Ideal.ramificationIdxIn_eq_ramificationIdx (Q.under (𝓞 K)) Q Gal(L/K)]
end
end IicPrimeCardCondition
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/SubgroupAdicCompletion.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
open scoped TensorProduct
open NumberField
variable (K : Type) [Field K] [NumberField K]
noncomputable def hqAdicSub_3 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (k : ℕ) : Subgroup (v.adicCompletion K)ˣ :=
  Subgroup.closure {u | Valued.v (u : v.adicCompletion K) = 1 ∧
    Valued.v ((u : v.adicCompletion K) - 1) ≤
      ((Multiplicative.ofAdd (-(k : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ))}
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/IndexNeZero.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
open scoped TensorProduct
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
private lemma valuedEqValuation (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (c : K) :
    Valued.v (algebraMap K (v.adicCompletion K) c) = v.valuation K c :=
  valuedAdicCompletion_eq_valuation' v c
private lemma valuationEqIntValuation_3 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) :
    v.valuation K (x : K) = v.intValuation x :=
  valuation_of_algebraMap v x
private lemma multiplicativeEqWithZero (k : ℕ) :
    ((Multiplicative.ofAdd (-(k : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) =
      WithZero.exp (-(k : ℤ)) := rfl
private lemma subgroupLeComap_2 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (k : ℕ) :
    hqGrp_20 K v.asIdeal k ≤ (hqAdicSub_3 K v k).comap
      (Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K)) := by
  unfold hqGrp_20
  rw [Subgroup.closure_le]
  rintro a ⟨x, y, hx, hy, he, hm⟩
  rw [SetLike.mem_coe, Subgroup.mem_comap]
  apply Subgroup.subset_closure
  have hy0 : (y : K) ≠ 0 := by
    intro h
    apply hy
    have : y = 0 := by exact_mod_cast h
    rw [this]
    exact zero_mem _
  have hxv : v.valuation K (x : K) = 1 := by
    rw [valuationEqIntValuation_3]
    exact intValuation_eq_one_iff.mpr hx
  have hyv : v.valuation K (y : K) = 1 := by
    rw [valuationEqIntValuation_3]
    exact intValuation_eq_one_iff.mpr hy
  have hxy : v.valuation K ((x : K) - (y : K)) ≤ WithZero.exp (-(k : ℤ)) := by
    have : ((x : K) - (y : K)) = ((x - y : 𝓞 K) : K) := by push_cast; ring
    rw [this, valuationEqIntValuation_3]
    exact (intValuation_le_pow_iff_mem v _ k).mpr hm
  have haK : (a : K) = (x : K) / (y : K) := by
    rw [eq_div_iff hy0]
    exact he
  refine ⟨?_, ?_⟩
  · rw [Units.coe_map, MonoidHom.coe_coe, valuedEqValuation, haK, map_div₀, hxv, hyv, div_one]
  · rw [Units.coe_map, MonoidHom.coe_coe, multiplicativeEqWithZero]
    have h1 : algebraMap K (v.adicCompletion K) (a : K) - 1 =
        algebraMap K (v.adicCompletion K) ((a : K) - 1) := by
      rw [map_sub, map_one]
    have h2 : (a : K) - 1 = ((x : K) - (y : K)) / (y : K) := by
      rw [haK]
      field_simp
    rw [h1, valuedEqValuation, h2, map_div₀, hyv, div_one]
    exact hxy
private lemma unitsMembership (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (k : ℕ)
    (x : (v.adicCompletion K)ˣ) :
    ∃ a : Kˣ, (Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K) a)⁻¹ * x ∈
      hqAdicSub_3 K v k := by
  obtain ⟨π, hπ⟩ := v.intValuation_exists_uniformizer
  have hx0 : (x : v.adicCompletion K) ≠ 0 := x.ne_zero
  have hValuedDistinct : Valued.v (x : v.adicCompletion K) ≠ 0 := by
    rwa [ne_eq, Valuation.zero_iff]
  set z : v.adicCompletion K := (x : v.adicCompletion K) * algebraMap K (v.adicCompletion K) ((π : K) ^ k)
    with hz
  have hzvImpl : Valued.v z = Valued.v (x : v.adicCompletion K) * WithZero.exp (-(k : ℤ)) := by
    rw [hz, Valuation.map_mul, valuedEqValuation, map_pow, valuationEqIntValuation_3, hπ, ← WithZero.exp_nsmul]
    congr 2
    simp
  have hz0Impl : Valued.v z ≠ 0 := by
    rw [hzvImpl]
    exact mul_ne_zero hValuedDistinct (by simp)
  have hs : {y : v.adicCompletion K | Valued.v (y - x) < Valued.v z} ∈ nhds (x : v.adicCompletion K) := by
    rw [Valued.mem_nhds]
    refine ⟨Units.mk0 (Valued.v.restrict z) (by simpa using hz0Impl), fun y hy => ?_⟩
    exact (Valuation.restrict_lt_iff _).mp hy
  obtain ⟨_, hy, a, rfl⟩ := mem_closure_iff_nhds.mp (denseRange_algebraMap K v (x : v.adicCompletion K)) _ hs
  have hy' : Valued.v (algebraMap K (v.adicCompletion K) a - x) <
      Valued.v (x : v.adicCompletion K) * WithZero.exp (-(k : ℤ)) := by
    rw [← hzvImpl]
    exact hy
  have hexpImpl : WithZero.exp (-(k : ℤ)) ≤ (1 : WithZero (Multiplicative ℤ)) := by
    rw [← WithZero.exp_zero, WithZero.exp_le_exp]
    omega
  have hlt : Valued.v (algebraMap K (v.adicCompletion K) a - x) < Valued.v (x : v.adicCompletion K) :=
    lt_of_lt_of_le hy' (mul_le_of_le_one_right' hexpImpl)
  have hav : Valued.v (algebraMap K (v.adicCompletion K) a) = Valued.v (x : v.adicCompletion K) :=
    Valuation.map_eq_of_sub_lt _ hlt
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero, Valuation.map_zero] at hav
    exact hValuedDistinct hav.symm
  have hA0Impl : algebraMap K (v.adicCompletion K) a ≠ 0 := by
    rw [ne_eq, map_eq_zero]
    exact ha0
  refine ⟨Units.mk0 a ha0, Subgroup.subset_closure ⟨?_, ?_⟩⟩
  · rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map, MonoidHom.coe_coe, Units.val_mk0,
      Valuation.map_mul, map_inv₀, hav, inv_mul_cancel₀ hValuedDistinct]
  · rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map, MonoidHom.coe_coe, Units.val_mk0,
      multiplicativeEqWithZero]
    have h1 : (algebraMap K (v.adicCompletion K) a)⁻¹ * (x : v.adicCompletion K) - 1 =
        (algebraMap K (v.adicCompletion K) a)⁻¹ * ((x : v.adicCompletion K) - algebraMap K (v.adicCompletion K) a) := by
      field_simp
    rw [h1, Valuation.map_mul, map_inv₀, hav, Valuation.map_sub_swap]
    rw [inv_mul_le_iff₀ (zero_lt_iff.mpr hValuedDistinct)]
    exact hy'.le
private lemma finrankMemSubgroup (u : Kˣ) : u ^ Module.finrank K M ∈ hqGrp_48 K M :=
  ⟨Units.map (algebraMap K M : K →* M) u, Units.ext (by simp [Algebra.norm_algebraMap])⟩
private lemma localIndexNeZero (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (k : ℕ) :
    localIndexImpl K M v.asIdeal k ≠ 0 := by
  classical
  obtain ⟨π, hπ⟩ := v.intValuation_exists_uniformizer
  have hValueNeZero : (π : K) ≠ 0 := by
    intro h
    have h' : π = 0 := by exact_mod_cast h
    rw [h', map_zero] at hπ
    exact WithZero.zero_ne_coe hπ
  set adicCompletionInProof_2 : Kˣ := Units.mk0 (π : K) hValueNeZero with hVMembership_2
  set n := Module.finrank K M with hn
  have hnpos : 0 < n := Module.finrank_pos
  set I : Ideal (𝓞 K) := v.asIdeal ^ (k + 1) with hI
  have hI0 : I ≠ ⊥ := pow_ne_zero _ v.ne_bot
  have : Finite (𝓞 K ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient hI0
  have hSurjectiveEqIdeal_2 : Function.Surjective (Ideal.Quotient.mk I) := Ideal.Quotient.mk_surjective
  set rep := Function.surjInv hSurjectiveEqIdeal_2 with repSurjInv
  have hrep : ∀ q, Ideal.Quotient.mk I (rep q) = q := Function.surjInv_eq hSurjectiveEqIdeal_2
  let g : Fin n × (𝓞 K ⧸ I) × (𝓞 K ⧸ I) → Kˣ ⧸ (hqGrp_20 K v.asIdeal k ⊔ hqGrp_48 K M) := fun t =>
    if h : ((rep t.2.1 : 𝓞 K) : K) ≠ 0 ∧ ((rep t.2.2 : 𝓞 K) : K) ≠ 0 then
      ((adicCompletionInProof_2 ^ (t.1 : ℕ) * Units.mk0 (((rep t.2.1 : 𝓞 K) : K) / ((rep t.2.2 : 𝓞 K) : K))
        (div_ne_zero h.1 h.2) : Kˣ) : Kˣ ⧸ (hqGrp_20 K v.asIdeal k ⊔ hqGrp_48 K M))
    else 1
  have hIp : I ≤ v.asIdeal := Ideal.pow_le_self (Nat.succ_ne_zero k)
  have hIk : I ≤ v.asIdeal ^ k := Ideal.pow_le_pow_right (Nat.le_succ k)
  have hne0 : ∀ r : 𝓞 K, r ∉ v.asIdeal → (r : K) ≠ 0 := by
    intro r hr h
    apply hr
    have : r = 0 := by exact_mod_cast h
    rw [this]
    exact zero_mem _
  have hg : Function.Surjective g := by
    intro c
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
    have hav : v.valuation K (a : K) ≠ 0 := by
      rw [ne_eq, Valuation.zero_iff]
      exact a.ne_zero
    set z := WithZero.log (v.valuation K (a : K)) with hz
    set b : Kˣ := a * adicCompletionInProof_2 ^ z with hb
    have hValuationLtOne : v.valuation K (adicCompletionInProof_2 : K) = WithZero.exp (-1 : ℤ) := by
      rw [hVMembership_2, Units.val_mk0, valuationEqIntValuation_3, hπ]
    have hbv : v.valuation K (b : K) = 1 := by
      rw [hb, Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀, hValuationLtOne,
        ← WithZero.exp_log hav, ← hz, ← WithZero.exp_zsmul, ← WithZero.exp_add]
      simp
    obtain ⟨m, d, hmdImpl⟩ := exists_primeCompl_mul_eq_of_integer v (b : K) hbv.le
    have hd : (d : 𝓞 K) ∉ v.asIdeal := d.2
    have hFinrankEqBy_4 : (b : K) * ((d : 𝓞 K) : K) = ((m : 𝓞 K) : K) := hmdImpl
    have hm : m ∉ v.asIdeal := by
      rw [← intValuation_eq_one_iff, ← valuationEqIntValuation_3, ← hFinrankEqBy_4, map_mul, hbv, one_mul,
        valuationEqIntValuation_3, intValuation_eq_one_iff]
      exact hd
    have h1 : rep (Ideal.Quotient.mk I m) - m ∈ I := Ideal.Quotient.eq.mp (hrep _)
    have h2 : rep (Ideal.Quotient.mk I (d : 𝓞 K)) - (d : 𝓞 K) ∈ I := Ideal.Quotient.eq.mp (hrep _)
    have hr1 : rep (Ideal.Quotient.mk I m) ∉ v.asIdeal := by
      intro h
      apply hm
      have := sub_mem h (hIp h1)
      simpa using this
    have hr2Impl : rep (Ideal.Quotient.mk I (d : 𝓞 K)) ∉ v.asIdeal := by
      intro h
      apply hd
      have := sub_mem h (hIp h2)
      simpa using this
    set i : ℤ := (-z) % (n : ℤ) with hi
    set q : ℤ := (-z) / (n : ℤ) with hq
    have hi0Impl : 0 ≤ i := Int.emod_nonneg _ (by exact_mod_cast hnpos.ne')
    have hinImpl : i < n := Int.emod_lt_of_pos _ (by exact_mod_cast hnpos)
    refine ⟨(⟨i.toNat, by omega⟩, Ideal.Quotient.mk I m, Ideal.Quotient.mk I (d : 𝓞 K)), ?_⟩
    dsimp only [g]
    split_ifs with hc
    swap
    · exact absurd ⟨hne0 _ hr1, hne0 _ hr2Impl⟩ hc
    rw [QuotientGroup.eq]
    set r1 := rep (Ideal.Quotient.mk I m) with repIdeal_2
    set r2 := rep (Ideal.Quotient.mk I (d : 𝓞 K)) with repIdeal_3
    set w : Kˣ := Units.mk0 ((r1 : K) / (r2 : K)) (div_ne_zero hc.1 hc.2) with hw
    have ha : a = adicCompletionInProof_2 ^ (i.toNat : ℕ) * b * (adicCompletionInProof_2 ^ q) ^ n := by
      have e1 : a = b * adicCompletionInProof_2 ^ (-z) := by
        rw [hb, mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
      have e2 : (adicCompletionInProof_2 ^ (i.toNat : ℕ) : Kˣ) = adicCompletionInProof_2 ^ i := by
        rw [← zpow_natCast, Int.toNat_of_nonneg hi0Impl]
      have e3Impl : adicCompletionInProof_2 ^ (-z) = adicCompletionInProof_2 ^ i * (adicCompletionInProof_2 ^ q) ^ n := by
        rw [← zpow_natCast (adicCompletionInProof_2 ^ q), ← zpow_mul, ← zpow_add]
        congr 1
        have := Int.emod_add_mul_ediv (-z) (n : ℤ)
        rw [← hi, ← hq] at this
        linarith
      rw [e2, e1, e3Impl, ← mul_assoc, mul_comm b]
    have hwb : w⁻¹ * b ∈ hqGrp_20 K v.asIdeal k := by
      apply Subgroup.subset_closure
      refine ⟨m * r2, (d : 𝓞 K) * r1, ?_, ?_, ?_, ?_⟩
      · exact fun h => (Ideal.IsPrime.mem_or_mem v.isPrime h).elim hm hr2Impl
      · exact fun h => (Ideal.IsPrime.mem_or_mem v.isPrime h).elim hd hr1
      · rw [Units.val_mul, Units.val_inv_eq_inv_val, hw, Units.val_mk0]
        push_cast
        have hAdicCompletion := hc.1
        have hAdicCompletion_2 := hc.2
        field_simp
        linear_combination hFinrankEqBy_4
      · have e : m * r2 - (d : 𝓞 K) * r1 = m * (r2 - (d : 𝓞 K)) - (d : 𝓞 K) * (r1 - m) := by ring
        rw [e]
        exact hIk (sub_mem (Ideal.mul_mem_left _ _ h2) (Ideal.mul_mem_left _ _ h1))
    have hgoal : (adicCompletionInProof_2 ^ (i.toNat : ℕ) * w)⁻¹ * a = (w⁻¹ * b) * (adicCompletionInProof_2 ^ q) ^ n := by
      rw [ha]
      group
    rw [hgoal]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hwb)
      (Subgroup.mem_sup_right (finrankMemSubgroup (adicCompletionInProof_2 ^ q)))
  have : Finite (Kˣ ⧸ (hqGrp_20 K v.asIdeal k ⊔ hqGrp_48 K M)) := Finite.of_surjective g hg
  exact Subgroup.index_ne_zero_of_finite
theorem indexNeZero (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (k : ℕ)
    (H : Subgroup (v.adicCompletion K)ˣ)
    (hH : ∀ y : Mˣ, Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K)
      (Units.map (Algebra.norm K : M →* K) y) ∈ H) :
    (hqAdicSub_3 K v k ⊔ H).index ≤ localIndexImpl K M v.asIdeal k ∧ localIndexImpl K M v.asIdeal k ≠ 0 := by
  classical
  have hφ : Function.Surjective ((QuotientGroup.mk' (hqAdicSub_3 K v k ⊔ H)).comp
      (Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K))) := by
    intro c
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
    obtain ⟨a, ha⟩ := unitsMembership v k x
    refine ⟨a, ?_⟩
    rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
    exact Subgroup.mem_sup_left ha
  have hle : hqGrp_20 K v.asIdeal k ⊔ hqGrp_48 K M ≤ ((QuotientGroup.mk' (hqAdicSub_3 K v k ⊔ H)).comp
      (Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K))).ker := by
    rw [sup_le_iff]
    constructor
    · intro a ha
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact Subgroup.mem_sup_left (subgroupLeComap_2 v k ha)
    · rintro _ ⟨y, rfl⟩
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact Subgroup.mem_sup_right (hH y)
  have hkerImpl : ((QuotientGroup.mk' (hqAdicSub_3 K v k ⊔ H)).comp
      (Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K))).ker.index =
      (hqAdicSub_3 K v k ⊔ H).index := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hφ, Subgroup.card_top]
    rfl
  have hNeInProof := localIndexNeZero (M := M) v k
  refine ⟨?_, hNeInProof⟩
  rw [← hkerImpl]
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hNeInProof) (Subgroup.index_dvd_of_le hle)
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/FinrankLeLocalIndex.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
open scoped TensorProduct
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
private theorem idealEqInertiaDegIn (p : Ideal (𝓞 K)) [hp : p.IsMaximal] (I : Ideal (𝓞 M))
    (hI : I ≠ ⊥) : ∃ (m : ℕ) (J : Ideal (𝓞 K)),
      Ideal.relNorm (𝓞 K) I = p ^ (p.inertiaDegIn (𝓞 M) * m) * J ∧ ¬ J ≤ p := by
  rw [← Ideal.prod_normalizedFactors_eq_self hI]
  refine Multiset.prod_induction (fun I => ∃ (m : ℕ) (J : Ideal (𝓞 K)),
      Ideal.relNorm (𝓞 K) I = p ^ (p.inertiaDegIn (𝓞 M) * m) * J ∧ ¬ J ≤ p) _ ?_ ?_ ?_
  · rintro a b ⟨m₁, J₁, h₁, n₁⟩ ⟨m₂, J₂, h₂, n₂⟩
    refine ⟨m₁ + m₂, J₁ * J₂, ?_, ?_⟩
    · rw [map_mul, h₁, h₂, mul_add, pow_add]
      ring
    · intro h
      rcases hp.isPrime.mul_le.mp h with h | h
      · exact n₁ h
      · exact n₂ h
  · refine ⟨0, 1, ?_, ?_⟩
    · simp
    · rw [Ideal.one_eq_top, top_le_iff]
      exact hp.ne_top
  · intro Q hQ
    have hQ' : Q ≠ ⊥ := UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hQ
    rw [Ideal.mem_normalizedFactors_iff hI] at hQ
    have : Q.IsPrime := hQ.1
    have : Q.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hQ' hQ.1
    have hSubringGtMvPolynomial : (Q.under (𝓞 K)).IsMaximal := Ideal.IsMaximal.under (𝓞 K) Q
    rw [Ideal.relNorm_eq_pow_of_isMaximal Q (Q.under (𝓞 K))]
    by_cases hP : Q.under (𝓞 K) = p
    · have : Q.LiesOver p := ⟨hP.symm⟩
      refine ⟨1, 1, ?_, ?_⟩
      · rw [Ideal.inertiaDegIn_eq_inertiaDeg p Q Gal(M/K), hP]
        simp
      · rw [Ideal.one_eq_top, top_le_iff]
        exact hp.ne_top
    · refine ⟨0, Q.under (𝓞 K) ^ Q.inertiaDeg (𝓞 K), by simp, ?_⟩
      intro h
      exact hP (hSubringGtMvPolynomial.eq_of_le hp.ne_top (hp.isPrime.le_of_pow_le h))
private theorem intValuationEqWithZero (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (c : 𝓞 K)
    (k : ℕ) (J : Ideal (𝓞 K)) (hc : Ideal.span {c} = v.asIdeal ^ k * J) (hJImpl : ¬ J ≤ v.asIdeal) :
    v.intValuation c = WithZero.exp (-(k : ℤ)) := by
  apply le_antisymm
  · rw [IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_dvd, hc]
    exact dvd_mul_right _ _
  · rw [IsDedekindDomain.HeightOneSpectrum.exp_le_intValuation_iff_emultiplicity_le, hc,
      emultiplicity_mul (Ideal.prime_of_isPrime v.ne_bot v.isPrime),
      emultiplicity_pow_self_of_prime (Ideal.prime_of_isPrime v.ne_bot v.isPrime),
      emultiplicity_eq_zero.mpr (fun h => hJImpl (Ideal.le_of_dvd h))]
    simp
private noncomputable def multiplicativeZMod (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (f : ℕ) :
    Kˣ →* Multiplicative (ZMod f) :=
  MonoidHom.mk' (fun x => Multiplicative.ofAdd (((v.valuation K (x : K)).log : ℤ) : ZMod f))
    (by
      intro x y
      have hx : v.valuation K (x : K) ≠ 0 := (Valuation.ne_zero_iff _).2 x.ne_zero
      have hy : v.valuation K (y : K) ≠ 0 := (Valuation.ne_zero_iff _).2 y.ne_zero
      simp only [Units.val_mul, map_mul, WithZero.log_mul hx hy, Int.cast_add, ofAdd_add])
private theorem surjectiveMultiplicativeZMod (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (f : ℕ) :
    Function.Surjective (multiplicativeZMod v f) := by
  intro z
  obtain ⟨m, hm⟩ := ZMod.intCast_surjective (Multiplicative.toAdd z)
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer K
  have hValueNeZero : π ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    exact WithZero.zero_ne_coe hπ
  refine ⟨(Units.mk0 π hValueNeZero) ^ (-m), ?_⟩
  rw [map_zpow]
  have h1 : multiplicativeZMod v f (Units.mk0 π hValueNeZero) = Multiplicative.ofAdd ((-1 : ℤ) : ZMod f) := by
    simp [multiplicativeZMod, hπ, WithZero.log_exp]
  rw [h1, ← ofAdd_zsmul]
  apply Multiplicative.toAdd.injective
  simp [← hm]
private theorem multiplicativeZModEqF (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (f : ℕ)
    (hf : f ≠ 0) : (multiplicativeZMod v f).ker.index = f := by
  have : NeZero f := ⟨hf⟩
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr (surjectiveMultiplicativeZMod v f), Subgroup.card_top,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
private theorem inertiaDegInNeZero (p : Ideal (𝓞 K)) [hp : p.IsMaximal] (hNeInProof : p ≠ ⊥)
    (c : 𝓞 M) (hc : c ≠ 0) :
    ((p.inertiaDegIn (𝓞 M) : ℕ) : ℤ) ∣ ((⟨p, hp.isPrime, hNeInProof⟩ : IsDedekindDomain.HeightOneSpectrum
      (𝓞 K)).valuation K (Algebra.norm K (algebraMap (𝓞 M) M c))).log ∧
      ((⟨p, hp.isPrime, hNeInProof⟩ : IsDedekindDomain.HeightOneSpectrum
      (𝓞 K)).valuation K (Algebra.norm K (algebraMap (𝓞 M) M c))) ≠ 0 := by
  set v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨p, hp.isPrime, hNeInProof⟩
  have hspanImpl : Ideal.span {c} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact hc
  obtain ⟨m, J, hJImpl, hJpImpl⟩ := idealEqInertiaDegIn (M := M) p (Ideal.span {c}) hspanImpl
  rw [Ideal.relNorm_singleton] at hJImpl
  have hvalImpl := intValuationEqWithZero v _ _ J hJImpl hJpImpl
  rw [← Algebra.algebraMap_intNorm (A := 𝓞 K) (B := 𝓞 M),
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, hvalImpl, WithZero.log_exp]
  refine ⟨⟨-(m : ℤ), by push_cast; ring⟩, WithZero.coe_ne_zero⟩
theorem finrankLeLocalIndex (p : Ideal (𝓞 K)) (hp : p.IsMaximal)
    (hunr : ¬ IdealIsMaximalCondition K M p) (k : ℕ) :
    Module.finrank K M / cardIdeal K M p ≤ localIndexImpl K M p k := by
  have hNeInProof : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)
  set v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨p, hp.isPrime, hNeInProof⟩ with hvImpl
  set f := p.inertiaDegIn (𝓞 M) with hfdefImpl
  have hf : f ≠ 0 := Ideal.inertiaDegIn_ne_zero Gal(M/K) (p := p)
  have hnum : cardIdeal K M p = (p.primesOver (𝓞 M)).ncard := by
    rw [cardIdeal, ← Nat.card_coe_set_eq]
    refine Nat.card_congr (Equiv.subtypeEquivRight (fun Q => ?_))
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1.isPrime, ⟨h2.symm⟩⟩
    · rintro ⟨h1, h2⟩
      exact ⟨Ideal.IsMaximal.of_liesOver_isMaximal Q p, h2.over.symm⟩
  have he : p.ramificationIdxIn (𝓞 M) = 1 := by
    obtain ⟨Q⟩ : Nonempty (p.primesOver (𝓞 M)) := inferInstance
    have := Q.2.1
    have := Q.2.2
    have : Q.1.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q.1 p
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx p Q.1 Gal(M/K)]
    apply (DeductionImpl.IicPrimeCardCondition.inertiaIffRamificationIdx (K := K)).mp
    by_contra h
    exact hunr ⟨Q.1, inferInstance, Q.2.2.over.symm, h⟩
  have hIdealIdentity_16 := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p (𝓞 M) Gal(M/K)
  rw [he, one_mul, IsGalois.card_aut_eq_finrank] at hIdealIdentity_16
  have hg := IsDedekindDomain.primesOver_ncard_ne_zero p (𝓞 M)
  have hdivImpl : Module.finrank K M / cardIdeal K M p = f := by
    rw [hnum, ← hIdealIdentity_16, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hg)]
  rw [hdivImpl]
  have h0 : localIndexImpl K M p k ≠ 0 :=
    (indexNeZero (M := M) v k ⊤ (fun _ => Subgroup.mem_top _)).2
  apply Nat.le_of_dvd (Nat.pos_of_ne_zero h0)
  have hle : hqGrp_20 K p k ⊔ hqGrp_48 K M ≤ (multiplicativeZMod v f).ker := by
    refine sup_le ?_ ?_
    · rw [hqGrp_20, Subgroup.closure_le]
      rintro a ⟨x, y, hx, hy, hxy, -⟩
      have hvx : v.valuation K (algebraMap (𝓞 K) K x) = 1 :=
        by
        rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
        exact IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff.mpr hx
      have hvy : v.valuation K (algebraMap (𝓞 K) K y) = 1 :=
        by
        rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
        exact IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff.mpr hy
      have ha : v.valuation K (a : K) = 1 := by
        have := congrArg (v.valuation K) hxy
        rw [map_mul] at this
        have e1 : v.valuation K (x : K) = 1 := hvx
        have e2 : v.valuation K (y : K) = 1 := hvy
        rw [e1, e2, mul_one] at this
        exact this
      show multiplicativeZMod v f a = 1
      simp [multiplicativeZMod, ha]
    · rintro _ ⟨y, rfl⟩
      show multiplicativeZMod v f _ = 1
      obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (𝓞 M) (y : M)
      have hb0Impl : b ≠ 0 := nonZeroDivisors.ne_zero hb
      have hbMImpl : algebraMap (𝓞 M) M b ≠ 0 := by
        simpa using hb0Impl
      have ha0 : a ≠ 0 := by
        rintro rfl
        rw [map_zero, zero_div] at hab
        exact y.ne_zero hab.symm
      have hyb : (y : M) * algebraMap (𝓞 M) M b = algebraMap (𝓞 M) M a := by
        rw [← hab, div_mul_cancel₀ _ hbMImpl]
      have hN := congrArg (fun t => v.valuation K (Algebra.norm K t)) hyb
      simp only [map_mul] at hN
      obtain ⟨uniformPointsSucc, sumLeMul⟩ := inertiaDegInNeZero (M := M) p hNeInProof a ha0
      obtain ⟨dbImpl, nb⟩ := inertiaDegInNeZero (M := M) p hNeInProof b hb0Impl
      have hny : v.valuation K (Algebra.norm K (y : M)) ≠ 0 := by
        intro h
        rw [h, zero_mul] at hN
        exact sumLeMul hN.symm
      have differentiableOnEqExp := congrArg WithZero.log hN
      rw [WithZero.log_mul hny nb] at differentiableOnEqExp
      have hd : (f : ℤ) ∣ (v.valuation K (Algebra.norm K (y : M))).log := by
        have : (v.valuation K (Algebra.norm K (y : M))).log =
            (v.valuation K (Algebra.norm K (algebraMap (𝓞 M) M a))).log -
            (v.valuation K (Algebra.norm K (algebraMap (𝓞 M) M b))).log := by
          rw [← differentiableOnEqExp]
          ring
        rw [this]
        exact dvd_sub uniformPointsSucc dbImpl
      simp only [multiplicativeZMod, MonoidHom.mk'_apply, Units.coe_map, MonoidHom.coe_coe]
      rw [← ofAdd_zero]
      congr 1
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ f).mpr hd
  have := Subgroup.index_dvd_of_le hle
  rw [multiplicativeZModEqF v f hf] at this
  exact this
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/ArithmeticAction.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
open scoped TensorProduct
variable (K M F : Type*) [Field K] [Field M] [Field F] [Algebra K M] [Algebra K F]
noncomputable def adicAct (τ : M ≃ₐ[K] M) : F ⊗[K] M →ₐ[F] F ⊗[K] M :=
  Algebra.TensorProduct.map (AlgHom.id F F) τ.toAlgHom
noncomputable def unitAct (τ : M ≃ₐ[K] M) : (F ⊗[K] M)ˣ →* (F ⊗[K] M)ˣ :=
  Units.map (adicAct K M F τ).toMonoidHom
noncomputable def idealEqLog [FiniteDimensional K M] (x : F ⊗[K] M) : F ⊗[K] M :=
  ∏ τ : M ≃ₐ[K] M, adicAct K M F τ x
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/SubgroupAdicCompletion2.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
open scoped TensorProduct
open NumberField NumberField.InfinitePlace
variable (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
def zwPow (j : ℤ) : WithZero (Multiplicative ℤ) :=
  ((Multiplicative.ofAdd (-j) : Multiplicative ℤ) : WithZero (Multiplicative ℤ))
noncomputable def wpInv (α : M) (j : ℤ) : AddSubgroup (v.adicCompletion K ⊗[K] M) :=
  AddSubgroup.closure {x | ∃ (c : v.adicCompletion K) (τ : Gal(M/K)), Valued.v c ≤ zwPow j ∧
    x = c ⊗ₜ[K] τ α}
noncomputable def hqAdicSub (α : M) (j : ℤ) : Subgroup (v.adicCompletion K ⊗[K] M)ˣ :=
  Subgroup.closure {u | (u : v.adicCompletion K ⊗[K] M) - 1 ∈ wpInv K M v α j}
noncomputable def hqAdicSub_2 [FiniteDimensional K M] : Subgroup (v.adicCompletion K)ˣ :=
  Subgroup.closure {x | ∃ u : (v.adicCompletion K ⊗[K] M)ˣ,
    algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) x =
      idealEqLog K M (v.adicCompletion K) u}
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/ArithmeticActionIdentity.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
open scoped TensorProduct
variable {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M] [Algebra K F]
theorem arithmeticActionIdentity_27 (τ : M ≃ₐ[K] M) (c : F) (m : M) :
    adicAct K M F τ (c ⊗ₜ[K] m) = c ⊗ₜ[K] τ m := by
  simp [adicAct, Algebra.TensorProduct.map_tmul]
theorem arithmeticActionEqEval (x : F ⊗[K] M) : adicAct K M F 1 x = x := by
  induction x using TensorProduct.induction_on with
  | zero => exact map_zero _
  | tmul c m => rw [arithmeticActionIdentity_27]; rfl
  | add x y hx hy => rw [map_add, hx, hy]
theorem arithmeticActionIdentity (τ τ' : M ≃ₐ[K] M) (x : F ⊗[K] M) :
    adicAct K M F (τ * τ') x = adicAct K M F τ (adicAct K M F τ' x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul c m => rw [arithmeticActionIdentity_27, arithmeticActionIdentity_27, arithmeticActionIdentity_27, AlgEquiv.mul_apply]
  | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]
theorem arithmeticActionEqAlgebraMap (τ : M ≃ₐ[K] M) (c : F) :
    adicAct K M F τ (algebraMap F (F ⊗[K] M) c) = algebraMap F (F ⊗[K] M) c :=
  (adicAct K M F τ).commutes c
theorem mulIdentity_646 (τ τ' : M ≃ₐ[K] M) (x : (F ⊗[K] M)ˣ) :
    unitAct K M F (τ * τ') x = unitAct K M F τ (unitAct K M F τ' x) := by
  exact Units.ext (arithmeticActionIdentity τ τ' (x : F ⊗[K] M))
theorem arithmeticActionIdentity_30 (τ : M ≃ₐ[K] M) (i : ℕ) (x : F ⊗[K] M) :
    adicAct K M F (τ ^ i) x = (adicAct K M F τ)^[i] x := by
  induction i generalizing x with
  | zero => rw [pow_zero, arithmeticActionEqEval, Function.iterate_zero, id]
  | succ i ih => rw [pow_succ, arithmeticActionIdentity, ih, Function.iterate_succ_apply]
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/XEqZero.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
open scoped TensorProduct
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
private lemma adicCompletionIdentity_3 (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (c : v.adicCompletion K) (m : M) :
    c ⊗ₜ[K] m = c • ((1 : v.adicCompletion K) ⊗ₜ[K] m) := by
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
private lemma unfoldWithZeroLe_6 (i j : ℤ) (h : i ≤ j) : zwPow j ≤ zwPow i := by
  unfold zwPow
  exact WithZero.coe_le_coe.2 (Multiplicative.ofAdd_le.2 (neg_le_neg h))
private lemma addEqMul_80 (i j : ℤ) : zwPow (i + j) = zwPow i * zwPow j := by
  unfold zwPow
  rw [← WithZero.coe_mul, ← ofAdd_add, neg_add]
private lemma aEqZero_52 (a : WithZero (Multiplicative ℤ)) (h : ∀ j : ℤ, a ≤ zwPow j) :
    a = 0 := by
  by_contra ha
  obtain ⟨b, rfl⟩ := nonzeroWithZeroLift ha
  have hb := h (-(Multiplicative.toAdd b) + 1)
  unfold zwPow at hb
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, toAdd_ofAdd] at hb
  omega
theorem adicCompletionIffValued (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α) :
    ∃ B : Module.Basis Gal(M/K) (v.adicCompletion K) (v.adicCompletion K ⊗[K] M),
      (∀ τ, B τ = 1 ⊗ₜ[K] τ α) ∧ ∀ (j : ℤ) (x : (v.adicCompletion K ⊗[K] M)),
        x ∈ wpInv K M v α j ↔ ∀ τ, Valued.v (B.repr x τ) ≤ zwPow j := by
  classical
  have hcard : Fintype.card Gal(M/K) = Module.finrank K M := by
    rw [← Nat.card_eq_fintype_card]; exact IsGalois.card_aut_eq_finrank K M
  let b := basisOfLinearIndependentOfCardEqFinrank hα hcard
  let B := Algebra.TensorProduct.basis (v.adicCompletion K) b
  have hB : ∀ τ, B τ = 1 ⊗ₜ[K] τ α := fun τ => by
    simp [B, b, Algebra.TensorProduct.basis_apply, coe_basisOfLinearIndependentOfCardEqFinrank]
  refine ⟨B, hB, fun j x => ?_⟩
  have hrepr : ∀ (c : v.adicCompletion K) τ, B.repr (c ⊗ₜ[K] τ α) = Finsupp.single τ c := by
    intro c τ
    rw [adicCompletionIdentity_3 K M v, ← hB, map_smul, Module.Basis.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one]
  constructor
  · intro hx
    induction hx using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨c, τ, hc, rfl⟩ := hy
      intro σ
      rw [hrepr, Finsupp.single_apply]
      split_ifs
      · exact hc
      · simp
    | zero => intro σ; simp
    | add y z _ _ hy hz =>
      intro σ
      rw [map_add, Finsupp.add_apply]
      exact (Valuation.map_add _ _ _).trans (max_le (hy σ) (hz σ))
    | neg y _ hy =>
      intro σ
      rw [map_neg, Finsupp.neg_apply, Valuation.map_neg]
      exact hy σ
  · intro hx
    rw [← B.sum_repr x]
    refine AddSubgroup.sum_mem _ fun τ _ => ?_
    apply AddSubgroup.subset_closure
    refine ⟨B.repr x τ, τ, hx τ, ?_⟩
    rw [hB, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
theorem arithmeticActionMembership_5 (α : M) (σ : Gal(M/K)) (j : ℤ) (x : (v.adicCompletion K ⊗[K] M))
    (hx : x ∈ wpInv K M v α j) : adicAct K M (v.adicCompletion K) σ x ∈ wpInv K M v α j := by
  unfold wpInv at hx ⊢
  induction hx using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨c, τ, hc, rfl⟩ := hy
    rw [arithmeticActionIdentity_27]
    exact AddSubgroup.subset_closure ⟨c, σ * τ, hc, by rw [AlgEquiv.mul_apply]⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | neg y _ hy => rw [map_neg]; exact neg_mem hy
theorem unfoldAddSubgroupLe (α : M) {i j : ℤ} (h : i ≤ j) : wpInv K M v α j ≤ wpInv K M v α i := by
  unfold wpInv
  refine AddSubgroup.closure_mono ?_
  rintro y ⟨c, τ, hc, rfl⟩
  exact ⟨c, τ, hc.trans (unfoldWithZeroLe_6 i j h), rfl⟩
theorem imageMembership (α : M) (i j : ℤ) (c : v.adicCompletion K) (hc : Valued.v c ≤ zwPow i)
    (x : (v.adicCompletion K ⊗[K] M)) (hx : x ∈ wpInv K M v α j) : c • x ∈ wpInv K M v α (i + j) := by
  unfold wpInv at hx ⊢
  induction hx using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨d, τ, hd, rfl⟩ := hy
    refine AddSubgroup.subset_closure ⟨c * d, τ, ?_, ?_⟩
    · rw [Valuation.map_mul, addEqMul_80]
      exact mul_le_mul' hc hd
    · rw [TensorProduct.smul_tmul', smul_eq_mul]
  | zero => rw [smul_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [smul_add]; exact add_mem hy hz
  | neg y _ hy => rw [smul_neg]; exact neg_mem hy
theorem xEqZero_26 (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α)
    (x : (v.adicCompletion K ⊗[K] M)) (hx : ∀ j, x ∈ wpInv K M v α j) : x = 0 := by
  obtain ⟨B, -, hB⟩ := adicCompletionIffValued (v := v) α hα
  have h : ∀ τ, B.repr x τ = 0 := fun τ =>
    (Valuation.zero_iff _).1 (aEqZero_52 _ fun j => (hB j x).1 (hx j) τ)
  rw [← B.sum_repr x]
  simp [h]
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/ValuedLeMultiplicative.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
open scoped TensorProduct
open NumberField NumberField.InfinitePlace
variable {K : Type} [Field K] [NumberField K]
private theorem multiplicativeBound (r k : ℕ) (hrk : r ≤ k) :
    ((Multiplicative.ofAdd (-(k : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) ≤
      ((Multiplicative.ofAdd (-(r : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  omega
private theorem addLeMultiplicative {R : Type*} [Field R] (w : Valuation R (WithZero (Multiplicative ℤ)))
    (c : ℕ → R)
    (hc : ∀ r : ℕ, w (c (r + 1) - c r) ≤ ((Multiplicative.ofAdd (-(r : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)))
    (r k : ℕ) :
    w (c (r + k) - c r) ≤ ((Multiplicative.ofAdd (-(r : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : c (r + (k + 1)) - c r = (c (r + k + 1) - c (r + k)) + (c (r + k) - c r) := by
      rw [← add_assoc]; ring
    rw [e]
    refine (w.map_add _ _).trans (max_le ((hc (r + k)).trans ?_) ih)
    exact multiplicativeBound r (r + k) (by omega)
private theorem isClosedBound_2 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (a : v.adicCompletion K)
    (g : WithZero (Multiplicative ℤ)) :
    IsClosed {x : v.adicCompletion K | Valued.v (x - a) ≤ g} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx
  have hNeInProof : Valued.v (x - a) ≠ 0 := (lt_of_le_of_lt (zero_le : (0 : WithZero (Multiplicative ℤ)) ≤ g) hx).ne'
  have hn := Valued.locally_const hNeInProof
  have hpre : (fun y => y - a) ⁻¹' {y | Valued.v y = Valued.v (x - a)} ∈ nhds x :=
    (continuous_sub_right a).continuousAt.preimage_mem_nhds hn
  refine Filter.mem_of_superset hpre ?_
  intro y hy
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hy
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  rw [hy]; exact hx
theorem valuedLeMultiplicative (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (c : ℕ → v.adicCompletion K)
    (hc : ∀ r : ℕ, Valued.v (c (r + 1) - c r) ≤ ((Multiplicative.ofAdd (-(r : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ))) :
    ∃ s : v.adicCompletion K, ∀ r : ℕ, Valued.v (s - c r) ≤ ((Multiplicative.ofAdd (-(r : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
  have rangeEqSub := addLeMultiplicative (Valued.v : Valuation (v.adicCompletion K) (WithZero (Multiplicative ℤ))) c hc
  have hcs : CauchySeq c := by
    rw [(Valued.hasBasis_uniformity (v.adicCompletion K) (WithZero (Multiplicative ℤ))).cauchySeq_iff]
    intro γ _
    have hγ : MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ≠ 0 := by
      intro h
      apply γ.ne_zero
      apply MonoidWithZeroHom.ValueGroup₀.embedding_injective
      rw [h, map_zero]
    obtain ⟨a, ha⟩ := nonzeroWithZeroLift hγ
    refine ⟨(-(Multiplicative.toAdd a)).toNat + 1, fun m hm n hn => ?_⟩
    simp only [Set.mem_ofPred_eq]
    rw [Valuation.restrict_lt_iff_lt_embedding, ← ha]
    set r := (-(Multiplicative.toAdd a)).toNat + 1 with hr
    have h1 : Valued.v (c n - c m) ≤ ((Multiplicative.ofAdd (-(r : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
      have e : c n - c m = (c n - c r) - (c m - c r) := by ring
      rw [e]
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; exact rangeEqSub r k
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm; exact rangeEqSub r k
    refine lt_of_le_of_lt h1 ?_
    rw [WithZero.coe_lt_coe, ← ofAdd_toAdd a, Multiplicative.ofAdd_lt]
    omega
  obtain ⟨s, hs⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨s, fun r => ?_⟩
  have hclImpl := isClosedBound_2 v (c r) ((Multiplicative.ofAdd (-(r : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ))
  refine hclImpl.mem_of_tendsto hs ?_
  rw [Filter.eventually_atTop]
  refine ⟨r, fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact rangeEqSub r k
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/SubMemAdd.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
open scoped TensorProduct
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
private theorem valuedLeAdd (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (j : ℤ)
    (c : ℕ → v.adicCompletion K)
    (hc : ∀ r : ℕ, Valued.v (c (r + 1) - c r) ≤ zwPow (j + r)) :
    ∃ s : v.adicCompletion K, ∀ r : ℕ, Valued.v (s - c r) ≤ zwPow (j + r) := by
  obtain ⟨π₀, hπ₀⟩ := IsDedekindDomain.HeightOneSpectrum.valuation_exists_uniformizer K v
  set π : v.adicCompletion K := (π₀ : v.adicCompletion K) with mvPolynomialSubalgebraOpens
  have hπ : Valued.v π = WithZero.exp (-1 : ℤ) := by
    rw [← hπ₀]
    exact IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v π₀
  have hValueNeZero : π ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have hValuationEqOne_3 : ∀ n : ℤ, Valued.v (π ^ n) = WithZero.exp (-n) := by
    intro n
    rw [map_zpow₀, hπ, ← WithZero.exp_zsmul]
    congr 1
    simp
  obtain ⟨s', hs'⟩ := valuedLeMultiplicative v (fun r => π ^ (-j) * c r) (by
    intro r
    rw [← mul_sub, map_mul, hValuationEqOne_3]
    calc WithZero.exp (-(-j)) * Valued.v (c (r + 1) - c r)
        ≤ WithZero.exp (-(-j)) * zwPow (j + r) := by have h := hc r; gcongr
      _ = WithZero.exp (-(r : ℤ)) := by
        rw [zwPow, ← WithZero.exp_eq_coe_ofAdd, ← WithZero.exp_add]
        congr 1
        ring)
  refine ⟨π ^ j * s', fun r => ?_⟩
  have hsplit : π ^ j * s' - c r = π ^ j * (s' - π ^ (-j) * c r) := by
    rw [mul_sub, ← mul_assoc, ← zpow_add₀ hValueNeZero]
    simp
  rw [hsplit, map_mul, hValuationEqOne_3]
  calc WithZero.exp (-j) * Valued.v (s' - π ^ (-j) * c r)
      ≤ WithZero.exp (-j) * WithZero.exp (-(r : ℤ)) := by have h := hs' r; gcongr; exact h
    _ = zwPow (j + r) := by
      rw [zwPow, ← WithZero.exp_eq_coe_ofAdd, ← WithZero.exp_add]
      congr 1
      ring
theorem subMemAdd_2 (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α) (j : ℤ)
    (a : ℕ → (v.adicCompletion K ⊗[K] M)) (ha : ∀ r : ℕ, a (r + 1) - a r ∈ wpInv K M v α (j + r)) :
    ∃ s : (v.adicCompletion K ⊗[K] M), ∀ r : ℕ, s - a r ∈ wpInv K M v α (j + r) := by
  obtain ⟨B, -, submoduleSpanInProof_52⟩ := adicCompletionIffValued (v := v) α hα
  have hd : ∀ τ : Gal(M/K), ∀ r : ℕ,
      Valued.v (B.repr (a (r + 1)) τ - B.repr (a r) τ) ≤ zwPow (j + r) := by
    intro τ r
    have h := (submoduleSpanInProof_52 _ _).1 (ha r) τ
    rwa [map_sub, Finsupp.sub_apply] at h
  choose s hs using fun τ : Gal(M/K) =>
    valuedLeAdd v j (fun r => B.repr (a r) τ) (hd τ)
  refine ⟨B.equivFun.symm s, fun r => (submoduleSpanInProof_52 _ _).2 fun τ => ?_⟩
  rw [map_sub, Finsupp.sub_apply, ← B.equivFun_apply, LinearEquiv.apply_symm_apply]
  exact hs τ r
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/IsUnit.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
open scoped TensorProduct
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
private lemma powMemAdd_7 (α : M) (c : ℕ)
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ wpInv K M v α i → y ∈ wpInv K M v α j →
      x * y ∈ wpInv K M v α (i + j - c))
    (j : ℤ) (hj : (c : ℤ) < j) (x : (v.adicCompletion K ⊗[K] M)) (hx : x ∈ wpInv K M v α j) :
    ∀ n : ℕ, (-x) ^ (n + 1) ∈ wpInv K M v α (j + n) := by
  intro n
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    have h1 := hmul _ _ _ _ ih ((wpInv K M v α j).neg_mem hx)
    rw [pow_succ]
    refine unfoldAddSubgroupLe (K := K) (M := M) (v := v) α ?_ h1
    push_cast
    omega
private lemma addEqSub_13 (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α) (c : ℕ)
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ wpInv K M v α i → y ∈ wpInv K M v α j →
      x * y ∈ wpInv K M v α (i + j - c))
    (j : ℤ) (hj : (c : ℤ) < j) (x : (v.adicCompletion K ⊗[K] M)) (hx : x ∈ wpInv K M v α j) :
    ∃ s : (v.adicCompletion K ⊗[K] M), (1 + x) * s = 1 ∧ s - 1 ∈ wpInv K M v α j := by
  have hp := powMemAdd_7 α c hmul j hj x hx
  have hdiff : ∀ r : ℕ, (∑ i ∈ Finset.range (r + 1 + 1), (-x) ^ i) -
      (∑ i ∈ Finset.range (r + 1), (-x) ^ i) ∈ wpInv K M v α (j + r) := by
    intro r
    rw [Finset.sum_range_succ _ (r + 1)]
    simpa using hp r
  obtain ⟨s, hs⟩ := subMemAdd_2 α hα j (fun r => ∑ i ∈ Finset.range (r + 1), (-x) ^ i) hdiff
  refine ⟨s, ?_, ?_⟩
  · have key : ∀ r : ℕ, (1 + x) * s - 1 ∈ wpInv K M v α (j + r) := by
      intro r
      have hsr := hs r
      have hgeom := mul_neg_geom_sum (-x) (r + 1)
      rw [sub_neg_eq_add] at hgeom
      have hsplit : (1 + x) * s - 1 =
          ((s - ∑ i ∈ Finset.range (r + 1), (-x) ^ i) +
            x * (s - ∑ i ∈ Finset.range (r + 1), (-x) ^ i)) + -((-x) ^ (r + 1)) := by
        have e : (1 + x) * s - 1 = (1 + x) * (s - ∑ i ∈ Finset.range (r + 1), (-x) ^ i) +
            ((1 + x) * ∑ i ∈ Finset.range (r + 1), (-x) ^ i - 1) := by ring
        rw [e, hgeom]
        ring
      rw [hsplit]
      refine add_mem (add_mem hsr ?_) ((wpInv K M v α (j + r)).neg_mem (hp r))
      have h2 := hmul _ _ _ _ hx hsr
      refine unfoldAddSubgroupLe (K := K) (M := M) (v := v) α ?_ h2
      omega
    have h0 : (1 + x) * s - 1 = 0 := by
      refine xEqZero_26 α hα _ ?_
      intro k
      refine unfoldAddSubgroupLe (K := K) (M := M) (v := v) α ?_ (key (k - j).toNat)
      omega
    exact sub_eq_zero.mp h0
  · simpa using hs 0
theorem adicCompletionIff (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α) (c : ℕ)
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ wpInv K M v α i → y ∈ wpInv K M v α j →
      x * y ∈ wpInv K M v α (i + j - c))
    (j : ℤ) (hj : (c : ℤ) < j) (u : (v.adicCompletion K ⊗[K] M)ˣ) :
    u ∈ hqAdicSub K M v α j ↔ (u : (v.adicCompletion K ⊗[K] M)) - 1 ∈ wpInv K M v α j := by
  let H : Subgroup (v.adicCompletion K ⊗[K] M)ˣ :=
    { carrier := {u | (u : (v.adicCompletion K ⊗[K] M)) - 1 ∈ wpInv K M v α j}
      mul_mem' := by
        intro a b ha hb
        change ((a : (v.adicCompletion K ⊗[K] M)) - 1) ∈ wpInv K M v α j at ha
        change ((b : (v.adicCompletion K ⊗[K] M)) - 1) ∈ wpInv K M v α j at hb
        change (((a * b : (v.adicCompletion K ⊗[K] M)ˣ) : (v.adicCompletion K ⊗[K] M)) - 1) ∈
          wpInv K M v α j
        have h := hmul _ _ _ _ ha hb
        have e : (((a * b : (v.adicCompletion K ⊗[K] M)ˣ) : (v.adicCompletion K ⊗[K] M)) - 1) =
            ((a : (v.adicCompletion K ⊗[K] M)) - 1) * ((b : (v.adicCompletion K ⊗[K] M)) - 1) +
              ((a : (v.adicCompletion K ⊗[K] M)) - 1) + ((b : (v.adicCompletion K ⊗[K] M)) - 1) := by
          rw [Units.val_mul]
          ring
        rw [e]
        refine add_mem (add_mem (unfoldAddSubgroupLe (K := K) (M := M) (v := v) α ?_ h) ha) hb
        omega
      one_mem' := by
        change (((1 : (v.adicCompletion K ⊗[K] M)ˣ) : (v.adicCompletion K ⊗[K] M)) - 1) ∈
          wpInv K M v α j
        simp
      inv_mem' := by
        intro w hw
        change ((w : (v.adicCompletion K ⊗[K] M)) - 1) ∈ wpInv K M v α j at hw
        change (((w⁻¹ : (v.adicCompletion K ⊗[K] M)ˣ) : (v.adicCompletion K ⊗[K] M)) - 1) ∈
          wpInv K M v α j
        obtain ⟨s, hs, hs1⟩ := addEqSub_13 α hα c hmul j hj _ hw
        have hsuImpl : (w : (v.adicCompletion K ⊗[K] M)) * s = 1 := by simpa using hs
        rw [Units.inv_eq_of_mul_eq_one_right hsuImpl]
        exact hs1 }
  constructor
  · intro h
    have hle : hqAdicSub K M v α j ≤ H := (Subgroup.closure_le H).mpr (fun w hw => hw)
    exact hle h
  · intro h
    exact Subgroup.subset_closure h
theorem isUnitInProof_28 (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α) (c : ℕ)
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ wpInv K M v α i → y ∈ wpInv K M v α j →
      x * y ∈ wpInv K M v α (i + j - c))
    (j : ℤ) (hj : (c : ℤ) < j) (x : (v.adicCompletion K ⊗[K] M)) (hx : x ∈ wpInv K M v α j) : IsUnit (1 + x) := by
  obtain ⟨s, hs, -⟩ := addEqSub_13 α hα c hmul j hj x hx
  exact ⟨⟨1 + x, s, hs, by rw [mul_comm]; exact hs⟩, rfl⟩
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/CardIdentity.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
open scoped TensorProduct
open NumberField NumberField.InfinitePlace
open DeductionImpl.ArtinReciprocity.HQEnd
private theorem powMemR_2 {X : Type*} [AddCommGroup X] (σ : AddMonoid.End X)
    (expSub : ℕ → AddSubgroup X) (hMem_33 : ∀ r x, x ∈ expSub r → σ x ∈ expSub r) (r i : ℕ) (y : X)
    (hy : y ∈ expSub r) : (σ ^ i) y ∈ expSub r := by
  induction i generalizing y with
  | zero => rw [pow_zero]; exact hy
  | succ i ih => rw [pow_succ]; exact ih (σ y) (hMem_33 r y hy)
private theorem rangeUnfoldMem {X : Type*} [AddCommGroup X] (σ : AddMonoid.End X) (n : ℕ)
    (expSub : ℕ → AddSubgroup X) (hMem_33 : ∀ r x, x ∈ expSub r → σ x ∈ expSub r) (r : ℕ) (y : X)
    (hy : y ∈ expSub r) : hqEnd σ n y ∈ expSub r := by
  have e : hqEnd σ n y = ∑ i ∈ Finset.range n, (σ ^ i) y := by
    unfold hqEnd; exact AddMonoidHom.finsetSum_apply _ _ _
  rw [e]
  exact AddSubgroup.sum_mem _ (fun i _ => powMemR_2 σ expSub hMem_33 r i y hy)
private theorem xIdentity_131 {X : Type*} [AddCommGroup X] (expSub : ℕ → AddSubgroup X)
    (T : AddMonoid.End X) (K : AddSubgroup X) (supportInProof_11 : ∀ r y, y ∈ expSub r → T y ∈ expSub r) (hTK : ∀ y, T y ∈ K)
    (hsep : ∀ x, (∀ r, x ∈ expSub r) → x = 0)
    (hcomp : ∀ y : ℕ → X, (∀ r, y r ∈ expSub r) →
      ∃ s, ∀ r, s - ∑ i ∈ Finset.range r, y i ∈ expSub r)
    (step : ∀ r x, x ∈ expSub r → x ∈ K → ∃ y ∈ expSub r, x - T y ∈ expSub (r + 1))
    (htop : expSub 0 = ⊤) (x : X) (hx : x ∈ K) : ∃ s, T s = x := by
  classical
  let f : ℕ → X → X := fun r z =>
    if h : z ∈ expSub r ∧ z ∈ K then Classical.choose (step r z h.1 h.2) else 0
  let xs : ℕ → X := fun r => Nat.rec (motive := fun _ => X) x (fun r z => z - T (f r z)) r
  let spanUniv_3 : ℕ → X := fun r => f r (xs r)
  have hAevalNeMapMul : xs 0 = x := rfl
  have hAddEqSpanUniv : ∀ r, xs (r + 1) = xs r - T (spanUniv_3 r) := fun r => rfl
  have hf : ∀ r (h : xs r ∈ expSub r ∧ xs r ∈ K),
      spanUniv_3 r = Classical.choose (step r (xs r) h.1 h.2) := fun r h => dif_pos h
  have hmem : ∀ r, xs r ∈ expSub r ∧ xs r ∈ K := by
    intro r
    induction r with
    | zero => exact ⟨by rw [htop]; exact AddSubgroup.mem_top _, hx⟩
    | succ r ih =>
      have hspec := Classical.choose_spec (step r (xs r) ih.1 ih.2)
      rw [hAddEqSpanUniv, hf r ih]
      exact ⟨hspec.2, K.sub_mem ih.2 (hTK _)⟩
  have hy : ∀ r, spanUniv_3 r ∈ expSub r := by
    intro r
    rw [hf r (hmem r)]
    exact (Classical.choose_spec (step r (xs r) (hmem r).1 (hmem r).2)).1
  have hsum : ∀ r, xs r = x - T (∑ i ∈ Finset.range r, spanUniv_3 i) := by
    intro r
    induction r with
    | zero => rw [hAevalNeMapMul, Finset.sum_range_zero, map_zero, sub_zero]
    | succ r ih => rw [hAddEqSpanUniv, ih, Finset.sum_range_succ, map_add]; abel
  obtain ⟨s, hs⟩ := hcomp spanUniv_3 hy
  refine ⟨s, ?_⟩
  have h0 : x - T s = 0 := by
    apply hsep
    intro r
    have e : x - T s = xs r - T (s - ∑ i ∈ Finset.range r, spanUniv_3 i) := by
      rw [hsum r, map_sub]; abel
    rw [e]
    exact (expSub r).sub_mem (hmem r).1 (supportInProof_11 r _ (hs r))
  exact (sub_eq_zero.mp h0).symm
theorem cardIdentity_77 {X : Type*} [AddCommGroup X] (σ : AddMonoid.End X)
    (n : ℕ) (hσ : σ ^ n = 1) (expSub : ℕ → AddSubgroup X) (hanti : ∀ r, expSub (r + 1) ≤ expSub r)
    (htop : expSub 0 = ⊤) (hMem_33 : ∀ r x, x ∈ expSub r → σ x ∈ expSub r)
    (hsep : ∀ x, (∀ r, x ∈ expSub r) → x = 0)
    (hcomp : ∀ y : ℕ → X, (∀ r, y r ∈ expSub r) →
      ∃ s, ∀ r, s - ∑ i ∈ Finset.range r, y i ∈ expSub r)
    (g0Impl : ∀ r x, x ∈ expSub r → σ x - x ∈ expSub (r + 1) → ∃ y ∈ expSub r, x - hqEnd σ n y ∈ expSub (r + 1))
    (g1 : ∀ r x, x ∈ expSub r → hqEnd σ n x ∈ expSub (r + 1) →
      ∃ y ∈ expSub r, x - (y - σ y) ∈ expSub (r + 1)) :
    Nat.card (submoduleField σ n) = 1 ∧ Nat.card (kerObj σ n) = 1 := by
  have hEvalEqNorm : ∀ r y, y ∈ expSub r → hqEnd σ n y ∈ expSub r := rangeUnfoldMem σ n expSub hMem_33
  constructor
  · have key : ∀ z : (1 - σ).ker, (z : X) ∈ (hqEnd σ n).range := by
      intro z
      obtain ⟨s, hs⟩ := xIdentity_131 expSub (hqEnd σ n) (1 - σ).ker hEvalEqNorm
        (fun y => rangeLeKer σ n hσ (AddMonoidHom.mem_range.mpr ⟨y, rfl⟩)) hsep hcomp
        (fun r w hw hwK => g0Impl r w hw (by
          have h1 : w - σ w = 0 := AddMonoidHom.mem_ker.mp hwK
          have h2 : σ w - w = 0 := by rw [← neg_sub, h1, neg_zero]
          rw [h2]; exact zero_mem _)) htop z z.2
      exact AddMonoidHom.mem_range.mpr ⟨s, hs⟩
    have hz : ∀ q : submoduleField σ n, q = 0 := by
      intro q
      refine QuotientAddGroup.induction_on (C := fun q => q = (0 : submoduleField σ n)) q ?_
      intro z
      exact (QuotientAddGroup.eq_zero_iff z).mpr (AddSubgroup.mem_addSubgroupOf.mpr (key z))
    have : Subsingleton (submoduleField σ n) := ⟨fun a b => (hz a).trans (hz b).symm⟩
    exact Nat.card_of_subsingleton (0 : submoduleField σ n)
  · have hDf : ∀ r y, y ∈ expSub r → (1 - σ) y ∈ expSub r := by
      intro r y hy
      show y - σ y ∈ expSub r
      exact (expSub r).sub_mem hy (hMem_33 r y hy)
    have key : ∀ z : (hqEnd σ n).ker, (z : X) ∈ (1 - σ).range := by
      intro z
      obtain ⟨s, hs⟩ := xIdentity_131 expSub (1 - σ) (hqEnd σ n).ker hDf
        (fun y => rangeLeKer_2 σ n hσ (AddMonoidHom.mem_range.mpr ⟨y, rfl⟩)) hsep hcomp
        (fun r w hw hwK => g1 r w hw (by
          have h1 : hqEnd σ n w = 0 := AddMonoidHom.mem_ker.mp hwK
          rw [h1]; exact zero_mem _))
        htop z z.2
      exact AddMonoidHom.mem_range.mpr ⟨s, hs⟩
    have hz : ∀ q : kerObj σ n, q = 0 := by
      intro q
      refine QuotientAddGroup.induction_on (C := fun q => q = (0 : kerObj σ n)) q ?_
      intro z
      exact (QuotientAddGroup.eq_zero_iff z).mpr (AddSubgroup.mem_addSubgroupOf.mpr (key z))
    have : Subsingleton (kerObj σ n) := ⟨fun a b => (hz a).trans (hz b).symm⟩
    exact Nat.card_of_subsingleton (0 : kerObj σ n)
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/GalMemAdd.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
open scoped TensorProduct
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
theorem galMemAdd (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α)
    (σ : Gal(M/K)) (hσ : ∀ τ : Gal(M/K), τ ∈ Subgroup.zpowers σ) (i : ℤ) (x : (v.adicCompletion K ⊗[K] M))
    (hx : x ∈ wpInv K M v α i) (hOneLeAlgebraMap : adicAct K M (v.adicCompletion K) σ x - x ∈ wpInv K M v α (i + 1)) :
    ∃ y ∈ wpInv K M v α i, x - ∑ τ : Gal(M/K), adicAct K M (v.adicCompletion K) τ y ∈ wpInv K M v α (i + 1) := by
  classical
  obtain ⟨B, hB, submoduleSpanInProof_52⟩ := adicCompletionIffValued (v := v) α hα
  set c := B.repr x with hc
  have hArithmeticActionEqMul : ∀ ρ τ : Gal(M/K), adicAct K M (v.adicCompletion K) ρ (B τ) = B (ρ * τ) := by
    intro ρ τ
    rw [hB, hB, arithmeticActionIdentity_27, AlgEquiv.mul_apply]
  have hact : adicAct K M (v.adicCompletion K) σ x = ∑ ρ : Gal(M/K), c (σ⁻¹ * ρ) • B ρ := by
    conv_lhs => rw [← B.sum_repr x]
    rw [map_sum]
    rw [← Equiv.sum_comp (Equiv.mulLeft σ) (fun ρ => c (σ⁻¹ * ρ) • B ρ)]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [map_smul, hArithmeticActionEqMul]
    simp [Equiv.coe_mulLeft, inv_mul_cancel_left, hc]
  have hrepr : ∀ ρ : Gal(M/K), B.repr (adicAct K M (v.adicCompletion K) σ x) (σ * ρ) = c ρ := by
    intro ρ
    rw [hact, B.repr_sum_self]
    simp
  have h1 : ∀ ρ : Gal(M/K), Valued.v (c ρ - c (σ * ρ)) ≤ zwPow (i + 1) := by
    intro ρ
    have := (submoduleSpanInProof_52 (i + 1) _).1 hOneLeAlgebraMap (σ * ρ)
    rw [map_sub, Finsupp.sub_apply, hrepr] at this
    exact this
  have hpowImpl : ∀ k : ℕ, Valued.v (c (σ ^ k) - c 1) ≤ zwPow (i + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e1 : c (σ ^ (k + 1)) - c 1 = -(c (σ ^ k) - c (σ * σ ^ k)) + (c (σ ^ k) - c 1) := by
        rw [pow_succ']; ring
      rw [e1]
      refine Valuation.map_add_le _ ?_ ih
      rw [Valuation.map_neg]
      exact h1 _
  have hallImpl : ∀ τ : Gal(M/K), Valued.v (c τ - c 1) ≤ zwPow (i + 1) := by
    intro τ
    have hτ : τ ∈ Submonoid.powers σ := (mem_powers_iff_mem_zpowers).2 (hσ τ)
    obtain ⟨k, rfl⟩ := hτ
    exact hpowImpl k
  have hsum : ∑ τ : Gal(M/K), adicAct K M (v.adicCompletion K) τ (c 1 • B 1) =
      ∑ τ : Gal(M/K), (fun _ => c 1) τ • B τ := by
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [map_smul, hArithmeticActionEqMul, mul_one]
  refine ⟨c 1 • B 1, ?_, ?_⟩
  · rw [submoduleSpanInProof_52]
    intro τ
    rw [map_smul, B.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply]
    split_ifs with h
    · subst h
      exact (submoduleSpanInProof_52 i x).1 hx 1
    · simp
  · rw [hsum, submoduleSpanInProof_52]
    intro τ
    rw [map_sub, Finsupp.sub_apply, B.repr_sum_self]
    exact hallImpl τ
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/ArithmeticActionMemAdd.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
open scoped TensorProduct
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
theorem arithmeticActionMemAdd (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α)
    (σ : Gal(M/K)) (hσ : ∀ τ : Gal(M/K), τ ∈ Subgroup.zpowers σ) (i : ℤ) (x : (v.adicCompletion K ⊗[K] M))
    (hx : x ∈ wpInv K M v α i)
    (htrImpl : ∑ τ : Gal(M/K), adicAct K M (v.adicCompletion K) τ x ∈ wpInv K M v α (i + 1)) :
    ∃ y ∈ wpInv K M v α i, x - (y - adicAct K M (v.adicCompletion K) σ y) ∈ wpInv K M v α (i + 1) := by
  classical
  obtain ⟨B, hB, submoduleSpanInProof_52⟩ := adicCompletionIffValued (v := v) α hα
  have hact : ∀ ρ τ : Gal(M/K), adicAct K M (v.adicCompletion K) ρ (B τ) = B (ρ * τ) := by
    intro ρ τ
    rw [hB, hB, arithmeticActionIdentity_27, AlgEquiv.mul_apply]
  have hxi : ∀ τ, Valued.v (B.repr x τ) ≤ zwPow i := (submoduleSpanInProof_52 i x).1 hx
  set S : v.adicCompletion K := ∑ τ, B.repr x τ with hS
  have hsum : ∑ ρ : Gal(M/K), adicAct K M (v.adicCompletion K) ρ x = S • ∑ μ, B μ := by
    conv_lhs => rw [← B.sum_repr x]
    simp only [map_sum, map_smul, hact]
    rw [Finset.sum_comm, hS, Finset.sum_smul]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← Finset.smul_sum]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ (fun _ => rfl)
  have hCNeAdd : Valued.v S ≤ zwPow (i + 1) := by
    have h1 := (submoduleSpanInProof_52 (i + 1) _).1 htrImpl 1
    rw [hsum] at h1
    simpa [Finsupp.single_apply] using h1
  have hk : ∀ τ : Gal(M/K), ∃ k : ℕ, σ ^ k = τ := fun τ =>
    (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr (hσ τ))
  choose k hk using hk
  set Y := ∑ τ, ∑ j ∈ Finset.range (k τ), B.repr x τ • B (σ ^ j) with hAlgebraMapEqAeval
  have hY : adicAct K M (v.adicCompletion K) σ Y =
      ∑ τ, ∑ j ∈ Finset.range (k τ), B.repr x τ • B (σ ^ (j + 1)) := by
    simp only [hAlgebraMapEqAeval, map_sum, map_smul, hact, pow_succ']
  have hstepImpl : ∀ τ, ∑ j ∈ Finset.range (k τ), B.repr x τ • B (σ ^ j) -
      ∑ j ∈ Finset.range (k τ), B.repr x τ • B (σ ^ (j + 1)) =
      B.repr x τ • B 1 - B.repr x τ • B τ := by
    intro τ
    rw [← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun j => B.repr x τ • B (σ ^ j)),
      pow_zero, hk τ]
  have key : x - (-Y - adicAct K M (v.adicCompletion K) σ (-Y)) = S • B 1 := by
    rw [map_neg, hY]
    calc x - (-Y - -∑ τ, ∑ j ∈ Finset.range (k τ), B.repr x τ • B (σ ^ (j + 1)))
        = x + (Y - ∑ τ, ∑ j ∈ Finset.range (k τ), B.repr x τ • B (σ ^ (j + 1))) := by abel
      _ = x + ∑ τ, (B.repr x τ • B 1 - B.repr x τ • B τ) := by
        rw [hAlgebraMapEqAeval, ← Finset.sum_sub_distrib]
        simp only [hstepImpl]
      _ = S • B 1 := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_smul, ← hS, B.sum_repr]
        abel
  refine ⟨-Y, ?_, ?_⟩
  · refine neg_mem (sum_mem fun τ _ => sum_mem fun j _ => ?_)
    apply AddSubgroup.subset_closure
    refine ⟨B.repr x τ, σ ^ j, hxi τ, ?_⟩
    rw [hB, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  · rw [key]
    apply AddSubgroup.subset_closure
    refine ⟨S, 1, hCNeAdd, ?_⟩
    rw [hB, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/AdicCompletionMemAdd.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
open scoped TensorProduct
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
private theorem sumMemMul_5 (α : M) (c : ℕ)
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ wpInv K M v α i → y ∈ wpInv K M v α j →
      x * y ∈ wpInv K M v α (i + j - c))
    (i : ℤ) (hi : (c : ℤ) < i) (a : Gal(M/K) → (v.adicCompletion K ⊗[K] M))
    (ha : ∀ τ, a τ ∈ wpInv K M v α i) (s : Finset Gal(M/K)) :
    (∏ τ ∈ s, (1 + a τ)) - (1 + ∑ τ ∈ s, a τ) ∈ wpInv K M v α (2 * i - c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert τ s hτ ih =>
    rw [Finset.prod_insert hτ, Finset.sum_insert hτ]
    have hS : (∑ σ ∈ s, a σ) ∈ wpInv K M v α i := AddSubgroup.sum_mem _ (fun σ _ => ha σ)
    have key : (1 + a τ) * (∏ σ ∈ s, (1 + a σ)) - (1 + (a τ + ∑ σ ∈ s, a σ)) =
        ((∏ σ ∈ s, (1 + a σ)) - (1 + ∑ σ ∈ s, a σ)) + a τ * (∑ σ ∈ s, a σ) +
          a τ * ((∏ σ ∈ s, (1 + a σ)) - (1 + ∑ σ ∈ s, a σ)) := by ring
    rw [key]
    refine add_mem (add_mem ih ?_) ?_
    · have h1 := hmul i i _ _ (ha τ) hS
      rw [show (2 : ℤ) * i - c = i + i - c by ring]
      exact h1
    · have h2 := hmul i (2 * i - c) _ _ (ha τ) ih
      exact unfoldAddSubgroupLe α (by omega) h2
theorem adicCompletionMemAdd (α : M) (c : ℕ)
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ wpInv K M v α i → y ∈ wpInv K M v α j →
      x * y ∈ wpInv K M v α (i + j - c))
    (i : ℤ) (hi : (c : ℤ) < i) (x : (v.adicCompletion K ⊗[K] M)) (hx : x ∈ wpInv K M v α i) :
    idealEqLog K M (v.adicCompletion K) (1 + x) - (1 + ∑ τ : Gal(M/K), adicAct K M (v.adicCompletion K) τ x) ∈
      wpInv K M v α (i + 1) := by
  have h := sumMemMul_5 α c hmul i hi (fun τ => adicAct K M (v.adicCompletion K) τ x)
    (fun τ => arithmeticActionMembership_5 α τ i x hx) Finset.univ
  have hn : idealEqLog K M (v.adicCompletion K) (1 + x) =
      ∏ τ : Gal(M/K), (1 + adicAct K M (v.adicCompletion K) τ x) := by
    simp only [idealEqLog, map_add, map_one]
  rw [hn]
  exact unfoldAddSubgroupLe α (by omega) h
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/RangeIdentity.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
open scoped TensorProduct
variable {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M] [Algebra K F]
theorem rangeIdentity_151 [FiniteDimensional K M] (σ : M ≃ₐ[K] M)
    (hσ : ∀ τ : M ≃ₐ[K] M, τ ∈ Subgroup.zpowers σ) (x : F ⊗[K] M) :
    idealEqLog K M F x = ∏ i ∈ Finset.range (orderOf σ), adicAct K M F (σ ^ i) x := by
  unfold idealEqLog
  symm
  refine Finset.prod_nbij (fun i => σ ^ i) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro a ha b hb hab
    have ha' : a < orderOf σ := Finset.mem_range.mp ha
    have hb' : b < orderOf σ := Finset.mem_range.mp hb
    exact pow_injOn_Iio_orderOf ha' hb' hab
  · intro τ _
    obtain ⟨k, hk⟩ := (mem_powers_iff_mem_zpowers).mpr (hσ τ)
    refine ⟨k % orderOf σ, ?_, ?_⟩
    · exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ (orderOf_pos σ)))
    · simp only
      rw [pow_mod_orderOf]
      exact hk
  · intro _ _
    rfl
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/AdicCompletionIdentity2.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
open scoped TensorProduct
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
theorem adicCompletionIdentity (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α) (c : ℕ)
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ wpInv K M v α i → y ∈ wpInv K M v α j →
      x * y ∈ wpInv K M v α (i + j - c))
    (j : ℤ) (hj : (c : ℤ) < j) (σ : Gal(M/K)) (hσ : ∀ τ : Gal(M/K), τ ∈ Subgroup.zpowers σ) :
    (∀ u : (v.adicCompletion K ⊗[K] M)ˣ, (u : (v.adicCompletion K ⊗[K] M)) - 1 ∈ wpInv K M v α j →
      adicAct K M (v.adicCompletion K) σ u = u →
        ∃ w : (v.adicCompletion K ⊗[K] M)ˣ, (w : (v.adicCompletion K ⊗[K] M)) - 1 ∈ wpInv K M v α j ∧
          idealEqLog K M (v.adicCompletion K) w = u) ∧
    (∀ u : (v.adicCompletion K ⊗[K] M)ˣ, (u : (v.adicCompletion K ⊗[K] M)) - 1 ∈ wpInv K M v α j →
      idealEqLog K M (v.adicCompletion K) u = 1 →
        ∃ w : (v.adicCompletion K ⊗[K] M)ˣ, (w : (v.adicCompletion K ⊗[K] M)) - 1 ∈ wpInv K M v α j ∧
          (u : (v.adicCompletion K ⊗[K] M)) * adicAct K M (v.adicCompletion K) σ w = w) := by
  classical
  have hM : ∀ (k : ℤ) (z w : (v.adicCompletion K ⊗[K] M)), z ∈ wpInv K M v α k → w - 1 ∈ wpInv K M v α j →
      z * w ∈ wpInv K M v α k := by
    intro k z w hz hw
    have h1 : z * w = z + z * (w - 1) := by ring
    rw [h1]
    exact add_mem hz (unfoldAddSubgroupLe α (show k ≤ k + j - c by omega) (hmul k j z (w - 1) hz hw))
  obtain ⟨val, hvalImpl⟩ : ∃ f : Additive (hqAdicSub K M v α j) → (v.adicCompletion K ⊗[K] M),
      ∀ x, f x = (((Additive.toMul x : hqAdicSub K M v α j) : (v.adicCompletion K ⊗[K] M)ˣ) : (v.adicCompletion K ⊗[K] M)) := ⟨_, fun _ => rfl⟩
  have hinj : Function.Injective val := by
    intro x y h
    rw [hvalImpl, hvalImpl] at h
    exact Additive.toMul.injective (Subtype.ext (Units.ext h))
  have haddImpl : ∀ x y, val (x + y) = val x * val y := by
    intro x y; rw [hvalImpl, hvalImpl, hvalImpl]; rfl
  have hzeroImpl : val 0 = 1 := by rw [hvalImpl]; rfl
  have hneg : ∀ x, val (-x) * val x = 1 := by
    intro x; rw [← haddImpl, neg_add_cancel, hzeroImpl]
  have hSubEqBy_9 : ∀ x, val x - 1 ∈ wpInv K M v α j := by
    intro x; rw [hvalImpl]; exact (adicCompletionIff α hα c hmul j hj _).1 (Additive.toMul x).2
  have hmkImpl : ∀ z : (v.adicCompletion K ⊗[K] M), z - 1 ∈ wpInv K M v α j → ∃ x, val x = z := by
    intro z hz
    have hu : IsUnit z := by simpa using isUnitInProof_28 α hα c hmul j hj (z - 1) hz
    refine ⟨Additive.ofMul ⟨hu.unit, (adicCompletionIff α hα c hmul j hj _).2 ?_⟩, ?_⟩
    · rw [IsUnit.unit_spec]; exact hz
    · rw [hvalImpl]; exact IsUnit.unit_spec hu
  choose T hT using fun x => hmkImpl (adicAct K M (v.adicCompletion K) σ (val x)) (by
    rw [show adicAct K M (v.adicCompletion K) σ (val x) - 1 = adicAct K M (v.adicCompletion K) σ (val x - 1) by rw [map_sub, map_one]]
    exact arithmeticActionMembership_5 α σ j _ (hSubEqBy_9 x))
  let S : AddMonoid.End (Additive (hqAdicSub K M v α j)) :=
    { toFun := T
      map_zero' := hinj (by rw [hT, hzeroImpl, map_one])
      map_add' := fun x y => hinj (by rw [hT, haddImpl, haddImpl, hT, hT, map_mul]) }
  have hS : ∀ x, val (S x) = adicAct K M (v.adicCompletion K) σ (val x) := fun x => hT x
  have hSp : ∀ (k : ℕ) x, val ((S ^ k) x) = adicAct K M (v.adicCompletion K) (σ ^ k) (val x) := by
    intro k
    induction k with
    | zero => intro x; rw [pow_zero, pow_zero, arithmeticActionEqEval]; rfl
    | succ k ih =>
      intro x
      rw [pow_succ', pow_succ', arithmeticActionIdentity, ← ih, ← hS]
      rfl
  have hMatrixBound_9 : ∀ (m : ℕ) x, val ((∑ i ∈ Finset.range m, S ^ i) x) =
      ∏ i ∈ Finset.range m, adicAct K M (v.adicCompletion K) (σ ^ i) (val x) := by
    intro m
    induction m with
    | zero => intro x; rw [Finset.sum_range_zero, Finset.prod_range_zero]; exact hzeroImpl
    | succ m ih =>
      intro x
      rw [Finset.sum_range_succ, Finset.prod_range_succ, ← ih, ← hSp, ← haddImpl]
      rfl
  have hN : ∀ x, val (HQEnd.hqEnd S (orderOf σ) x) = idealEqLog K M (v.adicCompletion K) (val x) := by
    intro x
    rw [rangeIdentity_151 σ hσ, ← hMatrixBound_9]
    rfl
  have hS1 : ∀ x, val (S x) - 1 = adicAct K M (v.adicCompletion K) σ (val x - 1) := by
    intro x; rw [hS, map_sub, map_one]
  obtain ⟨expSub, hFDivisibility⟩ : ∃ expSub : ℕ → AddSubgroup (Additive (hqAdicSub K M v α j)),
      ∀ r x, x ∈ expSub r ↔ val x - 1 ∈ wpInv K M v α (j + r) := by
    refine ⟨fun r =>
      { carrier := {x | val x - 1 ∈ wpInv K M v α (j + r)}
        add_mem' := fun {a b} ha hb => by
          have ha' : val a - 1 ∈ wpInv K M v α (j + r) := ha
          have hb' : val b - 1 ∈ wpInv K M v α (j + r) := hb
          show val (a + b) - 1 ∈ wpInv K M v α (j + r)
          have h1 : val (a + b) - 1 = (val a - 1) * val b + (val b - 1) := by rw [haddImpl]; ring
          rw [h1]
          exact add_mem (hM _ _ _ ha' (hSubEqBy_9 b)) hb'
        zero_mem' := by
          show val 0 - 1 ∈ wpInv K M v α (j + r)
          rw [hzeroImpl, sub_self]; exact zero_mem _
        neg_mem' := fun {a} ha => by
          have ha' : val a - 1 ∈ wpInv K M v α (j + r) := ha
          show val (-a) - 1 ∈ wpInv K M v α (j + r)
          have h1 : val (-a) - 1 = (-(val a - 1)) * val (-a) := by
            have := hneg a
            linear_combination this
          rw [h1]
          exact hM _ _ _ (neg_mem ha') (hSubEqBy_9 (-a)) }, fun r x => Iff.rfl⟩
  have hcast : ∀ r : ℕ, j + ((r + 1 : ℕ) : ℤ) = j + r + 1 := by intro r; push_cast; ring
  have hpowImpl : S ^ orderOf σ = 1 := by
    refine DFunLike.ext _ _ (fun x => hinj ?_)
    rw [hSp, pow_orderOf_eq_one, arithmeticActionEqEval]
    rfl
  have hanti : ∀ r, expSub (r + 1) ≤ expSub r := by
    intro r x hx
    rw [hFDivisibility] at hx ⊢
    exact unfoldAddSubgroupLe α (by push_cast; omega) hx
  have htop : expSub 0 = ⊤ := by
    refine eq_top_iff.2 (fun x _ => ?_)
    rw [hFDivisibility]; simpa using hSubEqBy_9 x
  have hMem_33 : ∀ r x, x ∈ expSub r → S x ∈ expSub r := by
    intro r x hx
    rw [hFDivisibility] at hx ⊢
    rw [hS1]; exact arithmeticActionMembership_5 α σ _ _ hx
  have hsep : ∀ x, (∀ r, x ∈ expSub r) → x = 0 := by
    intro x hx
    apply hinj
    rw [hzeroImpl]
    refine sub_eq_zero.1 (xEqZero_26 α hα _ (fun k => ?_))
    rcases le_or_gt k j with hk | hk
    · have := (hFDivisibility 0 x).1 (hx 0)
      simp only [Nat.cast_zero, add_zero] at this
      exact unfoldAddSubgroupLe α hk this
    · have := (hFDivisibility (k - j).toNat x).1 (hx _)
      rwa [show j + ((k - j).toNat : ℤ) = k by omega] at this
  have hcomp : ∀ y : ℕ → Additive (hqAdicSub K M v α j), (∀ r, y r ∈ expSub r) →
      ∃ s, ∀ r, s - ∑ i ∈ Finset.range r, y i ∈ expSub r := by
    intro y hy
    obtain ⟨s, hs⟩ := subMemAdd_2 α hα j (fun r => val (∑ i ∈ Finset.range r, y i)) (fun r => by
      show val (∑ i ∈ Finset.range (r + 1), y i) - val (∑ i ∈ Finset.range r, y i) ∈ _
      rw [Finset.sum_range_succ, haddImpl]
      have h1 : val (∑ i ∈ Finset.range r, y i) * val (y r) - val (∑ i ∈ Finset.range r, y i) =
          (val (y r) - 1) * val (∑ i ∈ Finset.range r, y i) := by ring
      rw [h1]
      exact hM _ _ _ ((hFDivisibility r _).1 (hy r)) (hSubEqBy_9 _))
    have hs0 : s - 1 ∈ wpInv K M v α j := by
      have := hs 0
      simpa [Finset.sum_range_zero, hzeroImpl] using this
    obtain ⟨mvPolynomialBound_2, hsx⟩ := hmkImpl s hs0
    refine ⟨mvPolynomialBound_2, fun r => ?_⟩
    rw [hFDivisibility, sub_eq_add_neg mvPolynomialBound_2, haddImpl, hsx]
    have hq := hneg (∑ i ∈ Finset.range r, y i)
    have h1 : s * val (-∑ i ∈ Finset.range r, y i) - 1 =
        (s - val (∑ i ∈ Finset.range r, y i)) * val (-∑ i ∈ Finset.range r, y i) := by
      linear_combination hq
    rw [h1]
    exact hM _ _ _ (hs r) (hSubEqBy_9 _)
  have hSubIdentity_65 : ∀ y, (1 - S) y = y - S y := fun y => rfl
  have g0Impl : ∀ r x, x ∈ expSub r → S x - x ∈ expSub (r + 1) →
      ∃ y ∈ expSub r, x - HQEnd.hqEnd S (orderOf σ) y ∈ expSub (r + 1) := by
    intro r x hx hOneLeAlgebraMap
    rw [hFDivisibility] at hx hOneLeAlgebraMap
    rw [hcast] at hOneLeAlgebraMap
    have hi : (c : ℤ) < j + r := by omega
    have hq := hneg x
    have h2 : adicAct K M (v.adicCompletion K) σ (val x - 1) - (val x - 1) ∈ wpInv K M v α (j + r + 1) := by
      rw [sub_eq_add_neg (S x), haddImpl, hS] at hOneLeAlgebraMap
      have h1 : adicAct K M (v.adicCompletion K) σ (val x - 1) - (val x - 1) =
          (adicAct K M (v.adicCompletion K) σ (val x) * val (-x) - 1) * val x := by
        rw [map_sub, map_one]; linear_combination (-(adicAct K M (v.adicCompletion K) σ (val x))) * hq
      rw [h1]; exact hM _ _ _ hOneLeAlgebraMap (hSubEqBy_9 x)
    obtain ⟨b, hb, hab⟩ := galMemAdd α hα σ hσ (j + r) (val x - 1) hx h2
    have hbj : b ∈ wpInv K M v α j := unfoldAddSubgroupLe α (by omega) hb
    obtain ⟨y, hy⟩ := hmkImpl (1 + b) (by simpa using hbj)
    refine ⟨y, ?_, ?_⟩
    · rw [hFDivisibility, hy]; simpa using hb
    · rw [hFDivisibility, hcast, sub_eq_add_neg x, haddImpl]
      have hq' := hneg (HQEnd.hqEnd S (orderOf σ) y)
      rw [hN, hy] at hq'
      have hc := adicCompletionMemAdd α c hmul (j + r) hi b hb
      have h1 : val x * val (-HQEnd.hqEnd S (orderOf σ) y) - 1 =
          ((val x - 1 - ∑ τ : Gal(M/K), adicAct K M (v.adicCompletion K) τ b) -
            (idealEqLog K M (v.adicCompletion K) (1 + b) - (1 + ∑ τ : Gal(M/K), adicAct K M (v.adicCompletion K) τ b))) *
            val (-HQEnd.hqEnd S (orderOf σ) y) := by
        linear_combination hq'
      rw [h1]
      exact hM _ _ _ (sub_mem hab hc) (hSubEqBy_9 _)
  have g1 : ∀ r x, x ∈ expSub r → HQEnd.hqEnd S (orderOf σ) x ∈ expSub (r + 1) →
      ∃ y ∈ expSub r, x - (y - S y) ∈ expSub (r + 1) := by
    intro r x hx isIntegralInProof_183
    rw [hFDivisibility] at hx isIntegralInProof_183
    rw [hcast, hN] at isIntegralInProof_183
    have hi : (c : ℤ) < j + r := by omega
    have hc := adicCompletionMemAdd α c hmul (j + r) hi (val x - 1) hx
    rw [add_sub_cancel] at hc
    have htrImpl : ∑ τ : Gal(M/K), adicAct K M (v.adicCompletion K) τ (val x - 1) ∈ wpInv K M v α (j + r + 1) := by
      have h1 : ∑ τ : Gal(M/K), adicAct K M (v.adicCompletion K) τ (val x - 1) = (idealEqLog K M (v.adicCompletion K) (val x) - 1) -
          (idealEqLog K M (v.adicCompletion K) (val x) - (1 + ∑ τ : Gal(M/K), adicAct K M (v.adicCompletion K) τ (val x - 1))) := by ring
      rw [h1]; exact sub_mem isIntegralInProof_183 hc
    obtain ⟨b, hb, hab⟩ := arithmeticActionMemAdd α hα σ hσ (j + r) (val x - 1) hx htrImpl
    have hbj : b ∈ wpInv K M v α j := unfoldAddSubgroupLe α (by omega) hb
    obtain ⟨y, hy⟩ := hmkImpl (1 + b) (by simpa using hbj)
    refine ⟨y, ?_, ?_⟩
    · rw [hFDivisibility, hy]; simpa using hb
    · rw [hFDivisibility, hcast, show x - (y - S y) = x + S y + -y by abel, haddImpl, haddImpl, hS, hy]
      have hq := hneg y
      rw [hy] at hq
      have hMapZeroDistinct : adicAct K M (v.adicCompletion K) σ b ∈ wpInv K M v α (j + r) := arithmeticActionMembership_5 α σ _ _ hb
      have hprodImpl : (val x - 1) * adicAct K M (v.adicCompletion K) σ b ∈ wpInv K M v α (j + r + 1) :=
        unfoldAddSubgroupLe α (by omega) (hmul _ _ _ _ hx hMapZeroDistinct)
      have h1 : val x * adicAct K M (v.adicCompletion K) σ (1 + b) * val (-y) - 1 =
          ((val x - 1 - (b - adicAct K M (v.adicCompletion K) σ b)) + (val x - 1) * adicAct K M (v.adicCompletion K) σ b) * val (-y) := by
        rw [map_add, map_one]; linear_combination hq
      rw [h1]
      exact hM _ _ _ (add_mem hab hprodImpl) (hSubEqBy_9 _)
  have hH := cardIdentity_77 S (orderOf σ) hpowImpl expSub hanti htop hMem_33 hsep hcomp g0Impl g1
  have key0Impl : ∀ x, S x = x → ∃ y, HQEnd.hqEnd S (orderOf σ) y = x := by
    intro x hx
    have hx' : x ∈ (1 - S).ker := by
      show (1 - S) x = 0
      rw [hSubIdentity_65, hx, sub_self]
    have hsub : Subsingleton (HQEnd.submoduleField S (orderOf σ)) := (Nat.card_eq_one_iff_unique.mp hH.1).1
    have h0 : ((⟨x, hx'⟩ : (1 - S).ker) :
        (1 - S).ker ⧸ (HQEnd.hqEnd S (orderOf σ)).range.addSubgroupOf (1 - S).ker) = 0 :=
      @Subsingleton.elim _ hsub _ _
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
    exact AddMonoidHom.mem_range.1 h0
  have key1Impl : ∀ x, HQEnd.hqEnd S (orderOf σ) x = 0 → ∃ y, y - S y = x := by
    intro x hx
    have hx' : x ∈ (HQEnd.hqEnd S (orderOf σ)).ker := by
      show HQEnd.hqEnd S (orderOf σ) x = 0
      exact hx
    have hsub : Subsingleton (HQEnd.kerObj S (orderOf σ)) := (Nat.card_eq_one_iff_unique.mp hH.2).1
    have h0 : ((⟨x, hx'⟩ : (HQEnd.hqEnd S (orderOf σ)).ker) :
        (HQEnd.hqEnd S (orderOf σ)).ker ⧸ (1 - S).range.addSubgroupOf (HQEnd.hqEnd S (orderOf σ)).ker) = 0 :=
      @Subsingleton.elim _ hsub _ _
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
    obtain ⟨y, hy⟩ := AddMonoidHom.mem_range.1 h0
    exact ⟨y, by rw [← hSubIdentity_65]; exact hy⟩
  refine ⟨fun u hu hfix => ?_, fun u hu sqrtLog_7 => ?_⟩
  · obtain ⟨x, hx⟩ := hmkImpl u hu
    obtain ⟨y, hy⟩ := key0Impl x (hinj (by rw [hS, hx]; exact hfix))
    refine ⟨((Additive.toMul y : hqAdicSub K M v α j) : (v.adicCompletion K ⊗[K] M)ˣ), by rw [← hvalImpl]; exact hSubEqBy_9 y, ?_⟩
    rw [← hvalImpl, ← hN, hy, hx]
  · obtain ⟨x, hx⟩ := hmkImpl u hu
    obtain ⟨y, hy⟩ := key1Impl x (hinj (by rw [hN, hx, hzeroImpl]; exact sqrtLog_7))
    refine ⟨((Additive.toMul y : hqAdicSub K M v α j) : (v.adicCompletion K ⊗[K] M)ˣ), by rw [← hvalImpl]; exact hSubEqBy_9 y, ?_⟩
    rw [← hvalImpl, ← hx, ← hS, ← haddImpl, ← hy, sub_add_cancel]
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/YMemAdd.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
open scoped TensorProduct
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
private theorem mulEqAdd_91 (a b : ℤ) : zwPow a * zwPow b = zwPow (a + b) := by
  unfold zwPow
  rw [← WithZero.coe_mul, ← ofAdd_add, neg_add]
private theorem wBound_5 (w : WithZero (Multiplicative ℤ)) :
    ∃ n : ℕ, w ≤ zwPow (-(n : ℤ)) := by
  induction w using WithZero.recZeroCoe with
  | zero => exact ⟨0, zero_le⟩
  | coe x =>
    refine ⟨(Multiplicative.toAdd x).toNat, ?_⟩
    unfold zwPow
    rw [WithZero.coe_le_coe, neg_neg]
    exact Multiplicative.toAdd_le.mp (by simp)
private theorem unfoldWithZeroLe {a b : ℕ} (h : a ≤ b) :
    zwPow (-(a : ℤ)) ≤ zwPow (-(b : ℤ)) := by
  unfold zwPow
  rw [WithZero.coe_le_coe, neg_neg, neg_neg]
  exact Multiplicative.toAdd_le.mp (by simpa using h)
private theorem existsWBoundUniv {ι : Type} [Fintype ι] (f : ι → WithZero (Multiplicative ℤ)) :
    ∃ n : ℕ, ∀ i, f i ≤ zwPow (-(n : ℤ)) := by
  choose g hg using fun i => wBound_5 (f i)
  exact ⟨Finset.univ.sup g, fun i =>
    (hg i).trans (unfoldWithZeroLe (Finset.le_sup (Finset.mem_univ i)))⟩
omit [IsGalois K M] in
private theorem addMembership_60 (α : M) (b : Module.Basis Gal(M/K) K M)
    (hb : ∀ σ, b σ = σ α) (m : M) (e k : ℤ)
    (hm : ∀ σ, Valued.v (algebraMap K (v.adicCompletion K) (b.repr m σ)) ≤ zwPow e)
    (x : v.adicCompletion K) (hx : Valued.v x ≤ zwPow k) :
    x ⊗ₜ[K] m ∈ wpInv K M v α (e + k) := by
  rw [← b.sum_repr m, TensorProduct.tmul_sum]
  refine AddSubgroup.sum_mem _ fun σ _ => ?_
  rw [← TensorProduct.smul_tmul, hb σ]
  refine AddSubgroup.subset_closure ⟨b.repr m σ • x, σ, ?_, rfl⟩
  rw [Algebra.smul_def, map_mul, ← mulEqAdd_91]
  exact mul_le_mul' (hm σ) hx
theorem yMemAdd (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α)
    (hint : IsIntegral ℤ α) :
    ∃ c : ℕ, (1 : (v.adicCompletion K ⊗[K] M)) ∈ wpInv K M v α (-(c : ℤ)) ∧
      ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ wpInv K M v α i → y ∈ wpInv K M v α j →
        x * y ∈ wpInv K M v α (i + j - c) := by
  have hcard : Fintype.card Gal(M/K) = Module.finrank K M := by
    rw [← Nat.card_eq_fintype_card]
    exact IsGalois.card_aut_eq_finrank K M
  let b := basisOfLinearIndependentOfCardEqFinrank hα hcard
  have hb : ∀ σ, b σ = σ α := fun σ => by
    simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank]
  obtain ⟨c₁, hc₁⟩ := existsWBoundUniv
    (fun σ : Gal(M/K) => Valued.v (algebraMap K (v.adicCompletion K) (b.repr 1 σ)))
  obtain ⟨c₂, hc₂⟩ := existsWBoundUniv
    (fun p : Gal(M/K) × Gal(M/K) × Gal(M/K) =>
      Valued.v (algebraMap K (v.adicCompletion K) (b.repr (p.1 α * p.2.1 α) p.2.2)))
  refine ⟨max c₁ c₂, ?_, ?_⟩
  · rw [Algebra.TensorProduct.one_def]
    have h := addMembership_60 (v := v) α b hb 1 (-(max c₁ c₂ : ℕ) : ℤ) 0
      (fun σ => (hc₁ σ).trans (unfoldWithZeroLe (le_max_left _ _))) 1
      (by simp [zwPow])
    simpa using h
  · intro i j x y hx hy
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨a, τ, ha, rfl⟩ := hx
      induction hy using AddSubgroup.closure_induction with
      | mem y hy =>
        obtain ⟨a', ρ, ha', rfl⟩ := hy
        rw [Algebra.TensorProduct.tmul_mul_tmul]
        have h := addMembership_60 (v := v) α b hb (τ α * ρ α) (-(max c₁ c₂ : ℕ) : ℤ) (i + j)
          (fun σ => (hc₂ (τ, ρ, σ)).trans (unfoldWithZeroLe (le_max_right _ _))) (a * a')
          (by rw [map_mul, ← mulEqAdd_91]; exact mul_le_mul' ha ha')
        have he : (-(max c₁ c₂ : ℕ) : ℤ) + (i + j) = i + j - (max c₁ c₂ : ℕ) := by ring
        rwa [he] at h
      | zero => simp
      | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
      | neg y _ hy => rw [mul_neg]; exact neg_mem hy
    | zero => simp
    | add x z _ _ hx hz => rw [add_mul]; exact add_mem hx hz
    | neg x _ hx => rw [neg_mul]; exact neg_mem hx
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/ExistsIsAlgebraicExistsIntegral.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
open scoped TensorProduct
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
theorem existsIsAlgebraicExistsIntegral (hcyc : IsCyclic Gal(M/K)) :
    ∃ κ : ℕ, ∀ k, κ ≤ k → hqAdicSub_3 K v k ≤ hqAdicSub_2 K M v := by
  classical
  obtain ⟨d, hd0Impl, hIsIntegralIdentity_8⟩ := IsAlgebraic.exists_integral_multiple
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ M).mpr
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (IsGalois.normalBasis K M 1)))
  set α₀ : M := IsGalois.normalBasis K M 1 with hα₀
  have hFinrankLeFactorial : (d : K) ≠ 0 := Int.cast_ne_zero.mpr hd0Impl
  have hlinImpl : LinearIndependent K fun τ : Gal(M/K) => τ (d • α₀) := by
    have h0 := (IsGalois.normalBasis K M).linearIndependent.units_smul
      (fun _ : Gal(M/K) => Units.mk0 (d : K) hFinrankLeFactorial)
    convert h0 using 1
    funext τ
    show τ (d • α₀) = Units.mk0 (d : K) hFinrankLeFactorial • (IsGalois.normalBasis K M τ)
    rw [IsGalois.normalBasis_apply, map_zsmul, Units.smul_mk0, Int.cast_smul_eq_zsmul]
  obtain ⟨c, h1, hmul⟩ := yMemAdd (v := v) (d • α₀) hlinImpl hIsIntegralIdentity_8
  obtain ⟨σ, hσ⟩ := hcyc.exists_generator
  refine ⟨2 * c + 1, fun k hk => ?_⟩
  rw [hqAdicSub_3, Subgroup.closure_le]
  rintro u ⟨-, hu1⟩
  set F := v.adicCompletion K
  set U : (F ⊗[K] M)ˣ := Units.map (algebraMap F (F ⊗[K] M)).toMonoidHom u with hU
  have hUc : (U : F ⊗[K] M) = algebraMap F (F ⊗[K] M) (u : F) := rfl
  have submoduleSpanInProof_52 : (U : F ⊗[K] M) - 1 ∈ wpInv K M v (d • α₀) ((c : ℤ) + 1) := by
    have hs := imageMembership (v := v) (d • α₀) (k : ℤ) (-(c : ℤ)) ((u : F) - 1) hu1 1 h1
    have heq : ((u : F) - 1) • (1 : F ⊗[K] M) = (U : F ⊗[K] M) - 1 := by
      rw [hUc, sub_smul, one_smul, Algebra.algebraMap_eq_smul_one]
    rw [heq] at hs
    exact unfoldAddSubgroupLe (d • α₀) (by omega) hs
  have hfix : adicAct K M F σ U = U := by
    rw [hUc]; exact arithmeticActionEqAlgebraMap σ _
  obtain ⟨w, -, hw⟩ := (adicCompletionIdentity (d • α₀) hlinImpl c hmul ((c : ℤ) + 1) (by omega) σ hσ).1
    U submoduleSpanInProof_52 hfix
  exact Subgroup.subset_closure ⟨w, by rw [hw, hUc]⟩
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/AlgebraMapIdentity.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
namespace PrimesOverFinitePrimesOverTheory
open NumberField IsDedekindDomain
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
theorem algebraMapIdentity_274 [IsGalois K M] {p : Ideal (𝓞 K)} (hp : p.IsMaximal) (k : ℕ)
    (m : M) (h : ∀ Q : Ideal (𝓞 M), Q.IsMaximal → Q.under (𝓞 K) = p →
      ∃ y z : 𝓞 M, y ∉ Q ∧ z ∈ Q ^ k ∧ m * (y : M) = (z : M)) :
    ∃ (t : 𝓞 K) (w : 𝓞 M), t ∉ p ∧
      (∀ Q : Ideal (𝓞 M), Q.IsMaximal → Q.under (𝓞 K) = p → w ∈ Q ^ k) ∧
      algebraMap K M (t : K) * m = (w : M) := by
  classical
  have : p.IsMaximal := hp
  have : FiniteDimensional K M := Module.Finite.of_restrictScalars_finite ℚ K M
  have hPrimesOverIffIsMaximal : ∀ Q : Ideal (𝓞 M), Q ∈ p.primesOver (𝓞 M) ↔ Q.IsMaximal ∧ Q.under (𝓞 K) = p := by
    intro Q
    constructor
    · rintro ⟨hQp, hQl⟩
      exact ⟨Ideal.IsMaximal.of_liesOver_isMaximal Q p, hQl.over.symm⟩
    · rintro ⟨isMaximalInProof_12, hAevalEqZero_3⟩
      exact ⟨isMaximalInProof_12.isPrime, ⟨hAevalEqZero_3.symm⟩⟩
  set S : Finset (Ideal (𝓞 M)) := (IsDedekindDomain.primesOver_finite p (𝓞 M)).toFinset with hSdef
  have hToSubringIff : ∀ Q, Q ∈ S ↔ Q.IsMaximal ∧ Q.under (𝓞 K) = p := fun Q => by
    rw [hSdef, Set.Finite.mem_toFinset]
    exact hPrimesOverIffIsMaximal Q
  have h' : ∀ Q : Ideal (𝓞 M), ∃ y z : 𝓞 M,
      Q ∈ S → y ∉ Q ∧ z ∈ Q ^ k ∧ m * (y : M) = (z : M) := by
    intro Q
    by_cases hQ : Q ∈ S
    · obtain ⟨y, z, h1, h2, h3⟩ := h Q ((hToSubringIff Q).1 hQ).1 ((hToSubringIff Q).1 hQ).2
      exact ⟨y, z, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, 0, fun h => absurd h hQ⟩
  choose y z hyz using h'
  have he : ∀ Q ∈ S, ∃ e : 𝓞 M, e ∈ ∏ Q' ∈ S.erase Q, Q' ^ (k + 1) ∧ e ∉ Q := by
    intro Q hQ
    have isMaximalInProof_12 := ((hToSubringIff Q).1 hQ).1
    have hnle : ¬ (∏ Q' ∈ S.erase Q, Q' ^ (k + 1)) ≤ Q := by
      rw [Ideal.IsPrime.prod_le isMaximalInProof_12.isPrime]
      rintro ⟨Q', hQ', hle⟩
      have h1 : Q' ≤ Q := Ideal.IsPrime.le_of_pow_le (hP := isMaximalInProof_12.isPrime) hle
      exact (Finset.ne_of_mem_erase hQ')
        ((((hToSubringIff Q').1 (Finset.mem_of_mem_erase hQ')).1).eq_of_le isMaximalInProof_12.ne_top h1)
    obtain ⟨e, he1, he2Impl⟩ := SetLike.not_le_iff_exists.1 hnle
    exact ⟨e, he1, he2Impl⟩
  choose! e he using he
  have hJImpl : ∀ Q ∈ S, ∀ Q' ∈ S, Q' ≠ Q → e Q' ∈ Q ^ (k + 1) := by
    intro Q hQ Q' hQ' hNeInProof
    exact Ideal.le_of_dvd (Finset.dvd_prod_of_mem (fun Q'' => Q'' ^ (k + 1))
      (Finset.mem_erase.2 ⟨hNeInProof.symm, hQ⟩)) (he Q' hQ').1
  set Y : 𝓞 M := ∑ Q ∈ S, e Q * y Q with hY
  set W : 𝓞 M := ∑ Q ∈ S, e Q * z Q with hW
  have hWY : (W : M) = m * (Y : M) := by
    rw [hW, hY]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    have h3 := (hyz Q hQ).2.2
    linear_combination (-((e Q : 𝓞 M) : M)) * h3
  have hMulLeAlgebraicNumbers : ∀ Q ∈ S, Y ∉ Q := by
    intro Q hQ hByIdentity_17
    have isMaximalInProof_12 := ((hToSubringIff Q).1 hQ).1
    have hrestImpl : ∑ Q' ∈ S.erase Q, e Q' * y Q' ∈ Q :=
      Ideal.sum_mem _ fun Q' hQ' => Ideal.mul_mem_right _ _
        (Ideal.pow_le_self (Nat.succ_ne_zero k)
          (hJImpl Q hQ Q' (Finset.mem_of_mem_erase hQ') (Finset.ne_of_mem_erase hQ')))
    rw [hY, ← Finset.add_sum_erase _ _ hQ] at hByIdentity_17
    have h2 : e Q * y Q ∈ Q := by
      have h3 := Q.sub_mem hByIdentity_17 hrestImpl
      simpa using h3
    rcases isMaximalInProof_12.isPrime.mem_or_mem h2 with h3 | h3
    · exact (he Q hQ).2 h3
    · exact (hyz Q hQ).1 h3
  have hWLePow : ∀ Q ∈ S, W ∈ Q ^ k := by
    intro Q hQ
    rw [hW, ← Finset.add_sum_erase _ _ hQ]
    refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hyz Q hQ).2.1) ?_
    exact Ideal.sum_mem _ fun Q' hQ' => Ideal.mul_mem_right _ _
      (Ideal.pow_le_pow_right (Nat.le_succ k)
        (hJImpl Q hQ Q' (Finset.mem_of_mem_erase hQ') (Finset.ne_of_mem_erase hQ')))
  obtain ⟨t, ht⟩ : ∃ t : 𝓞 K, ∏ σ : Gal(M/K), galRestrict (𝓞 K) K M (𝓞 M) σ Y =
      algebraMap (𝓞 K) (𝓞 M) t := ⟨_, prod_galRestrict_eq_norm (𝓞 K) K M (𝓞 M) Y⟩
  have hdvd : Y ∣ algebraMap (𝓞 K) (𝓞 M) t := by
    rw [← ht]
    have h1 := Finset.dvd_prod_of_mem (fun σ : Gal(M/K) => galRestrict (𝓞 K) K M (𝓞 M) σ Y)
      (Finset.mem_univ 1)
    simpa using h1
  obtain ⟨c, hc⟩ := hdvd
  refine ⟨t, W * c, ?_, fun Q isMaximalInProof_12 hAevalEqZero_3 => Ideal.mul_mem_right _ _ (hWLePow Q ((hToSubringIff Q).2 ⟨isMaximalInProof_12, hAevalEqZero_3⟩)), ?_⟩
  · intro htp
    obtain ⟨LatticeSubmoduleCondition, hIdealExistsMaximalIdealLiesOverOf_2, hIdealExistsMaximalIdealLiesOverOf_6⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) p
    have hUnderEqOver : LatticeSubmoduleCondition.under (𝓞 K) = p := hIdealExistsMaximalIdealLiesOverOf_6.over.symm
    have hmem : algebraMap (𝓞 K) (𝓞 M) t ∈ LatticeSubmoduleCondition := by
      rw [← hUnderEqOver] at htp
      exact Ideal.mem_comap.1 htp
    rw [← ht] at hmem
    obtain ⟨σ, -, hσ⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hIdealExistsMaximalIdealLiesOverOf_2.isPrime)).1 hmem
    set IsNoetherianRingIsAlgebraicCondition : Ideal (𝓞 M) := LatticeSubmoduleCondition.comap (galRestrict (𝓞 K) K M (𝓞 M) σ) with hQ1Impl
    have hIsMaximalIdentity_3 : IsNoetherianRingIsAlgebraicCondition.IsMaximal :=
      Ideal.comap_isMaximal_of_surjective _ (EquivLike.surjective _)
    have hUnderIdentity_2 : IsNoetherianRingIsAlgebraicCondition.under (𝓞 K) = p := by
      rw [← hUnderEqOver]
      ext x
      change algebraMap (𝓞 K) (𝓞 M) x ∈ IsNoetherianRingIsAlgebraicCondition ↔ algebraMap (𝓞 K) (𝓞 M) x ∈ LatticeSubmoduleCondition
      rw [hQ1Impl, Ideal.mem_comap, AlgEquiv.commutes]
    exact hMulLeAlgebraicNumbers IsNoetherianRingIsAlgebraicCondition ((hToSubringIff IsNoetherianRingIsAlgebraicCondition).2 ⟨hIsMaximalIdentity_3, hUnderIdentity_2⟩) (Ideal.mem_comap.2 hσ)
  · have h1 : algebraMap K M (t : K) = ((algebraMap (𝓞 K) (𝓞 M) t : 𝓞 M) : M) := rfl
    rw [h1, hc, show ((Y * c : 𝓞 M) : M) = (Y : M) * (c : M) from rfl,
      show ((W * c : 𝓞 M) : M) = (W : M) * (c : M) from rfl, hWY]
    ring
end PrimesOverFinitePrimesOverTheory
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/WMemIdeal.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
namespace PrimesOverFinitePrimesOverTheory
open NumberField IsDedekindDomain
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
theorem wMemIdeal {p : Ideal (𝓞 K)} (hp : p.IsMaximal) (hp0 : p ≠ ⊥) :
    ∃ N : ℕ, ∀ (n : ℕ) (w : 𝓞 M),
      (∀ Q : Ideal (𝓞 M), Q.IsMaximal → Q.under (𝓞 K) = p → w ∈ Q ^ (N * n)) →
        w ∈ Ideal.map (algebraMap (𝓞 K) (𝓞 M)) (p ^ n) := by
  classical
  have hinj : Function.Injective (algebraMap (𝓞 K) (𝓞 M)) :=
    FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 M)
  have hJ0Impl : Ideal.map (algebraMap (𝓞 K) (𝓞 M)) p ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective hinj).not.mpr hp0
  have hfin : (p.primesOver (𝓞 M)).Finite := IsDedekindDomain.primesOver_finite p (𝓞 M)
  have hmem : ∀ Q : Ideal (𝓞 M), Q ∈ hfin.toFinset ↔ Q.IsPrime ∧ Q.LiesOver p := by
    intro Q
    simp [Ideal.primesOver]
  have hmax : ∀ Q ∈ hfin.toFinset, Q.IsMaximal := by
    intro Q hQ
    have hQ' : Q ∈ p.primesOver (𝓞 M) := (Set.Finite.mem_toFinset hfin).mp hQ
    exact hQ'.1.isMaximal (Ideal.ne_bot_of_mem_primesOver hp0 hQ')
  have hIJ : (∏ Q ∈ hfin.toFinset, Q) ≤ (Ideal.map (algebraMap (𝓞 K) (𝓞 M)) p).radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf ?_
    rintro P ⟨hJP, hP⟩
    have hP0 : P ≠ ⊥ := fun h => hJ0Impl (le_bot_iff.mp (h ▸ hJP))
    have hpP : p ≤ P.under (𝓞 K) := Ideal.map_le_iff_le_comap.mp hJP
    have hupImpl : p = P.under (𝓞 K) :=
      hp.eq_of_le (Ideal.IsPrime.ne_top (Ideal.IsPrime.under (𝓞 K) P)) hpP
    have hPs : P ∈ hfin.toFinset := (hmem P).mpr ⟨hP, ⟨hupImpl⟩⟩
    exact Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ hPs)
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hIJ
    (IsNoetherian.noetherian (∏ Q ∈ hfin.toFinset, Q))
  refine ⟨N, fun n w hw => ?_⟩
  have hcop : (hfin.toFinset : Set (Ideal (𝓞 M))).Pairwise
      (Function.onFun IsCoprime fun Q : Ideal (𝓞 M) => Q ^ (N * n)) := by
    intro Q hQ Q' hQ' hNeInProof
    have h1 : IsCoprime Q Q' := Ideal.isCoprime_iff_sup_eq.mpr
      ((hmax Q hQ).coprime_of_ne (hmax Q' hQ') hNeInProof)
    exact h1.pow
  have hw' : w ∈ ∏ Q ∈ hfin.toFinset, Q ^ (N * n) := by
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime hcop]
    simp only [Submodule.mem_iInf]
    intro Q hQ
    obtain ⟨-, hQl⟩ := (hmem Q).mp hQ
    exact hw Q (hmax Q hQ) hQl.over.symm
  rw [Finset.prod_pow, pow_mul] at hw'
  rw [Ideal.map_pow]
  exact Ideal.pow_right_mono hN n hw'
end PrimesOverFinitePrimesOverTheory
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/IdealLeSub.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
namespace PrimesOverFinitePrimesOverTheory
open NumberField IsDedekindDomain
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
private lemma mulEqAdd_88 (a b : ℤ) : zwPow a * zwPow b = zwPow (a + b) := by
  unfold zwPow
  rw [← WithZero.coe_mul, ← ofAdd_add, neg_add]
private lemma unfoldWithZeroLe_3 {a b : ℤ} (h : b ≤ a) : zwPow a ≤ zwPow b := by
  unfold zwPow
  exact WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr (neg_le_neg h))
private lemma xBound_31 (x : WithZero (Multiplicative ℤ)) :
    ∃ e : ℕ, x ≤ zwPow (-(e : ℤ)) := by
  induction x using WithZero.recZeroCoe with
  | zero => exact ⟨0, zero_le⟩
  | coe g =>
    refine ⟨(Multiplicative.toAdd g).toNat, ?_⟩
    unfold zwPow
    rw [neg_neg]
    refine WithZero.coe_le_coe.mpr ?_
    rw [← Multiplicative.toAdd_le, toAdd_ofAdd]
    exact Int.self_le_toNat _
private lemma existsXBoundSingleLeSum {J : Type} [Fintype J]
    (f : J → WithZero (Multiplicative ℤ)) : ∃ e : ℕ, ∀ j, f j ≤ zwPow (-(e : ℤ)) := by
  choose g hg using fun j => xBound_31 (f j)
  refine ⟨∑ j, g j, fun j => (hg j).trans (unfoldWithZeroLe_3 ?_)⟩
  have h := Finset.single_le_sum (f := g) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  exact neg_le_neg (by exact_mod_cast h)
private lemma valuationBound_100 {ι : Type} [Fintype ι] (b : Module.Basis ι K M)
    (v : HeightOneSpectrum (𝓞 K)) :
    ∃ e : ℕ, ∀ (y : 𝓞 M) (i : ι), v.valuation K (b.repr (y : M) i) ≤ zwPow (-(e : ℤ)) := by
  obtain ⟨e, he⟩ := existsXBoundSingleLeSum
    (fun p : Module.Free.ChooseBasisIndex ℤ (𝓞 M) × ι =>
      v.valuation K (b.repr ((RingOfIntegers.basis M p.1 : 𝓞 M) : M) p.2))
  refine ⟨e, fun y i => ?_⟩
  have hy : (y : M) = ∑ l, (RingOfIntegers.basis M).repr y l •
      ((RingOfIntegers.basis M l : 𝓞 M) : M) := by
    conv_lhs => rw [← (RingOfIntegers.basis M).sum_repr y]
    push_cast
    rfl
  rw [hy, map_sum, Finsupp.finsetSum_apply]
  refine Valuation.map_sum_le _ (fun l _ => ?_)
  rw [map_zsmul, Finsupp.smul_apply, zsmul_eq_mul, Valuation.map_mul]
  have hc : v.valuation K (((RingOfIntegers.basis M).repr y l : ℤ) : K) ≤ 1 := by
    have h := v.valuation_le_one (K := K) (((RingOfIntegers.basis M).repr y l : ℤ) : 𝓞 K)
    exact_mod_cast h
  calc _ ≤ 1 * zwPow (-(e : ℤ)) := mul_le_mul' hc (he (l, i))
    _ = _ := one_mul _
theorem idealLeSub {ι : Type} [Fintype ι] (b : Module.Basis ι K M)
    (v : HeightOneSpectrum (𝓞 K)) :
    ∃ e : ℕ, ∀ (n : ℕ) (w : 𝓞 M), w ∈ Ideal.map (algebraMap (𝓞 K) (𝓞 M)) (v.asIdeal ^ n) →
      ∀ i, v.valuation K (b.repr (w : M) i) ≤ zwPow ((n : ℤ) - e) := by
  obtain ⟨e, he⟩ := valuationBound_100 b v
  refine ⟨e, fun n w hw i => ?_⟩
  have hw' : w ∈ (v.asIdeal ^ n) • (⊤ : Submodule (𝓞 K) (𝓞 M)) := by
    rw [Ideal.smul_top_eq_map]
    exact hw
  refine Submodule.smul_induction_on
    (p := fun x : 𝓞 M => v.valuation K (b.repr (x : M) i) ≤ zwPow ((n : ℤ) - e)) hw' ?_ ?_
  · intro r hr x _
    have hcoe : ((r • x : 𝓞 M) : M) = (algebraMap (𝓞 K) K r) • (x : M) := by
      rw [Algebra.smul_def, Algebra.smul_def]
      rfl
    show v.valuation K (b.repr ((r • x : 𝓞 M) : M) i) ≤ zwPow ((n : ℤ) - e)
    rw [hcoe, map_smul, Finsupp.smul_apply, smul_eq_mul, Valuation.map_mul,
      v.valuation_of_algebraMap]
    have hr' : v.intValuation r ≤ zwPow (n : ℤ) :=
      (v.intValuation_le_pow_iff_mem r n).mpr hr
    calc _ ≤ zwPow (n : ℤ) * zwPow (-(e : ℤ)) := mul_le_mul' hr' (he x i)
      _ = _ := by rw [mulEqAdd_88, sub_eq_add_neg]
  · intro x y hx hy
    show v.valuation K (b.repr ((x + y : 𝓞 M) : M) i) ≤ zwPow ((n : ℤ) - e)
    push_cast
    rw [map_add, Finsupp.add_apply]
    exact Valuation.map_add_le _ hx hy
end PrimesOverFinitePrimesOverTheory
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/Subgroup.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
open scoped TensorProduct
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
theorem hqGrp_77 (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α)
    (hint : IsIntegral ℤ α) (c : ℕ) (h1 : (1 : (v.adicCompletion K ⊗[K] M)) ∈ wpInv K M v α (-(c : ℤ)))
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ wpInv K M v α i → y ∈ wpInv K M v α j →
      x * y ∈ wpInv K M v α (i + j - c))
    (j : ℤ) (hj : (c : ℤ) < j) :
    let W : Subgroup Mˣ := (hqAdicSub K M v α j).comap
      (Units.map (Algebra.TensorProduct.includeRight : M →ₐ[K] (v.adicCompletion K ⊗[K] M)).toMonoidHom)
    (∀ σ : Gal(M/K), ∀ w ∈ W, Units.map (σ : M →* M) w ∈ W) ∧
    (∀ Q : Ideal (𝓞 M), Q.IsMaximal → Q.under (𝓞 K) = v.asIdeal → W ≤ hqGrp_20 M Q 0) ∧
    ∃ k : ℕ, (⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) = v.asIdeal), hqGrp_20 M Q k) ≤ W := by
  intro W
  classical
  obtain ⟨B, hB, hAdicCompletion_3⟩ := adicCompletionIffValued (v := v) α hα
  have hcard : Fintype.card Gal(M/K) = Module.finrank K M := by
    rw [← Nat.card_eq_fintype_card]; exact IsGalois.card_aut_eq_finrank K M
  let b : Module.Basis Gal(M/K) K M := basisOfLinearIndependentOfCardEqFinrank hα hcard
  have hb : ∀ τ, b τ = τ α := fun τ => by
    simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hcoord : ∀ (m : M) τ, B.repr ((1 : v.adicCompletion K) ⊗ₜ[K] m) τ =
      algebraMap K (v.adicCompletion K) (b.repr m τ) := by
    intro m τ
    have hsum : (1 : v.adicCompletion K) ⊗ₜ[K] m =
        ∑ σ, algebraMap K (v.adicCompletion K) (b.repr m σ) • B σ := by
      conv_lhs => rw [← b.sum_repr m]
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [hB σ, TensorProduct.tmul_smul, algebraMap_smul, hb σ]
    rw [hsum, B.repr_sum_self]
  have hvalImpl : ∀ a : K, Valued.v (algebraMap K (v.adicCompletion K) a) = v.valuation K a := fun a =>
    IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v a
  have hmem : ∀ (m : M) (i : ℤ), (1 : v.adicCompletion K) ⊗ₜ[K] m ∈ wpInv K M v α i ↔
      ∀ τ, v.valuation K (b.repr m τ) ≤ zwPow i := by
    intro m i
    rw [hAdicCompletion_3]
    simp only [hcoord, hvalImpl]
  have hWl : ∀ y : Mˣ, y ∈ W ↔ (1 : v.adicCompletion K) ⊗ₜ[K] ((y : M) - 1) ∈ wpInv K M v α j := by
    intro y
    change Units.map _ y ∈ hqAdicSub K M v α j ↔ _
    rw [adicCompletionIff α hα c hmul j hj]
    simp only [Units.coe_map, MonoidHom.coe_coe, AlgHom.coe_toMonoidHom,
      Algebra.TensorProduct.includeRight_apply]
    rw [TensorProduct.tmul_sub, ← Algebra.TensorProduct.one_def]
    rfl
  have hW : ∀ y : Mˣ, y ∈ W ↔ ∀ τ, v.valuation K (b.repr ((y : M) - 1) τ) ≤ zwPow j := by
    intro y
    rw [hWl, hmem]
  have hcoe : ∀ r : 𝓞 K, algebraMap (𝓞 M) M (algebraMap (𝓞 K) (𝓞 M) r) =
      algebraMap K M (algebraMap (𝓞 K) K r) := fun r => rfl
  have hexpImpl : zwPow j < 1 := by
    unfold zwPow
    rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← ofAdd_zero, Multiplicative.ofAdd_lt]
    omega
  refine ⟨fun σ w hw => ?_, fun Q hQ hQp => ?_, ?_⟩
  · rw [hWl] at hw ⊢
    have hact : (1 : v.adicCompletion K) ⊗ₜ[K] ((Units.map (σ : M →* M) w : M) - 1) =
        adicAct K M (v.adicCompletion K) σ ((1 : v.adicCompletion K) ⊗ₜ[K] ((w : M) - 1)) := by
      simp [adicAct, map_sub]
    rw [hact]
    exact arithmeticActionMembership_5 α σ j _ hw
  · intro y hy
    rw [hW] at hy
    have hQc : ∀ r : 𝓞 K, r ∈ v.asIdeal → algebraMap (𝓞 K) (𝓞 M) r ∈ Q := by
      intro r hr
      rw [← hQp] at hr
      exact hr
    have key : ∀ s : Finset Gal(M/K), ∃ (t : 𝓞 K) (z : 𝓞 M), t ∉ v.asIdeal ∧ z ∈ Q ∧
        algebraMap K M (t : K) * (∑ τ ∈ s, b.repr ((y : M) - 1) τ • τ α) = (z : M) := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨1, 0, v.isPrime.ne_top ∘ (Ideal.eq_top_iff_one _).mpr, Q.zero_mem, by simp⟩
      | insert τ s hτ ih =>
        obtain ⟨t, z, ht, hz, htzImpl⟩ := ih
        have hle : v.valuation K (b.repr ((y : M) - 1) τ) ≤ 1 := (hy τ).trans hexpImpl.le
        obtain ⟨n, d, hnd⟩ :=
          IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer v _ hle
        have hd1Impl : v.valuation K (algebraMap (𝓞 K) K (d : 𝓞 K)) = 1 := by
          rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
          exact (v.intValuation_eq_one_iff_mem_primeCompl _).mpr d.2
        have hn : n ∈ v.asIdeal := by
          rw [← IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem (K := K)]
          have := congrArg (v.valuation K) hnd
          rw [map_mul, hd1Impl, mul_one] at this
          change v.valuation K (algebraMap (𝓞 K) K n) < 1
          rw [← this]
          exact (hy τ).trans_lt hexpImpl
        have hIsIntegralIdentity_41 : IsIntegral ℤ (τ α) := hint.map (τ : M →ₐ[K] M)
        refine ⟨t * d, z * algebraMap (𝓞 K) (𝓞 M) d + algebraMap (𝓞 K) (𝓞 M) (t * n) * ⟨τ α, hIsIntegralIdentity_41⟩,
          ?_, ?_, ?_⟩
        · intro hmem
          rcases v.isPrime.mem_or_mem hmem with h | h
          · exact ht h
          · exact d.2 h
        · exact Q.add_mem (Q.mul_mem_right _ hz) (Q.mul_mem_right _ (hQc _ (v.asIdeal.mul_mem_left _ hn)))
        · have hToListEqSublist := congrArg (algebraMap K M) hnd
          rw [map_mul] at hToListEqSublist
          rw [Finset.sum_insert hτ]
          simp only [RingOfIntegers.coe_eq_algebraMap, map_add, map_mul, hcoe, RingOfIntegers.map_mk,
            Algebra.smul_def] at htzImpl hToListEqSublist ⊢
          have hp : (algebraMap (𝓞 M) M) ((algebraMap (𝓞 K) (𝓞 M)) t * (algebraMap (𝓞 K) (𝓞 M)) n *
              ⟨τ α, hIsIntegralIdentity_41⟩) = algebraMap K M (algebraMap (𝓞 K) K t) *
              algebraMap K M (algebraMap (𝓞 K) K n) * τ α := rfl
          linear_combination (algebraMap K M (algebraMap (𝓞 K) K d)) * htzImpl +
            (algebraMap K M (algebraMap (𝓞 K) K t) * τ α) * hToListEqSublist - hp
    obtain ⟨t, z, ht, hz, htzImpl⟩ := key Finset.univ
    have hsum : (∑ τ ∈ Finset.univ, b.repr ((y : M) - 1) τ • τ α) = (y : M) - 1 := by
      conv_rhs => rw [← b.sum_repr ((y : M) - 1)]
      simp only [hb]
    rw [hsum] at htzImpl
    have hQMembership : algebraMap (𝓞 K) (𝓞 M) t ∉ Q := by
      intro h
      apply ht
      rw [← hQp]
      exact h
    apply Subgroup.subset_closure
    refine ⟨z + algebraMap (𝓞 K) (𝓞 M) t, algebraMap (𝓞 K) (𝓞 M) t, ?_, hQMembership, ?_, by simp⟩
    · intro h
      exact hQMembership (by simpa using Q.sub_mem h hz)
    · simp only [RingOfIntegers.coe_eq_algebraMap, map_add, hcoe] at htzImpl ⊢
      rw [← htzImpl]
      ring
  · obtain ⟨N, hN⟩ := PrimesOverFinitePrimesOverTheory.wMemIdeal (M := M) v.isMaximal v.ne_bot
    obtain ⟨e, he⟩ := PrimesOverFinitePrimesOverTheory.idealLeSub b v
    refine ⟨N * (j + e).toNat, fun y hy => ?_⟩
    rw [hW]
    have hloc : ∀ Q : Ideal (𝓞 M), Q.IsMaximal → Q.under (𝓞 K) = v.asIdeal →
        ∃ y' z : 𝓞 M, y' ∉ Q ∧ z ∈ Q ^ (N * (j + e).toNat) ∧ ((y : M) - 1) * (y' : M) = (z : M) := by
      intro Q hQ hQp
      have hyQ := Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hy Q) ⟨hQ, hQp⟩
      haveI := hQ.isPrime
      obtain ⟨x, y', hx, hy', hxy, hsub⟩ := (powIff Q _ y).mp hyQ
      refine ⟨y', x - y', hy', hsub, ?_⟩
      simp only [RingOfIntegers.coe_eq_algebraMap, map_sub] at hxy ⊢
      rw [sub_mul, one_mul, hxy]
    obtain ⟨t, w, ht, hw, htwImpl⟩ := PrimesOverFinitePrimesOverTheory.algebraMapIdentity_274 v.isMaximal _ _ hloc
    have hwmImpl := hN _ w hw
    intro τ
    have h2 := he _ w hwmImpl τ
    rw [← htwImpl, ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul] at h2
    have ht1Impl : v.valuation K (t : K) = 1 := by
      rw [RingOfIntegers.coe_eq_algebraMap, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
      exact (v.intValuation_eq_one_iff_mem_primeCompl _).mpr ht
    rw [ht1Impl, one_mul] at h2
    refine h2.trans ?_
    unfold zwPow
    rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
    omega
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/AdicCompletionIdentity.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
open scoped TensorProduct
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
private theorem wBoundLocalAdic (γ : WithZero (Multiplicative ℤ)) : ∃ n : ℤ, γ ≤ zwPow (-n) := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact ⟨0, zero_le⟩
  | coe g =>
    refine ⟨Multiplicative.toAdd g, le_of_eq ?_⟩
    simp [zwPow]
private theorem unfoldWithZeroLeLocalAdic (a b : ℤ) (h : a ≤ b) : zwPow (-a) ≤ zwPow (-b) := by
  unfold zwPow
  exact WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr (by omega))
private theorem tendstoIdentity (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (y : v.adicCompletion K)
    (k : ℤ) : ∃ a : K, Valued.v (y - algebraMap K (v.adicCompletion K) a) ≤ zwPow k := by
  obtain ⟨b, hb⟩ := IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_surjective K v (zwPow k)
  have hb0Impl : Valued.v b ≠ 0 := by
    rw [hb]; exact WithZero.coe_ne_zero
  have hr : (Valued.v : Valuation (v.adicCompletion K) (WithZero (Multiplicative ℤ))).restrict b ≠ 0 :=
    ((Valuation.restrict_pos_iff _ b).mpr (zero_lt_iff.mpr hb0Impl)).ne'
  have hS : {z : v.adicCompletion K | Valued.v (z - y) < Valued.v b} ∈ nhds y := by
    rw [Valued.mem_nhds]
    exact ⟨Units.mk0 _ hr, fun z hz => (Valuation.restrict_lt_iff _).mp hz⟩
  obtain ⟨a, ha⟩ := (IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap (K := K) (v := v)).mem_nhds hS
  refine ⟨a, ?_⟩
  have ha' : Valued.v (algebraMap K (v.adicCompletion K) a - y) < Valued.v b := ha
  rw [Valuation.map_sub_swap, ← hb]
  exact ha'.le
theorem adicCompletionIdentity_2 (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α) (c : ℕ)
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ wpInv K M v α i → y ∈ wpInv K M v α j →
      x * y ∈ wpInv K M v α (i + j - c))
    (j : ℤ) (hj : (c : ℤ) < j) (x : (v.adicCompletion K ⊗[K] M)ˣ) :
    ∃ y : Mˣ, ∃ w ∈ hqAdicSub K M v α j,
      (x : (v.adicCompletion K ⊗[K] M)) = (1 ⊗ₜ[K] (y : M)) * (w : (v.adicCompletion K ⊗[K] M)) := by
  classical
  obtain ⟨B, hB, submoduleSpanInProof_52⟩ := adicCompletionIffValued (K := K) (M := M) (v := v) α hα
  choose n hn using fun τ => wBoundLocalAdic
    (Valued.v (B.repr ((x⁻¹ : (v.adicCompletion K ⊗[K] M)ˣ) : v.adicCompletion K ⊗[K] M) τ))
  obtain ⟨N, hN⟩ := Finite.exists_le n
  have levelInProof_20 : ((x⁻¹ : (v.adicCompletion K ⊗[K] M)ˣ) : v.adicCompletion K ⊗[K] M) ∈
      wpInv K M v α (-N) :=
    (submoduleSpanInProof_52 _ _).2 fun τ => (hn τ).trans (unfoldWithZeroLeLocalAdic _ _ (hN τ))
  choose a ha using fun τ => tendstoIdentity v (B.repr (x : v.adicCompletion K ⊗[K] M) τ) (j + N + c)
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : M, y₀ = ∑ τ, a τ • τ α := ⟨_, rfl⟩
  have hx : (x : v.adicCompletion K ⊗[K] M) =
      ∑ τ, B.repr (x : v.adicCompletion K ⊗[K] M) τ ⊗ₜ[K] τ α := by
    conv_lhs => rw [← B.sum_repr (x : v.adicCompletion K ⊗[K] M)]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [hB, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hy : (1 : v.adicCompletion K) ⊗ₜ[K] y₀ =
      ∑ τ, algebraMap K (v.adicCompletion K) (a τ) ⊗ₜ[K] τ α := by
    rw [hy₀, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
  have hδ : (x : v.adicCompletion K ⊗[K] M) - 1 ⊗ₜ[K] y₀ ∈ wpInv K M v α (j + N + c) := by
    rw [hy]
    nth_rewrite 1 [hx]
    rw [← Finset.sum_sub_distrib]
    refine AddSubgroup.sum_mem _ fun τ _ => ?_
    rw [← TensorProduct.sub_tmul]
    exact AddSubgroup.subset_closure ⟨_, τ, ha τ, rfl⟩
  have hm := hmul _ _ _ _ levelInProof_20 hδ
  have hidx : -N + (j + N + c) - (c : ℤ) = j := by ring
  rw [hidx] at hm
  obtain ⟨w', hw'⟩ : ∃ w' : v.adicCompletion K ⊗[K] M, w' = 1 +
      -(((x⁻¹ : (v.adicCompletion K ⊗[K] M)ˣ) : v.adicCompletion K ⊗[K] M) *
        ((x : v.adicCompletion K ⊗[K] M) - 1 ⊗ₜ[K] y₀)) := ⟨_, rfl⟩
  have hu : IsUnit w' := by
    rw [hw']
    exact isUnitInProof_28 α hα c hmul j hj _ (neg_mem hm)
  have hxw : (1 : v.adicCompletion K) ⊗ₜ[K] y₀ = (x : v.adicCompletion K ⊗[K] M) * w' := by
    rw [hw', mul_add, mul_one, mul_neg, ← mul_assoc, Units.mul_inv, one_mul]
    abel
  have hy0 : y₀ ≠ 0 := by
    intro h0
    rw [h0, TensorProduct.tmul_zero] at hxw
    have hIsUnitIdentity_6 : IsUnit (0 : v.adicCompletion K ⊗[K] M) := hxw ▸ (x.isUnit.mul hu)
    have h01Impl : (0 : v.adicCompletion K ⊗[K] M) = 1 := isUnit_zero_iff.mp hIsUnitIdentity_6
    apply B.ne_zero (1 : Gal(M/K))
    rw [← mul_one (B 1), ← h01Impl, mul_zero]
  refine ⟨Units.mk0 y₀ hy0, hu.unit⁻¹, ?_, ?_⟩
  · refine inv_mem (Subgroup.subset_closure ?_)
    show ((hu.unit : (v.adicCompletion K ⊗[K] M)ˣ) : v.adicCompletion K ⊗[K] M) - 1 ∈ wpInv K M v α j
    rw [IsUnit.unit_spec, hw', add_sub_cancel_left]
    exact neg_mem hm
  · rw [Units.val_mk0, hxw]
    exact (Units.mul_inv_cancel_right (x : v.adicCompletion K ⊗[K] M) hu.unit).symm
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/ComapEqIdeal.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
namespace GalRestrictUnderTheory
open NumberField
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
theorem comapEqIdeal_2 (σ : Gal(M/K)) (hσ : ∀ τ : Gal(M/K), τ ∈ Subgroup.zpowers σ)
    (p : Ideal (𝓞 K)) (hp : p.IsMaximal) :
    ∃ π : Equiv.Perm {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p},
      (∀ Q, (π Q).1 = Q.1.comap (galRestrict (𝓞 K) K M (𝓞 M) σ)) ∧ π ^ orderOf σ = 1 ∧
      (∀ Q Q', ∃ i : ℕ, (π ^ i) Q = Q') ∧
      Finite {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} ∧
      0 < cardIdeal K M p ∧ cardIdeal K M p ∣ orderOf σ := by
  classical
  have := hp
  set g := galRestrict (𝓞 K) K M (𝓞 M) with hg
  have hcomp : ∀ (τ₁ τ₂ : Gal(M/K)) (Q : Ideal (𝓞 M)),
      Q.comap (g (τ₁ * τ₂)) = (Q.comap (g τ₁)).comap (g τ₂) := by
    intro τ₁ τ₂ Q
    ext x
    simp [Ideal.mem_comap, map_mul, AlgEquiv.mul_apply]
  have honeImpl : ∀ Q : Ideal (𝓞 M), Q.comap (g 1) = Q := by
    intro Q
    ext x
    simp [Ideal.mem_comap, map_one, AlgEquiv.one_apply]
  have hmem : ∀ (τ : Gal(M/K)) (Q : {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p}),
      (Q.1.comap (g τ)).IsMaximal ∧ (Q.1.comap (g τ)).under (𝓞 K) = p := by
    rintro τ ⟨Q, isMaximalInProof_12, rfl⟩
    have := isMaximalInProof_12
    refine ⟨Ideal.comap_isMaximal_of_surjective _ (g τ).surjective, ?_⟩
    ext x
    simp [Ideal.under_def, Ideal.mem_comap, AlgEquiv.commutes]
  let φ : Gal(M/K) → {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} →
      {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} :=
    fun τ Q => ⟨Q.1.comap (g τ), hmem τ Q⟩
  have hValuationIdentityIdentity_13 : ∀ τ₁ τ₂ Q, φ (τ₁ * τ₂) Q = φ τ₂ (φ τ₁ Q) :=
    fun τ₁ τ₂ Q => Subtype.ext (hcomp τ₁ τ₂ Q.1)
  have hSubtypeIdentity_11 : ∀ Q, φ 1 Q = Q := fun Q => Subtype.ext (honeImpl Q.1)
  let π : Equiv.Perm {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} :=
    { toFun := φ σ
      invFun := φ σ⁻¹
      left_inv := fun Q => by rw [← hValuationIdentityIdentity_13, mul_inv_cancel, hSubtypeIdentity_11]
      right_inv := fun Q => by rw [← hValuationIdentityIdentity_13, inv_mul_cancel, hSubtypeIdentity_11] }
  have hpowImpl : ∀ (i : ℕ) Q, (π ^ i) Q = φ (σ ^ i) Q := by
    intro i
    induction i with
    | zero => intro Q; rw [pow_zero, pow_zero, hSubtypeIdentity_11]; rfl
    | succ i ih =>
      intro Q
      rw [pow_succ, Equiv.Perm.mul_apply, ih, pow_succ', hValuationIdentityIdentity_13]
      rfl
  have hn : 0 < orderOf σ := orderOf_pos σ
  have hRingHomIdentity_6 : π ^ orderOf σ = 1 := by
    refine Equiv.ext fun Q => ?_
    rw [hpowImpl, pow_orderOf_eq_one, hSubtypeIdentity_11, Equiv.Perm.one_apply]
  have htrans : ∀ Q Q' : {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p},
      ∃ i : ℕ, (π ^ i) Q = Q' := by
    intro Q Q'
    have hQ : Q.1 ∈ Ideal.primesOver p (𝓞 M) := ⟨Q.2.1.isPrime, ⟨Q.2.2.symm⟩⟩
    have hQ' : Q'.1 ∈ Ideal.primesOver p (𝓞 M) := ⟨Q'.2.1.isPrime, ⟨Q'.2.2.symm⟩⟩
    obtain ⟨τ, hτ⟩ := Ideal.exists_comap_galRestrict_eq (𝓞 K) K M (𝓞 M) hQ hQ'
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hσ τ)
    refine ⟨(j % (orderOf σ : ℤ)).toNat, Subtype.ext ?_⟩
    rw [hpowImpl]
    show Q.1.comap (g (σ ^ (j % (orderOf σ : ℤ)).toNat)) = Q'.1
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hn.ne')),
      zpow_mod_orderOf, hτ]
  obtain ⟨Q₀, hIdealExistsMaximalIdealLiesOverOf, hIdealExistsIdealOverMaximalOfIs⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 M) p
    (by
      rw [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 M))]
      exact bot_le)
  let q₀ : {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} := ⟨Q₀, hIdealExistsMaximalIdealLiesOverOf, hIdealExistsIdealOverMaximalOfIs⟩
  have hfin : Finite {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} := by
    refine Finite.of_surjective (fun i : Fin (orderOf σ) => (π ^ (i : ℕ)) q₀) ?_
    intro Q'
    obtain ⟨i, hi⟩ := htrans q₀ Q'
    refine ⟨⟨i % orderOf σ, Nat.mod_lt _ hn⟩, ?_⟩
    show (π ^ (i % orderOf σ)) q₀ = Q'
    rw [hpowImpl, pow_mod_orderOf, ← hpowImpl, hi]
  have hdvd : Nat.card {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} ∣ orderOf σ := by
    have hColMembership : MulAction.orbit (Subgroup.zpowers π) q₀ = Set.univ := by
      ext Q
      simp only [Set.mem_univ, iff_true]
      obtain ⟨i, hi⟩ := htrans q₀ Q
      exact ⟨⟨π ^ i, Subgroup.npow_mem_zpowers π i⟩, hi⟩
    have h1 := MulAction.index_stabilizer (Subgroup.zpowers π) q₀
    rw [hColMembership, Set.ncard_univ] at h1
    rw [← h1]
    refine (Subgroup.index_dvd_card _).trans ?_
    rw [Nat.card_zpowers]
    exact orderOf_dvd_of_pow_eq_one hRingHomIdentity_6
  refine ⟨π, fun Q => rfl, hRingHomIdentity_6, htrans, hfin, ?_, hdvd⟩
  have : Nonempty {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} := ⟨q₀⟩
  unfold cardIdeal
  exact Nat.card_pos (α := {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p})
end GalRestrictUnderTheory
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/KummerIndexBounds/SurjectiveEqMultiplicative.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
namespace GalRestrictUnderTheory
open NumberField
open IsDedekindDomain FractionalIdeal
private noncomputable def heightOneSpectrum_28 (M : Type) [Field M] [NumberField M] (Q : Ideal (𝓞 M))
    (hQ : Q.IsMaximal) : HeightOneSpectrum (𝓞 M) :=
  ⟨Q, hQ.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hQ (RingOfIntegers.not_isField M)⟩
private noncomputable def valuationIdentity (M : Type) [Field M] [NumberField M] (v : HeightOneSpectrum (𝓞 M))
    (z : M) : ℤ :=
  count M v (spanSingleton (nonZeroDivisors (𝓞 M)) z)
private theorem orderIdentity_2 (M : Type) [Field M] [NumberField M] (v : HeightOneSpectrum (𝓞 M))
    (z w : M) (hz : z ≠ 0) (hw : w ≠ 0) : valuationIdentity M v (z * w) = valuationIdentity M v z + valuationIdentity M v w := by
  unfold valuationIdentity
  rw [← spanSingleton_mul_spanSingleton, count_mul M v (spanSingleton_ne_zero_iff.mpr hz)
    (spanSingleton_ne_zero_iff.mpr hw)]
private theorem valuationIdentityIffExp (M : Type) [Field M] [NumberField M] (v : HeightOneSpectrum (𝓞 M)) :
    valuationIdentity M v 1 = 0 := by
  unfold valuationIdentity
  rw [spanSingleton_one, count_one]
private theorem valuationIdentityIdentity_2 (M : Type) [Field M] [NumberField M] (v : HeightOneSpectrum (𝓞 M))
    (z w : M) (hz : z ≠ 0) (hw : w ≠ 0) : valuationIdentity M v (z / w) = valuationIdentity M v z - valuationIdentity M v w := by
  have h := orderIdentity_2 M v (z / w) w (div_ne_zero hz hw) hw
  rw [div_mul_cancel₀ z hw] at h
  omega
private theorem valuationIdentityEqAsIdeal_2 (M : Type) [Field M] [NumberField M] (v : HeightOneSpectrum (𝓞 M))
    (r : 𝓞 M) (n : ℕ) (h1 : r ∈ v.asIdeal ^ n) (h2 : r ∉ v.asIdeal ^ (n + 1)) :
    valuationIdentity M v (algebraMap (𝓞 M) M r) = n := by
  have hr : r ≠ 0 := fun h => h2 (h ▸ Submodule.zero_mem _)
  have hs : Ideal.span {r} ≠ 0 := by
    rw [Ne, Submodule.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact hr
  unfold valuationIdentity
  rw [← coeIdeal_span_singleton, count_coe M v hs,
    Ideal.count_associates_factors_eq hs v.isPrime v.ne_bot,
    Ideal.count_normalizedFactors_eq (p := v.asIdeal)
      ((Ideal.span_singleton_le_iff_mem _).mpr h1)
      (by rwa [Ideal.span_singleton_le_iff_mem])]
private theorem cMemAsIdeal (M : Type) [Field M] [NumberField M] (v : HeightOneSpectrum (𝓞 M))
    (r : 𝓞 M) (hr : r ≠ 0) : ∃ n : ℕ, r ∈ v.asIdeal ^ n ∧ r ∉ v.asIdeal ^ (n + 1) := by
  classical
  have hex : ∃ n : ℕ, r ∉ v.asIdeal ^ n := by
    by_contra h
    push Not at h
    apply hr
    have hb := Ideal.iInf_pow_eq_bot_of_isDomain (I := v.asIdeal) v.isPrime.ne_top
    rw [← Ideal.mem_bot, ← hb, Ideal.mem_iInf]
    exact h
  have hn : Nat.find hex ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [h0, pow_zero, Ideal.one_eq_top] at this
    exact this Submodule.mem_top
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn
  refine ⟨m, ?_, ?_⟩
  · have := Nat.find_min hex (show m < Nat.find hex by omega)
    push Not at this
    exact this
  · rw [← Nat.succ_eq_add_one, ← hm]
    exact Nat.find_spec hex
private theorem galRestrictIffComap {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] [IsGalois K M] (σ : Gal(M/K)) (I : Ideal (𝓞 M)) (r : 𝓞 M) (k : ℕ) :
    galRestrict (𝓞 K) K M (𝓞 M) σ r ∈ I ^ k ↔
      r ∈ (I.comap (galRestrict (𝓞 K) K M (𝓞 M) σ)) ^ k := by
  set τ := galRestrict (𝓞 K) K M (𝓞 M) σ
  have e : ∀ J : Ideal (𝓞 M), J.comap τ = J.map (τ.symm : 𝓞 M →+* 𝓞 M) := by
    intro J
    exact (Ideal.map_comap_of_equiv (τ.symm : 𝓞 M ≃+* 𝓞 M)).symm
  rw [← Ideal.mem_comap, e, e, Ideal.map_pow]
private theorem valuationIdentityIdentity_138 {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] [IsGalois K M] (σ : Gal(M/K)) (v w : HeightOneSpectrum (𝓞 M))
    (hw : w.asIdeal = v.asIdeal.comap (galRestrict (𝓞 K) K M (𝓞 M) σ)) (r : 𝓞 M) (hr : r ≠ 0) :
    valuationIdentity M v (σ (algebraMap (𝓞 M) M r)) = valuationIdentity M w (algebraMap (𝓞 M) M r) := by
  obtain ⟨n, h1, h2⟩ := cMemAsIdeal M w r hr
  rw [← algebraMap_galRestrict_apply (𝓞 K) σ r, valuationIdentityEqAsIdeal_2 M w r n h1 h2]
  rw [hw, ← galRestrictIffComap] at h1 h2
  exact valuationIdentityEqAsIdeal_2 M v _ n h1 h2
private theorem yNeValuationIdentity_2 (M : Type) [Field M] [NumberField M] {ι : Type}
    [Fintype ι] [DecidableEq ι] (P : ι → HeightOneSpectrum (𝓞 M)) (hP : Function.Injective P) (i : ι) :
    ∃ y : 𝓞 M, y ≠ 0 ∧ ∀ j, valuationIdentity M (P j) (algebraMap (𝓞 M) M y) = if j = i then 1 else 0 := by
  classical
  obtain ⟨π, primrecSuccPolynomial, hAsIdealNotMem⟩ : ∃ π, π ∈ (P i).asIdeal ∧ π ∉ (P i).asIdeal ^ 2 := by
    have := Ideal.pow_lt_self (P i).asIdeal (P i).ne_bot (P i).isPrime.ne_top 2 le_rfl
    obtain ⟨π, h1, h2⟩ := SetLike.exists_of_lt this
    exact ⟨π, h1, h2⟩
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := Finset.univ)
    (fun j => (P j).asIdeal) (fun j => if j = i then 2 else 1)
    (fun j _ => Ideal.prime_of_isPrime (P j).ne_bot (P j).isPrime)
    (fun j _ k _ hjk h => hjk (hP (HeightOneSpectrum.ext h)))
    (fun j => if j.1 = i then π else 1)
  have hyi := hy i (Finset.mem_univ i)
  simp only [ite_true] at hyi
  have hy2 : y ∉ (P i).asIdeal ^ 2 := by
    intro h
    apply hAsIdealNotMem
    have := Ideal.sub_mem _ h hyi
    simpa using this
  have hy0 : y ≠ 0 := fun h => hy2 (h ▸ Submodule.zero_mem _)
  refine ⟨y, hy0, fun j => ?_⟩
  by_cases hj : j = i
  · subst hj
    simp only [ite_true]
    have hy1 : y ∈ (P j).asIdeal ^ 1 := by
      rw [pow_one]
      have h' := Ideal.pow_le_self (two_ne_zero) hyi
      have := Ideal.add_mem _ h' primrecSuccPolynomial
      simpa using this
    exact_mod_cast valuationIdentityEqAsIdeal_2 M (P j) y 1 hy1 hy2
  · have hyjImpl := hy j (Finset.mem_univ j)
    simp only [hj, ite_false, pow_one] at hyjImpl
    simp only [hj, ite_false]
    have hynImpl : y ∉ (P j).asIdeal ^ (0 + 1) := by
      intro h
      rw [zero_add, pow_one] at h
      have := Ideal.sub_mem _ h hyjImpl
      simp only [sub_sub_cancel] at this
      exact (P j).isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr this)
    have := valuationIdentityEqAsIdeal_2 M (P j) y 0 (by simp) hynImpl
    exact_mod_cast this
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
theorem surjectiveEqMultiplicative (σ : Gal(M/K)) (p : Ideal (𝓞 K)) (hp : p.IsMaximal)
    (π : Equiv.Perm {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p})
    (hπ : ∀ Q, (π Q).1 = Q.1.comap (galRestrict (𝓞 K) K M (𝓞 M) σ)) :
    ∃ φ : Mˣ →* Multiplicative ({Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} → ℤ),
      Function.Surjective φ ∧
      (∀ x : Mˣ, φ x = 1 ↔ ∀ Q : {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p},
        x ∈ hqGrp_20 M Q.1 0) ∧
      ∀ x : Mˣ, φ (Units.map (σ : M →* M) x) =
        Multiplicative.ofAdd (Multiplicative.toAdd (φ x) ∘ π) := by
  classical
  let h : {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} → HeightOneSpectrum (𝓞 M) :=
    fun Q => heightOneSpectrum_28 M Q.1 Q.2.1
  have hinj : Function.Injective h := fun Q Q' e =>
    Subtype.ext (congrArg HeightOneSpectrum.asIdeal e)
  have hInjectiveEqIsFractionRing_3 : Function.Injective (algebraMap (𝓞 M) M) := IsFractionRing.injective (𝓞 M) M
  let φ : Mˣ →* Multiplicative ({Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} → ℤ) :=
    { toFun := fun x => Multiplicative.ofAdd (fun Q => valuationIdentity M (h Q) (x : M))
      map_one' := by
        apply Multiplicative.toAdd.injective
        funext Q
        simp only [toAdd_ofAdd, toAdd_one, Units.val_one, valuationIdentityIffExp, Pi.zero_apply]
      map_mul' := fun x y => by
        apply Multiplicative.toAdd.injective
        funext Q
        simp only [toAdd_ofAdd, toAdd_mul, Pi.add_apply, Units.val_mul]
        exact orderIdentity_2 M _ _ _ x.ne_zero y.ne_zero }
  have hφ : ∀ x Q, Multiplicative.toAdd (φ x) Q = valuationIdentity M (h Q) (x : M) := fun _ _ => rfl
  have hp0 : Ideal.map (algebraMap (𝓞 K) (𝓞 M)) p ≠ 0 := by
    have hpb : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)
    rw [Ne, Submodule.zero_eq_bot]
    exact Ideal.map_ne_bot_of_ne_bot hpb
  have hfin : Finite {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} := by
    have := (Ideal.finite_factors hp0).to_subtype
    refine Finite.of_injective
      (β := {v : HeightOneSpectrum (𝓞 M) | v.asIdeal ∣ Ideal.map (algebraMap (𝓞 K) (𝓞 M)) p})
      (fun Q => ⟨h Q, ?_⟩) ?_
    · show Q.1 ∣ _
      rw [Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap]
      exact Q.2.2.ge
    · intro Q Q' e
      exact hinj (congrArg Subtype.val e)
  let _ := Fintype.ofFinite {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p}
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro f
    choose y hy0 hy using fun Q => yNeValuationIdentity_2 M h hinj Q
    let u : {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} → Mˣ := fun Q =>
      Units.mk0 (algebraMap (𝓞 M) M (y Q)) ((map_ne_zero_iff _ hInjectiveEqIsFractionRing_3).mpr (hy0 Q))
    have hu : ∀ Q, φ (u Q) = Multiplicative.ofAdd (Pi.single Q 1) := by
      intro Q
      apply Multiplicative.toAdd.injective
      funext Q'
      rw [hφ, toAdd_ofAdd, Pi.single_apply]
      exact hy Q Q'
    refine ⟨∏ Q, u Q ^ (Multiplicative.toAdd f Q), ?_⟩
    rw [map_prod]
    simp only [map_zpow, hu, ← ofAdd_zsmul, ← ofAdd_sum]
    apply Multiplicative.toAdd.injective
    funext Q'
    simp [Finset.sum_apply, Pi.single_apply]
  · intro x
    have e1 : φ x = 1 ↔ ∀ Q, valuationIdentity M (h Q) (x : M) = 0 := by
      rw [← funext_iff (g := fun _ => (0 : ℤ))]
      constructor
      · intro e
        funext Q
        rw [← hφ, e]
        rfl
      · intro e
        apply Multiplicative.toAdd.injective
        funext Q
        rw [hφ]
        exact congrFun e Q
    rw [e1]
    exact forall_congr' fun Q => (HQField.subgroupIffFractionalIdeal (h Q) x).symm
  · intro x
    apply Multiplicative.toAdd.injective
    funext Q
    rw [toAdd_ofAdd, Function.comp_apply, hφ, hφ]
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 M) (x : M)
    have hb0Impl : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hb' : algebraMap (𝓞 M) M b ≠ 0 := (map_ne_zero_iff _ hInjectiveEqIsFractionRing_3).mpr hb0Impl
    have ha' : algebraMap (𝓞 M) M a ≠ 0 := by
      intro e
      rw [e, zero_div] at hab
      exact x.ne_zero hab.symm
    have ha0 : a ≠ 0 := fun e => ha' (by rw [e, map_zero])
    have hσ : ((Units.map (σ : M →* M) x : Mˣ) : M) = σ (algebraMap (𝓞 M) M a) / σ (algebraMap (𝓞 M) M b) := by
      change σ (x : M) = _
      rw [← hab, map_div₀]
    rw [hσ, ← hab, valuationIdentityIdentity_2 M _ _ _ ((map_ne_zero σ).mpr ha') ((map_ne_zero σ).mpr hb'),
      valuationIdentityIdentity_2 M _ _ _ ha' hb', valuationIdentityIdentity_138 σ (h Q) (h (π Q)) (hπ Q) a ha0,
      valuationIdentityIdentity_138 σ (h Q) (h (π Q)) (hπ Q) b hb0Impl]
end GalRestrictUnderTheory
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/KummerIndexBounds/IdealEqSubgroupOf.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
namespace GalRestrictUnderTheory
open NumberField
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
private lemma isUnitIdeal_4 (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) (y : 𝓞 M) (hy : y ∉ Q) :
    IsUnit (Ideal.Quotient.mk (Q ^ k) y) := by
  have hlt : Q < Q ⊔ Ideal.span {y} :=
    lt_of_le_of_ne le_sup_left (fun h => hy (h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self y)))
  have h1 : Q ⊔ Ideal.span {y} = ⊤ := hQ.out.2 _ hlt
  have h2 : IsCoprime Q (Ideal.span {y}) := Ideal.isCoprime_iff_sup_eq.mpr h1
  have h3 : Q ^ k ⊔ Ideal.span {y} = ⊤ := Ideal.isCoprime_iff_sup_eq.mp (h2.pow_left)
  have h4 : (1 : 𝓞 M) ∈ Q ^ k ⊔ Ideal.span {y} := h3 ▸ Submodule.mem_top
  obtain ⟨a, ha, z, hz, hHouseEqBy⟩ := Submodule.mem_sup.mp h4
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  have h0 : Ideal.Quotient.mk (Q ^ k) a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
  have h5 : Ideal.Quotient.mk (Q ^ k) (a + c * y) = 1 := by rw [hHouseEqBy, map_one]
  rw [map_add, h0, zero_add, map_mul, mul_comm] at h5
  exact isUnit_iff_exists_inv.mpr ⟨_, h5⟩
private noncomputable def detNeAlgebraMap (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) (y : 𝓞 M) (hy : y ∉ Q) :
    (𝓞 M ⧸ Q ^ k)ˣ :=
  (isUnitIdeal_4 Q hQ k y hy).unit
private lemma powEqIdeal_3 (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) (y : 𝓞 M) (hy : y ∉ Q) :
    ((detNeAlgebraMap Q hQ k y hy : (𝓞 M ⧸ Q ^ k)ˣ) : 𝓞 M ⧸ Q ^ k) = Ideal.Quotient.mk (Q ^ k) y :=
  IsUnit.unit_spec _
private lemma idealBound_2 (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (a : Mˣ) (ha : a ∈ hqGrp_20 M Q 0) :
    ∃ idealQuotient : 𝓞 M × 𝓞 M, idealQuotient.1 ∉ Q ∧ idealQuotient.2 ∉ Q ∧ (a : M) * (idealQuotient.2 : M) = (idealQuotient.1 : M) := by
  have := hQ.isPrime
  obtain ⟨x, y, hx, hy, h, -⟩ := (powIff (K := M) Q 0 a).mp ha
  exact ⟨(x, y), hx, hy, h⟩
private noncomputable def injectiveGt (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) (a : Mˣ)
    (ha : a ∈ hqGrp_20 M Q 0) : (𝓞 M ⧸ Q ^ k)ˣ :=
  detNeAlgebraMap Q hQ k (Classical.choose (idealBound_2 Q hQ a ha)).1
      (Classical.choose_spec (idealBound_2 Q hQ a ha)).1 /
    detNeAlgebraMap Q hQ k (Classical.choose (idealBound_2 Q hQ a ha)).2
      (Classical.choose_spec (idealBound_2 Q hQ a ha)).2.1
private lemma injectiveGtIdentity (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) (a : Mˣ)
    (ha : a ∈ hqGrp_20 M Q 0) (x y : 𝓞 M) (hx : x ∉ Q) (hy : y ∉ Q) (h : (a : M) * (y : M) = x) :
    injectiveGt Q hQ k a ha = detNeAlgebraMap Q hQ k x hx / detNeAlgebraMap Q hQ k y hy := by
  unfold injectiveGt
  obtain ⟨hx0, hy0, h0⟩ := Classical.choose_spec (idealBound_2 Q hQ a ha)
  set x0 := (Classical.choose (idealBound_2 Q hQ a ha)).1
  set y0Impl := (Classical.choose (idealBound_2 Q hQ a ha)).2
  rw [div_eq_div_iff_mul_eq_mul]
  apply Units.ext
  simp only [Units.val_mul, powEqIdeal_3, ← map_mul]
  congr 1
  apply RingOfIntegers.coe_injective
  simp only [map_mul]
  change (x0 : M) * (y : M) = (x : M) * (y0Impl : M)
  rw [← h0, ← h]
  ring
private noncomputable def toFunInjectiveGt (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) :
    hqGrp_20 M Q 0 →* (𝓞 M ⧸ Q ^ k)ˣ where
  toFun a := injectiveGt Q hQ k a.1 a.2
  map_one' := by
    have h1 : (1 : 𝓞 M) ∉ Q := fun h => hQ.ne_top ((Ideal.eq_top_iff_one Q).mpr h)
    rw [injectiveGtIdentity Q hQ k _ _ 1 1 h1 h1 (by simp), div_self']
  map_mul' a b := by
    obtain ⟨⟨x, y⟩, hx, hy, h⟩ := idealBound_2 Q hQ a.1 a.2
    obtain ⟨⟨x', y'⟩, hx', hy', h'⟩ := idealBound_2 Q hQ b.1 b.2
    have := hQ.isPrime
    have hxx : x * x' ∉ Q := fun hm => (Ideal.IsPrime.mem_or_mem ‹_› hm).elim hx hx'
    have hyyImpl : y * y' ∉ Q := fun hm => (Ideal.IsPrime.mem_or_mem ‹_› hm).elim hy hy'
    have hab : ((a * b : hqGrp_20 M Q 0) : Mˣ).1 * ((y * y' : 𝓞 M) : M) = ((x * x' : 𝓞 M) : M) := by
      simp only [Subgroup.coe_mul, Units.val_mul, map_mul]
      change (a : Mˣ).1 * (b : Mˣ).1 * ((y : M) * (y' : M)) = (x : M) * (x' : M)
      rw [← h, ← h']
      ring
    show injectiveGt Q hQ k (a * b).1 (a * b).2 = injectiveGt Q hQ k a.1 a.2 * injectiveGt Q hQ k b.1 b.2
    rw [injectiveGtIdentity Q hQ k _ _ (x * x') (y * y') hxx hyyImpl hab, injectiveGtIdentity Q hQ k _ _ x y hx hy h,
      injectiveGtIdentity Q hQ k _ _ x' y' hx' hy' h', div_mul_div_comm]
    congr 1 <;> apply Units.ext <;> simp [powEqIdeal_3]
private lemma kerEqSubgroupOf (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) :
    (toFunInjectiveGt Q hQ k).ker = (hqGrp_20 M Q k).subgroupOf (hqGrp_20 M Q 0) := by
  have := hQ.isPrime
  ext a
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  change injectiveGt Q hQ k a.1 a.2 = 1 ↔ _
  constructor
  · intro h1
    obtain ⟨⟨x, y⟩, hx, hy, h⟩ := idealBound_2 Q hQ a.1 a.2
    rw [injectiveGtIdentity Q hQ k _ _ x y hx hy h, div_eq_one] at h1
    have h2 := congrArg Units.val h1
    rw [powEqIdeal_3, powEqIdeal_3, Ideal.Quotient.eq] at h2
    exact (powIff (K := M) Q k a.1).mpr ⟨x, y, hx, hy, h, h2⟩
  · intro h1
    obtain ⟨x, y, hx, hy, h, hxy⟩ := (powIff (K := M) Q k a.1).mp h1
    rw [injectiveGtIdentity Q hQ k _ _ x y hx hy h, div_eq_one]
    apply Units.ext
    rw [powEqIdeal_3, powEqIdeal_3, Ideal.Quotient.eq]
    exact hxy
private lemma relIndexNeZero_3 (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) :
    (hqGrp_20 M Q k).relIndex (hqGrp_20 M Q 0) ≠ 0 := by
  have hbot : Q ≠ ⊥ := (Ideal.bot_lt_of_maximal Q (RingOfIntegers.not_isField M)).ne'
  have : Finite (𝓞 M ⧸ Q ^ k) := Ideal.finiteQuotientOfFreeOfNeBot _ (pow_ne_zero k hbot)
  rw [Subgroup.relIndex, ← kerEqSubgroupOf Q hQ k]
  exact Subgroup.FiniteIndex.index_ne_zero
theorem idealEqSubgroupOf (p : Ideal (𝓞 K)) (hp : p.IsMaximal) (k : ℕ) :
    ((⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) = p), hqGrp_20 M Q k).subgroupOf
      (⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) = p), hqGrp_20 M Q 0)).FiniteIndex := by
  have := hp.isPrime
  have hfin : Finite {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} := by
    have hf := IsDedekindDomain.primesOver_finite p (𝓞 M)
    refine Finite.of_injective (β := p.primesOver (𝓞 M))
      (fun Q => ⟨Q.1, Q.2.1.isPrime, ⟨Q.2.2.symm⟩⟩) ?_
    · intro a b hab
      apply Subtype.ext
      have h := congrArg Subtype.val hab
      exact h
  constructor
  rw [← Subgroup.relIndex, iInf_subtype', iInf_subtype']
  refine Subgroup.relIndex_iInf_ne_zero (fun Q => ?_)
  exact mt (Subgroup.relIndex_eq_zero_of_le_right (iInf_le _ Q)) (relIndexNeZero_3 Q.1 Q.2.1 k)
end GalRestrictUnderTheory
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/QuotientGroupEqOrderOf.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
open scoped TensorProduct
open NumberField NumberField.InfinitePlace
open DeductionImpl.ArtinReciprocity.HQEnd
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
private lemma deductionEqPow {B : Type*} [AddCommGroup B] (ψ : AddMonoid.End B)
    (H : AddSubgroup B) (h : ∀ x ∈ H, ψ x ∈ H) (n : ℕ) (a : H) :
    (((DeductionImpl.ArtinReciprocity.NormIndex.HQField.hqEnd_4 ψ H h) ^ n) a : B) = (ψ ^ n) a := by
  induction n generalizing a with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, pow_succ]
    show (((DeductionImpl.ArtinReciprocity.NormIndex.HQField.hqEnd_4 ψ H h) ^ m)
      (DeductionImpl.ArtinReciprocity.NormIndex.HQField.hqEnd_4 ψ H h a) : B) = (ψ ^ m) (ψ a)
    rw [ih]
    rfl
private theorem finiteKernelRatio {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (β : AddMonoid.End B) (γ : AddMonoid.End C) (n : ℕ) (g : B →+ C)
    (hg : Function.Surjective g) (hf : Finite g.ker) (h : ∀ b, g (β b) = γ (g b))
    (hb : β ^ n = 1) (hc : γ ^ n = 1) (hγ : hqField γ n) :
    hqField β n ∧ hqCardSub β n = hqCardSub γ n := by
  have stable : ∀ b ∈ g.ker, β b ∈ g.ker := by
    intro b ha
    rw [AddMonoidHom.mem_ker] at ha ⊢
    rw [h, ha, map_zero]
  let α := HQField.hqEnd_4 β g.ker stable
  have hα : α ^ n = 1 := by
    refine AddMonoidHom.ext fun a => Subtype.ext ?_
    have e := deductionEqPow β g.ker stable n a
    rw [hb] at e
    exact e
  have ex : Function.Exact g.ker.subtype g := by
    intro y
    constructor
    · intro hy
      exact ⟨⟨y, hy⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact a.2
  have t := oneIdentity_73 α n hα
  have u := (mulIdentity_185 α β γ n g.ker.subtype g Subtype.val_injective hg ex
    (fun _ => rfl) h hα hb hc).1 t.1 hγ
  exact ⟨u.1, u.2.trans (by rw [t.2, one_mul])⟩

theorem quotientGroupEqOrderOf (σ : Gal(M/K)) (hσ : ∀ τ : Gal(M/K), τ ∈ Subgroup.zpowers σ)
    (p : Ideal (𝓞 K)) (hp : p.IsMaximal) (W : Subgroup Mˣ)
    (etaleCoordinatesAeval : ∀ w ∈ W, Units.map (σ : M →* M) w ∈ W)
    (hPolynomialGtAlgebraMap : ∀ Q : Ideal (𝓞 M), Q.IsMaximal → Q.under (𝓞 K) = p → W ≤ hqGrp_20 M Q 0)
    (hSubmoduleEqValuationSubring : ∃ k : ℕ,
      (⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) = p), hqGrp_20 M Q k) ≤ W) :
    hqField (A := Additive (Mˣ ⧸ W)) (hqEnd_5 (QuotientGroup.map W W (Units.map (σ : M →* M)) fun w hw => etaleCoordinatesAeval w hw))
        (orderOf σ) ∧
      hqCardSub (A := Additive (Mˣ ⧸ W)) (hqEnd_5 (QuotientGroup.map W W (Units.map (σ : M →* M)) fun w hw => etaleCoordinatesAeval w hw))
        (orderOf σ) = ((orderOf σ / cardIdeal K M p : ℕ) : ℚ) := by
  obtain ⟨π, hπ, hRingHomIdentity_6, htrImpl, hfin, hGPos, hHrest_2⟩ := GalRestrictUnderTheory.comapEqIdeal_2 σ hσ p hp
  obtain ⟨φ, hasCompactSupportInProof_6, hCommRingCatIdentity, hContinuousOnGt_2⟩ := GalRestrictUnderTheory.surjectiveEqMultiplicative σ p hp π hπ
  obtain ⟨k, hk⟩ := hSubmoduleEqValuationSubring
  set n := orderOf σ with denInProof_13
  have hn : 0 < n := orderOf_pos σ
  set hMap_310 : Mˣ ⧸ W →* Mˣ ⧸ W := QuotientGroup.map W W (Units.map (σ : M →* M)) fun w hw => etaleCoordinatesAeval w hw
    with hIdealIdentity_15
  have hKerEqBy : W ≤ φ.ker := by
    intro w hw
    rw [MonoidHom.mem_ker, hCommRingCatIdentity]
    intro Q
    exact hPolynomialGtAlgebraMap Q.1 Q.2.1 Q.2.2 hw
  set L : Mˣ ⧸ W →* Multiplicative ({Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} → ℤ) :=
    QuotientGroup.lift W φ hKerEqBy with hL
  let gBImpl : Additive (Mˣ ⧸ W) →+ ({Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} → ℤ) :=
    { toFun := fun x => Multiplicative.toAdd (L (Additive.toMul x))
      map_zero' := by simp
      map_add' := fun x y => by simp }
  have hgB : ∀ x : Mˣ, gBImpl (Additive.ofMul (QuotientGroup.mk x : Mˣ ⧸ W)) = Multiplicative.toAdd (φ x) := by
    intro x
    rfl
  have hPowLeMul_2 : ∀ x : Mˣ, hqEnd_5 (G := Mˣ ⧸ W) hMap_310 (Additive.ofMul (QuotientGroup.mk x : Mˣ ⧸ W)) =
      Additive.ofMul (QuotientGroup.mk (Units.map (σ : M →* M) x) : Mˣ ⧸ W) := fun x => rfl
  have hiterImpl : ∀ (m : ℕ) (x : Mˣ), ((hqEnd_5 (G := Mˣ ⧸ W) hMap_310) ^ m) (Additive.ofMul (QuotientGroup.mk x : Mˣ ⧸ W)) =
      Additive.ofMul (QuotientGroup.mk (Units.map (((σ ^ m : Gal(M/K)) : M →* M)) x) : Mˣ ⧸ W) := by
    intro m
    induction m with
    | zero =>
      intro x
      have : Units.map (((σ ^ 0 : Gal(M/K)) : M →* M)) x = x := by
        ext
        simp
      rw [this]
      rfl
    | succ m ih =>
      intro x
      rw [pow_succ]
      show ((hqEnd_5 (G := Mˣ ⧸ W) hMap_310) ^ m) (hqEnd_5 (G := Mˣ ⧸ W) hMap_310 (Additive.ofMul (QuotientGroup.mk x : Mˣ ⧸ W))) = _
      rw [hPowLeMul_2, ih]
      congr 2
  have hB : (hqEnd_5 (G := Mˣ ⧸ W) hMap_310) ^ n = 1 := by
    ext b
    induction b using QuotientGroup.induction_on with
    | H x =>
      show ((hqEnd_5 (G := Mˣ ⧸ W) hMap_310) ^ n) (Additive.ofMul (QuotientGroup.mk x : Mˣ ⧸ W)) = Additive.ofMul (QuotientGroup.mk x : Mˣ ⧸ W)
      rw [hiterImpl]
      congr 2
      ext
      simp [denInProof_13, pow_orderOf_eq_one]
  have finiteIndexInProof_21 : ∀ b, gBImpl (hqEnd_5 (G := Mˣ ⧸ W) hMap_310 b) = DeductionImpl.ArtinReciprocity.NormIndex.HQField.hqEnd_2 π (gBImpl b) := by
    intro b
    induction b using QuotientGroup.induction_on with
    | H x =>
      show gBImpl (hqEnd_5 (G := Mˣ ⧸ W) hMap_310 (Additive.ofMul (QuotientGroup.mk x : Mˣ ⧸ W))) =
        DeductionImpl.ArtinReciprocity.NormIndex.HQField.hqEnd_2 π (gBImpl (Additive.ofMul (QuotientGroup.mk x : Mˣ ⧸ W)))
      rw [hPowLeMul_2, hgB, hgB, hContinuousOnGt_2]
      rfl
  set A : AddSubgroup (Additive (Mˣ ⧸ W)) := gBImpl.ker with toFinsetInProof_2
  have hSupportEqSubset : Finite A := by
    have := GalRestrictUnderTheory.idealEqSubgroupOf (K := K) (M := M) p hp k
    let U := ⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) = p), hqGrp_20 M Q 0
    let V := ⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) = p), hqGrp_20 M Q k
    let castAddEqEval : U →* Mˣ ⧸ W := (QuotientGroup.mk' W).comp U.subtype
    have hV : V.subgroupOf U ≤ castAddEqEval.ker := by
      intro u hu
      rw [Subgroup.mem_subgroupOf] at hu
      rw [MonoidHom.mem_ker]
      exact (QuotientGroup.eq_one_iff _).mpr (hk hu)
    let natAddIdentity := QuotientGroup.lift (V.subgroupOf U) castAddEqEval hV
    have hrange : (Additive.ofMul '' Set.range natAddIdentity).Finite := (Set.finite_range natAddIdentity).image _
    have hsub : (A : Set (Additive (Mˣ ⧸ W))) ⊆ Additive.ofMul '' Set.range natAddIdentity := by
      intro a ha
      induction a using QuotientGroup.induction_on with
      | H x =>
        have h0 : gBImpl (Additive.ofMul (QuotientGroup.mk x : Mˣ ⧸ W)) = 0 := AddMonoidHom.mem_ker.mp ha
        rw [hgB] at h0
        have h1 : φ x = 1 := h0
        have hx : x ∈ U := by
          rw [Subgroup.mem_iInf]
          intro Q
          rw [Subgroup.mem_iInf]
          intro hQ
          exact (hCommRingCatIdentity x).mp h1 ⟨Q, hQ⟩
        exact ⟨QuotientGroup.mk x, ⟨QuotientGroup.mk ⟨x, hx⟩, rfl⟩, rfl⟩
    exact (hrange.subset hsub).to_subtype
  have := hSupportEqSubset
  have := hfin
  have hNeInProof : Nonempty {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} :=
    (Nat.card_pos_iff.mp hGPos).1
  have permInProof_11 := DeductionImpl.ArtinReciprocity.NormIndex.HQField.powEqCard_4 π n hn hRingHomIdentity_6 (fun _ => ())
    (fun _ => rfl) (fun _ => ⟨hNeInProof.some, rfl⟩) (fun x y _ => htrImpl x y)
  have hgsurj : Function.Surjective gBImpl := by
    intro v
    obtain ⟨x, hx⟩ := hasCompactSupportInProof_6 (Multiplicative.ofAdd v)
    exact ⟨Additive.ofMul (QuotientGroup.mk x : Mˣ ⧸ W), by rw [hgB, hx]; rfl⟩
  have hex := finiteKernelRatio (B := Additive (Mˣ ⧸ W))
    (C := {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} → ℤ)
    (hqEnd_5 (G := Mˣ ⧸ W) hMap_310) (HQField.hqEnd_2 π) n gBImpl
    hgsurj hSupportEqSubset finiteIndexInProof_21 hB permInProof_11.1 permInProof_11.2.1
  refine ⟨hex.1, hex.2.trans ?_⟩
  rw [permInProof_11.2.2, Fintype.prod_unique]
  have hc : Nat.card {x : {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} //
      (fun _ => ()) x = (default : Unit)} = cardIdeal K M p :=
    Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => rfl))
  rw [hc, Nat.cast_div hHrest_2 (by exact_mod_cast hGPos.ne')]
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/HerbrandQuotients/AdicCompletionEqOrderOf.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
open scoped TensorProduct
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
open DeductionImpl.ArtinReciprocity.HQEnd
private theorem linearIndependentGtIsIntegral (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] [IsGalois K M] :
    ∃ α : M, LinearIndependent K (fun τ : Gal(M/K) => τ α) ∧ IsIntegral ℤ α := by
  set α₀ := IsGalois.normalBasis K M 1 with hα₀
  have hli : LinearIndependent K (fun τ : Gal(M/K) => τ α₀) := by
    have := (IsGalois.normalBasis K M).linearIndependent
    convert this using 1
    funext τ
    exact (IsGalois.normalBasis_apply τ).symm
  obtain ⟨d, hd, hint⟩ := IsAlgebraic.exists_integral_multiple
    (IsFractionRing.isAlgebraic_iff ℤ ℚ M |>.mpr (.of_finite ℚ α₀))
  refine ⟨d • α₀, ?_, hint⟩
  have hFinrankLeFactorial : (d : K) ≠ 0 := by exact_mod_cast hd
  have := hli.units_smul (fun _ => Units.mk0 (d : K) hFinrankLeFactorial)
  convert this using 1
  funext τ
  rw [map_zsmul]
  show d • τ α₀ = (Units.mk0 (d : K) hFinrankLeFactorial) • τ α₀
  rw [Units.smul_def, Units.val_mk0, Int.cast_smul_eq_zsmul]
private theorem powEqAdditive {G : Type*} [CommGroup G] (φ : G →* G) (i : ℕ)
    (x : Additive G) : (hqEnd_5 φ ^ i) x = Additive.ofMul (φ^[i] x.toMul) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ]
    show (hqEnd_5 φ ^ i) (hqEnd_5 φ x) = _
    rw [ih, Function.iterate_succ_apply]
    rfl
private theorem additiveIdentity {G : Type*} [CommGroup G] (φ : G →* G) (n : ℕ)
    (x : Additive G) :
    hqEnd (hqEnd_5 φ) n x = Additive.ofMul (∏ i ∈ Finset.range n, φ^[i] x.toMul) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.prod_range_succ, ofMul_mul, ← ih, ← powEqAdditive]
    simp only [hqEnd, Finset.sum_range_succ]
    rfl
private theorem powEqOne_37 {G : Type*} [CommGroup G] (φ : G →* G) (n : ℕ)
    (h : ∀ x, φ^[n] x = x) : hqEnd_5 φ ^ n = 1 := by
  refine AddMonoidHom.ext fun x => ?_
  exact (powEqAdditive φ n x).trans (by rw [h]; rfl)
private noncomputable def mulIdentity_44 {G : Type*} [CommGroup G] (φ : G →* G) (W : Subgroup G)
    (h : ∀ u ∈ W, φ u ∈ W) : W →* W :=
  (φ.comp W.subtype).codRestrict W fun x => h x x.2
private theorem mulIdentityEqPow {G : Type*} [CommGroup G] (φ : G →* G) (W : Subgroup G)
    (h : ∀ u ∈ W, φ u ∈ W) (i : ℕ) (x : W) : ((mulIdentity_44 φ W h)^[i] x : G) = φ^[i] x := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    rfl
private theorem mulIdentityEqOne {G : Type*} [CommGroup G] (φ : G →* G) (W : Subgroup G)
    (h : ∀ u ∈ W, φ u ∈ W) (n : ℕ)
    (h0 : ∀ u ∈ W, φ u = u → ∃ w ∈ W, ∏ i ∈ Finset.range n, φ^[i] w = u)
    (h1 : ∀ u ∈ W, ∏ i ∈ Finset.range n, φ^[i] u = 1 → ∃ w ∈ W, u * φ w = w) :
    hqField (hqEnd_5 (mulIdentity_44 φ W h)) n ∧ hqCardSub (hqEnd_5 (mulIdentity_44 φ W h)) n = 1 := by
  have hs0 : Subsingleton (submoduleField (hqEnd_5 (mulIdentity_44 φ W h)) n) := by
    suffices hz : ∀ a : submoduleField (hqEnd_5 (mulIdentity_44 φ W h)) n, a = 0 from
      ⟨fun a b => by rw [hz a, hz b]⟩
    intro a
    induction a using QuotientAddGroup.induction_on with
    | H x =>
      apply (QuotientAddGroup.eq_zero_iff x).mpr
      show (x : Additive W) ∈ AddMonoidHom.range (hqEnd (hqEnd_5 (mulIdentity_44 φ W h)) n)
      have hx : (1 - hqEnd_5 (mulIdentity_44 φ W h)) (x : Additive W) = 0 := x.2
      set u : W := Additive.toMul (x : Additive W) with hu
      have hxu : (x : Additive W) = Additive.ofMul u := rfl
      have hfix : mulIdentity_44 φ W h u = u := by
        have h2 : u / mulIdentity_44 φ W h u = 1 := congrArg Additive.toMul hx
        exact (div_eq_one.mp h2).symm
      have hCastToBlocks : φ (u : G) = u := congrArg Subtype.val hfix
      obtain ⟨w, hw, hwu⟩ := h0 u u.2 hCastToBlocks
      refine ⟨Additive.ofMul ⟨w, hw⟩, ?_⟩
      refine (additiveIdentity _ n _).trans ?_
      rw [hxu]
      congr 1
      apply Subtype.ext
      rw [SubmonoidClass.coe_finsetProd]
      simp_rw [mulIdentityEqPow]
      exact hwu
  have hs1 : Subsingleton (kerObj (hqEnd_5 (mulIdentity_44 φ W h)) n) := by
    suffices hz : ∀ a : kerObj (hqEnd_5 (mulIdentity_44 φ W h)) n, a = 0 from
      ⟨fun a b => by rw [hz a, hz b]⟩
    intro a
    induction a using QuotientAddGroup.induction_on with
    | H x =>
      apply (QuotientAddGroup.eq_zero_iff x).mpr
      show (x : Additive W) ∈ AddMonoidHom.range (1 - hqEnd_5 (mulIdentity_44 φ W h))
      have hx : hqEnd (hqEnd_5 (mulIdentity_44 φ W h)) n (x : Additive W) = 0 := x.2
      set u : W := Additive.toMul (x : Additive W) with hu
      have hxu : (x : Additive W) = Additive.ofMul u := rfl
      rw [show hqEnd (hqEnd_5 (mulIdentity_44 φ W h)) n (x : Additive W) = _ from additiveIdentity _ n _] at hx
      have h2 : ∏ i ∈ Finset.range n, (mulIdentity_44 φ W h)^[i] u = 1 := congrArg Additive.toMul hx
      have h3 : ∏ i ∈ Finset.range n, φ^[i] (u : G) = 1 := by
        have := congrArg Subtype.val h2
        rw [SubmonoidClass.coe_finsetProd] at this
        simp_rw [mulIdentityEqPow] at this
        exact this
      obtain ⟨w, hw, hwu⟩ := h1 u u.2 h3
      refine ⟨Additive.ofMul ⟨w, hw⟩, ?_⟩
      rw [hxu]
      show Additive.ofMul (⟨w, hw⟩ / mulIdentity_44 φ W h ⟨w, hw⟩ : W) = Additive.ofMul u
      congr 1
      apply Subtype.ext
      show w / φ w = u
      rw [div_eq_iff_eq_mul]
      exact hwu.symm
  refine ⟨⟨inferInstance, inferInstance⟩, ?_⟩
  rw [hqCardSub, Nat.card_of_subsingleton (0 : submoduleField (hqEnd_5 (mulIdentity_44 φ W h)) n),
    Nat.card_of_subsingleton (0 : kerObj (hqEnd_5 (mulIdentity_44 φ W h)) n)]
  norm_num
private theorem mulIdentityIdentity_8 {G : Type*} [CommGroup G] (φ : G →* G) (W : Subgroup G)
    (hW : ∀ u ∈ W, φ u ∈ W) (n : ℕ) (hφ : ∀ u, φ^[n] u = u) :
    hqField (hqEnd_5 (mulIdentity_44 φ W hW)) n →
      hqField (hqEnd_5 (QuotientGroup.map W W φ fun u hu => hW u hu)) n →
        hqField (hqEnd_5 φ) n ∧ hqCardSub (hqEnd_5 φ) n =
          hqCardSub (hqEnd_5 (mulIdentity_44 φ W hW)) n *
            hqCardSub (hqEnd_5 (QuotientGroup.map W W φ fun u hu => hW u hu)) n := by
  have hA : hqEnd_5 (mulIdentity_44 φ W hW) ^ n = 1 :=
    powEqOne_37 _ n fun x => Subtype.ext ((mulIdentityEqPow φ W hW n x).trans (hφ x))
  have hB : hqEnd_5 φ ^ n = 1 := powEqOne_37 φ n hφ
  have hitImpl : ∀ (i : ℕ) (u : G), (QuotientGroup.map W W φ fun u hu => hW u hu)^[i]
      (QuotientGroup.mk u : G ⧸ W) = QuotientGroup.mk (φ^[i] u) := by
    intro i
    induction i with
    | zero => intro u; rfl
    | succ i ih =>
      intro u
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
      rfl
  have hC : hqEnd_5 (QuotientGroup.map W W φ fun u hu => hW u hu) ^ n = 1 := by
    refine powEqOne_37 _ n fun q => ?_
    induction q using QuotientGroup.induction_on with
    | H u => rw [hitImpl, hφ]
  have hf : Function.Injective (MonoidHom.toAdditive W.subtype) := by
    intro a b hab
    exact congrArg Additive.ofMul (Subtype.ext hab)
  have hg : Function.Surjective (MonoidHom.toAdditive (QuotientGroup.mk' W)) := by
    intro q
    obtain ⟨u, hu⟩ := QuotientGroup.mk'_surjective W (Additive.toMul q)
    exact ⟨Additive.ofMul u, congrArg Additive.ofMul hu⟩
  have hfg : Function.Exact (MonoidHom.toAdditive W.subtype)
      (MonoidHom.toAdditive (QuotientGroup.mk' W)) := by
    intro y
    constructor
    · intro hy
      have hy' : (QuotientGroup.mk' W (Additive.toMul y)) = 1 := congrArg Additive.toMul hy
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hy'
      exact ⟨Additive.ofMul ⟨_, hy'⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact congrArg Additive.ofMul ((QuotientGroup.eq_one_iff _).mpr (Additive.toMul x).2)
  have hex := mulIdentity_185 (hqEnd_5 (mulIdentity_44 φ W hW)) (hqEnd_5 φ)
    (hqEnd_5 (QuotientGroup.map W W φ fun u hu => hW u hu)) n (MonoidHom.toAdditive W.subtype)
    (MonoidHom.toAdditive (QuotientGroup.mk' W)) hf hg hfg (fun _ => rfl) (fun _ => rfl) hA hB hC
  exact hex.1
private theorem quotientGroupIdentity {G H : Type*} [CommGroup G] [CommGroup H]
    (φ : G →* G) (W : Subgroup G) (hW : ∀ u ∈ W, φ u ∈ W)
    (ψ : H →* H) (ι : H →* G) (hι : ∀ y, φ (ι y) = ι (ψ y))
    (hsurj : ∀ x : G, ∃ y : H, ∃ w ∈ W, x = ι y * w) (n : ℕ)
    (hψ : ∀ w ∈ W.comap ι, ψ w ∈ W.comap ι) :
    (hqField (hqEnd_5 (QuotientGroup.map (W.comap ι) (W.comap ι) ψ fun w hw => hψ w hw)) n →
      hqField (hqEnd_5 (QuotientGroup.map W W φ fun u hu => hW u hu)) n) ∧
    hqCardSub (hqEnd_5 (QuotientGroup.map (W.comap ι) (W.comap ι) ψ fun w hw => hψ w hw)) n =
      hqCardSub (hqEnd_5 (QuotientGroup.map W W φ fun u hu => hW u hu)) n := by
  have hs : Function.Surjective ((QuotientGroup.mk' W).comp ι) := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H x =>
      obtain ⟨y, w, hw, rfl⟩ := hsurj x
      refine ⟨y, ?_⟩
      show (QuotientGroup.mk (ι y) : G ⧸ W) = QuotientGroup.mk (ι y * w)
      rw [QuotientGroup.eq, inv_mul_cancel_left]
      exact hw
  have hk : W.comap ι = ((QuotientGroup.mk' W).comp ι).ker := by
    rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
  let e : H ⧸ W.comap ι ≃* G ⧸ W := (QuotientGroup.quotientMulEquivOfEq hk).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ hs)
  have he : ∀ a, MulEquiv.toAdditive e (hqEnd_5 (QuotientGroup.map (W.comap ι) (W.comap ι) ψ fun w hw => hψ w hw) a) =
      hqEnd_5 (QuotientGroup.map W W φ fun u hu => hW u hu) (MulEquiv.toAdditive e a) := by
    intro a
    show Additive.ofMul (e (QuotientGroup.map (W.comap ι) (W.comap ι) ψ (fun w hw => hψ w hw) (Additive.toMul a))) =
      Additive.ofMul (QuotientGroup.map W W φ (fun u hu => hW u hu) (e (Additive.toMul a)))
    congr 1
    generalize Additive.toMul a = q
    induction q using QuotientGroup.induction_on with
    | H y =>
      show (QuotientGroup.mk (ι (ψ y)) : G ⧸ W) = QuotientGroup.mk (φ (ι y))
      rw [hι]
  obtain ⟨⟨e0⟩, ⟨e1⟩⟩ := submoduleFieldEquiv _ _ n (MulEquiv.toAdditive e) he
  refine ⟨fun hf => ?_, ?_⟩
  · have := hf.1
    have := hf.2
    exact ⟨Finite.of_equiv _ e0.toEquiv, Finite.of_equiv _ e1.toEquiv⟩
  · unfold hqCardSub
    rw [Nat.card_congr e0.toEquiv, Nat.card_congr e1.toEquiv]
private theorem rangeIdentity_213 (K M F : Type*) [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] [FiniteDimensional K M] (σ : M ≃ₐ[K] M)
    (hσ : ∀ τ : M ≃ₐ[K] M, τ ∈ Subgroup.zpowers σ) (x : F ⊗[K] M) :
    ∏ i ∈ Finset.range (orderOf σ), (adicAct K M F σ)^[i] x = idealEqLog K M F x := by
  classical
  unfold idealEqLog
  refine Finset.prod_nbij (fun i => σ ^ i) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · rw [Finset.coe_range]
    exact pow_injOn_Iio_orderOf
  · intro τ _
    obtain ⟨i, hi, hτ⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp (hσ τ))
    exact ⟨i, hi, hτ⟩
  · intro i _
    exact (arithmeticActionIdentity_30 σ i x).symm
private theorem powEqArithmeticAction (K M F : Type*) [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] (σ : M ≃ₐ[K] M) (i : ℕ) (u : (F ⊗[K] M)ˣ) :
    (((unitAct K M F σ)^[i] u : (F ⊗[K] M)ˣ) : F ⊗[K] M) = (adicAct K M F σ)^[i] u := by
  induction i generalizing u with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    rfl
theorem adicCompletionEqOrderOf (σ : Gal(M/K)) (hσ : ∀ τ : Gal(M/K), τ ∈ Subgroup.zpowers σ) :
    hqField (hqEnd_5 (unitAct K M (v.adicCompletion K) σ)) (orderOf σ) ∧
      hqCardSub (hqEnd_5 (unitAct K M (v.adicCompletion K) σ)) (orderOf σ) =
        ((orderOf σ / cardIdeal K M v.asIdeal : ℕ) : ℚ) := by
  classical
  obtain ⟨α, hα, hint⟩ := linearIndependentGtIsIntegral K M
  obtain ⟨c, h1, hmul⟩ := yMemAdd (v := v) α hα hint
  have hj : (c : ℤ) < (c : ℤ) + 1 := by omega
  have hmemW := adicCompletionIff (v := v) α hα c hmul _ hj
  have etaleCoordinatesAeval : ∀ u ∈ hqAdicSub K M v α ((c : ℤ) + 1),
      unitAct K M (v.adicCompletion K) σ u ∈ hqAdicSub K M v α ((c : ℤ) + 1) := by
    intro u hu
    rw [hmemW] at hu ⊢
    have he : ((unitAct K M (v.adicCompletion K) σ u : (v.adicCompletion K ⊗[K] M)ˣ) :
        v.adicCompletion K ⊗[K] M) - 1 =
        adicAct K M (v.adicCompletion K) σ ((u : v.adicCompletion K ⊗[K] M) - 1) := by
      rw [map_sub, map_one]
      rfl
    rw [he]
    exact arithmeticActionMembership_5 α σ _ _ hu
  have hSSupIdentity : ∀ u, (unitAct K M (v.adicCompletion K) σ)^[orderOf σ] u = u := by
    intro u
    apply Units.ext
    rw [powEqArithmeticAction, ← arithmeticActionIdentity_30, pow_orderOf_eq_one, arithmeticActionEqEval]
  have hCoeffEqBy_4 := adicCompletionIdentity (v := v) α hα c hmul _ hj σ hσ
  have h0 : ∀ u ∈ hqAdicSub K M v α ((c : ℤ) + 1), unitAct K M (v.adicCompletion K) σ u = u →
      ∃ w ∈ hqAdicSub K M v α ((c : ℤ) + 1), ∏ i ∈ Finset.range (orderOf σ),
        (unitAct K M (v.adicCompletion K) σ)^[i] w = u := by
    intro u hu hfix
    have hact : adicAct K M (v.adicCompletion K) σ u = u := congrArg Units.val hfix
    obtain ⟨w, hw, hLe_49⟩ := hCoeffEqBy_4.1 u ((hmemW u).mp hu) hact
    refine ⟨w, (hmemW w).mpr hw, Units.ext ?_⟩
    rw [Units.coe_prod]
    simp_rw [powEqArithmeticAction]
    rw [rangeIdentity_213 K M _ σ hσ]
    exact hLe_49
  have h1Impl : ∀ u ∈ hqAdicSub K M v α ((c : ℤ) + 1), ∏ i ∈ Finset.range (orderOf σ),
      (unitAct K M (v.adicCompletion K) σ)^[i] u = 1 →
      ∃ w ∈ hqAdicSub K M v α ((c : ℤ) + 1), u * unitAct K M (v.adicCompletion K) σ w = w := by
    intro u hu hp
    have hn1 : idealEqLog K M (v.adicCompletion K) u = 1 := by
      rw [← rangeIdentity_213 K M _ σ hσ]
      have h2 := congrArg Units.val hp
      rw [Units.coe_prod] at h2
      simp_rw [powEqArithmeticAction] at h2
      simpa using h2
    obtain ⟨w, hw, huw⟩ := hCoeffEqBy_4.2 u ((hmemW u).mp hu) hn1
    exact ⟨w, (hmemW w).mpr hw, Units.ext (by rw [Units.val_mul]; exact huw)⟩
  have hb := hqGrp_77 (v := v) α hα hint c h1 hmul _ hj
  dsimp only at hb
  obtain ⟨hψ, hPolynomialGtAlgebraMap, hSubmoduleEqValuationSubring⟩ := hb
  have hι : ∀ y : Mˣ, unitAct K M (v.adicCompletion K) σ
      (Units.map (Algebra.TensorProduct.includeRight :
        M →ₐ[K] (v.adicCompletion K ⊗[K] M)).toMonoidHom y) =
      Units.map (Algebra.TensorProduct.includeRight :
        M →ₐ[K] (v.adicCompletion K ⊗[K] M)).toMonoidHom (Units.map (σ : M →* M) y) := by
    intro y
    apply Units.ext
    show adicAct K M (v.adicCompletion K) σ (Algebra.TensorProduct.includeRight (y : M)) =
      Algebra.TensorProduct.includeRight (σ (y : M))
    rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeRight_apply,
      arithmeticActionIdentity_27]
  have hsurj : ∀ x : (v.adicCompletion K ⊗[K] M)ˣ, ∃ y : Mˣ, ∃ w ∈ hqAdicSub K M v α ((c : ℤ) + 1),
      x = Units.map (Algebra.TensorProduct.includeRight :
        M →ₐ[K] (v.adicCompletion K ⊗[K] M)).toMonoidHom y * w := by
    intro x
    obtain ⟨y, w, hw, hx⟩ := adicCompletionIdentity_2 (v := v) α hα c hmul _ hj x
    exact ⟨y, w, hw, Units.ext (by rw [Units.val_mul, hx]; rfl)⟩
  obtain ⟨hFiniteDimensionalIdentity, hPolynomialMonicIntegral⟩ := mulIdentityEqOne _ _ etaleCoordinatesAeval (orderOf σ) h0 h1Impl
  obtain ⟨hQ1Impl, hQ2Impl⟩ := quotientGroupEqOrderOf σ hσ v.asIdeal v.isMaximal _ (hψ σ) hPolynomialGtAlgebraMap hSubmoduleEqValuationSubring
  obtain ⟨coefficientNormInProof, hT2Impl⟩ := quotientGroupIdentity _ _ etaleCoordinatesAeval _ _ hι hsurj (orderOf σ) (hψ σ)
  obtain ⟨hfin, heq⟩ := mulIdentityIdentity_8 _ _ etaleCoordinatesAeval (orderOf σ) hSSupIdentity hFiniteDimensionalIdentity (coefficientNormInProof hQ1Impl)
  exact ⟨hfin, by rw [heq, hPolynomialMonicIntegral, ← hT2Impl, hQ2Impl, one_mul]⟩
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/AlgebraMapIdentity3.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
open scoped TensorProduct
variable {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M] [Algebra K F]
private theorem sumEquivArithmeticAction [FiniteDimensional K M] [IsGalois K M] (y : F ⊗[K] M) :
    ∑ τ : M ≃ₐ[K] M, adicAct K M F τ y ∈ Set.range (algebraMap F (F ⊗[K] M)) := by
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul c m =>
    refine ⟨algebraMap K F (Algebra.trace K M m) * c, ?_⟩
    simp only [arithmeticActionIdentity_27]
    rw [← TensorProduct.tmul_sum, ← _root_.trace_eq_sum_automorphisms,
      Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      ← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one]
  | add a b ha hb =>
    obtain ⟨a', ha'⟩ := ha
    obtain ⟨b', hb'⟩ := hb
    refine ⟨a' + b', ?_⟩
    simp only [map_add, Finset.sum_add_distrib, ha', hb']
theorem xEqAlgebraMap_4 [FiniteDimensional K M] [IsGalois K M] (x : F ⊗[K] M)
    (hx : ∀ τ : M ≃ₐ[K] M, adicAct K M F τ x = x) : ∃ c : F, x = algebraMap F (F ⊗[K] M) c := by
  classical
  obtain ⟨n, hn⟩ : ∃ n : M, Algebra.trace K M n ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := (_root_.traceForm_nondegenerate K M).1 1 (fun n => by simpa using h n)
    exact one_ne_zero h1
  set m₀ : M := algebraMap K M (Algebra.trace K M n)⁻¹ * n with idealAbsNorm_19
  have hm₀ : Algebra.trace K M m₀ = 1 := by
    rw [idealAbsNorm_19, ← Algebra.smul_def, map_smul, smul_eq_mul, inv_mul_cancel₀ hn]
  have hsum : ∑ τ : M ≃ₐ[K] M, τ m₀ = 1 := by
    rw [← _root_.trace_eq_sum_automorphisms, hm₀, map_one]
  obtain ⟨c, hc⟩ := sumEquivArithmeticAction (K := K) (M := M) (F := F) (x * (1 ⊗ₜ[K] m₀))
  refine ⟨c, ?_⟩
  rw [hc]
  simp only [map_mul, hx, arithmeticActionIdentity_27]
  rw [← Finset.mul_sum, ← TensorProduct.tmul_sum, hsum, ← Algebra.TensorProduct.one_def, mul_one]
theorem algebraMapIdentity_462 [FiniteDimensional K M] [IsGalois K M] (x : F ⊗[K] M) :
    ∃ c : F, idealEqLog K M F x = algebraMap F (F ⊗[K] M) c := by
  classical
  apply xEqAlgebraMap_4
  intro ρ
  unfold idealEqLog
  rw [map_prod]
  simp only [← arithmeticActionIdentity]
  exact Fintype.prod_equiv (Equiv.mulLeft ρ) _ _ (fun _ => rfl)
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/ArithmeticActionEqT.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
open scoped TensorProduct
variable {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M] [Algebra K F]
theorem arithmeticActionEqT [FiniteDimensional K M] [IsGalois K M] [Infinite F]
    (σ : M ≃ₐ[K] M) (hσ : ∀ τ : M ≃ₐ[K] M, τ ∈ Subgroup.zpowers σ) (z : (F ⊗[K] M)ˣ)
    (hz : ∏ i ∈ Finset.range (orderOf σ), adicAct K M F (σ ^ i) z = 1) :
    ∃ t : (F ⊗[K] M)ˣ, (z : F ⊗[K] M) * adicAct K M F σ t = t := by
  classical
  set n := orderOf σ with hn
  have hnpos : 0 < n := (isOfFinOrder_of_finite σ).orderOf_pos
  have hOrderOfIdentity : σ ^ n = 1 := pow_orderOf_eq_one σ
  let c : ℕ → F ⊗[K] M := fun i => ∏ j ∈ Finset.range i, adicAct K M F (σ ^ j) (z : F ⊗[K] M)
  let T : (F ⊗[K] M) →ₗ[F] (F ⊗[K] M) :=
    ∑ i ∈ Finset.range n, LinearMap.mulLeft F (c i) ∘ₗ (adicAct K M F (σ ^ i)).toLinearMap
  have hT : ∀ a, T a = ∑ i ∈ Finset.range n, c i * adicAct K M F (σ ^ i) a := by
    intro a
    simp [T, LinearMap.sum_apply]
  have hscImpl : ∀ i, (z : F ⊗[K] M) * adicAct K M F σ (c i) = c (i + 1) := by
    intro i
    show (z : F ⊗[K] M) * adicAct K M F σ (∏ j ∈ Finset.range i, adicAct K M F (σ ^ j) (z : F ⊗[K] M)) =
      ∏ j ∈ Finset.range (i + 1), adicAct K M F (σ ^ j) (z : F ⊗[K] M)
    rw [map_prod, Finset.prod_range_succ', pow_zero, arithmeticActionEqEval, mul_comm (z : F ⊗[K] M)]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← arithmeticActionIdentity, ← pow_succ']
  have key : ∀ a, (z : F ⊗[K] M) * adicAct K M F σ (T a) = T a := by
    intro a
    let f : ℕ → F ⊗[K] M := fun i => c i * adicAct K M F (σ ^ i) a
    have h1 : (z : F ⊗[K] M) * adicAct K M F σ (T a) = ∑ i ∈ Finset.range n, f (i + 1) := by
      rw [hT, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, ← mul_assoc, hscImpl, ← arithmeticActionIdentity, ← pow_succ']
    have hcnImpl : c n = 1 := hz
    have h0 : f n = f 0 := by
      show c n * adicAct K M F (σ ^ n) a = c 0 * adicAct K M F (σ ^ 0) a
      rw [hcnImpl, hOrderOfIdentity, pow_zero, arithmeticActionEqEval]
      simp [c]
    have h2 := Finset.sum_range_succ' f n
    rw [Finset.sum_range_succ, h0] at h2
    rw [h1, hT]
    exact (add_right_cancel h2).symm
  have : IsArtinianRing (F ⊗[K] M) := IsArtinianRing.of_finite F (F ⊗[K] M)
  have hS := IsArtinianRing.setOfPred_isMaximal_finite (F ⊗[K] M)
  let V : Ideal (F ⊗[K] M) → Submodule F (F ⊗[K] M) := fun I => (I.restrictScalars F).comap T
  have hV : ∀ I : Ideal (F ⊗[K] M), I.IsMaximal → V I ≠ ⊤ := by
    intro I hI ratFunc_84
    have := hI
    let q := Ideal.Quotient.mk I
    let ψ : M →+* (F ⊗[K] M) ⧸ I :=
      q.comp (Algebra.TensorProduct.includeRight : M →ₐ[K] F ⊗[K] M).toRingHom
    have hψ : Function.Injective ψ := ψ.injective
    let φ : Fin n → (M →* (F ⊗[K] M) ⧸ I) := fun i =>
      (ψ.comp ((σ ^ (i : ℕ)).toAlgHom.toRingHom)).toMonoidHom
    have hInjectiveEqHahnSeries : Function.Injective φ := by
      intro i j hij
      have h1 : σ ^ (i : ℕ) = σ ^ (j : ℕ) := by
        ext m
        apply hψ
        exact DFunLike.congr_fun hij m
      rw [pow_eq_pow_iff_modEq, Nat.ModEq, Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at h1
      exact Fin.ext h1
    have hli := (linearIndependent_monoidHom M ((F ⊗[K] M) ⧸ I)).comp φ hInjectiveEqHahnSeries
    have hsum : ∑ i : Fin n, q (c i) • ((φ i : M →* _) : M → (F ⊗[K] M) ⧸ I) = 0 := by
      funext m
      have hm : T (1 ⊗ₜ[K] m) ∈ I := by
        have hmem : (1 ⊗ₜ[K] m : F ⊗[K] M) ∈ V I := ratFunc_84 ▸ Submodule.mem_top
        exact hmem
      have hq : q (T (1 ⊗ₜ[K] m)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hm
      rw [hT, map_sum, Finset.sum_range] at hq
      simpa [φ, ψ, q, arithmeticActionIdentity_27, Finset.sum_apply] using hq
    have h0 := Fintype.linearIndependent_iff.mp hli (fun i => q (c i)) hsum ⟨0, hnpos⟩
    simp [c] at h0
  obtain ⟨a, ha⟩ : ∃ a, a ∉ ⋃ p ∈ hS.toFinset.image V, (p : Set (F ⊗[K] M)) := by
    have hNeInProof := Subspace.biUnion_ne_univ_of_top_notMem (s := hS.toFinset.image V) (by
      intro hmem
      obtain ⟨I, hI, hIV⟩ := Finset.mem_image.mp hmem
      exact hV I ((Set.Finite.mem_toFinset hS).mp hI) hIV)
    by_contra h
    push Not at h
    exact hNeInProof (Set.eq_univ_of_forall h)
  have hu : IsUnit (T a) := by
    by_contra hnuImpl
    obtain ⟨I, hI, adicAbvInProof⟩ := exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.mpr hnuImpl)
    apply ha
    simp only [Set.mem_iUnion]
    exact ⟨V I, Finset.mem_image.mpr ⟨I, (Set.Finite.mem_toFinset hS).mpr hI, rfl⟩, adicAbvInProof⟩
  refine ⟨hu.unit, ?_⟩
  rw [IsUnit.unit_spec]
  exact key a
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/IndexEqFinrank.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
open scoped TensorProduct
open NumberField NumberField.InfinitePlace
open DeductionImpl.ArtinReciprocity.HQEnd
private lemma uIdentity_29 {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] (u : (F ⊗[K] M)ˣ) : unitAct K M F 1 u = u :=
  Units.ext (by change adicAct K M F 1 (u : F ⊗[K] M) = u; exact arithmeticActionEqEval _)
private lemma powEqAdditive_2 {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] (σ : M ≃ₐ[K] M) (i : ℕ) (x : Additive (F ⊗[K] M)ˣ) :
    ((hqEnd_5 (unitAct K M F σ)) ^ i) x = Additive.ofMul (unitAct K M F (σ ^ i) x.toMul) := by
  induction i generalizing x with
  | zero => rw [pow_zero, pow_zero, uIdentity_29]; rfl
  | succ i ih =>
    rw [pow_succ' (hqEnd_5 (unitAct K M F σ)) i, pow_succ' σ i, mulIdentity_646]
    change (hqEnd_5 (unitAct K M F σ)) (((hqEnd_5 (unitAct K M F σ)) ^ i) x) = _
    rw [ih]
    rfl
private lemma rangeIdentity_317 {A : Type*} [AddCommGroup A] (f : ℕ → AddMonoid.End A) (n : ℕ)
    (x : A) : (∑ i ∈ Finset.range n, f i) x = ∑ i ∈ Finset.range n, f i x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
    rfl
private lemma additiveIdentity_3 {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] (σ : M ≃ₐ[K] M) (n : ℕ) (u : (F ⊗[K] M)ˣ) :
    hqEnd (hqEnd_5 (unitAct K M F σ)) n (Additive.ofMul u) =
      Additive.ofMul (∏ i ∈ Finset.range n, unitAct K M F (σ ^ i) u) := by
  rw [hqEnd, rangeIdentity_317]
  apply Additive.toMul.injective
  rw [toMul_sum]
  simp only [powEqAdditive_2]
  rfl
private lemma rangeIdentity_190 {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] [FiniteDimensional K M] [IsGalois K M] (σ : M ≃ₐ[K] M)
    (hσ : ∀ τ : M ≃ₐ[K] M, τ ∈ Subgroup.zpowers σ) (x : F ⊗[K] M) :
    ∏ i ∈ Finset.range (orderOf σ), adicAct K M F (σ ^ i) x = idealEqLog K M F x := by
  classical
  rw [idealEqLog, ← IsCyclic.image_range_orderOf hσ, Finset.prod_image]
  intro i hi j hj hij
  exact pow_injOn_Iio_orderOf (by simpa using hi) (by simpa using hj) hij
private lemma oneIdentity_335 {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] [FiniteDimensional K M] : idealEqLog K M F 1 = 1 := by
  simp only [idealEqLog, map_one, Finset.prod_const_one]
private lemma mulIdentity_989 {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] [FiniteDimensional K M] (x y : F ⊗[K] M) :
    idealEqLog K M F (x * y) = idealEqLog K M F x * idealEqLog K M F y := by
  simp [idealEqLog, map_mul, Finset.prod_mul_distrib]
private lemma adicCompletionIff_2 {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (a : (v.adicCompletion K)ˣ) :
    a ∈ hqAdicSub_2 K M v ↔ ∃ u : (v.adicCompletion K ⊗[K] M)ˣ,
      algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) a =
        idealEqLog K M (v.adicCompletion K) u := by
  constructor
  · intro ha
    induction ha using Subgroup.closure_induction with
    | mem x hx => exact hx
    | one => exact ⟨1, by rw [Units.val_one, Units.val_one, map_one, oneIdentity_335]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨u, hu⟩ := hx
      obtain ⟨u', hu'⟩ := hy
      exact ⟨u * u', by rw [Units.val_mul, Units.val_mul, map_mul, mulIdentity_989, hu, hu']⟩
    | inv x _ hx =>
      obtain ⟨u, hu⟩ := hx
      refine ⟨u⁻¹, ?_⟩
      have h1 : idealEqLog K M (v.adicCompletion K) ((u⁻¹ : (v.adicCompletion K ⊗[K] M)ˣ) : _) *
          algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) x = 1 := by
        rw [hu, ← mulIdentity_989, Units.inv_mul, oneIdentity_335]
      calc algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) ((x⁻¹ : _) : _)
          = idealEqLog K M (v.adicCompletion K) ((u⁻¹ : (v.adicCompletion K ⊗[K] M)ˣ) : _) *
              algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) x *
              algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) ((x⁻¹ : _) : _) := by
            rw [h1, one_mul]
        _ = idealEqLog K M (v.adicCompletion K) ((u⁻¹ : (v.adicCompletion K ⊗[K] M)ˣ) : _) := by
            rw [mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
  · intro ha
    exact Subgroup.subset_closure ha
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
theorem indexEqFinrank (hcyc : IsCyclic Gal(M/K)) :
    (hqAdicSub_2 K M v).index = Module.finrank K M / cardIdeal K M v.asIdeal := by
  obtain ⟨σ, hσ⟩ := hcyc.exists_generator
  have : CharZero (v.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  have : Infinite (v.adicCompletion K) := inferInstance
  have hnfImpl : orderOf σ = Module.finrank K M := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hσ, IsGalois.card_aut_eq_finrank]
  obtain ⟨-, hH⟩ := adicCompletionEqOrderOf (v := v) σ hσ
  have hm1 : Nat.card (kerObj (hqEnd_5 (unitAct K M (v.adicCompletion K) σ)) (orderOf σ)) = 1 := by
    change ((1 - hqEnd_5 (unitAct K M (v.adicCompletion K) σ)).range.addSubgroupOf
      (hqEnd (hqEnd_5 (unitAct K M (v.adicCompletion K) σ)) (orderOf σ)).ker).index = 1
    rw [AddSubgroup.index_eq_one, AddSubgroup.addSubgroupOf_eq_top]
    intro x hx
    have hx' := hx
    change hqEnd (hqEnd_5 (unitAct K M (v.adicCompletion K) σ)) (orderOf σ)
      (Additive.ofMul x.toMul) = 0 at hx'
    rw [additiveIdentity_3] at hx'
    have hprodImpl : ∏ i ∈ Finset.range (orderOf σ), adicAct K M (v.adicCompletion K) (σ ^ i)
        (x.toMul : v.adicCompletion K ⊗[K] M) = 1 := by
      have := congrArg Units.val (ofMul_eq_zero.mp hx')
      rw [Units.coe_prod] at this
      exact this
    obtain ⟨t, ht⟩ := arithmeticActionEqT σ hσ x.toMul hprodImpl
    refine ⟨Additive.ofMul t, ?_⟩
    change Additive.ofMul t - Additive.ofMul (unitAct K M (v.adicCompletion K) σ t) = x
    rw [← ofMul_div]
    apply Additive.toMul.injective
    change t / unitAct K M (v.adicCompletion K) σ t = x.toMul
    symm
    rw [eq_div_iff_mul_eq']
    exact Units.ext ht
  have hfix : ∀ c : Additive (v.adicCompletion K)ˣ,
      MonoidHom.toAdditive (Units.map (algebraMap (v.adicCompletion K)
        (v.adicCompletion K ⊗[K] M)).toMonoidHom) c ∈
        (1 - hqEnd_5 (unitAct K M (v.adicCompletion K) σ)).ker := by
    intro c
    change MonoidHom.toAdditive (Units.map (algebraMap (v.adicCompletion K)
        (v.adicCompletion K ⊗[K] M)).toMonoidHom) c - hqEnd_5 (unitAct K M (v.adicCompletion K) σ)
        (MonoidHom.toAdditive (Units.map (algebraMap (v.adicCompletion K)
        (v.adicCompletion K ⊗[K] M)).toMonoidHom) c) = 0
    rw [sub_eq_zero]
    apply Additive.toMul.injective
    apply Units.ext
    exact (arithmeticActionEqAlgebraMap σ _).symm
  obtain ⟨π, hπ⟩ : ∃ π : Additive (v.adicCompletion K)ˣ →+
      (1 - hqEnd_5 (unitAct K M (v.adicCompletion K) σ)).ker, ∀ c,
      ((π c : Additive (v.adicCompletion K ⊗[K] M)ˣ).toMul : v.adicCompletion K ⊗[K] M) =
        algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) (c.toMul : _) :=
    ⟨AddMonoidHom.codRestrict (MonoidHom.toAdditive (Units.map (algebraMap (v.adicCompletion K)
      (v.adicCompletion K ⊗[K] M)).toMonoidHom)) _ hfix, fun c => rfl⟩
  have hsurj : Function.Surjective π := by
    rintro ⟨x, hx⟩
    have hx1 : unitAct K M (v.adicCompletion K) σ x.toMul = x.toMul := by
      have h : x - hqEnd_5 (unitAct K M (v.adicCompletion K) σ) x = 0 := hx
      rw [sub_eq_zero] at h
      exact congrArg Additive.toMul h.symm
    have hxa : adicAct K M (v.adicCompletion K) σ (x.toMul : v.adicCompletion K ⊗[K] M) = x.toMul :=
      congrArg Units.val hx1
    have hallImpl : ∀ τ : Gal(M/K),
        adicAct K M (v.adicCompletion K) τ (x.toMul : v.adicCompletion K ⊗[K] M) = x.toMul := by
      intro τ
      obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp
        (mem_powers_iff_mem_zpowers.mpr (hσ τ))
      rw [arithmeticActionIdentity_30]
      exact Function.iterate_fixed hxa k
    obtain ⟨c, hc⟩ := xEqAlgebraMap_4 _ hallImpl
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero] at hc
      exact (x.toMul).ne_zero hc
    refine ⟨Additive.ofMul (Units.mk0 c hc0), ?_⟩
    apply Subtype.ext
    apply Additive.toMul.injective
    apply Units.ext
    rw [hπ]
    exact hc.symm
  have hcomap : ((hqEnd (hqEnd_5 (unitAct K M (v.adicCompletion K) σ)) (orderOf σ)).range.addSubgroupOf
      (1 - hqEnd_5 (unitAct K M (v.adicCompletion K) σ)).ker).comap π =
        (hqAdicSub_2 K M v).toAddSubgroup := by
    ext c
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf]
    change _ ↔ Additive.toMul c ∈ hqAdicSub_2 K M v
    rw [adicCompletionIff_2]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y.toMul, ?_⟩
      have hy' : hqEnd (hqEnd_5 (unitAct K M (v.adicCompletion K) σ)) (orderOf σ)
          (Additive.ofMul y.toMul) = (π c : Additive (v.adicCompletion K ⊗[K] M)ˣ) := hy
      rw [additiveIdentity_3] at hy'
      have h2 := congrArg Units.val (congrArg Additive.toMul hy')
      rw [hπ] at h2
      rw [← rangeIdentity_190 σ hσ, ← h2, toMul_ofMul, Units.coe_prod]
      rfl
    · rintro ⟨u, hu⟩
      refine ⟨Additive.ofMul u, (additiveIdentity_3 σ (orderOf σ) u).trans ?_⟩
      apply Additive.toMul.injective
      apply Units.ext
      rw [hπ, hu, ← rangeIdentity_190 σ hσ]
      change ((∏ i ∈ Finset.range (orderOf σ), unitAct K M (v.adicCompletion K) (σ ^ i) u :
        (v.adicCompletion K ⊗[K] M)ˣ) : v.adicCompletion K ⊗[K] M) = _
      rw [Units.coe_prod]
      rfl
  have hm0 : Nat.card (submoduleField (hqEnd_5 (unitAct K M (v.adicCompletion K) σ)) (orderOf σ)) =
      (hqAdicSub_2 K M v).index := by
    change ((hqEnd (hqEnd_5 (unitAct K M (v.adicCompletion K) σ)) (orderOf σ)).range.addSubgroupOf
      (1 - hqEnd_5 (unitAct K M (v.adicCompletion K) σ)).ker).index = _
    rw [← AddSubgroup.index_comap_of_surjective _ hsurj, hcomap, Subgroup.index_toAddSubgroup]
  rw [hqCardSub, hm1, Nat.cast_one, div_one] at hH
  have h0 : Nat.card (submoduleField (hqEnd_5 (unitAct K M (v.adicCompletion K) σ)) (orderOf σ)) =
      orderOf σ / cardIdeal K M v.asIdeal := by
    exact_mod_cast hH
  rw [← hm0, h0, hnfImpl]
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/AlgebraMapIdentity2.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
namespace LocalImpl
open scoped TensorProduct
variable {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M] [Algebra K F]
theorem algebraMapIdentity_266 [FiniteDimensional K M] [IsGalois K M] (y : M) :
    idealEqLog K M F (1 ⊗ₜ[K] y) = algebraMap F (F ⊗[K] M) (algebraMap K F (Algebra.norm K y)) := by
  classical
  have h1 : ∀ τ : M ≃ₐ[K] M, adicAct K M F τ (1 ⊗ₜ[K] y) =
      Algebra.TensorProduct.includeRight (R := K) (A := F) (τ y) := by
    intro τ
    simp [adicAct, Algebra.TensorProduct.includeRight_apply]
  unfold idealEqLog
  rw [Finset.prod_congr rfl (fun τ _ => h1 τ), ← map_prod,
    ← Algebra.norm_eq_prod_automorphisms, AlgHom.commutes,
    IsScalarTower.algebraMap_apply K F (F ⊗[K] M)]
end LocalImpl
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/LocalNormIndex/FinrankLeLocalIndex2.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
open NumberField NumberField.InfinitePlace
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
theorem finrankLeLocalIndex_2 (hcyc : IsCyclic Gal(M/K)) (p : Ideal (𝓞 K)) (hp : p.IsMaximal) :
    (∃ κ : ℕ, ∀ k, κ ≤ k → Module.finrank K M / cardIdeal K M p ≤ localIndexImpl K M p k) ∧
      (¬ IdealIsMaximalCondition K M p → ∀ k, Module.finrank K M / cardIdeal K M p ≤ localIndexImpl K M p k) := by
  refine ⟨?_, fun hunr k => LocalImpl.finrankLeLocalIndex p hp hunr k⟩
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
    ⟨p, hp.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hp
      (NumberField.RingOfIntegers.not_isField K)⟩
  obtain ⟨κ, hκ⟩ := LocalImpl.existsIsAlgebraicExistsIntegral (K := K) (M := M) (v := v) hcyc
  refine ⟨κ, fun k hk => ?_⟩
  have hH : ∀ y : Mˣ, Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K)
      (Units.map (Algebra.norm K : M →* K) y) ∈ LocalImpl.hqAdicSub_2 K M v := by
    intro y
    let f : M →* TensorProduct K (v.adicCompletion K) M :=
      (Algebra.TensorProduct.includeRight (R := K) (A := v.adicCompletion K) (B := M)).toMonoidHom
    apply Subgroup.subset_closure
    refine ⟨Units.map f y, ?_⟩
    have hf : ((Units.map f y : (TensorProduct K (v.adicCompletion K) M)ˣ) : TensorProduct K (v.adicCompletion K) M) =
        TensorProduct.tmul K (1 : v.adicCompletion K) (y : M) := rfl
    rw [hf, LocalImpl.algebraMapIdentity_266]
    rfl
  have h1 := (LocalImpl.indexNeZero (M := M) v k (LocalImpl.hqAdicSub_2 K M v) hH).1
  rw [sup_eq_right.mpr (hκ k hk), LocalImpl.indexEqFinrank hcyc] at h1
  exact h1
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/ArtinReciprocity/ExistsSubmoduleAlgebraMap.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
namespace NormIndex
open NumberField NumberField.InfinitePlace
open scoped nonZeroDivisors
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]
private theorem aNeIdeal {R : Type*} [CommRing R] [IsDedekindDomain R] (N I : Ideal R)
    (hI : I ≠ ⊥) (inlInr : N ≠ ⊥) : ∃ (J : Ideal R) (a b : R), a ≠ 0 ∧ b ≠ 0 ∧ J ≠ ⊥ ∧
      Ideal.span {a} * I = Ideal.span {b} * J ∧ J ⊔ N = ⊤ := by
  by_cases hN : N = ⊤
  · exact ⟨I, 1, 1, one_ne_zero, one_ne_zero, hI, rfl, by rw [hN, sup_top_eq]⟩
  obtain ⟨b, hbIImpl, hb⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨J', hJ'⟩ : I ∣ Ideal.span {b} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem I).mpr hbIImpl)
  have hTripleAtLengthIdentity : J' ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hJ'
    exact hb hJ'
  have h1 : J' ≠ 0 := by rwa [Ideal.zero_eq_bot]
  have hN1 : N ≠ 0 := by rwa [Ideal.zero_eq_bot]
  have hL : J' * N ≠ 0 := mul_ne_zero h1 hN1
  obtain ⟨c, hc⟩ := IsDedekindDomain.exists_sup_span_eq (Ideal.mul_le_left : J' * N ≤ J') hL
  have hIdealIdentity_21 : c ∈ J' := hc ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self c)
  obtain ⟨J, hJImpl⟩ : J' ∣ Ideal.span {c} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hIdealIdentity_21)
  have hc0 : c ≠ 0 := by
    rintro rfl
    have h2 : J' * N = J' * 1 := by
      rw [mul_one]
      simpa using hc
    exact hN (by simpa using mul_left_cancel₀ h1 h2)
  refine ⟨J, c, b, hc0, hb, ?_, ?_, ?_⟩
  · rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hJImpl
    exact hc0 hJImpl
  · rw [hJImpl, hJ']
    ring
  · by_contra H
    obtain ⟨P, hP, hJP⟩ := Ideal.exists_le_maximal _ H
    have h3 : J' ≤ J' * P := by
      calc J' = J' * N ⊔ Ideal.span {c} := hc.symm
        _ ≤ J' * P := by
          refine sup_le (Ideal.mul_mono_right (le_trans le_sup_right hJP)) ?_
          rw [hJImpl]
          exact Ideal.mul_mono_right (le_trans le_sup_left hJP)
    obtain ⟨K0, hK0⟩ := Ideal.dvd_iff_le.mpr h3
    have h4 : J' * 1 = J' * (P * K0) := by
      rw [mul_one, ← mul_assoc]
      exact hK0
    have h5 := mul_left_cancel₀ h1 h4
    apply hP.ne_top
    rw [eq_top_iff, ← Ideal.one_eq_top, h5]
    exact Ideal.mul_le_left
private theorem idealDistinct {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Fintype (ClassGroup R)] (N : Ideal R) (inlInr : N ≠ ⊥) :
    ∃ S : Finset (Ideal R), (∀ J ∈ S, J ≠ ⊥ ∧ J ⊔ N = ⊤) ∧ ∀ I : Ideal R, I ≠ ⊥ →
      ∃ J ∈ S, ∃ a b : R, a ≠ 0 ∧ b ≠ 0 ∧ Ideal.span {a} * I = Ideal.span {b} * J := by
  classical
  have hr : ∀ c : ClassGroup R, ∃ expSymElim : (Ideal R)⁰, ClassGroup.mk0 expSymElim = c :=
    fun c => ClassGroup.mk0_surjective c
  choose expSymElim hI0 using hr
  have hk : ∀ c : ClassGroup R, ∃ (J : Ideal R) (a b : R), a ≠ 0 ∧ b ≠ 0 ∧ J ≠ ⊥ ∧
      Ideal.span {a} * (expSymElim c : Ideal R) = Ideal.span {b} * J ∧ J ⊔ N = ⊤ := by
    intro c
    refine aNeIdeal N _ ?_ inlInr
    have := nonZeroDivisors.coe_ne_zero (expSymElim c)
    rwa [Ideal.zero_eq_bot] at this
  choose J a b ha hb hJImpl he hcop using hk
  refine ⟨Finset.univ.image J, ?_, ?_⟩
  · intro LamAlgebraicNumbersCondition h
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp h
    exact ⟨hJImpl c, hcop c⟩
  · intro I hI
    have hI' : I ∈ (Ideal R)⁰ := mem_nonZeroDivisors_of_ne_zero (by rwa [Ideal.zero_eq_bot])
    obtain ⟨x, y, hx, hy, hxy⟩ :=
      ClassGroup.mk0_eq_mk0_iff.mp (hI0 (ClassGroup.mk0 ⟨I, hI'⟩)).symm
    refine ⟨J (ClassGroup.mk0 ⟨I, hI'⟩), Finset.mem_image_of_mem _ (Finset.mem_univ _),
      a (ClassGroup.mk0 ⟨I, hI'⟩) * x, y * b (ClassGroup.mk0 ⟨I, hI'⟩),
      mul_ne_zero (ha _) hx, mul_ne_zero hy (hb _), ?_⟩
    rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
      mul_assoc, hxy, mul_assoc, ← he]
    ring
theorem existsSubmoduleAlgebraMap (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) : ∃ T : Finset (Ideal (𝓞 K)),
    (∀ p ∈ T, p.IsMaximal ∧ ¬ m ≤ p ∧ ¬ IdealIsMaximalCondition K M p) ∧
    IdealSpanCondition_4 M (fun Q => Q.under (𝓞 K) ∈ T) ∧ IdealSpanCondition_4 K (· ∈ T) := by
  classical
  obtain ⟨intermediateFieldFrame, hR0Impl⟩ := finitePlaceIsUnramifiedIn (K := K) (M := M)
  have hPNeBot_2 : ∀ p ∈ intermediateFieldFrame, p ≠ ⊥ := fun p hp =>
    Ring.ne_bot_of_isMaximal_of_not_isField ((hR0Impl p).mp hp).1 (NumberField.RingOfIntegers.not_isField K)
  set SubfieldAlgebraicIndependent_2 : Ideal (𝓞 K) := m * ∏ p ∈ intermediateFieldFrame, p with extInProof_15
  have hBotDistinct_9 : SubfieldAlgebraicIndependent_2 ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot, extInProof_15]
    refine mul_ne_zero (by rwa [Ideal.zero_eq_bot]) ?_
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    rw [Ideal.zero_eq_bot]
    exact hPNeBot_2 p hp
  set isLeftIsRight : Ideal (𝓞 M) := SubfieldAlgebraicIndependent_2.map (algebraMap (𝓞 K) (𝓞 M)) with hNM
  have hNM0 : isLeftIsRight ≠ ⊥ := by
    rw [hNM, Ne, Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 M))]
    exact hBotDistinct_9
  obtain ⟨toFinsetInProof_3, hIdealDistinct_23, hIdealDistinct_22⟩ := idealDistinct SubfieldAlgebraicIndependent_2 hBotDistinct_9
  obtain ⟨MatrixCondition_3, hMatrixConditionIdealDistinct_2, hMatrixConditionIdealDistinct⟩ := idealDistinct isLeftIsRight hNM0
  have key : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ SubfieldAlgebraicIndependent_2 ≤ p → ¬ m ≤ p ∧ ¬ IdealIsMaximalCondition K M p :=
    fun p hp h => ⟨fun hm => h (le_trans Ideal.mul_le_left hm), fun hr => h (le_trans
      Ideal.mul_le_right (Ideal.dvd_iff_le.mp
        (Finset.dvd_prod_of_mem (fun q => q) ((hR0Impl p).mpr ⟨hp, hr⟩))))⟩
  refine ⟨toFinsetInProof_3.biUnion (fun J => (UniqueFactorizationMonoid.normalizedFactors J).toFinset) ∪
    MatrixCondition_3.biUnion (fun J => (UniqueFactorizationMonoid.normalizedFactors J).toFinset.image
      (fun Q => Q.under (𝓞 K))), ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · obtain ⟨J, hJImpl, hPolynomialMemJ⟩ := Finset.mem_biUnion.mp h
      rw [Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff (hIdealDistinct_23 J hJImpl).1] at hPolynomialMemJ
      have hp0 : p ≠ ⊥ := fun h0 => (hIdealDistinct_23 J hJImpl).1 (eq_bot_iff.mpr (h0 ▸ hPolynomialMemJ.2))
      have hmax : p.IsMaximal := hPolynomialMemJ.1.isMaximal hp0
      refine ⟨hmax, key p hmax fun hN => hmax.ne_top ?_⟩
      rw [eq_top_iff, ← (hIdealDistinct_23 J hJImpl).2]
      exact sup_le hPolynomialMemJ.2 hN
    · obtain ⟨J, hJImpl, hPolynomialMemJ⟩ := Finset.mem_biUnion.mp h
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hPolynomialMemJ
      rw [Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff (hMatrixConditionIdealDistinct_2 J hJImpl).1] at hQ
      have hAevalGtElim : Q ≠ ⊥ := fun h0 => (hMatrixConditionIdealDistinct_2 J hJImpl).1 (eq_bot_iff.mpr (h0 ▸ hQ.2))
      have hQmax : Q.IsMaximal := hQ.1.isMaximal hAevalGtElim
      have hmax : (Q.under (𝓞 K)).IsMaximal := Ideal.IsMaximal.under (𝓞 K) Q
      refine ⟨hmax, key _ hmax fun hN => hQmax.ne_top ?_⟩
      rw [eq_top_iff, ← (hMatrixConditionIdealDistinct_2 J hJImpl).2]
      refine sup_le hQ.2 ?_
      rw [hNM, Ideal.map_le_iff_le_comap]
      exact hN
  · intro I hI
    obtain ⟨J, hJImpl, a, b, ha, hb, he⟩ := hMatrixConditionIdealDistinct I hI
    refine ⟨J, a, b, ha, hb, (hMatrixConditionIdealDistinct_2 J hJImpl).1, he, fun Q hQ isCoprimeIdeal_4 => ?_⟩
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨J, hJImpl, Finset.mem_image.mpr ⟨Q, ?_, rfl⟩⟩)
    rw [Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff (hMatrixConditionIdealDistinct_2 J hJImpl).1]
    exact ⟨hQ.isPrime, isCoprimeIdeal_4⟩
  · intro I hI
    obtain ⟨J, hJImpl, a, b, ha, hb, he⟩ := hIdealDistinct_22 I hI
    refine ⟨J, a, b, ha, hb, (hIdealDistinct_23 J hJImpl).1, he, fun Q hQ isCoprimeIdeal_4 => ?_⟩
    refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨J, hJImpl, ?_⟩)
    rw [Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff (hIdealDistinct_23 J hJImpl).1]
    exact ⟨hQ.isPrime, isCoprimeIdeal_4⟩
end NormIndex
end ArtinReciprocity
end DeductionImpl
end
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/ArtinReciprocity/FinrankLocalIndex.lean
section
namespace DeductionImpl
namespace ArtinReciprocity
open NumberField NumberField.InfinitePlace
private lemma pNeBot_2 (K : Type) [Field K] [NumberField K] (p : Ideal (𝓞 K))
    (hp : p.IsMaximal) : p ≠ ⊥ :=
  Ring.ne_bot_of_isMaximal_of_not_isField hp (NumberField.RingOfIntegers.not_isField K)
private lemma boxIdentity_5 (K : Type) [Field K] [NumberField K] (m p : Ideal (𝓞 K)) (hm : m ≠ ⊥)
    (hp : p.IsMaximal) (k : ℕ) (hle : m ≤ p ^ k) : k ≤ NormIndex.finInf K m p := by
  have hp0 : p ≠ ⊥ := pNeBot_2 K p hp
  have hprime : Prime p := Ideal.prime_of_isPrime hp0 hp.isPrime
  have hdvd : p ^ k ∣ m := Ideal.dvd_iff_le.mpr hle
  have hle' : UniqueFactorizationMonoid.normalizedFactors (p ^ k) ≤
      UniqueFactorizationMonoid.normalizedFactors m :=
    (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      (pow_ne_zero _ hp0) hm).mp hdvd
  have hcountImpl := Multiset.count_le_of_le p hle'
  rw [UniqueFactorizationMonoid.normalizedFactors_pow,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hprime.irreducible, normalize_eq,
    Multiset.count_nsmul, Multiset.count_singleton_self, mul_one] at hcountImpl
  exact hcountImpl
theorem finrankLocalIndex : NumberFieldIsGaloisCondition_5 := by
  intro K M _ _ _ _ _ _ hcyc
  classical
  obtain ⟨R, hR⟩ := NormIndex.finitePlaceIsUnramifiedIn (K := K) (M := M)
  have hValueNonneg_22 : ∀ p ∈ R, ∃ κ : ℕ, ∀ k, κ ≤ k →
      Module.finrank K M / NormIndex.cardIdeal K M p ≤ NormIndex.localIndexImpl K M p k :=
    fun p hp => (NormIndex.finrankLeLocalIndex_2 hcyc p ((hR p).1 hp).1).1
  choose! κ hκ using hValueNonneg_22
  set κ' : Ideal (𝓞 K) → ℕ := fun p => max (κ p) 1 with hκ'
  set m₀ : Ideal (𝓞 K) := ∏ p ∈ R, p ^ κ' p with hm₀
  have hBotDistinct_4 : m₀ ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot, hm₀, Finset.prod_ne_zero_iff]
    intro p hp
    exact pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact pNeBot_2 K p ((hR p).1 hp).1)
  have hByIdentity_567 : ∀ p : Ideal (𝓞 K), p.IsMaximal → (m₀ ≤ p ↔ IdealIsMaximalCondition K M p) := by
    intro p hp
    constructor
    · intro hle
      obtain ⟨q, hq, hqp⟩ := (Ideal.IsPrime.prod_le hp.isPrime).mp hle
      have hqp' : q ≤ p := Ideal.IsPrime.le_of_pow_le (hP := hp.isPrime) hqp
      have hIsMaximalIdentity : q.IsMaximal := ((hR q).1 hq).1
      have : q = p := hIsMaximalIdentity.eq_of_le hp.ne_top hqp'
      subst this
      exact ((hR q).1 hq).2
    · intro isDedekindDomainHeightOneSpectrum_8
      have hValueEqZero_17 : p ∈ R := (hR p).2 ⟨hp, isDedekindDomainHeightOneSpectrum_8⟩
      calc m₀ ≤ p ^ κ' p := Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ hValueEqZero_17)
        _ ≤ p := Ideal.pow_le_self (by simp [hκ'])
  refine ⟨m₀, hBotDistinct_4, hByIdentity_567, fun m hm hle => ?_⟩
  obtain ⟨T, hT, hHqp_2, hHqp⟩ := NormIndex.existsSubmoduleAlgebraMap (M := M) m hm
  set S := T ∪ NormIndex.valueEqZero_7 K m with hSdef
  have isDedekindDomainHeightOneSpectrum_8 : ∀ p : Ideal (𝓞 K), p.IsMaximal → IdealIsMaximalCondition K M p → m ≤ p :=
    fun p hp hr => hle.trans ((hByIdentity_567 p hp).2 hr)
  have G := NormIndex.localIndexLeSubgroup m hm T (fun p hp => ⟨(hT p hp).1, (hT p hp).2.1⟩) isDedekindDomainHeightOneSpectrum_8 hHqp_2
  have hS : ∀ p ∈ S, p.IsMaximal := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact (hT p h).1
    · have hmem : p ∈ UniqueFactorizationMonoid.normalizedFactors m := Multiset.mem_toFinset.mp h
      have hpr : Prime p := UniqueFactorizationMonoid.prime_of_normalized_factor p hmem
      have hp0 : p ≠ ⊥ := by rw [← Ideal.zero_eq_bot]; exact hpr.ne_zero
      exact Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime hpr) hp0
  have derivationInProof_134 : NormIndex.IdealSpanCondition_4 K (· ∈ S) := by
    intro I hI
    obtain ⟨J, a, b, ha, hb, hJImpl, heq, hsupp⟩ := hHqp I hI
    exact ⟨J, a, b, ha, hb, hJImpl, heq, fun Q hQ isCoprimeIdeal_4 => Finset.mem_union_left _ (hsupp Q hQ isCoprimeIdeal_4)⟩
  have hByIdentity_430 : ∀ p : Ideal (𝓞 K), p.IsMaximal → IdealIsMaximalCondition K M p → p ∈ S := by
    intro p hp hr
    apply Finset.mem_union_right
    have h1 : 1 ≤ NormIndex.finInf K m p := boxIdentity_5 K m p hm hp 1 (by rw [pow_one]; exact isDedekindDomainHeightOneSpectrum_8 p hp hr)
    unfold NormIndex.valueEqZero_7
    rw [Multiset.mem_toFinset]
    exact Multiset.count_pos.mp h1
  have U := NormIndex.finrankBound_56 hcyc S hS derivationInProof_134 hByIdentity_430 (NormIndex.finInf K m)
  set n := Module.finrank K M with hn
  set Λ := ∏ p ∈ S, NormIndex.localIndexImpl K M p (NormIndex.finInf K m p) with hΛ
  set X := ∏ p ∈ S, n / NormIndex.cardIdeal K M p with hX
  set I := (NormIndex.subgroupInProof_39 K M S (NormIndex.finInf K m)).relIndex (NormIndex.subgroupInProof_31 K S) with hI
  set h := cardQuotInProof K M m with hh
  set r := (infinitePlaceIsReal_2 K M).card with hr
  have hCardEqMulLeMulLeft_2 : X ≤ Λ := by
    apply Finset.prod_le_prod
    · exact fun _ _ => Nat.zero_le _
    intro p hp
    by_cases hpr : IdealIsMaximalCondition K M p
    · have hValueEqZero_17 : p ∈ R := (hR p).2 ⟨hS p hp, hpr⟩
      apply hκ p hValueEqZero_17
      have h1 : κ p ≤ κ' p := le_max_left _ _
      have h2 : κ' p ≤ NormIndex.finInf K m p := by
        apply boxIdentity_5 K m p hm (hS p hp)
        exact hle.trans (Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ hValueEqZero_17))
      exact h1.trans h2
    · exact (NormIndex.finrankLeLocalIndex_2 hcyc p (hS p hp)).2 hpr _
  have hXPos : 0 < X := by
    apply Finset.prod_pos
    intro p hp
    obtain ⟨h1, h2⟩ := NormIndex.oneLeCardIdeal (M := M) p (hS p hp)
    exact Nat.div_pos h2 h1
  have hAddNeZero : 0 < 2 ^ r := pow_pos (by norm_num) _
  have hIdealEqPosOfNeZero_3 : 0 < I := by
    rcases Nat.eq_zero_or_pos I with h0 | h0
    · exfalso
      rw [h0, mul_zero] at G
      have : 0 < Λ * 2 ^ r := Nat.mul_pos (lt_of_lt_of_le hXPos hCardEqMulLeMulLeft_2) hAddNeZero
      omega
    · exact h0
  have key : n * I ≤ h * I :=
    calc n * I ≤ X * 2 ^ r := U
      _ ≤ Λ * 2 ^ r := Nat.mul_le_mul_right _ hCardEqMulLeMulLeft_2
      _ ≤ h * I := G
  exact Nat.le_of_mul_le_mul_right key hIdealEqPosOfNeZero_3
end ArtinReciprocity
end DeductionImpl
end
noncomputable section

namespace SignedIdealBridge

open NumberField Ideal UniqueFactorizationMonoid
open DeductionImpl.ArtinReciprocity
open DeductionImpl.ArtinReciprocity.AlgebraMapCondition_5
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L] {m : Ideal (𝓞 K)}

abbrev groupOfFinite (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (m : Ideal (𝓞 K)) [Finite (QuotientCarrier K L m)] :
    CommGroup (QuotientCarrier K L m) := by
  letI := isCancelMulQuotientCarrier K L m
  apply commGroupOfIsUnit
  intro x
  apply isUnit_iff_exists_inv.mpr
  have hinj : Function.Injective (fun y : QuotientCarrier K L m => x * y) := fun _ _ h => mul_left_cancel h
  exact Finite.surjective_of_injective hinj 1

def primeLabel (L : Type) [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (m I : Ideal (𝓞 K)) : QuotientCarrier K L m :=
  if h : I ≠ ⊥ ∧ IsCoprime I m then quotientCarrier_3 h else 1

def label (L : Type) [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (m I : Ideal (𝓞 K)) : QuotientCarrier K L m :=
  ((normalizedFactors I).map (primeLabel L m)).prod

theorem label_prime {P : Ideal (𝓞 K)} (hp : Prime P) :
    label L m P = primeLabel L m P := by
  unfold label
  rw [normalizedFactors_irreducible hp.irreducible, normalize_eq,
    Multiset.map_singleton, Multiset.prod_singleton]

theorem label_mul {I J : Ideal (𝓞 K)} (hi : I ≠ 0) (hj : J ≠ 0) :
    label L m (I*J) = label L m I * label L m J := by
  unfold label
  rw [normalizedFactors_mul hi hj, Multiset.map_add, Multiset.prod_add]

theorem label_good (I : Ideal (𝓞 K)) (h : I ≠ ⊥ ∧ IsCoprime I m) :
    label L m I = quotientCarrier_3 h := by
  revert h
  refine induction_on_prime I ?_ ?_ ?_
  · intro h
    exact (h.1 rfl).elim
  · intro J hj
    have he : J = ⊤ := Ideal.isUnit_iff.mp hj
    subst J
    intro h
    rw [show quotientCarrier_3 (M := L) h = 1 from quotientCarrier_2,
      ← Ideal.one_eq_top]
    simp only [label, normalizedFactors_one, Multiset.map_zero, Multiset.prod_zero]
  intro J P hj hp ih h
  have hJ : J ≠ ⊥ ∧ IsCoprime J m :=
    ⟨hj, h.2.of_isCoprime_of_dvd_left (dvd_mul_left J P)⟩
  have hP : P ≠ ⊥ ∧ IsCoprime P m :=
    ⟨hp.ne_zero, h.2.of_isCoprime_of_dvd_left (dvd_mul_right P J)⟩
  rw [label_mul hp.ne_zero hj, label_prime hp, ih hJ]
  unfold primeLabel
  rw [dif_pos hP]
  exact (quotientCarrier_4 hP hJ).symm

theorem onto : Function.Surjective (label L m) := by
  intro x
  obtain ⟨I, hi, rfl⟩ := quotientCarrierEqX x
  exact ⟨I, label_good I hi⟩

theorem signed {x : 𝓞 K} (h : EmbeddingOfIsRealCondition K L m x) :
    label L m (Ideal.span {x}) = 1 := by
  have hi := idealNeIsCoprime_2 h.1 h.2.1
  rw [label_good _ hi, ← quotientCarrier_2 (K := K) (M := L) (m := m)]
  apply (quotientCarrier_5 _ _).mpr
  refine ⟨1, x, 1, 1, oneNeZeroInProof_4 m, h, one_ne_zero, one_ne_zero,
    isCoprime_one_left, isCoprime_one_left, ?_⟩
  simp

theorem norm_eq_one {I : Ideal (𝓞 K)} (hi : I ≠ ⊥ ∧ IsCoprime I m)
    {J : Ideal (𝓞 L)} (hj : J ≠ ⊥)
    (hc : IsCoprime J (m.map (algebraMap (𝓞 K) (𝓞 L))))
    (he : Ideal.relNorm (𝓞 K) J = I) : label L m I = 1 := by
  rw [label_good I hi, ← quotientCarrier_2 (K := K) (M := L) (m := m)]
  apply (quotientCarrier_5 _ _).mpr
  refine ⟨1, 1, 1, J, oneNeZeroInProof_4 m, oneNeZeroInProof_4 m, one_ne_zero, hj,
    isCoprime_one_left, hc, ?_⟩
  simp [he]

end SignedIdealBridge
end

open NumberField
open DeductionImpl.ArtinReciprocity
open DeductionImpl.ArtinReciprocity.AlgebraMapCondition_5
open SignedIdealBridge
open scoped Classical

theorem prove : CyclicInputsNormmain.H1 := by
  intro K M _ _ _ _ _ _ hc
  obtain ⟨m₀,h0,hs,low⟩ := finrankLocalIndex K M hc
  refine ⟨m₀,h0,hs,?_⟩
  intro m hm he V s t
  have hl : Nat.card Gal(M/K) ≤ cardQuotInProof K M m := by
    rw [IsGalois.card_aut_eq_finrank]
    exact low m hm he
  letI : Finite (QuotientCarrier K M m) := by
    apply Nat.finite_of_card_ne_zero
    rw [cardIdentity_23]
    exact (Nat.card_pos.trans_le hl).ne'
  letI := groupOfFinite K M m
  refine ⟨QuotientCarrier K M m, inferInstance, inferInstance, label M m,
    ?_, onto, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cardIdentity_23]
    exact hl
  · rw [label, UniqueFactorizationMonoid.normalizedFactors_zero, Multiset.map_zero, Multiset.prod_zero]
  · rw [label, UniqueFactorizationMonoid.normalizedFactors_one, Multiset.map_zero, Multiset.prod_zero]
  · exact fun _ _ hi hj => label_mul hi hj
  · intro P hp hbad
    rw [label_prime hp]
    unfold primeLabel
    exact dif_neg fun h => hbad h.2
  · exact fun a ha => signed (K := K) (L := M) (m := m) (x := a) ha
  · intro J ht hn hc
    exact norm_eq_one ⟨hn, hc⟩ ht.1 ht.2 rfl
end CyclicInputsNormdirect

namespace CyclicInputsNormupper

/-
Alpöge–Anonymous–Claude Lean proofs: readable edition

Original source (the archives in original/, the Lean code derived from them in projects/, and the published
statements in statements/):
Copyright 2026 Levent Alpöge

Readable edition (renaming, edits, directory layout, tools), the explorer (explorer/), and the standalone statements
and bridges in further/ (whose definitions are copied from the original source; the bridges in
further/formal-conjectures/ also contain statements copied from Formal Conjectures,
https://github.com/google-deepmind/formal-conjectures, Apache License 2.0):
Copyright 2026 Andrew V. Sutherland

Licensed under the Apache License, Version 2.0 (see LICENSE). You may not use these files except in compliance
with the License. Unless required by applicable law or agreed to in writing, software distributed under the
License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
implied. See the License for the specific language governing permissions and limitations under the License.

The projects depend on Mathlib (https://github.com/leanprover-community/mathlib4), which is not included and is
licensed separately under the Apache License 2.0.
-/



/-!
# Upper bound for the order of a quotient of a narrow ray class group

The prime labels are trivial at primes of identity Frobenius.
No Artin symbol is assumed to factor through the ray quotient.
The argument uses only the convergence of the nonprincipal ray series,
even when their individual limits could vanish. Convergence bounds the
product above. A larger quotient would force divergence of that product.

This research draft assembles the common local counting, Mertens and
Euler estimates independently of the cyclic reciprocity input.
The last theorem is NormUpper.index_le. Its intended application is
the upper bound on A and X in normdiagram.H1.
Candidate parent SHA-256 c3c4dde511a42815ac54ccdcd470577668fe94b2609eb43c60be0eca1192edeb
-/

namespace NormUpper

open NumberField Filter UniqueFactorizationMonoid
open scoped Topology Classical

private theorem cancel :
  ∀ (I : Type) (s : ℕ → Finset I) (u : I → ℂ) (z : ℂ), z ≠ 1 →
    ∀ (f g : I → ℕ) (T : Finset ℕ) (v : ℕ → ℂ) (r C : ℝ), 0 ≤ C →
    (∀ n, ∀ i ∈ s n, f i ∈ T ∧ g i ∈ T ∧ v (f i) = u i ∧ v (g i) = z * u i) →
    (∀ n : ℕ, ∀ k ∈ T,
      |(((s n).filter (fun i => f i = k)).card : ℝ) -
        (((s n).filter (fun i => g i = k)).card : ℝ)| ≤ C * (n : ℝ)^r) →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ‖∑ i ∈ s n, u i‖ ≤ B * (n : ℝ)^r := by
  intro I s u z hz f g T v r C hC hlift hdiff
  let B := (C * ∑ k ∈ T, ‖v k‖) / ‖1 - z‖
  have hp : 0 < ‖1 - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz.symm)
  refine ⟨B, by unfold B; positivity, fun n => ?_⟩
  let d := fun (q : I → ℕ) k => (((s n).filter (fun i => q i = k)).card : ℝ)
  have fibre (q : I → ℕ) (h : ∀ i ∈ s n, q i ∈ T) :
      (∑ i ∈ s n, v (q i)) = ∑ k ∈ T, (d q k : ℂ) * v k := by
    simpa only [d, Finset.sum_const, nsmul_eq_mul, Complex.ofReal_natCast] using
      (Finset.sum_fiberwise_of_maps_to' h v).symm
  have hsum : (1 - z) * (∑ i ∈ s n, u i) =
      ∑ k ∈ T, ((d f k - d g k : ℝ) : ℂ) * v k := by
    have hf : (∑ i ∈ s n, u i) = ∑ i ∈ s n, v (f i) :=
      Finset.sum_congr rfl fun i hi => (hlift n i hi).2.2.1.symm
    have hg : (∑ i ∈ s n, z * u i) = ∑ i ∈ s n, v (g i) :=
      Finset.sum_congr rfl fun i hi => (hlift n i hi).2.2.2.symm
    rw [sub_mul, one_mul, Finset.mul_sum, hf, hg, fibre f (fun i hi => (hlift n i hi).1),
      fibre g (fun i hi => (hlift n i hi).2.1), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [Complex.ofReal_sub, sub_mul]
  unfold B
  rw [div_mul_eq_mul_div₀, le_div_iff₀' hp, ← norm_mul, hsum]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_right_comm C]
  exact mul_le_mul_of_nonneg_right (hdiff n k hk) (norm_nonneg _)

def Count : Prop :=
  ∀ (D : Type) [Field D] [NumberField D] (M : Ideal (𝓞 D)), M ≠ 0 →
    let good := fun I : Ideal (𝓞 D) => I ≠ 0 ∧
      ∀ P ∈ (normalizedFactors M).toFinset, ¬ P ∣ I
    let principal := fun x : 𝓞 D => x ≠ 0 ∧ x - 1 ∈ M ∧
      ∀ σ : D →+* ℝ, 0 < σ (x : D)
    let s := fun n : ℕ => ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset).filter good
    ∀ J, good J → ∃ (q : Ideal (𝓞 D) → ℕ) (T : Finset ℕ) (r C : ℝ),
      0 < r ∧ r < 1 ∧ 0 ≤ C ∧ (∀ I, good I → q I ∈ T) ∧
      (∀ I K, good I → good K → q I = q K →
        ∃ x y : 𝓞 D, principal x ∧ principal y ∧
          I * Ideal.span {x} = K * Ideal.span {y}) ∧
      ∀ n : ℕ, ∀ k ∈ T,
        |(((s n).filter (fun I => q I = k)).card : ℝ) -
          (((s n).filter (fun I => q (J*I) = k)).card : ℝ)| ≤ C * (n : ℝ)^r

def Restore : Prop :=
  ∀ (D : Type) [Field D] [NumberField D] (c : Ideal (𝓞 D) →*₀ ℂ), (∀ I, ‖c I‖ ≤ 1) →
    ∀ F : Finset (Ideal (𝓞 D)), (∀ P ∈ F, Prime P) →
    let s := fun n : ℕ => ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset).filter
      (fun I => I ≠ 0 ∧ ∀ P ∈ F, ¬ P ∣ I)
    ∀ r B : ℝ, 0 < r → r < 1 → 0 ≤ B →
    (∀ n : ℕ, ‖∑ I ∈ s n, c I‖ ≤ B * (n : ℝ)^r) →
    ∃ l : ℂ, Tendsto (fun n : ℕ =>
      ∑ I ∈ ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset), c I * (((I.absNorm : ℝ)⁻¹ : ℝ) : ℂ))
        atTop (𝓝 l)

def Boundary : Prop :=
  ∀ (D : Type) [Field D] [NumberField D] (u : Ideal (𝓞 D) → ℂ),
    ∀ (c : Ideal (𝓞 D) →*₀ ℂ), (∀ I, ‖c I‖ ≤ 1) →
    (∀ P : Ideal (𝓞 D), Prime P → c P = u P) →
    (∃ l : ℂ, Tendsto (fun n : ℕ =>
      ∑ I ∈ ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset), c I * (((I.absNorm : ℝ)⁻¹ : ℝ) : ℂ))
        atTop (𝓝 l)) →
      let z := fun (t : ℝ) (P : Ideal (𝓞 D)) =>
        u P *
          (((P.absNorm : ℝ)⁻¹ * Real.exp (-(t * Real.log P.absNorm)) : ℝ) : ℂ)
      ∃ l : ℂ, ∀ ε : ℝ, 0 < ε → ∃ A ∈ Set.Ioc (0 : ℝ) 1,
        ∀ b ∈ Set.Ioc (0 : ℝ) A, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc b A,
          ‖(∏ P ∈ ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset.filter Prime),
            (1 - z t P))⁻¹ - l‖ ≤ ε

def Mass : Prop :=
  ∀ (D E : Type) [Field D] [NumberField D] [Field E] [NumberField E]
    [Algebra D E] [IsGalois D E]
    (a : Ideal (𝓞 D) → Gal(E/D)),
    (∀ P : Ideal (𝓞 D), Prime P → ∃ Q : Ideal (𝓞 E),
        Q.IsMaximal ∧ Q.LiesOver P ∧ ∀ x : 𝓞 E, a P • x - x ^ P.absNorm ∈ Q) →
    let s := fun n : ℕ => ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset.filter Prime)
    let w := fun (t : ℝ) (P : Ideal (𝓞 D)) =>
      (P.absNorm : ℝ)⁻¹ * Real.exp (-(t * Real.log P.absNorm))
    ∃ C : ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop,
      (∑ P ∈ s n, w t P) - (Nat.card Gal(E/D) : ℝ) * (∑ P ∈ s n with a P = 1, w t P) ≤ C ∧
      (∑ P ∈ s n, (w t P)^2) ≤ C

namespace Classes

/-!
# Counting ideals by principal ray fibres

Choose for each ideal a complementary ideal whose product has a
totally positive generator congruent to one. Two resulting fibres
either coincide or are disjoint. The ordinary unit cone counts each
principal ideal with the torsion multiplicity. Its positive leading
term and the total ideal count then force finiteness, so no ray class
group construction is needed.
-/

open NumberField Filter
open scoped Classical Topology



open UniqueFactorizationMonoid

section

variable {D : Type} [Field D] [NumberField D]

private def good (M I : Ideal (𝓞 D)) : Prop :=
  I ≠ 0 ∧ ∀ P ∈ (normalizedFactors M).toFinset, ¬ P ∣ I

private def pos (M : Ideal (𝓞 D)) (x : 𝓞 D) : Prop :=
  x ≠ 0 ∧ x - 1 ∈ M ∧ ∀ σ : D →+* ℝ, 0 < σ (x : D)

private def ray (M I : Ideal (𝓞 D)) : Prop :=
  ∃ x, pos M x ∧ I = Ideal.span {x}

variable {M I J K A B : Ideal (𝓞 D)}

private lemma good_mul (hi : good M I) (hj : good M J) : good M (I*J) := by
  refine ⟨mul_ne_zero hi.1 hj.1, fun P hp hd => ?_⟩
  have h := prime_of_normalized_factor P (Multiset.mem_toFinset.mp hp)
  exact (h.dvd_or_dvd hd).elim (hi.2 P hp) (hj.2 P hp)

private lemma good_left (h : ray M (I*A)) : good M I := by
  obtain ⟨x, hx, he⟩ := h
  have h0 : I*A ≠ 0 := by
    rw [he]
    exact Ideal.span_singleton_eq_bot.not.mpr hx.1
  refine ⟨left_ne_zero_of_mul h0, fun P hp hd => ?_⟩
  have hP := prime_of_normalized_factor P (Multiset.mem_toFinset.mp hp)
  have hm : M ≤ P := Ideal.dvd_iff_le.mp
    (dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hp))
  have hxp : x ∈ P := by
    rw [← P.span_singleton_le_iff_mem, ← he]
    exact Ideal.dvd_iff_le.mp (dvd_mul_of_dvd_left hd A)
  exact (P.ne_top_iff_one.mp (Ideal.isPrime_of_prime hP).ne_top)
    (by simpa using P.sub_mem hxp (hm hx.2.1))

private lemma mul_ray (h : ray M I) (k : ray M J) : ray M (I*J) := by
  obtain ⟨x, hx, rfl⟩ := h
  obtain ⟨y, hy, rfl⟩ := k
  refine ⟨x*y, ⟨mul_ne_zero hx.1 hy.1, ?_, ?_⟩, Ideal.span_singleton_mul_span_singleton _ _⟩
  · rw [← Ideal.Quotient.mk_eq_one_iff_sub_mem, map_mul,
      (Ideal.Quotient.mk_eq_one_iff_sub_mem x).mpr hx.2.1,
      (Ideal.Quotient.mk_eq_one_iff_sub_mem y).mpr hy.2.1, one_mul]
  intro σ
  change 0 < σ ((x : D)*(y : D))
  rw [map_mul]
  exact mul_pos (hx.2.2 σ) (hy.2.2 σ)

private lemma cancel_ray (h : ray M I) (k : ray M (I*J)) : ray M J := by
  obtain ⟨x, hx, rfl⟩ := h
  obtain ⟨y, hy, he⟩ := k
  have hxy : x ∣ y := Ideal.span_singleton_le_span_singleton.mp
    (Ideal.dvd_iff_le.mp ⟨J, he.symm⟩)
  obtain ⟨z, rfl⟩ := hxy
  refine ⟨z, ⟨right_ne_zero_of_mul hy.1, ?_, ?_⟩,
    (Ideal.span_singleton_mul_right_inj hx.1).mp
      (he.trans (Ideal.span_singleton_mul_span_singleton _ _).symm)⟩
  · have hmod := (Ideal.Quotient.mk_eq_one_iff_sub_mem _).mpr hy.2.1
    rw [map_mul, (Ideal.Quotient.mk_eq_one_iff_sub_mem _).mpr hx.2.1, one_mul] at hmod
    exact (Ideal.Quotient.mk_eq_one_iff_sub_mem _).mp hmod
  intro σ
  have hp : 0 < σ ((x : D)*(z : D)) := hy.2.2 σ
  rw [map_mul] at hp
  exact pos_of_mul_pos_right hp (hx.2.2 σ).le

private lemma coincide (ha : ray M (I*A)) (hb : ray M (I*B)) (hk : ray M (K*A)) :
    ray M (K*B) := by
  apply cancel_ray ha
  rw [show I*A*(K*B) = I*B*(K*A) by ac_rfl]
  exact mul_ray hb hk

private lemma complement (hm : M ≠ 0) (h : good M I) :
    ∃ A, good M A ∧ ray M (I*A) := by
  have hcop : IsCoprime I M := by
    refine Ideal.coprime_of_no_prime_ge fun P hi hle hp => ?_
    have hne : P ≠ ⊥ := fun he => h.1 (le_bot_iff.mp (hi.trans he.le))
    have hP : P ∈ normalizedFactors M :=
      (UniqueFactorizationMonoid.mem_normalizedFactors_iff hm).mpr
        ⟨Ideal.prime_of_isPrime hne hp, Ideal.dvd_iff_le.mpr hle⟩
    exact h.2 P (Multiset.mem_toFinset.mpr hP) (Ideal.dvd_iff_le.mpr hi)
  have hex : ∃ x ∈ I, x ≠ 0 ∧ x - 1 ∈ M := by
    by_cases htop : M = ⊤
    · obtain ⟨x, hx, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.1
      exact ⟨x, hx, h0, by simp [htop]⟩
    obtain ⟨x, hx, y, hy, he⟩ := Ideal.isCoprime_iff_exists.mp hcop
    have h0 : x ≠ 0 := by
      intro hz
      rw [hz, zero_add] at he
      exact (M.ne_top_iff_one.mp htop) (he ▸ hy)
    exact ⟨x, hx, h0, by rw [← he]; simpa using M.neg_mem hy⟩
  obtain ⟨x, hx, h0, hm'⟩ := hex
  have hp : pos M (x*x) := by
    refine ⟨mul_ne_zero h0 h0, ?_, ?_⟩
    · rw [← Ideal.Quotient.mk_eq_one_iff_sub_mem, map_mul,
        (Ideal.Quotient.mk_eq_one_iff_sub_mem x).mpr hm', one_mul]
    intro σ
    change 0 < σ ((x : D)*(x : D))
    rw [map_mul, ← sq]
    exact sq_pos_of_ne_zero ((map_ne_zero σ).mpr (RingOfIntegers.coe_ne_zero_iff.mpr h0))
  have hd : I ∣ Ideal.span {x*x} :=
    Ideal.dvd_iff_le.mpr (I.span_singleton_le_iff_mem.mpr (I.mul_mem_left _ hx))
  obtain ⟨A, ha⟩ := hd
  have hia : ray M (I*A) := ⟨_, hp, ha.symm⟩
  exact ⟨A, good_left (show ray M (A*I) by rw [mul_comm]; exact hia), hia⟩

private lemma card_bound (D : Type) [Field D] [NumberField D] :
    ∃ B : ℝ, ∀ᶠ n : ℕ in atTop, (((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset).card : ℝ) ≤ B * n := by
  let s := fun n : ℕ => (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset
  have ht : Tendsto (fun n : ℕ => ((s n).card : ℝ) / n) atTop
      (𝓝 (dedekindZeta_residue D)) := by
    refine ((NumberField.Ideal.tendsto_norm_le_div_atTop D).comp
      tendsto_natCast_atTop_atTop).congr ?_
    intro n
    have hc : Nat.card {I : Ideal (𝓞 D) // I.absNorm ≤ n} = (s n).card := by
      rw [← Nat.card_eq_finsetCard]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun I => by simp [s])
    simp only [Function.comp_apply, Nat.cast_le, hc]
  refine ⟨dedekindZeta_residue D + 1, ?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds (lt_add_one _)), eventually_gt_atTop 0] with n hn hn0
  exact ((div_lt_iff₀ (Nat.cast_pos.mpr hn0)).mp hn).le

end

def H1 : Prop :=
  ∀ (D : Type) [Field D] [NumberField D] (M : Ideal (𝓞 D)), M ≠ 0 →
    let good := fun I : Ideal (𝓞 D) => I ≠ 0 ∧
      ∀ P ∈ (normalizedFactors M).toFinset, ¬ P ∣ I
    let principal := fun x : 𝓞 D => x ≠ 0 ∧ x - 1 ∈ M ∧
      ∀ σ : D →+* ℝ, 0 < σ (x : D)
    ∃ r L : ℝ, 0 < r ∧ r < 1 ∧ 0 < L ∧ ∀ A, good A →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
        |(Nat.card {x : 𝓞 D //
          x ∈ A ∧ mixedEmbedding D (x : D) ∈ mixedEmbedding.fundamentalCone D ∧
          (Ideal.span {x}).absNorm ≤ n * A.absNorm ∧
          ∃ u : (𝓞 D)ˣ, principal (x * u.val)} : ℝ) - L * n| ≤ C * (n : ℝ)^r

def H2 : Prop :=
  ∀ (D : Type) [Field D] [NumberField D] (A : Ideal (𝓞 D)), A ≠ 0 →
    ∀ (principal : 𝓞 D → Prop), (∀ x, principal x → x ≠ 0) → ∀ n : ℕ,
      (((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset).filter
        (fun I => ∃ x, principal x ∧ I*A = Ideal.span {x})).card * NumberField.Units.torsionOrder D =
        Nat.card {x : 𝓞 D //
          x ∈ A ∧ mixedEmbedding D (x : D) ∈ mixedEmbedding.fundamentalCone D ∧
          (Ideal.span {x}).absNorm ≤ n * A.absNorm ∧
          ∃ u : (𝓞 D)ˣ, principal (x * u.val)}

def H3 : Prop :=
  ∀ (I Y : Type) [DecidableEq Y] (s : ℕ → Finset I) (f g : I → Y) (t L r : ℝ),
    0 < t → 0 < L → r < 1 →
    (∃ B : ℝ, ∀ᶠ n : ℕ in atTop, ((s n).card : ℝ) ≤ B * n) →
    (∀ y : Y, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      |(((s n).filter (fun i => f i = y)).card : ℝ) * t - L * n| ≤ C * (n : ℝ)^r ∧
      |(((s n).filter (fun i => g i = y)).card : ℝ) * t - L * n| ≤ C * (n : ℝ)^r) →
    ∃ (q : Y → ℕ) (T : Finset ℕ) (C : ℝ), Function.Injective q ∧
      (∀ y, q y ∈ T) ∧ 0 ≤ C ∧ ∀ n : ℕ, ∀ k ∈ T,
        |(((s n).filter (fun i => q (f i) = k)).card : ℝ) -
          (((s n).filter (fun i => q (g i) = k)).card : ℝ)| ≤ C * (n : ℝ)^r

theorem main : H1 → H2 → H3 → Count := by
  intro lattice fibre uniform D _ _ M hm
  dsimp only
  intro J hj
  let box := fun n : ℕ => (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset
  let s := fun n => (box n).filter (fun I => I ≠ 0 ∧
    ∀ P ∈ (normalizedFactors M).toFinset, ¬ P ∣ I)
  obtain ⟨r, L, hr, hr1, hL, hgeo⟩ := lattice D M hm
  let t := (NumberField.Units.torsionOrder D : ℝ)
  have ht : 0 < t := Nat.cast_pos.mpr (NumberField.Units.torsionOrder_pos D)
  have hcount (B) (hb : good M B) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      |(((s n).filter (fun I => ray M (I*B))).card : ℝ) * t - L * n| ≤ C * (n : ℝ)^r := by
    obtain ⟨C, hC, h⟩ := hgeo B hb
    refine ⟨C, hC, fun n => ?_⟩
    have hs : (s n).filter (fun I => ray M (I*B)) =
        (box n).filter (fun I => ray M (I*B)) := by
      ext I
      simp only [s, Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, good_left h.2⟩, h.2⟩⟩
    rw [hs, show t = (NumberField.Units.torsionOrder D : ℝ) from rfl, ← Nat.cast_mul]
    have hf : ((box n).filter (fun I => ray M (I*B))).card *
        NumberField.Units.torsionOrder D = Nat.card {x : 𝓞 D //
          x ∈ B ∧ mixedEmbedding D (x : D) ∈ mixedEmbedding.fundamentalCone D ∧
          (Ideal.span {x}).absNorm ≤ n * B.absNorm ∧
          ∃ u : (𝓞 D)ˣ, pos M (x * u.val)} :=
      fibre D B hb.1 (pos M) (fun _ hx => hx.1) n
    rw [hf]
    exact h n
  let U := {I : Ideal (𝓞 D) // good M I}
  choose A hA hu using (fun I : U => complement hm I.property)
  let F := fun I : U => {K | ray M (K*A I)}
  let Y := Set.range F
  let rep := fun I => if h : good M I then (⟨I, h⟩ : U) else (⟨J, hj⟩ : U)
  let f := fun I => (⟨F (rep I), Set.mem_range_self _⟩ : Y)
  have key (I) (hi : good M I) : ray M (I*A (rep I)) := by
    have he : (rep I).val = I := by simp [rep, hi]
    have hh := hu (rep I)
    rw [he] at hh
    exact hh
  have test (I) (hi : good M I) (K : U) :
      f I = (⟨F K, Set.mem_range_self _⟩ : Y) ↔ ray M (I*A K) := by
    have hh := key I hi
    constructor
    · intro h
      have he : F (rep I) = F K := congrArg Subtype.val h
      exact (show I ∈ F K by rw [← he]; exact hh)
    · intro h
      apply Subtype.ext
      exact Set.ext fun T => ⟨coincide hh h, coincide h hh⟩
  let g := fun I => f (J*I)
  have hboth (y : Y) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      |(((s n).filter (fun I => f I = y)).card : ℝ) * t - L * n| ≤ C * (n : ℝ)^r ∧
      |(((s n).filter (fun I => g I = y)).card : ℝ) * t - L * n| ≤ C * (n : ℝ)^r := by
    rcases y with ⟨_, K, rfl⟩
    obtain ⟨C, hC, h⟩ := hcount (A K) (hA K)
    obtain ⟨B, hB, k⟩ := hcount (J*A K) (good_mul hj (hA K))
    refine ⟨max C B, le_max_of_le_left hC, fun n => ?_⟩
    have he : (s n).filter (fun I => f I = (⟨F K, Set.mem_range_self _⟩ : Y)) =
        (s n).filter (fun I => ray M (I*A K)) := by
      ext I
      simp only [s, Finset.mem_filter]
      exact and_congr_right fun hi => test I hi.2 K
    have he' : (s n).filter (fun I => g I = (⟨F K, Set.mem_range_self _⟩ : Y)) =
        (s n).filter (fun I => ray M (I*(J*A K))) := by
      ext I
      simp only [s, Finset.mem_filter]
      refine and_congr_right fun hi => ?_
      unfold g
      rw [test _ (good_mul hj hi.2) K,
        show J*I*A K = I*(J*A K) by ac_rfl]
    rw [he, he']
    exact ⟨(h n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
      (k n).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩
  obtain ⟨B, hB⟩ := card_bound D
  obtain ⟨q, T, C, hq, hT, hC, herr⟩ := uniform _ Y s f g t L r ht hL hr1
    ⟨B, hB.mono fun n hn => (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans hn⟩ hboth
  refine ⟨fun I => q (f I), T, r, C, hr, hr1, hC, fun I _ => hT _, ?_, herr⟩
  intro I K hi hk he
  obtain ⟨y, hy, hey⟩ := (test I hi (rep K)).mp (hq he)
  obtain ⟨x, hx, hex⟩ := key K hk
  refine ⟨x, y, hx, hy, ?_⟩
  rw [← hex, ← hey]
  ac_rfl

end Classes

namespace Geometry

/-!
# A signed cone and its translated ideal lattices

Dilate the cone by the degree root of the norm cutoff. The lattice
covolume contributes exactly the ideal norm. A boundary estimate of
order one less than the dimension gives a power saving, also in degree
one. Group the allowable sign and residue conditions only afterwards.
-/

open NumberField Filter
open scoped Classical Topology



open MeasureTheory NumberField.mixedEmbedding UniqueFactorizationMonoid
open scoped nonZeroDivisors Pointwise

def H1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (S : Set E), Bornology.IsBounded S → MeasurableSet S →
    (∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 1 ≤ t → ∃ T : Finset E,
      (T.card : ℝ) ≤ B * t^(Module.finrank ℝ E - 1) ∧
      ∀ x ∈ frontier S, ∃ y ∈ T, dist (t • x) y ≤ B) →
    ∀ (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (z : E),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t →
      let X := {x : E // x - z ∈ Λ ∧ x ∈ t • S}
      Finite X ∧ |(Nat.card X : ℝ) * ZLattice.covolume Λ μ -
        μ.real S * t^(Module.finrank ℝ E)| ≤ C * t^(Module.finrank ℝ E - 1)

def H2 : Prop :=
  ∀ (D : Type) [Field D] [NumberField D] (u : (𝓞 D)ˣ),
    ∃ S : Set (mixedEmbedding.mixedSpace D), Bornology.IsBounded S ∧
      MeasurableSet S ∧ 0 < volume.real S ∧
    (∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 1 ≤ t → ∃ T : Finset (mixedEmbedding.mixedSpace D),
      (T.card : ℝ) ≤ B * t^(Module.finrank ℝ (mixedEmbedding.mixedSpace D) - 1) ∧
      ∀ x ∈ frontier S, ∃ y ∈ T, dist (t • x) y ≤ B) ∧
    ∀ (x : 𝓞 D) (t : ℝ), 0 < t →
      (mixedEmbedding D (x : D) ∈ t • S ↔
        mixedEmbedding D (x : D) ∈ mixedEmbedding.fundamentalCone D ∧
        ((Ideal.span {x}).absNorm : ℝ) ≤ t^(Module.finrank ℚ D) ∧
        ∀ σ : D →+* ℝ, 0 < σ ((x : D) * (u.val : D)))

def H3 : Prop :=
  ∀ (D : Type) [Field D] [NumberField D] (r : ℝ), 0 < r →
    (∀ u : (𝓞 D)ˣ, ∃ L : ℝ, 0 < L ∧ ∀ J : Ideal (𝓞 D), J ≠ 0 →
      ∀ z : 𝓞 D, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
        let X := {x : 𝓞 D // x - z ∈ J ∧
          mixedEmbedding D (x : D) ∈ mixedEmbedding.fundamentalCone D ∧
          (Ideal.span {x}).absNorm ≤ n ∧
          ∀ σ : D →+* ℝ, 0 < σ ((x : D) * (u.val : D))}
        Finite X ∧ |(Nat.card X : ℝ) - L * n / J.absNorm| ≤ C * (n : ℝ)^r) →
    ∀ M : Ideal (𝓞 D), M ≠ 0 →
    let good := fun I : Ideal (𝓞 D) => I ≠ 0 ∧
      ∀ P ∈ (normalizedFactors M).toFinset, ¬ P ∣ I
    let principal := fun x : 𝓞 D => x ≠ 0 ∧ x - 1 ∈ M ∧
      ∀ σ : D →+* ℝ, 0 < σ (x : D)
    ∃ L : ℝ, 0 < L ∧ ∀ A, good A →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
        |(Nat.card {x : 𝓞 D //
          x ∈ A ∧ mixedEmbedding D (x : D) ∈ mixedEmbedding.fundamentalCone D ∧
          (Ideal.span {x}).absNorm ≤ n * A.absNorm ∧
          ∃ u : (𝓞 D)ˣ, principal (x * u.val)} : ℝ) - L * n| ≤ C * (n : ℝ)^r

theorem main : H1 → H2 → H3 → Classes.H1 := by
  intro estimate cone partition D _ _ M hm
  let d := Module.finrank ℚ D
  have hd : 0 < d := Module.finrank_pos
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  let b := (d : ℝ)⁻¹
  have hb : 0 < b := inv_pos.mpr hd'
  have hbd : b * (d : ℝ) = 1 := inv_mul_cancel₀ hd'.ne'
  let r := b * ((d-1 : ℕ) : ℝ) + b/2
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 1 := by
    unfold r
    rw [Nat.cast_sub hd, Nat.cast_one]
    linarith only [hb, hbd]
  refine ⟨r, ?_⟩
  have single : ∀ u : (𝓞 D)ˣ, ∃ L : ℝ, 0 < L ∧ ∀ J : Ideal (𝓞 D), J ≠ 0 →
      ∀ z : 𝓞 D, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
        let X := {x : 𝓞 D // x - z ∈ J ∧
          mixedEmbedding D (x : D) ∈ mixedEmbedding.fundamentalCone D ∧
          (Ideal.span {x}).absNorm ≤ n ∧
          ∀ σ : D →+* ℝ, 0 < σ ((x : D) * (u.val : D))}
        Finite X ∧ |(Nat.card X : ℝ) - L * n / J.absNorm| ≤ C * (n : ℝ)^r := by
    intro u
    obtain ⟨S, hS, hmeas, hv, hnet, hcone⟩ := cone D u
    let v := ZLattice.covolume (mixedEmbedding.integerLattice D) volume
    have hv' : 0 < v := ZLattice.covolume_pos _ _
    refine ⟨volume.real S / v, div_pos hv hv', ?_⟩
    intro J hj z
    let J' : (Ideal (𝓞 D))⁰ := ⟨J, mem_nonZeroDivisors_of_ne_zero hj⟩
    let Λ := idealLattice D (FractionalIdeal.mk0 D J')
    let e := (mixedEmbedding D).comp (algebraMap (𝓞 D) D)
    have hi : Function.Injective e := (mixedEmbedding_injective D).comp RingOfIntegers.coe_injective
    have mem (y : mixedSpace D) : y ∈ Λ ↔ ∃ x ∈ J, e x = y := by
      unfold Λ
      rw [mem_idealLattice]
      constructor
      · rintro ⟨a, ha, h⟩
        change a ∈ ((FractionalIdeal.mk0 D J').val : FractionalIdeal (𝓞 D)⁰ D) at ha
        rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal] at ha
        obtain ⟨x, hx, rfl⟩ := ha
        exact ⟨x, hx, h⟩
      · rintro ⟨x, hx, rfl⟩
        refine ⟨algebraMap (𝓞 D) D x, ?_, rfl⟩
        change algebraMap (𝓞 D) D x ∈
          ((FractionalIdeal.mk0 D J').val : FractionalIdeal (𝓞 D)⁰ D)
        rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal]
        exact ⟨x, hx, rfl⟩
    let c := ZLattice.covolume Λ volume
    have hc : 0 < c := ZLattice.covolume_pos _ _
    have hcv : c = (J.absNorm : ℝ) * v := by
      unfold c Λ v
      rw [covolume_idealLattice, covolume_integerLattice, FractionalIdeal.coe_mk0,
        FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast, mul_assoc] <;> rfl
    obtain ⟨C, hC, he⟩ := estimate _ volume S hS hmeas hnet Λ (e z)
    refine ⟨C / c, div_nonneg hC hc.le, ?_⟩
    intro n hn
    let X := {x : 𝓞 D // x - z ∈ J ∧
          mixedEmbedding D (x : D) ∈ mixedEmbedding.fundamentalCone D ∧
          (Ideal.span {x}).absNorm ≤ n ∧
          ∀ σ : D →+* ℝ, 0 < σ ((x : D) * (u.val : D))}
    let t := (n : ℝ)^b
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have ht : 1 ≤ t := Real.one_le_rpow hn1 hb.le
    have htn : t ^ d = (n : ℝ) := by
      rw [show t = (n : ℝ)^b from rfl, ← Real.rpow_mul_natCast (by positivity), hbd,
        Real.rpow_one]
    let Y := {y : mixedSpace D // y - e z ∈ Λ ∧ y ∈ t • S}
    have test (x : 𝓞 D) : e x ∈ t • S ↔
        e x ∈ fundamentalCone D ∧ (Ideal.span {x}).absNorm ≤ n ∧
        ∀ σ : D →+* ℝ, 0 < σ ((x : D) * (u.val : D)) := by
      rw [← Nat.cast_le (α := ℝ), ← htn]
      exact hcone x t (zero_lt_one.trans_le ht)
    let f : X → Y := fun x => ⟨e x.val, (mem _).mpr
      ⟨x.val-z, x.property.1, map_sub _ _ _⟩, (test _).mpr x.property.2⟩
    have hbij : Function.Bijective f := by
      refine ⟨fun x y h => Subtype.ext (hi (congrArg Subtype.val h)), ?_⟩
      rintro ⟨y, hy, hys⟩
      obtain ⟨a, ha, hea⟩ := (mem _).mp hy
      have hey : e (a+z) = y := by rw [map_add, hea, sub_add_cancel]
      exact ⟨⟨a+z, by simpa using ha, (test _).mp (by rw [hey]; exact hys)⟩, Subtype.ext hey⟩
    let F := Equiv.ofBijective f hbij
    obtain ⟨hfin, hest⟩ := he t ht
    letI : Finite Y := hfin
    refine ⟨Finite.of_injective f hbij.1, ?_⟩
    have hp : 0 < (J.absNorm : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hj))
    have hpow : t ^ (d - 1) ≤ (n : ℝ)^r := by
      unfold t
      rw [← Real.rpow_mul_natCast (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (le_add_of_nonneg_right (by positivity))
    rw [mixedEmbedding.finrank D] at hest
    change |(Nat.card X : ℝ) - volume.real S / v * n / J.absNorm| ≤ C / c * (n : ℝ)^r
    rw [div_mul_eq_mul_div₀ C ((n : ℝ)^r) c, le_div_iff₀ hc]
    refine le_trans ?_ (hest.trans (mul_le_mul_of_nonneg_left hpow hC))
    change _ ≤ |(Nat.card Y : ℝ) * c - volume.real S * t^d|
    apply le_of_eq
    rw [← Nat.card_congr F, htn, ← abs_of_pos hc, ← abs_mul, abs_of_pos hc, hcv]
    congr 1
    field_simp <;> ring
  obtain ⟨L, hL, h⟩ := partition D r hr single M hm
  exact ⟨L, hr, hr', hL, h⟩

end Geometry

namespace Cone

/-!
# Counting the generators of a ray-principal ideal

Each nonzero principal ideal has a generator in the ordinary unit
cone. Its remaining generators in that cone differ by precisely the
torsion units. This argument permits any restriction on the initial
generator, including congruences and real signs.
-/

open NumberField Filter
open scoped Classical Topology

open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open NumberField.Units

theorem proof : Classes.H2 := by
  intro D _ _ A hA principal hp n
  let S := ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset).filter
    (fun I => ∃ x, principal x ∧ I*A = Ideal.span {x})
  let X := {x : 𝓞 D //
    x ∈ A ∧ mixedEmbedding D (x : D) ∈ mixedEmbedding.fundamentalCone D ∧
    (Ideal.span {x}).absNorm ≤ n * A.absNorm ∧
    ∃ u : (𝓞 D)ˣ, principal (x * u.val)}
  let E := fun x : 𝓞 D => mixedEmbedding D (x : D)
  have unit (x : 𝓞 D) (u : (𝓞 D)ˣ) : E (x * u.val) = u • E x := by
    symm
    exact unit_smul_eq_iff_mul_eq.mpr (mul_comm u.val x)
  have span (x : 𝓞 D) (u : (𝓞 D)ˣ) : Ideal.span {x * u.val} = Ideal.span {x} :=
    (Ideal.span_singleton_eq_span_singleton.mpr (show Associated x (x * u.val) from ⟨u, rfl⟩)).symm
  have rep (I : S) : ∃ x : 𝓞 D, x ≠ 0 ∧ E x ∈ fundamentalCone D ∧
      Ideal.span {x} = I.val * A := by
    obtain ⟨y, hy, he⟩ := (Finset.mem_filter.mp I.property).2
    have h0 : E y ≠ 0 :=
      (map_ne_zero_iff (mixedEmbedding D) (mixedEmbedding_injective D)).mpr
        (RingOfIntegers.coe_ne_zero_iff.mpr (hp y hy))
    have hN : mixedEmbedding.norm (E y) ≠ 0 :=
      (mixedEmbedding.norm_eq_zero_iff' ⟨(y : D), rfl⟩).not.mpr h0
    obtain ⟨u, hu⟩ := exists_unit_smul_mem hN
    exact ⟨y * u.val, mul_ne_zero (hp y hy) u.ne_zero, by rw [unit]; exact hu,
      (span _ _).trans he.symm⟩
  choose x hx using rep
  have eq (I : S) (ζ : torsion D) :
      Ideal.span {x I * ζ.val.val} = I.val * A :=
    (span _ _).trans (hx I).2.2
  let F : S × torsion D → X := fun ⟨I, ζ⟩ => ⟨x I * ζ.val.val, by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← A.span_singleton_le_iff_mem, eq]
      exact Ideal.dvd_iff_le.mp (dvd_mul_left _ _)
    · change E (x I * ζ.val.val) ∈ fundamentalCone D
      rw [unit]
      exact torsion_smul_mem_of_mem (hx I).2.1 ζ.property
    · have hle : I.val.absNorm ≤ n := by simpa using (Finset.mem_filter.mp I.property).1
      rw [eq, map_mul]
      exact Nat.mul_le_mul_right _ hle
    · obtain ⟨y, hy, he⟩ := (Finset.mem_filter.mp I.property).2
      obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp ((eq I ζ).trans he)
      exact ⟨u, hu.symm ▸ hy⟩⟩
  have hinj : Function.Injective F := by
    rintro ⟨I, ζ⟩ ⟨J, ξ⟩ h
    have hxy : x I * ζ.val.val = x J * ξ.val.val := congrArg Subtype.val h
    have hIJ : I = J := by
      apply Subtype.ext
      apply mul_right_cancel₀ hA
      rw [← eq I ζ, ← eq J ξ, hxy]
    subst J
    have hz : ζ = ξ := Subtype.ext (Units.ext (mul_left_cancel₀ (hx I).1 hxy))
    rw [hz]
  have hsurj : Function.Surjective F := by
    rintro ⟨y, hy, hcone, hsize, u, hu⟩
    have hd : A ∣ Ideal.span {y} :=
      Ideal.dvd_iff_le.mpr (A.span_singleton_le_iff_mem.mpr hy)
    obtain ⟨I, he⟩ := hd
    have hi : I * A = Ideal.span {y} := (mul_comm _ _).trans he.symm
    have hle : I.absNorm ≤ n := by
      rw [← hi, map_mul] at hsize
      exact (mul_le_mul_iff_left₀
        (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hA))).mp hsize
    have hmem : I ∈ S :=
      Finset.mem_filter.mpr ⟨by simpa using hle, y * u.val, hu, hi.trans (span _ _).symm⟩
    let J : S := ⟨I, hmem⟩
    obtain ⟨v, hv⟩ := Ideal.span_singleton_eq_span_singleton.mp ((hx J).2.2.trans hi)
    have hv' : v ∈ torsion D := by
      apply (unit_smul_mem_iff_mem_torsion (hx J).2.1 v).mp
      rw [← unit, hv]
      exact hcone
    exact ⟨(J, ⟨v, hv'⟩), Subtype.ext hv⟩
  change S.card * torsionOrder D = Nat.card X
  rw [← Nat.card_eq_finsetCard, torsionOrder, ← Nat.card_prod]
  exact Nat.card_congr (Equiv.ofBijective F ⟨hinj, hsurj⟩)

end Cone

namespace FiniteClass

/-!
# Uniform discrepancy and finiteness of the classes

Each class has the same positive density while the total count is
at most linear. Compare an arbitrary finite set of classes with that
bound before choosing a uniform constant for all translates.
-/

open NumberField Filter
open scoped Classical Topology

theorem proof : Classes.H3 := by
  intro I Y _ s f g t L r ht hL hr hlinear hclass
  choose C hC h using hclass
  have hfin : Finite Y := by
    by_contra hnf
    letI : Infinite Y := ⟨hnf⟩
    obtain ⟨B, hB⟩ := hlinear
    obtain ⟨m, hm⟩ := exists_nat_gt ((B*t + 1) / L)
    obtain ⟨T, hT⟩ := Infinite.exists_subset_card_eq Y m
    have hbig : B*t + 1 < (T.card : ℝ) * L := by
      rw [hT]
      exact (div_lt_iff₀ hL).mp hm
    have htend : Tendsto (fun n : ℕ => (n : ℝ)^(1 - r)) atTop atTop :=
      (tendsto_rpow_atTop (sub_pos.mpr hr)).comp tendsto_natCast_atTop_atTop
    obtain ⟨n, hn, htotal, hsmall⟩ := ((eventually_gt_atTop 0).and
      (hB.and (htend.eventually (eventually_ge_atTop (∑ y ∈ T, C y))))).exists
    have hx : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hcost : (∑ y ∈ T, C y) * (n : ℝ)^r ≤ n := by
      refine (mul_le_mul_of_nonneg_right hsmall (by positivity : 0 ≤ (n : ℝ)^r)).trans_eq ?_
      change (n : ℝ)^(1-r) * (n : ℝ)^r = n
      rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]
    have hlow (y : Y) :
        L * n ≤ (((s n).filter (fun i => f i = y)).card : ℝ) * t + C y * (n : ℝ)^r := by
      linarith only [(abs_le.mp (h y n).1).1]
    have hsum := Finset.sum_le_sum (s := T) (fun y _ => hlow y)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.sum_mul, ← Nat.cast_sum, Finset.sum_card_fiberwise_eq_card_filter (s n) T f] at hsum
    have hsize : (((s n).filter (fun i => f i ∈ T)).card : ℝ) ≤ B * n :=
      (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans htotal
    linarith only [hsum, hcost, mul_le_mul_of_nonneg_right hsize ht.le,
      mul_lt_mul_of_pos_right hbig hx]
  letI := Fintype.ofFinite Y
  let q := fun y : Y => (Fintype.equivFin Y y).val
  have hq : Function.Injective q :=
    Fin.val_injective.comp (Fintype.equivFin Y).injective
  let K := ∑ y, C y
  have hK : 0 ≤ K := Finset.sum_nonneg fun y _ => hC y
  refine ⟨q, Finset.univ.image q, 2*K/t, hq,
    fun y => Finset.mem_image_of_mem q (Finset.mem_univ y), by positivity, ?_⟩
  intro n k hk
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hk
  simp only [hq.eq_iff]
  let a : ℝ := ((s n).filter (fun i => f i = y)).card
  let b : ℝ := ((s n).filter (fun i => g i = y)).card
  change |a - b| ≤ 2*K/t * (n : ℝ)^r
  have hcy : C y ≤ K :=
    Finset.single_le_sum (f := C) (fun j _ => hC j) (Finset.mem_univ y)
  rw [div_mul_eq_mul_div₀, le_div_iff₀ ht]
  calc
    |a - b| * t = |(a*t - L*n) - (b*t - L*n)| := by
      rw [sub_sub_sub_cancel_right, ← sub_mul, abs_mul, abs_of_pos ht]
    _ ≤ C y * (n : ℝ)^r + C y * (n : ℝ)^r :=
      (abs_sub _ _).trans (add_le_add (h y n).1 (h y n).2)
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right hcy (by positivity : 0 ≤ (n : ℝ)^r)]

end FiniteClass

namespace Cells

/-!
# A quantitative count from a bounded cover of the boundary

Tile the space by a fundamental domain of the lattice. A point and
the centre of its tile can differ in membership only close to the
boundary. Enlarging each ball of the prescribed cover by the radius
of a tile absorbs both possible discrepancies.
-/

open NumberField Filter
open scoped Classical Topology

open MeasureTheory MeasureTheory.Measure Set Metric Module ZSpan Bornology
open scoped Pointwise

namespace LatticeCells

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma crossing (V : Set E) {x y : E} {R : ℝ} (hd : dist x y ≤ R)
    (h : (x ∈ V ∧ y ∉ V) ∨ (x ∉ V ∧ y ∈ V)) :
    ∃ w ∈ frontier V, dist x w ≤ R := by
  by_contra hnone
  have point (w) (hw : w ∈ closedBall x R) (W : Set E)
      (he : frontier W = frontier V) (hh : w ∈ W) : w ∈ interior W := by
    by_contra h'
    exact hnone ⟨w, he ▸ (show w ∈ frontier W from ⟨subset_closure hh, h'⟩),
      (dist_comm x w).trans_le (mem_closedBall.mp hw)⟩
  have hx : x ∈ closedBall x R := mem_closedBall_self (dist_nonneg.trans hd)
  have hy : y ∈ closedBall x R := mem_closedBall.mpr ((dist_comm y x).trans_le hd)
  have cover : closedBall x R ⊆ interior V ∪ interior Vᶜ := by
    intro w hw
    by_cases hmem : w ∈ V
    · exact Or.inl (point w hw V rfl hmem)
    exact Or.inr (point w hw Vᶜ (frontier_compl V) hmem)
  have hp : (closedBall x R ∩ interior V).Nonempty ∧
      (closedBall x R ∩ interior Vᶜ).Nonempty := by
    rcases h with ⟨h, k⟩ | ⟨h, k⟩
    · exact ⟨⟨x, hx, point x hx _ rfl h⟩, ⟨y, hy, point y hy _ (frontier_compl V) k⟩⟩
    · exact ⟨⟨y, hy, point y hy _ rfl k⟩, ⟨x, hx, point x hx _ (frontier_compl V) h⟩⟩
  obtain ⟨w, _, ha, hb⟩ := (convex_closedBall x R).isPreconnected _ _
    isOpen_interior isOpen_interior cover hp.1 hp.2
  exact (show w ∉ V from interior_subset hb) (interior_subset ha)

private lemma finite_centres (V : Set E) (hV : IsBounded V)
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] (z : E) :
    {x : E | x - z ∈ Λ ∧ x ∈ V}.Finite := by
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  let W := (fun x => x-z) '' V
  have hb : IsBounded W := by
    obtain ⟨R, hr⟩ := hV.exists_norm_le
    refine isBounded_iff_forall_norm_le.mpr ⟨R + ‖z‖, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (norm_sub_le x z).trans (add_le_add (hr _ hx) le_rfl)
  have hc : IsClosed (Λ : Set E) := by
    change IsClosed (Λ.toAddSubgroup : Set E)
    exact AddSubgroup.isClosed_of_discrete
  have hf : (W ∩ (Λ : Set E)).Finite :=
    Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete hb hc
  exact Set.Finite.of_injOn (f := fun x => x-z) (t := W ∩ (Λ : Set E))
    (fun x hx => ⟨⟨x, hx.2, rfl⟩, hx.1⟩) (fun _ _ _ _ h => sub_left_inj.mp h) hf

variable [MeasurableSpace E] [BorelSpace E]

private lemma tiles (μ : Measure E) [μ.IsAddHaarMeasure]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (z : E) :
    ∃ R : ℝ, ∃ cell : E → Set E,
      (∀ x, ∃ a, a-z ∈ Λ ∧ x ∈ cell a) ∧
      (∀ x a, x ∈ cell a → dist x a ≤ R) ∧
      ∀ s : Finset E, (∀ a ∈ s, a-z ∈ Λ) →
        μ.real (⋃ a ∈ s, cell a) = (s.card : ℝ) * ZLattice.covolume Λ μ := by
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  let b := Free.chooseBasis ℤ Λ
  let F := fundamentalDomain (b.ofZLatticeBasis ℝ)
  have hF : IsBounded F := fundamentalDomain_isBounded _
  obtain ⟨R, hR⟩ := hF.exists_norm_le
  have unique (x : E) : ∃! l : Λ, l.val + x ∈ F := by
    have h : ∃! l : Submodule.span ℤ (Set.range (b.ofZLatticeBasis ℝ)), l.val + x ∈ F :=
      exist_unique_vadd_mem_fundamentalDomain (b.ofZLatticeBasis ℝ) x
    rw [b.ofZLatticeBasis_span ℝ] at h
    exact h
  let cell := fun a : E => (fun x => x-a) ⁻¹' F
  have hcell (a) : μ (cell a) = μ F := by
    simp only [cell, sub_eq_add_neg, measure_preimage_add_right]
  refine ⟨R, cell, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨l, hl, _⟩ := unique (x-z)
    refine ⟨z-l.val, by simpa using Λ.neg_mem l.property, ?_⟩
    change x - (z-l.val) ∈ F
    rw [show x - (z-l.val) = l.val + (x-z) by abel]
    exact hl
  · intro x a ha
    rw [dist_eq_norm]
    exact hR _ ha
  intro s hs
  have hd : Set.PairwiseDisjoint (↑s) cell := by
    intro a ha b hb hne
    apply Set.disjoint_left.mpr
    intro x hx hy
    let A : Λ := ⟨-(a-z), Λ.neg_mem (hs a ha)⟩
    let B : Λ := ⟨-(b-z), Λ.neg_mem (hs b hb)⟩
    have hA : A.val + (x-z) ∈ F := by
      rw [show A.val + (x-z) = x-a by unfold A; dsimp; abel]
      exact hx
    have hB : B.val + (x-z) ∈ F := by
      rw [show B.val + (x-z) = x-b by unfold B; dsimp; abel]
      exact hy
    have he : -(a-z) = -(b-z) := congrArg Subtype.val ((unique (x-z)).unique hA hB)
    exact hne (sub_left_inj.mp (neg_injective he))
  have hm (a) : MeasurableSet (cell a) :=
    (fundamentalDomain_measurableSet _).preimage (by fun_prop)
  rw [measureReal_biUnion_finset hd (fun a _ => hm a)
    (fun a _ => by rw [hcell]; exact hF.measure_lt_top.ne),
    ZLattice.covolume_eq_measure_fundamentalDomain Λ μ (ZLattice.isAddFundamentalDomain b μ)]
  simp only [measureReal_def, hcell, Finset.sum_const, nsmul_eq_mul] <;> rfl

end LatticeCells

open LatticeCells

theorem proof : Geometry.H1 := by
  intro E _ _ _ _ _ μ _ S hS _ hcover Λ _ _ z
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨B, hB, hnet⟩ := hcover
  obtain ⟨R, cell, cover, close, sum⟩ := tiles μ Λ z
  let V₀ := μ.real (closedBall (0 : E) (R+B))
  have hv : 0 ≤ V₀ := measureReal_nonneg
  refine ⟨B * V₀, mul_nonneg hB hv, ?_⟩
  intro t ht
  let V := t • S
  have hV : IsBounded V := hS.smul₀ t
  let P := {x : E | x-z ∈ Λ ∧ x ∈ V}
  have hf : P.Finite := finite_centres V hV Λ z
  let s := hf.toFinset
  have mem (a) : a ∈ s ↔ a-z ∈ Λ ∧ a ∈ V := hf.mem_toFinset
  let U := ⋃ a ∈ s, cell a
  have hU : IsBounded U := by
    apply (isBounded_biUnion_finset _).mpr
    intro a _
    exact (isBounded_closedBall (x := a) (r := R)).subset
      (fun x hx => mem_closedBall.mpr (close x a hx))
  obtain ⟨T, hT, hnear⟩ := hnet t ht
  let W := ⋃ a ∈ T, closedBall a (R+B)
  have hW : IsBounded W :=
    (isBounded_biUnion_finset _).mpr fun _ _ => isBounded_closedBall
  have hcost : μ.real W ≤ B * V₀ * t^(Module.finrank ℝ E - 1) := by
    refine (measureReal_biUnion_finset_le T (fun a => closedBall a (R+B))).trans ?_
    have he : (∑ a ∈ T, μ.real (closedBall a (R+B))) = T.card * V₀ := by
      simp only [addHaar_real_closedBall_center μ _ (R+B), Finset.sum_const, nsmul_eq_mul] <;> rfl
    rw [he, mul_right_comm B]
    exact mul_le_mul_of_nonneg_right hT hv
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have boundary : t • frontier S = frontier V :=
    (Homeomorph.smulOfNeZero t ht0.ne').image_frontier S
  have cross (x a : E) (h : x ∈ cell a) (hm : (x ∈ V ∧ a ∉ V) ∨ (x ∉ V ∧ a ∈ V)) :
      x ∈ W := by
    obtain ⟨w, hw, hw'⟩ := crossing V (close x a h) hm
    rw [← boundary] at hw
    obtain ⟨y, hy, rfl⟩ := hw
    obtain ⟨b, hb, hby⟩ := hnear y hy
    exact mem_iUnion₂.mpr ⟨b, hb,
      mem_closedBall.mpr ((dist_triangle _ _ _).trans (add_le_add hw' hby))⟩
  have huv : U ⊆ V ∪ W := by
    intro x hx
    obtain ⟨a, ha, h⟩ := mem_iUnion₂.mp hx
    by_cases hv : x ∈ V
    · exact Or.inl hv
    exact Or.inr (cross x a h (Or.inr ⟨hv, ((mem a).mp ha).2⟩))
  have hvu : V ⊆ U ∪ W := by
    intro x hx
    obtain ⟨a, ha, h⟩ := cover x
    by_cases hv : a ∈ V
    · exact Or.inl (mem_iUnion₂.mpr ⟨a, (mem a).mpr ⟨ha, hv⟩, h⟩)
    exact Or.inr (cross x a h (Or.inl ⟨hx, hv⟩))
  have hu : μ.real U ≤ μ.real V + μ.real W :=
    (measureReal_mono huv (hV.union hW).measure_lt_top.ne).trans (measureReal_union_le _ _)
  have hv' : μ.real V ≤ μ.real U + μ.real W :=
    (measureReal_mono hvu (hU.union hW).measure_lt_top.ne).trans (measureReal_union_le _ _)
  have hdiff : |μ.real U - μ.real V| ≤ μ.real W :=
    abs_le.mpr ⟨by linarith only [hv'], by linarith only [hu]⟩
  have he : μ.real V = μ.real S * t^(Module.finrank ℝ E) := by
    rw [measureReal_def, measureReal_def, show V = t • S from rfl,
      addHaar_smul_of_nonneg μ ht0.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg ht0.le _), mul_comm]
  have hc : Nat.card P = s.card := Nat.card_eq_card_finite_toFinset hf
  refine ⟨hf.to_subtype, ?_⟩
  change |(Nat.card P : ℝ) * ZLattice.covolume Λ μ -
    μ.real S * t^(Module.finrank ℝ E)| ≤ _
  rw [hc, ← sum s (fun a ha => ((mem a).mp ha).1), ← he]
  exact hdiff.trans hcost

end Cells

namespace Shape

/-!
# A quantitative boundary cover of the signed unit cone

Use the exponential coordinates of the ordinary unit cone. Replace
the unbounded radial logarithm by the radius, and add one bounded angle
for each complex place. Boundary points lie on the images of cube faces.
Rounding only the free coordinates costs one power less than the full
dimension.
-/

open NumberField Filter
open scoped Classical Topology

open MeasureTheory Set NumberField.InfinitePlace NumberField.Units
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open NumberField.Units.dirichletUnitTheorem
open scoped Pointwise NNReal Real

namespace ConeGrid

private lemma grid {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) (F : (ι → ℝ) → E) (hc : ContDiff ℝ 1 F)
    (hs : ∀ x ∈ frontier S, ∃ a ∈ Icc (0 : ι → ℝ) 1, F a = x ∧ ∃ i, a i = 0 ∨ a i = 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 1 ≤ t → ∃ T : Finset E,
      (T.card : ℝ) ≤ B * t^(Fintype.card ι - 1) ∧
      ∀ x ∈ frontier S, ∃ y ∈ T, dist (t • x) y ≤ B := by
  let d := Fintype.card ι
  obtain ⟨K, hk⟩ := hc.contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_Icc (0 : ι → ℝ) 1) isCompact_Icc
  let B := max (d * (2 : ℝ) * 3^(d-1)) (K : ℝ)
  refine ⟨B, le_max_of_le_right K.coe_nonneg, fun t ht => ?_⟩
  let n := ⌈t⌉₊
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have htn : t ≤ (n : ℝ) := Nat.le_ceil _
  have hn : 0 < (n : ℝ) := ht0.trans_le htn
  let A := Σ i : ι, Bool × ({j : ι // j ≠ i} → Fin (n+1))
  let X := fun (a : A) (j : ι) =>
    if h : j = a.1 then (if a.2.1 then (1 : ℝ) else 0)
    else ((a.2.2 ⟨j,h⟩).val : ℝ) / n
  have mem (a : A) : X a ∈ Icc (0 : ι → ℝ) 1 := by
    constructor
    · intro j
      change 0 ≤ X a j
      unfold X
      split_ifs <;> positivity
    intro j
    change X a j ≤ 1
    unfold X
    split_ifs
    · exact le_rfl
    · exact zero_le_one
    · apply (div_le_one hn).mpr
      exact Nat.cast_le.mpr (Nat.le_of_lt_succ (Fin.isLt _))
  let Y := fun a => t • F (X a)
  refine ⟨Finset.univ.image Y, ?_, ?_⟩
  · have hcard (i : ι) : Fintype.card {j : ι // j ≠ i} = d - 1 := by
      rw [Fintype.card_subtype_compl (fun j => j = i), Fintype.card_subtype_eq]
    have hA : Fintype.card A = d * (2 * (n+1)^(d-1)) := by
      simp only [A, Fintype.card_sigma, Fintype.card_prod, Fintype.card_bool,
        Fintype.card_fun, Fintype.card_fin, hcard, Finset.sum_const, Finset.card_univ,
        smul_eq_mul] <;> rfl
    have hle := Finset.card_image_le (s := Finset.univ) (f := Y)
    rw [Finset.card_univ, hA] at hle
    have hn3 : (n : ℝ) + 1 ≤ 3*t := by
      have hlt : (n : ℝ) < t + 1 := Nat.ceil_lt_add_one ht0.le
      linarith
    refine (Nat.cast_le (α := ℝ)).mpr hle |>.trans ?_
    push_cast
    calc
      _ ≤ d * (2 * (3*t)^(d-1)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn3 _) (by norm_num))
          (Nat.cast_nonneg _)
      _ = (d * 2 * 3^(d-1) : ℝ) * t^(d-1) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  intro x hx
  obtain ⟨a, ha, rfl, i, hi⟩ := hs x hx
  have lo (j) : 0 ≤ a j := ha.1 j
  have up (j) : a j ≤ 1 := ha.2 j
  let k := fun j => ⌊a j * (n : ℝ)⌋₊
  have kle (j) : (k j : ℝ) ≤ a j * n :=
    Nat.floor_le (mul_nonneg (lo j) hn.le)
  have kn (j) : k j ≤ n :=
    Nat.cast_le.mp ((kle j).trans (mul_le_of_le_one_left hn.le (up j)))
  let q : A := ⟨i, decide (a i = 1), fun j => ⟨k j, Nat.lt_succ_of_le (kn j)⟩⟩
  have hdist : dist a (X q) ≤ 1 / (n : ℝ) := by
    refine (dist_pi_le_iff (by positivity)).mpr fun j => ?_
    by_cases hij : j = i
    · subst j
      have he : X q i = a i := by rcases hi with he | he <;> simp [X, q, he]
      rw [he, dist_self]
      exact by positivity
    have he : X q j = (k j : ℝ) / n := by simp [X, q, hij]
    rw [he, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hn).mpr (kle j))),
      sub_le_iff_le_add, ← add_div, le_div_iff₀ hn, add_comm]
    exact (Nat.lt_floor_add_one _).le
  refine ⟨Y q, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
  unfold Y
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos ht0]
  have hle := (hk.dist_le_mul _ ha _ (mem q)).trans
    (mul_le_mul_of_nonneg_left hdist K.coe_nonneg)
  refine (mul_le_mul_of_nonneg_left hle ht0.le).trans ?_
  calc
    _ = (K : ℝ) * (t / n) := by ring
    _ ≤ K := mul_le_of_le_one_right K.coe_nonneg ((div_le_one hn).mpr htn)
    _ ≤ B := le_max_right _ _

private abbrev RealIndex (D : Type) [Field D] := {w : InfinitePlace D // IsReal w}
private abbrev ComplexIndex (D : Type) [Field D] := {w : InfinitePlace D // IsComplex w}
private abbrev Index (D : Type) [Field D] := InfinitePlace D ⊕ ComplexIndex D

variable {D : Type} [Field D] [NumberField D]

private noncomputable def realVal (u : (𝓞 D)ˣ) (w : RealIndex D) :=
  embedding_of_isReal w.property (u.val : D)

private lemma real_ne (u : (𝓞 D)ˣ) (w : RealIndex D) : realVal u w ≠ 0 :=
  (map_ne_zero (embedding_of_isReal w.property)).mpr
    (RingOfIntegers.coe_ne_zero_iff.mpr u.ne_zero)

private noncomputable def orthant (u : (𝓞 D)ˣ) : Set (mixedSpace D) :=
  {x | ∀ w : RealIndex D, 0 < x.1 w * realVal u w}

private lemma open_orthant (u : (𝓞 D)ˣ) : IsOpen (orthant u) := by
  unfold orthant
  rw [Set.setOf_forall]
  exact isOpen_iInter_of_finite fun w =>
    isOpen_lt continuous_const (((continuous_apply w).comp continuous_fst).mul continuous_const)

private lemma mem_orthant (u : (𝓞 D)ˣ) (x : D) :
    mixedEmbedding D x ∈ orthant u ↔ ∀ σ : D →+* ℝ, 0 < σ (x * (u.val : D)) := by
  constructor
  · intro h σ
    let φ := Complex.ofRealHom.comp σ
    have hr : ComplexEmbedding.IsReal φ := by
      rw [ComplexEmbedding.isReal_iff]
      ext1 y
      simp [φ]
    let w : RealIndex D := ⟨InfinitePlace.mk φ, isReal_mk_iff.mpr hr⟩
    have hw : embedding_of_isReal w.property = σ := by
      ext1 y
      apply Complex.ofReal_injective
      rw [embedding_of_isReal_apply]
      exact RingHom.congr_fun (embedding_mk_eq_of_isReal hr) y
    have ho := h w
    rw [mixedEmbedding_apply_isReal, realVal, hw] at ho
    rw [map_mul]
    exact ho
  · intro h w
    rw [mixedEmbedding_apply_isReal, realVal, ← map_mul]
    exact h _

private lemma scale_orthant (u : (𝓞 D)ˣ) (x : mixedSpace D)
    (t : ℝ) (ht : 0 < t) : t • x ∈ orthant u ↔ x ∈ orthant u := by
  refine forall_congr' fun w => ?_
  change 0 < (t * x.1 w) * realVal u w ↔ _
  rw [mul_assoc, mul_pos_iff_of_pos_left ht]

private lemma shape (u : (𝓞 D)ˣ) (x : 𝓞 D) (t : ℝ) (ht : 0 < t) :
    mixedEmbedding D (x : D) ∈ t • (normLeOne D ∩ orthant u) ↔
      mixedEmbedding D (x : D) ∈ fundamentalCone D ∧
      ((Ideal.span {x}).absNorm : ℝ) ≤ t^(Module.finrank ℚ D) ∧
      ∀ σ : D →+* ℝ, 0 < σ ((x : D) * (u.val : D)) := by
  have hN : ((Ideal.span {x}).absNorm : ℝ) =
      mixedEmbedding.norm (mixedEmbedding D (x : D)) := by
    rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, ← Rat.cast_intCast,
      Int.cast_abs, Algebra.coe_norm_int, ← norm_eq_norm]
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne', mem_inter_iff, mem_normLeOne,
    fundamentalCone.smul_mem_iff_mem (inv_ne_zero ht.ne'), scale_orthant u _ _ (inv_pos.mpr ht),
    mem_orthant, mixedEmbedding.norm_smul, abs_of_pos (inv_pos.mpr ht), inv_pow, hN,
    inv_mul_le_iff₀ (pow_pos ht _), mul_one, and_assoc]

private noncomputable def signed (u : (𝓞 D)ˣ) (w : RealIndex D) (r : ℝ) :=
  if 0 < realVal u w then r else -r

private lemma inside (u : (𝓞 D)ˣ) :
    (interior (normLeOne D ∩ orthant u)).Nonempty := by
  let v : realSpace D := fun w => if w = w₀ then -1 else 1/2
  have hv : v ∈ interior (paramSet D) := by
    rw [interior_paramSet, Set.mem_univ_pi]
    intro w
    by_cases hw : w = w₀ <;> simp [v, hw] <;> norm_num
  let x : mixedSpace D :=
    (fun w => signed u w (expMapBasis v w.val), fun w => (expMapBasis v w.val : ℂ))
  have hx : normAtAllPlaces x = expMapBasis v := by
    ext w
    rw [normAtAllPlaces_apply]
    rcases w.isReal_or_isComplex with h | h
    · rw [normAtPlace_apply_of_isReal h]
      change ‖signed u _ (expMapBasis v w)‖ = _
      unfold signed
      split <;> simp [Real.norm_eq_abs, abs_of_pos (expMapBasis_pos v w)]
    · rw [normAtPlace_apply_of_isComplex h]
      change ‖(expMapBasis v w : ℂ)‖ = _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (expMapBasis_pos v w)]
  refine ⟨x, ?_⟩
  rw [interior_inter, (open_orthant u).interior_eq]
  refine ⟨subset_interior_normLeOne D ⟨v, hv, hx.symm⟩, ?_⟩
  intro w
  change 0 < signed u w (expMapBasis v w.val) * realVal u w
  unfold signed
  split
  · exact mul_pos (expMapBasis_pos _ _) (by assumption)
  · exact mul_pos_of_neg_of_neg (neg_neg_of_pos (expMapBasis_pos _ _))
      (lt_of_le_of_ne (le_of_not_gt (by assumption)) (real_ne _ _))

private noncomputable def logs (a : Index D → ℝ) : realSpace D :=
  fun w => if w = w₀ then 0 else a (.inl w)

private noncomputable def radius (a : Index D → ℝ) (w : InfinitePlace D) :=
  a (.inl w₀) * expMapBasis (logs a) w

private noncomputable def chart (u : (𝓞 D)ˣ) (a : Index D → ℝ) : mixedSpace D :=
  (fun w => signed u w (radius a w.val),
   fun w => (radius a w.val : ℂ) *
    Complex.exp (((2 * π * a (.inr w) - π : ℝ) : ℂ) * Complex.I))

private lemma smooth (u : (𝓞 D)ˣ) : ContDiff ℝ 1 (chart u) := by
  have hlog : ContDiff ℝ 1 (logs (D := D)) := by
    rw [contDiff_pi]
    intro w
    by_cases hw : w = w₀ <;> simp only [logs, hw, ↓reduceIte] <;> fun_prop
  let A := (completeBasis D).equivFunL.symm
  have ha : ContDiff ℝ 1 (fun a => A (logs a)) := A.contDiff.comp hlog
  have hr (w : InfinitePlace D) : ContDiff ℝ 1 (fun a => radius a w) := by
    change ContDiff ℝ 1 (fun a : Index D → ℝ =>
      a (.inl w₀) * Real.exp ((w.mult : ℝ)⁻¹ * A (logs a) w))
    have hw := (contDiff_pi.mp ha) w
    exact (by fun_prop : ContDiff ℝ 1 (fun a : Index D → ℝ => a (.inl w₀))).mul
      (contDiff_const.mul hw).exp
  unfold chart
  refine ContDiff.prodMk (contDiff_pi.mpr ?_) (contDiff_pi.mpr ?_)
  · intro w
    by_cases h : 0 < realVal u w
    · simpa only [signed, h, ↓reduceIte] using hr w.val
    · simpa only [signed, h, ↓reduceIte] using (hr w.val).neg
  intro w
  have hθ : ContDiff ℝ 1 (fun a : Index D → ℝ => 2 * π * a (.inr w) - π) := by fun_prop
  exact (Complex.ofRealCLM.contDiff.comp (hr w.val)).mul
    (((Complex.ofRealCLM.contDiff.comp hθ).mul contDiff_const).cexp)

private noncomputable def angle (x : ℂ) : ℝ := (x.arg + π) / (2*π)

private lemma angle_bounds (x : ℂ) : angle x ∈ Icc (0 : ℝ) 1 := by
  unfold angle
  constructor
  · exact div_nonneg (by linarith [Complex.neg_pi_lt_arg x]) (by positivity)
  rw [div_le_one (by positivity : 0 < 2*π)]
  linarith [Complex.arg_le_pi x]

private noncomputable def coords (v : realSpace D) (x : mixedSpace D) : Index D → ℝ :=
  Sum.elim (fun w => if w = w₀ then Real.exp (v w₀) else v w)
    (fun w => angle (x.2 w))

private lemma coords_mem {v : realSpace D} (hv : v ∈ closure (paramSet D)) (x : mixedSpace D) :
    coords v x ∈ Icc (0 : Index D → ℝ) 1 := by
  rw [closure_paramSet, Set.mem_univ_pi] at hv
  have h (i) : coords v x i ∈ Icc (0 : ℝ) 1 := by
    cases i with
    | inl w =>
      by_cases hw : w = w₀
      · have h0 : v w₀ ≤ 0 := by simpa using hv w₀
        simpa only [coords, Sum.elim_inl, hw, ↓reduceIte] using
          (show Real.exp (v w₀) ∈ Icc (0 : ℝ) 1 from
            ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr h0⟩)
      simpa only [coords, Sum.elim_inl, hw, ↓reduceIte] using hv w
    | inr w => exact angle_bounds _
  exact ⟨fun i => (h i).1, fun i => (h i).2⟩

private lemma decode (u : (𝓞 D)ˣ) {v : realSpace D} {x : mixedSpace D}
    (hx : x ∈ orthant u) (he : expMapBasis v = normAtAllPlaces x) :
    chart u (coords v x) = x := by
  have hl : logs (coords v x) = fun i => if i = w₀ then 0 else v i := by
    funext w
    by_cases hw : w = w₀ <;> simp [logs, coords, hw]
  have h (w) : radius (coords v x) w = normAtPlace w x := by
    rw [radius, hl]
    have h0 : coords v x (.inl w₀) = Real.exp (v w₀) := by simp [coords]
    rw [h0]
    have eq := congrFun ((expMapBasis_apply'' v).symm.trans he) w
    exact eq
  apply Prod.ext
  · funext w
    change signed u w (radius (coords v x) w.val) = x.1 w
    rw [h, normAtPlace_apply_of_isReal w.property, Real.norm_eq_abs, signed]
    split
    · exact abs_of_pos (pos_of_mul_pos_left (hx w) (by positivity))
    rw [abs_of_neg (neg_of_mul_pos_left (hx w) (le_of_not_gt (by assumption))), neg_neg]
  · funext w
    change (radius (coords v x) w.val : ℂ) *
      Complex.exp (((2 * π * angle (x.2 w) - π : ℝ) : ℂ) * Complex.I) = x.2 w
    rw [h, normAtPlace_apply_of_isComplex w.property]
    have hθ : 2 * π * angle (x.2 w) - π = (x.2 w).arg := by
      unfold angle
      field_simp <;> ring
    rw [hθ, Complex.norm_mul_exp_arg_mul_I]

private lemma boundary (u : (𝓞 D)ˣ) :
    ∀ x ∈ frontier (normLeOne D ∩ orthant u), ∃ a ∈ Icc (0 : Index D → ℝ) 1,
      chart u a = x ∧ ∃ i, a i = 0 ∨ a i = 1 := by
  intro x hx
  have hc : x ∈ closure (normLeOne D) ∩ closure (orthant u) :=
    closure_inter_subset hx.1
  have hb : normAtAllPlaces x ∈ compactSet D := closure_normLeOne_subset D hc.1
  rw [compactSet_eq_union] at hb
  rcases hb with ⟨v, hv, he⟩ | hzero
  · have ho : x ∈ orthant u := by
      intro w
      have hne : x.1 w ≠ 0 := by
        apply norm_pos_iff.mp
        have h := expMapBasis_pos v w.val
        rw [he, normAtAllPlaces_apply, normAtPlace_apply_of_isReal w.property] at h
        exact h
      have hn : 0 ≤ x.1 w * realVal u w := by
        have hcl : IsClosed {y : mixedSpace D | 0 ≤ y.1 w * realVal u w} :=
          isClosed_le continuous_const (((continuous_apply w).comp continuous_fst).mul continuous_const)
        exact closure_minimal (s := orthant u) (fun _ hy => (hy w).le) hcl hc.2
      exact lt_of_le_of_ne hn (mul_ne_zero hne (real_ne u w)).symm
    have hbox := coords_mem hv x
    refine ⟨coords v x, hbox, decode u ho he, ?_⟩
    by_contra hn
    have strict (w : InfinitePlace D) : coords v x (.inl w) ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne (hbox.1 _) (fun e => hn ⟨_, Or.inl e.symm⟩),
        lt_of_le_of_ne (hbox.2 _) (fun e => hn ⟨_, Or.inr e⟩)⟩
    apply hx.2
    rw [interior_inter, (open_orthant u).interior_eq]
    refine ⟨subset_interior_normLeOne D ⟨v, ?_, he⟩, ho⟩
    rw [interior_paramSet, Set.mem_univ_pi]
    intro w
    by_cases hw : w = w₀
    · rw [if_pos hw, Set.mem_Iio, hw]
      apply Real.exp_lt_one_iff.mp
      simpa [coords] using (strict w₀).2
    simpa only [coords, Sum.elim_inl, hw, ↓reduceIte] using strict w
  · have he : normAtAllPlaces x = 0 := hzero
    have hx0 : x = 0 := forall_normAtPlace_eq_zero_iff.mp fun w => congrFun he w
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_, .inl w₀, Or.inl rfl⟩
    rw [hx0]
    apply Prod.ext <;> funext w <;> simp [chart, radius, signed]

end ConeGrid

open ConeGrid

theorem proof : Geometry.H2 := by
  intro D _ _ u
  have hs : Bornology.IsBounded (normLeOne D ∩ orthant u) :=
    (isBounded_normLeOne D).subset inter_subset_left
  refine ⟨normLeOne D ∩ orthant u, hs,
    (measurableSet_normLeOne D).inter (open_orthant u).measurableSet,
    ENNReal.toReal_pos (MeasureTheory.Measure.measure_pos_of_nonempty_interior volume (inside u)).ne'
      hs.measure_lt_top.ne, ?_, shape u⟩
  have hd : Fintype.card (Index D) = Module.finrank ℝ (mixedSpace D) := by
    rw [Fintype.card_sum, card_eq_nrRealPlaces_add_nrComplexPlaces, mixedEmbedding.finrank D,
      ← card_add_two_mul_card_eq_rank]
    change nrRealPlaces D + nrComplexPlaces D + nrComplexPlaces D =
      nrRealPlaces D + 2 * nrComplexPlaces D
    omega
  rw [← hd]
  exact grid _ _ (smooth u) (boundary u)

end Shape

namespace Decompose

/-!
# Separating congruences and signs in the unit cone

Classify the allowable units by their residue and real signs. Each
such class gives precisely one translate of the product ideal in one
orthant. The norm factor of the auxiliary ideal cancels, so the leading
term is independent of the chosen complementary ideal.
-/

open NumberField Filter
open scoped Classical Topology

open NumberField.mixedEmbedding UniqueFactorizationMonoid

namespace RayPieces

private lemma signs {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    0 < a * b ↔ (0 < a ↔ 0 < b) := by
  rcases lt_or_gt_of_ne ha with h | h <;> rcases lt_or_gt_of_ne hb with k | k
  · simp [h.not_gt, k.not_gt, mul_pos_of_neg_of_neg h k]
  · simp [h.not_gt, k, (mul_neg_of_neg_of_pos h k).not_gt]
  · simp [h, k.not_gt, (mul_neg_of_pos_of_neg h k).not_gt]
  · simp [h, k, mul_pos h k]

variable {D : Type} [Field D] [NumberField D]

private lemma coprime {M A : Ideal (𝓞 D)} (hm : M ≠ 0)
    (h : A ≠ 0 ∧ ∀ P ∈ (normalizedFactors M).toFinset, ¬ P ∣ A) :
    IsCoprime A M := by
  refine Ideal.coprime_of_no_prime_ge fun P hi hle hp => ?_
  have hne : P ≠ ⊥ := fun he => h.1 (le_bot_iff.mp (hi.trans he.le))
  have hP : P ∈ normalizedFactors M :=
    (UniqueFactorizationMonoid.mem_normalizedFactors_iff hm).mpr
      ⟨Ideal.prime_of_isPrime hne hp, Ideal.dvd_iff_le.mpr hle⟩
  exact h.2 P (Multiset.mem_toFinset.mpr hP) (Ideal.dvd_iff_le.mpr hi)

private lemma nonzero {x : 𝓞 D} (h : mixedEmbedding D (x : D) ∈ fundamentalCone D) :
    x ≠ 0 := by
  intro he
  subst x
  exact h.2 (by simp)

private lemma mark (M : Ideal (𝓞 D)) (x : 𝓞 D) (u : (𝓞 D)ˣ) (hx : x ≠ 0) :
    (x*u.val - 1 ∈ M ∧ ∀ σ : D →+* ℝ, 0 < σ ((x : D) * (u.val : D))) ↔
      (Ideal.Quotient.mk M x, {σ : D →+* ℝ | 0 < σ (x : D)}) =
        (Ideal.Quotient.mk M (u⁻¹).val, {σ : D →+* ℝ | 0 < σ (u.val : D)}) := by
  rw [Prod.mk.injEq, ← Ideal.Quotient.mk_eq_one_iff_sub_mem]
  refine and_congr ?_ ?_
  · constructor
    · intro h
      calc
        Ideal.Quotient.mk M x = Ideal.Quotient.mk M (x * u.val * (u⁻¹).val) := by
          rw [Units.mul_inv_cancel_right]
        _ = _ := by rw [map_mul, h, one_mul]
    · intro h
      rw [map_mul, h, ← map_mul, Units.inv_mul, map_one]
  · rw [Set.ext_iff]
    refine forall_congr' fun σ => ?_
    simp only [Set.mem_setOf_eq, map_mul]
    exact signs ((map_ne_zero σ).mpr (RingOfIntegers.coe_ne_zero_iff.mpr hx))
      ((map_ne_zero σ).mpr (RingOfIntegers.coe_ne_zero_iff.mpr u.ne_zero))

end RayPieces

open RayPieces

theorem proof : Geometry.H3 := by
  intro D _ _ r hr signed M hm
  letI : Finite (𝓞 D ⧸ M) :=
    (Ideal.absNorm_ne_zero_iff M).mp (Ideal.absNorm_eq_zero_iff.not.mpr hm)
  let Q := Ideal.Quotient.mk M
  let key := fun u : (𝓞 D)ˣ => (Q (u⁻¹).val, {σ : D →+* ℝ | 0 < σ (u.val : D)})
  let obs := fun x : 𝓞 D => (Q x, {σ : D →+* ℝ | 0 < σ (x : D)})
  let U := Set.range key
  letI : Fintype U := Fintype.ofFinite U
  letI : Nonempty U := ⟨⟨key 1, Set.mem_range_self _⟩⟩
  have lifts (i : U) : ∃ v : (𝓞 D)ˣ, key v = i.val := i.property
  choose u hu using lifts
  choose L hL h using fun i : U => signed (u i)
  have hm0 : 0 < (M.absNorm : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hm))
  refine ⟨∑ i, L i / M.absNorm, Finset.sum_pos
    (fun i _ => div_pos (hL i) hm0) Finset.univ_nonempty, ?_⟩
  intro A ha
  have hc := coprime hm ha
  obtain ⟨w, hw, y, hy, he⟩ := Ideal.isCoprime_iff_exists.mp hc
  have hQ : Q w = 1 := (Ideal.Quotient.mk_eq_one_iff_sub_mem w).mpr
    (by rw [← he]; simpa using M.neg_mem hy)
  let z := fun i => w * ((u i)⁻¹).val
  have congruence (i) (x : 𝓞 D) :
      x - z i ∈ A*M ↔ x ∈ A ∧ Q x = Q ((u i)⁻¹).val := by
    rw [Ideal.mul_eq_inf_of_isCoprime hc, Submodule.mem_inf,
      Submodule.sub_mem_iff_left _ (show z i ∈ A from A.mul_mem_right _ hw),
      ← Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    change x ∈ A ∧ Q x = Q (w * ((u i)⁻¹).val) ↔ _
    rw [map_mul, hQ, one_mul]
  let pos := fun x : 𝓞 D => x ≠ 0 ∧ x - 1 ∈ M ∧ ∀ σ : D →+* ℝ, 0 < σ (x : D)
  let sign := fun (i : U) (x : 𝓞 D) =>
    ∀ σ : D →+* ℝ, 0 < σ ((x : D) * ((u i).val : D))
  have eq (x) (hx : x ≠ 0) (v : (𝓞 D)ˣ) :
      pos (x*v.val) ↔ obs x = key v := by
    exact (and_iff_right (mul_ne_zero hx v.ne_zero)).trans (mark M x v hx)
  have class_eq (i : U) (x) (hx : x ≠ 0) :
      (x - z i ∈ A*M ∧ sign i x) ↔ (x ∈ A ∧ obs x = i.val) := by
    rw [congruence, and_assoc, ← hu i]
    unfold obs key
    rw [Prod.mk.injEq]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    rw [Set.ext_iff]
    refine forall_congr' fun σ => ?_
    simp only [Set.mem_setOf_eq, map_mul]
    exact signs ((map_ne_zero σ).mpr (RingOfIntegers.coe_ne_zero_iff.mpr hx))
      ((map_ne_zero σ).mpr (RingOfIntegers.coe_ne_zero_iff.mpr (u i).ne_zero))
  choose C hC hbound using fun i : U => h i (A*M) (mul_ne_zero ha.1 hm) (z i)
  let K := ∑ i, C i * (A.absNorm : ℝ)^r
  have hK : 0 ≤ K := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hC i) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine ⟨K, hK, fun n => ?_⟩
  let X := {x : 𝓞 D // x ∈ A ∧ mixedEmbedding D (x : D) ∈ fundamentalCone D ∧
    (Ideal.span {x}).absNorm ≤ n * A.absNorm ∧ ∃ v : (𝓞 D)ˣ, pos (x*v.val)}
  change |(Nat.card X : ℝ) - (∑ i, L i / M.absNorm) * n| ≤ K * (n : ℝ)^r
  by_cases hn : n = 0
  · letI : IsEmpty X := by
      refine ⟨fun x => ?_⟩
      have hzero : (Ideal.span {x.val}).absNorm = 0 := Nat.eq_zero_of_le_zero
        (by simpa only [hn, zero_mul] using x.property.2.2.1)
      exact nonzero x.property.2.1
        (Ideal.span_singleton_eq_bot.mp (Ideal.absNorm_eq_zero_iff.mp hzero))
    simp [Nat.card_of_isEmpty, hn, Real.zero_rpow hr.ne']
  have ha0 := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr ha.1)
  have hna : 0 < n * A.absNorm := Nat.mul_pos (Nat.pos_of_ne_zero hn) ha0
  let Y := fun i : U => {x : 𝓞 D //
    x - z i ∈ A*M ∧ mixedEmbedding D (x : D) ∈ fundamentalCone D ∧
    (Ideal.span {x}).absNorm ≤ n * A.absNorm ∧ sign i x}
  letI : ∀ i : U, Finite (Y i) := fun i => (hbound i _ hna).1
  have labels (i) (x : Y i) : x.val ∈ A ∧ obs x.val = i.val :=
    (class_eq i _ (nonzero x.property.2.1)).mp ⟨x.property.1, x.property.2.2.2⟩
  let F : (Σ i, Y i) → X := fun ⟨i, x⟩ =>
    ⟨x.val, (labels i x).1, x.property.2.1, x.property.2.2.1, u i,
      (eq _ (nonzero x.property.2.1) _).mpr ((labels i x).2.trans (hu i).symm)⟩
  have hbij : Function.Bijective F := by
    constructor
    · rintro ⟨i, x⟩ ⟨j, y⟩ hxy
      have he : x.val = y.val := congrArg Subtype.val hxy
      have hij : i = j := Subtype.ext
        ((labels i x).2.symm.trans ((congrArg obs he).trans (labels j y).2))
      subst j
      exact congrArg (Sigma.mk i) (Subtype.ext he)
    · rintro ⟨x, hax, hx, hle, v, hv⟩
      let i : U := ⟨key v, Set.mem_range_self _⟩
      obtain ⟨hc, hs⟩ := (class_eq i x (nonzero hx)).mpr
        ⟨hax, (eq x (nonzero hx) v).mp hv⟩
      exact ⟨⟨i, x, hc, hx, hle, hs⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective F hbij), Nat.card_sigma, Nat.cast_sum,
    Finset.sum_mul, ← Finset.sum_sub_distrib]
  unfold K
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hs : |(Nat.card (Y i) : ℝ) - L i * (↑(n * A.absNorm : ℕ)) / (A*M).absNorm| ≤
      C i * (↑(n * A.absNorm : ℕ) : ℝ)^r := (hbound i _ hna).2
  have ha' : 0 < (A.absNorm : ℝ) := Nat.cast_pos.mpr ha0
  rw [map_mul, Nat.cast_mul, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)] at hs
  have hmain : L i * (n * (A.absNorm : ℝ)) / (A.absNorm * (M.absNorm : ℝ)) =
      L i / M.absNorm * n := by field_simp <;> ring
  rw [hmain] at hs
  exact hs.trans_eq (by ring)

end Decompose

namespace RestoreAux

/-!
# Passing from good ideals to the full character series

A positive exponent makes the geometric cost of each restored Euler
factor finite. An exponent below one gives convergence after dividing
the terms by their norms.
-/

open NumberField Filter
open scoped Classical Topology

/-
 Restoring finitely many prime factors in a power estimate

The contribution of the ideals divisible by P is a multiple of the
same sum with the cutoff divided by the norm of P. A geometric bound
allows one prime to be restored at a time.
-/

namespace RestorePrimes

open NumberField
open scoped Classical

private lemma geometric (u : ℕ → ℂ) (p : ℕ) (hp : 1 < p) (r B : ℝ)
    (hr : 0 < r) (hB : 0 ≤ B) (h0 : u 0 = 0)
    (h : ∀ n : ℕ, ‖u n‖ ≤ B * (n : ℝ)^r + ‖u (n/p)‖) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, ‖u n‖ ≤ K * (n : ℝ)^r := by
  let a := ((p : ℝ)^r)⁻¹
  have ha : 0 < 1 - a := sub_pos.mpr
    (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by exact_mod_cast hp) hr))
  let K := B / (1 - a)
  have hK : 0 ≤ K := div_nonneg hB ha.le
  have he : K * (1 - a) = B := div_mul_cancel₀ _ ha.ne'
  refine ⟨K, hK, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n = 0
    · simp [hn, h0, Real.zero_rpow hr.ne']
    have hdiv : ((n/p : ℕ) : ℝ)^r ≤ (n : ℝ)^r * a := by
      refine (Real.rpow_le_rpow (by positivity) Nat.cast_div_le hr.le).trans_eq ?_
      rw [Real.div_rpow (by positivity) (by positivity)]
      exact div_eq_mul_inv _ _
    have hi := ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp)
    refine (h n).trans ((add_le_add le_rfl
      (hi.trans (mul_le_mul_of_nonneg_left hdiv hK))).trans_eq ?_)
    calc
      B * (n : ℝ)^r + K * ((n : ℝ)^r * a) =
          (K * (1 - a)) * (n : ℝ)^r + K * ((n : ℝ)^r * a) := by rw [he]
      _ = _ := by ring

variable {D : Type} [Field D] [NumberField D]

private noncomputable def s (F : Finset (Ideal (𝓞 D))) (n : ℕ) :=
  ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset).filter
    (fun I => I ≠ 0 ∧ ∀ P ∈ F, ¬ P ∣ I)

private lemma mem (F : Finset (Ideal (𝓞 D))) (n : ℕ) (I : Ideal (𝓞 D)) :
    I ∈ s F n ↔ I.absNorm ≤ n ∧ I ≠ 0 ∧ ∀ P ∈ F, ¬ P ∣ I := by
  simp only [s, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq]

private lemma splitPrime (c : Ideal (𝓞 D) →*₀ ℂ) (F : Finset (Ideal (𝓞 D)))
    (hf : ∀ Q ∈ F, Prime Q) (P : Ideal (𝓞 D)) (hp : Prime P) (hn : P ∉ F) (n : ℕ) :
    (∑ I ∈ s F n, c I) = (∑ I ∈ s (insert P F) n, c I) +
      c P * (∑ I ∈ s F (n / P.absNorm), c I) := by
  have hpos := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hp.ne_zero)
  have hstrip (I) : (∀ Q ∈ F, ¬ Q ∣ P*I) ↔ (∀ Q ∈ F, ¬ Q ∣ I) := by
    refine ⟨fun h Q hQ hd => h Q hQ (dvd_mul_of_dvd_right hd P), ?_⟩
    intro h Q hQ hd
    rcases (hf Q hQ).dvd_or_dvd hd with h1 | h2
    · have he : Q = P := associated_iff_eq.mp ((hf Q hQ).associated_of_dvd hp h1)
      exact hn (he ▸ hQ)
    · exact h Q hQ h2
  have hmul (I) : P * I ∈ s F n ↔ I ∈ s F (n / P.absNorm) := by
    rw [mem, mem, map_mul, Nat.le_div_iff_mul_le hpos, Nat.mul_comm, hstrip,
      mul_ne_zero_iff, and_iff_right hp.ne_zero]
  have hit : (s F n).filter (fun I => P ∣ I) =
      (s F (n / P.absNorm)).image (fun I => P*I) := by
    ext I
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hi, J, rfl⟩
      exact ⟨J, (hmul J).mp hi, rfl⟩
    · rintro ⟨J, hj, rfl⟩
      exact ⟨(hmul J).mpr hj, dvd_mul_right _ _⟩
  have miss : (s F n).filter (fun I => ¬ P ∣ I) = s (insert P F) n := by
    ext I
    simp only [Finset.mem_filter, mem, Finset.forall_mem_insert]
    tauto
  have inj : Function.Injective (fun I => P*I) := fun _ _ h => mul_left_cancel₀ hp.ne_zero h
  rw [← Finset.sum_filter_not_add_sum_filter (s F n) (fun I => P ∣ I) c, miss, hit,
    Finset.sum_image inj.injOn, Finset.mul_sum]
  simp only [map_mul]

private theorem restore (c : Ideal (𝓞 D) →*₀ ℂ) (hc : ∀ I, ‖c I‖ ≤ 1)
    (F : Finset (Ideal (𝓞 D))) (hf : ∀ P ∈ F, Prime P) (r : ℝ) (hr : 0 < r) :
    ∀ B : ℝ, 0 ≤ B → (∀ n : ℕ, ‖∑ I ∈ s F n, c I‖ ≤ B * (n : ℝ)^r) →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ,
      ‖∑ I ∈ ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset), c I‖ ≤ K * (n : ℝ)^r := by
  induction F using Finset.induction_on with
  | empty =>
    intro B hB h
    refine ⟨B, hB, fun n => ?_⟩
    have he : (∑ I ∈ s (D := D) ∅ n, c I) = ∑ I ∈ ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset), c I := by
      unfold s
      apply Finset.sum_filter_of_ne
      intro I _ hi
      exact ⟨fun hI => hi (by rw [hI, map_zero]), by simp⟩
    rw [← he]
    exact h n
  | @insert P F hn ih =>
    intro B hB h
    have hp := hf P (Finset.mem_insert_self _ _)
    have hf' (Q) (hQ : Q ∈ F) := hf Q (Finset.mem_insert_of_mem hQ)
    have h0 := Ideal.absNorm_eq_zero_iff.not.mpr hp.ne_zero
    have h1 := Ideal.absNorm_eq_one_iff.not.mpr (Ideal.isPrime_of_prime hp).ne_top
    have hp1 : 1 < P.absNorm := by omega
    let u := fun n => ∑ I ∈ s F n, c I
    have hu : u 0 = 0 := by
      refine Finset.sum_eq_zero fun I hI => ?_
      obtain ⟨hle, hi, _⟩ := (mem _ _ _).mp hI
      exact (hi (Ideal.absNorm_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hle))).elim
    have step (n : ℕ) : ‖u n‖ ≤ B * (n : ℝ)^r + ‖u (n / P.absNorm)‖ := by
      unfold u
      rw [splitPrime c F hf' P hp hn n]
      refine (norm_add_le _ _).trans (add_le_add (h n) ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hc P)
    obtain ⟨K, hK, hb⟩ := geometric u P.absNorm hp1 r B hr hB hu step
    exact ih hf' K hK hb

end RestorePrimes

/-
 Convergence of the character series at one

Correct the partial sum at norm n by subtracting the unweighted sum
divided by n. Successive differences of this correction are bounded
by a convergent p-series. The subtracted term tends to zero.
-/

open Filter
open scoped Topology

private theorem orderedLimit :
  ∀ (I : Type) (s : ℕ → Finset I) (N : I → ℕ) (u : I → ℂ),
    (∀ m n : ℕ, m ≤ n → (s n).filter (fun i => N i ≤ m) = s m) →
    ∀ r K : ℝ, r < 1 → 0 ≤ K →
    (∀ n : ℕ, ‖∑ i ∈ s n, u i‖ ≤ K * (n : ℝ)^r) →
    ∃ l : ℂ, Tendsto (fun n : ℕ =>
      ∑ i ∈ s n, u i * (((N i : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝 l) := by
  intro I s N u hnest r K hr hK hbound
  let w := fun (n : ℕ) => (n : ℝ)⁻¹
  let S := fun n => ∑ i ∈ s n, u i
  let T := fun n => ∑ i ∈ s n, u i * (w (N i) : ℂ)
  let A := fun n => T n - S n * (w n : ℂ)
  have hN (n) (i) (hi : i ∈ s n) : N i ≤ n :=
    (Finset.mem_filter.mp (show i ∈ (s n).filter (fun i => N i ≤ n) by
      rw [hnest n n le_rfl]; exact hi)).2
  have step (n : ℕ) :
      A (n+1) - A n = S n * ((w n - w (n+1) : ℝ) : ℂ) := by
    let f := fun i => u i * (w (N i) : ℂ) - u i * (w (n+1) : ℂ)
    have he : (∑ i ∈ s (n+1), f i) = ∑ i ∈ s n, f i := by
      rw [← hnest n (n+1) (Nat.le_succ _)]
      symm
      apply Finset.sum_filter_of_ne
      intro i hi hne
      by_contra h
      have heq : N i = n+1 := by have := hN _ _ hi; omega
      exact hne (by simp [f, heq])
    have hq : T (n+1) - S (n+1) * (w (n+1) : ℂ) = T n - S n * (w (n+1) : ℂ) := by
      simpa only [T, S, f, Finset.sum_sub_distrib, Finset.sum_mul] using he
    unfold A
    rw [Complex.ofReal_sub]
    linear_combination hq
  have hs : Summable (fun n : ℕ => A (n+1) - A n) := by
    have hpow : Summable (fun n : ℕ => 1 / (n : ℝ)^(2 - r)) :=
      Real.summable_one_div_nat_rpow.mpr (by linarith)
    refine (hpow.mul_left K).of_norm_bounded_eventually_nat ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hx : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hw : |w n - w (n+1)| ≤ 1 / (n : ℝ)^2 := by
      have he : w n - w (n+1) = 1 / ((n : ℝ) * (n + 1)) := by
        unfold w
        rw [Nat.cast_add, Nat.cast_one]
        field_simp
        <;> ring
      rw [he, abs_of_pos (by positivity)]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    rw [step, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul (hbound n) hw (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [Real.rpow_sub hx, Real.rpow_two, div_div_eq_mul_div]
    ring
  have ha : Tendsto A atTop (𝓝 ((∑' n : ℕ, (A (n+1) - A n)) + A 0)) := by
    simpa only [Finset.sum_range_sub, sub_add_cancel] using
      (hs.hasSum.tendsto_sum_nat.add_const (A 0))
  have hl : Tendsto (fun n => S n * (w n : ℂ)) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => K / (n : ℝ)^(1 - r)) atTop (𝓝 0) :=
      ((tendsto_rpow_atTop (sub_pos.mpr hr)).comp tendsto_natCast_atTop_atTop).const_div_atTop K
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hx : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hw : 0 ≤ w n := (inv_pos.mpr hx).le
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
    refine (mul_le_mul_of_nonneg_right (hbound n) hw).trans_eq ?_
    rw [Real.rpow_sub hx, Real.rpow_one, div_div_eq_mul_div]
    exact (div_eq_mul_inv _ _).symm
  refine ⟨(∑' n : ℕ, (A (n+1) - A n)) + A 0, ?_⟩
  simpa only [A, sub_add_cancel, add_zero] using ha.add hl

theorem proof : Restore := by
  intro D _ _ c hc F hf
  dsimp only
  intro r B hr hr1 hB hsum
  obtain ⟨K, hK, h⟩ := RestorePrimes.restore c hc F hf r hr B hB hsum
  let s := fun n : ℕ => (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset
  let N := fun I : Ideal (𝓞 D) => I.absNorm
  refine orderedLimit _ s N c ?_ r K hr1 hK h
  intro m n hmn
  ext I
  simp only [s, N, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  exact ⟨And.right, fun z => ⟨z.trans hmn, z⟩⟩

end RestoreAux

namespace Euler

/-!
# Uniform Euler approximation from ordered convergence

At positive distance from one the absolute tail controls the finite
Euler product uniformly. At the boundary a finite Abel transformation
transfers convergence in norm order to the smoothed partial sums.
-/

open NumberField Filter
open scoped Classical Topology

/-
 Uniform approximation by truncated Euler products

Expand the product as the sum over ideals supported at the listed
primes, using exact deletion. This includes every ideal of norm at most
the cutoff. On the whole half-line t ≥ b > 0 the omitted part is
dominated by the tail of a single absolutely convergent series.
-/

namespace OrderedEuler

open NumberField Filter
open scoped Topology Classical

section

variable (D : Type) [Field D] [NumberField D]

private noncomputable def w (t : ℝ) (I : Ideal (𝓞 D)) : ℝ :=
  (I.absNorm : ℝ)⁻¹ * Real.exp (-(t * Real.log I.absNorm))

private noncomputable def fibre (t : ℝ) (n : ℕ) : ℝ :=
  ∑' I : {J : Ideal (𝓞 D) // J.absNorm = n}, w D t I.val

private lemma group_eq (t : ℝ) (n : ℕ) :
    fibre D t n = (Nat.card {J : Ideal (𝓞 D) // J.absNorm = n} : ℝ) *
      ((n : ℝ)⁻¹ * Real.exp (-(t * Real.log n))) := by
  letI : Fintype {J : Ideal (𝓞 D) // J.absNorm = n} :=
    (Ideal.finite_setOfPred_absNorm_eq n).fintype
  have h (I : {J : Ideal (𝓞 D) // J.absNorm = n}) :
      w D t I.val = (n : ℝ)⁻¹ * Real.exp (-(t * Real.log n)) := by rw [w, I.property]
  simp only [fibre, tsum_fintype, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.card_eq_fintype_card]

private lemma zeta (t : ℝ) :
    dedekindZeta D (1 + t : ℝ) = ((∑' n, fibre D t n : ℝ) : ℂ) := by
  rw [dedekindZeta, LSeries, Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  rw [group_eq]
  by_cases hn : n = 0
  · simp [hn]
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hpow : (n : ℂ) ^ ((1 + t : ℝ) : ℂ) =
      (((n : ℝ) * Real.exp (t * Real.log n) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow hp.le, Real.rpow_def_of_pos hp,
      mul_add, mul_one, Real.exp_add, Real.exp_log hp, mul_comm (Real.log n) t]
  rw [LSeries.term_of_ne_zero hn, hpow, Real.exp_neg]
  push_cast
  rw [div_eq_mul_inv, mul_inv]

private lemma ungroup (t : ℝ) (hz : (∑' n, fibre D t n) ≠ 0) :
    Summable (w D t) := by
  have hs : Summable (fibre D t) := by
    by_contra h
    exact hz (tsum_eq_zero_of_not_summable h)
  let S := fun n : ℕ => {I : Ideal (𝓞 D) | I.absNorm = n}
  have hp : ∀ I : Ideal (𝓞 D), ∃! n, I ∈ S n := by
    intro I
    exact ⟨I.absNorm, rfl, fun n h => Eq.symm h⟩
  have hn : 0 ≤ w D t := fun I => by unfold w; positivity
  refine (summable_partition hn hp).mpr ⟨?_, hs⟩
  intro n
  letI : Fintype (S n) := (Ideal.finite_setOfPred_absNorm_eq n).fintype
  exact Summable.of_finite

private lemma limit : Tendsto (fun t : ℝ => t * (∑' n, fibre D t n))
    (𝓝[>] 0) (𝓝 (dedekindZeta_residue D)) := by
  have ht : Tendsto (fun t : ℝ => 1 + t) (𝓝[>] 0) (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0
    · filter_upwards [self_mem_nhdsWithin] with t ht using
        (show 1 < 1 + t from lt_add_of_pos_right _ ht)
  have he := (Complex.continuous_re.tendsto _).comp
    ((NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT D).comp ht)
  refine he.congr ?_
  intro t
  simp only [Function.comp_apply]
  rw [zeta D t]
  simp [Complex.mul_re]

private lemma decrease (b t : ℝ) (h : b ≤ t) (I : Ideal (𝓞 D)) : w D t I ≤ w D b I := by
  unfold w
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right h (Real.log_natCast_nonneg _)))) (by positivity)

private lemma summable_w (b : ℝ) (hb : 0 < b) : Summable (w D b) := by
  obtain ⟨t, ht, hle⟩ := (((limit D).eventually
    (lt_mem_nhds (dedekindZeta_residue_pos D))).and (Ioc_mem_nhdsGT hb)).exists
  exact (ungroup D t (right_ne_zero_of_mul ht.ne')).of_nonneg_of_le
    (fun I => by unfold w; positivity) (decrease D t b hle.2)

private lemma multiplicative (t : ℝ) (I J : Ideal (𝓞 D)) :
    w D t (I*J) = w D t I * w D t J := by
  by_cases hi : I = 0
  · simp [hi, w]
  by_cases hj : J = 0
  · simp [hj, w]
  have hI : (I.absNorm : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hi)
  have hJ : (J.absNorm : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hj)
  unfold w
  rw [map_mul, Nat.cast_mul, Real.log_mul hI hJ, mul_add, neg_add, Real.exp_add, mul_inv]
  ring

end

section

variable {D : Type} [Field D] [NumberField D]
variable (v : Ideal (𝓞 D) → ℂ)

private def avoid (F : Finset (Ideal (𝓞 D))) (I : Ideal (𝓞 D)) : Prop :=
  ∀ P ∈ F, ¬ P ∣ I

private noncomputable def f (F : Finset (Ideal (𝓞 D))) (I : Ideal (𝓞 D)) :=
  if avoid F I then v I else 0

private lemma summable_f (hs : Summable v) (F : Finset (Ideal (𝓞 D))) :
    Summable (f v F) := by
  refine hs.norm.of_norm_bounded fun I => ?_
  unfold f
  split <;> simp

private lemma step (hv : ∀ I J, v (I*J) = v I * v J) (hs : Summable v)
    (F : Finset (Ideal (𝓞 D))) (hf : ∀ Q ∈ F, Prime Q)
    (P : Ideal (𝓞 D)) (hp : Prime P) (hn : P ∉ F) :
    (1 - v P) * (∑' I, f v F I) = ∑' I, f v (insert P F) I := by
  have hstrip (I) : avoid F (P*I) ↔ avoid F I := by
    refine ⟨fun h Q hQ hd => h Q hQ (dvd_mul_of_dvd_right hd P), ?_⟩
    intro h Q hQ hd
    rcases (hf Q hQ).dvd_or_dvd hd with h1 | h2
    · have he : Q = P := associated_iff_eq.mp ((hf Q hQ).associated_of_dvd hp h1)
      exact hn (he ▸ hQ)
    · exact h Q hQ h2
  let diff := fun I => f v F I - f v (insert P F) I
  have hm (I) : diff (P*I) = v P * f v F I := by
    have hbad : ¬ avoid (insert P F) (P*I) :=
      fun h => h P (Finset.mem_insert_self _ _) (dvd_mul_right _ _)
    unfold diff
    simp only [f, hbad, ↓reduceIte, hstrip, sub_zero, hv]
    split <;> simp
  have hinj : Function.Injective (fun I => P*I) := fun _ _ h => mul_left_cancel₀ hp.ne_zero h
  have hsupp : Function.support diff ⊆ Set.range (fun I => P*I) := by
    intro I hI
    by_cases h : P ∣ I
    · obtain ⟨J, rfl⟩ := h
      exact ⟨J, rfl⟩
    · have he : avoid (insert P F) I ↔ avoid F I := by simp [avoid, h]
      exact (hI (by simp [diff, f, he])).elim
  have hsum : (∑' I, v P * f v F I) = ∑' I, diff I := by
    simp_rw [← hm]
    exact hinj.tsum_eq hsupp
  have hsf : Summable (f v F) := summable_f v hs F
  have hsi : Summable (f v (insert P F)) := summable_f v hs _
  unfold diff at hsum
  rw [hsf.tsum_mul_left, hsf.tsum_sub hsi] at hsum
  rw [sub_mul, one_mul, hsum, sub_sub_cancel]

private lemma sieve (hv : ∀ I J, v (I*J) = v I * v J) (hs : Summable v)
    (F : Finset (Ideal (𝓞 D))) (hf : ∀ P ∈ F, Prime P) :
    (∏ P ∈ F, (1 - v P)) * (∑' I, v I) = ∑' I, f v F I := by
  induction F using Finset.induction_on with
  | empty => simp [f, avoid]
  | @insert P F hn ih =>
    have hf' (Q) (hQ : Q ∈ F) := hf Q (Finset.mem_insert_of_mem hQ)
    rw [Finset.prod_insert hn, mul_assoc, ih hf',
      step v hv hs F hf' P (hf _ (Finset.mem_insert_self _ _)) hn]

end

variable (D : Type) [Field D] [NumberField D]

private noncomputable def box (n : ℕ) : Finset (Ideal (𝓞 D)) :=
  (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset

private lemma mem_box (n : ℕ) (I : Ideal (𝓞 D)) :
    I ∈ box D n ↔ I.absNorm ≤ n := by simp [box]

private lemma cofinal : Tendsto (box D) atTop atTop := by
  refine tendsto_atTop.2 fun s => ?_
  filter_upwards [eventually_ge_atTop (s.sup fun I => I.absNorm)] with n hn
  exact fun I hi => (mem_box D n I).mpr ((Finset.le_sup (f := fun I => I.absNorm) hi).trans hn)

set_option maxHeartbeats 1200000 in
private lemma truncate (c : Ideal (𝓞 D) →*₀ ℂ) (hc : ∀ I, ‖c I‖ ≤ 1)
    (b t : ℝ) (ht : b ≤ t) (n : ℕ) :
    ∃ v : Ideal (𝓞 D) → ℂ, (∀ I J, v (I*J) = v I * v J) ∧
      (∀ I, ‖v I‖ ≤ w D b I) ∧
      (∀ I ∈ box D n, v I = c I * (w D t I : ℂ)) ∧
      v 0 = 0 ∧ v 1 = 1 ∧
      ∀ I P, Prime P → P ∣ I → P ∉ (box D n).filter Prime → v I = 0 := by
  let F := (box D n).filter Prime
  let good := fun I : Ideal (𝓞 D) => ∀ P, Prime P → P ∣ I → P ∈ F
  let v := fun I => if good I then c I * (w D t I : ℂ) else 0
  have hmul (I J) : v (I*J) = v I * v J := by
    have h : good (I*J) ↔ good I ∧ good J := by
      refine ⟨fun hh => ⟨fun P hp hd => hh P hp (dvd_mul_of_dvd_left hd _),
        fun P hp hd => hh P hp (dvd_mul_of_dvd_right hd _)⟩, ?_⟩
      intro hh P hp hd
      exact (hp.dvd_or_dvd hd).elim (hh.1 P hp) (hh.2 P hp)
    by_cases hi : good I <;> by_cases hj : good J <;>
      simp [v, h, hi, hj, map_mul, multiplicative] <;> ring
  have hbd (I) : ‖v I‖ ≤ w D b I := by
    have hp : 0 ≤ w D t I := by unfold w; positivity
    refine le_trans ?_ (decrease D b t ht I)
    unfold v
    split
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp]
      exact mul_le_of_le_one_left hp (hc I)
    · simpa using hp
  have he (I) (hi : I ∈ box D n) : v I = c I * (w D t I : ℂ) := by
    by_cases hz : I = 0
    · simp only [hz, v, map_zero, zero_mul, ite_self]
    have hg : good I := by
      intro P hp hd
      have hnorm := Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hz))
        (Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hd))
      exact Finset.mem_filter.mpr ⟨(mem_box D n P).mpr (hnorm.trans ((mem_box D n I).mp hi)), hp⟩
    exact if_pos hg
  refine ⟨v,hmul,hbd,he,?_,?_,?_⟩
  · simp only [v,map_zero,zero_mul,ite_self]
  · have hg : good 1 := fun _ hp hd => (hp.not_dvd_one hd).elim
    simp only [v, if_pos hg, map_one, w]
    simp
  · intro I P hp hd hbad
    exact if_neg (show ¬ good I from fun h => hbad (h P hp hd))

private lemma only_unit (v : Ideal (𝓞 D) → ℂ)
    (F : Finset (Ideal (𝓞 D))) (hf : ∀ P ∈ F, Prime P)
    (h0 : v 0 = 0) (h1 : v 1 = 1)
    (hout : ∀ I P, Prime P → P ∣ I → P ∉ F → v I = 0)
    (I : Ideal (𝓞 D)) : f v F I = if I = 1 then 1 else 0 := by
  by_cases he : I = 1
  · have ha : avoid F 1 := fun P hp => (hf P hp).not_dvd_one
    rw [he,if_pos rfl,f,if_pos ha,h1]
  rw [if_neg he, f]
  split
  · rename_i ha
    by_cases hz : I = 0
    · rw [hz,h0]
    obtain ⟨P,hP,hd⟩ := WfDvdMonoid.exists_irreducible_factor
      (Ideal.isUnit_iff.not.mpr (show I ≠ ⊤ from by rwa [← Ideal.one_eq_top])) hz
    exact hout I P (irreducible_iff_prime.mp hP) hd (fun hp => ha P hp hd)
  · rfl

set_option maxHeartbeats 1200000 in
private lemma sieve_inverse (v : Ideal (𝓞 D) → ℂ)
    (F : Finset (Ideal (𝓞 D))) (hf : ∀ P ∈ F, Prime P)
    (hmul : ∀ I J, v (I*J) = v I * v J) (hv : Summable v)
    (h0 : v 0 = 0) (h1 : v 1 = 1)
    (hout : ∀ I P, Prime P → P ∣ I → P ∉ F → v I = 0) :
    (∏ P ∈ F, (1 - v P))⁻¹ = ∑' I, v I := by
  apply inv_eq_of_mul_eq_one_right
  rw [sieve v hmul hv F hf]
  simp [only_unit D v F hf h0 h1 hout]

private lemma tail_bound {α : Type} (S : Finset α) (v : α → ℂ) (u : α → ℝ)
    (hv : Summable v) (hs : Summable u) (hbd : ∀ i, ‖v i‖ ≤ u i) :
    ‖(∑' i, v i) - ∑ i ∈ S, v i‖ ≤ ∑' i : ↥((S : Set α)ᶜ), u i.val := by
  let U := (S : Set α)ᶜ
  rw [← hv.sum_add_tsum_compl (s := S), add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm (hv.subtype U).norm).trans
    ((hv.subtype U).norm.tsum_le_tsum (fun i => hbd i.val) (hs.subtype U))

set_option maxHeartbeats 1200000 in
theorem approx (c : Ideal (𝓞 D) →*₀ ℂ) (hc : ∀ I, ‖c I‖ ≤ 1)
    (b : ℝ) (hb : 0 < b) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, b ≤ t →
      ‖(∏ P ∈ (box D n).filter Prime, (1 - c P * (w D t P : ℂ)))⁻¹ -
        ∑ I ∈ box D n, c I * (w D t I : ℂ)‖ ≤ ε := by
  have hs := summable_w D b hb
  have hlim : Tendsto (fun n => ∑ I ∈ box D n, w D b I) atTop (𝓝 (∑' I, w D b I)) :=
    hs.hasSum.comp (cofinal D)
  filter_upwards [hlim.eventually (lt_mem_nhds (sub_lt_self _ hε))] with n hn
  let U := (box D n : Set (Ideal (𝓞 D)))ᶜ
  have htail : (∑' I : U, w D b I.val) ≤ ε := by
    have he := hs.sum_add_tsum_compl (s := box D n)
    change (∑' I, w D b I) - ε < ∑ I ∈ box D n, w D b I at hn
    linarith only [he, hn]
  intro t ht
  let F := (box D n).filter Prime
  obtain ⟨v,hmul,hbd,he,h0,h1,hout⟩ := truncate D c hc b t ht n
  have hv : Summable v := hs.of_norm_bounded hbd
  have hf (P) (hp : P ∈ F) : Prime P := (Finset.mem_filter.mp hp).2
  have hx : (∏ P ∈ F, (1 - c P * (w D t P : ℂ))) = ∏ P ∈ F, (1 - v P) :=
    Finset.prod_congr rfl fun P hP => by rw [he P (Finset.mem_filter.mp hP).1]
  have hbox : (∑ I ∈ box D n, c I * (w D t I : ℂ)) = ∑ I ∈ box D n, v I :=
    (Finset.sum_congr rfl he).symm
  rw [hx, hbox, sieve_inverse D v F hf hmul hv h0 h1 hout]
  exact (tail_bound (box D n) v (w D b) hv hs hbd).trans htail

end OrderedEuler

/-
 Abel continuity for a finite norm cutoff

Subtract the last weight times the unsmoothed error. Increasing the
cutoff by one changes this corrected error by the previous error times
the drop in the weights. These drops telescope.
-/

open Filter Set
open scoped Topology

private theorem abelLimit :
  ∀ (I : Type) (s : ℕ → Finset I) (N : I → ℕ) (u : I → ℂ) (l : ℂ),
    (∀ m n : ℕ, m ≤ n → (s n).filter (fun i => N i ≤ m) = s m) →
    Tendsto (fun n : ℕ => ∑ i ∈ s n, u i) atTop (𝓝 l) →
    ∀ ε : ℝ, 0 < ε → ∃ A ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ n : ℕ in atTop,
      ∀ t ∈ Set.Ioc (0 : ℝ) A,
        ‖(∑ i ∈ s n, u i * (Real.exp (-(t * Real.log (N i))) : ℂ)) - l‖ ≤ ε := by
  intro I s N u l hnest hl ε hε
  let w := fun (t : ℝ) (n : ℕ) => Real.exp (-(t * Real.log n))
  let S := fun n => ∑ i ∈ s n, u i
  let T := fun t n => ∑ i ∈ s n, u i * (w t (N i) : ℂ)
  let R := fun t n => T t n - l - (S n - l) * (w t n : ℂ)
  have hN (n) (i) (hi : i ∈ s n) : N i ≤ n :=
    (Finset.mem_filter.mp (show i ∈ (s n).filter (fun i => N i ≤ n) by
      rw [hnest n n le_rfl]; exact hi)).2
  have step (t : ℝ) (n : ℕ) :
      R t (n+1) = R t n + (S n - l) * ((w t n - w t (n+1) : ℝ) : ℂ) := by
    let A := fun i => u i * (w t (N i) : ℂ) - u i * (w t (n+1) : ℂ)
    have he : (∑ i ∈ s (n+1), A i) = ∑ i ∈ s n, A i := by
      rw [← hnest n (n+1) (Nat.le_succ _)]
      symm
      apply Finset.sum_filter_of_ne
      intro i hi hne
      by_contra h
      have heq : N i = n+1 := by have := hN _ _ hi; omega
      exact hne (by simp [A, heq])
    have hq : T t (n+1) - S (n+1) * (w t (n+1) : ℂ) = T t n - S n * (w t (n+1) : ℂ) := by
      simpa only [T, S, A, Finset.sum_sub_distrib, Finset.sum_mul] using he
    unfold R
    rw [Complex.ofReal_sub]
    linear_combination hq
  obtain ⟨m, hm⟩ := eventually_atTop.1
    ((Metric.tendsto_nhds.mp hl) (ε/2) (half_pos hε))
  have htail (n : ℕ) (hn : m ≤ n) : ‖S n - l‖ ≤ ε/2 := by
    simpa only [S, dist_eq_norm] using (hm n hn).le
  have hcont : ContinuousAt (fun t => ‖R t m‖) 0 := by
    unfold R T w
    fun_prop
  have hzero : R 0 m = 0 := by simp [R, S, T, w]
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, ‖R t m‖ < ε/2 :=
    hcont.eventually (gt_mem_nhds (by simpa only [hzero, norm_zero] using half_pos hε))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨min 1 (δ/2), ⟨lt_min zero_lt_one (half_pos hδ), min_le_left _ _⟩, ?_⟩
  filter_upwards [eventually_ge_atTop m] with n hn
  intro t ht
  have hinit : ‖R t m‖ ≤ ε/2 := by
    apply le_of_lt
    apply hball
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht.1]
    exact (ht.2.trans (min_le_right _ _)).trans_lt (half_lt_self hδ)
  have hdown (k : ℕ) : w t (k+1) ≤ w t k := by
    have hlog : Real.log k ≤ Real.log (↑(k+1 : ℕ)) := by
      by_cases hk : k = 0
      · simp [hk]
      exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk))
        (Nat.cast_le.mpr (Nat.le_succ _))
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hlog ht.1.le))
  have hbound : ‖R t n‖ ≤ ε/2 + ε/2 * (w t m - w t n) := by
    induction n, hn using Nat.le_induction with
    | base => simpa using hinit
    | succ k hk ih =>
      rw [step]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hdown k))]
      have hle := mul_le_mul_of_nonneg_right (htail k hk) (sub_nonneg.mpr (hdown k))
      linarith only [ih, hle]
  have hlast : ‖(S n - l) * (w t n : ℂ)‖ ≤ ε/2 * w t n := by
    have hp : 0 ≤ w t n := (Real.exp_pos _).le
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_right (htail n hn) hp
  have hm1 : w t m ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg ht.1.le (Real.log_natCast_nonneg _)))
  change ‖T t n - l‖ ≤ ε
  rw [show T t n - l = R t n + (S n - l) * (w t n : ℂ) by unfold R; abel]
  refine (norm_add_le _ _).trans ?_
  linarith only [hbound, hlast, mul_le_mul_of_nonneg_left hm1 (half_pos hε).le]

theorem proof : Boundary := by
  intro D _ _ u c hc hcp hlim
  obtain ⟨l, hl⟩ := hlim
  let s := fun n : ℕ => (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset
  let N := fun I : Ideal (𝓞 D) => I.absNorm
  let v := fun I => c I * (((N I : ℝ)⁻¹ : ℝ) : ℂ)
  have nested (m n : ℕ) (h : m ≤ n) : (s n).filter (fun I => N I ≤ m) = s m := by
    ext I
    simp only [s, N, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    exact ⟨And.right, fun z => ⟨z.trans h, z⟩⟩
  refine ⟨l, ?_⟩
  intro ε hε
  obtain ⟨A, hA, ht⟩ := abelLimit _ s N v l nested hl (ε/2) (half_pos hε)
  refine ⟨A, hA, ?_⟩
  intro b hb
  filter_upwards [ht, OrderedEuler.approx D c hc b hb.1 (ε/2) (half_pos hε)] with n hn he
  intro t htb
  let w := fun I => (N I : ℝ)⁻¹ * Real.exp (-(t * Real.log (N I)))
  have hp : (∏ P ∈ (s n).filter Prime, (1 - u P * (w P : ℂ))) =
      ∏ P ∈ (s n).filter Prime, (1 - c P * (w P : ℂ)) := by
    refine Finset.prod_congr rfl ?_
    intro P hP
    rw [hcp P (Finset.mem_filter.mp hP).2]
  have hs : ‖(∑ I ∈ s n, c I * (w I : ℂ)) - l‖ ≤ ε/2 := by
    simpa only [v, w, Complex.ofReal_mul, mul_assoc] using hn t ⟨hb.1.trans_le htb.1, htb.2⟩
  change ‖(∏ P ∈ (s n).filter Prime, (1 - u P * (w P : ℂ)))⁻¹ - l‖ ≤ ε
  rw [hp]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (∑ I ∈ s n, c I * (w I : ℂ)) _).trans
    ((add_le_add (he t htb.1) hs).trans_eq (add_halves ε))

end Euler

namespace Zeta

/-!
# Comparing the two smoothed prime counts

The simple pole of Dedekind zeta gives a common leading logarithm for
both fields. Prime ideals of relative degree at least two contribute
a bounded error and the remaining large prime ideals are split.
-/

open NumberField Filter
open scoped Classical Topology

/-
 Two-sided bounds from the Dedekind zeta residue

Regroup the nonnegative series by norm. The positive residue forces
the grouped series to be summable for all sufficiently small positive
parameters, since a nonsummable series has total sum zero in Mathlib.
Finite fibres give summability over individual ideals.
-/

namespace PrimePole

open Filter NumberField
open scoped Topology Classical

variable (D : Type) [Field D] [NumberField D]

private noncomputable def w (t : ℝ) (I : Ideal (𝓞 D)) : ℝ :=
  (I.absNorm : ℝ)⁻¹ * Real.exp (-(t * Real.log I.absNorm))

private noncomputable def fibre (t : ℝ) (n : ℕ) : ℝ :=
  ∑' I : {J : Ideal (𝓞 D) // J.absNorm = n}, w D t I.val

private lemma group_eq (t : ℝ) (n : ℕ) :
    fibre D t n = (Nat.card {J : Ideal (𝓞 D) // J.absNorm = n} : ℝ) *
      ((n : ℝ)⁻¹ * Real.exp (-(t * Real.log n))) := by
  letI : Fintype {J : Ideal (𝓞 D) // J.absNorm = n} :=
    (Ideal.finite_setOfPred_absNorm_eq n).fintype
  have h (I : {J : Ideal (𝓞 D) // J.absNorm = n}) :
      w D t I.val = (n : ℝ)⁻¹ * Real.exp (-(t * Real.log n)) := by rw [w, I.property]
  simp only [fibre, tsum_fintype, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.card_eq_fintype_card]

private lemma zeta (t : ℝ) :
    dedekindZeta D (1 + t : ℝ) = ((∑' n, fibre D t n : ℝ) : ℂ) := by
  rw [dedekindZeta, LSeries, Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  rw [group_eq]
  by_cases hn : n = 0
  · simp [hn]
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hpow : (n : ℂ) ^ ((1 + t : ℝ) : ℂ) =
      (((n : ℝ) * Real.exp (t * Real.log n) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow hp.le, Real.rpow_def_of_pos hp,
      mul_add, mul_one, Real.exp_add, Real.exp_log hp, mul_comm (Real.log n) t]
  rw [LSeries.term_of_ne_zero hn, hpow, Real.exp_neg]
  push_cast
  rw [div_eq_mul_inv, mul_inv]

private lemma ungroup (t : ℝ) (hz : (∑' n, fibre D t n) ≠ 0) :
    Summable (w D t) ∧ (∑' I, w D t I) = ∑' n, fibre D t n := by
  have hs : Summable (fibre D t) := by
    by_contra h
    exact hz (tsum_eq_zero_of_not_summable h)
  let S := fun n : ℕ => {I : Ideal (𝓞 D) | I.absNorm = n}
  have hp : ∀ I : Ideal (𝓞 D), ∃! n, I ∈ S n := by
    intro I
    exact ⟨I.absNorm, rfl, fun n h => Eq.symm h⟩
  have hn : 0 ≤ w D t := fun I => by unfold w; positivity
  have hw : Summable (w D t) := by
    refine (summable_partition hn hp).mpr ⟨?_, hs⟩
    intro n
    letI : Fintype (S n) := (Ideal.finite_setOfPred_absNorm_eq n).fintype
    exact Summable.of_finite
  exact ⟨hw, (hw.hasSum.tsum_fiberwise (fun I => I.absNorm)).tsum_eq.symm⟩

private lemma limit : Tendsto (fun t : ℝ => t * (∑' n, fibre D t n))
    (𝓝[>] 0) (𝓝 (dedekindZeta_residue D)) := by
  have ht : Tendsto (fun t : ℝ => 1 + t) (𝓝[>] 0) (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0
    · filter_upwards [self_mem_nhdsWithin] with t ht using
        (show 1 < 1 + t from lt_add_of_pos_right _ ht)
  have he := (Complex.continuous_re.tendsto _).comp
    ((NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT D).comp ht)
  refine he.congr ?_
  intro t
  simp only [Function.comp_apply]
  rw [zeta D t]
  simp [Complex.mul_re]

theorem pole : Summable (w D 1) ∧ ∃ a b : ℝ, 0 < a ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
    Summable (w D t) ∧ a ≤ t * (∑' I, w D t I) ∧ t * (∑' I, w D t I) ≤ b := by
  let a := dedekindZeta_residue D / 2
  let b := dedekindZeta_residue D + 1
  have ha : 0 < a := half_pos (dedekindZeta_residue_pos D)
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0,
      Summable (w D t) ∧ a ≤ t * (∑' I, w D t I) ∧ t * (∑' I, w D t I) ≤ b := by
    filter_upwards [(limit D).eventually (Icc_mem_nhds
      (half_lt_self (dedekindZeta_residue_pos D)) (lt_add_one _))] with t ht
    have hz : (∑' n, fibre D t n) ≠ 0 := right_ne_zero_of_mul (ha.trans_le ht.1).ne'
    obtain ⟨hs, heq⟩ := ungroup D t hz
    rw [heq]
    exact ⟨hs, ht⟩
  refine ⟨?_, a, b, ha, he⟩
  obtain ⟨t, ht, hle⟩ := (he.and (Ioc_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one))).exists
  refine ht.1.of_nonneg_of_le (fun I => by unfold w; positivity) ?_
  intro I
  unfold w
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right hle.2 (Real.log_natCast_nonneg _)))) (by positivity)

end PrimePole

/-
 Euler factorisation by removing prime divisors

Delete one prime divisor from the summation at a time. Multiplication
by that prime identifies the removed part exactly. In the limit the
only ideal of nonzero weight left is the unit ideal.
-/

namespace PrimeProduct

open NumberField Filter
open scoped Classical Topology

variable {D : Type} [Field D] [NumberField D]

private noncomputable def w (t : ℝ) (I : Ideal (𝓞 D)) : ℝ :=
  (I.absNorm : ℝ)⁻¹ * Real.exp (-(t * Real.log I.absNorm))

private lemma multiplicative (t : ℝ) (I J : Ideal (𝓞 D)) :
    w t (I*J) = w t I * w t J := by
  by_cases hi : I = 0
  · simp [hi, w]
  by_cases hj : J = 0
  · simp [hj, w]
  have hI : (I.absNorm : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hi)
  have hJ : (J.absNorm : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hj)
  unfold w
  rw [map_mul, Nat.cast_mul, Real.log_mul hI hJ, mul_add, neg_add, Real.exp_add, mul_inv]
  ring

private def avoid (F : Finset (Ideal (𝓞 D))) (I : Ideal (𝓞 D)) : Prop :=
  ∀ P ∈ F, ¬ P ∣ I

private noncomputable def f (t : ℝ) (F : Finset (Ideal (𝓞 D))) (I : Ideal (𝓞 D)) :=
  if avoid F I then w t I else 0

private lemma bound (t : ℝ) (F : Finset (Ideal (𝓞 D))) (I : Ideal (𝓞 D)) :
    ‖f t F I‖ ≤ w t I := by
  have hp : 0 ≤ w t I := by unfold w; positivity
  unfold f
  split <;> simp [Real.norm_eq_abs, abs_of_nonneg hp, hp]

private lemma step (t : ℝ) (hs : Summable (w (D := D) t))
    (F : Finset (Ideal (𝓞 D))) (hf : ∀ Q ∈ F, Prime Q)
    (P : Ideal (𝓞 D)) (hp : Prime P) (hn : P ∉ F) :
    (1 - w t P) * (∑' I, f t F I) = ∑' I, f t (insert P F) I := by
  have hstrip (I) : avoid F (P*I) ↔ avoid F I := by
    refine ⟨fun h Q hQ hd => h Q hQ (dvd_mul_of_dvd_right hd P), ?_⟩
    intro h Q hQ hd
    rcases (hf Q hQ).dvd_or_dvd hd with h1 | h2
    · have he : Q = P := associated_iff_eq.mp ((hf Q hQ).associated_of_dvd hp h1)
      exact hn (he ▸ hQ)
    · exact h Q hQ h2
  let diff := fun I => f t F I - f t (insert P F) I
  have hm (I) : diff (P*I) = w t P * f t F I := by
    have hbad : ¬ avoid (insert P F) (P*I) :=
      fun h => h P (Finset.mem_insert_self _ _) (dvd_mul_right _ _)
    unfold diff
    simp only [f, hbad, ↓reduceIte, hstrip, sub_zero, multiplicative]
    split <;> simp
  have hinj : Function.Injective (fun I => P*I) := fun _ _ h => mul_left_cancel₀ hp.ne_zero h
  have hsupp : Function.support diff ⊆ Set.range (fun I => P*I) := by
    intro I hI
    by_cases h : P ∣ I
    · obtain ⟨J, rfl⟩ := h
      exact ⟨J, rfl⟩
    · have he : avoid (insert P F) I ↔ avoid F I := by simp [avoid, h]
      exact (hI (by simp [diff, f, he])).elim
  have hsum : (∑' I, w t P * f t F I) = ∑' I, diff I := by
    simp_rw [← hm]
    exact hinj.tsum_eq hsupp
  have hsf : Summable (f t F) := hs.of_norm_bounded (bound t F)
  have hsi : Summable (f t (insert P F)) := hs.of_norm_bounded (bound t _)
  unfold diff at hsum
  rw [hsf.tsum_mul_left, hsf.tsum_sub hsi] at hsum
  rw [sub_mul, one_mul, hsum, sub_sub_cancel]

private lemma sieve (t : ℝ) (hs : Summable (w (D := D) t))
    (F : Finset (Ideal (𝓞 D))) (hf : ∀ P ∈ F, Prime P) :
    (∏ P ∈ F, (1 - w t P)) * (∑' I, w (D := D) t I) = ∑' I, f t F I := by
  induction F using Finset.induction_on with
  | empty => simp [f, avoid]
  | @insert P F hn ih =>
    have hf' (Q) (hQ : Q ∈ F) := hf Q (Finset.mem_insert_of_mem hQ)
    rw [Finset.prod_insert hn, mul_assoc, ih hf',
      step t hs F hf' P (hf _ (Finset.mem_insert_self _ _)) hn]

theorem product (D : Type) [Field D] [NumberField D] (t : ℝ) (_ht : 0 < t)
    (hs : Summable (w (D := D) t)) :
    Tendsto (fun n : ℕ =>
      (∏ P ∈ ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset.filter Prime),
        (1 - w t P)) * (∑' I, w (D := D) t I)) atTop (𝓝 1) := by
  let S := fun n => ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset.filter Prime)
  let g := fun I : Ideal (𝓞 D) => if I = 1 then (1 : ℝ) else 0
  have hp (n : ℕ) (P) (hP : P ∈ S n) : Prime P := (Finset.mem_filter.mp hP).2
  have point (I : Ideal (𝓞 D)) :
      Tendsto (fun n => f t (S n) I) atTop (𝓝 (g I)) := by
    refine tendsto_const_nhds.congr' ?_
    by_cases hi : I = 0
    · exact Eventually.of_forall (fun _ => by simp [g, hi, f, w])
    by_cases hu : I = 1
    · refine Eventually.of_forall fun n => ?_
      have ha : avoid (S n) 1 := fun P hP => (hp n P hP).not_dvd_one
      simp only [g, hu, f, if_pos ha, if_pos rfl, w, map_one]
      simp
    obtain ⟨P, hP, hd⟩ := WfDvdMonoid.exists_irreducible_factor
      (Ideal.isUnit_iff.not.mpr (show I ≠ ⊤ from by rwa [← Ideal.one_eq_top])) hi
    filter_upwards [eventually_ge_atTop P.absNorm] with n hn
    have hmem : P ∈ S n := Finset.mem_filter.mpr ⟨by simpa using hn, irreducible_iff_prime.mp hP⟩
    have hna : ¬ avoid (S n) I := fun h => h P hmem hd
    simp only [g, if_neg hu, f, if_neg hna]
  have hlim : Tendsto (fun n => ∑' I, f t (S n) I) atTop (𝓝 (∑' I, g I)) :=
    tendsto_tsum_of_dominated_convergence (f := fun n I => f t (S n) I) (g := g)
      hs point (Eventually.of_forall fun n => bound t (S n))
  rw [show (∑' I, g I) = 1 by simp [g]] at hlim
  exact hlim.congr fun n => (sieve t hs (S n) (hp n)).symm

end PrimeProduct

/-
 The logarithm of a finite product

The tangent inequalities at one give a quadratic remainder uniformly
for weights between zero and one half. The two product bounds then
control the remaining logarithmic difference.
-/

namespace PrimeLog

private lemma lower {x : ℝ} (hx : x ≤ 1/2) :
    -x - 2*x^2 ≤ Real.log (1-x) := by
  have hp : 0 < 1 - x := by linarith
  have h : (1 - x)⁻¹ ≤ 1 + x + 2*x^2 := by
    rw [inv_eq_one_div, div_le_iff₀ hp]
    nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx)]
  linarith [Real.one_sub_inv_le_log_of_pos hp]

end PrimeLog

open PrimeLog

private theorem logBound :
  ∀ a b C : ℝ, 0 < a → ∃ B : ℝ, ∀ (I : Type) (s : Finset I) (w : I → ℝ)
    (t z : ℝ), 0 < t → a ≤ t*z → t*z ≤ b →
    (∀ i ∈ s, w i ∈ Set.Icc (0 : ℝ) (1/2)) →
    (∑ i ∈ s, (w i)^2) ≤ C →
    (∏ i ∈ s, (1 - w i)) * z ∈ Set.Icc (1/2 : ℝ) 2 →
    |(∑ i ∈ s, w i) + Real.log t| ≤ B := by
  intro a b C ha
  refine ⟨max (Real.log b - Real.log (1/2)) (Real.log 2 - Real.log a + 2*C), ?_⟩
  intro I s w t z ht hlow hhigh hw hs hp
  have hz : 0 < z := pos_of_mul_pos_right (ha.trans_le hlow) ht.le
  let P := ∏ i ∈ s, (1 - w i)
  have hf (i) (hi : i ∈ s) : 0 < 1 - w i := by linarith [(hw i hi).2]
  have hP : 0 < P := Finset.prod_pos hf
  have hlog : Real.log P = ∑ i ∈ s, Real.log (1 - w i) :=
    Real.log_prod (fun i hi => (hf i hi).ne')
  have hup : Real.log P ≤ -(∑ i ∈ s, w i) := by
    rw [hlog, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i hi => by linarith [Real.log_le_sub_one_of_pos (hf i hi)]
  have hlo : -(∑ i ∈ s, w i) - 2*C ≤ Real.log P := by
    have he := Finset.sum_le_sum (s := s) fun i hi => lower (hw i hi).2
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum] at he
    linarith only [he, hs, hlog]
  have h1 := Real.log_le_log ha hlow
  have h2 := Real.log_le_log (mul_pos ht hz) hhigh
  have h3 : Real.log (1/2) ≤ Real.log (P*z) := Real.log_le_log (by norm_num) hp.1
  have h4 : Real.log (P*z) ≤ Real.log 2 := Real.log_le_log (mul_pos hP hz) hp.2
  rw [Real.log_mul ht.ne' hz.ne'] at h1 h2
  rw [Real.log_mul hP.ne' hz.ne'] at h3 h4
  apply abs_le.mpr
  constructor
  · have hi := le_max_right (Real.log b - Real.log (1/2)) (Real.log 2 - Real.log a + 2*C)
    linarith only [hi, h1, h4, hlo]
  · apply le_max_of_le_left
    linarith only [h2, h3, hup]

private theorem mertens :
  ∀ (D : Type) [Field D] [NumberField D],
    let s := fun n : ℕ => ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset.filter Prime)
    let w := fun (t : ℝ) (P : Ideal (𝓞 D)) =>
      (P.absNorm : ℝ)⁻¹ * Real.exp (-(t * Real.log P.absNorm))
    ∃ C : ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop,
      |(∑ P ∈ s n, w t P) + Real.log t| ≤ C ∧ (∑ P ∈ s n, (w t P)^2) ≤ C := by
  intro D _ _
  let s := fun n : ℕ => ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset.filter Prime)
  let w := fun (t : ℝ) (I : Ideal (𝓞 D)) =>
    (I.absNorm : ℝ)⁻¹ * Real.exp (-(t * Real.log I.absNorm))
  obtain ⟨h1, a, b, ha, hab⟩ := PrimePole.pole D
  let C := ∑' I, w 1 I
  obtain ⟨B, hB⟩ := logBound a b C ha
  refine ⟨max B C, ?_⟩
  filter_upwards [hab, self_mem_nhdsWithin] with t h ht
  have ht' : 0 < t := ht
  have he := PrimeProduct.product D t ht' h.1
  filter_upwards [he.eventually (Icc_mem_nhds (by norm_num : (1/2 : ℝ) < 1)
    (by norm_num : (1 : ℝ) < 2))] with n hn
  have hw (P) (hp : P ∈ s n) : w t P ∈ Set.Icc (0 : ℝ) ((P.absNorm : ℝ)⁻¹) ∧
      (2 : ℝ) ≤ P.absNorm := by
    have hP : Prime P := (Finset.mem_filter.mp hp).2
    have h0 := Ideal.absNorm_eq_zero_iff.not.mpr hP.ne_zero
    have h1 := Ideal.absNorm_eq_one_iff.not.mpr (Ideal.isPrime_of_prime hP).ne_top
    have he' : Real.exp (-(t * Real.log P.absNorm)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht'.le (Real.log_natCast_nonneg _)))
    refine ⟨⟨by unfold w; positivity, mul_le_of_le_one_right (by positivity) he'⟩, ?_⟩
    exact_mod_cast (show 2 ≤ P.absNorm by omega)
  have hs : (∑ P ∈ s n, (w t P)^2) ≤ C := by
    have hsummable : Summable (w 1) := h1
    refine le_trans (Finset.sum_le_sum ?_)
      (hsummable.sum_le_tsum (s n) (fun I _ => by unfold w; positivity))
    intro P hp
    obtain ⟨⟨hpos, hle⟩, h2⟩ := hw P hp
    have hsq : w 1 P = ((P.absNorm : ℝ)⁻¹)^2 := by
      unfold w
      rw [one_mul, Real.exp_neg, Real.exp_log (by linarith), sq]
    exact (pow_le_pow_left₀ hpos hle 2).trans_eq hsq.symm
  refine ⟨le_max_of_le_left (hB _ (s n) (w t) t _ ht' h.2.1 h.2.2 ?_ hs hn),
    le_max_of_le_right hs⟩
  intro P hp
  obtain ⟨⟨hpos, hle⟩, h2⟩ := hw P hp
  refine ⟨hpos, hle.trans ?_⟩
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num) h2

/-
 A norm estimate for split primes

All primes above the same base prime are conjugate. Their number is at
most the group order and their norms agree. If the common residual degree
is one, the Frobenius congruence is an inertia congruence. Outside an
explicit finite norm bound only the identity can satisfy it.
-/

namespace RelativeSplit

open NumberField Ideal
open scoped Classical Pointwise

private noncomputable def w (t : ℝ) (n : ℕ) :=
  (n : ℝ)⁻¹ * Real.exp (-(t * Real.log n))

private lemma wpow (t : ℝ) (n f : ℕ) : w t (n^f) = (w t n)^f := by
  unfold w
  rw [Nat.cast_pow, Real.log_pow, mul_pow, inv_pow, ← Real.exp_nat_mul]
  congr 2
  ring

private lemma wsmall (t : ℝ) (ht : 0 < t) (n : ℕ) (hn : 0 < n) :
    0 ≤ w t n ∧ w t n ≤ 1 := by
  have he : Real.exp (-(t * Real.log n)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht.le (Real.log_natCast_nonneg n)))
  refine ⟨by unfold w; positivity, ?_⟩
  exact (mul_le_of_le_one_right (by positivity) he).trans
    (inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ n from hn)))

private noncomputable def box (D : Type) [Field D] [NumberField D] (n : ℕ) :=
  (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset.filter Prime

private lemma mem {D : Type} [Field D] [NumberField D] (P : Ideal (𝓞 D)) (n : ℕ) :
    P ∈ box D n ↔ P.absNorm ≤ n ∧ Prime P := by simp [box]

variable (D E : Type) [Field D] [NumberField D] [Field E] [NumberField E]
    [Algebra D E] [IsGalois D E]

private lemma moved {g : Gal(E/D)} (h : g ≠ 1) : ∃ x : 𝓞 E, g • x ≠ x := by
  by_contra! he
  apply h
  ext z
  obtain ⟨x, y, _, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 E) (K := E) z
  have hf (u : 𝓞 E) : g (algebraMap (𝓞 E) E u) = algebraMap (𝓞 E) E u :=
    congrArg (algebraMap (𝓞 E) E) (he u)
  rw [map_div₀, hf, hf, AlgEquiv.one_apply]

private lemma bound :
    ∃ B : ℕ, ∀ (Q : Ideal (𝓞 E)) [Q.IsMaximal] (g : Gal(E/D)),
      (∀ x : 𝓞 E, g • x - x ^ Q.absNorm ∈ Q) → B < Q.absNorm → g = 1 := by
  let H := {g : Gal(E/D) // g ≠ 1}
  letI : Fintype H := Fintype.ofFinite H
  choose x hx using fun g : H => moved D E g.property
  let N := fun g : H => Ideal.absNorm (span {g.val • x g - x g})
  refine ⟨Finset.univ.sup N, ?_⟩
  intro Q _ g hg hq
  letI : Field (𝓞 E ⧸ Q) := Ideal.Quotient.field Q
  haveI : Finite (𝓞 E ⧸ Q) := Nat.finite_of_card_ne_zero
    ((lt_of_le_of_lt (Nat.zero_le _) hq).ne')
  letI : Fintype (𝓞 E ⧸ Q) := Fintype.ofFinite _
  have hin (u : 𝓞 E) : g • u - u ∈ Q := by
    have hpow : u ^ Q.absNorm - u ∈ Q := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sub_eq_zero]
      change (Ideal.Quotient.mk Q u) ^ Nat.card (𝓞 E ⧸ Q) = _
      rw [Nat.card_eq_fintype_card, FiniteField.pow_card]
    simpa only [sub_add_sub_cancel] using Q.add_mem (hg u) hpow
  by_contra h
  let j : H := ⟨g, h⟩
  have hp : 0 < N j := by
    apply Nat.pos_of_ne_zero
    unfold N
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot, sub_eq_zero]
    exact hx j
  have hd : Q.absNorm ∣ N j :=
    Ideal.absNorm_dvd_absNorm_of_le (Q.span_singleton_le_iff_mem.mpr (hin (x j)))
  exact hq.not_ge ((Nat.le_of_dvd hp hd).trans (Finset.le_sup (f := N) (Finset.mem_univ j)))

private lemma invariant : Algebra.IsInvariant (𝓞 D) (𝓞 E) Gal(E/D) := by
  refine ⟨fun x hx => ?_⟩
  have fixed (g : Gal(E/D)) : g (x : E) = (x : E) :=
    congrArg (algebraMap (𝓞 E) E) (hx g)
  obtain ⟨d, hd⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := D) (x : E)).mpr fixed
  have hint : IsIntegral ℤ d := by
    apply (isIntegral_algebraMap_iff (R := ℤ) (algebraMap D E).injective).mp
    rw [hd]
    exact RingOfIntegers.isIntegral_coe x
  exact ⟨⟨d, hint⟩, RingOfIntegers.ext hd⟩

private lemma compareAbove (P : Ideal (𝓞 D)) (Q : Ideal (𝓞 E)) [Q.IsMaximal] [Q.LiesOver P]
    (U : Finset (Ideal (𝓞 E))) (hU : ∀ J ∈ U, J.IsPrime ∧ J.under (𝓞 D) = P) :
    U.card ≤ Nat.card Gal(E/D) ∧ ∀ J ∈ U, J.absNorm = Q.absNorm := by
  haveI : Algebra.IsInvariant (𝓞 D) (𝓞 E) Gal(E/D) := invariant D E
  haveI : SMulCommClass Gal(E/D) (𝓞 D) (𝓞 E) := by
    constructor
    intro g x y
    change g • (algebraMap (𝓞 D) (𝓞 E) x * y) = algebraMap (𝓞 D) (𝓞 E) x * (g • y)
    have h : g • algebraMap (𝓞 D) (𝓞 E) x = algebraMap (𝓞 D) (𝓞 E) x :=
      RingOfIntegers.ext (g.commutes (x : D))
    rw [smul_mul', h]
  have he (J : U) : ∃ g : Gal(E/D), J.val = g • Q := by
    haveI := (hU J J.property).1
    exact Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 D) (𝓞 E) Gal(E/D) Q J.val
      ((Q.over_def P).symm.trans (hU J J.property).2.symm)
  choose e h using he
  constructor
  · have hinj : Function.Injective e := by
      intro J K he
      exact Subtype.ext ((h J).trans (by rw [he, h K]))
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_le_card_of_injective e hinj
  · intro J hJ
    haveI := (hU J hJ).1
    haveI : J.LiesOver P := ⟨(hU J hJ).2.symm⟩
    rw [← Ideal.absNorm_pow_inertiaDeg P J, ← Ideal.absNorm_pow_inertiaDeg P Q]
    have hje : J = e ⟨J, hJ⟩ • Q := h ⟨J, hJ⟩
    rw [hje, Ideal.inertiaDeg_smul]

theorem compare (a : Ideal (𝓞 D) → Gal(E/D))
    (ha : ∀ P : Ideal (𝓞 D), Prime P → ∃ Q : Ideal (𝓞 E),
      Q.IsMaximal ∧ Q.LiesOver P ∧ ∀ x : 𝓞 E, a P • x - x ^ P.absNorm ∈ Q) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → ∀ n : ℕ,
      (∑ Q ∈ box E n, w t Q.absNorm) ≤ C + (Nat.card Gal(E/D) : ℝ) *
        ((∑ P ∈ box D n with a P = 1, w t P.absNorm) +
          ∑ P ∈ box D n, (w t P.absNorm)^2) := by
  obtain ⟨B, hB⟩ := bound D E
  let d := (Nat.card Gal(E/D) : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  refine ⟨d * (box D B).card, ?_⟩
  intro t ht n
  have hm (Q) (hQ : Q ∈ box E n) : Q.under (𝓞 D) ∈ box D n := by
    obtain ⟨hle, hpr⟩ := (mem Q n).mp hQ
    haveI := Ideal.isPrime_of_prime hpr
    have h0 := Ideal.under_ne_bot (𝓞 D) (show Q ≠ ⊥ from hpr.ne_zero)
    have hpos := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr h0)
    have hpow := Nat.pow_le_pow_right hpos (show 1 ≤ Q.inertiaDeg (𝓞 D) from Q.inertiaDeg_pos _)
    rw [pow_one, Ideal.absNorm_pow_inertiaDeg _ Q] at hpow
    exact (mem _ _).mpr ⟨hpow.trans hle,
      Ideal.prime_of_isPrime h0 (Ideal.isPrime_of_liesOver Q _)⟩
  let bad := fun P : Ideal (𝓞 D) => if P.absNorm ≤ B then (1 : ℝ) else 0
  let base := fun P : Ideal (𝓞 D) => if a P = 1 then w t P.absNorm else 0
  let f := fun P : Ideal (𝓞 D) => bad P + (base P + (w t P.absNorm)^2)
  have herr : ∑ P ∈ box D n, bad P ≤ ((box D B).card : ℝ) := by
    have hsub : (box D n).filter (fun P => P.absNorm ≤ B) ⊆ box D B := by
      intro P hP
      obtain ⟨hn, hB'⟩ := Finset.mem_filter.mp hP
      exact (mem _ _).mpr ⟨hB', ((mem _ _).mp hn).2⟩
    unfold bad
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact Nat.cast_le.mpr (Finset.card_le_card hsub)
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine le_trans (b := ∑ P ∈ box D n, d * f P) ?_ ?_
  · refine Finset.sum_le_sum fun P hp => ?_
    have hpr := ((mem _ _).mp hp).2
    have hpos := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hpr.ne_zero)
    obtain ⟨Q, hQ, hover, hx⟩ := ha P hpr
    let U := (box E n).filter (fun J => J.under (𝓞 D) = P)
    have hU (J) (hJ : J ∈ U) : J.IsPrime ∧ J.under (𝓞 D) = P := by
      obtain ⟨hn, he⟩ := Finset.mem_filter.mp hJ
      exact ⟨Ideal.isPrime_of_prime ((mem _ _).mp hn).2, he⟩
    obtain ⟨hcount, he⟩ := compareAbove D E P Q U hU
    obtain ⟨hw, hw1⟩ := wsmall t ht P.absNorm hpos
    have hbad : 0 ≤ bad P := by unfold bad; split <;> simp
    have hbase : 0 ≤ base P := by unfold base; split <;> simp [hw]
    have hf : 0 ≤ f P := add_nonneg hbad (add_nonneg hbase (sq_nonneg _))
    have hweight : w t Q.absNorm ≤ f P := by
      by_cases hq : P.absNorm = Q.absNorm
      · rw [← hq]
        by_cases hb : P.absNorm ≤ B
        · have hbad' : bad P = 1 := if_pos hb
          unfold f
          linarith [sq_nonneg (w t P.absNorm)]
        · rw [hq] at hx hb
          have haP := hB Q (a P) hx (lt_of_not_ge hb)
          have hb' : base P = w t P.absNorm := if_pos haP
          unfold f
          linarith [sq_nonneg (w t P.absNorm)]
      have hpow := Ideal.absNorm_pow_inertiaDeg P Q
      have hdeg : 2 ≤ Q.inertiaDeg (𝓞 D) := by
        have hh := Q.inertiaDeg_pos (𝓞 D)
        by_contra! hh'
        rw [show Q.inertiaDeg (𝓞 D) = 1 by omega, pow_one] at hpow
        exact hq hpow
      rw [← hpow, wpow]
      exact (pow_le_pow_of_le_one hw hw1 hdeg).trans
        ((le_add_of_nonneg_left hbase).trans (le_add_of_nonneg_left hbad))
    calc
      _ ≤ ∑ _ ∈ U, f P := Finset.sum_le_sum fun J hJ => by rw [he J hJ]; exact hweight
      _ = (U.card : ℝ) * f P := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcount) hf
  · rw [← Finset.mul_sum]
    unfold f
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, mul_add, Finset.sum_filter]
    exact add_le_add_left (mul_le_mul_of_nonneg_left herr hd) _

end RelativeSplit

theorem proof : Mass := by
  intro D E _ _ _ _ _ _ a ha
  obtain ⟨A, hA⟩ := mertens D
  obtain ⟨B, hB⟩ := mertens E
  obtain ⟨C, hC⟩ := RelativeSplit.compare D E a ha
  let d := (Nat.card Gal(E/D) : ℝ)
  refine ⟨max A (A + B + C + d*A), ?_⟩
  filter_upwards [hA, hB, self_mem_nhdsWithin] with t htD htE ht
  filter_upwards [htD, htE] with n hnD hnE
  refine ⟨le_max_of_le_right ?_, le_max_of_le_left hnD.2⟩
  have hu := (abs_le.mp hnD.1).2
  have hl := (abs_le.mp hnE.1).1
  have hsq := mul_le_mul_of_nonneg_left hnD.2 (Nat.cast_nonneg (α := ℝ) (Nat.card Gal(E/D)))
  unfold d
  have hc := hC t ht n
  unfold RelativeSplit.box RelativeSplit.w at hc
  linarith only [hu, hl, hsq, hc]

end Zeta


private theorem ray_count : Count :=
  Classes.main (Geometry.main Cells.proof Shape.proof Decompose.proof)
    Cone.proof FiniteClass.proof

private theorem ray_limit (D : Type) [Field D] [NumberField D]
    (M : Ideal (𝓞 D)) (hM : M ≠ 0)
    (c : Ideal (𝓞 D) →*₀ ℂ) (hc : ∀ I, ‖c I‖ ≤ 1)
    (hm :
      let good := fun I : Ideal (𝓞 D) => I ≠ 0 ∧
        ∀ P ∈ (normalizedFactors M).toFinset, ¬ P ∣ I
      let principal := fun x : 𝓞 D => x ≠ 0 ∧ x - 1 ∈ M ∧
        ∀ σ : D →+* ℝ, 0 < σ (x : D)
      (∃ J, good J ∧ c J ≠ 1) ∧ ∀ x, principal x → c (Ideal.span {x}) = 1) :
    ∃ l : ℂ, Tendsto (fun n : ℕ =>
      ∑ I ∈ ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset), c I * (((I.absNorm : ℝ)⁻¹ : ℝ) : ℂ))
        atTop (𝓝 l) := by
  let F := (normalizedFactors M).toFinset
  let good := fun I : Ideal (𝓞 D) => I ≠ 0 ∧ ∀ P ∈ F, ¬ P ∣ I
  let s := fun n : ℕ => ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset).filter good
  have hf (P) (hP : P ∈ F) : Prime P :=
    prime_of_normalized_factor P (Multiset.mem_toFinset.mp hP)
  obtain ⟨⟨J, hJ, hj⟩, hpr⟩ := hm
  obtain ⟨q, T, r, C, hr, hr1, hC, hq, hrel, hcnt⟩ := ray_count D M hM J hJ
  have hgood (I) (hi : good I) : good (J*I) := by
    refine ⟨mul_ne_zero hJ.1 hi.1, fun P hP hd => ?_⟩
    exact ((hf P hP).dvd_or_dvd hd).elim (hJ.2 P hP) (hi.2 P hP)
  have hclass (k : ℕ) : ∃ z : ℂ, ∀ I, good I → q I = k → z = c I := by
    by_cases h : ∃ I, good I ∧ q I = k
    · obtain ⟨I, hi, he⟩ := h
      refine ⟨c I, fun K hk hK => ?_⟩
      obtain ⟨x, y, hx, hy, hxy⟩ := hrel I K hi hk (he.trans hK.symm)
      simpa only [map_mul, hpr x hx, hpr y hy, mul_one] using congrArg c hxy
    · exact ⟨0, fun I hi he => (h ⟨I, hi, he⟩).elim⟩
  choose v hv using hclass
  have lift (n) (I) (hI : I ∈ s n) :
      q I ∈ T ∧ q (J*I) ∈ T ∧ v (q I) = c I ∧ v (q (J*I)) = c J * c I := by
    have hi : good I := (Finset.mem_filter.mp hI).2
    exact ⟨hq I hi, hq _ (hgood I hi), hv _ I hi rfl,
      (hv _ _ (hgood I hi) rfl).trans (map_mul c J I)⟩
  obtain ⟨B, hB, hnorm⟩ := cancel _ s c (c J) hj q (fun I => q (J*I)) T v r C hC lift hcnt
  exact RestoreAux.proof D c hc F hf r B hr hr1 hB hnorm

namespace EulerFourier

open scoped Classical

private lemma log_bound {z : ℂ} (h : ‖z‖ ≤ 1/2) :
    Real.log ‖1-z‖ ≤ ‖z‖^2 - z.re := by
  have ht := Complex.norm_log_one_add_sub_self_le (z := -z) (by rw [norm_neg]; linarith)
  rw [norm_neg, sub_neg_eq_add, ← sub_eq_add_neg] at ht
  have hi : (1 - ‖z‖)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    linarith
  have hb := (Complex.re_le_norm (Complex.log (1-z) + z)).trans ht
  rw [Complex.add_re, Complex.log_re] at hb
  linarith [mul_le_mul_of_nonneg_left hi (sq_nonneg ‖z‖)]

private lemma ortho {G : Type} [AddCommGroup G] [Fintype G] (g : G) :
    (∑ ψ ∈ (Finset.univ : Finset (AddChar G ℂ)).erase 0, (ψ g).re) =
      (if g = 0 then (Nat.card G : ℝ) else 0) - 1 := by
  have h := AddChar.sum_apply_eq_ite g
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : AddChar G ℂ))] at h
  have e := congrArg Complex.re h
  rw [Complex.add_re, Complex.re_sum] at e
  rw [eq_sub_iff_add_eq, add_comm, Nat.card_eq_fintype_card]
  by_cases hg : g = 0 <;> simpa only [hg, ↓reduceIte, AddChar.zero_apply,
    Complex.one_re, Complex.zero_re, Complex.natCast_re] using e

end EulerFourier

open EulerFourier
open scoped Classical

private theorem fourier :
  ∀ (G I : Type) [AddCommGroup G] [Fintype G]
    (s : Finset I) (a : I → G) (w : I → ℝ) (C B : ℝ),
    (∀ i ∈ s, w i ∈ Set.Icc (0 : ℝ) (1/2)) →
    (∑ i ∈ s, w i) - (Nat.card G : ℝ) * (∑ i ∈ s with a i = 0, w i) ≤ C →
    (∑ i ∈ s, (w i)^2) ≤ B →
    let U := (Finset.univ : Finset (AddChar G ℂ)).erase 0
    Real.exp (-(C + (U.card : ℝ)*B)) ≤
      ∏ χ ∈ U, ‖(∏ i ∈ s, (1 - χ (a i) * (w i : ℂ)))⁻¹‖ := by
  intro G I _ _ s a w C B hw hsum hsquare
  let U := (Finset.univ : Finset (AddChar G ℂ)).erase 0
  let z := fun (ψ : AddChar G ℂ) (i : I) => ψ (a i) * (w i : ℂ)
  let L := fun ψ i => Real.log ‖1 - z ψ i‖
  have hz (ψ) (i) (hi : i ∈ s) : ‖z ψ i‖ = w i := by
    unfold z
    rw [norm_mul, AddChar.norm_apply, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hw i hi).1]
  have hpart (ψ) : ‖(∏ i ∈ s, (1 - z ψ i))⁻¹‖ = Real.exp (-(∑ i ∈ s, L ψ i)) := by
    rw [norm_inv, norm_prod, Real.exp_neg, Real.exp_sum]
    congr 1
    refine Finset.prod_congr rfl fun i hi => (Real.exp_log (norm_pos_iff.mpr ?_)).symm
    apply sub_ne_zero.mpr
    intro h
    have hx := (hz ψ i hi).trans_le (hw i hi).2
    rw [← h, norm_one] at hx
    norm_num at hx
  have hreal :
      (∑ ψ ∈ U, ∑ i ∈ s, (z ψ i).re) =
      (Nat.card G : ℝ) * (∑ i ∈ s with a i = 0, w i) - ∑ i ∈ s, w i := by
    rw [Finset.sum_comm, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [z, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      ← Finset.sum_mul, U, ortho]
    split <;> ring
  have hall : (∑ ψ ∈ U, ∑ i ∈ s, L ψ i) ≤ C + (U.card : ℝ)*B := by
    have hsingle (ψ) :
        (∑ i ∈ s, L ψ i) ≤ B - (∑ i ∈ s, (z ψ i).re) := by
      refine le_trans ?_ (sub_le_sub hsquare le_rfl)
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i hi => ?_
      have h := log_bound ((hz ψ i hi).trans_le (hw i hi).2)
      rw [hz ψ i hi] at h
      exact h
    refine (Finset.sum_le_sum (s := U) fun ψ _ => hsingle ψ).trans ?_
    rw [Finset.sum_sub_distrib, hreal, Finset.sum_const, nsmul_eq_mul]
    linarith
  change _ ≤ ∏ ψ ∈ U, ‖(∏ i ∈ s, (1 - z ψ i))⁻¹‖
  simp_rw [hpart]
  rw [← Real.exp_sum, Finset.sum_neg_distrib]
  exact Real.exp_le_exp.mpr (neg_le_neg hall)


private theorem upper {J : Type} (s : Finset J) (L : J → ℕ → ℝ → ℂ)
    (hl : ∀ j ∈ s, ∃ l : ℂ, ∀ ε : ℝ, 0 < ε → ∃ A ∈ Set.Ioc (0 : ℝ) 1,
      ∀ b ∈ Set.Ioc (0 : ℝ) A, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc b A,
        ‖L j n t - l‖ ≤ ε) :
    ∃ K : ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop,
      (∏ i ∈ s, ‖L i n t‖) < Real.exp K := by
  choose! l h using hl
  let F := (𝓝[>] (0 : ℝ)).curry (atTop : Filter ℕ)
  have ht (i) (hi : i ∈ s) : Tendsto (fun x : ℝ × ℕ => L i x.2 x.1) F (𝓝 (l i)) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    obtain ⟨A, hA, hlim⟩ := h i hi (ε/2) (half_pos hε)
    unfold F
    rw [eventually_curry_iff]
    filter_upwards [Ioc_mem_nhdsGT hA.1] with t ht
    filter_upwards [hlim t ht] with n hn
    rw [dist_eq_norm]
    exact (hn t ⟨le_rfl, ht.2⟩).trans_lt (half_lt_self hε)
  have hprod := tendsto_finsetProd s (fun i hi => (ht i hi).norm)

  let B := ∏ i ∈ s, ‖l i‖
  have hB : 0 ≤ B := Finset.prod_nonneg (fun _ _ => norm_nonneg _)
  have hb : B < Real.exp (Real.log (B + 1)) := by
    rw [Real.exp_log (by linarith : 0 < B + 1)]
    linarith
  have hu := hprod.eventually (gt_mem_nhds hb)
  unfold F at hu
  rw [eventually_curry_iff] at hu
  exact ⟨Real.log (B + 1), hu⟩


/-- A finite quotient of a narrow ray group in which identity-Frobenius
primes vanish has order at most the degree of the Galois extension.
Extend the ray map by zero on prime divisors of the modulus and then
additively on products. No agreement with nonidentity symbols is required. -/
theorem index_le (D E : Type) [Field D] [NumberField D] [Field E] [NumberField E]
    [Algebra D E] [IsGalois D E]
    (a : Ideal (𝓞 D) → Gal(E/D))
    (ha : ∀ P : Ideal (𝓞 D), Prime P → ∃ Q : Ideal (𝓞 E),
      Q.IsMaximal ∧ Q.LiesOver P ∧ ∀ x : 𝓞 E, a P • x - x ^ P.absNorm ∈ Q)
    (G : Type) [AddCommGroup G] [Finite G]
    (M : Ideal (𝓞 D)) (hM : M ≠ 0) (r : Ideal (𝓞 D) → G)
    (hunit : r 1 = 0)
    (hmul : ∀ I J : Ideal (𝓞 D), I ≠ 0 → J ≠ 0 → r (I * J) = r I + r J)
    (hrep : ∀ g : G, ∃ J : Ideal (𝓞 D), J ≠ 0 ∧
      (∀ P ∈ (normalizedFactors M).toFinset, ¬ P ∣ J) ∧ r J = g)
    (hprincipal : ∀ x : 𝓞 D, x ≠ 0 → x - 1 ∈ M → (∀ σ : D →+* ℝ, 0 < σ (x : D)) →
      r (Ideal.span {x}) = 0)
    (hsplit : ∀ P : Ideal (𝓞 D), Prime P → a P = 1 → r P = 0) :
    Nat.card G ≤ Nat.card Gal(E/D) := by
  letI : Fintype G := Fintype.ofFinite G
  let U := (Finset.univ : Finset (AddChar G ℂ)).erase 0
  let s := fun n : ℕ => ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset.filter Prime)
  let w := fun (t : ℝ) (P : Ideal (𝓞 D)) =>
    (P.absNorm : ℝ)⁻¹ * Real.exp (-(t * Real.log P.absNorm))
  let L := fun (ψ : AddChar G ℂ) (n : ℕ) (t : ℝ) =>
    (∏ P ∈ s n, (1 - ψ (r P) * (w t P : ℂ)))⁻¹
  obtain ⟨K, hK⟩ := upper U L (by
    intro ψ hψ
    let c : Ideal (𝓞 D) →*₀ ℂ :=
      { toFun := fun I => if I = 0 then 0 else ψ (r I)
        map_zero' := by simp
        map_one' := by simp only [if_neg one_ne_zero, hunit, AddChar.map_zero_eq_one]
        map_mul' := by
          intro I J
          by_cases hi : I = 0
          · simp [hi]
          by_cases hj : J = 0
          · simp [hj]
          simp only [if_neg hi, if_neg hj, if_neg (mul_ne_zero hi hj), hmul I J hi hj, AddChar.map_add_eq_mul] }
    have he (I) (hi : I ≠ 0) : c I = ψ (r I) := if_neg hi
    have hc (I) : ‖c I‖ ≤ 1 := by
      by_cases hi : I = 0
      · rw [hi, map_zero, norm_zero]; exact zero_le_one
      rw [he I hi]
      exact (ψ.norm_apply _).le
    have hn : ∃ g, ψ g ≠ 1 := by
      by_contra! h
      apply (Finset.mem_erase.mp hψ).1
      apply AddChar.ext
      intro g
      exact h g
    obtain ⟨g, hg⟩ := hn
    obtain ⟨J, hj, hjM, hjg⟩ := hrep g
    have hl := ray_limit D M hM c hc (by
      refine ⟨⟨J, ⟨hj, hjM⟩, ?_⟩, ?_⟩
      · rw [he J hj, hjg]
        exact hg
      · intro x hx
        rw [he _ (Ideal.span_singleton_eq_bot.not.mpr hx.1),
          hprincipal x hx.1 hx.2.1 hx.2.2]
        simp)
    exact Euler.proof D (fun P => ψ (r P)) c hc (fun P hp => he P hp.ne_zero) hl)
  obtain ⟨C, hC⟩ := Zeta.proof D E a ha
  obtain ⟨A, hA⟩ := Zeta.mertens D
  by_contra! hcard
  let d := (Nat.card Gal(E/D) : ℝ)
  let R := C + (U.card : ℝ) * C + K
  have hlarge := Real.tendsto_log_nhdsGT_zero.eventually
    (eventually_lt_atBot (-A - (d * R + C)))
  obtain ⟨t, htK, htC, htA, htlog, ht0⟩ :=
    (hK.and (hC.and (hA.and (hlarge.and self_mem_nhdsWithin)))).exists
  obtain ⟨n, hnK, hnC, hnA⟩ := (htK.and (htC.and htA)).exists
  have hw : ∀ P ∈ s n, w t P ∈ Set.Icc (0 : ℝ) (1/2) := by
    intro P hp
    have hP : Prime P := (Finset.mem_filter.mp hp).2
    have h0 := Ideal.absNorm_eq_zero_iff.not.mpr hP.ne_zero
    have h1 := Ideal.absNorm_eq_one_iff.not.mpr (Ideal.isPrime_of_prime hP).ne_top
    have hN : (2 : ℝ) ≤ P.absNorm := by exact_mod_cast (show 2 ≤ P.absNorm by omega)
    have hlog := Real.log_nonneg (show (1 : ℝ) ≤ P.absNorm by linarith)
    have he : Real.exp (-(t * Real.log P.absNorm)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (le_of_lt ht0) hlog))
    refine ⟨by unfold w; positivity, (mul_le_of_le_one_right (by positivity) he).trans ?_⟩
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hN

  let S := ∑ P ∈ s n, w t P
  let Z := ∑ P ∈ s n with r P = 0, w t P
  have hD : d * R + C < S := by
    have hl : -A ≤ S + Real.log t := (abs_le.mp hnA.1).1
    change Real.log t < -A - (d * R + C) at htlog
    linarith only [hl, htlog]
  have hsub : (∑ P ∈ s n with a P = 1, w t P) ≤ Z := by
    unfold Z
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro P hp
      obtain ⟨hi, haP⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hi, hsplit P (Finset.mem_filter.mp hi).2 haP⟩
    · intro P hp _
      exact (hw P (Finset.mem_filter.mp hp).1).1
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hcontrol : S - d * Z ≤ C :=
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hsub hd) S).trans hnC.1
  have hr : R < Z := by
    by_contra! hz
    linarith only [mul_le_mul_of_nonneg_left hz hd, hcontrol, hD]
  have hz : 0 ≤ Z :=
    Finset.sum_nonneg (fun P hp => (hw P (Finset.mem_filter.mp hp).1).1)
  have hdeg : d + 1 ≤ (Nat.card G : ℝ) := by
    unfold d
    exact_mod_cast (show Nat.card Gal(E/D) + 1 ≤ Nat.card G from hcard)
  have hb : S - (Nat.card G : ℝ) * Z ≤ C - R := by
    linarith only [mul_le_mul_of_nonneg_right hdeg hz, hr, hcontrol]
  have hlow := fourier G _ (s n) r (w t) (C - R) C hw hb hnC.2
  have hlimit : Real.exp (-((C - R) + (U.card : ℝ) * C)) < Real.exp K :=
    hlow.trans_lt hnK
  have hcontra := Real.exp_lt_exp.mp hlimit
  unfold R at hcontra
  linarith only [hcontra]

end NormUpper

namespace JointRay

open NumberField Ideal UniqueFactorizationMonoid
open scoped Classical

variable {D : Type} [Field D] [NumberField D]
variable {G : Type} [CommGroup G] [Finite G]

def away (M I : Ideal (𝓞 D)) : Prop :=
  I ≠ 0 ∧ ∀ P ∈ (normalizedFactors M).toFinset, ¬ P ∣ I

structure Labels (M : Ideal (𝓞 D)) (f : Ideal (𝓞 D) → G) : Prop where
  zero : f 0 = 1
  one : f 1 = 1
  mul : ∀ I J, I ≠ 0 → J ≠ 0 → f (I * J) = f I * f J
  bad : ∀ P, Prime P → ¬ away M P → f P = 1
  ray : ∀ x : 𝓞 D, x ≠ 0 → x - 1 ∈ M → (∀ σ : D →+* ℝ, 0 < σ (x : D)) →
    f (Ideal.span {x}) = 1

variable {M : Ideal (𝓞 D)} {f : Ideal (𝓞 D) → G}

private lemma away_one (M : Ideal (𝓞 D)) : away M 1 := by
  refine ⟨one_ne_zero, fun P hP hd => ?_⟩
  exact (prime_of_normalized_factor P (Multiset.mem_toFinset.mp hP)).not_unit
    (isUnit_of_dvd_one hd)

private lemma away_mul {I J : Ideal (𝓞 D)} (hi : away M I) (hj : away M J) :
    away M (I * J) := by
  refine ⟨mul_ne_zero hi.1 hj.1, fun P hp hd => ?_⟩
  have h := prime_of_normalized_factor P (Multiset.mem_toFinset.mp hp)
  exact (h.dvd_or_dvd hd).elim (hi.2 P hp) (hj.2 P hp)

lemma Labels.strip (h : Labels M f) (I : Ideal (𝓞 D)) :
    ∃ J, away M J ∧ f J = f I := by
  refine induction_on_prime I ?_ ?_ ?_
  · exact ⟨1, away_one M, h.one.trans h.zero.symm⟩
  · intro J hj
    have he : J = 1 := (Ideal.isUnit_iff.mp hj).trans Ideal.one_eq_top.symm
    exact ⟨1, away_one M, by rw [he]⟩
  intro J P hj hp ih
  obtain ⟨K, hk, he⟩ := ih
  rw [h.mul P J hp.ne_zero hj]
  by_cases ha : away M P
  · exact ⟨P * K, away_mul ha hk, by rw [h.mul P K hp.ne_zero hk.1, he]⟩
  exact ⟨K, hk, by rw [h.bad P hp ha, one_mul, he]⟩

def Labels.image (h : Labels M f) : Subgroup G where
  carrier := Set.range f
  one_mem' := ⟨1, h.one⟩
  mul_mem' := by
    rintro _ _ ⟨I, rfl⟩ ⟨J, rfl⟩
    obtain ⟨K, hk, he⟩ := h.strip I
    obtain ⟨L, hl, hd⟩ := h.strip J
    exact ⟨K * L, by rw [h.mul K L hk.1 hl.1, he, hd]⟩
  inv_mem' := by
    rintro _ ⟨I, rfl⟩
    obtain ⟨J, hj, he⟩ := h.strip I
    have hp (k : ℕ) : f (J ^ k) = f J ^ k := by
      induction k with
      | zero => rw [pow_zero, pow_zero, h.one]
      | succ k ih => rw [pow_succ, h.mul _ _ (pow_ne_zero _ hj.1) hj.1, ih, pow_succ]
    refine ⟨J ^ (Nat.card G - 1), ?_⟩
    rw [hp, he, ← mul_eq_one_iff_eq_inv, ← pow_succ,
      Nat.sub_one_add_one_eq_of_pos Nat.card_pos, pow_card_eq_one']

def Labels.lift (h : Labels M f) (I : Ideal (𝓞 D)) : h.image := ⟨f I, I, rfl⟩

theorem Labels.bound (h : Labels M f) (hm : M ≠ 0)
    (E : Type) [Field E] [NumberField E] [Algebra D E] [IsGalois D E]
    (a : Ideal (𝓞 D) → Gal(E/D))
    (ha : ∀ P : Ideal (𝓞 D), Prime P → ∃ Q : Ideal (𝓞 E),
      Q.IsMaximal ∧ Q.LiesOver P ∧ ∀ x : 𝓞 E, a P • x - x ^ P.absNorm ∈ Q)
    (hs : ∀ P, Prime P → away M P → a P = 1 → f P = 1) :
    Nat.card h.image ≤ Nat.card Gal(E/D) := by
  change Nat.card (Additive h.image) ≤ _
  refine NormUpper.index_le D E a ha (Additive h.image) M hm
    (fun I => Additive.ofMul (h.lift I)) ?_ ?_ ?_ ?_ ?_
  · exact congrArg Additive.ofMul (show h.lift 1 = 1 from Subtype.ext h.one)
  · intro I J hi hj
    exact congrArg Additive.ofMul (show h.lift (I * J) = h.lift I * h.lift J from
      Subtype.ext (h.mul I J hi hj))
  · intro g
    obtain ⟨I, hi⟩ : ∃ I, f I = (g.toMul : G) := g.toMul.property
    obtain ⟨J, hj, he⟩ := h.strip I
    exact ⟨J, hj.1, hj.2, congrArg Additive.ofMul
      (show h.lift J = g.toMul from Subtype.ext (he.trans hi))⟩
  · intro x hx hxM hxpos
    exact congrArg Additive.ofMul (show h.lift (Ideal.span {x}) = 1 from
      Subtype.ext (h.ray x hx hxM hxpos))
  intro P hp he
  have hu : f P = 1 := by
    by_cases hv : away M P
    · exact hs P hp hv he
    exact h.bad P hp hv
  exact congrArg Additive.ofMul (show h.lift P = 1 from Subtype.ext hu)

end JointRay

-- Apache-2.0. Copyright 2026 Levent Alpöge (original) and Andrew V. Sutherland (readable edition).
-- Combined imports and isolated scopes. See the accompanying LICENSE and NOTICE.
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/ArtinReciprocity/NumberFieldIsGaloisCondition.lean
section
namespace DeductionImpl

namespace ArtinReciprocity

open NumberField NumberField.InfinitePlace

noncomputable section

open scoped Classical

variable (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

def valuationBound_3 (p : Ideal (𝓞 K)) : Gal(M/K) :=
  if h : ∃ σ : Gal(M/K), ∃ Q : Ideal (𝓞 M), Q.IsMaximal ∧ Q.under (𝓞 K) = p ∧
      IsArithFrobAt (𝓞 K) σ Q then h.choose else 1

end

end ArtinReciprocity

end DeductionImpl
end

-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/ArtinReciprocity/RelNormSpanSingletonMulSpanSingleton.lean
section
namespace DeductionImpl

namespace ArtinReciprocity

namespace AlgebraMapCondition_5

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

theorem idealNeIsCoprime_2 {a : 𝓞 K} (ha : a ≠ 0) (h1 : a - 1 ∈ m) :
    Ideal.span {a} ≠ ⊥ ∧ IsCoprime (Ideal.span {a}) m := by
  refine ⟨by simpa [Ideal.span_singleton_eq_bot] using ha, ?_⟩
  rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
  have e : (1 : 𝓞 K) = a + -(a - 1) := by ring
  rw [e]
  exact Submodule.mem_sup.mpr ⟨a, Ideal.mem_span_singleton_self a, -(a - 1), m.neg_mem h1, rfl⟩

end AlgebraMapCondition_5

end ArtinReciprocity

end DeductionImpl
end

noncomputable section

namespace SignedIdealBridge

open NumberField Ideal UniqueFactorizationMonoid JointRay
open DeductionImpl.ArtinReciprocity
open DeductionImpl.ArtinReciprocity.AlgebraMapCondition_5
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L] {m : Ideal (𝓞 K)}

theorem away_iff (hm : m ≠ 0) (I : Ideal (𝓞 K)) :
    away m I ↔ I ≠ ⊥ ∧ IsCoprime I m := by
  constructor
  · intro h
    refine ⟨h.1, Ideal.coprime_of_no_prime_ge fun P hi hle hp => ?_⟩
    have hne : P ≠ ⊥ := fun he => h.1 (le_bot_iff.mp (hi.trans he.le))
    have hP : P ∈ normalizedFactors m :=
      (UniqueFactorizationMonoid.mem_normalizedFactors_iff hm).mpr
        ⟨Ideal.prime_of_isPrime hne hp, Ideal.dvd_iff_le.mpr hle⟩
    exact h.2 P (Multiset.mem_toFinset.mpr hP) (Ideal.dvd_iff_le.mpr hi)
  rintro ⟨hI, hc⟩
  refine ⟨hI, fun P hp hd => ?_⟩
  have H := Multiset.mem_toFinset.mp hp
  exact (prime_of_normalized_factor P H).not_unit
    (hc.isUnit_of_dvd' hd (dvd_of_mem_normalizedFactors H))

theorem degree_one {P : Ideal (𝓞 K)} (hp : Prime P) {Q : Ideal (𝓞 L)}
    [Q.IsMaximal] [Q.LiesOver P] (he : ∀ x : 𝓞 L, x - x ^ P.absNorm ∈ Q) :
    Q.inertiaDeg (𝓞 K) = 1 := by
  haveI : P.IsMaximal := Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime hp) hp.ne_zero
  have hp0 := Ideal.absNorm_eq_zero_iff.not.mpr hp.ne_zero
  have hp1 := Ideal.absNorm_eq_one_iff.not.mpr (Ideal.isPrime_of_prime hp).ne_top
  have hpos : 1 < P.absNorm := by omega
  have hpow := Ideal.absNorm_pow_inertiaDeg P Q
  have hQ : Q.absNorm ≠ 0 := by rw [← hpow]; exact pow_ne_zero _ hp0
  letI : Field (𝓞 L ⧸ Q) := Ideal.Quotient.field Q
  letI : Finite (𝓞 L ⧸ Q) := Nat.finite_of_card_ne_zero hQ
  letI : Fintype (𝓞 L ⧸ Q) := Fintype.ofFinite _
  have hall (y : 𝓞 L ⧸ Q) : y = y ^ P.absNorm := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr (he x)
    rw [map_sub, map_pow, sub_eq_zero] at h
    exact h
  have hd : Q.absNorm - 1 ∣ P.absNorm - 1 := by
    change Nat.card (𝓞 L ⧸ Q) - 1 ∣ _
    rw [Nat.card_eq_fintype_card, ← FiniteField.forall_pow_eq_one_iff]
    intro u
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    apply mul_right_cancel₀ u.ne_zero
    rw [← pow_succ, Nat.sub_one_add_one_eq_of_pos (by omega : 0 < P.absNorm),
      one_mul, ← hall]
  have hle := Nat.le_of_dvd (by omega : 0 < P.absNorm - 1) hd
  have hdpos := Q.inertiaDeg_pos (𝓞 K)
  by_contra hn
  have hlt := pow_lt_pow_right₀ hpos (show 1 < Q.inertiaDeg (𝓞 K) by omega)
  rw [pow_one, hpow] at hlt
  omega

theorem rational_support {N : ℕ} (hN : 0 < N) {P : Ideal (𝓞 K)} (hp : Prime P)
    (h : away (Ideal.span {(N : 𝓞 K)}) P) : P.absNorm.Coprime N := by
  haveI : P.IsMaximal := Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime hp) hp.ne_zero
  have hm : Ideal.span {(N : 𝓞 K)} ≠ 0 :=
    Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hN.ne')
  have hc := ((away_iff hm P).mp h).2
  obtain ⟨p, n, hn, hmem, hpr, he⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  rw [he, Nat.coprime_pow_left_iff hn, hpr.coprime_iff_not_dvd]
  rintro ⟨k, rfl⟩
  apply hp.not_unit
  apply hc.isUnit_of_dvd
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem, Nat.cast_mul]
  exact P.mul_mem_right _ hmem

end SignedIdealBridge

end


noncomputable section

namespace PrimeComparison
open NumberField Ideal UniqueFactorizationMonoid SignedIdealBridge
open DeductionImpl.ArtinReciprocity
open DeductionImpl.ArtinReciprocity.AlgebraMapCondition_5
open scoped Classical Pointwise


private theorem canonical (D E : Type) [Field D] [NumberField D] [Field E] [NumberField E]
    [Algebra D E] [IsGalois D E] (P : Ideal (𝓞 D)) (hp : Prime P) :
    ∃ Q : Ideal (𝓞 E), Q.IsMaximal ∧ Q.LiesOver P ∧
      ∀ x : 𝓞 E, valuationBound_3 D E P • x - x ^ P.absNorm ∈ Q := by
  haveI : SMulCommClass Gal(E/D) (𝓞 D) (𝓞 E) := by
    constructor
    intro σ x y
    change σ • (algebraMap (𝓞 D) (𝓞 E) x * y) = algebraMap (𝓞 D) (𝓞 E) x * (σ • y)
    have hf : σ • algebraMap (𝓞 D) (𝓞 E) x = algebraMap (𝓞 D) (𝓞 E) x :=
      RingOfIntegers.ext (σ.commutes (x : D))
    rw [smul_mul', hf]
  haveI : Algebra.IsInvariant (𝓞 D) (𝓞 E) Gal(E/D) := by
    refine ⟨fun x hx => ?_⟩
    have fixed (σ : Gal(E/D)) : σ (x : E) = (x : E) :=
      congrArg (algebraMap (𝓞 E) E) (hx σ)
    obtain ⟨d, hd⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := D) (x : E)).mpr fixed
    have hint : IsIntegral ℤ d := by
      apply (isIntegral_algebraMap_iff (R := ℤ) (algebraMap D E).injective).mp
      rw [hd]
      exact RingOfIntegers.isIntegral_coe x
    exact ⟨⟨d, hint⟩, RingOfIntegers.ext hd⟩
  letI : P.IsMaximal := (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
  obtain ⟨V,hV,hVP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) P
  letI := hV
  letI := hVP
  letI : Finite (𝓞 E ⧸ V) := Ring.HasFiniteQuotients.finiteQuotient
    (Ring.ne_bot_of_isMaximal_of_not_isField hV (RingOfIntegers.not_isField E))
  have ex : ∃ σ : Gal(E/D), ∃ Q : Ideal (𝓞 E), Q.IsMaximal ∧ Q.under (𝓞 D) = P ∧
      IsArithFrobAt (𝓞 D) σ Q :=
    ⟨_,V,hV,hVP.over.symm,IsArithFrobAt.arithFrobAt (𝓞 D) Gal(E/D) V⟩
  obtain ⟨Q,hQ,he,hf⟩ := ex.choose_spec
  refine ⟨Q,hQ,⟨he.symm⟩,?_⟩
  intro x
  have eq := hf x
  rw [he] at eq
  rw [valuationBound_3,dif_pos ex]
  exact eq

end PrimeComparison
end

noncomputable section
namespace Sprint20
open NumberField Ideal UniqueFactorizationMonoid JointRay SignedIdealBridge
open DeductionImpl.ArtinReciprocity
open DeductionImpl.ArtinReciprocity.AlgebraMapCondition_5
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {G : Type} [CommGroup G] [Finite G]

def modulus (F : Type) [Field F] [NumberField F] (B : ℕ) : Ideal (𝓞 F) :=
  Ideal.span {(B : 𝓞 F)}

lemma modulus_ne {B : ℕ} (hb : 0 < B) : modulus F B ≠ 0 :=
  Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hb.ne')

lemma support {B : ℕ} (hb : 0 < B) {I : Ideal (𝓞 F)}
    (h : away (modulus F B) I) : I.absNorm.Coprime B := by
  revert h
  refine induction_on_prime I ?_ ?_ ?_
  · exact fun h => (h.1 rfl).elim
  · intro J hj _
    rw [show J = 1 from (Ideal.isUnit_iff.mp hj).trans Ideal.one_eq_top.symm, map_one]
    exact Nat.coprime_one_left _
  intro J P hj hp ih h
  rw [map_mul, Nat.coprime_mul_iff_left]
  exact ⟨rational_support hb hp ⟨hp.ne_zero, fun R hr hd =>
    h.2 R hr (dvd_mul_of_dvd_left hd J)⟩,
    ih ⟨hj, fun R hr hd => h.2 R hr (dvd_mul_of_dvd_right hd P)⟩⟩

lemma coprime_modulus {I : Ideal (𝓞 F)} {B : ℕ} (h : I.absNorm.Coprime B) :
    IsCoprime I (modulus F B) := by
  obtain ⟨u, v, he⟩ := h.cast (R := 𝓞 F)
  exact Ideal.isCoprime_iff_exists.mpr
    ⟨_, I.mul_mem_left u I.absNorm_mem, _, (modulus F B).mul_mem_left v
      (Ideal.mem_span_singleton_self _), he⟩

/-- A prime-factor extension deletes only excluded factors. -/
theorem extendGood (M : Ideal (𝓞 F)) (hm : M ≠ 0) (c : Ideal (𝓞 F) → G)
    (h1 : c 1 = 1)
    (hmul : ∀ I J, away M I → away M J → c (I*J) = c I * c J)
    (hray : ∀ x : 𝓞 F, x ≠ 0 → x - 1 ∈ M → (∀ e : F →+* ℝ, 0 < e (x : F)) →
      c (Ideal.span {x}) = 1) :
    ∃ f, Labels M f ∧ ∀ I, away M I → f I = c I := by
  let p := fun I => if away M I then c I else 1
  let f := fun I => ((normalizedFactors I).map p).prod
  have primeval (P) (hp : Prime P) : f P = p P := by
    unfold f
    rw [normalizedFactors_irreducible hp.irreducible, normalize_eq,
      Multiset.map_singleton, Multiset.prod_singleton]
  have mul (I J) (hi : I ≠ 0) (hj : J ≠ 0) : f (I*J) = f I * f J := by
    unfold f
    rw [normalizedFactors_mul hi hj, Multiset.map_add, Multiset.prod_add]
  have one : f 1 = 1 := by simp only [f, normalizedFactors_one, Multiset.map_zero, Multiset.prod_zero]
  have agree (I) : away M I → f I = c I := by
    refine induction_on_prime I ?_ ?_ ?_
    · exact fun h => (h.1 rfl).elim
    · intro J hj _
      rw [show J = 1 from (Ideal.isUnit_iff.mp hj).trans Ideal.one_eq_top.symm, one, h1]
    intro J P hj hp ih h
    have hi : away M J := ⟨hj, fun R hr hd => h.2 R hr (dvd_mul_of_dvd_right hd P)⟩
    have hP : away M P := ⟨hp.ne_zero, fun R hr hd => h.2 R hr (dvd_mul_of_dvd_left hd J)⟩
    rw [mul P J hp.ne_zero hj, primeval P hp, ih hi, hmul P J hP hi, show p P = c P from if_pos hP]
  refine ⟨f, ⟨by simp only [f, normalizedFactors_zero, Multiset.map_zero, Multiset.prod_zero], one, mul, ?_, ?_⟩, agree⟩
  · intro P hp hb
    rw [primeval P hp]
    exact if_neg hb
  intro x hx he hpos
  rw [agree _ ((away_iff hm _).mpr (idealNeIsCoprime_2 hx he)), hray x hx he hpos]

theorem degreeOneNorm {K : Type} [Field K] [NumberField K] [Algebra K F] [IsGalois K F]
    {P : Ideal (𝓞 K)} (hp : Prime P) {J : Ideal (𝓞 F)} [J.IsMaximal] [J.LiesOver P]
    (he : ∀ x : 𝓞 F, x - x ^ P.absNorm ∈ J) :
    Ideal.relNorm (𝓞 K) J = P := by
  haveI : P.IsMaximal := Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime hp) hp.ne_zero
  rw [Ideal.relNorm_eq_pow_of_isMaximal J P, degree_one (Q := J) hp he, pow_one]

end Sprint20
end

open NumberField Ideal JointRay SignedIdealBridge Sprint20
open DeductionImpl.ArtinReciprocity PrimeComparison

theorem prove : CyclicInputsNormmain.H2 := by
  intro F E _ _ _ _ _ _ B hB G _ _ f h1 hm hr hn
  let M := modulus F B
  have hv : M ≠ 0 := modulus_ne hB
  obtain ⟨g,hg,he⟩ := extendGood M hv f h1
    (fun I J hi hj => hm I J hi.1 hj.1 (support hB hi) (support hB hj)) hr
  refine ⟨hg.image, hg.bound hv E (valuationBound_3 F E) (canonical F E) ?_, ?_⟩
  · intro I hi hgood hsplit
    obtain ⟨J,hJ,hover,hcong⟩ := canonical F E I hi
    letI : J.IsMaximal := hJ
    letI : J.LiesOver I := hover
    have hj : Ideal.relNorm (𝓞 F) J = I :=
      degreeOneNorm (J := J) hi (by intro x; simpa only [hsplit,one_smul] using hcong x)
    have hjn : J.absNorm = I.absNorm := by rw [← hj,Ideal.absNorm_relNorm]
    rw [he I hgood, ← hj]
    exact hn J hJ (hj.symm ▸ hi) (hjn.symm ▸ support hB hgood)
  intro I hi hc
  exact ⟨I,he I ((away_iff hv I).mpr ⟨hi,coprime_modulus hc⟩)⟩
end CyclicInputsNormupper

namespace CyclicInputsNormtransfer

/-
Alpöge–Anonymous–Claude Lean proofs: readable edition

Original source (the archives in original/, the Lean code derived from them in projects/, and the published
statements in statements/):
Copyright 2026 Levent Alpöge

Readable edition (renaming, edits, directory layout, tools), the explorer (explorer/), and the standalone statements
and bridges in further/ (whose definitions are copied from the original source; the bridges in
further/formal-conjectures/ also contain statements copied from Formal Conjectures,
https://github.com/google-deepmind/formal-conjectures, Apache License 2.0):
Copyright 2026 Andrew V. Sutherland

Licensed under the Apache License, Version 2.0 (see LICENSE). You may not use these files except in compliance
with the License. Unless required by applicable law or agreed to in writing, software distributed under the
License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
implied. See the License for the specific language governing permissions and limitations under the License.

The projects depend on Mathlib (https://github.com/leanprover-community/mathlib4), which is not included and is
licensed separately under the Apache License 2.0.
-/

-- Apache-2.0. Copyright 2026 Levent Alpöge (original) and Andrew V. Sutherland (readable edition).
-- Signed support definitions excerpted from the pinned source. Scopes and imports adapted.
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/ArtinReciprocity/NumberFieldIsGaloisCondition.lean

noncomputable section
namespace DeductionImpl.ArtinReciprocity
open NumberField NumberField.InfinitePlace
open scoped Classical
variable (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M] [IsGalois K M]
def IdealIsMaximalCondition (p : Ideal (𝓞 K)) : Prop :=
  ∃ Q : Ideal (𝓞 M), Q.IsMaximal ∧ Q.under (𝓞 K) = p ∧ Q.inertia Gal(M/K) ≠ ⊥
end DeductionImpl.ArtinReciprocity
namespace NormPullback
open NumberField
variable {F : Type} [Field F] [NumberField F]
def modulus (F : Type) [Field F] [NumberField F] (B : ℕ) : Ideal (𝓞 F) :=
  Ideal.span {(B : 𝓞 F)}

end NormPullback
end

namespace NormPullback
open NumberField Ideal DeductionImpl.ArtinReciprocity
lemma frobOver (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] (P : Ideal (𝓞 K)) (hp : Prime P) :
    ∃ (σ : Gal(E/K)) (J : Ideal (𝓞 E)), J.IsMaximal ∧ J.LiesOver P ∧
      ∀ x : 𝓞 E, σ • x - x ^ P.absNorm ∈ J := by
  haveI : P.IsMaximal := Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime hp) hp.ne_zero
  obtain ⟨J, hj, ho⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) P
  haveI : IsGaloisGroup Gal(E/K) (𝓞 K) (𝓞 E) :=
    IsGaloisGroup.of_isFractionRing _ _ _ K E
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(E/K) J
  refine ⟨σ, J, hj, ho, fun x => ?_⟩
  rw [J.over_def P]
  exact hσ x

end NormPullback


namespace Sprint01

open scoped IsMulCommutative

variable {G A B : Type} [Group G] [Group A] [IsCyclic A] [CommGroup B]

theorem abelian (φ : G →* A) (ψ : G →* B)
    (hi : Function.Injective (fun σ => (φ σ, ψ σ))) : IsMulCommutative G := by
  refine ⟨⟨fun x y => hi ?_⟩⟩
  exact Prod.ext ((map_mul φ x y).trans ((mul_comm _ _).trans (map_mul φ y x).symm))
    ((map_mul ψ x y).trans ((mul_comm _ _).trans (map_mul ψ y x).symm))

/-- The cyclotomic kernel surjects onto the graph quotient and embeds
in A, including when the cyclotomic and original extensions intersect. -/
theorem groups [Finite G] [Finite A] [IsMulCommutative G]
    (φ : G →* A) (ψ : G →* B)
    (hi : Function.Injective (fun σ => (φ σ, ψ σ)))
    (σ : G) (hper : Nat.card A ∣ orderOf (ψ σ)) :
    let H := (Subgroup.zpowers (ψ σ)).comap ψ
    let C := (Subgroup.zpowers σ).subgroupOf H
    IsCyclic (H ⧸ C) ∧ Nat.card (H ⧸ C) ∣ Nat.card A ∧
      Nat.card H = Nat.card (H ⧸ C) * orderOf (ψ σ) := by
  let H := (Subgroup.zpowers (ψ σ)).comap ψ
  let C := (Subgroup.zpowers σ).subgroupOf H
  have hker : ψ.ker ≤ H := by
    intro x hx
    change ψ x ∈ Subgroup.zpowers (ψ σ)
    rw [MonoidHom.mem_ker.mp hx]
    exact one_mem _
  have hz : Subgroup.zpowers σ ≤ H := by
    intro x hx
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    change ψ (σ ^ i) ∈ Subgroup.zpowers (ψ σ)
    rw [map_zpow]
    exact Subgroup.mem_zpowers_iff.mpr ⟨i, rfl⟩
  let r := φ.comp ψ.ker.subtype
  have hr : Function.Injective r := by
    intro x y h
    apply Subtype.ext
    apply hi
    exact Prod.ext h ((MonoidHom.mem_ker.mp x.property).trans
      (MonoidHom.mem_ker.mp y.property).symm)
  haveI : IsCyclic ψ.ker := isCyclic_of_injective r hr
  let q := QuotientGroup.mk' C
  let p := q.comp (Subgroup.inclusion hker)
  have hp : Function.Surjective p := by
    intro y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective C y
    obtain ⟨i, he⟩ := Subgroup.mem_zpowers_iff.mp
      (show ψ x.val ∈ Subgroup.zpowers (ψ σ) from x.property)
    have hzi : σ ^ i ∈ Subgroup.zpowers σ := Subgroup.mem_zpowers_iff.mpr ⟨i, rfl⟩
    let z : H := ⟨σ ^ i, hz hzi⟩
    have hzq : q z = 1 := (QuotientGroup.eq_one_iff (N := C) z).mpr hzi
    have hk : x.val / σ ^ i ∈ ψ.ker := by
      rw [MonoidHom.mem_ker, map_div, map_zpow, he, div_self']
    refine ⟨⟨_, hk⟩, ?_⟩
    change q (x / z) = q x
    rw [map_div, hzq, div_one]
  refine ⟨isCyclic_of_surjective p hp, (Subgroup.card_dvd_of_surjective p hp).trans
    (Subgroup.card_dvd_of_injective r hr), ?_⟩
  have ho : orderOf σ = orderOf (ψ σ) := by
    refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ?_) (orderOf_map_dvd ψ σ)
    apply hi
    refine Prod.ext ?_ ?_
    · change φ (σ ^ orderOf (ψ σ)) = φ 1
      rw [map_pow, map_one]
      exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard _).trans hper)
    · change ψ (σ ^ orderOf (ψ σ)) = ψ 1
      rw [map_pow, pow_orderOf_eq_one, map_one]
  have hcard : Nat.card C = orderOf (ψ σ) := by
    exact (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hz).toEquiv).trans
      ((Nat.card_zpowers σ).trans ho)
  exact (Subgroup.card_eq_card_quotient_mul_card_subgroup C).trans
    (congrArg (Nat.card (H ⧸ C) * ·) hcard)

end Sprint01


namespace Sprint02

open NumberField IntermediateField

/-- The embedded base extension and the field generated by the primitive
root are both normal over K. Their compositum exhausts E. -/
private theorem normalOverBase (K L E : Type) [Field K] [Field L] [Field E]
    [NumberField K] [NumberField L] [NumberField E]
    [Algebra K L] [Algebra L E] [Algebra K E] [IsScalarTower K L E] [IsGalois K L]
    {m : ℕ} [NeZero m] {z : E} (hz : IsPrimitiveRoot z m)
    (hg : adjoin L ({z} : Set E) = ⊤) : IsGalois K E := by
  let i := IsScalarTower.toAlgHom K L E
  let A := i.fieldRange
  let B := adjoin K ({z} : Set E)
  letI : Normal K A := Normal.of_algEquiv i.equivFieldRange
  letI : IsCyclotomicExtension {m} K B := hz.intermediateField_adjoin_isCyclotomicExtension K
  letI : IsGalois K B := IsCyclotomicExtension.isGalois {m} K B
  have hjoin : A ⊔ B = ⊤ := by
    apply top_le_iff.mp
    intro x _
    have hx : x ∈ adjoin L ({z} : Set E) := by rw [hg]; exact IntermediateField.mem_top
    refine adjoin_induction L (p := fun y _ => y ∈ A ⊔ B) ?_ ?_ ?_ ?_ ?_ hx
    · intro y hy
      exact (le_sup_right : B ≤ A ⊔ B) (subset_adjoin K _ hy)
    · intro y
      exact (le_sup_left : A ≤ A ⊔ B) (show algebraMap L E y ∈ i.fieldRange from ⟨y, rfl⟩)
    · exact fun _ _ _ _ ha hb => add_mem ha hb
    · exact fun _ _ ha => inv_mem ha
    · exact fun _ _ _ _ ha hb => mul_mem ha hb
  have hn : Normal K (A ⊔ B : IntermediateField K E) := inferInstance
  rw [hjoin] at hn
  exact isGalois_iff.mpr ⟨inferInstance, Normal.of_algEquiv
    (topEquiv : (⊤ : IntermediateField K E) ≃ₐ[K] E)⟩

theorem extension (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (m : ℕ) (hm : 1 < m) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra K E) (_ : Algebra L E)
      (_ : IsScalarTower K L E) (_ : IsGalois K E) (ζ : 𝓞 E),
      IsPrimitiveRoot ζ m ∧ IntermediateField.adjoin L ({(ζ : E)} : Set E) = ⊤ := by
  letI : NeZero m := ⟨by omega⟩
  let E := CyclotomicField m L
  obtain ⟨z, hz⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot L E
    (Set.mem_singleton m) (NeZero.ne m)
  have hg : adjoin L ({z} : Set E) = ⊤ :=
    adjoin_eq_top_of_algebra L _ (IsCyclotomicExtension.adjoin_primitive_root_eq_top hz)
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    normalOverBase K L E hz hg, hz.toInteger, hz.toInteger_isPrimitiveRoot, hg⟩

theorem jointInjective {K L E : Type} [Field K] [Field L] [Field E] [NumberField E]
    [Algebra K L] [Algebra L E] [Algebra K E] {m : ℕ}
    (ζ : 𝓞 E) (φ : Gal(E/K) →* Gal(L/K)) (ψ : Gal(E/K) →* (ZMod m)ˣ)
    (hg : IntermediateField.adjoin L ({(ζ : E)} : Set E) = ⊤)
    (hφ : ∀ σ : Gal(E/K), ∀ x : L, algebraMap L E (φ σ x) = σ (algebraMap L E x))
    (hψ : ∀ σ : Gal(E/K), σ (ζ : E) = (ζ : E) ^ (ψ σ : ZMod m).val) :
    Function.Injective (fun σ => (φ σ, ψ σ)) := by
  intro σ τ h
  have h₁ : φ σ = φ τ := congrArg Prod.fst h
  have h₂ : ψ σ = ψ τ := congrArg Prod.snd h
  apply AlgEquiv.ext
  intro x
  have hx : x ∈ adjoin L ({(ζ : E)} : Set E) := by rw [hg]; exact IntermediateField.mem_top
  refine adjoin_induction L (p := fun y _ => σ y = τ y) ?_ ?_ ?_ ?_ ?_ hx
  · intro y hy
    rw [Set.mem_singleton_iff.mp hy, hψ σ, hψ τ, h₂]
  · intro y
    rw [← hφ σ, ← hφ τ, h₁]
  · intro a b _ _ ha hb
    rw [map_add, map_add, ha, hb]
  · intro a _ ha
    rw [map_inv₀, map_inv₀, ha]
  · intro a b _ _ ha hb
    rw [map_mul, map_mul, ha, hb]

end Sprint02

namespace Sprint03

open NumberField IntermediateField

set_option maxHeartbeats 1000000 in
private theorem relative {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [IsMulCommutative Gal(E/K)]
    (H C : Subgroup Gal(E/K)) (hle : C ≤ H) :
    let F := fixedField H
    let D := fixedField C
    letI : Algebra F D := (IntermediateField.inclusion (fixedField_le hle)).toAlgebra
    Nonempty ((H ⧸ C.subgroupOf H) ≃* Gal(D/F)) := by
  let F := fixedField H
  let D := fixedField C
  letI : Algebra F D := (IntermediateField.inclusion (fixedField_le hle)).toAlgebra
  haveI : IsScalarTower K F D := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower F D E := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsGalois F D := IsGalois.tower_top_of_isGalois K F D
  let e : H ≃* Gal(E/F) := subgroupEquivAlgEquiv H
  let r : Gal(E/F) →* Gal(D/F) := AlgEquiv.restrictNormalHom D
  let f := r.comp e.toMonoidHom
  have hs : Function.Surjective f :=
    (show Function.Surjective r from AlgEquiv.restrictNormalHom_surjective E).comp e.surjective
  refine ⟨QuotientGroup.liftEquiv _ hs ?_⟩
  apply SetLike.ext
  intro g
  change g.val ∈ C ↔ f g = 1
  have comm (x : D) : ((f g x : D) : E) = g.val (x : E) :=
    AlgEquiv.restrictNormal_commutes (e g) D x
  have hc : g.val ∈ C ↔ ∀ x : D, g.val (x : E) = (x : E) := by
    have he : D.fixingSubgroup = C := fixingSubgroup_fixedField C
    rw [← he]
    exact ⟨fun h x => h x, fun h x => h x⟩
  rw [hc]
  constructor
  · intro h
    apply AlgEquiv.ext
    intro x
    exact Subtype.ext ((comm x).trans (h x))
  · intro h x
    rw [← comm, h]
    rfl

set_option maxHeartbeats 1000000 in
theorem fields {K L E : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field E] [NumberField E] [Algebra K L] [IsGalois K L] [IsCyclic Gal(L/K)]
    [Algebra K E] [IsGalois K E] {m : ℕ}
    (φ : Gal(E/K) →* Gal(L/K)) (ψ : Gal(E/K) →* (ZMod m)ˣ)
    (hi : Function.Injective (fun σ => (φ σ, ψ σ)))
    (σ : Gal(E/K)) (hper : Nat.card Gal(L/K) ∣ orderOf (ψ σ)) :
    ∃ (F D : Type) (_ : Field F) (_ : NumberField F) (_ : Field D) (_ : NumberField D)
      (_ : Algebra K F) (_ : Algebra K D) (_ : Algebra F D) (_ : Algebra F E)
      (_ : Algebra D E) (_ : IsScalarTower K F D) (_ : IsScalarTower K F E)
      (_ : IsScalarTower F D E) (_ : IsGalois K D) (_ : IsGalois F D)
      (_ : IsCyclic Gal(D/F)) (_ : IsGalois F E) (_ : IsScalarTower K D E) (_ : IsGalois K F),
      Nat.card Gal(D/F) ∣ Nat.card Gal(L/K) ∧
      Nat.card Gal(E/F) ≤ Nat.card Gal(D/F) * orderOf (ψ σ) ∧
      ∀ x : 𝓞 D, σ • algebraMap (𝓞 D) (𝓞 E) x = algebraMap (𝓞 D) (𝓞 E) x := by
  haveI := Sprint01.abelian φ ψ hi
  let H := (Subgroup.zpowers (ψ σ)).comap ψ
  let C := Subgroup.zpowers σ
  have hle : C ≤ H := Subgroup.zpowers_le.mpr (Subgroup.mem_zpowers (ψ σ))
  let F := fixedField H
  let D := fixedField C
  letI : Algebra F D := (IntermediateField.inclusion (fixedField_le hle)).toAlgebra
  haveI : IsScalarTower K F D := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower F D E := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsGalois F D := IsGalois.tower_top_of_isGalois K F D
  obtain ⟨cy, hd, ho⟩ := Sprint01.groups φ ψ hi σ hper
  haveI : IsCyclic (H ⧸ C.subgroupOf H) := cy
  obtain ⟨e⟩ := relative H C hle
  haveI : IsCyclic Gal(D/F) := isCyclic_of_surjective e e.surjective
  have he : Nat.card Gal(D/F) = Nat.card (H ⧸ C.subgroupOf H) :=
    Nat.card_congr e.symm.toEquiv
  have hf : Nat.card Gal(E/F) = Nat.card H :=
    Nat.card_congr (subgroupEquivAlgEquiv H).symm.toEquiv
  refine ⟨F, D, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · rw [he]
    exact hd
  · rw [hf, he]
    exact le_of_eq ho
  · intro x
    apply Subtype.ext
    exact (mem_fixedField_iff C _).mp (x : D).property σ (Subgroup.mem_zpowers σ)

end Sprint03


namespace Sprint04
open NumberField Ideal DeductionImpl.ArtinReciprocity
open scoped Pointwise Classical

private theorem same_frobenius (D E : Type) [Field D] [NumberField D] [Field E] [NumberField E]
    [Algebra D E] [IsGalois D E] [IsCyclic Gal(E/D)]
    (V W : Ideal (𝓞 E)) [V.IsMaximal] [W.IsMaximal]
    (heq : V.under (𝓞 D) = W.under (𝓞 D)) (hi : W.inertia Gal(E/D) = ⊥)
    (g h : Gal(E/D)) (hg : IsArithFrobAt (𝓞 D) g V) (hh : IsArithFrobAt (𝓞 D) h W) :
    h = g := by
  haveI : SMulCommClass Gal(E/D) (𝓞 D) (𝓞 E) := by
    constructor
    intro σ x y
    change σ • (algebraMap (𝓞 D) (𝓞 E) x * y) = algebraMap (𝓞 D) (𝓞 E) x * (σ • y)
    have hf : σ • algebraMap (𝓞 D) (𝓞 E) x = algebraMap (𝓞 D) (𝓞 E) x :=
      RingOfIntegers.ext (σ.commutes (x : D))
    rw [smul_mul', hf]
  haveI : Algebra.IsInvariant (𝓞 D) (𝓞 E) Gal(E/D) := by
    refine ⟨fun x hx => ?_⟩
    have fixed (σ : Gal(E/D)) : σ (x : E) = (x : E) :=
      congrArg (algebraMap (𝓞 E) E) (hx σ)
    obtain ⟨d, hd⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := D) (x : E)).mpr fixed
    have hint : IsIntegral ℤ d := by
      apply (isIntegral_algebraMap_iff (R := ℤ) (algebraMap D E).injective).mp
      rw [hd]
      exact RingOfIntegers.isIntegral_coe x
    exact ⟨⟨d, hint⟩, RingOfIntegers.ext hd⟩
  obtain ⟨u, hu⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 D) (𝓞 E) Gal(E/D) V W heq
  have hu' := hg.conj u
  rw [← hu] at hu'
  have hm := hh.mul_inv_mem_inertia hu'
  rw [hi] at hm
  letI : CommGroup Gal(E/D) := IsCyclic.commGroup
  have he : h = u * g * u⁻¹ := mul_inv_eq_one.mp (Subgroup.mem_bot.mp hm)
  rw [he,mul_comm u g,mul_assoc,mul_inv_cancel,mul_one]



theorem restrict_congruence (K L E : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Field E] [NumberField E]
    [Algebra K L] [Algebra K E] [Algebra L E] [IsScalarTower K L E] [IsGalois K L]
    (σ : Gal(E/K)) (J : Ideal (𝓞 E)) (n : ℕ)
    (hf : ∀ x : 𝓞 E, σ • x - x ^ n ∈ J) (x : 𝓞 L) :
    σ.restrictNormal L • x - x ^ n ∈ J.under (𝓞 L) := by
  let i := algebraMap (𝓞 L) (𝓞 E)
  have hi : i (σ.restrictNormal L • x) = σ • i x :=
    RingOfIntegers.ext (AlgEquiv.restrictNormal_commutes σ L (x : L))
  change i (σ.restrictNormal L • x - x ^ n) ∈ J
  rw [map_sub,map_pow,hi]
  exact hf (i x)

set_option maxHeartbeats 700000 in
theorem phi_eq (K L E : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Field E] [NumberField E] [Algebra K L] [Algebra K E] [Algebra L E]
    [IsScalarTower K L E] [IsGalois K L] [IsCyclic Gal(L/K)]
    (a : Ideal (𝓞 K) → Gal(L/K))
    (ha : ∀ P : Ideal (𝓞 K), Prime P → ∃ Q : Ideal (𝓞 L),
      Q.IsMaximal ∧ Q.LiesOver P ∧ ∀ x : 𝓞 L, a P • x - x ^ P.absNorm ∈ Q)
    (Q : Ideal (𝓞 K)) (hp : Prime Q) (hu : ¬ IdealIsMaximalCondition K L Q)
    (σ : Gal(E/K)) (J : Ideal (𝓞 E)) (hJ : J.IsMaximal) (hover : J.LiesOver Q)
    (hf : ∀ x : 𝓞 E, σ • x - x ^ Q.absNorm ∈ J) :
    σ.restrictNormal L = a Q := by
  letI := hJ
  letI := hover
  obtain ⟨V,hV,hVQ,hv⟩ := ha Q hp
  letI := hV
  let W := J.under (𝓞 L)
  haveI : W.IsMaximal := Ideal.IsMaximal.under (𝓞 L) J
  haveI : J.LiesOver W := by unfold W; infer_instance
  have hw : W.under (𝓞 K) = Q := (Ideal.LiesOver.tower_bot J W Q).over.symm
  have hi : W.inertia Gal(L/K) = ⊥ := by
    by_contra bad
    exact hu ⟨W,inferInstance,hw,bad⟩
  refine same_frobenius K L V W (hVQ.over.symm.trans hw.symm) hi (a Q) (σ.restrictNormal L) ?_ ?_
  · intro x
    rw [← hVQ.over]
    exact hv x
  · intro x
    rw [hw]
    exact restrict_congruence K L E σ J Q.absNorm hf x

end Sprint04


namespace Sprint05

open NumberField

theorem coordinate (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] {m : ℕ} [NeZero m] {ζ : 𝓞 E} (hζ : IsPrimitiveRoot ζ m) :
    ∃ ψ : Gal(E/K) →* (ZMod m)ˣ,
      (∀ σ : Gal(E/K), σ (ζ : E) = (ζ : E) ^ (ψ σ : ZMod m).val) ∧
      ∀ Q : Ideal (𝓞 K), Q.absNorm.Coprime m →
        ∀ (σ : Gal(E/K)) (J : Ideal (𝓞 E)), J.IsMaximal → J.LiesOver Q →
          (∀ x : 𝓞 E, σ • x - x ^ Q.absNorm ∈ J) →
          (ψ σ : ZMod m) = Q.absNorm := by
  have hz : IsPrimitiveRoot (algebraMap (𝓞 E) E ζ) m :=
    hζ.map_of_injective (IsFractionRing.injective (𝓞 E) E)
  let ψ := hz.autToPow K
  refine ⟨ψ, fun σ => (hz.autToPow_spec K σ).symm, ?_⟩
  intro Q hc σ J hJ hJQ hσ
  let π := Ideal.Quotient.mk J
  have hn : J.absNorm ≠ 1 := fun he => hJ.ne_top (Ideal.absNorm_eq_one_iff.mp he)
  have hcop : J.absNorm.Coprime m := by
    rw [← Ideal.absNorm_pow_inertiaDeg Q J]
    exact hc.pow_left _
  have hπ : IsPrimitiveRoot (π ζ) m := hζ.idealQuotient_mk hn hcop
  have ha : ζ ^ (ψ σ : ZMod m).val = σ • ζ := by
    apply IsFractionRing.injective (𝓞 E) E
    rw [map_pow]
    exact hz.autToPow_spec K σ
  have he : π (σ • ζ) = π (ζ ^ Q.absNorm) := Ideal.Quotient.eq.mpr (hσ ζ)
  apply ZMod.val_injective
  apply hπ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  change π ζ ^ (ψ σ : ZMod m).val = π ζ ^ (Q.absNorm : ZMod m).val
  rw [← map_pow, ha, he, map_pow, ZMod.val_natCast]
  have hm := pow_mod_orderOf (π ζ) Q.absNorm
  rw [← hπ.eq_orderOf] at hm
  exact hm.symm

end Sprint05




/-!
Unique Frobenius at a fixed prime forces trivial inertia. The two
coordinate rules in Towers imply this uniqueness without any further
assumptions on the construction of the cyclotomic extension.
-/

namespace Sprint07
open NumberField Ideal
open DeductionImpl.ArtinReciprocity

theorem unique_inertia (K E : Type) [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [IsGalois K E]
    (Q : Ideal (𝓞 K)) [Q.IsMaximal] (J : Ideal (𝓞 E)) [J.IsMaximal] [J.LiesOver Q]
    (unique : ∀ σ τ : Gal(E/K),
      (∀ x : 𝓞 E, σ • x - x ^ Q.absNorm ∈ J) →
      (∀ x : 𝓞 E, τ • x - x ^ Q.absNorm ∈ J) → σ = τ) :
    J.ramificationIdx (𝓞 K) = 1 := by
  haveI : IsGaloisGroup Gal(E/K) (𝓞 K) (𝓞 E) :=
    IsGaloisGroup.of_isFractionRing _ _ _ K E
  obtain ⟨τ,hτ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(E/K) J
  have ht (x : 𝓞 E) : τ • x - x ^ Q.absNorm ∈ J := by
    rw [J.over_def Q]
    exact hτ x
  have hi : J.inertia Gal(E/K) = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro s hs
    suffices s * τ = τ from mul_right_cancel (this.trans (one_mul τ).symm)
    refine unique _ _ ?_ ht
    intro x
    rw [mul_smul]
    have h : s • (τ • x) - τ • x ∈ J := hs (τ • x)
    simpa only [sub_add_sub_cancel] using J.add_mem h (ht x)
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx Q J Gal(E/K),
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(E/K)) Q J, hi]
  exact Subgroup.card_bot

theorem support (K L F D E : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Field F] [NumberField F] [Field D] [NumberField D] [Field E] [NumberField E]
    [Algebra K L] [Algebra K F] [Algebra K D] [Algebra K E]
    [Algebra F D] [Algebra D E] [IsScalarTower K F D] [IsScalarTower K D E]
    [IsGalois F D] [IsGalois K E] {N m : ℕ}
    (a : Ideal (𝓞 K) → Gal(L/K)) (φ : Gal(E/K) →* Gal(L/K))
    (ψ : Gal(E/K) →* (ZMod m)ˣ) (P : Ideal (𝓞 K)) (_hp : Prime P)
    (hP : P.absNorm.Coprime (N*m))
    (hinj : Function.Injective (fun σ => (φ σ, ψ σ)))
    (coords : ∀ Q : Ideal (𝓞 K), Prime Q → Q.absNorm.Coprime (N*m) →
      ∀ (σ : Gal(E/K)) (J : Ideal (𝓞 E)), J.IsMaximal → J.LiesOver Q →
      (∀ x : 𝓞 E, σ • x - x ^ Q.absNorm ∈ J) →
        φ σ = a Q ∧ (ψ σ : ZMod m) = Q.absNorm) :
    ∀ R : Ideal (𝓞 F), R.IsMaximal → IdealIsMaximalCondition F D R →
      R.absNorm.Coprime P.absNorm := by
  rintro R hR ⟨T,hT,ht,hbad⟩
  by_contra h
  haveI : T.LiesOver R := ⟨ht.symm⟩
  let Q := R.under (𝓞 K)
  haveI : R.LiesOver Q := by unfold Q; infer_instance
  haveI hQ : Q.IsMaximal := Ideal.IsMaximal.under (𝓞 K) R
  have hq : Prime Q := Ideal.prime_of_isPrime
    (Ring.ne_bot_of_isMaximal_of_not_isField hQ (RingOfIntegers.not_isField K)) hQ.isPrime
  have good : Q.absNorm.Coprime (N*m) := by
    rw [← Ideal.absNorm_pow_inertiaDeg Q R,
      Nat.coprime_pow_left_iff (Ideal.inertiaDeg_pos R (𝓞 K))] at h
    obtain ⟨p, n, hn, _, hp, he⟩ := Ideal.exists_prime_and_absNorm_eq_pow Q
    rw [he, Nat.coprime_pow_left_iff hn, hp.coprime_iff_not_dvd] at h
    rw [he, Nat.coprime_pow_left_iff hn]
    exact Nat.Coprime.of_dvd_left (not_not.mp h) hP
  obtain ⟨J,hJ,hJT⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) T
  haveI : T.LiesOver Q := Ideal.LiesOver.trans T R Q
  haveI hJQ : J.LiesOver Q := Ideal.LiesOver.trans J T Q
  have he : J.ramificationIdx (𝓞 K) = 1 := by
    apply unique_inertia K E Q J
    intro σ τ hσ hτ
    obtain ⟨a₁,b₁⟩ := coords Q hq good σ J hJ hJQ hσ
    obtain ⟨a₂,b₂⟩ := coords Q hq good τ J hJ hJQ hτ
    exact hinj (Prod.ext (a₁.trans a₂.symm) (Units.ext (b₁.trans b₂.symm)))
  rw [Ideal.ramificationIdx_tower T J, Ideal.ramificationIdx_tower R T] at he
  have he' : T.ramificationIdx (𝓞 F) = 1 := by
    apply Nat.dvd_one.mp
    rw [← he]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  haveI : IsGaloisGroup Gal(D/F) (𝓞 F) (𝓞 D) :=
    IsGaloisGroup.of_isFractionRing _ _ _ F D
  apply hbad
  rw [← Subgroup.card_eq_one, Ideal.card_inertia_eq_ramificationIdxIn R T,
    Ideal.ramificationIdxIn_eq_ramificationIdx R T Gal(D/F), he']

end Sprint07

-- The inertia criterion below is adapted from the following Apache-2.0 source.
-- Copyright 2026 Levent Alpöge (original) and Andrew V. Sutherland (readable edition).
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/ArtinReciprocity/OneLeCardIdeal.lean

namespace Sprint10
open NumberField
variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

private lemma qDvdDifferentIdeal (Q : Ideal (𝓞 L)) (hQ : Q.IsMaximal)
    (hI : Q.inertia Gal(L/K) ≠ ⊥) : Q ∣ differentIdeal (𝓞 K) (𝓞 L) := by
  by_contra h
  have : Algebra.IsUnramifiedAt (𝓞 K) Q := (not_dvd_differentIdeal_iff (A := 𝓞 K)).1 h
  have he : Q.ramificationIdx (𝓞 K) = 1 := Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
  apply hI
  rw [← Subgroup.card_eq_one,
    Ideal.card_inertia_eq_ramificationIdxIn (Q.under (𝓞 K)) Q,
    Ideal.ramificationIdxIn_eq_ramificationIdx (Q.under (𝓞 K)) Q Gal(L/K), he]

/-- The contraction of the different excludes all ramified residue characteristics at once. -/
theorem exclude :
    ∃ b : Ideal (𝓞 K), b ≠ ⊥ ∧ ∀ N : ℕ, Ideal.span {(N : 𝓞 K)} ≤ b →
      ∀ n : ℕ, n.Coprime N → ∀ R : Ideal (𝓞 K), R.IsMaximal →
        (∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ Q.under (𝓞 K) = R ∧ Q.inertia Gal(L/K) ≠ ⊥) →
        R.absNorm.Coprime n := by
  let D := differentIdeal (𝓞 K) (𝓞 L)
  refine ⟨D.under (𝓞 K), Ideal.under_ne_bot (𝓞 K) (show D ≠ ⊥ from differentIdeal_ne_bot), ?_⟩
  rintro N hN n hn R _ ⟨Q, hQ, hQR, hI⟩
  have hd : D ≤ Q := Ideal.le_of_dvd (qDvdDifferentIdeal K L Q hQ hI)
  have hle : Ideal.span {(N : 𝓞 K)} ≤ R := by
    rw [← hQR]
    exact hN.trans (show D.under (𝓞 K) ≤ Q.under (𝓞 K) from fun _ hx => hd hx)
  have hdiv := Ideal.absNorm_dvd_absNorm_of_le hle
  rw [Ideal.absNorm_span_natCast] at hdiv
  exact Nat.Coprime.of_dvd_left hdiv (hn.symm.pow_left _)

/-- The coprimality conclusion at the prime itself rules out any nontrivial inertia. -/
theorem good {P : Ideal (𝓞 K)} (hP : P.IsMaximal)
    (h : ∀ R : Ideal (𝓞 K), R.IsMaximal →
      (∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ Q.under (𝓞 K) = R ∧ Q.inertia Gal(L/K) ≠ ⊥) →
      R.absNorm.Coprime P.absNorm) :
    ¬ ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ Q.under (𝓞 K) = P ∧ Q.inertia Gal(L/K) ≠ ⊥ := by
  intro hbad
  apply hP.ne_top
  apply Ideal.absNorm_eq_one_iff.mp
  simpa [Nat.Coprime] using h P hP hbad

end Sprint10


namespace Sprint01

open NumberField Ideal NormPullback DeductionImpl.ArtinReciprocity

lemma period {m q n : ℕ} (y : (ZMod m)ˣ) (hy : (y : ZMod m) = q)
    (test : ∀ k : ℕ, q ^ k ≡ 1 [MOD m] → n ∣ k) : n ∣ orderOf y := by
  apply test
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_pow, Nat.cast_one, ← hy, ← Units.val_pow_eq_pow_val,
    pow_orderOf_eq_one, Units.val_one]


section
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
theorem degree_one {P : Ideal (𝓞 K)} (hp : Prime P) {Q : Ideal (𝓞 L)}
    [Q.IsMaximal] [Q.LiesOver P] (he : ∀ x : 𝓞 L, x - x ^ P.absNorm ∈ Q) :
    Q.inertiaDeg (𝓞 K) = 1 := by
  haveI : P.IsMaximal := Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime hp) hp.ne_zero
  have hp0 := Ideal.absNorm_eq_zero_iff.not.mpr hp.ne_zero
  have hp1 := Ideal.absNorm_eq_one_iff.not.mpr (Ideal.isPrime_of_prime hp).ne_top
  have hpos : 1 < P.absNorm := by omega
  have hpow := Ideal.absNorm_pow_inertiaDeg P Q
  have hQ : Q.absNorm ≠ 0 := by rw [← hpow]; exact pow_ne_zero _ hp0
  letI : Field (𝓞 L ⧸ Q) := Ideal.Quotient.field Q
  letI : Finite (𝓞 L ⧸ Q) := Nat.finite_of_card_ne_zero hQ
  letI : Fintype (𝓞 L ⧸ Q) := Fintype.ofFinite _
  have hall (y : 𝓞 L ⧸ Q) : y = y ^ P.absNorm := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr (he x)
    rw [map_sub, map_pow, sub_eq_zero] at h
    exact h
  have hd : Q.absNorm - 1 ∣ P.absNorm - 1 := by
    change Nat.card (𝓞 L ⧸ Q) - 1 ∣ _
    rw [Nat.card_eq_fintype_card, ← FiniteField.forall_pow_eq_one_iff]
    intro u
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    apply mul_right_cancel₀ u.ne_zero
    rw [← pow_succ, Nat.sub_one_add_one_eq_of_pos (by omega : 0 < P.absNorm),
      one_mul, ← hall]
  have hle := Nat.le_of_dvd (by omega : 0 < P.absNorm - 1) hd
  have hdpos := Q.inertiaDeg_pos (𝓞 K)
  by_contra hn
  have hlt := pow_lt_pow_right₀ hpos (show 1 < Q.inertiaDeg (𝓞 K) by omega)
  rw [pow_one, hpow] at hlt
  omega
end

section
variable {F : Type} [Field F] [NumberField F]
theorem degreeOneNorm {K : Type} [Field K] [NumberField K] [Algebra K F] [IsGalois K F]
    {P : Ideal (𝓞 K)} (hp : Prime P) {J : Ideal (𝓞 F)} [J.IsMaximal] [J.LiesOver P]
    (he : ∀ x : 𝓞 F, x - x ^ P.absNorm ∈ J) :
    Ideal.relNorm (𝓞 K) J = P := by
  haveI : P.IsMaximal := Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime hp) hp.ne_zero
  rw [Ideal.relNorm_eq_pow_of_isMaximal J P, degree_one (Q := J) hp he, pow_one]

lemma cyclo {m : ℕ} [NeZero m] {ζ : 𝓞 F} (hz : IsPrimitiveRoot ζ m)
    (J : Ideal (𝓞 F)) [J.IsMaximal] (hc : J.absNorm.Coprime m) :
    (J.absNorm : ZMod m) = 1 := by
  letI : Field (𝓞 F ⧸ J) := Ideal.Quotient.field J
  letI : Fintype (𝓞 F ⧸ J) := Fintype.ofFinite _
  have h1 := Ideal.absNorm_eq_one_iff.not.mpr (Ideal.IsMaximal.ne_top (inferInstance : J.IsMaximal))
  have hp := hz.idealQuotient_mk (I := J) h1 hc
  have hd : m ∣ J.absNorm - 1 := by
    apply hp.dvd_of_pow_eq_one
    change _ ^ (Nat.card (𝓞 F ⧸ J) - 1) = 1
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.pow_card_sub_one_eq_one _ (hp.ne_zero (NeZero.ne m))
  have h0 : 0 < J.absNorm := Nat.card_pos (α := 𝓞 F ⧸ J)
  have he := (ZMod.natCast_eq_zero_iff (J.absNorm - 1) m).mpr hd
  rw [Nat.cast_sub h0, Nat.cast_one, sub_eq_zero] at he
  exact he

end

/-- Equality in both coordinates identifies a Frobenius power before
restriction to the graph field. Only the generator must fix that field. -/
lemma graphLift {K L D E : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field D] [NumberField D] [Field E] [NumberField E]
    [Algebra K L] [Algebra K D] [Algebra K E] [Algebra D E]
    [IsScalarTower K D E] [IsGalois K E] {m N : ℕ}
    (a : Ideal (𝓞 K) → Gal(L/K)) (P : Ideal (𝓞 K)) (hp : Prime P)
    (hP : P.absNorm.Coprime (N*m))
    (φ : Gal(E/K) →* Gal(L/K)) (ψ : Gal(E/K) →* (ZMod m)ˣ)
    (hinj : Function.Injective (fun σ => (φ σ, ψ σ)))
    (fix : ∀ σ : Gal(E/K), φ σ = a P → (ψ σ : ZMod m) = P.absNorm →
      ∀ x : 𝓞 D, σ • algebraMap (𝓞 D) (𝓞 E) x = algebraMap (𝓞 D) (𝓞 E) x)
    (coords : ∀ Q : Ideal (𝓞 K), Prime Q → Q.absNorm.Coprime (N*m) →
      ∀ (σ : Gal(E/K)) (J : Ideal (𝓞 E)), J.IsMaximal → J.LiesOver Q →
      (∀ x : 𝓞 E, σ • x - x ^ Q.absNorm ∈ J) →
      φ σ = a Q ∧ (ψ σ : ZMod m) = Q.absNorm)
    (Q : Ideal (𝓞 K)) (hq : Prime Q) (hQ : Q.absNorm.Coprime (N*m))
    (k : ℕ) (he : a Q = a P ^ k) (hk : Q.absNorm ≡ P.absNorm ^ k [MOD m]) :
    ∃ J : Ideal (𝓞 D), J.IsMaximal ∧ J.LiesOver Q ∧
      ∀ x : 𝓞 D, x - x ^ Q.absNorm ∈ J := by
  obtain ⟨τ, R, hr, hrp, hτ⟩ := frobOver K E P hp
  obtain ⟨σ, S, hs, hsq, hσ⟩ := frobOver K E Q hq
  obtain ⟨ht, htp⟩ := coords P hp hP τ R hr hrp hτ
  obtain ⟨ht', hsq'⟩ := coords Q hq hQ σ S hs hsq hσ
  have ep : σ = τ ^ k := by
    apply hinj
    refine Prod.ext ?_ ?_
    · change φ σ = φ (τ ^ k)
      rw [ht', he, map_pow, ht]
    · change ψ σ = ψ (τ ^ k)
      apply Units.ext
      rw [hsq', map_pow, Units.val_pow_eq_pow_val, htp, ← Nat.cast_pow]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hk
  let J := S.under (𝓞 D)
  haveI : S.LiesOver J := by unfold J; infer_instance
  refine ⟨J, Ideal.IsMaximal.under (𝓞 D) S, Ideal.LiesOver.tower_bot S J Q, ?_⟩
  intro x
  let i := algebraMap (𝓞 D) (𝓞 E)
  have hpow (j : ℕ) : (τ ^ j) • i x = i x := by
    induction j with
    | zero => rw [pow_zero, one_smul]
    | succ j ih => rw [pow_succ', mul_smul, ih]; exact fix τ ht htp x
  change i (x - x ^ Q.absNorm) ∈ S
  rw [map_sub, map_pow]
  have h := hσ (i x)
  rw [ep, hpow] at h
  exact h

end Sprint01

open NumberField Ideal NormPullback Sprint01

set_option maxHeartbeats 1800000 in
theorem prove : CyclicInputsNormmain.H3 := by
  intro K L _ _ _ _ _ _ _ a ha
  obtain ⟨b, hb, avoid⟩ := Sprint10.exclude K L
  refine ⟨b, hb, ?_⟩
  intro N _ hNb P hp hpN m hm _ hmP test
  letI : NeZero m := ⟨by omega⟩
  have hP : P.absNorm.Coprime (N*m) :=
    Nat.coprime_mul_iff_right.mpr ⟨hpN, hmP.symm⟩
  obtain ⟨E, fE, nE, kE, lE, kLE, gKE, ζ, hz, hg⟩ := Sprint02.extension K L m hm
  let φ : Gal(E/K) →* Gal(L/K) := AlgEquiv.restrictNormalHom L
  obtain ⟨ψ, hψ, hfrob⟩ := Sprint05.coordinate K E hz
  have hinj : Function.Injective (fun σ => (φ σ, ψ σ)) :=
    Sprint02.jointInjective ζ φ ψ hg (fun σ x => AlgEquiv.restrictNormal_commutes σ L x) hψ
  have coords (Q : Ideal (𝓞 K)) (hq : Prime Q) (hQ : Q.absNorm.Coprime (N*m))
      (τ : Gal(E/K)) (J : Ideal (𝓞 E)) (hJ : J.IsMaximal) (ho : J.LiesOver Q)
      (hc : ∀ x : 𝓞 E, τ • x - x ^ Q.absNorm ∈ J) :
      φ τ = a Q ∧ (ψ τ : ZMod m) = Q.absNorm := by
    obtain ⟨hn, hm'⟩ := Nat.coprime_mul_iff_right.mp hQ
    have hmax := Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime hq) hq.ne_zero
    have hu := Sprint10.good K L hmax (avoid N hNb Q.absNorm hn)
    exact ⟨Sprint04.phi_eq K L E a ha Q hq hu τ J hJ ho hc, hfrob Q hm' τ J hJ ho hc⟩
  obtain ⟨σ, R, hR, hover, hs⟩ := frobOver K E P hp
  obtain ⟨hφσ, hψσ⟩ := coords P hp hP σ R hR hover hs
  have hper := period (ψ σ) hψσ test
  obtain ⟨F, D, fF, nF, fD, nD, kF, kD, fD', fE', dE, kFD, kFE, fDE,
      gKD, gFD, cy, gFE, kDE, gKF, hd, hsize, hfix⟩ :=
    Sprint03.fields φ ψ hinj σ hper
  refine ⟨F,D,E,fF,nF,fD,nD,fE,nE,kF,fD',fE',gFD,cy,gFE,
    hd,?_,Sprint07.support K L F D E a φ ψ P hp hP hinj coords,?_,?_⟩
  · intro y hy
    have he : y = ψ σ := Units.ext (hy.trans hψσ.symm)
    rw [he]
    exact hsize
  · intro J hJ _ hJM
    letI : J.IsMaximal := hJ
    letI : NeZero m := ⟨by omega⟩
    refine ⟨⟨Ideal.relNorm (𝓞 L) J, ?_⟩, ⟨Ideal.relNorm (𝓞 D) J, ?_⟩,
      cyclo hz J (Nat.coprime_mul_iff_right.mp hJM).2⟩
    · rw [Ideal.relNorm_relNorm, Ideal.relNorm_relNorm]
    · rw [Ideal.relNorm_relNorm]
  intro Q hQ hQB k hq hk
  have fix (τ : Gal(E/K)) (hτ : φ τ = a P) (hτ' : (ψ τ : ZMod m) = P.absNorm) :
      ∀ x : 𝓞 D, τ • algebraMap (𝓞 D) (𝓞 E) x = algebraMap (𝓞 D) (𝓞 E) x := by
    have he : τ = σ := hinj (Prod.ext (hτ.trans hφσ.symm)
      (Units.ext (hτ'.trans hψσ.symm)))
    rw [he]
    exact hfix
  obtain ⟨J,hJ,hj,hcong⟩ :=
    graphLift (D := D) (N := N) a P hp hP φ ψ hinj fix coords Q hQ hQB k hq hk
  letI : J.IsMaximal := hJ
  letI : J.LiesOver Q := hj
  refine ⟨J, ?_⟩
  rw [Ideal.relNorm_relNorm]
  exact degreeOneNorm hQ hcong
end CyclicInputsNormtransfer

namespace CyclicInputsNormprincipal


noncomputable section
namespace NormPullback
open NumberField
variable {F : Type} [Field F] [NumberField F]
def modulus (F : Type) [Field F] [NumberField F] (B : ℕ) : Ideal (𝓞 F) :=
  Ideal.span {(B : 𝓞 F)}

lemma modulus_mono {N B : ℕ} (h : N ∣ B) : modulus F B ≤ modulus F N := by
  unfold modulus
  rw [Ideal.span_singleton_le_span_singleton]
  obtain ⟨k, rfl⟩ := h
  exact ⟨(k : 𝓞 F), by rw [Nat.cast_mul]⟩
end NormPullback

namespace Sprint06
open NumberField NumberField.InfinitePlace NormPullback
open scoped Classical ComplexOrder

private theorem orbit_pos {ι : Type} (c : ι → ι) (f : ι → ℂ)
    (hc : Function.Involutive c) (hf : ∀ i, f (c i) = star (f i))
    (hn : ∀ i, f i ≠ 0) (hr : ∀ i, c i = i → 0 < f i)
    (s : Finset ι) (hs : ∀ i ∈ s, c i ∈ s) : 0 < ∏ i ∈ s, f i := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | ⟨a, ha⟩
    · rw [h, Finset.prod_empty]
      exact one_pos
    rw [← Finset.mul_prod_erase s f ha]
    by_cases he : c a = a
    · refine mul_pos (hr a he) (ih _ (Finset.erase_ssubset ha) ?_)
      intro i hi
      obtain ⟨hne, hi⟩ := Finset.mem_erase.mp hi
      exact Finset.mem_erase.mpr ⟨fun e => hne (hc.injective (e.trans he.symm)), hs i hi⟩
    have hb := Finset.mem_erase.mpr ⟨he, hs a ha⟩
    rw [← Finset.mul_prod_erase _ f hb, ← mul_assoc]
    refine mul_pos ?_ (ih _ (lt_trans (Finset.erase_ssubset hb)
      (Finset.erase_ssubset ha)) ?_)
    · rw [hf a, ← starRingEnd_apply, Complex.mul_conj]
      exact Complex.zero_lt_real.mpr (Complex.normSq_pos.mpr (hn a))
    · intro i hi
      obtain ⟨h₁, hi⟩ := Finset.mem_erase.mp hi
      obtain ⟨h₂, hi⟩ := Finset.mem_erase.mp hi
      exact Finset.mem_erase.mpr ⟨fun e => h₂ (hc.injective e),
        Finset.mem_erase.mpr ⟨fun e => h₁ ((hc i).symm.trans (congrArg c e)), hs i hi⟩⟩

variable {F : Type} [Field F] [NumberField F]

theorem positive_norm (K : Type) [Field K] [CharZero K] [Algebra K F]
    [FiniteDimensional K F] (e : K →+* ℝ) (x : F) (hx : x ≠ 0)
    (hp : ∀ w : F →+* ℝ, 0 < w x) : 0 < e (Algebra.norm K x) := by
  letI : Algebra K ℂ := (Complex.ofRealHom.comp e).toAlgebra
  let c : (F →ₐ[K] ℂ) → (F →ₐ[K] ℂ) := fun σ =>
    { toRingHom := ComplexEmbedding.conjugate σ.toRingHom
      commutes' := by
        intro r
        change star (σ (algebraMap K F r)) = _
        rw [σ.commutes]
        exact Complex.conj_ofReal (e r) }
  have hc : Function.Involutive c := by
    intro σ
    ext1 r
    exact star_star (σ r)
  apply Complex.zero_lt_real.mp
  change 0 < algebraMap K ℂ (Algebra.norm K x)
  rw [Algebra.norm_eq_prod_embeddings]
  refine orbit_pos c (fun σ => σ x) hc (fun σ => rfl)
    (fun σ => (map_ne_zero σ).mpr hx) ?_ _ (fun i _ => Finset.mem_univ _)
  intro σ h
  have hr : ComplexEmbedding.IsReal σ.toRingHom :=
    ComplexEmbedding.isReal_iff.mpr (congrArg AlgHom.toRingHom h)
  have hh := Complex.zero_lt_real.mpr (hp hr.embedding)
  rw [ComplexEmbedding.IsReal.coe_embedding_apply] at hh
  exact hh

private theorem integral_product {ι : Type} {C : Type} [Field C] [CharZero C]
    (f : ι → C) (n : ℕ)
    (h : ∀ i, ∃ y : C, IsIntegral ℤ y ∧ f i - 1 = n * y) (s : Finset ι) :
    ∃ z : C, IsIntegral ℤ z ∧ (∏ i ∈ s, f i) - 1 = n * z := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, isIntegral_zero, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨y, hy, he⟩ := h i
    obtain ⟨z, hz, ht⟩ := ih
    refine ⟨y + z + n * y * z,
      (hy.add hz).add (((isIntegral_natCast (R := ℤ) n).mul hy).mul hz), ?_⟩
    rw [Finset.prod_insert hi, sub_eq_iff_eq_add.mp he, sub_eq_iff_eq_add.mp ht]
    ring

theorem norm_congruence (K : Type) [Field K] [CharZero K] [Algebra K F]
    [FiniteDimensional K F] (x : 𝓞 F) (n : ℕ) (hd : (n : 𝓞 F) ∣ x - 1) :
    ∃ z : K, IsIntegral ℤ z ∧ Algebra.norm K (x : F) - 1 = n * z := by
  obtain ⟨y, hy⟩ := hd
  by_cases hn : n = 0
  · subst n
    have hx : x = 1 := sub_eq_zero.mp (by simpa using hy)
    subst x
    exact ⟨0, isIntegral_zero, by simp⟩
  let C := AlgebraicClosure K
  have he : (x : F) - 1 = (n : F) * (y : F) := by
    simpa only [map_sub, map_one, map_mul, map_natCast] using
      congrArg (algebraMap (𝓞 F) F) hy
  have h : ∀ σ : F →ₐ[K] C, ∃ z : C, IsIntegral ℤ z ∧ σ x - 1 = n * z := by
    intro σ
    refine ⟨σ y, (RingOfIntegers.isIntegral_coe y).map σ, ?_⟩
    simpa only [map_sub, map_one, map_mul, map_natCast] using congrArg σ he
  obtain ⟨z, hz, heq⟩ := integral_product (fun σ : F →ₐ[K] C => σ x) n h Finset.univ
  rw [← Algebra.norm_eq_prod_embeddings] at heq
  refine ⟨(Algebra.norm K (x : F) - 1) / n, ?_, (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)).symm⟩
  apply (isIntegral_algebraMap_iff (algebraMap K C).injective).mp
  rw [map_div₀, map_sub, map_one, map_natCast, heq, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn)]
  exact hz

end Sprint06

open Sprint06 NumberField NormPullback

theorem prove : CyclicInputsNormmain.H4 := by
  intro K F _ _ _ _ _ N m x hx hd hp
  dsimp only
  have hxF := RingOfIntegers.coe_ne_zero_iff.mpr hx
  have he : (Algebra.intNorm (𝓞 K) (𝓞 F) x : K) = Algebra.norm K (x : F) :=
    Algebra.algebraMap_intNorm (K := K) (L := F) x
  have hN : (N : 𝓞 F) ∣ x - 1 :=
    Ideal.mem_span_singleton.mp (modulus_mono (dvd_mul_right N m) hd)
  have hm : (m : 𝓞 F) ∣ x - 1 :=
    Ideal.mem_span_singleton.mp (modulus_mono (dvd_mul_left m N) hd)
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply RingOfIntegers.coe_ne_zero_iff.mp
    exact ne_of_eq_of_ne he (Algebra.norm_ne_zero_iff.mpr hxF)
  · obtain ⟨z, hz, heq⟩ := norm_congruence K x N hN
    apply Ideal.mem_span_singleton.mpr
    refine ⟨⟨z, hz⟩, ?_⟩
    apply RingOfIntegers.ext
    simp only [RingOfIntegers.coe_eq_algebraMap, map_sub, map_one, map_mul, map_natCast]
    change (Algebra.intNorm (𝓞 K) (𝓞 F) x : K) - 1 = N * z
    rw [he]
    exact heq
  · intro v
    rw [he]
    exact positive_norm K v (x : F) hxF hp
  · obtain ⟨z, hz, heq⟩ := norm_congruence ℚ x m hm
    obtain ⟨w, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hz
    rw [← Algebra.coe_norm_int] at heq
    have heZ : Algebra.norm ℤ x - 1 = (m : ℤ) * w := by
      change (Algebra.norm ℤ x : ℚ) - 1 = (m : ℚ) * (w : ℚ) at heq
      exact_mod_cast heq
    have hpos := positive_norm ℚ (algebraMap ℚ ℝ) (x : F) hxF hp
    rw [← Algebra.coe_norm_int] at hpos
    change 0 < ((Algebra.norm ℤ x : ℚ) : ℝ) at hpos
    have hnn : 0 ≤ Algebra.norm ℤ x := le_of_lt (by exact_mod_cast hpos)
    rw [Ideal.absNorm_span_singleton, ← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg hnn]
    apply sub_eq_zero.mp
    rw [← Int.cast_one (R := ZMod m), ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨w, heZ⟩

end
end CyclicInputsNormprincipal

namespace CyclicInputsFaithfulkernel


/-!
# A faithful cyclotomic coordinate on the kernel of the norm projection

The image of the kernel already contains an element with order at least
the kernel size. Hence the second coordinate is injective on that kernel.
-/

theorem prove : CyclicInputsNormdiagram.H2 := by
  intro X T C _ _ _ _ _ _ π z c n ht hx hs hc x hπ k hz
  have hcard : Nat.card π.ker ≤ orderOf (z c) := by
    have hindex : π.ker.index = Nat.card T := by
      rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hs, Subgroup.card_top]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < Nat.card T from Nat.card_pos)
    calc
      Nat.card T * Nat.card π.ker = Nat.card X := by
        rw [mul_comm, ← hindex, Subgroup.card_mul_index]
      _ ≤ n * orderOf (z c) := hx
      _ ≤ Nat.card T * orderOf (z c) := Nat.mul_le_mul_right _ ht
  let f := z.comp π.ker.subtype
  let u : π.ker := ⟨c, hc⟩
  let v : π.ker := ⟨x, hπ⟩
  have hsize : Nat.card π.ker ≤ Nat.card f.range := by
    apply hcard.trans
    rw [show orderOf (z c) = orderOf (f.rangeRestrict u) from Subgroup.orderOf_coe (f.rangeRestrict u)]
    exact Nat.le_of_dvd Nat.card_pos (orderOf_dvd_natCard _)
  have hi := (f.rangeRestrict_surjective.bijective_of_nat_card_le hsize).injective
  have heq : v = u ^ k := by
    apply hi
    rw [map_pow]
    exact Subtype.ext (by change z x = (z c) ^ k; exact hz)
  exact congrArg π.ker.subtype heq
end CyclicInputsFaithfulkernel

namespace CyclicInputsAnchorprime

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f59eb6e6239809a8f55d53daa84d064452f3f50d/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2.R1.H3.lean
-- Source: https://github.com/drdedge/open-math-agents/blob/45d667a5303ceaa5f15b7a9cd843da3fd0bd7592/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2.R1.H3.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_TaylorWiles_Primes.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_FrobeniusDensity_DegOneAsymptotic.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_FrobeniusDensity_BadPrimes.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_FrobeniusDensity_PrimeSums.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_FrobeniusDensity_idealSum_ne_top.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_FrobeniusDensity_tendsto_sub_one_mul_idealSum_test.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_FrobeniusDensity_primeSum_toReal_add_log_isBigO.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_FrobeniusDensity_primeSum_eq_degOneSum_add.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_FrobeniusDensity_degOneSum_add_log_isBigO.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_FrobeniusDensity_summable_degOne_term.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_FrobeniusDensity_degOneAsymptotic.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_ArithmeticFunction_sum_moebius_filter_dvd.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_FrobeniusDensity_weight_eq.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_FrobeniusDensity_sum_moebius_mul_pos.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_FrobeniusDensity_ncard_conj_gen_ne_zero_iff.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_FrobeniusDensity_stabilizer_eq_zpowers_arithFrobAt.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_FrobeniusDensity_ncard_degreeOne_primesOver_under.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_FrobeniusDensity_ncard_degreeOne_primesOver_eq_ncard_frobFixed.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_FrobeniusDensity_statement_of_degOneAsymptotic.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_FrobeniusDensity_statement.lean
-- Adapted from Fermat's Last Theorem in Lean 4.
-- Copyright 2026 Anthropic, PBC. Apache-2.0.
-- Source: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/NumberField/Cyclotomic/Basic.lean
-- Source: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/NumberField/Norm.lean
-- Discriminant and normal closure arguments adapted from Mathlib.
-- Copyright (c) 2022 Riccardo Brasca. All rights reserved. Apache-2.0.

/-!
# Realising cyclic subgroups by arithmetic Frobenius

Use the pole of the Dedekind zeta function to estimate degree-one primes
in intermediate fields. Cosets fixed by Frobenius count these primes.
Möbius inversion on the divisors of a cyclic subgroup isolates its
generators, even after discarding any prescribed finite set of primes.
-/

section

namespace FrobeniusDensity

open NumberField Ideal

variable (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]

abbrev ratPrimeIdeal (ℓ : ℕ) : Ideal ℤ := Ideal.span {(ℓ : ℤ)}

theorem ratPrimeIdeal_ne_bot {ℓ : ℕ} (hℓ : ℓ.Prime) : ratPrimeIdeal ℓ ≠ ⊥ := by
  rw [Ne, Ideal.span_singleton_eq_bot]
  exact_mod_cast hℓ.ne_zero

instance isMaximal_ratPrimeIdeal (ℓ : ℕ) [Fact ℓ.Prime] : (ratPrimeIdeal ℓ).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible
    (Nat.prime_iff_prime_int.mp Fact.out).irreducible

variable {L}

omit [IsGalois ℚ L] in

theorem finite_quotient_of_ne_bot {Q : Ideal (𝓞 L)} (hQ : Q ≠ ⊥) : Finite (𝓞 L ⧸ Q) :=
  Ring.HasFiniteQuotients.finiteQuotient hQ

omit [IsGalois ℚ L] in

theorem ne_bot_of_liesOver_ratPrimeIdeal {ℓ : ℕ} (hℓ : ℓ.Prime) {Q : Ideal (𝓞 L)}
    [Q.IsPrime] [Q.LiesOver (ratPrimeIdeal ℓ)] : Q ≠ ⊥ :=
  Ideal.ne_bot_of_liesOver_of_ne_bot (ratPrimeIdeal_ne_bot hℓ) Q

variable (L)

def RealizesCyclicAt (σ : L ≃ₐ[ℚ] L) (ℓ : ℕ) : Prop :=
  ∃ _ : ℓ.Prime, ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (ratPrimeIdeal ℓ))
    (_ : Finite (𝓞 L ⧸ Q)),
    ∃ k : ℕ, k.Coprime (orderOf σ) ∧ IsConj (σ ^ k) (arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q)

def Statement : Prop :=
  ∀ (σ : L ≃ₐ[ℚ] L) (S : Finset ℕ), ∃ ℓ : ℕ, ℓ ∉ S ∧ RealizesCyclicAt L σ ℓ

end FrobeniusDensity

end

section

open scoped NNReal
open Filter Topology Asymptotics

namespace FrobeniusDensity

open NumberField Ideal

section DegOneCount

variable (K : Type*) [Field K] [NumberField K]

open scoped Classical in

noncomputable def degOneCount (ℓ : ℕ) : ℕ :=
  if ℓ.Prime then
    {𝔮 ∈ (ratPrimeIdeal ℓ).primesOver (𝓞 K) | Nat.card ((𝓞 K) ⧸ 𝔮) = ℓ}.ncard
  else 0

end DegOneCount

section AnalyticInput

variable (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]

def DegOneAsymptotic : Prop :=
  ∀ (H : Subgroup (L ≃ₐ[ℚ] L)) (S₀ : Finset ℕ),
    (∀ s : ℝ, 1 < s → Summable (fun ℓ : ℕ => (if ℓ ∈ S₀ then 0 else
        (degOneCount (FixedPoints.intermediateField H : IntermediateField ℚ L) ℓ : ℝ))
      * (ℓ : ℝ) ^ (-s))) ∧
    (fun s : ℝ => (∑' ℓ : ℕ, (if ℓ ∈ S₀ then 0 else
        (degOneCount (FixedPoints.intermediateField H : IntermediateField ℚ L) ℓ : ℝ))
      * (ℓ : ℝ) ^ (-s)) + Real.log (s - 1)) =O[𝓝[>] 1] (fun _ => (1 : ℝ))

end AnalyticInput

end FrobeniusDensity

end

section

namespace FrobeniusDensity

open NumberField Ideal IsDedekindDomain UniqueFactorizationMonoid

theorem card_quotient_ratPrimeIdeal (ℓ : ℕ) :
    Nat.card (ℤ ⧸ ratPrimeIdeal ℓ) = ℓ := by
  rw [ratPrimeIdeal, Nat.card_congr (Int.quotientSpanNatEquivZMod ℓ).toEquiv, Nat.card_zmod]

theorem card_quotient_under_int {L : Type*} [Field L] [NumberField L] {ℓ : ℕ}
    (Q : Ideal (𝓞 L)) [Q.LiesOver (ratPrimeIdeal ℓ)] :
    Nat.card (ℤ ⧸ Q.under ℤ) = ℓ := by
  rw [← Q.over_def (ratPrimeIdeal ℓ), card_quotient_ratPrimeIdeal]

section Ramified

variable {K : Type*} [Field K] [NumberField K]

lemma finite_setOf_dvd {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    {v : HeightOneSpectrum (𝓞 K) | v.asIdeal ∣ I}.Finite := by
  have hinj : Set.InjOn (fun v : HeightOneSpectrum (𝓞 K) => v.asIdeal)
      {v | v.asIdeal ∣ I} := fun v _ w _ h => HeightOneSpectrum.ext h
  refine Set.Finite.of_finite_image ?_ hinj
  refine (normalizedFactors I).toFinset.finite_toSet.subset ?_
  rintro J ⟨v, hv, rfl⟩
  exact Multiset.mem_toFinset.mpr <|
    (UniqueFactorizationMonoid.mem_normalizedFactors_iff hI).mpr ⟨v.prime, hv⟩

variable (L : Type*) [Field L] [NumberField L]

theorem exists_smul_ne {g : L ≃ₐ[ℚ] L} (hg : g ≠ 1) :
    ∃ x : 𝓞 L, g • x ≠ x := by
  by_contra hcon'
  have hcon : ∀ x : 𝓞 L, g • x = x := fun x => not_not.mp fun h => hcon' ⟨x, h⟩
  refine hg (AlgEquiv.ext fun z => ?_)
  obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (A := 𝓞 L) (K := L) z
  have hx : g (algebraMap (𝓞 L) L x) = algebraMap (𝓞 L) L x :=
    congrArg (algebraMap (𝓞 L) L) (hcon x)
  have hy' : g (algebraMap (𝓞 L) L y) = algebraMap (𝓞 L) L y :=
    congrArg (algebraMap (𝓞 L) L) (hcon y)
  rw [← hxy, map_div₀, hx, hy', AlgEquiv.one_apply]

theorem finite_setOf_inertia_ne_bot_heightOneSpectrum :
    {v : HeightOneSpectrum (𝓞 L) | v.asIdeal.inertia (L ≃ₐ[ℚ] L) ≠ ⊥}.Finite := by
  classical
  choose x hx using fun g : {g : L ≃ₐ[ℚ] L // g ≠ 1} => exists_smul_ne L g.2
  refine Set.Finite.subset (Set.Finite.biUnion
    (Set.finite_univ (α := {g : L ≃ₐ[ℚ] L // g ≠ 1}))
    (fun g _ => finite_setOf_dvd (I := Ideal.span {g.1 • x g - x g}) ?_)) ?_
  · rw [Ne, Ideal.span_singleton_eq_bot, sub_eq_zero]
    exact hx g
  · intro v hv
    simp only [Set.mem_setOf_eq] at hv
    obtain ⟨g, hgmem, hgne⟩ := (v.asIdeal.inertia (L ≃ₐ[ℚ] L)).bot_or_exists_ne_one.resolve_left hv
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    refine ⟨⟨g, hgne⟩, Set.mem_univ _, ?_⟩
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    exact hgmem (x ⟨g, hgne⟩)

noncomputable def badPrimes : Finset ℕ :=
  insert 0 (insert 1 (((finite_setOf_inertia_ne_bot_heightOneSpectrum L).image
    (fun v => Nat.card (ℤ ⧸ v.asIdeal.under ℤ))).toFinset))

theorem inertia_eq_bot_of_notMem_badPrimes {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓbad : ℓ ∉ badPrimes L) (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver (ratPrimeIdeal ℓ)] :
    Q.inertia (L ≃ₐ[ℚ] L) = ⊥ := by
  by_contra hcon
  apply hℓbad
  have hQbot : Q ≠ ⊥ := ne_bot_of_liesOver_ratPrimeIdeal hℓ
  refine Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr ?_)))
  rw [Set.Finite.mem_toFinset]
  exact ⟨⟨Q, inferInstance, hQbot⟩, hcon, card_quotient_under_int (ℓ := ℓ) Q⟩

end Ramified

section DegOneCount

variable (K : Type*) [Field K] [NumberField K]

omit [NumberField K] in
theorem degOneCount_of_not_prime {ℓ : ℕ} (hℓ : ¬ ℓ.Prime) : degOneCount K ℓ = 0 := by
  rw [degOneCount, if_neg hℓ]

omit [NumberField K] in
theorem degOneCount_of_prime {ℓ : ℕ} (hℓ : ℓ.Prime) :
    degOneCount K ℓ
      = {𝔮 ∈ (ratPrimeIdeal ℓ).primesOver (𝓞 K) | Nat.card ((𝓞 K) ⧸ 𝔮) = ℓ}.ncard := by
  rw [degOneCount, if_pos hℓ]

end DegOneCount

section Frob

variable {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]

theorem isConj_arithFrobAt_of_liesOver {ℓ : ℕ} (hℓ : ℓ.Prime) (Q₁ Q₂ : Ideal (𝓞 L))
    [Q₁.IsPrime] [Q₂.IsPrime] [Q₁.LiesOver (ratPrimeIdeal ℓ)] [Q₂.LiesOver (ratPrimeIdeal ℓ)] :
    letI : Finite (𝓞 L ⧸ Q₁) := finite_quotient_of_ne_bot (ne_bot_of_liesOver_ratPrimeIdeal hℓ)
    letI : Finite (𝓞 L ⧸ Q₂) := finite_quotient_of_ne_bot (ne_bot_of_liesOver_ratPrimeIdeal hℓ)
    IsConj (arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q₁) (arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q₂) := by
  letI : Finite (𝓞 L ⧸ Q₁) := finite_quotient_of_ne_bot (ne_bot_of_liesOver_ratPrimeIdeal hℓ)
  letI : Finite (𝓞 L ⧸ Q₂) := finite_quotient_of_ne_bot (ne_bot_of_liesOver_ratPrimeIdeal hℓ)
  exact isConj_arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q₁ Q₂
    ((Q₁.over_def (ratPrimeIdeal ℓ)).symm.trans (Q₂.over_def (ratPrimeIdeal ℓ)))

variable (L)

theorem realizesCyclicAt_of_exists (σ : L ≃ₐ[ℚ] L) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (Q₀ : Ideal (𝓞 L)) [Q₀.IsPrime] [Q₀.LiesOver (ratPrimeIdeal ℓ)]
    (h : ∀ _ : Finite (𝓞 L ⧸ Q₀),
      ∃ k : ℕ, k.Coprime (orderOf σ) ∧ IsConj (σ ^ k) (arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q₀)) :
    RealizesCyclicAt L σ ℓ := by
  refine ⟨hℓ, fun Q hQp hQl hQf => ?_⟩
  haveI : Finite (𝓞 L ⧸ Q₀) := finite_quotient_of_ne_bot (ne_bot_of_liesOver_ratPrimeIdeal hℓ)
  obtain ⟨k, hk, hconj⟩ := h ‹_›
  exact ⟨k, hk, hconj.trans (isConj_arithFrobAt_of_liesOver hℓ Q₀ Q)⟩

end Frob

end FrobeniusDensity

end

section

open Ideal NumberField Filter Topology Asymptotics IsDedekindDomain
  UniqueFactorizationMonoid
open scoped ENNReal NNReal

namespace FrobeniusDensity

variable (K : Type*) [Field K] [NumberField K]

noncomputable def normRpow (s : ℝ) (I : Ideal (𝓞 K)) : ℝ≥0∞ :=
  (Ideal.absNorm I : ℝ≥0∞) ^ (-s)

noncomputable def idealSum (s : ℝ) : ℝ≥0∞ :=
  ∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥}, normRpow K s I.1

noncomputable def primeSum (s : ℝ) : ℝ≥0∞ :=
  ∑' v : HeightOneSpectrum (𝓞 K), normRpow K s v.asIdeal

noncomputable def primeSqSum (s : ℝ) : ℝ≥0∞ :=
  ∑' v : HeightOneSpectrum (𝓞 K), normRpow K s v.asIdeal ^ 2

variable {K}

def IsFactoredBy (T : Finset (HeightOneSpectrum (𝓞 K))) (I : Ideal (𝓞 K)) : Prop :=
  I ≠ ⊥ ∧ ∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal ∣ I → v ∈ T

variable (K) in

noncomputable def factoredSum (T : Finset (HeightOneSpectrum (𝓞 K))) (s : ℝ) : ℝ≥0∞ :=
  ∑' I : {I : Ideal (𝓞 K) // IsFactoredBy T I}, normRpow K s I.1

lemma one_le_absNorm {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) : 1 ≤ Ideal.absNorm I :=
  Nat.one_le_iff_ne_zero.mpr (fun h => hI (Ideal.absNorm_eq_zero_iff.mp h))

variable (K) in

noncomputable def primeFactors (I : Ideal (𝓞 K)) : Finset (HeightOneSpectrum (𝓞 K)) :=
  if hI : I = ⊥ then ∅ else (finite_setOf_dvd hI).toFinset

variable (K)

theorem exists_prime_liesOver (v : HeightOneSpectrum (𝓞 K)) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ v.asIdeal.LiesOver (ratPrimeIdeal ℓ) := by
  have hJp : (v.asIdeal.under ℤ).IsPrime := Ideal.IsPrime.under ℤ v.asIdeal
  have hmem : (Ideal.absNorm v.asIdeal : ℤ) ∈ v.asIdeal.under ℤ := by
    rw [Ideal.under_def, Ideal.mem_comap, algebraMap_int_eq, map_natCast]
    exact Ideal.absNorm_mem v.asIdeal
  have hJne : v.asIdeal.under ℤ ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot, Int.natCast_eq_zero] at hmem
    exact Nat.one_le_iff_ne_zero.mp (one_le_absNorm v.ne_bot) hmem
  refine ⟨(Submodule.IsPrincipal.generator (v.asIdeal.under ℤ)).natAbs,
    Int.prime_iff_natAbs_prime.mp
      (Submodule.IsPrincipal.prime_generator_of_isPrime _ hJne), ⟨?_⟩⟩
  rw [ratPrimeIdeal, Int.span_natAbs, Ideal.span_singleton_generator]

variable {K}

noncomputable def ratBelow (v : HeightOneSpectrum (𝓞 K)) : ℕ :=
  (exists_prime_liesOver K v).choose

theorem ratBelow_prime (v : HeightOneSpectrum (𝓞 K)) : (ratBelow v).Prime :=
  (exists_prime_liesOver K v).choose_spec.1

instance liesOver_ratBelow (v : HeightOneSpectrum (𝓞 K)) :
    v.asIdeal.LiesOver (ratPrimeIdeal (ratBelow v)) :=
  (exists_prime_liesOver K v).choose_spec.2

variable (K)

noncomputable def degOneSum (S₀ : Finset ℕ) (s : ℝ) : ℝ≥0∞ :=
  ∑' ℓ : ℕ, (if ℓ ∈ S₀ then 0 else (degOneCount K ℓ : ℝ≥0∞)) * (ℓ : ℝ≥0∞) ^ (-s)

noncomputable def cutSum (S₀ : Finset ℕ) (s : ℝ) : ℝ≥0∞ :=
  ∑' ℓ : ℕ, (if ℓ ∈ S₀ then (degOneCount K ℓ : ℝ≥0∞) else 0) * (ℓ : ℝ≥0∞) ^ (-s)

noncomputable def tailSum (s : ℝ) : ℝ≥0∞ :=
  ∑' v : HeightOneSpectrum (𝓞 K),
    if (Ideal.absNorm v.asIdeal).Prime then 0 else normRpow K s v.asIdeal

noncomputable def tailConst : ℝ≥0∞ :=
  ∑' ℓ : ℕ, if ℓ.Prime then ((ℓ : ℝ≥0∞) ^ 2)⁻¹ else 0

noncomputable def idealCount (n : ℕ) : ℕ :=
  Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n}

noncomputable def zetaTerm (s : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else idealCount K n * (n : ℝ) ^ (-s)

end FrobeniusDensity

end

section

open Ideal NumberField Filter Topology Asymptotics IsDedekindDomain
open scoped ENNReal

namespace FrobeniusDensity
open FrobeniusDensity

variable (K : Type*) [Field K] [NumberField K]

lemma zetaTerm_nonneg (s : ℝ) (n : ℕ) : 0 ≤ zetaTerm K s n := by
  unfold zetaTerm
  split
  · exact le_refl 0
  · exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private lemma tendsto_sum_idealCount_div :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, (idealCount K k : ℝ)) / n) atTop
      (𝓝 (dedekindZeta_residue K)) := by
  simp only [idealCount]
  refine ((Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr fun n ↦ ?_
  simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
  congr
  rw [← add_left_inj 1, ← card_norm_le_eq_card_norm_le_add_one,
    show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
    show 1 = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} by
      simp [Ideal.absNorm_eq_zero_iff],
    Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
    ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ ↦ Ideal.finite_setOf_absNorm_eq k)]
  simp [Set.coe_eq_subtype]

private lemma isBigO_sum_of_tendsto_div :
    (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (idealCount K k : ℝ))
      =O[atTop] (fun n => (n : ℝ) ^ (1:ℝ)) := by
  simp only [Real.rpow_one]
  rw [isBigO_iff]

  have hbdd : BddAbove (Set.range (fun n : ℕ =>
      (∑ k ∈ Finset.Icc 1 n, (idealCount K k : ℝ)) / n)) :=
    (tendsto_sum_idealCount_div K).bddAbove_range
  obtain ⟨C, hC⟩ := hbdd
  refine ⟨max C 0, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [Real.norm_of_nonneg hn'.le,
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)]
  calc ∑ k ∈ Finset.Icc 1 n, (idealCount K k : ℝ)
      = ((∑ k ∈ Finset.Icc 1 n, (idealCount K k : ℝ)) / n) * n := by field_simp
    _ ≤ C * n := mul_le_mul_of_nonneg_right (hC ⟨n, rfl⟩) hn'.le
    _ ≤ max C 0 * n := mul_le_mul_of_nonneg_right (le_max_left _ _) hn'.le

private lemma LSeriesSummable_idealCount {s : ℝ} (hs : 1 < s) :
    LSeriesSummable (fun n => (idealCount K n : ℂ)) s := by
  refine LSeriesSummable_of_sum_norm_bigO_and_nonneg (f := fun n => (idealCount K n : ℝ))
    ?_ (fun n => Nat.cast_nonneg _) zero_le_one (by simpa using hs)
  exact isBigO_sum_of_tendsto_div K

private lemma term_eq_ofReal_zetaTerm (s : ℝ) (n : ℕ) :
    LSeries.term (fun n => (idealCount K n : ℂ)) s n = (zetaTerm K s n : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [zetaTerm, LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, zetaTerm, if_neg hn]
    have hpos : (0:ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_cpow hpos.le,
      Complex.ofReal_neg, Complex.ofReal_natCast, Complex.cpow_neg, div_eq_mul_inv]

private lemma summable_zetaTerm {s : ℝ} (hs : 1 < s) : Summable (zetaTerm K s) := by
  have h : Summable fun n => ((zetaTerm K s n : ℝ) : ℂ) := by
    refine (LSeriesSummable_idealCount K hs).congr fun n => ?_
    exact term_eq_ofReal_zetaTerm K s n
  exact Complex.summable_ofReal.mp h

private def NormFiber (n : ℕ) : Type _ :=
  {I : {I : Ideal (𝓞 K) // I ≠ ⊥} // Ideal.absNorm I.1 = n}

private noncomputable def normFiberEquiv :
    (Σ n : ℕ, NormFiber K n) ≃ {I : Ideal (𝓞 K) // I ≠ ⊥} where
  toFun p := p.2.1
  invFun I := ⟨Ideal.absNorm I.1, I, rfl⟩
  left_inv p := by rcases p with ⟨n, I, rfl⟩; rfl
  right_inv I := rfl

private lemma tsum_normFiber (s : ℝ) (n : ℕ) :
    ∑' I : NormFiber K n, normRpow K s I.1.1 = ENNReal.ofReal (zetaTerm K s n) := by
  have hconst : ∀ I : NormFiber K n, normRpow K s I.1.1 = (n : ℝ≥0∞) ^ (-s) := fun I => by
    rw [normRpow, I.2]
  rw [tsum_congr hconst, ENNReal.tsum_const]
  rcases eq_or_ne n 0 with rfl | hn
  · have : IsEmpty (NormFiber K 0) := ⟨fun I => I.1.2 (Ideal.absNorm_eq_zero_iff.mp I.2)⟩
    simp [zetaTerm, ENat.card_eq_coe_natCard]
  · have hpos : (0:ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hequiv : NormFiber K n ≃ {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
      { toFun := fun I => ⟨I.1.1, I.2⟩
        invFun := fun I => ⟨⟨I.1, fun h => hn (by rw [← I.2, h, Ideal.absNorm_bot])⟩, I.2⟩
        left_inv := fun I => rfl
        right_inv := fun I => rfl }
    have hfin : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
      (Ideal.finite_setOf_absNorm_eq n).to_subtype
    have hfin' : Finite (NormFiber K n) := Finite.of_equiv _ hequiv.symm
    rw [zetaTerm, if_neg hn, ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_rpow_of_pos hpos, ENat.card_eq_coe_natCard, Nat.card_congr hequiv]
    simp only [ENNReal.ofReal_natCast, idealCount]
    norm_cast

private lemma idealSum_eq_tsum_zetaTerm (s : ℝ) :
    idealSum K s = ∑' n : ℕ, ENNReal.ofReal (zetaTerm K s n) := by
  rw [idealSum, ← Equiv.tsum_eq (normFiberEquiv K) (fun I => normRpow K s I.1),
    ENNReal.tsum_sigma']
  exact tsum_congr fun n => tsum_normFiber K s n

end FrobeniusDensity

private theorem FrobeniusDensity.idealSum_ne_top (K : Type*) [Field K] [NumberField K] {s : ℝ} (hs : 1 < s) :
    FrobeniusDensity.idealSum K s ≠ ⊤ := by
  rw [FrobeniusDensity.idealSum_eq_tsum_zetaTerm,
    ← ENNReal.ofReal_tsum_of_nonneg (FrobeniusDensity.zetaTerm_nonneg K s)
      (FrobeniusDensity.summable_zetaTerm K hs)]
  exact ENNReal.ofReal_ne_top

end

section

open Ideal NumberField Filter Topology Asymptotics IsDedekindDomain
open scoped ENNReal

namespace FrobeniusDensity
open FrobeniusDensity

variable (K : Type*) [Field K] [NumberField K]

private lemma dedekindZeta_eq_ofReal_tsum (s : ℝ) :
    dedekindZeta K s = ((∑' n, zetaTerm K s n : ℝ) : ℂ) := by
  rw [dedekindZeta, LSeries, Complex.ofReal_tsum]
  exact tsum_congr fun n => term_eq_ofReal_zetaTerm K s n

private lemma idealSum_toReal_eq {s : ℝ} (hs : 1 < s) :
    (idealSum K s).toReal = ∑' n, zetaTerm K s n := by
  rw [idealSum_eq_tsum_zetaTerm,
    ← ENNReal.ofReal_tsum_of_nonneg (zetaTerm_nonneg K s) (summable_zetaTerm K hs),
    ENNReal.toReal_ofReal]
  exact tsum_nonneg (zetaTerm_nonneg K s)

end FrobeniusDensity

open FrobeniusDensity

private theorem FrobeniusDensity.tendsto_sub_one_mul_idealSum_test (K : Type*) [Field K] [NumberField K] :
    Filter.Tendsto (fun s : ℝ => (s - 1) * (FrobeniusDensity.idealSum K s).toReal)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (dedekindZeta_residue K)) := by
  rw [← Filter.tendsto_ofReal_iff]
  refine (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Set.mem_Ioi] at hs
  rw [idealSum_toReal_eq K hs, dedekindZeta_eq_ofReal_tsum]
  push_cast
  ring

end

section

open Ideal NumberField Filter Topology Asymptotics IsDedekindDomain UniqueFactorizationMonoid

open scoped ENNReal NNReal

namespace FrobeniusDensity
open FrobeniusDensity

variable {K : Type*} [Field K] [NumberField K]

section normRpow

variable {s : ℝ}

lemma two_le_absNorm (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  rw [Nat.two_le_iff]
  exact ⟨fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h),
    fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)⟩

lemma product_one_le_cast_absNorm {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    (1 : ℝ≥0∞) ≤ (Ideal.absNorm I : ℝ≥0∞) := by
  exact_mod_cast one_le_absNorm hI

lemma normRpow_le_one {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hs : 0 ≤ s) : normRpow K s I ≤ 1 := by
  rcases hs.eq_or_lt with rfl | hs
  · simp [normRpow]
  · exact ENNReal.rpow_le_one_of_one_le_of_neg (product_one_le_cast_absNorm hI) (neg_neg_iff_pos.mpr hs)

lemma normRpow_ne_top {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hs : 0 ≤ s) : normRpow K s I ≠ ∞ :=
  ((normRpow_le_one hI hs).trans_lt ENNReal.one_lt_top).ne

lemma one_lt_cast_absNorm (v : HeightOneSpectrum (𝓞 K)) :
    (1 : ℝ≥0∞) < (Ideal.absNorm v.asIdeal : ℝ≥0∞) := by
  exact_mod_cast Nat.lt_of_lt_of_le Nat.one_lt_two (two_le_absNorm v)

lemma normRpow_lt_one (v : HeightOneSpectrum (𝓞 K)) (hs : 0 < s) :
    normRpow K s v.asIdeal < 1 :=
  ENNReal.rpow_lt_one_of_one_lt_of_neg (one_lt_cast_absNorm v) (neg_neg_iff_pos.mpr hs)

lemma normRpow_top : normRpow K s (⊤ : Ideal (𝓞 K)) = 1 := by
  simp [normRpow]

lemma normRpow_mul {I J : Ideal (𝓞 K)} :
    normRpow K s (I * J) = normRpow K s I * normRpow K s J := by
  unfold normRpow
  rw [map_mul, Nat.cast_mul, ENNReal.mul_rpow_of_ne_top (by simp) (by simp)]

lemma normRpow_pow {I : Ideal (𝓞 K)} (e : ℕ) :
    normRpow K s (I ^ e) = normRpow K s I ^ e := by
  induction e with
  | zero => simpa using normRpow_top
  | succ n ih => rw [pow_succ, pow_succ, normRpow_mul, ih]

end normRpow

section Factors
lemma mem_primeFactors {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) {v : HeightOneSpectrum (𝓞 K)} :
    v ∈ primeFactors K I ↔ v.asIdeal ∣ I := by
  simp [primeFactors, hI]

lemma isFactoredBy_primeFactors {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    IsFactoredBy (primeFactors K I) I :=
  ⟨hI, fun _ hv => (mem_primeFactors hI).mpr hv⟩

namespace IsFactoredBy
omit [NumberField K] in
private lemma mono {T T' : Finset (HeightOneSpectrum (𝓞 K))} (hTT' : T ⊆ T')
    {I : Ideal (𝓞 K)} (hI : IsFactoredBy T I) : IsFactoredBy T' I :=
  ⟨hI.1, fun v hv => hTT' (hI.2 v hv)⟩

end IsFactoredBy
omit [NumberField K] in
lemma isFactoredBy_top (T : Finset (HeightOneSpectrum (𝓞 K))) :
    IsFactoredBy T (⊤ : Ideal (𝓞 K)) := by
  refine ⟨by simp, fun v hv => absurd ?_ v.isPrime.ne_top⟩
  exact top_le_iff.mp (Ideal.le_of_dvd hv)

lemma eq_top_of_isFactoredBy_empty {I : Ideal (𝓞 K)}
    (hI : IsFactoredBy (∅ : Finset (HeightOneSpectrum (𝓞 K))) I) : I = ⊤ := by
  by_contra hne
  obtain ⟨P, hP⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors hI.1
    fun h => hne (Ideal.isUnit_iff.mp h)
  obtain ⟨hP1, hP2⟩ := (UniqueFactorizationMonoid.mem_normalizedFactors_iff hI.1).mp hP
  exact absurd (hI.2 ⟨P, Ideal.isPrime_of_prime hP1, hP1.ne_zero⟩ hP2) (Finset.notMem_empty _)

end Factors

section EulerProduct

variable {s : ℝ}

noncomputable def consFactored (v : HeightOneSpectrum (𝓞 K))
    {T : Finset (HeightOneSpectrum (𝓞 K))} (hv : v ∉ T)
    (p : ℕ × {I : Ideal (𝓞 K) // IsFactoredBy T I}) :
    {I : Ideal (𝓞 K) // IsFactoredBy (T.cons v hv) I} := by
  refine ⟨v.asIdeal ^ p.1 * p.2.1, mul_ne_zero (pow_ne_zero _ v.ne_bot) p.2.2.1, fun w hw => ?_⟩
  rcases (Prime.dvd_mul w.prime).mp hw with hw | hw
  · have h1 : w.asIdeal ∣ v.asIdeal := w.prime.dvd_of_dvd_pow hw
    have h2 : w = v := HeightOneSpectrum.ext <|
      associated_iff_eq.mp ((Prime.dvd_prime_iff_associated w.prime v.prime).mp h1)
    simp [h2]
  · exact Finset.mem_cons_of_mem (p.2.2.2 w hw)

lemma consFactored_injective (v : HeightOneSpectrum (𝓞 K))
    {T : Finset (HeightOneSpectrum (𝓞 K))} (hv : v ∉ T) :
    Function.Injective (consFactored v hv) := by
  classical
  have hcount : ∀ (e : ℕ) (J : {I : Ideal (𝓞 K) // IsFactoredBy T I}),
      Multiset.count v.asIdeal (normalizedFactors (v.asIdeal ^ e * J.1)) = e := by
    intro e J
    rw [normalizedFactors_mul (pow_ne_zero _ v.ne_bot) J.2.1, normalizedFactors_pow,
      normalizedFactors_irreducible v.prime.irreducible, Multiset.count_add,
      Multiset.count_nsmul, normalize_eq, Multiset.count_singleton_self, mul_one,
      Multiset.count_eq_zero_of_notMem, add_zero]
    intro hmem
    exact hv (J.2.2 v ((UniqueFactorizationMonoid.mem_normalizedFactors_iff J.2.1).mp hmem).2)
  rintro ⟨e, J⟩ ⟨e', J'⟩ h
  have h' : v.asIdeal ^ e * J.1 = v.asIdeal ^ e' * J'.1 := congrArg Subtype.val h
  have he : e = e' := by rw [← hcount e J, ← hcount e' J', h']
  subst he
  exact Prod.ext rfl (Subtype.ext (mul_left_cancel₀ (pow_ne_zero _ v.ne_bot) h'))

lemma consFactored_surjective (v : HeightOneSpectrum (𝓞 K))
    {T : Finset (HeightOneSpectrum (𝓞 K))} (hv : v ∉ T) :
    Function.Surjective (consFactored v hv) := by
  rintro ⟨I, hI0, hIfac⟩
  have hfin : FiniteMultiplicity v.asIdeal I := .of_prime_left v.prime hI0
  obtain ⟨J, hJ, hvJ⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  have hJ0 : J ≠ ⊥ := by
    rintro rfl
    exact hI0 (by simpa using hJ)
  refine ⟨⟨multiplicity v.asIdeal I, J, hJ0, fun w hw => ?_⟩, Subtype.ext hJ.symm⟩
  have hwI : w.asIdeal ∣ I := hw.trans ((dvd_mul_left J _).trans (dvd_of_eq hJ.symm))
  rcases Finset.mem_cons.mp (hIfac w hwI) with rfl | hmem
  · exact absurd hw hvJ
  · exact hmem

noncomputable def consFactoredEquiv (v : HeightOneSpectrum (𝓞 K))
    {T : Finset (HeightOneSpectrum (𝓞 K))} (hv : v ∉ T) :
    ℕ × {I : Ideal (𝓞 K) // IsFactoredBy T I} ≃
      {I : Ideal (𝓞 K) // IsFactoredBy (T.cons v hv) I} :=
  Equiv.ofBijective _ ⟨consFactored_injective v hv, consFactored_surjective v hv⟩

lemma factoredSum_empty (s : ℝ) :
    factoredSum K (∅ : Finset (HeightOneSpectrum (𝓞 K))) s = 1 := by
  have huniq : ∀ I : {I : Ideal (𝓞 K) // IsFactoredBy ∅ I},
      I = ⟨⊤, isFactoredBy_top ∅⟩ := fun I => Subtype.ext (eq_top_of_isFactoredBy_empty I.2)
  rw [factoredSum, tsum_eq_single (⟨⊤, isFactoredBy_top ∅⟩ : {I : Ideal (𝓞 K) // IsFactoredBy ∅ I})
    (fun b hb => absurd (huniq b) hb)]
  exact normRpow_top

lemma factoredSum_cons (v : HeightOneSpectrum (𝓞 K))
    {T : Finset (HeightOneSpectrum (𝓞 K))} (hv : v ∉ T) (s : ℝ) :
    factoredSum K (T.cons v hv) s =
      (1 - normRpow K s v.asIdeal)⁻¹ * factoredSum K T s := by
  have h1 : factoredSum K (T.cons v hv) s =
      ∑' p : ℕ × {I : Ideal (𝓞 K) // IsFactoredBy T I},
        normRpow K s ((consFactoredEquiv v hv p).1) :=
    (Equiv.tsum_eq (consFactoredEquiv v hv) fun I => normRpow K s I.1).symm
  have h2 : ∀ p : ℕ × {I : Ideal (𝓞 K) // IsFactoredBy T I},
      normRpow K s ((consFactoredEquiv v hv p).1) =
        normRpow K s v.asIdeal ^ p.1 * normRpow K s p.2.1 := by
    intro p
    show normRpow K s (v.asIdeal ^ p.1 * p.2.1) = _
    rw [normRpow_mul, normRpow_pow]
  calc factoredSum K (T.cons v hv) s
      = ∑' p : ℕ × {I : Ideal (𝓞 K) // IsFactoredBy T I},
          normRpow K s v.asIdeal ^ p.1 * normRpow K s p.2.1 := by rw [h1]; exact tsum_congr h2
    _ = ∑' (e : ℕ) (J : {I : Ideal (𝓞 K) // IsFactoredBy T I}),
          normRpow K s v.asIdeal ^ e * normRpow K s J.1 :=
        ENNReal.tsum_prod
          (f := fun e (J : {I : Ideal (𝓞 K) // IsFactoredBy T I}) =>
            normRpow K s v.asIdeal ^ e * normRpow K s J.1)
    _ = ∑' e : ℕ, normRpow K s v.asIdeal ^ e * factoredSum K T s := by
          simp_rw [ENNReal.tsum_mul_left]; rfl
    _ = (∑' e : ℕ, normRpow K s v.asIdeal ^ e) * factoredSum K T s := ENNReal.tsum_mul_right
    _ = (1 - normRpow K s v.asIdeal)⁻¹ * factoredSum K T s := by rw [ENNReal.tsum_geometric]

lemma factoredSum_eq_prod (T : Finset (HeightOneSpectrum (𝓞 K))) (s : ℝ) :
    factoredSum K T s = ∏ v ∈ T, (1 - normRpow K s v.asIdeal)⁻¹ := by
  induction T using Finset.cons_induction_on with
  | empty => simpa using factoredSum_empty s
  | cons v T hv ih => rw [factoredSum_cons v hv, ih, Finset.prod_cons]

lemma factoredSum_le_idealSum (T : Finset (HeightOneSpectrum (𝓞 K))) (s : ℝ) :
    factoredSum K T s ≤ idealSum K s := by
  have hinj : Function.Injective
      (fun I : {I : Ideal (𝓞 K) // IsFactoredBy T I} =>
        (⟨I.1, I.2.1⟩ : {I : Ideal (𝓞 K) // I ≠ ⊥})) := by
    rintro ⟨I, hI⟩ ⟨J, hJ⟩ h
    simp only [Subtype.mk.injEq] at h ⊢
    exact h
  exact ENNReal.tsum_comp_le_tsum_of_injective hinj fun I => normRpow K s I.1

lemma idealSum_eq_iSup_factoredSum (s : ℝ) :
    idealSum K s = ⨆ T : Finset (HeightOneSpectrum (𝓞 K)), factoredSum K T s := by
  classical
  refine le_antisymm ?_ (iSup_le fun T => factoredSum_le_idealSum T s)
  rw [idealSum, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  set T : Finset (HeightOneSpectrum (𝓞 K)) := F.biUnion fun I => primeFactors K I.1 with hT
  have hmem : ∀ I ∈ F, IsFactoredBy T I.1 := fun I hI =>
    (isFactoredBy_primeFactors I.2).mono (Finset.subset_biUnion_of_mem _ hI)
  have hinj : Function.Injective
      (fun I : F => (⟨I.1.1, hmem I.1 I.2⟩ : {I : Ideal (𝓞 K) // IsFactoredBy T I})) := by
    rintro ⟨⟨I, hI0⟩, hIF⟩ ⟨⟨J, hJ0⟩, hJF⟩ h
    simp only [Subtype.mk.injEq] at h ⊢
    exact h
  calc ∑ I ∈ F, normRpow K s I.1
      = ∑ I ∈ F.attach, normRpow K s I.1.1 := (Finset.sum_attach F _).symm
    _ = ∑' I : F, normRpow K s I.1.1 := by rw [tsum_fintype, Finset.univ_eq_attach]
    _ ≤ ∑' I : {I : Ideal (𝓞 K) // IsFactoredBy T I}, normRpow K s I.1 :=
        ENNReal.tsum_comp_le_tsum_of_injective hinj fun I => normRpow K s I.1
    _ = factoredSum K T s := rfl
    _ ≤ ⨆ T : Finset (HeightOneSpectrum (𝓞 K)), factoredSum K T s :=
        le_iSup (fun T => factoredSum K T s) T

end EulerProduct

section Comparisons

lemma product_primeSum_le_idealSum (s : ℝ) : primeSum K s ≤ idealSum K s := by
  have hinj : Function.Injective
      (fun v : HeightOneSpectrum (𝓞 K) => (⟨v.asIdeal, v.ne_bot⟩ : {I : Ideal (𝓞 K) // I ≠ ⊥})) :=
    fun v w h => HeightOneSpectrum.ext (by simpa using congrArg Subtype.val h)
  exact ENNReal.tsum_comp_le_tsum_of_injective hinj fun I => normRpow K s I.1

lemma primeSqSum_le_idealSum_two {s : ℝ} (hs : 1 ≤ s) : primeSqSum K s ≤ idealSum K 2 := by
  refine le_trans (ENNReal.tsum_le_tsum fun v => ?_) (product_primeSum_le_idealSum (K := K) 2)
  have h1 : normRpow K s v.asIdeal ^ (2 : ℕ) = (Ideal.absNorm v.asIdeal : ℝ≥0∞) ^ (-s * 2) := by
    rw [normRpow, ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
    norm_num
  rw [h1, normRpow]
  refine ENNReal.rpow_le_rpow_of_exponent_le (product_one_le_cast_absNorm v.ne_bot) ?_
  nlinarith

lemma one_le_idealSum (s : ℝ) : 1 ≤ idealSum K s := by
  have h : normRpow K s (⊤ : Ideal (𝓞 K)) ≤ idealSum K s :=
    ENNReal.le_tsum (⟨⊤, by simp⟩ : {I : Ideal (𝓞 K) // I ≠ ⊥})
  rwa [normRpow_top] at h

lemma one_le_factoredSum (T : Finset (HeightOneSpectrum (𝓞 K))) (s : ℝ) :
    1 ≤ factoredSum K T s := by
  have h : normRpow K s (⊤ : Ideal (𝓞 K)) ≤ factoredSum K T s :=
    ENNReal.le_tsum (⟨⊤, isFactoredBy_top T⟩ : {I : Ideal (𝓞 K) // IsFactoredBy T I})
  rwa [normRpow_top] at h

lemma factoredSum_toReal_pos {T : Finset (HeightOneSpectrum (𝓞 K))} {s : ℝ}
    (hfin : idealSum K s ≠ ∞) : 0 < (factoredSum K T s).toReal := by
  refine ENNReal.toReal_pos_iff.mpr ⟨lt_of_lt_of_le zero_lt_one (one_le_factoredSum T s), ?_⟩
  exact lt_top_iff_ne_top.mpr fun h => hfin (eq_top_iff.mpr (h ▸ factoredSum_le_idealSum T s))

lemma product_primeSum_ne_top {s : ℝ} (hfin : idealSum K s ≠ ∞) : primeSum K s ≠ ∞ :=
  fun h => hfin (eq_top_iff.mpr (h ▸ product_primeSum_le_idealSum s))

lemma idealSum_toReal_pos {s : ℝ} (hfin : idealSum K s ≠ ∞) : 0 < (idealSum K s).toReal :=
  ENNReal.toReal_pos_iff.mpr
    ⟨lt_of_lt_of_le zero_lt_one (one_le_idealSum s), lt_top_iff_ne_top.mpr hfin⟩

end Comparisons

section LogIneq

lemma le_neg_log_one_sub {x : ℝ} (hx1 : x < 1) : x ≤ -Real.log (1 - x) := by
  have h := Real.log_le_sub_one_of_pos (x := 1 - x) (by linarith)
  linarith

lemma neg_log_one_sub_le {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -Real.log (1 - x) ≤ x + 2 * x ^ 2 := by
  have h1 : (1 - x)⁻¹ ≤ 1 + x + 2 * x ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  have h2 : (1 + x + 2 * x ^ 2 : ℝ) ≤ Real.exp (x + 2 * x ^ 2) := by
    have := Real.add_one_le_exp (x + 2 * x ^ 2)
    linarith
  have h3 : Real.log (1 - x)⁻¹ ≤ x + 2 * x ^ 2 := by
    calc Real.log (1 - x)⁻¹ ≤ Real.log (Real.exp (x + 2 * x ^ 2)) :=
          Real.log_le_log (inv_pos.mpr (by linarith)) (h1.trans h2)
      _ = x + 2 * x ^ 2 := Real.log_exp _
  rwa [Real.log_inv] at h3

end LogIneq

section LogSandwich

variable {s : ℝ}

lemma normRpow_toReal_nonneg (v : HeightOneSpectrum (𝓞 K)) :
    0 ≤ (normRpow K s v.asIdeal).toReal := ENNReal.toReal_nonneg

lemma normRpow_toReal_le_half (v : HeightOneSpectrum (𝓞 K)) (hs : 1 ≤ s) :
    (normRpow K s v.asIdeal).toReal ≤ 1 / 2 := by
  have h1 : normRpow K s v.asIdeal ≤ (Ideal.absNorm v.asIdeal : ℝ≥0∞) ^ (-1 : ℝ) :=
    ENNReal.rpow_le_rpow_of_exponent_le (product_one_le_cast_absNorm v.ne_bot) (by linarith)
  have h2 : (Ideal.absNorm v.asIdeal : ℝ≥0∞) ^ (-1 : ℝ) ≤ (2 : ℝ≥0∞) ^ (-1 : ℝ) := by
    rw [ENNReal.rpow_neg_one, ENNReal.rpow_neg_one]
    exact ENNReal.inv_le_inv' (by exact_mod_cast two_le_absNorm v)
  have h3 : ((2 : ℝ≥0∞) ^ (-1 : ℝ)).toReal = 1 / 2 := by
    rw [ENNReal.rpow_neg_one]
    simp
  calc (normRpow K s v.asIdeal).toReal
      ≤ ((2 : ℝ≥0∞) ^ (-1 : ℝ)).toReal := by
        refine (ENNReal.toReal_le_toReal ?_ (by simp [ENNReal.rpow_neg_one])).mpr (h1.trans h2)
        exact normRpow_ne_top v.ne_bot (by linarith)
    _ = 1 / 2 := h3

lemma normRpow_toReal_lt_one (v : HeightOneSpectrum (𝓞 K)) (hs : 1 ≤ s) :
    (normRpow K s v.asIdeal).toReal < 1 :=
  lt_of_le_of_lt (normRpow_toReal_le_half v hs) (by norm_num)

lemma toReal_eulerFactor (v : HeightOneSpectrum (𝓞 K)) (hs : 1 ≤ s) :
    ((1 - normRpow K s v.asIdeal)⁻¹).toReal =
      (1 - (normRpow K s v.asIdeal).toReal)⁻¹ := by
  rw [ENNReal.toReal_inv,
    ENNReal.toReal_sub_of_le (normRpow_lt_one v (by linarith)).le (by simp), ENNReal.toReal_one]

lemma log_factoredSum_toReal (T : Finset (HeightOneSpectrum (𝓞 K))) (hs : 1 ≤ s) :
    Real.log ((factoredSum K T s).toReal) =
      ∑ v ∈ T, -Real.log (1 - (normRpow K s v.asIdeal).toReal) := by
  rw [factoredSum_eq_prod, ENNReal.toReal_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [toReal_eulerFactor v hs, Real.log_inv]
  · intro v _
    rw [toReal_eulerFactor v hs]
    exact (inv_pos.mpr (by linarith [normRpow_toReal_lt_one v hs])).ne'

lemma sum_normRpow_toReal_le (T : Finset (HeightOneSpectrum (𝓞 K))) (hs : 1 ≤ s)
    (hfin : primeSum K s ≠ ∞) :
    ∑ v ∈ T, (normRpow K s v.asIdeal).toReal ≤ (primeSum K s).toReal := by
  have hne : ∀ v ∈ T, normRpow K s v.asIdeal ≠ ∞ := fun v _ =>
    normRpow_ne_top v.ne_bot (by linarith)
  rw [← ENNReal.toReal_sum hne]
  exact (ENNReal.toReal_le_toReal
    (ENNReal.sum_lt_top.mpr fun v hv => (hne v hv).lt_top).ne hfin).mpr (ENNReal.sum_le_tsum T)

lemma sum_normRpow_sq_toReal_le (T : Finset (HeightOneSpectrum (𝓞 K))) (hs : 1 ≤ s)
    (hfin2 : idealSum K 2 ≠ ∞) :
    ∑ v ∈ T, (normRpow K s v.asIdeal).toReal ^ 2 ≤ (idealSum K 2).toReal := by
  have hne : ∀ v : HeightOneSpectrum (𝓞 K), normRpow K s v.asIdeal ^ (2:ℕ) ≠ ∞ := fun v =>
    ENNReal.pow_ne_top (normRpow_ne_top v.ne_bot (by linarith))
  have hsq : primeSqSum K s ≠ ∞ :=
    fun h => hfin2 (eq_top_iff.mpr (h ▸ primeSqSum_le_idealSum_two hs))
  calc ∑ v ∈ T, (normRpow K s v.asIdeal).toReal ^ 2
      = ∑ v ∈ T, (normRpow K s v.asIdeal ^ (2:ℕ)).toReal := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [ENNReal.toReal_pow]
    _ = (∑ v ∈ T, normRpow K s v.asIdeal ^ (2:ℕ)).toReal :=
        (ENNReal.toReal_sum (fun v _ => hne v)).symm
    _ ≤ (primeSqSum K s).toReal :=
        (ENNReal.toReal_le_toReal
          (ENNReal.sum_lt_top.mpr fun v _ => (hne v).lt_top).ne hsq).mpr
          (ENNReal.sum_le_tsum T)
    _ ≤ (idealSum K 2).toReal :=
        (ENNReal.toReal_le_toReal hsq hfin2).mpr (primeSqSum_le_idealSum_two hs)

theorem primeSum_toReal_le_log_idealSum (hs : 1 ≤ s) (hfin : idealSum K s ≠ ∞) :
    (primeSum K s).toReal ≤ Real.log ((idealSum K s).toReal) := by

  rw [primeSum, ENNReal.tsum_toReal_eq
    (fun v => normRpow_ne_top v.ne_bot (by linarith))]
  refine Real.tsum_le_of_sum_le (fun v => ENNReal.toReal_nonneg) fun T => ?_
  calc ∑ v ∈ T, (normRpow K s v.asIdeal).toReal
      ≤ ∑ v ∈ T, -Real.log (1 - (normRpow K s v.asIdeal).toReal) :=
        Finset.sum_le_sum fun v _ => le_neg_log_one_sub (normRpow_toReal_lt_one v hs)
    _ = Real.log ((factoredSum K T s).toReal) := (log_factoredSum_toReal T hs).symm
    _ ≤ Real.log ((idealSum K s).toReal) := by
        refine Real.log_le_log (factoredSum_toReal_pos hfin)
          ((ENNReal.toReal_le_toReal ?_ hfin).mpr (factoredSum_le_idealSum T s))
        exact fun h => hfin (eq_top_iff.mpr (h ▸ factoredSum_le_idealSum T s))

theorem log_idealSum_le_primeSum_toReal (hs : 1 ≤ s) (hfin : idealSum K s ≠ ∞)
    (hfin2 : idealSum K 2 ≠ ∞) :
    Real.log ((idealSum K s).toReal) ≤
      (primeSum K s).toReal + 2 * (idealSum K 2).toReal := by
  set C : ℝ := (primeSum K s).toReal + 2 * (idealSum K 2).toReal with hC

  have key : ∀ T : Finset (HeightOneSpectrum (𝓞 K)), Real.log ((factoredSum K T s).toReal) ≤ C := by
    intro T
    calc Real.log ((factoredSum K T s).toReal)
        = ∑ v ∈ T, -Real.log (1 - (normRpow K s v.asIdeal).toReal) := log_factoredSum_toReal T hs
      _ ≤ ∑ v ∈ T, ((normRpow K s v.asIdeal).toReal + 2 * (normRpow K s v.asIdeal).toReal ^ 2) :=
          Finset.sum_le_sum fun v _ => neg_log_one_sub_le (normRpow_toReal_nonneg v)
            (normRpow_toReal_le_half v hs)
      _ = (∑ v ∈ T, (normRpow K s v.asIdeal).toReal) +
            2 * ∑ v ∈ T, (normRpow K s v.asIdeal).toReal ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ C := by
          rw [hC]
          have h1 := sum_normRpow_toReal_le T hs (product_primeSum_ne_top hfin)
          have h2 := sum_normRpow_sq_toReal_le T hs hfin2
          linarith

  rw [Real.log_le_iff_le_exp (idealSum_toReal_pos hfin)]
  rw [← ENNReal.toReal_ofReal (Real.exp_nonneg C)]
  refine (ENNReal.toReal_le_toReal hfin (by simp)).mpr ?_
  rw [idealSum_eq_iSup_factoredSum]
  refine iSup_le fun T => ?_
  have hTfin : factoredSum K T s ≠ ∞ :=
    fun h => hfin (eq_top_iff.mpr (h ▸ factoredSum_le_idealSum T s))
  rw [← ENNReal.ofReal_toReal hTfin]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.exp_log (x := (factoredSum K T s).toReal) (factoredSum_toReal_pos hfin)]
  exact Real.exp_le_exp.mpr (key T)

end LogSandwich

variable (K)

private lemma log_idealSum_add_log_isBigO :
    (fun s : ℝ => Real.log ((idealSum K s).toReal) + Real.log (s - 1)) =O[𝓝[>] 1]
      (fun _ => (1:ℝ)) := by
  have h1 : Tendsto (fun s : ℝ => Real.log ((s - 1) * (idealSum K s).toReal)) (𝓝[>] 1)
      (𝓝 (Real.log (dedekindZeta_residue K))) :=
    (tendsto_sub_one_mul_idealSum_test K).log (dedekindZeta_residue_ne_zero K)
  refine (h1.isBigO_one ℝ).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Set.mem_Ioi] at hs
  rw [Real.log_mul (by linarith) (idealSum_toReal_pos (idealSum_ne_top K hs)).ne']
  ring

private lemma primeSum_sub_log_idealSum_isBigO :
    (fun s : ℝ => (primeSum K s).toReal - Real.log ((idealSum K s).toReal)) =O[𝓝[>] 1]
      (fun _ => (1:ℝ)) := by
  rw [isBigO_one_iff]
  refine isBoundedUnder_of_eventually_le (a := 2 * (idealSum K 2).toReal) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Set.mem_Ioi] at hs
  have hfin := idealSum_ne_top K hs
  have hfin2 := idealSum_ne_top K (by norm_num : (1:ℝ) < 2)
  have hub := primeSum_toReal_le_log_idealSum hs.le hfin
  have hlb := log_idealSum_le_primeSum_toReal hs.le hfin hfin2
  have hC2 : (0:ℝ) ≤ 2 * (idealSum K 2).toReal := by positivity
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

end FrobeniusDensity

open FrobeniusDensity

private theorem FrobeniusDensity.primeSum_toReal_add_log_isBigO (K : Type*) [Field K] [NumberField K] :
    (fun s : ℝ => (FrobeniusDensity.primeSum K s).toReal + Real.log (s - 1))
      =O[nhdsWithin 1 (Set.Ioi 1)] (fun _ => (1:ℝ)) := by
  have h := (primeSum_sub_log_idealSum_isBigO K).add (log_idealSum_add_log_isBigO K)
  refine h.congr' (Eventually.of_forall fun s => by ring) EventuallyEq.rfl

end

section

open Ideal NumberField IsDedekindDomain
open scoped ENNReal

namespace FrobeniusDensity
open FrobeniusDensity

variable (K : Type*) [Field K] [NumberField K]

private def PrimeNormFiber (ℓ : ℕ) : Type _ :=
  {v : HeightOneSpectrum (𝓞 K) // Ideal.absNorm v.asIdeal = ℓ}

private noncomputable def primeNormFiberEquiv :
    (Σ ℓ : ℕ, PrimeNormFiber K ℓ) ≃ HeightOneSpectrum (𝓞 K) where
  toFun p := p.2.1
  invFun v := ⟨Ideal.absNorm v.asIdeal, v, rfl⟩
  left_inv p := by rcases p with ⟨ℓ, v, rfl⟩; rfl
  right_inv v := rfl

private scoped instance (ℓ : ℕ) : Finite (PrimeNormFiber K ℓ) := by
  have : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = ℓ} :=
    (Ideal.finite_setOf_absNorm_eq ℓ).to_subtype
  exact Finite.of_injective
    (fun v => (⟨v.1.asIdeal, v.2⟩ : {I : Ideal (𝓞 K) // Ideal.absNorm I = ℓ}))
    fun v w h => Subtype.ext (HeightOneSpectrum.ext (congrArg Subtype.val h))

private theorem liesOver_of_absNorm_eq {v : HeightOneSpectrum (𝓞 K)} {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hv : Ideal.absNorm v.asIdeal = ℓ) : v.asIdeal.LiesOver (ratPrimeIdeal ℓ) := by
  refine ⟨?_⟩
  have := Ideal.span_singleton_absNorm (I := v.asIdeal) (by rw [hv]; exact hℓ)
  rw [hv] at this
  exact this

private theorem natCard_primeNormFiber {ℓ : ℕ} (hℓ : ℓ.Prime) :
    Nat.card (PrimeNormFiber K ℓ) = degOneCount K ℓ := by
  rw [degOneCount_of_prime K hℓ, ← Nat.card_coe_set_eq]
  have hcard : ∀ I : Ideal (𝓞 K), Nat.card ((𝓞 K) ⧸ I) = Ideal.absNorm I := fun I =>
    (Submodule.cardQuot_apply _).symm.trans (Ideal.absNorm_apply I).symm
  refine Nat.card_congr ⟨fun v => ⟨v.1.asIdeal, ?_⟩, fun 𝔮 => ⟨⟨𝔮.1, 𝔮.2.1.1, ?_⟩, ?_⟩, ?_, ?_⟩
  · exact ⟨⟨v.1.isPrime, liesOver_of_absNorm_eq K hℓ v.2⟩, (hcard _).trans v.2⟩
  · haveI := 𝔮.2.1.1
    haveI := 𝔮.2.1.2
    exact ne_bot_of_liesOver_ratPrimeIdeal hℓ
  · exact (hcard 𝔮.1).symm.trans 𝔮.2.2
  · intro v; rfl
  · intro 𝔮; rfl

private theorem tsum_degOne_eq (s : ℝ) :
    (∑' v : HeightOneSpectrum (𝓞 K),
        if (Ideal.absNorm v.asIdeal).Prime then normRpow K s v.asIdeal else 0)
      = ∑' ℓ : ℕ, (degOneCount K ℓ : ℝ≥0∞) * (ℓ : ℝ≥0∞) ^ (-s) := by
  rw [← Equiv.tsum_eq (primeNormFiberEquiv K)
    (fun v => if (Ideal.absNorm v.asIdeal).Prime then normRpow K s v.asIdeal else 0),
    ENNReal.tsum_sigma']
  refine tsum_congr fun ℓ => ?_
  have hfib : ∀ v : PrimeNormFiber K ℓ,
      (if (Ideal.absNorm (primeNormFiberEquiv K ⟨ℓ, v⟩).asIdeal).Prime
        then normRpow K s (primeNormFiberEquiv K ⟨ℓ, v⟩).asIdeal else 0)
      = (if ℓ.Prime then (ℓ : ℝ≥0∞) ^ (-s) else 0) := by
    intro v
    have hv : Ideal.absNorm (primeNormFiberEquiv K ⟨ℓ, v⟩).asIdeal = ℓ := v.2
    rw [normRpow, hv]
  rw [tsum_congr hfib, ENNReal.tsum_const, ENat.card_eq_coe_natCard]
  by_cases hℓ : ℓ.Prime
  · rw [if_pos hℓ, natCard_primeNormFiber K hℓ]
    norm_cast
  · rw [if_neg hℓ, mul_zero, degOneCount_of_not_prime K hℓ, Nat.cast_zero, zero_mul]

end FrobeniusDensity

open FrobeniusDensity

private theorem FrobeniusDensity.primeSum_eq_degOneSum_add (K : Type*) [Field K] [NumberField K] (S₀ : Finset ℕ) (s : ℝ) :
    FrobeniusDensity.primeSum K s =
      FrobeniusDensity.degOneSum K S₀ s + FrobeniusDensity.cutSum K S₀ s +
      FrobeniusDensity.tailSum K s := by
  have hsplit : primeSum K s
      = (∑' v : HeightOneSpectrum (𝓞 K),
          if (Ideal.absNorm v.asIdeal).Prime then normRpow K s v.asIdeal else 0)
        + tailSum K s := by
    rw [primeSum, tailSum, ← ENNReal.tsum_add]
    refine tsum_congr fun v => ?_
    by_cases hv : (Ideal.absNorm v.asIdeal).Prime
    · rw [if_pos hv, if_pos hv, add_zero]
    · rw [if_neg hv, if_neg hv, zero_add]
  rw [hsplit, tsum_degOne_eq, degOneSum, cutSum, ← ENNReal.tsum_add]
  congr 1
  refine tsum_congr fun ℓ => ?_
  by_cases hℓ : ℓ ∈ S₀
  · rw [if_pos hℓ, if_pos hℓ, zero_mul, zero_add]
  · rw [if_neg hℓ, if_neg hℓ, zero_mul, add_zero]

end

section

open Ideal NumberField Filter Topology Asymptotics IsDedekindDomain
open scoped ENNReal

namespace FrobeniusDensity
open FrobeniusDensity

variable (K : Type*) [Field K] [NumberField K]
private lemma primeSum_ne_top {s : ℝ} (hs : 1 < s) : primeSum K s ≠ ⊤ :=
  product_primeSum_ne_top (idealSum_ne_top K hs)

private lemma degOneSum_ne_top (S₀ : Finset ℕ) {s : ℝ} (hs : 1 < s) :
    degOneSum K S₀ s ≠ ⊤ := by
  have h1 : degOneSum K S₀ s ≤ primeSum K s := by
    rw [primeSum_eq_degOneSum_add K S₀ s, add_assoc]
    exact self_le_add_right _ _
  exact (h1.trans_lt (primeSum_ne_top K hs).lt_top).ne

private lemma cutSum_ne_top (S₀ : Finset ℕ) {s : ℝ} (hs : 1 < s) : cutSum K S₀ s ≠ ⊤ := by
  have h1 : cutSum K S₀ s ≤ primeSum K s := by
    rw [primeSum_eq_degOneSum_add K S₀ s]
    exact le_add_self.trans (self_le_add_right _ _)
  exact (h1.trans_lt (primeSum_ne_top K hs).lt_top).ne

private lemma tailSum_ne_top {s : ℝ} (hs : 1 < s) : tailSum K s ≠ ⊤ := by
  have h1 : tailSum K s ≤ primeSum K s := by
    rw [primeSum_eq_degOneSum_add K ∅ s]
    exact le_add_self
  exact (h1.trans_lt (primeSum_ne_top K hs).lt_top).ne

private theorem tailConst_ne_top : tailConst ≠ ⊤ := by
  have hsummable : Summable (fun ℓ : ℕ => if ℓ.Prime then (((ℓ : ℝ) ^ 2)⁻¹) else 0) := by
    refine Summable.of_nonneg_of_le (fun ℓ => ?_) (fun ℓ => ?_)
      (Real.summable_nat_pow_inv.mpr one_lt_two)
    · split <;> positivity
    · split
      · exact le_rfl
      · positivity
  have hpt : ∀ ℓ : ℕ, (if ℓ.Prime then ((ℓ : ℝ≥0∞) ^ 2)⁻¹ else 0)
      = ENNReal.ofReal (if ℓ.Prime then (((ℓ : ℝ) ^ 2)⁻¹) else 0) := by
    intro ℓ
    by_cases hℓ : ℓ.Prime
    · have hℓ0 : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ.pos
      rw [if_pos hℓ, if_pos hℓ, ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.ofReal_pow hℓ0.le, ENNReal.ofReal_natCast]
    · rw [if_neg hℓ, if_neg hℓ, ENNReal.ofReal_zero]
  rw [tailConst, tsum_congr hpt,
    ← ENNReal.ofReal_tsum_of_nonneg (fun ℓ => by split <;> positivity) hsummable]
  exact ENNReal.ofReal_ne_top

private theorem absNorm_eq_pow_inertiaDeg_ratBelow (v : HeightOneSpectrum (𝓞 K)) :
    Ideal.absNorm v.asIdeal
      = ratBelow v ^ ((ratPrimeIdeal (ratBelow v)).inertiaDeg' v.asIdeal) :=
  Ideal.absNorm_eq_pow_inertiaDeg' v.asIdeal (ratBelow_prime v)

private theorem sq_ratBelow_le_absNorm (v : HeightOneSpectrum (𝓞 K))
    (hv : ¬ (Ideal.absNorm v.asIdeal).Prime) :
    ratBelow v ^ 2 ≤ Ideal.absNorm v.asIdeal := by
  have : Fact (ratBelow v).Prime := ⟨ratBelow_prime v⟩
  have h1 : 0 < (ratPrimeIdeal (ratBelow v)).inertiaDeg' v.asIdeal :=
    Ideal.inertiaDeg'_pos (ratPrimeIdeal (ratBelow v)) v.asIdeal
  have h2 : (ratPrimeIdeal (ratBelow v)).inertiaDeg' v.asIdeal ≠ 1 := by
    intro h
    rw [absNorm_eq_pow_inertiaDeg_ratBelow K v, h, pow_one] at hv
    exact hv (ratBelow_prime v)
  calc ratBelow v ^ 2
      ≤ ratBelow v ^ ((ratPrimeIdeal (ratBelow v)).inertiaDeg' v.asIdeal) :=
        Nat.pow_le_pow_right (ratBelow_prime v).pos (by omega)
    _ = Ideal.absNorm v.asIdeal := (absNorm_eq_pow_inertiaDeg_ratBelow K v).symm

private def RatBelowFiber (ℓ : ℕ) : Type _ :=
  {v : HeightOneSpectrum (𝓞 K) // ratBelow v = ℓ}

private theorem liesOver_of_ratBelow_eq {v : HeightOneSpectrum (𝓞 K)} {ℓ : ℕ}
    (h : ratBelow v = ℓ) : v.asIdeal.LiesOver (ratPrimeIdeal ℓ) :=
  h ▸ liesOver_ratBelow v

private noncomputable def ratBelowFiberEquiv :
    (Σ ℓ : ℕ, RatBelowFiber K ℓ) ≃ HeightOneSpectrum (𝓞 K) where
  toFun p := p.2.1
  invFun v := ⟨ratBelow v, v, rfl⟩
  left_inv p := by rcases p with ⟨ℓ, v, rfl⟩; rfl
  right_inv v := rfl

private theorem isEmpty_ratBelowFiber {ℓ : ℕ} (hℓ : ¬ ℓ.Prime) :
    IsEmpty (RatBelowFiber K ℓ) :=
  ⟨fun v => hℓ (v.2 ▸ ratBelow_prime v.1)⟩

private scoped instance (ℓ : ℕ) : Finite (RatBelowFiber K ℓ) := by
  by_cases hℓ : ℓ.Prime
  · have : Fact ℓ.Prime := ⟨hℓ⟩
    have hinj : Function.Injective (fun (v : RatBelowFiber K ℓ) =>
        (⟨v.1.asIdeal, v.1.isPrime, liesOver_of_ratBelow_eq K v.2⟩ :
          ((ratPrimeIdeal ℓ).primesOver (𝓞 K) : Set (Ideal (𝓞 K))))) :=
      fun v w h => Subtype.ext (HeightOneSpectrum.ext (congrArg Subtype.val h))
    have hfin : Finite ((ratPrimeIdeal ℓ).primesOver (𝓞 K) : Set (Ideal (𝓞 K))) := by
      rw [← IsDedekindDomain.coe_primesOverFinset (ratPrimeIdeal_ne_bot hℓ) (𝓞 K)]
      exact (IsDedekindDomain.primesOverFinset (ratPrimeIdeal ℓ) (𝓞 K)).finite_toSet.to_subtype
    exact Finite.of_injective _ hinj
  · have := isEmpty_ratBelowFiber K hℓ
    infer_instance

private theorem natCard_ratBelowFiber_le {ℓ : ℕ} (hℓ : ℓ.Prime) :
    Nat.card (RatBelowFiber K ℓ) ≤ Module.finrank ℚ K := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hinj : Function.Injective (fun (v : RatBelowFiber K ℓ) =>
      (⟨v.1.asIdeal, v.1.isPrime, liesOver_of_ratBelow_eq K v.2⟩ :
        ((ratPrimeIdeal ℓ).primesOver (𝓞 K) : Set (Ideal (𝓞 K))))) :=
    fun v w h => Subtype.ext (HeightOneSpectrum.ext (congrArg Subtype.val h))
  refine le_trans (Nat.card_le_card_of_injective _ hinj) ?_
  rw [Nat.card_coe_set_eq, ← IsDedekindDomain.coe_primesOverFinset
    (ratPrimeIdeal_ne_bot hℓ) (𝓞 K), Set.ncard_coe_finset]
  exact Ideal.card_primesOverFinset_le_finrank (S := 𝓞 K) (K := ℚ) (L := K)
    (p := ratPrimeIdeal ℓ) (ratPrimeIdeal_ne_bot hℓ)

private theorem tailSum_le {s : ℝ} (hs : 1 ≤ s) :
    tailSum K s ≤ (Module.finrank ℚ K : ℝ≥0∞) * tailConst := by
  have hpt : ∀ v : HeightOneSpectrum (𝓞 K),
      (if (Ideal.absNorm v.asIdeal).Prime then 0 else normRpow K s v.asIdeal)
        ≤ ((ratBelow v : ℝ≥0∞) ^ 2)⁻¹ := by
    intro v
    by_cases hv : (Ideal.absNorm v.asIdeal).Prime
    · rw [if_pos hv]; exact zero_le
    · rw [if_neg hv]
      calc normRpow K s v.asIdeal
          ≤ normRpow K 1 v.asIdeal :=
            ENNReal.rpow_le_rpow_of_exponent_le (product_one_le_cast_absNorm v.ne_bot)
              (neg_le_neg hs)
        _ = ((Ideal.absNorm v.asIdeal : ℝ≥0∞))⁻¹ := ENNReal.rpow_neg_one _
        _ ≤ ((ratBelow v : ℝ≥0∞) ^ 2)⁻¹ := by
            refine ENNReal.inv_le_inv' ?_
            calc ((ratBelow v : ℝ≥0∞) ^ 2)
                = ((ratBelow v ^ 2 : ℕ) : ℝ≥0∞) := by push_cast; ring
              _ ≤ (Ideal.absNorm v.asIdeal : ℝ≥0∞) :=
                  Nat.cast_le.mpr (sq_ratBelow_le_absNorm K v hv)
  refine le_trans (ENNReal.tsum_le_tsum hpt) ?_
  rw [← Equiv.tsum_eq (ratBelowFiberEquiv K) (fun v => ((ratBelow v : ℝ≥0∞) ^ 2)⁻¹),
    ENNReal.tsum_sigma']
  have hfib : ∀ ℓ : ℕ, ∀ v : RatBelowFiber K ℓ,
      ((ratBelow (ratBelowFiberEquiv K ⟨ℓ, v⟩) : ℝ≥0∞) ^ 2)⁻¹ = ((ℓ : ℝ≥0∞) ^ 2)⁻¹ := by
    intro ℓ v
    have : ratBelow (ratBelowFiberEquiv K ⟨ℓ, v⟩) = ℓ := v.2
    rw [this]
  calc ∑' (ℓ : ℕ) (v : RatBelowFiber K ℓ),
        ((ratBelow (ratBelowFiberEquiv K ⟨ℓ, v⟩) : ℝ≥0∞) ^ 2)⁻¹
      = ∑' ℓ : ℕ, (Nat.card (RatBelowFiber K ℓ) : ℝ≥0∞) * ((ℓ : ℝ≥0∞) ^ 2)⁻¹ := by
        refine tsum_congr fun ℓ => ?_
        rw [tsum_congr (hfib ℓ), ENNReal.tsum_const, ENat.card_eq_coe_natCard]
        norm_cast
    _ ≤ ∑' ℓ : ℕ, (Module.finrank ℚ K : ℝ≥0∞) *
          (if ℓ.Prime then ((ℓ : ℝ≥0∞) ^ 2)⁻¹ else 0) := by
        refine ENNReal.tsum_le_tsum fun ℓ => ?_
        by_cases hℓ : ℓ.Prime
        · rw [if_pos hℓ]
          gcongr
          exact Nat.cast_le.mpr (natCard_ratBelowFiber_le K hℓ)
        · have : Nat.card (RatBelowFiber K ℓ) = 0 :=
            @Nat.card_of_isEmpty _ (isEmpty_ratBelowFiber K hℓ)
          rw [if_neg hℓ, mul_zero, this, Nat.cast_zero, zero_mul]
    _ = (Module.finrank ℚ K : ℝ≥0∞) * tailConst := by
        rw [tailConst, ENNReal.tsum_mul_left]

omit [NumberField K] in
private theorem cutSum_le (S₀ : Finset ℕ) {s : ℝ} (hs : 0 < s) :
    cutSum K S₀ s ≤ ∑ ℓ ∈ S₀, (degOneCount K ℓ : ℝ≥0∞) := by
  have hterm : ∀ ℓ : ℕ, (if ℓ ∈ S₀ then (degOneCount K ℓ : ℝ≥0∞) else 0) * (ℓ : ℝ≥0∞) ^ (-s)
      ≤ (if ℓ ∈ S₀ then (degOneCount K ℓ : ℝ≥0∞) else 0) := by
    intro ℓ
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
    · rw [degOneCount_of_not_prime K Nat.not_prime_zero]
      simp
    · calc (if ℓ ∈ S₀ then (degOneCount K ℓ : ℝ≥0∞) else 0) * (ℓ : ℝ≥0∞) ^ (-s)
          ≤ (if ℓ ∈ S₀ then (degOneCount K ℓ : ℝ≥0∞) else 0) * 1 := by
            gcongr
            exact ENNReal.rpow_le_one_of_one_le_of_neg (by exact_mod_cast hℓ)
              (neg_neg_iff_pos.mpr hs)
        _ = _ := mul_one _
  calc cutSum K S₀ s
      ≤ ∑' ℓ : ℕ, (if ℓ ∈ S₀ then (degOneCount K ℓ : ℝ≥0∞) else 0) :=
        ENNReal.tsum_le_tsum hterm
    _ = ∑ ℓ ∈ S₀, (if ℓ ∈ S₀ then (degOneCount K ℓ : ℝ≥0∞) else 0) :=
        tsum_eq_sum fun _ hℓ => if_neg hℓ
    _ = ∑ ℓ ∈ S₀, (degOneCount K ℓ : ℝ≥0∞) :=
        Finset.sum_congr rfl fun _ hℓ => if_pos hℓ

omit [NumberField K] in
private theorem sum_degOneCount_ne_top (S₀ : Finset ℕ) :
    (∑ ℓ ∈ S₀, (degOneCount K ℓ : ℝ≥0∞)) ≠ ⊤ :=
  (ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.natCast_lt_top _).ne

omit [NumberField K] in
private theorem toReal_term (S₀ : Finset ℕ) (s : ℝ) (ℓ : ℕ) :
    ((if ℓ ∈ S₀ then 0 else (degOneCount K ℓ : ℝ≥0∞)) * (ℓ : ℝ≥0∞) ^ (-s)).toReal
      = (if ℓ ∈ S₀ then 0 else (degOneCount K ℓ : ℝ)) * (ℓ : ℝ) ^ (-s) := by
  rw [ENNReal.toReal_mul, apply_ite ENNReal.toReal, ENNReal.toReal_zero,
    ENNReal.toReal_natCast, ← ENNReal.toReal_rpow, ENNReal.toReal_natCast]

omit [NumberField K] in
private theorem term_ne_top (S₀ : Finset ℕ) {s : ℝ} (hs : 0 < s) (ℓ : ℕ) :
    (if ℓ ∈ S₀ then 0 else (degOneCount K ℓ : ℝ≥0∞)) * (ℓ : ℝ≥0∞) ^ (-s) ≠ ⊤ := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · rw [degOneCount_of_not_prime K Nat.not_prime_zero]
    simp
  · refine ENNReal.mul_ne_top (by split <;> simp) ?_
    exact ((ENNReal.rpow_le_one_of_one_le_of_neg (by exact_mod_cast hℓ)
      (neg_neg_iff_pos.mpr hs)).trans_lt ENNReal.one_lt_top).ne

omit [NumberField K] in
private theorem degOneSum_toReal_eq (S₀ : Finset ℕ) {s : ℝ} (hs : 0 < s) :
    (degOneSum K S₀ s).toReal
      = ∑' ℓ : ℕ, (if ℓ ∈ S₀ then 0 else (degOneCount K ℓ : ℝ)) * (ℓ : ℝ) ^ (-s) := by
  rw [degOneSum, ENNReal.tsum_toReal_eq (term_ne_top K S₀ hs)]
  exact tsum_congr (toReal_term K S₀ s)

private theorem tailSum_toReal_isBigO :
    (fun s : ℝ => (tailSum K s).toReal) =O[𝓝[>] 1] (fun _ => (1 : ℝ)) := by
  rw [isBigO_one_iff]
  refine isBoundedUnder_of_eventually_le
    (a := ((Module.finrank ℚ K : ℝ≥0∞) * tailConst).toReal) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Set.mem_Ioi] at hs
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) tailConst_ne_top) (tailSum_le K hs.le)

omit [NumberField K] in
private theorem cutSum_toReal_isBigO (S₀ : Finset ℕ) :
    (fun s : ℝ => (cutSum K S₀ s).toReal) =O[𝓝[>] 1] (fun _ => (1 : ℝ)) := by
  rw [isBigO_one_iff]
  refine isBoundedUnder_of_eventually_le
    (a := (∑ ℓ ∈ S₀, (degOneCount K ℓ : ℝ≥0∞)).toReal) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Set.mem_Ioi] at hs
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono (sum_degOneCount_ne_top K S₀)
    (cutSum_le K S₀ (lt_trans zero_lt_one hs))

end FrobeniusDensity

open FrobeniusDensity

private theorem FrobeniusDensity.degOneSum_add_log_isBigO (K : Type*) [Field K] [NumberField K] (S₀ : Finset ℕ) :
    (fun s : ℝ => (∑' ℓ : ℕ, (if ℓ ∈ S₀ then 0 else
        (FrobeniusDensity.degOneCount K ℓ : ℝ)) * (ℓ : ℝ) ^ (-s))
      + Real.log (s - 1)) =O[nhdsWithin 1 (Set.Ioi 1)] (fun _ => (1 : ℝ)) := by
  have h1 := primeSum_toReal_add_log_isBigO K
  have h2 := cutSum_toReal_isBigO K S₀
  have h3 := tailSum_toReal_isBigO K
  refine ((h1.sub h2).sub h3).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Set.mem_Ioi] at hs
  have hdecomp := congrArg ENNReal.toReal (primeSum_eq_degOneSum_add K S₀ s)
  rw [ENNReal.toReal_add
      (ENNReal.add_ne_top.mpr ⟨degOneSum_ne_top K S₀ hs, cutSum_ne_top K S₀ hs⟩)
      (tailSum_ne_top K hs),
    ENNReal.toReal_add (degOneSum_ne_top K S₀ hs) (cutSum_ne_top K S₀ hs)] at hdecomp
  show (primeSum K s).toReal + Real.log (s - 1) - (cutSum K S₀ s).toReal
      - (tailSum K s).toReal
    = (∑' ℓ : ℕ, (if ℓ ∈ S₀ then 0 else (degOneCount K ℓ : ℝ)) * (ℓ : ℝ) ^ (-s))
      + Real.log (s - 1)
  rw [← degOneSum_toReal_eq K S₀ (lt_trans zero_lt_one hs), hdecomp]
  ring

end

section

open Ideal NumberField IsDedekindDomain
open scoped ENNReal

open FrobeniusDensity

private theorem FrobeniusDensity.summable_degOne_term (K : Type*) [Field K] [NumberField K] (S₀ : Finset ℕ) {s : ℝ} (hs : 1 < s) :
    Summable (fun ℓ : ℕ => (if ℓ ∈ S₀ then 0 else
      (FrobeniusDensity.degOneCount K ℓ : ℝ)) * (ℓ : ℝ) ^ (-s)) :=
  (ENNReal.summable_toReal (degOneSum_ne_top K S₀ hs)).congr (toReal_term K S₀ s)

end

section

open NumberField

private theorem FrobeniusDensity.degOneAsymptotic (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L] :
    FrobeniusDensity.DegOneAsymptotic L := fun H S₀ =>
  ⟨fun _ hs => FrobeniusDensity.summable_degOne_term
      (FixedPoints.intermediateField H : IntermediateField ℚ L) S₀ hs,
    FrobeniusDensity.degOneSum_add_log_isBigO
      (FixedPoints.intermediateField H : IntermediateField ℚ L) S₀⟩

end

section

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ArithmeticFunction Finset

private theorem ArithmeticFunction.sum_moebius_filter_dvd {n m : ℕ} (hn : n ≠ 0) (hm : m ∣ n) :
    ∑ f ∈ n.divisors, ArithmeticFunction.moebius (n / f) * (if m ∣ f then 1 else 0)
      = if m = n then 1 else 0 := by
  have hre : ∑ f ∈ n.divisors, μ (n / f) * (if m ∣ f then 1 else 0)
      = ∑ f ∈ n.divisors, μ f * (if m ∣ n / f then 1 else 0) := by
    rw [← Nat.sum_div_divisors n (fun f => μ f * (if m ∣ n / f then 1 else 0))]
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [Nat.div_div_self (Nat.mem_divisors.mp hf).1 hn]
  rw [hre]
  have hsum : ∑ f ∈ n.divisors, μ f * (if m ∣ n / f then 1 else 0)
      = ∑ f ∈ (n / m).divisors, μ f := by
    rw [← Nat.divisors_filter_dvd_of_dvd hn (Nat.div_dvd_of_dvd hm), Finset.sum_filter]
    refine Finset.sum_congr rfl fun f hf => ?_
    have hfn : f ∣ n := (Nat.mem_divisors.mp hf).1
    have hiff : m ∣ n / f ↔ f ∣ n / m := by
      rw [Nat.dvd_div_iff_mul_dvd hfn, Nat.dvd_div_iff_mul_dvd hm, mul_comm]
    rw [if_congr hiff rfl rfl]
    split <;> simp
  rw [hsum]
  have hsum2 : ∑ d ∈ (n/m).divisors, μ d = if n/m = 1 then 1 else 0 := by
    have h2 : (μ * ζ : ArithmeticFunction ℤ) (n/m) = (1 : ArithmeticFunction ℤ) (n/m) := by
      rw [moebius_mul_coe_zeta]
    rwa [coe_mul_zeta_apply, one_apply] at h2
  rw [hsum2]
  congr 1
  simp only [eq_iff_iff]
  constructor
  · intro h; have := Nat.eq_mul_of_div_eq_right hm h; omega
  · rintro rfl; exact Nat.div_self (Nat.pos_of_ne_zero hn)

end

section

open Finset

namespace FrobeniusDensity

section Weight

variable {G : Type*} [Group G] [Finite G]

private theorem mem_zpowers_pow_div_iff (σ y : G) {f : ℕ} (hf : f ∣ orderOf σ) (hf0 : f ≠ 0) :
    y ∈ Subgroup.zpowers (σ ^ (orderOf σ / f))
      ↔ y ∈ Subgroup.zpowers σ ∧ orderOf y ∣ f := by
  constructor
  · intro hy
    obtain ⟨i, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr hy)
    refine ⟨?_, ?_⟩
    · rw [← pow_mul]
      exact Subgroup.pow_mem _ (Subgroup.mem_zpowers σ) _
    · rw [orderOf_dvd_iff_pow_eq_one, ← pow_mul, ← pow_mul]
      have h : orderOf σ / f * (i * f) = orderOf σ * i := by
        rw [show i * f = f * i from mul_comm i f, ← mul_assoc, Nat.div_mul_cancel hf]
      rw [h, pow_mul, pow_orderOf_eq_one, one_pow]
  · rintro ⟨hy, hyf⟩
    obtain ⟨j, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr hy)
    have h1 : σ ^ (j * f) = 1 := by
      rw [pow_mul]
      exact orderOf_dvd_iff_pow_eq_one.mp hyf
    have h2 : orderOf σ ∣ j * f := orderOf_dvd_iff_pow_eq_one.mpr h1
    have h3 : orderOf σ / f ∣ j := by
      obtain ⟨c, hc⟩ := h2
      have hfpos : 0 < f := Nat.pos_of_ne_zero hf0
      refine ⟨c, Nat.eq_of_mul_eq_mul_right hfpos ?_⟩
      rw [mul_comm (orderOf σ / f) c, mul_assoc, Nat.div_mul_cancel hf, hc]
      ring
    obtain ⟨c, hc⟩ := h3
    rw [hc, pow_mul]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _

private theorem sum_moebius_mem_zpowers (σ y : G) :
    ∑ f ∈ (orderOf σ).divisors,
        (ArithmeticFunction.moebius (orderOf σ / f)) *
          (if y ∈ Subgroup.zpowers (σ ^ (orderOf σ / f)) then 1 else 0)
      = if y ∈ Subgroup.zpowers σ ∧ orderOf y = orderOf σ then 1 else 0 := by
  classical
  have hn0 : orderOf σ ≠ 0 := (orderOf_pos σ).ne'
  by_cases hy : y ∈ Subgroup.zpowers σ
  · have hdvd : orderOf y ∣ orderOf σ := orderOf_dvd_of_mem_zpowers hy
    have hcong : ∀ f ∈ (orderOf σ).divisors,
        (ArithmeticFunction.moebius (orderOf σ / f)) *
            (if y ∈ Subgroup.zpowers (σ ^ (orderOf σ / f)) then 1 else 0)
          = (ArithmeticFunction.moebius (orderOf σ / f)) *
              (if orderOf y ∣ f then 1 else 0) := by
      intro f hf
      obtain ⟨hfn, -⟩ := Nat.mem_divisors.mp hf
      have hf0 : f ≠ 0 := by
        rintro rfl
        exact hn0 (Nat.eq_zero_of_zero_dvd hfn)
      congr 1
      rw [if_congr (mem_zpowers_pow_div_iff σ y hfn hf0) rfl rfl]
      simp [hy]
    rw [Finset.sum_congr rfl hcong,
      ArithmeticFunction.sum_moebius_filter_dvd hn0 hdvd]
    simp [hy]
  · have hcong : ∀ f ∈ (orderOf σ).divisors,
        (ArithmeticFunction.moebius (orderOf σ / f)) *
            (if y ∈ Subgroup.zpowers (σ ^ (orderOf σ / f)) then 1 else 0) = 0 := by
      intro f hf
      obtain ⟨hfn, -⟩ := Nat.mem_divisors.mp hf
      have hf0 : f ≠ 0 := by
        rintro rfl
        exact hn0 (Nat.eq_zero_of_zero_dvd hfn)
      have h : y ∉ Subgroup.zpowers (σ ^ (orderOf σ / f)) := fun hmem =>
        hy ((mem_zpowers_pow_div_iff σ y hfn hf0).mp hmem).1
      simp [h]
    rw [Finset.sum_congr rfl hcong]
    simp [hy]

private theorem exists_pow_coprime_eq_of_orderOf_eq {σ y : G} (hmem : y ∈ Subgroup.zpowers σ)
    (hord : orderOf y = orderOf σ) :
    ∃ k : ℕ, k.Coprime (orderOf σ) ∧ σ ^ k = y := by
  obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr hmem)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h1 : orderOf σ = 1 := by simpa using hord.symm
    exact ⟨1, Nat.coprime_one_left _, by simp [orderOf_eq_one_iff.mp h1]⟩
  · refine ⟨k, ?_, rfl⟩
    have h1 : orderOf (σ ^ k) = orderOf σ / Nat.gcd (orderOf σ) k := orderOf_pow' σ hk.ne'
    rw [hord] at h1
    have hgcd : Nat.gcd (orderOf σ) k = 1 := by
      by_contra hne
      have hpos : 0 < Nat.gcd (orderOf σ) k :=
        Nat.pos_of_ne_zero fun h0 => (orderOf_pos σ).ne'
          (Nat.eq_zero_of_gcd_eq_zero_left h0)
      have h4 : 1 < Nat.gcd (orderOf σ) k := lt_of_le_of_ne hpos (Ne.symm hne)
      exact absurd h1.symm (Nat.div_lt_self (orderOf_pos σ) h4).ne
    exact Nat.coprime_comm.mp hgcd

private theorem orderOf_pow_orderOf_div (σ : G) {f : ℕ} (hf : f ∣ orderOf σ) (hf0 : f ≠ 0) :
    orderOf (σ ^ (orderOf σ / f)) = f := by
  have hn0 : orderOf σ ≠ 0 := (orderOf_pos σ).ne'
  have hd0 : orderOf σ / f ≠ 0 :=
    Nat.div_ne_zero_iff.mpr ⟨hf0, Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hf⟩
  rw [orderOf_pow' σ hd0, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hf), Nat.div_div_self hf hn0]

omit [Finite G] in
private theorem ncard_conj_mem_eq_card_mul_ncard (H : Subgroup G) (τ : G) :
    {g : G | g⁻¹ * τ * g ∈ H}.ncard
      = Nat.card H * {x : G ⧸ H | τ • x = x}.ncard := by
  have hpre : {g : G | g⁻¹ * τ * g ∈ H}
      = (QuotientGroup.mk : G → G ⧸ H) ⁻¹' {x : G ⧸ H | τ • x = x} := by
    ext g
    simp only [Set.mem_setOf_eq, Set.mem_preimage]
    have hsmul : τ • (QuotientGroup.mk g : G ⧸ H) = QuotientGroup.mk (τ * g) :=
      MulAction.Quotient.smul_coe H τ g
    rw [hsmul, QuotientGroup.eq, show (τ * g)⁻¹ * g = (g⁻¹ * τ * g)⁻¹ by group]
    exact (inv_mem_iff).symm
  rw [← Nat.card_coe_set_eq, hpre,
    Nat.card_congr (QuotientGroup.preimageMkEquivSubgroupProdSet H _), Nat.card_prod,
    Nat.card_coe_set_eq]

open scoped Classical in
private theorem ncard_eq_sum_indicator {α : Type*} [Fintype α] (p : α → Prop) :
    ({a : α | p a}.ncard : ℤ) = ∑ a : α, (if p a then 1 else 0) := by
  rw [Finset.sum_boole]
  norm_cast
  rw [← Set.ncard_coe_finset (Finset.univ.filter p)]
  congr 1
  ext a
  simp

end Weight

end FrobeniusDensity

open scoped Classical in
private theorem FrobeniusDensity.weight_eq {G : Type*} [Group G] [Finite G] (σ τ : G) :
    ∑ f ∈ (orderOf σ).divisors,
        (ArithmeticFunction.moebius (orderOf σ / f)) *
          ((f : ℤ) * ({x : G ⧸ Subgroup.zpowers (σ ^ (orderOf σ / f)) | τ • x = x}.ncard : ℤ))
      = ({g : G | ∃ k : ℕ, k.Coprime (orderOf σ) ∧ g * σ ^ k * g⁻¹ = τ}.ncard : ℤ) := by
  open FrobeniusDensity in
  have hfin : Fintype G := Fintype.ofFinite G
  have hn0 : orderOf σ ≠ 0 := (orderOf_pos σ).ne'
  have hstep1 : ∀ f ∈ (orderOf σ).divisors,
      (f : ℤ) * ({x : G ⧸ Subgroup.zpowers (σ ^ (orderOf σ / f)) | τ • x = x}.ncard : ℤ)
        = ({g : G | g⁻¹ * τ * g ∈ Subgroup.zpowers (σ ^ (orderOf σ / f))}.ncard : ℤ) := by
    intro f hf
    obtain ⟨hfn, -⟩ := Nat.mem_divisors.mp hf
    have hf0 : f ≠ 0 := by
      rintro rfl
      exact hn0 (Nat.eq_zero_of_zero_dvd hfn)
    have hcard : Nat.card (Subgroup.zpowers (σ ^ (orderOf σ / f))) = f := by
      rw [Nat.card_eq_fintype_card, Fintype.card_zpowers]
      exact orderOf_pow_orderOf_div σ hfn hf0
    rw [ncard_conj_mem_eq_card_mul_ncard, hcard]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun f hf => by rw [hstep1 f hf]]
  have hstep2 : ∀ f ∈ (orderOf σ).divisors,
      (ArithmeticFunction.moebius (orderOf σ / f)) *
          ({g : G | g⁻¹ * τ * g ∈ Subgroup.zpowers (σ ^ (orderOf σ / f))}.ncard : ℤ)
        = ∑ g : G, (ArithmeticFunction.moebius (orderOf σ / f)) *
            (if g⁻¹ * τ * g ∈ Subgroup.zpowers (σ ^ (orderOf σ / f)) then 1 else 0) := by
    intro f _
    rw [ncard_eq_sum_indicator, Finset.mul_sum]
  rw [Finset.sum_congr rfl hstep2, Finset.sum_comm]
  have hstep3 : ∀ g : G,
      ∑ f ∈ (orderOf σ).divisors, (ArithmeticFunction.moebius (orderOf σ / f)) *
          (if g⁻¹ * τ * g ∈ Subgroup.zpowers (σ ^ (orderOf σ / f)) then 1 else 0)
        = if ∃ k : ℕ, k.Coprime (orderOf σ) ∧ g * σ ^ k * g⁻¹ = τ then 1 else 0 := by
    intro g
    rw [sum_moebius_mem_zpowers σ (g⁻¹ * τ * g)]
    congr 1
    simp only [eq_iff_iff]
    constructor
    · rintro ⟨hmem, hord⟩
      obtain ⟨k, hk, hkeq⟩ := exists_pow_coprime_eq_of_orderOf_eq hmem hord
      exact ⟨k, hk, by rw [hkeq]; group⟩
    · rintro ⟨k, hk, hkeq⟩
      have hyk : g⁻¹ * τ * g = σ ^ k := by rw [← hkeq]; group
      refine ⟨hyk ▸ Subgroup.pow_mem _ (Subgroup.mem_zpowers σ) _, ?_⟩
      rw [hyk]
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp only [Nat.coprime_zero_left] at hk
        simp [hk]
      · rw [orderOf_pow' σ hk0.ne', Nat.Coprime.gcd_eq_one (Nat.coprime_comm.mp hk),
          Nat.div_one]
  rw [Finset.sum_congr rfl fun g _ => hstep3 g, ← ncard_eq_sum_indicator]

end

section

open Finset

open scoped Classical in
private theorem FrobeniusDensity.sum_moebius_mul_pos {G : Type*} [Group G] [Finite G] (σ : G) :
    0 < ∑ f ∈ (orderOf σ).divisors,
      (ArithmeticFunction.moebius (orderOf σ / f)) * (f : ℤ) := by
  open FrobeniusDensity in
  have hfin : Fintype G := Fintype.ofFinite G
  have hn0 : orderOf σ ≠ 0 := (orderOf_pos σ).ne'
  have hcard : ∀ f ∈ (orderOf σ).divisors,
      (f : ℤ) = ∑ y : G, (if y ∈ Subgroup.zpowers (σ ^ (orderOf σ / f)) then 1 else 0) := by
    intro f hf
    obtain ⟨hfn, -⟩ := Nat.mem_divisors.mp hf
    have hf0 : f ≠ 0 := by
      rintro rfl
      exact hn0 (Nat.eq_zero_of_zero_dvd hfn)
    rw [← ncard_eq_sum_indicator]
    norm_cast
    have h1 : {y : G | y ∈ Subgroup.zpowers (σ ^ (orderOf σ / f))}.ncard
        = Nat.card (Subgroup.zpowers (σ ^ (orderOf σ / f))) := by
      rw [← Nat.card_coe_set_eq]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun y => Iff.rfl)
    rw [h1, Nat.card_eq_fintype_card, Fintype.card_zpowers]
    exact (orderOf_pow_orderOf_div σ hfn hf0).symm
  calc (0 : ℤ) < if (σ : G) ∈ Subgroup.zpowers σ ∧ orderOf σ = orderOf σ then 1 else 0 := by
        simp [Subgroup.mem_zpowers]
    _ ≤ ∑ y : G, (if y ∈ Subgroup.zpowers σ ∧ orderOf y = orderOf σ then 1 else 0) := by
        refine Finset.single_le_sum (f := fun y : G =>
          (if y ∈ Subgroup.zpowers σ ∧ orderOf y = orderOf σ then (1:ℤ) else 0))
          (fun y _ => by positivity) (Finset.mem_univ σ)
    _ = ∑ y : G, ∑ f ∈ (orderOf σ).divisors, (ArithmeticFunction.moebius (orderOf σ / f)) *
          (if y ∈ Subgroup.zpowers (σ ^ (orderOf σ / f)) then 1 else 0) :=
        Finset.sum_congr rfl fun y _ => (sum_moebius_mem_zpowers σ y).symm
    _ = ∑ f ∈ (orderOf σ).divisors, ∑ y : G, (ArithmeticFunction.moebius (orderOf σ / f)) *
          (if y ∈ Subgroup.zpowers (σ ^ (orderOf σ / f)) then 1 else 0) := Finset.sum_comm
    _ = ∑ f ∈ (orderOf σ).divisors, (ArithmeticFunction.moebius (orderOf σ / f)) * (f : ℤ) := by
        refine Finset.sum_congr rfl fun f hf => ?_
        rw [hcard f hf, Finset.mul_sum]

end

section

private theorem FrobeniusDensity.ncard_conj_gen_ne_zero_iff {G : Type*} [Group G] [Finite G] (σ τ : G) :
    {g : G | ∃ k : ℕ, k.Coprime (orderOf σ) ∧ g * σ ^ k * g⁻¹ = τ}.ncard ≠ 0
      ↔ ∃ k : ℕ, k.Coprime (orderOf σ) ∧ IsConj (σ ^ k) τ := by
  constructor
  · intro hne
    obtain ⟨g, k, hk, hgk⟩ := Set.nonempty_of_ncard_ne_zero hne
    exact ⟨k, hk, isConj_iff.mpr ⟨g, hgk⟩⟩
  · rintro ⟨k, hk, hconj⟩
    obtain ⟨g, hg⟩ := isConj_iff.mp hconj
    exact Set.ncard_ne_zero_of_mem (a := g) ⟨k, hk, hg⟩ (Set.toFinite _)

end

section

open NumberField Ideal
open scoped Pointwise
local instance (priority := 1001) integralAction {L : Type*} [Field L] [NumberField L]
    {G : Type*} [Group G] [MulSemiringAction G L] : MulSemiringAction G (𝓞 L) :=
  NumberField.RingOfIntegers.instMulSemiringAction L
noncomputable section
local instance residueFieldAt {R : Type*} [CommRing R]
    (I : Ideal R) [I.IsMaximal] : Field (R ⧸ I) := Ideal.Quotient.field I

section OrderBound

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  {G : Type*} [Group G] [MulSemiringAction G S] [SMulCommClass G R S]

open Polynomial in
private theorem card_le_of_forall_pow_eq {K : Type*} [CommRing K] [IsDomain K] [Finite K]
    {n : ℕ} (hn : 1 < n) (h : ∀ x : K, x ^ n = x) : Nat.card K ≤ n := by
  cases nonempty_fintype K
  have hdeg : (X ^ n - X : K[X]).natDegree = n := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X, natDegree_X_pow]; exact hn),
      natDegree_X_pow]
  have hne : (X ^ n - X : K[X]) ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← hdeg]
  refine card_le_degree_of_subset_roots fun x _ ↦ ?_
  rw [mem_roots hne]
  simp [Polynomial.IsRoot, h x]

private theorem IsArithFrobAt.mk_pow_smul' {σ : G} {Q : Ideal S} (h : IsArithFrobAt R σ Q)
    (m : ℕ) (x : S) :
    Ideal.Quotient.mk Q (σ ^ m • x) =
      Ideal.Quotient.mk Q x ^ Nat.card (R ⧸ Q.under R) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : Ideal.Quotient.mk Q (σ • (σ ^ m • x)) =
        Ideal.Quotient.mk Q (σ ^ m • x) ^ Nat.card (R ⧸ Q.under R) := by
      rw [← map_pow, Ideal.Quotient.eq]
      exact h (σ ^ m • x)
    rw [pow_succ' σ m, mul_smul, h1, ih, ← pow_mul, pow_succ]

private theorem IsArithFrobAt.card_quotient_le_pow' {σ : G} {Q : Ideal S} [Q.IsPrime]
    [Finite (S ⧸ Q)] (h : IsArithFrobAt R σ Q) {m : ℕ} (hm : m ≠ 0) (hσ : σ ^ m = 1) :
    Nat.card (S ⧸ Q) ≤ Nat.card (R ⧸ Q.under R) ^ m := by
  have hq : 1 < Nat.card (R ⧸ Q.under R) := by
    have h1 : Finite (R ⧸ Q.under R) := h.finite_quotient
    have h2 : (Q.under R).IsPrime := Ideal.IsPrime.comap _
    have h3 : Nontrivial (R ⧸ Q.under R) := Ideal.Quotient.nontrivial_iff.mpr h2.ne_top
    exact Finite.one_lt_card
  refine card_le_of_forall_pow_eq (Nat.one_lt_pow hm hq) fun y ↦ ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← IsArithFrobAt.mk_pow_smul' h m x, hσ, one_smul]

end OrderBound

namespace FrobeniusDensity
open FrobeniusDensity

private theorem isSeparable_residue' {L : Type*} [Field L] [NumberField L] {ℓ : ℕ}
    (hℓ : ℓ.Prime) (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver (ratPrimeIdeal ℓ)] :
    Algebra.IsSeparable (ℤ ⧸ ratPrimeIdeal ℓ) ((𝓞 L) ⧸ Q) := by
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  have hQbot : Q ≠ ⊥ := ne_bot_of_liesOver_ratPrimeIdeal hℓ
  haveI : Finite ((𝓞 L) ⧸ Q) := finite_quotient_of_ne_bot hQbot
  haveI : Finite (ℤ ⧸ ratPrimeIdeal ℓ) :=
    Ring.HasFiniteQuotients.finiteQuotient (ratPrimeIdeal_ne_bot hℓ)
  haveI : Q.IsMaximal := Ideal.IsPrime.isMaximal ‹_› hQbot
  haveI : (ratPrimeIdeal ℓ).IsMaximal :=
    ((Ideal.span_singleton_prime (by exact_mod_cast hℓ.ne_zero)).mpr
      (Int.prime_iff_natAbs_prime.mpr (by simpa using hℓ))).isMaximal (ratPrimeIdeal_ne_bot hℓ)
  exact Algebra.IsAlgebraic.isSeparable_of_perfectField

end FrobeniusDensity

open FrobeniusDensity

private theorem FrobeniusDensity.stabilizer_eq_zpowers_arithFrobAt
    {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]
    {ℓ : ℕ} (hℓ : ℓ.Prime) (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Q.LiesOver (FrobeniusDensity.ratPrimeIdeal ℓ)] (hinertia : Q.inertia (L ≃ₐ[ℚ] L) = ⊥) :
    haveI : Finite ((𝓞 L) ⧸ Q) :=
      FrobeniusDensity.finite_quotient_of_ne_bot
        (FrobeniusDensity.ne_bot_of_liesOver_ratPrimeIdeal hℓ)
    MulAction.stabilizer (L ≃ₐ[ℚ] L) Q
      = Subgroup.zpowers (arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q) := by
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  have hQbot : Q ≠ ⊥ := ne_bot_of_liesOver_ratPrimeIdeal hℓ
  haveI : Finite ((𝓞 L) ⧸ Q) := finite_quotient_of_ne_bot hQbot
  haveI : Q.IsMaximal := Ideal.IsPrime.isMaximal ‹_› hQbot
  haveI : (ratPrimeIdeal ℓ).IsMaximal :=
    ((Ideal.span_singleton_prime (by exact_mod_cast hℓ.ne_zero)).mpr
      (Int.prime_iff_natAbs_prime.mpr (by simpa using hℓ))).isMaximal (ratPrimeIdeal_ne_bot hℓ)
  haveI : Finite (ℤ ⧸ ratPrimeIdeal ℓ) :=
    Ring.HasFiniteQuotients.finiteQuotient (ratPrimeIdeal_ne_bot hℓ)
  haveI := isSeparable_residue' (L := L) hℓ Q
  have hfrob : IsArithFrobAt ℤ (arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q) Q :=
    IsArithFrobAt.arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
  have hle : Subgroup.zpowers (arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q)
      ≤ MulAction.stabilizer (L ≃ₐ[ℚ] L) Q :=
    Subgroup.zpowers_le.mpr hfrob.mem_stabilizer
  have hcard : Nat.card (MulAction.stabilizer (L ≃ₐ[ℚ] L) Q)
      = Module.finrank (ℤ ⧸ ratPrimeIdeal ℓ) ((𝓞 L) ⧸ Q) := by
    rw [Ideal.card_stabilizer_eq_card_inertia_mul_finrank (ratPrimeIdeal ℓ) Q, hinertia]
    simp [Ideal.inertiaDeg_eq_of_isMaximal (ratPrimeIdeal ℓ) Q]
  have hord : Module.finrank (ℤ ⧸ ratPrimeIdeal ℓ) ((𝓞 L) ⧸ Q)
      ≤ orderOf (arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q) := by
    have hbound := IsArithFrobAt.card_quotient_le_pow' hfrob
      (orderOf_pos (arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q)).ne' (pow_orderOf_eq_one _)
    rw [card_quotient_under_int (ℓ := ℓ) Q, Module.natCard_eq_pow_finrank
      (K := ℤ ⧸ ratPrimeIdeal ℓ) (V := (𝓞 L) ⧸ Q), card_quotient_ratPrimeIdeal] at hbound
    exact (Nat.pow_le_pow_iff_right hℓ.one_lt).mp hbound
  refine (Subgroup.eq_of_le_of_card_ge hle ?_).symm
  rw [hcard, Nat.card_eq_fintype_card, Fintype.card_zpowers]
  exact hord

namespace FrobeniusDensity
open FrobeniusDensity

variable {L : Type*} [Field L] [NumberField L]

private theorem inertia_smul_eq_bot {Q : Ideal (𝓞 L)}
    (hQ : Q.inertia (L ≃ₐ[ℚ] L) = ⊥) (g : L ≃ₐ[ℚ] L) :
    (g • Q).inertia (L ≃ₐ[ℚ] L) = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall] at hQ ⊢
  intro σ hσ
  have h : g⁻¹ * σ * g ∈ Q.inertia (L ≃ₐ[ℚ] L) := by
    intro x
    have hx := hσ (g • x)
    rw [Submodule.mem_toAddSubgroup, Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub] at hx
    simpa [Submodule.mem_toAddSubgroup, mul_smul] using hx
  have h1 := hQ _ h
  rw [show σ = g * (g⁻¹ * σ * g) * g⁻¹ by group, h1]
  group

variable {H : Subgroup (L ≃ₐ[ℚ] L)} {E : IntermediateField ℚ L} [IsGaloisGroup H E L]

private theorem under_smul_of_mem {σ : L ≃ₐ[ℚ] L} (hσ : σ ∈ H) (Q : Ideal (𝓞 L)) :
    (σ • Q).under (𝓞 E) = Q.under (𝓞 E) := by
  rw [show σ • Q = (⟨σ, hσ⟩ : H) • Q from rfl]
  exact Ideal.under_smul (𝓞 E) Q (⟨σ, hσ⟩ : H)

scoped instance : SMulCommClass H (𝓞 E) (𝓞 L) := IsGaloisGroup.commutes

private theorem isArithFrobAt_coe_of_card_eq {Q : Ideal (𝓞 L)} {τ : H}
    (h : IsArithFrobAt (𝓞 E) τ Q)
    (hcard : Nat.card ((𝓞 E) ⧸ Q.under (𝓞 E)) = Nat.card (ℤ ⧸ Q.under ℤ)) :
    IsArithFrobAt ℤ (τ : L ≃ₐ[ℚ] L) Q := by
  intro x
  have hx := h x
  rw [hcard] at hx
  exact hx

private theorem exists_isArithFrobAt_mem {Q : Ideal (𝓞 L)} [Q.IsPrime] (hQ : Q ≠ ⊥)
    (hcard : Nat.card ((𝓞 E) ⧸ Q.under (𝓞 E)) = Nat.card (ℤ ⧸ Q.under ℤ)) :
    ∃ σ : L ≃ₐ[ℚ] L, σ ∈ H ∧ IsArithFrobAt ℤ σ Q := by
  have : Finite ((𝓞 L) ⧸ Q) := finite_quotient_of_ne_bot hQ
  obtain ⟨τ, hτ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 E) H Q
  exact ⟨(τ : L ≃ₐ[ℚ] L), τ.2, isArithFrobAt_coe_of_card_eq hτ hcard⟩

private theorem mem_of_isArithFrobAt_of_card_eq {Q : Ideal (𝓞 L)} [Q.IsPrime] (hQ : Q ≠ ⊥)
    {σ : L ≃ₐ[ℚ] L} (hσ : IsArithFrobAt ℤ σ Q)
    (hcard : Nat.card ((𝓞 E) ⧸ Q.under (𝓞 E)) = Nat.card (ℤ ⧸ Q.under ℤ))
    (hinertia : Q.inertia (L ≃ₐ[ℚ] L) ≤ H) :
    σ ∈ H := by
  obtain ⟨τ, hτH, hτ⟩ := exists_isArithFrobAt_mem (H := H) (E := E) hQ hcard
  have hmem : σ * τ⁻¹ ∈ Q.inertia (L ≃ₐ[ℚ] L) := hσ.mul_inv_mem_inertia hτ
  simpa using mul_mem (hinertia hmem) hτH

variable {ℓ : ℕ} [IsGalois ℚ L]

private theorem le_card_quotient_under (hℓ : ℓ.Prime) (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Q.LiesOver (ratPrimeIdeal ℓ)] :
    ℓ ≤ Nat.card ((𝓞 E) ⧸ Q.under (𝓞 E)) := by
  haveI h𝔮 : (Q.under (𝓞 E)).LiesOver (ratPrimeIdeal ℓ) := Ideal.LiesOver.tower_bot Q _ _
  have h𝔮bot : Q.under (𝓞 E) ≠ ⊥ :=
    Ideal.ne_bot_of_liesOver_of_ne_bot (ratPrimeIdeal_ne_bot hℓ) _
  have : Finite ((𝓞 E) ⧸ Q.under (𝓞 E)) := finite_quotient_of_ne_bot h𝔮bot
  calc ℓ = Nat.card (ℤ ⧸ (Q.under (𝓞 E)).under ℤ) :=
        (card_quotient_under_int (ℓ := ℓ) (Q.under (𝓞 E))).symm
    _ ≤ Nat.card ((𝓞 E) ⧸ Q.under (𝓞 E)) :=
        Nat.card_le_card_of_injective _ (FaithfulSMul.algebraMap_injective _ _)

private theorem exists_isArithFrobAt' {Q : Ideal (𝓞 L)} [Q.IsPrime] (hQ : Q ≠ ⊥) :
    ∃ σ : L ≃ₐ[ℚ] L, IsArithFrobAt ℤ σ Q :=
  have : Finite (𝓞 L ⧸ Q) := finite_quotient_of_ne_bot hQ
  IsArithFrobAt.exists_of_isInvariant ℤ (L ≃ₐ[ℚ] L) Q

private theorem card_under_eq_of_stabilizer_le (hℓ : ℓ.Prime) (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Q.LiesOver (ratPrimeIdeal ℓ)]
    (hstab : MulAction.stabilizer (L ≃ₐ[ℚ] L) Q ≤ H) :
    Nat.card ((𝓞 E) ⧸ Q.under (𝓞 E)) = ℓ := by
  refine le_antisymm ?_ (le_card_quotient_under hℓ Q)
  have hQbot : Q ≠ ⊥ := ne_bot_of_liesOver_ratPrimeIdeal hℓ
  obtain ⟨σ, hσ⟩ := exists_isArithFrobAt' (L := L) hQbot
  have hσH : σ ∈ H := hstab hσ.mem_stabilizer
  haveI h𝔮 : (Q.under (𝓞 E)).LiesOver (ratPrimeIdeal ℓ) := Ideal.LiesOver.tower_bot Q _ _
  have h𝔮bot : Q.under (𝓞 E) ≠ ⊥ :=
    Ideal.ne_bot_of_liesOver_of_ne_bot (ratPrimeIdeal_ne_bot hℓ) _
  have : Finite ((𝓞 E) ⧸ Q.under (𝓞 E)) := finite_quotient_of_ne_bot h𝔮bot
  have hpow : ∀ y : (𝓞 E) ⧸ Q.under (𝓞 E), y ^ ℓ = y := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_pow, eq_comm, Ideal.Quotient.eq, Ideal.mem_comap]
    have hfix : (MulSemiringAction.toAlgHom ℤ (𝓞 L) σ) (algebraMap (𝓞 E) (𝓞 L) x)
        = algebraMap (𝓞 E) (𝓞 L) x := smul_algebraMap (⟨σ, hσH⟩ : H) x
    have hcong := hσ (algebraMap (𝓞 E) (𝓞 L) x)
    rw [card_quotient_under_int (ℓ := ℓ) Q, hfix] at hcong
    simpa using hcong
  exact card_le_of_forall_pow_eq hℓ.one_lt hpow

private theorem stabilizer_le_of_card_under_eq (hℓ : ℓ.Prime) (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Q.LiesOver (ratPrimeIdeal ℓ)] (hinertia : Q.inertia (L ≃ₐ[ℚ] L) = ⊥)
    (hdeg : Nat.card ((𝓞 E) ⧸ Q.under (𝓞 E)) = ℓ) :
    MulAction.stabilizer (L ≃ₐ[ℚ] L) Q ≤ H := by
  have hQbot : Q ≠ ⊥ := ne_bot_of_liesOver_ratPrimeIdeal hℓ
  haveI : Finite ((𝓞 L) ⧸ Q) := finite_quotient_of_ne_bot hQbot
  rw [stabilizer_eq_zpowers_arithFrobAt hℓ Q hinertia, Subgroup.zpowers_le]
  refine mem_of_isArithFrobAt_of_card_eq (E := E) hQbot
    (IsArithFrobAt.arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q) ?_ (hinertia ▸ bot_le)
  rw [hdeg, card_quotient_under_int (ℓ := ℓ) Q]

variable (E) in
private def restrictPrime (Q₀ : Ideal (𝓞 L)) (x : (L ≃ₐ[ℚ] L) ⧸ H) : Ideal (𝓞 E) :=
  Quotient.liftOn' x (fun g ↦ (g⁻¹ • Q₀).under (𝓞 E)) fun g₁ g₂ hg ↦ by
    have h : g₁⁻¹ * g₂ ∈ H := QuotientGroup.leftRel_apply.mp hg
    show (g₁⁻¹ • Q₀).under (𝓞 E) = (g₂⁻¹ • Q₀).under (𝓞 E)
    rw [show g₂⁻¹ = (g₁⁻¹ * g₂)⁻¹ * g₁⁻¹ by group, mul_smul]
    exact (under_smul_of_mem (inv_mem h) _).symm

private theorem restrictPrime_mk (Q₀ : Ideal (𝓞 L)) (g : L ≃ₐ[ℚ] L) :
    restrictPrime E Q₀ (g : (L ≃ₐ[ℚ] L) ⧸ H) = (g⁻¹ • Q₀).under (𝓞 E) := rfl

private theorem mem_stabilizer_inv_smul_iff (Q₀ : Ideal (𝓞 L)) (g σ : L ≃ₐ[ℚ] L) :
    σ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) (g⁻¹ • Q₀)
      ↔ g * σ * g⁻¹ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) Q₀ := by
  rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj, Subgroup.mem_map_equiv,
    MulAut.conj_symm_apply]
  group

private theorem forall_smul_eq_iff_stabilizer_le (Q₀ : Ideal (𝓞 L)) (g : L ≃ₐ[ℚ] L) :
    (∀ d ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) Q₀, d • (g : (L ≃ₐ[ℚ] L) ⧸ H) = g)
      ↔ MulAction.stabilizer (L ≃ₐ[ℚ] L) (g⁻¹ • Q₀) ≤ H := by
  constructor
  · intro hfix σ hσ
    have hd : g * σ * g⁻¹ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) Q₀ :=
      (mem_stabilizer_inv_smul_iff Q₀ g σ).mp hσ
    have h1 := hfix _ hd
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq,
      show (g * σ * g⁻¹ * g)⁻¹ * g = σ⁻¹ by group] at h1
    simpa using h1
  · intro hle d hd
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq,
      show (d * g)⁻¹ * g = g⁻¹ * d⁻¹ * g by group]
    refine hle ((mem_stabilizer_inv_smul_iff Q₀ g _).mpr ?_)
    rw [show g * (g⁻¹ * d⁻¹ * g) * g⁻¹ = d⁻¹ by group]
    exact inv_mem hd

private theorem exists_mem_smul_eq_of_under_eq (Q Q' : Ideal (𝓞 L)) [Q.IsPrime] [Q'.IsPrime]
    (h : Q.under (𝓞 E) = Q'.under (𝓞 E)) :
    ∃ σ ∈ H, σ • Q = Q' := by
  haveI : Q'.LiesOver (Q.under (𝓞 E)) := ⟨h⟩
  obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (Q.under (𝓞 E)) Q Q' H
  exact ⟨(τ : L ≃ₐ[ℚ] L), τ.2, hτ⟩

end FrobeniusDensity

open FrobeniusDensity

private theorem FrobeniusDensity.ncard_degreeOne_primesOver_under
    {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]
    {H : Subgroup (L ≃ₐ[ℚ] L)} {E : IntermediateField ℚ L} [IsGaloisGroup H E L]
    {ℓ : ℕ} (hℓ : ℓ.Prime) (Q₀ : Ideal (𝓞 L)) [Q₀.IsPrime]
    [Q₀.LiesOver (FrobeniusDensity.ratPrimeIdeal ℓ)] (hinertia : Q₀.inertia (L ≃ₐ[ℚ] L) = ⊥) :
    {𝔮 ∈ (FrobeniusDensity.ratPrimeIdeal ℓ).primesOver (𝓞 E) |
      Nat.card ((𝓞 E) ⧸ 𝔮) = ℓ}.ncard
      = {x : (L ≃ₐ[ℚ] L) ⧸ H |
          ∀ d ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) Q₀, d • x = x}.ncard := by
  set S : Set ((L ≃ₐ[ℚ] L) ⧸ H) :=
    {x | ∀ d ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) Q₀, d • x = x} with hS
  set T : Set (Ideal (𝓞 E)) :=
    {𝔮 ∈ (ratPrimeIdeal ℓ).primesOver (𝓞 E) | Nat.card ((𝓞 E) ⧸ 𝔮) = ℓ} with hT
  have hinj : Set.InjOn (restrictPrime E Q₀) S := by
    intro x hx y hy hxy
    obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective y
    rw [restrictPrime_mk, restrictPrime_mk] at hxy
    obtain ⟨τ, hτH, hτ⟩ := exists_mem_smul_eq_of_under_eq (H := H) (g₁⁻¹ • Q₀) (g₂⁻¹ • Q₀) hxy
    have hd : g₂ * τ * g₁⁻¹ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) Q₀ := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hτ, smul_inv_smul]
    have hfix := hx _ hd
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq] at hfix
    have h2 : τ⁻¹ * g₂⁻¹ * g₁ ∈ H := by
      rw [show τ⁻¹ * g₂⁻¹ * g₁ = (g₂ * τ * g₁⁻¹ * g₁)⁻¹ * g₁ by group]
      exact hfix
    have h3 : g₂⁻¹ * g₁ ∈ H := by
      rw [show g₂⁻¹ * g₁ = τ * (τ⁻¹ * g₂⁻¹ * g₁) by group]
      exact mul_mem hτH h2
    rw [QuotientGroup.eq, show g₁⁻¹ * g₂ = (g₂⁻¹ * g₁)⁻¹ by group]
    exact inv_mem h3
  have himage : restrictPrime E Q₀ '' S = T := by
    ext 𝔮
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      replace hx : MulAction.stabilizer (L ≃ₐ[ℚ] L) (g⁻¹ • Q₀) ≤ H :=
        (forall_smul_eq_iff_stabilizer_le Q₀ g).mp hx
      rw [restrictPrime_mk]
      refine ⟨⟨inferInstance, Ideal.LiesOver.tower_bot (g⁻¹ • Q₀) _ _⟩, ?_⟩
      exact card_under_eq_of_stabilizer_le hℓ (g⁻¹ • Q₀) hx
    · rintro ⟨⟨h𝔮p, h𝔮l⟩, h𝔮deg⟩
      haveI := h𝔮p
      haveI := h𝔮l
      obtain ⟨⟨Q, hQp, hQl⟩⟩ := Ideal.nonempty_primesOver (S := 𝓞 L) 𝔮
      haveI := hQp
      haveI := hQl
      haveI : Q.LiesOver (ratPrimeIdeal ℓ) := Ideal.LiesOver.trans Q 𝔮 _
      obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup
        (ratPrimeIdeal ℓ) Q₀ Q (L ≃ₐ[ℚ] L)
      refine ⟨((g⁻¹ : L ≃ₐ[ℚ] L) : (L ≃ₐ[ℚ] L) ⧸ H), ?_, ?_⟩
      · refine (forall_smul_eq_iff_stabilizer_le Q₀ g⁻¹).mpr ?_
        rw [inv_inv, hg]
        refine stabilizer_le_of_card_under_eq (E := E) hℓ Q
          (hg ▸ inertia_smul_eq_bot hinertia g) ?_
        rw [← Q.over_def 𝔮]
        exact h𝔮deg
      · rw [restrictPrime_mk, inv_inv, hg]
        exact (Q.over_def 𝔮).symm
  rw [← himage]
  exact hinj.ncard_image

end

private theorem forall_mem_zpowers_smul_eq_iff {G α : Type*} [Group G] [MulAction G α]
    (σ : G) (x : α) :
    (∀ d ∈ Subgroup.zpowers σ, d • x = x) ↔ σ • x = x := by
  constructor
  · exact fun h ↦ h σ (Subgroup.mem_zpowers σ)
  · intro h d hd
    have : Subgroup.zpowers σ ≤ MulAction.stabilizer G x := Subgroup.zpowers_le.mpr h
    exact this hd

private theorem FrobeniusDensity.ncard_degreeOne_primesOver_eq_ncard_frobFixed
    {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]
    {H : Subgroup (L ≃ₐ[ℚ] L)} {E : IntermediateField ℚ L} [IsGaloisGroup H E L]
    {ℓ : ℕ} (hℓ : ℓ.Prime) (Q₀ : Ideal (𝓞 L)) [Q₀.IsPrime]
    [Q₀.LiesOver (FrobeniusDensity.ratPrimeIdeal ℓ)] (hinertia : Q₀.inertia (L ≃ₐ[ℚ] L) = ⊥) :
    haveI : Finite ((𝓞 L) ⧸ Q₀) :=
      FrobeniusDensity.finite_quotient_of_ne_bot
        (FrobeniusDensity.ne_bot_of_liesOver_ratPrimeIdeal hℓ)
    {𝔮 ∈ (FrobeniusDensity.ratPrimeIdeal ℓ).primesOver (𝓞 E) |
      Nat.card ((𝓞 E) ⧸ 𝔮) = ℓ}.ncard
      = {x : (L ≃ₐ[ℚ] L) ⧸ H | arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q₀ • x = x}.ncard := by
  haveI : Finite ((𝓞 L) ⧸ Q₀) :=
    FrobeniusDensity.finite_quotient_of_ne_bot
      (FrobeniusDensity.ne_bot_of_liesOver_ratPrimeIdeal hℓ)
  rw [FrobeniusDensity.ncard_degreeOne_primesOver_under (H := H) (E := E) hℓ Q₀ hinertia]
  congr 1
  ext x
  rw [Set.mem_setOf_eq, Set.mem_setOf_eq,
    FrobeniusDensity.stabilizer_eq_zpowers_arithFrobAt hℓ Q₀ hinertia,
    forall_mem_zpowers_smul_eq_iff]

end

section

open Filter Topology Asymptotics NumberField Ideal

namespace FrobeniusDensity
open FrobeniusDensity

private theorem tendsto_log_sub_one :
    Tendsto (fun s : ℝ => Real.log (s - 1)) (𝓝[>] 1) atBot := by
  refine Real.tendsto_log_nhdsGT_zero.comp ?_
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · exact ((continuous_sub_right (1:ℝ)).tendsto' 1 0 (by norm_num)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    simpa [Set.mem_Ioi, sub_pos] using hs

private theorem not_isBigO_one_of_tendsto_atBot {f : ℝ → ℝ}
    (hf : Tendsto f (𝓝[>] (1:ℝ)) atBot) :
    ¬ (f =O[𝓝[>] (1:ℝ)] (fun _ => (1 : ℝ))) := by
  intro hO
  rw [isBigO_one_iff] at hO
  obtain ⟨C, hC⟩ := hO
  simp only [eventually_map] at hC
  have h1 : ∀ᶠ s in 𝓝[>] (1:ℝ), f s < -C - 1 := hf.eventually (eventually_lt_atBot (-C - 1))
  obtain ⟨s, hs1, hs2⟩ := (hC.and h1).exists
  rw [Real.norm_eq_abs] at hs1
  have := abs_le.mp hs1
  linarith [this.1]

end FrobeniusDensity

open FrobeniusDensity

private theorem FrobeniusDensity.statement_of_degOneAsymptotic (L : Type*) [Field L] [NumberField L]
    [IsGalois ℚ L] (hL : FrobeniusDensity.DegOneAsymptotic L) :
    FrobeniusDensity.Statement L := by
  intro σ S
  classical
  set S₀ : Finset ℕ := S ∪ badPrimes L with hS₀
  set E : ℕ → IntermediateField ℚ L := fun f =>
    FixedPoints.intermediateField (Subgroup.zpowers (σ ^ (orderOf σ / f))) with hE
  set c : ℤ := ∑ f ∈ (orderOf σ).divisors,
    (ArithmeticFunction.moebius (orderOf σ / f)) * (f : ℤ) with hc
  have hcpos : 0 < c := sum_moebius_mul_pos σ
  set T : ℕ → ℝ → ℝ := fun f s => ∑' ℓ : ℕ, (if ℓ ∈ S₀ then 0 else
    (degOneCount (E f : IntermediateField ℚ L) ℓ : ℝ)) * (ℓ : ℝ) ^ (-s) with hT
  by_contra hcon

  have hweight : ∀ ℓ : ℕ, ℓ ∉ S₀ →
      ∑ f ∈ (orderOf σ).divisors, (ArithmeticFunction.moebius (orderOf σ / f)) * ((f : ℤ) *
        (degOneCount (E f : IntermediateField ℚ L) ℓ : ℤ)) = 0 := by
    intro ℓ hℓS₀
    by_cases hℓ : ℓ.Prime
    · haveI : Fact ℓ.Prime := ⟨hℓ⟩
      obtain ⟨⟨Q₀, hQ₀p, hQ₀l⟩⟩ := Ideal.nonempty_primesOver (S := 𝓞 L) (ratPrimeIdeal ℓ)
      haveI := hQ₀p
      haveI := hQ₀l
      have hQ₀i : Q₀.inertia (L ≃ₐ[ℚ] L) = ⊥ :=
        inertia_eq_bot_of_notMem_badPrimes L hℓ (fun h => hℓS₀ (Finset.mem_union_right _ h)) Q₀
      haveI : Finite ((𝓞 L) ⧸ Q₀) :=
        finite_quotient_of_ne_bot (ne_bot_of_liesOver_ratPrimeIdeal hℓ)
      have hcnt : ∀ f ∈ (orderOf σ).divisors,
          (degOneCount (E f : IntermediateField ℚ L) ℓ : ℤ)
            = ({x : (L ≃ₐ[ℚ] L) ⧸ Subgroup.zpowers (σ ^ (orderOf σ / f)) |
                arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q₀ • x = x}.ncard : ℤ) := by
        intro f _
        rw [degOneCount_of_prime _ hℓ]
        exact_mod_cast
          ncard_degreeOne_primesOver_eq_ncard_frobFixed
            (H := Subgroup.zpowers (σ ^ (orderOf σ / f))) (E := E f) hℓ Q₀ hQ₀i
      rw [Finset.sum_congr rfl fun f hf => by rw [hcnt f hf]]
      rw [weight_eq σ (arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q₀)]
      norm_cast
      by_contra hne
      obtain ⟨k, hk, hconj⟩ :=
        (ncard_conj_gen_ne_zero_iff σ (arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q₀)).mp hne
      exact hcon ⟨ℓ, fun h => hℓS₀ (Finset.mem_union_left _ h),
        realizesCyclicAt_of_exists L σ hℓ Q₀ (fun _ => ⟨k, hk, hconj⟩)⟩
    · rw [Finset.sum_congr rfl fun f _ => by rw [degOneCount_of_not_prime _ hℓ]]
      simp

  have hsummable : ∀ f ∈ (orderOf σ).divisors, ∀ s : ℝ, 1 < s → Summable (fun ℓ : ℕ =>
      (if ℓ ∈ S₀ then 0 else (degOneCount (E f : IntermediateField ℚ L) ℓ : ℝ))
        * (ℓ : ℝ) ^ (-s)) :=
    fun f _ s hs => (hL (Subgroup.zpowers (σ ^ (orderOf σ / f))) S₀).1 s hs
  have hFzero : ∀ s : ℝ, 1 < s →
      ∑ f ∈ (orderOf σ).divisors,
        ((ArithmeticFunction.moebius (orderOf σ / f)) * (f : ℤ) : ℝ) * T f s = 0 := by
    intro s hs
    have hinter : ∑ f ∈ (orderOf σ).divisors,
        ((ArithmeticFunction.moebius (orderOf σ / f)) * (f : ℤ) : ℝ) * T f s
        = ∑' ℓ : ℕ, ∑ f ∈ (orderOf σ).divisors,
            ((ArithmeticFunction.moebius (orderOf σ / f)) * (f : ℤ) : ℝ) *
              ((if ℓ ∈ S₀ then 0 else
                (degOneCount (E f : IntermediateField ℚ L) ℓ : ℝ)) * (ℓ : ℝ) ^ (-s)) := by
      rw [show (∑ f ∈ (orderOf σ).divisors,
          ((ArithmeticFunction.moebius (orderOf σ / f)) * (f : ℤ) : ℝ) * T f s)
          = ∑ f ∈ (orderOf σ).divisors, ∑' ℓ : ℕ,
              ((ArithmeticFunction.moebius (orderOf σ / f)) * (f : ℤ) : ℝ) *
                ((if ℓ ∈ S₀ then 0 else
                  (degOneCount (E f : IntermediateField ℚ L) ℓ : ℝ)) * (ℓ : ℝ) ^ (-s)) from
        Finset.sum_congr rfl fun f _ => tsum_mul_left.symm]
      exact (Summable.tsum_finsetSum
        (fun f hf => ((hsummable f hf s hs).mul_left _))).symm
    rw [hinter]
    refine Eq.trans (tsum_congr fun ℓ => ?_) tsum_zero
    by_cases hℓS₀ : ℓ ∈ S₀
    · simp [hℓS₀]
    · have h := hweight ℓ hℓS₀
      have h2 : ∑ f ∈ (orderOf σ).divisors,
          ((ArithmeticFunction.moebius (orderOf σ / f)) * (f : ℤ) : ℝ) *
            ((if ℓ ∈ S₀ then 0 else
              (degOneCount (E f : IntermediateField ℚ L) ℓ : ℝ)) * (ℓ : ℝ) ^ (-s))
          = (((∑ f ∈ (orderOf σ).divisors,
              (ArithmeticFunction.moebius (orderOf σ / f)) * ((f : ℤ) *
                (degOneCount (E f : IntermediateField ℚ L) ℓ : ℤ)) : ℤ)) : ℝ)
              * (ℓ : ℝ) ^ (-s) := by
        rw [Int.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [if_neg hℓS₀]
        push_cast
        ring
      rw [h2, h, Int.cast_zero, zero_mul]

  have hO : (fun s : ℝ => (∑ f ∈ (orderOf σ).divisors,
      ((ArithmeticFunction.moebius (orderOf σ / f)) * (f : ℤ) : ℝ) * T f s) + (c : ℝ) *
        Real.log (s - 1)) =O[𝓝[>] 1] (fun _ => (1 : ℝ)) := by
    have hsum : ∀ s : ℝ, (∑ f ∈ (orderOf σ).divisors,
        ((ArithmeticFunction.moebius (orderOf σ / f)) * (f : ℤ) : ℝ) * T f s) + (c : ℝ) *
          Real.log (s - 1)
        = ∑ f ∈ (orderOf σ).divisors,
            ((ArithmeticFunction.moebius (orderOf σ / f)) * (f : ℤ) : ℝ) *
              (T f s + Real.log (s - 1)) := by
      intro s
      rw [hc]
      push_cast
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      ring
    refine (Asymptotics.IsBigO.sum fun f _ => ?_).congr'
      (Eventually.of_forall fun s => by rw [Finset.sum_apply]; exact (hsum s).symm) EventuallyEq.rfl
    exact ((hL (Subgroup.zpowers (σ ^ (orderOf σ / f))) S₀).2).const_mul_left _
  have hO2 : (fun s : ℝ => (c : ℝ) * Real.log (s - 1)) =O[𝓝[>] 1] (fun _ => (1 : ℝ)) := by
    refine hO.congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [Set.mem_Ioi] at hs
    rw [hFzero s hs, zero_add]
  have hO3 : (fun s : ℝ => Real.log (s - 1)) =O[𝓝[>] 1] (fun _ => (1 : ℝ)) := by
    have hcne : (c : ℝ) ≠ 0 := by exact_mod_cast hcpos.ne'
    refine (hO2.const_mul_left (c : ℝ)⁻¹).congr'
      (Eventually.of_forall fun s => ?_) EventuallyEq.rfl
    show ((c : ℝ))⁻¹ * ((c : ℝ) * Real.log (s - 1)) = Real.log (s - 1)
    rw [← mul_assoc, inv_mul_cancel₀ hcne, one_mul]
  exact not_isBigO_one_of_tendsto_atBot tendsto_log_sub_one hO3

end

section

open NumberField

private theorem FrobeniusDensity.statement (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L] :
    FrobeniusDensity.Statement L :=
  FrobeniusDensity.statement_of_degOneAsymptotic L (FrobeniusDensity.degOneAsymptotic L)

end

section

open NumberField Ideal
open scoped Classical

namespace AnchorCyclotomic

open IntermediateField NumberField

-- The absolute discriminant of L excludes every rational prime that can
-- ramify in a common subfield of L and a cyclotomic extension.
set_option maxHeartbeats 500000 in
private theorem disjoint (L W : Type) [Field L] [NumberField L] [Field W]
    [NumberField W] [Algebra L W] {n : ℕ} [NeZero n]
    (hd : n.Coprime (NumberField.discr L).natAbs) (B : IntermediateField ℚ W)
    [IsCyclotomicExtension {n} ℚ B] :
    B ⊓ (IsScalarTower.toAlgHom ℚ L W).fieldRange = ⊥ := by
  let A := (IsScalarTower.toAlgHom ℚ L W).fieldRange
  haveI : IsGalois ℚ B := IsCyclotomicExtension.isGalois {n} ℚ B
  have hA : NumberField.discr L = NumberField.discr A :=
    NumberField.discr_eq_discr_of_algEquiv L (IsScalarTower.toAlgHom ℚ L W).equivFieldRange
  have hc : IsCoprime (NumberField.discr B) (NumberField.discr A) := by
    rw [← hA, Int.isCoprime_iff_nat_coprime, IsCyclotomicExtension.Rat.natAbs_discr n B]
    exact Nat.Coprime.coprime_div_left (Nat.Coprime.pow_left n.totient hd)
      (Nat.prod_primeFactors_pow_totient_ediv_dvd (NeZero.pos n))
  exact (NumberField.linearDisjoint_of_isGalois_isCoprime_discr W B A hc).inf_eq_bot

-- An initial lift of g may act incorrectly on the primitive root. Correct
-- this by an automorphism fixing the image of L pointwise.
set_option maxHeartbeats 1200000 in
private theorem prescribe (K L W : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [Field W] [NumberField W] [Algebra K W] [Algebra L W] [IsScalarTower K L W]
    [IsGalois ℚ W] (g : Gal(L/K)) {n : ℕ} [NeZero n]
    (hd : n.Coprime (NumberField.discr L).natAbs) (ζ : W) (hζ : IsPrimitiveRoot ζ n)
    (r : ℕ) (hr : r.Coprime n) :
    ∃ s : Gal(W/K), s.restrictNormal L = g ∧ s ζ = ζ ^ r := by
  haveI : IsGalois K W := IsGalois.tower_top_of_isGalois ℚ K W
  let A := (IsScalarTower.toAlgHom ℚ L W).fieldRange
  let B := IntermediateField.adjoin ℚ {ζ}
  haveI : IsCyclotomicExtension {n} ℚ B :=
    hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  haveI : IsGalois ℚ B := IsCyclotomicExtension.isGalois {n} ℚ B
  haveI hnormalB : Normal ℚ B := IsGalois.to_normal
  have hinf : B ⊓ A = ⊥ := disjoint L W hd B
  let s₀ : Gal(W/K) := g.liftNormal W
  have hζB : ζ ∈ B := IntermediateField.mem_adjoin_simple_self ℚ ζ
  have hx₀ : IsPrimitiveRoot (s₀ ζ) n := hζ.map_of_injective s₀.injective
  obtain ⟨i, _, hi⟩ := hζ.eq_pow_of_pow_eq_one hx₀.pow_eq_one
  let x : B := ⟨s₀ ζ, by rw [← hi]; exact pow_mem hζB i⟩
  let y : B := ⟨ζ ^ r, pow_mem hζB r⟩
  have hx : IsPrimitiveRoot x n := IsPrimitiveRoot.coe_submonoidClass_iff.mp hx₀
  have hy : IsPrimitiveRoot y n :=
    IsPrimitiveRoot.coe_submonoidClass_iff.mp (hζ.pow_of_coprime r hr)
  have hirr := Polynomial.cyclotomic.irreducible_rat (NeZero.pos n)
  have hpoly : minpoly ℚ y = minpoly ℚ x :=
    (hy.minpoly_eq_cyclotomic_of_irreducible hirr).symm.trans
      (hx.minpoly_eq_cyclotomic_of_irreducible hirr)
  obtain ⟨τ, hτ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := ℚ) (E := B) (h := hnormalB)).mp hpoly
  change τ x = y at hτ
  haveI : IsGalois A W := IsGalois.tower_top_of_isGalois ℚ A W
  obtain ⟨β, hβ⟩ :=
    @IntermediateField.restrictRestrictAlgEquivMapHom_surjective ℚ W _ _ _ B A hnormalB _ _ _ hinf τ
  have hact : β (s₀ ζ) = ζ ^ r := by
    have h := @IntermediateField.restrictRestrictAlgEquivMapHom_apply ℚ W _ _ _ B A hnormalB β x
    rw [hβ] at h
    exact h.symm.trans (congrArg (fun b : B => (b : W)) hτ)
  have hfix (a : L) : β (algebraMap L W a) = algebraMap L W a :=
    β.commutes (⟨algebraMap L W a, ⟨a, rfl⟩⟩ : A)
  let βK : Gal(W/K) := AlgEquiv.ofRingEquiv (f := β.toRingEquiv) (by
    intro a
    change β (algebraMap K W a) = algebraMap K W a
    rw [IsScalarTower.algebraMap_apply K L W, hfix])
  refine ⟨βK * s₀, ?_, hact⟩
  apply AlgEquiv.ext
  intro a
  apply (algebraMap L W).injective
  rw [AlgEquiv.restrictNormal_commutes]
  change β (g.liftNormal W (algebraMap L W a)) = algebraMap L W (g a)
  rw [AlgEquiv.liftNormal_commutes, hfix]

set_option maxHeartbeats 550000 in
private theorem larger (C : Type) [Field C] [NumberField C] :
    ∃ (W : Type) (_ : Field W) (_ : NumberField W) (_ : Algebra C W), IsGalois ℚ W := by
  haveI : Algebra.IsAlgebraic ℚ (AlgebraicClosure C) := Algebra.IsAlgebraic.trans ℚ C (AlgebraicClosure C)
  haveI : Normal ℚ (AlgebraicClosure C) := { splits' := fun _ => IsAlgClosed.splits _ }
  haveI : IsGalois ℚ (AlgebraicClosure C) := ⟨⟩
  let W := IntermediateField.normalClosure ℚ C (AlgebraicClosure C)
  haveI : NumberField W := NumberField.of_module_finite ℚ W
  exact ⟨W, inferInstance, inferInstance, inferInstance,
    IsGalois.normalClosure ℚ C (AlgebraicClosure C)⟩

end AnchorCyclotomic

set_option maxHeartbeats 1000000 in
private theorem cyclotomic_extension (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] :
    ∃ d : ℕ, 0 < d ∧ ∀ (m t u v : ℕ), 0 < m → 0 < t → m.Coprime t →
      m.Coprime d → t.Coprime d → u.Coprime m → v.Coprime t →
      ∀ g : Gal(L/K),
      ∃ (W : Type) (_ : Field W) (_ : NumberField W) (_ : Algebra K W) (_ : Algebra L W)
        (_ : IsScalarTower K L W) (_ : IsGalois ℚ W) (s : Gal(W/K)) (z w : W),
        s.restrictNormal L = g ∧ IsPrimitiveRoot z m ∧ s z = z ^ u ∧
          IsPrimitiveRoot w t ∧ s w = w ^ v := by
  refine ⟨(NumberField.discr L).natAbs, Int.natAbs_pos.mpr (NumberField.discr_ne_zero L), ?_⟩
  intro m t u v hm ht hmt hmd htd hu hv g
  have hn : 0 < m * t := Nat.mul_pos hm ht
  haveI : NeZero (m * t) := ⟨hn.ne'⟩
  obtain ⟨r, hrm, hrt⟩ := Nat.chineseRemainder hmt u v
  have hr : r.Coprime (m * t) := Nat.Coprime.mul_right
    (show Nat.gcd r m = 1 from hrm.gcd_eq.trans hu.gcd_eq_one)
    (show Nat.gcd r t = 1 from hrt.gcd_eq.trans hv.gcd_eq_one)
  let C := CyclotomicField (m * t) L
  obtain ⟨W, fW, nW, aCW, galW⟩ := AnchorCyclotomic.larger C
  letI : Algebra L W := ((algebraMap C W).comp (algebraMap L C)).toAlgebra
  letI : Algebra K W := ((algebraMap L W).comp (algebraMap K L)).toAlgebra
  haveI : IsScalarTower K L W := IsScalarTower.of_algebraMap_eq' rfl
  let ζ := algebraMap C W (IsCyclotomicExtension.zeta (m * t) L C)
  have hζ : IsPrimitiveRoot ζ (m * t) :=
    (IsCyclotomicExtension.zeta_spec (m * t) L C).map_of_injective
      (algebraMap C W).injective
  obtain ⟨s, hs, hpow⟩ := AnchorCyclotomic.prescribe K L W g
    (Nat.Coprime.mul_left hmd htd) ζ hζ r hr
  have hz : IsPrimitiveRoot (ζ ^ t) m := hζ.pow hn (a := t) (b := m) (Nat.mul_comm _ _)
  have hw : IsPrimitiveRoot (ζ ^ m) t := hζ.pow hn (a := m) (b := t) rfl
  have act (j : ℕ) : s (ζ ^ j) = (ζ ^ j) ^ r := by
    rw [map_pow, hpow, ← pow_mul, ← pow_mul, Nat.mul_comm r j]
  exact ⟨W, fW, nW, inferInstance, inferInstance, inferInstance, galW,
    s, ζ ^ t, ζ ^ m, hs, hz, (act t).trans (pow_eq_pow_of_modEq hrm hz.pow_eq_one),
    hw, (act m).trans (pow_eq_pow_of_modEq hrt hw.pow_eq_one)⟩

end

namespace AnchorPrime

open NumberField Ideal FrobeniusDensity
open scoped Classical Pointwise

/-!
# A Frobenius prime for two simultaneous power congruences

We choose one automorphism extending the requested automorphism and
both cyclotomic actions. In the common Galois extension over the
rationals, cyclic density realises a generator of the resulting subgroup.
Lifting its exponent as a unit keeps the generator unchanged and makes
that exponent coprime to the order of the original Galois group.
-/

/-- Keep the residue class modulo the order of the lifted automorphism
while imposing coprimality to one more integer. -/
private theorem liftExponent {d n k : ℕ} (hd : 0 < d) (hn : 0 < n) (hk : k.Coprime d) :
    ∃ i : ℕ, i.Coprime n ∧ i ≡ k [MOD d] := by
  letI : NeZero (d * n) := ⟨(Nat.mul_pos hd hn).ne'⟩
  have hdv : d ∣ d * n := dvd_mul_right _ _
  obtain ⟨x, hx⟩ := ZMod.unitsMap_surjective hdv (ZMod.unitOfCoprime k hk)
  refine ⟨(x : ZMod (d * n)).val,
    Nat.Coprime.of_dvd_right (dvd_mul_left n d) (ZMod.val_coe_unit_coprime x), ?_⟩
  have he := congrArg (fun u : (ZMod d)ˣ => (u : ZMod d)) hx
  change (ZMod.unitsMap hdv x : ZMod d) = (ZMod.unitOfCoprime k hk : ZMod d) at he
  rw [ZMod.unitsMap_val, ZMod.cast_eq_val, ZMod.coe_unitOfCoprime] at he
  exact (ZMod.natCast_eq_natCast_iff _ _ d).mp he

set_option maxHeartbeats 500000 in
/-- A rational Frobenius generates the prescribed cyclic subgroup.
Moving the prime by its conjugator makes the generator an actual
Frobenius in the relative extension. -/
private theorem relativeGenerator (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois ℚ E] (σ : Gal(E/K)) (n : ℕ) (hn : 0 < n) (S : Finset ℕ) :
    ∃ p : ℕ, p.Prime ∧ p ∉ S ∧
      ∃ (Q : Ideal (𝓞 E)) (_ : Q.IsPrime) (_ : Q.LiesOver (ratPrimeIdeal p))
        (i : ℕ), i.Coprime n ∧ IsArithFrobAt ℤ (σ ^ i) Q := by
  let τ := σ.restrictScalars ℚ
  obtain ⟨p, hS, hp, hf⟩ := FrobeniusDensity.statement E τ S
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨⟨Q, hQ, hov⟩⟩ := Ideal.nonempty_primesOver (S := 𝓞 E) (ratPrimeIdeal p)
  haveI := hQ
  haveI := hov
  haveI fin : Finite (𝓞 E ⧸ Q) :=
    finite_quotient_of_ne_bot (ne_bot_of_liesOver_ratPrimeIdeal hp)
  obtain ⟨k, hk, hcon⟩ := hf Q hQ hov fin
  obtain ⟨i, hi, him⟩ := liftExponent (orderOf_pos τ) hn hk
  have he : τ ^ k = τ ^ i := pow_eq_pow_of_modEq him.symm (pow_orderOf_eq_one τ)
  have hpow : (σ ^ i).restrictScalars ℚ = τ ^ i :=
    map_pow (AlgEquiv.restrictScalarsHom ℚ : Gal(E/K) →* Gal(E/ℚ)) σ i
  obtain ⟨t, ht⟩ := isConj_iff.mp hcon.symm
  have h := (IsArithFrobAt.arithFrobAt ℤ Gal(E/ℚ) Q).conj t
  rw [ht, he, ← hpow] at h
  exact ⟨p, hp, hS, t • Q, inferInstance, inferInstance, i, hi, fun x => h x⟩

private theorem restriction_power (K W E : Type) [Field K] [Field W] [Field E]
    [Algebra K W] [Algebra W E] [Algebra K E] [IsScalarTower K W E] [IsGalois K W]
    (τ : Gal(E/K)) (σ : Gal(W/K)) (h : τ.restrictNormal W = σ) (i : ℕ) :
    (τ ^ i).restrictNormal W = σ ^ i := by
  let r : Gal(E/K) →* Gal(W/K) := AlgEquiv.restrictNormalHom W
  change r τ = σ at h
  change r (τ ^ i) = σ ^ i
  rw [map_pow, h]

private theorem degree_one (D L : Type) [Field D] [NumberField D] [Field L] [NumberField L]
    [Algebra D L] {p : ℕ} (hp : p.Prime) (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Q.LiesOver (ratPrimeIdeal p)] (s : Gal(L/D))
    (hs : IsArithFrobAt ℤ s Q) :
    (Q.under (𝓞 D)).absNorm = p := by
  haveI : (Q.under (𝓞 D)).LiesOver (ratPrimeIdeal p) := Ideal.LiesOver.tower_bot Q _ _
  have hP : Q.under (𝓞 D) ≠ ⊥ := ne_bot_of_liesOver_ratPrimeIdeal hp
  haveI : Finite (𝓞 D ⧸ Q.under (𝓞 D)) := finite_quotient_of_ne_bot hP
  change Nat.card (𝓞 D ⧸ Q.under (𝓞 D)) = p
  apply le_antisymm
  · refine card_le_of_forall_pow_eq hp.one_lt ?_
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_pow, eq_comm, Ideal.Quotient.eq, Ideal.mem_under, map_sub, map_pow]
    have hfix : s • algebraMap (𝓞 D) (𝓞 L) x =
        algebraMap (𝓞 D) (𝓞 L) x :=
      RingOfIntegers.ext (s.commutes (x : D))
    have hx := hs (algebraMap (𝓞 D) (𝓞 L) x)
    change s • algebraMap (𝓞 D) (𝓞 L) x -
        (algebraMap (𝓞 D) (𝓞 L) x) ^ Nat.card (ℤ ⧸ Q.under ℤ) ∈ Q at hx
    rw [card_quotient_under_int (ℓ := p) Q, hfix] at hx
    exact hx
  · calc
      p = Nat.card (ℤ ⧸ (Q.under (𝓞 D)).under ℤ) :=
        (card_quotient_under_int (ℓ := p) (Q.under (𝓞 D))).symm
      _ ≤ Nat.card (𝓞 D ⧸ Q.under (𝓞 D)) :=
        Nat.card_le_card_of_injective _ (FaithfulSMul.algebraMap_injective _ _)

private theorem restrict_frob (D E L : Type) [Field D] [NumberField D] [Field E] [NumberField E]
    [Field L] [NumberField L] [Algebra D E] [Algebra E L] [Algebra D L]
    [IsScalarTower D E L] [IsGalois D E] (Q : Ideal (𝓞 L)) (s : Gal(L/D))
    (hs : IsArithFrobAt ℤ s Q) :
    IsArithFrobAt ℤ (s.restrictNormal E) (Q.under (𝓞 E)) := by
  intro x
  have he : algebraMap (𝓞 E) (𝓞 L) (s.restrictNormal E • x) =
      s • algebraMap (𝓞 E) (𝓞 L) x :=
    RingOfIntegers.ext (AlgEquiv.restrictNormal_commutes s E (x : E))
  change s.restrictNormal E • x - x ^ Nat.card (ℤ ⧸ (Q.under (𝓞 E)).under ℤ) ∈ Q.under (𝓞 E)
  rw [Ideal.under_under, Ideal.mem_under, map_sub, map_pow, he]
  exact hs _

set_option maxHeartbeats 600000 in
/-- Frobenius elements over the same prime agree in a cyclic extension
once the finitely many primes with nontrivial inertia are excluded. -/
private theorem frobenius_eq (D E : Type) [Field D] [NumberField D] [Field E] [NumberField E]
    [Algebra D E] [IsGalois D E] [IsCyclic Gal(E/D)]
    {p : ℕ} (hp : p.Prime) (hbad : p ∉ badPrimes E)
    (P : Ideal (𝓞 D)) (V W : Ideal (𝓞 E)) [V.IsPrime] [W.IsPrime]
    [V.LiesOver P] [W.LiesOver P] [W.LiesOver (ratPrimeIdeal p)]
    (g h : Gal(E/D)) (hg : IsArithFrobAt ℤ g V) (hh : IsArithFrobAt ℤ h W) :
    h = g := by
  haveI : SMulCommClass Gal(E/D) (𝓞 D) (𝓞 E) := by
    constructor
    intro σ x y
    change σ • (algebraMap (𝓞 D) (𝓞 E) x * y) = algebraMap (𝓞 D) (𝓞 E) x * (σ • y)
    have hf : σ • algebraMap (𝓞 D) (𝓞 E) x = algebraMap (𝓞 D) (𝓞 E) x :=
      RingOfIntegers.ext (σ.commutes (x : D))
    rw [smul_mul', hf]
  haveI : Algebra.IsInvariant (𝓞 D) (𝓞 E) Gal(E/D) := by
    refine ⟨fun x hx => ?_⟩
    have fixed (σ : Gal(E/D)) : σ (x : E) = (x : E) :=
      congrArg (algebraMap (𝓞 E) E) (hx σ)
    obtain ⟨d, hd⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := D) (x : E)).mpr fixed
    have hint : IsIntegral ℤ d := by
      apply (isIntegral_algebraMap_iff (R := ℤ) (algebraMap D E).injective).mp
      rw [hd]
      exact RingOfIntegers.isIntegral_coe x
    exact ⟨⟨d, hint⟩, RingOfIntegers.ext hd⟩
  obtain ⟨u, hu⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 D) (𝓞 E) Gal(E/D) V W
    ((V.over_def P).symm.trans (W.over_def P))
  have hg' := hg.conj u
  rw [← hu] at hg'
  have hm : (h * (u * g * u⁻¹)⁻¹).restrictScalars ℚ ∈ W.inertia Gal(E/ℚ) :=
    fun x => hh.mul_inv_mem_inertia hg' x
  rw [inertia_eq_bot_of_notMem_badPrimes E hp hbad W] at hm
  have he : h = u * g * u⁻¹ := by
    apply mul_inv_eq_one.mp
    apply AlgEquiv.restrictScalars_injective ℚ
    exact Subgroup.mem_bot.mp hm
  letI : CommGroup Gal(E/D) := IsCyclic.commGroup
  rw [he, mul_comm u g, mul_assoc, mul_inv_cancel, mul_one]

/-- On a root of unity whose order is prime to the residue characteristic,
Frobenius acts by the exact power map in the number field. -/
private theorem rootPower {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E]
    {m p : ℕ} [NeZero m] (hmp : m < p) {ζ : E} (hζ : IsPrimitiveRoot ζ m)
    (Q : Ideal (𝓞 E)) [Q.LiesOver (ratPrimeIdeal p)] (c : Gal(E/K))
    (hF : IsArithFrobAt ℤ c Q) : c ζ = ζ ^ p := by
  have hmq : (m : 𝓞 E) ∉ Q := by
    intro h
    apply Nat.not_dvd_of_pos_of_lt (NeZero.pos m) hmp
    apply Int.ofNat_dvd.mp
    rw [← Ideal.mem_span_singleton]
    change (m : ℤ) ∈ ratPrimeIdeal p
    rw [Q.over_def (ratPrimeIdeal p), Ideal.mem_under]
    simpa using h
  have he := AlgHom.IsArithFrobAt.apply_of_pow_eq_one hF
    hζ.toInteger_isPrimitiveRoot.pow_eq_one hmq
  rw [card_quotient_under_int (ℓ := p) Q] at he
  have ht := congrArg (algebraMap (𝓞 E) E) he
  rw [map_pow] at ht
  exact ht

private theorem root_congruence (K W : Type) [Field K] [NumberField K] [Field W] [NumberField W]
    [Algebra K W] {m p u : ℕ} (hm : 0 < m) (hmp : m < p) {z : W} (hz : IsPrimitiveRoot z m)
    (σ : Gal(W/K)) (hu : σ z = z ^ u) (i : ℕ) (V : Ideal (𝓞 W))
    [V.LiesOver (ratPrimeIdeal p)] (hf : IsArithFrobAt ℤ (σ ^ i) V) :
    p ≡ u ^ i [MOD m] := by
  letI : NeZero m := ⟨hm.ne'⟩
  have he : ∀ j : ℕ, (σ ^ j) z = z ^ (u ^ j) := by
    intro j
    induction j with
    | zero => rw [pow_zero, pow_zero, AlgEquiv.one_apply, pow_one]
    | succ j ih =>
      rw [pow_succ σ, pow_succ u]
      change (σ ^ j) (σ z) = z ^ (u ^ j * u)
      rw [hu, map_pow, ih, pow_mul]
  have hv : z ^ p = z ^ (u ^ i) := (rootPower hmp hz V (σ ^ i) hf).symm.trans (he i)
  have h := (hz.isOfFinOrder hm.ne').pow_eq_pow_iff_modEq.mp hv
  rwa [← hz.eq_orderOf] at h

set_option maxHeartbeats 700000 in
private theorem simultaneous (K L W : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] [IsCyclic Gal(L/K)]
    [Field W] [NumberField W] [Algebra K W] [Algebra L W]
    [IsScalarTower K L W] [IsGalois ℚ W]
    (a : Ideal (𝓞 K) → Gal(L/K))
    (ha : ∀ P : Ideal (𝓞 K), Prime P → ∃ Q : Ideal (𝓞 L),
      Q.IsMaximal ∧ Q.LiesOver P ∧ ∀ x : 𝓞 L, a P • x - x ^ P.absNorm ∈ Q)
    {m t u v : ℕ} (hm : 0 < m) (ht : 0 < t) (g : Gal(L/K)) (B : ℕ) (hB : 0 < B)
    (σ : Gal(W/K)) (z w : W) (hg : σ.restrictNormal L = g)
    (hz : IsPrimitiveRoot z m) (hu : σ z = z ^ u)
    (hw : IsPrimitiveRoot w t) (hv : σ w = w ^ v) :
    ∃ Q : Ideal (𝓞 K), Prime Q ∧ Q.absNorm.Coprime B ∧
      ∃ i : ℕ, i.Coprime (Nat.card Gal(L/K)) ∧ a Q = g ^ i ∧
        Q.absNorm ≡ u ^ i [MOD m] ∧ Q.absNorm ≡ v ^ i [MOD t] := by
  obtain ⟨p, hp, hS, V, hV, hover, i, hi, hf⟩ :=
    relativeGenerator K W σ (Nat.card Gal(L/K)) Nat.card_pos
      (Finset.range (B + m + t + 1) ∪ badPrimes L)
  have hbad : p ∉ badPrimes L := fun h => hS (Finset.mem_union_right _ h)
  have hlarge : B < p ∧ m < p ∧ t < p := by
    have h : p ∉ Finset.range (B + m + t + 1) := fun h => hS (Finset.mem_union_left _ h)
    rw [Finset.mem_range] at h
    have hsum : B + m + t < p := by omega
    have hbm := lt_of_le_of_lt (Nat.le_add_right (B + m) t) hsum
    exact ⟨lt_of_le_of_lt (Nat.le_add_right B m) hbm,
      lt_of_le_of_lt (Nat.le_add_left m B) hbm, lt_of_le_of_lt (Nat.le_add_left t (B + m)) hsum⟩
  haveI := hV
  haveI := hover
  let P := V.under (𝓞 K)
  let U := V.under (𝓞 L)
  haveI : P.LiesOver (ratPrimeIdeal p) := Ideal.LiesOver.tower_bot V _ _
  haveI : U.LiesOver P := Ideal.LiesOver.tower_bot V _ _
  have hnorm : P.absNorm = p := degree_one K W hp V (σ ^ i) hf
  have hP : Prime P := Ideal.prime_of_isPrime (ne_bot_of_liesOver_ratPrimeIdeal hp) inferInstance
  refine ⟨P, hP, ?_, i, hi, ?_, ?_, ?_⟩
  · rw [hnorm]
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hB hlarge.1)
  · obtain ⟨T, hT, hTP, hact⟩ := ha P hP
    haveI := hT
    haveI := hTP
    haveI : T.LiesOver (ratPrimeIdeal p) := Ideal.LiesOver.trans T P _
    have hT' : IsArithFrobAt ℤ (a P) T := by
      intro x
      rw [card_quotient_under_int (ℓ := p) T, ← hnorm]
      exact hact x
    have hU : IsArithFrobAt ℤ (g ^ i) U := by
      rw [← restriction_power K L W σ g hg i]
      exact restrict_frob K L W V (σ ^ i) hf
    exact frobenius_eq K L hp hbad P U T (g ^ i) (a P) hU hT'
  · rw [hnorm]
    exact root_congruence K W hm hlarge.2.1 hz σ hu i V hf
  · rw [hnorm]
    exact root_congruence K W ht hlarge.2.2 hw σ hv i V hf

end AnchorPrime

theorem prove : CyclicInputsRecipanchor.H2 := by
  intro K L _ _ _ _ _ _ _ a ha
  obtain ⟨d, hd, hd'⟩ := cyclotomic_extension K L
  refine ⟨d, hd, ?_⟩
  intro m t u v hm ht hmt hmd htd hum hvt g B hB
  obtain ⟨W, fW, nW, aKW, aLW, tw, ga, σ, z, w, hg, hz, hu, hw, hv⟩ :=
    hd' m t u v hm ht hmt hmd htd hum hvt g
  exact AnchorPrime.simultaneous K L W a ha hm ht g B hB σ z w hg hz hu hw hv
end CyclicInputsAnchorprime

namespace CyclicInputsLargemodulus


namespace RayMod

/-- A divisor of q^(2a) - 1 of size at least q^a forces the full period. -/
private theorem full_period {q m a k : ℕ} (hq : 1 < q) (ha : 0 < a)
    (hm : q ^ a ≤ m) (hM : m ∣ q ^ (a * 2) - 1) (hk : q ^ k ≡ 1 [MOD m]) :
    a * 2 ∣ k := by
  let d := Nat.gcd (a * 2) k
  have hd : d ∣ a * 2 := Nat.gcd_dvd_left _ _
  have hdk : d ∣ k := Nat.gcd_dvd_right _ _
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_left k (by omega : 0 < a * 2)
  have hdv : m ∣ q ^ d - 1 := by
    have h := Nat.dvd_gcd hM hk.symm.dvd'
    rw [Nat.pow_sub_one_gcd_pow_sub_one] at h
    exact h
  have had : a < d := by
    by_contra! h
    have hpow := (Nat.pow_le_pow_iff_right hq).mpr h
    have hpos := Nat.sub_pos_of_lt (Nat.one_lt_pow hd0.ne' hq)
    have hle := Nat.le_of_dvd hpos hdv
    omega
  obtain ⟨b, hb⟩ := hd
  have hb1 : b = 1 := by
    by_cases hz : b = 0
    · rw [hz, mul_zero] at hb
      omega
    by_contra h
    have hle := Nat.mul_le_mul_left d (show 2 ≤ b by omega)
    omega
  rw [hb1, mul_one] at hb
  rw [hb]
  exact hdk

/-- A modulus avoiding B on which every positive period of q is a multiple of n. -/
theorem large_order (q n B : ℕ) (hq : 1 < q) (hn : 0 < n) (hB : 0 < B) :
    ∃ m : ℕ, 1 < m ∧ m.Coprime B ∧ m.Coprime q ∧
      ∀ k : ℕ, q ^ k ≡ 1 [MOD m] → n ∣ k := by
  let r := 4 * n
  let a := 2 * n
  have hr : 0 < r := by unfold r; omega
  have ha : 0 < a := by unfold a; omega
  have hra : r = a * 2 := by unfold r a; omega
  have har : a + 1 < r := by unfold r a; omega
  let s := Nat.totient (r * B) * r
  have hrB : 0 < r * B := Nat.mul_pos hr hB
  have hrs : r ≤ s := Nat.le_mul_of_pos_left _ (Nat.totient_pos.mpr hrB)
  have hs : 0 < s := hr.trans_le hrs
  have hq0 : 0 < q := by omega
  have hqs : r ≤ q ^ s := hrs.trans (show s < q ^ s from Nat.lt_pow_self hq).le
  let M := ∑ j ∈ Finset.range r, (q ^ s) ^ j
  have hM : M ∣ q ^ (s * r) - 1 := by
    rw [pow_mul, ← geom_sum_mul_of_one_le (Nat.one_le_pow s q hq0)]
    exact dvd_mul_right M _
  have hcop : M.Coprime q := by
    have h : (q ^ (s * r) - 1).Coprime (q ^ (s * r)) :=
      (Nat.coprime_self_sub_left (Nat.one_le_pow (s * r) q hq0)).mpr (Nat.coprime_one_left _)
    exact (h.of_dvd_left hM).of_dvd_right (dvd_pow_self q (Nat.mul_pos hs hr).ne')
  -- Euler's theorem makes each summand congruent to one modulo g.
  let g := Nat.gcd M (r * B)
  have hgM : g ∣ M := Nat.gcd_dvd_left _ _
  have hgB : g ∣ r * B := Nat.gcd_dvd_right _ _
  have hg : 0 < g := Nat.gcd_pos_of_pos_right M hrB
  have hy : q ^ s ≡ 1 [MOD g] := by
    have hqg : q.Coprime g := (hcop.of_dvd_left hgM).symm
    have ht : Nat.totient g ∣ s :=
      (Nat.totient_dvd_of_dvd hgB).trans (dvd_mul_right _ _)
    obtain ⟨i, hi⟩ := ht
    rw [hi, pow_mul]
    simpa only [one_pow] using (Nat.ModEq.pow_totient hqg).pow i
  have hgr : g ∣ r := by
    have h : M ≡ (∑ _j ∈ Finset.range r, (1 : ℕ)) [MOD g] := by
      unfold M
      apply Nat.ModEq.sum
      intro j _
      simpa only [one_pow] using hy.pow j
    have h' : M ≡ r [MOD g] := by simpa using h
    exact Nat.modEq_zero_iff_dvd.mp (h'.symm.trans (Nat.modEq_zero_iff_dvd.mpr hgM))
  -- The gcd removes every factor of B while costing at most a factor r.
  let m := M / g
  have hmB : m.Coprime B := by
    have h : m.Coprime (r * B / g) := Nat.coprime_div_gcd_div_gcd hg
    have hdivB : B ∣ r * B / g :=
      (Nat.dvd_div_iff_mul_dvd hgB).mpr (Nat.mul_dvd_mul hgr (dvd_refl B))
    exact h.of_dvd_right hdivB
  have hsize : q ^ (s * a) ≤ m := by
    apply (Nat.le_div_iff_mul_le hg).mpr
    calc
      q ^ (s * a) * g ≤ (q ^ s) ^ a * q ^ s := by
        rw [pow_mul]
        exact Nat.mul_le_mul_left _ ((Nat.le_of_dvd hr hgr).trans hqs)
      _ = (q ^ s) ^ (a + 1) := (pow_succ _ _).symm
      _ ≤ M := Finset.single_le_sum (f := fun j : ℕ => (q ^ s) ^ j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr har)
  have hdiv : m ∣ M := Nat.div_dvd_of_dvd hgM
  refine ⟨m, (Nat.one_lt_pow (Nat.mul_pos hs ha).ne' hq).trans_le hsize,
    hmB, hcop.of_dvd_left hdiv, ?_⟩
  intro k hk
  have hperiod : s * a * 2 ∣ k := by
    refine full_period hq (Nat.mul_pos hs ha) hsize ?_ hk
    rw [mul_assoc, ← hra]
    exact hdiv.trans hM
  rw [mul_assoc, ← hra] at hperiod
  exact dvd_trans (dvd_mul_of_dvd_right (show n ∣ r from dvd_mul_left n 4) s) hperiod

end RayMod

theorem prove : CyclicInputsRecipanchor.H3 := by
  exact RayMod.large_order
end CyclicInputsLargemodulus

namespace CyclicInputsAnchorcompare

-- Source: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/GroupTheory/OrderOfElement.lean#L1221-L1247
-- Source: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/GroupTheory/SpecificGroups/Cyclic.lean#L648-L683

theorem prove : CyclicInputsRecipanchor.H4 := by
  intro I G A _ _ _ _ hcard a r good P hgen hrel θ s hs hprod
  have compare (x : I) (hx : good x) : ∃ k : ℕ, a x = a P ^ k ∧ r x = r P ^ k := by
    obtain ⟨k, i, hg, hi, hr⟩ := hrel x hx
    have hc : (Nat.card A).Coprime i := by
      rw [hcard]
      exact hi.symm
    exact ⟨k, hg, (Nat.Coprime.pow_left_bijective (G := A) hc).1 hr⟩
  -- All the generators lie in the cyclic subgroup generated by r P.
  have whole : ∀ b : A, b ∈ Subgroup.zpowers (r P) := by
    have h : Subgroup.closure (r '' {x | good x}) ≤ Subgroup.zpowers (r P) := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨k, -, hr⟩ := compare x hx
      rw [hr]
      exact Subgroup.npow_mem_zpowers (r P) k
    rw [hgen] at h
    exact fun b => h (Subgroup.mem_top b)
  have hd : orderOf (a P) ∣ orderOf (r P) := by
    rw [orderOf_eq_card_of_forall_mem_zpowers whole, hcard]
    exact orderOf_dvd_natCard (a P)
  -- The order comparison gives a homomorphism even if a P does not generate G.
  let f : A →* G := monoidHomOfForallMemZpowers whole hd
  have hf : f (r P) = a P := monoidHomOfForallMemZpowers_apply_gen whole hd
  let χ : A →* ℂ := θ.comp f
  have hm : (s.map r).map χ = s.map (fun x => θ (a x)) := by
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl ?_
    intro x hx
    change θ (f (r x)) = θ (a x)
    obtain ⟨k, hg, hr⟩ := compare x (hs x hx)
    rw [hr, map_pow f, hf, hg]
  rw [← hm, ← map_multiset_prod χ, hprod, map_one]
end CyclicInputsAnchorcompare

theorem DayDensity : OctPackDensityrecip.H1 :=
  (CyclicInputsRecipanchor.main (CyclicInputsNormdiagram.main (CyclicInputsNormmain.main CyclicInputsNormdirect.prove CyclicInputsNormupper.prove CyclicInputsNormtransfer.prove CyclicInputsNormprincipal.prove) CyclicInputsFaithfulkernel.prove) CyclicInputsAnchorprime.prove CyclicInputsLargemodulus.prove CyclicInputsAnchorcompare.prove)

open CyclicInputsNormupper.NormUpper

private theorem dayOrdered : OctPackPrimesmooth.H1 := by
  intro D E _ _ _ _ _ _ _ a ha χ hχ c hc hp
  obtain ⟨M, hM, hm⟩ :=
    OctPackDensityrecip.main DayDensity (PowerCorrection.witness CyclicInputsAnchorprime.prove)
      D E a ha χ hχ c hc hp
  exact ray_limit D M hM c hc hm

private theorem dayMass : OctPackPrimesmooth.H2 := by
  intro D E _ _ _ _ _ _ _ a ha
  exact Zeta.proof D E a ha

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 :=
  OctPackPrimesmooth.main dayOrdered dayMass OctPackEulerdisc.prove Euler.proof
