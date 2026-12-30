import OMAStatements.S_oeis_a039661

-- Problem: A039661, exp(Pi) = Sum_{k>=0} A132136(k+1) / exp(k Pi), A132136 = 16 q (psi(q^2) / phi(-q))^4.
-- The theta-function lemmas are those of the merged proof of oeis-a004405 (by @sobrien032); its
-- Jacobi transformation step gives theta_4(e^-pi) = Sum_{n in ℤ} e^(-pi (2n+1)^2 / 4) =
-- 2 e^(-pi/4) psi(e^(-2pi)), so 16 psi(e^(-2pi))^4 / theta_4(e^-pi)^4 = e^pi. Its majorant argument
-- sums 1 / phi(-q), and the fourth powers and products are Cauchy products of absolutely
-- convergent series.
namespace NeonProof

open Nat renaming le_self_pow → pwN
open MeasureTheory Filter Topology
open OMA.S_oeis_a039661
alias gsR := summable_geometric_of_lt_one
alias pwL := pow_le_pow_of_le_one
alias abN := abs_of_nonneg
alias nnP := pow_nonneg
open Real renaming exp → exR, pi → πR, exp_pos → exPos, norm_eq_abs → normAbs, exp_nat_mul → exNat, exp_lt_one_iff → exLt, exp_neg → exNeg, pi_pos → piPos
open OMA.S_oeis_a039661 renaming theta3Coeff → coef₃
open Finset renaming range → rng, sum_mul → sumM
open Int renaming cast_neg → iNeg, cast_mul → iMul, cast_one → iOne, cast_sum → iSum
open Summable renaming of_nonneg_of_le → sumOfLE
open Sum renaming inl → sL, inr → sR


/- Part 1: Theta functions and algebraic/modular identities -/

def sgn (n : ℤ) : ℝ := if n % 2 = 0 then 1 else -1

lemma sgn_neg (n : ℤ) : sgn (-n) = sgn n := by
  unfold sgn
  split_ifs <;> first | omega | norm_num

lemma sgn_two_mul (k : ℤ) : sgn (2 * k) = 1 := by
  unfold sgn
  split_ifs <;> first | omega | norm_num

lemma sgn_two_mul_add_one (k : ℤ) : sgn (2 * k + 1) = -1 := by
  unfold sgn
  split_ifs <;> first | omega | norm_num

lemma sgn_zero : sgn 0 = 1 := by
  simp [sgn]

lemma abs_sgn (n : ℤ) : |sgn n| = 1 := by
  unfold sgn
  split_ifs <;> norm_num

noncomputable def θ3 (q : ℝ) : ℝ := ∑' n : ℤ, q ^ (n.natAbs ^ 2)

noncomputable def θ4 (q : ℝ) : ℝ := ∑' n : ℤ, sgn n * q ^ (n.natAbs ^ 2)

noncomputable def θodd (q : ℝ) : ℝ := ∑' n : ℤ, q ^ ((2 * n + 1).natAbs ^ 2)

def parityE : ℤ ⊕ ℤ ≃ ℤ where
  toFun
    | sL k => 2 * k
    | sR k => 2 * k + 1
  invFun n :=
    if n % 2 = 0 then sL (n / 2) else sR ((n - 1) / 2)
  left_inv x := by
    rcases x with k | k <;> simp only <;> split_ifs <;>
      first | omega | (congr 1; omega)
  right_inv n := by
    simp only
    split_ifs <;> dsimp <;> omega

lemma natAbs_sq_two_mul (k : ℤ) : (2 * k).natAbs ^ 2 = 4 * k.natAbs ^ 2 := by
  zify
  simp only [sq_abs]
  ring

lemma sumAbs {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (λ n : ℤ => q ^ n.natAbs) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa using gsR hq0 hq1

lemma sum3 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (λ n : ℤ => q ^ (n.natAbs ^ 2)) := by
  refine sumOfLE (λ n ↦ nnP hq0 _) (λ n ↦ ?_)
    (sumAbs hq0 hq1)
  exact pwL hq0 hq1.le (pwN (by decide) n.natAbs)

lemma summable_norm_theta4 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (λ n : ℤ => ‖sgn n * q ^ (n.natAbs ^ 2)‖) := by
  have h : (λ n : ℤ => ‖sgn n * q ^ (n.natAbs ^ 2)‖) = λ n : ℤ => q ^ (n.natAbs ^ 2) := by
    ext n
    rw [normAbs, abs_mul, abs_sgn, one_mul, abN (nnP hq0 _)]
  rw [h]
  exact sum3 hq0 hq1

lemma sum4 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (λ n : ℤ => sgn n * q ^ (n.natAbs ^ 2)) :=
  (summable_norm_theta4 hq0 hq1).of_norm

lemma summable_thetaodd {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (λ n : ℤ => q ^ ((2 * n + 1).natAbs ^ 2)) := by
  refine sumOfLE (λ n ↦ nnP hq0 _) (λ n ↦ ?_)
    (sumAbs hq0 hq1)
  have hle : n.natAbs ≤ (2 * n + 1).natAbs ^ 2 := by
    have h1 : n.natAbs ≤ (2 * n + 1).natAbs := by omega
    exact h1.trans (pwN (by decide) _)
  exact pwL hq0 hq1.le hle

lemma tsum_sum_equiv {α β γ : Type*} (e : α ⊕ β ≃ γ) {f : γ → ℝ} (hf : Summable f) :
    ∑' c : γ, f c = (∑' a : α, f (e (sL a))) + (∑' b : β, f (e (sR b))) := by
  rw [← e.tsum_eq f]
  have h := e.summable_iff.2 hf
  exact Summable.tsum_sum (f := λ x ↦ f (e x))
    (h.comp_injective Sum.inl_injective) (h.comp_injective Sum.inr_injective)

lemma tsum_int_of_even {f : ℤ → ℝ} (hf : Summable f) (heven : ∀ n, f (-n) = f n) :
    ∑' n : ℤ, f n = f 0 + 2 * ∑' k : ℕ, f ((k : ℤ) + 1) := by
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat (f := f) heven hf]
  simp [tsum_pnat_eq_tsum_succ (f := λ n : ℕ ↦ f n), two_nsmul, two_mul]

lemma theta3Sum {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    θ3 q = 1 + 2 * ∑' k : ℕ, q ^ ((k + 1) ^ 2) := by
  unfold θ3
  rw [tsum_int_of_even (sum3 hq0 hq1) (λ n ↦ by simp)]
  simp only [Int.natAbs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, pow_zero]
  have h : (λ k : ℕ => q ^ (((k : ℤ) + 1).natAbs ^ 2)) = λ k : ℕ => q ^ ((k + 1) ^ 2) := by
    ext k
    have hk : ((k : ℤ) + 1).natAbs = k + 1 := by omega
    rw [hk]
  rw [h]

lemma theta4Sum {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    θ4 q = 1 + 2 * ∑' k : ℕ, sgn ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2) := by
  unfold θ4
  rw [tsum_int_of_even (sum4 hq0 hq1) (λ n ↦ by simp [sgn_neg])]
  simp only [sgn_zero, Int.natAbs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    pow_zero, mul_one]
  have h : (λ k : ℕ => sgn ((k : ℤ) + 1) * q ^ (((k : ℤ) + 1).natAbs ^ 2)) =
      λ k : ℕ => sgn ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2) := by
    ext k
    have hk : ((k : ℤ) + 1).natAbs = k + 1 := by omega
    rw [hk]
  rw [h]

lemma tsum_pow_succ_le_geom {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑' k : ℕ, q ^ ((k + 1) ^ 2) ≤ q / (1 - q) := by
  have hgeom : Summable (λ k : ℕ => q * q ^ k) :=
    (gsR hq0 hq1).mul_left q
  have hsq : Summable (λ k : ℕ => q ^ ((k + 1) ^ 2)) := by
    refine sumOfLE (λ k ↦ nnP hq0 _) (λ k ↦ ?_) hgeom
    rw [← pow_succ']
    exact pwL hq0 hq1.le (pwN (by decide) (k + 1))
  calc ∑' k : ℕ, q ^ ((k + 1) ^ 2)
      ≤ ∑' k : ℕ, q * q ^ k := by
        refine hsq.tsum_le_tsum (λ k ↦ ?_) hgeom
        rw [← pow_succ']
        exact pwL hq0 hq1.le (pwN (by decide) (k + 1))
    _ = q * ∑' k : ℕ, q ^ k := tsum_mul_left
    _ = q * (1 - q)⁻¹ := by rw [tsum_geometric_of_lt_one hq0 hq1]
    _ = q / (1 - q) := by ring

lemma one_le_θ3 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) : 1 ≤ θ3 q := by
  rw [theta3Sum hq0 hq1]
  have hnn : 0 ≤ ∑' k : ℕ, q ^ ((k + 1) ^ 2) :=
    tsum_nonneg (λ k ↦ nnP hq0 _)
  linarith

lemma θ3_le_bound {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    θ3 q ≤ 1 + 2 * (q / (1 - q)) := by
  rw [theta3Sum hq0 hq1]
  linarith [tsum_pow_succ_le_geom hq0 hq1]

lemma abs_θ4_sub_one_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    |θ4 q - 1| ≤ 2 * (q / (1 - q)) := by
  rw [theta4Sum hq0 hq1]
  have h1 : 1 + 2 * ∑' k : ℕ, sgn ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2) - 1 =
      2 * ∑' k : ℕ, sgn ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2) := by ring
  rw [h1, abs_mul, abN (by norm_num : (0 : ℝ) ≤ 2)]
  have hsq : Summable (λ k : ℕ => q ^ ((k + 1) ^ 2)) := by
    refine sumOfLE (λ k ↦ nnP hq0 _) (λ k ↦ ?_)
      ((gsR hq0 hq1).mul_left q)
    rw [← pow_succ']
    exact pwL hq0 hq1.le (pwN (by decide) (k + 1))
  have hnorm : Summable (λ k : ℕ => ‖sgn ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2)‖) := by
    have heq : (λ k : ℕ => ‖sgn ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2)‖) =
        λ k : ℕ => q ^ ((k + 1) ^ 2) := by
      ext k
      rw [normAbs, abs_mul, abs_sgn, one_mul, abN (nnP hq0 _)]
    rw [heq]
    exact hsq
  have habs : |∑' k : ℕ, sgn ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2)| ≤
      ∑' k : ℕ, q ^ ((k + 1) ^ 2) := by
    have hle := norm_tsum_le_tsum_norm hnorm
    rw [normAbs] at hle
    refine hle.trans_eq ?_
    congr 1
    ext k
    rw [normAbs, abs_mul, abs_sgn, one_mul, abN (nnP hq0 _)]
  linarith [tsum_pow_succ_le_geom hq0 hq1]

lemma θ4_pos_of_lt_third {q : ℝ} (hq0 : 0 ≤ q) (hq3 : q < 1 / 3) : 0 < θ4 q := by
  have hq1 : q < 1 := by linarith
  have h := (abs_le.1 (abs_θ4_sub_one_le hq0 hq1)).1
  have hfrac : 2 * (q / (1 - q)) < 1 := by
    rw [mul_div_assoc', div_lt_one (by linarith)]
    linarith
  linarith

lemma θ3_split_parity {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    θ3 r = θ3 (r ^ 4) + θodd r := by
  unfold θ3 θodd
  rw [tsum_sum_equiv parityE (sum3 hr0 hr1)]
  congr 1
  congr 1
  ext k
  change r ^ ((2 * k).natAbs ^ 2) = (r ^ 4) ^ (k.natAbs ^ 2)
  rw [natAbs_sq_two_mul, pow_mul]

lemma θ3_add_θ4 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    θ3 q + θ4 q = 2 * θ3 (q ^ 4) := by
  unfold θ3 θ4
  rw [← (sum3 hq0 hq1).tsum_add (sum4 hq0 hq1)]
  have hsum : Summable (λ n : ℤ => q ^ (n.natAbs ^ 2) + sgn n * q ^ (n.natAbs ^ 2)) :=
    (sum3 hq0 hq1).add (sum4 hq0 hq1)
  rw [tsum_sum_equiv parityE hsum]
  have hodd : (λ k : ℤ =>
      q ^ ((parityE (sR k)).natAbs ^ 2) +
        sgn (parityE (sR k)) * q ^ ((parityE (sR k)).natAbs ^ 2)) =
      λ _ ↦ 0 := by
    ext k
    change q ^ ((2 * k + 1).natAbs ^ 2) + sgn (2 * k + 1) * q ^ ((2 * k + 1).natAbs ^ 2) = 0
    rw [sgn_two_mul_add_one]; ring
  rw [hodd, tsum_zero, add_zero, ← tsum_mul_left]
  congr 1
  ext k
  change q ^ ((2 * k).natAbs ^ 2) + sgn (2 * k) * q ^ ((2 * k).natAbs ^ 2) =
    2 * (q ^ 4) ^ (k.natAbs ^ 2)
  rw [sgn_two_mul, natAbs_sq_two_mul, pow_mul]
  ring

lemma θ3_exp_eq_tsum (a : ℝ) :
    θ3 (exR (-πR * a)) = ∑' n : ℤ, exR (-πR * a * (n : ℝ) ^ 2) := by
  unfold θ3
  congr 1
  ext n
  rw [← exNat]
  congr 1
  have hn : ((n.natAbs ^ 2 : ℕ) : ℝ) = (n : ℝ) ^ 2 := by
    rw [Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs]
  rw [hn]
  ring

lemma expBound : exR (-πR) < 1 / 20 := by
  have hpi : (3 : ℝ) < πR := Real.pi_gt_three
  have he : (2.718 : ℝ) < exR 1 := by linarith [Real.exp_one_gt_d9]
  have h3 : (20 : ℝ) < exR 3 := by
    have heq : exR 3 = exR 1 ^ 3 := by
      rw [← exNat]; norm_num
    rw [heq]
    nlinarith [sq_nonneg (exR 1 - 2.718)]
  have hlt : (20 : ℝ) < exR πR := h3.trans (Real.exp_lt_exp.2 hpi)
  rw [exNeg, inv_lt_comm₀ (exPos _) (by norm_num)]
  simpa using hlt

/- Part 2: AGM integral and evaluation via the Beta/Gamma integral -/

/- Part 3: Series convergence, Cauchy products, and final solution -/

lemma theta3Coeff_nonneg (n : ℕ) : (0 : ℤ) ≤ coef₃ n := by
  unfold coef₃
  split_ifs <;> norm_num

lemma theta3Coeff_zero : coef₃ 0 = 1 := by
  simp [coef₃]

lemma hasSum_theta3Coeff {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (λ n : ℕ => (coef₃ n : ℝ) * q ^ n) (θ3 q) := by
  set f : ℕ → ℝ := λ n ↦ (coef₃ n : ℝ) * q ^ n
  have hsq_inj : Function.Injective (λ k : ℕ => k ^ 2) := by
    intro i j hij
    have : i * i = j * j := by simpa [sq] using hij
    exact Nat.mul_self_inj.1 this
  have hsupport : ∀ n, n ∉ Set.range (λ k : ℕ => k ^ 2) → f n = 0 := by
    intro n hn
    have hnsq : ¬ IsSquare n := by
      rintro ⟨k, rfl⟩
      exact hn ⟨k, by ring⟩
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact hn ⟨0, by ring⟩
    simp [f, coef₃, hn0, hnsq]
  rw [← hsq_inj.hasSum_iff hsupport]
  have hcomp : (f ∘ λ k : ℕ => k ^ 2) = λ k : ℕ => if k = 0 then 1 else 2 * q ^ (k ^ 2) := by
    ext k
    cases k with
    | zero => simp [f, theta3Coeff_zero]
    | succ k =>
      have hsq : IsSquare ((k + 1) ^ 2) := ⟨k + 1, by ring⟩
      simp [f, coef₃, hsq]
  rw [hcomp]
  have hsumm : Summable (λ k : ℕ => q ^ ((k + 1) ^ 2)) := by
    refine sumOfLE (λ k ↦ nnP hq0 _) (λ k ↦ ?_)
      ((gsR hq0 hq1).mul_left q)
    rw [← pow_succ']
    exact pwL hq0 hq1.le (pwN (by decide) (k + 1))
  have hhs : HasSum (λ k : ℕ => 2 * q ^ ((k + 1) ^ 2)) (2 * ∑' k : ℕ, q ^ ((k + 1) ^ 2)) :=
    (hsumm.hasSum).mul_left 2
  rw [theta3Sum hq0 hq1]
  rw [← hasSum_nat_add_iff' 1]
  simpa using hhs

lemma abs_phiNeg (m : ℕ) :
    |(phiNeg m : ℝ)| = (coef₃ m : ℝ) := by
  have h0 : (0 : ℝ) ≤ (coef₃ m : ℝ) := by
    exact_mod_cast theta3Coeff_nonneg m
  simp only [phiNeg, iMul, Int.cast_pow, iNeg, iOne,
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abN h0]

-- A geometric majorant suffices since every coefficient of phiNeg is at most 2 in absolute value.
lemma bound_inv (n : ℕ) : |(inv n : ℝ)| ≤ 3 ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [inv]
    | succ n =>
      simp only [inv, iNeg, iSum, iMul, abs_neg]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ k : Fin (n+1), (3:ℝ) ^ k.val * 2 := by
          refine Finset.sum_le_sum λ k _ ↦ ?_
          rw [abs_mul, abs_phiNeg]
          refine mul_le_mul (ih k.1 k.2) ?_ (by exact_mod_cast theta3Coeff_nonneg _) (by positivity)
          unfold coef₃
          split_ifs <;> norm_num
        _ ≤ 3 ^ (n+1) := by
          rw [Fin.sum_univ_eq_sum_range (λ k ↦ (3:ℝ) ^ k * 2), ← sumM]
          linarith [geom_sum_mul (3:ℝ) (n+1)]

lemma summable_norm_a_mul_pow :
    Summable (λ n : ℕ => ‖(inv n : ℝ) * exR (-πR) ^ n‖) := by
  set x := exR (-πR)
  have h : 0 ≤ x := (exPos _).le
  have g : 3 * x < 1 := by
    have := expBound
    norm_num at this
    linarith
  refine sumOfLE (λ _ ↦ norm_nonneg _) (λ n ↦ ?_)
    (gsR (by positivity) g)
  rw [norm_mul, normAbs, Real.norm_of_nonneg (nnP h _), mul_pow]
  exact mul_le_mul_of_nonneg_right (bound_inv n) (nnP h _)

lemma neg_one_pow_sq_eq_sgn (k : ℕ) : ((-1 : ℝ)) ^ (k ^ 2) = sgn (k : ℤ) := by
  rcases Nat.even_or_odd k with h | h
  · rw [(Nat.even_pow.2 ⟨h, by norm_num⟩).neg_one_pow]
    obtain ⟨j, hj⟩ := h
    have e : (k : ℤ) = 2 * (j : ℤ) := by omega
    rw [e, sgn_two_mul]
  · rw [(Odd.pow h : Odd (k ^ 2)).neg_one_pow]
    obtain ⟨j, hj⟩ := h
    have e : (k : ℤ) = 2 * (j : ℤ) + 1 := by omega
    rw [e, sgn_two_mul_add_one]

lemma hasSum_phiNeg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (λ n : ℕ => (phiNeg n : ℝ) * q ^ n) (θ4 q) := by
  set f : ℕ → ℝ := λ n ↦ (phiNeg n : ℝ) * q ^ n
  have hsq_inj : Function.Injective (λ k : ℕ => k ^ 2) := by
    intro i j hij
    have : i * i = j * j := by simpa [sq] using hij
    exact Nat.mul_self_inj.1 this
  have hsupport : ∀ n, n ∉ Set.range (λ k : ℕ => k ^ 2) → f n = 0 := by
    intro n hn
    have hnsq : ¬ IsSquare n := by
      rintro ⟨k, rfl⟩
      exact hn ⟨k, by ring⟩
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact hn ⟨0, by ring⟩
    simp [f, phiNeg, coef₃, hn0, hnsq]
  rw [← hsq_inj.hasSum_iff hsupport]
  have hcomp : (f ∘ λ k : ℕ => k ^ 2) =
      λ k : ℕ => if k = 0 then 1 else 2 * (sgn (k : ℤ) * q ^ (k ^ 2)) := by
    ext k
    cases k with
    | zero => simp [f, phiNeg, theta3Coeff_zero]
    | succ k =>
      have hsq : IsSquare ((k + 1) ^ 2) := ⟨k + 1, by ring⟩
      have hs := neg_one_pow_sq_eq_sgn (k + 1)
      simp only [f, Function.comp, phiNeg, coef₃,
        if_neg (show (k + 1) ^ 2 ≠ 0 by positivity), if_pos hsq, iMul, Int.cast_pow,
        iNeg, iOne, Int.cast_ofNat, if_neg (show k + 1 ≠ 0 by omega), hs]
      ring
  rw [hcomp]
  have h0 : Summable (λ k : ℕ => q ^ ((k + 1) ^ 2)) := by
    refine sumOfLE (λ k ↦ nnP hq0 _) (λ k ↦ ?_)
      ((gsR hq0 hq1).mul_left q)
    rw [← pow_succ']
    exact pwL hq0 hq1.le (pwN (by decide) (k + 1))
  have hsumm : Summable (λ k : ℕ => sgn ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2)) := by
    refine Summable.of_norm ?_
    refine h0.congr (λ k ↦ ?_)
    rw [norm_mul, normAbs, abs_sgn, one_mul, normAbs,
      abN (nnP hq0 _)]
  have hhs : HasSum (λ k : ℕ => 2 * (sgn ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2)))
      (2 * ∑' k : ℕ, sgn ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2)) :=
    (hsumm.hasSum).mul_left 2
  rw [theta4Sum hq0 hq1]
  rw [← hasSum_nat_add_iff' 1]
  simpa using hhs

lemma phiNeg_zero : phiNeg 0 = 1 := by
  simp [phiNeg, theta3Coeff_zero]


lemma inv_facts :
    Summable (λ k : ℕ => ‖(inv k : ℝ) * exR (-πR) ^ k‖) ∧
    HasSum (λ k : ℕ => (inv k : ℝ) * exR (-πR) ^ k) (1 / θ4 (exR (-πR))) := by
  set x := exR (-πR)
  have hx0 : 0 ≤ x := (exPos _).le
  have hx1 : x < 1 := expBound.trans (by norm_num)
  have hx3 : x < 1 / 3 := expBound.trans (by norm_num)
  -- the series of 1 / theta_4
  have ha_norm : Summable (λ k : ℕ => ‖(inv k : ℝ) * x ^ k‖) :=
    summable_norm_a_mul_pow
  have hp_has : HasSum (λ m : ℕ => (phiNeg m : ℝ) * x ^ m) (θ4 x) :=
    hasSum_phiNeg hx0 hx1
  have hp_norm : Summable (λ m : ℕ => ‖(phiNeg m : ℝ) * x ^ m‖) := by
    have heq : (λ m : ℕ => ‖(phiNeg m : ℝ) * x ^ m‖) =
        λ m ↦ (coef₃ m : ℝ) * x ^ m := by
      ext m
      rw [norm_mul, normAbs, abs_phiNeg, normAbs,
        abN (nnP hx0 m)]
    rw [heq]
    exact (hasSum_theta3Coeff hx0 hx1).summable
  have hmul := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm ha_norm hp_norm
  rw [hp_has.tsum_eq] at hmul
  have hinner : ∀ n : ℕ,
      (∑ k ∈ rng (n + 1),
        ((inv k : ℝ) * x ^ k) *
          ((phiNeg (n - k) : ℝ) * x ^ (n - k))) =
      if n = 0 then 1 else 0 := by
    intro n
    cases n with
    | zero =>
      simp [inv, phiNeg_zero]
    | succ n =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hfactor : (∑ k ∈ rng (n + 2),
          ((inv k : ℝ) * x ^ k) *
            ((phiNeg (n + 1 - k) : ℝ) * x ^ (n + 1 - k))) =
          (∑ k ∈ rng (n + 2),
            (inv k : ℝ) * (phiNeg (n + 1 - k) : ℝ)) *
            x ^ (n + 1) := by
        rw [sumM]
        refine Finset.sum_congr rfl (λ k hk ↦ ?_)
        have hkn : k ≤ n + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        have hpow : x ^ k * x ^ (n + 1 - k) = x ^ (n + 1) := by
          rw [← pow_add, Nat.add_sub_of_le hkn]
        calc (inv k : ℝ) * x ^ k *
              ((phiNeg (n + 1 - k) : ℝ) * x ^ (n + 1 - k))
            = (inv k : ℝ) * (phiNeg (n + 1 - k) : ℝ) *
                (x ^ k * x ^ (n + 1 - k)) := by ring
          _ = _ := by rw [hpow]
      rw [hfactor]
      have hzero : (∑ k ∈ rng (n + 2),
          (inv k : ℝ) * (phiNeg (n + 1 - k) : ℝ)) = 0 := by
        rw [Finset.sum_range_succ, Nat.sub_self, phiNeg_zero, iOne, mul_one]
        simp only [inv, iNeg, iSum, iMul]
        rw [Fin.sum_univ_eq_sum_range (λ k ↦
          (inv k : ℝ) * (phiNeg (n + 1 - k) : ℝ))]
        ring
      rw [hzero, zero_mul]
  have hrhs : (∑' n : ℕ, ∑ k ∈ rng (n + 1),
      ((inv k : ℝ) * x ^ k) *
        ((phiNeg (n - k) : ℝ) * x ^ (n - k))) = 1 := by
    simp only [hinner, tsum_ite_eq]
  rw [hrhs] at hmul
  have h4pos : 0 < θ4 x := θ4_pos_of_lt_third hx0 hx3
  have hinv : (∑' k : ℕ, (inv k : ℝ) * x ^ k) = 1 / θ4 x := by
    rw [eq_div_iff h4pos.ne']
    exact hmul
  exact ⟨ha_norm, by rw [← hinv]; exact ha_norm.of_norm.hasSum⟩

lemma conv_hasSum {f g : ℕ → ℤ} {x F G : ℝ}
    (hf : Summable (λ n ↦ ‖(f n : ℝ) * x ^ n‖)) (hg : Summable (λ n ↦ ‖(g n : ℝ) * x ^ n‖))
    (hF : HasSum (λ n ↦ (f n : ℝ) * x ^ n) F) (hG : HasSum (λ n ↦ (g n : ℝ) * x ^ n) G) :
    Summable (λ n ↦ ‖(conv f g n : ℝ) * x ^ n‖) ∧
    HasSum (λ n ↦ (conv f g n : ℝ) * x ^ n) (F * G) := by
  have hprod := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf hg
  have hsumm := summable_norm_sum_mul_range_of_summable_norm hf hg
  have hcoef : ∀ n : ℕ, (∑ k ∈ rng (n + 1),
      ((f k : ℝ) * x ^ k) * ((g (n - k) : ℝ) * x ^ (n - k))) = (conv f g n : ℝ) * x ^ n := by
    intro n
    simp only [conv, iSum, iMul, sumM]
    refine Finset.sum_congr rfl (λ k hk ↦ ?_)
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hpow : x ^ k * x ^ (n - k) = x ^ n := by rw [← pow_add, Nat.add_sub_of_le hkn]
    rw [← hpow]
    ring
  simp only [hcoef] at hprod hsumm
  rw [hF.tsum_eq, hG.tsum_eq] at hprod
  exact ⟨hsumm, by rw [hprod]; exact hsumm.of_norm.hasSum⟩

lemma summable_psi {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    Summable (λ k : ℕ => y ^ (k * (k + 1))) := by
  refine sumOfLE (λ k ↦ nnP hy0 _) (λ k ↦ ?_)
    (gsR hy0 hy1)
  exact pwL hy0 hy1.le (by nlinarith)

lemma hasSum_psiSq {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    HasSum (λ n : ℕ => (psiSq n : ℝ) * y ^ n) (∑' k : ℕ, y ^ (k * (k + 1))) := by
  have hinj : Function.Injective (λ k : ℕ => k * (k + 1)) := by
    intro a b hab
    simp only at hab
    rcases lt_trichotomy a b with h | h | h
    · have : a * (a + 1) < b * (b + 1) := Nat.mul_lt_mul'' h (by omega)
      omega
    · exact h
    · have : b * (b + 1) < a * (a + 1) := Nat.mul_lt_mul'' h (by omega)
      omega
  have hsupp : ∀ n ∉ Set.range (λ k : ℕ => k * (k + 1)),
      (psiSq n : ℝ) * y ^ n = 0 := by
    intro n hn
    have : ¬ ∃ k : ℕ, k * (k + 1) = n := λ ⟨k, hk⟩ ↦ hn ⟨k, hk⟩
    simp [psiSq, this]
  rw [← hinj.hasSum_iff hsupp]
  have : ((λ n : ℕ => (psiSq n : ℝ) * y ^ n) ∘ λ k : ℕ => k * (k + 1)) =
      λ k : ℕ => y ^ (k * (k + 1)) := by
    ext k
    simp [psiSq]
  rw [this]
  exact (summable_psi hy0 hy1).hasSum

lemma norm_psi {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    Summable (λ n : ℕ => ‖(psiSq n : ℝ) * y ^ n‖) := by
  refine (hasSum_psiSq hy0 hy1).summable.congr (λ n ↦ ?_)
  have h0 : (0 : ℝ) ≤ (psiSq n : ℝ) := by
    unfold psiSq
    split_ifs <;> norm_num
  rw [normAbs, abN (mul_nonneg h0 (nnP hy0 n))]

lemma θ4_exp_neg_pi_eq_θodd : θ4 (exR (-πR)) = θodd (exR (-πR / 4)) := by
  set r := exR (-πR / 4)
  have hr0 : 0 ≤ r := (exPos _).le
  have hr1 : r < 1 := by
    rw [exLt]
    linarith [piPos]
  have hr4 : r ^ 4 = exR (-πR) := by
    rw [← exNat]; congr 1; ring
  have hr16 : (r ^ 4) ^ 4 = exR (-πR * 4) := by
    rw [← pow_mul, ← exNat]; congr 1; ring
  have hmod : 2 * θ3 ((r ^ 4) ^ 4) = θ3 r := by
    rw [hr16, θ3_exp_eq_tsum 4]
    have h := Real.tsum_exp_neg_mul_int_sq (by norm_num : (0 : ℝ) < 4)
    rw [h]
    have h4half : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [← Real.sqrt_eq_rpow]
      norm_num
    rw [h4half]
    have hrec : ∑' n : ℤ, exR (-πR / 4 * (n : ℝ) ^ 2) = θ3 r := by
      have hr_eq : r = exR (-πR * (1 / 4)) := by
        simp only [r]; congr 1; ring
      rw [hr_eq, θ3_exp_eq_tsum (1 / 4)]
      congr 1; ext n; congr 1; ring
    rw [hrec]
    ring
  have hsplit := θ3_split_parity hr0 hr1
  have hq40 : 0 ≤ r ^ 4 := nnP hr0 4
  have hq41 : r ^ 4 < 1 := by
    rw [hr4, exLt]; linarith [piPos]
  have hadd := θ3_add_θ4 hq40 hq41
  rw [hr4] at hsplit hadd hmod
  linarith


lemma θodd_eq_psi {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    θodd r = 2 * r * ∑' k : ℕ, (r ^ 4) ^ (k * (k + 1)) := by
  have hs := summable_thetaodd hr0 hr1
  have hs1 : Summable (λ n : ℕ => r ^ ((2 * (n : ℤ) + 1).natAbs ^ 2)) :=
    hs.comp_injective Nat.cast_injective
  have hs2 : Summable (λ n : ℕ => r ^ ((2 * (-((n : ℤ) + 1)) + 1).natAbs ^ 2)) :=
    hs.comp_injective (λ a b h ↦ by
      have : ((a : ℤ) + 1) = ((b : ℤ) + 1) := neg_inj.1 h
      exact_mod_cast add_right_cancel this)
  have key : ∀ n : ℕ, r ^ ((2 * n + 1) ^ 2) = r * (r ^ 4) ^ (n * (n + 1)) := by
    intro n
    have hexp : (2 * n + 1) ^ 2 = 4 * (n * (n + 1)) + 1 := by ring
    rw [hexp, pow_succ, pow_mul, mul_comm]
  have e1 : ∀ n : ℕ, r ^ ((2 * (n : ℤ) + 1).natAbs ^ 2) = r * (r ^ 4) ^ (n * (n + 1)) := by
    intro n
    have h : (2 * (n : ℤ) + 1).natAbs = 2 * n + 1 := by
      rw [show (2 * (n : ℤ) + 1) = ((2 * n + 1 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
    rw [h]
    exact key n
  have e2 : ∀ n : ℕ, r ^ ((2 * (-((n : ℤ) + 1)) + 1).natAbs ^ 2) = r * (r ^ 4) ^ (n * (n + 1)) := by
    intro n
    have h : (2 * (-((n : ℤ) + 1)) + 1).natAbs = 2 * n + 1 := by
      rw [show (2 * (-((n : ℤ) + 1)) + 1) = -((2 * n + 1 : ℕ) : ℤ) by push_cast; ring,
        Int.natAbs_neg, Int.natAbs_natCast]
    rw [h]
    exact key n
  have hsplit := tsum_of_nat_of_neg_add_one
    (f := λ n : ℤ => r ^ ((2 * n + 1).natAbs ^ 2)) hs1 hs2
  have hθ : θodd r = ∑' n : ℤ, r ^ ((2 * n + 1).natAbs ^ 2) := rfl
  have h1 : (∑' n : ℕ, r ^ ((2 * (n : ℤ) + 1).natAbs ^ 2)) =
      ∑' n : ℕ, r * (r ^ 4) ^ (n * (n + 1)) := tsum_congr e1
  have h2 : (∑' n : ℕ, r ^ ((2 * (-((n : ℤ) + 1)) + 1).natAbs ^ 2)) =
      ∑' n : ℕ, r * (r ^ 4) ^ (n * (n + 1)) := tsum_congr e2
  rw [hθ, hsplit, h1, h2, tsum_mul_left]
  ring

lemma main_proof :
    HasSum (λ k : ℕ => (A132136 (k + 1) : ℝ) / exR ((k : ℝ) * πR))
      (exR πR) := by
  set x := exR (-πR)
  have hx0 : 0 ≤ x := (exPos _).le
  have hx3 : x < 1 / 3 := expBound.trans (by norm_num)
  have hx1 : x < 1 := hx3.trans (by norm_num)
  obtain ⟨hin, hih⟩ := inv_facts
  have hpn := norm_psi hx0 hx1
  have hph := hasSum_psiSq hx0 hx1
  obtain ⟨n2, h2⟩ := conv_hasSum hpn hpn hph hph
  obtain ⟨n4, h4⟩ := conv_hasSum n2 n2 h2 h2
  obtain ⟨m2, g2⟩ := conv_hasSum hin hin hih hih
  obtain ⟨m4, g4⟩ := conv_hasSum m2 m2 g2 g2
  obtain ⟨-, hc⟩ := conv_hasSum n4 m4 h4 g4
  set P := ∑' k : ℕ, x ^ (k * (k + 1))
  set r := exR (-πR / 4)
  have hr0 : 0 ≤ r := (exPos _).le
  have hr1 : r < 1 := by
    rw [exLt]
    linarith [piPos]
  have hr4 : r ^ 4 = x := by
    rw [← exNat]; congr 1; ring
  have hθ : θ4 x = 2 * r * P := by
    rw [θ4_exp_neg_pi_eq_θodd, θodd_eq_psi hr0 hr1, hr4]
  have h4pos : 0 < θ4 x := θ4_pos_of_lt_third hx0 hx3
  have hrpos : 0 < r := exPos _
  have hP : 0 < P := by
    have : 0 < 2 * r * P := hθ ▸ h4pos
    by_contra h
    have h' : P ≤ 0 := le_of_not_gt h
    nlinarith
  have hval : 16 * (P * P * (P * P) * (1 / θ4 x * (1 / θ4 x) * (1 / θ4 x * (1 / θ4 x)))) =
      exR πR := by
    rw [hθ]
    have hxe : exR πR = 1 / x := by
      simp only [x, exNeg, one_div, inv_inv]
    rw [hxe, ← hr4]
    field_simp
    ring
  have heq_fn : (λ k : ℕ => (A132136 (k + 1) : ℝ) / exR ((k : ℝ) * πR)) =
      λ k : ℕ => 16 * ((conv (conv (conv psiSq psiSq)
        (conv psiSq psiSq)) (conv (conv inv inv)
        (conv inv inv)) k : ℝ) * x ^ k) := by
    ext k
    simp only [A132136, Nat.add_sub_cancel, iMul, Int.cast_ofNat]
    simp only [x, ← exNat, div_eq_mul_inv, ← exNeg]
    rw [show -((k : ℝ) * πR) = (k : ℝ) * -πR by ring]
    ring
  rw [heq_fn, ← hval]
  exact hc.mul_left 16

end NeonProof

theorem OMA.solution : type_of% @OMA.S_oeis_a039661.main :=
  NeonProof.main_proof
