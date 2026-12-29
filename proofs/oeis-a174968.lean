import OMAStatements.S_oeis_a174968
-- oeis-a174968: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

-- Problem: A208850, Sum_{k>=0} a(k) / exp(k Pi) for phi(q^2) / phi(-q).
-- The theta-function lemmas are those of the merged proof of oeis-a004405 (by @sobrien032):
-- theta_3(e^-pi)^2 = sqrt 2 * theta_4(e^-pi)^2 and theta_3^2 + theta_4^2 = 2 theta_3(q^2)^2
-- give theta_3(e^-2pi) / theta_4(e^-pi) = sqrt((1 + sqrt 2) / 2); its majorant argument for a
-- reciprocal series, run with |phiNeg| = theta3Coeff, sums 1 / theta_4.
namespace NeonProof

open MeasureTheory Filter Topology
open OMA.S_oeis_a174968
open scoped Real
open Sum (inl inr)
open Real renaming norm_eq_abs → normAbs, exp → expR, sqrt → sqrtR, exp_nat_mul → expNat
open OMA.S_oeis_a174968 renaming theta3Coeff → θ₃
open Finset renaming range → rng
open Summable renaming of_nonneg_of_le → byComp

alias convSum := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
alias mulSum := tsum_mul_tsum_of_summable_norm
alias geom := summable_geometric_of_lt_one
alias powAnti := pow_le_pow_of_le_one
alias absPos := abs_of_nonneg
alias powPos := pow_nonneg
alias prodPos := mul_nonneg
alias sqPos := sq_nonneg

/- Part 1: Theta functions and algebraic/modular identities -/

def q0 (n : ℤ) : ℝ := if n % 2 = 0 then 1 else -1

lemma q1 (m n : ℤ) : q0 (m + n) = q0 m * q0 n := by
  unfold q0
  split_ifs <;> first | omega | norm_num

lemma q2 (m n : ℤ) : q0 (m - n) = q0 m * q0 n := by
  unfold q0
  split_ifs <;> first | omega | norm_num

lemma q3 (n : ℤ) : q0 (-n) = q0 n := by
  unfold q0
  split_ifs <;> first | omega | norm_num

lemma q4 (k : ℤ) : q0 (2 * k) = 1 := by
  unfold q0
  split_ifs <;> first | omega | norm_num

lemma q5 (k : ℤ) : q0 (2 * k + 1) = -1 := by
  unfold q0
  split_ifs <;> first | omega | norm_num

lemma q6 : q0 0 = 1 := by
  simp [q0]

lemma q7 (n : ℤ) : |q0 n| = 1 := by
  unfold q0
  split_ifs <;> norm_num

noncomputable def θ3 (q : ℝ) : ℝ := ∑' n : ℤ, q ^ (n.natAbs ^ 2)

noncomputable def θ4 (q : ℝ) : ℝ := ∑' n : ℤ, q0 n * q ^ (n.natAbs ^ 2)

noncomputable def θodd (q : ℝ) : ℝ := ∑' n : ℤ, q ^ ((2 * n + 1).natAbs ^ 2)

def q8 : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun
    | inl (j, k) => (j + k, j - k)
    | inr (j, k) => (j + k + 1, j - k)
  invFun p :=
    if (p.1 + p.2) % 2 = 0 then
      inl ((p.1 + p.2) / 2, (p.1 - p.2) / 2)
    else
      inr ((p.1 + p.2 - 1) / 2, (p.1 - p.2 - 1) / 2)
  left_inv x := by
    rcases x with ⟨j, k⟩ | ⟨j, k⟩ <;> simp only <;> split_ifs <;>
      first | (congr 1; ext <;> omega) | omega
  right_inv p := by
    rcases p with ⟨m, n⟩
    simp only
    split_ifs <;> dsimp <;> ext <;> omega

def q9 : ℤ ⊕ ℤ ≃ ℤ where
  toFun
    | inl k => 2 * k
    | inr k => 2 * k + 1
  invFun n :=
    if n % 2 = 0 then inl (n / 2) else inr ((n - 1) / 2)
  left_inv x := by
    rcases x with k | k <;> simp only <;> split_ifs <;>
      first | omega | (congr 1; omega)
  right_inv n := by
    simp only
    split_ifs <;> dsimp <;> omega

def q10 : Unit ⊕ (ℕ ⊕ ℕ) ≃ ℤ where
  toFun
    | inl () => 0
    | inr (inl k) => (k : ℤ) + 1
    | inr (inr k) => -((k : ℤ) + 1)
  invFun n :=
    if n = 0 then inl ()
    else if 0 < n then inr (inl (n.natAbs - 1))
    else inr (inr (n.natAbs - 1))
  left_inv x := by
    rcases x with ⟨⟩ | (k | k) <;> simp only <;> split_ifs <;>
      first | rfl | omega
  right_inv n := by
    simp only
    split_ifs <;> dsimp <;> omega

lemma q11 (j k : ℤ) :
    (j + k).natAbs ^ 2 + (j - k).natAbs ^ 2 = 2 * (j.natAbs ^ 2 + k.natAbs ^ 2) := by
  zify
  simp only [sq_abs]
  ring

lemma q12 (j k : ℤ) :
    2 * ((j + k + 1).natAbs ^ 2 + (j - k).natAbs ^ 2) =
      (2 * j + 1).natAbs ^ 2 + (2 * k + 1).natAbs ^ 2 := by
  zify
  simp only [sq_abs]
  ring

lemma q13 (k : ℤ) : (2 * k).natAbs ^ 2 = 4 * k.natAbs ^ 2 := by
  zify
  simp only [sq_abs]
  ring

lemma q14 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (λ n : ℤ => q ^ n.natAbs) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · simpa using geom hq0 hq1
  · simpa using geom hq0 hq1

lemma q15 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (λ n : ℤ => q ^ (n.natAbs ^ 2)) := by
  refine byComp (λ n ↦ powPos hq0 _) (λ n ↦ ?_)
    (q14 hq0 hq1)
  exact powAnti hq0 hq1.le (Nat.le_self_pow (by decide) n.natAbs)

lemma q16 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (λ n : ℤ => ‖q ^ (n.natAbs ^ 2)‖) := by
  simpa [normAbs, absPos hq0] using q15 hq0 hq1

lemma q17 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (λ n : ℤ => ‖q0 n * q ^ (n.natAbs ^ 2)‖) := by
  have h : (λ n : ℤ => ‖q0 n * q ^ (n.natAbs ^ 2)‖) = λ n : ℤ => q ^ (n.natAbs ^ 2) := by
    ext n
    rw [normAbs, abs_mul, q7, one_mul, absPos (powPos hq0 _)]
  rw [h]
  exact q15 hq0 hq1

lemma q18 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (λ n : ℤ => q0 n * q ^ (n.natAbs ^ 2)) :=
  (q17 hq0 hq1).of_norm

lemma q19 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (λ n : ℤ => q ^ ((2 * n + 1).natAbs ^ 2)) := by
  refine byComp (λ n ↦ powPos hq0 _) (λ n ↦ ?_)
    (q14 hq0 hq1)
  have hle : n.natAbs ≤ (2 * n + 1).natAbs ^ 2 := by
    have h1 : n.natAbs ≤ (2 * n + 1).natAbs := by omega
    exact h1.trans (Nat.le_self_pow (by decide) _)
  exact powAnti hq0 hq1.le hle

lemma q20 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (λ n : ℤ => ‖q ^ ((2 * n + 1).natAbs ^ 2)‖) := by
  simpa [normAbs, absPos hq0] using q19 hq0 hq1

lemma q21 {α β γ : Type*} (e : α ⊕ β ≃ γ) {f : γ → ℝ} (hf : Summable f) :
    ∑' c : γ, f c = (∑' a : α, f (e (inl a))) + (∑' b : β, f (e (inr b))) := by
  rw [← e.tsum_eq f]
  have hf' : Summable (λ x : α ⊕ β => f (e x)) := e.summable_iff.2 hf
  have hL : Summable (λ a : α => f (e (inl a))) := hf'.comp_injective Sum.inl_injective
  have hR : Summable (λ b : β => f (e (inr b))) := hf'.comp_injective Sum.inr_injective
  let gL : α ⊕ β → ℝ := λ x ↦ match x with | inl a => f (e (inl a)) | inr _ => 0
  let gR : α ⊕ β → ℝ := λ x ↦ match x with | inl _ => 0 | inr b => f (e (inr b))
  have hgL : HasSum gL (∑' a : α, f (e (inl a))) := by
    refine (Sum.inl_injective.hasSum_iff ?_).1 hL.hasSum
    rintro (a | b) hx
    · exact absurd ⟨a, rfl⟩ hx
    · rfl
  have hgR : HasSum gR (∑' b : β, f (e (inr b))) := by
    refine (Sum.inr_injective.hasSum_iff ?_).1 hR.hasSum
    rintro (a | b) hx
    · rfl
    · exact absurd ⟨b, rfl⟩ hx
  have hadd : HasSum (λ x : α ⊕ β => f (e x))
      ((∑' a : α, f (e (inl a))) + (∑' b : β, f (e (inr b)))) := by
    have heq : (λ x : α ⊕ β => f (e x)) = λ x ↦ gL x + gR x := by
      ext (a | b) <;> simp [gL, gR]
    rw [heq]
    exact hgL.add hgR
  exact hadd.tsum_eq

lemma q22 {f : ℤ → ℝ} (hf : Summable f) (heven : ∀ n, f (-n) = f n) :
    ∑' n : ℤ, f n = f 0 + 2 * ∑' k : ℕ, f ((k : ℤ) + 1) := by
  rw [q21 q10 hf]
  have hf' : Summable (λ x : Unit ⊕ (ℕ ⊕ ℕ) => f (q10 x)) :=
    q10.summable_iff.2 hf
  have hsum_in : Summable (λ x : ℕ ⊕ ℕ => f (q10 (inr x))) :=
    hf'.comp_injective Sum.inr_injective
  have h0 : ∑' u : Unit, f (q10 (inl u)) = f 0 := by
    rw [tsum_fintype]
    simp [q10]
  rw [h0, q21 (Equiv.refl (ℕ ⊕ ℕ)) hsum_in]
  have hEq : (λ k : ℕ => f (q10 (inr (Equiv.refl (ℕ ⊕ ℕ) (inr k))))) =
      λ k : ℕ => f ((k : ℤ) + 1) := by
    ext k
    change f (-((k : ℤ) + 1)) = f ((k : ℤ) + 1)
    exact heven _
  have hEqL : (λ k : ℕ => f (q10 (inr (Equiv.refl (ℕ ⊕ ℕ) (inl k))))) =
      λ k : ℕ => f ((k : ℤ) + 1) := rfl
  rw [hEq, hEqL]
  ring

lemma θ3_eq_one_add_two_tsum {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    θ3 q = 1 + 2 * ∑' k : ℕ, q ^ ((k + 1) ^ 2) := by
  unfold θ3
  rw [q22 (q15 hq0 hq1) (λ n ↦ by simp)]
  simp only [Int.natAbs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, pow_zero]
  have h : (λ k : ℕ => q ^ (((k : ℤ) + 1).natAbs ^ 2)) = λ k : ℕ => q ^ ((k + 1) ^ 2) := by
    ext k
    have hk : ((k : ℤ) + 1).natAbs = k + 1 := by omega
    rw [hk]
  rw [h]

lemma θ4_eq_one_add_two_tsum {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    θ4 q = 1 + 2 * ∑' k : ℕ, q0 ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2) := by
  unfold θ4
  rw [q22 (q18 hq0 hq1) (λ n ↦ by simp [q3])]
  simp only [q6, Int.natAbs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    pow_zero, mul_one]
  have h : (λ k : ℕ => q0 ((k : ℤ) + 1) * q ^ (((k : ℤ) + 1).natAbs ^ 2)) =
      λ k : ℕ => q0 ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2) := by
    ext k
    have hk : ((k : ℤ) + 1).natAbs = k + 1 := by omega
    rw [hk]
  rw [h]

lemma q23 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑' k : ℕ, q ^ ((k + 1) ^ 2) ≤ q / (1 - q) := by
  have hgeom : Summable (λ k : ℕ => q * q ^ k) :=
    (geom hq0 hq1).mul_left q
  have hsq : Summable (λ k : ℕ => q ^ ((k + 1) ^ 2)) := by
    refine byComp (λ k ↦ powPos hq0 _) (λ k ↦ ?_) hgeom
    rw [← pow_succ']
    exact powAnti hq0 hq1.le (Nat.le_self_pow (by decide) (k + 1))
  calc ∑' k : ℕ, q ^ ((k + 1) ^ 2)
      ≤ ∑' k : ℕ, q * q ^ k := by
        refine hsq.tsum_le_tsum (λ k ↦ ?_) hgeom
        rw [← pow_succ']
        exact powAnti hq0 hq1.le (Nat.le_self_pow (by decide) (k + 1))
    _ = q * ∑' k : ℕ, q ^ k := tsum_mul_left
    _ = q * (1 - q)⁻¹ := by rw [tsum_geometric_of_lt_one hq0 hq1]
    _ = q / (1 - q) := by ring

lemma q24θ3 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) : 1 ≤ θ3 q := by
  rw [θ3_eq_one_add_two_tsum hq0 hq1]
  have hnn : 0 ≤ ∑' k : ℕ, q ^ ((k + 1) ^ 2) :=
    tsum_nonneg (λ k ↦ powPos hq0 _)
  linarith

lemma θ3_le_bound {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    θ3 q ≤ 1 + 2 * (q / (1 - q)) := by
  rw [θ3_eq_one_add_two_tsum hq0 hq1]
  linarith [q23 hq0 hq1]

lemma q25θ4_sub_one_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    |θ4 q - 1| ≤ 2 * (q / (1 - q)) := by
  rw [θ4_eq_one_add_two_tsum hq0 hq1]
  have h1 : 1 + 2 * ∑' k : ℕ, q0 ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2) - 1 =
      2 * ∑' k : ℕ, q0 ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2) := by ring
  rw [h1, abs_mul, absPos (by norm_num : (0 : ℝ) ≤ 2)]
  have hsq : Summable (λ k : ℕ => q ^ ((k + 1) ^ 2)) := by
    refine byComp (λ k ↦ powPos hq0 _) (λ k ↦ ?_)
      ((geom hq0 hq1).mul_left q)
    rw [← pow_succ']
    exact powAnti hq0 hq1.le (Nat.le_self_pow (by decide) (k + 1))
  have hnorm : Summable (λ k : ℕ => ‖q0 ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2)‖) := by
    have heq : (λ k : ℕ => ‖q0 ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2)‖) =
        λ k : ℕ => q ^ ((k + 1) ^ 2) := by
      ext k
      rw [normAbs, abs_mul, q7, one_mul, absPos (powPos hq0 _)]
    rw [heq]
    exact hsq
  have habs : |∑' k : ℕ, q0 ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2)| ≤
      ∑' k : ℕ, q ^ ((k + 1) ^ 2) := by
    have hle := norm_tsum_le_tsum_norm hnorm
    rw [normAbs] at hle
    refine hle.trans_eq ?_
    congr 1
    ext k
    rw [normAbs, abs_mul, q7, one_mul, absPos (powPos hq0 _)]
  linarith [q23 hq0 hq1]

lemma θ4_pos_of_lt_third {q : ℝ} (hq0 : 0 ≤ q) (hq3 : q < 1 / 3) : 0 < θ4 q := by
  have hq1 : q < 1 := by linarith
  have h := (abs_le.1 (q25θ4_sub_one_le hq0 hq1)).1
  have hfrac : 2 * (q / (1 - q)) < 1 := by
    rw [mul_div_assoc', div_lt_one (by linarith)]
    linarith
  linarith

lemma q26 {F : ℤ × ℤ → ℝ} (hF : Summable F) :
    ∑' p : ℤ × ℤ, F p =
      (∑' p : ℤ × ℤ, F (p.1 + p.2, p.1 - p.2)) +
      (∑' p : ℤ × ℤ, F (p.1 + p.2 + 1, p.1 - p.2)) :=
  q21 q8 hF

lemma q27 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (λ p : ℤ × ℤ => q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)) := by
  have h := (q15 hq0 hq1).mul_of_nonneg (q15 hq0 hq1)
    (λ _ ↦ powPos hq0 _) (λ _ ↦ powPos hq0 _)
  simpa [pow_add] using h

lemma q28 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (λ p : ℤ × ℤ => q0 (p.1 + p.2) * q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)) := by
  refine Summable.of_norm ?_
  have heq : (λ p : ℤ × ℤ => ‖q0 (p.1 + p.2) * q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)‖) =
      λ p : ℤ × ℤ => q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
    ext p
    rw [normAbs, abs_mul, q7, one_mul, absPos (powPos hq0 _)]
  rw [heq]
  exact q27 hq0 hq1

lemma θ3_sq_eq_tsum {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    θ3 q ^ 2 = ∑' p : ℤ × ℤ, q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
  rw [sq, θ3, mulSum (q16 hq0 hq1)
    (q16 hq0 hq1)]
  congr 1; ext p; rw [pow_add]

lemma θ4_sq_eq_tsum {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    θ4 q ^ 2 = ∑' p : ℤ × ℤ, q0 (p.1 + p.2) * q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
  rw [sq, θ4, mulSum (q17 hq0 hq1)
    (q17 hq0 hq1)]
  congr 1; ext p; rw [q1, pow_add]; ring

lemma θodd_sq_eq_tsum {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    θodd q ^ 2 = ∑' p : ℤ × ℤ, q ^ ((2 * p.1 + 1).natAbs ^ 2 + (2 * p.2 + 1).natAbs ^ 2) := by
  rw [sq, θodd, mulSum (q20 hq0 hq1)
    (q20 hq0 hq1)]
  congr 1; ext p; rw [pow_add]

lemma θ3_sq_add_θ4_sq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    θ3 q ^ 2 + θ4 q ^ 2 = 2 * θ3 (q ^ 2) ^ 2 := by
  rw [θ3_sq_eq_tsum hq0 hq1, θ4_sq_eq_tsum hq0 hq1]
  rw [← (q27 hq0 hq1).tsum_add (q28 hq0 hq1)]
  have hsum : Summable (λ p : ℤ × ℤ =>
      q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) +
      q0 (p.1 + p.2) * q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)) :=
    (q27 hq0 hq1).add (q28 hq0 hq1)
  rw [q26 hsum]
  have hodd : (λ p : ℤ × ℤ =>
      q ^ ((p.1 + p.2 + 1).natAbs ^ 2 + (p.1 - p.2).natAbs ^ 2) +
      q0 (p.1 + p.2 + 1 + (p.1 - p.2)) *
        q ^ ((p.1 + p.2 + 1).natAbs ^ 2 + (p.1 - p.2).natAbs ^ 2)) = λ _ ↦ 0 := by
    ext ⟨j, k⟩
    have h2 : j + k + 1 + (j - k) = 2 * j + 1 := by ring
    rw [h2, q5]
    ring
  rw [hodd, tsum_zero, add_zero]
  have hq20 : 0 ≤ q ^ 2 := sqPos q
  have hq21 : q ^ 2 < 1 := by nlinarith
  rw [θ3_sq_eq_tsum hq20 hq21, ← tsum_mul_left]
  congr 1
  ext ⟨j, k⟩
  have h2 : j + k + (j - k) = 2 * j := by ring
  rw [h2, q4, q11, pow_mul]
  ring

lemma θ3_sq_sub_θ4_sq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    θ3 (r ^ 2) ^ 2 - θ4 (r ^ 2) ^ 2 = 2 * θodd r ^ 2 := by
  have hq0 : 0 ≤ r ^ 2 := sqPos r
  have hq1 : r ^ 2 < 1 := by nlinarith
  rw [θ3_sq_eq_tsum hq0 hq1, θ4_sq_eq_tsum hq0 hq1]
  rw [← (q27 hq0 hq1).tsum_sub (q28 hq0 hq1)]
  have hsum : Summable (λ p : ℤ × ℤ =>
      (r ^ 2) ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) -
      q0 (p.1 + p.2) * (r ^ 2) ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)) :=
    (q27 hq0 hq1).sub (q28 hq0 hq1)
  rw [q26 hsum]
  have heven : (λ p : ℤ × ℤ =>
      (r ^ 2) ^ ((p.1 + p.2).natAbs ^ 2 + (p.1 - p.2).natAbs ^ 2) -
      q0 (p.1 + p.2 + (p.1 - p.2)) *
        (r ^ 2) ^ ((p.1 + p.2).natAbs ^ 2 + (p.1 - p.2).natAbs ^ 2)) = λ _ ↦ 0 := by
    ext ⟨j, k⟩
    have h2 : j + k + (j - k) = 2 * j := by ring
    rw [h2, q4]
    ring
  rw [heven, tsum_zero, zero_add, θodd_sq_eq_tsum hr0 hr1, ← tsum_mul_left]
  congr 1
  ext ⟨j, k⟩
  have h2 : j + k + 1 + (j - k) = 2 * j + 1 := by ring
  rw [h2, q5, ← pow_mul, q12]
  ring

lemma θ3_mul_θ4 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    θ3 q * θ4 q = θ4 (q ^ 2) ^ 2 := by
  have h1 : θ3 q * θ4 q =
      ∑' p : ℤ × ℤ, q0 p.2 * q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
    rw [θ3, θ4, mulSum (q16 hq0 hq1)
      (q17 hq0 hq1)]
    congr 1; ext p; rw [pow_add]; ring
  have h2 : θ4 q * θ3 q =
      ∑' p : ℤ × ℤ, q0 p.1 * q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
    rw [θ4, θ3, mulSum (q17 hq0 hq1)
      (q16 hq0 hq1)]
    congr 1; ext p; rw [pow_add]; ring
  have hs1 : Summable (λ p : ℤ × ℤ => q0 p.2 * q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)) := by
    refine Summable.of_norm ?_
    have heq : (λ p : ℤ × ℤ => ‖q0 p.2 * q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)‖) =
        λ p : ℤ × ℤ => q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
      ext p
      rw [normAbs, abs_mul, q7, one_mul, absPos (powPos hq0 _)]
    rw [heq]; exact q27 hq0 hq1
  have hs2 : Summable (λ p : ℤ × ℤ => q0 p.1 * q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)) := by
    refine Summable.of_norm ?_
    have heq : (λ p : ℤ × ℤ => ‖q0 p.1 * q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)‖) =
        λ p : ℤ × ℤ => q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
      ext p
      rw [normAbs, abs_mul, q7, one_mul, absPos (powPos hq0 _)]
    rw [heq]; exact q27 hq0 hq1
  have hdouble : 2 * (θ3 q * θ4 q) = 2 * θ4 (q ^ 2) ^ 2 := by
    have hadd : 2 * (θ3 q * θ4 q) = θ3 q * θ4 q + θ4 q * θ3 q := by ring
    rw [hadd, h1, h2, ← hs1.tsum_add hs2, q26 (hs1.add hs2)]
    have hodd : (λ p : ℤ × ℤ =>
        q0 (p.1 - p.2) * q ^ ((p.1 + p.2 + 1).natAbs ^ 2 + (p.1 - p.2).natAbs ^ 2) +
        q0 (p.1 + p.2 + 1) * q ^ ((p.1 + p.2 + 1).natAbs ^ 2 + (p.1 - p.2).natAbs ^ 2)) =
        λ _ ↦ 0 := by
      ext ⟨j, k⟩
      have hsgn : q0 (j + k + 1) = -q0 (j - k) := by
        rw [q1, q1, q2]
        have : q0 1 = -1 := by simp [q0]
        rw [this]; ring
      rw [hsgn]; ring
    rw [hodd, tsum_zero, add_zero]
    have hq20 : 0 ≤ q ^ 2 := sqPos q
    have hq21 : q ^ 2 < 1 := by nlinarith
    rw [θ4_sq_eq_tsum hq20 hq21, ← tsum_mul_left]
    congr 1
    ext ⟨j, k⟩
    rw [q2, q1, q11, pow_mul]
    ring
  linarith

lemma θ3_split_parity {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    θ3 r = θ3 (r ^ 4) + θodd r := by
  unfold θ3 θodd
  rw [q21 q9 (q15 hr0 hr1)]
  congr 1
  congr 1
  ext k
  change r ^ ((2 * k).natAbs ^ 2) = (r ^ 4) ^ (k.natAbs ^ 2)
  rw [q13, pow_mul]

lemma θ3_add_θ4 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    θ3 q + θ4 q = 2 * θ3 (q ^ 4) := by
  unfold θ3 θ4
  rw [← (q15 hq0 hq1).tsum_add (q18 hq0 hq1)]
  have hsum : Summable (λ n : ℤ => q ^ (n.natAbs ^ 2) + q0 n * q ^ (n.natAbs ^ 2)) :=
    (q15 hq0 hq1).add (q18 hq0 hq1)
  rw [q21 q9 hsum]
  have hodd : (λ k : ℤ =>
      q ^ ((q9 (inr k)).natAbs ^ 2) +
        q0 (q9 (inr k)) * q ^ ((q9 (inr k)).natAbs ^ 2)) =
      λ _ ↦ 0 := by
    ext k
    change q ^ ((2 * k + 1).natAbs ^ 2) + q0 (2 * k + 1) * q ^ ((2 * k + 1).natAbs ^ 2) = 0
    rw [q5]; ring
  rw [hodd, tsum_zero, add_zero, ← tsum_mul_left]
  congr 1
  ext k
  change q ^ ((2 * k).natAbs ^ 2) + q0 (2 * k) * q ^ ((2 * k).natAbs ^ 2) =
    2 * (q ^ 4) ^ (k.natAbs ^ 2)
  rw [q4, q13, pow_mul]
  ring

lemma θ3_exp_eq_tsum (a : ℝ) :
    θ3 (expR (-π * a)) = ∑' n : ℤ, expR (-π * a * (n : ℝ) ^ 2) := by
  unfold θ3
  congr 1
  ext n
  rw [← expNat]
  congr 1
  have hn : ((n.natAbs ^ 2 : ℕ) : ℝ) = (n : ℝ) ^ 2 := by
    rw [Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs]
  rw [hn]
  ring

lemma q29 : expR (-π) < 1 / 20 := by
  have hpi : (3 : ℝ) < π := Real.pi_gt_three
  have he : (2.718 : ℝ) < expR 1 := by linarith [Real.exp_one_gt_d9]
  have h3 : (20 : ℝ) < expR 3 := by
    have heq : expR 3 = expR 1 ^ 3 := by
      rw [← expNat]; norm_num
    rw [heq]
    nlinarith [sqPos (expR 1 - 2.718)]
  have hlt : (20 : ℝ) < expR π := h3.trans (Real.exp_lt_exp.2 hpi)
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  simpa using hlt

lemma θ3_exp_neg_pi_sq_eq_sqrt_two_mul_θ4 :
    θ3 (expR (-π)) ^ 2 = sqrtR 2 * θ4 (expR (-π)) ^ 2 := by
  set r := expR (-π / 4)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith [Real.pi_pos]
  have hr4 : r ^ 4 = expR (-π) := by
    rw [← expNat]; congr 1; ring
  have hr16 : (r ^ 4) ^ 4 = expR (-π * 4) := by
    rw [← pow_mul, ← expNat]; congr 1; ring
  have hmod : 2 * θ3 ((r ^ 4) ^ 4) = θ3 r := by
    rw [hr16, θ3_exp_eq_tsum 4]
    have h := Real.tsum_exp_neg_mul_int_sq (by norm_num : (0 : ℝ) < 4)
    rw [h]
    have h4half : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [← Real.sqrt_eq_rpow]
      norm_num
    rw [h4half]
    have hrec : ∑' n : ℤ, expR (-π / 4 * (n : ℝ) ^ 2) = θ3 r := by
      have hr_eq : r = expR (-π * (1 / 4)) := by
        simp only [r]; congr 1; ring
      rw [hr_eq, θ3_exp_eq_tsum (1 / 4)]
      congr 1; ext n; congr 1; ring
    rw [hrec]
    ring
  have h4eq_odd : θ4 (expR (-π)) = θodd r := by
    have hsplit := θ3_split_parity hr0 hr1
    have hq40 : 0 ≤ r ^ 4 := powPos hr0 4
    have hq41 : r ^ 4 < 1 := by
      rw [hr4, Real.exp_lt_one_iff]; linarith [Real.pi_pos]
    have hadd := θ3_add_θ4 hq40 hq41
    rw [hr4] at hsplit hadd hmod
    linarith
  have hq0 : 0 ≤ r ^ 2 := sqPos r
  have hq1 : r ^ 2 < 1 := by nlinarith
  have hsum := θ3_sq_add_θ4_sq hq0 hq1
  have hdiff := θ3_sq_sub_θ4_sq hr0 hr1
  have hprod := θ3_mul_θ4 hq0 hq1
  have hq2 : (r ^ 2) ^ 2 = expR (-π) := by rw [← pow_mul]; exact hr4
  rw [hq2] at hsum hprod
  set A := θ3 (r ^ 2) ^ 2
  set B := θ4 (r ^ 2) ^ 2
  have hAB : (θ4 (expR (-π)) ^ 2) ^ 2 = A * B := by
    rw [← hprod]; ring
  have hdiff2 : (θ4 (expR (-π)) ^ 2) ^ 2 = ((A - B) / 2) ^ 2 := by
    rw [h4eq_odd]
    have : θodd r ^ 2 = (A - B) / 2 := by linarith
    rw [this]
  have hsq : (θ3 (expR (-π)) ^ 2) ^ 2 =
      (sqrtR 2 * θ4 (expR (-π)) ^ 2) ^ 2 := by
    have hA_plus_B : θ3 (expR (-π)) ^ 2 = (A + B) / 2 := by linarith
    rw [hA_plus_B, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have h4AB : ((A - B) / 2) ^ 2 = A * B := by linarith
    have halg : ((A + B) / 2) ^ 2 = ((A - B) / 2) ^ 2 + A * B := by ring
    linarith
  have hnonneg1 : 0 ≤ θ3 (expR (-π)) ^ 2 := sqPos _
  have hnonneg2 : 0 ≤ sqrtR 2 * θ4 (expR (-π)) ^ 2 :=
    prodPos (Real.sqrt_nonneg _) (sqPos _)
  exact (sq_eq_sq₀ hnonneg1 hnonneg2).1 hsq

/- Part 2: AGM integral and evaluation via the Beta/Gamma integral -/

noncomputable def q30 (a b : ℝ) : ℝ :=
  ∫ t : ℝ, (sqrtR ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2)))⁻¹

lemma q31 (n : ℕ) : (0 : ℤ) ≤ θ₃ n := by
  unfold θ₃
  split_ifs <;> norm_num

lemma q32 : θ₃ 0 = 1 := by
  simp [θ₃]

lemma q33 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (λ n : ℕ => (θ₃ n : ℝ) * q ^ n) (θ3 q) := by
  set f : ℕ → ℝ := λ n ↦ (θ₃ n : ℝ) * q ^ n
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
    simp [f, θ₃, hn0, hnsq]
  rw [← hsq_inj.hasSum_iff hsupport]
  have hcomp : (f ∘ λ k : ℕ => k ^ 2) = λ k : ℕ => if k = 0 then 1 else 2 * q ^ (k ^ 2) := by
    ext k
    cases k with
    | zero => simp [f, q32]
    | succ k =>
      have hsq : IsSquare ((k + 1) ^ 2) := ⟨k + 1, by ring⟩
      simp [f, θ₃, hsq]
  rw [hcomp]
  have hsumm : Summable (λ k : ℕ => q ^ ((k + 1) ^ 2)) := by
    refine byComp (λ k ↦ powPos hq0 _) (λ k ↦ ?_)
      ((geom hq0 hq1).mul_left q)
    rw [← pow_succ']
    exact powAnti hq0 hq1.le (Nat.le_self_pow (by decide) (k + 1))
  have hhs : HasSum (λ k : ℕ => 2 * q ^ ((k + 1) ^ 2)) (2 * ∑' k : ℕ, q ^ ((k + 1) ^ 2)) :=
    (hsumm.hasSum).mul_left 2
  rw [θ3_eq_one_add_two_tsum hq0 hq1]
  rw [← hasSum_nat_add_iff' 1]
  simpa using hhs

noncomputable def q34 : ℕ → ℝ
  | 0 => 1
  | n + 1 => ∑ k : Fin (n + 1), q34 k.1 * (θ₃ (n + 1 - k.1) : ℝ)

lemma q35 (m : ℕ) :
    |(phiNeg m : ℝ)| = (θ₃ m : ℝ) := by
  have h0 : (0 : ℝ) ≤ (θ₃ m : ℝ) := by
    exact_mod_cast q31 m
  simp only [phiNeg, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, absPos h0]

lemma q36 (n : ℕ) :
    0 ≤ q34 n ∧ |(inv n : ℝ)| ≤ q34 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      simp [q34, inv]
    | succ n =>
      constructor
      · simp only [q34]
        refine Finset.sum_nonneg (λ k _ ↦ ?_)
        exact prodPos (ih k.1 k.2).1 (by exact_mod_cast q31 _)
      · simp only [q34, inv, Int.cast_neg, Int.cast_sum, Int.cast_mul, abs_neg]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum (λ k _ ↦ ?_)
        have hr4 : (0 : ℝ) ≤ (θ₃ (n + 1 - k.1) : ℝ) := by
          exact_mod_cast q31 _
        rw [abs_mul, q35]
        exact mul_le_mul_of_nonneg_right (ih k.1 k.2).2 hr4

lemma θ3_exp_neg_pi_lt_two : θ3 (expR (-π)) < 2 := by
  set x := expR (-π)
  have hx0 : 0 ≤ x := (Real.exp_pos _).le
  have hx20 : x < 1 / 20 := q29
  have hx1 : x < 1 := hx20.trans (by norm_num)
  have hle : θ3 x ≤ 1 + 2 * (x / (1 - x)) := θ3_le_bound hx0 hx1
  have hfrac : x / (1 - x) < 1 / 19 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  linarith

lemma q37 :
    Summable (λ n : ℕ => ‖(inv n : ℝ) * expR (-π) ^ n‖) := by
  set x := expR (-π)
  have hx0 : 0 ≤ x := (Real.exp_pos _).le
  have hx1 : x < 1 := q29.trans (by norm_num)
  have hr4_has : HasSum (λ n : ℕ => (θ₃ n : ℝ) * x ^ n) (θ3 x) :=
    q33 hx0 hx1
  have hr4_shift : HasSum (λ m : ℕ => (θ₃ (m + 1) : ℝ) * x ^ (m + 1))
      (θ3 x - 1) := by
    have h := (hasSum_nat_add_iff' 1).2 hr4_has
    simp only [Finset.sum_range_one, q32, Int.cast_one, pow_zero, mul_one] at h
    simpa [add_comm] using h
  set P := θ3 x - 1
  have hP0 : 0 ≤ P := by
    have h1 := q24θ3 hx0 hx1
    linarith
  have hP1 : P < 1 := by linarith [θ3_exp_neg_pi_lt_two]
  have hb_summ : Summable (λ n : ℕ => q34 n * x ^ n) := by
    refine summable_of_sum_range_le
      (λ n ↦ prodPos (q36 n).1 (powPos hx0 n))
      (c := (1 - P)⁻¹) (λ N ↦ ?_)
    cases N with
    | zero =>
      simp only [Finset.sum_range_zero]
      exact inv_nonneg.2 (by linarith)
    | succ N =>
      set S := ∑ n ∈ rng (N + 1), q34 n * x ^ n
      have hS_split : S = 1 + ∑ n ∈ rng N, q34 (n + 1) * x ^ (n + 1) := by
        simp only [S, Finset.sum_range_succ']
        simp only [q34, pow_zero, mul_one]
        ring
      have hdouble : ∑ n ∈ rng N, q34 (n + 1) * x ^ (n + 1) ≤ S * P := by
        let f k := q34 k * x ^ k
        let g (k : ℕ) := (θ₃ (k+1) : ℝ) * x ^ (k+1)
        have hf k : 0 ≤ f k := prodPos (q36 k).1 (powPos hx0 k)
        have hg k : 0 ≤ g k := prodPos (by exact_mod_cast q31 _) (powPos hx0 _)
        have e (n : ℕ) : q34 (n+1) * x ^ (n+1) =
            ∑ k ∈ rng (n+1), f k * g (n-k) := by
          simp only [q34]
          rw [Fin.sum_univ_eq_sum_range (λ k ↦ q34 k * (θ₃ (n+1-k) : ℝ)),
            Finset.sum_mul]
          refine Finset.sum_congr rfl (λ k hk ↦ ?_)
          have := Finset.mem_range.mp hk
          simp only [f,g,show n-k+1=n+1-k by omega]
          rw [mul_mul_mul_comm (q34 k) (x ^ k), ← pow_add, Nat.add_sub_of_le (by omega)]
        rw [Finset.sum_congr rfl (λ n _ ↦ e n), Finset.sum_range_diag_flip N (λ k j ↦ f k * g j)]
        refine le_trans (b := (∑ k ∈ rng N, f k) * P) ?_ ?_
        · rw [Finset.sum_mul]
          refine Finset.sum_le_sum λ k _ ↦ ?_
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (hf k)
          rw [← hr4_shift.tsum_eq]
          exact hr4_shift.summable.sum_le_tsum _ (λ i _ ↦ hg i)
        · exact mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ N))
              (λ k _ _ ↦ hf k)) hP0
      rw [← one_div, le_div_iff₀ (by linarith : 0 < 1-P)]
      linarith
  refine byComp (λ n ↦ norm_nonneg _) (λ n ↦ ?_) hb_summ
  rw [normAbs, abs_mul, absPos (powPos hx0 n)]
  exact mul_le_mul_of_nonneg_right (q36 n).2 (powPos hx0 n)

lemma q38 (k : ℕ) : ((-1 : ℝ)) ^ (k ^ 2) = q0 (k : ℤ) := by
  rcases Nat.even_or_odd k with h | h
  · rw [(Nat.even_pow.2 ⟨h, by norm_num⟩).neg_one_pow]
    have ⟨j, hj⟩ := h
    have e : (k : ℤ) = 2 * (j : ℤ) := by omega
    rw [e, q4]
  · rw [(Odd.pow h : Odd (k ^ 2)).neg_one_pow]
    have ⟨j, hj⟩ := h
    have e : (k : ℤ) = 2 * (j : ℤ) + 1 := by omega
    rw [e, q5]

lemma q39 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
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
    simp [f, phiNeg, θ₃, hn0, hnsq]
  rw [← hsq_inj.hasSum_iff hsupport]
  have hcomp : (f ∘ λ k : ℕ => k ^ 2) =
      λ k : ℕ => if k = 0 then 1 else 2 * (q0 (k : ℤ) * q ^ (k ^ 2)) := by
    ext k
    cases k with
    | zero => simp [f, phiNeg, q32]
    | succ k =>
      have hsq : IsSquare ((k + 1) ^ 2) := ⟨k + 1, by ring⟩
      have hs := q38 (k + 1)
      simp only [f, Function.comp, phiNeg, θ₃,
        if_neg (show (k + 1) ^ 2 ≠ 0 by positivity), if_pos hsq, Int.cast_mul, Int.cast_pow,
        Int.cast_neg, Int.cast_one, Int.cast_ofNat, if_neg (show k + 1 ≠ 0 by omega), hs]
      ring
  rw [hcomp]
  have h0 : Summable (λ k : ℕ => q ^ ((k + 1) ^ 2)) := by
    refine byComp (λ k ↦ powPos hq0 _) (λ k ↦ ?_)
      ((geom hq0 hq1).mul_left q)
    rw [← pow_succ']
    exact powAnti hq0 hq1.le (Nat.le_self_pow (by decide) (k + 1))
  have hsumm : Summable (λ k : ℕ => q0 ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2)) := by
    refine Summable.of_norm ?_
    refine h0.congr (λ k ↦ ?_)
    rw [norm_mul, normAbs, q7, one_mul, normAbs,
      absPos (powPos hq0 _)]
  have hhs : HasSum (λ k : ℕ => 2 * (q0 ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2)))
      (2 * ∑' k : ℕ, q0 ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2)) :=
    (hsumm.hasSum).mul_left 2
  rw [θ4_eq_one_add_two_tsum hq0 hq1]
  rw [← hasSum_nat_add_iff' 1]
  simpa using hhs

lemma q40 : phiNeg 0 = 1 := by
  simp [phiNeg, q32]

lemma q41 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (λ n : ℕ => (phiSq n : ℝ) * x ^ n) (θ3 (x ^ 2)) := by
  have h := q33 (q := x ^ 2) (by positivity) (by nlinarith)
  have hinj : Function.Injective (λ m : ℕ => 2 * m) := λ a b hab ↦ by simp at hab; omega
  have hsupp : ∀ n, n ∉ Set.range (λ m : ℕ => 2 * m) →
      (phiSq n : ℝ) * x ^ n = 0 := by
    intro n hn
    have hodd : n % 2 ≠ 0 := λ h0 ↦ hn ⟨n / 2, by show 2 * (n / 2) = n; omega⟩
    simp [phiSq, hodd]
  rw [← hinj.hasSum_iff hsupp]
  convert h using 1
  ext m
  simp only [Function.comp, phiSq]
  rw [if_pos (by omega), show 2 * m / 2 = m by omega, pow_mul]

lemma q42 :
    HasSum (λ k : ℕ => (A131126 k : ℝ) / expR ((k : ℝ) * π))
      ((1 + sqrtR 2) / 2) := by
  set x := expR (-π)
  have hx0 : 0 ≤ x := (Real.exp_pos _).le
  have hx1 : x < 1 := q29.trans (by norm_num)
  have hx3 : x < 1 / 3 := q29.trans (by norm_num)
  -- the series of 1 / theta_4
  have ha_norm : Summable (λ k : ℕ => ‖(inv k : ℝ) * x ^ k‖) :=
    q37
  have hp_has : HasSum (λ m : ℕ => (phiNeg m : ℝ) * x ^ m) (θ4 x) :=
    q39 hx0 hx1
  have hp_norm : Summable (λ m : ℕ => ‖(phiNeg m : ℝ) * x ^ m‖) := by
    have heq : (λ m : ℕ => ‖(phiNeg m : ℝ) * x ^ m‖) =
        λ m ↦ (θ₃ m : ℝ) * x ^ m := by
      ext m
      rw [norm_mul, normAbs, q35, normAbs,
        absPos (powPos hx0 m)]
    rw [heq]
    exact (q33 hx0 hx1).summable
  have hmul := convSum ha_norm hp_norm
  rw [hp_has.tsum_eq] at hmul
  have conv (a b : ℕ → ℤ) (n : ℕ) :
      (∑ k ∈ rng (n+1), ((a k : ℝ) * x ^ k) * ((b (n-k) : ℝ) * x ^ (n-k))) =
      ((∑ k ∈ rng (n+1), a k * b (n-k) : ℤ) : ℝ) * x ^ n := by
    simp only [Int.cast_sum, Int.cast_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (λ k hk ↦ ?_)
    rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  have hinner : ∀ n : ℕ,
      (∑ k ∈ rng (n + 1),
        ((inv k : ℝ) * x ^ k) *
          ((phiNeg (n - k) : ℝ) * x ^ (n - k))) =
      if n = 0 then 1 else 0 := by
    intro n
    cases n with
    | zero =>
      simp [inv, q40]
    | succ n =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [conv inv phiNeg]
      push_cast
      have hzero : (∑ k ∈ rng (n + 2),
          (inv k : ℝ) * (phiNeg (n + 1 - k) : ℝ)) = 0 := by
        rw [Finset.sum_range_succ, Nat.sub_self, q40, Int.cast_one, mul_one]
        simp only [inv, Int.cast_neg, Int.cast_sum, Int.cast_mul]
        rw [Fin.sum_univ_eq_sum_range (λ k ↦
          (inv k : ℝ) * (phiNeg (n + 1 - k) : ℝ))]
        ring
      rw [hzero, zero_mul]
  simp only [hinner, tsum_ite_eq] at hmul
  have h4pos : 0 < θ4 x := θ4_pos_of_lt_third hx0 hx3
  have hinv : (∑' k : ℕ, (inv k : ℝ) * x ^ k) = 1 / θ4 x := by
    rw [eq_div_iff h4pos.ne']
    exact hmul
  -- the series of theta_3(q^2), and the product
  have hs_has := q41 hx0 hx1
  have hs_norm : Summable (λ m : ℕ => ‖(phiSq m : ℝ) * x ^ m‖) := by
    refine hs_has.summable.congr (λ m ↦ ?_)
    have h0 : (0 : ℝ) ≤ (phiSq m : ℝ) := by
      unfold phiSq
      split_ifs
      · exact_mod_cast q31 _
      · norm_num
    rw [norm_mul, normAbs, absPos h0, normAbs,
      absPos (powPos hx0 m)]
  have hprod := convSum hs_norm ha_norm
  have hprod_summ := summable_norm_sum_mul_range_of_summable_norm hs_norm ha_norm
  have hcoef : ∀ n : ℕ, (∑ k ∈ rng (n + 1),
      ((phiSq k : ℝ) * x ^ k) *
        ((inv (n - k) : ℝ) * x ^ (n - k))) =
      (A208850 n : ℝ) * x ^ n := conv phiSq inv
  simp only [hcoef] at hprod hprod_summ
  rw [hs_has.tsum_eq, hinv] at hprod
  have ha_has : HasSum (λ n : ℕ => (A208850 n : ℝ) * x ^ n)
      (θ3 (x ^ 2) * (1 / θ4 x)) := by
    rw [hprod]
    exact hprod_summ.of_norm.hasSum
  -- the square of the series
  have hsq := convSum hprod_summ hprod_summ
  have hsq_summ := summable_norm_sum_mul_range_of_summable_norm hprod_summ hprod_summ
  have hcoef2 : ∀ n : ℕ, (∑ k ∈ rng (n + 1),
      ((A208850 k : ℝ) * x ^ k) *
        ((A208850 (n - k) : ℝ) * x ^ (n - k))) =
      (A131126 n : ℝ) * x ^ n := conv A208850 A208850
  simp only [hcoef2] at hsq hsq_summ
  rw [ha_has.tsum_eq] at hsq
  have hb_has : HasSum (λ n : ℕ => (A131126 n : ℝ) * x ^ n)
      ((θ3 (x ^ 2) * (1 / θ4 x)) * (θ3 (x ^ 2) * (1 / θ4 x))) := by
    rw [hsq]
    exact hsq_summ.of_norm.hasSum
  have hG : (θ3 (x ^ 2) * (1 / θ4 x)) * (θ3 (x ^ 2) * (1 / θ4 x)) = (1 + sqrtR 2) / 2 := by
    have hsq2 := θ3_exp_neg_pi_sq_eq_sqrt_two_mul_θ4
    have hadd := θ3_sq_add_θ4_sq hx0 hx1
    have h3sq : θ3 (x ^ 2) ^ 2 = θ4 x ^ 2 * (sqrtR 2 + 1) / 2 := by
      have : θ3 x ^ 2 = sqrtR 2 * θ4 x ^ 2 := hsq2
      nlinarith [hadd, this]
    have e : (θ3 (x ^ 2) * (1 / θ4 x)) * (θ3 (x ^ 2) * (1 / θ4 x)) =
        θ3 (x ^ 2) ^ 2 / θ4 x ^ 2 := by
      field_simp
    rw [e, h3sq]
    field_simp
    ring
  have heq_fn : (λ k : ℕ => (A131126 k : ℝ) / expR ((k : ℝ) * π)) =
      λ k : ℕ => (A131126 k : ℝ) * x ^ k := by
    ext k
    simp only [x, ← expNat, div_eq_mul_inv, ← Real.exp_neg]
    congr 2
    ring
  rw [heq_fn, ← hG]
  exact hb_has

end NeonProof

theorem OMA.solution : type_of% @OMA.S_oeis_a174968.main :=
  NeonProof.q42
