import OMAReductions.R_Green28_green_28_R4_H1_R1

-- Step Green28.green_28.R4.H1.R1.H1: hypothesis H1 of reduction Green28.green_28.R4.H1.R1
-- Credit: @Cube-Oakley
-- H1 := ∀ (P Q : PMF ℤ), P.support.Finite → Q.support.Finite →     ∀ (c : ℝ≥0∞), c ≠ 0 → c ≠ ∞ →     (∀ u ∈ P.support, ∀ v ∈ Q.support, (∑' i, P i * Q (u + v - i)) = c) →     ∀ a b z : ℤ, IsLeast P.support a → IsLeast Q.support b → a + b < z →     z - b ∈ P.support → z - a ∈ Q.support →     (∀ u ∈ P.support, ∀ v ∈ Q.support, u + v < z → P u * Q v = c) →     (∀ u ∈ P.support, ∀ v ∈ Q.support, u + v = z → u = a ∨ v = b) →     P a * Q (z-a) = P (z-b) * Q b → False

/-!
# A tied boundary collision in a uniform convolution is impossible

Read the probability polynomials in reverse order, so the least label
provides the leading term. This avoids needing to locate the greatest
label exactly. Dividing each atom by the mass at its least label makes
the factors monic, and the product has only coefficients zero and one.
-/

-- The polynomial normalization uses Lemma 3 of twinheterodox,
-- "When unfair dice need at least four ways to make one sum".
-- Source: https://hexagonmath.org/pdf/2612.01146v1
open Finset Polynomial
open scoped ENNReal

-- Adapted from the binary polynomial lemmas in MathOverflow 339137.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/df73b7cde6c2fee80b690c672b847dfd7dc5db4b/reductions/Mathoverflow339137.mathoverflow_339137.R2.lean#L757-L802 (via LTS Wiki)
private noncomputable def binaryLift (P : ℝ[X]) : ℤ[X] :=
  ∑ n ∈ P.support, monomial n 1

private theorem binaryLift_coeff (P : ℝ[X]) (n : ℕ) :
    (binaryLift P).coeff n = if n ∈ P.support then 1 else 0 := by
  simp [binaryLift, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]

private theorem binaryLift_map {P : ℝ[X]} (hp : ∀ i, P.coeff i = 0 ∨ P.coeff i = 1) :
    (binaryLift P).map (algebraMap ℤ ℝ) = P := by
  ext n
  rw [Polynomial.coeff_map, binaryLift_coeff]
  by_cases nz : P.coeff n=0
  · simp [Polynomial.mem_support_iff,nz]
  · have eq := (hp n).resolve_left nz
    simp [Polynomial.mem_support_iff,eq]

private theorem factor_integral {P Q : ℝ[X]} (p : P.Monic) (q : Q.Monic)
    (bin : ∀ i, (P*Q).coeff i = 0 ∨ (P*Q).coeff i = 1) (n : ℕ) : IsIntegral ℤ (P.coeff n) := by
  have compatible := binaryLift_map bin
  have liftMonic : (binaryLift (P*Q)).Monic :=
    ((FaithfulSMul.algebraMap_injective ℤ ℝ).monic_map_iff).mpr
      (compatible.symm ▸ p.mul q)
  apply Polynomial.isIntegral_coeff_of_dvd _ _ liftMonic p _ n
  rw [compatible]
  exact dvd_mul_right P Q

private theorem half_not_integral : ¬ IsIntegral ℤ (1/2 : ℝ) := by
  intro h
  let ratToReal : ℚ →ₐ[ℤ] ℝ := IsScalarTower.toAlgHom ℤ ℚ ℝ
  have castHalf : ratToReal (1/2 : ℚ)=(1/2 : ℝ) := by
    norm_num [ratToReal,IsScalarTower.coe_toAlgHom']
  have integralRat : IsIntegral ℤ (1/2 : ℚ) :=
    (isIntegral_algHom_iff ratToReal (FaithfulSMul.algebraMap_injective ℚ ℝ)).mp (castHalf ▸ h)
  obtain ⟨i,eq⟩ := IsIntegrallyClosed.isIntegral_iff.mp integralRat
  change (i : ℚ) = (1/2 : ℚ) at eq
  have double : (2 : ℚ)*(i:ℚ)=1 := by linarith
  have impossible : (2 : ℤ)*i=1 := by exact_mod_cast double
  omega

/-- An integral coefficient of the monic factor is never a rational half. -/
private theorem factor_coefficient_ne_half {P Q : ℝ[X]} (p : P.Monic) (q : Q.Monic)
    (bin : ∀ i, (P*Q).coeff i = 0 ∨ (P*Q).coeff i = 1) (n : ℕ) : P.coeff n ≠ (1/2 : ℝ) := by
  intro half
  have h := factor_integral p q bin n
  rw [half] at h
  exact half_not_integral h

private theorem mass_ne_zero {P : PMF ℤ} {i : ℤ} (hi : i ∈ P.support) :
    (P i).toReal ≠ 0 :=
  ENNReal.toReal_ne_zero.mpr ⟨(P.mem_support_iff i).mp hi, P.apply_ne_top i⟩

/-- A common upper bound can be any integer above the finite support.
This polynomial records the masses starting at the leading term. -/
private noncomputable def weights (P : PMF ℤ) (hp : P.support.Finite) (a A : ℤ) : ℝ[X] :=
  ∑ i ∈ hp.toFinset, monomial (A-i).toNat ((P i).toReal / (P a).toReal)

private theorem weight_coeff {P : PMF ℤ} (hp : P.support.Finite) (a A : ℤ)
    (hA : ∀ i ∈ P.support, i ≤ A) (i : ℤ) (hi : i ∈ P.support) :
    (weights P hp a A).coeff (A-i).toNat = (P i).toReal / (P a).toReal := by
  rw [weights,finsetSum_coeff,sum_eq_single i]
  · simp
  · intro j hj ji
    have := hA j (hp.mem_toFinset.mp hj)
    have := hA i hi
    rw [coeff_monomial,if_neg (by omega)]
  · exact fun h => (h (hp.mem_toFinset.mpr hi)).elim

private theorem weight_monic {P : PMF ℤ} (hp : P.support.Finite) {a A : ℤ}
    (ha : IsLeast P.support a) (hA : ∀ i ∈ P.support, i ≤ A) :
    (weights P hp a A).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one (A-a).toNat
  · unfold weights
    apply natDegree_sum_le_of_forall_le
    intro i hi
    apply (natDegree_monomial_le _).trans
    have h : a ≤ i := ha.2 (hp.mem_toFinset.mp hi)
    omega
  · rw [weight_coeff hp a A hA a ha.1,div_self (mass_ne_zero ha.1)]

/-- Outside the sum of the two supports, every summand vanishes. -/
private theorem digit_sum {P Q : PMF ℤ} {c : ℝ≥0∞}
    (flat : ∀ u ∈ P.support, ∀ v ∈ Q.support, (∑' i, P i * Q (u+v-i)) = c) (t : ℤ) :
    (∑' i, P i * Q (t-i)) = 0 ∨ (∑' i, P i * Q (t-i)) = c := by
  by_cases h : ∃ i ∈ P.support, t-i ∈ Q.support
  · obtain ⟨i,hi,hj⟩ := h
    right
    simpa only [show i+(t-i) = t by omega] using flat i hi (t-i) hj
  · left
    have z (i) : P i * Q (t-i) = 0 := by
      by_cases hi : i ∈ P.support
      · rw [(Q.apply_eq_zero_iff _).mpr (fun hj => h ⟨i,hi,hj⟩),mul_zero]
      · rw [(P.apply_eq_zero_iff _).mpr hi,zero_mul]
    simp only [z,tsum_zero]

/-- Reading the product coefficient requires only a single sum, since
the first label and the target total force the second label. -/
private theorem product_coeff {P Q : PMF ℤ} (hp : P.support.Finite) (hq : Q.support.Finite)
    (a b A B : ℤ) (hA : ∀ i ∈ P.support, i ≤ A) (hB : ∀ i ∈ Q.support, i ≤ B)
    (n : ℕ) :
    let t := A + B - (n:ℤ)
    (weights P hp a A * weights Q hq b B).coeff n =
      (∑' i, P i * Q (t-i)).toReal / ((P a).toReal * (Q b).toReal) := by
  intro t
  have fin (i : ℤ) (_ : i ∈ hp.toFinset) : P i * Q (t-i) ≠ ∞ :=
    ENNReal.mul_ne_top (P.apply_ne_top _) (Q.apply_ne_top _)
  rw [tsum_eq_sum (s := hp.toFinset) (fun i hi => by
    rw [(P.apply_eq_zero_iff i).mpr (mt hp.mem_toFinset.mpr hi),zero_mul]),
    ENNReal.toReal_sum fin, Finset.sum_div]
  rw [weights,weights,Finset.sum_mul,finsetSum_coeff]
  refine sum_congr rfl fun i hi => ?_
  have hi' := hA i (hp.mem_toFinset.mp hi)
  rw [Finset.mul_sum,finsetSum_coeff,sum_eq_single (t-i)]
  · rw [monomial_mul_monomial,coeff_monomial,ENNReal.toReal_mul]
    by_cases hj : t-i ∈ Q.support
    · have hj' := hB _ hj
      rw [if_pos (by unfold t at *; omega),div_mul_div_comm]
    · simp [(Q.apply_eq_zero_iff _).mpr hj]
  · intro j hj ne
    have hj' := hB j (hq.mem_toFinset.mp hj)
    rw [monomial_mul_monomial,coeff_monomial,if_neg (by unfold t at ne; omega)]
  · intro h
    have z : Q (t-i) = 0 := (Q.apply_eq_zero_iff _).mpr (mt hq.mem_toFinset.mpr h)
    simp [z]

private theorem boundary_mass {P Q : PMF ℤ} {a b z : ℤ}
    (lo : a+b < z)
    (boundary : ∀ u ∈ P.support, ∀ v ∈ Q.support, u+v=z → u=a ∨ v=b)
    (tie : P a * Q (z-a) = P (z-b) * Q b) :
    (∑' i, P i * Q (z-i)) = P (z-b) * Q b + P (z-b) * Q b := by
  rw [tsum_eq_sum (s := {a,z-b})]
  · rw [Finset.sum_pair (show a ≠ z-b by omega),tie,show z-(z-b) = b by omega]
  · intro i hi
    by_cases pi : i ∈ P.support
    · have nq : z-i ∉ Q.support := by
        intro qi
        have := boundary i pi (z-i) qi (by omega)
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        omega
      rw [(Q.apply_eq_zero_iff _).mpr nq,mul_zero]
    · rw [(P.apply_eq_zero_iff _).mpr pi,zero_mul]

theorem OMA.solution : OMA.R_Green28_green_28_R4_H1_R1.H1 := by

  intro P Q hp hq c hc ht flat a b z ha hb lo left _ first boundary tie
  obtain ⟨A,hA⟩ := hp.bddAbove
  obtain ⟨B,hB⟩ := hq.bddAbove
  have aBound : ∀ i ∈ P.support, i ≤ A := fun _ h => hA h
  have bBound : ∀ i ∈ Q.support, i ≤ B := fun _ h => hB h
  have atMin : P a * Q b = c := first a ha.1 b hb.1 lo
  have scale : (P a).toReal * (Q b).toReal = c.toReal := by
    rw [← atMin,ENNReal.toReal_mul]
  have bin (n : ℕ) :
      (weights P hp a A * weights Q hq b B).coeff n = 0 ∨
      (weights P hp a A * weights Q hq b B).coeff n = 1 := by
    rw [product_coeff hp hq a b A B aBound bBound n,scale]
    rcases digit_sum flat (A+B-n) with h|h
    · left
      rw [h,ENNReal.toReal_zero,zero_div]
    · right
      rw [h,div_self (ENNReal.toReal_ne_zero.mpr ⟨hc,ht⟩)]
  have total : (∑' i, P i * Q (z-i)) = c := by
    simpa only [show z-b+b = z by omega] using flat (z-b) left b hb.1
  have finite : P (z-b) * Q b ≠ ∞ := ENNReal.mul_ne_top (P.apply_ne_top _) (Q.apply_ne_top _)
  rw [boundary_mass lo boundary tie] at total
  have half := congrArg ENNReal.toReal total
  rw [ENNReal.toReal_add finite finite, ENNReal.toReal_mul] at half
  apply factor_coefficient_ne_half (weight_monic hp ha aBound) (weight_monic hq hb bBound)
    bin (A-(z-b)).toNat
  rw [weight_coeff hp a A aBound _ left]
  apply (div_eq_iff (mass_ne_zero ha.1)).mpr
  apply mul_right_cancel₀ (mass_ne_zero hb.1)
  linarith only [scale,half]
