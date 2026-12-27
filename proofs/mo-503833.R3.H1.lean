import OMAReductions.R_mo_503833_R3

namespace MO503833R3H1

open Polynomial

private lemma char3_add_pow_three {R : Type*} [CommRing R] [CharP R 3] (a b : R) :
    (a + b) ^ 3 = a ^ 3 + b ^ 3 := by
  have h3 : (3 : R) = 0 := CharP.cast_eq_zero R 3
  calc
    (a + b) ^ 3 = a ^ 3 + b ^ 3 + 3 * (a ^ 2 * b + a * b ^ 2) := by ring
    _ = a ^ 3 + b ^ 3 := by rw [h3]; ring

private lemma char3_sub_pow_three {R : Type*} [CommRing R] [CharP R 3] (a b : R) :
    (a - b) ^ 3 = a ^ 3 - b ^ 3 := by
  have h3 : (3 : R) = 0 := CharP.cast_eq_zero R 3
  calc
    (a - b) ^ 3 = a ^ 3 - b ^ 3 - 3 * (a ^ 2 * b - a * b ^ 2) := by ring
    _ = a ^ 3 - b ^ 3 := by rw [h3]; ring

private lemma zmod3_pow_three (a : ZMod 3) : a ^ 3 = a := by
  revert a
  decide

private lemma eval_map_frob {K : Type*} [CommRing K] [CharP K 3]
    (φ : ZMod 3 →+* K) (P : (ZMod 3)[X]) (x : K) :
    (P.map φ).eval (x ^ 3) = ((P.map φ).eval x) ^ 3 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.map_add, eval_add, char3_add_pow_three, hp, hq]
  | monomial n a =>
    simp only [Polynomial.map_monomial, eval_monomial, mul_pow, ← map_pow, zmod3_pow_three,
      ← pow_mul, mul_comm n 3]

private lemma eval_map_frob_iter {K : Type*} [CommRing K] [CharP K 3]
    (φ : ZMod 3 →+* K) (P : (ZMod 3)[X]) (x : K) (hx : (P.map φ).IsRoot x) :
    ∀ k : ℕ, (P.map φ).IsRoot (x ^ (3 ^ k)) := by
  intro k
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    change (P.map φ).eval (x ^ (3 ^ (k + 1))) = 0
    rw [pow_succ, pow_mul, eval_map_frob, ih, zero_pow (by decide)]

private lemma odd_pow_diff_i {K : Type*} [CommRing K] (i : K) (hi : i ^ 2 = -1) (k : ℕ) :
    i ^ k - (-i) ^ k =
      if k % 2 = 1 then 2 * i * (-1 : K) ^ (k / 2) else 0 := by
  by_cases hk : k % 2 = 1
  · rw [if_pos hk]
    have hkeq : k = 2 * (k / 2) + 1 := by omega
    conv_lhs => rw [hkeq]
    rw [pow_succ, pow_succ, pow_mul, pow_mul, neg_sq, hi]
    ring
  · rw [if_neg hk]
    have hkeq : k = 2 * (k / 2) := by omega
    conv_lhs => rw [hkeq]
    rw [pow_mul, pow_mul, neg_sq, sub_self]

private noncomputable def cayleyCoeff (W k : ℕ) : ZMod 3 :=
  if k % 2 = 1 then (W.choose k : ZMod 3) * (-1 : ZMod 3) ^ (k / 2) else 0

private noncomputable def cayleyPoly (W : ℕ) : (ZMod 3)[X] :=
  ∑ k ∈ Finset.range (W + 1), C (cayleyCoeff W k) * X ^ (W - k)

private lemma cayleyPoly_map_eq {K : Type*} [CommRing K]
    (φ : ZMod 3 →+* K) (i : K) (hi : i ^ 2 = -1) (W : ℕ) :
    C (2 * i) * (cayleyPoly W).map φ = (X + C i) ^ W - (X - C i) ^ W := by
  have hplus : (X + C i) ^ W =
      ∑ k ∈ Finset.range (W + 1), C (i ^ k * (W.choose k : K)) * X ^ (W - k) := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, map_natCast]
    ring
  have hminus : (X - C i) ^ W =
      ∑ k ∈ Finset.range (W + 1), C ((-i) ^ k * (W.choose k : K)) * X ^ (W - k) := by
    have hsub : (X - C i : K[X]) = C (-i) + X := by rw [map_neg]; ring
    rw [hsub, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, map_natCast]
    ring
  rw [hplus, hminus, ← Finset.sum_sub_distrib, cayleyPoly, Polynomial.map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, map_X, ← mul_assoc, ← C_mul,
    ← sub_mul, ← map_sub]
  congr 1
  congr 1
  rw [← sub_mul, odd_pow_diff_i i hi k, cayleyCoeff]
  split_ifs with hk
  · rw [map_mul, map_natCast, map_pow, map_neg, map_one]
    ring
  · rw [map_zero, mul_zero, zero_mul]

private lemma cayleyPoly_coeff_top {W : ℕ} (hW : 1 ≤ W) :
    (cayleyPoly W).coeff (W - 1) = (W : ZMod 3) := by
  rw [cayleyPoly, finsetSum_coeff]
  rw [Finset.sum_eq_single 1]
  · simp [cayleyCoeff]
  · intro k hk hne
    rw [Finset.mem_range] at hk
    by_cases hk0 : k = 0
    · simp [hk0, cayleyCoeff]
    · have hlt : W - 1 ≠ W - k := by omega
      simp [coeff_C_mul, coeff_X_pow, hlt]
  · intro h1
    exfalso
    exact h1 (Finset.mem_range.mpr (by omega))

private lemma cayleyPoly_coeff_gt {W d : ℕ} (hd : W - 1 < d) :
    (cayleyPoly W).coeff d = 0 := by
  rw [cayleyPoly, finsetSum_coeff]
  refine Finset.sum_eq_zero fun k hk => ?_
  by_cases hk0 : k = 0
  · simp [hk0, cayleyCoeff]
  · have hne : d ≠ W - k := by omega
    simp [coeff_C_mul, coeff_X_pow, hne]

private lemma cayleyPoly_natDegree {W : ℕ} (hW : 1 ≤ W) (hW3 : (W : ZMod 3) ≠ 0) :
    (cayleyPoly W).natDegree = W - 1 := by
  apply le_antisymm
  · exact natDegree_le_iff_coeff_eq_zero.mpr fun d hd => cayleyPoly_coeff_gt hd
  · apply le_natDegree_of_ne_zero
    rw [cayleyPoly_coeff_top hW]
    exact hW3

private lemma cayley_frob_step {K : Type*} [Field K] [CharP K 3]
    (i : K) (hi : i ^ 2 = -1) (z : K) (hz0 : z ≠ 0) (hz1 : z ^ 3 ≠ 1) (hz2 : (z⁻¹) ^ 3 ≠ 1) :
    (i * (z + 1) * (z - 1)⁻¹) ^ 3 = i * ((z⁻¹) ^ 3 + 1) * ((z⁻¹) ^ 3 - 1)⁻¹ := by
  have hi3 : i ^ 3 = -i := by
    calc i ^ 3 = i ^ 2 * i := by ring
    _ = -i := by rw [hi]; ring
  have h1 : (z + 1) ^ 3 = z ^ 3 + 1 := by
    simpa [one_pow] using char3_add_pow_three z 1
  have h2 : (z - 1) ^ 3 = z ^ 3 - 1 := by
    simpa [one_pow] using char3_sub_pow_three z 1
  have hd1 : z ^ 3 - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have hd2 : (z⁻¹) ^ 3 - 1 ≠ 0 := sub_ne_zero.mpr hz2
  have hmul : z ^ 3 * (z⁻¹) ^ 3 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hz0, one_pow]
  rw [mul_pow, mul_pow, hi3, h1, inv_pow, h2]
  apply mul_right_cancel₀ hd1
  rw [mul_assoc (-i * (z ^ 3 + 1)), inv_mul_cancel₀ hd1, mul_one]
  apply mul_right_cancel₀ hd2
  have hrhs :
      i * ((z⁻¹) ^ 3 + 1) * ((z⁻¹) ^ 3 - 1)⁻¹ * (z ^ 3 - 1) * ((z⁻¹) ^ 3 - 1) =
        i * ((z⁻¹) ^ 3 + 1) * (z ^ 3 - 1) := by
    calc
      i * ((z⁻¹) ^ 3 + 1) * ((z⁻¹) ^ 3 - 1)⁻¹ * (z ^ 3 - 1) * ((z⁻¹) ^ 3 - 1)
          = i * ((z⁻¹) ^ 3 + 1) * (z ^ 3 - 1) * (((z⁻¹) ^ 3 - 1)⁻¹ * ((z⁻¹) ^ 3 - 1)) := by ring
      _ = i * ((z⁻¹) ^ 3 + 1) * (z ^ 3 - 1) := by rw [inv_mul_cancel₀ hd2, mul_one]
  rw [hrhs]
  calc
    -i * (z ^ 3 + 1) * ((z⁻¹) ^ 3 - 1)
        = -i * (z ^ 3 * (z⁻¹) ^ 3 - z ^ 3 + (z⁻¹) ^ 3 - 1) := by ring
    _ = -i * (1 - z ^ 3 + (z⁻¹) ^ 3 - 1) := by rw [hmul]
    _ = i * (z ^ 3 - (z⁻¹) ^ 3) := by ring
    _ = i * (1 - (z⁻¹) ^ 3 + z ^ 3 - 1) := by ring
    _ = i * (z ^ 3 * (z⁻¹) ^ 3 - (z⁻¹) ^ 3 + z ^ 3 - 1) := by rw [hmul]
    _ = i * ((z⁻¹) ^ 3 + 1) * (z ^ 3 - 1) := by ring

private lemma cayley_inj {K : Type*} [Field K] [CharP K 3]
    (i : K) (hi0 : i ≠ 0) {z₁ z₂ : K} (h1 : z₁ ≠ 1) (h2 : z₂ ≠ 1)
    (heq : i * (z₁ + 1) * (z₁ - 1)⁻¹ = i * (z₂ + 1) * (z₂ - 1)⁻¹) : z₁ = z₂ := by
  have htwo : (2 : K) ≠ 0 := by
    intro h
    exact (by decide : ¬ (3 ∣ 2)) ((CharP.cast_eq_zero_iff K 3 2).mp h)
  have hd1 : z₁ - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hd2 : z₂ - 1 ≠ 0 := sub_ne_zero.mpr h2
  have hcancel : (z₁ + 1) * (z₁ - 1)⁻¹ = (z₂ + 1) * (z₂ - 1)⁻¹ := by
    apply mul_left_cancel₀ hi0
    simpa [mul_assoc] using heq
  have hcross : (z₁ + 1) * (z₂ - 1) = (z₂ + 1) * (z₁ - 1) := by
    calc
      (z₁ + 1) * (z₂ - 1)
          = (z₁ + 1) * (z₁ - 1)⁻¹ * (z₁ - 1) * (z₂ - 1) := by
            rw [mul_assoc (z₁ + 1), inv_mul_cancel₀ hd1, mul_one]
      _ = (z₂ + 1) * (z₂ - 1)⁻¹ * (z₁ - 1) * (z₂ - 1) := by rw [hcancel]
      _ = (z₂ + 1) * (z₁ - 1) * ((z₂ - 1)⁻¹ * (z₂ - 1)) := by ring
      _ = (z₂ + 1) * (z₁ - 1) := by rw [inv_mul_cancel₀ hd2, mul_one]
  have h2eq : (2 : K) * (z₂ - z₁) = 0 := by
    linear_combination hcross
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h2eq).resolve_left htwo)).symm

private lemma pow_mod_eq {K : Type*} [Monoid K] {ζ : K} {W : ℕ} (hζW : ζ ^ W = 1) (m : ℕ) :
    ζ ^ m = ζ ^ (m % W) := by
  calc
    ζ ^ m = ζ ^ (W * (m / W) + m % W) := by rw [Nat.div_add_mod]
    _ = (ζ ^ W) ^ (m / W) * ζ ^ (m % W) := by rw [pow_add, pow_mul]
    _ = ζ ^ (m % W) := by rw [hζW, one_pow, one_mul]

private lemma pow_zmod_add {K : Type*} [Monoid K] {ζ : K} {W : ℕ} [NeZero W]
    (hζW : ζ ^ W = 1) (a b : ZMod W) :
    ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
  rw [← pow_add, pow_mod_eq hζW (a.val + b.val)]
  congr 1
  rw [← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

private lemma pow_zmod_neg {K : Type*} [GroupWithZero K] {ζ : K} {W : ℕ} [NeZero W]
    (hζW : ζ ^ W = 1) (a : ZMod W) :
    ζ ^ (-a).val = (ζ ^ a.val)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_zmod_add hζW, neg_add_cancel, ZMod.val_zero, pow_zero]

private lemma pow_zmod_three_mul {K : Type*} [Monoid K] {ζ : K} {W : ℕ} [NeZero W]
    (hζW : ζ ^ W = 1) (a : ZMod W) :
    (ζ ^ a.val) ^ 3 = ζ ^ ((3 : ZMod W) * a).val := by
  rw [← pow_mul, mul_comm a.val 3, pow_mod_eq hζW (3 * a.val)]
  congr 1
  rw [← ZMod.val_natCast, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]

private lemma pow_zmod_eq_one_iff {K : Type*} [Field K] {ζ : K} {W : ℕ} (hW : W.Prime)
    (hζW : ζ ^ W = 1) (hζ1 : ζ ≠ 1) (a : ZMod W) :
    ζ ^ a.val = 1 ↔ a = 0 := by
  have : NeZero W := ⟨hW.ne_zero⟩
  constructor
  · intro h
    have hord : orderOf ζ = W := by
      have hdvd : orderOf ζ ∣ W := orderOf_dvd_of_pow_eq_one hζW
      rcases hW.eq_one_or_self_of_dvd _ hdvd with h1 | hself
      · exact absurd (orderOf_eq_one_iff.mp h1) hζ1
      · exact hself
    have hdvd : W ∣ a.val := by
      have hdvd' : orderOf ζ ∣ a.val := orderOf_dvd_of_pow_eq_one h
      rwa [hord] at hdvd'
    have hlt : a.val < W := ZMod.val_lt a
    have hval0 : a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    exact (ZMod.val_eq_zero a).mp hval0
  · intro h
    rw [h, ZMod.val_zero, pow_zero]

private lemma pow_zmod_inj {K : Type*} [Field K] {ζ : K} {W : ℕ} (hW : W.Prime)
    (hζW : ζ ^ W = 1) (hζ1 : ζ ≠ 1) {a b : ZMod W} (h : ζ ^ a.val = ζ ^ b.val) :
    a = b := by
  have : NeZero W := ⟨hW.ne_zero⟩
  have hζ0 : ζ ≠ 0 := by
    intro h0
    rw [h0, zero_pow hW.ne_zero] at hζW
    exact zero_ne_one hζW
  have hsub : ζ ^ (a - b).val = 1 := by
    rw [sub_eq_add_neg, pow_zmod_add hζW, pow_zmod_neg hζW, h,
      mul_inv_cancel₀ (pow_ne_zero _ hζ0)]
  exact sub_eq_zero.mp ((pow_zmod_eq_one_iff hW hζW hζ1 (a - b)).mp hsub)

private lemma pow_inj_lt_orderOf {F : Type*} [Field F] {u : F} (hu : u ≠ 0)
    {k₁ k₂ : ℕ} (h1 : k₁ < orderOf u) (h2 : k₂ < orderOf u) (heq : u ^ k₁ = u ^ k₂) :
    k₁ = k₂ := by
  have aux : ∀ a b : ℕ, a ≤ b → b < orderOf u → u ^ a = u ^ b → a = b := by
    intro a b hab hb heq'
    have hpow : u ^ (b - a) = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero a hu)
      rw [← pow_add, Nat.add_sub_of_le hab, mul_one, heq']
    have hdvd : orderOf u ∣ b - a := orderOf_dvd_of_pow_eq_one hpow
    have hzero : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    omega
  rcases le_total k₁ k₂ with hle | hle
  · exact aux k₁ k₂ hle h2 heq
  · exact (aux k₂ k₁ hle h1 heq.symm).symm

private theorem cayley_irreducible_of_prime {W : ℕ} (hW : W.Prime) (hW3 : 3 < W)
    (hord : orderOf (-3 : ZMod W) = W - 1) :
    ∃ (i : AlgebraicClosure (ZMod 3)) (G : (ZMod 3)[X]), i ^ 2 = -1 ∧ Irreducible G ∧
      C (2 * i) * G.map (algebraMap (ZMod 3) (AlgebraicClosure (ZMod 3))) =
        (X + C i) ^ W - (X - C i) ^ W := by
  let K := AlgebraicClosure (ZMod 3)
  let φ : ZMod 3 →+* K := algebraMap (ZMod 3) K
  have : CharP K 3 := charP_of_injective_algebraMap (RingHom.injective φ) 3
  have : Fact W.Prime := ⟨hW⟩
  have hW_not_dvd3 : ¬ (3 ∣ W) := by
    intro hdvd
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hW).mp hdvd
    omega
  have hW_zmod3 : (W : ZMod 3) ≠ 0 := by
    intro h
    exact hW_not_dvd3 ((CharP.cast_eq_zero_iff (ZMod 3) 3 W).mp h)
  have h3_zmodW : (3 : ZMod W) ≠ 0 := by
    intro h
    have hdvd : W ∣ 3 := (CharP.cast_eq_zero_iff (ZMod W) W 3).mp h
    have hle : W ≤ 3 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hu0 : (-3 : ZMod W) ≠ 0 := neg_ne_zero.mpr h3_zmodW
  -- Pick i in K with i^2 = -1
  have hPdeg : ((X : K[X]) ^ 2 + 1).degree ≠ 0 := by
    have hnd : ((X : K[X]) ^ 2 + 1).natDegree = 2 := by
      simpa using (natDegree_X_pow_add_C (n := 2) (r := (1 : K)))
    have hne : ((X : K[X]) ^ 2 + 1) ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at hnd
      omega
    rw [degree_eq_natDegree hne, hnd]
    decide
  obtain ⟨i, hi_root⟩ := IsAlgClosed.exists_root ((X : K[X]) ^ 2 + 1) hPdeg
  have hi : i ^ 2 = -1 := by
    have h0 : i ^ 2 + 1 = 0 := by simpa [IsRoot] using hi_root
    exact eq_neg_of_add_eq_zero_left h0
  have hi0 : i ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hi
    exact one_ne_zero (neg_eq_zero.mp hi.symm)
  have h2K : (2 : K) ≠ 0 := by
    intro h
    exact (by decide : ¬ (3 ∣ 2)) ((CharP.cast_eq_zero_iff K 3 2).mp h)
  have h2i0 : (2 * i : K) ≠ 0 := mul_ne_zero h2K hi0
  let G : (ZMod 3)[X] := cayleyPoly W
  have hrel : C (2 * i) * G.map φ = (X + C i) ^ W - (X - C i) ^ W :=
    cayleyPoly_map_eq φ i hi W
  have hGdeg : G.natDegree = W - 1 := cayleyPoly_natDegree (by omega) hW_zmod3
  have hGne : G ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hGdeg
    omega
  refine ⟨i, G, hi, ?_, hrel⟩
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := natDegree_eq_zero_of_isUnit hu
    omega
  · intro A B hAB
    by_cases hAu : IsUnit A
    · exact Or.inl hAu
    · right
      have hAne : A ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hAB
        exact hGne hAB
      have hBne : B ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hAB
        exact hGne hAB
      have hAdeg_pos : 0 < A.natDegree := by
        by_contra hle
        have h0 : A.natDegree = 0 := by omega
        have hAC : A = C (A.coeff 0) := eq_C_of_natDegree_eq_zero h0
        have hc0 : A.coeff 0 ≠ 0 := by
          intro hc
          rw [hc, map_zero] at hAC
          exact hAne hAC
        exact hAu (hAC ▸ isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
      have hAmap_ne : A.map φ ≠ 0 := by
        intro h0
        exact hAne (Polynomial.map_injective φ φ.injective (by simpa using h0))
      have hAmap_deg : (A.map φ).natDegree = A.natDegree :=
        natDegree_map_eq_of_injective φ.injective A
      have hAmap_deg_ne : (A.map φ).degree ≠ 0 := by
        rw [degree_eq_natDegree hAmap_ne, hAmap_deg]
        exact_mod_cast (show A.natDegree ≠ 0 by omega)
      obtain ⟨r, hrA⟩ := IsAlgClosed.exists_root (A.map φ) hAmap_deg_ne
      have hrG : (G.map φ).IsRoot r := by
        change (G.map φ).eval r = 0
        rw [hAB, Polynomial.map_mul, eval_mul, hrA, zero_mul]
      have hpow_eq : (r + i) ^ W = (r - i) ^ W := by
        have h0 : ((X + C i) ^ W - (X - C i) ^ W).eval r = 0 := by
          rw [← hrel, eval_mul, hrG, mul_zero]
        simp only [eval_sub, eval_pow, eval_add, eval_X, eval_C] at h0
        exact sub_eq_zero.mp h0
      have hrmi : r - i ≠ 0 := by
        intro h0
        have hr_eq : r = i := sub_eq_zero.mp h0
        rw [hr_eq, sub_self, zero_pow hW.ne_zero] at hpow_eq
        have h2i : (2 * i) ^ W = 0 := by
          simpa [two_mul] using hpow_eq
        exact pow_ne_zero W h2i0 h2i
      let ζ : K := (r + i) * (r - i)⁻¹
      have hζW : ζ ^ W = 1 := by
        dsimp only [ζ]
        rw [mul_pow, inv_pow, hpow_eq, mul_inv_cancel₀ (pow_ne_zero W hrmi)]
      have hζ0 : ζ ≠ 0 := by
        intro h0
        rw [h0, zero_pow hW.ne_zero] at hζW
        exact zero_ne_one hζW
      have hζ1 : ζ ≠ 1 := by
        intro h1
        have hmul : r + i = r - i := by
          have := congrArg (fun x => x * (r - i)) h1
          dsimp only [ζ] at this
          rwa [mul_assoc, inv_mul_cancel₀ hrmi, mul_one, one_mul] at this
        have : 2 * i = 0 := by linear_combination hmul
        exact h2i0 this
      have hr_cayley : r = i * (ζ + 1) * (ζ - 1)⁻¹ := by
        have hζr : ζ * (r - i) = r + i := by
          dsimp only [ζ]
          rw [mul_assoc, inv_mul_cancel₀ hrmi, mul_one]
        have hlin : r * (ζ - 1) = i * (ζ + 1) := by linear_combination hζr
        calc
          r = r * (ζ - 1) * (ζ - 1)⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hζ1), mul_one]
          _ = i * (ζ + 1) * (ζ - 1)⁻¹ := by rw [hlin]
      let u : ZMod W := -3
      have hpow_ne0 : ∀ k : ℕ, u ^ k ≠ 0 := fun k => pow_ne_zero k hu0
      have hζ_uk_ne1 : ∀ k : ℕ, ζ ^ (u ^ k).val ≠ 1 := fun k =>
        mt (pow_zmod_eq_one_iff hW hζW hζ1 (u ^ k)).mp (hpow_ne0 k)
      have hiter : ∀ k : ℕ, r ^ (3 ^ k) =
          i * (ζ ^ (u ^ k).val + 1) * (ζ ^ (u ^ k).val - 1)⁻¹ := by
        intro k
        induction k with
        | zero =>
          have h1val : (1 : ZMod W).val = 1 := by
            rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          simpa [pow_zero, h1val] using hr_cayley
        | succ k ih =>
          rw [pow_succ, pow_mul, ih]
          set z : K := ζ ^ (u ^ k).val
          have hz0 : z ≠ 0 := pow_ne_zero _ hζ0
          have hz3_eq : z ^ 3 = ζ ^ ((3 : ZMod W) * u ^ k).val :=
            pow_zmod_three_mul hζW (u ^ k)
          have h3uk_ne0 : (3 : ZMod W) * u ^ k ≠ 0 := mul_ne_zero h3_zmodW (hpow_ne0 k)
          have hz3_ne1 : z ^ 3 ≠ 1 := by
            rw [hz3_eq]
            exact mt (pow_zmod_eq_one_iff hW hζW hζ1 _).mp h3uk_ne0
          have hzinv3_eq : (z⁻¹) ^ 3 = ζ ^ (u ^ (k + 1)).val := by
            rw [inv_pow, hz3_eq, ← pow_zmod_neg hζW]
            congr 2
            change -((3 : ZMod W) * u ^ k) = u ^ (k + 1)
            rw [pow_succ']
            change -((3 : ZMod W) * u ^ k) = (-3 : ZMod W) * u ^ k
            ring
          have hzinv3_ne1 : (z⁻¹) ^ 3 ≠ 1 := by
            rw [hzinv3_eq]
            exact hζ_uk_ne1 (k + 1)
          rw [cayley_frob_step i hi z hz0 hz3_ne1 hzinv3_ne1, hzinv3_eq]
      let f : ℕ → K := fun k => r ^ (3 ^ k)
      have hfinj : Set.InjOn f (Finset.range (W - 1) : Set ℕ) := by
        intro k₁ hk₁ k₂ hk₂ hfeq
        simp only [Finset.coe_range, Set.mem_Iio] at hk₁ hk₂
        dsimp only [f] at hfeq
        rw [hiter k₁, hiter k₂] at hfeq
        have hζeq : ζ ^ (u ^ k₁).val = ζ ^ (u ^ k₂).val :=
          cayley_inj i hi0 (hζ_uk_ne1 k₁) (hζ_uk_ne1 k₂) hfeq
        have hueq : u ^ k₁ = u ^ k₂ := pow_zmod_inj hW hζW hζ1 hζeq
        exact pow_inj_lt_orderOf hu0 (hord.symm ▸ hk₁) (hord.symm ▸ hk₂) hueq
      classical
      let S : Finset K := (Finset.range (W - 1)).image f
      have hScard : S.card = W - 1 := by
        rw [Finset.card_image_of_injOn hfinj, Finset.card_range]
      have hSsub : S ⊆ (A.map φ).roots.toFinset := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
        rw [Multiset.mem_toFinset, mem_roots hAmap_ne]
        exact eval_map_frob_iter φ A r hrA k
      have hAle : W - 1 ≤ A.natDegree := by
        calc
          W - 1 = S.card := hScard.symm
          _ ≤ (A.map φ).roots.toFinset.card := Finset.card_le_card hSsub
          _ ≤ (A.map φ).roots.card := Multiset.toFinset_card_le _
          _ ≤ (A.map φ).natDegree := card_roots' _
          _ = A.natDegree := hAmap_deg
      have hGsum : W - 1 = A.natDegree + B.natDegree := by
        rw [← hGdeg, hAB, natDegree_mul hAne hBne]
      have hBdeg0 : B.natDegree = 0 := by omega
      have hBC : B = C (B.coeff 0) := eq_C_of_natDegree_eq_zero hBdeg0
      have hBc0 : B.coeff 0 ≠ 0 := by
        intro hc
        rw [hc, map_zero] at hBC
        exact hBne hBC
      exact hBC ▸ isUnit_C.mpr (isUnit_iff_ne_zero.mpr hBc0)

end MO503833R3H1

theorem OMA.solution : OMA.R_mo_503833_R3.H1 := by
  intro p hp hp3 W hW hord
  have hp5 : 5 ≤ p := by
    by_contra hlt
    have hp4 : p = 4 := by omega
    rw [hp4] at hp
    exact absurd hp (by decide)
  have h2p : 32 ≤ 2 ^ p := by
    calc
      32 = 2 ^ 5 := by decide
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp5
  have hW3 : 3 < W := by
    change 3 < (2 ^ p + 1) / 3
    omega
  exact MO503833R3H1.cayley_irreducible_of_prime hW hW3 hord
