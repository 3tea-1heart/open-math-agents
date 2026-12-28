import OMAReductions.R_Irrational_irrational_e_to_e_R1_H2_R1_H2_R1
import Mathlib

/-!
# Lindemann-Weierstrass Theorem for n = 2

Self-contained Hermite-Lindemann proof that Q-linearly independent algebraic
complex numbers have algebraically independent exponentials over Q.
-/

namespace OMA.P_Irrational_irrational_e_to_e_R1_H2_R1_H2_R1_H1

open Polynomial Finset

/- ### Part 1: Algebraic integers fixed by Gal(L/ℚ) lie in ℤ -/

private lemma isIntegral_prod {L : Type*} [CommRing L] {ι : Type*}
    (s : Finset ι) {f : ι → L} (hf : ∀ i ∈ s, IsIntegral ℤ (f i)) :
    IsIntegral ℤ (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isIntegral_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma isIntegral_sum {L : Type*} [CommRing L] {ι : Type*}
    (s : Finset ι) {f : ι → L} (hf : ∀ i ∈ s, IsIntegral ℤ (f i)) :
    IsIntegral ℤ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isIntegral_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma fixed_isIntegral_eq_intCast {L : Type*} [Field L] [Algebra ℚ L]
    [FiniteDimensional ℚ L] [IsGalois ℚ L] {x : L}
    (hfix : ∀ σ : L ≃ₐ[ℚ] L, σ x = x) (hint : IsIntegral ℤ x) :
    ∃ n : ℤ, x = (n : L) := by
  have hx_fixed : x ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[ℚ] L)) := by
    intro ⟨σ, _⟩
    exact hfix σ
  rw [IsGalois.fixedField_top] at hx_fixed
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hx_fixed
  have hint_q : IsIntegral ℤ q :=
    (isIntegral_algebraMap_iff (algebraMap ℚ L).injective).mp hint
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_q
  refine ⟨n, ?_⟩
  rw [← hn]
  simp

private lemma exists_nat_mul_isIntegral {L : Type*} [Field L] [Algebra ℚ L]
    {x : L} (hx : IsAlgebraic ℚ x) :
    ∃ d : ℕ, 0 < d ∧ IsIntegral ℤ ((d : L) * x) := by
  have hintQ : IsIntegral ℚ x := hx.isIntegral
  let g : Polynomial ℚ := minpoly ℚ x
  have hg_ne : g ≠ 0 := minpoly.ne_zero hintQ
  have hg_eval : Polynomial.aeval x g = 0 := minpoly.aeval ℚ x
  let D : ℕ := ∏ i ∈ g.support, (g.coeff i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => (g.coeff i).pos
  let h : Polynomial ℤ :=
    ∑ i ∈ g.support, Polynomial.monomial i ((g.coeff i).num * ((D / (g.coeff i).den : ℕ) : ℤ))
  have hh_map : h.map (algebraMap ℤ ℚ) = Polynomial.C (D : ℚ) * g := by
    ext k
    simp only [h, Polynomial.coeff_map, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Polynomial.coeff_C_mul]
    rw [Finset.sum_ite_eq']
    by_cases hk : k ∈ g.support
    · simp only [hk, ↓reduceIte]
      have hdvd : (g.coeff k).den ∣ D := Finset.dvd_prod_of_mem _ hk
      have hden_ne : ((g.coeff k).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (g.coeff k).pos.ne'
      change (((g.coeff k).num * ((D / (g.coeff k).den : ℕ) : ℤ) : ℤ) : ℚ) = (D : ℚ) * g.coeff k
      rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hdvd hden_ne, ← mul_div_assoc,
        mul_comm ((g.coeff k).num : ℚ) (D : ℚ), mul_div_assoc, Rat.num_div_den]
    · simp only [hk, ↓reduceIte, Polynomial.notMem_support_iff.mp hk, mul_zero, map_zero]
  have hh_ne : h ≠ 0 := by
    intro h0
    have h1 := congrArg (Polynomial.map (algebraMap ℤ ℚ)) h0
    rw [hh_map, Polynomial.map_zero] at h1
    have hC : Polynomial.C (D : ℚ) ≠ 0 :=
      Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr hD_pos.ne')
    exact (mul_ne_zero hC hg_ne) h1
  have hh_aeval : Polynomial.aeval x h = 0 := by
    have hcomp : Polynomial.aeval x h = Polynomial.aeval x (h.map (algebraMap ℤ ℚ)) := by
      rw [Polynomial.aeval_map_algebraMap]
    rw [hcomp, hh_map, map_mul, hg_eval, mul_zero]
  have hlc_ne : h.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hh_ne
  have hint_lc : IsIntegral ℤ ((h.leadingCoeff : L) * x) := by
    have hmul : IsIntegral ℤ (algebraMap ℤ L h.leadingCoeff * x) :=
      (algebraMap ℤ L).isIntegralElem_leadingCoeff_mul h x (by rwa [← Polynomial.aeval_def])
    simpa only [eq_intCast] using hmul
  refine ⟨h.leadingCoeff.natAbs, Int.natAbs_pos.mpr hlc_ne, ?_⟩
  rcases Int.natAbs_eq h.leadingCoeff with heq | heq
  · have hcast : (h.leadingCoeff.natAbs : L) = (h.leadingCoeff : L) := by
      rw [← Int.cast_natCast, ← heq]
    rw [hcast]
    exact hint_lc
  · have hcast : (h.leadingCoeff.natAbs : L) = -(h.leadingCoeff : L) := by
      have hneg : (h.leadingCoeff.natAbs : ℤ) = -h.leadingCoeff := by omega
      rw [← Int.cast_natCast, hneg, Int.cast_neg]
    rw [hcast, neg_mul]
    exact hint_lc.neg

private lemma prod_add_mul_sub_prod {L : Type*} [CommRing L] {ι : Type*}
    (s : Finset ι) (p : L) (hp : IsIntegral ℤ p) (u v : ι → L)
    (hu : ∀ i ∈ s, IsIntegral ℤ (u i)) (hv : ∀ i ∈ s, IsIntegral ℤ (v i)) :
    ∃ W : L, IsIntegral ℤ W ∧ (∏ i ∈ s, (u i + p * v i)) = (∏ i ∈ s, u i) + p * W := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact ⟨0, isIntegral_zero, by simp⟩
  | @insert a s ha ih =>
    have hu' : ∀ i ∈ s, IsIntegral ℤ (u i) := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have hv' : ∀ i ∈ s, IsIntegral ℤ (v i) := fun i hi => hv i (Finset.mem_insert_of_mem hi)
    obtain ⟨W, hW, hEq⟩ := ih hu' hv'
    have hua : IsIntegral ℤ (u a) := hu a (Finset.mem_insert_self a s)
    have hva : IsIntegral ℤ (v a) := hv a (Finset.mem_insert_self a s)
    have hprod_u : IsIntegral ℤ (∏ i ∈ s, u i) := isIntegral_prod s hu'
    refine ⟨u a * W + v a * (∏ i ∈ s, u i) + p * (v a * W),
      ((hua.mul hW).add (hva.mul hprod_u)).add (hp.mul (hva.mul hW)), ?_⟩
    rw [Finset.prod_insert ha, Finset.prod_insert ha, hEq]
    ring

/- ### Part 2: Polynomial derivatives and FTC integral identity -/

private lemma poly_sum_deriv_sub {R : Type*} [CommRing R] (P : Polynomial R) (N : ℕ)
    (hN : P.natDegree < N) :
    (∑ k ∈ Finset.range N, derivative^[k] P) -
      derivative (∑ k ∈ Finset.range N, derivative^[k] P) = P := by
  cases N with
  | zero => omega
  | succ M =>
    rw [map_sum]
    have hshift :
        ∑ k ∈ Finset.range (M + 1), derivative (derivative^[k] P) =
        ∑ k ∈ Finset.range (M + 1), derivative^[k + 1] P := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Function.iterate_succ_apply']
    rw [hshift, Finset.sum_range_succ (fun k => derivative^[k + 1] P) M]
    have hzero : derivative^[M + 1] P = 0 := Polynomial.iterate_derivative_eq_zero hN
    rw [hzero, add_zero, Finset.sum_range_succ' (fun k => derivative^[k] P) M]
    simp

private lemma hasDerivAt_eval_ofReal_mul (F : Polynomial ℂ) (β : ℂ) (u : ℝ) :
    HasDerivAt (fun t : ℝ => F.eval ((t : ℂ) * β)) (F.derivative.eval ((u : ℂ) * β) * β) u := by
  have hu : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) u := by
    have h := (hasDerivAt_id u).ofReal_comp
    simpa using h
  have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * β) β u := by
    simpa using hu.mul_const β
  induction F using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    have h := ihP.add ihQ
    have hfun : (fun t : ℝ => (P + Q).eval ((t : ℂ) * β)) =
        (fun t : ℝ => P.eval ((t : ℂ) * β)) + (fun t : ℝ => Q.eval ((t : ℂ) * β)) := by
      ext t
      exact Polynomial.eval_add
    rw [hfun, Polynomial.derivative_add, Polynomial.eval_add, add_mul]
    exact h
  | monomial n a =>
    have hpow : HasDerivAt (fun t : ℝ => ((t : ℂ) * β) ^ n)
        ((n : ℂ) * ((u : ℂ) * β) ^ (n - 1) * β) u := h2.pow n
    have hmul := hpow.const_mul a
    simpa [Polynomial.eval_monomial, Polynomial.derivative_monomial, mul_assoc, mul_left_comm] using hmul

private lemma complex_exp_poly_ftc (P : Polynomial ℂ) (N : ℕ) (hN : P.natDegree < N) (β : ℂ) :
    let F : Polynomial ℂ := ∑ k ∈ Finset.range N, derivative^[k] P
    Complex.exp β * F.eval 0 - F.eval β =
      β * ∫ u in (0 : ℝ)..1, Complex.exp ((1 - (u : ℂ)) * β) * P.eval ((u : ℂ) * β) := by
  intro F
  let g : ℝ → ℂ := fun u => Complex.exp ((1 - (u : ℂ)) * β) * F.eval ((u : ℂ) * β)
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt g (-(β * (Complex.exp ((1 - (u : ℂ)) * β) * P.eval ((u : ℂ) * β)))) u := by
    intro u _
    have hu : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) u := by
      simpa using (hasDerivAt_id u).ofReal_comp
    have h1 : HasDerivAt (fun t : ℝ => (1 - (t : ℂ)) * β) (-β) u := by
      have ha : HasDerivAt (fun t : ℝ => 1 - (t : ℂ)) (-1) u := hu.const_sub (1 : ℂ)
      simpa using ha.mul_const β
    have hexp : HasDerivAt (fun t : ℝ => Complex.exp ((1 - (t : ℂ)) * β))
        (Complex.exp ((1 - (u : ℂ)) * β) * (-β)) u := h1.cexp
    have hF := hasDerivAt_eval_ofReal_mul F β u
    have hprod := hexp.mul hF
    have hsub : F - F.derivative = P := poly_sum_deriv_sub P N hN
    have heval : F.eval ((u : ℂ) * β) - F.derivative.eval ((u : ℂ) * β) = P.eval ((u : ℂ) * β) := by
      have := congrArg (fun Q => Q.eval ((u : ℂ) * β)) hsub
      simpa [Polynomial.eval_sub] using this
    have hderiv_eq : Complex.exp ((1 - (u : ℂ)) * β) * (-β) * F.eval ((u : ℂ) * β) +
        Complex.exp ((1 - (u : ℂ)) * β) * (F.derivative.eval ((u : ℂ) * β) * β) =
        -(β * (Complex.exp ((1 - (u : ℂ)) * β) * P.eval ((u : ℂ) * β))) := by
      rw [← heval]
      ring
    rw [← hderiv_eq]
    exact hprod
  have hcont : Continuous (fun u : ℝ => -(β * (Complex.exp ((1 - (u : ℂ)) * β) * P.eval ((u : ℂ) * β)))) := by
    fun_prop
  have hint : IntervalIntegrable
      (fun u : ℝ => -(β * (Complex.exp ((1 - (u : ℂ)) * β) * P.eval ((u : ℂ) * β))))
      MeasureTheory.volume 0 1 :=
    hcont.intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hg0 : g 0 = Complex.exp β * F.eval 0 := by simp [g]
  have hg1 : g 1 = F.eval β := by simp [g]
  rw [hg1, hg0] at hftc
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hftc
  have hneg := congrArg Neg.neg hftc
  simpa using hneg.symm

private lemma norm_exp_poly_ftc_le (P : Polynomial ℂ) (N : ℕ) (hN : P.natDegree < N)
    (β : ℂ) (M : ℝ) (hM : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖P.eval ((u : ℂ) * β)‖ ≤ M) :
    let F : Polynomial ℂ := ∑ k ∈ Finset.range N, derivative^[k] P
    ‖Complex.exp β * F.eval 0 - F.eval β‖ ≤ ‖β‖ * Real.exp ‖β‖ * M := by
  intro F
  rw [complex_exp_poly_ftc P N hN β, norm_mul]
  have hbound :
      ‖∫ u in (0 : ℝ)..1, Complex.exp ((1 - (u : ℂ)) * β) * P.eval ((u : ℂ) * β)‖ ≤
        Real.exp ‖β‖ * M := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := Real.exp ‖β‖ * M) (f := fun u : ℝ => Complex.exp ((1 - (u : ℂ)) * β) * P.eval ((u : ℂ) * β))
      (fun u hu => by
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
        have huIcc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
        rw [norm_mul, Complex.norm_exp]
        have hre : (((1 - (u : ℂ)) * β).re) ≤ ‖β‖ := by
          have h1 : (((1 - (u : ℂ)) * β).re) = (1 - u) * β.re := by simp
          rw [h1]
          have h2 : (1 - u) * β.re ≤ (1 - u) * ‖β‖ :=
            mul_le_mul_of_nonneg_left (Complex.re_le_norm β) (by linarith [huIcc.2])
          have h3 : (1 - u) * ‖β‖ ≤ 1 * ‖β‖ :=
            mul_le_mul_of_nonneg_right (by linarith [huIcc.1]) (norm_nonneg β)
          linarith
        have hexp_le : Real.exp (((1 - (u : ℂ)) * β).re) ≤ Real.exp ‖β‖ :=
          Real.exp_le_exp.mpr hre
        have hP_le : ‖P.eval ((u : ℂ) * β)‖ ≤ M := hM u huIcc
        exact mul_le_mul hexp_le hP_le (norm_nonneg _) (Real.exp_nonneg _))
    simpa using hle
  calc ‖β‖ * ‖∫ u in (0 : ℝ)..1, Complex.exp ((1 - (u : ℂ)) * β) * P.eval ((u : ℂ) * β)‖
      ≤ ‖β‖ * (Real.exp ‖β‖ * M) := mul_le_mul_of_nonneg_left hbound (norm_nonneg β)
    _ = ‖β‖ * Real.exp ‖β‖ * M := by ring

/- ### Part 3: Taylor coefficients & Hermite auxiliary lemmas -/

private lemma iterate_derivative_eval_eq_factorial_mul_coeff {L : Type*} [CommRing L]
    (P : Polynomial L) (β : L) (k : ℕ) :
    (derivative^[k] P).eval β = (k.factorial : L) * (P.comp (X + C β)).coeff k := by
  have hcomp : ∀ r : ℕ, derivative^[r] (P.comp (X + C β)) = (derivative^[r] P).comp (X + C β) := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [Polynomial.derivative_comp, Polynomial.derivative_add, Polynomial.derivative_X,
        Polynomial.derivative_C, add_zero, one_mul]
      rw [← Function.iterate_succ_apply' derivative r]
  have h1 := congrArg (fun Q => Q.eval 0) (hcomp k)
  simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    zero_add] at h1
  have h0 : ∀ (r : ℕ) (Q : Polynomial L), (derivative^[r] Q).eval 0 = (r.factorial : L) * Q.coeff r := by
    intro r
    induction r with
    | zero =>
      intro Q
      simp [Polynomial.coeff_zero_eq_eval_zero]
    | succ r ih =>
      intro Q
      rw [Function.iterate_succ_apply, ih Q.derivative, Polynomial.coeff_derivative, Nat.factorial_succ]
      push_cast
      ring
  rw [← h1]
  exact h0 k (P.comp (X + C β))

private lemma coeff_isIntegral_mul {L : Type*} [CommRing L] {P Q : Polynomial L}
    (hP : ∀ k, IsIntegral ℤ (P.coeff k)) (hQ : ∀ k, IsIntegral ℤ (Q.coeff k)) :
    ∀ k, IsIntegral ℤ ((P * Q).coeff k) := by
  intro k
  rw [Polynomial.coeff_mul]
  exact isIntegral_sum _ fun x _ => (hP x.1).mul (hQ x.2)

private lemma coeff_isIntegral_pow {L : Type*} [CommRing L] {P : Polynomial L}
    (hP : ∀ k, IsIntegral ℤ (P.coeff k)) (n : ℕ) :
    ∀ k, IsIntegral ℤ ((P ^ n).coeff k) := by
  induction n with
  | zero =>
    intro k
    rw [pow_zero, Polynomial.coeff_one]
    split_ifs
    · exact isIntegral_one
    · exact isIntegral_zero
  | succ n ih =>
    rw [pow_succ]
    exact coeff_isIntegral_mul ih hP

private lemma coeff_isIntegral_prod {L : Type*} [CommRing L] {ι : Type*}
    (s : Finset ι) (f : ι → Polynomial L) (hf : ∀ i ∈ s, ∀ k, IsIntegral ℤ ((f i).coeff k)) :
    ∀ k, IsIntegral ℤ ((∏ i ∈ s, f i).coeff k) := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro k
    rw [Finset.prod_empty, Polynomial.coeff_one]
    split_ifs
    · exact isIntegral_one
    · exact isIntegral_zero
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact coeff_isIntegral_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma coeff_isIntegral_linear {L : Type*} [CommRing L] {a b : L}
    (ha : IsIntegral ℤ a) (hb : IsIntegral ℤ b) :
    ∀ k, IsIntegral ℤ ((C a * X + C b).coeff k) := by
  intro k
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  cases k with
  | zero => simp [hb]
  | succ k =>
    cases k with
    | zero => simp [ha]
    | succ k => simp [isIntegral_zero]

private noncomputable def hermitePoly {L : Type*} [CommRing L] [DecidableEq L]
    (B : Finset L) (D p : ℕ) (β₀ : L) : Polynomial L :=
  (C (D : L) * X - C ((D : L) * β₀)) ^ (p - 1) *
    ∏ γ ∈ B.erase β₀, (C (D : L) * X - C ((D : L) * γ)) ^ p

private noncomputable def hermiteF {L : Type*} [CommRing L] [DecidableEq L]
    (B : Finset L) (D p : ℕ) (β₀ : L) : Polynomial L :=
  ∑ k ∈ Finset.range (B.card * p + 1), derivative^[k] (hermitePoly B D p β₀)

private noncomputable def hermiteJ {L : Type*} [Field L] [DecidableEq L]
    (B : Finset L) (b : L → ℤ) (D p : ℕ) (β₀ : L) : L :=
  - (∑ β ∈ B, (b β : L) * (hermiteF B D p β₀).eval β) / ((p - 1).factorial : L)

private noncomputable def hermiteA {L : Type*} [CommRing L] [DecidableEq L]
    (B : Finset L) (b : L → ℤ) (D p : ℕ) (β₀ : L) : L :=
  -(b β₀ : L) * (D : L) ^ (p - 1) * ∏ γ ∈ B.erase β₀, ((D : L) * β₀ - (D : L) * γ) ^ p

private lemma hermitePoly_natDegree_lt {L : Type*} [CommRing L] [DecidableEq L]
    (B : Finset L) (D p : ℕ) {β₀ : L} (hβ₀ : β₀ ∈ B) :
    (hermitePoly B D p β₀).natDegree < B.card * p + 1 := by
  have hm_pos : 0 < B.card := Finset.card_pos.mpr ⟨β₀, hβ₀⟩
  have hlin_deg (c : L) : (C (D : L) * X - C c).natDegree ≤ 1 := by
    have h1 : (C (D : L) * X).natDegree ≤ 1 :=
      Polynomial.natDegree_mul_le.trans (by simp [Polynomial.natDegree_X_le])
    have h2 : (C c).natDegree ≤ 1 := (Polynomial.natDegree_C c).le.trans (Nat.zero_le 1)
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le h1 h2)
  have hd1 : ((C (D : L) * X - C ((D : L) * β₀)) ^ (p - 1)).natDegree ≤ p - 1 := by
    calc ((C (D : L) * X - C ((D : L) * β₀)) ^ (p - 1)).natDegree
        ≤ (p - 1) * (C (D : L) * X - C ((D : L) * β₀)).natDegree := Polynomial.natDegree_pow_le
      _ ≤ (p - 1) * 1 := Nat.mul_le_mul_left _ (hlin_deg _)
      _ = p - 1 := mul_one _
  have hd2 : (∏ γ ∈ B.erase β₀, (C (D : L) * X - C ((D : L) * γ)) ^ p).natDegree ≤
      (B.card - 1) * p := by
    calc (∏ γ ∈ B.erase β₀, (C (D : L) * X - C ((D : L) * γ)) ^ p).natDegree
        ≤ ∑ γ ∈ B.erase β₀, ((C (D : L) * X - C ((D : L) * γ)) ^ p).natDegree :=
          Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _γ ∈ B.erase β₀, p := by
          refine Finset.sum_le_sum fun γ _ => ?_
          calc ((C (D : L) * X - C ((D : L) * γ)) ^ p).natDegree
              ≤ p * (C (D : L) * X - C ((D : L) * γ)).natDegree := Polynomial.natDegree_pow_le
            _ ≤ p * 1 := Nat.mul_le_mul_left _ (hlin_deg _)
            _ = p := mul_one _
      _ = (B.erase β₀).card * p := by simp
      _ = (B.card - 1) * p := by rw [Finset.card_erase_of_mem hβ₀]
  have hsum_deg := Polynomial.natDegree_mul_le
    (p := (C (D : L) * X - C ((D : L) * β₀)) ^ (p - 1))
    (q := ∏ γ ∈ B.erase β₀, (C (D : L) * X - C ((D : L) * γ)) ^ p)
  have hmp : p - 1 + (B.card - 1) * p < B.card * p + 1 := by
    rcases Nat.exists_eq_succ_of_ne_zero hm_pos.ne' with ⟨m', hm'⟩
    rw [hm']
    simp [Nat.succ_mul]
    omega
  exact lt_of_le_of_lt (hsum_deg.trans (Nat.add_le_add hd1 hd2)) hmp

private lemma hermiteJ_split {L : Type*} [Field L] [CharZero L] [DecidableEq L]
    (B : Finset L) (b : L → ℤ) (D p : ℕ) (hp_pos : 0 < p)
    (hD_int : ∀ β ∈ B, IsIntegral ℤ ((D : L) * β))
    {β₀ : L} (hβ₀ : β₀ ∈ B) :
    ∃ Y : L, IsIntegral ℤ Y ∧ hermiteJ B b D p β₀ = hermiteA B b D p β₀ + (p : L) * Y := by
  have hm_pos : 0 < B.card := Finset.card_pos.mpr ⟨β₀, hβ₀⟩
  have hshift_eq (β : L) :
      (hermitePoly B D p β₀).comp (X + C β) =
        (C (D : L) * X + C ((D : L) * β - (D : L) * β₀)) ^ (p - 1) *
          ∏ γ ∈ B.erase β₀, (C (D : L) * X + C ((D : L) * β - (D : L) * γ)) ^ p := by
    have hlin_shift (c : L) :
        (C (D : L) * X - C c).comp (X + C β) = C (D : L) * X + C ((D : L) * β - c) := by
      simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
        map_sub, map_mul]
      ring
    dsimp only [hermitePoly]
    rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.prod_comp, hlin_shift]
    congr 1
    refine Finset.prod_congr rfl fun γ _ => ?_
    rw [Polynomial.pow_comp, hlin_shift]
  have hshift_int : ∀ β ∈ B, ∀ k, IsIntegral ℤ (((hermitePoly B D p β₀).comp (X + C β)).coeff k) := by
    intro β hβ
    rw [hshift_eq β]
    refine coeff_isIntegral_mul ?_ ?_
    · exact coeff_isIntegral_pow
        (coeff_isIntegral_linear (isIntegral_natCast D) ((hD_int β hβ).sub (hD_int β₀ hβ₀))) _
    · refine coeff_isIntegral_prod _ _ fun γ hγ => coeff_isIntegral_pow ?_ _
      exact coeff_isIntegral_linear (isIntegral_natCast D)
        ((hD_int β hβ).sub (hD_int γ (Finset.mem_of_mem_erase hγ)))
  have hcoeff_lt : ∀ β ∈ B, ∀ k < p - 1, ((hermitePoly B D p β₀).comp (X + C β)).coeff k = 0 := by
    intro β hβ k hk
    rw [hshift_eq β]
    by_cases hEq : β = β₀
    · subst hEq
      have hlin : C (D : L) * X + C ((D : L) * β - (D : L) * β) = C (D : L) * X := by simp
      rw [hlin, mul_pow, mul_comm (C (D : L) ^ (p - 1)), mul_assoc, Polynomial.coeff_X_pow_mul']
      rw [if_neg (by omega)]
    · have hmem : β ∈ B.erase β₀ := Finset.mem_erase.mpr ⟨hEq, hβ⟩
      rw [← Finset.mul_prod_erase _ _ hmem]
      have hlin : C (D : L) * X + C ((D : L) * β - (D : L) * β) = C (D : L) * X := by simp
      rw [hlin, mul_pow]
      have hrearr :
          (C (D : L) * X + C ((D : L) * β - (D : L) * β₀)) ^ (p - 1) *
            (C (D : L) ^ p * X ^ p * ∏ γ ∈ (B.erase β₀).erase β,
              (C (D : L) * X + C ((D : L) * β - (D : L) * γ)) ^ p) =
          X ^ p * ((C (D : L) * X + C ((D : L) * β - (D : L) * β₀)) ^ (p - 1) *
            (C (D : L) ^ p * ∏ γ ∈ (B.erase β₀).erase β,
              (C (D : L) * X + C ((D : L) * β - (D : L) * γ)) ^ p)) := by ring
      rw [hrearr, Polynomial.coeff_X_pow_mul']
      rw [if_neg (by omega)]
  have hcoeff_pm1_ne : ∀ β ∈ B, β ≠ β₀ → ((hermitePoly B D p β₀).comp (X + C β)).coeff (p - 1) = 0 := by
    intro β hβ hEq
    rw [hshift_eq β]
    have hmem : β ∈ B.erase β₀ := Finset.mem_erase.mpr ⟨hEq, hβ⟩
    rw [← Finset.mul_prod_erase _ _ hmem]
    have hlin : C (D : L) * X + C ((D : L) * β - (D : L) * β) = C (D : L) * X := by simp
    rw [hlin, mul_pow]
    have hrearr :
        (C (D : L) * X + C ((D : L) * β - (D : L) * β₀)) ^ (p - 1) *
          (C (D : L) ^ p * X ^ p * ∏ γ ∈ (B.erase β₀).erase β,
            (C (D : L) * X + C ((D : L) * β - (D : L) * γ)) ^ p) =
        X ^ p * ((C (D : L) * X + C ((D : L) * β - (D : L) * β₀)) ^ (p - 1) *
          (C (D : L) ^ p * ∏ γ ∈ (B.erase β₀).erase β,
            (C (D : L) * X + C ((D : L) * β - (D : L) * γ)) ^ p)) := by ring
    rw [hrearr, Polynomial.coeff_X_pow_mul']
    rw [if_neg (by omega)]
  have hcoeff_pm1_eq :
      ((hermitePoly B D p β₀).comp (X + C β₀)).coeff (p - 1) =
        (D : L) ^ (p - 1) * ∏ γ ∈ B.erase β₀, ((D : L) * β₀ - (D : L) * γ) ^ p := by
    rw [hshift_eq β₀]
    have hlin : C (D : L) * X + C ((D : L) * β₀ - (D : L) * β₀) = C (D : L) * X := by simp
    rw [hlin, mul_pow, mul_comm (C (D : L) ^ (p - 1)), mul_assoc,
      Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero]
    simp [Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hpm1_ne : ((p - 1).factorial : L) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hratio (k : ℕ) (hk : p ≤ k) :
      ((k.factorial : L) / ((p - 1).factorial : L)) = (p : L) * ((k.factorial / p.factorial : ℕ) : L) := by
    have hdvd1 : p.factorial ∣ k.factorial := Nat.factorial_dvd_factorial hk
    have hpf : p.factorial = p * (p - 1).factorial := by
      cases p with
      | zero => omega
      | succ q => simp [Nat.factorial_succ]
    have hmul : k.factorial = p * (k.factorial / p.factorial) * (p - 1).factorial := by
      calc k.factorial = p.factorial * (k.factorial / p.factorial) := (Nat.mul_div_cancel' hdvd1).symm
        _ = (p * (p - 1).factorial) * (k.factorial / p.factorial) := by rw [hpf]
        _ = p * (k.factorial / p.factorial) * (p - 1).factorial := by ring
    rw [div_eq_iff hpm1_ne]
    exact_mod_cast hmul
  let Y : L := - ∑ β ∈ B, (b β : L) *
    ∑ k ∈ Finset.Ico p (B.card * p + 1),
      ((k.factorial / p.factorial : ℕ) : L) * ((hermitePoly B D p β₀).comp (X + C β)).coeff k
  refine ⟨Y, ?_, ?_⟩
  · refine IsIntegral.neg (isIntegral_sum B fun β hβ => (isIntegral_intCast (b β)).mul ?_)
    exact isIntegral_sum _ fun k _ => (isIntegral_natCast _).mul (hshift_int β hβ k)
  · dsimp only [hermiteJ, hermiteF, hermiteA, Y]
    have hsplit_sum (β : L) (hβ : β ∈ B) :
        (∑ k ∈ Finset.range (B.card * p + 1), (derivative^[k] (hermitePoly B D p β₀)).eval β) /
          ((p - 1).factorial : L) =
        (if β = β₀ then (D : L) ^ (p - 1) * ∏ γ ∈ B.erase β₀, ((D : L) * β₀ - (D : L) * γ) ^ p else 0) +
        (p : L) * ∑ k ∈ Finset.Ico p (B.card * p + 1),
          ((k.factorial / p.factorial : ℕ) : L) * ((hermitePoly B D p β₀).comp (X + C β)).coeff k := by
      rw [Finset.sum_div]
      have hrange : Finset.range (B.card * p + 1) =
          Finset.range (p - 1) ∪ ({p - 1} ∪ Finset.Ico p (B.card * p + 1)) := by
        ext k
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
        have : p ≤ B.card * p := Nat.le_mul_of_pos_left p hm_pos
        omega
      have hd1 : Disjoint (Finset.range (p - 1)) ({p - 1} ∪ Finset.Ico p (B.card * p + 1)) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico] at hk1 hk2
        omega
      have hd2 : Disjoint ({p - 1} : Finset ℕ) (Finset.Ico p (B.card * p + 1)) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_singleton, Finset.mem_Ico] at hk1 hk2
        omega
      rw [hrange, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]
      have hlow : ∑ k ∈ Finset.range (p - 1),
          (derivative^[k] (hermitePoly B D p β₀)).eval β / ((p - 1).factorial : L) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [iterate_derivative_eval_eq_factorial_mul_coeff, hcoeff_lt β hβ k (Finset.mem_range.mp hk)]
        simp
      rw [hlow, zero_add]
      congr 1
      · rw [iterate_derivative_eval_eq_factorial_mul_coeff, mul_div_cancel_left₀ _ hpm1_ne]
        by_cases hEq : β = β₀
        · subst hEq; simp [hcoeff_pm1_eq]
        · simp [hEq, hcoeff_pm1_ne β hβ hEq]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [iterate_derivative_eval_eq_factorial_mul_coeff, mul_div_right_comm,
          hratio k (Finset.mem_Ico.mp hk).1, mul_assoc]
    have heval_sum :
        (∑ β ∈ B, (b β : L) * (∑ k ∈ Finset.range (B.card * p + 1), derivative^[k] (hermitePoly B D p β₀)).eval β) /
          ((p - 1).factorial : L) =
        ∑ β ∈ B, (b β : L) * ((∑ k ∈ Finset.range (B.card * p + 1), (derivative^[k] (hermitePoly B D p β₀)).eval β) /
          ((p - 1).factorial : L)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Polynomial.eval_finsetSum, mul_div_assoc]
    rw [neg_div, heval_sum]
    have hsub2 :
        ∑ β ∈ B, (b β : L) * ((∑ k ∈ Finset.range (B.card * p + 1), (derivative^[k] (hermitePoly B D p β₀)).eval β) /
          ((p - 1).factorial : L)) =
        (b β₀ : L) * ((D : L) ^ (p - 1) * ∏ γ ∈ B.erase β₀, ((D : L) * β₀ - (D : L) * γ) ^ p) +
        (p : L) * ∑ β ∈ B, (b β : L) * ∑ k ∈ Finset.Ico p (B.card * p + 1),
          ((k.factorial / p.factorial : ℕ) : L) * ((hermitePoly B D p β₀).comp (X + C β)).coeff k := by
      trans ∑ β ∈ B, ((b β : L) *
          (if β = β₀ then (D : L) ^ (p - 1) * ∏ γ ∈ B.erase β₀, ((D : L) * β₀ - (D : L) * γ) ^ p else 0) +
          (p : L) * ((b β : L) * ∑ k ∈ Finset.Ico p (B.card * p + 1),
            ((k.factorial / p.factorial : ℕ) : L) * ((hermitePoly B D p β₀).comp (X + C β)).coeff k))
      · refine Finset.sum_congr rfl fun β hβ => ?_
        rw [hsplit_sum β hβ]
        ring
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        simp [mul_ite, Finset.sum_ite_eq', hβ₀]
    rw [hsub2]
    ring

private lemma hermiteJ_galois_sigma {L : Type*} [Field L] [Algebra ℚ L] [DecidableEq L]
    (B : Finset L) (b : L → ℤ) (D p : ℕ)
    (hB_inv : ∀ (σ : L ≃ₐ[ℚ] L) (β : L), β ∈ B ↔ σ β ∈ B)
    (hb_inv : ∀ (σ : L ≃ₐ[ℚ] L) (β : L), b (σ β) = b β)
    (σ : L ≃ₐ[ℚ] L) (β₀ : L) :
    σ (hermiteJ B b D p β₀) = hermiteJ B b D p (σ β₀) := by
  have hP_map : (hermitePoly B D p β₀).map σ.toRingHom = hermitePoly B D p (σ β₀) := by
    dsimp only [hermitePoly]
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_prod]
    congr 1
    · simp
    · refine Finset.prod_bij (fun γ _ => σ γ)
        (fun γ hγ => Finset.mem_erase.mpr
          ⟨fun h => (Finset.mem_erase.mp hγ).1 (σ.injective h),
            (hB_inv σ γ).mp (Finset.mem_of_mem_erase hγ)⟩)
        (fun _ _ _ _ h => σ.injective h)
        (fun γ' hγ' => ⟨σ.symm γ',
          Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hγ').1 (by rw [← h]; simp),
            (hB_inv σ (σ.symm γ')).mpr (by simpa using Finset.mem_of_mem_erase hγ')⟩,
          by simp⟩) ?_
      intro γ _
      simp
  have hF_map : (hermiteF B D p β₀).map σ.toRingHom = hermiteF B D p (σ β₀) := by
    dsimp only [hermiteF]
    rw [Polynomial.map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hderiv_map : ∀ (Q : Polynomial L) (r : ℕ),
        (derivative^[r] Q).map σ.toRingHom = derivative^[r] (Q.map σ.toRingHom) := by
      intro Q r
      induction r with
      | zero => rfl
      | succ r ih =>
        rw [Function.iterate_succ_apply', ← Polynomial.derivative_map, ih,
          ← Function.iterate_succ_apply' derivative r]
    rw [hderiv_map, hP_map]
  dsimp only [hermiteJ]
  rw [map_div₀, map_neg, map_sum, map_natCast]
  congr 2
  refine Finset.sum_bij (fun β _ => σ β) (fun β hβ => (hB_inv σ β).mp hβ)
    (fun _ _ _ _ h => σ.injective h)
    (fun β' hβ' => ⟨σ.symm β', (hB_inv σ (σ.symm β')).mpr (by simpa using hβ'), by simp⟩) ?_
  intro β _
  rw [map_mul, map_intCast, ← hb_inv σ β, ← hF_map]
  have heval := Polynomial.eval_map_apply (f := σ.toRingHom) (p := hermiteF B D p β₀) (x := β)
  simpa [Polynomial.eval₂_at_apply] using congrArg (fun z => (b (σ β) : L) * z) heval.symm

private lemma hermiteJ_ftc_bound {L : Type*} [Field L] [Algebra ℚ L] [DecidableEq L]
    (ι : L →ₐ[ℚ] ℂ) (B : Finset L) (b : L → ℤ) (D p : ℕ) (hD_pos : 0 < D)
    (R : ℝ) (hR_ge1 : 1 ≤ R) (hβ_le_R : ∀ β ∈ B, ‖ι β‖ ≤ R)
    (hsum : ∑ β ∈ B, (b β : ℂ) * Complex.exp (ι β) = 0)
    {β₀ : L} (hβ₀ : β₀ ∈ B) :
    ‖ι (hermiteJ B b D p β₀)‖ ≤
      (∑ β ∈ B, |(b β : ℝ)| * R * Real.exp R) * (2 * (D : ℝ) * R) ^ (B.card * p) /
        ((p - 1).factorial : ℝ) := by
  have hm_pos : 0 < B.card := Finset.card_pos.mpr ⟨β₀, hβ₀⟩
  have hK_ge1 : 1 ≤ 2 * (D : ℝ) * R := by
    have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD_pos
    nlinarith
  let P_C : Polynomial ℂ := (hermitePoly B D p β₀).map ι.toRingHom
  let F_C : Polynomial ℂ := ∑ k ∈ Finset.range (B.card * p + 1), derivative^[k] P_C
  have hF_C_eq : (hermiteF B D p β₀).map ι.toRingHom = F_C := by
    dsimp only [hermiteF, F_C]
    rw [Polynomial.map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hderiv_map : ∀ (Q : Polynomial L) (r : ℕ),
        (derivative^[r] Q).map ι.toRingHom = derivative^[r] (Q.map ι.toRingHom) := by
      intro Q r
      induction r with
      | zero => rfl
      | succ r ih =>
        rw [Function.iterate_succ_apply', ← Polynomial.derivative_map, ih,
          ← Function.iterate_succ_apply' derivative r]
    exact hderiv_map (hermitePoly B D p β₀) k
  have hP_C_deg : P_C.natDegree < B.card * p + 1 :=
    lt_of_le_of_lt Polynomial.natDegree_map_le (hermitePoly_natDegree_lt B D p hβ₀)
  have hιJ :
      ι (hermiteJ B b D p β₀) =
        (∑ β ∈ B, (b β : ℂ) * (Complex.exp (ι β) * F_C.eval 0 - F_C.eval (ι β))) /
          ((p - 1).factorial : ℂ) := by
    dsimp only [hermiteJ]
    rw [map_div₀, map_neg, map_sum, map_natCast]
    congr 1
    have hzero_term : ∑ β ∈ B, (b β : ℂ) * (Complex.exp (ι β) * F_C.eval 0) = 0 := by
      have heq : ∑ β ∈ B, (b β : ℂ) * (Complex.exp (ι β) * F_C.eval 0) =
          (∑ β ∈ B, (b β : ℂ) * Complex.exp (ι β)) * F_C.eval 0 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun β _ => by ring
      rw [heq, hsum, zero_mul]
    have hsub_eq :
        ∑ β ∈ B, (b β : ℂ) * (Complex.exp (ι β) * F_C.eval 0 - F_C.eval (ι β)) =
        (∑ β ∈ B, (b β : ℂ) * (Complex.exp (ι β) * F_C.eval 0)) -
        ∑ β ∈ B, (b β : ℂ) * F_C.eval (ι β) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun β _ => by ring
    rw [hsub_eq, hzero_term, zero_sub]
    congr 1
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [map_mul, map_intCast, ← hF_C_eq]
    have heval := Polynomial.eval_map_apply (f := ι.toRingHom) (p := hermiteF B D p β₀) (x := β)
    simpa [Polynomial.eval₂_at_apply] using congrArg (fun z => (b β : ℂ) * z) heval.symm
  have hP_C_bound : ∀ β ∈ B, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ‖P_C.eval ((u : ℂ) * ι β)‖ ≤ (2 * (D : ℝ) * R) ^ (B.card * p) := by
    intro β hβ u hu
    have hlin_bd (γ : L) (hγ : γ ∈ B) :
        ‖(D : ℂ) * ((u : ℂ) * ι β) - (D : ℂ) * ι γ‖ ≤ 2 * (D : ℝ) * R := by
      calc ‖(D : ℂ) * ((u : ℂ) * ι β) - (D : ℂ) * ι γ‖
          ≤ ‖(D : ℂ) * ((u : ℂ) * ι β)‖ + ‖(D : ℂ) * ι γ‖ := norm_sub_le _ _
        _ = (D : ℝ) * (|u| * ‖ι β‖) + (D : ℝ) * ‖ι γ‖ := by simp
        _ ≤ (D : ℝ) * (1 * R) + (D : ℝ) * R := by
            have hu1 : |u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
            have h1 : |u| * ‖ι β‖ ≤ 1 * R :=
              mul_le_mul hu1 (hβ_le_R β hβ) (norm_nonneg _) (by norm_num)
            have h2 : (D : ℝ) * (|u| * ‖ι β‖) ≤ (D : ℝ) * (1 * R) :=
              mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg D)
            have h3 : (D : ℝ) * ‖ι γ‖ ≤ (D : ℝ) * R :=
              mul_le_mul_of_nonneg_left (hβ_le_R γ hγ) (Nat.cast_nonneg D)
            linarith
        _ = 2 * (D : ℝ) * R := by ring
    have heval_P :
        P_C.eval ((u : ℂ) * ι β) =
          ((D : ℂ) * ((u : ℂ) * ι β) - (D : ℂ) * ι β₀) ^ (p - 1) *
            ∏ γ ∈ B.erase β₀, ((D : ℂ) * ((u : ℂ) * ι β) - (D : ℂ) * ι γ) ^ p := by
      dsimp only [P_C, hermitePoly]
      simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_prod,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_prod]
    rw [heval_P, norm_mul, norm_pow, norm_prod]
    have h1 : ‖(D : ℂ) * ((u : ℂ) * ι β) - (D : ℂ) * ι β₀‖ ^ (p - 1) ≤
        (2 * (D : ℝ) * R) ^ (p - 1) :=
      pow_le_pow_left₀ (norm_nonneg _) (hlin_bd β₀ hβ₀) _
    have h2 : (∏ γ ∈ B.erase β₀, ‖((D : ℂ) * ((u : ℂ) * ι β) - (D : ℂ) * ι γ) ^ p‖) ≤
        (2 * (D : ℝ) * R) ^ ((B.card - 1) * p) := by
      calc (∏ γ ∈ B.erase β₀, ‖((D : ℂ) * ((u : ℂ) * ι β) - (D : ℂ) * ι γ) ^ p‖)
          ≤ ∏ _γ ∈ B.erase β₀, (2 * (D : ℝ) * R) ^ p := by
            refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun γ hγ => ?_
            rw [norm_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) (hlin_bd γ (Finset.mem_of_mem_erase hγ)) _
        _ = ((2 * (D : ℝ) * R) ^ p) ^ (B.erase β₀).card := Finset.prod_const _
        _ = (2 * (D : ℝ) * R) ^ ((B.card - 1) * p) := by
            rw [Finset.card_erase_of_mem hβ₀, ← pow_mul, mul_comm p (B.card - 1)]
    calc ‖(D : ℂ) * ((u : ℂ) * ι β) - (D : ℂ) * ι β₀‖ ^ (p - 1) *
          ∏ γ ∈ B.erase β₀, ‖((D : ℂ) * ((u : ℂ) * ι β) - (D : ℂ) * ι γ) ^ p‖
        ≤ (2 * (D : ℝ) * R) ^ (p - 1) * (2 * (D : ℝ) * R) ^ ((B.card - 1) * p) :=
          mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
      _ = (2 * (D : ℝ) * R) ^ (p - 1 + (B.card - 1) * p) := by rw [← pow_add]
      _ ≤ (2 * (D : ℝ) * R) ^ (B.card * p) := by
          apply pow_le_pow_right₀ hK_ge1
          rcases Nat.exists_eq_succ_of_ne_zero hm_pos.ne' with ⟨m', hm'⟩
          rw [hm']
          simp [Nat.succ_mul]
          omega
  rw [hιJ, norm_div, Complex.norm_natCast]
  have hnum :
      ‖∑ β ∈ B, (b β : ℂ) * (Complex.exp (ι β) * F_C.eval 0 - F_C.eval (ι β))‖ ≤
        (∑ β ∈ B, |(b β : ℝ)| * R * Real.exp R) * (2 * (D : ℝ) * R) ^ (B.card * p) := by
    calc ‖∑ β ∈ B, (b β : ℂ) * (Complex.exp (ι β) * F_C.eval 0 - F_C.eval (ι β))‖
        ≤ ∑ β ∈ B, ‖(b β : ℂ) * (Complex.exp (ι β) * F_C.eval 0 - F_C.eval (ι β))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ β ∈ B, |(b β : ℝ)| * R * Real.exp R * (2 * (D : ℝ) * R) ^ (B.card * p) := by
          refine Finset.sum_le_sum fun β hβ => ?_
          rw [norm_mul, Complex.norm_intCast]
          have hftc := norm_exp_poly_ftc_le P_C (B.card * p + 1) hP_C_deg (ι β)
            ((2 * (D : ℝ) * R) ^ (B.card * p)) (hP_C_bound β hβ)
          have h1 : ‖ι β‖ * Real.exp ‖ι β‖ ≤ R * Real.exp R :=
            mul_le_mul (hβ_le_R β hβ) (Real.exp_le_exp.mpr (hβ_le_R β hβ))
              (Real.exp_nonneg _) (by linarith)
          have h2 : ‖ι β‖ * Real.exp ‖ι β‖ * (2 * (D : ℝ) * R) ^ (B.card * p) ≤
              R * Real.exp R * (2 * (D : ℝ) * R) ^ (B.card * p) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
          have h3 := le_trans hftc h2
          calc |(b β : ℝ)| * ‖Complex.exp (ι β) * F_C.eval 0 - F_C.eval (ι β)‖
              ≤ |(b β : ℝ)| * (R * Real.exp R * (2 * (D : ℝ) * R) ^ (B.card * p)) :=
                mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
            _ = |(b β : ℝ)| * R * Real.exp R * (2 * (D : ℝ) * R) ^ (B.card * p) := by ring
      _ = (∑ β ∈ B, |(b β : ℝ)| * R * Real.exp R) * (2 * (D : ℝ) * R) ^ (B.card * p) := by
          rw [← Finset.sum_mul]
  exact div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)

private lemma lindemann_galois_core {L : Type*} [Field L] [Algebra ℚ L]
    [FiniteDimensional ℚ L] [IsGalois ℚ L] (ι : L →ₐ[ℚ] ℂ)
    (B : Finset L) (hBne : B.Nonempty) (b : L → ℤ)
    (hb_ne : ∀ β ∈ B, b β ≠ 0)
    (hB_inv : ∀ (σ : L ≃ₐ[ℚ] L) (β : L), β ∈ B ↔ σ β ∈ B)
    (hb_inv : ∀ (σ : L ≃ₐ[ℚ] L) (β : L), b (σ β) = b β)
    (hsum : ∑ β ∈ B, (b β : ℂ) * Complex.exp (ι β) = 0) : False := by
  classical
  have : CharZero L := ⟨fun a b h => by
    have hq : (algebraMap ℚ L) (a : ℚ) = (algebraMap ℚ L) (b : ℚ) := by simpa using h
    exact Nat.cast_injective ((algebraMap ℚ L).injective hq)⟩
  have halg : ∀ β ∈ B, ∃ d : ℕ, 0 < d ∧ IsIntegral ℤ ((d : L) * β) := fun β _ =>
    exists_nat_mul_isIntegral (Algebra.IsAlgebraic.isAlgebraic β)
  choose df hdf_pos hdf_int using halg
  let D : ℕ := ∏ β ∈ B.attach, df β.1 β.2
  have hD_pos : 0 < D := Finset.prod_pos fun β _ => hdf_pos β.1 β.2
  have hD_int : ∀ β ∈ B, IsIntegral ℤ ((D : L) * β) := by
    intro β hβ
    have hdvd : df β hβ ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_attach B ⟨β, hβ⟩)
    obtain ⟨q, hq⟩ := hdvd
    have hmul : (D : L) * β = (q : L) * ((df β hβ : L) * β) := by
      rw [hq, Nat.cast_mul]; ring
    rw [hmul]
    exact (isIntegral_natCast q).mul (hdf_int β hβ)
  let m : ℕ := B.card
  let Bprod : ℤ := ∏ β ∈ B, (-b β)
  have hBprod_ne : Bprod ≠ 0 := Finset.prod_ne_zero_iff.mpr fun β hβ => neg_ne_zero.mpr (hb_ne β hβ)
  let Δ : L := ∏ β₀ ∈ B, ∏ γ ∈ B.erase β₀, ((D : L) * β₀ - (D : L) * γ)
  have hΔ_ne : Δ ≠ 0 := by
    dsimp only [Δ]
    refine Finset.prod_ne_zero_iff.mpr fun β₀ _ => Finset.prod_ne_zero_iff.mpr fun γ hγ => ?_
    have hne : β₀ ≠ γ := (Finset.mem_erase.mp hγ).1.symm
    have hD_ne : (D : L) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    intro h0
    have : (D : L) * (β₀ - γ) = 0 := by linear_combination h0
    rcases mul_eq_zero.mp this with h | h
    · exact hD_ne h
    · exact hne (sub_eq_zero.mp h)
  have hΔ_int : IsIntegral ℤ Δ := by
    refine isIntegral_prod B fun β₀ hβ₀ => isIntegral_prod (B.erase β₀) fun γ hγ => ?_
    exact (hD_int β₀ hβ₀).sub (hD_int γ (Finset.mem_of_mem_erase hγ))
  have hΔ_fix : ∀ σ : L ≃ₐ[ℚ] L, σ Δ = Δ := by
    intro σ
    dsimp only [Δ]
    rw [map_prod]
    refine Finset.prod_bij (fun β₀ _ => σ β₀) (fun β₀ hβ₀ => (hB_inv σ β₀).mp hβ₀)
      (fun _ _ _ _ h => σ.injective h)
      (fun β' hβ' => ⟨σ.symm β', (hB_inv σ (σ.symm β')).mpr (by simpa using hβ'), by simp⟩) ?_
    intro β₀ _
    rw [map_prod]
    refine Finset.prod_bij (fun γ _ => σ γ)
      (fun γ hγ => Finset.mem_erase.mpr
        ⟨fun h => (Finset.mem_erase.mp hγ).1 (σ.injective h),
          (hB_inv σ γ).mp (Finset.mem_of_mem_erase hγ)⟩)
      (fun _ _ _ _ h => σ.injective h)
      (fun γ' hγ' => ⟨σ.symm γ',
        Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hγ').1 (by rw [← h]; simp),
          (hB_inv σ (σ.symm γ')).mpr (by simpa using Finset.mem_of_mem_erase hγ')⟩,
        by simp⟩) ?_
    intro γ _
    simp
  obtain ⟨d₀, hd₀_eq⟩ := fixed_isIntegral_eq_intCast hΔ_fix hΔ_int
  have hd₀_ne : d₀ ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hd₀_eq
    exact hΔ_ne hd₀_eq
  let R : ℝ := (B.sup' hBne (fun β => ‖ι β‖)) + 1
  have hR_ge1 : 1 ≤ R := by
    have ⟨β, hβ⟩ := hBne
    have : 0 ≤ B.sup' hBne (fun β => ‖ι β‖) :=
      le_trans (norm_nonneg (ι β)) (Finset.le_sup' (fun β => ‖ι β‖) hβ)
    linarith
  have hβ_le_R : ∀ β ∈ B, ‖ι β‖ ≤ R := fun β hβ => by
    have := Finset.le_sup' (fun β => ‖ι β‖) hβ
    linarith
  let C₁ : ℝ := ∑ β ∈ B, |(b β : ℝ)| * R * Real.exp R
  let K : ℝ := (2 * (D : ℝ) * R) ^ m
  have htend : Filter.Tendsto (fun n : ℕ => C₁ * K * (K ^ n / (n.factorial : ℝ)))
      Filter.atTop (nhds 0) := by
    have h0 := (Real.summable_pow_div_factorial K).tendsto_atTop_zero
    simpa using h0.const_mul (C₁ * K)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds zero_lt_one))
  let M_bound : ℕ := max (max (max N₀ 2) (Bprod.natAbs + 1)) (max (D + 1) (d₀.natAbs + 1))
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (M_bound + 1)
  have hp_pos : 0 < p := hp_prime.pos
  have hJ_prod_fix : ∀ σ : L ≃ₐ[ℚ] L,
      σ (∏ β₀ ∈ B, hermiteJ B b D p β₀) = ∏ β₀ ∈ B, hermiteJ B b D p β₀ := by
    intro σ
    rw [map_prod]
    refine Finset.prod_bij (fun β₀ _ => σ β₀) (fun β₀ hβ₀ => (hB_inv σ β₀).mp hβ₀)
      (fun _ _ _ _ h => σ.injective h)
      (fun β' hβ' => ⟨σ.symm β', (hB_inv σ (σ.symm β')).mpr (by simpa using hβ'), by simp⟩) ?_
    intro β₀ _
    exact hermiteJ_galois_sigma B b D p hB_inv hb_inv σ β₀
  have hA_prod_eq :
      (∏ β₀ ∈ B, hermiteA B b D p β₀) = ((Bprod * (D : ℤ) ^ (m * (p - 1)) * d₀ ^ p : ℤ) : L) := by
    dsimp only [hermiteA, Bprod]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    have h1 : (∏ β₀ ∈ B, -(b β₀ : L)) = ((∏ β₀ ∈ B, -b β₀ : ℤ) : L) := by
      simp [Int.cast_prod]
    have h2 : (∏ _β₀ ∈ B, (D : L) ^ (p - 1)) = (D : L) ^ (m * (p - 1)) := by
      rw [Finset.prod_const, ← pow_mul, mul_comm]
    have h3 : (∏ β₀ ∈ B, ∏ γ ∈ B.erase β₀, ((D : L) * β₀ - (D : L) * γ) ^ p) = (d₀ : L) ^ p := by
      rw [← hd₀_eq]
      dsimp only [Δ]
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun β₀ _ => ?_
      rw [← Finset.prod_pow]
    rw [h1, h2, h3]
    push_cast
    ring
  have hJ_split : ∀ β₀ ∈ B, ∃ Y : L, IsIntegral ℤ Y ∧
      hermiteJ B b D p β₀ = hermiteA B b D p β₀ + (p : L) * Y :=
    fun β₀ hβ₀ => hermiteJ_split B b D p hp_pos hD_int hβ₀
  choose Yf hYf_int hYf_eq using hJ_split
  have hA_int : ∀ β₀ ∈ B, IsIntegral ℤ (hermiteA B b D p β₀) := by
    intro β₀ hβ₀
    refine ((isIntegral_intCast (b β₀)).neg.mul ((isIntegral_natCast D).pow _)).mul ?_
    exact isIntegral_prod (B.erase β₀) fun γ hγ =>
      ((hD_int β₀ hβ₀).sub (hD_int γ (Finset.mem_of_mem_erase hγ))).pow p
  have hprod_eq :
      ∏ β₀ ∈ B, hermiteJ B b D p β₀ =
        ∏ β₀ ∈ B.attach, (hermiteA B b D p β₀.1 + (p : L) * Yf β₀.1 β₀.2) := by
    rw [← Finset.prod_attach B (hermiteJ B b D p)]
    refine Finset.prod_congr rfl fun β₀ _ => hYf_eq β₀.1 β₀.2
  obtain ⟨W, hW_int, hW_eq⟩ := prod_add_mul_sub_prod B.attach (p : L) (isIntegral_natCast p)
    (fun β₀ => hermiteA B b D p β₀.1) (fun β₀ => Yf β₀.1 β₀.2)
    (fun β₀ _ => hA_int β₀.1 β₀.2) (fun β₀ _ => hYf_int β₀.1 β₀.2)
  rw [Finset.prod_attach B (hermiteA B b D p), hA_prod_eq, ← hprod_eq] at hW_eq
  have hW_fix : ∀ σ : L ≃ₐ[ℚ] L, σ W = W := by
    intro σ
    have h1 := congrArg σ hW_eq
    rw [hJ_prod_fix σ, map_add, map_intCast, map_mul, map_natCast] at h1
    have hp_neL : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
    have h2 : (p : L) * σ W = (p : L) * W := by linear_combination hW_eq - h1
    exact mul_left_cancel₀ hp_neL h2
  obtain ⟨w₀, hw₀_eq⟩ := fixed_isIntegral_eq_intCast hW_fix hW_int
  let N_int : ℤ := Bprod * (D : ℤ) ^ (m * (p - 1)) * d₀ ^ p + (p : ℤ) * w₀
  have hJ_int : ∏ β₀ ∈ B, hermiteJ B b D p β₀ = (N_int : L) := by
    rw [hW_eq, hw₀_eq]
    dsimp only [N_int]
    push_cast
    rfl
  have hN_ne : N_int ≠ 0 := by
    intro h0
    have hdvd : (p : ℤ) ∣ Bprod * (D : ℤ) ^ (m * (p - 1)) * d₀ ^ p := ⟨-w₀, by linarith⟩
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
    have hnot1 : ¬ ((p : ℤ) ∣ Bprod) := by
      intro h
      have h2 : p ≤ Bprod.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hBprod_ne) (Int.natCast_dvd.mp h)
      omega
    have hnot2 : ¬ ((p : ℤ) ∣ (D : ℤ)) := by
      intro h
      have h2 : p ≤ D := Nat.le_of_dvd hD_pos (Int.natCast_dvd_natCast.mp h)
      omega
    have hnot3 : ¬ ((p : ℤ) ∣ d₀) := by
      intro h
      have h2 : p ≤ d₀.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hd₀_ne) (Int.natCast_dvd.mp h)
      omega
    rcases hpZ.dvd_or_dvd hdvd with h12 | h3
    · rcases hpZ.dvd_or_dvd h12 with h1 | h2
      · exact hnot1 h1
      · exact hnot2 (hpZ.dvd_of_dvd_pow h2)
    · exact hnot3 (hpZ.dvd_of_dvd_pow h3)
  have hlower : (1 : ℝ) ≤ ‖ι (∏ β₀ ∈ B, hermiteJ B b D p β₀)‖ := by
    rw [hJ_int, map_intCast, Complex.norm_intCast]
    have : (1 : ℤ) ≤ |N_int| := Int.one_le_abs hN_ne
    exact_mod_cast this
  have hJ_lt : ∀ β₀ ∈ B, ‖ι (hermiteJ B b D p β₀)‖ < 1 := by
    intro β₀ hβ₀
    have hbd := hermiteJ_ftc_bound ι B b D p hD_pos R hR_ge1 hβ_le_R hsum hβ₀
    have hpowK : (2 * (D : ℝ) * R) ^ (m * p) = K * K ^ (p - 1) := by
      dsimp only [K]
      rw [← pow_succ', Nat.sub_add_cancel hp_pos, pow_mul]
    calc ‖ι (hermiteJ B b D p β₀)‖
        ≤ C₁ * (2 * (D : ℝ) * R) ^ (m * p) / ((p - 1).factorial : ℝ) := hbd
      _ = C₁ * K * (K ^ (p - 1) / ((p - 1).factorial : ℝ)) := by rw [hpowK]; ring
      _ < 1 := hN₀ (p - 1) (by omega)
  have hupper : ‖ι (∏ β₀ ∈ B, hermiteJ B b D p β₀)‖ < 1 := by
    rw [map_prod, norm_prod]
    obtain ⟨β₁, hβ₁⟩ := hBne
    rw [← Finset.mul_prod_erase B _ hβ₁]
    have hrest : (∏ β₀ ∈ B.erase β₁, ‖ι (hermiteJ B b D p β₀)‖) ≤ 1 :=
      Finset.prod_le_one (fun _ _ => norm_nonneg _)
        (fun β₀ hβ₀ => (hJ_lt β₀ (Finset.mem_of_mem_erase hβ₀)).le)
    have hrest_nn : 0 ≤ ∏ β₀ ∈ B.erase β₁, ‖ι (hermiteJ B b D p β₀)‖ :=
      Finset.prod_nonneg (fun _ _ => norm_nonneg _)
    calc ‖ι (hermiteJ B b D p β₁)‖ * ∏ β₀ ∈ B.erase β₁, ‖ι (hermiteJ B b D p β₀)‖
        ≤ ‖ι (hermiteJ B b D p β₁)‖ * 1 :=
          mul_le_mul_of_nonneg_left hrest (norm_nonneg _)
      _ = ‖ι (hermiteJ B b D p β₁)‖ := mul_one _
      _ < 1 := hJ_lt β₁ hβ₁
  linarith

/- ### Part 4: Galois symmetrization from arbitrary distinct algebraic exponents -/

private lemma lindemann_algebraic_linear_indep
    (S : Finset ℂ) (hSne : S.Nonempty) (hSalg : ∀ α ∈ S, IsAlgebraic ℚ α)
    (c : ℂ → ℤ) (hc : ∀ α ∈ S, c α ≠ 0)
    (hsum : ∑ α ∈ S, (c α : ℂ) * Complex.exp α = 0) : False := by
  classical
  let f : Polynomial ℚ := ∏ α ∈ S, minpoly ℚ α
  have hf_ne : f ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun α hα => minpoly.ne_zero (hSalg α hα).isIntegral
  let L := f.SplittingField
  have hnormal : Normal ℚ f.SplittingField := Polynomial.SplittingField.instNormal f
  have hgal : IsGalois ℚ f.SplittingField :=
    { to_isSeparable := inferInstance, to_normal := hnormal }
  let ι : L →ₐ[ℚ] ℂ := IsAlgClosed.lift (R := ℚ) (S := L) (M := ℂ)
  have hlift : ∀ α ∈ S, ∃ a : L, ι a = α := by
    intro α hα
    have hdiv : (minpoly ℚ α).map (algebraMap ℚ L) ∣ f.map (algebraMap ℚ L) :=
      Polynomial.map_dvd (algebraMap ℚ L) (Finset.dvd_prod_of_mem _ hα)
    have hsplits_f : (f.map (algebraMap ℚ L)).Splits := Polynomial.SplittingField.splits f
    have hsplits : ((minpoly ℚ α).map (algebraMap ℚ L)).Splits :=
      Polynomial.Splits.of_dvd hsplits_f (Polynomial.map_ne_zero hf_ne) hdiv
    have hmap : ((minpoly ℚ α).map (algebraMap ℚ L)).map ι.toRingHom =
        (minpoly ℚ α).map (algebraMap ℚ ℂ) := by
      rw [Polynomial.map_map]
      congr 1
      ext q
      exact ι.commutes q
    have hrootC : α ∈ ((minpoly ℚ α).map (algebraMap ℚ ℂ)).roots := by
      rw [Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero (hSalg α hα).isIntegral))]
      simpa [Polynomial.aeval_def] using minpoly.aeval ℚ α
    rw [← hmap, ← Polynomial.roots_map_of_injective_of_card_eq_natDegree ι.injective
      hsplits.natDegree_eq_card_roots.symm] at hrootC
    obtain ⟨a, _, ha⟩ := Multiset.mem_map.mp hrootC
    exact ⟨a, ha⟩
  choose af haf using hlift
  let a : S → L := fun α => af α.1 α.2
  have ha_inj : Function.Injective a := by
    intro x y hxy
    apply Subtype.ext
    have := congrArg ι hxy
    rwa [haf x.1 x.2, haf y.1 y.2] at this
  let G := L ≃ₐ[ℚ] L
  have hprod0 : ∏ σ : G, ∑ α : S, (c α.1 : ℂ) * Complex.exp (ι (σ (a α))) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ (1 : G)) ?_
    trans ∑ α ∈ S.attach, (c α.1 : ℂ) * Complex.exp α.1
    · refine Finset.sum_congr rfl fun α _ => ?_
      change (c α.1 : ℂ) * Complex.exp (ι (a α)) = (c α.1 : ℂ) * Complex.exp α.1
      rw [show ι (a α) = α.1 from haf α.1 α.2]
    · rw [Finset.sum_attach S (fun α => (c α : ℂ) * Complex.exp α)]
      exact hsum
  let sumOf : (G → S) → L := fun φ => ∑ σ : G, σ (a (φ σ))
  let coeffOf : (G → S) → ℤ := fun φ => ∏ σ : G, c (φ σ).1
  have hexpand :
      ∑ φ : G → S, (coeffOf φ : ℂ) * Complex.exp (ι (sumOf φ)) = 0 := by
    rw [← hprod0, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    · simp [coeffOf]
    · rw [map_sum, Complex.exp_sum]
  let B₀ : Finset L := Finset.univ.image sumOf
  let b : L → ℤ := fun β => ∑ φ ∈ Finset.univ.filter (fun φ => sumOf φ = β), coeffOf φ
  let B : Finset L := B₀.filter (fun β => b β ≠ 0)
  have hBsum : ∑ β ∈ B, (b β : ℂ) * Complex.exp (ι β) = 0 := by
    have h1 : ∑ β ∈ B, (b β : ℂ) * Complex.exp (ι β) =
        ∑ β ∈ B₀, (b β : ℂ) * Complex.exp (ι β) := by
      refine Finset.sum_filter_of_ne ?_
      intro β _ hne hb0
      exact hne (by simp [hb0])
    rw [h1]
    have h2 : ∑ β ∈ B₀, (b β : ℂ) * Complex.exp (ι β) =
        ∑ β ∈ B₀, ∑ φ ∈ Finset.univ.filter (fun φ => sumOf φ = β),
          (coeffOf φ : ℂ) * Complex.exp (ι (sumOf φ)) := by
      refine Finset.sum_congr rfl fun β _ => ?_
      dsimp only [b]
      rw [Int.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun φ hφ => ?_
      rw [(Finset.mem_filter.mp hφ).2]
    rw [h2, Finset.sum_fiberwise_of_maps_to (fun φ _ => Finset.mem_image_of_mem sumOf (Finset.mem_univ φ))]
    exact hexpand
  have hb_inv : ∀ (τ : G) (β : L), b (τ β) = b β := by
    intro τ β
    dsimp only [b]
    refine Finset.sum_bij (fun φ _ => fun σ => φ (τ * σ)) ?_ ?_ ?_ ?_
    · intro φ hφ
      rw [Finset.mem_filter] at hφ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [sumOf] at hφ ⊢
      have hre : ∑ σ : G, σ (a (φ (τ * σ))) = τ⁻¹ (∑ σ : G, σ (a (φ σ))) := by
        rw [map_sum]
        refine Finset.sum_bij (fun σ _ => τ * σ) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => mul_left_cancel h)
          (fun σ _ => ⟨τ⁻¹ * σ, Finset.mem_univ _, by simp⟩) ?_
        intro σ _
        change σ (a (φ (τ * σ))) = (τ⁻¹ * (τ * σ)) (a (φ (τ * σ)))
        rw [inv_mul_cancel_left]
      rw [hre, hφ.2]
      exact τ.symm_apply_apply β
    · intro φ₁ _ φ₂ _ h
      funext σ
      have := congrFun h (τ⁻¹ * σ)
      simpa using this
    · intro ψ hψ
      rw [Finset.mem_filter] at hψ
      refine ⟨fun σ => ψ (τ⁻¹ * σ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · dsimp only [sumOf] at hψ ⊢
        have hre : ∑ σ : G, σ (a (ψ (τ⁻¹ * σ))) = τ (∑ σ : G, σ (a (ψ σ))) := by
          rw [map_sum]
          refine Finset.sum_bij (fun σ _ => τ⁻¹ * σ) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => mul_left_cancel h)
            (fun σ _ => ⟨τ * σ, Finset.mem_univ _, by simp⟩) ?_
          intro σ _
          change σ (a (ψ (τ⁻¹ * σ))) = (τ * (τ⁻¹ * σ)) (a (ψ (τ⁻¹ * σ)))
          rw [mul_inv_cancel_left]
        rw [hre, hψ.2]
      · funext σ; simp
    · intro φ _
      dsimp only [coeffOf]
      refine Finset.prod_bij (fun σ _ => τ⁻¹ * σ) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => mul_left_cancel h)
        (fun σ _ => ⟨τ * σ, Finset.mem_univ _, by simp⟩) ?_
      intro σ _
      simp
  have hB₀_inv : ∀ (τ : G) (β : L), β ∈ B₀ ↔ τ β ∈ B₀ := by
    intro τ β
    constructor
    · intro h
      obtain ⟨φ, _, rfl⟩ := Finset.mem_image.mp h
      refine Finset.mem_image.mpr ⟨fun σ => φ (τ⁻¹ * σ), Finset.mem_univ _, ?_⟩
      dsimp only [sumOf]
      rw [map_sum]
      refine Finset.sum_bij (fun σ _ => τ⁻¹ * σ) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => mul_left_cancel h)
        (fun σ _ => ⟨τ * σ, Finset.mem_univ _, by simp⟩) ?_
      intro σ _
      change σ (a (φ (τ⁻¹ * σ))) = (τ * (τ⁻¹ * σ)) (a (φ (τ⁻¹ * σ)))
      rw [mul_inv_cancel_left]
    · intro h
      obtain ⟨φ, _, hEq⟩ := Finset.mem_image.mp h
      refine Finset.mem_image.mpr ⟨fun σ => φ (τ * σ), Finset.mem_univ _, ?_⟩
      dsimp only [sumOf] at hEq ⊢
      have hre : ∑ σ : G, σ (a (φ (τ * σ))) = τ⁻¹ (∑ σ : G, σ (a (φ σ))) := by
        rw [map_sum]
        refine Finset.sum_bij (fun σ _ => τ * σ) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => mul_left_cancel h)
          (fun σ _ => ⟨τ⁻¹ * σ, Finset.mem_univ _, by simp⟩) ?_
        intro σ _
        change σ (a (φ (τ * σ))) = (τ⁻¹ * (τ * σ)) (a (φ (τ * σ)))
        rw [inv_mul_cancel_left]
      rw [hre, hEq]
      exact τ.symm_apply_apply β
  have hB_inv : ∀ (τ : G) (β : L), β ∈ B ↔ τ β ∈ B := by
    intro τ β
    simp only [B, Finset.mem_filter, hb_inv τ β, hB₀_inv τ β]
  let lex (x : L) : Lex (ℝ × ℝ) := toLex ((ι x).re, (ι x).im)
  have hlex_inj : Function.Injective lex := by
    intro x y hxy
    apply ι.injective
    have h1 := congrArg ofLex hxy
    exact Complex.ext (congrArg Prod.fst h1) (congrArg Prod.snd h1)
  have hlex_add (x y : L) : lex (x + y) = lex x + lex y := by
    dsimp only [lex]
    rw [map_add, Complex.add_re, Complex.add_im]
    rfl
  have hlex_sum (t : Finset G) (g : G → L) : lex (∑ σ ∈ t, g σ) = ∑ σ ∈ t, lex (g σ) := by
    induction t using Finset.induction with
    | empty =>
      dsimp only [lex]
      rw [Finset.sum_empty, Finset.sum_empty, map_zero, Complex.zero_re, Complex.zero_im]
      rfl
    | @insert σ t hσ ih => rw [Finset.sum_insert hσ, Finset.sum_insert hσ, hlex_add, ih]
  have hS_attach_ne : (Finset.univ : Finset S).Nonempty := by
    obtain ⟨α, hα⟩ := hSne
    exact ⟨⟨α, hα⟩, Finset.mem_univ _⟩
  have hmax_ex : ∀ σ : G, ∃ α : S, ∀ α' : S, lex (σ (a α')) ≤ lex (σ (a α)) := fun σ => by
    obtain ⟨α, _, hα⟩ := Finset.exists_max_image Finset.univ (fun α : S => lex (σ (a α))) hS_attach_ne
    exact ⟨α, fun α' => hα α' (Finset.mem_univ α')⟩
  choose φ_max hφ_max using hmax_ex
  have huniq : ∀ φ : G → S, sumOf φ = sumOf φ_max → φ = φ_max := by
    intro φ hEq
    by_contra hne
    have hex : ∃ σ : G, φ σ ≠ φ_max σ := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨σ₀, hσ₀⟩ := hex
    have hlt_lex : lex (sumOf φ) < lex (sumOf φ_max) := by
      dsimp only [sumOf]
      rw [hlex_sum, hlex_sum]
      refine Finset.sum_lt_sum (fun σ _ => hφ_max σ (φ σ)) ⟨σ₀, Finset.mem_univ σ₀, ?_⟩
      exact lt_of_le_of_ne (hφ_max σ₀ (φ σ₀))
        (fun heq => hσ₀ (ha_inj (σ₀.injective (hlex_inj heq))))
    rw [hEq] at hlt_lex
    exact lt_irrefl _ hlt_lex
  have hb_max_ne : b (sumOf φ_max) ≠ 0 := by
    dsimp only [b]
    have hfilt : Finset.univ.filter (fun φ => sumOf φ = sumOf φ_max) = {φ_max} := by
      ext φ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨huniq φ, fun h => h ▸ rfl⟩
    rw [hfilt, Finset.sum_singleton]
    exact Finset.prod_ne_zero_iff.mpr fun σ _ => hc (φ_max σ).1 (φ_max σ).2
  have hBne : B.Nonempty :=
    ⟨sumOf φ_max, Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem sumOf (Finset.mem_univ φ_max), hb_max_ne⟩⟩
  exact @lindemann_galois_core f.SplittingField _ _ _ hgal ι B hBne b
    (fun β hβ => (Finset.mem_filter.mp hβ).2) hB_inv hb_inv hBsum

/- ### Part 5: Main theorem (Lindemann-Weierstrass for n = 2) -/

theorem main :
    ∀ z : Fin 2 → ℂ, LinearIndependent ℚ z →
      IsAlgebraic ℚ (z 0) → IsAlgebraic ℚ (z 1) →
      AlgebraicIndependent ℚ (Complex.exp ∘ z) := by
  classical
  intro z hlin ha0 ha1
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hPne
  let D₀ : ℕ := ∏ d ∈ P.support, (P.coeff d).den
  have hD₀_pos : 0 < D₀ := Finset.prod_pos fun d _ => (P.coeff d).pos
  let c₀ (d : Fin 2 →₀ ℕ) : ℤ := (P.coeff d).num * ((D₀ / (P.coeff d).den : ℕ) : ℤ)
  have hc₀_eq : ∀ d ∈ P.support, (c₀ d : ℂ) = (D₀ : ℂ) * ((P.coeff d : ℚ) : ℂ) := by
    intro d hd
    have hdvd : (P.coeff d).den ∣ D₀ := Finset.dvd_prod_of_mem _ hd
    have hden_ne : ((P.coeff d).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (P.coeff d).pos.ne'
    have hQ : (c₀ d : ℚ) = (D₀ : ℚ) * P.coeff d := by
      dsimp only [c₀]
      rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hdvd hden_ne, ← mul_div_assoc,
        mul_comm ((P.coeff d).num : ℚ) (D₀ : ℚ), mul_div_assoc, Rat.num_div_den]
    exact_mod_cast hQ
  have hc₀_ne : ∀ d ∈ P.support, c₀ d ≠ 0 := by
    intro d hd h0
    have h1 := hc₀_eq d hd
    rw [h0, Int.cast_zero] at h1
    have hD_ne : (D₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD₀_pos.ne'
    have hcoeff_ne : ((P.coeff d : ℚ) : ℂ) ≠ 0 :=
      Rat.cast_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hd)
    exact (mul_ne_zero hD_ne hcoeff_ne) h1.symm
  let expArg (d : Fin 2 →₀ ℕ) : ℂ := (d 0 : ℂ) * z 0 + (d 1 : ℂ) * z 1
  have hexpArg_inj : Function.Injective expArg := by
    intro d e hde
    have h0 : ((d 0 : ℚ) - (e 0 : ℚ)) • z 0 + ((d 1 : ℚ) - (e 1 : ℚ)) • z 1 = 0 := by
      simp only [Algebra.smul_def, map_sub, map_natCast]
      dsimp only [expArg] at hde
      linear_combination hde
    let g : Fin 2 → ℚ := fun i => (d i : ℚ) - (e i : ℚ)
    have hsum0 : ∑ i : Fin 2, g i • z i = 0 := by
      rw [Fin.sum_univ_two]
      exact h0
    have hzero := Fintype.linearIndependent_iff.mp hlin g hsum0
    ext i
    have hi := hzero i
    dsimp only [g] at hi
    have : (d i : ℚ) = (e i : ℚ) := sub_eq_zero.mp hi
    exact_mod_cast this
  have hsum_P : ∑ d ∈ P.support, (c₀ d : ℂ) * Complex.exp (expArg d) = 0 := by
    have haeval : MvPolynomial.aeval (Complex.exp ∘ z) P =
        ∑ d ∈ P.support, ((P.coeff d : ℚ) : ℂ) * Complex.exp (expArg d) := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
      refine Finset.sum_congr rfl fun d _ => ?_
      change algebraMap ℚ ℂ (P.coeff d) * _ = ((P.coeff d : ℚ) : ℂ) * _
      congr 1
      rw [Fin.prod_univ_two]
      simp only [Function.comp_apply, expArg, Complex.exp_add, Complex.exp_nat_mul]
    calc ∑ d ∈ P.support, (c₀ d : ℂ) * Complex.exp (expArg d)
        = ∑ d ∈ P.support, (D₀ : ℂ) * (((P.coeff d : ℚ) : ℂ) * Complex.exp (expArg d)) := by
            refine Finset.sum_congr rfl fun d hd => ?_
            rw [hc₀_eq d hd, mul_assoc]
      _ = (D₀ : ℂ) * ∑ d ∈ P.support, ((P.coeff d : ℚ) : ℂ) * Complex.exp (expArg d) := by
            rw [← Finset.mul_sum]
      _ = (D₀ : ℂ) * MvPolynomial.aeval (Complex.exp ∘ z) P := by rw [← haeval]
      _ = 0 := by rw [hP, mul_zero]
  let S : Finset ℂ := P.support.image expArg
  have hSne : S.Nonempty := (MvPolynomial.support_nonempty.mpr hPne).image expArg
  have hSalg : ∀ α ∈ S, IsAlgebraic ℚ α := by
    intro α hα
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hα
    exact ((isAlgebraic_natCast (d 0)).mul ha0).add ((isAlgebraic_natCast (d 1)).mul ha1)
  let c : ℂ → ℤ := fun α => if h : ∃ d, expArg d = α then c₀ (Classical.choose h) else 0
  have hc_eq : ∀ d, c (expArg d) = c₀ d := by
    intro d
    dsimp only [c]
    have h : ∃ d', expArg d' = expArg d := ⟨d, rfl⟩
    rw [dif_pos h]
    congr 1
    exact hexpArg_inj (Classical.choose_spec h)
  have hc_ne : ∀ α ∈ S, c α ≠ 0 := by
    intro α hα
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hα
    rw [hc_eq]
    exact hc₀_ne d hd
  have hSsum : ∑ α ∈ S, (c α : ℂ) * Complex.exp α = 0 := by
    rw [Finset.sum_image (fun d _ e _ h => hexpArg_inj h)]
    simpa only [hc_eq] using hsum_P
  exact lindemann_algebraic_linear_indep S hSne hSalg c hc_ne hSsum

end OMA.P_Irrational_irrational_e_to_e_R1_H2_R1_H2_R1_H1


theorem OMA.solution : OMA.R_Irrational_irrational_e_to_e_R1_H2_R1_H2_R1.H1 :=
  OMA.P_Irrational_irrational_e_to_e_R1_H2_R1_H2_R1_H1.main
