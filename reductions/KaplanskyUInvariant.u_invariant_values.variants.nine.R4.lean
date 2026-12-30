import FormalConjectures.Paper.KaplanskyUInvariant
import Mathlib

-- Credit: @wcwishson
-- Adapted from https://github.com/lefttosolve2/open-math-agents/pull/278389
-- Original formalization by @wcwishson, commit bc70b5813ec9413758b18fff487c3d64eb29ba45.
-- Apache License 2.0. 本版改写了归约与证明接口，将二次曲面的公共引理移至 R4。
/-!
Izhboldin 定理的关联奇偶性证明。原定理见 O. T. Izhboldin,
Fields of u-invariant 9, Ann. of Math. 154 (2001), 529–587.

H1 对任意可数零特征域构造二次曲面函数域的塔，保留每个有限元组的来源。
H2 同时控制下一层的偶 Clifford 代数指标和辅助扩域上的两个 Witt 指标。
H3 用关联次数的奇偶性阻止九元型出现非平凡零点。
H4 在有理函数域上以 Hahn 赋值直接证明泛型偶 Clifford 代数无零因子。
-/

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R4

/-- 给定沿十元二次曲面扩张保持的性质，每个有限元组都能降到满足该性质的域。 -/
def H1 : Prop :=
  ∀ (G : Type) [Field G] [CharZero G] [Countable G] (a₀ : Fin 9 → G)
    (P : ∀ (K : Type) [Field K], (Fin 9 → K) → Prop), P G a₀ →
    (∀ (K : Type) [Field K] [CharZero K] (a : Fin 9 → K), P K a →
      ∀ (b : Fin 10 → K), (∀ y : Fin 10 → K, (∑ i, b i * y i ^ 2) = 0 → y = 0) →
      let R := MvPolynomial (Fin 8) K
      let T := FractionRing R
      let d := (-algebraMap K T (b 8)⁻¹) *
        (algebraMap K T (b 9) + ∑ i : Fin 8, algebraMap K T (b i.castSucc.castSucc) *
          (algebraMap R T (MvPolynomial.X i)) ^ 2)
      ∀ [Fact (∀ x : T, x ^ 2 ≠ d + 0*x)],
        P (QuadraticAlgebra T d 0) (algebraMap K (QuadraticAlgebra T d 0) ∘ a)) →
    ∃ (F : Type) (_ : Field F) (_ : CharZero F) (_ : Countable F) (f : G →+* F),
      (∀ b : Fin 10 → F, ∃ y : Fin 10 → F, y ≠ 0 ∧ (∑ i, b i * y i ^ 2) = 0) ∧
      ∀ (n : ℕ) (v : Fin n → F), ∃ (K : Type) (_ : Field K) (_ : CharZero K)
        (c : Fin 9 → K) (j : K →+* F) (w : Fin n → K),
        P K c ∧ f ∘ a₀ = j ∘ c ∧ v = j ∘ w

/-- 构造沿二次曲面扩张保持的条件，使其蕴含联合分裂。证明取偶 Clifford 指标下界为八。 -/
def H2 : Prop :=
  ∃ high : ∀ (K : Type) [Field K], (Fin 9 → K) → Prop,
    (∀ (K : Type) [Field K] (a : Fin 9 → K),
      NoZeroDivisors (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a)) → high K a) ∧
  ∀ (K : Type) [Field K] [CharZero K] (a : Fin 9 → K), (∀ i, a i ≠ 0) →
    high K a →
    ∀ (b : Fin 10 → K), (∀ y : Fin 10 → K, (∑ i, b i * y i ^ 2) = 0 → y = 0) →
      (∃ (L : Type) (_ : Field L) (f : K →+* L),
        (∃ g : (Fin 3 → L) →ₗ[L] (Fin 9 → L), Function.Injective g ∧
          ∀ x y, (∑ i, f (a i) * g x i * g y i) = 0) ∧
        ¬ (∀ v : Fin 10 → L, (∑ i, f (b i) * v i ^ 2) = 0 → v = 0) ∧
        (∀ (V : Type) [AddCommGroup V] [Module L V] [FiniteDimensional L V]
          (g : V →ₗ[L] (Fin 10 → L)), Function.Injective g →
          (∀ x y, (∑ i, f (b i) * g x i * g y i) = 0) → Module.finrank L V ≤ 3)) ∧
      let R := MvPolynomial (Fin 8) K
      let T := FractionRing R
      let d := (-algebraMap K T (b 8)⁻¹) *
        (algebraMap K T (b 9) + ∑ i : Fin 8, algebraMap K T (b i.castSucc.castSucc) *
          (algebraMap R T (MvPolynomial.X i)) ^ 2)
      ∀ [Fact (∀ x : T, x ^ 2 ≠ d + 0*x)],
        high (QuadraticAlgebra T d 0) (algebraMap K (QuadraticAlgebra T d 0) ∘ a)

/-- An anisotropy criterion preserved by a quadric admitting joint splitting. -/
def H3 : Prop :=
  let R := MvPolynomial (Fin 9) ℚ
  let G := FractionRing R
  ∃ P : ∀ (K : Type) [Field K], (Fin 9 → K) → Prop,
    P G (fun i => algebraMap R G (MvPolynomial.X i)) ∧
    (∀ (K : Type) [Field K] [CharZero K] (a : Fin 9 → K), P K a → (∀ i, a i ≠ 0) →
      ∀ x : Fin 9 → K, (∑ i, a i * x i ^ 2) = 0 → x = 0) ∧
    ∀ (K : Type) [Field K] [CharZero K] (a : Fin 9 → K), P K a → (∀ i, a i ≠ 0) →
      ∀ (b : Fin 10 → K), (∀ y : Fin 10 → K, (∑ i, b i * y i ^ 2) = 0 → y = 0) →
      (∃ (L : Type) (_ : Field L) (f : K →+* L),
        (∃ g : (Fin 3 → L) →ₗ[L] (Fin 9 → L), Function.Injective g ∧
          ∀ x y, (∑ i, f (a i) * g x i * g y i) = 0) ∧
        ¬ (∀ v : Fin 10 → L, (∑ i, f (b i) * v i ^ 2) = 0 → v = 0) ∧
        (∀ (V : Type) [AddCommGroup V] [Module L V] [FiniteDimensional L V]
          (g : V →ₗ[L] (Fin 10 → L)), Function.Injective g →
          (∀ x y, (∑ i, f (b i) * g x i * g y i) = 0) → Module.finrank L V ≤ 3)) →
      let R := MvPolynomial (Fin 8) K
      let T := FractionRing R
      let d := (-algebraMap K T (b 8)⁻¹) *
        (algebraMap K T (b 9) + ∑ i : Fin 8, algebraMap K T (b i.castSucc.castSucc) *
          (algebraMap R T (MvPolynomial.X i)) ^ 2)
      ∀ [Fact (∀ x : T, x ^ 2 ≠ d + 0*x)],
        P (QuadraticAlgebra T d 0) (algebraMap K (QuadraticAlgebra T d 0) ∘ a)

/-- 泛型九元型的初始条件。 -/
def H4 : Prop :=
  let R := MvPolynomial (Fin 9) ℚ
  let G := FractionRing R
  let a : Fin 9 → G := fun i => algebraMap R G (MvPolynomial.X i)
  (∀ i, a i ≠ 0) ∧ NoZeroDivisors (CliffordAlgebra.even (QuadraticMap.weightedSumSquares G a))

-- 域塔、联合分裂与关联次数计算所共用的二次曲面引理。
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/KaplanskyUInvariant.u_invariant_values.variants.nine.R2.lean
lemma countable_polynomial (R : Type*) [Semiring R] [Countable R] :
    Countable (Polynomial R) := by
  let g : Polynomial R → List R :=
    fun p => (List.range (p.natDegree + 1)).map (fun k => p.coeff k)
  have hg : Function.Injective g := by
    intro p q h
    have hlen : p.natDegree + 1 = q.natDegree + 1 := by
      have := congrArg List.length h
      simpa [g] using this
    ext k
    by_cases hk : k < p.natDegree + 1
    · have hk' : k < q.natDegree + 1 := by omega
      have hget := congrArg (fun l : List R => l[k]?) h
      simpa [g, hk, hk'] using hget
    · have hp0 : p.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hq0 : q.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hp0, hq0]
  exact hg.countable

lemma countable_mvPolynomial_fin : ∀ (n : ℕ) (K : Type*) [CommSemiring K] [Countable K],
    Countable (MvPolynomial (Fin n) K)
  | 0, K, _, _ => (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).toEquiv.injective.countable
  | n + 1, K, _, _ => by
      have _ : Countable (MvPolynomial (Fin n) K) := countable_mvPolynomial_fin n K
      have _ : Countable (Polynomial (MvPolynomial (Fin n) K)) :=
        countable_polynomial (MvPolynomial (Fin n) K)
      exact (MvPolynomial.finSuccEquiv K n).toEquiv.injective.countable

lemma countable_fractionRing (R : Type*) [CommRing R] [IsDomain R] [Countable R] :
    Countable (FractionRing R) := by
  let f : R × nonZeroDivisors R → FractionRing R :=
    fun p => IsLocalization.mk' (FractionRing R) p.1 p.2
  have hf : Function.Surjective f := fun z => by
    obtain ⟨p, hp⟩ := IsLocalization.surj (nonZeroDivisors R) z
    refine ⟨p, ?_⟩
    dsimp [f]
    rw [IsLocalization.mk'_eq_iff_eq_mul, hp]
  exact hf.countable

lemma countable_quadraticAlgebra (L : Type*) [CommRing L] [Countable L] (a b : L) :
    Countable (QuadraticAlgebra L a b) := by
  have hinj : Function.Injective (fun x : QuadraticAlgebra L a b => (x.re, x.im)) := by
    intro x y h
    ext
    · exact (Prod.mk.inj h).1
    · exact (Prod.mk.inj h).2
  exact hinj.countable

lemma poly_not_sq_of_quad {E : Type*} [Field E] [NeZero (2 : E)] {u v : E}
    (hu : u ≠ 0) (hv : v ≠ 0) {p q : Polynomial E} (hq : q ≠ 0) :
    p ^ 2 ≠ (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * q ^ 2 := by
  classical
  intro heq
  let d := EuclideanDomain.gcd p q
  have hd_ne : d ≠ 0 := fun hd0 => hq (EuclideanDomain.gcd_eq_zero_iff.mp hd0).2
  obtain ⟨p₁, hp₁⟩ := EuclideanDomain.gcd_dvd_left p q
  obtain ⟨q₁, hq₁⟩ := EuclideanDomain.gcd_dvd_right p q
  have hcop : IsCoprime p₁ q₁ := by
    refine ⟨EuclideanDomain.gcdA p q, EuclideanDomain.gcdB p q, ?_⟩
    have hbez : d = p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q :=
      EuclideanDomain.gcd_eq_gcd_ab p q
    apply mul_left_cancel₀ hd_ne
    calc
      d * (EuclideanDomain.gcdA p q * p₁ + EuclideanDomain.gcdB p q * q₁)
          = (d * p₁) * EuclideanDomain.gcdA p q + (d * q₁) * EuclideanDomain.gcdB p q := by
            simp only [mul_add, mul_comm, mul_left_comm]
      _ = p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q := by rw [← hp₁, ← hq₁]
      _ = d * 1 := by rw [← hbez, mul_one]
  have heq₁ : p₁ ^ 2 = (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * q₁ ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hd_ne)
    calc
      d ^ 2 * p₁ ^ 2 = (d * p₁) ^ 2 := (mul_pow d p₁ 2).symm
      _ = p ^ 2 := by rw [← hp₁]
      _ = (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * q ^ 2 := heq
      _ = (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * (d * q₁) ^ 2 := by rw [hq₁]
      _ = d ^ 2 * ((Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * q₁ ^ 2) := by
            rw [mul_pow, mul_left_comm]
  have hcop2 : IsCoprime (q₁ ^ 2) (p₁ ^ 2) := hcop.symm.pow
  have hdvd : q₁ ^ 2 ∣ p₁ ^ 2 :=
    ⟨Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2, by rw [heq₁, mul_comm]⟩
  have hunit2 : IsUnit (q₁ ^ 2) :=
    isUnit_of_dvd_one (hcop2.dvd_of_dvd_mul_right (by simpa using hdvd))
  have hunit : IsUnit q₁ := isUnit_of_mul_isUnit_left (by rwa [sq] at hunit2)
  obtain ⟨c, hc_unit, hc_eq⟩ := Polynomial.isUnit_iff.mp hunit
  have hc0 : c ≠ 0 := hc_unit.ne_zero
  let r : Polynomial E := Polynomial.C c⁻¹ * p₁
  have hr2 : r ^ 2 = Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2 := by
    dsimp [r]
    rw [mul_pow, heq₁, ← hc_eq, ← Polynomial.C_pow, ← Polynomial.C_pow]
    have hcinv : c⁻¹ ^ 2 * c ^ 2 = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hc0, one_pow]
    rw [mul_comm (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2), ← mul_assoc,
      ← Polynomial.C_mul, hcinv, map_one, one_mul]
  have hdeg_rhs : (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2).natDegree = 2 := by
    apply le_antisymm
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      simpa [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using hv
  have hdeg_lhs : (r ^ 2).natDegree = 2 * r.natDegree := by
    have hr0 : r ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide)] at hr2
      have := congrArg (Polynomial.eval 0) hr2
      simp at this
      exact hu this.symm
    rw [sq, Polynomial.natDegree_mul hr0 hr0]
    omega
  have hrdeg : r.natDegree = 1 := by
    rw [hr2, hdeg_rhs] at hdeg_lhs
    omega
  have hr_eq : r = Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X := by
    ext n
    rcases n with _ | _ | n
    · simp
    · simp
    · have hgt : r.natDegree < n + 2 := by omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
  have hev0 : r.coeff 0 ^ 2 = u := by
    have h := congrArg (Polynomial.eval 0) hr2
    rw [hr_eq] at h
    simpa using h
  have hev1 : (r.coeff 0 + r.coeff 1) ^ 2 = u + v := by
    have h := congrArg (Polynomial.eval 1) hr2
    rw [hr_eq] at h
    simpa using h
  have hevm1 : (r.coeff 0 - r.coeff 1) ^ 2 = u + v := by
    have h := congrArg (Polynomial.eval (-1)) hr2
    rw [hr_eq] at h
    simpa [sub_eq_add_neg] using h
  have hprod0 : (2 : E) * ((2 : E) * (r.coeff 0 * r.coeff 1)) = 0 := by
    linear_combination hev1 - hevm1
  have hc0_ne : r.coeff 0 ≠ 0 := fun h => hu (by rw [← hev0, h, zero_pow (by decide)])
  have hc1_zero : r.coeff 1 = 0 := by
    rcases mul_eq_zero.mp hprod0 with h20 | h2
    · exact absurd h20 (NeZero.ne (2 : E))
    · rcases mul_eq_zero.mp h2 with h20 | h3
      · exact absurd h20 (NeZero.ne (2 : E))
      · rcases mul_eq_zero.mp h3 with z0 | z1
        · exact absurd z0 hc0_ne
        · exact z1
  rw [hc1_zero, add_zero] at hev1
  exact hv (by linear_combination hev0 - hev1)

lemma quadric_radicand_not_sq {K : Type*} [Field K] [NeZero (2 : K)]
    (b : Fin 10 → K) (hb : ∀ j : Fin 10, b j ≠ 0) :
    let R := MvPolynomial (Fin 8) K
    let L := FractionRing R
    let δ : L := - algebraMap K L (b 8)⁻¹ *
      (algebraMap K L (b 9) +
        ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2)
    ∀ r : L, r ^ 2 ≠ δ + 0 * r := by
  dsimp only
  set R := MvPolynomial (Fin 8) K
  set L := FractionRing R
  intro r hr
  rw [zero_mul, add_zero] at hr
  let P : R := MvPolynomial.C (- (b 8)⁻¹ * b 9) +
    ∑ k : Fin 8, MvPolynomial.C (- (b 8)⁻¹ * b k.castSucc.castSucc) * MvPolynomial.X k ^ 2
  have hP_map : algebraMap R L P = - algebraMap K L (b 8)⁻¹ *
      (algebraMap K L (b 9) +
        ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2) := by
    have hC : ∀ c : K, algebraMap R L (MvPolynomial.C c) = algebraMap K L c := fun _ => rfl
    simp only [P, map_add, map_sum, map_mul, map_pow, hC, map_neg]
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [← hP_map] at hr
  obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.surj (nonZeroDivisors R) r
  have hq_ne : (q : R) ≠ 0 := nonZeroDivisors.ne_zero q.2
  have hpoly_eq : p ^ 2 = P * (q : R) ^ 2 := by
    apply IsFractionRing.injective R L
    rw [map_pow, map_mul, map_pow, ← hpq]
    linear_combination (algebraMap R L (q : R)) ^ 2 * hr
  let R7 := MvPolynomial (Fin 7) K
  let E7 := FractionRing R7
  have _ : NeZero (2 : E7) := NeZero.nat_of_injective (n := 2) (algebraMap K E7).injective
  let φ : R →+* Polynomial E7 :=
    (Polynomial.mapRingHom (algebraMap R7 E7)).comp (MvPolynomial.finSuccEquiv K 7).toRingHom
  have hφ_inj : Function.Injective φ :=
    (Polynomial.map_injective _ (IsFractionRing.injective R7 E7)).comp
      (MvPolynomial.finSuccEquiv K 7).injective
  have hq'_ne : φ (q : R) ≠ 0 := fun h => hq_ne (hφ_inj (h.trans (map_zero φ).symm))
  let P7 : R7 := MvPolynomial.C (- (b 8)⁻¹ * b 9) +
    ∑ i : Fin 7, MvPolynomial.C (- (b 8)⁻¹ * b i.succ.castSucc.castSucc) * MvPolynomial.X i ^ 2
  have hP7_ne : P7 ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (0 : Fin 7 → K)) h0
    simp only [P7, map_add, map_sum, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), mul_zero, Finset.sum_const_zero, add_zero,
      map_zero] at hev
    exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (hb 8))) (hb 9) hev
  let u : E7 := algebraMap R7 E7 P7
  let v : E7 := algebraMap K E7 (- (b 8)⁻¹ * b 0)
  have hu : u ≠ 0 := fun h => hP7_ne (IsFractionRing.injective R7 E7 (h.trans (map_zero _).symm))
  have hv : v ≠ 0 := fun h =>
    mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (hb 8))) (hb 0)
      ((algebraMap K E7).injective (h.trans (map_zero _).symm))
  have hfin_C : ∀ c : K, (MvPolynomial.finSuccEquiv K 7) (MvPolynomial.C c) =
      Polynomial.C (MvPolynomial.C c) := fun c => (MvPolynomial.finSuccEquiv K 7).commutes c
  have hfin : (MvPolynomial.finSuccEquiv K 7) P =
      Polynomial.C P7 + Polynomial.C (MvPolynomial.C (- (b 8)⁻¹ * b 0)) * Polynomial.X ^ 2 := by
    have hsplit : P = MvPolynomial.C (- (b 8)⁻¹ * b 9) +
        (MvPolynomial.C (- (b 8)⁻¹ * b 0) * MvPolynomial.X 0 ^ 2 +
          ∑ i : Fin 7, MvPolynomial.C (- (b 8)⁻¹ * b i.succ.castSucc.castSucc) *
            MvPolynomial.X i.succ ^ 2) := by
      dsimp [P]
      rw [Fin.sum_univ_succ]
      rfl
    rw [hsplit, map_add, map_add, hfin_C (- (b 8)⁻¹ * b 9), _root_.map_mul (MvPolynomial.finSuccEquiv K 7) (MvPolynomial.C (- (b 8)⁻¹ * b 0)) (MvPolynomial.X 0 ^ 2), map_pow, hfin_C (- (b 8)⁻¹ * b 0), MvPolynomial.finSuccEquiv_X_zero]
    have hsum7 : (MvPolynomial.finSuccEquiv K 7)
          (∑ i : Fin 7, MvPolynomial.C (- (b 8)⁻¹ * b i.succ.castSucc.castSucc) *
            MvPolynomial.X i.succ ^ 2) =
        Polynomial.C (∑ i : Fin 7,
          MvPolynomial.C (- (b 8)⁻¹ * b i.succ.castSucc.castSucc) * MvPolynomial.X i ^ 2) := by
      rw [map_sum, map_sum Polynomial.C]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, hfin_C, MvPolynomial.finSuccEquiv_X_succ, ← Polynomial.C_pow,
        ← Polynomial.C_mul]
    rw [hsum7]
    dsimp [P7]
    rw [Polynomial.C_add, add_assoc, add_comm (Polynomial.C (MvPolynomial.C (- (b 8)⁻¹ * b 0)) * _),
      ← add_assoc]
  have hφP : φ P = Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2 := by
    change Polynomial.map (algebraMap R7 E7) ((MvPolynomial.finSuccEquiv K 7) P) = _
    rw [hfin]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X]
    rfl
  have hφ_eq : (φ p) ^ 2 = (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * (φ (q : R)) ^ 2 := by
    have := congrArg φ hpoly_eq
    simpa only [map_pow, map_mul, hφP] using this
  exact poly_not_sq_of_quad hu hv hq'_ne hφ_eq

lemma quadric_isotropic_point {K : Type*} [Field K] [NeZero (2 : K)]
    (b : Fin 10 → K) (hb : ∀ j : Fin 10, b j ≠ 0) :
    let R := MvPolynomial (Fin 8) K
    let L := FractionRing R
    let δ : L := - algebraMap K L (b 8)⁻¹ *
      (algebraMap K L (b 9) +
        ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2)
    let Q := QuadraticAlgebra L δ 0
    ∃ y : Fin 10 → Q, y ≠ 0 ∧ (∑ j : Fin 10, algebraMap K Q (b j) * y j ^ 2) = 0 := by
  dsimp only
  set R := MvPolynomial (Fin 8) K
  set L := FractionRing R
  set δ : L := - algebraMap K L (b 8)⁻¹ *
      (algebraMap K L (b 9) +
        ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2)
  set Q := QuadraticAlgebra L δ 0
  let y : Fin 10 → Q := fun j =>
    if h8 : j.val < 8 then
      algebraMap L Q (algebraMap R L (MvPolynomial.X ⟨j.val, h8⟩))
    else if j.val = 8 then
      QuadraticAlgebra.omega
    else
      1
  have hy8 : y 8 = QuadraticAlgebra.omega := by dsimp [y]
  have hy9 : y 9 = 1 := by dsimp [y]
  refine ⟨y, ?_, ?_⟩
  · intro hy0
    exact one_ne_zero (hy9.symm.trans (congrFun hy0 9))
  · have hsum10 : (∑ j : Fin 10, algebraMap K Q (b j) * y j ^ 2) =
        (∑ k : Fin 8, algebraMap K Q (b k.castSucc.castSucc) * y k.castSucc.castSucc ^ 2) +
          algebraMap K Q (b 8) * y 8 ^ 2 + algebraMap K Q (b 9) * y 9 ^ 2 := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      rfl
    rw [hsum10]
    have hyk : ∀ k : Fin 8, y k.castSucc.castSucc =
        algebraMap L Q (algebraMap R L (MvPolynomial.X k)) := by
      intro k
      dsimp [y]
      rw [if_pos k.isLt]
    have homega_sq : (QuadraticAlgebra.omega : Q) ^ 2 = algebraMap L Q δ := by
      simpa [sq] using (QuadraticAlgebra.omega_mul_omega_eq_algebraMap (a := δ) (b := (0 : L)))
    have halg : ∀ c : K, algebraMap K Q c = algebraMap L Q (algebraMap K L c) := fun _ => rfl
    simp only [hy8, hy9, hyk, homega_sq, one_pow, mul_one, halg]
    have hpull :
        (∑ k : Fin 8, algebraMap L Q (algebraMap K L (b k.castSucc.castSucc)) *
            algebraMap L Q (algebraMap R L (MvPolynomial.X k)) ^ 2) +
          algebraMap L Q (algebraMap K L (b 8)) * algebraMap L Q δ +
          algebraMap L Q (algebraMap K L (b 9)) =
        algebraMap L Q
          ((∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
              (algebraMap R L (MvPolynomial.X k)) ^ 2) +
            algebraMap K L (b 8) * δ + algebraMap K L (b 9)) := by
      simp only [map_add, map_sum, map_mul, map_pow]
    rw [hpull]
    have hb8_ne : algebraMap K L (b 8) ≠ 0 :=
      fun h => hb 8 ((algebraMap K L).injective (h.trans (map_zero _).symm))
    have hinner :
        (∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
            (algebraMap R L (MvPolynomial.X k)) ^ 2) +
          algebraMap K L (b 8) * δ + algebraMap K L (b 9) = 0 := by
      dsimp [δ]
      rw [map_inv₀]
      have hmul : algebraMap K L (b 8) * (- (algebraMap K L (b 8))⁻¹) = -1 := by
        rw [mul_neg, mul_inv_cancel₀ hb8_ne]
      linear_combination
        ((algebraMap K L (b 9) +
          ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
            (algebraMap R L (MvPolynomial.X k)) ^ 2)) * hmul
    rw [hinner, map_zero]

lemma anisotropic_ten_coeff_ne_zero {K : Type*} [Field K] (b : Fin 10 → K)
    (hb : ∀ y : Fin 10 → K, (∑ j : Fin 10, b j * y j ^ 2) = 0 → y = 0) :
    ∀ j : Fin 10, b j ≠ 0 := by
  classical
  intro j₀ hj₀
  let e : Fin 10 → K := Pi.single j₀ 1
  have hsum : (∑ j : Fin 10, b j * e j ^ 2) = 0 := by
    rw [Finset.sum_eq_single j₀]
    · simp [e, hj₀]
    · intro j _ hne
      simp [e, Pi.single_eq_of_ne hne]
    · intro h
      exact absurd (Finset.mem_univ j₀) h
  have h0 : e j₀ = 0 := congrFun (hb e hsum) j₀
  simp [e] at h0


open QuadraticMap QuadraticForm

-- Adapted from Open Math Agents, proofs/KaplanskyUInvariant.u_invariant_values.variants.even.lean
-- (KaplanskyEven.not_mem_anisotropicDims_of_ge, Apache 2.0).
/-- Once all diagonals of dimension `k` are isotropic, every larger quadratic form is isotropic. -/
theorem not_mem_anisotropicDims_of_ge {F : Type} [Field F] [NeZero (2 : F)] {k n : ℕ}
    (split : ∀ w : Fin k → F, ∃ v : Fin k → F, v ≠ 0 ∧ (∑ i, w i * v i^2) = 0)
    (hn : k ≤ n) : n ∉ anisotropicDims F := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hn
  rintro hmem
  obtain ⟨Q, hQ⟩ := mem_anisotropicDims_iff.mp hmem
  have := invertibleOfNonzero (two_ne_zero : (2 : F) ≠ 0)
  obtain ⟨w, ⟨e⟩⟩ := Q.equivalent_weightedSumSquares
  have hW : (weightedSumSquares F w).Anisotropic := by
    intro v hv
    have h0 : Q (e.symm v) = 0 := by
      rw [← e.map_app (e.symm v)]
      simpa using hv
    simpa using hQ _ h0
  have hm : Module.finrank F (Fin (k+s) → F) = k+s := by simp
  generalize Module.finrank F (Fin (k+s) → F) = N at w hW hm
  subst N
  obtain ⟨v, hne, hz⟩ := split (fun i => w (i.castAdd s))
  let u : Fin (k+s) → F := Fin.append v (fun _ : Fin s => 0)
  have hu : weightedSumSquares F w u = 0 := by
    simpa only [weightedSumSquares_apply, smul_eq_mul, Fin.sum_univ_add,
      u, Fin.append_left, Fin.append_right, zero_pow (by decide : 2≠0), zero_mul, mul_zero, Finset.sum_const_zero, add_zero,
      ← _root_.sq] using hz
  have zero := hW u hu
  apply hne
  funext i
  simpa [u] using congr_fun zero (i.castAdd s)

/-- 若每个有限元组及给定系数都来自同一层，则该层的各向异性可用于极限域。 -/
lemma anisotropic_of_lifts {F : Type} [Field F] {n : ℕ} (a : Fin n → F)
    (lift : ∀ v : Fin n → F, ∃ (K : Type) (_ : Field K) (c : Fin n → K) (j : K →+* F)
      (w : Fin n → K), (∀ x : Fin n → K, (∑ i, c i * x i ^ 2) = 0 → x = 0) ∧
        a = j ∘ c ∧ v = j ∘ w) :
    (weightedSumSquares F a).Anisotropic := by
  intro v hv
  obtain ⟨K, _, c, j, w, h, rfl, rfl⟩ := lift v
  have hw : w = 0 := h w (by
    apply j.injective
    simpa only [weightedSumSquares_apply, smul_eq_mul, _root_.sq, Function.comp_apply,
      map_sum, map_mul, map_zero] using hv)
  funext i
  simp [hw]

/-- 构造的域可数、特征为零，并包含九个不定元的有理函数域。 -/
theorem countable_witness (tower : H1) (joint : H2) (parity : H3) (seed : H4) :
    ∃ (F : Type) (_ : Field F) (_ : CharZero F) (_ : Countable F)
      (_ : FractionRing (MvPolynomial (Fin 9) ℚ) →+* F), IsGreatest (anisotropicDims F) 9 := by
  let R := MvPolynomial (Fin 9) ℚ
  let G := FractionRing R
  let a₀ : Fin 9 → G := fun i => algebraMap R G (MvPolynomial.X i)
  let _ : Countable R := countable_mvPolynomial_fin 9 ℚ
  let _ : Countable G := countable_fractionRing R
  obtain ⟨P, base, aniso, transport⟩ := parity
  obtain ⟨high, high_of_division, advance⟩ := joint
  let good (K : Type) [Field K] (a : Fin 9 → K) := P K a ∧ (∀ i, a i ≠ 0) ∧ high K a
  have initial : good G a₀ := ⟨base, seed.1, high_of_division G a₀ seed.2⟩
  obtain ⟨F, _, _, _, f, kill, lift⟩ := tower G a₀ good initial (by
    intro K _ _ a h b hb R' T d hd
    obtain ⟨hp, ha, hi⟩ := h
    obtain ⟨hj, nextIndex⟩ := advance K a ha hi b hb
    let j := algebraMap K (QuadraticAlgebra T d 0)
    exact ⟨@transport K _ _ a hp ha b hb hj hd,
      fun i => (map_ne_zero_iff j j.injective).mpr (ha i), @nextIndex hd⟩)
  refine ⟨F, inferInstance, inferInstance, inferInstance, f, ?_, ?_⟩
  · rw [mem_anisotropicDims_iff]
    refine ⟨_, anisotropic_of_lifts (f ∘ a₀) ?_⟩
    intro v
    obtain ⟨K, _, _, c, j, w, ⟨hp, hc, _⟩, eq, ev⟩ := lift 9 v
    exact ⟨K, inferInstance, c, j, w, aniso K c hp hc, eq, ev⟩
  · intro n hn
    by_contra! hl
    exact not_mem_anisotropicDims_of_ge kill (by omega : 10 ≤ n) hn

theorem main : H1 → H2 → H3 → H4 → type_of% @KaplanskyUInvariant.u_invariant_values.variants.nine := by
  intro tower joint parity seed
  obtain ⟨F, _, _, _, _, h⟩ := countable_witness tower joint parity seed
  exact ⟨F, inferInstance, inferInstance, h⟩

end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R4
