import OMAStatements.S_mo_86990

open NumberField NumberField.IsCMField Polynomial

namespace CyclotomicBound

variable (K : Type) [Field K] [NumberField K]

-- 二次 Gauss 和给出虚二次子域中的平方根。
private lemma sqrt_neg (p : ℕ) [Fact p.Prime] [IsCyclotomicExtension {p} ℚ K]
    (hp : p % 4 = 3) : ∃ z : K, z ^ 2 = -(p : K) := by
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  let χ := (quadraticChar (ZMod p)).ringHomComp (algebraMap ℤ K)
  have hinj : Function.Injective (algebraMap ℤ K) := Int.cast_injective
  have hcχ : χ ≠ 1 := (MulChar.ringHomComp_ne_one_iff hinj).mpr (quadraticChar_ne_one hc)
  have hψ := AddChar.zmodChar_primitive_of_primitive_root p
    (IsCyclotomicExtension.zeta_spec p ℚ K)
  refine ⟨_, (gaussSum_sq hcχ ((quadraticChar_isQuadratic (ZMod p)).comp _) hψ).trans ?_⟩
  simp only [χ, MulChar.ringHomComp_apply, quadraticChar_neg_one hc, ZMod.card,
    ZMod.χ₄_nat_eq_if_mod_four, hp, show p % 2 ≠ 0 by omega]
  norm_num

-- 在任一复嵌入下，负数的平方根被共轭送到相反数。
private lemma conj_sqrt [IsCMField K] (p : ℕ) (hp : 0 < p)
    (z : K) (hz : z ^ 2 = -(p : K)) : complexConj K z = -z := by
  have hsq : complexConj K z ^ 2 = z ^ 2 := by
    rw [← map_pow, hz, map_neg, map_natCast]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he | he
  · let φ : K →+* ℂ := Classical.choice (inferInstance : Nonempty _)
    have hh : (Complex.normSq (φ z) : ℂ) = -(p : ℂ) := by
      rw [← Complex.mul_conj, ← complexEmbedding_complexConj, he,
        ← pow_two, ← map_pow, hz, map_neg, map_natCast]
    have heq : Complex.normSq (φ z) = -(p : ℝ) := by exact_mod_cast hh
    have := Complex.normSq_nonneg (φ z)
    linarith [show 0 < (p : ℝ) by positivity]
  · exact he

private lemma quadratic_integer (p n m t : ℕ) [Fact p.Prime] [IsCyclotomicExtension {p} ℚ K]
    [IsCMField K] (hp : p % 4 = 3) (he : p + t ^ 2 = 4 * m ^ n) :
    ∃ a : 𝓞 K, a + ringOfIntegersComplexConj K a = (t : 𝓞 K) ∧
      a * ringOfIntegersComplexConj K a = (m : 𝓞 K) ^ n := by
  obtain ⟨z, hz⟩ := sqrt_neg K p hp
  let x : K := (t + z) / 2
  have hsum : x + complexConj K x = (t : K) := by
    dsimp only [x]
    rw [map_div₀, map_add, map_natCast, map_ofNat, conj_sqrt K p (by omega) z hz]
    ring
  have he' : (p : K) + (t : K) ^ 2 = 4 * (m : K) ^ n := by exact_mod_cast he
  have hpoly : x ^ 2 - (t * x - (m : K) ^ n) = 0 := by
    dsimp only [x]
    linear_combination (hz - he') / 4
  have hi : IsIntegral ℤ x := by
    refine ⟨X ^ 2 - (C (t : ℤ) * X - C ((m : ℤ) ^ n)), monic_X_pow_sub ?_, ?_⟩
    · compute_degree!
    · rw [← aeval_def, map_sub, map_pow, aeval_X, map_sub, map_mul, aeval_X, aeval_C, aeval_C,
        map_pow, map_natCast, map_natCast]
      exact hpoly
  let a : 𝓞 K := ⟨x, hi⟩
  refine ⟨a, ?_, ?_⟩
  · apply RingOfIntegers.coe_injective
    rw [map_add, map_natCast]
    exact hsum
  · apply RingOfIntegers.coe_injective
    rw [map_mul, map_pow, map_natCast]
    change x * complexConj K x = (m : K) ^ n
    linear_combination x * hsum - hpoly

-- 利用整幂基在分裂素数 q 处约化。
private lemma reduction (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    [IsCyclotomicExtension {p} ℚ K] (hd : p ∣ q - 1) :
    Nonempty (𝓞 K →+* ZMod q) := by
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card (G := (ZMod q)ˣ) p
    (by rw [ZMod.card_units]; exact hd)
  have hu' : IsPrimitiveRoot (u : ZMod q) p :=
    IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr hu)
  have hζ := IsCyclotomicExtension.zeta_spec p ℚ K
  refine ⟨(hζ.integralPowerBasis.lift (u : ZMod q) ?_).toRingHom⟩
  rw [hζ.integralPowerBasis_gen, ← RingOfIntegers.minpoly_coe]
  change aeval (u : ZMod q) (minpoly ℤ (IsCyclotomicExtension.zeta p ℚ K)) = 0
  rw [← cyclotomic_eq_minpoly hζ (NeZero.pos p),
    aeval_def, eval₂_eq_eval_map, map_cyclotomic]
  exact hu'.isRoot_cyclotomic (NeZero.pos p)

-- 类群的阶消去每个理想类。
private lemma principal_power (I : Ideal (𝓞 K)) : (I ^ classNumber K).IsPrincipal := by
  by_cases hI : I = 0
  · rw [hI, zero_pow (classNumber_ne_zero K), Ideal.zero_eq_bot]
    exact bot_isPrincipal
  have hi := mem_nonZeroDivisors_of_ne_zero hI
  rw [← ClassGroup.mk0_eq_one_iff (pow_mem hi (classNumber K)),
    ← SubmonoidClass.mk_pow I hi, map_pow]
  exact pow_card_eq_one

private lemma associated_power (a b : 𝓞 K) (m t n : ℕ) (hc : t.Coprime m)
    (hs : a + b = t) (hm : a * b = (m : 𝓞 K) ^ n) :
    ∃ (x : 𝓞 K) (u : (𝓞 K)ˣ), x ^ n * ↑u = a ^ classNumber K := by
  have hab : IsCoprime a b := by
    have h : IsCoprime (t : 𝓞 K) ((m : 𝓞 K) ^ n) := hc.cast.pow_right
    rw [← hs, ← hm] at h
    obtain ⟨v, w, hw⟩ := h
    exact ⟨v + w * b, v, by linear_combination hw⟩
  have he : Ideal.span {a} * Ideal.span {b} = Ideal.span {(m : 𝓞 K)} ^ n := by
    rw [Ideal.span_singleton_mul_span_singleton, hm, Ideal.span_singleton_pow]
  obtain ⟨I, hI⟩ := exists_eq_pow_of_mul_eq_pow_of_coprime
    ((Ideal.isCoprime_span_singleton_iff a b).mpr hab) he
  obtain ⟨⟨x, hx⟩⟩ := principal_power K I
  rw [Ideal.submodule_span_eq] at hx
  refine ⟨x, Ideal.span_singleton_eq_span_singleton.mp ?_⟩
  rw [← Ideal.span_singleton_pow, ← hx, pow_right_comm,
    ← hI, Ideal.span_singleton_pow]

-- CM 域中 u / ū 是单位根。取 d 次幂即消去生成元的单位歧义。
private lemma unit_conj_pow [IsCMField K] (p d : ℕ) [Fact p.Prime]
    [IsCyclotomicExtension {p} ℚ K] (hd : 2 * p ∣ d) (u : (𝓞 K)ˣ) :
    (u : 𝓞 K) ^ d = ringOfIntegersComplexConj K ↑u ^ d := by
  have ht : NumberField.Units.torsionOrder K ∣ d := by
    rw [IsCyclotomicExtension.Rat.torsionOrder_eq (n := p)]
    split
    · exact dvd_trans (dvd_mul_left p 2) hd
    · exact hd
  let w := unitsMulComplexConjInv K u
  have hw : w ^ d = 1 := by
    obtain ⟨k, rfl⟩ := ht
    have h : w ^ NumberField.Units.torsionOrder K = 1 := pow_card_eq_one'
    rw [pow_mul, h, one_pow]
  have hu : (u * (unitsComplexConj K u)⁻¹) ^ d = 1 :=
    congrArg (fun z : NumberField.Units.torsion K => z.val) hw
  rw [mul_pow, inv_pow, mul_inv_eq_one] at hu
  exact congrArg (fun v : (𝓞 K)ˣ => v.val) hu

private lemma reduce_power {q n d : ℕ} [Fact q.Prime] (hq : q - 1 = n * d)
    (f : 𝓞 K →+* ZMod q) (a x u : 𝓞 K) (ha : f a ≠ 0)
    (he : x ^ n * u = a ^ classNumber K) :
    (f a ^ classNumber K) ^ d = f u ^ d := by
  have hn : n ≠ 0 := by
    have := (Fact.out : q.Prime).one_lt
    rintro rfl
    rw [zero_mul] at hq
    omega
  have h := congrArg f he
  rw [map_mul, map_pow, map_pow] at h
  have hx : f x ≠ 0 := by
    intro hx
    rw [hx, zero_pow hn, zero_mul] at h
    exact pow_ne_zero _ ha h.symm
  rw [← h, mul_pow, ← pow_mul, ← hq, ZMod.pow_card_sub_one_eq_one hx, one_mul]

private lemma root_pair {q : ℕ} [Fact q.Prime] (x y r s : ZMod q)
    (hs : x + y = r + s) (hm : x * y = r * s) :
    (x = r ∧ y = s) ∨ (x = s ∧ y = r) := by
  have h : (x - r) * (x - s) = 0 := by linear_combination x * hs - hm
  rcases mul_eq_zero.mp h with e | e
  · left
    rw [sub_eq_zero.mp e] at hs ⊢
    exact ⟨rfl, add_left_cancel hs⟩
  · right
    rw [sub_eq_zero.mp e, add_comm r] at hs
    exact ⟨sub_eq_zero.mp e, add_left_cancel hs⟩

private lemma bound (p n m t q d : ℕ) [Fact p.Prime] [Fact q.Prime]
    [IsCyclotomicExtension {p} ℚ K] (r s : ZMod q)
    (hp : p % 4 = 3) (he : p + t ^ 2 = 4 * m ^ n) (hc : t.Coprime m)
    (hq : q - 1 = n * d) (hd : 2 * p ∣ d)
    (hs : r + s = (t : ZMod q)) (hm : r * s = (m : ZMod q) ^ n)
    (hr : IsPrimitiveRoot ((r / s) ^ d) n) :
    n ∣ classNumber K ∧ n ≤ classNumber K := by
  let : IsCMField K :=
    IsCyclotomicExtension.Rat.isCMField K (S := {p}) ⟨p, rfl, by omega⟩
  obtain ⟨a, ha, hb⟩ := quadratic_integer K p n m t hp he
  let c := ringOfIntegersComplexConj K
  obtain ⟨x, u, hu⟩ := associated_power K a (c a) m t n hc ha hb
  have hpd : p ∣ d := dvd_trans (dvd_mul_left p 2) hd
  obtain ⟨f⟩ := reduction K p q (hq.symm ▸ dvd_mul_of_dvd_right hpd n)
  have pair := root_pair (f a) (f (c a)) r s
    (by rw [← map_add, ha, map_natCast, hs])
    (by rw [← map_mul, hb, map_pow, map_natCast, hm])
  have hnd : 0 < n * d := by rw [← hq]; exact Nat.sub_pos_of_lt (Fact.out : q.Prime).one_lt
  have nz := div_ne_zero_iff.mp ((pow_ne_zero_iff (Nat.pos_of_mul_pos_left hnd).ne').mp
    (hr.ne_zero (Nat.pos_of_mul_pos_right hnd).ne'))
  have hnz : f a ≠ 0 ∧ f (c a) ≠ 0 := by
    rcases pair with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₁, h₂]; exact nz
    · rw [h₁, h₂]; exact nz.symm
  have hu' := congrArg c hu
  rw [map_mul, map_pow, map_pow] at hu'
  have hpow : (f a ^ classNumber K) ^ d = (f (c a) ^ classNumber K) ^ d := by
    rw [reduce_power K hq f a x ↑u hnz.1 hu, reduce_power K hq f _ _ _ hnz.2 hu',
      ← map_pow, ← map_pow, unit_conj_pow K p d hd u]
  have hdvd : n ∣ classNumber K := by
    apply hr.dvd_of_pow_eq_one
    rw [pow_right_comm, div_pow, div_pow,
      div_eq_one_iff_eq (pow_ne_zero _ (pow_ne_zero _ nz.2))]
    rcases pair with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rwa [h₁, h₂] at hpow
    · rw [h₁, h₂] at hpow
      exact hpow.symm
  exact ⟨hdvd, Nat.le_of_dvd (classNumber_pos K) hdvd⟩

-- 将较大的有限域幂运算化为自然数同余，避免逐次展开 ZMod 乘法。
private lemma ratio_pow (q a b d z : ℕ) [Fact q.Prime] (hb : (b : ZMod q) ≠ 0)
    (he : a ^ d % q = z * b ^ d % q) :
    ((a : ZMod q) / b) ^ d = (z : ZMod q) := by
  rw [div_pow, div_eq_iff (pow_ne_zero d hb), ← Nat.cast_pow, ← Nat.cast_pow,
    ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff']
  exact he

end CyclotomicBound

open CyclotomicBound

theorem OMA.solution : type_of% @OMA.S_mo_86990.main := by
  intro K _ _
  refine ⟨bound K, ?_, ?_, ?_⟩
  · intro hK
    let : Fact (Nat.Prime 23) := ⟨by norm_num⟩
    let : Fact (Nat.Prime 139) := ⟨by norm_num⟩
    refine bound K 23 3 2 3 139 46 124 18 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) ?_
    have e : ((124 / 18 : ZMod 139) ^ 46) = 42 :=
      ratio_pow 139 124 18 46 42 (by decide) (by decide)
    rw [e]
    refine IsPrimitiveRoot.mk_of_lt _ (by decide) (by decide) ?_
    intro i hi hi'
    interval_cases i <;> decide
  · intro hK
    let : Fact (Nat.Prime 47) := ⟨by norm_num⟩
    let : Fact (Nat.Prime 941) := ⟨by norm_num⟩
    refine bound K 47 5 2 9 941 188 217 733 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) ?_
    have e : ((217 / 733 : ZMod 941) ^ 188) = 412 :=
      ratio_pow 941 217 733 188 412 (by decide) (by decide)
    rw [e]
    refine IsPrimitiveRoot.mk_of_lt _ (by decide) (by decide) ?_
    intro i hi hi'
    interval_cases i <;> decide
  · intro hK
    let : Fact (Nat.Prime 751) := ⟨by norm_num⟩
    let : Fact (Nat.Prime 22531) := ⟨by norm_num⟩
    refine bound K 751 15 2 361 22531 1502 4060 18832 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) ?_
    have e : ((4060 / 18832 : ZMod 22531) ^ 1502) = 17138 := by
      have h₁ : (4060 / 18832 : ZMod 22531) ^ 150 = 21448 :=
        ratio_pow 22531 4060 18832 150 21448 (by decide) (by decide)
      have h₂ : (4060 / 18832 : ZMod 22531) ^ 2 = 19905 :=
        ratio_pow 22531 4060 18832 2 19905 (by decide) (by decide)
      rw [show 1502 = 150 * 10 + 2 by rfl, pow_add, pow_mul, h₁, h₂]
      decide
    rw [e]
    refine IsPrimitiveRoot.mk_of_lt _ (by decide) (by decide) ?_
    intro i hi hi'
    interval_cases i <;> decide
