import OMAStatements.S_mo_126849

/-!
# 三次扭曲的周期障碍

设 w 为本原三次单位根，K = ℚ(w)，β = 3w − 2。证明对四组数据同时应用题设会产生矛盾。

* 对 d = 1, 19, 19² 取曲线 y² + d y = x³，先用平凡模数。用 Jacobi 和验证
  Frobenius 迹，再由三次互反律确定三个 Grössencharacter。三条曲线的周期格分别为
  (Ω / rⁱ) ℤ[w]，其中 r³ = 19，d = 19ⁱ。
* 对 d = 1 再取模数 (β)。直接用素理想的分解判据证明射线类域为 L = K(∛β)。
  令 η 为非平凡三次射线类特征。所得系数向量是 η³、η、η² 三种扭曲的 L 线性组合。
* 用 z ↦ z + k/19 的平移比较上述展开，删去 19 的倍数项。两项非平凡扭曲的
  Gauss 和引入 s 和 s²，其中 s³ 是 β 的共轭。由于 1, s, s² 在 L 上线性无关，
  比较公共主同余子群上的周期可知，两项非平凡扭曲的系数都必须为零。
  于是整个共轭轨道只能张成一条直线，而第 1、4 项已能区分 η³ 与 η 两种扭曲。
-/

namespace MO126
open NumberField
noncomputable section
variable {K : Type} [Field K] [NumberField K]
def beta (w : 𝓞 K) : 𝓞 K := 3*w-2
def bIdeal (w : 𝓞 K) := Ideal.span {beta w}
def fIdeal (K : Type) [Field K] [NumberField K] := Ideal.span {(3 : 𝓞 K)}
def ChiOK (w : 𝓞 K) (χ : MulChar (ZMod 19) (𝓞 K)) : Prop :=
  χ ≠ 1 ∧ χ^3 = 1 ∧ ∀ n : ℤ, beta w ∣ χ n - (n : 𝓞 K)^6
def Primary (I : Ideal (𝓞 K)) (a : 𝓞 K) : Prop :=
  I = Ideal.span {a} ∧ (3 : 𝓞 K) ∣ a-1
def EvalOK (w : 𝓞 K) (ev : 𝓞 K →+* ZMod 19) : Prop :=
  ev w = 7 ∧ ∀ x, ev x = 0 ↔ beta w ∣ x
def includeC [Algebra K ℂ] (x : 𝓞 K) : ℂ := algebraMap K ℂ (x : K)
end
end MO126

namespace MO126
open NumberField OMA.S_mo_126849
noncomputable section
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
def cond (K : Type) [Field K] [NumberField K] (i : ℕ) : Ideal (𝓞 K) :=
  if i = 0 then fIdeal K else Ideal.span {(57 : 𝓞 K)}
def PsiSpec (ev : 𝓞 K →+* ZMod 19) (χ : MulChar (ZMod 19) (𝓞 K))
    (i : ℕ) (ψ : Ideal (𝓞 K) →* ℂ) : Prop :=
  (∀ I, ¬ IsCoprime I (fIdeal K) → ψ I = 0) ∧
  ∀ I a, Primary I a →
    ψ I = includeC (a * (χ (Ideal.absNorm I) * χ (ev a)) ^ i)
def EtaSpec (ev : 𝓞 K →+* ZMod 19) (χ : MulChar (ZMod 19) (𝓞 K))
    (η : Ideal (𝓞 K) →* ℂ) : Prop :=
  ∀ a, η (Ideal.span {a}) = includeC (χ (ev a))
end
end MO126

namespace MO126
open UpperHalfPlane CongruenceSubgroup
-- 在某一主同余子群上由全纯原函数实现的系数，周期属于 ΩK。
noncomputable def Good (K : Type) [Field K] [Algebra K ℂ] (Ω : ℂ) (a : ℕ → ℂ) : Prop :=
  ∃ (M : ℕ) (_ : NeZero M) (F : ℍ → ℂ) (g : ℍ → ℂ) (C : ℝ),
    (∀ z : ℍ, HasDerivAt (fun w : ℂ => F (ofComplex w)) (g z) (z:ℂ)) ∧
    (∀ z : ℍ, ‖g z‖ ≤ C / z.im) ∧
    (∀ z : ℍ, HasSum (fun n : ℕ => 2 * Real.pi * Complex.I * a n *
      (Complex.exp (2 * Real.pi * Complex.I * (z:ℂ)))^n) (g z)) ∧
    ∀ γ ∈ Gamma M, ∀ z : ℍ, ∃ t : K, F (γ • z) - F z = Ω * algebraMap K ℂ t
end MO126

namespace MO126.Prim
open NumberField IsCyclotomicExtension.Rat
variable {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K] {w : 𝓞 K}

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
private lemma rootK (hw : IsPrimitiveRoot w 3) : IsPrimitiveRoot (w : K) 3 :=
  hw.map_of_injective RingOfIntegers.coe_injective

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
private lemma ramified (hw : IsPrimitiveRoot w 3) : Associated ((w-1)^2) (3 : 𝓞 K) := by
  simpa only [Nat.cast_ofNat, Nat.reduceSub] using!
    associated_zeta_sub_one_pow_prime 3 (rootK hw)

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
private lemma dvd_three (hw : IsPrimitiveRoot w 3) : w-1 ∣ (3 : 𝓞 K) :=
  (dvd_pow_self _ (by decide : 2 ≠ 0)).trans (ramified hw).dvd

private lemma residues (hw : IsPrimitiveRoot w 3) (x : 𝓞 K) :
    w-1 ∣ x ∨ w-1 ∣ x-1 ∨ w-1 ∣ x+1 :=
  Three.lambda_dvd_or_dvd_sub_one_or_dvd_add_one (rootK hw) x

-- 先固定生成元的符号，再按第二位余类选取 1、w 或 w²。
private lemma lift_unit (hw : IsPrimitiveRoot w 3) {y : 𝓞 K} (hy : w-1 ∣ y-1) :
    ∃ u : (𝓞 K)ˣ, (3 : 𝓞 K) ∣ y - ↑u := by
  obtain ⟨t, ht⟩ := hy
  have hu := hw.isUnit (by decide)
  have hd := (ramified hw).dvd'
  rw [sq] at hd
  rcases residues hw t with h | h | h
  · refine ⟨1, ?_⟩
    rw [Units.val_one, ht]
    exact hd.trans (mul_dvd_mul_left _ h)
  · refine ⟨hu.unit, ?_⟩
    rw [hu.unit_spec, show y - w = (w-1)*(t-1) by linear_combination ht]
    exact hd.trans (mul_dvd_mul_left _ h)
  · refine ⟨(hu.pow 2).unit, ?_⟩
    have hp : w-1 ∣ w+2 := by
      rw [show w + 2 = w - 1 + 3 by ring]
      exact dvd_add dvd_rfl (dvd_three hw)
    rw [(hu.pow 2).unit_spec, show y - w^2 = (w-1)*(t+1-(w+2)) by linear_combination ht]
    exact hd.trans (mul_dvd_mul_left _ (dvd_sub h hp))

theorem primary_exists (hw : IsPrimitiveRoot w 3) (I : Ideal (𝓞 K))
    (hI : IsCoprime I (fIdeal K)) : ∃ a, Primary I a := by
  let : IsPrincipalIdealRing (𝓞 K) := three_pid K
  let x := Submodule.IsPrincipal.generator I
  have hx : I = Ideal.span {x} := (Ideal.span_singleton_generator I).symm
  rw [hx, fIdeal, Ideal.isCoprime_span_singleton_iff] at hI
  have hs : ∃ y : 𝓞 K, I = Ideal.span {y} ∧ w-1 ∣ y-1 := by
    rcases residues hw x with h | h | h
    · exact ((rootK hw).zeta_sub_one_prime'.not_isUnit (hI.isUnit_of_dvd' h (dvd_three hw))).elim
    · exact ⟨x, hx, h⟩
    · refine ⟨-x, by rw [Ideal.span_singleton_neg, ← hx], ?_⟩
      rw [show -x - 1 = -(x+1) by ring]
      exact h.neg_right
  obtain ⟨y, hy, hy1⟩ := hs
  obtain ⟨u, hu⟩ := lift_unit hw hy1
  refine ⟨y * ↑u⁻¹, hy.trans (Ideal.span_singleton_eq_span_singleton.mpr ⟨u⁻¹, rfl⟩), ?_⟩
  simpa only [sub_mul, Units.mul_inv] using dvd_mul_of_dvd_left hu (↑u⁻¹ : 𝓞 K)

theorem primary_unique (hw : IsPrimitiveRoot w 3) {I : Ideal (𝓞 K)} {a b : 𝓞 K}
    (ha : Primary I a) (hb : Primary I b) : a = b := by
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp (ha.1.symm.trans hb.1)
  have hd : (3 : 𝓞 K) ∣ ↑u - 1 := by
    rw [show (↑u : 𝓞 K) - 1 = (b - 1) - (a - 1) * ↑u by rw [← hu]; ring]
    exact dvd_sub hb.2 (dvd_mul_of_dvd_left ha.2 _)
  rcases Three.eq_one_or_neg_one_of_unit_of_congruent (rootK hw) u
      ⟨1, by rw [Int.cast_one]; exact (ramified hw).dvd.trans hd⟩ with rfl | rfl
  · simpa using hu
  · have h1 : (3 : 𝓞 K) ∣ 1 := by
      rw [Units.val_neg, Units.val_one] at hd
      convert dvd_add (dvd_refl (3 : 𝓞 K)) hd using 1
      ring
    exact ((rootK hw).zeta_sub_one_prime'.not_isUnit
      (isUnit_of_dvd_one ((dvd_three hw).trans h1))).elim

private lemma norm_element (hw : IsPrimitiveRoot w 3) (m n : ℤ) :
    Algebra.norm ℤ ((m : 𝓞 K) + n*w) = m^2 - m*n + n^2 := by
  classical
  have hc : (Finset.univ : Finset (K →ₐ[ℚ] ℂ)).card = 2 := by
    rw [Finset.card_univ, AlgHom.card, IsCyclotomicExtension.Rat.finrank 3 K,
      Nat.totient_prime Nat.prime_three]
  obtain ⟨σ, τ, hστ, he⟩ := Finset.card_eq_two.mp hc
  have hn : σ (w : K) ≠ τ (w : K) := by
    intro heq
    apply hστ
    apply ((rootK hw).powerBasis ℚ).algHom_ext
    rwa [IsPrimitiveRoot.powerBasis_gen]
  have hr (ρ : K →ₐ[ℚ] ℂ) : ρ (w : K)^2 + ρ (w : K) + 1 = 0 := by
    have hw' : (w : K)^2 + (w : K) + 1 = 0 := by
      simpa using (rootK hw).isRoot_cyclotomic (by decide)
    simpa only [map_add, map_pow, map_one, map_zero] using congrArg ρ hw'
  have hs : σ (w : K) + τ (w : K) + 1 = 0 := by
    apply (mul_eq_zero.mp (show (σ (w : K) - τ (w : K)) *
      (σ (w : K) + τ (w : K) + 1) = 0 by linear_combination hr σ - hr τ)).resolve_left
    exact sub_ne_zero.mpr hn
  have hp : σ (w : K) * τ (w : K) = 1 := by
    linear_combination σ (w : K) * hs - hr σ
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int]
  apply (algebraMap ℚ ℂ).injective
  rw [Algebra.norm_eq_prod_embeddings, he, Finset.prod_insert (by simpa using hστ),
    Finset.prod_singleton]
  simp only [map_add, map_mul, map_intCast,
    Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, map_pow, map_sub]
  linear_combination (m : ℂ) * n * hs + (n : ℂ)^2 * hp

theorem norm_formula (hw : IsPrimitiveRoot w 3) {I : Ideal (𝓞 K)} {a : 𝓞 K}
    (h : I = Ideal.span {a}) :
    ∀ m n : ℤ, a = m+n*w → (Ideal.absNorm I : ℤ) = m^2-m*n+n^2 := by
  rintro m n rfl
  rw [h, Ideal.absNorm_span_singleton, norm_element hw, ← Int.abs_eq_natAbs, abs_of_nonneg]
  nlinarith [sq_nonneg (m-n), sq_nonneg m, sq_nonneg n]

end MO126.Prim

namespace MO126.Concrete
open NumberField
noncomputable section

variable {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
  {w : 𝓞 K} {χ : MulChar (ZMod 19) (𝓞 K)} {ev : 𝓞 K →+* ZMod 19}

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
private lemma relation (hw : IsPrimitiveRoot w 3) : w^2 + w + 1 = 0 := by
  simpa using hw.isRoot_cyclotomic (by decide)

private lemma integralBasis (hw : IsPrimitiveRoot w 3) :
    ∃ b : PowerBasis ℤ (𝓞 K), b.gen = w ∧ b.dim = 2 := by
  have h : IsPrimitiveRoot (w : K) 3 := hw.map_of_injective RingOfIntegers.coe_injective
  refine ⟨h.integralPowerBasis, h.integralPowerBasis_gen, ?_⟩
  rw [h.integralPowerBasis_dim, Nat.totient_prime (by decide : Nat.Prime 3)]

theorem rep (hw : IsPrimitiveRoot w 3) (a : 𝓞 K) :
    ∃ m n : ℤ, a = m + n*w := by
  obtain ⟨⟨g,d,B,hB⟩, hg, hd⟩ := integralBasis hw
  change g = w at hg
  change d = 2 at hd
  subst g d
  refine ⟨B.repr a 0, B.repr a 1, ?_⟩
  simpa [Fin.sum_univ_two, hB, zsmul_eq_mul] using (B.sum_repr a).symm

theorem evaluation (hw : IsPrimitiveRoot w 3) : ∃ ev, EvalOK w ev := by
  obtain ⟨b, hg, -⟩ := integralBasis hw
  have h : IsPrimitiveRoot (w : K) 3 := hw.map_of_injective RingOfIntegers.coe_injective
  have h7 : Polynomial.aeval (7 : ZMod 19) (minpoly ℤ b.gen) = 0 := by
    rw [hg, ← RingOfIntegers.minpoly_coe, ← Polynomial.cyclotomic_eq_minpoly h (by decide),
      Polynomial.cyclotomic_three, map_add, map_add, map_pow, Polynomial.aeval_X, map_one]
    decide
  let f := (b.lift 7 h7).toRingHom
  have hf : f w = 7 := hg ▸ b.lift_gen 7 h7
  refine ⟨f, hf, fun x => ⟨?_, ?_⟩⟩
  · obtain ⟨m,n,rfl⟩ := rep hw x
    intro hx
    have hz : ((m + n*7 : ℤ) : ZMod 19) = 0 := by simpa [hf] using hx
    obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    have hk' := congrArg (fun t : ℤ => (t : 𝓞 K)) hk
    push_cast at hk'
    refine ⟨k * (-3*w-5) + n*(w+2), ?_⟩
    unfold beta
    linear_combination hk' + (9*k-3*n) * relation hw
  · rintro ⟨y,rfl⟩
    have hz : f (beta w) = 0 := by
      rw [beta, map_sub, map_mul, hf, map_ofNat, map_ofNat]
      decide
    rw [map_mul, hz, zero_mul]

theorem beta_norm (hw : IsPrimitiveRoot w 3) : Ideal.absNorm (bIdeal w) = 19 := by
  obtain ⟨f, hf⟩ := evaluation hw
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨n,rfl⟩ := ZMod.intCast_surjective x
    exact ⟨n, map_intCast f n⟩
  have he : bIdeal w = RingHom.ker f := by
    ext x
    rw [bIdeal, Ideal.mem_span_singleton, RingHom.mem_ker, hf.2]
  rw [he]
  change Nat.card (𝓞 K ⧸ RingHom.ker f) = 19
  rw [Nat.card_congr (RingHom.quotientKerEquivOfSurjective hs).toEquiv,
    Nat.card_eq_fintype_card, ZMod.card]

theorem beta_prime (hw : IsPrimitiveRoot w 3) : Prime (beta w) := by
  have hn := beta_norm hw
  refine Ideal.prime_of_irreducible_absNorm_span ?_ ?_
  · intro h
    simp [bIdeal, h] at hn
  · change Irreducible (Ideal.absNorm (bIdeal w))
    rw [hn]
    exact (Nat.prime_iff.mp (by decide : Nat.Prime 19)).irreducible

private def pick (w : 𝓞 K) (t : ZMod 19) : 𝓞 K :=
  (if t = 1 then 1 else 0) + (if t = 7 then w else 0) + (if t = 11 then w^2 else 0)

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
private lemma readBack (hw : IsPrimitiveRoot w 3) (he : EvalOK w ev)
    {a : 𝓞 K} (ha : a = 0 ∨ a^3 = 1) : pick w (ev a) = a := by
  rcases ha with rfl | h
  · simp +decide [pick]
  obtain ⟨i, hi, rfl⟩ := hw.eq_pow_of_pow_eq_one h
  interval_cases i <;> simp +decide [pick, he.1]

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
private lemma pick_spec (hw : IsPrimitiveRoot w 3) (he : EvalOK w ev) (x : ZMod 19) :
    ev (pick w (x^6)) = x^6 ∧ (x ≠ 0 → pick w (x^6) ^ 3 = 1) := by
  have hx : ∀ t : ZMod 19, t = 0 ∨ t^6 = 1 ∨ t^6 = 7 ∨ t^6 = 11 := by decide
  have h3 : (w^2)^3 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hw.pow_eq_one, one_pow]
  rcases hx x with rfl | h | h | h
  · simp +decide [pick]
  · simp +decide [h, pick]
  · simp +decide [h, pick, he.1, hw.pow_eq_one]
  · simp +decide [h, pick, he.1, h3]

theorem character (hw : IsPrimitiveRoot w 3) : ∃ χ, ChiOK w χ := by
  have h0 : pick w 0 = 0 := by simp +decide [pick]
  have h1 : pick w 1 = 1 := by simp +decide [pick]
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  obtain ⟨f, hf⟩ := evaluation hw
  have hs := pick_spec hw hf
  let c : MulChar (ZMod 19) (𝓞 K) := {
    toFun := fun x => pick w (x^6)
    map_one' := by rw [one_pow, h1]
    map_mul' := by
      intro x y
      by_cases hx : x = 0
      · simp [hx, h0]
      by_cases hy : y = 0
      · simp [hy, h0]
      have h : (pick w (x^6) * pick w (y^6))^3 = 1 := by
        rw [mul_pow, (hs x).2 hx, (hs y).2 hy, one_mul]
      rw [← readBack hw hf (Or.inr h), map_mul, (hs x).1, (hs y).1, mul_pow]
    map_nonunit' := by
      intro x hx
      have h : x = 0 := not_ne_iff.mp (fun hn => hx (isUnit_iff_ne_zero.mpr hn))
      simp [h, h0] }
  refine ⟨c, ?_, ?_, fun n => ?_⟩
  · intro hc
    have h : f (c 2) = 2^6 := (hs 2).1
    rw [hc, MulChar.one_apply (isUnit_iff_ne_zero.mpr (by decide)), map_one] at h
    exact (by decide : (1 : ZMod 19) ≠ 2^6) h
  · apply MulChar.ext
    intro a
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
    exact (hs a).2 a.ne_zero
  · apply (hf.2 _).mp
    rw [map_sub, map_pow, map_intCast f, sub_eq_zero]
    exact (hs n).1

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
private lemma chi_value (hw : IsPrimitiveRoot w 3) (hc : ChiOK w χ) (he : EvalOK w ev)
    (x : ZMod 19) : χ x = pick w (x^6) := by
  have h : ev (χ x) = x^6 := by
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
    have hh := (he.2 _).mpr (hc.2.2 n)
    rwa [map_sub, map_pow, map_intCast ev, sub_eq_zero] at hh
  rw [← h]
  symm
  apply readBack hw he
  by_cases hx : IsUnit x
  · right
    rw [← MulChar.pow_apply' χ (by decide : 3 ≠ 0), hc.2.1, MulChar.one_apply hx]
  · exact Or.inl (χ.map_nonunit hx)

theorem beta_jacobi (hw : IsPrimitiveRoot w 3) (hc : ChiOK w χ) :
    jacobiSum χ χ = -beta w := by
  obtain ⟨f, hf⟩ := evaluation hw
  have h1 : (Finset.univ.filter fun x : ZMod 19 => (x*(1-x))^6 = 1).card = 8 := by decide
  have h7 : (Finset.univ.filter fun x : ZMod 19 => (x*(1-x))^6 = 7).card = 3 := by decide
  have h11 : (Finset.univ.filter fun x : ZMod 19 => (x*(1-x))^6 = 11).card = 6 := by decide
  simp only [jacobiSum, ← map_mul χ]
  simp only [chi_value hw hc hf, pick, Finset.sum_add_distrib,
    ← Finset.sum_filter, Finset.sum_const, h1, h7, h11, nsmul_eq_mul, Nat.cast_ofNat, beta]
  linear_combination 6 * relation hw

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
theorem chi_lambda (hw : IsPrimitiveRoot w 3) (hc : ChiOK w χ) (he : EvalOK w ev) :
    χ (ev (w-1)) ≠ 1 := by
  rw [chi_value hw hc he, map_sub, map_one, he.1, show (7-1 : ZMod 19)^6 = 11 by decide]
  simpa +decide [pick] using mt (hw.pow_eq_one_iff_dvd 2).mp (by decide)

end
end MO126.Concrete

namespace MO126.Gross
open NumberField OMA.S_mo_126849
noncomputable section
variable {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
  {w : 𝓞 K} {χ : MulChar (ZMod 19) (𝓞 K)} {ev ρ : 𝓞 K →+* ZMod 19}
  {I : Ideal (𝓞 K)} {a : 𝓞 K} {i : ℕ}

local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

private lemma coords (hw : IsPrimitiveRoot w 3) (x : 𝓞 K) :
    ∃ m n : ℤ, x = m + n*w := by
  have hw2 : w^2 + w + 1 = 0 := by simpa using hw.isRoot_cyclotomic (by decide)
  have hx : x ∈ Algebra.adjoin ℤ ({w} : Set (𝓞 K)) := by
    rw [IsCyclotomicExtension.adjoin_primitive_root_eq_top hw]
    exact Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain rfl : y = w := hy
    exact ⟨0, 1, by simp⟩
  | algebraMap n => exact ⟨n, 0, by simp⟩
  | add x y _ _ h k =>
    obtain ⟨m, n, rfl⟩ := h
    obtain ⟨s, t, rfl⟩ := k
    exact ⟨m+s, n+t, by push_cast; ring⟩
  | mul x y _ _ h k =>
    obtain ⟨m, n, rfl⟩ := h
    obtain ⟨s, t, rfl⟩ := k
    refine ⟨m*s-n*t, m*t+n*s-n*t, ?_⟩
    push_cast
    linear_combination (n : 𝓞 K) * t * hw2

-- 另一个约化映射由整基的泛性质给出。
private lemma other_eval (hw : IsPrimitiveRoot w 3) :
    ∃ ρ : 𝓞 K →+* ZMod 19, ρ w = 11 := by
  have h : IsPrimitiveRoot (w : K) 3 := hw.map_of_injective RingOfIntegers.coe_injective
  let B := h.integralPowerBasis
  have hg : B.gen = w := h.integralPowerBasis_gen
  have hy : Polynomial.aeval (11 : ZMod 19) (minpoly ℤ B.gen) = 0 := by
    rw [hg, ← RingOfIntegers.minpoly_coe, ← Polynomial.cyclotomic_eq_minpoly h (by decide),
      Polynomial.cyclotomic_three, map_add, map_add, map_pow, Polynomial.aeval_X, map_one]
    decide
  refine ⟨(B.lift 11 hy).toRingHom, ?_⟩
  change B.lift 11 hy w = 11
  rw [← hg, PowerBasis.lift_gen]

private lemma norm_mod (hw : IsPrimitiveRoot w 3) (he : EvalOK w ev) (hr : ρ w = 11)
    (ha : I = Ideal.span {a}) :
    (Ideal.absNorm I : ZMod 19) = ev a * ρ a := by
  obtain ⟨m, n, hm⟩ := coords hw a
  have hn := congrArg (Int.cast : ℤ → ZMod 19) (Prim.norm_formula hw ha m n hm)
  rw [Int.cast_natCast, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow,
    Int.cast_pow] at hn
  rw [hn, hm, map_add, map_add, map_mul, map_mul, map_intCast, map_intCast,
    map_intCast, map_intCast, he.1, hr]
  have h19 : (19 : ZMod 19) = 0 := by decide
  linear_combination -((m : ZMod 19)*n + 4*n^2) * h19

private lemma dvd₁₉ (hw : IsPrimitiveRoot w 3) (he : EvalOK w ev) (hr : ρ w = 11)
    (h : ev a = 0) (k : ρ a = 0) : (19 : 𝓞 K) ∣ a := by
  obtain ⟨m, n, rfl⟩ := coords hw a
  rw [map_add, map_mul, map_intCast, map_intCast, he.1] at h
  rw [map_add, map_mul, map_intCast, map_intCast, hr] at k
  have hn : (n : ZMod 19) = 0 := by
    apply (mul_eq_zero.mp (show (n : ZMod 19) * (11 - 7) = 0 by
      linear_combination k - h)).resolve_right
    decide
  rw [hn, zero_mul, add_zero] at h
  have lift (z : ℤ) (hz : (z : ZMod 19) = 0) : (19 : 𝓞 K) ∣ z := by
    obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z 19).mp hz
    exact ⟨t, by rw [ht, Int.cast_mul, Int.cast_natCast, Nat.cast_ofNat]⟩
  exact dvd_add (lift m h) (dvd_mul_of_dvd_left (lift n hn) _)

private lemma cop₁₉ (hw : IsPrimitiveRoot w 3) (he : EvalOK w ev) (hr : ρ w = 11)
    (x : 𝓞 K) : IsCoprime x 19 ↔ ev x ≠ 0 ∧ ρ x ≠ 0 := by
  constructor
  · intro hx
    have f (g : 𝓞 K →+* ZMod 19) : g x ≠ 0 := by
      have hg := hx.map g
      rw [map_ofNat, show (19 : ZMod 19) = 0 by decide, isCoprime_zero_right] at hg
      exact hg.ne_zero
    exact ⟨f ev, f ρ⟩
  · rintro ⟨hx, hy⟩
    have f (g : 𝓞 K →+* ZMod 19) (h : g x ≠ 0) : g (x^18 - 1) = 0 := by
      rw [map_sub, map_pow, map_one, sub_eq_zero]
      exact ZMod.pow_card_sub_one_eq_one h
    obtain ⟨t, ht⟩ := dvd₁₉ hw he hr (f ev hx) (f ρ hy)
    exact ⟨x^17, -t, by linear_combination ht⟩

private lemma cop_congr {R : Type} [CommRing R] {x d : R} (h : d ∣ x-1) : IsCoprime x d := by
  simpa only [sub_add_cancel] using IsCoprime.add_one_left_of_dvd h

private lemma cop_cond (hw : IsPrimitiveRoot w 3) (he : EvalOK w ev) (hr : ρ w = 11)
    (x : 𝓞 K) (j : ℕ) : IsCoprime (Ideal.span {x}) (cond K j) ↔
      IsCoprime x 3 ∧ (j = 0 ∨ (ev x ≠ 0 ∧ ρ x ≠ 0)) := by
  unfold cond fIdeal
  split_ifs with h
  · simp [h, Ideal.isCoprime_span_singleton_iff]
  · rw [Ideal.isCoprime_span_singleton_iff, show (57 : 𝓞 K) = 3 * 19 by norm_num,
      IsCoprime.mul_right_iff, cop₁₉ hw he hr]
    simp [h]

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
private lemma ramify (hw : IsPrimitiveRoot w 3) : Associated ((w-1)^2) (3 : 𝓞 K) := by
  have hk : IsPrimitiveRoot (w : K) 3 := hw.map_of_injective RingOfIntegers.coe_injective
  simpa only [Nat.cast_ofNat, Nat.reduceSub] using!
    IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime 3 hk

private lemma nonzero (hw : IsPrimitiveRoot w 3) (h : IsCoprime a 3) : a ≠ 0 := by
  have hk : IsPrimitiveRoot (w : K) 3 := hw.map_of_injective RingOfIntegers.coe_injective
  have hd : w - 1 ∣ (3 : 𝓞 K) :=
    (dvd_pow_self _ (by decide : 2 ≠ 0)).trans (ramify hw).dvd
  rintro rfl
  exact hk.zeta_sub_one_prime'.not_isUnit (h.isUnit_of_dvd' (dvd_zero _) hd)

variable [Algebra K ℂ] {ψ : Ideal (𝓞 K) →* ℂ}

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
private lemma inj : Function.Injective (includeC (K := K)) :=
  (algebraMap K ℂ).injective.comp RingOfIntegers.coe_injective

private lemma construct (hw : IsPrimitiveRoot w 3) (ev : 𝓞 K →+* ZMod 19)
    (χ : MulChar (ZMod 19) (𝓞 K)) (i : ℕ) : ∃ ψ, PsiSpec ev χ i ψ := by
  classical
  let V (I : Ideal (𝓞 K)) (a : 𝓞 K) :=
    includeC (a * (χ (Ideal.absNorm I) * χ (ev a)) ^ i)
  let f (I : Ideal (𝓞 K)) : ℂ := if h : IsCoprime I (fIdeal K) then
      V I (Prim.primary_exists hw I h).choose else 0
  have bad (I) (h : ¬ IsCoprime I (fIdeal K)) : f I = 0 := dif_neg h
  have good (I a) (ha : Primary I a) : f I = V I a := by
    have h : IsCoprime I (fIdeal K) := by
      rw [ha.1, fIdeal, Ideal.isCoprime_span_singleton_iff]
      exact cop_congr ha.2
    exact (dif_pos h).trans (congrArg (V I)
      (Prim.primary_unique hw (Prim.primary_exists hw I h).choose_spec ha))
  have one : f 1 = 1 := by
    rw [good 1 1 ⟨by rw [Ideal.one_eq_top, Ideal.span_singleton_one], by simp⟩]
    simp [V, includeC, RingOfIntegers.coe_eq_algebraMap]
  have mul (I J) : f (I * J) = f I * f J := by
    by_cases h : IsCoprime I (fIdeal K)
    · by_cases k : IsCoprime J (fIdeal K)
      · obtain ⟨a, ha⟩ := Prim.primary_exists hw I h
        obtain ⟨b, hb⟩ := Prim.primary_exists hw J k
        have hab : Primary (I*J) (a*b) := by
          refine ⟨by rw [ha.1, hb.1, Ideal.span_singleton_mul_span_singleton], ?_⟩
          rw [show a*b-1 = (a-1)*b+(b-1) by ring]
          exact dvd_add (dvd_mul_of_dvd_left ha.2 _) hb.2
        rw [good _ _ hab, good _ _ ha, good _ _ hb]
        simp only [V, includeC, map_mul, Nat.cast_mul, mul_pow]
        ring
      · rw [bad _ (fun hc => k (IsCoprime.mul_left_iff.mp hc).2), bad _ k, mul_zero]
    · rw [bad _ (fun hc => h (IsCoprime.mul_left_iff.mp hc).1), bad _ h, zero_mul]
  exact ⟨{ toFun := f, map_one' := one, map_mul' := mul }, bad, good⟩

omit [Algebra K ℂ] [IsCyclotomicExtension {3} ℚ K] in
private lemma mem_cond (x : 𝓞 K) (j : ℕ) : x ∈ cond K j ↔
    (3 : 𝓞 K) ∣ x ∧ (j = 0 ∨ (19 : 𝓞 K) ∣ x) := by
  have cp : IsCoprime (3 : 𝓞 K) 19 := ⟨-6, 1, by ring⟩
  by_cases h : j = 0
  · simp [cond, fIdeal, h, Ideal.mem_span_singleton]
  rw [cond, if_neg h, Ideal.mem_span_singleton, or_iff_right h,
    show (57 : 𝓞 K) = 3*19 by norm_num]
  exact ⟨fun d => ⟨(dvd_mul_right _ _).trans d, (dvd_mul_left _ _).trans d⟩,
    fun d => cp.mul_dvd d.1 d.2⟩

private lemma support (hw : IsPrimitiveRoot w 3) (he : EvalOK w ev) (hr : ρ w = 11)
    (hs : PsiSpec ev χ i ψ) : HasSupport ψ (cond K i) := by
  intro I
  by_cases h : IsCoprime I (fIdeal K)
  · obtain ⟨a, ha⟩ := Prim.primary_exists hw I h
    have h3 : IsCoprime a 3 := cop_congr ha.2
    have nz (x : 𝓞 K) : includeC x ≠ 0 ↔ x ≠ 0 := by
      rw [← show includeC (0 : 𝓞 K) = 0 by simp [includeC, RingOfIntegers.coe_eq_algebraMap],
        Ne, inj.eq_iff]
    rw [hs.2 I a ha, nz, mul_ne_zero_iff, norm_mod hw he hr ha.1, ha.1, cop_cond hw he hr]
    rw [and_iff_right (nonzero hw h3), and_iff_right h3]
    by_cases hi : i = 0
    · simp [hi]
    rw [pow_ne_zero_iff hi, mul_ne_zero_iff, MulChar.apply_ne_zero_iff,
      MulChar.apply_ne_zero_iff, isUnit_iff_ne_zero, isUnit_iff_ne_zero, mul_ne_zero_iff]
    exact ⟨fun e => .inr e.1, fun e => ⟨e.resolve_left hi, (e.resolve_left hi).1⟩⟩
  · have hd : fIdeal K ∣ cond K i := Ideal.dvd_iff_le.mpr fun x hx =>
      Ideal.mem_span_singleton.mpr ((mem_cond x i).mp hx).1
    exact iff_of_false (by rw [hs.1 I h]; simp) fun hc => h (hc.of_isCoprime_of_dvd_right hd)

omit [Algebra K ℂ] [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
private lemma eval_one (g : 𝓞 K →+* ZMod 19) (hd : (19 : 𝓞 K) ∣ a-1) : g a = 1 := by
  obtain ⟨t, ht⟩ := hd
  have h := congrArg g ht
  rwa [map_sub, map_one, map_mul, map_ofNat, show (19 : ZMod 19) = 0 by decide,
    zero_mul, sub_eq_zero] at h

private lemma principal (hw : IsPrimitiveRoot w 3) (he : EvalOK w ev) (hr : ρ w = 11)
    (hs : PsiSpec ev χ i ψ) (x : 𝓞 K) (hx : x-1 ∈ cond K i) :
    ψ (Ideal.span {x}) = includeC x := by
  obtain ⟨h3, h⟩ := (mem_cond _ _).mp hx
  rw [hs.2 _ x ⟨rfl, h3⟩, norm_mod hw he hr rfl]
  rcases h with rfl | hd
  · rw [pow_zero, mul_one]
  · rw [eval_one ev hd, eval_one ρ hd, one_mul, map_one, one_mul, one_pow, mul_one]

-- 若主理想上的等式对模 M 成立，用 x*u 作为 primary 生成元，再对等式取 ev。
private def Test (ev ρ : 𝓞 K →+* ZMod 19) (M : Ideal (𝓞 K)) (i : ℕ) : Prop :=
  ∀ x u : 𝓞 K, IsUnit u → (3 : 𝓞 K) ∣ x*u-1 → ev x ≠ 0 → ρ x ≠ 0 → x-1 ∈ M →
    ev u * ((ev x * ρ x)^6 * (ev x * ev u)^6)^i = 1

variable {M : Ideal (𝓞 K)}

private lemma test_of_mod (hw : IsPrimitiveRoot w 3) (hc : ChiOK w χ) (he : EvalOK w ev)
    (hr : ρ w = 11) (hs : PsiSpec ev χ i ψ)
    (hm : ∀ x : 𝓞 K, IsCoprime (Ideal.span {x}) (cond K i) → x-1 ∈ M →
      ψ (Ideal.span {x}) = includeC x) : Test ev ρ M i := by
  intro x u hu h3 hx hy hM
  have hp : Primary (Ideal.span {x}) (x*u) :=
    ⟨Ideal.span_singleton_eq_span_singleton.mpr ⟨hu.unit, by rw [hu.unit_spec]⟩, h3⟩
  have hcop : IsCoprime x 3 := (cop_congr h3).of_mul_left_left
  have h := hm x ((cop_cond hw he hr x i).mpr ⟨hcop, .inr ⟨hx, hy⟩⟩) hM
  have e := inj ((hs.2 _ _ hp).symm.trans h)
  rw [mul_assoc, norm_mod hw he hr rfl, map_mul ev] at e
  have t := congrArg ev (mul_left_cancel₀ (nonzero hw hcop) (e.trans (mul_one x).symm))
  have val (z : ZMod 19) : ev (χ z) = z^6 := by
    have hz := (he.2 _).mpr (hc.2.2 (z.cast : ℤ))
    rwa [map_sub, map_pow, map_intCast ev, ZMod.intCast_zmod_cast, sub_eq_zero] at hz
  rwa [map_mul, map_one, map_pow, map_mul, val, val] at t

-- 从 M 中一个不能被 3 整除的元素，构造模 3 同余于 w-1 的元素。
omit [Algebra K ℂ] in
private lemma lift_ramified (hw : IsPrimitiveRoot w 3) (ha : a ∈ M)
    (hd : ¬ (3 : 𝓞 K) ∣ a) : ∃ b ∈ M, (3 : 𝓞 K) ∣ b-(w-1) := by
  let : IsPrincipalIdealRing (𝓞 K) := IsCyclotomicExtension.Rat.three_pid K
  have hk : IsPrimitiveRoot (w : K) 3 := hw.map_of_injective RingOfIntegers.coe_injective
  have hp : Prime (w-1) := hk.zeta_sub_one_prime'
  have step (y : 𝓞 K) (hy : (w-1)*y ∈ M) (hn : ¬ w-1 ∣ y) :
      ∃ b ∈ M, (3 : 𝓞 K) ∣ b-(w-1) := by
    obtain ⟨u, v, huv⟩ := ((hp.irreducible.isCoprime_or_dvd y).resolve_right hn).symm
    refine ⟨u*((w-1)*y), M.mul_mem_left _ hy, (ramify hw).dvd'.trans ?_⟩
    exact ⟨-v, by linear_combination (w-1) * huv⟩
  by_cases h : w-1 ∣ a
  · obtain ⟨y, rfl⟩ := h
    refine step y ha (fun hh => hd ((ramify hw).dvd'.trans ?_))
    rw [sq]
    exact mul_dvd_mul_left _ hh
  · exact step a (M.mul_mem_left _ ha) h

omit [Algebra K ℂ] in
private lemma force_three (hw : IsPrimitiveRoot w 3) (he : EvalOK w ev)
    (ht : Test ev ρ M i) (ha : a ∈ M) : (3 : 𝓞 K) ∣ a := by
  by_contra h
  obtain ⟨b, hb, hd⟩ := lift_ramified hw ha h
  let x := 19*b+1
  have hx : x-1 ∈ M := by simpa only [x, add_sub_cancel_right] using M.mul_mem_left 19 hb
  have h19 : (19 : 𝓞 K) ∣ x-1 := by rw [show x-1 = 19*b by dsimp [x]; ring]; exact dvd_mul_right _ _
  have h3 : (3 : 𝓞 K) ∣ x*w^2-1 := by
    have hxw : (3 : 𝓞 K) ∣ x-w := by
      rw [show x-w = b-(w-1)+3*(6*b) by dsimp [x]; ring]
      exact dvd_add hd (dvd_mul_right _ _)
    rw [show x*w^2-1 = (x-w)*w^2 by linear_combination hw.pow_eq_one]
    exact dvd_mul_of_dvd_left hxw _
  have t := ht x (w^2) ((hw.isUnit (by decide)).pow 2) h3
    (by rw [eval_one ev h19]; exact one_ne_zero)
    (by rw [eval_one ρ h19]; exact one_ne_zero) hx
  rw [eval_one ev h19, eval_one ρ h19, map_pow, he.1,
    show (1 * 1 : ZMod 19)^6 * (1 * 7^2)^6 = 1 by decide, one_pow, mul_one] at t
  exact (by decide : (7 : ZMod 19)^2 ≠ 1) t

-- 令一个分量取 2，另一个分量保持 1。
omit [Algebra K ℂ] [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
private lemma probe (g k : 𝓞 K →+* ZMod 19) (ha : a ∈ M) (hn : g a ≠ 0)
    (b : 𝓞 K) (hb : g b ≠ 0) (hk : k b = 0) :
    ∃ x : 𝓞 K, x-1 ∈ M ∧ (3 : 𝓞 K) ∣ x-1 ∧ g x = 2 ∧ k x = 1 := by
  let z := g (3*b*a)
  have hz : z ≠ 0 := by
    dsimp [z]
    rw [map_mul, map_mul, map_ofNat]
    exact mul_ne_zero (mul_ne_zero (by decide) hb) hn
  let t : 𝓞 K := (z⁻¹).val
  refine ⟨3*b*a*t+1, ?_, ?_, ?_, ?_⟩
  · rw [add_sub_cancel_right]
    exact M.mul_mem_right t (M.mul_mem_left _ ha)
  · rw [add_sub_cancel_right]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  · rw [map_add, map_one, map_mul]
    change z * g ((z⁻¹).val : 𝓞 K) + 1 = 2
    rw [map_natCast, ZMod.natCast_zmod_val, mul_inv_cancel₀ hz, one_add_one_eq_two]
  · rw [map_add, map_one, map_mul, map_mul, map_mul, hk, mul_zero, zero_mul, zero_mul, zero_add]

omit [Algebra K ℂ] in
private lemma force_nineteen (hw : IsPrimitiveRoot w 3) (he : EvalOK w ev) (hr : ρ w = 11)
    (ht : Test ev ρ M i) (hi : i ≤ 2) (hi0 : i ≠ 0) (ha : a ∈ M) : (19 : 𝓞 K) ∣ a := by
  have test (x : 𝓞 K) (hx : x-1 ∈ M) (hd : (3 : 𝓞 K) ∣ x-1)
      (h : ev x ≠ 0) (k : ρ x ≠ 0) : ((ev x * ρ x)^6 * (ev x)^6)^i = 1 := by
    have t := ht x 1 isUnit_one (by rwa [mul_one]) h k hx
    rwa [map_one, one_mul, mul_one] at t
  have h12 : i = 1 ∨ i = 2 := by omega
  apply dvd₁₉ hw he hr
  · by_contra hn
    obtain ⟨x, hx, hd, h, k⟩ := probe ev ρ ha hn (w-11)
      (by rw [map_sub, map_ofNat, he.1]; decide) (by rw [map_sub, map_ofNat, hr, sub_self])
    have t := test x hx hd (by rw [h]; decide) (by rw [k]; decide)
    rw [h, k] at t
    rcases h12 with rfl | rfl <;> revert t <;> decide
  · by_contra hn
    obtain ⟨x, hx, hd, h, k⟩ := probe ρ ev ha hn (w-7)
      (by rw [map_sub, map_ofNat, hr]; decide) (by rw [map_sub, map_ofNat, he.1, sub_self])
    have t := test x hx hd (by rw [k]; decide) (by rw [h]; decide)
    rw [h, k] at t
    rcases h12 with rfl | rfl <;> revert t <;> decide

theorem make (hw : IsPrimitiveRoot w 3) (hc : ChiOK w χ) (he : EvalOK w ev)
    (i : ℕ) (hi : i ≤ 2) : ∃ ψ, PsiSpec ev χ i ψ ∧ IsGrossencharacter ψ (cond K i) := by
  obtain ⟨ρ, hr⟩ := other_eval hw
  obtain ⟨ψ, hs⟩ := construct hw ev χ i
  refine ⟨ψ, hs, ?_, support hw he hr hs, principal hw he hr hs, ?_⟩
  · unfold cond fIdeal
    split <;> rw [Ne, Ideal.span_singleton_eq_bot] <;> norm_num
  · intro M hm a ha
    have ht := test_of_mod hw hc he hr hs hm
    refine (mem_cond a i).mpr ⟨force_three hw he ht ha, ?_⟩
    exact or_iff_not_imp_left.mpr (fun h => force_nineteen hw he hr ht hi h ha)

end
end MO126.Gross

namespace MO126.RayChar
open NumberField OMA.S_mo_126849
noncomputable section
variable {K : Type} [Field K]
  {w : 𝓞 K} {χ : MulChar (ZMod 19) (𝓞 K)} {ev : 𝓞 K →+* ZMod 19}

local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

private theorem ev_one (he : EvalOK w ev) (x : 𝓞 K) :
    x - 1 ∈ bIdeal w ↔ ev x = 1 := by
  rw [bIdeal, Ideal.mem_span_singleton, ← he.2, map_sub, map_one, sub_eq_zero]

private theorem ev_chi (hc : ChiOK w χ) (he : EvalOK w ev) (t : ZMod 19) :
    ev (χ t) = t ^ 6 := by
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective t
  have h := (he.2 _).mpr (hc.2.2 n)
  rwa [map_sub, map_pow, map_intCast ev, sub_eq_zero] at h

private theorem chi_cube (hc : ChiOK w χ) {t : ZMod 19} (ht : t ≠ 0) :
    χ t ^ 3 = 1 := by
  rw [← χ.pow_apply' (by decide : 3 ≠ 0), hc.2.1, MulChar.one_apply (isUnit_iff_ne_zero.mpr ht)]

variable [NumberField K] [IsCyclotomicExtension {3} ℚ K]

private theorem unit_six (hw : IsPrimitiveRoot w 3) (u : (𝓞 K)ˣ) : (u : 𝓞 K) ^ 6 = 1 := by
  have hwK : IsPrimitiveRoot (w : K) 3 := hw.map_of_injective RingOfIntegers.coe_injective
  let v := (hw.isUnit (by decide)).unit
  have hv : (v : 𝓞 K) = w := rfl
  have hm : u ∈ [1, -1, v, -v, v ^ 2, -v ^ 2] :=
    IsCyclotomicExtension.Rat.Three.Units.mem hwK u
  have hw6 : w ^ 6 = 1 := by rw [show 6 = 3 * 2 by rfl, pow_mul, hw.pow_eq_one, one_pow]
  have hw26 : (w ^ 2) ^ 6 = 1 := by rw [pow_right_comm, hw6, one_pow]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Units.val_neg, Units.val_one, Units.val_pow_eq_pow_val, hv,
      (show Even 6 from ⟨3, rfl⟩).neg_pow, one_pow, hw6, hw26]

private theorem chi_unit (hw : IsPrimitiveRoot w 3) (hc : ChiOK w χ) (he : EvalOK w ev)
    (u : (𝓞 K)ˣ) : χ (ev u) = 1 := by
  have h7 : IsPrimitiveRoot (7 : ZMod 19) 3 :=
    IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime (by decide) (by decide))
  obtain ⟨k, -, hk⟩ := hw.eq_pow_of_pow_eq_one (chi_cube hc (u.isUnit.map ev).ne_zero)
  have h := congrArg ev hk
  rw [map_pow, he.1, ev_chi hc he, ← map_pow, unit_six hw, map_one] at h
  exact hk.symm.trans ((hw.pow_eq_one_iff_dvd k).mpr (h7.dvd_of_pow_eq_one k h))

private theorem chi_span (hw : IsPrimitiveRoot w 3) (hc : ChiOK w χ) (he : EvalOK w ev)
    {a b : 𝓞 K} (h : Ideal.span {a} = Ideal.span {b}) : χ (ev a) = χ (ev b) := by
  obtain ⟨u, rfl⟩ := Ideal.span_singleton_eq_span_singleton.mp h
  rw [map_mul, map_mul, chi_unit hw hc he, mul_one]

theorem principal (hw : IsPrimitiveRoot w 3) (hc : ChiOK w χ) (he : EvalOK w ev)
    {I : Ideal (𝓞 K)} {a : 𝓞 K} (ha : I = Ideal.span {a}) :
    (∃ x, I = Ideal.span {x} ∧ x-1 ∈ bIdeal w) ↔ χ (ev a) = 1 := by
  constructor
  · rintro ⟨x, hx, hx1⟩
    rw [chi_span hw hc he (ha.symm.trans hx), (ev_one he x).mp hx1, map_one]
  · intro h
    have ha6 : ev a ^ 6 = 1 := by rw [← ev_chi hc he, h, map_one]
    have hr : IsPrimitiveRoot (-7 : ZMod 19) 6 := by
      refine IsPrimitiveRoot.mk_of_lt _ (by decide) (by decide) ?_
      intro n hn hn'
      interval_cases n <;> decide
    obtain ⟨k, -, hk⟩ := hr.eq_pow_of_pow_eq_one
      (show (ev a ^ 5) ^ 6 = 1 by rw [pow_right_comm, ha6, one_pow])
    have hu : IsUnit ((-w) ^ k) := (hw.isUnit (by decide)).neg.pow k
    refine ⟨a * (-w) ^ k, ha.trans (Ideal.span_singleton_eq_span_singleton.mpr
      ⟨hu.unit, rfl⟩), (ev_one he _).mpr ?_⟩
    rw [map_mul, map_pow, map_neg, he.1, hk, ← pow_succ', ha6]

-- 用共同的乘数消去主射线中的理想。幂次为正时，零点也保持不变。
private theorem classify {M : Type} [CommMonoid M] (η ρ : M →* ℂ) (P : M)
    (hp : IsPrimitiveRoot (η P) 3) (hcube : ∀ I, η I ≠ 0 → η I ^ 3 = 1)
    (hz : ∀ I, η I = 0 → ρ I = 0) (hone : ∀ I, η I = 1 → ρ I = 1) :
    ρ = η ^ 3 ∨ ρ = η ∨ ρ = η ^ 2 := by
  have hr : ρ P ^ 3 = 1 := by
    rw [← map_pow]
    exact hone _ (by rw [map_pow, hp.pow_eq_one])
  have aux (j : ℕ) (hj : j ≠ 0) (heq : η P ^ j = ρ P) : ρ = η ^ j := by
    ext I
    rw [MonoidHom.pow_apply]
    by_cases hi : η I = 0
    · rw [hz I hi, hi, zero_pow hj]
    have h3 := hcube I hi
    obtain ⟨k, -, hk⟩ := hp.eq_pow_of_pow_eq_one h3
    have h := hone (I * (P ^ k) ^ 2) (by rw [map_mul, map_pow, map_pow, hk, ← pow_succ', h3])
    rw [map_mul, map_pow, map_pow, ← heq, pow_right_comm (η P) j k, hk] at h
    calc
      ρ I = ρ I * ((η I ^ j) ^ 2 * η I ^ j) := by
        rw [← pow_succ, pow_right_comm, h3, one_pow, mul_one]
      _ = _ := by rw [← mul_assoc, h, one_mul]
  obtain ⟨j, hj, heq⟩ := hp.eq_pow_of_pow_eq_one hr
  interval_cases j
  · left
    exact aux 3 (by decide) (by rw [hp.pow_eq_one, ← heq, pow_zero])
  · right; left
    simpa only [pow_one] using aux 1 (by decide) heq
  · exact Or.inr (Or.inr (aux 2 (by decide) heq))

theorem make [Algebra K ℂ] (hw : IsPrimitiveRoot w 3) (hc : ChiOK w χ) (he : EvalOK w ev)
    (hb : Prime (beta w)) :
    ∃ η, EtaSpec ev χ η ∧ IsRayClassCharacter η (bIdeal w) ∧
      ∀ ρ, IsRayClassCharacter ρ (bIdeal w) → ρ = η ^ 3 ∨ ρ = η ∨ ρ = η ^ 2 := by
  let _ := IsCyclotomicExtension.Rat.three_pid K
  have gen (I : Ideal (𝓞 K)) : ∃ a, I = Ideal.span {a} :=
    ⟨Submodule.IsPrincipal.generator I, (Ideal.span_singleton_generator I).symm⟩
  let E : 𝓞 K →+* ℂ := (algebraMap K ℂ).comp (algebraMap (𝓞 K) K)
  have inj : Function.Injective E := (algebraMap K ℂ).injective.comp RingOfIntegers.coe_injective
  let g (I : Ideal (𝓞 K)) := E (χ (ev (Submodule.IsPrincipal.generator I)))
  have hg (a : 𝓞 K) : g (Ideal.span {a}) = E (χ (ev a)) :=
    congrArg E (chi_span hw hc he (Ideal.span_singleton_generator _))
  let η : Ideal (𝓞 K) →* ℂ := {
    toFun := g
    map_one' := by
      rw [Ideal.one_eq_top, ← Ideal.span_singleton_one, hg, map_one, map_one, map_one]
    map_mul' := by
      intro I J
      obtain ⟨a, rfl⟩ := gen I
      obtain ⟨b, rfl⟩ := gen J
      rw [Ideal.span_singleton_mul_span_singleton, hg, hg, hg, map_mul, map_mul, map_mul] }
  have hη (a : 𝓞 K) : η (Ideal.span {a}) = E (χ (ev a)) := hg a
  have hs : HasSupport η (bIdeal w) := by
    intro I
    obtain ⟨a, rfl⟩ := gen I
    rw [hη, map_ne_zero_iff E inj, MulChar.apply_ne_zero_iff, isUnit_iff_ne_zero,
      bIdeal, Ideal.isCoprime_span_singleton_iff, isCoprime_comm, hb.coprime_iff_not_dvd,
      ← he.2]
  refine ⟨η, hη, ⟨hs, ?_⟩, ?_⟩
  · intro a ha
    rw [hη, (ev_one he _).mp ha, map_one, map_one]
  intro ρ hρ
  have cube (I : Ideal (𝓞 K)) (hi : η I ≠ 0) : η I ^ 3 = 1 := by
    obtain ⟨a, rfl⟩ := gen I
    rw [hη, map_ne_zero_iff E inj, MulChar.apply_ne_zero_iff, isUnit_iff_ne_zero] at hi
    rw [hη, ← map_pow, chi_cube hc hi, map_one]
  let P := Ideal.span {(2 : 𝓞 K)}
  have hp : IsPrimitiveRoot (η P) 3 := by
    have hp2 : η P = E (χ 2) := by
      unfold P
      rw [hη, map_ofNat ev]
    apply IsPrimitiveRoot.iff_orderOf.mpr
    apply orderOf_eq_prime
    · rw [hp2, ← map_pow, chi_cube hc (by decide : (2 : ZMod 19) ≠ 0), map_one]
    · rw [hp2]
      intro h
      have h2 := ev_chi hc he 2
      rw [inj (h.trans (map_one E).symm), map_one] at h2
      exact (by decide : (1 : ZMod 19) ≠ 2 ^ 6) h2
  refine classify η ρ P hp cube ?_ ?_
  · intro I hi
    exact not_ne_iff.mp (fun h => ((hs I).mpr ((hρ.1 I).mp h)) hi)
  · intro I hi
    obtain ⟨a, ha⟩ := gen I
    rw [ha, hη] at hi
    obtain ⟨x, hx, hx1⟩ := (principal hw hc he ha).mpr (inj (hi.trans (map_one E).symm))
    rw [hx, hρ.2 x hx1]

end
end MO126.RayChar

namespace MO126.Recip
open NumberField

section Fields
variable {F B E : Type} [Field F] [Fintype F] [Field B] [Fintype B] [Field E]

omit [Fintype B] in
private lemma card_ne (h : ringChar B ≠ ringChar F) : (Fintype.card F : B) ≠ 0 := by
  obtain ⟨n, hp, hc⟩ := FiniteField.card F (ringChar F)
  rw [hc, Nat.cast_pow]
  exact pow_ne_zero _ fun he => h (CharP.ringChar_of_prime_eq_zero hp he)

private lemma frob_sum [Algebra B E] (a : MulChar F B) (ψ : AddChar F E) :
    gaussSum (a.ringHomComp (algebraMap B E)) ψ ^ Fintype.card B =
    gaussSum (a.ringHomComp (algebraMap B E)) (ψ.mulShift (Fintype.card B : F)) := by
  let φ := FiniteField.frobeniusAlgHom B E
  change φ (gaussSum _ ψ) = _
  rw [gaussSum, gaussSum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_mul, MulChar.ringHomComp_apply, φ.commutes, AddChar.mulShift_spec']
  rfl

private lemma cube_sum {a : MulChar F E} (ha : a ≠ 1) (hc : a ^ 3 = 1)
    {ψ : AddChar F E} (hp : ψ.IsPrimitive) :
    gaussSum a ψ ^ 3 = Fintype.card F * jacobiSum a a := by
  have ho := orderOf_eq_prime hc ha
  have hg := gaussSum_pow_eq_prod_jacobiSum (χ := a) (by rw [ho]; decide) hp
  rw [ho, MulChar.val_neg_one_eq_one_of_odd_order (by decide) hc, one_mul,
    show 3 - 1 = 1 + 1 by rfl, Nat.Ico_succ_singleton, Finset.prod_singleton, pow_one] at hg
  exact hg

private lemma finite_eq (hd : ringChar B ≠ ringChar F) (ht : 3 ∣ Fintype.card B - 1)
    {a : MulChar F B} (ha : a ≠ 1) (hc : a ^ 3 = 1) :
    a (Fintype.card B) * ((Fintype.card F : B) * jacobiSum a a) ^
      ((Fintype.card B - 1) / 3) = 1 := by
  let ψ := AddChar.FiniteField.primitiveChar F B hd
  let L := CyclotomicField ψ.n B
  let ι := algebraMap B L
  let b := a.ringHomComp ι
  have hb : b ≠ 1 := (MulChar.ringHomComp_ne_one_iff ι.injective).mpr ha
  have hb3 : b ^ 3 = 1 := by
    rw [show b = a.ringHomComp ι from rfl, MulChar.ringHomComp_pow, hc, MulChar.ringHomComp_one]
  have hL : (Fintype.card F : L) ≠ 0 := by
    intro h
    apply card_ne hd
    apply ι.injective
    rwa [map_natCast, map_zero]
  apply ι.injective
  rw [map_mul, map_one, map_pow, map_mul, map_natCast ι, ← jacobiSum_ringHomComp]
  change b (Fintype.card B) * ((Fintype.card F : L) * jacobiSum b b) ^ _ = 1
  rw [← cube_sum hb hb3 ψ.prim]
  apply mul_right_cancel₀ (gaussSum_ne_zero_of_nontrivial hL hb ψ.prim)
  rw [one_mul, mul_assoc, ← pow_mul, Nat.mul_div_cancel' ht, ← pow_succ,
    Nat.sub_add_cancel (Fintype.card_pos (α := B)), frob_sum a ψ.char]
  exact gaussSum_mulShift b ψ.char (isUnit_iff_ne_zero.mpr (card_ne hd.symm)).unit

end Fields

section Reduction
variable {R F B : Type} [CommRing R] [IsDomain R] [Field F] [Fintype F] [Field B] [Fintype B]

omit [Fintype B] in
private lemma lift_one (f : R →+* B) (h3 : (3 : B) ≠ 0) {z : R}
    (hz : z ^ 3 = 1) (he : f z = 1) : z = 1 := by
  by_contra hn
  have h : (z - 1) * (z ^ 2 + z + 1) = 0 := by
    calc
      _ = z ^ 3 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr hz
  have h' := congrArg f ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hn))
  rw [map_add, map_add, map_one, map_pow, he, map_zero] at h'
  apply h3
  simpa only [one_pow, show (3 : B) = 1 + 1 + 1 by norm_num] using h'

omit [IsDomain R] [Fintype F] in
private lemma value_cube {a : MulChar F R} (hc : a ^ 3 = 1) {x : F} (hx : x ≠ 0) :
    a x ^ 3 = 1 := by
  rw [← MulChar.pow_apply' a (by decide : 3 ≠ 0), hc, MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)]

private lemma reciprocity_product (f : R →+* B) (hd : ringChar B ≠ ringChar F)
    (h3 : (3 : B) ≠ 0) {a : MulChar F R} {b : MulChar B R}
    (ha : a ≠ 1) (ha3 : a ^ 3 = 1) (hb : b ≠ 1) (hb3 : b ^ 3 = 1)
    (hs : ∀ x, f (b x) = x ^ ((Fintype.card B - 1) / 3)) :
    a (Fintype.card B) * b (Fintype.card F) * b (f (-jacobiSum a a)) = 1 := by
  have hne : a.ringHomComp f ≠ 1 := by
    intro h
    apply ha
    refine MulChar.ext fun u => ?_
    rw [MulChar.one_apply_coe]
    apply lift_one f h3 (value_cube ha3 u.ne_zero)
    rw [← MulChar.ringHomComp_apply, h, MulChar.one_apply_coe]
  have hc : a.ringHomComp f ^ 3 = 1 := by
    rw [MulChar.ringHomComp_pow, ha3, MulChar.ringHomComp_one]
  have ht := b.orderOf_dvd_card_sub_one
  rw [orderOf_eq_prime hb3 hb] at ht
  rw [map_neg, neg_eq_neg_one_mul (f _), map_mul b,
    MulChar.val_neg_one_eq_one_of_odd_order (by decide) hb3, one_mul, mul_assoc, ← map_mul b]
  let y := (Fintype.card F : B) * f (jacobiSum a a)
  have he : f (a (Fintype.card B) * b y) = 1 := by
    rw [map_mul, hs]
    simpa only [y, MulChar.ringHomComp_apply, jacobiSum_ringHomComp] using finite_eq hd ht hne hc
  have hy : y ≠ 0 := by
    intro h
    rw [h, b.map_zero, mul_zero, map_zero] at he
    exact zero_ne_one he
  refine lift_one f h3 ?_ he
  rw [mul_pow, value_cube ha3 (card_ne hd.symm), value_cube hb3 hy, one_mul]

end Reduction

variable {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
    {w : 𝓞 K} {χ : MulChar (ZMod 19) (𝓞 K)} {ev : 𝓞 K →+* ZMod 19}

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
theorem recip (hc : ChiOK w χ) (he : EvalOK w ev)
    (hj : jacobiSum χ χ = -beta w) (P : Ideal (𝓞 K)) [P.IsMaximal] [Fintype (𝓞 K ⧸ P)]
    (h3 : (3 : 𝓞 K) ∉ P) (h19 : (19 : 𝓞 K) ∉ P)
    (ξ : MulChar (𝓞 K ⧸ P) (𝓞 K)) (hne : ξ ≠ 1) (hcub : ξ^3 = 1)
    (hspec : ∀ x, Ideal.Quotient.mk P (ξ x) = x ^ ((Fintype.card (𝓞 K ⧸ P) - 1) / 3)) :
    ξ 19 * χ (Fintype.card (𝓞 K ⧸ P)) * χ (ev (-jacobiSum ξ ξ)) = 1 ∧
    ξ (Ideal.Quotient.mk P (beta w)) = χ (ev (-jacobiSum ξ ξ)) := by
  have hZ : (3 : ZMod 19) ≠ 0 := by decide
  let _ := Ideal.Quotient.field P
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  have hP : (3 : 𝓞 K ⧸ P) ≠ 0 := by
    intro h
    apply h3
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_ofNat]
    exact h
  have hd : ringChar (𝓞 K ⧸ P) ≠ ringChar (ZMod 19) := by
    intro h
    apply h19
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_ofNat]
    have h0 := CharP.cast_eq_zero (𝓞 K ⧸ P) (ringChar (𝓞 K ⧸ P))
    rw [h, ZMod.ringChar_zmod_n, Nat.cast_ofNat] at h0
    exact h0
  have hs : ∀ x, ev (χ x) = x ^ ((Fintype.card (ZMod 19) - 1) / 3) := by
    intro x
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
    have h := (he.2 _).mpr (hc.2.2 n)
    rw [map_sub, map_pow, map_intCast ev, sub_eq_zero] at h
    rw [ZMod.card]
    exact h
  have h1 := reciprocity_product ev hd.symm hZ hne hcub hc.1 hc.2.1 hs
  have h2 := reciprocity_product (Ideal.Quotient.mk P) hd hP hc.1 hc.2.1 hne hcub hspec
  rw [ZMod.card, Nat.cast_ofNat] at h1
  rw [ZMod.card, Nat.cast_ofNat, hj, neg_neg, mul_comm (χ _) (ξ _)] at h2
  exact ⟨h1, mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h1) (h2.trans h1.symm)⟩

end MO126.Recip

namespace MO126.Residue
open NumberField
noncomputable section

variable {K : Type} [Field K] [NumberField K] {w : 𝓞 K}
  {F : Type} [Field F] [Fintype F]

private lemma cube_rel {R : Type} [CommRing R] [IsDomain R] {z : R}
    (hz : IsPrimitiveRoot z 3) : 1 + z + z^2 = 0 := by
  simpa [Finset.sum_range_succ] using hz.geom_sum_eq_zero (by decide)

omit [NumberField K] in
theorem inv_primary (hw : IsPrimitiveRoot w 3) (ξ : MulChar F (𝓞 K))
    (hξ3 : ξ^3 = 1) (h : 3 ∣ Fintype.card F - 1) :
    (3 : 𝓞 K) ∣ -jacobiSum ξ ξ - 1 := by
  obtain ⟨z, -, hz⟩ := exists_jacobiSum_eq_neg_one_add (by decide : 2 < 3) hξ3 hξ3 h hw
  refine ⟨z * w, ?_⟩
  rw [hz]
  linear_combination -z * cube_rel hw

section Lift
variable {R : Type} [CommRing R] [IsDomain R] {v : R}

omit [Fintype F] in
private lemma inject_roots (hv : IsPrimitiveRoot v 3) (ρ : R →+* F)
    (hv' : IsPrimitiveRoot (ρ v) 3) {a b : R} (ha : a^3 = 1) (hb : b^3 = 1)
    (he : ρ a = ρ b) : a = b := by
  obtain ⟨i, hi, rfl⟩ := hv.eq_pow_of_pow_eq_one ha
  obtain ⟨j, hj, rfl⟩ := hv.eq_pow_of_pow_eq_one hb
  rw [map_pow, map_pow] at he
  rw [hv'.pow_inj hi hj he]

private lemma lift_char (hv : IsPrimitiveRoot v 3) (ρ : R →+* F)
    (hv' : IsPrimitiveRoot (ρ v) 3) (hd : 3 ∣ Fintype.card F - 1) :
    ∃ ξ : MulChar F R, ξ ≠ 1 ∧ ξ^3 = 1 ∧
      ∀ x, ρ (ξ x) = x ^ ((Fintype.card F - 1) / 3) := by
  let n := (Fintype.card F - 1) / 3
  have hn : n * 3 = Fintype.card F - 1 := Nat.div_mul_cancel hd
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hn0 : 0 < n := by omega
  have hex (x : F) : ∃ y : R, (x = 0 → y = 0) ∧ (x ≠ 0 → y^3 = 1) ∧ ρ y = x^n := by
    by_cases hx : x = 0
    · exact ⟨0, by simp [hx, zero_pow hn0.ne']⟩
    have hpow : (x^n)^3 = 1 := by
      rw [← pow_mul, hn, FiniteField.pow_card_sub_one_eq_one x hx]
    obtain ⟨i, -, hi⟩ := hv'.eq_pow_of_pow_eq_one hpow
    refine ⟨v^i, fun h => (hx h).elim, fun _ => ?_, by rwa [map_pow]⟩
    rw [← pow_mul, mul_comm, pow_mul, hv.pow_eq_one, one_pow]
  choose f hf0 hf3 hρ using hex
  have f0 := hf0 0 rfl
  let ξ : MulChar F R :=
    { toFun := f
      map_nonunit' := fun x hx => hf0 x (by simpa [isUnit_iff_ne_zero] using hx)
      map_one' := by
        apply inject_roots hv ρ hv' (hf3 1 one_ne_zero) (one_pow _)
        rw [hρ, one_pow, map_one]
      map_mul' := by
        intro x y
        by_cases hx : x = 0
        · simp [hx, f0]
        by_cases hy : y = 0
        · simp [hy, f0]
        apply inject_roots hv ρ hv' (hf3 _ (mul_ne_zero hx hy))
        · rw [mul_pow, hf3 _ hx, hf3 _ hy, one_mul]
        · rw [map_mul, hρ, hρ, hρ, mul_pow] }
  refine ⟨ξ, ?_, ?_, hρ⟩
  · intro ht
    have hdiv : Fintype.card F - 1 ∣ n := by
      apply (FiniteField.forall_pow_eq_one_iff F n).mp
      intro x
      apply Units.ext
      have hx : ρ (ξ x) = (x : F)^n := hρ x
      rw [ht, MulChar.one_apply_coe, map_one] at hx
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using hx.symm
    have := Nat.le_of_dvd hn0 hdiv
    omega
  · apply MulChar.ext
    intro x
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
    exact hf3 _ x.ne_zero

end Lift

private lemma sum_vanish (a b : ℕ) (h : a + b < Fintype.card F - 1) :
    ∑ x : F, x^a * (1 - x)^b = 0 := by
  induction b generalizing a with
  | zero =>
    simpa using FiniteField.sum_pow_lt_card_sub_one F a (by omega)
  | succ b ih =>
    have step (x : F) :
        x^a * (1 - x)^(b + 1) = x^a * (1 - x)^b - x^(a + 1) * (1 - x)^b := by
      rw [pow_succ, pow_succ]
      ring
    simp_rw [step]
    rw [Finset.sum_sub_distrib, ih a (by omega), ih (a+1) (by omega), sub_zero]

private lemma jacobi_conj (ξ : MulChar F (𝓞 K)) (hξ : ξ ≠ 1) (hξ3 : ξ^3 = 1)
    (σ : K →ₐ[ℚ] ℂ) :
    σ (↑(jacobiSum ξ ξ) : K) * (starRingEnd ℂ) (σ (↑(jacobiSum ξ ξ) : K)) = Fintype.card F := by
  let e := σ.toRingHom.comp (algebraMap (𝓞 K) K)
  have he : Function.Injective e := σ.injective.comp RingOfIntegers.coe_injective
  let ψ := ξ.ringHomComp e
  have hψ : ψ ≠ 1 := (MulChar.ringHomComp_ne_one_iff he).mpr hξ
  have hψψ : ψ * ψ ≠ 1 := by
    intro hh
    have hpow : ψ^3 = 1 := by
      rw [show ψ = ξ.ringHomComp e from rfl, MulChar.ringHomComp_pow, hξ3,
        MulChar.ringHomComp_one]
    rw [pow_succ, sq, hh, one_mul] at hpow
    exact hψ hpow
  have hc : ringChar ℂ ≠ ringChar F := by
    rw [ringChar.eq_zero]
    exact (CharP.ringChar_ne_zero_of_finite F).symm
  change e (jacobiSum ξ ξ) * (starRingEnd ℂ) (e (jacobiSum ξ ξ)) = _
  rw [← jacobiSum_ringHomComp, ← jacobiSum_ringHomComp]
  change jacobiSum ψ ψ * jacobiSum (star ψ) (star ψ) = _
  rw [MulChar.star_eq_inv]
  exact jacobiSum_mul_jacobiSum_inv hc hψ hψ hψψ

variable [IsCyclotomicExtension {3} ℚ K]

private lemma norm_jacobi (ξ : MulChar F (𝓞 K)) (hξ : ξ ≠ 1) (hξ3 : ξ^3 = 1) :
    Ideal.absNorm (Ideal.span {jacobiSum ξ ξ}) = Fintype.card F := by
  classical
  let J := jacobiSum ξ ξ
  have hprod : (Algebra.norm ℤ J : ℂ) = ∏ σ : K →ₐ[ℚ] ℂ, σ (J : K) := by
    rw [← Algebra.norm_eq_prod_embeddings, ← Algebra.coe_norm_int, map_intCast]
  have hcard : Fintype.card (K →ₐ[ℚ] ℂ) = 2 := by
    rw [AlgHom.card, IsCyclotomicExtension.Rat.finrank 3 K, Nat.totient_prime Nat.prime_three]
  have hs : (Algebra.norm ℤ J : ℂ)^2 = (Fintype.card F : ℂ)^2 := by
    calc
      _ = (Algebra.norm ℤ J : ℂ) * (starRingEnd ℂ) (Algebra.norm ℤ J) := by
        rw [map_intCast, sq]
      _ = ∏ _ : K →ₐ[ℚ] ℂ, (Fintype.card F : ℂ) := by
        rw [hprod, map_prod, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun σ _ => jacobi_conj ξ hξ hξ3 σ
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, hcard]
  rw [Ideal.absNorm_span_singleton]
  exact Int.natAbs_eq_iff_sq_eq (b := (Fintype.card F : ℤ)) |>.mpr (by exact_mod_cast hs)

theorem exists_cubic (hw : IsPrimitiveRoot w 3) (P : Ideal (𝓞 K)) [P.IsMaximal]
    [Fintype (𝓞 K ⧸ P)] (hp : P ≠ ⊥) (h3 : (3 : 𝓞 K) ∉ P) :
    ∃ ξ : MulChar (𝓞 K ⧸ P) (𝓞 K), ξ ≠ 1 ∧ ξ^3 = 1 ∧
      (∀ x, Ideal.Quotient.mk P (ξ x) = x ^ ((Fintype.card (𝓞 K ⧸ P) - 1) / 3)) ∧
      Primary P (-jacobiSum ξ ξ) := by
  let _ := Ideal.Quotient.field P
  let ρ := Ideal.Quotient.mk P
  have hv : IsPrimitiveRoot (ρ w) 3 := by
    apply IsPrimitiveRoot.iff_orderOf.mpr
    apply orderOf_eq_prime (by rw [← map_pow, hw.pow_eq_one, map_one])
    intro he
    apply h3
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hm := congrArg ρ (cube_rel hw)
    rw [map_add, map_add, map_pow, map_one, map_zero, he] at hm
    change ρ 3 = 0
    rw [map_ofNat]
    convert hm using 1
    ring
  have hd := (hv.pow_eq_one_iff_dvd _).mp
    (FiniteField.pow_card_sub_one_eq_one _ (hv.ne_zero (by decide)))
  obtain ⟨ξ, hξ, hξ3, hρ⟩ := lift_char hw ρ hv hd
  refine ⟨ξ, hξ, hξ3, hρ, ?_, inv_primary hw ξ hξ3 hd⟩
  rw [Ideal.span_singleton_neg]
  have hle : Ideal.span {jacobiSum ξ ξ} ≤ P := by
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change ρ (jacobiSum ξ ξ) = 0
    simp only [jacobiSum, map_sum, map_mul, hρ]
    apply sum_vanish
    have := Fintype.one_lt_card (α := 𝓞 K ⧸ P)
    omega
  have hnorm : Ideal.absNorm (Ideal.span {jacobiSum ξ ξ}) = Ideal.absNorm P := by
    rw [norm_jacobi ξ hξ hξ3, Ideal.absNorm_apply, Submodule.cardQuot_apply,
      Nat.card_eq_fintype_card]
  obtain ⟨I, hI⟩ := Ideal.dvd_iff_le.mpr hle
  rw [hI, map_mul] at hnorm
  have h1 : Ideal.absNorm I = 1 := by
    apply mul_left_cancel₀ (Ideal.absNorm_eq_zero_iff.not.mpr hp)
    rwa [mul_one]
  rw [hI, Ideal.absNorm_eq_one_iff.mp h1, ← Ideal.one_eq_top, mul_one]

end
end MO126.Residue

namespace MO126.Residue
open NumberField
noncomputable section
variable {K : Type} [Field K] [NumberField K] {w : 𝓞 K}

private lemma fibers_prod {F : Type} [Field F] [Fintype F]
    (ξ : MulChar F (𝓞 K)) (hξ : ξ ≠ 1) (hξ3 : ξ^3 = 1) :
    jacobiSum ξ ξ * jacobiSum ξ⁻¹ ξ⁻¹ = (Fintype.card F : 𝓞 K) := by
  let e := algebraMap (𝓞 K) K
  have he : Function.Injective e := RingOfIntegers.coe_injective
  have hψ := (MulChar.ringHomComp_ne_one_iff he).mpr hξ
  have hψψ : ξ.ringHomComp e * ξ.ringHomComp e ≠ 1 := by
    rw [← MulChar.ringHomComp_mul, MulChar.ringHomComp_ne_one_iff he]
    intro h
    rw [pow_succ, sq, h, one_mul] at hξ3
    exact hξ hξ3
  have hc : ringChar K ≠ ringChar F := by
    rw [ringChar.eq_zero]
    exact (CharP.ringChar_ne_zero_of_finite F).symm
  apply he
  rw [map_mul, map_natCast, ← jacobiSum_ringHomComp, ← jacobiSum_ringHomComp,
    ← MulChar.ringHomComp_inv]
  exact jacobiSum_mul_jacobiSum_inv hc hψ hψ hψψ

variable {p : ℕ} [hp : Fact p.Prime]

private lemma fibers_above {I : Ideal (𝓞 K)} (hI : Ideal.absNorm I = p) :
    I.IsPrime ∧ I.LiesOver (Ideal.span {(p : ℤ)}) ∧ I ≠ ⊥ := by
  have h : (Ideal.absNorm I).Prime := by rw [hI]; exact hp.out
  refine ⟨Ideal.isPrime_of_irreducible_absNorm h, ⟨?_⟩,
    Ideal.absNorm_eq_zero_iff.not.mp h.ne_zero⟩
  simpa only [hI] using Ideal.span_singleton_absNorm h

variable [IsCyclotomicExtension {3} ℚ K]

private lemma fibers_split (h3 : ¬ p ∣ 3) {I : Ideal (𝓞 K)} (hI : Ideal.absNorm I = p) :
    3 ∣ p - 1 := by
  obtain ⟨hprime, hover, -⟩ := fibers_above hI
  have hf : I.inertiaDeg ℤ = 1 :=
    Nat.pow_right_injective hp.out.two_le ((Ideal.pow_inertiaDeg p I).trans
      (hI.trans (pow_one p).symm))
  rw [IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd p K I h3,
    orderOf_eq_one_iff] at hf
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hp.out.one_le, Nat.cast_one, hf, sub_self]

private lemma fibers_pair (h3 : ¬ p ∣ 3) {A B : Ideal (𝓞 K)}
    (ha : Ideal.absNorm A = p) (hb : Ideal.absNorm B = p)
    (hab : A * B = Ideal.span {(p : 𝓞 K)}) :
    A ≠ B ∧ ∀ I : Ideal (𝓞 K), Ideal.absNorm I = p ↔ I = A ∨ I = B := by
  obtain ⟨hA, hL, ha0⟩ := fibers_above ha
  obtain ⟨hB, -, hb0⟩ := fibers_above hb
  constructor
  · intro he
    -- 若两个因子相同，则分歧指数为 2。
    have hm : Ideal.map (algebraMap ℤ (𝓞 K)) (Ideal.span {(p : ℤ)}) = A^2 := by
      rw [Ideal.map_span, Set.image_singleton, map_natCast, ← hab, ← he, sq]
    have hidx := IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd p K A h3
    rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (Ideal.span {(p : ℤ)}) A
      (by rw [hm]; exact pow_ne_zero _ ha0), hm,
      multiplicity_pow_self ha0 (Ideal.isUnit_iff.not.mpr hA.ne_top)] at hidx
    exact absurd hidx (by decide)
  · intro I
    constructor
    · intro hI
      have hprime := (fibers_above hI).1
      have hle : A * B ≤ I := by
        rw [hab, ← hI]
        exact Ideal.span_singleton_absNorm_le I
      exact (hprime.mul_le.mp hle).imp
        (fun h => ((hA.isMaximal ha0).eq_of_le hprime.ne_top h).symm)
        (fun h => ((hB.isMaximal hb0).eq_of_le hprime.ne_top h).symm)
    · rintro (rfl | rfl)
      · exact ha
      · exact hb

theorem fibers (hw : IsPrimitiveRoot w 3) (p : ℕ) [Fact p.Prime] (h3 : p ≠ 3) :
    (¬ 3 ∣ p-1 ∧ ∀ I : Ideal (𝓞 K), Ideal.absNorm I ≠ p) ∨
    ∃ ξ : MulChar (ZMod p) (𝓞 K), ξ ≠ 1 ∧ ξ^3 = 1 ∧
      Primary (Ideal.span {-jacobiSum ξ ξ}) (-jacobiSum ξ ξ) ∧
      Primary (Ideal.span {-jacobiSum ξ⁻¹ ξ⁻¹}) (-jacobiSum ξ⁻¹ ξ⁻¹) ∧
      Ideal.span {-jacobiSum ξ ξ} ≠ Ideal.span {-jacobiSum ξ⁻¹ ξ⁻¹} ∧
      ∀ I : Ideal (𝓞 K), Ideal.absNorm I = p ↔ I = Ideal.span {-jacobiSum ξ ξ} ∨ I = Ideal.span {-jacobiSum ξ⁻¹ ξ⁻¹} := by
  have hnd := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_three).not.mpr h3
  by_cases hd : 3 ∣ p-1
  · have hd' : 3 ∣ Fintype.card (ZMod p) - 1 := by rwa [ZMod.card]
    obtain ⟨ξ, ho⟩ := MulChar.exists_mulChar_orderOf (ZMod p) hd' hw
    have hξ : ξ ≠ 1 := by rw [Ne, ← orderOf_eq_one_iff, ho]; decide
    have hξ3 : ξ^3 = 1 := ho ▸ pow_orderOf_eq_one ξ
    have hi : ξ⁻¹ ≠ 1 := inv_ne_one.mpr hξ
    have hi3 : (ξ⁻¹)^3 = 1 := by rw [inv_pow, hξ3, inv_one]
    refine Or.inr ⟨ξ, hξ, hξ3, ⟨rfl, inv_primary hw ξ hξ3 hd'⟩,
      ⟨rfl, inv_primary hw ξ⁻¹ hi3 hd'⟩, fibers_pair hnd ?_ ?_ ?_⟩
    · rw [Ideal.span_singleton_neg, norm_jacobi ξ hξ hξ3, ZMod.card]
    · rw [Ideal.span_singleton_neg, norm_jacobi ξ⁻¹ hi hi3, ZMod.card]
    · rw [Ideal.span_singleton_mul_span_singleton, neg_mul_neg, fibers_prod ξ hξ hξ3, ZMod.card]
  · exact Or.inl ⟨hd, fun _ hI => hd (fibers_split hnd hI)⟩

end
end MO126.Residue

namespace MO126.Period

open OMA.S_mo_126849 PeriodPair Filter
open scoped Topology

noncomputable def curve (d : ℕ) : WeierstrassCurve ℤ := ⟨0,0,d,0,0⟩

-- 在半周期处比较微分方程两边的零点阶数。
private theorem g₃_ne (L : PeriodPair) (h₂ : L.g₂ = 0) : L.g₃ ≠ 0 := by
  intro h₃
  let x := L.ω₁ / 2
  have hx : x ∉ L.lattice := L.ω₁_div_two_notMem_lattice
  have ha := L.analyticOnNhd_weierstrassP x hx
  have hd : ℘'[L] x = 0 := by
    rw [← CharZero.eq_neg_self_iff, ← L.derivWeierstrassP_neg]
    have e : -x + (⟨L.ω₁, L.ω₁_mem_lattice⟩ : L.lattice).val = x := by
      change -(L.ω₁ / 2) + L.ω₁ = L.ω₁ / 2
      ring
    exact (congrArg ℘'[L] e.symm).trans
      (L.derivWeierstrassP_add_coe (-x) ⟨L.ω₁, L.ω₁_mem_lattice⟩)
  have hv : ℘[L] x = 0 := by
    simpa [hd, h₂, h₃] using (L.derivWeierstrassP_sq x hx).symm
  have ho : analyticOrderAt ℘'[L] x + 1 = analyticOrderAt ℘[L] x := by
    simpa [hv] using ha.analyticOrderAt_deriv_add_one
  have he : ℘'[L] ^ 2 =ᶠ[𝓝 x] (fun _ : ℂ => (4 : ℂ)) * ℘[L] ^ 3 := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hx] with z hz
    simpa [h₂, h₃] using L.derivWeierstrassP_sq z hz
  have h := analyticOrderAt_congr he
  have hc : AnalyticAt ℂ (fun _ : ℂ => (4 : ℂ)) x := analyticAt_const
  rw [analyticOrderAt_pow (L.analyticOnNhd_derivWeierstrassP x hx),
    analyticOrderAt_mul hc (ha.pow 3), hc.analyticOrderAt_eq_zero.mpr (by norm_num),
    zero_add, analyticOrderAt_pow ha, ← ho] at h
  cases hn : analyticOrderAt ℘'[L] x with
  | top =>
    have hf := L.meromorphic_weierstrassP.exists_meromorphicOrderAt_ne_top_iff_forall.mp
      ⟨0, by rw [L.order_weierstrassP 0 (zero_mem _)]; norm_num⟩ x
    apply hf
    rw [ha.meromorphicOrderAt_eq, ← ho, hn]
    simp
  | coe n =>
    rw [hn, nsmul_eq_mul, nsmul_eq_mul] at h
    norm_cast at h
    omega

-- 以乘法诱导的格点双射重排 Eisenstein 级数。
private theorem G_scale (L M : PeriodPair) (s : ℂ) (hs : s ≠ 0)
    (hm : ∀ z : ℂ, z ∈ L.lattice ↔ s * z ∈ M.lattice) (n : ℕ) :
    M.G n = L.G n / s ^ n := by
  let e : L.lattice ≃ M.lattice := (Equiv.mulLeft₀ s hs).subtypeEquiv hm
  unfold PeriodPair.G
  rw [← e.tsum_eq, ← tsum_div_const]
  refine tsum_congr fun z => ?_
  change ((s * (z : ℂ)) ^ n)⁻¹ = ((z : ℂ) ^ n)⁻¹ / s ^ n
  rw [mul_pow, mul_inv_rev, div_eq_mul_inv]

private noncomputable def triangular {w : ℂ} (hw : IsPrimitiveRoot w 3)
    (s : ℂ) (hs : s ≠ 0) : PeriodPair where
  ω₁ := s
  ω₂ := s * w
  indep := by
    apply (LinearIndependent.pair_iff' hs).mpr
    intro a ha
    rw [Complex.real_smul, mul_comm _ s] at ha
    have he : (a : ℂ) = w := mul_left_cancel₀ hs ha
    have ha3 : a ^ 3 = (1 : ℝ) ^ 3 := by
      rw [one_pow]
      exact_mod_cast (show (a : ℂ) ^ 3 = 1 by rw [he, hw.pow_eq_one])
    have ha1 := (show Odd 3 by decide).pow_injective ha3
    exact hw.ne_one (by decide) (by rw [← he, ha1, Complex.ofReal_one])

private theorem triangular_mem {w : ℂ} (hw : IsPrimitiveRoot w 3) (s : ℂ) (hs : s ≠ 0)
    (z : ℂ) : z ∈ (triangular hw s hs).lattice ↔
      ∃ a b : ℤ, z = s * (a + b * w) := by
  rw [PeriodPair.mem_lattice]
  refine exists_congr fun a => exists_congr fun b => ?_
  change (a : ℂ) * s + b * (s * w) = z ↔ _
  rw [eq_comm, show (a : ℂ) * s + b * (s * w) = s * (a + b * w) by ring]

private theorem g₂_zero {w : ℂ} (hw : IsPrimitiveRoot w 3) (L : PeriodPair)
    (hm : ∀ z : ℂ, z ∈ L.lattice ↔ ∃ a b : ℤ, z = a + b * w) : L.g₂ = 0 := by
  have hw0 := hw.ne_zero (by decide)
  have hw2 : w ^ 2 + w + 1 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (hw.ne_one (by decide)))
    linear_combination hw.pow_eq_one
  have stable : ∀ z : ℂ, z ∈ L.lattice → w * z ∈ L.lattice := by
    intro z hz
    rw [hm] at hz ⊢
    obtain ⟨a, b, rfl⟩ := hz
    refine ⟨-b, a - b, ?_⟩
    push_cast
    linear_combination (b : ℂ) * hw2
  have hrot : ∀ z : ℂ, z ∈ L.lattice ↔ w * z ∈ L.lattice := by
    intro z
    refine ⟨stable z, fun hz => ?_⟩
    have h := stable _ (stable _ hz)
    rwa [← mul_assoc, ← mul_assoc, ← pow_two, ← pow_succ, hw.pow_eq_one, one_mul] at h
  have h := (eq_div_iff (pow_ne_zero 4 hw0)).mp (G_scale L L w hw0 hrot 4)
  suffices L.G 4 = 0 by rw [PeriodPair.g₂, this, mul_zero]
  by_contra hn
  exact (by decide : ¬ 3 ∣ 4) (hw.dvd_of_pow_eq_one _ (mul_left_cancel₀ hn
    (h.trans (mul_one _).symm)))

theorem period_family (w : ℂ) (hw : IsPrimitiveRoot w 3) :
    ∃ Ω : ℂ, Ω ≠ 0 ∧ ∀ (d : ℕ) (r : ℂ), d ≠ 0 → r^3 = (d : ℂ) →
      (curve d).Δ ≠ 0 ∧ ∃ Λ : PeriodPair, IsPeriodLattice (curve d) Λ ∧
        ∀ z : ℂ, z ∈ Λ.lattice ↔ ∃ a b : ℤ, z = Ω / r * (a + b * w) := by
  let L := triangular hw 1 one_ne_zero
  have hm : ∀ z : ℂ, z ∈ L.lattice ↔ ∃ a b : ℤ, z = a + b * w := by
    simpa only [one_mul] using triangular_mem hw 1 one_ne_zero
  have h₂ := g₂_zero hw L hm
  have h₃ := g₃_ne L h₂
  obtain ⟨Ω, hΩ⟩ := IsAlgClosed.exists_pow_nat_eq (-L.g₃) (by decide : 0 < 6)
  have hΩ0 : Ω ≠ 0 := by
    intro he
    simp [he, h₃] at hΩ
  refine ⟨Ω, hΩ0, ?_⟩
  intro d r hd hr
  have hr0 : r ≠ 0 := by
    intro he
    exact hd (by simpa [he] using hr.symm)
  let s := Ω / r
  have hs : s ≠ 0 := div_ne_zero hΩ0 hr0
  let M := triangular hw s hs
  have hscale : ∀ z : ℂ, z ∈ L.lattice ↔ s * z ∈ M.lattice := by
    intro z
    rw [hm, triangular_mem hw s hs]
    exact exists_congr fun a => exists_congr fun b => (mul_right_inj' hs).symm
  refine ⟨?_, M, ⟨?_, ?_⟩, triangular_mem hw s hs⟩
  · norm_num [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, hd]
  · rw [PeriodPair.g₂, G_scale L M s hs hscale, ← mul_div_assoc, ← PeriodPair.g₂, h₂]
    simp [curve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  · have hr6 : r ^ 6 = (d : ℂ) ^ 2 := by rw [show 6 = 3 * 2 by decide, pow_mul, hr]
    rw [PeriodPair.g₃, G_scale L M s hs hscale, ← mul_div_assoc, ← PeriodPair.g₃,
      show s = Ω / r from rfl, div_pow, hr6, hΩ, div_div_eq_mul_div, div_neg,
      mul_div_cancel_left₀ _ h₃]
    norm_num [curve, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆]
    ring

end MO126.Period

namespace MO126.Count
open OMA.S_mo_126849 Finset
noncomputable section
variable {p : ℕ} [Fact p.Prime]

private def roots (a : ZMod p) : ℕ := #{x : ZMod p | x ^ 3 = a}

private lemma trace_eq (d p : ℕ) [Fact p.Prime] :
    frobeniusTrace (Period.curve d) p =
      (p : ℤ) - ↑(∑ y : ZMod p, roots (y * (y + (d : ZMod p)))) := by
  have eqn (x y : ZMod p) :
      ((Period.curve d).map (Int.castRingHom (ZMod p))).toAffine.Equation x y ↔
        x ^ 3 = y * (y + d) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    simp [Period.curve, WeierstrassCurve.toAffine, WeierstrassCurve.map,
      mul_add, pow_two, mul_comm, eq_comm]
  unfold frobeniusTrace
  simp_rw [eqn]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, Fintype.sum_prod_type_right]
  simp only [roots, card_filter]

theorem inert (d p : ℕ) [Fact p.Prime] (hp : ¬ 3 ∣ p - 1) :
    frobeniusTrace (Period.curve d) p = 0 := by
  have hc : (Nat.card (ZMod p)ˣ).Coprime 3 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
    exact ((Nat.prime_three.coprime_iff_not_dvd).mpr hp).symm
  have hb : Function.Bijective (fun x : ZMod p ↦ x ^ 3) := by
    refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_, rfl⟩
    intro a
    by_cases ha : a = 0
    · exact ⟨0, by simp [ha]⟩
    obtain ⟨u, hu⟩ := hc.pow_left_bijective.surjective (Units.mk0 a ha)
    exact ⟨u, by simpa using congrArg Units.val hu⟩
  have h (a : ZMod p) : roots a = 1 := by
    apply card_eq_one_iff_existsUnique.mpr
    simpa only [mem_filter, mem_univ, true_and] using hb.existsUnique a
  simp [trace_eq, h, ZMod.card]

private lemma cube_val {ξ : MulChar (ZMod p) ℂ} (h3 : ξ ^ 3 = 1)
    {x : ZMod p} (hx : x ≠ 0) : ξ x ^ 3 = 1 := by
  rw [← ξ.pow_apply' (by decide : 3 ≠ 0), h3, MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)]

private def weight (ξ : MulChar (ZMod p) ℂ) (a : ZMod p) : ℕ := by
  classical
  exact if a = 0 then 1 else if ξ a = 1 then 3 else 0

private lemma weight_eq {ξ : MulChar (ZMod p) ℂ} (h3 : ξ ^ 3 = 1) (a : ZMod p) :
    (weight ξ a : ℂ) = 1 + ξ a + (ξ⁻¹) a := by
  have hi : ξ⁻¹ = ξ ^ 2 := inv_eq_of_mul_eq_one_left (by rwa [← pow_succ])
  rw [hi, MulChar.pow_apply' _ two_ne_zero]
  by_cases ha : a = 0
  · simp [ha, weight, MulChar.map_zero]
  by_cases h : ξ a = 1
  · norm_num [weight, ha, h]
  have hz : (ξ a - 1) * (1 + ξ a + ξ a ^ 2) = 0 := by
    linear_combination cube_val h3 ha
  simpa [weight, ha, h] using ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr h)).symm

private lemma roots_le {ξ : MulChar (ZMod p) ℂ} (h3 : ξ ^ 3 = 1) (a : ZMod p) :
    roots a ≤ weight ξ a := by
  by_cases ha : a = 0
  · simp [roots, weight, ha, Finset.filter_eq']
  by_cases h : ξ a = 1
  · simp only [weight, if_neg ha, if_pos h]
    have he : (univ.filter fun x : ZMod p ↦ x ^ 3 = a) = (Polynomial.nthRoots 3 a).toFinset := by
      ext x
      simp [Polynomial.mem_nthRoots (by decide : 0 < 3)]
    unfold roots
    rw [he]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 3 a)
  · have he : (univ.filter fun x : ZMod p ↦ x ^ 3 = a) = ∅ := by
      refine filter_eq_empty_iff.mpr ?_
      intro x _ hx
      apply h
      rw [← hx, map_pow]
      exact cube_val h3 (fun h0 ↦ ha (by simp [← hx, h0]))
    simp [roots, he]

-- 逐项上界与根数有相同的总和，因此每一项都取等。
private lemma roots_eq {ξ : MulChar (ZMod p) ℂ} (hn : ξ ≠ 1) (h3 : ξ ^ 3 = 1)
    (a : ZMod p) : (roots a : ℂ) = 1 + ξ a + (ξ⁻¹) a := by
  have hr : ∑ x : ZMod p, roots x = p := by
    unfold roots
    rw [← card_eq_sum_card_fiberwise (f := fun x : ZMod p ↦ x ^ 3)
      (s := univ) (t := univ) (fun _ _ ↦ mem_univ _), card_univ, ZMod.card]
  have hw : ∑ x : ZMod p, weight ξ x = p := by
    apply Nat.cast_injective (R := ℂ)
    simp only [Nat.cast_sum, weight_eq h3, sum_add_distrib, MulChar.sum_eq_zero_of_ne_one hn,
      MulChar.sum_eq_zero_of_ne_one (inv_ne_one.mpr hn), add_zero, sum_const, card_univ,
      ZMod.card, nsmul_eq_mul, mul_one]
  have he := (sum_eq_sum_iff_of_le (s := univ) (f := roots) (g := weight ξ)
    (fun x _ ↦ roots_le h3 x)).mp (hr.trans hw.symm)
  rw [he a (mem_univ a), weight_eq h3]

private lemma sum_eq {ξ : MulChar (ZMod p) ℂ} (h3 : ξ ^ 3 = 1)
    {b : ZMod p} (hb : b ≠ 0) :
    ∑ y : ZMod p, ξ (y * (y + b)) = ξ b ^ 2 * jacobiSum ξ ξ := by
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ (-b) (neg_ne_zero.mpr hb)), jacobiSum, mul_sum]
  refine sum_congr rfl fun t _ ↦ ?_
  change ξ (-b * t * (-b * t + b)) = _
  rw [show -b * t * (-b * t + b) = -1 * b ^ 2 * (t * (1 - t)) by ring,
    map_mul, map_mul, map_pow, map_mul, MulChar.val_neg_one_eq_one_of_odd_order (by decide) h3,
    one_mul]

theorem split (d p : ℕ) [Fact p.Prime] (hd : ¬ p ∣ d)
    (ξ : MulChar (ZMod p) ℂ) (hn : ξ ≠ 1) (h3 : ξ ^ 3 = 1) :
    (frobeniusTrace (Period.curve d) p : ℂ) =
      -(ξ d ^ 2 * jacobiSum ξ ξ + (ξ⁻¹) d ^ 2 * jacobiSum ξ⁻¹ ξ⁻¹) := by
  have hd' : (d : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff d p).not.mpr hd
  have hi : (ξ⁻¹) ^ 3 = 1 := by rw [inv_pow, h3, inv_one]
  rw [trace_eq, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Nat.cast_sum]
  simp_rw [roots_eq hn h3]
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, ZMod.card,
    nsmul_eq_mul, mul_one, sum_eq h3 hd', sum_eq hi hd']
  ring

end
end MO126.Count

namespace MO126.Attach
open NumberField OMA.S_mo_126849
noncomputable section

private lemma good {p d : ℕ} (h : ¬ (p : ℤ) ∣ (Period.curve d).Δ) :
    p ≠ 3 ∧ ¬ p ∣ d := by
  have hΔ : (Period.curve d).Δ = -27 * (d : ℤ)^4 := by
    simp only [Period.curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [hΔ] at h
  constructor
  · rintro rfl
    exact h (dvd_mul_of_dvd_left (by norm_num) _)
  · intro hd
    have hd' : (p : ℤ) ∣ (d : ℤ) := by exact_mod_cast hd
    exact h (dvd_mul_of_dvd_right (hd'.pow (by decide)) _)

variable {K : Type} [Field K] [NumberField K]
  {w : 𝓞 K} {χ : MulChar (ZMod 19) (𝓞 K)} {ev : 𝓞 K →+* ZMod 19}

omit [NumberField K] in
private lemma twist (he : EvalOK w ev) (hc : ChiOK w χ)
    {i p : ℕ} [Fact p.Prime] (hd : ¬ p ∣ 19^i)
    {ξ : MulChar (ZMod p) (𝓞 K)} (hn : ξ ≠ 1) (h3 : ξ^3 = 1) :
    (χ p * χ (ev (-jacobiSum ξ ξ)))^i = ξ (↑(19^i : ℕ)) ^ 2 := by
  by_cases hi : i = 0
  · simp [hi]
  have hZ : (3 : ZMod 19) ≠ 0 := by decide
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  have h19 : ¬ p ∣ 19 := fun h => hd (h.pow hi)
  have hchar : ringChar (ZMod 19) ≠ ringChar (ZMod p) := by
    rw [ZMod.ringChar_zmod_n, ZMod.ringChar_zmod_n]
    exact fun h => h19 h.symm.dvd
  have hs : ∀ x, ev (χ x) = x ^ ((Fintype.card (ZMod 19) - 1) / 3) := by
    intro x
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
    have h := (he.2 _).mpr (hc.2.2 n)
    rw [map_sub, map_pow, map_intCast ev, sub_eq_zero] at h
    rw [ZMod.card]
    exact h
  have h1 := Recip.reciprocity_product ev hchar hZ hn h3 hc.1 hc.2.1 hs
  rw [ZMod.card, ZMod.card, Nat.cast_ofNat, mul_assoc] at h1
  have hu : IsUnit (19 : ZMod p) := by
    apply isUnit_iff_ne_zero.mpr
    simpa only [Nat.cast_ofNat] using (ZMod.natCast_eq_zero_iff 19 p).not.mpr h19
  have hcube : ξ 19 ^ 3 = 1 := by
    rw [← MulChar.pow_apply' ξ (by decide : 3 ≠ 0), h3, MulChar.one_apply hu]
  have heq : χ p * χ (ev (-jacobiSum ξ ξ)) = ξ 19 ^ 2 := by
    apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h1)
    rw [h1, ← pow_succ', hcube]
  rw [heq, Nat.cast_pow, Nat.cast_ofNat, map_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]

theorem attach [Algebra K ℂ] [IsCyclotomicExtension {3} ℚ K]
    (hw : IsPrimitiveRoot w 3) (he : EvalOK w ev) (hc : ChiOK w χ)
    {i : ℕ} {ψ : Ideal (𝓞 K) →* ℂ} (hs : PsiSpec ev χ i ψ) :
    IsAttachedTo ψ (Period.curve (19^i)) := by
  intro p hp hΔ
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hp3, hd⟩ := good hΔ
  rcases Residue.fibers hw p hp3 with ⟨hi, hnone⟩ | ⟨ξ, hn, h3, ha, hb, hab, hall⟩
  · have hempty : {I : Ideal (𝓞 K) | Ideal.absNorm I = p} = ∅ := by
      exact Set.eq_empty_of_forall_notMem hnone
    rw [thetaCoeff, hempty, finsum_mem_empty, Count.inert _ p hi, Int.cast_zero]
  · have hpair : {I : Ideal (𝓞 K) | Ideal.absNorm I = p} =
        {Ideal.span {-jacobiSum ξ ξ}, Ideal.span {-jacobiSum ξ⁻¹ ξ⁻¹}} := by
      apply Set.ext
      intro I
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact hall I
    let ι := (algebraMap K ℂ).comp (algebraMap (𝓞 K) K)
    have hinj : Function.Injective ι :=
      (algebraMap K ℂ).injective.comp RingOfIntegers.coe_injective
    have term (a : MulChar (ZMod p) (𝓞 K)) (hne : a ≠ 1) (hcub : a^3 = 1)
        (hprim : Primary (Ideal.span {-jacobiSum a a}) (-jacobiSum a a))
        (hnorm : Ideal.absNorm (Ideal.span {-jacobiSum a a}) = p) :
        ψ (Ideal.span {-jacobiSum a a}) =
          -((a.ringHomComp ι) (↑(19^i : ℕ)) ^ 2 * jacobiSum (a.ringHomComp ι) (a.ringHomComp ι)) := by
      rw [hs.2 _ _ hprim, hnorm, twist he hc hd hne hcub]
      change ι (-jacobiSum a a * a (↑(19^i : ℕ)) ^ 2) = _
      rw [map_mul, map_neg, map_pow, MulChar.ringHomComp_apply, jacobiSum_ringHomComp,
        neg_mul, mul_comm]
    have hci : (ξ⁻¹)^3 = 1 := by rw [inv_pow, h3, inv_one]
    have hcn : ξ.ringHomComp ι ≠ 1 := (MulChar.ringHomComp_ne_one_iff hinj).mpr hn
    have hc3 : (ξ.ringHomComp ι)^3 = 1 := by
      rw [MulChar.ringHomComp_pow, h3, MulChar.ringHomComp_one]
    rw [thetaCoeff, hpair, finsum_mem_pair hab,
      term ξ hn h3 ha ((hall _).mpr (.inl rfl)),
      term ξ⁻¹ (inv_ne_one.mpr hn) hci hb ((hall _).mpr (.inr rfl)),
      Count.split _ p hd _ hcn hc3, MulChar.ringHomComp_inv]
    ring

end
end MO126.Attach

namespace MO126.Split
open NumberField Polynomial IntermediateField
open scoped Pointwise
noncomputable section

variable {K : Type} [Field K] [NumberField K] {w : 𝓞 K}

def ray [Algebra K ℂ] (t : ℂ) : IntermediateField K ℂ := IntermediateField.adjoin K {t}

omit [NumberField K] in
private lemma integral [Algebra K ℂ] {t : ℂ} (ht : t^3 = includeC (beta w)) :
    IsIntegral K t := by
  apply IsIntegral.of_pow (n := 3) (by decide)
  rw [ht]
  exact isIntegral_algebraMap

omit [NumberField K] in
private lemma gen_cube [Algebra K ℂ] {t : ℂ} (ht : t^3 = includeC (beta w)) :
    (AdjoinSimple.gen K t)^3 = algebraMap K (ray (K:=K) t) (beta w : K) := by
  apply Subtype.ext
  exact ht

theorem galois [Algebra K ℂ] (hw : IsPrimitiveRoot w 3) {t : ℂ}
    (ht : t^3 = includeC (beta w)) (hb : Prime (beta w)) :
    FiniteDimensional K (ray (K:=K) t) ∧ IsGalois K (ray (K:=K) t) := by
  let L := ray (K:=K) t
  have h := integral ht
  let b : PowerBasis K L := adjoin.powerBasis h
  have he : b.gen ^ 3 = algebraMap K L (beta w : K) := gen_cube ht
  have hs : IsSplittingField K L (X^3 - C (beta w : K)) := by
    constructor
    · rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
      exact X_pow_sub_C_splits_of_isPrimitiveRoot
        ((hw.map_of_injective RingOfIntegers.coe_injective).map_of_injective
          (algebraMap K L).injective) (gen_cube ht)
    · rw [eq_top_iff, ← b.adjoin_gen_eq_top]
      apply Algebra.adjoin_mono
      rw [Set.singleton_subset_iff, mem_rootSet_of_ne (X_pow_sub_C_ne_zero (by decide) _),
        aeval_def, eval₂_sub, eval₂_X_pow, eval₂_C, he, sub_self]
  exact ⟨adjoin.finiteDimensional h, IsGalois.of_separable_splitting_field
    (separable_X_pow_sub_C (n := 3) (beta w : K) (by norm_num)
      (RingOfIntegers.coe_ne_zero_iff.mpr hb.ne_zero))⟩

private lemma norm_three [IsCyclotomicExtension {3} ℚ K]
    (P : Ideal (𝓞 K)) [P.IsMaximal] (h : (3 : 𝓞 K) ∈ P) : P.absNorm = 3 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : P.LiesOver (Ideal.span {((3 : ℕ) : ℤ)}) :=
    (Ideal.liesOver_span_iff Ideal.IsPrime.ne_top'
      (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 3))).mpr (by simpa using h)
  rw [← Ideal.pow_inertiaDeg 3 P, IsCyclotomicExtension.Rat.inertiaDeg_eq_of_prime 3 K P,
    pow_one]

private lemma lambda_sq {R : Type} [CommRing R] [IsDomain R] {z : R}
    (hz : IsPrimitiveRoot z 3) : (z - 1)^2 * z^2 = -3 := by
  have he : z^2 + z + 1 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (hz.ne_one (by decide)))
    linear_combination hz.pow_eq_one
  linear_combination (z^2 - 3*z + 3) * he

private lemma cubic_aux {F : Type} [Field F] {z u s : F}
    (hz : IsPrimitiveRoot z 3) (hu : u^3 = 3*z - 2) (hs : (z-1)*s = u-1) :
    s^3 = z^2 * (u*s - 1) := by
  have he := lambda_sq hz
  have h : u = (z-1)*s + 1 := by linear_combination -hs
  rw [h] at hu ⊢
  apply mul_left_cancel₀ (pow_ne_zero 3 (sub_ne_zero.mpr (hz.ne_one (by decide))))
  linear_combination hu - (z-1)*(((z-1)*s+1)*s-1)*he

-- s = (u - 1)/(z - 1) 满足首一方程，模范数为 3 的素理想时会给出 s³ = s - 1。
private lemma int_aux {L : Type} [Field L] [NumberField L] {z u : 𝓞 L}
    (hz : IsPrimitiveRoot z 3) (hu : u^3 = 3*z - 2) :
    ∃ s : 𝓞 L, (z-1)*s = u-1 ∧ s^3 = z^2 * (u*s - 1) := by
  have hz' := hz.map_of_injective RingOfIntegers.coe_injective
  have hu' : (u : L)^3 = 3*(z : L) - 2 := by
    simpa only [map_pow, map_sub, map_mul, map_ofNat] using
      congrArg (algebraMap (𝓞 L) L) hu
  let y := ((u : L)-1) / ((z : L)-1)
  have hy : ((z : L)-1)*y = (u : L)-1 :=
    mul_div_cancel₀ _ (sub_ne_zero.mpr (hz'.ne_one (by decide)))
  have hc := cubic_aux hz' hu' hy
  have hi : IsIntegral (𝓞 L) y := by
    refine ⟨X^3 - C (z^2) * (C u * X - 1), monic_X_pow_sub ?_, ?_⟩
    · compute_degree!
    · rw [← aeval_def]
      simp only [map_sub, map_pow, aeval_X, map_mul, aeval_C, map_one, hc, sub_self]
  obtain ⟨s, hs⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  rw [← hs] at hy hc
  refine ⟨s, RingOfIntegers.coe_injective ?_, RingOfIntegers.coe_injective ?_⟩
  · simpa only [map_mul, map_sub, map_one] using hy
  · simpa only [map_mul, map_sub, map_one, map_pow] using hc

local instance residueField (R : Type) [CommRing R] (P : Ideal R) [P.IsMaximal] :
    Field (R ⧸ P) := Ideal.Quotient.field P

private lemma pow_norm (P : Ideal (𝓞 K)) [P.IsMaximal] (hp : P ≠ ⊥)
    (x : 𝓞 K ⧸ P) : x ^ P.absNorm = x := by
  have := Ring.HasFiniteQuotients.finiteQuotient hp
  let := Fintype.ofFinite (𝓞 K ⧸ P)
  change x ^ Nat.card (𝓞 K ⧸ P) = x
  rw [Nat.card_eq_fintype_card, FiniteField.pow_card]

private lemma no_norm_three {u : 𝓞 K} (hw : IsPrimitiveRoot w 3)
    (hu : u^3 = 3*w - 2) (P : Ideal (𝓞 K)) [P.IsMaximal] (hn : P.absNorm = 3) : False := by
  have hp : P ≠ ⊥ := by
    intro h
    rw [h, Ideal.absNorm_bot] at hn
    contradiction
  have hc (a : 𝓞 K) : Ideal.Quotient.mk P a ^ 3 = Ideal.Quotient.mk P a := by
    simpa only [hn] using pow_norm P hp (Ideal.Quotient.mk P a)
  have hw' : Ideal.Quotient.mk P w = 1 := by
    rw [← hc w, ← map_pow, hw.pow_eq_one, map_one]
  obtain ⟨s, hs, he⟩ := int_aux hw hu
  have hu' : Ideal.Quotient.mk P u = 1 := by
    apply sub_eq_zero.mp
    rw [← map_one (Ideal.Quotient.mk P), ← map_sub, ← hs, map_mul, map_sub, map_one,
      hw', sub_self, zero_mul]
  have h := congrArg (Ideal.Quotient.mk P) he
  rw [map_pow, hc, map_mul, map_pow, hw', one_pow, one_mul, map_sub, map_mul, hu',
    one_mul, map_one] at h
  exact one_ne_zero (by linear_combination h : (1 : 𝓞 K ⧸ P) = 0)

private lemma dvd_norm (hw : IsPrimitiveRoot w 3)
    (P : Ideal (𝓞 K)) [P.IsMaximal] (hp : P ≠ ⊥) (h3 : (3 : 𝓞 K) ∉ P) :
    3 ∣ P.absNorm - 1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have := Ring.HasFiniteQuotients.finiteQuotient hp
  let := Fintype.ofFinite (𝓞 K ⧸ P)
  have hw' : Ideal.Quotient.mk P w ^ 3 = 1 := by rw [← map_pow, hw.pow_eq_one, map_one]
  have hne : Ideal.Quotient.mk P w ≠ 1 := by
    intro he
    apply h3
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    have h := congrArg (Ideal.Quotient.mk P) (lambda_sq hw)
    rw [map_mul, map_pow, map_sub, map_one, he, sub_self, zero_pow (by decide), zero_mul,
      map_neg] at h
    exact neg_eq_zero.mp h.symm
  have hn : Ideal.Quotient.mk P w ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide)] at hw'
    exact zero_ne_one hw'
  change 3 ∣ Nat.card (𝓞 K ⧸ P) - 1
  rw [Nat.card_eq_fintype_card, ← orderOf_eq_prime hw' hne]
  exact orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one _ hn)

private lemma in_base {F E : Type} [Field F] [Field E] [Algebra F E] [Finite F]
    (x : E) (h : x ^ Nat.card F = x) : ∃ a : F, algebraMap F E a = x := by
  let := Fintype.ofFinite F
  have hn : (X ^ Nat.card F - X : F[X]) ≠ 0 := by
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.X_pow_card_sub_X_ne_zero F Fintype.one_lt_card
  apply Polynomial.splits_X_pow_nat_card_sub_X.mem_range_of_isRoot hn
  rw [Polynomial.map_sub, Polynomial.map_pow, map_X, IsRoot.def, eval_sub, eval_pow, eval_X,
    h, sub_self]

-- 若两个不同的立方根同余，立方差的二次因子约化后给出 3 * (f y)² = 0。
private lemma same_cube {R E : Type} [CommRing R] [IsDomain R] [Field E]
    (f : R →+* E) {x y : R} (h : x^3 = y^3) (hf : f x = f y)
    (hy : f y ≠ 0) (h3 : (3 : E) ≠ 0) : x = y := by
  by_contra he
  have hz : x^2 + x*y + y^2 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr he)
    linear_combination h
  have h' := congrArg f hz
  rw [map_add, map_add, map_pow, map_mul, map_pow, map_zero, hf] at h'
  exact (mul_ne_zero h3 (pow_ne_zero 2 hy)) (by linear_combination h')

section
variable {L : Type} [Field L] [NumberField L] [Algebra K L] {u : 𝓞 L}
    (P : Ideal (𝓞 K)) [P.IsMaximal] (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver P]

omit [NumberField K] [NumberField L] [P.IsMaximal] [Q.IsMaximal] in
private lemma residue_ne (hu : u^3 = algebraMap (𝓞 K) (𝓞 L) (beta w)) (hn : beta w ∉ P) :
    Ideal.Quotient.mk Q u ≠ 0 := by
  intro he
  apply hn
  rw [Ideal.mem_of_liesOver Q P, ← Ideal.Quotient.eq_zero_iff_mem, ← hu,
    map_pow, he, zero_pow (by decide)]

omit [NumberField L] in
private lemma criterion (hw : IsPrimitiveRoot w 3)
    (hu : u^3 = algebraMap (𝓞 K) (𝓞 L) (beta w))
    (hp : P ≠ ⊥) (hn : beta w ∉ P) (h3 : (3 : 𝓞 K) ∉ P) :
    (Ideal.Quotient.mk P (beta w)) ^ ((P.absNorm - 1)/3) = 1 ↔
      (Ideal.Quotient.mk Q u) ^ P.absNorm = Ideal.Quotient.mk Q u := by
  have hd := dvd_norm hw P hp h3
  have h0 := Ideal.absNorm_eq_zero_iff.not.mpr hp
  have hne := residue_ne P Q hu hn
  rw [← (algebraMap (𝓞 K ⧸ P) (𝓞 L ⧸ Q)).injective.eq_iff, map_pow,
    Ideal.Quotient.algebraMap_mk_of_liesOver, map_one, ← hu, map_pow, ← pow_mul,
    Nat.mul_div_cancel' hd, ← mul_left_inj' hne, pow_sub_one_mul h0, one_mul]

private lemma stabilizer_trivial [IsGalois K L] (b : PowerBasis K L) (hb : b.gen = (u : L))
    (hu : u^3 = algebraMap (𝓞 K) (𝓞 L) (beta w))
    (hp : P ≠ ⊥) (hn : beta w ∉ P) (h3 : (3 : 𝓞 K) ∉ P)
    (hx : (Ideal.Quotient.mk Q u) ^ P.absNorm = Ideal.Quotient.mk Q u) :
    MulAction.stabilizer Gal(L/K) Q = ⊥ := by
  have := IsGaloisGroup.of_isFractionRing Gal(L/K) (𝓞 K) (𝓞 L) K L
  have := Ring.HasFiniteQuotients.finiteQuotient hp
  have h3Q : (3 : 𝓞 L ⧸ Q) ≠ 0 := by
    intro he
    apply h3
    rw [Ideal.mem_of_liesOver Q P, ← Ideal.Quotient.eq_zero_iff_mem, map_ofNat, map_ofNat]
    exact he
  obtain ⟨a, ha⟩ := in_base (F := 𝓞 K ⧸ P) (Ideal.Quotient.mk Q u) hx
  rw [Subgroup.eq_bot_iff_forall]
  intro σ hσ
  let τ := Ideal.Quotient.stabilizerHom Q P Gal(L/K) ⟨σ, hσ⟩
  have he : Ideal.Quotient.mk Q (σ • u) = Ideal.Quotient.mk Q u := by
    change τ (Ideal.Quotient.mk Q u) = _
    rw [← ha, τ.commutes]
  have he' : (σ • u)^3 = u^3 := by rw [← smul_pow', hu, smul_algebraMap]
  have hs := same_cube (Ideal.Quotient.mk Q) he' he (residue_ne P Q hu hn) h3Q
  have ha' : σ.toAlgHom = (1 : Gal(L/K)).toAlgHom := by
    apply b.algHom_ext
    rw [hb]
    exact congrArg (algebraMap (𝓞 L) L) hs
  exact AlgEquiv.ext fun x => DFunLike.congr_fun ha' x

include P in
private lemma indices [IsGalois K L] (h : MulAction.stabilizer Gal(L/K) Q = ⊥) :
    Q.ramificationIdx (𝓞 K) = 1 ∧ Q.inertiaDeg (𝓞 K) = 1 := by
  have := IsGaloisGroup.of_isFractionRing Gal(L/K) (𝓞 K) (𝓞 L) K L
  have he := Ideal.card_stabilizer_eq (G := Gal(L/K)) P Q
  rw [h, Subgroup.card_bot, Ideal.ramificationIdxIn_eq_ramificationIdx P Q Gal(L/K),
    Ideal.inertiaDegIn_eq_inertiaDeg P Q Gal(L/K)] at he
  exact ⟨Nat.dvd_one.mp ⟨_, he⟩, Nat.dvd_one.mp ⟨_, he.trans (mul_comm _ _)⟩⟩

end

private lemma split_aux [IsCyclotomicExtension {3} ℚ K]
    {L : Type} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (hw : IsPrimitiveRoot w 3) (u : 𝓞 L) (b : PowerBasis K L) (hb : b.gen = (u : L))
    (hu : u^3 = algebraMap (𝓞 K) (𝓞 L) (beta w))
    (P : Ideal (𝓞 K)) [P.IsMaximal] (hp : P ≠ ⊥) (hn : beta w ∉ P) :
    (∀ Q : Ideal (𝓞 L), Q.IsPrime → Q.LiesOver P →
         Q.ramificationIdx (𝓞 K) = 1 ∧ Q.inertiaDeg (𝓞 K) = 1) ↔
       (3 : 𝓞 K) ∉ P ∧ (Ideal.Quotient.mk P (beta w)) ^ ((P.absNorm - 1)/3) = 1 := by
  constructor
  · intro h
    obtain ⟨⟨Q, hQ, hl⟩⟩ := (inferInstance : Nonempty (P.primesOver (𝓞 L)))
    have : Q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q P
    have he := Ideal.absNorm_pow_inertiaDeg P Q
    rw [(h Q hQ hl).2, pow_one] at he
    have h3 : (3 : 𝓞 K) ∉ P := by
      intro h3'
      have hw' := hw.map_of_injective (RingOfIntegers.algebraMap.injective K L)
      refine no_norm_three (u := u) hw' ?_ Q (he.symm.trans (norm_three P h3'))
      rw [hu, beta, map_sub, map_mul, map_ofNat, map_ofNat]
    refine ⟨h3, (criterion P Q hw hu hp hn h3).mpr ?_⟩
    rw [he, pow_norm Q (Ideal.ne_bot_of_liesOver_of_ne_bot hp Q)]
  · rintro ⟨h3, hx⟩ Q hQ hl
    have : Q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q P
    exact indices P Q (stabilizer_trivial P Q b hb hu hp hn h3
      ((criterion P Q hw hu hp hn h3).mp hx))

theorem split [IsCyclotomicExtension {3} ℚ K] [Algebra K ℂ]
    (hw : IsPrimitiveRoot w 3) {t : ℂ} (ht : t^3 = includeC (beta w)) (hb : Prime (beta w))
    (P : Ideal (𝓞 K)) [P.IsMaximal] (hp : P ≠ ⊥) (hn : beta w ∉ P) :
    (∀ Q : Ideal (𝓞 (ray (K:=K) t)), Q.IsPrime → Q.LiesOver P →
         Q.ramificationIdx (𝓞 K) = 1 ∧ Q.inertiaDeg (𝓞 K) = 1) ↔
       (3 : 𝓞 K) ∉ P ∧ (Ideal.Quotient.mk P (beta w)) ^ ((Ideal.absNorm P - 1)/3) = 1 := by
  let L := ray (K:=K) t
  have : FiniteDimensional K L := (galois hw ht hb).1
  have : IsGalois K L := (galois hw ht hb).2
  have : NumberField L := NumberField.of_module_finite K L
  let b : PowerBasis K L := adjoin.powerBasis (integral ht)
  have he : b.gen^3 = algebraMap (𝓞 K) L (beta w) := gen_cube ht
  have hi : IsIntegral (𝓞 K) b.gen := by
    apply IsIntegral.of_pow (n := 3) (by decide)
    rw [he]
    exact isIntegral_algebraMap
  obtain ⟨u, hu⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 L)).mp hi
  refine split_aux hw u b hu.symm ?_ P hp hn
  apply RingOfIntegers.coe_injective
  rw [map_pow, hu]
  exact he

end
end MO126.Split

namespace MO126.RayCond
open NumberField
variable {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
    {w : 𝓞 K} {χ : MulChar (ZMod 19) (𝓞 K)} {ev : 𝓞 K →+* ZMod 19}

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
private lemma reduce_one {P : Ideal (𝓞 K)} (h3 : (3 : 𝓞 K) ∉ P)
    {z : 𝓞 K} (hz : z^3 = 1) : Ideal.Quotient.mk P z = 1 ↔ z = 1 := by
  refine ⟨fun h => ?_, fun h => by rw [h, map_one]⟩
  by_contra hn
  have he : z^2 + z + 1 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    linear_combination hz
  apply h3
  have hq := congrArg (Ideal.Quotient.mk P) he
  rw [map_add, map_add, map_pow, h, map_one, map_zero] at hq
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_ofNat]
  linear_combination hq

theorem condition (hw : IsPrimitiveRoot w 3) (hc : ChiOK w χ) (he : EvalOK w ev)
    (hj : jacobiSum χ χ = -beta w) (hb' : Prime (-5-3*w))
    (hl : χ (ev (w-1)) ≠ 1)
    (hprincipal : ∀ {I : Ideal (𝓞 K)} {a : 𝓞 K}, I = Ideal.span {a} →
     ((∃ x, I = Ideal.span {x} ∧ x-1 ∈ bIdeal w) ↔ χ (ev a) = 1))
    (P : Ideal (𝓞 K)) [P.IsMaximal] (hp : P ≠ ⊥) (hn : beta w ∉ P) :
    ((3 : 𝓞 K) ∉ P ∧ (Ideal.Quotient.mk P (beta w)) ^ ((Ideal.absNorm P - 1)/3) = 1) ↔
       ∃ x, P = Ideal.span {x} ∧ x-1 ∈ bIdeal w := by
  have hrel : w^2 + w + 1 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (hw.ne_one (by decide)))
    linear_combination hw.pow_eq_one
  have hP : P.IsPrime := inferInstance
  have span_eq {a : 𝓞 K} (ha : Prime a) (hm : a ∈ P) : P = Ideal.span {a} :=
    (ha.isMaximal_span_singleton.eq_of_le hP.ne_top
      ((Ideal.span_singleton_le_iff_mem _).mpr hm)).symm
  by_cases h3 : (3 : 𝓞 K) ∈ P
  · have hlam : Prime (w-1) :=
      (hw.map_of_injective RingOfIntegers.coe_injective).zeta_sub_one_prime'
    have hm : w-1 ∈ P := by
      apply hP.mem_of_pow_mem 2
      rw [show (w-1)^2 = -w * 3 by linear_combination hrel]
      exact P.mul_mem_left _ h3
    rw [hprincipal (span_eq hlam hm)]
    exact iff_of_false (fun h => h.1 h3) hl
  rw [and_iff_right h3]
  by_cases h19 : (19 : 𝓞 K) ∈ P
  · have hprod : beta w * (-5-3*w) = 19 := by
      unfold beta
      linear_combination -9 * hrel
    have hm := (hP.mem_or_mem (hprod.symm ▸ h19 : beta w * (-5-3*w) ∈ P)).resolve_left hn
    have hs := span_eq hb' hm
    rw [hprincipal hs]
    refine iff_of_true ?_ ?_
    · have hN := Prim.norm_formula hw hs (-5) (-3) (by push_cast; ring)
      norm_num at hN
      have hβ : Ideal.Quotient.mk P (beta w) = -7 := by
        rw [show beta w = -7 - (-5-3*w) by unfold beta; ring, map_sub,
          Ideal.Quotient.eq_zero_iff_mem.mpr hm, sub_zero, map_neg, map_ofNat]
      rw [show Ideal.absNorm P = 19 by omega, hβ]
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_ofNat] at h19
      change (-7 : 𝓞 K ⧸ P)^6 = 1
      linear_combination 6192 * h19
    · have hu : IsUnit (-4 : ZMod 19) := ⟨⟨-4, -5, by decide, by decide⟩, rfl⟩
      rw [map_sub, map_neg, map_mul, map_ofNat, map_ofNat, he.1,
        show (-5-3*7 : ZMod 19) = (-4)^3 by decide, map_pow,
        ← MulChar.pow_apply' χ (by decide : 3 ≠ 0), hc.2.1, MulChar.one_apply hu]
  let _ := Fintype.ofFinite (𝓞 K ⧸ P)
  obtain ⟨ξ, hξ, hξ3, hspec, ha⟩ := Residue.exists_cubic hw P hp h3
  have hr := (Recip.recip hc he hj P h3 h19 ξ hξ hξ3 hspec).2
  have hcard : Ideal.absNorm P = Fintype.card (𝓞 K ⧸ P) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  rw [hprincipal ha.1, ← hr, hcard, ← hspec]
  apply reduce_one h3
  let _ := Ideal.Quotient.field P
  have hu : IsUnit (Ideal.Quotient.mk P (beta w)) :=
    isUnit_iff_ne_zero.mpr (Ideal.Quotient.eq_zero_iff_mem.not.mpr hn)
  rw [← MulChar.pow_apply' ξ (by decide : 3 ≠ 0), hξ3, MulChar.one_apply hu]

end MO126.RayCond

namespace MO126.Lin
open NumberField Polynomial IntermediateField

section Cubic
variable {F E : Type} [Field F] [Field E] [Algebra F E]

private theorem cubic_minpoly {p : F} {t : E} (hp : ∀ x : F, x ^ 3 ≠ p)
    (ht : t ^ 3 = algebraMap F E p) : minpoly F t = X ^ 3 - C p := by
  exact (minpoly.eq_of_irreducible_of_monic
    (X_pow_sub_C_irreducible_of_prime (by decide : Nat.Prime 3) hp)
    (by simp [ht]) (monic_X_pow_sub_C _ (by decide))).symm

private theorem cubic_indep {p : F} {s : E} (hp : ∀ x : F, x ^ 3 ≠ p)
    (hs : s ^ 3 = algebraMap F E p) (a b c : F)
    (e : algebraMap F E a = algebraMap F E b * s + algebraMap F E c * s ^ 2) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hdeg : (minpoly F s).natDegree = 3 := by
    rw [cubic_minpoly hp hs, natDegree_X_pow_sub_C]
  have li := linearIndependent_pow (K := F) s
  rw [hdeg] at li
  have h := Fintype.linearIndependent_iff.mp li ![a, -b, -c] (by
    simp [Fin.sum_univ_three, Algebra.smul_def, e])
  exact ⟨h 0, neg_eq_zero.mp (h 1), neg_eq_zero.mp (h 2)⟩

-- 在素数次扩张里，非恒等自同态的不动子代数就是基域。
private theorem fixed_mem {σ : E →ₐ[F] E} (hd : Module.finrank F E = 3)
    (hne : σ ≠ AlgHom.id F E) {x : E} (hx : σ x = x) :
    ∃ a : F, algebraMap F E a = x := by
  have hs := Subalgebra.isSimpleOrder_of_finrank_prime F E (by rw [hd]; decide)
  have he : AlgHom.equalizer σ (AlgHom.id F E) = ⊥ :=
    (hs.eq_bot_or_eq_top _).resolve_right (fun h => hne (AlgHom.equalizer_eq_top.mp h))
  have hm : x ∈ AlgHom.equalizer σ (AlgHom.id F E) := hx
  rw [he] at hm
  exact Algebra.mem_bot.mp hm

private theorem shift_no_cube {p q : F} {T ζ : E} (hd : Module.finrank F E = 3)
    (hT : T ^ 3 = algebraMap F E p) (hp : p ≠ 0) (hζ : IsPrimitiveRoot ζ 3)
    (σ : E →ₐ[F] E) (hσ : σ T = ζ * T)
    (hq : ∀ j : ℕ, j < 3 → ∀ x : F, x ^ 3 * p ^ j ≠ q) :
    ∀ y : E, y ^ 3 ≠ algebraMap F E q := by
  intro y hy
  have hT0 : T ≠ 0 := by
    intro h
    apply hp
    apply (algebraMap F E).injective
    rw [← hT, h, map_zero, zero_pow (by decide : 3 ≠ 0)]
  have hy0 : y ≠ 0 := by
    intro h
    apply hq 0 (by decide) 0
    apply (algebraMap F E).injective
    rw [← hy, h, map_mul, map_pow, map_zero, zero_pow (by decide : 3 ≠ 0), zero_mul]
  have hne : σ ≠ AlgHom.id F E := by
    intro h
    apply hζ.ne_one (by decide)
    apply mul_right_cancel₀ hT0
    rw [← hσ, h, AlgHom.id_apply, one_mul]
  have hroot : (σ y / y) ^ 3 = 1 := by
    rw [div_pow, ← map_pow, hy, σ.commutes, ← hy, div_self (pow_ne_zero _ hy0)]
  obtain ⟨j, hj, he⟩ := hζ.eq_pow_of_pow_eq_one hroot
  have hfix : σ (y / T ^ j) = y / T ^ j := by
    rw [map_div₀, map_pow, hσ, mul_pow, ← (eq_div_iff hy0).mp he,
      mul_div_mul_left _ _ (pow_ne_zero j (hζ.ne_zero (by decide)))]
  obtain ⟨x, hx⟩ := fixed_mem hd hne hfix
  apply hq j hj x
  apply (algebraMap F E).injective
  rw [map_mul, map_pow, map_pow, ← hT, ← hy, ← pow_mul, pow_mul',
    ← mul_pow, (eq_div_iff (pow_ne_zero j hT0)).mp hx]

private theorem adjoin_no_cube {p q u : F} {t : E} (hu : IsPrimitiveRoot u 3)
    (ht : t ^ 3 = algebraMap F E p) (hp : ∀ x : F, x ^ 3 ≠ p)
    (hq : ∀ j : ℕ, j < 3 → ∀ x : F, x ^ 3 * p ^ j ≠ q) :
    ∀ y : F⟮t⟯, y ^ 3 ≠ algebraMap F F⟮t⟯ q := by
  have hi : IsIntegral F t := IsIntegral.of_pow (by decide : 0 < 3) (by
    rw [ht]; exact isIntegral_algebraMap)
  have hm := cubic_minpoly hp ht
  have hd : Module.finrank F F⟮t⟯ = 3 := by
    rw [adjoin.finrank hi, hm, natDegree_X_pow_sub_C]
  let pb := adjoin.powerBasis hi
  let ζ := algebraMap F F⟮t⟯ u
  have hζ : IsPrimitiveRoot ζ 3 := hu.map_of_injective (algebraMap F F⟮t⟯).injective
  have hT : pb.gen ^ 3 = algebraMap F F⟮t⟯ p := by
    apply Subtype.ext
    exact ht
  have hz : aeval (ζ * pb.gen) (minpoly F pb.gen) = 0 := by
    have he : minpoly F pb.gen = X ^ 3 - C p := (minpoly_gen F t).trans hm
    rw [he, map_sub, map_pow, aeval_X, aeval_C, mul_pow, hζ.pow_eq_one, one_mul,
      hT, sub_self]
  exact shift_no_cube hd hT (by simpa using (hp 0).symm) hζ
    (pb.lift _ hz) (pb.lift_gen _ hz) hq

end Cubic

variable {K : Type} [Field K] [NumberField K] {w : 𝓞 K}

omit [NumberField K] in
private theorem prime_mul_not_cube {p r : 𝓞 K} (hp : Prime p) (hr : ¬ p ∣ r) (x : K) :
    x ^ 3 ≠ (p : K) * (r : K) := by
  intro hx
  have he : x ^ 3 = algebraMap (𝓞 K) K (p*r) := by rw [map_mul]; exact hx
  have hi : IsIntegral ℤ (x ^ 3) := by rw [he]; exact (p*r).isIntegral_coe
  let z : 𝓞 K := ⟨x, hi.of_pow (by decide : 0 < 3)⟩
  have hz : z ^ 3 = p * r := by
    apply RingOfIntegers.coe_injective
    rw [map_pow]
    exact he
  obtain ⟨d, hd⟩ := hp.dvd_of_dvd_pow (show p ∣ z ^ 3 by rw [hz]; exact dvd_mul_right _ _)
  apply hr
  refine ⟨p * d ^ 3, mul_left_cancel₀ hp.ne_zero ?_⟩
  rw [← hz, hd]
  ring

variable [IsCyclotomicExtension {3} ℚ K]

private theorem conjugate_data (hw : IsPrimitiveRoot w 3) (hb : Prime (beta w)) :
    Prime (-5-3*w) ∧ ¬ (-5-3*w) ∣ beta w := by
  have hw2 : w ^ 2 + w + 1 = 0 := by simpa using hw.isRoot_cyclotomic (by decide)
  have hu := hw.map_of_injective RingOfIntegers.coe_injective
  have hv := hu.pow_of_coprime 2 (by decide)
  have irr := cyclotomic.irreducible_rat (by decide : 0 < 3)
  have hm : minpoly ℚ (hu.powerBasis ℚ).gen = minpoly ℚ (hv.powerBasis ℚ).gen := by
    rw [IsPrimitiveRoot.powerBasis_gen, IsPrimitiveRoot.powerBasis_gen]
    exact (hu.minpoly_eq_cyclotomic_of_irreducible irr).symm.trans
      (hv.minpoly_eq_cyclotomic_of_irreducible irr)
  let τ := (hu.powerBasis ℚ).equivOfMinpoly (hv.powerBasis ℚ) hm
  let ρ := RingOfIntegers.mapRingEquiv τ.toRingEquiv
  have hρ : ρ w = w ^ 2 := by
    apply RingOfIntegers.coe_injective
    rw [map_pow]
    change τ (w : K) = (w : K) ^ 2
    simpa only [IsPrimitiveRoot.powerBasis_gen] using
      (hu.powerBasis ℚ).equivOfMinpoly_gen (hv.powerBasis ℚ) hm
  have hβ : ρ (beta w) = -5-3*w := by
    simp only [beta, map_sub, map_mul, map_ofNat, hρ]
    linear_combination 3 * hw2
  have hp : Prime (-5-3*w) := hβ ▸ (MulEquiv.prime_iff ρ).mpr hb
  refine ⟨hp, fun hd => hp.not_dvd_one ?_⟩
  have bez : (1 : 𝓞 K) = (-5-3*w) * (3*beta w+8) + 8*beta w := by
    unfold beta
    linear_combination 27 * hw2
  rw [bez]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right hd _)

theorem independence [Algebra K ℂ] (hw : IsPrimitiveRoot w 3) (hb : Prime (beta w)) {t s : ℂ}
    (ht : t^3 = includeC (beta w)) (hs : s^3 = includeC (-5-3*w)) :
    ∀ a b c : IntermediateField.adjoin K ({t} : Set ℂ), (a:ℂ) = (b:ℂ)*s + (c:ℂ)*s^2 →
      a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨hp, hn⟩ := conjugate_data hw hb
  have hβ : ∀ x : K, x ^ 3 ≠ (beta w : K) := by
    intro x
    simpa using prime_mul_not_cube hb hb.not_dvd_one x
  have hq : ∀ j : ℕ, j < 3 → ∀ x : K, x ^ 3 * (beta w : K) ^ j ≠ ((-5-3*w : 𝓞 K) : K) := by
    intro j hj x hx
    apply prime_mul_not_cube hp (r := beta w ^ (3-j))
      (fun h => hn (hp.dvd_of_dvd_pow h)) (x * (beta w : K))
    have hpow : ((beta w ^ (3-j) : 𝓞 K) : K) = (beta w : K) ^ (3-j) :=
      map_pow (algebraMap (𝓞 K) K) _ _
    rw [mul_pow, hpow, ← hx, mul_assoc, ← pow_add, Nat.add_sub_of_le hj.le]
  have hnq := adjoin_no_cube (t := t) (hw.map_of_injective RingOfIntegers.coe_injective)
    ht hβ hq
  exact cubic_indep (s := s) hnq hs

end MO126.Lin

namespace MO126.Pull

open OMA.S_mo_126849 UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open Matrix.GeneralLinearGroup (upperRightHom)
open scoped MatrixGroups

noncomputable def tr (t : ℝ) (z : ℍ) : ℍ :=
  ⟨(z : ℂ) + (t : ℂ), by simpa using z.im_pos⟩

private theorem tr_eq_smul (t : ℝ) (z : ℍ) : tr t z = upperRightHom t • z := by
  apply UpperHalfPlane.ext
  simp [tr, coe_mk, UpperHalfPlane.coe_smul, σ, num, denom]

-- 写出 T γ = δ T，其中 T 是平移 k/19 的矩阵。
private theorem conjugate {N M : ℕ} (k : ℕ) (hm : N * 19^2 ∣ M)
    (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma M) :
    ∃ δ ∈ Gamma1 N, upperRightHom ((k : ℝ) / 19) * mapGL ℝ γ =
      mapGL ℝ δ * upperRightHom ((k : ℝ) / 19) := by
  obtain ⟨h₀₀, -, h₁₀, h₁₁⟩ := Gamma_mem.mp hγ
  have hdvd : (N : ℤ) * 19^2 ∣ (M : ℤ) := by exact_mod_cast hm
  have lift (x : ℤ) (hx : (x : ZMod M) = 0) : (N : ℤ) * 19^2 ∣ x :=
    hdvd.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd x M).mp hx)
  obtain ⟨a, ha⟩ := lift (γ 0 0 - 1) (by simp [h₀₀])
  obtain ⟨c, hc⟩ := lift (γ 1 0) h₁₀
  obtain ⟨d, hd⟩ := lift (γ 1 1 - 1) (by simp [h₁₁])
  rw [sub_eq_iff_eq_add] at ha hd
  let B : Matrix (Fin 2) (Fin 2) ℤ :=
    !![1 + (N : ℤ) * (19^2*a + 19*k*c), γ 0 1 + (N : ℤ)*k*(19*(d-a)-k*c);
       (N : ℤ)*19^2*c, 1 + (N : ℤ) * (19^2*d - 19*k*c)]
  have hB : B.det = 1 := by
    calc
      B.det = γ.val.det := by
        rw [Matrix.det_fin_two γ.val, ha, hc, hd]
        simp only [B, Matrix.det_fin_two_of]
        ring
      _ = 1 := γ.property
  let δ : SL(2, ℤ) := ⟨B, hB⟩
  refine ⟨δ, (Gamma1_mem N δ).mpr (by simp [δ, B]), ?_⟩
  apply Units.ext
  have hδ (i j : Fin 2) : δ i j = B i j := rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hδ, B, ha, hc, hd] <;> ring

variable {N : ℕ} [NeZero N] {Λ : PeriodPair} {F : ℍ → ℂ}
  {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2}

omit [NeZero N] in
theorem periods (h : IsMorphism N Λ F f) (k : ℕ) {M : ℕ} (hm : N * 19^2 ∣ M) :
    ∀ γ ∈ Gamma M, ∀ z : ℍ,
      F (tr ((k : ℝ) / 19) (γ • z)) - F (tr ((k : ℝ) / 19) z) ∈ Λ.lattice := by
  intro γ hγ z
  obtain ⟨δ, hδ, heq⟩ := conjugate k hm γ hγ
  rw [tr_eq_smul, tr_eq_smul, MulAction.compHom_smul_def, ← mul_smul, heq, mul_smul]
  exact h.periods δ hδ _

omit [NeZero N] in
theorem deriv (h : IsMorphism N Λ F f) (t : ℝ) (z : ℍ) :
    HasDerivAt (fun w : ℂ => F (tr t (ofComplex w)))
      (2 * Real.pi * Complex.I * f (tr t z)) (z : ℂ) := by
  have hd := HasDerivAt.comp_add_const (z : ℂ) (t : ℂ) (h.deriv (tr t z))
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
  rw [ofComplex_apply_of_im_pos hw, ofComplex_apply_of_im_pos (show 0 < (w + (t : ℂ)).im by
    simpa using (show 0 < w.im from hw))]
  rfl

theorem bound (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) :
    ∃ C : ℝ, ∀ (t : ℝ) (z : ℍ), ‖2 * Real.pi * Complex.I * f (tr t z)‖ ≤ C / z.im := by
  obtain ⟨C, hC⟩ := CuspFormClass.exists_bound f
  refine ⟨‖2 * Real.pi * Complex.I‖ * C, fun t z => ?_⟩
  rw [norm_mul, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa [tr, Real.rpow_one] using hC (tr t z)

theorem series (g : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) (z : ℍ) :
    HasSum (fun n : ℕ => (qExpansion 1 g).coeff n *
      (Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)))^n) (g z) := by
  have hp : (1 : ℝ) ∈ (Gamma1 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [strictPeriods_Gamma1]
    exact AddSubgroup.mem_zmultiples _
  simpa only [Function.Periodic.qParam, Complex.ofReal_one, div_one] using
    ModularForm.hasSum_qExpansion g one_pos hp z

end MO126.Pull

namespace MO126.Shift

open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup OMA.S_mo_126849

variable {K : Type} [Field K] [Algebra K ℂ] {Ω : ℂ} {N : ℕ} [NeZero N] {Λ : PeriodPair} {F : ℍ → ℂ}
  {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2}

noncomputable def fourier (u : ZMod 19 → ℂ) (n : ℕ) : ℂ :=
  ∑ k : ZMod 19, u k * Complex.exp (2*Real.pi*Complex.I*((k.val:ℂ)/19)*(n:ℂ))

theorem good (h : IsMorphism N Λ F f) {r : ℂ}
    (hl : ∀ z ∈ Λ.lattice, ∃ a : K, r * z = Ω * algebraMap K ℂ a)
    {u : ZMod 19 → ℂ} (hu : ∀ k, ∃ b : K, u k = algebraMap K ℂ b) :
    Good K Ω (fun n => r * fourier u n * (qExpansion 1 f).coeff n) := by
  let t (k : ZMod 19) : ℝ := k.val / 19
  let a (k : ZMod 19) := r * u k
  let p := 2 * Real.pi * Complex.I
  obtain ⟨C, hC⟩ := Pull.bound f
  refine ⟨N * 19^2, inferInstance, fun z => ∑ k, a k * F (Pull.tr (t k) z),
    fun z => ∑ k, a k * (p * f (Pull.tr (t k) z)), ∑ k, ‖a k‖ * C, ?_, ?_, ?_, ?_⟩
  · intro z
    exact HasDerivAt.fun_sum fun k _ => (Pull.deriv h (t k) z).const_mul (a k)
  · intro z
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hC (t k) z) (norm_nonneg _)
  · intro z
    let q (w : ℍ) := Complex.exp (p * (w : ℂ))
    have hs (k : ZMod 19) (_ : k ∈ (Finset.univ : Finset (ZMod 19))) :
        HasSum (fun n => a k * (p * ((qExpansion 1 f).coeff n * q (Pull.tr (t k) z) ^ n)))
          (a k * (p * f (Pull.tr (t k) z))) :=
      ((Pull.series f (Pull.tr (t k) z)).mul_left p).mul_left (a k)
    refine (hasSum_sum hs).congr_fun fun n => ?_
    simp only [fourier, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hq : q (Pull.tr (t k) z) ^ n =
        Complex.exp (p * ((k.val : ℂ) / 19) * (n : ℂ)) * q z ^ n := by
      simp only [q, Pull.tr, t, Complex.ofReal_div, Complex.ofReal_natCast,
        Complex.ofReal_ofNat]
      rw [mul_add, Complex.exp_add, mul_pow, mul_comm, ← Complex.exp_nat_mul, mul_comm (n : ℂ)]
    rw [hq]
    dsimp only [a, p, q]
    ring
  · intro γ hγ z
    choose b hb using hu
    have hp (k : ZMod 19) := hl _ (Pull.periods h k.val (dvd_refl _) γ hγ z)
    choose c hc using hp
    refine ⟨∑ k, b k * c k, ?_⟩
    rw [← Finset.sum_sub_distrib, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_sub, show a k = u k * r from mul_comm _ _, mul_assoc, hc k, hb k, map_mul]
    ring

noncomputable def sieve (k : ZMod 19) : ℂ := if k = 0 then 18 else -1

theorem sieve_fourier (n : ℕ) : fourier sieve n = if 19 ∣ n then 0 else 19 := by
  let ζ := Complex.exp (2 * Real.pi * Complex.I / 19)
  have hζ : IsPrimitiveRoot ζ 19 := Complex.isPrimitiveRoot_exp 19 (by decide)
  -- 筛子等于 19 倍的零点指示函数减去常数 1。
  have hs : fourier sieve n = 19 - ∑ j ∈ Finset.range 19, (ζ ^ n) ^ j := by
    calc
      _ = ∑ k : ZMod 19, ((if k = 0 then (19 : ℂ) else 0) - (ζ ^ n) ^ k.val) := by
        unfold fourier
        refine Finset.sum_congr rfl fun k _ => ?_
        have he : Complex.exp (2*Real.pi*Complex.I*((k.val:ℂ)/19)*(n:ℂ)) = (ζ ^ n) ^ k.val := by
          dsimp only [ζ]
          rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
          congr 1
          ring
        rw [he]
        by_cases hk : k = 0
        · subst k
          norm_num [sieve]
        · simp [sieve, hk]
      _ = _ := by
        have hg : (∑ k : ZMod 19, (ζ ^ n) ^ k.val) = ∑ j ∈ Finset.range 19, (ζ ^ n) ^ j :=
          Fin.sum_univ_eq_sum_range (fun j => (ζ ^ n) ^ j) 19
        rw [Finset.sum_sub_distrib, hg]
        simp
  rw [hs]
  by_cases hn : 19 ∣ n
  · rw [if_pos hn, (hζ.pow_eq_one_iff_dvd n).mpr hn]
    norm_num
  · have hc : n.Coprime 19 := ((by decide : Nat.Prime 19).coprime_iff_not_dvd.mpr hn).symm
    rw [if_neg hn, (hζ.pow_of_coprime n hc).geom_sum_eq_zero (by decide), sub_zero]

end MO126.Shift

namespace MO126.EvalGauss
open NumberField

local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

private theorem fourier_char {η : MulChar (ZMod 19) ℂ} (hη : η ≠ 1) (n : ℕ) :
    Shift.fourier η n = gaussSum η ZMod.stdAddChar * η⁻¹ n := by
  calc
    _ = gaussSum η (ZMod.stdAddChar.mulShift n) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have he := ZMod.stdAddChar_coe (N := 19) (k.val : ℤ)
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val, Nat.cast_ofNat] at he
      rw [AddChar.mulShift_spec', he, ← Complex.exp_nat_mul]
      congr 2
      ring
    _ = _ := by
      by_cases hn : (n : ZMod 19) = 0
      · rw [hn, AddChar.mulShift_zero, gaussSum_one_right hη, MulChar.map_zero, mul_zero]
      · rw [mul_comm (gaussSum η ZMod.stdAddChar)]
        exact gaussSum_mulShift_eq η ZMod.stdAddChar (Units.mk0 _ hn)

variable {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
  {w : 𝓞 K} {χ : MulChar (ZMod 19) (𝓞 K)}

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
theorem gauss [Algebra K ℂ] (hc : ChiOK w χ) (hj : jacobiSum χ χ = -beta w) :
    ∃ τ υ : ℂ, τ^3 = -(19:ℂ) * includeC (beta w) ∧ τ*υ = 19 ∧
      (∀ n : ℕ, Shift.fourier (fun k => includeC (χ k)) n = τ * (includeC (χ n))^2) ∧
      (∀ n : ℕ, Shift.fourier (fun k => (includeC (χ k))^2) n = υ * includeC (χ n)) := by
  let ι := (algebraMap K ℂ).comp (algebraMap (𝓞 K) K)
  have hi : Function.Injective ι := (algebraMap K ℂ).injective.comp RingOfIntegers.coe_injective
  let η := χ.ringHomComp ι
  have hη : η ≠ 1 := (MulChar.ringHomComp_ne_one_iff hi).mpr hc.1
  have h3 : η^3 = 1 := by
    rw [show η = χ.ringHomComp ι from rfl, MulChar.ringHomComp_pow, hc.2.1, MulChar.ringHomComp_one]
  have hinv : η⁻¹ = η^2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ']; exact h3)
  have hne : η⁻¹ ≠ 1 := inv_ne_one.mpr hη
  have hsq : η * η ≠ 1 := by rw [← pow_two, ← hinv]; exact hne
  have hJ : jacobiSum η η = -includeC (beta w) := by
    rw [show η = χ.ringHomComp ι from rfl, jacobiSum_ringHomComp, hj, map_neg]
    rfl
  have hp := gaussSum_mul_gaussSum_pow_orderOf_sub_one hη (ZMod.isPrimitive_stdAddChar 19)
  rw [orderOf_eq_prime h3 hη, show (3 : ℕ) - 1 = 2 from rfl, ← hinv,
    MulChar.val_neg_one_eq_one_of_odd_order (by decide) h3, one_mul, ZMod.card, Nat.cast_ofNat] at hp
  refine ⟨gaussSum η ZMod.stdAddChar, gaussSum η⁻¹ ZMod.stdAddChar, ?_, hp, ?_, ?_⟩
  · rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ', pow_two,
      ← jacobiSum_mul_nontrivial hsq, ← pow_two η, ← hinv, ← mul_assoc, hp, hJ, mul_neg, neg_mul]
  · intro n
    have h := fourier_char hη n
    rw [hinv, MulChar.pow_apply' η two_ne_zero] at h
    exact h
  · intro n
    have h := fourier_char hne n
    rw [inv_inv] at h
    have he : (fun k => (includeC (χ k))^2) = ⇑(η⁻¹) := by
      funext k
      rw [hinv, MulChar.pow_apply' η two_ne_zero]
      rfl
    rw [he]
    exact h

end MO126.EvalGauss

namespace MO126.Bound

open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm

-- 矩形的两条竖边因周期性抵消，故水平积分只取决于周期。
private theorem period_integral {h : ℝ} (f : ℂ → ℂ)
    (hp : Function.Periodic f (h : ℂ))
    (hd : ∀ w : ℂ, 0 < w.im → DifferentiableAt ℂ f w)
    (x y : ℝ) (hy : 1 ≤ y) :
    (∫ t : ℝ in x..x + h, f (t + y * Complex.I)) =
      ∫ t : ℝ in 0..h, f (t + Complex.I) := by
  have hp' : Function.Periodic (fun t : ℝ => f (t + y * Complex.I)) h := by
    intro t
    simp only [Complex.ofReal_add, add_right_comm (t : ℂ) (h : ℂ), hp _]
  rw [hp'.intervalIntegral_add_eq x 0, zero_add]
  have hv (t : ℝ) : f (h + t * Complex.I) = f (t * Complex.I) := by
    rw [add_comm, hp _]
  have hr := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    ⟨0, 1⟩ ⟨h, y⟩ (by
      intro w hw
      have hw' : w.im ∈ Set.uIcc 1 y := hw.2
      rw [Set.uIcc_of_le hy] at hw'
      exact (hd w (zero_lt_one.trans_le hw'.1)).differentiableWithinAt)
  dsimp only at hr
  simp only [Complex.ofReal_zero, zero_add, Complex.ofReal_one, one_mul, hv,
    add_sub_cancel_right, sub_eq_zero] at hr
  exact hr.symm

-- 高度至少为 1 时，在一个周期内用导数界估计相对起点的变化。
private theorem bound_from_period {h C : ℝ} (hh : 0 < h) (hC : 0 ≤ C)
    (f : ℂ → ℂ) (hp : Function.Periodic f (h : ℂ))
    (hd : ∀ w : ℂ, 0 < w.im → DifferentiableAt ℂ f w)
    (hb : ∀ w : ℂ, 1 ≤ w.im → ‖deriv f w‖ ≤ C) :
    ∃ B : ℝ, ∀ z : ℂ, 1 ≤ z.im → ‖f z‖ ≤ B := by
  refine ⟨(C * h * h + ‖∫ t : ℝ in 0..h, f (t + Complex.I)‖) / h, ?_⟩
  intro z hz
  let p (t : ℝ) : ℂ := t + z.im * Complex.I
  have hm (t : ℝ) : 1 ≤ (p t).im := by simpa [p] using hz
  have hd' : ∀ w ∈ {w : ℂ | 1 ≤ w.im}, DifferentiableAt ℂ f w :=
    fun w hw => hd w (zero_lt_one.trans_le hw)
  have hc : Continuous (fun t => f (p t)) :=
    (show ContinuousOn f {w : ℂ | 1 ≤ w.im} from
      fun w hw => (hd' w hw).continuousAt.continuousWithinAt).comp_continuous
        (show Continuous p by unfold p; fun_prop) hm
  have hest : ‖∫ t : ℝ in z.re..z.re + h, f z - f (p t)‖ ≤ C * h * |z.re + h - z.re| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [Set.uIoc_of_le (le_add_of_nonneg_right hh.le)] at ht
    rw [norm_sub_rev]
    refine ((convex_halfSpace_im_ge 1).norm_image_sub_le_of_norm_deriv_le
      hd' hb hz (hm t)).trans ?_
    have he : p t - z = ((t - z.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [p]
    rw [he, Complex.norm_of_nonneg (sub_nonneg.mpr ht.1.le)]
    exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr ht.2) hC
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const, add_sub_cancel_left, abs_of_pos hh] at hest
  unfold p at hest
  rw [period_integral f hp hd _ _ hz] at hest
  have hnorm := (norm_sub_norm_le _ _).trans hest
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh] at hnorm
  exact (le_div_iff₀' hh).mpr (sub_le_iff_le_add.mp hnorm)

private theorem translate_deriv (F : ℍ → ℂ)
    (hd : ∀ z : ℍ, DifferentiableAt ℂ (F ∘ ofComplex) (z : ℂ))
    (γ : SL(2, ℤ)) (z : ℍ) :
    HasDerivAt (fun w : ℂ => F (γ • ofComplex w))
      (deriv (F ∘ ofComplex) ↑(γ • z) * (1 / denom γ z ^ 2)) (z : ℂ) := by
  have hdet : (mapGL ℝ γ).val.det = 1 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]; simp
  have hs := (hasStrictDerivAt_smul (g := mapGL ℝ γ) (by rw [hdet]; exact one_pos) z).hasDerivAt
  have ht := (hd (mapGL ℝ γ • ofComplex (z : ℂ))).hasDerivAt.comp (z : ℂ) hs
  simp only [Function.comp_def, ofComplex_apply, hdet, Complex.ofReal_one] at ht
  exact ht

private theorem slash_invariant {M : ℕ} (F : ℍ → ℂ)
    (hinv : ∀ γ ∈ Gamma M, ∀ z : ℍ, F (γ • z) = F z) :
    ∀ g ∈ (Gamma M).map (mapGL ℝ), F ∣[(0 : ℤ)] g = F := by
  rintro _ ⟨γ, hγ, rfl⟩
  change F ∣[(0 : ℤ)] γ = F
  funext z
  rw [ModularForm.SL_slash_apply, hinv γ hγ, neg_zero, zpow_zero, mul_one]

private theorem translate_bounded {M : ℕ} [NeZero M] (F : ℍ → ℂ)
    (hinv : ∀ γ ∈ Gamma M, ∀ z : ℍ, F (γ • z) = F z)
    (hd : ∀ z : ℍ, DifferentiableAt ℂ (F ∘ ofComplex) (z : ℂ))
    {C : ℝ} (hb : ∀ z : ℍ, ‖deriv (F ∘ ofComplex) (z : ℂ)‖ ≤ C / z.im)
    (γ : SL(2, ℤ)) : IsBoundedAtImInfty (fun z : ℍ => F (γ • z)) := by
  let G (z : ℍ) := F (γ • z)
  have hi : ∀ δ ∈ Gamma M, ∀ z : ℍ, G (δ • z) = G z := by
    intro δ hδ z
    simpa only [mul_smul, inv_smul_smul] using
      hinv _ ((Gamma_normal M).conj_mem δ hδ γ) (γ • z)
  let g : SlashInvariantForm (Gamma M) 0 := ⟨G, slash_invariant G hi⟩
  have hp : Function.Periodic (G ∘ ofComplex) ((M : ℝ) : ℂ) :=
    SlashInvariantFormClass.periodic_comp_ofComplex g (h := (M : ℝ))
      (by rw [strictPeriods_Gamma]; exact AddSubgroup.mem_zmultiples _)
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hb UpperHalfPlane.I)
  have hb' (z : ℍ) : ‖deriv (G ∘ ofComplex) (z : ℂ)‖ ≤ C / z.im := by
    change ‖deriv (fun w : ℂ => F (γ • ofComplex w)) (z : ℂ)‖ ≤ _
    rw [(translate_deriv F hd γ z).deriv, norm_mul, norm_div, norm_one, norm_pow, mul_one_div]
    refine (div_le_div_of_nonneg_right (hb (γ • z)) (sq_nonneg _)).trans ?_
    rw [ModularGroup.im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq, div_div_eq_mul_div,
      div_right_comm, mul_div_cancel_right₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr
        (denom_ne_zero γ z)))]
  have hM : 0 < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  obtain ⟨B, hB⟩ := bound_from_period hM hC (G ∘ ofComplex) hp
    (fun w hw => (translate_deriv F hd γ ⟨w, hw⟩).differentiableAt)
    (fun w hw => (hb' ⟨w, zero_lt_one.trans_le hw⟩).trans (div_le_self hC hw))
  refine isBoundedAtImInfty_iff.mpr ⟨B, 1, fun z hz => ?_⟩
  simpa only [Function.comp_apply, ofComplex_apply, G] using hB z hz

theorem invar_const {M : ℕ} [NeZero M] (F : ℍ → ℂ)
    (hinv : ∀ γ ∈ Gamma M, ∀ z : ℍ, F (γ • z) = F z)
    (hd : ∀ z : ℍ, DifferentiableAt ℂ (fun w : ℂ => F (ofComplex w)) (z : ℂ))
    (hb : ∃ C : ℝ, ∀ z : ℍ, ‖deriv (fun w : ℂ => F (ofComplex w)) (z : ℂ)‖ ≤ C / z.im) :
    ∀ z z' : ℍ, F z = F z' := by
  obtain ⟨C, hC⟩ := hb
  let f : ModularForm (Gamma M) 0 := {
    toFun := F
    slash_action_eq' := slash_invariant F hinv
    holo' := fun z => mdifferentiableAt_iff.mpr (hd z)
    bdd_at_cusps' := by
      intro c hc
      rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
      rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
      intro γ _
      simp only [ModularForm.SL_slash_def, neg_zero, zpow_zero, mul_one]
      exact translate_bounded F hinv hd hC γ }
  obtain ⟨c, hc⟩ := ModularForm.eq_const_of_weight_zero f
  intro z z'
  exact (congrFun hc z).trans (congrFun hc z').symm

end MO126.Bound

namespace MO126.Compare
open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups

variable {K : Type} [Field K] [Algebra K ℂ] {Ω : ℂ}

private theorem gamma_le {M N : ℕ} (d : M ∣ N) : Gamma N ≤ Gamma M := by
  intro γ hγ
  obtain ⟨h₀, h₁, h₂, h₃⟩ := Gamma_mem.mp hγ
  let f := ZMod.castHom d (ZMod M)
  exact Gamma_mem.mpr ⟨by simpa only [map_intCast, map_one] using congrArg f h₀,
    by simpa only [map_intCast, map_zero] using congrArg f h₁,
    by simpa only [map_intCast, map_zero] using congrArg f h₂,
    by simpa only [map_intCast, map_one] using congrArg f h₃⟩

theorem smul {a : ℕ → ℂ} (ha : Good K Ω a) (t : K) :
    Good K Ω (fun n => algebraMap K ℂ t * a n) := by
  obtain ⟨M, hM, F, g, C, hd, hb, hs, hp⟩ := ha
  let r := algebraMap K ℂ t
  refine ⟨M, hM, fun z => r * F z, fun z => r * g z, ‖r‖ * C,
    fun z => (hd z).const_mul r, ?_, ?_, ?_⟩
  · intro z
    rw [norm_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hb z) (norm_nonneg _)
  · intro z
    refine ((hs z).mul_left r).congr_fun fun n => ?_
    dsimp [r]
    ring
  · intro γ hγ z
    obtain ⟨x, hx⟩ := hp γ hγ z
    refine ⟨t * x, ?_⟩
    rw [← mul_sub, hx, map_mul]
    unfold r
    ring

theorem sub {a b : ℕ → ℂ} (ha : Good K Ω a) (hb : Good K Ω b) :
    Good K Ω (fun n => a n - b n) := by
  obtain ⟨M, hM, F, g, C, hd, hC, hs, hp⟩ := ha
  obtain ⟨N, hN, G, k, B, hd', hB, hs', hp'⟩ := hb
  refine ⟨M * N, inferInstance, fun z => F z - G z, fun z => g z - k z, C + B,
    fun z => (hd z).sub (hd' z), ?_, ?_, ?_⟩
  · intro z
    rw [add_div]
    exact (norm_sub_le _ _).trans (add_le_add (hC z) (hB z))
  · intro z
    refine ((hs z).sub (hs' z)).congr_fun fun n => ?_
    simp only [mul_sub, sub_mul]
  · intro γ hγ z
    obtain ⟨x, hx⟩ := hp γ (gamma_le (dvd_mul_right M N) hγ) z
    obtain ⟨y, hy⟩ := hp' γ (gamma_le (dvd_mul_left N M) hγ) z
    refine ⟨x - y, ?_⟩
    rw [map_sub, mul_sub, ← hx, ← hy]
    ring

-- 在公共子群上不变会迫使原函数为常数，故导数的 q 展开一次项为零。
private theorem not_invariant {M : ℕ} [NeZero M] {F g : ℍ → ℂ} {C : ℝ} {a : ℕ → ℂ}
    (hd : ∀ z : ℍ, HasDerivAt (fun w : ℂ => F (ofComplex w)) (g z) (z : ℂ))
    (hb : ∀ z : ℍ, ‖g z‖ ≤ C / z.im)
    (hs : ∀ z : ℍ, HasSum (fun n : ℕ => 2 * Real.pi * Complex.I * a n *
      Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) ^ n) (g z))
    (ha : a 1 ≠ 0) (hi : ∀ γ ∈ Gamma M, ∀ z : ℍ, F (γ • z) = F z) : False := by
  have hF := Bound.invar_const F hi (fun z => (hd z).differentiableAt)
    ⟨C, fun z => by rw [(hd z).deriv]; exact hb z⟩
  have hg (z : ℍ) : g z = 0 := by
    have e : (fun w : ℂ => F (ofComplex w)) = fun _ => F z := funext fun _ => hF _ z
    have d := hd z
    rw [e] at d
    exact d.unique (hasDerivAt_const _ _)
  have e := ModularFormClass.qExpansion_coeff_unique (f := (0 : ModularForm 𝒮ℒ 2))
    (c := fun n => 2 * Real.pi * Complex.I * a n) one_pos one_mem_strictPeriods_SL
    (fun z => by
      simpa only [hg, FunLike.coe_zero, Pi.zero_apply, smul_eq_mul, Function.Periodic.qParam,
        Complex.ofReal_one, div_one] using hs z) 1
  rw [FunLike.coe_zero, qExpansion_zero, map_zero] at e
  exact mul_ne_zero Complex.two_pi_I_ne_zero ha e

theorem independence {a b c : ℕ → ℂ} {u v t : ℂ} (ha : Good K Ω a) (hb : Good K Ω b)
    (hc : Good K Ω c) (hΩ : Ω ≠ 0) (ha1 : a 1 ≠ 0) (hb1 : b 1 ≠ 0) (ht : t ≠ 0)
    (h : ∀ n, c n = t * (u * a n + v * b n))
    (hi : ∀ x y z : K, algebraMap K ℂ x = u * algebraMap K ℂ y + v * algebraMap K ℂ z →
      x = 0 ∧ (u = 0 ∨ y = 0) ∧ (v = 0 ∨ z = 0)) (htk : ∃ r : K, t = algebraMap K ℂ r) :
    u = 0 ∧ v = 0 := by
  obtain ⟨r, rfl⟩ := htk
  have hc' : Good K Ω (fun n => u * a n + v * b n) := by
    simpa only [map_inv₀, h, inv_mul_cancel_left₀ ht] using smul hc r⁻¹
  obtain ⟨Ma, hMa, Fa, ga, Ca, da, ba, sa, pa⟩ := ha
  obtain ⟨Mb, hMb, Fb, gb, Cb, db, bb, sb, pb⟩ := hb
  obtain ⟨Mc, hMc, Fc, gc, _, dc, _, sc, pc⟩ := hc'
  have he (z : ℍ) : gc z = u * ga z + v * gb z := by
    refine (sc z).unique ((((sa z).mul_left u).add ((sb z).mul_left v)).congr_fun ?_)
    intro n
    ring
  let D (w : ℂ) := Fc (ofComplex w) - (u * Fa (ofComplex w) + v * Fb (ofComplex w))
  have hd (z : ℍ) : HasDerivAt D 0 (z : ℂ) := by
    have e := (dc z).sub (((da z).const_mul u).add ((db z).const_mul v))
    rw [he, sub_self] at e
    exact e
  have hdif (w z : ℍ) : Fc w - Fc z = u * (Fa w - Fa z) + v * (Fb w - Fb z) := by
    have e : D w = D z := isOpen_upperHalfPlaneSet.is_const_of_deriv_eq_zero
      (convex_halfSpace_im_gt 0).isPreconnected
      (fun x hx => (hd ⟨x, hx⟩).differentiableAt.differentiableWithinAt)
      (fun {x} hx => (hd ⟨x, hx⟩).deriv) w.im_pos z.im_pos
    simp only [D, ofComplex_apply] at e
    linear_combination e
  have hp : ∀ γ ∈ Gamma (Ma * Mb * Mc), ∀ z : ℍ,
      (u = 0 ∨ Fa (γ • z) = Fa z) ∧ (v = 0 ∨ Fb (γ • z) = Fb z) := by
    intro γ hγ z
    obtain ⟨x, hx⟩ := pc γ (gamma_le (dvd_mul_left Mc (Ma * Mb)) hγ) z
    obtain ⟨y, hy⟩ := pa γ (gamma_le (dvd_mul_of_dvd_left (dvd_mul_right Ma Mb) Mc) hγ) z
    obtain ⟨s, hs⟩ := pb γ (gamma_le (dvd_mul_of_dvd_left (dvd_mul_left Mb Ma) Mc) hγ) z
    have e := hdif (γ • z) z
    rw [hx, hy, hs] at e
    obtain ⟨_, hu, hv⟩ := hi x y s (mul_left_cancel₀ hΩ (by rw [e]; ring))
    exact ⟨hu.imp_right fun hy0 => sub_eq_zero.mp (by rw [hy, hy0, map_zero, mul_zero]),
      hv.imp_right fun hs0 => sub_eq_zero.mp (by rw [hs, hs0, map_zero, mul_zero])⟩
  constructor
  · by_contra hu
    exact not_invariant (M := Ma * Mb * Mc) da ba sa ha1 fun γ hγ z =>
      (hp γ hγ z).1.resolve_left hu
  · by_contra hv
    exact not_invariant (M := Ma * Mb * Mc) db bb sb hb1 fun γ hγ z =>
      (hp γ hγ z).2.resolve_left hv

end MO126.Compare

namespace MO126.Ordinary

open OMA.S_mo_126849 NumberField UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup

theorem trivial {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [IsPrincipalIdealRing (𝓞 K)] :
    IsRayClassField (⊥ : IntermediateField K ℂ) (⊤ : Ideal (𝓞 K)) := by
  let L := (⊥ : IntermediateField K ℂ)
  let _ : NumberField L := NumberField.of_module_finite K L
  refine ⟨inferInstance, inferInstance, ?_⟩
  intro p hp _ _
  constructor
  · exact fun _ => ⟨_, (Ideal.span_singleton_generator p).symm, Submodule.mem_top⟩
  · intro _ P hP hPp
    have h := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p (𝓞 L) Gal(L/K)
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx p P Gal(L/K),
      Ideal.inertiaDegIn_eq_inertiaDeg p P Gal(L/K), IsGalois.card_aut_eq_finrank,
      IntermediateField.finrank_bot] at h
    have hef := Nat.eq_one_of_mul_eq_one_left h
    exact ⟨Nat.eq_one_of_mul_eq_one_right hef, Nat.eq_one_of_mul_eq_one_left hef⟩

theorem extract {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {N : ℕ}
    (ψ : Ideal (𝓞 K) →* ℂ) (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2)
    (c : ℕ → (⊥ : IntermediateField K ℂ)) (hc : ∀ n, (qExpansion 1 f).coeff n = (c n : ℂ))
    (hs : Submodule.span ℂ (Set.range fun (σ : (⊥ : IntermediateField K ℂ) ≃ₐ[K]
        (⊥ : IntermediateField K ℂ)) (n : ℕ) => ((σ (c n) : (⊥ : IntermediateField K ℂ)) : ℂ)) =
      Submodule.span ℂ {g : ℕ → ℂ | ∃ η : Ideal (𝓞 K) →* ℂ, IsRayClassCharacter η ⊤ ∧
        g = thetaCoeff (ψ * η)}) [IsPrincipalIdealRing (𝓞 K)] :
    ∃ u : K, u ≠ 0 ∧ ∀ n, (qExpansion 1 f).coeff n = algebraMap K ℂ u * thetaCoeff ψ n := by
  have hr : Set.range (fun (σ : (⊥ : IntermediateField K ℂ) ≃ₐ[K]
      (⊥ : IntermediateField K ℂ)) (n : ℕ) => (σ (c n) : ℂ)) = {fun n => (c n : ℂ)} := by
    apply Set.range_eq_singleton
    intro σ
    funext n
    obtain ⟨y, hy⟩ := (IntermediateField.botEquiv K ℂ).symm.surjective (c n)
    rw [← hy, IntermediateField.botEquiv_symm, σ.commutes]
  have hη : IsRayClassCharacter (1 : Ideal (𝓞 K) →* ℂ) ⊤ := by
    refine ⟨?_, fun _ _ => rfl⟩
    intro I
    simp [Ideal.isCoprime_iff_sup_eq]
  have hm : thetaCoeff ψ ∈ Submodule.span ℂ {fun n => (c n : ℂ)} := by
    rw [← hr, hs]
    exact Submodule.subset_span ⟨1, hη, by rw [mul_one]⟩
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hm
  have heq (n : ℕ) : a * (c n : ℂ) = thetaCoeff ψ n := congrFun ha n
  have h1 : thetaCoeff ψ 1 = 1 := by
    have hset : {I : Ideal (𝓞 K) | Ideal.absNorm I = 1} = {⊤} :=
      Set.ext fun _ => Ideal.absNorm_eq_one_iff
    rw [thetaCoeff, hset, finsum_mem_singleton, ← Ideal.one_eq_top, map_one]
  have hprod := (heq 1).trans h1
  obtain ⟨u, hu⟩ := IntermediateField.mem_bot.mp (c 1).property
  refine ⟨u, ?_, ?_⟩
  · intro h
    rw [← hu, h, map_zero, mul_zero] at hprod
    exact zero_ne_one hprod
  · intro n
    rw [hc, hu, ← heq n, ← mul_assoc, mul_comm _ a, hprod, one_mul]

end MO126.Ordinary

namespace MO126.Desc
open NumberField OMA.S_mo_126849
variable {K : Type} [Field K] [Algebra K ℂ] {L : IntermediateField K ℂ}

private theorem retract (L : IntermediateField K ℂ) :
    ∃ p : ℂ →ₗ[L] L, (∀ x : L, p x = x) ∧
      ∀ a : ℂ, ∀ x : K, p (a * algebraMap K ℂ x) = p a * algebraMap K L x := by
  obtain ⟨p, hp⟩ := (Algebra.linearMap L ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap L ℂ).injective)
  refine ⟨p, fun x => DFunLike.congr_fun hp x, fun a x => ?_⟩
  rw [mul_comm, mul_comm (p a)]
  exact p.map_smul (algebraMap K L x) a

-- 将共轭轨道中恒等元对应的向量写成 L 系数的线性组合。
theorem descend (c : ℕ → L) (f g h : ℕ → ℂ) (S : Set (ℕ → ℂ))
    (hS : ∀ e ∈ S, e = f ∨ e = g ∨ e = h)
    (hs : Submodule.span ℂ (Set.range fun (σ : L ≃ₐ[K] L) (n : ℕ) => ((σ (c n) : L) : ℂ)) =
        Submodule.span ℂ S)
    (hf : ∀ n, ∃ a : K, f n = algebraMap K ℂ a)
    (hg : ∀ n, ∃ a : K, g n = algebraMap K ℂ a)
    (hh : ∀ n, ∃ a : K, h n = algebraMap K ℂ a) :
    ∃ x y z : L, ∀ n, (c n : ℂ) = x * f n + y * g n + z * h n := by
  have mem : (fun n => (c n : ℂ)) ∈ Submodule.span ℂ S := by
    rw [← hs]
    exact Submodule.subset_span ⟨AlgEquiv.refl, rfl⟩
  have hx (e : ℕ → ℂ) (mem : e ∈ Submodule.span ℂ S) : ∃ a b d : ℂ, ∀ n, e n = a * f n + b * g n + d * h n := by
    induction mem using Submodule.span_induction with
    | mem e he =>
      rcases hS e he with rfl|rfl|rfl
      · exact ⟨1,0,0,by simp⟩
      · exact ⟨0,1,0,by simp⟩
      · exact ⟨0,0,1,by simp⟩
    | zero => exact ⟨0,0,0,by simp⟩
    | add x y _ _ h₁ h₂ =>
      obtain ⟨a,b,d,h₁⟩ := h₁
      obtain ⟨a',b',d',h₂⟩ := h₂
      exact ⟨a+a',b+b',d+d',fun n => by rw [Pi.add_apply,h₁,h₂]; ring⟩
    | smul r x _ ih =>
      obtain ⟨a,b,d,ih⟩ := ih
      exact ⟨r*a,r*b,r*d,fun n => by rw [Pi.smul_apply,smul_eq_mul,ih]; ring⟩
  obtain ⟨a,b,d,hd⟩ := hx _ mem
  obtain ⟨p,hp,hp'⟩ := retract L
  refine ⟨p a,p b,p d, fun n => ?_⟩
  obtain ⟨u, hu⟩ := hf n
  obtain ⟨v, hv⟩ := hg n
  obtain ⟨w, hw⟩ := hh n
  have hpn := congrArg p (hd n)
  rw [hu,hv,hw,hp,map_add,map_add,hp',hp',hp'] at hpn
  rw [hpn, hu, hv, hw]
  rfl

theorem orbit_line (c : ℕ → L) (f g : ℕ → ℂ) (S : Set (ℕ → ℂ))
    (hs : Submodule.span ℂ (Set.range fun (σ : L ≃ₐ[K] L) (n : ℕ) => ((σ (c n) : L) : ℂ)) =
        Submodule.span ℂ S)
    (hf : ∀ n, ∃ a : K, f n = algebraMap K ℂ a)
    (hg : g ∈ S) (hf1 : f 1 = 1) (hg1 : g 1 = 1)
    (x : L) (hc : ∀ n, (c n : ℂ) = x * f n) : f = g := by
  have hle : Submodule.span ℂ S ≤ Submodule.span ℂ {f} := by
    rw [← hs, Submodule.span_le]
    rintro _ ⟨σ,rfl⟩
    apply Submodule.mem_span_singleton.mpr
    refine ⟨(σ x : ℂ), ?_⟩
    ext1 n
    obtain ⟨y,hy⟩ := hf n
    have he : c n = x * algebraMap K L y := Subtype.ext ((hc n).trans (by rw [hy]; rfl))
    change (σ x : ℂ) * f n = (σ (c n) : ℂ)
    rw [he, map_mul, σ.commutes, hy]
    rfl
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (hle (Submodule.subset_span hg))
  have ha1 := congrFun ha 1
  simp only [Pi.smul_apply, smul_eq_mul, hf1, hg1, mul_one] at ha1
  simpa only [ha1, one_smul] using ha

end MO126.Desc

namespace MO126.Coeff
open NumberField OMA.S_mo_126849
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
  {w : 𝓞 K} {χ : MulChar (ZMod 19) (𝓞 K)} {ev : 𝓞 K →+* ZMod 19}
  {ψ ψ' η : Ideal (𝓞 K) →* ℂ}

local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

omit [Algebra K ℂ] in
theorem one (ρ : Ideal (𝓞 K) →* ℂ) : thetaCoeff ρ 1 = 1 := by
  have e : {I : Ideal (𝓞 K) | Ideal.absNorm I = 1} = {⊤} := Set.ext fun _ => Ideal.absNorm_eq_one_iff
  rw [thetaCoeff,e,finsum_mem_singleton]
  rw [← Ideal.one_eq_top, map_one]

theorem eta_cube (hc : ChiOK w χ) (he : EvalOK w ev) (hη : EtaSpec ev χ η)
    {I : Ideal (𝓞 K)} {a : 𝓞 K} (ha : I = Ideal.span {a}) (hn : ¬19 ∣ Ideal.absNorm I) :
    η I ^ 3 = 1 := by
  have ha' : ev a ≠ 0 := by
    intro h
    have hd := Ideal.absNorm_mem I
    rw [ha, Ideal.mem_span_singleton, ← ha] at hd
    apply hn
    rw [← ZMod.natCast_eq_zero_iff, ← map_natCast ev]
    exact (he.2 _).mpr ((he.2 a).mp h |>.trans hd)
  rw [ha,hη,includeC,← map_pow,← map_pow (algebraMap (𝓞 K) K),← MulChar.pow_apply' χ (by decide : 3 ≠ 0),
    hc.2.1, MulChar.one_apply (isUnit_iff_ne_zero.mpr ha'),map_one (algebraMap (𝓞 K) K),map_one]

theorem valued (hp : ∀ I : Ideal (𝓞 K), IsCoprime I (fIdeal K) → ∃ a, Primary I a)
    (hψ : PsiSpec ev χ 0 ψ) (hη : EtaSpec ev χ η) (i n : ℕ) :
    ∃ a : K, thetaCoeff (ψ * η^i) n = algebraMap K ℂ a := by
  let S := {I : Ideal (𝓞 K) | Ideal.absNorm I = n}
  have hs : S.Finite := Ideal.finite_setOfPred_absNorm_eq _
  have hval (I : Ideal (𝓞 K)) : ∃ x : K, (ψ * η^i) I = algebraMap K ℂ x := by
    rw [MonoidHom.mul_apply, MonoidHom.pow_apply]
    by_cases h : IsCoprime I (fIdeal K)
    · obtain ⟨a,ha⟩ := hp I h
      refine ⟨(a:K) * (χ (ev a) : K)^i, ?_⟩
      rw [hψ.2 I a ha,pow_zero,mul_one,ha.1,hη,map_mul,map_pow]
      rfl
    exact ⟨0, by rw [hψ.1 I h,zero_mul,map_zero]⟩
  choose b hb using hval
  refine ⟨∑ I ∈ hs.toFinset, b I, ?_⟩
  rw [thetaCoeff, finsum_mem_eq_finite_toFinset_sum _ hs, map_sum]
  exact Finset.sum_congr rfl fun I _ => hb I

theorem untwisted (hp : ∀ I : Ideal (𝓞 K), IsCoprime I (fIdeal K) → ∃ a, Primary I a)
    (hc : ChiOK w χ) (he : EvalOK w ev) (hψ : PsiSpec ev χ 0 ψ) (hη : EtaSpec ev χ η)
    (n : ℕ) (hn : ¬19 ∣ n) :
    thetaCoeff (ψ * η^3) n = thetaCoeff ψ n := by
  apply finsum_mem_congr rfl
  intro I hI
  change Ideal.absNorm I = n at hI
  rw [MonoidHom.mul_apply, MonoidHom.pow_apply]
  by_cases h : IsCoprime I (fIdeal K)
  · obtain ⟨a,ha⟩ := hp I h
    rw [eta_cube hc he hη ha.1 (hI.symm ▸ hn), mul_one]
  rw [hψ.1 I h, zero_mul]

theorem twist (hp : ∀ I : Ideal (𝓞 K), IsCoprime I (fIdeal K) → ∃ a, Primary I a)
    (hc : ChiOK w χ) (hψ : PsiSpec ev χ 0 ψ) (hη : EtaSpec ev χ η)
    {i j : ℕ} (hij : j+i = 3) (hj : 0 < j) (hs : PsiSpec ev χ i ψ') (n : ℕ) :
    (includeC (χ n))^j * thetaCoeff ψ' n =
      if 19 ∣ n then 0 else thetaCoeff (ψ * η^i) n := by
  by_cases hn : 19 ∣ n
  · rw [if_pos hn, (ZMod.natCast_eq_zero_iff n 19).mpr hn, χ.map_zero]
    simp [includeC,zero_pow hj.ne']
  rw [if_neg hn,thetaCoeff,thetaCoeff,mul_finsum_mem]
  refine finsum_mem_congr rfl fun I hI => ?_
  change Ideal.absNorm I = n at hI
  rw [MonoidHom.mul_apply, MonoidHom.pow_apply]
  by_cases h : IsCoprime I (fIdeal K)
  · obtain ⟨a,ha⟩ := hp I h
    have he : η I = includeC (χ (ev a)) := ha.1.symm ▸ hη a
    have hχ : includeC (χ n) ^ 3 = 1 := by
      have hne : (n : ZMod 19) ≠ 0 := mt (ZMod.natCast_eq_zero_iff n 19).mp hn
      rw [includeC,← map_pow,← map_pow (algebraMap (𝓞 K) K),← MulChar.pow_apply' χ (by decide : 3 ≠ 0),
        hc.2.1, MulChar.one_apply (isUnit_iff_ne_zero.mpr hne),map_one (algebraMap (𝓞 K) K),map_one]
    rw [hs.2 I a ha,hψ.2 I a ha,he,hI,pow_zero,mul_one]
    have hprod : includeC (a * (χ n * χ (ev a)) ^ i) =
        includeC a * (includeC (χ n) * includeC (χ (ev a)))^i := by
      simp [includeC]
    rw [hprod, mul_pow]
    calc
      _ = (includeC (χ n))^(j+i) * (includeC a * includeC (χ (ev a)) ^ i) := by rw [pow_add]; ring
      _ = _ := by rw [hij,hχ,one_mul]
  rw [hs.1 I h,hψ.1 I h,zero_mul,mul_zero]

theorem diff [IsPrincipalIdealRing (𝓞 K)]
    (rep : ∀ a : 𝓞 K, ∃ m n : ℤ, a = m + n*w)
    (norm : ∀ {I : Ideal (𝓞 K)} {a : 𝓞 K}, I = Ideal.span {a} →
      ∀ m n : ℤ, a = m+n*w → (Ideal.absNorm I : ℤ) = m^2-m*n+n^2)
    (hc : ChiOK w χ) (he : EvalOK w ev) (hψ : PsiSpec ev χ 0 ψ) (hη : EtaSpec ev χ η) :
    thetaCoeff (ψ * η^3) ≠ thetaCoeff (ψ * η) := by
  let J : Ideal (𝓞 K) := Ideal.span {(-2 : 𝓞 K)}
  have hJ : Ideal.absNorm J = 4 := by
    have := norm (I:=J) rfl (-2) 0 (by simp)
    norm_num at this
    exact_mod_cast this
  have hs : {I : Ideal (𝓞 K) | Ideal.absNorm I = 4} = {J} := by
    ext I
    change Ideal.absNorm I = 4 ↔ I = J
    refine ⟨fun hi => ?_, fun e => e.symm ▸ hJ⟩
    let a := Submodule.IsPrincipal.generator I
    have ha : I = Ideal.span {a} := (Ideal.span_singleton_generator I).symm
    obtain ⟨m,n,hm⟩ := rep a
    have eq := norm ha m n hm
    rw [hi] at eq
    norm_num at eq
    have hmn : (2:ℤ) ∣ m ∧ (2:ℤ) ∣ n := by
      have h : (m:ZMod 2)^2-m*n+n^2 = 0 := by
        have hx := congrArg (fun x : ℤ => (x : ZMod 2)) eq.symm
        push_cast at hx
        exact hx.trans (by decide)
      have aux : ∀ x y : ZMod 2, x^2-x*y+y^2 = 0 → x = 0 ∧ y = 0 := by decide
      simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using aux _ _ h
    have hle : I ≤ J := by
      rw [ha,Ideal.span_singleton_le_iff_mem,hm,Ideal.mem_span_singleton,neg_dvd]
      obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩ := hmn
      refine ⟨u+(v:𝓞 K)*w,?_⟩
      push_cast
      ring
    obtain ⟨U,hU⟩ := Ideal.dvd_iff_le.mpr hle
    rw [hU,map_mul,hJ] at hi
    have hu : Ideal.absNorm U = 1 := by omega
    rw [hU,Ideal.absNorm_eq_one_iff.mp hu,← Ideal.one_eq_top,mul_one]
  have ha : Primary J (-2) := ⟨rfl, -1, by ring⟩
  have hne : χ (ev (-2)) ≠ 1 := by
    intro h
    have hd := (he.2 _).mpr (hc.2.2 (-2))
    rw [map_sub,map_pow,map_intCast ev] at hd
    rw [map_neg,map_ofNat] at h
    push_cast at hd
    rw [h,map_one] at hd
    revert hd
    decide
  intro e
  have h := congrFun e 4
  simp only [thetaCoeff,hs,finsum_mem_singleton,MonoidHom.mul_apply,MonoidHom.pow_apply] at h
  rw [eta_cube hc he hη (I:=J) (a:=-2) rfl (by rw [hJ]; decide),mul_one,hψ.2 _ _ ha,pow_zero,
    mul_one,show η J = includeC (χ (ev (-2))) from hη (-2)] at h
  have hx : includeC (-2 : 𝓞 K) ≠ 0 := by norm_num [includeC]
  apply hne
  apply RingOfIntegers.coe_injective
  apply (algebraMap K ℂ).injective
  rw [map_one (algebraMap (𝓞 K) K),map_one]
  exact (mul_left_cancel₀ hx (h.symm.trans (mul_one _).symm))

end MO126.Coeff

namespace MO126.Obstruct
open NumberField
variable {K : Type} [Field K] [Algebra K ℂ] {Ω : ℂ}

theorem extend {a : ℕ → ℂ} (ha : Good K Ω a) (L : IntermediateField K ℂ) : Good L Ω a := by
  obtain ⟨M,hM,F,g,C,hd,hb,hs,hp⟩ := ha
  refine ⟨M,hM,F,g,C,hd,hb,hs,?_⟩
  intro γ hγ z
  obtain ⟨x,hx⟩ := hp γ hγ z
  exact ⟨algebraMap K L x,hx⟩

def cut (a : ℕ → ℂ) (n : ℕ) : ℂ := if 19 ∣ n then 0 else a n

-- 用共同的周期空间识别各扭曲项的系数。
theorem vanish {r τ υ s : ℂ} {L : IntermediateField K ℂ} (B : K)
    (hΩ : Ω ≠ 0) (hr : r^3 = 19) (ht : τ * υ = 19) (hs : s = -υ/r)
    (hc : s^3 = algebraMap K ℂ B)
    (hi : ∀ a b c : L, (a:ℂ) = (b:ℂ)*s + (c:ℂ)*s^2 → a = 0 ∧ b = 0 ∧ c = 0)
    (x y z : L) (a b c d : ℕ → ℂ) (hb1 : b 1 = 1) (hc1 : c 1 = 1)
    (h : ∀ n, d n = x * a n + y * b n + z * c n)
    (ha : Good K Ω (fun n => 19 * cut a n))
    (hb : Good K Ω (fun n => r * τ * cut b n))
    (hg : Good K Ω (fun n => r^2 * υ * cut c n))
    (hd : Good K Ω (fun n => 19 * cut d n)) : y = 0 ∧ z = 0 := by
  have hr0 : r ≠ 0 := by intro e; norm_num [e] at hr
  have ht0 : τ ≠ 0 := left_ne_zero_of_mul (ht.trans_ne (by norm_num))
  have hv0 : υ ≠ 0 := right_ne_zero_of_mul (ht.trans_ne (by norm_num))
  have hs0 : s ≠ 0 := hs.symm ▸ div_ne_zero (neg_ne_zero.mpr hv0) hr0
  have hb0 : algebraMap K ℂ B ≠ 0 := hc ▸ pow_ne_zero _ hs0
  let p : L := -y
  let q : L := -z / algebraMap K L B
  have hq0 : algebraMap K L B ≠ 0 := fun h0 => hb0 (show algebraMap K ℂ B = 0 from
    congrArg (fun u : L => (u:ℂ)) h0)
  have hl : ∀ l m n : L,
      algebraMap L ℂ l = (p*s) * algebraMap L ℂ m + (q*s^2) * algebraMap L ℂ n →
      l = 0 ∧ (p*s = 0 ∨ m = 0) ∧ (q*s^2 = 0 ∨ n = 0) := by
    intro l m n he
    change (l:ℂ) = (p:ℂ)*s*(m:ℂ) + (q:ℂ)*s^2*(n:ℂ) at he
    obtain ⟨hl,hm,hn⟩ := hi l (p*m) (q*n) (by
      change (l:ℂ) = (p:ℂ)*(m:ℂ)*s + (q:ℂ)*(n:ℂ)*s^2
      rw [he]; ring)
    exact ⟨hl,(mul_eq_zero.mp hm).imp_left fun h0 => by simp [h0],
      (mul_eq_zero.mp hn).imp_left fun h0 => by simp [h0]⟩
  have ep : (p:ℂ)*s * (r*τ) = 19 * y := by
    change -(y:ℂ)*s*(r*τ) = _
    rw [hs]
    field_simp
    linear_combination (y:ℂ)*ht
  have eq : (q:ℂ)*s^2 * (r^2*υ) = 19 * z := by
    change (-(z:ℂ) / algebraMap K ℂ B)*s^2*(r^2*υ) = _
    rw [← hc]
    field_simp
    rw [hs]
    field_simp
    linear_combination -(z:ℂ)*hr
  have hx := Compare.sub (extend hd L) (Compare.smul (extend ha L) x)
  have hh (n : ℕ) : 19 * cut d n - algebraMap L ℂ x * (19 * cut a n) =
      (1 : ℂ) * (p*s*(r*τ*cut b n) + q*s^2*(r^2*υ*cut c n)) := by
    rw [← mul_assoc _ (r*τ),← mul_assoc _ (r^2*υ),ep,eq]
    change 19 * cut d n - (x:ℂ) * (19 * cut a n) = _
    unfold cut
    by_cases hn : 19 ∣ n
    · simp [hn]
    simp only [if_neg hn,h]
    ring
  obtain ⟨hp,hq⟩ := Compare.independence (extend hb L) (extend hg L) hx hΩ
    (by simp [cut,hb1,hr0,ht0]) (by simp [cut,hc1,hr0,hv0])
    one_ne_zero hh hl ⟨1,(map_one _).symm⟩
  have hp' := (mul_eq_zero.mp hp).resolve_right hs0
  have hq' := (mul_eq_zero.mp hq).resolve_right (pow_ne_zero _ hs0)
  have hp'' : p = 0 := Subtype.ext hp'
  have hq'' : q = 0 := Subtype.ext hq'
  exact ⟨neg_eq_zero.mp hp'',neg_eq_zero.mp ((div_eq_zero_iff.mp hq'').resolve_right hq0)⟩

end MO126.Obstruct

namespace MO126.Bridge
open NumberField OMA.S_mo_126849 UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [IsCyclotomicExtension {3} ℚ K]
  {w : 𝓞 K} {Ω : ℂ} {χ : MulChar (ZMod 19) (𝓞 K)} {ev : 𝓞 K →+* ZMod 19}
  {ψ : Ideal (𝓞 K) →* ℂ}

def Family (w : 𝓞 K) (Ω : ℂ) : Prop :=
  ∀ (d : ℕ) (r : ℂ), d ≠ 0 → r^3 = (d : ℂ) →
    (Period.curve d).Δ ≠ 0 ∧ ∃ Λ : PeriodPair, IsPeriodLattice (Period.curve d) Λ ∧
      ∀ z : ℂ, z ∈ Λ.lattice ↔ ∃ a b : ℤ, z = Ω / r * (a + b * includeC w)

def Realizes (K : Type) [Field K] [Algebra K ℂ] (Ω r : ℂ) (a : ℕ → ℂ) : Prop :=
  ∀ u : ZMod 19 → ℂ, (∀ k, ∃ b : K, u k = algebraMap K ℂ b) →
    Good K Ω (fun n => r * Shift.fourier u n * a n)

theorem from_main (H : type_of% @OMA.S_mo_126849.main)
    (hw : IsPrimitiveRoot w 3) (fam : Family w Ω)
    {d : ℕ} {r : ℂ} (hd : d ≠ 0) (hr : r^3 = (d:ℂ))
    {𝔣 : Ideal (𝓞 K)} (hψ : IsGrossencharacter ψ 𝔣) (ha : IsAttachedTo ψ (Period.curve d))
    {𝔟 : Ideal (𝓞 K)} (hb : 𝔟 ≠ ⊥) (hcop : IsCoprime 𝔟 𝔣) (hdis : IsCoprime 𝔟 (fIdeal K))
    {L : IntermediateField K ℂ} (hL : IsRayClassField L 𝔟) :
    ∃ (N : ℕ) (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) (c : ℕ → L),
      (∀ n, (qExpansion 1 f).coeff n = (c n : ℂ)) ∧
      Submodule.span ℂ (Set.range fun (σ : L ≃ₐ[K] L) (n : ℕ) => ((σ (c n) : L) : ℂ)) =
        Submodule.span ℂ {g : ℕ → ℂ | ∃ η : Ideal (𝓞 K) →* ℂ, IsRayClassCharacter η 𝔟 ∧
          g = thetaCoeff (ψ * η)} ∧ Realizes K Ω r (fun n => (c n : ℂ)) := by
  obtain ⟨hΔ,Λ,hΛ,hl⟩ := fam d r hd hr
  have hm (a : 𝓞 K) (z : ℂ) (hz : z ∈ Λ.lattice) : algebraMap K ℂ a * z ∈ Λ.lattice := by
    obtain ⟨x,y,hy⟩ := (hl z).mp hz
    obtain ⟨u,v,hv⟩ := Concrete.rep hw (a*(x+y*w))
    apply (hl _).mpr
    refine ⟨u,v,?_⟩
    have h := congrArg (includeC (K:=K)) hv
    simp [includeC] at h
    rw [hy]
    unfold includeC
    linear_combination (Ω / r) * h
  have hdim : Module.finrank ℚ K = 2 := by
    rw [IsCyclotomicExtension.Rat.finrank 3 K, Nat.totient_prime Nat.prime_three]
  have hdisc : discr K = -3 := by
    rw [IsCyclotomicExtension.Rat.discr_prime 3 K]; norm_num
  have hd' : IsCoprime 𝔟 (Ideal.span {((discr K : ℤ) : 𝓞 K)}) := by
    rw [hdisc, Int.cast_neg, Int.cast_ofNat, Ideal.span_singleton_neg]
    exact hdis
  obtain ⟨F,f,c,hF,hc,hs⟩ := H K hdim
    (IsCyclotomicExtension.Rat.isTotallyComplex (n:=3) K (by decide))
    (classNumber_eq_one_iff.mpr (IsCyclotomicExtension.Rat.three_pid K))
    _ _ hΔ hΛ hm _ _ hψ ha _ hb hcop hd' L hL
  have hN : NeZero ((discr K).natAbs * Ideal.absNorm 𝔣 * Ideal.absNorm 𝔟) :=
    ⟨mul_ne_zero (mul_ne_zero (by rw [hdisc]; decide) (Ideal.absNorm_eq_zero_iff.not.mpr hψ.1))
      (Ideal.absNorm_eq_zero_iff.not.mpr hb)⟩
  refine ⟨_, f,c,hc,hs,fun u hu => ?_⟩
  have hr0 : r ≠ 0 := fun hx => by
    rw [hx,zero_pow (by decide : 3 ≠ 0)] at hr
    exact Nat.cast_ne_zero.mpr hd hr.symm
  have hl' : ∀ z ∈ Λ.lattice, ∃ a : K, r * z = Ω * algebraMap K ℂ a := by
    intro z hz
    obtain ⟨x,y,e⟩ := (hl z).mp hz
    refine ⟨x+y*(w:K),?_⟩
    rw [e, map_add, map_mul, map_intCast, map_intCast]
    unfold includeC
    field_simp
  simpa only [hc] using Shift.good hF hl' hu

theorem straight (H : type_of% @OMA.S_mo_126849.main)
    (hw : IsPrimitiveRoot w 3) (fam : Family w Ω)
    {d : ℕ} {r : ℂ} (hd : d ≠ 0) (hr : r^3 = (d:ℂ))
    {𝔣 : Ideal (𝓞 K)} (hψ : IsGrossencharacter ψ 𝔣) (ha : IsAttachedTo ψ (Period.curve d)) :
    Realizes K Ω r (thetaCoeff ψ) := by
  let _ := IsCyclotomicExtension.Rat.three_pid K
  have cop (I : Ideal (𝓞 K)) : IsCoprime (⊤ : Ideal (𝓞 K)) I := by
    rw [Ideal.isCoprime_iff_sup_eq,top_sup_eq]
  obtain ⟨N,f,c,hc,hs,hR⟩ := from_main H hw fam hd hr hψ ha top_ne_bot
    (cop _) (cop _) (Ordinary.trivial (K:=K))
  obtain ⟨u,hu,he⟩ := Ordinary.extract ψ f c hc hs
  have hm : ∀ n, (c n : ℂ) = algebraMap K ℂ u * thetaCoeff ψ n :=
    fun n => (hc n).symm.trans (he n)
  intro v hv
  have hi : algebraMap K ℂ u ≠ 0 := fun e => hu ((algebraMap K ℂ).injective (e.trans (map_zero _).symm))
  have h := Compare.smul (hR v hv) u⁻¹
  convert h using 1
  funext n
  simp only [hm,map_inv₀]
  field_simp

omit [IsCyclotomicExtension {3} ℚ K] in
theorem sieve {d : ℕ → ℂ} (h : Realizes K Ω 1 d) :
    Good K Ω (fun n => 19 * Obstruct.cut d n) := by
  have he (k : ZMod 19) : ∃ b : K, Shift.sieve k = algebraMap K ℂ b := by
    unfold Shift.sieve
    split
    · exact ⟨18,by rw [map_ofNat]⟩
    · exact ⟨-1,by simp⟩
  convert h Shift.sieve he using 1
  funext n
  rw [Shift.sieve_fourier, Obstruct.cut]
  split <;> simp

end MO126.Bridge

namespace MO126.Finish
open NumberField OMA.S_mo_126849 Obstruct Bridge

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [IsCyclotomicExtension {3} ℚ K]
    {w : 𝓞 K} {χ : MulChar (ZMod 19) (𝓞 K)} {ev : 𝓞 K →+* ZMod 19}

theorem ray_field (hw : IsPrimitiveRoot w 3) (hc : ChiOK w χ) (he : EvalOK w ev)
    (hb : Prime (beta w)) (hj : jacobiSum χ χ = -beta w)
    {t : ℂ} (ht : t^3 = includeC (beta w)) :
    IsRayClassField (Split.ray (K:=K) t) (bIdeal w) := by
  obtain ⟨hfin,hgal⟩ := Split.galois hw ht hb
  refine ⟨hfin,hgal,?_⟩
  intro P hP hp hcop
  have : P.IsMaximal := hP.isMaximal hp
  have hn : beta w ∉ P := by
    intro hm
    have le : bIdeal w ≤ P := (Ideal.span_singleton_le_iff_mem _).mpr hm
    rw [Ideal.isCoprime_iff_sup_eq,sup_eq_left.mpr le] at hcop
    exact hP.ne_top hcop
  have hw2 : w^2+w+1 = 0 := by simpa using hw.isRoot_cyclotomic (by decide)
  have hb' : Prime (-5-3*w) := by
    rw [show -5-3*w = beta (w^2) by unfold beta; linear_combination -3*hw2]
    exact Concrete.beta_prime (hw.pow_of_coprime 2 (by decide))
  exact (Split.split hw ht hb P hp hn).trans
    (RayCond.condition hw hc he hj hb' (Concrete.chi_lambda hw hc he)
      (RayChar.principal hw hc he) P hp hn)

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
theorem conjugate (hw : IsPrimitiveRoot w 3) {τ υ r : ℂ}
    (hτ : τ^3 = -(19:ℂ) * includeC (beta w)) (hυ : τ * υ = 19) (hr : r^3 = 19) :
    (-υ / r)^3 = includeC (-5-3*w) := by
  have hp : includeC (beta w) * includeC (-5-3*w) = 19 := by
    have hw2 : w^2+w+1 = 0 := by simpa using hw.isRoot_cyclotomic (by decide)
    have h : beta w * (-5-3*w) = 19 := by unfold beta; linear_combination -9 * hw2
    rw [includeC,includeC,← map_mul,← map_mul (algebraMap (𝓞 K) K),h,map_ofNat,map_ofNat]
  have hτ0 : τ ≠ 0 := left_ne_zero_of_mul (hυ.trans_ne (by norm_num))
  rw [div_pow,hr,div_eq_iff (by norm_num : (19:ℂ) ≠ 0)]
  apply mul_left_cancel₀ (pow_ne_zero 3 hτ0)
  rw [← mul_pow,mul_neg,hυ,hτ]
  linear_combination 361 * hp

theorem contradiction (H : type_of% @OMA.S_mo_126849.main)
    (hw : IsPrimitiveRoot w 3) : False := by
  obtain ⟨ev,he⟩ := Concrete.evaluation hw
  obtain ⟨χ,hc⟩ := Concrete.character hw
  have hb := Concrete.beta_prime hw
  have hj := Concrete.beta_jacobi hw hc
  have hrep := Concrete.rep hw
  let _ := IsCyclotomicExtension.Rat.three_pid K
  have hpri := Prim.primary_exists hw
  have hw' : IsPrimitiveRoot (includeC w) 3 :=
    (hw.map_of_injective RingOfIntegers.coe_injective).map_of_injective (algebraMap K ℂ).injective
  obtain ⟨Ω,hΩ,hfam⟩ := Period.period_family _ hw'
  have fam : Family w Ω := hfam
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (19:ℂ) (by decide : 0 < 3)
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (includeC (beta w)) (by decide : 0 < 3)
  let L := Split.ray (K:=K) t
  have hL : IsRayClassField L (bIdeal w) := ray_field hw hc he hb hj ht
  obtain ⟨η,hη,hηray,hrays⟩ := RayChar.make hw hc he hb
  obtain ⟨ψ,hψ,hg⟩ := Gross.make hw hc he 0 (by decide)
  obtain ⟨ψ₁,hψ₁,hg₁⟩ := Gross.make hw hc he 1 (by decide)
  obtain ⟨ψ₂,hψ₂,hg₂⟩ := Gross.make hw hc he 2 (by decide)
  have ha := Attach.attach hw he hc hψ
  have ha₁ := Attach.attach hw he hc hψ₁
  have ha₂ := Attach.attach hw he hc hψ₂
  -- 先分别对三条曲线使用模数为单位理想的结论。
  have h₀ := straight H hw fam (d:=19^0) (r:=1) (by decide) (by norm_num) hg ha
  have h₁ := straight H hw fam (d:=19^1) (r:=r) (by decide) (by simpa using hr) hg₁ ha₁
  have h₂ := straight H hw fam (d:=19^2) (r:=r^2) (by decide)
    (by rw [← pow_mul, Nat.mul_comm, pow_mul, hr];norm_num) hg₂ ha₂
  have hcop : IsCoprime (bIdeal w) (fIdeal K) := by
    rw [bIdeal,fIdeal,Ideal.isCoprime_span_singleton_iff]
    exact ⟨1,1-w,by unfold beta; ring⟩
  have hne : bIdeal w ≠ ⊥ := by rw [bIdeal,Ne,Ideal.span_singleton_eq_bot]; exact hb.ne_zero
  -- 第四次应用取模数 (β)，得到系数在 L 中的一个向量。
  obtain ⟨_,_,c,_,hs,hR⟩ := from_main H hw fam (d:=19^0) (r:=1)
    (by decide) (by norm_num) hg ha hne hcop hcop hL
  let a := thetaCoeff (ψ * η^3)
  let b := thetaCoeff (ψ * η^1)
  let e := thetaCoeff (ψ * η^2)
  let S := {g : ℕ → ℂ | ∃ ρ : Ideal (𝓞 K) →* ℂ, IsRayClassCharacter ρ (bIdeal w) ∧
        g = thetaCoeff (ψ * ρ)}
  have hgen : ∀ q ∈ S, q = a ∨ q = b ∨ q = e := by
    rintro _ ⟨ρ,hρ,rfl⟩
    rcases hrays ρ hρ with rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr (.inl (by simp [b]))
    · exact .inr (.inr rfl)
  have hv := Coeff.valued hpri hψ hη
  obtain ⟨x,y,z,hxyz⟩ := Desc.descend c a b e S hgen hs (hv 3) (hv 1) (hv 2)
  obtain ⟨τ,υ,hτ,hυ,he₁,he₂⟩ := EvalGauss.gauss hc hj
  have ga : Good K Ω (fun n => 19 * cut a n) := by
    convert sieve h₀ using 1
    funext n
    by_cases hn : 19 ∣ n
    · simp [cut,hn]
    simp only [cut,if_neg hn,a,Coeff.untwisted hpri hc he hψ hη n hn]
  have gb : Good K Ω (fun n => r * τ * cut b n) := by
    convert h₁ (fun k => includeC (χ k)) (fun k => ⟨χ k,rfl⟩) using 1
    funext n
    have eq := Coeff.twist hpri hc hψ hη (j:=2) (i:=1) rfl (by decide) hψ₁ n
    rw [he₁, mul_assoc r (τ * _), mul_assoc τ, eq]
    simp only [b,cut,mul_assoc]
  have ge : Good K Ω (fun n => r^2 * υ * cut e n) := by
    convert h₂ (fun k => (includeC (χ k))^2) (fun k => ⟨(χ k : K)^2,(map_pow _ _ _).symm⟩) using 1
    funext n
    have eq := Coeff.twist hpri hc hψ hη (j:=1) (i:=2) rfl (by decide) hψ₂ n
    rw [pow_one] at eq
    rw [he₂, mul_assoc (r^2) (υ * _), mul_assoc υ, eq]
    simp only [e,cut,mul_assoc]
  -- s = −υ/r 生成共轭的三次扩张。
  have hconj := conjugate hw hτ hυ hr
  obtain ⟨hy,hz⟩ := vanish (L:=L) ((-5-3*w : 𝓞 K):K) hΩ hr hυ rfl hconj
    (Lin.independence hw hb ht hconj) x y z a b e (fun n => (c n:ℂ))
    (Coeff.one _) (Coeff.one _) hxyz ga gb ge (sieve hR)
  apply Coeff.diff hrep (Prim.norm_formula hw) hc he hψ hη
  exact Desc.orbit_line c a _ S hs (hv 3) ⟨η,hηray,rfl⟩ (Coeff.one _) (Coeff.one _) x
    (fun n => by simpa [hy,hz] using hxyz n)

end MO126.Finish

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_126849.main) := by
  intro H
  let K := CyclotomicField 3 ℚ
  let _ : NumberField K := inferInstance
  let _ : IsCyclotomicExtension {3} ℚ K := by
    exact CyclotomicField.isCyclotomicExtension 3 ℚ
  let _ : Algebra K ℂ := (IsAlgClosed.lift : K →ₐ[ℚ] ℂ).toRingHom.toAlgebra
  exact MO126.Finish.contradiction H (IsCyclotomicExtension.zeta_spec 3 ℚ K).toInteger_isPrimitiveRoot
