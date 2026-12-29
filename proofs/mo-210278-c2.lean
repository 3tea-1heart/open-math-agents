import OMAStatements.S_mo_210278_c2
import Mathlib

/-!
对 2y² = x⁶ − x² + 2 的有理点做显式下降。

三次数域和两条四次曲线的选取来自 Michael Stoll 对同一方程的解答
https://mathoverflow.net/a/256119 。这里直接证明所需的平方类和局部限制。
令 a³ − a + 2 = 0，b = 1 − a。两个赋值分别以 a 和 b 为素元，
因此对有理数有 v_b = 2 v_a。关键是先对数域中的点比较这两个赋值，
再把比较结果用于有理坐标。
-/

namespace Mo210278

theorem classify_of_abscissae
    (h : ∀ x y : ℚ, 2 * y ^ 2 = x ^ 6 - x ^ 2 + 2 →
      x ^ 2 = 0 ∨ x ^ 2 = 1 ∨ x ^ 2 = 9 ∨ x ^ 2 = 16/49) :
    type_of% @OMA.S_mo_210278_c2.main := by
  ext ⟨x,y⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro he
    have hx := h x y he
    have hs : x = 0 ∨ x = 1 ∨ x = -1 ∨ x = 3 ∨ x = -3 ∨ x = 4/7 ∨ x = -4/7 := by
      rcases hx with h0|h1|h9|h16
      · exact Or.inl (by simpa using h0)
      · rw [show (1:ℚ) = 1^2 by norm_num, sq_eq_sq_iff_eq_or_eq_neg] at h1
        tauto
      · rw [show (9:ℚ) = 3^2 by norm_num, sq_eq_sq_iff_eq_or_eq_neg] at h9
        tauto
      · rw [show (16:ℚ)/49 = (4/7)^2 by norm_num, sq_eq_sq_iff_eq_or_eq_neg] at h16
        norm_num at *
        tauto
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at he ⊢
      <;> first
      | assumption
      | exact sq_eq_sq_iff_eq_or_eq_neg.mp (show y^2 = (19:ℚ)^2 by linarith)
      | simpa using sq_eq_sq_iff_eq_or_eq_neg.mp (show y^2 = ((317:ℚ)/343)^2 by linarith)
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num
end Mo210278

/- 计算幂基判别式和所需范数。Minkowski 界小于 3，而 2 上方的素理想都是主理想。 -/

noncomputable section
open NumberField Polynomial Module
namespace Mo210278

def f : ℚ[X] := X^3 - X + 2

theorem fm : f.Monic := by
  unfold f
  monicity; decide

theorem deg : f.natDegree = 3 := by
  unfold f
  compute_degree!

instance firr : Fact (Irreducible f) := by
  constructor
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [deg]; decide)
  intro x hx
  have h : aeval x (X^3 - X + 2 : ℤ[X]) = 0 := by
    simpa [IsRoot, f, map_ofNat] using hx
  obtain ⟨z, rfl⟩ := isInteger_of_is_root_of_monic (by monicity; decide) h
  simp [map_ofNat] at h
  have hz : z^3 - z + 2 = 0 := by exact_mod_cast h
  have hc := congrArg (Int.cast : ℤ → ZMod 3) hz
  push_cast at hc
  revert hc
  generalize (z : ZMod 3) = t
  fin_cases t <;> decide

abbrev K := AdjoinRoot f
instance : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := (AdjoinRoot.powerBasis fm.ne_zero).finite

def a : K := AdjoinRoot.root f
def pb := AdjoinRoot.powerBasis fm.ne_zero
lemma aeq : a^3 - a + 2 = 0 := by
  have hh : aeval (AdjoinRoot.root f) f = 0 := (AdjoinRoot.aeval_eq f).trans AdjoinRoot.mk_self
  change aeval a (X^3-X+2 : ℚ[X]) = 0 at hh
  erw [map_add, map_sub, map_pow, aeval_X, map_ofNat] at hh
  exact hh

lemma dim : pb.dim = 3 := deg
lemma rank : finrank ℚ K = 3 := pb.finrank.trans dim
lemma ai : IsIntegral ℤ a :=
  ⟨X^3-X+2, by monicity; decide, by simpa [map_ofNat] using aeq⟩
def A : 𝓞 K := ⟨a,ai⟩
lemma Aeq : A^3-A+2=0 := by
  apply RingOfIntegers.ext
  change algebraMap (𝓞 K) K (A^3-A+2) = algebraMap (𝓞 K) K 0
  rw [map_add, map_sub, map_pow, map_ofNat, map_zero]; exact aeq

def bas : Basis (Fin 3) ℚ K := pb.basis.reindex (finCongr dim)

theorem bas_eq (i : Fin 3) : bas i = a ^ i.val := by
  rw [bas, Basis.reindex_apply, PowerBasis.coe_basis]; rfl

def mat : Matrix (Fin 3) (Fin 3) ℚ := !![0,0,-2; 1,0,1; 0,1,0]

theorem mat_eq : Algebra.leftMulMatrix bas a = mat := by
  have h0 : a * bas 0 = bas 1 := by simp [bas_eq]
  have h1 : a * bas 1 = bas 2 := by norm_num [bas_eq, sq]
  have h2 : a * bas 2 = bas 1 - 2 • bas 0 := by
    norm_num [bas_eq, two_smul]
    linear_combination aeq
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  have cases3 : ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide
  have e01 : (0 : Fin 3) ≠ 1 := by decide
  have e02 : (0 : Fin 3) ≠ 2 := by decide
  have e12 : (1 : Fin 3) ≠ 2 := by decide
  rcases cases3 j with rfl|rfl|rfl <;> rcases cases3 i with rfl|rfl|rfl <;>
    simp only [h0, h1, h2, two_smul, map_sub, map_add, Finsupp.sub_apply,
      Finsupp.add_apply, Basis.repr_self, Finsupp.single_apply, if_pos rfl,
      if_neg e01, if_neg e02, if_neg e12, if_neg e01.symm, if_neg e02.symm, if_neg e12.symm] <;>
    decide +kernel

theorem norms : Algebra.norm ℚ a = -2 ∧ Algebra.norm ℚ (1-a) = 2 ∧
    Algebra.norm ℚ (a^2-a-3) = 13 ∧ Algebra.norm ℚ (3*a^2-1) = 104 := by
  simp only [Algebra.norm_eq_matrix_det bas, map_sub, map_mul, map_pow, map_one, map_ofNat, mat_eq]
  simp only [Matrix.det_fin_three, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ]
  decide +kernel

theorem disc : ∃ n : ℤ, n^2 * discr K = -104 := by
  classical
  have ep : minpoly ℚ pb.gen = f := AdjoinRoot.minpoly_powerBasis_gen_of_monic fm
  have hd : Algebra.discr ℚ pb.basis = -104 := by
    refine (Algebra.discr_powerBasis_eq_norm ℚ pb).trans ?_
    erw [rank, ep]
    have he : aeval pb.gen (derivative f) = 3*a^2-1 := by
      change aeval a _ = _
      norm_num [f, derivative_sub, derivative_add, derivative_pow, map_ofNat]
    erw [he, norms.2.2.2]
    norm_num
  let b := (RingOfIntegers.basis K).reindex (Basis.indexEquiv (integralBasis K) pb.basis)
  let v : Fin pb.dim → 𝓞 K := fun i => A^i.val
  let M := b.toMatrix v
  refine ⟨M.det, ?_⟩
  have hh : Algebra.discr ℤ v = M.det ^ 2 * discr K := by
    rw [← NumberField.discr_eq_discr K b, ← Algebra.discr_of_matrix_vecMul]
    unfold M; rw [Basis.toMatrix_map_vecMul]
  rw [← hh]
  apply Int.cast_injective (α := ℚ)
  change algebraMap ℤ ℚ (Algebra.discr ℤ v) = _
  rw [Algebra.discr_def, RingHom.map_det]
  have he : (algebraMap ℤ ℚ).mapMatrix (Algebra.traceMatrix ℤ v) = Algebra.traceMatrix ℚ pb.basis := by
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.traceMatrix_apply, Algebra.traceMatrix_apply,
      Algebra.traceForm_apply, Algebra.traceForm_apply]
    change ((Algebra.trace ℤ _ (v i * v j) : ℤ) : ℚ) = _
    rw [Algebra.coe_trace_int, PowerBasis.coe_basis]
    simp only [v, map_mul, map_pow]
    rfl
  rw [he, ← Algebra.discr_def, hd]
  norm_num

open NumberField.InfinitePlace

theorem d_bounds : |discr K| ≤ 104 ∧ discr K < 0 := by
  obtain ⟨n,h⟩ := disc
  have hneg : discr K < 0 := by
    by_contra! ht
    have := mul_nonneg (sq_nonneg n) ht
    omega
  have hn : 1 ≤ n^2 := by
    have hn : n ≠ 0 := by rintro rfl; norm_num at h
    nlinarith [sq_pos_of_ne_zero hn]
  rw [abs_of_neg hneg]
  constructor
  · nlinarith [mul_le_mul_of_nonpos_right hn hneg.le]
  · exact hneg

theorem ncomplex : nrComplexPlaces K = 1 := by
  have h := card_add_two_mul_card_eq_rank K
  rw [rank] at h
  have hh := NumberField.sign_discr K
  rw [Int.sign_eq_neg_one_of_neg d_bounds.2] at hh
  have hn : nrComplexPlaces K ≠ 0 := by intro e; rw [e] at hh; norm_num at hh
  omega

def B : 𝓞 K := 1-A
def C : 𝓞 K := A^2-A-3
def U : 𝓞 K := 1-A-A^2

lemma normsO : Algebra.norm ℤ A = -2 ∧ Algebra.norm ℤ B = 2 ∧ Algebra.norm ℤ C = 13 := by
  have hB : (B : K) = 1-a := by
    change (algebraMap (𝓞 K) K) (1-A) = _
    rw [map_sub,map_one]; rfl
  have hC : (C : K) = a^2-a-3 := by
    change (algebraMap (𝓞 K) K) (A^2-A-3) = _
    rw [map_sub,map_sub,map_pow,map_ofNat]; rfl
  refine ⟨?_,?_,?_⟩ <;> apply Int.cast_injective (α := ℚ) <;>
    rw [Algebra.coe_norm_int] <;> norm_num [hB,hC,show (A : K) = a from rfl, norms.1,norms.2.1,norms.2.2.1]

lemma prime_of_norm {x : 𝓞 K} (hp : (Algebra.norm ℤ x).natAbs.Prime) : Prime x := by
  apply Ideal.prime_of_irreducible_absNorm_span
  · intro e; rw [e,Algebra.norm_zero] at hp; exact hp.ne_zero rfl
  · rw [Ideal.absNorm_span_singleton]
    exact hp.prime.irreducible

lemma pA : Prime A := prime_of_norm (by rw [normsO.1]; decide)
lemma pB : Prime B := prime_of_norm (by rw [normsO.2.1]; decide)
lemma pC : Prime C := prime_of_norm (by rw [normsO.2.2]; decide)

lemma B_fac : A*B*(1+A)=2 := by unfold B; linear_combination -Aeq
lemma U_unit : IsUnit U := by
  apply IsUnit.of_mul_eq_one (A^2-A+1)
  unfold U
  linear_combination -A * Aeq

lemma B_fac' : 1+A = -U*B := by
  unfold B U
  linear_combination Aeq

instance pid : IsPrincipalIdealRing (𝓞 K) := by
  refine _root_.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime ?_
  rintro ⟨I, hI⟩ hi h
  change I.IsPrime at hi
  have hlt : I.absNorm < 3 := by
    have hrt : Real.sqrt |(discr K : ℝ)| ≤ 10.2 := by
      apply (Real.sqrt_le_iff).mpr
      exact ⟨by norm_num, (show |(discr K : ℝ)| ≤ 104 by exact_mod_cast d_bounds.1).trans (by norm_num)⟩
    have hp : 4 / Real.pi < 1.28 :=
      (div_lt_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_d2])
    rw [rank, ncomplex, pow_one] at h
    have ha := h.trans (mul_le_mul hp.le (mul_le_mul_of_nonneg_left hrt (by positivity))
      (by positivity) (by positivity))
    change (I.absNorm : ℝ) ≤ _ at ha
    norm_num [Nat.factorial] at ha
    exact_mod_cast (show (I.absNorm : ℝ) < 3 by linarith)
  have h2 : I.absNorm = 2 := by
    have hp := Ideal.absNorm_pos_iff_mem_nonZeroDivisors.mpr hI
    have hn := mt Ideal.absNorm_eq_one_iff.mp hi.ne_top
    omega
  have hmem := Ideal.absNorm_mem I
  rw [h2, Nat.cast_ofNat, ← B_fac, B_fac'] at hmem
  have aux : ∀ x : 𝓞 K, Prime x → x ∈ I → Submodule.IsPrincipal I := by
    intro x px hx
    have hm := ((Ideal.span_singleton_prime px.ne_zero).mpr px).isMaximal (by simp [px.ne_zero])
    rw [← hm.eq_of_le hi.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr hx)]
    infer_instance
  change Submodule.IsPrincipal I
  rcases hi.mem_or_mem hmem with h|h
  · exact (hi.mem_or_mem h).elim (aux A pA) (aux B pB)
  · exact aux B pB ((hi.mem_or_mem h).resolve_left fun hh =>
      hi.ne_top (I.eq_top_of_isUnit_mem hh U_unit.neg))

/- At 表示赋值恰为给定整数，Dv 表示赋值至少为该整数，允许元素为零。 -/

open WithZero IsDedekindDomain
abbrev Val := Valuation K ℤᵐ⁰

def At (v : Val) (x : K) (i : ℤ) := v x = exp (-i)
def Dv (v : Val) (x : K) (i : ℤ) := v x ≤ exp (-i)

namespace At
variable {v : Val} {x y : K} {i j : ℤ}
theorem nz (h : At v x i) : x ≠ 0 := by
  intro e
  unfold At at h; rw [e, map_zero] at h; exact exp_ne_zero h.symm
theorem uniq (h : At v x i) (h' : At v x j) : i = j := by
  simpa using Eq.trans (Eq.symm (show v x = _ from h)) (show v x = _ from h')
theorem mul (h : At v x i) (h' : At v y j) : At v (x*y) (i+j) := by
  unfold At at *
  rw [map_mul, h, h', neg_add, exp_add]
theorem div (h : At v x i) (h' : At v y j) : At v (x/y) (i-j) := by
  unfold At at *
  rw [map_div₀, h, h', neg_sub', exp_sub]
theorem pow (h : At v x i) (m : ℕ) : At v (x^m) (m*i) := by
  unfold At at *
  rw [map_pow,h,← exp_nsmul, nsmul_eq_mul,mul_neg]
theorem neg (h : At v x i) : At v (-x) i := by simpa [At] using h
theorem one (v : Val) : At v 1 0 := by simp [At]
theorem ge (h : At v x i) {k : ℤ} (e : k ≤ i) : Dv v x k := by
  unfold At at h
  simpa only [Dv,h,exp_le_exp,neg_le_neg_iff] using e
theorem of_ge (h : At v x i) (e : Dv v x j) : j ≤ i := by
  unfold At at h
  simpa only [Dv,h,exp_le_exp,neg_le_neg_iff] using e
theorem add (h : At v x i) (h' : Dv v y j) (e : i < j) : At v (x+y) i := by
  unfold At at *
  rw [v.map_add_eq_of_lt_left (lt_of_le_of_lt h' (by rw [h,exp_lt_exp]; omega)),h]
theorem sub (h : At v x i) (h' : Dv v y j) (e : i < j) : At v (x-y) i := by
  unfold At at *
  rw [v.map_sub_eq_of_lt_left (lt_of_le_of_lt h' (by rw [h,exp_lt_exp]; omega)),h]
theorem get (v : Val) (hx : x ≠ 0) : ∃ i : ℤ, At v x i :=
  ⟨-WithZero.log (v x), by simp [At, hx]⟩
end At
namespace Dv
variable {v : Val} {x y : K} {i j : ℤ}

lemma weaken (h : Dv v x i) (e : j ≤ i) : Dv v x j :=
  le_trans h (exp_le_exp.mpr (neg_le_neg e))
lemma add (h : Dv v x i) (g : Dv v y i) : Dv v (x+y) i :=
  (v.map_add x y).trans (max_le h g)
lemma sub (h : Dv v x i) (g : Dv v y i) : Dv v (x-y) i :=
  (v.map_sub x y).trans (max_le h g)
lemma mul (h : Dv v x i) (g : Dv v y j) : Dv v (x*y) (i+j) := by
  unfold Dv
  rw [map_mul, neg_add, exp_add]
  exact mul_le_mul' h g
lemma pow (h : Dv v x i) (m : ℕ) : Dv v (x^m) (m*i) := by
  unfold Dv
  rw [map_pow,← mul_neg,← nsmul_eq_mul,exp_nsmul]
  exact pow_le_pow_left₀ zero_le h _
lemma up (h : Dv v x i) (hn : ¬At v x i) : Dv v x (i+1) := by
  by_cases hx : x = 0
  · simp [Dv,hx]
  obtain ⟨n,H⟩ := At.get v hx
  exact H.ge (by have := H.of_ge h; have : n ≠ i := fun e => hn (e ▸ H); omega)
end Dv

abbrev R := 𝓞 K
abbrev co := algebraMap R K
def place {p : R} (hp : Prime p) : HeightOneSpectrum R :=
  ⟨Ideal.span {p}, (Ideal.span_singleton_prime hp.ne_zero).mpr hp, by simp [hp.ne_zero]⟩
def vP {p : R} (hp : Prime p) : Val := (place hp).valuation K
lemma vP_self {p : R} (hp : Prime p) : At (vP hp) (co p) 1 := by
  unfold At vP co
  rw [HeightOneSpectrum.valuation_of_algebraMap, (place hp).intValuation_singleton hp.ne_zero rfl]
lemma vP_dv {p : R} (hp : Prime p) (x : R) : Dv (vP hp) (co x) 0 := by
  simpa [Dv, vP, co] using (place hp).valuation_le_one (K := K) x
lemma vP_unit {p : R} (hp : Prime p) {x : R} : At (vP hp) (co x) 0 ↔ ¬p ∣ x := by
  simp only [At, vP, co, neg_zero, exp_zero, HeightOneSpectrum.valuation_eq_one_iff_notMem]
  exact not_congr Ideal.mem_span_singleton

def Supported (d : R) (x : K) : Prop :=
  ∀ (p : R) (hp : Prime p), ¬p ∣ d → ∀ n, At (vP hp) x n → Even n

lemma Supported.mul {d : R} {x y : K} (hx : Supported d x) (hy : Supported d y) :
    Supported d (x*y) := by
  intro p hp hd n hn
  obtain ⟨i,hi⟩ := At.get (vP hp) (left_ne_zero_of_mul hn.nz)
  obtain ⟨j,hj⟩ := At.get (vP hp) (right_ne_zero_of_mul hn.nz)
  rw [hn.uniq (hi.mul hj)]
  exact (hx p hp hd i hi).add (hy p hp hd j hj)

lemma Supported.sq (d : R) (x : K) : Supported d (x^2) := by
  intro p hp hd n hn
  obtain ⟨i,hi⟩ := At.get (vP hp) (x := x) (by intro e; apply hn.nz; simp [e])
  rw [hn.uniq (hi.pow 2)]
  exact ⟨i,by simp [two_mul]⟩

lemma Supported.factor {d x y : R} (h : Supported d (co (x*y)))
    (hc : IsRelPrime x y) : Supported d (co x) := by
  rw [map_mul] at h
  intro p hp hd n hn
  by_cases hy : p ∣ y
  · rw [hn.uniq ((vP_unit hp).mpr (fun hx => hp.not_isUnit (hc hx hy)))]
    exact ⟨0, by simp⟩
  · simpa using h p hp hd _ (hn.mul ((vP_unit hp).mpr hy))

/- Supported d 表示在不整除 d 的素元处赋值均为偶数。利用唯一分解抽出平方因子。 -/

def Rep (c : R) (x : K) := ∃ (u : R) (_ : IsUnit u) (i j k : ℕ) (w : K),
  x = co u * co A ^ i * co B ^ j * co c ^ k * w^2

lemma Rep.mul {c : R} {x y : K} (hx : Rep c x) (hy : Rep c y) : Rep c (x*y) := by
  obtain ⟨u,hu,i,j,k,w,rfl⟩ := hx
  obtain ⟨v,hv,l,m,n,z,rfl⟩ := hy
  refine ⟨u*v,hu.mul hv,i+l,j+m,k+n,w*z,?_⟩
  rw [map_mul, pow_add,pow_add,pow_add]
  ring

lemma Rep.sq (c : R) (x : K) : Rep c (x^2) := by
  exact ⟨1,isUnit_one,0,0,0,x,by simp⟩

lemma Rep.unit (c : R) {x : R} (hx : IsUnit x) : Rep c (co x) :=
  ⟨x,hx,0,0,0,1,by simp⟩

lemma Rep.prime {c p : R} (hc : Prime c) (hp : Prime p) (h : p ∣ A*B*c) :
    Rep c (co p) := by
  rcases hp.dvd_or_dvd h with h|h
  · rcases hp.dvd_or_dvd h with h|h
    · obtain ⟨u,e⟩ := (hp.associated_of_dvd pA h).symm
      exact ⟨u,u.isUnit,1,0,0,1,by rw [← e,map_mul]; simp [mul_comm]⟩
    · obtain ⟨u,e⟩ := (hp.associated_of_dvd pB h).symm
      exact ⟨u,u.isUnit,0,1,0,1,by rw [← e,map_mul]; simp [mul_comm]⟩
  · obtain ⟨u,e⟩ := (hp.associated_of_dvd hc h).symm
    exact ⟨u,u.isUnit,0,0,1,1,by rw [← e,map_mul]; simp [mul_comm]⟩

lemma Supported.repO {c : R} (hc : Prime c) (x : R)
    (h : Supported (A*B*c) (co x)) : Rep c (co x) := by
  induction x using UniqueFactorizationMonoid.induction_on_coprime with
  | h0 => exact ⟨1,isUnit_one,0,0,0,0,by simp⟩
  | h1 hu => exact Rep.unit _ hu
  | @hpr p i hp =>
    rw [map_pow] at h ⊢
    by_cases hd : p ∣ A*B*c
    · clear h
      induction i with
      | zero => exact ⟨1,isUnit_one,0,0,0,1,by simp⟩
      | succ i ih => rw [pow_succ]; exact ih.mul (Rep.prime hc hp hd)
    have hi : Even (i : ℤ) := by simpa using h p hp hd _ ((vP_self hp).pow i)
    obtain ⟨n,e⟩ := hi
    rw [show i = n.toNat*2 by omega, pow_mul]; exact Rep.sq _ _
  | @hcp x y hxy ihx ihy =>
    have hx := ihx (h.factor hxy)
    rw [mul_comm x y] at h
    rw [map_mul]
    exact hx.mul (ihy (h.factor hxy.symm))

lemma Supported.rep {c : R} (hc : Prime c) {x : K}
    (h : Supported (A*B*c) x) : Rep c x := by
  obtain ⟨r,s,hs,e⟩ := IsFractionRing.div_surjective R x
  change co r / co s = x at e
  have hs0 : co s ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs
  have hr : Supported (A*B*c) (co (r*s)) := by
    rw [map_mul,(div_eq_iff hs0).mp e]
    convert h.mul (Supported.sq _ (co s)) using 1
    ring
  convert (hr.repO hc _).mul (Rep.sq c (co s)⁻¹) using 1
  rw [map_mul, ← e]
  field_simp

def va : Val := vP pA
def vb : Val := vP pB

def b : K := 1-a
def u : K := 1-a-a^2
@[simp] lemma coA : co A = a := rfl
@[simp] lemma coB : co B = b := by rw [B, map_sub,map_one]; rfl
@[simp] lemma coU : co U = u := by rw [U,map_sub,map_sub,map_pow,map_one]; rfl

lemma va_a : At va a 1 := vP_self pA
lemma vb_b : At vb b 1 := vP_self pB
lemma va_b : At va b 0 := (At.one va).sub (va_a.ge le_rfl) (by decide)
lemma vb_a : At vb a 0 := by
  rw [show a = 1-b by unfold b; ring]
  exact (At.one vb).sub (vb_b.ge le_rfl) (by decide)
lemma v_unit {p : R} (hp : Prime p) {z : R} (hz : IsUnit z) : At (vP hp) (co z) 0 :=
  (vP_unit hp).mpr (fun h => hp.not_isUnit (isUnit_of_dvd_unit h hz))
lemma va_u : At va u 0 := by rw [← coU]; exact v_unit pA U_unit
lemma vb_u : At vb u 0 := by rw [← coU]; exact v_unit pB U_unit
lemma afac : 2 = a * b^2 * (-u) := by
  have h := B_fac
  rw [B_fac'] at h
  apply_fun co at h
  simp only [map_mul, map_neg, map_ofNat, coU, coB, coA] at h
  rw [← h]; ring
lemma va2 : At va 2 1 := by
  rw [afac]; exact (va_a.mul (va_b.pow 2)).mul va_u.neg
lemma vb2 : At vb 2 2 := by
  rw [afac]; exact (vb_a.mul (vb_b.pow 2)).mul vb_u.neg

lemma same_residue {p : R} (hp : Prime p) (hn : (Algebra.norm ℤ p).natAbs = 2)
    {x : K} (hx : At (vP hp) x 0) : Dv (vP hp) (x-1) 1 := by
  let I := Ideal.span {p}
  have hi : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hi.ne_top
  have hcard : Nat.card (R ⧸ I) = 2 := by
    change Ideal.absNorm I = _
    rw [Ideal.absNorm_span_singleton,hn]
  have hu := (Nat.card_eq_two_iff' (0 : R ⧸ I)).mp hcard
  have hle : (place hp).valuation K x ≤ 1 := by
    change vP hp x ≤ 1; simpa [At] using le_of_eq (show vP hp x = exp (- (0:ℤ)) from hx)
  obtain ⟨n,d,h⟩ := (place hp).exists_primeCompl_mul_eq_of_integer x hle
  have hd : At (vP hp) (co d.val) 0 := (vP_unit hp).mpr fun he =>
    d.property (Ideal.mem_span_singleton.mpr he)
  have hn' := hx.mul hd
  change x * co d.val = co n at h
  rw [h] at hn'
  have eq : Ideal.Quotient.mk I n = Ideal.Quotient.mk I d.val := by
    apply hu.unique
    · exact fun hq => (vP_unit hp).mp hn' (Ideal.mem_span_singleton.mp
        (Ideal.Quotient.eq_zero_iff_mem.mp hq))
    · exact fun hq => d.property (Ideal.Quotient.eq_zero_iff_mem.mp hq)
  have hm : n-d.val ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub,eq,sub_self])
  obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp hm
  have hh := (vP_self hp).ge le_rfl |>.mul (vP_dv hp w)
  rw [← map_mul,← hw,map_sub,← h,← sub_one_mul] at hh
  unfold Dv at *
  rw [map_mul,show vP hp (co d.val) = 1 from hd, mul_one] at hh
  exact hh

lemma resA {x : K} (hx : At va x 0) : Dv va (x-1) 1 :=
  same_residue pA (by rw [normsO.1]; decide) hx

lemma resB {x : K} (hx : At vb x 0) : Dv vb (x-1) 1 :=
  same_residue pB (by rw [normsO.2.1]; decide) hx

/- b 处的剩余域是二元域。局部单位的平方模 b⁵ 只能等于 1 或 a²。 -/

lemma Dv.div {v : Val} {x y : K} {i j : ℤ} (h : Dv v x i) (hy : At v y j) :
    Dv v (x/y) (i-j) := by
  unfold Dv
  unfold At at hy
  rw [map_div₀,hy, neg_sub', exp_sub]
  exact div_le_div_of_nonneg_right h zero_le

lemma Dv.poly (x y z : ℤ) : Dv vb (x+y*a+z*a^2) 0 := by
  have h := vP_dv pB ((x : R)+y*A+z*A^2)
  rw [map_add,map_add,map_mul,map_mul,map_pow,map_intCast,map_intCast,map_intCast,coA] at h
  exact h

lemma evalB {x : K} {m : ℕ} (i j k : ℤ) (h : x = b^m*(1+b*(i+j*a+k*a^2))) :
    At vb x m := by
  rw [h]
  have H := (At.one vb).add ((vb_b.ge le_rfl).mul (Dv.poly i j k)) (by decide)
  simpa using (vb_b.pow m).mul H

lemma Dv.bump {x y : K} {i : ℤ} (hx : At vb x i) (hy : At vb y i) :
    Dv vb (x-y) (i+1) := by
  have h : At vb (x/y) 0 := by simpa using hx.div hy
  have hh := (resB h).mul (hy.ge le_rfl)
  rw [sub_mul,div_mul_cancel₀ _ hy.nz,one_mul] at hh
  exact hh.weaken (by omega)

lemma sqres {x : K} (hx : At vb x 0) :
    Dv vb (x^2-1) 5 ∨ Dv vb (x^2-a^2) 5 := by
  have aux : ∀ y : K, At vb y 0 → Dv vb (x-y) 2 → Dv vb (x^2-y^2) 5 := by
    intro y hy h
    have hh := vb2.mul hy
    have hg : Dv vb (x+y) 2 := by
      rw [show x+y = x-y+2*y by ring]; exact h.add (hh.ge (by norm_num))
    rw [sq_sub_sq]
    by_cases he : At vb (x-y) 2
    · have hv := Dv.bump he (show At vb (-(2*y)) 2 from hh.neg)
      rw [show x-y- -(2*y) = x+y by ring] at hv
      exact hv.mul h
    · exact hg.mul (h.up he)
  by_cases h : At vb (x-1) 1
  · right
    apply aux _ vb_a
    have hh := Dv.bump h vb_b.neg
    rwa [show x-1- -b = x-a by unfold b; ring] at hh
  · left
    simpa using aux 1 (At.one vb) ((resB hx).up h)

lemma not_close {x w : K} (hx : At vb x 0) (hw : Dv vb (x*w^2-1) 5)
    (h1 : ¬ Dv vb (x-1) 5) (h2 : ¬ Dv vb (x-a^2) 5) : False := by
  have hh := (At.one vb).add hw (by decide)
  rw [add_sub_cancel] at hh
  obtain ⟨n,hn⟩ := At.get vb (x := w) (by intro e; apply hh.nz; simp [e])
  have h := hh.uniq (hx.mul (hn.pow 2))
  have he : At vb (1/w) 0 := by
    convert (At.one vb).div hn using 1; omega
  have hc : Dv vb (x - (1/w)^2) 5 := by
    rw [show x - (1/w)^2 = (x*w^2-1)/w^2 by have := hn.nz; field_simp]
    exact (hw.div (hn.pow 2)).weaken (by omega)
  rcases sqres he with h'|h'
  · apply h1; simpa using hc.add h'
  · apply h2; simpa using hc.add h'

/- 逐一排除其余平方类。每个赋值通过显式写成 b 的幂乘以局部单位来验证。 -/
lemma test00 : ¬Dv vb (-1-1) 5 := by
  have h : At vb (-1-1) 2 := by
    apply evalB (m := 2) (1) (1) (0); norm_num [b]; linear_combination (a-2) * aeq
  intro g; have := h.of_ge g; omega
lemma test01 : ¬Dv vb (-1-a^2) 5 := by
  have h : At vb (-1-a^2) 3 := by
    apply evalB (m := 3) (-2) (-1) (0); norm_num [b]; linear_combination (a^2-2*a) * aeq
  intro g; have := h.of_ge g; omega
lemma test10 : ¬Dv vb (u-1) 5 := by
  have h : At vb (u-1) 1 := by
    apply evalB (m := 1) (1) (1) (0); norm_num [b,u]; linear_combination (-1) * aeq
  intro g; have := h.of_ge g; omega
lemma test11 : ¬Dv vb (u-a^2) 5 := by
  have h : At vb (u-a^2) 1 := by
    apply evalB (m := 1) (0) (2) (1); norm_num [b,u]; linear_combination (-a) * aeq
  intro g; have := h.of_ge g; omega
lemma test20 : ¬Dv vb (-u-1) 5 := by
  have h : At vb (-u-1) 1 := by
    apply evalB (m := 1) (1) (-2) (-2); norm_num [b,u]; linear_combination (2*a-2) * aeq
  intro g; have := h.of_ge g; omega
lemma test21 : ¬Dv vb (-u-a^2) 5 := by
  have h : At vb (-u-a^2) 1 := by
    apply evalB (m := 1) (0) (-1) (-1); norm_num [b,u]; linear_combination (a-1) * aeq
  intro g; have := h.of_ge g; omega
lemma test30 : ¬Dv vb (a-1) 5 := by
  have h : At vb (a-1) 1 := by
    apply evalB (m := 1) (0) (-1) (-1); norm_num [b]; linear_combination (a-1) * aeq
  intro g; have := h.of_ge g; omega
lemma test31 : ¬Dv vb (a-a^2) 5 := by
  have h : At vb (a-a^2) 1 := by
    apply evalB (m := 1) (-1) (0) (0); norm_num [b]; linear_combination (0) * aeq
  intro g; have := h.of_ge g; omega
lemma test40 : ¬Dv vb (-a-1) 5 := by
  have h : At vb (-a-1) 1 := by
    apply evalB (m := 1) (2) (0) (-1); norm_num [b]; linear_combination (a-2) * aeq
  intro g; have := h.of_ge g; omega
lemma test41 : ¬Dv vb (-a-a^2) 5 := by
  have h : At vb (-a-a^2) 1 := by
    apply evalB (m := 1) (1) (1) (0); norm_num [b]; linear_combination (-1) * aeq
  intro g; have := h.of_ge g; omega
lemma test50 : ¬Dv vb (u*a-1) 5 := by
  have h : At vb (u*a-1) 2 := by
    apply evalB (m := 2) (-2) (-1) (0); norm_num [b,u]; linear_combination (-a) * aeq
  intro g; have := h.of_ge g; omega
lemma test51 : ¬Dv vb (u*a-a^2) 5 := by
  have h : At vb (u*a-a^2) 4 := by
    apply evalB (m := 4) (5) (-1) (-3); norm_num [b,u]; linear_combination (-3*a^4+14*a^3-23*a^2+14*a-3) * aeq
  intro g; have := h.of_ge g; omega
lemma test60 : ¬Dv vb (-u*a-1) 5 := by
  have h : At vb (-u*a-1) 3 := by
    apply evalB (m := 3) (-2) (2) (2); norm_num [b,u]; linear_combination (-2*a^3+6*a^2-4*a) * aeq
  intro g; have := h.of_ge g; omega
lemma test61 : ¬Dv vb (-u*a-a^2) 5 := by
  have h : At vb (-u*a-a^2) 2 := by
    apply evalB (m := 2) (1) (1) (0); norm_num [b,u]; linear_combination (a-1) * aeq
  intro g; have := h.of_ge g; omega

/- 由 Dirichlet 单位定理，单位模平方至多有四类。上面的局部检验区分了这四类。 -/

theorem fund : ∃ g : K, ∀ x : R, IsUnit x →
    ∃ s w : K, (s = 1 ∨ s = -1 ∨ s = g ∨ s = -g) ∧ co x = s*w^2 := by
  have hr : NumberField.Units.rank K = 1 := by
    have hh := card_add_two_mul_card_eq_rank K
    rw [rank,ncomplex] at hh
    rw [NumberField.Units.rank, card_eq_nrRealPlaces_add_nrComplexPlaces,ncomplex]
    omega
  let i : Fin (NumberField.Units.rank K) := ⟨0,by omega⟩
  let v := NumberField.Units.fundSystem K i
  refine ⟨co v.val, ?_⟩
  rintro _ ⟨x,rfl⟩
  obtain ⟨⟨s,f⟩,e⟩ := (NumberField.Units.exist_unique_eq_mul_prod K x).exists
  dsimp only at e
  rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _) (fun j _ h =>
    False.elim (h (Fin.ext (by have := j.isLt; have := i.isLt; omega))))] at e
  change x = s.val * v ^ f i at e
  rw [e, Units.val_mul, map_mul]
  have hs : co s.val.val = 1 ∨ co s.val.val = -1 := by
    rcases NumberField.Units.torsion_eq_one_or_neg_one_of_odd_finrank
        (K := K) (by rw [rank]; decide) s with h|h <;> rw [h] <;> simp
  have he : co (v ^ f i).val = co v.val ^ f i := NumberField.Units.coe_zpow _ _
  rw [he]
  rcases Int.even_or_odd (f i) with ⟨k,hk⟩|⟨k,hk⟩
  · refine ⟨_,co v.val ^ k, hs.imp_right Or.inl, ?_⟩
    rw [hk, zpow_add₀ (show co v.val ≠ 0 from NumberField.Units.coe_ne_zero v),sq]
  · refine ⟨co s.val.val * co v.val,co v.val ^ k,?_,?_⟩
    · rcases hs with h|h <;> simp [h]
    · rw [hk,zpow_add₀ (show co v.val ≠ 0 from NumberField.Units.coe_ne_zero v),
        two_mul, zpow_add₀ (show co v.val ≠ 0 from NumberField.Units.coe_ne_zero v), zpow_one]
      ring

lemma units (x : R) (hx : IsUnit x) :
    ∃ s w : K, (s = 1 ∨ s = -1 ∨ s = u ∨ s = -u) ∧ co x = s*w^2 := by
  obtain ⟨g,hg⟩ := fund
  obtain ⟨t,z,ht,he⟩ := hg U U_unit
  rw [coU] at he
  have hn : z ≠ 0 := by intro e; apply vb_u.nz; rw [he,e]; ring
  have he' : Dv vb (u*(1/z)^2-t) 5 := by rw [he]; field_simp; simp [Dv]
  have ht' : g = u * (1/z)^2 ∨ g = -u * (1/z)^2 := by
    rcases ht with rfl|rfl|rfl|rfl
    · exact (not_close vb_u he' test10 test11).elim
    · exfalso
      apply not_close vb_u.neg (w := 1/z) _ test20 test21
      rw [he]; field_simp; simp [Dv]
    · left; rw [he]; field_simp
    · right; rw [he]; field_simp
  obtain ⟨s,w,hs,h⟩ := hg x hx
  rcases hs with rfl|rfl|rfl|rfl
  · exact ⟨1,w,Or.inl rfl,h⟩
  · exact ⟨-1,w,Or.inr (Or.inl rfl),h⟩
  · rcases ht' with e|e
    · exact ⟨u,w/z,by simp,by rw [h,e]; ring⟩
    · exact ⟨-u,w/z,by simp,by rw [h,e]; ring⟩
  · rcases ht' with e|e
    · exact ⟨-u,w/z,by simp,by rw [h,e]; ring⟩
    · exact ⟨u,w/z,by simp,by rw [h,e]; ring⟩

def Sq (x : K) := ∃ z : K, x = z^2

lemma Sq.mul {x y : K} (h : Sq x) (g : Sq y) : Sq (x*y) := by
  obtain ⟨z,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  exact ⟨z*w,by ring⟩

lemma Sq.div {x y : K} (h : Sq x) (g : Sq y) : Sq (x/y) := by
  obtain ⟨z,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  exact ⟨z/w,by ring⟩

lemma Sq.sq (x : K) : Sq (x^2) := ⟨x,rfl⟩
lemma sq_pow (x : K) (i : ℕ) : ∃ y, (y = 1 ∨ y = x) ∧ Sq (x^i/y) ∧
    ∃ z, x^i = y*z^2 := by
  rcases Nat.even_or_odd i with ⟨j,rfl⟩|⟨j,rfl⟩
  · refine ⟨1,Or.inl rfl,⟨x^j, by rw [pow_add]; ring⟩, x^j, by rw [pow_add]; ring⟩
  · refine ⟨x,Or.inr rfl,?_,x^j,by rw [pow_succ, mul_comm 2,pow_mul]; ring⟩
    by_cases h : x = 0
    · exact ⟨0,by simp [h]⟩
    · exact ⟨x^j, by rw [pow_succ, mul_div_cancel_right₀ _ h, mul_comm 2,pow_mul]⟩

lemma Rep.close {x : K} (hr : Rep A x) (hx : Dv vb (x-1) 5) : Sq x := by
  have hv := (At.one vb).add hx (by decide)
  rw [add_sub_cancel] at hv
  obtain ⟨r,hr,i,j,k,w,h⟩ := hr
  have hw : w ≠ 0 := by intro e; apply hv.nz; rw [h,e]; ring
  obtain ⟨m,hm⟩ := At.get vb hw
  have e := ((((v_unit pB hr).mul (vb_a.pow i)).mul (vb_b.pow j)).mul (vb_a.pow k)).mul (hm.pow 2)
  rw [coA,coB] at h
  have hj := hv.uniq (show At vb x (0 + i*0 + j*1 + k*0 + (2:ℕ)*m) by rw [h]; exact e)
  obtain ⟨s,z,hs,hz⟩ := units r hr
  obtain ⟨q,hq,_,t,ht⟩ := sq_pow a (i+k)
  have he : x = s*q*(z*t*b^(-m).toNat*w)^2 := by
    have he' : b^j = (b^(-m).toNat)^2 := by rw [← pow_mul]; congr 1; omega
    rw [h,hz,he',show s*z^2*a^i*(b^(-m).toNat)^2*a^k*w^2 =
        s*a^(i+k)*(z*b^(-m).toNat*w)^2 by rw [pow_add];ring,ht]
    ring
  generalize z*t*b^(-m).toNat*w = l at he
  rw [he] at hx ⊢
  rcases hq with rfl|rfl
  · rw [mul_one] at hx ⊢
    rcases hs with rfl|rfl|rfl|rfl
    · exact ⟨l,by ring⟩
    · exact (not_close (At.one vb).neg hx test00 test01).elim
    · exact (not_close vb_u hx test10 test11).elim
    · exact (not_close vb_u.neg hx test20 test21).elim
  · rcases hs with rfl|rfl|rfl|rfl
    · rw [one_mul] at hx; exact (not_close vb_a hx test30 test31).elim
    · rw [neg_one_mul] at hx; exact (not_close vb_a.neg hx test40 test41).elim
    · exact (not_close (vb_u.mul vb_a) hx test50 test51).elim
    · exact (not_close (vb_u.neg.mul vb_a) hx test60 test61).elim

lemma Supported.weaken {d e : R} {x : K} (h : Supported d x)
    (hde : ∀ p : R, Prime p → p ∣ d → p ∣ e) : Supported e x :=
  fun p hp he => h p hp (mt (hde p hp) he)

lemma Supported.div {d : R} {x y : K} (hx : Supported d x) (hy : Supported d y) :
    Supported d (x/y) := by
  intro p hp hd n hn
  obtain ⟨i,hi⟩ := At.get (vP hp) (x := x) (by intro h; apply hn.nz; simp [h])
  obtain ⟨j,hj⟩ := At.get (vP hp) (x := y) (by intro h; apply hn.nz; simp [h])
  rw [hn.uniq (hi.div hj)]
  exact (hx p hp hd i hi).sub (hy p hp hd j hj)

lemma sup_unit {x : R} (h : IsUnit x) (d : R) : Supported d (co x) := by
  intro p hp hd n hn
  rw [hn.uniq (v_unit hp h)]
  exact ⟨0,by simp⟩

lemma sup_self (x : R) : Supported x (co x) := by
  intro p hp hd n hn
  rw [hn.uniq ((vP_unit hp).mpr hd)]
  exact ⟨0,by simp⟩

lemma sup_A : Supported (A*B) a := (sup_self A).weaken (fun _ _ h => dvd_mul_of_dvd_left h _)
lemma sup_B : Supported (A*B) b :=
  coB ▸ (sup_self B).weaken (e := A*B) (fun _ _ h => dvd_mul_of_dvd_right h _)
lemma sup_u : Supported (A*B) u := by rw [← coU]; exact sup_unit U_unit _
lemma sup_neg : Supported (A*B) (-1) := by simpa using sup_unit (show IsUnit (-1 : R) by simp) (A*B)

lemma Supported.close {x : K} (h : Supported (A*B) x) (hx : Dv vb (x-1) 5) : Sq x :=
  ((h.weaken (e := A*B*A) (fun _ _ g => dvd_mul_of_dvd_left g _)).rep pA).close hx

lemma Supported.cases {x : K} {c : R} (hc : Prime c) (h : Supported (A*B*c) x) :
    Supported (A*B) x ∨ Supported (A*B) (x/co c) := by
  obtain ⟨r,hr,i,j,k,w,rfl⟩ := h.rep hc
  obtain ⟨q,hq,_,t,ht⟩ := sq_pow (co c) k
  have pow_aux {z : K} (hz : Supported (A*B) z) (m : ℕ) : Supported (A*B) (z^m) := by
    induction m with
    | zero => simpa using (Supported.sq (A*B) 1)
    | succ m ih => rw [pow_succ]; exact ih.mul hz
  have he := (((sup_unit hr _).mul (pow_aux sup_A i)).mul (pow_aux sup_B j)).mul
      (Supported.sq _ (t*w))
  rw [ht, coA, coB]
  rcases hq with rfl|rfl
  · left; convert he using 1; ring
  · right
    have hn : co c ≠ 0 := (vP_self hc).nz
    convert he using 1
    field_simp

lemma Supported.closeAt {x y : K} {n : ℤ} (h : Supported (A*B) x)
    (hy : Supported (A*B) y) (ey : At vb y n) (hx : Dv vb (x-y) (n+5)) : Sq (x/y) := by
  apply (h.div hy).close
  rw [div_sub_one ey.nz]
  exact (hx.div ey).weaken (by omega)

lemma At.diff {v : Val} {x y : K} {i j : ℤ} (hx : At v x i)
    (hy : At v y j) (h : i < j) : At v (x-y) i := hx.sub (hy.ge le_rfl) h

lemma At.square {v : Val} {x : K} {i : ℤ} (h : At v x i) (hx : Sq x) : Even i := by
  obtain ⟨y,rfl⟩ := hx
  obtain ⟨j,hj⟩ := At.get v (x := y) (by intro e; apply h.nz; simp [e])
  rw [h.uniq (hj.pow 2)]
  exact ⟨j,by simp [two_mul]⟩

lemma other_support {d : R} {x y z : K} (hm : x*y = z^2)
    (g : ∀ (p : R) (hp : Prime p), ¬p ∣ d → ∀ n, At (vP hp) x n →
      ¬Even n → ∃ m, At (vP hp) y m ∧ Even m) : Supported d x := by
  intro p hp hd n hn
  by_contra he
  obtain ⟨m,hy,hme⟩ := g p hp hd n hn he
  have ht := (hn.mul hy).square ⟨_,hm⟩
  exact he (by simpa using ht.sub hme)

/- 四次方程 s² = 1 + cf·h² + cg·h⁴ 对应椭圆曲线 Y² = X(X² + cf·X + cg)。 -/

lemma Supported.pow {d : R} {x : K} (h : Supported d x) (n : ℕ) :
    Supported d (x^n) := by
  induction n with
  | zero => simpa using Supported.sq d 1
  | succ n ih => rw [pow_succ]; exact ih.mul h

lemma curve_support {d : R} {x z r f g : K}
    (e : x * (r * (x^2 + f*x + g)) = z^2)
    (hf : ∀ p : R, ∀ hp : Prime p, Dv (vP hp) f 0)
    (hu : ∀ p : R, ∀ hp : Prime p, ¬p ∣ d → At (vP hp) r 0 ∧ At (vP hp) g 0) :
    Supported d x := by
  apply other_support e
  intro p hp hd n hx hn
  obtain ⟨hr,hg⟩ := hu p hp hd
  have h := (hf p hp).mul (hx.ge le_rfl)
  have hh := hx.pow 2
  rcases lt_trichotomy n 0 with hneg|rfl|hpos
  · exact ⟨_,hr.mul ((hh.add h (by omega)).add (hg.ge le_rfl) (by omega)),
      ⟨n,by simp [two_mul]⟩⟩
  · exact (hn ⟨0,by simp⟩).elim
  · rw [add_comm (x^2 + _)]
    exact ⟨_,hr.mul (hg.add ((hh.ge (show 1 ≤ _ by omega)).add
      (h.weaken (by omega))) (by decide)),⟨0,by simp⟩⟩

lemma vP_two {p : R} (hp : Prime p) (hd : ¬p ∣ A*B) : At (vP hp) 2 0 := by
  have ha := (vP_unit hp).mpr (show ¬p ∣ A from fun h => hd (dvd_mul_of_dvd_left h _))
  have hb := (vP_unit hp).mpr (show ¬p ∣ B from fun h => hd (dvd_mul_of_dvd_right h _))
  rw [afac,← coA,← coB,← coU]
  exact (ha.mul (hb.pow 2)).mul (v_unit hp U_unit).neg

def w : K := a^2 - 1
def c : K := 4 - 3*a^2

lemma we : w = b^2*u := by
  unfold w b u
  linear_combination (a-1)*aeq

lemma ce : c = a^3 * co C := by
  unfold C c
  rw [map_sub,map_sub,map_pow,map_ofNat,coA]
  linear_combination (-a^2+a+2)*aeq

lemma va_w : At va w 0 := by rw [we]; exact (va_b.pow 2).mul va_u
lemma vb_w : At vb w 2 := by rw [we]; exact (vb_b.pow 2).mul vb_u
lemma vb_c : At vb c 0 := by
  have h : At vb (3:K) 0 := by
    rw [show (3:K) = 1+2 by norm_num]; exact (At.one vb).add (vb2.ge le_rfl) (by decide)
  rw [c, ← neg_sub]
  exact ((h.mul (vb_a.pow 2)).diff (show At vb (4:K) 4 by
    rw [show (4:K) = 2^2 by norm_num]; exact vb2.pow 2) (by decide)).neg

def delta (j : Bool) : K := if j then 2*b else -2*a
def cf (j : Bool) := delta j * a
def cg (j : Bool) := delta j ^2 * w
def cd (j : Bool) := delta j ^2 * c

lemma cd_eq (j : Bool) : cd j = cf j ^ 2 - 4*cg j := by
  unfold cd cf cg c w
  ring

lemma delta_at (j : Bool) {p : R} (hp : Prime p) (hd : ¬p ∣ A*B) : At (vP hp) (delta j) 0 := by
  have ha := (vP_unit hp).mpr (show ¬p ∣ A from fun h => hd (dvd_mul_of_dvd_left h _))
  have hb := (vP_unit hp).mpr (show ¬p ∣ B from fun h => hd (dvd_mul_of_dvd_right h _))
  rw [coA] at ha
  rw [coB] at hb
  cases j
  · exact (vP_two hp hd).neg.mul ha
  · exact (vP_two hp hd).mul hb

lemma cf_int (j : Bool) (p : R) (hp : Prime p) : Dv (vP hp) (cf j) 0 := by
  cases j
  · have h := vP_dv hp (-2*A*A)
    rw [map_mul,map_mul,map_neg,map_ofNat,coA] at h
    exact h
  · have h := vP_dv hp (2*B*A)
    rw [map_mul,map_mul,map_ofNat,coA,coB] at h
    exact h

def EC (j : Bool) (x : K) := Sq (x*(x^2+cf j*x+cg j))

lemma EC.sup {j : Bool} {x : K} (h : EC j x) : Supported (A*B) x := by
  obtain ⟨z,hz⟩ := h
  apply curve_support (r := 1) (g := cg j) (z := z) (by simpa using hz) (cf_int j)
  intro p hp hd
  have hb := (vP_unit hp).mpr (show ¬p ∣ B from fun h => hd (dvd_mul_of_dvd_right h _))
  rw [coB] at hb
  rw [cg, we, ← coU]
  exact ⟨At.one _, ((delta_at j hp hd).pow 2).mul ((hb.pow 2).mul (v_unit hp U_unit))⟩

lemma dual_sup {j : Bool} {x t : K} (h : x*(x^2+ -2*cf j*x+cd j) = t^2) :
    Supported (A*B*C) x := by
  refine curve_support (r := 1) (g := cd j) (z := t) (f := -2*cf j)
    (by rw [one_mul]; exact h) ?_ ?_
  · intro p hp
    have h0 := vP_dv hp (-2)
    rw [map_neg,map_ofNat] at h0
    exact h0.mul (cf_int j p hp)
  · intro p hp hd
    have hd' : ¬p ∣ A*B := fun h => hd (dvd_mul_of_dvd_left h _)
    have ha := (vP_unit hp).mpr (show ¬p ∣ A from fun h => hd' (dvd_mul_of_dvd_left h _))
    have hc := (vP_unit hp).mpr (show ¬p ∣ C from fun h => hd (dvd_mul_of_dvd_right h _))
    rw [coA] at ha
    rw [cd,ce]
    exact ⟨At.one _, ((delta_at j hp hd').pow 2).mul ((ha.pow 3).mul hc)⟩

lemma dual_sq {x : K} (h : Supported (A*B*C) x) (hx : Dv vb (x-1) 5) :
    Sq x ∨ Sq (x/c) := by
  rcases h.cases pC with h|h
  · exact Or.inl (h.close hx)
  · right
    have hh : Supported (A*B) (x/c) := by
      convert h.div (sup_A.pow 3) using 1
      rw [ce]; ring
    have hd : Dv vb (c-a^2) 5 := by
      rw [show c-a^2 = -(2^2*w) by unfold c w;ring]
      exact ((vb2.pow 2).mul vb_w).neg.ge (by decide)
    have hc : Dv vb (a^2*x-c) 5 := by
      rw [show a^2*x-c=a^2*(x-1)-(c-a^2) by ring]
      exact (((vb_a.pow 2).ge (show 0 ≤ _ by decide)).mul hx).sub hd
    have hg := ((sup_A.pow 2).mul hh).close (by
      rw [← mul_div_assoc, div_sub_one vb_c.nz]
      exact (hc.div vb_c).weaken (by decide))
    convert hg.div (Sq.sq a) using 1
    have := vb_a.nz
    field_simp

lemma vb_d (j : Bool) : At vb (delta j) (if j then 3 else 2) := by
  cases j
  · exact vb2.neg.mul vb_a
  · exact vb2.mul vb_b
lemma va_d (j : Bool) : At va (delta j) (if j then 1 else 2) := by
  cases j
  · exact va2.neg.mul va_a
  · exact va2.mul va_b

/- 当 v_b(h) ≥ 2 时，先在对偶曲线上判别平方类，再解出倍点公式的一个原像。 -/

lemma choose_unit {x y : K} (hs : At vb (x+y) 0)
    (hp : Dv vb (x*y) 4) : At vb x 0 ∨ At vb y 0 := by
  by_cases hx : x = 0
  · right; simpa [hx] using hs
  by_cases hy : y = 0
  · left; simpa [hy] using hs
  obtain ⟨i,hi⟩ := At.get vb hx
  obtain ⟨j,hj⟩ := At.get vb hy
  have h := (hi.mul hj).of_ge hp
  rcases lt_trichotomy i j with e|e|e
  · left; rwa [hs.uniq (hi.add (hj.ge le_rfl) e)]
  · have := hs.of_ge ((hi.ge (show 1 ≤ i by omega)).add (hj.ge (by omega))); omega
  · rw [add_comm] at hs
    right; rwa [hs.uniq (hj.add (hi.ge le_rfl) e)]

lemma beta_close {j : Bool} {x y t : K} {n : ℤ} (ht : At vb t n) (hn : 0 ≤ n)
    (hs : x+y = 1 + 2*cf j*t^2) (hm : x*y = cd j*t^4) (hx : At vb x 0) :
    Dv vb (x-1) 5 := by
  let e : ℤ := if j then 3 else 2
  have hv : 2 ≤ e := by unfold e; split <;> decide
  have hf : At vb (2*cf j*t^2) (2+(e+0)+2*n) :=
    (vb2.mul ((vb_d j).mul vb_a)).mul (ht.pow 2)
  have hc : At vb (cd j*t^4) (2*e+0+4*n) :=
    (((vb_d j).pow 2).mul vb_c).mul (ht.pow 4)
  rw [← hm] at hc
  have hy := hc.div hx
  rw [mul_div_cancel_left₀ _ hx.nz] at hy
  rw [show x-1=2*cf j*t^2-y by linear_combination hs]
  by_cases h : 2+(e+0)+2*n = 4
  · have h' : 2*e+0+4*n-0 = 4 := by omega
    rw [h] at hf
    rw [h'] at hy
    exact Dv.bump hf hy
  exact (hf.ge (by omega)).sub (hy.ge (by omega))

lemma beta_sq {j : Bool} {x y t : K} {n : ℤ} (ht : At vb t n) (hn : 0 ≤ n)
    (hs : x+y = 1 + 2*cf j*t^2) (hm : x*y = cd j*t^4) (hx : At vb x 0) :
    Sq x ∨ Sq y := by
  have ht0 := ht.nz
  have hu : Supported (A*B*C) (x/t^2) := by
    apply dual_sup (j := j) (t := x/t^3)
    field_simp
    linear_combination x^2 * hs - x * hm
  have hh : Supported (A*B*C) x := by
    simpa [ht0] using hu.mul (Supported.sq _ t)
  rcases dual_sq hh (beta_close ht hn hs hm hx) with h|h
  · exact Or.inl h
  · right
    have h0 := hx.nz
    have hj := (vb_d j).nz
    have hc := vb_c.nz
    convert (Sq.sq (delta j*t^2)).div h using 1
    unfold cd at hm
    field_simp
    linear_combination hm

def Dup (j : Bool) (h x : K) := h^2*(x^2-cg j)^2 = 4*x*(x^2+cf j*x+cg j)

lemma half_aux {j : Bool} {x y t : K} (ht : t ≠ 0)
    (hs : x+y = 1 + 2*cf j*t^2) (hm : x*y = cd j*t^4) (hx : Sq x) :
    ∃ z, z ≠ 0 ∧ EC j z ∧ Dup j (2*t) z := by
  obtain ⟨r,rfl⟩ := hx
  let z := (r^2-cf j*t^2+r)/(2*t^2)
  have eq : (r^2-cf j*t^2)^2-r^2 = 4*cg j*t^4 := by
    rw [cd_eq] at hm
    linear_combination r^2*hs - hm
  have eq1 : (z^2+cf j*z+cg j)*t^2 = z*r^2 := by
    unfold z
    field_simp
    linear_combination -eq
  have eq2 : (z^2-cg j)*t^2 = z*r := by
    unfold z
    field_simp
    linear_combination eq
  have hz : z ≠ 0 := by
    intro e
    have hc : cg j ≠ 0 := mul_ne_zero (pow_ne_zero _ (vb_d j).nz) vb_w.nz
    simp [e,ht,hc] at eq1
  refine ⟨z,hz,⟨z*r/t,?_⟩,?_⟩
  · field_simp
    linear_combination eq1
  · unfold Dup
    apply mul_right_cancel₀ (pow_ne_zero 2 ht)
    calc
      _ = 4*((z^2-cg j)*t^2)^2 := by ring
      _ = _ := by rw [eq2]; linear_combination -4*z*eq1

def Quartic (j : Bool) (h : K) := Sq (1+cf j*h^2+cg j*h^4)

lemma half {j : Bool} {h : K} {n : ℤ} (hh : At vb h n) (hn : 2 ≤ n)
    (e : Quartic j h) : ∃ x, x ≠ 0 ∧ EC j x ∧ Dup j h x := by
  obtain ⟨s,hs⟩ := e
  let t := h/2
  let x := (1+2*cf j*t^2+s)/2
  let y := (1+2*cf j*t^2-s)/2
  have ht : At vb t (n-2) := hh.div vb2
  have ht' : h = 2*t := by unfold t; ring
  have hd : 2 ≤ (if j then (3:ℤ) else 2) := by split <;> decide
  have hs' : x+y = 1+2*cf j*t^2 := by unfold x y; ring
  have hm : x*y = cd j*t^4 := by
    rw [ht'] at hs
    unfold x y
    rw [cd_eq]
    linear_combination hs/4
  have hsq : Sq x ∨ Sq y := by
    have hu : At vb (x+y) 0 := by
      rw [hs']; exact (At.one vb).add (((vb2.mul ((vb_d j).mul vb_a)).mul
        (ht.pow 2)).ge (show 1 ≤ _ by omega)) (by decide)
    have hp : Dv vb (x*y) 4 := by
      rw [hm]; exact ((((vb_d j).pow 2).mul vb_c).mul (ht.pow 4)).ge (by omega)
    rcases choose_unit hu hp with hx|hy
    · exact beta_sq ht (by omega) hs' hm hx
    · rw [add_comm] at hs'
      rw [mul_comm x] at hm
      exact (beta_sq ht (by omega) hs' hm hy).symm
  rw [ht']
  rcases hsq with hx|hy
  · exact half_aux ht.nz hs' hm hx
  · rw [add_comm] at hs'
    rw [mul_comm x] at hm
    exact half_aux ht.nz hs' hm hy

lemma flip {j : Bool} {x h : K} (hx : x ≠ 0) (he : EC j x) (hd : Dup j h x) :
    EC j (cg j / x) ∧ Dup j h (cg j/x) := by
  have hc : cg j ≠ 0 := mul_ne_zero (pow_ne_zero _ (vb_d j).nz) vb_w.nz
  constructor
  · obtain ⟨z,hz⟩ := he
    refine ⟨cg j*z/x^2,?_⟩
    field_simp
    linear_combination hz
  · unfold Dup at *
    field_simp
    linear_combination hd

lemma realEmbedding : Nonempty (K →+* ℝ) := by
  classical
  have h := nrRealPlaces_pos_of_odd_finrank (K := K) (by rw [rank]; decide)
  obtain ⟨v,hv⟩ := Fintype.card_pos_iff.mp h
  exact ⟨embedding_of_isReal hv⟩

def ρ : K →+* ℝ := Classical.choice realEmbedding

lemma aneg : ρ a < -(6/5) := by
  have e := congrArg ρ aeq
  rw [map_add, map_sub,map_pow,map_ofNat,map_zero] at e
  by_contra! h
  nlinarith [mul_nonneg (show 0 ≤ ρ a + 6/5 by linarith)
    (show 0 ≤ (ρ a)^2 - 6/5*ρ a + (11/25) by nlinarith [sq_nonneg (ρ a-3/5)])]

lemma EC.pos {j : Bool} {x : K} (he : EC j x) (hx : x ≠ 0) : 0 < ρ x := by
  obtain ⟨z,hz⟩ := he
  have hd : ρ (delta j) ≠ 0 := (map_ne_zero_iff ρ ρ.injective).mpr (vb_d j).nz
  have hs : 0 < ρ (x^2+cf j*x+cg j) := by
    have hc : ρ c < 0 := by
      rw [c,map_sub,map_mul,map_pow,map_ofNat,map_ofNat]
      nlinarith [aneg]
    have hd' : ρ (cd j) < 0 := by
      rw [cd,map_mul,map_pow]; exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hd) hc
    rw [cd_eq, map_sub,map_mul,map_pow,map_ofNat] at hd'
    rw [map_add,map_add,map_pow,map_mul]
    nlinarith [sq_nonneg (2*ρ x+ρ (cf j))]
  apply lt_of_le_of_ne _ ((map_ne_zero_iff ρ ρ.injective).mpr hx).symm
  exact nonneg_of_mul_nonneg_left (by rw [← map_mul,hz,map_pow]; exact sq_nonneg _) hs

lemma Sq.pos {x : K} (h : Sq x) (hx : x ≠ 0) : 0 < ρ x := by
  obtain ⟨t,rfl⟩ := h
  rw [map_pow]
  exact sq_pos_of_ne_zero ((map_ne_zero_iff ρ ρ.injective).mpr (by intro e;apply hx; simp [e]))

lemma Sq.impossible {x y : K} (h : Sq (x/y)) (hx : 0 < ρ x) (hy : ρ y < 0) : False := by
  obtain ⟨t,ht⟩ := h
  have hh := congrArg ρ ht
  rw [map_div₀,map_pow] at hh
  exact (div_neg_of_pos_of_neg hx hy).not_ge (hh.symm ▸ sq_nonneg _)

/- 用倍点公式比较赋值。在 a 处，非中间情形由最低次项决定。 -/

lemma At.swap {v : Val} {x y : K} {i j : ℤ} (hx : At v x i) (hy : At v y j)
    (lt : j < i) : At v (x+y) j := add_comm x y ▸ hy.add (hx.ge le_rfl) lt

lemma dup_val {j : Bool} {h x : K} {v : Val} {n l i k d : ℤ}
    (hd : Dup j h x) (hh : At v h n) (hx : At v x l) (ht : At v 2 d)
    (hf : At v (x^2+cf j*x+cg j) i) (hg : At v (x^2-cg j) k) :
    2*n+2*k = 2*d+l+i := by
  have H := (hh.pow 2).mul (hg.pow 2)
  unfold Dup at hd
  rw [hd,show (4:K) = 2^2 by norm_num] at H
  simpa using H.uniq (((ht.pow 2).mul hx).mul hf)

lemma dup_small {j : Bool} {h x : K} {v : Val} {n l i k d : ℤ}
    (hd : Dup j h x) (hh : At v h n) (hx : At v x l) (ht : At v 2 d)
    (hf : At v (cf j) i) (hg : At v (cg j) k)
    (hl : l < i) (hk : 2*l < k) : l = 2*(d-n) := by
  have h1 := hx.pow 2
  have h2 := (h1.add ((hf.mul hx).ge le_rfl) (by omega)).add (hg.ge le_rfl) (by omega)
  have h3 := h1.diff hg (by omega)
  have := dup_val hd hh hx ht h2 h3
  omega

lemma va_mid {j : Bool} {h x : K} {n e : ℤ}
    (he : EC j x) (hd : Dup j h x) (hh : At va h n)
    (hx : At va x e) (hd' : At va (delta j) e) : j = true ∧ n = 0 := by
  let z := x/delta j
  have hz : At va z 0 := by simpa [z] using hx.div hd'
  have heq : x = delta j * z := (mul_div_cancel₀ _ hd'.nz).symm
  have hsq : Dv va (z^2-1) 2 := by
    have hp := (resA hz).sub (show Dv va (-2) 1 from va2.neg.ge le_rfl)
    rw [show z-1- -2 = z+1 by ring] at hp
    rw [show z^2-1=(z-1)*(z+1) by ring]
    exact (resA hz).mul hp
  have f : At va (x^2+cf j*x+cg j) (2*e+1) := by
    rw [show x^2+cf j*x+cg j=delta j^2*(a*z+(z^2-1+a^2)) by
      rw [heq]; unfold cf cg w; ring]
    exact (hd'.pow 2).mul ((va_a.mul hz).add
      (hsq.add ((va_a.pow 2).ge le_rfl)) (by decide))
  have g : At va (x^2-cg j) (2*e+1) := by
    rw [show x^2-cg j=delta j^2*(2+(z^2-1-a^2)) by
      rw [heq]; unfold cg w; ring]
    exact (hd'.pow 2).mul (va2.add (hsq.sub ((va_a.pow 2).ge le_rfl)) (by decide))
  obtain ⟨m,hm⟩ := (hx.mul f).square he
  have hv := hd'.uniq (va_d j)
  have := dup_val hd hh hx va2 f g
  cases j <;> simp at hv ⊢ <;> omega

lemma va_order {j : Bool} {h x : K} {n i : ℤ}
    (he : EC j x) (hd : Dup j h x) (hh : At va h n)
    (hx : At va x i) :
    (1 ≤ n ∧ Even i) ∨ (j = true ∧ n = 0 ∧ i = 1) := by
  let e : ℤ := if j then 1 else 2
  have hv : At va (delta j) e := va_d j
  have h1 : 1 ≤ e := by unfold e; split <;> decide
  have h2 : e ≤ 2 := by unfold e; split <;> decide
  have aux : ∀ {z : K} {k : ℤ}, Dup j h z → At va z k → k < e →
      k = 2*(1-n) := by
    intro z k hg hl hlt
    exact dup_small hg hh hl va2 (hv.mul va_a) ((hv.pow 2).mul va_w)
      (by omega) (by omega)
  rcases lt_trichotomy i e with h|h|h
  · have := aux hd hx h
    exact Or.inl ⟨by omega,1-n,by omega⟩
  · obtain ⟨rfl,h0⟩ := va_mid he hd hh hx (h.symm ▸ hv)
    exact Or.inr ⟨rfl,h0,h⟩
  · have ht := aux (flip hx.nz he hd).2 (((hv.pow 2).mul va_w).div hx) (by omega)
    exact Or.inl ⟨by omega,e-(1-n),by omega⟩

lemma EC.form {j : Bool} {x : K} (he : EC j x) (hx : x ≠ 0) :
    Sq (x * (1+cf j/x+cg j/x^2)) := by
  convert (show Sq _ from he).div (Sq.sq x) using 1
  field_simp

lemma va_sq {z : K} (h : At va z 0) : Dv va (z^2-1) 2 := by
  have hp := (resA h).sub (show Dv va (-2) 1 from va2.neg.ge le_rfl)
  rw [show z-1- -2=z+1 by ring] at hp
  rw [show z^2-1=(z-1)*(z+1) by ring]
  exact (resA h).mul hp

lemma va_no_flip {j : Bool} {z : K} {i : ℤ} (he : EC j z) (hz : At va z i)
    (hi : i ≤ 0) (hs : Sq (cg j/z)) : False := by
  let r := 1+cf j/z+cg j/z^2
  have hr : Dv va (r-1) 2 := by
    unfold r
    rw [show 1+cf j/z+cg j/z^2 - 1 = cf j/z+cg j/z^2 by ring]
    have ha := va_d j
    have hd : (1 : ℤ) ≤ if j then 1 else 2 := by split <;> decide
    exact (((ha.mul va_a).div hz).ge (by omega)).add
      ((((ha.pow 2).mul va_w).div (hz.pow 2)).ge (by omega))
  have hs' : Sq (r/w) := by
    have hn := hz.nz
    have hd := (va_d j).nz
    have hw := va_w.nz
    convert ((he.form hn).mul hs).div (Sq.sq (delta j*w)) using 1
    unfold r cg
    field_simp
  obtain ⟨q,hq⟩ := hs'
  have ha := (At.one va).add hr (by decide)
  rw [add_sub_cancel] at ha
  have hb := ha.div va_w
  rw [hq] at hb
  obtain ⟨l,hl⟩ := At.get va (x := q) (by intro e; apply hb.nz; simp [e])
  have hl0 := hb.uniq (hl.pow 2)
  have heq := (div_eq_iff va_w.nz).mp hq
  have hm := (va_sq (show At va q 0 by convert hl using 1;omega)).mul (va_w.ge le_rfl)
  have ho := ((va_a.pow 2).ge le_rfl).add hm
  have hc := ho.sub hr
  rw [show a^2+(q^2-1)*w-(r-1) = 2 by
      rw [heq]; unfold w; ring] at hc
  have := va2.of_ge hc
  omega

lemma va_desc {j : Bool} {h x : K} {n i : ℤ}
    (he : EC j x) (hd : Dup j h x) (hh : At va h n)
    (hx : At va x i) (hs : Sq x) : i = 2*(1-n) ∧ 1 ≤ n := by
  have heven := hx.square hs
  have hn : 1 ≤ n := by
    rcases va_order he hd hh hx with ha|ha
    · exact ha.1
    · obtain ⟨l,hl⟩ := heven; omega
  refine ⟨?_,hn⟩
  let e : ℤ := if j then 1 else 2
  have hv : At va (delta j) e := va_d j
  have hd1 : 1 ≤ e := by unfold e; split <;> decide
  have hd2 : e ≤ 2 := by unfold e; split <;> decide
  rcases lt_trichotomy i e with hi|hi|hi
  · exact dup_small hd hh hx va2 (hv.mul va_a) ((hv.pow 2).mul va_w)
      (by omega) (by omega)
  · have := (va_mid he hd hh hx (hi.symm ▸ hv)).2; omega
  · obtain ⟨he',hd'⟩ := flip hx.nz he hd
    have hz := ((hv.pow 2).mul va_w).div hx
    have hi := dup_small hd' hh hz va2 (hv.mul va_a) ((hv.pow 2).mul va_w)
      (by omega) (by omega)
    exact (va_no_flip he' hz (by omega) (by rwa [div_div_cancel₀
      (show cg j ≠ 0 from mul_ne_zero (pow_ne_zero _ hv.nz) va_w.nz)])).elim

/- b 处出现抵消时所需的有限个精确赋值。 -/
lemma cert1 : At vb (1+2*b*a - -(a^2)) 5 := by
  apply evalB (m := 5) (-2) (2) (2); norm_num [b]; linear_combination (-2*a^5+10*a^4-18*a^3+13*a^2-3*a+1) * aeq
lemma cert2 : At vb (u*a^3-1) 4 := by
  apply evalB (m := 4) (-2) (2) (2); norm_num [b,u]; linear_combination (2*a^4-8*a^3+9*a^2-4*a) * aeq
lemma cert3 : At vb ((7*a^2-11*a+11)^2+a*(7*a^2-11*a+11)+w) 8 := by
  apply evalB (m := 8) (7) (0) (-3); norm_num [b,w]; linear_combination (-3*a^8+27*a^7-104*a^6+221*a^5-276*a^4+191*a^3-32*a^2-52*a+56) * aeq
lemma cert6 : At vb (7*a^2-11*a+11) 0 := by
  apply evalB (m := 0) (4) (-4) (3); norm_num [b]; linear_combination (3) * aeq
lemma cert4 : At vb ((10*a^2-15*a+14)^2+a*(10*a^2-15*a+14)+w) 3 := by
  apply evalB (m := 3) (22) (-21) (14); norm_num [b,w]; linear_combination (-14*a^3+77*a^2-104*a+86) * aeq
lemma cert7 : At vb (10*a^2-15*a+14) 0 := by
  apply evalB (m := 0) (5) (-6) (4); norm_num [b]; linear_combination (4) * aeq
lemma cert5 : At vb ((2-a)^2+a*(2-a)+w) 4 := by
  apply evalB (m := 4) (2) (0) (-1); norm_num [b,w]; linear_combination (-a^4+5*a^3-9*a^2+6*a) * aeq
lemma cert8 : At vb (2-a) 0 := by
  apply evalB (m := 0) (1) (0) (0); norm_num [b]; linear_combination (0) * aeq
lemma cert9 : At vb (2*b*(7*a^2-11*a+11)-a*b^3) 8 := by
  apply evalB (m := 8) (-1) (-5) (-3); norm_num [b]; linear_combination (-3*a^8+22*a^7-67*a^6+108*a^5-97*a^4+46*a^3-5*a^2-15*a+11) * aeq
lemma cert10 : At vb (2*b*(10*a^2-15*a+14) - -(a^3*b^3)) 8 := by
  apply evalB (m := 8) (-1) (-5) (-3); norm_num [b]; linear_combination (-3*a^8+22*a^7-67*a^6+108*a^5-97*a^4+45*a^3-2*a^2-20*a+14) * aeq
lemma cert11 : At vb (-2*a*(7*a^2-11*a+11) - -(a^2*b^2)) 7 := by
  apply evalB (m := 7) (-5) (3) (4); norm_num [b]; linear_combination (-4*a^7+29*a^6-87*a^5+138*a^4-124*a^3+67*a^2-28*a+2) * aeq
lemma cert12 : At vb (-2*a*(2-a) - -(a*u*b^2)) 7 := by
  apply evalB (m := 7) (1) (7) (4); norm_num [b,u]; linear_combination (-4*a^7+25*a^6-61*a^5+70*a^4-34*a^3+2*a^2+2*a-1) * aeq
lemma cert13 : At vb (2*b*(10*a^2-15*a+14)*((10*a^2-15*a+14)^2+a*(10*a^2-15*a+14)+w)-b^6) 9 := by
  apply evalB (m := 9) (28) (-18) (20); norm_num [b,w]; linear_combination (-20*a^9+218*a^8-1128*a^7+3749*a^6-9193*a^5+16221*a^4-20592*a^3+17855*a^2-9825*a+2715) * aeq
lemma cert14 : At vb (5-2*a^2 - -1) 5 := by
  apply evalB (m := 5) (1) (7) (4); norm_num [b]; linear_combination (-4*a^5+17*a^4-23*a^3+7*a^2+3*a+2) * aeq

lemma Dv.chain {x y z : K} {i : ℤ} {v : Val} (h : Dv v (x-y) i) (k : Dv v (y-z) i) :
    Dv v (x-z) i := by simpa using h.add k

lemma Dv.rev {x y : K} {i : ℤ} {v : Val} (h : Dv v (x-y) i) : Dv v (y-x) i := by
  unfold Dv at *
  rwa [← neg_sub x y, Valuation.map_neg]

lemma Dv.times {x y z : K} {i n : ℤ} {v : Val} (h : Dv v (x-y) i) (hz : At v z n) :
    Dv v (z*x-z*y) (n+i) := by rw [← mul_sub]; exact (hz.ge le_rfl).mul h

lemma Sq.sup {x : K} (h : Sq x) (d : R) : Supported d x := by
  obtain ⟨z,rfl⟩ := h; exact Supported.sq _ _

lemma rat_sign : ρ b > 0 ∧ ρ u > 0 := by
  have h : ρ b > 0 := by rw [b,map_sub,map_one]; linarith [aneg]
  refine ⟨h,?_⟩
  have h' : 0 < ρ w := by
    rw [w,map_sub,map_pow,map_one]
    nlinarith [aneg]
  rw [we,map_mul,map_pow] at h'
  exact pos_of_mul_pos_right h' (by positivity)

lemma Dv.unit_sq {z : K} (h : At vb z 0) : Dv vb (z^2-1) 2 := by
  have hp := (resB h).sub (vb2.neg.ge (by decide))
  rw [show z-1- -2=z+1 by ring] at hp
  rw [show z^2-1=(z-1)*(z+1) by ring]
  exact (resB h).mul hp

def F (j : Bool) (x : K) := 1+cf j/x+cg j/x^2

lemma F_near {j : Bool} {x : K} {i e : ℤ}
    (hx : At vb x i) (hd : At vb (delta j) e) (h : i < e) :
    At vb (F j x-1) (e-i) := by
  rw [show F j x-1=cf j/x+cg j/x^2 by unfold F;ring]
  have hh := ((hd.mul vb_a).div hx).add ((((hd.pow 2).mul vb_w).div (hx.pow 2)).ge le_rfl)
    (by omega)
  simpa [cf,cg] using hh

lemma F_pos {j : Bool} {x : K} {i e : ℤ} (he : EC j x)
    (hx : At vb x i) (hd : At vb (delta j) e) (h : i < e) :
    Supported (A*B) (F j x) ∧ 0 < ρ (F j x) := by
  have hs : Sq (x*F j x) := he.form hx.nz
  have hv := (At.one vb).add ((F_near hx hd h).ge le_rfl) (by omega)
  rw [add_sub_cancel] at hv
  refine ⟨?_,?_⟩
  · simpa [hx.nz] using (hs.sup (A*B)).div he.sup
  · have hp := hs.pos (mul_ne_zero hx.nz hv.nz)
    rw [map_mul] at hp
    exact pos_of_mul_pos_right hp (he.pos hx.nz).le

lemma small_one {x : K} (he : EC true x) (hx : At vb x 0) : False := by
  have h0 : At vb (delta true) 3 := vb_d true
  obtain ⟨hs,hp⟩ := F_pos he hx h0 (by decide)
  have hf := F_near hx h0 (by decide)
  have hu := (At.one vb).add (hf.ge le_rfl) (by decide)
  rw [add_sub_cancel] at hu
  obtain ⟨t,ht⟩ := (show Sq (x*F true x) from he.form hx.nz)
  have hx' := hx.mul hu
  rw [ht] at hx'
  obtain ⟨m,hm⟩ := At.get vb (x := t) (by intro e; apply hx'.nz; simp [e])
  have h1 := hx'.uniq (hm.pow 2)
  have h2 : At vb t 0 := by convert hm using 1; omega
  have h3 : Dv vb (x-1) 2 := by
    convert (Dv.unit_sq h2).sub ((hx.ge le_rfl).mul (hf.ge (show 2 ≤ _ by decide))) using 1
    rw [← ht]; ring
  have h4 : Dv vb (F true x - (1+cf true)) 5 := by
    rw [show F true x - (1+cf true) = -(cf true*(x-1)/x)+cg true/x^2 by
      unfold F; have := hx.nz; field_simp; ring]
    have hh := (((h0.mul vb_a).neg.ge le_rfl).mul h3).div hx
    rw [neg_mul, neg_div] at hh
    exact hh.add ((((h0.pow 2).mul vb_w).div (hx.pow 2)).ge (by decide))
  have ha : Dv vb (1+cf true - -(a^2)) 5 := by
    change Dv vb (1+2*b*a - -(a^2)) 5
    exact cert1.ge (by decide)
  exact (hs.closeAt (by simpa using sup_neg.mul (sup_A.pow 2))
      (vb_a.pow 2).neg (h4.chain ha)).impossible hp
    (by rw [map_neg,map_pow]; exact neg_neg_of_pos (sq_pos_of_ne_zero (by linarith [aneg])))

lemma small_two {x : K} (he : EC false x) (hx : At vb x (-2)) : False := by
  have h0 : At vb (delta false) 2 := vb_d false
  obtain ⟨hs,hp⟩ := F_pos he hx h0 (by decide)
  have hf : At vb (F false x-1) 4 := F_near hx h0 (by decide)
  have hg := Dv.bump hf cert2
  rw [sub_sub_sub_cancel_right] at hg
  exact (hs.closeAt (sup_u.mul (sup_A.pow 3)) (vb_u.mul (vb_a.pow 3)) hg).impossible hp
    (by
      rw [map_mul,map_pow,pow_succ]
      exact mul_neg_of_pos_of_neg rat_sign.2
        (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (by linarith [aneg])) (by linarith [aneg])))

lemma small_last {j : Bool} {x : K} {i e : ℤ} (he : EC j x)
    (hx : At vb x i) (hd : At vb (delta j) e) (h : 5 ≤ e-i) : Sq x := by
  have hs := ((F_pos he hx hd (by omega)).1).close ((F_near hx hd (by omega)).ge h)
  have hv := (At.one vb).add ((F_near hx hd (by omega)).ge le_rfl) (by omega)
  rw [add_sub_cancel] at hv
  simpa [hv.nz] using (show Sq (x * F j x) from he.form hx.nz).div hs

def poly (z : K) := z^2+a*z+w
def r₀ := 7*a^2-11*a+11
def r₁ := 10*a^2-15*a+14
def r₂ := 2-a

lemma poly_iso {x y : K} {n : ℤ} (hx : At vb x 0) (hy : At vb y 0)
    (h : Dv vb (poly x-poly y) n) : Dv vb (x-y) n := by
  have hh := Dv.bump hx hy.neg
  rw [sub_neg_eq_add] at hh
  have ht := vb_a.add hh (by decide)
  rw [show poly x-poly y=(x-y)*(a+(x+y)) by unfold poly; ring] at h
  simpa [ht.nz] using h.div ht

lemma poly3 {x : K} (hx : At vb x 0) (hf : At vb (poly x) 3)
    (hs : Sq (2*b*x*poly x)) : Dv vb (x-r₁) 5 := by
  have hz := ((vb2.mul vb_b).mul hx).mul hf
  obtain ⟨t,ht⟩ := hs
  rw [ht] at hz
  obtain ⟨n,hn⟩ := At.get vb (x := t) (by intro e;apply hz.nz;simp [e])
  have := hz.uniq (hn.pow 2)
  have hu : At vb (t/b^3) 0 := by convert hn.div (vb_b.pow 3) using 1;omega
  have hh : Dv vb (2*b*x*poly x - b^6) 8 := by
    rw [ht]
    convert (Dv.unit_sq hu).mul ((vb_b.pow 6).ge le_rfl) using 1
    have := vb_b.nz
    field_simp
    ring
  have hy : At vb r₁ 0 := cert7
  have hg : At vb (poly r₁) 3 := cert4
  have h1 := poly_iso hx hy ((hf.ge le_rfl).sub (hg.ge le_rfl))
  have hc : Dv vb (2*b*r₁*poly r₁-b^6) 8 := cert13.ge (by decide)
  have h2 := (hh.chain hc.rev).div ((vb2.mul vb_b).mul hx)
  change Dv vb _ 5 at h2
  have h3 := (h1.mul (hg.ge le_rfl)).div hx
  apply poly_iso hx hy
  convert h2.sub (h3.weaken (by decide)) using 1
  have := hx.nz
  have := vb_b.nz
  field_simp
  ring

lemma edge_val {j : Bool} {h z : K} {n e : ℤ}
    (he : EC j (delta j*z)) (hd : Dup j h (delta j*z)) (hh : At vb h n)
    (_hn : 2 ≤ n) (hz : At vb z 0) (hd' : At vb (delta j) e) :
    At vb (poly z) (2*(n-2)+e) ∧ Sq (delta j*z*poly z) := by
  have hx := hd'.mul hz
  have eq : (delta j*z)^2 + cf j*(delta j*z)+cg j=delta j^2*poly z := by
    unfold cf cg poly; ring
  have hg : At vb ((delta j*z)^2-cg j) (2*e+0) := by
    rw [show (delta j*z)^2-cg j=delta j^2*(z^2-w) by unfold cg;ring]
    exact (hd'.pow 2).mul ((hz.pow 2).diff vb_w (by decide))
  have hf : poly z ≠ 0 := by
    intro g
    unfold Dup at hd
    rw [eq,g,mul_zero,mul_zero] at hd
    exact (mul_ne_zero (pow_ne_zero _ hh.nz) (pow_ne_zero _ hg.nz)) hd
  obtain ⟨m,hm⟩ := At.get vb hf
  have h := (hd'.pow 2).mul hm
  rw [← eq] at h
  have ht := dup_val hd hh hx vb2 h hg
  refine ⟨by convert hm using 1; omega,?_⟩
  unfold EC at he
  rw [eq] at he
  convert he.div (Sq.sq (delta j)) using 1
  have := hd'.nz
  field_simp

lemma edge {j : Bool} {h z : K} {n m : ℤ}
    (he : EC j (delta j*z)) (hd : Dup j h (delta j*z)) (hh : At vb h n)
    (ha : At va h m) (hn : 2 ≤ n) (hz : At vb z 0) :
    n = 2 ∧ (j = true → m = 0) := by
  obtain ⟨hf,hs⟩ := edge_val he hd hh hn hz (vb_d j)
  have hr : At vb r₀ 0 := cert6
  have hc : Dv vb (poly r₀) 5 := cert3.ge (by decide)
  have hh' := he.sup
  have hp := he.pos (mul_ne_zero (vb_d j).nz hz.nz)
  have han : ρ a < 0 := by linarith [aneg]
  cases j
  · by_cases hn' : n = 2
    · exact ⟨hn',by simp⟩
    by_cases h3 : n = 3
    · subst n
      have h2 : At vb r₂ 0 := cert8
      have h2' : At vb (poly r₂) 4 := cert5
      have ht := poly_iso hz h2 (Dv.bump hf h2')
      have hg : Dv vb (delta false*r₂ - -(a*u*b^2)) 7 := cert12.ge le_rfl
      have hk := (ht.times (vb_d false)).chain hg
      have hw : Supported (A*B) (-(a*u*b^2)) := by
        simpa using sup_neg.mul ((sup_A.mul sup_u).mul (sup_B.pow 2))
      obtain ⟨t,ht⟩ := hh'.closeAt hw ((vb_a.mul vb_u).mul (vb_b.pow 2)).neg hk
      have hy := ((va_a.mul va_u).mul (va_b.pow 2)).neg
      have ht' := (div_eq_iff hy.nz).mp ht
      obtain ⟨i,hi⟩ := At.get va (x := t) (by
        intro e; rw [e] at ht'; apply (mul_ne_zero (vb_d false).nz hz.nz); simpa using ht')
      have hx := (hi.pow 2).mul hy
      rw [← ht'] at hx
      rcases va_order he hd ha hx with ⟨_,k,hk⟩|h
      · norm_num at hk; omega
      · exact (Bool.false_ne_true h.1).elim
    have ht := poly_iso hz hr ((hf.ge (show 5 ≤ _ by simp; omega)).sub hc)
    have hg : Dv vb (delta false*r₀ - -(a^2*b^2)) 7 := cert11.ge le_rfl
    have hw : Supported (A*B) (-(a^2*b^2)) := by
      simpa using sup_neg.mul ((sup_A.pow 2).mul (sup_B.pow 2))
    have H := hh'.closeAt hw ((vb_a.pow 2).mul (vb_b.pow 2)).neg
      ((ht.times (vb_d false)).chain hg)
    exact (H.impossible hp (by
      rw [map_neg,map_mul,map_pow,map_pow]
      have := rat_sign.1
      exact neg_neg_of_pos (mul_pos (sq_pos_of_ne_zero han.ne) (sq_pos_of_pos this)))).elim
  · by_cases hn' : n = 2
    · subst n
      have ht := poly3 hz hf hs
      have hg : Dv vb (delta true*r₁ - -(a^3*b^3)) 8 := cert10.ge le_rfl
      have hw : Supported (A*B) (-(a^3*b^3)) := by
        simpa using sup_neg.mul ((sup_A.pow 3).mul (sup_B.pow 3))
      obtain ⟨t,ht⟩ := hh'.closeAt hw ((vb_a.pow 3).mul (vb_b.pow 3)).neg
        ((ht.times (vb_d true)).chain hg)
      have hy := ((va_a.pow 3).mul (va_b.pow 3)).neg
      have ht' := (div_eq_iff hy.nz).mp ht
      obtain ⟨i,hi⟩ := At.get va (x := t) (by
        intro e; rw [e] at ht'; apply (mul_ne_zero (vb_d true).nz hz.nz); simpa using ht')
      have hx := (hi.pow 2).mul hy
      rw [← ht'] at hx
      refine ⟨rfl,fun _ => ?_⟩
      rcases va_order he hd ha hx with ⟨_,k,hk⟩|h <;> omega
    have ht := poly_iso hz hr ((hf.ge (show 5 ≤ _ by simp; omega)).sub hc)
    have hg : Dv vb (delta true*r₀ - a*b^3) 8 := cert9.ge le_rfl
    have H := hh'.closeAt (sup_A.mul (sup_B.pow 3)) (vb_a.mul (vb_b.pow 3))
      ((ht.times (vb_d true)).chain hg)
    exact (H.impossible hp (by
      rw [map_mul,map_pow]; exact mul_neg_of_neg_of_pos han (pow_pos rat_sign.1 _))).elim

lemma top_forbidden {j : Bool} {h x : K} {n e : ℤ}
    (hd : Dup j h x) (hh : At vb h n) (hn : 2 ≤ n)
    (hx : At vb x (e+1)) (hd' : At vb (delta j) e) : False := by
  have hf := (hd'.mul vb_a).mul hx
  have hg := (hd'.pow 2).mul vb_w
  have f := ((hx.pow 2).swap hf (by omega)).add (hg.ge le_rfl) (by omega)
  have h1 := (hh.pow 2).ge le_rfl
  have h2 := ((hx.pow 2).ge (show 2*(e+1) ≤ _ by omega)).sub (hg.ge (by omega))
  have h3 := h1.mul (h2.pow 2)
  change Dv vb (h^2*(x^2-cg j)^2) _ at h3
  unfold Dup at hd
  rw [hd,show (4:K)=2^2 by norm_num] at h3
  have ht := (((vb2.pow 2).mul hx).mul f).of_ge h3
  have := hd'.uniq (vb_d j)
  split at this <;> omega

lemma normalized {j : Bool} {h : K} {n e : ℤ} (hh : At vb h n) (hn : 2 ≤ n)
    (e' : Quartic j h) (hd : At vb (delta j) e) :
    ∃ x l, EC j x ∧ Dup j h x ∧ At vb x l ∧ l ≤ e := by
  obtain ⟨x,h0,he,hdx⟩ := half hh hn e'
  obtain ⟨i,hi⟩ := At.get vb h0
  rcases lt_trichotomy i (e+1) with h|h|h
  · exact ⟨x,i,he,hdx,hi,by omega⟩
  · exact (top_forbidden hdx hh hn (h ▸ hi) hd).elim
  obtain ⟨hf,hg⟩ := flip h0 he hdx
  exact ⟨_,_,hf,hg,((hd.pow 2).mul vb_w).div hi,by omega⟩

lemma descend {j : Bool} {h : K} {m n : ℤ}
    (ha : At va h m) (hb : At vb h n) (hn : 2 ≤ n) (hq : Quartic j h) :
    (n = 2 ∧ (j = true → m = 0) ∧ (j = false → 1 ≤ m)) ∨
    (1 ≤ m ∧ (j = false → 4 ≤ n) ∧ ∃ z, Quartic j z ∧ At va z (m-1) ∧ At vb z (n-2)) := by
  let d : ℤ := if j then 3 else 2
  have hd : At vb (delta j) d := vb_d j
  obtain ⟨x,l,he,hg,hx,hl⟩ := normalized hb hn hq hd
  obtain ⟨i,hi⟩ := At.get va hx.nz
  have hfalse : j = false → 1 ≤ m := by
    intro h
    rcases va_order he hg ha hi with h1|h2
    · exact h1.1
    · exact (Bool.false_ne_true (h.symm.trans h2.1)).elim
  rcases hl.eq_or_lt with hl|hl
  · left
    let z := x / delta j
    have hz : At vb z 0 := by simpa [z, hl] using hx.div hd
    have eq : delta j*z = x := mul_div_cancel₀ _ hd.nz
    obtain ⟨h1,h2⟩ := edge (j := j) (z := z) (by rwa [eq]) (by rwa [eq]) hb ha hn hz
    exact ⟨h1,h2,hfalse⟩
  have H := dup_small hg hb hx vb2 (hd.mul vb_a) ((hd.pow 2).mul vb_w) (by omega) (by omega)
  by_cases h2 : n = 2
  · cases j
    · exact Or.inl ⟨h2,by simp,hfalse⟩
    · exact (small_one he (by convert hx using 1; omega)).elim
  have ht : j = false → 4 ≤ n := by
    rintro rfl
    by_contra! k
    exact small_two he (by convert hx using 1;omega)
  have hs := small_last he hx hd (by
    unfold d; cases j
    · have hh := ht rfl; simp; omega
    · simp; omega)
  obtain ⟨h1,hm⟩ := va_desc he hg ha hi hs
  obtain ⟨y,hy⟩ := hs
  have hy0 : y ≠ 0 := by intro e; apply hx.nz; simp [hy,e]
  obtain ⟨v,hv⟩ := At.get va hy0
  obtain ⟨w',hw⟩ := At.get vb hy0
  have ef := he.form hx.nz
  rw [hy] at hi hx ef
  have ea := hi.uniq (hv.pow 2)
  have eb := hx.uniq (hw.pow 2)
  right
  refine ⟨hm,ht,1/y,?_,?_,?_⟩
  · unfold Quartic
    convert ef.div (Sq.sq y) using 1
    field_simp
  · convert (At.one va).div hv using 1;omega
  · convert (At.one vb).div hw using 1;omega

lemma Dv.at_left {v : Val} {x y : K} {n k : ℤ} (h : Dv v (x-y) k)
    (hy : At v y n) (hk : n < k) : At v x n := by
  simpa using hy.add h hk

lemma Dv.reduce {v : Val} {x y : K} {i j : ℤ} (h : Dv v (x*y) i)
    (hy : At v y j) : Dv v x (i-j) := by
  simpa [hy.nz] using h.div hy

lemma Dv.over {v : Val} {x y : K} {i j : ℤ} (h : Dv v (x-y) i)
    (hy : At v y j) : Dv v (x/y-1) (i-j) := by
  rw [div_sub_one hy.nz]; exact h.div hy

lemma Dv.z (v : Val) (i : ℤ) : Dv v 0 i := by simp [Dv]

lemma Dv.neg {v : Val} {x : K} {i : ℤ} (h : Dv v x i) : Dv v (-x) i := by
  simpa [Dv] using h

lemma va_int (z : ℤ) : Dv va z 0 := by
  have h := vP_dv pA (z : R); rw [map_intCast] at h; exact h
lemma vb_int (z : ℤ) : Dv vb z 0 := by
  have h := vP_dv pB (z : R); rw [map_intCast] at h; exact h

lemma odd_val {z : ℤ} (hz : Odd z) : At va z 0 ∧ At vb z 0 := by
  obtain ⟨k,rfl⟩ := hz
  push_cast
  rw [add_comm]
  exact ⟨(At.one va).add ((va2.ge le_rfl).mul (va_int k)) (by decide),
    (At.one vb).add ((vb2.ge le_rfl).mul (vb_int k)) (by decide)⟩

lemma int_val {z : ℤ} (hz : z ≠ 0) : ∃ n : ℤ, At va z n ∧ At vb z (2*n) := by
  let m := multiplicity (2:ℤ) z
  obtain ⟨w,e,hw⟩ :=
    (FiniteMultiplicity.of_prime_left (show Prime (2:ℤ) by norm_num) hz).exists_eq_pow_mul_and_not_dvd
  rw [e]
  push_cast
  have h := odd_val (show Odd w from Int.not_even_iff_odd.mp fun he => hw (even_iff_two_dvd.mp he))
  exact ⟨m,by simpa using (va2.pow m).mul h.1,by simpa [mul_comm] using (vb2.pow m).mul h.2⟩

lemma rat_val {q : ℚ} (hq : q ≠ 0) : ∃ n : ℤ, At va q n ∧ At vb q (2*n) := by
  obtain ⟨m,ha,hb⟩ := int_val (z := q.num) (by simpa using hq)
  obtain ⟨k,hc,hd⟩ := int_val (z := q.den) (by exact_mod_cast q.den_ne_zero)
  refine ⟨m-k,?_,?_⟩
  · simpa only [Rat.cast_def,Int.cast_natCast] using ha.div hc
  · simpa only [Rat.cast_def,Int.cast_natCast,mul_sub] using hb.div hd

lemma rat_B {q : ℚ} {i : ℤ} (h : At va q i) : At vb q (2*i) := by
  obtain ⟨m,ha,hb⟩ := rat_val (q := q) (by intro e; apply h.nz; simp [e])
  rwa [h.uniq ha]

lemma rat_D {q : ℚ} {i : ℤ} (h : Dv va q i) : Dv vb q (2*i) := by
  by_cases e : q = 0
  · simp [e,Dv]
  obtain ⟨m,ha,hb⟩ := rat_val e
  exact hb.ge (by have := ha.of_ge h; omega)

lemma one_val_sum {v : Val} {x y : K} {m n : ℤ} (hs : At v (x+y) m)
    (hp : Dv v (x*y) n) (h : 2*m < n) :
    (At v x m ∧ Dv v y (n-m)) ∨ (At v y m ∧ Dv v x (n-m)) := by
  by_cases ex : x = 0
  · right; simp [ex] at hs; exact ⟨hs, by rw [ex]; exact Dv.z _ _⟩
  by_cases ey : y = 0
  · left; simp [ey] at hs; exact ⟨hs, by rw [ey]; exact Dv.z _ _⟩
  obtain ⟨i,hi⟩ := At.get v ex
  obtain ⟨j,hj⟩ := At.get v ey
  have h' := (hi.mul hj).of_ge hp
  rcases lt_trichotomy i j with h|h|h
  · have e := hs.uniq (hi.add (hj.ge le_rfl) h)
    exact Or.inl ⟨e.symm ▸ hi,hj.ge (by omega)⟩
  · have := hs.of_ge ((hi.ge le_rfl).add (hj.ge h.le)); omega
  · have e := hs.uniq (hi.swap hj h)
    exact Or.inr ⟨e.symm ▸ hj,hi.ge (by omega)⟩

/- 原曲线的提升。分解六次式后可能多出一个范数为 13 的素因子，用实嵌入排除它。 -/

def D : R := 5-2*A^2
lemma pD : Prime D := by
  have hn : Algebra.norm ℤ D = 13 := by
    apply Int.cast_injective (α := ℚ)
    rw [Algebra.coe_norm_int]
    change Algebra.norm ℚ (co D) = _
    rw [D,map_sub,map_mul,map_pow,map_ofNat,map_ofNat,coA]
    simp only [Algebra.norm_eq_matrix_det bas, map_sub, map_mul, map_pow, map_ofNat, mat_eq]
    norm_num only [Int.cast_ofNat]
    simp only [Matrix.det_fin_three, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ]
    decide +kernel
  apply prime_of_norm; rw [hn]; decide

lemma D_eq : 3*a^2-1=b^3*co D := by
  rw [D,map_sub,map_mul,map_pow,map_ofNat,map_ofNat,coA]
  unfold b
  linear_combination (-2*a^2+6*a-3)*aeq

lemma first_sup {x y : K} (h : 2*y^2=x^6-x^2+2) : Supported (A*B*D) (x^2-a) := by
  apply curve_support (r := 2) (g := 3*a^2-1) (z := 2*y) (f := 3*a)
  · linear_combination -2*h - 2*aeq
  · intro p hp
    have hu := vP_dv hp (3*A)
    rw [map_mul,map_ofNat,coA] at hu; exact hu
  · intro p hp hd
    have h0 : ¬p ∣ A*B := fun g => hd (dvd_mul_of_dvd_left g _)
    have hb := (vP_unit hp).mpr (show ¬p ∣ B from fun g => h0 (dvd_mul_of_dvd_right g _))
    have hg := (vP_unit hp).mpr (show ¬p ∣ D from fun g => hd (dvd_mul_of_dvd_right g _))
    rw [coB] at hb
    rw [D_eq]
    exact ⟨vP_two hp h0,(hb.pow 3).mul hg⟩

lemma first_close {z : K} (hz : Supported (A*B*D) z)
    (hp : 0 < ρ z) (h : Dv vb (z-1) 5) : Sq z := by
  rcases hz.cases pD with h0|h0
  · exact h0.close h
  have hD : Dv vb (co D - -1) 5 := by
    rw [D,map_sub,map_mul,map_pow,map_ofNat,map_ofNat,coA]
    exact cert14.ge (by decide)
  have hv := hD.at_left (At.one vb).neg (by decide)
  have hc : Dv vb (z/co D- -1) 5 := by
    rw [show z/co D- -1 = (z-1+(co D- -1))/co D by have := hv.nz;field_simp;ring]
    exact (h.add hD).div hv
  have he := h0.closeAt sup_neg (At.one vb).neg hc
  have hd : 0 < ρ (co D) := by
    rw [D,map_sub,map_mul,map_pow,map_ofNat,map_ofNat,coA,
        map_sub,map_mul,map_pow,map_ofNat,map_ofNat]
    have ha := congrArg ρ aeq
    rw [map_add,map_sub,map_pow,map_ofNat,map_zero] at ha
    have ht : -(31/20) < ρ a := by
      by_contra! h'
      nlinarith [mul_nonpos_of_nonpos_of_nonneg
        (show ρ a + 31/20 ≤ 0 by linarith)
        (show 0 ≤ (ρ a)^2-31/20*ρ a+561/400 by nlinarith [aneg])]
    nlinarith [aneg]
  exact (he.impossible (by rw [map_div₀]; exact div_pos hp hd) (by simp)).elim

lemma lift_poly {x y t : K} (h : 2*y^2=x^6-x^2+2) (ht : Supported (A*B) t)
    (hp : 0 < ρ t) {n : ℤ} (hv : At vb t n) (hv' : Dv vb (x^2-a-t) (n+5)) :
    Sq (2*t*poly (x^2)) := by
  have he : Supported (A*B*D) ((x^2-a)/t) :=
    (first_sup h).div (ht.weaken (fun _ _ g => dvd_mul_of_dvd_left g _))
  have hg : 0 < ρ ((x^2-a)/t) := by
    rw [map_div₀,map_sub,map_pow]
    exact div_pos (by nlinarith [aneg]) hp
  have hs := first_close he hg ((hv'.over hv).weaken (by omega))
  have h0 : x^2-a ≠ 0 := by intro e; rw [e,zero_div,map_zero] at hg; exact lt_irrefl _ hg
  convert (Sq.sq (2*y)).div hs using 1
  have := hv.nz
  rw [div_div_eq_mul_div, eq_div_iff h0]
  unfold poly w
  linear_combination -2*t*h - 2*t*aeq

/- 奇数分支。与已知点作弦，把横坐标的差送到四次曲线，再应用下降得到的赋值关系。 -/

lemma no_zero_order {h : K} (hh : At vb h 0) (hq : Quartic true h) : False := by
  have hd : At vb (delta true) 3 := vb_d true
  have hf := ((hd.mul vb_a).mul (hh.pow 2)).add
    ((((hd.pow 2).mul vb_w).mul (hh.pow 4)).ge le_rfl) (by decide)
  obtain ⟨t,ht⟩ := hq
  have he : At vb (t^2-1) 3 := by
    rw [← ht,show 1+cf true*h^2+cg true*h^4-1 = cf true*h^2+cg true*h^4 by ring]
    exact hf
  have hu := (At.one vb).add (he.ge le_rfl) (by decide)
  rw [add_sub_cancel] at hu
  obtain ⟨i,hi⟩ := At.get vb (x := t) (by intro e; apply hu.nz; simp [e])
  have := hu.uniq (hi.pow 2)
  rcases sqres (show At vb t 0 by convert hi using 1;omega) with h0|h1
  · have := he.of_ge h0; omega
  have hv : At vb (t^2-1) 2 := by
    convert vb_w.add h1 (by decide) using 1; unfold w;ring
  have := he.uniq hv; omega

lemma odd_order {h : K} {m n : ℤ} (ha : At va h m) (hb : At vb h (2*n))
    (hn : 0 ≤ n) (hq : Quartic true h) : m = n-1 := by
  induction n, hn using Int.leInduction generalizing h m with
  | base => exact (no_zero_order hb hq).elim
  | succ n hn ih =>
    rcases descend ha hb (by omega) hq with ⟨e,f,_⟩|⟨_,_,z,hz,h1,h2⟩
    · have := f rfl; omega
    · have := ih h1 (by convert h2 using 1; omega) hz
      omega

set_option maxHeartbeats 1200000 in
lemma chord_poly {x r p q d g t : K}
    (hp : p^2=d*(x^4+g*x^2+t)) (hq : q^2=d*(r^4+g*r^2+t)) :
    (x*q+r*p)^4+d*g*(x*q+r*p)^2*(x^2-r^2)^2+d^2*t*(x^2-r^2)^4 =
    ((x^2+r^2)*q*p+d*x*r*(2*(x^2*r^2+t)+g*(x^2+r^2)))^2 := by
  linear_combination
    (g*d*r^6-g*d*r^4*x^2+g*d*r^2*x^4+d*r^4*t+d*r^4*x^4+p^2*r^4+
      4*p*q*r^3*x-q^2*r^4+4*q^2*r^2*x^2-q^2*x^4)*hp +
    (3*g*d*r^2*x^4-d*r^4*t+4*d*r^2*t*x^2+4*d*r^2*x^6-d*x^8+
      4*p*q*r*x^3+q^2*x^4)*hq

lemma chord {x r p q : K} (hp : p^2=delta true*poly (x^2))
    (hq : q^2=delta true*poly (r^2)) (hn : x*q+r*p ≠ 0) :
    Quartic true ((x^2-r^2)/(x*q+r*p)) := by
  refine ⟨((x^2+r^2)*q*p+delta true*x*r*(2*(x^2*r^2+w)+a*(x^2+r^2)))/(x*q+r*p)^2,?_⟩
  have ht := chord_poly (x := x) (r := r) (d := delta true) (g := a) (t := w)
    (p := p) (q := q) (by simpa [poly,← pow_mul] using hp) (by simpa [poly,← pow_mul] using hq)
  unfold cf cg
  simp only [div_pow]
  rw [← ht]
  field_simp

lemma chord_product {x r p q : K} (hp : p^2=delta true*poly (x^2))
    (hq : q^2=delta true*poly (r^2)) :
    (x*q+r*p)*(x*q-r*p)=delta true*(x^2-r^2)*(w-(x*r)^2) := by
  unfold poly at hp hq
  linear_combination x^2*hq - r^2*hp

lemma near_odd {x r p q : K} {k : ℤ} (hx : At va x 0) (hr : At va r 0)
    (_hx' : At vb x 0) (_hr' : At vb r 0)
    (hp : p^2=delta true*poly (x^2)) (hq : q^2=delta true*poly (r^2))
    (haq : At va q 1) (_hbq : At vb q 2)
    (hk : 4 ≤ k) (ha : At va (x^2-r^2) k) (hb : At vb (x^2-r^2) (2*k))
    (hd : At vb (x*q+r*p) 4) : False := by
  have he := chord hp hq hd.nz
  obtain ⟨m,hm⟩ := At.get va hd.nz
  have ha' := ha.div hm
  have hb' := hb.div hd
  have ht := odd_order (n := k-2) ha' (by convert hb' using 1;omega) (by omega) he
  have hh : At va (x*q-r*p) 2 := by
    rw [show x*q-r*p=2*x*q-(x*q+r*p) by ring]
    exact ((va2.mul hx).mul haq).diff hm (by omega)
  have hs : At va (w-(x*r)^2) 1 := by
    rw [show w-(x*r)^2 = -2+(a^2-((x*r)^2-1)) by unfold w;ring]
    exact va2.neg.add (((va_a.pow 2).ge le_rfl).sub (va_sq (hx.mul hr))) (by decide)
  have H := hm.mul hh
  rw [chord_product hp hq] at H
  have := H.uniq (((va_d true).mul ha).mul hs)
  norm_num at this
  omega

lemma odd_unique {x r p q : K} (hx : At va x 0) (hr : At va r 0)
    (hx' : At vb x 0) (hr' : At vb r 0)
    (hp : p^2=delta true*poly (x^2)) (hq : q^2=delta true*poly (r^2))
    (haq : At va q 1) (hbq : At vb q 2) (h : Dv va (x^2-r^2) 4)
    (hv : ∀ k, At va (x^2-r^2) k → At vb (x^2-r^2) (2*k)) : x^2 = r^2 := by
  by_contra hn
  obtain ⟨k,hk⟩ := At.get va (sub_ne_zero.mpr hn)
  have hb := hv k hk
  have hh := hk.of_ge h
  have hs : At vb (x*q+r*p+(x*q-r*p)) 4 := by
    rw [show x*q+r*p+(x*q-r*p)=2*x*q by ring]
    exact (vb2.mul hx').mul hbq
  have hm : Dv vb ((x*q+r*p)*(x*q-r*p)) 9 := by
    rw [chord_product hp hq]
    have hw := (vb_w.ge (show 0 ≤ _ by decide)).sub (((hx'.mul hr').pow 2).ge (by decide))
    exact ((((vb_d true).mul hb).ge le_rfl).mul hw).weaken (by simp;omega)
  rcases one_val_sum hs hm (by decide) with ⟨h0,_⟩|⟨h0,_⟩
  · exact near_odd hx hr hx' hr' hp hq haq hbq hh hk hb h0
  · exact near_odd hx hr hx' hr' (p := -p) (by rwa [neg_sq]) hq haq hbq hh hk hb
      (by simpa [sub_eq_add_neg] using h0)

lemma bumpA {x y : K} {i : ℤ} (hx : At va x i) (hy : At va y i) :
    Dv va (x-y) (i+1) := by
  have h : At va (x/y) 0 := by simpa using hx.div hy
  have hh := (resA h).mul (hy.ge le_rfl)
  rw [sub_mul,div_mul_cancel₀ _ hy.nz,one_mul] at hh
  exact hh.weaken (by omega)

lemma va_sq3 {z : K} (hz : At va z 0) : Dv va (z^2-1) 3 := by
  have h := resA hz
  have hp := h.sub (va2.neg.ge le_rfl)
  rw [show z-1- -2=z+1 by ring] at hp
  rw [show z^2-1=(z-1)*(z+1) by ring]
  by_cases ht : At va (z-1) 1
  · have g := bumpA ht va2.neg
    rw [show z-1- -2=z+1 by ring] at g
    exact h.mul g
  exact (h.up ht).mul hp

lemma v3 : At va 3 0 ∧ At vb 3 0 := by
  simpa using odd_val (z := 3) (by decide)

lemma q3 (v : Val) (i : ℤ) (hi : 1 ≤ i) (ht : At v 2 i) (h : At v 3 0)
    (ha : Dv v a 0) : At v (8*a^2-4*a-6) i := by
  have h1 : Dv v (8*a^2-4*a) (i+1) := by
    rw [show (8:K)=2^3 by norm_num,show (4:K)=2^2 by norm_num]
    exact ((((ht.pow 3).ge le_rfl).mul (ha.pow 2)).weaken (by omega)).sub
      ((((ht.pow 2).ge le_rfl).mul ha).weaken (by omega))
  rw [show 8*a^2-4*a-6= -(2*3)+(8*a^2-4*a) by ring]
  simpa using (ht.mul h).neg.add h1 (by omega)

set_option maxHeartbeats 700000 in
lemma odd_result {x : ℚ} {y : K} (hx : At va x 0)
    (he : 2*y^2=(x:K)^6-(x:K)^2+2) : (x:K)^2=1 ∨ (x:K)^2=9 := by
  have h0 : Dv vb ((x:K)^2-1) 6 := by
    have H := rat_D (q := x^2-1) (i := 3)
    rw [Rat.cast_sub, Rat.cast_pow, Rat.cast_one] at H
    exact H (va_sq3 hx)
  have h1 : Dv vb ((x:K)^2-a-b) (1+5) := by
    rw [show (x:K)^2-a-b=(x:K)^2-1 by unfold b;ring];exact h0
  obtain ⟨p,hp⟩ := lift_poly he sup_B rat_sign.1 vb_b h1
  have h2 : At vb x 0 := rat_B hx
  by_cases g : At va ((x:K)^2-1) 3
  · right
    have ht := bumpA g (va2.pow 3)
    rw [show (x:K)^2-1-2^3=(x:K)^2-3^2 by ring] at ht
    rw [show (9:K)=3^2 by norm_num]
    apply odd_unique hx v3.1 h2 v3.2 (p := p) (q := 8*a^2-4*a-6) hp.symm _
      (q3 va 1 le_rfl va2 v3.1 (va_a.ge (by decide)))
      (q3 vb 2 (by decide) vb2 v3.2 (vb_a.ge le_rfl)) ht
    · intro k hk
      have H := rat_B (q := x^2-3^2) (i := k)
      rw [Rat.cast_sub, Rat.cast_pow, Rat.cast_pow, Rat.cast_ofNat] at H
      exact H hk
    · change _ = 2*b*poly (3^2)
      unfold b poly w
      linear_combination (64*a-62)*aeq
  · left
    have ht := (va_sq3 hx).up g
    have hh : (x:K)^2=(1:K)^2 := by
      apply odd_unique hx (At.one va) h2 (At.one vb) (p := p) (q := 2) hp.symm _
        va2 vb2 (by simpa using ht)
      · intro k hk
        have H := rat_B (q := x^2-1) (i := k)
        rw [Rat.cast_sub, Rat.cast_pow, Rat.cast_one] at H
        simp only [one_pow] at hk ⊢
        exact H hk
      · change _ = 2*b*poly (1^2)
        unfold b poly w
        linear_combination 2*aeq
    simpa using hh

/- 偶数分支。以已知点 4/7 归一化，使它对应横坐标 1。 -/

namespace EvenPart

def h₀ : K := 2 / 7
def g : K := cf false*h₀^2
def k : K := cg false*h₀^4
def s₀ : K := (-18*a^2+20*a+31)/49

lemma v7 : At va 7 0 ∧ At vb 7 0 := by simpa using odd_val (z := 7) (by decide)
lemma hA : At va h₀ 1 := va2.div v7.1
lemma hB : At vb h₀ 2 := vb2.div v7.2
lemma gA : At va g 5 := ((va_d false).mul va_a).mul (hA.pow 2)
lemma gB : At vb g 6 := ((vb_d false).mul vb_a).mul (hB.pow 2)
lemma kA : At va k 8 := (((va_d false).pow 2).mul va_w).mul (hA.pow 4)
lemma kB : At vb k 14 := (((vb_d false).pow 2).mul vb_w).mul (hB.pow 4)
lemma g8 : Dv vb (g-8) 8 := by
  have he : Dv vb (a^2+49) 2 := by
    have h := (Dv.unit_sq vb_a).add (vb2.ge le_rfl)
    have hh := h.add (Dv.unit_sq v7.2)
    convert hh using 1;ring
  rw [show g-8= -(2^3*(a^2+49))/7^2 by
    change (-2*a*a)*(2/7)^2-8 = _; ring]
  exact ((((vb2.pow 3).ge le_rfl).mul he).neg.div (v7.2.pow 2))

lemma kg : 1 + g + k = s₀^2 := by
  change 1 + -2*a*a*(2/7)^2+(-2*a)^2*(a^2-1)*(2/7)^4 = ((-18*a^2+20*a+31)/49)^2
  linear_combination (-260*a+720)/2401 * aeq

structure Pt where
  x : K
  y : K
  eq : y^2 = 1 + g*x^2 + k*x^4
  ia : Dv va x 0
  ib : Dv vb x 0

def base : Pt := ⟨1,s₀,by simpa using kg.symm, (At.one va).ge le_rfl,(At.one vb).ge le_rfl⟩

def opp (P : Pt) : Pt := ⟨-P.x,P.y,by rw [P.eq];ring,P.ia.neg,P.ib.neg⟩

lemma Pt.quare (P : Pt) : Quartic false (h₀*P.x) := by
  refine ⟨P.y,?_⟩
  rw [P.eq]
  unfold g k
  ring

lemma unit_sq {x : K} {v : Val} {i : ℤ} (h : At v (x^2) i) (hi : i = 0) : At v x 0 := by
  obtain ⟨m,hm⟩ := At.get v (x := x) (by intro e; apply h.nz; simp [e])
  have := h.uniq (hm.pow 2)
  convert hm using 1;omega

lemma Pt.unitY (P : Pt) {v : Val} {i j : ℤ} (hg : At v g i) (hk : At v k j)
    (hi : 0 < i) (hj : 0 < j) (hp : Dv v P.x 0) : At v P.y 0 := by
  apply unit_sq (i := 0) _ rfl
  rw [P.eq]
  exact ((At.one v).add ((hg.ge le_rfl).mul (hp.pow 2)) (by omega)).add
    ((hk.ge le_rfl).mul (hp.pow 4)) (by omega)

lemma Pt.ya (P : Pt) : At va P.y 0 :=
  P.unitY gA kA (by decide) (by decide) P.ia
lemma Pt.yb (P : Pt) : At vb P.y 0 :=
  P.unitY gB kB (by decide) (by decide) P.ib

def T (P : Pt) := P.x*s₀/P.y

lemma tb : T base = 1 := by
  change 1*s₀/s₀=1
  rw [one_mul, div_self (show s₀ ≠ 0 from base.ya.nz)]
lemma to_neg (P : Pt) : T (opp P) = -T P := by
  unfold T opp; simp [neg_div]

lemma Pt.txa (P : Pt) {i : ℤ} (h : At va P.x i) : At va (T P) i := by
  simpa only [T,add_zero,sub_zero] using (h.mul (show At va s₀ 0 from base.ya)).div P.ya
lemma Pt.txb (P : Pt) {i : ℤ} (h : At vb P.x i) : At vb (T P) i := by
  simpa only [T,add_zero,sub_zero] using (h.mul (show At vb s₀ 0 from base.yb)).div P.yb

lemma Pt.ta (P : Pt) : Dv va (T P) 0 :=
  (P.ia.mul (base.ya.ge le_rfl)).div P.ya
lemma Pt.tB (P : Pt) : Dv vb (T P) 0 :=
  (P.ib.mul (base.yb.ge le_rfl)).div P.yb

lemma Pt.nonzero (P : Pt) (h : T P ≠ 0) : P.x ≠ 0 := by
  intro e;apply h;simp [T,e]

set_option maxHeartbeats 1800000 in
lemma plus_identity (x y p q B C : K) (hp : p^2 = 1+B*x^2+C*x^4)
    (hq : q^2 = 1+B*y^2+C*y^4) :
    (1-C*x^2*y^2)^4+B*(1-C*x^2*y^2)^2*(x*q+y*p)^2+C*(x*q+y*p)^4 =
      (p*q*(1+C*x^2*y^2)+x*y*(B+2*C*(x^2+y^2)+B*C*x^2*y^2))^2 := by
  linear_combination
    (B*C^2*x^4*y^6-B*C*x^2*y^4+B*y^2+C^2*x^4*y^4+C*p^2*y^4+4*C*p*q*x*y^3+
      C*y^4+q^2*(-C^2*x^4*y^4+4*C*x^2*y^2-1))*hp+
    (3*B*C*x^4*y^2-C^3*x^8*y^4+4*C^2*x^6*y^2+4*C*p*q*x^3*y+
      C*q^2*x^4+4*C*x^2*y^2-1)*hq

def J (P Q : Pt) := k * P.x^2 * Q.x^2
def N (P Q : Pt) := 1-J P Q
def G (P Q : Pt) := g + 2*k*(P.x^2+Q.x^2) + g*k*P.x^2*Q.x^2
def H (P Q : Pt) := 1+J P Q+(T P*T Q)*(G P Q/s₀^2)
def M (P Q : Pt) := P.y*Q.y*(1+J P Q)+P.x*Q.x*G P Q
def L (P Q : Pt) := P.x*Q.y+Q.x*P.y

/- 直接验证四次曲线的加法恒等式，以及参数 T 在两个素位的加法误差。 -/

variable (P Q : Pt)

lemma near_J {v : Val} {i : ℤ} (hk : Dv v k i) (hp : Dv v P.x 0) (hq : Dv v Q.x 0) :
    Dv v (J P Q) i := by
  simpa only [mul_zero,add_zero,J] using (hk.mul (hp.pow 2)).mul (hq.pow 2)

lemma near_G {v : Val} {i : ℤ} (hk : Dv v k i) (hg : Dv v g 0) (ht : Dv v 2 0)
    (hp : Dv v P.x 0) (hq : Dv v Q.x 0) : Dv v (G P Q-g) i := by
  have h1 := (ht.mul hk).mul ((hp.pow 2).add (hq.pow 2))
  have h2 := (hg.mul hk).mul (hp.pow 2) |>.mul (hq.pow 2)
  rw [show G P Q-g=2*k*(P.x^2+Q.x^2)+g*k*P.x^2*Q.x^2 by unfold G; ring]
  simp only [zero_add, mul_zero, add_zero] at h1 h2
  exact h1.add h2

lemma ja : Dv va (J P Q) 8 := near_J P Q (kA.ge le_rfl) P.ia Q.ia
lemma jb : Dv vb (J P Q) 14 := near_J P Q (kB.ge le_rfl) P.ib Q.ib
lemma na : At va (N P Q) 0 := (At.one va).sub (ja P Q) (by decide)
lemma nb : At vb (N P Q) 0 := (At.one vb).sub (jb P Q) (by decide)

lemma ha : Dv va (H P Q-1) 5 := by
  have hf := (near_G P Q (kA.ge le_rfl) (gA.ge (by decide)) (va2.ge (by decide))
    P.ia Q.ia).at_left gA (by decide)
  have hs : At va s₀ 0 := base.ya
  rw [show H P Q-1 = J P Q + (T P*T Q)*(G P Q/s₀^2) by unfold H;ring]
  exact ((ja P Q).weaken (by decide)).add ((P.ta.mul Q.ta).mul
    ((hf.div (hs.pow 2)).ge le_rfl))

lemma hb : Dv vb (H P Q-1-8*(T P*T Q)) 8 := by
  have hh := near_G P Q (kB.ge le_rfl) (gB.ge (by decide)) (vb2.ge (by decide))
    P.ib Q.ib
  have hs : At vb s₀ 0 := base.yb
  have h0 : Dv vb (s₀^2-1) 6 := by
    rw [← kg,show 1+g+k-1=g+k by ring]
    exact (gB.ge le_rfl).add (kB.ge (by decide))
  have hg : Dv vb (G P Q/s₀^2-8) 8 := by
    rw [show G P Q/s₀^2-8=(G P Q-g+(g-8)-2^3*(s₀^2-1))/s₀^2 by
      have := hs.nz; field_simp;ring]
    exact (((hh.weaken (by decide)).add g8).sub
      ((((vb2.pow 3).ge le_rfl).mul h0).weaken (by decide))).div (hs.pow 2)
  rw [show H P Q-1-8*(T P*T Q) = J P Q + (T P*T Q)*(G P Q/s₀^2-8) by unfold H; ring]
  exact ((jb P Q).weaken (by decide)).add ((P.tB.mul Q.tB).mul hg)

lemma hb' : Dv vb (H P Q-1) 6 := by
  have h8 : At vb 8 6 := by rw [show (8:K)=2^3 by norm_num]; exact vb2.pow 3
  simpa using ((hb P Q).weaken (show (6:ℤ) ≤ 8 by decide)).add
    ((h8.ge le_rfl).mul (P.tB.mul Q.tB))

lemma la : At va (H P Q) 0 := (ha P Q).at_left (At.one va) (by decide)
lemma lb : At vb (H P Q) 0 := (hb' P Q).at_left (At.one vb) (by decide)

def plus : Pt where
  x := L P Q/N P Q
  y := M P Q/N P Q^2
  eq := by
    have he : N P Q^4 + g*N P Q^2*L P Q^2 + k*L P Q^4=M P Q^2 :=
      plus_identity _ _ _ _ _ _ P.eq Q.eq
    have hn := (na P Q).nz
    simp only [div_pow]
    rw [← he]
    field_simp
  ia := ((P.ia.mul (Q.ya.ge le_rfl)).add (Q.ia.mul (P.ya.ge le_rfl))).div (na P Q)
  ib := ((P.ib.mul (Q.yb.ge le_rfl)).add (Q.ib.mul (P.yb.ge le_rfl))).div (nb P Q)

lemma plus_eq : T (plus P Q) = (T P+T Q)*N P Q/H P Q := by
  have hp := P.ya.nz
  have hq := Q.ya.nz
  have hs : s₀ ≠ 0 := base.ya.nz
  have hn := (na P Q).nz
  have hm : M P Q = P.y*Q.y * H P Q := by
    unfold H M T
    field_simp
  change (L P Q/N P Q)*s₀/(M P Q/N P Q^2) = _
  rw [hm]
  have hh := (la P Q).nz
  unfold L T
  field_simp

lemma plus_va {n : ℤ} (h : At va (T P+T Q) n) : At va (T (plus P Q)) n := by
  rw [plus_eq];simpa using (h.mul (na P Q)).div (la P Q)

lemma plusA {n : ℤ} (h : Dv va (T P+T Q) n) :
    Dv va (T (plus P Q)-(T P+T Q)) (n+4) := by
  have h1 : Dv va (N P Q-H P Q) 4 := by
    have h2 := ((ja P Q).neg.weaken (show (4:ℤ) ≤ 8 by decide)).sub
      ((ha P Q).weaken (by decide))
    convert h2 using 1;unfold N;ring
  rw [plus_eq,show (T P+T Q)*N P Q/H P Q-(T P+T Q)=
    (T P+T Q)*(N P Q-H P Q)/H P Q by have := (la P Q).nz;field_simp]
  exact ((h.mul h1).div (la P Q)).weaken (by omega)

lemma plusB {n : ℤ} (h : Dv vb (T P+T Q) n) (r : K) (hr : Dv vb (T P*T Q-r) 2) :
    Dv vb (T (plus P Q)-(T P+T Q)*(1+8*r)) (n+8) := by
  have h8 : At vb 8 6 := by rw [show (8:K)=2^3 by norm_num]; exact vb2.pow 3
  have h0 : Dv vb r 0 := by
    simpa using (P.tB.mul Q.tB).sub (hr.weaken (by decide))
  have h1 : Dv vb (N P Q-(1+8*r)*H P Q) 8 := by
    have h2 := (((jb P Q).neg.weaken (show (8:ℤ) ≤ 14 by decide)).sub (hb P Q)).sub
      ((h8.ge le_rfl).mul hr)
    have h3 := h2.sub ((((h8.ge le_rfl).mul h0).mul (hb' P Q)).weaken (by decide))
    have h4 := h3.sub ((((vb2.mul h8).ge le_rfl).mul h0).weaken (by decide))
    convert h4 using 1
    unfold N
    ring
  rw [plus_eq,show (T P+T Q)*N P Q/H P Q-(T P+T Q)*(1+8*r)=
    (T P+T Q)*(N P Q-(1+8*r)*H P Q)/H P Q by have := (lb P Q).nz;field_simp]
  exact ((h.mul h1).div (lb P Q)).weaken (by omega)

/- 下降说明非零参数总满足 v_b(T) = 2 v_a(T)。加法公式将其推广到两参数之差。 -/

lemma step_info {z : K} {m n : ℤ} (hx : At va z m) (hy : At vb z n)
    (hn : 2 ≤ n) (h : Quartic false z) :
    1 ≤ m ∧ (2 < n → 4 ≤ n ∧ 2 ≤ m) := by
  have a1 : ∀ {t : K} {i j : ℤ}, At va t i → At vb t j → 2 ≤ j → Quartic false t → 1 ≤ i := by
    intro t i j ha hb hi ht
    rcases descend ha hb hi ht with ⟨_,_,e⟩|⟨e,_⟩
    · exact e rfl
    · exact e
  refine ⟨a1 hx hy hn h,?_⟩
  intro h'
  rcases descend hx hy hn h with ⟨he,_⟩|⟨_,e,z',q,a',b'⟩
  · omega
  have h4 := e rfl
  exact ⟨h4,by have := a1 a' b' (by omega) q;omega⟩

lemma order0 (R : Pt) {n i : ℤ} (ha : At va (T R) i) (hb : At vb (T R) n)
    (h0 : i = 0) : n = 0 := by
  have h := hb.of_ge R.tB
  obtain ⟨s,hs⟩ := At.get va (R.nonzero ha.nz)
  obtain ⟨t,ht⟩ := At.get vb (R.nonzero hb.nz)
  have := ha.uniq (R.txa hs)
  have := hb.uniq (R.txb ht)
  by_contra hn
  have g := (step_info (hA.mul hs) (hB.mul ht) (by omega) R.quare).2 (by omega)
  omega

lemma order0' (R : Pt) {i : ℤ} (ha : At va (T R) i) (hb : At vb (T R) 0) :
    i = 0 := by
  have h := ha.of_ge R.ta
  by_contra hn
  have hv : At va (T (plus base R)) 0 :=
    plus_va _ _ ((show At va (T base) 0 by rw [tb];exact At.one _).add (ha.ge le_rfl) (by omega))
  obtain ⟨n,hg⟩ := At.get vb hv.nz
  have h' : Dv vb (T base+T R) 1 := by
    rw [tb,add_comm]
    simpa using Dv.bump hb (At.one vb).neg
  have hh : Dv vb (T (plus base R)) 1 := by
    rw [plus_eq]; exact (h'.mul ((nb base R).ge le_rfl)).div (lb base R)
  have := order0 _ hv hg rfl
  have := hg.of_ge hh
  omega

lemma balance_raw {z : K} {m n : ℤ} (ha : At va z m) (hb : At vb z n)
    (hn : 2 ≤ n) (hz : Quartic false z) : n = 2*m := by
  by_cases e : n = 2
  · subst n
    obtain ⟨s,hs⟩ := (show Sq _ from hz)
    have hm := (step_info ha hb le_rfl hz).1
    let R : Pt := ⟨z/h₀,s,by
      rw [← hs]
      unfold g k
      have := hA.nz
      field_simp, (ha.div hA).ge (by omega),(hb.div hB).ge (by decide)⟩
    have hv : At vb R.x 0 := hb.div hB
    have hu : At va R.x (m-1) := ha.div hA
    have := order0' R (R.txa hu) (R.txb hv)
    omega
  · rcases descend ha hb (by omega) hz with ⟨h,_⟩|⟨_,h,t,ht,ha',hb'⟩
    · omega
    have := h rfl
    have h2 : 2 ≤ n-2 := by omega
    have := balance_raw ha' hb' h2 ht
    omega

termination_by n.toNat
decreasing_by omega

lemma balance (R : Pt) {i j : ℤ} (ha : At va (T R) i) (hb : At vb (T R) j) :
    j = 2*i := by
  obtain ⟨s,hs⟩ := At.get va (R.nonzero ha.nz)
  obtain ⟨t,ht⟩ := At.get vb (R.nonzero hb.nz)
  have := ha.uniq (R.txa hs)
  have := hb.uniq (R.txb ht)
  have := ht.of_ge R.ib
  have := balance_raw (hA.mul hs) (hB.mul ht) (by omega) R.quare
  omega

lemma bridge (P : Pt) {n : ℤ} (h : Dv va (T P) n) : Dv vb (T P) (2*n) := by
  by_cases hz : T P = 0
  · rw [hz]; exact Dv.z _ _
  obtain ⟨i,hi⟩ := At.get va hz
  obtain ⟨j,hj⟩ := At.get vb hz
  have := balance P hi hj
  exact hj.ge (by have := hi.of_ge h;omega)

/- 从基点出发反复倍加，逐位逼近有理数 q。在 a 处逼近 q 时，在 b 处逼近的是 9q。 -/

def zeroP : Pt := ⟨0,1,by ring,Dv.z _ _,Dv.z _ _⟩

lemma transfer (P Q : Pt) {i : ℤ} (h : Dv va (T P-T Q) i) :
    Dv vb (T P-T Q) (2*i) := by
  rw [sub_eq_add_neg,← to_neg] at h ⊢
  have h1 : Dv va (T (plus P (opp Q))) i := by
    rw [plus_eq]
    simpa using (h.mul ((na P (opp Q)).ge le_rfl)).div (la P (opp Q))
  have h2 := bridge _ h1
  rw [plus_eq] at h2
  have hh := (h2.mul ((lb P (opp Q)).ge le_rfl))
  rw [div_mul_cancel₀ _ (lb P (opp Q)).nz] at hh
  simpa using hh.reduce (nb P (opp Q))

lemma plus_deep (P Q : Pt) {i : ℤ} (h : Dv vb (T P+T Q) i) (g : Dv vb (T P) 2) :
    Dv vb (T (plus P Q)-(T P+T Q)) (i+8) := by
  simpa using plusB P Q h 0 (by simpa using g.mul Q.tB)

lemma nineB : At vb 9 0 := by simpa using (odd_val (z := 9) (by decide)).2

lemma dbl (i : ℕ) (hi : 1 ≤ i) : ∃ P : Pt, Dv va (T P-2^i) (i+4) ∧
    Dv vb (T P-9*2^i) (2*i+8) := by
  induction i, hi using Nat.le_induction with
  | base =>
    refine ⟨plus base base,?_,?_⟩
    · simpa [tb,one_add_one_eq_two] using plusA base base (n := 1) (by
        rw [tb,one_add_one_eq_two]; exact va2.ge le_rfl)
    · have hv := plusB base base (n := 2) (by
        rw [tb,one_add_one_eq_two]; exact vb2.ge le_rfl) 1 (by rw [tb];simp [Dv])
      norm_num [tb] at hv ⊢
      exact hv
  | succ i hi ih =>
    obtain ⟨P,ha,hb⟩ := ih
    have ht : At va (T P) i := ha.at_left (by simpa using va2.pow i) (by omega)
    have hu := bridge P (ht.ge le_rfl)
    have h1 : Dv va (T P+T P) (i+1) := by
      rw [← two_mul];exact (va2.mul ht).ge (by omega)
    have h2 : Dv vb (T P+T P) (2*(i:ℤ)+2) := by
      rw [← two_mul];exact ((vb2.ge le_rfl).mul hu).weaken (by omega)
    refine ⟨plus P P,?_,?_⟩
    · apply ((plusA _ _ h1).weaken (by push_cast;omega)).chain
      convert (ha.times va2).weaken (j := ((i+1:ℕ):ℤ)+4) (by push_cast;omega) using 1
      ring
    · apply ((plus_deep _ _ h2 (hu.weaken (by omega))).weaken (by push_cast; omega)).chain
      convert (hb.times vb2).weaken (j := 2*((i+1:ℕ):ℤ)+8) (by push_cast;omega) using 1
      ring

lemma approx (q : ℚ) (i d : ℕ) (hi : 1 ≤ i) (hd : d ≤ 4) (h : Dv va q i) :
    ∃ P : Pt, Dv va (T P-q) (i+d) ∧ Dv vb (T P-9*q) (2*(i+d)) := by
  induction d generalizing q i with
  | zero =>
    refine ⟨zeroP,?_,?_⟩
    · simpa [T,zeroP] using h.neg
    · simpa [T,zeroP] using ((nineB.ge le_rfl).mul (rat_D h)).neg
  | succ d ih =>
    have e : d ≤ 4 := by omega
    by_cases hn : At va q i
    · let q' := q-2^i
      have hr : Dv va q' ((i+1:ℕ):ℤ) := by
        unfold q'
        rw [Rat.cast_sub,Rat.cast_pow,Rat.cast_ofNat,Nat.cast_add,Nat.cast_one]
        exact bumpA hn (by simpa using va2.pow i)
      obtain ⟨P,hp,hp'⟩ := dbl i hi
      obtain ⟨Q,hq,hq'⟩ := ih q' (i+1) (by omega) e hr
      have h1 : Dv va (T P) i := (hp.at_left (by simpa using va2.pow i) (by omega)).ge le_rfl
      have h2 : Dv va (T Q) i := by
        simpa using (hq.weaken (show (i:ℤ) ≤ _ by omega)).add (hr.weaken (by omega))
      have h3 := (bridge P h1).add (bridge Q h2)
      unfold q' at hq hq'
      rw [Rat.cast_sub,Rat.cast_pow,Rat.cast_ofNat] at hq hq'
      refine ⟨plus P Q,?_,?_⟩
      · apply ((plusA _ _ (h1.add h2)).weaken (by omega)).chain
        rw [show T P+T Q-(q:K) = T P-2^i+(T Q-(q-2^i)) by ring]
        exact (hp.weaken (by omega)).add (hq.weaken (by omega))
      · apply ((plus_deep _ _ h3 ((bridge P h1).weaken (by omega))).weaken (by omega)).chain
        rw [show T P+T Q-9*(q:K) = T P-9*2^i+(T Q-9*(q-2^i)) by ring]
        exact (hp'.weaken (by omega)).add (hq'.weaken (by omega))
    · obtain ⟨P,h1,h2⟩ := ih q (i+1) (by omega) e ((h.up hn).weaken (by omega))
      exact ⟨P,h1.weaken (by omega),h2.weaken (by omega)⟩

lemma deep (P : Pt) {q : ℚ} {i : ℤ} (hi : 1 ≤ i) (h : At va q i)
    (hp : Dv va (T P-q) (i+4)) : Dv vb (T P-9*q) (2*i+8) := by
  obtain ⟨Q,h1,h2⟩ := approx q i.toNat 4 (by omega) (by decide) (h.ge (by omega))
  have t := transfer P Q (hp.chain (h1.rev.weaken (by omega)))
  exact (t.weaken (by omega)).chain (h2.weaken (by omega))

/- 用参数平方的精确赋值排除其余横坐标。对单位先减去基点。 -/

lemma T_square (P : Pt) :
    (T P)^2 - P.x^2 = (P.x^2 * ((1-P.x^2)*(g+k*(P.x^2+1)))) / P.y^2 := by
  have hn := P.ya.nz
  unfold T
  rw [div_pow,mul_pow,← kg]
  field_simp
  rw [P.eq]
  ring

lemma T_A (P : Pt) {i j : ℤ} (hx : At va P.x i) (hh : Dv va (1-P.x^2) j)
    (hj : 0 ≤ j) :
    Dv va (T P-P.x) (i+j+4) ∨ Dv va (-T P-P.x) (i+j+4) := by
  have hu : Dv va ((P.x)^2+1) 0 := (P.ia.pow 2).add ((At.one va).ge le_rfl)
  have hv := gA.add ((kA.ge le_rfl).mul hu) (by decide)
  have ht : Dv va ((P.x+T P)*(P.x-T P)) (2*i+j+5) := by
    rw [show (P.x+T P)*(P.x-T P) = -((T P)^2-P.x^2) by ring,T_square]
    exact ((((hx.pow 2).ge le_rfl).mul (hh.mul (hv.ge le_rfl))).div (P.ya.pow 2)).neg.weaken
      (by omega)
  have hs : At va (P.x+T P+(P.x-T P)) (1+i) := by
    rw [show P.x+T P+(P.x-T P)=2*P.x by ring]
    exact va2.mul hx
  rcases one_val_sum hs ht (by omega) with ⟨_,h⟩|⟨_,h⟩
  · exact Or.inl (h.rev.weaken (by omega))
  · right
    rw [show -T P-P.x= -(P.x+T P) by ring]
    exact h.neg.weaken (by omega)

lemma T_B (P : Pt) {i j : ℤ} (hx : At vb P.x i) (hh : At vb (1-P.x^2) j) :
    At vb ((T P)^2 - P.x^2) (2*i+j+6) := by
  have hu : Dv vb ((P.x)^2+1) 0 := (P.ib.pow 2).add ((At.one vb).ge le_rfl)
  have hv := gB.add ((kB.ge le_rfl).mul hu) (by decide)
  rw [T_square]
  convert ((hx.pow 2).mul (hh.mul hv)).div (P.yb.pow 2) using 1
  omega

def reverseY (P : Pt) : Pt := ⟨P.x,-P.y,by rw [neg_sq,P.eq],P.ia,P.ib⟩
lemma oriented (P : Pt) {i j : ℤ} (hx : At va P.x i) (hh : Dv va (1-P.x^2) j)
    (hj : 0 ≤ j) : ∃ Q : Pt, Q.x=P.x ∧ Dv va (T Q-Q.x) (i+j+4) := by
  rcases T_A P hx hh hj with h|h
  · exact ⟨P,rfl,h⟩
  · refine ⟨reverseY P,rfl,?_⟩
    change Dv va (P.x*s₀/(-P.y)-P.x) _
    rw [show P.x*s₀/(-P.y) = -T P by unfold T;ring]
    exact h

lemma deep_exclude (P : Pt) (q : ℚ) (hp : P.x = q) {i : ℤ}
    (hq : At va q i) (hi : 1 ≤ i) : False := by
  have hqa : At va P.x i := by rwa [hp]
  have hx : Dv va (1-P.x^2) 0 := ((At.one va).ge le_rfl).sub (P.ia.pow 2)
  obtain ⟨Q,e,h⟩ := oriented P hqa hx le_rfl
  rw [e,hp,add_zero] at h
  have hd := deep Q hi hq h
  have hy : At vb Q.x (2*i) := by rw [e,hp]; exact rat_B hq
  have hv := T_B Q hy ((At.one vb).sub ((hy.pow 2).ge le_rfl) (by omega))
  have hu : Dv vb (T Q+9*q) (2*i) := by
    rw [show T Q+9*q=T Q-9*q+2*9*q by ring]
    exact (hd.weaken (by omega)).add (((vb2.mul nineB).mul (rat_B hq)).ge (by omega))
  have hh : Dv vb ((T Q)^2-Q.x^2) (4*i+8) := by
    rw [e,hp,show (T Q)^2-(q:K)^2=(T Q-9*q)*(T Q+9*q)+2^4*5*(q:K)^2 by ring]
    have h5 : Dv vb 5 0 := by simpa using vb_int 5
    exact ((hd.mul hu).weaken (by omega)).add
      (((((vb2.pow 4).ge le_rfl).mul h5).mul (((rat_B hq).pow 2).ge le_rfl)).weaken (by omega))
  have := hv.of_ge hh
  omega

lemma unit_transfer (P : Pt) {q : ℚ} {i : ℤ} (hi : 2 ≤ i)
    (hq : At va ((q:K)-1) i) (h : Dv va (T P-q) (i+4)) :
    Dv vb (T P-q) (2*i+8) := by
  let R := plus P (opp base)
  have ht : At va (T P + T (opp base)) i := by
    rw [to_neg,tb,← sub_eq_add_neg]
    apply Dv.at_left _ hq (show i < i+4 by omega)
    rwa [sub_sub_sub_cancel_right]
  have hb : Dv vb (T P-1) (2*i) := by
    have hu := transfer P base (i := i) (by rw [tb];simpa [to_neg,tb,sub_eq_add_neg] using ht.ge le_rfl)
    rwa [tb] at hu
  have ha : Dv va (T R-((q:K)-1)) (i+4) := by
    apply (plusA P (opp base) (ht.ge le_rfl)).chain
    rwa [to_neg,tb,← sub_eq_add_neg,sub_sub_sub_cancel_right]
  have he := deep R (q := q-1) (i := i) (by omega)
    (by rw [Rat.cast_sub,Rat.cast_one]; exact hq)
    (by rw [Rat.cast_sub,Rat.cast_one]; exact ha)
  rw [Rat.cast_sub,Rat.cast_one] at he
  have hg : Dv vb (T P*T (opp base)-1) 2 := by
    rw [to_neg,tb,show T P * -1-1= -(T P-1)-2 by ring]
    exact (hb.neg.weaken (by omega)).sub (vb2.ge le_rfl)
  have hv := plusB P (opp base) (n := 2*i)
    (by rwa [to_neg,tb,← sub_eq_add_neg]) 1 hg
  rw [to_neg,tb] at hv
  have hw := hv.rev.chain he
  rw [show (T P + -1)*(1+8*1)-9*((q:K)-1)=(T P-q)*9 by ring] at hw
  exact (hw.reduce nineB).weaken (by omega)

lemma unit_exclude (P : Pt) (q : ℚ) (hp : P.x = q) {i : ℤ}
    (hq : At va ((q:K)-1) i) (hi : 2 ≤ i) : False := by
  have hqa : At va P.x 0 := by rw [hp];exact (hq.ge le_rfl).at_left (At.one va) (by omega)
  have hx : Dv va (1-P.x^2) i := by
    rw [hp,show 1-(q:K)^2= -((q:K)-1)*((q:K)+1) by ring]
    exact ((hq.neg.ge le_rfl).mul
      ((show Dv va q 0 by rw [← hp];exact P.ia).add ((At.one va).ge le_rfl))).weaken (by omega)
  obtain ⟨Q,e,h⟩ := oriented P hqa hx (by omega)
  rw [e,hp,zero_add] at h
  have hd := unit_transfer Q hi hq h
  have hv : At vb ((q:K)-1) (2*i) := by
    have H := rat_B (q := q-1) (i := i)
    rw [Rat.cast_sub,Rat.cast_one] at H; exact H hq
  have hw : At vb (1-Q.x^2) (2*i+2) := by
    rw [e,hp,show 1-(q:K)^2= -((q:K)-1)*(2+((q:K)-1)) by ring]
    exact hv.neg.mul (vb2.add (hv.ge le_rfl) (by omega))
  have hu : At vb Q.x 0 := by rw [e,hp];exact (hv.ge le_rfl).at_left (At.one vb) (by omega)
  have ht := T_B Q hu hw
  have hh : Dv vb (T Q + (q:K)) 2 := by
    rw [show T Q+(q:K)=T Q-q+2*q by ring]
    rw [e,hp] at hu
    exact (hd.weaken (by omega)).add ((vb2.mul hu).ge le_rfl)
  rw [e,hp, sq_sub_sq,mul_comm (T Q + _)] at ht
  have := ht.of_ge (hd.mul hh)
  omega

lemma classify (P : Pt) (q : ℚ) (hp : P.x = q) : q^2 = 0 ∨ q^2 = 1 := by
  by_cases hq : q = 0
  · left; simp [hq]
  right
  obtain ⟨i,hi,hb⟩ := rat_val hq
  have hh := P.ia
  rw [hp] at hh
  have hk := hi.of_ge hh
  by_cases h : 1 ≤ i
  · exact (deep_exclude P q hp hi h).elim
  have hi' : At va q 0 := by convert hi using 1;omega
  by_contra hn
  have h1 : (q:K) ≠ 1 := by
    intro e
    apply hn
    have : q = 1 := by exact_mod_cast e
    simp [this]
  have h2 : (-(q:K)) ≠ 1 := by
    intro e
    apply hn
    have : -q = 1 := by exact_mod_cast e
    rw [← neg_sq, this,one_pow]
  by_cases h3 : At va ((q:K)-1) 1
  · have ht := bumpA h3 va2.neg
    rw [show (q:K)-1- -2= -(-(q:K)-1) by ring] at ht
    obtain ⟨m,hm⟩ := At.get va (sub_ne_zero.mpr h2)
    apply unit_exclude (opp P) (-q) (by simp [opp,hp]) (i := m)
    · rwa [Rat.cast_neg]
    · exact hm.neg.of_ge ht
  · obtain ⟨m,hm⟩ := At.get va (sub_ne_zero.mpr h1)
    exact unit_exclude P q hp hm (hm.of_ge ((resA hi').up h3))

lemma even_result {x : ℚ} {y : K} {i : ℤ} (hx : At va x i) (hi : 2 ≤ i)
    (he : 2*y^2=(x:K)^6-(x:K)^2+2) : x^2 = 0 ∨ x^2 = 16/49 := by
  have hb := rat_B hx
  have hv : Dv vb ((x:K)^2-a- -a) (0+5) := by
    rw [sub_neg_eq_add, sub_add_cancel]
    exact (hb.pow 2).ge (by omega)
  have hh : Supported (A*B) (-a) := by simpa using sup_neg.mul sup_A
  have hp : 0 < ρ (-a) := by rw [map_neg];linarith [aneg]
  obtain ⟨s,hs⟩ := lift_poly he hh hp vb_a.neg hv
  let q : ℚ := 7*x/4
  have h0 : (q:K) = 7*x/4 := by
    unfold q
    rw [Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_ofNat]
  have ha' : Dv va q 0 := by
    rw [h0,show (4:K)=2^2 by norm_num]
    exact ((v7.1.mul hx).div (va2.pow 2)).ge (by omega)
  have hb' : Dv vb q 0 := rat_D ha'
  have hg : (s/2)^2 = 1+g*(q:K)^2+k*(q:K)^4 := by
    rw [div_pow,← hs,h0]
    unfold g k h₀ cf cg delta poly w
    simp only [Bool.false_eq_true,↓reduceIte]
    linear_combination (-a*(x:K)^4/4 - 1/2)*aeq
  let R : Pt := ⟨q,s/2,hg,ha',hb'⟩
  have hs' := classify R q rfl
  unfold q at hs'
  rcases hs' with hs'|hs'
  · left;linear_combination 16/49*hs'
  · right;linear_combination 16/49*hs'
end EvenPart

lemma val_range {x y : K} {i : ℤ} (hx : At va x i)
    (he : 2*y^2=x^6-x^2+2) : i = 0 ∨ 2 ≤ i := by
  have hn : 0 ≤ i := by
    by_contra! hi
    have h := ((hx.pow 6).diff (hx.pow 2) (by omega)).add (va2.ge le_rfl) (by omega)
    rw [← he] at h
    obtain ⟨j,hj⟩ := At.get va (x := y) (by intro g; apply h.nz;simp [g])
    have := h.uniq (va2.mul (hj.pow 2)); omega
  by_contra! h
  have hi : i = 1 := by omega
  subst i
  have hg := (hx.pow 2).diff (hx.pow 6) (by decide)
  have hg' := (hg.div va2).neg
  rw [show -((x^2-x^6)/2)=y^2-1 by linear_combination -he/2] at hg'
  have hv := (At.one va).add (hg'.ge le_rfl) (by decide)
  rw [add_sub_cancel] at hv
  have hy := EvenPart.unit_sq hv rfl
  have := hg'.of_ge (va_sq hy)
  norm_num at this

theorem all_x (x y : ℚ) (h : 2*y^2=x^6-x^2+2) :
    x^2 = 0 ∨ x^2 = 1 ∨ x^2 = 9 ∨ x^2 = 16/49 := by
  by_cases hz : x = 0
  · simp [hz]
  have he : 2*(y:K)^2=(x:K)^6-(x:K)^2+2 := by exact_mod_cast h
  obtain ⟨i,hi,_⟩ := rat_val hz
  rcases val_range hi he with rfl|hi'
  · have ho : x^2=1 ∨ x^2=9 := by exact_mod_cast odd_result hi he
    exact ho.elim (fun h => .inr (.inl h)) (fun h => .inr (.inr (.inl h)))
  · exact (EvenPart.even_result hi hi' he).elim Or.inl (fun h => .inr (.inr (.inr h)))

end Mo210278
end

theorem OMA.solution : type_of% @OMA.S_mo_210278_c2.main :=
  Mo210278.classify_of_abscissae Mo210278.all_x
