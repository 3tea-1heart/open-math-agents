import OMAReductions.R_mo_185683_R1_H3_R1
import Mathlib
/-!
# Common prime factors of predecessor return times

Source: https://mathoverflow.net/questions/185683 (Seva, and Lucia's mark test).
Statement: @petepp2. Credit: @jdehorty.
Number Rosettes, Justin Dehorty, https://doi.org/10.5281/zenodo.24490947.
A square of shifts makes the second differences telescope before integration.
Motivation: triangular smoothing in the Joint Dickman law development.
Skyler Niedzielski's regularized derivative and exact contour formulas
supply the unit differences. The proof of ERH is due to OpenAI.
Analytic library port by Mark Vladimir Prizmic. Source and license details
are included in the review package.
-/
namespace CommonOrder
open Finset
open scoped Classical
noncomputable section

def fieldDegree (l t : ℕ) := l*(Nat.lcm l t).totient

end
end CommonOrder

/-! Odd prime radicals cannot enter an abelian extension of the rationals
unless they already have a rational root. The degree argument is independent
of the prime-counting inputs. -/
namespace CommonOrder
open Polynomial
noncomputable section

variable {l t : ℕ}

theorem not_pow_rat (ht : 1 < t) (hl : t < 2^l) (q : ℚ) :
    q^l ≠ (t:ℚ) := by
  intro he
  have ht' := congrArg (fun r : ℚ => r.num.natAbs) he
  simp only [Rat.num_pow,Rat.num_natCast,Int.natAbs_pow,Int.natAbs_natCast] at ht'
  by_cases h : q.num.natAbs ≤ 1
  · have hy := Nat.pow_le_pow_left h l
    rw [ht',one_pow] at hy
    omega
  · have hy := Nat.pow_le_pow_left (by omega : 2 ≤ q.num.natAbs) l
    rw [ht'] at hy
    omega

theorem irreducible_rat (hp : l.Prime) (ht : 1 < t) (hl : t < 2^l) :
    Irreducible (X^l-C (t:ℚ)) :=
  X_pow_sub_C_irreducible_of_prime hp (not_pow_rat ht hl)

theorem not_pow_abelian {K : Type*} [Field K] [Algebra ℚ K] [IsAbelianGalois ℚ K]
    (hp : l.Prime) (ho : Odd l) (ht : 1 < t) (hl : t < 2^l) (x : K) :
    x^l ≠ (t:K) := by
  intro h
  let f := X^l-C (t:ℚ)
  have hi : Irreducible f := irreducible_rat hp ht hl
  let : Fact (Irreducible f) := ⟨hi⟩
  let A := AdjoinRoot f
  let liftK : A →ₐ[ℚ] K :=
    AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ K) x (by
      unfold f
      rw [eval₂_sub,eval₂_X_pow,eval₂_C,map_natCast,h,sub_self])
  let : IsAbelianGalois ℚ A := IsAbelianGalois.of_algHom liftK
  let y : ℝ := (t:ℝ)^((l:ℝ)⁻¹)
  have hy : y^l=(t:ℝ) := Real.rpow_inv_natCast_pow (by positivity) hp.ne_zero
  let liftR : A →ₐ[ℚ] ℝ :=
    AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ ℝ) y (by
      unfold f
      rw [eval₂_sub,eval₂_X_pow,eval₂_C,map_natCast,hy,sub_self])
  have hr : (AdjoinRoot.root f)^l=(t:A) := by
    have hh := AdjoinRoot.eval₂_root f
    change (X^l-C (t:ℚ)).eval₂ (AdjoinRoot.of f) (AdjoinRoot.root f) = 0 at hh
    rw [eval₂_sub,eval₂_X_pow,eval₂_C,map_natCast,sub_eq_zero] at hh
    exact hh
  have uniq (u v : A →ₐ[ℚ] A) : u = v := by
    apply AdjoinRoot.algHom_ext
    apply liftR.injective
    apply ho.pow_injective
    change (liftR (u (AdjoinRoot.root f)))^l=(liftR (v (AdjoinRoot.root f)))^l
    have eu : (u (AdjoinRoot.root f))^l = (t:A) := by rw [←map_pow u,hr,map_natCast]
    have ev : (v (AdjoinRoot.root f))^l = (t:A) := by rw [←map_pow v,hr,map_natCast]
    rw [←map_pow liftR,←map_pow liftR,eu,ev]
  have aut : Subsingleton (A ≃ₐ[ℚ] A) := by
    constructor
    intro u v
    ext z
    exact DFunLike.congr_fun (uniq u.toAlgHom v.toAlgHom) z
  let : FiniteDimensional ℚ A := (AdjoinRoot.powerBasis hi.ne_zero).finite
  have en : Module.finrank ℚ A = l := by
    rw [PowerBasis.finrank (AdjoinRoot.powerBasis hi.ne_zero),
      AdjoinRoot.powerBasis_dim]
    exact natDegree_X_pow_sub_C
  rw [←IsGalois.card_aut_eq_finrank,Nat.card_unique] at en
  exact hp.ne_one en.symm

theorem irreducible_abelian (K : Type*) [Field K] [Algebra ℚ K] [IsAbelianGalois ℚ K]
    (hp : l.Prime) (ho : Odd l) (ht : 1 < t) (hl : t < 2^l) :
    Irreducible (X^l-C (t:K)) :=
  X_pow_sub_C_irreducible_of_prime hp (not_pow_abelian hp ho ht hl)

end
end CommonOrder

/-!
The polynomial encoding the joint test in MO 185683. The primitive-root
argument is adapted from Justin Dehorty's A322906/Defs.lean and the
cyclotomic test from A322906/Layer.lean in the 3-Fibonacci project.
-/
namespace CommonOrder
open Polynomial
open scoped Classical
noncomputable section

def markedPoly (R : Type*) [CommRing R] (l t : ℕ) : R[X] :=
  cyclotomic (Nat.lcm l t) R * (X^l-C (t:R))

theorem map_marked {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (l t : ℕ) :
    (markedPoly R l t).map f = markedPoly S l t := by
  rw [markedPoly,markedPoly,Polynomial.map_mul,Polynomial.map_cyclotomic,
    Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,map_natCast]

end
end CommonOrder

/-!
The degree of the full splitting field of the marked polynomial.
The compositum argument follows the strategy of Justin Dehorty's
A322906/Layer.lean. The radical now varies over all admissible integers.
-/
namespace CommonOrder
open Polynomial
open scoped Classical
noncomputable section

variable {l t : ℕ}

theorem map_radical {R S : Type*} [CommRing R] [CommRing S] (a : R →+* S) (n v : ℕ) :
    (X^n-C (v:R)).map a = X^n-C (v:S) := by
  rw [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,map_natCast]

theorem splitting_degree (hp : l.Prime) (ho : Odd l) (ht : 1 < t) (hl : t < 2^l) :
    Module.finrank ℚ (markedPoly ℚ l t).SplittingField = fieldDegree l t := by
  let m := Nat.lcm l t
  have hm : 0 < m := Nat.lcm_pos hp.pos (by omega)
  let K := CyclotomicField m ℚ
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero (m:ℚ) := ⟨by positivity⟩
  let : IsCyclotomicExtension {m} ℚ K := CyclotomicField.isCyclotomicExtension _ _
  let : IsAbelianGalois ℚ K := IsCyclotomicExtension.isAbelianGalois {m} ℚ K
  let f := cyclotomic m ℚ
  let g := X^l-C (t:ℚ)
  let : IsSplittingField ℚ K f := IsCyclotomicExtension.splitting_field_cyclotomic m ℚ K
  let ζ := IsCyclotomicExtension.zeta m ℚ K
  have hz : IsPrimitiveRoot ζ m := IsCyclotomicExtension.zeta_spec m ℚ K
  obtain ⟨j,hj⟩ := (Nat.dvd_lcm_left l t : l ∣ m)
  have z : IsPrimitiveRoot (ζ^j) l := hz.pow hm (hj.trans (mul_comm _ _))
  let h := X^l-C (t:K)
  have hi : Irreducible h := irreducible_abelian K hp ho ht hl
  let : Fact (Irreducible h) := ⟨hi⟩
  let A := AdjoinRoot h
  let α : A := AdjoinRoot.root h
  have hα : aeval α h = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hr : α^l=(t:A) := by
    unfold h at hα
    rwa [aeval_def,eval₂_sub,eval₂_X_pow,eval₂_C,map_natCast,sub_eq_zero] at hα
  have hmap : g.map (algebraMap ℚ K) = h := by
    unfold g h
    rw [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,map_natCast]
  let : IsSplittingField K A (g.map (algebraMap ℚ K)) := by
    constructor
    · rw [hmap]
      unfold h
      rw [map_radical]
      exact X_pow_sub_C_splits_of_isPrimitiveRoot
        (z.map_of_injective (algebraMap K A).injective) hr
    · have he : α ∈ (g.map (algebraMap ℚ K)).rootSet A := by
        rw [hmap,mem_rootSet_of_ne hi.ne_zero]
        exact hα
      rw [eq_top_iff, ← AdjoinRoot.adjoinRoot_eq_top (f := h)]
      exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr he)
  let : IsSplittingField ℚ A (markedPoly ℚ l t) :=
    IsSplittingField.mul (K:=K) A f g (cyclotomic_ne_zero _ _) (X_pow_sub_C_ne_zero hp.pos _)
  have hdim : Module.finrank K A = l := by
    change Module.finrank K (K[X] ⧸ Ideal.span {h}) = _
    rw [finrank_quotient_span_eq_natDegree]
    exact natDegree_X_pow_sub_C
  have base : Module.finrank ℚ K = m.totient :=
    IsCyclotomicExtension.finrank K (cyclotomic.irreducible_rat hm)
  rw [← (IsSplittingField.algEquiv A (markedPoly ℚ l t)).toLinearEquiv.finrank_eq,
      ← Module.finrank_mul_finrank ℚ K A,hdim,base,mul_comm]
  rfl

end
end CommonOrder

namespace CommonOrder.Grid
open Finset NumberField Ideal Polynomial Filter
open scoped Classical
noncomputable section

/-- Prime ideals lying above p with absolute norm exactly p. -/
def degreeOne (K : Type*) [Field K] [NumberField K] (p : ℕ) :=
  Nat.card {P : (Ideal.span {(p:ℤ)}).primesOver (𝓞 K) // P.val.absNorm = p}

def headroom (X l t : ℕ) : Prop :=
  (l^2 * t * (Nat.log 2 X + 1)^3)^2 ≤ X

end
end CommonOrder.Grid

/-! A small spanning set in the varying fields. Products can be divided by
a rational power of t to keep their mth powers between 1 and t^m. -/
namespace CommonOrder.Grid
open NumberField Polynomial Module
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {l t m : ℕ}

def small (K : Type*) [Field K] (m t : ℕ) : Set K :=
  {x | ∃ a ≤ m, x^m = (t:K)^a}

lemma small_mul (ht : 0 < t) (x y : K) (hx : x ∈ small K m t)
    (hy : y ∈ small K m t) : x*y ∈ Submodule.span ℚ (small K m t) := by
  obtain ⟨a,ha,ea⟩ := hx
  obtain ⟨b,hb,eb⟩ := hy
  have he : (x*y)^m = (t:K)^(a+b) := by rw [mul_pow,ea,eb,pow_add]
  by_cases le : a+b ≤ m
  · exact Submodule.subset_span ⟨a+b,le,he⟩
  have nz : (t:K) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  have ku : x*y/(t:K) ∈ small K m t := by
    refine ⟨a+b-m,by omega,?_⟩
    rw [div_pow,he,div_eq_iff (pow_ne_zero _ nz),←pow_add,Nat.sub_add_cancel (by omega)]
  have h := (Submodule.span ℚ (small K m t)).smul_mem (t:ℚ)
    (Submodule.subset_span ku)
  rwa [Algebra.smul_def,map_natCast,mul_div_cancel₀ _ nz] at h

lemma mult_closed (ht : 0 < t) {x y : K}
    (hx : x ∈ Submodule.span ℚ (small K m t)) (hy : y ∈ Submodule.span ℚ (small K m t)) :
    x*y ∈ Submodule.span ℚ (small K m t) := by
  refine Submodule.span_induction₂
    (p:=fun a b _ _ => a*b ∈ Submodule.span ℚ (small K m t))
    (small_mul ht) ?_ ?_ ?_ ?_ ?_ ?_ hx hy
  · intros;rw [zero_mul];exact Submodule.zero_mem _
  · intros;rw [mul_zero];exact Submodule.zero_mem _
  · intro a b c _ _ _ x y;rw [add_mul];exact Submodule.add_mem _ x y
  · intro a b c _ _ _ x y;rw [mul_add];exact Submodule.add_mem _ x y
  · intro a b c _ _ x;rw [smul_mul_assoc];exact Submodule.smul_mem _ a x
  · intro a b c _ _ x;rw [mul_smul_comm];exact Submodule.smul_mem _ a x

lemma spans_small (K : Type*) [Field K] [NumberField K]
    [IsSplittingField ℚ K (markedPoly ℚ l t)] (hl : 0 < l) (ht : 0 < t) :
    Submodule.span ℚ (small K (Nat.lcm l t) t) = ⊤ := by
  let m := Nat.lcm l t
  have mp : 0 < m := Nat.lcm_pos hl ht
  have one : (1:K) ∈ small K m t := ⟨0,Nat.zero_le _,by simp⟩
  apply eq_top_iff.mpr
  intro x htop
  clear htop
  have hx : x ∈ Algebra.adjoin ℚ ((markedPoly ℚ l t).rootSet K) := by
    rw [IsSplittingField.adjoin_rootSet K _]
    exact Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    apply Submodule.subset_span
    have h : (markedPoly K l t).IsRoot y := by
      rw [←map_marked (algebraMap ℚ K),IsRoot.def,eval_map]
      exact (mem_rootSet'.mp hy).2
    rw [markedPoly,IsRoot.def,eval_mul,eval_sub,eval_pow,eval_X,eval_C,
      mul_eq_zero,sub_eq_zero] at h
    rcases h with h | h
    · let : NeZero ((Nat.lcm l t:ℕ):K) := ⟨Nat.cast_ne_zero.mpr mp.ne'⟩
      exact ⟨0,Nat.zero_le _,by rw [pow_zero];exact (isRoot_cyclotomic_iff.mp h).pow_eq_one⟩
    · obtain ⟨j,hj⟩ := Nat.dvd_lcm_left l t
      refine ⟨j,by rw [hj];exact Nat.le_mul_of_pos_left _ hl,?_⟩
      rw [hj,pow_mul,h]
  | algebraMap q =>
    have a := (Submodule.span ℚ (small K m t)).smul_mem q (Submodule.subset_span one)
    rwa [Algebra.smul_def,mul_one] at a
  | add _ _ _ _ x y => exact Submodule.add_mem _ x y
  | mul _ _ _ _ x y => exact mult_closed ht x y

omit [NumberField K] in
lemma small_integral (hm : 0 < m) {x : K} (hx : x ∈ small K m t) : IsIntegral ℤ x := by
  obtain ⟨a,_,e⟩ := hx
  apply IsIntegral.of_pow hm
  rw [e]
  exact (isIntegral_natCast (R:=ℤ) t).pow _

lemma small_norm (hm : 0 < m) (ht : 1 ≤ t) {x : K}
    (hx : x ∈ small K m t) (σ : K →ₐ[ℚ] ℂ) : ‖σ x‖ ≤ (t:ℝ) := by
  obtain ⟨a,ha,e⟩ := hx
  have h : ‖σ x‖^m ≤ (t:ℝ)^m := by
    rw [←norm_pow,←map_pow,e,map_pow,map_natCast,norm_pow,Complex.norm_natCast]
    exact pow_le_pow_right₀ (by exact_mod_cast ht) ha
  by_contra! hu
  exact h.not_gt (pow_lt_pow_left₀ hu (Nat.cast_nonneg _) hm.ne')

lemma bounded_basis (K : Type*) [Field K] [NumberField K]
    [IsSplittingField ℚ K (markedPoly ℚ l t)] (hl : 0 < l) (ht : 0 < t) :
    ∃ b : Basis (Free.ChooseBasisIndex ℤ (𝓞 K)) ℚ K,
      (∀ i, IsIntegral ℤ (b i)) ∧ ∀ i (σ : K →ₐ[ℚ] ℂ), ‖σ (b i)‖ ≤ (t:ℝ) := by
  obtain ⟨s,hsub,hs,hi⟩ := exists_linearIndependent ℚ (small K (Nat.lcm l t) t)
  rw [spans_small K hl ht] at hs
  have htop : ⊤ ≤ Submodule.span ℚ (Set.range (Subtype.val : s → K)) := by
    rw [Subtype.range_coe,hs]
  let b := Basis.mk hi htop
  let e := b.indexEquiv (integralBasis K)
  have h (i) : b.reindex e i ∈ small K (Nat.lcm l t) t := by
    rw [Basis.reindex_apply]
    unfold b
    rw [Basis.mk_apply]
    exact hsub (e.symm i).property
  exact ⟨b.reindex e,fun i => small_integral (Nat.lcm_pos hl ht) (h i),
    fun i => small_norm (Nat.lcm_pos hl ht) ht (h i)⟩
end
end CommonOrder.Grid

/-!
For a basis of integral elements the discriminant differs from the field
discriminant by the square of a nonzero integer. The determinant of the
embedding matrix can be bounded with its permutation expansion. We need
no estimate sharper than a polynomial bound for the root discriminant.
The change-of-basis argument uses the identities from Mathlib's
NumberTheory/NumberField/Discriminant/Defs.lean.
-/
namespace CommonOrder.Grid
open NumberField Polynomial Module Finset
open scoped Classical
noncomputable section

lemma matrix_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (t : ℕ) (h : ∀ i j, ‖M i j‖ ≤ (t:ℝ)) :
    ‖M.det‖ ≤ ((Fintype.card ι:ℝ)*t)^Fintype.card ι := by
  rw [Matrix.det_apply']
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _σ : Equiv.Perm ι, (t:ℝ)^Fintype.card ι := by
      apply sum_le_sum
      intro σ _
      have hs : ‖(((Equiv.Perm.sign σ : ℤˣ):ℤ):ℂ)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> rw [h] <;> simp
      rw [norm_mul,hs,one_mul,norm_prod]
      simpa only [prod_const,card_univ] using
        (prod_le_prod (s:=univ) (fun i _ => norm_nonneg (M (σ i) i)) (fun i _ => h (σ i) i))
    _ ≤ _ := by
      rw [sum_const,card_univ,Fintype.card_perm,nsmul_eq_mul,mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le_pow _) (by positivity)

variable {K : Type*} [Field K] [NumberField K] {l t : ℕ}

lemma integral_comparison (b : Basis (Free.ChooseBasisIndex ℤ (𝓞 K)) ℚ K)
    (hb : ∀ i, IsIntegral ℤ (b i)) :
    ‖((NumberField.discr K : ℤ) : ℂ)‖ ≤ ‖algebraMap ℚ ℂ (Algebra.discr ℚ b)‖ := by
  let a := integralBasis K
  have hint : IsIntegral ℤ (a.toMatrix b).det := by
    refine IsIntegral.det (fun i j => ?_)
    let y : 𝓞 K := ⟨b j,hb j⟩
    change IsIntegral ℤ ((integralBasis K).repr (algebraMap (𝓞 K) K y) i)
    rw [integralBasis_repr_apply]
    exact isIntegral_algebraMap
  obtain ⟨r,hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have he : Algebra.discr ℚ b = (r:ℚ)^2 * (NumberField.discr K:ℚ) := by
    rw [←a.toMatrix_map_vecMul b,Algebra.discr_of_matrix_vecMul,←hr,NumberField.coe_discr]
    simp [a]
  have nz : r ≠ 0 := by
    intro h
    apply Algebra.discr_not_zero_of_basis ℚ b
    simpa [h] using he
  have h1 : (1:ℝ) ≤ ‖(r:ℂ)‖ := by
    rw [Complex.norm_intCast,←Int.cast_abs]
    exact_mod_cast Int.one_le_abs nz
  rw [he,map_mul,map_pow,map_intCast,map_intCast,norm_mul,norm_pow]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ h1)

theorem small_discr (K : Type*) [Field K] [NumberField K]
    [IsSplittingField ℚ K (markedPoly ℚ l t)] (hl : 0 < l) (ht : 0 < t) :
    ((NumberField.discr K).natAbs : ℝ) ≤
      (((finrank ℚ K:ℝ)*t)^finrank ℚ K)^2 := by
  obtain ⟨b,hb,hn⟩ := bounded_basis K hl ht
  let ι := Free.ChooseBasisIndex ℤ (𝓞 K)
  let e : ι ≃ (K →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq
    ((finrank_eq_card_basis b).symm.trans (AlgHom.card ℚ K ℂ).symm)
  let M := Algebra.embeddingsMatrixReindex ℚ ℂ b e
  have u := matrix_bound M t (fun i j => hn i (e j))
  rw [←finrank_eq_card_basis b] at u
  have h := integral_comparison b hb
  rw [Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ b e,
    norm_pow,Complex.norm_intCast,←Int.cast_abs] at h
  simpa only [Nat.cast_natAbs,Int.cast_abs] using
    (h.trans (pow_le_pow_left₀ (norm_nonneg _) u 2))

end
end CommonOrder.Grid
namespace CommonOrder.Grid
open NumberField Polynomial Module Filter
open scoped Classical Real
noncomputable section
variable {N l t d : ℕ}
/-- Integer bit length is an upper bound on the natural logarithm. -/
lemma log_bitlength (hN : 0 < N) : Real.log N ≤ ((Nat.log 2 N + 1:ℕ):ℝ) := by
  have h : (N:ℝ) ≤ (2:ℝ)^(Nat.log 2 N + 1) :=
    by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) N).le
  apply (Real.log_le_log (by positivity) h).trans
  rw [Real.log_pow]
  exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])

lemma small_dimensions (hN : 2^16 ≤ N) (hl : 0 < l) (_ht : 0 < t)
    (hd : d ≤ l^2*t) (h : headroom N l t) :
    512*d ≤ N ∧ d*t ≤ N ∧
    ((d:ℝ)*((Nat.log 2 N+1:ℕ):ℝ)^3)^2 ≤ N := by
  let L := Nat.log 2 N + 1
  have hpos : N ≠ 0 := by omega
  have len : 16 ≤ Nat.log 2 N := (Nat.le_log_iff_pow_le (by decide) hpos).mpr hN
  have hL : 512 ≤ L^3 :=
    le_trans (by decide : 512 ≤ (16:ℕ)^3) (Nat.pow_le_pow_left (by unfold L;omega) _)
  have hs : (l^2*t*L^3)^2 ≤ N := h
  have hD := (Nat.le_mul_of_pos_right (l^2*t) (by omega : 0 < L^3))
  have hT : t ≤ l^2*t := Nat.le_mul_of_pos_left _ (by positivity)
  have hX : l^2*t*L^3 ≤ N := (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _).trans hs
  refine ⟨?_,?_,?_⟩
  · rw [mul_comm 512]
    exact (Nat.mul_le_mul hd hL).trans hX
  · rw [sq (l^2*t*L^3)] at hs
    exact (Nat.mul_le_mul (hd.trans hD) (hT.trans hD)).trans hs
  · exact_mod_cast (Nat.pow_le_pow_left (Nat.mul_le_mul_right (L^3) hd) 2).trans hs

lemma discr_log_budget (K : Type*) [Field K] [NumberField K]
    [IsSplittingField ℚ K (markedPoly ℚ l t)] (hl : 0 < l) (ht : 0 < t)
    (hdt : finrank ℚ K * t ≤ N) (hN : 0 < N) :
    Real.log (NumberField.discr K).natAbs ≤
      2*(finrank ℚ K:ℝ)*((Nat.log 2 N+1:ℕ):ℝ) := by
  have nn : (0:ℝ) < (NumberField.discr K).natAbs := by
    exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
  have d := finrank_pos (R:=ℚ) (M:=K)
  have hlog : Real.log ((finrank ℚ K:ℝ)*t) ≤ ((Nat.log 2 N + 1:ℕ):ℝ) := by
    exact (Real.log_le_log (by positivity) (by exact_mod_cast hdt :
      (finrank ℚ K:ℝ)*t ≤ N)).trans (log_bitlength hN)
  refine (Real.log_le_log nn (small_discr K hl ht)).trans ?_
  rw [Real.log_pow,Real.log_pow,Nat.cast_ofNat,←mul_assoc]
  exact mul_le_mul_of_nonneg_left hlog (by positivity)


end
end CommonOrder.Grid
open Filter NumberField Polynomial Module CommonOrder CommonOrder.Grid
open scoped Classical Real
theorem OMA.solution : OMA.R_mo_185683_R1_H3_R1.H3 := by
  unfold OMA.R_mo_185683_R1_H3_R1.H3
  filter_upwards [eventually_ge_atTop (2^16)] with n hn
  intro l t hl ho ht htl hr
  let E := (markedPoly ℚ l t).SplittingField
  let : NumberField E := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  have transfer {a b : Algebra ℚ E} (g : @IsSplittingField ℚ E _ _ a (markedPoly ℚ l t)) :
      @IsSplittingField ℚ E _ _ b (markedPoly ℚ l t) := (Subsingleton.elim a b) ▸ g
  let hspl : @IsSplittingField ℚ E _ _ (DivisionRing.toRatAlgebra) (markedPoly ℚ l t) :=
    transfer (IsSplittingField.splittingField (markedPoly ℚ l t))
  have hD : finrank ℚ E ≤ l^2*t := by
    have hm : Nat.lcm l t ≤ l*t :=
      Nat.le_of_dvd (Nat.mul_pos hl.pos (by omega))
        (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
    unfold E
    rw [splitting_degree hl ho ht htl,fieldDegree,sq,mul_assoc]
    exact Nat.mul_le_mul_left _ ((Nat.totient_le _).trans hm)
  obtain ⟨_,dt,room⟩ := small_dimensions hn hl.pos (by omega : 0 < t) hD hr
  have hd := discr_log_budget E hl.pos (by omega : 0 < t) dt (by omega)
  rw [Nat.cast_natAbs, Int.cast_abs] at hd
  have len : 16 ≤ Nat.log 2 n :=
    (Nat.le_log_iff_pow_le (by decide) (by omega : n ≠ 0)).mpr hn
  exact ⟨_, by exact_mod_cast (by omega : 2 ≤ Nat.log 2 n + 1),
    log_bitlength (by omega : 0 < n),hd,room⟩
