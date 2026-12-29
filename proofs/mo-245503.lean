import OMAStatements.S_mo_245503
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# MO 245503: every fibre is a single point, so the Kähler–Einstein condition is trivial

In the formal statement the morphism `π` is given by homogeneous polynomials `F j` of one positive
degree in the coordinates of the anticanonical embedding of `X`, and `π` is defined at every cone
point (`F_lands`). Such a morphism has finite fibres: on the cone of a fibre over `t` the single
form `F j0` (with `t j0 ≠ 0`) vanishes only at the origin, so by Krull's principal ideal theorem
the (prime) fibre ideal is the ideal of one line. Its tangent spaces are then that line, the
fibre dimension `nX - nB` is `0` at every regular point, and a constant potential satisfies the
Monge–Ampère equation (both determinants are empty). The K-stability hypothesis and the central
fibre are not used.
-/

open MvPolynomial

namespace Mo245503Proof

open OMA.S_mo_245503

variable {N : ℕ}

/-- Evaluation of a homogeneous polynomial at a scaled point. -/
theorem eval_smul_of_isHomogeneous {p : MvPolynomial (Fin (N + 1)) ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (x : Fin (N + 1) → ℂ) :
    eval (c • x) p = c ^ d * eval x p := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [hp.degree_eq_sum_deg_support hs]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

/-- An element of a homogeneous ideal whose elements vanish at `x` vanishes on the line
through `x`. -/
theorem eval_smul_eq_zero {I : Ideal (MvPolynomial (Fin (N + 1)) ℂ)} (hI : IsHomogeneousIdeal I)
    {x : Fin (N + 1) → ℂ} (hx : ∀ f ∈ I, eval x f = 0) (c : ℂ)
    {f : MvPolynomial (Fin (N + 1)) ℂ} (hf : f ∈ I) : eval (c • x) f = 0 := by
  have h := sum_homogeneousComponent f
  rw [← h, map_sum]
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [eval_smul_of_isHomogeneous (homogeneousComponent_isHomogeneous d f) c x,
    hx _ (hI f hf d), mul_zero]

/-- The parametrisation `T ↦ T • x0` of the line through `x0`, on polynomials. -/
noncomputable def lineMap (x0 : Fin (N + 1) → ℂ) :
    MvPolynomial (Fin (N + 1)) ℂ →ₐ[ℂ] Polynomial ℂ :=
  aeval fun i => Polynomial.C (x0 i) * Polynomial.X

theorem eval_lineMap (x0 : Fin (N + 1) → ℂ) (c : ℂ) (f : MvPolynomial (Fin (N + 1)) ℂ) :
    (lineMap x0 f).eval c = eval (c • x0) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [lineMap]
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, hp, map_mul]
    simp only [lineMap, aeval_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      eval_X, Pi.smul_apply, smul_eq_mul]
    ring

theorem lineMap_eq_zero {I : Ideal (MvPolynomial (Fin (N + 1)) ℂ)} (hI : IsHomogeneousIdeal I)
    {x0 : Fin (N + 1) → ℂ} (hx : ∀ f ∈ I, eval x0 f = 0) {f : MvPolynomial (Fin (N + 1)) ℂ}
    (hf : f ∈ I) : lineMap x0 f = 0 :=
  Polynomial.funext fun c => by
    rw [eval_lineMap, eval_smul_eq_zero hI hx c hf, Polynomial.eval_zero]

/-- The linear form `x0 i0 * X k - x0 k * X i0`, which vanishes on the line through `x0`. -/
noncomputable def lin2 (x0 : Fin (N + 1) → ℂ) (i0 k : Fin (N + 1)) :
    MvPolynomial (Fin (N + 1)) ℂ :=
  C (x0 i0) * X k - C (x0 k) * X i0

theorem lineMap_lin2 (x0 : Fin (N + 1) → ℂ) (i0 k : Fin (N + 1)) :
    lineMap x0 (lin2 x0 i0 k) = 0 := by
  simp only [lineMap, lin2, map_sub, map_mul, aeval_C, aeval_X, Polynomial.algebraMap_eq]
  ring

/-- The tangent condition for the linear form `lin2 x0 i0 k`. -/
theorem tangent_lin2 (x0 y v : Fin (N + 1) → ℂ) (i0 k : Fin (N + 1)) :
    ∑ i, eval y (pderiv i (lin2 x0 i0 k)) * v i = x0 i0 * v k - x0 k * v i0 := by
  classical
  simp [lin2, pderiv_X, Pi.single_apply, sub_mul, Finset.sum_sub_distrib,
    apply_ite (eval y), ite_mul]

/-- Krull's principal ideal theorem: a prime homogeneous ideal `J` with a nonzero zero `x0`,
on whose cone a form `f0` vanishing at the origin has no other zero, is the ideal of the line
through `x0`. -/
theorem ker_lineMap_le {J : Ideal (MvPolynomial (Fin (N + 1)) ℂ)} [hJp : J.IsPrime]
    (hJ : IsHomogeneousIdeal J) {x0 : Fin (N + 1) → ℂ} (hx0 : x0 ≠ 0)
    (hz : ∀ f ∈ J, eval x0 f = 0) (f0 : MvPolynomial (Fin (N + 1)) ℂ) (hf0 : eval 0 f0 = 0)
    (hloc : ∀ y : Fin (N + 1) → ℂ, y ≠ 0 → (∀ f ∈ J, eval y f = 0) → eval y f0 ≠ 0) :
    RingHom.ker (lineMap x0) ≤ J := by
  classical
  set L : Ideal (MvPolynomial (Fin (N + 1)) ℂ) := RingHom.ker (lineMap x0) with hL
  set P : Ideal (MvPolynomial (Fin (N + 1)) ℂ) :=
    vanishingIdeal ℂ ({0} : Set (Fin (N + 1) → ℂ)) with hP
  have hJL : J ≤ L := fun f hf => (RingHom.mem_ker).2 (lineMap_eq_zero hJ hz hf)
  by_contra hLJ
  have hlt : J < L := lt_of_le_of_ne hJL fun h => hLJ (le_of_eq h.symm)
  haveI hLprime : L.IsPrime := RingHom.ker_isPrime _
  haveI hPprime : P.IsPrime := inferInstance
  have memP : ∀ g, g ∈ P ↔ eval 0 g = 0 := fun g => by
    rw [hP, mem_vanishingIdeal_singleton_iff]
    rfl
  have hLP : L ≤ P := fun g hg => by
    rw [memP]
    have := congrArg (Polynomial.eval 0) ((RingHom.mem_ker).1 hg)
    rwa [eval_lineMap, zero_smul, Polynomial.eval_zero] at this
  obtain ⟨i0, hi0⟩ : ∃ i, x0 i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hx0 (funext h)
  have hXP : (X i0 : MvPolynomial (Fin (N + 1)) ℂ) ∈ P := by
    rw [memP]
    simp
  have hXL : (X i0 : MvPolynomial (Fin (N + 1)) ℂ) ∉ L := by
    intro h
    have := congrArg (Polynomial.eval 1) ((RingHom.mem_ker).1 h)
    rw [eval_lineMap, one_smul, Polynomial.eval_zero, eval_X] at this
    exact hi0 this
  have hPmin : P ∈ (J ⊔ Ideal.span {f0}).minimalPrimes := by
    refine ⟨⟨hPprime, sup_le (hJL.trans hLP) ?_⟩, ?_⟩
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact (memP f0).2 hf0
    · intro q hq _
      obtain ⟨hqprime, hq⟩ := hq
      have hzl : zeroLocus ℂ (J ⊔ Ideal.span {f0}) ⊆ ({0} : Set (Fin (N + 1) → ℂ)) := by
        intro y hy
        rw [mem_zeroLocus_iff] at hy
        by_contra hy0
        have hyJ : ∀ f ∈ J, eval y f = 0 := fun f hf => hy f (Ideal.mem_sup_left hf)
        exact hloc y hy0 hyJ (hy f0 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self f0)))
      calc P ≤ vanishingIdeal ℂ (zeroLocus ℂ (J ⊔ Ideal.span {f0})) :=
            vanishingIdeal_anti_mono hzl
        _ = (J ⊔ Ideal.span {f0}).radical := vanishingIdeal_zeroLocus_eq_radical _
        _ ≤ q := hqprime.isRadical.radical_le_iff.2 hq
  have hK := Ideal.map_height_le_one_of_mem_minimalPrimes hPmin
  set π := Ideal.Quotient.mk J with hπ
  have hker : RingHom.ker π = J := Ideal.mk_ker
  haveI hL' : (L.map π).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [hker]; exact hJL)
  haveI hP' : (P.map π).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rw [hker]; exact hJL.trans hLP)
  haveI hbot : (⊥ : Ideal (MvPolynomial (Fin (N + 1)) ℂ ⧸ J)).IsPrime := Ideal.bot_prime
  have h1 : (⊥ : Ideal (MvPolynomial (Fin (N + 1)) ℂ ⧸ J)) < L.map π := by
    obtain ⟨g, hgL, hgJ⟩ := SetLike.exists_of_lt hlt
    refine bot_lt_iff_ne_bot.2 fun h => hgJ ?_
    have hg : π g ∈ L.map π := Ideal.mem_map_of_mem _ hgL
    rw [h, Ideal.mem_bot, hπ, Ideal.Quotient.eq_zero_iff_mem] at hg
    exact hg
  have h2 : L.map π < P.map π := by
    refine lt_of_le_of_ne (Ideal.map_mono hLP) fun h => hXL ?_
    have hX : π (X i0) ∈ L.map π := by
      rw [h]
      exact Ideal.mem_map_of_mem _ hXP
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hX
    obtain ⟨g, hg, hgx⟩ := hX
    have hgJ : g - X i0 ∈ J := Ideal.Quotient.eq.1 hgx
    have hsub := L.sub_mem hg (hJL hgJ)
    simpa using hsub
  have e1 := Ideal.height_add_one_le_of_lt_of_isPrime h1
  have e2 := Ideal.height_add_one_le_of_lt_of_isPrime h2
  have hL1 : (1 : ℕ∞) ≤ (L.map π).height := le_trans le_add_self e1
  have h22 : (1 : ℕ∞) + 1 ≤ (P.map π).height := le_trans (add_le_add hL1 le_rfl) e2
  have hbad := h22.trans hK
  norm_num at hbad

/-- A Fano system all of whose cone points lie on one line, with tangent spaces that line,
admits a Kähler–Einstein metric in the sense of the statement. -/
theorem admitsKE_of_line {n : ℕ} {I : Ideal (MvPolynomial (Fin (N + 1)) ℂ)}
    (FS : FanoSystem I n)
    (hline : ∀ x y, IsConePoint I x → IsConePoint I y → ∃ c : ℂ, c ≠ 0 ∧ y = c • x)
    (htan : ∀ x, IsConePoint I x → coneTangent I x ≤ Submodule.span ℂ {x}) :
    AdmitsKE FS := by
  by_cases hreg : ∃ x1, RegularAt I n x1
  · obtain ⟨x1, hx1⟩ := hreg
    have hn : n = 0 := by
      have h1 : Module.finrank ℂ (coneTangent I x1) = n + 1 := hx1.2
      have h2 := Submodule.finrank_mono (htan x1 hx1.1)
      rw [h1, finrank_span_singleton hx1.1.1] at h2
      omega
    subst hn
    have hs := FS.sigma_pos x1 hx1
    refine ⟨fun _ => -Real.log (FS.sigma x1), ⟨|Real.log (FS.sigma x1)|, fun x _ => by simp⟩,
      fun c _ x _ => rfl, ?_, ?_, ?_⟩
    · intro x hx
      exact ⟨{0}ᶜ, isOpen_compl_singleton, hx.1.1, by simp, fun _ => -Real.log (FS.sigma x1),
        contDiffOn_const, fun _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩
    · intro x _ ε hε
      exact ⟨1, one_pos, fun y _ _ => by simpa using hε⟩
    · intro x hx U Φ _ _ _ _
      refine ⟨fun v hv hvx => absurd (htan x hx.1 hv) hvx, fun v _ => ?_⟩
      obtain ⟨c, hc, rfl⟩ := hline x1 x hx1.1 hx.1
      rw [Matrix.det_isEmpty, Matrix.det_isEmpty, FS.sigma_homog c hc x1 hx1]
      simp [Real.exp_log hs, hs.ne']
  · push_neg at hreg
    exact ⟨fun _ => 0, ⟨0, fun _ _ => by simp⟩, fun _ _ _ _ => rfl,
      fun x hx => absurd hx (hreg x),
      fun _ _ ε hε => ⟨1, one_pos, fun _ _ _ => by simpa using hε⟩,
      fun x hx => absurd hx (hreg x)⟩

/-- The fibres of the formal Fano fibration: all cone points of a fibre lie on one line, and
the tangent spaces of the fibre cone are that line. -/
theorem fibre_props (S : FibrationSystem) (t : Fin (S.NB + 1) → ℂ) (ht : IsConePoint S.IB t) :
    (∀ x y, IsConePoint (fibreIdeal S.IX S.F t) x → IsConePoint (fibreIdeal S.IX S.F t) y →
      ∃ c : ℂ, c ≠ 0 ∧ y = c • x) ∧
    (∀ x, IsConePoint (fibreIdeal S.IX S.F t) x →
      coneTangent (fibreIdeal S.IX S.F t) x ≤ Submodule.span ℂ {x}) := by
  classical
  obtain ⟨hJp, hJh, -, x0, hx0, hz⟩ := (S.fibreSystem t ht).presentation
  obtain ⟨j0, hj0⟩ : ∃ j, t j ≠ 0 := by
    by_contra h
    push_neg at h
    exact ht.1 (funext h)
  obtain ⟨i0, hi0⟩ : ∃ i, x0 i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hx0 (funext h)
  have hIXJ : S.IX ≤ fibreIdeal S.IX S.F t := le_sup_left
  have hminor : ∀ j k, S.F j * C (t k) - S.F k * C (t j) ∈ fibreIdeal S.IX S.F t :=
    fun j k => Ideal.mem_sup_right (Ideal.subset_span ⟨(j, k), rfl⟩)
  have hf0 : eval 0 (S.F j0) = 0 := by
    have h := eval_smul_of_isHomogeneous (S.F_homogeneous j0) 0 0
    rwa [zero_smul, zero_pow S.hd.ne', zero_mul] at h
  have hloc : ∀ y : Fin (S.NX + 1) → ℂ, y ≠ 0 →
      (∀ f ∈ fibreIdeal S.IX S.F t, eval y f = 0) → eval y (S.F j0) ≠ 0 := by
    intro y hy hyJ hFy
    obtain ⟨hne, -⟩ := S.F_lands y ⟨hy, fun f hf => hyJ f (hIXJ hf)⟩
    apply hne
    funext j
    have h := hyJ _ (hminor j j0)
    simp only [map_sub, map_mul, eval_C, hFy, zero_mul, sub_zero] at h
    simpa [hj0] using h
  haveI := hJp
  have hker := ker_lineMap_le hJh hx0 hz (S.F j0) hf0 hloc
  have hlin : ∀ k, lin2 x0 i0 k ∈ fibreIdeal S.IX S.F t :=
    fun k => hker ((RingHom.mem_ker).2 (lineMap_lin2 x0 i0 k))
  have hmul : ∀ y, IsConePoint (fibreIdeal S.IX S.F t) y → ∃ c : ℂ, c ≠ 0 ∧ y = c • x0 := by
    intro y hy
    have hk : ∀ k, x0 i0 * y k = x0 k * y i0 := fun k => by
      have h := hy.2 _ (hlin k)
      simp only [lin2, map_sub, map_mul, eval_C, eval_X] at h
      exact sub_eq_zero.1 h
    have hyc : y = (y i0 / x0 i0) • x0 := by
      funext k
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff hi0]
      linear_combination hk k
    refine ⟨y i0 / x0 i0, fun h => hy.1 ?_, hyc⟩
    rw [hyc, h, zero_smul]
  refine ⟨fun x y hx hy => ?_, fun x hx v hv => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := hmul x hx
    obtain ⟨b, hb, rfl⟩ := hmul y hy
    exact ⟨b / a, div_ne_zero hb ha, by rw [smul_smul, div_mul_cancel₀ b ha]⟩
  · obtain ⟨a, ha, rfl⟩ := hmul x hx
    have hv' : ∀ f ∈ fibreIdeal S.IX S.F t, ∑ i, eval (a • x0) (pderiv i f) * v i = 0 := hv
    have hk : ∀ k, x0 i0 * v k = x0 k * v i0 := fun k => by
      have h := hv' _ (hlin k)
      rw [tangent_lin2] at h
      linear_combination h
    rw [Submodule.mem_span_singleton]
    refine ⟨v i0 / x0 i0 / a, ?_⟩
    funext k
    simp only [Pi.smul_apply, smul_eq_mul]
    calc v i0 / x0 i0 / a * (a * x0 k) = v i0 * x0 k / x0 i0 := by field_simp
      _ = v k := by
        rw [div_eq_iff hi0]
        linear_combination -(hk k)

end Mo245503Proof

theorem OMA.solution : type_of% @OMA.S_mo_245503.main := by
  intro S _ _ t ht
  obtain ⟨h1, h2⟩ := Mo245503Proof.fibre_props S t ht
  exact Mo245503Proof.admitsKE_of_line (S.fibreSystem t ht) h1 h2
