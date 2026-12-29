import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R4.H2.R1.H1.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R4.H2.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R1_H1_R1

/-
Quadratic descent for the even-order implication.

Instead of comparing the two parities directly, pass to a quadratic
extension where a purely arithmetic parity statement applies. Choose
the extension so the relative L-function has a nonzero finite limit
at 1. This removes the entire anti-invariant contribution to the rank
under the relative rank-zero hypothesis. All three inputs below are
separate conjectural requirements.

The meromorphic functions can be changed at isolated points. Evaluating
them at 1 would therefore be insufficient. Reflection of the leading
Laurent term works even for a pole of negative even order.
-/

open Filter Topology WeierstrassCurve WeierstrassCurve.Affine
open IsDedekindDomain NumberField
open scoped nonZeroDivisors

/-- Analytic input. With positive reflection sign, find a quadratic twist
nonvanishing at the center with prescribed local splitting. Encode its
L-function as the quotient for base change, using only the punctured germ. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve.Affine K) [E.IsElliptic]
    (L : ℂ → ℂ), HasseWeil.HasMeromorphicContinuation E L →
    Tendsto (fun z : ℂ => L (2 - z) / L z) (𝓝[≠] 1) (𝓝 1) →
    ∀ S : Set (HeightOneSpectrum (𝓞 K)), S.Finite →
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra K F),
      Algebra.IsQuadraticExtension K F ∧
      (∀ v : K →+* ℝ, ∃ w : F →+* ℝ, w.comp (algebraMap K F) = v) ∧
      (∀ p ∈ S, Nonempty (F →ₐ[K] p.adicCompletion K)) ∧
      ∃ M : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (E⁄F) M ∧
        ∃ c : ℂ, c ≠ 0 ∧ Tendsto (M / L) (𝓝[≠] 1) (𝓝 c)

/-- Relative analytic rank zero. For a quadratic extension, if the relative
Euler factor product has order zero, every anti-invariant point is torsion.
This is the rank-zero problem for the twist, independent of the base rank. -/
def H2 : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [Algebra.IsQuadraticExtension K F] [DecidableEq F]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (D : ℂ → ℂ),
    Meromorphic D → meromorphicOrderAt D 1 = 0 →
    (∀ z : ℂ, 3 / 2 < z.re →
      D z = (E⁄F).LSeries z / E.LSeries z) →
    ∀ σ : F ≃ₐ[K] F, σ ≠ 1 → ∀ P : (E⁄F).Point,
      Point.map (W' := E) σ.toAlgHom P = -P → ∃ n : ℤ, n ≠ 0 ∧ n • P = 0

/-- Arithmetic input. Outside the requirement that finitely many places
(including all real ones) split, the choice of quadratic extension is
unrestricted. One expects to include the dyadic and bad primes in S.
There is no L-function hypothesis here. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ S : Set (HeightOneSpectrum (𝓞 K)), S.Finite ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
      [Algebra.IsQuadraticExtension K F] [DecidableEq F],
      (∀ v : K →+* ℝ, ∃ w : F →+* ℝ, w.comp (algebraMap K F) = v) →
      (∀ p ∈ S, Nonempty (F →ₐ[K] p.adicCompletion K)) →
      (Module.finrank ℤ (E⁄F).Point : ℤ) % 2 = 0

section Descent
variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
  [Algebra K F] [Algebra.IsQuadraticExtension K F]

/-- There is a unique nonidentity automorphism. -/
lemma quadratic_generator :
    ∃ σ : F ≃ₐ[K] F, σ ≠ 1 ∧ ∀ τ : F ≃ₐ[K] F, τ ≠ 1 → τ = σ := by
  apply (Nat.card_eq_two_iff' (1 : F ≃ₐ[K] F)).mp
  rw [IsGalois.card_aut_eq_finrank, Algebra.IsQuadraticExtension.finrank_eq_two]

variable [DecidableEq K] [DecidableEq F] (E : WeierstrassCurve.Affine K)

/-- Descent of fixed points by descending the two affine coordinates. -/
lemma descent (σ : F ≃ₐ[K] F) (gen : ∀ τ : F ≃ₐ[K] F, τ ≠ 1 → τ = σ)
    (P : (E⁄F).Point) (h : Point.map (W' := E) σ.toAlgHom P = P) :
    ∃ Q : E.Point, Point.baseChange (W' := E) K F Q = P := by
  have descend (x : F) (hx : σ x = x) : ∃ t : K, algebraMap K F t = x := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed x).mpr
    intro τ
    by_cases hτ : τ = 1
    · rw [hτ]; rfl
    · rw [gen τ hτ]; exact hx
  cases P with
  | zero => exact ⟨0, rfl⟩
  | some x y hp =>
    obtain ⟨hx, hy⟩ := Point.some.inj h
    obtain ⟨a, rfl⟩ := descend x hx
    obtain ⟨b, rfl⟩ := descend y hy
    exact ⟨.some a b ((E.map_nonsingular (algebraMap K F).injective a b).mp hp), rfl⟩

lemma rank_descent
    (ht : ∀ σ : F ≃ₐ[K] F, σ ≠ 1 → ∀ P : (E⁄F).Point,
      Point.map (W' := E) σ.toAlgHom P = -P → ∃ n : ℤ, n ≠ 0 ∧ n • P = 0) :
    Module.finrank ℤ (E⁄F).Point = Module.finrank ℤ E.Point := by
  obtain ⟨σ, hn, gen⟩ := quadratic_generator (K := K) (F := F)
  have hs : σ * σ = 1 := by
    by_contra h
    exact hn (mul_left_cancel (show σ * σ = σ * 1 by rw [gen (σ * σ) h, mul_one]))
  let u := Point.map (W' := E) σ.toAlgHom
  have hu (P : (E⁄F).Point) : u (u P) = P := by
    unfold u
    rw [Point.map_map]
    change Point.map (W' := E) (σ * σ).toAlgHom P = P
    rw [hs]
    cases P <;> rfl
  let δ := (u - AddMonoidHom.id (E⁄F).Point).toIntLinearMap
  let i := (Point.baseChange (W' := E) K F).toIntLinearMap
  have hr : Module.IsTorsion ℤ (LinearMap.range δ) := by
    rintro ⟨Q, P, rfl⟩
    obtain ⟨n, hne, heq⟩ := ht σ hn (u P - P) (by
      change u (u P - P) = -(u P - P)
      rw [map_sub, hu, neg_sub])
    exact ⟨⟨n, mem_nonZeroDivisors_of_ne_zero hne⟩, Subtype.ext heq⟩
  have hk : LinearMap.ker δ = LinearMap.range i := by
    ext P
    change u P - P = 0 ↔ ∃ Q : E.Point, Point.baseChange (W' := E) K F Q = P
    rw [sub_eq_zero]
    refine ⟨descent E σ gen P, ?_⟩
    rintro ⟨Q, rfl⟩
    exact Point.map_baseChange (W' := E) σ.toAlgHom Q
  have hi : Function.Injective i := Point.map_injective (W' := E) (Algebra.ofId K F)
  have h := δ.rank_range_add_rank_ker
  rw [hr.rank_eq_zero, zero_add, hk, rank_range_of_injective i hi] at h
  exact congrArg Cardinal.toNat h.symm

end Descent

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R3.H1.R2.lean#L38-L80 (via LTS Wiki)
-- Use the local factorization directly, without a functional equation or a completion factor.
lemma reflection_limit {L : ℂ → ℂ} {m : ℤ} (hL : MeromorphicAt L 1)
    (hm : meromorphicOrderAt L 1 = (m : WithTop ℤ)) (he : m % 2 = 0) :
    Tendsto (fun z : ℂ => L (2 - z) / L z) (𝓝[≠] 1) (𝓝 1) := by
  obtain ⟨g, hg, hg0, hfac⟩ := (meromorphicOrderAt_eq_int_iff hL).mp hm
  have hr : Tendsto (fun z : ℂ => 2 - z) (𝓝[≠] 1) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa [show (2 : ℂ) - 1 = 1 by norm_num] using (tendsto_const_nhds (x := (2 : ℂ))).sub
        (show Tendsto id (𝓝[≠] (1 : ℂ)) (𝓝 1) from nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with z hz
      change 2 - z ≠ 1
      intro h
      apply hz
      change z = 1
      linear_combination -h
  have ht := hg.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {(1 : ℂ)}ᶜ))
  have hdiv : Tendsto (fun z : ℂ => g (2 - z) / g z) (𝓝[≠] 1) (𝓝 1) := by
    simpa only [div_self hg0] using! (ht.comp hr).div ht hg0
  apply hdiv.congr'
  filter_upwards [hfac, hr.eventually hfac, self_mem_nhdsWithin] with z hz hrz hne
  have hp : (2 - z - 1 : ℂ) ^ m = (z - 1) ^ m := by
    rw [show 2 - z - 1 = (-1 : ℂ) * (z - 1) by ring, mul_zpow,
      (Int.even_iff.mpr he).neg_one_zpow, one_mul]
  rw [hrz, hz, hp, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ (zpow_ne_zero m
    (sub_ne_zero.mpr (show z ≠ 1 from hne)))]

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R1.H1 := by
  intro h1 h2 h3 K _ _ _ E _ L hL m hm he
  obtain ⟨S, hS, evenF⟩ := h3 K E
  obtain ⟨F, fF, nF, aF, qF, hreal, hfin, M, hM, c, hc, hlim⟩ :=
    h1 K E L hL (reflection_limit (hL.1 1) hm he) S hS
  classical
  have hd : Meromorphic (M / L) := hM.1.div hL.1
  have h0 : meromorphicOrderAt (M / L) 1 = 0 :=
    (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero (hd 1)).mp ⟨c, hc, hlim⟩
  have ht := h2 K F E (M / L) hd h0 fun z hz => by
    rw [Pi.div_apply, hM.2 z hz, hL.2 z hz]
  rw [← rank_descent (F := F) E ht]
  exact evenF F hreal hfin

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R1_H1_R1
