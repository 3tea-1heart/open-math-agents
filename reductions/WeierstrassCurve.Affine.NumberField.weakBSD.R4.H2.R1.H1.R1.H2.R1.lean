import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R1_H1_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R4.H2.R1.H1.R1.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R4.H2.R1.H1.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R1_H1_R1_H2_R1

open Filter Topology WeierstrassCurve WeierstrassCurve.Affine
open scoped nonZeroDivisors


/-
Reduce relative rank zero to ordinary rank zero over K. The twist
has coefficients obtained by completing the square and scaling by
d, d² and d³. Only two external inputs remain, one about L-series
and the other about rational points of a single curve over K.

Two details of the transfer are useful. The quotient need not
literally be the twist at zeros of the denominator. Repair those
values without changing any punctured germ. On points it suffices
to inject the orbit of multiples into a finite set, so there is
no need to transport the chord and tangent law.
-/

/-- Quadratic base change on the half-plane of absolute convergence.
All bad factors are included in the series. -/
def H1 : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [Algebra.IsQuadraticExtension K F]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (d : K),
    ¬ IsSquare d → IsSquare (algebraMap K F d) →
    let T : WeierstrassCurve K := ⟨0, E.b₂ * d, 0, 8 * E.b₄ * d ^ 2, 16 * E.b₆ * d ^ 3⟩
    ∀ z : ℂ, 3 / 2 < z.re → (E⁄F).LSeries z = E.LSeries z * T.LSeries z

/-- The analytic rank-zero case over the ground field, independent
of any extension or Galois action. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (T : WeierstrassCurve.Affine K) [T.IsElliptic]
    (G : ℂ → ℂ), HasseWeil.HasMeromorphicContinuation T G →
    meromorphicOrderAt G 1 = 0 → Finite T.Point

-- The discriminant calculation is shared with my reduction in PR #386412.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/967e836db4cbec797271f1749b1cde47d36f6247/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R4.H2.R1.H1.R1.H1.R1.lean
/-- The discriminant of the chosen integral model scales by 2¹² d⁶. -/
lemma ellipticTwist {K : Type} [Field K] [CharZero K] (E : WeierstrassCurve K)
    [E.IsElliptic] (d : K) (hd : ¬ IsSquare d) :
    (⟨0, E.b₂ * d, 0, 8 * E.b₄ * d ^ 2, 16 * E.b₆ * d ^ 3⟩ : WeierstrassCurve K).IsElliptic := by
  have h : d ≠ 0 := fun he => hd ⟨0, by simp [he]⟩
  let T : WeierstrassCurve K := ⟨0, E.b₂ * d, 0, 8 * E.b₄ * d ^ 2, 16 * E.b₆ * d ^ 3⟩
  have hΔ : T.Δ = 2 ^ 12 * d ^ 6 * E.Δ := by
    simp only [T, Δ, b₂, b₄, b₆, b₈]
    ring
  have hscale : (2 : K) ^ 12 * d ^ 6 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ h)
  refine ⟨show IsUnit T.Δ from ?_⟩
  rw [hΔ]
  exact (isUnit_iff_ne_zero.mpr hscale).mul E.isUnit_Δ

/-- The quotient can lose information at zeros of its denominator.
Order zero forces a nonzero germ at every point, so correcting the
quotient on the convergence half-plane preserves its meromorphic germs. -/
lemma repair {A B D : ℂ → ℂ} (hD : Meromorphic D)
    (h₀ : meromorphicOrderAt D 1 = 0)
    (h : ∀ z : ℂ, 3 / 2 < z.re → D z = A z * B z / A z) :
    ∃ G : ℂ → ℂ, Meromorphic G ∧ meromorphicOrderAt G 1 = 0 ∧
      ∀ z : ℂ, 3 / 2 < z.re → G z = B z := by
  let G := fun z : ℂ => if 3 / 2 < z.re then B z else D z
  have hne : meromorphicOrderAt D 1 ≠ ⊤ := by simp [h₀]
  have hg (x : ℂ) : D =ᶠ[𝓝[≠] x] G := by
    have hx := hD.exists_meromorphicOrderAt_ne_top_iff_forall.mp ⟨1, hne⟩ x
    filter_upwards [(meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hD x)).mp hx]
      with z hz
    dsimp [G]
    split_ifs with hs
    · have ha : A z ≠ 0 := fun he => hz (by rw [h z hs, he, div_zero])
      rw [h z hs, mul_div_cancel_left₀ _ ha]
    · rfl
  exact ⟨G, fun x => (hD x).congr (hg x), (meromorphicOrderAt_congr (hg 1)).symm.trans h₀,
    fun z hz => if_pos hz⟩

/-- A finite image of the multiples of a point gives a nonzero annihilator. -/
lemma kill_of_finite {G X Y : Type} [AddCommGroup G] [Finite Y] (P : G)
    (u : G → X) (hu : Function.Injective u) (v : Y → X)
    (h : ∀ n : ℤ, ∃ Q : Y, v Q = u (n • P)) :
    ∃ n : ℤ, n ≠ 0 ∧ n • P = 0 := by
  choose f hf using h
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hh : i • P = j • P := hu (by rw [← hf, ← hf, he])
  exact ⟨i - j, sub_ne_zero.mpr hij, by rw [sub_smul, hh, sub_self]⟩


section Quadratic
variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
  [Algebra K F] [Algebra.IsQuadraticExtension K F]

/-- Produce an anti-invariant square root by subtracting a conjugate. -/
lemma radical (σ : F ≃ₐ[K] F) (hn : σ ≠ 1)
    (hs : ∀ τ : F ≃ₐ[K] F, τ ≠ 1 → τ = σ) :
    ∃ (d : K) (r : F), ¬ IsSquare d ∧ r ≠ 0 ∧ σ r = -r ∧
      algebraMap K F d = r ^ 2 := by
  have hσ : σ * σ = 1 := by
    by_contra h
    exact hn (mul_left_cancel (show σ * σ = σ * 1 by rw [hs (σ * σ) h, mul_one]))
  obtain ⟨x, hx⟩ : ∃ x : F, σ x ≠ x := by
    by_contra! h
    exact hn (AlgEquiv.ext h)
  let r := σ x - x
  have hr : r ≠ 0 := sub_ne_zero.mpr hx
  have hrσ : σ r = -r := by
    have h : σ (σ x) = x := DFunLike.congr_fun hσ x
    simp [r, h]
  have hf : r ^ 2 ∈ Set.range (algebraMap K F) := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro τ
    by_cases he : τ = 1
    · rw [he]; rfl
    rw [hs τ he, map_pow, hrσ, neg_sq]
  obtain ⟨d, hd⟩ := hf
  refine ⟨d, r, ?_, hr, hrσ, hd⟩
  rintro ⟨t, rfl⟩
  rw [← pow_two, map_pow] at hd
  have h : σ r = r := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hd.symm with e | e <;> simp [e]
  exact hr (by linear_combination (hrσ - h) / 2)

/-- Scale the completed square by a trace-zero element r. -/
lemma twist_on_curve {F : Type} [Field F] (E T : WeierstrassCurve.Affine F) [T.IsElliptic] (r : F)
    (hT : T = ⟨0, E.b₂ * r ^ 2, 0, 8 * E.b₄ * (r ^ 2) ^ 2, 16 * E.b₆ * (r ^ 2) ^ 3⟩)
    (x y : F) (h : E.Nonsingular x y) :
    T.Nonsingular (4 * r ^ 2 * x) (4 * r ^ 3 * (2 * y + E.a₁ * x + E.a₃)) := by
  apply equation_iff_nonsingular.mp
  have he := (equation_iff x y).mp h.1
  rw [hT, equation_iff]
  simp only [b₂, b₄, b₆]
  linear_combination 64 * r ^ 6 * he

variable [DecidableEq F]

omit [NumberField K] [Algebra.IsQuadraticExtension K F] in
/-- The transformed coordinates are Galois fixed for every anti-invariant point. -/
lemma inject_twist (E T : WeierstrassCurve.Affine K) [T.IsElliptic]
    (σ : F ≃ₐ[K] F) (r : F) (hr : r ≠ 0) (hs : σ r = -r)
    (hT : (T⁄F) = ⟨0, (E⁄F).b₂ * r ^ 2, 0, 8 * (E⁄F).b₄ * (r ^ 2) ^ 2,
      16 * (E⁄F).b₆ * (r ^ 2) ^ 3⟩) :
    ∃ u : (E⁄F).Point → (T⁄F).Point, Function.Injective u ∧
      ∀ P, Point.map (W' := E) σ.toAlgHom P = -P →
        Point.map (W' := T) σ.toAlgHom (u P) = u P := by
  have : (T⁄F).IsElliptic := inferInstanceAs (WeierstrassCurve.map T (algebraMap K F)).IsElliptic
  let u : (E⁄F).Point → (T⁄F).Point
    | .zero => .zero
    | .some x y h => .some _ _ (twist_on_curve (E⁄F) (T⁄F) r hT x y h)
  refine ⟨u, ?_, ?_⟩
  · rintro (_ | ⟨x, y, h⟩) (_ | ⟨a, b, k⟩) he
    · rfl
    · contradiction
    · contradiction
    obtain ⟨hx, hy⟩ := Point.some.inj he
    have h₁ : (4 : F) * r ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hr)
    have h₂ : (4 : F) * r ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hr)
    have e : x = a := mul_left_cancel₀ h₁ hx
    subst a
    have e' : y = b := by
      apply mul_left_cancel₀ (show (2 : F) ≠ 0 by norm_num)
      exact add_right_cancel (add_right_cancel (mul_left_cancel₀ h₂ hy))
    subst b
    rfl
  · rintro (_ | ⟨x, y, h⟩) hp
    · rfl
    obtain ⟨hx, hy⟩ := Point.some.inj hp
    change σ x = x at hx
    change σ y = -y - algebraMap K F E.a₁ * x - algebraMap K F E.a₃ at hy
    simp only [u, Point.map_some, Point.some.injEq]
    change σ (4 * r ^ 2 * x) = _ ∧
      σ (4 * r ^ 3 * (2 * y + algebraMap K F E.a₁ * x + algebraMap K F E.a₃)) =
        4 * r ^ 3 * (2 * y + algebraMap K F E.a₁ * x + algebraMap K F E.a₃)
    simp only [map_mul, map_add, map_pow, map_ofNat, hs, hx, hy, AlgEquiv.commutes]
    constructor <;> ring

end Quadratic

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R1_H1_R1.H2 := by
  intro hf hz K F _ _ _ _ _ _ _ E _ D hD h₀ hq σ hn P hp
  classical
  obtain ⟨τ, _, ht⟩ := OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R1_H1_R1.quadratic_generator (K := K) (F := F)
  have gen : ∀ ρ : F ≃ₐ[K] F, ρ ≠ 1 → ρ = σ :=
    fun ρ hρ => (ht ρ hρ).trans (ht σ hn).symm
  obtain ⟨d, r, hd, hr, hs, he⟩ := radical σ hn gen
  let T : WeierstrassCurve.Affine K := ⟨0, E.b₂ * d, 0, 8 * E.b₄ * d ^ 2, 16 * E.b₆ * d ^ 3⟩
  have hT : T.IsElliptic := ellipticTwist E d hd
  have hb : IsSquare (algebraMap K F d) := ⟨r, by rw [he, pow_two]⟩
  obtain ⟨G, hG, ho, hg⟩ := repair (A := E.LSeries) (B := T.LSeries) hD h₀
    (fun z h => (hq z h).trans (congrArg (· / E.LSeries z) (hf K F E d hd hb z h)))
  have hfin : Finite T.Point := hz K T G ⟨hG, hg⟩ ho
  have htF : (T⁄F) = ⟨0, (E⁄F).b₂ * r ^ 2, 0, 8 * (E⁄F).b₄ * (r ^ 2) ^ 2,
      16 * (E⁄F).b₆ * (r ^ 2) ^ 3⟩ := by
    simp only [T, Affine.baseChange, WeierstrassCurve.baseChange,
      map_b₂, map_b₄, map_b₆]
    simp only [WeierstrassCurve.map, map_zero, map_mul, map_pow, map_ofNat, he]
  obtain ⟨u, hu, hfix⟩ := inject_twist E T σ r hr hs htF
  apply kill_of_finite (Y := T.Point) P u hu (Point.baseChange (W' := T) K F)
  intro n
  apply OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R1_H1_R1.descent T σ gen
  apply hfix
  rw [map_zsmul, hp, smul_neg]

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R1_H1_R1_H2_R1
