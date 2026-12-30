import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R1_H2_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R4.H2.R1.H2.R1.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R4.H2.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R1_H2_R1_H2_R1

open Filter Topology WeierstrassCurve WeierstrassCurve.Affine
open IsDedekindDomain NumberField
open scoped nonZeroDivisors


/-
Reduce relative rank one to a comparison of L-series and two
questions on a single curve over the ground field. The comparison
only needs a far right half-plane, avoiding division at zeros.

The lower bound asks for infinitely many rational points. For
the upper bound it is enough to have fewer than p² classes modulo
p for just one prime, along with finite generation. By the parent
index formula, any additional rational p-torsion can only increase
the number of classes. Neither input mentions a quadratic extension.

On the geometric side we give the additive bijection explicitly.
The change of slope is checked for secants and tangents separately.
The Galois action acquires a minus sign, so both the infinite-order
point and all rational linear relations transfer by descent.

The square root and equation calculation adapt my PR #386493.
The discriminant calculation comes from my PR #386412. For the
division of the addition proof into cases compare the variable
change proof in mo-196018.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fa38904c67d93ec37ba194511ec02f77a1c13c28/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R4.H2.R1.H1.R1.H2.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/967e836db4cbec797271f1749b1cde47d36f6247/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R4.H2.R1.H1.R1.H1.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/07e64ce3b1ea1531ebd4de9fc830b21326d80434/proofs/mo-196018.lean#L284-L312 (via LTS Wiki)

/-- Quadratic Artin formalism, only as an identity of germs at the right. -/
def H1 : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [Algebra.IsQuadraticExtension K F]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (d : K),
    ¬ IsSquare d → IsSquare (algebraMap K F d) →
    let T : WeierstrassCurve K := ⟨0, E.b₂ * d, 0, 8 * E.b₄ * d ^ 2, 16 * E.b₆ * d ^ 3⟩
    ∃ B : ℝ, ∀ z : ℂ, B < z.re → T.LSeries z = (E⁄F).LSeries z / E.LSeries z

/-- Infinitude of rational points in the simple-zero case. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (T : WeierstrassCurve.Affine K) [T.IsElliptic] (D : ℂ → ℂ),
    Meromorphic D → meromorphicOrderAt D 1 = 1 →
    (∃ B : ℝ, ∀ z : ℂ, B < z.re → D z = T.LSeries z) → Infinite T.Point

/-- Weak descent bound at one prime of choice in the simple-zero case.
A Selmer bound of the same size suffices for the quotient estimate. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (T : WeierstrassCurve.Affine K) [T.IsElliptic] (D : ℂ → ℂ),
    Meromorphic D → meromorphicOrderAt D 1 = 1 →
    (∃ B : ℝ, ∀ z : ℂ, B < z.re → D z = T.LSeries z) →
    Module.Finite ℤ T.Point ∧ ∃ p : ℕ, p.Prime ∧
      0 < Nat.card (T.Point ⧸ (nsmulAddMonoidHom (α := T.Point) p).range) ∧
      Nat.card (T.Point ⧸ (nsmulAddMonoidHom (α := T.Point) p).range) < p ^ 2

/-- A single small quotient rules out two free generators. -/
lemma one_of_quotient {A : Type} [AddCommGroup A] [Module.Finite ℤ A] [Infinite A]
    {p : ℕ} (hp : p.Prime)
    (h₁ : 0 < Nat.card (A ⧸ (nsmulAddMonoidHom (α := A) p).range))
    (h₂ : Nat.card (A ⧸ (nsmulAddMonoidHom (α := A) p).range) < p ^ 2) :
    Module.finrank ℤ A = 1 := by
  have hne : Module.finrank ℤ A ≠ 0 := by
    intro he
    have ht := Module.finrank_eq_zero_iff_isTorsion.mp he
    have : Finite A := Module.finite_of_fg_torsion _ ht
    exact not_finite A
  rw [OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R1_H2_R1.card_quotient_nsmul_eq hp.pos] at h₁ h₂
  have hlt : Module.finrank ℤ A < 2 := by
    by_contra! h
    exact h₂.not_ge ((Nat.pow_le_pow_right hp.pos h).trans
      (Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left h₁)))
  omega

/-- Over the integers rank one already gives a generator up to
division, without any finite generation assumption. -/
lemma one_generator {A : Type} [AddCommGroup A] (h : Module.finrank ℤ A = 1) :
    ∃ P : A, (∀ n : ℤ, n • P = 0 → n = 0) ∧
      ∀ Q : A, ∃ a b : ℤ, a ≠ 0 ∧ a • Q = b • P := by
  have hr := Module.rank_eq_one_iff_finrank_eq_one.mpr h
  have hnt : ¬ Module.IsTorsion ℤ A := fun ht => one_ne_zero (hr.symm.trans ht.rank_eq_zero)
  obtain ⟨P, hp⟩ : ∃ P : A, ∀ n : ℤ, n • P = 0 → n = 0 := by
    by_contra! hn
    apply hnt
    intro P
    obtain ⟨n, hn, hn'⟩ := hn P
    exact ⟨⟨n, mem_nonZeroDivisors_of_ne_zero hn'⟩, hn⟩
  refine ⟨P, hp, fun Q => ?_⟩
  by_contra hq
  let f := (LinearMap.toSpanSingleton ℤ A Q).coprod (LinearMap.toSpanSingleton ℤ A P)
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    rintro ⟨a,b⟩ he
    change a • Q + b • P = 0 at he
    by_cases ha : a = 0
    · subst a
      rw [zero_smul, zero_add] at he
      rw [hp b he]; rfl
    exact (hq ⟨a, -b, ha, by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left he⟩).elim
  have hl := f.rank_le_of_injective hi
  rw [hr, rank_prod', Module.rank_self] at hl
  have hh := Cardinal.toNat_le_toNat hl (by simp)
  norm_num at hh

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


section Coordinates
variable {F : Type} [Field F] [CharZero F] [DecidableEq F]
  (W T : WeierstrassCurve.Affine F) (r : F) (hr : r ≠ 0)
  (hT : T = ⟨0, W.b₂ * r ^ 2, 0, 8 * W.b₄ * (r ^ 2) ^ 2, 16 * W.b₆ * (r ^ 2) ^ 3⟩)

include hr hT

omit [DecidableEq F] in
/-- In the transformed coordinates the sign of y changes under negation. -/
lemma vertical (x a y b : F) :
    (4 * r ^ 2 * x = 4 * r ^ 2 * a ∧ 4 * r ^ 3 * (2 * y + W.a₁ * x + W.a₃) =
      T.negY (4 * r ^ 2 * a) (4 * r ^ 3 * (2 * b + W.a₁ * a + W.a₃))) ↔
    x = a ∧ y = W.negY a b := by
  have h₁ : (4 : F) * r ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hr)
  have h₂ : (4 : F) * r ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hr)
  rw [mul_right_inj' h₁, hT]
  apply and_congr_right
  rintro rfl
  simp only [negY, zero_mul, sub_zero, ← mul_neg, mul_right_inj' h₂]
  constructor
  · intro h
    linear_combination h / 2
  · intro h
    rw [h]
    ring

/-- The tangent and secant slopes have the same affine transformation. -/
lemma new_slope {x a y b : F} (h : W.Nonsingular x y) (k : W.Nonsingular a b)
    (hne : ¬ (x = a ∧ y = W.negY a b)) :
    T.slope (4 * r ^ 2 * x) (4 * r ^ 2 * a)
      (4 * r ^ 3 * (2 * y + W.a₁ * x + W.a₃)) (4 * r ^ 3 * (2 * b + W.a₁ * a + W.a₃)) =
    r * (2 * W.slope x a y b + W.a₁) := by
  have h₁ : (4 : F) * r ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hr)
  by_cases hx : x = a
  · have hy : y ≠ W.negY a b := fun he => hne ⟨hx, he⟩
    have he := Y_eq_of_Y_ne h.1 k.1 hx hy
    subst a b
    have h' := mt (vertical W T r hr hT x x y y).mp hne
    have hn : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
      intro hz
      apply hy
      rw [negY]
      linear_combination hz
    rw [slope_of_Y_ne rfl (fun e => h' ⟨rfl, e⟩), slope_of_Y_ne rfl hy, hT]
    simp only [negY, zero_mul, sub_zero, b₂, b₄, sub_neg_eq_add]
    rw [show y - (-y - W.a₁ * x - W.a₃) = 2*y + W.a₁*x + W.a₃ by ring, ← two_mul]
    have e := mul_inv_cancel₀ hn
    field_simp [hn]
    linear_combination 8 * W.a₁ * e
  · rw [slope_of_X_ne (mt (mul_left_cancel₀ h₁) hx), slope_of_X_ne hx]
    rw [← mul_sub]
    have := sub_ne_zero.mpr hx
    field_simp
    ring

lemma transform [T.IsElliptic] :
    ∃ u : W.Point →+ T.Point, u 0 = 0 ∧
      ∀ (x y : F) (h : W.Nonsingular x y),
        u (.some x y h) = .some _ _ (twist_on_curve W T r hT x y h) := by
  let u : W.Point → T.Point
    | .zero => .zero
    | .some x y h => .some _ _ (twist_on_curve W T r hT x y h)
  have hadd (P Q : W.Point) : u (P + Q) = u P + u Q := by
    rcases P with _ | ⟨x, y, h⟩
    · rfl
    rcases Q with _ | ⟨a, b, k⟩
    · rfl
    by_cases hv : x = a ∧ y = W.negY a b
    · obtain ⟨hX,hY⟩ := (vertical W T r hr hT x a y b).mpr hv
      rw [Point.add_of_Y_eq hv.1 hv.2]
      exact (Point.add_of_Y_eq hX hY).symm
    have hne := mt (vertical W T r hr hT x a y b).mp hv
    rw [Point.add_some hv]
    simp only [u, Point.add_some hne, Point.some.injEq]
    rw [new_slope W T r hr hT h k hv]
    simp only [hT, addX, addY, negY, negAddY, b₂]
    constructor <;> ring
  exact ⟨⟨⟨u, rfl⟩, hadd⟩, rfl, fun _ _ _ => rfl⟩

lemma coords_bij [W.IsElliptic] [T.IsElliptic] :
    ∃ u : W.Point →+ T.Point, Function.Bijective u ∧
      ∀ (x y : F) (h : W.Nonsingular x y),
        u (.some x y h) = .some _ _ (twist_on_curve W T r hT x y h) := by
  obtain ⟨u, h0, hu⟩ := transform W T r hr hT
  refine ⟨u, ⟨(injective_iff_map_eq_zero u).mpr ?_, ?_⟩, hu⟩
  · rintro (_ | ⟨x,y,h⟩) e
    · rfl
    rw [hu] at e
    cases e
  rintro (_ | ⟨X,Y,h⟩)
  · exact ⟨0,h0⟩
  let x := X / (4 * r ^ 2)
  let y := (Y / (4 * r ^ 3) - W.a₁ * x - W.a₃) / 2
  have hx : 4 * r ^ 2 * x = X := by unfold x; field_simp
  have hy : 4 * r ^ 3 * (2 * y + W.a₁ * x + W.a₃) = Y := by
    unfold y
    field_simp
    ring
  have he := (equation_iff X Y).mp h.1
  rw [← hx, ← hy, hT] at he
  simp only [b₂, b₄, b₆] at he
  have hn : W.Nonsingular x y := by
    apply equation_iff_nonsingular.mp
    rw [equation_iff]
    apply mul_left_cancel₀ (show (64 : F) * r ^ 6 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ hr))
    linear_combination he
  refine ⟨.some x y hn, ?_⟩
  rw [hu, Point.some.injEq]
  exact ⟨hx,hy⟩

end Coordinates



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


variable [DecidableEq F]

omit [NumberField K] [Algebra.IsQuadraticExtension K F] in
/-- A trace-zero scaling intertwines conjugation with negative conjugation. -/
lemma anti_transfer (E T : WeierstrassCurve.Affine K) [E.IsElliptic] [T.IsElliptic]
    (σ : F ≃ₐ[K] F) (r : F) (hr : r ≠ 0) (hs : σ r = -r)
    (hT : (T⁄F) = ⟨0, (E⁄F).b₂ * r ^ 2, 0, 8 * (E⁄F).b₄ * (r ^ 2) ^ 2,
      16 * (E⁄F).b₆ * (r ^ 2) ^ 3⟩) :
    ∃ u : (E⁄F).Point →+ (T⁄F).Point, Function.Bijective u ∧
      ∀ P, Point.map (W' := E) σ.toAlgHom P = -P ↔
        Point.map (W' := T) σ.toAlgHom (u P) = u P := by
  have : (E⁄F).IsElliptic := inferInstanceAs (WeierstrassCurve.map E (algebraMap K F)).IsElliptic
  have : (T⁄F).IsElliptic := inferInstanceAs (WeierstrassCurve.map T (algebraMap K F)).IsElliptic
  obtain ⟨u, hu, hc⟩ := coords_bij (E⁄F) (T⁄F) r hr hT
  refine ⟨u, hu, fun P => ?_⟩
  have e : u (Point.map (W' := E) σ.toAlgHom P) =
      -Point.map (W' := T) σ.toAlgHom (u P) := by
    rcases P with _ | ⟨x,y,h⟩
    · change u (0 : (E⁄F).Point) = -Point.map (W' := T) σ.toAlgHom (u 0)
      rw [map_zero, map_zero, neg_zero]
    rw [Point.map_some, hc, hc, Point.map_some, Point.neg_some, Point.some.injEq]
    change 4 * r ^ 2 * σ x = σ (4 * r ^ 2 * x) ∧
      4 * r ^ 3 * (2 * σ y + algebraMap K F E.a₁ * σ x + algebraMap K F E.a₃) =
        (T⁄F).negY (σ (4 * r ^ 2 * x))
          (σ (4 * r ^ 3 * (2 * y + algebraMap K F E.a₁ * x + algebraMap K F E.a₃)))
    rw [hT]
    simp only [negY, map_mul, map_add, map_pow, map_ofNat, hs, AlgEquiv.commutes,
      zero_mul, sub_zero]
    constructor <;> ring
  rw [← hu.1.eq_iff, e, map_neg, neg_inj]

end Quadratic

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R1_H2_R1.H2 := by
  intro hf hi hz K F _ _ _ _ _ _ _ E _ D hD h₀ hq σ hn
  classical
  obtain ⟨τ, _, ht⟩ := OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R1_H2_R1.quadratic_generator (K := K) (F := F)
  have gen : ∀ ρ : F ≃ₐ[K] F, ρ ≠ 1 → ρ = σ :=
    fun ρ hρ => (ht ρ hρ).trans (ht σ hn).symm
  obtain ⟨d, r, hd, hr, hs, he⟩ := radical σ hn gen
  let T : WeierstrassCurve.Affine K := ⟨0, E.b₂ * d, 0, 8 * E.b₄ * d ^ 2, 16 * E.b₆ * d ^ 3⟩
  have hT : T.IsElliptic := ellipticTwist E d hd
  have hb : IsSquare (algebraMap K F d) := ⟨r, by rw [he, pow_two]⟩
  obtain ⟨B, hB⟩ := hf K F E d hd hb
  have hag : ∃ B : ℝ, ∀ z : ℂ, B < z.re → D z = T.LSeries z := by
    refine ⟨max (3/2) B, fun z h => ?_⟩
    obtain ⟨hl, hr'⟩ := max_lt_iff.mp h
    exact (hq z hl).trans (hB z hr').symm
  have : Infinite T.Point := hi K T D hD h₀ hag
  obtain ⟨hfg, p, hp, hpos, hlt⟩ := hz K T D hD h₀ hag
  obtain ⟨R,hR,hspan⟩ := one_generator (one_of_quotient (A := T.Point) hp hpos hlt)
  have htF : (T⁄F) = ⟨0, (E⁄F).b₂ * r ^ 2, 0, 8 * (E⁄F).b₄ * (r ^ 2) ^ 2,
      16 * (E⁄F).b₆ * (r ^ 2) ^ 3⟩ := by
    simp only [T, Affine.baseChange, WeierstrassCurve.baseChange,
      map_b₂, map_b₄, map_b₆]
    simp only [WeierstrassCurve.map, map_zero, map_mul, map_pow, map_ofNat, he]
  obtain ⟨u, hu, hfix⟩ := anti_transfer E T σ r hr hs htF
  let j : T.Point →+ (T⁄F).Point := Point.baseChange (W' := T) K F
  have hj : Function.Injective j := Point.map_injective (W' := T) (Algebra.ofId K F)
  obtain ⟨P, hP⟩ := hu.2 (j R)
  refine ⟨P, (hfix P).mpr ?_, ?_, ?_⟩
  · rw [hP]
    exact Point.map_baseChange (W' := T) σ.toAlgHom R
  · intro n hn'
    apply hR n
    apply hj
    rw [map_zsmul, ← hP, ← map_zsmul, hn', map_zero, map_zero]
  · intro Q hQ
    obtain ⟨V, hV⟩ := OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R1_H2_R1.descent T σ gen (u Q) ((hfix Q).mp hQ)
    change j V = u Q at hV
    obtain ⟨a, b, ha, hab⟩ := hspan V
    refine ⟨a, b, ha, hu.1 ?_⟩
    rw [map_zsmul, map_zsmul, hP, ← hV, ← map_zsmul, ← map_zsmul, hab]

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R1_H2_R1_H2_R1
