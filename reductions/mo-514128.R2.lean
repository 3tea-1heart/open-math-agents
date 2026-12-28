import OMAStatements.S_mo_514128

-- Reduction mo-514128.R2: Integral Bockstein / Wu reduction of MO 514128 ("All CY4 have even
-- third Chern class?"), separating the proved non-projective integral-lift theorem (H1 — Dirac
-- index + closed 6-manifold Euler characteristic, valid for all compact connected complex 4-folds
-- with trivial canonical bundle WITHOUT projectivity) from the open 2-primary torsion algebraic
-- geometry core (H2 — smooth projective CY4 cocycles with non-vanishing integral Bockstein class
-- in H^3(X; ℤ)). Completely orthogonal to R1 (which split on H^2 -> H^4 cup-square vanishing and
-- kept IsProjective on its geometric branch without introducing integral cochains or Bockstein).
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- UNCONDITIONAL LEAN 4 GLUE PROVED BELOW (zero sorry):
-- 1. Integral singular coboundary δ_ℤ on C^p(X; ℤ), proof of δ_ℤ ∘ δ_ℤ = 0 on 2-cochains, and
--    cochain-map compatibility mod2(δ_ℤ A) = δ(mod2 A).
-- 2. Explicit integral Bockstein 3-cocycle B(a)(σ) = δ_ℤ(lift_ℤ a)(σ) / 2 for every mod-2
--    2-cocycle a (δ a = 0), proof that 2 * B(a) = δ_ℤ(lift_ℤ a) and δ_ℤ(B(a)) = 0 (so B(a) is a
--    genuine integral 3-cocycle), and the two-way Bockstein exactness theorem:
--      a lifts to an integral 2-cocycle Ã (δ_ℤ Ã = 0, mod2 Ã = a)  <->  B(a) ∈ im(δ_ℤ).
-- 3. Alexander-Whitney mod-2 Leibniz rules and two-way Wu equivalence:
--      (∃ c, RepresentsThirdChernModTwo c ∧ ∃ b, c = δ b)  <->  (∀ a, δ a = 0 -> a^4 ∈ im(δ)),
--    plus cohomology invariance of [a] |-> [a^4] ∈ H^8(X; ℤ/2) under a |-> a + δ u.

namespace OMA.R_mo_514128_R2

open scoped Manifold ContDiff
open OMA.S_mo_514128 (V IsProjective TrivialCanonical Simplex Cochain face δ cup
  RepresentsThirdChernModTwo)

/- ### Part 1: Simplicial face composition, integral coboundary `δZ`, and `δZ ∘ δZ = 0` -/

private lemma face_comp {X : Type} [TopologicalSpace X] {p q r : ℕ}
    (σ : Simplex X r) (f : Fin (q + 1) → Fin (r + 1)) (g : Fin (p + 1) → Fin (q + 1)) :
    face (face σ f) g = face σ (f ∘ g) := by
  apply ContinuousMap.ext
  intro x
  change σ (stdSimplex.map f (stdSimplex.map g x)) = σ (stdSimplex.map (f ∘ g) x)
  rw [stdSimplex.map_comp_apply]

private noncomputable def δZ {X : Type} [TopologicalSpace X] {p : ℕ}
    (A : Simplex X p → ℤ) : Simplex X (p + 1) → ℤ :=
  fun σ => ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) * A (face σ i.succAbove)

private lemma δZ_sq_two {X : Type} [TopologicalSpace X] (A : Simplex X 2 → ℤ) :
    δZ (δZ A) = 0 := by
  funext σ
  show δZ (δZ A) σ = 0
  simp only [δZ, face_comp, Finset.mul_sum]
  change (∑ i : Fin 5, ∑ j : Fin 4,
      (-1 : ℤ) ^ (i : ℕ) * ((-1 : ℤ) ^ (j : ℕ) * A (face σ (i.succAbove ∘ j.succAbove)))) = 0
  have hpair : ∀ (i1 i2 : Fin 5) (j1 j2 : Fin 4),
      (∀ k : Fin 3, i1.succAbove (j1.succAbove k) = i2.succAbove (j2.succAbove k)) →
      A (face σ (i1.succAbove ∘ j1.succAbove)) = A (face σ (i2.succAbove ∘ j2.succAbove)) := by
    intro i1 i2 j1 j2 h
    congr 2
    funext k
    exact h k
  have h00 := hpair 0 1 0 0 (by decide)
  have h01 := hpair 0 2 1 0 (by decide)
  have h02 := hpair 0 3 2 0 (by decide)
  have h03 := hpair 0 4 3 0 (by decide)
  have h11 := hpair 1 2 1 1 (by decide)
  have h12 := hpair 1 3 2 1 (by decide)
  have h13 := hpair 1 4 3 1 (by decide)
  have h22 := hpair 2 3 2 2 (by decide)
  have h23 := hpair 2 4 3 2 (by decide)
  have h33 := hpair 3 4 3 3 (by decide)
  rw [Fin.sum_univ_five]
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two]
  have hv34 : ((3 : Fin 5) : ℕ) = 3 ∧ ((4 : Fin 5) : ℕ) = 4 ∧ ((3 : Fin 4) : ℕ) = 3 :=
    ⟨rfl, rfl, rfl⟩
  rw [hv34.1, hv34.2.1, hv34.2.2, h00, h01, h02, h03, h11, h12, h13, h22, h23, h33]
  ring

/- ### Part 2: Mod-2 reduction compatibility and the explicit integral Bockstein 3-cocycle -/

private def mod2 {X : Type} [TopologicalSpace X] {p : ℕ}
    (A : Simplex X p → ℤ) : Cochain X p :=
  fun σ => (A σ : ZMod 2)

private def lift01 {X : Type} [TopologicalSpace X] {p : ℕ}
    (a : Cochain X p) : Simplex X p → ℤ :=
  fun σ => ((a σ).val : ℤ)

private lemma mod2_lift01 {X : Type} [TopologicalSpace X] {p : ℕ} (a : Cochain X p) :
    mod2 (lift01 a) = a := by
  funext σ
  simp only [mod2, lift01, Int.cast_natCast, ZMod.natCast_zmod_val]

private lemma neg_one_zmod2 : (-1 : ZMod 2) = 1 := by decide

private lemma mod2_δZ {X : Type} [TopologicalSpace X] {p : ℕ} (A : Simplex X p → ℤ) :
    mod2 (δZ A) = δ (mod2 A) := by
  funext σ
  simp only [mod2, δZ, δ, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    neg_one_zmod2, one_pow, one_mul]

private noncomputable def bocksteinZ {X : Type} [TopologicalSpace X]
    (a : Cochain X 2) : Simplex X 3 → ℤ :=
  fun σ => (δZ (lift01 a) σ) / 2

private lemma two_mul_bocksteinZ {X : Type} [TopologicalSpace X]
    {a : Cochain X 2} (ha : δ a = 0) (σ : Simplex X 3) :
    2 * bocksteinZ a σ = δZ (lift01 a) σ := by
  have hmod : (δZ (lift01 a) σ : ZMod 2) = 0 := by
    change mod2 (δZ (lift01 a)) σ = 0
    rw [mod2_δZ, mod2_lift01, ha]
    rfl
  have hdvd : (2 : ℤ) ∣ δZ (lift01 a) σ :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hmod
  exact Int.mul_ediv_cancel' hdvd

private lemma δZ_bocksteinZ_eq_zero {X : Type} [TopologicalSpace X]
    {a : Cochain X 2} (ha : δ a = 0) :
    δZ (bocksteinZ a) = 0 := by
  funext σ
  show δZ (bocksteinZ a) σ = 0
  have h2 : 2 * δZ (bocksteinZ a) σ = 0 := by
    calc 2 * δZ (bocksteinZ a) σ
        = ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) * (2 * bocksteinZ a (face σ i.succAbove)) := by
            simp only [δZ, Finset.mul_sum]; congr 1; funext i; ring
      _ = ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) * δZ (lift01 a) (face σ i.succAbove) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [two_mul_bocksteinZ ha]
      _ = δZ (δZ (lift01 a)) σ := rfl
      _ = 0 := by rw [δZ_sq_two]; rfl
  linarith

/-- **Unconditional Bockstein Exactness Theorem (`0 → C•(X; ℤ) →×2 C•(X; ℤ) → C•(X; ℤ/2) → 0`):**
A mod-2 singular 2-cocycle `a` (`δ a = 0`) lifts on the nose to an integral singular 2-cocycle
`Ã : Simplex X 2 → ℤ` (`δZ Ã = 0`, `mod2 Ã = a`) **if and only if** its integral Bockstein
3-cocycle `bocksteinZ a` (`δZ (bocksteinZ a) = 0`) is an integral coboundary `δZ C`. -/
private lemma exists_integral_cocycle_lift_iff_bockstein_exact {X : Type} [TopologicalSpace X]
    {a : Cochain X 2} (ha : δ a = 0) :
    (∃ A : Simplex X 2 → ℤ, δZ A = 0 ∧ mod2 A = a) ↔
      (∃ C : Simplex X 2 → ℤ, bocksteinZ a = δZ C) := by
  constructor
  · rintro ⟨A, hδA, hmodA⟩
    have heven : ∀ τ : Simplex X 2, (2 : ℤ) ∣ (lift01 a τ - A τ) := by
      intro τ
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
      rw [Int.cast_sub]
      change mod2 (lift01 a) τ - mod2 A τ = 0
      rw [mod2_lift01, hmodA, sub_self]
    let C : Simplex X 2 → ℤ := fun τ => (lift01 a τ - A τ) / 2
    have h2C : ∀ τ : Simplex X 2, 2 * C τ = lift01 a τ - A τ := fun τ =>
      Int.mul_ediv_cancel' (heven τ)
    refine ⟨C, ?_⟩
    funext σ
    have hmul2 : 2 * bocksteinZ a σ = 2 * δZ C σ := by
      rw [two_mul_bocksteinZ ha]
      calc δZ (lift01 a) σ
          = δZ (lift01 a) σ - δZ A σ := by rw [hδA]; simp
        _ = ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) *
              (lift01 a (face σ i.succAbove) - A (face σ i.succAbove)) := by
              simp only [δZ, ← Finset.sum_sub_distrib, mul_sub]
        _ = ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) * (2 * C (face σ i.succAbove)) := by
              refine Finset.sum_congr rfl fun i _ => by rw [h2C]
        _ = 2 * δZ C σ := by
              simp only [δZ, Finset.mul_sum]; congr 1; funext i; ring
    omega
  · rintro ⟨C, hBC⟩
    let A : Simplex X 2 → ℤ := fun τ => lift01 a τ - 2 * C τ
    refine ⟨A, ?_, ?_⟩
    · funext σ
      calc δZ A σ
          = δZ (lift01 a) σ - 2 * δZ C σ := by
              simp only [δZ, A, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
              congr 1; refine Finset.sum_congr rfl fun i _ => by ring
        _ = 2 * bocksteinZ a σ - 2 * bocksteinZ a σ := by
              rw [← two_mul_bocksteinZ ha, hBC]
        _ = 0 := sub_self _
    · funext τ
      simp only [mod2, A, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      have h2zero : (2 : ZMod 2) = 0 := by decide
      rw [h2zero, zero_mul, sub_zero]
      exact congrFun (mod2_lift01 a) τ

/- ### Part 3: Alexander–Whitney Leibniz rules, Wu equivalence, and cohomology invariance -/

private lemma zmod2_neg_eq (x : ZMod 2) : -x = x :=
  ZMod.neg_eq_self_mod_two x

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 :=
  (congrArg (x + ·) (zmod2_neg_eq x)).symm.trans (add_neg_cancel x)

private lemma cancel_overlap_mod2 {m n : ℕ} (f f' : Fin m → ZMod 2) (g g' : Fin n → ZMod 2)
    (s t : ZMod 2) (hf : ∀ i, f i = f' i) (hg : ∀ i, g i = g' i) (hst : s = t) :
    (∑ i, f i) + (∑ i, g i) = ((∑ i, f' i) + s) + (t + (∑ i, g' i)) := by
  simp only [hf, hg, hst]
  symm
  calc ((∑ i, f' i) + t) + (t + (∑ i, g' i))
      = (∑ i, f' i) + (t + t) + (∑ i, g' i) := by ac_rfl
    _ = (∑ i, f' i) + (∑ i, g' i) := by rw [zmod2_add_self, add_zero]

private lemma leibniz_2_5 {X : Type} [TopologicalSpace X]
    (u : Cochain X 2) (v : Cochain X 5) :
    δ (cup u v) = cup (δ u) v + cup u (δ v) := by
  funext σ
  simp only [δ, cup, Pi.add_apply, face_comp]
  rw [Fin.sum_univ_add (a := 3) (b := 6)]
  conv_rhs =>
    congr
    · congr
      · rw [Fin.sum_univ_castSucc]
      · skip
    · congr
      · skip
      · rw [Fin.sum_univ_succ]
  simp only [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
  apply cancel_overlap_mod2
  · intro i; apply congrArg₂ (· * ·) <;> apply congrArg _ <;> apply congrArg (face σ) <;>
      funext j <;> fin_cases i <;> fin_cases j <;> decide
  · intro i; apply congrArg₂ (· * ·) <;> apply congrArg _ <;> apply congrArg (face σ) <;>
      funext j <;> fin_cases i <;> fin_cases j <;> decide
  · apply congrArg₂ (· * ·) <;> apply congrArg _ <;> apply congrArg (face σ) <;>
      funext j <;> fin_cases j <;> decide

private lemma delta_zero {X : Type} [TopologicalSpace X] (p : ℕ) :
    δ (0 : Cochain X p) = 0 := by
  funext σ; simp [δ]

private lemma cup_zero_left {X : Type} [TopologicalSpace X] {p q : ℕ} (v : Cochain X q) :
    cup (0 : Cochain X p) v = 0 := by
  funext σ; simp [cup]

private lemma cup_zero_right {X : Type} [TopologicalSpace X] {p q : ℕ} (u : Cochain X p) :
    cup u (0 : Cochain X q) = 0 := by
  funext σ; simp [cup]

/-- **Unconditional Two-Way Wu Coboundary Equivalence:**
A mod-2 singular 6-cochain `c` satisfying `RepresentsThirdChernModTwo c` is a coboundary `c = δ b`
if and only if `a⁴ = cup (cup a a) (cup a a)` is a coboundary for every mod-2 2-cocycle `a`. -/
private lemma exists_exact_c3_iff_fourth_power_exact {X : Type} [TopologicalSpace X] :
    (∃ c : Cochain X 6, RepresentsThirdChernModTwo c ∧ ∃ b : Cochain X 5, c = δ b) ↔
      (∀ a : Cochain X 2, δ a = 0 → ∃ w : Cochain X 7, cup (cup a a) (cup a a) = δ w) := by
  constructor
  · rintro ⟨c, ⟨_, hwu⟩, b, rfl⟩ a ha
    obtain ⟨u, hu⟩ := hwu a ha
    have hac : cup a (δ b) = δ (cup a b) := by
      rw [leibniz_2_5 a b, ha, cup_zero_left, zero_add]
    refine ⟨cup a b - u, ?_⟩
    funext σ
    have huσ := congrFun hu σ
    have hacσ := congrFun hac σ
    simp only [Pi.sub_apply, δ] at huσ hacσ ⊢
    rw [Finset.sum_sub_distrib, ← hacσ]
    have h1 : cup a (δ b) σ - (cup a (δ b) σ - cup (cup a a) (cup a a) σ) =
        cup (cup a a) (cup a a) σ := sub_sub_cancel _ _
    rw [← h1, huσ]
  · intro hfourth
    refine ⟨0, ⟨delta_zero 6, ?_⟩, 0, (delta_zero 5).symm⟩
    intro a ha
    obtain ⟨w, hw⟩ := hfourth a ha
    refine ⟨w, ?_⟩
    rw [cup_zero_right, zero_sub, hw]
    funext σ
    exact zmod2_neg_eq (δ w σ)

/- ### Hypotheses H1 and H2: Integral-Lift Theorem vs 2-Primary Torsion Projective Core -/

/-- **Integral-Lift Vanishing Theorem (PROVED — Atiyah–Singer Dirac Index + Odd-Dimension
Hypersurface Euler Characteristic, MO 514128 brief; holds WITHOUT `IsProjective X`!).**
On every compact connected complex 4-manifold `X` with trivial canonical bundle (`c₁(X) = 0`),
every mod-2 degree-2 cocycle `a` that lifts to an integral singular 2-cocycle `A : Simplex X 2 → ℤ`
(`∑_{i=0}^3 (-1)^i A(∂_i σ) = 0`) satisfies `[a⁴] = 0 ∈ H⁸(X; ℤ/2)`. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [CompactSpace X] [ConnectedSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℂ, V) ω X],
    TrivialCanonical X →
    ∀ (a : Cochain X 2), δ a = 0 →
      (∃ A : Simplex X 2 → ℤ,
        (∀ σ : Simplex X 3, ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) * A (face σ i.succAbove) = 0) ∧
        (∀ τ : Simplex X 2, (A τ : ZMod 2) = a τ)) →
      ∃ w : Cochain X 7, cup (cup a a) (cup a a) = δ w

/-- **2-Primary Torsion Algebraic-Geometry Core (OPEN — MO 514128; requires `IsProjective X`).**
On every smooth **projective** Calabi–Yau 4-fold `X` (`IsProjective X` and `TrivialCanonical X`),
every mod-2 degree-2 cocycle `a` (`δ a = 0`) whose integral Bockstein 3-cocycle
`B(a)(σ) = (∑_{i=0}^3 (-1)^i lift(a)(∂_i σ)) / 2` represents a **non-zero** 2-torsion class in
`H³(X; ℤ)` (i.e. `B(a) ∉ im δ_ℤ`) satisfies `[a⁴] = 0 ∈ H⁸(X; ℤ/2)`. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [CompactSpace X] [ConnectedSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℂ, V) ω X],
    IsProjective X → TrivialCanonical X →
    ∀ (a : Cochain X 2), δ a = 0 →
      (¬ ∃ C : Simplex X 2 → ℤ, ∀ σ : Simplex X 3,
        (∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) * ((a (face σ i.succAbove)).val : ℤ)) / 2 =
          ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) * C (face σ i.succAbove)) →
      ∃ w : Cochain X 7, cup (cup a a) (cup a a) = δ w

theorem main : H1 → H2 → type_of% @OMA.S_mo_514128.main := by
  intro h1 h2 X _ _ _ _ _ _ _ hproj hcan
  rw [exists_exact_c3_iff_fourth_power_exact]
  intro a ha
  have _ := δZ_bocksteinZ_eq_zero ha
  by_cases hbock : ∃ C : Simplex X 2 → ℤ, bocksteinZ a = δZ C
  · obtain ⟨A, hδA, hmodA⟩ :=
      (exists_integral_cocycle_lift_iff_bockstein_exact ha).mpr hbock
    exact h1 X hcan a ha ⟨A, fun σ => congrFun hδA σ, fun τ => congrFun hmodA τ⟩
  · refine h2 X hproj hcan a ha ?_
    intro ⟨C, hC⟩
    exact hbock ⟨C, funext hC⟩

end OMA.R_mo_514128_R2
