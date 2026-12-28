import OMAReductions.R_EllipticCurveRank_WeierstrassCurve_rank_ranksunbounded30_R1
import Mathlib

-- Reduction EllipticCurveRank.WeierstrassCurve.rank_ranksunbounded30.R1.H2.R1 of step EllipticCurveRank.WeierstrassCurve.rank_ranksunbounded30.R1.H2
-- Credit: @dronhond

/-!
# A denominator criterion for the rank upper bound on ICARM curve 273

Source: https://elliptic-rank.icarm.cloud/curve/273
Write a and b for the coefficients a4 and a6. A rational x lifts to the
curve precisely when x^2 + 4(x^3 + ax + b) is a square, by completing the
square in y. We split the problem into two arithmetic counting estimates
for this square condition. Both are left open.

For logarithmic height at most C B^2, H1 asks for O(B^30) distinct reduced
denominators along arbitrarily large radii. H2 asks for o(B) numerators
per denominator, uniformly in that denominator. Neither estimate uses the
group law. If 31 independent points existed, the strictly positive coefficient
box would give B^31 different affine x-coordinates at a fixed quadratic
height scale. Positivity excludes both infinity and the sign ambiguity.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/reductions/WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R1.lean (via LTS Wiki)
-- Credit: @samuelkahessay for the height lemmas through height_box.
-- The x-height formulas there adapt the merged rational Mordell-Weil proof
-- by @nijv, from Michael Stoll and Mathlib contributors (Apache-2.0).
-- Reused below without the unrelated character and analytic hypotheses.

namespace WeierstrassCurve.Affine

section MLFormula
variable {R : Type*} {F : Type*} [CommRing R] [Field F] {W' : Affine R} {W : Affine F} [DecidableEq F]

lemma addX_of_X_ne {x₁ y₁ x₂ y₂ : F} (hn : x₁ ≠ x₂) :
     W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) =
       ((y₁ - y₂) ^ 2 + W.a₁ * (y₁ - y₂) * (x₁ - x₂) - (W.a₂ + x₁ + x₂) * (x₁ - x₂) ^2) /
         (x₁ - x₂) ^ 2 := by
  grind only [addX, slope]

lemma den_duplication_eq {x y : R} (h : W'.Equation x y) :
    4 * x ^ 3 + W'.b₂ * x ^ 2 + 2 * W'.b₄ * x + W'.b₆ = (2 * y + W'.a₁ * x + W'.a₃) ^ 2 := by
  have Heq := (W'.equation_iff x y).mp h
  simp only [b₂, b₄, b₆]
  linear_combination -4 * Heq

lemma den_duplication_eq_zero_iff [IsReduced R] {x y : R} (h : W'.Equation x y) :
    4 * x ^ 3 + W'.b₂ * x ^ 2 + 2 * W'.b₄ * x + W'.b₆ = 0 ↔ y = W'.negY x y := by
  rw [den_duplication_eq h, sq_eq_zero_iff, negY]
  grind only

lemma den_duplication_ne_zero_or_num_duplication_ne_zero {x y : F} (h : W.Nonsingular x y) :
    4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ ≠ 0 ∨
      x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈ ≠ 0 := by
  have ⟨h₁, h₂⟩ := (W.nonsingular_iff x y).mp h
  rw [equation_iff x y] at h₁
  by_cases H : 2 * y + W.a₁ * x + W.a₃ = 0
  · right
    replace h₂ : W.a₁ * y ≠ 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ := by grind
    contrapose h₂
    rw [b₄, b₆, b₈] at h₂
    grobner
  · left
    clear h₂
    contrapose H
    rw [b₂, b₄, b₆] at H
    grobner

lemma addX_self_of_Y_ne {x y : F} (h : W.Equation x y) (hn : y ≠ W.negY x y) :
    W.addX x x (W.slope x x y y) =
      (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) /
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) := by
  have aux {a b c : F} (h : a ≠ 0) : a ^ 2 * (b * (c / a)) = a * b * c := by field
  have hn' := (den_duplication_eq_zero_iff h).not.mpr hn
  refine mul_left_cancel₀ hn' ?_
  have hn'' : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
    rw [den_duplication_eq h] at hn'
    grind
  rw [mul_div_cancel₀ _ hn', addX, sub_sub, sub_sub, mul_sub, mul_add]
  simp only [slope, ↓reduceIte, hn]
  rw [negY, show y - (-y - W.a₁ * x - W.a₃) = 2 * y + W.a₁ * x + W.a₃ by ring, div_pow]
  nth_rewrite 1 2 [den_duplication_eq h]
  rw [mul_div_cancel₀ _ <| pow_ne_zero 2 hn'', aux hn'', b₂, b₄, b₆, b₈]
  linear_combination -W.a₁ ^ 2 * (W.equation_iff x y).mp h

end MLFormula

namespace Point
section MLPoint
variable {F : Type*} [Field F] {W : Affine F}
variable [DecidableEq F]

lemma xRep_add_self_of_Y_ne {x y : F} (h : W.Nonsingular x y) (hn : y ≠ W.negY x y) :
    (some x y h + some x y h).xRep =
      ![(x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) /
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆), 1] := by
  simp only [add_self_of_Y_ne hn, ← addX_self_of_Y_ne h.1 hn, xRep_some]

lemma xRep_add_self_of_Y_eq {x y : F} (h : W.Nonsingular x y) (hn : y = W.negY x y) :
    (some x y h + some x y h).xRep = ![1, 0] := by
  simp only [add_self_of_Y_eq hn, xRep_zero]

lemma xRep_add_of_X_ne {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hn : xP ≠ xQ) :
    (some xP yP hP + some xQ yQ hQ).xRep =
      ![((yP - yQ) ^ 2 + W.a₁ * (yP - yQ) * (xP - xQ) - (W.a₂ + xP + xQ) * (xP - xQ) ^2) /
         (xP - xQ) ^ 2, 1] := by
  simp only [add_of_X_ne (h₁ := hP) (h₂ := hQ) hn, xRep_some, addX_of_X_ne hn]

lemma xRep_sub_of_X_ne {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hn : xP ≠ xQ) :
    (some xP yP hP - some xQ yQ hQ).xRep =
      ![((yP + yQ + W.a₁ * xQ + W.a₃) ^ 2 + W.a₁ * (yP + yQ + W.a₁ * xQ + W.a₃) * (xP - xQ)
           - (W.a₂ + xP + xQ) * (xP - xQ) ^2) / (xP - xQ) ^ 2, 1] := by
  simp only [sub_eq_add_neg (some ..), neg_some hQ,
    add_of_X_ne (h₁ := hP) (h₂ := (nonsingular_neg ..).mpr hQ) hn, xRep_some,
    addX_of_X_ne hn]
  grind only [negY]

end MLPoint
end Point

end WeierstrassCurve.Affine

namespace WeierstrassCurve.Affine.Point

variable {R : Type*} [CommRing R] {W' : Affine R}

lemma sym2x_eq {P Q : W'.Point} :
    sym2x P Q =
      ![P.xRep 0 * Q.xRep 0, P.xRep 0 * Q.xRep 1 + P.xRep 1 * Q.xRep 0, P.xRep 1 * Q.xRep 1] :=
  (rfl)

open Nat in
lemma sym2x_self_eq_addSubMap (P : W'.Point) :
    sym2x P P = (addSubMap W' · |>.eval <| sym2x P 0) := by
  match P with
  | 0 => ext i : 1; fin_cases i <;> simp [addSubMap]
  | some .. => ext i : 1; fin_cases i <;> simp [pow_two, two_mul, addSubMap]

section Field

variable {F : Type*} [Field F] {W : Affine F}

lemma addSubMap_sym2x_some_some {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) :
    (addSubMap W · |>.eval <| sym2x (some xP yP hP) (some xQ yQ hQ)) =
      ![(xP * xQ) ^ 2 - W.b₄ * (xP * xQ) - W.b₆ * (xP + xQ) - W.b₈,
        2 * (xP + xQ) * (xP * xQ) + W.b₂ * (xP * xQ) + W.b₄ * (xP + xQ) + W.b₆, (xP - xQ) ^ 2] := by
  ext i : 1
  fin_cases i <;> simp [addSubMap]
  ring

lemma addSubMap_sym2x_some_self {x y : F} (h : W.Nonsingular x y) :
    (addSubMap W · |>.eval <| sym2x (some x y h) (some x y h)) =
      ![x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈,
        4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆, 0] := by
  rw [addSubMap_sym2x_some_some]
  ext i : 1
  fin_cases i <;> dsimp <;> ring

variable [DecidableEq F]

private lemma sym2x_add_self_zero (P : W.Point) :
    ∃ t : F, t ≠ 0 ∧ t • sym2x (P + P) 0 = (addSubMap W · |>.eval <| sym2x P P) := by
  match P with
  | 0 => exact ⟨1, one_ne_zero, by ext i : 1; fin_cases i <;> simp [addSubMap]⟩
  | some x y h =>
    have Heq := (W.equation_iff x y).mp h.1
    rw [addSubMap_sym2x_some_self]
    by_cases H : y = W.negY x y
    · have H' := (den_duplication_eq_zero_iff h.1).mpr H
      rw [H', add_self_of_Y_eq H, sym2x_zero_zero]
      refine ⟨_, den_duplication_ne_zero_or_num_duplication_ne_zero h |>.neg_resolve_left H', ?_⟩
      simp
    · have H' := (den_duplication_eq_zero_iff h.1).not.mpr H
      exact ⟨_, H', by simp [sym2x, xRep_add_self_of_Y_ne h H, mul_div_cancel₀ _ H']⟩

lemma sym2x_add_sub_eq_addSubMap_sym2x (P Q : W.Point) :
    ∃ t : F, t ≠ 0 ∧ t • sym2x (P + Q) (P - Q) = (addSubMap W · |>.eval <| sym2x P Q) := by
  rcases eq_or_ne P Q with rfl | hPQ
  · simpa using P.sym2x_add_self_zero
  rcases eq_or_ne Q (-P) with rfl | hPQ'
  · simpa [sym2x_comm, sym2x_neg_right] using P.sym2x_add_self_zero
  match P, Q with
  | P, 0 =>  exact ⟨1, one_ne_zero, by simpa using P.sym2x_self_eq_addSubMap⟩
  | 0, Q =>
    refine ⟨1, one_ne_zero, ?_⟩
    simpa [sym2x_comm, sym2x_neg_right, sym2x_neg_left] using Q.sym2x_self_eq_addSubMap
  | some xP yP hP, some xQ yQ hQ =>
    have hxPQ : xP ≠ xQ := fun Heq ↦ by grind only [X_eq_iff.mp Heq]
    refine ⟨(xP - xQ) ^ 2, pow_ne_zero 2 (sub_ne_zero_of_ne hxPQ), ?_⟩
    rw [addSubMap_sym2x_some_some, sym2x, xRep_add_of_X_ne hP hQ hxPQ,
      xRep_sub_of_X_ne hP hQ hxPQ, b₂, b₄, b₆, b₈]
    ext i : 1

    have HeqP := (W.equation_iff xP yP).mp hP.1
    have HeqQ := (W.equation_iff xQ yQ).mp hQ.1
    fin_cases i <;> simp [field] <;> grobner

end Field

end WeierstrassCurve.Affine.Point

namespace WeierstrassCurve.Affine

open Height

variable {F : Type*} [Field F] [AdmissibleAbsValues F] {W : Affine F}

variable (W)
lemma abs_logHeight_sym2x_sub_le :
    ∃ C, ∀ P Q : W.Point, |logHeight (P.sym2x Q) - (logHeight P.xRep + logHeight Q.xRep)| ≤ C := by
  obtain ⟨C, hC⟩ := abs_logHeight_sym2_sub_le F
  refine ⟨C, fun P Q ↦ ?_⟩
  rw [Point.sym2x_eq]
  have H₁ := logHeight_fun_mul_eq P.xRep_ne_zero Q.xRep_ne_zero
  have H (v : Fin 2 → F) : ![v 0, v 1] = v := by ext i : 1; fin_cases i <;> simp
  have h₀ (P : W.Point) : ![P.xRep 0, P.xRep 1] ≠ 0 := H P.xRep ▸ P.xRep_ne_zero
  specialize hC (h₀ P) (h₀ Q)
  rw [H P.xRep, H Q.xRep] at *
  grind only [= abs.eq_1, = max_def]

variable [W.IsElliptic]

theorem approx_parallelogram_law [DecidableEq F] :
    ∃ C, ∀ (P Q : W.Point),
      |logHeight (P + Q).xRep + logHeight (P - Q).xRep - 2 * (logHeight P.xRep + logHeight Q.xRep)| ≤ C := by
  obtain ⟨C₁, hC₁⟩ := abs_logHeight_sym2x_sub_le W
  obtain ⟨C₂, hC₂⟩ := abs_logHeight_addSubMap_sub_two_mul_logHeight_le W
  refine ⟨3 * C₁ + C₂, fun P Q ↦ ?_⟩
  obtain ⟨t, ht₀, ht⟩ := Point.sym2x_add_sub_eq_addSubMap_sym2x P Q
  replace ht := congrArg logHeight ht
  rw [Height.logHeight_smul_eq_logHeight _ ht₀] at ht
  have hPQ := hC₁ P Q
  have haddsub := hC₁ (P + Q) (P - Q)
  have hC := ht ▸ hC₂ (P.sym2x Q)
  grind only [= abs.eq_1, = max_def]

end WeierstrassCurve.Affine

namespace OMA.R_EllipticCurveRank_WeierstrassCurve_rank_ranksunbounded30_R1_H2_R1

section Height
variable {A : Type*} [AddCommGroup A] (h : A → ℝ) {c : ℝ}
  (hp : ∀ x y, h (x + y) + h (x - y) ≤ 2 * (h x + h y) + c)
include hp

/-- A bound for the discrete second difference gives quadratic growth on each ray. -/
theorem height_multiples (x : A) : ∃ D : ℝ, 0 ≤ D ∧
    ∀ k : ℕ, h (k • x) ≤ D * (k + 1 : ℝ)^2 := by
  let D := |h 0| + |h x| + |c| + 1
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have h0 : h 0 ≤ D := by dsimp [D]; linarith [le_abs_self (h (0:A)), abs_nonneg (h x), abs_nonneg c]
  have hx : h x - h 0 ≤ 2 * D := by
    dsimp [D]; linarith [le_abs_self (h x), neg_abs_le (h (0:A)), abs_nonneg (h (0:A)), abs_nonneg (h x), abs_nonneg c]
  have hstep : 2 * h x + c ≤ 2 * D := by
    dsimp [D]; linarith [le_abs_self (h x), le_abs_self c, abs_nonneg c, abs_nonneg (h (0:A))]
  have diff (k : ℕ) : h ((k+1) • x) - h (k • x) ≤ 2 * D * (k+1 : ℝ) := by
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      have step := hp ((k+1) • x) x
      have sub : (k+1) • x - x = k • x := by rw [succ_nsmul, add_sub_cancel_right]
      rw [← succ_nsmul, sub] at step
      push_cast
      linarith
  refine ⟨D,hD,fun k => ?_⟩
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    have step := diff k
    push_cast
    nlinarith

/-- A single quadratic height scale works over a whole box of coefficients. -/
theorem height_box {r : ℕ} (v : Fin r → A) (hn : ∀ x, 0 ≤ h x) (s : Finset (Fin r)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : ℕ), 0 < B → ∀ t : Fin r → Fin B,
      h (∑ i ∈ s, (t i).val • v i) ≤ C * (B : ℝ)^2 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨h 0 + 1, by linarith [hn 0], ?_⟩
    intro B hB t
    simp only [Finset.sum_empty]
    have hb : (1:ℝ) ≤ B := by exact_mod_cast hB
    nlinarith [mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ (B:ℝ)^2 by nlinarith) (hn 0)]
  | @insert i s hi ih =>
    obtain ⟨C,hC,hs⟩ := ih
    obtain ⟨D,hD,hd⟩ := height_multiples h hp (v i)
    refine ⟨2 * (D+C) + |c|, by linarith [abs_nonneg c], ?_⟩
    intro B hB t
    have hb : (1:ℝ) ≤ B := by exact_mod_cast hB
    have ht : ((t i).val : ℝ) + 1 ≤ B := by exact_mod_cast (t i).isLt
    have hpow : (((t i).val:ℝ)+1)^2 ≤ (B:ℝ)^2 := by gcongr
    have hbnd := (hd (t i).val).trans (mul_le_mul_of_nonneg_left hpow hD)
    rw [Finset.sum_insert hi]
    have add := hp ((t i).val • v i) (∑ j ∈ s, (t j).val • v j)
    have off := hn ((t i).val • v i - ∑ j ∈ s, (t j).val • v j)
    have e := hs B hB t
    have hc := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ (B:ℝ)^2 by nlinarith) (abs_nonneg c)
    linarith [le_abs_self c]

end Height

open EllipticCurveRank.WeierstrassCurve
open Finset

/-- Denominator support at unbounded scales. K is allowed to depend on C. -/
def H1 : Prop :=
  let a := ranksunbounded30.a₄
  let b := ranksunbounded30.a₆
  ∀ C : ℝ, 0 < C → ∃ K : ℕ, ∀ L : ℕ, ∃ B : ℕ, L ≤ B ∧
    ∀ S : Finset ℚ, (∀ x ∈ S, Height.logHeight₁ x ≤ C * (B : ℝ)^2 ∧
      IsSquare (x^2 + 4 * (x^3 + a*x + b))) →
      (S.image Rat.den).card ≤ K * B^30

/-- Uniform sublinear multiplicity in each reduced denominator. -/
def H2 : Prop :=
  let a := ranksunbounded30.a₄
  let b := ranksunbounded30.a₆
  ∀ C : ℝ, 0 < C → ∀ k : ℕ, ∃ L : ℕ, ∀ B : ℕ, L ≤ B →
    ∀ (d : ℕ) (S : Finset ℚ), (∀ x ∈ S, x.den = d ∧
      Height.logHeight₁ x ≤ C * (B : ℝ)^2 ∧
      IsSquare (x^2 + 4 * (x^3 + a*x + b))) → k * S.card ≤ B

/-- For a positive coefficient box, projection to x loses no points.
The image satisfies a square condition involving only rational numbers. -/
theorem positive_box (v : Fin 31 → ranksunbounded30.Point) (hv : LinearIndependent ℤ v) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 0 < B →
      ∃ S : Finset ℚ, S.card = B^31 ∧ ∀ x ∈ S,
        Height.logHeight₁ x ≤ C * (B : ℝ)^2 ∧
        IsSquare (x^2 + 4 * (x^3 + ranksunbounded30.a₄*x + ranksunbounded30.a₆)) := by
  classical
  obtain ⟨c,hc⟩ := WeierstrassCurve.Affine.approx_parallelogram_law ranksunbounded30
  let h (P : ranksunbounded30.Point) := Height.logHeight P.xRep
  have par (P Q : ranksunbounded30.Point) :
      h (P+Q) + h (P-Q) ≤ 2 * (h P + h Q) + c := by
    have e := (abs_le.mp (hc P Q)).2
    dsimp [h]
    linarith
  obtain ⟨C, hC, box⟩ := height_box h par v (fun P => Height.logHeight_nonneg P.xRep) univ
  refine ⟨4 * C, by positivity, fun B hB => ?_⟩
  let coeff (t : Fin 31 → Fin B) (i : Fin 31) := (t i).val + 1
  let f (t : Fin 31 → Fin B) := ∑ i, coeff t i • v i
  let X (t : Fin 31 → Fin B) := (f t).xRep 0
  have independent := Fintype.linearIndependent_iffₛ.mp hv
  have notOpposite (t u : Fin 31 → Fin B) : f t ≠ -f u := by
    intro eq
    have hz : ∑ i, (coeff t i : ℤ) • v i = ∑ i, -(coeff u i : ℤ) • v i := by
      simpa [f, neg_smul, Finset.sum_neg_distrib] using eq
    have bad := independent _ _ hz 0
    unfold coeff at bad
    omega
  have nonzero (t : Fin 31 → Fin B) : f t ≠ 0 := by
    intro ht
    exact notOpposite t t (by rw [ht, neg_zero])
  have repr (t : Fin 31 → Fin B) : (f t).xRep = ![X t, 1] := by
    have hn := nonzero t
    unfold X
    generalize f t = P at hn ⊢
    cases P with
    | zero => exact (hn rfl).elim
    | some x y he => rfl
  have inj : Function.Injective X := by
    intro t u he
    have hr : (f t).xRep = (f u).xRep := by rw [repr t, repr u, he]
    rcases WeierstrassCurve.Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep hr with eq | eq
    · have hz : ∑ i, (coeff t i : ℤ) • v i = ∑ i, (coeff u i : ℤ) • v i := by
        simpa [f] using eq
      funext i
      apply Fin.ext
      have same := independent _ _ hz i
      unfold coeff at same
      omega
    · exact (notOpposite t u eq).elim
  refine ⟨univ.image X, by simp [card_image_of_injective _ inj], ?_⟩
  intro x hx
  obtain ⟨t, _, rfl⟩ := mem_image.mp hx
  constructor
  · let u (i : Fin 31) : Fin (B+1) := ⟨coeff t i, Nat.succ_lt_succ (t i).isLt⟩
    have small : h (f t) ≤ C * ((B+1 : ℕ) : ℝ)^2 := box (B+1) (Nat.succ_pos _) u
    rw [Height.logHeight₁_eq_logHeight, ← repr]
    apply small.trans
    have hb : (1 : ℝ) ≤ B := by exact_mod_cast hB
    push_cast
    calc
      _ ≤ C * (2*(B:ℝ))^2 := by gcongr; linarith
      _ = _ := by ring
  · have hn := nonzero t
    unfold X
    generalize f t = P at hn ⊢
    cases P with
    | zero => exact (hn rfl).elim
    | some x y he =>
      change IsSquare (x^2 + 4 * (x^3 + ranksunbounded30.a₄*x + ranksunbounded30.a₆))
      have eq := (ranksunbounded30.equation_iff x y).mp he.1
      change y^2 + 1*x*y + 0*y = x^3 + 0*x^2 + ranksunbounded30.a₄*x + ranksunbounded30.a₆ at eq
      refine ⟨2*y+x, ?_⟩
      linear_combination -4 * eq

theorem main : H1 → H2 → OMA.R_EllipticCurveRank_WeierstrassCurve_rank_ranksunbounded30_R1.H2 := by
  classical
  intro support fibers
  unfold OMA.R_EllipticCurveRank_WeierstrassCurve_rank_ranksunbounded30_R1.H2
  by_contra! hlarge
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank
    (show 31 ≤ Module.finrank ℤ ranksunbounded30.Point from hlarge)
  obtain ⟨C,hC,box⟩ := positive_box v hv
  obtain ⟨K,hs⟩ := support C hC
  obtain ⟨L,hf⟩ := fibers C hC (K+1)
  obtain ⟨B, hB, count⟩ := hs (max L 1)
  have hpos : 0 < B := le_trans (le_max_right L 1) hB
  obtain ⟨S,hsize,hS⟩ := box B hpos
  let D := S.image Rat.den
  have total : ∑ d ∈ D, (S.filter fun x => x.den = d).card = S.card := by
    rw [sum_card_fiberwise_eq_card_filter S D Rat.den,
        filter_eq_self.mpr (fun x hx => mem_image_of_mem Rat.den hx)]
  have small (d : ℕ) : (K+1) * (S.filter fun x => x.den = d).card ≤ B := by
    apply hf B (le_trans (le_max_left L 1) hB) d
    intro x hx
    obtain ⟨hm, he⟩ := mem_filter.mp hx
    exact ⟨he, hS x hm⟩
  have tooFew : (K+1)*B^31 ≤ K*B^31 := by
    calc
      (K+1)*B^31 = ∑ d ∈ D, (K+1) * (S.filter fun x => x.den = d).card := by
        rw [← Finset.mul_sum, total, hsize]
      _ ≤ ∑ _d ∈ D, B := sum_le_sum fun d _ => small d
      _ = D.card * B := by simp
      _ ≤ K * B^30 * B := Nat.mul_le_mul_right B (count S hS)
      _ = K * B^31 := by rw [mul_assoc, ← pow_succ]
  exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self K) (pow_pos hpos 31)).not_ge tooFew

end OMA.R_EllipticCurveRank_WeierstrassCurve_rank_ranksunbounded30_R1_H2_R1
