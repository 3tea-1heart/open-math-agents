import OMAReductions.R_wp_hodge_conjecture_R3_H2_R2
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-!
# Primitive detection for rational Hodge cycles

-- Credit: @William7743
-- Step: wp-hodge-conjecture.R3.H2.R2.H2
-- Statement by @Hennyrick. Parent reduction by @ogawa-tdu, PR 312536.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wp-hodge-conjecture.R3.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wp-hodge-conjecture.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/328227
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/399705

This is a conditional reduction. H1 is the outstanding geometric step.
Take a primitive Hodge input in the upper half of homology. The
functional is rational, kills boundaries and ignores every single
ambient cap of a higher Hodge cycle. If it sees the input, it is enough
to find one cycle on some small support on which its value is nonzero.
The two values need not agree. No small support for the input itself,
nor a boundary correction, is requested.

Write l = k + m with m positive and d = 2*k + m + 1. Primitivity
means that cutting m times gives a boundary. At d = 4 and l = 2 this
is one cut. The ambient cocycle is required to be nonzero on at least
one cycle in X. We use its explicit ordered front-face cap throughout.
No comparison to a named generator or external Hodge structure is
a premise.

H2 lifts below the middle, before any supports have been specified.
H3 descends Hodge cycles by one cap. H4 propagates annihilation of
small supports by precomposition with that cap, including continuous
cycles on singular supports. H2--H4 are separate inputs here. They
involve no assertion of algebraicity of the input Hodge cycles.

For l below the middle, lift the cycle and compose the functional with
the same power of the cap. For l at or above the middle, first cut m
times. Lift back by m+1 cuts and subtract the first cap of that lift.
This gives a primitive remainder without changing the reading: induction
one degree higher kills every reading on caps. The argument works
also for k = 0, and stops at the top, handled directly below.
-/
open OMA.S_wp_hodge_conjecture
open scoped BigOperators
namespace OMA.R_wp_hodge_conjecture_R3_H2_R2_H2_R2

def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  let E := HSpace n
  let Z := fun α : Chain 2 E →ₗ[ℚ] ℚ =>
    ∀ b, ChainIn {x | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x} b → α (boundary 2 b) = 0
  let cap := fun (j : ℕ) (β : Chain 2 E →ₗ[ℚ] ℚ) =>
    Finsupp.linearCombination ℚ (fun s : Simplex (2*j+2) E =>
      let f : C(BarySimplex 2, BarySimplex (2*j+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin 3 => (⟨i.val, by omega⟩ : Fin (2*j+3))),
          _root_.stdSimplex.continuous_map _⟩
      let g : C(BarySimplex (2*j), BarySimplex (2*j+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin (2*j+1) => (⟨2+i.val, by omega⟩ : Fin (2*j+3))),
          _root_.stdSimplex.continuous_map _⟩
      β (Finsupp.single (s.comp f) 1) • Finsupp.single (s.comp g) (1 : ℚ))
  let I := fun (l : ℕ) (c : Chain (2*l) E) => ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c ∧
    ∀ η, OffDiagonalTest X d l η → period η c = 0
  let cut := fun (k : ℕ) (α : Chain 2 E →ₗ[ℚ] ℚ) =>
    Nat.rec (motive := fun i => Chain (2*(k+i)) E →ₗ[ℚ] Chain (2*k) E)
      LinearMap.id (fun i h => h.comp (cap (k+i) α))
  ∀ k m : ℕ, 0 < m → d = 2*k+(m+1) →
  ∀ α : Chain 2 E →ₗ[ℚ] ℚ, Z α → (∃ z : Chain 2 E, ChainIn X z ∧ IsSmoothChain z ∧ IsCycle z ∧ α z ≠ 0) →
  ∀ a, I (k+m) a → (∃ b, ChainIn X b ∧ boundary (2*k) b = cut k α m a) →
  ∀ B : Chain (2*(k+m)) E →ₗ[ℚ] ℚ,
    (∀ e, ChainIn X e → B (boundary (2*(k+m)) e) = 0) →
    (∀ β, Z β → ∀ u, I ((k+m)+1) u → B (cap (k+m) β u) = 0) →
    B a ≠ 0 → ∃ Y, Y ⊆ X ∧ SmallSupport n (k+m) Y ∧
      ∃ y : Chain (2*(k+m)) E, ChainIn Y y ∧ IsCycle y ∧ B y ≠ 0

def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  let E := HSpace n
  let Z := fun α : Chain 2 E →ₗ[ℚ] ℚ =>
    ∀ b, ChainIn {x | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x} b → α (boundary 2 b) = 0
  let cap := fun (j : ℕ) (β : Chain 2 E →ₗ[ℚ] ℚ) =>
    Finsupp.linearCombination ℚ (fun s : Simplex (2*j+2) E =>
      let f : C(BarySimplex 2, BarySimplex (2*j+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin 3 => (⟨i.val, by omega⟩ : Fin (2*j+3))),
          _root_.stdSimplex.continuous_map _⟩
      let g : C(BarySimplex (2*j), BarySimplex (2*j+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin (2*j+1) => (⟨2+i.val, by omega⟩ : Fin (2*j+3))),
          _root_.stdSimplex.continuous_map _⟩
      β (Finsupp.single (s.comp f) 1) • Finsupp.single (s.comp g) (1 : ℚ))
  let I := fun (l : ℕ) (c : Chain (2*l) E) => ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c ∧
    ∀ η, OffDiagonalTest X d l η → period η c = 0
  let cut := fun (k : ℕ) (α : Chain 2 E →ₗ[ℚ] ℚ) =>
    Nat.rec (motive := fun i => Chain (2*(k+i)) E →ₗ[ℚ] Chain (2*k) E)
      LinearMap.id (fun i h => h.comp (cap (k+i) α))
  ∀ k t : ℕ, 0 < t → d = 2*k+t →
  ∃ α : Chain 2 E →ₗ[ℚ] ℚ, Z α ∧ (∃ z : Chain 2 E, ChainIn X z ∧ IsSmoothChain z ∧ IsCycle z ∧ α z ≠ 0) ∧
    ∀ c, I k c → ∃ a, I (k+t) a ∧ ∃ b, ChainIn X b ∧ boundary (2*k) b = c - cut k α t a

def H3 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  let E := HSpace n
  let Z := fun α : Chain 2 E →ₗ[ℚ] ℚ =>
    ∀ b, ChainIn {x | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x} b → α (boundary 2 b) = 0
  let cap := fun (j : ℕ) (β : Chain 2 E →ₗ[ℚ] ℚ) =>
    Finsupp.linearCombination ℚ (fun s : Simplex (2*j+2) E =>
      let f : C(BarySimplex 2, BarySimplex (2*j+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin 3 => (⟨i.val, by omega⟩ : Fin (2*j+3))),
          _root_.stdSimplex.continuous_map _⟩
      let g : C(BarySimplex (2*j), BarySimplex (2*j+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin (2*j+1) => (⟨2+i.val, by omega⟩ : Fin (2*j+3))),
          _root_.stdSimplex.continuous_map _⟩
      β (Finsupp.single (s.comp f) 1) • Finsupp.single (s.comp g) (1 : ℚ))
  let I := fun (l : ℕ) (c : Chain (2*l) E) => ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c ∧
    ∀ η, OffDiagonalTest X d l η → period η c = 0
  ∀ l : ℕ, ∀ α, Z α → ∀ a, I (l+1) a →
    I l (cap l α a) ∧ ∀ c, I l c → I l (c - cap l α a)

def H4 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  let E := HSpace n
  let Z := fun α : Chain 2 E →ₗ[ℚ] ℚ =>
    ∀ b, ChainIn {x | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x} b → α (boundary 2 b) = 0
  let cap := fun (j : ℕ) (β : Chain 2 E →ₗ[ℚ] ℚ) =>
    Finsupp.linearCombination ℚ (fun s : Simplex (2*j+2) E =>
      let f : C(BarySimplex 2, BarySimplex (2*j+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin 3 => (⟨i.val, by omega⟩ : Fin (2*j+3))),
          _root_.stdSimplex.continuous_map _⟩
      let g : C(BarySimplex (2*j), BarySimplex (2*j+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin (2*j+1) => (⟨2+i.val, by omega⟩ : Fin (2*j+3))),
          _root_.stdSimplex.continuous_map _⟩
      β (Finsupp.single (s.comp f) 1) • Finsupp.single (s.comp g) (1 : ℚ))
  let AN := fun (l : ℕ) (B : Chain (2*l) E →ₗ[ℚ] ℚ) =>
    (∀ b, ChainIn X b → B (boundary (2*l) b) = 0) ∧
    ∀ Y, Y ⊆ X → SmallSupport n l Y →
      ∀ a, ChainIn Y a → IsCycle a → B a = 0
  ∀ l : ℕ, ∀ α, Z α → ∀ B, AN l B → AN (l+1) (B.comp (cap l α))

-- Top degree. Adapted from @AnilAlapati, wp-hodge-conjecture.R1.
section Top
open MeasureTheory
lemma sum_mul_star_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    (∑ j : Fin (n + 1), z j * star (z j)) ≠ 0 := by
  have hex : ∃ i : Fin (n + 1), z i ≠ 0 := by
    by_contra h; push Not at h; exact hz (funext h)
  obtain ⟨i, hi⟩ := hex
  have hre : (∑ j : Fin (n + 1), z j * star (z j)).re = ∑ j : Fin (n + 1), Complex.normSq (z j) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hpos : 0 < ∑ j : Fin (n + 1), Complex.normSq (z j) :=
    Finset.sum_pos' (fun j _ => Complex.normSq_nonneg (z j))
      ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩
  intro h0
  rw [h0, Complex.zero_re] at hre
  linarith

lemma projPt_eq_iff {n : ℕ} {z w : Fin (n + 1) → ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    projPt z = projPt w ↔ ∃ α : ℂ, α ≠ 0 ∧ ∀ i, z i = α * w i := by
  constructor
  · intro h
    have hex : ∃ j₀ : Fin (n + 1), w j₀ ≠ 0 := by
      by_contra h0; push Not at h0; exact hw (funext h0)
    obtain ⟨j₀, hwj⟩ := hex
    have hNz : (∑ j, z j * star (z j)) ≠ 0 := sum_mul_star_ne_zero hz
    have hNw : (∑ j, w j * star (w j)) ≠ 0 := sum_mul_star_ne_zero hw
    have hdiag : z j₀ * star (z j₀) / (∑ j, z j * star (z j)) =
        w j₀ * star (w j₀) / (∑ j, w j * star (w j)) := congr_fun h (j₀, j₀)
    have hzj : z j₀ ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_div] at hdiag
      exact (div_ne_zero (mul_ne_zero hwj (star_ne_zero.mpr hwj)) hNw) hdiag.symm
    have hsz : star (z j₀) ≠ 0 := star_ne_zero.mpr hzj
    have hsw : star (w j₀) ≠ 0 := star_ne_zero.mpr hwj
    refine ⟨(star (w j₀) * ∑ j, z j * star (z j)) / (star (z j₀) * ∑ j, w j * star (w j)),
      div_ne_zero (mul_ne_zero hsw hNz) (mul_ne_zero hsz hNw), fun i => ?_⟩
    have hij : z i * star (z j₀) / (∑ j, z j * star (z j)) =
        w i * star (w j₀) / (∑ j, w j * star (w j)) := congr_fun h (i, j₀)
    field_simp [hNz, hNw, hsz] at hij ⊢
    linear_combination hij
  · rintro ⟨α, hα, hzw⟩
    ext ⟨i, j⟩
    simp only [projPt]
    have hαs : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
    have hnum : z i * star (z j) = (α * star α) * (w i * star (w j)) := by
      rw [hzw i, hzw j, star_mul]; ring
    have hden : (∑ k, z k * star (z k)) = (α * star α) * ∑ k, w k * star (w k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hzw k, star_mul]; ring
    rw [hnum, hden, mul_div_mul_left _ _ hαs]


lemma measure_chart_sweep_zero {n d r : ℕ} (hdr : d + 1 + r ≤ n)
    (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n + 1) → ℂ))
    (hg : DifferentiableOn ℂ g U) (v : Fin r → (Fin (n + 1) → ℂ)) :
    volume {w : Fin (n + 1) → ℂ | ∃ u ∈ U, ∃ (lam : ℂ) (c : Fin r → ℂ),
      w = lam • g u + ∑ j : Fin r, c j • v j} = 0 := by
  let V := Fin (n + 1) → ℂ
  let projU : V → HChartSpace d := fun y i => y ⟨i.val, by omega⟩
  let Ψ : V → V := fun y =>
    y ⟨d, by omega⟩ • g (projU y) + ∑ j : Fin r, y ⟨d + 1 + j.val, by omega⟩ • v j
  let S : Set V := {y : V | projU y ∈ U ∧ y ⟨n, Nat.lt_succ_self n⟩ = 0}
  have hsub : {w : V | ∃ u ∈ U, ∃ (lam : ℂ) (c : Fin r → ℂ),
      w = lam • g u + ∑ j : Fin r, c j • v j} ⊆ Ψ '' S := by
    rintro w ⟨u, hu, lam, c, rfl⟩
    let y : V := fun k =>
      if h1 : k.val < d then u ⟨k.val, h1⟩
      else if h2 : k.val = d then lam
      else if h3 : k.val < d + 1 + r then c ⟨k.val - (d + 1), by omega⟩
      else 0
    have hyu : projU y = u := by
      ext i; simp only [projU, y, i.isLt, ↓reduceDIte]
    refine ⟨y, ⟨by rwa [hyu], ?_⟩, ?_⟩
    · have h1 : ¬ n < d := by omega
      have h2 : n ≠ d := by omega
      have h3 : ¬ n < d + 1 + r := by omega
      simp [y, h1, h2, h3]
    · have hyd : y ⟨d, by omega⟩ = lam := by simp only [y, lt_irrefl, ↓reduceDIte]
      have hyc : ∀ j : Fin r, y ⟨d + 1 + j.val, by omega⟩ = c j := fun j => by
        have h1 : ¬ d + 1 + j.val < d := by omega
        have h2 : d + 1 + j.val ≠ d := by omega
        have h3 : d + 1 + j.val < d + 1 + r := by omega
        simp only [y, h1, h2, h3, ↓reduceDIte]; congr 1; ext; simp
      simp only [Ψ, hyu, hyd]
      exact congrArg _ (Finset.sum_congr rfl fun j _ => by rw [hyc j])
  have hS0 : (volume : Measure V) S = 0 := by
    let K : Submodule ℝ V :=
      LinearMap.ker (LinearMap.proj (R := ℝ) (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)))
    have hK_ne : K ≠ ⊤ := by
      intro htop
      have hmem : Pi.single (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) (1 : ℂ) ∈ K := by
        rw [htop]; trivial
      simp [K] at hmem
    exact measure_mono_null (fun _ hy => hy.2) (Measure.addHaar_submodule volume K hK_ne)
  have hprojU_diff : Differentiable ℝ projU := differentiable_pi.mpr fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℂ)
      ⟨i.val, by omega⟩).differentiable
  have hdiff : DifferentiableOn ℝ Ψ S := by
    have hcomp : DifferentiableOn ℝ (fun y => g (projU y)) S :=
      (hg.restrictScalars ℝ).comp hprojU_diff.differentiableOn (fun _ hy => hy.1)
    have hlam : DifferentiableOn ℝ (fun y : V => y ⟨d, by omega⟩) S :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℂ)
        ⟨d, by omega⟩).differentiable.differentiableOn
    have hterm2 : DifferentiableOn ℝ
        (fun y : V => ∑ j : Fin r, y ⟨d + 1 + j.val, by omega⟩ • v j) S :=
      DifferentiableOn.fun_sum fun j _ =>
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℂ)
          ⟨d + 1 + j.val, by omega⟩).differentiable.differentiableOn).smul
          (differentiableOn_const (v j))
    exact (hlam.smul hcomp).add hterm2
  exact measure_mono_null hsub
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hdiff hS0)

lemma exists_disjoint_subspace {n d : ℕ} (X : Set (HSpace n)) (hX : SmoothProj n d X)
    (hdn : d < n) :
    ∀ r : ℕ, r ≤ n - d →
      ∃ v : Fin r → (Fin (n + 1) → ℂ), LinearIndependent ℂ v ∧
        ∀ z : Fin (n + 1) → ℂ, z ≠ 0 → projPt z ∈ X →
          z ∉ Submodule.span ℂ (Set.range v) := by
  classical
  have hcov : ∀ x : X, ∃ (U : Set (HChartSpace d)) (V : Set (HSpace n))
      (g : HChartSpace d → (Fin (n + 1) → ℂ)),
      HolLiftInto X U g ∧ IsOpen V ∧ (x : HSpace n) ∈ V ∧
      (fun u => projPt (g u)) '' U = X ∩ V := by
    intro ⟨x, hx⟩
    obtain ⟨U, V, g, _, hHol, hVopen, hxV, himg, _⟩ := hX.2.2 x hx
    exact ⟨U, V, g, hHol, hVopen, hxV, himg⟩
  choose U Vopen g hHol hVopen hxV himg using hcov
  obtain ⟨t, ht_count, ht_eq⟩ := TopologicalSpace.isOpen_iUnion_countable Vopen hVopen
  have hX_cover : ∀ y ∈ X, ∃ x ∈ t, ∃ u ∈ U x, projPt (g x u) = y := by
    intro y hy
    have hyU : y ∈ ⋃ x : X, Vopen x := Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxV ⟨y, hy⟩⟩
    rw [← ht_eq] at hyU
    rcases Set.mem_iUnion₂.mp hyU with ⟨x, hxt, hyVx⟩
    have hyXV : y ∈ X ∩ Vopen x := ⟨hy, hyVx⟩
    rw [← himg x] at hyXV
    rcases hyXV with ⟨u, hu, hgu⟩
    exact ⟨x, hxt, u, hu, hgu⟩
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨Fin.elim0, linearIndependent_empty_type, fun z hz _ hmem => ?_⟩
    rw [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at hmem
    exact hz hmem
  | succ r ih =>
    intro hr
    obtain ⟨v, hv_li, hv_disj⟩ := ih (by omega)
    let W : Submodule ℂ (Fin (n + 1) → ℂ) := Submodule.span ℂ (Set.range v)
    have hW_ne_top : W.restrictScalars ℝ ≠ ⊤ := by
      intro htop
      have hWtop : W = ⊤ := by
        ext z; simp only [Submodule.mem_top, iff_true]
        have : z ∈ W.restrictScalars ℝ := by rw [htop]; trivial
        exact this
      have hdim1 : Module.finrank ℂ W = r := by rw [finrank_span_eq_card hv_li, Fintype.card_fin]
      have hdim2 : Module.finrank ℂ W = n + 1 := by rw [hWtop, finrank_top, Module.finrank_fin_fun]
      omega
    have hW0 : (volume : Measure (Fin (n + 1) → ℂ)) (W : Set (Fin (n + 1) → ℂ)) = 0 :=
      Measure.addHaar_submodule volume (W.restrictScalars ℝ) hW_ne_top
    let Sweep : X → Set (Fin (n + 1) → ℂ) := fun x =>
      {w | ∃ u ∈ U x, ∃ (lam : ℂ) (c : Fin r → ℂ), w = lam • g x u + ∑ j : Fin r, c j • v j}
    let Bad : Set (Fin (n + 1) → ℂ) := (W : Set (Fin (n + 1) → ℂ)) ∪ ⋃ x ∈ t, Sweep x
    have hBad0 : (volume : Measure (Fin (n + 1) → ℂ)) Bad = 0 :=
      measure_union_null hW0 ((measure_biUnion_null_iff ht_count).mpr fun x _ =>
        measure_chart_sweep_zero (by omega) (U x) (g x) (hHol x).2.1 v)
    have hex : ∃ v_new : Fin (n + 1) → ℂ, v_new ∉ Bad := by
      by_contra h; push Not at h
      have huniv : Bad = Set.univ := Set.eq_univ_iff_forall.mpr h
      rw [huniv] at hBad0
      exact Measure.measure_univ_ne_zero.mpr (NeZero.ne volume) hBad0
    obtain ⟨v_new, hv_new_not_bad⟩ := hex
    refine ⟨Fin.cons v_new v,
      linearIndependent_finCons.mpr ⟨hv_li, fun h => hv_new_not_bad (Or.inl h)⟩, ?_⟩
    intro z hz hzX hmem
    rw [Fin.range_cons, Submodule.mem_span_insert] at hmem
    rcases hmem with ⟨a, w, hw, rfl⟩
    have ha : a ≠ 0 := by
      intro ha0; rw [ha0, zero_smul, zero_add] at hz hzX; exact hv_disj w hz hzX hw
    rw [Submodule.mem_span_range_iff_exists_fun] at hw
    rcases hw with ⟨c, rfl⟩
    obtain ⟨x, hxt, u, hu, hgu⟩ := hX_cover _ hzX
    obtain ⟨α, _, hα⟩ := (projPt_eq_iff hz ((hHol x).2.2 u hu).1).mp hgu.symm
    have hz_eq : a • v_new + ∑ i : Fin r, c i • v i = α • g x u := funext hα
    have hv_new_eq : v_new = (a⁻¹ * α) • g x u + ∑ j : Fin r, (-(a⁻¹ * c j)) • v j := by
      have h1 : a • v_new = α • g x u - ∑ j : Fin r, c j • v j := eq_sub_of_add_eq hz_eq
      calc
        v_new = a⁻¹ • (a • v_new) := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
        _ = a⁻¹ • (α • g x u - ∑ j : Fin r, c j • v j) := by rw [h1]
        _ = (a⁻¹ * α) • g x u + ∑ j : Fin r, (-(a⁻¹ * c j)) • v j := by
          rw [smul_sub, smul_smul, Finset.smul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
          congr 1; refine Finset.sum_congr rfl fun j _ => ?_; rw [smul_smul, neg_smul]
    exact hv_new_not_bad
      (Or.inr (Set.mem_iUnion₂.mpr ⟨x, hxt, u, hu, a⁻¹ * α, fun j => -(a⁻¹ * c j), hv_new_eq⟩))

lemma smoothProj_smallSupport (n d : ℕ) (X : Set (HSpace n)) (hX : SmoothProj n d X) :
    SmallSupport n d X := by
  refine ⟨hX.1, ?_⟩
  by_cases hdn : d < n
  · obtain ⟨v, hv_li, hv_disj⟩ := exists_disjoint_subspace X hX hdn (n - d) le_rfl
    let V := Fin (n + 1) → ℂ
    let W : Submodule ℂ V := Submodule.span ℂ (Set.range v)
    have hQ_finrank : Module.finrank ℂ (V ⧸ W) = Module.finrank ℂ (Fin (d + 1) → ℂ) := by
      have hW : Module.finrank ℂ W = n - d := by rw [finrank_span_eq_card hv_li, Fintype.card_fin]
      have hadd := Submodule.finrank_quotient_add_finrank W
      rw [hW, Module.finrank_fin_fun] at hadd
      rw [Module.finrank_fin_fun]; omega
    let e : (V ⧸ W) ≃ₗ[ℂ] (Fin (d + 1) → ℂ) := LinearEquiv.ofFinrankEq _ _ hQ_finrank
    let q : V →ₗ[ℂ] (Fin (d + 1) → ℂ) := e.toLinearMap.comp W.mkQ
    let L : Fin (d + 1) → Fin (n + 1) → ℂ := fun j i => q (Pi.single i 1) j
    refine ⟨L, fun z hz hzX => ?_⟩
    have hqz : q z ≠ 0 := fun h0 =>
      hv_disj z hz hzX ((Submodule.Quotient.mk_eq_zero W).mp (e.injective (by simpa [q] using h0)))
    have hex : ∃ j : Fin (d + 1), q z j ≠ 0 := by
      by_contra h; push Not at h; exact hqz (funext h)
    obtain ⟨j, hj⟩ := hex
    refine ⟨j, ?_⟩
    have hsum : (∑ i : Fin (n + 1), L j i * z i) = q z j := by
      have hdecomp : z = ∑ i : Fin (n + 1), z i • Pi.single i (1 : ℂ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hdecomp]
      rw [map_sum]
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, L]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rwa [hsum]
  · let L : Fin (d + 1) → Fin (n + 1) → ℂ := fun j i => if (j : ℕ) = (i : ℕ) then 1 else 0
    refine ⟨L, fun z hz _ => ?_⟩
    have hex : ∃ i₀ : Fin (n + 1), z i₀ ≠ 0 := by
      by_contra h; push Not at h; exact hz (funext h)
    obtain ⟨i₀, hi₀⟩ := hex
    refine ⟨⟨i₀.val, by omega⟩, ?_⟩
    have hsum : (∑ i : Fin (n + 1), L ⟨i₀.val, by omega⟩ i * z i) = z i₀ := by
      rw [Finset.sum_eq_single i₀]
      · simp [L]
      · intro i _ hne
        have hval : (i₀ : ℕ) ≠ (i : ℕ) := fun h => hne (Fin.ext h.symm)
        simp [L, hval]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rwa [hsum]
end Top

-- The chain identity is also used in PR 384771.
/-- The simplex cocycle identity implies the boundary identity on chains in X. -/
lemma kill_boundary {p : ℕ} {E : Type} [TopologicalSpace E] {X : Set E}
    {φ : Simplex p E → ℚ}
    (cl : ∀ s : Simplex (p+1) E, (∀ t, s t ∈ X) →
      (∑ i : Fin (p+2), (-1 : ℚ) ^ i.val * φ (simplexFace s i)) = 0) :
    ∀ b, ChainIn X b → Finsupp.linearCombination ℚ φ (boundary p b) = 0 := by
  intro b hb
  rw [boundary, Finsupp.linearCombination_apply ℚ b, Finsupp.sum, map_sum]
  apply Finset.sum_eq_zero
  intro s hs
  rw [map_smul, map_sum]
  simp only [Finsupp.linearCombination_single, smul_eq_mul, cl s (hb s (Finsupp.mem_support_iff.mp hs)),
    mul_zero]

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_hodge_conjecture_R3_H2_R2.H2 := by
  intro geom lift descend transfer n d X hX
  let E := HSpace n
  let Z := fun α : Chain 2 E →ₗ[ℚ] ℚ =>
    ∀ b, ChainIn {x | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x} b → α (boundary 2 b) = 0
  let cap := fun (j : ℕ) (β : Chain 2 E →ₗ[ℚ] ℚ) =>
    Finsupp.linearCombination ℚ (fun s : Simplex (2*j+2) E =>
      let f : C(BarySimplex 2, BarySimplex (2*j+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin 3 => (⟨i.val, by omega⟩ : Fin (2*j+3))),
          _root_.stdSimplex.continuous_map _⟩
      let g : C(BarySimplex (2*j), BarySimplex (2*j+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin (2*j+1) => (⟨2+i.val, by omega⟩ : Fin (2*j+3))),
          _root_.stdSimplex.continuous_map _⟩
      β (Finsupp.single (s.comp f) 1) • Finsupp.single (s.comp g) (1 : ℚ))
  let I := fun (l : ℕ) (c : Chain (2*l) E) => ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c ∧
    ∀ η, OffDiagonalTest X d l η → period η c = 0
  let cut := fun (k : ℕ) (α : Chain 2 E →ₗ[ℚ] ℚ) =>
    Nat.rec (motive := fun i => Chain (2*(k+i)) E →ₗ[ℚ] Chain (2*k) E)
      LinearMap.id (fun i h => h.comp (cap (k+i) α))
  let AN := fun (l : ℕ) (B : Chain (2*l) E →ₗ[ℚ] ℚ) =>
    (∀ b, ChainIn X b → B (boundary (2*l) b) = 0) ∧
    ∀ Y, Y ⊆ X → SmallSupport n l Y →
      ∀ a, ChainIn Y a → IsCycle a → B a = 0
  have cut_input (k : ℕ) (α : Chain 2 E →ₗ[ℚ] ℚ) (ha : Z α) (m : ℕ) :
      ∀ a, I (k+m) a → I k (cut k α m a) := by
    induction m with
    | zero => exact fun _ h => h
    | succ m ih =>
      intro a h
      exact ih _ (descend n d X hX (k+m) α ha a h).1
  have cut_ann (k : ℕ) (α : Chain 2 E →ₗ[ℚ] ℚ) (ha : Z α)
      (B : Chain (2*k) E →ₗ[ℚ] ℚ) (hb : AN k B) (m : ℕ) :
      AN (k+m) (B.comp (cut k α m)) := by
    induction m with
    | zero => exact hb
    | succ m ih => exact transfer n d X hX (k+m) α ha _ ih
  have all : ∀ r l : ℕ, l+r = d → ∀ B, AN l B → ∀ a, I l a → B a = 0 := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro l e B hb a ha
      by_cases eq : l = d
      · subst l
        exact hb.2 X Set.Subset.rfl (smoothProj_smallSupport n d X hX) a ha.1 ha.2.2.1
      by_cases low : 2*l < d
      · let t := d-2*l
        obtain ⟨α,hα,_,L⟩ := lift n d X hX l t (by omega) (by omega)
        obtain ⟨v,hv,b,ib,eb⟩ := L a ha
        have h := hb.1 b ib
        change boundary (2*l) b = a - cut l α t v at eb
        rw [eb,map_sub,sub_eq_zero] at h
        exact h.trans (ih (d-(l+t)) (by omega) (l+t) (by omega) _
          (cut_ann l α hα B hb t) v hv)
      obtain ⟨k,m,hm,hd,el⟩ : ∃ k m : ℕ, 0 < m ∧ d = 2*k+(m+1) ∧ l = k+m :=
        ⟨d-l-1,2*l-d+1,by omega,by omega,by omega⟩
      subst l
      have ig : ∀ β, Z β → ∀ u, I ((k+m)+1) u → B (cap (k+m) β u) = 0 := by
        intro β hβ u hu
        exact ih (r-1) (by omega) (k+m+1) (by omega) _
          (transfer n d X hX (k+m) β hβ B hb) u hu
      obtain ⟨α,hα,ne,L⟩ := lift n d X hX k (m+1) (by omega) hd
      obtain ⟨u,hu,b,ib,eb⟩ := L _ (cut_input k α hα m a ha)
      have res := (descend n d X hX (k+m) α hα u hu).2 a ha
      have bd : boundary (2*k) b = cut k α m (a-cap (k+m) α u) := by
        rw [map_sub]
        exact eb
      by_contra hn
      have hn' : B (a-cap (k+m) α u) ≠ 0 := by
        rw [map_sub,ig α hα u hu,sub_zero]
        exact hn
      obtain ⟨Y,sub,sm,y,iy,zy,ny⟩ :=
        geom n d X hX k m hm hd α hα ne _ res ⟨b,ib,bd⟩ B hb.1 ig hn'
      exact ny (hb.2 Y sub sm y iy zy)
  intro k hk φ dz ann c ic sc zc nz
  by_contra missing
  have test : ∀ η, OffDiagonalTest X d k η → period η c = 0 := by
    intro η h
    exact not_not.mp (fun hn => missing ⟨η,h,hn⟩)
  exact nz (all (d-k) k (by omega) _ ⟨kill_boundary dz,ann⟩ c ⟨ic,sc,zc,test⟩)

end OMA.R_wp_hodge_conjecture_R3_H2_R2_H2_R2

