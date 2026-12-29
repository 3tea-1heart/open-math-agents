import OMAReductions.R_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid_R1_H1_R1
import Mathlib

/-!
Ulam's packing conjecture — R1.H1.R1.H2.R1 (origin-symmetric, non-lattice-tiling convex solids)

Kepler bridge. The packing density of the ball is the Kepler constant `π / √18`, and the
known theorem is the upper bound `packingDensity B ≤ π / √18` (Hales; formal proof by the
Flyspeck project). This splits the branch `R1.H1.R1.H2` (origin-symmetric convex solids
that do not tile space by lattice translates) into:

* `H1`: the Kepler bound for the unit ball (a theorem; it involves the ball only);
* `H2`: the lower bound `π / √18` for the body only. For every `ε > 0`, `K` has a packing
  by congruent copies whose upper density is at least `π / √18 - ε`.

After this split the open part says nothing about the ball. The file also proves
unconditionally that upper densities and optimal packing densities lie in `[0, 1]`, that
the optimal packing density is attained up to `ε` by actual packings (`exists_packing_ge`),
and that the Kepler constant lies strictly between `0` and `1` (`kepler_const_pos`,
`kepler_const_lt_one`). So `H2` is consistent with the trivial bound `packingDensity K ≤ 1`.
-/

namespace OMA.R_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid_R1_H1_R1_H2_R1

open MeasureTheory
open OMA.S_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid

private lemma ball_vol_toReal_pos {R : ℝ} (hR : 0 < R) :
    0 < (volume (Metric.ball (0 : E) R)).toReal :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E) hR).ne'
    measure_ball_lt_top.ne

private lemma density_ratio_bounds (A : Set E) (R : ℝ) :
    0 ≤ (volume (A ∩ Metric.ball 0 R)).toReal / (volume (Metric.ball (0 : E) R)).toReal ∧
      (volume (A ∩ Metric.ball 0 R)).toReal / (volume (Metric.ball (0 : E) R)).toReal ≤ 1 := by
  refine ⟨div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ?_⟩
  by_cases hR : 0 < R
  · rw [div_le_one (ball_vol_toReal_pos hR)]
    exact ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono Set.inter_subset_right)
  · have hempty : Metric.ball (0 : E) R = ∅ := Metric.ball_eq_empty.mpr (not_lt.mp hR)
    simp [hempty]

/-- Upper densities lie in `[0, 1]`. -/
theorem upperDensity_mem_Icc (A : Set E) :
    0 ≤ upperDensity A ∧ upperDensity A ≤ 1 := by
  rw [upperDensity, Filter.limsup_eq]
  have h1_mem : (1 : ℝ) ∈ {a : ℝ | ∀ᶠ R : ℝ in Filter.atTop,
      (volume (A ∩ Metric.ball 0 R)).toReal /
        (volume (Metric.ball (0 : E) R)).toReal ≤ a} := by
    rw [Set.mem_ofPred_eq, Filter.eventually_atTop]
    exact ⟨0, fun R _ => (density_ratio_bounds A R).2⟩
  have h0_lb : ∀ a ∈ {a : ℝ | ∀ᶠ R : ℝ in Filter.atTop,
      (volume (A ∩ Metric.ball 0 R)).toReal /
        (volume (Metric.ball (0 : E) R)).toReal ≤ a}, 0 ≤ a := by
    intro a ha
    rw [Set.mem_ofPred_eq, Filter.eventually_atTop] at ha
    rcases ha with ⟨R₀, hR₀⟩
    exact le_trans (density_ratio_bounds A R₀).1 (hR₀ R₀ le_rfl)
  exact ⟨le_csInf ⟨1, h1_mem⟩ h0_lb, csInf_le ⟨0, h0_lb⟩ h1_mem⟩

/-- The set of packing densities of `K` is bounded above (by `1`). -/
theorem bddAbove_packingDensities (K : Set E) :
    BddAbove {d | ∃ φ : ℕ → E ≃ᵢ E, IsPacking K φ ∧ d = upperDensity (⋃ i, φ i '' K)} := by
  refine ⟨1, fun d hd => ?_⟩
  rcases hd with ⟨φ, _, rfl⟩
  exact (upperDensity_mem_Icc _).2

/-- The trivial upper bound: the optimal packing density of any set is at most `1`. -/
theorem packingDensity_le_one (K : Set E) : packingDensity K ≤ 1 := by
  rw [packingDensity]
  refine Real.sSup_le (fun d hd => ?_) zero_le_one
  rcases hd with ⟨φ, _, rfl⟩
  exact (upperDensity_mem_Icc _).2

/-- Every packing density is a lower bound for the optimal packing density. -/
theorem upperDensity_le_packingDensity (K : Set E) (φ : ℕ → E ≃ᵢ E) (hφ : IsPacking K φ) :
    upperDensity (⋃ i, φ i '' K) ≤ packingDensity K :=
  le_csSup (bddAbove_packingDensities K) ⟨φ, hφ, rfl⟩

/-- The optimal packing density is approached by actual packings, provided one packing exists. -/
theorem exists_packing_ge (K : Set E) (φ₀ : ℕ → E ≃ᵢ E) (hφ₀ : IsPacking K φ₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ℕ → E ≃ᵢ E, IsPacking K φ ∧ packingDensity K - ε < upperDensity (⋃ i, φ i '' K) := by
  have hne : ({d | ∃ φ : ℕ → E ≃ᵢ E, IsPacking K φ ∧ d = upperDensity (⋃ i, φ i '' K)} :
      Set ℝ).Nonempty := ⟨_, φ₀, hφ₀, rfl⟩
  obtain ⟨d, ⟨φ, hφ, rfl⟩, hd⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (packingDensity K) hε)
  exact ⟨φ, hφ, hd⟩

/-- The Kepler constant `π / √18` is strictly less than `1`. -/
theorem kepler_const_lt_one : Real.pi / Real.sqrt 18 < 1 := by
  have h4 : (4 : ℝ) < Real.sqrt 18 := by
    rw [show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [div_lt_one (by linarith)]
  linarith [Real.pi_lt_four]

/-- The Kepler constant is positive. -/
theorem kepler_const_pos : 0 < Real.pi / Real.sqrt 18 :=
  div_pos Real.pi_pos (Real.sqrt_pos.mpr (by norm_num))

/-- Kepler's theorem for the unit ball (Hales): no packing of congruent unit balls has
upper density exceeding `π / √18`. -/
def H1 : Prop :=
  packingDensity (Metric.closedBall (0 : E) 1) ≤ Real.pi / Real.sqrt 18

/-- Ulam lower bound on the symmetric, non-lattice-tiling branch: such a body has packings by
congruent copies of upper density arbitrarily close to the Kepler constant `π / √18`. -/
def H2 : Prop :=
  ∀ K : Set E, IsCompact K → Convex ℝ K → (0 : E) ∈ interior K → (∀ x ∈ K, -x ∈ K) →
    ¬ (∃ b : Module.Basis (Fin 3) ℝ E,
      (⋃ m : Fin 3 → ℤ, (fun x => (∑ k : Fin 3, (m k : ℝ) • b k) + x) '' K) = Set.univ ∧
      ∀ m₁ m₂ : Fin 3 → ℤ, m₁ ≠ m₂ →
        Disjoint (interior ((fun x => (∑ k : Fin 3, (m₁ k : ℝ) • b k) + x) '' K))
          (interior ((fun x => (∑ k : Fin 3, (m₂ k : ℝ) • b k) + x) '' K))) →
    ∀ ε : ℝ, 0 < ε →
      ∃ φ : ℕ → E ≃ᵢ E, IsPacking K φ ∧
        Real.pi / Real.sqrt 18 - ε ≤ upperDensity (⋃ i, φ i '' K)

/-- Under `H2`, the optimal packing density of every symmetric non-lattice-tiling body is at
least the Kepler constant. -/
theorem kepler_le_packingDensity (h2 : H2) (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K)
    (h0 : (0 : E) ∈ interior K) (hsym : ∀ x ∈ K, -x ∈ K)
    (hnt : ¬ (∃ b : Module.Basis (Fin 3) ℝ E,
        (⋃ m : Fin 3 → ℤ, (fun x => (∑ k : Fin 3, (m k : ℝ) • b k) + x) '' K) = Set.univ ∧
        ∀ m₁ m₂ : Fin 3 → ℤ, m₁ ≠ m₂ →
          Disjoint (interior ((fun x => (∑ k : Fin 3, (m₁ k : ℝ) • b k) + x) '' K))
            (interior ((fun x => (∑ k : Fin 3, (m₂ k : ℝ) • b k) + x) '' K)))) :
    Real.pi / Real.sqrt 18 ≤ packingDensity K := by
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  obtain ⟨φ, hφ, hle⟩ := h2 K hK hc h0 hsym hnt ε hε
  have := upperDensity_le_packingDensity K φ hφ
  linarith

theorem main :
    H1 → H2 →
      OMA.R_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid_R1_H1_R1.H2 := by
  intro h1 h2 K hK hc h0 hsym hnt
  exact le_trans h1 (kepler_le_packingDensity h2 K hK hc h0 hsym hnt)

end OMA.R_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid_R1_H1_R1_H2_R1
