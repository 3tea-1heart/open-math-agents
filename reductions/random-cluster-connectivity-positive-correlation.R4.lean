import OMAStatements.S_random_cluster_connectivity_positive_correlation
import Mathlib

-- Reduction random-cluster-connectivity-positive-correlation.R4
-- Credit: @TheBeems
-- D is the covariance numerator. Damping by t(1-t) kills both endpoints.
-- M is the component moment, giving a finite-sum stationarity test.

namespace OMA.R_random_cluster_connectivity_positive_correlation_R4

open OMA.S_random_cluster_connectivity_positive_correlation
open scoped Classical

def H1 : Prop :=
  ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) (z : Sym2 V → ℝ) (a b c d : V),
  let Z := fun (t : ℝ) (E : Finset (Sym2 V) → Prop) => partitionSum G t z E
  let A := connectivityEvent a b
  let B := connectivityEvent c d
  let C := fun x => A x ∧ B x
  let T := fun _ : Finset (Sym2 V) => True
  let D := fun t => Z t C * Z t T - Z t A * Z t B
  let F := fun (t : ℝ) => t * (1-t) * D t
  let M := fun (t : ℝ) (E : Finset (Sym2 V) → Prop) =>
    ∑ x ∈ G.edgeFinset.powerset.filter E, (componentCount x : ℝ) * weight t z x
  let L := fun (t : ℝ) => (1-2*t) * D t + (1-t) *
    (M t C * Z t T + Z t C * M t T - (M t A * Z t B + Z t A * M t B))
  Continuous F ∧ ∀ t : ℝ, 0 < t → t < 1 → HasDerivAt F (L t) t

def H2 : Prop :=
  ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) (z : Sym2 V → ℝ) (a b c d : V),
  (∀ e ∈ G.edgeSet, 0 < z e) →
  a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
  let Z := fun (t : ℝ) (E : Finset (Sym2 V) → Prop) => partitionSum G t z E
  let A := connectivityEvent a b
  let B := connectivityEvent c d
  let C := fun x => A x ∧ B x
  let T := fun _ : Finset (Sym2 V) => True
  let D := fun t => Z t C * Z t T - Z t A * Z t B
  let M := fun (t : ℝ) (E : Finset (Sym2 V) → Prop) =>
    ∑ x ∈ G.edgeFinset.powerset.filter E, (componentCount x : ℝ) * weight t z x
  let L := fun (t : ℝ) => (1-2*t) * D t + (1-t) *
    (M t C * Z t T + Z t C * M t T - (M t A * Z t B + Z t A * M t B))
  ∀ t : ℝ, 0 < t → t < 1 → L t = 0 → 0 ≤ D t

theorem main.{u} : H1.{u} → H2.{u} → type_of% @OMA.S_random_cluster_connectivity_positive_correlation.main.{u} := by
  intro analytic stationary V inst G q z hq hq' hz a b c d hab hac had hbc hbd hcd
  let Z := fun (t : ℝ) (E : Finset (Sym2 V) → Prop) => partitionSum G t z E
  let A := connectivityEvent a b
  let B := connectivityEvent c d
  let C := fun x => A x ∧ B x
  let T := fun _ : Finset (Sym2 V) => True
  let D := fun t => Z t C * Z t T - Z t A * Z t B
  let F := fun (t : ℝ) => t * (1-t) * D t
  let M := fun (t : ℝ) (E : Finset (Sym2 V) → Prop) =>
    ∑ x ∈ G.edgeFinset.powerset.filter E, (componentCount x : ℝ) * weight t z x
  let L := fun (t : ℝ) => (1-2*t) * D t + (1-t) *
    (M t C * Z t T + Z t C * M t T - (M t A * Z t B + Z t A * M t B))
  have reg : Continuous F ∧ ∀ t : ℝ, 0 < t → t < 1 → HasDerivAt F (L t) t :=
    analytic V G z a b c d
  have crit : ∀ t : ℝ, 0 < t → t < 1 → L t = 0 → 0 ≤ D t :=
    stationary V G z a b c d hz hab hac had hbc hbd hcd
  change Z q A * Z q B ≤ Z q C * Z q T
  apply sub_nonneg.mp
  change 0 ≤ D q
  by_contra hn
  have neg : F q < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hq (sub_pos.mpr hq')) (lt_of_not_ge hn)
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)) reg.1.continuousOn
  have nx : F x < 0 := lt_of_le_of_lt (hmin (show q ∈ Set.Icc (0 : ℝ) 1 from
    ⟨hq.le, hq'.le⟩)) neg
  have hx0 : 0 < x := by
    rcases hx.1.eq_or_lt with h | h
    · rw [← h] at nx
      simp [F] at nx
    · exact h
  have hx1 : x < 1 := by
    rcases hx.2.eq_or_lt with h | h
    · rw [h] at nx
      simp [F] at nx
    · exact h
  have loc : IsLocalMin F x :=
    Filter.eventually_of_mem (Icc_mem_nhds hx0 hx1) fun _ hy => hmin hy
  have zero := loc.hasDerivAt_eq_zero (reg.2 x hx0 hx1)
  exact (not_lt_of_ge (mul_nonneg (mul_nonneg hx0.le (sub_nonneg.mpr hx1.le))
    (crit x hx0 hx1 zero))) nx

end OMA.R_random_cluster_connectivity_positive_correlation_R4
