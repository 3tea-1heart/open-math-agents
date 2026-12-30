import OMAReductions.R_wp_whitehead_conjecture_R1

namespace OMA.R_wp_whitehead_conjecture_R1_H2_R1

open Topology RelCWComplex

/-- Second homotopy group vanishing (`π_2 = 0`) for connected proper positive-dimensional
subcomplexes of `2`-dimensional aspherical CW complexes with at least two `2`-cells. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
    Nontrivial (cell C 2) →
    (skeleton C 2 : Set X) = C → (∀ n ≥ 2, ∀ x : C, Subsingleton (π_ n C x)) →
    ∀ E : Subcomplex C, (E : Set X) ≠ C → ¬ ((E : Set X) ⊆ (skeleton C 0 : Set X)) →
      IsConnected (E : Set X) →
      ∀ x : (E : Set X), Subsingleton (π_ 2 (E : Set X) x)

/-- Higher homotopy group vanishing (`n ≥ 3`) for connected `2`-dimensional CW subcomplexes whose
second homotopy groups already vanish. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
    Nontrivial (cell C 2) →
    (skeleton C 2 : Set X) = C → (∀ n ≥ 2, ∀ x : C, Subsingleton (π_ n C x)) →
    ∀ E : Subcomplex C, (E : Set X) ≠ C → ¬ ((E : Set X) ⊆ (skeleton C 0 : Set X)) →
      IsConnected (E : Set X) →
      (∀ x : (E : Set X), Subsingleton (π_ 2 (E : Set X) x)) →
      ∀ n ≥ 3, ∀ x : (E : Set X), Subsingleton (π_ n (E : Set X) x)

theorem main : H1 → H2 → OMA.R_wp_whitehead_conjecture_R1.H2 := by
  intro hPi2 hHigh X _ _ C _ hnt hskel2 hasph E hEC hskel0 hconn n hn2 x
  by_cases hn : n = 2
  · subst hn
    exact hPi2 X C hnt hskel2 hasph E hEC hskel0 hconn x
  · exact hHigh X C hnt hskel2 hasph E hEC hskel0 hconn
      (hPi2 X C hnt hskel2 hasph E hEC hskel0 hconn) n (by omega) x

end OMA.R_wp_whitehead_conjecture_R1_H2_R1
