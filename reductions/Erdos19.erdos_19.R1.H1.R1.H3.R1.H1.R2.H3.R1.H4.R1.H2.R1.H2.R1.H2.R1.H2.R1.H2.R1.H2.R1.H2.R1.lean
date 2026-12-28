import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1` (`6 ≤ D_b`, `q_CL ≤ n - 1` Wave 9):
Splits `Erdos19.erdos_19.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2` on Exact-`cLU` High-Slack Peeling of `G2` + Bidirectional ERT Degree-Choosability + Alon-Tarsi:
- `H1` (proved in `.H1`): Exact-`cLU` Peeling + Bidirectional ERT Degree-Choosability + Alon-Tarsi holds.
- `H2`: Remaining `6 ≤ D_b`, `q_CL ≤ n - 1` core where Exact-`cLU` Peeling + Bidirectional ERT Degree-Choosability + Alon-Tarsi fails. -/

open Finset
open scoped Classical

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- H1: `6 ≤ D_b` regime closed by Exact-`cLU` Peeling + Bidirectional ERT Degree-Choosability + Alon-Tarsi. -/
def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
  24 ≤ n →
  (∃ b ∈ L,
    let U := univ \ b; let LU := (L.erase b).filter fun e => 2 ≤ (e ∩ U).card
    let G2 := (L.erase b) \ LU
    ∃ (g : Fin n) (c : _ → Fin n) (P Q A : Finset _), let mt x y := (x ∩ y).Nonempty; let fc {α} (T : Finset α) p := (T.filter p).card; (∀ a ∈ LU, mt a b → c a ≠ g) ∧ (∀ a ∈ LU, ∀ d ∈ LU, a ≠ d → mt a d → c a ≠ c d) ∧ P ⊆ G2 ∧ Q ⊆ P ∧ A ⊆ Q ×ˢ Q ∧ (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → mt x y → (x, y) ∈ A ∨ (y, x) ∈ A) ∧ (let F := A.powerset.filter fun H => ∀ v ∈ Q, fc H (·.1 = v) = fc H (·.2 = v); fc F (Even ·.card) ≠ fc F (Odd ·.card)) ∧ (let C e := ((LU.filter (mt e)).image c).erase g; let R := P \ Q; let cn T := ∀ X ⊆ T, X.Nonempty → (T \ X).Nonempty → ∃ x ∈ X, ∃ y ∈ T \ X, mt x y; let ch := ∃ u ∈ R, ∃ v ∈ R, ∃ w ∈ R, mt u v ∧ mt v w ∧ Disjoint u w ∧ cn ((R.erase u).erase w) ∧ cn (R.erase v); let dl := ∃ x ∈ R, ∃ y ∈ R, mt x y ∧ (C y \ C x).Nonempty ∧ cn (R.erase x); let aO T := ∀ e ∈ Q, fc A (·.1 = e) + fc T (mt e) + (C e).card < n - 1; let eO T := ∀ e ∈ R, fc (R.erase e) (mt e) + fc T (mt e) + (C e).card ≤ n - 1; (∀ S ⊆ G2 \ P, S.Nonempty → ∃ e ∈ S, fc ((P ∪ S).erase e) (mt e) + (C e).card < n - 1) ∧ ((aO ∅ ∧ eO Q ∧ (R = ∅ ∨ ch)) ∨ (eO ∅ ∧ (R = ∅ ∨ ch ∨ dl) ∧ aO R)))) →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

/-- H2: `6 ≤ D_b` residual failing Exact-`cLU` Peeling + Bidirectional ERT Degree-Choosability + Alon-Tarsi. -/
def H2 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
 24 ≤ n → (∀ a ∈ L, 2 ≤ a.card) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
 (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
 (∃ S ⊆ L, n+1 ≤ S.card ∧ (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧ ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
 (¬ ∃ b ∈ L, n ≤ b.card+6) →
 (∃ b ∈ L, ∃ Db, let U := univ \ b; let u := U.card; let LU := (L.erase b).filter fun e => 2 ≤ (e ∩ U).card
 let d v := (LU.filter fun e => v ∈ e).card; let G2 := (L.erase b) \ LU
 let D0 := U.filter fun y => (LU.filter fun e => y ∈ e ∧ (e ∩ b).Nonempty).card = 0
 let q := (3*u-5+3*min (Db-1) ((u-2)/2))/2+1
 n ≤ 2*b.card ∧ 12 ≤ u ∧ 6 ≤ Db ∧ D0.card+2*Db ≤ u ∧ q ≤ n-1 ∧
 (∀ x ∈ b, d x ≤ Db) ∧ (∃ x ∈ b, d x = Db) ∧ b.card+1 < q ∧ (∀ a ∈ LU, (a ∩ U).card+3 ≤ u) ∧ b.card+1 ≤ LU.card ∧
 ¬ (∃ (g : Fin n) (c : _ → Fin n) (P Q A : Finset _), let mt x y := (x ∩ y).Nonempty; let fc {α} (T : Finset α) p := (T.filter p).card; (∀ a ∈ LU, mt a b → c a ≠ g) ∧ (∀ a ∈ LU, ∀ d ∈ LU, a ≠ d → mt a d → c a ≠ c d) ∧ P ⊆ G2 ∧ Q ⊆ P ∧ A ⊆ Q ×ˢ Q ∧ (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → mt x y → (x, y) ∈ A ∨ (y, x) ∈ A) ∧ (let F := A.powerset.filter fun H => ∀ v ∈ Q, fc H (·.1 = v) = fc H (·.2 = v); fc F (Even ·.card) ≠ fc F (Odd ·.card)) ∧ (let C e := ((LU.filter (mt e)).image c).erase g; let R := P \ Q; let cn T := ∀ X ⊆ T, X.Nonempty → (T \ X).Nonempty → ∃ x ∈ X, ∃ y ∈ T \ X, mt x y; let ch := ∃ u ∈ R, ∃ v ∈ R, ∃ w ∈ R, mt u v ∧ mt v w ∧ Disjoint u w ∧ cn ((R.erase u).erase w) ∧ cn (R.erase v); let dl := ∃ x ∈ R, ∃ y ∈ R, mt x y ∧ (C y \ C x).Nonempty ∧ cn (R.erase x); let aO T := ∀ e ∈ Q, fc A (·.1 = e) + fc T (mt e) + (C e).card < n - 1; let eO T := ∀ e ∈ R, fc (R.erase e) (mt e) + fc T (mt e) + (C e).card ≤ n - 1; (∀ S ⊆ G2 \ P, S.Nonempty → ∃ e ∈ S, fc ((P ∪ S).erase e) (mt e) + (C e).card < n - 1) ∧ ((aO ∅ ∧ eO Q ∧ (R = ∅ ∨ ch)) ∨ (eO ∅ ∧ (R = ∅ ∨ ch ∨ dl) ∧ aO R))))) →
 ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n L hn hsize hlin hcov hcore hnobig hbex
  rcases hbex with ⟨b, hbL, Db, hn2b, hu, hDb, hD0, hqle, hdle, hdeq, hbbig, hspan, hLUge, _⟩
  let U := univ \ b; let LU := (L.erase b).filter fun e => 2 ≤ (e ∩ U).card
  let G2 := (L.erase b) \ LU
  by_cases hcond : ∃ (g : Fin n) (c : _ → Fin n) (P Q A : Finset _), let mt x y := (x ∩ y).Nonempty; let fc {α} (T : Finset α) p := (T.filter p).card; (∀ a ∈ LU, mt a b → c a ≠ g) ∧ (∀ a ∈ LU, ∀ d ∈ LU, a ≠ d → mt a d → c a ≠ c d) ∧ P ⊆ G2 ∧ Q ⊆ P ∧ A ⊆ Q ×ˢ Q ∧ (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → mt x y → (x, y) ∈ A ∨ (y, x) ∈ A) ∧ (let F := A.powerset.filter fun H => ∀ v ∈ Q, fc H (·.1 = v) = fc H (·.2 = v); fc F (Even ·.card) ≠ fc F (Odd ·.card)) ∧ (let C e := ((LU.filter (mt e)).image c).erase g; let R := P \ Q; let cn T := ∀ X ⊆ T, X.Nonempty → (T \ X).Nonempty → ∃ x ∈ X, ∃ y ∈ T \ X, mt x y; let ch := ∃ u ∈ R, ∃ v ∈ R, ∃ w ∈ R, mt u v ∧ mt v w ∧ Disjoint u w ∧ cn ((R.erase u).erase w) ∧ cn (R.erase v); let dl := ∃ x ∈ R, ∃ y ∈ R, mt x y ∧ (C y \ C x).Nonempty ∧ cn (R.erase x); let aO T := ∀ e ∈ Q, fc A (·.1 = e) + fc T (mt e) + (C e).card < n - 1; let eO T := ∀ e ∈ R, fc (R.erase e) (mt e) + fc T (mt e) + (C e).card ≤ n - 1; (∀ S ⊆ G2 \ P, S.Nonempty → ∃ e ∈ S, fc ((P ∪ S).erase e) (mt e) + (C e).card < n - 1) ∧ ((aO ∅ ∧ eO Q ∧ (R = ∅ ∨ ch)) ∨ (eO ∅ ∧ (R = ∅ ∨ ch ∨ dl) ∧ aO R)))
  · exact h1 n L hn ⟨b, hbL, hcond⟩
  · exact h2 n L hn hsize hlin hcov hcore hnobig
      ⟨b, hbL, Db, hn2b, hu, hDb, hD0, hqle, hdle, hdeq, hbbig, hspan, hLUge, hcond⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
