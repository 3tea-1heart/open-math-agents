import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H1.R2.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1` (`D_b = 5` Wave 9):
Splits `Erdos19.erdos_19.R1.H1.R1.H3.R1.H1.R2.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2` on Exact-`cLU` High-Slack Peeling of `G2 = (L \ {b}) \ LU` +
Bidirectional Erdős-Rubin-Taylor Degree-Choosability (`2`-Connected Cherry + Exact-List Different-List Non-Cut Edge at zero slack)
+ Alon-Tarsi Polynomial List-Coloring (`EE(A) ≠ EO(A)`) on `G0 ⊆ G2`:
- `H1` (proved in `.H1`): `LU(b)` admits a proper `n`-coloring `cLU` avoiding `γb` on `b`-incident blocks,
  `G2 \ G0` peels greedily with exact `cLU`-palettes, and `G0` is colored by Bidirectional ERT Degree-Choosability + Alon-Tarsi.
- `H2`: Remaining `D_b = 5` core where Exact-`cLU` Peeling + Bidirectional ERT Degree-Choosability + Alon-Tarsi fails. -/

open Finset
open scoped Classical

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- H1: `D_b = 5` regime closed by Exact-`cLU` Peeling + Bidirectional ERT Degree-Choosability + Alon-Tarsi. -/
def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
  20 ≤ n →
  (∃ b ∈ L,
    let U := univ \ b; let LU := (L.erase b).filter fun e => 2 ≤ (e ∩ U).card
    let G2 := (L.erase b) \ LU
    ∃ (g : Fin n) (c : _ → Fin n) (P Q A : Finset _), let mt x y := (x ∩ y).Nonempty; let fc {α} (T : Finset α) p := (T.filter p).card; (∀ a ∈ LU, mt a b → c a ≠ g) ∧ (∀ a ∈ LU, ∀ d ∈ LU, a ≠ d → mt a d → c a ≠ c d) ∧ P ⊆ G2 ∧ Q ⊆ P ∧ A ⊆ Q ×ˢ Q ∧ (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → mt x y → (x, y) ∈ A ∨ (y, x) ∈ A) ∧ (let F := A.powerset.filter fun H => ∀ v ∈ Q, fc H (·.1 = v) = fc H (·.2 = v); fc F (Even ·.card) ≠ fc F (Odd ·.card)) ∧ (let C e := ((LU.filter (mt e)).image c).erase g; let R := P \ Q; let cn T := ∀ X ⊆ T, X.Nonempty → (T \ X).Nonempty → ∃ x ∈ X, ∃ y ∈ T \ X, mt x y; let ch := ∃ u ∈ R, ∃ v ∈ R, ∃ w ∈ R, mt u v ∧ mt v w ∧ Disjoint u w ∧ cn ((R.erase u).erase w) ∧ cn (R.erase v); let dl := ∃ x ∈ R, ∃ y ∈ R, mt x y ∧ (C y \ C x).Nonempty ∧ cn (R.erase x); let aO T := ∀ e ∈ Q, fc A (·.1 = e) + fc T (mt e) + (C e).card < n - 1; let eO T := ∀ e ∈ R, fc (R.erase e) (mt e) + fc T (mt e) + (C e).card ≤ n - 1; (∀ S ⊆ G2 \ P, S.Nonempty → ∃ e ∈ S, fc ((P ∪ S).erase e) (mt e) + (C e).card < n - 1) ∧ ((aO ∅ ∧ eO Q ∧ (R = ∅ ∨ ch)) ∨ (eO ∅ ∧ (R = ∅ ∨ ch ∨ dl) ∧ aO R)))) →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

/-- H2: `D_b = 5` residual failing Exact-`cLU` Peeling + Bidirectional ERT Degree-Choosability + Alon-Tarsi. -/
def H2 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
  20 ≤ n → (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ S ⊆ L, n + 1 ≤ S.card ∧ (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
    ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
  (¬ ∃ b ∈ L, n ≤ b.card + 6) →
  (∃ b ∈ L,
    let U := univ \ b; let LU := (L.erase b).filter fun e => 2 ≤ (e ∩ U).card
    let d v := (LU.filter fun e => v ∈ e).card; let G2 := (L.erase b) \ LU
    let D0 := U.filter fun y => (LU.filter fun e => y ∈ e ∧ (e ∩ b).Nonempty).card = 0
    n ≤ 2 * b.card ∧ 10 ≤ U.card ∧ D0.card + 10 ≤ U.card ∧
    (∀ x ∈ b, d x ≤ 5) ∧ (∃ x ∈ b, d x = 5) ∧ b.card + 1 < (3 * U.card + 9) / 2 ∧
    (∀ a ∈ LU, (a ∩ U).card + 3 ≤ U.card) ∧ b.card + 1 ≤ LU.card ∧
    ¬ (∃ (g : Fin n) (c : _ → Fin n) (P Q A : Finset _), let mt x y := (x ∩ y).Nonempty; let fc {α} (T : Finset α) p := (T.filter p).card; (∀ a ∈ LU, mt a b → c a ≠ g) ∧ (∀ a ∈ LU, ∀ d ∈ LU, a ≠ d → mt a d → c a ≠ c d) ∧ P ⊆ G2 ∧ Q ⊆ P ∧ A ⊆ Q ×ˢ Q ∧ (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → mt x y → (x, y) ∈ A ∨ (y, x) ∈ A) ∧ (let F := A.powerset.filter fun H => ∀ v ∈ Q, fc H (·.1 = v) = fc H (·.2 = v); fc F (Even ·.card) ≠ fc F (Odd ·.card)) ∧ (let C e := ((LU.filter (mt e)).image c).erase g; let R := P \ Q; let cn T := ∀ X ⊆ T, X.Nonempty → (T \ X).Nonempty → ∃ x ∈ X, ∃ y ∈ T \ X, mt x y; let ch := ∃ u ∈ R, ∃ v ∈ R, ∃ w ∈ R, mt u v ∧ mt v w ∧ Disjoint u w ∧ cn ((R.erase u).erase w) ∧ cn (R.erase v); let dl := ∃ x ∈ R, ∃ y ∈ R, mt x y ∧ (C y \ C x).Nonempty ∧ cn (R.erase x); let aO T := ∀ e ∈ Q, fc A (·.1 = e) + fc T (mt e) + (C e).card < n - 1; let eO T := ∀ e ∈ R, fc (R.erase e) (mt e) + fc T (mt e) + (C e).card ≤ n - 1; (∀ S ⊆ G2 \ P, S.Nonempty → ∃ e ∈ S, fc ((P ∪ S).erase e) (mt e) + (C e).card < n - 1) ∧ ((aO ∅ ∧ eO Q ∧ (R = ∅ ∨ ch)) ∨ (eO ∅ ∧ (R = ∅ ∨ ch ∨ dl) ∧ aO R))))) →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n L hn hsize hlin hcov hcore hnobig hbex
  rcases hbex with ⟨b, hbL, hn2b, hu, hD0, hdle, hdeq, hbbig, hspan, hLUge, _⟩
  let U := univ \ b; let LU := (L.erase b).filter fun e => 2 ≤ (e ∩ U).card
  let G2 := (L.erase b) \ LU
  by_cases hcond : ∃ (g : Fin n) (c : _ → Fin n) (P Q A : Finset _), let mt x y := (x ∩ y).Nonempty; let fc {α} (T : Finset α) p := (T.filter p).card; (∀ a ∈ LU, mt a b → c a ≠ g) ∧ (∀ a ∈ LU, ∀ d ∈ LU, a ≠ d → mt a d → c a ≠ c d) ∧ P ⊆ G2 ∧ Q ⊆ P ∧ A ⊆ Q ×ˢ Q ∧ (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → mt x y → (x, y) ∈ A ∨ (y, x) ∈ A) ∧ (let F := A.powerset.filter fun H => ∀ v ∈ Q, fc H (·.1 = v) = fc H (·.2 = v); fc F (Even ·.card) ≠ fc F (Odd ·.card)) ∧ (let C e := ((LU.filter (mt e)).image c).erase g; let R := P \ Q; let cn T := ∀ X ⊆ T, X.Nonempty → (T \ X).Nonempty → ∃ x ∈ X, ∃ y ∈ T \ X, mt x y; let ch := ∃ u ∈ R, ∃ v ∈ R, ∃ w ∈ R, mt u v ∧ mt v w ∧ Disjoint u w ∧ cn ((R.erase u).erase w) ∧ cn (R.erase v); let dl := ∃ x ∈ R, ∃ y ∈ R, mt x y ∧ (C y \ C x).Nonempty ∧ cn (R.erase x); let aO T := ∀ e ∈ Q, fc A (·.1 = e) + fc T (mt e) + (C e).card < n - 1; let eO T := ∀ e ∈ R, fc (R.erase e) (mt e) + fc T (mt e) + (C e).card ≤ n - 1; (∀ S ⊆ G2 \ P, S.Nonempty → ∃ e ∈ S, fc ((P ∪ S).erase e) (mt e) + (C e).card < n - 1) ∧ ((aO ∅ ∧ eO Q ∧ (R = ∅ ∨ ch)) ∨ (eO ∅ ∧ (R = ∅ ∨ ch ∨ dl) ∧ aO R)))
  · exact h1 n L hn ⟨b, hbL, hcond⟩
  · exact h2 n L hn hsize hlin hcov hcore hnobig
      ⟨b, hbL, hn2b, hu, hD0, hdle, hdeq, hbbig, hspan, hLUge, hcond⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
