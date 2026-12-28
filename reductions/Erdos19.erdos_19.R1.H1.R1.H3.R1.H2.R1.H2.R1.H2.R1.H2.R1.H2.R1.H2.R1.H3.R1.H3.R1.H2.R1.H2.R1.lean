import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1

/-! Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1` (A1H2.H3.H3 Wave 9):
Splits `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2` on Exact-`c3` Palette Peeling + Bidirectional Erdős-Rubin-Taylor
Degree-Choosability (`2`-Connected Cherry + Exact-List Different-List Non-Cut Edge at zero slack)
+ Alon-Tarsi Polynomial List-Coloring (`EE(A) ≠ EO(A)`) on `E*`:
- `H1` (proved in `.H1`): Exact-`c3` Palette Peeling + Bidirectional ERT Degree-Choosability + Alon-Tarsi holds.
- `H2`: Remaining `n`-colorable `S3*` + `E*` core failing Exact-`c3` Peeling + Bidirectional ERT + Alon-Tarsi. -/

open Finset
open scoped Classical

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1

/-- H1: Closed by Exact-`c3` Palette Peeling + Bidirectional ERT Degree-Choosability + Alon-Tarsi. -/
def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
  14 ≤ n → (∀ a ∈ L, 2 ≤ a.card) →
  (let L3 := L.filter fun a => 3 ≤ a.card; let L2 := L.filter fun a => a.card = 2
  ∃ (c : _ → Fin n) (P Q A : Finset _), let mt x y := (x ∩ y).Nonempty; let fc {α} (T : Finset α) p := (T.filter p).card; (∀ a ∈ L3, ∀ d ∈ L3, a ≠ d → mt a d → c a ≠ c d) ∧ P ⊆ L2 ∧ Q ⊆ P ∧ A ⊆ Q ×ˢ Q ∧ (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → mt x y → (x, y) ∈ A ∨ (y, x) ∈ A) ∧ (let F := A.powerset.filter fun H => ∀ v ∈ Q, fc H (·.1 = v) = fc H (·.2 = v); fc F (Even ·.card) ≠ fc F (Odd ·.card)) ∧ (let C e := (L3.filter (mt e)).image c; let R := P \ Q; let cn T := ∀ X ⊆ T, X.Nonempty → (T \ X).Nonempty → ∃ x ∈ X, ∃ y ∈ T \ X, mt x y; let ch := ∃ u ∈ R, ∃ v ∈ R, ∃ w ∈ R, mt u v ∧ mt v w ∧ Disjoint u w ∧ cn ((R.erase u).erase w) ∧ cn (R.erase v); let dl := ∃ x ∈ R, ∃ y ∈ R, mt x y ∧ (C y \ C x).Nonempty ∧ cn (R.erase x); let aO T := ∀ e ∈ Q, fc A (·.1 = e) + fc T (mt e) + (C e).card < n; let eO T := ∀ e ∈ R, fc (R.erase e) (mt e) + fc T (mt e) + (C e).card ≤ n; (∀ S ⊆ L2 \ P, S.Nonempty → ∃ e ∈ S, fc ((P ∪ S).erase e) (mt e) + (C e).card < n) ∧ ((aO ∅ ∧ eO Q ∧ (R = ∅ ∨ ch)) ∨ (eO ∅ ∧ (R = ∅ ∨ ch ∨ dl) ∧ aO R)))) →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

/-- H2: Residual `n`-colorable `S3*` core failing Exact-`c3` Peeling + Bidirectional ERT + Alon-Tarsi. -/
def H2 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
  14 ≤ n → (∀ a ∈ L, 2 ≤ a.card) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  let L3 := L.filter fun a => 3 ≤ a.card; let L2 := L.filter fun a => a.card = 2
  let dg (S : Finset (Finset (Fin n))) v := (S.filter fun a => v ∈ a).card
  let nbS (S : Finset (Finset (Fin n))) a := ((S.erase a).filter fun b => (a ∩ b).Nonempty).card
  (∃ S ⊆ L, n + 1 ≤ S.card ∧ (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧ ∀ a ∈ S, n ≤ nbS S a) →
  (∀ b ∈ L, 2 * b.card < n) →
  (∃ S3 ⊆ L3, (∃ cS : Finset (Fin n) → Fin n, ∀ a ∈ S3, ∀ b ∈ S3, a ≠ b → (a ∩ b).Nonempty → cS a ≠ cS b) ∧
    (∀ S ⊆ L3 \ S3, S.Nonempty → ∃ a ∈ S, nbS (S3 ∪ S) a < n)) →
  (∃ E0 ⊆ L2, E0.Nonempty ∧ (∀ e ∈ E0, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → n + 2 ≤ dg E0 u + dg E0 v + dg L3 u + dg L3 v) ∧ (∃ v, 4 ≤ dg E0 v)) →
  ¬ (∃ (c : _ → Fin n) (P Q A : Finset _), let mt x y := (x ∩ y).Nonempty; let fc {α} (T : Finset α) p := (T.filter p).card; (∀ a ∈ L3, ∀ d ∈ L3, a ≠ d → mt a d → c a ≠ c d) ∧ P ⊆ L2 ∧ Q ⊆ P ∧ A ⊆ Q ×ˢ Q ∧ (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → mt x y → (x, y) ∈ A ∨ (y, x) ∈ A) ∧ (let F := A.powerset.filter fun H => ∀ v ∈ Q, fc H (·.1 = v) = fc H (·.2 = v); fc F (Even ·.card) ≠ fc F (Odd ·.card)) ∧ (let C e := (L3.filter (mt e)).image c; let R := P \ Q; let cn T := ∀ X ⊆ T, X.Nonempty → (T \ X).Nonempty → ∃ x ∈ X, ∃ y ∈ T \ X, mt x y; let ch := ∃ u ∈ R, ∃ v ∈ R, ∃ w ∈ R, mt u v ∧ mt v w ∧ Disjoint u w ∧ cn ((R.erase u).erase w) ∧ cn (R.erase v); let dl := ∃ x ∈ R, ∃ y ∈ R, mt x y ∧ (C y \ C x).Nonempty ∧ cn (R.erase x); let aO T := ∀ e ∈ Q, fc A (·.1 = e) + fc T (mt e) + (C e).card < n; let eO T := ∀ e ∈ R, fc (R.erase e) (mt e) + fc T (mt e) + (C e).card ≤ n; (∀ S ⊆ L2 \ P, S.Nonempty → ∃ e ∈ S, fc ((P ∪ S).erase e) (mt e) + (C e).card < n) ∧ ((aO ∅ ∧ eO Q ∧ (R = ∅ ∨ ch)) ∨ (eO ∅ ∧ (R = ∅ ∨ ch ∨ dl) ∧ aO R)))) →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n L hn_min hsize hlin hcov
  dsimp only
  intro hcore hsmall hS3 hE0 _
  let L3 := L.filter fun a => 3 ≤ a.card; let L2 := L.filter fun a => a.card = 2
  by_cases hcond : ∃ (c : _ → Fin n) (P Q A : Finset _), let mt x y := (x ∩ y).Nonempty; let fc {α} (T : Finset α) p := (T.filter p).card; (∀ a ∈ L3, ∀ d ∈ L3, a ≠ d → mt a d → c a ≠ c d) ∧ P ⊆ L2 ∧ Q ⊆ P ∧ A ⊆ Q ×ˢ Q ∧ (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → mt x y → (x, y) ∈ A ∨ (y, x) ∈ A) ∧ (let F := A.powerset.filter fun H => ∀ v ∈ Q, fc H (·.1 = v) = fc H (·.2 = v); fc F (Even ·.card) ≠ fc F (Odd ·.card)) ∧ (let C e := (L3.filter (mt e)).image c; let R := P \ Q; let cn T := ∀ X ⊆ T, X.Nonempty → (T \ X).Nonempty → ∃ x ∈ X, ∃ y ∈ T \ X, mt x y; let ch := ∃ u ∈ R, ∃ v ∈ R, ∃ w ∈ R, mt u v ∧ mt v w ∧ Disjoint u w ∧ cn ((R.erase u).erase w) ∧ cn (R.erase v); let dl := ∃ x ∈ R, ∃ y ∈ R, mt x y ∧ (C y \ C x).Nonempty ∧ cn (R.erase x); let aO T := ∀ e ∈ Q, fc A (·.1 = e) + fc T (mt e) + (C e).card < n; let eO T := ∀ e ∈ R, fc (R.erase e) (mt e) + fc T (mt e) + (C e).card ≤ n; (∀ S ⊆ L2 \ P, S.Nonempty → ∃ e ∈ S, fc ((P ∪ S).erase e) (mt e) + (C e).card < n) ∧ ((aO ∅ ∧ eO Q ∧ (R = ∅ ∨ ch)) ∨ (eO ∅ ∧ (R = ∅ ∨ ch ∨ dl) ∧ aO R)))
  · exact h1 n L hn_min hsize hcond
  · exact h2 n L hn_min hsize hlin hcov hcore hsmall hS3 hE0 hcond

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
