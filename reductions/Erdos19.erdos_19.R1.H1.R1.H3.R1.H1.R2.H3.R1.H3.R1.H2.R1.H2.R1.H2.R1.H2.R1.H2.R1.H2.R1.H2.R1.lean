import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H1.R2.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1` (`D_b = 5` Wave 8):
Splits `Erdos19.erdos_19.R1.H1.R1.H3.R1.H1.R2.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2` on Exact-`cLU` High-Slack Peeling of `G2 = (L \ {b}) \ LU` +
Bidirectional Alon-Tarsi Polynomial List-Coloring (`EE(A) ≠ EO(A)`) + Subcubic 4-List on `G0 ⊆ G2`:
- `H1` (proved in `.H1`): `LU(b)` admits a proper `n`-coloring `cLU` avoiding `γb` on `b`-incident blocks,
  `G2 \ G0` peels greedily with exact `cLU`-palettes, and `G0` is colored by Bidirectional Alon-Tarsi + Subcubic 4-List.
- `H2`: Remaining `D_b = 5` core where Exact-`cLU` Peeling + Bidirectional Alon-Tarsi + Subcubic 4-List fails. -/

open Finset
open scoped Classical

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- H1: `D_b = 5` regime closed by Exact-`cLU` Peeling + Bidirectional Alon-Tarsi + Subcubic 4-List. -/
def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
  20 ≤ n → (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∃ b ∈ L,
    let U := univ \ b; let LU := (L.erase b).filter fun e => 2 ≤ (e ∩ U).card
    let G2 := (L.erase b) \ LU
    ∃ (γb : Fin n) (cLU : _ → Fin n) (G0 Ga A : Finset _), (∀ a ∈ LU, (a ∩ b).Nonempty → cLU a ≠ γb) ∧ (∀ a ∈ LU, ∀ c ∈ LU, a ≠ c → (a ∩ c).Nonempty → cLU a ≠ cLU c) ∧ G0 ⊆ G2 ∧ Ga ⊆ G0 ∧ A ⊆ Ga ×ˢ Ga ∧ (∀ x ∈ Ga, ∀ y ∈ Ga, x ≠ y → (x ∩ y).Nonempty → (x, y) ∈ A ∨ (y, x) ∈ A) ∧ (let F := A.powerset.filter fun H => ∀ v ∈ Ga, (H.filter (·.1 = v)).card = (H.filter (·.2 = v)).card; (F.filter (Even ·.card)).card ≠ (F.filter (Odd ·.card)).card) ∧ (let fL e := (((LU.filter fun a => (e ∩ a).Nonempty).image cLU).erase γb).card; let Gs := G0 \ Ga; let od e := (A.filter (·.1 = e)).card; let nb (T : Finset _) e := (T.filter fun f => (e ∩ f).Nonempty).card; let dg (T : Finset _) v := (T.filter (v ∈ ·)).card; let atOk T := ∀ e ∈ Ga, od e + nb T e + fL e < n - 1; let sub3 T := (∀ v, dg Gs v ≤ 3) ∧ ∀ e ∈ Gs, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → 2 + dg Gs u + dg Gs v + 2 * (nb T e + fL e) ≤ 2 * (n - 1); (∀ S ⊆ G2 \ G0, S.Nonempty → ∃ e ∈ S, nb ((G0 ∪ S).erase e) e + fL e < n - 1) ∧ ((atOk ∅ ∧ sub3 Ga) ∨ (sub3 ∅ ∧ atOk Gs)))) →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

/-- H2: `D_b = 5` residual failing Exact-`cLU` Peeling + Bidirectional Alon-Tarsi + Subcubic 4-List. -/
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
    ¬ (∃ (γb : Fin n) (cLU : _ → Fin n) (G0 Ga A : Finset _), (∀ a ∈ LU, (a ∩ b).Nonempty → cLU a ≠ γb) ∧ (∀ a ∈ LU, ∀ c ∈ LU, a ≠ c → (a ∩ c).Nonempty → cLU a ≠ cLU c) ∧ G0 ⊆ G2 ∧ Ga ⊆ G0 ∧ A ⊆ Ga ×ˢ Ga ∧ (∀ x ∈ Ga, ∀ y ∈ Ga, x ≠ y → (x ∩ y).Nonempty → (x, y) ∈ A ∨ (y, x) ∈ A) ∧ (let F := A.powerset.filter fun H => ∀ v ∈ Ga, (H.filter (·.1 = v)).card = (H.filter (·.2 = v)).card; (F.filter (Even ·.card)).card ≠ (F.filter (Odd ·.card)).card) ∧ (let fL e := (((LU.filter fun a => (e ∩ a).Nonempty).image cLU).erase γb).card; let Gs := G0 \ Ga; let od e := (A.filter (·.1 = e)).card; let nb (T : Finset _) e := (T.filter fun f => (e ∩ f).Nonempty).card; let dg (T : Finset _) v := (T.filter (v ∈ ·)).card; let atOk T := ∀ e ∈ Ga, od e + nb T e + fL e < n - 1; let sub3 T := (∀ v, dg Gs v ≤ 3) ∧ ∀ e ∈ Gs, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → 2 + dg Gs u + dg Gs v + 2 * (nb T e + fL e) ≤ 2 * (n - 1); (∀ S ⊆ G2 \ G0, S.Nonempty → ∃ e ∈ S, nb ((G0 ∪ S).erase e) e + fL e < n - 1) ∧ ((atOk ∅ ∧ sub3 Ga) ∨ (sub3 ∅ ∧ atOk Gs))))) →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n L hn hsize hlin hcov hcore hnobig hbex
  rcases hbex with ⟨b, hbL, hn2b, hu, hD0, hdle, hdeq, hbbig, hspan, hLUge, _⟩
  let U := univ \ b; let LU := (L.erase b).filter fun e => 2 ≤ (e ∩ U).card
  let G2 := (L.erase b) \ LU
  by_cases hcond : ∃ (γb : Fin n) (cLU : _ → Fin n) (G0 Ga A : Finset _), (∀ a ∈ LU, (a ∩ b).Nonempty → cLU a ≠ γb) ∧ (∀ a ∈ LU, ∀ c ∈ LU, a ≠ c → (a ∩ c).Nonempty → cLU a ≠ cLU c) ∧ G0 ⊆ G2 ∧ Ga ⊆ G0 ∧ A ⊆ Ga ×ˢ Ga ∧ (∀ x ∈ Ga, ∀ y ∈ Ga, x ≠ y → (x ∩ y).Nonempty → (x, y) ∈ A ∨ (y, x) ∈ A) ∧ (let F := A.powerset.filter fun H => ∀ v ∈ Ga, (H.filter (·.1 = v)).card = (H.filter (·.2 = v)).card; (F.filter (Even ·.card)).card ≠ (F.filter (Odd ·.card)).card) ∧ (let fL e := (((LU.filter fun a => (e ∩ a).Nonempty).image cLU).erase γb).card; let Gs := G0 \ Ga; let od e := (A.filter (·.1 = e)).card; let nb (T : Finset _) e := (T.filter fun f => (e ∩ f).Nonempty).card; let dg (T : Finset _) v := (T.filter (v ∈ ·)).card; let atOk T := ∀ e ∈ Ga, od e + nb T e + fL e < n - 1; let sub3 T := (∀ v, dg Gs v ≤ 3) ∧ ∀ e ∈ Gs, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → 2 + dg Gs u + dg Gs v + 2 * (nb T e + fL e) ≤ 2 * (n - 1); (∀ S ⊆ G2 \ G0, S.Nonempty → ∃ e ∈ S, nb ((G0 ∪ S).erase e) e + fL e < n - 1) ∧ ((atOk ∅ ∧ sub3 Ga) ∨ (sub3 ∅ ∧ atOk Gs)))
  · exact h1 n L hn hsize hlin ⟨b, hbL, hcond⟩
  · exact h2 n L hn hsize hlin hcov hcore hnobig
      ⟨b, hbL, hn2b, hu, hD0, hdle, hdeq, hbbig, hspan, hLUge, hcond⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
