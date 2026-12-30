import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1

/-! Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H2.R1.H2.R1.H2.R1.H2.R1` (`6 ≤ D_b`, `q_CL ≤ n - 1` Wave 6):
Splits `Erdos19.erdos_19.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H2.R1.H2.R1.H2.R1.H2` on Color-`b` Shared + Exact-Palette Galvin Kernel Rank Extension V6:
- `H1` (proved in `.H1`): Color-`b` Shared + Exact-Palette Galvin Kernel Rank V6 holds.
- `H2`: Remaining `6 ≤ D_b`, `q_CL ≤ n - 1` core where Color-`b` Shared + Exact-Palette Galvin Rank V6 fails. -/

open Finset
open scoped Classical

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- H1: `6 ≤ D_b` regime closed by Color-`b` Shared + Exact-Palette Galvin Kernel Rank V6. -/
def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
  24 ≤ n → (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∃ b ∈ L,
    let U := univ \ b; let LU := (L.erase b).filter fun e => 2 ≤ (e ∩ U).card
    let G := (b ×ˢ U).filter fun e => ({e.1, e.2} : Finset (Fin n)) ∈ L
    ∃ (γb : Fin n) (cLU : Finset (Fin n) → Fin n) (rk : Fin n × Fin n → ℕ), (∀ a ∈ LU, (a ∩ b).Nonempty → cLU a ≠ γb) ∧ (∀ a ∈ LU, ∀ c ∈ LU, a ≠ c → (a ∩ c).Nonempty → cLU a ≠ cLU c) ∧ (∀ e ∈ G, ∀ f ∈ G, e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → rk e ≠ rk f) ∧ ∀ e ∈ G, (G.filter fun f => f.1 = e.1 ∧ rk f < rk e).card + (G.filter fun f => f.2 = e.2 ∧ rk e < rk f).card + (((LU.filter fun a => e.1 ∈ a).image cLU ∪ (LU.filter fun a => e.2 ∈ a).image cLU).erase γb).card < n - 1) →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

/-- H2: `6 ≤ D_b`, `q_CL ≤ n - 1` residual failing Color-`b` Shared + Exact-Palette Galvin Kernel Rank V6. -/
def H2 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
  24 ≤ n → (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ S ⊆ L, n + 1 ≤ S.card ∧ (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
    ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
  (¬ ∃ b ∈ L, n ≤ b.card + 6) →
  (∃ b ∈ L, ∃ Db,
    let U := univ \ b; let u := U.card; let LU := (L.erase b).filter fun e => 2 ≤ (e ∩ U).card
    let d v := (LU.filter fun e => v ∈ e).card
    let G := (b ×ˢ U).filter fun e => ({e.1, e.2} : Finset (Fin n)) ∈ L
    let D0 := U.filter fun y => (LU.filter fun e => y ∈ e ∧ (e ∩ b).Nonempty).card = 0
    let q := (3 * u - 5 + 3 * min (Db - 1) ((u - 2) / 2)) / 2 + 1
    n ≤ 2 * b.card ∧ 12 ≤ u ∧ 6 ≤ Db ∧ D0.card + 2 * Db ≤ u ∧ q ≤ n - 1 ∧
    (∀ x ∈ b, d x ≤ Db) ∧ (∃ x ∈ b, d x = Db) ∧
    b.card + 1 < q ∧ (∀ a ∈ LU, (a ∩ U).card + 3 ≤ u) ∧ b.card + 1 ≤ LU.card ∧
    ¬ (∃ (γb : Fin n) (cLU : Finset (Fin n) → Fin n) (rk : Fin n × Fin n → ℕ), (∀ a ∈ LU, (a ∩ b).Nonempty → cLU a ≠ γb) ∧ (∀ a ∈ LU, ∀ c ∈ LU, a ≠ c → (a ∩ c).Nonempty → cLU a ≠ cLU c) ∧ (∀ e ∈ G, ∀ f ∈ G, e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → rk e ≠ rk f) ∧ ∀ e ∈ G, (G.filter fun f => f.1 = e.1 ∧ rk f < rk e).card + (G.filter fun f => f.2 = e.2 ∧ rk e < rk f).card + (((LU.filter fun a => e.1 ∈ a).image cLU ∪ (LU.filter fun a => e.2 ∈ a).image cLU).erase γb).card < n - 1)) →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n L hn hsize hlin hcov hcore hnobig hbex
  rcases hbex with ⟨b, hbL, Db, hn2b, hu, hDb, hD0, hqle, hdle, hdeq, hbbig, hspan, hLUge, _⟩
  let U := univ \ b; let LU := (L.erase b).filter fun e => 2 ≤ (e ∩ U).card
  let G := (b ×ˢ U).filter fun e => ({e.1, e.2} : Finset (Fin n)) ∈ L
  by_cases hgalv : ∃ (γb : Fin n) (cLU : Finset (Fin n) → Fin n) (rk : Fin n × Fin n → ℕ), (∀ a ∈ LU, (a ∩ b).Nonempty → cLU a ≠ γb) ∧ (∀ a ∈ LU, ∀ c ∈ LU, a ≠ c → (a ∩ c).Nonempty → cLU a ≠ cLU c) ∧ (∀ e ∈ G, ∀ f ∈ G, e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → rk e ≠ rk f) ∧ ∀ e ∈ G, (G.filter fun f => f.1 = e.1 ∧ rk f < rk e).card + (G.filter fun f => f.2 = e.2 ∧ rk e < rk f).card + (((LU.filter fun a => e.1 ∈ a).image cLU ∪ (LU.filter fun a => e.2 ∈ a).image cLU).erase γb).card < n - 1
  · exact h1 n L hn hsize hlin ⟨b, hbL, hgalv⟩
  · exact h2 n L hn hsize hlin hcov hcore hnobig
      ⟨b, hbL, Db, hn2b, hu, hDb, hD0, hqle, hdle, hdeq, hbbig, hspan, hLUge, hgalv⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
