import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1_H2_R1

/-! Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H2.R1.H2.R1.H2.R1` (`6 ≤ D_b`, `q_CL ≤ n - 1`):
Splits `Erdos19.erdos_19.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H2.R1.H2.R1.H2` on Universal Multi-Shared-Color Galvin Kernel Rank Extension V5 uniformly
for all `6 ≤ D_b` with `q_CL ≤ n - 1`:
- `H1` (proved in `.H1`): Multi-Shared Galvin Kernel Rank V5 holds.
- `H2`: Remaining `6 ≤ D_b` core failing Multi-Shared Galvin Kernel Rank V5. -/

open Finset
open scoped Classical

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1

/-- H1: All `6 ≤ D_b` closed by Multi-Shared-Color Galvin Kernel Rank V5. -/
def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
  24 ≤ n → (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ b ∈ L, ∃ Db,
    let U := univ \ b; let u := U.card; let LU := (L.erase b).filter fun e => 2 ≤ (e ∩ U).card
    let d v := (LU.filter fun e => v ∈ e).card
    let G := (b ×ˢ U).filter fun e => ({e.1, e.2} : Finset (Fin n)) ∈ L
    let D0 := U.filter fun y => (LU.filter fun e => y ∈ e ∧ (e ∩ b).Nonempty).card = 0
    let C0 := D0.filter fun y => d y = u - 1
    let qb (w k : ℕ) := let d := min k ((w - 2) / 2); min ((3 * w - 5 + 3 * d) / 2 + 1) (max (3 * ((w - 3) / 2) + min k ((w - 3) / 3) + 1) (max ((7 * w - 13 + 3 * d) / 4 + 1) (max ((3 * w - 6 + 2 * d + min k ((w - 3) / 2)) / 2 + 1) ((5 * w - 8 + 3 * d) / 3 + 1))))
    n ≤ 2 * b.card ∧ 12 ≤ u ∧ 6 ≤ Db ∧ D0.card + 2 * Db ≤ u ∧
    (∀ x ∈ b, d x ≤ Db) ∧ (∃ (Ssh : Finset (Finset (Fin n) × Fin n)) (wm : Finset (Fin n) × Fin n → Fin n) (rk : Fin n × Fin n → ℕ), (∀ p ∈ Ssh, p.1 ∈ LU ∧ Disjoint p.1 C0 ∧ p.2 ∈ C0) ∧ (∀ p ∈ Ssh, ∀ q ∈ Ssh, p.1 = q.1 → p = q) ∧ (∀ p ∈ Ssh, wm p ∈ U \ C0 ∧ wm p ∉ p.1) ∧ (∀ p ∈ Ssh, ∀ q ∈ Ssh, p ≠ q → p.2 = q.2 → wm p ≠ wm q) ∧ qb (U \ C0).card (Db - 1) + Ssh.card ≤ n - 1 ∧ (∀ e ∈ G, ∀ f ∈ G, e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → rk e ≠ rk f) ∧ ∀ e ∈ G, (G.filter fun f => f.1 = e.1 ∧ rk f < rk e).card + (G.filter fun f => f.2 = e.2 ∧ rk e < rk f).card + d e.1 + d e.2 < (n - 1) + (Ssh.filter fun p => e.1 ∈ p.1 ∧ p.2 = e.2).card)) →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: All `6 ≤ D_b`, `q_CL ≤ n - 1` residual failing Multi-Shared-Color Galvin Kernel Rank V5. -/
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
    let C0 := D0.filter fun y => d y = u - 1
    let q := (3 * u - 5 + 3 * min (Db - 1) ((u - 2) / 2)) / 2 + 1
    let qb (w k : ℕ) := let d := min k ((w - 2) / 2); min ((3 * w - 5 + 3 * d) / 2 + 1) (max (3 * ((w - 3) / 2) + min k ((w - 3) / 3) + 1) (max ((7 * w - 13 + 3 * d) / 4 + 1) (max ((3 * w - 6 + 2 * d + min k ((w - 3) / 2)) / 2 + 1) ((5 * w - 8 + 3 * d) / 3 + 1))))
    n ≤ 2 * b.card ∧ 12 ≤ u ∧ 6 ≤ Db ∧ D0.card + 2 * Db ≤ u ∧ q ≤ n - 1 ∧
    (∀ x ∈ b, d x ≤ Db) ∧ (∃ x ∈ b, d x = Db) ∧
    b.card + 1 < q ∧ (∀ a ∈ LU, (a ∩ U).card + 3 ≤ u) ∧ b.card + 1 ≤ LU.card ∧
    ¬ (∃ (Ssh : Finset (Finset (Fin n) × Fin n)) (wm : Finset (Fin n) × Fin n → Fin n) (rk : Fin n × Fin n → ℕ), (∀ p ∈ Ssh, p.1 ∈ LU ∧ Disjoint p.1 C0 ∧ p.2 ∈ C0) ∧ (∀ p ∈ Ssh, ∀ q ∈ Ssh, p.1 = q.1 → p = q) ∧ (∀ p ∈ Ssh, wm p ∈ U \ C0 ∧ wm p ∉ p.1) ∧ (∀ p ∈ Ssh, ∀ q ∈ Ssh, p ≠ q → p.2 = q.2 → wm p ≠ wm q) ∧ qb (U \ C0).card (Db - 1) + Ssh.card ≤ n - 1 ∧ (∀ e ∈ G, ∀ f ∈ G, e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → rk e ≠ rk f) ∧ ∀ e ∈ G, (G.filter fun f => f.1 = e.1 ∧ rk f < rk e).card + (G.filter fun f => f.2 = e.2 ∧ rk e < rk f).card + d e.1 + d e.2 < (n - 1) + (Ssh.filter fun p => e.1 ∈ p.1 ∧ p.2 = e.2).card)) →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n L hn hsize hlin hcov hcore hnobig hbex
  rcases hbex with ⟨b, hbL, Db, hn2b, hu, hDb, hD0, hqle, hdle, hdeq, hbbig, hspan, hLUge, _, _, _⟩
  let U := univ \ b; let u := U.card; let F := (L.erase b).filter fun e => 2 ≤ (e ∩ U).card
  let LU := F
  let d v := (LU.filter fun e => v ∈ e).card
  let G := (b ×ˢ U).filter fun e => ({e.1, e.2} : Finset (Fin n)) ∈ L
  let D0 := U.filter fun y => (LU.filter fun e => y ∈ e ∧ (e ∩ b).Nonempty).card = 0
  let C0 := D0.filter fun y => d y = u - 1
  let qb (w k : ℕ) := let d := min k ((w - 2) / 2); min ((3 * w - 5 + 3 * d) / 2 + 1) (max (3 * ((w - 3) / 2) + min k ((w - 3) / 3) + 1) (max ((7 * w - 13 + 3 * d) / 4 + 1) (max ((3 * w - 6 + 2 * d + min k ((w - 3) / 2)) / 2 + 1) ((5 * w - 8 + 3 * d) / 3 + 1))))
  by_cases hms : ∃ (Ssh : Finset (Finset (Fin n) × Fin n)) (wm : Finset (Fin n) × Fin n → Fin n) (rk : Fin n × Fin n → ℕ), (∀ p ∈ Ssh, p.1 ∈ LU ∧ Disjoint p.1 C0 ∧ p.2 ∈ C0) ∧ (∀ p ∈ Ssh, ∀ q ∈ Ssh, p.1 = q.1 → p = q) ∧ (∀ p ∈ Ssh, wm p ∈ U \ C0 ∧ wm p ∉ p.1) ∧ (∀ p ∈ Ssh, ∀ q ∈ Ssh, p ≠ q → p.2 = q.2 → wm p ≠ wm q) ∧ qb (U \ C0).card (Db - 1) + Ssh.card ≤ n - 1 ∧ (∀ e ∈ G, ∀ f ∈ G, e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → rk e ≠ rk f) ∧ ∀ e ∈ G, (G.filter fun f => f.1 = e.1 ∧ rk f < rk e).card + (G.filter fun f => f.2 = e.2 ∧ rk e < rk f).card + d e.1 + d e.2 < (n - 1) + (Ssh.filter fun p => e.1 ∈ p.1 ∧ p.2 = e.2).card
  · exact h1 n L hn hsize hlin hcov ⟨b, hbL, Db, hn2b, hu, hDb, hD0, hdle, hms⟩
  · exact h2 n L hn hsize hlin hcov hcore hnobig
      ⟨b, hbL, Db, hn2b, hu, hDb, hD0, hqle, hdle, hdeq, hbbig, hspan, hLUge, hms⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1
