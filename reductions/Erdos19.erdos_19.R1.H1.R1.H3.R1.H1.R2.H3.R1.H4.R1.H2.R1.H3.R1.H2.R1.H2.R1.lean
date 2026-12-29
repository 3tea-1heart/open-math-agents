import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1

/-! Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H2.R1.H3.R1.H2.R1.H2.R1` (`6 ≤ D_b`, `n ≤ q_CL` corner Wave 6):
Splits `Erdos19.erdos_19.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H2.R1.H3.R1.H2.R1.H2` on Color-`b` Shared + Exact-Palette Galvin Kernel Rank Extension V6:
- `H1` (proved in `.H1`): Color-`b` Shared + Exact-Palette Galvin Kernel Rank V6 holds
  (allowing `b`-disjoint blocks of `LU(b)` to share `b`'s color `γb` and using exact `G`-palettes!).
- `H2`: Remaining corner (`8 ≤ D_b ∧ n ≤ qb` non-`(n-2)`-degenerate OR `qb ≤ n - 1` / non-rk0)
  where Color-`b` Shared + Exact-Palette Galvin Rank V6 fails. -/

open Finset
open scoped Classical

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1

/-- H1: Solvable `n ≤ q_CL` corner cases closed by Color-`b` Shared + Exact-Palette Galvin Kernel Rank V6. -/
def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
  24 ≤ n → (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∃ b ∈ L,
    let U := univ \ b; let LU := (L.erase b).filter fun e => 2 ≤ (e ∩ U).card
    let G := (b ×ˢ U).filter fun e => ({e.1, e.2} : Finset (Fin n)) ∈ L
    ∃ (γb : Fin n) (cLU : Finset (Fin n) → Fin n) (rk : Fin n × Fin n → ℕ), (∀ a ∈ LU, (a ∩ b).Nonempty → cLU a ≠ γb) ∧ (∀ a ∈ LU, ∀ c ∈ LU, a ≠ c → (a ∩ c).Nonempty → cLU a ≠ cLU c) ∧ (∀ e ∈ G, ∀ f ∈ G, e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → rk e ≠ rk f) ∧ ∀ e ∈ G, (G.filter fun f => f.1 = e.1 ∧ rk f < rk e).card + (G.filter fun f => f.2 = e.2 ∧ rk e < rk f).card + (((LU.filter fun a => e.1 ∈ a).image cLU ∪ (LU.filter fun a => e.2 ∈ a).image cLU).erase γb).card < n - 1) →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

/-- H2: Narrowed `n ≤ q_CL` corner failing Color-`b` Shared + Exact-Palette Galvin Kernel Rank V6. -/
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
    let qb (w k : ℕ) := let d := min k ((w - 2) / 2); min ((3 * w - 5 + 3 * d) / 2 + 1) (max (3 * ((w - 3) / 2) + min k ((w - 3) / 3) + 1) (max ((7 * w - 13 + 3 * d) / 4 + 1) (max ((3 * w - 6 + 2 * d + min k ((w - 3) / 2)) / 2 + 1) ((5 * w - 8 + 3 * d) / 3 + 1))))
    let rkOk (rk : Fin n × Fin n → ℕ) (f : Fin n × Fin n → ℕ) := (∀ e ∈ G, ∀ h ∈ G, e ≠ h → (e.1 = h.1 ∨ e.2 = h.2) → rk e ≠ rk h) ∧ ∀ e ∈ G, (G.filter fun h => h.1 = e.1 ∧ rk h < rk e).card + (G.filter fun h => h.2 = e.2 ∧ rk e < rk h).card + f e < n - 1
    n ≤ 2 * b.card ∧ 6 ≤ Db ∧ D0.card + 2 * Db ≤ u ∧ u + 6 ≤ 3 * Db ∧ 2 * b.card + 6 ≤ u + 3 * Db ∧
    (∀ x ∈ b, d x ≤ Db) ∧ (∃ x ∈ b, d x = Db) ∧ (∀ a ∈ LU, (a ∩ U).card + 3 ≤ u) ∧ b.card + 1 ≤ LU.card ∧
    ¬ (∃ (γb : Fin n) (cLU : Finset (Fin n) → Fin n) (rk : _), (∀ a ∈ LU, (a ∩ b).Nonempty → cLU a ≠ γb) ∧ (∀ a ∈ LU, ∀ c ∈ LU, a ≠ c → (a ∩ c).Nonempty → cLU a ≠ cLU c) ∧ rkOk rk fun e => (((LU.filter fun a => e.1 ∈ a).image cLU ∪ (LU.filter fun a => e.2 ∈ a).image cLU).erase γb).card) ∧
    ((8 ≤ Db ∧ n ≤ qb u (Db - 1) ∧ ∃ S ⊆ LU, S.Nonempty ∧ ∀ a ∈ S, n - 1 ≤ ((S.erase a).filter fun c => (a ∩ c).Nonempty).card) ∨
     qb u (Db - 1) ≤ n - 1 ∨ ¬ (∃ rk, rkOk rk fun e => d e.1 + d e.2))) →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n L hn hsize hlin hcov hcore hnobig hbex
  rcases hbex with ⟨b, hbL, Db, hn2b, hDb, hD0, huDb, hbDb, hdle, hdeq, hspan, hLUge, _, hdisj⟩
  have hlin' : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1 := fun a ha c hc => hlin a c ha hc
  let U := univ \ b; let LU := (L.erase b).filter fun e => 2 ≤ (e ∩ U).card
  let G := (b ×ˢ U).filter fun e => ({e.1, e.2} : Finset (Fin n)) ∈ L
  by_cases hgalv : ∃ (γb : Fin n) (cLU : Finset (Fin n) → Fin n) (rk : Fin n × Fin n → ℕ), (∀ a ∈ LU, (a ∩ b).Nonempty → cLU a ≠ γb) ∧ (∀ a ∈ LU, ∀ c ∈ LU, a ≠ c → (a ∩ c).Nonempty → cLU a ≠ cLU c) ∧ (∀ e ∈ G, ∀ f ∈ G, e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → rk e ≠ rk f) ∧ ∀ e ∈ G, (G.filter fun f => f.1 = e.1 ∧ rk f < rk e).card + (G.filter fun f => f.2 = e.2 ∧ rk e < rk f).card + (((LU.filter fun a => e.1 ∈ a).image cLU ∪ (LU.filter fun a => e.2 ∈ a).image cLU).erase γb).card < n - 1
  · exact h1 n L hn hsize hlin' ⟨b, hbL, hgalv⟩
  · have hgalv' : ¬ (∃ (γb : Fin n) (cLU : Finset (Fin n) → Fin n) (rk : Fin n × Fin n → ℕ),
        (∀ a ∈ LU, (a ∩ b).Nonempty → cLU a ≠ γb) ∧
        (∀ a ∈ LU, ∀ c ∈ LU, a ≠ c → (a ∩ c).Nonempty → cLU a ≠ cLU c) ∧
        (∀ e ∈ G, ∀ h ∈ G, e ≠ h → (e.1 = h.1 ∨ e.2 = h.2) → rk e ≠ rk h) ∧
        ∀ e ∈ G, (G.filter fun h => h.1 = e.1 ∧ rk h < rk e).card + (G.filter fun h => h.2 = e.2 ∧ rk e < rk h).card +
          (((LU.filter fun a => e.1 ∈ a).image cLU ∪ (LU.filter fun a => e.2 ∈ a).image cLU).erase γb).card < n - 1) :=
      fun ⟨γb, cLU, rk, h1', h2', h3', h4'⟩ => hgalv ⟨γb, cLU, rk, h1', h2', h3', h4'⟩
    have hdisj' :
        (8 ≤ Db ∧ n ≤ (let w := U.card; let k := Db - 1; let d := min k ((w - 2) / 2); min ((3 * w - 5 + 3 * d) / 2 + 1) (max (3 * ((w - 3) / 2) + min k ((w - 3) / 3) + 1) (max ((7 * w - 13 + 3 * d) / 4 + 1) (max ((3 * w - 6 + 2 * d + min k ((w - 3) / 2)) / 2 + 1) ((5 * w - 8 + 3 * d) / 3 + 1))))) ∧
          ∃ S ⊆ LU, S.Nonempty ∧ ∀ a ∈ S, n - 1 ≤ ((S.erase a).filter fun c => (a ∩ c).Nonempty).card) ∨
        (let w := U.card; let k := Db - 1; let d := min k ((w - 2) / 2); min ((3 * w - 5 + 3 * d) / 2 + 1) (max (3 * ((w - 3) / 2) + min k ((w - 3) / 3) + 1) (max ((7 * w - 13 + 3 * d) / 4 + 1) (max ((3 * w - 6 + 2 * d + min k ((w - 3) / 2)) / 2 + 1) ((5 * w - 8 + 3 * d) / 3 + 1))))) ≤ n - 1 ∨
        ¬ (∃ rk : Fin n × Fin n → ℕ, (∀ e ∈ G, ∀ h ∈ G, e ≠ h → (e.1 = h.1 ∨ e.2 = h.2) → rk e ≠ rk h) ∧
          ∀ e ∈ G, (G.filter fun h => h.1 = e.1 ∧ rk h < rk e).card + (G.filter fun h => h.2 = e.2 ∧ rk e < rk h).card +
            ((LU.filter fun a => e.1 ∈ a).card + (LU.filter fun a => e.2 ∈ a).card) < n - 1) := by
      rcases hdisj with h1' | h2' | h3'
      · exact Or.inl h1'
      · exact Or.inr (Or.inl h2')
      · refine Or.inr (Or.inr fun ⟨rk, hr1, hr2⟩ => h3' ⟨rk, fun e f he hf => hr1 e he f hf, fun e he => ?_⟩)
        have h := hr2 e he; dsimp only [G, LU, U] at h ⊢; omega
    exact h2 n L hn hsize hlin' hcov hcore hnobig
      ⟨b, hbL, Db, hn2b, hDb, hD0, huDb, hbDb, hdle, hdeq, hspan, hLUge, hgalv', hdisj'⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1
