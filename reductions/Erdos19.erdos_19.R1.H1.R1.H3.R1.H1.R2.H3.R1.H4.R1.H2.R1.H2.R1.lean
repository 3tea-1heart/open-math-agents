import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1

/-! Reduction `OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1_H2_R1`:
Splits `R2.H3.R1.H4.R1.H2.R1.H2` (`6 ≤ D_b`, `q_CL(u, D_b) ≤ n - 1`) via
Universal Shared-Color `B_{≥3}`-Peeling V4 (`|B₀| + |B₁| < |C₀| ≤ |B_low|`):
- `H1`: Mode 1 (`|C₀| = |B₀| + |B₁| + 1`, exact row bounds) OR Mode 2 (arbitrary `|C₀| ≤ |B_low|`).
- `H2`: Narrowed open leaf for `6 ≤ D_b`, `q_CL ≤ n - 1` excluding Shared-Color V4. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1_H2_R1

open Finset
open scoped Classical

/-- H1: Uniform `6 ≤ D_b`, `q_CL ≤ n - 1` Shared-Color `B_{≥3}`-Peeling V4 (`|B₀| + |B₁| < |C₀| ≤ |B_low|`). -/
def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    24 ≤ n →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ b ∈ L, ∃ Db : ℕ,
      let U := univ \ b
      let LU := (L.erase b).filter fun e => 2 ≤ (e ∩ U).card
      let deg v := (LU.filter fun e => v ∈ e).card
      let nh x y := ¬ ∃ a ∈ LU, x ∈ a ∧ y ∈ a
      let rG x := (U.filter (nh x)).card
      let cG (S : Finset (Fin n)) y := (S.filter fun x => nh x y).card
      let Bh := b.filter fun x => 3 ≤ deg x
      let Bl := b \ Bh
      let B0 := b.filter fun x => deg x = 0
      let B1 := b.filter fun x => deg x = 1
      let D0 := U.filter fun y => (LU.filter fun e => y ∈ e ∧ (e ∩ b).Nonempty).card = 0
      let C0 := D0.filter fun y => deg y = U.card - 1
      let qCL := (3 * U.card - 5 + 3 * min (Db - 1) ((U.card - 2) / 2)) / 2 + 1
      n ≤ 2 * b.card ∧ 12 ≤ U.card ∧ 6 ≤ Db ∧ D0.card + 2 * Db ≤ U.card ∧ qCL ≤ n - 1 ∧
      (∀ x ∈ b, deg x ≤ Db) ∧ (∃ x ∈ b, deg x = Db) ∧
      B0.card + B1.card < C0.card ∧ C0.card ≤ Bl.card ∧
      (∃ KH : ℕ, (∀ x ∈ Bh, rG x ≤ KH) ∧ (∀ y ∈ U, cG Bh y ≤ KH) ∧
        (∀ x ∈ Bh, ∀ y ∈ U, nh x y → KH + deg x + deg y ≤ n - 1)) ∧
      ((3 ≤ Bl.card ∧ C0.card ≤ B0.card + B1.card + 1 ∧
        (∀ x ∈ B0, rG x ≤ Bl.card) ∧ (∀ x ∈ B1, rG x ≤ Bl.card - 1) ∧
        (∀ x ∈ Bl \ (B0 ∪ B1), rG x ≤ Bl.card - 2)) ∨
       (4 ≤ Bl.card ∧
        (∀ x ∈ B0, rG x ≤ Bl.card - 2) ∧ (∀ x ∈ B1, rG x ≤ Bl.card - 2) ∧
        (∀ x ∈ Bl \ (B0 ∪ B1), rG x ≤ Bl.card - 3) ∧
        (U.filter fun y => Bl.card - 2 + (if y ∈ C0 then 1 else 0) ≤ cG Bl y).card +
          (C0.card - B0.card - B1.card) ≤ Bl.card - 2))) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: Uniform `6 ≤ D_b`, `q_CL ≤ n - 1` narrowed open leaf excluding Two-Stage Split, Exact-Row V3, and Shared-Color V4. -/
def H2 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
  24 ≤ n → (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ S ⊆ L, n + 1 ≤ S.card ∧ (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
    ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
  (¬ ∃ b ∈ L, n ≤ b.card + 6) →
  (∃ b ∈ L, ∃ Db,
    let U := univ \ b; let u := U.card; let LU := (L.erase b).filter fun e => 2 ≤ (e ∩ U).card
    let d v := (LU.filter fun e => v ∈ e).card; let nh x y := ¬ ∃ a ∈ LU, x ∈ a ∧ y ∈ a
    let rG x := (U.filter (nh x)).card; let cG (S : Finset _) y := (S.filter fun x => nh x y).card
    let rOk (S : Finset _) k := ∀ x ∈ S, rG x ≤ k
    let kg (S : Finset _) K := rOk S K ∧ (∀ y ∈ U, cG S y ≤ K) ∧
      ∀ x ∈ S, ∀ y ∈ U, nh x y → K + d x + d y ≤ n - 1
    let Bh := b.filter fun x => 3 ≤ d x; let Bl := b \ Bh; let m := Bl.card
    let B0 := b.filter fun x => d x = 0; let B1 := b.filter fun x => d x = 1; let B2 := Bl \ (B0 ∪ B1)
    let D0 := U.filter fun y => (LU.filter fun e => y ∈ e ∧ (e ∩ b).Nonempty).card = 0
    let C0 := D0.filter fun y => d y = u - 1; let c0 := C0.card
    let q := (3 * u - 5 + 3 * min (Db - 1) ((u - 2) / 2)) / 2 + 1
    n ≤ 2 * b.card ∧ 12 ≤ u ∧ 6 ≤ Db ∧ D0.card + 2 * Db ≤ u ∧ q ≤ n - 1 ∧
    (∀ x ∈ b, d x ≤ Db) ∧ (∃ x ∈ b, d x = Db) ∧
    b.card + 1 < q ∧ (∀ a ∈ LU, (a ∩ U).card + 3 ≤ u) ∧ b.card + 1 ≤ LU.card ∧
    ¬ (∃ BH ⊆ b, ∃ KH KL, kg BH KH ∧ rOk (b \ BH) KL ∧ (∀ y ∈ U, cG (b \ BH) y ≤ KL) ∧
      ∀ x ∈ b \ BH, ∀ y ∈ U, nh x y → KL + d x + d y + cG BH y ≤ n - 1) ∧
    ¬ (3 ≤ m ∧ c0 ≤ B0.card + B1.card + 1 ∧ c0 ≤ m ∧
      rOk B0 m ∧ rOk B1 (m - 1) ∧ rOk B2 (m - 2) ∧ ∃ KH, kg Bh KH) ∧
    ¬ (4 ≤ m ∧ c0 ≤ m ∧ rOk B0 (m - 2) ∧ rOk B1 (m - 2) ∧ rOk B2 (m - 3) ∧
      (U.filter fun y => m - 2 + (if y ∈ C0 then 1 else 0) ≤ cG Bl y).card +
        (c0 - B0.card - B1.card) ≤ m - 2 ∧ ∃ KH, kg Bh KH)) →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 n L hn24 hsize hlin hcov hcore hnoNear
    ⟨b, hb, Db, h2b, hu12, hDb6, hD0, hq, hdeg, ⟨xD, hxDb, hxDeq⟩, hbq, hcap, hLU, hNoA, hNoB⟩
  let U := univ \ b
  let LU := (L.erase b).filter fun e => 2 ≤ (e ∩ U).card
  let deg v := (LU.filter fun e => v ∈ e).card
  let nh x y := ¬ ∃ a ∈ LU, x ∈ a ∧ y ∈ a
  let rG x := (U.filter (nh x)).card
  let cG (S : Finset (Fin n)) y := (S.filter fun x => nh x y).card
  let kgOk (S : Finset (Fin n)) K := (∀ x ∈ S, rG x ≤ K) ∧ (∀ y ∈ U, cG S y ≤ K) ∧
    (∀ x ∈ S, ∀ y ∈ U, nh x y → K + deg x + deg y ≤ n - 1)
  let Bh := b.filter fun x => 3 ≤ deg x
  let Bl := b \ Bh
  let B0 := b.filter fun x => deg x = 0
  let B1 := b.filter fun x => deg x = 1
  let D0 := U.filter fun y => (LU.filter fun e => y ∈ e ∧ (e ∩ b).Nonempty).card = 0
  let C0 := D0.filter fun y => deg y = U.card - 1
  have hgt_of_noB : ∀ (h3' : 3 ≤ Bl.card) (hr0' : ∀ x ∈ B0, rG x ≤ Bl.card)
      (hr1' : ∀ x ∈ B1, rG x ≤ Bl.card - 1) (hr2' : ∀ x ∈ Bl \ (B0 ∪ B1), rG x ≤ Bl.card - 2)
      (hKH' : ∃ KH : ℕ, kgOk Bh KH), B0.card + B1.card < C0.card := by
    intro h3' hr0' hr1' hr2' hKH'
    by_contra hle
    exact hNoB ⟨h3', show C0.card ≤ B0.card + B1.card by omega, hr0', hr1', hr2', hKH'⟩
  by_cases hM1 : 3 ≤ Bl.card ∧ C0.card ≤ B0.card + B1.card + 1 ∧ C0.card ≤ Bl.card ∧
      (∀ x ∈ B0, rG x ≤ Bl.card) ∧ (∀ x ∈ B1, rG x ≤ Bl.card - 1) ∧
      (∀ x ∈ Bl \ (B0 ∪ B1), rG x ≤ Bl.card - 2) ∧ ∃ KH : ℕ, kgOk Bh KH
  · obtain ⟨h3, hC1, hCbl, hr0, hr1, hr2, hKH⟩ := hM1
    have hgt : B0.card + B1.card < C0.card := hgt_of_noB h3 hr0 hr1 hr2 hKH
    exact h1 n L hn24 hsize hlin hcov
      ⟨b, hb, Db, h2b, hu12, hDb6, hD0, hq, hdeg, ⟨xD, hxDb, hxDeq⟩, hgt, hCbl, hKH, Or.inl ⟨h3, hC1, hr0, hr1, hr2⟩⟩
  · by_cases hM2 : 4 ≤ Bl.card ∧ C0.card ≤ Bl.card ∧
        (∀ x ∈ B0, rG x ≤ Bl.card - 2) ∧ (∀ x ∈ B1, rG x ≤ Bl.card - 2) ∧
        (∀ x ∈ Bl \ (B0 ∪ B1), rG x ≤ Bl.card - 3) ∧
        (U.filter fun y => Bl.card - 2 + (if y ∈ C0 then 1 else 0) ≤ cG Bl y).card +
          (C0.card - B0.card - B1.card) ≤ Bl.card - 2 ∧ ∃ KH : ℕ, kgOk Bh KH
    · obtain ⟨h4, hCbl, hr0, hr1, hr2, hYf, hKH⟩ := hM2
      have hgt : B0.card + B1.card < C0.card := hgt_of_noB (by omega)
        (fun x hx => by have := hr0 x hx; omega)
        (fun x hx => by have := hr1 x hx; omega)
        (fun x hx => by have := hr2 x hx; omega) hKH
      exact h1 n L hn24 hsize hlin hcov
        ⟨b, hb, Db, h2b, hu12, hDb6, hD0, hq, hdeg, ⟨xD, hxDb, hxDeq⟩, hgt, hCbl, hKH, Or.inr ⟨h4, hr0, hr1, hr2, hYf⟩⟩
    · exact h2 n L hn24 hsize hlin hcov hcore hnoNear
        ⟨b, hb, Db, h2b, hu12, hDb6, hD0, hq, hdeg, ⟨xD, hxDb, hxDeq⟩, hbq, hcap, hLU, hNoA, hM1, hM2⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1_H2_R1
