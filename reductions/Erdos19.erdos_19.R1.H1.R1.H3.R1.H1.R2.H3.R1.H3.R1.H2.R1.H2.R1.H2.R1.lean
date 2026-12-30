import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1

/-! Reduction `OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1`:
Splits `R2.H3.R1.H3.R1.H2.R1.H2.R1.H2` (`D_b = 5`, `20 ≤ n`, `10 ≤ u`) via
Universal Shared-Color `B_{≥3}`-Peeling V4 (`|B₀| + |B₁| < |C₀| ≤ |B_low|`):
- `H1`: Mode 1 (`|C₀| = |B₀| + |B₁| + 1`, exact row bounds) OR Mode 2 (arbitrary `|C₀| ≤ |B_low|`
  with `B₀/B₁ ≤ b' - 2`, `B₂ ≤ b' - 3`, `|Y_full| + (|C₀| - |B₀| - |B₁|) ≤ b' - 2`).
- `H2`: Narrowed open leaf for `D_b = 5` excluding Shared-Color `B_{≥3}`-Peeling V4. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1

open Finset
open scoped Classical

/-- H1: Shared-Color `B_{≥3}`-Peeling V4 (`|B₀| + |B₁| < |C₀| ≤ |B_low|`) for `D_b = 5`. -/
def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    20 ≤ n →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ b ∈ L,
      let U := univ \ b
      let LU := (L.erase b).filter fun e => 2 ≤ (e ∩ U).card
      let deg v := (LU.filter fun e => v ∈ e).card
      let nh x y := ¬ ∃ a ∈ LU, x ∈ a ∧ y ∈ a
      let rG x := (U.filter (nh x)).card
      let cG (S : Finset (Fin n)) y := (S.filter fun x => nh x y).card
      let Bhigh := b.filter fun x => 3 ≤ deg x
      let Blow := b \ Bhigh
      let B0 := b.filter fun x => deg x = 0
      let B1 := b.filter fun x => deg x = 1
      let D0 := U.filter fun y => (LU.filter fun e => y ∈ e ∧ (e ∩ b).Nonempty).card = 0
      let C0 := D0.filter fun y => deg y = U.card - 1
      n ≤ 2 * b.card ∧ 10 ≤ U.card ∧ D0.card + 10 ≤ U.card ∧
      (∀ x ∈ b, deg x ≤ 5) ∧ (∃ x ∈ b, deg x = 5) ∧
      B0.card + B1.card < C0.card ∧ C0.card ≤ Blow.card ∧
      (∃ KH : ℕ, (∀ x ∈ Bhigh, rG x ≤ KH) ∧ (∀ y ∈ U, cG Bhigh y ≤ KH) ∧
        (∀ x ∈ Bhigh, ∀ y ∈ U, nh x y → KH + deg x + deg y ≤ n - 1)) ∧
      ((3 ≤ Blow.card ∧ C0.card ≤ B0.card + B1.card + 1 ∧
        (∀ x ∈ B0, rG x ≤ Blow.card) ∧ (∀ x ∈ B1, rG x ≤ Blow.card - 1) ∧
        (∀ x ∈ Blow \ (B0 ∪ B1), rG x ≤ Blow.card - 2)) ∨
       (4 ≤ Blow.card ∧
        (∀ x ∈ B0, rG x ≤ Blow.card - 2) ∧ (∀ x ∈ B1, rG x ≤ Blow.card - 2) ∧
        (∀ x ∈ Blow \ (B0 ∪ B1), rG x ≤ Blow.card - 3) ∧
        (U.filter fun y => Blow.card - 2 + (if y ∈ C0 then 1 else 0) ≤ cG Blow y).card +
          (C0.card - B0.card - B1.card) ≤ Blow.card - 2))) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: Narrowed open leaf for `D_b = 5` excluding Two-Stage König-Galvin Split, Exact-Row V3, and Shared-Color V4. -/
def H2 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
  20 ≤ n → (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ S ⊆ L, n + 1 ≤ S.card ∧ (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
    ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
  (¬ ∃ b ∈ L, n ≤ b.card + 6) →
  (∃ b ∈ L,
    let U := univ \ b
    let LU := (L.erase b).filter fun e => 2 ≤ (e ∩ U).card
    let deg v := (LU.filter fun e => v ∈ e).card
    let nh x y := ¬ ∃ a ∈ LU, x ∈ a ∧ y ∈ a
    let rG x := (U.filter (nh x)).card
    let cG (S : Finset (Fin n)) y := (S.filter fun x => nh x y).card
    let rOk (S : Finset (Fin n)) k := ∀ x ∈ S, rG x ≤ k
    let kgOk (S : Finset (Fin n)) K := rOk S K ∧ (∀ y ∈ U, cG S y ≤ K) ∧
      ∀ x ∈ S, ∀ y ∈ U, nh x y → K + deg x + deg y ≤ n - 1
    let Bh := b.filter fun x => 3 ≤ deg x
    let Bl := b \ Bh
    let m := Bl.card
    let B0 := b.filter fun x => deg x = 0
    let B1 := b.filter fun x => deg x = 1
    let B2 := Bl \ (B0 ∪ B1)
    let D0 := U.filter fun y => (LU.filter fun e => y ∈ e ∧ (e ∩ b).Nonempty).card = 0
    let C0 := D0.filter fun y => deg y = U.card - 1
    n ≤ 2 * b.card ∧ 10 ≤ U.card ∧ D0.card + 10 ≤ U.card ∧
    (∀ x ∈ b, deg x ≤ 5) ∧ (∃ x ∈ b, deg x = 5) ∧
    b.card + 1 < (3 * U.card + 9) / 2 ∧
    (∀ a ∈ LU, (a ∩ U).card + 3 ≤ U.card) ∧ b.card + 1 ≤ LU.card ∧
    ¬ (∃ BH ⊆ b, ∃ KH KL, kgOk BH KH ∧ rOk (b \ BH) KL ∧ (∀ y ∈ U, cG (b \ BH) y ≤ KL) ∧
      ∀ x ∈ b \ BH, ∀ y ∈ U, nh x y → KL + deg x + deg y + cG BH y ≤ n - 1) ∧
    ¬ (3 ≤ m ∧ C0.card ≤ B0.card + B1.card + 1 ∧ C0.card ≤ m ∧
      rOk B0 m ∧ rOk B1 (m - 1) ∧ rOk B2 (m - 2) ∧ ∃ KH, kgOk Bh KH) ∧
    ¬ (4 ≤ m ∧ C0.card ≤ m ∧ rOk B0 (m - 2) ∧ rOk B1 (m - 2) ∧ rOk B2 (m - 3) ∧
      (U.filter fun y => m - 2 + (if y ∈ C0 then 1 else 0) ≤ cG Bl y).card +
        (C0.card - B0.card - B1.card) ≤ m - 2 ∧ ∃ KH, kgOk Bh KH)) →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n L hn hsize hlin hcov hcore hnoNear
    ⟨b, hb, h2b, hu, hD0, hdeg, ⟨xD, hxDb, hxDeq⟩, hup, hcap, hLU, hNoA, hNoB⟩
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
    exact h1 n L hn hsize hlin hcov
      ⟨b, hb, h2b, hu, hD0, hdeg, ⟨xD, hxDb, hxDeq⟩, hgt, hCbl, hKH, Or.inl ⟨h3, hC1, hr0, hr1, hr2⟩⟩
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
      exact h1 n L hn hsize hlin hcov
        ⟨b, hb, h2b, hu, hD0, hdeg, ⟨xD, hxDb, hxDeq⟩, hgt, hCbl, hKH, Or.inr ⟨h4, hr0, hr1, hr2, hYf⟩⟩
    · exact h2 n L hn hsize hlin hcov hcore hnoNear
        ⟨b, hb, h2b, hu, hD0, hdeg, ⟨xD, hxDb, hxDeq⟩, hup, hcap, hLU, hNoA, hM1, hM2⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
