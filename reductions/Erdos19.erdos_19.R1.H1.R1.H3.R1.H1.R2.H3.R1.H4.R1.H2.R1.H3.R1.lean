import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1

/-! Reduction `OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1_H3_R1`:
Tightens the ultra-tight `n ≤ q_CL(u, D_b)` corner (`R2.H3.R1.H4.R1.H2.R1.H3`):
proves the sharp geometric constraints `u + 6 ≤ 3 * D_b` and `2 * b ≤ u + 3 * D_b - 6`
(which at `D_b = 6` pins down `n = 24, b = 12, u = 12, D₀ = ∅`!), and splits into:
- `H1`: `(n - 2)`-degenerate `LU(b)` (including all `|LU(b)| ≤ n - 1`!) with Two-Stage König-Galvin Split
  OR Exact-Row `B_{≥3}`-Peeling V3 (bypassing Chang-Lawler completely!).
- `H2`: Narrowed `n ≤ q_CL` corner with `u + 6 ≤ 3 * D_b` and `2 * b ≤ u + 3 * D_b - 6`,
  requiring either a nonempty `(n - 1)`-core `S ⊆ LU(b)` (forcing `n ≤ |LU(b)|`) or failing V3. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1_H3_R1

open Finset
open scoped Classical

/-- H1: `(n - 2)`-degenerate `LU(b)` with Two-Stage König-Galvin Split OR Exact-Row `B_{≥3}`-Peeling V3 inside `n ≤ q_CL`. -/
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
      let kgOk (S : Finset (Fin n)) K := (∀ x ∈ S, rG x ≤ K) ∧ (∀ y ∈ U, cG S y ≤ K) ∧
        (∀ x ∈ S, ∀ y ∈ U, nh x y → K + deg x + deg y ≤ n - 1)
      let Bh := b.filter fun x => 3 ≤ deg x
      let Bl := b \ Bh
      let B0 := b.filter fun x => deg x = 0
      let B1 := b.filter fun x => deg x = 1
      let C0 := U.filter fun y => (LU.filter fun e => y ∈ e ∧ (e ∩ b).Nonempty).card = 0 ∧ deg y = U.card - 1
      n ≤ 2 * b.card ∧ 12 ≤ U.card ∧ 6 ≤ Db ∧ (∃ x ∈ b, deg x = Db) ∧
      (∀ S ⊆ LU, S.Nonempty → ∃ a ∈ S, ((S.erase a).filter fun c => (a ∩ c).Nonempty).card < n - 1) ∧
      ((∃ BH ⊆ b, ∃ KH KL : ℕ, kgOk BH KH ∧ (∀ x ∈ b \ BH, rG x ≤ KL) ∧ (∀ y ∈ U, cG (b \ BH) y ≤ KL) ∧
          (∀ x ∈ b \ BH, ∀ y ∈ U, nh x y → KL + deg x + deg y + cG BH y ≤ n - 1)) ∨
       (3 ≤ Bl.card ∧ C0.card ≤ B0.card + B1.card ∧
          (∀ x ∈ B0, rG x ≤ Bl.card) ∧ (∀ x ∈ B1, rG x ≤ Bl.card - 1) ∧
          (∀ x ∈ Bl \ (B0 ∪ B1), rG x ≤ Bl.card - 2) ∧ ∃ KH : ℕ, kgOk Bh KH))) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: Narrowed ultra-tight `n ≤ q_CL` corner with `u + 6 ≤ 3 * D_b` and `2 * b ≤ u + 3 * D_b - 6`. -/
def H2 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
  24 ≤ n → (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ S ⊆ L, n + 1 ≤ S.card ∧ (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
    ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
  (¬ ∃ b ∈ L, n ≤ b.card + 6) →
  (∃ b ∈ L, ∃ Db,
    let U := univ \ b
    let u := U.card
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
    let D0 := U.filter fun y => (LU.filter fun e => y ∈ e ∧ (e ∩ b).Nonempty).card = 0
    let C0 := D0.filter fun y => deg y = u - 1
    let q := (3 * u - 5 + 3 * min (Db - 1) ((u - 2) / 2)) / 2 + 1
    n ≤ 2 * b.card ∧ 12 ≤ u ∧ 6 ≤ Db ∧ D0.card + 2 * Db ≤ u ∧ n ≤ q ∧
    u + 6 ≤ 3 * Db ∧ 2 * b.card + 6 ≤ u + 3 * Db ∧
    (∀ x ∈ b, deg x ≤ Db) ∧ (∃ x ∈ b, deg x = Db) ∧
    (∀ a ∈ LU, (a ∩ U).card + 3 ≤ u) ∧ b.card + 1 ≤ LU.card ∧
    ((∃ S ⊆ LU, S.Nonempty ∧ ∀ a ∈ S, n - 1 ≤ ((S.erase a).filter fun c => (a ∩ c).Nonempty).card) ∨
     (¬ (∃ BH ⊆ b, ∃ KH KL, kgOk BH KH ∧ rOk (b \ BH) KL ∧ (∀ y ∈ U, cG (b \ BH) y ≤ KL) ∧
        ∀ x ∈ b \ BH, ∀ y ∈ U, nh x y → KL + deg x + deg y + cG BH y ≤ n - 1) ∧
      ¬ (3 ≤ m ∧ C0.card ≤ B0.card + B1.card ∧
        rOk B0 m ∧ rOk B1 (m - 1) ∧ rOk (Bl \ (B0 ∪ B1)) (m - 2) ∧ ∃ KH, kgOk Bh KH)))) →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1.H3 := by
  intro h1 h2 n L hn24 hsize hlin hcov hcore hnoNear
    ⟨b, hb, Db, h2b, hu12, hDb6, hD0, hq_ge, hdeg, ⟨xD, hxDb, hxDeq⟩, hcap, hLU⟩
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
  have hC0_eq : C0 = U.filter (fun y => (LU.filter fun e => y ∈ e ∧ (e ∩ b).Nonempty).card = 0 ∧ deg y = U.card - 1) := by
    ext y; simp only [C0, D0, Finset.mem_filter, and_assoc]
  have hUn : U.card + b.card = n := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ b)
    rw [Finset.card_univ, Fintype.card_fin] at this; exact this
  have hmin_le : min (Db - 1) ((U.card - 2) / 2) ≤ Db - 1 := min_le_left _ _
  have hu_le_3Db : U.card + 6 ≤ 3 * Db := by dsimp only [U] at *; omega
  have hb_le_Db : 2 * b.card + 6 ≤ U.card + 3 * Db := by dsimp only [U] at *; omega
  by_cases hdegLU : ∀ S ⊆ LU, S.Nonempty → ∃ a ∈ S, ((S.erase a).filter fun c => (a ∩ c).Nonempty).card < n - 1
  · by_cases hA : ∃ BH ⊆ b, ∃ KH KL : ℕ, kgOk BH KH ∧
        (∀ x ∈ b \ BH, rG x ≤ KL) ∧ (∀ y ∈ U, cG (b \ BH) y ≤ KL) ∧
        (∀ x ∈ b \ BH, ∀ y ∈ U, nh x y → KL + deg x + deg y + cG BH y ≤ n - 1)
    · exact h1 n L hn24 hsize hlin hcov ⟨b, hb, Db, h2b, hu12, hDb6, ⟨xD, hxDb, hxDeq⟩, hdegLU, Or.inl hA⟩
    · by_cases hB : 3 ≤ Bl.card ∧ C0.card ≤ B0.card + B1.card ∧
          (∀ x ∈ B0, rG x ≤ Bl.card) ∧ (∀ x ∈ B1, rG x ≤ Bl.card - 1) ∧
          (∀ x ∈ Bl \ (B0 ∪ B1), rG x ≤ Bl.card - 2) ∧ ∃ KH : ℕ, kgOk Bh KH
      · rw [hC0_eq] at hB
        exact h1 n L hn24 hsize hlin hcov ⟨b, hb, Db, h2b, hu12, hDb6, ⟨xD, hxDb, hxDeq⟩, hdegLU, Or.inr hB⟩
      · exact h2 n L hn24 hsize hlin hcov hcore hnoNear
          ⟨b, hb, Db, h2b, hu12, hDb6, hD0, hq_ge, hu_le_3Db, hb_le_Db, hdeg, ⟨xD, hxDb, hxDeq⟩, hcap, hLU,
            Or.inr ⟨hA, hB⟩⟩
  · push Not at hdegLU
    exact h2 n L hn24 hsize hlin hcov hcore hnoNear
      ⟨b, hb, Db, h2b, hu12, hDb6, hD0, hq_ge, hu_le_3Db, hb_le_Db, hdeg, ⟨xD, hxDb, hxDeq⟩, hcap, hLU,
        Or.inl hdegLU⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1_H3_R1
