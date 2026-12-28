import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-! Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1` (A2H2.H2.H3 Wave 7):
Splits `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3` on Exact-`c3` Palette Peeling + Bidirectional Bondy-Boppana-Siegel
Kernel-Perfect Orientation + Subcubic 4-List on `E*` (quantifying over all proper `n`-colorings `c3` of `L_3`,
automatically capturing `S3*` recoloring and Kempe swaps that maximize color-sharing across `L_2` endpoints):
- `H1` (proved in `.H1`): Exact-`c3` Palette Peeling + Bidirectional Kernel-Perfect + Subcubic 4-List holds.
- `H2`: Remaining `n`-colorable `S3*` + `E*` core failing Exact-`c3` Peeling + Bidirectional Kernel-Perfect + Subcubic 4-List. -/

open Finset
open scoped Classical

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1

/-- H1: Closed by Exact-`c3` Palette Peeling + Bidirectional Kernel-Perfect + Subcubic 4-List. -/
def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
  14 ≤ n → (∀ a ∈ L, 2 ≤ a.card) →
  (let L3 := L.filter fun a => 3 ≤ a.card; let L2 := L.filter fun a => a.card = 2
   ∃ (c3 : Finset (Fin n) → Fin n) (E0 Ek : Finset (Finset (Fin n))) (D : _ → _ → Prop), (∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).Nonempty → c3 a ≠ c3 b) ∧ E0 ⊆ L2 ∧ Ek ⊆ E0 ∧ (∀ S ⊆ Ek, S.Nonempty → ∃ K ⊆ S, (∀ x ∈ K, ∀ y ∈ K, x ≠ y → Disjoint x y) ∧ ∀ x ∈ S \ K, ∃ y ∈ K, (x ∩ y).Nonempty ∧ D x y) ∧ (let f3 e := ((L3.filter fun a => (e ∩ a).Nonempty).image c3).card; let Es := E0 \ Ek; let od e := ((Ek.erase e).filter fun f => (e ∩ f).Nonempty ∧ D e f).card; let nb (T : Finset (Finset (Fin n))) e := (T.filter fun f => (e ∩ f).Nonempty).card; let dg (T : Finset (Finset (Fin n))) v := (T.filter fun e => v ∈ e).card; let kpOk T := ∀ e ∈ Ek, od e + nb T e + f3 e < n; let sub3 T := (∀ v, dg Es v ≤ 3) ∧ ∀ e ∈ Es, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → 2 + dg Es u + dg Es v + 2 * (nb T e + f3 e) ≤ 2 * n; (∀ S ⊆ L2 \ E0, S.Nonempty → ∃ e ∈ S, nb ((E0 ∪ S).erase e) e + f3 e < n) ∧ ((kpOk ∅ ∧ sub3 Ek) ∨ (sub3 ∅ ∧ kpOk Es)))) →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

/-- H2: Residual `n`-colorable `S3*` core failing Exact-`c3` Peeling + Bidirectional Kernel-Perfect + Subcubic 4-List. -/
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
  (∃ E0 ⊆ L2, E0.Nonempty ∧ (∀ e ∈ E0, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → n + 2 ≤ dg E0 u + dg E0 v + dg L3 u + dg L3 v) ∧
    (∃ v, 4 ≤ dg E0 v)) →
  ¬ (∃ (c3 : Finset (Fin n) → Fin n) (E0 Ek : Finset (Finset (Fin n))) (D : _ → _ → Prop), (∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).Nonempty → c3 a ≠ c3 b) ∧ E0 ⊆ L2 ∧ Ek ⊆ E0 ∧ (∀ S ⊆ Ek, S.Nonempty → ∃ K ⊆ S, (∀ x ∈ K, ∀ y ∈ K, x ≠ y → Disjoint x y) ∧ ∀ x ∈ S \ K, ∃ y ∈ K, (x ∩ y).Nonempty ∧ D x y) ∧ (let f3 e := ((L3.filter fun a => (e ∩ a).Nonempty).image c3).card; let Es := E0 \ Ek; let od e := ((Ek.erase e).filter fun f => (e ∩ f).Nonempty ∧ D e f).card; let nb (T : Finset (Finset (Fin n))) e := (T.filter fun f => (e ∩ f).Nonempty).card; let dg (T : Finset (Finset (Fin n))) v := (T.filter fun e => v ∈ e).card; let kpOk T := ∀ e ∈ Ek, od e + nb T e + f3 e < n; let sub3 T := (∀ v, dg Es v ≤ 3) ∧ ∀ e ∈ Es, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → 2 + dg Es u + dg Es v + 2 * (nb T e + f3 e) ≤ 2 * n; (∀ S ⊆ L2 \ E0, S.Nonempty → ∃ e ∈ S, nb ((E0 ∪ S).erase e) e + f3 e < n) ∧ ((kpOk ∅ ∧ sub3 Ek) ∨ (sub3 ∅ ∧ kpOk Es)))) →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 n L hn_min hsize hlin hcov
  dsimp only
  rintro hcore hsmall hS3 ⟨E0, hE0L2, hE0ne, hE0hs, hE0deg4, _⟩
  let L3 := L.filter fun a => 3 ≤ a.card; let L2 := L.filter fun a => a.card = 2
  by_cases hcond : ∃ (c3 : Finset (Fin n) → Fin n) (E0 Ek : Finset (Finset (Fin n))) (D : _ → _ → Prop), (∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).Nonempty → c3 a ≠ c3 b) ∧ E0 ⊆ L2 ∧ Ek ⊆ E0 ∧ (∀ S ⊆ Ek, S.Nonempty → ∃ K ⊆ S, (∀ x ∈ K, ∀ y ∈ K, x ≠ y → Disjoint x y) ∧ ∀ x ∈ S \ K, ∃ y ∈ K, (x ∩ y).Nonempty ∧ D x y) ∧ (let f3 e := ((L3.filter fun a => (e ∩ a).Nonempty).image c3).card; let Es := E0 \ Ek; let od e := ((Ek.erase e).filter fun f => (e ∩ f).Nonempty ∧ D e f).card; let nb (T : Finset (Finset (Fin n))) e := (T.filter fun f => (e ∩ f).Nonempty).card; let dg (T : Finset (Finset (Fin n))) v := (T.filter fun e => v ∈ e).card; let kpOk T := ∀ e ∈ Ek, od e + nb T e + f3 e < n; let sub3 T := (∀ v, dg Es v ≤ 3) ∧ ∀ e ∈ Es, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → 2 + dg Es u + dg Es v + 2 * (nb T e + f3 e) ≤ 2 * n; (∀ S ⊆ L2 \ E0, S.Nonempty → ∃ e ∈ S, nb ((E0 ∪ S).erase e) e + f3 e < n) ∧ ((kpOk ∅ ∧ sub3 Ek) ∨ (sub3 ∅ ∧ kpOk Es)))
  · exact h1 n L hn_min hsize hcond
  · exact h2 n L hn_min hsize hlin hcov hcore hsmall hS3 ⟨E0, hE0L2, hE0ne, hE0hs, hE0deg4⟩ hcond

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
