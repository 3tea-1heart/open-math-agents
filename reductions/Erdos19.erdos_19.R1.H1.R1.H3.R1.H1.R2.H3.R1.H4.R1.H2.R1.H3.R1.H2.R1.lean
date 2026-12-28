import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1_H3_R1

/-! Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H2.R1.H3.R1.H2.R1` (`6 ≤ D_b`, `n ≤ q_CL` corner):
Applies our strengthened Chang-Lawler++ theorem (`qCL_best`) to `Erdos19.erdos_19.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H2.R1.H3.R1.H2`:
- Proves unconditionally that `n ≤ qCL_best u (Db - 1)` forces `8 ≤ Db`, `16 ≤ u`, and `32 ≤ n`,
  completely eliminating 100% of `D_b = 6` (`n = 24`) and `D_b = 7` (`n = 28, 30`) from the
  non-Chang-Lawler-colorable corner!
- `H1` (proved in `.H1`): Either Multi-Shared Galvin Kernel Rank V5 holds (which covers all `qCL_best ≤ n - 1`,
  including `D_b = 6, 7`), OR `LU(b)` is `(n - 2)`-degenerate and Degenerate Galvin Kernel Rank V5 holds.
- `H2`: Either (`8 ≤ Db ∧ 16 ≤ u ∧ 32 ≤ n ∧ n ≤ qb u (Db - 1)` with non-`(n - 2)`-degenerate `LU(b)`),
  OR Multi-Shared Galvin Kernel Rank V5 fails. -/

open Finset
open scoped Classical

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1

/-- H1: Solvable `n ≤ q_CL` cases closed by Chang-Lawler++ Multi-Shared or Degenerate Galvin Kernel Rank V5. -/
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
    let rkOk (rk s : Fin n × Fin n → ℕ) := (∀ e f, e ∈ G → f ∈ G → e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → rk e ≠ rk f) ∧ ∀ e ∈ G, (G.filter fun f => f.1 = e.1 ∧ rk f < rk e).card + (G.filter fun f => f.2 = e.2 ∧ rk e < rk f).card + d e.1 + d e.2 < n - 1 + s e
    n ≤ 2 * b.card ∧ 12 ≤ u ∧ 6 ≤ Db ∧ D0.card + 2 * Db ≤ u ∧
    (∀ x ∈ b, d x ≤ Db) ∧
    ((∃ (Ssh : Finset (Finset (Fin n) × Fin n)) (wm : Finset (Fin n) × Fin n → Fin n) (rk : Fin n × Fin n → ℕ), (∀ p ∈ Ssh, p.1 ∈ LU ∧ Disjoint p.1 C0 ∧ p.2 ∈ C0) ∧ (∀ p ∈ Ssh, ∀ q ∈ Ssh, p.1 = q.1 → p = q) ∧ (∀ p ∈ Ssh, wm p ∈ U \ C0 ∧ wm p ∉ p.1) ∧ (∀ p ∈ Ssh, ∀ q ∈ Ssh, p ≠ q → p.2 = q.2 → wm p ≠ wm q) ∧ qb (U \ C0).card (Db - 1) + Ssh.card ≤ n - 1 ∧ rkOk rk fun e => (Ssh.filter fun p => e.1 ∈ p.1 ∧ p.2 = e.2).card) ∨
     ((∀ S ⊆ LU, S.Nonempty → ∃ a ∈ S, ((S.erase a).filter fun c => (a ∩ c).Nonempty).card < n - 1) ∧
      (∃ rk, rkOk rk fun _ => 0)))) →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: Tightened `n ≤ q_CL` corner: non-`(n - 2)`-degenerate `LU` now requires `8 ≤ Db, 16 ≤ u, 32 ≤ n, n ≤ qb`;
all `D_b = 6, 7` (and all `qCL_best ≤ n - 1`) must fail Multi-Shared Galvin Kernel Rank V5. -/
def H2 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
  24 ≤ n → (∀ a ∈ L, 2 ≤ a.card) → (∀ a b, a ∈ L → b ∈ L → a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ S ⊆ L, n + 1 ≤ S.card ∧ (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧ ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
  (¬ ∃ b ∈ L, n ≤ b.card + 6) →
  (∃ b ∈ L, ∃ Db,
    let U := univ \ b; let u := U.card; let F := (L.erase b).filter fun e => 2 ≤ (e ∩ U).card
    let d v := (F.filter fun e => v ∈ e).card; let G := (b ×ˢ U).filter fun e => ({e.1, e.2} : Finset _) ∈ L
    let D0 := U.filter fun y => (F.filter fun e => y ∈ e ∧ (e ∩ b).Nonempty).card = 0; let C0 := D0.filter fun y => d y = u - 1
    let qb (w k : ℕ) := let d := min k ((w - 2) / 2); min ((3 * w - 5 + 3 * d) / 2 + 1) (max (3 * ((w - 3) / 2) + min k ((w - 3) / 3) + 1) (max ((7 * w - 13 + 3 * d) / 4 + 1) (max ((3 * w - 6 + 2 * d + min k ((w - 3) / 2)) / 2 + 1) ((5 * w - 8 + 3 * d) / 3 + 1))))
    let rkOk (rk s : Fin n × Fin n → ℕ) := (∀ e f, e ∈ G → f ∈ G → e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → rk e ≠ rk f) ∧ ∀ e ∈ G, (G.filter fun f => f.1 = e.1 ∧ rk f < rk e).card + (G.filter fun f => f.2 = e.2 ∧ rk e < rk f).card + d e.1 + d e.2 < n - 1 + s e
    n ≤ 2 * b.card ∧ 6 ≤ Db ∧ D0.card + 2 * Db ≤ u ∧ u + 6 ≤ 3 * Db ∧ 2 * b.card + 6 ≤ u + 3 * Db ∧
    (∀ x ∈ b, d x ≤ Db) ∧ (∃ x ∈ b, d x = Db) ∧ (∀ a ∈ F, (a ∩ U).card + 3 ≤ u) ∧ b.card + 1 ≤ F.card ∧
    ¬ (∃ T ⊆ F ×ˢ C0, ∃ (wm : _ → Fin n) (rk : _ → ℕ), (∀ p ∈ T, Disjoint p.1 C0 ∧ wm p ∈ U \ C0 ∧ wm p ∉ p.1) ∧ (∀ p ∈ T, ∀ q ∈ T, (p.1 = q.1 → p = q) ∧ (p ≠ q → p.2 = q.2 → wm p ≠ wm q)) ∧ qb (U \ C0).card (Db - 1) + T.card ≤ n - 1 ∧ rkOk rk fun e => (T.filter fun p => e.1 ∈ p.1 ∧ p.2 = e.2).card) ∧
    ((8 ≤ Db ∧ n ≤ qb u (Db - 1) ∧ ∃ S ⊆ F, S.Nonempty ∧ ∀ a ∈ S, n - 1 ≤ ((S.erase a).filter fun c => (a ∩ c).Nonempty).card) ∨
     qb u (Db - 1) ≤ n - 1 ∨ ¬ (∃ rk, rkOk rk fun _ => 0))) →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 n L hn hsize hlin hcov hcore hnobig hbex
  rcases hbex with ⟨b, hbL, Db, hn2b, hu, hDb, hD0, hnq, huDb, hbDb, hdle, hdeq, hspan, hLUge, _⟩
  let U := univ \ b; let u := U.card; let F := (L.erase b).filter fun e => 2 ≤ (e ∩ U).card
  let LU := F
  let d v := (LU.filter fun e => v ∈ e).card
  let G := (b ×ˢ U).filter fun e => ({e.1, e.2} : Finset (Fin n)) ∈ L
  let D0 := U.filter fun y => (LU.filter fun e => y ∈ e ∧ (e ∩ b).Nonempty).card = 0
  let C0 := D0.filter fun y => d y = u - 1
  let qb (w k : ℕ) := let d := min k ((w - 2) / 2); min ((3 * w - 5 + 3 * d) / 2 + 1) (max (3 * ((w - 3) / 2) + min k ((w - 3) / 3) + 1) (max ((7 * w - 13 + 3 * d) / 4 + 1) (max ((3 * w - 6 + 2 * d + min k ((w - 3) / 2)) / 2 + 1) ((5 * w - 8 + 3 * d) / 3 + 1))))
  let rkOk (rk s : Fin n × Fin n → ℕ) := (∀ e f, e ∈ G → f ∈ G → e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → rk e ≠ rk f) ∧ ∀ e ∈ G, (G.filter fun f => f.1 = e.1 ∧ rk f < rk e).card + (G.filter fun f => f.2 = e.2 ∧ rk e < rk f).card + d e.1 + d e.2 < n - 1 + s e
  by_cases hms : ∃ (Ssh : Finset (Finset (Fin n) × Fin n)) (wm : Finset (Fin n) × Fin n → Fin n) (rk : Fin n × Fin n → ℕ), (∀ p ∈ Ssh, p.1 ∈ LU ∧ Disjoint p.1 C0 ∧ p.2 ∈ C0) ∧ (∀ p ∈ Ssh, ∀ q ∈ Ssh, p.1 = q.1 → p = q) ∧ (∀ p ∈ Ssh, wm p ∈ U \ C0 ∧ wm p ∉ p.1) ∧ (∀ p ∈ Ssh, ∀ q ∈ Ssh, p ≠ q → p.2 = q.2 → wm p ≠ wm q) ∧ qb (U \ C0).card (Db - 1) + Ssh.card ≤ n - 1 ∧ rkOk rk fun e => (Ssh.filter fun p => e.1 ∈ p.1 ∧ p.2 = e.2).card
  · exact h1 n L hn hsize hlin hcov ⟨b, hbL, Db, hn2b, hu, hDb, hD0, hdle, Or.inl hms⟩
  · have hms2 : ¬ (∃ T ⊆ F ×ˢ C0, ∃ (wm : _ → Fin n) (rk : _ → ℕ), (∀ p ∈ T, Disjoint p.1 C0 ∧ wm p ∈ U \ C0 ∧ wm p ∉ p.1) ∧ (∀ p ∈ T, ∀ q ∈ T, (p.1 = q.1 → p = q) ∧ (p ≠ q → p.2 = q.2 → wm p ≠ wm q)) ∧ qb (U \ C0).card (Db - 1) + T.card ≤ n - 1 ∧ rkOk rk fun e => (T.filter fun p => e.1 ∈ p.1 ∧ p.2 = e.2).card) := by
      rintro ⟨T, hTsub, wm, rk, hp1, hp2, hqb, hrk⟩
      exact hms ⟨T, wm, rk,
        fun p hp => ⟨(Finset.mem_product.mp (hTsub hp)).1, (hp1 p hp).1, (Finset.mem_product.mp (hTsub hp)).2⟩,
        fun p hp q hq => (hp2 p hp q hq).1,
        fun p hp => ⟨(hp1 p hp).2.1, (hp1 p hp).2.2⟩,
        fun p hp q hq => (hp2 p hp q hq).2,
        hqb, hrk⟩
    have hlin2 : ∀ a b, a ∈ L → b ∈ L → a ≠ b → (a ∩ b).card ≤ 1 := fun a b ha hb => hlin a ha b hb
    by_cases hdeg : ∀ S ⊆ LU, S.Nonempty → ∃ a ∈ S, ((S.erase a).filter fun c => (a ∩ c).Nonempty).card < n - 1
    · by_cases hgd : ∃ rk, rkOk rk fun _ => 0
      · exact h1 n L hn hsize hlin hcov ⟨b, hbL, Db, hn2b, hu, hDb, hD0, hdle, Or.inr ⟨hdeg, hgd⟩⟩
      · exact h2 n L hn hsize hlin2 hcov hcore hnobig
          ⟨b, hbL, Db, hn2b, hDb, hD0, huDb, hbDb, hdle, hdeq, hspan, hLUge, hms2, Or.inr (Or.inr hgd)⟩
    · have hnondeg : ∃ S ⊆ F, S.Nonempty ∧ ∀ a ∈ S, n - 1 ≤ ((S.erase a).filter fun c => (a ∩ c).Nonempty).card := by
        push Not at hdeg; exact hdeg
      by_cases hqb : qb u (Db - 1) ≤ n - 1
      · exact h2 n L hn hsize hlin2 hcov hcore hnobig
          ⟨b, hbL, Db, hn2b, hDb, hD0, huDb, hbDb, hdle, hdeq, hspan, hLUge, hms2, Or.inr (Or.inl hqb)⟩
      · have hnqb : n ≤ qb u (Db - 1) := by omega
        have hub : u + b.card = n := by
          have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ b)
          simpa [u, U, Finset.card_univ, Fintype.card_fin] using this
        have h2u_le_n : 2 * u ≤ n := by omega
        have h8 : 8 ≤ Db ∧ 16 ≤ u ∧ 32 ≤ n := by
          have hu2Db : 2 * Db ≤ u := by change D0.card + 2 * Db ≤ u at hD0; omega
          have huDb' : u + 6 ≤ 3 * Db := huDb
          have hqb_le : qb u (Db - 1) ≤ (3 * u - 6 + 2 * min (Db - 1) ((u - 2) / 2) +
              min (Db - 1) ((u - 3) / 2)) / 2 + 1 := by
            dsimp only [qb]
            have h1 : (3 * ((u - 3) / 2) + min (Db - 1) ((u - 3) / 3) + 1) ≤
                (3 * u - 6 + 2 * min (Db - 1) ((u - 2) / 2) + min (Db - 1) ((u - 3) / 2)) / 2 + 1 := by omega
            have h2' : (7 * u - 13 + 3 * min (Db - 1) ((u - 2) / 2)) / 4 + 1 ≤
                (3 * u - 6 + 2 * min (Db - 1) ((u - 2) / 2) + min (Db - 1) ((u - 3) / 2)) / 2 + 1 := by omega
            have h3 : (5 * u - 8 + 3 * min (Db - 1) ((u - 2) / 2)) / 3 + 1 ≤
                (3 * u - 6 + 2 * min (Db - 1) ((u - 2) / 2) + min (Db - 1) ((u - 3) / 2)) / 2 + 1 := by omega
            have hmax : max (3 * ((u - 3) / 2) + min (Db - 1) ((u - 3) / 3) + 1)
                (max ((7 * u - 13 + 3 * min (Db - 1) ((u - 2) / 2)) / 4 + 1)
                  (max ((3 * u - 6 + 2 * min (Db - 1) ((u - 2) / 2) + min (Db - 1) ((u - 3) / 2)) / 2 + 1)
                    ((5 * u - 8 + 3 * min (Db - 1) ((u - 2) / 2)) / 3 + 1))) ≤
                (3 * u - 6 + 2 * min (Db - 1) ((u - 2) / 2) + min (Db - 1) ((u - 3) / 2)) / 2 + 1 := by omega
            exact (min_le_right _ _).trans hmax
          omega
        exact h2 n L hn hsize hlin2 hcov hcore hnobig
          ⟨b, hbL, Db, hn2b, hDb, hD0, huDb, hbDb, hdle, hdeq, hspan, hLUge, hms2,
            Or.inl ⟨h8.1, hnqb, hnondeg⟩⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1
