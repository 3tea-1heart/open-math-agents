import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1`

Reduces `n = 13, n_4 = 5, n_3 = 6` (`|L_3| = 11`) to 4 exhaustive peeling-step sub-cases
for the lex-optimal schedule on `P := {v | 2*d4 v + d3 v <= 3}`:
- `H1`: `4 <= |P|` and (`U ⊆ Heavy` or all `U ∩ Light` have `W >= 9`)
- `H2`: `|P| <= 3` or (`4 <= |P|` and some `U ∩ Light` has `W = 7`, or `W = 8` with a Light `cL ∉ U` having `W <= 6`)
- `H3`: `4 <= |P| <= 5` and all `U ∩ Light` have `W >= 8`, some has `W = 8`, and all `Light \ U` have `W >= 7`
- `H4`: `6 <= |P|` and all `U ∩ Light` have `W >= 8`, some has `W = 8`, and all `Light \ U` have `W >= 7`
-/

open Finset E19H43Core E19L1H1Core E19L1H1H2
open scoped Classical

namespace E19H2R1Pack

set_option maxHeartbeats 800000 in
lemma exists_pack (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hL3eq : (L.filter fun b => 3 ≤ b.card).card = 11)
    (hW12 : 12 ≤ ((L.filter fun b => 3 ≤ b.card).biUnion id).card)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (hno3 : ¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
      b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
      Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃)
    (hno6 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (h7 : ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hPne : (univ.filter fun v : Fin 13 =>
      2 * (L.filter fun b => b.card = 4 ∧ v ∈ b).card +
      (L.filter fun b => b.card = 3 ∧ v ∈ b).card ≤ 3).Nonempty) :
    let L3 := L.filter fun b => 3 ≤ b.card
    let P := univ.filter fun v : Fin 13 =>
      2 * (L.filter fun b => b.card = 4 ∧ v ∈ b).card +
      (L.filter fun b => b.card = 3 ∧ v ∈ b).card ≤ 3
    ∃ x : (↑L3 → Fin 7) × Fin 13 × Finset (Fin 13) × (Fin 7 → Finset (Fin 13)),
      let c3 := x.1
      let s := x.2.1
      let F := x.2.2.1
      let A := x.2.2.2
      let S : Fin 7 → Finset (Fin 13) := fun c => (L3.attach.filter fun X => c3 X = c).biUnion fun X => X.1
      let a : Fin 7 → ℕ := fun c => (L3.attach.filter fun X => c3 X = c ∧ X.1.card = 4).card
      let b : Fin 7 → ℕ := fun c => (L3.attach.filter fun X => c3 X = c ∧ X.1.card = 3).card
      let w : Fin 7 → ℕ := fun c => (S c).card
      let need : Fin 13 → ℕ := fun v => if v ∈ P then
        (if v ∈ F then (L.filter fun e => e.card = 2 ∧ v ∈ e).card - 6 else (L.filter fun e => e.card = 2 ∧ v ∈ e).card - 5) else 0
      let avail : Fin 13 → Fin 7 → ℕ := fun v c => ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card
      (L.filter fun e => e.card = 3).card = 6 ∧
      (∀ X Y : ↑L3, X ≠ Y → (X.1 ∩ Y.1).Nonempty → c3 X ≠ c3 Y) ∧
      (∀ c, w c = 4 * a c + 3 * b c) ∧
      (∀ c, (L3.attach.filter fun X => c3 X = c).card = a c + b c) ∧
      (∀ c, a c ≤ 2) ∧
      (∑ c : Fin 7, a c = 5) ∧
      (∑ c : Fin 7, b c = 6) ∧
      (∀ c, 3 ≤ w c) ∧
      (∀ c₁ c₂ : Fin 7, c₁ ≠ c₂ → (S c₁ ∩ S c₂).Nonempty) ∧
      (∀ (c₁ c₂ : Fin 7) (X : ↑L3), c3 X = c₁ → w c₂ + X.1.card < w c₁ → (X.1 ∩ S c₂).Nonempty) ∧
      (∀ c, w c ≤ 4 → (L3.attach.filter fun X => c3 X = c).card = 1) ∧
      s ∈ F ∧ F ⊆ P ∧
      (∃ (center : Fin 13) (I : Finset (Fin 13)),
        F ⊆ insert center I ∧
        (∀ v ∈ I, 2 ≤ 2 * (L.filter fun e => e.card = 4 ∧ v ∈ e).card + (L.filter fun e => e.card = 3 ∧ v ∈ e).card) ∧
        (∀ e ∈ L.filter fun e => e.card = 2, ¬ (e ⊆ I))) ∧
      (∀ v ∈ P, (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ (L.filter fun e => e.card = 2 ∧ s ∈ e).card) ∧
      (4 ≤ P.card → 2 ≤ F.card) ∧
      ((∃ u ∈ P.erase s, 2 ≤ 2 * (L.filter fun e => e.card = 4 ∧ u ∈ e).card +
          (L.filter fun e => e.card = 3 ∧ u ∈ e).card) → 2 ≤ F.card) ∧
      (∀ e ∈ L3, 2 ≤ (e ∩ (P.filter fun v => 2 ≤ 2 * (L.filter fun y => y.card = 4 ∧ v ∈ y).card +
          (L.filter fun y => y.card = 3 ∧ v ∈ y).card)).card →
        F.card = P.card ∨ (e ∩ (P.filter fun v => 2 ≤ 2 * (L.filter fun y => y.card = 4 ∧ v ∈ y).card +
          (L.filter fun y => y.card = 3 ∧ v ∈ y).card)).card + 1 ≤ F.card) ∧
      (∀ e ∈ L.filter fun y => y.card = 4, 2 ≤ (e ∩ P).card → F.card = P.card ∨ (e ∩ P).card + 1 ≤ F.card) ∧
      (∀ c, A c ⊆ P) ∧
      (∀ c, ∀ v ∈ A c, v ∉ S c ∧ 1 ≤ avail v c) ∧
      (∀ v ∈ P, (univ.filter fun c : Fin 7 => v ∈ A c).card = need v) ∧
      (∀ c₁ c₂ : Fin 7, ∀ v ∈ A c₁, v ∉ S c₂ → v ∉ A c₂ → 1 ≤ avail v c₂ →
        (w c₁ + (A c₁).card ≤ w c₂ + (A c₂).card + 1) ∧
        (6 ≤ w c₁ → w c₂ ≤ 4 → w c₁ + (A c₁).card ≤ w c₂ + (A c₂).card) ∧
        (w c₁ ≤ 4 → w c₂ ≤ 4 → w c₁ + (A c₁).card = w c₂ + (A c₂).card + 1 → v ∉ F →
          w c₁ + (A c₁ \ F).card ≤ w c₂ + (A c₂ \ F).card + 1)) ∧
      (∀ c₁ c₂ : Fin 7, w c₁ ≤ 4 → w c₂ ≤ 4 →
        ∀ v ∈ A c₁, v ∉ F → v ∉ S c₂ → v ∉ A c₂ → 1 ≤ avail v c₂ →
        ∀ f ∈ A c₂, f ∈ F → f ∉ S c₁ → f ∉ A c₁ → 1 ≤ avail f c₁ →
        w c₁ + (A c₁ \ F).card ≤ w c₂ + (A c₂ \ F).card + 1) := by
  intro L3 P
  change L3.card = 11 at hL3eq
  have hL3lo : 7 ≤ L3.card := by omega
  have hL3hi : L3.card ≤ 11 := by omega
  obtain ⟨c3, hc3_prop, hw_ab, hcnt_ab, ha_le2, hsum_a, hsum_b, _, hw_ge3, hinter_all, hw2min, hlight_sing⟩ :=
    exists_w2min_col7 L hb4 hn4 hL3lo hL3hi hno3 hno6 h7
  have hn3_eq : (L.filter fun b => b.card = 3).card = 6 := by
    have hu : (L.filter fun b => b.card = 4) ∪ (L.filter fun b => b.card = 3) = L3 := by
      ext b; simp only [L3, mem_union, mem_filter]; constructor
      · rintro (⟨h, h4⟩ | ⟨h, h3⟩) <;> exact ⟨h, by omega⟩
      · rintro ⟨h, h3⟩; have := hb4 b h; by_cases h4 : b.card = 4; exact Or.inl ⟨h, h4⟩; exact Or.inr ⟨h, by omega⟩
    have hd : Disjoint (L.filter fun b => b.card = 4) (L.filter fun b => b.card = 3) :=
      disjoint_left.mpr fun b h4 h3 => by have := (mem_filter.mp h4).2; have := (mem_filter.mp h3).2; omega
    have hcard : (L.filter fun b => b.card = 4).card + (L.filter fun b => b.card = 3).card = L3.card := by
      rw [← card_union_of_disjoint hd, hu]
    omega
  let S : Fin 7 → Finset (Fin 13) := fun c => (L3.attach.filter fun X => c3 X = c).biUnion fun X => X.1
  let a : Fin 7 → ℕ := fun c => (L3.attach.filter fun X => c3 X = c ∧ X.1.card = 4).card
  let b : Fin 7 → ℕ := fun c => (L3.attach.filter fun X => c3 X = c ∧ X.1.card = 3).card
  let d2 : Fin 13 → ℕ := fun v => (L.filter fun e => e.card = 2 ∧ v ∈ e).card
  obtain ⟨s, center, I, F, hsF, hFsub, hF_in, hI2, hI_indep, hsmax, hF_ge2, hF_q2, _hF_blk3_le, hF_blk3, hF_blk⟩ :=
    exists_star_F_h2 L hsize hlin hcov hb4 hn4 hPne
  let need : Fin 13 → ℕ := fun v => if v ∈ P then (if v ∈ F then d2 v - 6 else d2 v - 5) else 0
  have hfeas := sched_feasible_h2 L hsize hlin hcov hW12 hb4 hn4 (by omega) (by omega)
    c3 hc3_prop hinter_all hlight_sing a b (fun _ => rfl) (fun _ => rfl) hw_ab hcnt_ab ha_le2 hsum_a hsum_b hw_ge3 s F hsF hsmax
  obtain ⟨A, hAsub, hAval, hAdeg, hmove, hswap2⟩ := exists_lex_schedule_k7 L S P F need hfeas
  exact ⟨(c3, s, F, A), hn3_eq, hc3_prop, hw_ab, hcnt_ab, ha_le2, hsum_a, hsum_b.trans hn3_eq, hw_ge3,
    hinter_all, hw2min, hlight_sing, hsF, hFsub, ⟨center, I, hF_in, hI2, hI_indep⟩,
    hsmax, hF_ge2, hF_q2, hF_blk3, hF_blk, hAsub, hAval, hAdeg, hmove, hswap2⟩

end E19H2R1Pack

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ #b
  let P := univ.filter fun v : Fin 13 => 2 * #(L.filter fun b => #b = 4 ∧ v ∈ b) + #(L.filter fun b => #b = 3 ∧ v ∈ b) ≤ 3
  ∀ (h1 : ∀ a ∈ L, 2 ≤ #a) (h2 : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1)
    (h3 : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) (h4 : #L3 = 11) (h5 : 12 ≤ #(L3.biUnion id))
    (h6 : ∀ b ∈ L, #b ≤ 4) (h7 : #(L.filter fun b => #b = 4) = 5)
    (h8 : ¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L, #b₁ = 4 ∧ #b₂ = 4 ∧ #b₃ = 4 ∧ Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃)
    (h9 : ¬ ∃ c : ↑L3 → Fin 6, ∀ X Y, X ≠ Y → (X.1 ∩ Y.1).Nonempty → c X ≠ c Y)
    (h0 : ∃ c : ↑L3 → Fin 7, ∀ X Y, X ≠ Y → (X.1 ∩ Y.1).Nonempty → c X ≠ c Y) (hP : P.Nonempty) (U : Finset (Fin 7)),
  let x := (E19H2R1Pack.exists_pack L h1 h2 h3 h4 h5 h6 h7 h8 h9 h0 hP).choose
  let S := fun c : Fin 7 => (L3.attach.filter fun X => x.1 X = c).biUnion fun X => X.1
  let w := fun c : Fin 7 => #(S c)
  let A := x.2.2.2
  let Lt := univ.filter fun c => w c ≤ 4
  let av := fun v c => #((L.filter fun e => #e = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c))
  let pA := fun c v => #(U.filter fun c' => c' ≠ c ∧ v ∈ A c')
  let ls := fun c v => min #(U.filter fun c' => c' ≠ c ∧ v ∉ S c') (pA c v)
  U ⊆ univ.filter (fun c => (A c).Nonempty) → U.Nonempty → (4 ≤ #P ∧ (U ⊆ univ.filter (fun c => 6 ≤ w c) ∨ ((U ∩ Lt).Nonempty ∧ ∀ c ∈ U ∩ Lt, 9 ≤ w c + #(A c)))) →
  ∃ c ∈ U, (∀ k : ℕ, #((A c).filter fun v => av v c - ls c v ≤ k) ≤ k) ∨
    (w c = 11 ∧ ∀ v ∈ A c, 1 + ls c v ≤ av v c) ∨
    (w c ≤ 4 ∧ #(A c) = 4 ∧ (∀ v ∈ A c, #(L.filter fun b => 3 ≤ #b ∧ v ∈ b) ≤ 2) ∧
      (∀ v ∈ A c, 2 + ls c v ≤ av v c) ∧ 3 ≤ #((A c).filter fun v => 3 + ls c v ≤ av v c) ∧ 3 ≤ #((A c).filter fun v => pA c v = 0)) ∨
    (w c = 3 ∧ #(A c) = 5 ∧ (∀ v ∈ A c, #(L.filter fun b => 3 ≤ #b ∧ v ∈ b) ≤ 2) ∧
      (∀ v ∈ A c, 4 + ls c v ≤ av v c) ∧ ∀ v ∈ A c, pA c v = 0)

def H2 : Prop :=
  ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ #b
  let P := univ.filter fun v : Fin 13 => 2 * #(L.filter fun b => #b = 4 ∧ v ∈ b) + #(L.filter fun b => #b = 3 ∧ v ∈ b) ≤ 3
  ∀ (h1 : ∀ a ∈ L, 2 ≤ #a) (h2 : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1)
    (h3 : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) (h4 : #L3 = 11) (h5 : 12 ≤ #(L3.biUnion id))
    (h6 : ∀ b ∈ L, #b ≤ 4) (h7 : #(L.filter fun b => #b = 4) = 5)
    (h8 : ¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L, #b₁ = 4 ∧ #b₂ = 4 ∧ #b₃ = 4 ∧ Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃)
    (h9 : ¬ ∃ c : ↑L3 → Fin 6, ∀ X Y, X ≠ Y → (X.1 ∩ Y.1).Nonempty → c X ≠ c Y)
    (h0 : ∃ c : ↑L3 → Fin 7, ∀ X Y, X ≠ Y → (X.1 ∩ Y.1).Nonempty → c X ≠ c Y) (hP : P.Nonempty) (U : Finset (Fin 7)),
  let x := (E19H2R1Pack.exists_pack L h1 h2 h3 h4 h5 h6 h7 h8 h9 h0 hP).choose
  let S := fun c : Fin 7 => (L3.attach.filter fun X => x.1 X = c).biUnion fun X => X.1
  let w := fun c : Fin 7 => #(S c)
  let A := x.2.2.2
  let Lt := univ.filter fun c => w c ≤ 4
  let av := fun v c => #((L.filter fun e => #e = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c))
  let pA := fun c v => #(U.filter fun c' => c' ≠ c ∧ v ∈ A c')
  let ls := fun c v => min #(U.filter fun c' => c' ≠ c ∧ v ∉ S c') (pA c v)
  U ⊆ univ.filter (fun c => (A c).Nonempty) → U.Nonempty → (#P ≤ 3 ∨ (4 ≤ #P ∧ ((∃ c ∈ U ∩ Lt, w c + #(A c) = 7) ∨ (∃ c0 ∈ U ∩ Lt, w c0 + #(A c0) = 8 ∧ ∃ cL ∈ Lt, cL ∉ U ∧ w cL + #(A cL) ≤ 6)))) →
  ∃ c ∈ U, (∀ k : ℕ, #((A c).filter fun v => av v c - ls c v ≤ k) ≤ k) ∨
    (w c = 11 ∧ ∀ v ∈ A c, 1 + ls c v ≤ av v c) ∨
    (w c ≤ 4 ∧ #(A c) = 4 ∧ (∀ v ∈ A c, #(L.filter fun b => 3 ≤ #b ∧ v ∈ b) ≤ 2) ∧
      (∀ v ∈ A c, 2 + ls c v ≤ av v c) ∧ 3 ≤ #((A c).filter fun v => 3 + ls c v ≤ av v c) ∧ 3 ≤ #((A c).filter fun v => pA c v = 0)) ∨
    (w c = 3 ∧ #(A c) = 5 ∧ (∀ v ∈ A c, #(L.filter fun b => 3 ≤ #b ∧ v ∈ b) ≤ 2) ∧
      (∀ v ∈ A c, 4 + ls c v ≤ av v c) ∧ ∀ v ∈ A c, pA c v = 0)

def H3 : Prop :=
  ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ #b
  let P := univ.filter fun v : Fin 13 => 2 * #(L.filter fun b => #b = 4 ∧ v ∈ b) + #(L.filter fun b => #b = 3 ∧ v ∈ b) ≤ 3
  ∀ (h1 : ∀ a ∈ L, 2 ≤ #a) (h2 : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1)
    (h3 : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) (h4 : #L3 = 11) (h5 : 12 ≤ #(L3.biUnion id))
    (h6 : ∀ b ∈ L, #b ≤ 4) (h7 : #(L.filter fun b => #b = 4) = 5)
    (h8 : ¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L, #b₁ = 4 ∧ #b₂ = 4 ∧ #b₃ = 4 ∧ Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃)
    (h9 : ¬ ∃ c : ↑L3 → Fin 6, ∀ X Y, X ≠ Y → (X.1 ∩ Y.1).Nonempty → c X ≠ c Y)
    (h0 : ∃ c : ↑L3 → Fin 7, ∀ X Y, X ≠ Y → (X.1 ∩ Y.1).Nonempty → c X ≠ c Y) (hP : P.Nonempty) (U : Finset (Fin 7)),
  let x := (E19H2R1Pack.exists_pack L h1 h2 h3 h4 h5 h6 h7 h8 h9 h0 hP).choose
  let S := fun c : Fin 7 => (L3.attach.filter fun X => x.1 X = c).biUnion fun X => X.1
  let w := fun c : Fin 7 => #(S c)
  let A := x.2.2.2
  let Lt := univ.filter fun c => w c ≤ 4
  let av := fun v c => #((L.filter fun e => #e = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c))
  let pA := fun c v => #(U.filter fun c' => c' ≠ c ∧ v ∈ A c')
  let ls := fun c v => min #(U.filter fun c' => c' ≠ c ∧ v ∉ S c') (pA c v)
  U ⊆ univ.filter (fun c => (A c).Nonempty) → U.Nonempty → (4 ≤ #P ∧ #P ≤ 5 ∧ (∀ c ∈ U ∩ Lt, 8 ≤ w c + #(A c)) ∧ (∃ c0 ∈ U ∩ Lt, w c0 + #(A c0) = 8) ∧ (∀ c ∈ Lt, c ∉ U → 7 ≤ w c + #(A c))) →
  ∃ c ∈ U, (∀ k : ℕ, #((A c).filter fun v => av v c - ls c v ≤ k) ≤ k) ∨
    (w c = 11 ∧ ∀ v ∈ A c, 1 + ls c v ≤ av v c) ∨
    (w c ≤ 4 ∧ #(A c) = 4 ∧ (∀ v ∈ A c, #(L.filter fun b => 3 ≤ #b ∧ v ∈ b) ≤ 2) ∧
      (∀ v ∈ A c, 2 + ls c v ≤ av v c) ∧ 3 ≤ #((A c).filter fun v => 3 + ls c v ≤ av v c) ∧ 3 ≤ #((A c).filter fun v => pA c v = 0)) ∨
    (w c = 3 ∧ #(A c) = 5 ∧ (∀ v ∈ A c, #(L.filter fun b => 3 ≤ #b ∧ v ∈ b) ≤ 2) ∧
      (∀ v ∈ A c, 4 + ls c v ≤ av v c) ∧ ∀ v ∈ A c, pA c v = 0)

def H4 : Prop :=
  ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ #b
  let P := univ.filter fun v : Fin 13 => 2 * #(L.filter fun b => #b = 4 ∧ v ∈ b) + #(L.filter fun b => #b = 3 ∧ v ∈ b) ≤ 3
  ∀ (h1 : ∀ a ∈ L, 2 ≤ #a) (h2 : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1)
    (h3 : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) (h4 : #L3 = 11) (h5 : 12 ≤ #(L3.biUnion id))
    (h6 : ∀ b ∈ L, #b ≤ 4) (h7 : #(L.filter fun b => #b = 4) = 5)
    (h8 : ¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L, #b₁ = 4 ∧ #b₂ = 4 ∧ #b₃ = 4 ∧ Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃)
    (h9 : ¬ ∃ c : ↑L3 → Fin 6, ∀ X Y, X ≠ Y → (X.1 ∩ Y.1).Nonempty → c X ≠ c Y)
    (h0 : ∃ c : ↑L3 → Fin 7, ∀ X Y, X ≠ Y → (X.1 ∩ Y.1).Nonempty → c X ≠ c Y) (hP : P.Nonempty) (U : Finset (Fin 7)),
  let x := (E19H2R1Pack.exists_pack L h1 h2 h3 h4 h5 h6 h7 h8 h9 h0 hP).choose
  let S := fun c : Fin 7 => (L3.attach.filter fun X => x.1 X = c).biUnion fun X => X.1
  let w := fun c : Fin 7 => #(S c)
  let A := x.2.2.2
  let Lt := univ.filter fun c => w c ≤ 4
  let av := fun v c => #((L.filter fun e => #e = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c))
  let pA := fun c v => #(U.filter fun c' => c' ≠ c ∧ v ∈ A c')
  let ls := fun c v => min #(U.filter fun c' => c' ≠ c ∧ v ∉ S c') (pA c v)
  U ⊆ univ.filter (fun c => (A c).Nonempty) → U.Nonempty → (6 ≤ #P ∧ (∀ c ∈ U ∩ Lt, 8 ≤ w c + #(A c)) ∧ (∃ c0 ∈ U ∩ Lt, w c0 + #(A c0) = 8) ∧ (∀ c ∈ Lt, c ∉ U → 7 ≤ w c + #(A c))) →
  ∃ c ∈ U, (∀ k : ℕ, #((A c).filter fun v => av v c - ls c v ≤ k) ≤ k) ∨
    (w c = 11 ∧ ∀ v ∈ A c, 1 + ls c v ≤ av v c) ∨
    (w c ≤ 4 ∧ #(A c) = 4 ∧ (∀ v ∈ A c, #(L.filter fun b => 3 ≤ #b ∧ v ∈ b) ≤ 2) ∧
      (∀ v ∈ A c, 2 + ls c v ≤ av v c) ∧ 3 ≤ #((A c).filter fun v => 3 + ls c v ≤ av v c) ∧ 3 ≤ #((A c).filter fun v => pA c v = 0)) ∨
    (w c = 3 ∧ #(A c) = 5 ∧ (∀ v ∈ A c, #(L.filter fun b => 3 ≤ #b ∧ v ∈ b) ≤ 2) ∧
      (∀ v ∈ A c, 4 + ls c v ≤ av v c) ∧ ∀ v ∈ A c, pA c v = 0)

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 L L3 hsize hlin hcov hMcore hL3eq _hLlo _hLhi hW12 hb4 hn4 hno3 hno6 h7
  let d4 : Fin 13 → ℕ := fun v => (L.filter fun b => b.card = 4 ∧ v ∈ b).card
  let d3 : Fin 13 → ℕ := fun v => (L.filter fun b => b.card = 3 ∧ v ∈ b).card
  let d2 : Fin 13 → ℕ := fun v => (L.filter fun e => e.card = 2 ∧ v ∈ e).card
  let P : Finset (Fin 13) := univ.filter fun v : Fin 13 => 2 * d4 v + d3 v ≤ 3
  by_cases hPne : P.Nonempty
  swap
  · obtain ⟨c3, hc3_prop⟩ := h7
    exfalso
    exact close_of_star_precover_k7 L hsize hlin hcov hb4 hMcore c3 hc3_prop
      ∅ 0 ∅ (empty_subset _) (fun _ h => absurd h (notMem_empty _))
      (fun e he hsub => by have := hsize e (mem_filter.mp he).1; have := card_le_card hsub; rw [card_empty] at this; omega)
      (fun _ => ∅) (fun _ => empty_subset _) (fun _ _ h => absurd h (notMem_empty _))
      (fun _ _ h => absurd h (notMem_empty _)) (fun _ _ _ => disjoint_empty_left _)
      (fun _ h => absurd h (notMem_empty _))
      (fun v hv _ => absurd (⟨v, mem_filter.mpr ⟨mem_univ v, hv⟩⟩ : P.Nonempty) hPne)
  have hpack := E19H2R1Pack.exists_pack L hsize hlin hcov hL3eq hW12 hb4 hn4 hno3 hno6 h7 hPne
  let x := hpack.choose
  obtain ⟨hn3_eq, hc3_prop, hw_ab, hcnt_ab, ha_le2, hsum_a, hsum_b, hw_ge3,
    hinter_all, hw2min, hlight_sing, hsF, hFsub, ⟨center, I, hF_in, hI2, hI_indep⟩,
    hsmax, hF_ge2, hF_q2, hF_blk3, hF_blk, hAsub, hAval, hAdeg, hmove, hswap2⟩ := hpack.choose_spec
  let c3 := x.1
  let s := x.2.1
  let F := x.2.2.1
  let A := x.2.2.2
  let S : Fin 7 → Finset (Fin 13) := fun c => (L3.attach.filter fun X => c3 X = c).biUnion fun X => X.1
  let w : Fin 7 → ℕ := fun c => (S c).card
  let need : Fin 13 → ℕ := fun v => if v ∈ P then (if v ∈ F then d2 v - 6 else d2 v - 5) else 0
  have hprof := profile_bounds_h2 hw_ab ha_le2 hsum_a hsum_b (by omega) (by omega) hw_ge3
  have hw_split : ∀ c, w c ≤ 4 ∨ 6 ≤ w c := hprof.2.1
  let avail : Fin 13 → Fin 7 → ℕ := fun v c => ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card
  let pastA : Finset (Fin 7) → Fin 7 → Fin 13 → ℕ := fun U c v => (U.filter fun c' => c' ≠ c ∧ v ∈ A c').card
  let prevFree : Finset (Fin 7) → Fin 7 → Fin 13 → ℕ := fun U c v => (U.filter fun c' => c' ≠ c ∧ v ∉ S c').card
  let loss : Finset (Fin 7) → Fin 7 → Fin 13 → ℕ := fun U c v => min (prevFree U c v) (pastA U c v)
  let score : Finset (Fin 7) → Fin 7 → Fin 13 → ℕ := fun U c v => avail v c - loss U c v
  let CanLast : Finset (Fin 7) → Fin 7 → Prop := fun U c =>
    (∀ k : ℕ, ((A c).filter fun v => score U c v ≤ k).card ≤ k) ∨
    (w c = 11 ∧ ∀ v ∈ A c, 1 + loss U c v ≤ avail v c) ∨
    (w c ≤ 4 ∧ (A c).card = 4 ∧
      (∀ v ∈ A c, (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card ≤ 2) ∧
      (∀ v ∈ A c, 2 + loss U c v ≤ avail v c) ∧
      3 ≤ ((A c).filter fun v => 3 + loss U c v ≤ avail v c).card ∧
      3 ≤ ((A c).filter fun v => pastA U c v = 0).card) ∨
    (w c = 3 ∧ (A c).card = 5 ∧
      (∀ v ∈ A c, (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card ≤ 2) ∧
      (∀ v ∈ A c, 4 + loss U c v ≤ avail v c) ∧
      ∀ v ∈ A c, pastA U c v = 0)
  have hpeel : ∀ U : Finset (Fin 7), U.Nonempty → ∃ c ∈ U, CanLast U c := fun U hUne => by
    by_cases hAct : U ⊆ univ.filter (fun c => (A c).Nonempty)
    swap
    · rw [subset_iff] at hAct; push Not at hAct
      obtain ⟨c, hcU, hcNA⟩ := hAct
      have hAe : A c = ∅ := by
        by_contra hne; exact hcNA (mem_filter.mpr ⟨mem_univ c, nonempty_iff_ne_empty.mpr hne⟩)
      exact ⟨c, hcU, Or.inl fun k => by rw [hAe, filter_empty, card_empty]; exact Nat.zero_le k⟩
    by_cases hW6 : ∃ c ∈ U, w c + (A c).card ≤ 6
    · obtain ⟨c, hcU, hWc6⟩ := hW6
      refine ⟨c, hcU, Or.inl fun k => ?_⟩
      by_cases hkr : (A c).card ≤ k
      · exact (card_le_card (filter_subset _ _)).trans hkr
      · have h0 : ((A c).filter fun v => score U c v ≤ k).card = 0 := by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]
          intro v hv
          have hvA : v ∈ A c := (mem_filter.mp hv).1
          have hle_k : score U c v ≤ k := (mem_filter.mp hv).2
          have hvP : v ∈ P := hAsub c hvA
          have hvS : v ∉ S c := (hAval c v hvA).1
          have hav := avail_ge_with_multibonus L hlin v (S c) hvS
          have hd12 : d2 v + 3 * d4 v + 2 * d3 v = 12 := by convert deg_eq_12_gen L hsize hlin hcov hb4 v
          have hq3 : 2 * d4 v + d3 v ≤ 3 := (mem_filter.mp hvP).2
          have hd6 : 6 ≤ d2 v := by omega
          have hpa_le : pastA U c v + 1 ≤ need v := by
            have htot := hAdeg v hvP
            have hsub : insert c (U.filter fun c' => c' ≠ c ∧ v ∈ A c') ⊆ univ.filter fun c' : Fin 7 => v ∈ A c' := by
              intro c' hc'
              rcases mem_insert.mp hc' with hEq | h'
              · exact mem_filter.mpr ⟨mem_univ c', hEq ▸ hvA⟩
              · exact mem_filter.mpr ⟨mem_univ c', (mem_filter.mp h').2.2⟩
            have hnot : c ∉ U.filter fun c' => c' ≠ c ∧ v ∈ A c' := by simp
            have hc := card_le_card hsub; rw [card_insert_of_notMem hnot, htot] at hc; exact hc
          have hloss_le : loss U c v ≤ pastA U c v := min_le_right _ _
          have hnd_le : need v ≤ d2 v - 5 := by dsimp only [need]; rw [if_pos hvP]; split_ifs <;> omega
          have hsc : (A c).card ≤ score U c v := by dsimp only [score, avail, w, d2] at *; omega
          omega
        omega
    push Not at hW6
    by_cases hP3 : P.card ≤ 3
    · exact h2 L hsize hlin hcov hL3eq hW12 hb4 hn4 hno3 hno6 h7 hPne U hAct hUne (Or.inl hP3)
    have hP4 : 4 ≤ P.card := by omega
    by_cases hUH : U ⊆ univ.filter fun c => 6 ≤ w c
    · exact h1 L hsize hlin hcov hL3eq hW12 hb4 hn4 hno3 hno6 h7 hPne U hAct hUne ⟨hP4, Or.inl hUH⟩
    have hULne : (U ∩ univ.filter fun c => w c ≤ 4).Nonempty := by
      rw [subset_iff] at hUH; push Not at hUH
      obtain ⟨c, hcU, hcNH⟩ := hUH
      have hw4 : w c ≤ 4 := by
        rcases hw_split c with h4 | h6
        · exact h4
        · exact absurd (mem_filter.mpr ⟨mem_univ c, h6⟩) hcNH
      exact ⟨c, mem_inter.mpr ⟨hcU, mem_filter.mpr ⟨mem_univ c, hw4⟩⟩⟩
    by_cases hex7 : ∃ c ∈ U ∩ univ.filter (fun c => w c ≤ 4), w c + (A c).card = 7
    · exact h2 L hsize hlin hcov hL3eq hW12 hb4 hn4 hno3 hno6 h7 hPne U hAct hUne (Or.inr ⟨hP4, Or.inl hex7⟩)
    push Not at hex7
    have hall8L : ∀ c ∈ U ∩ univ.filter (fun c => w c ≤ 4), 8 ≤ w c + (A c).card := fun c hc => by
      have h7w := hW6 c (mem_inter.mp hc).1; have hne := hex7 c hc; omega
    by_cases hex8 : ∃ c0 ∈ U ∩ univ.filter (fun c => w c ≤ 4), w c0 + (A c0).card = 8
    · by_cases hK1 : ∃ cL ∈ univ.filter (fun c => w c ≤ 4), cL ∉ U ∧ w cL + (A cL).card ≤ 6
      · obtain ⟨c0, hc0, hW8⟩ := hex8
        exact h2 L hsize hlin hcov hL3eq hW12 hb4 hn4 hno3 hno6 h7 hPne U hAct hUne (Or.inr ⟨hP4, Or.inr ⟨c0, hc0, hW8, hK1⟩⟩)
      · push Not at hK1
        by_cases hP5 : P.card ≤ 5
        · exact h3 L hsize hlin hcov hL3eq hW12 hb4 hn4 hno3 hno6 h7 hPne U hAct hUne ⟨hP4, hP5, hall8L, hex8, hK1⟩
        · exact h4 L hsize hlin hcov hL3eq hW12 hb4 hn4 hno3 hno6 h7 hPne U hAct hUne ⟨by change 6 ≤ P.card; omega, hall8L, hex8, hK1⟩
    · push Not at hex8
      have hall9 : ∀ c ∈ U ∩ univ.filter (fun c => w c ≤ 4), 9 ≤ w c + (A c).card := fun c hc => by
        have h8w := hall8L c hc; have hne := hex8 c hc; omega
      exact h1 L hsize hlin hcov hL3eq hW12 hb4 hn4 hno3 hno6 h7 hPne U hAct hUne ⟨hP4, Or.inr ⟨hULne, hall9⟩⟩
  obtain ⟨ord, hord⟩ := exists_peel_order CanLast hpeel
  have hA_disjS : ∀ t : Fin 7, ∀ v ∈ A (ord t), v ∉ S (ord t) := fun t v hv => (hAval (ord t) v hv).1
  have hneed_cov : ∀ v : Fin 13, need v ≤ (univ.filter fun t : Fin 7 => v ∈ A (ord t)).card := fun v => by
    by_cases hvP : v ∈ P
    · have hbij : (univ.filter fun t : Fin 7 => v ∈ A (ord t)).card = (univ.filter fun c : Fin 7 => v ∈ A c).card :=
        card_bij (fun t _ => ord t)
          (fun t ht => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2⟩)
          (fun t1 _ t2 _ h => ord.injective h)
          (fun c hc => ⟨ord.symm c, mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hc).2⟩, ord.apply_symm_apply c⟩)
      rw [hbij, hAdeg v hvP]
    · dsimp only [need]; rw [if_neg hvP]; omega
  have hstep_ok : ∀ t : Fin 7,
      let pastA' (v : Fin 13) : ℕ := need v - 1 - (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ v ∈ A (ord t')).card
      let loss' (v : Fin 13) : ℕ := min (univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∉ S (ord t')).card (pastA' v)
      let av (v : Fin 13) : ℕ := ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (ord t))).card
      (∃ (r : ℕ) (f : Fin r → Fin 13),
        Function.Injective f ∧ A (ord t) = univ.image f ∧
        ∀ i : Fin r, (i.1 + 1) + loss' (f i) ≤ av (f i)) ∨
      ((S (ord t)).card = 11 ∧ ∀ v ∈ A (ord t), 1 + loss' v ≤ av v) ∨
      ((S (ord t)).card ≤ 4 ∧ (A (ord t)).card = 4 ∧
        (∀ v ∈ A (ord t), (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card ≤ 2) ∧
        (∀ v ∈ A (ord t), 2 + loss' v ≤ av v) ∧
        (3 ≤ ((A (ord t)).filter fun v => 3 + loss' v ≤ av v).card) ∧
        (3 ≤ ((A (ord t)).filter fun v => pastA' v = 0).card)) ∨
      ((S (ord t)).card = 3 ∧ (A (ord t)).card = 5 ∧
        (∀ v ∈ A (ord t), (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card ≤ 2) ∧
        (∀ v ∈ A (ord t), 4 + loss' v ≤ av v) ∧
        (∀ v ∈ A (ord t), pastA' v = 0)) := by
    intro t
    let Ut : Finset (Fin 7) := univ.filter fun c => (ord.symm c).1 ≤ t.1
    have hctU : ord t ∈ Ut := mem_filter.mpr ⟨mem_univ _, by simp⟩
    have hpast_eq : ∀ v ∈ A (ord t),
        need v - 1 - (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ v ∈ A (ord t')).card = pastA Ut (ord t) v := fun v hv => by
      have hsav_eq : (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ v ∈ A (ord t')).card =
          (univ.filter fun c' : Fin 7 => c' ∉ Ut ∧ v ∈ A c').card :=
        card_bij (fun t' _ => ord t')
          (fun t' ht' => mem_filter.mpr ⟨mem_univ _, fun hU => by
            have := (mem_filter.mp hU).2; simp only [Equiv.symm_apply_apply] at this
            have := (mem_filter.mp ht').2.1; omega, (mem_filter.mp ht').2.2⟩)
          (fun t1 _ t2 _ h => ord.injective h)
          (fun c hc => ⟨ord.symm c, mem_filter.mpr ⟨mem_univ _, by
            have hnotU := (mem_filter.mp hc).2.1; simp only [Ut, mem_filter, mem_univ, true_and, not_le] at hnotU; exact hnotU,
            by simpa using (mem_filter.mp hc).2.2⟩, ord.apply_symm_apply c⟩)
      have hps : pastA Ut (ord t) v + 1 + (univ.filter fun c' : Fin 7 => c' ∉ Ut ∧ v ∈ A c').card = need v := by
        have hvP : v ∈ P := hAsub (ord t) hv
        have htot := hAdeg v hvP
        let S1 := Ut.filter fun c' => c' ≠ ord t ∧ v ∈ A c'
        let S2 := univ.filter fun c' => c' ∉ Ut ∧ v ∈ A c'
        have hu : (univ.filter fun c' : Fin 7 => v ∈ A c') = insert (ord t) (S1 ∪ S2) := by
          ext c'; simp only [S1, S2, mem_filter, mem_univ, true_and, mem_insert, mem_union]
          by_cases hEq : c' = ord t
          · subst hEq; simp [hv]
          · by_cases hU : c' ∈ Ut <;> simp [hEq, hU]
        have hc_not : ord t ∉ S1 ∪ S2 := by simp [S1, S2, hctU]
        have hd : Disjoint S1 S2 := disjoint_left.mpr fun c' ha hb => (mem_filter.mp hb).2.1 (mem_filter.mp ha).1
        rw [hu, card_insert_of_notMem hc_not, card_union_of_disjoint hd] at htot
        change S1.card + 1 + S2.card = need v
        change (S1.card + S2.card) + 1 = need v at htot
        omega
      rw [hsav_eq]; omega
    have hprev_eq : ∀ v : Fin 13,
        (univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∉ S (ord t')).card = prevFree Ut (ord t) v := fun v =>
      card_bij (fun t' _ => ord t')
        (fun t' ht' => mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by simp; have := (mem_filter.mp ht').2.1; omega⟩,
          fun hEq => by have := ord.injective hEq; have := (mem_filter.mp ht').2.1; omega, (mem_filter.mp ht').2.2⟩)
        (fun t1 _ t2 _ h => ord.injective h)
        (fun c hc => ⟨ord.symm c, mem_filter.mpr ⟨mem_univ _, by
          have hle := (mem_filter.mp (mem_filter.mp hc).1).2
          have hne := (mem_filter.mp hc).2.1
          have hne' : ord.symm c ≠ t := fun h => hne (by rw [← h, ord.apply_symm_apply])
          have hne_val : (ord.symm c).1 ≠ t.1 := fun h => hne' (Fin.ext h)
          omega, by simpa using (mem_filter.mp hc).2.2⟩, ord.apply_symm_apply c⟩)
    have hloss_eq : ∀ v ∈ A (ord t),
        min (univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∉ S (ord t')).card
          (need v - 1 - (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ v ∈ A (ord t')).card) = loss Ut (ord t) v := fun v hv => by
      rw [hprev_eq v, hpast_eq v hv]
    rcases hord t with h1c | h2c | h3c | h4c
    · left
      obtain ⟨r, f, hfinj, hfimg, hfsc⟩ := exists_staircase_enum (A (ord t)) (score Ut (ord t)) h1c
      refine ⟨r, f, hfinj, hfimg, fun i => ?_⟩
      have hfi : f i ∈ A (ord t) := hfimg.symm ▸ mem_image_of_mem f (mem_univ i)
      have hsc := hfsc i; dsimp only [score] at hsc
      dsimp only; rw [hloss_eq (f i) hfi]; change (i.1 + 1) + loss Ut (ord t) (f i) ≤ avail (f i) (ord t); omega
    · right; left
      refine ⟨h2c.1, fun v hv => ?_⟩
      dsimp only; rw [hloss_eq v hv]; exact h2c.2 v hv
    · right; right; left
      refine ⟨h3c.1, h3c.2.1, h3c.2.2.1, fun v hv => by dsimp only; rw [hloss_eq v hv]; exact h3c.2.2.2.1 v hv, ?_, ?_⟩
      · have hEq : (A (ord t)).filter (fun v => 3 + min (univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∉ S (ord t')).card
              (need v - 1 - (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ v ∈ A (ord t')).card) ≤
              ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (ord t))).card) =
            (A (ord t)).filter (fun v => 3 + loss Ut (ord t) v ≤ avail v (ord t)) := by
          ext v; simp only [mem_filter]; exact and_congr_right fun hv => by rw [hloss_eq v hv]
        rw [hEq]; exact h3c.2.2.2.2.1
      · have hEq : (A (ord t)).filter (fun v => need v - 1 - (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ v ∈ A (ord t')).card = 0) =
            (A (ord t)).filter (fun v => pastA Ut (ord t) v = 0) := by
          ext v; simp only [mem_filter]; exact and_congr_right fun hv => by rw [hpast_eq v hv]
        rw [hEq]; exact h3c.2.2.2.2.2
    · right; right; right
      refine ⟨h4c.1, h4c.2.1, h4c.2.2.1, fun v hv => by dsimp only; rw [hloss_eq v hv]; exact h4c.2.2.2.1 v hv,
        fun v hv => by dsimp only; rw [hpast_eq v hv]; exact h4c.2.2.2.2 v hv⟩
  obtain ⟨N0, hN0_sub, hN0_match, hN0_disjS, hN0_pdisj, hN0_cov⟩ :=
    build_precover_dynamic_future_tutte L hsize hlin hcov hb4 S ord ord.injective need (fun t => A (ord t)) hA_disjS hneed_cov hstep_ok
  exfalso
  exact close_of_star_precover_k7 L hsize hlin hcov hb4 hMcore c3 hc3_prop I center F hF_in hI2 hI_indep
    N0 hN0_sub hN0_match
    (fun A_blk e he => by
      have hsub : A_blk.1 ⊆ S (c3 A_blk) := fun v hv =>
        mem_biUnion.mpr ⟨A_blk, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hv⟩
      exact (hN0_disjS (c3 A_blk) e he).symm.mono_left hsub)
    hN0_pdisj
    (fun v hvF => by
      have hvP : v ∈ P := hFsub hvF
      have hcov_v := hN0_cov v; dsimp only [need] at hcov_v; rw [if_pos hvP, if_pos hvF] at hcov_v
      have hsd := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ v ∈ e) (univ.biUnion N0)
      change d2 v - 6 ≤ _ at hcov_v; change _ + _ = d2 v at hsd; omega)
    (fun v hvq hvnF => by
      have hvP : v ∈ P := mem_filter.mpr ⟨mem_univ v, hvq⟩
      have hcov_v := hN0_cov v; dsimp only [need] at hcov_v; rw [if_pos hvP, if_neg hvnF] at hcov_v
      have hsd := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ v ∈ e) (univ.biUnion N0)
      change d2 v - 5 ≤ _ at hcov_v; change _ + _ = d2 v at hsd; omega)

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
