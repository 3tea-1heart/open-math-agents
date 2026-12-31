import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1` (`n = 13`, `n_4 = 5`, `|L_3| = 10`, `5 ≤ |P|`)

Splits `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2` by a `∑ w_c^2`-minimal proper 6-coloring of `L_3`:
- `H1`: `3 ≤ |Light|`;
- `H2`: `|Light| ≤ 2` and `∃ c, w c ≤ 3` (hence `|Light| = 2, w 5 = 3`);
- `H3`: `|Light| ≤ 2` and `∀ c, 4 ≤ w c` (hence `|Light| = 2, w 5 = 4`).
-/

section

open Finset
open scoped Classical

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-- `H1`: A `∑ w_c^2`-minimal proper 6-coloring of `L_3` has `3 ≤ |Light|`. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  L3.card = 10 → 33 ≤ L.card → L.card ≤ 49 →
  12 ≤ (L3.biUnion id).card → (∀ b ∈ L, b.card ≤ 4) →
  (L.filter fun b => b.card = 4).card = 5 →
  (¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
    b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
    Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃) →
  (∃ c3 : ↑L3 → Fin 6,
    (∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ col : ↑L3 → Fin 6, (∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → col A ≠ col B) →
      ∑ c : Fin 6, ((L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1).card ^ 2 ≤
      ∑ c : Fin 6, ((L3.attach.filter fun A => col A = c).biUnion fun A => A.1).card ^ 2) ∧
    3 ≤ (Finset.univ.filter fun c : Fin 6 =>
      ((L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1).card ≤ 4).card) →
  5 ≤ (Finset.univ.filter fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).card →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- `H2`: A `∑ w_c^2`-minimal proper 6-coloring of `L_3` has `|Light| ≤ 2` and `∃ c, w c ≤ 3`. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  L3.card = 10 → 33 ≤ L.card → L.card ≤ 49 →
  12 ≤ (L3.biUnion id).card → (∀ b ∈ L, b.card ≤ 4) →
  (L.filter fun b => b.card = 4).card = 5 →
  (¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
    b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
    Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃) →
  (∃ c3 : ↑L3 → Fin 6,
    (∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ col : ↑L3 → Fin 6, (∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → col A ≠ col B) →
      ∑ c : Fin 6, ((L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1).card ^ 2 ≤
      ∑ c : Fin 6, ((L3.attach.filter fun A => col A = c).biUnion fun A => A.1).card ^ 2) ∧
    (Finset.univ.filter fun c : Fin 6 =>
      ((L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1).card ≤ 4).card ≤ 2 ∧
    ∃ c : Fin 6, ((L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1).card ≤ 3) →
  5 ≤ (Finset.univ.filter fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).card →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- `H3`: A `∑ w_c^2`-minimal proper 6-coloring of `L_3` has `|Light| ≤ 2` and `∀ c, 4 ≤ w c`. -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  L3.card = 10 → 33 ≤ L.card → L.card ≤ 49 →
  12 ≤ (L3.biUnion id).card → (∀ b ∈ L, b.card ≤ 4) →
  (L.filter fun b => b.card = 4).card = 5 →
  (¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
    b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
    Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃) →
  (∃ c3 : ↑L3 → Fin 6,
    (∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ col : ↑L3 → Fin 6, (∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → col A ≠ col B) →
      ∑ c : Fin 6, ((L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1).card ^ 2 ≤
      ∑ c : Fin 6, ((L3.attach.filter fun A => col A = c).biUnion fun A => A.1).card ^ 2) ∧
    (Finset.univ.filter fun c : Fin 6 =>
      ((L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1).card ≤ 4).card ≤ 2 ∧
    ∀ c : Fin 6, 4 ≤ ((L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1).card) →
  5 ≤ (Finset.univ.filter fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).card →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 L L3 hsize hlin hcov hMcore hL3 hLlo hLhi hW12 hb4 hn4 hno3 h6 hP5
  let valid : Finset (↑L3 → Fin 6) :=
    Finset.univ.filter fun col => ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → col A ≠ col B
  have hvalid_ne : valid.Nonempty := by
    obtain ⟨c0, hc0⟩ := h6
    exact ⟨c0, mem_filter.mpr ⟨mem_univ c0, hc0⟩⟩
  obtain ⟨c3, hc3_mem, hc3_min⟩ := valid.exists_min_image
    (fun col => ∑ c : Fin 6, ((L3.attach.filter fun A => col A = c).biUnion fun A => A.1).card ^ 2)
    hvalid_ne
  have hc3_prop : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B :=
    (mem_filter.mp hc3_mem).2
  have hc3_w2 : ∀ col : ↑L3 → Fin 6,
      (∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → col A ≠ col B) →
      ∑ c : Fin 6, ((L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1).card ^ 2 ≤
      ∑ c : Fin 6, ((L3.attach.filter fun A => col A = c).biUnion fun A => A.1).card ^ 2 :=
    fun col hcol => hc3_min col (mem_filter.mpr ⟨mem_univ col, hcol⟩)
  by_cases hL3ge : 3 ≤ (Finset.univ.filter fun c : Fin 6 =>
      ((L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1).card ≤ 4).card
  · exact h1 L hsize hlin hcov hMcore hL3 hLlo hLhi hW12 hb4 hn4 hno3 ⟨c3, hc3_prop, hc3_w2, hL3ge⟩ hP5
  · have hL2le : (Finset.univ.filter fun c : Fin 6 =>
        ((L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1).card ≤ 4).card ≤ 2 := by omega
    by_cases hw3 : ∃ c : Fin 6, ((L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1).card ≤ 3
    · exact h2 L hsize hlin hcov hMcore hL3 hLlo hLhi hW12 hb4 hn4 hno3 ⟨c3, hc3_prop, hc3_w2, hL2le, hw3⟩ hP5
    · have hw4 : ∀ c : Fin 6, 4 ≤ ((L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1).card := by
        intro c; by_contra hlt; exact hw3 ⟨c, by omega⟩
      exact h3 L hsize hlin hcov hMcore hL3 hLlo hLhi hW12 hb4 hn4 hno3 ⟨c3, hc3_prop, hc3_w2, hL2le, hw4⟩ hP5

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

end
