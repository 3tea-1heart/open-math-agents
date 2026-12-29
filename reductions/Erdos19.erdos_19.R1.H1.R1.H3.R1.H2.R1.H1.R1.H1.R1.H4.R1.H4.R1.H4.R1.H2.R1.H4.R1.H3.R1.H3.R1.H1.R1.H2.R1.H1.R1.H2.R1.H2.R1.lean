import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1` (`n = 13`, `n_4 = 5`, `|L_3| = 11`, General + Direct Case 2)

Splits `N45.H1.R1.H2.R1.H1.R1.H2.R1.H2` by the number of light colors (`w_c ≤ 4`) in a `∑ w_c^2`-minimal proper 6-coloring of `L_3`:
- `H1`: `|Light| = 1` (equivalently `∃ c3, ∑ w_c^2 ≤ 259`, with `¬ DC1`);
- `H2`: `|Light| = 2` on a `∑ w_c^2`-minimal proper 6-coloring;
- `H3`: `3 ≤ |Light|` on a `∑ w_c^2`-minimal proper 6-coloring.
-/

section

open Finset
open scoped Classical

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-- `H1`: `L_3` admits a proper 6-coloring with `∑ w_c^2 ≤ 259` (`|Light| = 1`), and `¬ DC1`. -/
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
  L3.card = 11 → 12 ≤ (L3.biUnion id).card → (∀ b ∈ L, b.card ≤ 4) →
  (L.filter fun b => b.card = 4).card = 5 →
  (¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
    b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
    Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃) →
  (∃ c3 : ↑L3 → Fin 6,
    (∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    ∑ c : Fin 6, ((L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1).card ^ 2 ≤ 259) →
  ((Finset.univ.filter fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).card = 4 →
    ¬ ∃ c3 : ↑L3 → Fin 6,
      (∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      ∑ c : Fin 6, ((L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1).card ^ 2 ≤ 252) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- `H2`: A `∑ w_c^2`-minimal proper 6-coloring of `L_3` has `|Light| = 2`. -/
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
  L3.card = 11 → 12 ≤ (L3.biUnion id).card → (∀ b ∈ L, b.card ≤ 4) →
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
      ((L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1).card ≤ 4).card = 2) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- `H3`: A `∑ w_c^2`-minimal proper 6-coloring of `L_3` has `3 ≤ |Light|`. -/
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
  L3.card = 11 → 12 ≤ (L3.biUnion id).card → (∀ b ∈ L, b.card ≤ 4) →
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
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 L L3 hsize hlin hcov hMcore hL3eq11 _hLlo _hLhi hW12 hb4 hn4 hno3 h6 hnotdc1
  let valid : Finset (↑L3 → Fin 6) :=
    Finset.univ.filter fun col => ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → col A ≠ col B
  have hvalid_ne : valid.Nonempty := by
    obtain ⟨c0, hc0⟩ := h6
    exact ⟨c0, mem_filter.mpr ⟨mem_univ c0, hc0⟩⟩
  let w : (↑L3 → Fin 6) → Fin 6 → ℕ :=
    fun col c => ((L3.attach.filter fun A => col A = c).biUnion fun A => A.1).card
  let score : (↑L3 → Fin 6) → ℕ := fun col => ∑ c : Fin 6, w col c ^ 2
  obtain ⟨c3, hc3mem, hc3min⟩ := valid.exists_min_image score hvalid_ne
  have hc3 : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := (mem_filter.mp hc3mem).2
  have hmin : ∀ col : ↑L3 → Fin 6, (∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → col A ≠ col B) →
      score c3 ≤ score col := fun col hcol => hc3min col (mem_filter.mpr ⟨mem_univ col, hcol⟩)
  let Light := Finset.univ.filter fun c : Fin 6 => w c3 c ≤ 4
  have hm_sum : ∑ c : Fin 6, (L3.attach.filter fun A => c3 A = c).card = 11 := by
    have hpart : ∑ c : Fin 6, (L3.attach.filter fun A => c3 A = c).card = L3.attach.card := by
      rw [← card_biUnion (fun c₁ _ c₂ _ hne => disjoint_left.mpr fun A hA1 hA2 =>
        hne ((mem_filter.mp hA1).2.symm.trans (mem_filter.mp hA2).2))]
      congr 1; ext A; simp
    rw [hpart, card_attach, hL3eq11]
  have hw_eq : ∀ c : Fin 6, w c3 c = ∑ A ∈ L3.attach.filter (fun A => c3 A = c), A.1.card := fun c => by
    dsimp only [w]
    refine card_biUnion fun A hA B hB hne => ?_
    show Disjoint A.1 B.1
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hne_int
    exact hc3 A B hne (nonempty_iff_ne_empty.mpr hne_int)
      ((mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm)
  have hw_le4m : ∀ c : Fin 6, w c3 c ≤ 4 * (L3.attach.filter fun A => c3 A = c).card := fun c => by
    rw [hw_eq c]
    calc _ ≤ ∑ _A ∈ L3.attach.filter (fun A => c3 A = c), 4 :=
          sum_le_sum fun A _ => hb4 A.1 (mem_filter.mp A.2).1
      _ = 4 * _ := by rw [sum_const, smul_eq_mul, mul_comm]
  have hw_ge3m : ∀ c : Fin 6, 3 * (L3.attach.filter fun A => c3 A = c).card ≤ w c3 c := fun c => by
    rw [hw_eq c]
    calc 3 * _ = ∑ _A ∈ L3.attach.filter (fun A => c3 A = c), 3 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum fun A _ => (mem_filter.mp A.2).2
  have hLpos : 1 ≤ Light.card := by
    by_contra h0
    have hge2 : ∀ c : Fin 6, 2 ≤ (L3.attach.filter fun A => c3 A = c).card := fun c => by
      have h5 : 5 ≤ w c3 c := by
        by_contra hlt
        have : 0 < Light.card := card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ c, by omega⟩⟩
        omega
      have := hw_le4m c; omega
    have h12 : 12 ≤ ∑ c : Fin 6, (L3.attach.filter fun A => c3 A = c).card := by
      calc 12 = ∑ _c : Fin 6, 2 := by simp
        _ ≤ _ := sum_le_sum fun c _ => hge2 c
    omega
  by_cases hL1 : Light.card = 1
  · obtain ⟨cL, hLeq⟩ := card_eq_one.mp hL1
    have hge2_ne : ∀ c : Fin 6, c ≠ cL → 2 ≤ (L3.attach.filter fun A => c3 A = c).card := fun c hne => by
      have h5 : 5 ≤ w c3 c := by
        by_contra hlt
        have hcL : c ∈ Light := mem_filter.mpr ⟨mem_univ c, by omega⟩
        rw [hLeq, mem_singleton] at hcL; exact hne hcL
      have := hw_le4m c; omega
    have hm_ne : ∀ c : Fin 6, c ≠ cL → (L3.attach.filter fun A => c3 A = c).card = 2 := fun c hne => by
      have hadd := add_sum_erase (univ : Finset (Fin 6)) (fun x => (L3.attach.filter fun A => c3 A = x).card) (mem_univ cL)
      have hadd2 := add_sum_erase (univ.erase cL) (fun x => (L3.attach.filter fun A => c3 A = x).card) (mem_erase.mpr ⟨hne, mem_univ c⟩)
      have hrest : 8 ≤ ∑ x ∈ (univ.erase cL).erase c, (L3.attach.filter fun A => c3 A = x).card := by
        have h4 : ((univ.erase cL).erase c).card = 4 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hne, mem_univ c⟩), card_erase_of_mem (mem_univ cL), card_univ, Fintype.card_fin]
        calc 8 = ∑ _x ∈ (univ.erase cL).erase c, 2 := by rw [sum_const, smul_eq_mul, h4]
          _ ≤ _ := sum_le_sum fun x hx => hge2_ne x (mem_erase.mp (mem_erase.mp hx).2).1
      have hge1 : 1 ≤ (L3.attach.filter fun A => c3 A = cL).card := by
        by_contra h0
        have hwL0 : w c3 cL = 0 := by have := hw_le4m cL; omega
        have : ∃ c1 : Fin 6, c1 ≠ cL ∧ 3 ≤ (L3.attach.filter fun A => c3 A = c1).card := by
          by_contra hall; push Not at hall
          have h10 : ∑ x ∈ univ.erase cL, (L3.attach.filter fun A => c3 A = x).card ≤ 10 := by
            calc _ ≤ ∑ _x ∈ univ.erase cL, 2 := sum_le_sum fun x hx => by have := hall x (mem_erase.mp hx).1; omega
              _ = 10 := by rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ cL), card_univ, Fintype.card_fin]
          omega
        obtain ⟨c1, hc1ne, hc1_3⟩ := this
        obtain ⟨A1, hA1⟩ := card_pos.mp (by omega : 0 < (L3.attach.filter fun A => c3 A = c1).card)
        let col' : ↑L3 → Fin 6 := fun A => if A = A1 then cL else c3 A
        have hcol' : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → col' A ≠ col' B := fun A B hAB hint => by
          dsimp only [col']; split_ifs with h1' h2'
          · exact absurd (h1'.trans h2'.symm) hAB
          · intro heq; have hB : B ∈ L3.attach.filter (fun X => c3 X = cL) := mem_filter.mpr ⟨mem_attach _ _, heq.symm⟩
            have := card_pos.mpr ⟨B, hB⟩; omega
          · intro heq; have hA : A ∈ L3.attach.filter (fun X => c3 X = cL) := mem_filter.mpr ⟨mem_attach _ _, heq⟩
            have := card_pos.mpr ⟨A, hA⟩; omega
          · exact hc3 A B hAB hint
        have hsc_le := hmin col' hcol'
        have hother : ∀ c' : Fin 6, c' ≠ cL → c' ≠ c1 → w col' c' = w c3 c' := fun c' h1' h2' => by
          dsimp only [w]; congr 2; ext A; simp only [mem_filter, col']
          constructor
          · rintro ⟨hA, hE⟩; split_ifs at hE with hAA1
            · exact absurd hE h1'.symm
            · exact ⟨hA, hE⟩
          · rintro ⟨hA, hE⟩; refine ⟨hA, ?_⟩; split_ifs with hAA1
            · rw [hAA1] at hE; exact absurd ((mem_filter.mp hA1).2.symm.trans hE) h2'.symm
            · exact hE
        have hw'L : w col' cL = A1.1.card := by
          dsimp only [w]
          have heq : (L3.attach.filter fun A => col' A = cL) = {A1} := by
            ext A; simp only [mem_filter, mem_singleton, col']
            constructor
            · rintro ⟨_, hE⟩; split_ifs at hE with hAA1
              · exact hAA1
              · have := (card_pos (s := L3.attach.filter fun X => c3 X = cL)).mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hE⟩⟩; omega
            · rintro rfl; exact ⟨mem_attach _ _, if_pos rfl⟩
          rw [heq, singleton_biUnion]
        have hw'1 : w col' c1 + A1.1.card = w c3 c1 := by
          have heq : (L3.attach.filter fun A => c3 A = c1) = insert A1 (L3.attach.filter fun A => col' A = c1) := by
            ext A; simp only [mem_filter, mem_insert, col']
            constructor
            · rintro ⟨hA, hE⟩; by_cases hAA1 : A = A1
              · exact Or.inl hAA1
              · exact Or.inr ⟨hA, by rw [if_neg hAA1]; exact hE⟩
            · rintro (rfl | ⟨hA, hE⟩)
              · exact ⟨mem_attach _ _, (mem_filter.mp hA1).2⟩
              · split_ifs at hE with hAA1
                · exact absurd hE hc1ne.symm
                · exact ⟨hA, hE⟩
          have hnot : A1 ∉ L3.attach.filter fun A => col' A = c1 := by
            simp only [mem_filter, col']; intro h; exact hc1ne h.2.symm
          have hsum' : w col' c1 = ∑ A ∈ L3.attach.filter (fun A => col' A = c1), A.1.card := by
            dsimp only [w]
            refine card_biUnion fun A hA B hB hne => ?_
            show Disjoint A.1 B.1
            rw [Finset.disjoint_iff_inter_eq_empty]
            by_contra hne_int
            exact hcol' A B hne (nonempty_iff_ne_empty.mpr hne_int)
              ((mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm)
          rw [hw_eq c1, heq, sum_insert hnot, hsum']; omega
        have hA1_3 : 3 ≤ A1.1.card := (mem_filter.mp A1.2).2
        have hw1_9 : 9 ≤ w c3 c1 := by have := hw_ge3m c1; omega
        have hsc_diff : score c3 = w c3 cL ^ 2 + w c3 c1 ^ 2 + ∑ x ∈ (univ.erase cL).erase c1, w c3 x ^ 2 := by
          dsimp only [score]
          rw [← add_sum_erase univ (fun x => w c3 x ^ 2) (mem_univ cL),
              ← add_sum_erase (univ.erase cL) (fun x => w c3 x ^ 2) (mem_erase.mpr ⟨hc1ne, mem_univ c1⟩)]; ring
        have hsc'_diff : score col' = w col' cL ^ 2 + w col' c1 ^ 2 + ∑ x ∈ (univ.erase cL).erase c1, w col' x ^ 2 := by
          dsimp only [score]
          rw [← add_sum_erase univ (fun x => w col' x ^ 2) (mem_univ cL),
              ← add_sum_erase (univ.erase cL) (fun x => w col' x ^ 2) (mem_erase.mpr ⟨hc1ne, mem_univ c1⟩)]; ring
        have hsum_eq : ∑ x ∈ (univ.erase cL).erase c1, w col' x ^ 2 = ∑ x ∈ (univ.erase cL).erase c1, w c3 x ^ 2 :=
          sum_congr rfl fun x hx => by
            rw [hother x (mem_erase.mp (mem_erase.mp hx).2).1 (mem_erase.mp hx).1]
        rw [hsc_diff, hsc'_diff, hsum_eq, hwL0, hw'L] at hsc_le
        have hA1_4 : A1.1.card ≤ 4 := hb4 A1.1 (mem_filter.mp A1.2).1
        have hw'1_pos : 1 ≤ w col' c1 := by omega
        have : w col' c1 + A1.1.card = w c3 c1 := hw'1
        have hlt_sq : A1.1.card ^ 2 + w col' c1 ^ 2 < (w col' c1 + A1.1.card) ^ 2 := by nlinarith
        rw [this] at hlt_sq; omega
      have := hge2_ne c hne
      omega
    have hsum_w : ∑ c : Fin 6, w c3 c = 38 := by
      have h1 : ∑ c : Fin 6, w c3 c = ∑ A ∈ L3.attach, A.1.card := by
        calc _ = ∑ c : Fin 6, ∑ A ∈ L3.attach.filter (fun A => c3 A = c), A.1.card := sum_congr rfl fun c _ => hw_eq c
          _ = ∑ A ∈ (univ : Finset (Fin 6)).biUnion (fun c => L3.attach.filter fun A => c3 A = c), A.1.card :=
              (sum_biUnion fun c₁ _ c₂ _ hne => disjoint_left.mpr fun A hA1 hA2 =>
                hne ((mem_filter.mp hA1).2.symm.trans (mem_filter.mp hA2).2)).symm
          _ = _ := by congr 1; ext A; simp
      rw [h1]
      have hL3split : L3 = (L.filter fun b => b.card = 4) ∪ (L.filter fun b => b.card = 3) := by
        ext b; simp only [L3, mem_filter, mem_union]
        constructor
        · rintro ⟨hbL, h3⟩; have := hb4 b hbL; by_cases h4 : b.card = 4
          · exact Or.inl ⟨hbL, h4⟩
          · exact Or.inr ⟨hbL, by omega⟩
        · rintro (⟨hbL, h4⟩ | ⟨hbL, h3⟩) <;> exact ⟨hbL, by omega⟩
      have hdisj : Disjoint (L.filter fun b => b.card = 4) (L.filter fun b => b.card = 3) :=
        disjoint_left.mpr fun b h1' h2' => by have := (mem_filter.mp h1').2; have := (mem_filter.mp h2').2; omega
      have hn3 : (L.filter fun b => b.card = 3).card = 6 := by
        have := card_union_of_disjoint hdisj; rw [← hL3split] at this; omega
      have hsum_att : ∑ A ∈ L3.attach, A.1.card = ∑ b ∈ L3, b.card := sum_attach L3 fun b => b.card
      rw [hsum_att, hL3split, sum_union hdisj]
      have h4s : ∑ b ∈ L.filter (fun b => b.card = 4), b.card = 20 := by
        calc _ = ∑ _b ∈ L.filter (fun b => b.card = 4), 4 := sum_congr rfl fun b hb => (mem_filter.mp hb).2
          _ = 20 := by rw [sum_const, smul_eq_mul, hn4]
      have h3s : ∑ b ∈ L.filter (fun b => b.card = 3), b.card = 18 := by
        calc _ = ∑ _b ∈ L.filter (fun b => b.card = 3), 3 := sum_congr rfl fun b hb => (mem_filter.mp hb).2
          _ = 18 := by rw [sum_const, smul_eq_mul, hn3]
      omega
    have hscore_le : score c3 ≤ 259 := by
      have hadd := add_sum_erase (univ : Finset (Fin 6)) (fun c => w c3 c ^ 2) (mem_univ cL)
      have haddw := add_sum_erase (univ : Finset (Fin 6)) (fun c => w c3 c) (mem_univ cL)
      have hwL_bnd : 3 ≤ w c3 cL ∧ w c3 cL ≤ 4 := by
        have hmL : (L3.attach.filter fun A => c3 A = cL).card = 1 := by
          have hmadd := add_sum_erase (univ : Finset (Fin 6)) (fun c => (L3.attach.filter fun A => c3 A = c).card) (mem_univ cL)
          have h10 : ∑ c ∈ univ.erase cL, (L3.attach.filter fun A => c3 A = c).card = 10 := by
            calc _ = ∑ _c ∈ univ.erase cL, 2 := sum_congr rfl fun c hc => hm_ne c (mem_erase.mp hc).1
              _ = 10 := by rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ cL), card_univ, Fintype.card_fin]
          omega
        have := hw_ge3m cL; have := hw_le4m cL; omega
      have hsq_er : ∑ c ∈ univ.erase cL, (w c3 c ^ 2 + 48) ≤ ∑ c ∈ univ.erase cL, (14 * w c3 c) :=
        sum_le_sum fun c hc => by
          have hm2 := hm_ne c (mem_erase.mp hc).1
          have hlo := hw_ge3m c; have hhi := hw_le4m c
          nlinarith
      rw [sum_add_distrib, sum_const, smul_eq_mul, card_erase_of_mem (mem_univ cL), card_univ, Fintype.card_fin, ← mul_sum] at hsq_er
      dsimp only [score]
      nlinarith
    exact h1 L hsize hlin hcov hMcore hL3eq11 hW12 hb4 hn4 hno3 ⟨c3, hc3, hscore_le⟩ (fun hP4 h252 => hnotdc1 ⟨hP4, h252⟩)
  · by_cases hL2 : Light.card = 2
    · exact h2 L hsize hlin hcov hMcore hL3eq11 hW12 hb4 hn4 hno3 ⟨c3, hc3, hmin, hL2⟩
    · exact h3 L hsize hlin hcov hMcore hL3eq11 hW12 hb4 hn4 hno3 ⟨c3, hc3, hmin, show 3 ≤ Light.card by omega⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

end
