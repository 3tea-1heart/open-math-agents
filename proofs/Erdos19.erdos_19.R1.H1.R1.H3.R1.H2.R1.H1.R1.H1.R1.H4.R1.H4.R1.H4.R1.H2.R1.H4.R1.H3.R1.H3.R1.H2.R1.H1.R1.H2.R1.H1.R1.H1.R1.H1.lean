import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1` (`2 ≤ |w12|`, at least two colors of weight `≥ 12`)
-/

section

open Finset E19H43Core E19L1
open scoped Classical
private lemma no6_of_empty_color {L3 : Finset (Finset (Fin 13))}
    (hno6 : ¬ ∃ c3 : ↑L3 → Fin 6, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c3 : ↑L3 → Fin 7) (hc3 : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c0 : Fin 7) (hempty : ∀ A : ↑L3, c3 A ≠ c0) : False := by
  let f : Fin 7 → Fin 6 := fun c =>
    if h : c.1 < c0.1 then ⟨c.1, by omega⟩ else ⟨c.1 - 1, by omega⟩
  refine hno6 ⟨fun A => f (c3 A), fun A B hAB hi hEq => ?_⟩
  have hne := hc3 A B hAB hi
  have h1 := hempty A; have h2 := hempty B
  have hne1 : (c3 A).1 ≠ c0.1 := fun h => h1 (Fin.ext h)
  have hne2 : (c3 B).1 ≠ c0.1 := fun h => h2 (Fin.ext h)
  dsimp only [f] at hEq
  split_ifs at hEq with ha hb <;> simp only [Fin.mk.injEq] at hEq
  · exact hne (Fin.ext hEq)
  · omega
  · omega
  · exact hne (Fin.ext (by omega))

private lemma c3_basic_props (L L3 : Finset (Finset (Fin 13))) (hL3_def : L3 = L.filter fun b => 3 ≤ b.card)
    (hb4 : ∀ b ∈ L, b.card ≤ 4) (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (hno3 : ¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
      b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
      Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃)
    (hno6 : ¬ ∃ c3 : ↑L3 → Fin 6, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c3 : ↑L3 → Fin 7) (hc3 : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
    let S := fun c : Fin 7 => (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1
    let a := fun c : Fin 7 => (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4).card
    let b := fun c : Fin 7 => (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 3).card
    (∀ c, (S c).card = 4 * a c + 3 * b c) ∧
    (∀ c, a c ≤ 2) ∧
    (∑ c : Fin 7, a c = 5) ∧
    (∑ c : Fin 7, b c = (L.filter fun x => x.card = 3).card) ∧
    (∀ c, 3 ≤ (S c).card) ∧
    (∀ c, (S c).card ≤ 4 → (L3.attach.filter fun A => c3 A = c).card = 1) ∧
    (∀ c₁ c₂ (A : ↑L3), c3 A = c₁ → (S c₁).card ≤ 4 → c₁ ≠ c₂ → (A.1 ∩ S c₂).Nonempty) := by
  intro S a b
  have hpw : ∀ c : Fin 7, ((L3.attach.filter fun A => c3 A = c) : Set ↑L3).PairwiseDisjoint (fun A => A.1) := by
    intro c A hA B hB hne; by_contra hnd; rw [Finset.not_disjoint_iff] at hnd; obtain ⟨u, huA, huB⟩ := hnd
    exact hc3 A B hne ⟨u, mem_inter.mpr ⟨huA, huB⟩⟩ ((mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm)
  have hw_eq : ∀ c : Fin 7, (S c).card = 4 * a c + 3 * b c := fun c => by
    change ((L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1).card = 4 * a c + 3 * b c
    rw [card_biUnion (hpw c)]
    let F4 := L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4
    let F3 := L3.attach.filter fun A => c3 A = c ∧ A.1.card = 3
    have hu : L3.attach.filter (fun A => c3 A = c) = F4 ∪ F3 := by
      ext A; simp only [F4, F3, mem_filter, mem_attach, true_and, mem_union]
      constructor
      · intro hc; have hL := (E19L1.mem_L3_filter hL3_def A).1; have h3 := (E19L1.mem_L3_filter hL3_def A).2
        have h4 := hb4 A.1 hL
        by_cases h : A.1.card = 4; exact Or.inl ⟨hc, h⟩; exact Or.inr ⟨hc, by omega⟩
      · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
    have hd : Disjoint F4 F3 := disjoint_left.mpr fun A h1 h2 => by
      have := (mem_filter.mp h1).2.2; have := (mem_filter.mp h2).2.2; omega
    have h4s : ∑ A ∈ F4, A.1.card = 4 * a c := by
      calc ∑ A ∈ F4, A.1.card = ∑ _A ∈ F4, 4 := sum_congr rfl fun A hA => (mem_filter.mp hA).2.2
        _ = 4 * a c := by simp [a, F4, mul_comm]
    have h3s : ∑ A ∈ F3, A.1.card = 3 * b c := by
      calc ∑ A ∈ F3, A.1.card = ∑ _A ∈ F3, 3 := sum_congr rfl fun A hA => (mem_filter.mp hA).2.2
        _ = 3 * b c := by simp [b, F3, mul_comm]
    rw [hu, sum_union hd, h4s, h3s]
  have ha_le2 : ∀ c : Fin 7, a c ≤ 2 := fun c => by
    by_contra hgt
    have h3 : 3 ≤ (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4).card := by dsimp only [a] at hgt; omega
    obtain ⟨s3, hs3sub, hs3c⟩ := exists_subset_card_eq h3
    obtain ⟨A₁, A₂, A₃, h12, h13, h23, hs3eq⟩ := card_eq_three.mp hs3c
    have hm1 := hs3sub (hs3eq ▸ mem_insert_self _ _)
    have hm2 := hs3sub (hs3eq ▸ mem_insert_of_mem (mem_insert_self _ _))
    have hm3 := hs3sub (hs3eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    have hdisj : ∀ X Y, X ∈ L3.attach.filter (fun A => c3 A = c ∧ A.1.card = 4) →
        Y ∈ L3.attach.filter (fun A => c3 A = c ∧ A.1.card = 4) → X ≠ Y → Disjoint X.1 Y.1 :=
      fun X Y hX hY hXY => by
        by_contra hnd; rw [Finset.not_disjoint_iff] at hnd; obtain ⟨u, huX, huY⟩ := hnd
        exact hc3 X Y hXY ⟨u, mem_inter.mpr ⟨huX, huY⟩⟩ ((mem_filter.mp hX).2.1.trans (mem_filter.mp hY).2.1.symm)
    exact hno3 ⟨A₁.1, (E19L1.mem_L3_filter hL3_def A₁).1, A₂.1, (E19L1.mem_L3_filter hL3_def A₂).1, A₃.1, (E19L1.mem_L3_filter hL3_def A₃).1,
      (mem_filter.mp hm1).2.2, (mem_filter.mp hm2).2.2, (mem_filter.mp hm3).2.2,
      hdisj A₁ A₂ hm1 hm2 h12, hdisj A₁ A₃ hm1 hm3 h13, hdisj A₂ A₃ hm2 hm3 h23⟩
  have hsum_a : ∑ c : Fin 7, a c = 5 := by
    have h1 : ∑ c : Fin 7, a c = (L3.attach.filter fun A => A.1.card = 4).card := by
      dsimp only [a]; rw [← card_biUnion]
      · congr 1; ext A; simp only [mem_biUnion, mem_univ, true_and, mem_filter, mem_attach]
        exact ⟨fun ⟨_, _, h4⟩ => h4, fun h4 => ⟨c3 A, rfl, h4⟩⟩
      · intro j1 _ j2 _ hne; exact disjoint_left.mpr fun A h1 h2 =>
          hne ((mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1)
    have h2 : (L3.attach.filter fun A => A.1.card = 4).card = (L.filter fun b => b.card = 4).card := by
      refine card_bij (fun A _ => A.1) ?_ ?_ ?_
      · intro A hA; exact mem_filter.mpr ⟨(E19L1.mem_L3_filter hL3_def A).1, (mem_filter.mp hA).2⟩
      · intro A₁ _ A₂ _ h; exact Subtype.ext h
      · intro x hx; refine ⟨⟨x, hL3_def ▸ mem_filter.mpr ⟨(mem_filter.mp hx).1, by have := (mem_filter.mp hx).2; omega⟩⟩,
          mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hx).2⟩, rfl⟩
    rw [h1, h2, hn4]
  have hsum_b : ∑ c : Fin 7, b c = (L.filter fun x => x.card = 3).card := by
    have h1 : ∑ c : Fin 7, b c = (L3.attach.filter fun A => A.1.card = 3).card := by
      dsimp only [b]; rw [← card_biUnion]
      · congr 1; ext A; simp only [mem_biUnion, mem_univ, true_and, mem_filter, mem_attach]
        exact ⟨fun ⟨_, _, h3⟩ => h3, fun h3 => ⟨c3 A, rfl, h3⟩⟩
      · intro j1 _ j2 _ hne; exact disjoint_left.mpr fun A h1 h2 =>
          hne ((mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1)
    have h2 : (L3.attach.filter fun A => A.1.card = 3).card = (L.filter fun x => x.card = 3).card := by
      refine card_bij (fun A _ => A.1) ?_ ?_ ?_
      · intro A hA; exact mem_filter.mpr ⟨(E19L1.mem_L3_filter hL3_def A).1, (mem_filter.mp hA).2⟩
      · intro A₁ _ A₂ _ h; exact Subtype.ext h
      · intro x hx; refine ⟨⟨x, hL3_def ▸ mem_filter.mpr ⟨(mem_filter.mp hx).1, by have := (mem_filter.mp hx).2; omega⟩⟩,
          mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hx).2⟩, rfl⟩
    rw [h1, h2]
  have hw_ge3 : ∀ c : Fin 7, 3 ≤ (S c).card := fun c => by
    by_contra hlt
    have hw0 : (S c).card = 0 := by have := hw_eq c; by_cases ha : a c = 0 <;> omega
    refine no6_of_empty_color hno6 c3 hc3 c fun A hcA => ?_
    have hA3 : 3 ≤ A.1.card := (E19L1.mem_L3_filter hL3_def A).2
    have hsub : A.1 ⊆ S c := fun u hu => mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hcA⟩, hu⟩
    have := card_le_card hsub; omega
  have hlight_one : ∀ c : Fin 7, (S c).card ≤ 4 → (L3.attach.filter fun A => c3 A = c).card = 1 := fun c hle4 => by
    have hsum1 : a c + b c = 1 := by have := hw_eq c; have := hw_ge3 c; omega
    let F4 := L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4
    let F3 := L3.attach.filter fun A => c3 A = c ∧ A.1.card = 3
    have hu : L3.attach.filter (fun A => c3 A = c) = F4 ∪ F3 := by
      ext A; simp only [F4, F3, mem_filter, mem_attach, true_and, mem_union]
      constructor
      · intro hc; have hL := (E19L1.mem_L3_filter hL3_def A).1; have h3 := (E19L1.mem_L3_filter hL3_def A).2
        have h4 := hb4 A.1 hL
        by_cases h : A.1.card = 4; exact Or.inl ⟨hc, h⟩; exact Or.inr ⟨hc, by omega⟩
      · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
    have hd : Disjoint F4 F3 := disjoint_left.mpr fun A h1 h2 => by
      have := (mem_filter.mp h1).2.2; have := (mem_filter.mp h2).2.2; omega
    rw [hu, card_union_of_disjoint hd]; exact hsum1
  have hsolo : ∀ c₁ c₂ (A : ↑L3), c3 A = c₁ → (S c₁).card ≤ 4 → c₁ ≠ c₂ → (A.1 ∩ S c₂).Nonempty := by
    intro c₁ c₂ A hcA hle4 hne; by_contra hemp
    have hdj : Disjoint A.1 (S c₂) := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hemp)
    have h1 := hlight_one c₁ hle4
    obtain ⟨A0, hA0eq⟩ := card_eq_one.mp h1
    have hAeq : A = A0 := mem_singleton.mp (hA0eq ▸ mem_filter.mpr ⟨mem_attach _ _, hcA⟩)
    let c3' : ↑L3 → Fin 7 := fun X => if X = A then c₂ else c3 X
    refine no6_of_empty_color hno6 c3' (fun X Y hXY hi => ?_) c₁ fun X hcX => ?_
    · dsimp only [c3']; by_cases hX : X = A <;> by_cases hY : Y = A <;> simp only [hX, hY, ↓reduceIte]
      · exact absurd (hX.trans hY.symm) hXY
      · intro h; subst hX; obtain ⟨u, hu⟩ := hi; obtain ⟨huA, huY⟩ := mem_inter.mp hu
        exact disjoint_left.mp hdj huA (mem_biUnion.mpr ⟨Y, mem_filter.mpr ⟨mem_attach _ _, h.symm⟩, huY⟩)
      · intro h; subst hY; obtain ⟨u, hu⟩ := hi; obtain ⟨huX, huA⟩ := mem_inter.mp hu
        exact disjoint_left.mp hdj huA (mem_biUnion.mpr ⟨X, mem_filter.mpr ⟨mem_attach _ _, h⟩, huX⟩)
      · exact hc3 X Y hXY hi
    · dsimp only [c3'] at hcX; by_cases hXA : X = A
      · rw [if_pos hXA] at hcX; exact hne hcX.symm
      · rw [if_neg hXA] at hcX
        have hXeq : X = A0 := mem_singleton.mp (hA0eq ▸ mem_filter.mpr ⟨mem_attach _ _, hcX⟩)
        exact hXA (hXeq.trans hAeq.symm)
  exact ⟨hw_eq, ha_le2, hsum_a, hsum_b, hw_ge3, hlight_one, hsolo⟩

namespace E19L1
private lemma exists_staircase_enum_add (At : (Finset (Fin 13))) (av past : Fin 13 → ℕ)
    (hpast : ∀ v ∈ At, past v ≤ av v)
    (hcnt : ∀ b : ℕ, (At.filter fun v => av v - past v ≤ b).card ≤ b) :
    ∃ (r : ℕ) (f : Fin r → Fin 13),
      Function.Injective f ∧ At = Finset.univ.image f ∧
      ∀ i : Fin r, (i.1 + 1) + past (f i) ≤ av (f i) := by
  obtain ⟨r, f, hfinj, hfeq, hfsc⟩ := exists_staircase_enum At (fun v => av v - past v) hcnt
  refine ⟨r, f, hfinj, hfeq, fun i => ?_⟩
  have hvAt : f i ∈ At := hfeq ▸ mem_image_of_mem f (mem_univ i)
  have := hpast (f i) hvAt; have := hfsc i; omega
set_option maxHeartbeats 1600000 in
lemma close_double_w12 (L L3 : Finset (Finset (Fin 13))) (hL3_def : L3 = L.filter fun b => 3 ≤ b.card)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (hL3_lo : 7 ≤ (L.filter fun b => 3 ≤ b.card).card)
    (hL3_hi : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hW12 : 12 ≤ ((L.filter fun b => 3 ≤ b.card).biUnion id).card)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (c3 : ↑L3 → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (S : Fin 7 → (Finset (Fin 13)))
    (hS_def : ∀ c, S c = (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1)
    (a b : Fin 7 → ℕ)
    (ha_def : ∀ c, a c = (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4).card)
    (hb_def : ∀ c, b c = (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 3).card)
    (hw_eq : ∀ c, (S c).card = 4 * a c + 3 * b c)
    (ha_le2 : ∀ c, a c ≤ 2)
    (hsum_a : ∑ c : Fin 7, a c = 5)
    (hsum_b : ∑ c : Fin 7, b c = (L.filter fun x => x.card = 3).card)
    (hn3_rng : 2 ≤ (L.filter fun x => x.card = 3).card ∧ (L.filter fun x => x.card = 3).card ≤ 8)
    (hw_ge3 : ∀ c, 3 ≤ (S c).card)
    (c₁ c₂ : Fin 7) (hne12 : c₁ ≠ c₂)
    (hw1 : (S c₁).card = 12) (hw2 : (S c₂).card = 12) : False := by
  let d2 := fun v : Fin 13 => (L.filter fun e => e.card = 2 ∧ v ∈ e).card
  let d3 := fun v : Fin 13 => (L.filter fun b => b.card = 3 ∧ v ∈ b).card
  let d4 := fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card
  have ha1 : a c₁ = 0 ∧ b c₁ = 4 := by
    have h1 := hw_eq c₁; have h2 := ha_le2 c₁
    have hle : (S c₁).card ≤ 13 := (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
    omega
  have ha2 : a c₂ = 0 ∧ b c₂ = 4 := by
    have h1 := hw_eq c₂; have h2 := ha_le2 c₂
    have hle : (S c₂).card ≤ 13 := (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
    omega
  have hb_other : ∀ c : Fin 7, c ≠ c₁ → c ≠ c₂ → b c = 0 := by
    intro c hc1 hc2
    have hpair : b c₁ + b c₂ + b c ≤ ∑ x : Fin 7, b x := by
      have hsub : ({c₁, c₂, c} : Finset (Fin 7)) ⊆ univ := subset_univ _
      have hs := sum_le_sum_of_subset hsub (f := b)
      rw [sum_insert (by simp [hne12, hc1.symm]), sum_insert (by simp [hc2.symm]), sum_singleton] at hs
      omega
    omega
  have ha_other : ∀ c : Fin 7, c ≠ c₁ → c ≠ c₂ → a c = 1 ∧ (S c).card = 4 := by
    intro c hc1 hc2
    have hbc : b c = 0 := hb_other c hc1 hc2
    have hwc : (S c).card = 4 * a c := by have := hw_eq c; omega
    have hge1 : 1 ≤ a c := by have := hw_ge3 c; omega
    have hle1 : a c ≤ 1 := by
      let Rest := (univ.erase c₁).erase c₂
      have hRc : Rest.card = 5 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hne12.symm, mem_univ c₂⟩), card_erase_of_mem (mem_univ c₁),
            card_univ, Fintype.card_fin]
      have hsumR : ∑ x ∈ Rest, a x = 5 := by
        have h1 : ∑ x : Fin 7, a x = a c₁ + a c₂ + ∑ x ∈ Rest, a x := by
          rw [← add_sum_erase _ a (mem_univ c₁), ← add_sum_erase _ a (mem_erase.mpr ⟨hne12.symm, mem_univ c₂⟩), add_assoc]
        omega
      have hgeR : ∀ x ∈ Rest, 1 ≤ a x := fun x hx => by
        have hx2 := (mem_erase.mp hx).1
        have hx1 := (mem_erase.mp (mem_erase.mp hx).2).1
        have := hw_eq x; have := hb_other x hx1 hx2; have := hw_ge3 x; omega
      have hcm : c ∈ Rest := mem_erase.mpr ⟨hc2, mem_erase.mpr ⟨hc1, mem_univ c⟩⟩
      have hsum_er : ∑ x ∈ Rest.erase c, 1 ≤ ∑ x ∈ Rest.erase c, a x :=
        sum_le_sum fun x hx => hgeR x (mem_of_mem_erase hx)
      rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hcm, hRc] at hsum_er
      have hsp := add_sum_erase Rest a hcm
      omega
    exact ⟨by omega, by omega⟩
  have hd3_ge2_of_inter : ∀ v : Fin 13, v ∈ S c₁ → v ∈ S c₂ → 2 ≤ d3 v := by
    intro v hv1 hv2
    rw [hS_def c₁] at hv1; rw [hS_def c₂] at hv2
    obtain ⟨A₁, hA1f, hvA1⟩ := mem_biUnion.mp hv1
    obtain ⟨A₂, hA2f, hvA2⟩ := mem_biUnion.mp hv2
    have hA1c : c3 A₁ = c₁ := (mem_filter.mp hA1f).2
    have hA2c : c3 A₂ = c₂ := (mem_filter.mp hA2f).2
    have hA1_3 : A₁.1.card = 3 := by
      have h3 := (mem_L3_filter hL3_def A₁).2; have h4 := hb4 A₁.1 (mem_L3_filter hL3_def A₁).1
      by_contra hne3
      have hpos : 1 ≤ a c₁ := by
        rw [ha_def c₁]; exact card_pos.mpr ⟨A₁, mem_filter.mpr ⟨mem_attach _ _, hA1c, by omega⟩⟩
      omega
    have hA2_3 : A₂.1.card = 3 := by
      have h3 := (mem_L3_filter hL3_def A₂).2; have h4 := hb4 A₂.1 (mem_L3_filter hL3_def A₂).1
      by_contra hne3
      have hpos : 1 ≤ a c₂ := by
        rw [ha_def c₂]; exact card_pos.mpr ⟨A₂, mem_filter.mpr ⟨mem_attach _ _, hA2c, by omega⟩⟩
      omega
    have hneA : A₁.1 ≠ A₂.1 := fun h => hne12 (hA1c.symm.trans (congrArg c3 (Subtype.ext h) |>.trans hA2c))
    have hsub : ({A₁.1, A₂.1} : Finset (Finset (Fin 13))) ⊆ L.filter fun x => x.card = 3 ∧ v ∈ x :=
      insert_subset (mem_filter.mpr ⟨(mem_L3_filter hL3_def A₁).1, hA1_3, hvA1⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_L3_filter hL3_def A₂).1, hA2_3, hvA2⟩))
    have := card_le_card hsub; rw [card_pair hneA] at this; exact this
  let Rest5 := (univ.erase c₁).erase c₂
  have hR5c : Rest5.card = 5 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hne12.symm, mem_univ c₂⟩), card_erase_of_mem (mem_univ c₁),
        card_univ, Fintype.card_fin]
  let e5 : Fin 5 ≃ ↑Rest5 := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hR5c])).symm
  let col5 : Fin 5 → Fin 7 := fun i => (e5 i).1
  have hcol5_inj : Function.Injective col5 := fun i j h => e5.injective (Subtype.ext h)
  have hcol5_ne : ∀ i : Fin 5, col5 i ≠ c₁ ∧ col5 i ≠ c₂ := fun i =>
    ⟨(mem_erase.mp (mem_erase.mp (e5 i).2).2).1, (mem_erase.mp (e5 i).2).1⟩
  have hcol5_w4 : ∀ i : Fin 5, (S (col5 i)).card = 4 := fun i =>
    (ha_other (col5 i) (hcol5_ne i).1 (hcol5_ne i).2).2
  have hd4_eq_col5 : ∀ v : Fin 13, (univ.filter fun i : Fin 5 => v ∈ S (col5 i)).card = d4 v := by
    intro v
    have h1 : (univ.filter fun i : Fin 5 => v ∈ S (col5 i)).card = (L3.attach.filter fun A => A.1.card = 4 ∧ v ∈ A.1).card := by
      refine card_bij (fun i hi => by
          have hvS : v ∈ S (col5 i) := (mem_filter.mp hi).2
          rw [hS_def (col5 i)] at hvS
          exact (mem_biUnion.mp hvS).choose) ?_ ?_ ?_
      · intro i hi
        have hvS : v ∈ S (col5 i) := (mem_filter.mp hi).2
        rw [hS_def (col5 i)] at hvS
        have hspec := (mem_biUnion.mp hvS).choose_spec
        have hAc : c3 (mem_biUnion.mp hvS).choose = col5 i := (mem_filter.mp hspec.1).2
        have hA4 : (mem_biUnion.mp hvS).choose.1.card = 4 := by
          have h3 := (mem_L3_filter hL3_def (mem_biUnion.mp hvS).choose).2
          have h4 := hb4 _ (mem_L3_filter hL3_def (mem_biUnion.mp hvS).choose).1
          by_contra hne4
          have hpos : 1 ≤ b (col5 i) := by
            rw [hb_def (col5 i)]; exact card_pos.mpr ⟨_, mem_filter.mpr ⟨mem_attach _ _, hAc, by omega⟩⟩
          have := hb_other (col5 i) (hcol5_ne i).1 (hcol5_ne i).2; omega
        exact mem_filter.mpr ⟨mem_attach _ _, hA4, hspec.2⟩
      · intro i hi j hj heq
        have hvSi : v ∈ S (col5 i) := (mem_filter.mp hi).2
        have hvSj : v ∈ S (col5 j) := (mem_filter.mp hj).2
        rw [hS_def (col5 i)] at hvSi; rw [hS_def (col5 j)] at hvSj
        have hci : c3 (mem_biUnion.mp hvSi).choose = col5 i := (mem_filter.mp (mem_biUnion.mp hvSi).choose_spec.1).2
        have hcj : c3 (mem_biUnion.mp hvSj).choose = col5 j := (mem_filter.mp (mem_biUnion.mp hvSj).choose_spec.1).2
        exact hcol5_inj (hci.symm.trans ((congrArg c3 heq).trans hcj))
      · intro A hA
        have hA4 : A.1.card = 4 := (mem_filter.mp hA).2.1
        have hvA : v ∈ A.1 := (mem_filter.mp hA).2.2
        have hcne1 : c3 A ≠ c₁ := fun h => by
          have : 1 ≤ a c₁ := by rw [ha_def c₁]; exact card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, h, hA4⟩⟩
          omega
        have hcne2 : c3 A ≠ c₂ := fun h => by
          have : 1 ≤ a c₂ := by rw [ha_def c₂]; exact card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, h, hA4⟩⟩
          omega
        have hcR : c3 A ∈ Rest5 := mem_erase.mpr ⟨hcne2, mem_erase.mpr ⟨hcne1, mem_univ _⟩⟩
        let i : Fin 5 := e5.symm ⟨c3 A, hcR⟩
        have hcol_i : col5 i = c3 A := by simp [col5, i]
        have hvS : v ∈ S (col5 i) := by
          rw [hS_def, hcol_i]; exact mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hvA⟩
        refine ⟨i, mem_filter.mpr ⟨mem_univ i, hvS⟩, ?_⟩
        rw [hS_def (col5 i)] at hvS
        have hspec := (mem_biUnion.mp hvS).choose_spec
        have hAc : c3 (mem_biUnion.mp hvS).choose = c3 A := (mem_filter.mp hspec.1).2.trans hcol_i
        by_contra hneA
        exact hc3 _ A hneA ⟨v, mem_inter.mpr ⟨hspec.2, hvA⟩⟩ hAc
    rw [h1]
    exact card_bij (fun A _ => A.1)
      (fun A hA => mem_filter.mpr ⟨(mem_L3_filter hL3_def A).1, (mem_filter.mp hA).2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun x hx => ⟨⟨x, hL3_def.symm ▸ mem_filter.mpr ⟨(mem_filter.mp hx).1, by have := (mem_filter.mp hx).2.1; omega⟩⟩,
        mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hx).2⟩, rfl⟩)
  by_cases hw00 : ∃ v₀ : Fin 13, d4 v₀ = 0 ∧ d3 v₀ = 0
  ·
    obtain ⟨v₀, hv0_d4, hv0_d3⟩ := hw00
    have hv0_notS : ∀ c : Fin 7, v₀ ∉ S c := fun c hv => by
      rw [hS_def c] at hv
      obtain ⟨A, _, hvA⟩ := mem_biUnion.mp hv
      have h3 := (mem_L3_filter hL3_def A).2; have h4 := hb4 A.1 (mem_L3_filter hL3_def A).1
      by_cases hA4 : A.1.card = 4
      · have : 1 ≤ d4 v₀ := card_pos.mpr ⟨A.1, mem_filter.mpr ⟨(mem_L3_filter hL3_def A).1, hA4, hvA⟩⟩; omega
      · have : 1 ≤ d3 v₀ := card_pos.mpr ⟨A.1, mem_filter.mpr ⟨(mem_L3_filter hL3_def A).1, by omega, hvA⟩⟩; omega
    have hSc1_eq : S c₁ = univ.erase v₀ := eq_of_subset_of_card_le
      (fun x hx => mem_erase.mpr ⟨fun h => hv0_notS c₁ (h ▸ hx), mem_univ x⟩)
      (by rw [card_erase_of_mem (mem_univ v₀), card_univ, Fintype.card_fin, hw1])
    have hSc2_eq : S c₂ = univ.erase v₀ := eq_of_subset_of_card_le
      (fun x hx => mem_erase.mpr ⟨fun h => hv0_notS c₂ (h ▸ hx), mem_univ x⟩)
      (by rw [card_erase_of_mem (mem_univ v₀), card_univ, Fintype.card_fin, hw2])
    let F1 := L3.attach.filter fun A => c3 A = c₁
    have hF1_card : F1.card = 4 := by
      have hpart : F1.card = a c₁ + b c₁ := by
        have hu : F1 = (L3.attach.filter fun A => c3 A = c₁ ∧ A.1.card = 4) ∪
            (L3.attach.filter fun A => c3 A = c₁ ∧ A.1.card = 3) := by
          ext A; simp only [F1, mem_filter, mem_union, mem_attach, true_and]
          have h3 := (mem_L3_filter hL3_def A).2; have h4 := hb4 A.1 (mem_L3_filter hL3_def A).1
          constructor
          · intro hc; by_cases h : A.1.card = 4; exact Or.inl ⟨hc, h⟩; exact Or.inr ⟨hc, by omega⟩
          · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
        have hd : Disjoint (L3.attach.filter fun A => c3 A = c₁ ∧ A.1.card = 4)
            (L3.attach.filter fun A => c3 A = c₁ ∧ A.1.card = 3) :=
          disjoint_left.mpr fun A h1 h2 => by have := (mem_filter.mp h1).2.2; have := (mem_filter.mp h2).2.2; omega
        rw [hu, card_union_of_disjoint hd, ← ha_def c₁, ← hb_def c₁]
      omega
    obtain ⟨F1a, hF1a_sub, hF1a_card⟩ := exists_subset_card_eq (show 2 ≤ F1.card by omega)
    let c3' : ↑L3 → Fin 8 := fun A =>
      if A ∈ F1a then ⟨7, by omega⟩ else ⟨(c3 A).1, by have := (c3 A).2; omega⟩
    have hc3' : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3' A ≠ c3' B := by
      intro A B hAB hi
      dsimp only [c3']; split_ifs with hA hB hB
      · have h1 := (mem_filter.mp (hF1a_sub hA)).2
        have h2 := (mem_filter.mp (hF1a_sub hB)).2
        exact absurd (h1.trans h2.symm) (hc3 A B hAB hi)
      · intro h; have := Fin.mk.inj h; have := (c3 B).2; omega
      · intro h; have := Fin.mk.inj h; have := (c3 A).2; omega
      · intro h; exact hc3 A B hAB hi (Fin.ext (Fin.mk.inj h))
    let S' : Fin 8 → (Finset (Fin 13)) := fun c => (L3.attach.filter fun A => c3' A = c).biUnion fun A => A.1
    have hS'_w6_a : (S' ⟨7, by omega⟩).card ≤ 6 := by
      have hsub : L3.attach.filter (fun A => c3' A = ⟨7, by omega⟩) ⊆ F1a := fun A hA => by
        have h := (mem_filter.mp hA).2; dsimp only [c3'] at h
        split_ifs at h with h1; exact h1; have := Fin.mk.inj h; have := (c3 A).2; omega
      calc (S' ⟨7, by omega⟩).card ≤ ∑ A ∈ L3.attach.filter (fun A => c3' A = ⟨7, by omega⟩), A.1.card := card_biUnion_le
        _ ≤ ∑ A ∈ F1a, A.1.card := sum_le_sum_of_subset hsub
        _ = ∑ _A ∈ F1a, 3 := sum_congr rfl fun A hA => by
            have h3 := (mem_L3_filter hL3_def A).2; have h4 := hb4 A.1 (mem_L3_filter hL3_def A).1
            by_contra hne3
            have hpos : 1 ≤ a c₁ := by
              rw [ha_def c₁]; exact card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp (hF1a_sub hA)).2, by omega⟩⟩
            omega
        _ = 6 := by simp [hF1a_card]
    have hS'_w6_b : (S' ⟨c₁.1, by have := c₁.2; omega⟩).card ≤ 6 := by
      have hsub : L3.attach.filter (fun A => c3' A = ⟨c₁.1, by have := c₁.2; omega⟩) ⊆ F1 \ F1a := fun A hA => by
        have h := (mem_filter.mp hA).2; dsimp only [c3'] at h
        split_ifs at h with h1
        · have := Fin.mk.inj h; have := c₁.2; omega
        · exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_attach _ _, Fin.ext (Fin.mk.inj h)⟩, h1⟩
      have hcard_sd : (F1 \ F1a).card = 2 := by
        have h := card_sdiff_add_card_eq_card hF1a_sub; omega
      calc (S' ⟨c₁.1, by have := c₁.2; omega⟩).card
          ≤ ∑ A ∈ L3.attach.filter (fun A => c3' A = ⟨c₁.1, by have := c₁.2; omega⟩), A.1.card := card_biUnion_le
        _ ≤ ∑ A ∈ F1 \ F1a, A.1.card := sum_le_sum_of_subset hsub
        _ = ∑ _A ∈ F1 \ F1a, 3 := sum_congr rfl fun A hA => by
            have h3 := (mem_L3_filter hL3_def A).2; have h4 := hb4 A.1 (mem_L3_filter hL3_def A).1
            by_contra hne3
            have hpos : 1 ≤ a c₁ := by
              rw [ha_def c₁]; exact card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp (mem_sdiff.mp hA).1).2, by omega⟩⟩
            omega
        _ = 6 := by simp [hcard_sd]
    have hS'_eq_old : ∀ c : Fin 7, c ≠ c₁ → S' ⟨c.1, by have := c.2; omega⟩ = S c := fun c hc1 => by
      ext x; simp only [S', hS_def c, mem_biUnion, mem_filter, mem_attach, true_and, c3']
      constructor
      · rintro ⟨A, hA, hx⟩; split_ifs at hA with h1
        · have := Fin.mk.inj hA; have := c.2; omega
        · exact ⟨A, Fin.ext (Fin.mk.inj hA), hx⟩
      · rintro ⟨A, hA, hx⟩; refine ⟨A, ?_, hx⟩
        split_ifs with h1
        · exact absurd ((mem_filter.mp (hF1a_sub h1)).2.symm.trans hA) hc1.symm
        · simp [hA]
    let P8 := univ.filter fun v : Fin 13 => 6 ≤ d2 v
    have hP8_sub_W0 : ∀ v ∈ P8, d4 v = 0 ∧ (v = v₀ ∧ d2 v = 12 ∨ v ≠ v₀ ∧ d3 v = 2 ∧ d2 v = 8) := by
      intro v hv
      have h6 : 6 ≤ d2 v := (mem_filter.mp hv).2
      have h12 := deg_eq_12_gen L hsize hlin hcov hb4 v
      change d2 v + 3 * d4 v + 2 * d3 v = 12 at h12
      by_cases hvv0 : v = v₀
      · subst hvv0; exact ⟨hv0_d4, Or.inl ⟨rfl, by omega⟩⟩
      · have hv1 : v ∈ S c₁ := hSc1_eq ▸ mem_erase.mpr ⟨hvv0, mem_univ v⟩
        have hv2 : v ∈ S c₂ := hSc2_eq ▸ mem_erase.mpr ⟨hvv0, mem_univ v⟩
        have hd3v : 2 ≤ d3 v := hd3_ge2_of_inter v hv1 hv2
        have hd3_le2 : d3 v ≤ 2 := by
          let B3v := L3.attach.filter fun A => A.1.card = 3 ∧ v ∈ A.1
          have hcard_eq : d3 v = B3v.card := by
            refine Finset.card_bij (fun b hb => ⟨b, hL3_def ▸ mem_filter.mpr ⟨(mem_filter.mp hb).1, by have := (mem_filter.mp hb).2.1; omega⟩⟩)
              (fun b hb => mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hb).2.1, (mem_filter.mp hb).2.2⟩)
              (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun A hA => ⟨A.1, mem_filter.mpr ⟨(mem_L3_filter hL3_def A).1, (mem_filter.mp hA).2.1, (mem_filter.mp hA).2.2⟩, rfl⟩)
          have hsub : B3v.image c3 ⊆ ({c₁, c₂} : Finset (Fin 7)) := by
            intro c hc; obtain ⟨A, hA, rfl⟩ := mem_image.mp hc
            by_contra hnot
            have hne1 : c3 A ≠ c₁ := fun h => hnot (mem_insert.mpr (Or.inl h))
            have hne2 : c3 A ≠ c₂ := fun h => hnot (mem_insert.mpr (Or.inr (mem_singleton.mpr h)))
            have hpos : 0 < b (c3 A) := by rw [hb_def]; exact card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ A, rfl, (mem_filter.mp hA).2.1⟩⟩
            have h0 := hb_other (c3 A) hne1 hne2; omega
          have hinj : Set.InjOn c3 B3v := fun A1 h1 A2 h2 hEq => by
            by_contra hne
            exact hc3 A1 A2 hne ⟨v, mem_inter.mpr ⟨(mem_filter.mp h1).2.2, (mem_filter.mp h2).2.2⟩⟩ hEq
          rw [hcard_eq, ← card_image_of_injOn hinj]
          exact (card_le_card hsub).trans card_le_two
        exact ⟨by omega, Or.inr ⟨hvv0, by omega, by omega⟩⟩
    have hP8_card_le3 : P8.card ≤ 3 := by
      obtain ⟨_, h3w0, _, _, _⟩ := P7_counting_bounds L hsize hlin hcov hb4 hn4 hW12 hL3_lo hL3_hi
      dsimp only at h3w0
      have hsub : P8 ⊆ univ.filter fun v : Fin 13 => d4 v = 0 := fun v hv =>
        mem_filter.mpr ⟨mem_univ v, (hP8_sub_W0 v hv).1⟩
      have := card_le_card hsub; change 3 * (univ.filter fun v : Fin 13 => d4 v = 0).card + _ ≤ 9 at h3w0; omega
    let U := P8.erase v₀
    have hU_le2 : U.card ≤ 2 := by
      have hv0P8 : v₀ ∈ P8 := mem_filter.mpr ⟨mem_univ v₀, by
        have h12 := deg_eq_12_gen L hsize hlin hcov hb4 v₀
        change d2 v₀ + 3 * d4 v₀ + 2 * d3 v₀ = 12 at h12; omega⟩
      rw [card_erase_of_mem hv0P8]; omega
    let cols : Fin 7 → Fin 8 := fun t =>
      if h0 : t.1 = 0 then ⟨7, by omega⟩
      else if h1 : t.1 = 1 then ⟨c₁.1, by have := c₁.2; omega⟩
      else ⟨(col5 ⟨t.1 - 2, by have := t.2; omega⟩).1, by have := (col5 ⟨t.1 - 2, by have := t.2; omega⟩).2; omega⟩
    have hcols_inj : Function.Injective cols := by
      intro i j hij
      dsimp only [cols] at hij
      split_ifs at hij with hi0 hi1 hj0 hj1 hj0' hj1' hj0'' hj1''
      · exact Fin.ext (by omega)
      · have := Fin.mk.inj hij; have := c₁.2; omega
      · have := Fin.mk.inj hij; have := (col5 ⟨j.1 - 2, by have := j.2; omega⟩).2; omega
      · have := Fin.mk.inj hij; have := c₁.2; omega
      · exact Fin.ext (by omega)
      · exact absurd (Fin.ext (Fin.mk.inj hij)).symm (hcol5_ne ⟨j.1 - 2, by have := j.2; omega⟩).1
      · have := Fin.mk.inj hij; have := (col5 ⟨i.1 - 2, by have := i.2; omega⟩).2; omega
      · exact absurd (Fin.ext (Fin.mk.inj hij)) (hcol5_ne ⟨i.1 - 2, by have := i.2; omega⟩).1
      · have heq := hcol5_inj (Fin.ext (Fin.mk.inj hij))
        have := Fin.mk.inj heq; exact Fin.ext (by omega)
    let A : Fin 7 → (Finset (Fin 13)) := fun t =>
      if t.1 ≤ 1 then {v₀}
      else if t.1 ≤ 4 then insert v₀ U
      else if hU2 : U.card = 2 then
        let u1 := (card_eq_two.mp hU2).choose
        let u2 := (card_eq_two.mp hU2).choose_spec.choose
        if t.1 = 5 then {v₀, u1} else {v₀, u2}
      else if t.1 = 5 then insert v₀ U else {v₀}
    let need8 : Fin 13 → ℕ := fun v => if v ∈ P8 then (if v = v₀ then d2 v - 5 else d2 v - 4) else 0
    have hv0_d2 : d2 v₀ = 12 := by
      have h12 := deg_eq_12_gen L hsize hlin hcov hb4 v₀
      change d2 v₀ + 3 * d4 v₀ + 2 * d3 v₀ = 12 at h12; omega
    have hU_notS5 : ∀ u ∈ U, ∀ i : Fin 5, u ∉ S' ⟨(col5 i).1, by have := (col5 i).2; omega⟩ := by
      intro u hu i huS
      rw [hS'_eq_old (col5 i) (hcol5_ne i).1] at huS
      have hd4u : d4 u = 0 := (hP8_sub_W0 u (mem_of_mem_erase hu)).1
      have hpos : 1 ≤ d4 u := by
        rw [← hd4_eq_col5 u]; exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, huS⟩⟩
      omega
    have hv0_notS' : ∀ t : Fin 7, v₀ ∉ S' (cols t) := by
      intro t hv
      dsimp only [S'] at hv
      obtain ⟨B, _, hvB⟩ := mem_biUnion.mp hv
      have h3 := (mem_L3_filter hL3_def B).2; have h4 := hb4 B.1 (mem_L3_filter hL3_def B).1
      by_cases hB4 : B.1.card = 4
      · have : 1 ≤ d4 v₀ := card_pos.mpr ⟨B.1, mem_filter.mpr ⟨(mem_L3_filter hL3_def B).1, hB4, hvB⟩⟩; omega
      · have : 1 ≤ d3 v₀ := card_pos.mpr ⟨B.1, mem_filter.mpr ⟨(mem_L3_filter hL3_def B).1, by omega, hvB⟩⟩; omega
    have hneed8 : ∀ v : Fin 13, need8 v ≤ (univ.filter fun t : Fin 7 => v ∈ A t).card := by
      intro v
      by_cases hv : v ∈ P8
      · by_cases hvv0 : v = v₀
        · subst hvv0
          have hall : ∀ t : Fin 7, v ∈ A t := fun t => by
            dsimp only [A]; split_ifs <;> simp
          have heq : (univ.filter fun t : Fin 7 => v ∈ A t) = univ :=
            eq_of_subset_of_card_le (subset_univ _) (by rw [filter_true_of_mem (fun t _ => hall t)])
          rw [heq, card_univ, Fintype.card_fin]; simp [need8, hv, hv0_d2]
        · have hvU : v ∈ U := mem_erase.mpr ⟨hvv0, hv⟩
          have hd2v : d2 v = 8 := by rcases (hP8_sub_W0 v hv).2 with ⟨h, _⟩ | ⟨_, _, h⟩; exact absurd h hvv0; exact h
          simp only [need8, if_pos hv, if_neg hvv0, hd2v]
          by_cases hU2 : U.card = 2
          · have hsp := (card_eq_two.mp hU2).choose_spec.choose_spec
            have hv12 : v = (card_eq_two.mp hU2).choose ∨ v = (card_eq_two.mp hU2).choose_spec.choose := by
              rw [hsp.2] at hvU; simpa [mem_insert, mem_singleton] using hvU
            rcases hv12 with rfl | rfl
            · have hsub : ({⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩} : Finset (Fin 7)) ⊆
                  univ.filter fun t : Fin 7 => (card_eq_two.mp hU2).choose ∈ A t := by
                intro t ht; simp only [mem_insert, mem_singleton] at ht
                rcases ht with rfl | rfl | rfl | rfl <;>
                  exact mem_filter.mpr ⟨mem_univ _, by simp [A, hU2, hvU]⟩
              have hc := card_le_card hsub; simp at hc; exact hc
            · have hsub : ({⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩} : Finset (Fin 7)) ⊆
                  univ.filter fun t : Fin 7 => (card_eq_two.mp hU2).choose_spec.choose ∈ A t := by
                intro t ht; simp only [mem_insert, mem_singleton] at ht
                rcases ht with rfl | rfl | rfl | rfl <;>
                  exact mem_filter.mpr ⟨mem_univ _, by simp [A, hU2, hvU]⟩
              have hc := card_le_card hsub; simp at hc; exact hc
          · have hsub : ({⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩} : Finset (Fin 7)) ⊆
                univ.filter fun t : Fin 7 => v ∈ A t := by
              intro t ht; simp only [mem_insert, mem_singleton] at ht
              rcases ht with rfl | rfl | rfl | rfl <;>
                exact mem_filter.mpr ⟨mem_univ _, by simp [A, hU2, hvU]⟩
            have hc := card_le_card hsub; simp at hc; exact hc
      · simp [need8, hv]
    have hstair : ∀ t : Fin 7, ∃ (r : ℕ) (f : Fin r → Fin 13),
        Function.Injective f ∧ A t = univ.image f ∧
        ∀ i : Fin r,
          (i.1 + 1) + min
            (univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ f i ∉ S' (cols t')).card
            (need8 (f i) - 1 - (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ f i ∈ A t').card) ≤
            ((L.filter fun e => e.card = 2 ∧ f i ∈ e).filter fun e => Disjoint e (S' (cols t))).card := by
      intro t
      have hav_lb : ∀ v : Fin 13, v ∉ S' (cols t) → d2 v - (S' (cols t)).card ≤
          ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S' (cols t))).card := fun v hv =>
        avail_L2_ge_sub_card L hlin v (S' (cols t)) hv
      refine exists_staircase_enum_add (A t)
        (fun v => ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S' (cols t))).card)
        (fun v => min (univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∉ S' (cols t')).card
            (need8 v - 1 - (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ v ∈ A t').card)) ?_ ?_
      · intro v hv
        have hlt_le : (univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∉ S' (cols t')).card ≤ t.1 := by
          have hsub : (univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∉ S' (cols t')) ⊆
              univ.filter fun t' : Fin 7 => t'.1 < t.1 := fun x hx => mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2.1⟩
          calc _ ≤ (univ.filter fun t' : Fin 7 => t'.1 < t.1).card := card_le_card hsub
            _ = t.1 := by
                have heq : (univ.filter fun t' : Fin 7 => t'.1 < t.1) =
                    (Finset.range t.1).attach.image fun k => ⟨k.1, lt_trans (mem_range.mp k.2) t.2⟩ := by
                  ext x; simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach]
                  constructor
                  · intro hx; exact ⟨⟨x.1, mem_range.mpr hx⟩, rfl⟩
                  · rintro ⟨⟨k, hk⟩, hkx⟩; rw [← hkx]; exact mem_range.mp hk
                rw [heq, card_image_of_injective _ (fun x y h => Subtype.ext (Fin.mk.inj h)), card_attach, card_range]
        by_cases ht1 : t.1 ≤ 1
        · have hv0 : v = v₀ := by simp only [A, if_pos ht1, mem_singleton] at hv; exact hv
          subst hv0
          have hw6 : (S' (cols t)).card ≤ 6 := by
            dsimp only [cols]; split_ifs with h0 h1; exact hS'_w6_a; exact hS'_w6_b; omega
          have := hav_lb v (hv0_notS' t); omega
        · have htw4 : (S' (cols t)).card = 4 := by
            dsimp only [cols]; rw [dif_neg (by omega), dif_neg (by omega),
              hS'_eq_old _ (hcol5_ne ⟨t.1 - 2, by have := t.2; omega⟩).1, hcol5_w4]
          by_cases hvv0 : v = v₀
          · subst hvv0
            have := hav_lb v (hv0_notS' t); omega
          · have hvU : v ∈ U := by
              dsimp only [A] at hv; rw [if_neg ht1] at hv
              split_ifs at hv with h4 hU2 h5 h5'
              · exact (mem_insert.mp hv).resolve_left hvv0
              · have hsp := (card_eq_two.mp hU2).choose_spec.choose_spec.2
                have hv' : v = (card_eq_two.mp hU2).choose := by simpa [mem_insert, mem_singleton, hvv0] using hv
                rw [hsp, hv']; exact mem_insert_self _ _
              · have hsp := (card_eq_two.mp hU2).choose_spec.choose_spec.2
                have hv' : v = (card_eq_two.mp hU2).choose_spec.choose := by simpa [mem_insert, mem_singleton, hvv0] using hv
                rw [hsp, hv']; exact mem_insert_of_mem (mem_singleton_self _)
              · exact (mem_insert.mp hv).resolve_left hvv0
              · exact absurd (mem_singleton.mp hv) hvv0
            have hvP8 : v ∈ P8 := mem_of_mem_erase hvU
            have hd2v : d2 v = 8 := by rcases (hP8_sub_W0 v hvP8).2 with ⟨h, _⟩ | ⟨_, _, h⟩; exact absurd h hvv0; exact h
            have hvnotS : v ∉ S' (cols t) := by
              dsimp only [cols]; rw [dif_neg (by omega), dif_neg (by omega)]
              exact hU_notS5 v hvU ⟨t.1 - 2, by have := t.2; omega⟩
            have := hav_lb v hvnotS
            have hnv : need8 v = 4 := by simp [need8, hvP8, hvv0, hd2v]
            omega
      · intro k
        have hlt_le : ∀ v : Fin 13, (univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∉ S' (cols t')).card ≤ t.1 := fun v => by
          have hsub : (univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∉ S' (cols t')) ⊆
              univ.filter fun t' : Fin 7 => t'.1 < t.1 := fun x hx => mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2.1⟩
          calc _ ≤ (univ.filter fun t' : Fin 7 => t'.1 < t.1).card := card_le_card hsub
            _ = t.1 := by
                have heq : (univ.filter fun t' : Fin 7 => t'.1 < t.1) =
                    (Finset.range t.1).attach.image fun k => ⟨k.1, lt_trans (mem_range.mp k.2) t.2⟩ := by
                  ext x; simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach]
                  constructor
                  · intro hx; exact ⟨⟨x.1, mem_range.mpr hx⟩, rfl⟩
                  · rintro ⟨⟨k, hk⟩, hkx⟩; rw [← hkx]; exact mem_range.mp hk
                rw [heq, card_image_of_injective _ (fun x y h => Subtype.ext (Fin.mk.inj h)), card_attach, card_range]
        by_cases ht1 : t.1 ≤ 1
        · have hAt : A t = {v₀} := by simp [A, ht1]
          have hw6 : (S' (cols t)).card ≤ 6 := by
            dsimp only [cols]; split_ifs with h0 h1; exact hS'_w6_a; exact hS'_w6_b; omega
          by_cases hk0 : k = 0
          · subst hk0; refine le_trans (le_of_eq ?_) (Nat.zero_le _); rw [card_eq_zero, eq_empty_iff_forall_notMem]
            intro v hv; have hv0 : v = v₀ := by rw [hAt] at hv; exact mem_singleton.mp (mem_filter.mp hv).1
            subst hv0; have h1 := hav_lb v (hv0_notS' t); have h2 := hlt_le v; have h3 := (mem_filter.mp hv).2; omega
          · exact (card_le_card (filter_subset _ _)).trans (by rw [hAt, card_singleton]; omega)
        · have htw4 : (S' (cols t)).card = 4 := by
            dsimp only [cols]; rw [dif_neg (by omega), dif_neg (by omega),
              hS'_eq_old _ (hcol5_ne ⟨t.1 - 2, by have := t.2; omega⟩).1, hcol5_w4]
          have hv0_sc : 8 - t.1 ≤
              ((L.filter fun e => e.card = 2 ∧ v₀ ∈ e).filter fun e => Disjoint e (S' (cols t))).card -
              min (univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v₀ ∉ S' (cols t')).card
                  (need8 v₀ - 1 - (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ v₀ ∈ A t').card) := by
            have h1 := hav_lb v₀ (hv0_notS' t); have h2 := hlt_le v₀; omega
          have hu_sc : ∀ u ∈ A t, u ≠ v₀ →
              (if t.1 ≤ 4 then 6 - t.1 else 1) ≤
              ((L.filter fun e => e.card = 2 ∧ u ∈ e).filter fun e => Disjoint e (S' (cols t))).card -
              min (univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ u ∉ S' (cols t')).card
                  (need8 u - 1 - (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ u ∈ A t').card) := by
            intro u hu huv0
            have huU : u ∈ U := by
              dsimp only [A] at hu; rw [if_neg ht1] at hu
              split_ifs at hu with h4 hU2 h5 h5'
              · exact (mem_insert.mp hu).resolve_left huv0
              · have hsp := (card_eq_two.mp hU2).choose_spec.choose_spec.2
                have hu' : u = (card_eq_two.mp hU2).choose := by simpa [mem_insert, mem_singleton, huv0] using hu
                rw [hsp, hu']; exact mem_insert_self _ _
              · have hsp := (card_eq_two.mp hU2).choose_spec.choose_spec.2
                have hu' : u = (card_eq_two.mp hU2).choose_spec.choose := by simpa [mem_insert, mem_singleton, huv0] using hu
                rw [hsp, hu']; exact mem_insert_of_mem (mem_singleton_self _)
              · exact (mem_insert.mp hu).resolve_left huv0
              · exact absurd (mem_singleton.mp hu) huv0
            have huP8 : u ∈ P8 := mem_of_mem_erase huU
            have hd2u : d2 u = 8 := by rcases (hP8_sub_W0 u huP8).2 with ⟨h, _⟩ | ⟨_, _, h⟩; exact absurd h huv0; exact h
            have hunotS : u ∉ S' (cols t) := by
              dsimp only [cols]; rw [dif_neg (by omega), dif_neg (by omega)]
              exact hU_notS5 u huU ⟨t.1 - 2, by have := t.2; omega⟩
            have h1 := hav_lb u hunotS
            have hnu : need8 u = 4 := by simp [need8, huP8, huv0, hd2u]
            split_ifs with ht4
            ·
              have hfut : 5 - t.1 ≤ (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ u ∈ A t').card := by
                have h56 : ∃ t56 : Fin 7, 5 ≤ t56.1 ∧ u ∈ A t56 := by
                  by_cases hU2 : U.card = 2
                  · have hsp := (card_eq_two.mp hU2).choose_spec.choose_spec
                    have hu12 : u = (card_eq_two.mp hU2).choose ∨ u = (card_eq_two.mp hU2).choose_spec.choose := by
                      rw [hsp.2] at huU; simpa [mem_insert, mem_singleton] using huU
                    rcases hu12 with rfl | rfl
                    · exact ⟨⟨5, by omega⟩, by simp, by simp [A, hU2]⟩
                    · exact ⟨⟨6, by omega⟩, by simp, by simp [A, hU2]⟩
                  · exact ⟨⟨5, by omega⟩, by simp, by simp [A, hU2, huU]⟩
                obtain ⟨t56, ht56_5, hu56⟩ := h56
                have ht_vals : t.1 = 2 ∨ t.1 = 3 ∨ t.1 = 4 := by omega
                rcases ht_vals with h2 | h3 | h4
                · have hsub : ({⟨3, by omega⟩, ⟨4, by omega⟩, t56} : Finset (Fin 7)) ⊆
                      univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ u ∈ A t' := by
                    intro x hx; simp only [mem_insert, mem_singleton] at hx
                    rcases hx with rfl | rfl | rfl
                    · exact mem_filter.mpr ⟨mem_univ _, by dsimp; omega, by simp [A, huU]⟩
                    · exact mem_filter.mpr ⟨mem_univ _, by dsimp; omega, by simp [A, huU]⟩
                    · exact mem_filter.mpr ⟨mem_univ _, by omega, hu56⟩
                  have hc := card_le_card hsub
                  rw [card_insert_of_notMem (by intro h; simp only [mem_insert, mem_singleton] at h; rcases h with h | h; exact absurd (Fin.mk.inj h) (by omega); have := congrArg Fin.val h; dsimp at this; omega),
                      card_insert_of_notMem (by intro h; have := congrArg Fin.val (mem_singleton.mp h); dsimp at this; omega),
                      card_singleton] at hc; omega
                · have hsub : ({⟨4, by omega⟩, t56} : Finset (Fin 7)) ⊆
                      univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ u ∈ A t' := by
                    intro x hx; simp only [mem_insert, mem_singleton] at hx
                    rcases hx with rfl | rfl
                    · exact mem_filter.mpr ⟨mem_univ _, by dsimp; omega, by simp [A, huU]⟩
                    · exact mem_filter.mpr ⟨mem_univ _, by omega, hu56⟩
                  have hc := card_le_card hsub
                  rw [card_insert_of_notMem (by intro h; have := congrArg Fin.val (mem_singleton.mp h); dsimp at this; omega),
                      card_singleton] at hc; omega
                · have hsub : ({t56} : Finset (Fin 7)) ⊆ univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ u ∈ A t' :=
                    singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, by omega, hu56⟩)
                  have hc := card_le_card hsub; rw [card_singleton] at hc; omega
              omega
            · omega
          have hAt_card : (A t).card ≤ (if t.1 ≤ 4 then 3 else 2) := by
            dsimp only [A]; rw [if_neg ht1]
            split_ifs with h4 hU2 h5 h5'
            · exact (card_insert_le _ _).trans (by omega)
            · exact (card_insert_le _ _).trans (by simp)
            · exact (card_insert_le _ _).trans (by simp)
            · have hU1 : U.card ≤ 1 := by omega
              exact (card_insert_le _ _).trans (by omega)
            · simp
          by_cases ht4 : t.1 ≤ 4
          ·
            by_cases hk1 : k ≤ 1
            · refine le_trans (le_of_eq ?_) (Nat.zero_le _); rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro v hv
              have hsc := (mem_filter.mp hv).2
              by_cases hvv0 : v = v₀
              · subst hvv0; omega
              · have := hu_sc v (mem_filter.mp hv).1 hvv0; rw [if_pos ht4] at this; omega
            · by_cases hk2 : k = 2
              ·
                have hsub : (A t).filter (fun v =>
                    ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S' (cols t))).card -
                    min (univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∉ S' (cols t')).card
                        (need8 v - 1 - (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ v ∈ A t').card) ≤ k) ⊆ U := by
                  intro v hv
                  have hvA := (mem_filter.mp hv).1; have hsc := (mem_filter.mp hv).2
                  have hne0 : v ≠ v₀ := fun h => by subst h; omega
                  dsimp only [A] at hvA; rw [if_neg ht1, if_pos ht4] at hvA
                  exact (mem_insert.mp hvA).resolve_left hne0
                exact (card_le_card hsub).trans (by omega)
              · exact (card_le_card (filter_subset _ _)).trans (by rw [if_pos ht4] at hAt_card; omega)
          ·
            by_cases hk0 : k = 0
            · subst hk0; refine le_trans (le_of_eq ?_) (Nat.zero_le _); rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro v hv
              have hsc := (mem_filter.mp hv).2
              by_cases hvv0 : v = v₀
              · subst hvv0; omega
              · have := hu_sc v (mem_filter.mp hv).1 hvv0; rw [if_neg ht4] at this; omega
            · by_cases hk1 : k = 1
              ·
                have hsub : (A t).filter (fun v =>
                    ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S' (cols t))).card -
                    min (univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∉ S' (cols t')).card
                        (need8 v - 1 - (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ v ∈ A t').card) ≤ k) ⊆ (A t).erase v₀ := by
                  intro v hv
                  have hvA := (mem_filter.mp hv).1; have hsc := (mem_filter.mp hv).2
                  exact mem_erase.mpr ⟨fun h => by subst h; omega, hvA⟩
                have hv0At : v₀ ∈ A t := by dsimp only [A]; split_ifs <;> simp
                have hc := card_le_card hsub
                rw [card_erase_of_mem hv0At] at hc; rw [if_neg ht4] at hAt_card; omega
              · exact (card_le_card (filter_subset _ _)).trans (by rw [if_neg ht4] at hAt_card; omega)
    obtain ⟨N0, hN0_sub, hN0_match, hN0_disjS, hN0_pdisj, hN0_cov⟩ :=
      build_precover_dynamic_future L S' cols hcols_inj need8 A hneed8 hstair
    let c3'L : ↑(L.filter fun b => 3 ≤ b.card) → Fin 8 := fun A => c3' ⟨A.1, hL3_def.symm ▸ A.2⟩
    have hc3'L : ∀ A B : ↑(L.filter fun b => 3 ≤ b.card), A ≠ B → (A.1 ∩ B.1).Nonempty → c3'L A ≠ c3'L B := fun A B hne hi =>
      hc3' ⟨A.1, hL3_def.symm ▸ A.2⟩ ⟨B.1, hL3_def.symm ▸ B.2⟩ (fun h => hne (Subtype.ext (Subtype.mk.inj h))) hi
    have hN0_disjB : ∀ B : ↑(L.filter fun b => 3 ≤ b.card), ∀ e ∈ N0 (c3'L B), Disjoint B.1 e := fun B e he => by
      have hBsub : B.1 ⊆ S' (c3'L B) := fun x hx =>
        mem_biUnion.mpr ⟨⟨B.1, hL3_def.symm ▸ B.2⟩, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hx⟩
      exact (hN0_disjS (c3'L B) e he).symm.mono_left hBsub
    refine extremal_close_of_precover L hsize hlin hcov hb4 hMcore (by omega) c3'L hc3'L N0
      hN0_sub hN0_match hN0_disjB hN0_pdisj P8 v₀ ?_ ?_ ?_ ?_
    · intro v hv
      set a := ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N0).card
      set b := ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ univ.biUnion N0).card
      have hsp : a + b = (L.filter fun e => e.card = 2 ∧ v ∈ e).card :=
        card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ v ∈ e) (univ.biUnion N0)
      have hcov' := hN0_cov v; simp only [need8, if_pos hv] at hcov'
      change (if v = v₀ then (L.filter fun e => e.card = 2 ∧ v ∈ e).card - 5 else (L.filter fun e => e.card = 2 ∧ v ∈ e).card - 4) ≤ b at hcov'
      rw [← hsp] at hcov'; split_ifs at hcov' <;> omega
    · intro v hv hne
      set a := ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N0).card
      set b := ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ univ.biUnion N0).card
      have hsp : a + b = (L.filter fun e => e.card = 2 ∧ v ∈ e).card :=
        card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ v ∈ e) (univ.biUnion N0)
      have hcov' := hN0_cov v; simp only [need8, if_pos hv, if_neg hne] at hcov'
      change (L.filter fun e => e.card = 2 ∧ v ∈ e).card - 4 ≤ b at hcov'; rw [← hsp] at hcov'; omega
    ·
      intro u hu w hw _
      have h4u : 4 ≤ 2 * d4 u + d3 u := by
        have h12 := deg_eq_12_gen L hsize hlin hcov hb4 u
        change d2 u + 3 * d4 u + 2 * d3 u = 12 at h12
        have hu5 : d2 u ≤ 5 := by by_contra hgt; exact hu (mem_filter.mpr ⟨mem_univ u, by omega⟩)
        have huv0 : u ≠ v₀ := fun h => by subst h; omega
        have hd3u := hd3_ge2_of_inter u (hSc1_eq ▸ mem_erase.mpr ⟨huv0, mem_univ u⟩) (hSc2_eq ▸ mem_erase.mpr ⟨huv0, mem_univ u⟩)
        omega
      have h4w : 4 ≤ 2 * d4 w + d3 w := by
        have h12 := deg_eq_12_gen L hsize hlin hcov hb4 w
        change d2 w + 3 * d4 w + 2 * d3 w = 12 at h12
        have hw5 : d2 w ≤ 5 := by by_contra hgt; exact hw (mem_filter.mpr ⟨mem_univ w, by omega⟩)
        have hwv0 : w ≠ v₀ := fun h => by subst h; omega
        have hd3w := hd3_ge2_of_inter w (hSc1_eq ▸ mem_erase.mpr ⟨hwv0, mem_univ w⟩) (hSc2_eq ▸ mem_erase.mpr ⟨hwv0, mem_univ w⟩)
        omega
      change 8 - 2 < (2 * d4 u + d3 u) + (2 * d4 w + d3 w); omega
    · intro N; dsimp only; intro _ _ u hu
      have hu5 : d2 u ≤ 5 := by by_contra hgt; exact hu (mem_filter.mpr ⟨mem_univ u, by omega⟩)
      exact (card_le_card sdiff_subset).trans (by change d2 u ≤ 13 - 8; omega)
  ·
    push Not at hw00
    let P7 := univ.filter fun v : Fin 13 => 7 ≤ d2 v
    by_cases hP7e : P7 = ∅
    · let c3L : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7 := fun A => c3 ⟨A.1, hL3_def.symm ▸ A.2⟩
      have hc3L : ∀ A B : ↑(L.filter fun b => 3 ≤ b.card), A ≠ B → (A.1 ∩ B.1).Nonempty → c3L A ≠ c3L B := fun A B hne hi =>
        hc3 ⟨A.1, hL3_def.symm ▸ A.2⟩ ⟨B.1, hL3_def.symm ▸ B.2⟩ (fun h => hne (Subtype.ext (Subtype.mk.inj h))) hi
      refine extremal_close_of_precover L hsize hlin hcov hb4 hMcore (by omega) c3L hc3L (fun _ => ∅)
        (fun _ => empty_subset _) (fun _ _ h => absurd h (notMem_empty _))
        (fun _ _ h => absurd h (notMem_empty _)) (fun _ _ _ => disjoint_empty_left _)
        ∅ ⟨0, by omega⟩ (fun _ h => absurd h (notMem_empty _)) (fun _ h => absurd h (notMem_empty _)) ?_ ?_
      · intro u _ w _ _
        have h3u : 3 ≤ 2 * d4 u + d3 u := by
          have h12 := deg_eq_12_gen L hsize hlin hcov hb4 u
          change d2 u + 3 * d4 u + 2 * d3 u = 12 at h12
          have hu6 : d2 u ≤ 6 := by
            by_contra hgt; have hv : u ∈ P7 := mem_filter.mpr ⟨mem_univ u, by omega⟩
            rw [hP7e] at hv; exact notMem_empty u hv
          omega
        have h3w : 3 ≤ 2 * d4 w + d3 w := by
          have h12 := deg_eq_12_gen L hsize hlin hcov hb4 w
          change d2 w + 3 * d4 w + 2 * d3 w = 12 at h12
          have hw6 : d2 w ≤ 6 := by
            by_contra hgt; have hv : w ∈ P7 := mem_filter.mpr ⟨mem_univ w, by omega⟩
            rw [hP7e] at hv; exact notMem_empty w hv
          omega
        change 7 - 2 < (2 * d4 u + d3 u) + (2 * d4 w + d3 w); omega
      · intro N; dsimp only; intro _ _ u _
        have hu6 : d2 u ≤ 6 := by
          by_contra hgt; have hv : u ∈ P7 := mem_filter.mpr ⟨mem_univ u, by omega⟩
          rw [hP7e] at hv; exact notMem_empty u hv
        exact (card_le_card sdiff_subset).trans (by change d2 u ≤ 13 - 7; omega)
    · have hP7ne : P7.Nonempty := nonempty_iff_ne_empty.mpr hP7e
      obtain ⟨s, hsP, hsmax⟩ := exists_max_image P7 d2 hP7ne
      obtain ⟨_, h3w0, _, htypes, _⟩ := P7_counting_bounds L hsize hlin hcov hb4 hn4 hW12 hL3_lo hL3_hi
      dsimp only at h3w0 htypes
      change ∀ v ∈ P7, (d4 v = 0 ∧ d3 v = 0 ∧ d2 v = 12) ∨ (d4 v = 0 ∧ d3 v = 1 ∧ d2 v = 10) ∨
          (d4 v = 1 ∧ d3 v = 0 ∧ d2 v = 9) ∨ (d4 v = 0 ∧ d3 v = 2 ∧ d2 v = 8) ∨
          (d4 v = 1 ∧ d3 v = 1 ∧ d2 v = 7) at htypes
      have hP7_le4 : P7.card ≤ 4 := by
        have hW1_le2 : (P7.filter fun v => d4 v = 1).card ≤ 2 := by
          have hsub : P7.filter (fun v => d4 v = 1) ⊆ (univ \ S c₁) ∪ (univ \ S c₂) := fun v hv => by
            have hvP := (mem_filter.mp hv).1; have hd4v := (mem_filter.mp hv).2
            have hd3le1 : d3 v ≤ 1 := by
              rcases htypes v hvP with ⟨h4,_⟩ | ⟨h4,_⟩ | ⟨h4,h3,_⟩ | ⟨h4,_⟩ | ⟨h4,h3,_⟩ <;> omega
            by_cases h1 : v ∈ S c₁
            · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ v, fun h2 => by have := hd3_ge2_of_inter v h1 h2; omega⟩)
            · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ v, h1⟩)
          have hc1 : (univ \ S c₁).card = 1 := by
            have h := card_sdiff_add_card_eq_card (subset_univ (S c₁)); rw [card_univ, Fintype.card_fin, hw1] at h; omega
          have hc2 : (univ \ S c₂).card = 1 := by
            have h := card_sdiff_add_card_eq_card (subset_univ (S c₂)); rw [card_univ, Fintype.card_fin, hw2] at h; omega
          exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
        have hP_split : (P7.filter fun v => d4 v = 0).card + (P7.filter fun v => d4 v = 1).card = P7.card := by
          have hu : P7 = (P7.filter fun v => d4 v = 0) ∪ (P7.filter fun v => d4 v = 1) := by
            ext v; simp only [mem_union, mem_filter]
            constructor
            · intro hv; rcases htypes v hv with ⟨h4,_⟩ | ⟨h4,_⟩ | ⟨h4,_⟩ | ⟨h4,_⟩ | ⟨h4,_⟩
              · exact Or.inl ⟨hv, h4⟩
              · exact Or.inl ⟨hv, h4⟩
              · exact Or.inr ⟨hv, h4⟩
              · exact Or.inl ⟨hv, h4⟩
              · exact Or.inr ⟨hv, h4⟩
            · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
          have hd : Disjoint (P7.filter fun v => d4 v = 0) (P7.filter fun v => d4 v = 1) :=
            disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
          conv_rhs => rw [hu, card_union_of_disjoint hd]
        have h0le : (P7.filter fun v => d4 v = 0).card ≤ (univ.filter fun v : Fin 13 => d4 v = 0).card :=
          card_le_card fun v hv => mem_filter.mpr ⟨mem_univ v, (mem_filter.mp hv).2⟩
        have h1le : (P7.filter fun v => d4 v = 1).card ≤ (univ.filter fun v : Fin 13 => d4 v = 1).card :=
          card_le_card fun v hv => mem_filter.mpr ⟨mem_univ v, (mem_filter.mp hv).2⟩
        change 3 * (univ.filter fun v : Fin 13 => d4 v = 0).card + (univ.filter fun v : Fin 13 => d4 v = 1).card ≤ 9 at h3w0
        omega
      let need7 : Fin 13 → ℕ := fun v => if v ∈ P7 then (if v = s then d2 v - 6 else d2 v - 5) else 0
      have hfree5 : ∀ v ∈ P7, need7 v ≤ (univ.filter fun i : Fin 5 => v ∉ S (col5 i)).card := by
        intro v hv
        have hcomp : (univ.filter fun i : Fin 5 => v ∈ S (col5 i)).card +
            (univ.filter fun i : Fin 5 => v ∉ S (col5 i)).card = 5 := by
          have hu : (univ : Finset (Fin 5)) = (univ.filter fun i : Fin 5 => v ∈ S (col5 i)) ∪
              (univ.filter fun i : Fin 5 => v ∉ S (col5 i)) := by ext i; simp [em]
          have hd : Disjoint (univ.filter fun i : Fin 5 => v ∈ S (col5 i)) (univ.filter fun i : Fin 5 => v ∉ S (col5 i)) :=
            disjoint_left.mpr fun i h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
          have hc := congrArg Finset.card hu
          rw [card_union_of_disjoint hd, card_univ, Fintype.card_fin] at hc; exact hc.symm
        rw [hd4_eq_col5 v] at hcomp
        simp only [need7, if_pos hv]
        rcases htypes v hv with ⟨h4, h3, _⟩ | ⟨h4, _, h2⟩ | ⟨h4, _, h2⟩ | ⟨h4, _, h2⟩ | ⟨h4, _, h2⟩
        · exact absurd h3 (hw00 v h4)
        · split_ifs <;> omega
        · split_ifs <;> omega
        · split_ifs <;> omega
        · split_ifs <;> omega
      let All5 : Finset (Fin 5 → (Finset (Fin 13))) := Fintype.piFinset fun _ : Fin 5 => P7.powerset
      let Sched5 : Finset (Fin 5 → (Finset (Fin 13))) :=
        All5.filter fun A5 => (∀ i, ∀ v ∈ A5 i, v ∉ S (col5 i)) ∧
          (∀ v ∈ P7, (univ.filter fun i : Fin 5 => v ∈ A5 i).card = need7 v)
      have hS5ne : Sched5.Nonempty := by
        have hpick : ∀ v : Fin 13, ∃ Cs : Finset (Fin 5), Cs ⊆ (univ.filter fun i : Fin 5 => v ∉ S (col5 i)) ∧ Cs.card = need7 v := fun v => by
          by_cases hv : v ∈ P7; exact exists_subset_card_eq (hfree5 v hv); exact ⟨∅, empty_subset _, by simp [need7, hv]⟩
        let A0 : Fin 5 → (Finset (Fin 13)) := fun i => P7.filter fun v => i ∈ (hpick v).choose
        refine ⟨A0, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => mem_powerset.mpr (filter_subset _ P7),
          fun i v hv => (mem_filter.mp ((hpick v).choose_spec.1 (mem_filter.mp hv).2)).2,
          fun v hv => by
            have heq : (univ.filter fun i : Fin 5 => v ∈ A0 i) = (hpick v).choose := by
              ext i; simp only [A0, mem_filter, mem_univ, true_and, hv]
            rw [heq]; exact (hpick v).choose_spec.2⟩⟩
      obtain ⟨A5, hA5S, hA5min⟩ := exists_min_image Sched5 (fun F => ∑ i : Fin 5, (F i).card ^ 2) hS5ne
      have hA5sub : ∀ i, A5 i ⊆ P7 := fun i => mem_powerset.mp (Fintype.mem_piFinset.mp (mem_filter.mp hA5S).1 i)
      obtain ⟨hA5val, hA5deg⟩ := (mem_filter.mp hA5S).2
      have hP7_sum_le : (P7.card = 4 → ∑ i : Fin 5, (A5 i).card ≤ 13) := by
        intro h4
        have hW1_le2 : (P7.filter fun v => d4 v = 1).card ≤ 2 := by
          have hsub : P7.filter (fun v => d4 v = 1) ⊆ (univ \ S c₁) ∪ (univ \ S c₂) := fun v hv => by
            have hvP := (mem_filter.mp hv).1; have hd4v := (mem_filter.mp hv).2
            have hd3le1 : d3 v ≤ 1 := by
              rcases htypes v hvP with ⟨h4,_⟩ | ⟨h4,_⟩ | ⟨h4,h3,_⟩ | ⟨h4,_⟩ | ⟨h4,h3,_⟩ <;> omega
            by_cases h1 : v ∈ S c₁
            · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ v, fun h2 => by have := hd3_ge2_of_inter v h1 h2; omega⟩)
            · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ v, h1⟩)
          have hc1 : (univ \ S c₁).card = 1 := by
            have h := card_sdiff_add_card_eq_card (subset_univ (S c₁)); rw [card_univ, Fintype.card_fin, hw1] at h; omega
          have hc2 : (univ \ S c₂).card = 1 := by
            have h := card_sdiff_add_card_eq_card (subset_univ (S c₂)); rw [card_univ, Fintype.card_fin, hw2] at h; omega
          exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
        have hP_split : (P7.filter fun v => d4 v = 0).card + (P7.filter fun v => d4 v = 1).card = P7.card := by
          have hu : P7 = (P7.filter fun v => d4 v = 0) ∪ (P7.filter fun v => d4 v = 1) := by
            ext v; simp only [mem_union, mem_filter]
            constructor
            · intro hv; rcases htypes v hv with ⟨h4,_⟩ | ⟨h4,_⟩ | ⟨h4,_⟩ | ⟨h4,_⟩ | ⟨h4,_⟩
              · exact Or.inl ⟨hv, h4⟩
              · exact Or.inl ⟨hv, h4⟩
              · exact Or.inr ⟨hv, h4⟩
              · exact Or.inl ⟨hv, h4⟩
              · exact Or.inr ⟨hv, h4⟩
            · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
          have hd : Disjoint (P7.filter fun v => d4 v = 0) (P7.filter fun v => d4 v = 1) :=
            disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
          conv_rhs => rw [hu, card_union_of_disjoint hd]
        have h0le : (P7.filter fun v => d4 v = 0).card ≤ (univ.filter fun v : Fin 13 => d4 v = 0).card :=
          card_le_card fun v hv => mem_filter.mpr ⟨mem_univ v, (mem_filter.mp hv).2⟩
        have h1le : (P7.filter fun v => d4 v = 1).card ≤ (univ.filter fun v : Fin 13 => d4 v = 1).card :=
          card_le_card fun v hv => mem_filter.mpr ⟨mem_univ v, (mem_filter.mp hv).2⟩
        change 3 * (univ.filter fun v : Fin 13 => d4 v = 0).card + (univ.filter fun v : Fin 13 => d4 v = 1).card ≤ 9 at h3w0
        have hW0_eq2 : (P7.filter fun v => d4 v = 0).card = 2 := by omega
        have hW1_eq2 : (P7.filter fun v => d4 v = 1).card = 2 := by omega
        have hW0_d2_8 : ∀ v ∈ P7, d4 v = 0 → d2 v = 8 := by
          intro v hv hd4v
          have hsub : P7.filter (fun x => d4 x = 1) ⊆ (univ \ S c₁) ∪ (univ \ S c₂) := fun x hx => by
            have hxP := (mem_filter.mp hx).1; have hd4x := (mem_filter.mp hx).2
            have hd3le1 : d3 x ≤ 1 := by
              rcases htypes x hxP with ⟨h4,_⟩ | ⟨h4,_⟩ | ⟨h4,h3,_⟩ | ⟨h4,_⟩ | ⟨h4,h3,_⟩ <;> omega
            by_cases h1 : x ∈ S c₁
            · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ x, fun h2 => by have := hd3_ge2_of_inter x h1 h2; omega⟩)
            · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ x, h1⟩)
          have hc1 : (univ \ S c₁).card = 1 := by
            have h := card_sdiff_add_card_eq_card (subset_univ (S c₁)); rw [card_univ, Fintype.card_fin, hw1] at h; omega
          have hc2 : (univ \ S c₂).card = 1 := by
            have h := card_sdiff_add_card_eq_card (subset_univ (S c₂)); rw [card_univ, Fintype.card_fin, hw2] at h; omega
          have heqU : P7.filter (fun x => d4 x = 1) = (univ \ S c₁) ∪ (univ \ S c₂) :=
            eq_of_subset_of_card_le hsub ((card_union_le _ _).trans (by omega))
          have hv_notU : v ∉ (univ \ S c₁) ∪ (univ \ S c₂) := fun hmem => by
            rw [← heqU] at hmem; have := (mem_filter.mp hmem).2; omega
          have hv1 : v ∈ S c₁ := by by_contra h; exact hv_notU (mem_union_left _ (mem_sdiff.mpr ⟨mem_univ v, h⟩))
          have hv2 : v ∈ S c₂ := by by_contra h; exact hv_notU (mem_union_right _ (mem_sdiff.mpr ⟨mem_univ v, h⟩))
          have hd3v := hd3_ge2_of_inter v hv1 hv2
          have h7v : 7 ≤ d2 v := (mem_filter.mp hv).2
          have h12 := deg_eq_12_gen L hsize hlin hcov hb4 v
          change d2 v + 3 * d4 v + 2 * d3 v = 12 at h12; omega
        have hsum_A5 : ∑ i : Fin 5, (A5 i).card = ∑ v ∈ P7, need7 v := by
          have h1 : ∑ i : Fin 5, (A5 i).card = ∑ v ∈ P7, (univ.filter fun i : Fin 5 => v ∈ A5 i).card := by
            simp only [card_eq_sum_ones]
            have hL : ∀ i : Fin 5, ∑ _v ∈ A5 i, 1 = ∑ v ∈ P7, if v ∈ A5 i then 1 else 0 := fun i => by
              rw [← sum_filter]; refine sum_congr ?_ fun _ _ => rfl
              ext v; simp only [mem_filter]; exact ⟨fun h => ⟨hA5sub i h, h⟩, fun h => h.2⟩
            rw [sum_congr rfl fun i _ => hL i, sum_comm]
            refine sum_congr rfl fun v _ => by rw [← sum_filter]
          rw [h1]; exact sum_congr rfl fun v hv => hA5deg v hv
        rw [hsum_A5]
        have hsum_d2 : ∑ v ∈ P7, d2 v ≤ 34 := by
          have hpt : ∀ v ∈ P7, d2 v ≤ 8 + (if d4 v = 1 then 1 else 0) := fun v hv => by
            by_cases h0 : d4 v = 0
            · rw [if_neg (by omega), hW0_d2_8 v hv h0]
            · rcases htypes v hv with ⟨h4,_⟩ | ⟨h4,_⟩ | ⟨h4,_,h2⟩ | ⟨h4,_⟩ | ⟨h4,_,h2⟩
              · exact absurd h4 h0
              · exact absurd h4 h0
              · rw [if_pos h4, h2]
              · exact absurd h4 h0
              · rw [if_pos h4, h2]; omega
          have hs := sum_le_sum hpt
          rw [sum_add_distrib, sum_const, h4, smul_eq_mul, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one, hW1_eq2] at hs
          omega
        have hsum_need : ∑ v ∈ P7, need7 v + 5 * P7.card + 1 = ∑ v ∈ P7, d2 v := by
          have hpt : ∀ v ∈ P7, need7 v + 5 + (if v = s then 1 else 0) = d2 v := fun v hv => by
            have h7 := (mem_filter.mp hv).2; simp only [need7, if_pos hv]; split_ifs <;> omega
          have hs := sum_congr rfl hpt
          rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_comm P7.card 5,
              sum_ite_eq' P7 s (fun _ => 1), if_pos hsP] at hs
          omega
        omega
      have hA5_swap : ∀ i j : Fin 5, ∀ v ∈ A5 i, v ∉ A5 j → v ∉ S (col5 j) → (A5 i).card ≤ (A5 j).card + 1 := by
        intro i j v hvi hvj hvSj
        have hij : i ≠ j := fun h => hvj (h ▸ hvi)
        let F' : Fin 5 → (Finset (Fin 13)) := fun t => if t = i then (A5 i).erase v else if t = j then insert v (A5 j) else A5 t
        have hF'S : F' ∈ Sched5 := by
          refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun t => mem_powerset.mpr ?_, fun t u hu => ?_, fun u hu => ?_⟩
          · dsimp only [F']; split_ifs with h1 h2
            · exact (erase_subset _ _).trans (hA5sub i)
            · exact insert_subset (hA5sub i hvi) (hA5sub j)
            · exact hA5sub t
          · dsimp only [F'] at hu; split_ifs at hu with h1 h2
            · subst h1; exact hA5val t u (mem_of_mem_erase hu)
            · subst h2; rcases mem_insert.mp hu with rfl | hu2; exact hvSj; exact hA5val t u hu2
            · exact hA5val t u hu
          · by_cases huv : u = v
            · subst huv
              have hfeq : (univ.filter fun t : Fin 5 => u ∈ F' t) = insert j ((univ.filter fun t : Fin 5 => u ∈ A5 t).erase i) := by
                ext t; simp only [F', mem_filter, mem_univ, true_and, mem_insert, mem_erase]
                by_cases h1 : t = i; subst h1; simp [hij]
                by_cases h2 : t = j; subst h2; simp [h1]
                simp [h1, h2]
              have hnot : j ∉ (univ.filter fun t : Fin 5 => u ∈ A5 t).erase i :=
                fun h => hvj (mem_filter.mp (mem_of_mem_erase h)).2
              have hmem : i ∈ univ.filter fun t : Fin 5 => u ∈ A5 t := mem_filter.mpr ⟨mem_univ i, hvi⟩
              rw [hfeq, card_insert_of_notMem hnot, card_erase_of_mem hmem]
              have hpos : 1 ≤ (univ.filter fun t : Fin 5 => u ∈ A5 t).card := card_pos.mpr ⟨i, hmem⟩
              rw [hA5deg u hu] at hpos ⊢; omega
            · have hfeq : (univ.filter fun t : Fin 5 => u ∈ F' t) = univ.filter fun t : Fin 5 => u ∈ A5 t := by
                ext t; simp only [F', mem_filter, mem_univ, true_and]
                split_ifs with h1 h2; subst h1; simp [mem_erase, huv]; subst h2; simp [mem_insert, huv]; rfl
              rw [hfeq, hA5deg u hu]
        have hmin := hA5min F' hF'S
        have h1 : (F' i).card + 1 = (A5 i).card := by
          simp only [F', if_pos rfl]; rw [card_erase_of_mem hvi]; have := card_pos.mpr ⟨v, hvi⟩; omega
        have h2 : (F' j).card = (A5 j).card + 1 := by
          simp only [F', if_neg hij.symm, if_true]; exact card_insert_of_notMem hvj
        have hsum := sum_update_two (fun t => (A5 t).card ^ 2) (fun t => (F' t).card ^ 2) i j hij
          (fun t h1' h2' => by simp only [F', if_neg h1', if_neg h2'])
        nlinarith
      obtain ⟨perm, hperm⟩ := exists_monotone_perm 5 (fun i => 13 - (A5 i).card)
      have hdesc : ∀ i j : Fin 5, i.1 ≤ j.1 → (A5 (perm j)).card ≤ (A5 (perm i)).card := fun i j hij => by
        have h := hperm i j hij
        have h1 : (A5 (perm i)).card ≤ 13 := (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
        have h2 : (A5 (perm j)).card ≤ 13 := (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
        omega
      let cols5 : Fin 5 → Fin 7 := fun t => col5 (perm t)
      have hcols5_inj : Function.Injective cols5 := fun i j h => perm.injective (hcol5_inj h)
      let Aord : Fin 5 → (Finset (Fin 13)) := fun t => A5 (perm t)
      have hneed7_ord : ∀ v : Fin 13, need7 v ≤ (univ.filter fun t : Fin 5 => v ∈ Aord t).card := fun v => by
        by_cases hv : v ∈ P7
        · have heq : (univ.filter fun t : Fin 5 => v ∈ Aord t).card = (univ.filter fun i : Fin 5 => v ∈ A5 i).card :=
            card_bij (fun t _ => perm t) (fun t ht => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2⟩)
              (fun _ _ _ _ h => perm.injective h)
              (fun i hi => ⟨perm.symm i, mem_filter.mpr ⟨mem_univ _, by simp [Aord, (mem_filter.mp hi).2]⟩, by simp⟩)
          rw [heq, hA5deg v hv]
        · simp [need7, hv]
      have hstair5 : ∀ t : Fin 5, ∃ (r : ℕ) (f : Fin r → Fin 13),
          Function.Injective f ∧ Aord t = univ.image f ∧
          ∀ i : Fin r,
            (i.1 + 1) + min
              (univ.filter fun t' : Fin 5 => t'.1 < t.1 ∧ f i ∉ S (cols5 t')).card
              (need7 (f i) - 1 - (univ.filter fun t' : Fin 5 => t.1 < t'.1 ∧ f i ∈ Aord t').card) ≤
              ((L.filter fun e => e.card = 2 ∧ f i ∈ e).filter fun e => Disjoint e (S (cols5 t))).card := by
        intro t
        have htw4 : (S (cols5 t)).card = 4 := hcol5_w4 (perm t)
        have hav_lb : ∀ v ∈ Aord t, d2 v - 4 ≤
            ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (cols5 t))).card := fun v hv => by
          have h := avail_L2_ge_sub_card L hlin v (S (cols5 t)) (hA5val (perm t) v hv)
          rw [htw4] at h; exact h
        have hsc_ge2 : ∀ v ∈ Aord t, (if v = s then 3 else 2) ≤
            ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (cols5 t))).card -
            min (univ.filter fun t' : Fin 5 => t'.1 < t.1 ∧ v ∉ S (cols5 t')).card
                (need7 v - 1 - (univ.filter fun t' : Fin 5 => t.1 < t'.1 ∧ v ∈ Aord t').card) := fun v hv => by
          have hvP := hA5sub (perm t) hv
          have h7 : 7 ≤ d2 v := (mem_filter.mp hvP).2
          have h1 := hav_lb v hv
          have hnv : need7 v = if v = s then d2 v - 6 else d2 v - 5 := by simp [need7, hvP]
          rw [hnv]; split_ifs <;> omega
        have hlt_le : ∀ v : Fin 13, (univ.filter fun t' : Fin 5 => t'.1 < t.1 ∧ v ∉ S (cols5 t')).card ≤ t.1 := fun v => by
          have hsub : (univ.filter fun t' : Fin 5 => t'.1 < t.1 ∧ v ∉ S (cols5 t')) ⊆
              univ.filter fun t' : Fin 5 => t'.1 < t.1 := fun x hx => mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2.1⟩
          calc _ ≤ (univ.filter fun t' : Fin 5 => t'.1 < t.1).card := card_le_card hsub
            _ = t.1 := by
                have heq : (univ.filter fun t' : Fin 5 => t'.1 < t.1) =
                    (Finset.range t.1).attach.image fun k => ⟨k.1, lt_trans (mem_range.mp k.2) t.2⟩ := by
                  ext x; simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach]
                  constructor
                  · intro hx; exact ⟨⟨x.1, mem_range.mpr hx⟩, rfl⟩
                  · rintro ⟨⟨k, hk⟩, hkx⟩; rw [← hkx]; exact mem_range.mp hk
                rw [heq, card_image_of_injective _ (fun x y h => Subtype.ext (Fin.mk.inj h)), card_attach, card_range]
        refine exists_staircase_enum_add (Aord t)
          (fun v => ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (cols5 t))).card)
          (fun v => min (univ.filter fun t' : Fin 5 => t'.1 < t.1 ∧ v ∉ S (cols5 t')).card
              (need7 v - 1 - (univ.filter fun t' : Fin 5 => t.1 < t'.1 ∧ v ∈ Aord t').card))
          (fun v hv => by
            have hvP := hA5sub (perm t) hv; have h7 := (mem_filter.mp hvP).2
            have h1 := hav_lb v hv; have hnv : need7 v = if v = s then d2 v - 6 else d2 v - 5 := by simp [need7, hvP]
            rw [hnv]; split_ifs <;> omega) ?_
        intro k
        by_cases hk1 : k ≤ 1
        · refine le_trans (le_of_eq ?_) (Nat.zero_le _); rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro v hv
          have := hsc_ge2 v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; split_ifs at * <;> omega
        · have hAt_le4 : (Aord t).card ≤ 4 := (card_le_card (hA5sub (perm t))).trans hP7_le4
          by_cases hAt2 : (Aord t).card ≤ 2
          · exact (card_le_card (filter_subset _ _)).trans (by omega)
          · by_cases hAt4 : (Aord t).card = 4
            ·
              have hP7_4 : P7.card = 4 := by
                have : (Aord t).card ≤ P7.card := card_le_card (hA5sub (perm t)); omega
              have hAeqP : Aord t = P7 := eq_of_subset_of_card_le (hA5sub (perm t)) (by omega)
              have ht0 : t.1 = 0 := by
                by_contra hne0
                have h0_4 : (Aord ⟨0, by omega⟩).card = 4 := by
                  have h1 : (Aord t).card ≤ (Aord ⟨0, by omega⟩).card := hdesc ⟨0, by omega⟩ t (by dsimp; omega)
                  have h2 : (Aord ⟨0, by omega⟩).card ≤ 4 := (card_le_card (hA5sub (perm ⟨0, by omega⟩))).trans hP7_le4
                  omega
                have hW0_ge2 : 2 ≤ (P7.filter fun v => d4 v = 0).card := by
                  have hW1_le2 : (P7.filter fun v => d4 v = 1).card ≤ 2 := by
                    have hsub : P7.filter (fun v => d4 v = 1) ⊆ (univ \ S c₁) ∪ (univ \ S c₂) := fun v hv => by
                      have hvP := (mem_filter.mp hv).1; have hd4v := (mem_filter.mp hv).2
                      have hd3le1 : d3 v ≤ 1 := by
                        rcases htypes v hvP with ⟨h4,_⟩ | ⟨h4,_⟩ | ⟨h4,h3,_⟩ | ⟨h4,_⟩ | ⟨h4,h3,_⟩ <;> omega
                      by_cases h1 : v ∈ S c₁
                      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ v, fun h2 => by have := hd3_ge2_of_inter v h1 h2; omega⟩)
                      · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ v, h1⟩)
                    have hc1 : (univ \ S c₁).card = 1 := by
                      have h := card_sdiff_add_card_eq_card (subset_univ (S c₁)); rw [card_univ, Fintype.card_fin, hw1] at h; omega
                    have hc2 : (univ \ S c₂).card = 1 := by
                      have h := card_sdiff_add_card_eq_card (subset_univ (S c₂)); rw [card_univ, Fintype.card_fin, hw2] at h; omega
                    exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
                  have hu : P7 = (P7.filter fun v => d4 v = 0) ∪ (P7.filter fun v => d4 v = 1) := by
                    ext v; simp only [mem_union, mem_filter]
                    constructor
                    · intro hv; rcases htypes v hv with ⟨h4,_⟩ | ⟨h4,_⟩ | ⟨h4,_⟩ | ⟨h4,_⟩ | ⟨h4,_⟩
                      · exact Or.inl ⟨hv, h4⟩
                      · exact Or.inl ⟨hv, h4⟩
                      · exact Or.inr ⟨hv, h4⟩
                      · exact Or.inl ⟨hv, h4⟩
                      · exact Or.inr ⟨hv, h4⟩
                    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
                  have hd : Disjoint (P7.filter fun v => d4 v = 0) (P7.filter fun v => d4 v = 1) :=
                    disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
                  have hc := congrArg Finset.card hu; rw [card_union_of_disjoint hd] at hc; omega
                have hge2 : ∀ j : Fin 5, 2 ≤ (Aord j).card := fun j => by
                  by_contra hlt2
                  have hsub : P7.filter (fun v => d4 v = 0) ⊆ Aord j := fun v hv => by
                    have hvP := (mem_filter.mp hv).1; have hd4v := (mem_filter.mp hv).2
                    have hv_notS : v ∉ S (cols5 j) := fun hS => by
                      have : 1 ≤ d4 v := by rw [← hd4_eq_col5 v]; exact card_pos.mpr ⟨perm j, mem_filter.mpr ⟨mem_univ _, hS⟩⟩
                      omega
                    by_contra hvnot
                    have hvA : v ∈ Aord t := hAeqP.symm ▸ hvP
                    have : (Aord t).card ≤ (Aord j).card + 1 := hA5_swap (perm t) (perm j) v hvA hvnot hv_notS
                    omega
                  have := card_le_card hsub; omega
                have hsum_ge14 : 14 ≤ ∑ j : Fin 5, (Aord j).card := by
                  have hsum_eq : ∑ j : Fin 5, (Aord j).card =
                      (Aord ⟨0, by omega⟩).card + (Aord t).card +
                      ∑ j ∈ (univ.erase ⟨0, by omega⟩).erase t, (Aord j).card := by
                    have ht_er : t ∈ (univ : Finset (Fin 5)).erase ⟨0, by omega⟩ :=
                      mem_erase.mpr ⟨fun h => hne0 (congrArg Fin.val h), mem_univ t⟩
                    rw [← add_sum_erase _ _ (mem_univ ⟨0, by omega⟩), ← add_sum_erase _ _ ht_er, add_assoc]
                  have hrest : 6 ≤ ∑ j ∈ (univ.erase ⟨0, by omega⟩).erase t, (Aord j).card := by
                    have ht_er : t ∈ (univ : Finset (Fin 5)).erase ⟨0, by omega⟩ :=
                      mem_erase.mpr ⟨fun h => hne0 (congrArg Fin.val h), mem_univ t⟩
                    calc 6 = ∑ _j ∈ (univ.erase ⟨0, by omega⟩).erase t, 2 := by
                            rw [sum_const, card_erase_of_mem ht_er, card_erase_of_mem (mem_univ _),
                                card_univ, Fintype.card_fin]; rfl
                      _ ≤ _ := sum_le_sum fun j _ => hge2 j
                  omega
                have hsum_perm : ∑ j : Fin 5, (Aord j).card = ∑ i : Fin 5, (A5 i).card :=
                  Fintype.sum_equiv perm _ _ (fun _ => rfl)
                have hle13 := hP7_sum_le hP7_4; omega
              by_cases hk2 : k = 2
              · refine le_trans (le_of_eq ?_) (Nat.zero_le _); rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro v hv
                have h1 := hav_lb v (mem_filter.mp hv).1; have h2 := hlt_le v
                have h7 := (mem_filter.mp (hA5sub (perm t) (mem_filter.mp hv).1)).2
                have h3 := (mem_filter.mp hv).2; omega
              · by_cases hk3 : k = 3
                ·
                  have hsub : (Aord t).filter (fun v =>
                      ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (cols5 t))).card -
                      min (univ.filter fun t' : Fin 5 => t'.1 < t.1 ∧ v ∉ S (cols5 t')).card
                          (need7 v - 1 - (univ.filter fun t' : Fin 5 => t.1 < t'.1 ∧ v ∈ Aord t').card) ≤ k) ⊆
                      P7.filter fun v => d4 v = 1 := fun v hv => by
                    have hvA := (mem_filter.mp hv).1; have hsc := (mem_filter.mp hv).2
                    have hvP := hA5sub (perm t) hvA
                    have h1 := hav_lb v hvA; have h2 := hlt_le v
                    have hd2_7 : d2 v = 7 := by have h7 := (mem_filter.mp hvP).2; omega
                    rcases htypes v hvP with ⟨_,_,h2'⟩ | ⟨_,_,h2'⟩ | ⟨_,_,h2'⟩ | ⟨_,_,h2'⟩ | ⟨h4,_,_⟩
                    · omega
                    · omega
                    · omega
                    · omega
                    · exact mem_filter.mpr ⟨hvP, h4⟩
                  have hW1_le2 : (P7.filter fun v => d4 v = 1).card ≤ 2 := by
                    have hsub' : P7.filter (fun v => d4 v = 1) ⊆ (univ \ S c₁) ∪ (univ \ S c₂) := fun v hv => by
                      have hvP := (mem_filter.mp hv).1; have hd4v := (mem_filter.mp hv).2
                      have hd3le1 : d3 v ≤ 1 := by
                        rcases htypes v hvP with ⟨h4,_⟩ | ⟨h4,_⟩ | ⟨h4,h3,_⟩ | ⟨h4,_⟩ | ⟨h4,h3,_⟩ <;> omega
                      by_cases h1 : v ∈ S c₁
                      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ v, fun h2 => by have := hd3_ge2_of_inter v h1 h2; omega⟩)
                      · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ v, h1⟩)
                    have hc1 : (univ \ S c₁).card = 1 := by
                      have h := card_sdiff_add_card_eq_card (subset_univ (S c₁)); rw [card_univ, Fintype.card_fin, hw1] at h; omega
                    have hc2 : (univ \ S c₂).card = 1 := by
                      have h := card_sdiff_add_card_eq_card (subset_univ (S c₂)); rw [card_univ, Fintype.card_fin, hw2] at h; omega
                    exact (card_le_card hsub').trans ((card_union_le _ _).trans (by omega))
                  exact (card_le_card hsub).trans (by omega)
                · exact (card_le_card (filter_subset _ _)).trans (by omega)
            ·
              have hAt3 : (Aord t).card = 3 := by omega
              by_cases hk2 : k = 2
              ·
                have hex3 : ∃ v ∈ Aord t, 3 ≤
                    ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (cols5 t))).card -
                    min (univ.filter fun t' : Fin 5 => t'.1 < t.1 ∧ v ∉ S (cols5 t')).card
                        (need7 v - 1 - (univ.filter fun t' : Fin 5 => t.1 < t'.1 ∧ v ∈ Aord t').card) := by
                  by_cases hsA : s ∈ Aord t
                  · exact ⟨s, hsA, by have := hsc_ge2 s hsA; rw [if_pos rfl] at this; exact this⟩
                  ·
                    have hP7_4 : P7.card = 4 := by
                      have hsub : insert s (Aord t) ⊆ P7 := insert_subset hsP (hA5sub (perm t))
                      have := card_le_card hsub; rw [card_insert_of_notMem hsA, hAt3] at this; omega
                    have hAt_eq : Aord t = P7.erase s :=
                      eq_of_subset_of_card_le (fun v hv => mem_erase.mpr ⟨fun h => hsA (h ▸ hv), hA5sub (perm t) hv⟩)
                        (by rw [card_erase_of_mem hsP, hP7_4, hAt3])
                    have hW0_ge2 : 2 ≤ (P7.filter fun v => d4 v = 0).card := by
                      have hW1_le2 : (P7.filter fun v => d4 v = 1).card ≤ 2 := by
                        have hsub : P7.filter (fun v => d4 v = 1) ⊆ (univ \ S c₁) ∪ (univ \ S c₂) := fun v hv => by
                          have hvP := (mem_filter.mp hv).1; have hd4v := (mem_filter.mp hv).2
                          have hd3le1 : d3 v ≤ 1 := by
                            rcases htypes v hvP with ⟨h4,_⟩ | ⟨h4,_⟩ | ⟨h4,h3,_⟩ | ⟨h4,_⟩ | ⟨h4,h3,_⟩ <;> omega
                          by_cases h1 : v ∈ S c₁
                          · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ v, fun h2 => by have := hd3_ge2_of_inter v h1 h2; omega⟩)
                          · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ v, h1⟩)
                        have hc1 : (univ \ S c₁).card = 1 := by
                          have h := card_sdiff_add_card_eq_card (subset_univ (S c₁)); rw [card_univ, Fintype.card_fin, hw1] at h; omega
                        have hc2 : (univ \ S c₂).card = 1 := by
                          have h := card_sdiff_add_card_eq_card (subset_univ (S c₂)); rw [card_univ, Fintype.card_fin, hw2] at h; omega
                        exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
                      have hu : P7 = (P7.filter fun v => d4 v = 0) ∪ (P7.filter fun v => d4 v = 1) := by
                        ext v; simp only [mem_union, mem_filter]
                        constructor
                        · intro hv; rcases htypes v hv with ⟨h4,_⟩ | ⟨h4,_⟩ | ⟨h4,_⟩ | ⟨h4,_⟩ | ⟨h4,_⟩
                          · exact Or.inl ⟨hv, h4⟩
                          · exact Or.inl ⟨hv, h4⟩
                          · exact Or.inr ⟨hv, h4⟩
                          · exact Or.inl ⟨hv, h4⟩
                          · exact Or.inr ⟨hv, h4⟩
                        · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
                      have hd : Disjoint (P7.filter fun v => d4 v = 0) (P7.filter fun v => d4 v = 1) :=
                        disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
                      have hc := congrArg Finset.card hu; rw [card_union_of_disjoint hd] at hc; omega
                    by_cases ht1 : t.1 ≤ 1
                    · have hexW0 : ∃ v ∈ Aord t, d4 v = 0 := by
                        have hsub : (P7.filter fun v => d4 v = 0).erase s ⊆ Aord t := fun v hv =>
                          hAt_eq.symm ▸ mem_erase.mpr ⟨(mem_erase.mp hv).1, (mem_filter.mp (mem_of_mem_erase hv)).1⟩
                        have hpos : ((P7.filter fun v => d4 v = 0).erase s).Nonempty := card_pos.mp (by
                          have := card_erase_le (s := P7.filter fun v => d4 v = 0) (a := s)
                          by_cases hsm : s ∈ P7.filter fun v => d4 v = 0
                          · rw [card_erase_of_mem hsm]; omega
                          · rw [erase_eq_of_notMem hsm]; omega)
                        obtain ⟨v, hv⟩ := hpos
                        exact ⟨v, hsub hv, (mem_filter.mp (mem_of_mem_erase hv)).2⟩
                      obtain ⟨v, hvA, hd4v⟩ := hexW0
                      have hd2ge8 : 8 ≤ d2 v := by
                        rcases htypes v (hA5sub (perm t) hvA) with ⟨_,_,h2⟩ | ⟨_,_,h2⟩ | ⟨h4,_,_⟩ | ⟨_,_,h2⟩ | ⟨h4,_,_⟩ <;> omega
                      exact ⟨v, hvA, by have := hav_lb v hvA; have := hlt_le v; omega⟩
                    ·
                      by_cases hfut_ex : ∃ v ∈ Aord t, ∃ t' : Fin 5, t.1 < t'.1 ∧ v ∈ Aord t'
                      · obtain ⟨v, hvA, t', ht', hv'⟩ := hfut_ex
                        have hfp : 1 ≤ (univ.filter fun u : Fin 5 => t.1 < u.1 ∧ v ∈ Aord u).card :=
                          card_pos.mpr ⟨t', mem_filter.mpr ⟨mem_univ t', ht', hv'⟩⟩
                        have hvP := hA5sub (perm t) hvA
                        have h1 := hav_lb v hvA; have h7 := (mem_filter.mp hvP).2
                        have hnv : need7 v = d2 v - 5 := by simp [need7, hvP, show v ≠ s from fun h => hsA (h ▸ hvA)]
                        exact ⟨v, hvA, by omega⟩
                      ·
                        exfalso
                        push Not at hfut_ex
                        by_cases ht4 : t.1 = 4
                        · have hge3 : ∀ j : Fin 5, 3 ≤ (Aord j).card := fun j => by
                            have : (Aord t).card ≤ (Aord j).card := hdesc j t (by have := j.2; omega); omega
                          have hsum15 : 15 ≤ ∑ j : Fin 5, (Aord j).card := by
                            calc 15 = ∑ _j : Fin 5, 3 := by simp
                              _ ≤ _ := sum_le_sum fun j _ => hge3 j
                          have hsum_perm : ∑ j : Fin 5, (Aord j).card = ∑ i : Fin 5, (A5 i).card :=
                            Fintype.sum_equiv perm _ _ (fun _ => rfl)
                          have := hP7_sum_le hP7_4; omega
                        · let t4 : Fin 5 := ⟨4, by omega⟩
                          have ht_lt4 : t.1 < t4.1 := by dsimp [t4]; omega
                          have hA4_le1 : (Aord t4).card ≤ 1 := by
                            have hsub : Aord t4 ⊆ {s} := fun v hv => by
                              rw [mem_singleton]; by_contra hne
                              exact hfut_ex v (hAt_eq.symm ▸ mem_erase.mpr ⟨hne, hA5sub (perm t4) hv⟩) t4 ht_lt4 hv
                            exact (card_le_card hsub).trans (by simp)
                          have hexW0 : ∃ v ∈ Aord t, d4 v = 0 := by
                            have hsub : (P7.filter fun v => d4 v = 0).erase s ⊆ Aord t := fun v hv =>
                              hAt_eq.symm ▸ mem_erase.mpr ⟨(mem_erase.mp hv).1, (mem_filter.mp (mem_of_mem_erase hv)).1⟩
                            have hpos : ((P7.filter fun v => d4 v = 0).erase s).Nonempty := card_pos.mp (by
                              by_cases hsm : s ∈ P7.filter fun v => d4 v = 0
                              · rw [card_erase_of_mem hsm]; omega
                              · rw [erase_eq_of_notMem hsm]; omega)
                            obtain ⟨v, hv⟩ := hpos; exact ⟨v, hsub hv, (mem_filter.mp (mem_of_mem_erase hv)).2⟩
                          obtain ⟨v, hvA, hd4v⟩ := hexW0
                          have hv_notA4 : v ∉ Aord t4 := hfut_ex v hvA t4 ht_lt4
                          have hv_notS4 : v ∉ S (cols5 t4) := fun hS => by
                            have : 1 ≤ d4 v := by rw [← hd4_eq_col5 v]; exact card_pos.mpr ⟨perm t4, mem_filter.mpr ⟨mem_univ _, hS⟩⟩
                            omega
                          have := hA5_swap (perm t) (perm t4) v hvA hv_notA4 hv_notS4
                          change (Aord t).card ≤ (Aord t4).card + 1 at this; omega
                obtain ⟨v3, hv3A, hv3sc⟩ := hex3
                have hsub : (Aord t).filter (fun v =>
                    ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (cols5 t))).card -
                    min (univ.filter fun t' : Fin 5 => t'.1 < t.1 ∧ v ∉ S (cols5 t')).card
                        (need7 v - 1 - (univ.filter fun t' : Fin 5 => t.1 < t'.1 ∧ v ∈ Aord t').card) ≤ k) ⊆
                    (Aord t).erase v3 := fun v hv =>
                  mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hv).2; omega, (mem_filter.mp hv).1⟩
                have hc := card_le_card hsub; rw [card_erase_of_mem hv3A, hAt3] at hc; omega
              · exact (card_le_card (filter_subset _ _)).trans (by omega)
      obtain ⟨N0, hN0_sub, hN0_match, hN0_disjS, hN0_pdisj, hN0_cov⟩ :=
        build_precover_dynamic_future L S cols5 hcols5_inj need7 Aord hneed7_ord hstair5
      let c3L : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7 := fun A => c3 ⟨A.1, hL3_def.symm ▸ A.2⟩
      have hc3L : ∀ A B : ↑(L.filter fun b => 3 ≤ b.card), A ≠ B → (A.1 ∩ B.1).Nonempty → c3L A ≠ c3L B := fun A B hne hi =>
        hc3 ⟨A.1, hL3_def.symm ▸ A.2⟩ ⟨B.1, hL3_def.symm ▸ B.2⟩ (fun h => hne (Subtype.ext (Subtype.mk.inj h))) hi
      have hN0_disjB : ∀ B : ↑(L.filter fun b => 3 ≤ b.card), ∀ e ∈ N0 (c3L B), Disjoint B.1 e := fun B e he => by
        have hBsub : B.1 ⊆ S (c3L B) := fun x hx => by
          rw [hS_def]; exact mem_biUnion.mpr ⟨⟨B.1, hL3_def.symm ▸ B.2⟩, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hx⟩
        exact (hN0_disjS (c3L B) e he).symm.mono_left hBsub
      let U0 := univ.biUnion N0
      have hN0_s : ∀ v ∈ P7, ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ U0).card ≤ 6 := fun v hv => by
        let E2 := L.filter fun e => e.card = 2 ∧ v ∈ e
        have hsp := card_sdiff_add_card_inter E2 U0
        have hcov' := hN0_cov v; simp only [need7, if_pos hv] at hcov'
        change (if v = s then E2.card - 6 else E2.card - 5) ≤ (E2 ∩ U0).card at hcov'
        change (E2 \ U0).card ≤ 6
        split_ifs at hcov' <;> omega
      have hN0_ns : ∀ v ∈ P7, v ≠ s → ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ U0).card ≤ 5 := fun v hv hne => by
        let E2 := L.filter fun e => e.card = 2 ∧ v ∈ e
        have hsp := card_sdiff_add_card_inter E2 U0
        have hcov' := hN0_cov v; simp only [need7, if_pos hv, if_neg hne] at hcov'
        change E2.card - 5 ≤ (E2 ∩ U0).card at hcov'
        change (E2 \ U0).card ≤ 5
        omega
      refine extremal_close_of_precover L hsize hlin hcov hb4 hMcore (by omega) c3L hc3L N0
        hN0_sub hN0_match hN0_disjB hN0_pdisj P7 s hN0_s hN0_ns ?_ ?_
      · intro u hu w hw _
        have h3u : 3 ≤ 2 * d4 u + d3 u := by
          have h12 := deg_eq_12_gen L hsize hlin hcov hb4 u
          change d2 u + 3 * d4 u + 2 * d3 u = 12 at h12
          have hu6 : d2 u ≤ 6 := by by_contra hgt; exact hu (mem_filter.mpr ⟨mem_univ u, by omega⟩)
          omega
        have h3w : 3 ≤ 2 * d4 w + d3 w := by
          have h12 := deg_eq_12_gen L hsize hlin hcov hb4 w
          change d2 w + 3 * d4 w + 2 * d3 w = 12 at h12
          have hw6 : d2 w ≤ 6 := by by_contra hgt; exact hw (mem_filter.mpr ⟨mem_univ w, by omega⟩)
          omega
        change 7 - 2 < (2 * d4 u + d3 u) + (2 * d4 w + d3 w); omega
      · intro N; dsimp only; intro _ _ u hu
        have hu6 : d2 u ≤ 6 := by by_contra hgt; exact hu (mem_filter.mpr ⟨mem_univ u, by omega⟩)
        exact (card_le_card sdiff_subset).trans (by change d2 u ≤ 13 - 7; omega)

set_option maxHeartbeats 600000 in
private lemma close_w13_w12 (L L3 : Finset (Finset (Fin 13))) (hL3_def : L3 = L.filter fun b => 3 ≤ b.card)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (hL3_hi : L3.card ≤ 13) (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (hQ10 : (univ.filter fun v : Fin 13 => 10 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).card ≤ 1)
    (hP3 : (univ.filter fun v : Fin 13 => 7 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).card ≤ 3)
    (c3 : ↑L3 → Fin 7) (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (S : Fin 7 → Finset (Fin 13))
    (hS_def : ∀ c, S c = (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1)
    (a b : Fin 7 → ℕ)
    (hw_eq : ∀ c, (S c).card = 4 * a c + 3 * b c) (ha_le2 : ∀ c, a c ≤ 2)
    (hsum_a : ∑ c : Fin 7, a c = 5) (hsum_b : ∑ c : Fin 7, b c = (L.filter fun x => x.card = 3).card)
    (hn3_eq : (L.filter fun x => x.card = 3).card = L3.card - 5)
    (hw_ge3 : ∀ c, 3 ≤ (S c).card)
    (c₁ c₂ : Fin 7) (hne12 : c₁ ≠ c₂) (hw1 : (S c₁).card = 13) (hw2 : 12 ≤ (S c₂).card) : False := by
  let d2 := fun v : Fin 13 => (L.filter fun e => e.card = 2 ∧ v ∈ e).card
  let d3 := fun v : Fin 13 => (L.filter fun b => b.card = 3 ∧ v ∈ b).card
  let d4 := fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card
  let P7 := univ.filter fun v : Fin 13 => 7 ≤ d2 v
  have hSc1_univ : S c₁ = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, Fintype.card_fin, hw1])
  have hd2_le10 : ∀ v : Fin 13, d2 v ≤ 10 := fun v => by
    have h12 := deg_eq_12_gen L hsize hlin hcov hb4 v
    have hinS := E19H2H1Base.inS_card_eq_d3_add_d4 L L3 hL3_def hb4 c3 hc3 S hS_def v
    have hpos : 1 ≤ (univ.filter fun c : Fin 7 => v ∈ S c).card :=
      card_pos.mpr ⟨c₁, mem_filter.mpr ⟨mem_univ c₁, hSc1_univ.symm ▸ mem_univ v⟩⟩
    change d2 v + 3 * d4 v + 2 * d3 v = 12 at h12
    change (univ.filter fun c : Fin 7 => v ∈ S c).card = d4 v + d3 v at hinS
    omega
  -- All 5 remaining colors L5 = (univ.erase c₁).erase c₂ have w c ≤ 4!
  let L5 : Finset (Fin 7) := (univ.erase c₁).erase c₂
  have hc2_er : c₂ ∈ (univ : Finset (Fin 7)).erase c₁ := mem_erase.mpr ⟨hne12.symm, mem_univ c₂⟩
  have hL5_card : L5.card = 5 := by rw [card_erase_of_mem hc2_er, card_erase_of_mem (mem_univ c₁), card_univ, Fintype.card_fin]
  have hm_ge1 : ∀ c : Fin 7, 1 ≤ a c + b c := fun c => by have := hw_eq c; have := hw_ge3 c; omega
  have hm_c1 : 4 ≤ a c₁ + b c₁ := by have := hw_eq c₁; have := ha_le2 c₁; omega
  have hm_c2 : 4 ≤ a c₂ + b c₂ := by have := hw_eq c₂; have := ha_le2 c₂; omega
  have hsum_m : ∑ c : Fin 7, (a c + b c) ≤ 13 := by rw [sum_add_distrib, hsum_a, hsum_b, hn3_eq]; omega
  have hL5_w4 : ∀ c ∈ L5, (S c).card ≤ 4 := fun c hc => by
    have hsum_L5 : ∑ x ∈ L5, (a x + b x) ≤ 5 := by
      have h1 := add_sum_erase (univ : Finset (Fin 7)) (fun x => a x + b x) (mem_univ c₁)
      have h2 := add_sum_erase ((univ : Finset (Fin 7)).erase c₁) (fun x => a x + b x) hc2_er
      change (a c₂ + b c₂) + ∑ x ∈ L5, (a x + b x) = _ at h2; omega
    have hadd := add_sum_erase L5 (fun x => a x + b x) hc
    have hrest : 4 ≤ ∑ x ∈ L5.erase c, (a x + b x) := by
      calc 4 = ∑ _x ∈ L5.erase c, 1 := by simp [card_erase_of_mem hc, hL5_card]
        _ ≤ _ := sum_le_sum fun x _ => hm_ge1 x
    have h1 := hw_eq c; omega
  -- Choose s maximizing d2 on P7 (or 0 if P7 = ∅)
  have hex_s : ∃ s : Fin 13, (P7.Nonempty → s ∈ P7) ∧ ∀ v ∈ P7, 10 ≤ d2 v → v = s := by
    by_cases hne : P7.Nonempty
    · obtain ⟨s, hsP, hsmax⟩ := exists_max_image P7 d2 hne
      refine ⟨s, fun _ => hsP, fun v hvP hv10 => ?_⟩
      have hs10 : 10 ≤ d2 s := hv10.trans (hsmax v hvP)
      by_contra hvs
      have hsub : ({v, s} : Finset (Fin 13)) ⊆ univ.filter fun u : Fin 13 => 10 ≤ d2 u :=
        insert_subset (mem_filter.mpr ⟨mem_univ v, hv10⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ s, hs10⟩))
      have := card_le_card hsub; rw [card_pair hvs] at this; change (univ.filter fun u : Fin 13 => 10 ≤ d2 u).card ≤ 1 at hQ10; omega
    · refine ⟨0, fun h => absurd h hne, fun v hvP _ => absurd ⟨v, hvP⟩ hne⟩
  obtain ⟨s, hs_mem, hs10⟩ := hex_s
  let need7 : Fin 13 → ℕ := fun v => if v ∈ P7 then (if v = s then d2 v - 6 else d2 v - 5) else 0
  have hfree_ge : ∀ v : Fin 13, need7 v ≤ (L5.filter fun c => v ∉ S c).card := fun v => by
    dsimp only [need7]; split_ifs with hvP hvs
    · have h12 := deg_eq_12_gen L hsize hlin hcov hb4 v
      have hinS := E19H2H1Base.inS_card_eq_d3_add_d4 L L3 hL3_def hb4 c3 hc3 S hS_def v
      change d2 v + 3 * d4 v + 2 * d3 v = 12 at h12
      change (univ.filter fun c : Fin 7 => v ∈ S c).card = d4 v + d3 v at hinS
      have hc1_in : c₁ ∈ univ.filter fun c : Fin 7 => v ∈ S c := mem_filter.mpr ⟨mem_univ c₁, hSc1_univ.symm ▸ mem_univ v⟩
      have hL5_in : (L5.filter fun c => v ∈ S c).card ≤ d4 v + d3 v - 1 := by
        have hsub : L5.filter (fun c => v ∈ S c) ⊆ (univ.filter fun c : Fin 7 => v ∈ S c).erase c₁ := fun c hc =>
          mem_erase.mpr ⟨(mem_erase.mp (mem_of_mem_erase (mem_filter.mp hc).1)).1, mem_filter.mpr ⟨mem_univ c, (mem_filter.mp hc).2⟩⟩
        have := card_le_card hsub; rw [card_erase_of_mem hc1_in, hinS] at this; exact this
      have hsp := Finset.card_filter_add_card_filter_not (s := L5) (p := fun c => v ∈ S c)
      have := hd2_le10 v; omega
    · have h12 := deg_eq_12_gen L hsize hlin hcov hb4 v
      have hinS := E19H2H1Base.inS_card_eq_d3_add_d4 L L3 hL3_def hb4 c3 hc3 S hS_def v
      change d2 v + 3 * d4 v + 2 * d3 v = 12 at h12
      change (univ.filter fun c : Fin 7 => v ∈ S c).card = d4 v + d3 v at hinS
      have hc1_in : c₁ ∈ univ.filter fun c : Fin 7 => v ∈ S c := mem_filter.mpr ⟨mem_univ c₁, hSc1_univ.symm ▸ mem_univ v⟩
      have hL5_in : (L5.filter fun c => v ∈ S c).card ≤ d4 v + d3 v - 1 := by
        have hsub : L5.filter (fun c => v ∈ S c) ⊆ (univ.filter fun c : Fin 7 => v ∈ S c).erase c₁ := fun c hc =>
          mem_erase.mpr ⟨(mem_erase.mp (mem_of_mem_erase (mem_filter.mp hc).1)).1, mem_filter.mpr ⟨mem_univ c, (mem_filter.mp hc).2⟩⟩
        have := card_le_card hsub; rw [card_erase_of_mem hc1_in, hinS] at this; exact this
      have hsp := Finset.card_filter_add_card_filter_not (s := L5) (p := fun c => v ∈ S c)
      have hlt10 : d2 v ≤ 9 := by have := hd2_le10 v; by_contra hgt; exact hvs (hs10 v hvP (by omega))
      omega
    · omega
  have hex_Cv : ∀ v : Fin 13, ∃ Cv ⊆ L5.filter (fun c => v ∉ S c), Cv.card = need7 v :=
    fun v => exists_subset_card_eq (hfree_ge v)
  choose Cv hCv_sub hCv_card using hex_Cv
  let A_all : Fin 7 → Finset (Fin 13) := fun c => P7.filter fun v => c ∈ Cv v
  obtain ⟨cols5, hcols5_inj, hcols5_img⟩ : ∃ cols5 : Fin 5 → Fin 7, Function.Injective cols5 ∧ L5 = univ.image cols5 := by
    have heq := L5.equivFinOfCardEq hL5_card
    refine ⟨fun i => (heq.symm i).1, fun i j h => heq.symm.injective (Subtype.ext h), ?_⟩
    ext c; simp only [mem_image, mem_univ, true_and]; constructor
    · intro hc; exact ⟨heq ⟨c, hc⟩, by simp⟩
    · rintro ⟨i, rfl⟩; exact (heq.symm i).2
  have hcols5_mem : ∀ t : Fin 5, cols5 t ∈ L5 := fun t => hcols5_img ▸ mem_image_of_mem cols5 (mem_univ t)
  have hneed_cov : ∀ v : Fin 13, need7 v ≤
      ((∅ : Finset (Fin 7)).filter fun c => v ∈ A_all c).card + (univ.filter fun t : Fin 5 => v ∈ A_all (cols5 t)).card := fun v => by
    by_cases hvP : v ∈ P7
    · have hbij : (univ.filter fun t : Fin 5 => v ∈ A_all (cols5 t)).card = (Cv v).card := by
        refine card_bij (fun t _ => cols5 t) ?_ ?_ ?_
        · intro t ht; exact (mem_filter.mp (mem_filter.mp ht).2).2
        · intro t1 _ t2 _ h; exact hcols5_inj h
        · intro c hc; have hcL5 : c ∈ L5 := (mem_filter.mp (hCv_sub v hc)).1
          obtain ⟨t, _, rfl⟩ := mem_image.mp (hcols5_img ▸ hcL5)
          exact ⟨t, mem_filter.mpr ⟨mem_univ t, mem_filter.mpr ⟨hvP, hc⟩⟩, rfl⟩
      rw [hbij, hCv_card v]; omega
    · dsimp only [need7]; rw [if_neg hvP]; omega
  have hstair5 : ∀ t : Fin 5, ∃ (r : ℕ) (f : Fin r → Fin 13),
      Function.Injective f ∧ A_all (cols5 t) = univ.image f ∧
      ∀ i : Fin r,
        (i.1 + 1) + (((∅ : Finset (Fin 7)).filter fun c => f i ∈ A_all c).card +
          (univ.filter fun t' : Fin 5 => t'.1 < t.1 ∧ f i ∈ A_all (cols5 t')).card) ≤
        ((L.filter fun e => e.card = 2 ∧ f i ∈ e).filter fun e => Disjoint e (S (cols5 t))).card := fun t => by
    let past : Fin 13 → ℕ := fun v =>
      ((∅ : Finset (Fin 7)).filter fun c => v ∈ A_all c).card +
      (univ.filter fun t' : Fin 5 => t'.1 < t.1 ∧ v ∈ A_all (cols5 t')).card
    let av : Fin 13 → ℕ := fun v => ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (cols5 t))).card
    have hgap : ∀ v ∈ A_all (cols5 t), (if v = s then 3 else 2) + past v ≤ av v := fun v hvA => by
      have hvP := (mem_filter.mp hvA).1; have hcv := (mem_filter.mp hvA).2
      have hvS : v ∉ S (cols5 t) := (mem_filter.mp (hCv_sub v hcv)).2
      have hw4 := hL5_w4 (cols5 t) (hcols5_mem t)
      have hav_ge : d2 v - 4 ≤ av v := by
        have h := avail_L2_ge_sub_card L hlin v (S (cols5 t)) hvS
        change d2 v - (S (cols5 t)).card ≤ av v at h; omega
      have hpast_le : past v ≤ need7 v - 1 := by
        have hsub : (univ.filter fun t' : Fin 5 => t'.1 < t.1 ∧ v ∈ A_all (cols5 t')) ⊆
            (univ.filter fun t' : Fin 5 => v ∈ A_all (cols5 t')).erase t := fun t' ht' =>
          mem_erase.mpr ⟨Fin.ne_of_lt (mem_filter.mp ht').2.1, mem_filter.mpr ⟨mem_univ t', (mem_filter.mp ht').2.2⟩⟩
        have ht_in : t ∈ univ.filter fun t' : Fin 5 => v ∈ A_all (cols5 t') := mem_filter.mpr ⟨mem_univ t, hvA⟩
        have hbij : (univ.filter fun t' : Fin 5 => v ∈ A_all (cols5 t')).card = (Cv v).card := by
          refine card_bij (fun t' _ => cols5 t') ?_ ?_ ?_
          · intro t' ht'; exact (mem_filter.mp (mem_filter.mp ht').2).2
          · intro t1 _ t2 _ h; exact hcols5_inj h
          · intro c hc; obtain ⟨t', _, rfl⟩ := mem_image.mp (hcols5_img ▸ (mem_filter.mp (hCv_sub v hc)).1)
            exact ⟨t', mem_filter.mpr ⟨mem_univ t', mem_filter.mpr ⟨hvP, hc⟩⟩, rfl⟩
        have h1 := card_le_card hsub; rw [card_erase_of_mem ht_in, hbij, hCv_card v] at h1
        dsimp only [past]; simp only [filter_empty, card_empty, zero_add]; exact h1
      have h7 : 7 ≤ d2 v := (mem_filter.mp hvP).2
      dsimp only [need7] at hpast_le; rw [if_pos hvP] at hpast_le
      split_ifs at hpast_le ⊢ <;> omega
    refine exists_staircase_enum_add (A_all (cols5 t)) av past
      (fun v hv => by have := hgap v hv; split_ifs at this <;> omega) (fun k => ?_)
    by_cases hk1 : k ≤ 1
    · have h0 : ((A_all (cols5 t)).filter fun v => av v - past v ≤ k).card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro v hv
        have := hgap v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; split_ifs at * <;> omega
      omega
    · by_cases hk2 : k = 2
      · subst hk2
        have hsub : ((A_all (cols5 t)).filter fun v => av v - past v ≤ 2) ⊆ P7.erase s := fun v hv => by
          have hvA := (mem_filter.mp hv).1; have hle := (mem_filter.mp hv).2
          have hvP := (mem_filter.mp hvA).1; have hg := hgap v hvA
          have hvs : v ≠ s := fun h => by rw [if_pos h] at hg; omega
          exact mem_erase.mpr ⟨hvs, hvP⟩
        have hP3' : P7.card ≤ 3 := hP3
        have hle2 : (P7.erase s).card ≤ 2 := by
          by_cases hsP : s ∈ P7
          · rw [card_erase_of_mem hsP]; omega
          · have h0 : P7.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp fun hne => hsP (hs_mem hne))
            rw [erase_eq_of_notMem hsP, h0]; omega
        exact (card_le_card hsub).trans hle2
      · have hP3' : P7.card ≤ 3 := hP3
        exact ((card_le_card (filter_subset _ _)).trans (card_le_card (filter_subset _ _))).trans (by omega)
  obtain ⟨N0, hN0_sub, hN0_match, hN0_disjS, hN0_pdisj, hN0_cov⟩ :=
    E19H2H1Base.build_precover_from_base L S ∅ (fun _ => ∅)
      (fun _ => empty_subset _) (fun _ _ h => absurd h (notMem_empty _))
      (fun _ _ h => absurd h (notMem_empty _)) (fun _ _ _ => disjoint_empty_left _)
      (fun _ _ => rfl) A_all (fun _ h => absurd h (notMem_empty _))
      cols5 hcols5_inj (fun _ => notMem_empty _) need7 hneed_cov hstair5
  let c3L : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7 := fun A => c3 ⟨A.1, hL3_def.symm ▸ A.2⟩
  have hc3L : ∀ A B : ↑(L.filter fun b => 3 ≤ b.card), A ≠ B → (A.1 ∩ B.1).Nonempty → c3L A ≠ c3L B := fun A B hne hi =>
    hc3 ⟨A.1, hL3_def.symm ▸ A.2⟩ ⟨B.1, hL3_def.symm ▸ B.2⟩ (fun h => hne (Subtype.ext (Subtype.mk.inj h))) hi
  have hN0_disjB : ∀ B : ↑(L.filter fun b => 3 ≤ b.card), ∀ e ∈ N0 (c3L B), Disjoint B.1 e := fun B e he => by
    have hBsub : B.1 ⊆ S (c3L B) := fun x hx => by
      rw [hS_def]; exact mem_biUnion.mpr ⟨⟨B.1, hL3_def.symm ▸ B.2⟩, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hx⟩
    exact (hN0_disjS (c3L B) e he).symm.mono_left hBsub
  let U0 := univ.biUnion N0
  have hN0_s : ∀ v ∈ P7, ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ U0).card ≤ 6 := fun v hv => by
    let E2 := L.filter fun e => e.card = 2 ∧ v ∈ e
    have hsp := card_sdiff_add_card_inter E2 U0
    have hcov' := hN0_cov v; simp only [need7, if_pos hv] at hcov'
    change (if v = s then E2.card - 6 else E2.card - 5) ≤ (E2 ∩ U0).card at hcov'
    change (E2 \ U0).card ≤ 6; split_ifs at hcov' <;> omega
  have hN0_ns : ∀ v ∈ P7, v ≠ s → ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ U0).card ≤ 5 := fun v hv hne => by
    let E2 := L.filter fun e => e.card = 2 ∧ v ∈ e
    have hsp := card_sdiff_add_card_inter E2 U0
    have hcov' := hN0_cov v; simp only [need7, if_pos hv, if_neg hne] at hcov'
    change E2.card - 5 ≤ (E2 ∩ U0).card at hcov'
    change (E2 \ U0).card ≤ 5; omega
  refine extremal_close_of_precover L hsize hlin hcov hb4 hMcore (by omega) c3L hc3L N0
    hN0_sub hN0_match hN0_disjB hN0_pdisj P7 s hN0_s hN0_ns ?_ ?_
  · intro u hu w hw _
    have h3u : 3 ≤ 2 * d4 u + d3 u := by
      have h12 := deg_eq_12_gen L hsize hlin hcov hb4 u; change d2 u + 3 * d4 u + 2 * d3 u = 12 at h12
      have hu6 : d2 u ≤ 6 := by by_contra hgt; exact hu (mem_filter.mpr ⟨mem_univ u, by omega⟩)
      omega
    have h3w : 3 ≤ 2 * d4 w + d3 w := by
      have h12 := deg_eq_12_gen L hsize hlin hcov hb4 w; change d2 w + 3 * d4 w + 2 * d3 w = 12 at h12
      have hw6 : d2 w ≤ 6 := by by_contra hgt; exact hw (mem_filter.mpr ⟨mem_univ w, by omega⟩)
      omega
    change 7 - 2 < (2 * d4 u + d3 u) + (2 * d4 w + d3 w); omega
  · intro N; dsimp only; intro _ _ u hu
    have hu6 : d2 u ≤ 6 := by by_contra hgt; exact hu (mem_filter.mpr ⟨mem_univ u, by omega⟩)
    exact (card_le_card sdiff_subset).trans (by change d2 u ≤ 13 - 7; omega)

end E19L1

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro L L3 hsize hlin hcov hMcore hL3lo hL3hi hLlo hLhi hW12 hb4 hn4 hno3 hno6 ⟨c3, hc3, hw12⟩ hq hp
  exfalso
  let S := fun c : Fin 7 => (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1
  let a := fun c : Fin 7 => (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4).card
  let b := fun c : Fin 7 => (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 3).card
  have ⟨hw_eq, ha_le2, hsum_a, hsum_b, hw_ge3, _, _⟩ :=
    c3_basic_props L L3 rfl hb4 hn4 hno3 hno6 c3 hc3
  have hn3_eq : (L.filter fun x => x.card = 3).card = L3.card - 5 := by
    have hu : L3 = (L.filter fun x => x.card = 4) ∪ (L.filter fun x => x.card = 3) := by
      ext x; simp only [L3, mem_filter, mem_union]
      constructor
      · rintro ⟨hxL, hx3⟩; have := hb4 x hxL; by_cases h4 : x.card = 4; exact Or.inl ⟨hxL, h4⟩; exact Or.inr ⟨hxL, by omega⟩
      · rintro (⟨hxL, h4⟩ | ⟨hxL, h3⟩) <;> exact ⟨hxL, by omega⟩
    have hd : Disjoint (L.filter fun x => x.card = 4) (L.filter fun x => x.card = 3) :=
      disjoint_left.mpr fun x h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have := card_union_of_disjoint hd; rw [← hu, hn4] at this; omega
  have hW12_f : (univ.filter fun c : Fin 7 => 12 ≤ (S c).card).card ≥ 2 := hw12
  obtain ⟨c₁, hc₁⟩ := card_pos.mp (by omega : 0 < (univ.filter fun c : Fin 7 => 12 ≤ (S c).card).card)
  obtain ⟨c₂, hc₂⟩ := card_pos.mp (by rw [card_erase_of_mem hc₁]; omega : 0 < ((univ.filter fun c : Fin 7 => 12 ≤ (S c).card).erase c₁).card)
  have hne12 : c₁ ≠ c₂ := (mem_erase.mp hc₂).1.symm
  have hc2m := mem_of_mem_erase hc₂
  have hw1_ge : 12 ≤ (S c₁).card := (mem_filter.mp hc₁).2
  have hw2_ge : 12 ≤ (S c₂).card := (mem_filter.mp hc2m).2
  have hw1_le : (S c₁).card ≤ 13 := (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
  have hw2_le : (S c₂).card ≤ 13 := (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
  by_cases h13a : (S c₁).card = 13
  · exact E19L1.close_w13_w12 L L3 rfl hsize hlin hcov hMcore hL3hi hb4 hn4 hq hp c3 hc3 S (fun _ => rfl) a b
      hw_eq ha_le2 hsum_a hsum_b hn3_eq hw_ge3 c₁ c₂ hne12 h13a hw2_ge
  · by_cases h13b : (S c₂).card = 13
    · exact E19L1.close_w13_w12 L L3 rfl hsize hlin hcov hMcore hL3hi hb4 hn4 hq hp c3 hc3 S (fun _ => rfl) a b
        hw_eq ha_le2 hsum_a hsum_b hn3_eq hw_ge3 c₂ c₁ hne12.symm h13b hw1_ge
    · exact E19L1.close_double_w12 L L3 rfl hsize hlin hcov hMcore (by change 7 ≤ L3.card; omega) hL3hi hW12 hb4 hn4
        c3 hc3 S (fun _ => rfl) a b (fun _ => rfl) (fun _ => rfl) hw_eq ha_le2 hsum_a hsum_b
        ⟨by rw [hn3_eq]; omega, by rw [hn3_eq]; omega⟩ hw_ge3 c₁ c₂ hne12 (by omega) (by omega)

end
