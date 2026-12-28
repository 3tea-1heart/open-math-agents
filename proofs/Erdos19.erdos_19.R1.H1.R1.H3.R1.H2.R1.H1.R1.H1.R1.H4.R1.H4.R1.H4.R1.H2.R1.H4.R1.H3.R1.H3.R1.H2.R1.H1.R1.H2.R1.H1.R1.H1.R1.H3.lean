import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3` (Branch A: `2 ≤ |Lg| ∧ |w12| ≤ 1`)
-/

section

open Finset E19H43Core E19H2H1Base E19P3Pure
open scoped Classical

private lemma mfp {α : Type*} {s : Finset α} {p : α -> Prop} [DecidablePred p] {a : α}
    (h : a ∈ s.filter p) : a ∈ s /\ p a := Finset.mem_filter.mp h
private lemma mfr {α : Type*} {s : Finset α} {p : α -> Prop} [DecidablePred p] {a : α}
    (h : a ∈ s /\ p a) : a ∈ s.filter p := Finset.mem_filter.mpr h
private lemma clc {α : Type*} {s t : Finset α} (h : s ⊆ t) : s.card <= t.card := Finset.card_le_card h
private lemma eoscl {α : Type*} {s t : Finset α} (h : s ⊆ t) (hc : t.card <= s.card) : s = t := Finset.eq_of_subset_of_card_le h hc
private lemma cuod {α : Type*} [DecidableEq α] {s t : Finset α} (h : Disjoint s t) : (s ∪ t).card = s.card + t.card := Finset.card_union_of_disjoint h
private lemma ceom {α : Type*} [DecidableEq α] {a : α} {s : Finset α} (h : a ∈ s) : (s.erase a).card = s.card - 1 := Finset.card_erase_of_mem h
private lemma dlp {α : Type*} {s t : Finset α} (h : ∀ a, a ∈ s -> a ∉ t) : Disjoint s t := Finset.disjoint_left.mpr h
private lemma mss {α : Type*} (a : α) : a ∈ ({a} : Finset α) := Finset.mem_singleton_self a
private lemma mis {α : Type*} [DecidableEq α] (a : α) (s : Finset α) : a ∈ insert a s := Finset.mem_insert_self a s
private lemma mim {α : Type*} [DecidableEq α] {a b : α} {s : Finset α} (h : a ∈ s) : a ∈ insert b s := Finset.mem_insert_of_mem h
private lemma mme {α : Type*} [DecidableEq α] {a b : α} {s : Finset α} (h : a ∈ s.erase b) : a ∈ s := Finset.mem_of_mem_erase h
private lemma msmp {α : Type*} {a b : α} (h : a ∈ ({b} : Finset α)) : a = b := Finset.mem_singleton.mp h
private lemma mimp {α : Type*} [DecidableEq α] {a b : α} {s : Finset α} (h : a ∈ insert b s) : a = b \/ a ∈ s := Finset.mem_insert.mp h
private lemma memp {α : Type*} [DecidableEq α] {a b : α} {s : Finset α} (h : a ∈ s.erase b) : a ≠ b /\ a ∈ s := Finset.mem_erase.mp h
private lemma memr {α : Type*} [DecidableEq α] {a b : α} {s : Finset α} (h : a ≠ b /\ a ∈ s) : a ∈ s.erase b := Finset.mem_erase.mpr h
private lemma msdp {α : Type*} [DecidableEq α] {a : α} {s t : Finset α} (h : a ∈ s \ t) : a ∈ s /\ a ∉ t := Finset.mem_sdiff.mp h
private lemma mbup {α β : Type*} [DecidableEq β] {s : Finset α} {t : α -> Finset β} {b : β} (h : b ∈ s.biUnion t) : ∃ a ∈ s, b ∈ t a := Finset.mem_biUnion.mp h
private lemma mbur {α β : Type*} [DecidableEq β] {s : Finset α} {t : α -> Finset β} {b : β} (h : ∃ a ∈ s, b ∈ t a) : b ∈ s.biUnion t := Finset.mem_biUnion.mpr h
private lemma mump {α : Type*} [DecidableEq α] {a : α} {s t : Finset α} (h : a ∈ s ∪ t) : a ∈ s \/ a ∈ t := Finset.mem_union.mp h
private lemma minp {α : Type*} [DecidableEq α] {a : α} {s t : Finset α} (h : a ∈ s ∩ t) : a ∈ s /\ a ∈ t := Finset.mem_inter.mp h
private lemma minr {α : Type*} [DecidableEq α] {a : α} {s t : Finset α} (h : a ∈ s /\ a ∈ t) : a ∈ s ∩ t := Finset.mem_inter.mpr h
private lemma cp_p {α : Type*} {s : Finset α} (h : 0 < s.card) : s.Nonempty := Finset.card_pos.mp h
private lemma cp_r {α : Type*} {s : Finset α} (h : s.Nonempty) : 0 < s.card := Finset.card_pos.mpr h
private lemma ssir {α : Type*} {a : α} {s : Finset α} (h : a ∈ s) : ({a} : Finset α) ⊆ s := Finset.singleton_subset_iff.mpr h
private lemma dl_p {α : Type*} {s t : Finset α} (h : Disjoint s t) {a : α} (hs : a ∈ s) : a ∉ t := Finset.disjoint_left.mp h hs
private lemma nme {α : Type*} (a : α) : a ∉ (∅ : Finset α) := Finset.notMem_empty a
private lemma isub {α : Type*} [DecidableEq α] {a : α} {s t : Finset α} (h1 : a ∈ t) (h2 : s ⊆ t) : insert a s ⊆ t := Finset.insert_subset h1 h2
private lemma usub {α : Type*} [DecidableEq α] {s t u : Finset α} (h1 : s ⊆ u) (h2 : t ⊆ u) : s ∪ t ⊆ u := Finset.union_subset h1 h2
private lemma ce1p {α : Type*} {s : Finset α} (h : s.card = 1) : ∃ a, s = {a} := Finset.card_eq_one.mp h
private lemma ce2p {α : Type*} [DecidableEq α] {s : Finset α} (h : s.card = 2) : ∃ a b, a ≠ b /\ s = {a, b} := Finset.card_eq_two.mp h
private lemma cul {α : Type*} [DecidableEq α] (s t : Finset α) : (s ∪ t).card <= s.card + t.card := Finset.card_union_le s t
private lemma cil {α : Type*} [DecidableEq α] (a : α) (s : Finset α) : (insert a s).card <= s.card + 1 := Finset.card_insert_le a s
private lemma mul_ {α : Type*} [DecidableEq α] {a : α} {s : Finset α} (t : Finset α) (h : a ∈ s) : a ∈ s ∪ t := Finset.mem_union_left t h
private lemma mur_ {α : Type*} [DecidableEq α] {a : α} {t : Finset α} (s : Finset α) (h : a ∈ t) : a ∈ s ∪ t := Finset.mem_union_right s h
private lemma cinm {α : Type*} [DecidableEq α] {a : α} {s : Finset α} (h : a ∉ s) : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem h
private lemma eenm {α : Type*} [DecidableEq α] {a : α} {s : Finset α} (h : a ∉ s) : s.erase a = s := Finset.erase_eq_of_notMem h
private lemma msdr {α : Type*} [DecidableEq α] {a : α} {s t : Finset α} (h : a ∈ s /\ a ∉ t) : a ∈ s \ t := Finset.mem_sdiff.mpr h
private lemma nmer {α : Type*} [DecidableEq α] (a : α) (s : Finset α) : a ∉ s.erase a := Finset.notMem_erase a s
private lemma esub {α : Type*} [DecidableEq α] (a : α) (s : Finset α) : s.erase a ⊆ s := Finset.erase_subset a s
private lemma cpair {α : Type*} [DecidableEq α] {a b : α} (h : a ≠ b) : ({a, b} : Finset α).card = 2 := Finset.card_pair h
private lemma csing {α : Type*} (a : α) : ({a} : Finset α).card = 1 := Finset.card_singleton a
private lemma cuniv {α : Type*} [Fintype α] : (Finset.univ : Finset α).card = Fintype.card α := Finset.card_univ
private lemma cfin (n : ℕ) : Fintype.card (Fin n) = n := Fintype.card_fin n
private lemma suniv {α : Type*} [Fintype α] (s : Finset α) : s ⊆ Finset.univ := Finset.subset_univ s
private lemma fsub {α : Type*} (p : α -> Prop) [DecidablePred p] (s : Finset α) : s.filter p ⊆ s := Finset.filter_subset p s
private lemma sls {α : Type*} {s : Finset α} {f g : α -> ℕ} (h : ∀ i ∈ s, f i <= g i) : ∑ i ∈ s, f i <= ∑ i ∈ s, g i := Finset.sum_le_sum h
private lemma csdi {α : Type*} [DecidableEq α] (s t : Finset α) : (s \ t).card + (s ∩ t).card = s.card := Finset.card_sdiff_add_card_inter s t
private lemma csds {α : Type*} [DecidableEq α] {s t : Finset α} (h : s ⊆ t) : (t \ s).card = t.card - s.card := Finset.card_sdiff_of_subset h
private lemma sbum {α β : Type*} [DecidableEq β] {s : Finset α} (u : α -> Finset β) {a : α} (h : a ∈ s) : u a ⊆ s.biUnion u := Finset.subset_biUnion_of_mem u h
private lemma no6_of_empty_color {L3 : Finset (Finset (Fin 13))}
   (hno6 : ¬ ∃ c3 : ↑L3 -> Fin 6, ∀ A B : ↑L3, A ≠ B -> (A.1 ∩ B.1).Nonempty -> c3 A ≠ c3 B)
   (c3 : ↑L3 -> Fin 7) (hc3 : ∀ A B : ↑L3, A ≠ B -> (A.1 ∩ B.1).Nonempty -> c3 A ≠ c3 B)
   (c0 : Fin 7) (hempty : ∀ A : ↑L3, c3 A ≠ c0) : False := by
 let f : Fin 7 -> Fin 6 := fun c =>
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
private lemma c3_basic_props (L L3 : Finset (Finset (Fin 13))) (hL3_def : L3 = L.filter fun b => 3 <= b.card)
   (hb4 : ∀ b ∈ L, b.card <= 4) (hn4 : (L.filter fun b => b.card = 4).card = 5)
   (hno3 : ¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
     b₁.card = 4 /\ b₂.card = 4 /\ b₃.card = 4 /\
     Disjoint b₁ b₂ /\ Disjoint b₁ b₃ /\ Disjoint b₂ b₃)
   (hno6 : ¬ ∃ c3 : ↑L3 -> Fin 6, ∀ A B : ↑L3, A ≠ B -> (A.1 ∩ B.1).Nonempty -> c3 A ≠ c3 B)
   (c3 : ↑L3 -> Fin 7) (hc3 : ∀ A B : ↑L3, A ≠ B -> (A.1 ∩ B.1).Nonempty -> c3 A ≠ c3 B) :
   let S := fun c : Fin 7 => (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1
   let a := fun c : Fin 7 => (L3.attach.filter fun A => c3 A = c /\ A.1.card = 4).card
   let b := fun c : Fin 7 => (L3.attach.filter fun A => c3 A = c /\ A.1.card = 3).card
   (∀ c, (S c).card = 4 * a c + 3 * b c) /\
   (∀ c, a c <= 2) /\
   (∑ c : Fin 7, a c = 5) /\
   (∑ c : Fin 7, b c = (L.filter fun x => x.card = 3).card) /\
   (∀ c, 3 <= (S c).card) /\
   (∀ c, (S c).card <= 4 -> (L3.attach.filter fun A => c3 A = c).card = 1) /\
   (∀ c₁ c₂ (A : ↑L3), c3 A = c₁ -> (S c₁).card <= 4 -> c₁ ≠ c₂ -> (A.1 ∩ S c₂).Nonempty) := by
 intro S a b
 have hpw : ∀ c : Fin 7, ((L3.attach.filter fun A => c3 A = c) : Set ↑L3).PairwiseDisjoint (fun A => A.1) := by
   intro c A hA B hB hne; by_contra hnd; rw [Finset.not_disjoint_iff] at hnd; obtain ⟨u, huA, huB⟩ := hnd
   exact hc3 A B hne ⟨u, minr ⟨huA, huB⟩⟩ ((mfp hA).2.trans (mfp hB).2.symm)
 have hw_eq : ∀ c : Fin 7, (S c).card = 4 * a c + 3 * b c := fun c => by
   change ((L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1).card = 4 * a c + 3 * b c
   rw [card_biUnion (hpw c)]
   let F4 := L3.attach.filter fun A => c3 A = c /\ A.1.card = 4
   let F3 := L3.attach.filter fun A => c3 A = c /\ A.1.card = 3
   have hu : L3.attach.filter (fun A => c3 A = c) = F4 ∪ F3 := by
     ext A; simp only [F4, F3, mem_filter, mem_attach, true_and, mem_union]
     constructor
     · intro hc; have hL := (E19L1.mem_L3_filter hL3_def A).1; have h3 := (E19L1.mem_L3_filter hL3_def A).2
       have h4 := hb4 A.1 hL
       by_cases h : A.1.card = 4; exact Or.inl ⟨hc, h⟩; exact Or.inr ⟨hc, by omega⟩
     · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
   have hd : Disjoint F4 F3 := dlp fun A h1 h2 => by
     have := (mfp h1).2.2; have := (mfp h2).2.2; omega
   have h4s : ∑ A ∈ F4, A.1.card = 4 * a c := by
     calc ∑ A ∈ F4, A.1.card = ∑ _A ∈ F4, 4 := sum_congr rfl fun A hA => (mfp hA).2.2
       _ = 4 * a c := by simp [a, F4, mul_comm]
   have h3s : ∑ A ∈ F3, A.1.card = 3 * b c := by
     calc ∑ A ∈ F3, A.1.card = ∑ _A ∈ F3, 3 := sum_congr rfl fun A hA => (mfp hA).2.2
       _ = 3 * b c := by simp [b, F3, mul_comm]
   rw [hu, sum_union hd, h4s, h3s]
 have ha_le2 : ∀ c : Fin 7, a c <= 2 := fun c => by
   by_contra hgt
   have h3 : 3 <= (L3.attach.filter fun A => c3 A = c /\ A.1.card = 4).card := by dsimp only [a] at hgt; omega
   obtain ⟨s3, hs3sub, hs3c⟩ := exists_subset_card_eq h3
   obtain ⟨A₁, A₂, A₃, h12, h13, h23, hs3eq⟩ := card_eq_three.mp hs3c
   have hm1 := hs3sub (hs3eq ▸ mis _ _)
   have hm2 := hs3sub (hs3eq ▸ mim (mis _ _))
   have hm3 := hs3sub (hs3eq ▸ mim (mim (mss _)))
   have hdisj : ∀ X Y, X ∈ L3.attach.filter (fun A => c3 A = c /\ A.1.card = 4) ->
       Y ∈ L3.attach.filter (fun A => c3 A = c /\ A.1.card = 4) -> X ≠ Y -> Disjoint X.1 Y.1 :=
     fun X Y hX hY hXY => by
       by_contra hnd; rw [Finset.not_disjoint_iff] at hnd; obtain ⟨u, huX, huY⟩ := hnd
       exact hc3 X Y hXY ⟨u, minr ⟨huX, huY⟩⟩ ((mfp hX).2.1.trans (mfp hY).2.1.symm)
   exact hno3 ⟨A₁.1, (E19L1.mem_L3_filter hL3_def A₁).1, A₂.1, (E19L1.mem_L3_filter hL3_def A₂).1, A₃.1, (E19L1.mem_L3_filter hL3_def A₃).1,
     (mfp hm1).2.2, (mfp hm2).2.2, (mfp hm3).2.2,
     hdisj A₁ A₂ hm1 hm2 h12, hdisj A₁ A₃ hm1 hm3 h13, hdisj A₂ A₃ hm2 hm3 h23⟩
 have hsum_a : ∑ c : Fin 7, a c = 5 := by
   have h1 : ∑ c : Fin 7, a c = (L3.attach.filter fun A => A.1.card = 4).card := by
     dsimp only [a]; rw [← card_biUnion]
     · congr 1; ext A; simp only [mem_biUnion, mem_univ, true_and, mem_filter, mem_attach]
       exact ⟨fun ⟨_, _, h4⟩ => h4, fun h4 => ⟨c3 A, rfl, h4⟩⟩
     · intro j1 _ j2 _ hne; exact dlp fun A h1 h2 =>
         hne ((mfp h1).2.1.symm.trans (mfp h2).2.1)
   have h2 : (L3.attach.filter fun A => A.1.card = 4).card = (L.filter fun b => b.card = 4).card := by
     refine card_bij (fun A _ => A.1) ?_ ?_ ?_
     · intro A hA; exact mfr ⟨(E19L1.mem_L3_filter hL3_def A).1, (mfp hA).2⟩
     · intro A₁ _ A₂ _ h; exact Subtype.ext h
     · intro x hx; refine ⟨⟨x, hL3_def ▸ mfr ⟨(mfp hx).1, by have := (mfp hx).2; omega⟩⟩,
         mfr ⟨mem_attach _ _, (mfp hx).2⟩, rfl⟩
   rw [h1, h2, hn4]
 have hsum_b : ∑ c : Fin 7, b c = (L.filter fun x => x.card = 3).card := by
   have h1 : ∑ c : Fin 7, b c = (L3.attach.filter fun A => A.1.card = 3).card := by
     dsimp only [b]; rw [← card_biUnion]
     · congr 1; ext A; simp only [mem_biUnion, mem_univ, true_and, mem_filter, mem_attach]
       exact ⟨fun ⟨_, _, h3⟩ => h3, fun h3 => ⟨c3 A, rfl, h3⟩⟩
     · intro j1 _ j2 _ hne; exact dlp fun A h1 h2 =>
         hne ((mfp h1).2.1.symm.trans (mfp h2).2.1)
   have h2 : (L3.attach.filter fun A => A.1.card = 3).card = (L.filter fun x => x.card = 3).card := by
     refine card_bij (fun A _ => A.1) ?_ ?_ ?_
     · intro A hA; exact mfr ⟨(E19L1.mem_L3_filter hL3_def A).1, (mfp hA).2⟩
     · intro A₁ _ A₂ _ h; exact Subtype.ext h
     · intro x hx; refine ⟨⟨x, hL3_def ▸ mfr ⟨(mfp hx).1, by have := (mfp hx).2; omega⟩⟩,
         mfr ⟨mem_attach _ _, (mfp hx).2⟩, rfl⟩
   rw [h1, h2]
 have hw_ge3 : ∀ c : Fin 7, 3 <= (S c).card := fun c => by
   by_contra hlt
   have hw0 : (S c).card = 0 := by have := hw_eq c; by_cases ha : a c = 0 <;> omega
   refine no6_of_empty_color hno6 c3 hc3 c fun A hcA => ?_
   have hA3 : 3 <= A.1.card := (E19L1.mem_L3_filter hL3_def A).2
   have hsub : A.1 ⊆ S c := fun u hu => mbur ⟨A, mfr ⟨mem_attach _ _, hcA⟩, hu⟩
   have := card_le_card hsub; omega
 have hlight_one : ∀ c : Fin 7, (S c).card <= 4 -> (L3.attach.filter fun A => c3 A = c).card = 1 := fun c hle4 => by
   have hsum1 : a c + b c = 1 := by have := hw_eq c; have := hw_ge3 c; omega
   let F4 := L3.attach.filter fun A => c3 A = c /\ A.1.card = 4
   let F3 := L3.attach.filter fun A => c3 A = c /\ A.1.card = 3
   have hu : L3.attach.filter (fun A => c3 A = c) = F4 ∪ F3 := by
     ext A; simp only [F4, F3, mem_filter, mem_attach, true_and, mem_union]
     constructor
     · intro hc; have hL := (E19L1.mem_L3_filter hL3_def A).1; have h3 := (E19L1.mem_L3_filter hL3_def A).2
       have h4 := hb4 A.1 hL
       by_cases h : A.1.card = 4; exact Or.inl ⟨hc, h⟩; exact Or.inr ⟨hc, by omega⟩
     · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
   have hd : Disjoint F4 F3 := dlp fun A h1 h2 => by
     have := (mfp h1).2.2; have := (mfp h2).2.2; omega
   rw [hu, card_union_of_disjoint hd]; exact hsum1
 have hsolo : ∀ c₁ c₂ (A : ↑L3), c3 A = c₁ -> (S c₁).card <= 4 -> c₁ ≠ c₂ -> (A.1 ∩ S c₂).Nonempty := by
   intro c₁ c₂ A hcA hle4 hne; by_contra hemp
   have hdj : Disjoint A.1 (S c₂) := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hemp)
   have h1 := hlight_one c₁ hle4
   obtain ⟨A0, hA0eq⟩ := ce1p h1
   have hAeq : A = A0 := msmp (hA0eq ▸ mfr ⟨mem_attach _ _, hcA⟩)
   let c3' : ↑L3 -> Fin 7 := fun X => if X = A then c₂ else c3 X
   refine no6_of_empty_color hno6 c3' (fun X Y hXY hi => ?_) c₁ fun X hcX => ?_
   · dsimp only [c3']; by_cases hX : X = A <;> by_cases hY : Y = A <;> simp only [hX, hY, ↓reduceIte]
     · exact absurd (hX.trans hY.symm) hXY
     · intro h; subst hX; obtain ⟨u, hu⟩ := hi; obtain ⟨huA, huY⟩ := minp hu
       exact dl_p hdj huA (mbur ⟨Y, mfr ⟨mem_attach _ _, h.symm⟩, huY⟩)
     · intro h; subst hY; obtain ⟨u, hu⟩ := hi; obtain ⟨huX, huA⟩ := minp hu
       exact dl_p hdj huA (mbur ⟨X, mfr ⟨mem_attach _ _, h⟩, huX⟩)
     · exact hc3 X Y hXY hi
   · dsimp only [c3'] at hcX; by_cases hXA : X = A
     · rw [if_pos hXA] at hcX; exact hne hcX.symm
     · rw [if_neg hXA] at hcX
       have hXeq : X = A0 := msmp (hA0eq ▸ mfr ⟨mem_attach _ _, hcX⟩)
       exact hXA (hXeq.trans hAeq.symm)
 exact ⟨hw_eq, ha_le2, hsum_a, hsum_b, hw_ge3, hlight_one, hsolo⟩
private lemma close_P_empty (L L3 : Finset (Finset (Fin 13))) (hL3_def : L3 = L.filter fun b => 3 <= b.card)
   (hsize : ∀ a ∈ L, 2 <= a.card) (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b -> (a ∩ b).card <= 1)
   (hcov : ∀ i j : Fin 13, i ≠ j -> ∃ e ∈ L, i ∈ e /\ j ∈ e) (hb4 : ∀ b ∈ L, b.card <= 4)
   (hMcore : ∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) /\
     (∀ a ∈ M, 13 <= ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) /\
     ¬ ∃ (k : ℕ) (c3 : ↑L3 -> Fin k) (N : Fin k -> Finset (Finset (Fin 13))),
       (∀ A B, A ≠ B -> (A.1 ∩ B.1).Nonempty -> c3 A ≠ c3 B) /\
       (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
       (∀ A e, e ∈ N (c3 A) -> Disjoint A.1 e) /\
       (∀ v, k + ((M.filter fun e => e.card = 2 /\ v ∈ e) \ univ.biUnion N).card <= 13) /\
       ∀ B, B ⊆ univ.filter (fun v =>
           k + ((M.filter fun e => e.card = 2 /\ v ∈ e) \ univ.biUnion N).card = 13) ->
         B.Nonempty ->
         ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter
           fun e => x ∈ e /\ e ⊆ B).card <= 1)
   (c3 : ↑L3 -> Fin 7) (hc3 : ∀ A B : ↑L3, A ≠ B -> (A.1 ∩ B.1).Nonempty -> c3 A ≠ c3 B)
   (hPempty : ∀ v : Fin 13, (L.filter fun e => e.card = 2 /\ v ∈ e).card <= 6) : False := by
 obtain ⟨M, hML, _, _, hno⟩ := hMcore
 let S : Fin 7 -> (Finset (Fin 13)) := fun c => (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1
 let E2 : Finset (Finset (Fin 13)) := L.filter fun e => e.card = 2
 have hexN : ∀ c : Fin 7, ∃ Nc ⊆ E2,
     (∀ e₁ ∈ Nc, ∀ e₂ ∈ Nc, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
     (∀ e ∈ Nc, Disjoint e (S c)) /\
     (∀ e ∈ E2, Disjoint e (S c) -> (∀ e' ∈ Nc, Disjoint e e') -> e ∈ Nc) := fun c => by
   let F := E2.powerset.filter fun Nc =>
     (∀ e₁ ∈ Nc, ∀ e₂ ∈ Nc, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\ (∀ e ∈ Nc, Disjoint e (S c))
   have hFne : F.Nonempty := ⟨∅, mfr ⟨empty_mem_powerset E2, fun _ h => absurd h (nme _), fun _ h => absurd h (nme _)⟩⟩
   obtain ⟨Nc, hNcF, hNcmax⟩ := exists_max_image F Finset.card hFne
   have hNcsub : Nc ⊆ E2 := mem_powerset.mp (mfp hNcF).1
   have hNcpw := (mfp hNcF).2.1
   have hNcdj := (mfp hNcF).2.2
   refine ⟨Nc, hNcsub, hNcpw, hNcdj, fun e heE2 hedj hall => ?_⟩
   by_contra henot
   have hmem : insert e Nc ∈ F := by
     refine mfr ⟨mem_powerset.mpr (isub heE2 hNcsub), ?_, ?_⟩
     · intro e1 h1 e2 h2 hne
       rcases mimp h1 with rfl | h1' <;> rcases mimp h2 with rfl | h2'
       · exact absurd rfl hne
       · exact hall e2 h2'
       · exact (hall e1 h1').symm
       · exact hNcpw e1 h1' e2 h2' hne
     · intro e1 h1; rcases mimp h1 with rfl | h1'
       · exact hedj
       · exact hNcdj e1 h1'
   have hle := hNcmax (insert e Nc) hmem
   rw [cinm henot] at hle; omega
 choose N hNsub hNpw hNdj hNmax using hexN
 refine hno ⟨7, c3, N, hc3, hNpw, ?_, ?_, ?_⟩
 · intro A e he
   have hAsub : A.1 ⊆ S (c3 A) := fun u hu => mbur ⟨A, mfr ⟨mem_attach _ _, rfl⟩, hu⟩
   exact (hNdj (c3 A) e he).symm.mono_left hAsub
 · intro v
   have hsub : (M.filter fun e => e.card = 2 /\ v ∈ e) \ univ.biUnion N ⊆ L.filter fun e => e.card = 2 /\ v ∈ e :=
     sdiff_subset.trans fun e he => mfr ⟨hML (mfp he).1, (mfp he).2⟩
   have := card_le_card hsub; have := hPempty v; omega
 · intro B hBsub ⟨x, hxB⟩
   refine ⟨x, hxB, ?_⟩
   have hzero : (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter fun e => x ∈ e /\ e ⊆ B).card = 0 := by
     rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro e he
     have h1 := mfp he
     have h2 := msdp h1.1
     have h3 := mfp h2.1
     have heE2 : e ∈ E2 := mfr ⟨hML h3.1, h3.2⟩
     have hx_e : x ∈ e := h1.2.1; have heB : e ⊆ B := h1.2.2
     have her1 : (e.erase x).card = 1 := by rw [card_erase_of_mem hx_e, h3.2]
     obtain ⟨y, hyeq⟩ := ce1p her1
     have hy_er : y ∈ e.erase x := hyeq ▸ mss y
     have hyx : y ≠ x := (memp hy_er).1
     have hy_e : y ∈ e := mme hy_er
     have hyB : y ∈ B := heB hy_e
     have he_eq : e = {x, y} := by
       refine (eq_of_subset_of_card_le (isub hx_e (ssir hy_e)) ?_).symm
       rw [cpair hyx.symm, h3.2]
     have hfree : ∀ u ∈ B, (L.filter fun f => f.card = 2 /\ u ∈ f).card = 6 /\
         ∀ c : Fin 7, ∀ f ∈ N c, u ∉ f := fun u huB => by
       have h13 : 7 + ((M.filter fun f => f.card = 2 /\ u ∈ f) \ univ.biUnion N).card = 13 := (mfp (hBsub huB)).2
       have hsub : (M.filter fun f => f.card = 2 /\ u ∈ f) \ univ.biUnion N ⊆ L.filter fun f => f.card = 2 /\ u ∈ f :=
         sdiff_subset.trans fun f hf => mfr ⟨hML (mfp hf).1, (mfp hf).2⟩
       have hle6 := hPempty u
       have hcard6 : (L.filter fun f => f.card = 2 /\ u ∈ f).card = 6 := by have := card_le_card hsub; omega
       have heq := eq_of_subset_of_card_le hsub (by omega)
       refine ⟨hcard6, fun c f hf hu_f => ?_⟩
       have hfL : f ∈ L.filter fun f => f.card = 2 /\ u ∈ f :=
         mfr ⟨(mfp (hNsub c hf)).1, (mfp (hNsub c hf)).2, hu_f⟩
       have hfm : f ∈ (M.filter fun f => f.card = 2 /\ u ∈ f) \ univ.biUnion N := heq ▸ hfL
       exact (msdp hfm).2 (mbur ⟨c, mem_univ c, hf⟩)
     have ⟨hdx6, hxf⟩ := hfree x hxB
     have ⟨hdy6, hyf⟩ := hfree y hyB
     have hinS_le3 : ∀ u : Fin 13, (L.filter fun f => f.card = 2 /\ u ∈ f).card = 6 ->
         (univ.filter fun c : Fin 7 => u ∈ S c).card <= 3 := fun u hu6 => by
       have h12 := deg_eq_12_gen L hsize hlin hcov hb4 u
       have hinS := inS_card_eq_d3_add_d4 L L3 hL3_def hb4 c3 hc3 S (fun _ => rfl) u
       rw [hinS]
       change (L.filter fun b => b.card = 2 /\ u ∈ b).card + 3 * (L.filter fun b => b.card = 4 /\ u ∈ b).card +
         2 * (L.filter fun b => b.card = 3 /\ u ∈ b).card = 12 at h12
       change (L.filter fun b => b.card = 4 /\ u ∈ b).card + (L.filter fun b => b.card = 3 /\ u ∈ b).card <= 3
       omega
     have hxS := hinS_le3 x hdx6; have hyS := hinS_le3 y hdy6
     have hex_c : ∃ c : Fin 7, x ∉ S c /\ y ∉ S c := by
       by_contra hall; push Not at hall
       have hu : (univ : Finset (Fin 7)) ⊆ (univ.filter fun c : Fin 7 => x ∈ S c) ∪ (univ.filter fun c : Fin 7 => y ∈ S c) := fun c _ => by
         by_cases hxS' : x ∈ S c; exact mul_ _ (mfr ⟨mem_univ c, hxS'⟩)
         exact mur_ _ (mfr ⟨mem_univ c, hall c hxS'⟩)
       have h7 := card_le_card hu; have hle := cul (univ.filter fun c : Fin 7 => x ∈ S c) (univ.filter fun c : Fin 7 => y ∈ S c)
       rw [cuniv, cfin] at h7; omega
     obtain ⟨c0, hxS0, hyS0⟩ := hex_c
     have hedj : Disjoint e (S c0) := dlp fun u hu huS => by
       rw [he_eq] at hu; rcases mimp hu with rfl | hu'
       · exact hxS0 huS
       · rw [msmp hu'] at huS; exact hyS0 huS
     have hall_dj : ∀ f ∈ N c0, Disjoint e f := fun f hf => dlp fun u hu huf => by
       rw [he_eq] at hu; rcases mimp hu with rfl | hu'
       · exact hxf c0 f hf huf
       · rw [msmp hu'] at huf; exact hyf c0 f hf huf
     exact h2.2 (mbur ⟨c0, mem_univ c0, hNmax c0 e heE2 hedj hall_dj⟩)
   omega
namespace E19H2H1P3
lemma m_equivs {a b w : ℕ} (ha : a <= 2) (hw : w = 4 * a + 3 * b) (hge : 3 <= w) :
   w ≠ 5 /\ 1 <= a + b /\ (a + b = 1 ↔ w <= 4) /\ (2 <= a + b ↔ 6 <= w) /\ (3 <= a + b ↔ 9 <= w) /\ (4 <= a + b ↔ 12 <= w) := by
 refine ⟨by omega, by omega, by constructor <;> omega, by constructor <;> omega, by constructor <;> omega, by constructor <;> omega⟩
lemma m3_card_le3 {m : Fin 7 -> ℕ} (hm1 : ∀ c, 1 <= m c) (hsum : ∑ c : Fin 7, m c <= 13) :
   (univ.filter fun c : Fin 7 => 3 <= m c).card <= 3 /\
   ((univ.filter fun c : Fin 7 => 3 <= m c).card = 3 ->
     ∑ c : Fin 7, m c = 13 /\
     ∀ c : Fin 7, m c < 3 -> m c = 1) := by
 let M3 := univ.filter fun c : Fin 7 => 3 <= m c
 have hpart : ∑ c : Fin 7, m c = (∑ c ∈ M3, m c) + ∑ c ∈ univ \ M3, m c := by
   rw [← sum_union disjoint_sdiff]
   congr 1; ext c; simp [M3]
 have hge3 : 3 * M3.card <= ∑ c ∈ M3, m c := by
   calc 3 * M3.card = ∑ _c ∈ M3, 3 := by simp [mul_comm]
     _ <= _ := sls fun c hc => (mfp hc).2
 have hle7 : M3.card <= 7 := by
   calc M3.card <= (univ : Finset (Fin 7)).card := clc (suniv _)
     _ = 7 := by simp
 have hcomp : (univ \ M3).card = 7 - M3.card := by
   rw [csds (suniv _), cuniv, cfin]
 have hge1 : 7 - M3.card <= ∑ c ∈ univ \ M3, m c := by
   calc 7 - M3.card = ∑ _c ∈ univ \ M3, 1 := by simp [hcomp]
     _ <= _ := sls fun c _ => hm1 c
 have hle3 : M3.card <= 3 := by omega
 refine ⟨hle3, fun h3 => ?_⟩
 change M3.card = 3 at h3
 refine ⟨by omega, fun c hc => ?_⟩
 have hc_in : c ∈ univ \ M3 := msdr ⟨mem_univ c, fun h => by have := (mfp h).2; omega⟩
 have hadd := add_sum_erase (univ \ M3) m hc_in
 have her : ((univ \ M3).erase c).card = 3 := by rw [ceom hc_in, hcomp, h3]
 have hrest : 3 <= ∑ x ∈ (univ \ M3).erase c, m x := by
   calc 3 = ∑ _x ∈ (univ \ M3).erase c, 1 := by simp [her]
     _ <= _ := sls fun x _ => hm1 x
 have hm1c := hm1 c
 omega
structure P3Env where
 L : Finset (Finset (Fin 13))
 L3 : Finset (Finset (Fin 13))
 hL3_def : L3 = L.filter fun b => 3 <= b.card
 hsize : ∀ a ∈ L, 2 <= a.card
 hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b -> (a ∩ b).card <= 1
 hcov : ∀ i j : Fin 13, i ≠ j -> ∃ e ∈ L, i ∈ e /\ j ∈ e
 hb4 : ∀ b ∈ L, b.card <= 4
 hn4 : (L.filter fun b => b.card = 4).card = 5
 hW12 : 12 <= (L3.biUnion id).card
 hL3_lo : 12 <= L3.card
 hL3_hi : L3.card <= 13
 hno3 : ¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
   b₁.card = 4 /\ b₂.card = 4 /\ b₃.card = 4 /\
   Disjoint b₁ b₂ /\ Disjoint b₁ b₃ /\ Disjoint b₂ b₃
 hQ10 : (univ.filter fun v : Fin 13 => 10 <= (L.filter fun e => e.card = 2 /\ v ∈ e).card).card <= 1
 c3 : ↑L3 -> Fin 7
 hc3 : ∀ A B, A ≠ B -> (A.1 ∩ B.1).Nonempty -> c3 A ≠ c3 B
 S : Fin 7 -> (Finset (Fin 13))
 hS_def : ∀ c, S c = (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1
 a : Fin 7 -> ℕ
 b : Fin 7 -> ℕ
 w : Fin 7 -> ℕ
 ha_def : ∀ c, a c = (L3.attach.filter fun A => c3 A = c /\ A.1.card = 4).card
 hb_def : ∀ c, b c = (L3.attach.filter fun A => c3 A = c /\ A.1.card = 3).card
 hw_def : ∀ c, w c = (S c).card
 hw_eq : ∀ c, w c = 4 * a c + 3 * b c
 ha_le2 : ∀ c, a c <= 2
 hsum_a : ∑ c : Fin 7, a c = 5
 hsum_b : ∑ c : Fin 7, b c = (L.filter fun x => x.card = 3).card
 hw_ge3 : ∀ c, 3 <= w c
 hw2_inter : ∀ (c₁ c₂ : Fin 7) (A : ↑L3), c3 A = c₁ -> w c₂ + A.1.card < w c₁ -> (A.1 ∩ S c₂).Nonempty
 hlight_one : ∀ c, w c <= 4 -> (L3.attach.filter fun A => c3 A = c).card = 1
 hsolo_inter : ∀ (c₁ c₂ : Fin 7) (A : ↑L3), c3 A = c₁ -> w c₁ <= 4 -> c₁ ≠ c₂ -> (A.1 ∩ S c₂).Nonempty
 hw12_le1 : (univ.filter fun c : Fin 7 => 12 <= w c).card <= 1
 s : Fin 13
 hsP : s ∈ univ.filter fun v : Fin 13 => 7 <= (L.filter fun e => e.card = 2 /\ v ∈ e).card
 hs10 : ∀ v ∈ univ.filter (fun v : Fin 13 => 7 <= (L.filter fun e => e.card = 2 /\ v ∈ e).card),
   10 <= (L.filter fun e => e.card = 2 /\ v ∈ e).card -> v = s
 hP3 : (univ.filter fun v : Fin 13 => 7 <= (L.filter fun e => e.card = 2 /\ v ∈ e).card).card <= 3
namespace P3Env
def d2 (e : P3Env) (v : Fin 13) : ℕ := (e.L.filter fun x => x.card = 2 /\ v ∈ x).card
def d3 (e : P3Env) (v : Fin 13) : ℕ := (e.L.filter fun x => x.card = 3 /\ v ∈ x).card
def d4 (e : P3Env) (v : Fin 13) : ℕ := (e.L.filter fun x => x.card = 4 /\ v ∈ x).card
def m (e : P3Env) (c : Fin 7) : ℕ := e.a c + e.b c
def P (e : P3Env) : (Finset (Fin 13)) := univ.filter fun v : Fin 13 => 7 <= e.d2 v
def avail (e : P3Env) (v : Fin 13) (c : Fin 7) : ℕ :=
 ((e.L.filter fun x => x.card = 2 /\ v ∈ x).filter fun x => Disjoint x (e.S c)).card
def need (e : P3Env) (v : Fin 13) : ℕ := if v = e.s then e.d2 v - 6 else e.d2 v - 5
def cap (e : P3Env) (c : Fin 7) : ℕ := 2 * ((13 - e.w c) / 2)
lemma hn3_eq (e : P3Env) : (e.L.filter fun b => b.card = 3).card = e.L3.card - 5 := by
 have hu : e.L3 = (e.L.filter fun b => b.card = 4) ∪ (e.L.filter fun b => b.card = 3) := by
   rw [e.hL3_def]; ext x; simp only [mem_filter, mem_union]
   constructor
   · rintro ⟨hxL, hx3⟩; have := e.hb4 x hxL; by_cases h4 : x.card = 4; exact Or.inl ⟨hxL, h4⟩; exact Or.inr ⟨hxL, by omega⟩
   · rintro (⟨hxL, h4⟩ | ⟨hxL, h3⟩) <;> exact ⟨hxL, by omega⟩
 have hd : Disjoint (e.L.filter fun b => b.card = 4) (e.L.filter fun b => b.card = 3) :=
   dlp fun x h1 h2 => by have := (mfp h1).2; have := (mfp h2).2; omega
 have := cuod hd; rw [← hu, e.hn4] at this; omega
lemma hsum_m (e : P3Env) : ∑ c : Fin 7, e.m c = e.L3.card := by
 simp only [m]; rw [sum_add_distrib, e.hsum_a, e.hsum_b, e.hn3_eq]; have := e.hL3_lo; omega
lemma hm_ge1 (e : P3Env) (c : Fin 7) : 1 <= e.m c :=
 (m_equivs (e.ha_le2 c) (e.hw_eq c) (e.hw_ge3 c)).2.1
lemma hm3_info (e : P3Env) :
   (univ.filter fun c : Fin 7 => 3 <= e.m c).card <= 3 /\
   ((univ.filter fun c : Fin 7 => 3 <= e.m c).card = 3 ->
     ∑ c : Fin 7, e.m c = 13 /\ ∀ c : Fin 7, e.m c < 3 -> e.m c = 1) :=
 m3_card_le3 e.hm_ge1 (by rw [e.hsum_m]; exact e.hL3_hi)
lemma htypes (e : P3Env) (v : Fin 13) (hvP : v ∈ e.P) :
   (e.d4 v = 0 /\ e.d3 v = 0 /\ e.d2 v = 12) \/
   (e.d4 v = 0 /\ e.d3 v = 1 /\ e.d2 v = 10) \/
   (e.d4 v = 1 /\ e.d3 v = 0 /\ e.d2 v = 9) \/
   (e.d4 v = 0 /\ e.d3 v = 2 /\ e.d2 v = 8) \/
   (e.d4 v = 1 /\ e.d3 v = 1 /\ e.d2 v = 7) := by
 have hPb := E19L1.P7_counting_bounds e.L e.hsize e.hlin e.hcov e.hb4 e.hn4
   (e.hL3_def ▸ e.hW12) (by rw [← e.hL3_def]; have := e.hL3_lo; omega) (e.hL3_def ▸ e.hL3_hi)
 exact hPb.2.2.2.1 v hvP
lemma hinS_eq (e : P3Env) (v : Fin 13) : (univ.filter fun c : Fin 7 => v ∈ e.S c).card = e.d4 v + e.d3 v :=
 inS_card_eq_d3_add_d4 e.L e.L3 e.hL3_def e.hb4 e.c3 e.hc3 e.S e.hS_def v
lemma hzero_pair (e : P3Env) (v : Fin 13) (c₁ c₂ : Fin 7) (hne : c₁ ≠ c₂)
   (h1 : v ∉ e.S c₁) (h2 : v ∉ e.S c₂) (hz1 : e.avail v c₁ = 0) (hz2 : e.avail v c₂ = 0) :
   e.d2 v <= e.m c₁ * e.m c₂ := by
 have h := avail_add_avail_ge e.L e.L3 e.hL3_def e.hlin e.hb4 e.c3 e.S e.hS_def e.a e.b e.ha_def e.hb_def v c₁ c₂ hne h1 h2
 change e.d2 v <= e.avail v c₁ + e.avail v c₂ + e.m c₁ * e.m c₂ at h; omega
lemma hzero_w (e : P3Env) (v : Fin 13) (c : Fin 7) (hvS : v ∉ e.S c) (hz : e.avail v c = 0) :
   e.d2 v <= e.w c := by
 have h := avail_ge_d2_sub_w e.L e.hlin (e.S c) v hvS
 rw [← e.hw_def c] at h; change e.d2 v <= e.avail v c + e.w c at h; omega
lemma hbon_solo4 (e : P3Env) (v : Fin 13) (c cL : Fin 7) (hvS : v ∉ e.S c)
   (hw9 : 9 <= e.w c) (hwL4 : e.w cL = 4) (hvSL : v ∈ e.S cL) :
   e.d2 v + 3 <= e.avail v c + e.w c := by
 have hw2' : ∀ (c₁ c₂ : Fin 7) (A : ↑e.L3), e.c3 A = c₁ -> (e.S c₂).card + A.1.card < (e.S c₁).card -> (A.1 ∩ e.S c₂).Nonempty :=
   fun c₁ c₂ A hc hlt => e.hw2_inter c₁ c₂ A hc (by rw [e.hw_def c₁, e.hw_def c₂]; exact hlt)
 have hlo' : ∀ x, (e.S x).card <= 4 -> (e.L3.attach.filter fun A => e.c3 A = x).card = 1 :=
   fun x hle => e.hlight_one x (by rw [e.hw_def x]; exact hle)
 have hbon := avail_ge_exact_bonus e.L e.L3 e.hL3_def e.hlin e.hno3 e.c3 e.hc3 e.S e.hS_def e.a e.b e.ha_def e.hb_def hw2' hlo' v c hvS
 dsimp only at hbon
 rw [← e.hw_def c] at hbon
 have hm3 : 3 <= e.m c := (m_equivs (e.ha_le2 c) (e.hw_eq c) (e.hw_ge3 c)).2.2.2.2.1.mpr hw9
 have hScL_eq : (e.S cL).card = 4 := by rw [← e.hw_def cL]; exact hwL4
 obtain ⟨B₀, hB₀⟩ := ce1p (e.hlight_one cL (by omega))
 have hScL_B : e.S cL = B₀.1 := by rw [e.hS_def cL, hB₀, singleton_biUnion]
 have hB0_c : e.c3 B₀ = cL := (mfp (show B₀ ∈ e.L3.attach.filter fun A => e.c3 A = cL by rw [hB₀]; exact mss B₀)).2
 have hB0_card : B₀.1.card = 4 := by rw [← hScL_B]; exact hScL_eq
 have hpos : 1 <= (e.L3.attach.filter fun A => v ∈ A.1 /\ A.1.card = 4 /\ (e.S (e.c3 A)).card = 4).card :=
   cp_r ⟨B₀, mfr ⟨mem_attach _ B₀, hScL_B ▸ hvSL, hB0_card, hB0_c ▸ hScL_eq⟩⟩
 have hm_ge3 : 3 <= (if 9 <= e.w c then e.a c else 0) + (if 8 <= e.w c then e.b c else 0) := by
   rw [if_pos hw9, if_pos (by omega)]; exact hm3
 have hmin3 : min 3 (max ((if 9 <= e.w c then e.a c else 0) + (if 8 <= e.w c then e.b c else 0)) (if e.a c = 2 then 1 else 0)) = 3 := by omega
 rw [hmin3] at hbon
 change e.d2 v + _ + _ + _ <= e.avail v c + e.w c at hbon; omega
lemma hbon_solo3 (e : P3Env) (v : Fin 13) (c : Fin 7) (hvS : v ∉ e.S c) (hw9 : 9 <= e.w c) :
   e.d2 v + 2 * (univ.filter fun cL : Fin 7 => v ∈ e.S cL /\ e.w cL = 3).card <= e.avail v c + e.w c := by
 have hw2' : ∀ (c₁ c₂ : Fin 7) (A : ↑e.L3), e.c3 A = c₁ -> (e.S c₂).card + A.1.card < (e.S c₁).card -> (A.1 ∩ e.S c₂).Nonempty :=
   fun c₁ c₂ A hc hlt => e.hw2_inter c₁ c₂ A hc (by rw [e.hw_def c₁, e.hw_def c₂]; exact hlt)
 have hlo' : ∀ x, (e.S x).card <= 4 -> (e.L3.attach.filter fun A => e.c3 A = x).card = 1 :=
   fun x hle => e.hlight_one x (by rw [e.hw_def x]; exact hle)
 have hbon := avail_ge_exact_bonus e.L e.L3 e.hL3_def e.hlin e.hno3 e.c3 e.hc3 e.S e.hS_def e.a e.b e.ha_def e.hb_def hw2' hlo' v c hvS
 dsimp only at hbon
 rw [← e.hw_def c] at hbon
 have hm3 : 3 <= e.m c := (m_equivs (e.ha_le2 c) (e.hw_eq c) (e.hw_ge3 c)).2.2.2.2.1.mpr hw9
 have hm_ge3 : 3 <= (if 8 <= e.w c then e.a c else 0) + (if 7 <= e.w c then e.b c else 0) := by
   rw [if_pos (by omega), if_pos (by omega)]; exact hm3
 have hmin2 : min 2 ((if 8 <= e.w c then e.a c else 0) + (if 7 <= e.w c then e.b c else 0)) = 2 := by omega
 rw [hmin2] at hbon
 have hcnt : (univ.filter fun cL : Fin 7 => v ∈ e.S cL /\ e.w cL = 3).card <=
     (e.L3.attach.filter fun A => v ∈ A.1 /\ A.1.card = 3 /\ (e.S (e.c3 A)).card = 3).card := by
   have hsub : (univ.filter fun cL : Fin 7 => v ∈ e.S cL /\ e.w cL = 3) ⊆
       (e.L3.attach.filter fun A => v ∈ A.1 /\ A.1.card = 3 /\ (e.S (e.c3 A)).card = 3).image e.c3 := by
     intro cL hcL
     obtain ⟨_, hvSL, hw3⟩ := mfp hcL
     obtain ⟨B₀, hB₀⟩ := ce1p (e.hlight_one cL (by omega))
     have hScL_B : e.S cL = B₀.1 := by rw [e.hS_def cL, hB₀, singleton_biUnion]
     have hB0_c : e.c3 B₀ = cL := (mfp (show B₀ ∈ e.L3.attach.filter fun A => e.c3 A = cL by rw [hB₀]; exact mss B₀)).2
     have hScL_eq : (e.S cL).card = 3 := by rw [← e.hw_def cL]; exact hw3
     exact mem_image.mpr ⟨B₀, mfr ⟨mem_attach _ B₀, hScL_B ▸ hvSL, hScL_B ▸ hScL_eq, hB0_c ▸ hScL_eq⟩, hB0_c⟩
   exact (clc hsub).trans card_image_le
 change e.d2 v + _ + _ + _ <= e.avail v c + e.w c at hbon; omega
lemma hw4_of_d3_0 (e : P3Env) (v : Fin 13) (cL : Fin 7) (hd3 : e.d3 v = 0) (hwL : e.w cL <= 4) (hvSL : v ∈ e.S cL) :
   e.w cL = 4 := by
 rw [e.hS_def cL, mem_biUnion] at hvSL
 obtain ⟨A, hA, hvA⟩ := hvSL
 have hAm : A.1 ∈ e.L.filter fun b => 3 <= b.card := by rw [← e.hL3_def]; exact A.2
 have hAL := (mfp hAm).1; have hA3 := (mfp hAm).2; have hA4 := e.hb4 A.1 hAL
 have hAeq4 : A.1.card = 4 := by
   by_contra hne; have hpos : 0 < e.d3 v := cp_r ⟨A.1, mfr ⟨hAL, by omega, hvA⟩⟩; omega
 obtain ⟨B₀, hB₀⟩ := ce1p (e.hlight_one cL hwL)
 have hScL : e.S cL = B₀.1 := by rw [e.hS_def cL, hB₀, singleton_biUnion]
 have hAB : A = B₀ := msmp (hB₀ ▸ hA)
 rw [e.hw_def cL, hScL, ← hAB, hAeq4]
lemma hw3_of_d4_0 (e : P3Env) (v : Fin 13) (cL : Fin 7) (hd4 : e.d4 v = 0) (hwL : e.w cL <= 4) (hvSL : v ∈ e.S cL) :
   e.w cL = 3 := by
 rw [e.hS_def cL, mem_biUnion] at hvSL
 obtain ⟨A, hA, hvA⟩ := hvSL
 have hAm : A.1 ∈ e.L.filter fun b => 3 <= b.card := by rw [← e.hL3_def]; exact A.2
 have hAL := (mfp hAm).1; have hA3 := (mfp hAm).2; have hA4 := e.hb4 A.1 hAL
 have hAeq3 : A.1.card = 3 := by
   by_contra hne; have hpos : 0 < e.d4 v := cp_r ⟨A.1, mfr ⟨hAL, by omega, hvA⟩⟩; omega
 obtain ⟨B₀, hB₀⟩ := ce1p (e.hlight_one cL hwL)
 have hScL : e.S cL = B₀.1 := by rw [e.hS_def cL, hB₀, singleton_biUnion]
 have hAB : A = B₀ := msmp (hB₀ ▸ hA)
 rw [e.hw_def cL, hScL, ← hAB, hAeq3]
lemma hpos_out_eq (e : P3Env) (T : Finset (Fin 7)) (v : Fin 13) :
   (univ.filter fun c : Fin 7 => c ∉ T /\ 1 <= e.avail v c).card +
   (univ.filter fun c : Fin 7 => c ∉ T /\ v ∈ e.S c).card +
   (univ.filter fun c : Fin 7 => c ∉ T /\ v ∉ e.S c /\ e.avail v c = 0).card + T.card = 7 := by
 let A1 := univ.filter fun c : Fin 7 => c ∉ T /\ 1 <= e.avail v c
 let A2 := univ.filter fun c : Fin 7 => c ∉ T /\ v ∈ e.S c
 let A3 := univ.filter fun c : Fin 7 => c ∉ T /\ v ∉ e.S c /\ e.avail v c = 0
 have hd12 : Disjoint A1 A2 := dlp fun c h1 h2 => not_mem_S_of_avail_pos e.L (e.S c) v (mfp h1).2.2 (mfp h2).2.2
 have hd13 : Disjoint A1 A3 := dlp fun c h1 h3 => by have := (mfp h1).2.2; have := (mfp h3).2.2.2; omega
 have hd23 : Disjoint A2 A3 := dlp fun c h2 h3 => (mfp h3).2.2.1 (mfp h2).2.2
 have hd123T : Disjoint (A1 ∪ A2 ∪ A3) T := dlp fun c h1 hT => by
   rcases mump h1 with h12 | h3
   · rcases mump h12 with h1' | h2'; exact (mfp h1').2.1 hT; exact (mfp h2').2.1 hT
   · exact (mfp h3).2.1 hT
 have huniv : A1 ∪ A2 ∪ A3 ∪ T = univ := by
   ext c; simp only [A1, A2, A3, mem_union, mem_filter, mem_univ, true_and, iff_true]
   by_cases hT : c ∈ T
   · exact Or.inr hT
   · by_cases hvS : v ∈ e.S c
     · exact Or.inl (Or.inl (Or.inr ⟨hT, hvS⟩))
     · by_cases hav : 1 <= e.avail v c
       · exact Or.inl (Or.inl (Or.inl ⟨hT, hav⟩))
       · exact Or.inl (Or.inr ⟨hT, hvS, by omega⟩)
 have hc : (A1 ∪ A2 ∪ A3 ∪ T).card = 7 := by rw [huniv, cuniv, cfin]
 rw [cuod hd123T, cuod (disjoint_union_left.mpr ⟨hd13, hd23⟩), cuod hd12] at hc; exact hc
lemma hneed_le (e : P3Env) (v : Fin 13) (hvP : v ∈ e.P) :
   e.need v <= (univ.filter fun c : Fin 7 => 1 <= e.avail v c).card := by
 have hpe := e.hpos_out_eq ∅ v
 simp only [nme, not_false_eq_true, true_and, card_empty, add_zero] at hpe
 rw [e.hinS_eq v] at hpe
 let Z := univ.filter fun c : Fin 7 => v ∉ e.S c /\ e.avail v c = 0
 change (univ.filter fun c : Fin 7 => 1 <= e.avail v c).card + (e.d4 v + e.d3 v) + Z.card = 7 at hpe
 have hm3 := e.hm3_info
 rcases e.htypes v hvP with ⟨hd4, hd3, hd2⟩ | ⟨hd4, hd3, hd2⟩ | ⟨hd4, hd3, hd2⟩ | ⟨hd4, hd3, hd2⟩ | ⟨hd4, hd3, hd2⟩
 · have hvs : v = e.s := e.hs10 v hvP (by change 10 <= e.d2 v; omega)
   have hZ1 : Z.card <= 1 := (clc fun c hc => mfr ⟨mem_univ c, by have := e.hzero_w v c (mfp hc).2.1 (mfp hc).2.2; omega⟩).trans e.hw12_le1
   simp only [need, if_pos hvs]; omega
 · have hvs : v = e.s := e.hs10 v hvP (by change 10 <= e.d2 v; omega)
   have hZ2 : Z.card <= 2 := by
     by_contra hgt
     have hZsub : Z ⊆ univ.filter fun c : Fin 7 => 3 <= e.m c := fun c hc => by
       have hw := e.hzero_w v c (mfp hc).2.1 (mfp hc).2.2
       exact mfr ⟨mem_univ c, (m_equivs (e.ha_le2 c) (e.hw_eq c) (e.hw_ge3 c)).2.2.2.2.1.mpr (by omega)⟩
     have hM3_3 : (univ.filter fun c : Fin 7 => 3 <= e.m c).card = 3 := by have := clc hZsub; have := hm3.1; omega
     have hZeq : Z = univ.filter fun c : Fin 7 => 3 <= e.m c := eoscl hZsub (by omega)
     obtain ⟨c0, hc0S⟩ := cp_p (by rw [e.hinS_eq v]; omega : 0 < (univ.filter fun c : Fin 7 => v ∈ e.S c).card)
     have hc0nZ : c0 ∉ Z := fun h => (mfp h).2.1 (mfp hc0S).2
     have hc0m1 : e.m c0 = 1 := (hm3.2 hM3_3).2 c0 (by by_contra hge; exact hc0nZ (hZeq.symm ▸ mfr ⟨mem_univ c0, by omega⟩))
     have hc0w3 : e.w c0 = 3 := e.hw3_of_d4_0 v c0 hd4 ((m_equivs (e.ha_le2 c0) (e.hw_eq c0) (e.hw_ge3 c0)).2.2.1.mp hc0m1) (mfp hc0S).2
     have hex11 : ∃ c ∈ Z, e.w c <= 11 := by
       by_contra hno; push Not at hno
       have := clc (show Z ⊆ univ.filter fun c : Fin 7 => 12 <= e.w c from fun c hc => mfr ⟨mem_univ c, by have := hno c hc; omega⟩)
       have := e.hw12_le1; omega
     obtain ⟨c, hcZ, hwc11⟩ := hex11
     have hbon := e.hbon_solo3 v c (mfp hcZ).2.1 (by have := e.hzero_w v c (mfp hcZ).2.1 (mfp hcZ).2.2; omega)
     have h1 : 1 <= (univ.filter fun cL : Fin 7 => v ∈ e.S cL /\ e.w cL = 3).card :=
       cp_r ⟨c0, mfr ⟨mem_univ c0, (mfp hc0S).2, hc0w3⟩⟩
     have hz := (mfp hcZ).2.2; omega
   simp only [need, if_pos hvs]; omega
 · have hZ2 : Z.card <= 2 := by
     by_contra hgt
     have hZsub : Z ⊆ univ.filter fun c : Fin 7 => 3 <= e.m c := fun c hc => by
       have hw := e.hzero_w v c (mfp hc).2.1 (mfp hc).2.2
       exact mfr ⟨mem_univ c, (m_equivs (e.ha_le2 c) (e.hw_eq c) (e.hw_ge3 c)).2.2.2.2.1.mpr (by omega)⟩
     have hM3_3 : (univ.filter fun c : Fin 7 => 3 <= e.m c).card = 3 := by have := clc hZsub; have := hm3.1; omega
     have hZeq : Z = univ.filter fun c : Fin 7 => 3 <= e.m c := eoscl hZsub (by omega)
     obtain ⟨c0, hc0S⟩ := cp_p (by rw [e.hinS_eq v]; omega : 0 < (univ.filter fun c : Fin 7 => v ∈ e.S c).card)
     have hc0nZ : c0 ∉ Z := fun h => (mfp h).2.1 (mfp hc0S).2
     have hc0m1 : e.m c0 = 1 := (hm3.2 hM3_3).2 c0 (by by_contra hge; exact hc0nZ (hZeq.symm ▸ mfr ⟨mem_univ c0, by omega⟩))
     have hc0w4 : e.w c0 = 4 := e.hw4_of_d3_0 v c0 hd3 ((m_equivs (e.ha_le2 c0) (e.hw_eq c0) (e.hw_ge3 c0)).2.2.1.mp hc0m1) (mfp hc0S).2
     have hex11 : ∃ c ∈ Z, e.w c <= 11 := by
       by_contra hno; push Not at hno
       have := clc (show Z ⊆ univ.filter fun c : Fin 7 => 12 <= e.w c from fun c hc => mfr ⟨mem_univ c, by have := hno c hc; omega⟩)
       have := e.hw12_le1; omega
     obtain ⟨c, hcZ, hwc11⟩ := hex11
     have hbon := e.hbon_solo4 v c c0 (mfp hcZ).2.1 (by have := e.hzero_w v c (mfp hcZ).2.1 (mfp hcZ).2.2; omega) hc0w4 (mfp hc0S).2
     have hz := (mfp hcZ).2.2; omega
   simp only [need]; split_ifs <;> omega
 · have hZ2 : Z.card <= 2 := by
     by_contra hgt
     have hZsub : Z ⊆ univ.filter fun c : Fin 7 => 3 <= e.m c := fun c hc => by
       have hrest : 2 <= (Z.erase c).card := by rw [ceom hc]; omega
       have hex3 : ∃ c' ∈ Z.erase c, e.w c' <= 11 := by
         by_contra hno; push Not at hno
         have := clc (show Z.erase c ⊆ univ.filter fun x : Fin 7 => 12 <= e.w x from fun x hx => mfr ⟨mem_univ x, by have := hno x hx; omega⟩)
         have := e.hw12_le1; omega
       obtain ⟨c', hc', hwc'11⟩ := hex3
       have hmc'3 : e.m c' <= 3 := by
         by_contra hgt'; have := (m_equivs (e.ha_le2 c') (e.hw_eq c') (e.hw_ge3 c')).2.2.2.2.2.mp (by change 4 <= e.m c'; omega); omega
       have hne : c ≠ c' := (memp hc').1.symm
       have hp := e.hzero_pair v c c' hne (mfp hc).2.1 (mfp (mme hc')).2.1 (mfp hc).2.2 (mfp (mme hc')).2.2
       exact mfr ⟨mem_univ c, by nlinarith⟩
     have hM3_3 : (univ.filter fun c : Fin 7 => 3 <= e.m c).card = 3 := by have := clc hZsub; have := hm3.1; omega
     have hZeq : Z = univ.filter fun c : Fin 7 => 3 <= e.m c := eoscl hZsub (by omega)
     have hS3 : (univ.filter fun cL : Fin 7 => v ∈ e.S cL /\ e.w cL = 3).card = 2 := by
       have heq : (univ.filter fun cL : Fin 7 => v ∈ e.S cL /\ e.w cL = 3) = univ.filter fun cL : Fin 7 => v ∈ e.S cL := by
         ext cL; simp only [mem_filter, mem_univ, true_and, and_iff_left_iff_imp]; intro hvS
         have hcnZ : cL ∉ Z := fun h => (mfp h).2.1 hvS
         have hm1 : e.m cL = 1 := (hm3.2 hM3_3).2 cL (by by_contra hge; exact hcnZ (hZeq.symm ▸ mfr ⟨mem_univ cL, by omega⟩))
         exact e.hw3_of_d4_0 v cL hd4 ((m_equivs (e.ha_le2 cL) (e.hw_eq cL) (e.hw_ge3 cL)).2.2.1.mp hm1) hvS
       rw [heq, e.hinS_eq v]; omega
     have hex11 : ∃ c ∈ Z, e.w c <= 11 := by
       by_contra hno; push Not at hno
       have := clc (show Z ⊆ univ.filter fun c : Fin 7 => 12 <= e.w c from fun c hc => mfr ⟨mem_univ c, by have := hno c hc; omega⟩)
       have := e.hw12_le1; omega
     obtain ⟨c, hcZ, hwc11⟩ := hex11
     have hwc9 : 9 <= e.w c := (m_equivs (e.ha_le2 c) (e.hw_eq c) (e.hw_ge3 c)).2.2.2.2.1.mp (mfp (hZsub hcZ)).2
     have hbon := e.hbon_solo3 v c (mfp hcZ).2.1 hwc9
     have hz := (mfp hcZ).2.2; rw [hS3] at hbon; omega
   simp only [need]; split_ifs <;> omega
 · have hZ3 : Z.card <= 3 := by
     by_contra hgt
     have hZsub : Z ⊆ univ.filter fun c : Fin 7 => 3 <= e.m c := fun c hc => by
       have hrest : 3 <= (Z.erase c).card := by rw [ceom hc]; omega
       have hex11 : ∃ c' ∈ Z.erase c, e.w c' <= 11 := by
         by_contra hno; push Not at hno
         have := clc (show Z.erase c ⊆ univ.filter fun x : Fin 7 => 12 <= e.w x from fun x hx => mfr ⟨mem_univ x, by have := hno x hx; omega⟩)
         have := e.hw12_le1; omega
       obtain ⟨c', hc', hwc'11⟩ := hex11
       have hmc'3 : e.m c' <= 3 := by
         by_contra hgt'; have := (m_equivs (e.ha_le2 c') (e.hw_eq c') (e.hw_ge3 c')).2.2.2.2.2.mp (by change 4 <= e.m c'; omega); omega
       have hne : c ≠ c' := (memp hc').1.symm
       have hp := e.hzero_pair v c c' hne (mfp hc).2.1 (mfp (mme hc')).2.1 (mfp hc).2.2 (mfp (mme hc')).2.2
       exact mfr ⟨mem_univ c, by nlinarith⟩
     have := clc hZsub; have := hm3.1; omega
   simp only [need]; split_ifs <;> omega
end P3Env
end E19H2H1P3
namespace E19H2H1P3Close
open E19H2H1P3
lemma av_ge_full_bonus (e : P3Env) (v : Fin 13) (c : Fin 7) (hvS : v ∉ e.S c) :
   let n3 := (univ.filter fun cL : Fin 7 => v ∈ e.S cL /\ e.w cL = 3).card
   let n4 := (univ.filter fun cL : Fin 7 => v ∈ e.S cL /\ e.w cL = 4).card
   let bf3 := max 1 (min 2 ((if 8 <= e.w c then e.a c else 0) + (if 7 <= e.w c then e.b c else 0)))
   let bf4 := max 1 (min 3 (max ((if 9 <= e.w c then e.a c else 0) + (if 8 <= e.w c then e.b c else 0))
     (if e.a c = 2 then 1 else 0)))
   let p4b := if e.a c = 2 then e.d4 v - n4 else 0
   e.d2 v + n3 * bf3 + n4 * bf4 + p4b <= e.avail v c + e.w c := by
 intro n3 n4 bf3 bf4 p4b
 have hsolo1 : e.d2 v + n3 + n4 <= e.avail v c + e.w c := by
   let LgV := univ.filter fun cL : Fin 7 => v ∈ e.S cL /\ e.w cL <= 4
   have hLgV_card : LgV.card = n3 + n4 := by
     have hu : LgV = (univ.filter fun cL : Fin 7 => v ∈ e.S cL /\ e.w cL = 3) ∪
         (univ.filter fun cL : Fin 7 => v ∈ e.S cL /\ e.w cL = 4) := by
       ext x; simp only [LgV, mem_union, mem_filter, mem_univ, true_and]
       have := e.hw_ge3 x; constructor
       · intro h; rcases h with ⟨h1, h2⟩; by_cases h3 : e.w x = 3
         · exact Or.inl ⟨h1, h3⟩
         · exact Or.inr ⟨h1, by omega⟩
       · intro h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
     have hd : Disjoint (univ.filter fun cL : Fin 7 => v ∈ e.S cL /\ e.w cL = 3)
         (univ.filter fun cL : Fin 7 => v ∈ e.S cL /\ e.w cL = 4) :=
       dlp fun x h1 h2 => by have := (mfp h1).2.2; have := (mfp h2).2.2; omega
     rw [hu, cuod hd]
   let N2v := (e.L.filter fun x => x.card = 2 /\ v ∈ x).biUnion fun x => x.erase v
   have hhit : ∀ cL ∈ LgV, ∃ x ∈ e.S c, x ∉ N2v /\ x ∈ e.S cL := fun cL hcL => by
     have hvSL := (mfp hcL).2.1; have hwL := (mfp hcL).2.2
     have hne : cL ≠ c := fun h => hvS (h ▸ hvSL)
     obtain ⟨B₀, hB₀⟩ := ce1p (e.hlight_one cL hwL)
     have hScL : e.S cL = B₀.1 := by rw [e.hS_def cL, hB₀, singleton_biUnion]
     have hB0c : e.c3 B₀ = cL := (mfp (show B₀ ∈ e.L3.attach.filter fun A => e.c3 A = cL by rw [hB₀]; exact mss B₀)).2
     obtain ⟨x, hx⟩ := e.hsolo_inter cL c B₀ hB0c hwL hne
     have hxB0 := (minp hx).1; have hxSc := (minp hx).2
     have hxv : x ≠ v := fun h => hvS (h ▸ hxSc)
     have hxN2 : x ∉ N2v := fun hxN => by
       obtain ⟨hL2, h2, _⟩ := edge_of_N2 e.L e.hlin hxN
       have hB0L := (mfp (show B₀.1 ∈ e.L.filter fun b => 3 <= b.card by rw [← e.hL3_def]; exact B₀.2)).1
       have hB03 := (mfp (show B₀.1 ∈ e.L.filter fun b => 3 <= b.card by rw [← e.hL3_def]; exact B₀.2)).2
       have hneB : ({v, x} : (Finset (Fin 13))) ≠ B₀.1 := fun h => by rw [← h, cpair hxv.symm] at hB03; omega
       have hsub : ({v, x} : (Finset (Fin 13))) ⊆ ({v, x} : (Finset (Fin 13))) ∩ B₀.1 := fun u hu => by
         refine minr ⟨hu, ?_⟩
         rcases mimp hu with rfl | hu'
         · exact hScL ▸ hvSL
         · rw [msmp hu']; exact hxB0
       have := (by rw [cpair hxv.symm] : 2 = ({v, x} : (Finset (Fin 13))).card).trans_le (clc hsub)
       have := e.hlin {v, x} hL2 B₀.1 hB0L hneB; omega
     exact ⟨x, hxSc, hxN2, hScL ▸ hxB0⟩
   let g : ↑LgV -> Fin 13 := fun cL => (hhit cL.1 cL.2).choose
   have hg_inj : Function.Injective g := fun c1 c2 hEq => by
     by_contra hne
     have hne1 : c1.1 ≠ c2.1 := fun h => hne (Subtype.ext h)
     obtain ⟨B1, hB1⟩ := ce1p (e.hlight_one c1.1 (mfp c1.2).2.2)
     obtain ⟨B2, hB2⟩ := ce1p (e.hlight_one c2.1 (mfp c2.2).2.2)
     have hS1 : e.S c1.1 = B1.1 := by rw [e.hS_def c1.1, hB1, singleton_biUnion]
     have hS2 : e.S c2.1 = B2.1 := by rw [e.hS_def c2.1, hB2, singleton_biUnion]
     have hB1c : e.c3 B1 = c1.1 := (mfp (show B1 ∈ e.L3.attach.filter fun A => e.c3 A = c1.1 by rw [hB1]; exact mss B1)).2
     have hB2c : e.c3 B2 = c2.1 := (mfp (show B2 ∈ e.L3.attach.filter fun A => e.c3 A = c2.1 by rw [hB2]; exact mss B2)).2
     have hB12 : B1.1 ≠ B2.1 := fun h => hne1 (hB1c.symm.trans ((congrArg e.c3 (Subtype.ext h)).trans hB2c))
     have hgv : g c1 ≠ v := fun h => hvS (h ▸ (hhit c1.1 c1.2).choose_spec.1)
     have hsub : ({v, g c1} : (Finset (Fin 13))) ⊆ B1.1 ∩ B2.1 := fun u hu => by
       rcases mimp hu with rfl | hu'
       · exact minr ⟨hS1 ▸ (mfp c1.2).2.1, hS2 ▸ (mfp c2.2).2.1⟩
       · rw [msmp hu']
         exact minr ⟨hS1 ▸ (hhit c1.1 c1.2).choose_spec.2.2, hS2 ▸ (hEq ▸ (hhit c2.1 c2.2).choose_spec.2.2)⟩
     have hB1L := (mfp (show B1.1 ∈ e.L.filter fun b => 3 <= b.card by rw [← e.hL3_def]; exact B1.2)).1
     have hB2L := (mfp (show B2.1 ∈ e.L.filter fun b => 3 <= b.card by rw [← e.hL3_def]; exact B2.2)).1
     have := (by rw [cpair hgv.symm] : 2 = ({v, g c1} : (Finset (Fin 13))).card).trans_le (clc hsub)
     have := e.hlin B1.1 hB1L B2.1 hB2L hB12; omega
   have hsub_sdiff : univ.image g ⊆ e.S c \ N2v := fun x hx => by
     obtain ⟨cL, _, rfl⟩ := mem_image.mp hx
     exact msdr ⟨(hhit cL.1 cL.2).choose_spec.1, (hhit cL.1 cL.2).choose_spec.2.1⟩
   have hle_sd : LgV.card <= (e.S c \ N2v).card := by
     have h1 := clc hsub_sdiff
     rw [card_image_of_injective _ hg_inj, cuniv, Fintype.card_coe] at h1; exact h1
   have hsp1 := csdi (e.S c) N2v
   have hsp2 := csdi N2v (e.S c)
   rw [inter_comm] at hsp1
   have hN2 := card_N2_eq_d2 e.L e.hlin v
   have hav := card_N2_sdiff_eq_avail e.L e.hlin v (e.S c) hvS
   have hwc := e.hw_def c
   change N2v.card = e.d2 v at hN2
   change (N2v \ e.S c).card = e.avail v c at hav
   omega
 have hw2' : ∀ (c₁ c₂ : Fin 7) (A : ↑e.L3), e.c3 A = c₁ -> (e.S c₂).card + A.1.card < (e.S c₁).card -> (A.1 ∩ e.S c₂).Nonempty :=
   fun c₁ c₂ A hc hlt => e.hw2_inter c₁ c₂ A hc (by rw [e.hw_def c₁, e.hw_def c₂]; exact hlt)
 have hlo' : ∀ x, (e.S x).card <= 4 -> (e.L3.attach.filter fun A => e.c3 A = x).card = 1 :=
   fun x hle => e.hlight_one x (by rw [e.hw_def x]; exact hle)
 have hbon := avail_ge_exact_bonus e.L e.L3 e.hL3_def e.hlin e.hno3 e.c3 e.hc3 e.S e.hS_def e.a e.b e.ha_def e.hb_def hw2' hlo' v c hvS
 dsimp only at hbon
 rw [← e.hw_def c] at hbon
 have hn3_le : n3 <= (e.L3.attach.filter fun A => v ∈ A.1 /\ A.1.card = 3 /\ (e.S (e.c3 A)).card = 3).card := by
   have hsub : (univ.filter fun cL : Fin 7 => v ∈ e.S cL /\ e.w cL = 3) ⊆
       (e.L3.attach.filter fun A => v ∈ A.1 /\ A.1.card = 3 /\ (e.S (e.c3 A)).card = 3).image e.c3 := by
     intro cL hcL; obtain ⟨_, hvSL, hw3⟩ := mfp hcL
     obtain ⟨B₀, hB₀⟩ := ce1p (e.hlight_one cL (by omega))
     have hScL : e.S cL = B₀.1 := by rw [e.hS_def cL, hB₀, singleton_biUnion]
     have hB0c : e.c3 B₀ = cL := (mfp (show B₀ ∈ e.L3.attach.filter fun A => e.c3 A = cL by rw [hB₀]; exact mss B₀)).2
     have hSeq : (e.S cL).card = 3 := by rw [← e.hw_def cL]; exact hw3
     exact mem_image.mpr ⟨B₀, mfr ⟨mem_attach _ B₀, hScL ▸ hvSL, hScL ▸ hSeq, hB0c ▸ hSeq⟩, hB0c⟩
   exact (clc hsub).trans card_image_le
 have hn4_eq : n4 = (e.L3.attach.filter fun A => v ∈ A.1 /\ A.1.card = 4 /\ (e.S (e.c3 A)).card = 4).card := by
   refine Finset.card_bij (fun cL hcL => (ce1p (e.hlight_one cL (by have := (mfp hcL).2.2; omega))).choose) ?_ ?_ ?_
   · intro cL hcL
     have hspec := (ce1p (e.hlight_one cL (by have := (mfp hcL).2.2; omega))).choose_spec
     set B₀ := (ce1p (e.hlight_one cL (by have := (mfp hcL).2.2; omega))).choose
     have hScL : e.S cL = B₀.1 := by rw [e.hS_def cL, hspec, singleton_biUnion]
     have hB0c : e.c3 B₀ = cL := (mfp (show B₀ ∈ e.L3.attach.filter fun A => e.c3 A = cL by rw [hspec]; exact mss B₀)).2
     have hSeq : (e.S cL).card = 4 := by rw [← e.hw_def cL]; exact (mfp hcL).2.2
     exact mfr ⟨mem_attach _ B₀, hScL ▸ (mfp hcL).2.1, hScL ▸ hSeq, hB0c ▸ hSeq⟩
   · intro c1 h1 c2 h2 hEq
     have hs1 := (ce1p (e.hlight_one c1 (by have := (mfp h1).2.2; omega))).choose_spec
     have hs2 := (ce1p (e.hlight_one c2 (by have := (mfp h2).2.2; omega))).choose_spec
     have hc1 : e.c3 _ = c1 := (mfp (show _ ∈ e.L3.attach.filter fun A => e.c3 A = c1 by rw [hs1]; exact mss _)).2
     have hc2 : e.c3 _ = c2 := (mfp (show _ ∈ e.L3.attach.filter fun A => e.c3 A = c2 by rw [hs2]; exact mss _)).2
     exact hc1.symm.trans ((congrArg e.c3 hEq).trans hc2)
   · intro A hA
     have hwA4 : e.w (e.c3 A) = 4 := by rw [e.hw_def]; exact (mfp hA).2.2.2
     have hvSA : v ∈ e.S (e.c3 A) := by rw [e.hS_def]; exact mbur ⟨A, mfr ⟨mem_attach _ A, rfl⟩, (mfp hA).2.1⟩
     refine ⟨e.c3 A, mfr ⟨mem_univ _, hvSA, hwA4⟩, ?_⟩
     have hspec := (ce1p (e.hlight_one (e.c3 A) (by omega))).choose_spec
     exact (msmp (hspec ▸ mfr ⟨mem_attach _ A, rfl⟩)).symm
 have hd4_ge5_eq : e.d4 v - n4 <= (e.L3.attach.filter fun A => v ∈ A.1 /\ A.1.card = 4 /\ 5 <= (e.S (e.c3 A)).card).card := by
   have hd4_att : e.d4 v = (e.L3.attach.filter fun A => v ∈ A.1 /\ A.1.card = 4).card := by
     refine Finset.card_bij (fun b hb => ⟨b, e.hL3_def ▸ mfr ⟨(mfp hb).1, by have := (mfp hb).2.1; omega⟩⟩)
       (fun b hb => mfr ⟨mem_attach _ _, (mfp hb).2.2, (mfp hb).2.1⟩)
       (fun _ _ _ _ h => congrArg Subtype.val h)
       (fun A hA => ⟨A.1, mfr ⟨(mfp (show A.1 ∈ e.L.filter fun b => 3 <= b.card by rw [← e.hL3_def]; exact A.2)).1, (mfp hA).2.2, (mfp hA).2.1⟩, rfl⟩)
   have hpart : (e.L3.attach.filter fun A => v ∈ A.1 /\ A.1.card = 4) ⊆
       (e.L3.attach.filter fun A => v ∈ A.1 /\ A.1.card = 4 /\ (e.S (e.c3 A)).card = 4) ∪
       (e.L3.attach.filter fun A => v ∈ A.1 /\ A.1.card = 4 /\ 5 <= (e.S (e.c3 A)).card) := fun A hA => by
     have hA4 := (mfp hA).2.2
     have hge4 : 4 <= (e.S (e.c3 A)).card := by
       have hsub : A.1 ⊆ e.S (e.c3 A) := fun x hx => by rw [e.hS_def]; exact mbur ⟨A, mfr ⟨mem_attach _ A, rfl⟩, hx⟩
       have := clc hsub; omega
     by_cases h4 : (e.S (e.c3 A)).card = 4
     · exact mul_ _ (mfr ⟨mem_attach _ A, (mfp hA).2.1, hA4, h4⟩)
     · exact mur_ _ (mfr ⟨mem_attach _ A, (mfp hA).2.1, hA4, by omega⟩)
   have := (clc hpart).trans (cul _ _)
   rw [← hd4_att, ← hn4_eq] at this; omega
 have hw_eq := e.hw_eq c; have ha2 := e.ha_le2 c; have hw3 := e.hw_ge3 c
 change e.d2 v + _ * _ + _ * _ + _ <= e.avail v c + e.w c at hbon
 by_cases h8 : 8 <= e.w c
 ·
   have hbf3_eq : min 2 ((if 8 <= e.w c then e.a c else 0) + (if 7 <= e.w c then e.b c else 0)) = bf3 := by
     dsimp only [bf3]; rw [if_pos h8, if_pos (by omega)]; omega
   have hbf4_eq : min 3 (max ((if 9 <= e.w c then e.a c else 0) + (if 8 <= e.w c then e.b c else 0)) (if e.a c = 2 then 1 else 0)) = bf4 := by
     dsimp only [bf4]; by_cases h9 : 9 <= e.w c
     · rw [if_pos h9, if_pos h8]; omega
     · rw [if_neg h9, if_pos h8]; have : e.a c = 2 /\ e.b c = 0 := by omega
       rw [if_pos this.1]; omega
   rw [hbf3_eq, hbf4_eq] at hbon
   have hm3 := Nat.mul_le_mul_right bf3 hn3_le
   rw [← hn4_eq] at hbon
   have hp4 : p4b <= if e.a c = 2 then (e.L3.attach.filter fun A => v ∈ A.1 /\ A.1.card = 4 /\ 5 <= (e.S (e.c3 A)).card).card else 0 := by
     dsimp only [p4b]; split_ifs; exact hd4_ge5_eq; exact le_rfl
   omega
 ·
   have ha1 : e.a c <= 1 := by omega
   have hbf3_1 : bf3 = 1 := by dsimp only [bf3]; rw [if_neg h8]; by_cases h7 : 7 <= e.w c <;> simp [h7] <;> try omega
   have hbf4_1 : bf4 = 1 := by dsimp only [bf4]; rw [if_neg (by omega), if_neg h8, if_neg (by omega)]; rfl
   have hp4_0 : p4b = 0 := by dsimp only [p4b]; rw [if_neg (by omega)]
   rw [hbf3_1, hbf4_1, hp4_0]; omega
lemma close_from_precover_k7_T2_gen (e : P3Env)
   (hMcore : ∃ M ⊆ e.L, (∀ a ∈ e.L.filter fun b => 3 <= b.card, a ∈ M) /\
     (∀ a ∈ M, 13 <= ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) /\
     ¬ ∃ (k : ℕ) (c3 : ↑(e.L.filter fun b => 3 <= b.card) -> Fin k) (N : Fin k -> Finset (Finset (Fin 13))),
       (∀ A B, A ≠ B -> (A.1 ∩ B.1).Nonempty -> c3 A ≠ c3 B) /\
       (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
       (∀ A e, e ∈ N (c3 A) -> Disjoint A.1 e) /\
       (∀ v, k + ((M.filter fun e => e.card = 2 /\ v ∈ e) \ univ.biUnion N).card <= 13) /\
       ∀ B, B ⊆ univ.filter (fun v =>
           k + ((M.filter fun e => e.card = 2 /\ v ∈ e) \ univ.biUnion N).card = 13) ->
         B.Nonempty ->
         ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter
           fun e => x ∈ e /\ e ⊆ B).card <= 1)
   (N0 : Fin 7 -> Finset (Finset (Fin 13)))
   (hN0_sub : ∀ c, N0 c ⊆ e.L.filter fun x => x.card = 2)
   (hN0_match : ∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ -> Disjoint e₁ e₂)
   (hN0_disjS : ∀ c, ∀ x ∈ N0 c, Disjoint x (e.S c))
   (hN0_pdisj : ∀ j1 j2, j1 ≠ j2 -> Disjoint (N0 j1) (N0 j2))
   {y0 y2 : Fin 13} (h02 : y0 ≠ y2) (hy0P : y0 ∈ e.P) (hy2P : y2 ∈ e.P)
   (hcond : e.d2 y0 = 7 \/ e.d2 y2 = 7 \/ (univ.filter fun u : Fin 13 => u ∉ e.P /\ e.d4 u = 0).card <= 1)
   (hP_targ : ∀ v ∈ e.P, ((e.L.filter fun x => x.card = 2 /\ v ∈ x) \ univ.biUnion N0).card <= 6)
   (hP_strict : ∀ v ∈ e.P, v ∉ ({y0, y2} : (Finset (Fin 13))) ->
     ((e.L.filter fun x => x.card = 2 /\ v ∈ x) \ univ.biUnion N0).card <= 5) :
   False := by
 let L3 := e.L.filter fun b => 3 <= b.card
 let L2 := e.L.filter fun x => x.card = 2
 let c3' : ↑L3 -> Fin 7 := fun A => e.c3 ⟨A.1, by rw [e.hL3_def]; exact A.2⟩
 have hc3' : ∀ A B : ↑L3, A ≠ B -> (A.1 ∩ B.1).Nonempty -> c3' A ≠ c3' B := fun A B hne hi =>
   e.hc3 ⟨A.1, by rw [e.hL3_def]; exact A.2⟩ ⟨B.1, by rw [e.hL3_def]; exact B.2⟩
     (fun h => hne (Subtype.ext (Subtype.mk.inj h))) hi
 have hN0_disjB : ∀ A : ↑L3, ∀ x ∈ N0 (c3' A), Disjoint A.1 x := fun A x hx => by
   refine (hN0_disjS (c3' A) x hx).symm.mono_left fun u hu => ?_
   rw [e.hS_def]; exact mbur ⟨⟨A.1, by rw [e.hL3_def]; exact A.2⟩, mfr ⟨mem_attach _ _, rfl⟩, hu⟩
 let rem := fun (F : Fin 7 -> Finset (Finset (Fin 13))) (v : Fin 13) =>
   ((e.L.filter fun x => x.card = 2 /\ v ∈ x) \ univ.biUnion F).card
 let key := fun (F : Fin 7 -> Finset (Finset (Fin 13))) => 78 - (univ.biUnion F).card
 let Valid := fun (F : Fin 7 -> Finset (Finset (Fin 13))) =>
   (∀ c, F c ⊆ L2) /\
   (∀ c, ∀ e₁ ∈ F c, ∀ e₂ ∈ F c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
   (∀ A : ↑L3, ∀ x ∈ F (c3' A), Disjoint A.1 x) /\
   (∀ j1 j2, j1 ≠ j2 -> Disjoint (F j1) (F j2)) /\
   (∀ v ∈ e.P, rem F v <= rem N0 v)
 have hV0 : Valid N0 := ⟨hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, fun _ _ => le_rfl⟩
 let Q : ℕ -> Prop := fun m => ∃ N, Valid N /\ key N = m
 have hQex : ∃ m, Q m := ⟨key N0, N0, hV0, rfl⟩
 obtain ⟨N, hVN, hNkey⟩ := Nat.find_spec hQex
 have hNmin : ∀ N', Valid N' -> key N <= key N' := fun N' hV' => by
   rw [hNkey]; exact Nat.find_min' hQex ⟨N', hV', rfl⟩
 obtain ⟨hN_sub, hN_match, hN_disjB, hN_pdisj, hN_P⟩ := hVN
 have hrem_le : ∀ v : Fin 13, rem N v <= 6 := fun v => by
   by_cases hvP : v ∈ e.P
   · exact (hN_P v hvP).trans (hP_targ v hvP)
   · have hle6 : e.d2 v <= 6 := by by_contra hgt; exact hvP (mfr ⟨mem_univ v, by omega⟩)
     exact (clc sdiff_subset).trans hle6
 have hL2_card : L2.card <= 78 := by
   have h78 := count_4_3_eq_78 e.L e.hsize e.hlin e.hcov e.hb4
   have hsub : L2.card <= e.L.card := clc (fsub _ _)
   omega
 let freeC : Fin 13 -> Finset (Fin 7) := fun v =>
   univ.filter fun c : Fin 7 => v ∉ e.S c /\ ∀ x ∈ N c, v ∉ x
 have hfree_card : ∀ v : Fin 13,
     (freeC v).card + e.d4 v + e.d3 v + ((e.L.filter fun x => x.card = 2 /\ v ∈ x) ∩ univ.biUnion N).card = 7 := fun v => by
   let inSv := univ.filter fun c : Fin 7 => v ∈ e.S c
   let Cm := univ.filter fun c : Fin 7 => ∃ x ∈ N c, v ∈ x
   have hdj_bm : Disjoint inSv Cm := dlp fun c h1 h2 => by
     have hvS := (mfp h1).2; rw [e.hS_def c] at hvS
     obtain ⟨A, hA, hvA⟩ := mbup hvS
     obtain ⟨x, hxN, hvx⟩ := (mfp h2).2
     have hA' : A.1 ∈ L3 := by dsimp only [L3]; rw [← e.hL3_def]; exact A.2
     have hcA : c3' ⟨A.1, hA'⟩ = c := (mfp hA).2
     exact dl_p (hN_disjB ⟨A.1, hA'⟩ x (hcA.symm ▸ hxN)) hvA hvx
   have hpart : (freeC v).card + inSv.card + Cm.card = 7 := by
     have hu : freeC v ∪ (inSv ∪ Cm) = univ := by
       ext c; simp only [freeC, inSv, Cm, mem_union, mem_filter, mem_univ, true_and]
       by_cases hS : v ∈ e.S c; exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inl hS)⟩
       by_cases hM : ∃ x ∈ N c, v ∈ x; exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inr hM)⟩
       push Not at hM; exact ⟨fun _ => trivial, fun _ => Or.inl ⟨hS, hM⟩⟩
     have hd1 : Disjoint (freeC v) (inSv ∪ Cm) := dlp fun c h1 h2 => by
       obtain ⟨hnS, hnM⟩ := (mfp h1).2
       rcases mump h2 with hS | hM
       · exact hnS (mfp hS).2
       · obtain ⟨x, hxN, hvx⟩ := (mfp hM).2; exact hnM x hxN hvx
     have hc := congrArg Finset.card hu
     rw [cuod hd1, cuod hdj_bm, cuniv, cfin] at hc; omega
   have hCm_eq : Cm.card = ((e.L.filter fun x => x.card = 2 /\ v ∈ x) ∩ univ.biUnion N).card := by
     refine card_bij (fun c hc => if h : c ∈ Cm then (mfp h).2.choose else ∅) ?_ ?_ ?_
     · intro c hc; simp only [dif_pos hc]
       have hspec := (mfp hc).2.choose_spec
       have he2 := mfp (hN_sub c hspec.1)
       exact minr ⟨mfr ⟨he2.1, he2.2, hspec.2⟩, mbur ⟨c, mem_univ c, hspec.1⟩⟩
     · intro j1 h1 j2 h2 heq; simp only [dif_pos h1, dif_pos h2] at heq
       by_contra hne
       exact dl_p (hN_pdisj j1 j2 hne) (mfp h1).2.choose_spec.1 (heq ▸ (mfp h2).2.choose_spec.1)
     · intro x hx; obtain ⟨he2v, heU⟩ := minp hx
       obtain ⟨c, _, heN⟩ := mbup heU
       have hcCm : c ∈ Cm := mfr ⟨mem_univ c, x, heN, (mfp he2v).2.2⟩
       refine ⟨c, hcCm, ?_⟩; simp only [dif_pos hcCm]
       by_contra hne
       exact dl_p (hN_match c _ (mfp hcCm).2.choose_spec.1 x heN hne)
         (mfp hcCm).2.choose_spec.2 (mfp he2v).2.2
   have hinS := e.hinS_eq v
   change inSv.card = e.d4 v + e.d3 v at hinS; omega
 have hedge_disj : ∀ u w : Fin 13, u ≠ w -> ({u, w} : (Finset (Fin 13))) ∈ L2 \ univ.biUnion N ->
     Disjoint (freeC u) (freeC w) := fun u w huw he => by
   rw [disjoint_left]; intro c0 hc0u hc0w
   obtain ⟨he2, henu⟩ := msdp he
   obtain ⟨hnuS, hnuN⟩ := (mfp hc0u).2
   obtain ⟨hnwS, hnwN⟩ := (mfp hc0w).2
   let N' : Fin 7 -> Finset (Finset (Fin 13)) := fun c => if c = c0 then insert {u, w} (N c0) else N c
   have hbiU' : univ.biUnion N' = insert {u, w} (univ.biUnion N) := by
     ext f; simp only [mem_biUnion, mem_univ, true_and, mem_insert]
     constructor
     · rintro ⟨c, hc⟩; by_cases hcc0 : c = c0
       · subst hcc0; have hc' : f ∈ insert ({u, w} : (Finset (Fin 13))) (N c) := by simpa only [N', if_pos rfl] using hc
         rcases mimp hc' with rfl | hf; exact Or.inl rfl; exact Or.inr ⟨c, hf⟩
       · exact Or.inr ⟨c, by simpa only [N', if_neg hcc0] using hc⟩
     · rintro (rfl | ⟨c, hc⟩)
       · exact ⟨c0, by simp only [N', if_pos rfl, mem_insert, true_or]⟩
       · refine ⟨c, ?_⟩; by_cases hcc0 : c = c0
         · subst hcc0; simp only [N', if_pos rfl]; exact mim hc
         · simp only [N', if_neg hcc0]; exact hc
   have hV' : Valid N' := by
     refine ⟨?_, ?_, ?_, ?_, ?_⟩
     · intro c; by_cases hcc0 : c = c0
       · subst hcc0; simp only [N', if_pos rfl]; exact isub he2 (hN_sub c)
       · simp only [N', if_neg hcc0]; exact hN_sub c
     · intro c e₁ he₁ e₂ he₂ hne; by_cases hcc0 : c = c0
       · subst hcc0
         have he₁' : e₁ ∈ insert ({u, w} : (Finset (Fin 13))) (N c) := by simpa only [N', if_pos rfl] using he₁
         have he₂' : e₂ ∈ insert ({u, w} : (Finset (Fin 13))) (N c) := by simpa only [N', if_pos rfl] using he₂
         rcases mimp he₁' with rfl | h1 <;> rcases mimp he₂' with rfl | h2
         · exact absurd rfl hne
         · rw [disjoint_left]; intro z hz1 hz2
           rcases mimp hz1 with rfl | hz1; exact hnuN e₂ h2 hz2
           rw [msmp hz1] at hz2; exact hnwN e₂ h2 hz2
         · rw [disjoint_right]; intro z hz2 hz1
           rcases mimp hz2 with rfl | hz2; exact hnuN e₁ h1 hz1
           rw [msmp hz2] at hz1; exact hnwN e₁ h1 hz1
         · exact hN_match c e₁ h1 e₂ h2 hne
       · exact hN_match c e₁ (by simpa only [N', if_neg hcc0] using he₁)
           e₂ (by simpa only [N', if_neg hcc0] using he₂) hne
     · intro A f hf; by_cases hcc0 : c3' A = c0
       · have hf' : f ∈ insert ({u, w} : (Finset (Fin 13))) (N c0) := by simpa only [N', hcc0, if_pos rfl] using hf
         rcases mimp hf' with rfl | hf1
         · rw [disjoint_right]; intro z hz hza
           have hzS : z ∈ e.S c0 := by
             rw [e.hS_def c0]; exact mbur ⟨⟨A.1, by rw [e.hL3_def]; exact A.2⟩, mfr ⟨mem_attach _ _, hcc0⟩, hza⟩
           rcases mimp hz with rfl | hz; exact hnuS hzS; rw [msmp hz] at hzS; exact hnwS hzS
         · exact hN_disjB A f (hcc0.symm ▸ hf1)
       · exact hN_disjB A f (by simpa only [N', if_neg hcc0] using hf)
     · intro j1 j2 hne; by_cases h1 : j1 = c0 <;> by_cases h2 : j2 = c0
       · exact absurd (h1.trans h2.symm) hne
       · subst h1; simp only [N', if_pos rfl, if_neg h2, disjoint_insert_left]
         exact ⟨fun hmem => henu (mbur ⟨j2, mem_univ _, hmem⟩), hN_pdisj j1 j2 hne⟩
       · subst h2; simp only [N', if_neg h1, if_pos rfl, disjoint_insert_right]
         exact ⟨fun hmem => henu (mbur ⟨j1, mem_univ _, hmem⟩), hN_pdisj j1 j2 hne⟩
       · simp only [N', if_neg h1, if_neg h2]; exact hN_pdisj j1 j2 hne
     · intro v hvP
       exact (clc (sdiff_subset_sdiff Subset.rfl (by rw [hbiU']; exact subset_insert _ _))).trans (hN_P v hvP)
   have hcard' : (univ.biUnion N').card = (univ.biUnion N).card + 1 := by rw [hbiU', cinm henu]
   have hmin' := hNmin N' hV'
   have hbiU_lt : (univ.biUnion N).card < 78 := by
     have hsub : insert ({u, w} : (Finset (Fin 13))) (univ.biUnion N) ⊆ L2 :=
       isub he2 (fun f hf => by obtain ⟨c, _, hc⟩ := mbup hf; exact hN_sub c hc)
     have := clc hsub; rw [cinm henu] at this; omega
   dsimp only [key] at hmin'; omega
 obtain ⟨M, hML, _, _, hno⟩ := hMcore
 refine hno ⟨7, c3', N, hc3', hN_match, hN_disjB, ?_, ?_⟩
 · intro v
   have hsubM : (M.filter fun x => x.card = 2 /\ v ∈ x) \ univ.biUnion N ⊆
       (e.L.filter fun x => x.card = 2 /\ v ∈ x) \ univ.biUnion N :=
     sdiff_subset_sdiff (fun x hx => mfr ⟨hML (mfp hx).1, (mfp hx).2⟩) Subset.rfl
   have hleM := clc hsubM; have hrv := hrem_le v; dsimp only [rem] at hrv; omega
 · intro B hBsub hBne
   have hBrem : ∀ v ∈ B, rem N v = 6 := fun v hv => by
     have hv' := (mfp (hBsub hv)).2
     have hsubM : (M.filter fun x => x.card = 2 /\ v ∈ x) \ univ.biUnion N ⊆
         (e.L.filter fun x => x.card = 2 /\ v ∈ x) \ univ.biUnion N :=
       sdiff_subset_sdiff (fun x hx => mfr ⟨hML (mfp hx).1, (mfp hx).2⟩) Subset.rfl
     have hleM := clc hsubM; have hrv := hrem_le v; dsimp only [rem] at hrv ⊢; omega
   have hM_le_L : ∀ x : Fin 13,
       (((M.filter fun f => f.card = 2) \ univ.biUnion N).filter fun f => x ∈ f /\ f ⊆ B).card <=
       ((L2 \ univ.biUnion N).filter fun f => x ∈ f /\ f ⊆ B).card := fun x =>
     clc fun f hf => by
       obtain ⟨hes, hx, heB⟩ := mfp hf; obtain ⟨heM, heU⟩ := msdp hes
       exact mfr ⟨msdr ⟨mfr ⟨hML (mfp heM).1, (mfp heM).2⟩, heU⟩, hx, heB⟩
   have hout_props : ∀ u ∈ B, u ∉ ({y0, y2} : (Finset (Fin 13))) ->
       u ∉ e.P /\ e.d2 u = 6 /\
       ((e.d4 u = 0 /\ e.d3 u = 3 /\ (freeC u).card = 4) \/
        (e.d4 u = 2 /\ e.d3 u = 0 /\ (freeC u).card = 5)) := fun u huB huT => by
     have huP : u ∉ e.P := fun hu => by
       have h1 := (hN_P u hu).trans (hP_strict u hu huT)
       have h2 := hBrem u huB; dsimp only [rem] at h1 h2; omega
     have hd2_le6 : e.d2 u <= 6 := by by_contra hgt; exact huP (mfr ⟨mem_univ u, by omega⟩)
     have hru := hBrem u huB
     have hsp := csdi (e.L.filter fun x => x.card = 2 /\ u ∈ x) (univ.biUnion N)
     have hd2_eq6 : e.d2 u = 6 := by dsimp only [rem] at hru; dsimp only [P3Env.d2] at hd2_le6 ⊢; omega
     have hmat0 : ((e.L.filter fun x => x.card = 2 /\ u ∈ x) ∩ univ.biUnion N).card = 0 := by
       dsimp only [rem] at hru; have hdu := hd2_eq6; dsimp only [P3Env.d2] at hdu; omega
     have hfc := hfree_card u
     have hd12 := deg_eq_12_gen e.L e.hsize e.hlin e.hcov e.hb4 u
     change e.d2 u + 3 * e.d4 u + 2 * e.d3 u = 12 at hd12
     refine ⟨huP, hd2_eq6, ?_⟩
     by_cases h0 : e.d4 u = 0
     · exact Or.inl ⟨h0, by omega, by omega⟩
     · exact Or.inr ⟨by omega, by omega, by omega⟩
   let Uout := B \ {y0, y2}
   by_cases hUemp : Uout = ∅
   · obtain ⟨x, hxB⟩ := hBne
     refine ⟨x, hxB, (hM_le_L x).trans ?_⟩
     have hBsub2 : B ⊆ {y0, y2} := sdiff_eq_empty_iff_subset.mp hUemp
     have hsub1 : ((L2 \ univ.biUnion N).filter fun f => x ∈ f /\ f ⊆ B) ⊆ {{y0, y2}} := fun f hf => by
       obtain ⟨hes, _, heB⟩ := mfp hf
       have hec : f.card = 2 := (mfp (msdp hes).1).2
       exact mem_singleton.mpr (eoscl (heB.trans hBsub2) (by rw [cpair h02, hec]))
     exact (clc hsub1).trans (by rw [csing])
   · have hUne : Uout.Nonempty := nonempty_iff_ne_empty.mpr hUemp
     by_cases hex1 : ∃ u ∈ Uout, ((L2 \ univ.biUnion N).filter fun f => u ∈ f /\ f ⊆ B).card <= 1
     · obtain ⟨u, huU, hdeg⟩ := hex1
       exact ⟨u, (msdp huU).1, (hM_le_L u).trans hdeg⟩
     · push Not at hex1
       have hU_both : ∀ u ∈ Uout, ({u, y0} : (Finset (Fin 13))) ∈ L2 \ univ.biUnion N /\
           ({u, y2} : (Finset (Fin 13))) ∈ L2 \ univ.biUnion N /\ y0 ∈ B /\ y2 ∈ B := fun u huU => by
         have huB := (msdp huU).1; have huT := (msdp huU).2
         have hup := hout_props u huB huT
         let Eu := (L2 \ univ.biUnion N).filter fun f => u ∈ f /\ f ⊆ B
         have hsub2 : Eu ⊆ {{u, y0}, {u, y2}} := fun f hf => by
           obtain ⟨hes, hue, heB⟩ := mfp hf
           have hec : f.card = 2 := (mfp (msdp hes).1).2
           obtain ⟨x, y, hxy, rfl⟩ := ce2p hec
           obtain ⟨w, huw, heeq⟩ : ∃ w, u ≠ w /\ ({x, y} : (Finset (Fin 13))) = {u, w} := by
             rcases mimp hue with rfl | h'; exact ⟨y, hxy, rfl⟩
             rw [msmp h']; exact ⟨x, hxy.symm, pair_comm x y⟩
           have hwB : w ∈ B := heB (heeq ▸ mim (mss _))
           have hwT : w ∈ ({y0, y2} : (Finset (Fin 13))) := by
             by_contra hwNot
             have hwp := hout_props w hwB hwNot
             have hdj := hedge_disj u w huw (heeq ▸ hes)
             have hu4 : 4 <= (freeC u).card := by rcases hup.2.2 with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
             have hw4 : 4 <= (freeC w).card := by rcases hwp.2.2 with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
             have hle7 : (freeC u ∪ freeC w).card <= 7 := (clc (suniv _)).trans (by rw [cuniv, cfin])
             rw [cuod hdj] at hle7; omega
           rw [heeq]; rcases mimp hwT with rfl | h'; exact mis _ _
           rw [msmp h']; exact mim (mss _)
         have hge2 : 2 <= Eu.card := hex1 u huU
         have hne_e : ({u, y0} : (Finset (Fin 13))) ≠ {u, y2} := fun h => by
           have hv0in : y0 ∈ ({u, y2} : (Finset (Fin 13))) := h ▸ mim (mss _)
           rcases mimp hv0in with h1 | h2
           · exact huT (h1 ▸ mis _ _)
           · exact h02 (msmp h2)
         have hEq : Eu = {{u, y0}, {u, y2}} := eoscl hsub2 (by rw [cpair hne_e]; exact hge2)
         have hm0 : ({u, y0} : (Finset (Fin 13))) ∈ Eu := hEq ▸ mis _ _
         have hm2 : ({u, y2} : (Finset (Fin 13))) ∈ Eu := hEq ▸ mim (mss _)
         exact ⟨(mfp hm0).1, (mfp hm2).1,
           (mfp hm0).2.2 (mim (mss _)),
           (mfp hm2).2.2 (mim (mss _))⟩
       obtain ⟨u₀, hu0U⟩ := hUne
       have hu0B := (msdp hu0U).1; have hu0T := (msdp hu0U).2
       have hu0b := hU_both u₀ hu0U
       have hv0B := hu0b.2.2.1; have hv2B := hu0b.2.2.2
       have hfc_y : ∀ y ∈ B, y ∈ e.P ->
           (e.d2 y = 7 -> (freeC y).card = 4) /\
           (e.d2 y <= 9 -> 3 <= (freeC y).card) /\
           1 <= (freeC y).card := fun y hyB hyP => by
         have h1 := hfree_card y
         have h2 := deg_eq_12_gen e.L e.hsize e.hlin e.hcov e.hb4 y
         change e.d2 y + 3 * e.d4 y + 2 * e.d3 y = 12 at h2
         have h3 := hBrem y hyB
         have hsp := csdi (e.L.filter fun x => x.card = 2 /\ y ∈ x) (univ.biUnion N)
         dsimp only [rem] at h3
         change _ + _ = e.d2 y at hsp
         have ht := e.htypes y hyP
         refine ⟨fun h7 => ?_, fun hle9 => ?_, ?_⟩ <;>
           rcases ht with ⟨_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> omega
       have hfc0 := hfc_y y0 hv0B hy0P
       have hfc2 := hfc_y y2 hv2B hy2P
       have hno7 : e.d2 y0 ≠ 7 /\ e.d2 y2 ≠ 7 := by
         have hu4 : 4 <= (freeC u₀).card := by rcases (hout_props u₀ hu0B hu0T).2.2 with ⟨_,_,h⟩ | ⟨_,_,h⟩ <;> omega
         constructor
         · intro h7
           have hdj := hedge_disj u₀ y0 (fun h => hu0T (h ▸ mis _ _)) hu0b.1
           have hle7 : (freeC u₀ ∪ freeC y0).card <= 7 := (clc (suniv _)).trans (by rw [cuniv, cfin])
           rw [cuod hdj, hfc0.1 h7] at hle7; omega
         · intro h7
           have hdj := hedge_disj u₀ y2 (fun h => hu0T (h ▸ mim (mss _))) hu0b.2.1
           have hle7 : (freeC u₀ ∪ freeC y2).card <= 7 := (clc (suniv _)).trans (by rw [cuniv, cfin])
           rw [cuod hdj, hfc2.1 h7] at hle7; omega
       have hout_d40_le1 : (univ.filter fun u : Fin 13 => u ∉ e.P /\ e.d4 u = 0).card <= 1 := by
         rcases hcond with h | h | h
         · exact absurd h hno7.1
         · exact absurd h hno7.2
         · exact h
       have hle9_or : e.d2 y0 <= 9 \/ e.d2 y2 <= 9 := by
         by_contra h; push Not at h
         exact h02 ((e.hs10 y0 hy0P h.1).trans (e.hs10 y2 hy2P h.2).symm)
       have hfc_sum : 4 <= (freeC y0).card + (freeC y2).card := by
         rcases hle9_or with h | h
         · have := hfc0.2.1 h; have := hfc2.2.2; omega
         · have := hfc2.2.1 h; have := hfc0.2.2; omega
       have hU_d40 : ∀ u ∈ Uout, u ∉ e.P /\ e.d4 u = 0 /\ (freeC u).card = 4 := fun u huU => by
         have hup := hout_props u (msdp huU).1 (msdp huU).2
         have hle4 : (freeC u).card <= 4 := by
           rcases hle9_or with h | h
           · have hdj := hedge_disj u y0 (fun h' => (msdp huU).2 (h' ▸ mis _ _)) (hU_both u huU).1
             have hle7 : (freeC u ∪ freeC y0).card <= 7 := (clc (suniv _)).trans (by rw [cuniv, cfin])
             rw [cuod hdj] at hle7; have := hfc0.2.1 h; omega
           · have hdj := hedge_disj u y2 (fun h' => (msdp huU).2 (h' ▸ mim (mss _))) (hU_both u huU).2.1
             have hle7 : (freeC u ∪ freeC y2).card <= 7 := (clc (suniv _)).trans (by rw [cuniv, cfin])
             rw [cuod hdj] at hle7; have := hfc2.2.1 h; omega
         rcases hup.2.2 with ⟨h0, _, h4⟩ | ⟨_, _, h5⟩
         · exact ⟨hup.1, h0, h4⟩
         · omega
       have hUeq : Uout = {u₀} := by
         have hsub : Uout ⊆ univ.filter fun u : Fin 13 => u ∉ e.P /\ e.d4 u = 0 :=
           fun u hu => mfr ⟨mem_univ u, (hU_d40 u hu).1, (hU_d40 u hu).2.1⟩
         have hc1 : Uout.card <= 1 := (clc hsub).trans hout_d40_le1
         exact (eoscl (ssir hu0U) (by rw [csing]; exact hc1)).symm
       have hno02 : ({y0, y2} : (Finset (Fin 13))) ∉ L2 \ univ.biUnion N := fun h02m => by
         have hdj02 := hedge_disj y0 y2 h02 h02m
         have hdj_u0 := hedge_disj u₀ y0 (fun h => hu0T (h ▸ mis _ _)) hu0b.1
         have hdj_u2 := hedge_disj u₀ y2 (fun h => hu0T (h ▸ mim (mss _))) hu0b.2.1
         have hdj_all : Disjoint (freeC u₀) (freeC y0 ∪ freeC y2) := disjoint_union_right.mpr ⟨hdj_u0, hdj_u2⟩
         have hle7 : (freeC u₀ ∪ (freeC y0 ∪ freeC y2)).card <= 7 := (clc (suniv _)).trans (by rw [cuniv, cfin])
         rw [cuod hdj_all, cuod hdj02, (hU_d40 u₀ hu0U).2.2] at hle7; omega
       refine ⟨y2, hv2B, (hM_le_L y2).trans ?_⟩
       have hsub1 : ((L2 \ univ.biUnion N).filter fun f => y2 ∈ f /\ f ⊆ B) ⊆ {{u₀, y2}} := fun f hf => by
         obtain ⟨hes, hv2e, heB⟩ := mfp hf
         have hec : f.card = 2 := (mfp (msdp hes).1).2
         obtain ⟨x, y, hxy, rfl⟩ := ce2p hec
         obtain ⟨w, hwne, heeq⟩ : ∃ w, w ≠ y2 /\ ({x, y} : (Finset (Fin 13))) = {w, y2} := by
           rcases mimp hv2e with rfl | h'; exact ⟨y, hxy.symm, pair_comm _ _⟩
           rw [msmp h']; exact ⟨x, hxy, rfl⟩
         have hwB : w ∈ B := heB (heeq ▸ mis _ _)
         have hweq : w = u₀ := by
           by_cases hwT : w ∈ ({y0, y2} : (Finset (Fin 13)))
           · rcases mimp hwT with rfl | h'
             · exfalso; exact hno02 (heeq ▸ hes)
             · exact absurd (msmp h') hwne
           · exact msmp (hUeq ▸ msdr ⟨hwB, hwT⟩)
         rw [heeq, hweq]; exact mss _
       exact (clc hsub1).trans (by rw [csing])
lemma close_from_precover_T1 (e : P3Env)
   (hMcore : ∃ M ⊆ e.L, (∀ a ∈ e.L.filter fun b => 3 <= b.card, a ∈ M) /\
     (∀ a ∈ M, 13 <= ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) /\
     ¬ ∃ (k : ℕ) (c3 : ↑(e.L.filter fun b => 3 <= b.card) -> Fin k) (N : Fin k -> Finset (Finset (Fin 13))),
       (∀ A B, A ≠ B -> (A.1 ∩ B.1).Nonempty -> c3 A ≠ c3 B) /\
       (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
       (∀ A e, e ∈ N (c3 A) -> Disjoint A.1 e) /\
       (∀ v, k + ((M.filter fun e => e.card = 2 /\ v ∈ e) \ univ.biUnion N).card <= 13) /\
       ∀ B, B ⊆ univ.filter (fun v =>
           k + ((M.filter fun e => e.card = 2 /\ v ∈ e) \ univ.biUnion N).card = 13) ->
         B.Nonempty ->
         ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter
           fun e => x ∈ e /\ e ⊆ B).card <= 1)
   (N0 : Fin 7 -> Finset (Finset (Fin 13)))
   (hN0_sub : ∀ c, N0 c ⊆ e.L.filter fun x => x.card = 2)
   (hN0_match : ∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ -> Disjoint e₁ e₂)
   (hN0_disjS : ∀ c, ∀ x ∈ N0 c, Disjoint x (e.S c))
   (hN0_pdisj : ∀ j1 j2, j1 ≠ j2 -> Disjoint (N0 j1) (N0 j2))
   (hP_targ : ∀ v ∈ e.P, ((e.L.filter fun x => x.card = 2 /\ v ∈ x) \ univ.biUnion N0).card <= 6)
   (hP_strict : ∀ v ∈ e.P, v ≠ e.s ->
     ((e.L.filter fun x => x.card = 2 /\ v ∈ x) \ univ.biUnion N0).card <= 5) :
   False := by
 let L3 := e.L.filter fun b => 3 <= b.card
 let c3' : ↑L3 -> Fin 7 := fun A => e.c3 ⟨A.1, by rw [e.hL3_def]; exact A.2⟩
 have hc3' : ∀ A B : ↑L3, A ≠ B -> (A.1 ∩ B.1).Nonempty -> c3' A ≠ c3' B := fun A B hne hi =>
   e.hc3 ⟨A.1, by rw [e.hL3_def]; exact A.2⟩ ⟨B.1, by rw [e.hL3_def]; exact B.2⟩
     (fun h => hne (Subtype.ext (Subtype.mk.inj h))) hi
 have hN0_disjB : ∀ A : ↑L3, ∀ x ∈ N0 (c3' A), Disjoint A.1 x := fun A x hx => by
   refine (hN0_disjS (c3' A) x hx).symm.mono_left fun u hu => ?_
   rw [e.hS_def]; exact mbur ⟨⟨A.1, by rw [e.hL3_def]; exact A.2⟩, mfr ⟨mem_attach _ _, rfl⟩, hu⟩
 refine extremal_close_of_forest_precover e.L e.hsize e.hlin e.hcov e.hb4 hMcore (by omega) c3' hc3' N0
   hN0_sub hN0_match hN0_disjB hN0_pdisj e.P {e.s} (ssir e.hsP) ∅ (empty_subset _)
   (fun v hv => hP_targ v hv)
   (fun v hv hns => hP_strict v hv (fun h => hns (mem_singleton.mpr h)))
   (fun u hu => by
     have hu6 : e.d2 u <= 6 := by by_contra hgt; exact hu (mfr ⟨mem_univ u, by omega⟩)
     change e.d2 u <= 13 - 7; omega)
   (fun u hu w hw _ => by
     have h1 := deg_eq_12_gen e.L e.hsize e.hlin e.hcov e.hb4 u
     have h2 := deg_eq_12_gen e.L e.hsize e.hlin e.hcov e.hb4 w
     have hu6 : e.d2 u <= 6 := by by_contra hgt; exact hu (mfr ⟨mem_univ u, by omega⟩)
     have hw6 : e.d2 w <= 6 := by by_contra hgt; exact hw (mfr ⟨mem_univ w, by omega⟩)
     change e.d2 u + 3 * e.d4 u + 2 * e.d3 u = 12 at h1
     change e.d2 w + 3 * e.d4 w + 2 * e.d3 w = 12 at h2
     change 7 - 2 < (2 * e.d4 u + e.d3 u) + (2 * e.d4 w + e.d3 w); omega)
   (fun _ _ x1 hx1 x2 hx2 _ _ => by rw [msmp hx1, msmp hx2])
   (fun B hBT hBne => by
     obtain ⟨x, hxB⟩ := hBne
     refine ⟨x, hxB, le_trans (le_of_eq ?_) (Nat.zero_le 1)⟩
     rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro f hf
     have hf2 : f.card = 2 := (mfp (msdp (mfp hf).1).1).2
     have hfsub : f ⊆ {e.s} := (mfp hf).2.2.trans hBT
     have := clc hfsub; rw [csing] at this; omega)
lemma no_11_11 (e : P3Env) (v : Fin 13) (c1 c2 : Fin 7) (hne : c1 ≠ c2)
   (h1 : v ∉ e.S c1) (h2 : v ∉ e.S c2) (hw1 : e.w c1 = 11) (hw2 : e.w c2 = 11) : False := by
 have hm1 : e.m c1 = 3 := by
   have := e.hw_eq c1; have := e.ha_le2 c1; have := e.hw_ge3 c1; dsimp only [P3Env.m]; omega
 have hm2 : e.m c2 = 3 := by
   have := e.hw_eq c2; have := e.ha_le2 c2; have := e.hw_ge3 c2; dsimp only [P3Env.m]; omega
 have hinter : (e.S c1 ∩ e.S c2).card <= 9 := by
   let F1 := (e.L3.attach.filter fun A => e.c3 A = c1)
   let F2 := (e.L3.attach.filter fun A => e.c3 A = c2)
   have hF1 : F1.card = 3 := by
     have h := color_block_count_eq_a_add_b e.L e.L3 e.hL3_def e.hb4 e.c3 c1
     rw [← e.ha_def c1, ← e.hb_def c1] at h; dsimp only [P3Env.m] at hm1
     change F1.card = e.a c1 + e.b c1 at h; omega
   have hF2 : F2.card = 3 := by
     have h := color_block_count_eq_a_add_b e.L e.L3 e.hL3_def e.hb4 e.c3 c2
     rw [← e.ha_def c2, ← e.hb_def c2] at h; dsimp only [P3Env.m] at hm2
     change F2.card = e.a c2 + e.b c2 at h; omega
   have hsub : e.S c1 ∩ e.S c2 ⊆ (F1 ×ˢ F2).biUnion fun p => p.1.1 ∩ p.2.1 := fun x hx => by
     obtain ⟨hx1, hx2⟩ := minp hx
     rw [e.hS_def c1] at hx1; rw [e.hS_def c2] at hx2
     obtain ⟨A1, hA1, hxA1⟩ := mbup hx1
     obtain ⟨A2, hA2, hxA2⟩ := mbup hx2
     exact mbur ⟨(A1, A2), mem_product.mpr ⟨hA1, hA2⟩, minr ⟨hxA1, hxA2⟩⟩
   calc (e.S c1 ∩ e.S c2).card
       <= ((F1 ×ˢ F2).biUnion fun p => p.1.1 ∩ p.2.1).card := clc hsub
     _ <= ∑ p ∈ F1 ×ˢ F2, (p.1.1 ∩ p.2.1).card := card_biUnion_le
     _ <= ∑ _p ∈ F1 ×ˢ F2, 1 := sls fun p hp => by
         obtain ⟨hA1, hA2⟩ := mem_product.mp hp
         have hneA : p.1.1 ≠ p.2.1 := fun hEq => hne ((mfp hA1).2.symm.trans ((congrArg e.c3 (Subtype.ext hEq)).trans (mfp hA2).2))
         exact e.hlin p.1.1 (mfp (show p.1.1 ∈ e.L.filter fun b => 3 <= b.card by rw [← e.hL3_def]; exact p.1.2)).1
           p.2.1 (mfp (show p.2.1 ∈ e.L.filter fun b => 3 <= b.card by rw [← e.hL3_def]; exact p.2.2)).1 hneA
     _ = 9 := by simp [card_product, hF1, hF2]
 have hunion : (e.S c1 ∪ e.S c2).card <= 12 := by
   have hsub : e.S c1 ∪ e.S c2 ⊆ univ.erase v := fun x hx =>
     memr ⟨fun hEq => by subst hEq; rcases mump hx with h | h; exact h1 h; exact h2 h, mem_univ x⟩
   exact (clc hsub).trans (by rw [card_erase_of_mem (mem_univ v), cuniv, cfin])
 have hiu := card_union_add_card_inter (e.S c1) (e.S c2)
 rw [← e.hw_def c1, ← e.hw_def c2] at hiu; omega
def CanLastP3 (e : P3Env) (A : Fin 7 -> (Finset (Fin 13))) (R : Finset (Fin 7)) (c : Fin 7) : Prop :=
 ∃ (r : ℕ) (f : Fin r -> Fin 13), Function.Injective f /\ A c = univ.image f /\
   ∀ i : Fin r, (i.1 + 1) + ((R.erase c).filter fun c' => f i ∈ A c').card <= e.avail (f i) c
lemma peel_core_props (e : P3Env) (T : (Finset (Fin 13))) (hsT : e.s ∈ T)
   (A : Fin 7 -> (Finset (Fin 13))) (cap : Fin 7 -> ℕ)
   (hcap_lg : ∀ k, e.w k <= 4 -> 3 <= cap k)
   (hAsub : ∀ c, A c ⊆ e.P)
   (hAav : ∀ c, ∀ v ∈ A c, 1 <= e.avail v c)
   (hAdeg : ∀ v ∈ e.P, (univ.filter fun c : Fin 7 => v ∈ A c).card =
     (if v ∈ T then e.d2 v - 6 else e.d2 v - 5))
   (hAphi : ∀ v ∈ e.P, ∀ j1 j2 : Fin 7, j1 ≠ j2 -> v ∈ A j1 -> 1 <= e.avail v j2 -> v ∉ A j2 ->
     (A j2).card + 1 <= cap j2 ->
     2 * (A j1).card + 3 * e.avail v j2 <= 2 * ((A j2).card + 1) + 3 * e.avail v j1)
   (R : Finset (Fin 7)) (hstuck : ∀ c ∈ R, ¬ CanLastP3 e A R c) :
   (∀ c ∈ R, 6 <= e.w c) /\
   (∀ c ∈ R, ∀ v ∈ A c, ∀ k : Fin 7, e.w k <= 4 -> v ∉ e.S k ->
     v ∈ A k \/ (2 <= (A c).card /\ e.d2 v - 4 <= e.avail v c)) := by
 have hno_empty : ∀ c ∈ R, (A c).Nonempty := fun c hc => by
   by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
   exact hstuck c hc ⟨0, Fin.elim0, fun i => Fin.elim0 i, by simp [hemp], fun i => Fin.elim0 i⟩
 have hdeg_le : ∀ c ∈ R, ∀ v ∈ A c, ((R.erase c).filter fun c' => v ∈ A c').card <=
     (if v ∈ T then e.d2 v - 7 else e.d2 v - 6) := fun c hc v hv => by
   have hsub : (R.erase c).filter (fun c' => v ∈ A c') ⊆ (univ.filter fun c' => v ∈ A c').erase c :=
     fun x hx => memr ⟨(memp (mfp hx).1).1, mfr ⟨mem_univ x, (mfp hx).2⟩⟩
   have hc1 := clc hsub
   rw [ceom (mfr ⟨mem_univ c, hv⟩), hAdeg v (hAsub c hv)] at hc1
   have h7 : 7 <= e.d2 v := (mfp (hAsub c hv)).2
   split_ifs at hc1 ⊢ <;> omega
 have hno_lg : ∀ c ∈ R, 6 <= e.w c := fun c hc => by
   by_contra hlt
   have hwc4 : e.w c <= 4 := by have := (m_equivs (e.ha_le2 c) (e.hw_eq c) (e.hw_ge3 c)).1; have := e.hw_ge3 c; omega
   have hAc_le3 : (A c).card <= 3 := (clc (hAsub c)).trans e.hP3
   have hsc : ∀ v ∈ A c, (if v ∈ T then 3 else 2) + ((R.erase c).filter fun c' => v ∈ A c').card <= e.avail v c := fun v hv => by
     have hvS : v ∉ e.S c := fun hS => by
       have h0 : e.avail v c = 0 := by
         rw [P3Env.avail, card_eq_zero, eq_empty_iff_forall_notMem]
         intro x hx; exact dl_p (mfp hx).2 (mfp (mfp hx).1).2.2 hS
       have := hAav c v hv; omega
     have hav := avail_L2_ge_sub_card e.L e.hlin v (e.S c) hvS
     change e.d2 v - (e.S c).card <= e.avail v c at hav
     rw [← e.hw_def c] at hav
     have h7 : 7 <= e.d2 v := (mfp (hAsub c hv)).2
     have hd := hdeg_le c hc v hv
     split_ifs at hd ⊢ <;> omega
   have hpeel : CanLastP3 e A R c := by
     obtain ⟨r, f, hfinj, hfimg, hfstair⟩ := E19L1.exists_staircase_enum (A c)
       (fun v => e.avail v c - ((R.erase c).filter fun c' => v ∈ A c').card) (by
         intro k
         by_cases hk1 : k <= 1
         · refine le_trans (le_of_eq ?_) (Nat.zero_le _); rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro v hv
           have := hsc v (mfp hv).1; have := (mfp hv).2; split_ifs at * <;> omega
         · by_cases hk2 : k = 2
           · by_cases hAc3 : (A c).card <= 2
             · exact (clc (fsub _ _)).trans (by omega)
             · have hAeqP : A c = e.P := eoscl (hAsub c) (by have hP3 : e.P.card <= 3 := e.hP3; omega)
               have hsAc : e.s ∈ A c := hAeqP ▸ e.hsP
               have hsub : (A c).filter (fun v => e.avail v c - ((R.erase c).filter fun c' => v ∈ A c').card <= k) ⊆
                   (A c).erase e.s := fun v hv =>
                 memr ⟨fun hEq => by
                   subst hEq; have := hsc e.s (mfp hv).1; rw [if_pos hsT] at this
                   have := (mfp hv).2; omega, (mfp hv).1⟩
               have hc1 := clc hsub; rw [ceom hsAc] at hc1; omega
           · exact (clc (fsub _ _)).trans (by omega))
     refine ⟨r, f, hfinj, hfimg, fun i => ?_⟩
     have hfi : f i ∈ A c := hfimg ▸ mem_image_of_mem f (mem_univ i)
     have h1 := hfstair i; have h2 := hsc (f i) hfi
     split_ifs at h2 <;> omega
   exact hstuck c hc hpeel
 refine ⟨hno_lg, fun c hc v hv k hwk hvSk => ?_⟩
 by_cases hvAk : v ∈ A k
 · exact Or.inl hvAk
 · right
   have hne : c ≠ k := fun h => by subst h; have := hno_lg c hc; omega
   have havk : e.d2 v - 4 <= e.avail v k := by
     have h1 := avail_L2_ge_sub_card e.L e.hlin v (e.S k) hvSk
     change e.d2 v - (e.S k).card <= e.avail v k at h1; rw [← e.hw_def k] at h1; omega
   have h7 : 7 <= e.d2 v := (mfp (hAsub c hv)).2
   have hAk_le2 : (A k).card <= 2 := by
     have hsub : A k ⊆ e.P.erase v := fun x hx => memr ⟨fun h => hvAk (h ▸ hx), hAsub k hx⟩
     have hc1 := clc hsub; rw [ceom (hAsub c hv)] at hc1; have hP3 := e.hP3; change e.P.card <= 3 at hP3; omega
   have hroom : (A k).card + 1 <= cap k := by have := hcap_lg k hwk; omega
   have hphi := hAphi v (hAsub c hv) c k hne hv (by omega) hvAk hroom
   by_cases hAc1 : (A c).card = 1
   · exfalso
     have hpeel : CanLastP3 e A R c := by
       have hAc_eq : A c = {v} := (eoscl (ssir hv) (by rw [csing]; omega)).symm
       refine ⟨1, fun _ => v, fun i j _ => Fin.ext (by omega), by ext x; simp [hAc_eq], fun i => ?_⟩
       have hd := hdeg_le c hc v hv
       have hfi : i.1 = 0 := by omega
       dsimp only; rw [hfi]; split_ifs at hd <;> omega
     exact hstuck c hc hpeel
   · have hge2 : 2 <= (A c).card := by have := cp_r (hno_empty c hc); omega
     exact ⟨hge2, by omega⟩
lemma tight_uses_all_light (e : P3Env) (T : (Finset (Fin 13))) (hsT : e.s ∈ T)
   (A : Fin 7 -> (Finset (Fin 13))) (cap : Fin 7 -> ℕ)
   (hcap_lg : ∀ k, e.w k <= 4 -> 3 <= cap k)
   (hAsub : ∀ c, A c ⊆ e.P)
   (hAav : ∀ c, ∀ v ∈ A c, 1 <= e.avail v c)
   (hAdeg : ∀ v ∈ e.P, (univ.filter fun c : Fin 7 => v ∈ A c).card =
     (if v ∈ T then e.d2 v - 6 else e.d2 v - 5))
   (hAphi : ∀ v ∈ e.P, ∀ j1 j2 : Fin 7, j1 ≠ j2 -> v ∈ A j1 -> 1 <= e.avail v j2 -> v ∉ A j2 ->
     (A j2).card + 1 <= cap j2 ->
     2 * (A j1).card + 3 * e.avail v j2 <= 2 * ((A j2).card + 1) + 3 * e.avail v j1)
   (R : Finset (Fin 7)) (hstuck : ∀ c ∈ R, ¬ CanLastP3 e A R c)
   {c : Fin 7} (hc : c ∈ R) {v : Fin 13} (hv : v ∈ A c)
   (htight : e.avail v c <= ((R.erase c).filter fun c' => v ∈ A c').card + 1) :
   ∀ k : Fin 7, e.w k <= 4 -> v ∉ e.S k -> v ∈ A k := by
 intro k hwk hvSk
 have h1 := (peel_core_props e T hsT A cap hcap_lg hAsub hAav hAdeg hAphi R hstuck).2 c hc v hv k hwk hvSk
 rcases h1 with h | ⟨_, hav⟩
 · exact h
 · exfalso
   have hsub : (R.erase c).filter (fun c' => v ∈ A c') ⊆ (univ.filter fun c' => v ∈ A c').erase c :=
     fun x hx => memr ⟨(memp (mfp hx).1).1, mfr ⟨mem_univ x, (mfp hx).2⟩⟩
   have hc1 := clc hsub
   rw [ceom (mfr ⟨mem_univ c, hv⟩), hAdeg v (hAsub c hv)] at hc1
   have h7 : 7 <= e.d2 v := (mfp (hAsub c hv)).2
   split_ifs at hc1 <;> omega
lemma base_match_one_vertex_hall (e : P3Env) (R : Finset (Fin 7)) (A : Fin 7 -> (Finset (Fin 13))) (v₀ : Fin 13)
   (hsub : ∀ c ∈ R, A c ⊆ {v₀})
   (hnotS : ∀ c ∈ R, v₀ ∈ A c -> v₀ ∉ e.S c)
   (hhall : ∀ T ⊆ R.filter (fun c => v₀ ∈ A c),
     T.card <= (T.biUnion fun c =>
       ((e.L.filter fun x => x.card = 2 /\ v₀ ∈ x).biUnion fun x => x.erase v₀) \ e.S c).card) :
   ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
     (∀ c, N_base c ⊆ e.L.filter fun x => x.card = 2) /\
     (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
     (∀ c, ∀ x ∈ N_base c, Disjoint x (e.S c)) /\
     (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
     (∀ c, c ∉ R -> N_base c = ∅) /\
     (∀ c ∈ R, ∀ v ∈ A c, ∃ x ∈ N_base c, v ∈ x) := by
 let C := R.filter fun c => v₀ ∈ A c
 let N2v := (e.L.filter fun x => x.card = 2 /\ v₀ ∈ x).biUnion fun x => x.erase v₀
 let X : ↑C -> (Finset (Fin 13)) := fun c => N2v \ e.S c.1
 have hhall' : ∀ T : Finset ↑C, T.card <= (T.biUnion X).card := fun T => by
   have hsub : T.image Subtype.val ⊆ C := fun c hc => by obtain ⟨x, _, rfl⟩ := mem_image.mp hc; exact x.2
   have h1 := hhall (T.image Subtype.val) hsub
   rw [card_image_of_injective _ Subtype.val_injective] at h1
   have hbi : (T.image Subtype.val).biUnion (fun c => N2v \ e.S c) = T.biUnion X := by
     ext y; simp only [mem_biUnion, mem_image, X]; constructor
     · rintro ⟨_, ⟨x, hx, rfl⟩, hy⟩; exact ⟨x, hx, hy⟩
     · rintro ⟨x, hx, hy⟩; exact ⟨x.1, ⟨x, hx, rfl⟩, hy⟩
   rw [← hbi]; exact h1
 obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective X).mp hhall'
 let N_base : Fin 7 -> Finset (Finset (Fin 13)) := fun c => if hc : c ∈ C then {{v₀, f ⟨c, hc⟩}} else ∅
 have hfe_mem : ∀ (c : Fin 7) (hc : c ∈ C), ({v₀, f ⟨c, hc⟩} : (Finset (Fin 13))) ∈ e.L /\
     ({v₀, f ⟨c, hc⟩} : (Finset (Fin 13))).card = 2 /\ f ⟨c, hc⟩ ≠ v₀ /\ Disjoint ({v₀, f ⟨c, hc⟩} : (Finset (Fin 13))) (e.S c) := fun c hc => by
   have hfX := msdp (hf_mem ⟨c, hc⟩)
   obtain ⟨hL2, hcard2, hne⟩ := edge_of_N2 e.L e.hlin hfX.1
   refine ⟨hL2, hcard2, hne, dlp fun u hu huS => ?_⟩
   rcases mimp hu with rfl | hu'
   · exact hnotS c (mfp hc).1 (mfp hc).2 huS
   · rw [msmp hu'] at huS; exact hfX.2 huS
 refine ⟨N_base, ?_, ?_, ?_, ?_, ?_, ?_⟩
 · intro c x hx; dsimp only [N_base] at hx; split_ifs at hx with hc
   · rw [msmp hx]; exact mfr ⟨(hfe_mem c hc).1, (hfe_mem c hc).2.1⟩
   · exact absurd hx (nme x)
 · intro c e₁ he₁ e₂ he₂ hne; dsimp only [N_base] at he₁ he₂; split_ifs at he₁ he₂ with hc
   · exact absurd ((msmp he₁).trans (msmp he₂).symm) hne
   · exact absurd he₁ (nme e₁)
 · intro c x hx; dsimp only [N_base] at hx; split_ifs at hx with hc
   · rw [msmp hx]; exact (hfe_mem c hc).2.2.2
   · exact absurd hx (nme x)
 · intro c₁ c₂ hne; refine dlp fun x hx1 hx2 => ?_
   dsimp only [N_base] at hx1 hx2; split_ifs at hx1 with h1 <;> split_ifs at hx2 with h2
   · have heq := (msmp hx1).symm.trans (msmp hx2)
     have hmem : f ⟨c₁, h1⟩ ∈ ({v₀, f ⟨c₂, h2⟩} : (Finset (Fin 13))) := heq ▸ mim (mss _)
     rcases mimp hmem with hfv | hff
     · exact (hfe_mem c₁ h1).2.2.1 hfv
     · exact hne (congrArg Subtype.val (hf_inj (msmp hff)))
   · exact nme x hx2
   · exact nme x hx1
   · exact nme x hx1
 · intro c hc; dsimp only [N_base]; rw [dif_neg (fun h => hc (mfp h).1)]
 · intro c hc v hv
   have hv0 : v = v₀ := msmp (hsub c hc hv)
   subst hv0
   have hcC : c ∈ C := mfr ⟨hc, hv⟩
   exact ⟨{v, f ⟨c, hcC⟩}, by simp [N_base, hcC], mis _ _⟩
lemma close_PR1_all (e : P3Env) (T : (Finset (Fin 13))) (hsT : e.s ∈ T)
   (A : Fin 7 -> (Finset (Fin 13))) (cap : Fin 7 -> ℕ)
   (hcap_lg : ∀ k, e.w k <= 4 -> 3 <= cap k)
   (hcap_12 : ∀ k, 12 <= e.w k -> cap k = 0)
   (hAsub : ∀ c, A c ⊆ e.P)
   (hAav : ∀ c, ∀ v ∈ A c, 1 <= e.avail v c)
   (hAcap : ∀ c, (A c).card <= cap c)
   (hAdeg : ∀ v ∈ e.P, (univ.filter fun c : Fin 7 => v ∈ A c).card =
     (if v ∈ T then e.d2 v - 6 else e.d2 v - 5))
   (hAphi : ∀ v ∈ e.P, ∀ j1 j2 : Fin 7, j1 ≠ j2 -> v ∈ A j1 -> 1 <= e.avail v j2 -> v ∉ A j2 ->
     (A j2).card + 1 <= cap j2 ->
     2 * (A j1).card + 3 * e.avail v j2 <= 2 * ((A j2).card + 1) + 3 * e.avail v j1)
   (R : Finset (Fin 7)) (hstuck : ∀ c ∈ R, ¬ CanLastP3 e A R c)
   (v₀ : Fin 13) (hRsub : ∀ c ∈ R, A c ⊆ {v₀}) :
   ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
     (∀ c, N_base c ⊆ e.L.filter fun x => x.card = 2) /\
     (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
     (∀ c, ∀ x ∈ N_base c, Disjoint x (e.S c)) /\
     (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
     (∀ c, c ∉ R -> N_base c = ∅) /\
     (∀ c ∈ R, ∀ v ∈ A c, ∃ x ∈ N_base c, v ∈ x) := by
 have hnotS : ∀ c ∈ R, v₀ ∈ A c -> v₀ ∉ e.S c := fun c _ hv hS => by
   have h0 : e.avail v₀ c = 0 := by
     rw [P3Env.avail, card_eq_zero, eq_empty_iff_forall_notMem]
     intro x hx; exact dl_p (mfp hx).2 (mfp (mfp hx).1).2.2 hS
   have := hAav c v₀ hv; omega
 refine base_match_one_vertex_hall e R A v₀ hRsub hnotS ?_
 intro U hUsub
 let N2v := (e.L.filter fun x => x.card = 2 /\ v₀ ∈ x).biUnion fun x => x.erase v₀
 let X : Fin 7 -> (Finset (Fin 13)) := fun c => N2v \ e.S c
 by_cases hU0 : U.card = 0
 · omega
 · by_cases hU1 : U.card = 1
   · obtain ⟨c, rfl⟩ := ce1p hU1
     have hc := hUsub (mss c)
     rw [singleton_biUnion]
     have hX := card_N2_sdiff_eq_avail e.L e.hlin v₀ (e.S c) (hnotS c (mfp hc).1 (mfp hc).2)
     have h1 := hAav c v₀ (mfp hc).2
     change (X c).card = e.avail v₀ c at hX; change 1 <= (X c).card; omega
   ·
     have hU2 : 2 <= U.card := by omega
     obtain ⟨c0, hc0U⟩ := cp_p (by omega : 0 < U.card)
     have hv0P : v₀ ∈ e.P := hAsub c0 (mfp (hUsub hc0U)).2
     have h7 : 7 <= e.d2 v₀ := (mfp hv0P).2
     have hC_eq_R : R.filter (fun c => v₀ ∈ A c) = R := by
       refine subset_antisymm (fsub _ _) fun c hc => mfr ⟨hc, ?_⟩
       by_contra hnot
       have hemp : A c = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => hnot (msmp (hRsub c hc hx) ▸ hx)
       exact hstuck c hc ⟨0, Fin.elim0, fun i => Fin.elim0 i, by simp [hemp], fun i => Fin.elim0 i⟩
     have hv0_in : ∀ c ∈ R, v₀ ∈ A c := fun c hc => by
       have hmem : c ∈ R.filter (fun c => v₀ ∈ A c) := hC_eq_R.symm ▸ hc
       exact (mfp hmem).2
     have hUR : U ⊆ R := hC_eq_R ▸ hUsub
     have hR_le_need : R.card <= (if v₀ ∈ T then e.d2 v₀ - 6 else e.d2 v₀ - 5) := by
       have hsub : R ⊆ univ.filter fun c : Fin 7 => v₀ ∈ A c := fun c hc =>
         mfr ⟨mem_univ c, hv0_in c hc⟩
       exact (clc hsub).trans (by rw [hAdeg v₀ hv0P])
     have hav_le_R : ∀ c ∈ R, e.avail v₀ c <= R.card - 1 := fun c hc => by
       by_contra hgt
       have hAc_eq : A c = {v₀} := (eoscl (ssir (hv0_in c hc))
         (by rw [csing]; exact (clc (hRsub c hc)).trans (by rw [csing]))).symm
       have hdeg : ((R.erase c).filter fun c' => v₀ ∈ A c').card = R.card - 1 := by
         have heq : (R.erase c).filter (fun c' => v₀ ∈ A c') = R.erase c :=
           subset_antisymm (fsub _ _) fun c' hc' => mfr ⟨hc', hv0_in c' (mme hc')⟩
         rw [heq, ceom hc]
       exact hstuck c hc ⟨1, fun _ => v₀, fun i j _ => Fin.ext (by omega),
         by ext x; simp [hAc_eq], fun i => by
           have h0 : i.1 = 0 := by omega
           dsimp only; rw [h0, hdeg]; omega⟩
     have hno_lg := (peel_core_props e T hsT A cap hcap_lg hAsub hAav hAdeg hAphi R hstuck).1
     have hw_le11 : ∀ c ∈ R, e.w c <= 11 := fun c hc => by
       by_contra hgt
       have h0 := hcap_12 c (by omega)
       have := hAcap c; have := cp_r ⟨v₀, hv0_in c hc⟩; omega
     have hm_le3 : ∀ c ∈ R, e.m c <= 3 := fun c hc => by
       have := hw_le11 c hc; have := (m_equivs (e.ha_le2 c) (e.hw_eq c) (e.hw_ge3 c)).2.2.2.2.2
       dsimp only [P3Env.m]; omega
     have hpair_union : ∀ c1 ∈ U, ∀ c2 ∈ U, c1 ≠ c2 ->
         e.d2 v₀ - e.m c1 * e.m c2 <= (U.biUnion X).card := fun c1 hc1 c2 hc2 hne => by
       have h1 := avail_union_pair_bound e.L e.L3 e.hL3_def e.hlin e.c3 e.S e.hS_def v₀ c1 c2 hne
       have hm1 : (e.L3.attach.filter fun A => e.c3 A = c1).card = e.m c1 := by
         rw [P3Env.m, e.ha_def c1, e.hb_def c1]; exact color_block_count_eq_a_add_b e.L e.L3 e.hL3_def e.hb4 e.c3 c1
       have hm2 : (e.L3.attach.filter fun A => e.c3 A = c2).card = e.m c2 := by
         rw [P3Env.m, e.ha_def c2, e.hb_def c2]; exact color_block_count_eq_a_add_b e.L e.L3 e.hL3_def e.hb4 e.c3 c2
       rw [hm1, hm2] at h1
       have hsub : X c1 ∪ X c2 ⊆ U.biUnion X := usub (sbum X hc1) (sbum X hc2)
       exact h1.trans (clc hsub)
     have hsingle : ∀ c ∈ U, e.avail v₀ c <= (U.biUnion X).card := fun c hc => by
       have hX := card_N2_sdiff_eq_avail e.L e.hlin v₀ (e.S c) (hnotS c (hUR hc) (mfp (hUsub hc)).2)
       change (X c).card = e.avail v₀ c at hX
       exact hX ▸ clc (sbum X hc)
     change U.card <= (U.biUnion X).card
     by_cases hm2_pair : ∃ c1 ∈ U, ∃ c2 ∈ U, c1 ≠ c2 /\ e.m c1 <= 2 /\ e.m c2 <= 2
     · obtain ⟨c1, hc1, c2, hc2, hne, h1, h2⟩ := hm2_pair
       have hu := hpair_union c1 hc1 c2 hc2 hne
       have hmul : e.m c1 * e.m c2 <= 4 := Nat.mul_le_mul h1 h2
       have hURc := clc hUR
       split_ifs at hR_le_need <;> omega
     ·
       let U3 := U.filter fun c => 3 <= e.m c
       have hU_le_U3 : U.card <= U3.card + 1 := by
         have hle1 : (U \ U3).card <= 1 := by
           by_contra hgt
           obtain ⟨c1, hc1⟩ := cp_p (by omega : 0 < (U \ U3).card)
           obtain ⟨c2, hc2⟩ := cp_p (by rw [ceom hc1]; omega : 0 < ((U \ U3).erase c1).card)
           have hne := (memp hc2).1.symm
           have hc1U := (msdp hc1).1; have hc2U := (msdp (mme hc2)).1
           have hm1 : e.m c1 <= 2 := by have := (msdp hc1).2; simp [U3, hc1U] at this; omega
           have hm2 : e.m c2 <= 2 := by have := (msdp (mme hc2)).2; simp [U3, hc2U] at this; omega
           exact hm2_pair ⟨c1, hc1U, c2, hc2U, hne, hm1, hm2⟩
         have hsp := csdi U U3
         have hint : U ∩ U3 = U3 := inter_eq_right.mpr (fsub _ _)
         rw [hint] at hsp; omega
       have hlg_used : ∀ k : Fin 7, e.w k <= 4 -> v₀ ∉ e.S k -> v₀ ∈ A k := fun k hwk hvSk =>
         tight_uses_all_light e T hsT A cap hcap_lg hAsub hAav hAdeg hAphi R hstuck (hUR hc0U)
           (mfp (hUsub hc0U)).2 (by
             have h1 := hav_le_R c0 (hUR hc0U)
             have heq : (R.erase c0).filter (fun c' => v₀ ∈ A c') = R.erase c0 :=
               subset_antisymm (fsub _ _) fun c' hc' => mfr ⟨hc', hv0_in c' (mme hc')⟩
             rw [heq, ceom (hUR hc0U)]; omega) k hwk hvSk
       let Lg := univ.filter fun k : Fin 7 => e.w k <= 4
       let LgV := univ.filter fun k : Fin 7 => v₀ ∈ e.S k /\ e.w k <= 4
       have hR_lg_bound : R.card + (Lg.card - LgV.card) <= (if v₀ ∈ T then e.d2 v₀ - 6 else e.d2 v₀ - 5) := by
         have hdj : Disjoint R (Lg \ LgV) := dlp fun c hcR hcL => by
           have := hno_lg c hcR; have := (mfp (msdp hcL).1).2; omega
         have hsub : R ∪ (Lg \ LgV) ⊆ univ.filter fun c : Fin 7 => v₀ ∈ A c := fun c hc => by
           refine mfr ⟨mem_univ c, ?_⟩
           rcases mump hc with hR | hL
           · exact hv0_in c hR
           · have hwk := (mfp (msdp hL).1).2
             have hvSk : v₀ ∉ e.S c := fun hS => (msdp hL).2 (mfr ⟨mem_univ c, hS, hwk⟩)
             exact hlg_used c hwk hvSk
         have h1 := clc hsub
         rw [cuod hdj, csds (fun k hk => mfr ⟨mem_univ k, (mfp hk).2.2⟩), hAdeg v₀ hv0P] at h1
         exact h1
       let M3 := univ.filter fun c : Fin 7 => 3 <= e.m c
       have hLg_ge : M3.card + 1 <= Lg.card := by
         have hsum := e.hsum_m; have h13 := e.hL3_hi
         have hpart : ∑ c : Fin 7, e.m c = (∑ c ∈ M3, e.m c) + (∑ c ∈ Lg, e.m c) + ∑ c ∈ (univ \ (M3 ∪ Lg)), e.m c := by
           have hd1 : Disjoint M3 Lg := dlp fun c h1 h2 => by
             have := (mfp h1).2; have := (m_equivs (e.ha_le2 c) (e.hw_eq c) (e.hw_ge3 c)).2.2.1.mpr (mfp h2).2
             dsimp only [P3Env.m] at *; omega
           rw [← sum_union hd1, ← sum_union disjoint_sdiff]
           congr 1; ext c; simp [M3, Lg]
         have h1 : 3 * M3.card <= ∑ c ∈ M3, e.m c :=
           (by simp [mul_comm] : 3 * M3.card = ∑ _c ∈ M3, 3).trans_le (sls fun c hc => (mfp hc).2)
         have h2 : Lg.card <= ∑ c ∈ Lg, e.m c :=
           (by simp : Lg.card = ∑ _c ∈ Lg, 1).trans_le (sls fun c _ => e.hm_ge1 c)
         have hd1 : Disjoint M3 Lg := dlp fun c h1 h2 => by
           have := (mfp h1).2; have := (m_equivs (e.ha_le2 c) (e.hw_eq c) (e.hw_ge3 c)).2.2.1.mpr (mfp h2).2
           dsimp only [P3Env.m] at *; omega
         have hcomp : (univ \ (M3 ∪ Lg)).card = 7 - M3.card - Lg.card := by
           rw [csds (suniv _), cuod hd1, cuniv, cfin]; omega
         have h3 : 2 * (7 - M3.card - Lg.card) <= ∑ c ∈ univ \ (M3 ∪ Lg), e.m c := by
           calc 2 * (7 - M3.card - Lg.card) = ∑ _c ∈ univ \ (M3 ∪ Lg), 2 := by simp [hcomp, mul_comm]
             _ <= _ := sls fun c hc => by
                 have hnot : c ∉ M3 ∪ Lg := (msdp hc).2
                 have hgt4 : 5 <= e.w c := by by_contra h; exact hnot (mur_ _ (mfr ⟨mem_univ c, by omega⟩))
                 have h6 : 6 <= e.w c := by have := (m_equivs (e.ha_le2 c) (e.hw_eq c) (e.hw_ge3 c)).1; omega
                 exact (m_equivs (e.ha_le2 c) (e.hw_eq c) (e.hw_ge3 c)).2.2.2.1.mpr h6
         have hM3_Lg : M3.card + Lg.card <= 7 := by
           rw [← cuod hd1]; exact (clc (suniv _)).trans (by rw [cuniv, cfin])
         omega
       have hU3_le_M3 : U3.card <= M3.card := clc fun c hc => mfr ⟨mem_univ c, (mfp hc).2⟩
       have hLgV_le : LgV.card <= e.d3 v₀ + e.d4 v₀ := by
         have hsub : LgV ⊆ univ.filter fun c : Fin 7 => v₀ ∈ e.S c := fun c hc => mfr ⟨mem_univ c, (mfp hc).2.1⟩
         exact (clc hsub).trans (by rw [e.hinS_eq v₀]; omega)
       have hU3_le3 : U3.card <= 3 := hU3_le_M3.trans e.hm3_info.1
       have hU_le_R := clc hUR
       by_cases hU3_1 : U3.card = 1
       ·
         have hUeq2 : U.card = 2 := by omega
         obtain ⟨c1, c2, h12, hUeq⟩ := ce2p hUeq2
         have hc1U : c1 ∈ U := hUeq ▸ mis _ _
         have hc2U : c2 ∈ U := hUeq ▸ mim (mss _)
         have hmul : e.m c1 * e.m c2 <= 6 := by
           have h1 := hm_le3 c1 (hUR hc1U); have h2 := hm_le3 c2 (hUR hc2U)
           have hnotboth : e.m c1 <= 2 \/ e.m c2 <= 2 := by
             by_contra hb; push Not at hb
             have hsub : ({c1, c2} : Finset (Fin 7)) ⊆ U3 := fun c hc => by
               rcases mimp hc with rfl | hc'
               · exact mfr ⟨hc1U, hb.1⟩
               · rw [msmp hc']; exact mfr ⟨hc2U, hb.2⟩
             have := clc hsub; rw [cpair h12] at this; omega
           rcases hnotboth with h | h <;> nlinarith
         by_cases hd8 : 8 <= e.d2 v₀
         · have := hpair_union c1 hc1U c2 hc2U h12; omega
         ·
           have hd7 : e.d2 v₀ = 7 := by omega
           have htype7 : e.d4 v₀ = 1 /\ e.d3 v₀ = 1 := by
             rcases e.htypes v₀ hv0P with ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨h4,h3,_⟩ <;> omega
           have hLgV2 : LgV.card = 2 := by split_ifs at hR_lg_bound <;> omega
           obtain ⟨cM, hcMU, hmM2⟩ : ∃ cM ∈ U, e.m cM <= 2 := by
             by_cases h1 : e.m c1 <= 2
             · exact ⟨c1, hc1U, h1⟩
             · have h2 : e.m c2 <= 2 := by
                 by_contra h2'; push Not at h1 h2'
                 have hsub : ({c1, c2} : Finset (Fin 7)) ⊆ U3 := fun c hc => by
                   rcases mimp hc with rfl | hc'; exact mfr ⟨hc1U, h1⟩
                   rw [msmp hc']; exact mfr ⟨hc2U, h2'⟩
                 have := clc hsub; rw [cpair h12] at this; omega
               exact ⟨c2, hc2U, h2⟩
           have hbon := av_ge_full_bonus e v₀ cM (hnotS cM (hUR hcMU) (mfp (hUsub hcMU)).2)
           dsimp only at hbon
           have hn34 : (univ.filter fun cL : Fin 7 => v₀ ∈ e.S cL /\ e.w cL = 3).card +
               (univ.filter fun cL : Fin 7 => v₀ ∈ e.S cL /\ e.w cL = 4).card = 2 := by
             have hu : LgV = (univ.filter fun cL : Fin 7 => v₀ ∈ e.S cL /\ e.w cL = 3) ∪
                 (univ.filter fun cL : Fin 7 => v₀ ∈ e.S cL /\ e.w cL = 4) := by
               ext x; simp only [LgV, mem_union, mem_filter, mem_univ, true_and]
               have := e.hw_ge3 x; constructor
               · rintro ⟨h1, h2⟩; by_cases h3 : e.w x = 3; exact Or.inl ⟨h1, h3⟩; exact Or.inr ⟨h1, by omega⟩
               · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩
             have hd : Disjoint (univ.filter fun cL : Fin 7 => v₀ ∈ e.S cL /\ e.w cL = 3)
                 (univ.filter fun cL : Fin 7 => v₀ ∈ e.S cL /\ e.w cL = 4) :=
               dlp fun x h1 h2 => by have := (mfp h1).2.2; have := (mfp h2).2.2; omega
             rw [← cuod hd, ← hu, hLgV2]
           have hn4_le1 : (univ.filter fun cL : Fin 7 => v₀ ∈ e.S cL /\ e.w cL = 4).card <= 1 := by
             have hsub : (univ.filter fun cL : Fin 7 => v₀ ∈ e.S cL /\ e.w cL = 4) ⊆
                 (e.L.filter fun b => b.card = 4 /\ v₀ ∈ b).image (fun b =>
                   if hb : b ∈ e.L3 then e.c3 ⟨b, hb⟩ else ⟨0, by omega⟩) := fun cL hcL => by
               obtain ⟨B₀, hB₀⟩ := ce1p (e.hlight_one cL (by have := (mfp hcL).2.2; omega))
               have hScL : e.S cL = B₀.1 := by rw [e.hS_def cL, hB₀, singleton_biUnion]
               have hB0c : e.c3 B₀ = cL := (mfp (show B₀ ∈ e.L3.attach.filter fun A => e.c3 A = cL by rw [hB₀]; exact mss B₀)).2
               have hB0L := (mfp (show B₀.1 ∈ e.L.filter fun b => 3 <= b.card by rw [← e.hL3_def]; exact B₀.2)).1
               have hB04 : B₀.1.card = 4 := by rw [← hScL, ← e.hw_def cL]; exact (mfp hcL).2.2
               exact mem_image.mpr ⟨B₀.1, mfr ⟨hB0L, hB04, hScL ▸ (mfp hcL).2.1⟩, by simp [B₀.2, hB0c]⟩
             exact (clc hsub).trans (card_image_le.trans (by change e.d4 v₀ <= 1; omega))
           have hwM8 : e.w cM <= 8 := by
             have := (m_equivs (e.ha_le2 cM) (e.hw_eq cM) (e.hw_ge3 cM)).2.2.2.2.1; dsimp only [P3Env.m] at hmM2; omega
           have haM := e.ha_le2 cM; have hwMeq := e.hw_eq cM; have hwM3 := e.hw_ge3 cM
           have hav2 : 2 <= e.avail v₀ cM := by
             have h1_bf3 : 1 <= max 1 (min 2 ((if 8 <= e.w cM then e.a cM else 0) + (if 7 <= e.w cM then e.b cM else 0))) := le_max_left _ _
             have h1_bf4 : 1 <= max 1 (min 3 (max ((if 9 <= e.w cM then e.a cM else 0) + (if 8 <= e.w cM then e.b cM else 0)) (if e.a cM = 2 then 1 else 0))) := le_max_left _ _
             by_cases hw8 : e.w cM = 8
             · have ha2 : e.a cM = 2 := by omega
               have hbf3 : max 1 (min 2 ((if 8 <= e.w cM then e.a cM else 0) + (if 7 <= e.w cM then e.b cM else 0))) = 2 := by
                 rw [hw8, ha2]; simp
               have hbf4 : max 1 (min 3 (max ((if 9 <= e.w cM then e.a cM else 0) + (if 8 <= e.w cM then e.b cM else 0)) (if e.a cM = 2 then 1 else 0))) = 1 := by
                 rw [hw8, ha2]; have : e.b cM = 0 := by omega
                 rw [this]; rfl
               rw [hbf3, hbf4, hw8] at hbon; omega
             · have hmul3 := Nat.mul_le_mul_left (univ.filter fun cL : Fin 7 => v₀ ∈ e.S cL /\ e.w cL = 3).card h1_bf3
               have hmul4 := Nat.mul_le_mul_left (univ.filter fun cL : Fin 7 => v₀ ∈ e.S cL /\ e.w cL = 4).card h1_bf4
               omega
           have := hsingle cM hcMU; omega
       ·
         have hU3_ge2 : 2 <= U3.card := by omega
         have hM3_ge2 : 2 <= M3.card := by omega
         have hLg_ge3 : 3 <= Lg.card := by omega
         by_cases hd12 : e.d2 v₀ = 12
         · have hLgV0 : LgV.card = 0 := by
             rcases e.htypes v₀ hv0P with ⟨h4,h3,_⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ <;> omega
           have hU_le3 : U.card <= 3 := by split_ifs at hR_lg_bound <;> omega
           obtain ⟨c1, hc1⟩ := cp_p (by omega : 0 < U3.card)
           obtain ⟨c2, hc2⟩ := cp_p (by rw [ceom hc1]; omega : 0 < (U3.erase c1).card)
           have hne := (memp hc2).1.symm
           have hu := hpair_union c1 (mfp hc1).1 c2 (mfp (mme hc2)).1 hne
           have h1 := hm_le3 c1 (hUR (mfp hc1).1); have h2 := hm_le3 c2 (hUR (mfp (mme hc2)).1)
           have hmul : e.m c1 * e.m c2 <= 9 := Nat.mul_le_mul h1 h2
           omega
         ·
           have hv0_le10 : e.d2 v₀ <= 10 := by
             rcases e.htypes v₀ hv0P with ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ <;> omega
           have hneed_le4 : (if v₀ ∈ T then e.d2 v₀ - 6 else e.d2 v₀ - 5) <= 4 := by
             by_cases h10 : e.d2 v₀ = 10
             · have hvs : v₀ = e.s := e.hs10 v₀ hv0P (by change 10 <= e.d2 v₀; omega)
               rw [if_pos (hvs ▸ hsT)]; omega
             · split_ifs <;> omega
           have hR2_and_LgV : R.card = 2 /\ U.card = 2 /\ U3.card = 2 /\
               LgV.card = e.d3 v₀ + e.d4 v₀ /\ 2 * (univ.filter fun cL : Fin 7 => v₀ ∈ e.S cL /\ e.w cL = 3).card +
               3 * (univ.filter fun cL : Fin 7 => v₀ ∈ e.S cL /\ e.w cL = 4).card + e.d2 v₀ = 12 := by
             have hsplit_LgV : LgV.card = (univ.filter fun cL : Fin 7 => v₀ ∈ e.S cL /\ e.w cL = 3).card +
                 (univ.filter fun cL : Fin 7 => v₀ ∈ e.S cL /\ e.w cL = 4).card := by
               have hu : LgV = (univ.filter fun cL : Fin 7 => v₀ ∈ e.S cL /\ e.w cL = 3) ∪
                   (univ.filter fun cL : Fin 7 => v₀ ∈ e.S cL /\ e.w cL = 4) := by
                 ext x; simp only [LgV, mem_union, mem_filter, mem_univ, true_and]
                 have := e.hw_ge3 x; constructor
                 · rintro ⟨h1, h2⟩; by_cases h3 : e.w x = 3; exact Or.inl ⟨h1, h3⟩; exact Or.inr ⟨h1, by omega⟩
                 · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩
               have hd : Disjoint (univ.filter fun cL : Fin 7 => v₀ ∈ e.S cL /\ e.w cL = 3)
                   (univ.filter fun cL : Fin 7 => v₀ ∈ e.S cL /\ e.w cL = 4) :=
                 dlp fun x h1 h2 => by have := (mfp h1).2.2; have := (mfp h2).2.2; omega
               rw [hu, cuod hd]
             have hn3_le : (univ.filter fun cL : Fin 7 => v₀ ∈ e.S cL /\ e.w cL = 3).card <= e.d3 v₀ := by
               have hsub : (univ.filter fun cL : Fin 7 => v₀ ∈ e.S cL /\ e.w cL = 3) ⊆
                   (e.L.filter fun b => b.card = 3 /\ v₀ ∈ b).image (fun b =>
                     if hb : b ∈ e.L3 then e.c3 ⟨b, hb⟩ else ⟨0, by omega⟩) := fun cL hcL => by
                 obtain ⟨B₀, hB₀⟩ := ce1p (e.hlight_one cL (by have := (mfp hcL).2.2; omega))
                 have hScL : e.S cL = B₀.1 := by rw [e.hS_def cL, hB₀, singleton_biUnion]
                 have hB0c : e.c3 B₀ = cL := (mfp (show B₀ ∈ e.L3.attach.filter fun A => e.c3 A = cL by rw [hB₀]; exact mss B₀)).2
                 have hB0L := (mfp (show B₀.1 ∈ e.L.filter fun b => 3 <= b.card by rw [← e.hL3_def]; exact B₀.2)).1
                 have hB03 : B₀.1.card = 3 := by rw [← hScL, ← e.hw_def cL]; exact (mfp hcL).2.2
                 exact mem_image.mpr ⟨B₀.1, mfr ⟨hB0L, hB03, hScL ▸ (mfp hcL).2.1⟩, by simp [B₀.2, hB0c]⟩
               exact (clc hsub).trans card_image_le
             have hn4_le : (univ.filter fun cL : Fin 7 => v₀ ∈ e.S cL /\ e.w cL = 4).card <= e.d4 v₀ := by
               have hsub : (univ.filter fun cL : Fin 7 => v₀ ∈ e.S cL /\ e.w cL = 4) ⊆
                   (e.L.filter fun b => b.card = 4 /\ v₀ ∈ b).image (fun b =>
                     if hb : b ∈ e.L3 then e.c3 ⟨b, hb⟩ else ⟨0, by omega⟩) := fun cL hcL => by
                 obtain ⟨B₀, hB₀⟩ := ce1p (e.hlight_one cL (by have := (mfp hcL).2.2; omega))
                 have hScL : e.S cL = B₀.1 := by rw [e.hS_def cL, hB₀, singleton_biUnion]
                 have hB0c : e.c3 B₀ = cL := (mfp (show B₀ ∈ e.L3.attach.filter fun A => e.c3 A = cL by rw [hB₀]; exact mss B₀)).2
                 have hB0L := (mfp (show B₀.1 ∈ e.L.filter fun b => 3 <= b.card by rw [← e.hL3_def]; exact B₀.2)).1
                 have hB04 : B₀.1.card = 4 := by rw [← hScL, ← e.hw_def cL]; exact (mfp hcL).2.2
                 exact mem_image.mpr ⟨B₀.1, mfr ⟨hB0L, hB04, hScL ▸ (mfp hcL).2.1⟩, by simp [B₀.2, hB0c]⟩
               exact (clc hsub).trans card_image_le
             rcases e.htypes v₀ hv0P with ⟨_,_,h⟩ | ⟨h4,h3,h2⟩ | ⟨h4,h3,h2⟩ | ⟨h4,h3,h2⟩ | ⟨h4,h3,h2⟩
             · omega
             · have hvs : v₀ = e.s := e.hs10 v₀ hv0P (by change 10 <= e.d2 v₀; omega)
               rw [if_pos (hvs ▸ hsT)] at hR_lg_bound; refine ⟨by omega, by omega, by omega, by omega, by omega⟩
             · split_ifs at hR_lg_bound <;> refine ⟨by omega, by omega, by omega, by omega, by omega⟩
             · split_ifs at hR_lg_bound <;> refine ⟨by omega, by omega, by omega, by omega, by omega⟩
             · split_ifs at hR_lg_bound <;> omega
           obtain ⟨c1, c2, h12, hU3eq⟩ := ce2p hR2_and_LgV.2.2.1
           have hc1U3 : c1 ∈ U3 := hU3eq ▸ mis _ _
           have hc2U3 : c2 ∈ U3 := hU3eq ▸ mim (mss _)
           have hw_eq11 : ∀ c ∈ U3, e.w c = 11 := fun c hc => by
             have hcR : c ∈ R := hUR (mfp hc).1
             have hbon := av_ge_full_bonus e v₀ c (hnotS c hcR (mfp (hUsub (mfp hc).1)).2)
             dsimp only at hbon
             have hw9 : 9 <= e.w c := (m_equivs (e.ha_le2 c) (e.hw_eq c) (e.hw_ge3 c)).2.2.2.2.1.mp (mfp hc).2
             have hw11 := hw_le11 c hcR
             have ha2 := e.ha_le2 c; have hweq := e.hw_eq c; have hm3 : 3 <= e.m c := (mfp hc).2
             dsimp only [P3Env.m] at hm3
             have hbf3 : max 1 (min 2 ((if 8 <= e.w c then e.a c else 0) + (if 7 <= e.w c then e.b c else 0))) = 2 := by
               rw [if_pos (by omega), if_pos (by omega)]; omega
             have hbf4 : max 1 (min 3 (max ((if 9 <= e.w c then e.a c else 0) + (if 8 <= e.w c then e.b c else 0))
                 (if e.a c = 2 then 1 else 0))) = 3 := by
               rw [if_pos hw9, if_pos (by omega)]; omega
             rw [hbf3, hbf4] at hbon
             have hav1 := hav_le_R c hcR
             have hsum12 := hR2_and_LgV.2.2.2.2
             omega
           exact absurd (no_11_11 e v₀ c1 c2 h12 (hnotS c1 (hUR (mfp hc1U3).1) (mfp (hUsub (mfp hc1U3).1)).2)
             (hnotS c2 (hUR (mfp hc2U3).1) (mfp (hUsub (mfp hc2U3).1)).2) (hw_eq11 c1 hc1U3) (hw_eq11 c2 hc2U3)) id
end E19H2H1P3Close
namespace E19H2H1P3Main
open E19H2H1P3 E19H2H1P3Close
lemma avail_le_12_sub_w (e : P3Env) (v : Fin 13) (c : Fin 7) (hvS : v ∉ e.S c) :
   e.avail v c <= 12 - e.w c := by
 let N2v := (e.L.filter fun x => x.card = 2 /\ v ∈ x).biUnion fun x => x.erase v
 have hX := card_N2_sdiff_eq_avail e.L e.hlin v (e.S c) hvS
 have hsub : (N2v \ e.S c) ∪ e.S c ⊆ univ.erase v := fun x hx =>
   memr ⟨fun hEq => by
     subst hEq
     rcases mump hx with h1 | h2
     · obtain ⟨f, _, hvf⟩ := mbup (msdp h1).1
       exact (memp hvf).1 rfl
     · exact hvS h2, mem_univ x⟩
 have h1 := clc hsub
 rw [cuod sdiff_disjoint, card_erase_of_mem (mem_univ v), cuniv, cfin, ← e.hw_def c] at h1
 change (N2v \ e.S c).card = e.avail v c at hX
 omega
def cap1 (e : P3Env) (c : Fin 7) : ℕ :=
 if e.w c <= 4 then 3 else if e.w c <= 8 then 2 else if e.w c <= 11 then 1 else 0
lemma choose_T_p3 (e : P3Env) (hsmax : ∀ v ∈ e.P, e.d2 v <= e.d2 e.s) :
   ∃ T : (Finset (Fin 13)), T ⊆ e.P /\ e.s ∈ T /\
     ((T = {e.s} /\ (∀ v ∈ e.P, v ≠ e.s -> 8 <= e.d2 v) /\ (e.P.card = 3 -> ∀ v ∈ e.P, e.d2 v = 9)) \/
      (∃ y2 ∈ e.P, e.s ≠ y2 /\ T = {e.s, y2} /\
        (e.d2 e.s = 7 \/ e.d2 y2 = 7 \/ (univ.filter fun u : Fin 13 => u ∉ e.P /\ e.d4 u = 0).card <= 1) /\
        (∀ u ∈ e.P, u ∉ T -> e.d2 u = 9 -> (∀ v ∈ e.P, e.d2 v ≠ 7) -> ∀ v ∈ e.P, 9 <= e.d2 v))) := by
 have hPb := E19L1.P7_counting_bounds e.L e.hsize e.hlin e.hcov e.hb4 e.hn4
   (e.hL3_def ▸ e.hW12) (by rw [← e.hL3_def]; have := e.hL3_lo; omega) (e.hL3_def ▸ e.hL3_hi)
 have h3w0 : 3 * (univ.filter fun v : Fin 13 => e.d4 v = 0).card +
     (univ.filter fun v : Fin 13 => e.d4 v = 1).card <= 9 := hPb.2.1
 have hsP : e.s ∈ e.P := e.hsP
 by_cases hex7 : ∃ v ∈ e.P.erase e.s, e.d2 v = 7
 · obtain ⟨y2, hy2, hy7⟩ := hex7
   have hy2P := mme hy2; have hne : e.s ≠ y2 := (memp hy2).1.symm
   refine ⟨{e.s, y2}, isub e.hsP (ssir hy2P), mis _ _, Or.inr ?_⟩
   exact ⟨y2, hy2P, hne, rfl, Or.inr (Or.inl hy7), fun _ _ _ _ hno7 => absurd hy7 (hno7 y2 hy2P)⟩
 · push Not at hex7
   have hge8_ns : ∀ v ∈ e.P, v ≠ e.s -> 8 <= e.d2 v := fun v hv hne => by
     have h7 : 7 <= e.d2 v := (mfp hv).2
     have := hex7 v (memr ⟨hne, hv⟩); omega
   by_cases hP2 : e.P.card <= 2
   · exact ⟨{e.s}, ssir e.hsP, mss _, Or.inl ⟨rfl, hge8_ns, fun h3 => by omega⟩⟩
   · have hP3 : e.P.card = 3 := by have hle : e.P.card <= 3 := e.hP3; omega
     by_cases hs7 : e.d2 e.s = 7
     · obtain ⟨y2, hy2⟩ := cp_p (by rw [ceom hsP, hP3]; omega : 0 < (e.P.erase e.s).card)
       have hy2P := mme hy2; have hne : e.s ≠ y2 := (memp hy2).1.symm
       refine ⟨{e.s, y2}, isub hsP (ssir hy2P), mis _ _, Or.inr ?_⟩
       exact ⟨y2, hy2P, hne, rfl, Or.inl hs7, fun _ _ _ _ hno7 => absurd hs7 (hno7 e.s hsP)⟩
     · have hge8_all : ∀ v ∈ e.P, 8 <= e.d2 v := fun v hv => by
         by_cases hvs : v = e.s
         · subst hvs; have h7 : 7 <= e.d2 e.s := (mfp hv).2; omega
         · exact hge8_ns v hv hvs
       have hP_d4_split : (e.P.filter fun x => e.d4 x = 0).card + (e.P.filter fun x => e.d4 x = 1).card = 3 := by
         have hu : e.P = (e.P.filter fun x => e.d4 x = 0) ∪ (e.P.filter fun x => e.d4 x = 1) := by
           ext x; simp only [mem_union, mem_filter]; constructor
           · intro hx; rcases e.htypes x hx with ⟨h4,_⟩ | ⟨h4,_⟩ | ⟨h4,_⟩ | ⟨h4,_⟩ | ⟨h4,_⟩
             · exact Or.inl ⟨hx, h4⟩
             · exact Or.inl ⟨hx, h4⟩
             · exact Or.inr ⟨hx, h4⟩
             · exact Or.inl ⟨hx, h4⟩
             · exact Or.inr ⟨hx, h4⟩
           · rintro (⟨hx,_⟩ | ⟨hx,_⟩) <;> exact hx
         have hd : Disjoint (e.P.filter fun x => e.d4 x = 0) (e.P.filter fun x => e.d4 x = 1) :=
           dlp fun x h1 h2 => by have := (mfp h1).2; have := (mfp h2).2; omega
         have hc := congrArg Finset.card hu; rw [cuod hd, hP3] at hc; exact hc.symm
       have hout_split : (univ.filter fun u : Fin 13 => u ∉ e.P /\ e.d4 u = 0).card +
           (e.P.filter fun x => e.d4 x = 0).card = (univ.filter fun u : Fin 13 => e.d4 u = 0).card := by
         have hu : (univ.filter fun u : Fin 13 => e.d4 u = 0) =
             (univ.filter fun u : Fin 13 => u ∉ e.P /\ e.d4 u = 0) ∪ (e.P.filter fun x => e.d4 x = 0) := by
           ext x; simp only [mem_union, mem_filter, mem_univ, true_and]
           by_cases hxP : x ∈ e.P <;> simp [hxP]
         have hd : Disjoint (univ.filter fun u : Fin 13 => u ∉ e.P /\ e.d4 u = 0) (e.P.filter fun x => e.d4 x = 0) :=
           dlp fun x h1 h2 => (mfp h1).2.1 (mfp h2).1
         have hc := congrArg Finset.card hu; rw [cuod hd] at hc; exact hc.symm
       have hd41_le : (e.P.filter fun x => e.d4 x = 1).card <= (univ.filter fun u : Fin 13 => e.d4 u = 1).card :=
         clc fun x hx => mfr ⟨mem_univ x, (mfp hx).2⟩
       by_cases hall1 : (e.P.filter fun x => e.d4 x = 0).card = 0
       ·
         have hall9 : ∀ v ∈ e.P, e.d2 v = 9 := fun v hv => by
           have hd4 : e.d4 v = 1 := by
             have h0 : v ∉ e.P.filter fun x => e.d4 x = 0 := by rw [card_eq_zero.mp hall1]; exact nme v
             rcases e.htypes v hv with ⟨h4,_⟩ | ⟨h4,_⟩ | ⟨h4,_⟩ | ⟨h4,_⟩ | ⟨h4,_⟩
             · exact absurd (mfr ⟨hv, h4⟩) h0
             · exact absurd (mfr ⟨hv, h4⟩) h0
             · exact h4
             · exact absurd (mfr ⟨hv, h4⟩) h0
             · exact h4
           have h8 := hge8_all v hv
           rcases e.htypes v hv with ⟨h4,_,h2⟩ | ⟨h4,_,h2⟩ | ⟨h4,_,h2⟩ | ⟨h4,_,h2⟩ | ⟨h4,_,h2⟩ <;> omega
         exact ⟨{e.s}, ssir e.hsP, mss _, Or.inl ⟨rfl, hge8_ns, fun _ => hall9⟩⟩
       ·
         have hout_le1 : (univ.filter fun u : Fin 13 => u ∉ e.P /\ e.d4 u = 0).card <= 1 := by omega
         by_cases hex1 : ∃ v ∈ e.P.erase e.s, e.d4 v = 1
         · obtain ⟨y2, hy2, hd4y2⟩ := hex1
           have hy2P := mme hy2; have hne : e.s ≠ y2 := (memp hy2).1.symm
           refine ⟨{e.s, y2}, isub e.hsP (ssir hy2P), mis _ _, Or.inr ?_⟩
           refine ⟨y2, hy2P, hne, rfl, Or.inr (Or.inr hout_le1), fun u huP huT hu9 _ v hvP => ?_⟩
           have hunes : u ≠ e.s := fun h => huT (h ▸ mis _ _)
           have huney2 : u ≠ y2 := fun h => huT (h ▸ mim (mss _))
           have hPeq : e.P = {e.s, y2, u} := (eoscl (isub hsP (isub hy2P (ssir huP)))
             (by rw [cinm (by simp [hne, hunes.symm]), cpair huney2.symm, hP3])).symm
           have hs9 : 9 <= e.d2 e.s := hu9 ▸ hsmax u huP
           have hy2_9 : e.d2 y2 = 9 := by
             have h8 := hge8_all y2 hy2P
             rcases e.htypes y2 hy2P with ⟨h4,_,h2⟩ | ⟨h4,_,h2⟩ | ⟨h4,_,h2⟩ | ⟨h4,_,h2⟩ | ⟨h4,_,h2⟩ <;> omega
           rw [hPeq] at hvP
           rcases mimp hvP with rfl | hv'
           · exact hs9
           · rcases mimp hv' with rfl | hv''
             · omega
             · rw [msmp hv'']; omega
         · push Not at hex1
           obtain ⟨y2, hy2⟩ := cp_p (by rw [ceom hsP, hP3]; omega : 0 < (e.P.erase e.s).card)
           have hy2P := mme hy2; have hne : e.s ≠ y2 := (memp hy2).1.symm
           refine ⟨{e.s, y2}, isub hsP (ssir hy2P), mis _ _, Or.inr ?_⟩
           refine ⟨y2, hy2P, hne, rfl, Or.inr (Or.inr hout_le1), fun u huP huT hu9 _ _ _ => ?_⟩
           exfalso
           have hunes : u ≠ e.s := fun h => huT (h ▸ mis _ _)
           have hd4u : e.d4 u = 1 := by
             rcases e.htypes u huP with ⟨h4,_,h2⟩ | ⟨h4,_,h2⟩ | ⟨h4,_,h2⟩ | ⟨h4,_,h2⟩ | ⟨h4,_,h2⟩ <;> omega
           exact hex1 u (memr ⟨hunes, huP⟩) hd4u
lemma base_match_two_vbyv_noedge (e : P3Env) (R : Finset (Fin 7)) (A : Fin 7 -> (Finset (Fin 13)))
   {p q : Fin 13} (hpq : p ≠ q)
   (hRsub : ∀ c ∈ R, A c ⊆ {p, q})
   (hnotS : ∀ c ∈ R, ∀ v ∈ A c, v ∉ e.S c)
   (hno_edge : ({p, q} : (Finset (Fin 13))) ∉ e.L.filter fun x => x.card = 2)
   (hhall_p : ∀ U ⊆ R.filter (fun c => p ∈ A c),
     U.card <= (U.biUnion fun c =>
       ((e.L.filter fun x => x.card = 2 /\ p ∈ x).biUnion fun x => x.erase p) \ e.S c).card)
   (hhall_q : ∀ (fp : Fin 7 -> Fin 13),
     (∀ c1 ∈ R.filter (fun c => p ∈ A c), ∀ c2 ∈ R.filter (fun c => p ∈ A c), fp c1 = fp c2 -> c1 = c2) ->
     ∀ U ⊆ R.filter (fun c => q ∈ A c),
     U.card <= (U.biUnion fun c =>
       ((((e.L.filter fun x => x.card = 2 /\ q ∈ x).biUnion fun x => x.erase q) \ e.S c) \
         (if p ∈ A c then {fp c} else ∅))).card) :
   ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
     (∀ c, N_base c ⊆ e.L.filter fun x => x.card = 2) /\
     (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
     (∀ c, ∀ x ∈ N_base c, Disjoint x (e.S c)) /\
     (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
     (∀ c, c ∉ R -> N_base c = ∅) /\
     (∀ c ∈ R, ∀ v ∈ A c, ∃ x ∈ N_base c, v ∈ x) := by
 let Cp := R.filter fun c => p ∈ A c
 let Cq := R.filter fun c => q ∈ A c
 let N2p := (e.L.filter fun x => x.card = 2 /\ p ∈ x).biUnion fun x => x.erase p
 let N2q := (e.L.filter fun x => x.card = 2 /\ q ∈ x).biUnion fun x => x.erase q
 let Xp : ↑Cp -> (Finset (Fin 13)) := fun c => N2p \ e.S c.1
 have hhp' : ∀ U : Finset ↑Cp, U.card <= (U.biUnion Xp).card := fun U => by
   have h1 := hhall_p (U.image Subtype.val) (fun c hc => by obtain ⟨x, _, rfl⟩ := mem_image.mp hc; exact x.2)
   rw [card_image_of_injective _ Subtype.val_injective] at h1
   have hbi : (U.image Subtype.val).biUnion (fun c => N2p \ e.S c) = U.biUnion Xp := by
     ext y; simp only [mem_biUnion, mem_image, Xp]; constructor
     · rintro ⟨_, ⟨x, hx, rfl⟩, hy⟩; exact ⟨x, hx, hy⟩
     · rintro ⟨x, hx, hy⟩; exact ⟨x.1, ⟨x, hx, rfl⟩, hy⟩
   rw [← hbi]; exact h1
 obtain ⟨fp0, hfp_inj, hfp_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective Xp).mp hhp'
 let fp : Fin 7 -> Fin 13 := fun c => if hc : c ∈ Cp then fp0 ⟨c, hc⟩ else p
 have hfp_inj' : ∀ c1 ∈ Cp, ∀ c2 ∈ Cp, fp c1 = fp c2 -> c1 = c2 := fun c1 h1 c2 h2 hEq => by
   simp only [fp, dif_pos h1, dif_pos h2] at hEq
   exact congrArg Subtype.val (hfp_inj hEq)
 let Yq : ↑Cq -> (Finset (Fin 13)) := fun c => (N2q \ e.S c.1) \ (if p ∈ A c.1 then {fp c.1} else ∅)
 have hhq' : ∀ U : Finset ↑Cq, U.card <= (U.biUnion Yq).card := fun U => by
   have h1 := hhall_q fp hfp_inj' (U.image Subtype.val) (fun c hc => by obtain ⟨x, _, rfl⟩ := mem_image.mp hc; exact x.2)
   rw [card_image_of_injective _ Subtype.val_injective] at h1
   have hbi : (U.image Subtype.val).biUnion (fun c => (N2q \ e.S c) \ (if p ∈ A c then {fp c} else ∅)) = U.biUnion Yq := by
     ext y; simp only [mem_biUnion, mem_image, Yq]; constructor
     · rintro ⟨_, ⟨x, hx, rfl⟩, hy⟩; exact ⟨x, hx, hy⟩
     · rintro ⟨x, hx, hy⟩; exact ⟨x.1, ⟨x, hx, rfl⟩, hy⟩
   rw [← hbi]; exact h1
 obtain ⟨fq0, hfq_inj, hfq_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective Yq).mp hhq'
 let Ep : Fin 7 -> Finset (Finset (Fin 13)) := fun c => if hc : c ∈ Cp then {{p, fp0 ⟨c, hc⟩}} else ∅
 let Eq_ : Fin 7 -> Finset (Finset (Fin 13)) := fun c => if hc : c ∈ Cq then {{q, fq0 ⟨c, hc⟩}} else ∅
 let N_base : Fin 7 -> Finset (Finset (Fin 13)) := fun c => Ep c ∪ Eq_ c
 have hpe_ok : ∀ (c : Fin 7) (hc : c ∈ Cp), ({p, fp0 ⟨c, hc⟩} : (Finset (Fin 13))) ∈ e.L /\
     ({p, fp0 ⟨c, hc⟩} : (Finset (Fin 13))).card = 2 /\ fp0 ⟨c, hc⟩ ≠ p /\ fp0 ⟨c, hc⟩ ≠ q /\
     Disjoint ({p, fp0 ⟨c, hc⟩} : (Finset (Fin 13))) (e.S c) := fun c hc => by
   have hX := msdp (hfp_mem ⟨c, hc⟩)
   obtain ⟨hL2, hcard2, hne⟩ := edge_of_N2 e.L e.hlin hX.1
   have hneq : fp0 ⟨c, hc⟩ ≠ q := fun hEq => hno_edge (mfr ⟨hEq ▸ hL2, hEq ▸ hcard2⟩)
   refine ⟨hL2, hcard2, hne, hneq, dlp fun u hu huS => ?_⟩
   rcases mimp hu with rfl | hu'
   · exact hnotS c (mfp hc).1 u (mfp hc).2 huS
   · rw [msmp hu'] at huS; exact hX.2 huS
 have hqe_ok : ∀ (c : Fin 7) (hc : c ∈ Cq), ({q, fq0 ⟨c, hc⟩} : (Finset (Fin 13))) ∈ e.L /\
     ({q, fq0 ⟨c, hc⟩} : (Finset (Fin 13))).card = 2 /\ fq0 ⟨c, hc⟩ ≠ q /\ fq0 ⟨c, hc⟩ ≠ p /\
     Disjoint ({q, fq0 ⟨c, hc⟩} : (Finset (Fin 13))) (e.S c) := fun c hc => by
   have hY := msdp (hfq_mem ⟨c, hc⟩)
   have hX := msdp hY.1
   obtain ⟨hL2, hcard2, hne⟩ := edge_of_N2 e.L e.hlin hX.1
   have hnep : fq0 ⟨c, hc⟩ ≠ p := fun hEq => hno_edge (pair_comm q p ▸ mfr ⟨hEq ▸ hL2, hEq ▸ hcard2⟩)
   refine ⟨hL2, hcard2, hne, hnep, dlp fun u hu huS => ?_⟩
   rcases mimp hu with rfl | hu'
   · exact hnotS c (mfp hc).1 u (mfp hc).2 huS
   · rw [msmp hu'] at huS; exact hX.2 huS
 have hpq_ne_edge : ∀ (c1 : Fin 7) (h1 : c1 ∈ Cp) (c2 : Fin 7) (h2 : c2 ∈ Cq),
     ({p, fp0 ⟨c1, h1⟩} : (Finset (Fin 13))) ≠ {q, fq0 ⟨c2, h2⟩} := fun c1 h1 c2 h2 hEq => by
   have hp_in : p ∈ ({q, fq0 ⟨c2, h2⟩} : (Finset (Fin 13))) := hEq ▸ mis _ _
   rcases mimp hp_in with h | h
   · exact hpq h
   · exact (hqe_ok c2 h2).2.2.2.1 (msmp h).symm
 refine ⟨N_base, ?_, ?_, ?_, ?_, ?_, ?_⟩
 · intro c x hx; rcases mump hx with h1 | h2
   · dsimp only [Ep] at h1; split_ifs at h1 with hc
     · rw [msmp h1]; exact mfr ⟨(hpe_ok c hc).1, (hpe_ok c hc).2.1⟩
     · exact absurd h1 (nme x)
   · dsimp only [Eq_] at h2; split_ifs at h2 with hc
     · rw [msmp h2]; exact mfr ⟨(hqe_ok c hc).1, (hqe_ok c hc).2.1⟩
     · exact absurd h2 (nme x)
 · intro c e₁ he₁ e₂ he₂ hne
   rcases mump he₁ with h1 | h1 <;> rcases mump he₂ with h2 | h2
   · dsimp only [Ep] at h1 h2; split_ifs at h1 h2 with hc
     · exact absurd ((msmp h1).trans (msmp h2).symm) hne
     · exact absurd h1 (nme e₁)
   · dsimp only [Ep] at h1; dsimp only [Eq_] at h2; split_ifs at h1 with hcp <;> split_ifs at h2 with hcq
     · rw [msmp h1, msmp h2]
       have hfp_ne : fq0 ⟨c, hcq⟩ ≠ fp0 ⟨c, hcp⟩ := fun hEq => by
         have hnot := (msdp (hfq_mem ⟨c, hcq⟩)).2
         rw [if_pos (mfp hcp).2] at hnot
         exact hnot (mem_singleton.mpr (by simp only [fp, dif_pos hcp]; exact hEq))
       refine dlp fun u hu1 hu2 => ?_
       rcases mimp hu1 with rfl | hu1' <;> rcases mimp hu2 with hq | hu2'
       · exact hpq hq
       · exact (hqe_ok c hcq).2.2.2.1 (msmp hu2').symm
       · exact (hpe_ok c hcp).2.2.2.1 ((msmp hu1').symm.trans hq)
       · exact hfp_ne ((msmp hu2').symm.trans (msmp hu1'))
     · exact absurd h2 (nme e₂)
     · exact absurd h1 (nme e₁)
     · exact absurd h1 (nme e₁)
   · dsimp only [Eq_] at h1; dsimp only [Ep] at h2; split_ifs at h1 with hcq <;> split_ifs at h2 with hcp
     · rw [msmp h1, msmp h2]
       have hfp_ne : fq0 ⟨c, hcq⟩ ≠ fp0 ⟨c, hcp⟩ := fun hEq => by
         have hnot := (msdp (hfq_mem ⟨c, hcq⟩)).2
         rw [if_pos (mfp hcp).2] at hnot
         exact hnot (mem_singleton.mpr (by simp only [fp, dif_pos hcp]; exact hEq))
       refine dlp fun u hu1 hu2 => ?_
       rcases mimp hu1 with rfl | hu1' <;> rcases mimp hu2 with hp | hu2'
       · exact hpq hp.symm
       · exact (hpe_ok c hcp).2.2.2.1 (msmp hu2').symm
       · exact (hqe_ok c hcq).2.2.2.1 ((msmp hu1').symm.trans hp)
       · exact hfp_ne ((msmp hu1').symm.trans (msmp hu2'))
     · exact absurd h2 (nme e₂)
     · exact absurd h1 (nme e₁)
     · exact absurd h1 (nme e₁)
   · dsimp only [Eq_] at h1 h2; split_ifs at h1 h2 with hc
     · exact absurd ((msmp h1).trans (msmp h2).symm) hne
     · exact absurd h1 (nme e₁)
 · intro c x hx; rcases mump hx with h1 | h2
   · dsimp only [Ep] at h1; split_ifs at h1 with hc
     · rw [msmp h1]; exact (hpe_ok c hc).2.2.2.2
     · exact absurd h1 (nme x)
   · dsimp only [Eq_] at h2; split_ifs at h2 with hc
     · rw [msmp h2]; exact (hqe_ok c hc).2.2.2.2
     · exact absurd h2 (nme x)
 · intro c1 c2 hne; refine dlp fun x hx1 hx2 => ?_
   rcases mump hx1 with h1 | h1 <;> rcases mump hx2 with h2 | h2
   · dsimp only [Ep] at h1 h2; split_ifs at h1 with hc1 <;> split_ifs at h2 with hc2
     · have hEq := (msmp h1).symm.trans (msmp h2)
       have hmem : fp0 ⟨c1, hc1⟩ ∈ ({p, fp0 ⟨c2, hc2⟩} : (Finset (Fin 13))) := hEq ▸ mim (mss _)
       rcases mimp hmem with h | h
       · exact (hpe_ok c1 hc1).2.2.1 h
       · exact hne (congrArg Subtype.val (hfp_inj (msmp h)))
     · exact nme x h2
     · exact nme x h1
     · exact nme x h1
   · dsimp only [Ep] at h1; dsimp only [Eq_] at h2; split_ifs at h1 with hc1 <;> split_ifs at h2 with hc2
     · exact hpq_ne_edge c1 hc1 c2 hc2 ((msmp h1).symm.trans (msmp h2))
     · exact nme x h2
     · exact nme x h1
     · exact nme x h1
   · dsimp only [Eq_] at h1; dsimp only [Ep] at h2; split_ifs at h1 with hc1 <;> split_ifs at h2 with hc2
     · exact hpq_ne_edge c2 hc2 c1 hc1 ((msmp h2).symm.trans (msmp h1))
     · exact nme x h2
     · exact nme x h1
     · exact nme x h1
   · dsimp only [Eq_] at h1 h2; split_ifs at h1 with hc1 <;> split_ifs at h2 with hc2
     · have hEq := (msmp h1).symm.trans (msmp h2)
       have hmem : fq0 ⟨c1, hc1⟩ ∈ ({q, fq0 ⟨c2, hc2⟩} : (Finset (Fin 13))) := hEq ▸ mim (mss _)
       rcases mimp hmem with h | h
       · exact (hqe_ok c1 hc1).2.2.1 h
       · exact hne (congrArg Subtype.val (hfq_inj (msmp h)))
     · exact nme x h2
     · exact nme x h1
     · exact nme x h1
 · intro c hc; dsimp only [N_base, Ep, Eq_]
   rw [dif_neg (fun h => hc (mfp h).1), dif_neg (fun h => hc (mfp h).1), empty_union]
 · intro c hc v hv
   rcases mimp (hRsub c hc hv) with rfl | hv'
   · have hcCp : c ∈ Cp := mfr ⟨hc, hv⟩
     exact ⟨{v, fp0 ⟨c, hcCp⟩}, mul_ _ (by dsimp only [Ep]; rw [dif_pos hcCp]; exact mss _), mis _ _⟩
   · rw [msmp hv'] at hv ⊢
     have hcCq : c ∈ Cq := mfr ⟨hc, hv⟩
     exact ⟨{q, fq0 ⟨c, hcCq⟩}, mur_ _ (by dsimp only [Eq_]; rw [dif_pos hcCq]; exact mss _), mis _ _⟩
lemma avail_pos_of_d2_s_12 (e : P3Env) (hs12 : e.d2 e.s = 12) :
   (∀ c : Fin 7, e.s ∉ e.S c) /\
   (∀ v : Fin 13, v ≠ e.s -> ∀ c : Fin 7, v ∉ e.S c -> 1 <= e.avail v c) := by
 have hs0 : e.d4 e.s = 0 /\ e.d3 e.s = 0 := by
   rcases e.htypes e.s e.hsP with ⟨h4,h3,_⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ <;> omega
 have hs_out : ∀ c : Fin 7, e.s ∉ e.S c := fun c hS => by
   have := cp_r ⟨c, mfr (p := fun c : Fin 7 => e.s ∈ e.S c) ⟨mem_univ c, hS⟩⟩
   rw [e.hinS_eq e.s] at this; omega
 refine ⟨hs_out, fun v hne c hvS => ?_⟩
 obtain ⟨b, hbL, hsb, hvb⟩ := e.hcov e.s v hne.symm
 have hb2 : b.card = 2 := by
   have hge2 := e.hsize b hbL; have hle4 := e.hb4 b hbL
   by_contra hne2
   rcases (by omega : b.card = 3 \/ b.card = 4) with h3 | h4
   · have := cp_r ⟨b, mfr (p := fun x => x.card = 3 /\ e.s ∈ x) ⟨hbL, h3, hsb⟩⟩; change 0 < e.d3 e.s at this; omega
   · have := cp_r ⟨b, mfr (p := fun x => x.card = 4 /\ e.s ∈ x) ⟨hbL, h4, hsb⟩⟩; change 0 < e.d4 e.s at this; omega
 have hbeq : b = {e.s, v} := (eoscl (isub hsb (ssir hvb))
   (by rw [hb2, cpair hne.symm])).symm
 have hdisj : Disjoint b (e.S c) := by
   rw [hbeq]; exact dlp fun x hx => by
     rcases mimp hx with rfl | hx'
     · exact hs_out c
     · rw [msmp hx']; exact hvS
 exact cp_r ⟨b, mfr ⟨mfr ⟨hbL, hb2, hvb⟩, hdisj⟩⟩
private lemma ex_ub_common (e : P3Env) (T : (Finset (Fin 13))) (hsT : e.s ∈ T)
   (U : Finset (Fin 7)) (hU_sub : ∀ c ∈ U, 6 <= e.w c /\ e.w c <= 11) :
   let needT := fun v : Fin 13 => if v ∈ T then e.d2 v - 6 else e.d2 v - 5
   let avail1 := fun (v : Fin 13) (c : Fin 7) => if e.w c <= 11 then e.avail v c else 0
   let ex := fun v : Fin 13 => needT v - (univ.filter fun c : Fin 7 => c ∉ U /\ 1 <= avail1 v c).card
   let U1 := U.filter fun c => 9 <= e.w c
   let U2 := U.filter fun c => e.w c <= 8
   let M3 := univ.filter fun c : Fin 7 => 3 <= e.m c
   let w12 := univ.filter fun c : Fin 7 => 12 <= e.w c
   let Lg := univ.filter fun c : Fin 7 => e.w c <= 4
   let outLe8 := (univ.filter fun c : Fin 7 => e.w c <= 8) \ U2
   let remM3 := (M3 \ U1) \ w12
   (∀ v ∈ e.P, ex v <= U.card) /\
   (U1.card + U2.card = U.card) /\
   (U1.card + w12.card <= M3.card) /\
   (M3.card + Lg.card <= 7) /\
   (M3.card + w12.card + 1 <= Lg.card) /\
   (outLe8.card + M3.card + U2.card = 7) /\
   (remM3.card = M3.card - U1.card - w12.card) /\
   (∀ v ∈ e.P,
     ex v <= needT v - (outLe8.card - (e.d4 v + e.d3 v) - (if e.d2 v <= 8 then 1 else 0))) /\
   (∀ v ∈ e.P, ex v <= needT v - (Lg.card - (e.d4 v + e.d3 v))) /\
   (e.d2 e.s = 12 -> ∀ v ∈ e.P,
     ex v <= needT v - (outLe8.card + remM3.card - (e.d4 v + e.d3 v - (if v ≠ e.s /\ 1 <= w12.card then 1 else 0)))) /\
   (∀ v ∈ e.P, e.d2 v = 10 -> ex v <= needT v - (outLe8.card + remM3.card - (e.d4 v + e.d3 v) - 1)) /\
   (∀ v ∈ e.P, e.d2 v = 9 ->
     ex v <= needT v - outLe8.card \/
     ex v <= needT v - (outLe8.card + remM3.card - 1) \/
     (Lg.card + 1 <= outLe8.card /\ ex v <= needT v - (outLe8.card - 1))) /\
   (∀ v ∈ e.P, e.d2 v = 8 ->
     ex v <= needT v - (outLe8.card + remM3.card - (e.d4 v + e.d3 v) - max 1 remM3.card)) := by
 intro needT avail1 ex U1 U2 M3 w12 Lg outLe8 remM3
 have hU_split : U1.card + U2.card = U.card := by
   have hu : U = U1 ∪ U2 := by
     ext c; simp only [U1, U2, mem_union, mem_filter]
     constructor
     · intro hc; by_cases h9 : 9 <= e.w c; exact Or.inl ⟨hc, h9⟩; exact Or.inr ⟨hc, by omega⟩
     · rintro (⟨hc,_⟩ | ⟨hc,_⟩) <;> exact hc
   have hd : Disjoint U1 U2 := dlp fun c h1 h2 => by have := (mfp h1).2; have := (mfp h2).2; omega
   rw [hu, cuod hd]
 have hU1_w12 : U1.card + w12.card <= M3.card := by
   have hd : Disjoint U1 w12 := dlp fun c h1 h2 => by have := (hU_sub c (mfp h1).1).2; have := (mfp h2).2; omega
   have hsub : U1 ∪ w12 ⊆ M3 := fun c hc => by
     refine mfr ⟨mem_univ c, ?_⟩
     rcases mump hc with h1 | h2
     · exact (m_equivs (e.ha_le2 c) (e.hw_eq c) (e.hw_ge3 c)).2.2.2.2.1.mpr (mfp h1).2
     · exact (m_equivs (e.ha_le2 c) (e.hw_eq c) (e.hw_ge3 c)).2.2.2.2.1.mpr (by have := (mfp h2).2; omega)
   rw [← cuod hd]; exact clc hsub
 have hd_M3_Lg : Disjoint M3 Lg := dlp fun c h1 h2 => by
   have := (mfp h1).2; have := (m_equivs (e.ha_le2 c) (e.hw_eq c) (e.hw_ge3 c)).2.2.1.mpr (mfp h2).2
   dsimp only [P3Env.m] at *; omega
 have hM3_Lg_le7 : M3.card + Lg.card <= 7 := by
   rw [← cuod hd_M3_Lg]; exact (clc (suniv _)).trans (by rw [cuniv, cfin])
 have hLg_ge : M3.card + w12.card + 1 <= Lg.card := by
   have hsum := e.hsum_m; have h13 := e.hL3_hi
   have hw12_sub : w12 ⊆ M3 := fun c hc =>
     mfr ⟨mem_univ c, (m_equivs (e.ha_le2 c) (e.hw_eq c) (e.hw_ge3 c)).2.2.2.2.1.mpr (by have := (mfp hc).2; omega)⟩
   have hpart : ∑ c : Fin 7, e.m c = (∑ c ∈ M3, e.m c) + (∑ c ∈ Lg, e.m c) + ∑ c ∈ (univ \ (M3 ∪ Lg)), e.m c := by
     rw [← sum_union hd_M3_Lg, ← sum_union disjoint_sdiff]
     congr 1; ext c; simp [M3, Lg]
   have h1 : 3 * M3.card + w12.card <= ∑ c ∈ M3, e.m c := by
     have hspM : M3 = (M3 \ w12) ∪ w12 := (sdiff_union_of_subset hw12_sub).symm
     have hdjM : Disjoint (M3 \ w12) w12 := sdiff_disjoint
     have hcM := card_sdiff_add_card_eq_card hw12_sub
     conv_rhs => rw [hspM, sum_union hdjM]
     have ha : 3 * (M3 \ w12).card <= ∑ c ∈ M3 \ w12, e.m c :=
       (by simp [mul_comm] : 3 * (M3 \ w12).card = ∑ _c ∈ M3 \ w12, 3).trans_le
         (sls fun c hc => (mfp (msdp hc).1).2)
     have hb : 4 * w12.card <= ∑ c ∈ w12, e.m c :=
       (by simp [mul_comm] : 4 * w12.card = ∑ _c ∈ w12, 4).trans_le
         (sls fun c hc => (m_equivs (e.ha_le2 c) (e.hw_eq c) (e.hw_ge3 c)).2.2.2.2.2.mpr (mfp hc).2)
     omega
   have h2 : Lg.card <= ∑ c ∈ Lg, e.m c :=
     (by simp : Lg.card = ∑ _c ∈ Lg, 1).trans_le (sls fun c _ => e.hm_ge1 c)
   have hcomp : (univ \ (M3 ∪ Lg)).card = 7 - M3.card - Lg.card := by
     rw [csds (suniv _), cuod hd_M3_Lg, cuniv, cfin]; omega
   have h3 : 2 * (7 - M3.card - Lg.card) <= ∑ c ∈ univ \ (M3 ∪ Lg), e.m c := by
     calc 2 * (7 - M3.card - Lg.card) = ∑ _c ∈ univ \ (M3 ∪ Lg), 2 := by simp [hcomp, mul_comm]
       _ <= _ := sls fun c hc => by
           have hnot : c ∉ M3 ∪ Lg := (msdp hc).2
           have hgt4 : 5 <= e.w c := by by_contra h; exact hnot (mur_ _ (mfr ⟨mem_univ c, by omega⟩))
           have h6 : 6 <= e.w c := by have := (m_equivs (e.ha_le2 c) (e.hw_eq c) (e.hw_ge3 c)).1; omega
           exact (m_equivs (e.ha_le2 c) (e.hw_eq c) (e.hw_ge3 c)).2.2.2.1.mpr h6
   omega
 have hremM3_eq : remM3.card = M3.card - U1.card - w12.card := by
   have hU1_sub : U1 ⊆ M3 := fun c hc =>
     mfr ⟨mem_univ c, (m_equivs (e.ha_le2 c) (e.hw_eq c) (e.hw_ge3 c)).2.2.2.2.1.mpr (mfp hc).2⟩
   have hw12_sub : w12 ⊆ M3 \ U1 := fun c hc =>
     msdr ⟨mfr ⟨mem_univ c, (m_equivs (e.ha_le2 c) (e.hw_eq c) (e.hw_ge3 c)).2.2.2.2.1.mpr (by have := (mfp hc).2; omega)⟩,
       fun hcU1 => by have := (hU_sub c (mfp hcU1).1).2; have := (mfp hc).2; omega⟩
   have h1 := card_sdiff_add_card_eq_card hU1_sub
   have h2 := card_sdiff_add_card_eq_card hw12_sub
   change remM3.card + w12.card = (M3 \ U1).card at h2; omega
 have houtLe8_eq : outLe8.card + M3.card + U2.card = 7 := by
   have hU2_sub : U2 ⊆ univ.filter fun c : Fin 7 => e.w c <= 8 := fun c hc => mfr ⟨mem_univ c, (mfp hc).2⟩
   have hsd := card_sdiff_add_card_eq_card hU2_sub
   have hpart : (univ.filter fun c : Fin 7 => e.w c <= 8).card + M3.card = 7 := by
     have hu : (univ : Finset (Fin 7)) = (univ.filter fun c : Fin 7 => e.w c <= 8) ∪ M3 := by
       ext c; simp only [M3, mem_union, mem_filter, mem_univ, true_and]
       have hm := (m_equivs (e.ha_le2 c) (e.hw_eq c) (e.hw_ge3 c)).2.2.2.2.1
       by_cases h8 : e.w c <= 8; exact ⟨fun _ => Or.inl h8, fun _ => trivial⟩
       exact ⟨fun _ => Or.inr (hm.mpr (by omega)), fun _ => trivial⟩
     have hd : Disjoint (univ.filter fun c : Fin 7 => e.w c <= 8) M3 := dlp fun c h1 h2 => by
       have := (mfp h1).2; have := (m_equivs (e.ha_le2 c) (e.hw_eq c) (e.hw_ge3 c)).2.2.2.2.1.mp (mfp h2).2; omega
     have hc := congrArg Finset.card hu; rw [cuod hd, cuniv, cfin] at hc; exact hc.symm
   change outLe8.card + U2.card = (univ.filter fun c : Fin 7 => e.w c <= 8).card at hsd
   omega
 have hex_le_U : ∀ v ∈ e.P, ex v <= U.card := fun v hvP => by
   have hnl : needT v <= (univ.filter fun c : Fin 7 => 1 <= avail1 v c).card := by
     have h1 := e.hneed_le v hvP
     have hnt : needT v <= e.need v := by
       dsimp only [needT, P3Env.need]; by_cases h1' : v ∈ T
       · rw [if_pos h1']; by_cases h2' : v = e.s <;> simp [h2'] <;> try omega
       · rw [if_neg h1']; have h2' : v ≠ e.s := fun h => h1' (h ▸ hsT); rw [if_neg h2']
     have hsub : (univ.filter fun c : Fin 7 => 1 <= e.avail v c /\ e.w c <= 11) ⊆
         univ.filter fun c : Fin 7 => 1 <= avail1 v c := fun c hc => by
       refine mfr ⟨mem_univ c, ?_⟩; dsimp only [avail1]; rw [if_pos (mfp hc).2.2]; exact (mfp hc).2.1
     have hle11 : e.need v <= (univ.filter fun c : Fin 7 => 1 <= e.avail v c /\ e.w c <= 11).card := by
       have hno12 : ∀ c : Fin 7, 12 <= e.w c -> e.avail v c = 0 := fun c hw12 => by
         by_cases hvS : v ∈ e.S c
         · rw [P3Env.avail, card_eq_zero, eq_empty_iff_forall_notMem]
           intro x hx; exact dl_p (mfp hx).2 (mfp (mfp hx).1).2.2 hvS
         · have := avail_le_12_sub_w e v c hvS; omega
       have heq : (univ.filter fun c : Fin 7 => 1 <= e.avail v c) =
           univ.filter fun c : Fin 7 => 1 <= e.avail v c /\ e.w c <= 11 := by
         ext c; simp only [mem_filter, mem_univ, true_and]
         exact ⟨fun h => ⟨h, by by_contra hgt; have := hno12 c (by omega); omega⟩, fun h => h.1⟩
       rw [← heq]; exact h1
     exact hnt.trans (hle11.trans (clc hsub))
   have hsplit : (univ.filter fun c : Fin 7 => 1 <= avail1 v c).card =
       (univ.filter fun c : Fin 7 => c ∉ U /\ 1 <= avail1 v c).card +
       (U.filter fun c => 1 <= avail1 v c).card := by
     have hu : (univ.filter fun c : Fin 7 => 1 <= avail1 v c) =
         (univ.filter fun c : Fin 7 => c ∉ U /\ 1 <= avail1 v c) ∪ (U.filter fun c => 1 <= avail1 v c) := by
       ext c; simp only [mem_union, mem_filter, mem_univ, true_and]; by_cases hcU : c ∈ U <;> simp [hcU]
     have hd : Disjoint (univ.filter fun c : Fin 7 => c ∉ U /\ 1 <= avail1 v c) (U.filter fun c => 1 <= avail1 v c) :=
       dlp fun c h1 h2 => (mfp h1).2.1 (mfp h2).1
     rw [hu, cuod hd]
   have hleU : (U.filter fun c => 1 <= avail1 v c).card <= U.card := clc (fsub _ _)
   dsimp only [ex]; omega
 have hex_outLe8 : ∀ v ∈ e.P, ex v <= needT v - (outLe8.card - (outLe8.filter fun c => v ∈ e.S c).card -
     (if e.d2 v <= 8 then 1 else 0)) := fun v hvP => by
   let Z8 := outLe8.filter fun c => v ∉ e.S c /\ e.avail v c = 0
   have hZ8_le : Z8.card <= (if e.d2 v <= 8 then 1 else 0) := by
     by_cases hd8 : e.d2 v <= 8
     · rw [if_pos hd8]; by_contra hgt
       obtain ⟨c1, hc1⟩ := cp_p (by omega : 0 < Z8.card)
       obtain ⟨c2, hc2⟩ := cp_p (by rw [ceom hc1]; omega : 0 < (Z8.erase c1).card)
       have hne := (memp hc2).1.symm
       have hc2Z := mme hc2
       have hm1 : e.m c1 <= 2 := by
         have hw := (mfp (msdp (mfp hc1).1).1).2
         by_contra hgt
         have := (m_equivs (e.ha_le2 c1) (e.hw_eq c1) (e.hw_ge3 c1)).2.2.2.2.1.mp (by dsimp only [P3Env.m] at hgt ⊢; omega)
         omega
       have hm2 : e.m c2 <= 2 := by
         have hw := (mfp (msdp (mfp hc2Z).1).1).2
         by_contra hgt
         have := (m_equivs (e.ha_le2 c2) (e.hw_eq c2) (e.hw_ge3 c2)).2.2.2.2.1.mp (by dsimp only [P3Env.m] at hgt ⊢; omega)
         omega
       have hp := e.hzero_pair v c1 c2 hne (mfp hc1).2.1 (mfp hc2Z).2.1 (mfp hc1).2.2 (mfp hc2Z).2.2
       have h7 : 7 <= e.d2 v := (mfp hvP).2; nlinarith
     · rw [if_neg hd8, Nat.le_zero, card_eq_zero, eq_empty_iff_forall_notMem]; intro c hc
       have hw8 := (mfp (msdp (mfp hc).1).1).2
       have hw := e.hzero_w v c (mfp hc).2.1 (mfp hc).2.2; omega
   have hsub : outLe8 \ ((outLe8.filter fun c => v ∈ e.S c) ∪ Z8) ⊆
       univ.filter fun c : Fin 7 => c ∉ U /\ 1 <= avail1 v c := fun c hc => by
     obtain ⟨hc8, hnot⟩ := msdp hc
     have hwc8 := (mfp (msdp hc8).1).2
     have hcnU : c ∉ U := fun hcU => (msdp hc8).2 (mfr ⟨hcU, hwc8⟩)
     have hvS : v ∉ e.S c := fun hS => hnot (mul_ _ (mfr ⟨hc8, hS⟩))
     have havpos : 1 <= e.avail v c := by
       by_contra h0; exact hnot (mur_ _ (mfr ⟨hc8, hvS, by omega⟩))
     refine mfr ⟨mem_univ c, hcnU, ?_⟩; dsimp only [avail1]; rw [if_pos (by omega)]; exact havpos
   have hsd : outLe8.card - (outLe8.filter fun c => v ∈ e.S c).card - Z8.card <=
       (outLe8 \ ((outLe8.filter fun c => v ∈ e.S c) ∪ Z8)).card := by
     have h1 := csdi outLe8 ((outLe8.filter fun c => v ∈ e.S c) ∪ Z8)
     have h2 := cul (outLe8.filter fun c => v ∈ e.S c) Z8
     have h3 : (outLe8 ∩ ((outLe8.filter fun c => v ∈ e.S c) ∪ Z8)).card <=
         ((outLe8.filter fun c => v ∈ e.S c) ∪ Z8).card := clc inter_subset_right
     omega
   have := clc hsub; dsimp only [ex]; omega
 have hinS_le : ∀ (A : Finset (Fin 7)) (v : Fin 13), (A.filter fun c => v ∈ e.S c).card <= e.d4 v + e.d3 v := fun A v => by
   rw [← e.hinS_eq v]; exact clc fun c hc => mfr ⟨mem_univ c, (mfp hc).2⟩
 have hex_outLe8' : ∀ v ∈ e.P, ex v <= needT v - (outLe8.card - (e.d4 v + e.d3 v) - (if e.d2 v <= 8 then 1 else 0)) :=
   fun v hvP => (hex_outLe8 v hvP).trans (Nat.sub_le_sub_left (Nat.sub_le_sub_right (Nat.sub_le_sub_left (hinS_le outLe8 v) _) _) _)
 have hex_Lg' : ∀ v ∈ e.P, ex v <= needT v - (Lg.card - (e.d4 v + e.d3 v)) := fun v hvP => by
   have hsub : Lg \ (Lg.filter fun c => v ∈ e.S c) ⊆ univ.filter fun c : Fin 7 => c ∉ U /\ 1 <= avail1 v c := fun c hc => by
     obtain ⟨hcL, hnot⟩ := msdp hc
     have hwc4 := (mfp hcL).2
     have hcnU : c ∉ U := fun hcU => by have := (hU_sub c hcU).1; omega
     have hvS : v ∉ e.S c := fun hS => hnot (mfr ⟨hcL, hS⟩)
     have hav := avail_L2_ge_sub_card e.L e.hlin v (e.S c) hvS
     change e.d2 v - (e.S c).card <= e.avail v c at hav; rw [← e.hw_def c] at hav
     have h7 : 7 <= e.d2 v := (mfp hvP).2
     refine mfr ⟨mem_univ c, hcnU, ?_⟩; dsimp only [avail1]; rw [if_pos (by omega)]; omega
   have h1 := csds (fsub (fun c => v ∈ e.S c) Lg)
   have h2 := clc hsub; have h3 := hinS_le Lg v; dsimp only [ex]; omega
 let outAll := outLe8 ∪ remM3
 have hdj_out : Disjoint outLe8 remM3 := dlp fun c h1 h2 => by
   have hw8 := (mfp (msdp h1).1).2
   have hm3 := (mfp (msdp (msdp h2).1).1).2
   have := (m_equivs (e.ha_le2 c) (e.hw_eq c) (e.hw_ge3 c)).2.2.2.2.1.mp hm3; omega
 have houtAll_card : outAll.card = outLe8.card + remM3.card := cuod hdj_out
 have houtAll_prop : ∀ c ∈ outAll, c ∉ U /\ e.w c <= 11 := fun c hc => by
   rcases mump hc with h1 | h2
   · exact ⟨fun hcU => (msdp h1).2 (mfr ⟨hcU, (mfp (msdp h1).1).2⟩),
       by have := (mfp (msdp h1).1).2; omega⟩
   · have hm3 := (mfp (msdp (msdp h2).1).1).2
     have hw9 := (m_equivs (e.ha_le2 c) (e.hw_eq c) (e.hw_ge3 c)).2.2.2.2.1.mp hm3
     exact ⟨fun hcU => (msdp (msdp h2).1).2 (mfr ⟨hcU, hw9⟩),
       by by_contra hgt; exact (msdp h2).2 (mfr ⟨mem_univ c, by omega⟩)⟩
 have hex_outAll_gen : ∀ (v : Fin 13) (A : Finset (Fin 7)), A ⊆ outAll ->
     ex v <= needT v - (A.card - (A.filter fun c => v ∈ e.S c).card - (A.filter fun c => v ∉ e.S c /\ e.avail v c = 0).card) := fun v A hAsub => by
   let Z := A.filter fun c => v ∉ e.S c /\ e.avail v c = 0
   have hsub : A \ ((A.filter fun c => v ∈ e.S c) ∪ Z) ⊆ univ.filter fun c : Fin 7 => c ∉ U /\ 1 <= avail1 v c := fun c hc => by
     obtain ⟨hcA, hnot⟩ := msdp hc
     have ⟨hcnU, hwc11⟩ := houtAll_prop c (hAsub hcA)
     have hvS : v ∉ e.S c := fun hS => hnot (mul_ _ (mfr ⟨hcA, hS⟩))
     have hav : 1 <= e.avail v c := by by_contra h0; exact hnot (mur_ _ (mfr ⟨hcA, hvS, by omega⟩))
     refine mfr ⟨mem_univ c, hcnU, ?_⟩; dsimp only [avail1]; rw [if_pos hwc11]; exact hav
   have h1 := csdi A ((A.filter fun c => v ∈ e.S c) ∪ Z)
   have h2 := cul (A.filter fun c => v ∈ e.S c) Z
   have h3 : (A ∩ ((A.filter fun c => v ∈ e.S c) ∪ Z)).card <= ((A.filter fun c => v ∈ e.S c) ∪ Z).card := clc inter_subset_right
   have h4 := clc hsub; dsimp only [ex, Z] at *; omega
 have hex_s12 : e.d2 e.s = 12 -> ∀ v ∈ e.P,
     ex v <= needT v - (outLe8.card + remM3.card - (e.d4 v + e.d3 v - (if v ≠ e.s /\ 1 <= w12.card then 1 else 0))) := fun hs12 v _ => by
   have ⟨hs_out, hpos_ns⟩ := avail_pos_of_d2_s_12 e hs12
   have hZ0 : (outAll.filter fun c => v ∉ e.S c /\ e.avail v c = 0).card = 0 := by
     rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro c hc
     by_cases hvs : v = e.s
     · subst hvs; have hwc11 := (houtAll_prop c (mfp hc).1).2
       have hav := avail_L2_ge_sub_card e.L e.hlin e.s (e.S c) (hs_out c)
       change e.d2 e.s - (e.S c).card <= e.avail e.s c at hav; rw [← e.hw_def c] at hav
       have := (mfp hc).2.2; omega
     · have := hpos_ns v hvs c (mfp hc).2.1; have := (mfp hc).2.2; omega
   have hinS_bound : (outAll.filter fun c => v ∈ e.S c).card <= e.d4 v + e.d3 v - (if v ≠ e.s /\ 1 <= w12.card then 1 else 0) := by
     by_cases hcond : v ≠ e.s /\ 1 <= w12.card
     · rw [if_pos hcond]
       obtain ⟨c12, hc12⟩ := cp_p hcond.2
       have hS12_eq : e.S c12 = univ.erase e.s := eoscl
         (fun x hx => memr ⟨fun h => hs_out c12 (h ▸ hx), mem_univ x⟩)
         (by rw [ceom (mem_univ e.s), cuniv, cfin, ← e.hw_def c12]; exact (mfp hc12).2)
       have hvc12 : v ∈ e.S c12 := hS12_eq ▸ memr ⟨hcond.1, mem_univ v⟩
       have hc12_nout : c12 ∉ outAll := fun hc => by have := (houtAll_prop c12 hc).2; have := (mfp hc12).2; omega
       have hsub : insert c12 (outAll.filter fun c => v ∈ e.S c) ⊆ univ.filter fun c : Fin 7 => v ∈ e.S c :=
         isub (mfr ⟨mem_univ c12, hvc12⟩) (fun c hc => mfr ⟨mem_univ c, (mfp hc).2⟩)
       have hc := clc hsub
       rw [cinm (fun h => hc12_nout (mfp h).1), e.hinS_eq v] at hc; omega
     · rw [if_neg hcond, Nat.sub_zero]; exact hinS_le outAll v
   have h := hex_outAll_gen v outAll subset_rfl; rw [houtAll_card, hZ0] at h; omega
 have hex_d10 : ∀ v ∈ e.P, e.d2 v = 10 -> ex v <= needT v - (outLe8.card + remM3.card - (e.d4 v + e.d3 v) - 1) := fun v _ hd10 => by
   let Z := outAll.filter fun c => v ∉ e.S c /\ e.avail v c = 0
   have hZ1 : Z.card <= 1 := by
     by_contra hgt
     obtain ⟨c1, hc1⟩ := cp_p (by omega : 0 < Z.card)
     obtain ⟨c2, hc2⟩ := cp_p (by rw [ceom hc1]; omega : 0 < (Z.erase c1).card)
     have hne := (memp hc2).1.symm; have hc2Z := mme hc2
     have hm1 : e.m c1 <= 3 := by
       have h11 := (houtAll_prop c1 (mfp hc1).1).2
       by_contra h; have := (m_equivs (e.ha_le2 c1) (e.hw_eq c1) (e.hw_ge3 c1)).2.2.2.2.2.mp (by dsimp only [P3Env.m] at h ⊢; omega); omega
     have hm2 : e.m c2 <= 3 := by
       have h11 := (houtAll_prop c2 (mfp hc2Z).1).2
       by_contra h; have := (m_equivs (e.ha_le2 c2) (e.hw_eq c2) (e.hw_ge3 c2)).2.2.2.2.2.mp (by dsimp only [P3Env.m] at h ⊢; omega); omega
     have hp := e.hzero_pair v c1 c2 hne (mfp hc1).2.1 (mfp hc2Z).2.1 (mfp hc1).2.2 (mfp hc2Z).2.2
     nlinarith
   have h := hex_outAll_gen v outAll subset_rfl; have hi := hinS_le outAll v; rw [houtAll_card] at h
   dsimp only [Z] at hZ1; omega
 have hex_d9 : ∀ v ∈ e.P, e.d2 v = 9 ->
     ex v <= needT v - outLe8.card \/
     ex v <= needT v - (outLe8.card + remM3.card - 1) \/
     (Lg.card + 1 <= outLe8.card /\ ex v <= needT v - (outLe8.card - 1)) := fun v hvP hd9 => by
   have hd41 : e.d4 v = 1 /\ e.d3 v = 0 := by
     rcases e.htypes v hvP with ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨h4,h3,_⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ <;> omega
   by_cases h0 : (outLe8.filter fun c => v ∈ e.S c).card = 0
   · left; have h := hex_outLe8 v hvP; rw [h0, if_neg (by omega)] at h; omega
   · obtain ⟨c0, hc0⟩ := cp_p (by omega : 0 < (outLe8.filter fun c => v ∈ e.S c).card)
     by_cases hcL : c0 ∈ Lg
     · right; left
       have hwL4 : e.w c0 = 4 := by
         have hwc4 := (mfp hcL).2
         have h4_le : 4 <= e.w c0 := by
           have hvS := (mfp hc0).2
           rw [e.hS_def c0] at hvS; rw [e.hw_def c0, e.hS_def c0]
           obtain ⟨A, hA_filt, hvA⟩ := mbup hvS
           have hA4 : A.1.card = 4 := by
             have hA3_mem : A.1 ∈ e.L.filter fun b => 3 <= b.card := by rw [← e.hL3_def]; exact A.2
             have hge3 := (mfp hA3_mem).2; have hle4 := e.hb4 A.1 (mfp hA3_mem).1
             by_contra hne4
             have hA3 : A.1.card = 3 := by omega
             have := cp_r ⟨A.1, mfr (p := fun x => x.card = 3 /\ v ∈ x) ⟨(mfp hA3_mem).1, hA3, hvA⟩⟩
             change 0 < e.d3 v at this; omega
           have h1 := clc (sbum (u := fun B : ↑e.L3 => B.1) hA_filt); omega
         omega
       have hZ0 : (outAll.filter fun c => v ∉ e.S c /\ e.avail v c = 0).card = 0 := by
         rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro c hc
         have h11 := (houtAll_prop c (mfp hc).1).2
         have hw9 : 9 <= e.w c := by have := e.hzero_w v c (mfp hc).2.1 (mfp hc).2.2; omega
         have hbon := e.hbon_solo4 v c c0 (mfp hc).2.1 hw9 hwL4 (mfp hc0).2
         have := (mfp hc).2.2; omega
       have h := hex_outAll_gen v outAll subset_rfl; have hi := hinS_le outAll v
       rw [houtAll_card, hZ0] at h; omega
     · right; right
       have hLg_sub : Lg ⊆ outLe8 := fun c hc => msdr ⟨mfr ⟨mem_univ c, by have := (mfp hc).2; omega⟩,
         fun hcU2 => by have := (hU_sub c (mfp hcU2).1).1; have := (mfp hc).2; omega⟩
       have hsub : insert c0 Lg ⊆ outLe8 := isub (mfp hc0).1 hLg_sub
       have hc := clc hsub; rw [cinm hcL] at hc
       have h := hex_outLe8 v hvP; have hi := hinS_le outLe8 v; rw [if_neg (by omega)] at h
       exact ⟨by omega, by omega⟩
 have hex_d8 : ∀ v ∈ e.P, e.d2 v = 8 ->
     ex v <= needT v - (outLe8.card + remM3.card - (e.d4 v + e.d3 v) - max 1 remM3.card) := fun v _ hd8 => by
   let Z := outAll.filter fun c => v ∉ e.S c /\ e.avail v c = 0
   have hZ_le : Z.card <= max 1 remM3.card := by
     by_cases hZ8 : (Z.filter fun c => e.w c <= 8).card = 0
     · have hsub : Z ⊆ remM3 := fun c hc => by
         rcases mump (mfp hc).1 with h1 | h2
         · exfalso; have hmem : c ∈ Z.filter fun c => e.w c <= 8 := mfr ⟨hc, (mfp (msdp h1).1).2⟩
           rw [card_eq_zero.mp hZ8] at hmem; exact nme c hmem
         · exact h2
       exact (clc hsub).trans (le_max_right 1 remM3.card)
     · obtain ⟨c1, hc1⟩ := cp_p (by omega : 0 < (Z.filter fun c => e.w c <= 8).card)
       have hZ1 : Z.card <= 1 := by
         by_contra hgt
         obtain ⟨c2, hc2⟩ := cp_p (by rw [ceom (mfp hc1).1]; omega : 0 < (Z.erase c1).card)
         have hne := (memp hc2).1.symm; have hc2Z := mme hc2
         have hm1 : e.m c1 <= 2 := by
           have hw := (mfp hc1).2
           by_contra h; have := (m_equivs (e.ha_le2 c1) (e.hw_eq c1) (e.hw_ge3 c1)).2.2.2.2.1.mp (by dsimp only [P3Env.m] at h ⊢; omega); omega
         have hm2 : e.m c2 <= 3 := by
           have h11 := (houtAll_prop c2 (mfp hc2Z).1).2
           by_contra h; have := (m_equivs (e.ha_le2 c2) (e.hw_eq c2) (e.hw_ge3 c2)).2.2.2.2.2.mp (by dsimp only [P3Env.m] at h ⊢; omega); omega
         have hp := e.hzero_pair v c1 c2 hne (mfp (mfp hc1).1).2.1 (mfp hc2Z).2.1 (mfp (mfp hc1).1).2.2 (mfp hc2Z).2.2
         nlinarith
       exact hZ1.trans (le_max_left 1 remM3.card)
   have h := hex_outAll_gen v outAll subset_rfl; have hi := hinS_le outAll v; rw [houtAll_card] at h
   dsimp only [Z] at hZ_le; omega
 exact ⟨hex_le_U, hU_split, hU1_w12, hM3_Lg_le7, hLg_ge, houtLe8_eq, hremM3_eq,
   hex_outLe8', hex_Lg', hex_s12, hex_d10, hex_d9, hex_d8⟩
private def exUbV (U1 U2 w12 Lg outLe8 remM3 d2 d4 d3 n d2s : ℕ) : ℕ :=
 let b1 := min (U1 + U2) n
 let b2 := min b1 (n - (outLe8 - (d4 + d3) - (if d2 <= 8 then 1 else 0)))
 let b3 := min b2 (n - (Lg - (d4 + d3)))
 if d2s = 12 then
   if d2 = 12 then min b3 (n - (outLe8 + remM3 - (d4 + d3)))
   else min b3 (n - (outLe8 + remM3 - (d4 + d3 - w12)))
 else if d2 = 10 then min b3 (n - (outLe8 + remM3 - (d4 + d3) - 1))
 else if d2 = 9 then min b3 (n - (if outLe8 <= Lg then min outLe8 (outLe8 + remM3 - 1) else outLe8 - 1))
 else if d2 = 8 then min b3 (n - (outLe8 + remM3 - (d4 + d3) - max 1 remM3))
 else b3
private def vType5 : Fin 5 -> ℕ × ℕ × ℕ
 | ⟨0, _⟩ => (12, 0, 0) | ⟨1, _⟩ => (10, 0, 1) | ⟨2, _⟩ => (9, 1, 0) | ⟨3, _⟩ => (8, 0, 2) | ⟨4, _⟩ => (7, 1, 1)
private def vType3 : Fin 3 -> ℕ × ℕ × ℕ
 | ⟨0, _⟩ => (9, 1, 0) | ⟨1, _⟩ => (8, 0, 2) | ⟨2, _⟩ => (7, 1, 1)
private lemma checkHall2_spec :
   ∀ (M3 : Fin 4) (Lg : Fin 8) (w12 : Fin 2) (U1 : Fin 4) (is : Fin 5) (iy : Fin 3),
     2 <= Lg.1 -> U1.1 + w12.1 <= M3.1 -> M3.1 + Lg.1 <= 7 -> M3.1 + w12.1 + 1 <= Lg.1 ->
     let outLe8 := 7 - M3.1
     let remM3 := M3.1 - U1.1 - w12.1
     let (d2s, d4s, d3s) := vType5 is
     let (d2y, d4y, d3y) := vType3 iy
     let ns := d2s - 6
     let ny := if d2y = 7 then 1 else d2y - 5
     exUbV U1.1 0 w12.1 Lg.1 outLe8 remM3 d2s d4s d3s ns d2s +
     exUbV U1.1 0 w12.1 Lg.1 outLe8 remM3 d2y d4y d3y ny d2s <= U1.1 := by decide
private lemma checkHall3_m0 :
   ∀ (Lg : Fin 6) (U2 : Fin 6) (is : Fin 5) (ia : Fin 3) (ib : Fin 3),
     U2.1 <= 5 - Lg.1 ->
     let outLe8 := 7 - U2.1
     let (d2s, d4s, d3s) := vType5 is
     let (d2a, d4a, d3a) := vType3 ia
     let (d2b, d4b, d3b) := vType3 ib
     d2a <= d2s -> d2b <= d2s ->
     ((d2s = 9 /\ d2a = 9 /\ d2b = 9) ->
       exUbV 0 U2.1 0 (Lg.1 + 2) outLe8 0 9 1 0 3 9 +
       exUbV 0 U2.1 0 (Lg.1 + 2) outLe8 0 9 1 0 4 9 +
       exUbV 0 U2.1 0 (Lg.1 + 2) outLe8 0 9 1 0 4 9 <= 2 * U2.1) /\
     ((d2b = 9 -> d2s ≠ 7 -> d2a ≠ 7 -> 9 <= d2a) ->
       exUbV 0 U2.1 0 (Lg.1 + 2) outLe8 0 d2s d4s d3s (d2s - 6) d2s +
       exUbV 0 U2.1 0 (Lg.1 + 2) outLe8 0 d2a d4a d3a (d2a - 6) d2s +
       exUbV 0 U2.1 0 (Lg.1 + 2) outLe8 0 d2b d4b d3b (d2b - 5) d2s <= 2 * U2.1) := by decide
private lemma checkHall3_m1 :
   ∀ (Lg : Fin 5) (w12 : Fin 2) (U1 : Fin 2) (U2 : Fin 5) (is : Fin 5) (ia : Fin 3) (ib : Fin 3),
     U1.1 + w12.1 <= 1 -> w12.1 <= Lg.1 -> U2.1 <= 4 - Lg.1 ->
     let outLe8 := 6 - U2.1
     let remM3 := 1 - U1.1 - w12.1
     let (d2s, d4s, d3s) := vType5 is
     let (d2a, d4a, d3a) := vType3 ia
     let (d2b, d4b, d3b) := vType3 ib
     d2a <= d2s -> d2b <= d2s ->
     ((d2s = 9 /\ d2a = 9 /\ d2b = 9) ->
       exUbV U1.1 U2.1 w12.1 (Lg.1 + 2) outLe8 remM3 9 1 0 3 9 +
       exUbV U1.1 U2.1 w12.1 (Lg.1 + 2) outLe8 remM3 9 1 0 4 9 +
       exUbV U1.1 U2.1 w12.1 (Lg.1 + 2) outLe8 remM3 9 1 0 4 9 <= U1.1 + 2 * U2.1) /\
     ((d2b = 9 -> d2s ≠ 7 -> d2a ≠ 7 -> 9 <= d2a) ->
       exUbV U1.1 U2.1 w12.1 (Lg.1 + 2) outLe8 remM3 d2s d4s d3s (d2s - 6) d2s +
       exUbV U1.1 U2.1 w12.1 (Lg.1 + 2) outLe8 remM3 d2a d4a d3a (d2a - 6) d2s +
       exUbV U1.1 U2.1 w12.1 (Lg.1 + 2) outLe8 remM3 d2b d4b d3b (d2b - 5) d2s <= U1.1 + 2 * U2.1) := by decide
private lemma checkHall3_m2 :
   ∀ (Lg : Fin 3) (w12 : Fin 2) (U1 : Fin 3) (U2 : Fin 3) (is : Fin 5) (ia : Fin 3) (ib : Fin 3),
     U1.1 + w12.1 <= 2 -> w12.1 <= Lg.1 -> U2.1 <= 2 - Lg.1 ->
     let outLe8 := 5 - U2.1
     let remM3 := 2 - U1.1 - w12.1
     let (d2s, d4s, d3s) := vType5 is
     let (d2a, d4a, d3a) := vType3 ia
     let (d2b, d4b, d3b) := vType3 ib
     d2a <= d2s -> d2b <= d2s ->
     ((d2s = 9 /\ d2a = 9 /\ d2b = 9) ->
       exUbV U1.1 U2.1 w12.1 (Lg.1 + 3) outLe8 remM3 9 1 0 3 9 +
       exUbV U1.1 U2.1 w12.1 (Lg.1 + 3) outLe8 remM3 9 1 0 4 9 +
       exUbV U1.1 U2.1 w12.1 (Lg.1 + 3) outLe8 remM3 9 1 0 4 9 <= U1.1 + 2 * U2.1) /\
     ((d2b = 9 -> d2s ≠ 7 -> d2a ≠ 7 -> 9 <= d2a) ->
       exUbV U1.1 U2.1 w12.1 (Lg.1 + 3) outLe8 remM3 d2s d4s d3s (d2s - 6) d2s +
       exUbV U1.1 U2.1 w12.1 (Lg.1 + 3) outLe8 remM3 d2a d4a d3a (d2a - 6) d2s +
       exUbV U1.1 U2.1 w12.1 (Lg.1 + 3) outLe8 remM3 d2b d4b d3b (d2b - 5) d2s <= U1.1 + 2 * U2.1) := by decide
private lemma checkHall3_m3 :
   ∀ (U1 : Fin 4) (is : Fin 5) (ia : Fin 3) (ib : Fin 3),
     let remM3 := 3 - U1.1
     let (d2s, d4s, d3s) := vType5 is
     let (d2a, d4a, d3a) := vType3 ia
     let (d2b, d4b, d3b) := vType3 ib
     d2a <= d2s -> d2b <= d2s ->
     ((d2s = 9 /\ d2a = 9 /\ d2b = 9) ->
       exUbV U1.1 0 0 4 4 remM3 9 1 0 3 9 +
       exUbV U1.1 0 0 4 4 remM3 9 1 0 4 9 +
       exUbV U1.1 0 0 4 4 remM3 9 1 0 4 9 <= U1.1) /\
     ((d2b = 9 -> d2s ≠ 7 -> d2a ≠ 7 -> 9 <= d2a) ->
       exUbV U1.1 0 0 4 4 remM3 d2s d4s d3s (d2s - 6) d2s +
       exUbV U1.1 0 0 4 4 remM3 d2a d4a d3a (d2a - 6) d2s +
       exUbV U1.1 0 0 4 4 remM3 d2b d4b d3b (d2b - 5) d2s <= U1.1) := by decide
private lemma ex_le_exUbV {U1 U2 w12 Lg outLe8 remM3 d2 d4 d3 n ex d2s : ℕ}
   (hw12 : w12 <= 1)
   (hU : ex <= U1 + U2) (hn' : ex <= n)
   (h8 : ex <= n - (outLe8 - (d4 + d3) - (if d2 <= 8 then 1 else 0)))
   (hL : ex <= n - (Lg - (d4 + d3)))
   (h12s : d2s = 12 -> d2 = 12 -> ex <= n - (outLe8 + remM3 - (d4 + d3)))
   (h12o : d2s = 12 -> d2 ≠ 12 -> ex <= n - (outLe8 + remM3 - (d4 + d3 - (if 1 <= w12 then 1 else 0))))
   (h10 : d2 = 10 -> ex <= n - (outLe8 + remM3 - (d4 + d3) - 1))
   (h9 : d2 = 9 -> ex <= n - outLe8 \/ ex <= n - (outLe8 + remM3 - 1) \/ (Lg + 1 <= outLe8 /\ ex <= n - (outLe8 - 1)))
   (h8' : d2 = 8 -> ex <= n - (outLe8 + remM3 - (d4 + d3) - max 1 remM3)) :
   ex <= exUbV U1 U2 w12 Lg outLe8 remM3 d2 d4 d3 n d2s := by
 dsimp only [exUbV]
 have hb3 : ex <= min (min (min (U1 + U2) n) (n - (outLe8 - (d4 + d3) - if d2 <= 8 then 1 else 0))) (n - (Lg - (d4 + d3))) :=
   le_min (le_min (le_min hU hn') h8) hL
 by_cases hs12 : d2s = 12
 · rw [if_pos hs12]
   by_cases hd12 : d2 = 12
   · rw [if_pos hd12]; exact le_min hb3 (h12s hs12 hd12)
   · rw [if_neg hd12]; refine le_min hb3 ?_
     have h := h12o hs12 hd12
     rcases (by omega : w12 = 0 \/ w12 = 1) with rfl | rfl
     · simpa only [Nat.reduceLeDiff, ite_false] using h
     · simpa only [le_refl, ite_true] using h
 · rw [if_neg hs12]
   by_cases hd10 : d2 = 10
   · rw [if_pos hd10]; exact le_min hb3 (h10 hd10)
   · rw [if_neg hd10]
     by_cases hd9 : d2 = 9
     · rw [if_pos hd9]; refine le_min hb3 ?_
       rcases h9 hd9 with h | h | ⟨hgt, h⟩ <;> split_ifs with hle <;> omega
     · rw [if_neg hd9]
       by_cases hd8 : d2 = 8
       · rw [if_pos hd8]; exact le_min hb3 (h8' hd8)
       · rw [if_neg hd8]; exact hb3
private lemma exUbV_mono_n {U1 U2 w12 Lg outLe8 remM3 d2 d4 d3 n1 n2 d2s : ℕ} (h : n1 <= n2) :
   exUbV U1 U2 w12 Lg outLe8 remM3 d2 d4 d3 n1 d2s <= exUbV U1 U2 w12 Lg outLe8 remM3 d2 d4 d3 n2 d2s := by
 dsimp only [exUbV]
 have hb3 : min (min (min (U1 + U2) n1) (n1 - (outLe8 - (d4 + d3) - if d2 <= 8 then 1 else 0))) (n1 - (Lg - (d4 + d3))) <=
     min (min (min (U1 + U2) n2) (n2 - (outLe8 - (d4 + d3) - if d2 <= 8 then 1 else 0))) (n2 - (Lg - (d4 + d3))) :=
   min_le_min (min_le_min (min_le_min le_rfl h) (Nat.sub_le_sub_right h _)) (Nat.sub_le_sub_right h _)
 by_cases hs12 : d2s = 12
 · rw [if_pos hs12, if_pos hs12]
   by_cases hd12 : d2 = 12
   · rw [if_pos hd12, if_pos hd12]; exact min_le_min hb3 (Nat.sub_le_sub_right h _)
   · rw [if_neg hd12, if_neg hd12]; exact min_le_min hb3 (Nat.sub_le_sub_right h _)
 · rw [if_neg hs12, if_neg hs12]
   by_cases hd10 : d2 = 10
   · rw [if_pos hd10, if_pos hd10]; exact min_le_min hb3 (Nat.sub_le_sub_right h _)
   · rw [if_neg hd10, if_neg hd10]
     by_cases hd9 : d2 = 9
     · rw [if_pos hd9, if_pos hd9]; exact min_le_min hb3 (Nat.sub_le_sub_right h _)
     · rw [if_neg hd9, if_neg hd9]
       by_cases hd8 : d2 = 8
       · rw [if_pos hd8, if_pos hd8]; exact min_le_min hb3 (Nat.sub_le_sub_right h _)
       · rw [if_neg hd8, if_neg hd8]; exact hb3
private lemma hall_arith_2 {U1 M3 w12 Lg outLe8 remM3 : ℕ}
   (hw12 : w12 <= 1) (hLg2 : 2 <= Lg) (hU1 : U1 + w12 <= M3)
   (hML : M3 + Lg <= 7) (hLg : M3 + w12 + 1 <= Lg)
   (hout : outLe8 + M3 = 7) (hrem : remM3 = M3 - U1 - w12)
   {d2s d4s d3s ns exs d2y d4y d3y ny exy : ℕ}
   (hts : (d4s = 0 /\ d3s = 0 /\ d2s = 12) \/ (d4s = 0 /\ d3s = 1 /\ d2s = 10) \/
     (d4s = 1 /\ d3s = 0 /\ d2s = 9) \/ (d4s = 0 /\ d3s = 2 /\ d2s = 8) \/ (d4s = 1 /\ d3s = 1 /\ d2s = 7))
   (hty : (d4y = 1 /\ d3y = 0 /\ d2y = 9) \/ (d4y = 0 /\ d3y = 2 /\ d2y = 8) \/ (d4y = 1 /\ d3y = 1 /\ d2y = 7))
   (hns : ns = d2s - 6)
   (hny : (d2y = 7 /\ ny = 1) \/ (8 <= d2y /\ ny <= d2y - 5))
   (hes_U : exs <= U1) (hey_U : exy <= U1)
   (hes_8 : exs <= ns - (outLe8 - (d4s + d3s) - (if d2s <= 8 then 1 else 0)))
   (hey_8 : exy <= ny - (outLe8 - (d4y + d3y) - (if d2y <= 8 then 1 else 0)))
   (hes_L : exs <= ns - (Lg - (d4s + d3s)))
   (hey_L : exy <= ny - (Lg - (d4y + d3y)))
   (hes_12 : d2s = 12 -> exs <= ns - (outLe8 + remM3 - (d4s + d3s)))
   (hey_12 : d2s = 12 -> exy <= ny - (outLe8 + remM3 - (d4y + d3y - (if 1 <= w12 then 1 else 0))))
   (hes_10 : d2s = 10 -> exs <= ns - (outLe8 + remM3 - (d4s + d3s) - 1))
   (hes_9 : d2s = 9 -> exs <= ns - outLe8 \/ exs <= ns - (outLe8 + remM3 - 1) \/ (Lg + 1 <= outLe8 /\ exs <= ns - (outLe8 - 1)))
   (hey_9 : d2y = 9 -> exy <= ny - outLe8 \/ exy <= ny - (outLe8 + remM3 - 1) \/ (Lg + 1 <= outLe8 /\ exy <= ny - (outLe8 - 1)))
   (hes_8' : d2s = 8 -> exs <= ns - (outLe8 + remM3 - (d4s + d3s) - max 1 remM3))
   (hey_8' : d2y = 8 -> exy <= ny - (outLe8 + remM3 - (d4y + d3y) - max 1 remM3)) :
   exs + exy <= U1 := by
 have hs_le : exs <= exUbV U1 0 w12 Lg outLe8 remM3 d2s d4s d3s ns d2s :=
   ex_le_exUbV hw12 (by omega) (hes_L.trans (Nat.sub_le _ _)) hes_8 hes_L (fun h _ => hes_12 h) (fun h hne => absurd h hne) hes_10 hes_9 hes_8'
 have hy_le : exy <= exUbV U1 0 w12 Lg outLe8 remM3 d2y d4y d3y ny d2s :=
   ex_le_exUbV hw12 (by omega) (hey_L.trans (Nat.sub_le _ _)) hey_8 hey_L
     (fun _ h => by rcases hty with ⟨_,_,h2⟩ | ⟨_,_,h2⟩ | ⟨_,_,h2⟩ <;> omega)
     (fun h _ => hey_12 h) (fun h => by rcases hty with ⟨_,_,h2⟩ | ⟨_,_,h2⟩ | ⟨_,_,h2⟩ <;> omega) hey_9 hey_8'
 have hny_le : ny <= (if d2y = 7 then 1 else d2y - 5) := by rcases hny with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> split_ifs <;> omega
 have hy_le' := hy_le.trans (exUbV_mono_n hny_le)
 have his : ∃ is : Fin 5, vType5 is = (d2s, d4s, d3s) := by
   rcases hts with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
   · exact ⟨⟨0, by omega⟩, rfl⟩
   · exact ⟨⟨1, by omega⟩, rfl⟩
   · exact ⟨⟨2, by omega⟩, rfl⟩
   · exact ⟨⟨3, by omega⟩, rfl⟩
   · exact ⟨⟨4, by omega⟩, rfl⟩
 have hiy : ∃ iy : Fin 3, vType3 iy = (d2y, d4y, d3y) := by
   rcases hty with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
   · exact ⟨⟨0, by omega⟩, rfl⟩
   · exact ⟨⟨1, by omega⟩, rfl⟩
   · exact ⟨⟨2, by omega⟩, rfl⟩
 obtain ⟨is, his_eq⟩ := his; obtain ⟨iy, hiy_eq⟩ := hiy
 have hsp := checkHall2_spec ⟨M3, by omega⟩ ⟨Lg, by omega⟩ ⟨w12, by omega⟩ ⟨U1, by omega⟩ is iy hLg2 hU1 hML hLg
 dsimp only at hsp; rw [his_eq, hiy_eq] at hsp; dsimp only at hsp
 have hout_eq : outLe8 = 7 - M3 := by omega
 rw [hout_eq, hrem] at hs_le hy_le'; rw [hns] at hs_le
 exact (Nat.add_le_add hs_le hy_le').trans hsp
private lemma hall_arith_3 {U1 U2 M3 w12 Lg outLe8 remM3 : ℕ}
   (hw12 : w12 <= 1) (hLg2 : 2 <= Lg) (hU1 : U1 + w12 <= M3)
   (hML : M3 + Lg <= 7) (hLg : M3 + w12 + 1 <= Lg)
   (hout : outLe8 + M3 + U2 = 7) (hrem : remM3 = M3 - U1 - w12)
   (hU2_le : U2 <= 7 - M3 - Lg)
   {d2s d4s d3s ns exs d2a d4a d3a na exa d2b d4b d3b nb exb : ℕ}
   (hts : (d4s = 0 /\ d3s = 0 /\ d2s = 12) \/ (d4s = 0 /\ d3s = 1 /\ d2s = 10) \/
     (d4s = 1 /\ d3s = 0 /\ d2s = 9) \/ (d4s = 0 /\ d3s = 2 /\ d2s = 8) \/ (d4s = 1 /\ d3s = 1 /\ d2s = 7))
   (hta : (d4a = 1 /\ d3a = 0 /\ d2a = 9) \/ (d4a = 0 /\ d3a = 2 /\ d2a = 8) \/ (d4a = 1 /\ d3a = 1 /\ d2a = 7))
   (htb : (d4b = 1 /\ d3b = 0 /\ d2b = 9) \/ (d4b = 0 /\ d3b = 2 /\ d2b = 8) \/ (d4b = 1 /\ d3b = 1 /\ d2b = 7))
   (hmax : d2a <= d2s /\ d2b <= d2s)
   (hns : ns = d2s - 6)
   (hnab : (d2s = 9 /\ d2a = 9 /\ d2b = 9 /\ na = 4 /\ nb = 4) \/
     (na = d2a - 6 /\ nb = d2b - 5 /\ (d2b = 9 -> d2s ≠ 7 -> d2a ≠ 7 -> 9 <= d2a)))
   (hes_U : exs <= U1 + U2) (hea_U : exa <= U1 + U2) (heb_U : exb <= U1 + U2)
   (hes_8 : exs <= ns - (outLe8 - (d4s + d3s) - (if d2s <= 8 then 1 else 0)))
   (hea_8 : exa <= na - (outLe8 - (d4a + d3a) - (if d2a <= 8 then 1 else 0)))
   (heb_8 : exb <= nb - (outLe8 - (d4b + d3b) - (if d2b <= 8 then 1 else 0)))
   (hes_L : exs <= ns - (Lg - (d4s + d3s)))
   (hea_L : exa <= na - (Lg - (d4a + d3a)))
   (heb_L : exb <= nb - (Lg - (d4b + d3b)))
   (hes_12 : d2s = 12 -> exs <= ns - (outLe8 + remM3 - (d4s + d3s)))
   (hea_12 : d2s = 12 -> exa <= na - (outLe8 + remM3 - (d4a + d3a - (if 1 <= w12 then 1 else 0))))
   (heb_12 : d2s = 12 -> exb <= nb - (outLe8 + remM3 - (d4b + d3b - (if 1 <= w12 then 1 else 0))))
   (hes_10 : d2s = 10 -> exs <= ns - (outLe8 + remM3 - (d4s + d3s) - 1))
   (hes_9 : d2s = 9 -> exs <= ns - outLe8 \/ exs <= ns - (outLe8 + remM3 - 1) \/ (Lg + 1 <= outLe8 /\ exs <= ns - (outLe8 - 1)))
   (hea_9 : d2a = 9 -> exa <= na - outLe8 \/ exa <= na - (outLe8 + remM3 - 1) \/ (Lg + 1 <= outLe8 /\ exa <= na - (outLe8 - 1)))
   (heb_9 : d2b = 9 -> exb <= nb - outLe8 \/ exb <= nb - (outLe8 + remM3 - 1) \/ (Lg + 1 <= outLe8 /\ exb <= nb - (outLe8 - 1)))
   (hes_8' : d2s = 8 -> exs <= ns - (outLe8 + remM3 - (d4s + d3s) - max 1 remM3))
   (hea_8' : d2a = 8 -> exa <= na - (outLe8 + remM3 - (d4a + d3a) - max 1 remM3))
   (heb_8' : d2b = 8 -> exb <= nb - (outLe8 + remM3 - (d4b + d3b) - max 1 remM3)) :
   exs + exa + exb <= U1 + 2 * U2 := by
 have hs_le : exs <= exUbV U1 U2 w12 Lg outLe8 remM3 d2s d4s d3s ns d2s :=
   ex_le_exUbV hw12 hes_U (hes_L.trans (Nat.sub_le _ _)) hes_8 hes_L (fun h _ => hes_12 h) (fun h hne => absurd h hne) hes_10 hes_9 hes_8'
 have ha_le : exa <= exUbV U1 U2 w12 Lg outLe8 remM3 d2a d4a d3a na d2s :=
   ex_le_exUbV hw12 hea_U (hea_L.trans (Nat.sub_le _ _)) hea_8 hea_L
     (fun _ h => by rcases hta with ⟨_,_,h2⟩ | ⟨_,_,h2⟩ | ⟨_,_,h2⟩ <;> omega)
     (fun h _ => hea_12 h) (fun h => by rcases hta with ⟨_,_,h2⟩ | ⟨_,_,h2⟩ | ⟨_,_,h2⟩ <;> omega) hea_9 hea_8'
 have hb_le : exb <= exUbV U1 U2 w12 Lg outLe8 remM3 d2b d4b d3b nb d2s :=
   ex_le_exUbV hw12 heb_U (heb_L.trans (Nat.sub_le _ _)) heb_8 heb_L
     (fun _ h => by rcases htb with ⟨_,_,h2⟩ | ⟨_,_,h2⟩ | ⟨_,_,h2⟩ <;> omega)
     (fun h _ => heb_12 h) (fun h => by rcases htb with ⟨_,_,h2⟩ | ⟨_,_,h2⟩ | ⟨_,_,h2⟩ <;> omega) heb_9 heb_8'
 have his : ∃ is : Fin 5, vType5 is = (d2s, d4s, d3s) := by
   rcases hts with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
   · exact ⟨⟨0, by omega⟩, rfl⟩
   · exact ⟨⟨1, by omega⟩, rfl⟩
   · exact ⟨⟨2, by omega⟩, rfl⟩
   · exact ⟨⟨3, by omega⟩, rfl⟩
   · exact ⟨⟨4, by omega⟩, rfl⟩
 have hia : ∃ ia : Fin 3, vType3 ia = (d2a, d4a, d3a) := by
   rcases hta with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
   · exact ⟨⟨0, by omega⟩, rfl⟩
   · exact ⟨⟨1, by omega⟩, rfl⟩
   · exact ⟨⟨2, by omega⟩, rfl⟩
 have hib : ∃ ib : Fin 3, vType3 ib = (d2b, d4b, d3b) := by
   rcases htb with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
   · exact ⟨⟨0, by omega⟩, rfl⟩
   · exact ⟨⟨1, by omega⟩, rfl⟩
   · exact ⟨⟨2, by omega⟩, rfl⟩
 obtain ⟨is, his_eq⟩ := his; obtain ⟨ia, hia_eq⟩ := hia; obtain ⟨ib, hib_eq⟩ := hib
 have hsp' :
     ((d2s = 9 /\ d2a = 9 /\ d2b = 9) ->
       exUbV U1 U2 w12 Lg outLe8 remM3 9 1 0 3 9 +
       exUbV U1 U2 w12 Lg outLe8 remM3 9 1 0 4 9 +
       exUbV U1 U2 w12 Lg outLe8 remM3 9 1 0 4 9 <= U1 + 2 * U2) /\
     ((d2b = 9 -> d2s ≠ 7 -> d2a ≠ 7 -> 9 <= d2a) ->
       exUbV U1 U2 w12 Lg outLe8 remM3 d2s d4s d3s (d2s - 6) d2s +
       exUbV U1 U2 w12 Lg outLe8 remM3 d2a d4a d3a (d2a - 6) d2s +
       exUbV U1 U2 w12 Lg outLe8 remM3 d2b d4b d3b (d2b - 5) d2s <= U1 + 2 * U2) := by
   have hM3_le3 : M3 <= 3 := by omega
   rcases (by omega : M3 = 0 \/ M3 = 1 \/ M3 = 2 \/ M3 = 3) with rfl | rfl | rfl | rfl
   · have hU10 : U1 = 0 := by omega
     have hw0 : w12 = 0 := by omega
     have hrem0 : remM3 = 0 := by omega
     have hout0 : outLe8 = 7 - U2 := by omega
     have hLg_eq : (Lg - 2) + 2 = Lg := by omega
     have h := checkHall3_m0 ⟨Lg - 2, by omega⟩ ⟨U2, by omega⟩ is ia ib (by dsimp; omega)
     dsimp only at h; rw [his_eq, hia_eq, hib_eq] at h; dsimp only at h
     have h' := h hmax.1 hmax.2
     rw [hLg_eq] at h'; rw [hU10, hw0, hrem0, hout0]; simpa only [Nat.zero_add] using h'
   · have hout1 : outLe8 = 6 - U2 := by omega
     have hrem1 : remM3 = 1 - U1 - w12 := by omega
     have hLg_eq : (Lg - 2) + 2 = Lg := by omega
     have h := checkHall3_m1 ⟨Lg - 2, by omega⟩ ⟨w12, by omega⟩ ⟨U1, by omega⟩ ⟨U2, by omega⟩ is ia ib (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
     dsimp only at h; rw [his_eq, hia_eq, hib_eq] at h; dsimp only at h
     have h' := h hmax.1 hmax.2
     rw [hLg_eq] at h'; rw [hout1, hrem1]; exact h'
   · have hout2 : outLe8 = 5 - U2 := by omega
     have hrem2 : remM3 = 2 - U1 - w12 := by omega
     have hLg_eq : (Lg - 3) + 3 = Lg := by omega
     have h := checkHall3_m2 ⟨Lg - 3, by omega⟩ ⟨w12, by omega⟩ ⟨U1, by omega⟩ ⟨U2, by omega⟩ is ia ib (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
     dsimp only at h; rw [his_eq, hia_eq, hib_eq] at h; dsimp only at h
     have h' := h hmax.1 hmax.2
     rw [hLg_eq] at h'; rw [hout2, hrem2]; exact h'
   · have hw0 : w12 = 0 := by omega
     have hLg4 : Lg = 4 := by omega
     have hU20 : U2 = 0 := by omega
     have hout3 : outLe8 = 4 := by omega
     have hrem3 : remM3 = 3 - U1 := by omega
     have h := checkHall3_m3 ⟨U1, by omega⟩ is ia ib
     dsimp only at h; rw [his_eq, hia_eq, hib_eq] at h; dsimp only at h
     have h' := h hmax.1 hmax.2
     rw [hw0, hLg4, hU20, hout3, hrem3]; simpa only [Nat.mul_zero, Nat.add_zero] using h'
 rw [hns] at hs_le
 rcases hnab with ⟨h9s, h9a, h9b, hna4, hnb4⟩ | ⟨hna, hnb, hrule⟩
 · have hok1 := hsp'.1 ⟨h9s, h9a, h9b⟩
   have hd4s : d4s = 1 /\ d3s = 0 := by rcases hts with ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨h1,h2,_⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ <;> omega
   have hd4a : d4a = 1 /\ d3a = 0 := by rcases hta with ⟨h1,h2,_⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ <;> omega
   have hd4b : d4b = 1 /\ d3b = 0 := by rcases htb with ⟨h1,h2,_⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ <;> omega
   rw [h9s, hd4s.1, hd4s.2] at hs_le; rw [h9a, hd4a.1, hd4a.2, hna4, h9s] at ha_le; rw [h9b, hd4b.1, hd4b.2, hnb4, h9s] at hb_le
   exact (Nat.add_le_add (Nat.add_le_add hs_le ha_le) hb_le).trans hok1
 · have hok2 := hsp'.2 hrule
   rw [hna] at ha_le; rw [hnb] at hb_le
   exact (Nat.add_le_add (Nat.add_le_add hs_le ha_le) hb_le).trans hok2
lemma sched_rule1_p3 (e : P3Env) (hsmax : ∀ v ∈ e.P, e.d2 v <= e.d2 e.s)
   (hw12 : (univ.filter fun c : Fin 7 => 12 <= e.w c).card <= 1)
   (hLg2 : 2 <= (univ.filter fun c : Fin 7 => e.w c <= 4).card)
   (T : (Finset (Fin 13))) (hTP : T ⊆ e.P) (hsT : e.s ∈ T)
   (hT_spec :
     (T = {e.s} /\ (∀ v ∈ e.P, v ≠ e.s -> 8 <= e.d2 v) /\ (e.P.card = 3 -> ∀ v ∈ e.P, e.d2 v = 9)) \/
     (∃ y2 ∈ e.P, e.s ≠ y2 /\ T = {e.s, y2} /\
       (e.d2 e.s = 7 \/ e.d2 y2 = 7 \/ (univ.filter fun u : Fin 13 => u ∉ e.P /\ e.d4 u = 0).card <= 1) /\
       (∀ u ∈ e.P, u ∉ T -> e.d2 u = 9 -> (∀ v ∈ e.P, e.d2 v ≠ 7) -> ∀ v ∈ e.P, 9 <= e.d2 v))) :
   let needT := fun v : Fin 13 => if v ∈ T then e.d2 v - 6 else e.d2 v - 5
   let avail1 := fun (v : Fin 13) (c : Fin 7) => if e.w c <= 11 then e.avail v c else 0
   ∃ A : Fin 7 -> (Finset (Fin 13)),
     (∀ c, A c ⊆ e.P) /\
     (∀ c, ∀ v ∈ A c, 1 <= e.avail v c /\ e.w c <= 11) /\
     (∀ v ∈ e.P, (univ.filter fun c : Fin 7 => v ∈ A c).card = needT v) /\
     (∀ c, (A c).card <= cap1 e c) /\
     (∀ v ∈ e.P, ∀ j1 j2 : Fin 7, j1 ≠ j2 ->
       v ∈ A j1 -> 1 <= e.avail v j2 -> e.w j2 <= 11 -> v ∉ A j2 -> (A j2).card + 1 <= cap1 e j2 ->
       2 * (A j1).card + 3 * e.avail v j2 <= 2 * ((A j2).card + 1) + 3 * e.avail v j1) := by
 intro needT avail1
 have hneed_le : ∀ v ∈ e.P, needT v <= (univ.filter fun c : Fin 7 => 1 <= avail1 v c).card := fun v hvP => by
   have h1 := e.hneed_le v hvP
   have hnt : needT v <= e.need v := by
     dsimp only [needT, P3Env.need]; by_cases h1' : v ∈ T
     · rw [if_pos h1']; by_cases h2' : v = e.s <;> simp [h2'] <;> try omega
     · rw [if_neg h1']; have h2' : v ≠ e.s := fun h => h1' (h ▸ hsT); rw [if_neg h2']
   have hno12 : ∀ c : Fin 7, 12 <= e.w c -> e.avail v c = 0 := fun c hw12' => by
     by_cases hvS : v ∈ e.S c
     · rw [P3Env.avail, card_eq_zero, eq_empty_iff_forall_notMem]
       intro x hx; exact dl_p (mfp hx).2 (mfp (mfp hx).1).2.2 hvS
     · have := avail_le_12_sub_w e v c hvS; omega
   have hsub : (univ.filter fun c : Fin 7 => 1 <= e.avail v c) ⊆ univ.filter fun c : Fin 7 => 1 <= avail1 v c := fun c hc => by
     have hw11 : e.w c <= 11 := by by_contra hgt; have := hno12 c (by omega); have := (mfp hc).2; omega
     refine mfr ⟨mem_univ c, ?_⟩; dsimp only [avail1]; rw [if_pos hw11]; exact (mfp hc).2
   exact hnt.trans (h1.trans (clc hsub))
 have hex0 : ∃ A : Fin 7 -> (Finset (Fin 13)),
     (∀ c, A c ⊆ e.P) /\ (∀ c, ∀ v ∈ A c, 1 <= avail1 v c) /\
     (∀ v ∈ e.P, (univ.filter fun c : Fin 7 => v ∈ A c).card = needT v) /\
     (∀ c, (A c).card <= cap1 e c) := by
   refine exists_sched_of_hall e.P avail1 needT (cap1 e) hneed_le ?_
   intro U hUcap hUpos hUne
   have hU_sub : ∀ c ∈ U, 6 <= e.w c /\ e.w c <= 11 := fun c hcU => by
     have hlt : cap1 e c < 3 := lt_of_lt_of_le (hUcap c hcU) e.hP3
     obtain ⟨v, _, hav1⟩ := hUpos c hcU
     have hw11 : e.w c <= 11 := by
       by_contra hgt; dsimp only [avail1] at hav1; rw [if_neg (by omega)] at hav1; omega
     have hgt4 : 5 <= e.w c := by
       by_contra hle4; dsimp only [cap1] at hlt; rw [if_pos (by omega)] at hlt; omega
     have hne5 := (m_equivs (e.ha_le2 c) (e.hw_eq c) (e.hw_ge3 c)).1
     exact ⟨by omega, hw11⟩
   have hcom := ex_ub_common e T hsT U hU_sub
   dsimp only at hcom
   obtain ⟨hex_U, hU_split, hU1_w12, hM3_Lg, hLg_ge, houtLe8_eq, hremM3_eq,
     hex_8, hex_L, hex_s12, hex_10, hex_9, hex_8'⟩ := hcom
   let U1 := U.filter fun c => 9 <= e.w c
   let U2 := U.filter fun c => e.w c <= 8
   have hcap_sum : ∑ c ∈ U, cap1 e c = U1.card + 2 * U2.card := by
     have hu : U = U1 ∪ U2 := by
       ext c; simp only [U1, U2, mem_union, mem_filter]
       exact ⟨fun hc => by by_cases h9 : 9 <= e.w c; exact Or.inl ⟨hc, h9⟩; exact Or.inr ⟨hc, by omega⟩,
         fun h => by rcases h with ⟨hc,_⟩ | ⟨hc,_⟩ <;> exact hc⟩
     have hd : Disjoint U1 U2 := dlp fun c h1 h2 => by have := (mfp h1).2; have := (mfp h2).2; omega
     rw [hu, sum_union hd]
     have h1 : ∑ c ∈ U1, cap1 e c = U1.card := by
       calc ∑ c ∈ U1, cap1 e c = ∑ _c ∈ U1, 1 := sum_congr rfl fun c hc => by
             have h9 := (mfp hc).2; have h11 := (hU_sub c (mfp hc).1).2
             dsimp only [cap1]; rw [if_neg (by omega), if_neg (by omega), if_pos h11]
         _ = U1.card := by simp
     have h2 : ∑ c ∈ U2, cap1 e c = 2 * U2.card := by
       calc ∑ c ∈ U2, cap1 e c = ∑ _c ∈ U2, 2 := sum_congr rfl fun c hc => by
             have h6 := (hU_sub c (mfp hc).1).1; have h8 := (mfp hc).2
             dsimp only [cap1]; rw [if_neg (by omega), if_pos h8]
         _ = 2 * U2.card := by simp [mul_comm]
     rw [h1, h2]
   rw [hcap_sum]
   have hPpos : 1 <= e.P.card := cp_r ⟨e.s, e.hsP⟩
   have hP3 : e.P.card <= 3 := e.hP3
   rcases (by omega : e.P.card = 1 \/ e.P.card = 2 \/ e.P.card = 3) with hP1 | hP2 | hP3'
   · exfalso; obtain ⟨c, hcU⟩ := hUne
     have hlt := hUcap c hcU; have ⟨h6, h11⟩ := hU_sub c hcU
     dsimp only [cap1] at hlt; rw [hP1] at hlt; split_ifs at hlt <;> omega
   ·
     have hU2_0 : U2.card = 0 := by
       rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro c hc
       have hlt := hUcap c (mfp hc).1; have h6 := (hU_sub c (mfp hc).1).1; have h8 := (mfp hc).2
       dsimp only [cap1] at hlt; rw [hP2, if_neg (by omega), if_pos h8] at hlt; omega
     have hsP : e.s ∈ e.P := e.hsP
     obtain ⟨y, hy⟩ := cp_p (by rw [ceom hsP, hP2]; omega : 0 < (e.P.erase e.s).card)
     have hyP := mme hy; have hsy : e.s ≠ y := (memp hy).1.symm
     have hPeq : e.P = {e.s, y} := (eoscl (isub hsP (ssir hyP))
       (by rw [cpair hsy, hP2])).symm
     rw [hPeq, sum_pair hsy]
     have hty : (e.d4 y = 1 /\ e.d3 y = 0 /\ e.d2 y = 9) \/ (e.d4 y = 0 /\ e.d3 y = 2 /\ e.d2 y = 8) \/
         (e.d4 y = 1 /\ e.d3 y = 1 /\ e.d2 y = 7) := by
       have hle9 : e.d2 y <= 9 := by by_contra h; exact hsy (e.hs10 y hyP (by change 10 <= e.d2 y; omega)).symm
       rcases e.htypes y hyP with ⟨_,_,h⟩ | ⟨_,_,h⟩ | h | h | h
       · omega
       · omega
       · exact Or.inl h
       · exact Or.inr (Or.inl h)
       · exact Or.inr (Or.inr h)
     have hny : (e.d2 y = 7 /\ needT y = 1) \/ (8 <= e.d2 y /\ needT y <= e.d2 y - 5) := by
       rcases hT_spec with ⟨hTeq, hge8, _⟩ | ⟨y2, hy2P, hsy2, hTeq, _, _⟩
       · right; refine ⟨hge8 y hyP hsy.symm, ?_⟩
         dsimp only [needT]; rw [if_neg (by rw [hTeq]; exact fun h => hsy (msmp h).symm)]
       · have hy2eq : y2 = y := by
           rw [hPeq] at hy2P; rcases mimp hy2P with h | h
           · exact absurd h.symm hsy2
           · exact msmp h
         have hyT : y ∈ T := by rw [hTeq, hy2eq]; exact mim (mss _)
         have h7 : 7 <= e.d2 y := (mfp hyP).2
         by_cases hy7 : e.d2 y = 7
         · left; exact ⟨hy7, by dsimp only [needT]; rw [if_pos hyT]; omega⟩
         · right; exact ⟨by omega, by dsimp only [needT]; rw [if_pos hyT]; omega⟩
     have hns : needT e.s = e.d2 e.s - 6 := by dsimp only [needT]; rw [if_pos hsT]
     dsimp only [U1, U2] at hU2_0 ⊢
     have h := hall_arith_2 hw12 hLg2 hU1_w12 hM3_Lg hLg_ge (by omega) hremM3_eq
       (e.htypes e.s e.hsP) hty hns hny
       (by have := hex_U e.s e.hsP; omega) (by have := hex_U y hyP; omega)
       (hex_8 e.s e.hsP) (hex_8 y hyP) (hex_L e.s e.hsP) (hex_L y hyP)
       (fun h => by have := hex_s12 h e.s e.hsP; simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, Nat.sub_zero] at this; exact this)
       (fun h => by have := hex_s12 h y hyP; by_cases hw : 1 <= (univ.filter fun c : Fin 7 => 12 <= e.w c).card <;> simp [hsy.symm, hw] at this ⊢ <;> exact this)
       (hex_10 e.s e.hsP) (hex_9 e.s e.hsP) (hex_9 y hyP) (hex_8' e.s e.hsP) (hex_8' y hyP)
     dsimp only [needT, avail1, U1, U2] at hU2_0 h ⊢; omega
   ·
     have hU2_le : U2.card <= 7 - (univ.filter fun c : Fin 7 => 3 <= e.m c).card - (univ.filter fun c : Fin 7 => e.w c <= 4).card := by
       have hsub : U2 ⊆ (univ.filter fun c : Fin 7 => e.w c <= 8) \ (univ.filter fun c : Fin 7 => e.w c <= 4) := fun c hc =>
         msdr ⟨mfr ⟨mem_univ c, (mfp hc).2⟩, fun hL => by have := (hU_sub c (mfp hc).1).1; have := (mfp hL).2; omega⟩
       have hLg_sub : (univ.filter fun c : Fin 7 => e.w c <= 4) ⊆ univ.filter fun c : Fin 7 => e.w c <= 8 :=
         fun c hc => mfr ⟨mem_univ c, by have := (mfp hc).2; omega⟩
       have hsd := card_sdiff_add_card_eq_card hLg_sub
       have h1 := clc hsub
       have h2 : (univ.filter fun c : Fin 7 => e.w c <= 8).card + (univ.filter fun c : Fin 7 => 3 <= e.m c).card = 7 := by
         have := houtLe8_eq
         have hU2_sub : U2 ⊆ univ.filter fun c : Fin 7 => e.w c <= 8 := fun c hc => mfr ⟨mem_univ c, (mfp hc).2⟩
         have hsd2 := card_sdiff_add_card_eq_card hU2_sub
         dsimp only [U2] at hsd2; omega
       omega
     have hab_ex : ∃ a b : Fin 13, a ∈ e.P /\ b ∈ e.P /\ e.s ≠ a /\ e.s ≠ b /\ a ≠ b /\ e.P = {e.s, a, b} /\
         ((e.d2 e.s = 9 /\ e.d2 a = 9 /\ e.d2 b = 9 /\ needT a = 4 /\ needT b = 4) \/
          (needT a = e.d2 a - 6 /\ needT b = e.d2 b - 5 /\ (e.d2 b = 9 -> e.d2 e.s ≠ 7 -> e.d2 a ≠ 7 -> 9 <= e.d2 a))) := by
       rcases hT_spec with ⟨hTeq, _, hall9⟩ | ⟨y2, hy2P, hsy2, hTeq, _, h9rule⟩
       · have hsP : e.s ∈ e.P := e.hsP
         obtain ⟨a, ha⟩ := cp_p (by rw [ceom hsP, hP3']; omega : 0 < (e.P.erase e.s).card)
         obtain ⟨b, hb⟩ := cp_p (by rw [ceom ha, ceom hsP, hP3']; omega : 0 < ((e.P.erase e.s).erase a).card)
         have haP := mme ha; have hsa : e.s ≠ a := (memp ha).1.symm
         have hba : b ≠ a := (memp hb).1
         have hbP := mme (mme hb); have hsb : e.s ≠ b := (memp (mme hb)).1.symm
         have hPeq : e.P = {e.s, a, b} := (eoscl (isub hsP (isub haP (ssir hbP)))
           (by rw [cinm (by simp [hsa, hsb]), cpair hba.symm, hP3'])).symm
         have h9 := hall9 hP3'
         refine ⟨a, b, haP, hbP, hsa, hsb, hba.symm, hPeq, Or.inl ⟨h9 e.s e.hsP, h9 a haP, h9 b hbP, ?_, ?_⟩⟩
         · dsimp only [needT]; rw [if_neg (by rw [hTeq]; exact fun h => hsa (msmp h).symm), h9 a haP]
         · dsimp only [needT]; rw [if_neg (by rw [hTeq]; exact fun h => hsb (msmp h).symm), h9 b hbP]
       · have hsP : e.s ∈ e.P := e.hsP
         obtain ⟨b, hb⟩ := cp_p (by
           have h1 : y2 ∈ e.P.erase e.s := memr ⟨hsy2.symm, hy2P⟩
           rw [ceom h1, ceom hsP, hP3']; omega : 0 < ((e.P.erase e.s).erase y2).card)
         have hby2 : b ≠ y2 := (memp hb).1
         have hbP := mme (mme hb); have hsb : e.s ≠ b := (memp (mme hb)).1.symm
         have hPeq : e.P = {e.s, y2, b} := (eoscl (isub hsP (isub hy2P (ssir hbP)))
           (by rw [cinm (by simp [hsy2, hsb]), cpair hby2.symm, hP3'])).symm
         refine ⟨y2, b, hy2P, hbP, hsy2, hsb, hby2.symm, hPeq, Or.inr ⟨?_, ?_, ?_⟩⟩
         · dsimp only [needT]; rw [if_pos (by rw [hTeq]; exact mim (mss _))]
         · dsimp only [needT]; rw [if_neg (by rw [hTeq]; simp [hsb.symm, hby2])]
         · intro hb9 hs7 hy7
           have hno7 : ∀ v ∈ e.P, e.d2 v ≠ 7 := fun v hv => by
             rw [hPeq] at hv; rcases mimp hv with rfl | hv'
             · exact hs7
             · rcases mimp hv' with rfl | hv''
               · exact hy7
               · rw [msmp hv'']; omega
           exact h9rule b hbP (by rw [hTeq]; simp [hsb.symm, hby2]) hb9 hno7 y2 hy2P
     obtain ⟨a, b, haP, hbP, hsa, hsb, hab, hPeq, hnab⟩ := hab_ex
     rw [hPeq, sum_insert (by simp [hsa, hsb]), sum_pair hab]
     have hta : (e.d4 a = 1 /\ e.d3 a = 0 /\ e.d2 a = 9) \/ (e.d4 a = 0 /\ e.d3 a = 2 /\ e.d2 a = 8) \/
         (e.d4 a = 1 /\ e.d3 a = 1 /\ e.d2 a = 7) := by
       have hle9 : e.d2 a <= 9 := by by_contra h; exact hsa (e.hs10 a haP (by change 10 <= e.d2 a; omega)).symm
       rcases e.htypes a haP with ⟨_,_,h⟩ | ⟨_,_,h⟩ | h | h | h
       · omega
       · omega
       · exact Or.inl h
       · exact Or.inr (Or.inl h)
       · exact Or.inr (Or.inr h)
     have htb : (e.d4 b = 1 /\ e.d3 b = 0 /\ e.d2 b = 9) \/ (e.d4 b = 0 /\ e.d3 b = 2 /\ e.d2 b = 8) \/
         (e.d4 b = 1 /\ e.d3 b = 1 /\ e.d2 b = 7) := by
       have hle9 : e.d2 b <= 9 := by by_contra h; exact hsb (e.hs10 b hbP (by change 10 <= e.d2 b; omega)).symm
       rcases e.htypes b hbP with ⟨_,_,h⟩ | ⟨_,_,h⟩ | h | h | h
       · omega
       · omega
       · exact Or.inl h
       · exact Or.inr (Or.inl h)
       · exact Or.inr (Or.inr h)
     have hns : needT e.s = e.d2 e.s - 6 := by dsimp only [needT]; rw [if_pos hsT]
     have h := hall_arith_3 hw12 hLg2 hU1_w12 hM3_Lg hLg_ge houtLe8_eq hremM3_eq hU2_le
       (e.htypes e.s e.hsP) hta htb ⟨hsmax a haP, hsmax b hbP⟩ hns hnab
       (by have := hex_U e.s e.hsP; omega) (by have := hex_U a haP; omega) (by have := hex_U b hbP; omega)
       (hex_8 e.s e.hsP) (hex_8 a haP) (hex_8 b hbP)
       (hex_L e.s e.hsP) (hex_L a haP) (hex_L b hbP)
       (fun h => by have := hex_s12 h e.s e.hsP; simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, Nat.sub_zero] at this; exact this)
       (fun h => by have := hex_s12 h a haP; by_cases hw : 1 <= (univ.filter fun c : Fin 7 => 12 <= e.w c).card <;> simp [hsa.symm, hw] at this ⊢ <;> exact this)
       (fun h => by have := hex_s12 h b hbP; by_cases hw : 1 <= (univ.filter fun c : Fin 7 => 12 <= e.w c).card <;> simp [hsb.symm, hw] at this ⊢ <;> exact this)
       (hex_10 e.s e.hsP) (hex_9 e.s e.hsP) (hex_9 a haP) (hex_9 b hbP)
       (hex_8' e.s e.hsP) (hex_8' a haP) (hex_8' b hbP)
     dsimp only [needT, avail1, U1, U2] at h ⊢; omega
 obtain ⟨A, hAsub, hAav, hAdeg, hAcap, _, hPhi⟩ :=
   exists_Phi_min_schedule_gen (k := 7) (by omega) e.P avail1 needT (cap1 e)
     (fun v c => by
       dsimp only [avail1]; split_ifs
       · by_cases hvS : v ∈ e.S c
         · rw [P3Env.avail, card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun x hx =>
             dl_p (mfp hx).2 (mfp (mfp hx).1).2.2 hvS)]; omega
         · have := avail_le_12_sub_w e v c hvS; omega
       · omega)
     2 3 ∅ (fun _ => ∅)
     (by obtain ⟨A, h1, h2, h3, h4⟩ := hex0; exact ⟨A, h1, h2, h3, h4, fun _ h => absurd h (nme _)⟩)
 refine ⟨A, hAsub, fun c v hv => ?_, hAdeg, hAcap, fun v hvP j1 j2 hne hv1 hav2 hw11 hv2 hcap2 => ?_⟩
 · have h := hAav c v hv; dsimp only [avail1] at h
   by_cases hw11 : e.w c <= 11
   · rw [if_pos hw11] at h; exact ⟨h, hw11⟩
   · rw [if_neg hw11] at h; omega
 · have hw1 : e.w j1 <= 11 := by
     have h := hAav j1 v hv1; dsimp only [avail1] at h
     by_contra hgt; rw [if_neg (by omega)] at h; omega
   have h := hPhi v hvP j1 j2 hne (nme j1) (nme j2) hv1
     (by dsimp only [avail1]; rw [if_pos hw11]; exact hav2) hv2 hcap2
   dsimp only [avail1] at h; rw [if_pos hw1, if_pos hw11] at h; exact h
private lemma peel_to_stuck_core_aux (e : P3Env) (A : Fin 7 -> (Finset (Fin 13))) :
   ∀ n : ℕ, ∀ S : Finset (Fin 7), S.card = n ->
     ∃ R : Finset (Fin 7), R ⊆ S /\ (∀ c ∈ R, ¬ CanLastP3 e A R c) /\
       ∃ (m : ℕ) (cols : Fin m -> Fin 7),
         Function.Injective cols /\
         (∀ t : Fin m, cols t ∈ S /\ cols t ∉ R) /\
         (∀ c ∈ S, c ∉ R -> ∃ t : Fin m, cols t = c) /\
         (∀ t : Fin m, ∃ (r : ℕ) (f : Fin r -> Fin 13),
           Function.Injective f /\ A (cols t) = univ.image f /\
           ∀ i : Fin r,
             (i.1 + 1) + ((R.filter fun c => f i ∈ A c).card +
               (univ.filter fun t' : Fin m => t'.1 < t.1 /\ f i ∈ A (cols t')).card) <=
             e.avail (f i) (cols t)) := by
 intro n
 induction n with
 | zero =>
   intro S hS0
   have hSe : S = ∅ := card_eq_zero.mp hS0
   refine ⟨∅, by simp, fun c hc => absurd hc (nme c), 0, Fin.elim0,
     fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun c hc => by rw [hSe] at hc; exact absurd hc (nme c),
     fun i => Fin.elim0 i⟩
 | succ n ih =>
   intro S hSn
   by_cases hstuck : ∀ c ∈ S, ¬ CanLastP3 e A S c
   · refine ⟨S, subset_rfl, hstuck, 0, Fin.elim0, fun i => Fin.elim0 i,
       fun i => Fin.elim0 i, fun c _ hnot => absurd (by assumption) hnot, fun i => Fin.elim0 i⟩
   · push Not at hstuck
     obtain ⟨c0, hc0S, hcan0⟩ := hstuck
     have hcard' : (S.erase c0).card = n := by rw [ceom hc0S, hSn]; omega
     obtain ⟨R, hRS', hRstuck, m', cols', hcols'_inj, hcols'_mem, hcols'_surj, hcols'_stair⟩ :=
       ih (S.erase c0) hcard'
     let cols : Fin (m' + 1) -> Fin 7 := Fin.snoc cols' c0
     have hc0_notR : c0 ∉ R := fun h => (memp (hRS' h)).1 rfl
     have hc0_notImg : ∀ t : Fin m', cols' t ≠ c0 := fun t hEq =>
       (memp (hcols'_mem t).1).1 hEq
     have hcols_inj : Function.Injective cols := by
       intro t1 t2 hEq
       revert hEq
       refine Fin.lastCases ?_ (fun i1 => ?_) t1
       · refine Fin.lastCases (fun _ => rfl) (fun i2 h => ?_) t2
         simp only [cols, Fin.snoc_last, Fin.snoc_castSucc] at h
         exact absurd h.symm (hc0_notImg i2)
       · refine Fin.lastCases (fun h => ?_) (fun i2 h => ?_) t2
         · simp only [cols, Fin.snoc_last, Fin.snoc_castSucc] at h
           exact absurd h (hc0_notImg i1)
         · simp only [cols, Fin.snoc_castSucc] at h
           exact congrArg Fin.castSucc (hcols'_inj h)
     have hcols_mem : ∀ t : Fin (m' + 1), cols t ∈ S /\ cols t ∉ R := fun t =>
       Fin.lastCases (by simp only [cols, Fin.snoc_last]; exact ⟨hc0S, hc0_notR⟩)
         (fun i => by simp only [cols, Fin.snoc_castSucc]; exact ⟨mme (hcols'_mem i).1, (hcols'_mem i).2⟩) t
     have hcols_surj : ∀ c ∈ S, c ∉ R -> ∃ t : Fin (m' + 1), cols t = c := fun c hcS hcR => by
       by_cases hcc0 : c = c0
       · exact ⟨Fin.last m', by simp [cols, hcc0]⟩
       · obtain ⟨i, hi⟩ := hcols'_surj c (memr ⟨hcc0, hcS⟩) hcR
         exact ⟨Fin.castSucc i, by simp [cols, hi]⟩
     have hcols_stair : ∀ t : Fin (m' + 1), ∃ (r : ℕ) (f : Fin r -> Fin 13),
         Function.Injective f /\ A (cols t) = univ.image f /\
         ∀ i : Fin r,
           (i.1 + 1) + ((R.filter fun c => f i ∈ A c).card +
             (univ.filter fun t' : Fin (m' + 1) => t'.1 < t.1 /\ f i ∈ A (cols t')).card) <=
           e.avail (f i) (cols t) := fun t => by
       refine Fin.lastCases ?_ (fun j => ?_) t
       · simp only [cols, Fin.snoc_last]
         obtain ⟨r, f, hfinj, hfimg, hfstair⟩ := hcan0
         refine ⟨r, f, hfinj, hfimg, fun i => ?_⟩
         have hcard_eq : (R.filter fun c => f i ∈ A c).card +
             (univ.filter fun t' : Fin (m' + 1) => t'.1 < m' /\ f i ∈ A (cols t')).card =
             ((S.erase c0).filter fun c => f i ∈ A c).card := by
           have hbi : (univ.filter fun t' : Fin (m' + 1) => t'.1 < m' /\ f i ∈ A (cols t')).card =
               (((S.erase c0) \ R).filter fun c => f i ∈ A c).card := by
             refine card_bij (fun t' _ => cols t') ?_ ?_ ?_
             · intro t' ht'
               obtain ⟨hlt, hmem⟩ := (mfp ht').2
               have ht'eq : t' = Fin.castSucc ⟨t'.1, hlt⟩ := Fin.ext rfl
               rw [ht'eq] at hmem ⊢; simp only [cols, Fin.snoc_castSucc] at hmem ⊢
               exact mfr ⟨msdr (hcols'_mem ⟨t'.1, hlt⟩), hmem⟩
             · intro t1 _ t2 _ hEq; exact hcols_inj hEq
             · intro c hc
               obtain ⟨hcS', hcR⟩ := msdp (mfp hc).1
               obtain ⟨j, hj⟩ := hcols'_surj c hcS' hcR
               refine ⟨Fin.castSucc j, mfr ⟨mem_univ _, j.2, by simp only [cols, Fin.snoc_castSucc, hj]; exact (mfp hc).2⟩,
                 by simp [cols, hj]⟩
           rw [hbi]
           have hu : (S.erase c0).filter (fun c => f i ∈ A c) =
               (R.filter fun c => f i ∈ A c) ∪ (((S.erase c0) \ R).filter fun c => f i ∈ A c) := by
             ext c; simp only [mem_union, mem_filter, mem_sdiff]
             constructor
             · rintro ⟨hcS', hmem⟩; by_cases hcR : c ∈ R; exact Or.inl ⟨hcR, hmem⟩; exact Or.inr ⟨⟨hcS', hcR⟩, hmem⟩
             · rintro (⟨hcR, hmem⟩ | ⟨⟨hcS', _⟩, hmem⟩); exact ⟨hRS' hcR, hmem⟩; exact ⟨hcS', hmem⟩
           have hd : Disjoint (R.filter fun c => f i ∈ A c) (((S.erase c0) \ R).filter fun c => f i ∈ A c) :=
             dlp fun c h1 h2 => (msdp (mfp h2).1).2 (mfp h1).1
           rw [hu, cuod hd]
         rw [Fin.val_last, hcard_eq]; exact hfstair i
       · simp only [cols, Fin.snoc_castSucc]
         obtain ⟨r, f, hfinj, hfimg, hfstair⟩ := hcols'_stair j
         refine ⟨r, f, hfinj, hfimg, fun i => ?_⟩
         have hcard_eq : (univ.filter fun t' : Fin (m' + 1) => t'.1 < (Fin.castSucc j).1 /\ f i ∈ A (cols t')).card =
             (univ.filter fun t' : Fin m' => t'.1 < j.1 /\ f i ∈ A (cols' t')).card := by
           refine card_bij (fun t' ht' => ⟨t'.1, lt_trans (mfp ht').2.1 j.2⟩) ?_ ?_ ?_
           · intro t' ht'
             obtain ⟨hlt, hmem⟩ := (mfp ht').2
             have ht'eq : t' = Fin.castSucc ⟨t'.1, lt_trans hlt j.2⟩ := Fin.ext rfl
             rw [ht'eq] at hmem; simp only [cols, Fin.snoc_castSucc] at hmem
             exact mfr ⟨mem_univ _, hlt, hmem⟩
           · intro t1 _ t2 _ hEq; exact Fin.ext (Fin.mk.inj hEq)
           · intro t' ht'
             exact ⟨Fin.castSucc t', mfr ⟨mem_univ _, (mfp ht').2.1, by simp only [cols, Fin.snoc_castSucc]; exact (mfp ht').2.2⟩,
               Fin.ext rfl⟩
         rw [hcard_eq]; exact hfstair i
     exact ⟨R, hRS'.trans (esub _ _), hRstuck, m' + 1, cols, hcols_inj, hcols_mem, hcols_surj, hcols_stair⟩
lemma close_of_sched_and_base (e : P3Env)
   (hMcore : ∃ M ⊆ e.L, (∀ a ∈ e.L.filter fun b => 3 <= b.card, a ∈ M) /\
     (∀ a ∈ M, 13 <= ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) /\
     ¬ ∃ (k : ℕ) (c3 : ↑(e.L.filter fun b => 3 <= b.card) -> Fin k) (N : Fin k -> Finset (Finset (Fin 13))),
       (∀ A B, A ≠ B -> (A.1 ∩ B.1).Nonempty -> c3 A ≠ c3 B) /\
       (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
       (∀ A x, x ∈ N (c3 A) -> Disjoint A.1 x) /\
       (∀ v, k + ((M.filter fun x => x.card = 2 /\ v ∈ x) \ univ.biUnion N).card <= 13) /\
       ∀ B, B ⊆ univ.filter (fun v =>
           k + ((M.filter fun x => x.card = 2 /\ v ∈ x) \ univ.biUnion N).card = 13) ->
         B.Nonempty ->
         ∃ x ∈ B, ((M.filter fun x => x.card = 2) \ univ.biUnion N |>.filter fun f => x ∈ f /\ f ⊆ B).card <= 1)
   (T : (Finset (Fin 13))) (hTP : T ⊆ e.P) (hsT : e.s ∈ T)
   (hT_close : T = {e.s} \/
     ∃ y2 ∈ e.P, e.s ≠ y2 /\ T = {e.s, y2} /\
       (e.d2 e.s = 7 \/ e.d2 y2 = 7 \/ (univ.filter fun u : Fin 13 => u ∉ e.P /\ e.d4 u = 0).card <= 1))
   (A : Fin 7 -> (Finset (Fin 13)))
   (hAdeg : ∀ v ∈ e.P, (univ.filter fun c : Fin 7 => v ∈ A c).card =
     (if v ∈ T then e.d2 v - 6 else e.d2 v - 5))
   (hclose_core : ∀ R : Finset (Fin 7), (∀ c ∈ R, ¬ CanLastP3 e A R c) ->
     ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
       (∀ c, N_base c ⊆ e.L.filter fun x => x.card = 2) /\
       (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
       (∀ c, ∀ x ∈ N_base c, Disjoint x (e.S c)) /\
       (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
       (∀ c, c ∉ R -> N_base c = ∅) /\
       (∀ c ∈ R, ∀ v ∈ A c, ∃ x ∈ N_base c, v ∈ x)) :
   False := by
 obtain ⟨R, _, hRstuck, m, cols, hcols_inj, hcols_mem, hcols_surj, hcols_stair⟩ :=
   peel_to_stuck_core_aux e A 7 univ (by rw [cuniv, cfin])
 obtain ⟨N_base, hNb_sub, hNb_match, hNb_disjS, hNb_pdisj, hNb_out, hNb_cov⟩ := hclose_core R hRstuck
 let needT : Fin 13 -> ℕ := fun v => if v ∈ e.P then (if v ∈ T then e.d2 v - 6 else e.d2 v - 5) else 0
 have hneed : ∀ v : Fin 13, needT v <=
     (R.filter fun c => v ∈ A c).card + (univ.filter fun t : Fin m => v ∈ A (cols t)).card := fun v => by
   dsimp only [needT]; by_cases hvP : v ∈ e.P
   · rw [if_pos hvP]
     have hbi : (univ.filter fun t : Fin m => v ∈ A (cols t)).card = ((univ \ R).filter fun c => v ∈ A c).card := by
       refine card_bij (fun t _ => cols t) ?_ ?_ ?_
       · intro t ht; exact mfr ⟨msdr (hcols_mem t), (mfp ht).2⟩
       · intro t1 _ t2 _ hEq; exact hcols_inj hEq
       · intro c hc; obtain ⟨t, ht⟩ := hcols_surj c (mem_univ c) (msdp (mfp hc).1).2
         exact ⟨t, mfr ⟨mem_univ t, ht.symm ▸ (mfp hc).2⟩, ht⟩
     rw [hbi]
     have hu : (univ.filter fun c : Fin 7 => v ∈ A c) =
         (R.filter fun c => v ∈ A c) ∪ ((univ \ R).filter fun c => v ∈ A c) := by
       ext c; simp only [mem_union, mem_filter, mem_sdiff, mem_univ, true_and]
       by_cases hcR : c ∈ R <;> simp [hcR]
     have hd : Disjoint (R.filter fun c => v ∈ A c) ((univ \ R).filter fun c => v ∈ A c) :=
       dlp fun c h1 h2 => (msdp (mfp h2).1).2 (mfp h1).1
     have hcard := congrArg Finset.card hu; rw [cuod hd, hAdeg v hvP] at hcard; exact hcard.le
   · rw [if_neg hvP]; exact Nat.zero_le _
 obtain ⟨N0, hN0_sub, hN0_match, hN0_disjS, hN0_pdisj, hN0_cov⟩ :=
   build_precover_from_base e.L e.S R N_base hNb_sub hNb_match hNb_disjS hNb_pdisj hNb_out
     A hNb_cov cols hcols_inj (fun t => (hcols_mem t).2) needT hneed hcols_stair
 have hP_rem : ∀ v ∈ e.P, ((e.L.filter fun x => x.card = 2 /\ v ∈ x) \ univ.biUnion N0).card <=
     (if v ∈ T then 6 else 5) := fun v hvP => by
   let E2 := e.L.filter fun x => x.card = 2 /\ v ∈ x
   let U0 := univ.biUnion N0
   have hsp := csdi E2 U0
   have hcov := hN0_cov v; simp only [needT, if_pos hvP] at hcov
   change (if v ∈ T then E2.card - 6 else E2.card - 5) <= (E2 ∩ U0).card at hcov
   change (E2 \ U0).card <= if v ∈ T then 6 else 5
   split_ifs at hcov ⊢ <;> omega
 rcases hT_close with hT1 | ⟨y2, hy2P, hsy2, hT2, hcond⟩
 · exact close_from_precover_T1 e hMcore N0 hN0_sub hN0_match hN0_disjS hN0_pdisj
     (fun v hvP => by have := hP_rem v hvP; rw [hT1] at this; split_ifs at this <;> omega)
     (fun v hvP hvne => by have := hP_rem v hvP; rw [hT1, if_neg (by simp [hvne])] at this; exact this)
 · exact close_from_precover_k7_T2_gen e hMcore N0 hN0_sub hN0_match hN0_disjS hN0_pdisj
     hsy2 e.hsP hy2P hcond
     (fun v hvP => by have := hP_rem v hvP; rw [hT2] at this; split_ifs at this <;> omega)
     (fun v hvP hvnot => by have := hP_rem v hvP; rw [hT2, if_neg hvnot] at this; exact this)
end E19H2H1P3Main
namespace E19H2H1P3Final
open E19H2H1P3 E19H2H1P3Close E19H2H1P3Main
lemma n3L_n4L_props (e : P3Env) (v : Fin 13) :
   let n3L := (univ.filter fun cL : Fin 7 => v ∈ e.S cL /\ e.w cL = 3).card
   let n4L := (univ.filter fun cL : Fin 7 => v ∈ e.S cL /\ e.w cL = 4).card
   n3L <= e.d3 v /\ n4L <= e.d4 v /\
   n3L + n4L = ((univ.filter fun c : Fin 7 => e.w c <= 4).filter fun c => v ∈ e.S c).card := by
 intro n3L n4L
 have hn3 : n3L <= e.d3 v := by
   have hsub : (univ.filter fun cL : Fin 7 => v ∈ e.S cL /\ e.w cL = 3) ⊆
       (e.L.filter fun b => b.card = 3 /\ v ∈ b).image (fun b =>
         if hb : b ∈ e.L3 then e.c3 ⟨b, hb⟩ else ⟨0, by omega⟩) := fun cL hcL => by
     obtain ⟨B0, hB0⟩ := ce1p (e.hlight_one cL (by have := (mfp hcL).2.2; omega))
     have hScL : e.S cL = B0.1 := by rw [e.hS_def cL, hB0, singleton_biUnion]
     have hB0c : e.c3 B0 = cL := (mfp (show B0 ∈ e.L3.attach.filter fun A => e.c3 A = cL by rw [hB0]; exact mss B0)).2
     have hB0L := (mfp (show B0.1 ∈ e.L.filter fun b => 3 <= b.card by rw [← e.hL3_def]; exact B0.2)).1
     have hB03 : B0.1.card = 3 := by rw [← hScL, ← e.hw_def cL]; exact (mfp hcL).2.2
     exact mem_image.mpr ⟨B0.1, mfr ⟨hB0L, hB03, hScL ▸ (mfp hcL).2.1⟩, by simp [B0.2, hB0c]⟩
   exact (clc hsub).trans card_image_le
 have hn4 : n4L <= e.d4 v := by
   have hsub : (univ.filter fun cL : Fin 7 => v ∈ e.S cL /\ e.w cL = 4) ⊆
       (e.L.filter fun b => b.card = 4 /\ v ∈ b).image (fun b =>
         if hb : b ∈ e.L3 then e.c3 ⟨b, hb⟩ else ⟨0, by omega⟩) := fun cL hcL => by
     obtain ⟨B0, hB0⟩ := ce1p (e.hlight_one cL (by have := (mfp hcL).2.2; omega))
     have hScL : e.S cL = B0.1 := by rw [e.hS_def cL, hB0, singleton_biUnion]
     have hB0c : e.c3 B0 = cL := (mfp (show B0 ∈ e.L3.attach.filter fun A => e.c3 A = cL by rw [hB0]; exact mss B0)).2
     have hB0L := (mfp (show B0.1 ∈ e.L.filter fun b => 3 <= b.card by rw [← e.hL3_def]; exact B0.2)).1
     have hB04 : B0.1.card = 4 := by rw [← hScL, ← e.hw_def cL]; exact (mfp hcL).2.2
     exact mem_image.mpr ⟨B0.1, mfr ⟨hB0L, hB04, hScL ▸ (mfp hcL).2.1⟩, by simp [B0.2, hB0c]⟩
   exact (clc hsub).trans card_image_le
 have hsum : n3L + n4L = ((univ.filter fun c : Fin 7 => e.w c <= 4).filter fun c => v ∈ e.S c).card := by
   have hu : ((univ.filter fun c : Fin 7 => e.w c <= 4).filter fun c => v ∈ e.S c) =
       (univ.filter fun cL : Fin 7 => v ∈ e.S cL /\ e.w cL = 3) ∪
       (univ.filter fun cL : Fin 7 => v ∈ e.S cL /\ e.w cL = 4) := by
     ext c; simp only [mem_union, mem_filter, mem_univ, true_and]
     have := e.hw_ge3 c; constructor
     · rintro ⟨h4, hS⟩; by_cases h3 : e.w c = 3; exact Or.inl ⟨hS, h3⟩; exact Or.inr ⟨hS, by omega⟩
     · rintro (⟨hS, h3⟩ | ⟨hS, h4⟩) <;> exact ⟨by omega, hS⟩
   have hd : Disjoint (univ.filter fun cL : Fin 7 => v ∈ e.S cL /\ e.w cL = 3)
       (univ.filter fun cL : Fin 7 => v ∈ e.S cL /\ e.w cL = 4) :=
     dlp fun c h1 h2 => by have := (mfp h1).2.2; have := (mfp h2).2.2; omega
   rw [hu, cuod hd]
 exact ⟨hn3, hn4, hsum⟩
lemma av_lb_full (e : P3Env) (v : Fin 13) (c : Fin 7) (hvS : v ∉ e.S c) :
   let n3L := (univ.filter fun cL : Fin 7 => v ∈ e.S cL /\ e.w cL = 3).card
   let n4L := (univ.filter fun cL : Fin 7 => v ∈ e.S cL /\ e.w cL = 4).card
   (e.w c = 6 -> e.d2 v + n3L + n4L - 6 <= e.avail v c) /\
   (e.w c = 7 -> e.d2 v + n3L + n4L - 7 <= e.avail v c) /\
   (e.w c = 8 -> e.d2 v + 2 * n3L + max n4L (if 1 <= e.d4 v then 1 else 0) - 8 <= e.avail v c) /\
   (9 <= e.w c -> e.d2 v + 2 * n3L + 3 * n4L - e.w c <= e.avail v c) := by
 intro n3L n4L
 have hbon := av_ge_full_bonus e v c hvS
 dsimp only at hbon
 have ha2 := e.ha_le2 c; have hweq := e.hw_eq c
 have hn4_le : n4L <= e.d4 v := (n3L_n4L_props e v).2.1
 refine ⟨fun hw6 => ?_, fun hw7 => ?_, fun hw8 => ?_, fun hw9 => ?_⟩
 · have h1 : 1 <= max 1 (min 2 ((if 8 <= e.w c then e.a c else 0) + (if 7 <= e.w c then e.b c else 0))) := le_max_left _ _
   have h2 : 1 <= max 1 (min 3 (max ((if 9 <= e.w c then e.a c else 0) + (if 8 <= e.w c then e.b c else 0)) (if e.a c = 2 then 1 else 0))) := le_max_left _ _
   have hm1 := Nat.mul_le_mul_left n3L h1; have hm2 := Nat.mul_le_mul_left n4L h2
   change e.d2 v + n3L * _ + n4L * _ + _ <= e.avail v c + e.w c at hbon; omega
 · have h1 : 1 <= max 1 (min 2 ((if 8 <= e.w c then e.a c else 0) + (if 7 <= e.w c then e.b c else 0))) := le_max_left _ _
   have h2 : 1 <= max 1 (min 3 (max ((if 9 <= e.w c then e.a c else 0) + (if 8 <= e.w c then e.b c else 0)) (if e.a c = 2 then 1 else 0))) := le_max_left _ _
   have hm1 := Nat.mul_le_mul_left n3L h1; have hm2 := Nat.mul_le_mul_left n4L h2
   change e.d2 v + n3L * _ + n4L * _ + _ <= e.avail v c + e.w c at hbon; omega
 · have ha_eq2 : e.a c = 2 := by omega
   have h1 : max 1 (min 2 ((if 8 <= e.w c then e.a c else 0) + (if 7 <= e.w c then e.b c else 0))) = 2 := by
     rw [if_pos (by omega), if_pos (by omega)]; omega
   have h2 : 1 <= max 1 (min 3 (max ((if 9 <= e.w c then e.a c else 0) + (if 8 <= e.w c then e.b c else 0)) 1)) := le_max_left _ _
   rw [h1, if_pos ha_eq2, if_pos ha_eq2] at hbon
   have hm2 := Nat.mul_le_mul_left n4L h2
   change e.d2 v + n3L * 2 + n4L * _ + (e.d4 v - n4L) <= e.avail v c + e.w c at hbon
   split_ifs <;> omega
 · have hm3 : 3 <= e.a c + e.b c := (m_equivs ha2 hweq (e.hw_ge3 c)).2.2.2.2.1.mpr hw9
   have h1 : max 1 (min 2 ((if 8 <= e.w c then e.a c else 0) + (if 7 <= e.w c then e.b c else 0))) = 2 := by
     rw [if_pos (by omega), if_pos (by omega)]; omega
   have h2 : max 1 (min 3 (max ((if 9 <= e.w c then e.a c else 0) + (if 8 <= e.w c then e.b c else 0)) (if e.a c = 2 then 1 else 0))) = 3 := by
     rw [if_pos hw9, if_pos (by omega)]; omega
   rw [h1, h2] at hbon
   change e.d2 v + n3L * 2 + n4L * 3 + _ <= e.avail v c + e.w c at hbon; omega
lemma p3_union_pair (e : P3Env) (v : Fin 13) (c1 c2 : Fin 7) (hne : c1 ≠ c2) :
   e.d2 v - e.m c1 * e.m c2 <=
     ((((e.L.filter fun x => x.card = 2 /\ v ∈ x).biUnion fun x => x.erase v) \ e.S c1) ∪
      (((e.L.filter fun x => x.card = 2 /\ v ∈ x).biUnion fun x => x.erase v) \ e.S c2)).card := by
 have h := avail_union_pair_bound e.L e.L3 e.hL3_def e.hlin e.c3 e.S e.hS_def v c1 c2 hne
 have hm1 := color_block_count_eq_a_add_b e.L e.L3 e.hL3_def e.hb4 e.c3 c1
 have hm2 := color_block_count_eq_a_add_b e.L e.L3 e.hL3_def e.hb4 e.c3 c2
 rw [← e.ha_def c1, ← e.hb_def c1] at hm1
 rw [← e.ha_def c2, ← e.hb_def c2] at hm2
 rw [hm1, hm2] at h; exact h
lemma mk_nb2 (e : P3Env) (R : Finset (Fin 7)) (A : Fin 7 -> (Finset (Fin 13)))
   {c1 c2 : Fin 7} (h12 : c1 ≠ c2) (hReq : R = {c1, c2})
   (S1 S2 : Finset (Finset (Fin 13)))
   (hsub1 : S1 ⊆ e.L.filter fun x => x.card = 2) (hsub2 : S2 ⊆ e.L.filter fun x => x.card = 2)
   (hm1 : ∀ f1 ∈ S1, ∀ f2 ∈ S1, f1 ≠ f2 -> Disjoint f1 f2)
   (hm2 : ∀ f1 ∈ S2, ∀ f2 ∈ S2, f1 ≠ f2 -> Disjoint f1 f2)
   (hS1 : ∀ f ∈ S1, Disjoint f (e.S c1)) (hS2 : ∀ f ∈ S2, Disjoint f (e.S c2))
   (hd12 : Disjoint S1 S2)
   (hcov1 : ∀ v ∈ A c1, ∃ f ∈ S1, v ∈ f) (hcov2 : ∀ v ∈ A c2, ∃ f ∈ S2, v ∈ f) :
   ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
     (∀ c, N_base c ⊆ e.L.filter fun x => x.card = 2) /\
     (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
     (∀ c, ∀ x ∈ N_base c, Disjoint x (e.S c)) /\
     (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
     (∀ c, c ∉ R -> N_base c = ∅) /\
     (∀ c ∈ R, ∀ v ∈ A c, ∃ x ∈ N_base c, v ∈ x) := by
 let Nb : Fin 7 -> Finset (Finset (Fin 13)) := fun c => if c = c1 then S1 else if c = c2 then S2 else ∅
 refine ⟨Nb, ?_, ?_, ?_, ?_, ?_, ?_⟩
 · intro c; dsimp only [Nb]; split_ifs; exact hsub1; exact hsub2; exact empty_subset _
 · intro c f1 hf1 f2 hf2 hne; dsimp only [Nb] at hf1 hf2; split_ifs at hf1 hf2
   · exact hm1 f1 hf1 f2 hf2 hne
   · exact hm2 f1 hf1 f2 hf2 hne
   · exact absurd hf1 (nme f1)
 · intro c f hf; dsimp only [Nb] at hf; split_ifs at hf with h1 h2
   · subst h1; exact hS1 f hf
   · subst h2; exact hS2 f hf
   · exact absurd hf (nme f)
 · intro j1 j2 hne; dsimp only [Nb]
   by_cases h1a : j1 = c1
   · rw [if_pos h1a]; by_cases h2a : j2 = c1
     · exact absurd (h1a.trans h2a.symm) hne
     · rw [if_neg h2a]; by_cases h2b : j2 = c2
       · rw [if_pos h2b]; exact hd12
       · rw [if_neg h2b]; exact disjoint_empty_right _
   · rw [if_neg h1a]; by_cases h1b : j1 = c2
     · rw [if_pos h1b]; by_cases h2a : j2 = c1
       · rw [if_pos h2a]; exact hd12.symm
       · rw [if_neg h2a]; by_cases h2b : j2 = c2
         · exact absurd (h1b.trans h2b.symm) hne
         · rw [if_neg h2b]; exact disjoint_empty_right _
     · rw [if_neg h1b]; exact disjoint_empty_left _
 · intro c hc; dsimp only [Nb]; rw [hReq] at hc
   rw [if_neg (fun (h : c = c1) => hc (h ▸ mis _ _)),
       if_neg (fun (h : c = c2) => hc (h ▸ mim (mss _)))]
 · intro c hc v hv; rw [hReq] at hc; rcases mimp hc with rfl | hc'
   · simp only [Nb, if_pos rfl]; exact hcov1 v hv
   · rw [msmp hc'] at hv ⊢; simp only [Nb, if_neg h12.symm, ↓reduceIte]; exact hcov2 v hv
lemma mk_nb3 (e : P3Env) (R : Finset (Fin 7)) (A : Fin 7 -> (Finset (Fin 13)))
   {c1 c2 c3 : Fin 7} (h12 : c1 ≠ c2) (h13 : c1 ≠ c3) (h23 : c2 ≠ c3) (hReq : R = {c1, c2, c3})
   (S1 S2 S3 : Finset (Finset (Fin 13)))
   (hsub1 : S1 ⊆ e.L.filter fun x => x.card = 2) (hsub2 : S2 ⊆ e.L.filter fun x => x.card = 2) (hsub3 : S3 ⊆ e.L.filter fun x => x.card = 2)
   (hm1 : ∀ f1 ∈ S1, ∀ f2 ∈ S1, f1 ≠ f2 -> Disjoint f1 f2)
   (hm2 : ∀ f1 ∈ S2, ∀ f2 ∈ S2, f1 ≠ f2 -> Disjoint f1 f2)
   (hm3 : ∀ f1 ∈ S3, ∀ f2 ∈ S3, f1 ≠ f2 -> Disjoint f1 f2)
   (hS1 : ∀ f ∈ S1, Disjoint f (e.S c1)) (hS2 : ∀ f ∈ S2, Disjoint f (e.S c2)) (hS3 : ∀ f ∈ S3, Disjoint f (e.S c3))
   (hd12 : Disjoint S1 S2) (hd13 : Disjoint S1 S3) (hd23 : Disjoint S2 S3)
   (hcov1 : ∀ v ∈ A c1, ∃ f ∈ S1, v ∈ f) (hcov2 : ∀ v ∈ A c2, ∃ f ∈ S2, v ∈ f) (hcov3 : ∀ v ∈ A c3, ∃ f ∈ S3, v ∈ f) :
   ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
     (∀ c, N_base c ⊆ e.L.filter fun x => x.card = 2) /\
     (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
     (∀ c, ∀ x ∈ N_base c, Disjoint x (e.S c)) /\
     (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
     (∀ c, c ∉ R -> N_base c = ∅) /\
     (∀ c ∈ R, ∀ v ∈ A c, ∃ x ∈ N_base c, v ∈ x) := by
 let Nb : Fin 7 -> Finset (Finset (Fin 13)) := fun c => if c = c1 then S1 else if c = c2 then S2 else if c = c3 then S3 else ∅
 refine ⟨Nb, ?_, ?_, ?_, ?_, ?_, ?_⟩
 · intro c; dsimp only [Nb]; split_ifs; exact hsub1; exact hsub2; exact hsub3; exact empty_subset _
 · intro c f1 hf1 f2 hf2 hne; dsimp only [Nb] at hf1 hf2; split_ifs at hf1 hf2
   · exact hm1 f1 hf1 f2 hf2 hne
   · exact hm2 f1 hf1 f2 hf2 hne
   · exact hm3 f1 hf1 f2 hf2 hne
   · exact absurd hf1 (nme f1)
 · intro c f hf; dsimp only [Nb] at hf; split_ifs at hf with h1 h2 h3
   · subst h1; exact hS1 f hf
   · subst h2; exact hS2 f hf
   · subst h3; exact hS3 f hf
   · exact absurd hf (nme f)
 · intro j1 j2 hne; dsimp only [Nb]
   by_cases h1a : j1 = c1
   · rw [if_pos h1a]; by_cases h2a : j2 = c1
     · exact absurd (h1a.trans h2a.symm) hne
     · rw [if_neg h2a]; by_cases h2b : j2 = c2
       · rw [if_pos h2b]; exact hd12
       · rw [if_neg h2b]; by_cases h2c : j2 = c3
         · rw [if_pos h2c]; exact hd13
         · rw [if_neg h2c]; exact disjoint_empty_right _
   · rw [if_neg h1a]; by_cases h1b : j1 = c2
     · rw [if_pos h1b]; by_cases h2a : j2 = c1
       · rw [if_pos h2a]; exact hd12.symm
       · rw [if_neg h2a]; by_cases h2b : j2 = c2
         · exact absurd (h1b.trans h2b.symm) hne
         · rw [if_neg h2b]; by_cases h2c : j2 = c3
           · rw [if_pos h2c]; exact hd23
           · rw [if_neg h2c]; exact disjoint_empty_right _
     · rw [if_neg h1b]; by_cases h1c : j1 = c3
       · rw [if_pos h1c]; by_cases h2a : j2 = c1
         · rw [if_pos h2a]; exact hd13.symm
         · rw [if_neg h2a]; by_cases h2b : j2 = c2
           · rw [if_pos h2b]; exact hd23.symm
           · rw [if_neg h2b]; by_cases h2c : j2 = c3
             · exact absurd (h1c.trans h2c.symm) hne
             · rw [if_neg h2c]; exact disjoint_empty_right _
       · rw [if_neg h1c]; exact disjoint_empty_left _
 · intro c hc; dsimp only [Nb]; rw [hReq] at hc
   rw [if_neg (fun (h : c = c1) => hc (h ▸ mis _ _)),
       if_neg (fun (h : c = c2) => hc (h ▸ mim (mis _ _))),
       if_neg (fun (h : c = c3) => hc (h ▸ mim (mim (mss _))))]
 · intro c hc v hv; rw [hReq] at hc; rcases mimp hc with rfl | hc'
   · simp only [Nb, if_pos rfl]; exact hcov1 v hv
   · rcases mimp hc' with rfl | hc''
     · simp only [Nb, if_neg h12.symm, ↓reduceIte]; exact hcov2 v hv
     · rw [msmp hc''] at hv ⊢; simp only [Nb, if_neg h13.symm, if_neg h23.symm, ↓reduceIte]; exact hcov3 v hv
lemma w8_card_le2 (e : P3Env) : (univ.filter fun c : Fin 7 => e.w c = 8).card <= 2 := by
 let W8 := univ.filter fun c : Fin 7 => e.w c = 8
 have h1 : 2 * W8.card <= ∑ c ∈ W8, e.a c :=
   (by simp [mul_comm] : 2 * W8.card = ∑ _c ∈ W8, 2).trans_le
     (sls fun c hc => by have := e.hw_eq c; have := e.ha_le2 c; have := (mfp hc).2; omega)
 have h2 : ∑ c ∈ W8, e.a c <= ∑ c : Fin 7, e.a c :=
   sum_le_sum_of_subset_of_nonneg (suniv W8) (fun _ _ _ => Nat.zero_le _)
 have h5 := e.hsum_a; change W8.card <= 2; omega
lemma mem_X_of_edge (e : P3Env) {p q : Fin 13} (hpq : p ≠ q)
   (hedge : ({p, q} : (Finset (Fin 13))) ∈ e.L.filter fun x => x.card = 2)
   (c : Fin 7) (hqS : q ∉ e.S c) :
   q ∈ ((e.L.filter fun x => x.card = 2 /\ p ∈ x).biUnion fun x => x.erase p) \ e.S c :=
 msdr ⟨mbur ⟨{p, q}, mfr ⟨(mfp hedge).1, (mfp hedge).2, mis _ _⟩,
   memr ⟨hpq.symm, mim (mss _)⟩⟩, hqS⟩
lemma deg_R_bound_of_all_light (e : P3Env) (T : (Finset (Fin 13))) (A : Fin 7 -> (Finset (Fin 13)))
   (hAdeg : ∀ v ∈ e.P, (univ.filter fun c : Fin 7 => v ∈ A c).card =
     (if v ∈ T then e.d2 v - 6 else e.d2 v - 5))
   (R : Finset (Fin 7)) (hR_nolg : ∀ c ∈ R, 6 <= e.w c)
   {v : Fin 13} (hvP : v ∈ e.P)
   (hall_lg : ∀ k : Fin 7, e.w k <= 4 -> v ∉ e.S k -> v ∈ A k) :
   let Lg := univ.filter fun c : Fin 7 => e.w c <= 4
   let n3L := (univ.filter fun cL : Fin 7 => v ∈ e.S cL /\ e.w cL = 3).card
   let n4L := (univ.filter fun cL : Fin 7 => v ∈ e.S cL /\ e.w cL = 4).card
   (R.filter fun c => v ∈ A c).card + (Lg.card - (n3L + n4L)) <=
     (if v ∈ T then e.d2 v - 6 else e.d2 v - 5) := by
 intro Lg n3L n4L
 let LgAv := Lg.filter fun k => v ∉ e.S k
 have hdj : Disjoint (R.filter fun c => v ∈ A c) LgAv := dlp fun c h1 h2 => by
   have := hR_nolg c (mfp h1).1; have := (mfp (mfp h2).1).2; omega
 have hsub : (R.filter fun c => v ∈ A c) ∪ LgAv ⊆ univ.filter fun c : Fin 7 => v ∈ A c := fun c hc => by
   rcases mump hc with h1 | h2
   · exact mfr ⟨mem_univ c, (mfp h1).2⟩
   · exact mfr ⟨mem_univ c, hall_lg c (mfp (mfp h2).1).2 (mfp h2).2⟩
 have hLg_sp : LgAv.card + (Lg.filter fun k => v ∈ e.S k).card = Lg.card := by
   have hu : Lg = LgAv ∪ (Lg.filter fun k => v ∈ e.S k) := by
     ext k; simp only [LgAv, mem_union, mem_filter]
     by_cases hkS : v ∈ e.S k <;> simp [hkS]
   have hd : Disjoint LgAv (Lg.filter fun k => v ∈ e.S k) := dlp fun k h1 h2 => (mfp h1).2 (mfp h2).2
   rw [← cuod hd, ← hu]
 have hn := (n3L_n4L_props e v).2.2
 have hc := clc hsub; rw [cuod hdj, hAdeg v hvP] at hc
 change n3L + n4L = (Lg.filter fun k => v ∈ e.S k).card at hn
 omega
lemma branchA_no_1v_wle8_core (e : P3Env) (T : (Finset (Fin 13))) (hsT : e.s ∈ T)
   (hLg2 : 2 <= (univ.filter fun c : Fin 7 => e.w c <= 4).card)
   (A : Fin 7 -> (Finset (Fin 13)))
   (hAdeg : ∀ v ∈ e.P, (univ.filter fun c : Fin 7 => v ∈ A c).card =
     (if v ∈ T then e.d2 v - 6 else e.d2 v - 5))
   (Rv : Finset (Fin 7)) (hRv2 : 2 <= Rv.card)
   (hRv_w : ∀ c ∈ Rv, 6 <= e.w c /\ e.w c <= 8)
   {v : Fin 13} (hvP : v ∈ e.P)
   (hv_in : ∀ c ∈ Rv, v ∈ A c) (hv_notS : ∀ c ∈ Rv, v ∉ e.S c)
   (hv_lg : ∀ k : Fin 7, e.w k <= 4 -> v ∉ e.S k -> v ∈ A k)
   (hv_stuck : ∀ c ∈ Rv, e.avail v c <= Rv.card - 1) :
   False := by
 have hdeg := deg_R_bound_of_all_light e T A hAdeg Rv (fun c hc => (hRv_w c hc).1) hvP hv_lg
 rw [filter_true_of_mem hv_in] at hdeg
 have ⟨hn3, hn4, _⟩ := n3L_n4L_props e v
 have htype : (e.d4 v = 0 /\ e.d3 v = 0 /\ e.d2 v = 12 /\ decide (v ∈ T) = true) \/
     (e.d4 v = 0 /\ e.d3 v = 1 /\ e.d2 v = 10 /\ decide (v ∈ T) = true) \/
     (e.d4 v = 1 /\ e.d3 v = 0 /\ e.d2 v = 9) \/
     (e.d4 v = 0 /\ e.d3 v = 2 /\ e.d2 v = 8) \/
     (e.d4 v = 1 /\ e.d3 v = 1 /\ e.d2 v = 7) := by
   rcases e.htypes v hvP with ⟨h4,h3,h2⟩ | ⟨h4,h3,h2⟩ | ⟨h4,h3,h2⟩ | ⟨h4,h3,h2⟩ | ⟨h4,h3,h2⟩
   · exact Or.inl ⟨h4, h3, h2, decide_eq_true (e.hs10 v hvP (by change 10 <= e.d2 v; omega) ▸ hsT)⟩
   · exact Or.inr (Or.inl ⟨h4, h3, h2, decide_eq_true (e.hs10 v hvP (by change 10 <= e.d2 v; omega) ▸ hsT)⟩)
   · exact Or.inr (Or.inr (Or.inl ⟨h4, h3, h2⟩))
   · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, h3, h2⟩)))
   · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h4, h3, h2⟩)))
 have hdeg' : Rv.card + ((univ.filter fun c : Fin 7 => e.w c <= 4).card -
     ((univ.filter fun cL : Fin 7 => v ∈ e.S cL /\ e.w cL = 3).card +
      (univ.filter fun cL : Fin 7 => v ∈ e.S cL /\ e.w cL = 4).card)) <=
     (if decide (v ∈ T) then e.d2 v - 6 else e.d2 v - 5) := by
   simpa [Bool.cond_decide] using hdeg
 have hw_all8 : ∀ c ∈ Rv, e.w c = 8 /\ Rv.card = 3 := fun c hc => by
   have ⟨hlb6, hlb7, hlb8, _⟩ := av_lb_full e v c (hv_notS c hc)
   have h := arith_wle8_sl0 htype hn3 hn4 hLg2 (hRv_w c hc).1 (hRv_w c hc).2 hRv2 hdeg' hlb6 hlb7 hlb8 (hv_stuck c hc)
   exact ⟨h.2.2.2.2.2.1, h.2.2.2.2.1⟩
 have hsub : Rv ⊆ univ.filter fun c : Fin 7 => e.w c = 8 := fun c hc => mfr ⟨mem_univ c, (hw_all8 c hc).1⟩
 obtain ⟨c0, hc0⟩ := cp_p (by omega : 0 < Rv.card)
 have h3 := (hw_all8 c0 hc0).2
 have hle2 := w8_card_le2 e
 have := clc hsub; omega
lemma branchA_no_1v_lg3 (e : P3Env) (T : (Finset (Fin 13))) (hsT : e.s ∈ T)
   (hLg3 : 3 <= (univ.filter fun c : Fin 7 => e.w c <= 4).card)
   (A : Fin 7 -> (Finset (Fin 13)))
   (hAdeg : ∀ v ∈ e.P, (univ.filter fun c : Fin 7 => v ∈ A c).card =
     (if v ∈ T then e.d2 v - 6 else e.d2 v - 5))
   (Rv : Finset (Fin 7)) (hRv2 : 2 <= Rv.card)
   (hRv_w : ∀ c ∈ Rv, 6 <= e.w c /\ e.w c <= 11)
   {v : Fin 13} (hvP : v ∈ e.P)
   (hv_in : ∀ c ∈ Rv, v ∈ A c) (hv_notS : ∀ c ∈ Rv, v ∉ e.S c)
   (hv_lg : ∀ k : Fin 7, e.w k <= 4 -> v ∉ e.S k -> v ∈ A k)
   (hv_stuck : ∀ c ∈ Rv, e.avail v c <= Rv.card - 1) :
   False := by
 have hdeg := deg_R_bound_of_all_light e T A hAdeg Rv (fun c hc => (hRv_w c hc).1) hvP hv_lg
 rw [filter_true_of_mem hv_in] at hdeg
 have ⟨hn3, hn4, _⟩ := n3L_n4L_props e v
 have htype : (e.d4 v = 0 /\ e.d3 v = 0 /\ e.d2 v = 12 /\ decide (v ∈ T) = true) \/
     (e.d4 v = 0 /\ e.d3 v = 1 /\ e.d2 v = 10 /\ decide (v ∈ T) = true) \/
     (e.d4 v = 1 /\ e.d3 v = 0 /\ e.d2 v = 9) \/
     (e.d4 v = 0 /\ e.d3 v = 2 /\ e.d2 v = 8) \/
     (e.d4 v = 1 /\ e.d3 v = 1 /\ e.d2 v = 7) := by
   rcases e.htypes v hvP with ⟨h4,h3,h2⟩ | ⟨h4,h3,h2⟩ | ⟨h4,h3,h2⟩ | ⟨h4,h3,h2⟩ | ⟨h4,h3,h2⟩
   · exact Or.inl ⟨h4, h3, h2, decide_eq_true (e.hs10 v hvP (by change 10 <= e.d2 v; omega) ▸ hsT)⟩
   · exact Or.inr (Or.inl ⟨h4, h3, h2, decide_eq_true (e.hs10 v hvP (by change 10 <= e.d2 v; omega) ▸ hsT)⟩)
   · exact Or.inr (Or.inr (Or.inl ⟨h4, h3, h2⟩))
   · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, h3, h2⟩)))
   · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h4, h3, h2⟩)))
 have hdeg' : Rv.card + ((univ.filter fun c : Fin 7 => e.w c <= 4).card -
     ((univ.filter fun cL : Fin 7 => v ∈ e.S cL /\ e.w cL = 3).card +
      (univ.filter fun cL : Fin 7 => v ∈ e.S cL /\ e.w cL = 4).card)) <=
     (if decide (v ∈ T) then e.d2 v - 6 else e.d2 v - 5) := by
   simpa [Bool.cond_decide] using hdeg
 have hRv_all_M3 : ∀ c ∈ Rv, 9 <= e.w c := fun c hc => by
   by_contra hlt
   have ⟨hlb6, hlb7, hlb8, _⟩ := av_lb_full e v c (hv_notS c hc)
   have h := arith_wle8_sl0 htype hn3 hn4 (by omega) (hRv_w c hc).1 (by omega) hRv2 hdeg' hlb6 hlb7 hlb8 (hv_stuck c hc)
   omega
 have hM3_le : Rv.card + 1 <= (univ.filter fun c : Fin 7 => e.w c <= 4).card := by
   let M3 := univ.filter fun c : Fin 7 => 3 <= e.m c
   let Lg := univ.filter fun c : Fin 7 => e.w c <= 4
   have hRvM3 : Rv ⊆ M3 := fun c hc => mfr ⟨mem_univ c, (m_equivs (e.ha_le2 c) (e.hw_eq c) (e.hw_ge3 c)).2.2.2.2.1.mpr (hRv_all_M3 c hc)⟩
   have hdj : Disjoint M3 Lg := dlp fun c h1 h2 => by
     have := (m_equivs (e.ha_le2 c) (e.hw_eq c) (e.hw_ge3 c)).2.2.1.mpr (mfp h2).2
     have := (mfp h1).2; dsimp only [P3Env.m] at *; omega
   have hsum := e.hsum_m; have h13 := e.hL3_hi
   have hpart : ∑ c : Fin 7, e.m c = (∑ c ∈ M3, e.m c) + (∑ c ∈ Lg, e.m c) + ∑ c ∈ (univ \ (M3 ∪ Lg)), e.m c := by
     rw [← sum_union hdj, ← sum_union disjoint_sdiff]; congr 1; ext c; simp [M3, Lg]
   have h1 : 3 * M3.card <= ∑ c ∈ M3, e.m c :=
     (by simp [mul_comm] : 3 * M3.card = ∑ _c ∈ M3, 3).trans_le (sls fun c hc => (mfp hc).2)
   have h2 : Lg.card <= ∑ c ∈ Lg, e.m c :=
     (by simp : Lg.card = ∑ _c ∈ Lg, 1).trans_le (sls fun c _ => e.hm_ge1 c)
   have hcomp : (univ \ (M3 ∪ Lg)).card = 7 - M3.card - Lg.card := by
     rw [csds (suniv _), cuod hdj, cuniv, cfin]
     have : M3.card + Lg.card <= 7 := by rw [← cuod hdj]; exact (clc (suniv _)).trans (by rw [cuniv, cfin])
     omega
   have h3 : 2 * (7 - M3.card - Lg.card) <= ∑ c ∈ univ \ (M3 ∪ Lg), e.m c := by
     calc 2 * (7 - M3.card - Lg.card) = ∑ _c ∈ univ \ (M3 ∪ Lg), 2 := by simp [hcomp, mul_comm]
       _ <= _ := sls fun c hc => by
           have hnot : c ∉ M3 ∪ Lg := (msdp hc).2
           have hgt4 : 5 <= e.w c := by by_contra h; exact hnot (mur_ _ (mfr ⟨mem_univ c, by omega⟩))
           have h6 : 6 <= e.w c := by have := (m_equivs (e.ha_le2 c) (e.hw_eq c) (e.hw_ge3 c)).1; omega
           exact (m_equivs (e.ha_le2 c) (e.hw_eq c) (e.hw_ge3 c)).2.2.2.1.mpr h6
   have hle := clc hRvM3; change Rv.card + 1 <= Lg.card; omega
 have hRv_eq2 : Rv.card = 2 /\
     (∀ w av : ℕ, w <= 11 -> e.d2 v + 2 * (univ.filter fun cL : Fin 7 => v ∈ e.S cL /\ e.w cL = 3).card +
       3 * (univ.filter fun cL : Fin 7 => v ∈ e.S cL /\ e.w cL = 4).card - w <= av -> av <= Rv.card - 1 -> w = 11) := by
   generalize h_d4 : e.d4 v = d4 at htype hn4
   generalize h_d3 : e.d3 v = d3 at htype hn3
   generalize h_d2 : e.d2 v = d2 at htype hdeg' ⊢
   generalize h_n3 : (univ.filter fun cL : Fin 7 => v ∈ e.S cL /\ e.w cL = 3).card = n3 at hn3 hdeg' ⊢
   generalize h_n4 : (univ.filter fun cL : Fin 7 => v ∈ e.S cL /\ e.w cL = 4).card = n4 at hn4 hdeg' ⊢
   generalize h_lg : (univ.filter fun c : Fin 7 => e.w c <= 4).card = lg at hLg3 hdeg' hM3_le
   generalize h_rv : Rv.card = rv at hRv2 hdeg' hM3_le ⊢
   generalize h_inT : decide (v ∈ T) = inT at htype hdeg'
   rcases htype with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
   · simp at hdeg'; exact ⟨by omega, fun w av _ _ _ => by omega⟩
   · simp at hdeg'; exact ⟨by omega, fun w av _ _ _ => by omega⟩
   · cases inT <;> (simp at hdeg'; exact ⟨by omega, fun w av _ _ _ => by omega⟩)
   · cases inT <;> (simp at hdeg'; exact ⟨by omega, fun w av _ _ _ => by omega⟩)
   · cases inT <;> (simp at hdeg'; omega)
 obtain ⟨c1, c2, h12, hRveq⟩ := ce2p hRv_eq2.1
 have hc1 : c1 ∈ Rv := hRveq ▸ mis _ _
 have hc2 : c2 ∈ Rv := hRveq ▸ mim (mss _)
 have hall11 : ∀ c ∈ Rv, e.w c = 11 := fun c hc =>
   hRv_eq2.2 (e.w c) (e.avail v c) (hRv_w c hc).2 ((av_lb_full e v c (hv_notS c hc)).2.2.2 (hRv_all_M3 c hc)) (hv_stuck c hc)
 exact no_11_11 e v c1 c2 h12 (hv_notS c1 hc1) (hv_notS c2 hc2) (hall11 c1 hc1) (hall11 c2 hc2)
lemma stuck_pair_char (e : P3Env) (A : Fin 7 -> (Finset (Fin 13))) (R : Finset (Fin 7))
   {c : Fin 7} (hcR : c ∈ R) (hstuck : ¬ CanLastP3 e A R c)
   {p q : Fin 13} (hpq : p ≠ q) (hAc : A c = {p, q}) :
   let dp := (R.filter fun c' => p ∈ A c').card
   let dq := (R.filter fun c' => q ∈ A c').card
   e.avail p c <= dp - 1 \/ e.avail q c <= dq - 1 \/ (e.avail p c <= dp /\ e.avail q c <= dq) := by
 intro dp dq
 have hp_in : p ∈ A c := hAc ▸ mis _ _
 have hq_in : q ∈ A c := hAc ▸ mim (mss _)
 have hdp_er : ((R.erase c).filter fun c' => p ∈ A c').card = dp - 1 := by
   have h1 : (R.erase c).filter (fun c' => p ∈ A c') = (R.filter fun c' => p ∈ A c').erase c := by
     ext x; simp [mem_filter, mem_erase, and_assoc]
   rw [h1, ceom (mfr ⟨hcR, hp_in⟩)]
 have hdq_er : ((R.erase c).filter fun c' => q ∈ A c').card = dq - 1 := by
   have h1 : (R.erase c).filter (fun c' => q ∈ A c') = (R.filter fun c' => q ∈ A c').erase c := by
     ext x; simp [mem_filter, mem_erase, and_assoc]
   rw [h1, ceom (mfr ⟨hcR, hq_in⟩)]
 have hdp_pos : 1 <= dp := cp_r ⟨c, mfr ⟨hcR, hp_in⟩⟩
 have hdq_pos : 1 <= dq := cp_r ⟨c, mfr ⟨hcR, hq_in⟩⟩
 by_contra hnot; push Not at hnot
 obtain ⟨hp1, hq1, hpq2⟩ := hnot
 by_cases hp2 : dp + 1 <= e.avail p c
 · refine hstuck ⟨2, ![q, p], fun i j hEq => by fin_cases i <;> fin_cases j <;> simp_all [hpq.symm], ?_, fun i => ?_⟩
   · ext x; simp [hAc, Fin.exists_fin_two]; tauto
   · fin_cases i
     · change 0 + 1 + ((R.erase c).filter fun c' => q ∈ A c').card <= e.avail q c; rw [hdq_er]; omega
     · change 1 + 1 + ((R.erase c).filter fun c' => p ∈ A c').card <= e.avail p c; rw [hdp_er]; omega
 · have hq2 : dq + 1 <= e.avail q c := by
     have := hpq2 (by omega); omega
   refine hstuck ⟨2, ![p, q], fun i j hEq => by fin_cases i <;> fin_cases j <;> simp_all [hpq], ?_, fun i => ?_⟩
   · ext x; simp [hAc, Fin.exists_fin_two]; tauto
   · fin_cases i
     · change 0 + 1 + ((R.erase c).filter fun c' => p ∈ A c').card <= e.avail p c; rw [hdp_er]; omega
     · change 1 + 1 + ((R.erase c).filter fun c' => q ∈ A c').card <= e.avail q c; rw [hdq_er]; omega
lemma stuck_single_char (e : P3Env) (A : Fin 7 -> (Finset (Fin 13))) (R : Finset (Fin 7))
   {c : Fin 7} (hcR : c ∈ R) (hstuck : ¬ CanLastP3 e A R c)
   {v : Fin 13} (hAc : A c = {v}) :
   e.avail v c <= (R.filter fun c' => v ∈ A c').card - 1 := by
 have hv_in : v ∈ A c := hAc ▸ mss v
 have hdv_er : ((R.erase c).filter fun c' => v ∈ A c').card = (R.filter fun c' => v ∈ A c').card - 1 := by
   have h1 : (R.erase c).filter (fun c' => v ∈ A c') = (R.filter fun c' => v ∈ A c').erase c := by
     ext x; simp [mem_filter, mem_erase, and_assoc]
   rw [h1, ceom (mfr ⟨hcR, hv_in⟩)]
 have hpos : 1 <= (R.filter fun c' => v ∈ A c').card := cp_r ⟨c, mfr ⟨hcR, hv_in⟩⟩
 by_contra hgt
 refine hstuck ⟨1, fun _ => v, fun i j _ => Subsingleton.elim i j, by ext x; simp [hAc], fun i => ?_⟩
 fin_cases i; simp only [Fin.val_zero, hdv_er]; omega
set_option maxHeartbeats 600000 in
lemma branchA_wle8_sl_char (e : P3Env) (T : (Finset (Fin 13))) (hsT : e.s ∈ T)
   (hLg2 : 2 <= (univ.filter fun c : Fin 7 => e.w c <= 4).card)
   (A : Fin 7 -> (Finset (Fin 13)))
   (hAsub : ∀ c, A c ⊆ e.P)
   (hAav : ∀ c, ∀ v ∈ A c, 1 <= e.avail v c /\ e.w c <= 11)
   (hAdeg : ∀ v ∈ e.P, (univ.filter fun c : Fin 7 => v ∈ A c).card =
     (if v ∈ T then e.d2 v - 6 else e.d2 v - 5))
   (hAcap : ∀ c, (A c).card <= cap1 e c)
   (hAphi : ∀ v ∈ e.P, ∀ j1 j2 : Fin 7, j1 ≠ j2 ->
     v ∈ A j1 -> 1 <= e.avail v j2 -> e.w j2 <= 11 -> v ∉ A j2 -> (A j2).card + 1 <= cap1 e j2 ->
     2 * (A j1).card + 3 * e.avail v j2 <= 2 * ((A j2).card + 1) + 3 * e.avail v j1)
   (R : Finset (Fin 7)) (hstuck : ∀ c ∈ R, ¬ CanLastP3 e A R c) :
   let Lg := univ.filter fun c : Fin 7 => e.w c <= 4
   let deg := fun v : Fin 13 => (R.filter fun c => v ∈ A c).card
   (∀ c ∈ R, 6 <= e.w c /\ e.w c <= 11 /\ (A c).Nonempty /\ (A c).card <= 2) /\
   (∀ c ∈ R, ∀ v ∈ A c, e.w c <= 8 -> e.avail v c <= deg v - 1 ->
     e.d2 v = 9 /\ v ∉ T /\ Lg.card = 2 /\
     (univ.filter fun cL : Fin 7 => v ∈ e.S cL /\ e.w cL = 4).card = 1 /\
     deg v = 3 /\ e.w c = 8 /\ e.avail v c = 2) /\
   (∀ c ∈ R, ∀ v ∈ A c, v ∈ T -> e.w c <= 8 -> e.avail v c <= deg v ->
     Lg.card = 2 /\ e.w c = 8 /\ deg v = 2 /\ e.avail v c = 2 /\
     ((e.d2 v = 10 /\ (univ.filter fun cL : Fin 7 => v ∈ e.S cL /\ e.w cL = 3).card = 0) \/
      (e.d2 v = 9 /\ (univ.filter fun cL : Fin 7 => v ∈ e.S cL /\ e.w cL = 4).card = 1))) := by
 intro Lg deg
 change 2 <= Lg.card at hLg2
 have hcap_lg : ∀ k, e.w k <= 4 -> 3 <= cap1 e k := fun k h => by dsimp only [cap1]; rw [if_pos h]
 have hAphi' : ∀ v ∈ e.P, ∀ j1 j2 : Fin 7, j1 ≠ j2 -> v ∈ A j1 -> 1 <= e.avail v j2 -> v ∉ A j2 ->
     (A j2).card + 1 <= cap1 e j2 ->
     2 * (A j1).card + 3 * e.avail v j2 <= 2 * ((A j2).card + 1) + 3 * e.avail v j1 :=
   fun v hvP j1 j2 hne hv1 hav2 hv2 hcap2 => by
     have hw11 : e.w j2 <= 11 := by
       by_contra hgt; dsimp only [cap1] at hcap2; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hcap2; omega
     exact hAphi v hvP j1 j2 hne hv1 hav2 hw11 hv2 hcap2
 have hnolg := (peel_core_props e T hsT A (cap1 e) hcap_lg hAsub (fun c v hv => (hAav c v hv).1) hAdeg hAphi' R hstuck).1
 have hR_basic : ∀ c ∈ R, 6 <= e.w c /\ e.w c <= 11 /\ (A c).Nonempty /\ (A c).card <= 2 := fun c hcR => by
   have h6 := hnolg c hcR
   have hne : (A c).Nonempty := by
     by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
     exact hstuck c hcR ⟨0, Fin.elim0, fun i => Fin.elim0 i, by simp [hemp], fun i => Fin.elim0 i⟩
   obtain ⟨v0, hv0⟩ := hne
   have h11 := (hAav c v0 hv0).2
   have hle2 : (A c).card <= 2 := (hAcap c).trans (by dsimp only [cap1]; rw [if_neg (by omega)]; split_ifs <;> omega)
   exact ⟨h6, h11, ⟨v0, hv0⟩, hle2⟩
 have hnotS : ∀ c ∈ R, ∀ v ∈ A c, v ∉ e.S c := fun c _ v hv hS => by
   have h0 : e.avail v c = 0 := by
     rw [P3Env.avail, card_eq_zero, eq_empty_iff_forall_notMem]
     intro x hx; exact dl_p (mfp hx).2 (mfp (mfp hx).1).2.2 hS
   have := (hAav c v hv).1; omega
 have htight_deg : ∀ c ∈ R, ∀ v ∈ A c, e.avail v c <= deg v ->
     deg v + (Lg.card - ((univ.filter fun cL : Fin 7 => v ∈ e.S cL /\ e.w cL = 3).card +
       (univ.filter fun cL : Fin 7 => v ∈ e.S cL /\ e.w cL = 4).card)) <=
     (if v ∈ T then e.d2 v - 6 else e.d2 v - 5) := fun c hcR v hv hle => by
   have hpos : 1 <= deg v := cp_r ⟨c, mfr ⟨hcR, hv⟩⟩
   have hter : ((R.erase c).filter fun c' => v ∈ A c').card = deg v - 1 := by
     have h1 : (R.erase c).filter (fun c' => v ∈ A c') = (R.filter fun c' => v ∈ A c').erase c := by
       ext x; simp [mem_filter, mem_erase, and_assoc]
     rw [h1, ceom (mfr ⟨hcR, hv⟩)]
   have hall := tight_uses_all_light e T hsT A (cap1 e) hcap_lg hAsub (fun c v hv => (hAav c v hv).1)
     hAdeg hAphi' R hstuck hcR hv (by rw [hter]; omega)
   exact deg_R_bound_of_all_light e T A hAdeg R hnolg (hAsub c hv) hall
 have hsl0 : ∀ c ∈ R, ∀ v ∈ A c, e.w c <= 8 -> e.avail v c <= deg v - 1 ->
     e.d2 v = 9 /\ v ∉ T /\ Lg.card = 2 /\
     (univ.filter fun cL : Fin 7 => v ∈ e.S cL /\ e.w cL = 4).card = 1 /\
     deg v = 3 /\ e.w c = 8 /\ e.avail v c = 2 := fun c hcR v hv hw8 hle => by
   have hpos : 1 <= deg v := cp_r ⟨c, mfr ⟨hcR, hv⟩⟩
   have hd := htight_deg c hcR v hv (by omega)
   have ⟨hn3, hn4, _⟩ := n3L_n4L_props e v
   have h6 := (hR_basic c hcR).1
   have ⟨hlb6, hlb7, hlb8, _⟩ := av_lb_full e v c (hnotS c hcR v hv)
   have hvP := hAsub c hv
   have htype : (e.d4 v = 0 /\ e.d3 v = 0 /\ e.d2 v = 12 /\ decide (v ∈ T) = true) \/
       (e.d4 v = 0 /\ e.d3 v = 1 /\ e.d2 v = 10 /\ decide (v ∈ T) = true) \/
       (e.d4 v = 1 /\ e.d3 v = 0 /\ e.d2 v = 9) \/
       (e.d4 v = 0 /\ e.d3 v = 2 /\ e.d2 v = 8) \/
       (e.d4 v = 1 /\ e.d3 v = 1 /\ e.d2 v = 7) := by
     rcases e.htypes v hvP with ⟨h4,h3,h2⟩ | ⟨h4,h3,h2⟩ | ⟨h4,h3,h2⟩ | ⟨h4,h3,h2⟩ | ⟨h4,h3,h2⟩
     · exact Or.inl ⟨h4, h3, h2, decide_eq_true (e.hs10 v hvP (by change 10 <= e.d2 v; omega) ▸ hsT)⟩
     · exact Or.inr (Or.inl ⟨h4, h3, h2, decide_eq_true (e.hs10 v hvP (by change 10 <= e.d2 v; omega) ▸ hsT)⟩)
     · exact Or.inr (Or.inr (Or.inl ⟨h4, h3, h2⟩))
     · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, h3, h2⟩)))
     · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h4, h3, h2⟩)))
   have hd' : deg v + (Lg.card - ((univ.filter fun cL : Fin 7 => v ∈ e.S cL /\ e.w cL = 3).card +
       (univ.filter fun cL : Fin 7 => v ∈ e.S cL /\ e.w cL = 4).card)) <=
       (if decide (v ∈ T) then e.d2 v - 6 else e.d2 v - 5) := by simpa [Bool.cond_decide] using hd
   have hdeg2 : 2 <= deg v := by have := (hAav c v hv).1; omega
   have h := arith_wle8_sl0 htype hn3 hn4 hLg2 h6 hw8 hdeg2 hd' hlb6 hlb7 hlb8 hle
   exact ⟨h.1, of_decide_eq_false h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
 have hT_sl1 : ∀ c ∈ R, ∀ v ∈ A c, v ∈ T -> e.w c <= 8 -> e.avail v c <= deg v ->
     Lg.card = 2 /\ e.w c = 8 /\ deg v = 2 /\ e.avail v c = 2 /\
     ((e.d2 v = 10 /\ (univ.filter fun cL : Fin 7 => v ∈ e.S cL /\ e.w cL = 3).card = 0) \/
      (e.d2 v = 9 /\ (univ.filter fun cL : Fin 7 => v ∈ e.S cL /\ e.w cL = 4).card = 1)) := fun c hcR v hv hvT hw8 hle => by
   have hd := htight_deg c hcR v hv hle
   rw [if_pos hvT] at hd
   have ⟨hn3, hn4, _⟩ := n3L_n4L_props e v
   have h6 := (hR_basic c hcR).1
   have ⟨hlb6, hlb7, hlb8, _⟩ := av_lb_full e v c (hnotS c hcR v hv)
   have hvP := hAsub c hv
   have hdeg1 : 1 <= deg v := cp_r ⟨c, mfr ⟨hcR, hv⟩⟩
   have har := arith_wle8_sl1 (e.htypes v hvP) hn3 hn4 hLg2 h6 hw8 hdeg1 (hAav c v hv).1 hd hlb6 hlb7 hlb8 hle
   rcases har with ⟨hlg2, hw8_eq, ⟨hd12, hdeg4⟩ | ⟨hdeg2, hav2, hcase⟩⟩
   · exfalso
     have hlg2_eq : Lg.card = 2 /\ deg v = 4 /\ e.w c = 8 := ⟨hlg2, hdeg4, hw8_eq⟩
     let M3 := univ.filter fun x : Fin 7 => 3 <= e.m x
     have hM3_le1 : M3.card <= 1 := by
       have hdj : Disjoint M3 Lg := dlp fun x h1 h2 => by
         have := (m_equivs (e.ha_le2 x) (e.hw_eq x) (e.hw_ge3 x)).2.2.1.mpr (mfp h2).2
         have := (mfp h1).2; dsimp only [P3Env.m] at *; omega
       have hsum := e.hsum_m; have h13 := e.hL3_hi
       have hpart : ∑ x : Fin 7, e.m x = (∑ x ∈ M3, e.m x) + (∑ x ∈ Lg, e.m x) + ∑ x ∈ (univ \ (M3 ∪ Lg)), e.m x := by
         rw [← sum_union hdj, ← sum_union disjoint_sdiff]; congr 1; ext x; simp [M3, Lg]
       have h1 : 3 * M3.card <= ∑ x ∈ M3, e.m x :=
         (by simp [mul_comm] : 3 * M3.card = ∑ _x ∈ M3, 3).trans_le (sls fun x hx => (mfp hx).2)
       have h2' : Lg.card <= ∑ x ∈ Lg, e.m x :=
         (by simp : Lg.card = ∑ _x ∈ Lg, 1).trans_le (sls fun x _ => e.hm_ge1 x)
       have hcomp : (univ \ (M3 ∪ Lg)).card = 7 - M3.card - Lg.card := by
         rw [csds (suniv _), cuod hdj, cuniv, cfin]
         have : M3.card + Lg.card <= 7 := by rw [← cuod hdj]; exact (clc (suniv _)).trans (by rw [cuniv, cfin])
         omega
       have h3' : 2 * (7 - M3.card - Lg.card) <= ∑ x ∈ univ \ (M3 ∪ Lg), e.m x := by
         calc 2 * (7 - M3.card - Lg.card) = ∑ _x ∈ univ \ (M3 ∪ Lg), 2 := by simp [hcomp, mul_comm]
           _ <= _ := sls fun x hx => by
               have hnot : x ∉ M3 ∪ Lg := (msdp hx).2
               have hgt4 : 5 <= e.w x := by by_contra h; exact hnot (mur_ _ (mfr ⟨mem_univ x, by omega⟩))
               have h6' : 6 <= e.w x := by have := (m_equivs (e.ha_le2 x) (e.hw_eq x) (e.hw_ge3 x)).1; omega
               exact (m_equivs (e.ha_le2 x) (e.hw_eq x) (e.hw_ge3 x)).2.2.2.1.mpr h6'
       omega
     let W8 := univ.filter fun x : Fin 7 => e.w x = 8
     have hW8_le2 : W8.card <= 2 := w8_card_le2 e
     have hex_le7 : ((R.filter fun x => v ∈ A x) \ (M3 ∪ W8)).Nonempty := by
       refine cp_p ?_
       have h1 := csdi (R.filter fun x => v ∈ A x) (M3 ∪ W8)
       have h2' : ((R.filter fun x => v ∈ A x) ∩ (M3 ∪ W8)).card <= (M3 ∪ W8).card := clc inter_subset_right
       have h3' := cul M3 W8; change Lg.card = 2 /\ (R.filter fun x => v ∈ A x).card = 4 /\ e.w c = 8 at hlg2_eq; omega
     obtain ⟨c', hc'⟩ := hex_le7
     have hc'R := (mfp (msdp hc').1).1; have hv' := (mfp (msdp hc').1).2
     have hnotMW := (msdp hc').2
     have hw'7 : e.w c' <= 7 := by
       have hlt9 : e.w c' <= 8 := by
         by_contra h; exact hnotMW (mul_ _ (mfr ⟨mem_univ c', (m_equivs (e.ha_le2 c') (e.hw_eq c') (e.hw_ge3 c')).2.2.2.2.1.mpr (by omega)⟩))
       have hne8 : e.w c' ≠ 8 := fun h => hnotMW (mur_ _ (mfr ⟨mem_univ c', h⟩))
       omega
     have hav'5 : 5 <= e.avail v c' := by
       have h6' := (hR_basic c' hc'R).1
       have ⟨h6b, h7b, _, _⟩ := av_lb_full e v c' (hnotS c' hc'R v hv')
       rcases (by omega : e.w c' = 6 \/ e.w c' = 7) with h | h
       · have := h6b h; omega
       · have := h7b h; omega
     have hAc'_le2 := (hR_basic c' hc'R).2.2.2
     have hAc'_pos : 1 <= (A c').card := cp_r ⟨v, hv'⟩
     rcases (by omega : (A c').card = 1 \/ (A c').card = 2) with h1 | h2'
     · have hAeq : A c' = {v} := (eoscl (ssir hv') (by rw [csing]; omega)).symm
       have := stuck_single_char e A R hc'R (hstuck c' hc'R) hAeq
       change Lg.card = 2 /\ (R.filter fun x => v ∈ A x).card = 4 /\ e.w c = 8 at hlg2_eq; omega
     · obtain ⟨u, hu⟩ := cp_p (by rw [ceom hv', h2']; omega : 0 < ((A c').erase v).card)
       have hvu : v ≠ u := (memp hu).1.symm; have huA := mme hu
       have hAeq : A c' = {v, u} := (eoscl (isub hv' (ssir huA)) (by rw [cpair hvu, h2'])).symm
       have hst := stuck_pair_char e A R hc'R (hstuck c' hc'R) hvu hAeq; dsimp only at hst
       change Lg.card = 2 /\ (R.filter fun x => v ∈ A x).card = 4 /\ e.w c = 8 at hlg2_eq
       rcases hst with h | h | ⟨h, _⟩
       · omega
       · have := (hsl0 c' hc'R u huA (by omega) h).2.2.2.2.2.1; omega
       · omega
   · exact ⟨hlg2, hw8_eq, hdeg2, hav2, hcase⟩
 exact ⟨hR_basic, hsl0, hT_sl1⟩
lemma base_match_three_t9_pr3 (e : P3Env) (R : Finset (Fin 7)) (A : Fin 7 -> (Finset (Fin 13)))
   {v0 y1 y2 : Fin 13} (hv01 : v0 ≠ y1) (hv02 : v0 ≠ y2) (hy12 : y1 ≠ y2)
   {c1 c2 c3 : Fin 7} (hc12 : c1 ≠ c2) (hc13 : c1 ≠ c3) (hc23 : c2 ≠ c3)
   (hReq : R = {c1, c2, c3})
   (hAc1 : A c1 = {v0, y1}) (hAc2 : A c2 = {y1, y2}) (hAc3 : A c3 = {y1, y2})
   (hd9_1 : e.d2 y1 = 9) (hd9_2 : e.d2 y2 = 9)
   (hm1 : e.m c1 = 2) (hm2 : e.m c2 = 2) (hm3 : e.m c3 = 2)
   (hnotS : ∀ c ∈ R, ∀ v ∈ A c, v ∉ e.S c)
   (hav_v0_1 : 2 <= e.avail v0 c1) (hav_y1_1 : 2 <= e.avail y1 c1)
   (hav_y1_2 : 3 <= e.avail y1 c2) (hav_y1_3 : 3 <= e.avail y1 c3)
   (hav_y2_2 : 2 <= e.avail y2 c2) (hav_y2_3 : 2 <= e.avail y2 c3) :
   ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
     (∀ c, N_base c ⊆ e.L.filter fun x => x.card = 2) /\
     (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
     (∀ c, ∀ x ∈ N_base c, Disjoint x (e.S c)) /\
     (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
     (∀ c, c ∉ R -> N_base c = ∅) /\
     (∀ c ∈ R, ∀ v ∈ A c, ∃ x ∈ N_base c, v ∈ x) := by
 let N2 : Fin 13 -> (Finset (Fin 13)) := fun v => (e.L.filter fun x => x.card = 2 /\ v ∈ x).biUnion fun x => x.erase v
 let X : Fin 13 -> Fin 7 -> (Finset (Fin 13)) := fun v c => N2 v \ e.S c
 have hXc : ∀ v c, v ∉ e.S c -> (X v c).card = e.avail v c := fun v c hS =>
   card_N2_sdiff_eq_avail e.L e.hlin v (e.S c) hS
 have hnotS_1v0 : v0 ∉ e.S c1 := hnotS c1 (hReq ▸ mis _ _) v0 (hAc1 ▸ mis _ _)
 have hnotS_1y1 : y1 ∉ e.S c1 := hnotS c1 (hReq ▸ mis _ _) y1 (hAc1 ▸ mim (mss _))
 have hnotS_2y1 : y1 ∉ e.S c2 := hnotS c2 (hReq ▸ mim (mis _ _)) y1 (hAc2 ▸ mis _ _)
 have hnotS_2y2 : y2 ∉ e.S c2 := hnotS c2 (hReq ▸ mim (mis _ _)) y2 (hAc2 ▸ mim (mss _))
 have hnotS_3y1 : y1 ∉ e.S c3 := hnotS c3 (hReq ▸ mim (mim (mss _))) y1 (hAc3 ▸ mis _ _)
 have hnotS_3y2 : y2 ∉ e.S c3 := hnotS c3 (hReq ▸ mim (mim (mss _))) y2 (hAc3 ▸ mim (mss _))
 have hX_edge : ∀ v c u, v ∉ e.S c -> u ∈ X v c -> ({v, u} : (Finset (Fin 13))) ∈ e.L.filter (fun x => x.card = 2) /\ u ≠ v /\ Disjoint ({v, u} : (Finset (Fin 13))) (e.S c) :=
   fun v c u hvS huX => by
     obtain ⟨huN, huS⟩ := msdp huX
     obtain ⟨hL, h2, hne⟩ := edge_of_N2 e.L e.hlin huN
     refine ⟨mfr ⟨hL, h2⟩, hne, dlp fun z hz hzS => ?_⟩
     rcases mimp hz with rfl | hz'; exact hvS hzS; rw [msmp hz'] at hzS; exact huS hzS
 have hunion_5 : ∀ v c a, e.d2 v = 9 -> c ≠ a -> e.m c = 2 -> e.m a = 2 -> v ∉ e.S c -> v ∉ e.S a ->
     5 <= (X v c ∪ X v a).card := fun v c a hd9 hne hmc hma _ _ => by
   have h := p3_union_pair e v c a hne
   rw [hd9, hmc, hma] at h
   change 9 - 2 * 2 <= (X v c ∪ X v a).card at h; omega
 have hU_y1_23 : 5 <= (X y1 c2 ∪ X y1 c3).card := hunion_5 y1 c2 c3 hd9_1 hc23 hm2 hm3 hnotS_2y1 hnotS_3y1
 have hU_y1_12 : 5 <= (X y1 c1 ∪ X y1 c2).card := hunion_5 y1 c1 c2 hd9_1 hc12 hm1 hm2 hnotS_1y1 hnotS_2y1
 have hU_y1_13 : 5 <= (X y1 c1 ∪ X y1 c3).card := hunion_5 y1 c1 c3 hd9_1 hc13 hm1 hm3 hnotS_1y1 hnotS_3y1
 have hU_y2_23 : 5 <= (X y2 c2 ∪ X y2 c3).card := hunion_5 y2 c2 c3 hd9_2 hc23 hm2 hm3 hnotS_2y2 hnotS_3y2
 by_cases he12 : ({y1, y2} : (Finset (Fin 13))) ∈ e.L.filter fun x => x.card = 2
 ·
   have hsolve_edge : ∀ (ca cb : Fin 7), ca ≠ cb -> c1 ≠ ca -> c1 ≠ cb -> R = {c1, ca, cb} ->
       A ca = {y1, y2} -> A cb = {y1, y2} ->
       y1 ∉ e.S ca -> y2 ∉ e.S ca -> y1 ∉ e.S cb -> y2 ∉ e.S cb ->
       3 <= (X y1 cb).card -> 5 <= (X y1 c1 ∪ X y1 cb).card ->
       (∃ w ∈ X y2 cb, w ≠ y1 /\ w ≠ v0) ->
       ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
         (∀ c, N_base c ⊆ e.L.filter fun x => x.card = 2) /\
         (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
         (∀ c, ∀ x ∈ N_base c, Disjoint x (e.S c)) /\
         (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
         (∀ c, c ∉ R -> N_base c = ∅) /\
         (∀ c ∈ R, ∀ v ∈ A c, ∃ x ∈ N_base c, v ∈ x) := by
     intro ca cb hab hc1a hc1b hR' hAca hAcb hna1 hna2 hnb1 hnb2 h3b h51b ⟨w, hwX, hwy1, hwv0⟩
     have hwe := hX_edge y2 cb w hnb2 hwX
     have hwy2 : w ≠ y2 := hwe.2.1
     have hsub_x3 : 1 <= ((X y1 cb).filter fun x => x ≠ y2 /\ x ≠ w).card := by
       have h1 : (X y1 cb) \ {y2, w} ⊆ (X y1 cb).filter fun x => x ≠ y2 /\ x ≠ w := fun x hx => by
         obtain ⟨h1, h2⟩ := msdp hx; exact mfr ⟨h1, fun h => h2 (h ▸ mis _ _), fun h => h2 (h ▸ mim (mss _))⟩
       have h2 := csdi (X y1 cb) ({y2, w} : (Finset (Fin 13)))
       have h3 : ((X y1 cb) ∩ ({y2, w} : (Finset (Fin 13)))).card <= ({y2, w} : (Finset (Fin 13))).card := clc inter_subset_right
       have h4 := card_le_two (a := y2) (b := w); have h5 := clc h1; omega
     have hpair_ex : (∃ x3 ∈ X y1 cb, x3 ≠ y2 /\ x3 ≠ w /\ x3 ≠ v0 /\ ({v0, y1} : (Finset (Fin 13))) ∈ e.L.filter fun x => x.card = 2) \/
         (∃ x3 ∈ X y1 cb, ∃ u1 ∈ X y1 c1, ∃ v1 ∈ X v0 c1,
           x3 ≠ y2 /\ x3 ≠ w /\ u1 ≠ y2 /\ u1 ≠ x3 /\ u1 ≠ v0 /\ v1 ≠ y1 /\ v1 ≠ u1) := by
       by_cases he01 : ({v0, y1} : (Finset (Fin 13))) ∈ e.L.filter fun x => x.card = 2
       · by_cases hxne : ∃ x3 ∈ X y1 cb, x3 ≠ y2 /\ x3 ≠ w /\ x3 ≠ v0
         · obtain ⟨x3, hx3, h1, h2, h3⟩ := hxne; exact Or.inl ⟨x3, hx3, h1, h2, h3, he01⟩
         · right
           obtain ⟨x3, hx3⟩ := cp_p hsub_x3
           have hcb_sub : X y1 cb ⊆ {y2, w, v0} := fun x hx => by
             by_cases h1 : x = y2; exact h1 ▸ mis _ _
             by_cases h2 : x = w; exact h2 ▸ mim (mis _ _)
             by_cases h3 : x = v0; exact h3 ▸ mim (mim (mss _))
             exact absurd ⟨x, hx, h1, h2, h3⟩ hxne
           have hcb_le3 : (X y1 cb).card <= 3 := (clc hcb_sub).trans (by
             have := cil y2 ({w, v0} : (Finset (Fin 13))); have := card_le_two (a := w) (b := v0); omega)
           have hc1_rem2 : 2 <= ((X y1 c1) \ ({y2, w, v0} : (Finset (Fin 13)))).card := by
             have hu := card_union_add_card_inter (X y1 c1) (X y1 cb)
             have h1 := csdi (X y1 c1) ({y2, w, v0} : (Finset (Fin 13)))
             have h2 : (X y1 c1) \ ({y2, w, v0} : (Finset (Fin 13))) ∪ ({y2, w, v0} : (Finset (Fin 13))) ⊇ X y1 c1 ∪ X y1 cb := fun x hx => by
               rcases mump hx with h | h
               · by_cases hm : x ∈ ({y2, w, v0} : (Finset (Fin 13))); exact mur_ _ hm; exact mul_ _ (msdr ⟨h, hm⟩)
               · exact mur_ _ (hcb_sub h)
             have h3 := clc h2; have h4 := cul ((X y1 c1) \ ({y2, w, v0} : (Finset (Fin 13)))) ({y2, w, v0} : (Finset (Fin 13)))
             have h5 : ({y2, w, v0} : (Finset (Fin 13))).card <= 3 := by
               have := cil y2 ({w, v0} : (Finset (Fin 13))); have := card_le_two (a := w) (b := v0); omega
             omega
           have hv1_pos : 1 <= ((X v0 c1).erase y1).card := by
             have hX0 := hXc v0 c1 hnotS_1v0
             have := card_erase_le (s := X v0 c1) (a := y1)
             by_cases hm : y1 ∈ X v0 c1; rw [ceom hm]; omega; rw [eenm hm]; omega
           obtain ⟨v1, hv1⟩ := cp_p hv1_pos
           have hu1_pos : 1 <= (((X y1 c1) \ ({y2, w, v0} : (Finset (Fin 13)))).erase v1).card := by
             by_cases hm : v1 ∈ (X y1 c1) \ ({y2, w, v0} : (Finset (Fin 13))); rw [ceom hm]; omega; rw [eenm hm]; omega
           obtain ⟨u1, hu1⟩ := cp_p hu1_pos
           have hu1s := msdp (mme hu1)
           have hx3v0 : x3 = v0 := by
             by_contra hne; exact hxne ⟨x3, (mfp hx3).1, (mfp hx3).2.1, (mfp hx3).2.2, hne⟩
           refine ⟨x3, (mfp hx3).1, u1, hu1s.1, v1, mme hv1, (mfp hx3).2.1, (mfp hx3).2.2,
             fun h => hu1s.2 (h ▸ mis _ _), fun h => hu1s.2 (by rw [hx3v0] at h; exact h ▸ mim (mim (mss _))),
             fun h => hu1s.2 (h ▸ mim (mim (mss _))),
             (memp hv1).1, (memp hu1).1.symm⟩
       · right
         have hv0_not : v0 ∉ X y1 c1 := fun h => he01 (by
           have h1 := (hX_edge y1 c1 v0 hnotS_1y1 h).1; rwa [pair_comm] at h1)
         have hy1_not : y1 ∉ X v0 c1 := fun h => he01 (hX_edge v0 c1 y1 hnotS_1v0 h).1
         have hx3u1 : ∃ x3 ∈ X y1 cb, ∃ u1 ∈ X y1 c1, x3 ≠ y2 /\ x3 ≠ w /\ u1 ≠ y2 /\ u1 ≠ x3 := by
           by_cases h2 : 2 <= ((X y1 c1).erase y2).card
           · obtain ⟨x3, hx3⟩ := cp_p hsub_x3
             have hu1_pos : 1 <= (((X y1 c1).erase y2).erase x3).card := by
               by_cases hm : x3 ∈ (X y1 c1).erase y2; rw [ceom hm]; omega; rw [eenm hm]; omega
             obtain ⟨u1, hu1⟩ := cp_p hu1_pos
             exact ⟨x3, (mfp hx3).1, u1, mme (mme hu1),
               (mfp hx3).2.1, (mfp hx3).2.2, (memp (mme hu1)).1, (memp hu1).1⟩
           · have hX1c : 2 <= (X y1 c1).card := by rw [hXc y1 c1 hnotS_1y1]; exact hav_y1_1
             have h1 : ((X y1 c1).erase y2).card = 1 := by
               by_cases hm : y2 ∈ X y1 c1; rw [ceom hm] at h2 ⊢; omega; rw [eenm hm] at h2 ⊢; omega
             obtain ⟨u1, hu1eq⟩ := ce1p h1
             have hu1_mem : u1 ∈ (X y1 c1).erase y2 := hu1eq ▸ mss u1
             have hc1_sub : X y1 c1 ⊆ {y2, u1} := fun x hx => by
               by_cases h : x = y2; exact h ▸ mis _ _
               have : x ∈ (X y1 c1).erase y2 := memr ⟨h, hx⟩
               rw [hu1eq] at this; exact mim this
             have hx3_pos : 1 <= ((X y1 cb) \ ({y2, w, u1} : (Finset (Fin 13)))).card := by
               have hsub : X y1 c1 ∪ X y1 cb ⊆ ((X y1 cb) \ ({y2, w, u1} : (Finset (Fin 13)))) ∪ ({y2, w, u1} : (Finset (Fin 13))) := fun x hx => by
                 rcases mump hx with h | h
                 · exact mur_ _ (by
                     rcases mimp (hc1_sub h) with rfl | h'; exact mis _ _
                     exact mim (mim h'))
                 · by_cases hm : x ∈ ({y2, w, u1} : (Finset (Fin 13))); exact mur_ _ hm; exact mul_ _ (msdr ⟨h, hm⟩)
               have hle := clc hsub; have hun := cul ((X y1 cb) \ ({y2, w, u1} : (Finset (Fin 13)))) ({y2, w, u1} : (Finset (Fin 13)))
               have h3 : ({y2, w, u1} : (Finset (Fin 13))).card <= 3 := by
                 have := cil y2 ({w, u1} : (Finset (Fin 13))); have := card_le_two (a := w) (b := u1); omega
               omega
             obtain ⟨x3, hx3⟩ := cp_p hx3_pos
             obtain ⟨hx3X, hx3n⟩ := msdp hx3
             exact ⟨x3, hx3X, u1, mme hu1_mem,
               fun h => hx3n (h ▸ mis _ _), fun h => hx3n (h ▸ mim (mis _ _)),
               (memp hu1_mem).1, fun h => hx3n (h ▸ mim (mim (mss _)))⟩
         obtain ⟨x3, hx3, u1, hu1, h1, h2, h3, h4⟩ := hx3u1
         have hv1_pos : 1 <= ((X v0 c1).erase u1).card := by
           have hX0 := hXc v0 c1 hnotS_1v0
           by_cases hm : u1 ∈ X v0 c1; rw [ceom hm]; omega; rw [eenm hm]; omega
         obtain ⟨v1, hv1⟩ := cp_p hv1_pos
         exact ⟨x3, hx3, u1, hu1, v1, mme hv1, h1, h2, h3, h4,
           fun h => hv0_not (h ▸ hu1), fun h => hy1_not (h ▸ mme hv1), (memp hv1).1⟩
     rcases hpair_ex with ⟨x3, hx3, hx3_y2, hx3_w, hx3_v0, he01⟩ | ⟨x3, hx3, u1, hu1, v1, hv1, hx3_y2, hx3_w, hu1_y2, hu1_x3, hu1_v0, hv1_y1, hv1_u1⟩
     · have hx3e := hX_edge y1 cb x3 hnb1 hx3
       have hdisj_01 : Disjoint ({v0, y1} : (Finset (Fin 13))) (e.S c1) := dlp fun z hz hzS => by
         rcases mimp hz with rfl | hz'; exact hnotS_1v0 hzS; rw [msmp hz'] at hzS; exact hnotS_1y1 hzS
       have hdisj_12 : Disjoint ({y1, y2} : (Finset (Fin 13))) (e.S ca) := dlp fun z hz hzS => by
         rcases mimp hz with rfl | hz'; exact hna1 hzS; rw [msmp hz'] at hzS; exact hna2 hzS
       refine mk_nb3 e R A hc1a hc1b hab hR' {{v0, y1}} {{y1, y2}} {{y2, w}, {y1, x3}}
         (ssir he01) (ssir he12)
         (isub hwe.1 (ssir hx3e.1))
         (single_match _) (single_match _) (pair_match (disj_pair_of_ne hy12.symm hx3_y2.symm hwy1 hx3_w.symm))
         (fun f hf => msmp hf ▸ hdisj_01)
         (fun f hf => msmp hf ▸ hdisj_12)
         (fun f hf => by rcases mimp hf with rfl | hf'; exact hwe.2.2; rw [msmp hf']; exact hx3e.2.2)
         (disj_ss (pair_ne_of (Or.inl hv01) (Or.inl hv02)))
         (disj_sp (pair_ne_of (Or.inl hv02) (Or.inl hwv0.symm)) (pair_ne_of (Or.inl hv01) (Or.inl hx3_v0.symm)))
         (disj_sp (pair_ne_of (Or.inl hy12) (Or.inl hwy1.symm)) (pair_ne_of (Or.inr hx3_y2.symm) (Or.inr hy12.symm)))
         (fun v hv => ⟨{v0, y1}, mss _, hAc1 ▸ hv⟩)
         (fun v hv => ⟨{y1, y2}, mss _, hAca ▸ hv⟩)
         (fun v hv => by
           rw [hAcb] at hv; rcases mimp hv with hv' | hv'
           · rw [hv']; exact ⟨{y1, x3}, mim (mss _), mis _ _⟩
           · rw [msmp hv']; exact ⟨{y2, w}, mis _ _, mis _ _⟩)
     · have hx3e := hX_edge y1 cb x3 hnb1 hx3
       have hu1e := hX_edge y1 c1 u1 hnotS_1y1 hu1
       have hv1e := hX_edge v0 c1 v1 hnotS_1v0 hv1
       have hdisj_12 : Disjoint ({y1, y2} : (Finset (Fin 13))) (e.S ca) := dlp fun z hz hzS => by
         rcases mimp hz with rfl | hz'; exact hna1 hzS; rw [msmp hz'] at hzS; exact hna2 hzS
       refine mk_nb3 e R A hc1a hc1b hab hR' {{y1, u1}, {v0, v1}} {{y1, y2}} {{y2, w}, {y1, x3}}
         (isub hu1e.1 (ssir hv1e.1))
         (ssir he12)
         (isub hwe.1 (ssir hx3e.1))
         (pair_match (disj_pair_of_ne hv01.symm hv1_y1.symm hu1_v0 hv1_u1.symm))
         (single_match _)
         (pair_match (disj_pair_of_ne hy12.symm hx3_y2.symm hwy1 hx3_w.symm))
         (fun f hf => by rcases mimp hf with rfl | hf'; exact hu1e.2.2; rw [msmp hf']; exact hv1e.2.2)
         (fun f hf => msmp hf ▸ hdisj_12)
         (fun f hf => by rcases mimp hf with rfl | hf'; exact hwe.2.2; rw [msmp hf']; exact hx3e.2.2)
         (disj_sp (pair_ne_of (Or.inr hu1_y2.symm) (Or.inr hy12.symm)) (pair_ne_of (Or.inl hv01.symm) (Or.inr hv02.symm))).symm
         (disj_pp
           (pair_ne_of (Or.inl hy12) (Or.inr hu1_y2))
           (pair_ne_of (Or.inr hu1_x3) (Or.inl hx3e.2.1.symm))
           (pair_ne_of (Or.inl hv02) (Or.inl hwv0.symm))
           (pair_ne_of (Or.inl hv01) (Or.inr hv1_y1)))
         (disj_sp (pair_ne_of (Or.inl hy12) (Or.inl hwy1.symm)) (pair_ne_of (Or.inr hx3_y2.symm) (Or.inr hy12.symm)))
         (fun v hv => by
           rw [hAc1] at hv; rcases mimp hv with hv' | hv'
           · rw [hv']; exact ⟨{v0, v1}, mim (mss _), mis _ _⟩
           · rw [msmp hv']; exact ⟨{y1, u1}, mis _ _, mis _ _⟩)
         (fun v hv => ⟨{y1, y2}, mss _, hAca ▸ hv⟩)
         (fun v hv => by
           rw [hAcb] at hv; rcases mimp hv with hv' | hv'
           · rw [hv']; exact ⟨{y1, x3}, mim (mss _), mis _ _⟩
           · rw [msmp hv']; exact ⟨{y2, w}, mis _ _, mis _ _⟩)
   have hex_w : ∃ w ∈ X y2 c2 ∪ X y2 c3, w ≠ y1 /\ w ≠ v0 := by
     have h1 : 1 <= ((X y2 c2 ∪ X y2 c3) \ ({y1, v0} : (Finset (Fin 13)))).card := by
       have hsd := csdi (X y2 c2 ∪ X y2 c3) ({y1, v0} : (Finset (Fin 13)))
       have hi : ((X y2 c2 ∪ X y2 c3) ∩ ({y1, v0} : (Finset (Fin 13)))).card <= ({y1, v0} : (Finset (Fin 13))).card := clc inter_subset_right
       have h2 := card_le_two (a := y1) (b := v0); omega
     obtain ⟨w, hw⟩ := cp_p h1
     obtain ⟨hwU, hwn⟩ := msdp hw
     exact ⟨w, hwU, fun h => hwn (h ▸ mis _ _), fun h => hwn (h ▸ mim (mss _))⟩
   obtain ⟨w, hwU, hwy1, hwv0⟩ := hex_w
   rcases mump hwU with hw2 | hw3
   · exact hsolve_edge c3 c2 hc23.symm hc13 hc12 (by rw [hReq]; ext x; simp; tauto) hAc3 hAc2
       hnotS_3y1 hnotS_3y2 hnotS_2y1 hnotS_2y2 (by rw [hXc y1 c2 hnotS_2y1]; exact hav_y1_2) hU_y1_12 ⟨w, hw2, hwy1, hwv0⟩
   · exact hsolve_edge c2 c3 hc23 hc12 hc13 hReq hAc2 hAc3
       hnotS_2y1 hnotS_2y2 hnotS_3y1 hnotS_3y2 (by rw [hXc y1 c3 hnotS_3y1]; exact hav_y1_3) hU_y1_13 ⟨w, hw3, hwy1, hwv0⟩
 ·
   have hX2_y2 : 2 <= (X y2 c2).card := by rw [hXc y2 c2 hnotS_2y2]; exact hav_y2_2
   have hX3_y2 : 2 <= (X y2 c3).card := by rw [hXc y2 c3 hnotS_3y2]; exact hav_y2_3
   have hX2_y1 : 3 <= (X y1 c2).card := by rw [hXc y1 c2 hnotS_2y1]; exact hav_y1_2
   have hX3_y1 : 3 <= (X y1 c3).card := by rw [hXc y1 c3 hnotS_3y1]; exact hav_y1_3
   have hy1_not2 : y1 ∉ X y2 c2 := fun h => he12 (by have := (hX_edge y2 c2 y1 hnotS_2y2 h).1; rwa [pair_comm] at this)
   have hy1_not3 : y1 ∉ X y2 c3 := fun h => he12 (by have := (hX_edge y2 c3 y1 hnotS_3y2 h).1; rwa [pair_comm] at this)
   have hy2_not2 : y2 ∉ X y1 c2 := fun h => he12 (hX_edge y1 c2 y2 hnotS_2y1 h).1
   have hy2_not3 : y2 ∉ X y1 c3 := fun h => he12 (hX_edge y1 c3 y2 hnotS_3y1 h).1
   have hc1_pick : ∃ (S1 : Finset (Finset (Fin 13))) (z1 : Fin 13),
       S1 ⊆ e.L.filter (fun x => x.card = 2) /\
       (∀ f1 ∈ S1, ∀ f2 ∈ S1, f1 ≠ f2 -> Disjoint f1 f2) /\
       (∀ f ∈ S1, Disjoint f (e.S c1)) /\
       (∀ v ∈ A c1, ∃ f ∈ S1, v ∈ f) /\
       (∀ f ∈ S1, y2 ∉ f) /\
       (∀ f ∈ S1, y1 ∈ f -> f = {y1, z1}) := by
     by_cases he01 : ({v0, y1} : (Finset (Fin 13))) ∈ e.L.filter fun x => x.card = 2
     · refine ⟨{{v0, y1}}, v0, ssir he01,
         fun _ h1 _ h2 hne => absurd ((msmp h1).trans (msmp h2).symm) hne,
         (fun f hf => by
           rw [msmp hf]
           exact dlp fun z hz hzS => by
             rcases mimp hz with rfl | hz'; exact hnotS_1v0 hzS; rw [msmp hz'] at hzS; exact hnotS_1y1 hzS),
         fun v hv => ⟨{v0, y1}, mss _, hAc1 ▸ hv⟩,
         fun f hf hy2f => by rw [msmp hf] at hy2f; rcases mimp hy2f with h | h; exact hv02 h.symm; exact hy12 (msmp h).symm,
         fun f hf _ => by rw [msmp hf, pair_comm]⟩
     · have hy1_not0 : y1 ∉ X v0 c1 := fun h => he01 (hX_edge v0 c1 y1 hnotS_1v0 h).1
       have hv0_not1 : v0 ∉ X y1 c1 := fun h => he01 (by have := (hX_edge y1 c1 v0 hnotS_1y1 h).1; rwa [pair_comm] at this)
       have hy2_not1 : y2 ∉ X y1 c1 := fun h => he12 (hX_edge y1 c1 y2 hnotS_1y1 h).1
       have hv1_pos : 1 <= ((X v0 c1).erase y2).card := by
         have hX0 := hXc v0 c1 hnotS_1v0
         by_cases hm : y2 ∈ X v0 c1; rw [ceom hm]; omega; rw [eenm hm]; omega
       obtain ⟨v1, hv1⟩ := cp_p hv1_pos
       have hu1_pos : 1 <= ((X y1 c1).erase v1).card := by
         have hX1 := hXc y1 c1 hnotS_1y1
         by_cases hm : v1 ∈ X y1 c1; rw [ceom hm]; omega; rw [eenm hm]; omega
       obtain ⟨u1, hu1⟩ := cp_p hu1_pos
       have hv1e := hX_edge v0 c1 v1 hnotS_1v0 (mme hv1)
       have hu1e := hX_edge y1 c1 u1 hnotS_1y1 (mme hu1)
       have hv1_y1 : v1 ≠ y1 := fun h => hy1_not0 (h ▸ mme hv1)
       have hu1_v0 : u1 ≠ v0 := fun h => hv0_not1 (h ▸ mme hu1)
       have hu1_y2 : u1 ≠ y2 := fun h => hy2_not1 (h ▸ mme hu1)
       have hv1_y2 : v1 ≠ y2 := (memp hv1).1
       have hu1_v1 : u1 ≠ v1 := (memp hu1).1
       refine ⟨{{v0, v1}, {y1, u1}}, u1, isub hv1e.1 (ssir hu1e.1), ?_, ?_, ?_, ?_, ?_⟩
       · intro f1 hf1 f2 hf2 hne
         rcases mimp hf1 with rfl | h1 <;> rcases mimp hf2 with rfl | h2
         · exact absurd rfl hne
         · rw [msmp h2]; exact dlp fun z hz1 hz2 => by
             rcases mimp hz1 with rfl | hz1 <;> rcases mimp hz2 with h | hz2
             · exact hv01 h
             · exact hu1_v0 (msmp hz2).symm
             · exact hv1_y1 ((msmp hz1).symm.trans h)
             · exact hu1_v1 ((msmp hz2).symm.trans (msmp hz1))
         · rw [msmp h1]; exact dlp fun z hz1 hz2 => by
             rcases mimp hz1 with rfl | hz1 <;> rcases mimp hz2 with h | hz2
             · exact hv01 h.symm
             · exact hv1_y1 (msmp hz2).symm
             · exact hu1_v0 ((msmp hz1).symm.trans h)
             · exact hu1_v1 ((msmp hz1).symm.trans (msmp hz2))
         · exact absurd ((msmp h1).trans (msmp h2).symm) hne
       · intro f hf; rcases mimp hf with rfl | hf'; exact hv1e.2.2; rw [msmp hf']; exact hu1e.2.2
       · intro v hv; rw [hAc1] at hv; rcases mimp hv with hv' | hv'
         · rw [hv']; exact ⟨{v0, v1}, mis _ _, mis _ _⟩
         · rw [msmp hv']; exact ⟨{y1, u1}, mim (mss _), mis _ _⟩
       · intro f hf hy2f; rcases mimp hf with rfl | hf'
         · rcases mimp hy2f with h | h; exact hv02 h.symm; exact hv1_y2 (msmp h).symm
         · rw [msmp hf'] at hy2f; rcases mimp hy2f with h | h; exact hy12 h.symm; exact hu1_y2 (msmp h).symm
       · intro f hf hy1f; rcases mimp hf with rfl | hf'
         · rcases mimp hy1f with h | h; exact absurd h.symm hv01; exact absurd (msmp h).symm hv1_y1
         · exact msmp hf'
   obtain ⟨S1, z1, hS1_sub, hS1_match, hS1_disjS, hS1_cov, hS1_noy2, hS1_y1⟩ := hc1_pick
   obtain ⟨w2, hw2⟩ := cp_p (by omega : 0 < (X y2 c2).card)
   have hw3_pos : 1 <= ((X y2 c3).erase w2).card := by
     by_cases hm : w2 ∈ X y2 c3; rw [ceom hm]; omega; rw [eenm hm]; omega
   obtain ⟨w3, hw3⟩ := cp_p hw3_pos
   have hw3_X := mme hw3; have hw23 : w2 ≠ w3 := (memp hw3).1.symm
   let Y2 := (X y1 c2) \ ({z1, w2} : (Finset (Fin 13)))
   let Y3 := (X y1 c3) \ ({z1, w3} : (Finset (Fin 13)))
   have hY2_pos : 1 <= Y2.card := by
     have hsd := csdi (X y1 c2) ({z1, w2} : (Finset (Fin 13)))
     have hi : (X y1 c2 ∩ ({z1, w2} : (Finset (Fin 13)))).card <= ({z1, w2} : (Finset (Fin 13))).card := clc inter_subset_right
     have h2 := card_le_two (a := z1) (b := w2); change 1 <= ((X y1 c2) \ ({z1, w2} : (Finset (Fin 13)))).card; omega
   have hY3_pos : 1 <= Y3.card := by
     have hsd := csdi (X y1 c3) ({z1, w3} : (Finset (Fin 13)))
     have hi : (X y1 c3 ∩ ({z1, w3} : (Finset (Fin 13)))).card <= ({z1, w3} : (Finset (Fin 13))).card := clc inter_subset_right
     have h2 := card_le_two (a := z1) (b := w3); change 1 <= ((X y1 c3) \ ({z1, w3} : (Finset (Fin 13)))).card; omega
   have hY23_ge2 : 2 <= (Y2 ∪ Y3).card := by
     have hsub : (X y1 c2 ∪ X y1 c3) \ ({z1, w2, w3} : (Finset (Fin 13))) ⊆ Y2 ∪ Y3 := fun x hx => by
       obtain ⟨hU, hnot⟩ := msdp hx
       rcases mump hU with h2 | h3
       · exact mul_ _ (msdr ⟨h2, fun hm => by
           rcases mimp hm with rfl | hm'; exact hnot (mis _ _)
           exact hnot (mim (mis _ _ |> fun h => (msmp hm') ▸ h))⟩)
       · exact mur_ _ (msdr ⟨h3, fun hm => by
           rcases mimp hm with rfl | hm'; exact hnot (mis _ _)
           exact hnot (mim (mim (mem_singleton.mpr (msmp hm'))))⟩)
     have hsd := csdi (X y1 c2 ∪ X y1 c3) ({z1, w2, w3} : (Finset (Fin 13)))
     have hi : ((X y1 c2 ∪ X y1 c3) ∩ ({z1, w2, w3} : (Finset (Fin 13)))).card <= ({z1, w2, w3} : (Finset (Fin 13))).card := clc inter_subset_right
     have h3 : ({z1, w2, w3} : (Finset (Fin 13))).card <= 3 := by
       have := cil z1 ({w2, w3} : (Finset (Fin 13))); have := card_le_two (a := w2) (b := w3); omega
     have hle := clc hsub; omega
   have hx23_ex : ∃ x2 ∈ Y2, ∃ x3 ∈ Y3, x2 ≠ x3 := by
     by_cases hY2_2 : 2 <= Y2.card
     · obtain ⟨x3, hx3⟩ := cp_p hY3_pos
       have hx2_pos : 1 <= (Y2.erase x3).card := by
         by_cases hm : x3 ∈ Y2; rw [ceom hm]; omega; rw [eenm hm]; omega
       obtain ⟨x2, hx2⟩ := cp_p hx2_pos
       exact ⟨x2, mme hx2, x3, hx3, (memp hx2).1⟩
     · obtain ⟨x2, hx2eq⟩ := ce1p (by omega : Y2.card = 1)
       have hx2Y : x2 ∈ Y2 := hx2eq ▸ mss x2
       have hx3_pos : 1 <= (Y3.erase x2).card := by
         by_contra h0
         have hsub : Y2 ∪ Y3 ⊆ {x2} := fun x hx => by
           rcases mump hx with h | h
           · rw [hx2eq] at h; exact h
           · by_contra hne; exact h0 (cp_r ⟨x, memr ⟨fun h' => hne (mem_singleton.mpr h'), h⟩⟩)
         have := clc hsub; rw [csing] at this; omega
       obtain ⟨x3, hx3⟩ := cp_p hx3_pos
       exact ⟨x2, hx2Y, x3, mme hx3, (memp hx3).1.symm⟩
   obtain ⟨x2, hx2Y, x3, hx3Y, hx23⟩ := hx23_ex
   obtain ⟨hx2X, hx2n⟩ := msdp hx2Y
   obtain ⟨hx3X, hx3n⟩ := msdp hx3Y
   have hw2e := hX_edge y2 c2 w2 hnotS_2y2 hw2
   have hw3e := hX_edge y2 c3 w3 hnotS_3y2 hw3_X
   have hx2e := hX_edge y1 c2 x2 hnotS_2y1 hx2X
   have hx3e := hX_edge y1 c3 x3 hnotS_3y1 hx3X
   have hx2_z1 : x2 ≠ z1 := fun h => hx2n (h ▸ mis _ _)
   have hx2_w2 : x2 ≠ w2 := fun h => hx2n (h ▸ mim (mss _))
   have hx3_z1 : x3 ≠ z1 := fun h => hx3n (h ▸ mis _ _)
   have hx3_w3 : x3 ≠ w3 := fun h => hx3n (h ▸ mim (mss _))
   have hw2_y1 : w2 ≠ y1 := fun h => hy1_not2 (h ▸ hw2)
   have hw3_y1 : w3 ≠ y1 := fun h => hy1_not3 (h ▸ hw3_X)
   have hx2_y2 : x2 ≠ y2 := fun h => hy2_not2 (h ▸ hx2X)
   have hx3_y2 : x3 ≠ y2 := fun h => hy2_not3 (h ▸ hx3X)
   refine mk_nb3 e R A hc12 hc13 hc23 hReq S1 {{y2, w2}, {y1, x2}} {{y2, w3}, {y1, x3}}
     hS1_sub (isub hw2e.1 (ssir hx2e.1)) (isub hw3e.1 (ssir hx3e.1))
     hS1_match (pair_match (disj_pair_of_ne hy12.symm hx2_y2.symm hw2_y1 hx2_w2.symm))
     (pair_match (disj_pair_of_ne hy12.symm hx3_y2.symm hw3_y1 hx3_w3.symm))
     hS1_disjS
     (fun f hf => by rcases mimp hf with rfl | hf'; exact hw2e.2.2; rw [msmp hf']; exact hx2e.2.2)
     (fun f hf => by rcases mimp hf with rfl | hf'; exact hw3e.2.2; rw [msmp hf']; exact hx3e.2.2)
     (dlp fun f hf1 hf2 => by
       rcases mimp hf2 with rfl | h2
       · exact hS1_noy2 _ hf1 (mis _ _)
       · rw [msmp h2] at hf1
         rcases pair_eq_cases (hS1_y1 _ hf1 (mis _ _)) with ⟨_, h⟩ | ⟨_, h⟩
         · exact hx2_z1 h
         · exact hx2e.2.1 h)
     (dlp fun f hf1 hf2 => by
       rcases mimp hf2 with rfl | h2
       · exact hS1_noy2 _ hf1 (mis _ _)
       · rw [msmp h2] at hf1
         rcases pair_eq_cases (hS1_y1 _ hf1 (mis _ _)) with ⟨_, h⟩ | ⟨_, h⟩
         · exact hx3_z1 h
         · exact hx3e.2.1 h)
     (disj_pp
       (pair_ne_of (Or.inr hw23) (Or.inl hw3e.2.1.symm))
       (pair_ne_of (Or.inl hy12.symm) (Or.inl hx3_y2.symm))
       (pair_ne_of (Or.inl hy12) (Or.inr hx2_y2))
       (pair_ne_of (Or.inr hx23) (Or.inl hx3e.2.1.symm)))
     hS1_cov
     (fun v hv => by
       rw [hAc2] at hv; rcases mimp hv with hv' | hv'
       · rw [hv']; exact ⟨{y1, x2}, mim (mss _), mis _ _⟩
       · rw [msmp hv']; exact ⟨{y2, w2}, mis _ _, mis _ _⟩)
     (fun v hv => by
       rw [hAc3] at hv; rcases mimp hv with hv' | hv'
       · rw [hv']; exact ⟨{y1, x3}, mim (mss _), mis _ _⟩
       · rw [msmp hv']; exact ⟨{y2, w3}, mis _ _, mis _ _⟩)
lemma base_match_two_edge_20 (e : P3Env) (R : Finset (Fin 7)) (A : Fin 7 -> (Finset (Fin 13)))
   {p q : Fin 13} (hpq : p ≠ q)
   (hedge : ({p, q} : (Finset (Fin 13))) ∈ e.L.filter fun x => x.card = 2)
   {c0 c1 : Fin 7} (hc01 : c0 ≠ c1) (hReq : R = {c0, c1})
   (hAc0 : A c0 = {p, q}) (hAc1 : A c1 = {p, q})
   (hnotS : ∀ c ∈ R, ∀ v ∈ A c, v ∉ e.S c)
   (hdp9 : 9 <= e.d2 p) (hm0 : e.m c0 = 2) (hm1 : e.m c1 = 2)
   (hav_p0 : 2 <= e.avail p c0) (hav_p1 : 2 <= e.avail p c1)
   (hav_q0 : 2 <= e.avail q c0) (hav_q1 : 2 <= e.avail q c1) :
   ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
     (∀ c, N_base c ⊆ e.L.filter fun x => x.card = 2) /\
     (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
     (∀ c, ∀ x ∈ N_base c, Disjoint x (e.S c)) /\
     (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
     (∀ c, c ∉ R -> N_base c = ∅) /\
     (∀ c ∈ R, ∀ v ∈ A c, ∃ x ∈ N_base c, v ∈ x) := by
 let N2 : Fin 13 -> (Finset (Fin 13)) := fun v => (e.L.filter fun x => x.card = 2 /\ v ∈ x).biUnion fun x => x.erase v
 let X : Fin 13 -> Fin 7 -> (Finset (Fin 13)) := fun v c => N2 v \ e.S c
 have hXc : ∀ v c, v ∉ e.S c -> (X v c).card = e.avail v c := fun v c hS =>
   card_N2_sdiff_eq_avail e.L e.hlin v (e.S c) hS
 have hp0S : p ∉ e.S c0 := hnotS c0 (hReq ▸ mis _ _) p (hAc0 ▸ mis _ _)
 have hq0S : q ∉ e.S c0 := hnotS c0 (hReq ▸ mis _ _) q (hAc0 ▸ mim (mss _))
 have hp1S : p ∉ e.S c1 := hnotS c1 (hReq ▸ mim (mss _)) p (hAc1 ▸ mis _ _)
 have hq1S : q ∉ e.S c1 := hnotS c1 (hReq ▸ mim (mss _)) q (hAc1 ▸ mim (mss _))
 have hU5 : 5 <= (X p c0 ∪ X p c1).card := by
   have h := p3_union_pair e p c0 c1 hc01
   rw [hm0, hm1] at h
   change e.d2 p - 2 * 2 <= (X p c0 ∪ X p c1).card at h; omega
 have h4 : 4 <= ((X p c0).erase q ∪ (X p c1).erase q).card := by
   have h1 : (X p c0 ∪ X p c1).erase q = (X p c0).erase q ∪ (X p c1).erase q := by ext x; simp [and_or_left]
   rw [← h1]
   have hq_in : q ∈ X p c0 ∪ X p c1 := mul_ _ (mem_X_of_edge e hpq hedge c0 hq0S)
   rw [ceom hq_in]; omega
 have hge2 : 2 <= ((X p c0).erase q).card \/ 2 <= ((X p c1).erase q).card := by
   have := cul ((X p c0).erase q) ((X p c1).erase q); omega
 have hsolve : ∀ (ca cb : Fin 7), ca ≠ cb -> R = {ca, cb} -> A ca = {p, q} -> A cb = {p, q} ->
     p ∉ e.S ca -> q ∉ e.S ca -> p ∉ e.S cb -> q ∉ e.S cb ->
     2 <= ((X p cb).erase q).card -> 2 <= e.avail q cb ->
     ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
       (∀ c, N_base c ⊆ e.L.filter fun x => x.card = 2) /\
       (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
       (∀ c, ∀ x ∈ N_base c, Disjoint x (e.S c)) /\
       (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
       (∀ c, c ∉ R -> N_base c = ∅) /\
       (∀ c ∈ R, ∀ v ∈ A c, ∃ x ∈ N_base c, v ∈ x) := by
   intro ca cb hab hR' hAa hAb hpa hqa hpb hqb hp2 hq2
   have hX_edge : ∀ v c u, v ∉ e.S c -> u ∈ X v c -> ({v, u} : (Finset (Fin 13))) ∈ e.L.filter (fun x => x.card = 2) /\ u ≠ v /\ Disjoint ({v, u} : (Finset (Fin 13))) (e.S c) :=
     fun v c u hvS huX => by
       obtain ⟨huN, huS⟩ := msdp huX
       obtain ⟨hL, h2, hne⟩ := edge_of_N2 e.L e.hlin huN
       refine ⟨mfr ⟨hL, h2⟩, hne, dlp fun z hz hzS => ?_⟩
       rcases mimp hz with rfl | hz'; exact hvS hzS; rw [msmp hz'] at hzS; exact huS hzS
   have hvq_pos : 1 <= ((X q cb).erase p).card := by
     have h1 := hXc q cb hqb
     by_cases hm : p ∈ X q cb; rw [ceom hm]; omega; rw [eenm hm]; omega
   obtain ⟨vq, hvq⟩ := cp_p hvq_pos
   have hvp_pos : 1 <= (((X p cb).erase q).erase vq).card := by
     by_cases hm : vq ∈ (X p cb).erase q; rw [ceom hm]; omega; rw [eenm hm]; omega
   obtain ⟨vp, hvp⟩ := cp_p hvp_pos
   have hvqe := hX_edge q cb vq hqb (mme hvq)
   have hvpe := hX_edge p cb vp hpb (mme (mme hvp))
   have hvq_p : vq ≠ p := (memp hvq).1
   have hvp_q : vp ≠ q := (memp (mme hvp)).1
   have hvp_vq : vp ≠ vq := (memp hvp).1
   have hdisj_pqa : Disjoint ({p, q} : (Finset (Fin 13))) (e.S ca) := dlp fun z hz hzS => by
     rcases mimp hz with rfl | hz'; exact hpa hzS; rw [msmp hz'] at hzS; exact hqa hzS
   refine mk_nb2 e R A hab hR' {{p, q}} {{q, vq}, {p, vp}}
     (ssir hedge) (isub hvqe.1 (ssir hvpe.1))
     (single_match _) (pair_match (disj_pair_of_ne hpq.symm hvp_q.symm hvq_p hvp_vq.symm))
     (fun f hf => msmp hf ▸ hdisj_pqa)
     (fun f hf => by rcases mimp hf with rfl | hf'; exact hvqe.2.2; rw [msmp hf']; exact hvpe.2.2)
     (disj_sp (pair_ne_of (Or.inl hpq) (Or.inl hvq_p.symm)) (pair_ne_of (Or.inr hvp_q.symm) (Or.inr hpq.symm)))
     (fun v hv => ⟨{p, q}, mss _, hAa ▸ hv⟩)
     (fun v hv => by
       rw [hAb] at hv; rcases mimp hv with hv' | hv'
       · rw [hv']; exact ⟨{p, vp}, mim (mss _), mis _ _⟩
       · rw [msmp hv']; exact ⟨{q, vq}, mis _ _, mis _ _⟩)
 rcases hge2 with h0 | h1
 · exact hsolve c1 c0 hc01.symm (by rw [hReq, pair_comm]) hAc1 hAc0 hp1S hq1S hp0S hq0S h0 hav_q0
 · exact hsolve c0 c1 hc01 hReq hAc0 hAc1 hp0S hq0S hp1S hq1S h1 hav_q1
lemma base_match_two_edge_21 (e : P3Env) (R : Finset (Fin 7)) (A : Fin 7 -> (Finset (Fin 13)))
   {p q : Fin 13} (hpq : p ≠ q)
   (hedge : ({p, q} : (Finset (Fin 13))) ∈ e.L.filter fun x => x.card = 2)
   {c0 c1 c2 : Fin 7} (hc01 : c0 ≠ c1) (hc02 : c0 ≠ c2) (hc12 : c1 ≠ c2)
   (hReq : R = {c0, c1, c2})
   (hAc0 : A c0 = {p, q}) (hAc1 : A c1 = {p, q}) (hAc2 : A c2 = {p})
   (hnotS : ∀ c ∈ R, ∀ v ∈ A c, v ∉ e.S c)
   (hdp9 : e.d2 p = 9) (hdq9 : e.d2 q = 9)
   (hm0 : e.m c0 = 2) (hm1 : e.m c1 = 2)
   (hav_p0 : 2 <= e.avail p c0) (hav_p1 : 3 <= e.avail p c1) (hav_p2 : 1 <= e.avail p c2)
   (hav_q0 : 2 <= e.avail q c0) (hav_q1 : 2 <= e.avail q c1)
   (hif_q : (∀ u ∈ ((e.L.filter fun x => x.card = 2 /\ p ∈ x).biUnion fun x => x.erase p) \ e.S c2, u = q) ->
     3 <= e.avail p c0) :
   ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
     (∀ c, N_base c ⊆ e.L.filter fun x => x.card = 2) /\
     (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
     (∀ c, ∀ x ∈ N_base c, Disjoint x (e.S c)) /\
     (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
     (∀ c, c ∉ R -> N_base c = ∅) /\
     (∀ c ∈ R, ∀ v ∈ A c, ∃ x ∈ N_base c, v ∈ x) := by
 let N2 : Fin 13 -> (Finset (Fin 13)) := fun v => (e.L.filter fun x => x.card = 2 /\ v ∈ x).biUnion fun x => x.erase v
 let X : Fin 13 -> Fin 7 -> (Finset (Fin 13)) := fun v c => N2 v \ e.S c
 have hXc : ∀ v c, v ∉ e.S c -> (X v c).card = e.avail v c := fun v c hS =>
   card_N2_sdiff_eq_avail e.L e.hlin v (e.S c) hS
 have hp0S : p ∉ e.S c0 := hnotS c0 (hReq ▸ mis _ _) p (hAc0 ▸ mis _ _)
 have hq0S : q ∉ e.S c0 := hnotS c0 (hReq ▸ mis _ _) q (hAc0 ▸ mim (mss _))
 have hp1S : p ∉ e.S c1 := hnotS c1 (hReq ▸ mim (mis _ _)) p (hAc1 ▸ mis _ _)
 have hq1S : q ∉ e.S c1 := hnotS c1 (hReq ▸ mim (mis _ _)) q (hAc1 ▸ mim (mss _))
 have hp2S : p ∉ e.S c2 := hnotS c2 (hReq ▸ mim (mim (mss _))) p (hAc2 ▸ mss _)
 have hX_edge : ∀ v c u, v ∉ e.S c -> u ∈ X v c -> ({v, u} : (Finset (Fin 13))) ∈ e.L.filter (fun x => x.card = 2) /\ u ≠ v /\ Disjoint ({v, u} : (Finset (Fin 13))) (e.S c) :=
   fun v c u hvS huX => by
     obtain ⟨huN, huS⟩ := msdp huX
     obtain ⟨hL, h2, hne⟩ := edge_of_N2 e.L e.hlin huN
     refine ⟨mfr ⟨hL, h2⟩, hne, dlp fun z hz hzS => ?_⟩
     rcases mimp hz with rfl | hz'; exact hvS hzS; rw [msmp hz'] at hzS; exact huS hzS
 have hUp5 : 5 <= (X p c0 ∪ X p c1).card := by
   have h := p3_union_pair e p c0 c1 hc01
   rw [hdp9, hm0, hm1] at h
   change 9 - 2 * 2 <= (X p c0 ∪ X p c1).card at h; omega
 have hUq5 : 5 <= (X q c0 ∪ X q c1).card := by
   have h := p3_union_pair e q c0 c1 hc01
   rw [hdq9, hm0, hm1] at h
   change 9 - 2 * 2 <= (X q c0 ∪ X q c1).card at h; omega
 by_cases hex_u : ∃ u ∈ X p c2, u ≠ q
 · obtain ⟨u, huX, huq⟩ := hex_u
   have hue := hX_edge p c2 u hp2S huX
   have hv1_pos : 1 <= ((X q c1).erase p).card := by
     have h1 := hXc q c1 hq1S
     by_cases hm : p ∈ X q c1; rw [ceom hm]; omega; rw [eenm hm]; omega
   obtain ⟨v1, hv1⟩ := cp_p hv1_pos
   have hv1_X := mme hv1; have hv1_p : v1 ≠ p := (memp hv1).1
   have hv1e := hX_edge q c1 v1 hq1S hv1_X
   by_cases hex_u1 : ∃ u1 ∈ X p c1, u1 ≠ q /\ u1 ≠ v1 /\ u1 ≠ u
   · obtain ⟨u1, hu1X, hu1_q, hu1_v1, hu1_u⟩ := hex_u1
     have hu1e := hX_edge p c1 u1 hp1S hu1X
     have hdisj_pq0 : Disjoint ({p, q} : (Finset (Fin 13))) (e.S c0) := dlp fun z hz hzS => by
       rcases mimp hz with rfl | hz'; exact hp0S hzS; rw [msmp hz'] at hzS; exact hq0S hzS
     refine mk_nb3 e R A hc01 hc02 hc12 hReq {{p, q}} {{q, v1}, {p, u1}} {{p, u}}
       (ssir hedge) (isub hv1e.1 (ssir hu1e.1)) (ssir hue.1)
       (single_match _) (pair_match (disj_pair_of_ne hpq.symm hu1_q.symm hv1_p hu1_v1.symm)) (single_match _)
       (fun f hf => msmp hf ▸ hdisj_pq0)
       (fun f hf => by rcases mimp hf with rfl | hf'; exact hv1e.2.2; rw [msmp hf']; exact hu1e.2.2)
       (fun f hf => msmp hf ▸ hue.2.2)
       (disj_sp (pair_ne_of (Or.inl hpq) (Or.inl hv1_p.symm)) (pair_ne_of (Or.inr hu1_q.symm) (Or.inr hpq.symm)))
       (disj_ss (pair_ne_of (Or.inr huq.symm) (Or.inl hue.2.1.symm)))
       (disj_sp (pair_ne_of (Or.inl hpq) (Or.inl hv1_p.symm)) (pair_ne_of (Or.inr hu1_u.symm) (Or.inl hu1e.2.1.symm))).symm
       (fun v hv => ⟨{p, q}, mss _, hAc0 ▸ hv⟩)
       (fun v hv => by
         rw [hAc1] at hv; rcases mimp hv with hv' | hv'
         · rw [hv']; exact ⟨{p, u1}, mim (mss _), mis _ _⟩
         · rw [msmp hv']; exact ⟨{q, v1}, mis _ _, mis _ _⟩)
       (fun v hv => by rw [hAc2] at hv; rw [msmp hv]; exact ⟨{p, u}, mss _, mis _ _⟩)
   ·
     have hc1_sub : X p c1 ⊆ {q, v1, u} := fun x hx => by
       by_cases h1 : x = q; exact h1 ▸ mis _ _
       by_cases h2 : x = v1; exact h2 ▸ mim (mis _ _)
       by_cases h3 : x = u; exact h3 ▸ mim (mim (mss _))
       exact absurd ⟨x, hx, h1, h2, h3⟩ hex_u1
     have hc0_rem2 : 2 <= ((X p c0) \ ({q, v1, u} : (Finset (Fin 13)))).card := by
       have hsub : X p c0 ∪ X p c1 ⊆ ((X p c0) \ ({q, v1, u} : (Finset (Fin 13)))) ∪ ({q, v1, u} : (Finset (Fin 13))) := fun x hx => by
         rcases mump hx with h | h
         · by_cases hm : x ∈ ({q, v1, u} : (Finset (Fin 13))); exact mur_ _ hm; exact mul_ _ (msdr ⟨h, hm⟩)
         · exact mur_ _ (hc1_sub h)
       have hle := clc hsub; have hun := cul ((X p c0) \ ({q, v1, u} : (Finset (Fin 13)))) ({q, v1, u} : (Finset (Fin 13)))
       have h3 : ({q, v1, u} : (Finset (Fin 13))).card <= 3 := by
         have := cil q ({v1, u} : (Finset (Fin 13))); have := card_le_two (a := v1) (b := u); omega
       omega
     have hv0_pos : 1 <= ((X q c0).erase p).card := by
       have h1 := hXc q c0 hq0S
       by_cases hm : p ∈ X q c0; rw [ceom hm]; omega; rw [eenm hm]; omega
     obtain ⟨v0, hv0⟩ := cp_p hv0_pos
     have hv0_X := mme hv0; have hv0_p : v0 ≠ p := (memp hv0).1
     have hv0e := hX_edge q c0 v0 hq0S hv0_X
     have hu0_pos : 1 <= (((X p c0) \ ({q, v1, u} : (Finset (Fin 13)))).erase v0).card := by
       by_cases hm : v0 ∈ (X p c0) \ ({q, v1, u} : (Finset (Fin 13))); rw [ceom hm]; omega; rw [eenm hm]; omega
     obtain ⟨u0, hu0⟩ := cp_p hu0_pos
     obtain ⟨hu0X, hu0n⟩ := msdp (mme hu0)
     have hu0e := hX_edge p c0 u0 hp0S hu0X
     have hu0_q : u0 ≠ q := fun h => hu0n (h ▸ mis _ _)
     have hu0_u : u0 ≠ u := fun h => hu0n (h ▸ mim (mim (mss _)))
     have hu0_v0 : u0 ≠ v0 := (memp hu0).1
     have hdisj_pq1 : Disjoint ({p, q} : (Finset (Fin 13))) (e.S c1) := dlp fun z hz hzS => by
       rcases mimp hz with rfl | hz'; exact hp1S hzS; rw [msmp hz'] at hzS; exact hq1S hzS
     refine mk_nb3 e R A hc01 hc02 hc12 hReq {{q, v0}, {p, u0}} {{p, q}} {{p, u}}
       (isub hv0e.1 (ssir hu0e.1)) (ssir hedge) (ssir hue.1)
       (pair_match (disj_pair_of_ne hpq.symm hu0_q.symm hv0_p hu0_v0.symm)) (single_match _) (single_match _)
       (fun f hf => by rcases mimp hf with rfl | hf'; exact hv0e.2.2; rw [msmp hf']; exact hu0e.2.2)
       (fun f hf => msmp hf ▸ hdisj_pq1)
       (fun f hf => msmp hf ▸ hue.2.2)
       (disj_sp (pair_ne_of (Or.inl hpq) (Or.inl hv0_p.symm)) (pair_ne_of (Or.inr hu0_q.symm) (Or.inr hpq.symm))).symm
       (disj_sp (pair_ne_of (Or.inl hpq) (Or.inl hv0_p.symm)) (pair_ne_of (Or.inr hu0_u.symm) (Or.inl hu0e.2.1.symm))).symm
       (disj_ss (pair_ne_of (Or.inr huq.symm) (Or.inl hue.2.1.symm)))
       (fun v hv => by
         rw [hAc0] at hv; rcases mimp hv with hv' | hv'
         · rw [hv']; exact ⟨{p, u0}, mim (mss _), mis _ _⟩
         · rw [msmp hv']; exact ⟨{q, v0}, mis _ _, mis _ _⟩)
       (fun v hv => ⟨{p, q}, mss _, hAc1 ▸ hv⟩)
       (fun v hv => by rw [hAc2] at hv; rw [msmp hv]; exact ⟨{p, u}, mss _, mis _ _⟩)
 ·
   push Not at hex_u
   have hav_p0_3 : 3 <= e.avail p c0 := hif_q hex_u
   have hq_in_c2 : q ∈ X p c2 := by
     obtain ⟨w, hw⟩ := cp_p (by rw [hXc p c2 hp2S]; omega : 0 < (X p c2).card)
     exact hex_u w hw ▸ hw
   have hq2e := hX_edge p c2 q hp2S hq_in_c2
   have hv0_pos : 1 <= ((X q c0).erase p).card := by
     have h1 := hXc q c0 hq0S; by_cases hm : p ∈ X q c0; rw [ceom hm]; omega; rw [eenm hm]; omega
   have hv1_pos : 1 <= ((X q c1).erase p).card := by
     have h1 := hXc q c1 hq1S; by_cases hm : p ∈ X q c1; rw [ceom hm]; omega; rw [eenm hm]; omega
   have hq_u2 : 2 <= (((X q c0).erase p) ∪ ((X q c1).erase p)).card := by
     have h1 : (X q c0 ∪ X q c1).erase p = (X q c0).erase p ∪ (X q c1).erase p := by ext x; simp [and_or_left]
     rw [← h1]
     by_cases hm : p ∈ X q c0 ∪ X q c1; rw [ceom hm]; omega; rw [eenm hm]; omega
   have hv01_ex : ∃ v0 ∈ (X q c0).erase p, ∃ v1 ∈ (X q c1).erase p, v0 ≠ v1 := by
     by_cases h2 : 2 <= ((X q c0).erase p).card
     · obtain ⟨v1, hv1⟩ := cp_p hv1_pos
       have hpos : 1 <= (((X q c0).erase p).erase v1).card := by
         by_cases hm : v1 ∈ (X q c0).erase p; rw [ceom hm]; omega; rw [eenm hm]; omega
       obtain ⟨v0, hv0⟩ := cp_p hpos
       exact ⟨v0, mme hv0, v1, hv1, (memp hv0).1⟩
     · obtain ⟨v0, hv0eq⟩ := ce1p (by omega : ((X q c0).erase p).card = 1)
       have hv0m : v0 ∈ (X q c0).erase p := hv0eq ▸ mss v0
       have hpos : 1 <= (((X q c1).erase p).erase v0).card := by
         by_contra h0
         have hsub : ((X q c0).erase p) ∪ ((X q c1).erase p) ⊆ {v0} := fun x hx => by
           rcases mump hx with h | h
           · rw [hv0eq] at h; exact h
           · by_contra hne; exact h0 (cp_r ⟨x, memr ⟨fun h' => hne (mem_singleton.mpr h'), h⟩⟩)
         have := clc hsub; rw [csing] at this; omega
       obtain ⟨v1, hv1⟩ := cp_p hpos
       exact ⟨v0, hv0m, v1, mme hv1, (memp hv1).1.symm⟩
   obtain ⟨v0, hv0m, v1, hv1m, hv01⟩ := hv01_ex
   let Y0 := (X p c0) \ ({q, v0} : (Finset (Fin 13)))
   let Y1 := (X p c1) \ ({q, v1} : (Finset (Fin 13)))
   have hY0_pos : 1 <= Y0.card := by
     have h1 := hXc p c0 hp0S; have hsd := csdi (X p c0) ({q, v0} : (Finset (Fin 13)))
     have hi : (X p c0 ∩ ({q, v0} : (Finset (Fin 13)))).card <= ({q, v0} : (Finset (Fin 13))).card := clc inter_subset_right
     have h2 := card_le_two (a := q) (b := v0); change 1 <= ((X p c0) \ ({q, v0} : (Finset (Fin 13)))).card; omega
   have hY1_pos : 1 <= Y1.card := by
     have h1 := hXc p c1 hp1S; have hsd := csdi (X p c1) ({q, v1} : (Finset (Fin 13)))
     have hi : (X p c1 ∩ ({q, v1} : (Finset (Fin 13)))).card <= ({q, v1} : (Finset (Fin 13))).card := clc inter_subset_right
     have h2 := card_le_two (a := q) (b := v1); change 1 <= ((X p c1) \ ({q, v1} : (Finset (Fin 13)))).card; omega
   have hY01_2 : 2 <= (Y0 ∪ Y1).card := by
     have hsub : (X p c0 ∪ X p c1) \ ({q, v0, v1} : (Finset (Fin 13))) ⊆ Y0 ∪ Y1 := fun x hx => by
       obtain ⟨hU, hnot⟩ := msdp hx
       rcases mump hU with h0 | h1
       · exact mul_ _ (msdr ⟨h0, fun hm => by
           rcases mimp hm with rfl | hm'; exact hnot (mis _ _)
           exact hnot (mim (mis _ _ |> fun h => (msmp hm') ▸ h))⟩)
       · exact mur_ _ (msdr ⟨h1, fun hm => by
           rcases mimp hm with rfl | hm'; exact hnot (mis _ _)
           exact hnot (mim (mim (mem_singleton.mpr (msmp hm'))))⟩)
     have hsd := csdi (X p c0 ∪ X p c1) ({q, v0, v1} : (Finset (Fin 13)))
     have hi : ((X p c0 ∪ X p c1) ∩ ({q, v0, v1} : (Finset (Fin 13)))).card <= ({q, v0, v1} : (Finset (Fin 13))).card := clc inter_subset_right
     have h3 : ({q, v0, v1} : (Finset (Fin 13))).card <= 3 := by
       have := cil q ({v0, v1} : (Finset (Fin 13))); have := card_le_two (a := v0) (b := v1); omega
     have hle := clc hsub; omega
   have hu01_ex : ∃ u0 ∈ Y0, ∃ u1 ∈ Y1, u0 ≠ u1 := by
     by_cases h2 : 2 <= Y0.card
     · obtain ⟨u1, hu1⟩ := cp_p hY1_pos
       have hpos : 1 <= (Y0.erase u1).card := by
         by_cases hm : u1 ∈ Y0; rw [ceom hm]; omega; rw [eenm hm]; omega
       obtain ⟨u0, hu0⟩ := cp_p hpos
       exact ⟨u0, mme hu0, u1, hu1, (memp hu0).1⟩
     · obtain ⟨u0, hu0eq⟩ := ce1p (by omega : Y0.card = 1)
       have hu0m : u0 ∈ Y0 := hu0eq ▸ mss u0
       have hpos : 1 <= (Y1.erase u0).card := by
         by_contra h0
         have hsub : Y0 ∪ Y1 ⊆ {u0} := fun x hx => by
           rcases mump hx with h | h
           · rw [hu0eq] at h; exact h
           · by_contra hne; exact h0 (cp_r ⟨x, memr ⟨fun h' => hne (mem_singleton.mpr h'), h⟩⟩)
         have := clc hsub; rw [csing] at this; omega
       obtain ⟨u1, hu1⟩ := cp_p hpos
       exact ⟨u0, hu0m, u1, mme hu1, (memp hu1).1.symm⟩
   obtain ⟨u0, hu0Y, u1, hu1Y, hu01⟩ := hu01_ex
   obtain ⟨hu0X, hu0n⟩ := msdp hu0Y; obtain ⟨hu1X, hu1n⟩ := msdp hu1Y
   have hv0e := hX_edge q c0 v0 hq0S (mme hv0m)
   have hv1e := hX_edge q c1 v1 hq1S (mme hv1m)
   have hu0e := hX_edge p c0 u0 hp0S hu0X
   have hu1e := hX_edge p c1 u1 hp1S hu1X
   have hv0_p : v0 ≠ p := (memp hv0m).1; have hv1_p : v1 ≠ p := (memp hv1m).1
   have hu0_q : u0 ≠ q := fun h => hu0n (h ▸ mis _ _)
   have hu0_v0 : u0 ≠ v0 := fun h => hu0n (h ▸ mim (mss _))
   have hu1_q : u1 ≠ q := fun h => hu1n (h ▸ mis _ _)
   have hu1_v1 : u1 ≠ v1 := fun h => hu1n (h ▸ mim (mss _))
   refine mk_nb3 e R A hc01 hc02 hc12 hReq {{q, v0}, {p, u0}} {{q, v1}, {p, u1}} {{p, q}}
     (isub hv0e.1 (ssir hu0e.1))
     (isub hv1e.1 (ssir hu1e.1))
     (ssir hq2e.1)
     (pair_match (disj_pair_of_ne hpq.symm hu0_q.symm hv0_p hu0_v0.symm))
     (pair_match (disj_pair_of_ne hpq.symm hu1_q.symm hv1_p hu1_v1.symm))
     (single_match _)
     (fun f hf => by rcases mimp hf with rfl | hf'; exact hv0e.2.2; rw [msmp hf']; exact hu0e.2.2)
     (fun f hf => by rcases mimp hf with rfl | hf'; exact hv1e.2.2; rw [msmp hf']; exact hu1e.2.2)
     (fun f hf => msmp hf ▸ hq2e.2.2)
     (disj_pp
       (pair_ne_of (Or.inr hv01) (Or.inl hv1e.2.1.symm))
       (pair_ne_of (Or.inl hpq.symm) (Or.inl hu1_q.symm))
       (pair_ne_of (Or.inl hpq) (Or.inr hu0_q))
       (pair_ne_of (Or.inr hu01) (Or.inl hu1e.2.1.symm)))
     (disj_sp (pair_ne_of (Or.inl hpq) (Or.inl hv0_p.symm)) (pair_ne_of (Or.inr hu0_q.symm) (Or.inr hpq.symm))).symm
     (disj_sp (pair_ne_of (Or.inl hpq) (Or.inl hv1_p.symm)) (pair_ne_of (Or.inr hu1_q.symm) (Or.inr hpq.symm))).symm
     (fun v hv => by
       rw [hAc0] at hv; rcases mimp hv with hv' | hv'
       · rw [hv']; exact ⟨{p, u0}, mim (mss _), mis _ _⟩
       · rw [msmp hv']; exact ⟨{q, v0}, mis _ _, mis _ _⟩)
     (fun v hv => by
       rw [hAc1] at hv; rcases mimp hv with hv' | hv'
       · rw [hv']; exact ⟨{p, u1}, mim (mss _), mis _ _⟩
       · rw [msmp hv']; exact ⟨{q, v1}, mis _ _, mis _ _⟩)
     (fun v hv => by rw [hAc2] at hv; rw [msmp hv]; exact ⟨{p, q}, mss _, mis _ _⟩)
end E19H2H1P3Final
namespace E19H2H1P3Top
open E19H2H1P3 E19H2H1P3Close E19H2H1P3Main E19H2H1P3Final
lemma m3_add_one_le_lg (e : P3Env) :
   (univ.filter fun c : Fin 7 => 3 <= e.m c).card + 1 <= (univ.filter fun c : Fin 7 => e.w c <= 4).card := by
 let M3 := univ.filter fun c : Fin 7 => 3 <= e.m c
 let Lg := univ.filter fun c : Fin 7 => e.w c <= 4
 have hdj : Disjoint M3 Lg := dlp fun c h1 h2 => by
   have := (m_equivs (e.ha_le2 c) (e.hw_eq c) (e.hw_ge3 c)).2.2.1.mpr (mfp h2).2
   have := (mfp h1).2; dsimp only [P3Env.m] at *; omega
 have hsum := e.hsum_m; have h13 := e.hL3_hi
 have hpart : ∑ c : Fin 7, e.m c = (∑ c ∈ M3, e.m c) + (∑ c ∈ Lg, e.m c) + ∑ c ∈ (univ \ (M3 ∪ Lg)), e.m c := by
   rw [← sum_union hdj, ← sum_union disjoint_sdiff]; congr 1; ext c; simp [M3, Lg]
 have h1 : 3 * M3.card <= ∑ c ∈ M3, e.m c :=
   (by simp [mul_comm] : 3 * M3.card = ∑ _c ∈ M3, 3).trans_le (sls fun c hc => (mfp hc).2)
 have h2 : Lg.card <= ∑ c ∈ Lg, e.m c :=
   (by simp : Lg.card = ∑ _c ∈ Lg, 1).trans_le (sls fun c _ => e.hm_ge1 c)
 have hcomp : (univ \ (M3 ∪ Lg)).card = 7 - M3.card - Lg.card := by
   rw [csds (suniv _), cuod hdj, cuniv, cfin]
   have : M3.card + Lg.card <= 7 := by rw [← cuod hdj]; exact (clc (suniv _)).trans (by rw [cuniv, cfin])
   omega
 have h3 : 2 * (7 - M3.card - Lg.card) <= ∑ c ∈ univ \ (M3 ∪ Lg), e.m c := by
   calc 2 * (7 - M3.card - Lg.card) = ∑ _c ∈ univ \ (M3 ∪ Lg), 2 := by simp [hcomp, mul_comm]
     _ <= _ := sls fun c hc => by
         have hnot : c ∉ M3 ∪ Lg := (msdp hc).2
         have hgt4 : 5 <= e.w c := by by_contra h; exact hnot (mur_ _ (mfr ⟨mem_univ c, by omega⟩))
         have h6 : 6 <= e.w c := by have := (m_equivs (e.ha_le2 c) (e.hw_eq c) (e.hw_ge3 c)).1; omega
         exact (m_equivs (e.ha_le2 c) (e.hw_eq c) (e.hw_ge3 c)).2.2.2.1.mpr h6
 change M3.card + 1 <= Lg.card; omega
lemma w_eq_6_or_9_of_a_full (e : P3Env) {S : Finset (Fin 7)}
   (hS5 : ∑ c ∈ S, e.a c = 5) {c : Fin 7} (hcS : c ∉ S) (h6 : 6 <= e.w c) (h11 : e.w c <= 11) :
   e.w c = 6 \/ e.w c = 9 := by
 have ha0 : e.a c = 0 := by
   have hsub : insert c S ⊆ univ := suniv _
   have h1 : ∑ x ∈ insert c S, e.a x <= ∑ x : Fin 7, e.a x :=
     sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
   rw [sum_insert hcS, hS5, e.hsum_a] at h1; omega
 have hweq := e.hw_eq c; omega
lemma no_three_8_10_11_with_w4 (e : P3Env)
   (hLg2 : (univ.filter fun c : Fin 7 => e.w c <= 4).card = 2)
   {v : Fin 13} (hn4L : 1 <= (univ.filter fun cL : Fin 7 => v ∈ e.S cL /\ e.w cL = 4).card)
   (Ru : Finset (Fin 7)) (hRu3 : Ru.card = 3)
   (hRu_w : ∀ c ∈ Ru, e.w c = 8 \/ e.w c = 10 \/ e.w c = 11) : False := by
 obtain ⟨cL, hcL⟩ := cp_p (by omega : 0 < (univ.filter fun cL : Fin 7 => v ∈ e.S cL /\ e.w cL = 4).card)
 have hwL4 : e.w cL = 4 := (mfp hcL).2.2
 have haL1 : e.a cL = 1 := by have := e.hw_eq cL; have := e.ha_le2 cL; omega
 have hcL_not : cL ∉ Ru := fun h => by have := hRu_w cL h; omega
 have hM3_le1 : (univ.filter fun c : Fin 7 => 3 <= e.m c).card <= 1 := by
   have := m3_add_one_le_lg e; omega
 let Ru8 := Ru.filter fun c => e.w c = 8
 let RuM := Ru.filter fun c => 9 <= e.w c
 have hdj : Disjoint Ru8 RuM := dlp fun c h1 h2 => by have := (mfp h1).2; have := (mfp h2).2; omega
 have hun : Ru = Ru8 ∪ RuM := by
   ext c; simp only [Ru8, RuM, mem_union, mem_filter]
   constructor
   · intro hc; rcases hRu_w c hc with h | h | h
     · exact Or.inl ⟨hc, h⟩
     · exact Or.inr ⟨hc, by omega⟩
     · exact Or.inr ⟨hc, by omega⟩
   · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
 have hRuM_le1 : RuM.card <= 1 := (clc fun c hc => mfr ⟨mem_univ c,
   (m_equivs (e.ha_le2 c) (e.hw_eq c) (e.hw_ge3 c)).2.2.2.2.1.mpr (mfp hc).2⟩).trans hM3_le1
 have hRu8_le2 : Ru8.card <= 2 := (clc fun c hc => mfr ⟨mem_univ c, (mfp hc).2⟩).trans (w8_card_le2 e)
 have hsp : Ru8.card + RuM.card = 3 := by rw [← cuod hdj, ← hun, hRu3]
 have hRu8_2 : Ru8.card = 2 := by omega
 have hRuM_1 : RuM.card = 1 := by omega
 have hsum_a : 6 <= ∑ c ∈ insert cL Ru, e.a c := by
   rw [sum_insert hcL_not, hun, sum_union hdj]
   have h1 : 2 * Ru8.card <= ∑ c ∈ Ru8, e.a c :=
     (by simp [mul_comm] : 2 * Ru8.card = ∑ _c ∈ Ru8, 2).trans_le
       (sls fun c hc => by have := e.hw_eq c; have := e.ha_le2 c; have := (mfp hc).2; omega)
   have h2 : RuM.card <= ∑ c ∈ RuM, e.a c :=
     (by simp : RuM.card = ∑ _c ∈ RuM, 1).trans_le
       (sls fun c hc => by
         have := e.hw_eq c; have := e.ha_le2 c
         rcases hRu_w c (mfp hc).1 with h | h | h <;> [have := (mfp hc).2; skip; skip] <;> omega)
   omega
 have hle5 : ∑ c ∈ insert cL Ru, e.a c <= 5 := by
   rw [← e.hsum_a]; exact sum_le_sum_of_subset_of_nonneg (suniv _) (fun _ _ _ => Nat.zero_le _)
 omega
lemma branchA_no_t12_in_PR (e : P3Env) (T : (Finset (Fin 13))) (_hTP : T ⊆ e.P) (hsT : e.s ∈ T)
   (hT_spec :
     (T = {e.s} /\ (∀ v ∈ e.P, v ≠ e.s -> 8 <= e.d2 v) /\ (e.P.card = 3 -> ∀ v ∈ e.P, e.d2 v = 9)) \/
     (∃ y2 ∈ e.P, e.s ≠ y2 /\ T = {e.s, y2} /\
       (e.d2 e.s = 7 \/ e.d2 y2 = 7 \/ (univ.filter fun u : Fin 13 => u ∉ e.P /\ e.d4 u = 0).card <= 1) /\
       (∀ u ∈ e.P, u ∉ T -> e.d2 u = 9 -> (∀ v ∈ e.P, e.d2 v ≠ 7) -> ∀ v ∈ e.P, 9 <= e.d2 v)))
   (hLg2 : 2 <= (univ.filter fun c : Fin 7 => e.w c <= 4).card)
   (A : Fin 7 -> (Finset (Fin 13)))
   (hAsub : ∀ c, A c ⊆ e.P)
   (hAav : ∀ c, ∀ v ∈ A c, 1 <= e.avail v c /\ e.w c <= 11)
   (hAdeg : ∀ v ∈ e.P, (univ.filter fun c : Fin 7 => v ∈ A c).card =
     (if v ∈ T then e.d2 v - 6 else e.d2 v - 5))
   (hAcap : ∀ c, (A c).card <= cap1 e c)
   (hAphi : ∀ v ∈ e.P, ∀ j1 j2 : Fin 7, j1 ≠ j2 ->
     v ∈ A j1 -> 1 <= e.avail v j2 -> e.w j2 <= 11 -> v ∉ A j2 -> (A j2).card + 1 <= cap1 e j2 ->
     2 * (A j1).card + 3 * e.avail v j2 <= 2 * ((A j2).card + 1) + 3 * e.avail v j1)
   (R : Finset (Fin 7)) (hstuck : ∀ c ∈ R, ¬ CanLastP3 e A R c)
   (v : Fin 13) (hvPR : v ∈ R.biUnion A) : e.d2 v <= 10 := by
 by_contra hgt
 have hvP : v ∈ e.P := by obtain ⟨c, _, hvc⟩ := mbup hvPR; exact hAsub c hvc
 have hd12 : e.d2 v = 12 := by
   rcases e.htypes v hvP with ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ <;> omega
 have hvs : v = e.s := e.hs10 v hvP (by change 10 <= e.d2 v; omega)
 subst hvs
 have ⟨hR_basic, hsl0, hT_sl1⟩ := branchA_wle8_sl_char e T hsT hLg2 A hAsub hAav hAdeg hAcap hAphi R hstuck
 dsimp only at hsl0 hT_sl1
 have hcap_lg : ∀ k, e.w k <= 4 -> 3 <= cap1 e k := fun k h => by dsimp only [cap1]; rw [if_pos h]
 have hAphi' : ∀ u ∈ e.P, ∀ j1 j2 : Fin 7, j1 ≠ j2 -> u ∈ A j1 -> 1 <= e.avail u j2 -> u ∉ A j2 ->
     (A j2).card + 1 <= cap1 e j2 ->
     2 * (A j1).card + 3 * e.avail u j2 <= 2 * ((A j2).card + 1) + 3 * e.avail u j1 :=
   fun u huP j1 j2 hne hu1 hav2 hu2 hcap2 => by
     have hw11 : e.w j2 <= 11 := by
       by_contra hgt'; dsimp only [cap1] at hcap2; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hcap2; omega
     exact hAphi u huP j1 j2 hne hu1 hav2 hw11 hu2 hcap2
 have hnotS : ∀ c ∈ R, ∀ u ∈ A c, u ∉ e.S c := fun c _ u hu hS => by
   have h0 : e.avail u c = 0 := by
     rw [P3Env.avail, card_eq_zero, eq_empty_iff_forall_notMem]
     intro x hx; exact dl_p (mfp hx).2 (mfp (mfp hx).1).2.2 hS
   have := (hAav c u hu).1; omega
 let deg := fun u : Fin 13 => (R.filter fun c => u ∈ A c).card
 have hno2 : ∀ c ∈ R, e.s ∈ A c -> (A c).card = 1 := fun c hcR hsAc => by
   by_contra hne1
   have hle2 := (hR_basic c hcR).2.2.2
   have hpos : 1 <= (A c).card := cp_r ⟨e.s, hsAc⟩
   have h2 : (A c).card = 2 := by omega
   have hw8 : e.w c <= 8 := by
     by_contra hgt8; have hcap := hAcap c; dsimp only [cap1] at hcap
     rw [if_neg (by omega), if_neg (by omega)] at hcap; split_ifs at hcap <;> omega
   obtain ⟨u, hu⟩ := cp_p (by rw [ceom hsAc, h2]; omega : 0 < ((A c).erase e.s).card)
   have hsu : e.s ≠ u := (memp hu).1.symm; have huA := mme hu
   have hAeq : A c = {e.s, u} := (eoscl (isub hsAc (ssir huA)) (by rw [cpair hsu, h2])).symm
   have hs_gt : (R.filter fun x => e.s ∈ A x).card < e.avail e.s c := by
     by_contra hle; have := (hT_sl1 c hcR e.s hsAc hsT hw8 (by omega)).2.2.2.2; rcases this with ⟨h,_⟩ | ⟨h,_⟩ <;> omega
   have hu_sl0 : e.avail u c <= (R.filter fun x => u ∈ A x).card - 1 := by
     rcases stuck_pair_char e A R hcR (hstuck c hcR) hsu hAeq with h | h | ⟨h, _⟩
     · omega
     · exact h
     · omega
   have hu_info := hsl0 c hcR u huA hw8 hu_sl0
   obtain ⟨hu9, huNotT, hLg_eq2, hn4u1, hdegu3, _, _⟩ := hu_info
   let Ru := R.filter fun c' => u ∈ A c'
   have hRu_w : ∀ c' ∈ Ru, e.w c' = 8 \/ e.w c' = 10 \/ e.w c' = 11 := fun c' hc' => by
     have hc'R := (mfp hc').1; have hu' := (mfp hc').2
     have ⟨h6', h11', _, hle2'⟩ := hR_basic c' hc'R
     have hne9 : e.w c' ≠ 9 := fun hw9 => by
       have h1' : (A c').card = 1 := by
         have hcap := hAcap c'; dsimp only [cap1] at hcap
         rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)] at hcap
         have := cp_r ⟨u, hu'⟩; omega
       have hAeq' : A c' = {u} := (eoscl (ssir hu') (by rw [csing, h1'])).symm
       have hst := stuck_single_char e A R hc'R (hstuck c' hc'R) hAeq'
       have hlb9 := (av_lb_full e u c' (hnotS c' hc'R u hu')).2.2.2 (by omega)
       change (R.filter fun x => u ∈ A x).card = 3 at hdegu3
       omega
     by_cases hw8' : e.w c' <= 8
     · by_contra hne8
       have hw7' : e.w c' <= 7 := by omega
       have hav_u3 : 3 <= e.avail u c' := by
         have ⟨h6b, h7b, _, _⟩ := av_lb_full e u c' (hnotS c' hc'R u hu')
         rcases (by omega : e.w c' = 6 \/ e.w c' = 7) with h | h
         · have := h6b h; omega
         · have := h7b h; omega
       have hAc'_pos : 1 <= (A c').card := cp_r ⟨u, hu'⟩
       rcases (by omega : (A c').card = 1 \/ (A c').card = 2) with h1' | h2'
       · have hAeq' : A c' = {u} := (eoscl (ssir hu') (by rw [csing, h1'])).symm
         have hst := stuck_single_char e A R hc'R (hstuck c' hc'R) hAeq'
         change (R.filter fun x => u ∈ A x).card = 3 at hdegu3; omega
       · obtain ⟨y, hy⟩ := cp_p (by rw [ceom hu', h2']; omega : 0 < ((A c').erase u).card)
         have huy : u ≠ y := (memp hy).1.symm; have hyA := mme hy
         have hAeq' : A c' = {u, y} := (eoscl (isub hu' (ssir hyA)) (by rw [cpair huy, h2'])).symm
         have hyT : y ∈ T := by
           by_cases hys : y = e.s
           · exact hys ▸ hsT
           · have hyP := hAsub c' hyA; have huP := hAsub c' hu'
             have hP3 : e.P.card = 3 := by
               have hsub : ({e.s, u, y} : (Finset (Fin 13))) ⊆ e.P := isub e.hsP (isub huP (ssir hyP))
               have h3 : ({e.s, u, y} : (Finset (Fin 13))).card = 3 := by
                 rw [cinm (by simp [hsu, Ne.symm hys]), cpair huy]
               have := clc hsub; have hle : e.P.card <= 3 := e.hP3; omega
             rcases hT_spec with ⟨_, _, hall9⟩ | ⟨y2, hy2P, hsy2, hTeq, _, _⟩
             · have := hall9 hP3 e.s e.hsP; omega
             · have hPeq : e.P = {e.s, u, y} := (eoscl (isub e.hsP (isub huP (ssir hyP)))
                 (by rw [cinm (by simp [hsu, Ne.symm hys]), cpair huy]; exact hP3.le)).symm
               rw [hPeq] at hy2P; rcases mimp hy2P with h | h
               · exact absurd h.symm hsy2
               · rcases mimp h with h' | h'
                 · exact absurd (hTeq ▸ h' ▸ mim (mss _)) huNotT
                 · rw [← msmp h']; exact hTeq ▸ mim (mss _)
         have hy_gt : (R.filter fun x => y ∈ A x).card < e.avail y c' := by
           by_contra hle; have := (hT_sl1 c' hc'R y hyA hyT hw8' (by omega)).2.1; omega
         rcases stuck_pair_char e A R hc'R (hstuck c' hc'R) huy hAeq' with h | h | ⟨_, h⟩
         · change (R.filter fun x => u ∈ A x).card = 3 at hdegu3; omega
         · omega
         · omega
     · omega
   exact no_three_8_10_11_with_w4 e hLg_eq2 (by rw [hn4u1]) Ru hdegu3 hRu_w
 let Rs := R.filter fun c => e.s ∈ A c
 have hRs_ne : Rs.Nonempty := by
   obtain ⟨c, hcR, hsc⟩ := mbup hvPR; exact ⟨c, mfr ⟨hcR, hsc⟩⟩
 have hRs_stuck : ∀ c ∈ Rs, e.avail e.s c <= Rs.card - 1 := fun c hc => by
   have hcR := (mfp hc).1; have hsAc := (mfp hc).2
   have h1 := hno2 c hcR hsAc
   have hAeq : A c = {e.s} := (eoscl (ssir hsAc) (by rw [csing, h1])).symm
   exact stuck_single_char e A R hcR (hstuck c hcR) hAeq
 have hRs2 : 2 <= Rs.card := by
   obtain ⟨c0, hc0⟩ := hRs_ne; have := hRs_stuck c0 hc0; have := (hAav c0 e.s (mfp hc0).2).1; omega
 have hRs_lg : ∀ k : Fin 7, e.w k <= 4 -> e.s ∉ e.S k -> e.s ∈ A k := by
   obtain ⟨c0, hc0⟩ := hRs_ne
   have hst := hRs_stuck c0 hc0
   have hter : ((R.erase c0).filter fun c' => e.s ∈ A c').card = Rs.card - 1 := by
     have h1 : (R.erase c0).filter (fun c' => e.s ∈ A c') = Rs.erase c0 := by ext x; simp [Rs, mem_filter, mem_erase, and_assoc]
     rw [h1, ceom hc0]
   exact tight_uses_all_light e T hsT A (cap1 e) hcap_lg hAsub (fun c u hu => (hAav c u hu).1)
     hAdeg hAphi' R hstuck (mfp hc0).1 (mfp hc0).2 (by rw [hter]; omega)
 by_cases hLg3 : 3 <= (univ.filter fun c : Fin 7 => e.w c <= 4).card
 · exact branchA_no_1v_lg3 e T hsT hLg3 A hAdeg Rs hRs2 (fun c hc => ⟨(hR_basic c (mfp hc).1).1, (hR_basic c (mfp hc).1).2.1⟩)
     e.hsP (fun c hc => (mfp hc).2) (fun c hc => hnotS c (mfp hc).1 e.s (mfp hc).2) hRs_lg hRs_stuck
 · have hM3_le1 : (univ.filter fun c : Fin 7 => 3 <= e.m c).card <= 1 := by have := m3_add_one_le_lg e; omega
   have hex_le8 : (Rs \ (univ.filter fun c : Fin 7 => 3 <= e.m c)).Nonempty := by
     refine cp_p ?_
     have h1 := csdi Rs (univ.filter fun c : Fin 7 => 3 <= e.m c)
     have h2 : (Rs ∩ (univ.filter fun c : Fin 7 => 3 <= e.m c)).card <= (univ.filter fun c : Fin 7 => 3 <= e.m c).card := clc inter_subset_right
     omega
   obtain ⟨c0, hc0⟩ := hex_le8
   have hc0Rs := (msdp hc0).1; have hc0_notM3 := (msdp hc0).2
   have hw8 : e.w c0 <= 8 := by
     by_contra hgt8; exact hc0_notM3 (mfr ⟨mem_univ c0, (m_equivs (e.ha_le2 c0) (e.hw_eq c0) (e.hw_ge3 c0)).2.2.2.2.1.mpr (by omega)⟩)
   have hRs_le4 : Rs.card <= 4 := by
     have hdeg := deg_R_bound_of_all_light e T A hAdeg Rs (fun c hc => (hR_basic c (mfp hc).1).1) e.hsP hRs_lg
     rw [filter_true_of_mem (fun c hc => (mfp hc).2), if_pos hsT] at hdeg
     have ⟨hn3, hn4, _⟩ := n3L_n4L_props e e.s
     change Rs.card + ((univ.filter fun c : Fin 7 => e.w c <= 4).card -
       ((univ.filter fun cL : Fin 7 => e.s ∈ e.S cL /\ e.w cL = 3).card +
        (univ.filter fun cL : Fin 7 => e.s ∈ e.S cL /\ e.w cL = 4).card)) <= e.d2 e.s - 6 at hdeg
     rcases e.htypes e.s e.hsP with ⟨h4,h3,_⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ <;> omega
   have hav4 : 4 <= e.avail e.s c0 := by
     have h6 := (hR_basic c0 (mfp hc0Rs).1).1
     have ⟨h6b, h7b, h8b, _⟩ := av_lb_full e e.s c0 (hnotS c0 (mfp hc0Rs).1 e.s (mfp hc0Rs).2)
     rcases (by omega : e.w c0 = 6 \/ e.w c0 = 7 \/ e.w c0 = 8) with h | h | h
     · have := h6b h; omega
     · have := h7b h; omega
     · have := h8b h; omega
   have := hRs_stuck c0 hc0Rs; omega
lemma base_match_two_11 (e : P3Env) (R : Finset (Fin 7)) (A : Fin 7 -> (Finset (Fin 13)))
   {p q : Fin 13} (hpq : p ≠ q)
   {cB cL : Fin 7} (hBL : cB ≠ cL) (hReq : R = {cB, cL})
   (hAcB : A cB = {p, q}) (hAcL : A cL = {p})
   (hnotS : ∀ c ∈ R, ∀ v ∈ A c, v ∉ e.S c)
   (hdp9 : 9 <= e.d2 p) (hmB : e.m cB = 2) (hmL : e.m cL = 3)
   (hav_pB : e.avail p cB = 2) (hav_qB : 1 <= e.avail q cB) (hav_pL : 1 <= e.avail p cL) :
   ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
     (∀ c, N_base c ⊆ e.L.filter fun x => x.card = 2) /\
     (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
     (∀ c, ∀ x ∈ N_base c, Disjoint x (e.S c)) /\
     (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
     (∀ c, c ∉ R -> N_base c = ∅) /\
     (∀ c ∈ R, ∀ v ∈ A c, ∃ x ∈ N_base c, v ∈ x) := by
 let N2 : Fin 13 -> (Finset (Fin 13)) := fun v => (e.L.filter fun x => x.card = 2 /\ v ∈ x).biUnion fun x => x.erase v
 let X : Fin 13 -> Fin 7 -> (Finset (Fin 13)) := fun v c => N2 v \ e.S c
 have hXc : ∀ v c, v ∉ e.S c -> (X v c).card = e.avail v c := fun v c hS =>
   card_N2_sdiff_eq_avail e.L e.hlin v (e.S c) hS
 have hpBS : p ∉ e.S cB := hnotS cB (hReq ▸ mis _ _) p (hAcB ▸ mis _ _)
 have hqBS : q ∉ e.S cB := hnotS cB (hReq ▸ mis _ _) q (hAcB ▸ mim (mss _))
 have hpLS : p ∉ e.S cL := hnotS cL (hReq ▸ mim (mss _)) p (hAcL ▸ mss _)
 have hX_edge : ∀ v c u, v ∉ e.S c -> u ∈ X v c -> ({v, u} : (Finset (Fin 13))) ∈ e.L.filter (fun x => x.card = 2) /\ u ≠ v /\ Disjoint ({v, u} : (Finset (Fin 13))) (e.S c) :=
   fun v c u hvS huX => by
     obtain ⟨huN, huS⟩ := msdp huX
     obtain ⟨hL, h2, hne⟩ := edge_of_N2 e.L e.hlin huN
     refine ⟨mfr ⟨hL, h2⟩, hne, dlp fun z hz hzS => ?_⟩
     rcases mimp hz with rfl | hz'; exact hvS hzS; rw [msmp hz'] at hzS; exact huS hzS
 have hU3 : 3 <= (X p cB ∪ X p cL).card := by
   have h := p3_union_pair e p cB cL hBL; rw [hmB, hmL] at h
   change e.d2 p - 2 * 3 <= (X p cB ∪ X p cL).card at h; omega
 by_cases hedge : ({p, q} : (Finset (Fin 13))) ∈ e.L.filter fun x => x.card = 2
 · have hu_pos : 1 <= ((X p cL) \ X p cB).card := by
     have h1 : (X p cB ∪ X p cL).card = (X p cB).card + ((X p cL) \ X p cB).card := by
       rw [← cuod disjoint_sdiff_self_right, union_sdiff_self_eq_union]
     have h2 := hXc p cB hpBS; omega
   obtain ⟨u, hu⟩ := cp_p hu_pos
   obtain ⟨huL, huNotB⟩ := msdp hu
   have huq : u ≠ q := fun h => huNotB (h ▸ mem_X_of_edge e hpq hedge cB hqBS)
   have hue := hX_edge p cL u hpLS huL
   have hdisj_pqB : Disjoint ({p, q} : (Finset (Fin 13))) (e.S cB) := dlp fun z hz hzS => by
     rcases mimp hz with rfl | hz'; exact hpBS hzS; rw [msmp hz'] at hzS; exact hqBS hzS
   refine mk_nb2 e R A hBL hReq {{p, q}} {{p, u}}
     (ssir hedge) (ssir hue.1)
     (single_match _) (single_match _)
     (fun f hf => msmp hf ▸ hdisj_pqB) (fun f hf => msmp hf ▸ hue.2.2)
     (disj_ss (pair_ne_of (Or.inr huq.symm) (Or.inl hue.2.1.symm)))
     (fun v hv => ⟨{p, q}, mss _, hAcB ▸ hv⟩)
     (fun v hv => by rw [hAcL] at hv; rw [msmp hv]; exact ⟨{p, u}, mss _, mis _ _⟩)
 · have hq_notB : q ∉ X p cB := fun h => hedge (hX_edge p cB q hpBS h).1
   have hq_notL : q ∉ X p cL := fun h => hedge (hX_edge p cL q hpLS h).1
   have hp_notB : p ∉ X q cB := fun h => hedge (by have := (hX_edge q cB p hqBS h).1; rwa [pair_comm] at this)
   obtain ⟨vq, hvqX⟩ := cp_p (by rw [hXc q cB hqBS]; omega : 0 < (X q cB).card)
   have hvqe := hX_edge q cB vq hqBS hvqX
   have hvq_p : vq ≠ p := fun h => hp_notB (h ▸ hvqX)
   have hB1 : 1 <= ((X p cB).erase vq).card := by
     have h1 := hXc p cB hpBS; by_cases hm : vq ∈ X p cB; rw [ceom hm]; omega; rw [eenm hm]; omega
   have hL1 : 1 <= (X p cL).card := by rw [hXc p cL hpLS]; exact hav_pL
   have hU2 : 2 <= (((X p cB).erase vq) ∪ X p cL).card := by
     have hsub : (X p cB ∪ X p cL).erase vq ⊆ ((X p cB).erase vq) ∪ X p cL := fun x hx => by
       obtain ⟨hne, hu⟩ := memp hx
       rcases mump hu with h | h; exact mul_ _ (memr ⟨hne, h⟩); exact mur_ _ h
     have h1 : 2 <= ((X p cB ∪ X p cL).erase vq).card := by
       by_cases hm : vq ∈ X p cB ∪ X p cL; rw [ceom hm]; omega; rw [eenm hm]; omega
     exact h1.trans (clc hsub)
   obtain ⟨uB, huB, uL, huL, huBL⟩ := pick_distinct2 hB1 hL1 hU2
   have huBe := hX_edge p cB uB hpBS (mme huB)
   have huLe := hX_edge p cL uL hpLS huL
   have huB_vq : uB ≠ vq := (memp huB).1
   have huB_q : uB ≠ q := fun h => hq_notB (h ▸ mme huB)
   have huL_q : uL ≠ q := fun h => hq_notL (h ▸ huL)
   refine mk_nb2 e R A hBL hReq {{q, vq}, {p, uB}} {{p, uL}}
     (isub hvqe.1 (ssir huBe.1)) (ssir huLe.1)
     (pair_match (disj_pair_of_ne hpq.symm huB_q.symm hvq_p huB_vq.symm)) (single_match _)
     (fun f hf => by rcases mimp hf with rfl | hf'; exact hvqe.2.2; rw [msmp hf']; exact huBe.2.2)
     (fun f hf => msmp hf ▸ huLe.2.2)
     (disj_sp (pair_ne_of (Or.inl hpq) (Or.inl hvq_p.symm)) (pair_ne_of (Or.inr huBL.symm) (Or.inl huBe.2.1.symm))).symm
     (fun v hv => by
       rw [hAcB] at hv; rcases mimp hv with hv' | hv'
       · rw [hv']; exact ⟨{p, uB}, mim (mss _), mis _ _⟩
       · rw [msmp hv']; exact ⟨{q, vq}, mis _ _, mis _ _⟩)
     (fun v hv => by rw [hAcL] at hv; rw [msmp hv]; exact ⟨{p, uL}, mss _, mis _ _⟩)
lemma base_match_two_20_all (e : P3Env) (R : Finset (Fin 7)) (A : Fin 7 -> (Finset (Fin 13)))
   {p q : Fin 13} (hpq : p ≠ q)
   {c0 c1 : Fin 7} (hc01 : c0 ≠ c1) (hReq : R = {c0, c1})
   (hAc0 : A c0 = {p, q}) (hAc1 : A c1 = {p, q})
   (hnotS : ∀ c ∈ R, ∀ v ∈ A c, v ∉ e.S c)
   (hdp9 : 9 <= e.d2 p) (hm0 : e.m c0 = 2) (hm1 : e.m c1 = 2)
   (hav_p0 : 2 <= e.avail p c0) (hav_p1 : 2 <= e.avail p c1)
   (hav_q0 : 2 <= e.avail q c0) (hav_q1 : 2 <= e.avail q c1) :
   ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
     (∀ c, N_base c ⊆ e.L.filter fun x => x.card = 2) /\
     (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
     (∀ c, ∀ x ∈ N_base c, Disjoint x (e.S c)) /\
     (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
     (∀ c, c ∉ R -> N_base c = ∅) /\
     (∀ c ∈ R, ∀ v ∈ A c, ∃ x ∈ N_base c, v ∈ x) := by
 by_cases hedge : ({p, q} : (Finset (Fin 13))) ∈ e.L.filter fun x => x.card = 2
 · exact base_match_two_edge_20 e R A hpq hedge hc01 hReq hAc0 hAc1 hnotS hdp9 hm0 hm1 hav_p0 hav_p1 hav_q0 hav_q1
 · let N2 : Fin 13 -> (Finset (Fin 13)) := fun v => (e.L.filter fun x => x.card = 2 /\ v ∈ x).biUnion fun x => x.erase v
   let X : Fin 13 -> Fin 7 -> (Finset (Fin 13)) := fun v c => N2 v \ e.S c
   have hXc : ∀ v c, v ∉ e.S c -> (X v c).card = e.avail v c := fun v c hS =>
     card_N2_sdiff_eq_avail e.L e.hlin v (e.S c) hS
   have hp0S : p ∉ e.S c0 := hnotS c0 (hReq ▸ mis _ _) p (hAc0 ▸ mis _ _)
   have hq0S : q ∉ e.S c0 := hnotS c0 (hReq ▸ mis _ _) q (hAc0 ▸ mim (mss _))
   have hp1S : p ∉ e.S c1 := hnotS c1 (hReq ▸ mim (mss _)) p (hAc1 ▸ mis _ _)
   have hq1S : q ∉ e.S c1 := hnotS c1 (hReq ▸ mim (mss _)) q (hAc1 ▸ mim (mss _))
   have hX_edge : ∀ v c u, v ∉ e.S c -> u ∈ X v c -> ({v, u} : (Finset (Fin 13))) ∈ e.L.filter (fun x => x.card = 2) /\ u ≠ v /\ Disjoint ({v, u} : (Finset (Fin 13))) (e.S c) :=
     fun v c u hvS huX => by
       obtain ⟨huN, huS⟩ := msdp huX
       obtain ⟨hL, h2, hne⟩ := edge_of_N2 e.L e.hlin huN
       refine ⟨mfr ⟨hL, h2⟩, hne, dlp fun z hz hzS => ?_⟩
       rcases mimp hz with rfl | hz'; exact hvS hzS; rw [msmp hz'] at hzS; exact huS hzS
   have hq0c : 2 <= (X q c0).card := by rw [hXc q c0 hq0S]; exact hav_q0
   have hq1c : 2 <= (X q c1).card := by rw [hXc q c1 hq1S]; exact hav_q1
   obtain ⟨v0, hv0, v1, hv1, hv01⟩ := pick_distinct2 (by omega : 1 <= (X q c0).card) (by omega : 1 <= (X q c1).card)
     (hq0c.trans (clc subset_union_left))
   have hUp5 : 5 <= (X p c0 ∪ X p c1).card := by
     have h := p3_union_pair e p c0 c1 hc01; rw [hm0, hm1] at h
     change e.d2 p - 2 * 2 <= (X p c0 ∪ X p c1).card at h; omega
   have hY0 : 1 <= ((X p c0).erase v0).card := by
     have h1 := hXc p c0 hp0S; by_cases hm : v0 ∈ X p c0; rw [ceom hm]; omega; rw [eenm hm]; omega
   have hY1 : 1 <= ((X p c1).erase v1).card := by
     have h1 := hXc p c1 hp1S; by_cases hm : v1 ∈ X p c1; rw [ceom hm]; omega; rw [eenm hm]; omega
   have hYU : 2 <= (((X p c0).erase v0) ∪ ((X p c1).erase v1)).card := by
     have hsub : (X p c0 ∪ X p c1) \ ({v0, v1} : (Finset (Fin 13))) ⊆ ((X p c0).erase v0) ∪ ((X p c1).erase v1) := fun x hx => by
       obtain ⟨hu, hn⟩ := msdp hx
       rcases mump hu with h | h
       · exact mul_ _ (memr ⟨fun h' => hn (h' ▸ mis _ _), h⟩)
       · exact mur_ _ (memr ⟨fun h' => hn (h' ▸ mim (mss _)), h⟩)
     have hsd := csdi (X p c0 ∪ X p c1) ({v0, v1} : (Finset (Fin 13)))
     have hi : ((X p c0 ∪ X p c1) ∩ ({v0, v1} : (Finset (Fin 13)))).card <= ({v0, v1} : (Finset (Fin 13))).card := clc inter_subset_right
     have h2 := card_le_two (a := v0) (b := v1); have hle := clc hsub; omega
   obtain ⟨u0, hu0, u1, hu1, hu01⟩ := pick_distinct2 hY0 hY1 hYU
   have hv0e := hX_edge q c0 v0 hq0S hv0; have hv1e := hX_edge q c1 v1 hq1S hv1
   have hu0e := hX_edge p c0 u0 hp0S (mme hu0); have hu1e := hX_edge p c1 u1 hp1S (mme hu1)
   have hv0_p : v0 ≠ p := fun h => hedge (by have := hv0e.1; rw [h, pair_comm] at this; exact this)
   have hv1_p : v1 ≠ p := fun h => hedge (by have := hv1e.1; rw [h, pair_comm] at this; exact this)
   have hu0_q : u0 ≠ q := fun h => hedge (h ▸ hu0e.1)
   have hu1_q : u1 ≠ q := fun h => hedge (h ▸ hu1e.1)
   have hu0_v0 : u0 ≠ v0 := (memp hu0).1
   have hu1_v1 : u1 ≠ v1 := (memp hu1).1
   refine mk_nb2 e R A hc01 hReq {{q, v0}, {p, u0}} {{q, v1}, {p, u1}}
     (isub hv0e.1 (ssir hu0e.1))
     (isub hv1e.1 (ssir hu1e.1))
     (pair_match (disj_pair_of_ne hpq.symm hu0_q.symm hv0_p hu0_v0.symm))
     (pair_match (disj_pair_of_ne hpq.symm hu1_q.symm hv1_p hu1_v1.symm))
     (fun f hf => by rcases mimp hf with rfl | hf'; exact hv0e.2.2; rw [msmp hf']; exact hu0e.2.2)
     (fun f hf => by rcases mimp hf with rfl | hf'; exact hv1e.2.2; rw [msmp hf']; exact hu1e.2.2)
     (disj_pp
       (pair_ne_of (Or.inr hv01) (Or.inl hv1e.2.1.symm))
       (pair_ne_of (Or.inl hpq.symm) (Or.inl hu1_q.symm))
       (pair_ne_of (Or.inl hpq) (Or.inr hu0_q))
       (pair_ne_of (Or.inr hu01) (Or.inl hu1e.2.1.symm)))
     (fun v hv => by
       rw [hAc0] at hv; rcases mimp hv with hv' | hv'
       · rw [hv']; exact ⟨{p, u0}, mim (mss _), mis _ _⟩
       · rw [msmp hv']; exact ⟨{q, v0}, mis _ _, mis _ _⟩)
     (fun v hv => by
       rw [hAc1] at hv; rcases mimp hv with hv' | hv'
       · rw [hv']; exact ⟨{p, u1}, mim (mss _), mis _ _⟩
       · rw [msmp hv']; exact ⟨{q, v1}, mis _ _, mis _ _⟩)
lemma base_match_two_30_all (e : P3Env) (R : Finset (Fin 7)) (A : Fin 7 -> (Finset (Fin 13)))
   {p q : Fin 13} (hpq : p ≠ q)
   {c0 c1 c2 : Fin 7} (hc01 : c0 ≠ c1) (hc02 : c0 ≠ c2) (hc12 : c1 ≠ c2) (hReq : R = {c0, c1, c2})
   (hAc0 : A c0 = {p, q}) (hAc1 : A c1 = {p, q}) (hAc2 : A c2 = {p, q})
   (hnotS : ∀ c ∈ R, ∀ v ∈ A c, v ∉ e.S c)
   (hdp9 : e.d2 p = 9) (hdq9 : e.d2 q = 9)
   (hm0 : e.m c0 = 2) (hm1 : e.m c1 = 2) (hm2 : e.m c2 = 2)
   (hav_p0 : 2 <= e.avail p c0) (hav_q0 : 2 <= e.avail q c0)
   (hav_p1 : 3 <= e.avail p c1) (hav_q1 : 3 <= e.avail q c1)
   (hav_p2 : 3 <= e.avail p c2) (hav_q2 : 3 <= e.avail q c2) :
   ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
     (∀ c, N_base c ⊆ e.L.filter fun x => x.card = 2) /\
     (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
     (∀ c, ∀ x ∈ N_base c, Disjoint x (e.S c)) /\
     (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
     (∀ c, c ∉ R -> N_base c = ∅) /\
     (∀ c ∈ R, ∀ v ∈ A c, ∃ x ∈ N_base c, v ∈ x) := by
 let N2 : Fin 13 -> (Finset (Fin 13)) := fun v => (e.L.filter fun x => x.card = 2 /\ v ∈ x).biUnion fun x => x.erase v
 let X : Fin 13 -> Fin 7 -> (Finset (Fin 13)) := fun v c => N2 v \ e.S c
 have hXc : ∀ v c, v ∉ e.S c -> (X v c).card = e.avail v c := fun v c hS =>
   card_N2_sdiff_eq_avail e.L e.hlin v (e.S c) hS
 have hp0S : p ∉ e.S c0 := hnotS c0 (hReq ▸ mis _ _) p (hAc0 ▸ mis _ _)
 have hq0S : q ∉ e.S c0 := hnotS c0 (hReq ▸ mis _ _) q (hAc0 ▸ mim (mss _))
 have hp1S : p ∉ e.S c1 := hnotS c1 (hReq ▸ mim (mis _ _)) p (hAc1 ▸ mis _ _)
 have hq1S : q ∉ e.S c1 := hnotS c1 (hReq ▸ mim (mis _ _)) q (hAc1 ▸ mim (mss _))
 have hp2S : p ∉ e.S c2 := hnotS c2 (hReq ▸ mim (mim (mss _))) p (hAc2 ▸ mis _ _)
 have hq2S : q ∉ e.S c2 := hnotS c2 (hReq ▸ mim (mim (mss _))) q (hAc2 ▸ mim (mss _))
 have hX_edge : ∀ v c u, v ∉ e.S c -> u ∈ X v c -> ({v, u} : (Finset (Fin 13))) ∈ e.L.filter (fun x => x.card = 2) /\ u ≠ v /\ Disjoint ({v, u} : (Finset (Fin 13))) (e.S c) :=
   fun v c u hvS huX => by
     obtain ⟨huN, huS⟩ := msdp huX
     obtain ⟨hL, h2, hne⟩ := edge_of_N2 e.L e.hlin huN
     refine ⟨mfr ⟨hL, h2⟩, hne, dlp fun z hz hzS => ?_⟩
     rcases mimp hz with rfl | hz'; exact hvS hzS; rw [msmp hz'] at hzS; exact huS hzS
 by_cases hedge : ({p, q} : (Finset (Fin 13))) ∈ e.L.filter fun x => x.card = 2
 · have hv1c : 2 <= ((X q c1).erase p).card := by
     have h1 := hXc q c1 hq1S; by_cases hm : p ∈ X q c1; rw [ceom hm]; omega; rw [eenm hm]; omega
   have hv2c : 2 <= ((X q c2).erase p).card := by
     have h1 := hXc q c2 hq2S; by_cases hm : p ∈ X q c2; rw [ceom hm]; omega; rw [eenm hm]; omega
   obtain ⟨v1, hv1, v2, hv2, hv12⟩ := pick_distinct2 (by omega : 1 <= ((X q c1).erase p).card) (by omega : 1 <= ((X q c2).erase p).card)
     (hv1c.trans (clc subset_union_left))
   let Y1 := (X p c1) \ ({q, v1} : (Finset (Fin 13)))
   let Y2 := (X p c2) \ ({q, v2} : (Finset (Fin 13)))
   have hY1 : 1 <= Y1.card := by
     have h1 := hXc p c1 hp1S; have hsd := csdi (X p c1) ({q, v1} : (Finset (Fin 13)))
     have hi : (X p c1 ∩ ({q, v1} : (Finset (Fin 13)))).card <= ({q, v1} : (Finset (Fin 13))).card := clc inter_subset_right
     have h2 := card_le_two (a := q) (b := v1); change 1 <= ((X p c1) \ ({q, v1} : (Finset (Fin 13)))).card; omega
   have hY2 : 1 <= Y2.card := by
     have h1 := hXc p c2 hp2S; have hsd := csdi (X p c2) ({q, v2} : (Finset (Fin 13)))
     have hi : (X p c2 ∩ ({q, v2} : (Finset (Fin 13)))).card <= ({q, v2} : (Finset (Fin 13))).card := clc inter_subset_right
     have h2 := card_le_two (a := q) (b := v2); change 1 <= ((X p c2) \ ({q, v2} : (Finset (Fin 13)))).card; omega
   have hUp5 : 5 <= (X p c1 ∪ X p c2).card := by
     have h := p3_union_pair e p c1 c2 hc12; rw [hdp9, hm1, hm2] at h
     change 9 - 2 * 2 <= (X p c1 ∪ X p c2).card at h; omega
   have hYU : 2 <= (Y1 ∪ Y2).card := by
     have hsub : (X p c1 ∪ X p c2) \ ({q, v1, v2} : (Finset (Fin 13))) ⊆ Y1 ∪ Y2 := fun x hx => by
       obtain ⟨hU, hnot⟩ := msdp hx
       rcases mump hU with h1 | h2
       · exact mul_ _ (msdr ⟨h1, fun hm => by
           rcases mimp hm with rfl | hm'; exact hnot (mis _ _)
           exact hnot (mim (mis _ _ |> fun h => (msmp hm') ▸ h))⟩)
       · exact mur_ _ (msdr ⟨h2, fun hm => by
           rcases mimp hm with rfl | hm'; exact hnot (mis _ _)
           exact hnot (mim (mim (mem_singleton.mpr (msmp hm'))))⟩)
     have hsd := csdi (X p c1 ∪ X p c2) ({q, v1, v2} : (Finset (Fin 13)))
     have hi : ((X p c1 ∪ X p c2) ∩ ({q, v1, v2} : (Finset (Fin 13)))).card <= ({q, v1, v2} : (Finset (Fin 13))).card := clc inter_subset_right
     have h3 : ({q, v1, v2} : (Finset (Fin 13))).card <= 3 := by
       have := cil q ({v1, v2} : (Finset (Fin 13))); have := card_le_two (a := v1) (b := v2); omega
     have hle := clc hsub; omega
   obtain ⟨u1, hu1Y, u2, hu2Y, hu12⟩ := pick_distinct2 hY1 hY2 hYU
   obtain ⟨hu1X, hu1n⟩ := msdp hu1Y; obtain ⟨hu2X, hu2n⟩ := msdp hu2Y
   have hv1e := hX_edge q c1 v1 hq1S (mme hv1)
   have hv2e := hX_edge q c2 v2 hq2S (mme hv2)
   have hu1e := hX_edge p c1 u1 hp1S hu1X; have hu2e := hX_edge p c2 u2 hp2S hu2X
   have hv1_p : v1 ≠ p := (memp hv1).1; have hv2_p : v2 ≠ p := (memp hv2).1
   have hu1_q : u1 ≠ q := fun h => hu1n (h ▸ mis _ _)
   have hu1_v1 : u1 ≠ v1 := fun h => hu1n (h ▸ mim (mss _))
   have hu2_q : u2 ≠ q := fun h => hu2n (h ▸ mis _ _)
   have hu2_v2 : u2 ≠ v2 := fun h => hu2n (h ▸ mim (mss _))
   have hdisj_pq0 : Disjoint ({p, q} : (Finset (Fin 13))) (e.S c0) := dlp fun z hz hzS => by
     rcases mimp hz with rfl | hz'; exact hp0S hzS; rw [msmp hz'] at hzS; exact hq0S hzS
   refine mk_nb3 e R A hc01 hc02 hc12 hReq {{p, q}} {{q, v1}, {p, u1}} {{q, v2}, {p, u2}}
     (ssir hedge)
     (isub hv1e.1 (ssir hu1e.1))
     (isub hv2e.1 (ssir hu2e.1))
     (single_match _)
     (pair_match (disj_pair_of_ne hpq.symm hu1_q.symm hv1_p hu1_v1.symm))
     (pair_match (disj_pair_of_ne hpq.symm hu2_q.symm hv2_p hu2_v2.symm))
     (fun f hf => msmp hf ▸ hdisj_pq0)
     (fun f hf => by rcases mimp hf with rfl | hf'; exact hv1e.2.2; rw [msmp hf']; exact hu1e.2.2)
     (fun f hf => by rcases mimp hf with rfl | hf'; exact hv2e.2.2; rw [msmp hf']; exact hu2e.2.2)
     (disj_sp (pair_ne_of (Or.inl hpq) (Or.inl hv1_p.symm)) (pair_ne_of (Or.inr hu1_q.symm) (Or.inr hpq.symm)))
     (disj_sp (pair_ne_of (Or.inl hpq) (Or.inl hv2_p.symm)) (pair_ne_of (Or.inr hu2_q.symm) (Or.inr hpq.symm)))
     (disj_pp
       (pair_ne_of (Or.inr hv12) (Or.inl hv2e.2.1.symm))
       (pair_ne_of (Or.inl hpq.symm) (Or.inl hu2_q.symm))
       (pair_ne_of (Or.inl hpq) (Or.inr hu1_q))
       (pair_ne_of (Or.inr hu12) (Or.inl hu2e.2.1.symm)))
     (fun v hv => ⟨{p, q}, mss _, hAc0 ▸ hv⟩)
     (fun v hv => by
       rw [hAc1] at hv; rcases mimp hv with hv' | hv'
       · rw [hv']; exact ⟨{p, u1}, mim (mss _), mis _ _⟩
       · rw [msmp hv']; exact ⟨{q, v1}, mis _ _, mis _ _⟩)
     (fun v hv => by
       rw [hAc2] at hv; rcases mimp hv with hv' | hv'
       · rw [hv']; exact ⟨{p, u2}, mim (mss _), mis _ _⟩
       · rw [msmp hv']; exact ⟨{q, v2}, mis _ _, mis _ _⟩)
 ·
   refine base_match_two_vbyv_noedge e R A hpq.symm
     (fun c hc => by
       rw [hReq] at hc; rcases mimp hc with rfl | hc'
       · rw [hAc0, pair_comm]
       · rcases mimp hc' with rfl | hc''
         · rw [hAc1, pair_comm]
         · rw [msmp hc'', hAc2, pair_comm])
     hnotS (by intro h; exact hedge (by rwa [pair_comm])) ?_ ?_
   · intro U hU
     have hU_subR : U ⊆ R := hU.trans (fsub _ _)
     by_cases hU0 : U.card = 0
     · omega
     · by_cases hU1 : U.card = 1
       · obtain ⟨c, rfl⟩ := ce1p hU1
         rw [csing, singleton_biUnion]
         have hcR := hU_subR (mss c)
         have hqS := hnotS c hcR q (mfp (hU (mss c))).2
         change 1 <= (X q c).card; rw [hXc q c hqS]
         rw [hReq] at hcR; rcases mimp hcR with rfl | hc'
         · omega
         · rcases mimp hc' with rfl | hc''
           · omega
           · rw [msmp hc'']; omega
       · obtain ⟨a, ha⟩ := cp_p (by omega : 0 < U.card)
         obtain ⟨b, hb⟩ := cp_p (by rw [ceom ha]; omega : 0 < (U.erase a).card)
         have hab : a ≠ b := (memp hb).1.symm; have hbU := mme hb
         have hsub : X q a ∪ X q b ⊆ U.biUnion (X q) :=
           usub (sbum (X q) ha) (sbum (X q) hbU)
         have hma : e.m a = 2 := by
           have := hU_subR ha; rw [hReq] at this
           rcases mimp this with rfl | h'; exact hm0
           rcases mimp h' with rfl | h''; exact hm1; rw [msmp h'']; exact hm2
         have hmb : e.m b = 2 := by
           have := hU_subR hbU; rw [hReq] at this
           rcases mimp this with rfl | h'; exact hm0
           rcases mimp h' with rfl | h''; exact hm1; rw [msmp h'']; exact hm2
         have h5 : 5 <= (X q a ∪ X q b).card := by
           have h := p3_union_pair e q a b hab; rw [hdq9, hma, hmb] at h
           change 9 - 2 * 2 <= (X q a ∪ X q b).card at h; omega
         have hle3 : U.card <= 3 := (clc hU_subR).trans (by
           rw [hReq]; have := cil c0 ({c1, c2} : Finset (Fin 7)); have := card_le_two (a := c1) (b := c2); omega)
         have := clc hsub; change U.card <= (U.biUnion (X q)).card; omega
   · intro fq _ U hU
     have hU_subR : U ⊆ R := hU.trans (fsub _ _)
     by_cases hU0 : U.card = 0
     · omega
     · by_cases hU1 : U.card = 1
       · obtain ⟨c, rfl⟩ := ce1p hU1
         rw [csing, singleton_biUnion]
         have hcR := hU_subR (mss c)
         have hpS := hnotS c hcR p (mfp (hU (mss c))).2
         have h2 : 2 <= (X p c).card := by
           rw [hXc p c hpS]; rw [hReq] at hcR; rcases mimp hcR with rfl | hc'
           · exact hav_p0
           · rcases mimp hc' with rfl | hc''
             · omega
             · rw [msmp hc'']; omega
         by_cases hqA : q ∈ A c
         · rw [if_pos hqA]; change 1 <= ((X p c) \ {fq c}).card
           rw [sdiff_singleton_eq_erase]; by_cases hm : fq c ∈ X p c; rw [ceom hm]; omega; rw [eenm hm]; omega
         · rw [if_neg hqA, sdiff_empty]; change 1 <= (X p c).card; omega
       · obtain ⟨a, ha⟩ := cp_p (by omega : 0 < U.card)
         obtain ⟨b, hb⟩ := cp_p (by rw [ceom ha]; omega : 0 < (U.erase a).card)
         have hab : a ≠ b := (memp hb).1.symm; have hbU := mme hb
         have hma : e.m a = 2 := by
           have := hU_subR ha; rw [hReq] at this
           rcases mimp this with rfl | h'; exact hm0
           rcases mimp h' with rfl | h''; exact hm1; rw [msmp h'']; exact hm2
         have hmb : e.m b = 2 := by
           have := hU_subR hbU; rw [hReq] at this
           rcases mimp this with rfl | h'; exact hm0
           rcases mimp h' with rfl | h''; exact hm1; rw [msmp h'']; exact hm2
         have h5 : 5 <= (X p a ∪ X p b).card := by
           have h := p3_union_pair e p a b hab; rw [hdp9, hma, hmb] at h
           change 9 - 2 * 2 <= (X p a ∪ X p b).card at h; omega
         have hsub : (X p a ∪ X p b) \ ({fq a, fq b} : (Finset (Fin 13))) ⊆
             U.biUnion fun c => X p c \ (if q ∈ A c then {fq c} else ∅) := fun x hx => by
           obtain ⟨hU', hnot⟩ := msdp hx
           rcases mump hU' with h1 | h2
           · refine mbur ⟨a, ha, msdr ⟨h1, fun hm => ?_⟩⟩
             split_ifs at hm; exact hnot ((msmp hm) ▸ mis _ _); exact nme x hm
           · refine mbur ⟨b, hbU, msdr ⟨h2, fun hm => ?_⟩⟩
             split_ifs at hm; exact hnot ((msmp hm) ▸ mim (mss _)); exact nme x hm
         have hsd := csdi (X p a ∪ X p b) ({fq a, fq b} : (Finset (Fin 13)))
         have hi : ((X p a ∪ X p b) ∩ ({fq a, fq b} : (Finset (Fin 13)))).card <= ({fq a, fq b} : (Finset (Fin 13))).card := clc inter_subset_right
         have h2 := card_le_two (a := fq a) (b := fq b)
         have hle3 : U.card <= 3 := (clc hU_subR).trans (by
           rw [hReq]; have := cil c0 ({c1, c2} : Finset (Fin 7)); have := card_le_two (a := c1) (b := c2); omega)
         have := clc hsub
         change U.card <= (U.biUnion fun c => X p c \ (if q ∈ A c then {fq c} else ∅)).card; omega
lemma base_match_two_21_all (e : P3Env) (R : Finset (Fin 7)) (A : Fin 7 -> (Finset (Fin 13)))
   {p q : Fin 13} (hpq : p ≠ q)
   {c0 c1 c2 : Fin 7} (hc01 : c0 ≠ c1) (hc02 : c0 ≠ c2) (hc12 : c1 ≠ c2) (hReq : R = {c0, c1, c2})
   (hAc0 : A c0 = {p, q}) (hAc1 : A c1 = {p, q}) (hAc2 : A c2 = {p})
   (hnotS : ∀ c ∈ R, ∀ v ∈ A c, v ∉ e.S c)
   (hdp9 : e.d2 p = 9) (hdq9 : e.d2 q = 9)
   (hm0 : e.m c0 = 2) (hm1 : e.m c1 = 2) (hm2 : e.m c2 <= 3)
   (hav_p0 : 2 <= e.avail p c0) (hav_p1 : 3 <= e.avail p c1) (hav_p2 : 1 <= e.avail p c2)
   (hav_q0 : 2 <= e.avail q c0) (hav_q1 : 2 <= e.avail q c1)
   (hif_q : (∀ u ∈ ((e.L.filter fun x => x.card = 2 /\ p ∈ x).biUnion fun x => x.erase p) \ e.S c2, u = q) ->
     3 <= e.avail p c0) :
   ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
     (∀ c, N_base c ⊆ e.L.filter fun x => x.card = 2) /\
     (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
     (∀ c, ∀ x ∈ N_base c, Disjoint x (e.S c)) /\
     (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
     (∀ c, c ∉ R -> N_base c = ∅) /\
     (∀ c ∈ R, ∀ v ∈ A c, ∃ x ∈ N_base c, v ∈ x) := by
 by_cases hedge : ({p, q} : (Finset (Fin 13))) ∈ e.L.filter fun x => x.card = 2
 · exact base_match_two_edge_21 e R A hpq hedge hc01 hc02 hc12 hReq hAc0 hAc1 hAc2 hnotS
     hdp9 hdq9 hm0 hm1 hav_p0 hav_p1 hav_p2 hav_q0 hav_q1 hif_q
 · let N2 : Fin 13 -> (Finset (Fin 13)) := fun v => (e.L.filter fun x => x.card = 2 /\ v ∈ x).biUnion fun x => x.erase v
   let X : Fin 13 -> Fin 7 -> (Finset (Fin 13)) := fun v c => N2 v \ e.S c
   have hXc : ∀ v c, v ∉ e.S c -> (X v c).card = e.avail v c := fun v c hS =>
     card_N2_sdiff_eq_avail e.L e.hlin v (e.S c) hS
   refine base_match_two_vbyv_noedge e R A hpq.symm
     (fun c hc => by
       rw [hReq] at hc; rcases mimp hc with rfl | hc'
       · rw [hAc0, pair_comm]
       · rcases mimp hc' with rfl | hc''
         · rw [hAc1, pair_comm]
         · rw [msmp hc'', hAc2]; exact ssir (mim (mss _)))
     hnotS (by intro h; exact hedge (by rwa [pair_comm])) ?_ ?_
   · intro U hU
     have hU_sub : U ⊆ ({c0, c1} : Finset (Fin 7)) := fun c hc => by
       have hcR := (mfp (hU hc)).1; have hqA := (mfp (hU hc)).2
       rw [hReq] at hcR; rcases mimp hcR with rfl | hc'
       · exact mis _ _
       · rcases mimp hc' with rfl | hc''
         · exact mim (mss _)
         · rw [msmp hc'', hAc2] at hqA; exact absurd (msmp hqA).symm hpq
     have hle2 : U.card <= 2 := (clc hU_sub).trans (card_le_two)
     by_cases hU0 : U.card = 0
     · omega
     · obtain ⟨c, hcU⟩ := cp_p (by omega : 0 < U.card)
       have hcR := (mfp (hU hcU)).1; have hqS := hnotS c hcR q (mfp (hU hcU)).2
       have hsub : X q c ⊆ U.biUnion (X q) := sbum (X q) hcU
       have h2 : 2 <= (X q c).card := by
         rw [hXc q c hqS]
         rcases mimp (hU_sub hcU) with rfl | h'; exact hav_q0
         rw [msmp h']; exact hav_q1
       have := clc hsub; change U.card <= (U.biUnion (X q)).card; omega
   · intro fq _ U hU
     have hU_subR : U ⊆ R := hU.trans (fsub _ _)
     have hle3 : U.card <= 3 := (clc hU_subR).trans (by
       rw [hReq]; have := cil c0 ({c1, c2} : Finset (Fin 7)); have := card_le_two (a := c1) (b := c2); omega)
     by_cases hU0 : U.card = 0
     · omega
     · by_cases hU1 : U.card = 1
       · obtain ⟨c, rfl⟩ := ce1p hU1
         rw [csing, singleton_biUnion]
         have hcR := hU_subR (mss c); have hpS := hnotS c hcR p (mfp (hU (mss c))).2
         rw [hReq] at hcR; rcases mimp hcR with hc' | hc'
         · rw [hc'] at hpS ⊢; rw [if_pos (hAc0 ▸ mim (mss _))]
           change 1 <= ((X p c0) \ {fq c0}).card; rw [sdiff_singleton_eq_erase]
           have h1 := hXc p c0 hpS; by_cases hm : fq c0 ∈ X p c0; rw [ceom hm]; omega; rw [eenm hm]; omega
         · rcases mimp hc' with hc'' | hc''
           · rw [hc''] at hpS ⊢; rw [if_pos (hAc1 ▸ mim (mss _))]
             change 1 <= ((X p c1) \ {fq c1}).card; rw [sdiff_singleton_eq_erase]
             have h1 := hXc p c1 hpS; by_cases hm : fq c1 ∈ X p c1; rw [ceom hm]; omega; rw [eenm hm]; omega
           · rw [msmp hc''] at hpS ⊢
             rw [if_neg (by rw [hAc2]; exact fun h => hpq (msmp h).symm), sdiff_empty]
             change 1 <= (X p c2).card; rw [hXc p c2 hpS]; exact hav_p2
       · by_cases h01 : c0 ∈ U /\ c1 ∈ U
         · have h5 : 5 <= (X p c0 ∪ X p c1).card := by
             have h := p3_union_pair e p c0 c1 hc01; rw [hdp9, hm0, hm1] at h
             change 9 - 2 * 2 <= (X p c0 ∪ X p c1).card at h; omega
           have hsub : (X p c0 ∪ X p c1) \ ({fq c0, fq c1} : (Finset (Fin 13))) ⊆
               U.biUnion fun c => X p c \ (if q ∈ A c then {fq c} else ∅) := fun x hx => by
             obtain ⟨hU', hnot⟩ := msdp hx
             rcases mump hU' with h0 | h1
             · refine mbur ⟨c0, h01.1, msdr ⟨h0, fun hm => ?_⟩⟩
               split_ifs at hm; exact hnot ((msmp hm) ▸ mis _ _); exact nme x hm
             · refine mbur ⟨c1, h01.2, msdr ⟨h1, fun hm => ?_⟩⟩
               split_ifs at hm; exact hnot ((msmp hm) ▸ mim (mss _)); exact nme x hm
           have hsd := csdi (X p c0 ∪ X p c1) ({fq c0, fq c1} : (Finset (Fin 13)))
           have hi : ((X p c0 ∪ X p c1) ∩ ({fq c0, fq c1} : (Finset (Fin 13)))).card <= ({fq c0, fq c1} : (Finset (Fin 13))).card := clc inter_subset_right
           have h2 := card_le_two (a := fq c0) (b := fq c1); have := clc hsub
           change U.card <= (U.biUnion fun c => X p c \ (if q ∈ A c then {fq c} else ∅)).card; omega
         ·
           have hU2 : U.card = 2 := by
             by_contra hne2
             have hU3 : U.card = 3 := by omega
             have hUeq : U = R := eoscl hU_subR (by rw [hReq, hU3]; have := cil c0 ({c1, c2} : Finset (Fin 7)); have := card_le_two (a := c1) (b := c2); omega)
             exact h01 ⟨hUeq ▸ hReq ▸ mis _ _, hUeq ▸ hReq ▸ mim (mis _ _)⟩
           have hc2U : c2 ∈ U := by
             by_contra hnot
             have hsub : U ⊆ {c0, c1} := fun c hc => by
               have := hU_subR hc; rw [hReq] at this
               rcases mimp this with rfl | h'; exact mis _ _
               rcases mimp h' with rfl | h''; exact mim (mss _)
               exact absurd (msmp h'' ▸ hc) hnot
             have hUeq : U = {c0, c1} := eoscl hsub (by rw [cpair hc01, hU2])
             exact h01 ⟨hUeq ▸ mis _ _, hUeq ▸ mim (mss _)⟩
           obtain ⟨ca, hca⟩ := cp_p (by rw [ceom hc2U, hU2]; omega : 0 < (U.erase c2).card)
           have hcaU := mme hca; have hca2 : ca ≠ c2 := (memp hca).1
           have hma : e.m ca = 2 := by
             have := hU_subR hcaU; rw [hReq] at this
             rcases mimp this with rfl | h'; exact hm0
             rcases mimp h' with rfl | h''; exact hm1; exact absurd (msmp h'') hca2
           have h3 : 3 <= (X p ca ∪ X p c2).card := by
             have h := p3_union_pair e p ca c2 hca2; rw [hdp9, hma] at h
             have hmul : 2 * e.m c2 <= 6 := by omega
             change 9 - 2 * e.m c2 <= (X p ca ∪ X p c2).card at h; omega
           have hsub : (X p ca ∪ X p c2).erase (fq ca) ⊆
               U.biUnion fun c => X p c \ (if q ∈ A c then {fq c} else ∅) := fun x hx => by
             obtain ⟨hne, hU'⟩ := memp hx
             rcases mump hU' with ha | h2
             · refine mbur ⟨ca, hcaU, msdr ⟨ha, fun hm => ?_⟩⟩
               split_ifs at hm; exact hne (msmp hm); exact nme x hm
             · refine mbur ⟨c2, hc2U, msdr ⟨h2, fun hm => ?_⟩⟩
               rw [if_neg (by rw [hAc2]; exact fun h => hpq (msmp h).symm)] at hm; exact nme x hm
           have h2' : 2 <= ((X p ca ∪ X p c2).erase (fq ca)).card := by
             by_cases hm : fq ca ∈ X p ca ∪ X p c2; rw [ceom hm]; omega; rw [eenm hm]; omega
           have := clc hsub
           change U.card <= (U.biUnion fun c => X p c \ (if q ∈ A c then {fq c} else ∅)).card; omega
set_option maxHeartbeats 600000 in
private lemma branchA_PR2_struct (e : P3Env) (T : (Finset (Fin 13))) (hTP : T ⊆ e.P) (hsT : e.s ∈ T)
   (hT_spec :
     (T = {e.s} /\ (∀ v ∈ e.P, v ≠ e.s -> 8 <= e.d2 v) /\ (e.P.card = 3 -> ∀ v ∈ e.P, e.d2 v = 9)) \/
     (∃ y2 ∈ e.P, e.s ≠ y2 /\ T = {e.s, y2} /\
       (e.d2 e.s = 7 \/ e.d2 y2 = 7 \/ (univ.filter fun u : Fin 13 => u ∉ e.P /\ e.d4 u = 0).card <= 1) /\
       (∀ u ∈ e.P, u ∉ T -> e.d2 u = 9 -> (∀ v ∈ e.P, e.d2 v ≠ 7) -> ∀ v ∈ e.P, 9 <= e.d2 v)))
   (hLg2 : 2 <= (univ.filter fun c : Fin 7 => e.w c <= 4).card)
   (A : Fin 7 -> (Finset (Fin 13)))
   (hAsub : ∀ c, A c ⊆ e.P)
   (hAav : ∀ c, ∀ v ∈ A c, 1 <= e.avail v c /\ e.w c <= 11)
   (hAdeg : ∀ v ∈ e.P, (univ.filter fun c : Fin 7 => v ∈ A c).card =
     (if v ∈ T then e.d2 v - 6 else e.d2 v - 5))
   (hAcap : ∀ c, (A c).card <= cap1 e c)
   (hAphi : ∀ v ∈ e.P, ∀ j1 j2 : Fin 7, j1 ≠ j2 ->
     v ∈ A j1 -> 1 <= e.avail v j2 -> e.w j2 <= 11 -> v ∉ A j2 -> (A j2).card + 1 <= cap1 e j2 ->
     2 * (A j1).card + 3 * e.avail v j2 <= 2 * ((A j2).card + 1) + 3 * e.avail v j1)
   (R : Finset (Fin 7)) (hstuck : ∀ c ∈ R, ¬ CanLastP3 e A R c)
   {p q : Fin 13} (hpq : p ≠ q) (hPReq : R.biUnion A = {p, q})
   (hdpq : e.d2 q <= e.d2 p)
   (htie : e.d2 q = e.d2 p -> (R.filter fun c => q ∈ A c).card <= (R.filter fun c => p ∈ A c).card) :
   let Cpq := R.filter fun c => A c = {p, q}
   let Cp := R.filter fun c => A c = {p}
   let Cq := R.filter fun c => A c = {q}
   9 <= e.d2 p /\ e.d2 p <= 10 /\ Cq = ∅ /\ Cp.card <= 1 /\ Cpq.card + Cp.card <= 3 /\ 1 <= Cpq.card /\
   (R = Cpq ∪ Cp) /\ (∀ c ∈ Cpq, e.w c <= 8 /\ e.m c = 2) := by
 intro Cpq Cp Cq
 have ⟨hR_basic, hsl0, hT_sl1⟩ := branchA_wle8_sl_char e T hsT hLg2 A hAsub hAav hAdeg hAcap hAphi R hstuck
 dsimp only at hsl0 hT_sl1
 have hcap_lg : ∀ k, e.w k <= 4 -> 3 <= cap1 e k := fun k h => by dsimp only [cap1]; rw [if_pos h]
 have hAphi' : ∀ u ∈ e.P, ∀ j1 j2 : Fin 7, j1 ≠ j2 -> u ∈ A j1 -> 1 <= e.avail u j2 -> u ∉ A j2 ->
     (A j2).card + 1 <= cap1 e j2 ->
     2 * (A j1).card + 3 * e.avail u j2 <= 2 * ((A j2).card + 1) + 3 * e.avail u j1 :=
   fun u huP j1 j2 hne hu1 hav2 hu2 hcap2 => by
     have hw11 : e.w j2 <= 11 := by
       by_contra hgt'; dsimp only [cap1] at hcap2; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hcap2; omega
     exact hAphi u huP j1 j2 hne hu1 hav2 hw11 hu2 hcap2
 have hnotS : ∀ c ∈ R, ∀ u ∈ A c, u ∉ e.S c := fun c _ u hu hS => by
   have h0 : e.avail u c = 0 := by
     rw [P3Env.avail, card_eq_zero, eq_empty_iff_forall_notMem]
     intro x hx; exact dl_p (mfp hx).2 (mfp (mfp hx).1).2.2 hS
   have := (hAav c u hu).1; omega
 have hall_lg_of_le : ∀ c ∈ R, ∀ v ∈ A c, e.avail v c <= (R.filter fun x => v ∈ A x).card ->
     ∀ k : Fin 7, e.w k <= 4 -> v ∉ e.S k -> v ∈ A k := fun c hcR v hv hle => by
   have hter : ((R.erase c).filter fun x => v ∈ A x).card = (R.filter fun x => v ∈ A x).card - 1 := by
     have h1 : (R.erase c).filter (fun x => v ∈ A x) = (R.filter fun x => v ∈ A x).erase c := by
       ext x; simp [mem_filter, mem_erase, and_assoc]
     rw [h1, ceom (mfr ⟨hcR, hv⟩)]
   have hpos : 1 <= (R.filter fun x => v ∈ A x).card := cp_r ⟨c, mfr ⟨hcR, hv⟩⟩
   exact tight_uses_all_light e T hsT A (cap1 e) hcap_lg hAsub (fun c u hu => (hAav c u hu).1)
     hAdeg hAphi' R hstuck hcR hv (by rw [hter]; omega)
 have hpPR : p ∈ R.biUnion A := hPReq ▸ mis _ _
 have hqPR : q ∈ R.biUnion A := hPReq ▸ mim (mss _)
 have hpP : p ∈ e.P := by obtain ⟨c, _, h⟩ := mbup hpPR; exact hAsub c h
 have hqP : q ∈ e.P := by obtain ⟨c, _, h⟩ := mbup hqPR; exact hAsub c h
 have hp_le10 : e.d2 p <= 10 := branchA_no_t12_in_PR e T hTP hsT hT_spec hLg2 A hAsub hAav hAdeg hAcap hAphi R hstuck p hpPR
 have hq_le10 : e.d2 q <= 10 := branchA_no_t12_in_PR e T hTP hsT hT_spec hLg2 A hAsub hAav hAdeg hAcap hAphi R hstuck q hqPR
 have hA_sub : ∀ c ∈ R, A c ⊆ {p, q} := fun c hc x hx => hPReq ▸ mbur ⟨c, hc, hx⟩
 have hR_class : ∀ c ∈ R, c ∈ Cpq \/ c ∈ Cp \/ c ∈ Cq := fun c hc => by
   obtain ⟨v0, hv0⟩ := (hR_basic c hc).2.2.1
   have hle2 := (hR_basic c hc).2.2.2
   have hpos : 1 <= (A c).card := cp_r ⟨v0, hv0⟩
   rcases (by omega : (A c).card = 1 \/ (A c).card = 2) with h1 | h2
   · have hA1 : A c = {v0} := (eoscl (ssir hv0) (by rw [csing, h1])).symm
     rcases mimp (hA_sub c hc hv0) with rfl | hq'
     · exact Or.inr (Or.inl (mfr ⟨hc, hA1⟩))
     · rw [msmp hq'] at hA1; exact Or.inr (Or.inr (mfr ⟨hc, hA1⟩))
   · exact Or.inl (mfr ⟨hc, eoscl (hA_sub c hc) (by rw [cpair hpq, h2])⟩)
 have hdj_pq_p : Disjoint Cpq Cp := dlp fun c h1 h2 => by
   have h := (mfp h1).2.symm.trans (mfp h2).2
   have := congrArg Finset.card h; rw [cpair hpq, csing] at this; omega
 have hdj_pq_q : Disjoint Cpq Cq := dlp fun c h1 h2 => by
   have h := (mfp h1).2.symm.trans (mfp h2).2
   have := congrArg Finset.card h; rw [cpair hpq, csing] at this; omega
 have hdj_p_q : Disjoint Cp Cq := dlp fun c h1 h2 => by
   have h := (mfp h1).2.symm.trans (mfp h2).2
   have : p ∈ ({q} : (Finset (Fin 13))) := h ▸ mss p
   exact hpq (msmp this)
 have hRp_eq : R.filter (fun c => p ∈ A c) = Cpq ∪ Cp := by
   ext c; simp only [Cpq, Cp, mem_union, mem_filter]
   constructor
   · rintro ⟨hcR, hpA⟩; rcases hR_class c hcR with h | h | h
     · exact Or.inl (mfp h)
     · exact Or.inr (mfp h)
     · rw [(mfp h).2] at hpA; exact absurd (msmp hpA) hpq
   · rintro (⟨hcR, h⟩ | ⟨hcR, h⟩)
     · exact ⟨hcR, h ▸ mis _ _⟩
     · exact ⟨hcR, h ▸ mss _⟩
 have hRq_eq : R.filter (fun c => q ∈ A c) = Cpq ∪ Cq := by
   ext c; simp only [Cpq, Cq, mem_union, mem_filter]
   constructor
   · rintro ⟨hcR, hqA⟩; rcases hR_class c hcR with h | h | h
     · exact Or.inl (mfp h)
     · rw [(mfp h).2] at hqA; exact absurd (msmp hqA).symm hpq
     · exact Or.inr (mfp h)
   · rintro (⟨hcR, h⟩ | ⟨hcR, h⟩)
     · exact ⟨hcR, h ▸ mim (mss _)⟩
     · exact ⟨hcR, h ▸ mss _⟩
 have hdeg_p : (R.filter fun c => p ∈ A c).card = Cpq.card + Cp.card := by rw [hRp_eq, cuod hdj_pq_p]
 have hdeg_q : (R.filter fun c => q ∈ A c).card = Cpq.card + Cq.card := by rw [hRq_eq, cuod hdj_pq_q]
 have hR_eq_u : R = Cpq ∪ Cp ∪ Cq := by
   ext c; simp only [mem_union]; constructor
   · intro hc; rcases hR_class c hc with h | h | h; exact Or.inl (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr h
   · rintro ((h | h) | h) <;> exact (mfp h).1
 have hCpq_w8 : ∀ c ∈ Cpq, e.w c <= 8 /\ e.m c = 2 := fun c hc => by
   have hcR := (mfp hc).1; have hAeq := (mfp hc).2
   have h2 : (A c).card = 2 := by rw [hAeq, cpair hpq]
   have hw8 : e.w c <= 8 := by
     by_contra hgt; have hcap := hAcap c; dsimp only [cap1] at hcap
     rw [if_neg (by omega), if_neg (by omega)] at hcap; split_ifs at hcap <;> omega
   have h6 := (hR_basic c hcR).1
   have hm2 : e.m c = 2 := by
     have hmeq := m_equivs (e.ha_le2 c) (e.hw_eq c) (e.hw_ge3 c)
     dsimp only [P3Env.m]; omega
   exact ⟨hw8, hm2⟩
 suffices h : 9 <= e.d2 p /\ Cq = ∅ /\ Cp.card <= 1 /\ Cpq.card + Cp.card <= 3 /\ 1 <= Cpq.card from
   ⟨h.1, hp_le10, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, by rw [hR_eq_u, h.2.1, union_empty], hCpq_w8⟩
 have hCpq_ne : Cpq.Nonempty := by
   by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
   have hCp_ne : Cp.Nonempty := by
     obtain ⟨c, hcR, hpA⟩ := mbup hpPR
     have hmem : c ∈ Cpq ∪ Cp := hRp_eq ▸ mfr ⟨hcR, hpA⟩
     rw [hemp, empty_union] at hmem; exact ⟨c, hmem⟩
   have hCq_ne : Cq.Nonempty := by
     obtain ⟨c, hcR, hqA⟩ := mbup hqPR
     have hmem : c ∈ Cpq ∪ Cq := hRq_eq ▸ mfr ⟨hcR, hqA⟩
     rw [hemp, empty_union] at hmem; exact ⟨c, hmem⟩
   have hCp_stuck : ∀ c ∈ Cp, e.avail p c <= Cp.card - 1 := fun c hc => by
     have hst := stuck_single_char e A R (mfp hc).1 (hstuck c (mfp hc).1) (mfp hc).2
     rw [hdeg_p, hemp, card_empty, zero_add] at hst; exact hst
   have hCq_stuck : ∀ c ∈ Cq, e.avail q c <= Cq.card - 1 := fun c hc => by
     have hst := stuck_single_char e A R (mfp hc).1 (hstuck c (mfp hc).1) (mfp hc).2
     rw [hdeg_q, hemp, card_empty, zero_add] at hst; exact hst
   have hCp2 : 2 <= Cp.card := by
     obtain ⟨c0, hc0⟩ := hCp_ne; have := hCp_stuck c0 hc0
     have := (hAav c0 p ((mfp hc0).2 ▸ mss p)).1; omega
   have hCq2 : 2 <= Cq.card := by
     obtain ⟨c0, hc0⟩ := hCq_ne; have := hCq_stuck c0 hc0
     have := (hAav c0 q ((mfp hc0).2 ▸ mss q)).1; omega
   have hCp_lg : ∀ k : Fin 7, e.w k <= 4 -> p ∉ e.S k -> p ∈ A k := by
     obtain ⟨c0, hc0⟩ := hCp_ne
     exact hall_lg_of_le c0 (mfp hc0).1 p ((mfp hc0).2 ▸ mss p)
       (by have := hCp_stuck c0 hc0; rw [hdeg_p, hemp, card_empty, zero_add]; omega)
   have hCq_lg : ∀ k : Fin 7, e.w k <= 4 -> q ∉ e.S k -> q ∈ A k := by
     obtain ⟨c0, hc0⟩ := hCq_ne
     exact hall_lg_of_le c0 (mfp hc0).1 q ((mfp hc0).2 ▸ mss q)
       (by have := hCq_stuck c0 hc0; rw [hdeg_q, hemp, card_empty, zero_add]; omega)
   by_cases hLg3 : 3 <= (univ.filter fun c : Fin 7 => e.w c <= 4).card
   · exact branchA_no_1v_lg3 e T hsT hLg3 A hAdeg Cp hCp2
       (fun c hc => ⟨(hR_basic c (mfp hc).1).1, (hR_basic c (mfp hc).1).2.1⟩)
       hpP (fun c hc => (mfp hc).2 ▸ mss p)
       (fun c hc => hnotS c (mfp hc).1 p ((mfp hc).2 ▸ mss p)) hCp_lg hCp_stuck
   · have hM3_le1 : (univ.filter fun c : Fin 7 => 3 <= e.m c).card <= 1 := by have := m3_add_one_le_lg e; omega
     by_cases hp8 : ∀ c ∈ Cp, e.w c <= 8
     · exact branchA_no_1v_wle8_core e T hsT hLg2 A hAdeg Cp hCp2
         (fun c hc => ⟨(hR_basic c (mfp hc).1).1, hp8 c hc⟩)
         hpP (fun c hc => (mfp hc).2 ▸ mss p)
         (fun c hc => hnotS c (mfp hc).1 p ((mfp hc).2 ▸ mss p)) hCp_lg hCp_stuck
     · push Not at hp8; obtain ⟨c1, hc1p, hw1_9⟩ := hp8
       have hq8 : ∀ c ∈ Cq, e.w c <= 8 := fun c hc => by
         by_contra hgt
         have hne : c1 ≠ c := fun h => dl_p hdj_p_q hc1p (h ▸ hc)
         have hsub : ({c1, c} : Finset (Fin 7)) ⊆ univ.filter fun x : Fin 7 => 3 <= e.m x :=
           isub (mfr ⟨mem_univ c1, (m_equivs (e.ha_le2 c1) (e.hw_eq c1) (e.hw_ge3 c1)).2.2.2.2.1.mpr (by omega)⟩)
             (ssir (mfr ⟨mem_univ c, (m_equivs (e.ha_le2 c) (e.hw_eq c) (e.hw_ge3 c)).2.2.2.2.1.mpr (by omega)⟩))
         have := clc hsub; rw [cpair hne] at this; omega
       exact branchA_no_1v_wle8_core e T hsT hLg2 A hAdeg Cq hCq2
         (fun c hc => ⟨(hR_basic c (mfp hc).1).1, hq8 c hc⟩)
         hqP (fun c hc => (mfp hc).2 ▸ mss q)
         (fun c hc => hnotS c (mfp hc).1 q ((mfp hc).2 ▸ mss q)) hCq_lg hCq_stuck
 have hdp9 : 9 <= e.d2 p := by
   by_contra hlt
   obtain ⟨c0, hc0⟩ := hCpq_ne
   have hc0R := (mfp hc0).1; have hA0 := (mfp hc0).2
   have hw8 := (hCpq_w8 c0 hc0).1
   have hp_notT : p ∉ T := fun hpT => by
     rcases stuck_pair_char e A R hc0R (hstuck c0 hc0R) hpq hA0 with h | h | ⟨h, _⟩
     · have := (hsl0 c0 hc0R p (hA0 ▸ mis _ _) hw8 h).1; omega
     · have := (hsl0 c0 hc0R q (hA0 ▸ mim (mss _)) hw8 h).1; omega
     · have := (hT_sl1 c0 hc0R p (hA0 ▸ mis _ _) hpT hw8 h).2.2.2.2; rcases this with ⟨h',_⟩ | ⟨h',_⟩ <;> omega
   have hq_notT : q ∉ T := fun hqT => by
     rcases stuck_pair_char e A R hc0R (hstuck c0 hc0R) hpq hA0 with h | h | ⟨_, h⟩
     · have := (hsl0 c0 hc0R p (hA0 ▸ mis _ _) hw8 h).1; omega
     · have := (hsl0 c0 hc0R q (hA0 ▸ mim (mss _)) hw8 h).1; omega
     · have := (hT_sl1 c0 hc0R q (hA0 ▸ mim (mss _)) hqT hw8 h).2.2.2.2; rcases this with ⟨h',_⟩ | ⟨h',_⟩ <;> omega
   have hsp : e.s ≠ p := fun h => hp_notT (h ▸ hsT)
   have hsq : e.s ≠ q := fun h => hq_notT (h ▸ hsT)
   have hP3 : e.P.card = 3 := by
     have hsub : ({e.s, p, q} : (Finset (Fin 13))) ⊆ e.P := isub e.hsP (isub hpP (ssir hqP))
     have h3 : ({e.s, p, q} : (Finset (Fin 13))).card = 3 := by rw [cinm (by simp [hsp, hsq]), cpair hpq]
     have := clc hsub; have hle : e.P.card <= 3 := e.hP3; omega
   rcases hT_spec with ⟨_, _, hall9⟩ | ⟨y2, hy2P, hsy2, hTeq, _, _⟩
   · have := hall9 hP3 p hpP; omega
   · have hPeq : e.P = {e.s, p, q} := (eoscl (isub e.hsP (isub hpP (ssir hqP)))
       (by rw [cinm (by simp [hsp, hsq]), cpair hpq]; exact hP3.le)).symm
     rw [hPeq] at hy2P; rcases mimp hy2P with h | h
     · exact absurd h.symm hsy2
     · rcases mimp h with h' | h'
       · exact hp_notT (hTeq ▸ h' ▸ mim (mss _))
       · exact hq_notT (hTeq ▸ (msmp h') ▸ mim (mss _))
 have hdeg_le3 : ∀ v ∈ ({p, q} : (Finset (Fin 13))), (R.filter fun c => v ∈ A c).card <= 3 := fun v hv => by
   have hvP : v ∈ e.P := by rcases mimp hv with rfl | h; exact hpP; rw [msmp h]; exact hqP
   have hv10 : e.d2 v <= 10 := by rcases mimp hv with rfl | h; exact hp_le10; rw [msmp h]; exact hq_le10
   have hle_need : (R.filter fun c => v ∈ A c).card <= (if v ∈ T then e.d2 v - 6 else e.d2 v - 5) :=
     (clc fun c hc => mfr ⟨mem_univ c, (mfp hc).2⟩).trans (by rw [hAdeg v hvP])
   have hneed4 : (if v ∈ T then e.d2 v - 6 else e.d2 v - 5) <= 4 := by
     by_cases h10 : e.d2 v = 10
     · rw [if_pos (e.hs10 v hvP (by change 10 <= e.d2 v; omega) ▸ hsT)]; omega
     · split_ifs <;> omega
   by_contra hgt3
   have hdeg4 : (R.filter fun c => v ∈ A c).card = 4 := by omega
   have hav_gt4 : ∀ c ∈ R, v ∈ A c -> 5 <= e.avail v c := fun c hcR hvA => by
     by_contra hle4
     have hlg := hall_lg_of_le c hcR v hvA (by omega)
     have hbd := deg_R_bound_of_all_light e T A hAdeg R (fun x hx => (hR_basic x hx).1) hvP hlg
     have ⟨hn3, hn4, _⟩ := n3L_n4L_props e v
     rcases e.htypes v hvP with ⟨_,_,h⟩ | ⟨h4,h3,h2⟩ | ⟨h4,h3,h2⟩ | ⟨h4,h3,h2⟩ | ⟨h4,h3,h2⟩
     · omega
     · rw [if_pos (e.hs10 v hvP (by change 10 <= e.d2 v; omega) ▸ hsT)] at hbd; omega
     · split_ifs at hbd <;> omega
     · split_ifs at hbd <;> omega
     · split_ifs at hbd <;> omega
   have hno1v : ∀ c ∈ R, v ∈ A c -> c ∈ Cpq := fun c hcR hvA => by
     rcases hR_class c hcR with h | h | h
     · exact h
     · have hvp : v = p := by rw [(mfp h).2] at hvA; exact msmp hvA
       subst hvp; have := stuck_single_char e A R hcR (hstuck c hcR) (mfp h).2; have := hav_gt4 c hcR hvA; omega
     · have hvq : v = q := by rw [(mfp h).2] at hvA; exact msmp hvA
       subst hvq; have := stuck_single_char e A R hcR (hstuck c hcR) (mfp h).2; have := hav_gt4 c hcR hvA; omega
   have hCpq4 : 4 <= Cpq.card := by
     have hsub : (R.filter fun c => v ∈ A c) ⊆ Cpq := fun c hc => hno1v c (mfp hc).1 (mfp hc).2
     have := clc hsub; omega
   have hboth4 : (R.filter fun c => p ∈ A c).card = 4 /\ (R.filter fun c => q ∈ A c).card = 4 := by
     have hp4 : 4 <= (R.filter fun c => p ∈ A c).card := by omega
     have hq4 : 4 <= (R.filter fun c => q ∈ A c).card := by omega
     have hp_le4 : (R.filter fun c => p ∈ A c).card <= 4 :=
       (clc fun c hc => mfr ⟨mem_univ c, (mfp hc).2⟩).trans (by
         rw [hAdeg p hpP]; by_cases h10 : e.d2 p = 10
         · rw [if_pos (e.hs10 p hpP (by change 10 <= e.d2 p; omega) ▸ hsT)]; omega
         · split_ifs <;> omega)
     have hq_le4 : (R.filter fun c => q ∈ A c).card <= 4 :=
       (clc fun c hc => mfr ⟨mem_univ c, (mfp hc).2⟩).trans (by
         rw [hAdeg q hqP]; by_cases h10 : e.d2 q = 10
         · rw [if_pos (e.hs10 q hqP (by change 10 <= e.d2 q; omega) ▸ hsT)]; omega
         · split_ifs <;> omega)
     omega
   obtain ⟨c0, hc0⟩ := hCpq_ne
   have hc0R := (mfp hc0).1; have hA0 := (mfp hc0).2
   have h5p : 5 <= e.avail p c0 := by
     by_contra hle4
     have hlg := hall_lg_of_le c0 hc0R p (hA0 ▸ mis _ _) (by omega)
     have hbd := deg_R_bound_of_all_light e T A hAdeg R (fun x hx => (hR_basic x hx).1) hpP hlg
     have ⟨hn3, hn4, _⟩ := n3L_n4L_props e p
     rcases e.htypes p hpP with ⟨_,_,h⟩ | ⟨h4,h3,h2⟩ | ⟨h4,h3,h2⟩ | ⟨h4,h3,h2⟩ | ⟨h4,h3,h2⟩
     · omega
     · rw [if_pos (e.hs10 p hpP (by change 10 <= e.d2 p; omega) ▸ hsT)] at hbd; omega
     · split_ifs at hbd <;> omega
     · split_ifs at hbd <;> omega
     · split_ifs at hbd <;> omega
   have h5q : 5 <= e.avail q c0 := by
     by_contra hle4
     have hlg := hall_lg_of_le c0 hc0R q (hA0 ▸ mim (mss _)) (by omega)
     have hbd := deg_R_bound_of_all_light e T A hAdeg R (fun x hx => (hR_basic x hx).1) hqP hlg
     have ⟨hn3, hn4, _⟩ := n3L_n4L_props e q
     rcases e.htypes q hqP with ⟨_,_,h⟩ | ⟨h4,h3,h2⟩ | ⟨h4,h3,h2⟩ | ⟨h4,h3,h2⟩ | ⟨h4,h3,h2⟩
     · omega
     · rw [if_pos (e.hs10 q hqP (by change 10 <= e.d2 q; omega) ▸ hsT)] at hbd; omega
     · split_ifs at hbd <;> omega
     · split_ifs at hbd <;> omega
     · split_ifs at hbd <;> omega
   rcases stuck_pair_char e A R hc0R (hstuck c0 hc0R) hpq hA0 with h | h | ⟨h, _⟩ <;> omega
 have hdeg_p_le3 : (R.filter fun c => p ∈ A c).card <= 3 := hdeg_le3 p (mis _ _)
 have hdeg_q_le3 : (R.filter fun c => q ∈ A c).card <= 3 := hdeg_le3 q (mim (mss _))
 have hdeg_qp : (R.filter fun c => q ∈ A c).card <= (R.filter fun c => p ∈ A c).card := by
   by_cases heq : e.d2 q = e.d2 p
   · exact htie heq
   · by_contra hgt
     have hq9 : e.d2 q <= 9 := by omega
     have hp_av2 : ∀ c ∈ Cpq, 2 <= e.avail p c := fun c hc => by
       have hw8 := (hCpq_w8 c hc).1; have h6 := (hR_basic c (mfp hc).1).1
       have ⟨h6b, h7b, h8b, _⟩ := av_lb_full e p c (hnotS c (mfp hc).1 p ((mfp hc).2 ▸ mis _ _))
       rcases e.htypes p hpP with ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨h4,_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩
       · omega
       · rcases (by omega : e.w c = 6 \/ e.w c = 7 \/ e.w c = 8) with hw | hw | hw
         · have := h6b hw; omega
         · have := h7b hw; omega
         · have := h8b hw; omega
       · rcases (by omega : e.w c = 6 \/ e.w c = 7 \/ e.w c = 8) with hw | hw | hw
         · have := h6b hw; omega
         · have := h7b hw; omega
         · have := h8b hw; simp only [h4, le_refl, ↓reduceIte] at this; omega
       · omega
       · omega
     have hp_pos : 1 <= (R.filter fun c => p ∈ A c).card := by obtain ⟨c, hc⟩ := hCpq_ne; exact cp_r ⟨c, mfr ⟨(mfp hc).1, (mfp hc).2 ▸ mis _ _⟩⟩
     rcases (by omega : (R.filter fun c => p ∈ A c).card = 1 \/ (R.filter fun c => p ∈ A c).card = 2) with hp1 | hp2
     · obtain ⟨cB, hcB⟩ := hCpq_ne
       have hst := stuck_pair_char e A R (mfp hcB).1 (hstuck cB (mfp hcB).1) hpq (mfp hcB).2
       have h2p := hp_av2 cB hcB
       have hq_sl0 : e.avail q cB <= (R.filter fun c => q ∈ A c).card - 1 := by
         rcases hst with h | h | ⟨h, _⟩ <;> omega
       have ⟨hq9_eq, _, hLg_eq2, hn4q1, hdegq3, hwB8, _⟩ :=
         hsl0 cB (mfp hcB).1 q ((mfp hcB).2 ▸ mim (mss _)) (hCpq_w8 cB hcB).1 hq_sl0
       have hRq_w : ∀ c ∈ R.filter (fun x => q ∈ A x), e.w c = 8 \/ e.w c = 10 \/ e.w c = 11 := fun c hc => by
         have hcR := (mfp hc).1; have hqA := (mfp hc).2
         rcases hR_class c hcR with h | h | h
         · have h2p' := hp_av2 c h
           have hq_sl0' : e.avail q c <= (R.filter fun x => q ∈ A x).card - 1 := by
             rcases stuck_pair_char e A R hcR (hstuck c hcR) hpq (mfp h).2 with h' | h' | ⟨h', _⟩ <;> omega
           exact Or.inl (hsl0 c hcR q hqA (hCpq_w8 c h).1 hq_sl0').2.2.2.2.2.1
         · rw [(mfp h).2] at hqA; exact absurd (msmp hqA).symm hpq
         · have hst' := stuck_single_char e A R hcR (hstuck c hcR) (mfp h).2
           have h6 := (hR_basic c hcR).1; have h11 := (hR_basic c hcR).2.1
           have ⟨h6b, h7b, h8b, h9b⟩ := av_lb_full e q c (hnotS c hcR q hqA)
           by_cases hw8 : e.w c <= 8
           · rcases (by omega : e.w c = 6 \/ e.w c = 7 \/ e.w c = 8) with hw | hw | hw
             · have := h6b hw; omega
             · have := h7b hw; omega
             · exact Or.inl hw
           · have := h9b (by omega); omega
       exact no_three_8_10_11_with_w4 e hLg_eq2 (by rw [hn4q1]) (R.filter fun x => q ∈ A x) hdegq3 hRq_w
     ·
       have hdegq3 : (R.filter fun c => q ∈ A c).card = 3 := by omega
       have hCq_ne : Cq.Nonempty := cp_p (by omega : 0 < Cq.card)
       obtain ⟨c2, hc2⟩ := hCq_ne
       have hq_lg := hall_lg_of_le c2 (mfp hc2).1 q ((mfp hc2).2 ▸ mss q)
         (by have := stuck_single_char e A R (mfp hc2).1 (hstuck c2 (mfp hc2).1) (mfp hc2).2; omega)
       have hbdq := deg_R_bound_of_all_light e T A hAdeg R (fun x hx => (hR_basic x hx).1) hqP hq_lg
       have ⟨hn3q, hn4q, _⟩ := n3L_n4L_props e q
       rcases e.htypes q hqP with ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨h4q,h3q,h2q⟩ | ⟨h4q,h3q,h2q⟩ | ⟨_,_,h⟩
       · omega
       · omega
       ·
         have hp10 : e.d2 p = 10 := by omega
         have hpT : p ∈ T := e.hs10 p hpP (by change 10 <= e.d2 p; omega) ▸ hsT
         have hLg_eq2 : (univ.filter fun c : Fin 7 => e.w c <= 4).card = 2 /\
             (univ.filter fun cL : Fin 7 => q ∈ e.S cL /\ e.w cL = 4).card = 1 := by
           split_ifs at hbdq <;> exact ⟨by omega, by omega⟩
         have hRq_w : ∀ c ∈ R.filter (fun x => q ∈ A x), e.w c = 8 \/ e.w c = 10 \/ e.w c = 11 := fun c hc => by
           have hcR := (mfp hc).1; have hqA := (mfp hc).2
           rcases hR_class c hcR with h | h | h
           · rcases stuck_pair_char e A R hcR (hstuck c hcR) hpq (mfp h).2 with h' | h' | ⟨h', _⟩
             · exact Or.inl (hsl0 c hcR p ((mfp h).2 ▸ mis _ _) (hCpq_w8 c h).1 h').2.2.2.2.2.1
             · exact Or.inl (hsl0 c hcR q hqA (hCpq_w8 c h).1 h').2.2.2.2.2.1
             · exact Or.inl (hT_sl1 c hcR p ((mfp h).2 ▸ mis _ _) hpT (hCpq_w8 c h).1 h').2.1
           · rw [(mfp h).2] at hqA; exact absurd (msmp hqA).symm hpq
           · have hst' := stuck_single_char e A R hcR (hstuck c hcR) (mfp h).2
             have h6 := (hR_basic c hcR).1; have h11 := (hR_basic c hcR).2.1
             have ⟨h6b, h7b, h8b, h9b⟩ := av_lb_full e q c (hnotS c hcR q hqA)
             by_cases hw8 : e.w c <= 8
             · rcases (by omega : e.w c = 6 \/ e.w c = 7 \/ e.w c = 8) with hw | hw | hw
               · have := h6b hw; omega
               · have := h7b hw; omega
               · exact Or.inl hw
             · have := h9b (by omega); omega
         exact no_three_8_10_11_with_w4 e hLg_eq2.1 (by rw [hLg_eq2.2]) (R.filter fun x => q ∈ A x) hdegq3 hRq_w
       ·
         have hq_notT : q ∉ T := fun hqT => by rw [if_pos hqT] at hbdq; omega
         have hn3q2 : (univ.filter fun cL : Fin 7 => q ∈ e.S cL /\ e.w cL = 3).card = 2 := by
           rw [if_neg hq_notT] at hbdq; omega
         obtain ⟨cB, hcB⟩ := hCpq_ne
         have hcBR := (mfp hcB).1; have hAB := (mfp hcB).2; have hwB8 := (hCpq_w8 cB hcB).1
         have h6B := (hR_basic cB hcBR).1
         have ⟨h6b, h7b, h8b, _⟩ := av_lb_full e q cB (hnotS cB hcBR q (hAB ▸ mim (mss _)))
         have hq_av3 : 3 <= e.avail q cB /\ (e.w cB = 8 -> 4 <= e.avail q cB) := by
           rcases (by omega : e.w cB = 6 \/ e.w cB = 7 \/ e.w cB = 8) with hw | hw | hw
           · have := h6b hw; exact ⟨by omega, fun h => by omega⟩
           · have := h7b hw; exact ⟨by omega, fun h => by omega⟩
           · have := h8b hw; exact ⟨by omega, fun _ => by omega⟩
         have hp_sl1_w7 : e.avail p cB <= 2 /\ e.w cB <= 7 := by
           rcases stuck_pair_char e A R hcBR (hstuck cB hcBR) hpq hAB with h | h | ⟨h1, h2⟩
           · have := (hsl0 cB hcBR p (hAB ▸ mis _ _) hwB8 h).2.2.2.2.1; omega
           · omega
           · exact ⟨by omega, by by_contra hgt'; have := hq_av3.2 (by omega); omega⟩
         have hp_notT : p ∉ T := fun hpT => by
           have := (hT_sl1 cB hcBR p (hAB ▸ mis _ _) hpT hwB8 (by omega)).2.1; omega
         have hsp : e.s ≠ p := fun h => hp_notT (h ▸ hsT)
         have hsq : e.s ≠ q := fun h => hq_notT (h ▸ hsT)
         have hP3 : e.P.card = 3 := by
           have hsub : ({e.s, p, q} : (Finset (Fin 13))) ⊆ e.P := isub e.hsP (isub hpP (ssir hqP))
           have h3 : ({e.s, p, q} : (Finset (Fin 13))).card = 3 := by rw [cinm (by simp [hsp, hsq]), cpair hpq]
           have := clc hsub; have hle : e.P.card <= 3 := e.hP3; omega
         rcases hT_spec with ⟨_, _, hall9⟩ | ⟨y2, hy2P, hsy2, hTeq, _, _⟩
         · have := hall9 hP3 q hqP; omega
         · have hPeq : e.P = {e.s, p, q} := (eoscl (isub e.hsP (isub hpP (ssir hqP)))
             (by rw [cinm (by simp [hsp, hsq]), cpair hpq]; exact hP3.le)).symm
           rw [hPeq] at hy2P; rcases mimp hy2P with h | h
           · exact absurd h.symm hsy2
           · rcases mimp h with h' | h'
             · exact hp_notT (hTeq ▸ h' ▸ mim (mss _))
             · exact hq_notT (hTeq ▸ (msmp h') ▸ mim (mss _))
       · split_ifs at hbdq <;> omega
 have hCq_empty : Cq = ∅ := by
   by_contra hne; obtain ⟨c2, hc2⟩ := nonempty_iff_ne_empty.mpr hne
   have hCq_pos : 1 <= Cq.card := cp_r ⟨c2, hc2⟩
   have hCp_pos : 1 <= Cp.card := by omega
   obtain ⟨c1, hc1⟩ := cp_p hCp_pos
   have h12 : c1 ≠ c2 := fun h => dl_p hdj_p_q hc1 (h ▸ hc2)
   by_cases hdp2 : (R.filter fun c => p ∈ A c).card = 2
   · have hdq2 : (R.filter fun c => q ∈ A c).card = 2 := by
       have : 1 <= Cpq.card := cp_r hCpq_ne; omega
     have hw1_9 : 9 <= e.w c1 := by
       by_contra hlt
       have hst := stuck_single_char e A R (mfp hc1).1 (hstuck c1 (mfp hc1).1) (mfp hc1).2
       have := (hsl0 c1 (mfp hc1).1 p ((mfp hc1).2 ▸ mss p) (by omega) hst).2.2.2.2.1; omega
     have hw2_9 : 9 <= e.w c2 := by
       by_contra hlt
       have hst := stuck_single_char e A R (mfp hc2).1 (hstuck c2 (mfp hc2).1) (mfp hc2).2
       have := (hsl0 c2 (mfp hc2).1 q ((mfp hc2).2 ▸ mss q) (by omega) hst).2.2.2.2.1; omega
     have hM3_2 : 2 <= (univ.filter fun c : Fin 7 => 3 <= e.m c).card := by
       have hsub : ({c1, c2} : Finset (Fin 7)) ⊆ univ.filter fun c : Fin 7 => 3 <= e.m c :=
         isub (mfr ⟨mem_univ c1, (m_equivs (e.ha_le2 c1) (e.hw_eq c1) (e.hw_ge3 c1)).2.2.2.2.1.mpr hw1_9⟩)
           (ssir (mfr ⟨mem_univ c2, (m_equivs (e.ha_le2 c2) (e.hw_eq c2) (e.hw_ge3 c2)).2.2.2.2.1.mpr hw2_9⟩))
       have := clc hsub; rw [cpair h12] at this; exact this
     have hLg3 : 3 <= (univ.filter fun c : Fin 7 => e.w c <= 4).card := by have := m3_add_one_le_lg e; omega
     obtain ⟨cB, hcB⟩ := hCpq_ne
     have hcBR := (mfp hcB).1; have hAB := (mfp hcB).2; have hwB8 := (hCpq_w8 cB hcB).1
     have hp_notT : p ∉ T := fun hpT => by
       rcases stuck_pair_char e A R hcBR (hstuck cB hcBR) hpq hAB with h | h | ⟨h, _⟩
       · have := (hsl0 cB hcBR p (hAB ▸ mis _ _) hwB8 h).2.2.1; omega
       · have := (hsl0 cB hcBR q (hAB ▸ mim (mss _)) hwB8 h).2.2.1; omega
       · have := (hT_sl1 cB hcBR p (hAB ▸ mis _ _) hpT hwB8 h).1; omega
     have hq_notT : q ∉ T := fun hqT => by
       rcases stuck_pair_char e A R hcBR (hstuck cB hcBR) hpq hAB with h | h | ⟨_, h⟩
       · have := (hsl0 cB hcBR p (hAB ▸ mis _ _) hwB8 h).2.2.1; omega
       · have := (hsl0 cB hcBR q (hAB ▸ mim (mss _)) hwB8 h).2.2.1; omega
       · have := (hT_sl1 cB hcBR q (hAB ▸ mim (mss _)) hqT hwB8 h).1; omega
     have hsp : e.s ≠ p := fun h => hp_notT (h ▸ hsT)
     have hsq : e.s ≠ q := fun h => hq_notT (h ▸ hsT)
     have hP3 : e.P.card = 3 := by
       have hsub : ({e.s, p, q} : (Finset (Fin 13))) ⊆ e.P := isub e.hsP (isub hpP (ssir hqP))
       have h3 : ({e.s, p, q} : (Finset (Fin 13))).card = 3 := by rw [cinm (by simp [hsp, hsq]), cpair hpq]
       have := clc hsub; have hle : e.P.card <= 3 := e.hP3; omega
     have hpq9 : e.d2 p = 9 /\ e.d2 q = 9 := by
       rcases hT_spec with ⟨_, _, hall9⟩ | ⟨y2, hy2P, hsy2, hTeq, _, _⟩
       · exact ⟨hall9 hP3 p hpP, hall9 hP3 q hqP⟩
       · exfalso
         have hPeq : e.P = {e.s, p, q} := (eoscl (isub e.hsP (isub hpP (ssir hqP)))
           (by rw [cinm (by simp [hsp, hsq]), cpair hpq]; exact hP3.le)).symm
         rw [hPeq] at hy2P; rcases mimp hy2P with h | h
         · exact absurd h.symm hsy2
         · rcases mimp h with h' | h'
           · exact hp_notT (hTeq ▸ h' ▸ mim (mss _))
           · exact hq_notT (hTeq ▸ (msmp h') ▸ mim (mss _))
     have hp_lg := hall_lg_of_le c1 (mfp hc1).1 p ((mfp hc1).2 ▸ mss p)
       (by have := stuck_single_char e A R (mfp hc1).1 (hstuck c1 (mfp hc1).1) (mfp hc1).2; omega)
     have hq_lg := hall_lg_of_le c2 (mfp hc2).1 q ((mfp hc2).2 ▸ mss q)
       (by have := stuck_single_char e A R (mfp hc2).1 (hstuck c2 (mfp hc2).1) (mfp hc2).2; omega)
     have hbdp := deg_R_bound_of_all_light e T A hAdeg R (fun x hx => (hR_basic x hx).1) hpP hp_lg
     have hbdq := deg_R_bound_of_all_light e T A hAdeg R (fun x hx => (hR_basic x hx).1) hqP hq_lg
     dsimp only at hbdp hbdq
     rw [if_neg hp_notT] at hbdp; rw [if_neg hq_notT] at hbdq
     have ⟨hn3p, hn4p, _⟩ := n3L_n4L_props e p; have ⟨hn3q, hn4q, _⟩ := n3L_n4L_props e q
     have hn4p1 : (univ.filter fun cL : Fin 7 => p ∈ e.S cL /\ e.w cL = 4).card = 1 := by
       rcases e.htypes p hpP with ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨h4,h3,_⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ <;> omega
     have hn4q1 : (univ.filter fun cL : Fin 7 => q ∈ e.S cL /\ e.w cL = 4).card = 1 := by
       rcases e.htypes q hqP with ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨h4,h3,_⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ <;> omega
     have hw1_11 : e.w c1 = 11 := by
       have hst := stuck_single_char e A R (mfp hc1).1 (hstuck c1 (mfp hc1).1) (mfp hc1).2
       have hlb := (av_lb_full e p c1 (hnotS c1 (mfp hc1).1 p ((mfp hc1).2 ▸ mss p))).2.2.2 hw1_9
       have := (hR_basic c1 (mfp hc1).1).2.1; omega
     have hw2_11 : e.w c2 = 11 := by
       have hst := stuck_single_char e A R (mfp hc2).1 (hstuck c2 (mfp hc2).1) (mfp hc2).2
       have hlb := (av_lb_full e q c2 (hnotS c2 (mfp hc2).1 q ((mfp hc2).2 ▸ mss q))).2.2.2 hw2_9
       have := (hR_basic c2 (mfp hc2).1).2.1; omega
     obtain ⟨cL, hcL⟩ := cp_p (by rw [hn4p1]; omega : 0 < (univ.filter fun cL : Fin 7 => p ∈ e.S cL /\ e.w cL = 4).card)
     have ha_sum5 : ∑ x ∈ ({c1, c2, cL} : Finset (Fin 7)), e.a x = 5 := by
       have h1L : c1 ≠ cL := fun h => by subst h; have := (mfp hcL).2.2; omega
       have h2L : c2 ≠ cL := fun h => by subst h; have := (mfp hcL).2.2; omega
       rw [sum_insert (by simp [h12, h1L]), sum_pair h2L]
       have := e.hw_eq c1; have := e.ha_le2 c1; have := e.hw_eq c2; have := e.ha_le2 c2
       have := e.hw_eq cL; have := e.ha_le2 cL; have := (mfp hcL).2.2; omega
     have hcB_not : cB ∉ ({c1, c2, cL} : Finset (Fin 7)) := by
       simp only [mem_insert, mem_singleton, not_or]
       exact ⟨fun h => by subst h; omega, fun h => by subst h; omega, fun h => by subst h; have := (hR_basic cB hcBR).1; have := (mfp hcL).2.2; omega⟩
     have hwB6 : e.w cB = 6 := by
       rcases w_eq_6_or_9_of_a_full e ha_sum5 hcB_not (hR_basic cB hcBR).1 (hR_basic cB hcBR).2.1 with h | h; exact h; omega
     have havp4 : 4 <= e.avail p cB := by
       have := (av_lb_full e p cB (hnotS cB hcBR p (hAB ▸ mis _ _))).1 hwB6; omega
     rcases stuck_pair_char e A R hcBR (hstuck cB hcBR) hpq hAB with h | h | ⟨h, _⟩
     · omega
     · have := (hsl0 cB hcBR q (hAB ▸ mim (mss _)) hwB8 h).2.2.1; omega
     · omega
   ·
     have hdp3 : (R.filter fun c => p ∈ A c).card = 3 := by
       have : 1 <= Cpq.card := cp_r hCpq_ne; omega
     have hp_lg := hall_lg_of_le c1 (mfp hc1).1 p ((mfp hc1).2 ▸ mss p)
       (by have := stuck_single_char e A R (mfp hc1).1 (hstuck c1 (mfp hc1).1) (mfp hc1).2; omega)
     have hbdp := deg_R_bound_of_all_light e T A hAdeg R (fun x hx => (hR_basic x hx).1) hpP hp_lg
     have ⟨hn3p, hn4p, _⟩ := n3L_n4L_props e p
     have hLg_eq2 : (univ.filter fun c : Fin 7 => e.w c <= 4).card = 2 := by
       rcases e.htypes p hpP with ⟨_,_,h⟩ | ⟨h4,h3,h2⟩ | ⟨h4,h3,h2⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩
       · omega
       · rw [if_pos (e.hs10 p hpP (by change 10 <= e.d2 p; omega) ▸ hsT)] at hbdp; omega
       · split_ifs at hbdp <;> omega
       · omega
       · omega
     have hM3_le1 : (univ.filter fun c : Fin 7 => 3 <= e.m c).card <= 1 := by have := m3_add_one_le_lg e; omega
     have hCp_Cq_ge2 : 2 <= (Cp ∪ Cq).card := by rw [cuod hdj_p_q]; omega
     have hex_le8 : ((Cp ∪ Cq) \ (univ.filter fun c : Fin 7 => 3 <= e.m c)).Nonempty := by
       refine cp_p ?_
       have h1 := csdi (Cp ∪ Cq) (univ.filter fun c : Fin 7 => 3 <= e.m c)
       have h2 : ((Cp ∪ Cq) ∩ (univ.filter fun c : Fin 7 => 3 <= e.m c)).card <= (univ.filter fun c : Fin 7 => 3 <= e.m c).card := clc inter_subset_right
       omega
     have hCpCq_w : ∀ c ∈ Cp ∪ Cq, e.w c <= 8 -> e.w c = 8 := fun c hc hw8 => by
       rcases mump hc with hcp | hcq
       · have hst := stuck_single_char e A R (mfp hcp).1 (hstuck c (mfp hcp).1) (mfp hcp).2
         exact (hsl0 c (mfp hcp).1 p ((mfp hcp).2 ▸ mss p) hw8 hst).2.2.2.2.2.1
       · have hst := stuck_single_char e A R (mfp hcq).1 (hstuck c (mfp hcq).1) (mfp hcq).2
         exact (hsl0 c (mfp hcq).1 q ((mfp hcq).2 ▸ mss q) hw8 hst).2.2.2.2.2.1
     have hCpCq_le3 : (Cp ∪ Cq).card <= 3 := by
       have hsub : Cp ∪ Cq ⊆ (univ.filter fun c : Fin 7 => e.w c = 8) ∪ (univ.filter fun c : Fin 7 => 3 <= e.m c) := fun c hc => by
         by_cases hw8 : e.w c <= 8
         · exact mul_ _ (mfr ⟨mem_univ c, hCpCq_w c hc hw8⟩)
         · exact mur_ _ (mfr ⟨mem_univ c, (m_equivs (e.ha_le2 c) (e.hw_eq c) (e.hw_ge3 c)).2.2.2.2.1.mpr (by omega)⟩)
       have := clc hsub; have := cul (univ.filter fun c : Fin 7 => e.w c = 8) (univ.filter fun c : Fin 7 => 3 <= e.m c)
       have := w8_card_le2 e; omega
     rw [cuod hdj_p_q] at hCpCq_le3
     have hCpq_pos : 1 <= Cpq.card := cp_r hCpq_ne
     rcases (by omega : (Cp.card = 2 /\ Cq.card = 1 /\ Cpq.card = 1) \/ (Cp.card = 1 /\ Cq.card = 1 /\ Cpq.card = 2)) with ⟨hCp2, hCq1, hCpq1⟩ | ⟨hCp1, hCq1, hCpq2⟩
     ·
       have hw2_9 : 9 <= e.w c2 := by
         by_contra hlt
         have hst := stuck_single_char e A R (mfp hc2).1 (hstuck c2 (mfp hc2).1) (mfp hc2).2
         have := (hsl0 c2 (mfp hc2).1 q ((mfp hc2).2 ▸ mss q) (by omega) hst).2.2.2.2.1; omega
       obtain ⟨ca, cb, hab, hCpeq⟩ := ce2p hCp2
       have hca : ca ∈ Cp := hCpeq ▸ mis _ _; have hcb : cb ∈ Cp := hCpeq ▸ mim (mss _)
       have hwa8 : e.w ca = 8 := by
         have hlt : e.w ca <= 8 := by
           by_contra hgt; have hne : ca ≠ c2 := fun h => dl_p hdj_p_q hca (h ▸ hc2)
           have hsub : ({ca, c2} : Finset (Fin 7)) ⊆ univ.filter fun c : Fin 7 => 3 <= e.m c :=
             isub (mfr ⟨mem_univ ca, (m_equivs (e.ha_le2 ca) (e.hw_eq ca) (e.hw_ge3 ca)).2.2.2.2.1.mpr (by omega)⟩)
               (ssir (mfr ⟨mem_univ c2, (m_equivs (e.ha_le2 c2) (e.hw_eq c2) (e.hw_ge3 c2)).2.2.2.2.1.mpr hw2_9⟩))
           have := clc hsub; rw [cpair hne] at this; omega
         exact hCpCq_w ca (mul_ _ hca) hlt
       have hwb8 : e.w cb = 8 := by
         have hlt : e.w cb <= 8 := by
           by_contra hgt; have hne : cb ≠ c2 := fun h => dl_p hdj_p_q hcb (h ▸ hc2)
           have hsub : ({cb, c2} : Finset (Fin 7)) ⊆ univ.filter fun c : Fin 7 => 3 <= e.m c :=
             isub (mfr ⟨mem_univ cb, (m_equivs (e.ha_le2 cb) (e.hw_eq cb) (e.hw_ge3 cb)).2.2.2.2.1.mpr (by omega)⟩)
               (ssir (mfr ⟨mem_univ c2, (m_equivs (e.ha_le2 c2) (e.hw_eq c2) (e.hw_ge3 c2)).2.2.2.2.1.mpr hw2_9⟩))
           have := clc hsub; rw [cpair hne] at this; omega
         exact hCpCq_w cb (mul_ _ hcb) hlt
       have hst_a := stuck_single_char e A R (mfp hca).1 (hstuck ca (mfp hca).1) (mfp hca).2
       have ⟨hp9, _, _, hn4p1, _, _, _⟩ := hsl0 ca (mfp hca).1 p ((mfp hca).2 ▸ mss p) (by omega) hst_a
       obtain ⟨cL, hcL⟩ := cp_p (by rw [hn4p1]; omega : 0 < (univ.filter fun cL : Fin 7 => p ∈ e.S cL /\ e.w cL = 4).card)
       have ha_sum5 : ∑ x ∈ ({ca, cb, cL} : Finset (Fin 7)), e.a x = 5 := by
         have haL : ca ≠ cL := fun h => by subst h; have := (mfp hcL).2.2; omega
         have hbL : cb ≠ cL := fun h => by subst h; have := (mfp hcL).2.2; omega
         rw [sum_insert (by simp [hab, haL]), sum_pair hbL]
         have := e.hw_eq ca; have := e.ha_le2 ca; have := e.hw_eq cb; have := e.ha_le2 cb
         have := e.hw_eq cL; have := e.ha_le2 cL; have := (mfp hcL).2.2; omega
       obtain ⟨cB, hcB⟩ := hCpq_ne
       have hcBR := (mfp hcB).1; have hAB := (mfp hcB).2; have hwB8 := (hCpq_w8 cB hcB).1
       have hcB_not : cB ∉ ({ca, cb, cL} : Finset (Fin 7)) := by
         simp only [mem_insert, mem_singleton, not_or]
         exact ⟨fun h => dl_p hdj_pq_p hcB (h ▸ hca), fun h => dl_p hdj_pq_p hcB (h ▸ hcb),
           fun h => by subst h; have := (hR_basic cB hcBR).1; have := (mfp hcL).2.2; omega⟩
       have hwB6 : e.w cB = 6 := by
         rcases w_eq_6_or_9_of_a_full e ha_sum5 hcB_not (hR_basic cB hcBR).1 (hR_basic cB hcBR).2.1 with h | h; exact h; omega
       have havp4 : 4 <= e.avail p cB := by
         have := (av_lb_full e p cB (hnotS cB hcBR p (hAB ▸ mis _ _))).1 hwB6; omega
       rcases stuck_pair_char e A R hcBR (hstuck cB hcBR) hpq hAB with h | h | ⟨h, _⟩
       · omega
       · have := (hsl0 cB hcBR q (hAB ▸ mim (mss _)) hwB8 h).2.2.2.2.2.1; omega
       · omega
     ·
       have h12_sum : 4 <= e.a c1 + e.a c2 + 1 /\ (∃ cL : Fin 7, e.w cL = 4 /\ e.a cL = 1) /\
           ((e.d2 p = 9 /\ (univ.filter fun cL : Fin 7 => p ∈ e.S cL /\ e.w cL = 4).card = 1) \/
            (e.d2 q = 9 /\ (univ.filter fun cL : Fin 7 => q ∈ e.S cL /\ e.w cL = 4).card = 1)) := by
         have hdq3 : (R.filter fun c => q ∈ A c).card = 3 := by omega
         have ha_of_1v : ∀ (v : Fin 13) (c : Fin 7) (hcR : c ∈ R), v ∈ e.P -> e.d2 v <= 10 ->
             A c = {v} -> (R.filter fun x => v ∈ A x).card = 3 ->
             1 <= e.a c /\ (e.w c <= 8 -> e.w c = 8 /\ e.d2 v = 9 /\ (univ.filter fun cL : Fin 7 => v ∈ e.S cL /\ e.w cL = 4).card = 1) :=
           fun v c hcR hvP hv10 hAc hdv3 => by
             have hst := stuck_single_char e A R hcR (hstuck c hcR) hAc
             by_cases hw8 : e.w c <= 8
             · have h := hsl0 c hcR v (hAc ▸ mss v) hw8 hst
               have ha2 : e.a c = 2 := by have := e.hw_eq c; have := e.ha_le2 c; omega
               exact ⟨by omega, fun _ => ⟨h.2.2.2.2.2.1, h.1, h.2.2.2.1⟩⟩
             · have hlg := hall_lg_of_le c hcR v (hAc ▸ mss v) (by omega)
               have hbd := deg_R_bound_of_all_light e T A hAdeg R (fun x hx => (hR_basic x hx).1) hvP hlg
               have ⟨hn3, hn4, _⟩ := n3L_n4L_props e v
               have hlb9 := (av_lb_full e v c (hnotS c hcR v (hAc ▸ mss v))).2.2.2 (by omega)
               have hw10 : 10 <= e.w c := by
                 rcases e.htypes v hvP with ⟨_,_,h⟩ | ⟨h4,h3,h2⟩ | ⟨h4,h3,h2⟩ | ⟨h4,h3,h2⟩ | ⟨_,_,h⟩
                 · omega
                 · rw [if_pos (e.hs10 v hvP (by change 10 <= e.d2 v; omega) ▸ hsT)] at hbd; omega
                 · split_ifs at hbd <;> omega
                 · split_ifs at hbd <;> omega
                 · split_ifs at hbd <;> omega
               have ha1 : 1 <= e.a c := by have := e.hw_eq c; have := e.ha_le2 c; have := (hR_basic c hcR).2.1; omega
               exact ⟨ha1, fun h => by omega⟩
         have h1 := ha_of_1v p c1 (mfp hc1).1 hpP hp_le10 (mfp hc1).2 hdp3
         have h2 := ha_of_1v q c2 (mfp hc2).1 hqP hq_le10 (mfp hc2).2 hdq3
         have hnot_both9 : e.w c1 <= 8 \/ e.w c2 <= 8 := by
           by_contra h; push Not at h
           have hsub : ({c1, c2} : Finset (Fin 7)) ⊆ univ.filter fun c : Fin 7 => 3 <= e.m c :=
             isub (mfr ⟨mem_univ c1, (m_equivs (e.ha_le2 c1) (e.hw_eq c1) (e.hw_ge3 c1)).2.2.2.2.1.mpr (by omega)⟩)
               (ssir (mfr ⟨mem_univ c2, (m_equivs (e.ha_le2 c2) (e.hw_eq c2) (e.hw_ge3 c2)).2.2.2.2.1.mpr (by omega)⟩))
           have := clc hsub; rw [cpair h12] at this; omega
         rcases hnot_both9 with hw1 | hw2
         · have ⟨hw1_8, hp9, hn4p1⟩ := h1.2 hw1
           obtain ⟨cL, hcL⟩ := cp_p (by rw [hn4p1]; omega : 0 < (univ.filter fun cL : Fin 7 => p ∈ e.S cL /\ e.w cL = 4).card)
           have ha1 : e.a c1 = 2 := by have := e.hw_eq c1; have := e.ha_le2 c1; omega
           have haL : e.a cL = 1 := by have := e.hw_eq cL; have := e.ha_le2 cL; have := (mfp hcL).2.2; omega
           exact ⟨by omega, ⟨cL, (mfp hcL).2.2, haL⟩, Or.inl ⟨hp9, hn4p1⟩⟩
         · have ⟨hw2_8, hq9, hn4q1⟩ := h2.2 hw2
           obtain ⟨cL, hcL⟩ := cp_p (by rw [hn4q1]; omega : 0 < (univ.filter fun cL : Fin 7 => q ∈ e.S cL /\ e.w cL = 4).card)
           have ha2 : e.a c2 = 2 := by have := e.hw_eq c2; have := e.ha_le2 c2; omega
           have haL : e.a cL = 1 := by have := e.hw_eq cL; have := e.ha_le2 cL; have := (mfp hcL).2.2; omega
           exact ⟨by omega, ⟨cL, (mfp hcL).2.2, haL⟩, Or.inr ⟨hq9, hn4q1⟩⟩
       obtain ⟨ha_ge4, ⟨cL, hwL4, haL1⟩, h9_either⟩ := h12_sum
       obtain ⟨cA, cB, hAB_ne, hCpqeq⟩ := ce2p hCpq2
       have hcA : cA ∈ Cpq := hCpqeq ▸ mis _ _; have hcB : cB ∈ Cpq := hCpqeq ▸ mim (mss _)
       have hex6 : ∃ c6 ∈ Cpq, e.w c6 = 6 := by
         have h1L : c1 ≠ cL := fun h => by subst h; have := (hR_basic c1 (mfp hc1).1).1; omega
         have h2L : c2 ≠ cL := fun h => by subst h; have := (hR_basic c2 (mfp hc2).1).1; omega
         have hAL : cA ≠ cL := fun h => by subst h; have := (hR_basic cA (mfp hcA).1).1; omega
         have hBL : cB ≠ cL := fun h => by subst h; have := (hR_basic cB (mfp hcB).1).1; omega
         have h1A : c1 ≠ cA := fun h => dl_p hdj_pq_p hcA (h ▸ hc1)
         have h1B : c1 ≠ cB := fun h => dl_p hdj_pq_p hcB (h ▸ hc1)
         have h2A : c2 ≠ cA := fun h => dl_p hdj_pq_q hcA (h ▸ hc2)
         have h2B : c2 ≠ cB := fun h => dl_p hdj_pq_q hcB (h ▸ hc2)
         have hsum_le5 : e.a c1 + e.a c2 + e.a cL + e.a cA + e.a cB <= 5 := by
           have h1 : ∑ x ∈ ({c1, c2, cL, cA, cB} : Finset (Fin 7)), e.a x <= ∑ x : Fin 7, e.a x :=
             sum_le_sum_of_subset_of_nonneg (suniv _) (fun _ _ _ => Nat.zero_le _)
           rw [e.hsum_a, sum_insert (by simp [h12, h1L, h1A, h1B]), sum_insert (by simp [h2L, h2A, h2B]),
               sum_insert (by simp [hAL.symm, hBL.symm]), sum_pair hAB_ne] at h1
           omega
         by_cases haA0 : e.a cA = 0
         · exact ⟨cA, hcA, by have := e.hw_eq cA; have := (hCpq_w8 cA hcA).1; have := (hR_basic cA (mfp hcA).1).1; omega⟩
         · exact ⟨cB, hcB, by have := e.hw_eq cB; have := (hCpq_w8 cB hcB).1; have := (hR_basic cB (mfp hcB).1).1; omega⟩
       obtain ⟨c6, hc6, hw6⟩ := hex6
       have hc6R := (mfp hc6).1; have hA6 := (mfp hc6).2
       rcases h9_either with ⟨hp9, hn4p1⟩ | ⟨hq9, hn4q1⟩
       · have hav4 : 4 <= e.avail p c6 := by
           have := (av_lb_full e p c6 (hnotS c6 hc6R p (hA6 ▸ mis _ _))).1 hw6; omega
         rcases stuck_pair_char e A R hc6R (hstuck c6 hc6R) hpq hA6 with h | h | ⟨h, _⟩
         · omega
         · have := (hsl0 c6 hc6R q (hA6 ▸ mim (mss _)) (by omega) h).2.2.2.2.2.1; omega
         · omega
       · have hav4 : 4 <= e.avail q c6 := by
           have := (av_lb_full e q c6 (hnotS c6 hc6R q (hA6 ▸ mim (mss _)))).1 hw6; omega
         rcases stuck_pair_char e A R hc6R (hstuck c6 hc6R) hpq hA6 with h | h | ⟨_, h⟩
         · have := (hsl0 c6 hc6R p (hA6 ▸ mis _ _) (by omega) h).2.2.2.2.2.1; omega
         · omega
         · omega
 have hCp_le1 : Cp.card <= 1 := by
   by_contra hgt1
   have hCpq1 : Cpq.card = 1 := by have := cp_r hCpq_ne; omega
   have hCp2 : Cp.card = 2 := by omega
   have hdp3 : (R.filter fun c => p ∈ A c).card = 3 := by omega
   have hdq1 : (R.filter fun c => q ∈ A c).card = 1 := by rw [hdeg_q, hCq_empty, card_empty]; omega
   obtain ⟨c1, c2, h12, hCpeq⟩ := ce2p hCp2
   have hc1 : c1 ∈ Cp := hCpeq ▸ mis _ _; have hc2 : c2 ∈ Cp := hCpeq ▸ mim (mss _)
   have hp_lg := hall_lg_of_le c1 (mfp hc1).1 p ((mfp hc1).2 ▸ mss p)
     (by have := stuck_single_char e A R (mfp hc1).1 (hstuck c1 (mfp hc1).1) (mfp hc1).2; omega)
   have hbdp := deg_R_bound_of_all_light e T A hAdeg R (fun x hx => (hR_basic x hx).1) hpP hp_lg
   have ⟨hn3p, hn4p, _⟩ := n3L_n4L_props e p
   have hLg_eq2 : (univ.filter fun c : Fin 7 => e.w c <= 4).card = 2 := by
     rcases e.htypes p hpP with ⟨_,_,h⟩ | ⟨h4,h3,h2⟩ | ⟨h4,h3,h2⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩
     · omega
     · rw [if_pos (e.hs10 p hpP (by change 10 <= e.d2 p; omega) ▸ hsT)] at hbdp; omega
     · split_ifs at hbdp <;> omega
     · omega
     · omega
   have hM3_le1 : (univ.filter fun c : Fin 7 => 3 <= e.m c).card <= 1 := by have := m3_add_one_le_lg e; omega
   have hone_le8 : e.w c1 <= 8 \/ e.w c2 <= 8 := by
     by_contra h; push Not at h
     have hsub : ({c1, c2} : Finset (Fin 7)) ⊆ univ.filter fun c : Fin 7 => 3 <= e.m c :=
       isub (mfr ⟨mem_univ c1, (m_equivs (e.ha_le2 c1) (e.hw_eq c1) (e.hw_ge3 c1)).2.2.2.2.1.mpr (by omega)⟩)
         (ssir (mfr ⟨mem_univ c2, (m_equivs (e.ha_le2 c2) (e.hw_eq c2) (e.hw_ge3 c2)).2.2.2.2.1.mpr (by omega)⟩))
     have := clc hsub; rw [cpair h12] at this; omega
   have hp9_n4 : e.d2 p = 9 /\ (univ.filter fun cL : Fin 7 => p ∈ e.S cL /\ e.w cL = 4).card = 1 := by
     rcases hone_le8 with h1 | h2
     · have hst := stuck_single_char e A R (mfp hc1).1 (hstuck c1 (mfp hc1).1) (mfp hc1).2
       have h := hsl0 c1 (mfp hc1).1 p ((mfp hc1).2 ▸ mss p) h1 hst; exact ⟨h.1, h.2.2.2.1⟩
     · have hst := stuck_single_char e A R (mfp hc2).1 (hstuck c2 (mfp hc2).1) (mfp hc2).2
       have h := hsl0 c2 (mfp hc2).1 p ((mfp hc2).2 ▸ mss p) h2 hst; exact ⟨h.1, h.2.2.2.1⟩
   obtain ⟨cB, hcB⟩ := hCpq_ne
   have hcBR := (mfp hcB).1; have hAB := (mfp hcB).2; have hwB8 := (hCpq_w8 cB hcB).1
   by_cases hwB_eq8 : e.w cB = 8
   · have hRp_w : ∀ c ∈ R.filter (fun x => p ∈ A x), e.w c = 8 \/ e.w c = 10 \/ e.w c = 11 := fun c hc => by
       have hcR := (mfp hc).1; have hpA := (mfp hc).2
       rcases hR_class c hcR with h | h | h
       · have hB_eq : c = cB := by
           have h1 := ce1p hCpq1; obtain ⟨x, hx⟩ := h1
           have hc1' : c = x := msmp (hx ▸ h); have hB1' : cB = x := msmp (hx ▸ hcB); exact hc1'.trans hB1'.symm
         exact Or.inl (hB_eq ▸ hwB_eq8)
       · have hst := stuck_single_char e A R hcR (hstuck c hcR) (mfp h).2
         have ⟨h6b, h7b, _, h9b⟩ := av_lb_full e p c (hnotS c hcR p hpA)
         have h6 := (hR_basic c hcR).1; have h11 := (hR_basic c hcR).2.1
         by_cases hw8 : e.w c <= 8
         · rcases (by omega : e.w c = 6 \/ e.w c = 7 \/ e.w c = 8) with hw | hw | hw
           · have := h6b hw; omega
           · have := h7b hw; omega
           · exact Or.inl hw
         · have := h9b (by omega); omega
       · rw [hCq_empty] at h; exact absurd h (nme c)
     exact no_three_8_10_11_with_w4 e hLg_eq2 (by rw [hp9_n4.2]) (R.filter fun x => p ∈ A x) hdp3 hRp_w
   · have hwB7 : e.w cB <= 7 := by omega
     have havp3 : 3 <= e.avail p cB := by
       have ⟨h6b, h7b, _, _⟩ := av_lb_full e p cB (hnotS cB hcBR p (hAB ▸ mis _ _))
       have h6 := (hR_basic cB hcBR).1
       rcases (by omega : e.w cB = 6 \/ e.w cB = 7) with hw | hw
       · have := h6b hw; omega
       · have := h7b hw; omega
     have havq1 : e.avail q cB = 1 := by
       have h1 := (hAav cB q (hAB ▸ mim (mss _))).1
       rcases stuck_pair_char e A R hcBR (hstuck cB hcBR) hpq hAB with h | h | ⟨_, h⟩ <;> omega
     have hq_lg := hall_lg_of_le cB hcBR q (hAB ▸ mim (mss _)) (by omega)
     have hbdq := deg_R_bound_of_all_light e T A hAdeg R (fun x hx => (hR_basic x hx).1) hqP hq_lg
     have ⟨hn3q, hn4q, _⟩ := n3L_n4L_props e q
     have ⟨h6b, h7b, _, _⟩ := av_lb_full e q cB (hnotS cB hcBR q (hAB ▸ mim (mss _)))
     have h6 := (hR_basic cB hcBR).1
     have hp_notT : p ∉ T := fun hpT => by
       dsimp only at hbdp; rw [if_pos hpT] at hbdp
       rcases e.htypes p hpP with ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨h4,h3,_⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ <;> omega
     have hq_eq9_of_notT : q ∉ T -> e.d2 q = 9 := fun hq_notT => by
       have hsp : e.s ≠ p := fun h => hp_notT (h ▸ hsT)
       have hsq : e.s ≠ q := fun h => hq_notT (h ▸ hsT)
       have hP3 : e.P.card = 3 := by
         have hsub : ({e.s, p, q} : (Finset (Fin 13))) ⊆ e.P := isub e.hsP (isub hpP (ssir hqP))
         have h3 : ({e.s, p, q} : (Finset (Fin 13))).card = 3 := by rw [cinm (by simp [hsp, hsq]), cpair hpq]
         have := clc hsub; have hle : e.P.card <= 3 := e.hP3; omega
       rcases hT_spec with ⟨_, _, hall9⟩ | ⟨y2, hy2P, hsy2, hTeq, _, _⟩
       · exact hall9 hP3 q hqP
       · exfalso
         have hPeq : e.P = {e.s, p, q} := (eoscl (isub e.hsP (isub hpP (ssir hqP)))
           (by rw [cinm (by simp [hsp, hsq]), cpair hpq]; exact hP3.le)).symm
         rw [hPeq] at hy2P; rcases mimp hy2P with h | h
         · exact absurd h.symm hsy2
         · rcases mimp h with h' | h'
           · exact hp_notT (hTeq ▸ h' ▸ mim (mss _))
           · exact hq_notT (hTeq ▸ (msmp h') ▸ mim (mss _))
     rcases (by omega : e.w cB = 6 \/ e.w cB = 7) with hw | hw
     · have := h6b hw; rcases e.htypes q hqP with ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ <;> (try split_ifs at hbdq) <;> omega
     · have := h7b hw; rcases e.htypes q hqP with ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩
       · omega
       · omega
       · omega
       · by_cases hqT : q ∈ T
         · dsimp only at hbdq; rw [if_pos hqT] at hbdq; omega
         · have := hq_eq9_of_notT hqT; omega
       · by_cases hqT : q ∈ T
         · dsimp only at hbdq; rw [if_pos hqT] at hbdq; omega
         · have := hq_eq9_of_notT hqT; omega
 exact ⟨hdp9, hCq_empty, hCp_le1, by omega, cp_r hCpq_ne⟩
set_option maxHeartbeats 600000 in
lemma branchA_PR2_close (e : P3Env) (T : (Finset (Fin 13))) (hTP : T ⊆ e.P) (hsT : e.s ∈ T)
   (hT_spec :
     (T = {e.s} /\ (∀ v ∈ e.P, v ≠ e.s -> 8 <= e.d2 v) /\ (e.P.card = 3 -> ∀ v ∈ e.P, e.d2 v = 9)) \/
     (∃ y2 ∈ e.P, e.s ≠ y2 /\ T = {e.s, y2} /\
       (e.d2 e.s = 7 \/ e.d2 y2 = 7 \/ (univ.filter fun u : Fin 13 => u ∉ e.P /\ e.d4 u = 0).card <= 1) /\
       (∀ u ∈ e.P, u ∉ T -> e.d2 u = 9 -> (∀ v ∈ e.P, e.d2 v ≠ 7) -> ∀ v ∈ e.P, 9 <= e.d2 v)))
   (hLg2 : 2 <= (univ.filter fun c : Fin 7 => e.w c <= 4).card)
   (A : Fin 7 -> (Finset (Fin 13)))
   (hAsub : ∀ c, A c ⊆ e.P)
   (hAav : ∀ c, ∀ v ∈ A c, 1 <= e.avail v c /\ e.w c <= 11)
   (hAdeg : ∀ v ∈ e.P, (univ.filter fun c : Fin 7 => v ∈ A c).card =
     (if v ∈ T then e.d2 v - 6 else e.d2 v - 5))
   (hAcap : ∀ c, (A c).card <= cap1 e c)
   (hAphi : ∀ v ∈ e.P, ∀ j1 j2 : Fin 7, j1 ≠ j2 ->
     v ∈ A j1 -> 1 <= e.avail v j2 -> e.w j2 <= 11 -> v ∉ A j2 -> (A j2).card + 1 <= cap1 e j2 ->
     2 * (A j1).card + 3 * e.avail v j2 <= 2 * ((A j2).card + 1) + 3 * e.avail v j1)
   (R : Finset (Fin 7)) (hstuck : ∀ c ∈ R, ¬ CanLastP3 e A R c)
   (hPR2 : (R.biUnion A).card = 2) :
   ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
     (∀ c, N_base c ⊆ e.L.filter fun x => x.card = 2) /\
     (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
     (∀ c, ∀ x ∈ N_base c, Disjoint x (e.S c)) /\
     (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
     (∀ c, c ∉ R -> N_base c = ∅) /\
     (∀ c ∈ R, ∀ v ∈ A c, ∃ x ∈ N_base c, v ∈ x) := by
 have ⟨hR_basic, hsl0, hT_sl1⟩ := branchA_wle8_sl_char e T hsT hLg2 A hAsub hAav hAdeg hAcap hAphi R hstuck
 dsimp only at hsl0 hT_sl1
 have hcap_lg : ∀ k, e.w k <= 4 -> 3 <= cap1 e k := fun k h => by dsimp only [cap1]; rw [if_pos h]
 have hAphi' : ∀ u ∈ e.P, ∀ j1 j2 : Fin 7, j1 ≠ j2 -> u ∈ A j1 -> 1 <= e.avail u j2 -> u ∉ A j2 ->
     (A j2).card + 1 <= cap1 e j2 ->
     2 * (A j1).card + 3 * e.avail u j2 <= 2 * ((A j2).card + 1) + 3 * e.avail u j1 :=
   fun u huP j1 j2 hne hu1 hav2 hu2 hcap2 => by
     have hw11 : e.w j2 <= 11 := by
       by_contra hgt'; dsimp only [cap1] at hcap2; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hcap2; omega
     exact hAphi u huP j1 j2 hne hu1 hav2 hw11 hu2 hcap2
 have hnotS : ∀ c ∈ R, ∀ u ∈ A c, u ∉ e.S c := fun c _ u hu hS => by
   have h0 : e.avail u c = 0 := by
     rw [P3Env.avail, card_eq_zero, eq_empty_iff_forall_notMem]
     intro x hx; exact dl_p (mfp hx).2 (mfp (mfp hx).1).2.2 hS
   have := (hAav c u hu).1; omega
 have hall_lg_of_le : ∀ c ∈ R, ∀ v ∈ A c, e.avail v c <= (R.filter fun x => v ∈ A x).card ->
     ∀ k : Fin 7, e.w k <= 4 -> v ∉ e.S k -> v ∈ A k := fun c hcR v hv hle => by
   have hter : ((R.erase c).filter fun x => v ∈ A x).card = (R.filter fun x => v ∈ A x).card - 1 := by
     have h1 : (R.erase c).filter (fun x => v ∈ A x) = (R.filter fun x => v ∈ A x).erase c := by
       ext x; simp [mem_filter, mem_erase, and_assoc]
     rw [h1, ceom (mfr ⟨hcR, hv⟩)]
   have hpos : 1 <= (R.filter fun x => v ∈ A x).card := cp_r ⟨c, mfr ⟨hcR, hv⟩⟩
   exact tight_uses_all_light e T hsT A (cap1 e) hcap_lg hAsub (fun c u hu => (hAav c u hu).1)
     hAdeg hAphi' R hstuck hcR hv (by rw [hter]; omega)
 have hmain : ∀ p q : Fin 13, p ≠ q -> R.biUnion A = {p, q} ->
     e.d2 q <= e.d2 p -> (e.d2 q = e.d2 p -> (R.filter fun c => q ∈ A c).card <= (R.filter fun c => p ∈ A c).card) ->
     ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
       (∀ c, N_base c ⊆ e.L.filter fun x => x.card = 2) /\
       (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
       (∀ c, ∀ x ∈ N_base c, Disjoint x (e.S c)) /\
       (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
       (∀ c, c ∉ R -> N_base c = ∅) /\
       (∀ c ∈ R, ∀ v ∈ A c, ∃ x ∈ N_base c, v ∈ x) := by
   intro p q hpq hPReq hdpq htie
   have hpP : p ∈ e.P := by obtain ⟨c, _, h⟩ := mbup (hPReq ▸ mis _ _); exact hAsub c h
   have hqP : q ∈ e.P := by obtain ⟨c, _, h⟩ := mbup (hPReq ▸ mim (mss _)); exact hAsub c h
   let Cpq := R.filter fun c => A c = {p, q}
   let Cp := R.filter fun c => A c = {p}
   let Cq := R.filter fun c => A c = {q}
   have ⟨hdp9, hp_le10, hCq_empty, hCp_le1, hdeg_p_le3', hCpq_pos, hR_eq_2, hCpq_w8⟩ :=
     branchA_PR2_struct e T hTP hsT hT_spec hLg2 A hAsub hAav hAdeg hAcap hAphi R hstuck hpq hPReq hdpq htie
   change Cq = ∅ at hCq_empty
   change Cp.card <= 1 at hCp_le1
   change Cpq.card + Cp.card <= 3 at hdeg_p_le3'
   change 1 <= Cpq.card at hCpq_pos
   change R = Cpq ∪ Cp at hR_eq_2
   change ∀ c ∈ Cpq, e.w c <= 8 /\ e.m c = 2 at hCpq_w8
   have hdj_pq_p : Disjoint Cpq Cp := dlp fun c h1 h2 => by
     have h := (mfp h1).2.symm.trans (mfp h2).2
     have := congrArg Finset.card h; rw [cpair hpq, csing] at this; omega
   have hR_eq_u : R = Cpq ∪ Cp ∪ Cq := by rw [hCq_empty, union_empty]; exact hR_eq_2
   have hdeg_p : (R.filter fun c => p ∈ A c).card = Cpq.card + Cp.card := by
     have hRp : R.filter (fun c => p ∈ A c) = Cpq ∪ Cp := by
       ext c; simp only [Cpq, Cp, mem_union, mem_filter]
       constructor
       · rintro ⟨hcR, _⟩; rw [hR_eq_2] at hcR; rcases mump hcR with h | h; exact Or.inl (mfp h); exact Or.inr (mfp h)
       · rintro (⟨hcR, h⟩ | ⟨hcR, h⟩); exact ⟨hcR, h ▸ mis _ _⟩; exact ⟨hcR, h ▸ mss _⟩
     rw [hRp, cuod hdj_pq_p]
   have hdeg_q : (R.filter fun c => q ∈ A c).card = Cpq.card + Cq.card := by
     have hRq : R.filter (fun c => q ∈ A c) = Cpq := by
       ext c; simp only [Cpq, mem_filter]
       constructor
       · rintro ⟨hcR, hqA⟩; rw [hR_eq_2] at hcR; rcases mump hcR with h | h
         · exact mfp h
         · rw [(mfp h).2] at hqA; exact absurd (msmp hqA).symm hpq
       · rintro ⟨hcR, h⟩; exact ⟨hcR, h ▸ mim (mss _)⟩
     rw [hRq, hCq_empty, card_empty, add_zero]
   have hCpq_ne : Cpq.Nonempty := cp_p hCpq_pos
   have hdeg_p_le3 : (R.filter fun c => p ∈ A c).card <= 3 := by omega
   have hnot10 : ¬ (Cpq.card = 1 /\ Cp.card = 0) := fun ⟨h1, h0⟩ => by
     obtain ⟨cB, hcB⟩ := hCpq_ne
     have hdp1 : (R.filter fun c => p ∈ A c).card = 1 := by omega
     have hdq1 : (R.filter fun c => q ∈ A c).card = 1 := by rw [hdeg_q, hCq_empty, card_empty]; omega
     have hwB8 := (hCpq_w8 cB hcB).1; have h6 := (hR_basic cB (mfp hcB).1).1
     have ⟨h6b, h7b, h8b, _⟩ := av_lb_full e p cB (hnotS cB (mfp hcB).1 p ((mfp hcB).2 ▸ mis _ _))
     have h2p : 2 <= e.avail p cB := by
       rcases e.htypes p hpP with ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨h4,_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩
       · omega
       · rcases (by omega : e.w cB = 6 \/ e.w cB = 7 \/ e.w cB = 8) with hw | hw | hw
         · have := h6b hw; omega
         · have := h7b hw; omega
         · have := h8b hw; omega
       · rcases (by omega : e.w cB = 6 \/ e.w cB = 7 \/ e.w cB = 8) with hw | hw | hw
         · have := h6b hw; omega
         · have := h7b hw; omega
         · have := h8b hw; simp only [h4, le_refl, ↓reduceIte] at this; omega
       · omega
       · omega
     have h1q := (hAav cB q ((mfp hcB).2 ▸ mim (mss _))).1
     rcases stuck_pair_char e A R (mfp hcB).1 (hstuck cB (mfp hcB).1) hpq (mfp hcB).2 with h | h | ⟨h, _⟩ <;> omega
   rcases (by omega : (Cpq.card = 1 /\ Cp.card = 1) \/ (Cpq.card = 2 /\ Cp.card = 0) \/
       (Cpq.card = 2 /\ Cp.card = 1) \/ (Cpq.card = 3 /\ Cp.card = 0)) with
       ⟨hCpq1, hCp1⟩ | ⟨hCpq2, hCp0⟩ | ⟨hCpq2, hCp1⟩ | ⟨hCpq3, hCp0⟩
   ·
     obtain ⟨cB, hCpq_eq⟩ := ce1p hCpq1; obtain ⟨cL, hCp_eq⟩ := ce1p hCp1
     have hcB : cB ∈ Cpq := hCpq_eq ▸ mss cB; have hcL : cL ∈ Cp := hCp_eq ▸ mss cL
     have hBL : cB ≠ cL := fun h => dl_p hdj_pq_p hcB (h ▸ hcL)
     have hReq : R = {cB, cL} := by rw [hR_eq_u, hCpq_eq, hCp_eq, hCq_empty, union_empty]; ext x; simp
     have hAcB := (mfp hcB).2; have hAcL := (mfp hcL).2
     have hmB := (hCpq_w8 cB hcB).2; have hwB8 := (hCpq_w8 cB hcB).1
     have hstL := stuck_single_char e A R (mfp hcL).1 (hstuck cL (mfp hcL).1) hAcL
     have hmL : e.m cL = 3 := by
       have hw9 : 9 <= e.w cL := by
         by_contra hlt; have := (hsl0 cL (mfp hcL).1 p (hAcL ▸ mss p) (by omega) hstL).2.2.2.2.1; omega
       have h11 := (hR_basic cL (mfp hcL).1).2.1
       have hmeq := m_equivs (e.ha_le2 cL) (e.hw_eq cL) (e.hw_ge3 cL); dsimp only [P3Env.m]; omega
     have hav_pB : e.avail p cB = 2 := by
       have h2p : 2 <= e.avail p cB := by
         have ⟨h6b, h7b, h8b, _⟩ := av_lb_full e p cB (hnotS cB (mfp hcB).1 p (hAcB ▸ mis _ _))
         have h6 := (hR_basic cB (mfp hcB).1).1
         rcases e.htypes p hpP with ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨h4,_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩
         · omega
         · rcases (by omega : e.w cB = 6 \/ e.w cB = 7 \/ e.w cB = 8) with hw | hw | hw
           · have := h6b hw; omega
           · have := h7b hw; omega
           · have := h8b hw; omega
         · rcases (by omega : e.w cB = 6 \/ e.w cB = 7 \/ e.w cB = 8) with hw | hw | hw
           · have := h6b hw; omega
           · have := h7b hw; omega
           · have := h8b hw; simp only [h4, le_refl, ↓reduceIte] at this; omega
         · omega
         · omega
       have h1q := (hAav cB q (hAcB ▸ mim (mss _))).1
       have hdq1 : (R.filter fun c => q ∈ A c).card = 1 := by rw [hdeg_q, hCq_empty, card_empty]; omega
       rcases stuck_pair_char e A R (mfp hcB).1 (hstuck cB (mfp hcB).1) hpq hAcB with h | h | ⟨h, _⟩ <;> omega
     exact base_match_two_11 e R A hpq hBL hReq hAcB hAcL hnotS hdp9 hmB hmL hav_pB
       (hAav cB q (hAcB ▸ mim (mss _))).1
       (hAav cL p (hAcL ▸ mss p)).1
   ·
     obtain ⟨c0, c1, hc01, hCpq_eq⟩ := ce2p hCpq2
     have hc0 : c0 ∈ Cpq := hCpq_eq ▸ mis _ _; have hc1 : c1 ∈ Cpq := hCpq_eq ▸ mim (mss _)
     have hReq : R = {c0, c1} := by rw [hR_eq_u, hCpq_eq, card_eq_zero.mp hCp0, hCq_empty, union_empty, union_empty]
     have hAc0 := (mfp hc0).2; have hAc1 := (mfp hc1).2
     have hav2 : ∀ c ∈ Cpq, ∀ v ∈ A c, 2 <= e.avail v c := fun c hc v hv => by
       by_contra hlt
       have hdv2 : (R.filter fun x => v ∈ A x).card = 2 := by
         rw [(mfp hc).2] at hv; rcases mimp hv with rfl | h; omega
         rw [msmp h, hdeg_q, hCq_empty, card_empty]; omega
       have := (hsl0 c (mfp hc).1 v hv (hCpq_w8 c hc).1 (by omega)).2.2.2.2.1; omega
     exact base_match_two_20_all e R A hpq hc01 hReq hAc0 hAc1 hnotS hdp9 (hCpq_w8 c0 hc0).2 (hCpq_w8 c1 hc1).2
       (hav2 c0 hc0 p (hAc0 ▸ mis _ _)) (hav2 c1 hc1 p (hAc1 ▸ mis _ _))
       (hav2 c0 hc0 q (hAc0 ▸ mim (mss _)))
       (hav2 c1 hc1 q (hAc1 ▸ mim (mss _)))
   ·
     obtain ⟨ca, cb, hab, hCpq_eq⟩ := ce2p hCpq2
     obtain ⟨c2, hCp_eq⟩ := ce1p hCp1
     have hca : ca ∈ Cpq := hCpq_eq ▸ mis _ _; have hcb : cb ∈ Cpq := hCpq_eq ▸ mim (mss _)
     have hc2 : c2 ∈ Cp := hCp_eq ▸ mss c2
     have ha2 : ca ≠ c2 := fun h => dl_p hdj_pq_p hca (h ▸ hc2)
     have hb2 : cb ≠ c2 := fun h => dl_p hdj_pq_p hcb (h ▸ hc2)
     have hReq : R = {ca, cb, c2} := by
       rw [hR_eq_u, hCpq_eq, hCp_eq, hCq_empty, union_empty]; ext x; simp
     have hAca := (mfp hca).2; have hAcb := (mfp hcb).2; have hAc2 := (mfp hc2).2
     have hdp3 : (R.filter fun c => p ∈ A c).card = 3 := by omega
     have hdq2 : (R.filter fun c => q ∈ A c).card = 2 := by rw [hdeg_q, hCq_empty, card_empty]; omega
     have hp_lg := hall_lg_of_le c2 (mfp hc2).1 p (hAc2 ▸ mss p)
       (by have := stuck_single_char e A R (mfp hc2).1 (hstuck c2 (mfp hc2).1) hAc2; omega)
     have hbdp := deg_R_bound_of_all_light e T A hAdeg R (fun x hx => (hR_basic x hx).1) hpP hp_lg
     have ⟨hn3p, hn4p, _⟩ := n3L_n4L_props e p
     have hLg_eq2 : (univ.filter fun c : Fin 7 => e.w c <= 4).card = 2 := by
       rcases e.htypes p hpP with ⟨_,_,h⟩ | ⟨h4,h3,h2⟩ | ⟨h4,h3,h2⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩
       · omega
       · rw [if_pos (e.hs10 p hpP (by change 10 <= e.d2 p; omega) ▸ hsT)] at hbdp; omega
       · split_ifs at hbdp <;> omega
       · omega
       · omega
     have hav2_Cpq : ∀ c ∈ Cpq, ∀ v ∈ A c, 2 <= e.avail v c := fun c hc v hv => by
       by_contra hlt
       have hdv : 2 <= (R.filter fun x => v ∈ A x).card := by
         rw [(mfp hc).2] at hv; rcases mimp hv with rfl | h; omega; rw [msmp h]; omega
       have := (hsl0 c (mfp hc).1 v hv (hCpq_w8 c hc).1 (by omega)).2.2.2.2.2.2; omega
     have hpq9_and_n4 : e.d2 p = 9 /\ (univ.filter fun cL : Fin 7 => p ∈ e.S cL /\ e.w cL = 4).card = 1 /\
         e.d2 q = 9 /\ (e.w ca <= 7 \/ e.w cb <= 7) /\ (e.w c2 = 11 -> e.w ca <= 7 /\ e.w cb <= 7) := by
       have hp_not10 : e.d2 p ≠ 10 := fun hp10 => by
         have hpT : p ∈ T := e.hs10 p hpP (by change 10 <= e.d2 p; omega) ▸ hsT
         rcases stuck_pair_char e A R (mfp hca).1 (hstuck ca (mfp hca).1) hpq hAca with h | h | ⟨h, _⟩
         · have := (hsl0 ca (mfp hca).1 p (hAca ▸ mis _ _) (hCpq_w8 ca hca).1 h).1; omega
         · have := (hsl0 ca (mfp hca).1 q (hAca ▸ mim (mss _)) (hCpq_w8 ca hca).1 h).2.2.2.2.1; omega
         · have := (hT_sl1 ca (mfp hca).1 p (hAca ▸ mis _ _) hpT (hCpq_w8 ca hca).1 h).2.2.1; omega
       have hp9 : e.d2 p = 9 := by omega
       have hn4p1 : (univ.filter fun cL : Fin 7 => p ∈ e.S cL /\ e.w cL = 4).card = 1 := by
         rcases e.htypes p hpP with ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨h4,h3,_⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ <;> (try split_ifs at hbdp) <;> omega
       have hc2_w : e.w c2 = 8 \/ e.w c2 = 10 \/ e.w c2 = 11 := by
         have hst := stuck_single_char e A R (mfp hc2).1 (hstuck c2 (mfp hc2).1) hAc2
         have ⟨h6b, h7b, _, h9b⟩ := av_lb_full e p c2 (hnotS c2 (mfp hc2).1 p (hAc2 ▸ mss p))
         have h6 := (hR_basic c2 (mfp hc2).1).1; have h11 := (hR_basic c2 (mfp hc2).1).2.1
         by_cases hw8 : e.w c2 <= 8
         · rcases (by omega : e.w c2 = 6 \/ e.w c2 = 7 \/ e.w c2 = 8) with hw | hw | hw
           · have := h6b hw; omega
           · have := h7b hw; omega
           · exact Or.inl hw
         · have := h9b (by omega); omega
       have hnot_both8 : e.w ca <= 7 \/ e.w cb <= 7 := by
         by_contra h; push Not at h
         have hwa8 : e.w ca = 8 := by have := (hCpq_w8 ca hca).1; omega
         have hwb8 : e.w cb = 8 := by have := (hCpq_w8 cb hcb).1; omega
         exact no_three_8_10_11_with_w4 e hLg_eq2 (by rw [hn4p1]) (R.filter fun x => p ∈ A x) hdp3 fun c hc => by
           have := (mfp hc).1; rw [hReq] at this
           rcases mimp this with rfl | h'; exact Or.inl hwa8
           rcases mimp h' with rfl | h''; exact Or.inl hwb8
           rw [msmp h'']; exact hc2_w
       have hno6 : ∀ c ∈ Cpq, e.w c ≠ 6 := fun c hc hw6 => by
         have hav4 : 4 <= e.avail p c := by
           have := (av_lb_full e p c (hnotS c (mfp hc).1 p ((mfp hc).2 ▸ mis _ _))).1 hw6; omega
         rcases stuck_pair_char e A R (mfp hc).1 (hstuck c (mfp hc).1) hpq (mfp hc).2 with h | h | ⟨h, _⟩
         · omega
         · have := (hsl0 c (mfp hc).1 q ((mfp hc).2 ▸ mim (mss _)) (by omega) h).2.2.2.2.1; omega
         · omega
       have h11_both7 : e.w c2 = 11 -> e.w ca <= 7 /\ e.w cb <= 7 := fun hw11 => by
         obtain ⟨cL, hcL⟩ := cp_p (by rw [hn4p1]; omega : 0 < (univ.filter fun cL : Fin 7 => p ∈ e.S cL /\ e.w cL = 4).card)
         have hne_c : ∀ x ∈ ({ca, cb} : Finset (Fin 7)), x ≠ c2 /\ x ≠ cL := fun x hx =>
           ⟨by rcases mimp hx with rfl | h; exact ha2; rw [msmp h]; exact hb2,
            fun h => by
              subst h; have hwL := (mfp hcL).2.2
              rcases mimp hx with h' | h'
              · have := (hR_basic ca (mfp hca).1).1; rw [← h'] at this; omega
              · have := (hR_basic cb (mfp hcb).1).1; rw [← msmp h'] at this; omega⟩
         have h2L : c2 ≠ cL := fun h => by subst h; have := (mfp hcL).2.2; omega
         have hsum_a : e.a ca + e.a cb + e.a c2 + e.a cL <= 5 := by
           have h1 : ∑ x ∈ ({ca, cb, c2, cL} : Finset (Fin 7)), e.a x <= ∑ x : Fin 7, e.a x :=
             sum_le_sum_of_subset_of_nonneg (suniv _) (fun _ _ _ => Nat.zero_le _)
           rw [e.hsum_a, sum_insert (by simp [hab, ha2, (hne_c ca (mis _ _)).2]),
               sum_insert (by simp [hb2, (hne_c cb (mim (mss _))).2]),
               sum_pair h2L] at h1; omega
         have ha2_eq : e.a c2 = 2 := by have := e.hw_eq c2; have := e.ha_le2 c2; omega
         have haL_eq : e.a cL = 1 := by have := e.hw_eq cL; have := e.ha_le2 cL; have := (mfp hcL).2.2; omega
         have haa_ge1 : 1 <= e.a ca := by have := hno6 ca hca; have := e.hw_eq ca; have := (hCpq_w8 ca hca).1; have := (hR_basic ca (mfp hca).1).1; omega
         have hab_ge1 : 1 <= e.a cb := by have := hno6 cb hcb; have := e.hw_eq cb; have := (hCpq_w8 cb hcb).1; have := (hR_basic cb (mfp hcb).1).1; omega
         have hwa : e.w ca <= 7 := by have := e.hw_eq ca; have := (hCpq_w8 ca hca).1; omega
         have hwb : e.w cb <= 7 := by have := e.hw_eq cb; have := (hCpq_w8 cb hcb).1; omega
         exact ⟨hwa, hwb⟩
       have hp_notT : p ∉ T := fun hpT => by
         dsimp only at hbdp; rw [if_pos hpT] at hbdp
         rcases e.htypes p hpP with ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨h4,h3,_⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ <;> omega
       have hq_notT : q ∉ T := fun hqT => by
         obtain ⟨c7, hc7, hw7⟩ : ∃ c7 ∈ Cpq, e.w c7 = 7 := by
           rcases hnot_both8 with h | h
           · exact ⟨ca, hca, by have := hno6 ca hca; have := (hR_basic ca (mfp hca).1).1; omega⟩
           · exact ⟨cb, hcb, by have := hno6 cb hcb; have := (hR_basic cb (mfp hcb).1).1; omega⟩
         have havp3 : 3 <= e.avail p c7 := by
           have := (av_lb_full e p c7 (hnotS c7 (mfp hc7).1 p ((mfp hc7).2 ▸ mis _ _))).2.1 hw7; omega
         rcases stuck_pair_char e A R (mfp hc7).1 (hstuck c7 (mfp hc7).1) hpq (mfp hc7).2 with h | h | ⟨_, h⟩
         · omega
         · have := (hsl0 c7 (mfp hc7).1 q ((mfp hc7).2 ▸ mim (mss _)) (by omega) h).2.2.2.2.1; omega
         · have := (hT_sl1 c7 (mfp hc7).1 q ((mfp hc7).2 ▸ mim (mss _)) hqT (by omega) h).2.1; omega
       have hq9 : e.d2 q = 9 := by
         have hsp : e.s ≠ p := fun h => hp_notT (h ▸ hsT)
         have hsq : e.s ≠ q := fun h => hq_notT (h ▸ hsT)
         have hP3 : e.P.card = 3 := by
           have hsub : ({e.s, p, q} : (Finset (Fin 13))) ⊆ e.P := isub e.hsP (isub hpP (ssir hqP))
           have h3 : ({e.s, p, q} : (Finset (Fin 13))).card = 3 := by rw [cinm (by simp [hsp, hsq]), cpair hpq]
           have := clc hsub; have hle : e.P.card <= 3 := e.hP3; omega
         rcases hT_spec with ⟨_, _, hall9⟩ | ⟨y2, hy2P, hsy2, hTeq, _, _⟩
         · exact hall9 hP3 q hqP
         · exfalso
           have hPeq : e.P = {e.s, p, q} := (eoscl (isub e.hsP (isub hpP (ssir hqP)))
             (by rw [cinm (by simp [hsp, hsq]), cpair hpq]; exact hP3.le)).symm
           rw [hPeq] at hy2P; rcases mimp hy2P with h | h
           · exact absurd h.symm hsy2
           · rcases mimp h with h' | h'
             · exact hp_notT (hTeq ▸ h' ▸ mim (mss _))
             · exact hq_notT (hTeq ▸ (msmp h') ▸ mim (mss _))
       exact ⟨hp9, hn4p1, hq9, hnot_both8, h11_both7⟩
     obtain ⟨hp9, hn4p1, hq9, hnot_both8, h11_both7⟩ := hpq9_and_n4
     have hav3_of_w7 : ∀ c ∈ Cpq, e.w c <= 7 -> 3 <= e.avail p c := fun c hc hw7 => by
       have ⟨h6b, h7b, _, _⟩ := av_lb_full e p c (hnotS c (mfp hc).1 p ((mfp hc).2 ▸ mis _ _))
       have h6 := (hR_basic c (mfp hc).1).1
       rcases (by omega : e.w c = 6 \/ e.w c = 7) with hw | hw
       · have := h6b hw; omega
       · have := h7b hw; omega
     have hif_q_w11 : (∀ u ∈ ((e.L.filter fun x => x.card = 2 /\ p ∈ x).biUnion fun x => x.erase p) \ e.S c2, u = q) ->
         e.w c2 = 11 := fun hallq => by
       have hXc2 := card_N2_sdiff_eq_avail e.L e.hlin p (e.S c2) (hnotS c2 (mfp hc2).1 p (hAc2 ▸ mss p))
       have hsub : ((e.L.filter fun x => x.card = 2 /\ p ∈ x).biUnion fun x => x.erase p) \ e.S c2 ⊆ {q} :=
         fun u hu => mem_singleton.mpr (hallq u hu)
       have hav1 : e.avail p c2 <= 1 := by
         have h1 := clc hsub; rw [csing] at h1
         have h2 : (((e.L.filter fun x => x.card = 2 /\ p ∈ x).biUnion fun x => x.erase p) \ e.S c2).card = e.avail p c2 := hXc2
         omega
       have ⟨h6b, h7b, h8b, h9b⟩ := av_lb_full e p c2 (hnotS c2 (mfp hc2).1 p (hAc2 ▸ mss p))
       have h6 := (hR_basic c2 (mfp hc2).1).1; have h11 := (hR_basic c2 (mfp hc2).1).2.1
       by_cases hw8 : e.w c2 <= 8
       · rcases (by omega : e.w c2 = 6 \/ e.w c2 = 7 \/ e.w c2 = 8) with hw | hw | hw
         · have := h6b hw; omega
         · have := h7b hw; omega
         · have := h8b hw; omega
       · have := h9b (by omega); omega
     have hm2_le3 : e.m c2 <= 3 := by
       have h11 := (hR_basic c2 (mfp hc2).1).2.1
       have hmeq := m_equivs (e.ha_le2 c2) (e.hw_eq c2) (e.hw_ge3 c2); dsimp only [P3Env.m]; omega
     rcases hnot_both8 with hwa7 | hwb7
     · exact base_match_two_21_all e R A hpq hab.symm hb2 ha2
         (by rw [hReq]; ext x; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩)
         hAcb hAca hAc2 hnotS hp9 hq9 (hCpq_w8 cb hcb).2 (hCpq_w8 ca hca).2 hm2_le3
         (hav2_Cpq cb hcb p (hAcb ▸ mis _ _)) (hav3_of_w7 ca hca hwa7)
         (hAav c2 p (hAc2 ▸ mss p)).1
         (hav2_Cpq cb hcb q (hAcb ▸ mim (mss _)))
         (hav2_Cpq ca hca q (hAca ▸ mim (mss _)))
         (fun h => hav3_of_w7 cb hcb (h11_both7 (hif_q_w11 h)).2)
     · exact base_match_two_21_all e R A hpq hab ha2 hb2 hReq
         hAca hAcb hAc2 hnotS hp9 hq9 (hCpq_w8 ca hca).2 (hCpq_w8 cb hcb).2 hm2_le3
         (hav2_Cpq ca hca p (hAca ▸ mis _ _)) (hav3_of_w7 cb hcb hwb7)
         (hAav c2 p (hAc2 ▸ mss p)).1
         (hav2_Cpq ca hca q (hAca ▸ mim (mss _)))
         (hav2_Cpq cb hcb q (hAcb ▸ mim (mss _)))
         (fun h => hav3_of_w7 ca hca (h11_both7 (hif_q_w11 h)).1)
   ·
     have hdp3 : (R.filter fun c => p ∈ A c).card = 3 := by omega
     have hdq3 : (R.filter fun c => q ∈ A c).card = 3 := by rw [hdeg_q, hCq_empty, card_empty]; omega
     have hReq_Cpq : R = Cpq := by rw [hR_eq_u, card_eq_zero.mp hCp0, hCq_empty, union_empty, union_empty]
     obtain ⟨c0, c1, c2, h01, h02, h12, hCpq_eq⟩ : ∃ c0 c1 c2 : Fin 7, c0 ≠ c1 /\ c0 ≠ c2 /\ c1 ≠ c2 /\ Cpq = {c0, c1, c2} := by
       obtain ⟨c0, hc0⟩ := cp_p (by omega : 0 < Cpq.card)
       obtain ⟨c1, hc1⟩ := cp_p (by rw [ceom hc0, hCpq3]; omega : 0 < (Cpq.erase c0).card)
       obtain ⟨c2, hc2⟩ := cp_p (by rw [ceom hc1, ceom hc0, hCpq3]; omega : 0 < ((Cpq.erase c0).erase c1).card)
       have h01 : c0 ≠ c1 := (memp hc1).1.symm
       have h12 : c1 ≠ c2 := (memp hc2).1.symm
       have h02 : c0 ≠ c2 := (memp (mme hc2)).1.symm
       have hc1C := mme hc1; have hc2C := mme (mme hc2)
       exact ⟨c0, c1, c2, h01, h02, h12, (eoscl (isub hc0 (isub hc1C (ssir hc2C)))
         (by rw [cinm (by simp [h01, h02]), cpair h12, hCpq3])).symm⟩
     have hc0 : c0 ∈ Cpq := hCpq_eq ▸ mis _ _
     have hc1 : c1 ∈ Cpq := hCpq_eq ▸ mim (mis _ _)
     have hc2 : c2 ∈ Cpq := hCpq_eq ▸ mim (mim (mss _))
     have hav2_all : ∀ c ∈ Cpq, ∀ v ∈ A c, 2 <= e.avail v c := fun c hc v hv => by
       by_contra hlt
       have hdv3 : (R.filter fun x => v ∈ A x).card = 3 := by
         rw [(mfp hc).2] at hv; rcases mimp hv with rfl | h; exact hdp3; rw [msmp h]; exact hdq3
       have := (hsl0 c (mfp hc).1 v hv (hCpq_w8 c hc).1 (by omega)).2.2.2.2.2.2; omega
     have hp_notT : p ∉ T := fun hpT => by
       have hex7 : (Cpq \ (univ.filter fun c : Fin 7 => e.w c = 8)).Nonempty := by
         refine cp_p ?_
         have h1 := csdi Cpq (univ.filter fun c : Fin 7 => e.w c = 8)
         have h2 : (Cpq ∩ (univ.filter fun c : Fin 7 => e.w c = 8)).card <= (univ.filter fun c : Fin 7 => e.w c = 8).card := clc inter_subset_right
         have := w8_card_le2 e; omega
       obtain ⟨c7, hc7⟩ := hex7
       have hc7C := (msdp hc7).1; have hw7 : e.w c7 <= 7 := by have := (hCpq_w8 c7 hc7C).1; have := (msdp hc7).2; by_contra h; exact this (mfr ⟨mem_univ c7, by omega⟩)
       rcases stuck_pair_char e A R (mfp hc7C).1 (hstuck c7 (mfp hc7C).1) hpq (mfp hc7C).2 with h | h | ⟨h, _⟩
       · have := (hsl0 c7 (mfp hc7C).1 p ((mfp hc7C).2 ▸ mis _ _) (by omega) h).2.2.2.2.2.1; omega
       · have := (hsl0 c7 (mfp hc7C).1 q ((mfp hc7C).2 ▸ mim (mss _)) (by omega) h).2.2.2.2.2.1; omega
       · have := (hT_sl1 c7 (mfp hc7C).1 p ((mfp hc7C).2 ▸ mis _ _) hpT (by omega) h).2.1; omega
     have hq_notT : q ∉ T := fun hqT => by
       have hex7 : (Cpq \ (univ.filter fun c : Fin 7 => e.w c = 8)).Nonempty := by
         refine cp_p ?_
         have h1 := csdi Cpq (univ.filter fun c : Fin 7 => e.w c = 8)
         have h2 : (Cpq ∩ (univ.filter fun c : Fin 7 => e.w c = 8)).card <= (univ.filter fun c : Fin 7 => e.w c = 8).card := clc inter_subset_right
         have := w8_card_le2 e; omega
       obtain ⟨c7, hc7⟩ := hex7
       have hc7C := (msdp hc7).1; have hw7 : e.w c7 <= 7 := by have := (hCpq_w8 c7 hc7C).1; have := (msdp hc7).2; by_contra h; exact this (mfr ⟨mem_univ c7, by omega⟩)
       rcases stuck_pair_char e A R (mfp hc7C).1 (hstuck c7 (mfp hc7C).1) hpq (mfp hc7C).2 with h | h | ⟨_, h⟩
       · have := (hsl0 c7 (mfp hc7C).1 p ((mfp hc7C).2 ▸ mis _ _) (by omega) h).2.2.2.2.2.1; omega
       · have := (hsl0 c7 (mfp hc7C).1 q ((mfp hc7C).2 ▸ mim (mss _)) (by omega) h).2.2.2.2.2.1; omega
       · have := (hT_sl1 c7 (mfp hc7C).1 q ((mfp hc7C).2 ▸ mim (mss _)) hqT (by omega) h).2.1; omega
     have hpq9 : e.d2 p = 9 /\ e.d2 q = 9 := by
       have hsp : e.s ≠ p := fun h => hp_notT (h ▸ hsT); have hsq : e.s ≠ q := fun h => hq_notT (h ▸ hsT)
       have hP3 : e.P.card = 3 := by
         have hsub : ({e.s, p, q} : (Finset (Fin 13))) ⊆ e.P := isub e.hsP (isub hpP (ssir hqP))
         have h3 : ({e.s, p, q} : (Finset (Fin 13))).card = 3 := by rw [cinm (by simp [hsp, hsq]), cpair hpq]
         have := clc hsub; have hle : e.P.card <= 3 := e.hP3; omega
       rcases hT_spec with ⟨_, _, hall9⟩ | ⟨y2, hy2P, hsy2, hTeq, _, _⟩
       · exact ⟨hall9 hP3 p hpP, hall9 hP3 q hqP⟩
       · exfalso
         have hPeq : e.P = {e.s, p, q} := (eoscl (isub e.hsP (isub hpP (ssir hqP)))
           (by rw [cinm (by simp [hsp, hsq]), cpair hpq]; exact hP3.le)).symm
         rw [hPeq] at hy2P; rcases mimp hy2P with h | h
         · exact absurd h.symm hsy2
         · rcases mimp h with h' | h'
           · exact hp_notT (hTeq ▸ h' ▸ mim (mss _))
           · exact hq_notT (hTeq ▸ (msmp h') ▸ mim (mss _))
     have hn4_both : (univ.filter fun cL : Fin 7 => p ∈ e.S cL /\ e.w cL = 4).card = 1 /\
         (univ.filter fun cL : Fin 7 => q ∈ e.S cL /\ e.w cL = 4).card = 1 := by
       have hex7 : (Cpq \ (univ.filter fun c : Fin 7 => e.w c = 8)).Nonempty := by
         refine cp_p ?_
         have h1 := csdi Cpq (univ.filter fun c : Fin 7 => e.w c = 8)
         have h2 : (Cpq ∩ (univ.filter fun c : Fin 7 => e.w c = 8)).card <= (univ.filter fun c : Fin 7 => e.w c = 8).card := clc inter_subset_right
         have := w8_card_le2 e; omega
       obtain ⟨c7, hc7⟩ := hex7; have hc7C := (msdp hc7).1
       have hw7 : e.w c7 <= 7 := by have := (hCpq_w8 c7 hc7C).1; have := (msdp hc7).2; by_contra h; exact this (mfr ⟨mem_univ c7, by omega⟩)
       have hboth_le3 : e.avail p c7 <= 3 /\ e.avail q c7 <= 3 := by
         rcases stuck_pair_char e A R (mfp hc7C).1 (hstuck c7 (mfp hc7C).1) hpq (mfp hc7C).2 with h | h | ⟨h1, h2⟩
         · have := (hsl0 c7 (mfp hc7C).1 p ((mfp hc7C).2 ▸ mis _ _) (by omega) h).2.2.2.2.2.1; omega
         · have := (hsl0 c7 (mfp hc7C).1 q ((mfp hc7C).2 ▸ mim (mss _)) (by omega) h).2.2.2.2.2.1; omega
         · exact ⟨by omega, by omega⟩
       have hp_lg := hall_lg_of_le c7 (mfp hc7C).1 p ((mfp hc7C).2 ▸ mis _ _) (by omega)
       have hq_lg := hall_lg_of_le c7 (mfp hc7C).1 q ((mfp hc7C).2 ▸ mim (mss _)) (by omega)
       have hbdp := deg_R_bound_of_all_light e T A hAdeg R (fun x hx => (hR_basic x hx).1) hpP hp_lg
       have hbdq := deg_R_bound_of_all_light e T A hAdeg R (fun x hx => (hR_basic x hx).1) hqP hq_lg
       dsimp only at hbdp hbdq
       rw [if_neg hp_notT] at hbdp; rw [if_neg hq_notT] at hbdq
       have ⟨hn3p, hn4p, _⟩ := n3L_n4L_props e p; have ⟨hn3q, hn4q, _⟩ := n3L_n4L_props e q
       have hp_t : e.d4 p = 1 /\ e.d3 p = 0 := by rcases e.htypes p hpP with ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨h4,h3,_⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ <;> [omega; omega; exact ⟨h4,h3⟩; omega; omega]
       have hq_t : e.d4 q = 1 /\ e.d3 q = 0 := by rcases e.htypes q hqP with ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨h4,h3,_⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ <;> [omega; omega; exact ⟨h4,h3⟩; omega; omega]
       omega
     have hno6 : ∀ c ∈ Cpq, e.w c ≠ 6 := fun c hc hw6 => by
       have hav4 : 4 <= e.avail p c := by
         have := (av_lb_full e p c (hnotS c (mfp hc).1 p ((mfp hc).2 ▸ mis _ _))).1 hw6; omega
       rcases stuck_pair_char e A R (mfp hc).1 (hstuck c (mfp hc).1) hpq (mfp hc).2 with h | h | ⟨h, _⟩
       · omega
       · have := (hsl0 c (mfp hc).1 q ((mfp hc).2 ▸ mim (mss _)) (by omega) h).2.2.2.2.2.1; omega
       · omega
     obtain ⟨cL, hcL⟩ := cp_p (by rw [hn4_both.1]; omega : 0 < (univ.filter fun cL : Fin 7 => p ∈ e.S cL /\ e.w cL = 4).card)
     have ha_sum : e.a c0 + e.a c1 + e.a c2 <= 4 := by
       have h0L : c0 ≠ cL := fun h => by subst h; have := (hR_basic c0 (mfp hc0).1).1; have := (mfp hcL).2.2; omega
       have h1L : c1 ≠ cL := fun h => by subst h; have := (hR_basic c1 (mfp hc1).1).1; have := (mfp hcL).2.2; omega
       have h2L : c2 ≠ cL := fun h => by subst h; have := (hR_basic c2 (mfp hc2).1).1; have := (mfp hcL).2.2; omega
       have h1 : ∑ x ∈ ({c0, c1, c2, cL} : Finset (Fin 7)), e.a x <= ∑ x : Fin 7, e.a x :=
         sum_le_sum_of_subset_of_nonneg (suniv _) (fun _ _ _ => Nat.zero_le _)
       rw [e.hsum_a, sum_insert (by simp [h01, h02, h0L]), sum_insert (by simp [h12, h1L]), sum_pair h2L] at h1
       have haL : e.a cL = 1 := by have := e.hw_eq cL; have := e.ha_le2 cL; have := (mfp hcL).2.2; omega
       omega
     have ha_ge1 : ∀ c ∈ Cpq, 1 <= e.a c := fun c hc => by
       have := hno6 c hc; have := e.hw_eq c; have := (hCpq_w8 c hc).1; have := (hR_basic c (mfp hc).1).1; omega
     have hav3_of_a1 : ∀ c ∈ Cpq, e.a c = 1 -> 3 <= e.avail p c /\ 3 <= e.avail q c := fun c hc ha1 => by
       have hw7 : e.w c = 7 := by have := e.hw_eq c; have := (hCpq_w8 c hc).1; have := (hR_basic c (mfp hc).1).1; omega
       have hp3 := (av_lb_full e p c (hnotS c (mfp hc).1 p ((mfp hc).2 ▸ mis _ _))).2.1 hw7
       have hq3 := (av_lb_full e q c (hnotS c (mfp hc).1 q ((mfp hc).2 ▸ mim (mss _)))).2.1 hw7
       omega
     have htwo_a1 : (e.a c1 = 1 /\ e.a c2 = 1) \/ (e.a c0 = 1 /\ e.a c2 = 1) \/ (e.a c0 = 1 /\ e.a c1 = 1) := by
       have := ha_ge1 c0 hc0; have := ha_ge1 c1 hc1; have := ha_ge1 c2 hc2
       have := e.ha_le2 c0; have := e.ha_le2 c1; have := e.ha_le2 c2; omega
     rcases htwo_a1 with ⟨h1, h2⟩ | ⟨h0, h2⟩ | ⟨h0, h1⟩
     · exact base_match_two_30_all e R A hpq h01 h02 h12 (hReq_Cpq.trans hCpq_eq)
         (mfp hc0).2 (mfp hc1).2 (mfp hc2).2 hnotS hpq9.1 hpq9.2
         (hCpq_w8 c0 hc0).2 (hCpq_w8 c1 hc1).2 (hCpq_w8 c2 hc2).2
         (hav2_all c0 hc0 p ((mfp hc0).2 ▸ mis _ _)) (hav2_all c0 hc0 q ((mfp hc0).2 ▸ mim (mss _)))
         (hav3_of_a1 c1 hc1 h1).1 (hav3_of_a1 c1 hc1 h1).2 (hav3_of_a1 c2 hc2 h2).1 (hav3_of_a1 c2 hc2 h2).2
     · exact base_match_two_30_all e R A hpq h01.symm h12 h02
         (by rw [hReq_Cpq, hCpq_eq]; ext x; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩)
         (mfp hc1).2 (mfp hc0).2 (mfp hc2).2 hnotS hpq9.1 hpq9.2
         (hCpq_w8 c1 hc1).2 (hCpq_w8 c0 hc0).2 (hCpq_w8 c2 hc2).2
         (hav2_all c1 hc1 p ((mfp hc1).2 ▸ mis _ _)) (hav2_all c1 hc1 q ((mfp hc1).2 ▸ mim (mss _)))
         (hav3_of_a1 c0 hc0 h0).1 (hav3_of_a1 c0 hc0 h0).2 (hav3_of_a1 c2 hc2 h2).1 (hav3_of_a1 c2 hc2 h2).2
     · exact base_match_two_30_all e R A hpq h02.symm h12.symm h01
         (by rw [hReq_Cpq, hCpq_eq]; ext x; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩)
         (mfp hc2).2 (mfp hc0).2 (mfp hc1).2 hnotS hpq9.1 hpq9.2
         (hCpq_w8 c2 hc2).2 (hCpq_w8 c0 hc0).2 (hCpq_w8 c1 hc1).2
         (hav2_all c2 hc2 p ((mfp hc2).2 ▸ mis _ _)) (hav2_all c2 hc2 q ((mfp hc2).2 ▸ mim (mss _)))
         (hav3_of_a1 c0 hc0 h0).1 (hav3_of_a1 c0 hc0 h0).2 (hav3_of_a1 c1 hc1 h1).1 (hav3_of_a1 c1 hc1 h1).2
 obtain ⟨a, b, hab, hPReq⟩ := ce2p hPR2
 by_cases hlt : e.d2 b < e.d2 a
 · exact hmain a b hab hPReq (by omega) (fun h => by omega)
 · by_cases hgt : e.d2 a < e.d2 b
   · exact hmain b a hab.symm (by rw [hPReq, pair_comm]) (by omega) (fun h => by omega)
   · have heq : e.d2 a = e.d2 b := by omega
     by_cases hdeg : (R.filter fun c => b ∈ A c).card <= (R.filter fun c => a ∈ A c).card
     · exact hmain a b hab hPReq (by omega) (fun _ => hdeg)
     · exact hmain b a hab.symm (by rw [hPReq, pair_comm]) (by omega) (fun _ => by omega)
end E19H2H1P3Top
namespace E19H2H1P3BranchA
open E19H2H1P3 E19H2H1P3Close E19H2H1P3Main E19H2H1P3Final E19H2H1P3Top
private lemma no_w6_all_t9 (e : P3Env) (T : (Finset (Fin 13))) (hsT : e.s ∈ T)
   (hLg2 : 2 <= (univ.filter fun c : Fin 7 => e.w c <= 4).card)
   (hall9 : ∀ v ∈ e.P, e.d2 v = 9)
   (A : Fin 7 -> (Finset (Fin 13)))
   (hAsub : ∀ c, A c ⊆ e.P)
   (hAav : ∀ c, ∀ v ∈ A c, 1 <= e.avail v c /\ e.w c <= 11)
   (hAdeg : ∀ v ∈ e.P, (univ.filter fun c : Fin 7 => v ∈ A c).card =
     (if v ∈ T then e.d2 v - 6 else e.d2 v - 5))
   (hAcap : ∀ c, (A c).card <= cap1 e c)
   (hAphi : ∀ v ∈ e.P, ∀ j1 j2 : Fin 7, j1 ≠ j2 ->
     v ∈ A j1 -> 1 <= e.avail v j2 -> e.w j2 <= 11 -> v ∉ A j2 -> (A j2).card + 1 <= cap1 e j2 ->
     2 * (A j1).card + 3 * e.avail v j2 <= 2 * ((A j2).card + 1) + 3 * e.avail v j1)
   (R : Finset (Fin 7)) (hstuck : ∀ c ∈ R, ¬ CanLastP3 e A R c)
   {c : Fin 7} (hcR : c ∈ R) (hw6 : e.w c = 6) : False := by
 have ⟨hR_basic, hsl0, _⟩ := branchA_wle8_sl_char e T hsT hLg2 A hAsub hAav hAdeg hAcap hAphi R hstuck
 dsimp only at hsl0
 have hcap_lg : ∀ k, e.w k <= 4 -> 3 <= cap1 e k := fun k h => by dsimp only [cap1]; rw [if_pos h]
 have hAphi' : ∀ u ∈ e.P, ∀ j1 j2 : Fin 7, j1 ≠ j2 -> u ∈ A j1 -> 1 <= e.avail u j2 -> u ∉ A j2 ->
     (A j2).card + 1 <= cap1 e j2 ->
     2 * (A j1).card + 3 * e.avail u j2 <= 2 * ((A j2).card + 1) + 3 * e.avail u j1 :=
   fun u huP j1 j2 hne hu1 hav2 hu2 hcap2 => by
     have hw11 : e.w j2 <= 11 := by
       by_contra hgt'; dsimp only [cap1] at hcap2; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hcap2; omega
     exact hAphi u huP j1 j2 hne hu1 hav2 hw11 hu2 hcap2
 have hnotS : ∀ v ∈ A c, v ∉ e.S c := fun v hv hS => by
   have h0 : e.avail v c = 0 := by
     rw [P3Env.avail, card_eq_zero, eq_empty_iff_forall_notMem]
     intro x hx; exact dl_p (mfp hx).2 (mfp (mfp hx).1).2.2 hS
   have := (hAav c v hv).1; omega
 have hav_gt_deg : ∀ v ∈ A c, (R.filter fun x => v ∈ A x).card < e.avail v c := fun v hv => by
   by_contra hle
   have hvP := hAsub c hv
   have hter : ((R.erase c).filter fun x => v ∈ A x).card = (R.filter fun x => v ∈ A x).card - 1 := by
     have h1 : (R.erase c).filter (fun x => v ∈ A x) = (R.filter fun x => v ∈ A x).erase c := by
       ext x; simp [mem_filter, mem_erase, and_assoc]
     rw [h1, ceom (mfr ⟨hcR, hv⟩)]
   have hpos : 1 <= (R.filter fun x => v ∈ A x).card := cp_r ⟨c, mfr ⟨hcR, hv⟩⟩
   have hlg := tight_uses_all_light e T hsT A (cap1 e) hcap_lg hAsub (fun c' u hu => (hAav c' u hu).1)
     hAdeg hAphi' R hstuck hcR hv (by rw [hter]; omega)
   have hbd := deg_R_bound_of_all_light e T A hAdeg R (fun x hx => (hR_basic x hx).1) hvP hlg
   dsimp only at hbd
   have ⟨hn3, hn4, _⟩ := n3L_n4L_props e v
   have h9 := hall9 v hvP
   have h6b := (av_lb_full e v c (hnotS v hv)).1 hw6
   rcases e.htypes v hvP with ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨h4,h3,_⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩
   · omega
   · omega
   · split_ifs at hbd <;> omega
   · omega
   · omega
 obtain ⟨v0, hv0⟩ := (hR_basic c hcR).2.2.1
 have hle2 := (hR_basic c hcR).2.2.2
 have hpos : 1 <= (A c).card := cp_r ⟨v0, hv0⟩
 rcases (by omega : (A c).card = 1 \/ (A c).card = 2) with h1 | h2
 · have hAeq : A c = {v0} := (eoscl (ssir hv0) (by rw [csing, h1])).symm
   have := stuck_single_char e A R hcR (hstuck c hcR) hAeq
   have := hav_gt_deg v0 hv0; omega
 · obtain ⟨v1, hv1⟩ := cp_p (by rw [ceom hv0, h2]; omega : 0 < ((A c).erase v0).card)
   have h01 : v0 ≠ v1 := (memp hv1).1.symm; have hv1A := mme hv1
   have hAeq : A c = {v0, v1} := (eoscl (isub hv0 (ssir hv1A)) (by rw [cpair h01, h2])).symm
   have h0 := hav_gt_deg v0 hv0; have h1 := hav_gt_deg v1 hv1A
   rcases stuck_pair_char e A R hcR (hstuck c hcR) h01 hAeq with h | h | ⟨h, _⟩ <;> omega
lemma stuck_single_w9_t9 (e : P3Env) (T : (Finset (Fin 13))) (_hsT : e.s ∈ T)
   (hLg2 : 2 <= (univ.filter fun c : Fin 7 => e.w c <= 4).card)
   (A : Fin 7 -> (Finset (Fin 13)))
   (hAdeg : ∀ v ∈ e.P, (univ.filter fun c : Fin 7 => v ∈ A c).card =
     (if v ∈ T then e.d2 v - 6 else e.d2 v - 5))
   (R : Finset (Fin 7)) (hR_nolg : ∀ c ∈ R, 6 <= e.w c)
   {c : Fin 7} (hcR : c ∈ R) (hstuck : ¬ CanLastP3 e A R c)
   {v : Fin 13} (hvP : v ∈ e.P) (hAc : A c = {v}) (hvS : v ∉ e.S c) (hav1 : 1 <= e.avail v c)
   (hv_lg : ∀ k : Fin 7, e.w k <= 4 -> v ∉ e.S k -> v ∈ A k)
   (hv9 : e.d2 v = 9) (hw9 : e.w c = 9) :
   (univ.filter fun cL : Fin 7 => v ∈ e.S cL /\ e.w cL = 4).card = 0 /\
   (R.filter fun x => v ∈ A x).card = 2 /\ e.avail v c = 1 := by
 have hst := stuck_single_char e A R hcR hstuck hAc
 have hdeg := deg_R_bound_of_all_light e T A hAdeg R hR_nolg hvP hv_lg
 have ⟨hn3, hn4, _⟩ := n3L_n4L_props e v
 have hlb9 := (av_lb_full e v c hvS).2.2.2 (by omega)
 rcases e.htypes v hvP with ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨h4,h3,_⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩
 · omega
 · omega
 · split_ifs at hdeg <;> exact ⟨by omega, by omega, by omega⟩
 · omega
 · omega
set_option maxHeartbeats 1200000 in
private lemma branchA_PR3_T1 (e : P3Env) (T : (Finset (Fin 13))) (hsT : e.s ∈ T)
   (hTeq : T = {e.s}) (hall9 : ∀ v ∈ e.P, e.d2 v = 9)
   (hLg2 : 2 <= (univ.filter fun c : Fin 7 => e.w c <= 4).card)
   (A : Fin 7 -> (Finset (Fin 13)))
   (hAsub : ∀ c, A c ⊆ e.P)
   (hAav : ∀ c, ∀ v ∈ A c, 1 <= e.avail v c /\ e.w c <= 11)
   (hAdeg : ∀ v ∈ e.P, (univ.filter fun c : Fin 7 => v ∈ A c).card =
     (if v ∈ T then e.d2 v - 6 else e.d2 v - 5))
   (hAcap : ∀ c, (A c).card <= cap1 e c)
   (hAphi : ∀ v ∈ e.P, ∀ j1 j2 : Fin 7, j1 ≠ j2 ->
     v ∈ A j1 -> 1 <= e.avail v j2 -> e.w j2 <= 11 -> v ∉ A j2 -> (A j2).card + 1 <= cap1 e j2 ->
     2 * (A j1).card + 3 * e.avail v j2 <= 2 * ((A j2).card + 1) + 3 * e.avail v j1)
   (R : Finset (Fin 7)) (hstuck : ∀ c ∈ R, ¬ CanLastP3 e A R c)
   (hPReq : R.biUnion A = e.P) (hP3 : e.P.card = 3) :
   ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
     (∀ c, N_base c ⊆ e.L.filter fun x => x.card = 2) /\
     (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
     (∀ c, ∀ x ∈ N_base c, Disjoint x (e.S c)) /\
     (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
     (∀ c, c ∉ R -> N_base c = ∅) /\
     (∀ c ∈ R, ∀ v ∈ A c, ∃ x ∈ N_base c, v ∈ x) := by
 have ⟨hR_basic, hsl0, hT_sl1⟩ := branchA_wle8_sl_char e T hsT hLg2 A hAsub hAav hAdeg hAcap hAphi R hstuck
 dsimp only at hsl0 hT_sl1
 have hcap_lg : ∀ k, e.w k <= 4 -> 3 <= cap1 e k := fun k h => by dsimp only [cap1]; rw [if_pos h]
 have hAphi' : ∀ u ∈ e.P, ∀ j1 j2 : Fin 7, j1 ≠ j2 -> u ∈ A j1 -> 1 <= e.avail u j2 -> u ∉ A j2 ->
     (A j2).card + 1 <= cap1 e j2 ->
     2 * (A j1).card + 3 * e.avail u j2 <= 2 * ((A j2).card + 1) + 3 * e.avail u j1 :=
   fun u huP j1 j2 hne hu1 hav2 hu2 hcap2 => by
     have hw11 : e.w j2 <= 11 := by
       by_contra hgt'; dsimp only [cap1] at hcap2; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hcap2; omega
     exact hAphi u huP j1 j2 hne hu1 hav2 hw11 hu2 hcap2
 have hnotS : ∀ c ∈ R, ∀ u ∈ A c, u ∉ e.S c := fun c _ u hu hS => by
   have h0 : e.avail u c = 0 := by
     rw [P3Env.avail, card_eq_zero, eq_empty_iff_forall_notMem]
     intro x hx; exact dl_p (mfp hx).2 (mfp (mfp hx).1).2.2 hS
   have := (hAav c u hu).1; omega
 have hno6 : ∀ c ∈ R, e.w c ≠ 6 := fun c hc hw6 =>
   no_w6_all_t9 e T hsT hLg2 hall9 A hAsub hAav hAdeg hAcap hAphi R hstuck hc hw6
 have hall_lg_of_le : ∀ c ∈ R, ∀ v ∈ A c, e.avail v c <= (R.filter fun x => v ∈ A x).card ->
     ∀ k : Fin 7, e.w k <= 4 -> v ∉ e.S k -> v ∈ A k := fun c hcR v hv hle => by
   have hter : ((R.erase c).filter fun x => v ∈ A x).card = (R.filter fun x => v ∈ A x).card - 1 := by
     have h1 : (R.erase c).filter (fun x => v ∈ A x) = (R.filter fun x => v ∈ A x).erase c := by
       ext x; simp [mem_filter, mem_erase, and_assoc]
     rw [h1, ceom (mfr ⟨hcR, hv⟩)]
   have hpos : 1 <= (R.filter fun x => v ∈ A x).card := cp_r ⟨c, mfr ⟨hcR, hv⟩⟩
   exact tight_uses_all_light e T hsT A (cap1 e) hcap_lg hAsub (fun c' u hu => (hAav c' u hu).1)
     hAdeg hAphi' R hstuck hcR hv (by rw [hter]; omega)
 have hM3_le1_of_lg2 : (univ.filter fun c : Fin 7 => e.w c <= 4).card = 2 ->
     (univ.filter fun c : Fin 7 => 3 <= e.m c).card <= 1 := fun h2 => by have := m3_add_one_le_lg e; omega
 have ht9_av2 : ∀ c ∈ R, ∀ v ∈ A c, e.w c <= 8 -> 2 <= e.avail v c := fun c hcR v hv hw8 => by
   have hvP := hAsub c hv; have h9 := hall9 v hvP
   have ⟨h6b, h7b, h8b, _⟩ := av_lb_full e v c (hnotS c hcR v hv)
   have h6 := (hR_basic c hcR).1
   have h4 : e.d4 v = 1 := by rcases e.htypes v hvP with ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨h4,_,_⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ <;> [omega; omega; exact h4; omega; omega]
   rcases (by omega : e.w c = 6 \/ e.w c = 7 \/ e.w c = 8) with hw | hw | hw
   · have := h6b hw; omega
   · have := h7b hw; omega
   · have := h8b hw; simp only [h4, le_refl, ↓reduceIte] at this; omega
 have h2v_w8 : ∀ c ∈ R, e.s ∈ A c -> (A c).card = 2 ->
     e.w c = 8 /\ (univ.filter fun x : Fin 7 => e.w x <= 4).card = 2 /\
     (∃ cL : Fin 7, e.w cL = 4 /\ e.a cL = 1) := fun c hcR hsA h2 => by
   have hw8 : e.w c <= 8 := by
     by_contra hgt; have hcap := hAcap c; dsimp only [cap1] at hcap
     rw [if_neg (by omega), if_neg (by omega)] at hcap; split_ifs at hcap <;> omega
   obtain ⟨u, hu⟩ := cp_p (by rw [ceom hsA, h2]; omega : 0 < ((A c).erase e.s).card)
   have hsu : e.s ≠ u := (memp hu).1.symm; have huA := mme hu
   have hAeq : A c = {e.s, u} := (eoscl (isub hsA (ssir huA)) (by rw [cpair hsu, h2])).symm
   rcases stuck_pair_char e A R hcR (hstuck c hcR) hsu hAeq with h | h | ⟨h, _⟩
   · exact absurd hsT (hsl0 c hcR e.s hsA hw8 h).2.1
   · have hu_i := hsl0 c hcR u huA hw8 h
     obtain ⟨cL, hcL⟩ := cp_p (by rw [hu_i.2.2.2.1]; omega : 0 < (univ.filter fun cL : Fin 7 => u ∈ e.S cL /\ e.w cL = 4).card)
     have haL : e.a cL = 1 := by have := e.hw_eq cL; have := e.ha_le2 cL; have := (mfp hcL).2.2; omega
     exact ⟨hu_i.2.2.2.2.2.1, hu_i.2.2.1, ⟨cL, (mfp hcL).2.2, haL⟩⟩
   · have hs_i := hT_sl1 c hcR e.s hsA hsT hw8 h
     have hn4 : (univ.filter fun cL : Fin 7 => e.s ∈ e.S cL /\ e.w cL = 4).card = 1 := by
       have := hall9 e.s e.hsP; rcases hs_i.2.2.2.2 with ⟨h10, _⟩ | ⟨_, h1⟩; omega; exact h1
     obtain ⟨cL, hcL⟩ := cp_p (by rw [hn4]; omega : 0 < (univ.filter fun cL : Fin 7 => e.s ∈ e.S cL /\ e.w cL = 4).card)
     have haL : e.a cL = 1 := by have := e.hw_eq cL; have := e.ha_le2 cL; have := (mfp hcL).2.2; omega
     exact ⟨hs_i.2.1, hs_i.1, ⟨cL, (mfp hcL).2.2, haL⟩⟩
 have hs_all2 : ∀ c ∈ R, e.s ∈ A c -> (A c).card = 2 := fun c hcR hsA => by
   by_contra hne2
   have hle2 := (hR_basic c hcR).2.2.2; have hpos : 1 <= (A c).card := cp_r ⟨e.s, hsA⟩
   have h1 : (A c).card = 1 := by omega
   have hAeq : A c = {e.s} := (eoscl (ssir hsA) (by rw [csing, h1])).symm
   have hst := stuck_single_char e A R hcR (hstuck c hcR) hAeq
   have hlg := hall_lg_of_le c hcR e.s hsA (by omega)
   have hbd := deg_R_bound_of_all_light e T A hAdeg R (fun x hx => (hR_basic x hx).1) e.hsP hlg
   dsimp only at hbd; rw [if_pos hsT, hall9 e.s e.hsP] at hbd
   have ⟨hn3s, hn4s, _⟩ := n3L_n4L_props e e.s
   have hst_t : e.d4 e.s = 1 /\ e.d3 e.s = 0 := by
     have := hall9 e.s e.hsP; rcases e.htypes e.s e.hsP with ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨h4,h3,_⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ <;> [omega; omega; exact ⟨h4,h3⟩; omega; omega]
   have hav1 := (hAav c e.s hsA).1
   have hdegs2 : (R.filter fun x => e.s ∈ A x).card = 2 /\
       (univ.filter fun x : Fin 7 => e.w x <= 4).card = 2 /\
       (univ.filter fun cL : Fin 7 => e.s ∈ e.S cL /\ e.w cL = 4).card = 1 /\
       e.avail e.s c = 1 := by omega
   have hw9 : 9 <= e.w c := by
     by_contra hlt; have := ht9_av2 c hcR e.s hsA (by omega); omega
   have hw11 : e.w c = 11 := by
     have hlb := (av_lb_full e e.s c (hnotS c hcR e.s hsA)).2.2.2 hw9
     have := (hR_basic c hcR).2.1; have := hall9 e.s e.hsP; omega
   obtain ⟨c', hc'⟩ := cp_p (by rw [ceom (mfr ⟨hcR, hsA⟩), hdegs2.1]; omega : 0 < ((R.filter fun x => e.s ∈ A x).erase c).card)
   have hcc' : c ≠ c' := (memp hc').1.symm
   have hc'R := (mfp (mme hc')).1; have hs' := (mfp (mme hc')).2
   have hM3_le1 := hM3_le1_of_lg2 hdegs2.2.1
   have hw'8 : e.w c' <= 8 := by
     by_contra hgt
     have hsub : ({c, c'} : Finset (Fin 7)) ⊆ univ.filter fun x : Fin 7 => 3 <= e.m x :=
       isub (mfr ⟨mem_univ c, (m_equivs (e.ha_le2 c) (e.hw_eq c) (e.hw_ge3 c)).2.2.2.2.1.mpr hw9⟩)
         (ssir (mfr ⟨mem_univ c', (m_equivs (e.ha_le2 c') (e.hw_eq c') (e.hw_ge3 c')).2.2.2.2.1.mpr (by omega)⟩))
     have := clc hsub; rw [cpair hcc'] at this; omega
   have hc'2 : (A c').card = 2 := by
     have hle := (hR_basic c' hc'R).2.2.2; have hpos' : 1 <= (A c').card := cp_r ⟨e.s, hs'⟩
     by_contra hne
     have hAeq' : A c' = {e.s} := (eoscl (ssir hs') (by rw [csing]; omega)).symm
     have := stuck_single_char e A R hc'R (hstuck c' hc'R) hAeq'
     have := ht9_av2 c' hc'R e.s hs' hw'8; omega
   have hw'eq8 := (h2v_w8 c' hc'R hs' hc'2).1
   obtain ⟨cL, hcL⟩ := cp_p (by rw [hdegs2.2.2.1]; omega : 0 < (univ.filter fun cL : Fin 7 => e.s ∈ e.S cL /\ e.w cL = 4).card)
   have ha_sum5 : ∑ x ∈ ({c, c', cL} : Finset (Fin 7)), e.a x = 5 := by
     have hcL1 : c ≠ cL := fun h => by subst h; have := (mfp hcL).2.2; omega
     have hcL2 : c' ≠ cL := fun h => by subst h; have := (mfp hcL).2.2; omega
     rw [sum_insert (by simp [hcc', hcL1]), sum_pair hcL2]
     have := e.hw_eq c; have := e.ha_le2 c; have := e.hw_eq c'; have := e.ha_le2 c'
     have := e.hw_eq cL; have := e.ha_le2 cL; have := (mfp hcL).2.2; omega
   obtain ⟨z, hz⟩ := cp_p (by
     have h1 := card_sdiff_add_card_eq_card (hAsub c'); rw [hP3, hc'2] at h1; omega : 0 < (e.P \ A c').card)
   have hzP := (msdp hz).1; have hzNot := (msdp hz).2
   have hzs : z ≠ e.s := fun h => hzNot (h ▸ hs')
   obtain ⟨cz, hczR, hzz⟩ := mbup (hPReq.symm ▸ hzP)
   have hcz_not : cz ∉ ({c, c', cL} : Finset (Fin 7)) := by
     simp only [mem_insert, mem_singleton, not_or]
     refine ⟨fun h => by subst h; rw [hAeq] at hzz; exact hzs (msmp hzz),
       fun h => by subst h; exact hzNot hzz,
       fun h => by subst h; have := (hR_basic cz hczR).1; have := (mfp hcL).2.2; omega⟩
   rcases w_eq_6_or_9_of_a_full e ha_sum5 hcz_not (hR_basic cz hczR).1 (hR_basic cz hczR).2.1 with h6 | h9
   · exact hno6 cz hczR h6
   · have hcz_ne : c ≠ cz := fun h => hcz_not (h ▸ mis _ _)
     have hsub : ({c, cz} : Finset (Fin 7)) ⊆ univ.filter fun x : Fin 7 => 3 <= e.m x :=
       isub (mfr ⟨mem_univ c, (m_equivs (e.ha_le2 c) (e.hw_eq c) (e.hw_ge3 c)).2.2.2.2.1.mpr hw9⟩)
         (ssir (mfr ⟨mem_univ cz, (m_equivs (e.ha_le2 cz) (e.hw_eq cz) (e.hw_ge3 cz)).2.2.2.2.1.mpr (by omega)⟩))
     have := clc hsub; rw [cpair hcz_ne] at this; omega
 have hsP : e.s ∈ e.P := e.hsP
 have hRs_pos : 1 <= (R.filter fun c => e.s ∈ A c).card := by
   obtain ⟨c, hcR, hsA⟩ := mbup (hPReq.symm ▸ hsP); exact cp_r ⟨c, mfr ⟨hcR, hsA⟩⟩
 have hRs_le2 : (R.filter fun c => e.s ∈ A c).card <= 2 := by
   have hsub : (R.filter fun c => e.s ∈ A c) ⊆ univ.filter fun c : Fin 7 => e.w c = 8 := fun c hc =>
     mfr ⟨mem_univ c, (h2v_w8 c (mfp hc).1 (mfp hc).2 (hs_all2 c (mfp hc).1 (mfp hc).2)).1⟩
   exact (clc hsub).trans (w8_card_le2 e)
 have hdegs1 : (R.filter fun c => e.s ∈ A c).card = 1 := by
   by_contra hne1
   have hdegs2 : (R.filter fun c => e.s ∈ A c).card = 2 := by omega
   obtain ⟨c1, c1', h11', hRseq⟩ := ce2p hdegs2
   have hc1 : c1 ∈ R.filter fun c => e.s ∈ A c := hRseq ▸ mis _ _
   have hc1' : c1' ∈ R.filter fun c => e.s ∈ A c := hRseq ▸ mim (mss _)
   have ⟨hw1_8, hLg_eq2, ⟨cL, hwL4, haL1⟩⟩ := h2v_w8 c1 (mfp hc1).1 (mfp hc1).2 (hs_all2 c1 (mfp hc1).1 (mfp hc1).2)
   have hw1'_8 := (h2v_w8 c1' (mfp hc1').1 (mfp hc1').2 (hs_all2 c1' (mfp hc1').1 (mfp hc1').2)).1
   have hM3_le1 := hM3_le1_of_lg2 hLg_eq2
   have ha_sum5 : ∑ x ∈ ({c1, c1', cL} : Finset (Fin 7)), e.a x = 5 := by
     have h1L : c1 ≠ cL := fun h => by subst h; omega
     have h1'L : c1' ≠ cL := fun h => by subst h; omega
     rw [sum_insert (by simp [h11', h1L]), sum_pair h1'L]
     have := e.hw_eq c1; have := e.ha_le2 c1; have := e.hw_eq c1'; have := e.ha_le2 c1'; omega
   have hrest_w9 : ∀ c ∈ R, c ≠ c1 -> c ≠ c1' -> e.w c = 9 := fun c hcR h1 h2 => by
     have hnot : c ∉ ({c1, c1', cL} : Finset (Fin 7)) := by
       simp only [mem_insert, mem_singleton, not_or]
       exact ⟨h1, h2, fun h => by subst h; have := (hR_basic c hcR).1; omega⟩
     rcases w_eq_6_or_9_of_a_full e ha_sum5 hnot (hR_basic c hcR).1 (hR_basic c hcR).2.1 with h6 | h9
     · exact absurd h6 (hno6 c hcR)
     · exact h9
   have hrest_le1 : (R \ ({c1, c1'} : Finset (Fin 7))).card <= 1 := by
     have hsub : R \ ({c1, c1'} : Finset (Fin 7)) ⊆ univ.filter fun c : Fin 7 => 3 <= e.m c := fun c hc => by
       have hcR := (msdp hc).1; have hn := (msdp hc).2
       have hw9 := hrest_w9 c hcR (fun h => hn (h ▸ mis _ _)) (fun h => hn (h ▸ mim (mss _)))
       exact mfr ⟨mem_univ c, (m_equivs (e.ha_le2 c) (e.hw_eq c) (e.hw_ge3 c)).2.2.2.2.1.mpr (by omega)⟩
     exact (clc hsub).trans hM3_le1
   obtain ⟨y1, hy1⟩ := cp_p (by rw [ceom hsP, hP3]; omega : 0 < (e.P.erase e.s).card)
   obtain ⟨y2, hy2⟩ := cp_p (by rw [ceom hy1, ceom hsP, hP3]; omega : 0 < ((e.P.erase e.s).erase y1).card)
   have hsy1 : e.s ≠ y1 := (memp hy1).1.symm; have hy1P := mme hy1
   have hy12 : y1 ≠ y2 := (memp hy2).1.symm; have hy2P := mme (mme hy2)
   have hsy2 : e.s ≠ y2 := (memp (mme hy2)).1.symm
   have hPeq : e.P = {e.s, y1, y2} := (eoscl (isub e.hsP (isub hy1P (ssir hy2P)))
     (by rw [cinm (by simp [hsy1, hsy2]), cpair hy12]; exact hP3.le)).symm
   have hex_deg1 : ∃ u ∈ ({y1, y2} : (Finset (Fin 13))), (R.filter fun c => u ∈ A c).card = 1 := by
     have hy1_pos : 1 <= (R.filter fun c => y1 ∈ A c).card := by
       obtain ⟨c, hcR, h⟩ := mbup (hPReq.symm ▸ hy1P); exact cp_r ⟨c, mfr ⟨hcR, h⟩⟩
     have hy2_pos : 1 <= (R.filter fun c => y2 ∈ A c).card := by
       obtain ⟨c, hcR, h⟩ := mbup (hPReq.symm ▸ hy2P); exact cp_r ⟨c, mfr ⟨hcR, h⟩⟩
     by_cases h1 : (R.filter fun c => y1 ∈ A c).card = 1
     · exact ⟨y1, mis _ _, h1⟩
     · by_cases h2 : (R.filter fun c => y2 ∈ A c).card = 1
       · exact ⟨y2, mim (mss _), h2⟩
       · exfalso
         have hsum_le3 : ∑ c ∈ R, ((A c).erase e.s).card <= 3 := by
           have h12sub : ({c1, c1'} : Finset (Fin 7)) ⊆ R := isub (mfp hc1).1 (ssir (mfp hc1').1)
           have hsp := (sdiff_union_of_subset h12sub).symm
           conv_lhs => rw [hsp, sum_union sdiff_disjoint, sum_pair h11']
           have ha1 : ((A c1).erase e.s).card = 1 := by rw [ceom (mfp hc1).2, hs_all2 c1 (mfp hc1).1 (mfp hc1).2]
           have ha2 : ((A c1').erase e.s).card = 1 := by rw [ceom (mfp hc1').2, hs_all2 c1' (mfp hc1').1 (mfp hc1').2]
           have ha3 : ∑ c ∈ R \ ({c1, c1'} : Finset (Fin 7)), ((A c).erase e.s).card <= (R \ ({c1, c1'} : Finset (Fin 7))).card := by
             calc ∑ c ∈ R \ ({c1, c1'} : Finset (Fin 7)), ((A c).erase e.s).card
                 <= ∑ _c ∈ R \ ({c1, c1'} : Finset (Fin 7)), 1 := sls fun c hc => by
                   have hcR := (msdp hc).1; have hn := (msdp hc).2
                   have hw9 := hrest_w9 c hcR (fun h => hn (h ▸ mis _ _)) (fun h => hn (h ▸ mim (mss _)))
                   have hcap := hAcap c; dsimp only [cap1] at hcap; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)] at hcap
                   exact (clc (esub _ _)).trans hcap
               _ = _ := by simp
           omega
         have hsum_ge4 : 4 <= ∑ c ∈ R, ((A c).erase e.s).card := by
           have hbi : ∑ c ∈ R, ((A c).erase e.s).card = (R.filter fun c => y1 ∈ A c).card + (R.filter fun c => y2 ∈ A c).card := by
             have h1' : ∀ c ∈ R, ((A c).erase e.s).card = (if y1 ∈ A c then 1 else 0) + (if y2 ∈ A c then 1 else 0) := fun c _ => by
               have hsub : (A c).erase e.s ⊆ ({y1, y2} : (Finset (Fin 13))) := fun x hx => by
                 have hxP := hAsub c (mme hx); rw [hPeq] at hxP
                 rcases mimp hxP with h | h; exact absurd h (memp hx).1; exact h
               have heq : (A c).erase e.s = ((A c).erase e.s ∩ {y1}) ∪ ((A c).erase e.s ∩ {y2}) := by
                 ext x; simp only [mem_union, mem_inter, mem_singleton]; constructor
                 · intro hx; rcases mimp (hsub hx) with rfl | h; exact Or.inl ⟨hx, rfl⟩; exact Or.inr ⟨hx, msmp h⟩
                 · rintro (⟨hx,_⟩ | ⟨hx,_⟩) <;> exact hx
               have hdj : Disjoint ((A c).erase e.s ∩ {y1}) ((A c).erase e.s ∩ {y2}) :=
                 dlp fun x hx1 hx2 => hy12 ((msmp (minp hx1).2).symm.trans (msmp (minp hx2).2))
               rw [heq, cuod hdj]
               have hcy1 : ((A c).erase e.s ∩ {y1}).card = if y1 ∈ A c then 1 else 0 := by
                 by_cases hm : y1 ∈ A c
                 · rw [if_pos hm]; have : (A c).erase e.s ∩ {y1} = {y1} := by ext x; simp [mem_erase, hm, hsy1.symm]
                   rw [this, csing]
                 · rw [if_neg hm]; rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro x hx; rw [msmp (minp hx).2] at hx; exact hm (mme (minp hx).1)
               have hcy2 : ((A c).erase e.s ∩ {y2}).card = if y2 ∈ A c then 1 else 0 := by
                 by_cases hm : y2 ∈ A c
                 · rw [if_pos hm]; have : (A c).erase e.s ∩ {y2} = {y2} := by ext x; simp [mem_erase, hm, hsy2.symm]
                   rw [this, csing]
                 · rw [if_neg hm]; rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro x hx; rw [msmp (minp hx).2] at hx; exact hm (mme (minp hx).1)
               rw [hcy1, hcy2]
             rw [sum_congr rfl h1', sum_add_distrib, sum_boole, sum_boole]; simp
           omega
         omega
   obtain ⟨u, hu12, hdegu1⟩ := hex_deg1
   obtain ⟨cu, hcu⟩ := cp_p (by rw [hdegu1]; omega : 0 < (R.filter fun c => u ∈ A c).card)
   have hcuR := (mfp hcu).1; have huA := (mfp hcu).2
   by_cases hcu_s : e.s ∈ A cu
   ·
     have hus : e.s ≠ u := by rcases mimp hu12 with rfl | h; exact hsy1; rw [msmp h]; exact hsy2
     have hAeq : A cu = {e.s, u} := (eoscl (isub hcu_s (ssir huA)) (by rw [cpair hus, hs_all2 cu hcuR hcu_s])).symm
     have hw8 := (h2v_w8 cu hcuR hcu_s (hs_all2 cu hcuR hcu_s)).1
     have hav_u := ht9_av2 cu hcuR u huA (by omega)
     have hav_s := ht9_av2 cu hcuR e.s hcu_s (by omega)
     rcases stuck_pair_char e A R hcuR (hstuck cu hcuR) hus hAeq with h | h | ⟨_, h⟩ <;> omega
   ·
     have hcu_ne1 : cu ≠ c1 := fun h => hcu_s (h ▸ (mfp hc1).2)
     have hcu_ne2 : cu ≠ c1' := fun h => hcu_s (h ▸ (mfp hc1').2)
     have hw9 := hrest_w9 cu hcuR hcu_ne1 hcu_ne2
     have hcap := hAcap cu; dsimp only [cap1] at hcap; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)] at hcap
     have hAeq : A cu = {u} := (eoscl (ssir huA) (by rw [csing]; exact hcap)).symm
     have := stuck_single_char e A R hcuR (hstuck cu hcuR) hAeq
     have := (hAav cu u huA).1; omega
 obtain ⟨c1, hRseq⟩ := ce1p hdegs1
 have hc1 : c1 ∈ R.filter fun c => e.s ∈ A c := hRseq ▸ mss c1
 have hc1R := (mfp hc1).1; have hs1 := (mfp hc1).2
 have hc1_2 := hs_all2 c1 hc1R hs1
 obtain ⟨y1, hy1⟩ := cp_p (by rw [ceom hs1, hc1_2]; omega : 0 < ((A c1).erase e.s).card)
 have hsy1 : e.s ≠ y1 := (memp hy1).1.symm; have hy1_A1 := mme hy1; have hy1P := hAsub c1 hy1_A1
 have hAc1 : A c1 = {e.s, y1} := (eoscl (isub hs1 (ssir hy1_A1)) (by rw [cpair hsy1, hc1_2])).symm
 obtain ⟨y2, hy2⟩ := cp_p (by
   have h1 : y1 ∈ e.P.erase e.s := memr ⟨hsy1.symm, hy1P⟩
   rw [ceom h1, ceom hsP, hP3]; omega : 0 < ((e.P.erase e.s).erase y1).card)
 have hy12 : y1 ≠ y2 := (memp hy2).1.symm
 have hy2P := mme (mme hy2)
 have hsy2 : e.s ≠ y2 := (memp (mme hy2)).1.symm
 have hPeq : e.P = {e.s, y1, y2} := (eoscl (isub e.hsP (isub hy1P (ssir hy2P)))
   (by rw [cinm (by simp [hsy1, hsy2]), cpair hy12]; exact hP3.le)).symm
 have hs_only1 : ∀ c ∈ R, c ≠ c1 -> e.s ∉ A c := fun c hcR hne hsA =>
   hne (msmp (hRseq ▸ mfr ⟨hcR, hsA⟩))
 have hw1_8 := (h2v_w8 c1 hc1R hs1 hc1_2).1
 have hav_s1 : 2 <= e.avail e.s c1 := ht9_av2 c1 hc1R e.s hs1 (by omega)
 have hy1_sl0 : e.avail y1 c1 <= (R.filter fun c => y1 ∈ A c).card - 1 := by
   rcases stuck_pair_char e A R hc1R (hstuck c1 hc1R) hsy1 hAc1 with h | h | ⟨h, _⟩ <;> omega
 have ⟨_, _, hLg_eq2, hn4y1, hdegy1_3, _, havy1_1⟩ := hsl0 c1 hc1R y1 hy1_A1 (by omega) hy1_sl0
 have hM3_le1 := hM3_le1_of_lg2 hLg_eq2
 obtain ⟨cL, hcL⟩ := cp_p (by rw [hn4y1]; omega : 0 < (univ.filter fun cL : Fin 7 => y1 ∈ e.S cL /\ e.w cL = 4).card)
 have hwL4 : e.w cL = 4 := (mfp hcL).2.2
 have haL1 : e.a cL = 1 := by have := e.hw_eq cL; have := e.ha_le2 cL; omega
 have ha1_2 : e.a c1 = 2 := by have := e.hw_eq c1; have := e.ha_le2 c1; omega
 have hRy1_er2 : ((R.filter fun c => y1 ∈ A c).erase c1).card = 2 := by
   rw [ceom (mfr ⟨hc1R, hy1_A1⟩), hdegy1_3]
 obtain ⟨c2, c3, hc23, hRy1_eq⟩ := ce2p hRy1_er2
 have hc2m : c2 ∈ (R.filter fun c => y1 ∈ A c).erase c1 := hRy1_eq ▸ mis _ _
 have hc3m : c3 ∈ (R.filter fun c => y1 ∈ A c).erase c1 := hRy1_eq ▸ mim (mss _)
 have hc12 : c1 ≠ c2 := (memp hc2m).1.symm; have hc13 : c1 ≠ c3 := (memp hc3m).1.symm
 have hc2R := (mfp (mme hc2m)).1; have hy1_2 := (mfp (mme hc2m)).2
 have hc3R := (mfp (mme hc3m)).1; have hy1_3 := (mfp (mme hc3m)).2
 have hA_sub12 : ∀ c ∈ R, c ≠ c1 -> A c ⊆ {y1, y2} := fun c hcR hne x hx => by
   have hxP := hAsub c hx; rw [hPeq] at hxP
   rcases mimp hxP with rfl | h; exact absurd hx (hs_only1 c hcR hne); exact h
 have hno_1v_y1 : ∀ (ca cb : Fin 7), ca ∈ R -> cb ∈ R -> ca ≠ c1 -> cb ≠ c1 -> ca ≠ cb ->
     y1 ∈ A ca -> y1 ∈ A cb -> A ca ≠ {y1} := fun ca cb hcaR hcbR h1a h1b hab hy1a hy1b hAca => by
   have hst := stuck_single_char e A R hcaR (hstuck ca hcaR) hAca
   have ⟨h6b, h7b, _, h9b⟩ := av_lb_full e y1 ca (hnotS ca hcaR y1 hy1a)
   have h6 := (hR_basic ca hcaR).1; have h11 := (hR_basic ca hcaR).2.1; have h9 := hall9 y1 hy1P
   have hwa : e.w ca = 8 \/ e.w ca = 10 \/ e.w ca = 11 := by
     by_cases hw8 : e.w ca <= 8
     · rcases (by omega : e.w ca = 6 \/ e.w ca = 7 \/ e.w ca = 8) with hw | hw | hw
       · have := h6b hw; omega
       · have := h7b hw; omega
       · exact Or.inl hw
     · have := h9b (by omega); omega
   have ha_sum_le5 : e.a c1 + e.a ca + e.a cb + e.a cL <= 5 := by
     have h1L : c1 ≠ cL := fun h => by subst h; omega
     have haL : ca ≠ cL := fun h => by subst h; omega
     have hbL : cb ≠ cL := fun h => by subst h; have := (hR_basic cb hcbR).1; omega
     have h1 : ∑ x ∈ ({c1, ca, cb, cL} : Finset (Fin 7)), e.a x <= ∑ x : Fin 7, e.a x :=
       sum_le_sum_of_subset_of_nonneg (suniv _) (fun _ _ _ => Nat.zero_le _)
     rw [e.hsum_a, sum_insert (by simp [h1a.symm, h1b.symm, h1L]), sum_insert (by simp [hab, haL]), sum_pair hbL] at h1
     omega
   rcases hwa with hw8 | hw10 | hw11
   · have haa : e.a ca = 2 := by have := e.hw_eq ca; have := e.ha_le2 ca; omega
     have hab0 : e.a cb = 0 := by omega
     have hwb : e.w cb = 6 \/ e.w cb = 9 := by have := e.hw_eq cb; have := (hR_basic cb hcbR).1; have := (hR_basic cb hcbR).2.1; omega
     rcases hwb with h6' | h9'
     · exact hno6 cb hcbR h6'
     · have hcap := hAcap cb; dsimp only [cap1] at hcap; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)] at hcap
       have hAcb : A cb = {y1} := (eoscl (ssir hy1b) (by rw [csing]; exact hcap)).symm
       have := stuck_single_char e A R hcbR (hstuck cb hcbR) hAcb
       have := (av_lb_full e y1 cb (hnotS cb hcbR y1 hy1b)).2.2.2 (by omega); omega
   ·
     have haa : e.a ca = 1 := by have := e.hw_eq ca; have := e.ha_le2 ca; omega
     have hwb8 : e.w cb <= 8 := by
       by_contra hgt
       have hsub : ({ca, cb} : Finset (Fin 7)) ⊆ univ.filter fun x : Fin 7 => 3 <= e.m x :=
         isub (mfr ⟨mem_univ ca, (m_equivs (e.ha_le2 ca) (e.hw_eq ca) (e.hw_ge3 ca)).2.2.2.2.1.mpr (by omega)⟩)
           (ssir (mfr ⟨mem_univ cb, (m_equivs (e.ha_le2 cb) (e.hw_eq cb) (e.hw_ge3 cb)).2.2.2.2.1.mpr (by omega)⟩))
       have := clc hsub; rw [cpair hab] at this; omega
     have hwb7 : e.w cb = 7 := by
       have := hno6 cb hcbR; have := e.hw_eq cb; have := (hR_basic cb hcbR).1; omega
     have hab1 : e.a cb = 1 := by have := e.hw_eq cb; have := e.ha_le2 cb; omega
     have hReq3 : R = {c1, ca, cb} := by
       refine (eoscl (isub hc1R (isub hcaR (ssir hcbR))) ?_).symm
       have hsub : R ⊆ {c1, ca, cb} := fun c hcR => by
         by_contra hnot
         have h1L : c1 ≠ cL := fun h => by subst h; omega
         have haL : ca ≠ cL := fun h => by subst h; omega
         have hbL : cb ≠ cL := fun h => by subst h; omega
         have hsum5 : ∑ x ∈ ({c1, ca, cb, cL} : Finset (Fin 7)), e.a x = 5 := by
           rw [sum_insert (by simp [h1a.symm, h1b.symm, h1L]), sum_insert (by simp [hab, haL]), sum_pair hbL]; omega
         have hc_not : c ∉ ({c1, ca, cb, cL} : Finset (Fin 7)) := by
           simp only [mem_insert, mem_singleton, not_or] at hnot ⊢
           exact ⟨hnot.1, hnot.2.1, hnot.2.2, fun h => by subst h; have := (hR_basic c hcR).1; omega⟩
         rcases w_eq_6_or_9_of_a_full e hsum5 hc_not (hR_basic c hcR).1 (hR_basic c hcR).2.1 with h6' | h9'
         · exact hno6 c hcR h6'
         · have hne : ca ≠ c := fun h => hnot (h ▸ mim (mis _ _))
           have hsubM : ({ca, c} : Finset (Fin 7)) ⊆ univ.filter fun x : Fin 7 => 3 <= e.m x :=
             isub (mfr ⟨mem_univ ca, (m_equivs (e.ha_le2 ca) (e.hw_eq ca) (e.hw_ge3 ca)).2.2.2.2.1.mpr (by omega)⟩)
               (ssir (mfr ⟨mem_univ c, (m_equivs (e.ha_le2 c) (e.hw_eq c) (e.hw_ge3 c)).2.2.2.2.1.mpr (by omega)⟩))
           have := clc hsubM; rw [cpair hne] at this; omega
       exact clc hsub
     have hy2_b : y2 ∈ A cb := by
       obtain ⟨c, hcR, hy2c⟩ := mbup (hPReq.symm ▸ hy2P)
       rw [hReq3] at hcR; rcases mimp hcR with rfl | h'
       · rw [hAc1] at hy2c; rcases mimp hy2c with h | h; exact absurd h.symm hsy2; exact absurd (msmp h).symm hy12
       · rcases mimp h' with rfl | h''
         · rw [hAca] at hy2c; exact absurd (msmp hy2c).symm hy12
         · rw [msmp h''] at hy2c; exact hy2c
     have hAcb : A cb = {y1, y2} := (eoscl (isub hy1b (ssir hy2_b))
       (by rw [cpair hy12]; exact (hR_basic cb hcbR).2.2.2)).symm
     have hdegy2_1 : (R.filter fun c => y2 ∈ A c).card = 1 := by
       have hsub : R.filter (fun c => y2 ∈ A c) = {cb} := by
         ext c; simp only [mem_filter, mem_singleton]; constructor
         · rintro ⟨hcR, hy2c⟩; rw [hReq3] at hcR
           rcases mimp hcR with rfl | h'
           · rw [hAc1] at hy2c; rcases mimp hy2c with h | h; exact absurd h.symm hsy2; exact absurd (msmp h).symm hy12
           · rcases mimp h' with rfl | h''
             · rw [hAca] at hy2c; exact absurd (msmp hy2c).symm hy12
             · exact msmp h''
         · rintro rfl; exact ⟨hcbR, hy2_b⟩
       rw [hsub, csing]
     have havy1_3 : 3 <= e.avail y1 cb := by
       have := (av_lb_full e y1 cb (hnotS cb hcbR y1 hy1b)).2.1 hwb7; omega
     have havy2_2 : 2 <= e.avail y2 cb := ht9_av2 cb hcbR y2 hy2_b (by omega)
     rcases stuck_pair_char e A R hcbR (hstuck cb hcbR) hy12 hAcb with h | h | ⟨_, h⟩ <;> omega
   · have haa : e.a ca = 2 := by have := e.hw_eq ca; have := e.ha_le2 ca; omega
     have hab0 : e.a cb = 0 := by omega
     have hwb : e.w cb = 6 \/ e.w cb = 9 := by have := e.hw_eq cb; have := (hR_basic cb hcbR).1; have := (hR_basic cb hcbR).2.1; omega
     rcases hwb with h6' | h9'
     · exact hno6 cb hcbR h6'
     · have hcap := hAcap cb; dsimp only [cap1] at hcap; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)] at hcap
       have hAcb : A cb = {y1} := (eoscl (ssir hy1b) (by rw [csing]; exact hcap)).symm
       have := stuck_single_char e A R hcbR (hstuck cb hcbR) hAcb
       have := (av_lb_full e y1 cb (hnotS cb hcbR y1 hy1b)).2.2.2 (by omega); omega
 have hAc2 : A c2 = {y1, y2} := by
   have hle := (hR_basic c2 hc2R).2.2.2; have hpos : 1 <= (A c2).card := cp_r ⟨y1, hy1_2⟩
   have h2 : (A c2).card = 2 := by
     by_contra hne
     have hA1 : A c2 = {y1} := (eoscl (ssir hy1_2) (by rw [csing]; omega)).symm
     exact hno_1v_y1 c2 c3 hc2R hc3R hc12.symm hc13.symm hc23 hy1_2 hy1_3 hA1
   exact eoscl (hA_sub12 c2 hc2R hc12.symm) (by rw [cpair hy12, h2])
 have hAc3 : A c3 = {y1, y2} := by
   have hle := (hR_basic c3 hc3R).2.2.2; have hpos : 1 <= (A c3).card := cp_r ⟨y1, hy1_3⟩
   have h2 : (A c3).card = 2 := by
     by_contra hne
     have hA1 : A c3 = {y1} := (eoscl (ssir hy1_3) (by rw [csing]; omega)).symm
     exact hno_1v_y1 c3 c2 hc3R hc2R hc13.symm hc12.symm hc23.symm hy1_3 hy1_2 hA1
   exact eoscl (hA_sub12 c3 hc3R hc13.symm) (by rw [cpair hy12, h2])
 have hw23_7 : e.w c2 = 7 /\ e.w c3 = 7 := by
   have hw2_8 : e.w c2 <= 8 := by
     by_contra hgt; have hcap := hAcap c2; dsimp only [cap1] at hcap
     rw [if_neg (by omega), if_neg (by omega)] at hcap; rw [hAc2, cpair hy12] at hcap; split_ifs at hcap <;> omega
   have hw3_8 : e.w c3 <= 8 := by
     by_contra hgt; have hcap := hAcap c3; dsimp only [cap1] at hcap
     rw [if_neg (by omega), if_neg (by omega)] at hcap; rw [hAc3, cpair hy12] at hcap; split_ifs at hcap <;> omega
   have h1L : c1 ≠ cL := fun h => by subst h; omega
   have h2L : c2 ≠ cL := fun h => by subst h; have := (hR_basic c2 hc2R).1; omega
   have h3L : c3 ≠ cL := fun h => by subst h; have := (hR_basic c3 hc3R).1; omega
   have hsum : e.a c1 + e.a c2 + e.a c3 + e.a cL <= 5 := by
     have h1 : ∑ x ∈ ({c1, c2, c3, cL} : Finset (Fin 7)), e.a x <= ∑ x : Fin 7, e.a x :=
       sum_le_sum_of_subset_of_nonneg (suniv _) (fun _ _ _ => Nat.zero_le _)
     rw [e.hsum_a, sum_insert (by simp [hc12, hc13, h1L]), sum_insert (by simp [hc23, h2L]), sum_pair h3L] at h1; omega
   have ha2 : 1 <= e.a c2 := by have := hno6 c2 hc2R; have := e.hw_eq c2; have := (hR_basic c2 hc2R).1; omega
   have ha3 : 1 <= e.a c3 := by have := hno6 c3 hc3R; have := e.hw_eq c3; have := (hR_basic c3 hc3R).1; omega
   have hw2 := e.hw_eq c2; have hw3 := e.hw_eq c3; have := (hR_basic c2 hc2R).1; have := (hR_basic c3 hc3R).1
   exact ⟨by omega, by omega⟩
 have hReq : R = {c1, c2, c3} := by
   refine (eoscl (isub hc1R (isub hc2R (ssir hc3R))) (clc fun c hcR => ?_)).symm
   by_contra hnot
   have h1L : c1 ≠ cL := fun h => by subst h; omega
   have h2L : c2 ≠ cL := fun h => by subst h; omega
   have h3L : c3 ≠ cL := fun h => by subst h; omega
   have hsum5 : ∑ x ∈ ({c1, c2, c3, cL} : Finset (Fin 7)), e.a x = 5 := by
     rw [sum_insert (by simp [hc12, hc13, h1L]), sum_insert (by simp [hc23, h2L]), sum_pair h3L]
     have := e.hw_eq c2; have := e.ha_le2 c2; have := e.hw_eq c3; have := e.ha_le2 c3; omega
   have hc_not : c ∉ ({c1, c2, c3, cL} : Finset (Fin 7)) := by
     simp only [mem_insert, mem_singleton, not_or] at hnot ⊢
     exact ⟨hnot.1, hnot.2.1, hnot.2.2, fun h => by subst h; have := (hR_basic c hcR).1; omega⟩
   rcases w_eq_6_or_9_of_a_full e hsum5 hc_not (hR_basic c hcR).1 (hR_basic c hcR).2.1 with h6 | h9
   · exact hno6 c hcR h6
   · have hcap := hAcap c; dsimp only [cap1] at hcap; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)] at hcap
     have hy1_not : y1 ∉ A c := fun hy1c => by
       have hmem : c ∈ (R.filter fun x => y1 ∈ A x).erase c1 := memr ⟨fun h => hnot (h ▸ mis _ _), mfr ⟨hcR, hy1c⟩⟩
       rw [hRy1_eq] at hmem; rcases mimp hmem with rfl | h'; exact hnot (mim (mis _ _))
       exact hnot (mim (mim h'))
     have hAc : A c = {y2} := by
       obtain ⟨v0, hv0⟩ := (hR_basic c hcR).2.2.1
       have hv2 : v0 = y2 := by
         rcases mimp (hA_sub12 c hcR (fun h => hnot (h ▸ mis _ _)) hv0) with rfl | h
         · exact absurd hv0 hy1_not
         · exact msmp h
       exact (eoscl (ssir (hv2 ▸ hv0)) (by rw [csing]; exact hcap)).symm
     have hy2_lg := hall_lg_of_le c hcR y2 (hAc ▸ mss y2)
       ((stuck_single_char e A R hcR (hstuck c hcR) hAc).trans (Nat.sub_le _ _))
     have hdeg2 := (stuck_single_w9_t9 e T hsT hLg2 A hAdeg R (fun x hx => (hR_basic x hx).1) hcR (hstuck c hcR)
       hy2P hAc (hnotS c hcR y2 (hAc ▸ mss y2)) (hAav c y2 (hAc ▸ mss y2)).1
       hy2_lg (hall9 y2 hy2P) h9).2.1
     have hsub3 : ({c2, c3, c} : Finset (Fin 7)) ⊆ R.filter fun x => y2 ∈ A x :=
       isub (mfr ⟨hc2R, hAc2 ▸ mim (mss _)⟩)
         (isub (mfr ⟨hc3R, hAc3 ▸ mim (mss _)⟩)
           (ssir (mfr ⟨hcR, hAc ▸ mss y2⟩)))
     have h3 : ({c2, c3, c} : Finset (Fin 7)).card = 3 := by
       simp only [mem_insert, mem_singleton, not_or] at hnot
       rw [cinm (by simp [hc23, Ne.symm hnot.2.1]), cpair (Ne.symm hnot.2.2)]
     have := clc hsub3; omega
 have hm1 : e.m c1 = 2 := by have := m_equivs (e.ha_le2 c1) (e.hw_eq c1) (e.hw_ge3 c1); dsimp only [P3Env.m]; omega
 have hm2 : e.m c2 = 2 := by have := m_equivs (e.ha_le2 c2) (e.hw_eq c2) (e.hw_ge3 c2); dsimp only [P3Env.m]; omega
 have hm3 : e.m c3 = 2 := by have := m_equivs (e.ha_le2 c3) (e.hw_eq c3) (e.hw_ge3 c3); dsimp only [P3Env.m]; omega
 have havy1_2 : 3 <= e.avail y1 c2 := by have := (av_lb_full e y1 c2 (hnotS c2 hc2R y1 hy1_2)).2.1 hw23_7.1; have := hall9 y1 hy1P; omega
 have havy1_3 : 3 <= e.avail y1 c3 := by have := (av_lb_full e y1 c3 (hnotS c3 hc3R y1 hy1_3)).2.1 hw23_7.2; have := hall9 y1 hy1P; omega
 exact base_match_three_t9_pr3 e R A hsy1 hsy2 hy12 hc12 hc13 hc23 hReq hAc1 hAc2 hAc3
   (hall9 y1 hy1P) (hall9 y2 hy2P) hm1 hm2 hm3 hnotS hav_s1 (by omega) havy1_2 havy1_3
   (ht9_av2 c2 hc2R y2 (hAc2 ▸ mim (mss _)) (by omega))
   (ht9_av2 c3 hc3R y2 (hAc3 ▸ mim (mss _)) (by omega))
set_option maxHeartbeats 600000 in
private lemma branchA_PR3_T2_false (e : P3Env) (T : (Finset (Fin 13))) (hTP : T ⊆ e.P) (hsT : e.s ∈ T)
   (y2 : Fin 13) (hy2P : y2 ∈ e.P) (hsy2 : e.s ≠ y2) (hTeq : T = {e.s, y2})
   (_hT_spec :
     (T = {e.s} /\ (∀ v ∈ e.P, v ≠ e.s -> 8 <= e.d2 v) /\ (e.P.card = 3 -> ∀ v ∈ e.P, e.d2 v = 9)) \/
     (∃ y2 ∈ e.P, e.s ≠ y2 /\ T = {e.s, y2} /\
       (e.d2 e.s = 7 \/ e.d2 y2 = 7 \/ (univ.filter fun u : Fin 13 => u ∉ e.P /\ e.d4 u = 0).card <= 1) /\
       (∀ u ∈ e.P, u ∉ T -> e.d2 u = 9 -> (∀ v ∈ e.P, e.d2 v ≠ 7) -> ∀ v ∈ e.P, 9 <= e.d2 v)))
   (hLg2 : 2 <= (univ.filter fun c : Fin 7 => e.w c <= 4).card)
   (A : Fin 7 -> (Finset (Fin 13)))
   (hAsub : ∀ c, A c ⊆ e.P)
   (hAav : ∀ c, ∀ v ∈ A c, 1 <= e.avail v c /\ e.w c <= 11)
   (hAdeg : ∀ v ∈ e.P, (univ.filter fun c : Fin 7 => v ∈ A c).card =
     (if v ∈ T then e.d2 v - 6 else e.d2 v - 5))
   (hAcap : ∀ c, (A c).card <= cap1 e c)
   (hAphi : ∀ v ∈ e.P, ∀ j1 j2 : Fin 7, j1 ≠ j2 ->
     v ∈ A j1 -> 1 <= e.avail v j2 -> e.w j2 <= 11 -> v ∉ A j2 -> (A j2).card + 1 <= cap1 e j2 ->
     2 * (A j1).card + 3 * e.avail v j2 <= 2 * ((A j2).card + 1) + 3 * e.avail v j1)
   (R : Finset (Fin 7)) (hstuck : ∀ c ∈ R, ¬ CanLastP3 e A R c)
   (hPReq : R.biUnion A = e.P) (hP3 : e.P.card = 3) : False := by
 have ⟨hR_basic, hsl0, hT_sl1⟩ := branchA_wle8_sl_char e T hsT hLg2 A hAsub hAav hAdeg hAcap hAphi R hstuck
 dsimp only at hsl0 hT_sl1
 have hcap_lg : ∀ k, e.w k <= 4 -> 3 <= cap1 e k := fun k h => by dsimp only [cap1]; rw [if_pos h]
 have hAphi' : ∀ u ∈ e.P, ∀ j1 j2 : Fin 7, j1 ≠ j2 -> u ∈ A j1 -> 1 <= e.avail u j2 -> u ∉ A j2 ->
     (A j2).card + 1 <= cap1 e j2 ->
     2 * (A j1).card + 3 * e.avail u j2 <= 2 * ((A j2).card + 1) + 3 * e.avail u j1 :=
   fun u huP j1 j2 hne hu1 hav2 hu2 hcap2 => by
     have hw11 : e.w j2 <= 11 := by
       by_contra hgt'; dsimp only [cap1] at hcap2; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hcap2; omega
     exact hAphi u huP j1 j2 hne hu1 hav2 hw11 hu2 hcap2
 have hnotS : ∀ c ∈ R, ∀ u ∈ A c, u ∉ e.S c := fun c _ u hu hS => by
   have h0 : e.avail u c = 0 := by
     rw [P3Env.avail, card_eq_zero, eq_empty_iff_forall_notMem]
     intro x hx; exact dl_p (mfp hx).2 (mfp (mfp hx).1).2.2 hS
   have := (hAav c u hu).1; omega
 have hall_lg_of_le : ∀ c ∈ R, ∀ v ∈ A c, e.avail v c <= (R.filter fun x => v ∈ A x).card ->
     ∀ k : Fin 7, e.w k <= 4 -> v ∉ e.S k -> v ∈ A k := fun c hcR v hv hle => by
   have hter : ((R.erase c).filter fun x => v ∈ A x).card = (R.filter fun x => v ∈ A x).card - 1 := by
     have h1 : (R.erase c).filter (fun x => v ∈ A x) = (R.filter fun x => v ∈ A x).erase c := by
       ext x; simp [mem_filter, mem_erase, and_assoc]
     rw [h1, ceom (mfr ⟨hcR, hv⟩)]
   have hpos : 1 <= (R.filter fun x => v ∈ A x).card := cp_r ⟨c, mfr ⟨hcR, hv⟩⟩
   exact tight_uses_all_light e T hsT A (cap1 e) hcap_lg hAsub (fun c' u hu => (hAav c' u hu).1)
     hAdeg hAphi' R hstuck hcR hv (by rw [hter]; omega)
 have hsP : e.s ∈ e.P := e.hsP
 have hy2T : y2 ∈ T := hTeq ▸ mim (mss _)
 obtain ⟨b, hb⟩ := cp_p (by
   have h1 : y2 ∈ e.P.erase e.s := memr ⟨hsy2.symm, hy2P⟩
   rw [ceom h1, ceom hsP, hP3]; omega : 0 < ((e.P.erase e.s).erase y2).card)
 have hy2b : y2 ≠ b := (memp hb).1.symm
 have hbP := mme (mme hb)
 have hsb : e.s ≠ b := (memp (mme hb)).1.symm
 have hb_notT : b ∉ T := by rw [hTeq]; simp [hsb.symm, hy2b.symm]
 have hPeq : e.P = {e.s, y2, b} := (eoscl (isub e.hsP (isub hy2P (ssir hbP)))
   (by rw [cinm (by simp [hsy2, hsb]), cpair hy2b]; exact hP3.le)).symm
 have hy2_le9 : e.d2 y2 <= 9 := by
   by_contra hgt; exact hsy2 (e.hs10 y2 hy2P (by change 10 <= e.d2 y2; omega)).symm
 have hb_le9 : e.d2 b <= 9 := by
   by_contra hgt; exact hsb (e.hs10 b hbP (by change 10 <= e.d2 b; omega)).symm
 have h2v_any : ∀ c ∈ R, (A c).card = 2 ->
     e.w c = 8 /\ (univ.filter fun x : Fin 7 => e.w x <= 4).card = 2 := fun c hcR h2 => by
   have hw8 : e.w c <= 8 := by
     by_contra hgt; have hcap := hAcap c; dsimp only [cap1] at hcap
     rw [if_neg (by omega), if_neg (by omega)] at hcap; split_ifs at hcap <;> omega
   obtain ⟨u, v, huv, hAeq⟩ := ce2p h2
   have huA : u ∈ A c := hAeq ▸ mis _ _; have hvA : v ∈ A c := hAeq ▸ mim (mss _)
   have honeT : u ∈ T \/ v ∈ T := by
     by_contra h; push Not at h
     have huP := hAsub c huA; have hvP := hAsub c hvA; rw [hPeq] at huP hvP
     have hub : u = b := by
       rcases mimp huP with rfl | h'; exact absurd hsT h.1
       rcases mimp h' with rfl | h''; exact absurd hy2T h.1; exact msmp h''
     have hvb : v = b := by
       rcases mimp hvP with rfl | h'; exact absurd hsT h.2
       rcases mimp h' with rfl | h''; exact absurd hy2T h.2; exact msmp h''
     exact huv (hub.trans hvb.symm)
   rcases stuck_pair_char e A R hcR (hstuck c hcR) huv hAeq with h | h | ⟨h1, h2'⟩
   · have hi := hsl0 c hcR u huA hw8 h; exact ⟨hi.2.2.2.2.2.1, hi.2.2.1⟩
   · have hi := hsl0 c hcR v hvA hw8 h; exact ⟨hi.2.2.2.2.2.1, hi.2.2.1⟩
   · rcases honeT with huT | hvT
     · have hi := hT_sl1 c hcR u huA huT hw8 h1; exact ⟨hi.2.1, hi.1⟩
     · have hi := hT_sl1 c hcR v hvA hvT hw8 h2'; exact ⟨hi.2.1, hi.1⟩
 have hno_sy2 : ∀ c ∈ R, A c ≠ {e.s, y2} := fun c hcR hAc => by
   have h2 : (A c).card = 2 := by rw [hAc, cpair hsy2]
   have ⟨hw8, hLg_eq2⟩ := h2v_any c hcR h2
   have hM3_le1 : (univ.filter fun x : Fin 7 => 3 <= e.m x).card <= 1 := by have := m3_add_one_le_lg e; omega
   have hboth_sl1 : e.avail e.s c <= (R.filter fun x => e.s ∈ A x).card /\
       e.avail y2 c <= (R.filter fun x => y2 ∈ A x).card := by
     rcases stuck_pair_char e A R hcR (hstuck c hcR) hsy2 hAc with h | h | ⟨h1, h2'⟩
     · exact absurd hsT (hsl0 c hcR e.s (hAc ▸ mis _ _) (by omega) h).2.1
     · exact absurd hy2T (hsl0 c hcR y2 (hAc ▸ mim (mss _)) (by omega) h).2.1
     · exact ⟨h1, h2'⟩
   have hs_i := hT_sl1 c hcR e.s (hAc ▸ mis _ _) hsT (by omega) hboth_sl1.1
   have hy2_i := hT_sl1 c hcR y2 (hAc ▸ mim (mss _)) hy2T (by omega) hboth_sl1.2
   have hy2_9_n4 : e.d2 y2 = 9 /\ (univ.filter fun cL : Fin 7 => y2 ∈ e.S cL /\ e.w cL = 4).card = 1 := by
     rcases hy2_i.2.2.2.2 with ⟨h10, _⟩ | h9; omega; exact h9
   obtain ⟨cL, hcL⟩ := cp_p (by rw [hy2_9_n4.2]; omega : 0 < (univ.filter fun cL : Fin 7 => y2 ∈ e.S cL /\ e.w cL = 4).card)
   have hwL4 : e.w cL = 4 := (mfp hcL).2.2
   have haL1 : e.a cL = 1 := by have := e.hw_eq cL; have := e.ha_le2 cL; omega
   have hac2 : e.a c = 2 := by have := e.hw_eq c; have := e.ha_le2 c; omega
   let Rb := R.filter fun x => b ∈ A x
   have hRb_ne : Rb.Nonempty := by obtain ⟨x, hxR, hxb⟩ := mbup (hPReq.symm ▸ hbP); exact ⟨x, mfr ⟨hxR, hxb⟩⟩
   by_cases hex2b : ∃ cb ∈ Rb, (A cb).card = 2
   · obtain ⟨cb, hcb, hcb2⟩ := hex2b
     have hcbR := (mfp hcb).1; have hbb := (mfp hcb).2
     have hcb_ne : cb ≠ c := fun h => by subst h; rw [hAc] at hbb; rcases mimp hbb with h' | h'; exact hsb h'.symm; exact hy2b (msmp h').symm
     have hwcb8 := (h2v_any cb hcbR hcb2).1
     have hacb2 : e.a cb = 2 := by have := e.hw_eq cb; have := e.ha_le2 cb; omega
     have ha_sum5 : ∑ x ∈ ({c, cb, cL} : Finset (Fin 7)), e.a x = 5 := by
       have hcL1 : c ≠ cL := fun h => by subst h; omega
       have hcL2 : cb ≠ cL := fun h => by subst h; omega
       rw [sum_insert (by simp [hcb_ne.symm, hcL1]), sum_pair hcL2]; omega
     obtain ⟨v', hv'T, hv'_not, hdegv'2, havv'2, hv'_case⟩ :
         ∃ v' : Fin 13, v' ∈ T /\ v' ∉ A cb /\ (R.filter fun x => v' ∈ A x).card = 2 /\ e.avail v' c = 2 /\
           ((e.d2 v' = 10) \/ (e.d2 v' = 9 /\ (univ.filter fun cL : Fin 7 => v' ∈ e.S cL /\ e.w cL = 4).card = 1)) := by
       by_cases hs_in : e.s ∈ A cb
       · have hy2_not : y2 ∉ A cb := fun hy2in => by
           have h3 : ({e.s, y2, b} : (Finset (Fin 13))) ⊆ A cb := isub hs_in (isub hy2in (ssir hbb))
           have hc3 := clc h3; rw [cinm (by simp [hsy2, hsb]), cpair hy2b, hcb2] at hc3; omega
         exact ⟨y2, hy2T, hy2_not, hy2_i.2.2.1, hy2_i.2.2.2.1, Or.inr hy2_9_n4⟩
       · exact ⟨e.s, hsT, hs_in, hs_i.2.2.1, hs_i.2.2.2.1, by rcases hs_i.2.2.2.2 with ⟨h10,_⟩ | h9; exact Or.inl h10; exact Or.inr h9⟩
     have hv'c : v' ∈ A c := by rw [hAc]; rw [hTeq] at hv'T; exact hv'T
     obtain ⟨c', hc'⟩ := cp_p (by rw [ceom (mfr ⟨hcR, hv'c⟩), hdegv'2]; omega : 0 < ((R.filter fun x => v' ∈ A x).erase c).card)
     have hcc' : c ≠ c' := (memp hc').1.symm
     have hc'R := (mfp (mme hc')).1; have hv'c' := (mfp (mme hc')).2
     have hcb_c' : cb ≠ c' := fun h => hv'_not (h ▸ hv'c')
     have hc'_not : c' ∉ ({c, cb, cL} : Finset (Fin 7)) := by
       simp only [mem_insert, mem_singleton, not_or]
       exact ⟨hcc'.symm, hcb_c'.symm, fun h => by subst h; have := (hR_basic c' hc'R).1; omega⟩
     have hw' : e.w c' = 6 \/ e.w c' = 9 := w_eq_6_or_9_of_a_full e ha_sum5 hc'_not (hR_basic c' hc'R).1 (hR_basic c' hc'R).2.1
     have hc'1 : (A c').card = 1 := by
       have hle := (hR_basic c' hc'R).2.2.2; have hpos : 1 <= (A c').card := cp_r ⟨v', hv'c'⟩
       by_contra hne; have := (h2v_any c' hc'R (by omega)).1; omega
     have hAc' : A c' = {v'} := (eoscl (ssir hv'c') (by rw [csing, hc'1])).symm
     have hst' := stuck_single_char e A R hc'R (hstuck c' hc'R) hAc'
     rcases hw' with h6 | h9
     · have h6b := (av_lb_full e v' c' (hnotS c' hc'R v' hv'c')).1 h6
       rcases hv'_case with h10 | ⟨h9', _⟩ <;> omega
     · rcases hv'_case with h10 | ⟨h9', hn4'⟩
       · have hup := p3_union_pair e v' c c' hcc'
         have hmc : e.m c = 2 := by have := m_equivs (e.ha_le2 c) (e.hw_eq c) (e.hw_ge3 c); dsimp only [P3Env.m]; omega
         have hmc' : e.m c' = 3 := by have := m_equivs (e.ha_le2 c') (e.hw_eq c') (e.hw_ge3 c'); dsimp only [P3Env.m]; omega
         rw [h10, hmc, hmc'] at hup
         have hle := cul (((e.L.filter fun x => x.card = 2 /\ v' ∈ x).biUnion fun x => x.erase v') \ e.S c)
           (((e.L.filter fun x => x.card = 2 /\ v' ∈ x).biUnion fun x => x.erase v') \ e.S c')
         have hc1_av := card_N2_sdiff_eq_avail e.L e.hlin v' (e.S c) (hnotS c hcR v' hv'c)
         have hc'_av := card_N2_sdiff_eq_avail e.L e.hlin v' (e.S c') (hnotS c' hc'R v' hv'c')
         change (((e.L.filter fun x => x.card = 2 /\ v' ∈ x).biUnion fun x => x.erase v') \ e.S c).card = e.avail v' c at hc1_av
         change (((e.L.filter fun x => x.card = 2 /\ v' ∈ x).biUnion fun x => x.erase v') \ e.S c').card = e.avail v' c' at hc'_av
         omega
       · have h9b := (av_lb_full e v' c' (hnotS c' hc'R v' hv'c')).2.2.2 (by omega); omega
   ·
     push Not at hex2b
     have hRb_1 : ∀ cb ∈ Rb, A cb = {b} := fun cb hcb => by
       have hle := (hR_basic cb (mfp hcb).1).2.2.2; have hpos : 1 <= (A cb).card := cp_r ⟨b, (mfp hcb).2⟩
       have hne2 := hex2b cb hcb
       exact (eoscl (ssir (mfp hcb).2) (by rw [csing]; omega)).symm
     have hRb_ge2 : 2 <= Rb.card := by
       obtain ⟨cb, hcb⟩ := hRb_ne
       have hst_b := stuck_single_char e A R (mfp hcb).1 (hstuck cb (mfp hcb).1) (hRb_1 cb hcb)
       have hav_b := (hAav cb b (mfp hcb).2).1
       change e.avail b cb <= Rb.card - 1 at hst_b; omega
     have hRb_le8 : (Rb \ (univ.filter fun x : Fin 7 => 3 <= e.m x)).Nonempty := by
       refine cp_p ?_
       have h1 := csdi Rb (univ.filter fun x : Fin 7 => 3 <= e.m x)
       have h2' : (Rb ∩ (univ.filter fun x : Fin 7 => 3 <= e.m x)).card <= (univ.filter fun x : Fin 7 => 3 <= e.m x).card := clc inter_subset_right
       omega
     obtain ⟨cb0, hcb0⟩ := hRb_le8
     have hcb0Rb := (msdp hcb0).1
     have hw0_8 : e.w cb0 <= 8 := by
       by_contra hgt; exact (msdp hcb0).2 (mfr ⟨mem_univ cb0, (m_equivs (e.ha_le2 cb0) (e.hw_eq cb0) (e.hw_ge3 cb0)).2.2.2.2.1.mpr (by omega)⟩)
     have hst0 := stuck_single_char e A R (mfp hcb0Rb).1 (hstuck cb0 (mfp hcb0Rb).1) (hRb_1 cb0 hcb0Rb)
     have hRb3 : Rb.card = 3 := (hsl0 cb0 (mfp hcb0Rb).1 b (mfp hcb0Rb).2 hw0_8 hst0).2.2.2.2.1
     have hRb_sdiff_ge2 : 2 <= (Rb \ (univ.filter fun x : Fin 7 => 3 <= e.m x)).card := by
       have h1 := csdi Rb (univ.filter fun x : Fin 7 => 3 <= e.m x)
       have h2' : (Rb ∩ (univ.filter fun x : Fin 7 => 3 <= e.m x)).card <= (univ.filter fun x : Fin 7 => 3 <= e.m x).card := clc inter_subset_right
       omega
     have hc_notRb : c ∉ Rb := fun hcRb => by
       have hbA := (mfp hcRb).2; rw [hAc] at hbA
       rcases mimp hbA with h' | h'; exact hsb h'.symm; exact hy2b (msmp h').symm
     have hsub3 : insert c (Rb \ (univ.filter fun x : Fin 7 => 3 <= e.m x)) ⊆ univ.filter fun x : Fin 7 => e.w x = 8 := fun x hx => by
       rcases mimp hx with rfl | hx'
       · exact mfr ⟨mem_univ x, hw8⟩
       · have hxRb := (msdp hx').1
         have hwx8 : e.w x <= 8 := by
           by_contra hgt; exact (msdp hx').2 (mfr ⟨mem_univ x, (m_equivs (e.ha_le2 x) (e.hw_eq x) (e.hw_ge3 x)).2.2.2.2.1.mpr (by omega)⟩)
         have hstx := stuck_single_char e A R (mfp hxRb).1 (hstuck x (mfp hxRb).1) (hRb_1 x hxRb)
         exact mfr ⟨mem_univ x, (hsl0 x (mfp hxRb).1 b (mfp hxRb).2 hwx8 hstx).2.2.2.2.2.1⟩
     have h3 : 3 <= (insert c (Rb \ (univ.filter fun x : Fin 7 => 3 <= e.m x))).card := by
       rw [cinm (fun h => hc_notRb (msdp h).1)]; omega
     have := clc hsub3; have := w8_card_le2 e; omega
 let Rs := R.filter fun c => e.s ∈ A c
 let Ry2 := R.filter fun c => y2 ∈ A c
 have hRs_ne : Rs.Nonempty := by obtain ⟨c, hcR, h⟩ := mbup (hPReq.symm ▸ hsP); exact ⟨c, mfr ⟨hcR, h⟩⟩
 have hRy2_ne : Ry2.Nonempty := by obtain ⟨c, hcR, h⟩ := mbup (hPReq.symm ▸ hy2P); exact ⟨c, mfr ⟨hcR, h⟩⟩
 have hno_1v_T_lg2 : ∀ v ∈ T, (univ.filter fun x : Fin 7 => e.w x <= 4).card = 2 ->
     (∀ c ∈ R, v ∈ A c -> A c = {v}) -> False := fun v hvT hLg_eq2 hall1 => by
   let Rv := R.filter fun c => v ∈ A c
   have hRv_ne : Rv.Nonempty := by
     have hvP : v ∈ e.P := hTP hvT
     obtain ⟨c, hcR, h⟩ := mbup (hPReq.symm ▸ hvP); exact ⟨c, mfr ⟨hcR, h⟩⟩
   have hRv2 : 2 <= Rv.card := by
     obtain ⟨c, hc⟩ := hRv_ne
     have hst_v := stuck_single_char e A R (mfp hc).1 (hstuck c (mfp hc).1) (hall1 c (mfp hc).1 (mfp hc).2)
     have hav_v := (hAav c v (mfp hc).2).1
     change e.avail v c <= Rv.card - 1 at hst_v; omega
   have hM3_le1 : (univ.filter fun x : Fin 7 => 3 <= e.m x).card <= 1 := by have := m3_add_one_le_lg e; omega
   have hle8 : (Rv \ (univ.filter fun x : Fin 7 => 3 <= e.m x)).Nonempty := by
     refine cp_p ?_
     have h1 := csdi Rv (univ.filter fun x : Fin 7 => 3 <= e.m x)
     have h2' : (Rv ∩ (univ.filter fun x : Fin 7 => 3 <= e.m x)).card <= (univ.filter fun x : Fin 7 => 3 <= e.m x).card := clc inter_subset_right
     omega
   obtain ⟨c0, hc0⟩ := hle8
   have hc0Rv := (msdp hc0).1
   have hw8 : e.w c0 <= 8 := by
     by_contra hgt; exact (msdp hc0).2 (mfr ⟨mem_univ c0, (m_equivs (e.ha_le2 c0) (e.hw_eq c0) (e.hw_ge3 c0)).2.2.2.2.1.mpr (by omega)⟩)
   have hst := stuck_single_char e A R (mfp hc0Rv).1 (hstuck c0 (mfp hc0Rv).1) (hall1 c0 (mfp hc0Rv).1 (mfp hc0Rv).2)
   exact absurd hvT (hsl0 c0 (mfp hc0Rv).1 v (mfp hc0Rv).2 hw8 hst).2.1
 have h1v_of_no2 : ∀ v ∈ T, (¬ ∃ c ∈ R, v ∈ A c /\ (A c).card = 2) -> ∀ c ∈ R, v ∈ A c -> A c = {v} :=
   fun v _ hno c hcR hvA => by
     have hle := (hR_basic c hcR).2.2.2; have hpos : 1 <= (A c).card := cp_r ⟨v, hvA⟩
     have h1 : (A c).card = 1 := by by_contra hne; exact hno ⟨c, hcR, hvA, by omega⟩
     exact (eoscl (ssir hvA) (by rw [csing, h1])).symm
 have hboth_2v : (∃ c1 ∈ R, A c1 = {e.s, b}) /\ (∃ c2 ∈ R, A c2 = {y2, b}) := by
   have h2v_is_b : ∀ v ∈ T, ∀ c ∈ R, v ∈ A c -> (A c).card = 2 -> A c = {v, b} := fun v hvT c hcR hvA h2 => by
     obtain ⟨u, hu⟩ := cp_p (by rw [ceom hvA, h2]; omega : 0 < ((A c).erase v).card)
     have hvu : v ≠ u := (memp hu).1.symm; have huA := mme hu
     have hAeq : A c = {v, u} := (eoscl (isub hvA (ssir huA)) (by rw [cpair hvu, h2])).symm
     have hub : u = b := by
       have huP := hAsub c huA; rw [hPeq] at huP
       rw [hTeq] at hvT; rcases mimp hvT with rfl | hvy
       · rcases mimp huP with rfl | h'
         · exact absurd rfl hvu
         · rcases mimp h' with rfl | h''
           · exact absurd hAeq (hno_sy2 c hcR)
           · exact msmp h''
       · rw [msmp hvy] at hAeq hvu
         rcases mimp huP with rfl | h'
         · exact absurd (by rw [hAeq, pair_comm]) (hno_sy2 c hcR)
         · rcases mimp h' with rfl | h''
           · exact absurd rfl hvu
           · exact msmp h''
     exact hub ▸ hAeq
   by_cases hs2 : ∃ c1 ∈ R, e.s ∈ A c1 /\ (A c1).card = 2
   · obtain ⟨c1, hc1R, hs1, h12⟩ := hs2
     have hLg_eq2 := (h2v_any c1 hc1R h12).2
     have hy2_2 : ∃ c2 ∈ R, y2 ∈ A c2 /\ (A c2).card = 2 := by
       by_contra hno; exact hno_1v_T_lg2 y2 hy2T hLg_eq2 (h1v_of_no2 y2 hy2T hno)
     obtain ⟨c2, hc2R, hy2_2A, h22⟩ := hy2_2
     exact ⟨⟨c1, hc1R, h2v_is_b e.s hsT c1 hc1R hs1 h12⟩, ⟨c2, hc2R, h2v_is_b y2 hy2T c2 hc2R hy2_2A h22⟩⟩
   · by_cases hy2_2 : ∃ c2 ∈ R, y2 ∈ A c2 /\ (A c2).card = 2
     · obtain ⟨c2, hc2R, _, h22⟩ := hy2_2
       have hLg_eq2 := (h2v_any c2 hc2R h22).2
       exact absurd (h1v_of_no2 e.s hsT hs2) (fun h => hno_1v_T_lg2 e.s hsT hLg_eq2 h)
     ·
       exfalso
       have hRs1 := h1v_of_no2 e.s hsT hs2
       have hRy1 := h1v_of_no2 y2 hy2T hy2_2
       have hRs_stuck : ∀ c ∈ Rs, e.avail e.s c <= Rs.card - 1 := fun c hc =>
         stuck_single_char e A R (mfp hc).1 (hstuck c (mfp hc).1) (hRs1 c (mfp hc).1 (mfp hc).2)
       have hRs2 : 2 <= Rs.card := by obtain ⟨c, hc⟩ := hRs_ne; have := hRs_stuck c hc; have := (hAav c e.s (mfp hc).2).1; omega
       have hRs_lg : ∀ k : Fin 7, e.w k <= 4 -> e.s ∉ e.S k -> e.s ∈ A k := by
         obtain ⟨c, hc⟩ := hRs_ne
         have hst_s : e.avail e.s c <= (R.filter fun x => e.s ∈ A x).card - 1 := hRs_stuck c hc
         exact hall_lg_of_le c (mfp hc).1 e.s (mfp hc).2 (by omega)
       by_cases hLg3 : 3 <= (univ.filter fun c : Fin 7 => e.w c <= 4).card
       · exact branchA_no_1v_lg3 e T hsT hLg3 A hAdeg Rs hRs2
           (fun c hc => ⟨(hR_basic c (mfp hc).1).1, (hR_basic c (mfp hc).1).2.1⟩)
           e.hsP (fun c hc => (mfp hc).2) (fun c hc => hnotS c (mfp hc).1 e.s (mfp hc).2) hRs_lg hRs_stuck
       · exact hno_1v_T_lg2 e.s hsT (by omega) hRs1
 obtain ⟨⟨c1, hc1R, hAc1⟩, ⟨c2, hc2R, hAc2⟩⟩ := hboth_2v
 have hc12 : c1 ≠ c2 := fun h => by
   subst h; have : e.s ∈ ({y2, b} : (Finset (Fin 13))) := hAc2 ▸ hAc1 ▸ mis _ _
   rcases mimp this with h' | h'; exact hsy2 h'; exact hsb (msmp h')
 have ⟨hw1_8, hLg_eq2⟩ := h2v_any c1 hc1R (by rw [hAc1, cpair hsb])
 have hw2_8 := (h2v_any c2 hc2R (by rw [hAc2, cpair hy2b])).1
 have hM3_le1 : (univ.filter fun x : Fin 7 => 3 <= e.m x).card <= 1 := by have := m3_add_one_le_lg e; omega
 obtain ⟨cL, hwL4, haL1⟩ : ∃ cL : Fin 7, e.w cL = 4 /\ e.a cL = 1 := by
   rcases stuck_pair_char e A R hc2R (hstuck c2 hc2R) hy2b hAc2 with h | h | ⟨h, _⟩
   · exact absurd hy2T (hsl0 c2 hc2R y2 (hAc2 ▸ mis _ _) (by omega) h).2.1
   · have hb_i := hsl0 c2 hc2R b (hAc2 ▸ mim (mss _)) (by omega) h
     obtain ⟨cL, hcL⟩ := cp_p (by rw [hb_i.2.2.2.1]; omega : 0 < (univ.filter fun cL : Fin 7 => b ∈ e.S cL /\ e.w cL = 4).card)
     exact ⟨cL, (mfp hcL).2.2, by have := e.hw_eq cL; have := e.ha_le2 cL; have := (mfp hcL).2.2; omega⟩
   · have hy2_i := hT_sl1 c2 hc2R y2 (hAc2 ▸ mis _ _) hy2T (by omega) h
     have hn4 : (univ.filter fun cL : Fin 7 => y2 ∈ e.S cL /\ e.w cL = 4).card = 1 := by
       rcases hy2_i.2.2.2.2 with ⟨h10, _⟩ | ⟨_, h1⟩; omega; exact h1
     obtain ⟨cL, hcL⟩ := cp_p (by rw [hn4]; omega : 0 < (univ.filter fun cL : Fin 7 => y2 ∈ e.S cL /\ e.w cL = 4).card)
     exact ⟨cL, (mfp hcL).2.2, by have := e.hw_eq cL; have := e.ha_le2 cL; have := (mfp hcL).2.2; omega⟩
 have ha_sum5 : ∑ x ∈ ({c1, c2, cL} : Finset (Fin 7)), e.a x = 5 := by
   have h1L : c1 ≠ cL := fun h => by subst h; omega
   have h2L : c2 ≠ cL := fun h => by subst h; omega
   rw [sum_insert (by simp [hc12, h1L]), sum_pair h2L]
   have := e.hw_eq c1; have := e.ha_le2 c1; have := e.hw_eq c2; have := e.ha_le2 c2; omega
 have hrest_prop : ∀ c ∈ R, c ≠ c1 -> c ≠ c2 -> (e.w c = 6 \/ e.w c = 9) /\ (A c).card = 1 := fun c hcR h1 h2 => by
   have hnot : c ∉ ({c1, c2, cL} : Finset (Fin 7)) := by
     simp only [mem_insert, mem_singleton, not_or]
     exact ⟨h1, h2, fun h => by subst h; have := (hR_basic c hcR).1; omega⟩
   have hw := w_eq_6_or_9_of_a_full e ha_sum5 hnot (hR_basic c hcR).1 (hR_basic c hcR).2.1
   have h1c : (A c).card = 1 := by
     have hle := (hR_basic c hcR).2.2.2; obtain ⟨v0, hv0⟩ := (hR_basic c hcR).2.2.1
     have hpos : 1 <= (A c).card := cp_r ⟨v0, hv0⟩
     by_contra hne; have := (h2v_any c hcR (by omega)).1; omega
   exact ⟨hw, h1c⟩
 have hb_no_sl0 : ∀ c ∈ ({c1, c2} : Finset (Fin 7)), ¬ (e.avail b c <= (R.filter fun x => b ∈ A x).card - 1) := fun c hc hle => by
   have hcR : c ∈ R := by rcases mimp hc with rfl | h; exact hc1R; rw [msmp h]; exact hc2R
   have hbA : b ∈ A c := by rcases mimp hc with rfl | h; exact hAc1 ▸ mim (mss _); rw [msmp h]; exact hAc2 ▸ mim (mss _)
   have hw8 : e.w c = 8 := by rcases mimp hc with rfl | h; exact hw1_8; rw [msmp h]; exact hw2_8
   have ⟨hb9, _, _, hn4b1, hdegb3, _, _⟩ := hsl0 c hcR b hbA (by omega) hle
   have hsub12 : ({c1, c2} : Finset (Fin 7)) ⊆ R.filter fun x => b ∈ A x :=
     isub (mfr ⟨hc1R, hAc1 ▸ mim (mss _)⟩)
       (ssir (mfr ⟨hc2R, hAc2 ▸ mim (mss _)⟩))
   obtain ⟨c3, hc3⟩ := cp_p (by
     have hsd := card_sdiff_add_card_eq_card hsub12; rw [hdegb3, cpair hc12] at hsd; omega :
     0 < ((R.filter fun x => b ∈ A x) \ ({c1, c2} : Finset (Fin 7))).card)
   have hc3R := (mfp (msdp hc3).1).1; have hb3 := (mfp (msdp hc3).1).2
   have hnot12 := (msdp hc3).2
   have ⟨hw3, h3_1⟩ := hrest_prop c3 hc3R (fun h => hnot12 (h ▸ mis _ _)) (fun h => hnot12 (h ▸ mim (mss _)))
   have hAc3 : A c3 = {b} := (eoscl (ssir hb3) (by rw [csing, h3_1])).symm
   have hst3 := stuck_single_char e A R hc3R (hstuck c3 hc3R) hAc3
   have ⟨h6b, _, _, h9b⟩ := av_lb_full e b c3 (hnotS c3 hc3R b hb3)
   rcases hw3 with h6 | h9
   · have := h6b h6; omega
   · have := h9b (by omega); omega
 have hs_sl1 : e.avail e.s c1 <= (R.filter fun x => e.s ∈ A x).card := by
   rcases stuck_pair_char e A R hc1R (hstuck c1 hc1R) hsb hAc1 with h | h | ⟨h, _⟩
   · exact absurd hsT (hsl0 c1 hc1R e.s (hAc1 ▸ mis _ _) (by omega) h).2.1
   · exact absurd h (hb_no_sl0 c1 (mis _ _))
   · exact h
 have hy2_sl1 : e.avail y2 c2 <= (R.filter fun x => y2 ∈ A x).card := by
   rcases stuck_pair_char e A R hc2R (hstuck c2 hc2R) hy2b hAc2 with h | h | ⟨h, _⟩
   · exact absurd hy2T (hsl0 c2 hc2R y2 (hAc2 ▸ mis _ _) (by omega) h).2.1
   · exact absurd h (hb_no_sl0 c2 (mim (mss _)))
   · exact h
 have hs_i := hT_sl1 c1 hc1R e.s (hAc1 ▸ mis _ _) hsT (by omega) hs_sl1
 have hy2_i := hT_sl1 c2 hc2R y2 (hAc2 ▸ mis _ _) hy2T (by omega) hy2_sl1
 obtain ⟨c1', hc1'⟩ := cp_p (by rw [ceom (mfr ⟨hc1R, hAc1 ▸ mis _ _⟩), hs_i.2.2.1]; omega :
   0 < ((R.filter fun x => e.s ∈ A x).erase c1).card)
 obtain ⟨c2', hc2'⟩ := cp_p (by rw [ceom (mfr ⟨hc2R, hAc2 ▸ mis _ _⟩), hy2_i.2.2.1]; omega :
   0 < ((R.filter fun x => y2 ∈ A x).erase c2).card)
 have hc1'R := (mfp (mme hc1')).1; have hs1' := (mfp (mme hc1')).2
 have hc2'R := (mfp (mme hc2')).1; have hy2' := (mfp (mme hc2')).2
 have hc1'_ne1 : c1' ≠ c1 := (memp hc1').1
 have hc1'_ne2 : c1' ≠ c2 := fun h => by
   subst h; rw [hAc2] at hs1'; rcases mimp hs1' with h' | h'; exact hsy2 h'; exact hsb (msmp h')
 have hc2'_ne2 : c2' ≠ c2 := (memp hc2').1
 have hc2'_ne1 : c2' ≠ c1 := fun h => by
   subst h; rw [hAc1] at hy2'; rcases mimp hy2' with h' | h'; exact hsy2 h'.symm; exact hy2b (msmp h')
 have ⟨hw1', h1'_1⟩ := hrest_prop c1' hc1'R hc1'_ne1 hc1'_ne2
 have ⟨hw2', h2'_1⟩ := hrest_prop c2' hc2'R hc2'_ne1 hc2'_ne2
 have hAc1' : A c1' = {e.s} := (eoscl (ssir hs1') (by rw [csing, h1'_1])).symm
 have hAc2' : A c2' = {y2} := (eoscl (ssir hy2') (by rw [csing, h2'_1])).symm
 have h1'2' : c1' ≠ c2' := fun h => by
   have hEq := hAc1'.symm.trans (h ▸ hAc2')
   exact hsy2 (msmp (hEq ▸ mss e.s))
 have hone6 : e.w c1' = 6 \/ e.w c2' = 6 := by
   rcases hw1' with h | h1_9; exact Or.inl h
   rcases hw2' with h | h2_9; exact Or.inr h
   exfalso
   have hsub : ({c1', c2'} : Finset (Fin 7)) ⊆ univ.filter fun x : Fin 7 => 3 <= e.m x :=
     isub (mfr ⟨mem_univ c1', (m_equivs (e.ha_le2 c1') (e.hw_eq c1') (e.hw_ge3 c1')).2.2.2.2.1.mpr (by omega)⟩)
       (ssir (mfr ⟨mem_univ c2', (m_equivs (e.ha_le2 c2') (e.hw_eq c2') (e.hw_ge3 c2')).2.2.2.2.1.mpr (by omega)⟩))
   have := clc hsub; rw [cpair h1'2'] at this; omega
 rcases hone6 with h6 | h6
 · have hst := stuck_single_char e A R hc1'R (hstuck c1' hc1'R) hAc1'
   have h6b := (av_lb_full e e.s c1' (hnotS c1' hc1'R e.s hs1')).1 h6
   rcases hs_i.2.2.2.2 with ⟨h10, _⟩ | ⟨h9, _⟩ <;> omega
 · have hst := stuck_single_char e A R hc2'R (hstuck c2' hc2'R) hAc2'
   have h6b := (av_lb_full e y2 c2' (hnotS c2' hc2'R y2 hy2')).1 h6
   rcases hy2_i.2.2.2.2 with ⟨h10, _⟩ | ⟨h9, _⟩ <;> omega
lemma close_branchA_lg2 (e : P3Env)
   (hMcore : ∃ M ⊆ e.L, (∀ a ∈ e.L.filter fun b => 3 <= b.card, a ∈ M) /\
     (∀ a ∈ M, 13 <= ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) /\
     ¬ ∃ (k : ℕ) (c3 : ↑(e.L.filter fun b => 3 <= b.card) -> Fin k) (N : Fin k -> Finset (Finset (Fin 13))),
       (∀ A B, A ≠ B -> (A.1 ∩ B.1).Nonempty -> c3 A ≠ c3 B) /\
       (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
       (∀ A x, x ∈ N (c3 A) -> Disjoint A.1 x) /\
       (∀ v, k + ((M.filter fun x => x.card = 2 /\ v ∈ x) \ univ.biUnion N).card <= 13) /\
       ∀ B, B ⊆ univ.filter (fun v =>
           k + ((M.filter fun x => x.card = 2 /\ v ∈ x) \ univ.biUnion N).card = 13) ->
         B.Nonempty ->
         ∃ x ∈ B, ((M.filter fun x => x.card = 2) \ univ.biUnion N |>.filter fun f => x ∈ f /\ f ⊆ B).card <= 1)
   (hsmax : ∀ v ∈ e.P, e.d2 v <= e.d2 e.s)
   (hLg2 : 2 <= (univ.filter fun c : Fin 7 => e.w c <= 4).card)
   (hw12 : (univ.filter fun c : Fin 7 => 12 <= e.w c).card <= 1) :
   False := by
 obtain ⟨T, hTP, hsT, hT_spec⟩ := choose_T_p3 e hsmax
 have hT_close : T = {e.s} \/
     ∃ y2 ∈ e.P, e.s ≠ y2 /\ T = {e.s, y2} /\
       (e.d2 e.s = 7 \/ e.d2 y2 = 7 \/ (univ.filter fun u : Fin 13 => u ∉ e.P /\ e.d4 u = 0).card <= 1) := by
   rcases hT_spec with ⟨h1, _, _⟩ | ⟨y2, hy2, hne, h2, hcond, _⟩
   · exact Or.inl h1
   · exact Or.inr ⟨y2, hy2, hne, h2, hcond⟩
 obtain ⟨A, hAsub, hAav, hAdeg, hAcap, hAphi⟩ :=
   sched_rule1_p3 e hsmax hw12 hLg2 T hTP hsT hT_spec
 refine close_of_sched_and_base e hMcore T hTP hsT hT_close A hAdeg fun R hstuck => ?_
 have hPR_sub : R.biUnion A ⊆ e.P := biUnion_subset.mpr fun c _ => hAsub c
 have hPR_le3 : (R.biUnion A).card <= 3 := (clc hPR_sub).trans e.hP3
 rcases (by omega : (R.biUnion A).card = 0 \/ (R.biUnion A).card = 1 \/
     (R.biUnion A).card = 2 \/ (R.biUnion A).card = 3) with h0 | h1 | h2 | h3
 · refine ⟨fun _ => ∅, fun _ => empty_subset _, fun _ _ h => absurd h (nme _),
     fun _ _ h => absurd h (nme _), fun _ _ _ => disjoint_empty_left _, fun _ _ => rfl, ?_⟩
   intro c hcR v hv
   have : v ∈ R.biUnion A := mbur ⟨c, hcR, hv⟩
   rw [card_eq_zero.mp h0] at this; exact absurd this (nme v)
 · obtain ⟨v0, hv0eq⟩ := ce1p h1
   have hcap_lg : ∀ k, e.w k <= 4 -> 3 <= cap1 e k := fun k h => by dsimp only [cap1]; rw [if_pos h]
   have hcap_12 : ∀ k, 12 <= e.w k -> cap1 e k = 0 := fun k h => by
     dsimp only [cap1]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
   have hAphi' : ∀ u ∈ e.P, ∀ j1 j2 : Fin 7, j1 ≠ j2 -> u ∈ A j1 -> 1 <= e.avail u j2 -> u ∉ A j2 ->
       (A j2).card + 1 <= cap1 e j2 ->
       2 * (A j1).card + 3 * e.avail u j2 <= 2 * ((A j2).card + 1) + 3 * e.avail u j1 :=
     fun u huP j1 j2 hne hu1 hav2 hu2 hcap2 => by
       have hw11 : e.w j2 <= 11 := by
         by_contra hgt'; dsimp only [cap1] at hcap2; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hcap2; omega
       exact hAphi u huP j1 j2 hne hu1 hav2 hw11 hu2 hcap2
   exact close_PR1_all e T hsT A (cap1 e) hcap_lg hcap_12 hAsub (fun c v hv => (hAav c v hv).1)
     hAcap hAdeg hAphi' R hstuck v0 (fun c hcR x hx => hv0eq ▸ mbur ⟨c, hcR, hx⟩)
 · exact branchA_PR2_close e T hTP hsT hT_spec hLg2 A hAsub hAav hAdeg hAcap hAphi R hstuck h2
 · have hP3 : e.P.card = 3 := by have hle : e.P.card <= 3 := e.hP3; have := clc hPR_sub; omega
   have hPReq : R.biUnion A = e.P := eoscl hPR_sub (by omega)
   have hT_spec' := hT_spec
   rcases hT_spec with ⟨hTeq, _, hall9⟩ | ⟨y2, hy2P, hsy2, hTeq, _, _⟩
   · exact branchA_PR3_T1 e T hsT hTeq (hall9 hP3) hLg2 A hAsub hAav hAdeg hAcap hAphi R hstuck hPReq hP3
   · exact absurd (branchA_PR3_T2_false e T hTP hsT y2 hy2P hsy2 hTeq hT_spec' hLg2 A hAsub hAav hAdeg hAcap hAphi R hstuck hPReq hP3) id
end E19H2H1P3BranchA
open E19H2H1P3 E19H2H1P3BranchA

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro L L3 hsize hlin hcov hMcore hL3lo hL3hi hLlo hLhi hW12 hb4 hn4 hno3 hno6 ⟨c3, hc3, hw2_inter, hLg2, hw12⟩ hQ10 hP3
  exfalso
  let d2 : Fin 13 → ℕ := fun v => (L.filter fun e => e.card = 2 ∧ v ∈ e).card
  let P : Finset (Fin 13) := univ.filter fun v : Fin 13 => 7 ≤ d2 v
  by_cases hPne : P.Nonempty
  · obtain ⟨s, hsP, hsmax⟩ := exists_max_image P d2 hPne
    have hs10 : ∀ v ∈ P, 10 ≤ d2 v → v = s := fun v hvP hv10 => by
      have hs10' : 10 ≤ d2 s := hv10.trans (hsmax v hvP)
      by_contra hne
      have hsub : ({v, s} : Finset (Fin 13)) ⊆ univ.filter fun u : Fin 13 => 10 ≤ d2 u :=
        insert_subset (mfr ⟨mem_univ v, hv10⟩) (singleton_subset_iff.mpr (mfr ⟨mem_univ s, hs10'⟩))
      have h2 := clc hsub; rw [card_pair hne] at h2; change (univ.filter fun u : Fin 13 => 10 ≤ d2 u).card ≤ 1 at hQ10; omega
    let S := fun c : Fin 7 => (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1
    let a := fun c : Fin 7 => (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4).card
    let b := fun c : Fin 7 => (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 3).card
    have ⟨hw_eq, ha_le2, hsum_a, hsum_b, hw_ge3, hlight_one, hsolo⟩ :=
      c3_basic_props L L3 rfl hb4 hn4 hno3 hno6 c3 hc3
    let e : P3Env := {
      L := L, L3 := L3, hL3_def := rfl, hsize := hsize, hlin := hlin, hcov := hcov,
      hb4 := hb4, hn4 := hn4, hW12 := hW12, hL3_lo := hL3lo, hL3_hi := hL3hi,
      hno3 := hno3, hQ10 := hQ10, c3 := c3, hc3 := hc3,
      S := S, hS_def := fun _ => rfl, a := a, b := b, w := fun c => (S c).card,
      ha_def := fun _ => rfl, hb_def := fun _ => rfl, hw_def := fun _ => rfl,
      hw_eq := hw_eq, ha_le2 := ha_le2, hsum_a := hsum_a, hsum_b := hsum_b,
      hw_ge3 := hw_ge3, hw2_inter := hw2_inter, hlight_one := hlight_one,
      hsolo_inter := hsolo, hw12_le1 := hw12, s := s, hsP := hsP, hs10 := hs10, hP3 := hP3
    }
    exact close_branchA_lg2 e hMcore hsmax hLg2 hw12
  · rw [not_nonempty_iff_eq_empty] at hPne
    refine close_P_empty L L3 rfl hsize hlin hcov hb4 hMcore c3 hc3 fun v => ?_
    by_contra hgt; change ¬ d2 v ≤ 6 at hgt; have hvP : v ∈ P := mfr ⟨mem_univ v, by omega⟩
    rw [hPne] at hvP; exact notMem_empty v hvP

end
