import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1` (Branch B `|Lg| <= 1` split into Case 3B-av1, Case 3B-main `|E| <= 2`, and Case 3B-main `|E| = 3`)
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
private lemma m_equivs {a b w : ℕ} (ha : a <= 2) (hw : w = 4 * a + 3 * b) (hge : 3 <= w) :
   w ≠ 5 /\ 1 <= a + b /\ (a + b = 1 ↔ w <= 4) /\ (2 <= a + b ↔ 6 <= w) /\ (3 <= a + b ↔ 9 <= w) /\ (4 <= a + b ↔ 12 <= w) := by
 refine ⟨by omega, by omega, by constructor <;> omega, by constructor <;> omega, by constructor <;> omega, by constructor <;> omega⟩
private lemma m3_card_le3 {m : Fin 7 -> ℕ} (hm1 : ∀ c, 1 <= m c) (hsum : ∑ c : Fin 7, m c <= 13) :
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
private structure P3Env where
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
private def d2 (e : P3Env) (v : Fin 13) : ℕ := (e.L.filter fun x => x.card = 2 /\ v ∈ x).card
private def d3 (e : P3Env) (v : Fin 13) : ℕ := (e.L.filter fun x => x.card = 3 /\ v ∈ x).card
private def d4 (e : P3Env) (v : Fin 13) : ℕ := (e.L.filter fun x => x.card = 4 /\ v ∈ x).card
private def m (e : P3Env) (c : Fin 7) : ℕ := e.a c + e.b c
private def P (e : P3Env) : (Finset (Fin 13)) := univ.filter fun v : Fin 13 => 7 <= e.d2 v
private def avail (e : P3Env) (v : Fin 13) (c : Fin 7) : ℕ :=
 ((e.L.filter fun x => x.card = 2 /\ v ∈ x).filter fun x => Disjoint x (e.S c)).card
private def need (e : P3Env) (v : Fin 13) : ℕ := if v = e.s then e.d2 v - 6 else e.d2 v - 5
private lemma hn3_eq (e : P3Env) : (e.L.filter fun b => b.card = 3).card = e.L3.card - 5 := by
 have hu : e.L3 = (e.L.filter fun b => b.card = 4) ∪ (e.L.filter fun b => b.card = 3) := by
   rw [e.hL3_def]; ext x; simp only [mem_filter, mem_union]
   constructor
   · rintro ⟨hxL, hx3⟩; have := e.hb4 x hxL; by_cases h4 : x.card = 4; exact Or.inl ⟨hxL, h4⟩; exact Or.inr ⟨hxL, by omega⟩
   · rintro (⟨hxL, h4⟩ | ⟨hxL, h3⟩) <;> exact ⟨hxL, by omega⟩
 have hd : Disjoint (e.L.filter fun b => b.card = 4) (e.L.filter fun b => b.card = 3) :=
   dlp fun x h1 h2 => by have := (mfp h1).2; have := (mfp h2).2; omega
 have := cuod hd; rw [← hu, e.hn4] at this; omega
private lemma hsum_m (e : P3Env) : ∑ c : Fin 7, e.m c = e.L3.card := by
 simp only [m]; rw [sum_add_distrib, e.hsum_a, e.hsum_b, e.hn3_eq]; have := e.hL3_lo; omega
private lemma hm_ge1 (e : P3Env) (c : Fin 7) : 1 <= e.m c :=
 (m_equivs (e.ha_le2 c) (e.hw_eq c) (e.hw_ge3 c)).2.1
private lemma hm3_info (e : P3Env) :
   (univ.filter fun c : Fin 7 => 3 <= e.m c).card <= 3 /\
   ((univ.filter fun c : Fin 7 => 3 <= e.m c).card = 3 ->
     ∑ c : Fin 7, e.m c = 13 /\ ∀ c : Fin 7, e.m c < 3 -> e.m c = 1) :=
 m3_card_le3 e.hm_ge1 (by rw [e.hsum_m]; exact e.hL3_hi)
private lemma htypes (e : P3Env) (v : Fin 13) (hvP : v ∈ e.P) :
   (e.d4 v = 0 /\ e.d3 v = 0 /\ e.d2 v = 12) \/
   (e.d4 v = 0 /\ e.d3 v = 1 /\ e.d2 v = 10) \/
   (e.d4 v = 1 /\ e.d3 v = 0 /\ e.d2 v = 9) \/
   (e.d4 v = 0 /\ e.d3 v = 2 /\ e.d2 v = 8) \/
   (e.d4 v = 1 /\ e.d3 v = 1 /\ e.d2 v = 7) := by
 have hPb := E19L1.P7_counting_bounds e.L e.hsize e.hlin e.hcov e.hb4 e.hn4
   (e.hL3_def ▸ e.hW12) (by rw [← e.hL3_def]; have := e.hL3_lo; omega) (e.hL3_def ▸ e.hL3_hi)
 exact hPb.2.2.2.1 v hvP
private lemma hinS_eq (e : P3Env) (v : Fin 13) : (univ.filter fun c : Fin 7 => v ∈ e.S c).card = e.d4 v + e.d3 v :=
 inS_card_eq_d3_add_d4 e.L e.L3 e.hL3_def e.hb4 e.c3 e.hc3 e.S e.hS_def v
private lemma hzero_pair (e : P3Env) (v : Fin 13) (c₁ c₂ : Fin 7) (hne : c₁ ≠ c₂)
   (h1 : v ∉ e.S c₁) (h2 : v ∉ e.S c₂) (hz1 : e.avail v c₁ = 0) (hz2 : e.avail v c₂ = 0) :
   e.d2 v <= e.m c₁ * e.m c₂ := by
 have h := avail_add_avail_ge e.L e.L3 e.hL3_def e.hlin e.hb4 e.c3 e.S e.hS_def e.a e.b e.ha_def e.hb_def v c₁ c₂ hne h1 h2
 change e.d2 v <= e.avail v c₁ + e.avail v c₂ + e.m c₁ * e.m c₂ at h; omega
private lemma hzero_w (e : P3Env) (v : Fin 13) (c : Fin 7) (hvS : v ∉ e.S c) (hz : e.avail v c = 0) :
   e.d2 v <= e.w c := by
 have h := avail_ge_d2_sub_w e.L e.hlin (e.S c) v hvS
 rw [← e.hw_def c] at h; change e.d2 v <= e.avail v c + e.w c at h; omega
private lemma hbon_solo4 (e : P3Env) (v : Fin 13) (c cL : Fin 7) (hvS : v ∉ e.S c)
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
private lemma hbon_solo3 (e : P3Env) (v : Fin 13) (c : Fin 7) (hvS : v ∉ e.S c) (hw9 : 9 <= e.w c) :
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
private lemma hw4_of_d3_0 (e : P3Env) (v : Fin 13) (cL : Fin 7) (hd3 : e.d3 v = 0) (hwL : e.w cL <= 4) (hvSL : v ∈ e.S cL) :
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
private lemma hw3_of_d4_0 (e : P3Env) (v : Fin 13) (cL : Fin 7) (hd4 : e.d4 v = 0) (hwL : e.w cL <= 4) (hvSL : v ∈ e.S cL) :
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
private lemma hpos_out_eq (e : P3Env) (T : Finset (Fin 7)) (v : Fin 13) :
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
private lemma hneed_le (e : P3Env) (v : Fin 13) (hvP : v ∈ e.P) :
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
private lemma av_ge_full_bonus (e : P3Env) (v : Fin 13) (c : Fin 7) (hvS : v ∉ e.S c) :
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
private lemma close_from_precover_k7_T2_gen (e : P3Env)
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
private lemma close_from_precover_T1 (e : P3Env)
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
private def CanLastP3 (e : P3Env) (A : Fin 7 -> (Finset (Fin 13))) (R : Finset (Fin 7)) (c : Fin 7) : Prop :=
 ∃ (r : ℕ) (f : Fin r -> Fin 13), Function.Injective f /\ A c = univ.image f /\
   ∀ i : Fin r, (i.1 + 1) + ((R.erase c).filter fun c' => f i ∈ A c').card <= e.avail (f i) c
end E19H2H1P3Close
namespace E19H2H1P3Main
open E19H2H1P3 E19H2H1P3Close
private lemma avail_le_12_sub_w (e : P3Env) (v : Fin 13) (c : Fin 7) (hvS : v ∉ e.S c) :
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
private def cap1 (e : P3Env) (c : Fin 7) : ℕ :=
 if e.w c <= 4 then 3 else if e.w c <= 8 then 2 else if e.w c <= 11 then 1 else 0
private lemma choose_T_p3 (e : P3Env) (hsmax : ∀ v ∈ e.P, e.d2 v <= e.d2 e.s) :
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
private lemma close_of_sched_and_base (e : P3Env)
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
private lemma n3L_n4L_props (e : P3Env) (v : Fin 13) :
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
private lemma av_lb_full (e : P3Env) (v : Fin 13) (c : Fin 7) (hvS : v ∉ e.S c) :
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
private lemma p3_union_pair (e : P3Env) (v : Fin 13) (c1 c2 : Fin 7) (hne : c1 ≠ c2) :
   e.d2 v - e.m c1 * e.m c2 <=
     ((((e.L.filter fun x => x.card = 2 /\ v ∈ x).biUnion fun x => x.erase v) \ e.S c1) ∪
      (((e.L.filter fun x => x.card = 2 /\ v ∈ x).biUnion fun x => x.erase v) \ e.S c2)).card := by
 have h := avail_union_pair_bound e.L e.L3 e.hL3_def e.hlin e.c3 e.S e.hS_def v c1 c2 hne
 have hm1 := color_block_count_eq_a_add_b e.L e.L3 e.hL3_def e.hb4 e.c3 c1
 have hm2 := color_block_count_eq_a_add_b e.L e.L3 e.hL3_def e.hb4 e.c3 c2
 rw [← e.ha_def c1, ← e.hb_def c1] at hm1
 rw [← e.ha_def c2, ← e.hb_def c2] at hm2
 rw [hm1, hm2] at h; exact h
end E19H2H1P3Final
namespace E19H2H1P3BranchB
open E19H2H1P3 E19H2H1P3Close E19H2H1P3Main E19H2H1P3Final
private lemma lg_pos_of_p3 (e : P3Env) : 1 <= (univ.filter fun c : Fin 7 => e.w c <= 4).card := by
 by_contra h0
 have hge2 : ∀ c : Fin 7, 2 <= e.m c := fun c => by
   have hgt4 : 5 <= e.w c := by
     by_contra hle; exact h0 (cp_r ⟨c, mfr ⟨mem_univ c, by omega⟩⟩)
   have hme := m_equivs (e.ha_le2 c) (e.hw_eq c) (e.hw_ge3 c)
   exact hme.2.2.2.1.mpr (by omega)
 have hsum : 14 <= ∑ c : Fin 7, e.m c := by
   calc 14 = ∑ _c : Fin 7, 2 := by simp
     _ <= _ := sls fun c _ => hge2 c
 have := e.hsum_m; have := e.hL3_hi; omega
private lemma lg1_struct (e : P3Env) (hLg1 : (univ.filter fun c : Fin 7 => e.w c <= 4).card = 1) :
   ∃ cL : Fin 7, e.w cL <= 4 /\
     ∀ c : Fin 7, c ≠ cL -> e.m c = 2 /\ 6 <= e.w c /\ e.w c <= 8 /\ cap1 e c = 2 := by
 obtain ⟨cL, hLeq⟩ := ce1p hLg1
 have hcLm : cL ∈ univ.filter fun c : Fin 7 => e.w c <= 4 := hLeq ▸ mss cL
 have hcLw : e.w cL <= 4 := (mfp hcLm).2
 have hge2 : ∀ c : Fin 7, c ≠ cL -> 2 <= e.m c := fun c hne => by
   have hgt4 : 5 <= e.w c := by
     by_contra hle; exact hne (msmp (hLeq ▸ mfr ⟨mem_univ c, by omega⟩))
   have hme := m_equivs (e.ha_le2 c) (e.hw_eq c) (e.hw_ge3 c)
   exact hme.2.2.2.1.mpr (by omega)
 have hmL1 : e.m cL = 1 := (m_equivs (e.ha_le2 cL) (e.hw_eq cL) (e.hw_ge3 cL)).2.2.1.mpr hcLw
 have hsum_er : ∑ c ∈ univ.erase cL, e.m c <= 12 := by
   have h1 := add_sum_erase (univ : Finset (Fin 7)) e.m (mem_univ cL)
   have := e.hsum_m; have := e.hL3_hi; omega
 have hsum_ge12 : 12 <= ∑ c ∈ univ.erase cL, e.m c := by
   have hcard : (univ.erase cL : Finset (Fin 7)).card = 6 := by rw [ceom (mem_univ cL), cuniv, cfin]
   calc 12 = ∑ _c ∈ univ.erase cL, 2 := by simp [hcard]
     _ <= _ := sls fun c hc => hge2 c (memp hc).1
 refine ⟨cL, hcLw, fun c hne => ?_⟩
 have hcm : c ∈ univ.erase cL := memr ⟨hne, mem_univ c⟩
 have hadd := add_sum_erase (univ.erase cL) e.m hcm
 have her2 : ((univ.erase cL).erase c).card = 5 := by
   rw [ceom hcm, ceom (mem_univ cL), cuniv, cfin]
 have hrest : 10 <= ∑ x ∈ (univ.erase cL).erase c, e.m x := by
   calc 10 = ∑ _x ∈ (univ.erase cL).erase c, 2 := by simp [her2]
     _ <= _ := sls fun x hx => hge2 x (memp (mme hx)).1
 have hm2 : e.m c = 2 := by have := hge2 c hne; omega
 have hme := m_equivs (e.ha_le2 c) (e.hw_eq c) (e.hw_ge3 c)
 have hw6 : 6 <= e.w c := hme.2.2.2.1.mp (by dsimp only [P3Env.m] at hm2; omega)
 have hw8 : e.w c <= 8 := by by_contra hgt; have := hme.2.2.2.2.1.mpr (by omega); dsimp only [P3Env.m] at hm2; omega
 have hcap2 : cap1 e c = 2 := by dsimp only [cap1]; rw [if_neg (by omega), if_pos hw8]
 exact ⟨hm2, hw6, hw8, hcap2⟩
private lemma sched_branchB_lg1 (e : P3Env) (hLg1 : (univ.filter fun c : Fin 7 => e.w c <= 4).card = 1)
   (T : (Finset (Fin 13))) (hTP : T ⊆ e.P) (hsT : e.s ∈ T)
   (hT_spec :
     (T = {e.s} /\ (∀ v ∈ e.P, v ≠ e.s -> 8 <= e.d2 v) /\ (e.P.card = 3 -> ∀ v ∈ e.P, e.d2 v = 9)) \/
     (∃ y2 ∈ e.P, e.s ≠ y2 /\ T = {e.s, y2} /\
       (e.d2 e.s = 7 \/ e.d2 y2 = 7 \/ (univ.filter fun u : Fin 13 => u ∉ e.P /\ e.d4 u = 0).card <= 1) /\
       (∀ u ∈ e.P, u ∉ T -> e.d2 u = 9 -> (∀ v ∈ e.P, e.d2 v ≠ 7) -> ∀ v ∈ e.P, 9 <= e.d2 v))) :
   ∃ A : Fin 7 -> (Finset (Fin 13)),
     (∀ c, A c ⊆ e.P) /\
     (∀ c, ∀ v ∈ A c, 1 <= e.avail v c) /\
     (∀ v ∈ e.P, (univ.filter fun c : Fin 7 => v ∈ A c).card = (if v ∈ T then e.d2 v - 6 else e.d2 v - 5)) /\
     (∀ c, (A c).card <= cap1 e c) /\
     (∀ v ∈ e.P, ∀ j1 j2 : Fin 7, j1 ≠ j2 ->
       v ∈ A j1 -> 1 <= e.avail v j2 -> v ∉ A j2 -> (A j2).card + 1 <= cap1 e j2 ->
       (A j1).card + 100 * e.avail v j2 <= ((A j2).card + 1) + 100 * e.avail v j1) := by
 obtain ⟨cL, hcLw, hrest⟩ := lg1_struct e hLg1
 let needT : Fin 13 -> ℕ := fun v => if v ∈ T then e.d2 v - 6 else e.d2 v - 5
 have hneed_le : ∀ v ∈ e.P, needT v <= (univ.filter fun c : Fin 7 => 1 <= e.avail v c).card := fun v hvP => by
   have h1 := e.hneed_le v hvP
   have hnt : needT v <= e.need v := by
     dsimp only [needT, P3Env.need]; by_cases h1' : v ∈ T
     · rw [if_pos h1']; by_cases h2' : v = e.s <;> simp [h2'] <;> omega
     · rw [if_neg h1']; have h2' : v ≠ e.s := fun h => h1' (h ▸ hsT); rw [if_neg h2']
   exact hnt.trans h1
 have hex0 : ∃ A : Fin 7 -> (Finset (Fin 13)),
     (∀ c, A c ⊆ e.P) /\ (∀ c, ∀ v ∈ A c, 1 <= e.avail v c) /\
     (∀ v ∈ e.P, (univ.filter fun c : Fin 7 => v ∈ A c).card = needT v) /\
     (∀ c, (A c).card <= cap1 e c) := by
   refine exists_sched_of_hall e.P e.avail needT (cap1 e) hneed_le ?_
   intro U hUcap _ _
   have hcL_not : cL ∉ U := fun hcLU => by
     have h1 := hUcap cL hcLU
     have hcapL : cap1 e cL = 3 := by dsimp only [cap1]; rw [if_pos hcLw]
     have hP3 : e.P.card <= 3 := e.hP3
     omega
   have hU_le6 : U.card <= 6 := by
     have hsub : U ⊆ univ.erase cL := fun c hc => memr ⟨fun h => hcL_not (h ▸ hc), mem_univ c⟩
     exact (clc hsub).trans (by rw [ceom (mem_univ cL), cuniv, cfin])
   have hU_sum : ∑ c ∈ U, cap1 e c = 2 * U.card := by
     calc ∑ c ∈ U, cap1 e c = ∑ _c ∈ U, 2 := sum_congr rfl fun c hc => (hrest c (fun h => hcL_not (h ▸ hc))).2.2.2
       _ = 2 * U.card := by simp [mul_comm]
   rw [hU_sum]
   have hout_card : (univ \ U).card = 7 - U.card := by
     rw [csds (suniv _), cuniv, cfin]
   have hpos_out : ∀ v ∈ e.P,
       (7 - U.card) - (e.d4 v + e.d3 v) - (if e.d2 v <= 8 then 1 else 0) <=
       (univ.filter fun c : Fin 7 => c ∉ U /\ 1 <= e.avail v c).card := fun v hvP => by
     let out := univ \ U
     let Z := out.filter fun c => v ∉ e.S c /\ e.avail v c = 0
     have hZ_le : Z.card <= if e.d2 v <= 8 then 1 else 0 := by
       by_cases hd8 : e.d2 v <= 8
       · rw [if_pos hd8]; by_contra hgt
         obtain ⟨c1, hc1⟩ := cp_p (by omega : 0 < Z.card)
         obtain ⟨c2, hc2⟩ := cp_p (by rw [ceom hc1]; omega : 0 < (Z.erase c1).card)
         have hne := (memp hc2).1.symm; have hc2Z := mme hc2
         have hm_le2 : ∀ c : Fin 7, e.m c <= 2 := fun c => by
           by_cases hL : c = cL
           · rw [hL]; have := (m_equivs (e.ha_le2 cL) (e.hw_eq cL) (e.hw_ge3 cL)).2.2.1.mpr hcLw; dsimp only [P3Env.m]; omega
           · exact (hrest c hL).1.le
         have hp := e.hzero_pair v c1 c2 hne (mfp hc1).2.1 (mfp hc2Z).2.1 (mfp hc1).2.2 (mfp hc2Z).2.2
         have h7 : 7 <= e.d2 v := (mfp hvP).2; have := hm_le2 c1; have := hm_le2 c2; nlinarith
       · rw [if_neg hd8, Nat.le_zero, card_eq_zero, eq_empty_iff_forall_notMem]; intro c hc
         have hwc8 : e.w c <= 8 := by
           by_cases hL : c = cL; rw [hL]; omega; exact (hrest c hL).2.2.1
         have hw := e.hzero_w v c (mfp hc).2.1 (mfp hc).2.2; omega
     have hsub : out \ ((out.filter fun c => v ∈ e.S c) ∪ Z) ⊆ univ.filter fun c : Fin 7 => c ∉ U /\ 1 <= e.avail v c := fun c hc => by
       obtain ⟨hco, hnot⟩ := msdp hc
       have hcnU : c ∉ U := (msdp hco).2
       have hvS : v ∉ e.S c := fun hS => hnot (mul_ _ (mfr ⟨hco, hS⟩))
       have hav : 1 <= e.avail v c := by by_contra h0; exact hnot (mur_ _ (mfr ⟨hco, hvS, by omega⟩))
       exact mfr ⟨mem_univ c, hcnU, hav⟩
     have hsd : out.card - (out.filter fun c => v ∈ e.S c).card - Z.card <=
         (out \ ((out.filter fun c => v ∈ e.S c) ∪ Z)).card := by
       have h1 := csdi out ((out.filter fun c => v ∈ e.S c) ∪ Z)
       have h2 := cul (out.filter fun c => v ∈ e.S c) Z
       have h3 : (out ∩ ((out.filter fun c => v ∈ e.S c) ∪ Z)).card <= ((out.filter fun c => v ∈ e.S c) ∪ Z).card := clc inter_subset_right
       omega
     have hinS : (out.filter fun c => v ∈ e.S c).card <= e.d4 v + e.d3 v := by
       rw [← e.hinS_eq v]; exact clc fun c hc => mfr ⟨mem_univ c, (mfp hc).2⟩
     have h4 := clc hsub; change out.card = 7 - U.card at hout_card; omega
   have hex_le_v : ∀ v ∈ e.P, needT v - (univ.filter fun c : Fin 7 => c ∉ U /\ 1 <= e.avail v c).card <=
       (if U.card <= 1 then 0 else if e.d2 v = 12 then U.card - 1 else if U.card = 6 then 4 else min (U.card - 1) 3) := fun v hvP => by
     have hp := hpos_out v hvP
     dsimp only [needT]
     rcases e.htypes v hvP with ⟨h4,h3,h2⟩ | ⟨h4,h3,h2⟩ | ⟨h4,h3,h2⟩ | ⟨h4,h3,h2⟩ | ⟨h4,h3,h2⟩
     · have hvs : v = e.s := e.hs10 v hvP (by change 10 <= e.d2 v; omega)
       rw [h4, h3, h2] at hp; rw [if_pos (hvs ▸ hsT), h2]; simp only [Nat.reduceLeDiff, ↓reduceIte, add_zero, Nat.sub_zero] at hp; split_ifs <;> omega
     · have hvs : v = e.s := e.hs10 v hvP (by change 10 <= e.d2 v; omega)
       rw [h4, h3, h2] at hp; rw [if_pos (hvs ▸ hsT), h2]; simp only [Nat.reduceLeDiff, ↓reduceIte, zero_add, Nat.sub_zero] at hp; split_ifs <;> omega
     · rw [h4, h3, h2] at hp; rw [h2]; simp only [Nat.reduceLeDiff, ↓reduceIte, add_zero, Nat.sub_zero] at hp; split_ifs <;> omega
     · rw [h4, h3, h2] at hp; rw [h2]; simp only [le_refl, ↓reduceIte, zero_add] at hp; split_ifs <;> omega
     · rw [h4, h3, h2] at hp; rw [h2]; simp only [Nat.reduceLeDiff, ↓reduceIte] at hp; split_ifs <;> omega
   have hex_T_u4 : U.card = 4 -> ∀ v ∈ e.P, v ∈ T -> e.d2 v ≠ 12 ->
       needT v - (univ.filter fun c : Fin 7 => c ∉ U /\ 1 <= e.avail v c).card <= 2 := fun hU4 v hvP hvT h12 => by
     have hp := hpos_out v hvP; rw [hU4] at hp
     dsimp only [needT]; rw [if_pos hvT]
     rcases e.htypes v hvP with ⟨h4,h3,h2⟩ | ⟨h4,h3,h2⟩ | ⟨h4,h3,h2⟩ | ⟨h4,h3,h2⟩ | ⟨h4,h3,h2⟩
     · omega
     · rw [h4, h3, h2] at hp; simp only [Nat.reduceLeDiff, ↓reduceIte, zero_add, Nat.sub_zero] at hp; omega
     · rw [h4, h3, h2] at hp; simp only [Nat.reduceLeDiff, ↓reduceIte, add_zero, Nat.sub_zero] at hp; omega
     · omega
     · omega
   have hsP : e.s ∈ e.P := e.hsP
   have hP_er : (e.P.erase e.s).card <= 2 := by rw [ceom hsP]; have := e.hP3; change e.P.card <= 3 at this; omega
   by_cases hU3 : U.card <= 3
   · have hsum_le : ∑ v ∈ e.P, (needT v - (univ.filter fun c : Fin 7 => c ∉ U /\ 1 <= e.avail v c).card) <=
         ∑ _v ∈ e.P, (if U.card <= 1 then 0 else U.card - 1) :=
       sls fun v hvP => by
         have h := hex_le_v v hvP; split_ifs at h ⊢ <;> omega
     simp only [sum_const, smul_eq_mul] at hsum_le
     have hP3 : e.P.card <= 3 := e.hP3
     have hmul : e.P.card * (if U.card <= 1 then 0 else U.card - 1) <= 3 * (if U.card <= 1 then 0 else U.card - 1) :=
       Nat.mul_le_mul_right _ hP3
     split_ifs at hsum_le hmul <;> omega
   · by_cases hU4 : U.card = 4
     · rw [← add_sum_erase e.P _ hsP]
       by_cases hs12 : e.d2 e.s = 12
       · have h1 := hex_le_v e.s hsP; rw [hU4] at h1; simp only [Nat.reduceLeDiff, ↓reduceIte, hs12] at h1
         by_cases hcard1 : (e.P.erase e.s).card <= 1
         · have h2 : ∑ v ∈ e.P.erase e.s, (needT v - (univ.filter fun c : Fin 7 => c ∉ U /\ 1 <= e.avail v c).card) <=
               ∑ _v ∈ e.P.erase e.s, 3 := sls fun v hv => by
                 have hvP := mme hv; have hne := (memp hv).1
                 have h12 : e.d2 v ≠ 12 := fun h => hne (e.hs10 v hvP (by change 10 <= e.d2 v; omega))
                 have h := hex_le_v v hvP; rw [hU4] at h; simp only [Nat.reduceLeDiff, ↓reduceIte, h12] at h; split_ifs at h <;> omega
           simp only [sum_const, smul_eq_mul] at h2; omega
         · have hP3 : e.P.card = 3 := by rw [ceom hsP] at hcard1; have := e.hP3; change e.P.card <= 3 at this; omega
           rcases hT_spec with ⟨_, _, hall9⟩ | ⟨y2, hy2P, hsy2, hTeq, _, _⟩
           · have := hall9 hP3 e.s hsP; omega
           · have hy2er : y2 ∈ e.P.erase e.s := memr ⟨hsy2.symm, hy2P⟩
             rw [← add_sum_erase (e.P.erase e.s) _ hy2er]
             have hy2_ne12 : e.d2 y2 ≠ 12 := fun h => hsy2 (e.hs10 y2 hy2P (by change 10 <= e.d2 y2; omega)).symm
             have h2 := hex_T_u4 hU4 y2 hy2P (hTeq ▸ mim (mss _)) hy2_ne12
             have her1 : ((e.P.erase e.s).erase y2).card = 1 := by rw [ceom hy2er, ceom hsP, hP3]
             have h3 : ∑ v ∈ (e.P.erase e.s).erase y2, (needT v - (univ.filter fun c : Fin 7 => c ∉ U /\ 1 <= e.avail v c).card) <= 3 := by
               calc _ <= ∑ _v ∈ (e.P.erase e.s).erase y2, 3 := sls fun v hv => by
                       have hvP := mme (mme hv); have hne := (memp (mme hv)).1
                       have h12 : e.d2 v ≠ 12 := fun h => hne (e.hs10 v hvP (by change 10 <= e.d2 v; omega))
                       have h := hex_le_v v hvP; rw [hU4] at h; simp only [Nat.reduceLeDiff, ↓reduceIte, h12] at h; split_ifs at h <;> omega
                 _ = 3 := by simp [her1]
             omega
       · have h1 := hex_T_u4 hU4 e.s hsP hsT hs12
         have h2 : ∑ v ∈ e.P.erase e.s, (needT v - (univ.filter fun c : Fin 7 => c ∉ U /\ 1 <= e.avail v c).card) <=
             ∑ _v ∈ e.P.erase e.s, 3 := sls fun v hv => by
               have hvP := mme hv; have hne := (memp hv).1
               have h12 : e.d2 v ≠ 12 := fun h => hne (e.hs10 v hvP (by change 10 <= e.d2 v; omega))
               have h := hex_le_v v hvP; rw [hU4] at h; simp only [Nat.reduceLeDiff, ↓reduceIte, h12] at h; split_ifs at h <;> omega
         simp only [sum_const, smul_eq_mul] at h2; omega
     · by_cases hU5 : U.card = 5
       · rw [← add_sum_erase e.P _ hsP]
         have h1 := hex_le_v e.s hsP; rw [hU5] at h1; simp only [Nat.reduceLeDiff, ↓reduceIte] at h1
         have h2 : ∑ v ∈ e.P.erase e.s, (needT v - (univ.filter fun c : Fin 7 => c ∉ U /\ 1 <= e.avail v c).card) <=
             ∑ _v ∈ e.P.erase e.s, 3 := sls fun v hv => by
               have hvP := mme hv; have hne := (memp hv).1
               have h12 : e.d2 v ≠ 12 := fun h => hne (e.hs10 v hvP (by change 10 <= e.d2 v; omega))
               have h := hex_le_v v hvP; rw [hU5] at h; simp only [Nat.reduceLeDiff, ↓reduceIte, h12] at h; split_ifs at h <;> omega
         simp only [sum_const, smul_eq_mul] at h2
         split_ifs at h1 <;> omega
       · have hU6 : U.card = 6 := by omega
         rw [← add_sum_erase e.P _ hsP]
         by_cases hs12 : e.d2 e.s = 12
         · have h1 := hex_le_v e.s hsP; rw [hU6] at h1; simp only [Nat.reduceLeDiff, ↓reduceIte, hs12] at h1
           have hns_sum : ∑ v ∈ e.P.erase e.s, (needT v - (univ.filter fun c : Fin 7 => c ∉ U /\ 1 <= e.avail v c).card) <= 7 := by
             have hle_need : ∑ v ∈ e.P.erase e.s, (needT v - (univ.filter fun c : Fin 7 => c ∉ U /\ 1 <= e.avail v c).card) <=
                 ∑ v ∈ e.P.erase e.s, needT v := sls fun _ _ => Nat.sub_le _ _
             have hle7 : ∑ v ∈ e.P.erase e.s, needT v <= 7 := by
               by_cases hcard1 : (e.P.erase e.s).card <= 1
               · calc ∑ v ∈ e.P.erase e.s, needT v <= ∑ _v ∈ e.P.erase e.s, 4 := sls fun v hv => by
                       have hvP := mme hv; have hne := (memp hv).1
                       have hle9 : e.d2 v <= 9 := by by_contra hgt; exact hne (e.hs10 v hvP (by change 10 <= e.d2 v; omega))
                       dsimp only [needT]; split_ifs <;> omega
                   _ = (e.P.erase e.s).card * 4 := by simp
                   _ <= 7 := by omega
               · have hP3 : e.P.card = 3 := by rw [ceom hsP] at hcard1; have := e.hP3; change e.P.card <= 3 at this; omega
                 rcases hT_spec with ⟨_, _, hall9⟩ | ⟨y2, hy2P, hsy2, hTeq, _, _⟩
                 · have := hall9 hP3 e.s hsP; omega
                 · have hy2er : y2 ∈ e.P.erase e.s := memr ⟨hsy2.symm, hy2P⟩
                   rw [← add_sum_erase (e.P.erase e.s) needT hy2er]
                   have hy2_le3 : needT y2 <= 3 := by
                     have hle9 : e.d2 y2 <= 9 := by by_contra hgt; exact hsy2 (e.hs10 y2 hy2P (by change 10 <= e.d2 y2; omega)).symm
                     dsimp only [needT]; rw [if_pos (hTeq ▸ mim (mss _))]; omega
                   have her1 : ((e.P.erase e.s).erase y2).card = 1 := by rw [ceom hy2er, ceom hsP, hP3]
                   have hrest4 : ∑ v ∈ (e.P.erase e.s).erase y2, needT v <= 4 := by
                     calc ∑ v ∈ (e.P.erase e.s).erase y2, needT v <= ∑ _v ∈ (e.P.erase e.s).erase y2, 4 := sls fun v hv => by
                           have hvP := mme (mme hv)
                           have hne := (memp (mme hv)).1
                           have hle9 : e.d2 v <= 9 := by by_contra hgt; exact hne (e.hs10 v hvP (by change 10 <= e.d2 v; omega))
                           dsimp only [needT]; split_ifs <;> omega
                       _ = 4 := by simp [her1]
                   omega
             exact hle_need.trans hle7
           omega
         · have hs_le4 : needT e.s - (univ.filter fun c : Fin 7 => c ∉ U /\ 1 <= e.avail e.s c).card <= 4 := by
             have hs_le10 : e.d2 e.s <= 10 := by
               rcases e.htypes e.s hsP with ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ <;> omega
             dsimp only [needT]; rw [if_pos hsT]; omega
           have hns_le8 : ∑ v ∈ e.P.erase e.s, (needT v - (univ.filter fun c : Fin 7 => c ∉ U /\ 1 <= e.avail v c).card) <= 8 := by
             calc ∑ v ∈ e.P.erase e.s, (needT v - (univ.filter fun c : Fin 7 => c ∉ U /\ 1 <= e.avail v c).card)
                 <= ∑ _v ∈ e.P.erase e.s, 4 := sls fun v hv => by
                   have hvP := mme hv; have hne := (memp hv).1
                   have hle9 : e.d2 v <= 9 := by by_contra hgt; exact hne (e.hs10 v hvP (by change 10 <= e.d2 v; omega))
                   dsimp only [needT]; split_ifs <;> omega
               _ = (e.P.erase e.s).card * 4 := by simp
               _ <= 8 := by omega
           omega
 obtain ⟨A, hAsub, hAav, hAdeg, hAcap, _, hPhi⟩ :=
   exists_Phi_min_schedule_gen (k := 7) (by omega) e.P e.avail needT (cap1 e)
     (fun v c => by
       by_cases hvS : v ∈ e.S c
       · rw [P3Env.avail, card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun x hx =>
           dl_p (mfp hx).2 (mfp (mfp hx).1).2.2 hvS)]; omega
       · have := avail_le_12_sub_w e v c hvS; omega)
     1 100 ∅ (fun _ => ∅)
     (by obtain ⟨A, h1, h2, h3, h4⟩ := hex0; exact ⟨A, h1, h2, h3, h4, fun _ h => absurd h (nme _)⟩)
 exact ⟨A, hAsub, hAav, hAdeg, hAcap, fun v hvP j1 j2 hne hv1 hav2 hv2 hcap2 => by
   have h := hPhi v hvP j1 j2 hne (nme j1) (nme j2) hv1 hav2 hv2 hcap2; omega⟩
private lemma branchB_cL_not_mem_R (e : P3Env) (T : (Finset (Fin 13))) (hsT : e.s ∈ T)
   (A : Fin 7 -> (Finset (Fin 13))) (hAsub : ∀ c, A c ⊆ e.P) (hAav : ∀ c, ∀ v ∈ A c, 1 <= e.avail v c)
   (hAdeg : ∀ v ∈ e.P, (univ.filter fun c : Fin 7 => v ∈ A c).card = (if v ∈ T then e.d2 v - 6 else e.d2 v - 5))
   (R : Finset (Fin 7)) (hstuck : ∀ c ∈ R, ¬ CanLastP3 e A R c)
   {cL : Fin 7} (hcLw : e.w cL <= 4) : cL ∉ R := by
 intro hcLR
 have hdeg_le : ∀ v ∈ A cL, ((R.erase cL).filter fun c' => v ∈ A c').card + 1 <=
     (if v ∈ T then e.d2 v - 6 else e.d2 v - 5) := fun v hv => by
   have h1 : (R.filter fun c' => v ∈ A c').card <= (univ.filter fun c' : Fin 7 => v ∈ A c').card :=
     clc fun c hc => mfr ⟨mem_univ c, (mfp hc).2⟩
   have h2 : (R.erase cL).filter (fun c' => v ∈ A c') = (R.filter fun c' => v ∈ A c').erase cL := by
     ext c; simp [mem_filter, mem_erase, and_assoc]
   have hpos : 1 <= (R.filter fun c' => v ∈ A c').card := cp_r ⟨cL, mfr ⟨hcLR, hv⟩⟩
   rw [hAdeg v (hAsub cL hv)] at h1
   rw [h2, ceom (mfr ⟨hcLR, hv⟩)]; omega
 have hav_ge : ∀ v ∈ A cL, e.d2 v - 4 <= e.avail v cL := fun v hv => by
   have hvS : v ∉ e.S cL := not_mem_S_of_avail_pos e.L (e.S cL) v (hAav cL v hv)
   have h := avail_L2_ge_sub_card e.L e.hlin v (e.S cL) hvS
   rw [← e.hw_def cL] at h; change e.d2 v - e.w cL <= e.avail v cL at h; omega
 have hle3 : (A cL).card <= 3 := (clc (hAsub cL)).trans e.hP3
 rcases (by omega : (A cL).card = 0 \/ (A cL).card = 1 \/ (A cL).card = 2 \/ (A cL).card = 3) with h0 | h1 | h2 | h3
 · exact hstuck cL hcLR ⟨0, Fin.elim0, fun i => Fin.elim0 i, by simp [card_eq_zero.mp h0], fun i => Fin.elim0 i⟩
 · obtain ⟨v0, hv0eq⟩ := ce1p h1
   have hv0 : v0 ∈ A cL := hv0eq ▸ mss v0
   refine hstuck cL hcLR ⟨1, fun _ => v0, fun i j _ => Fin.ext (by omega), ?_, fun i => ?_⟩
   · rw [hv0eq]; ext x; simp
   · have hd := hdeg_le v0 hv0; have ha := hav_ge v0 hv0; have h7 : 7 <= e.d2 v0 := (mfp (hAsub cL hv0)).2
     have hi0 : (i : ℕ) = 0 := by omega
     change (i : ℕ) + 1 + ((R.erase cL).filter fun c' => v0 ∈ A c').card <= e.avail v0 cL
     rw [hi0]; split_ifs at hd <;> omega
 · obtain ⟨v0, v1, h01, heq⟩ := ce2p h2
   have hv0 : v0 ∈ A cL := heq ▸ mis _ _
   have hv1 : v1 ∈ A cL := heq ▸ mim (mss _)
   let f : Fin 2 -> Fin 13 := ![v0, v1]
   refine hstuck cL hcLR ⟨2, f, fun i j hEq => by fin_cases i <;> fin_cases j <;> simp [f] at hEq ⊢ <;> first | exact absurd hEq h01 | exact absurd hEq.symm h01, ?_, fun i => ?_⟩
   · rw [heq]; ext x; simp only [mem_insert, mem_singleton, mem_image, mem_univ, true_and, Fin.exists_fin_two, f]; constructor
     · rintro (rfl | rfl); exact Or.inl rfl; exact Or.inr rfl
     · rintro (h | h); exact Or.inl h.symm; exact Or.inr h.symm
   · fin_cases i
     · change 1 + ((R.erase cL).filter fun c' => v0 ∈ A c').card <= e.avail v0 cL
       have hd := hdeg_le v0 hv0; have ha := hav_ge v0 hv0; have h7 : 7 <= e.d2 v0 := (mfp (hAsub cL hv0)).2
       split_ifs at hd <;> omega
     · change 2 + ((R.erase cL).filter fun c' => v1 ∈ A c').card <= e.avail v1 cL
       have hd := hdeg_le v1 hv1; have ha := hav_ge v1 hv1; have h7 : 7 <= e.d2 v1 := (mfp (hAsub cL hv1)).2
       split_ifs at hd <;> omega
 · have hPeq : A cL = e.P := eoscl (hAsub cL) (by have := e.hP3; change e.P.card <= 3 at this; omega)
   have hsA : e.s ∈ A cL := hPeq.symm ▸ e.hsP
   have her2 : ((A cL).erase e.s).card = 2 := by rw [ceom hsA, h3]
   obtain ⟨v0, v1, h01, hereq⟩ := ce2p her2
   have hv0m : v0 ∈ (A cL).erase e.s := hereq ▸ mis _ _
   have hv1m : v1 ∈ (A cL).erase e.s := hereq ▸ mim (mss _)
   have h0s : v0 ≠ e.s := (memp hv0m).1; have h1s : v1 ≠ e.s := (memp hv1m).1
   have hv0 : v0 ∈ A cL := mme hv0m; have hv1 : v1 ∈ A cL := mme hv1m
   have hAeq : A cL = {v0, v1, e.s} := by
     refine (eoscl (isub hv0 (isub hv1 (ssir hsA))) ?_).symm
     rw [cinm (by simp [h01, h0s]), cpair h1s, h3]
   let f : Fin 3 -> Fin 13 := ![v0, v1, e.s]
   refine hstuck cL hcLR ⟨3, f, ?_, ?_, fun i => ?_⟩
   · intro i j hEq; fin_cases i <;> fin_cases j <;> simp [f] at hEq ⊢ <;> first | exact absurd hEq h01 | exact absurd hEq.symm h01 | exact absurd hEq h0s | exact absurd hEq.symm h0s | exact absurd hEq h1s | exact absurd hEq.symm h1s
   · rw [hAeq]; ext x; simp only [mem_insert, mem_singleton, mem_image, mem_univ, true_and]; constructor
     · rintro (rfl | rfl | rfl)
       · exact ⟨0, rfl⟩
       · exact ⟨1, rfl⟩
       · exact ⟨2, rfl⟩
     · rintro ⟨i, hi⟩; fin_cases i <;> simp [f] at hi <;> simp [hi]
   · fin_cases i
     · change 1 + ((R.erase cL).filter fun c' => v0 ∈ A c').card <= e.avail v0 cL
       have hd := hdeg_le v0 hv0; have ha := hav_ge v0 hv0; have h7 : 7 <= e.d2 v0 := (mfp (hAsub cL hv0)).2
       split_ifs at hd <;> omega
     · change 2 + ((R.erase cL).filter fun c' => v1 ∈ A c').card <= e.avail v1 cL
       have hd := hdeg_le v1 hv1; have ha := hav_ge v1 hv1; have h7 : 7 <= e.d2 v1 := (mfp (hAsub cL hv1)).2
       split_ifs at hd <;> omega
     · change 3 + ((R.erase cL).filter fun c' => e.s ∈ A c').card <= e.avail e.s cL
       have hd := hdeg_le e.s hsA; rw [if_pos hsT] at hd
       have ha := hav_ge e.s hsA; have h7 : 7 <= e.d2 e.s := (mfp (hAsub cL hsA)).2; omega
private lemma branchB_pair_union (e : P3Env) (T : (Finset (Fin 13)))
   (A : Fin 7 -> (Finset (Fin 13))) (hAav : ∀ c, ∀ v ∈ A c, 1 <= e.avail v c)
   (hAdeg : ∀ v ∈ e.P, (univ.filter fun c : Fin 7 => v ∈ A c).card = (if v ∈ T then e.d2 v - 6 else e.d2 v - 5))
   (R : Finset (Fin 7)) (hRm2 : ∀ c ∈ R, e.m c = 2)
   {v : Fin 13} (hvP : v ∈ e.P) :
   (R.filter fun c => v ∈ A c).card + 1 <= e.d2 v - 4 /\
   (∀ c1 ∈ R, ∀ c2 ∈ R, c1 ≠ c2 ->
     e.d2 v - 4 <= (((e.L.filter fun x => x.card = 2 /\ v ∈ x).biUnion fun x => x.erase v) \ e.S c1 ∪
       ((e.L.filter fun x => x.card = 2 /\ v ∈ x).biUnion fun x => x.erase v) \ e.S c2).card) /\
   (∀ c1 ∈ R, ∀ c2 ∈ R, c1 ≠ c2 -> v ∈ A c1 -> v ∈ A c2 -> e.d2 v - 4 <= e.avail v c1 + e.avail v c2) := by
 have hdeg_le : (R.filter fun c => v ∈ A c).card + 1 <= e.d2 v - 4 := by
   have h1 : (R.filter fun c => v ∈ A c).card <= (univ.filter fun c : Fin 7 => v ∈ A c).card :=
     clc fun c hc => mfr ⟨mem_univ c, (mfp hc).2⟩
   rw [hAdeg v hvP] at h1; have h7 : 7 <= e.d2 v := (mfp hvP).2; split_ifs at h1 <;> omega
 have hunion : ∀ c1 ∈ R, ∀ c2 ∈ R, c1 ≠ c2 ->
     e.d2 v - 4 <= (((e.L.filter fun x => x.card = 2 /\ v ∈ x).biUnion fun x => x.erase v) \ e.S c1 ∪
       ((e.L.filter fun x => x.card = 2 /\ v ∈ x).biUnion fun x => x.erase v) \ e.S c2).card := fun c1 h1 c2 h2 hne => by
   have hp := p3_union_pair e v c1 c2 hne
   rw [hRm2 c1 h1, hRm2 c2 h2] at hp; exact hp
 refine ⟨hdeg_le, hunion, fun c1 h1 c2 h2 hne hv1 hv2 => ?_⟩
 have hu := hunion c1 h1 c2 h2 hne
 have hle := cul (((e.L.filter fun x => x.card = 2 /\ v ∈ x).biUnion fun x => x.erase v) \ e.S c1)
   (((e.L.filter fun x => x.card = 2 /\ v ∈ x).biUnion fun x => x.erase v) \ e.S c2)
 have hc1 := card_N2_sdiff_eq_avail e.L e.hlin v (e.S c1) (not_mem_S_of_avail_pos e.L (e.S c1) v (hAav c1 v hv1))
 have hc2 := card_N2_sdiff_eq_avail e.L e.hlin v (e.S c2) (not_mem_S_of_avail_pos e.L (e.S c2) v (hAav c2 v hv2))
 change (((e.L.filter fun x => x.card = 2 /\ v ∈ x).biUnion fun x => x.erase v) \ e.S c1).card = e.avail v c1 at hc1
 change (((e.L.filter fun x => x.card = 2 /\ v ∈ x).biUnion fun x => x.erase v) \ e.S c2).card = e.avail v c2 at hc2
 omega
private lemma branchB_av1_char (e : P3Env) (_hLg1 : (univ.filter fun c : Fin 7 => e.w c <= 4).card = 1)
   (T : (Finset (Fin 13)))
   (A : Fin 7 -> (Finset (Fin 13))) (hAsub : ∀ c, A c ⊆ e.P) (hAav : ∀ c, ∀ v ∈ A c, 1 <= e.avail v c)
   (hAdeg : ∀ v ∈ e.P, (univ.filter fun c : Fin 7 => v ∈ A c).card = (if v ∈ T then e.d2 v - 6 else e.d2 v - 5))
   (hAcap : ∀ c, (A c).card <= cap1 e c)
   (hAphi : ∀ v ∈ e.P, ∀ j1 j2 : Fin 7, j1 ≠ j2 ->
     v ∈ A j1 -> 1 <= e.avail v j2 -> v ∉ A j2 -> (A j2).card + 1 <= cap1 e j2 ->
     (A j1).card + 100 * e.avail v j2 <= ((A j2).card + 1) + 100 * e.avail v j1)
   {cL : Fin 7} (hcLw : e.w cL <= 4)
   (hrest : ∀ c : Fin 7, c ≠ cL -> e.m c = 2 /\ 6 <= e.w c /\ e.w c <= 8 /\ cap1 e c = 2)
   {c : Fin 7} (hcneL : c ≠ cL) {v : Fin 13} (hvA : v ∈ A c) (hav1 : e.avail v c = 1) :
   e.d2 v <= 8 /\
   ((univ.erase cL).filter fun k : Fin 7 => v ∈ A k).card <= 2 /\
   (e.d2 v = 8 -> v ∉ e.S cL /\ v ∈ A cL) /\
   ((if v ∈ e.S cL then 5 else 4) - ((univ.erase cL).filter fun k : Fin 7 => v ∈ A k).card <=
     ((univ.erase cL).filter fun k : Fin 7 => v ∉ A k /\ (A k).card = 2).card) := by
 have hvP := hAsub c hvA
 have hvS : v ∉ e.S c := not_mem_S_of_avail_pos e.L (e.S c) v (hAav c v hvA)
 have hwc8 := (hrest c hcneL).2.2.1; have hwc6 := (hrest c hcneL).2.1
 have hbon := av_lb_full e v c hvS
 have hd8 : e.d2 v <= 8 := by
   by_contra hgt
   have hle12 : e.d2 v <= 12 := by
     rcases e.htypes v hvP with ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ <;> omega
   rcases (by omega : e.w c = 6 \/ e.w c = 7 \/ e.w c = 8) with hw | hw | hw
   · have := hbon.1 hw; omega
   · have := hbon.2.1 hw; omega
   · have := hbon.2.2.1 hw
     rcases e.htypes v hvP with ⟨h4,_,h⟩ | ⟨h4,_,h⟩ | ⟨h4,_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩
     · omega
     · omega
     · have h1 := e.hw_eq c; have h2 := e.ha_le2 c; have h3 := (hrest c hcneL).1; dsimp only [P3Env.m] at h3
       have h8b := hbon.2.2.1 hw; rw [h4] at h8b; simp only [le_refl, ↓reduceIte] at h8b
       have hn4_le : (univ.filter fun cL : Fin 7 => v ∈ e.S cL /\ e.w cL = 4).card <= 1 := (n3L_n4L_props e v).2.1.trans (by omega)
       omega
     · omega
     · omega
 have hv_in_cL : v ∉ e.S cL -> v ∈ A cL := fun hvSL => by
   by_contra hvnot
   have havL : 3 <= e.avail v cL := by
     have h := avail_L2_ge_sub_card e.L e.hlin v (e.S cL) hvSL
     rw [← e.hw_def cL] at h; change e.d2 v - e.w cL <= e.avail v cL at h
     have h7 : 7 <= e.d2 v := (mfp hvP).2; omega
   have hcapL : (A cL).card + 1 <= cap1 e cL := by
     have hsub : A cL ⊆ e.P.erase v := fun x hx => memr ⟨fun h => hvnot (h ▸ hx), hAsub cL hx⟩
     have h1 : (A cL).card <= (e.P.erase v).card := clc hsub
     rw [ceom hvP] at h1; have hP3 : e.P.card <= 3 := e.hP3
     dsimp only [cap1]; rw [if_pos hcLw]; omega
   have hphi := hAphi v hvP c cL hcneL hvA (by omega) hvnot hcapL
   have hle3 : (A cL).card <= 3 := (clc (hAsub cL)).trans e.hP3
   omega
 have hd8_cL : e.d2 v = 8 -> v ∉ e.S cL /\ v ∈ A cL := fun h8 => by
   have hvSL : v ∉ e.S cL := fun hS => by
     have htype8 : e.d4 v = 0 /\ e.d3 v = 2 := by
       rcases e.htypes v hvP with ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨h4,h3,_⟩ | ⟨_,_,h⟩ <;> omega
     have ⟨hn3, hn4, hsumL⟩ := n3L_n4L_props e v
     have hlgv : 1 <= (univ.filter fun c' : Fin 7 => v ∈ e.S c' /\ e.w c' = 3).card +
         (univ.filter fun c' : Fin 7 => v ∈ e.S c' /\ e.w c' = 4).card := by
       by_cases h3 : e.w cL = 3
       · have : 1 <= (univ.filter fun c' : Fin 7 => v ∈ e.S c' /\ e.w c' = 3).card := cp_r ⟨cL, mfr ⟨mem_univ cL, hS, h3⟩⟩; omega
       · have h4 : e.w cL = 4 := by have := e.hw_ge3 cL; omega
         have : 1 <= (univ.filter fun c' : Fin 7 => v ∈ e.S c' /\ e.w c' = 4).card := cp_r ⟨cL, mfr ⟨mem_univ cL, hS, h4⟩⟩; omega
     have hn3_pos : 1 <= (univ.filter fun c' : Fin 7 => v ∈ e.S c' /\ e.w c' = 3).card := by omega
     rcases (by omega : e.w c = 6 \/ e.w c = 7 \/ e.w c = 8) with hw | hw | hw
     · have := hbon.1 hw; omega
     · have := hbon.2.1 hw; omega
     · have := hbon.2.2.1 hw; omega
   exact ⟨hvSL, hv_in_cL hvSL⟩
 have hdeg_nl_eq : ((univ.erase cL).filter fun k : Fin 7 => v ∈ A k).card + (if v ∈ A cL then 1 else 0) =
     (univ.filter fun k : Fin 7 => v ∈ A k).card := by
   have h1 : (univ.erase cL).filter (fun k : Fin 7 => v ∈ A k) = (univ.filter fun k : Fin 7 => v ∈ A k).erase cL := by
     ext k; simp [mem_filter, mem_erase]
   rw [h1]; by_cases hm : v ∈ A cL
   · have hmem : cL ∈ univ.filter fun k : Fin 7 => v ∈ A k := mfr ⟨mem_univ cL, hm⟩
     rw [if_pos hm, ceom hmem]; have : 1 <= (univ.filter fun k : Fin 7 => v ∈ A k).card := cp_r ⟨cL, hmem⟩; omega
   · have hnot : cL ∉ univ.filter fun k : Fin 7 => v ∈ A k := fun h => hm (mfp h).2
     rw [if_neg hm, eenm hnot]; omega
 have hdeg_nl_le2 : ((univ.erase cL).filter fun k : Fin 7 => v ∈ A k).card <= 2 := by
   rw [hAdeg v hvP] at hdeg_nl_eq
   by_cases h8 : e.d2 v = 8
   · rw [if_pos (hd8_cL h8).2] at hdeg_nl_eq; split_ifs at hdeg_nl_eq <;> omega
   · have h7 : e.d2 v = 7 := by have := (mfp hvP).2; omega
     split_ifs at hdeg_nl_eq <;> omega
 have hfull_cnt : (if v ∈ e.S cL then 5 else 4) - ((univ.erase cL).filter fun k : Fin 7 => v ∈ A k).card <=
     ((univ.erase cL).filter fun k : Fin 7 => v ∉ A k /\ (A k).card = 2).card := by
   have hinS_eq2 : (univ.filter fun k : Fin 7 => v ∈ e.S k).card = 2 := by
     rw [e.hinS_eq v]; rcases e.htypes v hvP with ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨h4,h3,_⟩ | ⟨h4,h3,_⟩ <;> omega
   have hinS_nl : ((univ.erase cL).filter fun k : Fin 7 => v ∈ e.S k).card = 2 - (if v ∈ e.S cL then 1 else 0) := by
     have h1 : (univ.erase cL).filter (fun k : Fin 7 => v ∈ e.S k) = (univ.filter fun k : Fin 7 => v ∈ e.S k).erase cL := by
       ext k; simp [mem_filter, mem_erase]
     rw [h1]; by_cases hS : v ∈ e.S cL
     · have hmem : cL ∈ univ.filter fun k : Fin 7 => v ∈ e.S k := mfr ⟨mem_univ cL, hS⟩
       rw [if_pos hS, ceom hmem, hinS_eq2]
     · have hnot : cL ∉ univ.filter fun k : Fin 7 => v ∈ e.S k := fun h => hS (mfp h).2
       rw [if_neg hS, eenm hnot, hinS_eq2]
   let Good := (univ.erase cL).filter fun k : Fin 7 => v ∉ e.S k /\ v ∉ A k
   have hGood_sub : Good ⊆ (univ.erase cL).filter fun k : Fin 7 => v ∉ A k /\ (A k).card = 2 := fun k hk => by
     have hkneL := (memp (mfp hk).1).1
     have hvSk := (mfp hk).2.1; have hvkA := (mfp hk).2.2
     have hkc : k ≠ c := fun h => hvkA (h ▸ hvA)
     have havk2 : 2 <= e.avail v k := by
       have hp := p3_union_pair e v c k hkc.symm
       rw [(hrest c hcneL).1, (hrest k hkneL).1] at hp
       have hle := cul (((e.L.filter fun x => x.card = 2 /\ v ∈ x).biUnion fun x => x.erase v) \ e.S c)
         (((e.L.filter fun x => x.card = 2 /\ v ∈ x).biUnion fun x => x.erase v) \ e.S k)
       have hc1 := card_N2_sdiff_eq_avail e.L e.hlin v (e.S c) hvS
       have hc2 := card_N2_sdiff_eq_avail e.L e.hlin v (e.S k) hvSk
       change (((e.L.filter fun x => x.card = 2 /\ v ∈ x).biUnion fun x => x.erase v) \ e.S c).card = e.avail v c at hc1
       change (((e.L.filter fun x => x.card = 2 /\ v ∈ x).biUnion fun x => x.erase v) \ e.S k).card = e.avail v k at hc2
       have h7 : 7 <= e.d2 v := (mfp hvP).2; omega
     have hAk2 : (A k).card = 2 := by
       have hcapk : (A k).card <= 2 := by have := hAcap k; rw [(hrest k hkneL).2.2.2] at this; exact this
       by_contra hne
       have hphi := hAphi v hvP c k hkc.symm hvA (by omega) hvkA (by rw [(hrest k hkneL).2.2.2]; omega)
       have hAc2 : (A c).card <= 2 := by have := hAcap c; rw [(hrest c hcneL).2.2.2] at this; exact this
       omega
     exact mfr ⟨(mfp hk).1, hvkA, hAk2⟩
   have hGood_lb : 6 - ((univ.erase cL).filter fun k : Fin 7 => v ∈ e.S k).card -
       ((univ.erase cL).filter fun k : Fin 7 => v ∈ A k).card <= Good.card := by
     have hsub : (univ.erase cL) \ (((univ.erase cL).filter fun k : Fin 7 => v ∈ e.S k) ∪
         ((univ.erase cL).filter fun k : Fin 7 => v ∈ A k)) ⊆ Good := fun k hk => by
       obtain ⟨hkm, hnot⟩ := msdp hk
       exact mfr ⟨hkm, fun hS => hnot (mul_ _ (mfr ⟨hkm, hS⟩)), fun hA => hnot (mur_ _ (mfr ⟨hkm, hA⟩))⟩
     have h1 := csdi (univ.erase cL) (((univ.erase cL).filter fun k : Fin 7 => v ∈ e.S k) ∪
         ((univ.erase cL).filter fun k : Fin 7 => v ∈ A k))
     have h2 := cul ((univ.erase cL).filter fun k : Fin 7 => v ∈ e.S k) ((univ.erase cL).filter fun k : Fin 7 => v ∈ A k)
     have h3 : ((univ.erase cL) ∩ (((univ.erase cL).filter fun k : Fin 7 => v ∈ e.S k) ∪
         ((univ.erase cL).filter fun k : Fin 7 => v ∈ A k))).card <=
         (((univ.erase cL).filter fun k : Fin 7 => v ∈ e.S k) ∪ ((univ.erase cL).filter fun k : Fin 7 => v ∈ A k)).card := clc inter_subset_right
     have h6 : (univ.erase cL : Finset (Fin 7)).card = 6 := by rw [ceom (mem_univ cL), cuniv, cfin]
     have := clc hsub; omega
   have := clc hGood_sub; rw [hinS_nl] at hGood_lb; split_ifs at hGood_lb ⊢ <;> omega
 exact ⟨hd8, hdeg_nl_le2, hd8_cL, hfull_cnt⟩
private lemma branchB_at_most_one_av1 (e : P3Env) (hLg1 : (univ.filter fun c : Fin 7 => e.w c <= 4).card = 1)
   (T : (Finset (Fin 13))) (hTP : T ⊆ e.P) (_hsT : e.s ∈ T)
   (hT_spec :
     (T = {e.s} /\ (∀ v ∈ e.P, v ≠ e.s -> 8 <= e.d2 v) /\ (e.P.card = 3 -> ∀ v ∈ e.P, e.d2 v = 9)) \/
     (∃ y2 ∈ e.P, e.s ≠ y2 /\ T = {e.s, y2} /\
       (e.d2 e.s = 7 \/ e.d2 y2 = 7 \/ (univ.filter fun u : Fin 13 => u ∉ e.P /\ e.d4 u = 0).card <= 1) /\
       (∀ u ∈ e.P, u ∉ T -> e.d2 u = 9 -> (∀ v ∈ e.P, e.d2 v ≠ 7) -> ∀ v ∈ e.P, 9 <= e.d2 v)))
   (A : Fin 7 -> (Finset (Fin 13))) (hAsub : ∀ c, A c ⊆ e.P) (hAav : ∀ c, ∀ v ∈ A c, 1 <= e.avail v c)
   (hAdeg : ∀ v ∈ e.P, (univ.filter fun c : Fin 7 => v ∈ A c).card = (if v ∈ T then e.d2 v - 6 else e.d2 v - 5))
   (hAcap : ∀ c, (A c).card <= cap1 e c)
   (hAphi : ∀ v ∈ e.P, ∀ j1 j2 : Fin 7, j1 ≠ j2 ->
     v ∈ A j1 -> 1 <= e.avail v j2 -> v ∉ A j2 -> (A j2).card + 1 <= cap1 e j2 ->
     (A j1).card + 100 * e.avail v j2 <= ((A j2).card + 1) + 100 * e.avail v j1)
   {cL : Fin 7} (hcLw : e.w cL <= 4)
   (hrest : ∀ c : Fin 7, c ≠ cL -> e.m c = 2 /\ 6 <= e.w c /\ e.w c <= 8 /\ cap1 e c = 2)
   {v1 v2 : Fin 13} (h12 : v1 ≠ v2)
   {c1 c2 : Fin 7} (hc1 : c1 ≠ cL) (hc2 : c2 ≠ cL)
   (hv1A : v1 ∈ A c1) (hv2A : v2 ∈ A c2)
   (hav1 : e.avail v1 c1 = 1) (hav2 : e.avail v2 c2 = 1) : False := by
 have ⟨hd1, hdeg1, h8c1, hfc1⟩ := branchB_av1_char e hLg1 T A hAsub hAav hAdeg hAcap hAphi hcLw hrest hc1 hv1A hav1
 have ⟨hd2, hdeg2, h8c2, hfc2⟩ := branchB_av1_char e hLg1 T A hAsub hAav hAdeg hAcap hAphi hcLw hrest hc2 hv2A hav2
 have hv1P := hAsub c1 hv1A; have hv2P := hAsub c2 hv2A
 have hfull_has : ∀ u w : Fin 13, u ∈ e.P -> w ∈ e.P -> u ≠ w ->
     ∀ k : Fin 7, u ∉ A k -> (A k).card = 2 -> e.P.card = 3 /\ w ∈ A k := fun u w huP hwP huw k huk hAk2 => by
   have hsub : A k ⊆ e.P.erase u := fun x hx => memr ⟨fun h => huk (h ▸ hx), hAsub k hx⟩
   have h1 := clc hsub; rw [ceom huP] at h1; have hP3 : e.P.card <= 3 := e.hP3
   have hPe3 : e.P.card = 3 := by omega
   have hEq : A k = e.P.erase u := eoscl hsub (by rw [ceom huP, hPe3, hAk2])
   exact ⟨hPe3, hEq ▸ memr ⟨huw.symm, hwP⟩⟩
 have hcnt1_le2 : ((univ.erase cL).filter fun k : Fin 7 => v1 ∉ A k /\ (A k).card = 2).card <= 2 := by
   have hsub : ((univ.erase cL).filter fun k : Fin 7 => v1 ∉ A k /\ (A k).card = 2) ⊆
       (univ.erase cL).filter fun k : Fin 7 => v2 ∈ A k := fun k hk =>
     mfr ⟨(mfp hk).1, (hfull_has v1 v2 hv1P hv2P h12 k (mfp hk).2.1 (mfp hk).2.2).2⟩
   exact (clc hsub).trans hdeg2
 have hcnt2_le2 : ((univ.erase cL).filter fun k : Fin 7 => v2 ∉ A k /\ (A k).card = 2).card <= 2 := by
   have hsub : ((univ.erase cL).filter fun k : Fin 7 => v2 ∉ A k /\ (A k).card = 2) ⊆
       (univ.erase cL).filter fun k : Fin 7 => v1 ∈ A k := fun k hk =>
     mfr ⟨(mfp hk).1, (hfull_has v2 v1 hv2P hv1P h12.symm k (mfp hk).2.1 (mfp hk).2.2).2⟩
   exact (clc hsub).trans hdeg1
 have hboth_8_notT : ∀ (u : Fin 13) (c : Fin 7), u ∈ e.P -> c ≠ cL -> u ∈ A c -> e.avail u c = 1 -> e.d2 u <= 8 ->
     ((univ.erase cL).filter fun k : Fin 7 => u ∈ A k).card <= 2 ->
     (e.d2 u = 8 -> u ∉ e.S cL /\ u ∈ A cL) ->
     ((if u ∈ e.S cL then 5 else 4) - ((univ.erase cL).filter fun k : Fin 7 => u ∈ A k).card <= 2) ->
     e.d2 u = 8 /\ u ∉ T := fun u c huP hcne huA havu1 hdu hdegu h8u hfcu => by
   have hdeg_eq : ((univ.erase cL).filter fun k : Fin 7 => u ∈ A k).card + (if u ∈ A cL then 1 else 0) =
       (if u ∈ T then e.d2 u - 6 else e.d2 u - 5) := by
     rw [← hAdeg u huP]
     have h1 : (univ.erase cL).filter (fun k : Fin 7 => u ∈ A k) = (univ.filter fun k : Fin 7 => u ∈ A k).erase cL := by
       ext k; simp [mem_filter, mem_erase]
     rw [h1]; by_cases hm : u ∈ A cL
     · have hmem : cL ∈ univ.filter fun k : Fin 7 => u ∈ A k := mfr ⟨mem_univ cL, hm⟩
       rw [if_pos hm, ceom hmem]; have : 1 <= (univ.filter fun k : Fin 7 => u ∈ A k).card := cp_r ⟨cL, hmem⟩; omega
     · have hnot : cL ∉ univ.filter fun k : Fin 7 => u ∈ A k := fun h => hm (mfp h).2
       rw [if_neg hm, eenm hnot]; omega
   have hu_in_cL : u ∉ e.S cL -> u ∈ A cL := fun huSL => by
     by_contra hunot
     have h7 : 7 <= e.d2 u := (mfp huP).2
     have havL : 3 <= e.avail u cL := by
       have h := avail_L2_ge_sub_card e.L e.hlin u (e.S cL) huSL; rw [← e.hw_def cL] at h; change e.d2 u - e.w cL <= e.avail u cL at h; omega
     have hcapL : (A cL).card + 1 <= cap1 e cL := by
       have hsub : A cL ⊆ e.P.erase u := fun x hx => memr ⟨fun h => hunot (h ▸ hx), hAsub cL hx⟩
       have h1 := clc hsub; rw [ceom huP] at h1; have hP3 : e.P.card <= 3 := e.hP3
       dsimp only [cap1]; rw [if_pos hcLw]; omega
     have hphi := hAphi u huP c cL hcne huA (by omega) hunot hcapL
     have hle3 : (A cL).card <= 3 := (clc (hAsub cL)).trans e.hP3
     omega
   have h7 : 7 <= e.d2 u := (mfp huP).2
   have hnotS : u ∉ e.S cL := fun hS => by rw [if_pos hS] at hfcu; omega
   have hinA : u ∈ A cL := hu_in_cL hnotS
   rw [if_neg hnotS] at hfcu; rw [if_pos hinA] at hdeg_eq
   have hdeg2 : ((univ.erase cL).filter fun k : Fin 7 => u ∈ A k).card = 2 := by omega
   rw [hdeg2] at hdeg_eq
   refine ⟨by split_ifs at hdeg_eq <;> omega, fun huT => by rw [if_pos huT] at hdeg_eq; omega⟩
 have ⟨h1_8, h1_nT⟩ := hboth_8_notT v1 c1 hv1P hc1 hv1A hav1 hd1 hdeg1 h8c1 (hfc1.trans hcnt1_le2)
 have ⟨h2_8, h2_nT⟩ := hboth_8_notT v2 c2 hv2P hc2 hv2A hav2 hd2 hdeg2 h8c2 (hfc2.trans hcnt2_le2)
 have hP3 : e.P.card = 3 := by
   have hpos : 1 <= ((univ.erase cL).filter fun k : Fin 7 => v1 ∉ A k /\ (A k).card = 2).card := by
     rw [if_neg (h8c1 h1_8).1] at hfc1; omega
   obtain ⟨k, hk⟩ := cp_p hpos
   exact (hfull_has v1 v2 hv1P hv2P h12 k (mfp hk).2.1 (mfp hk).2.2).1
 rcases hT_spec with ⟨_, _, hall9⟩ | ⟨y2, hy2P, hsy2, hTeq, _, _⟩
 · have := hall9 hP3 v1 hv1P; omega
 · have hTsub : T ⊆ (e.P.erase v1).erase v2 := fun x hx =>
     memr ⟨fun h => h2_nT (h ▸ hx), memr ⟨fun h => h1_nT (h ▸ hx), hTP hx⟩⟩
   have h1 := clc hTsub
   have hv2er : v2 ∈ e.P.erase v1 := memr ⟨h12.symm, hv2P⟩
   rw [ceom hv2er, ceom hv1P, hP3, hTeq, cpair hsy2] at h1; omega
private lemma branchB_match_one (e : P3Env) (T : (Finset (Fin 13)))
   (A : Fin 7 -> (Finset (Fin 13))) (hAsub : ∀ c, A c ⊆ e.P) (hAav : ∀ c, ∀ v ∈ A c, 1 <= e.avail v c)
   (hAdeg : ∀ v ∈ e.P, (univ.filter fun c : Fin 7 => v ∈ A c).card = (if v ∈ T then e.d2 v - 6 else e.d2 v - 5))
   (R : Finset (Fin 7)) (hRm2 : ∀ c ∈ R, e.m c = 2)
   {v0 : Fin 13} (hPR : R.biUnion A = {v0}) :
   ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
     (∀ c, N_base c ⊆ e.L.filter fun x => x.card = 2) /\
     (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
     (∀ c, ∀ x ∈ N_base c, Disjoint x (e.S c)) /\
     (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
     (∀ c, c ∉ R -> N_base c = ∅) /\
     (∀ c ∈ R, ∀ v ∈ A c, ∃ x ∈ N_base c, v ∈ x) := by
 have hv0P : v0 ∈ e.P := by
   obtain ⟨c, hcR, hv0A⟩ := mbup (hPR.symm ▸ mss v0); exact hAsub c hv0A
 let C0 := R.filter fun c => v0 ∈ A c
 let N20 := (e.L.filter fun x => x.card = 2 /\ v0 ∈ x).biUnion fun x => x.erase v0
 have ⟨hdeg_le, hunion, _⟩ := branchB_pair_union e T A hAav hAdeg R hRm2 hv0P
 let X : ↑C0 -> (Finset (Fin 13)) := fun c => N20 \ e.S c.1
 have hhall : ∀ U : Finset ↑C0, U.card <= (U.biUnion X).card := fun U => by
   by_cases h0 : U.card = 0; omega
   by_cases h1 : U.card = 1
   · obtain ⟨c, rfl⟩ := ce1p h1; rw [csing, singleton_biUnion]
     have hcard := card_N2_sdiff_eq_avail e.L e.hlin v0 (e.S c.1)
       (not_mem_S_of_avail_pos e.L (e.S c.1) v0 (hAav c.1 v0 (mfp c.2).2))
     change (X c).card = e.avail v0 c.1 at hcard; have := hAav c.1 v0 (mfp c.2).2; omega
   · obtain ⟨c1, hc1⟩ := cp_p (by omega : 0 < U.card)
     obtain ⟨c2, hc2⟩ := cp_p (by rw [ceom hc1]; omega : 0 < (U.erase c1).card)
     have hne : c1.1 ≠ c2.1 := fun h => (memp hc2).1 (Subtype.ext h.symm)
     have hsub : X c1 ∪ X c2 ⊆ U.biUnion X := usub (sbum X hc1) (sbum X (mme hc2))
     have hu := hunion c1.1 (mfp c1.2).1 c2.1 (mfp c2.2).1 hne
     have hUle : U.card <= C0.card := (clc (suniv U)).trans (by rw [cuniv, Fintype.card_coe])
     have := clc hsub; change C0.card + 1 <= e.d2 v0 - 4 at hdeg_le; change e.d2 v0 - 4 <= (X c1 ∪ X c2).card at hu; omega
 obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective X).mp hhall
 let Nb : Fin 7 -> Finset (Finset (Fin 13)) := fun c => if hc : c ∈ C0 then {{v0, f ⟨c, hc⟩}} else ∅
 have he_ok : ∀ (c : Fin 7) (hc : c ∈ C0), ({v0, f ⟨c, hc⟩} : (Finset (Fin 13))) ∈ e.L /\
     ({v0, f ⟨c, hc⟩} : (Finset (Fin 13))).card = 2 /\ Disjoint ({v0, f ⟨c, hc⟩} : (Finset (Fin 13))) (e.S c) := fun c hc => by
   have hX := msdp (hf_mem ⟨c, hc⟩)
   obtain ⟨hL2, hcard2, _⟩ := edge_of_N2 e.L e.hlin hX.1
   refine ⟨hL2, hcard2, dlp fun u hu huS => ?_⟩
   rcases mimp hu with rfl | hu'
   · exact not_mem_S_of_avail_pos e.L (e.S c) u (hAav c u (mfp hc).2) huS
   · rw [msmp hu'] at huS; exact hX.2 huS
 refine ⟨Nb, ?_, ?_, ?_, ?_, ?_, ?_⟩
 · intro c x hx; dsimp only [Nb] at hx; split_ifs at hx with hc
   · rw [msmp hx]; exact mfr ⟨(he_ok c hc).1, (he_ok c hc).2.1⟩
   · exact absurd hx (nme x)
 · intro c e₁ h1 e₂ h2 hne; dsimp only [Nb] at h1 h2; split_ifs at h1 h2 with hc
   · exact absurd ((msmp h1).trans (msmp h2).symm) hne
   · exact absurd h1 (nme e₁)
 · intro c x hx; dsimp only [Nb] at hx; split_ifs at hx with hc
   · rw [msmp hx]; exact (he_ok c hc).2.2
   · exact absurd hx (nme x)
 · intro c1 c2 hne; refine dlp fun x h1 h2 => ?_
   dsimp only [Nb] at h1 h2; split_ifs at h1 with hc1 <;> split_ifs at h2 with hc2
   · have hEq : ({v0, f ⟨c1, hc1⟩} : (Finset (Fin 13))) = {v0, f ⟨c2, hc2⟩} := (msmp h1).symm.trans (msmp h2)
     have hf1 : f ⟨c1, hc1⟩ ≠ v0 := (edge_of_N2 e.L e.hlin (msdp (hf_mem ⟨c1, hc1⟩)).1).2.2
     have hfm : f ⟨c1, hc1⟩ ∈ ({v0, f ⟨c2, hc2⟩} : (Finset (Fin 13))) := hEq ▸ mim (mss _)
     rcases mimp hfm with h | h
     · exact hf1 h
     · exact hne (congrArg Subtype.val (hf_inj (msmp h)))
   · exact absurd h2 (nme x)
   · exact absurd h1 (nme x)
   · exact absurd h1 (nme x)
 · intro c hcR; dsimp only [Nb]; rw [dif_neg (fun h => hcR (mfp h).1)]
 · intro c hcR v hvA
   have hveq : v = v0 := msmp (hPR ▸ mbur ⟨c, hcR, hvA⟩)
   subst hveq; have hc0 : c ∈ C0 := mfr ⟨hcR, hvA⟩
   exact ⟨{v, f ⟨c, hc0⟩}, by dsimp only [Nb]; rw [dif_pos hc0]; exact mss _, mis _ _⟩
private lemma hall_two_vertex_match (Cp Cq : Finset (Fin 7))
   (Up Uq : Fin 7 -> (Finset (Fin 13)))
   (hp1 : ∀ c ∈ Cp, 1 <= (Up c).card)
   (hp2 : ∀ c1 ∈ Cp, ∀ c2 ∈ Cp, c1 ≠ c2 -> Cp.card + 1 <= (Up c1 ∪ Up c2).card)
   (hq1 : ∀ c ∈ Cq, 1 <= (Uq c).card)
   (hq12 : ∀ c ∈ Cp ∩ Cq, 2 <= (Uq c).card)
   (hq2 : ∀ c1 ∈ Cq, ∀ c2 ∈ Cq, c1 ≠ c2 -> Cq.card + 1 <= (Uq c1 ∪ Uq c2).card) :
   ∃ (fp : ↑Cp -> Fin 13) (fq : ↑Cq -> Fin 13),
     Function.Injective fp /\ (∀ c, fp c ∈ Up c.1) /\
     Function.Injective fq /\ (∀ c, fq c ∈ Uq c.1) /\
     ∀ (c : Fin 7) (hp : c ∈ Cp) (hq : c ∈ Cq), fp ⟨c, hp⟩ ≠ fq ⟨c, hq⟩ := by
 have hhall_p : ∀ S : Finset ↑Cp, S.card <= (S.biUnion fun c => Up c.1).card := fun S => by
   by_cases h0 : S.card = 0; omega
   by_cases h1 : S.card = 1
   · obtain ⟨c, rfl⟩ := ce1p h1; rw [csing, singleton_biUnion]; exact hp1 c.1 c.2
   · obtain ⟨c1, hc1⟩ := cp_p (by omega : 0 < S.card)
     obtain ⟨c2, hc2⟩ := cp_p (by rw [ceom hc1]; omega : 0 < (S.erase c1).card)
     have hne : c1.1 ≠ c2.1 := fun h => (memp hc2).1 (Subtype.ext h.symm)
     have hsub : Up c1.1 ∪ Up c2.1 ⊆ S.biUnion fun c => Up c.1 :=
       usub (sbum (fun c : ↑Cp => Up c.1) hc1)
         (sbum (fun c : ↑Cp => Up c.1) (mme hc2))
     have hSle : S.card <= Cp.card := (clc (suniv S)).trans (by rw [cuniv, Fintype.card_coe])
     have := hp2 c1.1 c1.2 c2.1 c2.2 hne; have := clc hsub; omega
 obtain ⟨fp, hfp_inj, hfp_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective (fun c : ↑Cp => Up c.1)).mp hhall_p
 let V : (↑Cp -> Fin 13) -> Fin 7 -> (Finset (Fin 13)) := fun f c =>
   if hp : c ∈ Cp then (Uq c).erase (f ⟨c, hp⟩) else Uq c
 have hV1 : ∀ (f : ↑Cp -> Fin 13) (c : Fin 7), c ∈ Cq -> 1 <= (V f c).card := fun f c hc => by
   dsimp only [V]; split_ifs with hp
   · have h2 := hq12 c (minr ⟨hp, hc⟩)
     by_cases hm : f ⟨c, hp⟩ ∈ Uq c
     · rw [ceom hm]; omega
     · rw [eenm hm]; omega
   · exact hq1 c hc
 have hV2 : ∀ (f : ↑Cp -> Fin 13) (c1 c2 : Fin 7), c1 ∈ Cq -> c2 ∈ Cq -> c1 ≠ c2 ->
     Cq.card - 1 <= (V f c1 ∪ V f c2).card := fun f c1 c2 h1 h2 hne => by
   have hu : Uq c1 ∪ Uq c2 ⊆ (V f c1 ∪ V f c2) ∪
       ((if hp1 : c1 ∈ Cp then ({f ⟨c1, hp1⟩} : (Finset (Fin 13))) else ∅) ∪
        (if hp2 : c2 ∈ Cp then ({f ⟨c2, hp2⟩} : (Finset (Fin 13))) else ∅)) := fun x hx => by
     rcases mump hx with hx1 | hx2
     · by_cases hp1 : c1 ∈ Cp
       · by_cases heq : x = f ⟨c1, hp1⟩
         · exact mur_ _ (mul_ _ (by rw [dif_pos hp1, heq]; exact mss _))
         · exact mul_ _ (mul_ _ (by dsimp only [V]; rw [dif_pos hp1]; exact memr ⟨heq, hx1⟩))
       · exact mul_ _ (mul_ _ (by dsimp only [V]; rw [dif_neg hp1]; exact hx1))
     · by_cases hp2 : c2 ∈ Cp
       · by_cases heq : x = f ⟨c2, hp2⟩
         · exact mur_ _ (mur_ _ (by rw [dif_pos hp2, heq]; exact mss _))
         · exact mul_ _ (mur_ _ (by dsimp only [V]; rw [dif_pos hp2]; exact memr ⟨heq, hx2⟩))
       · exact mul_ _ (mur_ _ (by dsimp only [V]; rw [dif_neg hp2]; exact hx2))
   have hc1 := clc hu
   have hc2 := cul (V f c1 ∪ V f c2)
     ((if hp1 : c1 ∈ Cp then ({f ⟨c1, hp1⟩} : (Finset (Fin 13))) else ∅) ∪
      (if hp2 : c2 ∈ Cp then ({f ⟨c2, hp2⟩} : (Finset (Fin 13))) else ∅))
   have hc3 := cul (if hp1 : c1 ∈ Cp then ({f ⟨c1, hp1⟩} : (Finset (Fin 13))) else ∅)
     (if hp2 : c2 ∈ Cp then ({f ⟨c2, hp2⟩} : (Finset (Fin 13))) else ∅)
   have hb1 : (if hp1 : c1 ∈ Cp then ({f ⟨c1, hp1⟩} : (Finset (Fin 13))) else ∅).card <= 1 := by split_ifs <;> simp
   have hb2 : (if hp2 : c2 ∈ Cp then ({f ⟨c2, hp2⟩} : (Finset (Fin 13))) else ∅).card <= 1 := by split_ifs <;> simp
   have hq := hq2 c1 h1 c2 h2 hne; omega
 have solve_with : ∀ (f : ↑Cp -> Fin 13), Function.Injective f -> (∀ c, f c ∈ Up c.1) ->
     Cq.card <= (Cq.biUnion (V f)).card ->
     ∃ (fp' : ↑Cp -> Fin 13) (fq : ↑Cq -> Fin 13),
       Function.Injective fp' /\ (∀ c, fp' c ∈ Up c.1) /\
       Function.Injective fq /\ (∀ c, fq c ∈ Uq c.1) /\
       ∀ (c : Fin 7) (hp : c ∈ Cp) (hq : c ∈ Cq), fp' ⟨c, hp⟩ ≠ fq ⟨c, hq⟩ := fun f hfinj hfmem hbig => by
   have hhall_q : ∀ S : Finset ↑Cq, S.card <= (S.biUnion fun c => V f c.1).card := fun S => by
     by_cases h0 : S.card = 0; omega
     by_cases h1 : S.card = 1
     · obtain ⟨c, rfl⟩ := ce1p h1; rw [csing, singleton_biUnion]; exact hV1 f c.1 c.2
     by_cases hall : S.card < Cq.card
     · obtain ⟨c1, hc1⟩ := cp_p (by omega : 0 < S.card)
       obtain ⟨c2, hc2⟩ := cp_p (by rw [ceom hc1]; omega : 0 < (S.erase c1).card)
       have hne : c1.1 ≠ c2.1 := fun h => (memp hc2).1 (Subtype.ext h.symm)
       have hsub : V f c1.1 ∪ V f c2.1 ⊆ S.biUnion fun c => V f c.1 :=
         usub (sbum (fun c : ↑Cq => V f c.1) hc1)
           (sbum (fun c : ↑Cq => V f c.1) (mme hc2))
       have := hV2 f c1.1 c2.1 c1.2 c2.2 hne; have := clc hsub; omega
     · have hSle : S.card <= Cq.card := (clc (suniv S)).trans (by rw [cuniv, Fintype.card_coe])
       have hSeq : S = univ := eoscl (suniv S) (by rw [cuniv, Fintype.card_coe]; omega)
       have hbi : S.biUnion (fun c => V f c.1) = Cq.biUnion (V f) := by
         rw [hSeq]; ext x; simp only [mem_biUnion, mem_univ, true_and, Subtype.exists, exists_prop]
       rw [hbi]; omega
   obtain ⟨fq, hfq_inj, hfq_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective (fun c : ↑Cq => V f c.1)).mp hhall_q
   refine ⟨f, fq, hfinj, hfmem, hfq_inj, fun c => ?_, fun c hp hq hEq => ?_⟩
   · have hm := hfq_mem c; dsimp only [V] at hm; split_ifs at hm with hp
     · exact mme hm
     · exact hm
   · have hm := hfq_mem ⟨c, hq⟩; dsimp only [V] at hm; rw [dif_pos hp] at hm
     exact (memp hm).1 hEq.symm
 by_cases hbig : Cq.card <= (Cq.biUnion (V fp)).card
 · exact solve_with fp hfp_inj hfp_mem hbig
 · let Y := Cq.biUnion (V fp)
   have hCq2 : 2 <= Cq.card := by
     by_contra hlt
     rcases (by omega : Cq.card = 0 \/ Cq.card = 1) with h0 | h1
     · omega
     · obtain ⟨c0, h0eq⟩ := ce1p h1
       have h1' := hV1 fp c0 (h0eq ▸ mss c0)
       rw [h0eq, csing, singleton_biUnion] at hbig; omega
   have hYcard : Y.card = Cq.card - 1 := by
     obtain ⟨c1, hc1⟩ := cp_p (by omega : 0 < Cq.card)
     obtain ⟨c2, hc2⟩ := cp_p (by rw [ceom hc1]; omega : 0 < (Cq.erase c1).card)
     have hne := (memp hc2).1.symm; have hc2q := mme hc2
     have hsub : V fp c1 ∪ V fp c2 ⊆ Y := usub (sbum (V fp) hc1) (sbum (V fp) hc2q)
     have := hV2 fp c1 c2 hc1 hc2q hne; have := clc hsub; change ¬ Cq.card <= Y.card at hbig; omega
   have hCq_sub_Cp : ∀ c ∈ Cq, ∃ hp : c ∈ Cp, fp ⟨c, hp⟩ ∈ Uq c /\ fp ⟨c, hp⟩ ∉ Y := fun c hc => by
     obtain ⟨c', hc'⟩ := cp_p (by rw [ceom hc]; omega : 0 < (Cq.erase c).card)
     have hne := (memp hc').1.symm; have hc'q := mme hc'
     have hU2 := hq2 c hc c' hc'q hne
     have hsub_gen : ∀ (S1 : (Finset (Fin 13))), Uq c ⊆ Y ∪ S1 -> S1.card = 0 -> False := fun S1 hS1 hS10 => by
       have hUsub : Uq c ∪ Uq c' ⊆ Y ∪ (if hp' : c' ∈ Cp then ({fp ⟨c', hp'⟩} : (Finset (Fin 13))) else ∅) := fun x hx => by
         rcases mump hx with hx1 | hx2
         · have h1 := hS1 hx1; rw [card_eq_zero.mp hS10, union_empty] at h1; exact mul_ _ h1
         · by_cases hp' : c' ∈ Cp
           · by_cases heq : x = fp ⟨c', hp'⟩
             · exact mur_ _ (by rw [dif_pos hp', heq]; exact mss _)
             · exact mul_ _ (mbur ⟨c', hc'q, by dsimp only [V]; rw [dif_pos hp']; exact memr ⟨heq, hx2⟩⟩)
           · exact mul_ _ (mbur ⟨c', hc'q, by dsimp only [V]; rw [dif_neg hp']; exact hx2⟩)
       have hc1 := clc hUsub
       have hc2 := cul Y (if hp' : c' ∈ Cp then ({fp ⟨c', hp'⟩} : (Finset (Fin 13))) else ∅)
       have hb : (if hp' : c' ∈ Cp then ({fp ⟨c', hp'⟩} : (Finset (Fin 13))) else ∅).card <= 1 := by split_ifs <;> simp
       omega
     have hcCp : c ∈ Cp := by
       by_contra hnot
       exact hsub_gen ∅ (fun x hx => mul_ _ (mbur ⟨c, hc, by dsimp only [V]; rw [dif_neg hnot]; exact hx⟩)) rfl
     refine ⟨hcCp, ?_, ?_⟩
     · by_contra hnot
       refine hsub_gen ∅ (fun x hx => mul_ _ (mbur ⟨c, hc, ?_⟩)) rfl
       dsimp only [V]; rw [dif_pos hcCp, eenm hnot]; exact hx
     · intro hY
       refine hsub_gen ∅ (fun x hx => mul_ _ ?_) rfl
       by_cases heq : x = fp ⟨c, hcCp⟩
       · exact heq ▸ hY
       · exact mbur ⟨c, hc, by dsimp only [V]; rw [dif_pos hcCp]; exact memr ⟨heq, hx⟩⟩
   obtain ⟨c1, hc1⟩ := cp_p (by omega : 0 < Cq.card)
   obtain ⟨c2, hc2⟩ := cp_p (by rw [ceom hc1]; omega : 0 < (Cq.erase c1).card)
   have hne12 := (memp hc2).1.symm; have hc2q := mme hc2
   have hc1p := (hCq_sub_Cp c1 hc1).1; have hc2p := (hCq_sub_Cp c2 hc2q).1
   have hU12 := hp2 c1 hc1p c2 hc2p hne12
   have himg : (univ.image fp).card <= Cp.card := card_image_le.trans (by rw [cuniv, Fintype.card_coe])
   have hex_x : ((Up c1 ∪ Up c2) \ univ.image fp).Nonempty := by
     rw [← card_pos]
     have h1 := csdi (Up c1 ∪ Up c2) (univ.image fp)
     have h2 : ((Up c1 ∪ Up c2) ∩ univ.image fp).card <= (univ.image fp).card := clc inter_subset_right
     omega
   obtain ⟨x_star, hx_sd⟩ := hex_x
   obtain ⟨hx_u, hx_notimg⟩ := msdp hx_sd
   have hex_cstar : ∃ c_star ∈ Cq, ∃ hc_p : c_star ∈ Cp, x_star ∈ Up c_star := by
     rcases mump hx_u with h1 | h2
     · exact ⟨c1, hc1, hc1p, h1⟩
     · exact ⟨c2, hc2q, hc2p, h2⟩
   obtain ⟨c_star, hc_star_q, hc_star_p, hx_up⟩ := hex_cstar
   let fp' : ↑Cp -> Fin 13 := fun c => if c.1 = c_star then x_star else fp c
   have hfp'_inj : Function.Injective fp' := fun a b hEq => by
     dsimp only [fp'] at hEq
     by_cases ha : a.1 = c_star <;> by_cases hb : b.1 = c_star
     · exact Subtype.ext (ha.trans hb.symm)
     · rw [if_pos ha, if_neg hb] at hEq; exact absurd (hEq ▸ mem_image_of_mem fp (mem_univ b)) hx_notimg
     · rw [if_neg ha, if_pos hb] at hEq; exact absurd (hEq.symm ▸ mem_image_of_mem fp (mem_univ a)) hx_notimg
     · rw [if_neg ha, if_neg hb] at hEq; exact hfp_inj hEq
   have hfp'_mem : ∀ c : ↑Cp, fp' c ∈ Up c.1 := fun c => by
     dsimp only [fp']; split_ifs with h; rw [h]; exact hx_up; exact hfp_mem c
   have hY_sub : Y ⊆ Cq.biUnion (V fp') := by
     have hY_er : Y ⊆ (Cq.erase c_star).biUnion (V fp) := by
       by_cases h2 : Cq.card = 2
       · have her1 : (Cq.erase c_star).card = 1 := by rw [ceom hc_star_q, h2]
         obtain ⟨co, hoeq⟩ := ce1p her1
         have hcoq : co ∈ Cq := mme (hoeq ▸ mss co)
         have hsub : V fp co ⊆ Y := sbum (V fp) hcoq
         have hge := hV1 fp co hcoq
         have heq : V fp co = Y := eoscl hsub (by omega)
         rw [hoeq, singleton_biUnion, heq]
       · have her2 : 2 <= (Cq.erase c_star).card := by rw [ceom hc_star_q]; omega
         obtain ⟨ca, hca⟩ := cp_p (by omega : 0 < (Cq.erase c_star).card)
         obtain ⟨cb, hcb⟩ := cp_p (by rw [ceom hca]; omega : 0 < ((Cq.erase c_star).erase ca).card)
         have hneab := (memp hcb).1.symm; have hcb' := mme hcb
         have hcaq := mme hca; have hcbq := mme hcb'
         have hsub : V fp ca ∪ V fp cb ⊆ Y := usub (sbum (V fp) hcaq) (sbum (V fp) hcbq)
         have hge := hV2 fp ca cb hcaq hcbq hneab
         have heq : V fp ca ∪ V fp cb = Y := eoscl hsub (by omega)
         rw [← heq]; exact usub (sbum (V fp) hca) (sbum (V fp) hcb')
     intro y hy
     obtain ⟨c, hcer, hyc⟩ := mbup (hY_er hy)
     have hne := (memp hcer).1; have hcq := mme hcer
     refine mbur ⟨c, hcq, ?_⟩
     have hVeq : V fp' c = V fp c := by
       dsimp only [V, fp']; split_ifs with hp
       · simp
       · rfl
     rw [hVeq]; exact hyc
   have ⟨_, hfp_in_uq, hfp_not_Y⟩ := hCq_sub_Cp c_star hc_star_q
   have hfp_in_V' : fp ⟨c_star, hc_star_p⟩ ∈ Cq.biUnion (V fp') := by
     refine mbur ⟨c_star, hc_star_q, ?_⟩
     dsimp only [V]; rw [dif_pos hc_star_p]
     refine memr ⟨?_, hfp_in_uq⟩
     dsimp only [fp']; rw [if_pos rfl]
     intro hEq; exact hx_notimg (hEq ▸ mem_image_of_mem fp (mem_univ (⟨c_star, hc_star_p⟩ : ↑Cp)))
   have hbig' : Cq.card <= (Cq.biUnion (V fp')).card := by
     have hsub : insert (fp ⟨c_star, hc_star_p⟩) Y ⊆ Cq.biUnion (V fp') := isub hfp_in_V' hY_sub
     have := clc hsub; rw [cinm hfp_not_Y, hYcard] at this; omega
   exact solve_with fp' hfp'_inj hfp'_mem hbig'
private lemma mk_nb_two (e : P3Env) (R : Finset (Fin 7))
   {p q : Fin 13} (hpq : p ≠ q)
   (Cp Cq : Finset (Fin 7)) (hCpR : Cp ⊆ R) (hCqR : Cq ⊆ R)
   (hpS : ∀ c ∈ Cp, p ∉ e.S c) (hqS : ∀ c ∈ Cq, q ∉ e.S c)
   (c0_opt : Option (Fin 7))
   (hc0_ok : ∀ c0, c0_opt = some c0 ->
     c0 ∈ R /\ ({p, q} : (Finset (Fin 13))) ∈ e.L /\ Disjoint ({p, q} : (Finset (Fin 13))) (e.S c0) /\ c0 ∉ Cp /\ c0 ∉ Cq)
   (fp : ↑Cp -> Fin 13) (hfp_inj : Function.Injective fp)
   (hfp_mem : ∀ c : ↑Cp, fp c ∈ ((e.L.filter fun x => x.card = 2 /\ p ∈ x).biUnion fun x => x.erase p) \ e.S c.1)
   (hfp_neq : ∀ c : ↑Cp, fp c ≠ q)
   (fq : ↑Cq -> Fin 13) (hfq_inj : Function.Injective fq)
   (hfq_mem : ∀ c : ↑Cq, fq c ∈ ((e.L.filter fun x => x.card = 2 /\ q ∈ x).biUnion fun x => x.erase q) \ e.S c.1)
   (hfq_nep : ∀ c : ↑Cq, fq c ≠ p)
   (hdisj_pq : ∀ (c : Fin 7) (hp : c ∈ Cp) (hq : c ∈ Cq), fp ⟨c, hp⟩ ≠ fq ⟨c, hq⟩) :
   ∃ Nb : Fin 7 -> Finset (Finset (Fin 13)),
     (∀ c, Nb c ⊆ e.L.filter fun x => x.card = 2) /\
     (∀ c, ∀ e₁ ∈ Nb c, ∀ e₂ ∈ Nb c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
     (∀ c, ∀ x ∈ Nb c, Disjoint x (e.S c)) /\
     (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (Nb c₁) (Nb c₂)) /\
     (∀ c, c ∉ R -> Nb c = ∅) /\
     (∀ c0, c0_opt = some c0 -> ({p, q} : (Finset (Fin 13))) ∈ Nb c0) /\
     (∀ c ∈ Cp, ∃ x ∈ Nb c, p ∈ x) /\
     (∀ c ∈ Cq, ∃ x ∈ Nb c, q ∈ x) /\
     (∀ c, ∀ x ∈ Nb c, p ∈ x \/ q ∈ x) /\
     (∀ c, c0_opt ≠ some c -> c ∉ Cp -> c ∉ Cq -> Nb c = ∅) /\
     (∀ c, ∀ x ∈ Nb c, (c0_opt = some c /\ x = {p, q}) \/
       (∃ hp : c ∈ Cp, x = {p, fp ⟨c, hp⟩}) \/ (∃ hq : c ∈ Cq, x = {q, fq ⟨c, hq⟩})) := by
 let Nb : Fin 7 -> Finset (Finset (Fin 13)) := fun c =>
   (if c0_opt = some c then ({({p, q} : (Finset (Fin 13)))} : Finset (Finset (Fin 13))) else ∅) ∪
   (if hp : c ∈ Cp then ({({p, fp ⟨c, hp⟩} : (Finset (Fin 13)))} : Finset (Finset (Fin 13))) else ∅) ∪
   (if hq : c ∈ Cq then ({({q, fq ⟨c, hq⟩} : (Finset (Fin 13)))} : Finset (Finset (Fin 13))) else ∅)
 have hmem_Nb : ∀ c x, x ∈ Nb c ->
     (c0_opt = some c /\ x = {p, q}) \/
     (∃ hp : c ∈ Cp, x = {p, fp ⟨c, hp⟩}) \/
     (∃ hq : c ∈ Cq, x = {q, fq ⟨c, hq⟩}) := fun c x hx => by
   dsimp only [Nb] at hx
   rcases mump hx with h12 | h3
   · rcases mump h12 with h1 | h2
     · split_ifs at h1 with hc0; exact Or.inl ⟨hc0, msmp h1⟩; exact absurd h1 (nme x)
     · split_ifs at h2 with hp; exact Or.inr (Or.inl ⟨hp, msmp h2⟩); exact absurd h2 (nme x)
   · split_ifs at h3 with hq; exact Or.inr (Or.inr ⟨hq, msmp h3⟩); exact absurd h3 (nme x)
 have hp_edge : ∀ (c : Fin 7) (hp : c ∈ Cp),
     ({p, fp ⟨c, hp⟩} : (Finset (Fin 13))) ∈ e.L /\ ({p, fp ⟨c, hp⟩} : (Finset (Fin 13))).card = 2 /\
     fp ⟨c, hp⟩ ≠ p /\ Disjoint ({p, fp ⟨c, hp⟩} : (Finset (Fin 13))) (e.S c) := fun c hp => by
   have hX := msdp (hfp_mem ⟨c, hp⟩)
   obtain ⟨hL, hc2, hne⟩ := edge_of_N2 e.L e.hlin hX.1
   refine ⟨hL, hc2, hne, dlp fun u hu huS => ?_⟩
   rcases mimp hu with rfl | hu'
   · exact hpS c hp huS
   · rw [msmp hu'] at huS; exact hX.2 huS
 have hq_edge : ∀ (c : Fin 7) (hq : c ∈ Cq),
     ({q, fq ⟨c, hq⟩} : (Finset (Fin 13))) ∈ e.L /\ ({q, fq ⟨c, hq⟩} : (Finset (Fin 13))).card = 2 /\
     fq ⟨c, hq⟩ ≠ q /\ Disjoint ({q, fq ⟨c, hq⟩} : (Finset (Fin 13))) (e.S c) := fun c hq => by
   have hX := msdp (hfq_mem ⟨c, hq⟩)
   obtain ⟨hL, hc2, hne⟩ := edge_of_N2 e.L e.hlin hX.1
   refine ⟨hL, hc2, hne, dlp fun u hu huS => ?_⟩
   rcases mimp hu with rfl | hu'
   · exact hqS c hq huS
   · rw [msmp hu'] at huS; exact hX.2 huS
 have hpq_ne_p : ∀ (c : Fin 7) (hp : c ∈ Cp), ({p, q} : (Finset (Fin 13))) ≠ {p, fp ⟨c, hp⟩} := fun c hp hEq => by
   have hm : q ∈ ({p, fp ⟨c, hp⟩} : (Finset (Fin 13))) := hEq ▸ mim (mss q)
   rcases mimp hm with h | h
   · exact hpq h.symm
   · exact hfp_neq ⟨c, hp⟩ (msmp h).symm
 have hpq_ne_q : ∀ (c : Fin 7) (hq : c ∈ Cq), ({p, q} : (Finset (Fin 13))) ≠ {q, fq ⟨c, hq⟩} := fun c hq hEq => by
   have hm : p ∈ ({q, fq ⟨c, hq⟩} : (Finset (Fin 13))) := hEq ▸ mis p {q}
   rcases mimp hm with h | h
   · exact hpq h
   · exact hfq_nep ⟨c, hq⟩ (msmp h).symm
 have hp_ne_q : ∀ (c1 : Fin 7) (hp : c1 ∈ Cp) (c2 : Fin 7) (hq : c2 ∈ Cq),
     ({p, fp ⟨c1, hp⟩} : (Finset (Fin 13))) ≠ {q, fq ⟨c2, hq⟩} := fun c1 hp c2 hq hEq => by
   have hm : p ∈ ({q, fq ⟨c2, hq⟩} : (Finset (Fin 13))) := hEq ▸ mis p _
   rcases mimp hm with h | h
   · exact hpq h
   · exact hfq_nep ⟨c2, hq⟩ (msmp h).symm
 refine ⟨Nb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hmem_Nb⟩
 · intro c x hx; rcases hmem_Nb c x hx with ⟨hc0, rfl⟩ | ⟨hp, rfl⟩ | ⟨hq, rfl⟩
   · exact mfr ⟨(hc0_ok c hc0).2.1, cpair hpq⟩
   · exact mfr ⟨(hp_edge c hp).1, (hp_edge c hp).2.1⟩
   · exact mfr ⟨(hq_edge c hq).1, (hq_edge c hq).2.1⟩
 · intro c e1 h1 e2 h2 hne
   rcases hmem_Nb c e1 h1 with ⟨hc0, rfl⟩ | ⟨hp, rfl⟩ | ⟨hq, rfl⟩ <;>
     rcases hmem_Nb c e2 h2 with ⟨hc0', rfl⟩ | ⟨hp', rfl⟩ | ⟨hq', rfl⟩
   · exact absurd rfl hne
   · exact absurd hp' (hc0_ok c hc0).2.2.2.1
   · exact absurd hq' (hc0_ok c hc0).2.2.2.2
   · exact absurd hp (hc0_ok c hc0').2.2.2.1
   · exact absurd rfl hne
   · refine dlp fun u hu1 hu2 => ?_
     rcases mimp hu1 with rfl | hu1' <;> rcases mimp hu2 with h | hu2'
     · exact hpq h
     · exact hfq_nep ⟨c, hq'⟩ (msmp hu2').symm
     · exact hfp_neq ⟨c, hp⟩ ((msmp hu1').symm.trans h)
     · exact hdisj_pq c hp hq' ((msmp hu1').symm.trans (msmp hu2'))
   · exact absurd hq (hc0_ok c hc0').2.2.2.2
   · refine dlp fun u hu1 hu2 => ?_
     rcases mimp hu1 with rfl | hu1' <;> rcases mimp hu2 with h | hu2'
     · exact hpq h.symm
     · exact hfp_neq ⟨c, hp'⟩ (msmp hu2').symm
     · exact hfq_nep ⟨c, hq⟩ ((msmp hu1').symm.trans h)
     · exact hdisj_pq c hp' hq ((msmp hu2').symm.trans (msmp hu1'))
   · exact absurd rfl hne
 · intro c x hx; rcases hmem_Nb c x hx with ⟨hc0, rfl⟩ | ⟨hp, rfl⟩ | ⟨hq, rfl⟩
   · exact (hc0_ok c hc0).2.2.1
   · exact (hp_edge c hp).2.2.2
   · exact (hq_edge c hq).2.2.2
 · intro c1 c2 hne; refine dlp fun x h1 h2 => ?_
   rcases hmem_Nb c1 x h1 with ⟨hc01, rfl⟩ | ⟨hp1, rfl⟩ | ⟨hq1, rfl⟩ <;>
     rcases hmem_Nb c2 _ h2 with ⟨hc02, hEq⟩ | ⟨hp2, hEq⟩ | ⟨hq2, hEq⟩
   · exact hne (Option.some.inj (hc01.symm.trans hc02))
   · exact hpq_ne_p c2 hp2 hEq
   · exact hpq_ne_q c2 hq2 hEq
   · exact hpq_ne_p c1 hp1 hEq.symm
   · have hm : fp ⟨c1, hp1⟩ ∈ ({p, fp ⟨c2, hp2⟩} : (Finset (Fin 13))) := hEq ▸ mim (mss _)
     rcases mimp hm with h | h
     · exact (hp_edge c1 hp1).2.2.1 h
     · exact hne (congrArg Subtype.val (hfp_inj (msmp h)))
   · exact hp_ne_q c1 hp1 c2 hq2 hEq
   · exact hpq_ne_q c1 hq1 hEq.symm
   · exact hp_ne_q c2 hp2 c1 hq1 hEq.symm
   · have hm : fq ⟨c1, hq1⟩ ∈ ({q, fq ⟨c2, hq2⟩} : (Finset (Fin 13))) := hEq ▸ mim (mss _)
     rcases mimp hm with h | h
     · exact (hq_edge c1 hq1).2.2.1 h
     · exact hne (congrArg Subtype.val (hfq_inj (msmp h)))
 · intro c hcR; rw [eq_empty_iff_forall_notMem]; intro x hx
   rcases hmem_Nb c x hx with ⟨hc0, _⟩ | ⟨hp, _⟩ | ⟨hq, _⟩
   · exact hcR (hc0_ok c hc0).1
   · exact hcR (hCpR hp)
   · exact hcR (hCqR hq)
 · intro c0 hc0; dsimp only [Nb]
   exact mul_ _ (mul_ _ (by rw [if_pos hc0]; exact mss _))
 · intro c hc; exact ⟨{p, fp ⟨c, hc⟩}, by dsimp only [Nb]; exact mul_ _ (mur_ _ (by rw [dif_pos hc]; exact mss _)), mis _ _⟩
 · intro c hc; exact ⟨{q, fq ⟨c, hc⟩}, by dsimp only [Nb]; exact mur_ _ (by rw [dif_pos hc]; exact mss _), mis _ _⟩
 · intro c x hx; rcases hmem_Nb c x hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
   · exact Or.inl (mis _ _)
   · exact Or.inl (mis _ _)
   · exact Or.inr (mis _ _)
 · intro c hc0 hnp hnq; rw [eq_empty_iff_forall_notMem]; intro x hx
   rcases hmem_Nb c x hx with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
   · exact hc0 h
   · exact hnp h
   · exact hnq h
private lemma branchB_match_two_core (e : P3Env) (R : Finset (Fin 7)) (hRm2 : ∀ c ∈ R, e.m c = 2)
   {p q : Fin 13} (hpq : p ≠ q) (hpP : p ∈ e.P) (hqP : q ∈ e.P)
   (Cp Cq : Finset (Fin 7)) (hCpR : Cp ⊆ R) (hCqR : Cq ⊆ R)
   (hp_av : ∀ c ∈ Cp, 1 <= e.avail p c) (hq_av : ∀ c ∈ Cq, 1 <= e.avail q c)
   (hp_deg : Cp.card + 1 <= e.d2 p - 4) (hq_deg : Cq.card + 1 <= e.d2 q - 4)
   (hnot_both_av1 : (∀ c ∈ Cp, 2 <= e.avail p c) \/ (∀ c ∈ Cq, 2 <= e.avail q c))
   (hnot_both_d7 : ¬ (e.d2 p = 7 /\ e.d2 q = 7 /\ 2 <= (Cp ∩ Cq).card))
   (hav1_deg2_p : (∃ c ∈ Cp, e.avail p c = 1) -> Cp.card <= 2)
   (hav1_deg2_q : (∃ c ∈ Cq, e.avail q c = 1) -> Cq.card <= 2) :
   ∃ Nb : Fin 7 -> Finset (Finset (Fin 13)),
     (∀ c, Nb c ⊆ e.L.filter fun x => x.card = 2) /\
     (∀ c, ∀ e₁ ∈ Nb c, ∀ e₂ ∈ Nb c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
     (∀ c, ∀ x ∈ Nb c, Disjoint x (e.S c)) /\
     (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (Nb c₁) (Nb c₂)) /\
     (∀ c, c ∉ R -> Nb c = ∅) /\
     (∀ c ∈ Cp, ∃ x ∈ Nb c, p ∈ x) /\
     (∀ c ∈ Cq, ∃ x ∈ Nb c, q ∈ x) /\
     (∀ c, ∀ x ∈ Nb c, p ∈ x \/ q ∈ x) /\
     (∀ c, c ∉ Cp -> c ∉ Cq -> Nb c = ∅) := by
 let N2 : Fin 13 -> (Finset (Fin 13)) := fun v => (e.L.filter fun x => x.card = 2 /\ v ∈ x).biUnion fun x => x.erase v
 let U : Fin 13 -> Fin 7 -> (Finset (Fin 13)) := fun v c => N2 v \ e.S c
 have hU_card : ∀ v c, 1 <= e.avail v c -> (U v c).card = e.avail v c := fun v c hav => by
   have h := card_N2_sdiff_eq_avail e.L e.hlin v (e.S c) (not_mem_S_of_avail_pos e.L (e.S c) v hav)
   exact h
 have hU_pair : ∀ v c1 c2, c1 ∈ R -> c2 ∈ R -> c1 ≠ c2 -> e.d2 v - 4 <= (U v c1 ∪ U v c2).card := fun v c1 c2 h1 h2 hne => by
   have h := p3_union_pair e v c1 c2 hne; rw [hRm2 c1 h1, hRm2 c2 h2] at h; exact h
 have hpS : ∀ c ∈ Cp, p ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) p (hp_av c hc)
 have hqS : ∀ c ∈ Cq, q ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) q (hq_av c hc)
 have solve_noedge_dir : ∀ (u w : Fin 13) (huw : u ≠ w) (Cu Cw : Finset (Fin 7)),
     Cu ⊆ R -> Cw ⊆ R ->
     (∀ c ∈ Cu, 1 <= e.avail u c) -> (∀ c ∈ Cw, 2 <= e.avail w c) ->
     Cu.card + 1 <= e.d2 u - 4 -> Cw.card + 1 <= e.d2 w - 4 ->
     ({u, w} : (Finset (Fin 13))) ∉ e.L ->
     ∃ Nb : Fin 7 -> Finset (Finset (Fin 13)),
       (∀ c, Nb c ⊆ e.L.filter fun x => x.card = 2) /\
       (∀ c, ∀ e₁ ∈ Nb c, ∀ e₂ ∈ Nb c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
       (∀ c, ∀ x ∈ Nb c, Disjoint x (e.S c)) /\
       (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (Nb c₁) (Nb c₂)) /\
       (∀ c, c ∉ R -> Nb c = ∅) /\
       (∀ c ∈ Cu, ∃ x ∈ Nb c, u ∈ x) /\
       (∀ c ∈ Cw, ∃ x ∈ Nb c, w ∈ x) /\
       (∀ c, ∀ x ∈ Nb c, u ∈ x \/ w ∈ x) /\
       (∀ c, c ∉ Cu -> c ∉ Cw -> Nb c = ∅) := fun u w huw Cu Cw hCuR hCwR hu_av hw_av hu_deg hw_deg hno => by
   have huS : ∀ c ∈ Cu, u ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) u (hu_av c hc)
   have hwS : ∀ c ∈ Cw, w ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) w (show 1 <= e.avail w c by have := hw_av c hc; omega)
   obtain ⟨fu, fw, hfu_inj, hfu_mem, hfw_inj, hfw_mem, hdj⟩ := hall_two_vertex_match Cu Cw (U u) (U w)
     (fun c hc => by rw [hU_card u c (hu_av c hc)]; exact hu_av c hc)
     (fun c1 h1 c2 h2 hne => hu_deg.trans (hU_pair u c1 c2 (hCuR h1) (hCuR h2) hne))
     (fun c hc => by have := hw_av c hc; rw [hU_card w c (by omega)]; omega)
     (fun c hc => by have h2 := hw_av c (minp hc).2; rw [hU_card w c (by omega)]; exact h2)
     (fun c1 h1 c2 h2 hne => hw_deg.trans (hU_pair w c1 c2 (hCwR h1) (hCwR h2) hne))
   have hfu_new : ∀ c : ↑Cu, fu c ≠ w := fun c hEq =>
     hno (hEq ▸ (edge_of_N2 e.L e.hlin (msdp (hfu_mem c)).1).1)
   have hfw_neu : ∀ c : ↑Cw, fw c ≠ u := fun c hEq =>
     hno (by rw [pair_comm]; exact hEq ▸ (edge_of_N2 e.L e.hlin (msdp (hfw_mem c)).1).1)
   obtain ⟨Nb, h1, h2, h3, h4, h5, _, h7, h8, h9, h10, _⟩ :=
     mk_nb_two e R huw Cu Cw hCuR hCwR huS hwS none (fun _ h => absurd h (by simp))
       fu hfu_inj hfu_mem hfu_new fw hfw_inj hfw_mem hfw_neu hdj
   exact ⟨Nb, h1, h2, h3, h4, h5, h7, h8, h9, fun c hnu hnw => h10 c (by simp) hnu hnw⟩
 by_cases hedge : ({p, q} : (Finset (Fin 13))) ∈ e.L
 ·
   let Up' : Fin 7 -> (Finset (Fin 13)) := fun c => (U p c).erase q
   let Uq' : Fin 7 -> (Finset (Fin 13)) := fun c => (U q c).erase p
   have hUp'_pair : ∀ c1 ∈ R, ∀ c2 ∈ R, c1 ≠ c2 -> e.d2 p - 5 <= (Up' c1 ∪ Up' c2).card := fun c1 h1 c2 h2 hne => by
     have hsub : U p c1 ∪ U p c2 ⊆ insert q (Up' c1 ∪ Up' c2) := fun x hx => by
       by_cases hxq : x = q; exact hxq ▸ mis _ _
       exact mim (by rcases mump hx with hx1 | hx2; exact mul_ _ (memr ⟨hxq, hx1⟩); exact mur_ _ (memr ⟨hxq, hx2⟩))
     have := hU_pair p c1 c2 h1 h2 hne; have := clc hsub; have := cil q (Up' c1 ∪ Up' c2); omega
   have hUq'_pair : ∀ c1 ∈ R, ∀ c2 ∈ R, c1 ≠ c2 -> e.d2 q - 5 <= (Uq' c1 ∪ Uq' c2).card := fun c1 h1 c2 h2 hne => by
     have hsub : U q c1 ∪ U q c2 ⊆ insert p (Uq' c1 ∪ Uq' c2) := fun x hx => by
       by_cases hxp : x = p; exact hxp ▸ mis _ _
       exact mim (by rcases mump hx with hx1 | hx2; exact mul_ _ (memr ⟨hxp, hx1⟩); exact mur_ _ (memr ⟨hxp, hx2⟩))
     have := hU_pair q c1 c2 h1 h2 hne; have := clc hsub; have := cil p (Uq' c1 ∪ Uq' c2); omega
   have solve_singleton_edge : ∀ (u w : Fin 13) (huw : u ≠ w) (huP : u ∈ e.P)
       (Cu Cw : Finset (Fin 7)), Cu ⊆ R -> Cw ⊆ R ->
       (∀ c ∈ Cu, 1 <= e.avail u c) -> (∀ c ∈ Cw, 1 <= e.avail w c) ->
       Cu.card + 1 <= e.d2 u - 4 -> Cw.card + 1 <= e.d2 w - 4 ->
       ((∀ c ∈ Cu, 2 <= e.avail u c) \/ (∀ c ∈ Cw, 2 <= e.avail w c)) ->
       ((∃ c ∈ Cu, e.avail u c = 1) -> Cu.card <= 2) ->
       ({u, w} : (Finset (Fin 13))) ∈ e.L ->
       (∃ c0 ∈ Cu, (U u c0).erase w = ∅) ->
       ∃ Nb : Fin 7 -> Finset (Finset (Fin 13)),
         (∀ c, Nb c ⊆ e.L.filter fun x => x.card = 2) /\
         (∀ c, ∀ e₁ ∈ Nb c, ∀ e₂ ∈ Nb c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
         (∀ c, ∀ x ∈ Nb c, Disjoint x (e.S c)) /\
         (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (Nb c₁) (Nb c₂)) /\
         (∀ c, c ∉ R -> Nb c = ∅) /\
         (∀ c ∈ Cu, ∃ x ∈ Nb c, u ∈ x) /\
         (∀ c ∈ Cw, ∃ x ∈ Nb c, w ∈ x) /\
         (∀ c, ∀ x ∈ Nb c, u ∈ x \/ w ∈ x) /\
         (∀ c, c ∉ Cu -> c ∉ Cw -> Nb c = ∅) := fun u w huw huP Cu Cw hCuR hCwR hu_av hw_av hu_deg hw_deg hnb1 hdeg2 hLuw ⟨c0, hc0u, her0⟩ => by
     have huS : ∀ c ∈ Cu, u ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) u (hu_av c hc)
     have hwS : ∀ c ∈ Cw, w ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) w (hw_av c hc)
     have hUc0_pos : 1 <= (U u c0).card := by rw [hU_card u c0 (hu_av c0 hc0u)]; exact hu_av c0 hc0u
     have hw_in_Uc0 : w ∈ U u c0 := by
       by_contra hnot; rw [eenm hnot] at her0; rw [her0] at hUc0_pos; simp at hUc0_pos
     have hUc0_eq : U u c0 = {w} := by
       ext x; simp only [mem_singleton]; constructor
       · intro hx; by_contra hne; have : x ∈ (U u c0).erase w := memr ⟨hne, hx⟩; rw [her0] at this; exact nme x this
       · rintro rfl; exact hw_in_Uc0
     have hav_u0 : e.avail u c0 = 1 := by rw [← hU_card u c0 (hu_av c0 hc0u), hUc0_eq, csing]
     have hw_av2 : ∀ c ∈ Cw, 2 <= e.avail w c := by
       rcases hnb1 with h | h
       · have := h c0 hc0u; omega
       · exact h
     have hCu_le2 : Cu.card <= 2 := hdeg2 ⟨c0, hc0u, hav_u0⟩
     have hdj_uw0 : Disjoint ({u, w} : (Finset (Fin 13))) (e.S c0) := dlp fun x hx hxS => by
       rcases mimp hx with rfl | hx'
       · exact huS c0 hc0u hxS
       · rw [msmp hx'] at hxS; exact (msdp hw_in_Uc0).2 hxS
     let Cu' := Cu.erase c0
     let Cw' := Cw.erase c0
     let Uw' : Fin 7 -> (Finset (Fin 13)) := fun c => (U w c).erase u
     have hUw'_pair : ∀ c1 ∈ R, ∀ c2 ∈ R, c1 ≠ c2 -> e.d2 w - 5 <= (Uw' c1 ∪ Uw' c2).card := fun c1 h1 c2 h2 hne => by
       have hsub : U w c1 ∪ U w c2 ⊆ insert u (Uw' c1 ∪ Uw' c2) := fun x hx => by
         by_cases hxu : x = u; exact hxu ▸ mis _ _
         exact mim (by rcases mump hx with hx1 | hx2; exact mul_ _ (memr ⟨hxu, hx1⟩); exact mur_ _ (memr ⟨hxu, hx2⟩))
       have := hU_pair w c1 c2 h1 h2 hne; have := clc hsub; have := cil u (Uw' c1 ∪ Uw' c2); omega
     have hhall_w : ∀ S : Finset ↑Cw', S.card <= (S.biUnion fun c => Uw' c.1).card := fun S => by
       by_cases h0 : S.card = 0; omega
       by_cases h1 : S.card = 1
       · obtain ⟨c, rfl⟩ := ce1p h1; rw [csing, singleton_biUnion]
         have hcCw := mme c.2
         have h2 := hw_av2 c.1 hcCw; rw [← hU_card w c.1 (hw_av c.1 hcCw)] at h2
         dsimp only [Uw']; by_cases hm : u ∈ U w c.1; rw [ceom hm]; omega; rw [eenm hm]; omega
       · obtain ⟨c1, hc1⟩ := cp_p (by omega : 0 < S.card)
         obtain ⟨c2, hc2⟩ := cp_p (by rw [ceom hc1]; omega : 0 < (S.erase c1).card)
         have hne : c1.1 ≠ c2.1 := fun h => (memp hc2).1 (Subtype.ext h.symm)
         have hsub : Uw' c1.1 ∪ Uw' c2.1 ⊆ S.biUnion fun c => Uw' c.1 :=
           usub (sbum (fun c : ↑Cw' => Uw' c.1) hc1)
             (sbum (fun c : ↑Cw' => Uw' c.1) (mme hc2))
         have hSle : S.card <= Cw.card := ((clc (suniv S)).trans (by rw [cuniv, Fintype.card_coe])).trans (clc (esub _ _))
         have := hUw'_pair c1.1 (hCwR (mme c1.2)) c2.1 (hCwR (mme c2.2)) hne
         have := clc hsub; omega
     obtain ⟨fw, hfw_inj, hfw_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective (fun c : ↑Cw' => Uw' c.1)).mp hhall_w
     have hex_fu : ∃ fu : ↑Cu' -> Fin 13, Function.Injective fu /\
         (∀ c : ↑Cu', fu c ∈ (U u c.1).erase w) /\
         (∀ (c : Fin 7) (hu' : c ∈ Cu') (hw' : c ∈ Cw'), fu ⟨c, hu'⟩ ≠ fw ⟨c, hw'⟩) := by
       have hCu'_le1 : Cu'.card <= 1 := by rw [ceom hc0u]; omega
       by_cases h0 : Cu'.card = 0
       · refine ⟨fun c => absurd (cp_r ⟨c.1, c.2⟩) (by omega), fun a => absurd (cp_r ⟨a.1, a.2⟩) (by omega),
           fun c => absurd (cp_r ⟨c.1, c.2⟩) (by omega), fun c hu' => absurd (cp_r ⟨c, hu'⟩) (by omega)⟩
       · have h1 : Cu'.card = 1 := by omega
         obtain ⟨c1, hc1eq⟩ := ce1p h1
         have hc1_er : c1 ∈ Cu' := hc1eq ▸ mss c1
         have hne01 : c0 ≠ c1 := (memp hc1_er).1.symm
         have hc1u : c1 ∈ Cu := mme hc1_er
         have hge2 : 2 <= ((U u c1).erase w).card := by
           have hp := hU_pair u c0 c1 (hCuR hc0u) (hCuR hc1u) hne01
           have hsub : U u c0 ∪ U u c1 ⊆ insert w ((U u c1).erase w) := fun x hx => by
             rcases mump hx with hx0 | hx1
             · rw [hUc0_eq] at hx0; rw [msmp hx0]; exact mis _ _
             · by_cases hxw : x = w; exact hxw ▸ mis _ _; exact mim (memr ⟨hxw, hx1⟩)
           have h7 : 7 <= e.d2 u := (mfp huP).2; have := clc hsub; have := cil w ((U u c1).erase w); omega
         have hex_x : ∃ x ∈ (U u c1).erase w, ∀ hw' : c1 ∈ Cw', x ≠ fw ⟨c1, hw'⟩ := by
           by_cases hw' : c1 ∈ Cw'
           · have hpos : 0 < (((U u c1).erase w).erase (fw ⟨c1, hw'⟩)).card := by
               by_cases hm : fw ⟨c1, hw'⟩ ∈ (U u c1).erase w; rw [ceom hm]; omega; rw [eenm hm]; omega
             obtain ⟨x, hx⟩ := cp_p hpos
             exact ⟨x, mme hx, fun _ => (memp hx).1⟩
           · obtain ⟨x, hx⟩ := cp_p (by omega : 0 < ((U u c1).erase w).card)
             exact ⟨x, hx, fun h => absurd h hw'⟩
         obtain ⟨x1, hx1_mem, hx1_ne⟩ := hex_x
         refine ⟨fun _ => x1,
           fun a b _ => Subtype.ext (by have ha : a.1 = c1 := msmp (hc1eq ▸ a.2); have hb : b.1 = c1 := msmp (hc1eq ▸ b.2); exact ha.trans hb.symm),
           fun c => by have hce : c.1 = c1 := msmp (hc1eq ▸ c.2); rw [hce]; exact hx1_mem,
           fun c hu' hw' => by have hce : c = c1 := msmp (hc1eq ▸ hu'); subst hce; exact hx1_ne hw'⟩
     obtain ⟨fu, hfu_inj, hfu_mem, hdj_uw⟩ := hex_fu
     obtain ⟨Nb, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _⟩ :=
       mk_nb_two e R huw Cu' Cw' ((esub _ _).trans hCuR) ((esub _ _).trans hCwR)
         (fun c hc => huS c (mme hc)) (fun c hc => hwS c (mme hc))
         (some c0) (fun c h => by have := Option.some.inj h; subst this; exact ⟨hCuR hc0u, hLuw, hdj_uw0, nmer _ _, nmer _ _⟩)
         fu hfu_inj (fun c => mme (hfu_mem c)) (fun c => (memp (hfu_mem c)).1)
         fw hfw_inj (fun c => mme (hfw_mem c)) (fun c => (memp (hfw_mem c)).1) hdj_uw
     refine ⟨Nb, h1, h2, h3, h4, h5, ?_, ?_, h9, ?_⟩
     · intro c hc; by_cases hcc0 : c = c0
       · rw [hcc0]; exact ⟨{u, w}, h6 c0 rfl, mis _ _⟩
       · exact h7 c (memr ⟨hcc0, hc⟩)
     · intro c hc; by_cases hcc0 : c = c0
       · rw [hcc0]; exact ⟨{u, w}, h6 c0 rfl, mim (mss _)⟩
       · exact h8 c (memr ⟨hcc0, hc⟩)
     · intro c hnu hnw
       refine h10 c (fun h => hnu (Option.some.inj h ▸ hc0u)) (fun h => hnu (mme h)) (fun h => hnw (mme h))
   by_cases hsp : ∃ c0 ∈ Cp, Up' c0 = ∅
   · exact solve_singleton_edge p q hpq hpP Cp Cq hCpR hCqR hp_av hq_av hp_deg hq_deg hnot_both_av1 hav1_deg2_p hedge hsp
   by_cases hsq : ∃ c0 ∈ Cq, Uq' c0 = ∅
   · obtain ⟨Nb, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
       solve_singleton_edge q p hpq.symm hqP Cq Cp hCqR hCpR hq_av hp_av hq_deg hp_deg hnot_both_av1.symm hav1_deg2_q
         (by rw [pair_comm]; exact hedge) hsq
     exact ⟨Nb, h1, h2, h3, h4, h5, h7, h6, fun c x hx => (h8 c x hx).symm, fun c hnp hnq => h9 c hnq hnp⟩
   push Not at hsp hsq
   have hUp'_pos : ∀ c ∈ Cp, 1 <= (Up' c).card := fun c hc => cp_r (hsp c hc)
   have hUq'_pos : ∀ c ∈ Cq, 1 <= (Uq' c).card := fun c hc => cp_r (hsq c hc)
   by_cases hinter : (Cp ∩ Cq).Nonempty
   ·
     have solve_shared : ∀ (u w : Fin 13) (huw : u ≠ w) (Cu Cw : Finset (Fin 7)),
         Cu ⊆ R -> Cw ⊆ R ->
         (∀ c ∈ Cu, 1 <= e.avail u c) -> (∀ c ∈ Cw, 1 <= e.avail w c) ->
         Cu.card + 1 <= e.d2 u - 4 -> Cw.card + 1 <= e.d2 w - 4 ->
         (∀ c ∈ Cu, 1 <= ((U u c).erase w).card) -> (∀ c ∈ Cw, 1 <= ((U w c).erase u).card) ->
         ({u, w} : (Finset (Fin 13))) ∈ e.L ->
         (∃ c0 ∈ Cu ∩ Cw, ∀ c ∈ (Cu ∩ Cw).erase c0, 2 <= ((U w c).erase u).card) ->
         ∃ Nb : Fin 7 -> Finset (Finset (Fin 13)),
           (∀ c, Nb c ⊆ e.L.filter fun x => x.card = 2) /\
           (∀ c, ∀ e₁ ∈ Nb c, ∀ e₂ ∈ Nb c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
           (∀ c, ∀ x ∈ Nb c, Disjoint x (e.S c)) /\
           (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (Nb c₁) (Nb c₂)) /\
           (∀ c, c ∉ R -> Nb c = ∅) /\
           (∀ c ∈ Cu, ∃ x ∈ Nb c, u ∈ x) /\
           (∀ c ∈ Cw, ∃ x ∈ Nb c, w ∈ x) /\
           (∀ c, ∀ x ∈ Nb c, u ∈ x \/ w ∈ x) /\
           (∀ c, c ∉ Cu -> c ∉ Cw -> Nb c = ∅) := fun u w huw Cu Cw hCuR hCwR hu_av hw_av hu_deg hw_deg hUu1 hUw1 hLuw ⟨c0, hc0i, hc0_ge2⟩ => by
       have hc0u := (minp hc0i).1; have hc0w := (minp hc0i).2
       have huS : ∀ c ∈ Cu, u ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) u (hu_av c hc)
       have hwS : ∀ c ∈ Cw, w ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) w (hw_av c hc)
       have hdj0 : Disjoint ({u, w} : (Finset (Fin 13))) (e.S c0) := dlp fun x hx hxS => by
         rcases mimp hx with rfl | hx'
         · exact huS c0 hc0u hxS
         · rw [msmp hx'] at hxS; exact hwS c0 hc0w hxS
       let Cu' := Cu.erase c0; let Cw' := Cw.erase c0
       let Uu' : Fin 7 -> (Finset (Fin 13)) := fun c => (U u c).erase w
       let Uw' : Fin 7 -> (Finset (Fin 13)) := fun c => (U w c).erase u
       have hUu'_p : ∀ c1 ∈ Cu', ∀ c2 ∈ Cu', c1 ≠ c2 -> Cu'.card + 1 <= (Uu' c1 ∪ Uu' c2).card := fun c1 h1 c2 h2 hne => by
         have hsub : U u c1 ∪ U u c2 ⊆ insert w (Uu' c1 ∪ Uu' c2) := fun x hx => by
           by_cases hxw : x = w; exact hxw ▸ mis _ _
           exact mim (by rcases mump hx with hx1 | hx2; exact mul_ _ (memr ⟨hxw, hx1⟩); exact mur_ _ (memr ⟨hxw, hx2⟩))
         have := hU_pair u c1 c2 (hCuR (mme h1)) (hCuR (mme h2)) hne
         have := clc hsub; have := cil w (Uu' c1 ∪ Uu' c2); have hce := ceom hc0u; change Cu'.card = Cu.card - 1 at hce; have hpos := cp_r ⟨c0, hc0u⟩; omega
       have hUw'_p : ∀ c1 ∈ Cw', ∀ c2 ∈ Cw', c1 ≠ c2 -> Cw'.card + 1 <= (Uw' c1 ∪ Uw' c2).card := fun c1 h1 c2 h2 hne => by
         have hsub : U w c1 ∪ U w c2 ⊆ insert u (Uw' c1 ∪ Uw' c2) := fun x hx => by
           by_cases hxu : x = u; exact hxu ▸ mis _ _
           exact mim (by rcases mump hx with hx1 | hx2; exact mul_ _ (memr ⟨hxu, hx1⟩); exact mur_ _ (memr ⟨hxu, hx2⟩))
         have := hU_pair w c1 c2 (hCwR (mme h1)) (hCwR (mme h2)) hne
         have := clc hsub; have := cil u (Uw' c1 ∪ Uw' c2); have hce := ceom hc0w; change Cw'.card = Cw.card - 1 at hce; have hpos := cp_r ⟨c0, hc0w⟩; omega
       obtain ⟨fu, fw, hfu_inj, hfu_mem, hfw_inj, hfw_mem, hdj_uw⟩ := hall_two_vertex_match Cu' Cw' Uu' Uw'
         (fun c hc => hUu1 c (mme hc)) hUu'_p
         (fun c hc => hUw1 c (mme hc))
         (fun c hc => hc0_ge2 c (memr ⟨(memp (minp hc).1).1,
           minr ⟨mme (minp hc).1, mme (minp hc).2⟩⟩)) hUw'_p
       obtain ⟨Nb, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _⟩ :=
         mk_nb_two e R huw Cu' Cw' ((esub _ _).trans hCuR) ((esub _ _).trans hCwR)
           (fun c hc => huS c (mme hc)) (fun c hc => hwS c (mme hc))
           (some c0) (fun c h => by have := Option.some.inj h; subst this; exact ⟨hCuR hc0u, hLuw, hdj0, nmer _ _, nmer _ _⟩)
           fu hfu_inj (fun c => mme (hfu_mem c)) (fun c => (memp (hfu_mem c)).1)
           fw hfw_inj (fun c => mme (hfw_mem c)) (fun c => (memp (hfw_mem c)).1) hdj_uw
       refine ⟨Nb, h1, h2, h3, h4, h5, ?_, ?_, h9, ?_⟩
       · intro c hc; by_cases hcc0 : c = c0
         · rw [hcc0]; exact ⟨{u, w}, h6 c0 rfl, mis _ _⟩
         · exact h7 c (memr ⟨hcc0, hc⟩)
       · intro c hc; by_cases hcc0 : c = c0
         · rw [hcc0]; exact ⟨{u, w}, h6 c0 rfl, mim (mss _)⟩
         · exact h8 c (memr ⟨hcc0, hc⟩)
       · intro c hnu hnw
         refine h10 c (fun h => hnu (Option.some.inj h ▸ hc0u)) (fun h => hnu (mme h)) (fun h => hnw (mme h))
     by_cases hi1 : (Cp ∩ Cq).card = 1
     · obtain ⟨c0, hc0eq⟩ := ce1p hi1
       have hc0i : c0 ∈ Cp ∩ Cq := hc0eq ▸ mss c0
       exact solve_shared p q hpq Cp Cq hCpR hCqR hp_av hq_av hp_deg hq_deg hUp'_pos hUq'_pos hedge
         ⟨c0, hc0i, fun c hc => by rw [hc0eq, erase_singleton] at hc; exact absurd hc (nme c)⟩
     · have hi2 : 2 <= (Cp ∩ Cq).card := by have := cp_r hinter; omega
       by_cases hq8 : 8 <= e.d2 q
       · have hex_c0 : ∃ c0 ∈ Cp ∩ Cq, ∀ c ∈ (Cp ∩ Cq).erase c0, 2 <= (Uq' c).card := by
           by_cases hbad : ∃ c0 ∈ Cp ∩ Cq, (Uq' c0).card <= 1
           · obtain ⟨c0, hc0i, hc0le⟩ := hbad
             refine ⟨c0, hc0i, fun c hc => ?_⟩
             have hne := (memp hc).1.symm; have hci := mme hc
             have hp2 := hUq'_pair c0 (hCqR (minp hc0i).2) c (hCqR (minp hci).2) hne
             have hu := cul (Uq' c0) (Uq' c); omega
           · push Not at hbad; obtain ⟨c0, hc0i⟩ := hinter
             exact ⟨c0, hc0i, fun c hc => hbad c (mme hc)⟩
         exact solve_shared p q hpq Cp Cq hCpR hCqR hp_av hq_av hp_deg hq_deg hUp'_pos hUq'_pos hedge hex_c0
       · have hp8 : 8 <= e.d2 p := by
           have h7p : 7 <= e.d2 p := (mfp hpP).2; have h7q : 7 <= e.d2 q := (mfp hqP).2
           by_contra hlt; exact hnot_both_d7 ⟨by omega, by omega, hi2⟩
         have hex_c0 : ∃ c0 ∈ Cq ∩ Cp, ∀ c ∈ (Cq ∩ Cp).erase c0, 2 <= (Up' c).card := by
           by_cases hbad : ∃ c0 ∈ Cq ∩ Cp, (Up' c0).card <= 1
           · obtain ⟨c0, hc0i, hc0le⟩ := hbad
             refine ⟨c0, hc0i, fun c hc => ?_⟩
             have hne := (memp hc).1.symm; have hci := mme hc
             have hp2 := hUp'_pair c0 (hCpR (minp hc0i).2) c (hCpR (minp hci).2) hne
             have hu := cul (Up' c0) (Up' c); omega
           · push Not at hbad; obtain ⟨c0, hc0i⟩ := hinter
             exact ⟨c0, inter_comm Cp Cq ▸ hc0i, fun c hc => hbad c (mme hc)⟩
         obtain ⟨Nb, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
           solve_shared q p hpq.symm Cq Cp hCqR hCpR hq_av hp_av hq_deg hp_deg hUq'_pos hUp'_pos
             (by rw [pair_comm]; exact hedge) hex_c0
         exact ⟨Nb, h1, h2, h3, h4, h5, h7, h6, fun c x hx => (h8 c x hx).symm, fun c hnp hnq => h9 c hnq hnp⟩
   ·
     have hinter_empty : Cp ∩ Cq = ∅ := not_nonempty_iff_eq_empty.mp hinter
     have hhall_p : ∀ S : Finset ↑Cp, S.card <= (S.biUnion fun c => Up' c.1).card := fun S => by
       by_cases h0 : S.card = 0; omega
       by_cases h1 : S.card = 1
       · obtain ⟨c, rfl⟩ := ce1p h1; rw [csing, singleton_biUnion]; exact hUp'_pos c.1 c.2
       · obtain ⟨c1, hc1⟩ := cp_p (by omega : 0 < S.card)
         obtain ⟨c2, hc2⟩ := cp_p (by rw [ceom hc1]; omega : 0 < (S.erase c1).card)
         have hne : c1.1 ≠ c2.1 := fun h => (memp hc2).1 (Subtype.ext h.symm)
         have hsub : Up' c1.1 ∪ Up' c2.1 ⊆ S.biUnion fun c => Up' c.1 :=
           usub (sbum (fun c : ↑Cp => Up' c.1) hc1)
             (sbum (fun c : ↑Cp => Up' c.1) (mme hc2))
         have hSle : S.card <= Cp.card := (clc (suniv S)).trans (by rw [cuniv, Fintype.card_coe])
         have := hUp'_pair c1.1 (hCpR c1.2) c2.1 (hCpR c2.2) hne; have := clc hsub; omega
     have hhall_q : ∀ S : Finset ↑Cq, S.card <= (S.biUnion fun c => Uq' c.1).card := fun S => by
       by_cases h0 : S.card = 0; omega
       by_cases h1 : S.card = 1
       · obtain ⟨c, rfl⟩ := ce1p h1; rw [csing, singleton_biUnion]; exact hUq'_pos c.1 c.2
       · obtain ⟨c1, hc1⟩ := cp_p (by omega : 0 < S.card)
         obtain ⟨c2, hc2⟩ := cp_p (by rw [ceom hc1]; omega : 0 < (S.erase c1).card)
         have hne : c1.1 ≠ c2.1 := fun h => (memp hc2).1 (Subtype.ext h.symm)
         have hsub : Uq' c1.1 ∪ Uq' c2.1 ⊆ S.biUnion fun c => Uq' c.1 :=
           usub (sbum (fun c : ↑Cq => Uq' c.1) hc1)
             (sbum (fun c : ↑Cq => Uq' c.1) (mme hc2))
         have hSle : S.card <= Cq.card := (clc (suniv S)).trans (by rw [cuniv, Fintype.card_coe])
         have := hUq'_pair c1.1 (hCqR c1.2) c2.1 (hCqR c2.2) hne; have := clc hsub; omega
     obtain ⟨fp, hfp_inj, hfp_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective (fun c : ↑Cp => Up' c.1)).mp hhall_p
     obtain ⟨fq, hfq_inj, hfq_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective (fun c : ↑Cq => Uq' c.1)).mp hhall_q
     obtain ⟨Nb, h1, h2, h3, h4, h5, _, h7, h8, h9, h10, _⟩ :=
       mk_nb_two e R hpq Cp Cq hCpR hCqR hpS hqS none (fun _ h => absurd h (by simp))
         fp hfp_inj (fun c => mme (hfp_mem c)) (fun c => (memp (hfp_mem c)).1)
         fq hfq_inj (fun c => mme (hfq_mem c)) (fun c => (memp (hfq_mem c)).1)
         (fun c hp hq => absurd (hinter_empty ▸ minr ⟨hp, hq⟩) (nme c))
     exact ⟨Nb, h1, h2, h3, h4, h5, h7, h8, h9, fun c hnp hnq => h10 c (by simp) hnp hnq⟩
 ·
   rcases hnot_both_av1 with hp2 | hq2
   · obtain ⟨Nb, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
       solve_noedge_dir q p hpq.symm Cq Cp hCqR hCpR hq_av hp2 hq_deg hp_deg (by rw [pair_comm]; exact hedge)
     exact ⟨Nb, h1, h2, h3, h4, h5, h7, h6, fun c x hx => (h8 c x hx).symm, fun c hnp hnq => h9 c hnq hnp⟩
   · exact solve_noedge_dir p q hpq Cp Cq hCpR hCqR hp_av hq2 hp_deg hq_deg hedge
private lemma branchB_match_two (e : P3Env) (hLg1 : (univ.filter fun c : Fin 7 => e.w c <= 4).card = 1)
   (T : (Finset (Fin 13))) (hTP : T ⊆ e.P) (hsT : e.s ∈ T)
   (hT_spec :
     (T = {e.s} /\ (∀ v ∈ e.P, v ≠ e.s -> 8 <= e.d2 v) /\ (e.P.card = 3 -> ∀ v ∈ e.P, e.d2 v = 9)) \/
     (∃ y2 ∈ e.P, e.s ≠ y2 /\ T = {e.s, y2} /\
       (e.d2 e.s = 7 \/ e.d2 y2 = 7 \/ (univ.filter fun u : Fin 13 => u ∉ e.P /\ e.d4 u = 0).card <= 1) /\
       (∀ u ∈ e.P, u ∉ T -> e.d2 u = 9 -> (∀ v ∈ e.P, e.d2 v ≠ 7) -> ∀ v ∈ e.P, 9 <= e.d2 v)))
   (A : Fin 7 -> (Finset (Fin 13))) (hAsub : ∀ c, A c ⊆ e.P) (hAav : ∀ c, ∀ v ∈ A c, 1 <= e.avail v c)
   (hAdeg : ∀ v ∈ e.P, (univ.filter fun c : Fin 7 => v ∈ A c).card = (if v ∈ T then e.d2 v - 6 else e.d2 v - 5))
   (hAcap : ∀ c, (A c).card <= cap1 e c)
   (hAphi : ∀ v ∈ e.P, ∀ j1 j2 : Fin 7, j1 ≠ j2 ->
     v ∈ A j1 -> 1 <= e.avail v j2 -> v ∉ A j2 -> (A j2).card + 1 <= cap1 e j2 ->
     (A j1).card + 100 * e.avail v j2 <= ((A j2).card + 1) + 100 * e.avail v j1)
   {cL : Fin 7} (hcLw : e.w cL <= 4)
   (hrest : ∀ c : Fin 7, c ≠ cL -> e.m c = 2 /\ 6 <= e.w c /\ e.w c <= 8 /\ cap1 e c = 2)
   (R : Finset (Fin 7)) (hcL_notR : cL ∉ R)
   {p q : Fin 13} (hpq : p ≠ q) (hPR : R.biUnion A = {p, q}) :
   ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
     (∀ c, N_base c ⊆ e.L.filter fun x => x.card = 2) /\
     (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
     (∀ c, ∀ x ∈ N_base c, Disjoint x (e.S c)) /\
     (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
     (∀ c, c ∉ R -> N_base c = ∅) /\
     (∀ c ∈ R, ∀ v ∈ A c, ∃ x ∈ N_base c, v ∈ x) := by
 have hRm2 : ∀ c ∈ R, e.m c = 2 := fun c hc => (hrest c (fun h => hcL_notR (h ▸ hc))).1
 have hpP : p ∈ e.P := by
   obtain ⟨c, _, hv⟩ := mbup (hPR.symm ▸ mis p {q}); exact hAsub c hv
 have hqP : q ∈ e.P := by
   obtain ⟨c, _, hv⟩ := mbup (hPR.symm ▸ mim (mss q)); exact hAsub c hv
 let Cp := R.filter fun c => p ∈ A c
 let Cq := R.filter fun c => q ∈ A c
 have hCpR : Cp ⊆ R := fsub _ _
 have hCqR : Cq ⊆ R := fsub _ _
 have hp_deg := (branchB_pair_union e T A hAav hAdeg R hRm2 hpP).1
 have hq_deg := (branchB_pair_union e T A hAav hAdeg R hRm2 hqP).1
 have hnot_both_av1 : (∀ c ∈ Cp, 2 <= e.avail p c) \/ (∀ c ∈ Cq, 2 <= e.avail q c) := by
   by_cases hp1 : ∃ c1 ∈ Cp, e.avail p c1 = 1
   · right; intro c2 hc2; by_contra hlt
     obtain ⟨c1, hc1, hav1⟩ := hp1
     have hav2 : e.avail q c2 = 1 := by have := hAav c2 q (mfp hc2).2; omega
     exact branchB_at_most_one_av1 e hLg1 T hTP hsT hT_spec A hAsub hAav hAdeg hAcap hAphi hcLw hrest hpq
       (fun h => hcL_notR (h ▸ (mfp hc1).1)) (fun h => hcL_notR (h ▸ (mfp hc2).1))
       (mfp hc1).2 (mfp hc2).2 hav1 hav2
   · left; push Not at hp1; intro c1 hc1; have := hAav c1 p (mfp hc1).2; have := hp1 c1 hc1; omega
 have hnot_both_d7 : ¬ (e.d2 p = 7 /\ e.d2 q = 7 /\ 2 <= (Cp ∩ Cq).card) := by
   rintro ⟨hp7, hq7, hi2⟩
   have hp_le := (clc (inter_subset_left (s₁ := Cp) (s₂ := Cq))).trans
     (clc (fun c hc => mfr ⟨mem_univ c, (mfp hc).2⟩ : Cp ⊆ univ.filter fun c => p ∈ A c))
   have hq_le := (clc (inter_subset_right (s₁ := Cp) (s₂ := Cq))).trans
     (clc (fun c hc => mfr ⟨mem_univ c, (mfp hc).2⟩ : Cq ⊆ univ.filter fun c => q ∈ A c))
   rw [hAdeg p hpP, hp7] at hp_le; rw [hAdeg q hqP, hq7] at hq_le
   have hp_nT : p ∉ T := fun h => by rw [if_pos h] at hp_le; omega
   have hq_nT : q ∉ T := fun h => by rw [if_pos h] at hq_le; omega
   have hsp : e.s ≠ p := fun h => hp_nT (h ▸ hsT)
   have hsq : e.s ≠ q := fun h => hq_nT (h ▸ hsT)
   have hP3 : e.P.card = 3 := by
     have hsub : ({e.s, p, q} : (Finset (Fin 13))) ⊆ e.P := isub e.hsP (isub hpP (ssir hqP))
     have h3 := clc hsub; rw [cinm (by simp [hsp, hsq]), cpair hpq] at h3
     have := e.hP3; change e.P.card <= 3 at this; omega
   rcases hT_spec with ⟨_, _, hall9⟩ | ⟨y2, hy2P, hsy2, hTeq, _, _⟩
   · have := hall9 hP3 p hpP; omega
   · have hTsub : T ⊆ (e.P.erase p).erase q := fun x hx =>
       memr ⟨fun h => hq_nT (h ▸ hx), memr ⟨fun h => hp_nT (h ▸ hx), hTP hx⟩⟩
     have h1 := clc hTsub; have hqer : q ∈ e.P.erase p := memr ⟨hpq.symm, hqP⟩
     rw [ceom hqer, ceom hpP, hP3, hTeq, cpair hsy2] at h1; omega
 have hav1_deg2 : ∀ (v : Fin 13) (Cv : Finset (Fin 7)), Cv = (R.filter fun c => v ∈ A c) ->
     (∃ c ∈ Cv, e.avail v c = 1) -> Cv.card <= 2 := fun v Cv hCv ⟨c, hc, hav1⟩ => by
   subst hCv
   have hneL : c ≠ cL := fun h => hcL_notR (h ▸ (mfp hc).1)
   have hchar := (branchB_av1_char e hLg1 T A hAsub hAav hAdeg hAcap hAphi hcLw hrest hneL (mfp hc).2 hav1).2.1
   have hsub : (R.filter fun k => v ∈ A k) ⊆ (univ.erase cL).filter fun k : Fin 7 => v ∈ A k := fun k hk =>
     mfr ⟨memr ⟨fun h => hcL_notR (h ▸ (mfp hk).1), mem_univ k⟩, (mfp hk).2⟩
   exact (clc hsub).trans hchar
 obtain ⟨Nb, h1, h2, h3, h4, h5, h6, h7, _, _⟩ :=
   branchB_match_two_core e R hRm2 hpq hpP hqP Cp Cq hCpR hCqR
     (fun c hc => hAav c p (mfp hc).2) (fun c hc => hAav c q (mfp hc).2)
     hp_deg hq_deg hnot_both_av1 hnot_both_d7 (hav1_deg2 p Cp rfl) (hav1_deg2 q Cq rfl)
 refine ⟨Nb, h1, h2, h3, h4, h5, fun c hcR v hvA => ?_⟩
 have hvpq : v ∈ ({p, q} : (Finset (Fin 13))) := hPR ▸ mbur ⟨c, hcR, hvA⟩
 rcases mimp hvpq with rfl | hvq
 · exact h6 c (mfr ⟨hcR, hvA⟩)
 · rw [msmp hvq] at hvA ⊢; exact h7 c (mfr ⟨hcR, hvA⟩)
private lemma hall_single (C : Finset (Fin 7)) (U : Fin 7 -> (Finset (Fin 13)))
   (h1 : ∀ c ∈ C, 1 <= (U c).card)
   (h2 : ∀ c1 ∈ C, ∀ c2 ∈ C, c1 ≠ c2 -> C.card <= (U c1 ∪ U c2).card) :
   ∃ f : ↑C -> Fin 13, Function.Injective f /\ ∀ c, f c ∈ U c.1 := by
 refine (Finset.all_card_le_biUnion_card_iff_exists_injective (fun c : ↑C => U c.1)).mp fun S => ?_
 by_cases h0 : S.card = 0; omega
 by_cases hs1 : S.card = 1
 · obtain ⟨c, rfl⟩ := ce1p hs1; rw [csing, singleton_biUnion]; exact h1 c.1 c.2
 · obtain ⟨c1, hc1⟩ := cp_p (by omega : 0 < S.card)
   obtain ⟨c2, hc2⟩ := cp_p (by rw [ceom hc1]; omega : 0 < (S.erase c1).card)
   have hne : c1.1 ≠ c2.1 := fun h => (memp hc2).1 (Subtype.ext h.symm)
   have hsub : U c1.1 ∪ U c2.1 ⊆ S.biUnion fun c => U c.1 :=
     usub (sbum (fun c : ↑C => U c.1) hc1)
       (sbum (fun c : ↑C => U c.1) (mme hc2))
   have hSle : S.card <= C.card := (clc (suniv S)).trans (by rw [cuniv, Fintype.card_coe])
   have := h2 c1.1 c1.2 c2.1 c2.2 hne; have := clc hsub; omega
private lemma hall_two_vertex_match_slack2 (Cp Cq : Finset (Fin 7))
   (Up Uq : Fin 7 -> (Finset (Fin 13)))
   (hp1 : ∀ c ∈ Cp, 1 <= (Up c).card)
   (hp2 : ∀ c1 ∈ Cp, ∀ c2 ∈ Cp, c1 ≠ c2 -> Cp.card <= (Up c1 ∪ Up c2).card)
   (hq1 : ∀ c ∈ Cq, 1 <= (Uq c).card)
   (hq12 : ∀ c ∈ Cp ∩ Cq, 2 <= (Uq c).card)
   (hq2 : ∀ c1 ∈ Cq, ∀ c2 ∈ Cq, c1 ≠ c2 -> Cq.card + 2 <= (Uq c1 ∪ Uq c2).card) :
   ∃ (fp : ↑Cp -> Fin 13) (fq : ↑Cq -> Fin 13),
     Function.Injective fp /\ (∀ c, fp c ∈ Up c.1) /\
     Function.Injective fq /\ (∀ c, fq c ∈ Uq c.1) /\
     ∀ (c : Fin 7) (hp : c ∈ Cp) (hq : c ∈ Cq), fp ⟨c, hp⟩ ≠ fq ⟨c, hq⟩ := by
 obtain ⟨fp, hfp_inj, hfp_mem⟩ := hall_single Cp Up hp1 hp2
 let V : Fin 7 -> (Finset (Fin 13)) := fun c => if hp : c ∈ Cp then (Uq c).erase (fp ⟨c, hp⟩) else Uq c
 have hV1 : ∀ c ∈ Cq, 1 <= (V c).card := fun c hc => by
   dsimp only [V]; split_ifs with hp
   · have h2 := hq12 c (minr ⟨hp, hc⟩)
     by_cases hm : fp ⟨c, hp⟩ ∈ Uq c
     · rw [ceom hm]; omega
     · rw [eenm hm]; omega
   · exact hq1 c hc
 have hV2 : ∀ c1 ∈ Cq, ∀ c2 ∈ Cq, c1 ≠ c2 -> Cq.card <= (V c1 ∪ V c2).card := fun c1 h1 c2 h2 hne => by
   have hu : Uq c1 ∪ Uq c2 ⊆ (V c1 ∪ V c2) ∪
       ((if hp1 : c1 ∈ Cp then ({fp ⟨c1, hp1⟩} : (Finset (Fin 13))) else ∅) ∪
        (if hp2 : c2 ∈ Cp then ({fp ⟨c2, hp2⟩} : (Finset (Fin 13))) else ∅)) := fun x hx => by
     rcases mump hx with hx1 | hx2
     · by_cases hp1 : c1 ∈ Cp
       · by_cases heq : x = fp ⟨c1, hp1⟩
         · exact mur_ _ (mul_ _ (by rw [dif_pos hp1, heq]; exact mss _))
         · exact mul_ _ (mul_ _ (by dsimp only [V]; rw [dif_pos hp1]; exact memr ⟨heq, hx1⟩))
       · exact mul_ _ (mul_ _ (by dsimp only [V]; rw [dif_neg hp1]; exact hx1))
     · by_cases hp2 : c2 ∈ Cp
       · by_cases heq : x = fp ⟨c2, hp2⟩
         · exact mur_ _ (mur_ _ (by rw [dif_pos hp2, heq]; exact mss _))
         · exact mul_ _ (mur_ _ (by dsimp only [V]; rw [dif_pos hp2]; exact memr ⟨heq, hx2⟩))
       · exact mul_ _ (mur_ _ (by dsimp only [V]; rw [dif_neg hp2]; exact hx2))
   have hc1 := clc hu
   have hc2 := cul (V c1 ∪ V c2)
     ((if hp1 : c1 ∈ Cp then ({fp ⟨c1, hp1⟩} : (Finset (Fin 13))) else ∅) ∪
      (if hp2 : c2 ∈ Cp then ({fp ⟨c2, hp2⟩} : (Finset (Fin 13))) else ∅))
   have hc3 := cul (if hp1 : c1 ∈ Cp then ({fp ⟨c1, hp1⟩} : (Finset (Fin 13))) else ∅)
     (if hp2 : c2 ∈ Cp then ({fp ⟨c2, hp2⟩} : (Finset (Fin 13))) else ∅)
   have hb1 : (if hp1 : c1 ∈ Cp then ({fp ⟨c1, hp1⟩} : (Finset (Fin 13))) else ∅).card <= 1 := by split_ifs <;> simp
   have hb2 : (if hp2 : c2 ∈ Cp then ({fp ⟨c2, hp2⟩} : (Finset (Fin 13))) else ∅).card <= 1 := by split_ifs <;> simp
   have hq := hq2 c1 h1 c2 h2 hne; omega
 obtain ⟨fq, hfq_inj, hfq_mem⟩ := hall_single Cq V hV1 hV2
 refine ⟨fp, fq, hfp_inj, hfp_mem, hfq_inj, fun c => ?_, fun c hp hq hEq => ?_⟩
 · have hm := hfq_mem c; dsimp only [V] at hm; split_ifs at hm with hp
   · exact mme hm
   · exact hm
 · have hm := hfq_mem ⟨c, hq⟩; dsimp only [V] at hm; rw [dif_pos hp] at hm
   exact (memp hm).1 hEq.symm
private lemma hall_two_vertex_match_avoid1 (Cp Cq : Finset (Fin 7))
   (Up Uq : Fin 7 -> (Finset (Fin 13)))
   (hp1 : ∀ c ∈ Cp, 1 <= (Up c).card)
   (hp2 : ∀ c1 ∈ Cp, ∀ c2 ∈ Cp, c1 ≠ c2 -> Cp.card + 1 <= (Up c1 ∪ Up c2).card)
   (hq1 : ∀ c ∈ Cq, 1 <= (Uq c).card)
   (hq12 : ∀ c ∈ Cp ∩ Cq, 2 <= (Uq c).card)
   (hq2 : ∀ c1 ∈ Cq, ∀ c2 ∈ Cq, c1 ≠ c2 -> Cq.card + 1 <= (Uq c1 ∪ Uq c2).card)
   {c_bad : Fin 7} (hcb_q : c_bad ∈ Cq) (hcb_np : c_bad ∉ Cp) (z0 : Fin 13)
   (hcb2 : 2 <= (Uq c_bad).card)
   (hswap_ok : 2 <= (Cp ∩ Cq).card \/ ∀ c ∈ Cp ∩ Cq, 2 <= (Up c).card) :
   ∃ (fp : ↑Cp -> Fin 13) (fq : ↑Cq -> Fin 13),
     Function.Injective fp /\ (∀ c, fp c ∈ Up c.1) /\
     Function.Injective fq /\ (∀ c, fq c ∈ Uq c.1) /\
     (∀ (c : Fin 7) (hp : c ∈ Cp) (hq : c ∈ Cq), fp ⟨c, hp⟩ ≠ fq ⟨c, hq⟩) /\
     fq ⟨c_bad, hcb_q⟩ ≠ z0 := by
 let Uq' : Fin 7 -> (Finset (Fin 13)) := fun c => if c = c_bad then (Uq c).erase z0 else Uq c
 have hUq'_sub : ∀ c, Uq' c ⊆ Uq c := fun c => by dsimp only [Uq']; split_ifs; exact esub _ _; exact Subset.rfl
 have hUq'_1 : ∀ c ∈ Cq, 1 <= (Uq' c).card := fun c hc => by
   dsimp only [Uq']; split_ifs with h
   · subst h; by_cases hm : z0 ∈ Uq c
     · rw [ceom hm]; omega
     · rw [eenm hm]; omega
   · exact hq1 c hc
 have hUq'_12 : ∀ c ∈ Cp ∩ Cq, 2 <= (Uq' c).card := fun c hc => by
   dsimp only [Uq']; rw [if_neg (fun h : c = c_bad => hcb_np (h ▸ (minp hc).1))]; exact hq12 c hc
 have hUq'_2 : ∀ c1 ∈ Cq, ∀ c2 ∈ Cq, c1 ≠ c2 ->
     (if c1 = c_bad \/ c2 = c_bad then Cq.card else Cq.card + 1) <= (Uq' c1 ∪ Uq' c2).card := fun c1 h1 c2 h2 hne => by
   have hsub : Uq c1 ∪ Uq c2 ⊆ insert z0 (Uq' c1 ∪ Uq' c2) := fun x hx => by
     by_cases hxz : x = z0; exact hxz ▸ mis _ _
     refine mim ?_
     rcases mump hx with hx1 | hx2
     · refine mul_ _ ?_; dsimp only [Uq']; split_ifs; exact memr ⟨hxz, hx1⟩; exact hx1
     · refine mur_ _ ?_; dsimp only [Uq']; split_ifs; exact memr ⟨hxz, hx2⟩; exact hx2
   split_ifs with hcb
   · have := hq2 c1 h1 c2 h2 hne; have := clc hsub; have := cil z0 (Uq' c1 ∪ Uq' c2); omega
   · push_neg at hcb; dsimp only [Uq']; rw [if_neg hcb.1, if_neg hcb.2]; exact hq2 c1 h1 c2 h2 hne
 obtain ⟨fp, hfp_inj, hfp_mem⟩ := hall_single Cp Up hp1 (fun c1 h1 c2 h2 hne => by have := hp2 c1 h1 c2 h2 hne; omega)
 let V : (↑Cp -> Fin 13) -> Fin 7 -> (Finset (Fin 13)) := fun f c =>
   if hp : c ∈ Cp then (Uq' c).erase (f ⟨c, hp⟩) else Uq' c
 have hV1 : ∀ (f : ↑Cp -> Fin 13) (c : Fin 7), c ∈ Cq -> 1 <= (V f c).card := fun f c hc => by
   dsimp only [V]; split_ifs with hp
   · have h2 := hUq'_12 c (minr ⟨hp, hc⟩)
     by_cases hm : f ⟨c, hp⟩ ∈ Uq' c
     · rw [ceom hm]; omega
     · rw [eenm hm]; omega
   · exact hUq'_1 c hc
 have hV2 : ∀ (f : ↑Cp -> Fin 13) (c1 c2 : Fin 7), c1 ∈ Cq -> c2 ∈ Cq -> c1 ≠ c2 ->
     Cq.card - 1 <= (V f c1 ∪ V f c2).card := fun f c1 c2 h1 h2 hne => by
   have hu : Uq' c1 ∪ Uq' c2 ⊆ (V f c1 ∪ V f c2) ∪
       ((if hp1 : c1 ∈ Cp then ({f ⟨c1, hp1⟩} : (Finset (Fin 13))) else ∅) ∪
        (if hp2 : c2 ∈ Cp then ({f ⟨c2, hp2⟩} : (Finset (Fin 13))) else ∅)) := fun x hx => by
     rcases mump hx with hx1 | hx2
     · by_cases hp1 : c1 ∈ Cp
       · by_cases heq : x = f ⟨c1, hp1⟩
         · exact mur_ _ (mul_ _ (by rw [dif_pos hp1, heq]; exact mss _))
         · exact mul_ _ (mul_ _ (by dsimp only [V]; rw [dif_pos hp1]; exact memr ⟨heq, hx1⟩))
       · exact mul_ _ (mul_ _ (by dsimp only [V]; rw [dif_neg hp1]; exact hx1))
     · by_cases hp2 : c2 ∈ Cp
       · by_cases heq : x = f ⟨c2, hp2⟩
         · exact mur_ _ (mur_ _ (by rw [dif_pos hp2, heq]; exact mss _))
         · exact mul_ _ (mur_ _ (by dsimp only [V]; rw [dif_pos hp2]; exact memr ⟨heq, hx2⟩))
       · exact mul_ _ (mur_ _ (by dsimp only [V]; rw [dif_neg hp2]; exact hx2))
   have hc1 := clc hu
   have hc2 := cul (V f c1 ∪ V f c2)
     ((if hp1 : c1 ∈ Cp then ({f ⟨c1, hp1⟩} : (Finset (Fin 13))) else ∅) ∪
      (if hp2 : c2 ∈ Cp then ({f ⟨c2, hp2⟩} : (Finset (Fin 13))) else ∅))
   have hc3 := cul (if hp1 : c1 ∈ Cp then ({f ⟨c1, hp1⟩} : (Finset (Fin 13))) else ∅)
     (if hp2 : c2 ∈ Cp then ({f ⟨c2, hp2⟩} : (Finset (Fin 13))) else ∅)
   have hq := hUq'_2 c1 h1 c2 h2 hne
   by_cases hcb : c1 = c_bad \/ c2 = c_bad
   · rw [if_pos hcb] at hq
     rcases hcb with rfl | rfl
     · have h0 : (if hp1 : c1 ∈ Cp then ({f ⟨c1, hp1⟩} : (Finset (Fin 13))) else ∅).card = 0 := by rw [dif_neg hcb_np]; simp
       have hb2 : (if hp2 : c2 ∈ Cp then ({f ⟨c2, hp2⟩} : (Finset (Fin 13))) else ∅).card <= 1 := by split_ifs <;> simp
       omega
     · have hb1 : (if hp1 : c1 ∈ Cp then ({f ⟨c1, hp1⟩} : (Finset (Fin 13))) else ∅).card <= 1 := by split_ifs <;> simp
       have h0 : (if hp2 : c2 ∈ Cp then ({f ⟨c2, hp2⟩} : (Finset (Fin 13))) else ∅).card = 0 := by rw [dif_neg hcb_np]; simp
       omega
   · rw [if_neg hcb] at hq
     have hb1 : (if hp1 : c1 ∈ Cp then ({f ⟨c1, hp1⟩} : (Finset (Fin 13))) else ∅).card <= 1 := by split_ifs <;> simp
     have hb2 : (if hp2 : c2 ∈ Cp then ({f ⟨c2, hp2⟩} : (Finset (Fin 13))) else ∅).card <= 1 := by split_ifs <;> simp
     omega
 have solve_with : ∀ (f : ↑Cp -> Fin 13), Function.Injective f -> (∀ c, f c ∈ Up c.1) ->
     Cq.card <= (Cq.biUnion (V f)).card ->
     ∃ (fp' : ↑Cp -> Fin 13) (fq : ↑Cq -> Fin 13),
       Function.Injective fp' /\ (∀ c, fp' c ∈ Up c.1) /\
       Function.Injective fq /\ (∀ c, fq c ∈ Uq c.1) /\
       (∀ (c : Fin 7) (hp : c ∈ Cp) (hq : c ∈ Cq), fp' ⟨c, hp⟩ ≠ fq ⟨c, hq⟩) /\
       fq ⟨c_bad, hcb_q⟩ ≠ z0 := fun f hfinj hfmem hbig => by
   have hhall_q : ∀ S : Finset ↑Cq, S.card <= (S.biUnion fun c => V f c.1).card := fun S => by
     by_cases h0 : S.card = 0; omega
     by_cases h1 : S.card = 1
     · obtain ⟨c, rfl⟩ := ce1p h1; rw [csing, singleton_biUnion]; exact hV1 f c.1 c.2
     by_cases hall : S.card < Cq.card
     · obtain ⟨c1, hc1⟩ := cp_p (by omega : 0 < S.card)
       obtain ⟨c2, hc2⟩ := cp_p (by rw [ceom hc1]; omega : 0 < (S.erase c1).card)
       have hne : c1.1 ≠ c2.1 := fun h => (memp hc2).1 (Subtype.ext h.symm)
       have hsub : V f c1.1 ∪ V f c2.1 ⊆ S.biUnion fun c => V f c.1 :=
         usub (sbum (fun c : ↑Cq => V f c.1) hc1)
           (sbum (fun c : ↑Cq => V f c.1) (mme hc2))
       have := hV2 f c1.1 c2.1 c1.2 c2.2 hne; have := clc hsub; omega
     · have hSle : S.card <= Cq.card := (clc (suniv S)).trans (by rw [cuniv, Fintype.card_coe])
       have hSeq : S = univ := eoscl (suniv S) (by rw [cuniv, Fintype.card_coe]; omega)
       have hbi : S.biUnion (fun c => V f c.1) = Cq.biUnion (V f) := by
         rw [hSeq]; ext x; simp only [mem_biUnion, mem_univ, true_and, Subtype.exists, exists_prop]
       rw [hbi]; omega
   obtain ⟨fq, hfq_inj, hfq_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective (fun c : ↑Cq => V f c.1)).mp hhall_q
   refine ⟨f, fq, hfinj, hfmem, hfq_inj, fun c => ?_, fun c hp hq hEq => ?_, ?_⟩
   · have hm := hfq_mem c; dsimp only [V] at hm; split_ifs at hm with hp
     · exact hUq'_sub c.1 (mme hm)
     · exact hUq'_sub c.1 hm
   · have hm := hfq_mem ⟨c, hq⟩; dsimp only [V] at hm; rw [dif_pos hp] at hm
     exact (memp hm).1 hEq.symm
   · have hm := hfq_mem ⟨c_bad, hcb_q⟩; dsimp only [V] at hm; rw [dif_neg hcb_np] at hm
     dsimp only [Uq'] at hm; rw [if_pos rfl] at hm; exact (memp hm).1
 by_cases hbig : Cq.card <= (Cq.biUnion (V fp)).card
 · exact solve_with fp hfp_inj hfp_mem hbig
 · let Y := Cq.biUnion (V fp)
   have hCq2 : 2 <= Cq.card := by
     by_contra hlt; rcases (by omega : Cq.card = 0 \/ Cq.card = 1) with h0 | h1
     · omega
     · obtain ⟨c0, h0eq⟩ := ce1p h1
       have h1' := hV1 fp c0 (h0eq ▸ mss c0)
       rw [h0eq, csing, singleton_biUnion] at hbig; omega
   have hYcard : Y.card = Cq.card - 1 := by
     obtain ⟨c1, hc1⟩ := cp_p (by omega : 0 < Cq.card)
     obtain ⟨c2, hc2⟩ := cp_p (by rw [ceom hc1]; omega : 0 < (Cq.erase c1).card)
     have hne := (memp hc2).1.symm; have hc2q := mme hc2
     have hsub : V fp c1 ∪ V fp c2 ⊆ Y := usub (sbum (V fp) hc1) (sbum (V fp) hc2q)
     have := hV2 fp c1 c2 hc1 hc2q hne; have := clc hsub; change ¬ Cq.card <= Y.card at hbig; omega
   have hother_in_Cp : ∀ c ∈ Cq.erase c_bad, ∃ hp : c ∈ Cp, fp ⟨c, hp⟩ ∈ Uq' c /\ fp ⟨c, hp⟩ ∉ Y := fun c hc => by
     have hne : c ≠ c_bad := (memp hc).1; have hcq := mme hc
     have hU2 := hUq'_2 c hcq c_bad hcb_q hne; rw [if_pos (Or.inr rfl)] at hU2
     have hcb_sub_Y : Uq' c_bad ⊆ Y := fun x hx =>
       mbur ⟨c_bad, hcb_q, by dsimp only [V]; rw [dif_neg hcb_np]; exact hx⟩
     have hcontra : Uq' c ⊆ Y -> False := fun hsub => by
       have := clc (usub hsub hcb_sub_Y); omega
     have hcCp : c ∈ Cp := by
       by_contra hnot
       exact hcontra (fun x hx => mbur ⟨c, hcq, by dsimp only [V]; rw [dif_neg hnot]; exact hx⟩)
     refine ⟨hcCp, ?_, ?_⟩
     · by_contra hnot
       exact hcontra (fun x hx => mbur ⟨c, hcq, by dsimp only [V]; rw [dif_pos hcCp, eenm hnot]; exact hx⟩)
     · intro hY
       refine hcontra fun x hx => ?_
       by_cases heq : x = fp ⟨c, hcCp⟩; exact heq ▸ hY
       exact mbur ⟨c, hcq, by dsimp only [V]; rw [dif_pos hcCp]; exact memr ⟨heq, hx⟩⟩
   have finish_swap : ∀ (c_star : Fin 7) (hcq : c_star ∈ Cq.erase c_bad) (hcp : c_star ∈ Cp)
       (fp' : ↑Cp -> Fin 13), Function.Injective fp' -> (∀ c, fp' c ∈ Up c.1) ->
       fp' ⟨c_star, hcp⟩ ≠ fp ⟨c_star, hcp⟩ ->
       (∀ (c : Fin 7) (hc : c ∈ Cp), c ∈ Cq -> c ≠ c_star -> fp' ⟨c, hc⟩ = fp ⟨c, hc⟩) ->
       ∃ (fp'' : ↑Cp -> Fin 13) (fq : ↑Cq -> Fin 13),
         Function.Injective fp'' /\ (∀ c, fp'' c ∈ Up c.1) /\
         Function.Injective fq /\ (∀ c, fq c ∈ Uq c.1) /\
         (∀ (c : Fin 7) (hp : c ∈ Cp) (hq : c ∈ Cq), fp'' ⟨c, hp⟩ ≠ fq ⟨c, hq⟩) /\
         fq ⟨c_bad, hcb_q⟩ ≠ z0 := fun c_star hcq hcp fp' hfp'_inj hfp'_mem hne_star hsame => by
     have hc_star_q : c_star ∈ Cq := mme hcq
     have ⟨_, hfp_in_Uq', hfp_notY⟩ := hother_in_Cp c_star hcq
     have hY_er : Y ⊆ (Cq.erase c_star).biUnion (V fp) := by
       by_cases h2 : Cq.card = 2
       · have her1 : (Cq.erase c_star).card = 1 := by rw [ceom hc_star_q, h2]
         obtain ⟨co, hoeq⟩ := ce1p her1
         have hcoq : co ∈ Cq := mme (hoeq ▸ mss co)
         have hsub : V fp co ⊆ Y := sbum (V fp) hcoq
         have hge := hV1 fp co hcoq
         have heq : V fp co = Y := eoscl hsub (by omega)
         rw [hoeq, singleton_biUnion, heq]
       · have her2 : 2 <= (Cq.erase c_star).card := by rw [ceom hc_star_q]; omega
         obtain ⟨ca, hca⟩ := cp_p (by omega : 0 < (Cq.erase c_star).card)
         obtain ⟨cb, hcb⟩ := cp_p (by rw [ceom hca]; omega : 0 < ((Cq.erase c_star).erase ca).card)
         have hneab := (memp hcb).1.symm; have hcb' := mme hcb
         have hcaq := mme hca; have hcbq := mme hcb'
         have hsub : V fp ca ∪ V fp cb ⊆ Y := usub (sbum (V fp) hcaq) (sbum (V fp) hcbq)
         have hge := hV2 fp ca cb hcaq hcbq hneab
         have heq : V fp ca ∪ V fp cb = Y := eoscl hsub (by omega)
         rw [← heq]; exact usub (sbum (V fp) hca) (sbum (V fp) hcb')
     have hY_sub : Y ⊆ Cq.biUnion (V fp') := fun y hy => by
       obtain ⟨c, hcer, hyc⟩ := mbup (hY_er hy)
       have hne := (memp hcer).1; have hcq' := mme hcer
       refine mbur ⟨c, hcq', ?_⟩
       dsimp only [V] at hyc ⊢; split_ifs at hyc ⊢ with hc
       · rw [hsame c hc hcq' hne]; exact hyc
       · exact hyc
     exact solve_with fp' hfp'_inj hfp'_mem (by
       have hfp_in : fp ⟨c_star, hcp⟩ ∈ Cq.biUnion (V fp') :=
         mbur ⟨c_star, hc_star_q, by
           dsimp only [V]; rw [dif_pos hcp]; exact memr ⟨hne_star.symm, hfp_in_Uq'⟩⟩
       have hsub : insert (fp ⟨c_star, hcp⟩) Y ⊆ Cq.biUnion (V fp') := isub hfp_in hY_sub
       have := clc hsub; rw [cinm hfp_notY, hYcard] at this; omega)
   have himg : (univ.image fp).card <= Cp.card := card_image_le.trans (by rw [cuniv, Fintype.card_coe])
   have finish_1swap : ∀ (c_star : Fin 7) (hcq : c_star ∈ Cq.erase c_bad) (hcp : c_star ∈ Cp) (x : Fin 13),
       x ∈ Up c_star -> x ∉ univ.image fp ->
       ∃ (fp'' : ↑Cp -> Fin 13) (fq : ↑Cq -> Fin 13),
         Function.Injective fp'' /\ (∀ c, fp'' c ∈ Up c.1) /\
         Function.Injective fq /\ (∀ c, fq c ∈ Uq c.1) /\
         (∀ (c : Fin 7) (hp : c ∈ Cp) (hq : c ∈ Cq), fp'' ⟨c, hp⟩ ≠ fq ⟨c, hq⟩) /\
         fq ⟨c_bad, hcb_q⟩ ≠ z0 := fun c_star hcq hcp x hx hxni => by
     let fp' : ↑Cp -> Fin 13 := fun c => if c.1 = c_star then x else fp c
     refine finish_swap c_star hcq hcp fp' (fun a b hEq => ?_) (fun c => ?_) ?_ (fun c hc _ hne => by dsimp only [fp']; rw [if_neg hne])
     · dsimp only [fp'] at hEq; by_cases ha : a.1 = c_star <;> by_cases hb : b.1 = c_star
       · exact Subtype.ext (ha.trans hb.symm)
       · rw [if_pos ha, if_neg hb] at hEq; exact absurd (hEq ▸ mem_image_of_mem fp (mem_univ b)) hxni
       · rw [if_neg ha, if_pos hb] at hEq; exact absurd (hEq.symm ▸ mem_image_of_mem fp (mem_univ a)) hxni
       · rw [if_neg ha, if_neg hb] at hEq; exact hfp_inj hEq
     · dsimp only [fp']; split_ifs with h; rw [h]; exact hx; exact hfp_mem c
     · dsimp only [fp']; rw [if_pos rfl]; intro hEq; exact hxni (hEq ▸ mem_image_of_mem fp (mem_univ (⟨c_star, hcp⟩ : ↑Cp)))
   by_cases h3 : 3 <= Cq.card
   · obtain ⟨c1, hc1⟩ := cp_p (by rw [ceom hcb_q]; omega : 0 < (Cq.erase c_bad).card)
     obtain ⟨c2, hc2⟩ := cp_p (by rw [ceom hc1, ceom hcb_q]; omega : 0 < ((Cq.erase c_bad).erase c1).card)
     have hne12 := (memp hc2).1.symm; have hc2' := mme hc2
     have hc1p := (hother_in_Cp c1 hc1).1; have hc2p := (hother_in_Cp c2 hc2').1
     have hU12 := hp2 c1 hc1p c2 hc2p hne12
     have hex : ((Up c1 ∪ Up c2) \ univ.image fp).Nonempty := by
       rw [← card_pos]; have := csdi (Up c1 ∪ Up c2) (univ.image fp)
       have : ((Up c1 ∪ Up c2) ∩ univ.image fp).card <= (univ.image fp).card := clc inter_subset_right; omega
     obtain ⟨x, hx⟩ := hex; obtain ⟨hxu, hxni⟩ := msdp hx
     rcases mump hxu with h1 | h2
     · exact finish_1swap c1 hc1 hc1p x h1 hxni
     · exact finish_1swap c2 hc2' hc2p x h2 hxni
   · obtain ⟨c1, hc1⟩ := cp_p (by rw [ceom hcb_q]; omega : 0 < (Cq.erase c_bad).card)
     have hc1p := (hother_in_Cp c1 hc1).1; have hc1q := mme hc1
     have hinter_eq : Cp ∩ Cq = {c1} := by
       ext k; simp only [mem_inter, mem_singleton]; constructor
       · rintro ⟨hkp, hkq⟩
         have hne : k ≠ c_bad := fun h => hcb_np (h ▸ hkp)
         have hmem : k ∈ Cq.erase c_bad := memr ⟨hne, hkq⟩
         have hcard1 : (Cq.erase c_bad).card = 1 := by rw [ceom hcb_q]; omega
         obtain ⟨a, ha⟩ := ce1p hcard1
         rw [ha, mem_singleton] at hmem hc1; exact hmem.trans hc1.symm
       · rintro rfl; exact ⟨hc1p, hc1q⟩
     have hUp1_ge2 : 2 <= (Up c1).card := by
       rcases hswap_ok with hge2 | hall2
       · rw [hinter_eq, csing] at hge2; omega
       · exact hall2 c1 (minr ⟨hc1p, hc1q⟩)
     by_cases hdir : ((Up c1) \ univ.image fp).Nonempty
     · obtain ⟨x, hx⟩ := hdir; obtain ⟨hx1, hxni⟩ := msdp hx
       exact finish_1swap c1 hc1 hc1p x hx1 hxni
     · have hpos_er : 0 < ((Up c1).erase (fp ⟨c1, hc1p⟩)).card := by
         have hm : fp ⟨c1, hc1p⟩ ∈ Up c1 := hfp_mem ⟨c1, hc1p⟩
         rw [ceom hm]; omega
       obtain ⟨y, hy⟩ := cp_p hpos_er
       have hyn1 : y ≠ fp ⟨c1, hc1p⟩ := (memp hy).1
       have hyUp1 : y ∈ Up c1 := mme hy
       have hyimg : y ∈ univ.image fp := by
         by_contra hnot; exact hdir ⟨y, msdr ⟨hyUp1, hnot⟩⟩
       obtain ⟨c2, _, hc2eq⟩ := mem_image.mp hyimg
       have hne12 : c1 ≠ c2.1 := fun h => hyn1 (hc2eq.symm.trans (congrArg fp (Subtype.ext h.symm)))
       have hc2_nq : c2.1 ∉ Cq := fun hq => by
         have : c2.1 ∈ Cp ∩ Cq := minr ⟨c2.2, hq⟩
         rw [hinter_eq, mem_singleton] at this; exact hne12 this.symm
       have hU12 := hp2 c1 hc1p c2.1 c2.2 hne12
       have hex : ((Up c1 ∪ Up c2.1) \ univ.image fp).Nonempty := by
         rw [← card_pos]; have := csdi (Up c1 ∪ Up c2.1) (univ.image fp)
         have : ((Up c1 ∪ Up c2.1) ∩ univ.image fp).card <= (univ.image fp).card := clc inter_subset_right; omega
       obtain ⟨x, hx⟩ := hex; obtain ⟨hxu, hxni⟩ := msdp hx
       rcases mump hxu with h1 | h2
       · exact finish_1swap c1 hc1 hc1p x h1 hxni
       · let fp' : ↑Cp -> Fin 13 := fun c => if c.1 = c1 then y else if c.1 = c2.1 then x else fp c
         refine finish_swap c1 hc1 hc1p fp' (fun a b hEq => ?_) (fun c => ?_) ?_ (fun c hc hcq' hne => ?_)
         · dsimp only [fp'] at hEq
           by_cases ha1 : a.1 = c1 <;> by_cases hb1 : b.1 = c1
           · exact Subtype.ext (ha1.trans hb1.symm)
           · rw [if_pos ha1, if_neg hb1] at hEq
             by_cases hb2 : b.1 = c2.1
             · rw [if_pos hb2] at hEq; exact absurd (hEq ▸ hyimg) hxni
             · rw [if_neg hb2] at hEq; exact absurd (congrArg Subtype.val (hfp_inj (hc2eq.trans hEq))) (Ne.symm hb2)
           · rw [if_neg ha1, if_pos hb1] at hEq
             by_cases ha2 : a.1 = c2.1
             · rw [if_pos ha2] at hEq; exact absurd (hEq.symm ▸ hyimg) hxni
             · rw [if_neg ha2] at hEq; exact absurd (congrArg Subtype.val (hfp_inj (hc2eq.trans hEq.symm))) (Ne.symm ha2)
           · rw [if_neg ha1, if_neg hb1] at hEq
             by_cases ha2 : a.1 = c2.1 <;> by_cases hb2 : b.1 = c2.1
             · exact Subtype.ext (ha2.trans hb2.symm)
             · rw [if_pos ha2, if_neg hb2] at hEq; exact absurd (hEq ▸ mem_image_of_mem fp (mem_univ b)) hxni
             · rw [if_neg ha2, if_pos hb2] at hEq; exact absurd (hEq.symm ▸ mem_image_of_mem fp (mem_univ a)) hxni
             · rw [if_neg ha2, if_neg hb2] at hEq; exact hfp_inj hEq
         · dsimp only [fp']; split_ifs with h1' h2'
           · rw [h1']; exact hyUp1
           · rw [h2']; exact h2
           · exact hfp_mem c
         · dsimp only [fp']; rw [if_pos rfl]; exact hyn1
         · dsimp only [fp']; rw [if_neg hne, if_neg (fun h : c = c2.1 => hc2_nq (h ▸ hcq'))]
private lemma mk_nb_three (e : P3Env) (R : Finset (Fin 7))
   {v0 v1 v2 : Fin 13} (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h12 : v1 ≠ v2)
   (C0 C1 C2 : Finset (Fin 7)) (hC0R : C0 ⊆ R) (hC1R : C1 ⊆ R) (hC2R : C2 ⊆ R)
   (h012 : ∀ c, c ∈ C0 -> c ∈ C1 -> c ∉ C2)
   (h0S : ∀ c ∈ C0, v0 ∉ e.S c) (h1S : ∀ c ∈ C1, v1 ∉ e.S c) (h2S : ∀ c ∈ C2, v2 ∉ e.S c)
   (f0 : ↑C0 -> Fin 13) (hf0_inj : Function.Injective f0)
   (hf0_mem : ∀ c : ↑C0, f0 c ∈ ((e.L.filter fun x => x.card = 2 /\ v0 ∈ x).biUnion fun x => x.erase v0) \ e.S c.1)
   (f1 : ↑C1 -> Fin 13) (hf1_inj : Function.Injective f1)
   (hf1_mem : ∀ c : ↑C1, f1 c ∈ ((e.L.filter fun x => x.card = 2 /\ v1 ∈ x).biUnion fun x => x.erase v1) \ e.S c.1)
   (f2 : ↑C2 -> Fin 13) (hf2_inj : Function.Injective f2)
   (hf2_mem : ∀ c : ↑C2, f2 c ∈ ((e.L.filter fun x => x.card = 2 /\ v2 ∈ x).biUnion fun x => x.erase v2) \ e.S c.1)
   (hd01 : ∀ (c : Fin 7) (h0 : c ∈ C0) (h1 : c ∈ C1), f0 ⟨c, h0⟩ ≠ f1 ⟨c, h1⟩ /\ f0 ⟨c, h0⟩ ≠ v1 /\ f1 ⟨c, h1⟩ ≠ v0)
   (hd02 : ∀ (c : Fin 7) (h0 : c ∈ C0) (h2 : c ∈ C2), f0 ⟨c, h0⟩ ≠ f2 ⟨c, h2⟩ /\ f0 ⟨c, h0⟩ ≠ v2 /\ f2 ⟨c, h2⟩ ≠ v0)
   (hd12 : ∀ (c : Fin 7) (h1 : c ∈ C1) (h2 : c ∈ C2), f1 ⟨c, h1⟩ ≠ f2 ⟨c, h2⟩ /\ f1 ⟨c, h1⟩ ≠ v2 /\ f2 ⟨c, h2⟩ ≠ v1)
   (hnc01 : ∀ (c0 : ↑C0) (c1 : ↑C1), ¬ (f0 c0 = v1 /\ f1 c1 = v0))
   (hnc02 : ∀ (c0 : ↑C0) (c2 : ↑C2), ¬ (f0 c0 = v2 /\ f2 c2 = v0))
   (hnc12 : ∀ (c1 : ↑C1) (c2 : ↑C2), ¬ (f1 c1 = v2 /\ f2 c2 = v1)) :
   ∃ Nb : Fin 7 -> Finset (Finset (Fin 13)),
     (∀ c, Nb c ⊆ e.L.filter fun x => x.card = 2) /\
     (∀ c, ∀ e₁ ∈ Nb c, ∀ e₂ ∈ Nb c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
     (∀ c, ∀ x ∈ Nb c, Disjoint x (e.S c)) /\
     (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (Nb c₁) (Nb c₂)) /\
     (∀ c, c ∉ R -> Nb c = ∅) /\
     (∀ c ∈ C0, ∃ x ∈ Nb c, v0 ∈ x) /\
     (∀ c ∈ C1, ∃ x ∈ Nb c, v1 ∈ x) /\
     (∀ c ∈ C2, ∃ x ∈ Nb c, v2 ∈ x) /\
     (∀ c, c ∉ C0 -> c ∉ C1 -> c ∉ C2 -> Nb c = ∅) /\
     (∀ c, ∀ x ∈ Nb c, (∃ h : c ∈ C0, x = {v0, f0 ⟨c, h⟩}) \/ (∃ h : c ∈ C1, x = {v1, f1 ⟨c, h⟩}) \/ (∃ h : c ∈ C2, x = {v2, f2 ⟨c, h⟩})) := by
 let Nb : Fin 7 -> Finset (Finset (Fin 13)) := fun c =>
   (if h0 : c ∈ C0 then {{v0, f0 ⟨c, h0⟩}} else ∅) ∪
   (if h1 : c ∈ C1 then {{v1, f1 ⟨c, h1⟩}} else ∅) ∪
   (if h2 : c ∈ C2 then {{v2, f2 ⟨c, h2⟩}} else ∅)
 have hmem : ∀ c x, x ∈ Nb c ->
     (∃ h : c ∈ C0, x = {v0, f0 ⟨c, h⟩}) \/ (∃ h : c ∈ C1, x = {v1, f1 ⟨c, h⟩}) \/ (∃ h : c ∈ C2, x = {v2, f2 ⟨c, h⟩}) := fun c x hx => by
   dsimp only [Nb] at hx
   rcases mump hx with h01' | h2'
   · rcases mump h01' with h0' | h1'
     · split_ifs at h0' with h0; exact Or.inl ⟨h0, msmp h0'⟩; exact absurd h0' (nme x)
     · split_ifs at h1' with h1; exact Or.inr (Or.inl ⟨h1, msmp h1'⟩); exact absurd h1' (nme x)
   · split_ifs at h2' with h2; exact Or.inr (Or.inr ⟨h2, msmp h2'⟩); exact absurd h2' (nme x)
 have hedge : ∀ (v : Fin 13) (C : Finset (Fin 7)) (f : ↑C -> Fin 13),
     (∀ c ∈ C, v ∉ e.S c) ->
     (∀ c : ↑C, f c ∈ ((e.L.filter fun x => x.card = 2 /\ v ∈ x).biUnion fun x => x.erase v) \ e.S c.1) ->
     ∀ (c : Fin 7) (h : c ∈ C), ({v, f ⟨c, h⟩} : (Finset (Fin 13))) ∈ e.L /\ ({v, f ⟨c, h⟩} : (Finset (Fin 13))).card = 2 /\
       f ⟨c, h⟩ ≠ v /\ Disjoint ({v, f ⟨c, h⟩} : (Finset (Fin 13))) (e.S c) := fun v C f hvS hf c h => by
   have hX := msdp (hf ⟨c, h⟩)
   obtain ⟨hL, hc2, hne⟩ := edge_of_N2 e.L e.hlin hX.1
   refine ⟨hL, hc2, hne, dlp fun u hu huS => ?_⟩
   rcases mimp hu with rfl | hu'
   · exact hvS c h huS
   · rw [msmp hu'] at huS; exact hX.2 huS
 have he0 := hedge v0 C0 f0 h0S hf0_mem
 have he1 := hedge v1 C1 f1 h1S hf1_mem
 have he2 := hedge v2 C2 f2 h2S hf2_mem
 have hpair_dj : ∀ {a b x y : Fin 13}, a ≠ b -> x ≠ y -> x ≠ b -> y ≠ a -> Disjoint ({a, x} : (Finset (Fin 13))) {b, y} :=
   fun hab hxy hxb hya => dlp fun u hu1 hu2 => by
     rcases mimp hu1 with rfl | hu1' <;> rcases mimp hu2 with h | hu2'
     · exact hab h
     · exact hya (msmp hu2').symm
     · exact hxb ((msmp hu1').symm.trans h)
     · exact hxy ((msmp hu1').symm.trans (msmp hu2'))
 have hpair_ne : ∀ {a b x y : Fin 13}, a ≠ b -> ¬ (x = b /\ y = a) -> ({a, x} : (Finset (Fin 13))) ≠ {b, y} :=
   fun {a b x y} hab hnc hEq => by
     have ha : a ∈ ({b, y} : (Finset (Fin 13))) := hEq ▸ mis a {x}
     have hb : b ∈ ({a, x} : (Finset (Fin 13))) := hEq.symm ▸ mis b {y}
     rcases mimp ha with h | h; exact hab h
     rcases mimp hb with h' | h'; exact hab h'.symm
     exact hnc ⟨(msmp h').symm, (msmp h).symm⟩
 have hsame_inj : ∀ {v : Fin 13} {C : Finset (Fin 7)} {f : ↑C -> Fin 13},
     Function.Injective f -> (∀ (c : Fin 7) (h : c ∈ C), f ⟨c, h⟩ ≠ v) ->
     ∀ {c1 c2 : Fin 7} (h1 : c1 ∈ C) (h2 : c2 ∈ C), c1 ≠ c2 -> ({v, f ⟨c1, h1⟩} : (Finset (Fin 13))) ≠ {v, f ⟨c2, h2⟩} :=
   fun {v C f} hfinj hfne {c1 c2} h1 h2 hne hEq => by
     have hm : f ⟨c1, h1⟩ ∈ ({v, f ⟨c2, h2⟩} : (Finset (Fin 13))) := hEq ▸ mim (mss _)
     rcases mimp hm with h | h
     · exact hfne _ h1 h
     · exact hne (congrArg Subtype.val (hfinj (msmp h)))
 refine ⟨Nb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hmem⟩
 · intro c x hx; rcases hmem c x hx with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
   · exact mfr ⟨(he0 c h).1, (he0 c h).2.1⟩
   · exact mfr ⟨(he1 c h).1, (he1 c h).2.1⟩
   · exact mfr ⟨(he2 c h).1, (he2 c h).2.1⟩
 · intro c e1 h1 e2 h2 hne
   rcases hmem c e1 h1 with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
     rcases hmem c e2 h2 with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩
   · exact absurd rfl hne
   · have ⟨x1, x2, x3⟩ := hd01 c a b; exact hpair_dj h01 x1 x2 x3
   · have ⟨x1, x2, x3⟩ := hd02 c a b; exact hpair_dj h02 x1 x2 x3
   · have ⟨x1, x2, x3⟩ := hd01 c b a; exact (hpair_dj h01 x1 x2 x3).symm
   · exact absurd rfl hne
   · have ⟨x1, x2, x3⟩ := hd12 c a b; exact hpair_dj h12 x1 x2 x3
   · have ⟨x1, x2, x3⟩ := hd02 c b a; exact (hpair_dj h02 x1 x2 x3).symm
   · have ⟨x1, x2, x3⟩ := hd12 c b a; exact (hpair_dj h12 x1 x2 x3).symm
   · exact absurd rfl hne
 · intro c x hx; rcases hmem c x hx with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
   · exact (he0 c h).2.2.2
   · exact (he1 c h).2.2.2
   · exact (he2 c h).2.2.2
 · intro c1 c2 hne; refine dlp fun x h1 h2 => ?_
   rcases hmem c1 x h1 with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
     rcases hmem c2 _ h2 with ⟨b, hEq⟩ | ⟨b, hEq⟩ | ⟨b, hEq⟩
   · exact hsame_inj hf0_inj (fun c h => (he0 c h).2.2.1) a b hne hEq
   · exact hpair_ne h01 (hnc01 ⟨c1, a⟩ ⟨c2, b⟩) hEq
   · exact hpair_ne h02 (hnc02 ⟨c1, a⟩ ⟨c2, b⟩) hEq
   · exact hpair_ne h01 (hnc01 ⟨c2, b⟩ ⟨c1, a⟩) hEq.symm
   · exact hsame_inj hf1_inj (fun c h => (he1 c h).2.2.1) a b hne hEq
   · exact hpair_ne h12 (hnc12 ⟨c1, a⟩ ⟨c2, b⟩) hEq
   · exact hpair_ne h02 (hnc02 ⟨c2, b⟩ ⟨c1, a⟩) hEq.symm
   · exact hpair_ne h12 (hnc12 ⟨c2, b⟩ ⟨c1, a⟩) hEq.symm
   · exact hsame_inj hf2_inj (fun c h => (he2 c h).2.2.1) a b hne hEq
 · intro c hcR; rw [eq_empty_iff_forall_notMem]; intro x hx
   rcases hmem c x hx with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
   · exact hcR (hC0R h)
   · exact hcR (hC1R h)
   · exact hcR (hC2R h)
 · intro c hc; exact ⟨{v0, f0 ⟨c, hc⟩}, by dsimp only [Nb]; exact mul_ _ (mul_ _ (by rw [dif_pos hc]; exact mss _)), mis _ _⟩
 · intro c hc; exact ⟨{v1, f1 ⟨c, hc⟩}, by dsimp only [Nb]; exact mul_ _ (mur_ _ (by rw [dif_pos hc]; exact mss _)), mis _ _⟩
 · intro c hc; exact ⟨{v2, f2 ⟨c, hc⟩}, by dsimp only [Nb]; exact mur_ _ (by rw [dif_pos hc]; exact mss _), mis _ _⟩
 · intro c h0 h1 h2; rw [eq_empty_iff_forall_notMem]; intro x hx
   rcases hmem c x hx with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
   · exact h0 h
   · exact h1 h
   · exact h2 h
private lemma add_peel_edge (e : P3Env) (R : Finset (Fin 7))
   (Nb : Fin 7 -> Finset (Finset (Fin 13)))
   (h1 : ∀ c, Nb c ⊆ e.L.filter fun x => x.card = 2)
   (h2 : ∀ c, ∀ e₁ ∈ Nb c, ∀ e₂ ∈ Nb c, e₁ ≠ e₂ -> Disjoint e₁ e₂)
   (h3 : ∀ c, ∀ x ∈ Nb c, Disjoint x (e.S c))
   (h4 : ∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (Nb c₁) (Nb c₂))
   (h5 : ∀ c, c ∉ R -> Nb c = ∅)
   {c_p : Fin 7} (hcpR : c_p ∈ R) (hcp_emp : Nb c_p = ∅)
   {u w : Fin 13} (huw : u ≠ w) (hLuw : ({u, w} : (Finset (Fin 13))) ∈ e.L)
   (hdjS : Disjoint ({u, w} : (Finset (Fin 13))) (e.S c_p))
   (hnot_used : ∀ c, ({u, w} : (Finset (Fin 13))) ∉ Nb c) :
   ∃ Nb' : Fin 7 -> Finset (Finset (Fin 13)),
     (∀ c, Nb' c ⊆ e.L.filter fun x => x.card = 2) /\
     (∀ c, ∀ e₁ ∈ Nb' c, ∀ e₂ ∈ Nb' c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
     (∀ c, ∀ x ∈ Nb' c, Disjoint x (e.S c)) /\
     (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (Nb' c₁) (Nb' c₂)) /\
     (∀ c, c ∉ R -> Nb' c = ∅) /\
     (∀ c, Nb c ⊆ Nb' c) /\
     ({u, w} : (Finset (Fin 13))) ∈ Nb' c_p /\
     (∀ c, c ≠ c_p -> Nb' c = Nb c) := by
 let Nb' : Fin 7 -> Finset (Finset (Fin 13)) := fun c => if c = c_p then {{u, w}} else Nb c
 refine ⟨Nb', ?_, ?_, ?_, ?_, ?_, ?_, by dsimp only [Nb']; rw [if_pos rfl]; exact mss _, fun c hne => by dsimp only [Nb']; rw [if_neg hne]⟩
 · intro c x hx; dsimp only [Nb'] at hx; split_ifs at hx with h
   · rw [msmp hx]; exact mfr ⟨hLuw, cpair huw⟩
   · exact h1 c hx
 · intro c e1 he1 e2 he2 hne; dsimp only [Nb'] at he1 he2; split_ifs at he1 he2 with h
   · exact absurd ((msmp he1).trans (msmp he2).symm) hne
   · exact h2 c e1 he1 e2 he2 hne
 · intro c x hx; dsimp only [Nb'] at hx; split_ifs at hx with h
   · subst h; rw [msmp hx]; exact hdjS
   · exact h3 c x hx
 · intro c1 c2 hne; refine dlp fun x hx1 hx2 => ?_
   dsimp only [Nb'] at hx1 hx2; split_ifs at hx1 with h1' <;> split_ifs at hx2 with h2'
   · exact hne (h1'.trans h2'.symm)
   · rw [msmp hx1] at hx2; exact hnot_used c2 hx2
   · rw [msmp hx2] at hx1; exact hnot_used c1 hx1
   · exact dl_p (h4 c1 c2 hne) hx1 hx2
 · intro c hcR; dsimp only [Nb']; rw [if_neg (fun h : c = c_p => hcR (h ▸ hcpR))]; exact h5 c hcR
 · intro c; dsimp only [Nb']; split_ifs with h; rw [h, hcp_emp]; exact empty_subset _; exact Subset.rfl
private lemma branchB_av1_shared_ge2 (e : P3Env)
   (hLg1 : (univ.filter fun c : Fin 7 => e.w c <= 4).card = 1)
   (T : (Finset (Fin 13))) (A : Fin 7 -> (Finset (Fin 13)))
   (hAsub : ∀ c, A c ⊆ e.P) (hAav : ∀ c, ∀ v ∈ A c, 1 <= e.avail v c)
   (hAdeg : ∀ v ∈ e.P, (univ.filter fun c : Fin 7 => v ∈ A c).card = (if v ∈ T then e.d2 v - 6 else e.d2 v - 5))
   (hAcap : ∀ c, (A c).card <= cap1 e c)
   (hAphi : ∀ v ∈ e.P, ∀ j1 j2 : Fin 7, j1 ≠ j2 ->
     v ∈ A j1 -> 1 <= e.avail v j2 -> v ∉ A j2 -> (A j2).card + 1 <= cap1 e j2 ->
     (A j1).card + 100 * e.avail v j2 <= ((A j2).card + 1) + 100 * e.avail v j1)
   {cL : Fin 7} (hcLw : e.w cL <= 4)
   (hrest : ∀ c : Fin 7, c ≠ cL -> e.m c = 2 /\ 6 <= e.w c /\ e.w c <= 8 /\ cap1 e c = 2)
   {v x y : Fin 13} (hvx : v ≠ x) (hvy : v ≠ y) (hxy : x ≠ y)
   (hPR : (univ.erase cL).biUnion A = {v, x, y})
   {c : Fin 7} (hcne : c ≠ cL) (hvA : v ∈ A c) (hav1 : e.avail v c = 1) :
   (if v ∈ e.S cL then 5 else 4) - ((univ.erase cL).filter fun k => v ∈ A k).card <=
     ((univ.erase cL).filter fun k => x ∈ A k /\ y ∈ A k).card := by
 have hPeq : e.P = {v, x, y} := by
   have hsub : ({v, x, y} : (Finset (Fin 13))) ⊆ e.P := fun u hu => by
     obtain ⟨k, _, huk⟩ := mbup (hPR.symm ▸ hu); exact hAsub k huk
   have hcard : ({v, x, y} : (Finset (Fin 13))).card = 3 := by
     rw [cinm (by simp [hvx, hvy]), cpair hxy]
   have hP3 : e.P.card <= 3 := e.hP3
   exact (eoscl hsub (by omega)).symm
 have ⟨_, _, _, hfull⟩ := branchB_av1_char e hLg1 T A hAsub hAav hAdeg hAcap hAphi hcLw hrest hcne hvA hav1
 have hsub : ((univ.erase cL).filter fun k : Fin 7 => v ∉ A k /\ (A k).card = 2) ⊆
     (univ.erase cL).filter fun k : Fin 7 => x ∈ A k /\ y ∈ A k := fun k hk => by
   obtain ⟨hker, hvn, hAk2⟩ := mfp hk
   have hAsub_xy : A k ⊆ ({x, y} : (Finset (Fin 13))) := fun u hu => by
     have huP : u ∈ ({v, x, y} : (Finset (Fin 13))) := hPeq ▸ hAsub k hu
     rcases mimp huP with rfl | hxy'
     · exact absurd hu hvn
     · exact hxy'
   have hAeq : A k = {x, y} := eoscl hAsub_xy (by rw [cpair hxy, hAk2])
   exact mfr ⟨hker, hAeq ▸ mis x {y}, hAeq ▸ mim (mss y)⟩
 exact hfull.trans (clc hsub)
private lemma hall_two_vertex_match_each (Cp Cq : Finset (Fin 7))
   (Up Uq : Fin 7 -> (Finset (Fin 13)))
   (hp1 : ∀ c ∈ Cp, 1 <= (Up c).card)
   (hp2 : ∀ c1 ∈ Cp, ∀ c2 ∈ Cp, c1 ≠ c2 -> Cp.card + 1 <= (Up c1 ∪ Up c2).card)
   (hq_each : ∀ c ∈ Cq, Cq.card <= (Uq c).card)
   (hq12 : ∀ c ∈ Cp ∩ Cq, 2 <= (Uq c).card) :
   ∃ (fp : ↑Cp -> Fin 13) (fq : ↑Cq -> Fin 13),
     Function.Injective fp /\ (∀ c, fp c ∈ Up c.1) /\
     Function.Injective fq /\ (∀ c, fq c ∈ Uq c.1) /\
     ∀ (c : Fin 7) (hp : c ∈ Cp) (hq : c ∈ Cq), fp ⟨c, hp⟩ ≠ fq ⟨c, hq⟩ := by
 obtain ⟨fp, hfp_inj, hfp_mem⟩ := hall_single Cp Up hp1 (fun c1 h1 c2 h2 hne => by have := hp2 c1 h1 c2 h2 hne; omega)
 let V : (↑Cp -> Fin 13) -> Fin 7 -> (Finset (Fin 13)) := fun f c =>
   if hp : c ∈ Cp then (Uq c).erase (f ⟨c, hp⟩) else Uq c
 have hV_lb : ∀ (f : ↑Cp -> Fin 13) (c : Fin 7), c ∈ Cq -> Cq.card - 1 <= (V f c).card := fun f c hc => by
   have he := hq_each c hc; dsimp only [V]; split_ifs with hp
   · by_cases hm : f ⟨c, hp⟩ ∈ Uq c; rw [ceom hm]; omega; rw [eenm hm]; omega
   · omega
 have hV1 : ∀ (f : ↑Cp -> Fin 13) (c : Fin 7), c ∈ Cq -> 1 <= (V f c).card := fun f c hc => by
   dsimp only [V]; split_ifs with hp
   · have h2 := hq12 c (minr ⟨hp, hc⟩)
     by_cases hm : f ⟨c, hp⟩ ∈ Uq c; rw [ceom hm]; omega; rw [eenm hm]; omega
   · have := hq_each c hc; have := cp_r ⟨c, hc⟩; omega
 have solve_with : ∀ (f : ↑Cp -> Fin 13), Function.Injective f -> (∀ c, f c ∈ Up c.1) ->
     Cq.card <= (Cq.biUnion (V f)).card ->
     ∃ (fp' : ↑Cp -> Fin 13) (fq : ↑Cq -> Fin 13),
       Function.Injective fp' /\ (∀ c, fp' c ∈ Up c.1) /\
       Function.Injective fq /\ (∀ c, fq c ∈ Uq c.1) /\
       ∀ (c : Fin 7) (hp : c ∈ Cp) (hq : c ∈ Cq), fp' ⟨c, hp⟩ ≠ fq ⟨c, hq⟩ := fun f hfinj hfmem hbig => by
   have hhall_q : ∀ S : Finset ↑Cq, S.card <= (S.biUnion fun c => V f c.1).card := fun S => by
     by_cases h0 : S.card = 0; omega
     by_cases h1 : S.card = 1
     · obtain ⟨c, rfl⟩ := ce1p h1; rw [csing, singleton_biUnion]; exact hV1 f c.1 c.2
     by_cases hall : S.card < Cq.card
     · obtain ⟨c1, hc1⟩ := cp_p (by omega : 0 < S.card)
       have hsub : V f c1.1 ⊆ S.biUnion fun c => V f c.1 := sbum (fun c : ↑Cq => V f c.1) hc1
       have := hV_lb f c1.1 c1.2; have := clc hsub; omega
     · have hSle : S.card <= Cq.card := (clc (suniv S)).trans (by rw [cuniv, Fintype.card_coe])
       have hSeq : S = univ := eoscl (suniv S) (by rw [cuniv, Fintype.card_coe]; omega)
       have hbi : S.biUnion (fun c => V f c.1) = Cq.biUnion (V f) := by
         rw [hSeq]; ext x; simp only [mem_biUnion, mem_univ, true_and, Subtype.exists, exists_prop]
       rw [hbi]; omega
   obtain ⟨fq, hfq_inj, hfq_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective (fun c : ↑Cq => V f c.1)).mp hhall_q
   refine ⟨f, fq, hfinj, hfmem, hfq_inj, fun c => ?_, fun c hp hq hEq => ?_⟩
   · have hm := hfq_mem c; dsimp only [V] at hm; split_ifs at hm with hp; exact mme hm; exact hm
   · have hm := hfq_mem ⟨c, hq⟩; dsimp only [V] at hm; rw [dif_pos hp] at hm; exact (memp hm).1 hEq.symm
 by_cases hbig : Cq.card <= (Cq.biUnion (V fp)).card
 · exact solve_with fp hfp_inj hfp_mem hbig
 · let Y := Cq.biUnion (V fp)
   have hCq2 : 2 <= Cq.card := by
     by_contra hlt; rcases (by omega : Cq.card = 0 \/ Cq.card = 1) with h0 | h1
     · omega
     · obtain ⟨c0, h0eq⟩ := ce1p h1
       have h1' := hV1 fp c0 (h0eq ▸ mss c0)
       rw [h0eq, csing, singleton_biUnion] at hbig; omega
   have hYcard : Y.card = Cq.card - 1 := by
     obtain ⟨c1, hc1⟩ := cp_p (by omega : 0 < Cq.card)
     have h1 := hV_lb fp c1 hc1; have h2 := clc (sbum (V fp) hc1)
     change (V fp c1).card <= Y.card at h2; change ¬ Cq.card <= Y.card at hbig; omega
   have hCq_sub_Cp : ∀ c ∈ Cq, ∃ hp : c ∈ Cp, fp ⟨c, hp⟩ ∈ Uq c /\ fp ⟨c, hp⟩ ∉ Y := fun c hc => by
     have hcontra : Uq c ⊆ Y -> False := fun hsub => by have := hq_each c hc; have := clc hsub; omega
     have hcCp : c ∈ Cp := by
       by_contra hnot
       exact hcontra (fun x hx => mbur ⟨c, hc, by dsimp only [V]; rw [dif_neg hnot]; exact hx⟩)
     refine ⟨hcCp, ?_, ?_⟩
     · by_contra hnot
       exact hcontra (fun x hx => mbur ⟨c, hc, by dsimp only [V]; rw [dif_pos hcCp, eenm hnot]; exact hx⟩)
     · intro hY; refine hcontra fun x hx => ?_
       by_cases heq : x = fp ⟨c, hcCp⟩; exact heq ▸ hY
       exact mbur ⟨c, hc, by dsimp only [V]; rw [dif_pos hcCp]; exact memr ⟨heq, hx⟩⟩
   obtain ⟨c1, hc1⟩ := cp_p (by omega : 0 < Cq.card)
   obtain ⟨c2, hc2⟩ := cp_p (by rw [ceom hc1]; omega : 0 < (Cq.erase c1).card)
   have hne12 := (memp hc2).1.symm; have hc2q := mme hc2
   have hc1p := (hCq_sub_Cp c1 hc1).1; have hc2p := (hCq_sub_Cp c2 hc2q).1
   have hU12 := hp2 c1 hc1p c2 hc2p hne12
   have himg : (univ.image fp).card <= Cp.card := card_image_le.trans (by rw [cuniv, Fintype.card_coe])
   have hex_x : ((Up c1 ∪ Up c2) \ univ.image fp).Nonempty := by
     rw [← card_pos]; have := csdi (Up c1 ∪ Up c2) (univ.image fp)
     have : ((Up c1 ∪ Up c2) ∩ univ.image fp).card <= (univ.image fp).card := clc inter_subset_right; omega
   obtain ⟨x_star, hx_sd⟩ := hex_x; obtain ⟨hx_u, hx_notimg⟩ := msdp hx_sd
   obtain ⟨c_star, hc_star_q, hc_star_p, hx_up⟩ : ∃ c_star ∈ Cq, ∃ hc_p : c_star ∈ Cp, x_star ∈ Up c_star := by
     rcases mump hx_u with h1 | h2; exact ⟨c1, hc1, hc1p, h1⟩; exact ⟨c2, hc2q, hc2p, h2⟩
   let fp' : ↑Cp -> Fin 13 := fun c => if c.1 = c_star then x_star else fp c
   have hfp'_inj : Function.Injective fp' := fun a b hEq => by
     dsimp only [fp'] at hEq; by_cases ha : a.1 = c_star <;> by_cases hb : b.1 = c_star
     · exact Subtype.ext (ha.trans hb.symm)
     · rw [if_pos ha, if_neg hb] at hEq; exact absurd (hEq ▸ mem_image_of_mem fp (mem_univ b)) hx_notimg
     · rw [if_neg ha, if_pos hb] at hEq; exact absurd (hEq.symm ▸ mem_image_of_mem fp (mem_univ a)) hx_notimg
     · rw [if_neg ha, if_neg hb] at hEq; exact hfp_inj hEq
   have hfp'_mem : ∀ c : ↑Cp, fp' c ∈ Up c.1 := fun c => by
     dsimp only [fp']; split_ifs with h; rw [h]; exact hx_up; exact hfp_mem c
   have hY_sub : Y ⊆ Cq.biUnion (V fp') := by
     obtain ⟨co, hco⟩ := cp_p (by rw [ceom hc_star_q]; omega : 0 < (Cq.erase c_star).card)
     have hne_o := (memp hco).1; have hcoq := mme hco
     have heq : V fp co = Y := eoscl (sbum (V fp) hcoq) (by have := hV_lb fp co hcoq; omega)
     intro y hy; rw [← heq] at hy
     refine mbur ⟨co, hcoq, ?_⟩
     dsimp only [V, fp'] at hy ⊢; split_ifs at hy ⊢ with hp
     · exact hy
     · exact hy
   have ⟨_, hfp_in_uq, hfp_not_Y⟩ := hCq_sub_Cp c_star hc_star_q
   have hfp_in_V' : fp ⟨c_star, hc_star_p⟩ ∈ Cq.biUnion (V fp') := by
     refine mbur ⟨c_star, hc_star_q, ?_⟩
     dsimp only [V]; rw [dif_pos hc_star_p]; refine memr ⟨?_, hfp_in_uq⟩
     dsimp only [fp']; rw [if_pos rfl]
     intro hEq; exact hx_notimg (hEq ▸ mem_image_of_mem fp (mem_univ (⟨c_star, hc_star_p⟩ : ↑Cp)))
   exact solve_with fp' hfp'_inj hfp'_mem (by
     have := clc (isub hfp_in_V' hY_sub); rw [cinm hfp_not_Y, hYcard] at this; omega)
private lemma match_two_with_forbid (e : P3Env) (R' : Finset (Fin 7)) (hRm2 : ∀ c ∈ R', e.m c = 2)
   {u p q : Fin 13} (hup : u ≠ p) (huq : u ≠ q) (hpq : p ≠ q)
   (hdp7 : 7 <= e.d2 p) (hdq7 : 7 <= e.d2 q)
   (Cp Cq : Finset (Fin 7)) (hCpR : Cp ⊆ R') (hCqR : Cq ⊆ R')
   (hp2 : ∀ c ∈ Cp, 2 <= e.avail p c) (hq2 : ∀ c ∈ Cq, 2 <= e.avail q c)
   (hslack : (Cp.card + 1 <= e.d2 p - 5 /\ Cq.card + 1 <= e.d2 q - 4) \/
             (Cp.card <= e.d2 p - 5 /\ Cq.card + 2 <= e.d2 q - 4))
   (hp_big : ({p, q} : (Finset (Fin 13))) ∈ e.L -> 2 <= Cp.card -> 8 <= e.d2 p)
   (hdeg7_p9 : ({p, q} : (Finset (Fin 13))) ∈ e.L -> e.d2 q = 7 -> 2 <= (Cp ∩ Cq).card -> 2 <= Cp.card -> 9 <= e.d2 p) :
   ∃ Nb : Fin 7 -> Finset (Finset (Fin 13)),
     (∀ c, Nb c ⊆ e.L.filter fun x => x.card = 2) /\
     (∀ c, ∀ e₁ ∈ Nb c, ∀ e₂ ∈ Nb c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
     (∀ c, ∀ x ∈ Nb c, Disjoint x (e.S c)) /\
     (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (Nb c₁) (Nb c₂)) /\
     (∀ c, c ∉ R' -> Nb c = ∅) /\
     (∀ c ∈ Cp, ∃ x ∈ Nb c, p ∈ x) /\
     (∀ c ∈ Cq, ∃ x ∈ Nb c, q ∈ x) /\
     (∀ c, ({u, p} : (Finset (Fin 13))) ∉ Nb c) /\
     (∀ c, c ∈ Cq -> c ∉ Cp -> ∀ x ∈ Nb c, p ∉ x /\ q ∈ x) := by
 let N2 : Fin 13 -> (Finset (Fin 13)) := fun v => (e.L.filter fun x => x.card = 2 /\ v ∈ x).biUnion fun x => x.erase v
 let U : Fin 13 -> Fin 7 -> (Finset (Fin 13)) := fun v c => N2 v \ e.S c
 have hU_card : ∀ v c, 1 <= e.avail v c -> (U v c).card = e.avail v c := fun v c hav =>
   card_N2_sdiff_eq_avail e.L e.hlin v (e.S c) (not_mem_S_of_avail_pos e.L (e.S c) v hav)
 have hU_pair : ∀ v c1 c2, c1 ∈ R' -> c2 ∈ R' -> c1 ≠ c2 -> e.d2 v - 4 <= (U v c1 ∪ U v c2).card := fun v c1 c2 h1 h2 hne => by
   have h := p3_union_pair e v c1 c2 hne; rw [hRm2 c1 h1, hRm2 c2 h2] at h; exact h
 have hpS : ∀ c ∈ Cp, p ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) p (show 1 <= e.avail p c by have := hp2 c hc; omega)
 have hqS : ∀ c ∈ Cq, q ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) q (show 1 <= e.avail q c by have := hq2 c hc; omega)
 let Up1 : Fin 7 -> (Finset (Fin 13)) := fun c => (U p c).erase u
 have hUp1_1 : ∀ c ∈ Cp, 1 <= (Up1 c).card := fun c hc => by
   have h2 := hp2 c hc; have huc := hU_card p c (by omega)
   dsimp only [Up1]; by_cases hm : u ∈ U p c; rw [ceom hm]; omega; rw [eenm hm]; omega
 have hUp1_pair : ∀ c1 ∈ R', ∀ c2 ∈ R', c1 ≠ c2 -> e.d2 p - 5 <= (Up1 c1 ∪ Up1 c2).card := fun c1 h1 c2 h2 hne => by
   have hsub : U p c1 ∪ U p c2 ⊆ insert u (Up1 c1 ∪ Up1 c2) := fun x hx => by
     by_cases hxu : x = u; exact hxu ▸ mis _ _
     exact mim (by rcases mump hx with h | h; exact mul_ _ (memr ⟨hxu, h⟩); exact mur_ _ (memr ⟨hxu, h⟩))
   have := hU_pair p c1 c2 h1 h2 hne; have := clc hsub; have := cil u (Up1 c1 ∪ Up1 c2); omega
 have hno_up_from_mk : ∀ (Cp' Cq' : Finset (Fin 7)) (c0_opt : Option (Fin 7))
     (fp : ↑Cp' -> Fin 13) (fq : ↑Cq' -> Fin 13),
     (∀ c, fp c ≠ u) ->
     (∀ (c : Fin 7) (x : (Finset (Fin 13))), ((c0_opt = some c /\ x = {p, q}) \/ (∃ h : c ∈ Cp', x = {p, fp ⟨c, h⟩}) \/ (∃ h : c ∈ Cq', x = {q, fq ⟨c, h⟩})) ->
       x ≠ {u, p}) := fun Cp' Cq' c0_opt fp fq hfp_nu c x hx hEq => by
   have hu_in : u ∈ x := hEq ▸ mis u {p}
   rcases hx with ⟨_, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
   · rcases mimp hu_in with h' | h'; exact hup h'; exact huq (msmp h')
   · rcases mimp hu_in with h' | h'; exact hup h'; exact hfp_nu ⟨c, h⟩ (msmp h').symm
   · have hp_in : p ∈ ({q, fq ⟨c, h⟩} : (Finset (Fin 13))) := hEq ▸ mim (mss p)
     rcases mimp hp_in with h' | h'; exact hpq h'
     rcases mimp hu_in with h'' | h''; exact huq h''
     exact hup ((msmp h'').trans (msmp h').symm)
 by_cases hLpq : ({p, q} : (Finset (Fin 13))) ∈ e.L
 ·
   let Up2 : Fin 7 -> (Finset (Fin 13)) := fun c => (Up1 c).erase q
   let Uq1 : Fin 7 -> (Finset (Fin 13)) := fun c => (U q c).erase p
   have hUq1_1 : ∀ c ∈ Cq, 1 <= (Uq1 c).card := fun c hc => by
     have h2 := hq2 c hc; have huc := hU_card q c (by omega)
     dsimp only [Uq1]; by_cases hm : p ∈ U q c; rw [ceom hm]; omega; rw [eenm hm]; omega
   have hUp2_pair : ∀ c1 ∈ R', ∀ c2 ∈ R', c1 ≠ c2 -> e.d2 p - 6 <= (Up2 c1 ∪ Up2 c2).card := fun c1 h1 c2 h2 hne => by
     have hsub : Up1 c1 ∪ Up1 c2 ⊆ insert q (Up2 c1 ∪ Up2 c2) := fun x hx => by
       by_cases hxq : x = q; exact hxq ▸ mis _ _
       exact mim (by rcases mump hx with h | h; exact mul_ _ (memr ⟨hxq, h⟩); exact mur_ _ (memr ⟨hxq, h⟩))
     have := hUp1_pair c1 h1 c2 h2 hne; have := clc hsub; have := cil q (Up2 c1 ∪ Up2 c2); omega
   have hUq1_pair : ∀ c1 ∈ R', ∀ c2 ∈ R', c1 ≠ c2 -> e.d2 q - 5 <= (Uq1 c1 ∪ Uq1 c2).card := fun c1 h1 c2 h2 hne => by
     have hsub : U q c1 ∪ U q c2 ⊆ insert p (Uq1 c1 ∪ Uq1 c2) := fun x hx => by
       by_cases hxp : x = p; exact hxp ▸ mis _ _
       exact mim (by rcases mump hx with h | h; exact mul_ _ (memr ⟨hxp, h⟩); exact mur_ _ (memr ⟨hxp, h⟩))
     have := hU_pair q c1 c2 h1 h2 hne; have := clc hsub; have := cil p (Uq1 c1 ∪ Uq1 c2); omega
   by_cases hcp_empty : Cp.card = 0
   ·
     have hCpe : Cp = ∅ := card_eq_zero.mp hcp_empty
     obtain ⟨fq, hfq_inj, hfq_mem⟩ := hall_single Cq Uq1 hUq1_1 fun c1 h1 c2 h2 hne => by
       have := hUq1_pair c1 (hCqR h1) c2 (hCqR h2) hne; rcases hslack with ⟨_, hq⟩ | ⟨_, hq⟩ <;> omega
     have hfp_emp : ↑Cp -> Fin 13 := fun c => False.elim (by rw [hCpe] at c; exact nme c.1 c.2)
     obtain ⟨Nb, h1, h2, h3, h4, h5, _, h7, h8, _, _, hmem⟩ :=
       mk_nb_two e R' hpq Cp Cq hCpR hCqR hpS hqS none (fun _ h => absurd h (by simp))
         hfp_emp (fun a => False.elim (by rw [hCpe] at a; exact nme a.1 a.2))
         (fun c => False.elim (by rw [hCpe] at c; exact nme c.1 c.2))
         (fun c => False.elim (by rw [hCpe] at c; exact nme c.1 c.2))
         fq hfq_inj (fun c => mme (hfq_mem c)) (fun c => (memp (hfq_mem c)).1)
         (fun c hp => False.elim (by rw [hCpe] at hp; exact nme c hp))
     refine ⟨Nb, h1, h2, h3, h4, h5, h7, h8, fun c hm => ?_, fun c hcq _ x hx => ?_⟩
     · exact hno_up_from_mk Cp Cq none hfp_emp fq
         (fun c => False.elim (by rw [hCpe] at c; exact nme c.1 c.2)) c {u, p} (hmem c {u, p} hm) rfl
     · rcases hmem c x hx with ⟨h, _⟩ | ⟨hp', _⟩ | ⟨hq', rfl⟩
       · exact absurd h (by simp)
       · exact False.elim (by rw [hCpe] at hp'; exact nme c hp')
       · exact ⟨fun hpin => by rcases mimp hpin with h | h; exact hpq h; exact (memp (hfq_mem ⟨c, hq'⟩)).1 (msmp h).symm, mis _ _⟩
   ·
     by_cases hinter : (Cp ∩ Cq).Nonempty
     ·
       have finish_peel : ∀ (c_pq : Fin 7) (hcpq_p : c_pq ∈ Cp) (hdj_pq : Disjoint ({p, q} : (Finset (Fin 13))) (e.S c_pq))
           (fp : ↑(Cp.erase c_pq) -> Fin 13) (fq : ↑(Cq.erase c_pq) -> Fin 13),
           Function.Injective fp -> (∀ c, fp c ∈ Up2 c.1) ->
           Function.Injective fq -> (∀ c, fq c ∈ Uq1 c.1) ->
           (∀ (c : Fin 7) (hp' : c ∈ Cp.erase c_pq) (hq' : c ∈ Cq.erase c_pq), fp ⟨c, hp'⟩ ≠ fq ⟨c, hq'⟩) ->
           ∃ Nb : Fin 7 -> Finset (Finset (Fin 13)),
             (∀ c, Nb c ⊆ e.L.filter fun x => x.card = 2) /\
             (∀ c, ∀ e₁ ∈ Nb c, ∀ e₂ ∈ Nb c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
             (∀ c, ∀ x ∈ Nb c, Disjoint x (e.S c)) /\
             (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (Nb c₁) (Nb c₂)) /\
             (∀ c, c ∉ R' -> Nb c = ∅) /\
             (∀ c ∈ Cp, ∃ x ∈ Nb c, p ∈ x) /\
             (∀ c ∈ Cq, ∃ x ∈ Nb c, q ∈ x) /\
             (∀ c, ({u, p} : (Finset (Fin 13))) ∉ Nb c) /\
             (∀ c, c ∈ Cq -> c ∉ Cp -> ∀ x ∈ Nb c, p ∉ x /\ q ∈ x) := fun c_pq hcpq_p hdj_pq fp fq hfp_inj hfp_mem hfq_inj hfq_mem hdj => by
         obtain ⟨Nb, h1, h2, h3, h4, h5, h6, h7, h8, _, _, hmem⟩ :=
           mk_nb_two e R' hpq (Cp.erase c_pq) (Cq.erase c_pq)
             ((esub _ _).trans hCpR) ((esub _ _).trans hCqR)
             (fun c hc => hpS c (mme hc)) (fun c hc => hqS c (mme hc))
             (some c_pq)
             (fun c h => by
               have hcEq : c = c_pq := Option.some.inj h.symm; subst hcEq
               exact ⟨hCpR hcpq_p, hLpq, hdj_pq, nmer _ _, nmer _ _⟩)
             fp hfp_inj (fun c => mme (mme (hfp_mem c)))
             (fun c => (memp (hfp_mem c)).1)
             fq hfq_inj (fun c => mme (hfq_mem c))
             (fun c => (memp (hfq_mem c)).1) hdj
         refine ⟨Nb, h1, h2, h3, h4, h5, fun c hc => ?_, fun c hc => ?_, fun c hm => ?_, fun c hcq hncp x hx => ?_⟩
         · by_cases hEq : c = c_pq
           · subst hEq; exact ⟨{p, q}, h6 c rfl, mis _ _⟩
           · exact h7 c (memr ⟨hEq, hc⟩)
         · by_cases hEq : c = c_pq
           · subst hEq; exact ⟨{p, q}, h6 c rfl, mim (mss _)⟩
           · exact h8 c (memr ⟨hEq, hc⟩)
         · exact hno_up_from_mk (Cp.erase c_pq) (Cq.erase c_pq) (some c_pq) fp fq
             (fun c => (memp (mme (hfp_mem c))).1) c {u, p} (hmem c {u, p} hm) rfl
         · rcases hmem c x hx with ⟨hcEq, _⟩ | ⟨hp', _⟩ | ⟨hq', rfl⟩
           · exact absurd (Option.some.inj hcEq.symm ▸ hcpq_p) hncp
           · exact absurd (mme hp') hncp
           · exact ⟨fun hpin => by rcases mimp hpin with h | h; exact hpq h; exact (memp (hfq_mem ⟨c, hq'⟩)).1 (msmp h).symm, mis _ _⟩
       by_cases hcp1 : Cp.card = 1
       ·
         obtain ⟨c_pq, hcpq_in⟩ := hinter
         have hcpq_p := (minp hcpq_in).1; have hcpq_q := (minp hcpq_in).2
         have hCpe : Cp.erase c_pq = ∅ := card_eq_zero.mp (by rw [ceom hcpq_p, hcp1])
         have hdj_pq : Disjoint ({p, q} : (Finset (Fin 13))) (e.S c_pq) := dlp fun x hx hxS => by
           rcases mimp hx with rfl | hx'; exact hpS c_pq hcpq_p hxS
           rw [msmp hx'] at hxS; exact hqS c_pq hcpq_q hxS
         obtain ⟨fq, hfq_inj, hfq_mem⟩ := hall_single (Cq.erase c_pq) Uq1
           (fun c hc => hUq1_1 c (mme hc))
           (fun c1 h1 c2 h2 hne => by
             have := hUq1_pair c1 (hCqR (mme h1)) c2 (hCqR (mme h2)) hne
             rw [ceom hcpq_q]; rcases hslack with ⟨_, hq⟩ | ⟨_, hq⟩ <;> omega)
         exact finish_peel c_pq hcpq_p hdj_pq
           (fun c => False.elim (by rw [hCpe] at c; exact nme c.1 c.2)) fq
           (fun a => False.elim (by rw [hCpe] at a; exact nme a.1 a.2))
           (fun c => False.elim (by rw [hCpe] at c; exact nme c.1 c.2))
           hfq_inj hfq_mem
           (fun c hp' => False.elim (by rw [hCpe] at hp'; exact nme c hp'))
       ·
         have hCp2 : 2 <= Cp.card := by omega
         have hdp8 : 8 <= e.d2 p := hp_big hLpq hCp2
         by_cases hbad : ∃ c_bad ∈ Cp, Up2 c_bad = ∅
         · obtain ⟨c_bad, hcb_p, hcb_emp⟩ := hbad
           have hq_in_Ucb : q ∈ U p c_bad := by
             have h1 := hUp1_1 c_bad hcb_p
             by_contra hnot
             have hq_nu : q ∉ Up1 c_bad := fun hm => hnot (mme hm)
             dsimp only [Up2] at hcb_emp; rw [eenm hq_nu] at hcb_emp; rw [hcb_emp] at h1; simp at h1
           have hdj_pq : Disjoint ({p, q} : (Finset (Fin 13))) (e.S c_bad) := dlp fun x hx hxS => by
             rcases mimp hx with rfl | hx'; exact hpS c_bad hcb_p hxS
             rw [msmp hx'] at hxS; exact (msdp hq_in_Ucb).2 hxS
           have hUp2_ge2 : ∀ c ∈ Cp.erase c_bad, 2 <= (Up2 c).card := fun c hc => by
             have h := hUp2_pair c_bad (hCpR hcb_p) c (hCpR (mme hc)) (memp hc).1.symm
             rw [hcb_emp, empty_union] at h; omega
           by_cases hcb_q : c_bad ∈ Cq
           ·
             have hmatch : ∃ (fq : ↑(Cq.erase c_bad) -> Fin 13) (fp : ↑(Cp.erase c_bad) -> Fin 13),
                 Function.Injective fq /\ (∀ c, fq c ∈ Uq1 c.1) /\
                 Function.Injective fp /\ (∀ c, fp c ∈ Up2 c.1) /\
                 ∀ (c : Fin 7) (hq' : c ∈ Cq.erase c_bad) (hp' : c ∈ Cp.erase c_bad), fq ⟨c, hq'⟩ ≠ fp ⟨c, hp'⟩ := by
               rcases hslack with ⟨hp_s, hq_s⟩ | ⟨hp_s, hq_s⟩
               · exact hall_two_vertex_match (Cq.erase c_bad) (Cp.erase c_bad) Uq1 Up2
                   (fun c hc => hUq1_1 c (mme hc))
                   (fun c1 h1 c2 h2 hne => by
                     have := hUq1_pair c1 (hCqR (mme h1)) c2 (hCqR (mme h2)) hne
                     rw [ceom hcb_q]; omega)
                   (fun c hc => by have := hUp2_ge2 c hc; omega)
                   (fun c hc => hUp2_ge2 c (minp hc).2)
                   (fun c1 h1 c2 h2 hne => by
                     have := hUp2_pair c1 (hCpR (mme h1)) c2 (hCpR (mme h2)) hne
                     rw [ceom hcb_p]; omega)
               ·
                 have hUp2_big : ∀ c ∈ Cp.erase c_bad, e.d2 p - 6 <= (Up2 c).card := fun c hc => by
                   have h := hUp2_pair c_bad (hCpR hcb_p) c (hCpR (mme hc)) (memp hc).1.symm
                   rw [hcb_emp, empty_union] at h; exact h
                 by_cases hq1_ex : ∃ c1 ∈ (Cp.erase c_bad) ∩ (Cq.erase c_bad), (Uq1 c1).card = 1
                 · obtain ⟨c1, hc1_in, hc1_card⟩ := hq1_ex
                   obtain ⟨z1, hz1_eq⟩ := ce1p hc1_card
                   have hc1_q := (minp hc1_in).2
                   have hq_ge8 : 8 <= e.d2 q := by
                     have : 2 <= Cq.card := by
                       have hsub : ({c_bad, c1} : Finset (Fin 7)) ⊆ Cq :=
                         isub hcb_q (ssir (mme hc1_q))
                       have := clc hsub; rw [cpair (memp hc1_q).1.symm] at this; exact this
                     omega
                   have hUq1_other : ∀ c ∈ Cq.erase c_bad, c ≠ c1 -> 2 <= (Uq1 c).card := fun c hc hne => by
                     have hu := hUq1_pair c1 (hCqR (mme hc1_q)) c (hCqR (mme hc)) hne.symm
                     have hle := cul (Uq1 c1) (Uq1 c); omega
                   let Up2' : Fin 7 -> (Finset (Fin 13)) := fun c => if c = c1 then (Up2 c).erase z1 else Up2 c
                   obtain ⟨fp, hfp_inj, hfp_mem⟩ := hall_single (Cp.erase c_bad) Up2'
                     (fun c hc => by
                       dsimp only [Up2']; split_ifs with h
                       · have h2 := hUp2_ge2 c hc; by_cases hm : z1 ∈ Up2 c; rw [ceom hm]; omega; rw [eenm hm]; omega
                       · have := hUp2_ge2 c hc; omega)
                     (fun ca ha cb hb hne => by
                       rw [ceom hcb_p]
                       by_cases hca : ca = c1
                       · have hcb : cb ≠ c1 := fun h => hne (hca.trans h.symm)
                         have hsub : Up2 cb ⊆ Up2' ca ∪ Up2' cb := fun x hx => mur_ _ (by dsimp only [Up2']; rw [if_neg hcb]; exact hx)
                         have := hUp2_big cb hb; have := clc hsub; omega
                       · have hsub : Up2 ca ⊆ Up2' ca ∪ Up2' cb := fun x hx => mul_ _ (by dsimp only [Up2']; rw [if_neg hca]; exact hx)
                         have := hUp2_big ca ha; have := clc hsub; omega)
                   let V : Fin 7 -> (Finset (Fin 13)) := fun c => if hp' : c ∈ Cp.erase c_bad then (Uq1 c).erase (fp ⟨c, hp'⟩) else Uq1 c
                   have hV1 : ∀ c ∈ Cq.erase c_bad, 1 <= (V c).card := fun c hc => by
                     dsimp only [V]; split_ifs with hp'
                     · by_cases hcc1 : c = c1
                       · subst hcc1
                         have hne_z1 : fp ⟨c, hp'⟩ ≠ z1 := by
                           have hm := hfp_mem ⟨c, hp'⟩; dsimp only [Up2'] at hm; rw [if_pos rfl] at hm; exact (memp hm).1
                         rw [hz1_eq, eenm (by simp [hne_z1]), csing]
                       · have h2 := hUq1_other c hc hcc1
                         by_cases hm : fp ⟨c, hp'⟩ ∈ Uq1 c; rw [ceom hm]; omega; rw [eenm hm]; omega
                     · exact hUq1_1 c (mme hc)
                   have hV2 : ∀ ca ∈ Cq.erase c_bad, ∀ cb ∈ Cq.erase c_bad, ca ≠ cb -> (Cq.erase c_bad).card <= (V ca ∪ V cb).card :=
                     fun ca ha cb hb hne => by
                       let drop : Fin 7 -> (Finset (Fin 13)) := fun c => if hp' : c ∈ Cp.erase c_bad then {fp ⟨c, hp'⟩} else ∅
                       have hu : Uq1 ca ∪ Uq1 cb ⊆ (V ca ∪ V cb) ∪ (drop ca ∪ drop cb) := fun x hx => by
                         have hstep : ∀ c, x ∈ Uq1 c -> x ∈ V c \/ x ∈ drop c := fun c hxc => by
                           dsimp only [V, drop]; split_ifs with hp'
                           · by_cases hEq : x = fp ⟨c, hp'⟩; exact Or.inr (hEq ▸ mss _); exact Or.inl (memr ⟨hEq, hxc⟩)
                           · exact Or.inl hxc
                         rcases mump hx with h | h
                         · rcases hstep ca h with h' | h'; exact mul_ _ (mul_ _ h'); exact mur_ _ (mul_ _ h')
                         · rcases hstep cb h with h' | h'; exact mul_ _ (mur_ _ h'); exact mur_ _ (mur_ _ h')
                       have hdc : ∀ c, (drop c).card <= 1 := fun c => by dsimp only [drop]; split_ifs <;> simp
                       have := clc hu; have := cul (V ca ∪ V cb) (drop ca ∪ drop cb)
                       have := cul (drop ca) (drop cb); have := hdc ca; have := hdc cb
                       have := hUq1_pair ca (hCqR (mme ha)) cb (hCqR (mme hb)) hne
                       rw [ceom hcb_q]; omega
                   obtain ⟨fq, hfq_inj, hfq_mem⟩ := hall_single (Cq.erase c_bad) V hV1 hV2
                   refine ⟨fq, fp, hfq_inj, fun c => ?_, hfp_inj, fun c => ?_, fun c hq' hp' hEq => ?_⟩
                   · have hm := hfq_mem c; dsimp only [V] at hm; split_ifs at hm with hp'; exact mme hm; exact hm
                   · have hm := hfp_mem c; dsimp only [Up2'] at hm; split_ifs at hm; exact mme hm; exact hm
                   · have hm := hfq_mem ⟨c, hq'⟩; dsimp only [V] at hm; rw [dif_pos hp'] at hm; exact (memp hm).1 hEq
                 · push Not at hq1_ex
                   obtain ⟨fp, fq, h1, h2, h3, h4, h5⟩ := hall_two_vertex_match_slack2 (Cp.erase c_bad) (Cq.erase c_bad) Up2 Uq1
                     (fun c hc => by have := hUp2_ge2 c hc; omega)
                     (fun c1 h1 c2 h2 hne => by
                       have := hUp2_pair c1 (hCpR (mme h1)) c2 (hCpR (mme h2)) hne
                       rw [ceom hcb_p]; omega)
                     (fun c hc => hUq1_1 c (mme hc))
                     (fun c hc => by have h1 := hUq1_1 c (mme (minp hc).2); have hne := hq1_ex c hc; omega)
                     (fun c1 h1 c2 h2 hne => by
                       have := hUq1_pair c1 (hCqR (mme h1)) c2 (hCqR (mme h2)) hne
                       rw [ceom hcb_q]; omega)
                   exact ⟨fq, fp, h3, h4, h1, h2, fun c hq' hp' => (h5 c hp' hq').symm⟩
             obtain ⟨fq, fp, hfq_inj, hfq_mem, hfp_inj, hfp_mem, hdj⟩ := hmatch
             exact finish_peel c_bad hcb_p hdj_pq fp fq hfp_inj hfp_mem hfq_inj hfq_mem (fun c hp' hq' => (hdj c hq' hp').symm)
           ·
             have hCq_er : Cq.erase c_bad = Cq := eenm hcb_q
             have hUp2_big : ∀ c ∈ Cp.erase c_bad, e.d2 p - 6 <= (Up2 c).card := fun c hc => by
               have h := hUp2_pair c_bad (hCpR hcb_p) c (hCpR (mme hc)) (memp hc).1.symm
               rw [hcb_emp, empty_union] at h; exact h
             have hmatch : ∃ (fq : ↑(Cq.erase c_bad) -> Fin 13) (fp : ↑(Cp.erase c_bad) -> Fin 13),
                 Function.Injective fq /\ (∀ c, fq c ∈ Uq1 c.1) /\
                 Function.Injective fp /\ (∀ c, fp c ∈ Up2 c.1) /\
                 ∀ (c : Fin 7) (hq' : c ∈ Cq.erase c_bad) (hp' : c ∈ Cp.erase c_bad), fq ⟨c, hq'⟩ ≠ fp ⟨c, hp'⟩ := by
               rcases hslack with ⟨hp_s, hq_s⟩ | ⟨hp_s, hq_s⟩
               ·
                 obtain ⟨fq, hfq_inj, hfq_mem⟩ := hall_single (Cq.erase c_bad) Uq1
                   (fun c hc => hUq1_1 c (mme hc))
                   (fun c1 h1 c2 h2 hne => by
                     have := hUq1_pair c1 (hCqR (mme h1)) c2 (hCqR (mme h2)) hne
                     rw [hCq_er]; omega)
                 let V : Fin 7 -> (Finset (Fin 13)) := fun c => if hq' : c ∈ Cq.erase c_bad then (Up2 c).erase (fq ⟨c, hq'⟩) else Up2 c
                 have hV_big : ∀ c ∈ Cp.erase c_bad, (Cp.erase c_bad).card <= (V c).card := fun c hc => by
                   have hbig := hUp2_big c hc; rw [ceom hcb_p]
                   dsimp only [V]; split_ifs with hq'
                   · by_cases hm : fq ⟨c, hq'⟩ ∈ Up2 c; rw [ceom hm]; omega; rw [eenm hm]; omega
                   · omega
                 obtain ⟨fp, hfp_inj, hfp_mem⟩ := hall_single (Cp.erase c_bad) V
                   (fun c hc => by have := hV_big c hc; have := cp_r ⟨c, hc⟩; omega)
                   (fun c1 h1 _ _ _ => (hV_big c1 h1).trans (clc subset_union_left))
                 refine ⟨fq, fp, hfq_inj, hfq_mem, hfp_inj, fun c => ?_, fun c hq' hp' hEq => ?_⟩
                 · have hm := hfp_mem c; dsimp only [V] at hm; split_ifs at hm with hq'; exact mme hm; exact hm
                 · have hm := hfp_mem ⟨c, hp'⟩; dsimp only [V] at hm; rw [dif_pos hq'] at hm; exact (memp hm).1 hEq.symm
               · exact hall_two_vertex_match_each (Cq.erase c_bad) (Cp.erase c_bad) Uq1 Up2
                   (fun c hc => hUq1_1 c (mme hc))
                   (fun c1 h1 c2 h2 hne => by
                     have := hUq1_pair c1 (hCqR (mme h1)) c2 (hCqR (mme h2)) hne
                     rw [hCq_er]; omega)
                   (fun c hc => by have := hUp2_big c hc; rw [ceom hcb_p]; omega)
                   (fun c hc => hUp2_ge2 c (minp hc).2)
             obtain ⟨fq, fp, hfq_inj, hfq_mem, hfp_inj, hfp_mem, hdj⟩ := hmatch
             exact finish_peel c_bad hcb_p hdj_pq fp fq hfp_inj hfp_mem hfq_inj hfq_mem (fun c hp' hq' => (hdj c hq' hp').symm)
         ·
           push Not at hbad
           have hUp2_1 : ∀ c ∈ Cp, 1 <= (Up2 c).card := fun c hc => cp_r (hbad c hc)
           by_cases hq8 : 8 <= e.d2 q
           ·
             obtain ⟨c_pq, hcpq_in, hcpq_min⟩ := exists_min_image (Cp ∩ Cq) (fun c => (Uq1 c).card) hinter
             have hcpq_p := (minp hcpq_in).1; have hcpq_q := (minp hcpq_in).2
             have hdj_pq : Disjoint ({p, q} : (Finset (Fin 13))) (e.S c_pq) := dlp fun x hx hxS => by
               rcases mimp hx with rfl | hx'; exact hpS c_pq hcpq_p hxS
               rw [msmp hx'] at hxS; exact hqS c_pq hcpq_q hxS
             have hUq1_ge2 : ∀ c ∈ (Cp.erase c_pq) ∩ (Cq.erase c_pq), 2 <= (Uq1 c).card := fun c hc => by
               have hc_in : c ∈ Cp ∩ Cq := minr ⟨mme (minp hc).1, mme (minp hc).2⟩
               have hmin := hcpq_min c hc_in
               have hne : c_pq ≠ c := (memp (minp hc).1).1.symm
               have hu := hUq1_pair c_pq (hCqR hcpq_q) c (hCqR (mme (minp hc).2)) hne
               have hle := cul (Uq1 c_pq) (Uq1 c); omega
             have hmatch : ∃ (fp : ↑(Cp.erase c_pq) -> Fin 13) (fq : ↑(Cq.erase c_pq) -> Fin 13),
                 Function.Injective fp /\ (∀ c, fp c ∈ Up2 c.1) /\
                 Function.Injective fq /\ (∀ c, fq c ∈ Uq1 c.1) /\
                 ∀ (c : Fin 7) (hp' : c ∈ Cp.erase c_pq) (hq' : c ∈ Cq.erase c_pq), fp ⟨c, hp'⟩ ≠ fq ⟨c, hq'⟩ := by
               rcases hslack with ⟨hp_s, hq_s⟩ | ⟨hp_s, hq_s⟩
               · exact hall_two_vertex_match (Cp.erase c_pq) (Cq.erase c_pq) Up2 Uq1
                   (fun c hc => hUp2_1 c (mme hc))
                   (fun c1 h1 c2 h2 hne => by
                     have := hUp2_pair c1 (hCpR (mme h1)) c2 (hCpR (mme h2)) hne
                     rw [ceom hcpq_p]; omega)
                   (fun c hc => hUq1_1 c (mme hc)) hUq1_ge2
                   (fun c1 h1 c2 h2 hne => by
                     have := hUq1_pair c1 (hCqR (mme h1)) c2 (hCqR (mme h2)) hne
                     rw [ceom hcpq_q]; omega)
               · exact hall_two_vertex_match_slack2 (Cp.erase c_pq) (Cq.erase c_pq) Up2 Uq1
                   (fun c hc => hUp2_1 c (mme hc))
                   (fun c1 h1 c2 h2 hne => by
                     have := hUp2_pair c1 (hCpR (mme h1)) c2 (hCpR (mme h2)) hne
                     rw [ceom hcpq_p]; omega)
                   (fun c hc => hUq1_1 c (mme hc)) hUq1_ge2
                   (fun c1 h1 c2 h2 hne => by
                     have := hUq1_pair c1 (hCqR (mme h1)) c2 (hCqR (mme h2)) hne
                     rw [ceom hcpq_q]; omega)
             obtain ⟨fp, fq, hfp_inj, hfp_mem, hfq_inj, hfq_mem, hdj⟩ := hmatch
             exact finish_peel c_pq hcpq_p hdj_pq fp fq hfp_inj hfp_mem hfq_inj hfq_mem hdj
           ·
             have hq_pos : 1 <= Cq.card := cp_r (hinter.mono inter_subset_right)
             have hdq7 : e.d2 q = 7 := by rcases hslack with ⟨_, hq_s⟩ | ⟨_, hq_s⟩ <;> omega
             by_cases hinter1 : (Cp ∩ Cq).card = 1
             · obtain ⟨c_pq, hcpq_in⟩ := hinter
               have hcpq_p := (minp hcpq_in).1; have hcpq_q := (minp hcpq_in).2
               have hdj_pq : Disjoint ({p, q} : (Finset (Fin 13))) (e.S c_pq) := dlp fun x hx hxS => by
                 rcases mimp hx with rfl | hx'; exact hpS c_pq hcpq_p hxS
                 rw [msmp hx'] at hxS; exact hqS c_pq hcpq_q hxS
               have hdj_er : ∀ c, c ∈ Cp.erase c_pq -> c ∉ Cq.erase c_pq := fun c hcp hcq => by
                 have h1 : c ∈ Cp ∩ Cq := minr ⟨mme hcp, mme hcq⟩
                 obtain ⟨a, ha⟩ := ce1p hinter1
                 rw [ha, mem_singleton] at h1 hcpq_in; exact (memp hcp).1 (h1.trans hcpq_in.symm)
               obtain ⟨fp, hfp_inj, hfp_mem⟩ := hall_single (Cp.erase c_pq) Up2
                 (fun c hc => hUp2_1 c (mme hc))
                 (fun c1 h1 c2 h2 hne => by
                   have := hUp2_pair c1 (hCpR (mme h1)) c2 (hCpR (mme h2)) hne
                   rw [ceom hcpq_p]; rcases hslack with ⟨hp_s, _⟩ | ⟨hp_s, _⟩ <;> omega)
               obtain ⟨fq, hfq_inj, hfq_mem⟩ := hall_single (Cq.erase c_pq) Uq1
                 (fun c hc => hUq1_1 c (mme hc))
                 (fun c1 h1 c2 h2 hne => by
                   have := hUq1_pair c1 (hCqR (mme h1)) c2 (hCqR (mme h2)) hne
                   rw [ceom hcpq_q]; rcases hslack with ⟨_, hq_s⟩ | ⟨_, hq_s⟩ <;> omega)
               exact finish_peel c_pq hcpq_p hdj_pq fp fq hfp_inj hfp_mem hfq_inj hfq_mem
                 (fun c hp' hq' => absurd hq' (hdj_er c hp'))
             ·
               have hinter2 : 2 <= (Cp ∩ Cq).card := by have := cp_r hinter; omega
               have hCq2 : 2 <= Cq.card := hinter2.trans (clc inter_subset_right)
               have hdp9 : 9 <= e.d2 p := hdeg7_p9 hLpq hdq7 hinter2 hCp2
               have hp_s : Cp.card + 1 <= e.d2 p - 5 := by rcases hslack with ⟨hp_s, _⟩ | ⟨_, hq_s⟩; exact hp_s; omega
               obtain ⟨c_pq, hcpq_in, hcpq_min⟩ := exists_min_image (Cp ∩ Cq) (fun c => (Up2 c).card) hinter
               have hcpq_p := (minp hcpq_in).1; have hcpq_q := (minp hcpq_in).2
               have hdj_pq : Disjoint ({p, q} : (Finset (Fin 13))) (e.S c_pq) := dlp fun x hx hxS => by
                 rcases mimp hx with rfl | hx'; exact hpS c_pq hcpq_p hxS
                 rw [msmp hx'] at hxS; exact hqS c_pq hcpq_q hxS
               have hUp2_ge2 : ∀ c ∈ (Cq.erase c_pq) ∩ (Cp.erase c_pq), 2 <= (Up2 c).card := fun c hc => by
                 have hc_in : c ∈ Cp ∩ Cq := minr ⟨mme (minp hc).2, mme (minp hc).1⟩
                 have hmin := hcpq_min c hc_in
                 have hne : c_pq ≠ c := (memp (minp hc).2).1.symm
                 have hu := hUp2_pair c_pq (hCpR hcpq_p) c (hCpR (mme (minp hc).2)) hne
                 have hle := cul (Up2 c_pq) (Up2 c); omega
               obtain ⟨fq, fp, hfq_inj, hfq_mem, hfp_inj, hfp_mem, hdj⟩ :=
                 hall_two_vertex_match (Cq.erase c_pq) (Cp.erase c_pq) Uq1 Up2
                   (fun c hc => hUq1_1 c (mme hc))
                   (fun c1 h1 c2 h2 hne => by
                     have := hUq1_pair c1 (hCqR (mme h1)) c2 (hCqR (mme h2)) hne
                     rw [ceom hcpq_q]; rcases hslack with ⟨_, hq_s⟩ | ⟨_, hq_s⟩ <;> omega)
                   (fun c hc => hUp2_1 c (mme hc)) hUp2_ge2
                   (fun c1 h1 c2 h2 hne => by
                     have := hUp2_pair c1 (hCpR (mme h1)) c2 (hCpR (mme h2)) hne
                     rw [ceom hcpq_p]; omega)
               exact finish_peel c_pq hcpq_p hdj_pq fp fq hfp_inj hfp_mem hfq_inj hfq_mem (fun c hp' hq' => (hdj c hq' hp').symm)
     ·
       have hdj_cc : ∀ c, c ∈ Cp -> c ∉ Cq := fun c hcp hcq => hinter ⟨c, minr ⟨hcp, hcq⟩⟩
       obtain ⟨fp, hfp_inj, hfp_mem⟩ := hall_single Cp Up1 hUp1_1 fun c1 h1 c2 h2 hne => by
         have := hUp1_pair c1 (hCpR h1) c2 (hCpR h2) hne; rcases hslack with ⟨hp_s, _⟩ | ⟨hp_s, _⟩ <;> omega
       obtain ⟨fq, hfq_inj, hfq_mem⟩ := hall_single Cq Uq1 hUq1_1 fun c1 h1 c2 h2 hne => by
         have := hUq1_pair c1 (hCqR h1) c2 (hCqR h2) hne; rcases hslack with ⟨_, hq_s⟩ | ⟨_, hq_s⟩ <;> omega
       have hf2_emp : ↑(∅ : Finset (Fin 7)) -> Fin 13 := fun c => False.elim (nme c.1 c.2)
       obtain ⟨Nb, h1, h2, h3, h4, h5, h6, h7, _, _, hmem⟩ :=
         mk_nb_three e R' hpq hup.symm huq.symm Cp Cq ∅ hCpR hCqR (empty_subset _)
           (fun c h0 h1 => absurd h1 (hdj_cc c h0)) hpS hqS (fun c h => False.elim (nme c h))
           fp hfp_inj (fun c => mme (hfp_mem c))
           fq hfq_inj (fun c => mme (hfq_mem c))
           hf2_emp (fun a => False.elim (nme a.1 a.2)) (fun c => False.elim (nme c.1 c.2))
           (fun c h0 h1 => absurd h1 (hdj_cc c h0))
           (fun c _ h2 => False.elim (nme c h2))
           (fun c _ h2 => False.elim (nme c h2))
           (fun _ c1 h => (memp (hfq_mem c1)).1 h.2)
           (fun _ c2 => False.elim (nme c2.1 c2.2))
           (fun _ c2 => False.elim (nme c2.1 c2.2))
       refine ⟨Nb, h1, h2, h3, h4, h5, h6, h7, fun c hm => ?_, fun c _ hncp x hx => ?_⟩
       · rcases hmem c {u, p} hm with ⟨h, hEq⟩ | ⟨h, hEq⟩ | ⟨h, _⟩
         · exact hno_up_from_mk Cp Cq none fp fq (fun c => (memp (hfp_mem c)).1) c {u, p} (Or.inr (Or.inl ⟨h, hEq⟩)) rfl
         · exact hno_up_from_mk Cp Cq none fp fq (fun c => (memp (hfp_mem c)).1) c {u, p} (Or.inr (Or.inr ⟨h, hEq⟩)) rfl
         · exact nme c h
       · rcases hmem c x hx with ⟨h, _⟩ | ⟨h, rfl⟩ | ⟨h, _⟩
         · exact absurd h hncp
         · exact ⟨fun hpin => by rcases mimp hpin with h' | h'; exact hpq h'; exact (memp (hfq_mem ⟨c, h⟩)).1 (msmp h').symm, mis _ _⟩
         · exact False.elim (nme c h)
 ·
   have hmatch : ∃ (fp : ↑Cp -> Fin 13) (fq : ↑Cq -> Fin 13),
       Function.Injective fp /\ (∀ c, fp c ∈ Up1 c.1) /\
       Function.Injective fq /\ (∀ c, fq c ∈ U q c.1) /\
       ∀ (c : Fin 7) (hp : c ∈ Cp) (hq : c ∈ Cq), fp ⟨c, hp⟩ ≠ fq ⟨c, hq⟩ := by
     rcases hslack with ⟨hp_s, hq_s⟩ | ⟨hp_s, hq_s⟩
     · exact hall_two_vertex_match Cp Cq Up1 (U q) hUp1_1
         (fun c1 h1 c2 h2 hne => (hUp1_pair c1 (hCpR h1) c2 (hCpR h2) hne).trans' (by omega))
         (fun c hc => by have := hq2 c hc; rw [hU_card q c (by omega)]; omega)
         (fun c hc => by have := hq2 c (minp hc).2; rw [hU_card q c (by omega)]; exact this)
         (fun c1 h1 c2 h2 hne => (hU_pair q c1 c2 (hCqR h1) (hCqR h2) hne).trans' (by omega))
     · exact hall_two_vertex_match_slack2 Cp Cq Up1 (U q) hUp1_1
         (fun c1 h1 c2 h2 hne => (hUp1_pair c1 (hCpR h1) c2 (hCpR h2) hne).trans' (by omega))
         (fun c hc => by have := hq2 c hc; rw [hU_card q c (by omega)]; omega)
         (fun c hc => by have := hq2 c (minp hc).2; rw [hU_card q c (by omega)]; exact this)
         (fun c1 h1 c2 h2 hne => (hU_pair q c1 c2 (hCqR h1) (hCqR h2) hne).trans' (by omega))
   obtain ⟨fp, fq, hfp_inj, hfp_mem, hfq_inj, hfq_mem, hdj⟩ := hmatch
   have hfp_neq : ∀ c : ↑Cp, fp c ≠ q := fun c hEq =>
     hLpq (hEq ▸ (edge_of_N2 e.L e.hlin (msdp (mme (hfp_mem c))).1).1)
   have hfq_nep : ∀ c : ↑Cq, fq c ≠ p := fun c hEq =>
     hLpq (by rw [pair_comm]; exact hEq ▸ (edge_of_N2 e.L e.hlin (msdp (hfq_mem c)).1).1)
   obtain ⟨Nb, h1, h2, h3, h4, h5, _, h7, h8, _, _, hmem⟩ :=
     mk_nb_two e R' hpq Cp Cq hCpR hCqR hpS hqS none (fun _ h => absurd h (by simp))
       fp hfp_inj (fun c => mme (hfp_mem c)) hfp_neq
       fq hfq_inj hfq_mem hfq_nep hdj
   refine ⟨Nb, h1, h2, h3, h4, h5, h7, h8, fun c hm => ?_, fun c _ hncp x hx => ?_⟩
   · exact hno_up_from_mk Cp Cq none fp fq (fun c => (memp (hfp_mem c)).1) c {u, p} (hmem c {u, p} hm) rfl
   · rcases hmem c x hx with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, rfl⟩
     · exact absurd h (by simp)
     · exact absurd h hncp
     · exact ⟨fun hpin => by rcases mimp hpin with h' | h'; exact hpq h'; exact hfq_nep ⟨c, h⟩ (msmp h').symm, mis _ _⟩
private lemma add_edge_to_color (e : P3Env) (R : Finset (Fin 7))
   (Nb : Fin 7 -> Finset (Finset (Fin 13)))
   (h1 : ∀ c, Nb c ⊆ e.L.filter fun x => x.card = 2)
   (h2 : ∀ c, ∀ e₁ ∈ Nb c, ∀ e₂ ∈ Nb c, e₁ ≠ e₂ -> Disjoint e₁ e₂)
   (h3 : ∀ c, ∀ x ∈ Nb c, Disjoint x (e.S c))
   (h4 : ∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (Nb c₁) (Nb c₂))
   (h5 : ∀ c, c ∉ R -> Nb c = ∅)
   {c0 : Fin 7} (hc0R : c0 ∈ R)
   {a b : Fin 13} (hab : a ≠ b) (hLab : ({a, b} : (Finset (Fin 13))) ∈ e.L)
   (hdjS : Disjoint ({a, b} : (Finset (Fin 13))) (e.S c0))
   (hdj_c0 : ∀ x ∈ Nb c0, Disjoint ({a, b} : (Finset (Fin 13))) x)
   (hnot_used : ∀ c, ({a, b} : (Finset (Fin 13))) ∉ Nb c) :
   ∃ Nb' : Fin 7 -> Finset (Finset (Fin 13)),
     (∀ c, Nb' c ⊆ e.L.filter fun x => x.card = 2) /\
     (∀ c, ∀ e₁ ∈ Nb' c, ∀ e₂ ∈ Nb' c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
     (∀ c, ∀ x ∈ Nb' c, Disjoint x (e.S c)) /\
     (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (Nb' c₁) (Nb' c₂)) /\
     (∀ c, c ∉ R -> Nb' c = ∅) /\
     (∀ c, Nb c ⊆ Nb' c) /\
     ({a, b} : (Finset (Fin 13))) ∈ Nb' c0 /\
     (∀ c, Nb' c = if c = c0 then insert ({a, b} : (Finset (Fin 13))) (Nb c) else Nb c) := by
 let Nb' : Fin 7 -> Finset (Finset (Fin 13)) := fun c => if c = c0 then insert ({a, b} : (Finset (Fin 13))) (Nb c) else Nb c
 refine ⟨Nb', ?_, ?_, ?_, ?_, ?_, fun c => by dsimp only [Nb']; split_ifs; exact subset_insert _ _; exact Subset.rfl, by dsimp only [Nb']; rw [if_pos rfl]; exact mis _ _, fun _ => rfl⟩
 · intro c x hx; dsimp only [Nb'] at hx; split_ifs at hx with h
   · rcases mimp hx with rfl | hx'; exact mfr ⟨hLab, cpair hab⟩; exact h1 c hx'
   · exact h1 c hx
 · intro c e1 he1 e2 he2 hne; dsimp only [Nb'] at he1 he2; split_ifs at he1 he2 with h
   · subst h; rcases mimp he1 with rfl | h1' <;> rcases mimp he2 with rfl | h2'
     · exact absurd rfl hne
     · exact hdj_c0 e2 h2'
     · exact (hdj_c0 e1 h1').symm
     · exact h2 c e1 h1' e2 h2' hne
   · exact h2 c e1 he1 e2 he2 hne
 · intro c x hx; dsimp only [Nb'] at hx; split_ifs at hx with h
   · subst h; rcases mimp hx with rfl | hx'; exact hdjS; exact h3 c x hx'
   · exact h3 c x hx
 · intro c1 c2 hne; refine dlp fun x hx1 hx2 => ?_
   dsimp only [Nb'] at hx1 hx2; split_ifs at hx1 with h1' <;> split_ifs at hx2 with h2'
   · exact hne (h1'.trans h2'.symm)
   · rcases mimp hx1 with rfl | hx1'; exact hnot_used c2 hx2; exact dl_p (h4 c1 c2 hne) hx1' hx2
   · rcases mimp hx2 with rfl | hx2'; exact hnot_used c1 hx1; exact dl_p (h4 c1 c2 hne) hx1 hx2'
   · exact dl_p (h4 c1 c2 hne) hx1 hx2
 · intro c hcR; dsimp only [Nb']; rw [if_neg (fun h : c = c0 => hcR (h ▸ hc0R))]; exact h5 c hcR
set_option maxHeartbeats 1200000 in
private lemma branchB_match_three_deg1 (e : P3Env)
   (hLg1 : (univ.filter fun c : Fin 7 => e.w c <= 4).card = 1)
   (T : (Finset (Fin 13))) (hTP : T ⊆ e.P) (hsT : e.s ∈ T)
   (hT_spec :
     (T = {e.s} /\ (∀ v ∈ e.P, v ≠ e.s -> 8 <= e.d2 v) /\ (e.P.card = 3 -> ∀ v ∈ e.P, e.d2 v = 9)) \/
     (∃ y2 ∈ e.P, e.s ≠ y2 /\ T = {e.s, y2} /\
       (e.d2 e.s = 7 \/ e.d2 y2 = 7 \/ (univ.filter fun u : Fin 13 => u ∉ e.P /\ e.d4 u = 0).card <= 1) /\
       (∀ u ∈ e.P, u ∉ T -> e.d2 u = 9 -> (∀ v ∈ e.P, e.d2 v ≠ 7) -> ∀ v ∈ e.P, 9 <= e.d2 v)))
   (A : Fin 7 -> (Finset (Fin 13))) (hAsub : ∀ c, A c ⊆ e.P) (hAav : ∀ c, ∀ v ∈ A c, 1 <= e.avail v c)
   (hAdeg : ∀ v ∈ e.P, (univ.filter fun c : Fin 7 => v ∈ A c).card = (if v ∈ T then e.d2 v - 6 else e.d2 v - 5))
   (hAcap : ∀ c, (A c).card <= cap1 e c)
   (hAphi : ∀ v ∈ e.P, ∀ j1 j2 : Fin 7, j1 ≠ j2 ->
     v ∈ A j1 -> 1 <= e.avail v j2 -> v ∉ A j2 -> (A j2).card + 1 <= cap1 e j2 ->
     (A j1).card + 100 * e.avail v j2 <= ((A j2).card + 1) + 100 * e.avail v j1)
   {cL : Fin 7} (hcLw : e.w cL <= 4)
   (hrest : ∀ c : Fin 7, c ≠ cL -> e.m c = 2 /\ 6 <= e.w c /\ e.w c <= 8 /\ cap1 e c = 2)
   {u p q : Fin 13} (hup : u ≠ p) (huq : u ≠ q) (hpq : p ≠ q)
   (hPR : (univ.erase cL).biUnion A = {u, p, q})
   (hdu1 : ((univ.erase cL).filter fun c => u ∈ A c).card = 1) :
   ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
     (∀ c, N_base c ⊆ e.L.filter fun x => x.card = 2) /\
     (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
     (∀ c, ∀ x ∈ N_base c, Disjoint x (e.S c)) /\
     (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
     (∀ c, c ∉ (univ.erase cL) -> N_base c = ∅) /\
     (∀ c ∈ (univ.erase cL), ∀ v ∈ A c, ∃ x ∈ N_base c, v ∈ x) := by
 let R := (univ : Finset (Fin 7)).erase cL
 have hRm2 : ∀ c ∈ R, e.m c = 2 := fun c hc => (hrest c (memp hc).1).1
 have hAcap2 : ∀ c ∈ R, (A c).card <= 2 := fun c hc => by have := hAcap c; rw [(hrest c (memp hc).1).2.2.2] at this; exact this
 have hPeq : e.P = {u, p, q} := by
   have hsub : ({u, p, q} : (Finset (Fin 13))) ⊆ e.P := fun v hv => by
     obtain ⟨c, _, hvc⟩ := mbup (hPR.symm ▸ hv); exact hAsub c hvc
   have hcard : ({u, p, q} : (Finset (Fin 13))).card = 3 := by
     rw [cinm (by simp only [mem_insert, mem_singleton, hup, huq, or_self, not_false_eq_true]), cpair hpq]
   have hP3 : e.P.card <= 3 := e.hP3
   exact (eoscl hsub (by omega)).symm
 have huP : u ∈ e.P := hPeq ▸ mis _ _
 have hpP : p ∈ e.P := hPeq ▸ mim (mis _ _)
 have hqP : q ∈ e.P := hPeq ▸ mim (mim (mss _))
 have hdu7 : 7 <= e.d2 u := (mfp huP).2
 have hdp7 : 7 <= e.d2 p := (mfp hpP).2
 have hdq7 : 7 <= e.d2 q := (mfp hqP).2
 let Cu := R.filter fun c => u ∈ A c
 let Cp := R.filter fun c => p ∈ A c
 let Cq := R.filter fun c => q ∈ A c
 obtain ⟨c0, hCu_eq⟩ := ce1p hdu1
 change Cu = {c0} at hCu_eq
 have hc0_in : c0 ∈ Cu := hCu_eq ▸ mss c0
 have hc0R : c0 ∈ R := (mfp hc0_in).1
 have hc0ne : c0 ≠ cL := (memp hc0R).1
 have huA0 : u ∈ A c0 := (mfp hc0_in).2
 have huS0 : u ∉ e.S c0 := not_mem_S_of_avail_pos e.L (e.S c0) u (hAav c0 u huA0)
 have hdR_eq : ∀ v ∈ e.P, (R.filter fun c => v ∈ A c).card + (if v ∈ A cL then 1 else 0) =
     (if v ∈ T then e.d2 v - 6 else e.d2 v - 5) := fun v hvP => by
   rw [← hAdeg v hvP]
   have h1 : R.filter (fun c => v ∈ A c) = (univ.filter fun c => v ∈ A c).erase cL := by
     ext k; simp only [R, mem_filter, mem_erase, mem_univ, true_and]
     exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, trivial⟩, h2⟩⟩
   rw [h1]; by_cases hm : v ∈ A cL
   · have hmem : cL ∈ univ.filter fun c => v ∈ A c := mfr ⟨mem_univ cL, hm⟩
     rw [if_pos hm, ceom hmem]; have : 1 <= (univ.filter fun c => v ∈ A c).card := cp_r ⟨cL, hmem⟩; omega
   · have hnot : cL ∉ univ.filter fun c : Fin 7 => v ∈ A c := fun h => hm (mfp h).2
     rw [if_neg hm, eenm hnot]; omega
 have hT_card2 : T.card = 2 := by
   rcases hT_spec with ⟨_, _, hall9⟩ | ⟨y2, _, hsy2, hTeq, _, _⟩
   · have hP3 : e.P.card = 3 := by
       rw [hPeq, cinm (by simp only [mem_insert, mem_singleton, hup, huq, or_self, not_false_eq_true]), cpair hpq]
     have hu9 := hall9 hP3 u huP; have hd := hdR_eq u huP; change Cu.card + _ = _ at hd; rw [hdu1] at hd
     split_ifs at hd <;> omega
   · rw [hTeq, cpair hsy2]
 have hp_or_q_T : p ∈ T \/ q ∈ T := by
   by_contra hnot; push Not at hnot
   have hsub : T ⊆ {u} := fun v hv => by
     have hvP : v ∈ ({u, p, q} : (Finset (Fin 13))) := hPeq ▸ hTP hv
     rcases mimp hvP with rfl | hv'
     · exact mss _
     · rcases mimp hv' with rfl | hv''
       · exact absurd hv hnot.1
       · rw [msmp hv''] at hv; exact absurd hv hnot.2
   have := clc hsub; rw [csing] at this; omega
 have hno_av1_pq : ∀ (x y : Fin 13), ({u, x, y} : (Finset (Fin 13))) = {u, p, q} -> u ≠ x -> u ≠ y -> x ≠ y ->
     ∀ c ∈ R, x ∈ A c -> 2 <= e.avail x c := fun x y hEq hux huy hxy c hcR hxA => by
   have h1 := hAav c x hxA
   by_contra hlt
   have hav1 : e.avail x c = 1 := by omega
   have hPR' : (univ.erase cL).biUnion A = {x, u, y} := by
     rw [hPR, ← hEq]; ext z; simp only [mem_insert, mem_singleton]
     exact ⟨fun h => by rcases h with rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl),
            fun h => by rcases h with rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl)⟩
   have hsh := branchB_av1_shared_ge2 e hLg1 T A hAsub hAav hAdeg hAcap hAphi hcLw hrest
     hux.symm hxy huy hPR' (memp hcR).1 hxA hav1
   have ⟨_, hdeg_x, _, _⟩ := branchB_av1_char e hLg1 T A hAsub hAav hAdeg hAcap hAphi hcLw hrest (memp hcR).1 hxA hav1
   have hsub : ((univ.erase cL).filter fun k => u ∈ A k /\ y ∈ A k) ⊆ Cu := fun k hk => mfr ⟨(mfp hk).1, (mfp hk).2.1⟩
   have hle := clc hsub; rw [hdu1] at hle; split_ifs at hsh <;> omega
 have hp2 : ∀ c ∈ Cp, 2 <= e.avail p c := fun c hc => hno_av1_pq p q rfl hup huq hpq c (mfp hc).1 (mfp hc).2
 have hq2 : ∀ c ∈ Cq, 2 <= e.avail q c := fun c hc =>
   hno_av1_pq q p (by rw [pair_comm]) huq hup hpq.symm c (mfp hc).1 (mfp hc).2
 let N2 : Fin 13 -> (Finset (Fin 13)) := fun v => (e.L.filter fun x => x.card = 2 /\ v ∈ x).biUnion fun x => x.erase v
 let U : Fin 13 -> Fin 7 -> (Finset (Fin 13)) := fun v c => N2 v \ e.S c
 have hU_card : ∀ v c, 1 <= e.avail v c -> (U v c).card = e.avail v c := fun v c hav =>
   card_N2_sdiff_eq_avail e.L e.hlin v (e.S c) (not_mem_S_of_avail_pos e.L (e.S c) v hav)
 have hU_pair : ∀ v c1 c2, c1 ∈ R -> c2 ∈ R -> c1 ≠ c2 -> e.d2 v - 4 <= (U v c1 ∪ U v c2).card := fun v c1 c2 h1 h2 hne => by
   have h := p3_union_pair e v c1 c2 hne; rw [hRm2 c1 h1, hRm2 c2 h2] at h; exact h
 have solve_dir : ∀ (x y : Fin 13) (hux : u ≠ x) (huy : u ≠ y) (hxy : x ≠ y),
     ({u, x, y} : (Finset (Fin 13))) = {u, p, q} ->
     (x ∈ T \/ y ∈ T) ->
     (∀ c ∈ R.filter fun c => x ∈ A c, 2 <= e.avail x c) ->
     (∀ c ∈ R.filter fun c => y ∈ A c, 2 <= e.avail y c) ->
     y ∉ A c0 ->
     ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
       (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
       (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
       (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
       (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
       (∀ c, c ∉ R -> N_base c = ∅) /\
       (∀ c ∈ R, ∀ v ∈ A c, ∃ z ∈ N_base c, v ∈ z) := fun x y hux huy hxy hEq hxyT hx2 hy2 hyn0 => by
   have hxP : x ∈ e.P := by rw [hPeq, ← hEq]; exact mim (mis _ _)
   have hyP : y ∈ e.P := by rw [hPeq, ← hEq]; exact mim (mim (mss _))
   have hdx7 : 7 <= e.d2 x := (mfp hxP).2; have hdy7 : 7 <= e.d2 y := (mfp hyP).2
   let Cx := R.filter fun c => x ∈ A c
   let Cy := R.filter fun c => y ∈ A c
   have hCx_deg : Cx.card + 1 <= e.d2 x - 4 := by have := hdR_eq x hxP; change Cx.card + _ = _ at this; split_ifs at this <;> omega
   have hCy_deg : Cy.card + 1 <= e.d2 y - 4 := by have := hdR_eq y hyP; change Cy.card + _ = _ at this; split_ifs at this <;> omega
   have hCx_T : x ∈ T -> Cx.card + 2 <= e.d2 x - 4 := fun h => by have := hdR_eq x hxP; change Cx.card + _ = _ at this; rw [if_pos h] at this; split_ifs at this <;> omega
   have hCy_T : y ∈ T -> Cy.card + 2 <= e.d2 y - 4 := fun h => by have := hdR_eq y hyP; change Cy.card + _ = _ at this; rw [if_pos h] at this; split_ifs at this <;> omega
   have hxS : ∀ c ∈ Cx, x ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) x (show 1 <= e.avail x c by have := hx2 c hc; omega)
   have hyS : ∀ c ∈ Cy, y ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) y (show 1 <= e.avail y c by have := hy2 c hc; omega)
   have hcov_all : ∀ (Nb : Fin 7 -> Finset (Finset (Fin 13))),
       (∃ z ∈ Nb c0, u ∈ z) -> (∀ c ∈ Cx, ∃ z ∈ Nb c, x ∈ z) -> (∀ c ∈ Cy, ∃ z ∈ Nb c, y ∈ z) ->
       ∀ c ∈ R, ∀ v ∈ A c, ∃ z ∈ Nb c, v ∈ z := fun Nb hcu hcx hcy c hcR v hvA => by
     have hvP : v ∈ ({u, x, y} : (Finset (Fin 13))) := hEq ▸ (hPR ▸ mbur ⟨c, hcR, hvA⟩)
     rcases mimp hvP with rfl | hv'
     · have hcu' : c ∈ Cu := mfr ⟨hcR, hvA⟩; rw [hCu_eq, mem_singleton] at hcu'; subst hcu'; exact hcu
     · rcases mimp hv' with rfl | hv''
       · exact hcx c (mfr ⟨hcR, hvA⟩)
       · rw [msmp hv''] at hvA ⊢; exact hcy c (mfr ⟨hcR, hvA⟩)
   by_cases hsubA : x ∈ A c0 /\ ({u, x} : (Finset (Fin 13))) ∈ e.L
   ·
     have hc0x : c0 ∈ Cx := mfr ⟨hc0R, hsubA.1⟩
     have hCy_sub : Cy ⊆ R.erase c0 := fun c hc => memr ⟨fun h => hyn0 (h ▸ (mfp hc).2), (mfp hc).1⟩
     have hdj_ux : Disjoint ({u, x} : (Finset (Fin 13))) (e.S c0) := dlp fun z hz hzS => by
       rcases mimp hz with rfl | hz'; exact huS0 hzS
       rw [msmp hz'] at hzS; exact hxS c0 hc0x hzS
     obtain ⟨Nb, h1, h2, h3, h4, h5, h6, h7, hno_ux, _⟩ :=
       match_two_with_forbid e (R.erase c0) (fun c hc => hRm2 c (mme hc))
         hux huy hxy hdx7 hdy7 (Cx.erase c0) Cy
         (erase_subset_erase c0 (fsub _ _)) hCy_sub
         (fun c hc => hx2 c (mme hc)) hy2
         (Or.inl ⟨by rw [ceom hc0x]; omega, hCy_deg⟩)
         (fun _ h2' => by rw [ceom hc0x] at h2'; omega)
         (fun _ hdy7' hinter2 h2' => by
           have hCy2 : 2 <= Cy.card := hinter2.trans (clc inter_subset_right)
           have hynT : y ∉ T := fun hyT => by have := hCy_T hyT; omega
           have hxT : x ∈ T := hxyT.resolve_right hynT
           have := hCx_T hxT; rw [ceom hc0x] at h2'; omega)
     obtain ⟨Nb', h1', h2', h3', h4', h5', hsub, hmem0, _⟩ :=
       add_peel_edge e R Nb h1 h2 h3 h4 (fun c hcR => h5 c (fun h => hcR (mme h)))
         hc0R (h5 c0 (nmer _ _)) hux hsubA.2 hdj_ux hno_ux
     refine ⟨Nb', h1', h2', h3', h4', h5', hcov_all Nb' ⟨{u, x}, hmem0, mis _ _⟩ (fun c hc => ?_) (fun c hc => ?_)⟩
     · by_cases hEq0 : c = c0
       · subst hEq0; exact ⟨{u, x}, hmem0, mim (mss _)⟩
       · obtain ⟨z, hz, hxz⟩ := h6 c (memr ⟨hEq0, hc⟩); exact ⟨z, hsub c hz, hxz⟩
     · obtain ⟨z, hz, hyz⟩ := h7 c hc; exact ⟨z, hsub c hz, hyz⟩
   ·
     by_cases hx0 : x ∈ A c0
     ·
       have hno_ux : ({u, x} : (Finset (Fin 13))) ∉ e.L := fun h => hsubA ⟨hx0, h⟩
       have hc0x : c0 ∈ Cx := mfr ⟨hc0R, hx0⟩
       have hc0_ny : c0 ∉ Cy := fun h => hyn0 (mfp h).2
       have hx_notUu0 : x ∉ U u c0 := fun hm =>
         hno_ux (edge_of_N2 e.L e.hlin (msdp hm).1).1
       have hUu0_pos : 1 <= (U u c0).card := by rw [hU_card u c0 (hAav c0 u huA0)]; exact hAav c0 u huA0
       by_cases hUu_only_y : (U u c0).erase y = ∅
       ·
         have hy_in_Uu0 : y ∈ U u c0 := by
           by_contra hnot; rw [eenm hnot] at hUu_only_y; rw [hUu_only_y] at hUu0_pos; simp at hUu0_pos
         have hUu0_eq : U u c0 = {y} := by
           ext z; simp only [mem_singleton]; constructor
           · intro hz; by_contra hne; have : z ∈ (U u c0).erase y := memr ⟨hne, hz⟩; rw [hUu_only_y] at this; exact nme z this
           · rintro rfl; exact hy_in_Uu0
         have hav_u0 : e.avail u c0 = 1 := by rw [← hU_card u c0 (hAav c0 u huA0), hUu0_eq, csing]
         have hsh3 : 3 <= (Cx ∩ Cy).card := by
           have hPR' : (univ.erase cL).biUnion A = {u, x, y} := hPR.trans hEq.symm
           have hsh := branchB_av1_shared_ge2 e hLg1 T A hAsub hAav hAdeg hAcap hAphi hcLw hrest
             hux huy hxy hPR' hc0ne huA0 hav_u0
           have heq_f : (univ.erase cL).filter (fun k => x ∈ A k /\ y ∈ A k) = Cx ∩ Cy := by
             ext k; simp only [R, Cx, Cy, mem_filter, mem_inter, mem_erase, mem_univ]
             exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨⟨h1, h2⟩, h3⟩, ⟨⟨h1, h2⟩, h4⟩⟩, fun ⟨⟨⟨h1, h2⟩, h3⟩, ⟨_, h4⟩⟩ => ⟨⟨h1, h2⟩, h3, h4⟩⟩
           rw [heq_f] at hsh; change _ - Cu.card <= _ at hsh; rw [hdu1] at hsh; split_ifs at hsh <;> omega
         have hCy3 : 3 <= Cy.card := hsh3.trans (clc inter_subset_right)
         have hCx3 : 3 <= Cx.card := hsh3.trans (clc inter_subset_left)
         have hdy8 : 8 <= e.d2 y := by omega
         have hdx8 : 8 <= e.d2 x := by omega
         have hLuy : ({u, y} : (Finset (Fin 13))) ∈ e.L := (edge_of_N2 e.L e.hlin (msdp hy_in_Uu0).1).1
         have hdj_uy : Disjoint ({u, y} : (Finset (Fin 13))) (e.S c0) := dlp fun z hz hzS => by
           rcases mimp hz with rfl | hz'; exact huS0 hzS
           rw [msmp hz'] at hzS; exact (msdp hy_in_Uu0).2 hzS
         obtain ⟨Nb, h1, h2, h3, h4, h5, h6, h7, hno_uy, hpriv0⟩ :=
           match_two_with_forbid e R hRm2 huy hux hxy.symm hdy7 hdx7 Cy Cx
             (fsub _ _) (fsub _ _) hy2 hx2
             (by rcases hxyT with hxT | hyT
                 · exact Or.inr ⟨by omega, hCx_T hxT⟩
                 · exact Or.inl ⟨by have := hCy_T hyT; omega, hCx_deg⟩)
             (fun _ _ => hdy8)
             (fun _ hdx7' _ _ => by omega)
         obtain ⟨Nb', h1', h2', h3', h4', h5', hsub, hmem0, _⟩ :=
           add_edge_to_color e R Nb h1 h2 h3 h4 h5 hc0R huy hLuy hdj_uy (fun z hz => by
             have ⟨hny, hxin⟩ := hpriv0 c0 hc0x hc0_ny z hz
             have hL2 := mfp (h1 c0 hz)
             refine dlp fun w hw1 hw2 => ?_
             rcases mimp hw1 with hwu | hw1'
             · rw [hwu] at hw2
               have hzeq : z = {u, x} := by
                 have hsub' : ({u, x} : (Finset (Fin 13))) ⊆ z := isub hw2 (ssir hxin)
                 exact (eoscl hsub' (by rw [cpair hux, hL2.2])).symm
               exact hno_ux (hzeq ▸ hL2.1)
             · rw [msmp hw1'] at hw2; exact hny hw2) hno_uy
         refine ⟨Nb', h1', h2', h3', h4', h5', hcov_all Nb' ⟨{u, y}, hmem0, mis _ _⟩ (fun c hc => ?_) (fun c hc => ?_)⟩
         · obtain ⟨z, hz, hxz⟩ := h7 c hc; exact ⟨z, hsub c hz, hxz⟩
         · obtain ⟨z, hz, hyz⟩ := h6 c hc; exact ⟨z, hsub c hz, hyz⟩
       ·
         have hne_er : ((U u c0).erase y).Nonempty := nonempty_iff_ne_empty.mpr hUu_only_y
         have finish_b2b : ∀ (y0 : Fin 13) (hy0_er : y0 ∈ (U u c0).erase y) (Nb : Fin 7 -> Finset (Finset (Fin 13))),
             (∀ c, Nb c ⊆ e.L.filter fun z => z.card = 2) ->
             (∀ c, ∀ e₁ ∈ Nb c, ∀ e₂ ∈ Nb c, e₁ ≠ e₂ -> Disjoint e₁ e₂) ->
             (∀ c, ∀ z ∈ Nb c, Disjoint z (e.S c)) ->
             (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (Nb c₁) (Nb c₂)) ->
             (∀ c, c ∉ R -> Nb c = ∅) ->
             (∀ c ∈ Cx, ∃ z ∈ Nb c, x ∈ z) -> (∀ c ∈ Cy, ∃ z ∈ Nb c, y ∈ z) ->
             (∀ c, ∀ z ∈ Nb c, x ∈ z \/ y ∈ z) ->
             (∀ z ∈ Nb c0, y0 ∉ z /\ x ∈ z) ->
             ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
               (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
               (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
               (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
               (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
               (∀ c, c ∉ R -> N_base c = ∅) /\
               (∀ c ∈ R, ∀ v ∈ A c, ∃ z ∈ N_base c, v ∈ z) := fun y0 hy0_er Nb h1 h2 h3 h4 h5 h6 h7 h8 h9 => by
           have hy0_ny : y0 ≠ y := (memp hy0_er).1
           have hy0_U : y0 ∈ U u c0 := mme hy0_er
           have hy0_nx : y0 ≠ x := fun h => hx_notUu0 (h ▸ hy0_U)
           obtain ⟨hLuy0, _, hy0_nu⟩ := edge_of_N2 e.L e.hlin (msdp hy0_U).1
           have hdj_uy0 : Disjoint ({u, y0} : (Finset (Fin 13))) (e.S c0) := dlp fun z hz hzS => by
             rcases mimp hz with rfl | hz'; exact huS0 hzS
             rw [msmp hz'] at hzS; exact (msdp hy0_U).2 hzS
           have hdj0 : ∀ z ∈ Nb c0, Disjoint ({u, y0} : (Finset (Fin 13))) z := fun z hz => by
             have ⟨hny0, hxin⟩ := h9 z hz
             have hL2 := mfp (h1 c0 hz)
             refine dlp fun w hw1 hw2 => ?_
             rcases mimp hw1 with hwu | hw1'
             · rw [hwu] at hw2
               have hzeq : z = {u, x} := (eoscl (isub hw2 (ssir hxin)) (by rw [cpair hux, hL2.2])).symm
               exact hno_ux (hzeq ▸ hL2.1)
             · rw [msmp hw1'] at hw2; exact hny0 hw2
           have hnot_used : ∀ c, ({u, y0} : (Finset (Fin 13))) ∉ Nb c := fun c hm => by
             rcases h8 c {u, y0} hm with hxin | hyin
             · rcases mimp hxin with h | h; exact hux h.symm; exact hy0_nx (msmp h).symm
             · rcases mimp hyin with h | h; exact huy h.symm; exact hy0_ny (msmp h).symm
           obtain ⟨Nb', h1', h2', h3', h4', h5', hsub, hmem0, _⟩ :=
             add_edge_to_color e R Nb h1 h2 h3 h4 h5 hc0R hy0_nu.symm hLuy0 hdj_uy0 hdj0 hnot_used
           exact ⟨Nb', h1', h2', h3', h4', h5', hcov_all Nb' ⟨{u, y0}, hmem0, mis _ _⟩
             (fun c hc => by obtain ⟨z, hz, hxz⟩ := h6 c hc; exact ⟨z, hsub c hz, hxz⟩)
             (fun c hc => by obtain ⟨z, hz, hyz⟩ := h7 c hc; exact ⟨z, hsub c hz, hyz⟩)⟩
         by_cases hLxy : ({x, y} : (Finset (Fin 13))) ∈ e.L
         · let Ux1 : Fin 7 -> (Finset (Fin 13)) := fun c => (U x c).erase y
           let Uy1 : Fin 7 -> (Finset (Fin 13)) := fun c => (U y c).erase x
           have hUx1_1 : ∀ c ∈ Cx, 1 <= (Ux1 c).card := fun c hc => by
             have h2 := hx2 c hc; have huc := hU_card x c (by omega)
             dsimp only [Ux1]; by_cases hm : y ∈ U x c; rw [ceom hm]; omega; rw [eenm hm]; omega
           have hUy1_1 : ∀ c ∈ Cy, 1 <= (Uy1 c).card := fun c hc => by
             have h2 := hy2 c hc; have huc := hU_card y c (by omega)
             dsimp only [Uy1]; by_cases hm : x ∈ U y c; rw [ceom hm]; omega; rw [eenm hm]; omega
           have hUx1_pair : ∀ c1 ∈ R, ∀ c2 ∈ R, c1 ≠ c2 -> e.d2 x - 5 <= (Ux1 c1 ∪ Ux1 c2).card := fun c1 h1 c2 h2 hne => by
             have hsub : U x c1 ∪ U x c2 ⊆ insert y (Ux1 c1 ∪ Ux1 c2) := fun z hz => by
               by_cases hzy : z = y; exact hzy ▸ mis _ _
               exact mim (by rcases mump hz with h | h; exact mul_ _ (memr ⟨hzy, h⟩); exact mur_ _ (memr ⟨hzy, h⟩))
             have := hU_pair x c1 c2 h1 h2 hne; have := clc hsub; have := cil y (Ux1 c1 ∪ Ux1 c2); omega
           have hUy1_pair : ∀ c1 ∈ R, ∀ c2 ∈ R, c1 ≠ c2 -> e.d2 y - 5 <= (Uy1 c1 ∪ Uy1 c2).card := fun c1 h1 c2 h2 hne => by
             have hsub : U y c1 ∪ U y c2 ⊆ insert x (Uy1 c1 ∪ Uy1 c2) := fun z hz => by
               by_cases hzx : z = x; exact hzx ▸ mis _ _
               exact mim (by rcases mump hz with h | h; exact mul_ _ (memr ⟨hzx, h⟩); exact mur_ _ (memr ⟨hzx, h⟩))
             have := hU_pair y c1 c2 h1 h2 hne; have := clc hsub; have := cil x (Uy1 c1 ∪ Uy1 c2); omega
           by_cases hinter : (Cx ∩ Cy).Nonempty
           ·
             have finish_peel_b2b : ∀ (y0 : Fin 13) (hy0_er : y0 ∈ (U u c0).erase y)
                 (c_xy : Fin 7) (hcxy_in : c_xy ∈ Cx ∩ Cy)
                 (fx : ↑(Cx.erase c_xy) -> Fin 13) (fy : ↑(Cy.erase c_xy) -> Fin 13),
                 Function.Injective fx -> (∀ c, fx c ∈ Ux1 c.1) ->
                 Function.Injective fy -> (∀ c, fy c ∈ Uy1 c.1) ->
                 (∀ (c : Fin 7) (hx' : c ∈ Cx.erase c_xy) (hy' : c ∈ Cy.erase c_xy), fx ⟨c, hx'⟩ ≠ fy ⟨c, hy'⟩) ->
                 (∀ (hx0' : c0 ∈ Cx.erase c_xy), fx ⟨c0, hx0'⟩ ≠ y0) ->
                 ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
                   (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
                   (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
                   (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
                   (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
                   (∀ c, c ∉ R -> N_base c = ∅) /\
                   (∀ c ∈ R, ∀ v ∈ A c, ∃ z ∈ N_base c, v ∈ z) := fun y0 hy0_er c_xy hcxy_in fx fy hfx_inj hfx_mem hfy_inj hfy_mem hdj hfx0_ny0 => by
               have hcxy_x := (minp hcxy_in).1; have hcxy_y := (minp hcxy_in).2
               have hc0_ne_xy : c0 ≠ c_xy := fun h => hc0_ny (h ▸ hcxy_y)
               have hdj_xy : Disjoint ({x, y} : (Finset (Fin 13))) (e.S c_xy) := dlp fun z hz hzS => by
                 rcases mimp hz with rfl | hz'; exact hxS c_xy hcxy_x hzS
                 rw [msmp hz'] at hzS; exact hyS c_xy hcxy_y hzS
               obtain ⟨Nb, h1, h2, h3, h4, h5, h6, h7, h8, h9, _, hmem⟩ :=
                 mk_nb_two e R hxy (Cx.erase c_xy) (Cy.erase c_xy)
                   ((esub _ _).trans (fsub _ _)) ((esub _ _).trans (fsub _ _))
                   (fun c hc => hxS c (mme hc)) (fun c hc => hyS c (mme hc))
                   (some c_xy)
                   (fun c h => by
                     have hEq' : c = c_xy := Option.some.inj h.symm; subst hEq'
                     exact ⟨(mfp hcxy_x).1, hLxy, hdj_xy, nmer _ _, nmer _ _⟩)
                   fx hfx_inj (fun c => mme (hfx_mem c)) (fun c => (memp (hfx_mem c)).1)
                   fy hfy_inj (fun c => mme (hfy_mem c)) (fun c => (memp (hfy_mem c)).1) hdj
               refine finish_b2b y0 hy0_er Nb h1 h2 h3 h4 h5 (fun c hc => ?_) (fun c hc => ?_) h9 (fun z hz => ?_)
               · by_cases hEq' : c = c_xy
                 · subst hEq'; exact ⟨{x, y}, h6 c rfl, mis _ _⟩
                 · exact h7 c (memr ⟨hEq', hc⟩)
               · by_cases hEq' : c = c_xy
                 · subst hEq'; exact ⟨{x, y}, h6 c rfl, mim (mss _)⟩
                 · exact h8 c (memr ⟨hEq', hc⟩)
               · rcases hmem c0 z hz with ⟨hcEq, _⟩ | ⟨hx0', rfl⟩ | ⟨hy0', _⟩
                 · exact absurd (Option.some.inj hcEq.symm) hc0_ne_xy
                 · refine ⟨fun hyin => ?_, mis _ _⟩
                   rcases mimp hyin with h | h
                   · exact hx_notUu0 (h ▸ mme hy0_er)
                   · exact hfx0_ny0 hx0' (msmp h).symm
                 · exact absurd (mme hy0') hc0_ny
             by_cases hex_out : ∃ y1 ∈ (U u c0).erase y, y1 ∉ Ux1 c0
             · obtain ⟨y1, hy1_er, hy1_not⟩ := hex_out
               by_cases hdx8 : 8 <= e.d2 x
               · obtain ⟨c_xy, hcxy_in, hcxy_min⟩ := exists_min_image (Cx ∩ Cy) (fun c => (Ux1 c).card) hinter
                 have hcxy_x := (minp hcxy_in).1; have hcxy_y := (minp hcxy_in).2
                 have hUx1_ge2 : ∀ c ∈ (Cy.erase c_xy) ∩ (Cx.erase c_xy), 2 <= (Ux1 c).card := fun c hc => by
                   have hmin := hcxy_min c (minr ⟨mme (minp hc).2, mme (minp hc).1⟩)
                   have hu := hUx1_pair c_xy (mfp hcxy_x).1 c (mfp (mme (minp hc).2)).1 (memp (minp hc).2).1.symm
                   have := cul (Ux1 c_xy) (Ux1 c); omega
                 obtain ⟨fy, fx, hfy_inj, hfy_mem, hfx_inj, hfx_mem, hdj⟩ :=
                   hall_two_vertex_match (Cy.erase c_xy) (Cx.erase c_xy) Uy1 Ux1
                     (fun c hc => hUy1_1 c (mme hc))
                     (fun c1 h1 c2 h2 hne => by have := hUy1_pair c1 (mfp (mme h1)).1 c2 (mfp (mme h2)).1 hne; rw [ceom hcxy_y]; omega)
                     (fun c hc => hUx1_1 c (mme hc)) hUx1_ge2
                     (fun c1 h1 c2 h2 hne => by have := hUx1_pair c1 (mfp (mme h1)).1 c2 (mfp (mme h2)).1 hne; rw [ceom hcxy_x]; omega)
                 exact finish_peel_b2b y1 hy1_er c_xy hcxy_in fx fy hfx_inj hfx_mem hfy_inj hfy_mem
                   (fun c hx' hy' => (hdj c hy' hx').symm) (fun hx0' hEq => hy1_not (hEq ▸ hfx_mem ⟨c0, hx0'⟩))
               ·
                 obtain ⟨c_xy, hcxy_in⟩ := hinter
                 have hcxy_x := (minp hcxy_in).1; have hcxy_y := (minp hcxy_in).2
                 have hne_c0 : c0 ≠ c_xy := fun h => hc0_ny (h ▸ hcxy_y)
                 have hCx_er_eq : Cx.erase c_xy = {c0} := by
                   have hsub : ({c0} : Finset (Fin 7)) ⊆ Cx.erase c_xy := ssir (memr ⟨hne_c0, hc0x⟩)
                   exact (eoscl hsub (by rw [csing, ceom hcxy_x]; omega)).symm
                 obtain ⟨fx, hfx_inj, hfx_mem⟩ := hall_single (Cx.erase c_xy) Ux1
                   (fun c hc => hUx1_1 c (mme hc))
                   (fun c1 h1 c2 h2 hne => by rw [hCx_er_eq] at h1 h2; exact absurd ((msmp h1).trans (msmp h2).symm) hne)
                 obtain ⟨fy, hfy_inj, hfy_mem⟩ := hall_single (Cy.erase c_xy) Uy1
                   (fun c hc => hUy1_1 c (mme hc))
                   (fun c1 h1 c2 h2 hne => by have := hUy1_pair c1 (mfp (mme h1)).1 c2 (mfp (mme h2)).1 hne; rw [ceom hcxy_y]; omega)
                 exact finish_peel_b2b y1 hy1_er c_xy hcxy_in fx fy hfx_inj hfx_mem hfy_inj hfy_mem
                   (fun c hx' hy' => by rw [hCx_er_eq, mem_singleton] at hx'; exact absurd (hx' ▸ mme hy') hc0_ny)
                   (fun hx0' hEq => hy1_not (hEq ▸ hfx_mem ⟨c0, hx0'⟩))
             ·
               push Not at hex_out
               obtain ⟨y0, hy0_er⟩ := hne_er
               by_cases hUx1_0_ge2 : 2 <= (Ux1 c0).card
               ·
                 by_cases hdx8 : 8 <= e.d2 x
                 · by_cases hyT : y ∈ T
                   ·
                     obtain ⟨c_xy, hcxy_in, hcxy_min⟩ := exists_min_image (Cx ∩ Cy) (fun c => (Uy1 c).card) hinter
                     have hcxy_x := (minp hcxy_in).1; have hcxy_y := (minp hcxy_in).2
                     have hc0_in_er : c0 ∈ Cx.erase c_xy := memr ⟨fun h => hc0_ny (h ▸ hcxy_y), hc0x⟩
                     let Ux1' : Fin 7 -> (Finset (Fin 13)) := fun c => if c = c0 then (Ux1 c).erase y0 else Ux1 c
                     have hUx1'_1 : ∀ c ∈ Cx.erase c_xy, 1 <= (Ux1' c).card := fun c hc => by
                       dsimp only [Ux1']; split_ifs with h
                       · subst h; by_cases hm : y0 ∈ Ux1 c; rw [ceom hm]; omega; rw [eenm hm]; omega
                       · exact hUx1_1 c (mme hc)
                     have hUx1'_pair : ∀ c1 ∈ Cx.erase c_xy, ∀ c2 ∈ Cx.erase c_xy, c1 ≠ c2 -> (Cx.erase c_xy).card <= (Ux1' c1 ∪ Ux1' c2).card :=
                       fun c1 h1 c2 h2 hne => by
                         have hsub : Ux1 c1 ∪ Ux1 c2 ⊆ insert y0 (Ux1' c1 ∪ Ux1' c2) := fun z hz => by
                           by_cases hzy : z = y0; exact hzy ▸ mis _ _
                           refine mim ?_
                           rcases mump hz with h | h
                           · exact mul_ _ (by dsimp only [Ux1']; split_ifs; exact memr ⟨hzy, h⟩; exact h)
                           · exact mur_ _ (by dsimp only [Ux1']; split_ifs; exact memr ⟨hzy, h⟩; exact h)
                         have := hUx1_pair c1 (mfp (mme h1)).1 c2 (mfp (mme h2)).1 hne
                         have := clc hsub; have := cil y0 (Ux1' c1 ∪ Ux1' c2); rw [ceom hcxy_x]; omega
                     have hUy1_ge2 : ∀ c ∈ (Cx.erase c_xy) ∩ (Cy.erase c_xy), 2 <= (Uy1 c).card := fun c hc => by
                       have hCy2 : 2 <= Cy.card := by
                         have hsub : ({c_xy, c} : Finset (Fin 7)) ⊆ Cy := isub hcxy_y (ssir (mme (minp hc).2))
                         have := clc hsub; rw [cpair (memp (minp hc).2).1.symm] at this; exact this
                       have hdy8 : 8 <= e.d2 y := by have := hCy_T hyT; omega
                       have hmin := hcxy_min c (minr ⟨mme (minp hc).1, mme (minp hc).2⟩)
                       have hu := hUy1_pair c_xy (mfp hcxy_y).1 c (mfp (mme (minp hc).2)).1 (memp (minp hc).2).1.symm
                       have := cul (Uy1 c_xy) (Uy1 c); omega
                     obtain ⟨fx, fy, hfx_inj, hfx_mem, hfy_inj, hfy_mem, hdj⟩ :=
                       hall_two_vertex_match_slack2 (Cx.erase c_xy) (Cy.erase c_xy) Ux1' Uy1
                         hUx1'_1 hUx1'_pair (fun c hc => hUy1_1 c (mme hc)) hUy1_ge2
                         (fun c1 h1 c2 h2 hne => by
                           have := hUy1_pair c1 (mfp (mme h1)).1 c2 (mfp (mme h2)).1 hne
                           have := hCy_T hyT; rw [ceom hcxy_y]; omega)
                     exact finish_peel_b2b y0 hy0_er c_xy hcxy_in fx fy hfx_inj
                       (fun c => by have hm := hfx_mem c; dsimp only [Ux1'] at hm; split_ifs at hm; exact mme hm; exact hm)
                       hfy_inj hfy_mem hdj
                       (fun hx0' => by have hm := hfx_mem ⟨c0, hx0'⟩; dsimp only [Ux1'] at hm; rw [if_pos rfl] at hm; exact (memp hm).1)
                   ·
                     have hxT : x ∈ T := hxyT.resolve_right hyT
                     obtain ⟨c_xy, hcxy_in, hcxy_min⟩ := exists_min_image (Cx ∩ Cy) (fun c => (Ux1 c).card) hinter
                     have hcxy_x := (minp hcxy_in).1; have hcxy_y := (minp hcxy_in).2
                     let Ux1' : Fin 7 -> (Finset (Fin 13)) := fun c => if c = c0 then (Ux1 c).erase y0 else Ux1 c
                     have hUx1'_1 : ∀ c ∈ Cx.erase c_xy, 1 <= (Ux1' c).card := fun c hc => by
                       dsimp only [Ux1']; split_ifs with h
                       · subst h; by_cases hm : y0 ∈ Ux1 c; rw [ceom hm]; omega; rw [eenm hm]; omega
                       · exact hUx1_1 c (mme hc)
                     have hUx1'_ge2 : ∀ c ∈ (Cy.erase c_xy) ∩ (Cx.erase c_xy), 2 <= (Ux1' c).card := fun c hc => by
                       have hcne0 : c ≠ c0 := fun h => hc0_ny (h ▸ mme (minp hc).1)
                       dsimp only [Ux1']; rw [if_neg hcne0]
                       have hmin := hcxy_min c (minr ⟨mme (minp hc).2, mme (minp hc).1⟩)
                       have hu := hUx1_pair c_xy (mfp hcxy_x).1 c (mfp (mme (minp hc).2)).1 (memp (minp hc).2).1.symm
                       have := cul (Ux1 c_xy) (Ux1 c); omega
                     have hUx1'_pair : ∀ c1 ∈ Cx.erase c_xy, ∀ c2 ∈ Cx.erase c_xy, c1 ≠ c2 -> (Cx.erase c_xy).card + 1 <= (Ux1' c1 ∪ Ux1' c2).card :=
                       fun c1 h1 c2 h2 hne => by
                         have hsub : Ux1 c1 ∪ Ux1 c2 ⊆ insert y0 (Ux1' c1 ∪ Ux1' c2) := fun z hz => by
                           by_cases hzy : z = y0; exact hzy ▸ mis _ _
                           refine mim ?_
                           rcases mump hz with h | h
                           · exact mul_ _ (by dsimp only [Ux1']; split_ifs; exact memr ⟨hzy, h⟩; exact h)
                           · exact mur_ _ (by dsimp only [Ux1']; split_ifs; exact memr ⟨hzy, h⟩; exact h)
                         have := hUx1_pair c1 (mfp (mme h1)).1 c2 (mfp (mme h2)).1 hne
                         have := clc hsub; have := cil y0 (Ux1' c1 ∪ Ux1' c2); have := hCx_T hxT; rw [ceom hcxy_x]; omega
                     obtain ⟨fy, fx, hfy_inj, hfy_mem, hfx_inj, hfx_mem, hdj⟩ :=
                       hall_two_vertex_match (Cy.erase c_xy) (Cx.erase c_xy) Uy1 Ux1'
                         (fun c hc => hUy1_1 c (mme hc))
                         (fun c1 h1 c2 h2 hne => by have := hUy1_pair c1 (mfp (mme h1)).1 c2 (mfp (mme h2)).1 hne; rw [ceom hcxy_y]; omega)
                         hUx1'_1 hUx1'_ge2 hUx1'_pair
                     exact finish_peel_b2b y0 hy0_er c_xy hcxy_in fx fy hfx_inj
                       (fun c => by have hm := hfx_mem c; dsimp only [Ux1'] at hm; split_ifs at hm; exact mme hm; exact hm)
                       hfy_inj hfy_mem (fun c hx' hy' => (hdj c hy' hx').symm)
                       (fun hx0' => by have hm := hfx_mem ⟨c0, hx0'⟩; dsimp only [Ux1'] at hm; rw [if_pos rfl] at hm; exact (memp hm).1)
                 ·
                   obtain ⟨c_xy, hcxy_in⟩ := hinter
                   have hcxy_x := (minp hcxy_in).1; have hcxy_y := (minp hcxy_in).2
                   have hne_c0 : c0 ≠ c_xy := fun h => hc0_ny (h ▸ hcxy_y)
                   have hCx_er_eq : Cx.erase c_xy = {c0} :=
                     (eoscl (ssir (memr ⟨hne_c0, hc0x⟩)) (by rw [csing, ceom hcxy_x]; omega)).symm
                   obtain ⟨z0, hz0_in⟩ := cp_p (by rw [ceom (hex_out y0 hy0_er)]; omega : 0 < ((Ux1 c0).erase y0).card)
                   let fx : ↑(Cx.erase c_xy) -> Fin 13 := fun _ => z0
                   obtain ⟨fy, hfy_inj, hfy_mem⟩ := hall_single (Cy.erase c_xy) Uy1
                     (fun c hc => hUy1_1 c (mme hc))
                     (fun c1 h1 c2 h2 hne => by have := hUy1_pair c1 (mfp (mme h1)).1 c2 (mfp (mme h2)).1 hne; rw [ceom hcxy_y]; omega)
                   exact finish_peel_b2b y0 hy0_er c_xy hcxy_in fx fy
                     (fun ⟨va, ha⟩ ⟨vb, hb⟩ _ => Subtype.ext (by
                       rw [hCx_er_eq, mem_singleton] at ha hb; exact ha.trans hb.symm))
                     (fun ⟨vc, hc⟩ => by
                       rw [hCx_er_eq, mem_singleton] at hc; subst hc; exact mme hz0_in)
                     hfy_inj hfy_mem
                     (fun c hx' hy' => by rw [hCx_er_eq, mem_singleton] at hx'; exact absurd (hx' ▸ mme hy') hc0_ny)
                     (fun _ => (memp hz0_in).1)
               ·
                 have hUx1_0_eq1 : (Ux1 c0).card = 1 := by have := hUx1_1 c0 hc0x; omega
                 have hy_in_Ux0 : y ∈ U x c0 := by
                   by_contra hnot; have h2 := hx2 c0 hc0x; have huc := hU_card x c0 (by omega)
                   dsimp only [Ux1] at hUx1_0_eq1; rw [eenm hnot] at hUx1_0_eq1; omega
                 have hdj_xy0 : Disjoint ({x, y} : (Finset (Fin 13))) (e.S c0) := dlp fun z hz hzS => by
                   rcases mimp hz with rfl | hz'; exact hxS c0 hc0x hzS
                   rw [msmp hz'] at hzS; exact (msdp hy_in_Ux0).2 hzS
                 have hUx1_0_eq : Ux1 c0 = {y0} := eoscl (ssir (hex_out y0 hy0_er)) (by rw [csing, hUx1_0_eq1]) |>.symm
                 by_cases hdx8 : 8 <= e.d2 x
                 ·
                   have hUx1_other : ∀ c ∈ Cx.erase c0, 2 <= (Ux1 c).card := fun c hc => by
                     have hu := hUx1_pair c0 hc0R c (mfp (mme hc)).1 (memp hc).1.symm
                     have := cul (Ux1 c0) (Ux1 c); omega
                   have hmatch : ∃ (fy : ↑Cy -> Fin 13) (fx : ↑(Cx.erase c0) -> Fin 13),
                       Function.Injective fy /\ (∀ c, fy c ∈ Uy1 c.1) /\
                       Function.Injective fx /\ (∀ c, fx c ∈ Ux1 c.1) /\
                       ∀ (c : Fin 7) (hy' : c ∈ Cy) (hx' : c ∈ Cx.erase c0), fy ⟨c, hy'⟩ ≠ fx ⟨c, hx'⟩ := by
                     rcases hxyT with hxT | hyT
                     · exact hall_two_vertex_match_slack2 Cy (Cx.erase c0) Uy1 Ux1 hUy1_1
                         (fun c1 h1 c2 h2 hne => by have := hUy1_pair c1 (mfp h1).1 c2 (mfp h2).1 hne; omega)
                         (fun c hc => hUx1_1 c (mme hc)) (fun c hc => hUx1_other c (minp hc).2)
                         (fun c1 h1 c2 h2 hne => by have := hUx1_pair c1 (mfp (mme h1)).1 c2 (mfp (mme h2)).1 hne; have := hCx_T hxT; rw [ceom hc0x]; omega)
                     · exact hall_two_vertex_match Cy (Cx.erase c0) Uy1 Ux1 hUy1_1
                         (fun c1 h1 c2 h2 hne => by have := hUy1_pair c1 (mfp h1).1 c2 (mfp h2).1 hne; have := hCy_T hyT; omega)
                         (fun c hc => hUx1_1 c (mme hc)) (fun c hc => hUx1_other c (minp hc).2)
                         (fun c1 h1 c2 h2 hne => by have := hUx1_pair c1 (mfp (mme h1)).1 c2 (mfp (mme h2)).1 hne; rw [ceom hc0x]; omega)
                   obtain ⟨fy, fx, hfy_inj, hfy_mem, hfx_inj, hfx_mem, hdj⟩ := hmatch
                   obtain ⟨Nb, h1, h2, h3, h4, h5, h6, h7, h8, h9, _, hmem⟩ :=
                     mk_nb_two e R hxy (Cx.erase c0) Cy
                       ((esub _ _).trans (fsub _ _)) (fsub _ _)
                       (fun c hc => hxS c (mme hc)) hyS (some c0)
                       (fun c h => by
                         have hEq' : c = c0 := Option.some.inj h.symm; subst hEq'
                         exact ⟨hc0R, hLxy, hdj_xy0, nmer _ _, hc0_ny⟩)
                       fx hfx_inj (fun c => mme (hfx_mem c)) (fun c => (memp (hfx_mem c)).1)
                       fy hfy_inj (fun c => mme (hfy_mem c)) (fun c => (memp (hfy_mem c)).1)
                       (fun c hx' hy' => (hdj c hy' hx').symm)
                   refine finish_b2b y0 hy0_er Nb h1 h2 h3 h4 h5 (fun c hc => ?_) h8 h9 (fun z hz => ?_)
                   · by_cases hEq' : c = c0
                     · subst hEq'; exact ⟨{x, y}, h6 c rfl, mis _ _⟩
                     · exact h7 c (memr ⟨hEq', hc⟩)
                   · rcases hmem c0 z hz with ⟨_, rfl⟩ | ⟨hx0', _⟩ | ⟨hy0', _⟩
                     · refine ⟨fun hyin => ?_, mis _ _⟩
                       rcases mimp hyin with h | h
                       · exact hx_notUu0 (h ▸ mme hy0_er)
                       · exact (memp hy0_er).1 (msmp h)
                     · exact absurd hx0' (nmer _ _)
                     · exact absurd hy0' hc0_ny
                 ·
                   have her_eq : (U u c0).erase y = {y0} :=
                     eoscl (fun z hz => by rw [← hUx1_0_eq]; exact hex_out z hz) (by rw [csing]; exact cp_r ⟨y0, hy0_er⟩)
                   have hy_in_Uu0 : y ∈ U u c0 := by
                     by_contra hnot
                     have hUu0_eq : U u c0 = {y0} := by rw [← eenm hnot, her_eq]
                     have hav1 : e.avail u c0 = 1 := by rw [← hU_card u c0 (hAav c0 u huA0), hUu0_eq, csing]
                     have hsh := branchB_av1_shared_ge2 e hLg1 T A hAsub hAav hAdeg hAcap hAphi hcLw hrest
                       hux huy hxy (hPR.trans hEq.symm) hc0ne huA0 hav1
                     have heq_f : (univ.erase cL).filter (fun k => x ∈ A k /\ y ∈ A k) = Cx ∩ Cy := by
                       ext k; simp only [R, Cx, Cy, mem_filter, mem_inter, mem_erase, mem_univ]
                       exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨⟨h1, h2⟩, h3⟩, ⟨⟨h1, h2⟩, h4⟩⟩, fun ⟨⟨⟨h1, h2⟩, h3⟩, ⟨_, h4⟩⟩ => ⟨⟨h1, h2⟩, h3, h4⟩⟩
                     rw [heq_f] at hsh; change _ - Cu.card <= _ at hsh; rw [hdu1] at hsh
                     have : (Cx ∩ Cy).card <= Cx.card := clc inter_subset_left
                     split_ifs at hsh <;> omega
                   obtain ⟨c_xy, hcxy_in⟩ := hinter
                   have hcxy_x := (minp hcxy_in).1; have hcxy_y := (minp hcxy_in).2
                   have hne_c0 : c0 ≠ c_xy := fun h => hc0_ny (h ▸ hcxy_y)
                   have hCx_eq2 : Cx = {c0, c_xy} := by
                     have hsub : ({c0, c_xy} : Finset (Fin 7)) ⊆ Cx := isub hc0x (ssir hcxy_x)
                     exact (eoscl hsub (by rw [cpair hne_c0]; omega)).symm
                   have hx_nT : x ∉ T := fun hxT => by have := hCx_T hxT; rw [hCx_eq2, cpair hne_c0] at this; omega
                   have hyT : y ∈ T := hxyT.resolve_left hx_nT
                   let Uy2 : Fin 7 -> (Finset (Fin 13)) := fun c => (Uy1 c).erase u
                   have hLuy : ({u, y} : (Finset (Fin 13))) ∈ e.L := (edge_of_N2 e.L e.hlin (msdp hy_in_Uu0).1).1
                   have hdj_uy0 : Disjoint ({u, y} : (Finset (Fin 13))) (e.S c0) := dlp fun z hz hzS => by
                     rcases mimp hz with rfl | hz'; exact huS0 hzS
                     rw [msmp hz'] at hzS; exact (msdp hy_in_Uu0).2 hzS
                   have hdj_xy_cxy : Disjoint ({x, y} : (Finset (Fin 13))) (e.S c_xy) := dlp fun z hz hzS => by
                     rcases mimp hz with rfl | hz'; exact hxS c_xy hcxy_x hzS
                     rw [msmp hz'] at hzS; exact hyS c_xy hcxy_y hzS
                   obtain ⟨Nb, h1, h2, h3, h4, h5, h6, h7, hno_uy, hpriv0⟩ :=
                     match_two_with_forbid e R hRm2 huy hux hxy.symm hdy7 hdx7 Cy Cx
                       (fsub _ _) (fsub _ _) hy2 hx2
                       (Or.inl ⟨by have := hCy_T hyT; omega, hCx_deg⟩)
                       (fun _ hCy2 => by have := hCy_T hyT; omega)
                       (fun _ _ hinter2 _ => by
                         rw [inter_comm] at hinter2
                         have hsub : Cx ∩ Cy ⊆ {c_xy} := fun c hc => by
                           have hc1 := (minp hc).1; rw [hCx_eq2] at hc1
                           rcases mimp hc1 with rfl | hc2
                           · exact absurd (minp hc).2 hc0_ny
                           · exact hc2
                         have := clc hsub; rw [csing] at this; omega)
                   obtain ⟨Nb', h1', h2', h3', h4', h5', hsub, hmem0, _⟩ :=
                     add_edge_to_color e R Nb h1 h2 h3 h4 h5 hc0R huy hLuy hdj_uy0 (fun z hz => by
                       have ⟨hny, hxin⟩ := hpriv0 c0 hc0x hc0_ny z hz
                       have hL2 := mfp (h1 c0 hz)
                       refine dlp fun w hw1 hw2 => ?_
                       rcases mimp hw1 with hwu | hw1'
                       · rw [hwu] at hw2
                         have hzeq : z = {u, x} := (eoscl (isub hw2 (ssir hxin)) (by rw [cpair hux, hL2.2])).symm
                         exact hno_ux (hzeq ▸ hL2.1)
                       · rw [msmp hw1'] at hw2; exact hny hw2) hno_uy
                   exact ⟨Nb', h1', h2', h3', h4', h5', hcov_all Nb' ⟨{u, y}, hmem0, mis _ _⟩
                     (fun c hc => by obtain ⟨z, hz, hxz⟩ := h7 c hc; exact ⟨z, hsub c hz, hxz⟩)
                     (fun c hc => by obtain ⟨z, hz, hyz⟩ := h6 c hc; exact ⟨z, hsub c hz, hyz⟩)⟩
           ·
             obtain ⟨y0, hy0_er⟩ := hne_er
             have hdj_cc : ∀ c, c ∈ Cx -> c ∉ Cy := fun c hcx hcy => hinter ⟨c, minr ⟨hcx, hcy⟩⟩
             let Ux' : Fin 7 -> (Finset (Fin 13)) := fun c => if c = c0 then (U x c).erase y0 else U x c
             obtain ⟨fx, hfx_inj, hfx_mem⟩ := hall_single Cx Ux'
               (fun c hc => by
                 have h2 := hx2 c hc; have huc := hU_card x c (by omega)
                 dsimp only [Ux']; split_ifs with h
                 · by_cases hm : y0 ∈ U x c; rw [ceom hm]; omega; rw [eenm hm]; omega
                 · omega)
               (fun c1 h1 c2 h2 hne => by
                 have hsub : U x c1 ∪ U x c2 ⊆ insert y0 (Ux' c1 ∪ Ux' c2) := fun z hz => by
                   by_cases hzy : z = y0; exact hzy ▸ mis _ _
                   refine mim ?_
                   rcases mump hz with h | h
                   · exact mul_ _ (by dsimp only [Ux']; split_ifs; exact memr ⟨hzy, h⟩; exact h)
                   · exact mur_ _ (by dsimp only [Ux']; split_ifs; exact memr ⟨hzy, h⟩; exact h)
                 have := hU_pair x c1 c2 (mfp h1).1 (mfp h2).1 hne; have := clc hsub; have := cil y0 (Ux' c1 ∪ Ux' c2); omega)
             obtain ⟨fy, hfy_inj, hfy_mem⟩ := hall_single Cy Uy1 hUy1_1 fun c1 h1 c2 h2 hne => by
               have := hUy1_pair c1 (mfp h1).1 c2 (mfp h2).1 hne; omega
             have hf2_emp : ↑(∅ : Finset (Fin 7)) -> Fin 13 := fun c => False.elim (nme c.1 c.2)
             obtain ⟨Nb, h1, h2, h3, h4, h5, h6, h7, _, _, hmem⟩ :=
               mk_nb_three e R hxy hux.symm huy.symm Cx Cy ∅ (fsub _ _) (fsub _ _) (empty_subset _)
                 (fun c h0 h1 => absurd h1 (hdj_cc c h0)) hxS hyS (fun c h => False.elim (nme c h))
                 fx hfx_inj (fun c => by have hm := hfx_mem c; dsimp only [Ux'] at hm; split_ifs at hm; exact mme hm; exact hm)
                 fy hfy_inj (fun c => mme (hfy_mem c))
                 hf2_emp (fun a => False.elim (nme a.1 a.2)) (fun c => False.elim (nme c.1 c.2))
                 (fun c h0 h1 => absurd h1 (hdj_cc c h0))
                 (fun c _ h2 => False.elim (nme c h2)) (fun c _ h2 => False.elim (nme c h2))
                 (fun _ c1 h => (memp (hfy_mem c1)).1 h.2)
                 (fun _ c2 => False.elim (nme c2.1 c2.2)) (fun _ c2 => False.elim (nme c2.1 c2.2))
             refine finish_b2b y0 hy0_er Nb h1 h2 h3 h4 h5 h6 h7 (fun c z hz => ?_) (fun z hz => ?_)
             · rcases hmem c z hz with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
               · exact Or.inl (mis _ _)
               · exact Or.inr (mis _ _)
               · exact False.elim (nme c h)
             · rcases hmem c0 z hz with ⟨hx0', rfl⟩ | ⟨hy0', _⟩ | ⟨h, _⟩
               · refine ⟨fun hyin => ?_, mis _ _⟩
                 rcases mimp hyin with h | h
                 · exact hx_notUu0 (h ▸ mme hy0_er)
                 · have hm := hfx_mem ⟨c0, hx0'⟩; dsimp only [Ux'] at hm; rw [if_pos rfl] at hm
                   exact (memp hm).1 (msmp h).symm
               · exact absurd hy0' hc0_ny
               · exact False.elim (nme c0 h)
         ·
           obtain ⟨y0, hy0_er⟩ := hne_er
           obtain ⟨fy, fx, hfy_inj, hfy_mem, hfx_inj, hfx_mem, hdj, hfx0_ny0⟩ :=
             hall_two_vertex_match_avoid1 Cy Cx (U y) (U x)
               (fun c hc => by have := hy2 c hc; rw [hU_card y c (by omega)]; omega)
               (fun c1 h1 c2 h2 hne => (hU_pair y c1 c2 (mfp h1).1 (mfp h2).1 hne).trans' (by omega))
               (fun c hc => by have := hx2 c hc; rw [hU_card x c (by omega)]; omega)
               (fun c hc => by have := hx2 c (minp hc).2; rw [hU_card x c (by omega)]; exact this)
               (fun c1 h1 c2 h2 hne => (hU_pair x c1 c2 (mfp h1).1 (mfp h2).1 hne).trans' (by omega))
               hc0x hc0_ny y0 (by have := hx2 c0 hc0x; rw [hU_card x c0 (by omega)]; exact this)
               (Or.inr fun c hc => by have := hy2 c (minp hc).1; rw [hU_card y c (by omega)]; exact this)
           have hfx_ney : ∀ c : ↑Cx, fx c ≠ y := fun c hEq =>
             hLxy (hEq ▸ (edge_of_N2 e.L e.hlin (msdp (hfx_mem c)).1).1)
           have hfy_nex : ∀ c : ↑Cy, fy c ≠ x := fun c hEq =>
             hLxy (by rw [pair_comm]; exact hEq ▸ (edge_of_N2 e.L e.hlin (msdp (hfy_mem c)).1).1)
           obtain ⟨Nb, h1, h2, h3, h4, h5, _, h7, h8, h9, _, hmem⟩ :=
             mk_nb_two e R hxy Cx Cy (fsub _ _) (fsub _ _) hxS hyS none (fun _ h => absurd h (by simp))
               fx hfx_inj hfx_mem hfx_ney fy hfy_inj hfy_mem hfy_nex (fun c hx' hy' => (hdj c hy' hx').symm)
           refine finish_b2b y0 hy0_er Nb h1 h2 h3 h4 h5 h7 h8 h9 (fun z hz => ?_)
           rcases hmem c0 z hz with ⟨h, _⟩ | ⟨hx0', rfl⟩ | ⟨hy0', _⟩
           · exact absurd h (by simp)
           · refine ⟨fun hyin => ?_, mis _ _⟩
             rcases mimp hyin with h | h
             · exact hx_notUu0 (h ▸ mme hy0_er)
             · exact hfx0_ny0 (msmp h).symm
           · exact absurd hy0' hc0_ny
     ·
       have hc0_nx : c0 ∉ Cx := fun h => hx0 (mfp h).2
       have hc0_ny : c0 ∉ Cy := fun h => hyn0 (mfp h).2
       have hCx_sub : Cx ⊆ R.erase c0 := fun c hc => memr ⟨fun h => hx0 (h ▸ (mfp hc).2), (mfp hc).1⟩
       have hCy_sub : Cy ⊆ R.erase c0 := fun c hc => memr ⟨fun h => hyn0 (h ▸ (mfp hc).2), (mfp hc).1⟩
       have hUu0_pos : 1 <= (U u c0).card := by rw [hU_card u c0 (hAav c0 u huA0)]; exact hAav c0 u huA0
       by_cases hext : (((U u c0).erase x).erase y).Nonempty
       ·
         obtain ⟨y0, hy0_in⟩ := hext
         have hy0_ny : y0 ≠ y := (memp hy0_in).1
         have hy0_nx : y0 ≠ x := (memp (mme hy0_in)).1
         have hy0_U : y0 ∈ U u c0 := mme (mme hy0_in)
         obtain ⟨hLuy0, _, hy0_nu⟩ := edge_of_N2 e.L e.hlin (msdp hy0_U).1
         have hdj_uy0 : Disjoint ({u, y0} : (Finset (Fin 13))) (e.S c0) := dlp fun z hz hzS => by
           rcases mimp hz with rfl | hz'; exact huS0 hzS
           rw [msmp hz'] at hzS; exact (msdp hy0_U).2 hzS
         obtain ⟨Nb, h1, h2, h3, h4, h5, h6, h7, h8, _⟩ :=
           branchB_match_two_core e (R.erase c0) (fun c hc => hRm2 c (mme hc)) hxy hxP hyP
             Cx Cy hCx_sub hCy_sub
             (fun c hc => by have := hx2 c hc; omega) (fun c hc => by have := hy2 c hc; omega)
             hCx_deg hCy_deg (Or.inl hx2)
             (fun ⟨hdx7', hdy7', hinter2⟩ => by
               rcases hxyT with hxT | hyT
               · have := hCx_T hxT; have : 2 <= Cx.card := hinter2.trans (clc inter_subset_left); omega
               · have := hCy_T hyT; have : 2 <= Cy.card := hinter2.trans (clc inter_subset_right); omega)
             (fun ⟨c, hc, h1'⟩ => by have := hx2 c hc; omega)
             (fun ⟨c, hc, h1'⟩ => by have := hy2 c hc; omega)
         have hnot_used : ∀ c, ({u, y0} : (Finset (Fin 13))) ∉ Nb c := fun c hm => by
           rcases h8 c {u, y0} hm with hxin | hyin
           · rcases mimp hxin with h | h; exact hux h.symm; exact hy0_nx (msmp h).symm
           · rcases mimp hyin with h | h; exact huy h.symm; exact hy0_ny (msmp h).symm
         obtain ⟨Nb', h1', h2', h3', h4', h5', hsub, hmem0, _⟩ :=
           add_peel_edge e R Nb h1 h2 h3 h4 (fun c hcR => h5 c (fun h => hcR (mme h)))
             hc0R (h5 c0 (nmer _ _)) hy0_nu.symm hLuy0 hdj_uy0 hnot_used
         exact ⟨Nb', h1', h2', h3', h4', h5', hcov_all Nb' ⟨{u, y0}, hmem0, mis _ _⟩
           (fun c hc => by obtain ⟨z, hz, hxz⟩ := h6 c hc; exact ⟨z, hsub c hz, hxz⟩)
           (fun c hc => by obtain ⟨z, hz, hyz⟩ := h7 c hc; exact ⟨z, hsub c hz, hyz⟩)⟩
       ·
         have hUsub_xy : ∀ z ∈ U u c0, z = x \/ z = y := fun z hz => by
           by_contra hnot; push Not at hnot
           exact hext ⟨z, memr ⟨hnot.2, memr ⟨hnot.1, hz⟩⟩⟩
         have solve_b1b : ∀ (a b : Fin 13) (hua : u ≠ a) (hub : u ≠ b) (hab : a ≠ b),
             ({u, a, b} : (Finset (Fin 13))) = {u, p, q} ->
             a ∈ U u c0 -> (a ∈ T \/ (b ∈ T /\ b ∉ U u c0)) ->
             (∀ c ∈ R.filter fun c => a ∈ A c, 2 <= e.avail a c) ->
             (∀ c ∈ R.filter fun c => b ∈ A c, 2 <= e.avail b c) ->
             a ∉ A c0 -> b ∉ A c0 ->
             ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
               (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
               (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
               (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
               (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
               (∀ c, c ∉ R -> N_base c = ∅) /\
               (∀ c ∈ R, ∀ v ∈ A c, ∃ z ∈ N_base c, v ∈ z) := fun a b hua hub hab hEq' haU habT ha2 hb2 han0 hbn0 => by
           have haP : a ∈ e.P := by rw [hPeq, ← hEq']; exact mim (mis _ _)
           have hbP : b ∈ e.P := by rw [hPeq, ← hEq']; exact mim (mim (mss _))
           have hda7 : 7 <= e.d2 a := (mfp haP).2; have hdb7 : 7 <= e.d2 b := (mfp hbP).2
           let Ca := R.filter fun c => a ∈ A c
           let Cb := R.filter fun c => b ∈ A c
           have hCa_sub : Ca ⊆ R.erase c0 := fun c hc => memr ⟨fun h => han0 (h ▸ (mfp hc).2), (mfp hc).1⟩
           have hCb_sub : Cb ⊆ R.erase c0 := fun c hc => memr ⟨fun h => hbn0 (h ▸ (mfp hc).2), (mfp hc).1⟩
           have hCa_deg : Ca.card + 1 <= e.d2 a - 4 := by have := hdR_eq a haP; change Ca.card + _ = _ at this; split_ifs at this <;> omega
           have hCb_deg : Cb.card + 1 <= e.d2 b - 4 := by have := hdR_eq b hbP; change Cb.card + _ = _ at this; split_ifs at this <;> omega
           have hCa_T : a ∈ T -> Ca.card + 2 <= e.d2 a - 4 := fun h => by have := hdR_eq a haP; change Ca.card + _ = _ at this; rw [if_pos h] at this; split_ifs at this <;> omega
           have hCb_T : b ∈ T -> Cb.card + 2 <= e.d2 b - 4 := fun h => by have := hdR_eq b hbP; change Cb.card + _ = _ at this; rw [if_pos h] at this; split_ifs at this <;> omega
           have hLua : ({u, a} : (Finset (Fin 13))) ∈ e.L := (edge_of_N2 e.L e.hlin (msdp haU).1).1
           have hdj_ua : Disjoint ({u, a} : (Finset (Fin 13))) (e.S c0) := dlp fun z hz hzS => by
             rcases mimp hz with rfl | hz'; exact huS0 hzS
             rw [msmp hz'] at hzS; exact (msdp haU).2 hzS
           have hda8_of_2 : 2 <= Ca.card -> 8 <= e.d2 a := fun hCa2 => by
             rcases habT with haT | ⟨_, hbnotU⟩
             · have := hCa_T haT; omega
             · have hUu_eq : U u c0 = {a} := by
                 ext z; simp only [mem_singleton]; constructor
                 · intro hz
                   have hzab : z = a \/ z = b := by
                     have h1 : z ∈ ({u, a, b} : (Finset (Fin 13))) := by
                       rw [hEq', ← hEq]; rcases hUsub_xy z hz with rfl | rfl
                       · exact mim (mis _ _)
                       · exact mim (mim (mss _))
                     rcases mimp h1 with rfl | h1'
                     · exact absurd rfl (edge_of_N2 e.L e.hlin (msdp hz).1).2.2
                     · rcases mimp h1' with rfl | h2'; exact Or.inl rfl; exact Or.inr (msmp h2')
                   rcases hzab with rfl | rfl; rfl; exact absurd hz hbnotU
                 · rintro rfl; exact haU
               have hav1 : e.avail u c0 = 1 := by rw [← hU_card u c0 (hAav c0 u huA0), hUu_eq, csing]
               have hsh := branchB_av1_shared_ge2 e hLg1 T A hAsub hAav hAdeg hAcap hAphi hcLw hrest
                 hua hub hab (hPR.trans hEq'.symm) hc0ne huA0 hav1
               have hsub : ((univ.erase cL).filter fun k => a ∈ A k /\ b ∈ A k) ⊆ Ca := fun k hk => mfr ⟨(mfp hk).1, (mfp hk).2.1⟩
               have := clc hsub; change _ - Cu.card <= _ at hsh; rw [hdu1] at hsh; split_ifs at hsh <;> omega
           by_cases htight : ({a, b} : (Finset (Fin 13))) ∈ e.L /\ e.d2 b = 7 /\ 2 <= (Ca ∩ Cb).card /\ Ca.card = 2
           ·
             obtain ⟨hLab, hdb7', hinter2, hCa2⟩ := htight
             have hCb2 : Cb.card = 2 := by have := hinter2.trans (clc inter_subset_right); omega
             have hCa_eq_Cb : Ca = Cb := by
               have h1 : Ca ∩ Cb = Ca := eoscl inter_subset_left (by omega)
               have h2 : Ca ∩ Cb = Cb := eoscl inter_subset_right (by omega)
               exact h1.symm.trans h2
             have hb_in_Uu0 : b ∈ U u c0 := by
               by_contra hnot
               have hUu_eq : U u c0 = {a} := by
                 ext z; simp only [mem_singleton]; constructor
                 · intro hz
                   have h1 : z ∈ ({u, a, b} : (Finset (Fin 13))) := by
                     rw [hEq', ← hEq]; rcases hUsub_xy z hz with rfl | rfl
                     · exact mim (mis _ _)
                     · exact mim (mim (mss _))
                   rcases mimp h1 with rfl | h1'
                   · exact absurd rfl (edge_of_N2 e.L e.hlin (msdp hz).1).2.2
                   · rcases mimp h1' with rfl | h2'; rfl; exact absurd (msmp h2' ▸ hz) hnot
                 · rintro rfl; exact haU
               have hav1 : e.avail u c0 = 1 := by rw [← hU_card u c0 (hAav c0 u huA0), hUu_eq, csing]
               have hsh := branchB_av1_shared_ge2 e hLg1 T A hAsub hAav hAdeg hAcap hAphi hcLw hrest
                 hua hub hab (hPR.trans hEq'.symm) hc0ne huA0 hav1
               have hsub : ((univ.erase cL).filter fun k => a ∈ A k /\ b ∈ A k) ⊆ Ca := fun k hk => mfr ⟨(mfp hk).1, (mfp hk).2.1⟩
               have := clc hsub; change _ - Cu.card <= _ at hsh; rw [hdu1] at hsh; split_ifs at hsh <;> omega
             have hda8 : 8 <= e.d2 a := hda8_of_2 (by omega)
             obtain ⟨c1, c2, hc12, hCa_pair⟩ := ce2p hCa2
             have hc1a : c1 ∈ Ca := hCa_pair ▸ mis _ _
             have hc2a : c2 ∈ Ca := hCa_pair ▸ mim (mss _)
             have hc1b : c1 ∈ Cb := hCa_eq_Cb ▸ hc1a
             have hc2b : c2 ∈ Cb := hCa_eq_Cb ▸ hc2a
             have hc1_ne0 : c1 ≠ c0 := fun h => han0 (h ▸ (mfp hc1a).2)
             have hc2_ne0 : c2 ≠ c0 := fun h => han0 (h ▸ (mfp hc2a).2)
             have haS : ∀ c ∈ Ca, a ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) a (show 1 <= e.avail a c by have := ha2 c hc; omega)
             have hbS : ∀ c ∈ Cb, b ∉ e.S c := fun c hc => not_mem_S_of_avail_pos e.L (e.S c) b (show 1 <= e.avail b c by have := hb2 c hc; omega)
             have hLub : ({u, b} : (Finset (Fin 13))) ∈ e.L := (edge_of_N2 e.L e.hlin (msdp hb_in_Uu0).1).1
             have hdj_ub0 : Disjoint ({u, b} : (Finset (Fin 13))) (e.S c0) := dlp fun z hz hzS => by
               rcases mimp hz with rfl | hz'; exact huS0 hzS
               rw [msmp hz'] at hzS; exact (msdp hb_in_Uu0).2 hzS
             have mk_tight : ∀ (c_ab c_oth : Fin 7), ({c_ab, c_oth} : Finset (Fin 7)) = Ca -> c_ab ≠ c_oth ->
                 ∀ (w0 : Fin 13) (huw0 : u ≠ w0) (hLuw0 : ({u, w0} : (Finset (Fin 13))) ∈ e.L)
                   (hdj_w0 : Disjoint ({u, w0} : (Finset (Fin 13))) (e.S c0))
                   (ya yb : Fin 13),
                   ya ∈ (U a c_oth).erase b -> yb ∈ (U b c_oth).erase a -> ya ≠ yb ->
                   ({a, ya} : (Finset (Fin 13))) ≠ {u, w0} -> ({b, yb} : (Finset (Fin 13))) ≠ {u, w0} ->
                   ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
                     (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
                     (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
                     (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
                     (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
                     (∀ c, c ∉ R -> N_base c = ∅) /\
                     (∀ c ∈ R, ∀ v ∈ A c, ∃ z ∈ N_base c, v ∈ z) :=
               fun c_ab c_oth hpair hne_ab w0 huw0 hLuw0 hdj_w0 ya yb hya hyb hyab hna0 hnb0 => by
                 have hcab_a : c_ab ∈ Ca := hpair ▸ mis _ _
                 have hcoth_a : c_oth ∈ Ca := hpair ▸ mim (mss _)
                 have hcab_b : c_ab ∈ Cb := hCa_eq_Cb ▸ hcab_a
                 have hcoth_b : c_oth ∈ Cb := hCa_eq_Cb ▸ hcoth_a
                 have hcab_ne0 : c_ab ≠ c0 := fun h => han0 (h ▸ (mfp hcab_a).2)
                 have hcoth_ne0 : c_oth ≠ c0 := fun h => han0 (h ▸ (mfp hcoth_a).2)
                 obtain ⟨hLa, hc2a', hya_na⟩ := edge_of_N2 e.L e.hlin (msdp (mme hya)).1
                 obtain ⟨hLb, hc2b', hyb_nb⟩ := edge_of_N2 e.L e.hlin (msdp (mme hyb)).1
                 have hdj_ab : Disjoint ({a, b} : (Finset (Fin 13))) (e.S c_ab) := dlp fun z hz hzS => by
                   rcases mimp hz with rfl | hz'; exact haS c_ab hcab_a hzS
                   rw [msmp hz'] at hzS; exact hbS c_ab hcab_b hzS
                 have hdj_ya : Disjoint ({a, ya} : (Finset (Fin 13))) (e.S c_oth) := dlp fun z hz hzS => by
                   rcases mimp hz with rfl | hz'; exact haS c_oth hcoth_a hzS
                   rw [msmp hz'] at hzS; exact (msdp (mme hya)).2 hzS
                 have hdj_yb : Disjoint ({b, yb} : (Finset (Fin 13))) (e.S c_oth) := dlp fun z hz hzS => by
                   rcases mimp hz with rfl | hz'; exact hbS c_oth hcoth_b hzS
                   rw [msmp hz'] at hzS; exact (msdp (mme hyb)).2 hzS
                 have hdj_oth : Disjoint ({a, ya} : (Finset (Fin 13))) {b, yb} := dlp fun z hz1 hz2 => by
                   rcases mimp hz1 with rfl | hz1' <;> rcases mimp hz2 with h | hz2'
                   · exact hab h
                   · exact (memp hyb).1 (msmp hz2').symm
                   · exact (memp hya).1 ((msmp hz1').symm.trans h)
                   · exact hyab ((msmp hz1').symm.trans (msmp hz2'))
                 have hne_ab_w0 : ({a, b} : (Finset (Fin 13))) ≠ {u, w0} := fun h => by
                   have huin : u ∈ ({a, b} : (Finset (Fin 13))) := h.symm ▸ mis _ _
                   rcases mimp huin with h' | h'; exact hua h'; exact hub (msmp h')
                 have hne_ab_ya : ({a, b} : (Finset (Fin 13))) ≠ {a, ya} := fun h => by
                   have hbin : b ∈ ({a, ya} : (Finset (Fin 13))) := h ▸ mim (mss _)
                   rcases mimp hbin with h' | h'; exact hab h'.symm; exact (memp hya).1 (msmp h').symm
                 have hne_ab_yb : ({a, b} : (Finset (Fin 13))) ≠ {b, yb} := fun h => by
                   have hain : a ∈ ({b, yb} : (Finset (Fin 13))) := h ▸ mis _ _
                   rcases mimp hain with h' | h'; exact hab h'; exact (memp hyb).1 (msmp h').symm
                 let Nb : Fin 7 -> Finset (Finset (Fin 13)) := fun c =>
                   if c = c0 then {{u, w0}} else if c = c_ab then {{a, b}} else if c = c_oth then {{a, ya}, {b, yb}} else ∅
                 refine ⟨Nb, ?_, ?_, ?_, ?_, ?_, fun c hcR v hvA => ?_⟩
                 · intro c z hz; dsimp only [Nb] at hz; split_ifs at hz with h1 h2 h3
                   · rw [msmp hz]; exact mfr ⟨hLuw0, cpair huw0⟩
                   · rw [msmp hz]; exact mfr ⟨hLab, cpair hab⟩
                   · rcases mimp hz with rfl | hz'; exact mfr ⟨hLa, hc2a'⟩; rw [msmp hz']; exact mfr ⟨hLb, hc2b'⟩
                   · exact absurd hz (nme z)
                 · intro c e1 h1 e2 h2 hne; dsimp only [Nb] at h1 h2; split_ifs at h1 h2 with hc1' hc2' hc3'
                   · exact absurd ((msmp h1).trans (msmp h2).symm) hne
                   · exact absurd ((msmp h1).trans (msmp h2).symm) hne
                   · rcases mimp h1 with rfl | h1' <;> rcases mimp h2 with rfl | h2'
                     · exact absurd rfl hne
                     · rw [msmp h2']; exact hdj_oth
                     · rw [msmp h1']; exact hdj_oth.symm
                     · exact absurd ((msmp h1').trans (msmp h2').symm) hne
                   · exact absurd h1 (nme e1)
                 · intro c z hz; dsimp only [Nb] at hz; split_ifs at hz with hc1' hc2' hc3'
                   · subst hc1'; rw [msmp hz]; exact hdj_w0
                   · subst hc2'; rw [msmp hz]; exact hdj_ab
                   · subst hc3'; rcases mimp hz with rfl | hz'; exact hdj_ya; rw [msmp hz']; exact hdj_yb
                   · exact absurd hz (nme z)
                 · intro c1' c2' hne; refine dlp fun z hz1 hz2 => ?_
                   dsimp only [Nb] at hz1 hz2
                   split_ifs at hz1 with a1 a2 a3 <;> split_ifs at hz2 with b1 b2 b3
                   all_goals try exact hne (by subst_vars; rfl)
                   all_goals try exact nme z hz1
                   all_goals try exact nme z hz2
                   · rw [msmp hz1, mem_singleton] at hz2; exact hne_ab_w0 hz2.symm
                   · rw [msmp hz1] at hz2; rcases mimp hz2 with h | h; exact hna0 h.symm; exact hnb0 (msmp h).symm
                   · rw [msmp hz1, mem_singleton] at hz2; exact hne_ab_w0 hz2
                   · rw [msmp hz1] at hz2; rcases mimp hz2 with h | h; exact hne_ab_ya h; exact hne_ab_yb (msmp h)
                   · rw [msmp hz2] at hz1; rcases mimp hz1 with h | h; exact hna0 h.symm; exact hnb0 (msmp h).symm
                   · rw [msmp hz2] at hz1; rcases mimp hz1 with h | h; exact hne_ab_ya h; exact hne_ab_yb (msmp h)
                 · intro c hcR; dsimp only [Nb]
                   rw [if_neg (fun h : c = c0 => hcR (h ▸ hc0R)), if_neg (fun h : c = c_ab => hcR (h ▸ (mfp hcab_a).1)), if_neg (fun h : c = c_oth => hcR (h ▸ (mfp hcoth_a).1))]
                 · have hvP : v ∈ ({u, a, b} : (Finset (Fin 13))) := hEq' ▸ (hPR ▸ mbur ⟨c, hcR, hvA⟩)
                   rcases mimp hvP with hvu | hv'
                   · rw [hvu] at hvA ⊢
                     have hcu' : c ∈ Cu := mfr ⟨hcR, hvA⟩; rw [hCu_eq, mem_singleton] at hcu'; subst hcu'
                     exact ⟨{u, w0}, by dsimp only [Nb]; rw [if_pos rfl]; exact mss _, mis _ _⟩
                   · have hca' : c ∈ Ca := by
                       rcases mimp hv' with hva | hv''
                       · rw [hva] at hvA; exact mfr ⟨hcR, hvA⟩
                       · rw [msmp hv''] at hvA; exact hCa_eq_Cb.symm ▸ mfr ⟨hcR, hvA⟩
                     rw [← hpair] at hca'
                     rcases mimp hca' with hccab | hcoth'
                     · rw [hccab]
                       refine ⟨{a, b}, by dsimp only [Nb]; rw [if_neg hcab_ne0, if_pos rfl]; exact mss _, ?_⟩
                       rcases mimp hv' with hva | hv''; rw [hva]; exact mis _ _
                       rw [msmp hv'']; exact mim (mss _)
                     · rw [msmp hcoth']
                       rcases mimp hv' with hva | hv''
                       · rw [hva]; exact ⟨{a, ya}, by dsimp only [Nb]; rw [if_neg hcoth_ne0, if_neg hne_ab.symm, if_pos rfl]; exact mis _ _, mis _ _⟩
                       · rw [msmp hv'']
                         exact ⟨{b, yb}, by dsimp only [Nb]; rw [if_neg hcoth_ne0, if_neg hne_ab.symm, if_pos rfl]; exact mim (mss _), mis _ _⟩
             let Ua1 : Fin 7 -> (Finset (Fin 13)) := fun c => (U a c).erase b
             let Ub2 : Fin 7 -> (Finset (Fin 13)) := fun c => ((U b c).erase a).erase u
             have hUa1_pair : 3 <= (Ua1 c1 ∪ Ua1 c2).card := by
               have hsub : U a c1 ∪ U a c2 ⊆ insert b (Ua1 c1 ∪ Ua1 c2) := fun z hz => by
                 by_cases hzb : z = b; exact hzb ▸ mis _ _
                 exact mim (by rcases mump hz with h | h; exact mul_ _ (memr ⟨hzb, h⟩); exact mur_ _ (memr ⟨hzb, h⟩))
               have := hU_pair a c1 c2 (mfp hc1a).1 (mfp hc2a).1 hc12; have := clc hsub; have := cil b (Ua1 c1 ∪ Ua1 c2); omega
             have hUb2_pair : 1 <= (Ub2 c1 ∪ Ub2 c2).card := by
               have hsub : U b c1 ∪ U b c2 ⊆ insert u (insert a (Ub2 c1 ∪ Ub2 c2)) := fun z hz => by
                 by_cases hzu : z = u; exact hzu ▸ mis _ _
                 by_cases hza : z = a; exact mim (hza ▸ mis _ _)
                 exact mim (mim (by rcases mump hz with h | h; exact mul_ _ (memr ⟨hzu, memr ⟨hza, h⟩⟩); exact mur_ _ (memr ⟨hzu, memr ⟨hza, h⟩⟩)))
               have := hU_pair b c1 c2 (mfp hc1b).1 (mfp hc2b).1 hc12; have := clc hsub
               have := cil u (insert a (Ub2 c1 ∪ Ub2 c2)); have := cil a (Ub2 c1 ∪ Ub2 c2); omega
             have solve_tight_dir : ∀ (c_ab c_oth : Fin 7), ({c_ab, c_oth} : Finset (Fin 7)) = Ca -> c_ab ≠ c_oth ->
                 (Ub2 c_oth).Nonempty ->
                 ∃ N_base : Fin 7 -> Finset (Finset (Fin 13)),
                   (∀ c, N_base c ⊆ e.L.filter fun z => z.card = 2) /\
                   (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
                   (∀ c, ∀ z ∈ N_base c, Disjoint z (e.S c)) /\
                   (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (N_base c₁) (N_base c₂)) /\
                   (∀ c, c ∉ R -> N_base c = ∅) /\
                   (∀ c ∈ R, ∀ v ∈ A c, ∃ z ∈ N_base c, v ∈ z) := fun c_ab c_oth hpair hne_ab ⟨yb, hyb2⟩ => by
               have hyb_nu : yb ≠ u := (memp hyb2).1
               have hyb1 : yb ∈ (U b c_oth).erase a := mme hyb2
               have hne_yb_ub : ({b, yb} : (Finset (Fin 13))) ≠ {u, b} := fun h => by
                 have huin : u ∈ ({b, yb} : (Finset (Fin 13))) := h.symm ▸ mis _ _
                 rcases mimp huin with h' | h'; exact hub h'; exact hyb_nu (msmp h').symm
               by_cases hya_ex : ((Ua1 c_oth).erase yb).Nonempty
               · obtain ⟨ya, hya'⟩ := hya_ex
                 have hya_nb : ya ≠ b := (memp (mme hya')).1
                 have hne_ya_ub : ({a, ya} : (Finset (Fin 13))) ≠ {u, b} := fun h => by
                   have hbin : b ∈ ({a, ya} : (Finset (Fin 13))) := h.symm ▸ mim (mss _)
                   rcases mimp hbin with h' | h'; exact hab h'.symm; exact hya_nb (msmp h').symm
                 exact mk_tight c_ab c_oth hpair hne_ab b hub hLub hdj_ub0 ya yb (mme hya') hyb1 (memp hya').1 hne_ya_ub hne_yb_ub
               ·
                 have hUa_oth_le1 : (Ua1 c_oth).card <= 1 := by
                   by_cases hm : yb ∈ Ua1 c_oth
                   · have h0 : ((Ua1 c_oth).erase yb).card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hya_ex)
                     rw [ceom hm] at h0; omega
                   · have h0 : ((Ua1 c_oth).erase yb).card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hya_ex)
                     rw [eenm hm] at h0; omega
                 have hUa_ab_ge2 : 2 <= (Ua1 c_ab).card := by
                   have hpair_eq : Ua1 c_ab ∪ Ua1 c_oth = Ua1 c1 ∪ Ua1 c2 := by
                     have h1 : c_ab = c1 /\ c_oth = c2 \/ c_ab = c2 /\ c_oth = c1 := by
                       have hm1 : c_ab ∈ ({c1, c2} : Finset (Fin 7)) := hCa_pair ▸ hpair ▸ mis _ _
                       have hm2 : c_oth ∈ ({c1, c2} : Finset (Fin 7)) := hCa_pair ▸ hpair ▸ mim (mss _)
                       rcases mimp hm1 with rfl | h1' <;> rcases mimp hm2 with rfl | h2'
                       · exact absurd rfl hne_ab
                       · exact Or.inl ⟨rfl, msmp h2'⟩
                       · exact Or.inr ⟨msmp h1', rfl⟩
                       · exact absurd ((msmp h1').trans (msmp h2').symm) hne_ab
                     rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; rfl; exact union_comm _ _
                   have h1 := cul (Ua1 c_ab) (Ua1 c_oth); rw [hpair_eq] at h1; omega
                 have hcab_b : c_ab ∈ Cb := hCa_eq_Cb ▸ (hpair ▸ mis _ _)
                 have hUb_ab_pos : 1 <= ((U b c_ab).erase a).card := by
                   have h2 := hb2 c_ab hcab_b; have huc := hU_card b c_ab (by omega)
                   by_cases hm : a ∈ U b c_ab; rw [ceom hm]; omega; rw [eenm hm]; omega
                 obtain ⟨yb', hyb'⟩ := cp_p hUb_ab_pos
                 by_cases hyb'_eq_u : yb' = u
                 · obtain ⟨ya', hya'⟩ := cp_p (by
                     by_cases hm : u ∈ Ua1 c_ab; rw [ceom hm]; omega; rw [eenm hm]; omega : 0 < ((Ua1 c_ab).erase u).card)
                   have hya'_nu : ya' ≠ u := (memp hya').1
                   have hne_ya'_ua : ({a, ya'} : (Finset (Fin 13))) ≠ {u, a} := fun h => by
                     have huin : u ∈ ({a, ya'} : (Finset (Fin 13))) := h.symm ▸ mis _ _
                     rcases mimp huin with h' | h'; exact hua h'; exact hya'_nu (msmp h').symm
                   have hne_yb'_ua : ({b, yb'} : (Finset (Fin 13))) ≠ {u, a} := fun h => by
                     have hain : a ∈ ({b, yb'} : (Finset (Fin 13))) := h.symm ▸ mim (mss _)
                     rcases mimp hain with h' | h'; exact hab h'; exact (memp hyb').1 (msmp h').symm
                   exact mk_tight c_oth c_ab (by rw [pair_comm]; exact hpair) hne_ab.symm a hua hLua hdj_ua ya' yb'
                     (mme hya') hyb' (by rw [hyb'_eq_u]; exact hya'_nu) hne_ya'_ua hne_yb'_ua
                 ·
                   obtain ⟨ya', hya'⟩ := cp_p (by
                     by_cases hm : yb' ∈ Ua1 c_ab; rw [ceom hm]; omega; rw [eenm hm]; omega : 0 < ((Ua1 c_ab).erase yb').card)
                   have hya'_nb : ya' ≠ b := (memp (mme hya')).1
                   have hne_ya'_ub : ({a, ya'} : (Finset (Fin 13))) ≠ {u, b} := fun h => by
                     have hbin : b ∈ ({a, ya'} : (Finset (Fin 13))) := h.symm ▸ mim (mss _)
                     rcases mimp hbin with h' | h'; exact hab h'.symm; exact hya'_nb (msmp h').symm
                   have hne_yb'_ub : ({b, yb'} : (Finset (Fin 13))) ≠ {u, b} := fun h => by
                     have huin : u ∈ ({b, yb'} : (Finset (Fin 13))) := h.symm ▸ mis _ _
                     rcases mimp huin with h' | h'; exact hub h'; exact hyb'_eq_u (msmp h').symm
                   exact mk_tight c_oth c_ab (by rw [pair_comm]; exact hpair) hne_ab.symm b hub hLub hdj_ub0 ya' yb'
                     (mme hya') hyb' (memp hya').1 hne_ya'_ub hne_yb'_ub
             obtain ⟨z, hz⟩ := cp_p (by omega : 0 < (Ub2 c1 ∪ Ub2 c2).card)
             rcases mump hz with h1 | h2
             · exact solve_tight_dir c2 c1 (by rw [pair_comm]; exact hCa_pair.symm) hc12.symm ⟨z, h1⟩
             · exact solve_tight_dir c1 c2 hCa_pair.symm hc12 ⟨z, h2⟩
           · obtain ⟨Nb, h1, h2, h3, h4, h5, h6, h7, hno_ua, _⟩ :=
               match_two_with_forbid e (R.erase c0) (fun c hc => hRm2 c (mme hc))
                 hua hub hab hda7 hdb7 Ca Cb hCa_sub hCb_sub ha2 hb2
                 (by rcases habT with haT | ⟨hbT, _⟩
                     · exact Or.inl ⟨by have := hCa_T haT; omega, hCb_deg⟩
                     · exact Or.inr ⟨by omega, hCb_T hbT⟩)
                 (fun _ h2' => hda8_of_2 h2')
                 (fun hLab hdb7' hinter2 h2' => by
                   have hCb2 : 2 <= Cb.card := hinter2.trans (clc inter_subset_right)
                   rcases habT with haT | ⟨hbT, _⟩
                   · have hne2 : Ca.card ≠ 2 := fun h2eq => htight ⟨hLab, hdb7', hinter2, h2eq⟩
                     have := hCa_T haT; omega
                   · have := hCb_T hbT; omega)
             obtain ⟨Nb', h1', h2', h3', h4', h5', hsub, hmem0, _⟩ :=
               add_peel_edge e R Nb h1 h2 h3 h4 (fun c hcR => h5 c (fun h => hcR (mme h)))
                 hc0R (h5 c0 (nmer _ _)) hua hLua hdj_ua hno_ua
             refine ⟨Nb', h1', h2', h3', h4', h5', fun c hcR v hvA => ?_⟩
             have hvP : v ∈ ({u, a, b} : (Finset (Fin 13))) := hEq' ▸ (hPR ▸ mbur ⟨c, hcR, hvA⟩)
             rcases mimp hvP with hvu | hv'
             · rw [hvu] at hvA ⊢
               have hcu' : c ∈ Cu := mfr ⟨hcR, hvA⟩; rw [hCu_eq, mem_singleton] at hcu'; subst hcu'
               exact ⟨{u, a}, hmem0, mis _ _⟩
             · rcases mimp hv' with hva | hv''
               · rw [hva] at hvA ⊢; obtain ⟨z, hz, haz⟩ := h6 c (mfr ⟨hcR, hvA⟩); exact ⟨z, hsub c hz, haz⟩
               · rw [msmp hv''] at hvA ⊢
                 obtain ⟨z, hz, hbz⟩ := h7 c (mfr ⟨hcR, hvA⟩); exact ⟨z, hsub c hz, hbz⟩
         obtain ⟨z0, hz0_U⟩ := cp_p hUu0_pos
         rcases hUsub_xy z0 hz0_U with hz0x | hz0y
         · rw [hz0x] at hz0_U
           by_cases hxT : x ∈ T
           · exact solve_b1b x y hux huy hxy hEq hz0_U (Or.inl hxT) hx2 hy2 hx0 hyn0
           · have hyT : y ∈ T := hxyT.resolve_left hxT
             by_cases hyU : y ∈ U u c0
             · exact solve_b1b y x huy hux hxy.symm (by rw [pair_comm]; exact hEq)
                 hyU (Or.inl hyT) hy2 hx2 hyn0 hx0
             · exact solve_b1b x y hux huy hxy hEq hz0_U (Or.inr ⟨hyT, hyU⟩) hx2 hy2 hx0 hyn0
         · rw [hz0y] at hz0_U
           by_cases hyT : y ∈ T
           · exact solve_b1b y x huy hux hxy.symm (by rw [pair_comm]; exact hEq)
               hz0_U (Or.inl hyT) hy2 hx2 hyn0 hx0
           · have hxT : x ∈ T := hxyT.resolve_right hyT
             by_cases hxU : x ∈ U u c0
             · exact solve_b1b x y hux huy hxy hEq hxU (Or.inl hxT) hx2 hy2 hx0 hyn0
             · exact solve_b1b y x huy hux hxy.symm (by rw [pair_comm]; exact hEq)
                 hz0_U (Or.inr ⟨hxT, hxU⟩) hy2 hx2 hyn0 hx0
 by_cases hqc0 : q ∈ A c0
 · have hpc0 : p ∉ A c0 := fun hp0 => by
     have hsub : ({u, p, q} : (Finset (Fin 13))) ⊆ A c0 :=
       isub huA0 (isub hp0 (ssir hqc0))
     have h3 := clc hsub
     rw [cinm (by simp only [mem_insert, mem_singleton, hup, huq, or_self, not_false_eq_true]), cpair hpq] at h3
     have := hAcap2 c0 hc0R; omega
   exact solve_dir q p huq hup hpq.symm (by rw [pair_comm])
     hp_or_q_T.symm hq2 hp2 hpc0
 · exact solve_dir p q hup huq hpq rfl hp_or_q_T hp2 hq2 hqc0
private lemma branchB_no_edge_in_ScL (e : P3Env) {cL : Fin 7} (hcLw : e.w cL <= 4)
   {x y : Fin 13} (hxy : x ≠ y) (hxS : x ∈ e.S cL) (hyS : y ∈ e.S cL) :
   ({x, y} : (Finset (Fin 13))) ∉ e.L := by
 intro hLxy
 rw [e.hS_def cL] at hxS hyS
 obtain ⟨bx, hbx, hx_in⟩ := mbup hxS
 obtain ⟨by_, hby, hy_in⟩ := mbup hyS
 have hbx_eq_by : bx = by_ := by
   by_contra hne
   have hdj : Disjoint bx.1 by_.1 := by
     by_contra hnd; rw [Finset.not_disjoint_iff] at hnd
     obtain ⟨v, hv1, hv2⟩ := hnd
     exact e.hc3 bx by_ hne ⟨v, minr ⟨hv1, hv2⟩⟩ ((mfp hbx).2.trans (mfp hby).2.symm)
   have hsub : bx.1 ∪ by_.1 ⊆ e.S cL := by
     rw [e.hS_def cL]
     exact usub (sbum (fun A : ↑e.L3 => A.1) hbx) (sbum (fun A : ↑e.L3 => A.1) hby)
   have h1 := clc hsub; rw [cuod hdj, ← e.hw_def cL] at h1
   have hbx_f : bx.1 ∈ e.L.filter fun b => 3 <= b.card := by rw [← e.hL3_def]; exact bx.2
   have hby_f : by_.1 ∈ e.L.filter fun b => 3 <= b.card := by rw [← e.hL3_def]; exact by_.2
   have hbx3 : 3 <= bx.1.card := (mfp hbx_f).2
   have hby3 : 3 <= by_.1.card := (mfp hby_f).2
   omega
 subst hbx_eq_by
 have hbx_f : bx.1 ∈ e.L.filter fun b => 3 <= b.card := by rw [← e.hL3_def]; exact bx.2
 have hbxL : bx.1 ∈ e.L := (mfp hbx_f).1
 have hbx3 : 3 <= bx.1.card := (mfp hbx_f).2
 have hne_pair : ({x, y} : (Finset (Fin 13))) ≠ bx.1 := fun h => by
   have := cpair hxy; rw [h] at this; omega
 have hsub_int : ({x, y} : (Finset (Fin 13))) ⊆ ({x, y} : (Finset (Fin 13))) ∩ bx.1 :=
   subset_inter Subset.rfl (isub hx_in (ssir hy_in))
 have h2 := clc hsub_int; rw [cpair hxy] at h2
 have hle1 := e.hlin {x, y} hLxy bx.1 hbxL hne_pair; omega
end E19H2H1P3BranchB
open E19H2H1P3 E19H2H1P3Close E19H2H1P3Main E19H2H1P3Final E19H2H1P3BranchB

private lemma hw12_le1_of_hlg1 (w : Fin 7 -> ℕ)
    (hsum : ∑ c : Fin 7, w c <= 44) (hw3 : ∀ c, 3 <= w c)
    (hlg : (univ.filter fun c : Fin 7 => w c <= 4).card <= 1) :
    (univ.filter fun c : Fin 7 => 12 <= w c).card <= 1 := by
  by_contra hgt
  let B12 := univ.filter fun c : Fin 7 => 12 <= w c
  let Lg := univ.filter fun c : Fin 7 => w c <= 4
  let Mid := (univ \ B12) \ Lg
  have hdj1 : Disjoint B12 Lg := dlp fun c h1 h2 => by have := (mfp h1).2; have := (mfp h2).2; omega
  have hdj2 : Disjoint (B12 ∪ Lg) Mid := dlp fun c h1 h2 => by
    have h2' := msdp h2; have h2'' := msdp h2'.1
    rcases mump h1 with h | h; exact h2''.2 h; exact h2'.2 h
  have hu : (B12 ∪ Lg) ∪ Mid = univ := by
    ext c; simp only [B12, Lg, Mid, mem_union, mem_sdiff, mem_univ, mem_filter, true_and, iff_true]
    by_cases h1 : 12 <= w c; exact Or.inl (Or.inl h1)
    by_cases h2 : w c <= 4; exact Or.inl (Or.inr h2)
    exact Or.inr ⟨h1, h2⟩
  have hcu : B12.card + Lg.card + Mid.card = 7 := by
    have h1 := cuod hdj2; rw [hu, cuniv, cfin, cuod hdj1] at h1; omega
  have hs_u : ∑ c ∈ B12, w c + ∑ c ∈ Lg, w c + ∑ c ∈ Mid, w c <= 44 := by
    have h1 := Finset.sum_union (f := w) hdj2; rw [hu, Finset.sum_union (f := w) hdj1] at h1; omega
  have hs1 : 12 * B12.card <= ∑ c ∈ B12, w c := by
    have := sls (s := B12) (f := fun _ => 12) (g := w) fun c hc => (mfp hc).2
    simpa [Finset.sum_const, smul_eq_mul, mul_comm] using this
  have hs2 : 3 * Lg.card <= ∑ c ∈ Lg, w c := by
    have := sls (s := Lg) (f := fun _ => 3) (g := w) fun c _ => hw3 c
    simpa [Finset.sum_const, smul_eq_mul, mul_comm] using this
  have hs3 : 5 * Mid.card <= ∑ c ∈ Mid, w c := by
    have := sls (s := Mid) (f := fun _ => 5) (g := w) fun c hc => by
      have h' := msdp hc; have : ¬ w c <= 4 := fun h => h'.2 (mfr ⟨mem_univ c, h⟩); omega
    simpa [Finset.sum_const, smul_eq_mul, mul_comm] using this
  change ¬ B12.card <= 1 at hgt; change Lg.card <= 1 at hlg; omega

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))) (S : Fin 7 → Finset (Fin 13)) (cL : Fin 7) (s : Fin 13) (T : Finset (Fin 13)) (A : Fin 7 → Finset (Fin 13)) (v0 v1 v2 : Fin 13),
  let E2 := L.filter fun e => e.card = 2
  let d2 := fun v => (E2.filter (v ∈ ·)).card
  let P := univ.filter (7 ≤ d2 ·)
  let R := univ.erase cL
  let av := fun v c => (E2.filter fun e => v ∈ e ∧ Disjoint e (S c)).card
  let cap := fun c => if c = cL then 3 else 2
  let N2 := fun v => (E2.filter (v ∈ ·)).biUnion (·.erase v)
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (S cL).card ≤ 4 → (∀ c ≠ cL, 6 ≤ (S c).card ∧ (S c).card ≤ 8) →
  (∀ v ca cb, ca ≠ cb → d2 v - ((if ca = cL then 1 else 2) * (if cb = cL then 1 else 2)) ≤ (N2 v \ S ca ∪ N2 v \ S cb).card) →
  T ⊆ P → s ∈ T → ((T = {s} ∧ ∀ v ∈ P, d2 v = 9) ∨ ∃ y ∈ P, s ≠ y ∧ T = {s, y}) →
  (∀ c, A c ⊆ P) → (∀ c, ∀ v ∈ A c, 1 ≤ av v c) →
  (∀ v ∈ P, (univ.filter (v ∈ A ·)).card = if v ∈ T then d2 v - 6 else d2 v - 5) →
  (∀ c, (A c).card ≤ cap c) →
  (∀ v ∈ P, ∀ j1 j2, j1 ≠ j2 → v ∈ A j1 → 1 ≤ av v j2 → v ∉ A j2 → (A j2).card + 1 ≤ cap j2 →
    (A j1).card + 100 * av v j2 ≤ (A j2).card + 1 + 100 * av v j1) →
  v0 ≠ v1 → v0 ≠ v2 → v1 ≠ v2 → P = {v0, v1, v2} → R.biUnion A = {v0, v1, v2} →
  (∀ w ∈ ({v0, v1, v2} : Finset (Fin 13)), 2 ≤ (R.filter (w ∈ A ·)).card) →
  (∀ c ≠ cL, ∀ w ∈ A c, av w c = 1 → d2 w ≤ 8 ∧ (R.filter (w ∈ A ·)).card ≤ 2 ∧ (d2 w = 8 → w ∉ S cL ∧ w ∈ A cL) ∧ (if w ∈ S cL then 5 else 4) - (R.filter (w ∈ A ·)).card ≤ (R.filter fun k => w ∉ A k ∧ (A k).card = 2).card) →
  (∃ c1 ∈ R, v0 ∈ A c1 ∧ av v0 c1 = 1) →
  ∃ N : Fin 7 → Finset (Finset (Fin 13)),
    (∀ c, N c ⊆ E2) ∧ (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ c, ∀ z ∈ N c, Disjoint z (S c)) ∧ (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂)) ∧
    (∀ c, c ∉ R → N c = ∅) ∧ (∀ c ∈ R, ∀ w ∈ A c, ∃ z ∈ N c, w ∈ z)

def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))) (S : Fin 7 → Finset (Fin 13)) (cL : Fin 7) (s : Fin 13) (T : Finset (Fin 13)) (A : Fin 7 → Finset (Fin 13)) (v0 v1 v2 : Fin 13),
  let E2 := L.filter fun e => e.card = 2
  let d2 := fun v => (E2.filter (v ∈ ·)).card
  let P := univ.filter (7 ≤ d2 ·)
  let R := univ.erase cL
  let av := fun v c => (E2.filter fun e => v ∈ e ∧ Disjoint e (S c)).card
  let cap := fun c => if c = cL then 3 else 2
  let N2 := fun v => (E2.filter (v ∈ ·)).biUnion (·.erase v)
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (S cL).card ≤ 4 → (∀ c ≠ cL, 6 ≤ (S c).card ∧ (S c).card ≤ 8) →
  (∀ v ca cb, ca ≠ cb → d2 v - ((if ca = cL then 1 else 2) * (if cb = cL then 1 else 2)) ≤ (N2 v \ S ca ∪ N2 v \ S cb).card) →
  T ⊆ P → s ∈ T → ((T = {s} ∧ ∀ v ∈ P, d2 v = 9) ∨ ∃ y ∈ P, s ≠ y ∧ T = {s, y}) →
  (∀ c, A c ⊆ P) → (∀ c, ∀ v ∈ A c, 1 ≤ av v c) →
  (∀ v ∈ P, (univ.filter (v ∈ A ·)).card = if v ∈ T then d2 v - 6 else d2 v - 5) →
  (∀ c, (A c).card ≤ cap c) →
  (∀ v ∈ P, ∀ j1 j2, j1 ≠ j2 → v ∈ A j1 → 1 ≤ av v j2 → v ∉ A j2 → (A j2).card + 1 ≤ cap j2 →
    (A j1).card + 100 * av v j2 ≤ (A j2).card + 1 + 100 * av v j1) →
  v0 ≠ v1 → v0 ≠ v2 → v1 ≠ v2 → P = {v0, v1, v2} → R.biUnion A = {v0, v1, v2} →
  (∀ w ∈ ({v0, v1, v2} : Finset (Fin 13)), 2 ≤ (R.filter (w ∈ A ·)).card) →
  (∀ u w, u ≠ w → u ∈ S cL → w ∈ S cL → ({u, w} : Finset (Fin 13)) ∉ L) →
  (∀ w ∈ ({v0, v1, v2} : Finset (Fin 13)), ∀ c ∈ R.filter (w ∈ A ·), 2 ≤ av w c) →
  (({v0, v1} : Finset (Fin 13)) ∉ L ∨ ({v0, v2} : Finset (Fin 13)) ∉ L ∨ ({v1, v2} : Finset (Fin 13)) ∉ L) →
  ∃ N : Fin 7 → Finset (Finset (Fin 13)),
    (∀ c, N c ⊆ E2) ∧ (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ c, ∀ z ∈ N c, Disjoint z (S c)) ∧ (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂)) ∧
    (∀ c, c ∉ R → N c = ∅) ∧ (∀ c ∈ R, ∀ w ∈ A c, ∃ z ∈ N c, w ∈ z)

def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))) (S : Fin 7 → Finset (Fin 13)) (cL : Fin 7) (s : Fin 13) (T : Finset (Fin 13)) (A : Fin 7 → Finset (Fin 13)) (v0 v1 v2 : Fin 13),
  let E2 := L.filter fun e => e.card = 2
  let d2 := fun v => (E2.filter (v ∈ ·)).card
  let P := univ.filter (7 ≤ d2 ·)
  let R := univ.erase cL
  let av := fun v c => (E2.filter fun e => v ∈ e ∧ Disjoint e (S c)).card
  let cap := fun c => if c = cL then 3 else 2
  let N2 := fun v => (E2.filter (v ∈ ·)).biUnion (·.erase v)
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (S cL).card ≤ 4 → (∀ c ≠ cL, 6 ≤ (S c).card ∧ (S c).card ≤ 8) →
  (∀ v ca cb, ca ≠ cb → d2 v - ((if ca = cL then 1 else 2) * (if cb = cL then 1 else 2)) ≤ (N2 v \ S ca ∪ N2 v \ S cb).card) →
  T ⊆ P → s ∈ T → ((T = {s} ∧ ∀ v ∈ P, d2 v = 9) ∨ ∃ y ∈ P, s ≠ y ∧ T = {s, y}) →
  (∀ c, A c ⊆ P) → (∀ c, ∀ v ∈ A c, 1 ≤ av v c) →
  (∀ v ∈ P, (univ.filter (v ∈ A ·)).card = if v ∈ T then d2 v - 6 else d2 v - 5) →
  (∀ c, (A c).card ≤ cap c) →
  (∀ v ∈ P, ∀ j1 j2, j1 ≠ j2 → v ∈ A j1 → 1 ≤ av v j2 → v ∉ A j2 → (A j2).card + 1 ≤ cap j2 →
    (A j1).card + 100 * av v j2 ≤ (A j2).card + 1 + 100 * av v j1) →
  v0 ≠ v1 → v0 ≠ v2 → v1 ≠ v2 → P = {v0, v1, v2} → R.biUnion A = {v0, v1, v2} →
  (∀ w ∈ ({v0, v1, v2} : Finset (Fin 13)), 2 ≤ (R.filter (w ∈ A ·)).card) →
  (∀ u w, u ≠ w → u ∈ S cL → w ∈ S cL → ({u, w} : Finset (Fin 13)) ∉ L) →
  (∀ w ∈ ({v0, v1, v2} : Finset (Fin 13)), ∀ c ∈ R.filter (w ∈ A ·), 2 ≤ av w c) →
  (({v0, v1} : Finset (Fin 13)) ∈ L ∧ ({v0, v2} : Finset (Fin 13)) ∈ L ∧ ({v1, v2} : Finset (Fin 13)) ∈ L) →
  ∃ N : Fin 7 → Finset (Finset (Fin 13)),
    (∀ c, N c ⊆ E2) ∧ (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ c, ∀ z ∈ N c, Disjoint z (S c)) ∧ (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂)) ∧
    (∀ c, c ∉ R → N c = ∅) ∧ (∀ c ∈ R, ∀ w ∈ A c, ∃ z ∈ N c, w ∈ z)

theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 L L3 hsize hlin hcov hMcore hL3lo hL3hi hLlo hLhi hW12 hb4 hn4 hno3 hno6 ⟨c3, hc3, hw2_inter, hLg1_le⟩ hQ10 hP3
  exfalso
  let d2 : Fin 13 -> ℕ := fun v => (L.filter fun e => e.card = 2 /\ v ∈ e).card
  let P : Finset (Fin 13) := univ.filter fun v : Fin 13 => 7 <= d2 v
  by_cases hPne : P.Nonempty
  · obtain ⟨s, hsP, hsmax⟩ := exists_max_image P d2 hPne
    have hs10 : ∀ v ∈ P, 10 <= d2 v -> v = s := fun v hvP hv10 => by
      have hs10' : 10 <= d2 s := hv10.trans (hsmax v hvP)
      by_contra hne
      have hsub : ({v, s} : Finset (Fin 13)) ⊆ univ.filter fun u : Fin 13 => 10 <= d2 u :=
        isub (mfr ⟨mem_univ v, hv10⟩) (ssir (mfr ⟨mem_univ s, hs10'⟩))
      have h2' := clc hsub; rw [cpair hne] at h2'; change (univ.filter fun u : Fin 13 => 10 <= d2 u).card <= 1 at hQ10; omega
    let S := fun c : Fin 7 => (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1
    let a := fun c : Fin 7 => (L3.attach.filter fun A => c3 A = c /\ A.1.card = 4).card
    let b := fun c : Fin 7 => (L3.attach.filter fun A => c3 A = c /\ A.1.card = 3).card
    have ⟨hw_eq, ha_le2, hsum_a, hsum_b, hw_ge3, hlight_one, hsolo⟩ :=
      c3_basic_props L L3 rfl hb4 hn4 hno3 hno6 c3 hc3
    have hn3_le : (L.filter fun x => x.card = 3).card <= 8 := by
      have hu : L3 = (L.filter fun x => x.card = 4) ∪ (L.filter fun x => x.card = 3) := by
        ext x; simp only [L3, mem_filter, mem_union]
        constructor
        · rintro ⟨hxL, hx3⟩; have := hb4 x hxL; by_cases h4 : x.card = 4; exact Or.inl ⟨hxL, h4⟩; exact Or.inr ⟨hxL, by omega⟩
        · rintro (⟨hxL, h4⟩ | ⟨hxL, h3⟩) <;> exact ⟨hxL, by omega⟩
      have hd : Disjoint (L.filter fun x => x.card = 4) (L.filter fun x => x.card = 3) :=
        dlp fun x h1' h2' => by have := (mfp h1').2; have := (mfp h2').2; omega
      have := cuod hd; rw [← hu, hn4] at this; omega
    have hsum_w : ∑ c : Fin 7, (S c).card <= 44 := by
      have h1' : ∑ c : Fin 7, (S c).card = 4 * ∑ c : Fin 7, a c + 3 * ∑ c : Fin 7, b c := by
        rw [Finset.sum_congr rfl fun c _ => hw_eq c, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      change ∑ c : Fin 7, a c = 5 at hsum_a
      change ∑ c : Fin 7, b c = (L.filter fun x => x.card = 3).card at hsum_b
      omega
    have hw12 : (univ.filter fun c : Fin 7 => 12 <= (S c).card).card <= 1 :=
      hw12_le1_of_hlg1 (fun c => (S c).card) hsum_w hw_ge3 hLg1_le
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
    obtain ⟨T, hTP, hsT, hT_spec⟩ := choose_T_p3 e hsmax
    have hT_close : T = {e.s} \/
        ∃ y2 ∈ e.P, e.s ≠ y2 /\ T = {e.s, y2} /\
          (e.d2 e.s = 7 \/ e.d2 y2 = 7 \/ (univ.filter fun u : Fin 13 => u ∉ e.P /\ e.d4 u = 0).card <= 1) := by
      rcases hT_spec with ⟨h1', _, _⟩ | ⟨y2, hy2, hne, h2', hcond, _⟩
      · exact Or.inl h1'
      · exact Or.inr ⟨y2, hy2, hne, h2', hcond⟩
    have hLg1_ge := lg_pos_of_p3 e
    change (univ.filter fun c : Fin 7 => e.w c <= 4).card <= 1 at hLg1_le
    have hLg1 : (univ.filter fun c : Fin 7 => e.w c <= 4).card = 1 := by omega
    obtain ⟨cL, hcLw, hrest⟩ := lg1_struct e hLg1
    obtain ⟨A, hAsub, hAav, hAdeg, hAcap, hAphi⟩ :=
      sched_branchB_lg1 e hLg1 T hTP hsT hT_spec
    refine close_of_sched_and_base e hMcore T hTP hsT hT_close A hAdeg fun R hstuck => ?_
    have hcL_notR : cL ∉ R := branchB_cL_not_mem_R e T hsT A hAsub hAav hAdeg R hstuck hcLw
    have hRsub : R ⊆ univ.erase cL := fun c hc => memr ⟨fun h => hcL_notR (h ▸ hc), mem_univ c⟩
    have hRm2 : ∀ c ∈ R, e.m c = 2 := fun c hc => (hrest c (fun h => hcL_notR (h ▸ hc))).1
    have hPR_sub : R.biUnion A ⊆ e.P := biUnion_subset.mpr fun c _ => hAsub c
    have hP3_le : e.P.card <= 3 := e.hP3
    have hPR_le3 : (R.biUnion A).card <= 3 := (clc hPR_sub).trans hP3_le
    rcases (by omega : (R.biUnion A).card = 0 \/ (R.biUnion A).card = 1 \/
        (R.biUnion A).card = 2 \/ (R.biUnion A).card = 3) with h0 | h1' | h2' | h3'
    · refine ⟨fun _ => ∅, fun _ => empty_subset _, fun _ _ h => absurd h (nme _),
        fun _ _ h => absurd h (nme _), fun _ _ _ => disjoint_empty_left _, fun _ _ => rfl, ?_⟩
      intro c hcR v hv
      have : v ∈ R.biUnion A := mbur ⟨c, hcR, hv⟩
      rw [card_eq_zero.mp h0] at this; exact absurd this (nme v)
    · obtain ⟨v0, hv0eq⟩ := ce1p h1'
      exact branchB_match_one e T A hAsub hAav hAdeg R hRm2 hv0eq
    · obtain ⟨p, q, hpq, hpqeq⟩ := ce2p h2'
      exact branchB_match_two e hLg1 T hTP hsT hT_spec A hAsub hAav hAdeg hAcap hAphi hcLw hrest R hcL_notR hpq hpqeq
    · have hPR_eq_P : R.biUnion A = e.P := eoscl hPR_sub (by omega)
      have hPRfull_sub : (univ.erase cL).biUnion A ⊆ e.P := biUnion_subset.mpr fun c _ => hAsub c
      have hPR_le_full : R.biUnion A ⊆ (univ.erase cL).biUnion A := biUnion_subset_biUnion_of_subset_left A hRsub
      have hfull_eq_P : (univ.erase cL).biUnion A = e.P := eoscl hPRfull_sub (by rw [← hPR_eq_P]; exact clc hPR_le_full)
      have hP3' : e.P.card = 3 := by rw [← hPR_eq_P]; exact h3'
      obtain ⟨v0, hv0P⟩ := cp_p (by omega : 0 < e.P.card)
      obtain ⟨v1, v2, h12, hP_er⟩ := ce2p (by rw [ceom hv0P, hP3'] : (e.P.erase v0).card = 2)
      have h01 : v0 ≠ v1 := fun h => nmer v0 e.P (by rw [hP_er, h]; exact mis _ _)
      have h02 : v0 ≠ v2 := fun h => nmer v0 e.P (by rw [hP_er, h]; exact mim (mss _))
      have hPeq : e.P = {v0, v1, v2} := by rw [← insert_erase hv0P, hP_er]
      have hfull_eq : (univ.erase cL).biUnion A = {v0, v1, v2} := hfull_eq_P.trans hPeq
      have hE2_eq : ∀ v : Fin 13, (L.filter fun x => x.card = 2).filter (v ∈ ·) = L.filter fun x => x.card = 2 /\ v ∈ x := fun v => by
        ext x; simp only [mem_filter, and_assoc]
      have hE2_av : ∀ v c, (L.filter fun x => x.card = 2).filter (fun x => v ∈ x /\ Disjoint x (S c)) = (L.filter fun x => x.card = 2 /\ v ∈ x).filter fun x => Disjoint x (S c) := fun v c => by
        ext x; simp only [mem_filter, and_assoc]
      have hd2_eq : ∀ v, ((L.filter fun x => x.card = 2).filter (v ∈ ·)).card = e.d2 v := fun v => by rw [hE2_eq v]; rfl
      have hav_eq : ∀ v c, ((L.filter fun x => x.card = 2).filter fun x => v ∈ x /\ Disjoint x (S c)).card = e.avail v c := fun v c => by rw [hE2_av v c]; rfl
      have hP_eq : univ.filter (fun v => 7 <= ((L.filter fun x => x.card = 2).filter (v ∈ ·)).card) = e.P := by
        ext v; simp only [mem_filter, hd2_eq, P3Env.P]
      have hcap_eq : ∀ c, (if c = cL then 3 else 2) = cap1 e c := fun c => by
        by_cases hc : c = cL
        · rw [hc, if_pos rfl]; dsimp only [cap1]; rw [if_pos hcLw]
        · rw [if_neg hc]; exact (hrest c hc).2.2.2.symm
      have hm_eq : ∀ c, (if c = cL then 1 else 2) = e.m c := fun c => by
        by_cases hc : c = cL
        · rw [hc, if_pos rfl]
          have h1c := e.hlight_one cL hcLw
          have hmeq : e.m cL = (e.L3.attach.filter fun X => e.c3 X = cL).card := by
            have hu : (e.L3.attach.filter fun X => e.c3 X = cL) =
                (e.L3.attach.filter fun X => e.c3 X = cL /\ X.1.card = 4) ∪
                (e.L3.attach.filter fun X => e.c3 X = cL /\ X.1.card = 3) := by
              ext X; simp only [mem_filter, mem_union, mem_attach, true_and]
              constructor
              · intro h; have h3 := (mfp X.2).2; have h4 := e.hb4 X.1 (mfp X.2).1
                by_cases hc4 : X.1.card = 4; exact Or.inl ⟨h, hc4⟩; exact Or.inr ⟨h, by omega⟩
              · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            have hdj : Disjoint (e.L3.attach.filter fun X => e.c3 X = cL /\ X.1.card = 4)
                (e.L3.attach.filter fun X => e.c3 X = cL /\ X.1.card = 3) :=
              dlp fun X h1' h2' => by have := (mfp h1').2.2; have := (mfp h2').2.2; omega
            have := cuod hdj; rw [← hu] at this; change e.a cL + e.b cL = _; rw [e.ha_def, e.hb_def]; omega
          omega
        · rw [if_neg hc]; exact (hrest c hc).1.symm
      have hpair_pure : ∀ v ca cb, ca ≠ cb ->
          ((L.filter fun x => x.card = 2).filter (v ∈ ·)).card - ((if ca = cL then 1 else 2) * (if cb = cL then 1 else 2)) <=
            (((L.filter fun x => x.card = 2).filter (v ∈ ·)).biUnion (·.erase v) \ S ca ∪
             ((L.filter fun x => x.card = 2).filter (v ∈ ·)).biUnion (·.erase v) \ S cb).card := fun v ca cb hne => by
        rw [hd2_eq v, hm_eq ca, hm_eq cb, hE2_eq v]; exact p3_union_pair e v ca cb hne
      have hT_pure : (T = {s} /\ ∀ v ∈ univ.filter (fun v => 7 <= ((L.filter fun x => x.card = 2).filter (v ∈ ·)).card), ((L.filter fun x => x.card = 2).filter (v ∈ ·)).card = 9) \/
          ∃ y ∈ univ.filter (fun v => 7 <= ((L.filter fun x => x.card = 2).filter (v ∈ ·)).card), s ≠ y /\ T = {s, y} := by
        rw [hP_eq]
        rcases hT_spec with ⟨h1', _, hall9⟩ | ⟨y, hy, hne, h2', _, _⟩
        · exact Or.inl ⟨h1', fun v hv => by rw [hd2_eq v]; exact hall9 hP3' v hv⟩
        · exact Or.inr ⟨y, hy, hne, h2'⟩
      suffices hbase : ∃ Nb : Fin 7 -> Finset (Finset (Fin 13)),
          (∀ c, Nb c ⊆ L.filter fun z => z.card = 2) /\
          (∀ c, ∀ e₁ ∈ Nb c, ∀ e₂ ∈ Nb c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
          (∀ c, ∀ z ∈ Nb c, Disjoint z (S c)) /\
          (∀ c₁ c₂, c₁ ≠ c₂ -> Disjoint (Nb c₁) (Nb c₂)) /\
          (∀ c, c ∉ (univ.erase cL) -> Nb c = ∅) /\
          (∀ c ∈ (univ.erase cL), ∀ w ∈ A c, ∃ z ∈ Nb c, w ∈ z) by
        obtain ⟨Nb, b1, b2, b3, b4, _, b6⟩ := hbase
        refine ⟨fun c => if c ∈ R then Nb c else ∅, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro c; dsimp only; split_ifs; exact b1 c; exact empty_subset _
        · intro c e1 h1e e2 h2e hne; dsimp only at h1e h2e; split_ifs at h1e h2e; exact b2 c e1 h1e e2 h2e hne; exact absurd h1e (nme _)
        · intro c z hz; dsimp only at hz; split_ifs at hz; exact b3 c z hz; exact absurd hz (nme _)
        · intro c1 c2 hne; dsimp only; split_ifs; exact b4 c1 c2 hne; exact disjoint_empty_right _; exact disjoint_empty_left _; exact disjoint_empty_left _
        · intro c hc; dsimp only; rw [if_neg hc]
        · intro c hc w hw; dsimp only; rw [if_pos hc]; exact b6 c (hRsub hc) w hw
      have hpos_full : ∀ w ∈ ({v0, v1, v2} : Finset (Fin 13)), 1 <= ((univ.erase cL).filter fun c => w ∈ A c).card := fun w hw => by
        obtain ⟨c, hc, hwc⟩ := mbup (hfull_eq.symm ▸ hw)
        exact cp_r ⟨c, mfr ⟨hc, hwc⟩⟩
      by_cases hdeg2 : ∀ w ∈ ({v0, v1, v2} : Finset (Fin 13)), 2 <= ((univ.erase cL).filter fun c => w ∈ A c).card
      · by_cases hav2 : ∀ w ∈ ({v0, v1, v2} : Finset (Fin 13)), ∀ c ∈ (univ.erase cL).filter fun c => w ∈ A c, 2 <= e.avail w c
        · have hnoScL : ∀ u w, u ≠ w -> u ∈ S cL -> w ∈ S cL -> ({u, w} : Finset (Fin 13)) ∉ L :=
            fun u w hne hu hw hL => branchB_no_edge_in_ScL e hcLw hne hu hw hL
          by_cases htri : ({v0, v1} : Finset (Fin 13)) ∈ L /\ ({v0, v2} : Finset (Fin 13)) ∈ L /\ ({v1, v2} : Finset (Fin 13)) ∈ L
          · exact h3 L S cL s T A v0 v1 v2 hlin hcLw (fun c hc => ⟨(hrest c hc).2.1, (hrest c hc).2.2.1⟩) hpair_pure
              (by dsimp only; rw [hP_eq]; exact hTP) hsT hT_pure
              (fun c => by dsimp only; rw [hP_eq]; exact hAsub c) (fun c v hv => by dsimp only; rw [hav_eq]; exact hAav c v hv)
              (fun v hv => by dsimp only at hv ⊢; rw [hP_eq] at hv; rw [hd2_eq v]; exact hAdeg v hv)
              (fun c => by dsimp only; rw [hcap_eq c]; exact hAcap c)
              (fun v hv j1 j2 hne hv1 hv2 hnj2 hcap2 => by dsimp only at hv hv2 hcap2 ⊢; rw [hP_eq] at hv; rw [hav_eq] at hv2 ⊢; rw [hav_eq]; rw [hcap_eq] at hcap2; exact hAphi v hv j1 j2 hne hv1 hv2 hnj2 hcap2)
              h01 h02 h12 (by dsimp only; rw [hP_eq]; exact hPeq) hfull_eq hdeg2 hnoScL
              (fun w hw c hc => by dsimp only; rw [hav_eq]; exact hav2 w hw c hc) htri
          · have hntri : ({v0, v1} : Finset (Fin 13)) ∉ L \/ ({v0, v2} : Finset (Fin 13)) ∉ L \/ ({v1, v2} : Finset (Fin 13)) ∉ L := by
              by_cases a1 : ({v0, v1} : Finset (Fin 13)) ∈ L
              · by_cases a2 : ({v0, v2} : Finset (Fin 13)) ∈ L
                · exact Or.inr (Or.inr fun a3 => htri ⟨a1, a2, a3⟩)
                · exact Or.inr (Or.inl a2)
              · exact Or.inl a1
            exact h2 L S cL s T A v0 v1 v2 hlin hcLw (fun c hc => ⟨(hrest c hc).2.1, (hrest c hc).2.2.1⟩) hpair_pure
              (by dsimp only; rw [hP_eq]; exact hTP) hsT hT_pure
              (fun c => by dsimp only; rw [hP_eq]; exact hAsub c) (fun c v hv => by dsimp only; rw [hav_eq]; exact hAav c v hv)
              (fun v hv => by dsimp only at hv ⊢; rw [hP_eq] at hv; rw [hd2_eq v]; exact hAdeg v hv)
              (fun c => by dsimp only; rw [hcap_eq c]; exact hAcap c)
              (fun v hv j1 j2 hne hv1 hv2 hnj2 hcap2 => by dsimp only at hv hv2 hcap2 ⊢; rw [hP_eq] at hv; rw [hav_eq] at hv2 ⊢; rw [hav_eq]; rw [hcap_eq] at hcap2; exact hAphi v hv j1 j2 hne hv1 hv2 hnj2 hcap2)
              h01 h02 h12 (by dsimp only; rw [hP_eq]; exact hPeq) hfull_eq hdeg2 hnoScL
              (fun w hw c hc => by dsimp only; rw [hav_eq]; exact hav2 w hw c hc) hntri
        · push Not at hav2
          obtain ⟨w, hw3, c1, hc1f, hlt⟩ := hav2
          have hc1R := (mfp hc1f).1; have hwA1 := (mfp hc1f).2
          have hav1 : e.avail w c1 = 1 := by have := hAav c1 w hwA1; omega
          have hav1_char_pure : ∀ c ≠ cL, ∀ u ∈ A c, ((L.filter fun x => x.card = 2).filter fun x => u ∈ x /\ Disjoint x (S c)).card = 1 ->
              ((L.filter fun x => x.card = 2).filter (u ∈ ·)).card <= 8 /\
              ((univ.erase cL).filter (u ∈ A ·)).card <= 2 /\
              (((L.filter fun x => x.card = 2).filter (u ∈ ·)).card = 8 -> u ∉ S cL /\ u ∈ A cL) /\
              (if u ∈ S cL then 5 else 4) - ((univ.erase cL).filter (u ∈ A ·)).card <= ((univ.erase cL).filter fun k => u ∉ A k /\ (A k).card = 2).card :=
            fun c hc u hu hav => by
              rw [hav_eq] at hav; rw [hd2_eq u]
              exact branchB_av1_char e hLg1 T A hAsub hAav hAdeg hAcap hAphi hcLw hrest hc hu hav
          rcases mimp hw3 with hw0 | hw'
          · rw [hw0] at hwA1 hav1
            exact h1 L S cL s T A v0 v1 v2 hlin hcLw (fun c hc => ⟨(hrest c hc).2.1, (hrest c hc).2.2.1⟩) hpair_pure
              (by dsimp only; rw [hP_eq]; exact hTP) hsT hT_pure
              (fun c => by dsimp only; rw [hP_eq]; exact hAsub c) (fun c v hv => by dsimp only; rw [hav_eq]; exact hAav c v hv)
              (fun v hv => by dsimp only at hv ⊢; rw [hP_eq] at hv; rw [hd2_eq v]; exact hAdeg v hv)
              (fun c => by dsimp only; rw [hcap_eq c]; exact hAcap c)
              (fun v hv j1 j2 hne hv1 hv2 hnj2 hcap2 => by dsimp only at hv hv2 hcap2 ⊢; rw [hP_eq] at hv; rw [hav_eq] at hv2 ⊢; rw [hav_eq]; rw [hcap_eq] at hcap2; exact hAphi v hv j1 j2 hne hv1 hv2 hnj2 hcap2)
              h01 h02 h12 (by dsimp only; rw [hP_eq]; exact hPeq) hfull_eq hdeg2 hav1_char_pure ⟨c1, hc1R, hwA1, by dsimp only; rw [hav_eq]; exact hav1⟩
          · rcases mimp hw' with hw1 | hw''
            · rw [hw1] at hwA1 hav1
              have hP' : e.P = {v1, v0, v2} := by
                rw [hPeq]; ext u; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩
              have hfull' : (univ.erase cL).biUnion A = {v1, v0, v2} := hfull_eq_P.trans hP'
              exact h1 L S cL s T A v1 v0 v2 hlin hcLw (fun c hc => ⟨(hrest c hc).2.1, (hrest c hc).2.2.1⟩) hpair_pure
                (by dsimp only; rw [hP_eq]; exact hTP) hsT hT_pure
                (fun c => by dsimp only; rw [hP_eq]; exact hAsub c) (fun c v hv => by dsimp only; rw [hav_eq]; exact hAav c v hv)
                (fun v hv => by dsimp only at hv ⊢; rw [hP_eq] at hv; rw [hd2_eq v]; exact hAdeg v hv)
                (fun c => by dsimp only; rw [hcap_eq c]; exact hAcap c)
                (fun v hv j1 j2 hne hv1 hv2 hnj2 hcap2 => by dsimp only at hv hv2 hcap2 ⊢; rw [hP_eq] at hv; rw [hav_eq] at hv2 ⊢; rw [hav_eq]; rw [hcap_eq] at hcap2; exact hAphi v hv j1 j2 hne hv1 hv2 hnj2 hcap2)
                h01.symm h12 h02 (by dsimp only; rw [hP_eq]; exact hP') hfull' (fun u hu => hdeg2 u (by rw [← hfull_eq, hfull']; exact hu)) hav1_char_pure ⟨c1, hc1R, hwA1, by dsimp only; rw [hav_eq]; exact hav1⟩
            · rw [msmp hw''] at hwA1 hav1
              have hP' : e.P = {v2, v0, v1} := by
                rw [hPeq]; ext u; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩
              have hfull' : (univ.erase cL).biUnion A = {v2, v0, v1} := hfull_eq_P.trans hP'
              exact h1 L S cL s T A v2 v0 v1 hlin hcLw (fun c hc => ⟨(hrest c hc).2.1, (hrest c hc).2.2.1⟩) hpair_pure
                (by dsimp only; rw [hP_eq]; exact hTP) hsT hT_pure
                (fun c => by dsimp only; rw [hP_eq]; exact hAsub c) (fun c v hv => by dsimp only; rw [hav_eq]; exact hAav c v hv)
                (fun v hv => by dsimp only at hv ⊢; rw [hP_eq] at hv; rw [hd2_eq v]; exact hAdeg v hv)
                (fun c => by dsimp only; rw [hcap_eq c]; exact hAcap c)
                (fun v hv j1 j2 hne hv1 hv2 hnj2 hcap2 => by dsimp only at hv hv2 hcap2 ⊢; rw [hP_eq] at hv; rw [hav_eq] at hv2 ⊢; rw [hav_eq]; rw [hcap_eq] at hcap2; exact hAphi v hv j1 j2 hne hv1 hv2 hnj2 hcap2)
                h02.symm h12.symm h01 (by dsimp only; rw [hP_eq]; exact hP') hfull' (fun u hu => hdeg2 u (by rw [← hfull_eq, hfull']; exact hu)) hav1_char_pure ⟨c1, hc1R, hwA1, by dsimp only; rw [hav_eq]; exact hav1⟩
      · push Not at hdeg2
        obtain ⟨u, hu3, hlt⟩ := hdeg2
        have hu1 : ((univ.erase cL).filter fun c => u ∈ A c).card = 1 := by have := hpos_full u hu3; omega
        rcases mimp hu3 with hu0 | hu'
        · rw [hu0] at hu1
          exact branchB_match_three_deg1 e hLg1 T hTP hsT hT_spec A hAsub hAav hAdeg hAcap hAphi hcLw hrest h01 h02 h12 hfull_eq hu1
        · rcases mimp hu' with hu1' | hu''
          · rw [hu1'] at hu1
            have hfull' : (univ.erase cL).biUnion A = {v1, v0, v2} := by
              rw [hfull_eq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩
            exact branchB_match_three_deg1 e hLg1 T hTP hsT hT_spec A hAsub hAav hAdeg hAcap hAphi hcLw hrest h01.symm h12 h02 hfull' hu1
          · rw [msmp hu''] at hu1
            have hfull' : (univ.erase cL).biUnion A = {v2, v0, v1} := by
              rw [hfull_eq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩
            exact branchB_match_three_deg1 e hLg1 T hTP hsT hT_spec A hAsub hAav hAdeg hAcap hAphi hcLw hrest h02.symm h12.symm h01 hfull' hu1
  · rw [not_nonempty_iff_eq_empty] at hPne
    refine close_P_empty L L3 rfl hsize hlin hcov hb4 hMcore c3 hc3 fun v => ?_
    by_contra hgt; change ¬ d2 v <= 6 at hgt; have hvP : v ∈ P := mfr ⟨mem_univ v, by omega⟩
    rw [hPne] at hvP; exact nme v hvP

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

end
