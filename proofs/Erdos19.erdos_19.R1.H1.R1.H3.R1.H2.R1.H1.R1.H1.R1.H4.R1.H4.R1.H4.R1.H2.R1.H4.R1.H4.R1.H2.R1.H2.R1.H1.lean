import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1

/-! Proof of H1: any n=13 linear space with n_4=7, max block size <= 4, |L_3| <= 12,
and |P| >= 3 admits a proper 7-coloring of its >= 3 blocks.
The proof classifies the 4-block configuration into 4 unique isomorphism types
(Case A, B, C0, C1) and applies a minimal non-list-colorable Hall obstruction lemma
paired with pure-Nat kernel-verified list-coloring checks. -/

namespace E19H44H2R1H1

open Finset

/- ## Part 1: Minimal Non-List-Colorable Hall Lemma -/

def HasListColor {α : Type*} (adj : α → α → Prop) (L : α → Finset (Fin 7))
    (S : Finset α) : Prop :=
  ∃ f : α → Fin 7, (∀ u ∈ S, f u ∈ L u) ∧
    (∀ u ∈ S, ∀ v ∈ S, adj u v → f u ≠ f v)

lemma minimal_non_list_colorable_hall {α : Type*} [DecidableEq α]
    (adj : α → α → Prop) (hirr : ∀ u, ¬ adj u u)
    (L : α → Finset (Fin 7)) (T : Finset α)
    (hno : ¬ HasListColor adj L T) :
    ∃ S ⊆ T, S.Nonempty ∧ ¬ HasListColor adj L S ∧ (S.biUnion L).card < S.card := by
  classical
  have hex : (T.powerset.filter fun S => ¬ HasListColor adj L S).Nonempty :=
    ⟨T, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hno⟩⟩
  obtain ⟨S, hSm, hSmin⟩ := exists_min_image _ Finset.card hex
  have hST : S ⊆ T := mem_powerset.mp (mem_filter.mp hSm).1
  have hSno : ¬ HasListColor adj L S := (mem_filter.mp hSm).2
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    exact hSno ⟨fun _ => 0, fun _ h => (notMem_empty _ (hemp ▸ h)).elim,
      fun _ h => (notMem_empty _ (hemp ▸ h)).elim⟩
  have hproper : ∀ S' ⊂ S, HasListColor adj L S' := by
    intro S' hss
    by_contra hno'
    have hmem : S' ∈ T.powerset.filter fun A => ¬ HasListColor adj L A :=
      mem_filter.mpr ⟨mem_powerset.mpr (hss.1.trans hST), hno'⟩
    have hle := hSmin S' hmem
    have hlt := card_lt_card hss
    omega
  refine ⟨S, hST, hSne, hSno, ?_⟩
  by_contra hge
  push Not at hge
  by_cases hHall : ∀ A ⊆ S, A.card ≤ (A.biUnion L).card
  · have hHall' : ∀ s : Finset ↥S, s.card ≤ (s.biUnion fun x => L x.1).card := fun s => by
      have h1 := hHall (s.image Subtype.val) (image_subset_iff.mpr fun x _ => x.2)
      rw [card_image_of_injective _ Subtype.val_injective] at h1
      have h2 : (s.image Subtype.val).biUnion L = s.biUnion fun x => L x.1 := by
        ext c; simp
      rwa [h2] at h1
    obtain ⟨g, hginj, hgmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
      (t := fun x : ↥S => L x.1)).mp hHall'
    refine hSno ⟨fun u => if h : u ∈ S then g ⟨u, h⟩ else 0, ?_, ?_⟩
    · intro u hu; simp only [dif_pos hu]; exact hgmem ⟨u, hu⟩
    · intro u hu v hv hadj
      simp only [dif_pos hu, dif_pos hv]
      intro heq
      have hsub : (⟨u, hu⟩ : ↥S) = ⟨v, hv⟩ := hginj heq
      have huv : u = v := congrArg Subtype.val hsub
      exact hirr v (huv ▸ hadj)
  · push Not at hHall
    obtain ⟨A0, hA0S, hA0lt⟩ := hHall
    have hA0ne : A0 ≠ S := fun h => by rw [h] at hA0lt; omega
    have hA0ss : A0 ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hA0S, hA0ne⟩
    have hexB : (S.powerset.filter fun B => B ⊂ S ∧ (B.biUnion L).card < B.card).Nonempty :=
      ⟨A0, mem_filter.mpr ⟨mem_powerset.mpr hA0S, hA0ss, hA0lt⟩⟩
    obtain ⟨S', hS'm, hS'max⟩ := exists_max_image _ Finset.card hexB
    have hS'ss : S' ⊂ S := (mem_filter.mp hS'm).2.1
    have hS'lt : (S'.biUnion L).card < S'.card := (mem_filter.mp hS'm).2.2
    let U' := S'.biUnion L
    let R := S \ S'
    let L' : α → Finset (Fin 7) := fun u => L u \ U'
    have hU'lt : U'.card < S'.card := hS'lt
    have hHallR : ∀ A : Finset ↥R, A.card ≤ (A.biUnion fun x => L' x.1).card := by
      intro A
      by_contra hlt
      push Not at hlt
      let A' := A.image Subtype.val
      have hA'R : A' ⊆ R := image_subset_iff.mpr fun x _ => x.2
      have hA'card : A'.card = A.card := card_image_of_injective _ Subtype.val_injective
      have hA'ne : A'.Nonempty := card_pos.mp (by omega)
      have hdisj : Disjoint S' A' := disjoint_left.mpr fun x hx1 hx2 => (mem_sdiff.mp (hA'R hx2)).2 hx1
      have hS'A'sub : S' ∪ A' ⊆ S := union_subset hS'ss.1 (hA'R.trans sdiff_subset)
      have hbiU : (S' ∪ A').biUnion L ⊆ U' ∪ (A.biUnion fun x => L' x.1) := by
        intro c hc
        obtain ⟨u, hu, hcu⟩ := mem_biUnion.mp hc
        rcases mem_union.mp hu with hu1 | hu2
        · exact mem_union_left _ (mem_biUnion.mpr ⟨u, hu1, hcu⟩)
        · by_cases hcU : c ∈ U'
          · exact mem_union_left _ hcU
          · obtain ⟨x, hxA, rfl⟩ := mem_image.mp hu2
            exact mem_union_right _ (mem_biUnion.mpr ⟨x, hxA, mem_sdiff.mpr ⟨hcu, hcU⟩⟩)
      have hcard_lt : ((S' ∪ A').biUnion L).card < (S' ∪ A').card := by
        have h1 := (card_le_card hbiU).trans (card_union_le _ _)
        have h2 := card_union_of_disjoint hdisj
        omega
      have hneS : S' ∪ A' ≠ S := fun h => by rw [h] at hcard_lt; omega
      have hmemB : S' ∪ A' ∈ S.powerset.filter fun B => B ⊂ S ∧ (B.biUnion L).card < B.card :=
        mem_filter.mpr ⟨mem_powerset.mpr hS'A'sub, Finset.ssubset_iff_subset_ne.mpr ⟨hS'A'sub, hneS⟩, hcard_lt⟩
      have hle := hS'max (S' ∪ A') hmemB
      have h2 := card_union_of_disjoint hdisj
      have hpos : 0 < A'.card := card_pos.mpr hA'ne
      omega
    obtain ⟨g, hginj, hgmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
      (t := fun x : ↥R => L' x.1)).mp hHallR
    obtain ⟨f, hf1, hf2⟩ := hproper S' hS'ss
    refine hSno ⟨fun u => if h : u ∈ S' then f u else if hR : u ∈ R then g ⟨u, hR⟩ else 0, ?_, ?_⟩
    · intro u hu
      by_cases h1 : u ∈ S'
      · simp only [dif_pos h1]; exact hf1 u h1
      · have hR : u ∈ R := mem_sdiff.mpr ⟨hu, h1⟩
        simp only [dif_neg h1, dif_pos hR]
        exact (mem_sdiff.mp (hgmem ⟨u, hR⟩)).1
    · intro u hu v hv hadj
      by_cases hu1 : u ∈ S' <;> by_cases hv1 : v ∈ S'
      · simp only [dif_pos hu1, dif_pos hv1]; exact hf2 u hu1 v hv1 hadj
      · have hvR : v ∈ R := mem_sdiff.mpr ⟨hv, hv1⟩
        simp only [dif_pos hu1, dif_neg hv1, dif_pos hvR]
        intro heq
        have hfu : f u ∈ U' := mem_biUnion.mpr ⟨u, hu1, hf1 u hu1⟩
        exact (mem_sdiff.mp (hgmem ⟨v, hvR⟩)).2 (heq ▸ hfu)
      · have huR : u ∈ R := mem_sdiff.mpr ⟨hu, hu1⟩
        simp only [dif_neg hu1, dif_pos huR, dif_pos hv1]
        intro heq
        have hfv : f v ∈ U' := mem_biUnion.mpr ⟨v, hv1, hf1 v hv1⟩
        exact (mem_sdiff.mp (hgmem ⟨u, huR⟩)).2 (heq.symm ▸ hfv)
      · have huR : u ∈ R := mem_sdiff.mpr ⟨hu, hu1⟩
        have hvR : v ∈ R := mem_sdiff.mpr ⟨hv, hv1⟩
        simp only [dif_neg hu1, dif_pos huR, dif_neg hv1, dif_pos hvR]
        intro heq
        have huv : u = v := congrArg Subtype.val (hginj heq)
        exact hirr v (huv ▸ hadj)

/- ## Part 2: Pure-`Nat` Kernel Decision Engine & Soundness -/

structure Entry where
  a : Nat
  b : Nat
  c : Nat
  cols : List Nat
  len : Nat
  deriving DecidableEq

def hit (x a b c : Nat) : Bool :=
  Nat.beq x a || Nat.beq x b || Nat.beq x c

def interCnt (p q : Entry) : Nat :=
  (if hit p.a q.a q.b q.c then 1 else 0) +
  (if hit p.b q.a q.b q.c then 1 else 0) +
  (if hit p.c q.a q.b q.c then 1 else 0)

def linOk (p q : Entry) : Bool := Nat.ble (interCnt p q) 1
def interOk (p q : Entry) : Bool := !(Nat.beq (interCnt p q) 0)

def allLin (p : Entry) : List Entry → Bool
  | [] => true
  | q :: qs => if linOk p q then allLin p qs else false

def colFree (p : Entry) (col : Nat) : List (Entry × Nat) → Bool
  | [] => true
  | (q, cq) :: rest => if Nat.beq col cq && interOk p q then false else colFree p col rest

def canColor : List Entry → List (Entry × Nat) → Bool
  | [], _ => true
  | p :: rest, ass =>
    p.cols.any fun col =>
      if colFree p col ass then canColor rest ((p, col) :: ass) else false

def checkSub : Nat → List Entry → List Entry → Bool
  | 0, acc, _ => canColor acc []
  | _ + 1, _, [] => true
  | k + 1, acc, p :: ps =>
    (if allLin p acc then checkSub k (p :: acc) ps else true) &&
    checkSub (k + 1) acc ps

def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if Nat.beq x y then true else memNat x ys

def subNat : List Nat → List Nat → Bool
  | [], _ => true
  | x :: xs, ys => if memNat x ys then subNat xs ys else false

def filterSub (u : List Nat) : List Entry → List Entry
  | [] => []
  | p :: ps => if subNat p.cols u then p :: filterSub u ps else filterSub u ps

def kSubsets : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => (kSubsets k xs).map (fun s => x :: s) ++ kSubsets (k + 1) xs

def checkR (r : Nat) (entries : List Entry) : Bool :=
  (kSubsets r [0, 1, 2, 3, 4, 5, 6]).all fun u =>
    checkSub (r + 1) [] (filterSub u entries)

def checkRC (r : Nat) (entries : List Entry) : Bool :=
  (kSubsets (r - 1) [0, 1, 2, 3, 4, 5]).all fun u =>
    checkSub (r + 1) [] (filterSub (6 :: u) entries)

def isExcC0 (p : Entry) : Bool :=
  (Nat.beq p.a 0 && Nat.beq p.b 9 && Nat.beq p.c 11) ||
  (Nat.beq p.a 1 && Nat.beq p.b 8 && Nat.beq p.c 10) ||
  (Nat.beq p.a 3 && Nat.beq p.b 5 && Nat.beq p.c 11) ||
  (Nat.beq p.a 4 && Nat.beq p.b 5 && Nat.beq p.c 10) ||
  (Nat.beq p.a 6 && Nat.beq p.b 10 && Nat.beq p.c 11)

def checkSubC0 : Nat → List Entry → List Entry → Bool
  | 0, acc, _ => canColor acc [] || acc.all isExcC0
  | _ + 1, _, [] => true
  | k + 1, acc, p :: ps =>
    (if allLin p acc then checkSubC0 k (p :: acc) ps else true) &&
    checkSubC0 (k + 1) acc ps

def checkRC0 (r : Nat) (entries : List Entry) : Bool :=
  (kSubsets (r - 1) [0, 1, 2, 3, 4, 5]).all fun u =>
    checkSubC0 (r + 1) [] (filterSub (6 :: u) entries)

lemma memNat_iff (x : Nat) : ∀ xs : List Nat, memNat x xs = true ↔ x ∈ xs
  | [] => by simp [memNat]
  | y :: ys => by
    simp only [memNat, List.mem_cons]
    by_cases h : x = y
    · subst h; simp [Nat.beq_refl]
    · have hb : Nat.beq x y = false := by cases h' : Nat.beq x y; rfl; exact (h (Nat.eq_of_beq_eq_true h')).elim
      simp [hb, h, memNat_iff x ys]

lemma subNat_iff (xs ys : List Nat) : subNat xs ys = true ↔ ∀ x ∈ xs, x ∈ ys := by
  induction xs with
  | nil => simp [subNat]
  | cons x xs ih =>
    simp only [subNat, List.mem_cons]
    by_cases hm : memNat x ys = true
    · rw [if_pos hm, ih]
      have hx : x ∈ ys := (memNat_iff x ys).mp hm
      exact ⟨fun h a ha => ha.elim (fun he => he ▸ hx) (h a), fun h a ha => h a (Or.inr ha)⟩
    · have hf : memNat x ys = false := Bool.eq_false_iff.mpr hm
      rw [if_neg hm]
      simp only [Bool.false_eq_true, false_iff]
      intro h; exact hm ((memNat_iff x ys).mpr (h x (Or.inl rfl)))

lemma filterSub_sublist (u : List Nat) : ∀ xs : List Entry, (filterSub u xs).Sublist xs
  | [] => List.Sublist.slnil
  | x :: xs => by
    simp only [filterSub]; split_ifs
    · exact List.Sublist.cons_cons x (filterSub_sublist u xs)
    · exact List.Sublist.cons x (filterSub_sublist u xs)

lemma mem_filterSub {u : List Nat} {p : Entry} :
    ∀ {xs : List Entry}, p ∈ filterSub u xs ↔ p ∈ xs ∧ ∀ c ∈ p.cols, c ∈ u
  | [] => by simp [filterSub]
  | q :: qs => by
    simp only [filterSub, List.mem_cons]
    by_cases h : subNat q.cols u = true
    · rw [if_pos h, List.mem_cons, mem_filterSub]
      constructor
      · rintro (rfl | ⟨hp, hsub⟩)
        · exact ⟨Or.inl rfl, (subNat_iff _ _).mp h⟩
        · exact ⟨Or.inr hp, hsub⟩
      · rintro ⟨rfl | hp, hsub⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hp, hsub⟩
    · rw [if_neg h, mem_filterSub]
      constructor
      · rintro ⟨hp, hsub⟩; exact ⟨Or.inr hp, hsub⟩
      · rintro ⟨rfl | hp, hsub⟩
        · exact (h ((subNat_iff _ _).mpr hsub)).elim
        · exact ⟨hp, hsub⟩

lemma mem_kSubsets_of_sublist : ∀ {xs u : List Nat} {r : Nat},
    u.Sublist xs → u.length = r → u ∈ kSubsets r xs
  | [], [], 0, _, _ => by simp [kSubsets]
  | [], _ :: _, 0, hsub, _ => by cases hsub
  | [], _, _ + 1, hsub, hlen => by cases hsub; simp at hlen
  | x :: xs, [], 0, _, _ => by simp [kSubsets]
  | x :: xs, _ :: _, 0, _, hlen => by simp at hlen
  | x :: xs, u, r + 1, hsub, hlen => by
    simp only [kSubsets, List.mem_append, List.mem_map]
    cases hsub with
    | cons _ hsub' =>
      exact Or.inr (mem_kSubsets_of_sublist hsub' hlen)
    | cons_cons _ hsub' =>
      rename_i u'
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      exact Or.inl ⟨u', mem_kSubsets_of_sublist hsub' hlen, rfl⟩

lemma allLin_iff (p : Entry) : ∀ {acc : List Entry},
    allLin p acc = true ↔ ∀ q ∈ acc, linOk p q = true
  | [] => by simp [allLin]
  | q :: qs => by
    simp only [allLin, List.mem_cons]
    by_cases h : linOk p q = true
    · rw [if_pos h, allLin_iff p]
      exact ⟨fun h1 x hx => hx.elim (fun he => he ▸ h) (h1 x), fun h1 x hx => h1 x (Or.inr hx)⟩
    · rw [if_neg h]
      simp only [Bool.false_eq_true, false_iff]
      intro h1; exact h (h1 q (Or.inl rfl))

lemma colFree_iff (p : Entry) (col : Nat) : ∀ {ass : List (Entry × Nat)},
    colFree p col ass = true ↔ ∀ q cq, (q, cq) ∈ ass → col = cq → interOk p q = false
  | [] => by simp [colFree]
  | (q, cq) :: rest => by
    simp only [colFree, List.mem_cons]
    by_cases hc : (Nat.beq col cq && interOk p q) = true
    · rw [if_pos hc]
      simp only [Bool.false_eq_true, false_iff]
      intro h
      simp only [Bool.and_eq_true] at hc
      have h1 := h q cq (Or.inl rfl) (Nat.eq_of_beq_eq_true hc.1)
      rw [h1] at hc; cases hc.2
    · rw [if_neg hc, colFree_iff p col]
      constructor
      · intro h q' cq' hm heq
        rcases hm with h0 | h1
        · rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩
          cases hi : interOk p q'
          · rfl
          · exfalso; apply hc; simp [heq, Nat.beq_refl, hi]
        · exact h q' cq' h1 heq
      · intro h q' cq' hm heq; exact h q' cq' (Or.inr hm) heq

lemma hit_iff (x a b c : Nat) : hit x a b c = true ↔ x = a ∨ x = b ∨ x = c := by
  simp only [hit, Bool.or_eq_true, Nat.beq_eq]; tauto

lemma interOk_iff (p q : Entry) :
    interOk p q = true ↔
      hit p.a q.a q.b q.c = true ∨ hit p.b q.a q.b q.c = true ∨ hit p.c q.a q.b q.c = true := by
  simp only [interOk, interCnt, Bool.not_eq_true', Bool.eq_false_iff]
  cases ha : hit p.a q.a q.b q.c <;> cases hb : hit p.b q.a q.b q.c <;> cases hc : hit p.c q.a q.b q.c <;> simp

lemma interOk_symm (p q : Entry) : interOk p q = true → interOk q p = true := by
  rw [interOk_iff, interOk_iff, hit_iff, hit_iff, hit_iff, hit_iff, hit_iff, hit_iff]
  rintro ((h|h|h)|(h|h|h)|(h|h|h))
  · exact Or.inl (Or.inl h.symm)
  · exact Or.inr (Or.inl (Or.inl h.symm))
  · exact Or.inr (Or.inr (Or.inl h.symm))
  · exact Or.inl (Or.inr (Or.inl h.symm))
  · exact Or.inr (Or.inl (Or.inr (Or.inl h.symm)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h.symm)))
  · exact Or.inl (Or.inr (Or.inr h.symm))
  · exact Or.inr (Or.inl (Or.inr (Or.inr h.symm)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h.symm)))

lemma checkSub_sound : ∀ (rem : List Entry) (k : Nat) (acc : List Entry),
    checkSub k acc rem = true →
    ∀ (S : List Entry), S.Sublist rem → S.Nodup → S.length = k →
    (∀ p ∈ S, ∀ q ∈ acc, linOk p q = true) →
    (∀ p ∈ S, ∀ q ∈ S, p ≠ q → linOk p q = true) →
    canColor (S.reverse ++ acc) [] = true
  | _, 0, acc, hok, S, _, _, hlen, _, _ => by
    cases S with
    | nil => simpa [checkSub] using hok
    | cons _ _ => simp at hlen
  | [], _ + 1, _, _, S, hsub, _, hlen, _, _ => by
    cases hsub; simp at hlen
  | p :: ps, k + 1, acc, hok, S, hsub, hnd, hlen, hacc, hSS => by
    simp only [checkSub, Bool.and_eq_true] at hok
    cases hsub with
    | cons _ hsub' =>
      exact checkSub_sound ps (k + 1) acc hok.2 S hsub' hnd hlen hacc hSS
    | cons_cons _ hsub' =>
      rename_i S'
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [List.nodup_cons] at hnd
      have hpacc : allLin p acc = true := (allLin_iff p).mpr fun q hq => hacc p (List.mem_cons_self ..) q hq
      rw [if_pos hpacc] at hok
      have hacc' : ∀ x ∈ S', ∀ q ∈ p :: acc, linOk x q = true := by
        intro x hx q hq
        rcases List.mem_cons.mp hq with hqp | hq'
        · subst q; exact hSS x (List.mem_cons_of_mem _ hx) p (List.mem_cons_self ..) (fun h => hnd.1 (h ▸ hx))
        · exact hacc x (List.mem_cons_of_mem _ hx) q hq'
      have hSS' : ∀ x ∈ S', ∀ y ∈ S', x ≠ y → linOk x y = true :=
        fun x hx y hy hxy => hSS x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy
      have hres := checkSub_sound ps k (p :: acc) hok.1 S' hsub' hnd.2 hlen hacc' hSS'
      simpa [List.reverse_cons, List.append_assoc] using hres

lemma checkSubC0_sound : ∀ (rem : List Entry) (k : Nat) (acc : List Entry),
    checkSubC0 k acc rem = true →
    ∀ (S : List Entry), S.Sublist rem → S.Nodup → S.length = k →
    (∀ p ∈ S, ∀ q ∈ acc, linOk p q = true) →
    (∀ p ∈ S, ∀ q ∈ S, p ≠ q → linOk p q = true) →
    canColor (S.reverse ++ acc) [] = true ∨ (S.reverse ++ acc).all isExcC0 = true
  | _, 0, acc, hok, S, _, _, hlen, _, _ => by
    cases S with
    | nil => simpa [checkSubC0, Bool.or_eq_true] using hok
    | cons _ _ => simp at hlen
  | [], _ + 1, _, _, S, hsub, _, hlen, _, _ => by
    cases hsub; simp at hlen
  | p :: ps, k + 1, acc, hok, S, hsub, hnd, hlen, hacc, hSS => by
    simp only [checkSubC0, Bool.and_eq_true] at hok
    cases hsub with
    | cons _ hsub' =>
      exact checkSubC0_sound ps (k + 1) acc hok.2 S hsub' hnd hlen hacc hSS
    | cons_cons _ hsub' =>
      rename_i S'
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [List.nodup_cons] at hnd
      have hpacc : allLin p acc = true := (allLin_iff p).mpr fun q hq => hacc p (List.mem_cons_self ..) q hq
      rw [if_pos hpacc] at hok
      have hacc' : ∀ x ∈ S', ∀ q ∈ p :: acc, linOk x q = true := by
        intro x hx q hq
        rcases List.mem_cons.mp hq with hqp | hq'
        · subst q; exact hSS x (List.mem_cons_of_mem _ hx) p (List.mem_cons_self ..) (fun h => hnd.1 (h ▸ hx))
        · exact hacc x (List.mem_cons_of_mem _ hx) q hq'
      have hSS' : ∀ x ∈ S', ∀ y ∈ S', x ≠ y → linOk x y = true :=
        fun x hx y hy hxy => hSS x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy
      have hres := checkSubC0_sound ps k (p :: acc) hok.1 S' hsub' hnd.2 hlen hacc' hSS'
      simpa [List.reverse_cons, List.append_assoc] using hres

lemma canColor_sound : ∀ (L : List Entry) (ass : List (Entry × Nat)),
    (∀ p ∈ L, ∀ c ∈ p.cols, c < 7) →
    L.Nodup →
    (∀ p ∈ L, ∀ x ∈ ass, p ≠ x.1) →
    (∀ x ∈ ass, x.2 < 7) →
    (ass.map Prod.fst).Nodup →
    canColor L ass = true →
    ∃ f : Entry → Fin 7,
      (∀ x ∈ ass, (f x.1).val = x.2) ∧
      (∀ p ∈ L, (f p).val ∈ p.cols) ∧
      (∀ p ∈ L, ∀ q ∈ L, p ≠ q → interOk p q = true → f p ≠ f q) ∧
      (∀ p ∈ L, ∀ x ∈ ass, interOk p x.1 = true → (f p).val ≠ x.2)
  | [], ass, _, _, _, hass, hnd_ass, _ => by
    classical
    refine ⟨fun p => if h : ∃ c, (p, c) ∈ ass then ⟨h.choose, hass (p, h.choose) h.choose_spec⟩ else 0,
      ?_, fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim,
      fun _ h => (List.not_mem_nil h).elim⟩
    intro x hx
    have hex : ∃ c, (x.1, c) ∈ ass := ⟨x.2, hx⟩
    simp only [dif_pos hex]
    have hspec : (x.1, hex.choose) ∈ ass := hex.choose_spec
    have huniq : ∀ {l : List (Entry × Nat)}, (l.map Prod.fst).Nodup →
        ∀ {a b1 b2}, (a, b1) ∈ l → (a, b2) ∈ l → b1 = b2 := by
      intro l
      induction l with
      | nil => intro _ _ _ _ h; cases h
      | cons y ys ih =>
        intro hnd a b1 b2 h1 h2
        rw [List.map_cons, List.nodup_cons] at hnd
        rcases List.mem_cons.mp h1 with h1 | h1 <;> rcases List.mem_cons.mp h2 with h2 | h2
        · exact congrArg Prod.snd (h1.trans h2.symm)
        · exfalso; exact hnd.1 (List.mem_map.mpr ⟨(a, b2), h2, by rw [← h1]⟩)
        · exfalso; exact hnd.1 (List.mem_map.mpr ⟨(a, b1), h1, by rw [← h2]⟩)
        · exact ih hnd.2 h1 h2
    exact huniq hnd_ass hspec hx
  | p :: rest, ass, hcols, hnd, hdisj, hass, hnd_ass, hok => by
    simp only [canColor, List.any_eq_true] at hok
    obtain ⟨col, hcol_mem, hbranch⟩ := hok
    by_cases hcf : colFree p col ass = true
    · rw [if_pos hcf] at hbranch
      rw [List.nodup_cons] at hnd
      have hcol7 : col < 7 := hcols p (List.mem_cons_self ..) col hcol_mem
      have hdisj' : ∀ q ∈ rest, ∀ x ∈ (p, col) :: ass, q ≠ x.1 := fun q hq x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact fun h => hnd.1 (by dsimp only at h; exact h ▸ hq)
        · exact hdisj q (List.mem_cons_of_mem _ hq) x hx'
      have hass' : ∀ x ∈ (p, col) :: ass, x.2 < 7 := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hcol7
        · exact hass x hx'
      have hnd_ass' : (((p, col) :: ass).map Prod.fst).Nodup := by
        rw [List.map_cons, List.nodup_cons]
        exact ⟨fun h => by
          obtain ⟨x, hx, hxp⟩ := List.mem_map.mp h
          exact hdisj p (List.mem_cons_self ..) x hx hxp.symm, hnd_ass⟩
      obtain ⟨f, hf_ass, hf_rest, hf_rr, hf_ra⟩ := canColor_sound rest ((p, col) :: ass)
        (fun q hq => hcols q (List.mem_cons_of_mem _ hq)) hnd.2 hdisj' hass' hnd_ass' hbranch
      have hfp : (f p).val = col := hf_ass (p, col) (List.mem_cons_self ..)
      refine ⟨f, fun x hx => hf_ass x (List.mem_cons_of_mem _ hx), ?_, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · rw [hfp]; exact hcol_mem
        · exact hf_rest q hq'
      · intro q₁ hq₁ q₂ hq₂ hne hinter
        rcases List.mem_cons.mp hq₁ with rfl | hq₁' <;> rcases List.mem_cons.mp hq₂ with rfl | hq₂'
        · exact (hne rfl).elim
        · intro heq
          have hsym : interOk q₂ q₁ = true := interOk_symm q₁ q₂ hinter
          exact hf_ra q₂ hq₂' (q₁, col) (List.mem_cons_self ..) hsym (by rw [← heq, hfp])
        · intro heq
          exact hf_ra q₁ hq₁' (q₂, col) (List.mem_cons_self ..) hinter (by rw [heq, hfp])
        · exact hf_rr q₁ hq₁' q₂ hq₂' hne hinter
      · intro q hq x hx hinter
        rcases List.mem_cons.mp hq with rfl | hq'
        · rw [hfp]
          intro heq
          have := (colFree_iff q col).mp hcf x.1 x.2 hx heq
          rw [this] at hinter; cases hinter
        · exact hf_ra q hq' x (List.mem_cons_of_mem _ hx) hinter
    · rw [if_neg hcf] at hbranch; cases hbranch

/- ## Concrete Target 4-Block Families (`A`, `B`, `C0`, `C1`) -/

def target_A : Fin 7 → Finset (Fin 13)
  | 0 => {0, 1, 2, 3}
  | 1 => {0, 4, 5, 6}
  | 2 => {0, 7, 8, 9}
  | 3 => {0, 10, 11, 12}
  | 4 => {1, 4, 7, 10}
  | 5 => {1, 5, 8, 11}
  | 6 => {2, 5, 9, 10}
def targetList_A : List (List Nat) := [[0, 1, 2, 3], [0, 4, 5, 6], [0, 7, 8, 9], [0, 10, 11, 12], [1, 4, 7, 10], [1, 5, 8, 11], [2, 5, 9, 10]]

def target_B : Fin 7 → Finset (Fin 13)
  | 0 => {0, 2, 4, 9}
  | 1 => {0, 3, 5, 10}
  | 2 => {1, 2, 5, 11}
  | 3 => {1, 3, 4, 12}
  | 4 => {0, 1, 6, 7}
  | 5 => {2, 3, 6, 8}
  | 6 => {4, 5, 7, 8}
def targetList_B : List (List Nat) := [[0, 2, 4, 9], [0, 3, 5, 10], [1, 2, 5, 11], [1, 3, 4, 12], [0, 1, 6, 7], [2, 3, 6, 8], [4, 5, 7, 8]]

def target_C0 : Fin 7 → Finset (Fin 13)
  | 0 => {0, 1, 5, 6}
  | 1 => {0, 2, 3, 10}
  | 2 => {0, 4, 7, 8}
  | 3 => {1, 2, 4, 11}
  | 4 => {1, 3, 7, 9}
  | 5 => {2, 5, 8, 9}
  | 6 => {3, 4, 6, 12}
def targetList_C0 : List (List Nat) := [[0, 1, 5, 6], [0, 2, 3, 10], [0, 4, 7, 8], [1, 2, 4, 11], [1, 3, 7, 9], [2, 5, 8, 9], [3, 4, 6, 12]]

def target_C1 : Fin 7 → Finset (Fin 13)
  | 0 => {0, 1, 2, 10}
  | 1 => {0, 3, 5, 6}
  | 2 => {0, 4, 7, 8}
  | 3 => {1, 3, 7, 9}
  | 4 => {2, 4, 5, 9}
  | 5 => {1, 4, 6, 11}
  | 6 => {2, 3, 8, 12}
def targetList_C1 : List (List Nat) := [[0, 1, 2, 10], [0, 3, 5, 6], [0, 4, 7, 8], [1, 3, 7, 9], [2, 4, 5, 9], [1, 4, 6, 11], [2, 3, 8, 12]]

def ent_A : List Entry := [⟨1, 6, 9, [3], 1⟩, ⟨1, 6, 12, [2, 6], 2⟩, ⟨1, 9, 12, [1], 1⟩, ⟨2, 4, 8, [3], 1⟩, ⟨2, 4, 11, [2], 1⟩, ⟨2, 4, 12, [2, 5], 2⟩, ⟨2, 6, 7, [3, 5], 2⟩, ⟨2, 6, 8, [3, 4], 2⟩, ⟨2, 6, 11, [2, 4], 2⟩, ⟨2, 6, 12, [2, 4, 5], 3⟩, ⟨2, 7, 11, [1], 1⟩, ⟨2, 7, 12, [1, 5], 2⟩, ⟨2, 8, 12, [1, 4], 2⟩, ⟨3, 4, 8, [3, 6], 2⟩, ⟨3, 4, 9, [3, 5], 2⟩, ⟨3, 4, 11, [2, 6], 2⟩, ⟨3, 4, 12, [2, 5, 6], 3⟩, ⟨3, 5, 7, [3], 1⟩, ⟨3, 5, 12, [2, 4], 2⟩, ⟨3, 6, 7, [3, 5, 6], 3⟩, ⟨3, 6, 8, [3, 4, 6], 3⟩, ⟨3, 6, 9, [3, 4, 5], 3⟩, ⟨3, 6, 10, [2, 5], 2⟩, ⟨3, 6, 11, [2, 4, 6], 3⟩, ⟨3, 6, 12, [2, 4, 5, 6], 4⟩, ⟨3, 7, 11, [1, 6], 2⟩, ⟨3, 7, 12, [1, 5, 6], 3⟩, ⟨3, 8, 10, [1], 1⟩, ⟨3, 8, 12, [1, 4, 6], 3⟩, ⟨3, 9, 11, [1, 4], 2⟩, ⟨3, 9, 12, [1, 4, 5], 3⟩, ⟨4, 8, 12, [0, 6], 2⟩, ⟨4, 9, 11, [0], 1⟩, ⟨4, 9, 12, [0, 5], 2⟩, ⟨5, 7, 12, [0], 1⟩, ⟨6, 7, 11, [0, 6], 2⟩, ⟨6, 7, 12, [0, 5, 6], 3⟩, ⟨6, 8, 10, [0], 1⟩, ⟨6, 8, 12, [0, 4, 6], 3⟩, ⟨6, 9, 11, [0, 4], 2⟩, ⟨6, 9, 12, [0, 4, 5], 3⟩]

def ent_B : List Entry := [⟨0, 8, 11, [3], 1⟩, ⟨0, 8, 12, [2], 1⟩, ⟨0, 11, 12, [5, 6], 2⟩, ⟨1, 8, 9, [1], 1⟩, ⟨1, 8, 10, [0], 1⟩, ⟨1, 9, 10, [5, 6], 2⟩, ⟨2, 7, 10, [3], 1⟩, ⟨2, 7, 12, [1], 1⟩, ⟨2, 10, 12, [4, 6], 2⟩, ⟨3, 7, 9, [2], 1⟩, ⟨3, 7, 11, [0], 1⟩, ⟨3, 9, 11, [4, 6], 2⟩, ⟨4, 6, 10, [2], 1⟩, ⟨4, 6, 11, [1], 1⟩, ⟨4, 10, 11, [4, 5], 2⟩, ⟨5, 6, 9, [3], 1⟩, ⟨5, 6, 12, [0], 1⟩, ⟨5, 9, 12, [4, 5], 2⟩, ⟨6, 9, 10, [2, 3, 6], 3⟩, ⟨6, 9, 11, [1, 3, 6], 3⟩, ⟨6, 9, 12, [1, 2, 6], 3⟩, ⟨6, 10, 11, [0, 3, 6], 3⟩, ⟨6, 10, 12, [0, 2, 6], 3⟩, ⟨6, 11, 12, [0, 1, 6], 3⟩, ⟨7, 9, 10, [2, 3, 5], 3⟩, ⟨7, 9, 11, [1, 3, 5], 3⟩, ⟨7, 9, 12, [1, 2, 5], 3⟩, ⟨7, 10, 11, [0, 3, 5], 3⟩, ⟨7, 10, 12, [0, 2, 5], 3⟩, ⟨7, 11, 12, [0, 1, 5], 3⟩, ⟨8, 9, 10, [2, 3, 4], 3⟩, ⟨8, 9, 11, [1, 3, 4], 3⟩, ⟨8, 9, 12, [1, 2, 4], 3⟩, ⟨8, 10, 11, [0, 3, 4], 3⟩, ⟨8, 10, 12, [0, 2, 4], 3⟩, ⟨8, 11, 12, [0, 1, 4], 3⟩, ⟨9, 10, 11, [3, 4, 5, 6], 4⟩, ⟨9, 10, 12, [2, 4, 5, 6], 4⟩, ⟨9, 11, 12, [1, 4, 5, 6], 4⟩, ⟨10, 11, 12, [0, 4, 5, 6], 4⟩]

def ent_C0 : List Entry := [⟨0, 9, 11, [6], 1⟩, ⟨0, 9, 12, [3, 6], 2⟩, ⟨0, 11, 12, [4, 6], 2⟩, ⟨1, 8, 10, [6], 1⟩, ⟨1, 8, 12, [1, 6], 2⟩, ⟨1, 10, 12, [2, 6], 2⟩, ⟨2, 6, 7, [6], 1⟩, ⟨2, 7, 12, [0, 6], 2⟩, ⟨3, 5, 11, [2, 6], 2⟩, ⟨3, 8, 11, [0, 6], 2⟩, ⟨4, 5, 10, [4, 6], 2⟩, ⟨4, 9, 10, [0, 6], 2⟩, ⟨5, 7, 10, [3, 6], 2⟩, ⟨5, 7, 11, [1, 6], 2⟩, ⟨5, 7, 12, [1, 3, 6], 3⟩, ⟨5, 10, 11, [2, 4, 6], 3⟩, ⟨5, 10, 12, [2, 3, 4, 6], 4⟩, ⟨5, 11, 12, [1, 2, 4, 6], 4⟩, ⟨6, 7, 10, [3, 6], 2⟩, ⟨6, 7, 11, [1, 6], 2⟩, ⟨6, 8, 10, [3, 4, 6], 3⟩, ⟨6, 8, 11, [1, 4, 6], 3⟩, ⟨6, 9, 10, [2, 3, 6], 3⟩, ⟨6, 9, 11, [1, 2, 6], 3⟩, ⟨6, 10, 11, [2, 4, 6], 3⟩, ⟨7, 10, 11, [0, 5, 6], 3⟩, ⟨7, 10, 12, [0, 3, 6], 3⟩, ⟨7, 11, 12, [0, 1, 6], 3⟩, ⟨8, 10, 11, [0, 4, 6], 3⟩, ⟨8, 10, 12, [0, 3, 4, 6], 4⟩, ⟨8, 11, 12, [0, 1, 4, 6], 4⟩, ⟨9, 10, 11, [0, 2, 6], 3⟩, ⟨9, 10, 12, [0, 2, 3, 6], 4⟩, ⟨9, 11, 12, [0, 1, 2, 6], 4⟩, ⟨10, 11, 12, [0, 2, 4, 6], 4⟩]

def ent_C1 : List Entry := [⟨0, 9, 11, [6], 1⟩, ⟨0, 9, 12, [6], 1⟩, ⟨0, 11, 12, [3, 4, 6], 3⟩, ⟨1, 5, 8, [6], 1⟩, ⟨1, 5, 12, [2, 6], 2⟩, ⟨2, 6, 7, [6], 1⟩, ⟨2, 7, 11, [1, 6], 2⟩, ⟨3, 4, 10, [6], 1⟩, ⟨3, 10, 11, [2, 4, 6], 3⟩, ⟨4, 10, 12, [1, 3, 6], 3⟩, ⟨5, 7, 10, [5, 6], 2⟩, ⟨5, 7, 11, [0, 6], 2⟩, ⟨5, 7, 12, [0, 6], 2⟩, ⟨5, 8, 10, [3, 6], 2⟩, ⟨5, 8, 11, [0, 3, 6], 3⟩, ⟨5, 10, 11, [2, 3, 6], 3⟩, ⟨5, 10, 12, [2, 3, 6], 3⟩, ⟨5, 11, 12, [0, 2, 3, 6], 4⟩, ⟨6, 7, 10, [4, 6], 2⟩, ⟨6, 7, 12, [0, 4, 6], 3⟩, ⟨6, 8, 9, [0, 6], 2⟩, ⟨6, 8, 10, [3, 4, 6], 3⟩, ⟨6, 9, 10, [2, 6], 2⟩, ⟨6, 9, 12, [0, 2, 6], 3⟩, ⟨6, 10, 12, [2, 3, 4, 6], 4⟩, ⟨7, 10, 11, [1, 4, 6], 3⟩, ⟨7, 10, 12, [1, 4, 6], 3⟩, ⟨7, 11, 12, [0, 1, 4, 6], 4⟩, ⟨8, 9, 10, [1, 6], 2⟩, ⟨8, 9, 11, [0, 1, 6], 3⟩, ⟨8, 10, 11, [1, 3, 4, 6], 4⟩, ⟨9, 10, 11, [1, 2, 6], 3⟩, ⟨9, 10, 12, [1, 2, 6], 3⟩, ⟨9, 11, 12, [0, 1, 2, 6], 4⟩, ⟨10, 11, 12, [1, 2, 3, 4, 6], 5⟩]

def entryToSet (p : Entry) : Finset (Fin 13) :=
  univ.filter fun v : Fin 13 => v.val = p.a ∨ v.val = p.b ∨ v.val = p.c

def entryToCols (p : Entry) : Finset (Fin 7) :=
  univ.filter fun c : Fin 7 => memNat c.val p.cols = true

lemma interCnt_eq_card_inter (p q : Entry)
    (hp : p.a < p.b ∧ p.b < p.c ∧ p.c < 13)
    (_hq : q.a < q.b ∧ q.b < q.c ∧ q.c < 13) :
    interCnt p q = (entryToSet p ∩ entryToSet q).card := by
  have h1 : entryToSet p = {⟨p.a, by omega⟩, ⟨p.b, by omega⟩, ⟨p.c, by omega⟩} := by
    ext v; simp [entryToSet, Fin.ext_iff]
  have h2 : ∀ x : Nat, (hx : x < 13) →
      (hit x q.a q.b q.c = true ↔ (⟨x, hx⟩ : Fin 13) ∈ entryToSet q) := fun x hx => by
    simp only [hit, entryToSet, mem_filter, mem_univ, true_and, Bool.or_eq_true]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr (Or.inl (Nat.eq_of_beq_eq_true h))
      · exact Or.inr (Or.inr (Nat.eq_of_beq_eq_true h))
    · rintro (rfl | rfl | rfl) <;> simp [Nat.beq_refl]
  have hab : (⟨p.a, by omega⟩ : Fin 13) ≠ ⟨p.b, by omega⟩ := by simp [Fin.ext_iff]; omega
  have hac : (⟨p.a, by omega⟩ : Fin 13) ≠ ⟨p.c, by omega⟩ := by simp [Fin.ext_iff]; omega
  have hbc : (⟨p.b, by omega⟩ : Fin 13) ≠ ⟨p.c, by omega⟩ := by simp [Fin.ext_iff]; omega
  rw [h1]
  have hcard : (({⟨p.a, by omega⟩, ⟨p.b, by omega⟩, ⟨p.c, by omega⟩} : Finset (Fin 13)) ∩ entryToSet q).card =
      (if (⟨p.a, by omega⟩ : Fin 13) ∈ entryToSet q then 1 else 0) +
      (if (⟨p.b, by omega⟩ : Fin 13) ∈ entryToSet q then 1 else 0) +
      (if (⟨p.c, by omega⟩ : Fin 13) ∈ entryToSet q then 1 else 0) := by
    have hfilt : (({⟨p.a, by omega⟩, ⟨p.b, by omega⟩, ⟨p.c, by omega⟩} : Finset (Fin 13)) ∩ entryToSet q) =
        ({⟨p.a, by omega⟩, ⟨p.b, by omega⟩, ⟨p.c, by omega⟩} : Finset (Fin 13)).filter
        fun v => v ∈ entryToSet q := by
      ext v; simp
    rw [hfilt, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]), Finset.sum_singleton]
    omega
  rw [hcard]
  dsimp only [interCnt]
  have ha := h2 p.a (by omega); have hb := h2 p.b (by omega); have hc := h2 p.c (by omega)
  have hba : (if hit p.a q.a q.b q.c = true then 1 else 0) = if (⟨p.a, by omega⟩ : Fin 13) ∈ entryToSet q then 1 else 0 := by
    by_cases h : hit p.a q.a q.b q.c = true
    · rw [if_pos h, if_pos (ha.mp h)]
    · rw [if_neg h, if_neg (fun hm => h (ha.mpr hm))]
  have hbb : (if hit p.b q.a q.b q.c = true then 1 else 0) = if (⟨p.b, by omega⟩ : Fin 13) ∈ entryToSet q then 1 else 0 := by
    by_cases h : hit p.b q.a q.b q.c = true
    · rw [if_pos h, if_pos (hb.mp h)]
    · rw [if_neg h, if_neg (fun hm => h (hb.mpr hm))]
  have hbc' : (if hit p.c q.a q.b q.c = true then 1 else 0) = if (⟨p.c, by omega⟩ : Fin 13) ∈ entryToSet q then 1 else 0 := by
    by_cases h : hit p.c q.a q.b q.c = true
    · rw [if_pos h, if_pos (hc.mp h)]
    · rw [if_neg h, if_neg (fun hm => h (hc.mpr hm))]
  rw [hba, hbb, hbc']

def entryWellFormed (p : Entry) : Bool :=
  Nat.blt p.a p.b && Nat.blt p.b p.c && Nat.blt p.c 13 &&
  !(p.cols.isEmpty) && p.cols.all (fun c => Nat.blt c 7)

def listHitCnt (a b c : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if hit x a b c then 1 else 0) + listHitCnt a b c xs

def listDisj (a b c : Nat) (blk : List Nat) : Bool :=
  Nat.beq (listHitCnt a b c blk) 0

def entryValidList (bs : List (List Nat)) (isC : Bool) (p : Entry) : Bool :=
  if isC then
    (List.range 7).all fun c =>
      if Nat.beq c 6 then memNat 6 p.cols
      else if Nat.beq c 5 then
        (memNat 5 p.cols) == (listDisj p.a p.b p.c (bs.getD 5 []) && listDisj p.a p.b p.c (bs.getD 6 []))
      else
        (memNat c p.cols) == listDisj p.a p.b p.c (bs.getD c [])
  else
    (List.range 7).all fun c =>
      (memNat c p.cols) == listDisj p.a p.b p.c (bs.getD c [])

def blockHitsLe1 (a b c : Nat) (bs : List (List Nat)) : Bool :=
  bs.all fun blk => Nat.ble (listHitCnt a b c blk) 1

def hasTri (a b c : Nat) (ent : List Entry) : Bool :=
  ent.any fun p => Nat.beq p.a a && Nat.beq p.b b && Nat.beq p.c c

def allTriInEnt (bs : List (List Nat)) (ent : List Entry) : Bool :=
  (List.range 13).all fun a =>
    (List.range 13).all fun b =>
      (List.range 13).all fun c =>
        if Nat.blt a b && Nat.blt b c && blockHitsLe1 a b c bs then
          hasTri a b c ent
        else true

def entNodup : List Entry → Bool
  | [] => true
  | p :: ps => ps.all (fun q => !(Nat.beq p.a q.a && Nat.beq p.b q.b && Nat.beq p.c q.c)) && entNodup ps

theorem wf_A : ent_A.all entryWellFormed = true := rfl
theorem wf_B : ent_B.all entryWellFormed = true := rfl
theorem wf_C0 : ent_C0.all entryWellFormed = true := rfl
theorem wf_C1 : ent_C1.all entryWellFormed = true := rfl

theorem nd_A : entNodup ent_A = true := rfl
theorem nd_B : entNodup ent_B = true := rfl
theorem nd_C0 : entNodup ent_C0 = true := rfl
theorem nd_C1 : entNodup ent_C1 = true := rfl

theorem cov_A : allTriInEnt targetList_A ent_A = true := rfl
theorem cov_B : allTriInEnt targetList_B ent_B = true := rfl
theorem cov_C0 : allTriInEnt targetList_C0 ent_C0 = true := rfl
theorem cov_C1 : allTriInEnt targetList_C1 ent_C1 = true := rfl

theorem val_A : ent_A.all (entryValidList targetList_A false) = true := rfl
theorem val_B : ent_B.all (entryValidList targetList_B false) = true := rfl
theorem val_C0 : ent_C0.all (entryValidList targetList_C0 true) = true := rfl
theorem val_C1 : ent_C1.all (entryValidList targetList_C1 true) = true := rfl

/-- Extract sorted `(a, b, c)` from any 3-element `Finset (Fin 13)`. -/
lemma finset_card3_sorted (t : Finset (Fin 13)) (ht3 : t.card = 3) :
    ∃ a b c : Fin 13, a.val < b.val ∧ b.val < c.val ∧ t = {a, b, c} := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp ht3
  have hlt : ∀ u v : Fin 13, u ≠ v → u.val < v.val ∨ v.val < u.val := fun u v h => by
    have : u.val ≠ v.val := fun he => h (Fin.ext he); omega
  rcases hlt x y hxy with h1 | h1 <;> rcases hlt x z hxz with h2 | h2 <;> rcases hlt y z hyz with h3 | h3
  · exact ⟨x, y, z, h1, h3, rfl⟩
  · exact ⟨x, z, y, h2, h3, by ext v; simp; tauto⟩
  · omega
  · exact ⟨z, x, y, h2, h1, by ext v; simp; tauto⟩
  · exact ⟨y, x, z, h1, h2, by ext v; simp; tauto⟩
  · omega
  · exact ⟨y, z, x, h3, h2, by ext v; simp; tauto⟩
  · exact ⟨z, y, x, h3, h1, by ext v; simp; tauto⟩

/-- Given a `Finset Entry` `S` contained in `ent`, extract a sublist `L` of `ent` with the same elements. -/
lemma exists_sublist_of_subset {ent : List Entry} {S : Finset Entry}
    (hsub : ∀ p ∈ S, p ∈ ent) (hnd : ent.Nodup) :
    ∃ L : List Entry, L.Sublist ent ∧ L.Nodup ∧ (∀ p, p ∈ L ↔ p ∈ S) ∧ L.length = S.card := by
  classical
  let L := ent.filter fun p => decide (p ∈ S)
  refine ⟨L, List.filter_sublist, hnd.filter _, ?_, ?_⟩
  · intro p; simp only [L, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hsub p h, h⟩⟩
  · have hto : L.toFinset = S := by
      ext p; simp only [List.mem_toFinset, L, List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨hsub p h, h⟩⟩
    rw [← hto, List.toFinset_card_of_nodup (hnd.filter _)]

/-- Helper: pad a Finset `U ⊆ Finset.univ` (`Fin 7`) of card `≤ r` to a sorted `List Nat` of length `r` sublist of `[0..6]`. -/
lemma pad_colors_sublist (U : Finset (Fin 7)) {r : Nat} (hr : U.card ≤ r) (hr7 : r ≤ 7) :
    ∃ u : List Nat, u.Sublist [0, 1, 2, 3, 4, 5, 6] ∧ u.length = r ∧ ∀ c ∈ U, c.val ∈ u := by
  classical
  obtain ⟨V, hUV, hVr⟩ : ∃ V : Finset (Fin 7), U ⊆ V ∧ V.card = r := by
    have hdiff : r - U.card ≤ (Finset.univ \ U).card := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
    obtain ⟨W, hWsub, hWcard⟩ := exists_subset_card_eq hdiff
    refine ⟨U ∪ W, subset_union_left, ?_⟩
    rw [card_union_of_disjoint (disjoint_left.mpr fun x hx1 hx2 => (mem_sdiff.mp (hWsub hx2)).2 hx1), hWcard]
    omega
  let u := ([0, 1, 2, 3, 4, 5, 6] : List Nat).filter fun n =>
    if h : n < 7 then decide ((⟨n, h⟩ : Fin 7) ∈ V) else false
  refine ⟨u, List.filter_sublist, ?_, ?_⟩
  · have hbij : u.length = V.card := by
      have hnd : u.Nodup := (by decide : ([0, 1, 2, 3, 4, 5, 6] : List Nat).Nodup).filter _
      rw [← List.toFinset_card_of_nodup hnd]
      have himg : V.image Fin.val = u.toFinset := by
        ext n
        simp only [mem_image, List.mem_toFinset, u, List.mem_filter]
        constructor
        · rintro ⟨c, hcV, rfl⟩
          exact ⟨by fin_cases c <;> decide, by simp [c.isLt, hcV]⟩
        · rintro ⟨hn, hp⟩
          have hn7 : n < 7 := by
            rcases List.mem_cons.mp hn with rfl | hn; · omega
            rcases List.mem_cons.mp hn with rfl | hn; · omega
            rcases List.mem_cons.mp hn with rfl | hn; · omega
            rcases List.mem_cons.mp hn with rfl | hn; · omega
            rcases List.mem_cons.mp hn with rfl | hn; · omega
            rcases List.mem_cons.mp hn with rfl | hn; · omega
            rcases List.mem_cons.mp hn with rfl | hn; · omega
            cases hn
          simp only [dif_pos hn7, decide_eq_true_eq] at hp
          exact ⟨⟨n, hn7⟩, hp, rfl⟩
      rw [← himg, card_image_of_injective _ Fin.val_injective]
    omega
  · intro c hc
    have hcV : c ∈ V := hUV hc
    refine List.mem_filter.mpr ⟨?_, ?_⟩
    · fin_cases c <;> decide
    · simp [c.isLt, hcV]

lemma pad_colors_sublist_C (U : Finset (Fin 7)) {r : Nat} (h6 : (6 : Fin 7) ∈ U) (hr : U.card ≤ r) (hr7 : r ≤ 7) :
    ∃ u : List Nat, u.Sublist [0, 1, 2, 3, 4, 5] ∧ u.length = r - 1 ∧ ∀ c ∈ U, c.val ∈ 6 :: u := by
  classical
  let U0 := U.erase 6
  have hU0c : U0.card = U.card - 1 := by rw [card_erase_of_mem h6]
  have hU0_le : U0.card ≤ r - 1 := by omega
  obtain ⟨V, hUV, hV6, hVr⟩ : ∃ V : Finset (Fin 7), U0 ⊆ V ∧ (6 : Fin 7) ∉ V ∧ V.card = r - 1 := by
    have hdiff : (r - 1) - U0.card ≤ ((Finset.univ.erase (6 : Fin 7)) \ U0).card := by
      have hsub : U0 ⊆ Finset.univ.erase (6 : Fin 7) := fun x hx =>
        mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ _⟩
      rw [card_sdiff_of_subset hsub, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      omega
    obtain ⟨W, hWsub, hWcard⟩ := exists_subset_card_eq hdiff
    refine ⟨U0 ∪ W, subset_union_left, ?_, ?_⟩
    · intro h6m
      rcases mem_union.mp h6m with h1 | h2
      · exact (mem_erase.mp h1).1 rfl
      · exact (mem_erase.mp (mem_sdiff.mp (hWsub h2)).1).1 rfl
    · rw [card_union_of_disjoint (disjoint_left.mpr fun x hx1 hx2 => (mem_sdiff.mp (hWsub hx2)).2 hx1), hWcard]
      omega
  let u := ([0, 1, 2, 3, 4, 5] : List Nat).filter fun n =>
    if h : n < 7 then decide ((⟨n, h⟩ : Fin 7) ∈ V) else false
  refine ⟨u, List.filter_sublist, ?_, ?_⟩
  · have hnd : u.Nodup := (by decide : ([0, 1, 2, 3, 4, 5] : List Nat).Nodup).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    have himg : V.image Fin.val = u.toFinset := by
      ext n
      simp only [mem_image, List.mem_toFinset, u, List.mem_filter]
      constructor
      · rintro ⟨c, hcV, rfl⟩
        have hc6 : c ≠ 6 := fun h => hV6 (h ▸ hcV)
        exact ⟨by fin_cases c <;> simp_all, by simp [c.isLt, hcV]⟩
      · rintro ⟨hn, hp⟩
        have hn7 : n < 7 := by
          rcases List.mem_cons.mp hn with rfl | hn; · omega
          rcases List.mem_cons.mp hn with rfl | hn; · omega
          rcases List.mem_cons.mp hn with rfl | hn; · omega
          rcases List.mem_cons.mp hn with rfl | hn; · omega
          rcases List.mem_cons.mp hn with rfl | hn; · omega
          rcases List.mem_cons.mp hn with rfl | hn; · omega
          cases hn
        simp only [dif_pos hn7, decide_eq_true_eq] at hp
        exact ⟨⟨n, hn7⟩, hp, rfl⟩
    rw [← himg, card_image_of_injective _ Fin.val_injective, hVr]
  · intro c hc
    by_cases hc6 : c = 6
    · subst hc6; exact List.mem_cons_self ..
    · refine List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨?_, ?_⟩)
      · fin_cases c <;> simp_all
      · simp [c.isLt, hUV (mem_erase.mpr ⟨hc6, hc⟩)]

/- ## Part 2B: Concrete Target Coloring Bridge -/

lemma nodup_of_entNodup : ∀ {l : List Entry}, entNodup l = true → l.Nodup
  | [], _ => List.nodup_nil
  | p :: ps, h => by
    simp only [entNodup, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    rw [List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_of_entNodup h.2⟩
    have h1 := h.1 p hm
    simp [Nat.beq_refl] at h1

lemma ent_entry_unique_triple : ∀ {l : List Entry}, entNodup l = true →
    ∀ p ∈ l, ∀ q ∈ l, p.a = q.a → p.b = q.b → p.c = q.c → p = q
  | [], _, _, h, _, _, _, _, _ => (List.not_mem_nil h).elim
  | x :: xs, h, p, hp, q, hq, ha, hb, hc => by
    simp only [entNodup, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
    · rfl
    · exfalso; have h1 := h.1 q hq'; simp [ha, hb, hc, Nat.beq_refl] at h1
    · exfalso; have h1 := h.1 p hp'; simp [ha, hb, hc, Nat.beq_refl] at h1
    · exact ent_entry_unique_triple h.2 p hp' q hq' ha hb hc

lemma target_mem_list_A : ∀ (i : Fin 7) (v : Fin 13), v ∈ target_A i ↔ v.val ∈ targetList_A.getD i.val [] := by decide
lemma target_mem_list_B : ∀ (i : Fin 7) (v : Fin 13), v ∈ target_B i ↔ v.val ∈ targetList_B.getD i.val [] := by decide
lemma target_mem_list_C0 : ∀ (i : Fin 7) (v : Fin 13), v ∈ target_C0 i ↔ v.val ∈ targetList_C0.getD i.val [] := by decide
lemma target_mem_list_C1 : ∀ (i : Fin 7) (v : Fin 13), v ∈ target_C1 i ↔ v.val ∈ targetList_C1.getD i.val [] := by decide

lemma target_card4_A : ∀ i : Fin 7, (target_A i).card = 4 := by decide
lemma target_card4_B : ∀ i : Fin 7, (target_B i).card = 4 := by decide
lemma target_card4_C0 : ∀ i : Fin 7, (target_C0 i).card = 4 := by decide
lemma target_card4_C1 : ∀ i : Fin 7, (target_C1 i).card = 4 := by decide

lemma target_disj56_C0 : Disjoint (target_C0 5) (target_C0 6) := by decide
lemma target_disj56_C1 : Disjoint (target_C1 5) (target_C1 6) := by decide

lemma target_nodup_A : ∀ i : Fin 7, (targetList_A.getD i.val []).Nodup := by decide
lemma target_nodup_B : ∀ i : Fin 7, (targetList_B.getD i.val []).Nodup := by decide
lemma target_nodup_C0 : ∀ i : Fin 7, (targetList_C0.getD i.val []).Nodup := by decide
lemma target_nodup_C1 : ∀ i : Fin 7, (targetList_C1.getD i.val []).Nodup := by decide

lemma target_lt13_A : ∀ i : Fin 7, ∀ x ∈ targetList_A.getD i.val [], x < 13 := by decide
lemma target_lt13_B : ∀ i : Fin 7, ∀ x ∈ targetList_B.getD i.val [], x < 13 := by decide
lemma target_lt13_C0 : ∀ i : Fin 7, ∀ x ∈ targetList_C0.getD i.val [], x < 13 := by decide
lemma target_lt13_C1 : ∀ i : Fin 7, ∀ x ∈ targetList_C1.getD i.val [], x < 13 := by decide

lemma target_len_A : targetList_A.length = 7 := rfl
lemma target_len_B : targetList_B.length = 7 := rfl
lemma target_len_C0 : targetList_C0.length = 7 := rfl
lemma target_len_C1 : targetList_C1.length = 7 := rfl

lemma listHitCnt_eq_card_inter (a b c : Fin 13) (hab : a.val < b.val) (hbc : b.val < c.val)
    (blk : List Nat) (hnd : blk.Nodup) (hlt : ∀ x ∈ blk, x < 13)
    (B : Finset (Fin 13)) (hB : ∀ v : Fin 13, v ∈ B ↔ v.val ∈ blk) :
    listHitCnt a.val b.val c.val blk = (({a, b, c} : Finset (Fin 13)) ∩ B).card := by
  have h1 : ∀ (l : List Nat),
      listHitCnt a.val b.val c.val l = (l.filter fun x => hit x a.val b.val c.val).length := by
    intro l
    induction l with
    | nil => simp [listHitCnt]
    | cons x xs ih =>
      simp only [listHitCnt, List.filter_cons]
      cases hh : hit x a.val b.val c.val
      · simp [ih]
      · simp [ih]; omega
  rw [h1 blk]
  have hndf : (blk.filter fun x => hit x a.val b.val c.val).Nodup := hnd.filter _
  rw [← List.toFinset_card_of_nodup hndf]
  have himg : (({a, b, c} : Finset (Fin 13)) ∩ B).image Fin.val =
      (blk.filter fun x => hit x a.val b.val c.val).toFinset := by
    ext x
    simp only [mem_image, mem_inter, mem_insert, mem_singleton, List.mem_toFinset, List.mem_filter, hit_iff]
    constructor
    · rintro ⟨v, ⟨hv1, hv2⟩, rfl⟩
      exact ⟨(hB v).mp hv2, by rcases hv1 with rfl | rfl | rfl <;> tauto⟩
    · rintro ⟨hx, hhit⟩
      refine ⟨⟨x, hlt x hx⟩, ⟨?_, (hB ⟨x, hlt x hx⟩).mpr hx⟩, rfl⟩
      rcases hhit with h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
  rw [← himg, card_image_of_injective _ Fin.val_injective]

lemma listDisj_iff (a b c : Fin 13) (hab : a.val < b.val) (hbc : b.val < c.val)
    (blk : List Nat) (hnd : blk.Nodup) (hlt : ∀ x ∈ blk, x < 13)
    (B : Finset (Fin 13)) (hB : ∀ v : Fin 13, v ∈ B ↔ v.val ∈ blk) :
    listDisj a.val b.val c.val blk = true ↔ Disjoint ({a, b, c} : Finset (Fin 13)) B := by
  rw [listDisj, Nat.beq_eq, listHitCnt_eq_card_inter a b c hab hbc blk hnd hlt B hB,
    Finset.card_eq_zero, Finset.disjoint_iff_inter_eq_empty]

/-- Generic bridge: if `target`, `targetList`, `ent` satisfy the `rfl` checks (`isC = false`),
then any linear set `T` of at most 5 triples compatible with `target` yields a proper 7-coloring of `L4 ∪ T`. -/
lemma color7_concrete_AB (target : Fin 7 → Finset (Fin 13)) (targetList : List (List Nat))
    (ent : List Entry)
    (hmem : ∀ (i : Fin 7) (v : Fin 13), v ∈ target i ↔ v.val ∈ targetList.getD i.val [])
    (hcard4 : ∀ i : Fin 7, (target i).card = 4)
    (hinj_t : Function.Injective target)
    (hnd_b : ∀ i : Fin 7, (targetList.getD i.val []).Nodup)
    (hlt_b : ∀ i : Fin 7, ∀ x ∈ targetList.getD i.val [], x < 13)
    (hlen_b : targetList.length = 7)
    (hwf : ent.all entryWellFormed = true)
    (hnd_e : entNodup ent = true)
    (hcov : allTriInEnt targetList ent = true)
    (hval : ent.all (entryValidList targetList false) = true)
    (hchk : ∀ r ∈ ([1, 2, 3, 4] : List Nat), checkR r ent = true)
    (L3 : Finset (Finset (Fin 13)))
    (hL3_le : L3.card ≤ 12)
    (hL4_eq : L3.filter (fun b => b.card = 4) = univ.image target)
    (hL3_34 : ∀ b ∈ L3, b.card = 3 ∨ b.card = 4)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1) :
    ∃ c3 : ↥L3 → Fin 7, ∀ A B : ↥L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
  classical
  have hwf_p : ∀ p ∈ ent, p.a < p.b ∧ p.b < p.c ∧ p.c < 13 ∧ p.cols ≠ [] ∧ ∀ c ∈ p.cols, c < 7 := by
    intro p hp
    have h := List.all_eq_true.mp hwf p hp
    simp only [entryWellFormed, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq,
      List.isEmpty_eq_false_iff, List.all_eq_true] at h
    exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, fun c hc => h.2 c hc⟩
  let T := L3.filter fun b => b.card = 3
  have hT_le5 : T.card ≤ 5 := by
    have hdisj : Disjoint T (L3.filter fun b => b.card = 4) := disjoint_left.mpr fun b h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hun : T ∪ L3.filter (fun b => b.card = 4) = L3 := by
      ext b; simp only [T, mem_union, mem_filter]
      exact ⟨fun h => h.elim And.left And.left, fun hb => by rcases hL3_34 b hb with h | h; exact Or.inl ⟨hb, h⟩; exact Or.inr ⟨hb, h⟩⟩
    have h7 : (univ.image target).card = 7 := by
      rw [card_image_of_injective _ hinj_t, card_univ, Fintype.card_fin]
    have h1 := card_union_of_disjoint hdisj
    rw [hun, hL4_eq, h7] at h1; omega
  -- Map each t ∈ T to its unique Entry p ∈ ent!
  have hex_ent : ∀ t ∈ T, ∃ p ∈ ent, entryToSet p = t := by
    intro t ht
    have htL : t ∈ L3 := (mem_filter.mp ht).1
    have ht3 : t.card = 3 := (mem_filter.mp ht).2
    obtain ⟨a, b, c, hab, hbc, rfl⟩ := finset_card3_sorted t ht3
    have hblk : blockHitsLe1 a.val b.val c.val targetList = true := by
      rw [blockHitsLe1, List.all_eq_true]
      intro blk hblk_mem
      obtain ⟨k, hk_lt, rfl⟩ := List.mem_iff_getElem.mp hblk_mem
      have hk7 : k < 7 := hlen_b ▸ hk_lt
      have hget : targetList[k]'hk_lt = targetList.getD k [] := by simp [List.getD_eq_getElem?_getD, hk_lt]
      rw [hget, Nat.ble_eq, listHitCnt_eq_card_inter a b c hab hbc _ (hnd_b ⟨k, hk7⟩) (hlt_b ⟨k, hk7⟩) _ (hmem ⟨k, hk7⟩)]
      have hbiL : target ⟨k, hk7⟩ ∈ L3 := (mem_filter.mp (hL4_eq.symm ▸ mem_image_of_mem target (mem_univ _))).1
      have hne : ({a, b, c} : Finset (Fin 13)) ≠ target ⟨k, hk7⟩ := fun h => by
        have h4 := hcard4 ⟨k, hk7⟩; rw [← h] at h4; omega
      exact hlin _ htL _ hbiL hne
    have hhas : hasTri a.val b.val c.val ent = true := by
      have h1 := List.all_eq_true.mp hcov a.val (List.mem_range.mpr a.isLt)
      have h2 := List.all_eq_true.mp h1 b.val (List.mem_range.mpr b.isLt)
      have h3 := List.all_eq_true.mp h2 c.val (List.mem_range.mpr c.isLt)
      have hcond : (Nat.blt a.val b.val && Nat.blt b.val c.val && blockHitsLe1 a.val b.val c.val targetList) = true := by
        simp [Nat.blt_eq, hab, hbc, hblk]
      rwa [if_pos hcond] at h3
    rw [hasTri, List.any_eq_true] at hhas
    obtain ⟨p, hpent, hpeq⟩ := hhas
    simp only [Bool.and_eq_true, Nat.beq_eq] at hpeq
    refine ⟨p, hpent, ?_⟩
    ext v; simp [entryToSet, hpeq.1.1, hpeq.1.2, hpeq.2, Fin.ext_iff]
  let TE : Finset Entry := ent.toFinset.filter fun p => entryToSet p ∈ T
  have hTE_sub : ∀ p ∈ TE, p ∈ ent := fun p hp => List.mem_toFinset.mp (mem_filter.mp hp).1
  have hTE_inj : ∀ p ∈ TE, ∀ q ∈ TE, entryToSet p = entryToSet q → p = q := by
    intro p hp q hq heq
    have hwp := hwf_p p (hTE_sub p hp)
    have hwq := hwf_p q (hTE_sub q hq)
    have hpm : ∀ x, x ∈ entryToSet p ↔ x.val = p.a ∨ x.val = p.b ∨ x.val = p.c := fun x => by simp [entryToSet]
    have hqm : ∀ x, x ∈ entryToSet q ↔ x.val = q.a ∨ x.val = q.b ∨ x.val = q.c := fun x => by simp [entryToSet]
    have hpa : p.a = q.a ∨ p.a = q.b ∨ p.a = q.c := (hqm ⟨p.a, by omega⟩).mp (heq ▸ (hpm ⟨p.a, by omega⟩).mpr (Or.inl rfl))
    have hpb : p.b = q.a ∨ p.b = q.b ∨ p.b = q.c := (hqm ⟨p.b, by omega⟩).mp (heq ▸ (hpm ⟨p.b, by omega⟩).mpr (Or.inr (Or.inl rfl)))
    have hpc : p.c = q.a ∨ p.c = q.b ∨ p.c = q.c := (hqm ⟨p.c, by omega⟩).mp (heq ▸ (hpm ⟨p.c, by omega⟩).mpr (Or.inr (Or.inr rfl)))
    have hqa : q.a = p.a ∨ q.a = p.b ∨ q.a = p.c := (hpm ⟨q.a, by omega⟩).mp (heq.symm ▸ (hqm ⟨q.a, by omega⟩).mpr (Or.inl rfl))
    have ha : p.a = q.a := by omega
    have hb : p.b = q.b := by omega
    have hc : p.c = q.c := by omega
    exact ent_entry_unique_triple hnd_e p (hTE_sub p hp) q (hTE_sub q hq) ha hb hc
  have hTE_card : TE.card = T.card := by
    refine Finset.card_bij (fun p _ => entryToSet p) (fun p hp => (mem_filter.mp hp).2)
      (fun p hp q hq h => hTE_inj p hp q hq h) ?_
    intro t ht; obtain ⟨p, hp, hpt⟩ := hex_ent t ht
    exact ⟨p, mem_filter.mpr ⟨List.mem_toFinset.mpr hp, hpt.symm ▸ ht⟩, hpt⟩
  -- Prove HasListColor on TE!
  let adj : Entry → Entry → Prop := fun p q => p ≠ q ∧ interOk p q = true
  have hlist_ok : HasListColor adj entryToCols TE := by
    by_contra hno
    obtain ⟨S, hSTE, hSne, hSno, hSlt⟩ := minimal_non_list_colorable_hall adj (fun u h => h.1 rfl) entryToCols TE hno
    have hS_le5 : S.card ≤ 5 := (card_le_card hSTE).trans (by omega)
    have hU_pos : 1 ≤ (S.biUnion entryToCols).card := by
      obtain ⟨p, hpS⟩ := hSne
      have hwp := hwf_p p (hTE_sub p (hSTE hpS))
      obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil p.cols hwp.2.2.2.1
      have hc7 : c < 7 := hwp.2.2.2.2 c hc
      exact card_pos.mpr ⟨⟨c, hc7⟩, mem_biUnion.mpr ⟨p, hpS, mem_filter.mpr ⟨mem_univ _, (memNat_iff c p.cols).mpr hc⟩⟩⟩
    have hS_ge2 : 2 ≤ S.card := by omega
    let r := S.card - 1
    have hr_mem : r ∈ ([1, 2, 3, 4] : List Nat) := by
      have : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases this with h | h | h | h <;> simp [h]
    obtain ⟨u, hu_sub, hu_len, hu_cov⟩ := pad_colors_sublist (S.biUnion entryToCols) (by omega : (S.biUnion entryToCols).card ≤ r) (by omega)
    have hu_k : u ∈ kSubsets r [0, 1, 2, 3, 4, 5, 6] := mem_kSubsets_of_sublist hu_sub hu_len
    have hchk_u : checkSub (r + 1) [] (filterSub u ent) = true := List.all_eq_true.mp (hchk r hr_mem) u hu_k
    have hS_in_f : ∀ p ∈ S, p ∈ filterSub u ent := fun p hp => by
      rw [mem_filterSub]
      refine ⟨hTE_sub p (hSTE hp), fun c hc => ?_⟩
      have hc7 : c < 7 := (hwf_p p (hTE_sub p (hSTE hp))).2.2.2.2 c hc
      exact hu_cov ⟨c, hc7⟩ (mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨mem_univ _, (memNat_iff c p.cols).mpr hc⟩⟩)
    have hnd_f : (filterSub u ent).Nodup := (nodup_of_entNodup hnd_e).sublist (filterSub_sublist u ent)
    obtain ⟨SL, hSL_sub, hSL_nd, hSL_mem, hSL_len⟩ := exists_sublist_of_subset hS_in_f hnd_f
    have hSL_lin : ∀ p ∈ SL, ∀ q ∈ SL, p ≠ q → linOk p q = true := fun p hp q hq hne => by
      have hpS := (hSL_mem p).mp hp; have hqS := (hSL_mem q).mp hq
      have hwp := hwf_p p (hTE_sub p (hSTE hpS))
      have hwq := hwf_p q (hTE_sub q (hSTE hqS))
      rw [linOk, Nat.ble_eq, interCnt_eq_card_inter p q ⟨hwp.1, hwp.2.1, hwp.2.2.1⟩ ⟨hwq.1, hwq.2.1, hwq.2.2.1⟩]
      have hset_ne : entryToSet p ≠ entryToSet q := fun h => hne (hTE_inj p (hSTE hpS) q (hSTE hqS) h)
      exact hlin _ (mem_filter.mp (mem_filter.mp (hSTE hpS)).2).1 _ (mem_filter.mp (mem_filter.mp (hSTE hqS)).2).1 hset_ne
    have hcc := checkSub_sound (filterSub u ent) (r + 1) [] hchk_u SL hSL_sub hSL_nd (by omega)
      (fun _ _ _ h => (List.not_mem_nil h).elim) hSL_lin
    rw [List.append_nil] at hcc
    obtain ⟨f, _, hf_col, hf_adj, _⟩ := canColor_sound SL.reverse []
      (fun p hp => (hwf_p p (hTE_sub p (hSTE ((hSL_mem p).mp (List.mem_reverse.mp hp))))).2.2.2.2)
      (List.nodup_reverse.mpr hSL_nd) (fun _ _ _ h => (List.not_mem_nil h).elim)
      (fun _ h => (List.not_mem_nil h).elim) List.nodup_nil hcc
    refine hSno ⟨f, fun p hp => ?_, fun p hp q hq hadj => ?_⟩
    · exact mem_filter.mpr ⟨mem_univ _, (memNat_iff _ _).mpr (hf_col p (List.mem_reverse.mpr ((hSL_mem p).mpr hp)))⟩
    · exact hf_adj p (List.mem_reverse.mpr ((hSL_mem p).mpr hp)) q (List.mem_reverse.mpr ((hSL_mem q).mpr hq)) hadj.1 hadj.2
  -- Turn HasListColor on TE into a proper 7-coloring of L3!
  obtain ⟨f, hf1, hf2⟩ := hlist_ok
  have hcol_disj : ∀ p ∈ TE, Disjoint (entryToSet p) (target (f p)) := fun p hp => by
    have hfp_mem : (f p).val ∈ p.cols := (memNat_iff _ _).mp (mem_filter.mp (hf1 p hp)).2
    have hv := List.all_eq_true.mp hval p (hTE_sub p hp)
    simp only [entryValidList, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hv
    have hvc := hv (f p).val (List.mem_range.mpr (f p).isLt)
    have htrue : memNat (f p).val p.cols = true := (memNat_iff _ _).mpr hfp_mem
    rw [htrue, Bool.true_beq] at hvc
    have hwp := hwf_p p (hTE_sub p hp)
    have hset : entryToSet p = {⟨p.a, by omega⟩, ⟨p.b, by omega⟩, ⟨p.c, by omega⟩} := by
      ext v; simp [entryToSet, Fin.ext_iff]
    rw [hset]
    exact (listDisj_iff ⟨p.a, by omega⟩ ⟨p.b, by omega⟩ ⟨p.c, by omega⟩ hwp.1 hwp.2.1
      _ (hnd_b (f p)) (hlt_b (f p)) _ (hmem (f p))).mp hvc
  refine ⟨fun A => if h4 : A.1.card = 4 then
      (mem_image.mp (hL4_eq ▸ mem_filter.mpr ⟨A.2, h4⟩)).choose
    else
      f (hex_ent A.1 (mem_filter.mpr ⟨A.2, (hL3_34 A.1 A.2).resolve_right h4⟩)).choose, ?_⟩
  intro A B hAB hne
  by_cases hA4 : A.1.card = 4 <;> by_cases hB4 : B.1.card = 4
  · simp only [dif_pos hA4, dif_pos hB4]
    intro heq
    have hAeq := (mem_image.mp (hL4_eq ▸ mem_filter.mpr ⟨A.2, hA4⟩)).choose_spec.2
    have hBeq := (mem_image.mp (hL4_eq ▸ mem_filter.mpr ⟨B.2, hB4⟩)).choose_spec.2
    exact hAB (Subtype.ext (hAeq.symm.trans ((congrArg target heq).trans hBeq)))
  · simp only [dif_pos hA4, dif_neg hB4]
    intro heq
    set i := (mem_image.mp (hL4_eq ▸ mem_filter.mpr ⟨A.2, hA4⟩)).choose
    have hAi : target i = A.1 := (mem_image.mp (hL4_eq ▸ mem_filter.mpr ⟨A.2, hA4⟩)).choose_spec.2
    have hBT : B.1 ∈ T := mem_filter.mpr ⟨B.2, (hL3_34 B.1 B.2).resolve_right hB4⟩
    set p := (hex_ent B.1 hBT).choose
    have hp_ent : p ∈ ent := (hex_ent B.1 hBT).choose_spec.1
    have hp_set : entryToSet p = B.1 := (hex_ent B.1 hBT).choose_spec.2
    have hpTE : p ∈ TE := mem_filter.mpr ⟨List.mem_toFinset.mpr hp_ent, hp_set.symm ▸ hBT⟩
    have hdj := hcol_disj p hpTE
    rw [hp_set, ← heq, hAi] at hdj
    exact (Finset.not_disjoint_iff.mpr (by obtain ⟨v, hv⟩ := hne; exact ⟨v, (mem_inter.mp hv).2, (mem_inter.mp hv).1⟩)) hdj
  · simp only [dif_neg hA4, dif_pos hB4]
    intro heq
    set i := (mem_image.mp (hL4_eq ▸ mem_filter.mpr ⟨B.2, hB4⟩)).choose
    have hBi : target i = B.1 := (mem_image.mp (hL4_eq ▸ mem_filter.mpr ⟨B.2, hB4⟩)).choose_spec.2
    have hAT : A.1 ∈ T := mem_filter.mpr ⟨A.2, (hL3_34 A.1 A.2).resolve_right hA4⟩
    set p := (hex_ent A.1 hAT).choose
    have hp_ent : p ∈ ent := (hex_ent A.1 hAT).choose_spec.1
    have hp_set : entryToSet p = A.1 := (hex_ent A.1 hAT).choose_spec.2
    have hpTE : p ∈ TE := mem_filter.mpr ⟨List.mem_toFinset.mpr hp_ent, hp_set.symm ▸ hAT⟩
    have hdj := hcol_disj p hpTE
    rw [hp_set, heq, hBi] at hdj
    exact (Finset.not_disjoint_iff.mpr (by obtain ⟨v, hv⟩ := hne; exact ⟨v, (mem_inter.mp hv).1, (mem_inter.mp hv).2⟩)) hdj
  · simp only [dif_neg hA4, dif_neg hB4]
    have hAT : A.1 ∈ T := mem_filter.mpr ⟨A.2, (hL3_34 A.1 A.2).resolve_right hA4⟩
    have hBT : B.1 ∈ T := mem_filter.mpr ⟨B.2, (hL3_34 B.1 B.2).resolve_right hB4⟩
    set p := (hex_ent A.1 hAT).choose
    set q := (hex_ent B.1 hBT).choose
    have hpTE : p ∈ TE := mem_filter.mpr ⟨List.mem_toFinset.mpr (hex_ent A.1 hAT).choose_spec.1,
      (hex_ent A.1 hAT).choose_spec.2.symm ▸ hAT⟩
    have hqTE : q ∈ TE := mem_filter.mpr ⟨List.mem_toFinset.mpr (hex_ent B.1 hBT).choose_spec.1,
      (hex_ent B.1 hBT).choose_spec.2.symm ▸ hBT⟩
    have hpq : p ≠ q := fun h => hAB (Subtype.ext ((hex_ent A.1 hAT).choose_spec.2.symm.trans
      ((congrArg entryToSet h).trans (hex_ent B.1 hBT).choose_spec.2)))
    have hwp := hwf_p p (hTE_sub p hpTE)
    have hwq := hwf_p q (hTE_sub q hqTE)
    have hinter : interOk p q = true := by
      rw [interOk, Bool.not_eq_true', Bool.eq_false_iff]
      intro h0
      have h0' := Nat.eq_of_beq_eq_true h0
      rw [interCnt_eq_card_inter p q ⟨hwp.1, hwp.2.1, hwp.2.2.1⟩ ⟨hwq.1, hwq.2.1, hwq.2.2.1⟩,
        (hex_ent A.1 hAT).choose_spec.2, (hex_ent B.1 hBT).choose_spec.2] at h0'
      exact Finset.card_ne_zero.mpr hne h0'
    exact hf2 p hpTE q hqTE ⟨hpq, hinter⟩

lemma target_inj_A : Function.Injective target_A := by decide
lemma target_inj_B : Function.Injective target_B := by decide
lemma target_inj_C0 : Function.Injective target_C0 := by decide
lemma target_inj_C1 : Function.Injective target_C1 := by decide

/-- Explicit 7-coloring for the unique Case `C0` exception (`S ⊆ exc_C0`, separating `target_C0 5` and `target_C0 6`). -/
def excC0_blk : Fin 12 → Finset (Fin 13)
  | 0 => target_C0 0 | 1 => target_C0 1 | 2 => target_C0 2
  | 3 => target_C0 3 | 4 => target_C0 4 | 5 => target_C0 5
  | 6 => target_C0 6 | 7 => {0, 9, 11}  | 8 => {1, 8, 10}
  | 9 => {3, 5, 11}  | 10 => {4, 5, 10} | 11 => {6, 10, 11}

def excC0_c : Fin 12 → Fin 7
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 6
  | 7 => 6 | 8 => 6 | 9 => 2 | 10 => 4 | 11 => 5

lemma excC0_blk_proper :
    ∀ i j : Fin 12, i ≠ j → (excC0_blk i ∩ excC0_blk j).Nonempty → excC0_c i ≠ excC0_c j := by decide

lemma excC0_blk_inj : Function.Injective excC0_blk := by decide

lemma isExcC0_mem_univ (p : Entry) (h : isExcC0 p = true) :
    ∃ i : Fin 12, excC0_blk i = entryToSet p := by
  rcases p with ⟨a, b, c, cols⟩
  simp only [isExcC0, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
  rcases h with (((⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩
  · exact ⟨7, by ext v; fin_cases v <;> simp [excC0_blk, entryToSet]⟩
  · exact ⟨8, by ext v; fin_cases v <;> simp [excC0_blk, entryToSet]⟩
  · exact ⟨9, by ext v; fin_cases v <;> simp [excC0_blk, entryToSet]⟩
  · exact ⟨10, by ext v; fin_cases v <;> simp [excC0_blk, entryToSet]⟩
  · exact ⟨11, by ext v; fin_cases v <;> simp [excC0_blk, entryToSet]⟩

/-- Generic bridge for Case `C` (`isC = true`): colors `target 0..4 → 0..4`, `target 5, 6 → 5`,
and triples from `entryToCols` (always containing `6`). Allows `exc_C0` fallback when `allowExc = true`. -/
lemma color7_concrete_C (target : Fin 7 → Finset (Fin 13)) (targetList : List (List Nat))
    (ent : List Entry) (allowExc : Bool)
    (hmem : ∀ (i : Fin 7) (v : Fin 13), v ∈ target i ↔ v.val ∈ targetList.getD i.val [])
    (hcard4 : ∀ i : Fin 7, (target i).card = 4)
    (hinj_t : Function.Injective target)
    (hdisj56 : Disjoint (target 5) (target 6))
    (hnd_b : ∀ i : Fin 7, (targetList.getD i.val []).Nodup)
    (hlt_b : ∀ i : Fin 7, ∀ x ∈ targetList.getD i.val [], x < 13)
    (hlen_b : targetList.length = 7)
    (hwf : ent.all entryWellFormed = true)
    (hnd_e : entNodup ent = true)
    (hcov : allTriInEnt targetList ent = true)
    (hval : ent.all (entryValidList targetList true) = true)
    (hchk123 : ∀ r ∈ ([1, 2, 3] : List Nat), checkRC r ent = true)
    (hchk4 : if allowExc then checkRC0 4 ent = true else checkRC 4 ent = true)
    (hTargetC0 : allowExc = true → target = target_C0)
    (L3 : Finset (Finset (Fin 13)))
    (hL3_le : L3.card ≤ 12)
    (hL4_eq : L3.filter (fun b => b.card = 4) = univ.image target)
    (hL3_34 : ∀ b ∈ L3, b.card = 3 ∨ b.card = 4)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1) :
    ∃ c3 : ↥L3 → Fin 7, ∀ A B : ↥L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
  classical
  have hwf_p : ∀ p ∈ ent, p.a < p.b ∧ p.b < p.c ∧ p.c < 13 ∧ p.cols ≠ [] ∧ ∀ c ∈ p.cols, c < 7 := by
    intro p hp
    have h := List.all_eq_true.mp hwf p hp
    simp only [entryWellFormed, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq,
      List.isEmpty_eq_false_iff, List.all_eq_true] at h
    exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, fun c hc => h.2 c hc⟩
  have h6_in : ∀ p ∈ ent, (6 : Fin 7) ∈ entryToCols p := fun p hp => by
    have hv := List.all_eq_true.mp hval p hp
    simp only [entryValidList, ↓reduceIte, List.all_eq_true] at hv
    have hv6 := hv 6 (List.mem_range.mpr (by omega))
    simp only [Nat.beq_refl, ↓reduceIte] at hv6
    exact mem_filter.mpr ⟨mem_univ _, hv6⟩
  let T := L3.filter fun b => b.card = 3
  have hT_le5 : T.card ≤ 5 := by
    have hdisj : Disjoint T (L3.filter fun b => b.card = 4) := disjoint_left.mpr fun b h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hun : T ∪ L3.filter (fun b => b.card = 4) = L3 := by
      ext b; simp only [T, mem_union, mem_filter]
      exact ⟨fun h => h.elim And.left And.left, fun hb => by rcases hL3_34 b hb with h | h; exact Or.inl ⟨hb, h⟩; exact Or.inr ⟨hb, h⟩⟩
    have h7 : (univ.image target).card = 7 := by
      rw [card_image_of_injective _ hinj_t, card_univ, Fintype.card_fin]
    have h1 := card_union_of_disjoint hdisj
    rw [hun, hL4_eq, h7] at h1; omega
  have hex_ent : ∀ t ∈ T, ∃ p ∈ ent, entryToSet p = t := by
    intro t ht
    have htL : t ∈ L3 := (mem_filter.mp ht).1
    have ht3 : t.card = 3 := (mem_filter.mp ht).2
    obtain ⟨a, b, c, hab, hbc, rfl⟩ := finset_card3_sorted t ht3
    have hblk : blockHitsLe1 a.val b.val c.val targetList = true := by
      rw [blockHitsLe1, List.all_eq_true]
      intro blk hblk_mem
      obtain ⟨k, hk_lt, rfl⟩ := List.mem_iff_getElem.mp hblk_mem
      have hk7 : k < 7 := hlen_b ▸ hk_lt
      have hget : targetList[k]'hk_lt = targetList.getD k [] := by simp [List.getD_eq_getElem?_getD, hk_lt]
      rw [hget, Nat.ble_eq, listHitCnt_eq_card_inter a b c hab hbc _ (hnd_b ⟨k, hk7⟩) (hlt_b ⟨k, hk7⟩) _ (hmem ⟨k, hk7⟩)]
      have hbiL : target ⟨k, hk7⟩ ∈ L3 := (mem_filter.mp (hL4_eq.symm ▸ mem_image_of_mem target (mem_univ _))).1
      have hne : ({a, b, c} : Finset (Fin 13)) ≠ target ⟨k, hk7⟩ := fun h => by
        have h4 := hcard4 ⟨k, hk7⟩; rw [← h] at h4; omega
      exact hlin _ htL _ hbiL hne
    have hhas : hasTri a.val b.val c.val ent = true := by
      have h1 := List.all_eq_true.mp hcov a.val (List.mem_range.mpr a.isLt)
      have h2 := List.all_eq_true.mp h1 b.val (List.mem_range.mpr b.isLt)
      have h3 := List.all_eq_true.mp h2 c.val (List.mem_range.mpr c.isLt)
      have hcond : (Nat.blt a.val b.val && Nat.blt b.val c.val && blockHitsLe1 a.val b.val c.val targetList) = true := by
        simp [Nat.blt_eq, hab, hbc, hblk]
      rwa [if_pos hcond] at h3
    rw [hasTri, List.any_eq_true] at hhas
    obtain ⟨p, hpent, hpeq⟩ := hhas
    simp only [Bool.and_eq_true, Nat.beq_eq] at hpeq
    refine ⟨p, hpent, ?_⟩
    ext v; simp [entryToSet, hpeq.1.1, hpeq.1.2, hpeq.2, Fin.ext_iff]
  let TE : Finset Entry := ent.toFinset.filter fun p => entryToSet p ∈ T
  have hTE_sub : ∀ p ∈ TE, p ∈ ent := fun p hp => List.mem_toFinset.mp (mem_filter.mp hp).1
  have hTE_inj : ∀ p ∈ TE, ∀ q ∈ TE, entryToSet p = entryToSet q → p = q := by
    intro p hp q hq heq
    have hwp := hwf_p p (hTE_sub p hp)
    have hwq := hwf_p q (hTE_sub q hq)
    have hpm : ∀ x, x ∈ entryToSet p ↔ x.val = p.a ∨ x.val = p.b ∨ x.val = p.c := fun x => by simp [entryToSet]
    have hqm : ∀ x, x ∈ entryToSet q ↔ x.val = q.a ∨ x.val = q.b ∨ x.val = q.c := fun x => by simp [entryToSet]
    have hpa : p.a = q.a ∨ p.a = q.b ∨ p.a = q.c := (hqm ⟨p.a, by omega⟩).mp (heq ▸ (hpm ⟨p.a, by omega⟩).mpr (Or.inl rfl))
    have hpb : p.b = q.a ∨ p.b = q.b ∨ p.b = q.c := (hqm ⟨p.b, by omega⟩).mp (heq ▸ (hpm ⟨p.b, by omega⟩).mpr (Or.inr (Or.inl rfl)))
    have hpc : p.c = q.a ∨ p.c = q.b ∨ p.c = q.c := (hqm ⟨p.c, by omega⟩).mp (heq ▸ (hpm ⟨p.c, by omega⟩).mpr (Or.inr (Or.inr rfl)))
    have hqa : q.a = p.a ∨ q.a = p.b ∨ q.a = p.c := (hpm ⟨q.a, by omega⟩).mp (heq.symm ▸ (hqm ⟨q.a, by omega⟩).mpr (Or.inl rfl))
    exact ent_entry_unique_triple hnd_e p (hTE_sub p hp) q (hTE_sub q hq) (by omega) (by omega) (by omega)
  have hTE_card : TE.card = T.card := by
    refine Finset.card_bij (fun p _ => entryToSet p) (fun p hp => (mem_filter.mp hp).2)
      (fun p hp q hq h => hTE_inj p hp q hq h) ?_
    intro t ht; obtain ⟨p, hp, hpt⟩ := hex_ent t ht
    exact ⟨p, mem_filter.mpr ⟨List.mem_toFinset.mpr hp, hpt.symm ▸ ht⟩, hpt⟩
  let adj : Entry → Entry → Prop := fun p q => p ≠ q ∧ interOk p q = true
  by_cases hlist_ok : HasListColor adj entryToCols TE
  · -- Normal Case C coloring: target 0..4 → 0..4, target 5, 6 → 5, triples → f p!
    obtain ⟨f, hf1, hf2⟩ := hlist_ok
    have hcol_disj : ∀ p ∈ TE, ∀ i : Fin 7, (if i = 6 then (5 : Fin 7) else i) = f p →
        Disjoint (entryToSet p) (target i) := fun p hp i hi => by
      have hfp_mem : (f p).val ∈ p.cols := (memNat_iff _ _).mp (mem_filter.mp (hf1 p hp)).2
      have htrue : memNat (f p).val p.cols = true := (memNat_iff _ _).mpr hfp_mem
      have hv := List.all_eq_true.mp hval p (hTE_sub p hp)
      simp only [entryValidList, ↓reduceIte, List.all_eq_true] at hv
      have hwp := hwf_p p (hTE_sub p hp)
      have hset : entryToSet p = {⟨p.a, by omega⟩, ⟨p.b, by omega⟩, ⟨p.c, by omega⟩} := by
        ext v; simp [entryToSet, Fin.ext_iff]
      rw [hset]
      by_cases hi56 : i = 5 ∨ i = 6
      · have hfp5 : f p = 5 := by rcases hi56 with rfl | rfl <;> simp at hi <;> exact hi.symm
        have hv5 := hv 5 (List.mem_range.mpr (by omega))
        simp only [show Nat.beq 5 6 = false from rfl, show Nat.beq 5 5 = true from rfl,
          Bool.false_eq_true, ↓reduceIte] at hv5
        rw [hfp5] at htrue; change memNat 5 p.cols = true at htrue
        rw [htrue, Bool.true_beq, Bool.and_eq_true] at hv5
        rcases hi56 with rfl | rfl
        · exact (listDisj_iff ⟨p.a, by omega⟩ ⟨p.b, by omega⟩ ⟨p.c, by omega⟩ hwp.1 hwp.2.1
            _ (hnd_b 5) (hlt_b 5) _ (hmem 5)).mp hv5.1
        · exact (listDisj_iff ⟨p.a, by omega⟩ ⟨p.b, by omega⟩ ⟨p.c, by omega⟩ hwp.1 hwp.2.1
            _ (hnd_b 6) (hlt_b 6) _ (hmem 6)).mp hv5.2
      · push Not at hi56
        have hfpi : f p = i := by rw [if_neg hi56.2] at hi; exact hi.symm
        have hvi := hv i.val (List.mem_range.mpr i.isLt)
        have hb6 : Nat.beq i.val 6 = false := by
          cases h : Nat.beq i.val 6; rfl; exfalso; exact hi56.2 (Fin.ext (Nat.eq_of_beq_eq_true h))
        have hb5 : Nat.beq i.val 5 = false := by
          cases h : Nat.beq i.val 5; rfl; exfalso; exact hi56.1 (Fin.ext (Nat.eq_of_beq_eq_true h))
        rw [hb6, hb5] at hvi; simp only [Bool.false_eq_true, ↓reduceIte] at hvi
        rw [hfpi] at htrue; rw [htrue, Bool.true_beq] at hvi
        exact (listDisj_iff ⟨p.a, by omega⟩ ⟨p.b, by omega⟩ ⟨p.c, by omega⟩ hwp.1 hwp.2.1
          _ (hnd_b i) (hlt_b i) _ (hmem i)).mp hvi
    refine ⟨fun A => if h4 : A.1.card = 4 then
        let i := (mem_image.mp (hL4_eq ▸ mem_filter.mpr ⟨A.2, h4⟩)).choose
        if i = 6 then 5 else i
      else
        f (hex_ent A.1 (mem_filter.mpr ⟨A.2, (hL3_34 A.1 A.2).resolve_right h4⟩)).choose, ?_⟩
    intro A B hAB hne
    by_cases hA4 : A.1.card = 4 <;> by_cases hB4 : B.1.card = 4
    · simp only [dif_pos hA4, dif_pos hB4]
      set i := (mem_image.mp (hL4_eq ▸ mem_filter.mpr ⟨A.2, hA4⟩)).choose
      set j := (mem_image.mp (hL4_eq ▸ mem_filter.mpr ⟨B.2, hB4⟩)).choose
      have hAi : target i = A.1 := (mem_image.mp (hL4_eq ▸ mem_filter.mpr ⟨A.2, hA4⟩)).choose_spec.2
      have hBj : target j = B.1 := (mem_image.mp (hL4_eq ▸ mem_filter.mpr ⟨B.2, hB4⟩)).choose_spec.2
      intro heq
      have hij : i ≠ j := fun h => hAB (Subtype.ext (hAi.symm.trans ((congrArg target h).trans hBj)))
      by_cases hi6 : i = 6 <;> by_cases hj6 : j = 6
      · exact hij (hi6.trans hj6.symm)
      · rw [if_pos hi6, if_neg hj6] at heq
        rw [hi6] at hAi; rw [← heq] at hBj
        exact (Finset.not_disjoint_iff.mpr (by obtain ⟨v, hv⟩ := hne; rw [← hAi, ← hBj] at hv; exact ⟨v, (mem_inter.mp hv).2, (mem_inter.mp hv).1⟩)) hdisj56
      · rw [if_neg hi6, if_pos hj6] at heq
        rw [hj6] at hBj; rw [heq] at hAi
        exact (Finset.not_disjoint_iff.mpr (by obtain ⟨v, hv⟩ := hne; rw [← hAi, ← hBj] at hv; exact ⟨v, (mem_inter.mp hv).1, (mem_inter.mp hv).2⟩)) hdisj56
      · rw [if_neg hi6, if_neg hj6] at heq; exact hij heq
    · simp only [dif_pos hA4, dif_neg hB4]
      intro heq
      set i := (mem_image.mp (hL4_eq ▸ mem_filter.mpr ⟨A.2, hA4⟩)).choose
      have hAi : target i = A.1 := (mem_image.mp (hL4_eq ▸ mem_filter.mpr ⟨A.2, hA4⟩)).choose_spec.2
      have hBT : B.1 ∈ T := mem_filter.mpr ⟨B.2, (hL3_34 B.1 B.2).resolve_right hB4⟩
      set p := (hex_ent B.1 hBT).choose
      have hpTE : p ∈ TE := mem_filter.mpr ⟨List.mem_toFinset.mpr (hex_ent B.1 hBT).choose_spec.1,
        (hex_ent B.1 hBT).choose_spec.2.symm ▸ hBT⟩
      have hdj := hcol_disj p hpTE i heq
      rw [(hex_ent B.1 hBT).choose_spec.2, hAi] at hdj
      exact (Finset.not_disjoint_iff.mpr (by obtain ⟨v, hv⟩ := hne; exact ⟨v, (mem_inter.mp hv).2, (mem_inter.mp hv).1⟩)) hdj
    · simp only [dif_neg hA4, dif_pos hB4]
      intro heq
      set i := (mem_image.mp (hL4_eq ▸ mem_filter.mpr ⟨B.2, hB4⟩)).choose
      have hBi : target i = B.1 := (mem_image.mp (hL4_eq ▸ mem_filter.mpr ⟨B.2, hB4⟩)).choose_spec.2
      have hAT : A.1 ∈ T := mem_filter.mpr ⟨A.2, (hL3_34 A.1 A.2).resolve_right hA4⟩
      set p := (hex_ent A.1 hAT).choose
      have hpTE : p ∈ TE := mem_filter.mpr ⟨List.mem_toFinset.mpr (hex_ent A.1 hAT).choose_spec.1,
        (hex_ent A.1 hAT).choose_spec.2.symm ▸ hAT⟩
      have hdj := hcol_disj p hpTE i heq.symm
      rw [(hex_ent A.1 hAT).choose_spec.2, hBi] at hdj
      exact (Finset.not_disjoint_iff.mpr (by obtain ⟨v, hv⟩ := hne; exact ⟨v, (mem_inter.mp hv).1, (mem_inter.mp hv).2⟩)) hdj
    · simp only [dif_neg hA4, dif_neg hB4]
      have hAT : A.1 ∈ T := mem_filter.mpr ⟨A.2, (hL3_34 A.1 A.2).resolve_right hA4⟩
      have hBT : B.1 ∈ T := mem_filter.mpr ⟨B.2, (hL3_34 B.1 B.2).resolve_right hB4⟩
      set p := (hex_ent A.1 hAT).choose
      set q := (hex_ent B.1 hBT).choose
      have hpTE : p ∈ TE := mem_filter.mpr ⟨List.mem_toFinset.mpr (hex_ent A.1 hAT).choose_spec.1,
        (hex_ent A.1 hAT).choose_spec.2.symm ▸ hAT⟩
      have hqTE : q ∈ TE := mem_filter.mpr ⟨List.mem_toFinset.mpr (hex_ent B.1 hBT).choose_spec.1,
        (hex_ent B.1 hBT).choose_spec.2.symm ▸ hBT⟩
      have hpq : p ≠ q := fun h => hAB (Subtype.ext ((hex_ent A.1 hAT).choose_spec.2.symm.trans
        ((congrArg entryToSet h).trans (hex_ent B.1 hBT).choose_spec.2)))
      have hwp := hwf_p p (hTE_sub p hpTE)
      have hwq := hwf_p q (hTE_sub q hqTE)
      have hinter : interOk p q = true := by
        rw [interOk, Bool.not_eq_true', Bool.eq_false_iff]
        intro h0
        have h0' := Nat.eq_of_beq_eq_true h0
        rw [interCnt_eq_card_inter p q ⟨hwp.1, hwp.2.1, hwp.2.2.1⟩ ⟨hwq.1, hwq.2.1, hwq.2.2.1⟩,
          (hex_ent A.1 hAT).choose_spec.2, (hex_ent B.1 hBT).choose_spec.2] at h0'
        exact Finset.card_ne_zero.mpr hne h0'
      exact hf2 p hpTE q hqTE ⟨hpq, hinter⟩
  · -- List-coloring failed: must be allowExc = true and S = TE ⊆ exc_C0!
    obtain ⟨S, hSTE, hSne, hSno, hSlt⟩ := minimal_non_list_colorable_hall adj (fun u h => h.1 rfl) entryToCols TE hlist_ok
    have hS_le5 : S.card ≤ 5 := (card_le_card hSTE).trans (by omega)
    have h6_mem : (6 : Fin 7) ∈ S.biUnion entryToCols := by
      obtain ⟨p, hpS⟩ := hSne
      exact mem_biUnion.mpr ⟨p, hpS, h6_in p (hTE_sub p (hSTE hpS))⟩
    have hU_pos : 1 ≤ (S.biUnion entryToCols).card := card_pos.mpr ⟨6, h6_mem⟩
    have hS_ge2 : 2 ≤ S.card := by omega
    let r := S.card - 1
    obtain ⟨u, hu_sub, hu_len, hu_cov⟩ := pad_colors_sublist_C (S.biUnion entryToCols) h6_mem
      (by omega : (S.biUnion entryToCols).card ≤ r) (by omega)
    have hu_k : u ∈ kSubsets (r - 1) [0, 1, 2, 3, 4, 5] := mem_kSubsets_of_sublist hu_sub hu_len
    have hS_in_f : ∀ p ∈ S, p ∈ filterSub (6 :: u) ent := fun p hp => by
      rw [mem_filterSub]
      refine ⟨hTE_sub p (hSTE hp), fun c hc => ?_⟩
      have hc7 : c < 7 := (hwf_p p (hTE_sub p (hSTE hp))).2.2.2.2 c hc
      exact hu_cov ⟨c, hc7⟩ (mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨mem_univ _, (memNat_iff c p.cols).mpr hc⟩⟩)
    have hnd_f : (filterSub (6 :: u) ent).Nodup := (nodup_of_entNodup hnd_e).sublist (filterSub_sublist (6 :: u) ent)
    obtain ⟨SL, hSL_sub, hSL_nd, hSL_mem, hSL_len⟩ := exists_sublist_of_subset hS_in_f hnd_f
    have hSL_lin : ∀ p ∈ SL, ∀ q ∈ SL, p ≠ q → linOk p q = true := fun p hp q hq hne => by
      have hpS := (hSL_mem p).mp hp; have hqS := (hSL_mem q).mp hq
      have hwp := hwf_p p (hTE_sub p (hSTE hpS))
      have hwq := hwf_p q (hTE_sub q (hSTE hqS))
      rw [linOk, Nat.ble_eq, interCnt_eq_card_inter p q ⟨hwp.1, hwp.2.1, hwp.2.2.1⟩ ⟨hwq.1, hwq.2.1, hwq.2.2.1⟩]
      have hset_ne : entryToSet p ≠ entryToSet q := fun h => hne (hTE_inj p (hSTE hpS) q (hSTE hqS) h)
      exact hlin _ (mem_filter.mp (mem_filter.mp (hSTE hpS)).2).1 _ (mem_filter.mp (mem_filter.mp (hSTE hqS)).2).1 hset_ne
    have hcontrad_of_cc : canColor (SL.reverse ++ []) [] = true → False := fun hcc => by
      rw [List.append_nil] at hcc
      obtain ⟨f, _, hf_col, hf_adj, _⟩ := canColor_sound SL.reverse []
        (fun p hp => (hwf_p p (hTE_sub p (hSTE ((hSL_mem p).mp (List.mem_reverse.mp hp))))).2.2.2.2)
        (List.nodup_reverse.mpr hSL_nd) (fun _ _ _ h => (List.not_mem_nil h).elim)
        (fun _ h => (List.not_mem_nil h).elim) List.nodup_nil hcc
      exact hSno ⟨f,
        fun p hp => mem_filter.mpr ⟨mem_univ _, (memNat_iff _ _).mpr (hf_col p (List.mem_reverse.mpr ((hSL_mem p).mpr hp)))⟩,
        fun p hp q hq hadj => hf_adj p (List.mem_reverse.mpr ((hSL_mem p).mpr hp)) q (List.mem_reverse.mpr ((hSL_mem q).mpr hq)) hadj.1 hadj.2⟩
    by_cases hr4 : r = 4
    · by_cases hall : allowExc = true
      · rw [if_pos hall] at hchk4
        have hchk_u : checkSubC0 (r + 1) [] (filterSub (6 :: u) ent) = true := by
          have := List.all_eq_true.mp hchk4 u (hr4 ▸ hu_k); rwa [hr4]
        rcases checkSubC0_sound (filterSub (6 :: u) ent) (r + 1) [] hchk_u SL hSL_sub hSL_nd (by omega)
            (fun _ _ _ h => (List.not_mem_nil h).elim) hSL_lin with hcc | hexc
        · exact (hcontrad_of_cc hcc).elim
        · -- Every p ∈ SL satisfies isExcC0 p = true, and S.card = 5 ≥ TE.card ⇒ S = TE!
          have hST_eq : S = TE := eq_of_subset_of_card_le hSTE (by omega)
          have htc0 : target = target_C0 := hTargetC0 hall
          have hL3_sub : ∀ b ∈ L3, ∃ i : Fin 12, excC0_blk i = b := fun b hb => by
            rcases hL3_34 b hb with hb3 | hb4
            · have hbT : b ∈ T := mem_filter.mpr ⟨hb, hb3⟩
              obtain ⟨p, hpent, hpset⟩ := hex_ent b hbT
              have hpS : p ∈ S := hST_eq.symm ▸ mem_filter.mpr ⟨List.mem_toFinset.mpr hpent, hpset.symm ▸ hbT⟩
              have hpSL : p ∈ SL.reverse ++ [] := by rw [List.append_nil, List.mem_reverse]; exact (hSL_mem p).mpr hpS
              have hp_exc : isExcC0 p = true := List.all_eq_true.mp hexc p hpSL
              obtain ⟨i, hi⟩ := isExcC0_mem_univ p hp_exc
              exact ⟨i, hi.trans hpset⟩
            · have hb4' : b ∈ univ.image target := hL4_eq ▸ mem_filter.mpr ⟨hb, hb4⟩
              rw [htc0] at hb4'
              obtain ⟨j, _, rfl⟩ := mem_image.mp hb4'
              exact ⟨⟨j.val, by omega⟩, by fin_cases j <;> rfl⟩
          refine ⟨fun A => excC0_c (hL3_sub A.1 A.2).choose, fun A B hAB hne => ?_⟩
          set i := (hL3_sub A.1 A.2).choose
          set j := (hL3_sub B.1 B.2).choose
          have hAi : excC0_blk i = A.1 := (hL3_sub A.1 A.2).choose_spec
          have hBj : excC0_blk j = B.1 := (hL3_sub B.1 B.2).choose_spec
          have hij : i ≠ j := fun h => hAB (Subtype.ext (hAi.symm.trans ((congrArg excC0_blk h).trans hBj)))
          exact excC0_blk_proper i j hij (by rw [hAi, hBj]; exact hne)
      · rw [if_neg hall] at hchk4
        have hchk_u : checkSub (r + 1) [] (filterSub (6 :: u) ent) = true := by
          have := List.all_eq_true.mp hchk4 u (hr4 ▸ hu_k); rwa [hr4]
        exact (hcontrad_of_cc (checkSub_sound (filterSub (6 :: u) ent) (r + 1) [] hchk_u SL hSL_sub hSL_nd (by omega)
          (fun _ _ _ h => (List.not_mem_nil h).elim) hSL_lin)).elim
    · have hr123 : r ∈ ([1, 2, 3] : List Nat) := by
        have : r = 1 ∨ r = 2 ∨ r = 3 := by omega
        rcases this with h | h | h <;> simp [h]
      have hchk_u : checkSub (r + 1) [] (filterSub (6 :: u) ent) = true :=
        List.all_eq_true.mp (hchk123 r hr123) u hu_k
      exact (hcontrad_of_cc (checkSub_sound (filterSub (6 :: u) ent) (r + 1) [] hchk_u SL hSL_sub hSL_nd (by omega)
        (fun _ _ _ h => (List.not_mem_nil h).elim) hSL_lin)).elim


/- ## Part 2b: Kernel rfl verification of all 16 list-coloring certificates -/

theorem ok_A_1 : checkR 1 ent_A = true := rfl
theorem ok_A_2 : checkR 2 ent_A = true := rfl
theorem ok_A_3 : checkR 3 ent_A = true := rfl
theorem ok_A_4 : checkR 4 ent_A = true := rfl

theorem ok_B_1 : checkR 1 ent_B = true := rfl
theorem ok_B_2 : checkR 2 ent_B = true := rfl
theorem ok_B_3 : checkR 3 ent_B = true := rfl
theorem ok_B_4 : checkR 4 ent_B = true := rfl

theorem ok_C1_1 : checkRC 1 ent_C1 = true := rfl
theorem ok_C1_2 : checkRC 2 ent_C1 = true := rfl
theorem ok_C1_3 : checkRC 3 ent_C1 = true := rfl
theorem ok_C1_4 : checkRC 4 ent_C1 = true := rfl

theorem ok_C0_1 : checkRC 1 ent_C0 = true := rfl
theorem ok_C0_2 : checkRC 2 ent_C0 = true := rfl
theorem ok_C0_3 : checkRC 3 ent_C0 = true := rfl
theorem ok_C0_4 : checkRC0 4 ent_C0 = true := rfl

private abbrev Block13 := Finset (Fin 13)

def mask (b : Fin 7 → Block13) (v : Fin 13) : Finset (Fin 7) :=
  univ.filter fun i : Fin 7 => v ∈ b i

lemma mem_mask {b : Fin 7 → Block13} {v : Fin 13} {i : Fin 7} : i ∈ mask b v ↔ v ∈ b i := by
  simp [mask]

lemma card4_lt4_456 : ∀ k : Fin 4, ({⟨k.val, by omega⟩, 4, 5, 6} : Finset (Fin 7)).card = 4 := by decide

lemma pair_mem_P2 : ∀ a c : Fin 7, a ∈ ({4, 5, 6} : Finset (Fin 7)) → c ∈ ({4, 5, 6} : Finset (Fin 7)) →
    a ≠ c → ({a, c} : Finset (Fin 7)) ∈ ({{4, 5}, {4, 6}, {5, 6}} : Finset (Finset (Fin 7))) := by decide

lemma pair_mem_P2_ge4 : ∀ a c : Fin 7, 4 ≤ a.val → 4 ≤ c.val → a ≠ c →
    ({a, c} : Finset (Fin 7)) ∈ ({{4, 5}, {4, 6}, {5, 6}} : Finset (Finset (Fin 7))) := by decide

lemma ne_of_mem_123 : ∀ x : Fin 7, x ∈ ({1, 2, 3} : Finset (Fin 7)) → x ≠ 0 ∧ x ≠ 4 ∧ x ≠ 5 ∧ x ≠ 6 := by decide

lemma lt4_of_mem_0123 : ∀ i : Fin 7, i ∈ ({0, 1, 2, 3} : Finset (Fin 7)) → i.val < 4 := by decide
lemma mem_0123_of_lt4 : ∀ i : Fin 7, i.val < 4 → i ∈ ({0, 1, 2, 3} : Finset (Fin 7)) := by decide
lemma mem_456_of_not_lt4 : ∀ i : Fin 7, ¬ i.val < 4 → i ∈ ({4, 5, 6} : Finset (Fin 7)) := by decide
lemma mem_123_of_lt4_ne0 : ∀ i : Fin 7, i.val < 4 → i ≠ 0 → i ∈ ({1, 2, 3} : Finset (Fin 7)) := by decide
lemma lt4_of_mem_123 : ∀ i : Fin 7, i ∈ ({1, 2, 3} : Finset (Fin 7)) → i.val < 4 := by decide
lemma lt5_of_mem_01234 : ∀ x : Fin 7, x ∈ ({0, 1, 2, 3, 4} : Finset (Fin 7)) → x.val < 5 := by decide
lemma mem_01234_of_ne56 : ∀ x : Fin 7, x ≠ 5 → x ≠ 6 → x ∈ ({0, 1, 2, 3, 4} : Finset (Fin 7)) := by decide
lemma eq_5_or_6_of_not_lt5 : ∀ i : Fin 7, ¬ i.val < 5 → i = 5 ∨ i = 6 := by decide

lemma perm7_inj_list (l : List (Fin 7)) (hlen : l.length = 7) (hnd : l.Nodup) :
    Function.Injective (fun i : Fin 7 => l.get ⟨i.val, by omega⟩) := fun i j h =>
  Fin.ext (by have := congrArg Fin.val ((List.Nodup.get_inj_iff hnd).mp h); simpa using this)

lemma mask_A_inj : Function.Injective (mask target_A) := by decide
lemma mask_B_inj : Function.Injective (mask target_B) := by decide
lemma mask_C1_inj : Function.Injective (mask target_C1) := by decide
lemma mask_C0_inj : Function.Injective (mask target_C0) := by decide

lemma lin_A : ∀ i j : Fin 7, i ≠ j → (target_A i ∩ target_A j).card ≤ 1 := by decide
lemma lin_B : ∀ i j : Fin 7, i ≠ j → (target_B i ∩ target_B j).card ≤ 1 := by decide
lemma lin_C1 : ∀ i j : Fin 7, i ≠ j → (target_C1 i ∩ target_C1 j).card ≤ 1 := by decide
lemma lin_C0 : ∀ i j : Fin 7, i ≠ j → (target_C0 i ∩ target_C0 j).card ≤ 1 := by decide

lemma card4_A : ∀ i : Fin 7, (target_A i).card = 4 := by decide
lemma card4_B : ∀ i : Fin 7, (target_B i).card = 4 := by decide
lemma card4_C1 : ∀ i : Fin 7, (target_C1 i).card = 4 := by decide
lemma card4_C0 : ∀ i : Fin 7, (target_C0 i).card = 4 := by decide

lemma inter_A : ∀ i j : Fin 7, i ≠ j → (target_A i ∩ target_A j).Nonempty := by decide
lemma inter_B : ∀ i j : Fin 7, i ≠ j → (target_B i ∩ target_B j).Nonempty := by decide
lemma inter_C1 : ∀ i j : Fin 7, i ≠ j → ((target_C1 i ∩ target_C1 j).Nonempty ↔ ¬((i = 5 ∧ j = 6) ∨ (i = 6 ∧ j = 5))) := by decide
lemma inter_C0 : ∀ i j : Fin 7, i ≠ j → ((target_C0 i ∩ target_C0 j).Nonempty ↔ ¬((i = 5 ∧ j = 6) ∨ (i = 6 ∧ j = 5))) := by decide

lemma ge3_card_A : (univ.filter fun w : Fin 13 => 3 ≤ (mask target_A w).card).card = 4 := by decide
lemma ge3_card_B : (univ.filter fun w : Fin 13 => 3 ≤ (mask target_B w).card).card = 6 := by decide
lemma ge3_card_C1 : (univ.filter fun w : Fin 13 => 3 ≤ (mask target_C1 w).card).card = 5 := by decide
lemma ge3_card_C0 : (univ.filter fun w : Fin 13 => 3 ≤ (mask target_C0 w).card).card = 5 := by decide

lemma mask_t_pos_A : ∀ w : Fin 13, 1 ≤ (mask target_A w).card := by decide
lemma mask_t_pos_B : ∀ w : Fin 13, 1 ≤ (mask target_B w).card := by decide
lemma mask_t_pos_C1 : ∀ w : Fin 13, 1 ≤ (mask target_C1 w).card := by decide
lemma mask_t_pos_C0 : ∀ w : Fin 13, 1 ≤ (mask target_C0 w).card := by decide

/-- If every `mask t w` appears as `mask b v`, then `b` and `t` are isomorphic via `e : Fin 13 ≃ Fin 13`. -/
lemma equiv_of_masks_cov (b t : Fin 7 → Block13)
    (hmask_t_inj : Function.Injective (mask t))
    (hcov : ∀ w : Fin 13, ∃ v : Fin 13, mask b v = mask t w) :
    ∃ e : Fin 13 ≃ Fin 13, ∀ i : Fin 7, b i = (t i).image e := by
  classical
  let f : Fin 13 → Fin 13 := fun w => (hcov w).choose
  have hf_mask : ∀ w, mask b (f w) = mask t w := fun w => (hcov w).choose_spec
  have hf_inj : Function.Injective f := fun w1 w2 h =>
    hmask_t_inj ((hf_mask w1).symm.trans ((congrArg (mask b) h).trans (hf_mask w2)))
  let e : Fin 13 ≃ Fin 13 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨e, fun i => ?_⟩
  ext v
  simp only [mem_image]
  constructor
  · intro hvi
    refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
    have h1 : i ∈ mask b v := mem_filter.mpr ⟨mem_univ i, hvi⟩
    have h2 : mask b v = mask t (e.symm v) := by
      have := hf_mask (e.symm v)
      change mask b (e (e.symm v)) = mask t (e.symm v) at this
      rwa [e.apply_symm_apply] at this
    rw [h2] at h1
    exact (mem_filter.mp h1).2
  · rintro ⟨w, hwt, rfl⟩
    have h1 : i ∈ mask t w := mem_filter.mpr ⟨mem_univ i, hwt⟩
    rw [← hf_mask w] at h1
    exact (mem_filter.mp h1).2

/-- Universal mask-extension lemma: matching only the degree `>= 3` masks and pairwise block intersections
automatically forces all 13 masks (including degree 2 and degree 1) to match! -/
lemma equiv_of_ge3_masks (b t : Fin 7 → Block13)
    (hb4 : ∀ i, (b i).card = 4) (ht4 : ∀ i, (t i).card = 4)
    (hlin_b : ∀ i j, i ≠ j → (b i ∩ b j).card ≤ 1)
    (hlin_t : ∀ i j, i ≠ j → (t i ∩ t j).card ≤ 1)
    (hmask_t_inj : Function.Injective (mask t))
    (hpair_eq : ∀ i j : Fin 7, i ≠ j → ((b i ∩ b j).Nonempty ↔ (t i ∩ t j).Nonempty))
    (hge3_sub : ∀ w : Fin 13, 3 ≤ (mask t w).card → ∃ v : Fin 13, mask b v = mask t w)
    (hge3_cnt : (univ.filter fun v : Fin 13 => 3 ≤ (mask b v).card).card =
                (univ.filter fun w : Fin 13 => 3 ≤ (mask t w).card).card)
    (hno0_b : ∀ v : Fin 13, 1 ≤ (mask b v).card)
    (hno0_t : ∀ w : Fin 13, 1 ≤ (mask t w).card) :
    ∃ e : Fin 13 ≃ Fin 13, ∀ i : Fin 7, b i = (t i).image e := by
  classical
  have hmask_b_inj2 : ∀ v1 v2 : Fin 13, 2 ≤ (mask b v1).card → mask b v1 = mask b v2 → v1 = v2 := by
    intro v1 v2 h2 heq
    obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq h2
    obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp hScard
    have hi1 : v1 ∈ b i := mem_mask.mp (hSsub (mem_insert_self i {j}))
    have hj1 : v1 ∈ b j := mem_mask.mp (hSsub (mem_insert_of_mem (mem_singleton_self j)))
    have hi2 : v2 ∈ b i := mem_mask.mp (heq ▸ hSsub (mem_insert_self i {j}))
    have hj2 : v2 ∈ b j := mem_mask.mp (heq ▸ hSsub (mem_insert_of_mem (mem_singleton_self j)))
    by_contra hne
    have hsub : ({v1, v2} : Block13) ⊆ b i ∩ b j := by
      intro x hx; rcases mem_insert.mp hx with rfl | hx
      · exact mem_inter.mpr ⟨hi1, hj1⟩
      · rw [mem_singleton.mp hx]; exact mem_inter.mpr ⟨hi2, hj2⟩
    have := (card_pair hne).symm.trans_le (card_le_card hsub)
    have := hlin_b i j hij; omega
  let Vb3 := univ.filter fun v : Fin 13 => 3 ≤ (mask b v).card
  let Vt3 := univ.filter fun w : Fin 13 => 3 ≤ (mask t w).card
  have hge3_eq : Vb3.image (mask b) = Vt3.image (mask t) := by
    have hsub : Vt3.image (mask t) ⊆ Vb3.image (mask b) := by
      intro m hm
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hm
      obtain ⟨v, hv⟩ := hge3_sub w (mem_filter.mp hw).2
      exact mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, hv ▸ (mem_filter.mp hw).2⟩, hv⟩
    have hcb : (Vb3.image (mask b)).card = Vb3.card :=
      card_image_of_injOn fun v1 hv1 v2 hv2 h => hmask_b_inj2 v1 v2 (by have := (mem_filter.mp hv1).2; omega) h
    have hct : (Vt3.image (mask t)).card = Vt3.card :=
      card_image_of_injective _ hmask_t_inj
    exact (eq_of_subset_of_card_le hsub (by rw [hcb, hct]; exact hge3_cnt.le)).symm
  have hge3_rev : ∀ v : Fin 13, 3 ≤ (mask b v).card → ∃ w : Fin 13, mask t w = mask b v := by
    intro v hv
    have hm : mask b v ∈ Vt3.image (mask t) := hge3_eq ▸ mem_image_of_mem (mask b) (mem_filter.mpr ⟨mem_univ v, hv⟩)
    obtain ⟨w, _, hw⟩ := mem_image.mp hm
    exact ⟨w, hw⟩
  -- Step 2: every degree-2 mask of `t` appears in `b`
  have hdeg2 : ∀ w : Fin 13, (mask t w).card = 2 → ∃ v : Fin 13, mask b v = mask t w := by
    intro w hw2
    obtain ⟨i, j, hij, hmt⟩ := card_eq_two.mp hw2
    have hwi : w ∈ t i := mem_mask.mp (hmt.symm ▸ mem_insert_self i {j})
    have hwj : w ∈ t j := mem_mask.mp (hmt.symm ▸ mem_insert_of_mem (mem_singleton_self j))
    obtain ⟨v, hv⟩ := (hpair_eq i j hij).mpr ⟨w, mem_inter.mpr ⟨hwi, hwj⟩⟩
    obtain ⟨hvi, hvj⟩ := mem_inter.mp hv
    have hsub : ({i, j} : Finset (Fin 7)) ⊆ mask b v := by
      intro x hx; rcases mem_insert.mp hx with rfl | hx
      · exact mem_filter.mpr ⟨mem_univ _, hvi⟩
      · rw [mem_singleton.mp hx]; exact mem_filter.mpr ⟨mem_univ _, hvj⟩
    have hge2 : 2 ≤ (mask b v).card := (card_pair hij).symm.trans_le (card_le_card hsub)
    have hle2 : (mask b v).card ≤ 2 := by
      by_contra hgt
      obtain ⟨w', hw'⟩ := hge3_rev v (by omega)
      have hw'i : w' ∈ t i := mem_mask.mp (hw'.symm ▸ hsub (mem_insert_self i {j}))
      have hw'j : w' ∈ t j := mem_mask.mp (hw'.symm ▸ hsub (mem_insert_of_mem (mem_singleton_self j)))
      have hww' : w ≠ w' := fun h => by subst h; rw [← hw', hw2] at hgt; omega
      have h2 : 2 ≤ (t i ∩ t j).card := (card_pair hww').symm.trans_le (card_le_card fun x hx => by
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_inter.mpr ⟨hwi, hwj⟩
        · rw [mem_singleton.mp hx]; exact mem_inter.mpr ⟨hw'i, hw'j⟩)
      have := hlin_t i j hij; omega
    exact ⟨v, hmt.symm ▸ (eq_of_subset_of_card_le hsub (by rw [card_pair hij]; omega)).symm⟩
  -- Step 2b: conversely every degree-2 mask of `b` appears in `t`
  have hdeg2_rev : ∀ v : Fin 13, (mask b v).card = 2 → ∃ w : Fin 13, mask t w = mask b v := by
    intro v hv2
    obtain ⟨i, j, hij, hmb⟩ := card_eq_two.mp hv2
    have hvi : v ∈ b i := mem_mask.mp (hmb.symm ▸ mem_insert_self i {j})
    have hvj : v ∈ b j := mem_mask.mp (hmb.symm ▸ mem_insert_of_mem (mem_singleton_self j))
    obtain ⟨w, hw⟩ := (hpair_eq i j hij).mp ⟨v, mem_inter.mpr ⟨hvi, hvj⟩⟩
    obtain ⟨hwi, hwj⟩ := mem_inter.mp hw
    have hsub : ({i, j} : Finset (Fin 7)) ⊆ mask t w := by
      intro x hx; rcases mem_insert.mp hx with rfl | hx
      · exact mem_filter.mpr ⟨mem_univ _, hwi⟩
      · rw [mem_singleton.mp hx]; exact mem_filter.mpr ⟨mem_univ _, hwj⟩
    have hle2 : (mask t w).card ≤ 2 := by
      by_contra hgt
      obtain ⟨v', hv'⟩ := hge3_sub w (by omega)
      have hv'i : v' ∈ b i := mem_mask.mp (hv'.symm ▸ hsub (mem_insert_self i {j}))
      have hv'j : v' ∈ b j := mem_mask.mp (hv'.symm ▸ hsub (mem_insert_of_mem (mem_singleton_self j)))
      have hvv' : v ≠ v' := fun h => by subst h; rw [← hv', hv2] at hgt; omega
      have h2 : 2 ≤ (b i ∩ b j).card := (card_pair hvv').symm.trans_le (card_le_card fun x hx => by
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_inter.mpr ⟨hvi, hvj⟩
        · rw [mem_singleton.mp hx]; exact mem_inter.mpr ⟨hv'i, hv'j⟩)
      have := hlin_b i j hij; omega
    exact ⟨w, hmb.symm ▸ (eq_of_subset_of_card_le hsub (by rw [card_pair hij]; omega)).symm⟩
  -- Step 3: combine for all `w : Fin 13`
  refine equiv_of_masks_cov b t hmask_t_inj fun w => ?_
  by_cases hw3 : 3 ≤ (mask t w).card
  · exact hge3_sub w hw3
  · by_cases hw2 : (mask t w).card = 2
    · exact hdeg2 w hw2
    · have hw1 : (mask t w).card = 1 := by have := hno0_t w; omega
      obtain ⟨i, hmt⟩ := card_eq_one.mp hw1
      have hwi : w ∈ t i := mem_mask.mp (hmt.symm ▸ mem_singleton_self i)
      let B2 := (b i).filter fun v => 2 ≤ (mask b v).card
      let T2 := (t i).filter fun u => 2 ≤ (mask t u).card
      have hB2_le : B2.card ≤ T2.card := by
        have hsub : B2.image (mask b) ⊆ T2.image (mask t) := by
          intro m hm
          obtain ⟨v, hv, rfl⟩ := mem_image.mp hm
          obtain ⟨hvbi, hv2⟩ := mem_filter.mp hv
          have hex : ∃ u : Fin 13, mask t u = mask b v := by
            by_cases hv3 : 3 ≤ (mask b v).card
            · exact hge3_rev v hv3
            · exact hdeg2_rev v (by omega)
          obtain ⟨u, hu⟩ := hex
          have hui : u ∈ t i := mem_mask.mp (hu.symm ▸ mem_mask.mpr hvbi)
          exact mem_image.mpr ⟨u, mem_filter.mpr ⟨hui, hu.symm ▸ hv2⟩, hu⟩
        have hcb : (B2.image (mask b)).card = B2.card :=
          card_image_of_injOn fun v1 hv1 v2 hv2 h => hmask_b_inj2 v1 v2 (mem_filter.mp hv1).2 h
        have hct : (T2.image (mask t)).card = T2.card := card_image_of_injective _ hmask_t_inj
        have := card_le_card hsub; rwa [hcb, hct] at this
      have hT2_lt : T2.card < 4 := by
        have hsub : T2 ⊆ (t i).erase w := fun u hu => by
          obtain ⟨huti, hu2⟩ := mem_filter.mp hu
          exact mem_erase.mpr ⟨fun h => by subst h; omega, huti⟩
        have := card_le_card hsub
        rw [card_erase_of_mem hwi, ht4 i] at this; omega
      have hB2_lt : B2.card < (b i).card := by rw [hb4 i]; omega
      have hne_sdiff : ((b i) \ B2).Nonempty := by
        rw [← card_pos, card_sdiff_of_subset (filter_subset _ _)]
        exact Nat.sub_pos_of_lt hB2_lt
      obtain ⟨v, hv⟩ := hne_sdiff
      obtain ⟨hvbi, hvnot⟩ := mem_sdiff.mp hv
      have hv_lt2 : (mask b v).card < 2 := by
        by_contra hge2; exact hvnot (mem_filter.mpr ⟨hvbi, by omega⟩)
      have hv1 : (mask b v).card = 1 := by have := hno0_b v; omega
      have hsub1 : ({i} : Finset (Fin 7)) ⊆ mask b v :=
        singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ i, hvbi⟩)
      exact ⟨v, hmt.symm ▸ (eq_of_subset_of_card_le hsub1 (by simp [hv1])).symm⟩

/-- Helper: reindex a 7-element Finset `L4` by a `Fin 7 → Block13` bijection. -/
lemma enum_L4 (L4 : Finset Block13) (hn4 : L4.card = 7) :
    ∃ b : Fin 7 → Block13, Function.Injective b ∧ univ.image b = L4 := by
  classical
  have hcard : Fintype.card L4 = 7 := by rw [Fintype.card_coe, hn4]
  let e : Fin 7 ≃ L4 := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun i => (e i).1, fun i j h => e.injective (Subtype.ext h), ?_⟩
  ext x; simp only [mem_image, mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).2, fun hx => ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩⟩

/-- Helper: complete a partial injection `g : Fin r → Fin 7` (with `r ≤ 7`) to a permutation `σ : Fin 7 ≃ Fin 7`. -/
lemma extend_perm7 {r : ℕ} (hr : r ≤ 7) (g : Fin r → Fin 7) (hg : Function.Injective g) :
    ∃ σ : Fin 7 ≃ Fin 7, ∀ i : Fin r, σ ⟨i.val, by omega⟩ = g i := by
  classical
  let R : Finset (Fin 7) := univ.image g
  let S : Finset (Fin 7) := univ.filter fun i : Fin 7 => r ≤ i.val
  have hR_card : R.card = r := by rw [card_image_of_injective _ hg, card_univ, Fintype.card_fin]
  have hRc_card : (univ \ R).card = 7 - r := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hR_card]
  have hS_card : S.card = 7 - r := by
    have hlt : (univ.filter fun i : Fin 7 => i.val < r).card = r := by
      have h1 : (univ.filter fun i : Fin 7 => i.val < r).card = (univ : Finset (Fin r)).card := by
        refine card_bij (fun (i : Fin 7) hi => (⟨i.val, (mem_filter.mp hi).2⟩ : Fin r)) ?_ ?_ ?_
        · intro i _; exact mem_univ _
        · intro i1 _ i2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro j _; exact ⟨⟨j.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, j.isLt⟩, rfl⟩
      simpa using h1
    have hsp := card_filter_add_card_filter_not (s := (univ : Finset (Fin 7))) (p := fun i : Fin 7 => i.val < r)
    rw [card_univ, Fintype.card_fin, hlt] at hsp
    have hSeq : S = univ.filter (fun i : Fin 7 => ¬ i.val < r) := by
      ext i; simp only [S, mem_filter, mem_univ, true_and]; omega
    rw [hSeq]; omega
  let eRem : S ≃ (univ \ R : Finset (Fin 7)) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hS_card, hRc_card])
  let f : Fin 7 → Fin 7 := fun i =>
    if h : i.val < r then g ⟨i.val, h⟩ else (eRem ⟨i, mem_filter.mpr ⟨mem_univ i, by omega⟩⟩).1
  have hf_inj : Function.Injective f := by
    intro i j hij
    dsimp only [f] at hij
    by_cases hi : i.val < r <;> by_cases hj : j.val < r
    · rw [dif_pos hi, dif_pos hj] at hij
      exact Fin.ext (by have := congrArg Fin.val (hg hij); simpa using this)
    · rw [dif_pos hi, dif_neg hj] at hij
      exfalso
      have h1 : g ⟨i.val, hi⟩ ∈ R := mem_image_of_mem g (mem_univ _)
      have h2 := (eRem ⟨j, mem_filter.mpr ⟨mem_univ j, by omega⟩⟩).2
      rw [← hij] at h2; exact (mem_sdiff.mp h2).2 h1
    · rw [dif_neg hi, dif_pos hj] at hij
      exfalso
      have h1 : g ⟨j.val, hj⟩ ∈ R := mem_image_of_mem g (mem_univ _)
      have h2 := (eRem ⟨i, mem_filter.mpr ⟨mem_univ i, by omega⟩⟩).2
      rw [hij] at h2; exact (mem_sdiff.mp h2).2 h1
    · rw [dif_neg hi, dif_neg hj] at hij
      exact congrArg Subtype.val (eRem.injective (Subtype.ext hij))
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), fun i => ?_⟩
  change f ⟨i.val, by omega⟩ = g i
  simp [f, i.isLt]

/-- Helper: `mask (b ∘ σ) v` has the same cardinality as `mask b v`. -/
lemma mask_comp_card (b : Fin 7 → Block13) (σ : Fin 7 ≃ Fin 7) (v : Fin 13) :
    (mask (b ∘ σ) v).card = (mask b v).card := by
  refine card_bij (fun i _ => σ i) ?_ (fun _ _ _ _ h => σ.injective h) ?_
  · intro i hi; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
  · intro j hj; exact ⟨σ.symm j, mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hj).2⟩, σ.apply_symm_apply j⟩

lemma deg_eq_mask_card (L4 : Finset Block13) (b : Fin 7 → Block13)
    (hb_inj : Function.Injective b) (hb_img : univ.image b = L4) (v : Fin 13) :
    (L4.filter fun a => v ∈ a).card = (mask b v).card := by
  refine (card_bij (fun i _ => b i) ?_ (fun _ _ _ _ h => hb_inj h) ?_).symm
  · intro i hi; exact mem_filter.mpr ⟨hb_img ▸ mem_image_of_mem b (mem_univ i), (mem_filter.mp hi).2⟩
  · intro a ha
    obtain ⟨haL, hva⟩ := mem_filter.mp ha
    obtain ⟨i, _, rfl⟩ := mem_image.mp (hb_img.symm ▸ haL)
    exact ⟨i, mem_filter.mpr ⟨mem_univ i, hva⟩, rfl⟩

/-- Case A (`c2 = 42, k4 = 1, w1 = 3, w0 = 0`): `L4` is isomorphic to `target_A`. -/
lemma classify_case_A (L4 : Finset Block13) (b0 : Fin 7 → Block13)
    (_hb0_inj : Function.Injective b0) (hb0_img : univ.image b0 = L4)
    (hb4 : ∀ i, (b0 i).card = 4)
    (hlin : ∀ i j, i ≠ j → (b0 i ∩ b0 j).card ≤ 1)
    (hall_inter : ∀ i j, i ≠ j → (b0 i ∩ b0 j).Nonempty)
    (hno0 : ∀ v : Fin 13, 1 ≤ (mask b0 v).card)
    (hk4_1 : (univ.filter fun v : Fin 13 => (mask b0 v).card = 4).card = 1)
    (hk3_3 : (univ.filter fun v : Fin 13 => (mask b0 v).card = 3).card = 3)
    (hd_le4 : ∀ v : Fin 13, (mask b0 v).card ≤ 4) :
    ∃ e : Fin 13 ≃ Fin 13, L4 = univ.image fun i => (target_A i).image e := by
  classical
  -- Find unique degree-4 vertex v0
  obtain ⟨v0, hv0_mem⟩ := card_pos.mp (by omega : 0 < (univ.filter fun v : Fin 13 => (mask b0 v).card = 4).card)
  have hv0_deg : (mask b0 v0).card = 4 := (mem_filter.mp hv0_mem).2
  have hv0_uniq : ∀ v : Fin 13, (mask b0 v).card = 4 → v = v0 := fun v hv => by
    by_contra hne
    have h2 : 2 ≤ (univ.filter fun u : Fin 13 => (mask b0 u).card = 4).card :=
      (card_pair hne).symm.trans_le (card_le_card fun x hx => by
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_filter.mpr ⟨mem_univ _, hv⟩
        · rw [mem_singleton.mp hx]; exact hv0_mem)
    omega
  -- Reindex so b1 0..3 contain v0 and b1 4..6 avoid v0
  let eM : Fin 4 ≃ (mask b0 v0) := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hv0_deg])).symm
  obtain ⟨σ1, hσ1⟩ := extend_perm7 (by omega : 4 ≤ 7) (fun k : Fin 4 => (eM k).1)
    (fun k1 k2 h => eM.injective (Subtype.ext h))
  let b1 : Fin 7 → Block13 := b0 ∘ σ1
  have hb1_card : ∀ i, (b1 i).card = 4 := fun i => hb4 (σ1 i)
  have hb1_lin : ∀ i j, i ≠ j → (b1 i ∩ b1 j).card ≤ 1 := fun i j h => hlin _ _ (fun heq => h (σ1.injective heq))
  have hb1_inter : ∀ i j, i ≠ j → (b1 i ∩ b1 j).Nonempty := fun i j h => hall_inter _ _ (fun heq => h (σ1.injective heq))
  have hv0_in : ∀ i : Fin 7, v0 ∈ b1 i ↔ i.val < 4 := by
    have h03 : ∀ i : Fin 7, i.val < 4 → v0 ∈ b1 i := fun i hi => by
      have := hσ1 ⟨i.val, hi⟩
      change σ1 i = (eM ⟨i.val, hi⟩).1 at this
      change v0 ∈ b0 (σ1 i); rw [this]; exact (mem_filter.mp (eM ⟨i.val, hi⟩).2).2
    have hcnt : (mask b1 v0).card = 4 := by rw [mask_comp_card]; exact hv0_deg
    have hsub : (univ.filter fun i : Fin 7 => i.val < 4) ⊆ mask b1 v0 :=
      fun i hi => mem_filter.mpr ⟨mem_univ i, h03 i (mem_filter.mp hi).2⟩
    have h4 : (univ.filter fun i : Fin 7 => i.val < 4).card = 4 := by decide
    have heq : mask b1 v0 = univ.filter fun i : Fin 7 => i.val < 4 :=
      (eq_of_subset_of_card_le hsub (by omega)).symm
    intro i; rw [← mem_mask, heq]; simp
  -- Every v ≠ v0 lies on a UNIQUE block among b1 0..3
  have hex_lt4 : ∀ v : Fin 13, v ≠ v0 → ∃ i : Fin 4, v ∈ b1 ⟨i.val, by omega⟩ := by
    intro v hne
    let U : Block13 := (univ : Finset (Fin 4)).biUnion fun i => (b1 ⟨i.val, by omega⟩).erase v0
    have hdj : ((univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint fun i => (b1 ⟨i.val, by omega⟩).erase v0 := by
      intro i _ j _ hij; rw [Function.onFun, disjoint_left]; intro x hxi hxj
      have hxv : x ≠ v0 := (mem_erase.mp hxi).1
      have := (card_pair hxv).symm.trans_le (card_le_card fun z hz => by
        rcases mem_insert.mp hz with rfl | hz
        · exact mem_inter.mpr ⟨(mem_erase.mp hxi).2, (mem_erase.mp hxj).2⟩
        · rw [mem_singleton.mp hz]
          exact mem_inter.mpr ⟨(hv0_in _).mpr i.isLt, (hv0_in _).mpr j.isLt⟩)
      have := hb1_lin ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h)))
      omega
    have hU_card : U.card = 12 := by
      rw [card_biUnion hdj]
      have h3 : ∀ i : Fin 4, ((b1 ⟨i.val, by omega⟩).erase v0).card = 3 := fun i => by
        rw [card_erase_of_mem ((hv0_in _).mpr i.isLt), hb1_card]
      simp [h3]
    have hU_sub : U ⊆ univ.erase v0 := fun x hx => by
      obtain ⟨i, _, hxi⟩ := mem_biUnion.mp hx
      exact mem_erase.mpr ⟨(mem_erase.mp hxi).1, mem_univ x⟩
    have hU_eq : U = univ.erase v0 := eq_of_subset_of_card_le hU_sub (by rw [card_erase_of_mem (mem_univ v0), card_univ, Fintype.card_fin]; omega)
    have hvU : v ∈ U := hU_eq.symm ▸ mem_erase.mpr ⟨hne, mem_univ v⟩
    obtain ⟨i, _, hvi⟩ := mem_biUnion.mp hvU
    exact ⟨i, (mem_erase.mp hvi).2⟩
  have huniq_lt4 : ∀ v : Fin 13, v ≠ v0 → ∀ i j : Fin 4,
      v ∈ b1 ⟨i.val, by omega⟩ → v ∈ b1 ⟨j.val, by omega⟩ → i = j := by
    intro v hne i j hvi hvj
    by_contra hij
    have hsub : ({v, v0} : Block13) ⊆ b1 ⟨i.val, by omega⟩ ∩ b1 ⟨j.val, by omega⟩ := by
      intro z hz; rcases mem_insert.mp hz with rfl | hz
      · exact mem_inter.mpr ⟨hvi, hvj⟩
      · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨(hv0_in _).mpr i.isLt, (hv0_in _).mpr j.isLt⟩
    have := (card_pair hne).symm.trans_le (card_le_card hsub)
    have := hb1_lin ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h)))
    omega
  -- Pick x45 ∈ b1 4 ∩ b1 5, x56 ∈ b1 5 ∩ b1 6, x46 ∈ b1 4 ∩ b1 6
  obtain ⟨x45, hx45⟩ := hb1_inter 4 5 (by decide)
  obtain ⟨x56, hx56⟩ := hb1_inter 5 6 (by decide)
  obtain ⟨x46, hx46⟩ := hb1_inter 4 6 (by decide)
  obtain ⟨hx45_4, hx45_5⟩ := mem_inter.mp hx45
  obtain ⟨hx56_5, hx56_6⟩ := mem_inter.mp hx56
  obtain ⟨hx46_4, hx46_6⟩ := mem_inter.mp hx46
  have hx45_ne0 : x45 ≠ v0 := fun h => by subst h; exact absurd ((hv0_in 4).mp hx45_4) (by decide)
  have hx56_ne0 : x56 ≠ v0 := fun h => by subst h; exact absurd ((hv0_in 5).mp hx56_5) (by decide)
  have hx46_ne0 : x46 ≠ v0 := fun h => by subst h; exact absurd ((hv0_in 4).mp hx46_4) (by decide)
  obtain ⟨i45, hi45⟩ := hex_lt4 x45 hx45_ne0
  obtain ⟨i56, hi56⟩ := hex_lt4 x56 hx56_ne0
  obtain ⟨i46, hi46⟩ := hex_lt4 x46 hx46_ne0
  have hno456 : ∀ x : Fin 13, x ∈ b1 4 → x ∈ b1 5 → x ∈ b1 6 → False := fun x h4 h5 h6 => by
    have hx0 : x ≠ v0 := fun h => by subst h; exact absurd ((hv0_in 4).mp h4) (by decide)
    obtain ⟨ix, hix⟩ := hex_lt4 x hx0
    have hsub : ({⟨ix.val, by omega⟩, 4, 5, 6} : Finset (Fin 7)) ⊆ mask b1 x := by
      intro k hk
      rcases mem_insert.mp hk with rfl | hk
      · exact mem_filter.mpr ⟨mem_univ _, hix⟩
      · rcases mem_insert.mp hk with rfl | hk
        · exact mem_filter.mpr ⟨mem_univ _, h4⟩
        · rcases mem_insert.mp hk with rfl | hk
          · exact mem_filter.mpr ⟨mem_univ _, h5⟩
          · rw [mem_singleton.mp hk]; exact mem_filter.mpr ⟨mem_univ _, h6⟩
    have hc4 : ({⟨ix.val, by omega⟩, 4, 5, 6} : Finset (Fin 7)).card = 4 := card4_lt4_456 ix
    have hdeg4 : (mask b0 x).card = 4 := by
      have hge := hc4.symm.trans_le (card_le_card hsub)
      rw [mask_comp_card] at hge
      have := hd_le4 x; omega
    exact hx0 (hv0_uniq x hdeg4)
  have hx_45_56 : x45 ≠ x56 := fun h => hno456 x45 hx45_4 hx45_5 (h ▸ hx56_6)
  have hx_45_46 : x45 ≠ x46 := fun h => hno456 x45 hx45_4 hx45_5 (h ▸ hx46_6)
  have hx_56_46 : x56 ≠ x46 := fun h => hno456 x56 (h ▸ hx46_4) hx56_5 hx56_6
  -- i45, i56, i46 are pairwise distinct
  have hi_45_56 : i45 ≠ i56 := fun h => by
    have hsub : ({x45, x56} : Block13) ⊆ b1 ⟨i45.val, by omega⟩ ∩ b1 5 := by
      intro z hz; rcases mem_insert.mp hz with rfl | hz
      · exact mem_inter.mpr ⟨hi45, hx45_5⟩
      · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨h ▸ hi56, hx56_5⟩
    have := (card_pair hx_45_56).symm.trans_le (card_le_card hsub)
    have := hb1_lin ⟨i45.val, by omega⟩ 5 (by intro heq; have hval := congrArg Fin.val heq; simp at hval; have := i45.isLt; omega); omega
  have hi_45_46 : i45 ≠ i46 := fun h => by
    have hsub : ({x45, x46} : Block13) ⊆ b1 ⟨i45.val, by omega⟩ ∩ b1 4 := by
      intro z hz; rcases mem_insert.mp hz with rfl | hz
      · exact mem_inter.mpr ⟨hi45, hx45_4⟩
      · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨h ▸ hi46, hx46_4⟩
    have := (card_pair hx_45_46).symm.trans_le (card_le_card hsub)
    have := hb1_lin ⟨i45.val, by omega⟩ 4 (by intro heq; have hval := congrArg Fin.val heq; simp at hval; have := i45.isLt; omega); omega
  have hi_56_46 : i56 ≠ i46 := fun h => by
    have hsub : ({x56, x46} : Block13) ⊆ b1 ⟨i56.val, by omega⟩ ∩ b1 6 := by
      intro z hz; rcases mem_insert.mp hz with rfl | hz
      · exact mem_inter.mpr ⟨hi56, hx56_6⟩
      · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨h ▸ hi46, hx46_6⟩
    have := (card_pair hx_56_46).symm.trans_le (card_le_card hsub)
    have := hb1_lin ⟨i56.val, by omega⟩ 6 (by intro heq; have hval := congrArg Fin.val heq; simp at hval; have := i56.isLt; omega); omega
  -- Find the remaining index i2 ∈ Fin 4 \ {i45, i56, i46}
  have hex_i2 : ∃ i2 : Fin 4, i2 ≠ i45 ∧ i2 ≠ i56 ∧ i2 ≠ i46 := by
    have hne : ((univ : Finset (Fin 4)) \ {i45, i56, i46}).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      have : ({i45, i56, i46} : Finset (Fin 4)).card ≤ 3 :=
        (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)
      omega
    obtain ⟨i2, hi2⟩ := hne
    have hn := (mem_sdiff.mp hi2).2
    simp only [mem_insert, mem_singleton, not_or] at hn
    exact ⟨i2, hn.1, hn.2.1, hn.2.2⟩
  obtain ⟨i2, hi2_1, hi2_2, hi2_3⟩ := hex_i2
  -- Define final permutation σ2 on Fin 7: 0 ↦ i45, 1 ↦ i56, 2 ↦ i2, 3 ↦ i46, 4 ↦ 4, 5 ↦ 5, 6 ↦ 6
  let g2 : Fin 7 → Fin 7
    | 0 => ⟨i45.val, by omega⟩ | 1 => ⟨i56.val, by omega⟩
    | 2 => ⟨i2.val, by omega⟩ | 3 => ⟨i46.val, by omega⟩
    | 4 => 4 | 5 => 5 | 6 => 6
  have hg2_inj : Function.Injective g2 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp only [g2, Fin.ext_iff] at hab ⊢
    all_goals omega
  let σ2 : Fin 7 ≃ Fin 7 := Equiv.ofBijective g2 (Finite.injective_iff_bijective.mp hg2_inj)
  let b : Fin 7 → Block13 := b1 ∘ σ2
  have hb_img : univ.image b = L4 := by
    rw [← hb0_img]; ext x; simp only [b, b1, Function.comp_apply, mem_image, mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => ⟨σ1 (σ2 i), hi⟩, fun ⟨j, hj⟩ => ⟨σ2.symm (σ1.symm j), by simpa using hj⟩⟩
  have hmask_deg : ∀ v : Fin 13, (mask b v).card = (mask b0 v).card := fun v => by
    change (mask (b1 ∘ σ2) v).card = (mask b0 v).card
    rw [mask_comp_card, mask_comp_card]
  have hge3_cnt : (univ.filter fun v : Fin 13 => 3 ≤ (mask b v).card).card =
                  (univ.filter fun w : Fin 13 => 3 ≤ (mask target_A w).card).card := by
    rw [ge3_card_A]
    have heq : (univ.filter fun v : Fin 13 => 3 ≤ (mask b v).card) =
        (univ.filter fun v : Fin 13 => (mask b0 v).card = 3) ∪ (univ.filter fun v : Fin 13 => (mask b0 v).card = 4) := by
      ext v; simp only [mem_filter, mem_union, mem_univ, true_and, hmask_deg v]
      have := hd_le4 v; omega
    have hdj : Disjoint (univ.filter fun v : Fin 13 => (mask b0 v).card = 3)
        (univ.filter fun v : Fin 13 => (mask b0 v).card = 4) := by
      rw [disjoint_left]; intro v h3 h4; have := (mem_filter.mp h3).2; have := (mem_filter.mp h4).2; omega
    rw [heq, card_union_of_disjoint hdj, hk3_3, hk4_1]
  have hm_v0 : mask b v0 = {0, 1, 2, 3} := by
    ext i; simp only [mask, b, Function.comp_apply, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    rw [hv0_in]
    fin_cases i <;> simp [σ2, g2]
  have hm_x45 : mask b x45 = {0, 4, 5} := by
    have hsub : ({0, 4, 5} : Finset (Fin 7)) ⊆ mask b x45 := by
      intro i hi; simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _, hi45⟩
      · exact mem_filter.mpr ⟨mem_univ _, hx45_4⟩
      · exact mem_filter.mpr ⟨mem_univ _, hx45_5⟩
    have hle3 : (mask b x45).card ≤ 3 := by
      rw [hmask_deg]; have := hd_le4 x45
      by_contra hgt; exact hx45_ne0 (hv0_uniq x45 (by omega))
    have hc3 : ({0, 4, 5} : Finset (Fin 7)).card = 3 := by decide
    exact (eq_of_subset_of_card_le hsub (by omega)).symm
  have hm_x56 : mask b x56 = {1, 5, 6} := by
    have hsub : ({1, 5, 6} : Finset (Fin 7)) ⊆ mask b x56 := by
      intro i hi; simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _, hi56⟩
      · exact mem_filter.mpr ⟨mem_univ _, hx56_5⟩
      · exact mem_filter.mpr ⟨mem_univ _, hx56_6⟩
    have hle3 : (mask b x56).card ≤ 3 := by
      rw [hmask_deg]; have := hd_le4 x56
      by_contra hgt; exact hx56_ne0 (hv0_uniq x56 (by omega))
    have hc3 : ({1, 5, 6} : Finset (Fin 7)).card = 3 := by decide
    exact (eq_of_subset_of_card_le hsub (by omega)).symm
  have hm_x46 : mask b x46 = {3, 4, 6} := by
    have hsub : ({3, 4, 6} : Finset (Fin 7)) ⊆ mask b x46 := by
      intro i hi; simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _, hi46⟩
      · exact mem_filter.mpr ⟨mem_univ _, hx46_4⟩
      · exact mem_filter.mpr ⟨mem_univ _, hx46_6⟩
    have hle3 : (mask b x46).card ≤ 3 := by
      rw [hmask_deg]; have := hd_le4 x46
      by_contra hgt; exact hx46_ne0 (hv0_uniq x46 (by omega))
    have hc3 : ({3, 4, 6} : Finset (Fin 7)).card = 3 := by decide
    exact (eq_of_subset_of_card_le hsub (by omega)).symm
  obtain ⟨e, he⟩ := equiv_of_ge3_masks b target_A
    (fun i => hb1_card (σ2 i)) card4_A
    (fun i j h => hb1_lin _ _ (fun heq => h (σ2.injective heq))) lin_A mask_A_inj
    (fun i j h => ⟨fun _ => inter_A i j h, fun _ => hb1_inter _ _ (fun heq => h (σ2.injective heq))⟩)
    (fun w hw => by
      fin_cases w
      · exact ⟨v0, hm_v0⟩
      · exact ⟨x45, hm_x45⟩
      · exfalso; exact absurd hw (by decide)
      · exfalso; exact absurd hw (by decide)
      · exfalso; exact absurd hw (by decide)
      · exact ⟨x56, hm_x56⟩
      · exfalso; exact absurd hw (by decide)
      · exfalso; exact absurd hw (by decide)
      · exfalso; exact absurd hw (by decide)
      · exfalso; exact absurd hw (by decide)
      · exact ⟨x46, hm_x46⟩
      · exfalso; exact absurd hw (by decide)
      · exfalso; exact absurd hw (by decide))
    hge3_cnt (fun v => by rw [hmask_deg]; exact hno0 v) mask_t_pos_A
  refine ⟨e, ?_⟩
  rw [← hb_img]; ext x; simp only [mem_image, mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ => ⟨i, (he i).symm.trans hi⟩, fun ⟨i, hi⟩ => ⟨i, (he i).trans hi⟩⟩

/-- Case B (`c2 = 42, k4 = 0, w1 = 4, w0 = 0`): `L4` is isomorphic to `target_B`. -/
lemma classify_case_B (L4 : Finset Block13) (b0 : Fin 7 → Block13)
    (_hb0_inj : Function.Injective b0) (hb0_img : univ.image b0 = L4)
    (hb4 : ∀ i, (b0 i).card = 4)
    (hlin : ∀ i j, i ≠ j → (b0 i ∩ b0 j).card ≤ 1)
    (hall_inter : ∀ i j, i ≠ j → (b0 i ∩ b0 j).Nonempty)
    (hno0 : ∀ v : Fin 13, 1 ≤ (mask b0 v).card)
    (hw1_4 : (univ.filter fun v : Fin 13 => (mask b0 v).card = 1).card = 4)
    (hw2_3 : (univ.filter fun v : Fin 13 => (mask b0 v).card = 2).card = 3)
    (hk3_6 : (univ.filter fun v : Fin 13 => (mask b0 v).card = 3).card = 6)
    (hd_le3 : ∀ v : Fin 13, (mask b0 v).card ≤ 3)
    (hno2P : ∀ i : Fin 7, (b0 i ∩ univ.filter fun v : Fin 13 => (mask b0 v).card = 1).card ≤ 1) :
    ∃ e : Fin 13 ≃ Fin 13, L4 = univ.image fun i => (target_B i).image e := by
  classical
  let P := univ.filter fun v : Fin 13 => (mask b0 v).card = 1
  let IP := univ.filter fun i : Fin 7 => (b0 i ∩ P).Nonempty
  have hIP_card : IP.card = 4 := by
    have hex : ∀ p ∈ P, ∃ i ∈ IP, p ∈ b0 i := fun p hp => by
      obtain ⟨i, hi⟩ := card_pos.mp (by have := (mem_filter.mp hp).2; omega : 0 < (mask b0 p).card)
      have hpi : p ∈ b0 i := (mem_filter.mp hi).2
      exact ⟨i, mem_filter.mpr ⟨mem_univ i, ⟨p, mem_inter.mpr ⟨hpi, hp⟩⟩⟩, hpi⟩
    choose fi hfi hfp using hex
    have hbij : P.card = IP.card := card_bij (fun p hp => fi p hp) (fun p hp => hfi p hp)
      (fun p1 hp1 p2 hp2 heq => by
        by_contra hne
        have hsub : ({p1, p2} : Block13) ⊆ b0 (fi p1 hp1) ∩ P := by
          intro x hx; rcases mem_insert.mp hx with h | hx
          · rw [h]; exact mem_inter.mpr ⟨hfp p1 hp1, hp1⟩
          · rw [mem_singleton.mp hx]; exact mem_inter.mpr ⟨heq ▸ hfp p2 hp2, hp2⟩
        have := (card_pair hne).symm.trans_le (card_le_card hsub)
        have h1 := hno2P (fi p1 hp1)
        change (b0 (fi p1 hp1) ∩ P).card ≤ 1 at h1; omega)
      (fun i hi => by
        obtain ⟨p, hp⟩ := (mem_filter.mp hi).2
        obtain ⟨hpi, hpP⟩ := mem_inter.mp hp
        refine ⟨p, hpP, ?_⟩
        have h1 := (mem_filter.mp hpP).2
        by_contra hne
        have hsub : ({i, fi p hpP} : Finset (Fin 7)) ⊆ mask b0 p := by
          intro x hx; rcases mem_insert.mp hx with rfl | hx
          · exact mem_filter.mpr ⟨mem_univ _, hpi⟩
          · rw [mem_singleton.mp hx]; exact mem_filter.mpr ⟨mem_univ _, hfp p hpP⟩
        have := (card_pair (Ne.symm hne)).symm.trans_le (card_le_card hsub); omega)
    have hP4 : P.card = 4 := hw1_4; omega
  -- Reindex so b1 0..3 hit P and b1 4..6 miss P
  let eIP : Fin 4 ≃ IP := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hIP_card])).symm
  obtain ⟨σ1, hσ1⟩ := extend_perm7 (by omega : 4 ≤ 7) (fun k : Fin 4 => (eIP k).1)
    (fun k1 k2 h => eIP.injective (Subtype.ext h))
  let b1 : Fin 7 → Block13 := b0 ∘ σ1
  have hb1_card : ∀ i, (b1 i).card = 4 := fun i => hb4 (σ1 i)
  have hb1_lin : ∀ i j, i ≠ j → (b1 i ∩ b1 j).card ≤ 1 := fun i j h => hlin _ _ (fun heq => h (σ1.injective heq))
  have hb1_inter : ∀ i j, i ≠ j → (b1 i ∩ b1 j).Nonempty := fun i j h => hall_inter _ _ (fun heq => h (σ1.injective heq))
  have hmask1 : ∀ v, (mask b1 v).card = (mask b0 v).card := fun v => mask_comp_card b0 σ1 v
  -- For any i < 4, every v ∈ b1 i with v ∉ P has deg = 3
  have hlt4_deg3 : ∀ i : Fin 7, i.val < 4 → ∀ v ∈ b1 i, (mask b1 v).card ≠ 1 → (mask b1 v).card = 3 := by
    intro i hi v hvi hvne1
    have hiIP : σ1 i ∈ IP := by
      have := hσ1 ⟨i.val, hi⟩; change σ1 i = (eIP ⟨i.val, hi⟩).1 at this
      rw [this]; exact (eIP ⟨i.val, hi⟩).2
    obtain ⟨p, hp⟩ := (mem_filter.mp hiIP).2
    obtain ⟨hpi, hpP⟩ := mem_inter.mp hp
    have hpi1 : p ∈ b1 i := hpi
    have hp1 : (mask b1 p).card = 1 := by rw [hmask1]; exact (mem_filter.mp hpP).2
    have hvp : v ≠ p := fun h => hvne1 (h ▸ hp1)
    -- Sum_{w ∈ (b1 i).erase p} (|mask b1 w| - 1) = 6
    have hsum6 : ∑ w ∈ (b1 i).erase p, ((mask b1 w).card - 1) = 6 := by
      have hbij : ∀ w ∈ (b1 i).erase p, (mask b1 w).card - 1 = ((univ.erase i).filter fun j => w ∈ b1 j).card := fun w hw => by
        have heq : mask b1 w = insert i ((univ.erase i).filter fun j => w ∈ b1 j) := by
          ext j; simp only [mask, mem_filter, mem_insert, mem_erase, mem_univ, true_and]
          by_cases hji : j = i
          · subst hji; simp [(mem_erase.mp hw).2]
          · simp [hji]
        rw [heq, card_insert_of_notMem (fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl)]; omega
      rw [sum_congr rfl hbij]
      have hdj : (((b1 i).erase p : Block13) : Set (Fin 13)).PairwiseDisjoint (fun w => (univ.erase i).filter fun j => w ∈ b1 j) := by
        intro w1 hw1 w2 hw2 hne; rw [Function.onFun, disjoint_left]; intro j h1 h2
        have hsub : ({w1, w2} : Block13) ⊆ b1 j ∩ b1 i := by
          intro x hx; rcases mem_insert.mp hx with rfl | hx
          · exact mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_erase.mp hw1).2⟩
          · rw [mem_singleton.mp hx]; exact mem_inter.mpr ⟨(mem_filter.mp h2).2, (mem_erase.mp hw2).2⟩
        have := (card_pair hne).symm.trans_le (card_le_card hsub)
        have := hb1_lin j i (mem_erase.mp (mem_filter.mp h1).1).1; omega
      have hun : ((b1 i).erase p).biUnion (fun w => (univ.erase i).filter fun j => w ∈ b1 j) = univ.erase i := by
        ext j; simp only [mem_biUnion, mem_filter, mem_erase, mem_univ, and_true]
        constructor
        · rintro ⟨_, _, hji, _⟩; exact hji
        · intro hji
          obtain ⟨w, hw⟩ := hb1_inter j i hji
          obtain ⟨hwj, hwi⟩ := mem_inter.mp hw
          have hwp : w ≠ p := fun h => by
            subst h
            have hsub : ({i, j} : Finset (Fin 7)) ⊆ mask b1 w := by
              intro x hx; rcases mem_insert.mp hx with rfl | hx
              · exact mem_filter.mpr ⟨mem_univ _, hwi⟩
              · rw [mem_singleton.mp hx]; exact mem_filter.mpr ⟨mem_univ _, hwj⟩
            have := (card_pair (Ne.symm hji)).symm.trans_le (card_le_card hsub); omega
          exact ⟨w, ⟨hwp, hwi⟩, hji, hwj⟩
      rw [← card_biUnion hdj, hun, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    have h1 := add_sum_erase ((b1 i).erase p) (fun w => (mask b1 w).card - 1) (mem_erase.mpr ⟨hvp, hvi⟩)
    have h2 : ∑ w ∈ ((b1 i).erase p).erase v, ((mask b1 w).card - 1) ≤ 4 := by
      have := sum_le_sum (s := ((b1 i).erase p).erase v) fun w _ =>
        (show (mask b1 w).card - 1 ≤ 2 by rw [hmask1]; have := hd_le3 w; omega)
      rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_erase.mpr ⟨hvp, hvi⟩), card_erase_of_mem hpi1, hb1_card i] at this
      omega
    have := hd_le3 v; rw [← hmask1] at this; omega
  -- Every degree-2 vertex avoids b1 0..3, so its mask is a 2-subset of {4, 5, 6}!
  have hdeg2_456 : ∀ v : Fin 13, (mask b1 v).card = 2 → mask b1 v ⊆ ({4, 5, 6} : Finset (Fin 7)) := by
    intro v hv2 i hi
    have hvi : v ∈ b1 i := (mem_filter.mp hi).2
    by_cases hlt : i.val < 4
    · exfalso; have := hlt4_deg3 i hlt v hvi (by omega); omega
    · exact mem_456_of_not_lt4 i hlt
  -- All 3 degree-2 vertices have distinct masks inside {4, 5, 6}, so b1 4 ∩ b1 5, b1 4 ∩ b1 6, b1 5 ∩ b1 6 have deg 2!
  have hdeg2_pair : ∀ j1 j2 : Fin 7, 4 ≤ j1.val → 4 ≤ j2.val → j1 ≠ j2 →
      ∃ v : Fin 13, mask b1 v = {j1, j2} := by
    let V2 := univ.filter fun v : Fin 13 => (mask b1 v).card = 2
    let P2 : Finset (Finset (Fin 7)) := {{4, 5}, {4, 6}, {5, 6}}
    have hV2_card : V2.card = 3 := by
      have : V2 = univ.filter fun v : Fin 13 => (mask b0 v).card = 2 := by ext v; simp [V2, hmask1]
      rw [this]; exact hw2_3
    have hsub : V2.image (mask b1) ⊆ P2 := by
      intro m hm; obtain ⟨v, hv, rfl⟩ := mem_image.mp hm
      have hv2 : (mask b1 v).card = 2 := (mem_filter.mp hv).2
      have h456 := hdeg2_456 v hv2
      obtain ⟨a, c, hac, hmeq⟩ := card_eq_two.mp hv2
      have ha : a ∈ ({4, 5, 6} : Finset (Fin 7)) := h456 (hmeq.symm ▸ mem_insert_self a {c})
      have hc : c ∈ ({4, 5, 6} : Finset (Fin 7)) := h456 (hmeq.symm ▸ mem_insert_of_mem (mem_singleton_self c))
      rw [hmeq]; exact pair_mem_P2 a c ha hc hac
    have hinj : Set.InjOn (mask b1) (V2 : Set (Fin 13)) := fun v1 hv1 v2 hv2 heq => by
      obtain ⟨a, c, hac, hmeq⟩ := card_eq_two.mp (mem_filter.mp hv1).2
      have h1a : v1 ∈ b1 a := mem_mask.mp (hmeq.symm ▸ mem_insert_self a {c})
      have h1c : v1 ∈ b1 c := mem_mask.mp (hmeq.symm ▸ mem_insert_of_mem (mem_singleton_self c))
      have h2a : v2 ∈ b1 a := mem_mask.mp (heq ▸ hmeq.symm ▸ mem_insert_self a {c})
      have h2c : v2 ∈ b1 c := mem_mask.mp (heq ▸ hmeq.symm ▸ mem_insert_of_mem (mem_singleton_self c))
      by_contra hne
      have := (card_pair hne).symm.trans_le (card_le_card (show ({v1, v2} : Block13) ⊆ b1 a ∩ b1 c from by
        intro x hx; rcases mem_insert.mp hx with rfl | hx
        · exact mem_inter.mpr ⟨h1a, h1c⟩
        · rw [mem_singleton.mp hx]; exact mem_inter.mpr ⟨h2a, h2c⟩))
      have := hb1_lin a c hac; omega
    have heq : V2.image (mask b1) = P2 :=
      eq_of_subset_of_card_le hsub (by rw [card_image_of_injOn hinj, hV2_card]; decide)
    intro j1 j2 hj1 hj2 hne
    have hmem : ({j1, j2} : Finset (Fin 7)) ∈ P2 := pair_mem_P2_ge4 j1 j2 hj1 hj2 hne
    rw [← heq] at hmem
    obtain ⟨v, _, hv⟩ := mem_image.mp hmem
    exact ⟨v, hv⟩
  -- Hence NO degree-3 vertex lies in two of {4, 5, 6}!
  have hdeg3_le1_456 : ∀ v : Fin 13, (mask b1 v).card = 3 → ∀ j1 j2 : Fin 7,
      4 ≤ j1.val → 4 ≤ j2.val → j1 ∈ mask b1 v → j2 ∈ mask b1 v → j1 = j2 := by
    intro v hv3 j1 j2 hj1 hj2 h1 h2
    by_contra hne
    obtain ⟨u, hu⟩ := hdeg2_pair j1 j2 hj1 hj2 hne
    have huv : v ≠ u := fun h => by subst h; rw [hu] at hv3; have := card_pair hne; omega
    have hu1 : u ∈ b1 j1 := mem_mask.mp (hu.symm ▸ mem_insert_self j1 {j2})
    have hu2 : u ∈ b1 j2 := mem_mask.mp (hu.symm ▸ mem_insert_of_mem (mem_singleton_self j2))
    have hsub : ({v, u} : Block13) ⊆ b1 j1 ∩ b1 j2 := by
      intro x hx; rcases mem_insert.mp hx with rfl | hx
      · exact mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩
      · rw [mem_singleton.mp hx]; exact mem_inter.mpr ⟨hu1, hu2⟩
    have := (card_pair huv).symm.trans_le (card_le_card hsub)
    have := hb1_lin j1 j2 hne; omega
  -- Every j ≥ 4 misses P (since IP has card 4 = {σ1 0, σ1 1, σ1 2, σ1 3})
  have hge4_noP : ∀ j : Fin 7, 4 ≤ j.val → ∀ v ∈ b1 j, (mask b1 v).card ≠ 1 := by
    intro j hj v hvj hv1
    have hσj_IP : σ1 j ∈ IP := mem_filter.mpr ⟨mem_univ _, ⟨v, mem_inter.mpr ⟨hvj, mem_filter.mpr ⟨mem_univ _, by rwa [← hmask1]⟩⟩⟩⟩
    have h4_eq : IP = univ.image (fun k : Fin 4 => σ1 ⟨k.val, by omega⟩) := by
      refine (eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx; obtain ⟨k, _, rfl⟩ := mem_image.mp hx
        have := hσ1 k; rw [this]; exact (eIP k).2
      · rw [card_image_of_injective univ (fun k1 k2 h => Fin.ext (by simpa using congrArg Fin.val (σ1.injective h))),
          card_univ, Fintype.card_fin, hIP_card]
    rw [h4_eq] at hσj_IP
    obtain ⟨k, _, hk⟩ := mem_image.mp hσj_IP
    have hval := congrArg Fin.val (σ1.injective hk); simp at hval; have := k.isLt; omega
  -- For each j ≥ 4, b1 j has 2 degree-3 vertices whose masks partition {0, 1, 2, 3} into two complementary pairs!
  have hge4_pair : ∀ j : Fin 7, 4 ≤ j.val →
      ∃ (i0 : Fin 7) (u w : Fin 13), i0 ∈ ({1, 2, 3} : Finset (Fin 7)) ∧
        mask b1 u = {0, i0, j} ∧
        mask b1 w = (({1, 2, 3} : Finset (Fin 7)).erase i0) ∪ {j} := by
    intro j hj
    let D3j := (b1 j).filter fun v => (mask b1 v).card = 3
    let D2j := (b1 j).filter fun v => (mask b1 v).card = 2
    have hD2j_ge : 2 ≤ D2j.card := by
      have hex2 : ∃ j1 j2 : Fin 7, 4 ≤ j1.val ∧ 4 ≤ j2.val ∧ j1 ≠ j ∧ j2 ≠ j ∧ j1 ≠ j2 := by
        fin_cases j <;> simp at hj
        · exact ⟨5, 6, by decide, by decide, by decide, by decide, by decide⟩
        · exact ⟨4, 6, by decide, by decide, by decide, by decide, by decide⟩
        · exact ⟨4, 5, by decide, by decide, by decide, by decide, by decide⟩
      obtain ⟨j1, j2, hj1, hj2, h1ne, h2ne, h12⟩ := hex2
      obtain ⟨v1, hv1⟩ := hdeg2_pair j j1 hj hj1 h1ne.symm
      obtain ⟨v2, hv2⟩ := hdeg2_pair j j2 hj hj2 h2ne.symm
      have hv12 : v1 ≠ v2 := fun h => by
        subst h; rw [hv1] at hv2
        have hmem : j1 ∈ ({j, j2} : Finset (Fin 7)) := hv2 ▸ mem_insert_of_mem (mem_singleton_self j1)
        rcases mem_insert.mp hmem with h1 | h2; exact h1ne h1; exact h12 (mem_singleton.mp h2)
      exact (card_pair hv12).symm.trans_le (card_le_card fun x hx => by
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_filter.mpr ⟨mem_mask.mp (hv1.symm ▸ mem_insert_self j {j1}), by rw [hv1, card_pair h1ne.symm]⟩
        · rw [mem_singleton.mp hx]
          exact mem_filter.mpr ⟨mem_mask.mp (hv2.symm ▸ mem_insert_self j {j2}), by rw [hv2, card_pair h2ne.symm]⟩)
    have hpart_j : D2j ∪ D3j = b1 j := by
      ext v; simp only [D2j, D3j, mem_union, mem_filter]
      constructor
      · exact fun h => h.elim And.left And.left
      · intro hvj; have h1 := hge4_noP j hj v hvj; have h0 := hno0 v; rw [← hmask1] at h0
        have h3 := hd_le3 v; rw [← hmask1] at h3
        by_cases h2 : (mask b1 v).card = 2
        · exact Or.inl ⟨hvj, h2⟩
        · exact Or.inr ⟨hvj, by omega⟩
    have hdj_j : Disjoint D2j D3j := disjoint_left.mpr fun v h2 h3 => by
      have := (mem_filter.mp h2).2; have := (mem_filter.mp h3).2; omega
    have hD3j_le2 : D3j.card ≤ 2 := by
      have := card_union_of_disjoint hdj_j; rw [hpart_j, hb1_card j] at this; omega
    -- Every i ∈ {0, 1, 2, 3} hits b1 j at some vertex in D3j!
    have hhit_D3j : ∀ i : Fin 7, i.val < 4 → ∃ v ∈ D3j, v ∈ b1 i := fun i hi => by
      obtain ⟨v, hv⟩ := hb1_inter i j (by intro h; subst h; omega)
      obtain ⟨hvi, hvj⟩ := mem_inter.mp hv
      have hv1 := hge4_noP j hj v hvj
      exact ⟨v, mem_filter.mpr ⟨hvj, hlt4_deg3 i hi v hvi hv1⟩, hvi⟩
    have hD3j_ge2 : 2 ≤ D3j.card := by
      -- Sum of |mask b1 v ∩ {0,1,2,3}| over v ∈ D3j is ≥ 4, and each term is ≤ 2 (since j ∈ mask b1 v and |mask| = 3)!
      have hcov4 : ({0, 1, 2, 3} : Finset (Fin 7)) ⊆ D3j.biUnion fun v => (mask b1 v).erase j := by
        intro i hi
        have hilt : i.val < 4 := lt4_of_mem_0123 i hi
        obtain ⟨v, hvD3, hvi⟩ := hhit_D3j i hilt
        exact mem_biUnion.mpr ⟨v, hvD3, mem_erase.mpr ⟨by intro h; subst h; omega, mem_filter.mpr ⟨mem_univ i, hvi⟩⟩⟩
      have hle := (card_le_card hcov4).trans card_biUnion_le
      have hsum_le : ∑ v ∈ D3j, ((mask b1 v).erase j).card ≤ 2 * D3j.card := by
        have := sum_le_sum (s := D3j) (f := fun v => ((mask b1 v).erase j).card) (g := fun _ => 2) fun v hv => by
          have hv3 : (mask b1 v).card = 3 := (mem_filter.mp hv).2
          have hvj : j ∈ mask b1 v := mem_filter.mpr ⟨mem_univ j, (mem_filter.mp hv).1⟩
          rw [card_erase_of_mem hvj, hv3]
        simpa [mul_comm] using this
      have hc4 : ({0, 1, 2, 3} : Finset (Fin 7)).card = 4 := by decide
      omega
    have hD3j_eq2 : D3j.card = 2 := by omega
    obtain ⟨u0, w0, huw0, hD3j_eq⟩ := card_eq_two.mp hD3j_eq2
    -- Swap u0, w0 if needed so u0 ∈ b1 0
    obtain ⟨u, w, huw, hD3_uw, hu0⟩ : ∃ u w : Fin 13, u ≠ w ∧ D3j = {u, w} ∧ u ∈ b1 0 := by
      obtain ⟨v0, hv0D, hv0b⟩ := hhit_D3j 0 (by decide)
      rw [hD3j_eq] at hv0D
      rcases mem_insert.mp hv0D with hv0u | hv0w
      · exact ⟨u0, w0, huw0, hD3j_eq, hv0u ▸ hv0b⟩
      · rw [mem_singleton.mp hv0w] at hv0b
        exact ⟨w0, u0, huw0.symm, by rw [hD3j_eq, pair_comm], hv0b⟩
    have huD : u ∈ D3j := hD3_uw.symm ▸ mem_insert_self u {w}
    have hwD : w ∈ D3j := hD3_uw.symm ▸ mem_insert_of_mem (mem_singleton_self w)
    have hu3 : (mask b1 u).card = 3 := (mem_filter.mp huD).2
    have hw3 : (mask b1 w).card = 3 := (mem_filter.mp hwD).2
    have huj : j ∈ mask b1 u := mem_filter.mpr ⟨mem_univ j, (mem_filter.mp huD).1⟩
    have hwj : j ∈ mask b1 w := mem_filter.mpr ⟨mem_univ j, (mem_filter.mp hwD).1⟩
    -- Neither u nor w lies in any j' ≥ 4 other than j
    have hu_lt4 : ∀ x ∈ (mask b1 u).erase j, x.val < 4 := fun x hx => by
      by_contra hge
      have := hdeg3_le1_456 u hu3 x j (by omega) hj (mem_erase.mp hx).2 huj
      exact (mem_erase.mp hx).1 this
    have hw_lt4 : ∀ x ∈ (mask b1 w).erase j, x.val < 4 := fun x hx => by
      by_contra hge
      have := hdeg3_le1_456 w hw3 x j (by omega) hj (mem_erase.mp hx).2 hwj
      exact (mem_erase.mp hx).1 this
    -- ((mask b1 u).erase j) and ((mask b1 w).erase j) are disjoint 2-subsets of {0, 1, 2, 3}
    have hdj_uw : Disjoint ((mask b1 u).erase j) ((mask b1 w).erase j) := by
      rw [disjoint_left]; intro i hiu hiw
      have hsub : ({u, w} : Block13) ⊆ b1 i ∩ b1 j := by
        intro z hz; rcases mem_insert.mp hz with rfl | hz
        · exact mem_inter.mpr ⟨(mem_filter.mp (mem_erase.mp hiu).2).2, (mem_filter.mp huD).1⟩
        · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨(mem_filter.mp (mem_erase.mp hiw).2).2, (mem_filter.mp hwD).1⟩
      have := (card_pair huw).symm.trans_le (card_le_card hsub)
      have := hb1_lin i j (mem_erase.mp hiu).1; omega
    have hu_card2 : ((mask b1 u).erase j).card = 2 := by rw [card_erase_of_mem huj, hu3]
    have hw_card2 : ((mask b1 w).erase j).card = 2 := by rw [card_erase_of_mem hwj, hw3]
    have hun_eq : (mask b1 u).erase j ∪ (mask b1 w).erase j = ({0, 1, 2, 3} : Finset (Fin 7)) := by
      refine eq_of_subset_of_card_le ?_ ?_
      · intro i hi; rcases mem_union.mp hi with h | h
        · exact mem_0123_of_lt4 i (hu_lt4 i h)
        · exact mem_0123_of_lt4 i (hw_lt4 i h)
      · rw [card_union_of_disjoint hdj_uw, hu_card2, hw_card2]; decide
    have h0_mem : (0 : Fin 7) ∈ (mask b1 u).erase j :=
      mem_erase.mpr ⟨by intro h; rw [← h] at hj; simp at hj, mem_filter.mpr ⟨mem_univ 0, hu0⟩⟩
    have hcard1 : (((mask b1 u).erase j).erase 0).card = 1 := by rw [card_erase_of_mem h0_mem, hu_card2]
    obtain ⟨i0, hi0_eq⟩ := card_eq_one.mp hcard1
    have hi0_mem : i0 ∈ (mask b1 u).erase j := (mem_erase.mp (hi0_eq.symm ▸ mem_singleton_self i0)).2
    have hi0_ne0 : i0 ≠ 0 := (mem_erase.mp (hi0_eq.symm ▸ mem_singleton_self i0)).1
    have hi0_123 : i0 ∈ ({1, 2, 3} : Finset (Fin 7)) := mem_123_of_lt4_ne0 i0 (hu_lt4 i0 hi0_mem) hi0_ne0
    have hmu_er : (mask b1 u).erase j = {0, i0} := by
      rw [← insert_erase h0_mem, hi0_eq]
    have hmu : mask b1 u = {0, i0, j} := by
      rw [← insert_erase huj, hmu_er]
      ext x; simp only [mem_insert, mem_singleton]; tauto
    have hmw_er : (mask b1 w).erase j = ({1, 2, 3} : Finset (Fin 7)).erase i0 := by
      ext x; constructor
      · intro hx
        have hx03 : x ∈ ({0, 1, 2, 3} : Finset (Fin 7)) := hun_eq ▸ mem_union_right _ hx
        have hnxu : x ∉ (mask b1 u).erase j := fun h => disjoint_left.mp hdj_uw h hx
        rw [hmu_er] at hnxu
        simp only [mem_insert, mem_singleton, not_or] at hnxu
        simp only [mem_erase, mem_insert, mem_singleton] at hx03 ⊢
        rcases hx03 with rfl | h1 | h2 | h3
        · exact absurd rfl hnxu.1
        · exact ⟨hnxu.2, Or.inl h1⟩
        · exact ⟨hnxu.2, Or.inr (Or.inl h2)⟩
        · exact ⟨hnxu.2, Or.inr (Or.inr h3)⟩
      · intro hx
        have hx03 : x ∈ ({0, 1, 2, 3} : Finset (Fin 7)) := by
          obtain ⟨_, hx'⟩ := mem_erase.mp hx
          simp only [mem_insert, mem_singleton] at hx' ⊢; tauto
        rw [← hun_eq] at hx03
        rcases mem_union.mp hx03 with hu' | hw'
        · exfalso; rw [hmu_er] at hu'
          obtain ⟨hne_i0, hx123⟩ := mem_erase.mp hx
          rcases mem_insert.mp hu' with rfl | h'
          · simp at hx123
          · exact hne_i0 (mem_singleton.mp h')
        · exact hw'
    have hmw : mask b1 w = (({1, 2, 3} : Finset (Fin 7)).erase i0) ∪ {j} := by
      rw [← insert_erase hwj, hmw_er]; ext x; simp
    exact ⟨i0, u, w, hi0_123, hmu, hmw⟩
  obtain ⟨i4, u4, w4, hi4_123, hu4, hw4⟩ := hge4_pair 4 (by decide)
  obtain ⟨i5, u5, w5, hi5_123, hu5, hw5⟩ := hge4_pair 5 (by decide)
  obtain ⟨i6, u6, w6, hi6_123, hu6, hw6⟩ := hge4_pair 6 (by decide)
  -- i4, i5, i6 are pairwise distinct (else two distinct vertices on b1 0 ∩ b1 i)
  have hi_ne : ∀ (j1 j2 i1 i2 : Fin 7) (v1 v2 : Fin 13),
      4 ≤ j1.val → 4 ≤ j2.val → j1 ≠ j2 → i1 ∈ ({1, 2, 3} : Finset (Fin 7)) →
      mask b1 v1 = {0, i1, j1} → mask b1 v2 = {0, i2, j2} → i1 ≠ i2 := by
    intro j1 j2 i1 i2 v1 v2 hj1 hj2 hjne hi1 hv1 hv2 heq
    subst heq
    have hv12 : v1 ≠ v2 := fun h => by
      subst h; rw [hv1] at hv2
      have hmem : j1 ∈ ({0, i1, j2} : Finset (Fin 7)) := hv2 ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self j1))
      rcases mem_insert.mp hmem with h0 | h'
      · rw [h0] at hj1; simp at hj1
      · rcases mem_insert.mp h' with hi | hj'
        · rw [hi] at hj1; have := lt4_of_mem_123 i1 hi1; omega
        · exact hjne (mem_singleton.mp hj')
    have hsub : ({v1, v2} : Block13) ⊆ b1 0 ∩ b1 i1 := by
      intro x hx; rcases mem_insert.mp hx with rfl | hx
      · exact mem_inter.mpr ⟨mem_mask.mp (hv1.symm ▸ mem_insert_self 0 _),
          mem_mask.mp (hv1.symm ▸ mem_insert_of_mem (mem_insert_self i1 _))⟩
      · rw [mem_singleton.mp hx]
        exact mem_inter.mpr ⟨mem_mask.mp (hv2.symm ▸ mem_insert_self 0 _),
          mem_mask.mp (hv2.symm ▸ mem_insert_of_mem (mem_insert_self i1 _))⟩
    have h0ne : (0 : Fin 7) ≠ i1 := (ne_of_mem_123 i1 hi1).1.symm
    have := (card_pair hv12).symm.trans_le (card_le_card hsub)
    have := hb1_lin 0 i1 h0ne; omega
  have hi45 : i4 ≠ i5 := hi_ne 4 5 i4 i5 u4 u5 (by decide) (by decide) (by decide) hi4_123 hu4 hu5
  have hi46 : i4 ≠ i6 := hi_ne 4 6 i4 i6 u4 u6 (by decide) (by decide) (by decide) hi4_123 hu4 hu6
  have hi56 : i5 ≠ i6 := hi_ne 5 6 i5 i6 u5 u6 (by decide) (by decide) (by decide) hi5_123 hu5 hu6
  -- Reindex {1, 2, 3} so 1 ↦ i4, 2 ↦ i5, 3 ↦ i6 (fixing 0, 4, 5, 6)!
  have h4ne := ne_of_mem_123 i4 hi4_123
  have h5ne := ne_of_mem_123 i5 hi5_123
  have h6ne := ne_of_mem_123 i6 hi6_123
  let l2 : List (Fin 7) := [0, i4, i5, i6, 4, 5, 6]
  have hl2_nd : l2.Nodup := by
    simp only [l2, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨h4ne.1.symm, h5ne.1.symm, h6ne.1.symm, by decide, by decide, by decide⟩,
      ⟨hi45, hi46, h4ne.2.1, h4ne.2.2.1, h4ne.2.2.2⟩,
      ⟨hi56, h5ne.2.1, h5ne.2.2.1, h5ne.2.2.2⟩,
      ⟨h6ne.2.1, h6ne.2.2.1, h6ne.2.2.2⟩,
      ⟨by decide, by decide⟩, by decide⟩
  let g2 : Fin 7 → Fin 7 := fun i => l2.get ⟨i.val, by simp [l2]⟩
  have hg2_inj : Function.Injective g2 := perm7_inj_list l2 rfl hl2_nd
  let σ2 : Fin 7 ≃ Fin 7 := Equiv.ofBijective g2 (Finite.injective_iff_bijective.mp hg2_inj)
  let b : Fin 7 → Block13 := b1 ∘ σ2
  have hb_img : univ.image b = L4 := by
    rw [← hb0_img]; ext x; simp only [b, b1, Function.comp_apply, mem_image, mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => ⟨σ1 (σ2 i), hi⟩, fun ⟨j, hj⟩ => ⟨σ2.symm (σ1.symm j), by simpa using hj⟩⟩
  have hmask_deg : ∀ v : Fin 13, (mask b v).card = (mask b0 v).card := fun v => by
    change (mask (b1 ∘ σ2) v).card = (mask b0 v).card; rw [mask_comp_card, mask_comp_card]
  have hge3_cnt : (univ.filter fun v : Fin 13 => 3 ≤ (mask b v).card).card =
                  (univ.filter fun w : Fin 13 => 3 ≤ (mask target_B w).card).card := by
    rw [ge3_card_B]
    have : (univ.filter fun v : Fin 13 => 3 ≤ (mask b v).card) =
        univ.filter fun v : Fin 13 => (mask b0 v).card = 3 := by
      ext v; simp only [mem_filter, mem_univ, true_and, hmask_deg v]; have := hd_le3 v; omega
    rw [this]; exact hk3_6
  have hpull : ∀ (v : Fin 13) (S : Finset (Fin 7)),
      mask b1 v = S.image σ2 → mask b v = S := fun v S hS => by
    ext i; simp only [mask, b, Function.comp_apply, mem_filter, mem_univ, true_and]
    have : σ2 i ∈ mask b1 v ↔ i ∈ S := by rw [hS, mem_image]; exact ⟨fun ⟨j, hj, h⟩ => σ2.injective h ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
    simpa [mask] using this
  have h123_eq : ({i4, i5, i6} : Finset (Fin 7)) = {1, 2, 3} := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro x hx; rcases mem_insert.mp hx with rfl | hx
      · exact hi4_123
      · rcases mem_insert.mp hx with rfl | hx; exact hi5_123; rw [mem_singleton.mp hx]; exact hi6_123
    · have h3a : ({i4, i5, i6} : Finset (Fin 7)).card = 3 := by
        rw [card_insert_of_notMem (by simp [hi45, hi46]), card_pair hi56]
      have h3b : ({1, 2, 3} : Finset (Fin 7)).card = 3 := by decide
      omega
  have hm_u4 : mask b u4 = {0, 1, 4} := hpull u4 {0, 1, 4} (by rw [hu4]; ext x; simp [σ2, g2, l2])
  have hm_u5 : mask b u5 = {0, 2, 5} := hpull u5 {0, 2, 5} (by rw [hu5]; ext x; simp [σ2, g2, l2])
  have hm_u6 : mask b u6 = {0, 3, 6} := hpull u6 {0, 3, 6} (by rw [hu6]; ext x; simp [σ2, g2, l2])
  have hm_w4 : mask b w4 = {2, 3, 4} := hpull w4 {2, 3, 4} (by
    rw [hw4, ← h123_eq]; ext x; simp only [mem_union, mem_erase, mem_insert, mem_singleton, mem_image]
    constructor
    · rintro (⟨hne, rfl | rfl | rfl⟩ | rfl)
      · exact absurd rfl hne
      · exact ⟨2, by decide, rfl⟩
      · exact ⟨3, by decide, rfl⟩
      · exact ⟨4, by decide, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      rcases hy with rfl | rfl | rfl
      · exact Or.inl ⟨hi45.symm, Or.inr (Or.inl rfl)⟩
      · exact Or.inl ⟨hi46.symm, Or.inr (Or.inr rfl)⟩
      · exact Or.inr rfl)
  have hm_w5 : mask b w5 = {1, 3, 5} := hpull w5 {1, 3, 5} (by
    rw [hw5, ← h123_eq]; ext x; simp only [mem_union, mem_erase, mem_insert, mem_singleton, mem_image]
    constructor
    · rintro (⟨hne, rfl | rfl | rfl⟩ | rfl)
      · exact ⟨1, by decide, rfl⟩
      · exact absurd rfl hne
      · exact ⟨3, by decide, rfl⟩
      · exact ⟨5, by decide, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      rcases hy with rfl | rfl | rfl
      · exact Or.inl ⟨hi45, Or.inl rfl⟩
      · exact Or.inl ⟨hi56.symm, Or.inr (Or.inr rfl)⟩
      · exact Or.inr rfl)
  have hm_w6 : mask b w6 = {1, 2, 6} := hpull w6 {1, 2, 6} (by
    rw [hw6, ← h123_eq]; ext x; simp only [mem_union, mem_erase, mem_insert, mem_singleton, mem_image]
    constructor
    · rintro (⟨hne, rfl | rfl | rfl⟩ | rfl)
      · exact ⟨1, by decide, rfl⟩
      · exact ⟨2, by decide, rfl⟩
      · exact absurd rfl hne
      · exact ⟨6, by decide, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      rcases hy with rfl | rfl | rfl
      · exact Or.inl ⟨hi46, Or.inl rfl⟩
      · exact Or.inl ⟨hi56, Or.inr (Or.inl rfl)⟩
      · exact Or.inr rfl)
  obtain ⟨e, he⟩ := equiv_of_ge3_masks b target_B
    (fun i => hb1_card (σ2 i)) card4_B
    (fun i j h => hb1_lin _ _ (fun heq => h (σ2.injective heq))) lin_B mask_B_inj
    (fun i j h => ⟨fun _ => inter_B i j h, fun _ => hb1_inter _ _ (fun heq => h (σ2.injective heq))⟩)
    (fun w hw => by
      fin_cases w
      · exact ⟨u4, hm_u4⟩
      · exact ⟨w4, hm_w4⟩
      · exact ⟨u5, hm_u5⟩
      · exact ⟨w5, hm_w5⟩
      · exact ⟨u6, hm_u6⟩
      · exact ⟨w6, hm_w6⟩
      all_goals (exfalso; exact absurd hw (by decide)))
    hge3_cnt (fun v => by rw [hmask_deg]; exact hno0 v) mask_t_pos_B
  refine ⟨e, ?_⟩
  rw [← hb_img]; ext x; simp only [mem_image, mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ => ⟨i, (he i).symm.trans hi⟩, fun ⟨i, hi⟩ => ⟨i, (he i).trans hi⟩⟩

/-- Case C (`c2 = 40, k4 = 0, w1 = 3, w0 = 0`): `L4` is isomorphic to `target_C0` or `target_C1`. -/
lemma classify_C1_triangles (T : Finset (Finset (Fin 7)))
    (hT_c3 : ∀ A ∈ T, A.card = 3)
    (hT_lin : ∀ A ∈ T, ∀ B ∈ T, A ≠ B → (A ∩ B).card ≤ 1)
    (hT_no56 : ∀ A ∈ T, ¬ ((5 : Fin 7) ∈ A ∧ (6 : Fin 7) ∈ A))
    (hdegT : ∀ i : Fin 7, let t := (T.filter fun A => i ∈ A).card; if i.val < 5 then t = 2 ∨ t = 3 else t = 1 ∨ t = 2)
    (hT_part : (T.filter fun A => (5 : Fin 7) ∈ A).card + (T.filter fun A => (6 : Fin 7) ∈ A).card +
      (T.filter fun A => (5 : Fin 7) ∉ A ∧ (6 : Fin 7) ∉ A).card = 5)
    (hT0_sub04 : ∀ A ∈ T.filter (fun A => (5 : Fin 7) ∉ A ∧ (6 : Fin 7) ∉ A), A ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 7)))
    (hC1 : (T.filter fun A => (5 : Fin 7) ∉ A ∧ (6 : Fin 7) ∉ A).card = 1) :
    ∃ σ2 : Fin 7 ≃ Fin 7, ({σ2 5, σ2 6} : Finset (Fin 7)) = {5, 6} ∧
      ∀ w : Fin 13, 3 ≤ (mask target_C1 w).card → (mask target_C1 w).image σ2 ∈ T := by
  classical
  let T5 := T.filter fun A => (5 : Fin 7) ∈ A
  let T6 := T.filter fun A => (6 : Fin 7) ∈ A
  let T0 := T.filter fun A => (5 : Fin 7) ∉ A ∧ (6 : Fin 7) ∉ A
  change T5.card + T6.card + T0.card = 5 at hT_part
  change T0.card = 1 at hC1
  have ht5_bd : T5.card = 1 ∨ T5.card = 2 := by simpa [T5] using hdegT 5
  have ht6_bd : T6.card = 1 ∨ T6.card = 2 := by simpa [T6] using hdegT 6
  have hT5_2 : T5.card = 2 := by omega
  have hT6_2 : T6.card = 2 := by omega
  obtain ⟨A0, hA0_eq⟩ := card_eq_one.mp hC1
  have hA0_T0 : A0 ∈ T0 := hA0_eq.symm ▸ mem_singleton_self A0
  have hA0_T : A0 ∈ T := (mem_filter.mp hA0_T0).1
  have hA0_3 : A0.card = 3 := hT_c3 A0 hA0_T
  have hA0_sub : A0 ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 7)) := hT0_sub04 A0 hA0_T0
  -- Every A ∈ T5 ∪ T6 hits A0 in at most 1 element (linearity with A0)
  have h56_le1_A0 : ∀ A ∈ T5 ∪ T6, (A ∩ A0).card ≤ 1 := fun A hA => by
    have hAT : A ∈ T := by rcases mem_union.mp hA with h | h <;> exact (mem_filter.mp h).1
    have hAne : A ≠ A0 := fun h => by
      subst h; rcases mem_union.mp hA with h5 | h6
      · exact (mem_filter.mp hA0_T0).2.1 (mem_filter.mp h5).2
      · exact (mem_filter.mp hA0_T0).2.2 (mem_filter.mp h6).2
    exact hT_lin A hAT A0 hA0_T hAne
  -- Complement R = {0,1,2,3,4} \ A0 has size 2
  let R : Finset (Fin 7) := ({0, 1, 2, 3, 4} : Finset (Fin 7)) \ A0
  have hR_card : R.card = 2 := by
    rw [card_sdiff_of_subset hA0_sub, hA0_3]; decide
  obtain ⟨r1, r2, hr12, hR_eq⟩ := card_eq_two.mp hR_card
  have hr1_lt5 : r1.val < 5 := lt5_of_mem_01234 r1 (mem_sdiff.mp (hR_eq.symm ▸ mem_insert_self r1 {r2})).1
  have hr2_lt5 : r2.val < 5 := lt5_of_mem_01234 r2 (mem_sdiff.mp (hR_eq.symm ▸ mem_insert_of_mem (mem_singleton_self r2))).1
  -- Any A ∈ T5 ∪ T6 has (A.erase 5 or 6) of card 2 inside {0..4}, hence hits R in ≥ 1 and A0 in ≤ 1
  -- Also sum of deg_T(i) over i < 5 is 15 - 2 - 2 = 11, and deg_T(r1), deg_T(r2) ≥ 2 (and ≤ 2 since r1, r2 ∉ A0 and at most 1 in T5, 1 in T6!)
  have hr_deg_le2 : ∀ r ∈ R, (T.filter fun A => r ∈ A).card = 2 ∧
      (T5.filter fun A => r ∈ A).card = 1 ∧ (T6.filter fun A => r ∈ A).card = 1 := by
    intro r hr
    have hr_lt5 : r.val < 5 := lt5_of_mem_01234 r (mem_sdiff.mp hr).1
    have hr_notA0 : r ∉ A0 := (mem_sdiff.mp hr).2
    have hdeg_ge2 : 2 ≤ (T.filter fun A => r ∈ A).card := by
      have := hdegT r; simp [hr_lt5] at this; omega
    have h5_le1 : (T5.filter fun A => r ∈ A).card ≤ 1 := by
      by_contra hgt
      obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq (by omega : 2 ≤ (T5.filter fun A => r ∈ A).card)
      obtain ⟨A, B, hAB, rfl⟩ := card_eq_two.mp hScard
      have hA := mem_filter.mp (hSsub (mem_insert_self A {B}))
      have hB := mem_filter.mp (hSsub (mem_insert_of_mem (mem_singleton_self B)))
      have hr5 : r ≠ 5 := by intro h; rw [h] at hr_lt5; simp at hr_lt5
      have := (card_pair hr5).symm.trans_le (card_le_card (show ({r, 5} : Finset (Fin 7)) ⊆ A ∩ B from by
        intro x hx; rcases mem_insert.mp hx with rfl | hx
        · exact mem_inter.mpr ⟨hA.2, hB.2⟩
        · rw [mem_singleton.mp hx]; exact mem_inter.mpr ⟨(mem_filter.mp hA.1).2, (mem_filter.mp hB.1).2⟩))
      have := hT_lin A (mem_filter.mp hA.1).1 B (mem_filter.mp hB.1).1 hAB; omega
    have h6_le1 : (T6.filter fun A => r ∈ A).card ≤ 1 := by
      by_contra hgt
      obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq (by omega : 2 ≤ (T6.filter fun A => r ∈ A).card)
      obtain ⟨A, B, hAB, rfl⟩ := card_eq_two.mp hScard
      have hA := mem_filter.mp (hSsub (mem_insert_self A {B}))
      have hB := mem_filter.mp (hSsub (mem_insert_of_mem (mem_singleton_self B)))
      have hr6 : r ≠ 6 := by intro h; rw [h] at hr_lt5; simp at hr_lt5
      have := (card_pair hr6).symm.trans_le (card_le_card (show ({r, 6} : Finset (Fin 7)) ⊆ A ∩ B from by
        intro x hx; rcases mem_insert.mp hx with rfl | hx
        · exact mem_inter.mpr ⟨hA.2, hB.2⟩
        · rw [mem_singleton.mp hx]; exact mem_inter.mpr ⟨(mem_filter.mp hA.1).2, (mem_filter.mp hB.1).2⟩))
      have := hT_lin A (mem_filter.mp hA.1).1 B (mem_filter.mp hB.1).1 hAB; omega
    have hsub : T.filter (fun A => r ∈ A) ⊆ T5.filter (fun A => r ∈ A) ∪ T6.filter (fun A => r ∈ A) := by
      intro A hA; obtain ⟨hAT, hrA⟩ := mem_filter.mp hA
      by_cases h5 : (5 : Fin 7) ∈ A
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hAT, h5⟩, hrA⟩)
      · by_cases h6 : (6 : Fin 7) ∈ A
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hAT, h6⟩, hrA⟩)
        · exfalso; have hA0' : A ∈ T0 := mem_filter.mpr ⟨hAT, h5, h6⟩
          rw [hA0_eq, mem_singleton] at hA0'; subst hA0'; exact hr_notA0 hrA
    have hle := (card_le_card hsub).trans (card_union_le _ _)
    omega
  -- Therefore, the 2 triangles in T5 CANNOT share r1 or r2, and each of r1, r2 lies in a unique A ∈ T5!
  -- Wait: could one A ∈ T5 contain BOTH r1 and r2? NO! Because if {r1, r2, 5} ∈ T5, then the OTHER A' ∈ T5
  -- has A' \ {5} ⊆ A0 (card 2), contradicting |A' ∩ A0| ≤ 1!
  have hT5_split : ∀ A ∈ T5, (A ∩ R).card = 1 ∧ (A ∩ A0).card = 1 := fun A hA => by
    have hAT := (mem_filter.mp hA).1
    have h5A := (mem_filter.mp hA).2
    have h6nA : (6 : Fin 7) ∉ A := fun h6 => hT_no56 A hAT ⟨h5A, h6⟩
    have hsub : A.erase 5 ⊆ R ∪ A0 := fun x hx => by
      obtain ⟨hx5, hxA⟩ := mem_erase.mp hx
      have hx6 : x ≠ 6 := fun h => h6nA (h ▸ hxA)
      have hx04 : x ∈ ({0, 1, 2, 3, 4} : Finset (Fin 7)) := mem_01234_of_ne56 x hx5 hx6
      by_cases hxA0 : x ∈ A0
      · exact mem_union_right _ hxA0
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx04, hxA0⟩)
    have h5nR : (5 : Fin 7) ∉ R := fun h => by have := (mem_sdiff.mp h).1; simp at this
    have h5nA0 : (5 : Fin 7) ∉ A0 := (mem_filter.mp hA0_T0).2.1
    have hAR_eq : A ∩ R = (A.erase 5) ∩ R := by ext x; simp only [mem_inter, mem_erase]; exact ⟨fun ⟨hxA, hxR⟩ => ⟨⟨fun h => h5nR (h ▸ hxR), hxA⟩, hxR⟩, fun ⟨⟨_, hxA⟩, hxR⟩ => ⟨hxA, hxR⟩⟩
    have hAA0_eq : A ∩ A0 = (A.erase 5) ∩ A0 := by ext x; simp only [mem_inter, mem_erase]; exact ⟨fun ⟨hxA, hxA0⟩ => ⟨⟨fun h => h5nA0 (h ▸ hxA0), hxA⟩, hxA0⟩, fun ⟨⟨_, hxA⟩, hxA0⟩ => ⟨hxA, hxA0⟩⟩
    have hsum2 : (A ∩ R).card + (A ∩ A0).card = 2 := by
      rw [hAR_eq, hAA0_eq, ← card_union_of_disjoint (disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2)]
      have : (A.erase 5 ∩ R) ∪ (A.erase 5 ∩ A0) = A.erase 5 := by
        ext x; simp only [mem_union, mem_inter]
        exact ⟨fun h => h.elim And.left And.left, fun hx => by rcases mem_union.mp (hsub hx) with h | h; exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, h⟩⟩
      rw [this, card_erase_of_mem h5A, hT_c3 A hAT]
    have hle1 : (A ∩ A0).card ≤ 1 := h56_le1_A0 A (mem_union_left _ hA)
    -- Could (A ∩ A0).card = 0 (so A ∩ R = R, i.e. r1, r2 ∈ A)? Then the OTHER B ∈ T5 avoids r1, r2, so B ∩ R = ∅, impossible!
    have hAR_le1 : (A ∩ R).card ≤ 1 := by
      by_contra hgt
      have hAR2 : A ∩ R = R := eq_of_subset_of_card_le inter_subset_right (by omega)
      have hB_ex : (T5.erase A).Nonempty := by rw [← card_pos, card_erase_of_mem hA, hT5_2]; omega
      obtain ⟨B, hB⟩ := hB_ex
      obtain ⟨hBA, hBT5⟩ := mem_erase.mp hB
      have hr1_nB : r1 ∉ B := fun hr1B => by
        have hr1A : r1 ∈ A := (mem_inter.mp (hAR2.symm ▸ hR_eq.symm ▸ mem_insert_self r1 {r2})).1
        have h5B := (mem_filter.mp hBT5).2
        have hr15 : r1 ≠ 5 := by intro h; rw [h] at hr1_lt5; simp at hr1_lt5
        have := (card_pair hr15).symm.trans_le (card_le_card (show ({r1, 5} : Finset (Fin 7)) ⊆ A ∩ B from by
          intro x hx; rcases mem_insert.mp hx with rfl | hx
          · exact mem_inter.mpr ⟨hr1A, hr1B⟩
          · rw [mem_singleton.mp hx]; exact mem_inter.mpr ⟨h5A, h5B⟩))
        have := hT_lin A hAT B (mem_filter.mp hBT5).1 (Ne.symm hBA); omega
      have hr2_nB : r2 ∉ B := fun hr2B => by
        have hr2A : r2 ∈ A := (mem_inter.mp (hAR2.symm ▸ hR_eq.symm ▸ mem_insert_of_mem (mem_singleton_self r2))).1
        have h5B := (mem_filter.mp hBT5).2
        have hr25 : r2 ≠ 5 := by intro h; rw [h] at hr2_lt5; simp at hr2_lt5
        have := (card_pair hr25).symm.trans_le (card_le_card (show ({r2, 5} : Finset (Fin 7)) ⊆ A ∩ B from by
          intro x hx; rcases mem_insert.mp hx with rfl | hx
          · exact mem_inter.mpr ⟨hr2A, hr2B⟩
          · rw [mem_singleton.mp hx]; exact mem_inter.mpr ⟨h5A, h5B⟩))
        have := hT_lin A hAT B (mem_filter.mp hBT5).1 (Ne.symm hBA); omega
      have hB_subA0 : B.erase 5 ⊆ A0 := fun x hx => by
        obtain ⟨hx5, hxB⟩ := mem_erase.mp hx
        have hx6 : x ≠ 6 := fun h => hT_no56 B (mem_filter.mp hBT5).1 ⟨(mem_filter.mp hBT5).2, h ▸ hxB⟩
        have hx04 : x ∈ ({0, 1, 2, 3, 4} : Finset (Fin 7)) := mem_01234_of_ne56 x hx5 hx6
        by_contra hxA0
        have hxR : x ∈ R := mem_sdiff.mpr ⟨hx04, hxA0⟩
        rw [hR_eq] at hxR; rcases mem_insert.mp hxR with rfl | h2; exact hr1_nB hxB; exact hr2_nB (mem_singleton.mp h2 ▸ hxB)
      have hB_inter : (B ∩ A0).card ≥ 2 := by
        have h1 : B.erase 5 ⊆ B ∩ A0 := fun x hx => mem_inter.mpr ⟨(mem_erase.mp hx).2, hB_subA0 hx⟩
        have := card_le_card h1; rw [card_erase_of_mem (mem_filter.mp hBT5).2, hT_c3 B (mem_filter.mp hBT5).1] at this; exact this
      have := h56_le1_A0 B (mem_union_left _ hBT5); omega
    omega
  have hT6_split : ∀ A ∈ T6, (A ∩ R).card = 1 ∧ (A ∩ A0).card = 1 := fun A hA => by
    have hAT := (mem_filter.mp hA).1
    have h6A := (mem_filter.mp hA).2
    have h5nA : (5 : Fin 7) ∉ A := fun h5 => hT_no56 A hAT ⟨h5, h6A⟩
    have hsub : A.erase 6 ⊆ R ∪ A0 := fun x hx => by
      obtain ⟨hx6, hxA⟩ := mem_erase.mp hx
      have hx5 : x ≠ 5 := fun h => h5nA (h ▸ hxA)
      have hx04 : x ∈ ({0, 1, 2, 3, 4} : Finset (Fin 7)) := mem_01234_of_ne56 x hx5 hx6
      by_cases hxA0 : x ∈ A0
      · exact mem_union_right _ hxA0
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx04, hxA0⟩)
    have h6nR : (6 : Fin 7) ∉ R := fun h => by have := (mem_sdiff.mp h).1; simp at this
    have h6nA0 : (6 : Fin 7) ∉ A0 := (mem_filter.mp hA0_T0).2.2
    have hAR_eq : A ∩ R = (A.erase 6) ∩ R := by ext x; simp only [mem_inter, mem_erase]; exact ⟨fun ⟨hxA, hxR⟩ => ⟨⟨fun h => h6nR (h ▸ hxR), hxA⟩, hxR⟩, fun ⟨⟨_, hxA⟩, hxR⟩ => ⟨hxA, hxR⟩⟩
    have hAA0_eq : A ∩ A0 = (A.erase 6) ∩ A0 := by ext x; simp only [mem_inter, mem_erase]; exact ⟨fun ⟨hxA, hxA0⟩ => ⟨⟨fun h => h6nA0 (h ▸ hxA0), hxA⟩, hxA0⟩, fun ⟨⟨_, hxA⟩, hxA0⟩ => ⟨hxA, hxA0⟩⟩
    have hsum2 : (A ∩ R).card + (A ∩ A0).card = 2 := by
      rw [hAR_eq, hAA0_eq, ← card_union_of_disjoint (disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2)]
      have : (A.erase 6 ∩ R) ∪ (A.erase 6 ∩ A0) = A.erase 6 := by
        ext x; simp only [mem_union, mem_inter]
        exact ⟨fun h => h.elim And.left And.left, fun hx => by rcases mem_union.mp (hsub hx) with h | h; exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, h⟩⟩
      rw [this, card_erase_of_mem h6A, hT_c3 A hAT]
    have hle1 : (A ∩ A0).card ≤ 1 := h56_le1_A0 A (mem_union_right _ hA)
    have hAR_le1 : (A ∩ R).card ≤ 1 := by
      by_contra hgt
      have hAR2 : A ∩ R = R := eq_of_subset_of_card_le inter_subset_right (by omega)
      have hB_ex : (T6.erase A).Nonempty := by rw [← card_pos, card_erase_of_mem hA, hT6_2]; omega
      obtain ⟨B, hB⟩ := hB_ex
      obtain ⟨hBA, hBT6⟩ := mem_erase.mp hB
      have hr1_nB : r1 ∉ B := fun hr1B => by
        have hr1A : r1 ∈ A := (mem_inter.mp (hAR2.symm ▸ hR_eq.symm ▸ mem_insert_self r1 {r2})).1
        have h6B := (mem_filter.mp hBT6).2
        have hr16 : r1 ≠ 6 := by intro h; rw [h] at hr1_lt5; simp at hr1_lt5
        have := (card_pair hr16).symm.trans_le (card_le_card (show ({r1, 6} : Finset (Fin 7)) ⊆ A ∩ B from by
          intro x hx; rcases mem_insert.mp hx with rfl | hx
          · exact mem_inter.mpr ⟨hr1A, hr1B⟩
          · rw [mem_singleton.mp hx]; exact mem_inter.mpr ⟨h6A, h6B⟩))
        have := hT_lin A hAT B (mem_filter.mp hBT6).1 (Ne.symm hBA); omega
      have hr2_nB : r2 ∉ B := fun hr2B => by
        have hr2A : r2 ∈ A := (mem_inter.mp (hAR2.symm ▸ hR_eq.symm ▸ mem_insert_of_mem (mem_singleton_self r2))).1
        have h6B := (mem_filter.mp hBT6).2
        have hr26 : r2 ≠ 6 := by intro h; rw [h] at hr2_lt5; simp at hr2_lt5
        have := (card_pair hr26).symm.trans_le (card_le_card (show ({r2, 6} : Finset (Fin 7)) ⊆ A ∩ B from by
          intro x hx; rcases mem_insert.mp hx with rfl | hx
          · exact mem_inter.mpr ⟨hr2A, hr2B⟩
          · rw [mem_singleton.mp hx]; exact mem_inter.mpr ⟨h6A, h6B⟩))
        have := hT_lin A hAT B (mem_filter.mp hBT6).1 (Ne.symm hBA); omega
      have hB_subA0 : B.erase 6 ⊆ A0 := fun x hx => by
        obtain ⟨hx6, hxB⟩ := mem_erase.mp hx
        have hx5 : x ≠ 5 := fun h => hT_no56 B (mem_filter.mp hBT6).1 ⟨h ▸ hxB, (mem_filter.mp hBT6).2⟩
        have hx04 : x ∈ ({0, 1, 2, 3, 4} : Finset (Fin 7)) := mem_01234_of_ne56 x hx5 hx6
        by_contra hxA0
        have hxR : x ∈ R := mem_sdiff.mpr ⟨hx04, hxA0⟩
        rw [hR_eq] at hxR; rcases mem_insert.mp hxR with rfl | h2; exact hr1_nB hxB; exact hr2_nB (mem_singleton.mp h2 ▸ hxB)
      have hB_inter : (B ∩ A0).card ≥ 2 := by
        have h1 : B.erase 6 ⊆ B ∩ A0 := fun x hx => mem_inter.mpr ⟨(mem_erase.mp hx).2, hB_subA0 hx⟩
        have := card_le_card h1; rw [card_erase_of_mem (mem_filter.mp hBT6).2, hT_c3 B (mem_filter.mp hBT6).1] at this; exact this
      have := h56_le1_A0 B (mem_union_right _ hBT6); omega
    omega
  -- So the 2 triangles in T5 are {x1, r1, 5} and {x2, r2, 5} with x1 ≠ x2 in A0!
  -- And the 2 triangles in T6 are {y1, r1, 6} and {y2, r2, 6} with y1 ≠ y2 in A0!
  obtain ⟨B51, hB51⟩ := card_pos.mp (by have := (hr_deg_le2 r1 (hR_eq.symm ▸ mem_insert_self r1 {r2})).2.1; omega : 0 < (T5.filter fun A => r1 ∈ A).card)
  obtain ⟨B52, hB52⟩ := card_pos.mp (by have := (hr_deg_le2 r2 (hR_eq.symm ▸ mem_insert_of_mem (mem_singleton_self r2))).2.1; omega : 0 < (T5.filter fun A => r2 ∈ A).card)
  obtain ⟨B61, hB61⟩ := card_pos.mp (by have := (hr_deg_le2 r1 (hR_eq.symm ▸ mem_insert_self r1 {r2})).2.2; omega : 0 < (T6.filter fun A => r1 ∈ A).card)
  obtain ⟨B62, hB62⟩ := card_pos.mp (by have := (hr_deg_le2 r2 (hR_eq.symm ▸ mem_insert_of_mem (mem_singleton_self r2))).2.2; omega : 0 < (T6.filter fun A => r2 ∈ A).card)
  obtain ⟨hB51_5, hr1_B51⟩ := mem_filter.mp hB51
  obtain ⟨hB52_5, hr2_B52⟩ := mem_filter.mp hB52
  obtain ⟨hB61_6, hr1_B61⟩ := mem_filter.mp hB61
  obtain ⟨hB62_6, hr2_B62⟩ := mem_filter.mp hB62
  obtain ⟨x1, hx1_eq⟩ := card_eq_one.mp (hT5_split B51 hB51_5).2
  obtain ⟨x2, hx2_eq⟩ := card_eq_one.mp (hT5_split B52 hB52_5).2
  obtain ⟨y1, hy1_eq⟩ := card_eq_one.mp (hT6_split B61 hB61_6).2
  obtain ⟨y2, hy2_eq⟩ := card_eq_one.mp (hT6_split B62 hB62_6).2
  have hx1_A0 : x1 ∈ A0 := (mem_inter.mp (hx1_eq.symm ▸ mem_singleton_self x1)).2
  have hx2_A0 : x2 ∈ A0 := (mem_inter.mp (hx2_eq.symm ▸ mem_singleton_self x2)).2
  have hy1_A0 : y1 ∈ A0 := (mem_inter.mp (hy1_eq.symm ▸ mem_singleton_self y1)).2
  have hy2_A0 : y2 ∈ A0 := (mem_inter.mp (hy2_eq.symm ▸ mem_singleton_self y2)).2
  have hx1_B51 : x1 ∈ B51 := (mem_inter.mp (hx1_eq.symm ▸ mem_singleton_self x1)).1
  have hx2_B52 : x2 ∈ B52 := (mem_inter.mp (hx2_eq.symm ▸ mem_singleton_self x2)).1
  have hy1_B61 : y1 ∈ B61 := (mem_inter.mp (hy1_eq.symm ▸ mem_singleton_self y1)).1
  have hy2_B62 : y2 ∈ B62 := (mem_inter.mp (hy2_eq.symm ▸ mem_singleton_self y2)).1
  -- Helper: B51 = {x1, r1, 5}, B52 = {x2, r2, 5}, B61 = {y1, r1, 6}, B62 = {y2, r2, 6}
  have mk_tri : ∀ (B : Finset (Fin 7)) (x r k : Fin 7), B ∈ T → x ∈ A0 → r ∈ R → (k = 5 ∨ k = 6) →
      x ∈ B → r ∈ B → k ∈ B → B = {x, r, k} := fun B x r k hBT hxA hrR hk hxB hrB hkB => by
    have hxr : x ≠ r := fun h => (mem_sdiff.mp hrR).2 (h ▸ hxA)
    have hxk : x ≠ k := fun h => by
      subst h; rcases hk with rfl | rfl
      · exact (mem_filter.mp hA0_T0).2.1 hxA
      · exact (mem_filter.mp hA0_T0).2.2 hxA
    have hrk : r ≠ k := fun h => by
      have := (mem_sdiff.mp hrR).1; subst h; rcases hk with rfl | rfl <;> simp at this
    refine (eq_of_subset_of_card_le (fun z hz => ?_) ?_).symm
    · rcases mem_insert.mp hz with rfl | hz
      · exact hxB
      · rcases mem_insert.mp hz with rfl | hz; exact hrB; rw [mem_singleton.mp hz]; exact hkB
    · rw [card_insert_of_notMem (by simp [hxr, hxk]), card_pair hrk, hT_c3 B hBT]
  have hB51_eq : B51 = {x1, r1, 5} := mk_tri B51 x1 r1 5 (mem_filter.mp hB51_5).1 hx1_A0 (hR_eq.symm ▸ mem_insert_self r1 {r2}) (Or.inl rfl) hx1_B51 hr1_B51 (mem_filter.mp hB51_5).2
  have hB52_eq : B52 = {x2, r2, 5} := mk_tri B52 x2 r2 5 (mem_filter.mp hB52_5).1 hx2_A0 (hR_eq.symm ▸ mem_insert_of_mem (mem_singleton_self r2)) (Or.inl rfl) hx2_B52 hr2_B52 (mem_filter.mp hB52_5).2
  have hB61_eq : B61 = {y1, r1, 6} := mk_tri B61 y1 r1 6 (mem_filter.mp hB61_6).1 hy1_A0 (hR_eq.symm ▸ mem_insert_self r1 {r2}) (Or.inr rfl) hy1_B61 hr1_B61 (mem_filter.mp hB61_6).2
  have hB62_eq : B62 = {y2, r2, 6} := mk_tri B62 y2 r2 6 (mem_filter.mp hB62_6).1 hy2_A0 (hR_eq.symm ▸ mem_insert_of_mem (mem_singleton_self r2)) (Or.inr rfl) hy2_B62 hr2_B62 (mem_filter.mp hB62_6).2
  -- Linearity forces x1 ≠ x2, y1 ≠ y2, x1 ≠ y1, x2 ≠ y2!
  have hB51_ne_52 : B51 ≠ B52 := fun h => by
    have hr2_in : r2 ∈ B51 := h ▸ hr2_B52
    rw [hB51_eq] at hr2_in
    rcases mem_insert.mp hr2_in with h1 | h'
    · exact (mem_sdiff.mp (hR_eq.symm ▸ mem_insert_of_mem (mem_singleton_self r2))).2 (h1 ▸ hx1_A0)
    · rcases mem_insert.mp h' with h2 | h3
      · exact hr12 h2.symm
      · have := mem_singleton.mp h3; rw [this] at hr2_lt5; simp at hr2_lt5
  have hB61_ne_62 : B61 ≠ B62 := fun h => by
    have hr2_in : r2 ∈ B61 := h ▸ hr2_B62
    rw [hB61_eq] at hr2_in
    rcases mem_insert.mp hr2_in with h1 | h'
    · exact (mem_sdiff.mp (hR_eq.symm ▸ mem_insert_of_mem (mem_singleton_self r2))).2 (h1 ▸ hy1_A0)
    · rcases mem_insert.mp h' with h2 | h3
      · exact hr12 h2.symm
      · have := mem_singleton.mp h3; rw [this] at hr2_lt5; simp at hr2_lt5
  have hx12 : x1 ≠ x2 := fun h => by
    subst h
    have hx5 : x1 ≠ 5 := fun h5 => (mem_filter.mp hA0_T0).2.1 (h5 ▸ hx1_A0)
    have := (card_pair hx5).symm.trans_le (card_le_card (show ({x1, 5} : Finset (Fin 7)) ⊆ B51 ∩ B52 from by
      intro z hz; rcases mem_insert.mp hz with rfl | hz
      · exact mem_inter.mpr ⟨hx1_B51, hx2_B52⟩
      · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨(mem_filter.mp hB51_5).2, (mem_filter.mp hB52_5).2⟩))
    have := hT_lin B51 (mem_filter.mp hB51_5).1 B52 (mem_filter.mp hB52_5).1 hB51_ne_52; omega
  have hy12 : y1 ≠ y2 := fun h => by
    subst h
    have hy6 : y1 ≠ 6 := fun h6 => (mem_filter.mp hA0_T0).2.2 (h6 ▸ hy1_A0)
    have := (card_pair hy6).symm.trans_le (card_le_card (show ({y1, 6} : Finset (Fin 7)) ⊆ B61 ∩ B62 from by
      intro z hz; rcases mem_insert.mp hz with rfl | hz
      · exact mem_inter.mpr ⟨hy1_B61, hy2_B62⟩
      · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨(mem_filter.mp hB61_6).2, (mem_filter.mp hB62_6).2⟩))
    have := hT_lin B61 (mem_filter.mp hB61_6).1 B62 (mem_filter.mp hB62_6).1 hB61_ne_62; omega
  have hxy1 : x1 ≠ y1 := fun h => by
    subst h
    have hxr : x1 ≠ r1 := fun hr => (mem_sdiff.mp (hR_eq.symm ▸ mem_insert_self r1 {r2})).2 (hr ▸ hx1_A0)
    have hneB : B51 ≠ B61 := fun hB => hT_no56 B51 (mem_filter.mp hB51_5).1 ⟨(mem_filter.mp hB51_5).2, hB ▸ (mem_filter.mp hB61_6).2⟩
    have := (card_pair hxr).symm.trans_le (card_le_card (show ({x1, r1} : Finset (Fin 7)) ⊆ B51 ∩ B61 from by
      intro z hz; rcases mem_insert.mp hz with rfl | hz
      · exact mem_inter.mpr ⟨hx1_B51, hy1_B61⟩
      · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨hr1_B51, hr1_B61⟩))
    have := hT_lin B51 (mem_filter.mp hB51_5).1 B61 (mem_filter.mp hB61_6).1 hneB; omega
  have hxy2 : x2 ≠ y2 := fun h => by
    subst h
    have hxr : x2 ≠ r2 := fun hr => (mem_sdiff.mp (hR_eq.symm ▸ mem_insert_of_mem (mem_singleton_self r2))).2 (hr ▸ hx2_A0)
    have hneB : B52 ≠ B62 := fun hB => hT_no56 B52 (mem_filter.mp hB52_5).1 ⟨(mem_filter.mp hB52_5).2, hB ▸ (mem_filter.mp hB62_6).2⟩
    have := (card_pair hxr).symm.trans_le (card_le_card (show ({x2, r2} : Finset (Fin 7)) ⊆ B52 ∩ B62 from by
      intro z hz; rcases mem_insert.mp hz with rfl | hz
      · exact mem_inter.mpr ⟨hx2_B52, hy2_B62⟩
      · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨hr2_B52, hr2_B62⟩))
    have := hT_lin B52 (mem_filter.mp hB52_5).1 B62 (mem_filter.mp hB62_6).1 hneB; omega
  -- Show {x1, x2} ∩ {y1, y2} has size 1 (cannot be 0 since |A0| = 3, cannot be 2 since 3rd element of A0 would have deg_T = 1!)
  have hnot_both : ¬ (x1 = y2 ∧ x2 = y1) := by
    rintro ⟨rfl, rfl⟩
    have hex_z : (A0 \ {x1, x2}).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset (insert_subset hx1_A0 (singleton_subset_iff.mpr hx2_A0)), hA0_3, card_pair hx12]; omega
    obtain ⟨z, hz⟩ := hex_z
    obtain ⟨hzA0, hznot⟩ := mem_sdiff.mp hz
    have hz1 : z ≠ x1 := fun h => hznot (h ▸ mem_insert_self _ _)
    have hz2 : z ≠ x2 := fun h => hznot (h ▸ mem_insert_of_mem (mem_singleton_self _))
    have hz_lt5 : z.val < 5 := lt5_of_mem_01234 z (hA0_sub hzA0)
    have hz_deg : 2 ≤ (T.filter fun A => z ∈ A).card := by have := hdegT z; simp [hz_lt5] at this; omega
    have hT_eq : T = {A0, B51, B52, B61, B62} := by
      have hT5_eq : T5 = {B51, B52} := (eq_of_subset_of_card_le (insert_subset hB51_5 (singleton_subset_iff.mpr hB52_5)) (by rw [card_pair hB51_ne_52, hT5_2])).symm
      have hT6_eq : T6 = {B61, B62} := (eq_of_subset_of_card_le (insert_subset hB61_6 (singleton_subset_iff.mpr hB62_6)) (by rw [card_pair hB61_ne_62, hT6_2])).symm
      ext A; constructor
      · intro hAT
        by_cases h5 : (5 : Fin 7) ∈ A
        · have : A ∈ T5 := mem_filter.mpr ⟨hAT, h5⟩
          rw [hT5_eq] at this; rcases mem_insert.mp this with rfl | h; simp; rw [mem_singleton.mp h]; simp
        · by_cases h6 : (6 : Fin 7) ∈ A
          · have : A ∈ T6 := mem_filter.mpr ⟨hAT, h6⟩
            rw [hT6_eq] at this; rcases mem_insert.mp this with rfl | h; simp; rw [mem_singleton.mp h]; simp
          · have : A ∈ T0 := mem_filter.mpr ⟨hAT, h5, h6⟩
            rw [hA0_eq, mem_singleton] at this; simp [this]
      · intro h; simp only [mem_insert, mem_singleton] at h
        rcases h with rfl | rfl | rfl | rfl | rfl
        · exact hA0_T
        · exact (mem_filter.mp hB51_5).1
        · exact (mem_filter.mp hB52_5).1
        · exact (mem_filter.mp hB61_6).1
        · exact (mem_filter.mp hB62_6).1
    have hsub1 : T.filter (fun A => z ∈ A) ⊆ {A0} := by
      intro A hA; obtain ⟨hAT, hzA⟩ := mem_filter.mp hA
      rw [hT_eq] at hAT; simp only [mem_insert, mem_singleton] at hAT ⊢
      rcases hAT with rfl | rfl | rfl | rfl | rfl
      · rfl
      · exfalso; rw [hB51_eq] at hzA; simp only [mem_insert, mem_singleton] at hzA
        rcases hzA with h | h | h
        · exact hz1 h
        · exact (mem_sdiff.mp (hR_eq.symm ▸ mem_insert_self r1 {r2})).2 (h ▸ hzA0)
        · rw [h] at hz_lt5; simp at hz_lt5
      · exfalso; rw [hB52_eq] at hzA; simp only [mem_insert, mem_singleton] at hzA
        rcases hzA with h | h | h
        · exact hz2 h
        · exact (mem_sdiff.mp (hR_eq.symm ▸ mem_insert_of_mem (mem_singleton_self r2))).2 (h ▸ hzA0)
        · rw [h] at hz_lt5; simp at hz_lt5
      · exfalso; rw [hB61_eq] at hzA; simp only [mem_insert, mem_singleton] at hzA
        rcases hzA with h | h | h
        · exact hz2 h
        · exact (mem_sdiff.mp (hR_eq.symm ▸ mem_insert_self r1 {r2})).2 (h ▸ hzA0)
        · rw [h] at hz_lt5; simp at hz_lt5
      · exfalso; rw [hB62_eq] at hzA; simp only [mem_insert, mem_singleton] at hzA
        rcases hzA with h | h | h
        · exact hz1 h
        · exact (mem_sdiff.mp (hR_eq.symm ▸ mem_insert_of_mem (mem_singleton_self r2))).2 (h ▸ hzA0)
        · rw [h] at hz_lt5; simp at hz_lt5
    have := card_le_card hsub1; simp at this; omega
  have hcases : (x1 = y2 ∧ x2 ≠ y1) ∨ (x2 = y1 ∧ x1 ≠ y2) := by
    by_cases h1 : x1 = y2
    · exact Or.inl ⟨h1, fun h2 => hnot_both ⟨h1, h2⟩⟩
    · by_cases h2 : x2 = y1
      · exact Or.inr ⟨h2, h1⟩
      · exfalso
        have hsub : ({x1, x2, y1, y2} : Finset (Fin 7)) ⊆ A0 := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl <;> assumption
        have h4 : ({x1, x2, y1, y2} : Finset (Fin 7)).card = 4 := by
          rw [card_insert_of_notMem (by simp [hx12, hxy1, h1]),
              card_insert_of_notMem (by simp [h2, hxy2]), card_pair hy12]
        have := card_le_card hsub; omega
  -- Build σ2 for target_C1 from (a0, a1, a2, a3, a4)
  have hfinish_C1 : ∀ (a0 a1 a2 a3 a4 : Fin 7),
      a0 ∈ A0 → a1 ∈ A0 → a2 ∈ A0 → a0 ≠ a1 → a0 ≠ a2 → a1 ≠ a2 →
      a3 ∈ R → a4 ∈ R → a3 ≠ a4 →
      ({a0, a3, 5} : Finset (Fin 7)) ∈ T → ({a0, a4, 6} : Finset (Fin 7)) ∈ T →
      ({a1, a3, 6} : Finset (Fin 7)) ∈ T → ({a2, a4, 5} : Finset (Fin 7)) ∈ T →
      ∃ σ2 : Fin 7 ≃ Fin 7, ({σ2 5, σ2 6} : Finset (Fin 7)) = {5, 6} ∧
        ∀ w : Fin 13, 3 ≤ (mask target_C1 w).card → (mask target_C1 w).image σ2 ∈ T := by
    intro a0 a1 a2 a3 a4 ha0 ha1 ha2 h01 h02 h12 ha3 ha4 h34 h035 h046 h136 h245
    have hA0_3eq : A0 = {a0, a1, a2} := (eq_of_subset_of_card_le (by
      intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption)
      (by rw [card_insert_of_notMem (by simp [h01, h02]), card_pair h12, hA0_3])).symm
    have hA_ne_R : ∀ a ∈ A0, ∀ r ∈ R, a ≠ r := fun a ha r hr h => (mem_sdiff.mp hr).2 (h ▸ ha)
    have hA_lt5 : ∀ a ∈ A0, a.val < 5 := fun a ha => lt5_of_mem_01234 a (hA0_sub ha)
    have hR_lt5 : ∀ r ∈ R, r.val < 5 := fun r hr => lt5_of_mem_01234 r (mem_sdiff.mp hr).1
    have hlt5_ne : ∀ x : Fin 7, x.val < 5 → x ≠ 5 ∧ x ≠ 6 := fun x hx =>
      ⟨fun h => by rw [h] at hx; simp at hx, fun h => by rw [h] at hx; simp at hx⟩
    let l2 : List (Fin 7) := [a0, a1, a2, a3, a4, 5, 6]
    have hl2_nd : l2.Nodup := by
      simp only [l2, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨⟨h01, h02, hA_ne_R a0 ha0 a3 ha3, hA_ne_R a0 ha0 a4 ha4, (hlt5_ne a0 (hA_lt5 a0 ha0)).1, (hlt5_ne a0 (hA_lt5 a0 ha0)).2⟩,
        ⟨h12, hA_ne_R a1 ha1 a3 ha3, hA_ne_R a1 ha1 a4 ha4, (hlt5_ne a1 (hA_lt5 a1 ha1)).1, (hlt5_ne a1 (hA_lt5 a1 ha1)).2⟩,
        ⟨hA_ne_R a2 ha2 a3 ha3, hA_ne_R a2 ha2 a4 ha4, (hlt5_ne a2 (hA_lt5 a2 ha2)).1, (hlt5_ne a2 (hA_lt5 a2 ha2)).2⟩,
        ⟨h34, (hlt5_ne a3 (hR_lt5 a3 ha3)).1, (hlt5_ne a3 (hR_lt5 a3 ha3)).2⟩,
        ⟨(hlt5_ne a4 (hR_lt5 a4 ha4)).1, (hlt5_ne a4 (hR_lt5 a4 ha4)).2⟩, by decide⟩
    let g2 : Fin 7 → Fin 7 := fun i => l2.get ⟨i.val, by simp [l2]⟩
    have hg2_inj : Function.Injective g2 := perm7_inj_list l2 rfl hl2_nd
    let σ2 : Fin 7 ≃ Fin 7 := Equiv.ofBijective g2 (Finite.injective_iff_bijective.mp hg2_inj)
    refine ⟨σ2, by simp [σ2, g2, l2], fun w hw => ?_⟩
    fin_cases w
    · change ({0, 1, 2} : Finset (Fin 7)).image g2 ∈ T
      have : ({0, 1, 2} : Finset (Fin 7)).image g2 = A0 := by rw [hA0_3eq]; ext z; simp [g2, l2]
      rwa [this]
    · change ({0, 3, 5} : Finset (Fin 7)).image g2 ∈ T
      have : ({0, 3, 5} : Finset (Fin 7)).image g2 = {a0, a3, 5} := by ext z; simp [g2, l2]
      rwa [this]
    · change ({0, 4, 6} : Finset (Fin 7)).image g2 ∈ T
      have : ({0, 4, 6} : Finset (Fin 7)).image g2 = {a0, a4, 6} := by ext z; simp [g2, l2]
      rwa [this]
    · change ({1, 3, 6} : Finset (Fin 7)).image g2 ∈ T
      have : ({1, 3, 6} : Finset (Fin 7)).image g2 = {a1, a3, 6} := by ext z; simp [g2, l2]
      rwa [this]
    · change ({2, 4, 5} : Finset (Fin 7)).image g2 ∈ T
      have : ({2, 4, 5} : Finset (Fin 7)).image g2 = {a2, a4, 5} := by ext z; simp [g2, l2]
      rwa [this]
    all_goals (exfalso; exact absurd hw (by decide))
  rcases hcases with ⟨hx1y2, hx2y1⟩ | ⟨hx2y1, hx1y2⟩
  · exact hfinish_C1 x1 y1 x2 r1 r2 hx1_A0 hy1_A0 hx2_A0 hxy1 hx12 (Ne.symm hx2y1)
      (hR_eq.symm ▸ mem_insert_self r1 {r2}) (hR_eq.symm ▸ mem_insert_of_mem (mem_singleton_self r2)) hr12
      (hB51_eq ▸ (mem_filter.mp hB51_5).1) (hx1y2 ▸ hB62_eq ▸ (mem_filter.mp hB62_6).1)
      (hB61_eq ▸ (mem_filter.mp hB61_6).1) (hB52_eq ▸ (mem_filter.mp hB52_5).1)
  · exact hfinish_C1 x2 y2 x1 r2 r1 hx2_A0 hy2_A0 hx1_A0 hxy2 hx12.symm hx1y2.symm
      (hR_eq.symm ▸ mem_insert_of_mem (mem_singleton_self r2)) (hR_eq.symm ▸ mem_insert_self r1 {r2}) hr12.symm
      (hB52_eq ▸ (mem_filter.mp hB52_5).1) (hx2y1 ▸ hB61_eq ▸ (mem_filter.mp hB61_6).1)
      (hB62_eq ▸ (mem_filter.mp hB62_6).1) (hB51_eq ▸ (mem_filter.mp hB51_5).1)

lemma classify_C0_triangles (T : Finset (Finset (Fin 7)))
    (hT_c3 : ∀ A ∈ T, A.card = 3)
    (hT_lin : ∀ A ∈ T, ∀ B ∈ T, A ≠ B → (A ∩ B).card ≤ 1)
    (hT_no56 : ∀ A ∈ T, ¬ ((5 : Fin 7) ∈ A ∧ (6 : Fin 7) ∈ A))
    (hdegT : ∀ i : Fin 7, let t := (T.filter fun A => i ∈ A).card; if i.val < 5 then t = 2 ∨ t = 3 else t = 1 ∨ t = 2)
    (hT_part : (T.filter fun A => (5 : Fin 7) ∈ A).card + (T.filter fun A => (6 : Fin 7) ∈ A).card +
      (T.filter fun A => (5 : Fin 7) ∉ A ∧ (6 : Fin 7) ∉ A).card = 5)
    (hT0_sub04 : ∀ A ∈ T.filter (fun A => (5 : Fin 7) ∉ A ∧ (6 : Fin 7) ∉ A), A ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 7)))
    (hT0_le2 : (T.filter fun A => (5 : Fin 7) ∉ A ∧ (6 : Fin 7) ∉ A).card ≤ 2)
    (hC1 : (T.filter fun A => (5 : Fin 7) ∉ A ∧ (6 : Fin 7) ∉ A).card ≠ 1) :
    ∃ σ2 : Fin 7 ≃ Fin 7, ({σ2 5, σ2 6} : Finset (Fin 7)) = {5, 6} ∧
      ∀ w : Fin 13, 3 ≤ (mask target_C0 w).card → (mask target_C0 w).image σ2 ∈ T := by
  classical
  let T5 := T.filter fun A => (5 : Fin 7) ∈ A
  let T6 := T.filter fun A => (6 : Fin 7) ∈ A
  let T0 := T.filter fun A => (5 : Fin 7) ∉ A ∧ (6 : Fin 7) ∉ A
  change T5.card + T6.card + T0.card = 5 at hT_part
  change T0.card ≤ 2 at hT0_le2
  change T0.card ≠ 1 at hC1
  have ht5_bd : T5.card = 1 ∨ T5.card = 2 := by simpa [T5] using hdegT 5
  have ht6_bd : T6.card = 1 ∨ T6.card = 2 := by simpa [T6] using hdegT 6
  have hT0_2 : T0.card = 2 := by omega
  obtain ⟨A, B, hAB, hT0_eq⟩ := card_eq_two.mp hT0_2
  have hA0 : A ∈ T0 := hT0_eq.symm ▸ mem_insert_self A {B}
  have hB0 : B ∈ T0 := hT0_eq.symm ▸ mem_insert_of_mem (mem_singleton_self B)
  have hAT : A ∈ T := (mem_filter.mp hA0).1
  have hBT : B ∈ T := (mem_filter.mp hB0).1
  have hA3 : A.card = 3 := hT_c3 A hAT
  have hB3 : B.card = 3 := hT_c3 B hBT
  have hAB_le : (A ∩ B).card ≤ 1 := hT_lin A hAT B hBT hAB
  have hAB_sub : A ∪ B ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 7)) := union_subset (hT0_sub04 A hA0) (hT0_sub04 B hB0)
  have hAB_inter1 : (A ∩ B).card = 1 := by
    have h1 := card_union_add_card_inter A B
    have h2 := card_le_card hAB_sub
    have h5 : ({0, 1, 2, 3, 4} : Finset (Fin 7)).card = 5 := by decide
    omega
  have hAB_un : A ∪ B = ({0, 1, 2, 3, 4} : Finset (Fin 7)) := by
    have h1 := card_union_add_card_inter A B
    have h5 : ({0, 1, 2, 3, 4} : Finset (Fin 7)).card = 5 := by decide
    exact eq_of_subset_of_card_le hAB_sub (by omega)
  obtain ⟨a0, ha0_eq⟩ := card_eq_one.mp hAB_inter1
  have ha0_A : a0 ∈ A := (mem_inter.mp (ha0_eq.symm ▸ mem_singleton_self a0)).1
  have ha0_B : a0 ∈ B := (mem_inter.mp (ha0_eq.symm ▸ mem_singleton_self a0)).2
  -- Choose (k1, k2) = (5, 6) or (6, 5) so |Tk1| = 1, |Tk2| = 2
  obtain ⟨k1, k2, hk12, hk_set, hTk1_1, hTk2_2⟩ :
      ∃ k1 k2 : Fin 7, k1 ≠ k2 ∧ ({k1, k2} : Finset (Fin 7)) = {5, 6} ∧
        (T.filter fun C => k1 ∈ C).card = 1 ∧ (T.filter fun C => k2 ∈ C).card = 2 := by
    by_cases h51 : T5.card = 1
    · exact ⟨5, 6, by decide, rfl, h51, by change T6.card = 2; omega⟩
    · exact ⟨6, 5, by decide, by decide, by change T6.card = 1; omega, by change T5.card = 2; omega⟩
  -- Every C ∈ T containing k1 or k2 avoids a0 and hits A.erase a0 and B.erase a0 in 1 element each!
  have hC_split : ∀ (k : Fin 7), k ∈ ({5, 6} : Finset (Fin 7)) → ∀ C ∈ T, k ∈ C →
      a0 ∉ C ∧ (C ∩ A.erase a0).card = 1 ∧ (C ∩ B.erase a0).card = 1 := by
    intro k hk C hCT hkC
    have hk_ne_04 : ∀ x ∈ ({0, 1, 2, 3, 4} : Finset (Fin 7)), x ≠ k := fun x hx h => by
      subst h; rcases mem_insert.mp hk with rfl | hk'
      · exact (by decide : (5 : Fin 7) ∉ ({0, 1, 2, 3, 4} : Finset (Fin 7))) hx
      · exact (by decide : (6 : Fin 7) ∉ ({0, 1, 2, 3, 4} : Finset (Fin 7))) (mem_singleton.mp hk' ▸ hx)
    have hC_neA : C ≠ A := fun h => by
      subst h; rcases mem_insert.mp hk with rfl | hk'
      · exact (mem_filter.mp hA0).2.1 hkC
      · exact (mem_filter.mp hA0).2.2 (mem_singleton.mp hk' ▸ hkC)
    have hC_neB : C ≠ B := fun h => by
      subst h; rcases mem_insert.mp hk with rfl | hk'
      · exact (mem_filter.mp hB0).2.1 hkC
      · exact (mem_filter.mp hB0).2.2 (mem_singleton.mp hk' ▸ hkC)
    have hCer_sub : C.erase k ⊆ A ∪ B := fun x hx => by
      obtain ⟨hxk, hxC⟩ := mem_erase.mp hx
      have hnot56 : ¬((5 : Fin 7) ∈ C ∧ (6 : Fin 7) ∈ C) := hT_no56 C hCT
      have hx56 : x ≠ 5 ∧ x ≠ 6 := by
        rcases mem_insert.mp hk with rfl | hk'
        · exact ⟨hxk, fun h => hnot56 ⟨hkC, h ▸ hxC⟩⟩
        · rw [mem_singleton.mp hk'] at hxk hkC
          exact ⟨fun h => hnot56 ⟨h ▸ hxC, hkC⟩, hxk⟩
      rw [hAB_un]; exact mem_01234_of_ne56 x hx56.1 hx56.2
    have hna0 : a0 ∉ C := fun ha0C => by
      have h2 : (C.erase k).card = 2 := by rw [card_erase_of_mem hkC, hT_c3 C hCT]
      have ha0_in : a0 ∈ C.erase k := mem_erase.mpr ⟨hk_ne_04 a0 (hT0_sub04 A hA0 ha0_A), ha0C⟩
      have h1 : ((C.erase k).erase a0).card = 1 := by rw [card_erase_of_mem ha0_in, h2]
      obtain ⟨x, hx_eq⟩ := card_eq_one.mp h1
      have hx_er : x ∈ (C.erase k).erase a0 := hx_eq.symm ▸ mem_singleton_self x
      have hxa0 : x ≠ a0 := (mem_erase.mp hx_er).1
      have hxC : x ∈ C := (mem_erase.mp (mem_erase.mp hx_er).2).2
      have hxAB : x ∈ A ∪ B := hCer_sub (mem_erase.mp hx_er).2
      rcases mem_union.mp hxAB with hxA | hxB
      · have := (card_pair hxa0).symm.trans_le (card_le_card (show ({x, a0} : Finset (Fin 7)) ⊆ C ∩ A from by
          intro z hz; rcases mem_insert.mp hz with rfl | hz; exact mem_inter.mpr ⟨hxC, hxA⟩
          rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨ha0C, ha0_A⟩))
        have := hT_lin C hCT A hAT hC_neA; omega
      · have := (card_pair hxa0).symm.trans_le (card_le_card (show ({x, a0} : Finset (Fin 7)) ⊆ C ∩ B from by
          intro z hz; rcases mem_insert.mp hz with rfl | hz; exact mem_inter.mpr ⟨hxC, hxB⟩
          rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨ha0C, ha0_B⟩))
        have := hT_lin C hCT B hBT hC_neB; omega
    have hdjAB : Disjoint (A.erase a0) (B.erase a0) := disjoint_left.mpr fun x h1 h2 => by
      have hxAB : x ∈ A ∩ B := mem_inter.mpr ⟨(mem_erase.mp h1).2, (mem_erase.mp h2).2⟩
      rw [ha0_eq, mem_singleton] at hxAB; exact (mem_erase.mp h1).1 hxAB
    have hCer_un : C.erase k = (C ∩ A.erase a0) ∪ (C ∩ B.erase a0) := by
      ext x; simp only [mem_erase, mem_union, mem_inter]
      constructor
      · rintro ⟨hxk, hxC⟩
        have hx_ne_a0 : x ≠ a0 := fun h => hna0 (h ▸ hxC)
        rcases mem_union.mp (hCer_sub (mem_erase.mpr ⟨hxk, hxC⟩)) with hxA | hxB
        · exact Or.inl ⟨hxC, hx_ne_a0, hxA⟩
        · exact Or.inr ⟨hxC, hx_ne_a0, hxB⟩
      · rintro (⟨hxC, _, hxA⟩ | ⟨hxC, _, hxB⟩)
        · exact ⟨hk_ne_04 x (hT0_sub04 A hA0 hxA), hxC⟩
        · exact ⟨hk_ne_04 x (hT0_sub04 B hB0 hxB), hxC⟩
    have hsum2 : (C ∩ A.erase a0).card + (C ∩ B.erase a0).card = 2 := by
      rw [← card_union_of_disjoint (hdjAB.mono inter_subset_right inter_subset_right), ← hCer_un,
        card_erase_of_mem hkC, hT_c3 C hCT]
    have hleA : (C ∩ A.erase a0).card ≤ 1 := (card_le_card (inter_subset_inter_left (erase_subset _ _))).trans (hT_lin C hCT A hAT hC_neA)
    have hleB : (C ∩ B.erase a0).card ≤ 1 := (card_le_card (inter_subset_inter_left (erase_subset _ _))).trans (hT_lin C hCT B hBT hC_neB)
    exact ⟨hna0, by omega, by omega⟩
  -- Pick unique C5 ∈ T with k1 ∈ C5, and two distinct C6_1, C6_2 ∈ T with k2 ∈ C6_i
  obtain ⟨C5, hC5_eq⟩ := card_eq_one.mp hTk1_1
  have hC5_f : C5 ∈ T.filter fun C => k1 ∈ C := hC5_eq.symm ▸ mem_singleton_self C5
  obtain ⟨hC5_T, hk1_C5⟩ := mem_filter.mp hC5_f
  have hk1_56 : k1 ∈ ({5, 6} : Finset (Fin 7)) := hk_set ▸ mem_insert_self k1 {k2}
  have hk2_56 : k2 ∈ ({5, 6} : Finset (Fin 7)) := hk_set ▸ mem_insert_of_mem (mem_singleton_self k2)
  obtain ⟨_, hC5_A1, hC5_B1⟩ := hC_split k1 hk1_56 C5 hC5_T hk1_C5
  obtain ⟨a1, ha1_eq⟩ := card_eq_one.mp hC5_A1
  obtain ⟨a3, ha3_eq⟩ := card_eq_one.mp hC5_B1
  have ha1_er : a1 ∈ A.erase a0 := (mem_inter.mp (ha1_eq.symm ▸ mem_singleton_self a1)).2
  have ha3_er : a3 ∈ B.erase a0 := (mem_inter.mp (ha3_eq.symm ▸ mem_singleton_self a3)).2
  have ha1_C5 : a1 ∈ C5 := (mem_inter.mp (ha1_eq.symm ▸ mem_singleton_self a1)).1
  have ha3_C5 : a3 ∈ C5 := (mem_inter.mp (ha3_eq.symm ▸ mem_singleton_self a3)).1
  have hA_rem : ((A.erase a0).erase a1).card = 1 := by rw [card_erase_of_mem ha1_er, card_erase_of_mem ha0_A, hA3]
  have hB_rem : ((B.erase a0).erase a3).card = 1 := by rw [card_erase_of_mem ha3_er, card_erase_of_mem ha0_B, hB3]
  obtain ⟨a2, ha2_eq⟩ := card_eq_one.mp hA_rem
  obtain ⟨a4, ha4_eq⟩ := card_eq_one.mp hB_rem
  have ha2_er : a2 ∈ A.erase a0 := (mem_erase.mp (ha2_eq.symm ▸ mem_singleton_self a2)).2
  have ha4_er : a4 ∈ B.erase a0 := (mem_erase.mp (ha4_eq.symm ▸ mem_singleton_self a4)).2
  have h12 : a1 ≠ a2 := (mem_erase.mp (ha2_eq.symm ▸ mem_singleton_self a2)).1.symm
  have h34 : a3 ≠ a4 := (mem_erase.mp (ha4_eq.symm ▸ mem_singleton_self a4)).1.symm
  have hA_eq3 : A = {a0, a1, a2} := by
    rw [← insert_erase ha0_A, ← insert_erase ha1_er, ha2_eq]
  have hB_eq3 : B = {a0, a3, a4} := by
    rw [← insert_erase ha0_B, ← insert_erase ha3_er, ha4_eq]
  have h01 : a0 ≠ a1 := (mem_erase.mp ha1_er).1.symm
  have h02 : a0 ≠ a2 := (mem_erase.mp ha2_er).1.symm
  have h03 : a0 ≠ a3 := (mem_erase.mp ha3_er).1.symm
  have h04 : a0 ≠ a4 := (mem_erase.mp ha4_er).1.symm
  have hAB_dj : ∀ x ∈ A.erase a0, ∀ y ∈ B.erase a0, x ≠ y := fun x hx y hy h => by
    subst h; have hxAB : x ∈ A ∩ B := mem_inter.mpr ⟨(mem_erase.mp hx).2, (mem_erase.mp hy).2⟩
    rw [ha0_eq, mem_singleton] at hxAB; exact (mem_erase.mp hx).1 hxAB
  have h13 : a1 ≠ a3 := hAB_dj a1 ha1_er a3 ha3_er
  have h14 : a1 ≠ a4 := hAB_dj a1 ha1_er a4 ha4_er
  have h23 : a2 ≠ a3 := hAB_dj a2 ha2_er a3 ha3_er
  have h24 : a2 ≠ a4 := hAB_dj a2 ha2_er a4 ha4_er
  have hA_lt5 : ∀ x ∈ A, x.val < 5 := fun x hx => lt5_of_mem_01234 x (hT0_sub04 A hA0 hx)
  have hB_lt5 : ∀ x ∈ B, x.val < 5 := fun x hx => lt5_of_mem_01234 x (hT0_sub04 B hB0 hx)
  have hk_ge5 : ∀ k ∈ ({5, 6} : Finset (Fin 7)), 5 ≤ k.val := fun k hk => by
    rcases mem_insert.mp hk with rfl | hk'; decide; rw [mem_singleton.mp hk']; decide
  have hC5_eq3 : C5 = {a1, a3, k1} := (eq_of_subset_of_card_le (by
    intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl; exact ha1_C5; exact ha3_C5; exact hk1_C5)
    (by
      have h1k : a1 ≠ k1 := fun h => by have := hA_lt5 a1 (mem_erase.mp ha1_er).2; have := hk_ge5 k1 hk1_56; omega
      have h3k : a3 ≠ k1 := fun h => by have := hB_lt5 a3 (mem_erase.mp ha3_er).2; have := hk_ge5 k1 hk1_56; omega
      rw [card_insert_of_notMem (by simp [h13, h1k]), card_pair h3k, hT_c3 C5 hC5_T])).symm
  -- Now characterize the two triangles D1, D2 in T containing k2!
  obtain ⟨D1, D2, hD12, hTk2_eq⟩ := card_eq_two.mp hTk2_2
  have hD1_f : D1 ∈ T.filter fun C => k2 ∈ C := hTk2_eq.symm ▸ mem_insert_self D1 {D2}
  have hD2_f : D2 ∈ T.filter fun C => k2 ∈ C := hTk2_eq.symm ▸ mem_insert_of_mem (mem_singleton_self D2)
  obtain ⟨hD1_T, hk2_D1⟩ := mem_filter.mp hD1_f
  obtain ⟨hD2_T, hk2_D2⟩ := mem_filter.mp hD2_f
  -- Every D ∈ {D1, D2} is {x, y, k2} with x ∈ {a1, a2}, y ∈ {a3, a4}, and (x, y) ≠ (a1, a3)
  have hD_form : ∀ D ∈ T, k2 ∈ D → D = {a1, a4, k2} ∨ D = {a2, a3, k2} ∨ D = {a2, a4, k2} := by
    intro D hDT hk2D
    obtain ⟨_, hDA1, hDB1⟩ := hC_split k2 hk2_56 D hDT hk2D
    obtain ⟨x, hx_eq⟩ := card_eq_one.mp hDA1
    obtain ⟨y, hy_eq⟩ := card_eq_one.mp hDB1
    have hxD : x ∈ D := (mem_inter.mp (hx_eq.symm ▸ mem_singleton_self x)).1
    have hyD : y ∈ D := (mem_inter.mp (hy_eq.symm ▸ mem_singleton_self y)).1
    have hxA : x ∈ A.erase a0 := (mem_inter.mp (hx_eq.symm ▸ mem_singleton_self x)).2
    have hyB : y ∈ B.erase a0 := (mem_inter.mp (hy_eq.symm ▸ mem_singleton_self y)).2
    have hxy : x ≠ y := hAB_dj x hxA y hyB
    have hxk : x ≠ k2 := fun h => by have := hA_lt5 x (mem_erase.mp hxA).2; have := hk_ge5 k2 hk2_56; omega
    have hyk : y ≠ k2 := fun h => by have := hB_lt5 y (mem_erase.mp hyB).2; have := hk_ge5 k2 hk2_56; omega
    have hD_eq : D = {x, y, k2} := (eq_of_subset_of_card_le (by
      intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption)
      (by rw [card_insert_of_notMem (by simp [hxy, hxk]), card_pair hyk, hT_c3 D hDT])).symm
    have hx12 : x = a1 ∨ x = a2 := by
      rw [← insert_erase ha1_er, ha2_eq] at hxA; simpa using hxA
    have hy34 : y = a3 ∨ y = a4 := by
      rw [← insert_erase ha3_er, ha4_eq] at hyB; simpa using hyB
    rcases hx12 with hx1 | hx2 <;> rcases hy34 with hy3 | hy4
    · exfalso
      have hne5 : D ≠ C5 := fun h => by
        have h56 : (5 : Fin 7) ∈ D ∧ (6 : Fin 7) ∈ D := by
          have hk1D : k1 ∈ D := h ▸ hk1_C5
          rcases mem_insert.mp hk1_56 with h5 | h6
          · rcases mem_insert.mp hk2_56 with h5' | h6'
            · exact absurd (h5.trans h5'.symm) hk12
            · exact ⟨h5 ▸ hk1D, (mem_singleton.mp h6') ▸ hk2D⟩
          · rw [mem_singleton.mp h6] at hk1D hk12
            rcases mem_insert.mp hk2_56 with h5' | h6'
            · exact ⟨h5' ▸ hk2D, hk1D⟩
            · exact absurd (mem_singleton.mp h6').symm hk12
        exact hT_no56 D hDT h56
      have := (card_pair h13).symm.trans_le (card_le_card (show ({a1, a3} : Finset (Fin 7)) ⊆ D ∩ C5 from by
        intro z hz; rcases mem_insert.mp hz with h | hz
        · rw [h]; exact mem_inter.mpr ⟨hx1 ▸ hxD, ha1_C5⟩
        · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨hy3 ▸ hyD, ha3_C5⟩))
      have := hT_lin D hDT C5 hC5_T hne5; omega
    · exact Or.inl (by rw [hx1, hy4] at hD_eq; exact hD_eq)
    · exact Or.inr (Or.inl (by rw [hx2, hy3] at hD_eq; exact hD_eq))
    · exact Or.inr (Or.inr (by rw [hx2, hy4] at hD_eq; exact hD_eq))
  -- Since D1, D2 both contain k2 and |D1 ∩ D2| ≤ 1, D1 and D2 cannot share a1, a2, a3, or a4!
  -- Therefore {D1, D2} CANNOT contain {a2, a4, k2}, so BOTH {a1, a4, k2} and {a2, a3, k2} are in T!
  have hno_share : ∀ z : Fin 7, z ≠ k2 → z ∈ D1 → z ∈ D2 → False := fun z hzk h1 h2 => by
    have := (card_pair hzk).symm.trans_le (card_le_card (show ({z, k2} : Finset (Fin 7)) ⊆ D1 ∩ D2 from by
      intro u hu; rcases mem_insert.mp hu with rfl | hu
      · exact mem_inter.mpr ⟨h1, h2⟩
      · rw [mem_singleton.mp hu]; exact mem_inter.mpr ⟨hk2_D1, hk2_D2⟩))
    have := hT_lin D1 hD1_T D2 hD2_T hD12; omega
  have h14_mem : ({a1, a4, k2} : Finset (Fin 7)) ∈ T ∧ ({a2, a3, k2} : Finset (Fin 7)) ∈ T := by
    have ha2k : a2 ≠ k2 := fun h => by have := hA_lt5 a2 (mem_erase.mp ha2_er).2; have := hk_ge5 k2 hk2_56; omega
    have ha4k : a4 ≠ k2 := fun h => by have := hB_lt5 a4 (mem_erase.mp ha4_er).2; have := hk_ge5 k2 hk2_56; omega
    rcases hD_form D1 hD1_T hk2_D1 with h1 | h1 | h1 <;> rcases hD_form D2 hD2_T hk2_D2 with h2 | h2 | h2
    · exact absurd (h1.trans h2.symm) hD12
    · exact ⟨h1 ▸ hD1_T, h2 ▸ hD2_T⟩
    · exact absurd (hno_share a4 ha4k (by rw [h1]; simp) (by rw [h2]; simp)) False.elim
    · exact ⟨h2 ▸ hD2_T, h1 ▸ hD1_T⟩
    · exact absurd (h1.trans h2.symm) hD12
    · exact absurd (hno_share a2 ha2k (by rw [h1]; simp) (by rw [h2]; simp)) False.elim
    · exact absurd (hno_share a4 ha4k (by rw [h1]; simp) (by rw [h2]; simp)) False.elim
    · exact absurd (hno_share a2 ha2k (by rw [h1]; simp) (by rw [h2]; simp)) False.elim
    · exact absurd (h1.trans h2.symm) hD12
  -- Build σ2 mapping (0,1,2,3,4,5,6) ↦ (a0, a1, a2, a3, a4, k1, k2)
  have hlt_ne_k : ∀ x k : Fin 7, x.val < 5 → k ∈ ({5, 6} : Finset (Fin 7)) → x ≠ k := fun x k hx hk h => by
    have := hk_ge5 k hk; rw [h] at hx; omega
  let l2 : List (Fin 7) := [a0, a1, a2, a3, a4, k1, k2]
  have hl2_nd : l2.Nodup := by
    simp only [l2, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨h01, h02, h03, h04, hlt_ne_k a0 k1 (hA_lt5 a0 ha0_A) hk1_56, hlt_ne_k a0 k2 (hA_lt5 a0 ha0_A) hk2_56⟩,
      ⟨h12, h13, h14, hlt_ne_k a1 k1 (hA_lt5 a1 (mem_erase.mp ha1_er).2) hk1_56, hlt_ne_k a1 k2 (hA_lt5 a1 (mem_erase.mp ha1_er).2) hk2_56⟩,
      ⟨h23, h24, hlt_ne_k a2 k1 (hA_lt5 a2 (mem_erase.mp ha2_er).2) hk1_56, hlt_ne_k a2 k2 (hA_lt5 a2 (mem_erase.mp ha2_er).2) hk2_56⟩,
      ⟨h34, hlt_ne_k a3 k1 (hB_lt5 a3 (mem_erase.mp ha3_er).2) hk1_56, hlt_ne_k a3 k2 (hB_lt5 a3 (mem_erase.mp ha3_er).2) hk2_56⟩,
      ⟨hlt_ne_k a4 k1 (hB_lt5 a4 (mem_erase.mp ha4_er).2) hk1_56, hlt_ne_k a4 k2 (hB_lt5 a4 (mem_erase.mp ha4_er).2) hk2_56⟩,
      hk12⟩
  let g2 : Fin 7 → Fin 7 := fun i => l2.get ⟨i.val, by simp [l2]⟩
  have hg2_inj : Function.Injective g2 := perm7_inj_list l2 rfl hl2_nd
  let σ2 : Fin 7 ≃ Fin 7 := Equiv.ofBijective g2 (Finite.injective_iff_bijective.mp hg2_inj)
  refine ⟨σ2, by simpa [σ2, g2, l2] using hk_set, fun w hw => ?_⟩
  fin_cases w
  · change ({0, 1, 2} : Finset (Fin 7)).image g2 ∈ T
    have : ({0, 1, 2} : Finset (Fin 7)).image g2 = A := by rw [hA_eq3]; ext z; simp [g2, l2]
    rwa [this]
  · change ({0, 3, 4} : Finset (Fin 7)).image g2 ∈ T
    have : ({0, 3, 4} : Finset (Fin 7)).image g2 = B := by rw [hB_eq3]; ext z; simp [g2, l2]
    rwa [this]
  · change ({1, 3, 5} : Finset (Fin 7)).image g2 ∈ T
    have : ({1, 3, 5} : Finset (Fin 7)).image g2 = C5 := by rw [hC5_eq3]; ext z; simp [g2, l2]
    rwa [this]
  · change ({1, 4, 6} : Finset (Fin 7)).image g2 ∈ T
    have : ({1, 4, 6} : Finset (Fin 7)).image g2 = {a1, a4, k2} := by ext z; simp [g2, l2]
    rw [this]; exact h14_mem.1
  · change ({2, 3, 6} : Finset (Fin 7)).image g2 ∈ T
    have : ({2, 3, 6} : Finset (Fin 7)).image g2 = {a2, a3, k2} := by ext z; simp [g2, l2]
    rw [this]; exact h14_mem.2
  all_goals (exfalso; exact absurd hw (by decide))


lemma classify_case_C (L4 : Finset Block13) (b0 : Fin 7 → Block13)
    (hb0_inj : Function.Injective b0) (hb0_img : univ.image b0 = L4)
    (hb4 : ∀ i, (b0 i).card = 4)
    (hlin : ∀ i j, i ≠ j → (b0 i ∩ b0 j).card ≤ 1)
    (hc2_40 : (L4.offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card = 40)
    (hno0 : ∀ v : Fin 13, 1 ≤ (mask b0 v).card)
    (hk3_5 : (univ.filter fun v : Fin 13 => (mask b0 v).card = 3).card = 5)
    (hd_le3 : ∀ v : Fin 13, (mask b0 v).card ≤ 3)
    (hno2P : ∀ i : Fin 7, (b0 i ∩ univ.filter fun v : Fin 13 => (mask b0 v).card = 1).card ≤ 1) :
    (∃ e : Fin 13 ≃ Fin 13, L4 = univ.image fun i => (target_C0 i).image e) ∨
    (∃ e : Fin 13 ≃ Fin 13, L4 = univ.image fun i => (target_C1 i).image e) := by
  classical
  -- Step 1: find the unique unordered disjoint pair {j5, j6}
  have hdisj_card : (L4.offDiag.filter fun p => ¬ (p.1 ∩ p.2).Nonempty).card = 2 := by
    have hsp := card_filter_add_card_filter_not (s := L4.offDiag) (p := fun p : Block13 × Block13 => (p.1 ∩ p.2).Nonempty)
    have hL4c : L4.card = 7 := by rw [← hb0_img, card_image_of_injective _ hb0_inj, card_univ, Fintype.card_fin]
    rw [offDiag_card, hL4c, hc2_40] at hsp; omega
  obtain ⟨⟨B5, B6⟩, hB56_mem⟩ := card_pos.mp (by omega : 0 < (L4.offDiag.filter fun p => ¬ (p.1 ∩ p.2).Nonempty).card)
  obtain ⟨hB56_off, hB56_dj⟩ := mem_filter.mp hB56_mem
  obtain ⟨hB5L, hB6L, hB56_ne⟩ := mem_offDiag.mp hB56_off
  obtain ⟨j5, _, rfl⟩ := mem_image.mp (hb0_img.symm ▸ hB5L)
  obtain ⟨j6, _, rfl⟩ := mem_image.mp (hb0_img.symm ▸ hB6L)
  have hj56 : j5 ≠ j6 := fun h => hB56_ne (congrArg b0 h)
  -- Reindex so b1 5 = b0 j5 and b1 6 = b0 j6!
  obtain ⟨σ1', hσ1'⟩ := extend_perm7 (by omega : 2 ≤ 7) (fun k : Fin 2 => if k = 0 then j5 else j6) (by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [hj56.symm])
  -- Shift 0,1 to 5,6 via swap permutation
  let rot : Fin 7 ≃ Fin 7 :=
    Equiv.ofBijective (fun i : Fin 7 => match i with | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 5 | 4 => 6 | 5 => 0 | 6 => 1)
      (Finite.injective_iff_bijective.mp (by decide))
  let σ1 : Fin 7 ≃ Fin 7 := rot.trans σ1'
  let b1 : Fin 7 → Block13 := b0 ∘ σ1
  have hb1_5 : b1 5 = b0 j5 := by change b0 (σ1' (rot 5)) = b0 j5; have := hσ1' 0; simpa [rot] using congrArg b0 this
  have hb1_6 : b1 6 = b0 j6 := by change b0 (σ1' (rot 6)) = b0 j6; have := hσ1' 1; simpa [rot] using congrArg b0 this
  have hb1_inj : Function.Injective b1 := hb0_inj.comp σ1.injective
  have hb1_card : ∀ i, (b1 i).card = 4 := fun i => hb4 (σ1 i)
  have hb1_lin : ∀ i j, i ≠ j → (b1 i ∩ b1 j).card ≤ 1 := fun i j h => hlin _ _ (fun heq => h (σ1.injective heq))
  have hmask1 : ∀ v, (mask b1 v).card = (mask b0 v).card := fun v => mask_comp_card b0 σ1 v
  have h56_dj : ¬ (b1 5 ∩ b1 6).Nonempty := by rw [hb1_5, hb1_6]; exact hB56_dj
  have hall_other : ∀ i j : Fin 7, i ≠ j → ¬((i = 5 ∧ j = 6) ∨ (i = 6 ∧ j = 5)) → (b1 i ∩ b1 j).Nonempty := by
    intro i j hij hnot56
    by_contra hno
    have hmem : (b1 i, b1 j) ∈ L4.offDiag.filter fun p => ¬ (p.1 ∩ p.2).Nonempty :=
      mem_filter.mpr ⟨mem_offDiag.mpr ⟨hb0_img ▸ mem_image_of_mem b0 (mem_univ _),
        hb0_img ▸ mem_image_of_mem b0 (mem_univ _), fun h => hij (hb1_inj h)⟩, hno⟩
    have h2mem : ({(b1 5, b1 6), (b1 6, b1 5)} : Finset (Block13 × Block13)) ⊆
        L4.offDiag.filter fun p => ¬ (p.1 ∩ p.2).Nonempty := by
      intro p hp; rcases mem_insert.mp hp with rfl | hp
      · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hb0_img ▸ mem_image_of_mem b0 (mem_univ _),
          hb0_img ▸ mem_image_of_mem b0 (mem_univ _), fun h => absurd (hb1_inj h) (by decide)⟩, h56_dj⟩
      · rw [mem_singleton.mp hp]
        exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hb0_img ▸ mem_image_of_mem b0 (mem_univ _),
          hb0_img ▸ mem_image_of_mem b0 (mem_univ _), fun h => absurd (hb1_inj h) (by decide)⟩,
          fun h => h56_dj (by rwa [Finset.inter_comm])⟩
    have heq2 : (L4.offDiag.filter fun p => ¬ (p.1 ∩ p.2).Nonempty) = {(b1 5, b1 6), (b1 6, b1 5)} :=
      (eq_of_subset_of_card_le h2mem (by
        have hne : (b1 5, b1 6) ≠ (b1 6, b1 5) := fun h => absurd (hb1_inj (congrArg Prod.fst h)) (by decide)
        rw [card_pair hne]; omega)).symm
    rw [heq2] at hmem
    rcases mem_insert.mp hmem with h1 | h2
    · exact hnot56 (Or.inl ⟨hb1_inj (congrArg Prod.fst h1), hb1_inj (congrArg Prod.snd h1)⟩)
    · have h2' := mem_singleton.mp h2
      exact hnot56 (Or.inr ⟨hb1_inj (congrArg Prod.fst h2'), hb1_inj (congrArg Prod.snd h2')⟩)
  -- Step 2: study the 5 triangles T = {mask b1 v | |mask b1 v| = 3}
  let V3 := univ.filter fun v : Fin 13 => (mask b1 v).card = 3
  have hV3_card : V3.card = 5 := by
    have : V3 = univ.filter fun v : Fin 13 => (mask b0 v).card = 3 := by ext v; simp [V3, hmask1]
    rw [this]; exact hk3_5
  let T : Finset (Finset (Fin 7)) := V3.image (mask b1)
  have hmask1_inj3 : Set.InjOn (mask b1) (V3 : Set (Fin 13)) := fun v1 hv1 v2 hv2 heq => by
    have h2 : 2 ≤ (mask b1 v1).card := by have := (mem_filter.mp hv1).2; omega
    obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq h2
    obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp hScard
    have hi1 := mem_mask.mp (hSsub (mem_insert_self i {j}))
    have hj1 := mem_mask.mp (hSsub (mem_insert_of_mem (mem_singleton_self j)))
    have hi2 := mem_mask.mp (heq ▸ hSsub (mem_insert_self i {j}))
    have hj2 := mem_mask.mp (heq ▸ hSsub (mem_insert_of_mem (mem_singleton_self j)))
    by_contra hne
    have := (card_pair hne).symm.trans_le (card_le_card (show ({v1, v2} : Block13) ⊆ b1 i ∩ b1 j from by
      intro x hx; rcases mem_insert.mp hx with rfl | hx
      · exact mem_inter.mpr ⟨hi1, hj1⟩
      · rw [mem_singleton.mp hx]; exact mem_inter.mpr ⟨hi2, hj2⟩))
    have := hb1_lin i j hij; omega
  have hT_card : T.card = 5 := by rw [card_image_of_injOn hmask1_inj3, hV3_card]
  have hT_c3 : ∀ A ∈ T, A.card = 3 := fun A hA => by
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hA; exact (mem_filter.mp hv).2
  have hT_lin : ∀ A ∈ T, ∀ B ∈ T, A ≠ B → (A ∩ B).card ≤ 1 := fun A hA B hB hne => by
    obtain ⟨v1, hv1, rfl⟩ := mem_image.mp hA
    obtain ⟨v2, hv2, rfl⟩ := mem_image.mp hB
    have hv12 : v1 ≠ v2 := fun h => hne (congrArg (mask b1) h)
    by_contra hgt
    obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq (by omega : 2 ≤ (mask b1 v1 ∩ mask b1 v2).card)
    obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp hScard
    have hi := mem_inter.mp (hSsub (mem_insert_self i {j}))
    have hj := mem_inter.mp (hSsub (mem_insert_of_mem (mem_singleton_self j)))
    have := (card_pair hv12).symm.trans_le (card_le_card (show ({v1, v2} : Block13) ⊆ b1 i ∩ b1 j from by
      intro x hx; rcases mem_insert.mp hx with rfl | hx
      · exact mem_inter.mpr ⟨(mem_filter.mp hi.1).2, (mem_filter.mp hj.1).2⟩
      · rw [mem_singleton.mp hx]; exact mem_inter.mpr ⟨(mem_filter.mp hi.2).2, (mem_filter.mp hj.2).2⟩))
    have := hb1_lin i j hij; omega
  have hT_no56 : ∀ A ∈ T, ¬ ((5 : Fin 7) ∈ A ∧ (6 : Fin 7) ∈ A) := fun A hA ⟨h5, h6⟩ => by
    obtain ⟨v, _, rfl⟩ := mem_image.mp hA
    exact h56_dj ⟨v, mem_inter.mpr ⟨(mem_filter.mp h5).2, (mem_filter.mp h6).2⟩⟩
  -- Degree of each i in T: t_i = (T.filter fun A => i ∈ A).card
  have hdegT : ∀ i : Fin 7,
      let t := (T.filter fun A => i ∈ A).card
      if i.val < 5 then t = 2 ∨ t = 3 else t = 1 ∨ t = 2 := by
    intro i
    let V3i := (b1 i).filter fun v => (mask b1 v).card = 3
    let V2i := (b1 i).filter fun v => (mask b1 v).card = 2
    let V1i := (b1 i).filter fun v => (mask b1 v).card = 1
    have hti_eq : (T.filter fun A => i ∈ A).card = V3i.card := by
      refine (card_bij (fun v _ => mask b1 v) ?_ (fun v1 hv1 v2 hv2 h => hmask1_inj3
        (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv1).2⟩) (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv2).2⟩) h) ?_).symm
      · intro v hv; exact mem_filter.mpr ⟨mem_image_of_mem (mask b1) (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩),
          mem_filter.mpr ⟨mem_univ i, (mem_filter.mp hv).1⟩⟩
      · intro A hA; obtain ⟨hAT, hiA⟩ := mem_filter.mp hA
        obtain ⟨v, hvV3, rfl⟩ := mem_image.mp hAT
        exact ⟨v, mem_filter.mpr ⟨(mem_filter.mp hiA).2, (mem_filter.mp hvV3).2⟩, rfl⟩
    have hV1i_le : V1i.card ≤ 1 := by
      have : V1i = b0 (σ1 i) ∩ univ.filter fun v : Fin 13 => (mask b0 v).card = 1 := by
        ext v; simp [V1i, b1, hmask1]
      rw [this]; exact hno2P (σ1 i)
    have hsum_deg : ∑ v ∈ b1 i, ((mask b1 v).card - 1) = if i.val < 5 then 6 else 5 := by
      have hbij : ∀ v ∈ b1 i, (mask b1 v).card - 1 = ((univ.erase i).filter fun j => v ∈ b1 j).card := fun v hv => by
        have heq : mask b1 v = insert i ((univ.erase i).filter fun j => v ∈ b1 j) := by
          ext j; simp only [mask, mem_filter, mem_insert, mem_erase, mem_univ, true_and]
          by_cases hji : j = i; subst hji; simp [hv]; simp [hji]
        rw [heq, card_insert_of_notMem (fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl)]; omega
      rw [sum_congr rfl hbij]
      have hdj : ((b1 i : Block13) : Set (Fin 13)).PairwiseDisjoint (fun v => (univ.erase i).filter fun j => v ∈ b1 j) := by
        intro v1 hv1 v2 hv2 hne; rw [Function.onFun, disjoint_left]; intro j h1 h2
        have := (card_pair hne).symm.trans_le (card_le_card (show ({v1, v2} : Block13) ⊆ b1 j ∩ b1 i from by
          intro x hx; rcases mem_insert.mp hx with rfl | hx
          · exact mem_inter.mpr ⟨(mem_filter.mp h1).2, hv1⟩
          · rw [mem_singleton.mp hx]; exact mem_inter.mpr ⟨(mem_filter.mp h2).2, hv2⟩))
        have := hb1_lin j i (mem_erase.mp (mem_filter.mp h1).1).1; omega
      rw [← card_biUnion hdj]
      have hun : (b1 i).biUnion (fun v => (univ.erase i).filter fun j => v ∈ b1 j) =
          (univ.erase i).filter fun j => (b1 i ∩ b1 j).Nonempty := by
        ext j; simp only [mem_biUnion, mem_filter, mem_erase, mem_univ, and_true]
        constructor
        · rintro ⟨v, hvi, hji, hvj⟩; exact ⟨hji, ⟨v, mem_inter.mpr ⟨hvi, hvj⟩⟩⟩
        · rintro ⟨hji, ⟨v, hv⟩⟩; obtain ⟨hvi, hvj⟩ := mem_inter.mp hv; exact ⟨v, hvi, hji, hvj⟩
      rw [hun]
      by_cases hi5 : i.val < 5
      · rw [if_pos hi5]
        have heq : (univ.erase i).filter (fun j => (b1 i ∩ b1 j).Nonempty) = univ.erase i := by
          ext j; simp only [mem_filter, mem_erase, mem_univ, and_true, and_iff_left_iff_imp]
          intro hji; exact hall_other i j (Ne.symm hji) (by rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> simp at hi5)
        rw [heq, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
      · rw [if_neg hi5]
        have hi56 : i = 5 ∨ i = 6 := eq_5_or_6_of_not_lt5 i hi5
        rcases hi56 with rfl | rfl
        · have heq : (univ.erase (5 : Fin 7)).filter (fun j => (b1 5 ∩ b1 j).Nonempty) = (univ.erase 5).erase 6 := by
            ext j; simp only [mem_filter, mem_erase, mem_univ, and_true]
            constructor
            · rintro ⟨hj5, hne⟩; refine ⟨fun h => h56_dj (h ▸ hne), hj5⟩
            · rintro ⟨hj6, hj5⟩; exact ⟨hj5, hall_other 5 j (Ne.symm hj5) (by rintro (⟨_, h⟩ | ⟨h, _⟩); exact hj6 h; exact absurd h (by decide))⟩
          rw [heq]; decide
        · have heq : (univ.erase (6 : Fin 7)).filter (fun j => (b1 6 ∩ b1 j).Nonempty) = (univ.erase 6).erase 5 := by
            ext j; simp only [mem_filter, mem_erase, mem_univ, and_true]
            constructor
            · rintro ⟨hj6, hne⟩; refine ⟨fun h => h56_dj (by rw [Finset.inter_comm]; exact h ▸ hne), hj6⟩
            · rintro ⟨hj5, hj6⟩; exact ⟨hj6, hall_other 6 j (Ne.symm hj6) (by rintro (⟨h, _⟩ | ⟨_, h⟩); exact absurd h (by decide); exact hj5 h)⟩
          rw [heq]; decide
    have hsplit : ∑ v ∈ b1 i, ((mask b1 v).card - 1) = V2i.card + 2 * V3i.card := by
      have h1 : ∀ v ∈ b1 i, (mask b1 v).card - 1 =
          (if (mask b1 v).card = 2 then 1 else 0) + (if (mask b1 v).card = 3 then 2 else 0) := fun v _ => by
        have h0 := hno0 v; rw [← hmask1] at h0; have h3 := hd_le3 v; rw [← hmask1] at h3
        by_cases h2 : (mask b1 v).card = 2; simp [h2]
        by_cases h3' : (mask b1 v).card = 3; simp [h3']
        have h1' : (mask b1 v).card = 1 := by omega
        simp [h1']
      rw [sum_congr rfl h1, sum_add_distrib]
      simp only [sum_ite, sum_const, smul_eq_mul, mul_zero, add_zero, mul_one, mul_comm _ 2]
      rfl
    have htot4 : V1i.card + V2i.card + V3i.card = 4 := by
      have h1 : ∀ v ∈ b1 i, (1 : ℕ) = (if (mask b1 v).card = 1 then 1 else 0) +
          (if (mask b1 v).card = 2 then 1 else 0) + (if (mask b1 v).card = 3 then 1 else 0) := fun v _ => by
        have h0 := hno0 v; rw [← hmask1] at h0; have h3 := hd_le3 v; rw [← hmask1] at h3
        by_cases h1' : (mask b1 v).card = 1; simp [h1']
        by_cases h2' : (mask b1 v).card = 2; simp [h2']
        have h3' : (mask b1 v).card = 3 := by omega
        simp [h3']
      have hc : ∑ _v ∈ b1 i, (1 : ℕ) = 4 := by simp [hb1_card i]
      rw [sum_congr rfl h1, sum_add_distrib, sum_add_distrib] at hc
      simp only [sum_ite, sum_const, smul_eq_mul, mul_zero, add_zero, mul_one] at hc
      exact hc
    dsimp only; rw [hti_eq]
    by_cases hi5 : i.val < 5
    · rw [if_pos hi5] at hsum_deg ⊢; omega
    · rw [if_neg hi5] at hsum_deg ⊢; omega
  -- Partition T into T5, T6, T0
  let T5 := T.filter fun A => (5 : Fin 7) ∈ A
  let T6 := T.filter fun A => (6 : Fin 7) ∈ A
  let T0 := T.filter fun A => (5 : Fin 7) ∉ A ∧ (6 : Fin 7) ∉ A
  have hT_part : T5.card + T6.card + T0.card = 5 := by
    have hdj56 : Disjoint T5 T6 := disjoint_left.mpr fun A h5 h6 => hT_no56 A (mem_filter.mp h5).1 ⟨(mem_filter.mp h5).2, (mem_filter.mp h6).2⟩
    have hdj56_0 : Disjoint (T5 ∪ T6) T0 := disjoint_left.mpr fun A h1 h0 => by
      have := (mem_filter.mp h0).2
      rcases mem_union.mp h1 with h5 | h6
      · exact this.1 (mem_filter.mp h5).2
      · exact this.2 (mem_filter.mp h6).2
    have hun : (T5 ∪ T6) ∪ T0 = T := by
      ext A; simp only [T5, T6, T0, mem_union, mem_filter]
      by_cases h5 : (5 : Fin 7) ∈ A <;> by_cases h6 : (6 : Fin 7) ∈ A <;> tauto
    have := card_union_of_disjoint hdj56_0
    rw [hun, card_union_of_disjoint hdj56, hT_card] at this; omega
  have hT0_sub04 : ∀ A ∈ T0, A ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 7)) := fun A hA i hi => by
    obtain ⟨_, h5, h6⟩ := mem_filter.mp hA
    exact mem_01234_of_ne56 i (fun h => h5 (h ▸ hi)) (fun h => h6 (h ▸ hi))
  -- T0.card ≤ 2 (the 3-line proof!)
  have hT0_le2 : T0.card ≤ 2 := by
    by_contra hgt
    obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq (by omega : 3 ≤ T0.card)
    obtain ⟨A, B, C, hAB, hAC, hBC, rfl⟩ := card_eq_three.mp hScard
    have hA0 : A ∈ T0 := hSsub (mem_insert_self A _)
    have hB0 : B ∈ T0 := hSsub (mem_insert_of_mem (mem_insert_self B _))
    have hC0 : C ∈ T0 := hSsub (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self C)))
    have hA3 : A.card = 3 := hT_c3 A (mem_filter.mp hA0).1
    have hB3 : B.card = 3 := hT_c3 B (mem_filter.mp hB0).1
    have hC3 : C.card = 3 := hT_c3 C (mem_filter.mp hC0).1
    have hAB_le : (A ∩ B).card ≤ 1 := hT_lin A (mem_filter.mp hA0).1 B (mem_filter.mp hB0).1 hAB
    have hAC_le : (A ∩ C).card ≤ 1 := hT_lin A (mem_filter.mp hA0).1 C (mem_filter.mp hC0).1 hAC
    have hBC_le : (B ∩ C).card ≤ 1 := hT_lin B (mem_filter.mp hB0).1 C (mem_filter.mp hC0).1 hBC
    have hAB_un_sub : A ∪ B ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 7)) := union_subset (hT0_sub04 A hA0) (hT0_sub04 B hB0)
    have hAB_un_card : (A ∪ B).card = 5 := by
      have h1 := card_union_add_card_inter A B
      have h2 := card_le_card hAB_un_sub
      have h5 : ({0, 1, 2, 3, 4} : Finset (Fin 7)).card = 5 := by decide
      omega
    have hAB_eq : A ∪ B = ({0, 1, 2, 3, 4} : Finset (Fin 7)) := by
      have h5 : ({0, 1, 2, 3, 4} : Finset (Fin 7)).card = 5 := by decide
      exact eq_of_subset_of_card_le hAB_un_sub (by omega)
    have hC_sub : C ⊆ (A ∩ C) ∪ (B ∩ C) := fun x hx => by
      have hxAB : x ∈ A ∪ B := hAB_eq.symm ▸ hT0_sub04 C hC0 hx
      rcases mem_union.mp hxAB with hA | hB
      · exact mem_union_left _ (mem_inter.mpr ⟨hA, hx⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hB, hx⟩)
    have := (card_le_card hC_sub).trans (card_union_le _ _); omega
  have ht5_bd : T5.card = 1 ∨ T5.card = 2 := by simpa [T5] using hdegT 5
  have ht6_bd : T6.card = 1 ∨ T6.card = 2 := by simpa [T6] using hdegT 6
  -- Helper: finish from a permutation `σ2 : Fin 7 ≃ Fin 7` mapping {5,6}->{5,6} (either id or swap 5 6) and matching 5 triangles!
  have finish_C : ∀ (t : Fin 7 → Block13)
      (ht4 : ∀ i, (t i).card = 4) (hlin_t : ∀ i j, i ≠ j → (t i ∩ t j).card ≤ 1)
      (hmask_t_inj : Function.Injective (mask t))
      (hinter_t : ∀ i j : Fin 7, i ≠ j → ((t i ∩ t j).Nonempty ↔ ¬((i = 5 ∧ j = 6) ∨ (i = 6 ∧ j = 5))))
      (hge3_t : (univ.filter fun w : Fin 13 => 3 ≤ (mask t w).card).card = 5)
      (hno0_t : ∀ w : Fin 13, 1 ≤ (mask t w).card)
      (σ2 : Fin 7 ≃ Fin 7),
      ({σ2 5, σ2 6} : Finset (Fin 7)) = {5, 6} →
      (∀ w : Fin 13, 3 ≤ (mask t w).card → (mask t w).image σ2 ∈ T) →
      ∃ e : Fin 13 ≃ Fin 13, L4 = univ.image fun i => (t i).image e := by
    intro t ht4 hlin_t hmask_t_inj hinter_t hge3_t hno0_t σ2 hσ56 htri
    let b : Fin 7 → Block13 := b1 ∘ σ2
    have hb_img : univ.image b = L4 := by
      rw [← hb0_img]; ext x; simp only [b, b1, Function.comp_apply, mem_image, mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ => ⟨σ1 (σ2 i), hi⟩, fun ⟨j, hj⟩ => ⟨σ2.symm (σ1.symm j), by simpa using hj⟩⟩
    have hmask_deg : ∀ v : Fin 13, (mask b v).card = (mask b0 v).card := fun v => by
      change (mask (b1 ∘ σ2) v).card = (mask b0 v).card; rw [mask_comp_card, mask_comp_card]
    have hpair_eq : ∀ i j : Fin 7, i ≠ j → ((b i ∩ b j).Nonempty ↔ (t i ∩ t j).Nonempty) := by
      intro i j hij
      rw [hinter_t i j hij]
      have h56_iff : ((σ2 i = 5 ∧ σ2 j = 6) ∨ (σ2 i = 6 ∧ σ2 j = 5)) ↔ ((i = 5 ∧ j = 6) ∨ (i = 6 ∧ j = 5)) := by
        have hmem5 : σ2 5 = 5 ∨ σ2 5 = 6 := by
          have : σ2 5 ∈ ({5, 6} : Finset (Fin 7)) := hσ56 ▸ mem_insert_self _ _; simpa using this
        have hmem6 : σ2 6 = 5 ∨ σ2 6 = 6 := by
          have : σ2 6 ∈ ({5, 6} : Finset (Fin 7)) := hσ56 ▸ mem_insert_of_mem (mem_singleton_self _); simpa using this
        have hne56 : σ2 5 ≠ σ2 6 := fun h => absurd (σ2.injective h) (by decide)
        rcases hmem5 with h5 | h5 <;> rcases hmem6 with h6 | h6
        · exact absurd (h5.trans h6.symm) hne56
        · constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact Or.inl ⟨σ2.injective (h1.trans h5.symm), σ2.injective (h2.trans h6.symm)⟩
            · exact Or.inr ⟨σ2.injective (h1.trans h6.symm), σ2.injective (h2.trans h5.symm)⟩
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exact Or.inl ⟨h5, h6⟩; exact Or.inr ⟨h6, h5⟩
        · constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact Or.inr ⟨σ2.injective (h1.trans h6.symm), σ2.injective (h2.trans h5.symm)⟩
            · exact Or.inl ⟨σ2.injective (h1.trans h5.symm), σ2.injective (h2.trans h6.symm)⟩
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exact Or.inr ⟨h5, h6⟩; exact Or.inl ⟨h6, h5⟩
        · exact absurd (h5.trans h6.symm) hne56
      constructor
      · intro hne h56; rw [← h56_iff] at h56
        rcases h56 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h56_dj (by simpa [b, h1, h2] using hne)
        · exact h56_dj (by rw [Finset.inter_comm]; simpa [b, h1, h2] using hne)
      · intro hnot; exact hall_other (σ2 i) (σ2 j) (fun h => hij (σ2.injective h)) (fun h => hnot (h56_iff.mp h))
    have hge3_sub : ∀ w : Fin 13, 3 ≤ (mask t w).card → ∃ v : Fin 13, mask b v = mask t w := by
      intro w hw
      obtain ⟨v, _, hv⟩ := mem_image.mp (htri w hw)
      refine ⟨v, ?_⟩
      ext i; simp only [mask, b, Function.comp_apply, mem_filter, mem_univ, true_and]
      have : σ2 i ∈ mask b1 v ↔ i ∈ mask t w := by
        rw [hv, mem_image]; exact ⟨fun ⟨j, hj, h⟩ => σ2.injective h ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
      simpa [mask] using this
    have hge3_cnt : (univ.filter fun v : Fin 13 => 3 ≤ (mask b v).card).card =
                    (univ.filter fun w : Fin 13 => 3 ≤ (mask t w).card).card := by
      rw [hge3_t]
      have : (univ.filter fun v : Fin 13 => 3 ≤ (mask b v).card) =
          univ.filter fun v : Fin 13 => (mask b0 v).card = 3 := by
        ext v; simp only [mem_filter, mem_univ, true_and, hmask_deg v]; have := hd_le3 v; omega
      rw [this]; exact hk3_5
    obtain ⟨e, he⟩ := equiv_of_ge3_masks b t
      (fun i => hb1_card (σ2 i)) ht4
      (fun i j h => hb1_lin _ _ (fun heq => h (σ2.injective heq))) hlin_t hmask_t_inj
      hpair_eq hge3_sub hge3_cnt (fun v => by rw [hmask_deg]; exact hno0 v) hno0_t
    refine ⟨e, ?_⟩
    rw [← hb_img]; ext x; simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, (he i).symm.trans hi⟩, fun ⟨i, hi⟩ => ⟨i, (he i).trans hi⟩⟩
  -- Split on Subcase C1 (T5.card = 2, T6.card = 2, T0.card = 1) vs Subcase C0 (T0.card = 2)
  by_cases hC1 : T0.card = 1
  · right
    obtain ⟨σ2, h56, htri⟩ := classify_C1_triangles T hT_c3 hT_lin hT_no56 hdegT hT_part hT0_sub04 hC1
    exact finish_C target_C1 card4_C1 lin_C1 mask_C1_inj inter_C1 ge3_card_C1 mask_t_pos_C1 σ2 h56 htri
  · left
    obtain ⟨σ2, h56, htri⟩ := classify_C0_triangles T hT_c3 hT_lin hT_no56 hdegT hT_part hT0_sub04 hT0_le2 hC1
    exact finish_C target_C0 card4_C0 lin_C0 mask_C0_inj inter_C0 ge3_card_C0 mask_t_pos_C0 σ2 h56 htri

/-- Pull back a proper 7-coloring along a vertex permutation `e : Fin 13 ≃ Fin 13`. -/
lemma color7_of_iso (L3 : Finset Block13) (e : Fin 13 ≃ Fin 13)
    (target : Fin 7 → Block13)
    (hL4_iso : L3.filter (fun b => b.card = 4) = univ.image fun i => (target i).image e)
    (hL3_le : L3.card ≤ 12)
    (hL3_34 : ∀ b ∈ L3, b.card = 3 ∨ b.card = 4)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (hcol : ∀ L3' : Finset Block13, L3'.card ≤ 12 →
      L3'.filter (fun b => b.card = 4) = univ.image target →
      (∀ b ∈ L3', b.card = 3 ∨ b.card = 4) →
      (∀ a ∈ L3', ∀ b ∈ L3', a ≠ b → (a ∩ b).card ≤ 1) →
      ∃ c3 : ↥L3' → Fin 7, ∀ A B : ↥L3', A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
    ∃ c3 : ↥L3 → Fin 7, ∀ A B : ↥L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
  classical
  let φ : Block13 → Block13 := fun b => b.image e.symm
  have hφ_inj : Function.Injective φ := fun a b hab => by
    ext v; have h1 : e.symm v ∈ φ a ↔ e.symm v ∈ φ b := by rw [hab]
    simpa [φ] using h1
  let L3' : Finset Block13 := L3.image φ
  have hL3'_card : L3'.card ≤ 12 := by rw [card_image_of_injective _ hφ_inj]; exact hL3_le
  have hL3'_34 : ∀ b ∈ L3', b.card = 3 ∨ b.card = 4 := fun b hb => by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    rw [card_image_of_injective _ e.symm.injective]; exact hL3_34 a ha
  have hL3'_lin : ∀ a ∈ L3', ∀ b ∈ L3', a ≠ b → (a ∩ b).card ≤ 1 := fun a ha b hb hab => by
    obtain ⟨a0, ha0, rfl⟩ := mem_image.mp ha
    obtain ⟨b0, hb0, rfl⟩ := mem_image.mp hb
    have hne : a0 ≠ b0 := fun h => hab (congrArg φ h)
    have hinter : φ a0 ∩ φ b0 = (a0 ∩ b0).image e.symm := by
      ext v; simp only [φ, mem_inter, mem_image]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, hyx⟩⟩
        have hxy := e.symm.injective hyx; subst hxy; exact ⟨y, ⟨hx, hy⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hy⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, ⟨x, hy, rfl⟩⟩
    rw [hinter, card_image_of_injective _ e.symm.injective]
    exact hlin a0 ha0 b0 hb0 hne
  have hL3'_4 : L3'.filter (fun b => b.card = 4) = univ.image target := by
    ext b; simp only [L3', mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, h4⟩
      have ha4 : a.card = 4 := by rwa [card_image_of_injective _ e.symm.injective] at h4
      have ha_img : a ∈ univ.image fun i => (target i).image e := hL4_iso ▸ mem_filter.mpr ⟨ha, ha4⟩
      obtain ⟨i, _, rfl⟩ := mem_image.mp ha_img
      refine ⟨i, ?_⟩
      ext v; simp [φ]
    · rintro ⟨i, rfl⟩
      have hi_mem : (target i).image e ∈ L3.filter (fun b => b.card = 4) :=
        hL4_iso.symm ▸ mem_image_of_mem (fun i => (target i).image e) (mem_univ i)
      obtain ⟨hiL, hi4⟩ := mem_filter.mp hi_mem
      refine ⟨⟨(target i).image e, hiL, ?_⟩, ?_⟩
      · ext v; simp [φ]
      · rwa [card_image_of_injective _ e.injective] at hi4
  obtain ⟨c3', hc3'⟩ := hcol L3' hL3'_card hL3'_4 hL3'_34 hL3'_lin
  refine ⟨fun A => c3' ⟨φ A.1, mem_image_of_mem φ A.2⟩, fun A B hAB ⟨v, hv⟩ => ?_⟩
  apply hc3'
  · intro h; exact hAB (Subtype.ext (hφ_inj (congrArg Subtype.val h)))
  · exact ⟨e.symm v, mem_inter.mpr ⟨mem_image_of_mem e.symm (mem_inter.mp hv).1, mem_image_of_mem e.symm (mem_inter.mp hv).2⟩⟩


/- ## Part 4: Final Assembly -/

section FinalGlue
open E19H44Core

private abbrev mkL4 (L : Finset Block13) := L.filter fun b => b.card = 4
private abbrev mkD4 (L : Finset Block13) (v : Fin 13) := (L.filter fun b => b.card = 4 ∧ v ∈ b).card
private abbrev mkD3 (L : Finset Block13) (v : Fin 13) := (L.filter fun b => b.card = 3 ∧ v ∈ b).card
private abbrev mkD2 (L : Finset Block13) (v : Fin 13) := (L.filter fun b => b.card = 2 ∧ v ∈ b).card

private lemma P_ge_3_struct (L : Finset Block13)
   (hsize : ∀ a ∈ L, 2 ≤ a.card)
   (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
   (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
   (hb4 : ∀ b ∈ L, b.card ≤ 4)
   (hn4 : (mkL4 L).card = 7)
   (hP3 : 3 ≤ (univ.filter fun v : Fin 13 => mkD4 L v ≤ 1).card) :
   let P := univ.filter fun v : Fin 13 => mkD4 L v ≤ 1
   let c2 := ((mkL4 L).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card
   (∀ v ∈ P, mkD4 L v = 1) ∧
   (P.card = 3 ∨ P.card = 4) ∧
   (c2 = 40 ∨ c2 = 42) ∧
   (P.card = 4 → c2 = 42 ∧ (univ.filter fun v : Fin 13 => mkD4 L v = 4).card = 0) ∧
   (c2 = 40 → P.card = 3 ∧ (univ.filter fun v : Fin 13 => mkD4 L v = 4).card = 0) ∧
   (∀ b ∈ mkL4 L, (b ∩ P).card ≤ 1) := by
 intro P c2
 have hmag := magic_w0_w1_bound L hsize hlin hcov hb4
 obtain ⟨hmag_eq, hmag_le⟩ := hmag
 rw [hn4] at hmag_eq hmag_le
 let W0 := univ.filter fun v : Fin 13 => mkD4 L v = 0
 let W1 := univ.filter fun v : Fin 13 => mkD4 L v = 1
 let K4 := univ.filter fun v : Fin 13 => mkD4 L v = 4
 have hP_sp : P.card = W0.card + W1.card := by
   have hun : P = W0 ∪ W1 := by ext v; simp only [P, W0, W1, mem_filter, mem_union, mem_univ, true_and]; omega
   have hdj : Disjoint W0 W1 := by
     rw [disjoint_left]; intro v h0 h1; have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2; omega
   rw [hun, card_union_of_disjoint hdj]
 have hcf_eq : 34 + 6 * W0.card + 2 * W1.card + 2 * K4.card = c2 := by
   change 6 * W0.card + 2 * W1.card + 2 * K4.card + 16 * 7 = 78 + c2 at hmag_eq; omega
 have hc2_le : c2 ≤ 42 := by change c2 ≤ 7 * (7 - 1) at hmag_le; omega
 have hP3' : 3 ≤ P.card := hP3
 have hW0_0 : W0.card = 0 := by omega
 have hall1 : ∀ v ∈ P, mkD4 L v = 1 := fun v hv => by
   have hle := (mem_filter.mp hv).2
   by_contra hne1
   have h0 : mkD4 L v = 0 := by omega
   have : 1 ≤ W0.card := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h0⟩⟩
   omega
 have hno2P : ∀ b ∈ mkL4 L, (b ∩ P).card ≤ 1 := by
   intro b hb; by_contra hgt1
   have hge2 : 2 ≤ (b ∩ P).card := by omega
   obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq hge2
   obtain ⟨p1, p2, hp12, rfl⟩ := card_eq_two.mp hScard
   have hp1 := mem_inter.mp (hSsub (mem_insert_self p1 {p2}))
   have hp2 := mem_inter.mp (hSsub (mem_insert_of_mem (mem_singleton_self p2)))
   let R := b \ {p1, p2}
   have hR2 : R.card = 2 := by
     have hsub : ({p1, p2} : Block13) ⊆ b := insert_subset hp1.1 (singleton_subset_iff.mpr hp2.1)
     have hsp := card_sdiff_add_card_inter b {p1, p2}
     rw [inter_eq_right.mpr hsub, card_pair hp12, (mem_filter.mp hb).2] at hsp
     dsimp only [R]; omega
   obtain ⟨a, c, hac, hR_eq⟩ := card_eq_two.mp hR2
   have hhit_ac : ((mkL4 L).erase b).filter (fun b' => (b' ∩ b).Nonempty) ⊆
       (((mkL4 L).erase b).filter fun b' => a ∈ b') ∪ (((mkL4 L).erase b).filter fun b' => c ∈ b') := by
     intro b' hb'
     obtain ⟨hb'er, ⟨v, hv⟩⟩ := mem_filter.mp hb'
     obtain ⟨hvb', hvb⟩ := mem_inter.mp hv
     have hb'ne : b' ≠ b := (mem_erase.mp hb'er).1
     have hb'L4 : b' ∈ mkL4 L := (mem_erase.mp hb'er).2
     have hnp1 : v ≠ p1 := fun h => by
       subst h; have hd1 := hall1 v hp1.2
       have h2 : 2 ≤ mkD4 L v := (card_pair hb'ne).symm.trans_le (card_le_card fun x hx => by
         rcases mem_insert.mp hx with rfl | hx
         · exact mem_filter.mpr ⟨(mem_filter.mp hb'L4).1, (mem_filter.mp hb'L4).2, hvb'⟩
         · rw [mem_singleton.mp hx]; exact mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2, hp1.1⟩)
       omega
     have hnp2 : v ≠ p2 := fun h => by
       subst h; have hd1 := hall1 v hp2.2
       have h2 : 2 ≤ mkD4 L v := (card_pair hb'ne).symm.trans_le (card_le_card fun x hx => by
         rcases mem_insert.mp hx with rfl | hx
         · exact mem_filter.mpr ⟨(mem_filter.mp hb'L4).1, (mem_filter.mp hb'L4).2, hvb'⟩
         · rw [mem_singleton.mp hx]; exact mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2, hp2.1⟩)
       omega
     have hvR : v ∈ ({a, c} : Block13) := hR_eq ▸ mem_sdiff.mpr ⟨hvb, fun h => by
       rcases mem_insert.mp h with h1 | h2; exact hnp1 h1; exact hnp2 (mem_singleton.mp h2)⟩
     rcases mem_insert.mp hvR with rfl | hvc
     · exact mem_union_left _ (mem_filter.mpr ⟨hb'er, hvb'⟩)
     · rw [mem_singleton.mp hvc] at hvb'; exact mem_union_right _ (mem_filter.mpr ⟨hb'er, hvb'⟩)
   have hdisj_b : (((mkL4 L).erase b).filter fun b' => ¬ (b' ∩ b).Nonempty).card ≤ (42 - c2) / 2 := by
     have hsub_off : (((mkL4 L).erase b).filter fun b' => ¬ (b' ∩ b).Nonempty).image (fun b' => (b, b')) ∪
         (((mkL4 L).erase b).filter fun b' => ¬ (b' ∩ b).Nonempty).image (fun b' => (b', b)) ⊆
         (mkL4 L).offDiag.filter fun p => ¬ (p.1 ∩ p.2).Nonempty := by
       intro p hp
       rcases mem_union.mp hp with h1 | h2
       · obtain ⟨b', hb', rfl⟩ := mem_image.mp h1
         obtain ⟨hb'er, hno⟩ := mem_filter.mp hb'
         exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hb, (mem_erase.mp hb'er).2, (mem_erase.mp hb'er).1.symm⟩,
           fun h => hno (by rwa [Finset.inter_comm])⟩
       · obtain ⟨b', hb', rfl⟩ := mem_image.mp h2
         obtain ⟨hb'er, hno⟩ := mem_filter.mp hb'
         exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨(mem_erase.mp hb'er).2, hb, (mem_erase.mp hb'er).1⟩, hno⟩
     have hdj_lr : Disjoint
         ((((mkL4 L).erase b).filter fun b' => ¬ (b' ∩ b).Nonempty).image fun b' => (b, b'))
         ((((mkL4 L).erase b).filter fun b' => ¬ (b' ∩ b).Nonempty).image fun b' => (b', b)) := by
       rw [disjoint_left]; intro p h1 h2
       obtain ⟨b1, hb1, rfl⟩ := mem_image.mp h1
       obtain ⟨b2, _, heq⟩ := mem_image.mp h2
       have h1' : b2 = b := congrArg Prod.fst heq
       have h2' : b = b1 := congrArg Prod.snd heq
       exact (mem_erase.mp (mem_filter.mp hb1).1).1 h2'.symm
     have hsp_off := card_filter_add_card_filter_not (s := (mkL4 L).offDiag)
       (p := fun p : Block13 × Block13 => (p.1 ∩ p.2).Nonempty)
     rw [offDiag_card, hn4] at hsp_off
     have hle := card_le_card hsub_off
     rw [card_union_of_disjoint hdj_lr,
         card_image_of_injective _ (fun x y h => congrArg Prod.snd h),
         card_image_of_injective _ (fun x y h => congrArg Prod.fst h)] at hle
     omega
   have hhit_ge : 6 - (42 - c2) / 2 ≤ (((mkL4 L).erase b).filter fun b' => (b' ∩ b).Nonempty).card := by
     have hsp := card_filter_add_card_filter_not (s := (mkL4 L).erase b) (p := fun b' => (b' ∩ b).Nonempty)
     rw [card_erase_of_mem hb, hn4] at hsp; omega
   have ha_b : a ∈ b := (mem_sdiff.mp (hR_eq ▸ mem_insert_self a {c})).1
   have hc_b : c ∈ b := (mem_sdiff.mp (hR_eq ▸ mem_insert_of_mem (mem_singleton_self c))).1
   have hcnt_a : (((mkL4 L).erase b).filter fun b' => a ∈ b').card = mkD4 L a - 1 := by
     have heq : (mkL4 L).filter (fun b' => a ∈ b') = insert b (((mkL4 L).erase b).filter fun b' => a ∈ b') := by
       ext x; simp only [mem_filter, mem_insert, mem_erase]
       by_cases hxb : x = b
       · subst hxb; simp [ha_b]; exact mem_filter.mp hb
       · simp [hxb]
     have hd4a : ((mkL4 L).filter fun b' => a ∈ b').card = mkD4 L a := by
       congr 1; ext x; simp only [mkL4, mem_filter]; tauto
     rw [← hd4a, heq, card_insert_of_notMem (fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl)]; omega
   have hcnt_c : (((mkL4 L).erase b).filter fun b' => c ∈ b').card = mkD4 L c - 1 := by
     have heq : (mkL4 L).filter (fun b' => c ∈ b') = insert b (((mkL4 L).erase b).filter fun b' => c ∈ b') := by
       ext x; simp only [mem_filter, mem_insert, mem_erase]
       by_cases hxb : x = b
       · subst hxb; simp [hc_b]; exact mem_filter.mp hb
       · simp [hxb]
     have hd4c : ((mkL4 L).filter fun b' => c ∈ b').card = mkD4 L c := by
       congr 1; ext x; simp only [mkL4, mem_filter]; tauto
     rw [← hd4c, heq, card_insert_of_notMem (fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl)]; omega
   have hsum_ac : 6 - (42 - c2) / 2 ≤ (mkD4 L a - 1) + (mkD4 L c - 1) := by
     have := (card_le_card hhit_ac).trans (card_union_le _ _)
     rw [hcnt_a, hcnt_c] at this; omega
   have hda4 : mkD4 L a ≤ 4 := by have := deg_eq_12_gen L hsize hlin hcov hb4 a; change mkD2 L a + 3 * mkD4 L a + 2 * mkD3 L a = 12 at this; omega
   have hdc4 : mkD4 L c ≤ 4 := by have := deg_eq_12_gen L hsize hlin hcov hb4 c; change mkD2 L c + 3 * mkD4 L c + 2 * mkD3 L c = 12 at this; omega
   by_cases hc42 : c2 = 42
   ·
     have ha4 : mkD4 L a = 4 := by omega
     have hc4' : mkD4 L c = 4 := by omega
     have hK2 : 2 ≤ K4.card := (card_pair hac).symm.trans_le (card_le_card fun x hx => by
       rcases mem_insert.mp hx with rfl | hx
       · exact mem_filter.mpr ⟨mem_univ _, ha4⟩
       · rw [mem_singleton.mp hx]; exact mem_filter.mpr ⟨mem_univ _, hc4'⟩)
     have hW1_ge3 : 3 ≤ W1.card := by omega
     omega
   ·
     have hW1_ge3 : 3 ≤ W1.card := by omega
     have hc40 : c2 = 40 := by omega
     have hK0 : K4.card = 0 := by omega
     have hda3 : mkD4 L a ≤ 3 := by
       by_contra hgt; have : 1 ≤ K4.card := card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_univ a, by omega⟩⟩; omega
     have hdc3 : mkD4 L c ≤ 3 := by
       by_contra hgt; have : 1 ≤ K4.card := card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ c, by omega⟩⟩; omega
     omega
 refine ⟨hall1, by omega, by omega,
   fun h4 => ⟨by omega, by change K4.card = 0; omega⟩,
   fun h40 => ⟨by omega, by change K4.card = 0; omega⟩, hno2P⟩

private lemma h1_main (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hL3_12 : (L.filter fun b => 3 ≤ b.card).card ≤ 12)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 7)
    (hP3 : 3 ≤ (univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card ≤ 1).card) :
    ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
  classical
  let L3 := L.filter fun b => 3 ≤ b.card
  let L4 := mkL4 L
  have hL4_sub : L4 = L3.filter fun b => b.card = 4 := by
    ext b; simp only [L4, mkL4, L3, mem_filter]; constructor
    · rintro ⟨hbL, h4⟩; exact ⟨⟨hbL, by omega⟩, h4⟩
    · rintro ⟨⟨hbL, _⟩, h4⟩; exact ⟨hbL, h4⟩
  have hL3_34 : ∀ b ∈ L3, b.card = 3 ∨ b.card = 4 := fun b hb => by
    obtain ⟨hbL, h3⟩ := mem_filter.mp hb; have h4 := hb4 b hbL; omega
  have hL3_lin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1 := fun a ha b hb hne =>
    hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne
  have hst := P_ge_3_struct L hsize hlin hcov hb4 hn4 hP3
  dsimp only at hst
  obtain ⟨hall1, hP34, hc2_4042, hP4_info, hc40_info, hno2P⟩ := hst
  have hmag := magic_L4_identities L hsize hlin hcov hb4
  dsimp only at hmag
  obtain ⟨hm1, hm2, hm3, _⟩ := hmag
  rw [hn4] at hm2
  obtain ⟨b0, hb0_inj, hb0_img⟩ := enum_L4 L4 hn4
  have hb0_L4 : ∀ i : Fin 7, b0 i ∈ L4 := fun i => hb0_img ▸ mem_image_of_mem b0 (mem_univ i)
  have hb0_card : ∀ i : Fin 7, (b0 i).card = 4 := fun i => (mem_filter.mp (hb0_L4 i)).2
  have hb0_lin : ∀ i j : Fin 7, i ≠ j → (b0 i ∩ b0 j).card ≤ 1 := fun i j hij =>
    hlin _ (mem_filter.mp (hb0_L4 i)).1 _ (mem_filter.mp (hb0_L4 j)).1 (fun h => hij (hb0_inj h))
  have hdeg_eq : ∀ v : Fin 13, (mask b0 v).card = mkD4 L v := fun v => by
    rw [← deg_eq_mask_card L4 b0 hb0_inj hb0_img v]
    congr 1; ext a; simp only [L4, mkL4, mem_filter]; exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
  have hdeg_L4_eq : ∀ v : Fin 13, (L4.filter fun a => v ∈ a).card = (mask b0 v).card :=
    deg_eq_mask_card L4 b0 hb0_inj hb0_img
  have hfilt_eq : ∀ m : ℕ, (univ.filter fun v : Fin 13 => (L4.filter fun a => v ∈ a).card = m) =
      (univ.filter fun v : Fin 13 => (mask b0 v).card = m) := fun m => by
    ext v; simp [hdeg_L4_eq v]
  have hfilt_d4 : ∀ m : ℕ, (univ.filter fun v : Fin 13 => mkD4 L v = m) =
      (univ.filter fun v : Fin 13 => (mask b0 v).card = m) := fun m => by
    ext v; simp [hdeg_eq v]
  rw [hfilt_eq 0, hfilt_eq 1, hfilt_eq 2, hfilt_eq 3, hfilt_eq 4] at hm1
  rw [hfilt_eq 1, hfilt_eq 2, hfilt_eq 3, hfilt_eq 4] at hm2
  rw [hfilt_eq 2, hfilt_eq 3, hfilt_eq 4] at hm3
  have hno0 : ∀ v : Fin 13, 1 ≤ (mask b0 v).card := fun v => by
    by_contra hlt
    have h0 : mkD4 L v = 0 := by rw [← hdeg_eq v]; omega
    have hvP : v ∈ univ.filter fun u : Fin 13 => mkD4 L u ≤ 1 := mem_filter.mpr ⟨mem_univ v, by omega⟩
    have := hall1 v hvP; omega
  have hw0_0 : (univ.filter fun v : Fin 13 => (mask b0 v).card = 0).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]; intro v _; have := hno0 v; omega
  have hd_le4 : ∀ v : Fin 13, (mask b0 v).card ≤ 4 := fun v => by
    have h12 := deg_eq_12_gen L hsize hlin hcov hb4 v
    change mkD2 L v + 3 * mkD4 L v + 2 * mkD3 L v = 12 at h12
    rw [hdeg_eq v]; omega
  have hP_eq_w1 : (univ.filter fun v : Fin 13 => mkD4 L v ≤ 1) =
      univ.filter fun v : Fin 13 => (mask b0 v).card = 1 := by
    ext v; simp only [mem_filter, mem_univ, true_and, ← hdeg_eq v]
    have := hno0 v; omega
  have hno2P_b0 : ∀ i : Fin 7, (b0 i ∩ univ.filter fun v : Fin 13 => (mask b0 v).card = 1).card ≤ 1 := fun i => by
    rw [← hP_eq_w1]; exact hno2P (b0 i) (hb0_L4 i)
  have hcol_A : ∀ e : Fin 13 ≃ Fin 13, L4 = univ.image (fun i => (target_A i).image e) →
      ∃ c3 : ↑L3 → Fin 7, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := fun e he =>
    color7_of_iso L3 e target_A (hL4_sub.symm.trans he) hL3_12 hL3_34 hL3_lin fun L3' h1 h2 h3 h4 =>
      color7_concrete_AB target_A targetList_A ent_A target_mem_list_A target_card4_A target_inj_A
        target_nodup_A target_lt13_A target_len_A wf_A nd_A cov_A val_A
        (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl; exact ok_A_1; exact ok_A_2; exact ok_A_3; exact ok_A_4)
        L3' h1 h2 h3 h4
  have hcol_B : ∀ e : Fin 13 ≃ Fin 13, L4 = univ.image (fun i => (target_B i).image e) →
      ∃ c3 : ↑L3 → Fin 7, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := fun e he =>
    color7_of_iso L3 e target_B (hL4_sub.symm.trans he) hL3_12 hL3_34 hL3_lin fun L3' h1 h2 h3 h4 =>
      color7_concrete_AB target_B targetList_B ent_B target_mem_list_B target_card4_B target_inj_B
        target_nodup_B target_lt13_B target_len_B wf_B nd_B cov_B val_B
        (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl; exact ok_B_1; exact ok_B_2; exact ok_B_3; exact ok_B_4)
        L3' h1 h2 h3 h4
  have hcol_C0 : ∀ e : Fin 13 ≃ Fin 13, L4 = univ.image (fun i => (target_C0 i).image e) →
      ∃ c3 : ↑L3 → Fin 7, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := fun e he =>
    color7_of_iso L3 e target_C0 (hL4_sub.symm.trans he) hL3_12 hL3_34 hL3_lin fun L3' h1 h2 h3 h4 =>
      color7_concrete_C target_C0 targetList_C0 ent_C0 true target_mem_list_C0 target_card4_C0 target_inj_C0
        target_disj56_C0 target_nodup_C0 target_lt13_C0 target_len_C0 wf_C0 nd_C0 cov_C0 val_C0
        (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl; exact ok_C0_1; exact ok_C0_2; exact ok_C0_3)
        ok_C0_4 (fun _ => rfl) L3' h1 h2 h3 h4
  have hcol_C1 : ∀ e : Fin 13 ≃ Fin 13, L4 = univ.image (fun i => (target_C1 i).image e) →
      ∃ c3 : ↑L3 → Fin 7, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := fun e he =>
    color7_of_iso L3 e target_C1 (hL4_sub.symm.trans he) hL3_12 hL3_34 hL3_lin fun L3' h1 h2 h3 h4 =>
      color7_concrete_C target_C1 targetList_C1 ent_C1 false target_mem_list_C1 target_card4_C1 target_inj_C1
        target_disj56_C1 target_nodup_C1 target_lt13_C1 target_len_C1 wf_C1 nd_C1 cov_C1 val_C1
        (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl; exact ok_C1_1; exact ok_C1_2; exact ok_C1_3)
        ok_C1_4 (fun h => absurd h (by decide)) L3' h1 h2 h3 h4
  rcases hc2_4042 with hc40 | hc42
  · obtain ⟨hP3eq, hk4_0⟩ := hc40_info hc40
    rw [hP_eq_w1] at hP3eq
    rw [hfilt_d4 4] at hk4_0
    have hc40' : ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card = 40 := hc40
    rw [hc40'] at hm3
    have hk3_5 : (univ.filter fun v : Fin 13 => (mask b0 v).card = 3).card = 5 := by omega
    have hd_le3 : ∀ v : Fin 13, (mask b0 v).card ≤ 3 := fun v => by
      by_contra hgt
      have h4 : (mask b0 v).card = 4 := by have := hd_le4 v; omega
      have : 1 ≤ (univ.filter fun u : Fin 13 => (mask b0 u).card = 4).card :=
        card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h4⟩⟩
      omega
    rcases classify_case_C L4 b0 hb0_inj hb0_img hb0_card hb0_lin hc40 hno0 hk3_5 hd_le3 hno2P_b0 with ⟨e, he⟩ | ⟨e, he⟩
    · exact hcol_C0 e he
    · exact hcol_C1 e he
  · have hall_inter : ∀ i j : Fin 7, i ≠ j → (b0 i ∩ b0 j).Nonempty := fun i j hij =>
      all_L4_inter_of_c2_eq L (by rw [hn4]; exact hc42) (b0 i) (hb0_L4 i) (b0 j) (hb0_L4 j) (fun h => hij (hb0_inj h))
    have hc42' : ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card = 42 := hc42
    rw [hc42'] at hm3
    rw [hP_eq_w1] at hP34
    rcases hP34 with hw1_3 | hw1_4
    · have hk4_1 : (univ.filter fun v : Fin 13 => (mask b0 v).card = 4).card = 1 := by omega
      have hk3_3 : (univ.filter fun v : Fin 13 => (mask b0 v).card = 3).card = 3 := by omega
      obtain ⟨e, he⟩ := classify_case_A L4 b0 hb0_inj hb0_img hb0_card hb0_lin hall_inter hno0 hk4_1 hk3_3 hd_le4
      exact hcol_A e he
    · have hk4_0 : (univ.filter fun v : Fin 13 => (mask b0 v).card = 4).card = 0 := by omega
      have hw2_3 : (univ.filter fun v : Fin 13 => (mask b0 v).card = 2).card = 3 := by omega
      have hk3_6 : (univ.filter fun v : Fin 13 => (mask b0 v).card = 3).card = 6 := by omega
      have hd_le3 : ∀ v : Fin 13, (mask b0 v).card ≤ 3 := fun v => by
        by_contra hgt
        have h4 : (mask b0 v).card = 4 := by have := hd_le4 v; omega
        have : 1 ≤ (univ.filter fun u : Fin 13 => (mask b0 u).card = 4).card :=
          card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h4⟩⟩
        omega
      obtain ⟨e, he⟩ := classify_case_B L4 b0 hb0_inj hb0_img hb0_card hb0_lin hall_inter hno0 hw1_4 hw2_3 hk3_6 hd_le3 hno2P_b0
      exact hcol_B e he

end FinalGlue
end E19H44H2R1H1

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro L L3 hsize hlin hcov _ hL3_12 hb4 hn4 _ _ hP3
  exact E19H44H2R1H1.h1_main L hsize hlin hcov hL3_12 hb4 hn4 hP3
