import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1

-- Direct proof of H3.R1.H2 (Stratum 1: unique odd element in M, all subcases combined)
-- Credit: @pokemonlover1234
--
-- Combines B_sc all 1s and exists b >= 2 in B_sc into a single direct proof, eliminating H3.R1.H2.R1.

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

private lemma realizable_swap_bc {d : ℕ} {a b c : Multiset ℕ}
    (h : ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z) :
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = c ∧ fullCycleType z = b ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x⁻¹, z⁻¹, y⁻¹, by simpa [fullCycleType] using hfx, by simpa [fullCycleType] using hfz,
    by simpa [fullCycleType] using hfy, ?_, ?_⟩
  · calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
      _ = (x⁻¹ * (x * y * z) * x)⁻¹ := by group
      _ = 1 := by rw [hxyz]; group
  · intro u v
    rcases htr u v with ⟨g, hg⟩
    refine ⟨g, ?_, hg.2⟩
    have hle : Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin d))) ≤
        Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Equiv.Perm (Fin d))) := by
      rw [Subgroup.closure_le]
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · simpa using Subgroup.inv_mem _ (Subgroup.subset_closure (by simp : p⁻¹ ∈ ({p⁻¹, z⁻¹, y⁻¹} : Set _)))
      · simpa using Subgroup.inv_mem _ (Subgroup.subset_closure (by simp : p⁻¹ ∈ ({x⁻¹, z⁻¹, p⁻¹} : Set _)))
      · simpa using Subgroup.inv_mem _ (Subgroup.subset_closure (by simp : p⁻¹ ∈ ({x⁻¹, p⁻¹, y⁻¹} : Set _)))
    exact hle hg.1

private def root_H1 : Prop :=
  ∀ (d p q s hx hy hu : ℕ) (X Y A B_sc : Multiset ℕ),
    p + q + s = d → 4 ≤ p → p ≤ q →
    2 ≤ hx → 2 ≤ hy → 1 ≤ hu → hu < hx →
    2 ≤ A.card → 3 ≤ B_sc.card →
    X.sum = d → Y.sum = d → X.card + Y.card = p + q →
    X = (2 * hx) ::ₘ (2 * hu + 1) ::ₘ A.map (2 * ·) →
    Y = (2 * hy + 1) ::ₘ B_sc.map (2 * ·) →
    (∀ a ∈ A, 1 ≤ a) → (∀ a ∈ A, a ≤ hx) →
    (∀ b ∈ B_sc, b = 1) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = X ∧ fullCycleType z = Y ∧
      x * y * z = 1 ∧ Transitive x y z

private def root_H2 : Prop :=
  ∀ (d p q s hx hy hu : ℕ) (X Y A B_sc : Multiset ℕ),
    p + q + s = d → 4 ≤ p → p ≤ q →
    2 ≤ hx → 2 ≤ hy → 1 ≤ hu → hu < hx →
    2 ≤ A.card → 3 ≤ B_sc.card →
    X.sum = d → Y.sum = d → X.card + Y.card = p + q →
    X = (2 * hx) ::ₘ (2 * hu + 1) ::ₘ A.map (2 * ·) →
    Y = (2 * hy + 1) ::ₘ B_sc.map (2 * ·) →
    (∀ a ∈ A, 1 ≤ a) → (∀ a ∈ A, a ≤ hx) →
    (∀ b ∈ B_sc, 1 ≤ b) → (∀ b ∈ B_sc, b ≤ hy) →
    (1 ∈ A ∨ 1 ∈ B_sc) → (∃ b ∈ B_sc, 2 ≤ b) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = X ∧ fullCycleType z = Y ∧
      x * y * z = 1 ∧ Transitive x y z

private lemma oriented_reduce (h1 : root_H1) (h2 : root_H2) {d p q s mx my : ℕ} {X Y : Multiset ℕ}
    (hpqs : p + q + s = d) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hX : Branch d X) (hY : Branch d Y)
    (hX4 : 4 ≤ X.card) (hY4 : 4 ≤ Y.card) (hXY_pq : X.card + Y.card = p + q)
    (hX2 : ∀ x ∈ X, 2 ≤ x) (hY2 : ∀ y ∈ Y, 2 ≤ y)
    (hmxX : mx ∈ X) (hXmax : ∀ x ∈ X, x ≤ mx) (hmx4 : 4 ≤ mx)
    (hmyY : my ∈ Y) (hYmax : ∀ y ∈ Y, y ≤ my) (hmy4 : 4 ≤ my)
    (h2in : 2 ∈ X ∨ 2 ∈ Y)
    (hXodd : ((X.erase mx).filter Odd).card = 1)
    (hYeven : ((Y.erase my).filter Odd).card = 0) :
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = X ∧ fullCycleType z = Y ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases hX with ⟨_, hX_sum, _, _⟩
  rcases hY with ⟨_, hY_sum, _, hY_gcd⟩
  have hY_er_even : ∀ y ∈ Y.erase my, Even y := fun y hy => by
    rcases Nat.even_or_odd y with hev | hodd
    · exact hev
    · exfalso
      have hmem : y ∈ (Y.erase my).filter Odd := Multiset.mem_filter.mpr ⟨hy, hodd⟩
      have hpos : 0 < ((Y.erase my).filter Odd).card := Multiset.card_pos.mpr (fun h0 => by rw [h0] at hmem; exact Multiset.notMem_zero _ hmem)
      omega
  have hmy_odd : Odd my := by
    rcases Nat.even_or_odd my with hev | hodd
    · exfalso
      have hdvd2 : ∀ y ∈ Y, 2 ∣ y := fun y hy => by
        by_cases hye : y = my
        · rcases hev with ⟨k, hk⟩; exact ⟨k, by omega⟩
        · rcases hY_er_even y ((Multiset.mem_erase_of_ne hye).mpr hy) with ⟨k, hk⟩; exact ⟨k, by omega⟩
      have h2gcd : 2 ∣ Y.gcd := Multiset.dvd_gcd.mpr hdvd2
      rw [hY_gcd] at h2gcd; exact absurd (Nat.le_of_dvd (by decide) h2gcd) (by decide)
    · exact hodd
  rcases hmy_odd with ⟨hy, hmy_eq⟩
  have hhy2 : 2 ≤ hy := by omega
  set B_sc := (Y.erase my).map (· / 2)
  have hB_map : B_sc.map (2 * ·) = Y.erase my := by
    dsimp [B_sc]; rw [Multiset.map_map]; conv_rhs => rw [← Multiset.map_id' (Y.erase my)]
    exact Multiset.map_congr rfl fun y hy' => by
      rcases hY_er_even y hy' with ⟨k, hk⟩; simp only [Function.comp_apply]; omega
  have hY_eq : Y = (2 * hy + 1) ::ₘ B_sc.map (2 * ·) := by rw [hB_map, ← hmy_eq, Multiset.cons_erase hmyY]
  have hB_card : 3 ≤ B_sc.card := by
    dsimp [B_sc]; rw [Multiset.card_map, Multiset.card_erase_of_mem hmyY, Nat.pred_eq_sub_one]; omega
  have hB_pos : ∀ b ∈ B_sc, 1 ≤ b := fun b hb => by
    rcases Multiset.mem_map.mp hb with ⟨y, hy', rfl⟩
    have := hY2 y (Multiset.mem_of_mem_erase hy'); omega
  have hB_le_hy : ∀ b ∈ B_sc, b ≤ hy := fun b hb => by
    rcases Multiset.mem_map.mp hb with ⟨y, hy', rfl⟩
    have := hYmax y (Multiset.mem_of_mem_erase hy'); omega
  have hXfilt_ne : (X.erase mx).filter Odd ≠ 0 := Multiset.card_pos.mp (by rw [hXodd]; decide)
  rcases Multiset.exists_mem_of_ne_zero hXfilt_ne with ⟨u, hu_filt⟩
  have hu_er : u ∈ X.erase mx := (Multiset.mem_filter.mp hu_filt).1
  have hu_odd : Odd u := (Multiset.mem_filter.mp hu_filt).2
  rcases hu_odd with ⟨hu, hu_eq⟩
  have hhu1 : 1 ≤ hu := by have := hX2 u (Multiset.mem_of_mem_erase hu_er); omega
  have hX_er2_even : ∀ x ∈ (X.erase mx).erase u, Even x := fun x hx => by
    rcases Nat.even_or_odd x with hev | hodd
    · exact hev
    · exfalso
      have hfilt : (u ::ₘ ((X.erase mx).erase u)).filter Odd = u ::ₘ (((X.erase mx).erase u).filter Odd) :=
        Multiset.filter_cons_of_pos _ ⟨hu, hu_eq⟩
      have hf := congrArg Multiset.card hfilt
      rw [Multiset.cons_erase hu_er, hXodd, Multiset.card_cons] at hf
      have hmem : x ∈ ((X.erase mx).erase u).filter Odd := Multiset.mem_filter.mpr ⟨hx, hodd⟩
      have hpos : 0 < (((X.erase mx).erase u).filter Odd).card := Multiset.card_pos.mpr (fun h0 => by rw [h0] at hmem; exact Multiset.notMem_zero _ hmem)
      omega
  set A_sc := ((X.erase mx).erase u).map (· / 2)
  have hA_map : A_sc.map (2 * ·) = (X.erase mx).erase u := by
    dsimp [A_sc]; rw [Multiset.map_map]; conv_rhs => rw [← Multiset.map_id' ((X.erase mx).erase u)]
    exact Multiset.map_congr rfl fun x hx' => by
      rcases hX_er2_even x hx' with ⟨k, hk⟩; simp only [Function.comp_apply]; omega
  have hX_eq0 : X = mx ::ₘ (2 * hu + 1) ::ₘ A_sc.map (2 * ·) := by
    rw [hA_map, ← hu_eq, Multiset.cons_erase hu_er, Multiset.cons_erase hmxX]
  have hmap_sum : ∀ S : Multiset ℕ, (S.map (2 * ·)).sum = 2 * S.sum := fun S => by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons a t ih => simp [ih, mul_add]
  have hXs0 : mx + (2 * hu + 1) + 2 * A_sc.sum = d := by
    rw [← hX_sum, hX_eq0, Multiset.sum_cons, Multiset.sum_cons, hmap_sum]; omega
  have hYs0 : (2 * hy + 1) + 2 * B_sc.sum = d := by
    rw [← hY_sum, hY_eq, Multiset.sum_cons, hmap_sum]
  set hx := mx / 2
  have hmx_eq : mx = 2 * hx := by dsimp [hx]; omega
  have hhx2 : 2 ≤ hx := by omega
  have hhu_lt : hu < hx := by have := hXmax u (Multiset.mem_of_mem_erase hu_er); omega
  have hX_eq : X = (2 * hx) ::ₘ (2 * hu + 1) ::ₘ A_sc.map (2 * ·) := by rw [← hmx_eq]; exact hX_eq0
  have hA_card : 2 ≤ A_sc.card := by
    dsimp [A_sc]; rw [Multiset.card_map, Multiset.card_erase_of_mem hu_er, Multiset.card_erase_of_mem hmxX,
      Nat.pred_eq_sub_one, Nat.pred_eq_sub_one]; omega
  have hA_pos : ∀ a ∈ A_sc, 1 ≤ a := fun a ha => by
    rcases Multiset.mem_map.mp ha with ⟨x, hx', rfl⟩
    have := hX2 x (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hx')); omega
  have hA_le_hx : ∀ a ∈ A_sc, a ≤ hx := fun a ha => by
    rcases Multiset.mem_map.mp ha with ⟨x, hx', rfl⟩
    have := hXmax x (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hx')); omega
  have h1mem : 1 ∈ A_sc ∨ 1 ∈ B_sc := by
    rcases h2in with h2X | h2Y
    · left
      have h2er1 : 2 ∈ X.erase mx := (Multiset.mem_erase_of_ne (by omega)).mpr h2X
      have h2er2 : 2 ∈ (X.erase mx).erase u := (Multiset.mem_erase_of_ne (by omega)).mpr h2er1
      exact Multiset.mem_map.mpr ⟨2, h2er2, rfl⟩
    · right
      have h2er : 2 ∈ Y.erase my := (Multiset.mem_erase_of_ne (by omega)).mpr h2Y
      exact Multiset.mem_map.mpr ⟨2, h2er, rfl⟩
  by_cases hB1 : ∀ b ∈ B_sc, b = 1
  · exact h1 d p q s hx hy hu X Y A_sc B_sc hpqs hp4 hpq hhx2 hhy2 hhu1 hhu_lt hA_card hB_card
      hX_sum hY_sum hXY_pq hX_eq hY_eq hA_pos hA_le_hx hB1
  · push Not at hB1
    rcases hB1 with ⟨b0, hb0_mem, hb0_ne1⟩
    have hb0_ge2 : 2 ≤ b0 := by have := hB_pos b0 hb0_mem; omega
    exact h2 d p q s hx hy hu X Y A_sc B_sc hpqs hp4 hpq hhx2 hhy2 hhu1 hhu_lt hA_card hB_card
      hX_sum hY_sum hXY_pq hX_eq hY_eq hA_pos hA_le_hx hB_pos hB_le_hy h1mem ⟨b0, hb0_mem, hb0_ge2⟩

private lemma multiset_count_map_eq_card_filter {α β : Type*} [DecidableEq β]
    (s : Multiset α) (f : α → β) (k : β) :
    (s.map f).count k = (s.filter (fun a => f a = k)).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    by_cases h : f a = k
    · simp [h, ih]
    · simp [h, Ne.symm h, ih]

private lemma multiset_div_gcd {s : Multiset ℕ} {g : ℕ} (_hg : 0 < g) (hdvd : ∀ x ∈ s, g ∣ x) :
    (s.map (· / g)).map (g * ·) = s ∧ (s.map (· / g)).sum * g = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha : g ∣ a := hdvd a (Multiset.mem_cons_self _ _)
    have ht := ih (fun x hx => hdvd x (Multiset.mem_cons_of_mem hx))
    refine ⟨?_, ?_⟩
    · simp only [Multiset.map_cons, ht.1, Nat.mul_div_cancel' ha]
    · simp only [Multiset.map_cons, Multiset.sum_cons, Nat.add_mul, ht.2, Nat.div_mul_cancel ha]

private lemma multiset_min_exists {s : Multiset ℕ} (hs : s ≠ 0) :
    ∃ x ∈ s, ∀ y ∈ s, x ≤ y := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a t ih =>
    by_cases ht : t = 0
    · subst ht; exact ⟨a, by simp, fun y hy => by simp at hy; omega⟩
    · rcases ih ht with ⟨m, hm, hmin⟩
      by_cases ham : a ≤ m
      · refine ⟨a, Multiset.mem_cons_self _ _, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · exact le_rfl
        · exact le_trans ham (hmin y hyt)
      · refine ⟨m, Multiset.mem_cons_of_mem hm, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · omega
        · exact hmin y hyt

private lemma multiset_max_exists {s : Multiset ℕ} (hs : s ≠ 0) :
    ∃ x ∈ s, ∀ y ∈ s, y ≤ x := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a t ih =>
    by_cases ht : t = 0
    · subst ht; exact ⟨a, by simp, fun y hy => by simp at hy; omega⟩
    · rcases ih ht with ⟨m, hm, hmax⟩
      by_cases hma : m ≤ a
      · refine ⟨a, Multiset.mem_cons_self _ _, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · exact le_rfl
        · exact le_trans (hmax y hyt) hma
      · refine ⟨m, Multiset.mem_cons_of_mem hm, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · omega
        · exact hmax y hyt

private lemma multiset_sum_ge_mul_card {s : Multiset ℕ} {m : ℕ} (h : ∀ x ∈ s, m ≤ x) :
    s.card * m ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    have ht := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    simp only [Multiset.card_cons, Multiset.sum_cons, Nat.add_mul, one_mul]; omega

private lemma multiset_gcd_pos {s : Multiset ℕ} (hs : s ≠ 0) (hpos : ∀ x ∈ s, 0 < x) :
    0 < s.gcd := by
  rcases Multiset.exists_mem_of_ne_zero hs with ⟨x, hx⟩
  by_contra h0
  have hg0 : s.gcd = 0 := by omega
  have hx0 : x = 0 := by
    have := Multiset.gcd_dvd hx
    rw [hg0] at this; exact zero_dvd_iff.mp this
  exact (hpos x hx).ne' hx0

private lemma multiset_min_le_gap {d : ℕ} {b c : Multiset ℕ} {x : ℕ}
    (hb2 : 2 ≤ b.card) (hc2 : 2 ≤ c.card)
    (hbsum : b.sum = d) (hcsum : c.sum = d) (hle : b.card + c.card - 1 ≤ d)
    (hxb : ∀ y ∈ b, x ≤ y) (hxc : ∀ y ∈ c, x ≤ y) :
    x ≤ d + 2 - (b.card + c.card) := by
  have h1 : b.card * x ≤ d := hbsum ▸ multiset_sum_ge_mul_card hxb
  have h2 : c.card * x ≤ d := hcsum ▸ multiset_sum_ge_mul_card hxc
  have h3 : (b.card + c.card) * x ≤ 2 * d := by rw [Nat.add_mul]; omega
  set u := b.card + c.card
  set f := d + 2 - u
  have hu4 : 4 ≤ u := by omega
  have hf1 : 1 ≤ f := by omega
  have hd_eq : d = u + f - 2 := by omega
  by_contra hgt
  have hxf : f + 1 ≤ x := by omega
  have hmul : u * (f + 1) ≤ u * x := Nat.mul_le_mul_left u hxf
  have hbound2 : u * (f + 1) + 4 ≤ 2 * u + 2 * f := by omega
  zify at hu4 hf1 hbound2
  nlinarith

private lemma multiset_add_singleton (s : Multiset ℕ) (a : ℕ) : s + {a} = a ::ₘ s := by
  rw [add_comm]; rfl

private lemma multiset_cons_add_singleton (a b : ℕ) (s : Multiset ℕ) :
    (a ::ₘ s) + {b} = (b ::ₘ s) + {a} := by
  rw [multiset_add_singleton, multiset_add_singleton, Multiset.cons_swap]

private lemma erase_mem_swap {s : Multiset ℕ} {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s.erase a) :
    a ∈ s.erase b := by
  by_cases hab : a = b
  · subst hab; exact hb
  · exact (Multiset.mem_erase_of_ne hab).mpr ha

private lemma dvd_le_of_pos {g x : ℕ} (hx : 0 < x) (hdvd : g ∣ x) : g ≤ x :=
  Nat.le_of_dvd hx hdvd

private def maxGapOk (G : ℕ) (L : List ℕ) : Prop :=
  ∀ i (hi : i + 1 < L.length), L[i + 1] ≤ L[i] + G

private def minSum (L : List ℕ) (k : ℕ) : ℕ := (L.take k).sum

private def maxSum (L : List ℕ) (k : ℕ) : ℕ := (L.drop (L.length - k)).sum

private lemma list_getElem_mono_of_pairwise {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    {i j : ℕ} (hij : i ≤ j) (hj : j < L.length) : L[i] ≤ L[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hsort i j (by omega) hj hlt

private lemma sum_finset_take {L : List ℕ} {k : ℕ} (hk : k ≤ L.length) :
    (Finset.univ.filter (fun i : Fin L.length => i.val < k)).sum (fun i => L[i.val]) = minSum L k := by
  classical
  induction L generalizing k with
  | nil =>
    have hk0 : k = 0 := by simpa using hk
    subst hk0; simp [minSum]
  | cons a t ih =>
    cases k with
    | zero => simp [minSum]
    | succ k' =>
      have hk' : k' ≤ t.length := by simpa using hk
      have hih : (Finset.univ.filter (fun i : Fin t.length => i.val < k')).sum (fun i => t[i.val]) =
          (t.take k').sum := by
        simpa [minSum] using ih hk'
      rw [minSum, List.take_succ_cons, List.sum_cons, ← hih]
      have h0 : (0 : Fin (a :: t).length) ∈
          Finset.univ.filter (fun i : Fin (a :: t).length => i.val < k' + 1) := by simp
      rw [← Finset.add_sum_erase _ (fun i : Fin (a :: t).length => (a :: t)[i.val]) h0]
      congr 1
      let e : Fin t.length ↪ Fin (a :: t).length :=
        ⟨Fin.succ, Fin.succ_injective _⟩
      have heq : (Finset.univ.filter (fun i : Fin (a :: t).length => i.val < k' + 1)).erase 0 =
          (Finset.univ.filter (fun i : Fin t.length => i.val < k')).map e := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
        constructor
        · rintro ⟨hx0, hxk⟩
          cases x using Fin.cases with
          | zero => exact absurd rfl hx0
          | succ j => exact ⟨j, by simpa using hxk, rfl⟩
        · rintro ⟨j, hjk, rfl⟩
          exact ⟨Fin.succ_ne_zero j, by simpa using hjk⟩
      rw [heq, Finset.sum_map]
      rfl

private lemma sum_finset_drop {L : List ℕ} {k : ℕ} (hk : k ≤ L.length) :
    (Finset.univ.filter (fun i : Fin L.length => L.length - k ≤ i.val)).sum (fun i => L[i.val]) =
      maxSum L k := by
  classical
  have hcomp : (Finset.univ.filter (fun i : Fin L.length => i.val < L.length - k)) ∪
      (Finset.univ.filter (fun i : Fin L.length => L.length - k ≤ i.val)) = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin L.length => i.val < L.length - k))
      (Finset.univ.filter (fun i : Fin L.length => L.length - k ≤ i.val)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have htot : (Finset.univ : Finset (Fin L.length)).sum (fun i => L[i.val]) = L.sum := by
    have h1 := sum_finset_take (L := L) (k := L.length) le_rfl
    have h2 : Finset.univ.filter (fun i : Fin L.length => i.val < L.length) = Finset.univ := by
      ext i; simp
    rw [h2, minSum, List.take_length] at h1; exact h1
  have hsum := Finset.sum_union hdisj (f := fun i : Fin L.length => L[i.val])
  rw [hcomp, htot, sum_finset_take (by omega : L.length - k ≤ L.length)] at hsum
  have htd := congrArg List.sum (List.take_append_drop (L.length - k) L)
  rw [List.sum_append] at htd
  rw [minSum] at hsum; rw [maxSum]; omega

private lemma finset_card_take {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n => i.val < k)).card = k := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k' =>
      have hk' : k' ≤ n := by omega
      have h0 : (0 : Fin (n + 1)) ∈ Finset.univ.filter (fun i : Fin (n + 1) => i.val < k' + 1) := by simp
      rw [← Finset.card_erase_add_one h0]
      let e : Fin n ↪ Fin (n + 1) := ⟨Fin.succ, Fin.succ_injective _⟩
      have heq : (Finset.univ.filter (fun i : Fin (n + 1) => i.val < k' + 1)).erase 0 =
          (Finset.univ.filter (fun i : Fin n => i.val < k')).map e := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
        constructor
        · rintro ⟨hx0, hxk⟩
          cases x using Fin.cases with
          | zero => exact absurd rfl hx0
          | succ j => exact ⟨j, by simpa using hxk, rfl⟩
        · rintro ⟨j, hjk, rfl⟩
          exact ⟨Fin.succ_ne_zero j, by simpa using hjk⟩
      rw [heq, Finset.card_map, ih hk']

private lemma finset_card_drop {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n => n - k ≤ i.val)).card = k := by
  have hcomp : (Finset.univ.filter (fun i : Fin n => i.val < n - k)) ∪
      (Finset.univ.filter (fun i : Fin n => n - k ≤ i.val)) = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin n => i.val < n - k))
      (Finset.univ.filter (fun i : Fin n => n - k ≤ i.val)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have h := Finset.card_union_of_disjoint hdisj
  rw [hcomp, Finset.card_univ, Fintype.card_fin, finset_card_take (by omega : n - k ≤ n)] at h
  omega

private lemma finset_exists_adj_step {n k : ℕ} (hk : k ≤ n) (S : Finset (Fin n)) (hcard : S.card = k)
    (hne : S ≠ Finset.univ.filter (fun i : Fin n => n - k ≤ i.val)) :
    ∃ (i : Fin n) (hi : i.val + 1 < n), i ∈ S ∧ ⟨i.val + 1, hi⟩ ∉ S := by
  by_contra hall
  push Not at hall
  have hup : ∀ i : Fin n, i ∈ S → ∀ j : Fin n, i.val ≤ j.val → j ∈ S := by
    intro i hi j hij
    obtain ⟨d, hd⟩ : ∃ d, j.val = i.val + d := ⟨j.val - i.val, by omega⟩
    induction d generalizing j with
    | zero =>
      have : j = i := Fin.ext (by omega)
      exact this ▸ hi
    | succ d ih =>
      have hlt : i.val + d < n := by omega
      have hprev : (⟨i.val + d, hlt⟩ : Fin n) ∈ S := ih ⟨i.val + d, hlt⟩ (Nat.le_add_right _ _) rfl
      have hnext := hall ⟨i.val + d, hlt⟩ (by dsimp; omega) hprev
      have : j = ⟨i.val + d + 1, by omega⟩ := Fin.ext (by omega)
      exact this ▸ hnext
  have hsub : S ⊆ Finset.univ.filter (fun i : Fin n => n - k ≤ i.val) := by
    intro i hi
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hlt
    push Not at hlt
    have hge : Finset.univ.filter (fun j : Fin n => i.val ≤ j.val) ⊆ S := by
      intro j hj; exact hup i hi j (Finset.mem_filter.mp hj).2
    have hc1 := Finset.card_le_card hge
    have hc2 : (Finset.univ.filter (fun j : Fin n => i.val ≤ j.val)).card = n - i.val := by
      have := finset_card_drop (n := n) (k := n - i.val) (by omega)
      have heq : n - (n - i.val) = i.val := by omega
      rwa [heq] at this
    rw [hc2, hcard] at hc1; omega
  exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [finset_card_drop hk, hcard]))

private lemma multiset_split_of_finset {L : List ℕ} (S : Finset (Fin L.length)) :
    ∃ s₁ s₂ : Multiset ℕ, (L : Multiset ℕ) = s₁ + s₂ ∧
      s₁.card = S.card ∧ s₁.sum = S.sum (fun i => L[i.val]) := by
  classical
  let s₁ : Multiset ℕ := S.val.map (fun i => L[i.val])
  let s₂ : Multiset ℕ := (Finset.univ \ S).val.map (fun i => L[i.val])
  refine ⟨s₁, s₂, ?_, ?_, ?_⟩
  · have hval : S.val + (Finset.univ \ S).val = (Finset.univ : Finset (Fin L.length)).val := by
      have hu : S.disjUnion (Finset.univ \ S) Finset.disjoint_sdiff = Finset.univ := by
        rw [Finset.disjUnion_eq_union, Finset.union_sdiff_of_subset (Finset.subset_univ S)]
      exact congrArg Finset.val hu
    have hmap : s₁ + s₂ = ((Finset.univ : Finset (Fin L.length)).val).map (fun i => L[i.val]) := by
      dsimp only [s₁, s₂]; rw [← Multiset.map_add, hval]
    rw [hmap]
    have hfl : ((Finset.univ : Finset (Fin L.length)).val).map (fun i => L[i.val]) = (L : Multiset ℕ) := by
      have h1 : (Finset.univ : Finset (Fin L.length)).val = (List.finRange L.length : Multiset (Fin L.length)) := by
        simp [Fin.univ_def]
      have hmap_eq : (List.finRange L.length).map (fun i => L[i.val]) = L := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2; simp
      rw [h1, Multiset.map_coe, hmap_eq]
    exact hfl.symm
  · simp [s₁]
  · rfl

private lemma discrete_ivt_sorted {L : List ℕ} (_hsort : L.Pairwise (· ≤ ·))
    {G k A B : ℕ} (hgap : maxGapOk G L) (hk : k ≤ L.length) (hAB : A ≤ B)
    (hmin_le : minSum L k ≤ B) (hmax_ge : A ≤ maxSum L k)
    (hstep : A ≤ minSum L k ∨ maxSum L k ≤ B ∨ G ≤ B - A + 1) :
    ∃ s₁ s₂ : Multiset ℕ, (L : Multiset ℕ) = s₁ + s₂ ∧
      s₁.card = k ∧ A ≤ s₁.sum ∧ s₁.sum ≤ B := by
  classical
  rcases hstep with hlo | hhi | hG
  · let S := Finset.univ.filter (fun i : Fin L.length => i.val < k)
    rcases multiset_split_of_finset (L := L) S with ⟨s₁, s₂, hsp, hcard, hsum⟩
    exact ⟨s₁, s₂, hsp, by rw [hcard, finset_card_take hk], by rw [hsum, sum_finset_take hk]; exact hlo,
      by rw [hsum, sum_finset_take hk]; exact hmin_le⟩
  · let S := Finset.univ.filter (fun i : Fin L.length => L.length - k ≤ i.val)
    rcases multiset_split_of_finset (L := L) S with ⟨s₁, s₂, hsp, hcard, hsum⟩
    exact ⟨s₁, s₂, hsp, by rw [hcard, finset_card_drop hk], by rw [hsum, sum_finset_drop hk]; exact hmax_ge,
      by rw [hsum, sum_finset_drop hk]; exact hhi⟩
  · have hwalk : ∀ (rem : ℕ) (S : Finset (Fin L.length)),
        S.card = k → S.sum (fun i => L[i.val]) ≤ B →
        k * L.length - S.sum (fun i => i.val) ≤ rem →
        ∃ T : Finset (Fin L.length), T.card = k ∧
          A ≤ T.sum (fun i => L[i.val]) ∧ T.sum (fun i => L[i.val]) ≤ B := by
      intro rem
      induction rem with
      | zero =>
        intro S hcard hle hrem
        have hSmax : S.sum (fun i => i.val) < k * L.length ∨ k = 0 := by
          by_cases hk0 : k = 0
          · exact Or.inr hk0
          · left
            have : S.sum (fun i => i.val) < S.sum (fun _ => L.length) :=
              Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) (fun i _ => i.isLt)
            simpa [hcard] using this
        rcases hSmax with hlt | rfl
        · omega
        · have hS0 : S = ∅ := Finset.card_eq_zero.mp hcard
          subst hS0
          have hA0 : A = 0 := by
            have := hmax_ge; simp [maxSum] at this; omega
          exact ⟨∅, rfl, by simp [hA0], by simp⟩
      | succ rem ih =>
        intro S hcard hle hrem
        by_cases hge : A ≤ S.sum (fun i => L[i.val])
        · exact ⟨S, hcard, hge, hle⟩
        · have hne : S ≠ Finset.univ.filter (fun i : Fin L.length => L.length - k ≤ i.val) := by
            intro heq; rw [heq, sum_finset_drop hk] at hge; exact hge hmax_ge
          rcases finset_exists_adj_step hk S hcard hne with ⟨i, hi, hi_in, hj_not⟩
          let j : Fin L.length := ⟨i.val + 1, hi⟩
          let S' := insert j (S.erase i)
          have hj_ne_i : j ≠ i := by intro h; have := congrArg Fin.val h; dsimp [j] at this; omega
          have hj_not_er : j ∉ S.erase i := fun h => hj_not (Finset.mem_of_mem_erase h)
          have hcard' : S'.card = k := by
            rw [Finset.card_insert_of_notMem hj_not_er, Finset.card_erase_of_mem hi_in, hcard]
            have : 0 < k := by rw [← hcard]; exact Finset.card_pos.mpr ⟨i, hi_in⟩
            omega
          have hsum_er : (S.erase i).sum (fun x => L[x.val]) + L[i.val] = S.sum (fun x => L[x.val]) :=
            Finset.sum_erase_add S (fun x => L[x.val]) hi_in
          have hsum' : S'.sum (fun x => L[x.val]) = (S.erase i).sum (fun x => L[x.val]) + L[i.val + 1] := by
            rw [Finset.sum_insert hj_not_er]; dsimp [j]; omega
          have hgap_ij : L[i.val + 1] ≤ L[i.val] + G := hgap i.val hi
          have hle' : S'.sum (fun x => L[x.val]) ≤ B := by omega
          have hidx_er : (S.erase i).sum (fun x => x.val) + i.val = S.sum (fun x => x.val) :=
            Finset.sum_erase_add S (fun x => x.val) hi_in
          have hidx' : S'.sum (fun x => x.val) = S.sum (fun x => x.val) + 1 := by
            rw [Finset.sum_insert hj_not_er]; dsimp [j]; omega
          have hlt_tot : S.sum (fun x => x.val) < k * L.length := by
            have : S.sum (fun x => x.val) < S.sum (fun _ => L.length) :=
              Finset.sum_lt_sum_of_nonempty ⟨i, hi_in⟩ (fun x _ => x.isLt)
            simpa [hcard] using this
          exact ih S' hcard' hle' (by omega)
    let S0 := Finset.univ.filter (fun i : Fin L.length => i.val < k)
    rcases hwalk (k * L.length) S0 (finset_card_take hk) (by rw [sum_finset_take hk]; exact hmin_le) (by omega)
      with ⟨T, hTcard, hTge, hTle⟩
    rcases multiset_split_of_finset (L := L) T with ⟨s₁, s₂, hsp, hcard, hsum⟩
    exact ⟨s₁, s₂, hsp, by rw [hcard, hTcard], by rw [hsum]; exact hTge, by rw [hsum]; exact hTle⟩

private lemma minSum_add_maxSum_compl (L : List ℕ) {k : ℕ} (hk : k ≤ L.length) :
    minSum L k + maxSum L (L.length - k) = L.sum := by
  rw [minSum, maxSum, show L.length - (L.length - k) = k by omega,
    ← List.sum_append, List.take_append_drop]

private lemma exists_max_below {P : ℕ → Prop} [DecidablePred P] {a b : ℕ}
    (hab : a ≤ b) (ha : P a) :
    ∃ k, a ≤ k ∧ k ≤ b ∧ P k ∧ (k < b → ¬ P (k + 1)) := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; exact ⟨0, le_rfl, le_rfl, ha, by omega⟩
  | succ b ih =>
    by_cases hPb : P (b + 1)
    · exact ⟨b + 1, hab, le_rfl, hPb, by omega⟩
    · by_cases heq : a = b + 1
      · subst heq; exact absurd ha hPb
      · rcases ih (by omega) with ⟨k, hak, hkb, hPk, hnext⟩
        refine ⟨k, hak, by omega, hPk, fun hlt => ?_⟩
        by_cases hkb' : k = b
        · subst hkb'; exact hPb
        · exact hnext (by omega)

private lemma minSum_le_submultiset_sum {M A : Multiset ℕ} {k : ℕ}
    (hA_le : A ≤ M) (hA_card : A.card = k) (hk_pos : 1 ≤ k) :
    minSum (M.sort (· ≤ ·)) k ≤ A.sum := by
  rcases Multiset.le_iff_exists_add.mp hA_le with ⟨B, hM_eq⟩
  set SL := M.sort (· ≤ ·)
  have hSL_len : SL.length = M.card := Multiset.length_sort _
  have hSL_sort : SL.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hk_le : k ≤ SL.length := by
    rw [hSL_len, hM_eq, Multiset.card_add, hA_card]; omega
  have hkm1 : k - 1 < SL.length := by omega
  set t := SL[k - 1]'hkm1
  have htake_le : ∀ x ∈ SL.take k, x ≤ t := by
    intro x hx
    rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
    rw [List.getElem_take]
    exact list_getElem_mono_of_pairwise hSL_sort (by simp at hi; omega) hkm1
  have hdrop_ge : ∀ x ∈ SL.drop k, t ≤ x := by
    intro x hx
    rcases List.getElem_of_mem hx with ⟨j, hj, rfl⟩
    rw [List.getElem_drop]
    exact list_getElem_mono_of_pairwise hSL_sort (by omega) (by simp at hj; omega)
  have htk_len : (SL.take k).length = k := by simp [hk_le]
  have htk_eq : ((SL.take k : Multiset ℕ).map (fun x => t - x)).sum + (SL.take k).sum = k * t := by
    have haux : ∀ l : List ℕ, (∀ x ∈ l, x ≤ t) →
        (l.map (fun x => t - x)).sum + l.sum = l.length * t := by
      intro l hl; induction l with
      | nil => simp
      | cons a r ih =>
        have ha := hl a (by simp)
        have ihr := ih (fun x hx => hl x (by simp [hx]))
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]; omega
    have h1 := haux (SL.take k) htake_le
    rw [htk_len] at h1
    simpa [Multiset.map_coe, Multiset.sum_coe] using h1
  have hdr_zero : ((SL.drop k : Multiset ℕ).map (fun x => t - x)).sum = 0 := by
    rw [Multiset.map_coe, Multiset.sum_coe]
    have haux : ∀ l : List ℕ, (∀ x ∈ l, t ≤ x) → (l.map (fun x => t - x)).sum = 0 := by
      intro l hl; induction l with
      | nil => simp
      | cons a r ih =>
        have ha := hl a (by simp)
        simp only [List.map_cons, List.sum_cons, Nat.sub_eq_zero_of_le ha, zero_add]
        exact ih (fun x hx => hl x (by simp [hx]))
    exact haux (SL.drop k) hdrop_ge
  have hall_map : ((SL.take k : Multiset ℕ).map (fun x => t - x)).sum =
      (A.map (fun x => t - x)).sum + (B.map (fun x => t - x)).sum := by
    have h1 : (SL : Multiset ℕ) = (SL.take k : Multiset ℕ) + (SL.drop k : Multiset ℕ) := by
      rw [Multiset.coe_add, List.take_append_drop]
    have h2 := congrArg (fun m => (m.map (fun x => t - x)).sum) h1
    rw [M.sort_eq (· ≤ ·), hM_eq, Multiset.map_add, Multiset.sum_add,
      Multiset.map_add, Multiset.sum_add, hdr_zero, add_zero] at h2
    exact h2.symm
  have hA_ge : A.card * t ≤ (A.map (fun x => t - x)).sum + A.sum := by
    clear hA_le hA_card hM_eq htk_eq hdr_zero hall_map
    induction A using Multiset.induction with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.succ_mul]; omega
  rw [hA_card] at hA_ge
  simp only [minSum]; omega

private lemma maxSum_succ_le_add_max {L : List ℕ} {k w : ℕ} (hk : k < L.length)
    (hle : ∀ x ∈ L, x ≤ w) : maxSum L (k + 1) ≤ maxSum L k + w := by
  have h1 := minSum_add_maxSum_compl L (by omega : L.length - (k + 1) ≤ L.length)
  have h2 := minSum_add_maxSum_compl L (by omega : L.length - k ≤ L.length)
  rw [Nat.sub_sub_self (by omega : k + 1 ≤ L.length)] at h1
  rw [Nat.sub_sub_self (by omega : k ≤ L.length)] at h2
  let i := L.length - (k + 1)
  change minSum L i + maxSum L (k + 1) = L.sum at h1
  have hi : i < L.length := by omega
  have htake : minSum L (i + 1) = minSum L i + L[i]'hi := by
    simp only [minSum, List.take_succ_eq_append_getElem hi, List.sum_append, List.sum_singleton]
  have hlen_eq : L.length - k = i + 1 := by omega
  have hLi : L[i]'hi ≤ w := hle L[i] (List.getElem_mem hi)
  rw [hlen_eq, htake] at h2; omega

private lemma list_split_take_drop (L : List ℕ) (k : ℕ) (hk : k ≤ L.length) :
    ((L.take k : List ℕ) : Multiset ℕ) + ((L.drop k : List ℕ) : Multiset ℕ) = (L : Multiset ℕ) ∧
    ((L.take k : List ℕ) : Multiset ℕ).card = k ∧
    ((L.take k : List ℕ) : Multiset ℕ).sum = minSum L k := by
  refine ⟨by rw [Multiset.coe_add, List.take_append_drop], ?_, ?_⟩
  · simp [List.length_take, Nat.min_eq_left hk]
  · simp [minSum]

private lemma multiset_split_maxSum (M : Multiset ℕ) (k : ℕ) (hk : k ≤ M.card) :
    ∃ M1 M2 : Multiset ℕ, M = M1 + M2 ∧ M1.card = k ∧ M1.sum = maxSum (M.sort (· ≤ ·)) k ∧
      M2.sum = minSum (M.sort (· ≤ ·)) (M.card - k) ∧
      (M2 : Multiset ℕ) = ((M.sort (· ≤ ·)).take (M.card - k) : List ℕ) := by
  set L := M.sort (· ≤ ·)
  have hlen : L.length = M.card := Multiset.length_sort (· ≤ ·)
  have hcoe : (L : Multiset ℕ) = M := Multiset.sort_eq M (· ≤ ·)
  refine ⟨((L.drop (L.length - k) : List ℕ) : Multiset ℕ),
    ((L.take (L.length - k) : List ℕ) : Multiset ℕ), ?_, ?_, ?_, ?_, ?_⟩
  · rw [add_comm, Multiset.coe_add, List.take_append_drop, hcoe]
  · simp [List.length_drop]; omega
  · simp [maxSum]
  · simp [minSum, hlen]
  · simp [hlen]

private lemma multiset_split_minSum (M : Multiset ℕ) (k : ℕ) (hk : k ≤ M.card) :
    ∃ M1 M2 : Multiset ℕ, M = M1 + M2 ∧ M1.card = k ∧ M1.sum = minSum (M.sort (· ≤ ·)) k ∧
      M2.sum = maxSum (M.sort (· ≤ ·)) (M.card - k) ∧
      (M1 : Multiset ℕ) = ((M.sort (· ≤ ·)).take k : List ℕ) := by
  set L := M.sort (· ≤ ·)
  have hlen : L.length = M.card := Multiset.length_sort (· ≤ ·)
  have hcoe : (L : Multiset ℕ) = M := Multiset.sort_eq M (· ≤ ·)
  refine ⟨((L.take k : List ℕ) : Multiset ℕ),
    ((L.drop k : List ℕ) : Multiset ℕ), ?_, ?_, ?_, ?_, ?_⟩
  · rw [Multiset.coe_add, List.take_append_drop, hcoe]
  · simp [List.length_take]; omega
  · simp [minSum]
  · simp only [maxSum, hlen]; rw [show M.card - (M.card - k) = k by omega]; simp
  · rfl

private lemma minSum_succ_le_head_add_maxSum {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    {k : ℕ} (hk : k < L.length) :
    minSum L (k + 1) ≤ L[0]'(by omega) + maxSum L k := by
  have h1 : minSum L (k + 1) = L[0]'(by omega) + (L.tail.take k).sum := by
    cases L with
    | nil => simp at hk
    | cons a t => simp [minSum, List.take_succ_cons, List.sum_cons]
  rw [h1]
  have h2 : (L.tail.take k).sum ≤ (L.drop (L.length - k)).sum := by
    have hlen1 : (L.tail.take k).length = k := by simp; omega
    have hlen2 : (L.drop (L.length - k)).length = k := by simp; omega
    have hpw : ∀ (A B : List ℕ) (_hlen : A.length = B.length),
        (∀ (i : ℕ) (hi : i < A.length), A[i] ≤ B[i]'(by omega)) → A.sum ≤ B.sum := by
      intro A
      induction A with
      | nil => intro B hlen _; cases B <;> simp_all
      | cons x xs ih =>
        intro B hlen hle
        cases B with
        | nil => simp at hlen
        | cons y ys =>
          simp only [List.sum_cons]
          have h0 : x ≤ y := hle 0 (by simp)
          have htail : xs.sum ≤ ys.sum := ih ys (by simpa using hlen) (fun i hi => by
            have := hle (i + 1) (by simp; omega); simpa using this)
          omega
    apply hpw _ _ (by omega)
    intro i hi
    have hi_k : i < k := by omega
    have hlt1 : i + 1 < L.length := by omega
    have hlt2 : L.length - k + i < L.length := by omega
    have hget1 : (L.tail.take k)[i] = L[i + 1]'hlt1 := by
      rw [List.getElem_take, List.getElem_tail]
    have hget2 : (L.drop (L.length - k))[i]'(by omega) = L[L.length - k + i]'hlt2 := by
      rw [List.getElem_drop]
    rw [hget1, hget2]
    have hle_idx : i + 1 ≤ L.length - k + i := by omega
    rcases eq_or_lt_of_le hle_idx with heq | hlt_idx
    · simp only [heq]; exact le_rfl
    · exact List.pairwise_iff_getElem.mp hsort (i + 1) (L.length - k + i) hlt1 hlt2 hlt_idx
  unfold maxSum; omega

private lemma minSum_le_submultiset_sum0 {M S : Multiset ℕ} {k : ℕ}
    (hle : S ≤ M) (hcard : S.card = k) :
    minSum (M.sort (· ≤ ·)) k ≤ S.sum := by
  by_cases hk0 : k = 0
  · subst hk0; simp [minSum]
  · exact minSum_le_submultiset_sum hle hcard (by omega)

private lemma submultiset_sum_le_maxSum {M S : Multiset ℕ} {k : ℕ}
    (hle : S ≤ M) (hcard : S.card = k) :
    S.sum ≤ maxSum (M.sort (· ≤ ·)) k := by
  have hk_le : k ≤ M.card := hcard ▸ Multiset.card_le_card hle
  set L := M.sort (· ≤ ·)
  have hlen : L.length = M.card := Multiset.length_sort (· ≤ ·)
  have hcoe : (L : Multiset ℕ) = M := Multiset.sort_eq M (· ≤ ·)
  have hMR : S + (M - S) = M := by rw [add_comm]; exact Multiset.sub_add_cancel hle
  have hR_card : (M - S).card = M.card - k := by
    have := congrArg Multiset.card hMR; rw [Multiset.card_add, hcard] at this; omega
  have hmin_R : minSum L (M.card - k) ≤ (M - S).sum :=
    minSum_le_submultiset_sum0 (Multiset.sub_le_self M S) hR_card
  have hcomp := minSum_add_maxSum_compl L (k := M.card - k) (by omega)
  rw [hlen, show M.card - (M.card - k) = k by omega] at hcomp
  have hLs : L.sum = M.sum := by rw [← Multiset.sum_coe, hcoe]
  have hMs : S.sum + (M - S).sum = M.sum := by
    have := congrArg Multiset.sum hMR; rwa [Multiset.sum_add] at this
  omega

private lemma multiset_sum_ge_mul_card_comm {m : Multiset ℕ} {k : ℕ} (h : ∀ x ∈ m, k ≤ x) :
    k * m.card ≤ m.sum := by
  simpa [mul_comm] using multiset_sum_ge_mul_card h

private lemma multiset_sum_le_mul_card {m : Multiset ℕ} {k : ℕ} (h : ∀ x ∈ m, x ≤ k) :
    m.sum ≤ m.card * k := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    have ht := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    simp only [Multiset.sum_cons, Multiset.card_cons, Nat.add_mul, one_mul]
    clear * - ha ht; omega

private noncomputable def orbSet {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    Finset α := by
  classical
  exact Finset.univ.filter (fun x => p.SameCycle a x)

private noncomputable def oL {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) : ℕ :=
  (orbSet p a).card

private lemma mem_orbSet {α : Type*} [Fintype α] [DecidableEq α] {p : Perm α} {a x : α} :
    x ∈ orbSet p a ↔ p.SameCycle a x := by
  classical
  simp [orbSet]

private lemma self_mem_orbSet {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    a ∈ orbSet p a :=
  mem_orbSet.mpr (SameCycle.refl p a)

private lemma orbSet_eq_of_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a b : α} (h : p.SameCycle a b) : orbSet p a = orbSet p b := by
  ext x
  simp only [mem_orbSet]
  exact ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩

private lemma orbSet_disjoint {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a b : α} (h : ¬ p.SameCycle a b) : Disjoint (orbSet p a) (orbSet p b) := by
  rw [Finset.disjoint_left]
  intro x ha hb
  exact h ((mem_orbSet.mp ha).trans (mem_orbSet.mp hb).symm)

private lemma orbSet_eq_singleton {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a : α} (h : p a = a) : orbSet p a = {a} := by
  ext x
  simp only [mem_orbSet, Finset.mem_singleton]
  exact ⟨fun hx => (hx.eq_of_left h).symm, fun hx => hx ▸ SameCycle.refl p a⟩

private lemma orbSet_eq_support_cycleOf {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a : α} (h : p a ≠ a) : orbSet p a = (p.cycleOf a).support := by
  classical
  ext x
  rw [mem_orbSet, mem_support_cycleOf_iff]
  exact ⟨fun hx => ⟨hx, mem_support.mpr h⟩, fun ⟨hx, _⟩ => hx⟩

private lemma oL_pos {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    0 < oL p a :=
  Finset.card_pos.mpr ⟨a, self_mem_orbSet p a⟩

private lemma oL_eq_one_iff {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    oL p a = 1 ↔ p a = a := by
  classical
  constructor
  · intro h1
    by_contra hne
    have hcyc : (p.cycleOf a).IsCycle := isCycle_cycleOf p hne
    have h2 : 2 ≤ (p.cycleOf a).support.card := hcyc.two_le_card_support
    rw [← orbSet_eq_support_cycleOf hne] at h2
    change 2 ≤ oL p a at h2
    omega
  · intro h
    simp [oL, orbSet_eq_singleton h]

private lemma oL_eq_card_cycleOf {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a : α} (h : p a ≠ a) : oL p a = (p.cycleOf a).support.card := by
  simp [oL, orbSet_eq_support_cycleOf h]

private lemma oL_of_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a b : α} (h : p.SameCycle a b) : oL p a = oL p b := by
  simp [oL, orbSet_eq_of_sameCycle h]

private lemma oL_inv {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    oL p⁻¹ a = oL p a := by
  have horb : orbSet p⁻¹ a = orbSet p a := by
    ext x
    simp only [mem_orbSet]
    exact ⟨fun ⟨k, hk⟩ => ⟨-k, by simpa [zpow_neg] using hk⟩,
      fun ⟨k, hk⟩ => ⟨-k, by simpa [zpow_neg] using hk⟩⟩
  simp [oL, horb]

private lemma cycleType_sum_le {d : ℕ} (p : Perm (Fin d)) : p.cycleType.sum ≤ d := by
  rw [sum_cycleType]
  simpa using Finset.card_le_univ p.support

private lemma perm_apply_inv {α : Type*} (p : Perm α) (x : α) : p (p⁻¹ x) = x :=
  p.apply_symm_apply x

private lemma perm_inv_apply {α : Type*} (p : Perm α) (x : α) : p⁻¹ (p x) = x :=
  p.symm_apply_apply x

private lemma sameCycle_of_nat_pow {α : Type*} {p : Perm α} {a b : α} {k : ℕ}
    (hk : (p ^ k) a = b) : p.SameCycle a b :=
  ⟨(k : ℤ), by simpa [zpow_natCast] using hk⟩

private lemma sameCycle_inv_iff {α : Type*} (p : Perm α) (a b : α) :
    p⁻¹.SameCycle a b ↔ p.SameCycle a b :=
  ⟨fun ⟨k, hk⟩ => ⟨-k, by simpa [zpow_neg] using hk⟩,
   fun ⟨k, hk⟩ => ⟨-k, by simpa [zpow_neg] using hk⟩⟩

private lemma sameCycle_swap_mul {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    ∀ x : α, (swap a b * p).SameCycle a x ↔ p.SameCycle a x ∨ p.SameCycle b x := by
  classical
  let q : Perm α := swap a b * p
  have hstep : ∀ u : α, ∀ n : ℕ, (∀ k < n, (p ^ k) u ≠ p⁻¹ a ∧ (p ^ k) u ≠ p⁻¹ b) →
      (q ^ n) u = (p ^ n) u := by
    intro u n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hr
      have ihn : (q ^ n) u = (p ^ n) u := ih (fun k hk => hr k (Nat.lt_succ_of_lt hk))
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ihn]
      have hna : p ((p ^ n) u) ≠ a := by
        intro h
        have := congrArg (fun z => p⁻¹ z) h
        rw [perm_inv_apply p] at this
        exact (hr n (Nat.lt_succ_self n)).1 this
      have hnb : p ((p ^ n) u) ≠ b := by
        intro h
        have := congrArg (fun z => p⁻¹ z) h
        rw [perm_inv_apply p] at this
        exact (hr n (Nat.lt_succ_self n)).2 this
      change swap a b (p ((p ^ n) u)) = p ((p ^ n) u)
      exact swap_apply_of_ne_of_ne hna hnb
  have hqa : ∀ y, p.SameCycle a y → q.SameCycle a y := by
    intro y hy
    obtain ⟨m, hm⟩ := hy.exists_nat_pow_eq
    have hex : ∃ n : ℕ, (p ^ n) a = y := ⟨m, hm⟩
    let n := Nat.find hex
    have hn : (p ^ n) a = y := Nat.find_spec hex
    have hr : ∀ k < n, (p ^ k) a ≠ p⁻¹ a ∧ (p ^ k) a ≠ p⁻¹ b := by
      intro k hk
      refine ⟨?_, ?_⟩
      · intro h
        have h1 : (p ^ (k + 1)) a = a := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
        have hlt : n - (k + 1) < n := by omega
        have h2 : (p ^ (n - (k + 1))) a = y := by
          have h3 : (p ^ (n - (k + 1))) ((p ^ (k + 1)) a) = (p ^ n) a := by
            rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
          rw [h1, hn] at h3
          exact h3
        exact Nat.find_min hex hlt h2
      · intro h
        apply hab
        have h1 : (p ^ (k + 1)) a = b := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
        exact sameCycle_of_nat_pow h1
    exact sameCycle_of_nat_pow (by rw [hstep a n hr, hn])
  have hqab : q.SameCycle a b := by
    have hp : p.SameCycle a (p⁻¹ a) := ⟨-1, by simp⟩
    have h1 : q.SameCycle a (p⁻¹ a) := hqa (p⁻¹ a) hp
    have h2 : q (p⁻¹ a) = b := by
      change swap a b (p (p⁻¹ a)) = b
      rw [perm_apply_inv p, swap_apply_left]
    exact h1.trans ⟨1, by simpa using h2⟩
  have hqb : ∀ y, p.SameCycle b y → q.SameCycle b y := by
    intro y hy
    obtain ⟨m, hm⟩ := hy.exists_nat_pow_eq
    have hex : ∃ n : ℕ, (p ^ n) b = y := ⟨m, hm⟩
    let n := Nat.find hex
    have hn : (p ^ n) b = y := Nat.find_spec hex
    have hr : ∀ k < n, (p ^ k) b ≠ p⁻¹ a ∧ (p ^ k) b ≠ p⁻¹ b := by
      intro k hk
      refine ⟨?_, ?_⟩
      · intro h
        apply hab
        have h1 : (p ^ (k + 1)) b = a := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
        exact (sameCycle_of_nat_pow h1).symm
      · intro h
        have h1 : (p ^ (k + 1)) b = b := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
        have hlt : n - (k + 1) < n := by omega
        have h2 : (p ^ (n - (k + 1))) b = y := by
          have h3 : (p ^ (n - (k + 1))) ((p ^ (k + 1)) b) = (p ^ n) b := by
            rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
          rw [h1, hn] at h3
          exact h3
        exact Nat.find_min hex hlt h2
    exact sameCycle_of_nat_pow (by rw [hstep b n hr, hn])
  have hclosed : ∀ u, (p.SameCycle a u ∨ p.SameCycle b u) →
      (p.SameCycle a (q u) ∨ p.SameCycle b (q u)) := by
    intro u hu
    change p.SameCycle a (swap a b (p u)) ∨ p.SameCycle b (swap a b (p u))
    by_cases h1 : p u = a
    · rw [h1, swap_apply_left]; exact Or.inr (SameCycle.refl p b)
    · by_cases h2 : p u = b
      · rw [h2, swap_apply_right]; exact Or.inl (SameCycle.refl p a)
      · rw [swap_apply_of_ne_of_ne h1 h2]
        rcases hu with ha | hb
        · exact Or.inl (sameCycle_apply_right.mpr ha)
        · exact Or.inr (sameCycle_apply_right.mpr hb)
  have hpow : ∀ n : ℕ, p.SameCycle a ((q ^ n) a) ∨ p.SameCycle b ((q ^ n) a) := by
    intro n
    induction n with
    | zero => exact Or.inl (SameCycle.refl p a)
    | succ n ih => rw [pow_succ', Perm.mul_apply]; exact hclosed _ ih
  intro x
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := hx.exists_nat_pow_eq
    rw [← hn]
    exact hpow n
  · intro hx
    rcases hx with ha | hb
    · exact hqa x ha
    · exact hqab.trans (hqb x hb)

private lemma sameCycle_swap_mul_other {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b x y : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
    (swap a b * p).SameCycle x y ↔ p.SameCycle x y := by
  have hfix : ∀ z, p.SameCycle x z → (swap a b * p) z = p z := by
    intro z hz
    change swap a b (p z) = p z
    apply swap_apply_of_ne_of_ne
    · intro h; exact ha (h ▸ sameCycle_apply_right.mpr hz).symm
    · intro h; exact hb (h ▸ sameCycle_apply_right.mpr hz).symm
  have hpow : ∀ k : ℕ, ((swap a b * p) ^ k) x = (p ^ k) x := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih]
      exact hfix _ (sameCycle_of_nat_pow rfl)
  constructor
  · intro hq
    obtain ⟨n, hn⟩ := hq.exists_nat_pow_eq
    rw [hpow n] at hn
    exact sameCycle_of_nat_pow hn
  · intro hp
    obtain ⟨n, hn⟩ := hp.exists_nat_pow_eq
    exact sameCycle_of_nat_pow (by rw [hpow n, hn])

private lemma sameCycle_mul_swap {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    ∀ x : α, (p * swap a b).SameCycle a x ↔ p.SameCycle a x ∨ p.SameCycle b x := by
  intro x
  have hconj : p * swap a b = p * (swap a b * p) * p⁻¹ := by group
  rw [hconj]
  have h1 : (p * (swap a b * p) * p⁻¹).SameCycle a x ↔
      (swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x) := by
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have := congrArg (fun z => p⁻¹ z) hk
      rw [conj_zpow] at this
      simpa using this
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [conj_zpow]
      change p (((swap a b * p) ^ k) (p⁻¹ a)) = x
      rw [hk, perm_apply_inv p]
  rw [h1]
  have hpa : (swap a b * p).SameCycle a (p⁻¹ a) :=
    (sameCycle_swap_mul p hab (p⁻¹ a)).mpr (Or.inl ⟨-1, by simp⟩)
  have h2 : (swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x) ↔ (swap a b * p).SameCycle a (p⁻¹ x) :=
    ⟨fun h => hpa.trans h, fun h => hpa.symm.trans h⟩
  rw [h2, sameCycle_swap_mul p hab (p⁻¹ x)]
  simp [sameCycle_symm_apply_right]

private lemma sameCycle_mul_swap_other {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b x y : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
    (p * swap a b).SameCycle x y ↔ p.SameCycle x y := by
  have hconj : p * swap a b = p * (swap a b * p) * p⁻¹ := by group
  rw [hconj]
  have h1 : (p * (swap a b * p) * p⁻¹).SameCycle x y ↔
      (swap a b * p).SameCycle (p⁻¹ x) (p⁻¹ y) := by
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have := congrArg (fun z => p⁻¹ z) hk
      rw [conj_zpow] at this
      simpa using this
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [conj_zpow]
      change p (((swap a b * p) ^ k) (p⁻¹ x)) = y
      rw [hk, perm_apply_inv p]
  rw [h1]
  have ha' : ¬ p.SameCycle a (p⁻¹ x) := fun h => ha (sameCycle_symm_apply_right.mp h)
  have hb' : ¬ p.SameCycle b (p⁻¹ x) := fun h => hb (sameCycle_symm_apply_right.mp h)
  rw [sameCycle_swap_mul_other p ha' hb']
  exact ⟨fun h => by
      have := sameCycle_apply_left.mpr (sameCycle_apply_right.mpr h)
      simpa using this,
    fun h => sameCycle_symm_apply_left.mpr (sameCycle_symm_apply_right.mpr h)⟩

private lemma oL_swap_mul_left {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    oL (swap a b * p) a = oL p a + oL p b := by
  have horb : orbSet (swap a b * p) a = orbSet p a ∪ orbSet p b := by
    ext x
    simp only [mem_orbSet, Finset.mem_union]
    exact sameCycle_swap_mul p hab x
  simp only [oL, horb, Finset.card_union_of_disjoint (orbSet_disjoint hab)]

private lemma oL_mul_swap_left {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    oL (p * swap a b) a = oL p a + oL p b := by
  have horb : orbSet (p * swap a b) a = orbSet p a ∪ orbSet p b := by
    ext x
    simp only [mem_orbSet, Finset.mem_union]
    exact sameCycle_mul_swap p hab x
  simp only [oL, horb, Finset.card_union_of_disjoint (orbSet_disjoint hab)]

private lemma oL_swap_mul_other {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
    oL (swap a b * p) x = oL p x := by
  have horb : orbSet (swap a b * p) x = orbSet p x := by
    ext y
    simp only [mem_orbSet]
    exact sameCycle_swap_mul_other p ha hb
  simp [oL, horb]

private lemma oL_mul_swap_other {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
    oL (p * swap a b) x = oL p x := by
  have horb : orbSet (p * swap a b) x = orbSet p x := by
    ext y
    simp only [mem_orbSet]
    exact sameCycle_mul_swap_other p ha hb
  simp [oL, horb]

private def ext0 {m : ℕ} (p : Perm (Fin m)) : Perm (Fin (m + 1)) where
  toFun := Fin.cases 0 (fun i => (p i).succ)
  invFun := Fin.cases 0 (fun i => (p⁻¹ i).succ)
  left_inv := Fin.cases rfl (fun i => by simp)
  right_inv := Fin.cases rfl (fun i => by simp)

private lemma ext0_zero {m : ℕ} (p : Perm (Fin m)) : ext0 p 0 = 0 := rfl

private lemma ext0_succ {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
    ext0 p i.succ = (p i).succ := rfl

private lemma ext0_one {m : ℕ} : ext0 (1 : Perm (Fin m)) = 1 := by
  ext x; exact Fin.cases rfl (fun _ => rfl) x

private lemma ext0_mul {m : ℕ} (p q : Perm (Fin m)) : ext0 (p * q) = ext0 p * ext0 q := by
  ext x; exact Fin.cases rfl (fun _ => rfl) x

private lemma ext0_pow {m : ℕ} (p : Perm (Fin m)) (k : ℕ) :
    ext0 (p ^ k) = (ext0 p) ^ k := by
  induction k with
  | zero => exact ext0_one
  | succ k ih => rw [pow_succ, pow_succ, ext0_mul, ih]

private lemma ext0_sameCycle_succ {m : ℕ} (p : Perm (Fin m)) (i j : Fin m) :
    (ext0 p).SameCycle i.succ j.succ ↔ p.SameCycle i j := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    rw [← ext0_pow, ext0_succ] at hk
    exact sameCycle_of_nat_pow (Fin.succ_injective _ hk)
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    exact sameCycle_of_nat_pow (by rw [← ext0_pow, ext0_succ, hk])

private lemma ext0_not_sameCycle_zero {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
    ¬ (ext0 p).SameCycle i.succ 0 := by
  intro h
  have := h.symm.eq_of_left (ext0_zero p)
  exact Fin.succ_ne_zero i this.symm

private lemma ext0_sameCycle_iff {m : ℕ} (p : Perm (Fin m)) (a b : Fin m) :
    (ext0 p).SameCycle a.succ b.succ ↔ p.SameCycle a b := by
  have hinv : (ext0 p)⁻¹ = ext0 p⁻¹ := by
    apply Equiv.ext; intro v
    refine Fin.cases ?_ (fun i => ?_) v
    · rw [Perm.inv_eq_iff_eq]; simp [ext0_zero]
    · rw [Perm.inv_eq_iff_eq]; simp [ext0_succ]
  have hpow : ∀ n : ℤ, (ext0 p ^ n) a.succ = ((p ^ n) a).succ := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply, ih,
        ext0_succ, zpow_add, zpow_one, Perm.mul_apply]
    | pred n ih =>
      rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, ih,
        hinv, ext0_succ, zpow_add, zpow_neg_one, Perm.mul_apply]
  constructor
  · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩; rw [hpow] at hk; exact Fin.succ_injective _ hk
  · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩; rw [hpow, hk]

private lemma ext0_oL_zero {m : ℕ} (p : Perm (Fin m)) : oL (ext0 p) 0 = 1 :=
  (oL_eq_one_iff (ext0 p) 0).mpr (ext0_zero p)

private lemma ext0_oL_succ {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
    oL (ext0 p) i.succ = oL p i := by
  have hbij : orbSet (ext0 p) i.succ = (orbSet p i).image Fin.succ := by
    ext x
    refine Fin.cases ?_ (fun j => ?_) x
    · simp [mem_orbSet, ext0_not_sameCycle_zero]
    · simp only [mem_orbSet, Finset.mem_image, ext0_sameCycle_succ, Fin.succ_inj]
      exact ⟨fun h => ⟨j, h, rfl⟩, fun ⟨k, hk, hkj⟩ => hkj ▸ hk⟩
  simp only [oL, hbij, Finset.card_image_of_injective _ (Fin.succ_injective m)]

private lemma ext0_cycleType {m : ℕ} (p : Perm (Fin m)) :
    (ext0 p).cycleType = p.cycleType := by
  let f : Fin m ≃ {x : Fin (m + 1) // x ≠ 0} :=
    { toFun := fun i => ⟨i.succ, Fin.succ_ne_zero i⟩
      invFun := fun x => x.1.pred x.2
      left_inv := fun i => Fin.pred_succ i
      right_inv := fun x => Subtype.ext (Fin.succ_pred x.1 x.2) }
  have h : ext0 p = p.extendDomain f := by
    apply Equiv.ext
    intro x
    refine Fin.cases ?_ (fun i => ?_) x
    · rw [ext0_zero]
      symm
      exact Equiv.Perm.extendDomain_apply_not_subtype p f (b := (0 : Fin (m + 1))) (by simp)
    · rw [ext0_succ]
      symm
      exact Equiv.Perm.extendDomain_apply_image p f i
  rw [h, Equiv.Perm.cycleType_extendDomain f]

private lemma sameCycle_mul_swap_zero_iff {m : ℕ} (p : Perm (Fin m)) (u a b : Fin m) :
    (ext0 p * swap u.succ (0 : Fin (m + 1))).SameCycle a.succ b.succ ↔ p.SameCycle a b := by
  let t : Perm (Fin (m + 1)) := swap u.succ 0
  let q : Perm (Fin (m + 1)) := ext0 p * t
  have hq0 : q 0 = (p u).succ := by simp [q, t, ext0_succ]
  have hqu : q u.succ = 0 := by simp [q, t, ext0_zero]
  have hqne : ∀ i : Fin m, i ≠ u → q i.succ = (p i).succ := by
    intro i hi
    have hne : i.succ ≠ u.succ := fun h => hi (Fin.succ_injective _ h)
    simp [q, t, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero i), ext0_succ]
  have hstep : ∀ i : Fin m, q.SameCycle i.succ (p i).succ := by
    intro i
    by_cases hi : i = u
    · rw [hi]
      refine ⟨(2 : ℕ), ?_⟩
      rw [zpow_natCast, sq, Perm.mul_apply, hqu, hq0]
    · exact ⟨1, by simp [hqne i hi]⟩
  constructor
  · intro h
    by_contra hne
    have hinv : ∀ v : Fin (m + 1),
        (v = 0 → p.SameCycle a u) →
        (∀ i : Fin m, v = i.succ → p.SameCycle a i) →
        (q v = 0 → p.SameCycle a u) ∧ (∀ j : Fin m, q v = j.succ → p.SameCycle a j) := by
      intro v
      refine Fin.cases ?_ (fun i => ?_) v
      · intro h0 _
        have hau : p.SameCycle a u := h0 rfl
        rw [hq0]
        exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
          fun j hj => by rw [← Fin.succ_injective _ hj]; exact hau.trans ⟨1, rfl⟩⟩
      · intro _ hs
        have hai : p.SameCycle a i := hs i rfl
        by_cases hi : i = u
        · rw [hi, hqu]
          exact ⟨fun _ => hi ▸ hai, fun j hj => absurd hj.symm (Fin.succ_ne_zero j)⟩
        · rw [hqne i hi]
          exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
            fun j hj => by rw [← Fin.succ_injective _ hj]; exact hai.trans ⟨1, rfl⟩⟩
    have hinv_back : ∀ v : Fin (m + 1),
        (v = 0 → p.SameCycle a u) →
        (∀ i : Fin m, v = i.succ → p.SameCycle a i) →
        (q⁻¹ v = 0 → p.SameCycle a u) ∧ (∀ j : Fin m, q⁻¹ v = j.succ → p.SameCycle a j) := by
      have hqinv0 : q⁻¹ 0 = u.succ := by rw [Perm.inv_eq_iff_eq]; exact hqu.symm
      have hqinvpu : q⁻¹ (p u).succ = 0 := by rw [Perm.inv_eq_iff_eq]; exact hq0.symm
      intro v
      refine Fin.cases ?_ (fun i => ?_) v
      · intro h0 _
        rw [hqinv0]
        exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
          fun j hj => by rw [← Fin.succ_injective _ hj]; exact h0 rfl⟩
      · intro _ hs
        have hai : p.SameCycle a i := hs i rfl
        by_cases hi : i = p u
        · subst hi; rw [hqinvpu]
          exact ⟨fun _ => hai.trans ⟨-1, by simp⟩, fun j hj => absurd hj.symm (Fin.succ_ne_zero j)⟩
        · have hne' : p⁻¹ i ≠ u := fun heq => hi (by rw [← heq]; simp)
          have hqinv : q⁻¹ i.succ = (p⁻¹ i).succ := by
            rw [Perm.inv_eq_iff_eq]; rw [hqne (p⁻¹ i) hne']; simp
          rw [hqinv]
          exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
            fun j hj => by rw [← Fin.succ_injective _ hj]; exact hai.trans ⟨-1, rfl⟩⟩
    rcases h with ⟨k, hk⟩
    have hpred : ∀ n : ℤ,
        ((q ^ n) a.succ = 0 → p.SameCycle a u) ∧
        (∀ j : Fin m, (q ^ n) a.succ = j.succ → p.SameCycle a j) := by
      intro n
      induction n using Int.induction_on with
      | zero =>
        simp only [zpow_zero, Perm.coe_one, id_eq]
        exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
          fun j hj => by rw [Fin.succ_injective _ hj]⟩
      | succ n ih =>
        rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply]
        exact hinv _ ih.1 ih.2
      | pred n ih =>
        rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply]
        exact hinv_back _ ih.1 ih.2
    exact hne ((hpred k).2 b hk)
  · rintro ⟨k, hk⟩
    have hpow : ∀ n : ℤ, q.SameCycle a.succ ((p ^ n) a).succ := by
      intro n
      induction n using Int.induction_on with
      | zero => simpa using SameCycle.refl q a.succ
      | succ n ih =>
        rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply]
        exact ih.trans (hstep ((p ^ (n : ℤ)) a))
      | pred n ih =>
        rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply]
        have hs := hstep (p⁻¹ ((p ^ (-(n : ℤ))) a))
        rw [perm_apply_inv] at hs
        exact ih.trans hs.symm
    have := hpow k
    rwa [hk] at this

private lemma sameCycle_swap_zero_mul_iff {m : ℕ} (p : Perm (Fin m)) (u a b : Fin m) :
    (swap u.succ (0 : Fin (m + 1)) * ext0 p).SameCycle a.succ b.succ ↔ p.SameCycle a b := by
  have hinv_eq : (swap u.succ (0 : Fin (m + 1)) * ext0 p)⁻¹ = ext0 p⁻¹ * swap u.succ 0 := by
    rw [mul_inv_rev, swap_inv]
    congr 1
  rw [← sameCycle_inv_iff, hinv_eq, sameCycle_mul_swap_zero_iff, sameCycle_inv_iff]

private def permSum {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) : Perm (Fin (d₁ + d₂)) :=
  finSumFinEquiv.permCongr (Equiv.Perm.sumCongr p₁ p₂)

private lemma permSum_inl {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (i : Fin d₁) :
    permSum p₁ p₂ (finSumFinEquiv (Sum.inl i)) = finSumFinEquiv (Sum.inl (p₁ i)) := by
  simp [permSum]

private lemma permSum_inr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (j : Fin d₂) :
    permSum p₁ p₂ (finSumFinEquiv (Sum.inr j)) = finSumFinEquiv (Sum.inr (p₂ j)) := by
  simp [permSum]

private lemma permSum_one {d₁ d₂ : ℕ} :
    permSum (1 : Perm (Fin d₁)) (1 : Perm (Fin d₂)) = 1 := by
  apply Equiv.ext; intro x
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
  cases s <;> simp [permSum]

private lemma permSum_mul {d₁ d₂ : ℕ} (p₁ q₁ : Perm (Fin d₁)) (p₂ q₂ : Perm (Fin d₂)) :
    permSum (p₁ * q₁) (p₂ * q₂) = permSum p₁ p₂ * permSum q₁ q₂ := by
  apply Equiv.ext; intro x
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
  cases s <;> simp [permSum]

private lemma permSum_inv {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
    (permSum p₁ p₂)⁻¹ = permSum p₁⁻¹ p₂⁻¹ :=
  (eq_inv_of_mul_eq_one_right (by rw [← permSum_mul, mul_inv_cancel, mul_inv_cancel, permSum_one])).symm

private lemma permSum_zpow_inl {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (k : ℤ) (i : Fin d₁) :
    (permSum p₁ p₂ ^ k) (finSumFinEquiv (Sum.inl i)) = finSumFinEquiv (Sum.inl ((p₁ ^ k) i)) := by
  induction k using Int.induction_on generalizing i with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, zpow_one, Perm.mul_apply, permSum_inl, ih, zpow_add, zpow_one, Perm.mul_apply]
  | pred n ih =>
    rw [show -(n : ℤ) - 1 = -(n : ℤ) + (-1) by ring, zpow_add, zpow_neg_one, Perm.mul_apply,
      permSum_inv, permSum_inl, ih, zpow_add, zpow_neg_one, Perm.mul_apply]

private lemma permSum_zpow_inr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (k : ℤ) (j : Fin d₂) :
    (permSum p₁ p₂ ^ k) (finSumFinEquiv (Sum.inr j)) = finSumFinEquiv (Sum.inr ((p₂ ^ k) j)) := by
  induction k using Int.induction_on generalizing j with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, zpow_one, Perm.mul_apply, permSum_inr, ih, zpow_add, zpow_one, Perm.mul_apply]
  | pred n ih =>
    rw [show -(n : ℤ) - 1 = -(n : ℤ) + (-1) by ring, zpow_add, zpow_neg_one, Perm.mul_apply,
      permSum_inv, permSum_inr, ih, zpow_add, zpow_neg_one, Perm.mul_apply]

private lemma permSum_sameCycle_inl {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (a b : Fin d₁) :
    (permSum p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔
      p₁.SameCycle a b := by
  constructor
  · rintro ⟨k, hk⟩
    rw [permSum_zpow_inl] at hk
    have := finSumFinEquiv.injective hk
    exact ⟨k, Sum.inl.inj this⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, permSum_zpow_inl p₁ p₂ k a⟩

private lemma permSum_sameCycle_inr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (a b : Fin d₂) :
    (permSum p₁ p₂).SameCycle (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr b)) ↔
      p₂.SameCycle a b := by
  constructor
  · rintro ⟨k, hk⟩
    rw [permSum_zpow_inr] at hk
    have := finSumFinEquiv.injective hk
    exact ⟨k, Sum.inr.inj this⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, permSum_zpow_inr p₁ p₂ k a⟩

private lemma permSum_not_sameCycle_lr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (a : Fin d₁) (b : Fin d₂) :
    ¬ (permSum p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inr b)) := by
  rintro ⟨k, hk⟩
  rw [permSum_zpow_inl] at hk
  have := finSumFinEquiv.injective hk
  exact Sum.inl_ne_inr this

private lemma permSum_oL_inl {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (a : Fin d₁) :
    oL (permSum p₁ p₂) (finSumFinEquiv (Sum.inl a)) = oL p₁ a := by
  classical
  have h : orbSet (permSum p₁ p₂) (finSumFinEquiv (Sum.inl a)) =
      (orbSet p₁ a).image (fun i => finSumFinEquiv (Sum.inl i)) := by
    ext x
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
    cases s with
    | inl i =>
      simp only [mem_orbSet, Finset.mem_image, permSum_sameCycle_inl]
      constructor
      · intro hi; exact ⟨i, hi, rfl⟩
      · rintro ⟨j, hj, hjeq⟩
        have := Sum.inl.inj (finSumFinEquiv.injective hjeq)
        exact this ▸ hj
    | inr j =>
      simp only [mem_orbSet, Finset.mem_image]
      constructor
      · intro hsc; exact absurd hsc (permSum_not_sameCycle_lr p₁ p₂ a j)
      · rintro ⟨_, _, heq⟩; exact absurd (finSumFinEquiv.injective heq) Sum.inl_ne_inr
  rw [oL, oL, h, Finset.card_image_of_injective]
  intro i j hij
  exact Sum.inl.inj (finSumFinEquiv.injective hij)

private lemma permSum_oL_inr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (b : Fin d₂) :
    oL (permSum p₁ p₂) (finSumFinEquiv (Sum.inr b)) = oL p₂ b := by
  classical
  have h : orbSet (permSum p₁ p₂) (finSumFinEquiv (Sum.inr b)) =
      (orbSet p₂ b).image (fun j => finSumFinEquiv (Sum.inr j)) := by
    ext x
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
    cases s with
    | inl i =>
      simp only [mem_orbSet, Finset.mem_image]
      constructor
      · intro hsc; exact absurd hsc.symm (permSum_not_sameCycle_lr p₁ p₂ i b)
      · rintro ⟨_, _, heq⟩; exact absurd (finSumFinEquiv.injective heq) Sum.inr_ne_inl
    | inr j =>
      simp only [mem_orbSet, Finset.mem_image, permSum_sameCycle_inr]
      constructor
      · intro hj; exact ⟨j, hj, rfl⟩
      · rintro ⟨k, hk, hkeq⟩
        have := Sum.inr.inj (finSumFinEquiv.injective hkeq)
        exact this ▸ hk
  rw [oL, oL, h, Finset.card_image_of_injective]
  intro i j hij
  exact Sum.inr.inj (finSumFinEquiv.injective hij)

private lemma fullCycleType_conj {d : ℕ} (p q : Perm (Fin d)) :
    fullCycleType (q * p * q⁻¹) = fullCycleType p := by
  simp [fullCycleType]

private lemma fullCycleType_inv {d : ℕ} (p : Perm (Fin d)) :
    fullCycleType p⁻¹ = fullCycleType p := by
  simp [fullCycleType]

private lemma realizable_cast {d d' : ℕ} (h : d = d') {a b c : Multiset ℕ}
    (hr : ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z) :
    ∃ x y z : Perm (Fin d'),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  subst h
  exact hr

private lemma transitive_iff_yz {d : ℕ} {x y z : Perm (Fin d)} (hxyz : x * y * z = 1) :
    Transitive x y z ↔ ∀ i j : Fin d, ∃ g ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))), g i = j := by
  have heq : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) =
      Subgroup.closure ({y, z} : Set (Perm (Fin d))) := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro u hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl
      · have hx : u = (y * z)⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using hxyz)
        rw [hx]
        exact Subgroup.inv_mem _ (Subgroup.mul_mem _
          (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)))
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.closure_mono (by intro u hu; rcases hu with rfl | rfl <;> simp)
  change (∀ i j : Fin d, ∃ g ∈ Subgroup.closure ({x, y, z} : Set (Perm (Fin d))), g i = j) ↔ _
  rw [heq]

private lemma transitive_iff_xy {d : ℕ} {x y z : Perm (Fin d)} (hxyz : x * y * z = 1) :
    Transitive x y z ↔
      ∀ i j : Fin d, ∃ g ∈ Subgroup.closure ({x, y} : Set (Perm (Fin d))), g i = j := by
  have heq : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) =
      Subgroup.closure ({x, y} : Set (Perm (Fin d))) := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with hg | hg | hg
      · rw [hg]; exact Subgroup.subset_closure (by simp)
      · rw [hg]; exact Subgroup.subset_closure (by simp)
      · rw [hg]
        have hz : z = (x * y)⁻¹ := eq_inv_of_mul_eq_one_right hxyz
        rw [hz]
        exact Subgroup.inv_mem _ (Subgroup.mul_mem _
          (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)))
    · exact Subgroup.closure_mono (by
        intro g hg; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg ⊢; tauto)
  simp only [OMA.S_aist_zieve_conjecture_three_branch_points.Transitive, heq]

private lemma ch_H1_realizable_swap_bc {d : ℕ} {a b c : Multiset ℕ}
    (h : ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = c ∧ fullCycleType z = b ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  refine ⟨x⁻¹, z⁻¹, y⁻¹, by rw [fullCycleType_inv, hx], by rw [fullCycleType_inv, hz],
    by rw [fullCycleType_inv, hy], ?_, ?_⟩
  · have h1 : y * z = x⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz)
    have h2 : z⁻¹ * y⁻¹ = x := by
      have := congrArg Inv.inv h1
      simpa [mul_inv_rev] using this
    rw [mul_assoc, h2, inv_mul_cancel]
  · intro i j
    rcases htr i j with ⟨g, hg, hgj⟩
    refine ⟨g, ?_, hgj⟩
    have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
        Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
      rw [Subgroup.closure_le]
      intro u hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : u⁻¹ ∈ ({u⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : u⁻¹ ∈ ({x⁻¹, z⁻¹, u⁻¹} : Set (Perm (Fin d)))))
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : u⁻¹ ∈ ({x⁻¹, u⁻¹, y⁻¹} : Set (Perm (Fin d)))))
    exact hsub hg

private lemma fullCycleType_swap_mul {d : ℕ} (p : Perm (Fin d)) {a b : Fin d}
    (hab : ¬ p.SameCycle a b) :
    fullCycleType (swap a b * p) + {oL p a, oL p b} = fullCycleType p + {oL p a + oL p b} := by
  classical
  let q := swap a b * p
  have hne : a ≠ b := fun h => hab (h ▸ SameCycle.refl p a)
  let ca := p.cycleOf a
  let cb := p.cycleOf b
  let qa := q.cycleOf a
  let r := p * ca⁻¹ * cb⁻¹
  have hca_inv : ∀ x, p.SameCycle a x → ca⁻¹ x = p⁻¹ x := by
    intro x hx
    rw [inv_eq_iff_eq]
    have h1 : p.SameCycle a (p⁻¹ x) := sameCycle_symm_apply_right.mpr hx
    rw [h1.cycleOf_apply, perm_apply_inv p]
  have hca_inv_not : ∀ x, ¬ p.SameCycle a x → ca⁻¹ x = x := by
    intro x hx
    rw [inv_eq_iff_eq]
    exact (cycleOf_apply_of_not_sameCycle hx).symm
  have hcb_inv : ∀ x, p.SameCycle b x → cb⁻¹ x = p⁻¹ x := by
    intro x hx
    rw [inv_eq_iff_eq]
    have h1 : p.SameCycle b (p⁻¹ x) := sameCycle_symm_apply_right.mpr hx
    rw [h1.cycleOf_apply, perm_apply_inv p]
  have hcb_inv_not : ∀ x, ¬ p.SameCycle b x → cb⁻¹ x = x := by
    intro x hx
    rw [inv_eq_iff_eq]
    exact (cycleOf_apply_of_not_sameCycle hx).symm
  have hdisj_ab : ca.Disjoint cb := by
    intro x
    by_cases hx : p.SameCycle a x
    · right; exact cycleOf_apply_of_not_sameCycle (fun h => hab (hx.trans h.symm))
    · left; exact cycleOf_apply_of_not_sameCycle hx
  have hr_a : ∀ x, p.SameCycle a x → r x = x := by
    intro x hx
    have hnb : ¬ p.SameCycle b x := fun h => hab (hx.trans h.symm)
    change p (ca⁻¹ (cb⁻¹ x)) = x
    rw [hcb_inv_not x hnb, hca_inv x hx, perm_apply_inv p]
  have hr_b : ∀ x, p.SameCycle b x → r x = x := by
    intro x hx
    have hna : ¬ p.SameCycle a x := fun h => hab (h.trans hx.symm)
    have hna' : ¬ p.SameCycle a (p⁻¹ x) := fun h => hna (sameCycle_symm_apply_right.mp h)
    change p (ca⁻¹ (cb⁻¹ x)) = x
    rw [hcb_inv x hx, hca_inv_not (p⁻¹ x) hna', perm_apply_inv p]
  have hdisj_ra : r.Disjoint ca := by
    intro x
    by_cases hx : p.SameCycle a x
    · exact Or.inl (hr_a x hx)
    · exact Or.inr (cycleOf_apply_of_not_sameCycle hx)
  have hdisj_rb : r.Disjoint cb := by
    intro x
    by_cases hx : p.SameCycle b x
    · exact Or.inl (hr_b x hx)
    · exact Or.inr (cycleOf_apply_of_not_sameCycle hx)
  have hp_eq : p = ca * cb * r := by
    have h1 : ca * cb = cb * ca := hdisj_ab.commute
    have h2 : r * ca = ca * r := hdisj_ra.commute
    have h3 : r * cb = cb * r := hdisj_rb.commute
    have h4 : ca * cb⁻¹ = cb⁻¹ * ca := hdisj_ab.inv_right.commute
    calc p = p * (ca⁻¹ * ca) * (cb⁻¹ * cb) := by simp
      _ = (p * ca⁻¹ * cb⁻¹) * cb * ca := by
        calc p * (ca⁻¹ * ca) * (cb⁻¹ * cb)
          = p * ca⁻¹ * (ca * cb⁻¹) * cb := by simp [mul_assoc]
          _ = p * ca⁻¹ * (cb⁻¹ * ca) * cb := by rw [h4]
          _ = (p * ca⁻¹ * cb⁻¹) * (ca * cb) := by simp [mul_assoc]
          _ = (p * ca⁻¹ * cb⁻¹) * (cb * ca) := by rw [h1]
          _ = (p * ca⁻¹ * cb⁻¹) * cb * ca := by simp [mul_assoc]
      _ = r * cb * ca := rfl
      _ = cb * r * ca := by rw [h3]
      _ = cb * (r * ca) := by rw [mul_assoc]
      _ = cb * (ca * r) := by rw [h2]
      _ = (cb * ca) * r := by rw [← mul_assoc]
      _ = (ca * cb) * r := by rw [h1]
  have horb_q : orbSet q a = orbSet p a ∪ orbSet p b := by
    ext x
    simp only [mem_orbSet, Finset.mem_union]
    exact sameCycle_swap_mul p hab x
  have hqa_ne : q a ≠ a := by
    intro h
    have hqab : q.SameCycle a b := (sameCycle_swap_mul p hab b).mpr (Or.inr (SameCycle.refl p b))
    exact hne (hqab.eq_of_left h)
  have hqa_cyc : qa.IsCycle := isCycle_cycleOf q hqa_ne
  have hqa_card : qa.support.card = oL p a + oL p b := by
    rw [← orbSet_eq_support_cycleOf hqa_ne, horb_q,
      Finset.card_union_of_disjoint (orbSet_disjoint hab)]
    rfl
  have hdisj_qar : qa.Disjoint r := by
    intro x
    by_cases hx : p.SameCycle a x ∨ p.SameCycle b x
    · rcases hx with ha | hb
      · exact Or.inr (hr_a x ha)
      · exact Or.inr (hr_b x hb)
    · left
      exact cycleOf_apply_of_not_sameCycle (fun h => hx ((sameCycle_swap_mul p hab x).mp h))
  have hq_eq : q = qa * r := by
    apply Equiv.ext
    intro x
    by_cases hx : p.SameCycle a x ∨ p.SameCycle b x
    · have hrx : r x = x := by rcases hx with ha | hb; exact hr_a x ha; exact hr_b x hb
      have hqx : q.SameCycle a x := (sameCycle_swap_mul p hab x).mpr hx
      change q x = qa (r x)
      rw [hrx, hqx.cycleOf_apply]
    · push Not at hx
      have hrx : r x = p x := by
        change p (ca⁻¹ (cb⁻¹ x)) = p x
        rw [hcb_inv_not x hx.2, hca_inv_not x hx.1]
      have hnq : ¬ q.SameCycle a (p x) := fun h => by
        rcases (sameCycle_swap_mul p hab (p x)).mp h with h1 | h2
        · exact hx.1 (sameCycle_apply_right.mp h1)
        · exact hx.2 (sameCycle_apply_right.mp h2)
      have hqapx : qa (p x) = p x := cycleOf_apply_of_not_sameCycle hnq
      have hqx : q x = p x := by
        change swap a b (p x) = p x
        apply swap_apply_of_ne_of_ne
        · intro h; exact hx.1 (sameCycle_apply_right.mp (h ▸ SameCycle.refl p a))
        · intro h; exact hx.2 (sameCycle_apply_right.mp (h ▸ SameCycle.refl p b))
      change q x = qa (r x)
      rw [hrx, hqapx, hqx]
  have hq_ct : q.cycleType = {oL p a + oL p b} + r.cycleType := by
    rw [hq_eq, hdisj_qar.cycleType_mul, hqa_cyc.cycleType, hqa_card]
  have hp_ct : p.cycleType = ca.cycleType + cb.cycleType + r.cycleType := by
    have hdisj_abr : (ca * cb).Disjoint r := hdisj_ra.symm.mul_left hdisj_rb.symm
    rw [hp_eq, hdisj_abr.cycleType_mul, hdisj_ab.cycleType_mul]
  have hunit : ∀ u : Fin d,
      (p.cycleOf u).cycleType + (if p u = u then {1} else 0) = {oL p u} ∧
      (p.cycleOf u).cycleType.sum + (if p u = u then 1 else 0) = oL p u := by
    intro u
    by_cases hu : p u = u
    · have h1 : p.cycleOf u = 1 := (cycleOf_eq_one_iff p).mpr hu
      have h2 : oL p u = 1 := (oL_eq_one_iff p u).mpr hu
      simp [hu, h1, h2]
    · have h1 : (p.cycleOf u).IsCycle := isCycle_cycleOf p hu
      have h2 : oL p u = (p.cycleOf u).support.card := oL_eq_card_cycleOf hu
      simp [hu, h1.cycleType, h2]
  have hua := hunit a
  have hub := hunit b
  have hqle := cycleType_sum_le q
  have hple := cycleType_sum_le p
  have hfix_cnt : (if p a = a then 1 else 0) + (if p b = b then 1 else 0) +
      (d - q.cycleType.sum) = d - p.cycleType.sum := by
    have h1 : q.cycleType.sum = oL p a + oL p b + r.cycleType.sum := by rw [hq_ct]; simp
    have h2 : p.cycleType.sum = ca.cycleType.sum + cb.cycleType.sum + r.cycleType.sum := by
      rw [hp_ct]; simp [add_assoc]
    have h3 : ca.cycleType.sum + (if p a = a then 1 else 0) = oL p a := hua.2
    have h4 : cb.cycleType.sum + (if p b = b then 1 else 0) = oL p b := hub.2
    omega
  have hrep : Multiset.replicate (d - p.cycleType.sum) 1 =
      (if p a = a then {1} else 0) + (if p b = b then {1} else 0) +
      Multiset.replicate (d - q.cycleType.sum) 1 := by
    rw [← hfix_cnt, Multiset.replicate_add, Multiset.replicate_add]
    congr 1; congr 1
    · split_ifs <;> simp
    · split_ifs <;> simp
  change q.cycleType + Multiset.replicate (d - q.cycleType.sum) 1 + {oL p a, oL p b} =
    p.cycleType + Multiset.replicate (d - p.cycleType.sum) 1 + {oL p a + oL p b}
  rw [hrep, hq_ct, hp_ct]
  have hpair : ({oL p a, oL p b} : Multiset ℕ) = {oL p a} + {oL p b} := rfl
  rw [hpair, ← hua.1, ← hub.1]
  simp only [ca, cb]
  abel

private lemma fullCycleType_mul_swap {d : ℕ} (p : Perm (Fin d)) {a b : Fin d}
    (hab : ¬ p.SameCycle a b) :
    fullCycleType (p * swap a b) + {oL p a, oL p b} = fullCycleType p + {oL p a + oL p b} := by
  have h : p * swap a b = p * (swap a b * p) * p⁻¹ := by group
  rw [h, fullCycleType_conj]
  exact fullCycleType_swap_mul p hab

private lemma oL_eq_of_fullCycleType_singleton {m : ℕ} {p : Perm (Fin m)}
    (hp : fullCycleType p = {m}) (u : Fin m) : oL p u = m := by
  have hpos : 0 < m := Fin.pos u
  by_cases hm1 : m = 1
  · subst hm1
    have hpu : p u = u := Subsingleton.elim _ _
    exact (oL_eq_one_iff p u).mpr hpu
  · have h2 : 2 ≤ m := by omega
    have hct : p.cycleType = {m} := by
      have h1 : ∀ k ∈ p.cycleType, 2 ≤ k := fun k hk => two_le_of_mem_cycleType hk
      have hsub : p.cycleType ≤ fullCycleType p := by simp [fullCycleType]
      rw [hp] at hsub
      rcases Multiset.le_singleton.mp hsub with h0 | hfull
      · exfalso
        have hsum : (fullCycleType p).sum = m := by rw [hp]; simp
        have hcard : (fullCycleType p).card = 1 := by rw [hp]; simp
        simp only [fullCycleType, h0, zero_add, Multiset.sum_zero, Nat.sub_zero,
          Multiset.card_replicate] at hcard
        omega
      · exact hfull
    have hsupp : p.support.card = m := by
      rw [← sum_cycleType, hct]; simp
    have hsu : p.support = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hsupp)
    have hne : p u ≠ u := mem_support.mp (hsu ▸ Finset.mem_univ u)
    have hcyc : p.IsCycle := by
      rw [← Equiv.Perm.card_cycleType_eq_one, hct]; simp
    have horb : orbSet p u = Finset.univ := by
      ext x
      simp only [mem_orbSet, Finset.mem_univ, iff_true]
      exact hcyc.sameCycle hne (mem_support.mp (hsu ▸ Finset.mem_univ x))
    simp [oL, horb]

private lemma ext0_fullCycleType {m : ℕ} (p : Perm (Fin m)) :
    fullCycleType (ext0 p) = fullCycleType p + {1} := by
  have hle := cycleType_sum_le p
  simp only [fullCycleType, ext0_cycleType]
  have hsub : m + 1 - p.cycleType.sum = (m - p.cycleType.sum) + 1 := by omega
  rw [hsub, Multiset.replicate_add, Multiset.replicate_one, add_assoc]

private lemma mul_count_fullCycleType {d : ℕ} (p : Perm (Fin d)) (m : ℕ) :
    m * (fullCycleType p).count m = (Finset.univ.filter (fun u : Fin d => oL p u = m)).card := by
  classical
  rcases m with _ | _ | m'
  · rw [zero_mul, eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u _; exact (oL_pos p u).ne'
  · change 1 * (fullCycleType p).count 1 = (Finset.univ.filter (fun u : Fin d => oL p u = 1)).card
    have hct : (fullCycleType p).count 1 = d - p.cycleType.sum := by
      simp only [fullCycleType, Multiset.count_add, Multiset.count_replicate_self]
      have h0 : p.cycleType.count 1 = 0 := Multiset.count_eq_zero.mpr (fun h => by
        have := p.two_le_of_mem_cycleType h; omega)
      omega
    rw [one_mul, hct, Perm.sum_cycleType]
    have hfilt : Finset.univ.filter (fun u : Fin d => oL p u = 1) = Finset.univ \ p.support := by
      ext u; simp [oL_eq_one_iff, Perm.mem_support]
    rw [hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  · set k := m' + 2
    have hct : (fullCycleType p).count k = (p.cycleFactorsFinset.filter (fun c => c.support.card = k)).card := by
      have hne1 : 1 ≠ k := by omega
      simp only [fullCycleType, Multiset.count_add, Multiset.count_replicate, hne1, ↓reduceIte, add_zero]
      rw [Perm.cycleType_def, multiset_count_map_eq_card_filter]
      rfl
    rw [hct]
    let S := p.cycleFactorsFinset.filter (fun c => c.support.card = k)
    have hbi : Finset.univ.filter (fun u : Fin d => oL p u = k) = S.biUnion (fun c => c.support) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, S]
      constructor
      · intro ho
        have hu_ne : p u ≠ u := fun hfix => by rw [(oL_eq_one_iff p u).mpr hfix] at ho; omega
        have hcy : p.cycleOf u ∈ p.cycleFactorsFinset :=
          p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hu_ne)
        refine ⟨p.cycleOf u, ⟨hcy, ?_⟩, ?_⟩
        · rw [← oL_eq_card_cycleOf hu_ne]; exact ho
        · rw [Perm.mem_support, Perm.cycleOf_apply_self]; exact hu_ne
      · rintro ⟨c, ⟨hc_mem, hc_card⟩, hu_in⟩
        have hcu : c u = p u := (p.mem_cycleFactorsFinset_iff.mp hc_mem).2 u hu_in
        have hu_ne : p u ≠ u := by rw [← hcu]; exact Perm.mem_support.mp hu_in
        have hc_eq : p.cycleOf u = c := by
          have h1 : p.cycleOf u ∈ p.cycleFactorsFinset :=
            p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hu_ne)
          by_contra hne
          have hd := p.cycleFactorsFinset_pairwise_disjoint h1 hc_mem hne u
          rcases hd with h0 | h0
          · rw [Perm.cycleOf_apply_self] at h0; exact hu_ne h0
          · exact Perm.mem_support.mp hu_in h0
        rw [oL_eq_card_cycleOf hu_ne, hc_eq, hc_card]
    rw [hbi, Finset.card_biUnion]
    · calc k * S.card = ∑ _c ∈ S, k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ c ∈ S, c.support.card := Finset.sum_congr rfl (fun c hc => (Finset.mem_filter.mp hc).2.symm)
    · intro c1 hc1 c2 hc2 hne
      have hd := p.cycleFactorsFinset_pairwise_disjoint (Finset.mem_filter.mp hc1).1 (Finset.mem_filter.mp hc2).1 hne
      exact hd.disjoint_support

private lemma exists_mem_oL_of_mem_fullCycleType {d m : ℕ} {p : Perm (Fin d)}
    (hm : m ∈ fullCycleType p) : ∃ u : Fin d, oL p u = m := by
  classical
  have hpos : 0 < (fullCycleType p).count m := Multiset.count_pos.mpr hm
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    simp only [fullCycleType, Multiset.mem_add, Multiset.mem_replicate] at hm
    rcases hm with h | ⟨_, h⟩
    · have := p.two_le_of_mem_cycleType h; omega
    · omega
  have hcard : 0 < (Finset.univ.filter (fun u : Fin d => oL p u = m)).card := by
    rw [← mul_count_fullCycleType]; exact Nat.mul_pos hm_pos hpos
  rcases Finset.card_pos.mp hcard with ⟨u, hu⟩
  exact ⟨u, (Finset.mem_filter.mp hu).2⟩

private lemma permSum_fullCycleType {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
    fullCycleType (permSum p₁ p₂) = fullCycleType p₁ + fullCycleType p₂ := by
  classical
  ext m
  by_cases hm : m = 0
  · subst hm
    have h0 : ∀ {d : ℕ} (p : Perm (Fin d)), (fullCycleType p).count 0 = 0 := fun p =>
      Multiset.count_eq_zero.mpr (fun hmem => by
        simp only [fullCycleType, Multiset.mem_add, Multiset.mem_replicate] at hmem
        rcases hmem with hct | ⟨_, h1⟩
        · have := two_le_of_mem_cycleType hct; omega
        · omega)
    rw [Multiset.count_add, h0, h0, h0]
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    apply Nat.eq_of_mul_eq_mul_left hm_pos
    rw [Multiset.count_add, mul_add, mul_count_fullCycleType, mul_count_fullCycleType, mul_count_fullCycleType]
    have hpart : (Finset.univ.filter (fun x : Fin (d₁ + d₂) => oL (permSum p₁ p₂) x = m)) =
        (Finset.univ.filter (fun i : Fin d₁ => oL p₁ i = m)).image (fun i => finSumFinEquiv (Sum.inl i)) ∪
        (Finset.univ.filter (fun j : Fin d₂ => oL p₂ j = m)).image (fun j => finSumFinEquiv (Sum.inr j)) := by
      ext x
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
      cases s with
      | inl i =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, permSum_oL_inl]
        constructor
        · intro hi; left; exact ⟨i, hi, rfl⟩
        · rintro (⟨k, hk, hkeq⟩ | ⟨k, _, hkeq⟩)
          · have := Sum.inl.inj (finSumFinEquiv.injective hkeq); exact this ▸ hk
          · exact absurd (finSumFinEquiv.injective hkeq) Sum.inr_ne_inl
      | inr j =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, permSum_oL_inr]
        constructor
        · intro hj; right; exact ⟨j, hj, rfl⟩
        · rintro (⟨k, _, hkeq⟩ | ⟨k, hk, hkeq⟩)
          · exact absurd (finSumFinEquiv.injective hkeq) Sum.inl_ne_inr
          · have := Sum.inr.inj (finSumFinEquiv.injective hkeq); exact this ▸ hk
    have hdisj : Disjoint
        ((Finset.univ.filter (fun i : Fin d₁ => oL p₁ i = m)).image (fun i => finSumFinEquiv (Sum.inl i)))
        ((Finset.univ.filter (fun j : Fin d₂ => oL p₂ j = m)).image (fun j => finSumFinEquiv (Sum.inr j))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨j, _, heq⟩
      exact Sum.inr_ne_inl (finSumFinEquiv.injective heq)
    rw [hpart, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun a b h => Sum.inl.inj (finSumFinEquiv.injective h)),
      Finset.card_image_of_injective _ (fun a b h => Sum.inr.inj (finSumFinEquiv.injective h))]

private lemma permSum_glue_alg {d₁ d₂ : ℕ}
    {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
    (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
    (u₁ : Fin d₁) (u₂ : Fin d₂) :
    let i₁ := finSumFinEquiv (Sum.inl u₁)
    let i₂ := finSumFinEquiv (Sum.inr u₂)
    let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁))
    let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
    (permSum x₁ x₂ * swap j₁ j₂) * (permSum y₁ y₂ * swap i₁ i₂) * permSum z₁ z₂ = 1 := by
  intro i₁ i₂ j₁ j₂
  have hcomm : swap j₁ j₂ * permSum y₁ y₂ = permSum y₁ y₂ * swap i₁ i₂ := by
    apply Equiv.ext; intro x
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
    cases s with
    | inl a =>
      simp only [Perm.mul_apply, permSum_inl]
      by_cases ha : a = u₁
      · subst ha
        have h1 : swap i₁ i₂ (finSumFinEquiv (Sum.inl a)) = i₂ := swap_apply_left i₁ i₂
        have h2 : swap j₁ j₂ (finSumFinEquiv (Sum.inl (y₁ a))) = j₂ := swap_apply_left j₁ j₂
        rw [h1, h2]; exact (permSum_inr y₁ y₂ u₂).symm
      · have hne1 : finSumFinEquiv (Sum.inl a) ≠ i₁ := fun h => ha (Sum.inl.inj (finSumFinEquiv.injective h))
        have hne2 : finSumFinEquiv (Sum.inl a) ≠ i₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
        have hne3 : finSumFinEquiv (Sum.inl (y₁ a)) ≠ j₁ := fun h =>
          ha (y₁.injective (Sum.inl.inj (finSumFinEquiv.injective h)))
        have hne4 : finSumFinEquiv (Sum.inl (y₁ a)) ≠ j₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
        rw [swap_apply_of_ne_of_ne hne1 hne2, swap_apply_of_ne_of_ne hne3 hne4, permSum_inl]
    | inr b =>
      simp only [Perm.mul_apply, permSum_inr]
      by_cases hb : b = u₂
      · subst hb
        have h1 : swap i₁ i₂ (finSumFinEquiv (Sum.inr b)) = i₁ := swap_apply_right i₁ i₂
        have h2 : swap j₁ j₂ (finSumFinEquiv (Sum.inr (y₂ b))) = j₁ := swap_apply_right j₁ j₂
        rw [h1, h2]; exact (permSum_inl y₁ y₂ u₁).symm
      · have hne1 : finSumFinEquiv (Sum.inr b) ≠ i₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h)
        have hne2 : finSumFinEquiv (Sum.inr b) ≠ i₂ := fun h => hb (Sum.inr.inj (finSumFinEquiv.injective h))
        have hne3 : finSumFinEquiv (Sum.inr (y₂ b)) ≠ j₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h)
        have hne4 : finSumFinEquiv (Sum.inr (y₂ b)) ≠ j₂ := fun h =>
          hb (y₂.injective (Sum.inr.inj (finSumFinEquiv.injective h)))
        rw [swap_apply_of_ne_of_ne hne1 hne2, swap_apply_of_ne_of_ne hne3 hne4, permSum_inr]
  calc (permSum x₁ x₂ * swap j₁ j₂) * (permSum y₁ y₂ * swap i₁ i₂) * permSum z₁ z₂
      = permSum x₁ x₂ * (swap j₁ j₂ * permSum y₁ y₂) * swap i₁ i₂ * permSum z₁ z₂ := by group
    _ = permSum x₁ x₂ * (permSum y₁ y₂ * swap i₁ i₂) * swap i₁ i₂ * permSum z₁ z₂ := by rw [hcomm]
    _ = permSum x₁ x₂ * permSum y₁ y₂ * (swap i₁ i₂ * swap i₁ i₂) * permSum z₁ z₂ := by group
    _ = permSum x₁ x₂ * permSum y₁ y₂ * permSum z₁ z₂ := by rw [swap_mul_self, mul_one]
    _ = permSum (x₁ * y₁ * z₁) (x₂ * y₂ * z₂) := by rw [permSum_mul, permSum_mul]
    _ = 1 := by rw [hxyz₁, hxyz₂, permSum_one]

private lemma permSum_glue_transitive {d₁ d₂ : ℕ}
    {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
    (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
    (htr₁ : Transitive x₁ y₁ z₁) (htr₂ : Transitive x₂ y₂ z₂)
    (u₁ : Fin d₁) (u₂ : Fin d₂) :
    let i₁ := finSumFinEquiv (Sum.inl u₁)
    let i₂ := finSumFinEquiv (Sum.inr u₂)
    let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁))
    let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
    Transitive (permSum x₁ x₂ * swap j₁ j₂) (permSum y₁ y₂ * swap i₁ i₂) (permSum z₁ z₂) := by
  intro i₁ i₂ j₁ j₂
  have hxyz' := permSum_glue_alg hxyz₁ hxyz₂ u₁ u₂
  rw [transitive_iff_yz hxyz']
  set y' := permSum y₁ y₂ * swap i₁ i₂
  set z' := permSum z₁ z₂
  set G := Subgroup.closure ({y', z'} : Set (Perm (Fin (d₁ + d₂))))
  have hy'_mem : y' ∈ G := Subgroup.subset_closure (by simp)
  have hz'_mem : z' ∈ G := Subgroup.subset_closure (by simp)
  have hnot : ¬ (permSum y₁ y₂).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y₁ y₂ u₁ u₂
  have hstep_y : ∀ a b : Fin (d₁ + d₂), (permSum y₁ y₂).SameCycle a b → ∃ g ∈ G, g a = b := by
    intro a b hab
    have hsc : y'.SameCycle a b := by
      by_cases ha1 : (permSum y₁ y₂).SameCycle i₁ a
      · have hb1 : (permSum y₁ y₂).SameCycle i₁ b := ha1.trans hab
        have h1 := (sameCycle_mul_swap (permSum y₁ y₂) hnot a).mpr (Or.inl ha1)
        have h2 := (sameCycle_mul_swap (permSum y₁ y₂) hnot b).mpr (Or.inl hb1)
        exact h1.symm.trans h2
      · by_cases ha2 : (permSum y₁ y₂).SameCycle i₂ a
        · have hb2 : (permSum y₁ y₂).SameCycle i₂ b := ha2.trans hab
          have h1 := (sameCycle_mul_swap (permSum y₁ y₂) hnot a).mpr (Or.inr ha2)
          have h2 := (sameCycle_mul_swap (permSum y₁ y₂) hnot b).mpr (Or.inr hb2)
          exact h1.symm.trans h2
        · exact (sameCycle_mul_swap_other (permSum y₁ y₂) ha1 ha2).mpr hab
    rcases hsc with ⟨k, hk⟩
    exact ⟨y' ^ k, Subgroup.zpow_mem G hy'_mem k, hk⟩
  have hreach_inl : ∀ a b : Fin d₁,
      ∃ g ∈ G, g (finSumFinEquiv (Sum.inl a)) = finSumFinEquiv (Sum.inl b) := by
    intro a b
    have h1 := (transitive_iff_yz hxyz₁).mp htr₁ a b
    rcases h1 with ⟨g₁, hg₁, rfl⟩
    induction hg₁ using Subgroup.closure_induction generalizing a with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hxy | hxz
      · rw [hxy]; exact hstep_y _ _ ((permSum_sameCycle_inl y₁ y₂ a (y₁ a)).mpr ⟨1, by simp⟩)
      · rw [hxz]; exact ⟨z', hz'_mem, permSum_inl z₁ z₂ a⟩
    | one => exact ⟨1, Subgroup.one_mem G, rfl⟩
    | mul x₁ x₂ _ _ ih1 ih2 =>
      rcases ih2 a with ⟨g2, hg2, heq2⟩
      rcases ih1 (x₂ a) with ⟨g1, hg1, heq1⟩
      exact ⟨g1 * g2, Subgroup.mul_mem G hg1 hg2, by rw [Perm.mul_apply, heq2, heq1]; rfl⟩
    | inv x _ ih =>
      rcases ih (x⁻¹ a) with ⟨g, hg, heq⟩
      rw [perm_apply_inv] at heq
      exact ⟨g⁻¹, Subgroup.inv_mem G hg, (Perm.inv_eq_iff_eq).mpr heq.symm⟩
  have hreach_inr : ∀ a b : Fin d₂,
      ∃ g ∈ G, g (finSumFinEquiv (Sum.inr a)) = finSumFinEquiv (Sum.inr b) := by
    intro a b
    have h2 := (transitive_iff_yz hxyz₂).mp htr₂ a b
    rcases h2 with ⟨g₂, hg₂, rfl⟩
    induction hg₂ using Subgroup.closure_induction generalizing a with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hxy | hxz
      · rw [hxy]; exact hstep_y _ _ ((permSum_sameCycle_inr y₁ y₂ a (y₂ a)).mpr ⟨1, by simp⟩)
      · rw [hxz]; exact ⟨z', hz'_mem, permSum_inr z₁ z₂ a⟩
    | one => exact ⟨1, Subgroup.one_mem G, rfl⟩
    | mul x₁ x₂ _ _ ih1 ih2 =>
      rcases ih2 a with ⟨g2, hg2, heq2⟩
      rcases ih1 (x₂ a) with ⟨g1, hg1, heq1⟩
      exact ⟨g1 * g2, Subgroup.mul_mem G hg1 hg2, by rw [Perm.mul_apply, heq2, heq1]; rfl⟩
    | inv x _ ih =>
      rcases ih (x⁻¹ a) with ⟨g, hg, heq⟩
      rw [perm_apply_inv] at heq
      exact ⟨g⁻¹, Subgroup.inv_mem G hg, (Perm.inv_eq_iff_eq).mpr heq.symm⟩
  have hbridge : ∃ g ∈ G, g i₁ = finSumFinEquiv (Sum.inr (y₂ u₂)) := by
    refine ⟨y', hy'_mem, ?_⟩
    change permSum y₁ y₂ (swap i₁ i₂ i₁) = finSumFinEquiv (Sum.inr (y₂ u₂))
    rw [swap_apply_left, permSum_inr]
  intro p q
  obtain ⟨sp, rfl⟩ := finSumFinEquiv.surjective p
  obtain ⟨sq, rfl⟩ := finSumFinEquiv.surjective q
  cases sp with
  | inl a =>
    cases sq with
    | inl b => exact hreach_inl a b
    | inr b =>
      rcases hreach_inl a u₁ with ⟨g1, hg1, heq1⟩
      rcases hbridge with ⟨gb, hgb, heqb⟩
      rcases hreach_inr (y₂ u₂) b with ⟨g2, hg2, heq2⟩
      exact ⟨g2 * gb * g1, Subgroup.mul_mem G (Subgroup.mul_mem G hg2 hgb) hg1, by
        rw [Perm.mul_apply, Perm.mul_apply, heq1, show finSumFinEquiv (Sum.inl u₁) = i₁ from rfl,
          heqb, heq2]⟩
  | inr a =>
    cases sq with
    | inr b => exact hreach_inr a b
    | inl b =>
      rcases hreach_inr a (y₂ u₂) with ⟨g1, hg1, heq1⟩
      rcases hbridge with ⟨gb, hgb, heqb⟩
      rcases hreach_inl u₁ b with ⟨g2, hg2, heq2⟩
      have hbinv : gb⁻¹ (finSumFinEquiv (Sum.inr (y₂ u₂))) = i₁ :=
        (Perm.inv_eq_iff_eq).mpr heqb.symm
      exact ⟨g2 * gb⁻¹ * g1, Subgroup.mul_mem G (Subgroup.mul_mem G hg2 (Subgroup.inv_mem G hgb)) hg1, by
        rw [Perm.mul_apply, Perm.mul_apply, heq1, hbinv,
          show i₁ = finSumFinEquiv (Sum.inl u₁) from rfl, heq2]⟩

private lemma lift_opB {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z = 1)
    (htr : Transitive x y z) (u : Fin m) :
    let t := swap u.succ (0 : Fin (m + 1))
    let ty := swap (y u).succ (0 : Fin (m + 1))
    let x' := ext0 x * ty
    let y' := ext0 y
    let z' := t * ext0 z
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} ∧
    fullCycleType y' = fullCycleType y + {1} ∧
    fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} ∧
    oL y' 0 = 1 ∧ oL z' 0 = oL z u + 1 ∧ z'.SameCycle u.succ 0 ∧
    (∀ e : Fin m, ¬ z.SameCycle u e → oL z' e.succ = oL z e ∧ ¬ z'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, z.SameCycle u e → oL z' e.succ = oL z e + 1 ∧ z'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, oL y' e.succ = oL y e ∧ (∀ f : Fin m, y'.SameCycle e.succ f.succ ↔ y.SameCycle e f)) := by
  intro t ty x' y' z'
  have hty_conj : ty * ext0 y = ext0 y * t := by
    ext v
    refine Fin.cases ?_ (fun i => ?_) v
    · simp [t, ty, ext0_zero, ext0_succ]
    · by_cases hi : i = u
      · subst hi; simp [t, ty, ext0_zero, ext0_succ]
      · have hne1 : i.succ ≠ u.succ := fun h => hi (Fin.succ_injective _ h)
        have hne2 : (y i).succ ≠ (y u).succ := fun h => hi (y.injective (Fin.succ_injective _ h))
        simp [t, ty, ext0_succ, swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero i),
          swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero (y i))]
  have hmul : x' * y' * z' = 1 := by
    calc x' * y' * z' = ext0 x * (ty * ext0 y) * (t * ext0 z) := by simp [x', y', z', mul_assoc]
      _ = ext0 x * (ext0 y * t) * (t * ext0 z) := by rw [hty_conj]
      _ = ext0 x * ext0 y * (t * t) * ext0 z := by group
      _ = ext0 x * ext0 y * ext0 z := by simp [t]
      _ = ext0 (x * y * z) := by rw [← ext0_mul, ← ext0_mul]
      _ = 1 := by rw [hxyz, ext0_one]
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hmul]
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (m + 1))))
    have hy' : y' ∈ G := Subgroup.subset_closure (by simp)
    have hz' : z' ∈ G := Subgroup.subset_closure (by simp)
    have h0u : z' 0 = u.succ := by simp [z', t, ext0_zero]
    have hstep : ∀ a : Fin m,
        (∃ g ∈ G, g a.succ = (y a).succ) ∧ (∃ g ∈ G, g a.succ = (z a).succ) := by
      intro a
      refine ⟨⟨y', hy', rfl⟩, ?_⟩
      by_cases haz : z a = u
      · exact ⟨z' * z', G.mul_mem hz' hz', by simp [z', t, ext0_succ, ext0_zero, haz]⟩
      · have hne : (z a).succ ≠ u.succ := fun h => haz (Fin.succ_injective _ h)
        exact ⟨z', hz', by simp [z', t, ext0_succ, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (z a))]⟩
    have hlift : ∀ g0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin m))),
        ∀ a : Fin m, ∃ g ∈ G, g a.succ = (g0 a).succ := by
      intro g0 hg0
      induction hg0 using Subgroup.closure_induction with
      | mem s hs =>
        intro a; rcases hs with rfl | rfl
        · exact (hstep a).1
        · exact (hstep a).2
      | one => intro a; exact ⟨1, G.one_mem, rfl⟩
      | mul f1 f2 _ _ ih1 ih2 =>
        intro a
        rcases ih2 a with ⟨g2, hg2, h2⟩
        rcases ih1 (f2 a) with ⟨g1, hg1, h1⟩
        exact ⟨g1 * g2, G.mul_mem hg1 hg2, by simp [h2, h1]⟩
      | inv f _ ih =>
        intro a
        rcases ih (f⁻¹ a) with ⟨g, hg, h⟩
        refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
        have h' : g (f⁻¹ a).succ = a.succ := by simpa using h
        rw [← h', perm_inv_apply g]
    have hreach0 : ∀ i : Fin m, ∃ g ∈ G, g 0 = i.succ := by
      intro i
      rcases htr_yz u i with ⟨g0, hg0, hgi⟩
      rcases hlift g0 hg0 u with ⟨g, hg, hgg⟩
      exact ⟨g * z', G.mul_mem hg hz', by simp [h0u, hgg, hgi]⟩
    intro i j
    have h0i : ∃ g ∈ G, g 0 = i := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 i
    have h0j : ∃ g ∈ G, g 0 = j := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 j
    rcases h0i with ⟨gi, hgi, hi⟩
    rcases h0j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
  have hnx : ¬ (ext0 x).SameCycle (y u).succ 0 := ext0_not_sameCycle_zero x (y u)
  have hnz : ¬ (ext0 z).SameCycle u.succ 0 := ext0_not_sameCycle_zero z u
  have hfx : fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} := by
    have h := fullCycleType_mul_swap (ext0 x) hnx
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL x (y u), 1} : Multiset ℕ) = {oL x (y u)} + {1} := rfl
    rw [hpair] at h
    simpa [x', ty, add_assoc, add_comm, add_left_comm] using h
  have hfy : fullCycleType y' = fullCycleType y + {1} := ext0_fullCycleType y
  have hfz : fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} := by
    have h := fullCycleType_swap_mul (ext0 z) hnz
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL z u, 1} : Multiset ℕ) = {oL z u} + {1} := rfl
    rw [hpair] at h
    simpa [z', t, add_assoc, add_comm, add_left_comm] using h
  have hz_sc0 : z'.SameCycle u.succ 0 :=
    (sameCycle_swap_mul (ext0 z) hnz 0).mpr (Or.inr (SameCycle.refl _ 0))
  have hoL_y0 : oL y' 0 = 1 := ext0_oL_zero y
  have hoL_z0 : oL z' 0 = oL z u + 1 := by
    rw [← oL_of_sameCycle hz_sc0, oL_swap_mul_left (ext0 z) hnz, ext0_oL_succ, ext0_oL_zero]
  refine ⟨hmul, htr', hfx, hfy, hfz, hoL_y0, hoL_z0, hz_sc0, ?_, ?_, ?_⟩
  · intro e hne
    have h1 : ¬ (ext0 z).SameCycle u.succ e.succ := fun h =>
      hne ((ext0_sameCycle_succ z u e).mp h)
    have h2 : ¬ (ext0 z).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
      ext0_not_sameCycle_zero z e h.symm
    refine ⟨by rw [oL_swap_mul_other (ext0 z) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
    rcases (sameCycle_swap_mul (ext0 z) hnz e.succ).mp hsc with ha | hb
    · exact h1 ha
    · exact h2 hb
  · intro e hse
    have h1 : (ext0 z).SameCycle u.succ e.succ := (ext0_sameCycle_succ z u e).mpr hse
    have hsc : z'.SameCycle u.succ e.succ :=
      (sameCycle_swap_mul (ext0 z) hnz e.succ).mpr (Or.inl h1)
    refine ⟨?_, hsc⟩
    rw [← oL_of_sameCycle hsc, oL_swap_mul_left (ext0 z) hnz, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hse]
  · intro e
    exact ⟨ext0_oL_succ y e, fun f => ext0_sameCycle_succ y e f⟩

private lemma lift_opA {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z = 1)
    (htr : Transitive x y z) (u : Fin m) :
    let t := swap u.succ (0 : Fin (m + 1))
    let x' := t * ext0 x * t
    let y' := t * ext0 y
    let z' := ext0 z * t
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType x' = fullCycleType x + {1} ∧
    fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} ∧
    fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} ∧
    (∀ e : Fin m, ¬ y.SameCycle u e → oL y' e.succ = oL y e ∧ ¬ y'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, y.SameCycle u e → oL y' e.succ = oL y e + 1 ∧ y'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, ¬ z.SameCycle u e → oL z' e.succ = oL z e ∧ ¬ z'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, z.SameCycle u e → oL z' e.succ = oL z e + 1 ∧ z'.SameCycle u.succ e.succ) := by
  intro t x' y' z'
  have hmul : x' * y' * z' = 1 := by
    calc x' * y' * z' = t * ext0 x * (t * t) * ext0 y * ext0 z * t := by
          simp only [x', y', z', mul_assoc]
      _ = t * (ext0 x * ext0 y * ext0 z) * t := by simp [t, mul_assoc]
      _ = t * ext0 (x * y * z) * t := by rw [← ext0_mul, ← ext0_mul]
      _ = 1 := by rw [hxyz, ext0_one, mul_one]; simp [t]
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hmul]
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (m + 1))))
    have hy' : y' ∈ G := Subgroup.subset_closure (by simp)
    have hz' : z' ∈ G := Subgroup.subset_closure (by simp)
    have h0u : y' 0 = u.succ := by simp [y', t, ext0_zero]
    have hstep : ∀ a : Fin m,
        (∃ g ∈ G, g a.succ = (y a).succ) ∧ (∃ g ∈ G, g a.succ = (z a).succ) := by
      intro a
      refine ⟨?_, ?_⟩
      · by_cases hay : y a = u
        · exact ⟨y' * y', G.mul_mem hy' hy', by simp [y', t, ext0_succ, ext0_zero, hay]⟩
        · have hne : (y a).succ ≠ u.succ := fun h => hay (Fin.succ_injective _ h)
          exact ⟨y', hy', by simp [y', t, ext0_succ, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (y a))]⟩
      · by_cases hau : a = u
        · subst hau
          exact ⟨z' * z', G.mul_mem hz' hz', by simp [z', t, ext0_zero, ext0_succ]⟩
        · have hne : a.succ ≠ u.succ := fun h => hau (Fin.succ_injective _ h)
          exact ⟨z', hz', by simp [z', t, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a), ext0_succ]⟩
    have hlift : ∀ g0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin m))),
        ∀ a : Fin m, ∃ g ∈ G, g a.succ = (g0 a).succ := by
      intro g0 hg0
      induction hg0 using Subgroup.closure_induction with
      | mem s hs =>
        intro a; rcases hs with rfl | rfl
        · exact (hstep a).1
        · exact (hstep a).2
      | one => intro a; exact ⟨1, G.one_mem, rfl⟩
      | mul f1 f2 _ _ ih1 ih2 =>
        intro a
        rcases ih2 a with ⟨g2, hg2, h2⟩
        rcases ih1 (f2 a) with ⟨g1, hg1, h1⟩
        exact ⟨g1 * g2, G.mul_mem hg1 hg2, by simp [h2, h1]⟩
      | inv f _ ih =>
        intro a
        rcases ih (f⁻¹ a) with ⟨g, hg, h⟩
        refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
        have h' : g (f⁻¹ a).succ = a.succ := by simpa using h
        rw [← h', perm_inv_apply g]
    have hreach0 : ∀ i : Fin m, ∃ g ∈ G, g 0 = i.succ := by
      intro i
      rcases htr_yz u i with ⟨g0, hg0, hgi⟩
      rcases hlift g0 hg0 u with ⟨g, hg, hgg⟩
      exact ⟨g * y', G.mul_mem hg hy', by simp [h0u, hgg, hgi]⟩
    intro i j
    have h0i : ∃ g ∈ G, g 0 = i := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 i
    have h0j : ∃ g ∈ G, g 0 = j := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 j
    rcases h0i with ⟨gi, hgi, hi⟩
    rcases h0j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
  have hny : ¬ (ext0 y).SameCycle u.succ 0 := ext0_not_sameCycle_zero y u
  have hnz : ¬ (ext0 z).SameCycle u.succ 0 := ext0_not_sameCycle_zero z u
  have hfx : fullCycleType x' = fullCycleType x + {1} := by
    have htinv : t = t⁻¹ := by simp [t]
    rw [show x' = t * ext0 x * t⁻¹ by rw [← htinv], fullCycleType_conj, ext0_fullCycleType]
  have hfy : fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} := by
    have h := fullCycleType_swap_mul (ext0 y) hny
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL y u, 1} : Multiset ℕ) = {oL y u} + {1} := rfl
    rw [hpair] at h
    simpa [y', t, add_assoc, add_comm, add_left_comm] using h
  have hfz : fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} := by
    have h := fullCycleType_mul_swap (ext0 z) hnz
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL z u, 1} : Multiset ℕ) = {oL z u} + {1} := rfl
    rw [hpair] at h
    simpa [z', t, add_assoc, add_comm, add_left_comm] using h
  refine ⟨hmul, htr', hfx, hfy, hfz, ?_, ?_, ?_, ?_⟩
  · intro e hne
    have h1 : ¬ (ext0 y).SameCycle u.succ e.succ := fun h =>
      hne ((ext0_sameCycle_succ y u e).mp h)
    have h2 : ¬ (ext0 y).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
      ext0_not_sameCycle_zero y e h.symm
    refine ⟨by rw [oL_swap_mul_other (ext0 y) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
    rcases (sameCycle_swap_mul (ext0 y) hny e.succ).mp hsc with ha | hb
    · exact h1 ha
    · exact h2 hb
  · intro e hse
    have h1 : (ext0 y).SameCycle u.succ e.succ := (ext0_sameCycle_succ y u e).mpr hse
    have hsc : y'.SameCycle u.succ e.succ :=
      (sameCycle_swap_mul (ext0 y) hny e.succ).mpr (Or.inl h1)
    refine ⟨?_, hsc⟩
    rw [← oL_of_sameCycle hsc, oL_swap_mul_left (ext0 y) hny, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hse]
  · intro e hne
    have h1 : ¬ (ext0 z).SameCycle u.succ e.succ := fun h =>
      hne ((ext0_sameCycle_succ z u e).mp h)
    have h2 : ¬ (ext0 z).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
      ext0_not_sameCycle_zero z e h.symm
    refine ⟨by rw [oL_mul_swap_other (ext0 z) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
    rcases (sameCycle_mul_swap (ext0 z) hnz e.succ).mp hsc with ha | hb
    · exact h1 ha
    · exact h2 hb
  · intro e hse
    have h1 : (ext0 z).SameCycle u.succ e.succ := (ext0_sameCycle_succ z u e).mpr hse
    have hsc : z'.SameCycle u.succ e.succ :=
      (sameCycle_mul_swap (ext0 z) hnz e.succ).mpr (Or.inl h1)
    refine ⟨?_, hsc⟩
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left (ext0 z) hnz, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hse]

private def HasMultiTree (d : ℕ) (b c : Multiset ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (g : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    oL x g = b.card + c.card - 1 ∧
    fullCycleType x = (b.card + c.card - 1) ::ₘ Multiset.replicate (d - (b.card + c.card - 1)) 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    (∀ u : Fin d, ∃ w : Fin d, y.SameCycle u w ∧ x.SameCycle g (y w)) ∧
    (∀ u : Fin d, ∃ w : Fin d, z.SameCycle u w ∧ x.SameCycle g (y w))

private lemma multiTree_cast {d d' : ℕ} (h : d = d') {b c : Multiset ℕ}
    (ht : HasMultiTree d b c) : HasMultiTree d' b c := by
  subst h; exact ht

private lemma multiTree_symm {d : ℕ} {b c : Multiset ℕ}
    (ht : HasMultiTree d b c) : HasMultiTree d c b := by
  rcases ht with ⟨x, y, z, g, hxyz, htr, hgoL, hfx, hfy, hfz, hyf, hzf⟩
  have hxyz' : x⁻¹ * z⁻¹ * y⁻¹ = 1 := by
    calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
      _ = (x⁻¹ * (x * y * z) * x)⁻¹ := by group
      _ = 1 := by rw [hxyz]; group
  have htr' : Transitive x⁻¹ z⁻¹ y⁻¹ := by
    have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
        Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
      rw [Subgroup.closure_le]
      intro s hs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with hs | hs | hs <;> rw [hs]
      · exact inv_inv x ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · exact inv_inv y ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · exact inv_inv z ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
    intro i j
    rcases htr i j with ⟨p, hp, hij⟩
    exact ⟨p, hsub hp, hij⟩
  have hzi : z⁻¹ = x * y := by
    calc z⁻¹ = (x * y * z) * z⁻¹ := by rw [hxyz, one_mul]
      _ = x * y := by group
  have hface_iff : ∀ w : Fin d, x⁻¹.SameCycle g (z⁻¹ w) ↔ x.SameCycle g (y w) := by
    intro w
    rw [sameCycle_inv_iff, hzi, Perm.mul_apply]
    exact ⟨fun h => h.trans ⟨-1, by simp⟩, fun h => h.trans ⟨1, rfl⟩⟩
  have hgoL_inv : oL x⁻¹ g = oL x g := by
    simp only [oL]; congr 1; ext v; simp only [mem_orbSet]; exact sameCycle_inv_iff x g v
  refine ⟨x⁻¹, z⁻¹, y⁻¹, g, hxyz', htr', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hgoL_inv, hgoL, add_comm]
  · rw [fullCycleType_inv, hfx, add_comm]
  · rw [fullCycleType_inv, hfz]
  · rw [fullCycleType_inv, hfy]
  · intro u; rcases hzf u with ⟨w, hw1, hw2⟩
    exact ⟨w, (sameCycle_inv_iff z u w).mpr hw1, (hface_iff w).mpr hw2⟩
  · intro u; rcases hyf u with ⟨w, hw1, hw2⟩
    exact ⟨w, (sameCycle_inv_iff y u w).mpr hw1, (hface_iff w).mpr hw2⟩

private lemma multiTree_base_one : HasMultiTree 1 {1} {1} := by
  refine ⟨1, 1, 1, 0, by simp, fun i j => ⟨1, Subgroup.one_mem _, Subsingleton.elim _ _⟩,
    ?_, ?_, ?_, ?_,
    fun u => ⟨0, by rw [Subsingleton.elim u 0], by simp⟩,
    fun u => ⟨0, by rw [Subsingleton.elim u 0], by simp⟩⟩
  · simp [oL, orbSet_eq_singleton (rfl : (1 : Perm (Fin 1)) 0 = 0)]
  · simp [fullCycleType]
  · simp [fullCycleType]
  · simp [fullCycleType]

private lemma multiTree_opA_iter (r : ℕ) :
    ∀ {d k s1 s2 : ℕ} {b c : Multiset ℕ},
    k ≤ d →
    (∃ (x y z : Perm (Fin d)) (g u : Fin d),
      x * y * z = 1 ∧ Transitive x y z ∧
      oL x g = k ∧
      fullCycleType x = k ::ₘ Multiset.replicate (d - k) 1 ∧
      fullCycleType y = s1 ::ₘ b ∧ fullCycleType z = s2 ::ₘ c ∧
      oL y u = s1 ∧ oL z u = s2 ∧
      (∀ v : Fin d, ∃ w : Fin d, y.SameCycle v w ∧ x.SameCycle g (y w)) ∧
      (∀ v : Fin d, ∃ w : Fin d, z.SameCycle v w ∧ x.SameCycle g (y w))) →
    ∃ (x y z : Perm (Fin (d + r))) (g u : Fin (d + r)),
      x * y * z = 1 ∧ Transitive x y z ∧
      oL x g = k ∧
      fullCycleType x = k ::ₘ Multiset.replicate (d + r - k) 1 ∧
      fullCycleType y = (s1 + r) ::ₘ b ∧ fullCycleType z = (s2 + r) ::ₘ c ∧
      oL y u = s1 + r ∧ oL z u = s2 + r ∧
      (∀ v : Fin (d + r), ∃ w : Fin (d + r), y.SameCycle v w ∧ x.SameCycle g (y w)) ∧
      (∀ v : Fin (d + r), ∃ w : Fin (d + r), z.SameCycle v w ∧ x.SameCycle g (y w)) := by
  induction r with
  | zero => intro d k s1 s2 b c _ h; simpa using h
  | succ r ih =>
    intro d k s1 s2 b c hk h0
    rcases ih hk h0 with ⟨x, y, z, g, u, hxyz, htr, hgoL, hfx, hfy, hfz, hyu, hzu, hyf, hzf⟩
    rcases lift_opA hxyz htr u with ⟨hxyz', htr', hfx', hfy', hfz', _, hy_sc, _, hz_sc⟩
    let t := swap u.succ (0 : Fin (d + r + 1))
    let x' := t * ext0 x * t
    let y' := t * ext0 y
    let z' := ext0 z * t
    let g' := t g.succ
    have hsc_x' : ∀ a b : Fin (d + r + 1), x'.SameCycle a b ↔ (ext0 x).SameCycle (t a) (t b) := by
      intro a b
      have hconj : x' = t * ext0 x * t⁻¹ := by simp [x', t]
      rw [hconj]
      constructor
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        have h1 : (t * ext0 x * t⁻¹) ^ n = t * (ext0 x) ^ n * t⁻¹ := conj_zpow
        rw [h1, Perm.mul_apply, Perm.mul_apply] at hn
        have h2 := congrArg t hn
        have hti : t⁻¹ a = t a := by simp [t]
        rw [hti] at h2
        simpa [t] using h2
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        have h1 : (t * ext0 x * t⁻¹) ^ n = t * (ext0 x) ^ n * t⁻¹ := conj_zpow
        rw [h1, Perm.mul_apply, Perm.mul_apply]
        have hti : t⁻¹ a = t a := by simp [t]
        rw [hti, hn]; simp [t]
    have hgoL' : oL x' g' = k := by
      have hcard : (orbSet x' g').card = (orbSet (ext0 x) g.succ).card := by
        refine Finset.card_bij (fun a _ => t a) ?_ ?_ ?_
        · intro a ha; rw [mem_orbSet] at ha ⊢; rw [hsc_x'] at ha; simpa [g', t] using ha
        · intro a1 _ a2 _ h; exact t.injective h
        · intro b hb; rw [mem_orbSet] at hb
          refine ⟨t b, ?_, by simp [t]⟩
          rw [mem_orbSet, hsc_x']; simpa [g', t] using hb
      rw [oL, hcard, ← oL, ext0_oL_succ, hgoL]
    have hfx'' : fullCycleType x' = k ::ₘ Multiset.replicate (d + (r + 1) - k) 1 := by
      change fullCycleType (t * ext0 x * t) = _
      rw [hfx', hfx]
      have hrep : Multiset.replicate (d + r - k) 1 + {1} = Multiset.replicate (d + (r + 1) - k) 1 := by
        rw [add_comm, Multiset.singleton_add, ← Multiset.replicate_succ]; congr 1; omega
      rw [Multiset.cons_add, hrep]
    have hfy'' : fullCycleType y' = (s1 + (r + 1)) ::ₘ b := by
      rw [hfy, hyu] at hfy'
      have h1 : fullCycleType y' + {s1 + r} = (s1 + (r + 1)) ::ₘ b + {s1 + r} := by
        rw [hfy', show s1 + r + 1 = s1 + (r + 1) by omega]
        simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel h1
    have hfz'' : fullCycleType z' = (s2 + (r + 1)) ::ₘ c := by
      rw [hfz, hzu] at hfz'
      have h1 : fullCycleType z' + {s2 + r} = (s2 + (r + 1)) ::ₘ c + {s2 + r} := by
        rw [hfz', show s2 + r + 1 = s2 + (r + 1) by omega]
        simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel h1
    have hy_face_lift : ∀ e : Fin (d + r), x.SameCycle g (y e) → x'.SameCycle g' (y' e.succ) := by
      intro e he
      rw [hsc_x']
      have h1 : t g' = g.succ := by simp [g', t]
      have h2 : t (y' e.succ) = (y e).succ := by simp [y', t, ext0_succ]
      rw [h1, h2, ext0_sameCycle_iff]; exact he
    have h0_y : y'.SameCycle 0 u.succ := ⟨1, by simp [y', t, ext0_zero]⟩
    have h0_z : z'.SameCycle u.succ 0 := ⟨1, by simp [z', t, ext0_zero]⟩
    refine ⟨x', y', z', g', u.succ, hxyz', htr', hgoL', hfx'', hfy'', hfz'',
      by rw [(hy_sc u (SameCycle.refl _ _)).1, hyu]; omega,
      by rw [(hz_sc u (SameCycle.refl _ _)).1, hzu]; omega, ?_, ?_⟩
    · intro v
      refine Fin.cases ?_ (fun e => ?_) v
      · rcases hyf u with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, h0_y.trans ((sameCycle_swap_zero_mul_iff y u u w).mpr hw1), hy_face_lift w hw2⟩
      · rcases hyf e with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, (sameCycle_swap_zero_mul_iff y u e w).mpr hw1, hy_face_lift w hw2⟩
    · intro v
      refine Fin.cases ?_ (fun e => ?_) v
      · rcases hzf u with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, h0_z.symm.trans ((sameCycle_mul_swap_zero_iff z u u w).mpr hw1), hy_face_lift w hw2⟩
      · rcases hzf e with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, (sameCycle_mul_swap_zero_iff z u e w).mpr hw1, hy_face_lift w hw2⟩

private lemma multiTree_attach_white {d m y0 : ℕ} {b c : Multiset ℕ}
    (hm : 1 ≤ m) (hmy : m < y0) (hk_le : b.card + c.card ≤ d)
    (ht : HasMultiTree d b ((y0 - m) ::ₘ c)) :
    HasMultiTree (d + m) (m ::ₘ b) (y0 ::ₘ c) := by
  rcases ht with ⟨x, y, z, g, hxyz, htr, hgoL, hfx, hfy, hfz, hyf, hzf⟩
  have hmem : y0 - m ∈ fullCycleType z := by rw [hfz]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hmem with ⟨u0, hu0⟩
  rcases hzf u0 with ⟨u, hu_sc, hu_face⟩
  have hu_oL : oL z u = y0 - m := by rw [← oL_of_sameCycle hu_sc, hu0]
  have hxu_oL : oL x (y u) = b.card + ((y0 - m) ::ₘ c).card - 1 := by
    rw [← oL_of_sameCycle hu_face, hgoL]
  rcases lift_opB hxyz htr u with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, hy0, hz0, hz_sc0, _, _, hy_sc1⟩
  let x1 := ext0 x * swap (y u).succ (0 : Fin (d + 1))
  let y1 := ext0 y
  let z1 := swap u.succ (0 : Fin (d + 1)) * ext0 z
  let g1 : Fin (d + 1) := g.succ
  have hk_eq : b.card + ((y0 - m) ::ₘ c).card - 1 = b.card + c.card := by simp
  have hgoL1 : oL x1 g1 = b.card + c.card + 1 := by
    have hsc_gu : x1.SameCycle g1 (y u).succ := (sameCycle_mul_swap_zero_iff x (y u) g (y u)).mpr hu_face
    rw [oL_of_sameCycle hsc_gu]
    have hns : ¬ (ext0 x).SameCycle (y u).succ 0 := ext0_not_sameCycle_zero x (y u)
    have ho := oL_mul_swap_left (ext0 x) hns
    rw [ext0_oL_succ, ext0_oL_zero, hxu_oL, hk_eq] at ho; exact ho
  have hfx1' : fullCycleType x1 = (b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1 := by
    rw [hfx, hxu_oL, hk_eq] at hfx1
    have h1 : fullCycleType x1 + {b.card + c.card} =
        ((b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1) + {b.card + c.card} := by
      rw [hfx1]
      have hrep : d + 1 - (b.card + c.card + 1) = d - (b.card + c.card) := by omega
      rw [hrep]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h1
  have hfy1' : fullCycleType y1 = 1 ::ₘ b := by
    rw [hfy1, hfy, add_comm, Multiset.singleton_add]
  have hfz1' : fullCycleType z1 = (y0 - m + 1) ::ₘ c := by
    rw [hfz, hu_oL] at hfz1
    have h1 : fullCycleType z1 + {y0 - m} = (y0 - m + 1) ::ₘ c + {y0 - m} := by
      rw [hfz1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h1
  have hx1_g0 : x1.SameCycle g1 0 := by
    have hsc_gu : x1.SameCycle g1 (y u).succ := (sameCycle_mul_swap_zero_iff x (y u) g (y u)).mpr hu_face
    exact hsc_gu.trans ⟨1, by simp [x1, ext0_zero]⟩
  have hyf1 : ∀ v : Fin (d + 1), ∃ w : Fin (d + 1), y1.SameCycle v w ∧ x1.SameCycle g1 (y1 w) := by
    intro v
    refine Fin.cases ?_ (fun e => ?_) v
    · exact ⟨0, SameCycle.refl _ _, by simpa [y1, ext0_zero] using hx1_g0⟩
    · rcases hyf e with ⟨w, hw1, hw2⟩
      exact ⟨w.succ, (ext0_sameCycle_iff y e w).mpr hw1,
        by simpa [y1, ext0_succ] using (sameCycle_mul_swap_zero_iff x (y u) g (y w)).mpr hw2⟩
  have hzf1 : ∀ v : Fin (d + 1), ∃ w : Fin (d + 1), z1.SameCycle v w ∧ x1.SameCycle g1 (y1 w) := by
    intro v
    refine Fin.cases ?_ (fun e => ?_) v
    · exact ⟨0, SameCycle.refl _ _, by simpa [y1, ext0_zero] using hx1_g0⟩
    · rcases hzf e with ⟨w, hw1, hw2⟩
      exact ⟨w.succ, (sameCycle_swap_zero_mul_iff z u e w).mpr hw1,
        by simpa [y1, ext0_succ] using (sameCycle_mul_swap_zero_iff x (y u) g (y w)).mpr hw2⟩
  have hbase1 : ∃ (x1 y1 z1 : Perm (Fin (d + 1))) (g1 u1 : Fin (d + 1)),
      x1 * y1 * z1 = 1 ∧ Transitive x1 y1 z1 ∧
      oL x1 g1 = b.card + c.card + 1 ∧
      fullCycleType x1 = (b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1 ∧
      fullCycleType y1 = 1 ::ₘ b ∧ fullCycleType z1 = (y0 - m + 1) ::ₘ c ∧
      oL y1 u1 = 1 ∧ oL z1 u1 = y0 - m + 1 ∧
      (∀ v : Fin (d + 1), ∃ w : Fin (d + 1), y1.SameCycle v w ∧ x1.SameCycle g1 (y1 w)) ∧
      (∀ v : Fin (d + 1), ∃ w : Fin (d + 1), z1.SameCycle v w ∧ x1.SameCycle g1 (y1 w)) :=
    ⟨x1, y1, z1, g1, 0, hxyz1, htr1, hgoL1, hfx1', hfy1', hfz1', hy0, by rw [hz0, hu_oL], hyf1, hzf1⟩
  rcases multiTree_opA_iter (m - 1) (by omega) hbase1 with
    ⟨xf, yf, zf, gf, _, hxyzf, htrf, hgoLf, hfxf, hfyf, hfzf, _, _, hyff, hzff⟩
  have hdim : d + 1 + (m - 1) = d + m := by omega
  have h1m : 1 + (m - 1) = m := by omega
  have hy0m : y0 - m + 1 + (m - 1) = y0 := by omega
  have hcard_eq : (m ::ₘ b).card + (y0 ::ₘ c).card - 1 = b.card + c.card + 1 := by simp; omega
  rw [h1m] at hfyf; rw [hy0m] at hfzf
  exact multiTree_cast hdim ⟨xf, yf, zf, gf, hxyzf, htrf, by rw [hcard_eq]; exact hgoLf,
    by rw [hcard_eq]; exact hfxf, hfyf, hfzf, hyff, hzff⟩

private lemma multiTree_inflate {d g : ℕ} {b c : Multiset ℕ} (_hd : 1 ≤ d) (hg : 1 ≤ g)
    (ht : HasMultiTree d b c) :
    HasMultiTree (d * g) (b.map (g * ·)) (c.map (g * ·)) := by
  by_cases hg1 : g = 1
  · subst hg1; simp only [mul_one, one_mul, Multiset.map_id']; exact ht
  have hg2 : 2 ≤ g := by omega
  rcases ht with ⟨x, y, z, gf, hxyz, htr, hgoL, hfx, hfy, hfz, hyf, hzf⟩
  let z0 : Fin g := ⟨0, by omega⟩
  let glast : Fin g := ⟨g - 1, by omega⟩
  have hnot0 : ¬ (0 < z0.val) := by change ¬ (0 < 0); omega
  have hnot_glast : ¬ (glast.val + 1 < g) := by change ¬ (g - 1 + 1 < g); omega
  let Xp : Perm (Fin d × Fin g) :=
    { toFun := fun p => if p.2 = z0 then (x p.1, z0) else p
      invFun := fun p => if p.2 = z0 then (x⁻¹ p.1, z0) else p
      left_inv := fun ⟨e, k⟩ => by by_cases hk : k = z0 <;> simp [hk]
      right_inv := fun ⟨e, k⟩ => by by_cases hk : k = z0 <;> simp [hk] }
  let Yp : Perm (Fin d × Fin g) :=
    { toFun := fun p => if h : p.2.val + 1 < g then (p.1, ⟨p.2.val + 1, h⟩) else (y p.1, z0)
      invFun := fun p => if h : 0 < p.2.val then (p.1, ⟨p.2.val - 1, by omega⟩) else (y⁻¹ p.1, glast)
      left_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : k.val + 1 < g
        · rw [dif_pos hk]; dsimp only
          rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)]
          exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
        · have hkl : k = glast := Fin.ext (by change k.val = g - 1; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot0, perm_inv_apply, hkl]
      right_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : 0 < k.val
        · have hlt : k.val - 1 + 1 < g := by omega
          rw [dif_pos hk]; dsimp only
          rw [dif_pos hlt]
          exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
        · have hkz : k = z0 := Fin.ext (by change k.val = 0; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot_glast, perm_apply_inv, hkz] }
  let Zp : Perm (Fin d × Fin g) :=
    { toFun := fun p => if h : 0 < p.2.val then (p.1, ⟨p.2.val - 1, by omega⟩) else (z p.1, glast)
      invFun := fun p => if h : p.2.val + 1 < g then (p.1, ⟨p.2.val + 1, h⟩) else (z⁻¹ p.1, z0)
      left_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : 0 < k.val
        · have hlt : k.val - 1 + 1 < g := by omega
          rw [dif_pos hk]; dsimp only
          rw [dif_pos hlt]
          exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
        · have hkz : k = z0 := Fin.ext (by change k.val = 0; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot_glast, perm_inv_apply, hkz]
      right_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : k.val + 1 < g
        · rw [dif_pos hk]; dsimp only
          rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)]
          exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
        · have hkl : k = glast := Fin.ext (by change k.val = g - 1; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot0, perm_apply_inv, hkl] }
  have hXYZ : Xp * Yp * Zp = 1 := by
    apply Equiv.ext; rintro ⟨e, k⟩
    change Xp (Yp (Zp (e, k))) = (e, k)
    by_cases hk : 0 < k.val
    · have hZp_v : Zp (e, k) = (e, ⟨k.val - 1, by omega⟩) := by simp [Zp, hk]
      have hlt : k.val - 1 + 1 < g := by omega
      have hkeq : (⟨k.val - 1 + 1, hlt⟩ : Fin g) = k := Fin.ext (by change k.val - 1 + 1 = k.val; omega)
      have hYp_v : Yp (e, ⟨k.val - 1, by omega⟩) = (e, k) := by
        change (if h : k.val - 1 + 1 < g then (e, ⟨k.val - 1 + 1, h⟩) else (y e, z0)) = (e, k)
        rw [dif_pos hlt, hkeq]
      have hne0 : k ≠ z0 := fun h => by have := congrArg Fin.val h; change k.val = 0 at this; omega
      have hXp_v : Xp (e, k) = (e, k) := by simp [Xp, hne0]
      rw [hZp_v, hYp_v, hXp_v]
    · have hkz : k = z0 := Fin.ext (by change k.val = 0; omega)
      have hZp_v : Zp (e, k) = (z e, glast) := by simp [Zp, hk]
      have hYp_v : Yp (z e, glast) = (y (z e), z0) := by
        change (if h : glast.val + 1 < g then (z e, ⟨glast.val + 1, h⟩) else (y (z e), z0)) = _
        rw [dif_neg hnot_glast]
      have hXp_v : Xp (y (z e), z0) = (x (y (z e)), z0) := by simp [Xp]
      have hxyz_e : x (y (z e)) = e := by
        have := congrArg (fun p : Perm (Fin d) => p e) hxyz
        simpa [Perm.mul_apply] using this
      rw [hZp_v, hYp_v, hXp_v, hxyz_e, hkz]
  have hYp_pow : ∀ (e : Fin d) (j : ℕ) (hj : j < g), (Yp ^ j) (e, z0) = (e, ⟨j, hj⟩) := by
    intro e j
    induction j with
    | zero => intro _; simp [z0]
    | succ j ih =>
      intro hj
      rw [pow_succ', Perm.mul_apply, ih (by omega)]
      simp only [Yp, Equiv.coe_fn_mk, hj, ↓reduceDIte]
  have hYp_g : ∀ e : Fin d, (Yp ^ g) (e, z0) = (y e, z0) := by
    intro e
    have hpow : Yp ^ g = Yp * Yp ^ (g - 1) := by rw [← pow_succ', Nat.sub_add_cancel hg]
    rw [hpow, Perm.mul_apply, hYp_pow e (g - 1) (by omega)]
    have hnot : ¬ (g - 1 + 1 < g) := by omega
    simp only [Yp, Equiv.coe_fn_mk, hnot, ↓reduceDIte]
  have hYp_mg : ∀ (e : Fin d) (n : ℤ), (Yp ^ (n * (g : ℤ))) (e, z0) = ((y ^ n) e, z0) := by
    intro e n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h1 : ((n : ℤ) + 1) * (g : ℤ) = (g : ℤ) + (n : ℤ) * (g : ℤ) := by ring
      have h2 : (n : ℤ) + 1 = 1 + (n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_one, Perm.mul_apply, zpow_natCast]
      exact hYp_g ((y ^ (n : ℤ)) e)
    | pred n ih =>
      have h1 : (-(n : ℤ) - 1) * (g : ℤ) = -(g : ℤ) + (-(n : ℤ)) * (g : ℤ) := by ring
      have h2 : -(n : ℤ) - 1 = -1 + -(n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_neg_one, Perm.mul_apply, zpow_neg]
      rw [Perm.inv_eq_iff_eq, zpow_natCast, hYp_g, perm_apply_inv]
  have hZp_pow_down : ∀ (e : Fin d) (j : ℕ), j < g → (Zp ^ j) (e, glast) = (e, ⟨g - 1 - j, by omega⟩) := by
    intro e j
    induction j with
    | zero => intro _; simp [glast]
    | succ j ih =>
      intro hj
      rw [pow_succ', Perm.mul_apply, ih (by omega)]
      have hpos : 0 < g - 1 - j := by omega
      simp only [Zp, Equiv.coe_fn_mk, hpos, ↓reduceDIte]
      exact Prod.ext rfl (Fin.ext (by change g - 1 - j - 1 = g - 1 - (j + 1); omega))
  have hZp_g : ∀ e : Fin d, (Zp ^ g) (e, z0) = (z e, z0) := by
    intro e
    have hpow : Zp ^ g = Zp ^ (g - 1) * Zp := by rw [← pow_succ, Nat.sub_add_cancel hg]
    rw [hpow, Perm.mul_apply]
    have hz_step : Zp (e, z0) = (z e, glast) := by
      simp only [Zp, Equiv.coe_fn_mk, hnot0, ↓reduceDIte]
    rw [hz_step, hZp_pow_down (z e) (g - 1) (by omega)]
    exact Prod.ext rfl (Fin.ext (by change g - 1 - (g - 1) = 0; omega))
  have hZp_mg : ∀ (e : Fin d) (n : ℤ), (Zp ^ (n * (g : ℤ))) (e, z0) = ((z ^ n) e, z0) := by
    intro e n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h1 : ((n : ℤ) + 1) * (g : ℤ) = (g : ℤ) + (n : ℤ) * (g : ℤ) := by ring
      have h2 : (n : ℤ) + 1 = 1 + (n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_one, Perm.mul_apply, zpow_natCast]
      exact hZp_g ((z ^ (n : ℤ)) e)
    | pred n ih =>
      have h1 : (-(n : ℤ) - 1) * (g : ℤ) = -(g : ℤ) + (-(n : ℤ)) * (g : ℤ) := by ring
      have h2 : -(n : ℤ) - 1 = -1 + -(n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_neg_one, Perm.mul_apply, zpow_neg]
      rw [Perm.inv_eq_iff_eq, zpow_natCast, hZp_g, perm_apply_inv]
  have hYp_sc_k : ∀ (e : Fin d) (k : Fin g), Yp.SameCycle (e, z0) (e, k) := fun e k =>
    ⟨k.val, by simpa using hYp_pow e k.val k.isLt⟩
  have hZp_sc_k : ∀ (e : Fin d) (k : Fin g), Zp.SameCycle (e, glast) (e, k) := fun e k =>
    ⟨((g - 1 - k.val : ℕ) : ℤ), by
      rw [zpow_natCast]
      have h := hZp_pow_down e (g - 1 - k.val) (by omega)
      have heq : (⟨g - 1 - (g - 1 - k.val), by omega⟩ : Fin g) = k := Fin.ext (by change g - 1 - (g - 1 - k.val) = k.val; omega)
      simpa [heq] using h⟩
  have hYp_sc_iff : ∀ (e1 e2 : Fin d) (k1 k2 : Fin g), Yp.SameCycle (e1, k1) (e2, k2) ↔ y.SameCycle e1 e2 := by
    intro e1 e2 k1 k2
    have hred : Yp.SameCycle (e1, k1) (e2, k2) ↔ Yp.SameCycle (e1, z0) (e2, z0) :=
      ⟨fun h => (hYp_sc_k e1 k1).trans (h.trans (hYp_sc_k e2 k2).symm),
       fun h => (hYp_sc_k e1 k1).symm.trans (h.trans (hYp_sc_k e2 k2))⟩
    rw [hred]
    constructor
    · rintro ⟨m, hm⟩
      let q : ℤ := m / (g : ℤ)
      let r : ℤ := m % (g : ℤ)
      have hm_eq : m = r + q * (g : ℤ) := by
        have := Int.emod_add_mul_ediv m (g : ℤ); linarith
      have hr0 : 0 ≤ r := Int.emod_nonneg m (by positivity)
      have hrg : r < (g : ℤ) := Int.emod_lt_of_pos m (by positivity)
      rw [hm_eq, zpow_add, Perm.mul_apply, hYp_mg] at hm
      have hrn : r = (r.toNat : ℤ) := (Int.toNat_of_nonneg hr0).symm
      rw [hrn, zpow_natCast, hYp_pow ((y ^ q) e1) r.toNat (by omega)] at hm
      have h1 : (y ^ q) e1 = e2 := congrArg Prod.fst hm
      exact ⟨q, h1⟩
    · rintro ⟨n, hn⟩
      exact ⟨n * (g : ℤ), by rw [hYp_mg, hn]⟩
  have hZp_sc_iff : ∀ (e1 e2 : Fin d) (k1 k2 : Fin g), Zp.SameCycle (e1, k1) (e2, k2) ↔ z.SameCycle e1 e2 := by
    intro e1 e2 k1 k2
    have hsc0 : ∀ (e : Fin d) (k : Fin g), Zp.SameCycle (e, z0) (e, k) := fun e k =>
      (hZp_sc_k e z0).symm.trans (hZp_sc_k e k)
    have hred : Zp.SameCycle (e1, k1) (e2, k2) ↔ Zp.SameCycle (e1, z0) (e2, z0) :=
      ⟨fun h => (hsc0 e1 k1).trans (h.trans (hsc0 e2 k2).symm),
       fun h => (hsc0 e1 k1).symm.trans (h.trans (hsc0 e2 k2))⟩
    rw [hred]
    constructor
    · rintro ⟨m, hm⟩
      let q : ℤ := m / (g : ℤ)
      let r : ℤ := m % (g : ℤ)
      have hm_eq : m = r + q * (g : ℤ) := by
        have := Int.emod_add_mul_ediv m (g : ℤ); linarith
      have hr0 : 0 ≤ r := Int.emod_nonneg m (by positivity)
      have hrg : r < (g : ℤ) := Int.emod_lt_of_pos m (by positivity)
      rw [hm_eq, zpow_add, Perm.mul_apply, hZp_mg] at hm
      by_cases hr_zero : r = 0
      · rw [hr_zero, zpow_zero, Perm.coe_one, id_eq] at hm
        exact ⟨q, congrArg Prod.fst hm⟩
      · have hr1 : r = (r.toNat - 1 : ℕ) + 1 := by omega
        have hr_lt : r.toNat - 1 < g := by omega
        rw [hr1, zpow_add_one, Perm.mul_apply] at hm
        have hz_s : Zp ((z ^ q) e1, z0) = (z ((z ^ q) e1), glast) := by simp [Zp, z0]
        rw [hz_s, zpow_natCast, hZp_pow_down (z ((z ^ q) e1)) (r.toNat - 1) hr_lt] at hm
        have h2 := congrArg (fun p : Fin d × Fin g => p.2.val) hm
        simp [z0] at h2; omega
    · rintro ⟨n, hn⟩
      exact ⟨n * (g : ℤ), by rw [hZp_mg, hn]⟩
  have hXp_pow : ∀ (e : Fin d) (n : ℤ), (Xp ^ n) (e, z0) = ((x ^ n) e, z0) := by
    intro e n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply, ih,
        zpow_add, zpow_one, Perm.mul_apply]
      simp [Xp]
    | pred n ih =>
      rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, ih,
        zpow_add, zpow_neg_one, Perm.mul_apply]
      rw [Perm.inv_eq_iff_eq]; simp [Xp]
  have hXp_sc0 : ∀ (e1 e2 : Fin d) (k : Fin g), Xp.SameCycle (e1, z0) (e2, k) ↔ k = z0 ∧ x.SameCycle e1 e2 := by
    intro e1 e2 k
    constructor
    · rintro ⟨n, hn⟩; rw [hXp_pow] at hn
      exact ⟨(congrArg Prod.snd hn).symm, ⟨n, congrArg Prod.fst hn⟩⟩
    · rintro ⟨rfl, ⟨n, hn⟩⟩; exact ⟨n, by rw [hXp_pow, hn]⟩
  have hXp_fix : ∀ (e : Fin d) (k : Fin g), k ≠ z0 → Xp (e, k) = (e, k) := fun e k hk => by simp [Xp, hk]
  let φ : Fin d × Fin g ≃ Fin (d * g) := finProdFinEquiv
  let Φ : Perm (Fin d × Fin g) ≃* Perm (Fin (d * g)) :=
    MulEquiv.mk φ.permCongr (fun a b => by apply Equiv.ext; intro u; simp [Equiv.permCongr_apply])
  have hΦ_apply : ∀ (P : Perm (Fin d × Fin g)) (u : Fin d × Fin g), Φ P (φ u) = φ (P u) := fun P u => by
    simp [Φ, Equiv.permCongr_apply]
  let X := Φ Xp
  let Y := Φ Yp
  let Z := Φ Zp
  have hXYZ' : X * Y * Z = 1 := by
    change Φ Xp * Φ Yp * Φ Zp = 1
    rw [← map_mul, ← map_mul, hXYZ, map_one]
  have htr' : Transitive X Y Z := by
    rw [transitive_iff_yz hXYZ']
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({Y, Z} : Set (Perm (Fin (d * g))))
    have hY_mem : Y ∈ G := Subgroup.subset_closure (by simp)
    have hZ_mem : Z ∈ G := Subgroup.subset_closure (by simp)
    have hlift_k : ∀ (e : Fin d) (k : Fin g), ∃ p ∈ G, p (φ (e, z0)) = φ (e, k) := fun e k =>
      ⟨Y ^ k.val, G.pow_mem hY_mem _, by
        change (Φ Yp ^ k.val) (φ (e, z0)) = φ (e, k)
        rw [← map_pow, hΦ_apply, hYp_pow e k.val k.isLt]⟩
    have hlift_yz : ∀ p0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))),
        ∀ e : Fin d, ∃ p ∈ G, p (φ (e, z0)) = φ (p0 e, z0) := by
      intro p0 hp0
      induction hp0 using Subgroup.closure_induction with
      | mem s hs =>
        intro e; rcases hs with rfl | rfl
        · exact ⟨Y ^ g, G.pow_mem hY_mem _, by
            change (Φ Yp ^ g) (φ (e, z0)) = _
            rw [← map_pow, hΦ_apply, hYp_g]⟩
        · exact ⟨Z ^ g, G.pow_mem hZ_mem _, by
            change (Φ Zp ^ g) (φ (e, z0)) = _
            rw [← map_pow, hΦ_apply, hZp_g]⟩
      | one => intro e; exact ⟨1, G.one_mem, rfl⟩
      | mul a b _ _ iha ihb =>
        intro e; rcases ihb e with ⟨pb, hpb, hb⟩; rcases iha (b e) with ⟨pa, hpa, ha⟩
        exact ⟨pa * pb, G.mul_mem hpa hpb, by rw [Perm.mul_apply, hb, ha]; rfl⟩
      | inv a _ iha =>
        intro e; rcases iha (a⁻¹ e) with ⟨pa, hpa, ha⟩
        refine ⟨pa⁻¹, G.inv_mem hpa, ?_⟩
        rw [Perm.inv_eq_iff_eq]; simpa using ha.symm
    intro i j
    rcases φ.surjective i with ⟨⟨ei, ki⟩, rfl⟩
    rcases φ.surjective j with ⟨⟨ej, kj⟩, rfl⟩
    rcases hlift_k ei ki with ⟨p1, hp1, h1⟩
    rcases htr_yz ei ej with ⟨p0, hp0, h0⟩
    rcases hlift_yz p0 hp0 ei with ⟨p2, hp2, h2⟩
    rcases hlift_k ej kj with ⟨p3, hp3, h3⟩
    refine ⟨p3 * p2 * p1⁻¹, G.mul_mem (G.mul_mem hp3 hp2) (G.inv_mem hp1), ?_⟩
    rw [Perm.mul_apply, Perm.mul_apply, Perm.inv_eq_iff_eq.mpr h1.symm, h2, h0, h3]
  have hsc_congr : ∀ (P : Perm (Fin d × Fin g)) (u v : Fin d × Fin g),
      (Φ P).SameCycle (φ u) (φ v) ↔ P.SameCycle u v := by
    intro P u v
    constructor
    · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
      rw [← map_zpow, hΦ_apply] at hn; exact φ.injective hn
    · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
      rw [← map_zpow, hΦ_apply, hn]
  have hoL_congr : ∀ (P : Perm (Fin d × Fin g)) (u : Fin d × Fin g),
      oL (Φ P) (φ u) = oL P u := by
    intro P u
    simp only [oL]
    refine Finset.card_bij (fun a _ => φ.symm a) ?_ ?_ ?_
    · intro a ha; rw [mem_orbSet] at ha ⊢
      have := (hsc_congr P u (φ.symm a)).mp (by simpa using ha); exact this
    · intro a1 _ a2 _ h; exact φ.symm.injective h
    · intro v hv; refine ⟨φ v, ?_, φ.symm_apply_apply v⟩
      rw [mem_orbSet, hsc_congr]; exact mem_orbSet.mp hv
  have hoL_Y : ∀ (e : Fin d) (k : Fin g), oL Yp (e, k) = g * oL y e := by
    intro e k
    have horb : orbSet Yp (e, k) = orbSet y e ×ˢ Finset.univ := by
      ext ⟨e', k'⟩; simp [mem_orbSet, hYp_sc_iff]
    rw [oL, horb, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm, ← oL]
  have hoL_Z : ∀ (e : Fin d) (k : Fin g), oL Zp (e, k) = g * oL z e := by
    intro e k
    have horb : orbSet Zp (e, k) = orbSet z e ×ˢ Finset.univ := by
      ext ⟨e', k'⟩; simp [mem_orbSet, hZp_sc_iff]
    rw [oL, horb, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm, ← oL]
  have hoL_X0 : ∀ e : Fin d, oL Xp (e, z0) = oL x e := by
    intro e
    simp only [oL]
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro ⟨e', k'⟩ h; rw [mem_orbSet, hXp_sc0] at h; exact mem_orbSet.mpr h.2
    · intro ⟨e1, k1⟩ h1 ⟨e2, k2⟩ h2 heq
      rw [mem_orbSet, hXp_sc0] at h1 h2
      exact Prod.ext heq (h1.1.trans h2.1.symm)
    · intro e' he'; exact ⟨(e', z0), mem_orbSet.mpr ((hXp_sc0 e e' z0).mpr ⟨rfl, mem_orbSet.mp he'⟩), rfl⟩
  have hoL_Xk : ∀ (e : Fin d) (k : Fin g), k ≠ z0 → oL Xp (e, k) = 1 := fun e k hk =>
    (oL_eq_one_iff Xp (e, k)).mpr (hXp_fix e k hk)
  have hmap_fct : ∀ (P : Perm (Fin d × Fin g)) (p : Perm (Fin d)),
      (∀ e k, oL P (e, k) = g * oL p e) →
      fullCycleType (Φ P) = (fullCycleType p).map (g * ·) := by
    intro P p hoL_P
    classical
    ext m
    by_cases hm0 : m = 0
    · subst hm0
      have h1 : (fullCycleType (Φ P)).count 0 = 0 := Multiset.count_eq_zero.mpr (fun h => by
        rcases exists_mem_oL_of_mem_fullCycleType h with ⟨u, hu⟩; exact (oL_pos _ u).ne' hu)
      have h2 : ((fullCycleType p).map (g * ·)).count 0 = 0 := Multiset.count_eq_zero.mpr (fun h => by
        rcases Multiset.mem_map.mp h with ⟨q, hq, h0⟩
        rcases exists_mem_oL_of_mem_fullCycleType hq with ⟨u, hu⟩
        have hq_pos : 0 < q := hu ▸ oL_pos p u
        exact (Nat.mul_pos (by omega : 0 < g) hq_pos).ne' h0)
      rw [h1, h2]
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    apply Nat.eq_of_mul_eq_mul_left hm_pos
    rw [mul_count_fullCycleType]
    have hcard_eq : (Finset.univ.filter (fun u : Fin (d * g) => oL (Φ P) u = m)).card =
        (Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1 = m)).card := by
      refine Finset.card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
      · intro u hu; rw [Finset.mem_filter] at hu ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have h1 := hoL_P (φ.symm u).1 (φ.symm u).2
        rw [Prod.mk.eta] at h1
        rw [← h1, ← hoL_congr, Equiv.apply_symm_apply]
        exact hu.2
      · intro u1 _ u2 _ h; exact φ.symm.injective h
      · intro v hv; rw [Finset.mem_filter] at hv
        refine ⟨φ v, ?_, φ.symm_apply_apply v⟩
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        rw [hoL_congr, hoL_P]; exact hv.2
    rw [hcard_eq]
    by_cases hdvd : g ∣ m
    · rcases hdvd with ⟨q, rfl⟩
      have hfilt : Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1 = g * q) =
          (Finset.univ.filter (fun e : Fin d => oL p e = q)) ×ˢ Finset.univ := by
        ext ⟨e, k⟩; simp [Nat.mul_right_inj (by omega : g ≠ 0)]
      rw [hfilt, Finset.card_product, Finset.card_univ, Fintype.card_fin, ← mul_count_fullCycleType]
      have hcnt : ((fullCycleType p).map (g * ·)).count (g * q) = (fullCycleType p).count q := by
        rw [Multiset.count_map_eq_count' (fun a => g * a) (fullCycleType p)
          (fun a b h => Nat.eq_of_mul_eq_mul_left (by omega) h) q]
      rw [hcnt]; ring
    · have hemp : Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1 = m) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro ⟨e, k⟩ _ h; exact hdvd ⟨oL p e, h.symm⟩
      have hcnt0 : ((fullCycleType p).map (g * ·)).count m = 0 := Multiset.count_eq_zero.mpr (fun h => by
        rcases Multiset.mem_map.mp h with ⟨q, _, hq⟩; exact hdvd ⟨q, hq.symm⟩)
      rw [hemp, Finset.card_empty, hcnt0, mul_zero]
  have hfx' : fullCycleType X = (b.card + c.card - 1) ::ₘ Multiset.replicate (d * g - (b.card + c.card - 1)) 1 := by
    classical
    have hX_add : fullCycleType X = fullCycleType x + Multiset.replicate (d * (g - 1)) 1 := by
      ext m
      by_cases hm0 : m = 0
      · subst hm0
        have h1 : (fullCycleType X).count 0 = 0 := Multiset.count_eq_zero.mpr (fun h => by
          rcases exists_mem_oL_of_mem_fullCycleType h with ⟨u, hu⟩; exact (oL_pos _ u).ne' hu)
        have h2 : (fullCycleType x + Multiset.replicate (d * (g - 1)) 1).count 0 = 0 := by
          simp only [Multiset.count_add, Multiset.count_replicate, one_ne_zero, ↓reduceIte, add_zero]
          exact Multiset.count_eq_zero.mpr (fun h => by
            rcases exists_mem_oL_of_mem_fullCycleType h with ⟨u, hu⟩; exact (oL_pos _ u).ne' hu)
        rw [h1, h2]
      have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      apply Nat.eq_of_mul_eq_mul_left hm_pos
      rw [mul_count_fullCycleType, Multiset.count_add, mul_add, mul_count_fullCycleType]
      have hcard_eq : (Finset.univ.filter (fun u : Fin (d * g) => oL X u = m)).card =
          (Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u = m)).card := by
        refine Finset.card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
        · intro u hu; rw [Finset.mem_filter] at hu ⊢
          exact ⟨Finset.mem_univ _, by rw [← hoL_congr]; simpa using hu.2⟩
        · intro u1 _ u2 _ h; exact φ.symm.injective h
        · intro v hv; rw [Finset.mem_filter] at hv
          exact ⟨φ v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hoL_congr]; exact hv.2⟩, φ.symm_apply_apply v⟩
      rw [hcard_eq]
      by_cases hm1 : m = 1
      · subst hm1
        have hpart : Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u = 1) =
            ((Finset.univ.filter (fun e : Fin d => oL x e = 1)) ×ˢ ({z0} : Finset (Fin g))) ∪
            (Finset.univ ×ˢ (Finset.univ.erase z0)) := by
          ext ⟨e, k⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_product,
            Finset.mem_singleton, Finset.mem_erase]
          by_cases hk : k = z0
          · subst hk; simp [hoL_X0]
          · simp [hk, hoL_Xk e k hk]
        rw [hpart, Finset.card_union_of_disjoint, Finset.card_product, Finset.card_product,
          Finset.card_singleton, mul_one, Finset.card_univ, Fintype.card_fin,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          Multiset.count_replicate_self, one_mul]
        rw [Finset.disjoint_left]; intro ⟨e, k⟩ h1 h2
        simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_erase] at h1 h2
        exact h2.2.1 h1.2
      · have hfilt : Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u = m) =
            (Finset.univ.filter (fun e : Fin d => oL x e = m)) ×ˢ ({z0} : Finset (Fin g)) := by
          ext ⟨e, k⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_singleton]
          by_cases hk : k = z0
          · subst hk; simp [hoL_X0]
          · simp [hk, hoL_Xk e k hk, Ne.symm hm1]
        rw [hfilt, Finset.card_product, Finset.card_singleton, mul_one, Multiset.count_replicate,
          if_neg (Ne.symm hm1), mul_zero, add_zero]
    rw [hX_add, hfx, Multiset.cons_add, ← Multiset.replicate_add]
    congr 1
    have hkd : b.card + c.card - 1 ≤ d := by
      have h1 := congrArg Multiset.sum hfx
      have hsumx : (fullCycleType x).sum = d := by
        simp only [fullCycleType, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
        have := cycleType_sum_le x; omega
      rw [hsumx] at h1; simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one] at h1; omega
    have : d - (b.card + c.card - 1) + d * (g - 1) = d * g - (b.card + c.card - 1) := by
      have hdg : d + d * (g - 1) = d * g := by
        calc d + d * (g - 1) = d * 1 + d * (g - 1) := by ring
          _ = d * (1 + (g - 1)) := by rw [← Nat.mul_add]
          _ = d * g := by congr 1; omega
      omega
    rw [this]
  have hcard_map : (b.map (g * ·)).card + (c.map (g * ·)).card - 1 = b.card + c.card - 1 := by simp
  refine ⟨X, Y, Z, φ (gf, z0), hXYZ', htr', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcard_map, hoL_congr, hoL_X0, hgoL]
  · rw [hcard_map]; exact hfx'
  · rw [← hfy]; exact hmap_fct Yp y hoL_Y
  · rw [← hfz]; exact hmap_fct Zp z hoL_Z
  · intro u
    rcases φ.surjective u with ⟨⟨e, k⟩, rfl⟩
    rcases hyf e with ⟨w, hw1, hw2⟩
    refine ⟨φ (w, glast), (hsc_congr Yp _ _).mpr ((hYp_sc_iff e w k glast).mpr hw1), ?_⟩
    have hYw : Y (φ (w, glast)) = φ (y w, z0) := by
      rw [show Y = Φ Yp from rfl, hΦ_apply]
      congr 1
      change (if h : glast.val + 1 < g then (w, ⟨glast.val + 1, h⟩) else (y w, z0)) = (y w, z0)
      rw [dif_neg hnot_glast]
    rw [hYw, hsc_congr, hXp_sc0]; exact ⟨rfl, hw2⟩
  · intro u
    rcases φ.surjective u with ⟨⟨e, k⟩, rfl⟩
    rcases hzf e with ⟨w, hw1, hw2⟩
    refine ⟨φ (w, glast), (hsc_congr Zp _ _).mpr ((hZp_sc_iff e w k glast).mpr hw1), ?_⟩
    have hYw : Y (φ (w, glast)) = φ (y w, z0) := by
      rw [show Y = Φ Yp from rfl, hΦ_apply]
      congr 1
      change (if h : glast.val + 1 < g then (w, ⟨glast.val + 1, h⟩) else (y w, z0)) = (y w, z0)
      rw [dif_neg hnot_glast]
    rw [hYw, hsc_congr, hXp_sc0]; exact ⟨rfl, hw2⟩

private lemma universal_multiTree_step_ge3 {d xb yc : ℕ} {b c : Multiset ℕ}
    (hb3 : 3 ≤ b.card) (hc3 : 3 ≤ c.card)
    (hbpos : ∀ x ∈ b, 0 < x) (hcpos : ∀ x ∈ c, 0 < x)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hg1 : (b + c).gcd = 1) (hle : b.card + c.card - 1 ≤ d)
    (hxb_in : xb ∈ b) (hxb_b : ∀ y ∈ b, xb ≤ y) (hxb_c : ∀ y ∈ c, xb ≤ y)
    (hyc_in : yc ∈ c) (hxb_lt : xb < yc) :
    ∃ y ∈ c, xb < y ∧
      ((b.erase xb) + ((y - xb) ::ₘ (c.erase y))).gcd * (b.card + c.card - 2) ≤ d - xb := by
  set b_rest := b.erase xb
  have hbr_sum : b_rest.sum = d - xb := by
    have := congrArg Multiset.sum (Multiset.cons_erase hxb_in)
    rw [hbsum, Multiset.sum_cons] at this
    dsimp only [b_rest]; omega
  have hbr_card : b_rest.card = b.card - 1 := Multiset.card_erase_of_mem hxb_in
  set c1 := (yc - xb) ::ₘ (c.erase yc)
  set g1 := (b_rest + c1).gcd
  by_cases h1 : g1 * (b.card + c.card - 2) ≤ d - xb
  · exact ⟨yc, hyc_in, hxb_lt, h1⟩
  · have hxb_gap : xb ≤ d + 2 - (b.card + c.card) :=
      multiset_min_le_gap (by omega) (by omega) hbsum hcsum hle hxb_b hxb_c
    have hg1_ge2 : 2 ≤ g1 := by
      have hg1_pos : 0 < g1 := multiset_gcd_pos (by simp [c1]) (fun z hz => by
        rcases Multiset.mem_add.mp hz with h | h
        · exact hbpos z (Multiset.mem_of_mem_erase h)
        · rcases Multiset.mem_cons.mp h with rfl | h'
          · omega
          · exact hcpos z (Multiset.mem_of_mem_erase h'))
      by_contra hlt; have hg1_1 : g1 = 1 := by omega
      rw [hg1_1, one_mul] at h1; omega
    have hce_ne : c.erase yc ≠ 0 := by
      intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hyc_in] at this; simp at this; omega
    rcases Multiset.exists_mem_of_ne_zero hce_ne with ⟨y2, hy2_er⟩
    have hy2_in : y2 ∈ c := Multiset.mem_of_mem_erase hy2_er
    have hg1_dvd_br : ∀ z ∈ b_rest, g1 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hz))
    have hg1_dvd_c1 : ∀ z ∈ c.erase yc, g1 ∣ z := fun z hz =>
      Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hz)))
    have hg1_dvd_sub1 : g1 ∣ yc - xb := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
    have hg1_ndvd_xb : ¬ g1 ∣ xb := by
      intro hdvd
      have hdvd_yc : g1 ∣ yc := by
        have : yc = (yc - xb) + xb := by omega
        rw [this]; exact Nat.dvd_add hg1_dvd_sub1 hdvd
      have hall : ∀ z ∈ b + c, g1 ∣ z := by
        intro z hz
        rcases Multiset.mem_add.mp hz with h | h
        · by_cases hzx : z = xb; rwa [hzx]; exact hg1_dvd_br z ((Multiset.mem_erase_of_ne hzx).mpr h)
        · by_cases hzy : z = yc; rwa [hzy]; exact hg1_dvd_c1 z ((Multiset.mem_erase_of_ne hzy).mpr h)
      have h1' : g1 ∣ (b + c).gcd := Multiset.dvd_gcd.mpr hall
      rw [hg1] at h1'; have := Nat.le_of_dvd (by decide) h1'; omega
    have hxb_lt2 : xb < y2 := by
      have hle2 : xb ≤ y2 := hxb_c y2 hy2_in
      have hne2 : y2 ≠ xb := fun h => hg1_ndvd_xb (h ▸ hg1_dvd_c1 y2 hy2_er)
      omega
    set c2 := (y2 - xb) ::ₘ (c.erase y2)
    set g2 := (b_rest + c2).gcd
    by_cases h2 : g2 * (b.card + c.card - 2) ≤ d - xb
    · exact ⟨y2, hy2_in, hxb_lt2, h2⟩
    · exfalso
      have hg2_ge2 : 2 ≤ g2 := by
        have hg2_pos : 0 < g2 := multiset_gcd_pos (by simp [c2]) (fun z hz => by
          rcases Multiset.mem_add.mp hz with h | h
          · exact hbpos z (Multiset.mem_of_mem_erase h)
          · rcases Multiset.mem_cons.mp h with rfl | h'
            · omega
            · exact hcpos z (Multiset.mem_of_mem_erase h'))
        by_contra hlt; have hg2_1 : g2 = 1 := by omega
        rw [hg2_1, one_mul] at h2; omega
      have hg2_dvd_br : ∀ z ∈ b_rest, g2 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hz))
      have hg2_dvd_c2 : ∀ z ∈ c.erase y2, g2 ∣ z := fun z hz =>
        Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hz)))
      have hcop : Nat.Coprime g1 g2 := by
        rw [Nat.Coprime]
        apply Nat.eq_one_of_dvd_one
        set p := Nat.gcd g1 g2
        have hp1 : p ∣ g1 := Nat.gcd_dvd_left g1 g2
        have hp2 : p ∣ g2 := Nat.gcd_dvd_right g1 g2
        have hp_yc : p ∣ yc := dvd_trans hp2 (hg2_dvd_c2 yc (erase_mem_swap hyc_in hy2_er))
        have hp_xb : p ∣ xb := by
          have hsub : p ∣ yc - xb := dvd_trans hp1 hg1_dvd_sub1
          have : xb = yc - (yc - xb) := by omega
          rw [this]; exact Nat.dvd_sub hp_yc hsub
        have hall : ∀ z ∈ b + c, p ∣ z := by
          intro z hz
          rcases Multiset.mem_add.mp hz with h | h
          · by_cases hzx : z = xb; rwa [hzx]; exact dvd_trans hp1 (hg1_dvd_br z ((Multiset.mem_erase_of_ne hzx).mpr h))
          · by_cases hzy : z = yc; rwa [hzy]; exact dvd_trans hp1 (hg1_dvd_c1 z ((Multiset.mem_erase_of_ne hzy).mpr h))
        rw [← hg1]; exact Multiset.dvd_gcd.mpr hall
      have hbr_ge : b_rest.card * (g1 * g2) ≤ b_rest.sum := by
        apply multiset_sum_ge_mul_card
        intro z hz
        exact Nat.le_of_dvd (hbpos z (Multiset.mem_of_mem_erase hz)) (hcop.mul_dvd_of_dvd_of_dvd (hg1_dvd_br z hz) (hg2_dvd_br z hz))
      set c_rem := (c.erase yc).erase y2
      have hcr_card : c_rem.card = c.card - 2 := by
        dsimp only [c_rem]
        rw [Multiset.card_erase_of_mem hy2_er, Multiset.card_erase_of_mem hyc_in]
        simp only [Nat.pred_eq_sub_one]; omega
      have hcr_ge : c_rem.card * (g1 * g2) ≤ c_rem.sum := by
        apply multiset_sum_ge_mul_card
        intro z hz
        have hz1 : z ∈ c.erase yc := Multiset.mem_of_mem_erase hz
        have hzc : z ∈ c := Multiset.mem_of_mem_erase hz1
        have hz2 : z ∈ c.erase y2 := by
          have h1' := Multiset.cons_erase hy2_er
          have h2' := Multiset.cons_erase hyc_in
          have h3' : c = y2 ::ₘ yc ::ₘ c_rem := by
            rw [← h2', ← h1', Multiset.cons_swap]
          have h4' : c.erase y2 = yc ::ₘ c_rem := by rw [h3', Multiset.erase_cons_head]
          rw [h4']; exact Multiset.mem_cons_of_mem hz
        exact Nat.le_of_dvd (hcpos z hzc) (hcop.mul_dvd_of_dvd_of_dvd (hg1_dvd_c1 z hz1) (hg2_dvd_c2 z hz2))
      have hcr_sum_le : c_rem.sum + 2 ≤ d - xb := by
        have h1' := congrArg Multiset.sum (Multiset.cons_erase hy2_er)
        have h2' := congrArg Multiset.sum (Multiset.cons_erase hyc_in)
        rw [hcsum, Multiset.sum_cons] at h2'
        rw [Multiset.sum_cons] at h1'
        have hyc_pos := hcpos yc hyc_in
        dsimp only [c_rem]; omega
      have hsum_ineq : (b.card + c.card - 3) * (g1 * g2) + 2 ≤ 2 * (d - xb) := by
        have hA : (b.card - 1) * (g1 * g2) ≤ d - xb := by rwa [hbr_card, hbr_sum] at hbr_ge
        have hB : (c.card - 2) * (g1 * g2) + 2 ≤ d - xb := by
          rw [hcr_card] at hcr_ge; omega
        have hC : (b.card + c.card - 3) * (g1 * g2) = (b.card - 1) * (g1 * g2) + (c.card - 2) * (g1 * g2) := by
          rw [← Nat.add_mul]; congr 1; omega
        omega
      have hne_g : g1 ≠ g2 := by
        intro heq
        have : g1 ∣ Nat.gcd g1 g1 := by rw [Nat.gcd_self]
        rw [Nat.Coprime, ← heq] at hcop
        rw [hcop] at this
        have := Nat.le_of_dvd (by decide) this; omega
      set mn := min g1 g2
      have hmn_pos : 0 < mn := by omega
      have h3mn : 3 * mn ≤ g1 * g2 := by
        by_cases hle' : g1 ≤ g2
        · have hmn_eq : mn = g1 := min_eq_left hle'
          have hg2_3 : 3 ≤ g2 := by omega
          rw [hmn_eq, mul_comm 3 g1]; exact Nat.mul_le_mul_left g1 hg2_3
        · have hmn_eq : mn = g2 := min_eq_right (le_of_not_ge hle')
          have hg1_3 : 3 ≤ g1 := by omega
          rw [hmn_eq]; exact Nat.mul_le_mul_right g2 hg1_3
      have hmn_lt : d - xb < mn * (b.card + c.card - 2) := by
        by_cases hle' : g1 ≤ g2
        · have hmn_eq : mn = g1 := min_eq_left hle'
          rw [hmn_eq]; omega
        · have hmn_eq : mn = g2 := min_eq_right (le_of_not_ge hle')
          rw [hmn_eq]; omega
      have hcontra : 3 * mn * (b.card + c.card - 3) < 2 * mn * (b.card + c.card - 2) := by
        have hL : (b.card + c.card - 3) * (3 * mn) ≤ (b.card + c.card - 3) * (g1 * g2) :=
          Nat.mul_le_mul_left _ h3mn
        have hL' : 3 * mn * (b.card + c.card - 3) = (b.card + c.card - 3) * (3 * mn) := by ring
        have hR' : 2 * mn * (b.card + c.card - 2) = 2 * (mn * (b.card + c.card - 2)) := by ring
        omega
      have hcontra2 : mn * (3 * (b.card + c.card - 3)) < mn * (2 * (b.card + c.card - 2)) := by
        calc mn * (3 * (b.card + c.card - 3)) = 3 * mn * (b.card + c.card - 3) := by ring
          _ < 2 * mn * (b.card + c.card - 2) := hcontra
          _ = mn * (2 * (b.card + c.card - 2)) := by ring
      have hcontra3 : 3 * (b.card + c.card - 3) < 2 * (b.card + c.card - 2) :=
        Nat.lt_of_mul_lt_mul_left hcontra2
      omega

private lemma universal_multiTree (n : ℕ) :
    ∀ {d : ℕ} {b c : Multiset ℕ},
    b.card + c.card = n →
    b ≠ 0 → c ≠ 0 →
    (∀ x ∈ b, 0 < x) → (∀ x ∈ c, 0 < x) →
    b.sum = d → c.sum = d →
    (b + c).gcd * (b.card + c.card - 1) ≤ d →
    HasMultiTree d b c := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h_gcd1 : ∀ {d : ℕ} {b c : Multiset ℕ},
        b.card + c.card = n →
        b ≠ 0 → c ≠ 0 →
        (∀ x ∈ b, 0 < x) → (∀ x ∈ c, 0 < x) →
        b.sum = d → c.sum = d →
        (b + c).gcd = 1 → b.card + c.card - 1 ≤ d →
        HasMultiTree d b c := by
      intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgcd hle
      have hb_pos_c : 1 ≤ b.card := Multiset.card_pos.mpr hb0
      have hc_pos_c : 1 ≤ c.card := Multiset.card_pos.mpr hc0
      by_cases hb1 : b.card = 1
      · rcases Multiset.card_eq_one.mp hb1 with ⟨bv, rfl⟩
        have hbv : bv = d := by simpa using hbsum
        subst bv
        have hn1 : 1 + c.card = n := by simpa using hn
        by_cases hc1 : c.card = 1
        · rcases Multiset.card_eq_one.mp hc1 with ⟨cv, rfl⟩
          have hcv : cv = d := by simpa using hcsum
          subst cv
          have hd1 : d = 1 := by
            have hdvd : d ∣ ({d} + {d} : Multiset ℕ).gcd := Multiset.dvd_gcd.mpr (fun x hx => by
              simp only [Multiset.mem_add, Multiset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> exact dvd_refl _)
            rw [hgcd] at hdvd
            have hd_pos : 0 < d := hbpos d (by simp)
            have := Nat.le_of_dvd (by decide) hdvd
            omega
          subst hd1; exact multiTree_base_one
        · rcases Multiset.exists_mem_of_ne_zero hc0 with ⟨c0, hc0_in⟩
          set c_rest := c.erase c0
          have hcr_ne : c_rest ≠ 0 := by
            intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hc0_in] at this; simp at this; omega
          have hcr_pos : ∀ x ∈ c_rest, 0 < x := fun x hx => hcpos x (Multiset.mem_of_mem_erase hx)
          have hcr_sum : c_rest.sum = d - c0 := by
            have := congrArg Multiset.sum (Multiset.cons_erase hc0_in)
            rw [hcsum, Multiset.sum_cons] at this; dsimp only [c_rest]; omega
          have hc0_lt : c0 < d := by
            rcases Multiset.exists_mem_of_ne_zero hcr_ne with ⟨z, hz⟩
            have h1 := Multiset.le_sum_of_mem hz; have h2 := hcr_pos z hz; omega
          have hcr_card : c_rest.card = c.card - 1 := Multiset.card_erase_of_mem hc0_in
          have hgd' : ({d - c0} + c_rest).gcd * (({d - c0} : Multiset ℕ).card + c_rest.card - 1) ≤ d - c0 := by
            have h1 : c_rest.card * ({d - c0} + c_rest).gcd ≤ c_rest.sum :=
              multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hcr_pos z hz)
                (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))))
            simp only [Multiset.card_singleton]; rw [hcr_sum] at h1
            have : 1 + c_rest.card - 1 = c_rest.card := by omega
            rw [this, mul_comm]; exact h1
          have hsub := ih (n - 1) (by omega) (d := d - c0) (b := {d - c0}) (c := c_rest)
            (by simp [hcr_card]; omega) (by simp) hcr_ne (by intro x hx; simp at hx; omega) hcr_pos
            (by simp) hcr_sum hgd'
          have hsub_s := multiTree_symm hsub
          have hcr_le : c_rest.card + (0 : Multiset ℕ).card ≤ d - c0 := by
            have := multiset_sum_ge_mul_card (m := 1) (s := c_rest) (fun z hz => hcr_pos z hz)
            simp [hcr_sum] at this ⊢; omega
          have hatt := multiTree_attach_white (d := d - c0) (m := c0) (y0 := d) (b := c_rest) (c := 0)
            (hcpos c0 hc0_in) hc0_lt hcr_le hsub_s
          have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
          rwa [Multiset.cons_erase hc0_in] at hres
      · by_cases hc1 : c.card = 1
        · rcases Multiset.card_eq_one.mp hc1 with ⟨cv, rfl⟩
          have hcv : cv = d := by simpa using hcsum
          subst cv
          have hn1 : b.card + 1 = n := by simpa using hn
          rcases Multiset.exists_mem_of_ne_zero hb0 with ⟨b0, hb0_in⟩
          set b_rest := b.erase b0
          have hbr_ne : b_rest ≠ 0 := by
            intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hb0_in] at this; simp at this; omega
          have hbr_pos : ∀ x ∈ b_rest, 0 < x := fun x hx => hbpos x (Multiset.mem_of_mem_erase hx)
          have hbr_sum : b_rest.sum = d - b0 := by
            have := congrArg Multiset.sum (Multiset.cons_erase hb0_in)
            rw [hbsum, Multiset.sum_cons] at this; dsimp only [b_rest]; omega
          have hb0_lt : b0 < d := by
            rcases Multiset.exists_mem_of_ne_zero hbr_ne with ⟨z, hz⟩
            have h1 := Multiset.le_sum_of_mem hz; have h2 := hbr_pos z hz; omega
          have hbr_card : b_rest.card = b.card - 1 := Multiset.card_erase_of_mem hb0_in
          have hgd' : (b_rest + {d - b0}).gcd * (b_rest.card + ({d - b0} : Multiset ℕ).card - 1) ≤ d - b0 := by
            have h1 : b_rest.card * (b_rest + {d - b0}).gcd ≤ b_rest.sum :=
              multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hbr_pos z hz)
                (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hz))))
            simp only [Multiset.card_singleton]; rw [hbr_sum] at h1
            have : b_rest.card + 1 - 1 = b_rest.card := by omega
            rw [this, mul_comm]; exact h1
          have hsub := ih (n - 1) (by omega) (d := d - b0) (b := b_rest) (c := {d - b0})
            (by simp [hbr_card]; omega) hbr_ne (by simp) hbr_pos (by intro x hx; simp at hx; omega)
            hbr_sum (by simp) hgd'
          have hbr_le : b_rest.card + (0 : Multiset ℕ).card ≤ d - b0 := by
            have := multiset_sum_ge_mul_card (m := 1) (s := b_rest) (fun z hz => hbr_pos z hz)
            simp [hbr_sum] at this ⊢; omega
          have hatt := multiTree_attach_white (d := d - b0) (m := b0) (y0 := d) (b := b_rest) (c := 0)
            (hbpos b0 hb0_in) hb0_lt hbr_le hsub
          have hres := multiTree_cast (d' := d) (by omega) hatt
          rwa [Multiset.cons_erase hb0_in] at hres
        · -- Both b.card >= 2 and c.card >= 2!
          have hb2 : 2 ≤ b.card := by omega
          have hc2 : 2 ≤ c.card := by omega
          have hcase_card2 : ∀ {b' c' : Multiset ℕ},
              b'.card = 2 → 2 ≤ c'.card → b'.card + c'.card = n →
              (∀ x ∈ b', 0 < x) → (∀ x ∈ c', 0 < x) →
              b'.sum = d → c'.sum = d → (b' + c').gcd = 1 → b'.card + c'.card - 1 ≤ d →
              HasMultiTree d b' c' := by
            intro b' c' hb'2 hc'2 hn' hb'pos hc'pos hb'sum hc'sum hgcd' hle'
            rcases Multiset.card_eq_two.mp hb'2 with ⟨u1, u2, rfl⟩
            have hord : ∃ b1 b2 : ℕ, ({u1, u2} : Multiset ℕ) = {b1, b2} ∧ b1 ≤ b2 := by
              by_cases h12 : u1 ≤ u2
              · exact ⟨u1, u2, rfl, h12⟩
              · exact ⟨u2, u1, Multiset.pair_comm u1 u2, by omega⟩
            rcases hord with ⟨b1, b2, hpair, hb12⟩
            rw [hpair] at hb'pos hb'sum hgcd' hle' hn' ⊢
            have hn'' : 2 + c'.card = n := by simpa using hn'
            have hle'' : 2 + c'.card - 1 ≤ d := by simpa using hle'
            have hc'_ne : c' ≠ 0 := Multiset.card_pos.mp (by omega)
            rcases multiset_max_exists hc'_ne with ⟨cmax, hcmax_in, hcmax_ge⟩
            have hb1_pos : 0 < b1 := hb'pos b1 (by simp)
            have hb2_pos : 0 < b2 := hb'pos b2 (by simp)
            have hb12_sum : b1 + b2 = d := by simpa using hb'sum
            by_cases hlt_max : b1 < cmax
            · set c_er := c'.erase cmax
              set c2 := (cmax - b1) ::ₘ c_er
              have hc2_sum : c2.sum = d - b1 := by
                have := congrArg Multiset.sum (Multiset.cons_erase hcmax_in)
                rw [hc'sum, Multiset.sum_cons] at this; simp only [c2, c_er, Multiset.sum_cons]; omega
              have hc2_pos : ∀ z ∈ c2, 0 < z := fun z hz => by
                rcases Multiset.mem_cons.mp hz with rfl | h'
                · omega
                · exact hc'pos z (Multiset.mem_of_mem_erase h')
              have hc2_card : c2.card = c'.card := by
                simp only [c2, Multiset.card_cons, c_er, Multiset.card_erase_of_mem hcmax_in, Nat.pred_eq_sub_one]; omega
              have hgd2 : ({b2} + c2).gcd * (({b2} : Multiset ℕ).card + c2.card - 1) ≤ d - b1 := by
                have h1 : c2.card * ({b2} + c2).gcd ≤ c2.sum :=
                  multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hc2_pos z hz)
                    (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))))
                simp only [Multiset.card_singleton]; rw [hc2_sum] at h1
                have : 1 + c2.card - 1 = c2.card := by omega
                rw [this, mul_comm]; exact h1
              have hsub := ih (n - 1) (by omega) (d := d - b1) (b := {b2}) (c := c2)
                (by simp [hc2_card]; omega) (by simp) (by simp [c2])
                (fun z hz => by simp at hz; omega) hc2_pos (by simp; omega) hc2_sum hgd2
              have hle_att : ({b2} : Multiset ℕ).card + c_er.card ≤ d - b1 := by
                have h1 := multiset_sum_ge_mul_card (m := 1) (s := c2) (fun z hz => hc2_pos z hz)
                simp only [mul_one, hc2_sum, c2, Multiset.card_cons] at h1
                simp only [Multiset.card_singleton]; omega
              have hatt := multiTree_attach_white (d := d - b1) (m := b1) (y0 := cmax) (b := {b2}) (c := c_er)
                hb1_pos hlt_max hle_att hsub
              have hres := multiTree_cast (d' := d) (by omega) hatt
              have hbe : (b1 ::ₘ ({b2} : Multiset ℕ)) = {b1, b2} := rfl
              rw [hbe, Multiset.cons_erase hcmax_in] at hres; exact hres
            · -- cmax <= b1 <= b2!
              rcases multiset_min_exists hc'_ne with ⟨x, hx_in, hx_le⟩
              set c_er := c'.erase x
              have hcer_ne : c_er ≠ 0 := by
                intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hx_in] at this; simp at this; omega
              have hcer_pos : ∀ z ∈ c_er, 0 < z := fun z hz => hc'pos z (Multiset.mem_of_mem_erase hz)
              have hcer_sum : c_er.sum = d - x := by
                have := congrArg Multiset.sum (Multiset.cons_erase hx_in)
                rw [hc'sum, Multiset.sum_cons] at this; dsimp only [c_er]; omega
              have hcer_card : c_er.card = c'.card - 1 := Multiset.card_erase_of_mem hx_in
              have hx_lt_b2 : x < b2 := by
                by_contra hge
                have hxe : x = b2 := by have := hx_le cmax hcmax_in; omega
                have hb1e : b1 = b2 := by have := hx_le cmax hcmax_in; omega
                have hcall : ∀ z ∈ c', z = b2 := fun z hz => by
                  have := hx_le z hz; have := hcmax_ge z hz; omega
                have hcs : c'.sum = c'.card * b2 := by
                  have h1 : c' = Multiset.replicate c'.card b2 := Multiset.eq_replicate.mpr ⟨rfl, hcall⟩
                  conv_lhs => rw [h1]; simp [smul_eq_mul]
                have hgcd_all : b2 ∣ ({b1, b2} + c').gcd := Multiset.dvd_gcd.mpr (fun z hz => by
                  rcases Multiset.mem_add.mp hz with h | h
                  · simp at h; rcases h with rfl | rfl
                    · rw [hb1e]
                    · exact dvd_refl _
                  · rw [hcall z h])
                rw [hgcd'] at hgcd_all
                have hb2_1 : b2 = 1 := by have := Nat.le_of_dvd (by decide) hgcd_all; omega
                rw [hb2_1] at hb1e hcs hb12_sum hle'; simp at hle' hcs hb12_sum; omega
              have hx_le_gap : x ≤ d + 2 - (2 + c'.card) :=
                multiset_min_le_gap (b := {b1, b2}) (c := c') (by simp) hc'2 (by simp; omega) hc'sum
                  (by simp at hle' ⊢; omega) (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> have := hx_le cmax hcmax_in <;> omega) hx_le
              have htry_b2 : (({b1, b2 - x} : Multiset ℕ) + c_er).gcd * (2 + c_er.card - 1) ≤ d - x → HasMultiTree d {b1, b2} c' := by
                intro hgd1
                have hsub := ih (n - 1) (by omega) (d := d - x) (b := {b1, b2 - x}) (c := c_er)
                  (by simp [hcer_card]; omega) (by simp) hcer_ne
                  (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> omega) hcer_pos
                  (by simp; omega) hcer_sum (by simpa using hgd1)
                have hsub_s := multiTree_symm hsub
                have hpair_sw : ({b1, b2 - x} : Multiset ℕ) = (b2 - x) ::ₘ {b1} := Multiset.pair_comm _ _
                rw [hpair_sw] at hsub_s
                have hatt := multiTree_attach_white (d := d - x) (m := x) (y0 := b2) (b := c_er) (c := {b1})
                  (hc'pos x hx_in) hx_lt_b2 (by simp [hcer_card]; omega) hsub_s
                have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
                have hbe : (b2 ::ₘ ({b1} : Multiset ℕ)) = {b1, b2} := Multiset.pair_comm _ _
                rw [hbe, Multiset.cons_erase hx_in] at hres; exact hres
              by_cases hgd1 : (({b1, b2 - x} : Multiset ℕ) + c_er).gcd * (2 + c_er.card - 1) ≤ d - x
              · exact htry_b2 hgd1
              · -- Must have 3 <= c'.card and every z in c_er equals g1, hence x < g1 <= b1 and peeling from b1 works!
                set g1 := (({b1, b2 - x} : Multiset ℕ) + c_er).gcd
                have hgd1_gt : d - x < g1 * (2 + c_er.card - 1) := Nat.lt_of_not_le hgd1
                have hg1_pos : 0 < g1 := multiset_gcd_pos (by simp) (fun z hz => by
                  rcases Multiset.mem_add.mp hz with h | h
                  · simp at h; rcases h with rfl | rfl <;> omega
                  · exact hcer_pos z h)
                have hg1_dvd_cer : ∀ z ∈ c_er, g1 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))
                have hg1_ge : c_er.card * g1 ≤ d - x := by
                  rw [← hcer_sum]; exact multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg1_dvd_cer z hz))
                have hg1_dvd_sum : g1 ∣ d - x := by
                  have h1 : g1 ∣ b1 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have h2 : g1 ∣ b2 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have : d - x = b1 + (b2 - x) := by omega
                  rw [this]; exact Nat.dvd_add h1 h2
                have hcer_eq_g1 : d - x = c_er.card * g1 := by
                  rcases hg1_dvd_sum with ⟨q, hq⟩
                  have hq1 : c_er.card ≤ q := Nat.le_of_mul_le_mul_left (by rw [mul_comm, ← hq]; exact hg1_ge) hg1_pos
                  have hq2 : q < c_er.card + 1 := by
                    have : g1 * q < g1 * (2 + c_er.card - 1) := by rw [← hq]; exact hgd1_gt
                    have := Nat.lt_of_mul_lt_mul_left this; omega
                  have hqe : q = c_er.card := by omega
                  rw [hq, hqe, mul_comm]
                have hall_g1 : ∀ z ∈ c_er, z = g1 := by
                  intro z hz
                  have hz_ge : g1 ≤ z := Nat.le_of_dvd (hcer_pos z hz) (hg1_dvd_cer z hz)
                  by_contra hne
                  have hz_gt : g1 + 1 ≤ z := by omega
                  have hrest := multiset_sum_ge_mul_card (s := c_er.erase z) (m := g1)
                    (fun w hw => Nat.le_of_dvd (hcer_pos w (Multiset.mem_of_mem_erase hw))
                      (hg1_dvd_cer w (Multiset.mem_of_mem_erase hw)))
                  have hs := congrArg Multiset.sum (Multiset.cons_erase hz)
                  have hc' := Multiset.card_erase_of_mem hz
                  rw [hc', Nat.pred_eq_sub_one] at hrest
                  rw [hcer_sum, hcer_eq_g1, Multiset.sum_cons] at hs
                  have : c_er.card * g1 = (c_er.card - 1) * g1 + g1 := by
                    have h1 : 1 ≤ c_er.card := Multiset.card_pos.mpr hcer_ne
                    conv_lhs => rw [(by omega : c_er.card = (c_er.card - 1) + 1)]
                    rw [Nat.add_mul, one_mul]
                  omega
                have hg1_ndvd_x : ¬ g1 ∣ x := by
                  intro hdx
                  have hdb1 : g1 ∣ b1 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have hdb2x : g1 ∣ b2 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have hdb2 : g1 ∣ b2 := by
                    have : b2 = (b2 - x) + x := by omega
                    rw [this]; exact Nat.dvd_add hdb2x hdx
                  have hall : ∀ z ∈ ({b1, b2} : Multiset ℕ) + c', g1 ∣ z := by
                    intro z hz
                    rcases Multiset.mem_add.mp hz with h | h
                    · simp at h; rcases h with rfl | rfl
                      · exact hdb1
                      · exact hdb2
                    · by_cases hzx : z = x
                      · rwa [hzx]
                      · exact hg1_dvd_cer z ((Multiset.mem_erase_of_ne hzx).mpr h)
                  have h1 := Multiset.dvd_gcd.mpr hall; rw [hgcd'] at h1
                  have hg1_1 : g1 = 1 := by have := Nat.le_of_dvd (by decide) h1; omega
                  rw [hg1_1, one_mul] at hgd1_gt; omega
                have hx_lt_b1 : x < b1 := by
                  rcases Multiset.exists_mem_of_ne_zero hcer_ne with ⟨z0, hz0⟩
                  have hz0_eq : z0 = g1 := hall_g1 z0 hz0
                  have hz0_in : z0 ∈ c' := Multiset.mem_of_mem_erase hz0
                  have hle1 : x ≤ g1 := hz0_eq ▸ hx_le z0 hz0_in
                  have hne1 : x ≠ g1 := fun h => hg1_ndvd_x (h ▸ dvd_refl g1)
                  have hle2 : g1 ≤ b1 := le_trans (hz0_eq ▸ hcmax_ge z0 hz0_in) (le_of_not_gt hlt_max)
                  omega
                set g2 := (({b2, b1 - x} : Multiset ℕ) + c_er).gcd
                have hgd2 : g2 * (2 + c_er.card - 1) ≤ d - x := by
                  by_contra h2
                  have h2_gt : d - x < g2 * (2 + c_er.card - 1) := Nat.lt_of_not_le h2
                  have hg2_dvd_cer : ∀ z ∈ c_er, g2 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))
                  have hg2_ge : c_er.card * g2 ≤ d - x := by
                    rw [← hcer_sum]; exact multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg2_dvd_cer z hz))
                  have hg2_dvd_sum : g2 ∣ d - x := by
                    have h1 : g2 ∣ b2 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                    have h2' : g2 ∣ b1 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                    have : d - x = b2 + (b1 - x) := by omega
                    rw [this]; exact Nat.dvd_add h1 h2'
                  rcases hg2_dvd_sum with ⟨q, hq⟩
                  have hg2_pos : 0 < g2 := multiset_gcd_pos (by simp) (fun z hz => by
                    rcases Multiset.mem_add.mp hz with h | h
                    · simp at h; rcases h with rfl | rfl <;> omega
                    · exact hcer_pos z h)
                  have hq1 : c_er.card ≤ q := Nat.le_of_mul_le_mul_left (by rw [mul_comm, ← hq]; exact hg2_ge) hg2_pos
                  have hq2 : q < c_er.card + 1 := by
                    have : g2 * q < g2 * (2 + c_er.card - 1) := by rw [← hq]; exact h2_gt
                    have := Nat.lt_of_mul_lt_mul_left this; omega
                  have hcer_eq_g2 : d - x = c_er.card * g2 := by rw [hq, (by omega : q = c_er.card), mul_comm]
                  have hg12 : g1 = g2 := Nat.eq_of_mul_eq_mul_left (Multiset.card_pos.mpr hcer_ne) (hcer_eq_g1.symm.trans hcer_eq_g2)
                  have hdb2 : g1 ∣ b2 := hg12 ▸ Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have hdb2x : g1 ∣ b2 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have : x = b2 - (b2 - x) := by omega
                  exact hg1_ndvd_x (this ▸ Nat.dvd_sub hdb2 hdb2x)
                have hsub := ih (n - 1) (by omega) (d := d - x) (b := {b2, b1 - x}) (c := c_er)
                  (by simp [hcer_card]; omega) (by simp) hcer_ne
                  (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> omega) hcer_pos
                  (by simp; omega) hcer_sum
                  (by change g2 * (({b2, b1 - x} : Multiset ℕ).card + c_er.card - 1) ≤ d - x; simpa using hgd2)
                have hsub_s := multiTree_symm hsub
                have hpair_sw : ({b2, b1 - x} : Multiset ℕ) = (b1 - x) ::ₘ {b2} := Multiset.pair_comm _ _
                rw [hpair_sw] at hsub_s
                have hatt := multiTree_attach_white (d := d - x) (m := x) (y0 := b1) (b := c_er) (c := {b2})
                  (hc'pos x hx_in) hx_lt_b1 (by simp [hcer_card]; omega) hsub_s
                have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
                have hbe : (b1 ::ₘ ({b2} : Multiset ℕ)) = {b1, b2} := rfl
                rw [hbe, Multiset.cons_erase hx_in] at hres; exact hres
          by_cases hb2' : b.card = 2
          · exact hcase_card2 hb2' hc2 hn hbpos hcpos hbsum hcsum hgcd hle
          · by_cases hc2' : c.card = 2
            · exact multiTree_symm (hcase_card2 hc2' hb2 (by omega) hcpos hbpos hcsum hbsum
                (by rwa [add_comm]) (by omega))
            · have hb3 : 3 ≤ b.card := by omega
              have hc3 : 3 ≤ c.card := by omega
              rcases multiset_min_exists hb0 with ⟨xb, hxb_in, hxb_le⟩
              rcases multiset_min_exists hc0 with ⟨xc, hxc_in, hxc_le⟩
              rcases multiset_max_exists hc0 with ⟨yc, hyc_in, hyc_ge⟩
              rcases multiset_max_exists hb0 with ⟨yb, hyb_in, hyb_ge⟩
              have hnot_all_eq : ¬ (yc ≤ xb ∧ yb ≤ xc) := by
                rintro ⟨h1, h2⟩
                have hall : ∀ z ∈ b + c, z = xb := by
                  intro z hz
                  rcases Multiset.mem_add.mp hz with h | h
                  · have := hxb_le z h; have := hyb_ge z h; have := hxc_le yc hyc_in; omega
                  · have := hxc_le z h; have := hyc_ge z h; have := hxb_le yb hyb_in; omega
                have hgd_xb : xb ∣ (b + c).gcd := Multiset.dvd_gcd.mpr (fun z hz => by rw [hall z hz])
                rw [hgcd] at hgd_xb
                have hxb1 : xb = 1 := by
                  have := hbpos xb hxb_in; have := Nat.le_of_dvd (by decide) hgd_xb; omega
                have hbs : b.sum = b.card := by
                  have h1' : b = Multiset.replicate b.card 1 := Multiset.eq_replicate.mpr ⟨rfl, fun z hz => hxb1 ▸ hall z (Multiset.mem_add.mpr (Or.inl hz))⟩
                  conv_lhs => rw [h1']; simp
                have hcs : c.sum = c.card := by
                  have h1' : c = Multiset.replicate c.card 1 := Multiset.eq_replicate.mpr ⟨rfl, fun z hz => hxb1 ▸ hall z (Multiset.mem_add.mpr (Or.inr hz))⟩
                  conv_lhs => rw [h1']; simp
                omega
              by_cases hside : xb ≤ xc ∧ xb < yc
              · rcases universal_multiTree_step_ge3 hb3 hc3 hbpos hcpos hbsum hcsum hgcd hle
                    hxb_in hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz)) hyc_in hside.2 with
                  ⟨y, hy_in, hxb_lty, hgd_next⟩
                set b_er := b.erase xb
                set c_er := c.erase y
                have hber_sum : b_er.sum = d - xb := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hxb_in); rw [hbsum, Multiset.sum_cons] at this; dsimp only [b_er]; omega
                have hcer_sum : ((y - xb) ::ₘ c_er).sum = d - xb := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hy_in); rw [hcsum, Multiset.sum_cons] at this
                  simp only [Multiset.sum_cons, c_er]; omega
                have hber_card : b_er.card = b.card - 1 := Multiset.card_erase_of_mem hxb_in
                have hcer_card : c_er.card = c.card - 1 := Multiset.card_erase_of_mem hy_in
                have hxb_gap : xb ≤ d + 2 - (b.card + c.card) :=
                  multiset_min_le_gap hb2 hc2 hbsum hcsum hle hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz))
                have hsub := ih (n - 1) (by omega) (d := d - xb) (b := b_er) (c := (y - xb) ::ₘ c_er)
                  (by simp [hber_card, hcer_card]; omega)
                  (Multiset.card_pos.mp (by omega)) (by simp)
                  (fun z hz => hbpos z (Multiset.mem_of_mem_erase hz))
                  (fun z hz => by rcases Multiset.mem_cons.mp hz with rfl | h'; omega; exact hcpos z (Multiset.mem_of_mem_erase h'))
                  hber_sum hcer_sum (by simpa [hber_card, hcer_card, (by omega : b.card - 1 + (c.card - 1 + 1) - 1 = b.card + c.card - 2)] using hgd_next)
                have hatt := multiTree_attach_white (d := d - xb) (m := xb) (y0 := y) (b := b_er) (c := c_er)
                  (hbpos xb hxb_in) hxb_lty (by omega) hsub
                have hxb_le_d : xb ≤ d := hbsum ▸ Multiset.le_sum_of_mem hxb_in
                have hres := multiTree_cast (d' := d) (by omega) hatt
                rw [Multiset.cons_erase hxb_in, Multiset.cons_erase hy_in] at hres; exact hres
              · have hside2 : xc ≤ xb ∧ xc < yb := by
                  have h1 : xb ≤ yb := hxb_le yb hyb_in
                  have h2 : xc ≤ yc := hxc_le yc hyc_in
                  by_cases hle' : xb ≤ xc
                  · have : yc ≤ xb := by omega
                    omega
                  · omega
                rcases universal_multiTree_step_ge3 hc3 hb3 hcpos hbpos hcsum hbsum (by rwa [add_comm]) (by omega)
                    hxc_in hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz)) hyb_in hside2.2 with
                  ⟨y, hy_in, hxc_lty, hgd_next⟩
                set c_er := c.erase xc
                set b_er := b.erase y
                have hcer_sum : c_er.sum = d - xc := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hxc_in); rw [hcsum, Multiset.sum_cons] at this; dsimp only [c_er]; omega
                have hber_sum : ((y - xc) ::ₘ b_er).sum = d - xc := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hy_in); rw [hbsum, Multiset.sum_cons] at this
                  simp only [Multiset.sum_cons, b_er]; omega
                have hcer_card : c_er.card = c.card - 1 := Multiset.card_erase_of_mem hxc_in
                have hber_card : b_er.card = b.card - 1 := Multiset.card_erase_of_mem hy_in
                have hxc_gap : xc ≤ d + 2 - (c.card + b.card) :=
                  multiset_min_le_gap hc2 hb2 hcsum hbsum (by omega) hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz))
                have hsub := ih (n - 1) (by omega) (d := d - xc) (b := c_er) (c := (y - xc) ::ₘ b_er)
                  (by simp [hcer_card, hber_card]; omega)
                  (Multiset.card_pos.mp (by omega)) (by simp)
                  (fun z hz => hcpos z (Multiset.mem_of_mem_erase hz))
                  (fun z hz => by rcases Multiset.mem_cons.mp hz with rfl | h'; omega; exact hbpos z (Multiset.mem_of_mem_erase h'))
                  hcer_sum hber_sum (by simpa [hcer_card, hber_card, (by omega : c.card - 1 + (b.card - 1 + 1) - 1 = c.card + b.card - 2)] using hgd_next)
                have hatt := multiTree_attach_white (d := d - xc) (m := xc) (y0 := y) (b := c_er) (c := b_er)
                  (hcpos xc hxc_in) hxc_lty (by omega) hsub
                have hxc_le_d : xc ≤ d := hcsum ▸ Multiset.le_sum_of_mem hxc_in
                have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
                rw [Multiset.cons_erase hxc_in, Multiset.cons_erase hy_in] at hres; exact hres
    intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgd
    have hbc_ne : b + c ≠ 0 := by
      intro h; have := congrArg Multiset.card h; simp at this
      exact hb0 this.1
    have hbc_pos : ∀ x ∈ b + c, 0 < x := fun x hx => by
      rcases Multiset.mem_add.mp hx with h | h; exact hbpos x h; exact hcpos x h
    have hg_pos : 0 < (b + c).gcd := multiset_gcd_pos hbc_ne hbc_pos
    have hd_pos : 1 ≤ d := by
      rcases Multiset.exists_mem_of_ne_zero hb0 with ⟨x, hx⟩
      have h1 : x ≤ b.sum := Multiset.le_sum_of_mem hx; have := hbpos x hx; omega
    set g := (b + c).gcd
    have hgb : ∀ x ∈ b, g ∣ x := fun x hx => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hx))
    have hgc : ∀ x ∈ c, g ∣ x := fun x hx => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hx))
    have hdb := multiset_div_gcd hg_pos hgb
    have hdc := multiset_div_gcd hg_pos hgc
    have hdg : g ∣ d := by rw [← hbsum]; exact ⟨(b.map (· / g)).sum, by rw [← hdb.2, mul_comm]⟩
    set b' := b.map (· / g)
    set c' := c.map (· / g)
    set d' := d / g
    have hb'sum : b'.sum = d' := by
      apply Nat.eq_of_mul_eq_mul_right hg_pos; rw [hdb.2, hbsum, Nat.div_mul_cancel hdg]
    have hc'sum : c'.sum = d' := by
      apply Nat.eq_of_mul_eq_mul_right hg_pos; rw [hdc.2, hcsum, Nat.div_mul_cancel hdg]
    have hb'pos : ∀ y ∈ b', 0 < y := fun y hy => by
      rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact Nat.div_pos (Nat.le_of_dvd (hbpos x hx) (hgb x hx)) hg_pos
    have hc'pos : ∀ y ∈ c', 0 < y := fun y hy => by
      rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact Nat.div_pos (Nat.le_of_dvd (hcpos x hx) (hgc x hx)) hg_pos
    have hg'_eq1 : (b' + c').gcd = 1 := by
      apply Nat.eq_one_of_dvd_one
      have hdvd_all : ∀ x ∈ b + c, g * (b' + c').gcd ∣ x := by
        intro x hx
        have hgx : g ∣ x := Multiset.gcd_dvd hx
        have hx_in : x / g ∈ b' + c' := by
          rcases Multiset.mem_add.mp hx with h | h
          · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ h))
          · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ h))
        have h3 := Nat.mul_dvd_mul_left g (Multiset.gcd_dvd hx_in)
        rwa [Nat.mul_div_cancel' hgx] at h3
      have h5 : g * (b' + c').gcd ≤ g := Nat.le_of_dvd hg_pos (Multiset.dvd_gcd.mpr hdvd_all)
      have hpos' : 0 < (b' + c').gcd := multiset_gcd_pos (by simp [b', c', hb0]) (fun y hy => by
        rcases Multiset.mem_add.mp hy with h | h; exact hb'pos y h; exact hc'pos y h)
      have hle1 : (b' + c').gcd ≤ 1 := Nat.le_of_mul_le_mul_left (by simpa using h5 : g * (b' + c').gcd ≤ g * 1) hg_pos
      have heq1 : (b' + c').gcd = 1 := by omega
      rw [heq1]
    have hd'_pos : 1 ≤ d' := Nat.div_pos (Nat.le_of_dvd hd_pos hdg) hg_pos
    have hle' : b'.card + c'.card - 1 ≤ d' := by
      rw [Multiset.card_map, Multiset.card_map]
      have : g * (b.card + c.card - 1) ≤ g * d' := by rwa [Nat.mul_div_cancel' hdg]
      exact Nat.le_of_mul_le_mul_left this hg_pos
    have ht' := h_gcd1 (d := d') (b := b') (c := c') (by simp [b', c', hn]) (by simp [b', hb0]) (by simp [c', hc0])
      hb'pos hc'pos hb'sum hc'sum hg'_eq1 hle'
    have hinf := multiTree_inflate hd'_pos hg_pos ht'
    rw [hdb.1, hdc.1] at hinf
    exact multiTree_cast (Nat.div_mul_cancel hdg) hinf

/-- A genus-0 multi-tree realization `(x, y, z)` on `Fin d` possessing a dart `u`
    incident to a white cycle of length `w` and a black cycle of length `v`. -/

private def HasMultiTreeEdgeAt (d : ℕ) (b c : Multiset ℕ) (w v : ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (u : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = (b.card + c.card - 1) ::ₘ Multiset.replicate (d - (b.card + c.card - 1)) 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    oL y u = w ∧ oL z u = v

private lemma edgeAt_cast {d d' : ℕ} (h : d = d') {b c : Multiset ℕ} {w v : ℕ}
    (ht : HasMultiTreeEdgeAt d b c w v) : HasMultiTreeEdgeAt d' b c w v := by
  subst h; exact ht

private lemma edgeAt_symm {d : ℕ} {b c : Multiset ℕ} {w v : ℕ}
    (ht : HasMultiTreeEdgeAt d b c w v) : HasMultiTreeEdgeAt d c b v w := by
  rcases ht with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
  have hxyz' : x⁻¹ * z⁻¹ * y⁻¹ = 1 := by
    calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
      _ = (x⁻¹ * (x * y * z) * x)⁻¹ := by group
      _ = 1 := by rw [hxyz]; group
  have htr' : Transitive x⁻¹ z⁻¹ y⁻¹ := by
    have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
        Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
      rw [Subgroup.closure_le]
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with hg | hg | hg
      · rw [hg]; simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : x⁻¹ ∈ ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
      · rw [hg]; simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : y⁻¹ ∈ ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
      · rw [hg]; simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : z⁻¹ ∈ ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
    intro i j
    rcases htr i j with ⟨g, hg, hgi⟩
    exact ⟨g, hsub hg, hgi⟩
  refine ⟨x⁻¹, z⁻¹, y⁻¹, u, hxyz', htr', ?_, ?_, ?_, ?_, ?_⟩
  · rw [fullCycleType_inv, hfx, add_comm c.card b.card]
  · rw [fullCycleType_inv, hfz]
  · rw [fullCycleType_inv, hfy]
  · rw [oL_inv, hzu]
  · rw [oL_inv, hyu]

private lemma glue_2edge_transitive {d₁ d₂ : ℕ}
    {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
    (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
    (htr₁ : Transitive x₁ y₁ z₁) (htr₂ : Transitive x₂ y₂ z₂)
    (u₁ : Fin d₁) (u₂ : Fin d₂) :
    let e₁ := finSumFinEquiv (Sum.inl u₁)
    let e₂ := finSumFinEquiv (Sum.inr u₂)
    let τ := swap e₁ e₂
    Transitive (permSum x₁ x₂) (permSum y₁ y₂ * τ) (τ * permSum z₁ z₂) := by
  intro e₁ e₂ τ
  let x' : Perm (Fin (d₁ + d₂)) := permSum x₁ x₂
  let y' : Perm (Fin (d₁ + d₂)) := permSum y₁ y₂ * τ
  let z' : Perm (Fin (d₁ + d₂)) := τ * permSum z₁ z₂
  have hxyz' : x' * y' * z' = 1 := by
    calc x' * y' * z' = permSum x₁ x₂ * permSum y₁ y₂ * (τ * τ) * permSum z₁ z₂ := by
          simp only [x', y', z', mul_assoc]
      _ = permSum (x₁ * y₁ * z₁) (x₂ * y₂ * z₂) := by
          simp only [τ, swap_mul_self, mul_one, ← permSum_mul]
      _ = 1 := by rw [hxyz₁, hxyz₂, permSum_one]
  rw [transitive_iff_xy hxyz']
  let H := Subgroup.closure ({x', y'} : Set (Perm (Fin (d₁ + d₂))))
  have hx'H : x' ∈ H := Subgroup.subset_closure (Set.mem_insert x' _)
  have hy'H : y' ∈ H := Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton y'))
  have hdisj : ¬ (permSum y₁ y₂).SameCycle e₁ e₂ := permSum_not_sameCycle_lr y₁ y₂ u₁ u₂
  have hsc_e1_e2 : y'.SameCycle e₁ e₂ :=
    (sameCycle_mul_swap (permSum y₁ y₂) hdisj e₂).mpr (Or.inr (SameCycle.refl _ e₂))
  have hsc_e1_y1u1 : y'.SameCycle e₁ (finSumFinEquiv (Sum.inl (y₁ u₁))) :=
    (sameCycle_mul_swap (permSum y₁ y₂) hdisj _).mpr
      (Or.inl ⟨1, by rw [zpow_one]; exact permSum_inl y₁ y₂ u₁⟩)
  have hsc_e2_y2u2 : y'.SameCycle e₂ (finSumFinEquiv (Sum.inr (y₂ u₂))) :=
    hsc_e1_e2.symm.trans ((sameCycle_mul_swap (permSum y₁ y₂) hdisj _).mpr
      (Or.inr ⟨1, by rw [zpow_one]; exact permSum_inr y₁ y₂ u₂⟩))
  rcases hsc_e1_y1u1 with ⟨k₁, hk₁⟩
  rcases hsc_e2_y2u2 with ⟨k₂, hk₂⟩
  rcases hsc_e1_e2 with ⟨km, hkm⟩
  -- Left half: P₁ i := ∃ g ∈ H, g e₁ = inl i
  let P₁ : Fin d₁ → Prop := fun i => ∃ g ∈ H, g e₁ = finSumFinEquiv (Sum.inl i)
  have hP1_u1 : P₁ u₁ := ⟨1, H.one_mem, rfl⟩
  have hP1_all : ∀ i : Fin d₁, P₁ i := by
    let K₁ : Subgroup (Perm (Fin d₁)) := {
      carrier := { g₁ | ∀ i, P₁ i ↔ P₁ (g₁ i) }
      mul_mem' := fun ha hb i => (hb i).trans (ha _)
      one_mem' := fun _ => Iff.rfl
      inv_mem' := fun {a} ha i => by
        have := (ha (a⁻¹ i)).symm
        simpa using this
    }
    have hle₁ : Subgroup.closure ({x₁, y₁} : Set (Perm (Fin d₁))) ≤ K₁ := by
      rw [Subgroup.closure_le]
      intro g₁ hg₁
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg₁
      rcases hg₁ with hg₁ | hg₁
      · rw [hg₁]; intro i
        constructor
        · rintro ⟨g, hg, hgi⟩
          exact ⟨x' * g, H.mul_mem hx'H hg, by rw [Perm.mul_apply, hgi, permSum_inl]⟩
        · rintro ⟨g, hg, hgi⟩
          refine ⟨x'⁻¹ * g, H.mul_mem (H.inv_mem hx'H) hg, ?_⟩
          rw [Perm.mul_apply, hgi]
          change (permSum x₁ x₂)⁻¹ (finSumFinEquiv (Sum.inl (x₁ i))) = _
          rw [permSum_inv, permSum_inl, perm_inv_apply]
      · rw [hg₁]; intro i
        constructor
        · rintro ⟨g, hg, hgi⟩
          by_cases hi : i = u₁
          · subst hi; exact ⟨y' ^ k₁, Subgroup.zpow_mem H hy'H k₁, hk₁⟩
          · have hne1 : finSumFinEquiv (Sum.inl i) ≠ e₁ := fun h =>
              hi (Sum.inl.inj (finSumFinEquiv.injective h))
            have hne2 : finSumFinEquiv (Sum.inl i) ≠ e₂ := fun h =>
              Sum.inl_ne_inr (finSumFinEquiv.injective h)
            refine ⟨y' * g, H.mul_mem hy'H hg, ?_⟩
            rw [Perm.mul_apply, hgi]
            change permSum y₁ y₂ (τ (finSumFinEquiv (Sum.inl i))) = _
            rw [swap_apply_of_ne_of_ne hne1 hne2, permSum_inl]
        · rintro ⟨g, hg, hgi⟩
          by_cases hi : i = u₁
          · subst hi; exact hP1_u1
          · have hne1 : finSumFinEquiv (Sum.inl i) ≠ e₁ := fun h =>
              hi (Sum.inl.inj (finSumFinEquiv.injective h))
            have hne2 : finSumFinEquiv (Sum.inl i) ≠ e₂ := fun h =>
              Sum.inl_ne_inr (finSumFinEquiv.injective h)
            refine ⟨y'⁻¹ * g, H.mul_mem (H.inv_mem hy'H) hg, ?_⟩
            rw [Perm.mul_apply, hgi]
            have hinv : y'⁻¹ = τ * permSum y₁⁻¹ y₂⁻¹ := by
              simp only [y', τ, mul_inv_rev, swap_inv, permSum_inv]
            rw [hinv, Perm.mul_apply, permSum_inl, perm_inv_apply,
              swap_apply_of_ne_of_ne hne1 hne2]
    intro i
    rcases ((transitive_iff_xy hxyz₁).mp htr₁) u₁ i with ⟨g₁, hg₁, hgi⟩
    exact hgi ▸ (hle₁ hg₁ u₁).mp hP1_u1
  -- Right half: P₂ j := ∃ g ∈ H, g e₂ = inr j
  let P₂ : Fin d₂ → Prop := fun j => ∃ g ∈ H, g e₂ = finSumFinEquiv (Sum.inr j)
  have hP2_u2 : P₂ u₂ := ⟨1, H.one_mem, rfl⟩
  have hP2_all : ∀ j : Fin d₂, P₂ j := by
    let K₂ : Subgroup (Perm (Fin d₂)) := {
      carrier := { g₂ | ∀ j, P₂ j ↔ P₂ (g₂ j) }
      mul_mem' := fun ha hb j => (hb j).trans (ha _)
      one_mem' := fun _ => Iff.rfl
      inv_mem' := fun {a} ha j => by
        have := (ha (a⁻¹ j)).symm
        simpa using this
    }
    have hle₂ : Subgroup.closure ({x₂, y₂} : Set (Perm (Fin d₂))) ≤ K₂ := by
      rw [Subgroup.closure_le]
      intro g₂ hg₂
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg₂
      rcases hg₂ with hg₂ | hg₂
      · rw [hg₂]; intro j
        constructor
        · rintro ⟨g, hg, hgj⟩
          exact ⟨x' * g, H.mul_mem hx'H hg, by rw [Perm.mul_apply, hgj, permSum_inr]⟩
        · rintro ⟨g, hg, hgj⟩
          refine ⟨x'⁻¹ * g, H.mul_mem (H.inv_mem hx'H) hg, ?_⟩
          rw [Perm.mul_apply, hgj]
          change (permSum x₁ x₂)⁻¹ (finSumFinEquiv (Sum.inr (x₂ j))) = _
          rw [permSum_inv, permSum_inr, perm_inv_apply]
      · rw [hg₂]; intro j
        constructor
        · rintro ⟨g, hg, hgj⟩
          by_cases hj : j = u₂
          · subst hj; exact ⟨y' ^ k₂, Subgroup.zpow_mem H hy'H k₂, hk₂⟩
          · have hne1 : finSumFinEquiv (Sum.inr j) ≠ e₁ := fun h =>
              Sum.inr_ne_inl (finSumFinEquiv.injective h)
            have hne2 : finSumFinEquiv (Sum.inr j) ≠ e₂ := fun h =>
              hj (Sum.inr.inj (finSumFinEquiv.injective h))
            refine ⟨y' * g, H.mul_mem hy'H hg, ?_⟩
            rw [Perm.mul_apply, hgj]
            change permSum y₁ y₂ (τ (finSumFinEquiv (Sum.inr j))) = _
            rw [swap_apply_of_ne_of_ne hne1 hne2, permSum_inr]
        · rintro ⟨g, hg, hgj⟩
          by_cases hj : j = u₂
          · subst hj; exact hP2_u2
          · have hne1 : finSumFinEquiv (Sum.inr j) ≠ e₁ := fun h =>
              Sum.inr_ne_inl (finSumFinEquiv.injective h)
            have hne2 : finSumFinEquiv (Sum.inr j) ≠ e₂ := fun h =>
              hj (Sum.inr.inj (finSumFinEquiv.injective h))
            refine ⟨y'⁻¹ * g, H.mul_mem (H.inv_mem hy'H) hg, ?_⟩
            rw [Perm.mul_apply, hgj]
            have hinv : y'⁻¹ = τ * permSum y₁⁻¹ y₂⁻¹ := by
              simp only [y', τ, mul_inv_rev, swap_inv, permSum_inv]
            rw [hinv, Perm.mul_apply, permSum_inr, perm_inv_apply,
              swap_apply_of_ne_of_ne hne1 hne2]
    intro j
    rcases ((transitive_iff_xy hxyz₂).mp htr₂) u₂ j with ⟨g₂, hg₂, hgj⟩
    exact hgj ▸ (hle₂ hg₂ u₂).mp hP2_u2
  -- Every vertex is reachable from e₁
  have hfrom_e1 : ∀ v : Fin (d₁ + d₂), ∃ g ∈ H, g e₁ = v := by
    intro v
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective v
    cases s with
    | inl i => exact hP1_all i
    | inr j =>
      rcases hP2_all j with ⟨g, hg, hgj⟩
      refine ⟨g * y' ^ km, H.mul_mem hg (Subgroup.zpow_mem H hy'H km), ?_⟩
      rw [Perm.mul_apply, hkm, hgj]
  intro a b
  rcases hfrom_e1 a with ⟨ga, hga, hgae⟩
  rcases hfrom_e1 b with ⟨gb, hgb, hgbe⟩
  refine ⟨gb * ga⁻¹, H.mul_mem hgb (H.inv_mem hga), ?_⟩
  rw [Perm.mul_apply, ← hgae, perm_inv_apply, hgbe]

private lemma glue_2edge_multiTree {d₁ d₂ w₁ w₂ v₁ v₂ : ℕ}
    {b₁' b₂' c₁' c₂' : Multiset ℕ}
    (ht₁ : HasMultiTreeEdgeAt d₁ (w₁ ::ₘ b₁') (v₁ ::ₘ c₁') w₁ v₁)
    (ht₂ : HasMultiTreeEdgeAt d₂ (w₂ ::ₘ b₂') (v₂ ::ₘ c₂') w₂ v₂) :
    ∃ x y z : Perm (Fin (d₁ + d₂)),
      fullCycleType x =
        ((b₁'.card + c₁'.card + 1) ::ₘ Multiset.replicate (d₁ - (b₁'.card + c₁'.card + 1)) 1) +
        ((b₂'.card + c₂'.card + 1) ::ₘ Multiset.replicate (d₂ - (b₂'.card + c₂'.card + 1)) 1) ∧
      fullCycleType y = (w₁ + w₂) ::ₘ (b₁' + b₂') ∧
      fullCycleType z = (v₁ + v₂) ::ₘ (c₁' + c₂') ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases ht₁ with ⟨x₁, y₁, z₁, u₁, hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hyu₁, hzu₁⟩
  rcases ht₂ with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hyu₂, hzu₂⟩
  let e₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl u₁ : Fin d₁ ⊕ Fin d₂)
  let e₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr u₂ : Fin d₁ ⊕ Fin d₂)
  let τ := swap e₁ e₂
  let x' := permSum x₁ x₂
  let y' := permSum y₁ y₂ * τ
  let z' := τ * permSum z₁ z₂
  have hxyz' : x' * y' * z' = 1 := by
    calc x' * y' * z' = permSum x₁ x₂ * permSum y₁ y₂ * (τ * τ) * permSum z₁ z₂ := by
          simp only [x', y', z', mul_assoc]
      _ = permSum (x₁ * y₁ * z₁) (x₂ * y₂ * z₂) := by
          simp only [τ, swap_mul_self, mul_one, ← permSum_mul]
      _ = 1 := by rw [hxyz₁, hxyz₂, permSum_one]
  have htr' : Transitive x' y' z' :=
    glue_2edge_transitive hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂
  have hfx' : fullCycleType x' =
      ((b₁'.card + c₁'.card + 1) ::ₘ Multiset.replicate (d₁ - (b₁'.card + c₁'.card + 1)) 1) +
      ((b₂'.card + c₂'.card + 1) ::ₘ Multiset.replicate (d₂ - (b₂'.card + c₂'.card + 1)) 1) := by
    rw [permSum_fullCycleType, hfx₁, hfx₂]
    have h1 : (w₁ ::ₘ b₁').card + (v₁ ::ₘ c₁').card - 1 = b₁'.card + c₁'.card + 1 := by
      simp only [Multiset.card_cons]; omega
    have h2 : (w₂ ::ₘ b₂').card + (v₂ ::ₘ c₂').card - 1 = b₂'.card + c₂'.card + 1 := by
      simp only [Multiset.card_cons]; omega
    rw [h1, h2]
  have hfy' : fullCycleType y' = (w₁ + w₂) ::ₘ (b₁' + b₂') := by
    have hmerge := fullCycleType_mul_swap (permSum y₁ y₂) (permSum_not_sameCycle_lr y₁ y₂ u₁ u₂)
    rw [permSum_oL_inl, permSum_oL_inr, hyu₁, hyu₂, permSum_fullCycleType, hfy₁, hfy₂] at hmerge
    have hcancel : fullCycleType y' + (w₁ ::ₘ {w₂}) =
        ((w₁ + w₂) ::ₘ (b₁' + b₂')) + (w₁ ::ₘ {w₂}) := by
      calc fullCycleType y' + (w₁ ::ₘ {w₂})
          = (w₁ ::ₘ b₁') + (w₂ ::ₘ b₂') + {w₁ + w₂} := hmerge
        _ = ((w₁ + w₂) ::ₘ (b₁' + b₂')) + (w₁ ::ₘ {w₂}) := by
            rw [Multiset.cons_add, Multiset.add_cons, multiset_add_singleton,
              Multiset.cons_add, Multiset.add_cons, multiset_add_singleton]
    exact add_right_cancel hcancel
  have hfz' : fullCycleType z' = (v₁ + v₂) ::ₘ (c₁' + c₂') := by
    have hmerge := fullCycleType_swap_mul (permSum z₁ z₂) (permSum_not_sameCycle_lr z₁ z₂ u₁ u₂)
    rw [permSum_oL_inl, permSum_oL_inr, hzu₁, hzu₂, permSum_fullCycleType, hfz₁, hfz₂] at hmerge
    have hcancel : fullCycleType z' + (v₁ ::ₘ {v₂}) =
        ((v₁ + v₂) ::ₘ (c₁' + c₂')) + (v₁ ::ₘ {v₂}) := by
      calc fullCycleType z' + (v₁ ::ₘ {v₂})
          = (v₁ ::ₘ c₁') + (v₂ ::ₘ c₂') + {v₁ + v₂} := hmerge
        _ = ((v₁ + v₂) ::ₘ (c₁' + c₂')) + (v₁ ::ₘ {v₂}) := by
            rw [Multiset.cons_add, Multiset.add_cons, multiset_add_singleton,
              Multiset.cons_add, Multiset.add_cons, multiset_add_singleton]
    exact add_right_cancel hcancel
  exact ⟨x', y', z', hfx', hfy', hfz', hxyz', htr'⟩

private lemma multiTree_to_edge_1v {d v : ℕ} {b_rem c_rem : Multiset ℕ}
    (hv2 : 2 ≤ v) (hd1 : 1 ≤ d) (hle : b_rem.card + c_rem.card + 1 ≤ d)
    (hmt : HasMultiTree (d - 1) b_rem ((v - 1) ::ₘ c_rem)) :
    HasMultiTreeEdgeAt d (1 ::ₘ b_rem) (v ::ₘ c_rem) 1 v := by
  have hcard_sub : b_rem.card + ((v - 1) ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card := by
    simp only [Multiset.card_cons]; omega
  rcases hmt with ⟨x₀, y₀, z₀, g, hxyz₀, htr₀, hgoL, hfx₀, hfy₀, hfz₀, _, hzf₀⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfz₀ ▸ Multiset.mem_cons_self (v - 1) c_rem) with ⟨u₀, hu₀⟩
  rcases hzf₀ u₀ with ⟨u₁, hzu₁, hxu₁⟩
  have hoL_z : oL z₀ u₁ = v - 1 := by rw [← oL_of_sameCycle hzu₁, hu₀]
  have hoL_x : oL x₀ (y₀ u₁) = b_rem.card + c_rem.card := by
    rw [← oL_of_sameCycle hxu₁, hgoL, hcard_sub]
  rcases lift_opB hxyz₀ htr₀ u₁ with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hy0, hz0, _, _, _, _⟩
  have hfx_eq : fullCycleType (ext0 x₀ * swap (y₀ u₁).succ 0) =
      (b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
    rw [hoL_x, hfx₀, hcard_sub] at hfx₁
    have hrep : d - 1 - (b_rem.card + c_rem.card) = d - (b_rem.card + c_rem.card + 1) := by omega
    rw [hrep] at hfx₁
    have hcancel : fullCycleType (ext0 x₀ * swap (y₀ u₁).succ 0) + {b_rem.card + c_rem.card} =
        ((b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
        {b_rem.card + c_rem.card} := by
      calc fullCycleType (ext0 x₀ * swap (y₀ u₁).succ 0) + {b_rem.card + c_rem.card}
          = ((b_rem.card + c_rem.card) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card + 1} := hfx₁
        _ = ((b_rem.card + c_rem.card + 1) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hfy_eq : fullCycleType (ext0 y₀) = 1 ::ₘ b_rem := by
    rw [hfy₁, hfy₀, multiset_add_singleton]
  have hfz_eq : fullCycleType (swap u₁.succ 0 * ext0 z₀) = v ::ₘ c_rem := by
    rw [hoL_z, hfz₀, show v - 1 + 1 = v by omega] at hfz₁
    have hcancel : fullCycleType (swap u₁.succ 0 * ext0 z₀) + {v - 1} = (v ::ₘ c_rem) + {v - 1} := by
      calc fullCycleType (swap u₁.succ 0 * ext0 z₀) + {v - 1}
          = ((v - 1) ::ₘ c_rem) + {v} := hfz₁
        _ = (v ::ₘ c_rem) + {v - 1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hdim : d - 1 + 1 = d := by omega
  apply edgeAt_cast hdim
  refine ⟨ext0 x₀ * swap (y₀ u₁).succ 0, ext0 y₀, swap u₁.succ 0 * ext0 z₀, 0,
    hxyz₁, htr₁, ?_, hfy_eq, hfz_eq, hy0, by rw [hz0, hoL_z]; omega⟩
  have hcard_eq : (1 ::ₘ b_rem).card + (v ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card + 1 := by
    simp only [Multiset.card_cons]; omega
  rw [hcard_eq, show d - 1 + 1 - (b_rem.card + c_rem.card + 1) = d - (b_rem.card + c_rem.card + 1) by omega]
  exact hfx_eq

private lemma multiTree_to_edge_w1 {d w : ℕ} {b_rem c_rem : Multiset ℕ}
    (hw2 : 2 ≤ w) (hd1 : 1 ≤ d) (hle : b_rem.card + c_rem.card + 1 ≤ d)
    (hmt : HasMultiTree (d - 1) ((w - 1) ::ₘ b_rem) c_rem) :
    HasMultiTreeEdgeAt d (w ::ₘ b_rem) (1 ::ₘ c_rem) w 1 :=
  edgeAt_symm (multiTree_to_edge_1v hw2 hd1 (by omega) (multiTree_symm hmt))

private lemma fullCycleType_sum {d : ℕ} (p : Perm (Fin d)) : (fullCycleType p).sum = d := by
  simp only [fullCycleType, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
  have := cycleType_sum_le p; omega

private lemma lift_opA_x_pres {m : ℕ} {x y : Perm (Fin m)} (u : Fin m) :
    let t := swap u.succ (0 : Fin (m + 1))
    let x' := t * ext0 x * t
    let y' := t * ext0 y
    (∀ v : Fin m, oL x' (y' v.succ) = oL x (y v)) ∧
    (∀ a b : Fin m, x'.SameCycle (y' a.succ) (y' b.succ) ↔ x.SameCycle (y a) (y b)) := by
  intro t x' y'
  have ht2 : t * t = 1 := swap_mul_self _ _
  have htinv : t⁻¹ = t := swap_inv _ _
  have htt : ∀ z : Fin (m + 1), t (t z) = z := fun z => by rw [← Perm.mul_apply, ht2]; rfl
  have hy_eq : ∀ v : Fin m, y' v.succ = t (y v).succ := fun v => by
    simp only [y', Perm.mul_apply, ext0_succ]
  have hsc_conj : ∀ p q : Fin (m + 1), x'.SameCycle (t p) (t q) ↔ (ext0 x).SameCycle p q := by
    intro p q
    have hx'eq : x' = t * ext0 x * t⁻¹ := by rw [htinv]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      rw [hx'eq, conj_zpow, Perm.mul_apply, Perm.mul_apply, htinv, htt] at hn
      exact t.injective (by simpa [Perm.mul_apply] using hn)
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      rw [hx'eq, conj_zpow, Perm.mul_apply, Perm.mul_apply, htinv, htt, hn]
  constructor
  · intro v
    rw [hy_eq v]
    have hcard : oL x' (t (y v).succ) = oL (ext0 x) (y v).succ := by
      simp only [oL]
      refine Finset.card_bij (fun w _ => t w) ?_ ?_ ?_
      · intro w hw
        rw [mem_orbSet] at hw ⊢
        have hw' : x'.SameCycle (t (y v).succ) (t (t w)) := by rwa [htt]
        exact (hsc_conj (y v).succ (t w)).mp hw'
      · intro w1 _ w2 _ h; exact t.injective h
      · intro w hw
        refine ⟨t w, ?_, htt w⟩
        rw [mem_orbSet] at hw ⊢
        exact (hsc_conj (y v).succ w).mpr hw
    rw [hcard, ext0_oL_succ]
  · intro a b
    rw [hy_eq a, hy_eq b, hsc_conj]
    exact ext0_sameCycle_succ x (y a) (y b)

private lemma edgeAt_lift_opA {d w v : ℕ} {br cr : Multiset ℕ}
    (ht : HasMultiTreeEdgeAt d (w ::ₘ br) (v ::ₘ cr) w v) :
    HasMultiTreeEdgeAt (d + 1) ((w + 1) ::ₘ br) ((v + 1) ::ₘ cr) (w + 1) (v + 1) := by
  rcases ht with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
  have hcard : (w ::ₘ br).card + (v ::ₘ cr).card - 1 = br.card + cr.card + 1 := by simp; omega
  have hcard' : ((w + 1) ::ₘ br).card + ((v + 1) ::ₘ cr).card - 1 = br.card + cr.card + 1 := by simp; omega
  rw [hcard] at hfx
  rcases lift_opA hxyz htr u with ⟨hxyz', htr', hfx', hfy', hfz', _, hy_same, _, hz_same⟩
  let t := swap u.succ (0 : Fin (d + 1))
  let x' := t * ext0 x * t
  let y' := t * ext0 y
  let z' := ext0 z * t
  have hfx_eq : fullCycleType x' = (br.card + cr.card + 1) ::ₘ Multiset.replicate (d + 1 - (br.card + cr.card + 1)) 1 := by
    change fullCycleType x' = fullCycleType x + {1} at hfx'
    rw [hfx', hfx, Multiset.cons_add]
    have hrep : Multiset.replicate (d - (br.card + cr.card + 1)) 1 + {1} =
        Multiset.replicate (d + 1 - (br.card + cr.card + 1)) 1 := by
      have hle : br.card + cr.card + 1 ≤ d := by
        have hsum_x : (fullCycleType x).sum = d := fullCycleType_sum x
        rw [hfx, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul] at hsum_x; omega
      rw [add_comm, Multiset.singleton_add, ← Multiset.replicate_succ]; congr 1; omega
    rw [hrep]
  have hfy_eq : fullCycleType y' = (w + 1) ::ₘ br := by
    change fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} at hfy'
    rw [hfy, hyu] at hfy'
    have h2 : fullCycleType y' + {w} = ((w + 1) ::ₘ br) + {w} := by
      rw [hfy']; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfz_eq : fullCycleType z' = (v + 1) ::ₘ cr := by
    change fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} at hfz'
    rw [hfz, hzu] at hfz'
    have h2 : fullCycleType z' + {v} = ((v + 1) ::ₘ cr) + {v} := by
      rw [hfz']; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  refine ⟨x', y', z', u.succ, hxyz', htr', ?_, hfy_eq, hfz_eq,
    by rw [(hy_same u (SameCycle.refl _ _)).1, hyu],
    by rw [(hz_same u (SameCycle.refl _ _)).1, hzu]⟩
  rw [hcard']; exact hfx_eq

private lemma edgeAt_shift_iter (t : ℕ) :
    ∀ {d w v : ℕ} {br cr : Multiset ℕ},
    HasMultiTreeEdgeAt d (w ::ₘ br) (v ::ₘ cr) w v →
    HasMultiTreeEdgeAt (d + t) ((w + t) ::ₘ br) ((v + t) ::ₘ cr) (w + t) (v + t) := by
  induction t with
  | zero => intro d w v br cr ht; simpa using ht
  | succ t ih =>
    intro d w v br cr ht
    have h1 := edgeAt_lift_opA (ih ht)
    simpa [Nat.add_assoc] using h1

private lemma hasMultiTreeEdgeAt_of_ne {d w v : ℕ} {br cr : Multiset ℕ}
    (hw1 : 1 ≤ w) (hv1 : 1 ≤ v) (hne : w ≠ v)
    (hbr_ne : br ≠ 0) (hcr_ne : cr ≠ 0)
    (hbr_pos : ∀ x ∈ br, 0 < x) (hcr_pos : ∀ y ∈ cr, 0 < y)
    (hbsum : w + br.sum = d) (hcsum : v + cr.sum = d)
    (hgcd : ((Int.natAbs ((w : ℤ) - (v : ℤ))) ::ₘ (br + cr)).gcd * (br.card + cr.card) ≤ d - min w v) :
    HasMultiTreeEdgeAt d (w ::ₘ br) (v ::ₘ cr) w v := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmin : min w v = w := Nat.min_eq_left (le_of_lt hlt)
    have habs : Int.natAbs ((w : ℤ) - (v : ℤ)) = v - w := by omega
    rw [hmin, habs] at hgcd
    have hpos_g : 0 < ((v - w) ::ₘ (br + cr)).gcd :=
      multiset_gcd_pos Multiset.cons_ne_zero (fun x hx => by
        rcases Multiset.mem_cons.mp hx with rfl | h'
        · omega
        · rcases Multiset.mem_add.mp h' with hb | hc; exact hbr_pos x hb; exact hcr_pos x hc)
    have hle_d : br.card + cr.card + 1 ≤ d - (w - 1) := by
      have : 1 * (br.card + cr.card) ≤ ((v - w) ::ₘ (br + cr)).gcd * (br.card + cr.card) :=
        Nat.mul_le_mul_right _ hpos_g
      clear * - this hgcd hw1 hbsum; omega
    have hmt : HasMultiTree (d - w) br ((v - w) ::ₘ cr) := by
      apply universal_multiTree (br.card + cr.card + 1)
      · simp; omega
      · exact hbr_ne
      · exact Multiset.cons_ne_zero
      · exact hbr_pos
      · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hy'; omega; exact hcr_pos y hy'
      · omega
      · simp only [Multiset.sum_cons]; omega
      · have hcomm : br + ((v - w) ::ₘ cr) = (v - w) ::ₘ (br + cr) := by
          simp only [← Multiset.singleton_add]; abel
        rw [hcomm]; simp only [Multiset.card_cons]; exact hgcd
    have he1 : HasMultiTreeEdgeAt (d - (w - 1)) (1 ::ₘ br) ((v - w + 1) ::ₘ cr) 1 (v - w + 1) :=
      multiTree_to_edge_1v (by omega) (by clear * - hw1 hlt hbsum; omega) hle_d
        (by simpa [show d - (w - 1) - 1 = d - w by omega, show v - w + 1 - 1 = v - w by omega] using hmt)
    have hsh := edgeAt_shift_iter (w - 1) he1
    have h1 : d - (w - 1) + (w - 1) = d := by clear * - hw1 hbsum; omega
    have h2 : 1 + (w - 1) = w := by omega
    have h3 : v - w + 1 + (w - 1) = v := by omega
    rw [h2, h3] at hsh
    exact edgeAt_cast h1 hsh
  · have hmin : min w v = v := Nat.min_eq_right (le_of_lt hgt)
    have habs : Int.natAbs ((w : ℤ) - (v : ℤ)) = w - v := by omega
    rw [hmin, habs] at hgcd
    have hpos_g : 0 < ((w - v) ::ₘ (br + cr)).gcd :=
      multiset_gcd_pos Multiset.cons_ne_zero (fun x hx => by
        rcases Multiset.mem_cons.mp hx with rfl | h'
        · omega
        · rcases Multiset.mem_add.mp h' with hb | hc; exact hbr_pos x hb; exact hcr_pos x hc)
    have hle_d : cr.card + br.card + 1 ≤ d - (v - 1) := by
      have : 1 * (br.card + cr.card) ≤ ((w - v) ::ₘ (br + cr)).gcd * (br.card + cr.card) :=
        Nat.mul_le_mul_right _ hpos_g
      clear * - this hgcd hv1 hcsum; omega
    have hmt : HasMultiTree (d - v) ((w - v) ::ₘ br) cr := by
      apply universal_multiTree (br.card + cr.card + 1)
      · simp; omega
      · exact Multiset.cons_ne_zero
      · exact hcr_ne
      · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hx'; omega; exact hbr_pos x hx'
      · exact hcr_pos
      · simp only [Multiset.sum_cons]; omega
      · omega
      · have hcomm : ((w - v) ::ₘ br) + cr = (w - v) ::ₘ (br + cr) := by
          simp only [← Multiset.singleton_add]; abel
        rw [hcomm]; simp only [Multiset.card_cons]
        rwa [show br.card + 1 + cr.card - 1 = br.card + cr.card by omega]
    have he1 : HasMultiTreeEdgeAt (d - (v - 1)) ((w - v + 1) ::ₘ br) (1 ::ₘ cr) (w - v + 1) 1 :=
      multiTree_to_edge_w1 (by omega) (by clear * - hv1 hgt hcsum; omega)
        (by clear * - hle_d; omega)
        (by simpa [show d - (v - 1) - 1 = d - v by omega, show w - v + 1 - 1 = w - v by omega] using hmt)
    have hsh := edgeAt_shift_iter (v - 1) he1
    have h1 : d - (v - 1) + (v - 1) = d := by clear * - hv1 hcsum; omega
    have h2 : w - v + 1 + (v - 1) = w := by omega
    have h3 : 1 + (v - 1) = v := by omega
    rw [h2, h3] at hsh
    exact edgeAt_cast h1 hsh

private lemma glue_multiTree_at_z_track {d₁ d₂ f₁ f₂ s₁ v₀ v_t : ℕ}
    {B₁ C₁_rem B_t C_t : Multiset ℕ}
    (x₁ y₁ z₁ : Perm (Fin d₁)) (u₀ : Fin d₁)
    (hxyz₁ : x₁ * y₁ * z₁ = 1) (htr₁ : Transitive x₁ y₁ z₁)
    (hfx₁ : fullCycleType x₁ = f₁ ::ₘ f₂ ::ₘ Multiset.replicate s₁ 1)
    (hfy₁ : fullCycleType y₁ = B₁)
    (hfz₁ : fullCycleType z₁ = v₀ ::ₘ C₁_rem)
    (hzu₀ : oL z₁ u₀ = v₀) (hxyu₀ : oL x₁ (y₁ u₀) = f₂)
    (ht : HasMultiTree d₂ B_t (v_t ::ₘ C_t)) :
    ∃ (x y z : Perm (Fin (d₁ + d₂))),
      fullCycleType x = f₁ ::ₘ (f₂ + (B_t.card + C_t.card)) ::ₘ
        Multiset.replicate (s₁ + (d₂ - (B_t.card + C_t.card))) 1 ∧
      fullCycleType y = B₁ + B_t ∧
      fullCycleType z = (v₀ + v_t) ::ₘ (C₁_rem + C_t) ∧
      x * y * z = 1 ∧ Transitive x y z ∧
      (∀ a b : Fin d₁, z₁.SameCycle a b → z.SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b))) ∧
      (∀ a b : Fin d₁, ¬ z₁.SameCycle u₀ a → ¬ z₁.SameCycle a b →
        ¬ z.SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b))) ∧
      (∀ w : Fin d₁, ¬ z₁.SameCycle u₀ w → oL z (finSumFinEquiv (Sum.inl w)) = oL z₁ w) ∧
      (∀ w : Fin d₁, z₁.SameCycle u₀ w → oL z (finSumFinEquiv (Sum.inl w)) = v₀ + v_t) ∧
      (∀ w : Fin d₁, ¬ x₁.SameCycle (y₁ u₀) (y₁ w) →
        oL x (y (finSumFinEquiv (Sum.inl w))) = oL x₁ (y₁ w) ∧
        ¬ x.SameCycle (y (finSumFinEquiv (Sum.inl u₀))) (y (finSumFinEquiv (Sum.inl w)))) ∧
      (∀ w : Fin d₁, x₁.SameCycle (y₁ u₀) (y₁ w) →
        oL x (y (finSumFinEquiv (Sum.inl w))) = f₂ + (B_t.card + C_t.card) ∧
        x.SameCycle (y (finSumFinEquiv (Sum.inl u₀))) (y (finSumFinEquiv (Sum.inl w)))) ∧
      (∀ a b : Fin d₁, x₁.SameCycle (y₁ a) (y₁ b) →
        x.SameCycle (y (finSumFinEquiv (Sum.inl a))) (y (finSumFinEquiv (Sum.inl b)))) ∧
      (∀ w : Fin d₁, oL y (finSumFinEquiv (Sum.inl w)) = oL y₁ w) ∧
      (∀ a b : Fin d₁, y.SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔
        y₁.SameCycle a b) := by
  rcases ht with ⟨x₂, y₂, z₂, g₂, hxyz₂, htr₂, hgoL₂, hfx₂, hfy₂, hfz₂, _, hzf₂⟩
  have hv_mem : v_t ∈ fullCycleType z₂ := by rw [hfz₂]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hv_mem with ⟨w₂0, hw₂0⟩
  rcases hzf₂ w₂0 with ⟨u₂, hzsc₂, hxsc₂⟩
  have hzu₂ : oL z₂ u₂ = v_t := by rw [← oL_of_sameCycle hzsc₂, hw₂0]
  have hfT_eq : B_t.card + (v_t ::ₘ C_t).card - 1 = B_t.card + C_t.card := by simp
  have hxyu₂ : oL x₂ (y₂ u₂) = B_t.card + C_t.card := by rw [← oL_of_sameCycle hxsc₂, hgoL₂, hfT_eq]
  have hxyz₁' : x₁⁻¹ * z₁⁻¹ * y₁⁻¹ = 1 := by
    have h1 : y₁ * z₁ = x₁⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz₁)
    rw [mul_assoc, ← mul_inv_rev, h1, inv_inv, inv_mul_cancel]
  have hxyz₂' : x₂⁻¹ * z₂⁻¹ * y₂⁻¹ = 1 := by
    have h1 : y₂ * z₂ = x₂⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz₂)
    rw [mul_assoc, ← mul_inv_rev, h1, inv_inv, inv_mul_cancel]
  have htr₁' : Transitive x₁⁻¹ z₁⁻¹ y₁⁻¹ := by
    rw [transitive_iff_yz hxyz₁']; rw [transitive_iff_yz hxyz₁] at htr₁
    have hle : Subgroup.closure ({y₁, z₁} : Set (Perm (Fin d₁))) ≤
        Subgroup.closure ({z₁⁻¹, y₁⁻¹} : Set (Perm (Fin d₁))) := by
      rw [Subgroup.closure_le]; intro q hq
      rcases Set.mem_insert_iff.mp hq with hqy | hq'
      · rw [hqy, ← inv_inv y₁]; exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · rw [Set.mem_singleton_iff.mp hq', ← inv_inv z₁]
        exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
    intro a b; rcases htr₁ a b with ⟨p, hp, hpa⟩; exact ⟨p, hle hp, hpa⟩
  have htr₂' : Transitive x₂⁻¹ z₂⁻¹ y₂⁻¹ := by
    rw [transitive_iff_yz hxyz₂']; rw [transitive_iff_yz hxyz₂] at htr₂
    have hle : Subgroup.closure ({y₂, z₂} : Set (Perm (Fin d₂))) ≤
        Subgroup.closure ({z₂⁻¹, y₂⁻¹} : Set (Perm (Fin d₂))) := by
      rw [Subgroup.closure_le]; intro q hq
      rcases Set.mem_insert_iff.mp hq with hqy | hq'
      · rw [hqy, ← inv_inv y₂]; exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · rw [Set.mem_singleton_iff.mp hq', ← inv_inv z₂]
        exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
    intro a b; rcases htr₂ a b with ⟨p, hp, hpa⟩; exact ⟨p, hle hp, hpa⟩
  let i₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl u₀)
  let i₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr u₂)
  let j₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl (z₁⁻¹ u₀))
  let j₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr (z₂⁻¹ u₂))
  let X' := permSum x₁⁻¹ x₂⁻¹ * swap j₁ j₂
  let Z' := permSum z₁⁻¹ z₂⁻¹ * swap i₁ i₂
  let Y' := permSum y₁⁻¹ y₂⁻¹
  have halg' : X' * Z' * Y' = 1 := permSum_glue_alg hxyz₁' hxyz₂' u₀ u₂
  have htr' : Transitive X' Z' Y' := permSum_glue_transitive hxyz₁' hxyz₂' htr₁' htr₂' u₀ u₂
  let x := X'⁻¹
  let y := Y'⁻¹
  let z := Z'⁻¹
  have hxyz : x * y * z = 1 := by
    have h1 : Z' * Y' = X'⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using halg')
    have h2 : Y'⁻¹ * Z'⁻¹ = X' := by rw [← mul_inv_rev, h1, inv_inv]
    rw [mul_assoc, h2, inv_mul_cancel]
  have htr : Transitive x y z := by
    rw [transitive_iff_yz hxyz]; rw [transitive_iff_yz halg'] at htr'
    have hle : Subgroup.closure ({Z', Y'} : Set (Perm (Fin (d₁ + d₂)))) ≤
        Subgroup.closure ({y, z} : Set (Perm (Fin (d₁ + d₂)))) := by
      rw [Subgroup.closure_le]; intro q hq
      rcases Set.mem_insert_iff.mp hq with hqz | hq'
      · rw [hqz, ← inv_inv Z']; exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp [z]))
      · rw [Set.mem_singleton_iff.mp hq', ← inv_inv Y']
        exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp [y]))
    intro a b; rcases htr' a b with ⟨p, hp, hpa⟩; exact ⟨p, hle hp, hpa⟩
  have hsc_x_z1 : x₁.SameCycle (z₁⁻¹ u₀) (y₁ u₀) := by
    have h1 : x₁ (y₁ u₀) = z₁⁻¹ u₀ := by
      have ha : (x₁ * y₁ * z₁) (z₁⁻¹ u₀) = z₁⁻¹ u₀ := by rw [hxyz₁]; rfl
      simp only [Perm.mul_apply] at ha
      rw [← Perm.mul_apply z₁ z₁⁻¹, mul_inv_cancel, Perm.one_apply] at ha
      exact ha
    exact ⟨-1, by rw [zpow_neg_one, Perm.inv_eq_iff_eq]; exact h1.symm⟩
  have hsc_x_z2 : x₂.SameCycle (z₂⁻¹ u₂) (y₂ u₂) := by
    have h1 : x₂ (y₂ u₂) = z₂⁻¹ u₂ := by
      have ha : (x₂ * y₂ * z₂) (z₂⁻¹ u₂) = z₂⁻¹ u₂ := by rw [hxyz₂]; rfl
      simp only [Perm.mul_apply] at ha
      rw [← Perm.mul_apply z₂ z₂⁻¹, mul_inv_cancel, Perm.one_apply] at ha
      exact ha
    exact ⟨-1, by rw [zpow_neg_one, Perm.inv_eq_iff_eq]; exact h1.symm⟩
  have hnot_x : ¬ (permSum x₁⁻¹ x₂⁻¹).SameCycle j₁ j₂ :=
    permSum_not_sameCycle_lr x₁⁻¹ x₂⁻¹ (z₁⁻¹ u₀) (z₂⁻¹ u₂)
  have hnot_z : ¬ (permSum z₁⁻¹ z₂⁻¹).SameCycle i₁ i₂ :=
    permSum_not_sameCycle_lr z₁⁻¹ z₂⁻¹ u₀ u₂
  have hfx : fullCycleType x = f₁ ::ₘ (f₂ + (B_t.card + C_t.card)) ::ₘ
      Multiset.replicate (s₁ + (d₂ - (B_t.card + C_t.card))) 1 := by
    have h := fullCycleType_mul_swap (permSum x₁⁻¹ x₂⁻¹) hnot_x
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, fullCycleType_inv, fullCycleType_inv,
      oL_inv, oL_inv, hfx₁, hfx₂, hfT_eq, oL_of_sameCycle hsc_x_z1, hxyu₀,
      oL_of_sameCycle hsc_x_z2, hxyu₂] at h
    rw [← fullCycleType_inv X'] at h
    have h2 : fullCycleType x + ({f₂} + {B_t.card + C_t.card}) =
        (f₁ ::ₘ (f₂ + (B_t.card + C_t.card)) ::ₘ Multiset.replicate (s₁ + (d₂ - (B_t.card + C_t.card))) 1) +
        ({f₂} + {B_t.card + C_t.card}) := by
      calc fullCycleType x + ({f₂} + {B_t.card + C_t.card})
          = fullCycleType x + {f₂, B_t.card + C_t.card} := rfl
        _ = (f₁ ::ₘ f₂ ::ₘ Multiset.replicate s₁ 1) +
            ((B_t.card + C_t.card) ::ₘ Multiset.replicate (d₂ - (B_t.card + C_t.card)) 1) +
            {f₂ + (B_t.card + C_t.card)} := h
        _ = (f₁ ::ₘ (f₂ + (B_t.card + C_t.card)) ::ₘ Multiset.replicate (s₁ + (d₂ - (B_t.card + C_t.card))) 1) +
            ({f₂} + {B_t.card + C_t.card}) := by
            rw [Multiset.replicate_add]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hy_eq : y = permSum y₁ y₂ := by simp [y, Y', permSum_inv]
  have hfy : fullCycleType y = B₁ + B_t := by rw [hy_eq, permSum_fullCycleType, hfy₁, hfy₂]
  have hfz : fullCycleType z = (v₀ + v_t) ::ₘ (C₁_rem + C_t) := by
    have h := fullCycleType_mul_swap (permSum z₁⁻¹ z₂⁻¹) hnot_z
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, fullCycleType_inv, fullCycleType_inv,
      oL_inv, oL_inv, hfz₁, hfz₂, hzu₀, hzu₂] at h
    rw [← fullCycleType_inv Z'] at h
    have h2 : fullCycleType z + ({v₀} + {v_t}) = ((v₀ + v_t) ::ₘ (C₁_rem + C_t)) + ({v₀} + {v_t}) := by
      calc fullCycleType z + ({v₀} + {v_t})
          = fullCycleType z + {v₀, v_t} := rfl
        _ = (v₀ ::ₘ C₁_rem) + (v_t ::ₘ C_t) + {v₀ + v_t} := h
        _ = ((v₀ + v_t) ::ₘ (C₁_rem + C_t)) + ({v₀} + {v_t}) := by simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hsc_inv_iff : ∀ {n : ℕ} (p : Perm (Fin n)) (a b : Fin n), p⁻¹.SameCycle a b ↔ p.SameCycle a b :=
    fun p a b => ⟨fun ⟨k, hk⟩ => ⟨-k, by simpa using hk⟩, fun ⟨k, hk⟩ => ⟨-k, by simpa using hk⟩⟩
  have hps_sc_inl : ∀ {n m : ℕ} (p : Perm (Fin n)) (q : Perm (Fin m)) (a b : Fin n),
      (permSum p q).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔ p.SameCycle a b := by
    intro n m p q a b
    constructor
    · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩
      have hpow : ∀ (r : ℤ) (u : Fin n), ((permSum p q) ^ r) (finSumFinEquiv (Sum.inl u)) =
          finSumFinEquiv (Sum.inl ((p ^ r) u)) := by
        intro r; induction r using Int.induction_on with
        | zero => intro u; rfl
        | succ r ih => intro u; rw [show (r : ℤ) + 1 = 1 + (r : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply, ih, permSum_inl, zpow_add, zpow_one, Perm.mul_apply]
        | pred r ih => intro u; rw [show -(r : ℤ) - 1 = -1 + -(r : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, ih, permSum_inv, permSum_inl, zpow_add, zpow_neg_one, Perm.mul_apply]
      rw [hpow] at hk; exact Sum.inl.inj (finSumFinEquiv.injective hk)
    · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩
      have hpow : ∀ (r : ℤ) (u : Fin n), ((permSum p q) ^ r) (finSumFinEquiv (Sum.inl u)) =
          finSumFinEquiv (Sum.inl ((p ^ r) u)) := by
        intro r; induction r using Int.induction_on with
        | zero => intro u; rfl
        | succ r ih => intro u; rw [show (r : ℤ) + 1 = 1 + (r : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply, ih, permSum_inl, zpow_add, zpow_one, Perm.mul_apply]
        | pred r ih => intro u; rw [show -(r : ℤ) - 1 = -1 + -(r : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, ih, permSum_inv, permSum_inl, zpow_add, zpow_neg_one, Perm.mul_apply]
      rw [hpow, hk]
  have hy_inl : ∀ w : Fin d₁, y (finSumFinEquiv (Sum.inl w)) = finSumFinEquiv (Sum.inl (y₁ w)) := fun w => by
    rw [hy_eq, permSum_inl]
  refine ⟨x, y, z, hfx, hfy, hfz, hxyz, htr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    rw [show z = Z'⁻¹ from rfl, hsc_inv_iff]
    by_cases ha : z₁.SameCycle u₀ a
    · have h1 : Z'.SameCycle i₁ (finSumFinEquiv (Sum.inl a)) :=
        (sameCycle_mul_swap (permSum z₁⁻¹ z₂⁻¹) hnot_z _).mpr
          (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr ha)))
      have h2 : Z'.SameCycle i₁ (finSumFinEquiv (Sum.inl b)) :=
        (sameCycle_mul_swap (permSum z₁⁻¹ z₂⁻¹) hnot_z _).mpr
          (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr (ha.trans hab))))
      exact h1.symm.trans h2
    · have ha1 : ¬ (permSum z₁⁻¹ z₂⁻¹).SameCycle i₁ (finSumFinEquiv (Sum.inl a)) := fun h =>
        ha ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h))
      have ha2 : ¬ (permSum z₁⁻¹ z₂⁻¹).SameCycle i₂ (finSumFinEquiv (Sum.inl a)) := fun h =>
        permSum_not_sameCycle_lr z₁⁻¹ z₂⁻¹ a u₂ h.symm
      exact (sameCycle_mul_swap_other (permSum z₁⁻¹ z₂⁻¹) ha1 ha2).mpr
        ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hab))
  · intro a b ha hab hsc
    rw [show z = Z'⁻¹ from rfl, hsc_inv_iff] at hsc
    have ha1 : ¬ (permSum z₁⁻¹ z₂⁻¹).SameCycle i₁ (finSumFinEquiv (Sum.inl a)) := fun h =>
      ha ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h))
    have ha2 : ¬ (permSum z₁⁻¹ z₂⁻¹).SameCycle i₂ (finSumFinEquiv (Sum.inl a)) := fun h =>
      permSum_not_sameCycle_lr z₁⁻¹ z₂⁻¹ a u₂ h.symm
    exact hab ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp
      ((sameCycle_mul_swap_other (permSum z₁⁻¹ z₂⁻¹) ha1 ha2).mp hsc)))
  · intro w hw
    have hw1 : ¬ (permSum z₁⁻¹ z₂⁻¹).SameCycle i₁ (finSumFinEquiv (Sum.inl w)) := fun h =>
      hw ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h))
    have hw2 : ¬ (permSum z₁⁻¹ z₂⁻¹).SameCycle i₂ (finSumFinEquiv (Sum.inl w)) := fun h =>
      permSum_not_sameCycle_lr z₁⁻¹ z₂⁻¹ w u₂ h.symm
    rw [show z = Z'⁻¹ from rfl, oL_inv, oL_mul_swap_other (permSum z₁⁻¹ z₂⁻¹) hw1 hw2,
      permSum_oL_inl, oL_inv]
  · intro w hw
    have hsc : Z'.SameCycle i₁ (finSumFinEquiv (Sum.inl w)) :=
      (sameCycle_mul_swap (permSum z₁⁻¹ z₂⁻¹) hnot_z _).mpr
        (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hw)))
    rw [show z = Z'⁻¹ from rfl, oL_inv, ← oL_of_sameCycle hsc,
      oL_mul_swap_left (permSum z₁⁻¹ z₂⁻¹) hnot_z, permSum_oL_inl, permSum_oL_inr,
      oL_inv, oL_inv, hzu₀, hzu₂]
  · intro w hw
    have hw1 : ¬ (permSum x₁⁻¹ x₂⁻¹).SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ w))) := fun h =>
      hw (hsc_x_z1.symm.trans ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h)))
    have hw2 : ¬ (permSum x₁⁻¹ x₂⁻¹).SameCycle j₂ (finSumFinEquiv (Sum.inl (y₁ w))) := fun h =>
      permSum_not_sameCycle_lr x₁⁻¹ x₂⁻¹ (y₁ w) (z₂⁻¹ u₂) h.symm
    constructor
    · rw [hy_inl, show x = X'⁻¹ from rfl, oL_inv, oL_mul_swap_other (permSum x₁⁻¹ x₂⁻¹) hw1 hw2,
        permSum_oL_inl, oL_inv]
    · rw [hy_inl, hy_inl, show x = X'⁻¹ from rfl, hsc_inv_iff]
      intro hsc
      have hj1 : X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ u₀))) :=
        (sameCycle_mul_swap (permSum x₁⁻¹ x₂⁻¹) hnot_x _).mpr
          (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hsc_x_z1)))
      have hjw := (sameCycle_mul_swap (permSum x₁⁻¹ x₂⁻¹) hnot_x _).mp (hj1.trans hsc)
      rcases hjw with h1 | h2
      · exact hw1 h1
      · exact hw2 h2
  · intro w hw
    have hj1 : X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ u₀))) :=
      (sameCycle_mul_swap (permSum x₁⁻¹ x₂⁻¹) hnot_x _).mpr
        (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hsc_x_z1)))
    have hjw : X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ w))) :=
      (sameCycle_mul_swap (permSum x₁⁻¹ x₂⁻¹) hnot_x _).mpr
        (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr (hsc_x_z1.trans hw))))
    constructor
    · rw [hy_inl, show x = X'⁻¹ from rfl, oL_inv, ← oL_of_sameCycle hjw,
        oL_mul_swap_left (permSum x₁⁻¹ x₂⁻¹) hnot_x, permSum_oL_inl, permSum_oL_inr,
        oL_inv, oL_inv, oL_of_sameCycle hsc_x_z1, hxyu₀, oL_of_sameCycle hsc_x_z2, hxyu₂]
    · rw [hy_inl, hy_inl, show x = X'⁻¹ from rfl, hsc_inv_iff]
      exact hj1.symm.trans hjw
  · intro a b hab
    rw [hy_inl, hy_inl, show x = X'⁻¹ from rfl, hsc_inv_iff]
    by_cases ha : x₁.SameCycle (y₁ u₀) (y₁ a)
    · have h1 : X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ a))) :=
        (sameCycle_mul_swap (permSum x₁⁻¹ x₂⁻¹) hnot_x _).mpr
          (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr (hsc_x_z1.trans ha))))
      have h2 : X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ b))) :=
        (sameCycle_mul_swap (permSum x₁⁻¹ x₂⁻¹) hnot_x _).mpr
          (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr (hsc_x_z1.trans (ha.trans hab)))))
      exact h1.symm.trans h2
    · have ha1 : ¬ (permSum x₁⁻¹ x₂⁻¹).SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ a))) := fun h =>
        ha (hsc_x_z1.symm.trans ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h)))
      have ha2 : ¬ (permSum x₁⁻¹ x₂⁻¹).SameCycle j₂ (finSumFinEquiv (Sum.inl (y₁ a))) := fun h =>
        permSum_not_sameCycle_lr x₁⁻¹ x₂⁻¹ (y₁ a) (z₂⁻¹ u₂) h.symm
      exact (sameCycle_mul_swap_other (permSum x₁⁻¹ x₂⁻¹) ha1 ha2).mpr
        ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hab))
  · intro w; rw [hy_eq, permSum_oL_inl]
  · intro a b; rw [hy_eq]; exact hps_sc_inl y₁ y₂ a b

private lemma glue_multiTree_at_y_track {d₁ d₂ f₁ f₂ s₁ w₀ w_t : ℕ}
    {B₁_rem C₁ B_t C_t : Multiset ℕ}
    (x₁ y₁ z₁ : Perm (Fin d₁)) (u₀ : Fin d₁)
    (hxyz₁ : x₁ * y₁ * z₁ = 1) (htr₁ : Transitive x₁ y₁ z₁)
    (hfx₁ : fullCycleType x₁ = f₁ ::ₘ f₂ ::ₘ Multiset.replicate s₁ 1)
    (hfy₁ : fullCycleType y₁ = w₀ ::ₘ B₁_rem)
    (hfz₁ : fullCycleType z₁ = C₁)
    (hyu₀ : oL y₁ u₀ = w₀) (hxyu₀ : oL x₁ (y₁ u₀) = f₂)
    (ht : HasMultiTree d₂ (w_t ::ₘ B_t) C_t) :
    ∃ (x y z : Perm (Fin (d₁ + d₂))),
      fullCycleType x = f₁ ::ₘ (f₂ + (B_t.card + C_t.card)) ::ₘ
        Multiset.replicate (s₁ + (d₂ - (B_t.card + C_t.card))) 1 ∧
      fullCycleType y = (w₀ + w_t) ::ₘ (B₁_rem + B_t) ∧
      fullCycleType z = C₁ + C_t ∧
      x * y * z = 1 ∧ Transitive x y z ∧
      (∀ a b : Fin d₁, y₁.SameCycle a b → y.SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b))) ∧
      (∀ a b : Fin d₁, ¬ y₁.SameCycle u₀ a → ¬ y₁.SameCycle a b →
        ¬ y.SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b))) ∧
      (∀ w : Fin d₁, ¬ y₁.SameCycle u₀ w → oL y (finSumFinEquiv (Sum.inl w)) = oL y₁ w) ∧
      (∀ w : Fin d₁, y₁.SameCycle u₀ w → oL y (finSumFinEquiv (Sum.inl w)) = w₀ + w_t) ∧
      (∀ w : Fin d₁, ¬ x₁.SameCycle (y₁ u₀) (y₁ w) →
        oL x (y (finSumFinEquiv (Sum.inl w))) = oL x₁ (y₁ w) ∧
        ¬ x.SameCycle (y (finSumFinEquiv (Sum.inl u₀))) (y (finSumFinEquiv (Sum.inl w)))) ∧
      (∀ w : Fin d₁, x₁.SameCycle (y₁ u₀) (y₁ w) →
        oL x (y (finSumFinEquiv (Sum.inl w))) = f₂ + (B_t.card + C_t.card) ∧
        x.SameCycle (y (finSumFinEquiv (Sum.inl u₀))) (y (finSumFinEquiv (Sum.inl w)))) ∧
      (∀ a b : Fin d₁, x₁.SameCycle (y₁ a) (y₁ b) →
        x.SameCycle (y (finSumFinEquiv (Sum.inl a))) (y (finSumFinEquiv (Sum.inl b)))) ∧
      (∀ w : Fin d₁, oL z (finSumFinEquiv (Sum.inl w)) = oL z₁ w) ∧
      (∀ a b : Fin d₁, z.SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔
        z₁.SameCycle a b) := by
  have hxyz₁' : x₁⁻¹ * z₁⁻¹ * y₁⁻¹ = 1 := by
    have h1 : y₁ * z₁ = x₁⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz₁)
    rw [mul_assoc, ← mul_inv_rev, h1, inv_inv, inv_mul_cancel]
  have htr₁' : Transitive x₁⁻¹ z₁⁻¹ y₁⁻¹ := by
    rw [transitive_iff_yz hxyz₁']; rw [transitive_iff_yz hxyz₁] at htr₁
    have hle : Subgroup.closure ({y₁, z₁} : Set (Perm (Fin d₁))) ≤
        Subgroup.closure ({z₁⁻¹, y₁⁻¹} : Set (Perm (Fin d₁))) := by
      rw [Subgroup.closure_le]; intro q hq
      rcases Set.mem_insert_iff.mp hq with hqy | hq'
      · rw [hqy, ← inv_inv y₁]; exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · rw [Set.mem_singleton_iff.mp hq', ← inv_inv z₁]
        exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
    intro a b; rcases htr₁ a b with ⟨p, hp, hpa⟩; exact ⟨p, hle hp, hpa⟩
  have hz1_eq : ∀ w : Fin d₁, z₁⁻¹ w = x₁ (y₁ w) := fun w => by
    have h1 : z₁⁻¹ = x₁ * y₁ := by
      calc z₁⁻¹ = (x₁ * y₁ * z₁) * z₁⁻¹ := by rw [hxyz₁, one_mul]
        _ = x₁ * y₁ := by group
    rw [h1, Perm.mul_apply]
  have hsc_x1 : ∀ a b : Fin d₁, x₁⁻¹.SameCycle (z₁⁻¹ a) (z₁⁻¹ b) ↔ x₁.SameCycle (y₁ a) (y₁ b) := by
    intro a b
    rw [sameCycle_inv_iff, hz1_eq a, hz1_eq b]
    have h1 : x₁.SameCycle (y₁ a) (x₁ (y₁ a)) := ⟨1, by simp⟩
    have h2 : x₁.SameCycle (y₁ b) (x₁ (y₁ b)) := ⟨1, by simp⟩
    exact ⟨fun h => h1.trans (h.trans h2.symm), fun h => h1.symm.trans (h.trans h2)⟩
  have hoL_x1 : ∀ w : Fin d₁, oL x₁⁻¹ (z₁⁻¹ w) = oL x₁ (y₁ w) := fun w => by
    rw [oL_inv, hz1_eq w]
    exact (oL_of_sameCycle (⟨1, by simp⟩ : x₁.SameCycle (y₁ w) (x₁ (y₁ w)))).symm
  rcases glue_multiTree_at_z_track x₁⁻¹ z₁⁻¹ y₁⁻¹ u₀ hxyz₁' htr₁'
    (by rw [fullCycleType_inv, hfx₁]) (by rw [fullCycleType_inv, hfz₁])
    (by rw [fullCycleType_inv, hfy₁]) (by rw [oL_inv, hyu₀])
    (by rw [hoL_x1, hxyu₀]) (multiTree_symm ht) with
    ⟨X, Y, Z, hfx, hfy, hfz, hXYZ, htrX, hzsc, hzdisj, hzo_out, hzo_in,
      hxo_out, hxo_in, hxsc, hyo, hysc⟩
  let x := X⁻¹; let y := Z⁻¹; let z := Y⁻¹
  have hxyz : x * y * z = 1 := by
    have h1 : Y * Z = X⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hXYZ)
    have h2 : Z⁻¹ * Y⁻¹ = X := by rw [← mul_inv_rev, h1, inv_inv]
    rw [mul_assoc, h2, inv_mul_cancel]
  have htr : Transitive x y z := by
    rw [transitive_iff_yz hxyz]; rw [transitive_iff_yz hXYZ] at htrX
    have hle : Subgroup.closure ({Y, Z} : Set (Perm (Fin (d₁ + d₂)))) ≤
        Subgroup.closure ({y, z} : Set (Perm (Fin (d₁ + d₂)))) := by
      rw [Subgroup.closure_le]; intro q hq
      rcases Set.mem_insert_iff.mp hq with hqY | hq'
      · rw [hqY, ← inv_inv Y]; exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp [z]))
      · rw [Set.mem_singleton_iff.mp hq', ← inv_inv Z]
        exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp [y]))
    intro a b; rcases htrX a b with ⟨p, hp, hpa⟩; exact ⟨p, hle hp, hpa⟩
  have hY_eq : ∀ w : Fin (d₁ + d₂), y w = x⁻¹ (Y w) := fun w => by
    have h1 : Z⁻¹ = X * Y := by
      calc Z⁻¹ = (X * Y * Z) * Z⁻¹ := by rw [hXYZ, one_mul]
        _ = X * Y := by group
    change Z⁻¹ w = X (Y w); rw [h1, Perm.mul_apply]
  have hoL_x : ∀ w : Fin (d₁ + d₂), oL x (y w) = oL X (Y w) := fun w => by
    rw [hY_eq w]; change oL X⁻¹ (X (Y w)) = oL X (Y w)
    rw [oL_inv]; exact (oL_of_sameCycle (⟨1, by simp⟩ : X.SameCycle (Y w) (X (Y w)))).symm
  have hsc_x : ∀ a b : Fin (d₁ + d₂), x.SameCycle (y a) (y b) ↔ X.SameCycle (Y a) (Y b) := by
    intro a b; rw [hY_eq a, hY_eq b]; change X⁻¹.SameCycle (X (Y a)) (X (Y b)) ↔ _
    rw [sameCycle_inv_iff]
    have h1 : X.SameCycle (Y a) (X (Y a)) := ⟨1, by simp⟩
    have h2 : X.SameCycle (Y b) (X (Y b)) := ⟨1, by simp⟩
    exact ⟨fun h => h1.trans (h.trans h2.symm), fun h => h1.symm.trans (h.trans h2)⟩
  have hcard_comm : C_t.card + B_t.card = B_t.card + C_t.card := add_comm _ _
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fullCycleType_inv, hfx, hcard_comm]
  · rw [fullCycleType_inv, hfz]
  · rw [fullCycleType_inv, hfy]
  · intro a b hab; rw [sameCycle_inv_iff]; exact hzsc a b ((sameCycle_inv_iff _ _ _).mpr hab)
  · intro a b h1 h3; rw [sameCycle_inv_iff]
    exact hzdisj a b (mt (sameCycle_inv_iff _ _ _).mp h1) (mt (sameCycle_inv_iff _ _ _).mp h3)
  · intro w hw; rw [oL_inv, hzo_out w (mt (sameCycle_inv_iff _ _ _).mp hw), oL_inv]
  · intro w hw; rw [oL_inv, hzo_in w ((sameCycle_inv_iff _ _ _).mpr hw)]
  · intro w hw
    have h1 := hxo_out w (mt (hsc_x1 u₀ w).mp hw)
    rw [hoL_x, h1.1, hoL_x1, hsc_x]; exact ⟨rfl, h1.2⟩
  · intro w hw
    have h1 := hxo_in w ((hsc_x1 u₀ w).mpr hw)
    rw [hoL_x, h1.1, hcard_comm, hsc_x]; exact ⟨rfl, h1.2⟩
  · intro a b hab; rw [hsc_x]; exact hxsc a b ((hsc_x1 a b).mpr hab)
  · intro w; rw [oL_inv, hyo w, oL_inv]
  · intro a b; rw [sameCycle_inv_iff, hysc a b, sameCycle_inv_iff]

/-- Single `lift_opA` step on a 2-face map `(x, y, z)` at dart `u`:
    adds one `1`-cycle to `x`, increments `oL y u` and `oL z u` by `1`, and preserves
    every other `y`/`z` cycle length as well as ALL `x`-face incidences and `SameCycle` relations! -/

private lemma lift_opA_2face_track {d f1 f2 s w0 v0 : ℕ} {B_rem C_rem : Multiset ℕ}
    (x y z : Perm (Fin d)) (u : Fin d)
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    (hfx : fullCycleType x = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1)
    (hfy : fullCycleType y = w0 ::ₘ B_rem)
    (hfz : fullCycleType z = v0 ::ₘ C_rem)
    (hyu : oL y u = w0) (hzu : oL z u = v0) :
    ∃ (x' y' z' : Perm (Fin (d + 1))),
      x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
      fullCycleType x' = f1 ::ₘ f2 ::ₘ Multiset.replicate (s + 1) 1 ∧
      fullCycleType y' = (w0 + 1) ::ₘ B_rem ∧
      fullCycleType z' = (v0 + 1) ::ₘ C_rem ∧
      (∀ w : Fin d, oL x' (y' w.succ) = oL x (y w)) ∧
      (∀ a b : Fin d, x'.SameCycle (y' a.succ) (y' b.succ) ↔ x.SameCycle (y a) (y b)) ∧
      (∀ w : Fin d, y.SameCycle u w → oL y' w.succ = oL y w + 1 ∧ y'.SameCycle u.succ w.succ) ∧
      (∀ w : Fin d, ¬ y.SameCycle u w → oL y' w.succ = oL y w ∧ ¬ y'.SameCycle u.succ w.succ) ∧
      (∀ a b : Fin d, y'.SameCycle a.succ b.succ ↔ y.SameCycle a b) ∧
      (∀ w : Fin d, z.SameCycle u w → oL z' w.succ = oL z w + 1 ∧ z'.SameCycle u.succ w.succ) ∧
      (∀ w : Fin d, ¬ z.SameCycle u w → oL z' w.succ = oL z w ∧ ¬ z'.SameCycle u.succ w.succ) ∧
      (∀ a b : Fin d, z'.SameCycle a.succ b.succ ↔ z.SameCycle a b) := by
  rcases lift_opA hxyz htr u with ⟨hxyz', htr', hfx', hfy', hfz', hy_out, hy_in, hz_out, hz_in⟩
  let t := swap u.succ (0 : Fin (d + 1))
  let x' := t * ext0 x * t
  let y' := t * ext0 y
  let z' := ext0 z * t
  have hxpres := lift_opA_x_pres (x := x) (y := y) u
  have hfx_eq : fullCycleType x' = f1 ::ₘ f2 ::ₘ Multiset.replicate (s + 1) 1 := by
    change fullCycleType x' = fullCycleType x + {1} at hfx'
    rw [hfx', hfx, Multiset.cons_add, Multiset.cons_add, add_comm (Multiset.replicate s 1) {1},
      Multiset.singleton_add, Multiset.replicate_succ]
  have hfy_eq : fullCycleType y' = (w0 + 1) ::ₘ B_rem := by
    change fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} at hfy'
    rw [hfy, hyu] at hfy'
    exact add_right_cancel (by rw [hfy']; simp only [← Multiset.singleton_add]; abel :
      fullCycleType y' + {w0} = ((w0 + 1) ::ₘ B_rem) + {w0})
  have hfz_eq : fullCycleType z' = (v0 + 1) ::ₘ C_rem := by
    change fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} at hfz'
    rw [hfz, hzu] at hfz'
    exact add_right_cancel (by rw [hfz']; simp only [← Multiset.singleton_add]; abel :
      fullCycleType z' + {v0} = ((v0 + 1) ::ₘ C_rem) + {v0})
  -- `SameCycle` equivalence on `Fin.succ` for `y'` and `z'`:
  have hy_sc_iff : ∀ a b : Fin d, y'.SameCycle a.succ b.succ ↔ y.SameCycle a b := by
    intro a b
    by_cases ha : y.SameCycle u a
    · constructor
      · intro h; by_cases hb : y.SameCycle u b
        · exact ha.symm.trans hb
        · exfalso; exact (hy_out b hb).2 ((hy_in a ha).2.trans h)
      · intro hab; exact (hy_in a ha).2.symm.trans (hy_in b (ha.trans hab)).2
    · constructor
      · intro h; by_cases hb : y.SameCycle u b
        · exfalso; exact (hy_out a ha).2 ((hy_in b hb).2.trans h.symm)
        · -- Neither `a` nor `b` is in `u`'s `y`-cycle, so `y'` agrees with `ext0 y` on their orbits!
          have hstep : ∀ w : Fin d, ¬ y.SameCycle u w → y' w.succ = (y w).succ := fun w hw => by
            have hne1 : (y w).succ ≠ u.succ := fun h =>
              hw (SameCycle.symm ⟨1, by rw [zpow_one]; exact Fin.succ_injective _ h⟩)
            have hne2 : (y w).succ ≠ 0 := Fin.succ_ne_zero _
            simp only [y', t, Perm.mul_apply, ext0_succ, swap_apply_of_ne_of_ne hne1 hne2]
          have hpow : ∀ n : ℕ, (y' ^ n) a.succ = ((y ^ n) a).succ := by
            intro n; induction n with
            | zero => rfl
            | succ n ih =>
              rw [pow_succ', Perm.mul_apply, ih, hstep ((y ^ n) a) (fun h => ha (h.trans ⟨-(n : ℤ), by simp [zpow_neg]⟩))]
              rw [pow_succ', Perm.mul_apply]
          obtain ⟨m, hm_eq⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq (f := y') h
          exact ⟨(m : ℤ), by rw [zpow_natCast]; exact Fin.succ_injective _ (by rw [← hpow m, hm_eq])⟩
      · intro hab
        have hstep : ∀ w : Fin d, ¬ y.SameCycle u w → y' w.succ = (y w).succ := fun w hw => by
          have hne1 : (y w).succ ≠ u.succ := fun h =>
            hw (SameCycle.symm ⟨1, by rw [zpow_one]; exact Fin.succ_injective _ h⟩)
          have hne2 : (y w).succ ≠ 0 := Fin.succ_ne_zero _
          simp only [y', t, Perm.mul_apply, ext0_succ, swap_apply_of_ne_of_ne hne1 hne2]
        have hpow : ∀ n : ℕ, (y' ^ n) a.succ = ((y ^ n) a).succ := by
          intro n; induction n with
          | zero => rfl
          | succ n ih =>
            rw [pow_succ', Perm.mul_apply, ih, hstep ((y ^ n) a) (fun h => ha (h.trans ⟨-(n : ℤ), by simp [zpow_neg]⟩))]
            rw [pow_succ', Perm.mul_apply]
        obtain ⟨m, hm_eq⟩ := (Equiv.Perm.SameCycle.exists_nat_pow_eq (f := y) hab)
        exact ⟨(m : ℤ), by rw [zpow_natCast, hpow m, hm_eq]⟩
  have hz_sc_iff : ∀ a b : Fin d, z'.SameCycle a.succ b.succ ↔ z.SameCycle a b := by
    intro a b
    by_cases ha : z.SameCycle u a
    · constructor
      · intro h; by_cases hb : z.SameCycle u b
        · exact ha.symm.trans hb
        · exfalso; exact (hz_out b hb).2 ((hz_in a ha).2.trans h)
      · intro hab; exact (hz_in a ha).2.symm.trans (hz_in b (ha.trans hab)).2
    · constructor
      · intro h; by_cases hb : z.SameCycle u b
        · exfalso; exact (hz_out a ha).2 ((hz_in b hb).2.trans h.symm)
        · have hstep : ∀ w : Fin d, ¬ z.SameCycle u w → z' w.succ = (z w).succ := fun w hw => by
            have hne1 : w.succ ≠ u.succ := fun h => hw (by rw [Fin.succ_injective _ h])
            have hne2 : w.succ ≠ 0 := Fin.succ_ne_zero _
            simp only [z', t, Perm.mul_apply, swap_apply_of_ne_of_ne hne1 hne2, ext0_succ]
          have hpow : ∀ n : ℕ, (z' ^ n) a.succ = ((z ^ n) a).succ := by
            intro n; induction n with
            | zero => rfl
            | succ n ih =>
              rw [pow_succ', Perm.mul_apply, ih, hstep ((z ^ n) a) (fun h => ha (h.trans ⟨-(n : ℤ), by simp [zpow_neg]⟩))]
              rw [pow_succ', Perm.mul_apply]
          obtain ⟨m, hm_eq⟩ := (Equiv.Perm.SameCycle.exists_nat_pow_eq (f := z') h)
          exact ⟨(m : ℤ), by rw [zpow_natCast]; exact Fin.succ_injective _ (by rw [← hpow m, hm_eq])⟩
      · intro hab
        have hstep : ∀ w : Fin d, ¬ z.SameCycle u w → z' w.succ = (z w).succ := fun w hw => by
          have hne1 : w.succ ≠ u.succ := fun h => hw (by rw [Fin.succ_injective _ h])
          have hne2 : w.succ ≠ 0 := Fin.succ_ne_zero _
          simp only [z', t, Perm.mul_apply, swap_apply_of_ne_of_ne hne1 hne2, ext0_succ]
        have hpow : ∀ n : ℕ, (z' ^ n) a.succ = ((z ^ n) a).succ := by
          intro n; induction n with
          | zero => rfl
          | succ n ih =>
            rw [pow_succ', Perm.mul_apply, ih, hstep ((z ^ n) a) (fun h => ha (h.trans ⟨-(n : ℤ), by simp [zpow_neg]⟩))]
            rw [pow_succ', Perm.mul_apply]
        obtain ⟨m, hm_eq⟩ := (Equiv.Perm.SameCycle.exists_nat_pow_eq (f := z) hab)
        exact ⟨(m : ℤ), by rw [zpow_natCast, hpow m, hm_eq]⟩
  exact ⟨x', y', z', hxyz', htr', hfx_eq, hfy_eq, hfz_eq, hxpres.1, hxpres.2,
    hy_in, hy_out, hy_sc_iff, hz_in, hz_out, hz_sc_iff⟩

private lemma lift_opA_2face_iter (t : ℕ) :
    ∀ {d f1 f2 s w0 v0 : ℕ} {B_rem C_rem : Multiset ℕ}
    (x y z : Perm (Fin d)) (u : Fin d),
    x * y * z = 1 → Transitive x y z →
    fullCycleType x = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 →
    fullCycleType y = w0 ::ₘ B_rem →
    fullCycleType z = v0 ::ₘ C_rem →
    oL y u = w0 → oL z u = v0 →
    ∃ (x' y' z' : Perm (Fin (d + t))) (emb : Fin d → Fin (d + t)),
      x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
      fullCycleType x' = f1 ::ₘ f2 ::ₘ Multiset.replicate (s + t) 1 ∧
      fullCycleType y' = (w0 + t) ::ₘ B_rem ∧
      fullCycleType z' = (v0 + t) ::ₘ C_rem ∧
      (∀ w : Fin d, oL x' (y' (emb w)) = oL x (y w)) ∧
      (∀ a b : Fin d, x'.SameCycle (y' (emb a)) (y' (emb b)) ↔ x.SameCycle (y a) (y b)) ∧
      (∀ w : Fin d, y.SameCycle u w → oL y' (emb w) = oL y w + t) ∧
      (∀ w : Fin d, ¬ y.SameCycle u w → oL y' (emb w) = oL y w) ∧
      (∀ a b : Fin d, y'.SameCycle (emb a) (emb b) ↔ y.SameCycle a b) ∧
      (∀ w : Fin d, z.SameCycle u w → oL z' (emb w) = oL z w + t) ∧
      (∀ w : Fin d, ¬ z.SameCycle u w → oL z' (emb w) = oL z w) ∧
      (∀ a b : Fin d, z'.SameCycle (emb a) (emb b) ↔ z.SameCycle a b) := by
  induction t with
  | zero =>
    intro d f1 f2 s w0 v0 B_rem C_rem x y z u hxyz htr hfx hfy hfz hyu hzu
    exact ⟨x, y, z, id, hxyz, htr, by simpa using hfx, by simpa using hfy, by simpa using hfz,
      fun _ => rfl, fun _ _ => Iff.rfl, fun _ _ => by simp, fun _ _ => rfl,
      fun _ _ => Iff.rfl, fun _ _ => by simp, fun _ _ => rfl, fun _ _ => Iff.rfl⟩
  | succ t ih =>
    intro d f1 f2 s w0 v0 B_rem C_rem x y z u hxyz htr hfx hfy hfz hyu hzu
    rcases ih x y z u hxyz htr hfx hfy hfz hyu hzu with
      ⟨x1, y1, z1, emb1, hxyz1, htr1, hfx1, hfy1, hfz1, hxo1, hxsc1, hyin1, hyout1, hysc1, hzin1, hzout1, hzsc1⟩
    rcases lift_opA_2face_track x1 y1 z1 (emb1 u) hxyz1 htr1 hfx1 hfy1 hfz1
      (by rw [hyin1 u (SameCycle.refl _ _), hyu])
      (by rw [hzin1 u (SameCycle.refl _ _), hzu]) with
      ⟨x2, y2, z2, hxyz2, htr2, hfx2, hfy2, hfz2, hxo2, hxsc2, hyin2, hyout2, hysc2, hzin2, hzout2, hzsc2⟩
    refine ⟨x2, y2, z2, fun w => (emb1 w).succ, hxyz2, htr2,
      by simpa [Nat.add_assoc] using hfx2, by simpa [Nat.add_assoc] using hfy2,
      by simpa [Nat.add_assoc] using hfz2,
      fun w => (hxo2 (emb1 w)).trans (hxo1 w),
      fun a b => (hxsc2 (emb1 a) (emb1 b)).trans (hxsc1 a b),
      fun w hw => by rw [(hyin2 (emb1 w) ((hysc1 u w).mpr hw)).1, hyin1 w hw]; omega,
      fun w hw => by rw [(hyout2 (emb1 w) (mt (hysc1 u w).mp hw)).1, hyout1 w hw],
      fun a b => (hysc2 (emb1 a) (emb1 b)).trans (hysc1 a b),
      fun w hw => by rw [(hzin2 (emb1 w) ((hzsc1 u w).mpr hw)).1, hzin1 w hw]; omega,
      fun w hw => by rw [(hzout2 (emb1 w) (mt (hzsc1 u w).mp hw)).1, hzout1 w hw],
      fun a b => (hzsc2 (emb1 a) (emb1 b)).trans (hzsc1 a b)⟩

/-- Explicit 2-face `(k, k)` cycle on `Fin (2 * k)` with full `y`- and `z`-orbit tracking:
    `uE i` connects `y_i` to `z_i` (on `F2`), `uO i` connects `y_{i+1}` to `z_i` (on `F1`). -/

private lemma cycle_2k_base (k : ℕ) (hk : 2 ≤ k) :
    ∃ (x y z : Perm (Fin (2 * k))) (uE uO : Fin k → Fin (2 * k)),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = k ::ₘ k ::ₘ Multiset.replicate 0 1 ∧
      fullCycleType y = Multiset.replicate k 2 ∧
      fullCycleType z = Multiset.replicate k 2 ∧
      (∀ i : Fin k, oL y (uE i) = 2 ∧ oL y (uO i) = 2 ∧
        y.SameCycle (uE ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) (uO i)) ∧
      (∀ i : Fin k, oL z (uE i) = 2 ∧ oL z (uO i) = 2 ∧ z.SameCycle (uE i) (uO i)) ∧
      (∀ i : Fin k, oL x (y (uO i)) = k ∧ oL x (y (uE i)) = k ∧ ¬ x.SameCycle (y (uO i)) (y (uE i))) ∧
      (∀ i j : Fin k, i ≠ j → ¬ y.SameCycle (uE i) (uE j)) ∧
      (∀ i j : Fin k, i ≠ j → ¬ z.SameCycle (uE i) (uE j)) ∧
      (∀ i j : Fin k, x.SameCycle (y (uO i)) (y (uO j)) ∧ x.SameCycle (y (uE i)) (y (uE j))) := by
  have hk0 : 0 < k := by omega
  let stepK : Fin k → Fin k := fun i => ⟨(i.val + 1) % k, Nat.mod_lt _ hk0⟩
  let predK : Fin k → Fin k := fun i => ⟨(i.val + k - 1) % k, Nat.mod_lt _ hk0⟩
  have hsp : ∀ i : Fin k, stepK (predK i) = i := fun i => by
    apply Fin.ext; dsimp [stepK, predK]; rw [Nat.mod_add_mod]
    rw [show i.val + k - 1 + 1 = i.val + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  have hps : ∀ i : Fin k, predK (stepK i) = i := fun i => by
    apply Fin.ext; dsimp [stepK, predK]
    rw [show (i.val + 1) % k + k - 1 = (i.val + 1) % k + (k - 1) by omega, Nat.mod_add_mod,
      show i.val + 1 + (k - 1) = i.val + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  let Yp : Perm (Fin k × Fin 2) :=
    { toFun := fun p => (p.1, if p.2.val = 0 then 1 else 0)
      invFun := fun p => (p.1, if p.2.val = 0 then 1 else 0)
      left_inv := fun ⟨i, j⟩ => by fin_cases j <;> rfl
      right_inv := fun ⟨i, j⟩ => by fin_cases j <;> rfl }
  let Zp : Perm (Fin k × Fin 2) :=
    { toFun := fun p => if p.2.val = 0 then (stepK p.1, 1) else (predK p.1, 0)
      invFun := fun p => if p.2.val = 0 then (stepK p.1, 1) else (predK p.1, 0)
      left_inv := fun ⟨i, j⟩ => by fin_cases j <;> simp [hsp, hps]
      right_inv := fun ⟨i, j⟩ => by fin_cases j <;> simp [hsp, hps] }
  let Xp : Perm (Fin k × Fin 2) :=
    { toFun := fun p => if p.2.val = 0 then (predK p.1, 0) else (stepK p.1, 1)
      invFun := fun p => if p.2.val = 0 then (stepK p.1, 0) else (predK p.1, 1)
      left_inv := fun ⟨i, j⟩ => by fin_cases j <;> simp [hsp, hps]
      right_inv := fun ⟨i, j⟩ => by fin_cases j <;> simp [hsp, hps] }
  have hXYZp : Xp * Yp * Zp = 1 := by
    apply Equiv.ext; rintro ⟨i, j⟩; fin_cases j <;> simp [Xp, Yp, Zp, hsp, hps]
  have hYp_sc : ∀ p q : Fin k × Fin 2, Yp.SameCycle p q ↔ p.1 = q.1 := by
    rintro ⟨i1, j1⟩ ⟨i2, j2⟩; constructor
    · rintro ⟨n, hn⟩
      have hf : ∀ (z : ℤ) (a : Fin k × Fin 2), ((Yp ^ z) a).1 = a.1 := fun z => by
        induction z using Int.induction_on with
        | zero => intro a; rfl
        | succ n ih =>
          intro a; rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply]
          have hs : ∀ b : Fin k × Fin 2, (Yp b).1 = b.1 := fun ⟨_, _⟩ => rfl
          rw [hs, ih]
        | pred n ih =>
          intro a; rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply]
          have hs : ∀ b : Fin k × Fin 2, (Yp⁻¹ b).1 = b.1 := fun ⟨_, _⟩ => rfl
          rw [hs, ih]
      exact (hf n (i1, j1)).symm.trans (congrArg Prod.fst hn)
    · intro h; dsimp only at h; subst h
      fin_cases j1 <;> fin_cases j2
      · exact SameCycle.refl _ _
      · exact ⟨1, rfl⟩
      · exact ⟨1, rfl⟩
      · exact SameCycle.refl _ _
  have hZp_sc : ∀ p q : Fin k × Fin 2, Zp.SameCycle p q ↔
      (if p.2.val = 0 then p.1 else predK p.1) = (if q.2.val = 0 then q.1 else predK q.1) := by
    rintro ⟨i1, j1⟩ ⟨i2, j2⟩
    have htag : ∀ a : Fin k × Fin 2,
        (if (Zp a).2.val = 0 then (Zp a).1 else predK (Zp a).1) =
        (if a.2.val = 0 then a.1 else predK a.1) := fun ⟨i, j⟩ => by fin_cases j <;> simp [Zp, hps]
    have htag_inv : ∀ a : Fin k × Fin 2,
        (if (Zp⁻¹ a).2.val = 0 then (Zp⁻¹ a).1 else predK (Zp⁻¹ a).1) =
        (if a.2.val = 0 then a.1 else predK a.1) := fun ⟨i, j⟩ => by fin_cases j <;> simp [Zp, hps]
    constructor
    · rintro ⟨n, hn⟩
      have hf : ∀ (z : ℤ) (a : Fin k × Fin 2),
          (if ((Zp ^ z) a).2.val = 0 then ((Zp ^ z) a).1 else predK ((Zp ^ z) a).1) =
          (if a.2.val = 0 then a.1 else predK a.1) := fun z => by
        induction z using Int.induction_on with
        | zero => intro a; rfl
        | succ n ih =>
          intro a; rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply, htag, ih]
        | pred n ih =>
          intro a; rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, htag_inv, ih]
      exact (hf n (i1, j1)).symm.trans (by rw [hn])
    · intro h; fin_cases j1 <;> fin_cases j2 <;> simp at h
      · subst h; exact SameCycle.refl _ _
      · exact ⟨1, by simp [Zp, h, hsp]⟩
      · exact ⟨1, by simp [Zp, h]⟩
      · have : i1 = i2 := by rw [← hsp i1, ← hsp i2, h]
        subst this; exact SameCycle.refl _ _
  have hXp_pow0 : ∀ (n : ℕ) (i : Fin k), (Xp ^ n) (i, (0 : Fin 2)) = (⟨(i.val + k * n - n) % k, Nat.mod_lt _ hk0⟩, 0) := by
    intro n; induction n with
    | zero => intro i; simp [Nat.mod_eq_of_lt i.isLt]
    | succ n ih =>
      intro i; rw [pow_succ', Perm.mul_apply, ih i]
      show (predK ⟨(i.val + k * n - n) % k, _⟩, 0) = _
      refine Prod.ext (Fin.ext ?_) rfl; dsimp [predK]
      have h1 : (i.val + k * n - n) % k + k - 1 = (i.val + k * n - n) % k + (k - 1) := by omega
      rw [h1, Nat.mod_add_mod]; congr 1
      have : n ≤ k * n := Nat.le_mul_of_pos_left n hk0
      have : k * (n + 1) = k * n + k := Nat.mul_succ k n
      omega
  have hXp_pow1 : ∀ (n : ℕ) (i : Fin k), (Xp ^ n) (i, (1 : Fin 2)) = (⟨(i.val + n) % k, Nat.mod_lt _ hk0⟩, 1) := by
    intro n; induction n with
    | zero => intro i; simp [Nat.mod_eq_of_lt i.isLt]
    | succ n ih =>
      intro i; rw [pow_succ', Perm.mul_apply, ih i]
      show (stepK ⟨(i.val + n) % k, _⟩, 1) = _
      refine Prod.ext (Fin.ext ?_) rfl; dsimp [stepK]; rw [Nat.mod_add_mod]; congr 1
  have hXp_sc : ∀ p q : Fin k × Fin 2, Xp.SameCycle p q ↔ p.2 = q.2 := by
    rintro ⟨i1, j1⟩ ⟨i2, j2⟩; constructor
    · rintro ⟨n, hn⟩
      have hf : ∀ (z : ℤ) (a : Fin k × Fin 2), ((Xp ^ z) a).2 = a.2 := fun z => by
        induction z using Int.induction_on with
        | zero => intro a; rfl
        | succ n ih =>
          intro a; rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply]
          have hs : ∀ b : Fin k × Fin 2, (Xp b).2 = b.2 := fun ⟨_, j⟩ => by fin_cases j <;> rfl
          rw [hs, ih]
        | pred n ih =>
          intro a; rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply]
          have hs : ∀ b : Fin k × Fin 2, (Xp⁻¹ b).2 = b.2 := fun ⟨_, j⟩ => by fin_cases j <;> rfl
          rw [hs, ih]
      exact (hf n (i1, j1)).symm.trans (congrArg Prod.snd hn)
    · intro h; dsimp only at h; subst h; fin_cases j1
      · refine ⟨((i1.val + k - i2.val) % k : ℕ), ?_⟩
        change (Xp ^ (((i1.val + k - i2.val) % k : ℕ) : ℤ)) (i1, (0 : Fin 2)) = (i2, (0 : Fin 2))
        rw [zpow_natCast, hXp_pow0]; refine Prod.ext (Fin.ext ?_) rfl; dsimp only
        set m := (i1.val + k - i2.val) % k
        have hmk : m < k := Nat.mod_lt _ hk0
        have hm_le : m ≤ k * m := Nat.le_mul_of_pos_left m hk0
        have h1 : (i1.val + k * m - m) % k = (i1.val + (k - 1) * m) % k := by
          congr 1; have : k * m = (k - 1) * m + m := by rw [Nat.sub_mul, one_mul]; omega
          omega
        have h2 : i1.val + (k - 1) * m + m = i1.val + k * m := by
          have : (k - 1) * m + m = k * m := by rw [Nat.sub_mul, one_mul]; omega
          omega
        have hmod : (i1.val + (k - 1) * m) % k = i2.val := by
          have hsub : (i2.val + m) % k = i1.val % k := by
            dsimp [m]; rw [Nat.add_mod_mod, show i2.val + (i1.val + k - i2.val) = i1.val + k by omega, Nat.add_mod_right]
          have h3 : (i2.val + m) % k = i1.val := by rwa [Nat.mod_eq_of_lt i1.isLt] at hsub
          have h4 : ((i1.val + (k - 1) * m) + m) % k = (i2.val + m) % k := by
            rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i1.isLt, h3]
          have h5 : (i1.val + (k - 1) * m) % k = i2.val % k := by
            have := congrArg (fun t => (t + (k - m)) % k) h4
            simp only [Nat.mod_add_mod] at this
            rw [show i1.val + (k - 1) * m + m + (k - m) = i1.val + (k - 1) * m + k by omega,
              show i2.val + m + (k - m) = i2.val + k by omega, Nat.add_mod_right, Nat.add_mod_right] at this
            exact this
          rwa [Nat.mod_eq_of_lt i2.isLt] at h5
        rw [h1, hmod]
      · refine ⟨((i2.val + k - i1.val) % k : ℕ), ?_⟩
        change (Xp ^ (((i2.val + k - i1.val) % k : ℕ) : ℤ)) (i1, (1 : Fin 2)) = (i2, (1 : Fin 2))
        rw [zpow_natCast, hXp_pow1]; refine Prod.ext (Fin.ext ?_) rfl; dsimp only
        rw [Nat.add_mod_mod, show i1.val + (i2.val + k - i1.val) = i2.val + k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i2.isLt]
  -- Transport along `φ : Fin k × Fin 2 ≃ Fin (2 * k)` via `finProdFinEquiv.trans (finCongr (mul_comm k 2))`!
  let φ : Fin k × Fin 2 ≃ Fin (2 * k) := finProdFinEquiv.trans (finCongr (Nat.mul_comm k 2))
  let Φ : Perm (Fin k × Fin 2) ≃* Perm (Fin (2 * k)) :=
    { toEquiv := Equiv.permCongr φ
      map_mul' := fun a b => by ext w; simp [Equiv.permCongr_apply] }
  have hΦ_app : ∀ (P : Perm (Fin k × Fin 2)) (a : Fin k × Fin 2), (Φ P) (φ a) = φ (P a) := fun P a => by
    change (Equiv.permCongr φ P) (φ a) = φ (P a); simp [Equiv.permCongr_apply]
  let x := Φ Xp; let y := Φ Yp; let z := Φ Zp
  have hxyz : x * y * z = 1 := by
    change Φ Xp * Φ Yp * Φ Zp = 1
    rw [← map_mul, ← map_mul, hXYZp, map_one]
  have htr : Transitive x y z := by
    rw [transitive_iff_xy hxyz]
    let H := Subgroup.closure ({x, y} : Set (Perm (Fin (2 * k))))
    have hxH : x ∈ H := Subgroup.subset_closure (by simp)
    have hyH : y ∈ H := Subgroup.subset_closure (by simp)
    have h0 : ∀ p : Fin k × Fin 2, ∃ g ∈ H, g (φ (⟨0, hk0⟩, 0)) = φ p := by
      rintro ⟨i, j⟩
      have hsc0 : Xp.SameCycle (⟨0, hk0⟩, (0 : Fin 2)) (i, 0) := (hXp_sc _ _).mpr rfl
      rcases hsc0 with ⟨n, hn⟩
      have hto0 : ∃ g ∈ H, g (φ (⟨0, hk0⟩, 0)) = φ (i, 0) :=
        ⟨x ^ n, Subgroup.zpow_mem H hxH n, by
          rw [show x ^ n = Φ (Xp ^ n) from (map_zpow Φ Xp n).symm, hΦ_app, hn]⟩
      fin_cases j
      · exact hto0
      · rcases hto0 with ⟨g, hg, hgi⟩
        exact ⟨y * g, H.mul_mem hyH hg, by
          rw [Perm.mul_apply, hgi]; exact (hΦ_app Yp (i, 0)).trans (by simp [Yp])⟩
    intro a b
    rcases h0 (φ.symm a) with ⟨ga, hga, hgea⟩
    rcases h0 (φ.symm b) with ⟨gb, hgb, hgeb⟩
    rw [Equiv.apply_symm_apply] at hgea hgeb
    exact ⟨gb * ga⁻¹, H.mul_mem hgb (H.inv_mem hga), by rw [Perm.mul_apply, ← hgea, perm_inv_apply, hgeb]⟩
  have hsc_congr : ∀ (P : Perm (Fin k × Fin 2)) (a b : Fin k × Fin 2),
      (Φ P).SameCycle (φ a) (φ b) ↔ P.SameCycle a b := fun P a b => by
    constructor
    · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
      rw [← map_zpow Φ P n, hΦ_app] at hn
      exact φ.injective hn
    · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
      rw [← map_zpow Φ P n, hΦ_app, hn]
  have hoL_congr : ∀ (P : Perm (Fin k × Fin 2)) (a : Fin k × Fin 2),
      oL (Φ P) (φ a) = (Finset.univ.filter (fun b : Fin k × Fin 2 => P.SameCycle a b)).card := fun P a => by
    simp only [oL]
    refine Finset.card_bij (fun w _ => φ.symm w) ?_ ?_ ?_
    · intro w hw; rw [mem_orbSet] at hw; rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (hsc_congr P a (φ.symm w)).mp (by simpa using hw)⟩
    · intro w1 _ w2 _ h; exact φ.symm.injective h
    · intro b hb; rw [Finset.mem_filter] at hb
      exact ⟨φ b, by rw [mem_orbSet]; exact (hsc_congr P a b).mpr hb.2, Equiv.symm_apply_apply φ b⟩
  have hoL_y : ∀ a : Fin k × Fin 2, oL y (φ a) = 2 := fun ⟨i, j⟩ => by
    rw [hoL_congr Yp (i, j)]
    have hset : Finset.univ.filter (fun b : Fin k × Fin 2 => Yp.SameCycle (i, j) b) = {(i, 0), (i, 1)} := by
      ext ⟨i', j'⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hYp_sc,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      fin_cases j'
      · change i = i' ↔ (i' = i ∧ (0 : Fin 2) = 0 ∨ i' = i ∧ (0 : Fin 2) = 1); simp [eq_comm]
      · change i = i' ↔ (i' = i ∧ (1 : Fin 2) = 0 ∨ i' = i ∧ (1 : Fin 2) = 1); simp [eq_comm]
    rw [hset, Finset.card_pair (fun h => by have := congrArg Prod.snd h; simp at this)]
  have hoL_z : ∀ a : Fin k × Fin 2, oL z (φ a) = 2 := fun ⟨i, j⟩ => by
    rw [hoL_congr Zp (i, j)]
    set i0 : Fin k := if j.val = 0 then i else predK i
    have hset : Finset.univ.filter (fun b : Fin k × Fin 2 => Zp.SameCycle (i, j) b) = {(i0, 0), (stepK i0, 1)} := by
      ext ⟨i', j'⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hZp_sc,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      fin_cases j'
      · change i0 = i' ↔ (i' = i0 ∧ (0 : Fin 2) = 0 ∨ i' = stepK i0 ∧ (0 : Fin 2) = 1)
        simp [eq_comm]
      · change i0 = predK i' ↔ (i' = i0 ∧ (1 : Fin 2) = 0 ∨ i' = stepK i0 ∧ (1 : Fin 2) = 1)
        simp only [show ((1 : Fin 2) = 0) ↔ False by decide,
          and_false, false_or, and_true]
        exact ⟨fun h => by rw [h, hsp], fun h => by rw [h, hps]⟩
    rw [hset, Finset.card_pair (fun h => by have := congrArg Prod.snd h; simp at this)]
  have hoL_x : ∀ a : Fin k × Fin 2, oL x (φ a) = k := fun ⟨i, j⟩ => by
    rw [hoL_congr Xp (i, j)]
    have hset : Finset.univ.filter (fun b : Fin k × Fin 2 => Xp.SameCycle (i, j) b) =
        Finset.univ.image (fun i' : Fin k => (i', j)) := by
      ext ⟨i', j'⟩; simp [hXp_sc, eq_comm]
    rw [hset, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h), Finset.card_fin]
  -- Compute fullCycleType x, y, z using `fullCycleType_eq_of_oL` / `cycleType`
  have hfy : fullCycleType y = Multiset.replicate k 2 := by
    have hall : ∀ a : Fin (2 * k), oL y a = 2 := fun a => by rw [← φ.apply_symm_apply a]; exact hoL_y _
    have hmem : ∀ m ∈ fullCycleType y, m = 2 := fun m hm => by
      rcases exists_mem_oL_of_mem_fullCycleType hm with ⟨a, ha⟩; rw [← ha, hall a]
    have hsum := fullCycleType_sum y
    have hrep := Multiset.eq_replicate.mpr ⟨rfl, hmem⟩
    rw [hrep, Multiset.sum_replicate, smul_eq_mul] at hsum
    rw [hrep]; congr 1; omega
  have hfz : fullCycleType z = Multiset.replicate k 2 := by
    have hall : ∀ a : Fin (2 * k), oL z a = 2 := fun a => by rw [← φ.apply_symm_apply a]; exact hoL_z _
    have hmem : ∀ m ∈ fullCycleType z, m = 2 := fun m hm => by
      rcases exists_mem_oL_of_mem_fullCycleType hm with ⟨a, ha⟩; rw [← ha, hall a]
    have hsum := fullCycleType_sum z
    have hrep := Multiset.eq_replicate.mpr ⟨rfl, hmem⟩
    rw [hrep, Multiset.sum_replicate, smul_eq_mul] at hsum
    rw [hrep]; congr 1; omega
  have hfx : fullCycleType x = k ::ₘ k ::ₘ Multiset.replicate 0 1 := by
    have hall : ∀ a : Fin (2 * k), oL x a = k := fun a => by rw [← φ.apply_symm_apply a]; exact hoL_x _
    have hmem : ∀ m ∈ fullCycleType x, m = k := fun m hm => by
      rcases exists_mem_oL_of_mem_fullCycleType hm with ⟨a, ha⟩; rw [← ha, hall a]
    have hsum := fullCycleType_sum x
    have hrep := Multiset.eq_replicate.mpr ⟨rfl, hmem⟩
    rw [hrep, Multiset.sum_replicate, smul_eq_mul] at hsum
    have hc : (fullCycleType x).card = 2 := by nlinarith only [hsum, hk]
    rw [hrep, hc]; simp
  refine ⟨x, y, z, fun i => φ (i, 0), fun i => φ (stepK i, 1), hxyz, htr, hfx, hfy, hfz, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; exact ⟨hoL_y _, hoL_y _, (hsc_congr Yp _ _).mpr ((hYp_sc _ _).mpr rfl)⟩
  · intro i; exact ⟨hoL_z _, hoL_z _, (hsc_congr Zp _ _).mpr ((hZp_sc _ _).mpr (by simp [hps]))⟩
  · intro i
    have hy1 : y (φ (stepK i, 1)) = φ (stepK i, 0) := (hΦ_app Yp (stepK i, 1)).trans (by simp [Yp])
    have hy2 : y (φ (i, 0)) = φ (i, 1) := (hΦ_app Yp (i, 0)).trans (by simp [Yp])
    rw [hy1, hy2]
    exact ⟨hoL_x _, hoL_x _, fun h => by have := (hXp_sc _ _).mp ((hsc_congr Xp _ _).mp h); simp at this⟩
  · intro i j hij h; exact hij ((hYp_sc _ _).mp ((hsc_congr Yp _ _).mp h))
  · intro i j hij h; have := (hZp_sc _ _).mp ((hsc_congr Zp _ _).mp h); simp at this; exact hij this
  · intro i j
    have hyO : ∀ r : Fin k, y (φ (stepK r, 1)) = φ (stepK r, 0) := fun r => (hΦ_app Yp (stepK r, 1)).trans (by simp [Yp])
    have hyE : ∀ r : Fin k, y (φ (r, 0)) = φ (r, 1) := fun r => (hΦ_app Yp (r, 0)).trans (by simp [Yp])
    rw [hyO i, hyO j, hyE i, hyE j]
    exact ⟨(hsc_congr Xp _ _).mpr ((hXp_sc _ _).mpr rfl), (hsc_congr Xp _ _).mpr ((hXp_sc _ _).mpr rfl)⟩

/-- General `2k`-cycle with arbitrary positive edge multiplicities `eE i, eO i ≥ 1` (`i : Fin k`, `k ≥ 2`):
    `fullCycleType x = [k, k, 1^(D - 2k)]`, `y_i = eE i + eO (pred i)`, `z_i = eE i + eO i`,
    with every vertex `y_i` and `z_i` having tracked darts on BOTH faces `F1` and `F2`! -/

private lemma cycle_2k_of_edges (k : ℕ) (hk : 2 ≤ k) (eE eO : Fin k → ℕ)
    (heE : ∀ i, 1 ≤ eE i) (heO : ∀ i, 1 ≤ eO i) :
    let D := ∑ i : Fin k, (eE i + eO i)
    let predK : Fin k → Fin k := fun i => ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
    let _stepK : Fin k → Fin k := fun i => ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
    ∃ (x y z : Perm (Fin D)) (uE uO : Fin k → Fin D),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = k ::ₘ k ::ₘ Multiset.replicate (D - 2 * k) 1 ∧
      fullCycleType y = Multiset.ofList (List.ofFn fun i : Fin k => eE i + eO (predK i)) ∧
      fullCycleType z = Multiset.ofList (List.ofFn fun i : Fin k => eE i + eO i) ∧
      (∀ i : Fin k, oL y (uE i) = eE i + eO (predK i) ∧
        oL y (uO (predK i)) = eE i + eO (predK i) ∧ y.SameCycle (uE i) (uO (predK i))) ∧
      (∀ i : Fin k, oL z (uE i) = eE i + eO i ∧ oL z (uO i) = eE i + eO i ∧ z.SameCycle (uE i) (uO i)) ∧
      (∀ i : Fin k, oL x (y (uO i)) = k ∧ oL x (y (uE i)) = k ∧ ¬ x.SameCycle (y (uO i)) (y (uE i))) ∧
      (∀ i j : Fin k, i ≠ j → ¬ y.SameCycle (uE i) (uE j)) ∧
      (∀ i j : Fin k, i ≠ j → ¬ z.SameCycle (uE i) (uE j)) ∧
      (∀ i j : Fin k, x.SameCycle (y (uO i)) (y (uO j)) ∧ x.SameCycle (y (uE i)) (y (uE j))) := by
  intro D predK stepK
  have hk0 : 0 < k := by omega
  have hsp : ∀ i : Fin k, stepK (predK i) = i := fun i => by
    apply Fin.ext; dsimp [stepK, predK]; rw [Nat.mod_add_mod]
    rw [show i.val + k - 1 + 1 = i.val + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  have hps : ∀ i : Fin k, predK (stepK i) = i := fun i => by
    apply Fin.ext; dsimp [stepK, predK]
    rw [show (i.val + 1) % k + k - 1 = (i.val + 1) % k + (k - 1) by omega, Nat.mod_add_mod,
      show i.val + 1 + (k - 1) = i.val + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  -- Induct on `n ≤ k`: after step `n`, edges `0..n-1` (both `eE` and `eO`) have been inflated!
  let a : Fin k → ℕ := fun i => eE i - 1
  let b : Fin k → ℕ := fun i => eO i - 1
  let eE_n : ℕ → Fin k → ℕ := fun n i => if i.val < n then eE i else 1
  let eO_n : ℕ → Fin k → ℕ := fun n i => if i.val < n then eO i else 1
  have hstep_ind : ∀ n : ℕ, n ≤ k →
      let Dn := ∑ i : Fin k, (eE_n n i + eO_n n i)
      ∃ (x y z : Perm (Fin Dn)) (uE uO : Fin k → Fin Dn),
        x * y * z = 1 ∧ Transitive x y z ∧
        fullCycleType x = k ::ₘ k ::ₘ Multiset.replicate (Dn - 2 * k) 1 ∧
        fullCycleType y = Multiset.ofList (List.ofFn fun i : Fin k => eE_n n i + eO_n n (predK i)) ∧
        fullCycleType z = Multiset.ofList (List.ofFn fun i : Fin k => eE_n n i + eO_n n i) ∧
        (∀ i : Fin k, oL y (uE i) = eE_n n i + eO_n n (predK i) ∧
          oL y (uO (predK i)) = eE_n n i + eO_n n (predK i) ∧ y.SameCycle (uE i) (uO (predK i))) ∧
        (∀ i : Fin k, oL z (uE i) = eE_n n i + eO_n n i ∧ oL z (uO i) = eE_n n i + eO_n n i ∧ z.SameCycle (uE i) (uO i)) ∧
        (∀ i : Fin k, oL x (y (uO i)) = k ∧ oL x (y (uE i)) = k ∧ ¬ x.SameCycle (y (uO i)) (y (uE i))) ∧
        (∀ i j : Fin k, i ≠ j → ¬ y.SameCycle (uE i) (uE j)) ∧
        (∀ i j : Fin k, i ≠ j → ¬ z.SameCycle (uE i) (uE j)) ∧
        (∀ i j : Fin k, x.SameCycle (y (uO i)) (y (uO j)) ∧ x.SameCycle (y (uE i)) (y (uE j))) := by
    intro n
    induction n with
    | zero =>
      intro _
      have hD0 : (∑ i : Fin k, (eE_n 0 i + eO_n 0 i)) = 2 * k := by
        simp [eE_n, eO_n, mul_comm]
      have hY0 : Multiset.ofList (List.ofFn fun i : Fin k => eE_n 0 i + eO_n 0 (predK i)) = Multiset.replicate k 2 := by
        have h1 : (List.ofFn fun i : Fin k => eE_n 0 i + eO_n 0 (predK i)) = List.replicate k 2 := by
          apply List.ext_getElem; simp; intro i hi _; simp [eE_n, eO_n]
        rw [h1]; rfl
      have hZ0 : Multiset.ofList (List.ofFn fun i : Fin k => eE_n 0 i + eO_n 0 i) = Multiset.replicate k 2 := by
        have h1 : (List.ofFn fun i : Fin k => eE_n 0 i + eO_n 0 i) = List.replicate k 2 := by
          apply List.ext_getElem; simp; intro i hi _; simp [eE_n, eO_n]
        rw [h1]; rfl
      dsimp only
      rw [hD0, hY0, hZ0, Nat.sub_self]
      rcases cycle_2k_base k hk with ⟨x, y, z, uE, uO, hxyz, htr, hfx, hfy, hfz, hy1, hz1, hx1, hyd, hzd, hxsc⟩
      refine ⟨x, y, z, uE, uO, hxyz, htr, hfx, hfy, hfz, ?_, hz1, hx1, hyd, hzd, hxsc⟩
      intro i
      have h1 := hy1 (predK i)
      have hsp' : (⟨((predK i).val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i := hsp i
      rw [hsp'] at h1
      exact ⟨(hy1 i).1, h1.2.1, h1.2.2⟩
    | succ n ih =>
      intro hnk
      rcases ih (by omega) with ⟨x0, y0, z0, uE0, uO0, hxyz0, htr0, hfx0, hfy0, hfz0, hy0, hz0, hx0, hyd0, hzd0, hxsc0⟩
      let i0 : Fin k := ⟨n, by omega⟩
      let j0 : Fin k := stepK i0
      -- Helper: decompose `ofList (ofFn f)` at index `idx` into `f idx ::ₘ rest`
      have hofFn_erase : ∀ (f g : Fin k → ℕ) (idx : Fin k), (∀ r, r ≠ idx → f r = g r) →
          ∃ R : Multiset ℕ,
            Multiset.ofList (List.ofFn f) = f idx ::ₘ R ∧
            Multiset.ofList (List.ofFn g) = g idx ::ₘ R := by
        intro f g idx hother
        have hcoe : ∀ h : Fin k → ℕ, Multiset.ofList (List.ofFn h) = (Finset.univ : Finset (Fin k)).val.map h := by
          intro h; rw [List.ofFn_eq_map]; rfl
        rw [hcoe f, hcoe g]
        have huniv : (Finset.univ : Finset (Fin k)).val = idx ::ₘ (Finset.univ.erase idx).val := by
          exact (Multiset.cons_erase (Finset.mem_univ idx)).symm
        refine ⟨(Finset.univ.erase idx).val.map f, ?_, ?_⟩
        · rw [huniv, Multiset.map_cons]
        · rw [huniv, Multiset.map_cons]; congr 1
          exact Multiset.map_congr rfl (fun r hr => (hother r (Finset.mem_erase.mp (show r ∈ Finset.univ.erase idx from hr)).1).symm)
      -- Step A: inflate `uE0 i0` by `tE := eE i0 - 1`
      set tE := eE i0 - 1
      let eE_mid : Fin k → ℕ := fun i => if i.val < n + 1 then eE i else 1
      have hY_mid_eq : ∀ r : Fin k, r ≠ i0 →
          eE_n n r + eO_n n (predK r) = eE_mid r + eO_n n (predK r) := fun r hr => by
        have hne : r.val ≠ n := fun h => hr (Fin.ext h)
        congr 1; dsimp only [eE_n, eE_mid]
        by_cases hlt : r.val < n
        · rw [if_pos hlt, if_pos (by omega)]
        · rw [if_neg hlt, if_neg (by omega)]
      have hZ_mid_eq : ∀ r : Fin k, r ≠ i0 →
          eE_n n r + eO_n n r = eE_mid r + eO_n n r := fun r hr => by
        have hne : r.val ≠ n := fun h => hr (Fin.ext h)
        congr 1; dsimp only [eE_n, eE_mid]
        by_cases hlt : r.val < n
        · rw [if_pos hlt, if_pos (by omega)]
        · rw [if_neg hlt, if_neg (by omega)]
      rcases hofFn_erase _ _ i0 hY_mid_eq with ⟨RY1, hY0_sp, hY1_sp⟩
      rcases hofFn_erase _ _ i0 hZ_mid_eq with ⟨RZ1, hZ0_sp, hZ1_sp⟩
      have hi0_eE0 : eE_n n i0 = 1 := by simp [eE_n, i0]
      have hi0_eEm : eE_mid i0 = eE i0 := by simp [eE_mid, i0]
      have hY1_val : eE_n n i0 + eO_n n (predK i0) + tE = eE_mid i0 + eO_n n (predK i0) := by
        rw [hi0_eE0, hi0_eEm]; have := heE i0; omega
      have hZ1_val : eE_n n i0 + eO_n n i0 + tE = eE_mid i0 + eO_n n i0 := by
        rw [hi0_eE0, hi0_eEm]; have := heE i0; omega
      rcases lift_opA_2face_iter tE x0 y0 z0 (uE0 i0) hxyz0 htr0 hfx0
        (hfy0.trans hY0_sp) (hfz0.trans hZ0_sp) (hy0 i0).1 (hz0 i0).1 with
        ⟨x1, y1, z1, emb1, hxyz1, htr1, hfx1, hfy1, hfz1, hxo1, hxsc1, hyin1, hyout1, hysc1, hzin1, hzout1, hzsc1⟩
      rw [hY1_val, ← hY1_sp] at hfy1
      rw [hZ1_val, ← hZ1_sp] at hfz1
      -- Step B: inflate `emb1 (uO0 i0)` by `tO := eO i0 - 1`
      set tO := eO i0 - 1
      have hY_fin_eq : ∀ r : Fin k, r ≠ j0 →
          eE_mid r + eO_n n (predK r) = eE_n (n + 1) r + eO_n (n + 1) (predK r) := fun r hr => by
        have hpr_ne : predK r ≠ i0 := fun h => hr (by rw [← hsp r, h])
        have hne : (predK r).val ≠ n := fun h => hpr_ne (Fin.ext h)
        dsimp only [eE_mid, eE_n, eO_n]; congr 1
        by_cases hlt : (predK r).val < n
        · rw [if_pos hlt, if_pos (by omega)]
        · rw [if_neg hlt, if_neg (by omega)]
      have hZ_fin_eq : ∀ r : Fin k, r ≠ i0 →
          eE_mid r + eO_n n r = eE_n (n + 1) r + eO_n (n + 1) r := fun r hr => by
        have hne : r.val ≠ n := fun h => hr (Fin.ext h)
        dsimp only [eE_mid, eE_n, eO_n]; congr 1
        by_cases hlt : r.val < n
        · rw [if_pos hlt, if_pos (by omega)]
        · rw [if_neg hlt, if_neg (by omega)]
      rcases hofFn_erase _ _ j0 hY_fin_eq with ⟨RY2, hY1_sp2, hY2_sp⟩
      rcases hofFn_erase _ _ i0 hZ_fin_eq with ⟨RZ2, hZ1_sp2, hZ2_sp⟩
      have hi0_eO0 : eO_n n i0 = 1 := by simp [eO_n, i0]
      have hi0_eOf : eO_n (n + 1) i0 = eO i0 := by simp [eO_n, i0]
      have hpr_j0 : predK j0 = i0 := hps i0
      have hY2_val : eE_mid j0 + eO_n n (predK j0) + tO = eE_n (n + 1) j0 + eO_n (n + 1) (predK j0) := by
        rw [hpr_j0, hi0_eO0, hi0_eOf]; have := heO i0; simp only [eE_mid, eE_n]; omega
      have hZ2_val : eE_mid i0 + eO_n n i0 + tO = eE_n (n + 1) i0 + eO_n (n + 1) i0 := by
        rw [hi0_eO0, hi0_eOf]; have := heO i0; simp only [eE_mid, eE_n]; omega
      have hj0_ne_i0 : j0 ≠ i0 := fun h => by
        have := congrArg Fin.val h; dsimp [j0, stepK, i0] at this
        by_cases hlt : n + 1 < k
        · rw [Nat.mod_eq_of_lt hlt] at this; omega
        · have h1 : n + 1 = k := by omega
          rw [h1, Nat.mod_self] at this; omega
      have hy1_uO : oL y1 (emb1 (uO0 i0)) = eE_mid j0 + eO_n n (predK j0) := by
        have hnot_sc : ¬ y0.SameCycle (uE0 i0) (uO0 i0) := fun h =>
          hyd0 i0 j0 hj0_ne_i0.symm (h.trans (by rw [← hpr_j0]; exact (hy0 j0).2.2.symm))
        rw [hyout1 (uO0 i0) hnot_sc]
        have h1 := (hy0 j0).2.1; rw [hpr_j0] at h1
        rw [h1, ← hpr_j0, hY_mid_eq j0 hj0_ne_i0]
      have hz1_uO : oL z1 (emb1 (uO0 i0)) = eE_mid i0 + eO_n n i0 := by
        rw [hzin1 (uO0 i0) (hz0 i0).2.2, (hz0 i0).2.1, hZ1_val]
      rcases lift_opA_2face_iter tO x1 y1 z1 (emb1 (uO0 i0)) hxyz1 htr1 hfx1
        (hfy1.trans hY1_sp2) (hfz1.trans hZ1_sp2) hy1_uO hz1_uO with
        ⟨x2, y2, z2, emb2, hxyz2, htr2, hfx2, hfy2, hfz2, hxo2, hxsc2, hyin2, hyout2, hysc2, hzin2, hzout2, hzsc2⟩
      rw [hY2_val, ← hY2_sp] at hfy2
      rw [hZ2_val, ← hZ2_sp] at hfz2
      -- Prove `Dn + tE + tO = D_{n+1}` and transport along `finCongr`!
      have hD_step : (∑ i : Fin k, (eE_n n i + eO_n n i)) + tE + tO =
          ∑ i : Fin k, (eE_n (n + 1) i + eO_n (n + 1) i) := by
        have h1 : (∑ i : Fin k, (eE_n (n + 1) i + eO_n (n + 1) i)) =
            (eE_n (n + 1) i0 + eO_n (n + 1) i0) + ∑ i ∈ Finset.univ.erase i0, (eE_n (n + 1) i + eO_n (n + 1) i) :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ i0)).symm
        have h2 : (∑ i : Fin k, (eE_n n i + eO_n n i)) =
            (eE_n n i0 + eO_n n i0) + ∑ i ∈ Finset.univ.erase i0, (eE_n n i + eO_n n i) :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ i0)).symm
        have h3 : ∑ i ∈ Finset.univ.erase i0, (eE_n (n + 1) i + eO_n (n + 1) i) =
            ∑ i ∈ Finset.univ.erase i0, (eE_n n i + eO_n n i) := by
          apply Finset.sum_congr rfl; intro i hi
          have hne : i.val ≠ n := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
          by_cases hlt : i.val < n
          · simp [eE_n, eO_n, hlt, Nat.lt_succ_of_lt hlt]
          · have hnot : ¬ (i.val < n + 1) := by omega
            simp [eE_n, eO_n, hlt, hnot]
        have h4 : eE_n (n + 1) i0 = eE i0 := by simp [eE_n, i0]
        rw [h1, h2, h3, h4, hi0_eE0, hi0_eO0, hi0_eOf]
        have := heE i0; have := heO i0; omega
      have hDn_ge : 2 * k ≤ ∑ i : Fin k, (eE_n n i + eO_n n i) := by
        have h1 : ∑ i : Fin k, 2 ≤ ∑ i : Fin k, (eE_n n i + eO_n n i) := by
          apply Finset.sum_le_sum; intro i _
          have := heE i; have := heO i; dsimp [eE_n, eO_n]; split_ifs <;> omega
        simpa [mul_comm] using h1
      have hrep_eq : (∑ i : Fin k, (eE_n n i + eO_n n i)) - 2 * k + tE + tO =
          (∑ i : Fin k, (eE_n (n + 1) i + eO_n (n + 1) i)) - 2 * k := by omega
      rw [hrep_eq] at hfx2
      let emb := fun w => emb2 (emb1 w)
      -- Verify orbit lengths of `emb (uE0 i)` and `emb (uO0 i)` before casting!
      have hy2_all : ∀ i : Fin k, oL y2 (emb (uE0 i)) = eE_n (n + 1) i + eO_n (n + 1) (predK i) ∧
          oL y2 (emb (uO0 (predK i))) = eE_n (n + 1) i + eO_n (n + 1) (predK i) ∧
          y2.SameCycle (emb (uE0 i)) (emb (uO0 (predK i))) := by
        intro i
        have hsc12 : y2.SameCycle (emb (uE0 i)) (emb (uO0 (predK i))) :=
          (hysc2 _ _).mpr ((hysc1 _ _).mpr (hy0 i).2.2)
        have hoL_E : oL y2 (emb (uE0 i)) = eE_n (n + 1) i + eO_n (n + 1) (predK i) := by
          have hoL1 : oL y1 (emb1 (uE0 i)) = eE_mid i + eO_n n (predK i) := by
            by_cases hi : i = i0
            · subst hi; rw [hyin1 _ (SameCycle.refl _ _), (hy0 i0).1, hY1_val]
            · rw [hyout1 _ (hyd0 i0 i (Ne.symm hi)), (hy0 i).1, hY_mid_eq i hi]
          by_cases hj : i = j0
          · subst hj
            have hsc_u : y1.SameCycle (emb1 (uO0 i0)) (emb1 (uE0 j0)) :=
              (hysc1 _ _).mpr (by rw [← hpr_j0]; exact (hy0 j0).2.2.symm)
            rw [hyin2 _ hsc_u, hoL1, hY2_val]
          · have hnot_u : ¬ y1.SameCycle (emb1 (uO0 i0)) (emb1 (uE0 i)) := fun h => by
              have h0 := (hysc1 _ _).mp h
              have h1' : y0.SameCycle (uE0 j0) (uO0 i0) := by rw [← hpr_j0]; exact (hy0 j0).2.2
              exact hyd0 j0 i (Ne.symm hj) (h1'.trans h0)
            rw [hyout2 _ hnot_u, hoL1, hY_fin_eq i hj]
        exact ⟨hoL_E, by rw [← oL_of_sameCycle hsc12, hoL_E], hsc12⟩
      have hz2_all : ∀ i : Fin k, oL z2 (emb (uE0 i)) = eE_n (n + 1) i + eO_n (n + 1) i ∧
          oL z2 (emb (uO0 i)) = eE_n (n + 1) i + eO_n (n + 1) i ∧
          z2.SameCycle (emb (uE0 i)) (emb (uO0 i)) := by
        intro i
        have hsc12 : z2.SameCycle (emb (uE0 i)) (emb (uO0 i)) :=
          (hzsc2 _ _).mpr ((hzsc1 _ _).mpr (hz0 i).2.2)
        have hoL_E : oL z2 (emb (uE0 i)) = eE_n (n + 1) i + eO_n (n + 1) i := by
          by_cases hi : i = i0
          · subst hi
            rw [hzin2 _ ((hzsc1 _ _).mpr (hz0 i0).2.2.symm), hzin1 _ (SameCycle.refl _ _), (hz0 i0).1, hZ1_val, hZ2_val]
          · have hnot1 : ¬ z0.SameCycle (uE0 i0) (uE0 i) := hzd0 i0 i (Ne.symm hi)
            have hnot2 : ¬ z1.SameCycle (emb1 (uO0 i0)) (emb1 (uE0 i)) := fun h =>
              hnot1 ((hz0 i0).2.2.trans ((hzsc1 _ _).mp h))
            rw [hzout2 _ hnot2, hzout1 _ hnot1, (hz0 i).1, hZ_mid_eq i hi, hZ_fin_eq i hi]
        exact ⟨hoL_E, by rw [← oL_of_sameCycle hsc12, hoL_E], hsc12⟩
      -- General cast along `hD_step`:
      have hcast : ∀ {D1 D2 : ℕ} (hD : D1 = D2) (x y z : Perm (Fin D1)) (uE uO : Fin k → Fin D1),
          x * y * z = 1 → Transitive x y z →
          fullCycleType x = k ::ₘ k ::ₘ Multiset.replicate (D2 - 2 * k) 1 →
          fullCycleType y = Multiset.ofList (List.ofFn fun i : Fin k => eE_n (n + 1) i + eO_n (n + 1) (predK i)) →
          fullCycleType z = Multiset.ofList (List.ofFn fun i : Fin k => eE_n (n + 1) i + eO_n (n + 1) i) →
          (∀ i : Fin k, oL y (uE i) = eE_n (n + 1) i + eO_n (n + 1) (predK i) ∧
            oL y (uO (predK i)) = eE_n (n + 1) i + eO_n (n + 1) (predK i) ∧ y.SameCycle (uE i) (uO (predK i))) →
          (∀ i : Fin k, oL z (uE i) = eE_n (n + 1) i + eO_n (n + 1) i ∧
            oL z (uO i) = eE_n (n + 1) i + eO_n (n + 1) i ∧ z.SameCycle (uE i) (uO i)) →
          (∀ i : Fin k, oL x (y (uO i)) = k ∧ oL x (y (uE i)) = k ∧ ¬ x.SameCycle (y (uO i)) (y (uE i))) →
          (∀ i j : Fin k, i ≠ j → ¬ y.SameCycle (uE i) (uE j)) →
          (∀ i j : Fin k, i ≠ j → ¬ z.SameCycle (uE i) (uE j)) →
          (∀ i j : Fin k, x.SameCycle (y (uO i)) (y (uO j)) ∧ x.SameCycle (y (uE i)) (y (uE j))) →
          ∃ (x' y' z' : Perm (Fin D2)) (uE' uO' : Fin k → Fin D2),
            x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
            fullCycleType x' = k ::ₘ k ::ₘ Multiset.replicate (D2 - 2 * k) 1 ∧
            fullCycleType y' = Multiset.ofList (List.ofFn fun i : Fin k => eE_n (n + 1) i + eO_n (n + 1) (predK i)) ∧
            fullCycleType z' = Multiset.ofList (List.ofFn fun i : Fin k => eE_n (n + 1) i + eO_n (n + 1) i) ∧
            (∀ i : Fin k, oL y' (uE' i) = eE_n (n + 1) i + eO_n (n + 1) (predK i) ∧
              oL y' (uO' (predK i)) = eE_n (n + 1) i + eO_n (n + 1) (predK i) ∧ y'.SameCycle (uE' i) (uO' (predK i))) ∧
            (∀ i : Fin k, oL z' (uE' i) = eE_n (n + 1) i + eO_n (n + 1) i ∧
              oL z' (uO' i) = eE_n (n + 1) i + eO_n (n + 1) i ∧ z'.SameCycle (uE' i) (uO' i)) ∧
            (∀ i : Fin k, oL x' (y' (uO' i)) = k ∧ oL x' (y' (uE' i)) = k ∧ ¬ x'.SameCycle (y' (uO' i)) (y' (uE' i))) ∧
            (∀ i j : Fin k, i ≠ j → ¬ y'.SameCycle (uE' i) (uE' j)) ∧
            (∀ i j : Fin k, i ≠ j → ¬ z'.SameCycle (uE' i) (uE' j)) ∧
            (∀ i j : Fin k, x'.SameCycle (y' (uO' i)) (y' (uO' j)) ∧ x'.SameCycle (y' (uE' i)) (y' (uE' j))) := by
        intro D1 D2 hD; subst hD; intro x y z uE uO h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
        exact ⟨x, y, z, uE, uO, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
      exact hcast hD_step x2 y2 z2 (fun i => emb (uE0 i)) (fun i => emb (uO0 i))
        hxyz2 htr2 hfx2 hfy2 hfz2 hy2_all hz2_all
        (fun i => ⟨(hxo2 _).trans ((hxo1 _).trans (hx0 i).1), (hxo2 _).trans ((hxo1 _).trans (hx0 i).2.1),
          fun h => (hx0 i).2.2 ((hxsc1 _ _).mp ((hxsc2 _ _).mp h))⟩)
        (fun i j hij h => hyd0 i j hij ((hysc1 _ _).mp ((hysc2 _ _).mp h)))
        (fun i j hij h => hzd0 i j hij ((hzsc1 _ _).mp ((hzsc2 _ _).mp h)))
        (fun i j => ⟨(hxsc2 _ _).mpr ((hxsc1 _ _).mpr (hxsc0 i j).1),
          (hxsc2 _ _).mpr ((hxsc1 _ _).mpr (hxsc0 i j).2)⟩)
  have hfinal := hstep_ind k le_rfl
  have hDeq : (∑ i : Fin k, (eE_n k i + eO_n k i)) = D := by
    apply Finset.sum_congr rfl; intro i _; simp [eE_n, eO_n, i.isLt]
  have hYeq' : ∀ i : Fin k, eE_n k i + eO_n k (predK i) = eE i + eO (predK i) := fun i => by
    simp [eE_n, eO_n, i.isLt, (predK i).isLt]
  have hZeq' : ∀ i : Fin k, eE_n k i + eO_n k i = eE i + eO i := fun i => by
    simp [eE_n, eO_n, i.isLt]
  have hYeq : (fun i : Fin k => eE_n k i + eO_n k (predK i)) = (fun i : Fin k => eE i + eO (predK i)) :=
    funext hYeq'
  have hZeq : (fun i : Fin k => eE_n k i + eO_n k i) = (fun i : Fin k => eE i + eO i) :=
    funext hZeq'
  have hcastD : ∀ {D1 D2 : ℕ} (h : D1 = D2) (P : ℕ → Prop), P D1 → P D2 := fun h _ hp => h ▸ hp
  exact hcastD hDeq (fun D0 =>
    ∃ (x y z : Perm (Fin D0)) (uE uO : Fin k → Fin D0),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = k ::ₘ k ::ₘ Multiset.replicate (D0 - 2 * k) 1 ∧
      fullCycleType y = Multiset.ofList (List.ofFn fun i : Fin k => eE i + eO (predK i)) ∧
      fullCycleType z = Multiset.ofList (List.ofFn fun i : Fin k => eE i + eO i) ∧
      (∀ i : Fin k, oL y (uE i) = eE i + eO (predK i) ∧
        oL y (uO (predK i)) = eE i + eO (predK i) ∧ y.SameCycle (uE i) (uO (predK i))) ∧
      (∀ i : Fin k, oL z (uE i) = eE i + eO i ∧ oL z (uO i) = eE i + eO i ∧ z.SameCycle (uE i) (uO i)) ∧
      (∀ i : Fin k, oL x (y (uO i)) = k ∧ oL x (y (uE i)) = k ∧ ¬ x.SameCycle (y (uO i)) (y (uE i))) ∧
      (∀ i j : Fin k, i ≠ j → ¬ y.SameCycle (uE i) (uE j)) ∧
      (∀ i j : Fin k, i ≠ j → ¬ z.SameCycle (uE i) (uE j)) ∧
      (∀ i j : Fin k, x.SameCycle (y (uO i)) (y (uO j)) ∧ x.SameCycle (y (uE i)) (y (uE j)))) (by
    rcases hfinal with ⟨x, y, z, uE, uO, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    have h4' : fullCycleType y = Multiset.ofList (List.ofFn fun i : Fin k => eE i + eO (predK i)) :=
      h4.trans (congrArg (Multiset.ofList ∘ List.ofFn) hYeq)
    have h5' : fullCycleType z = Multiset.ofList (List.ofFn fun i : Fin k => eE i + eO i) :=
      h5.trans (congrArg (Multiset.ofList ∘ List.ofFn) hZeq)
    exact ⟨x, y, z, uE, uO, h1, h2, h3, h4', h5', fun i => by simpa only [hYeq' i] using h6 i,
      fun i => by simpa only [hZeq' i] using h7 i, h8, h9, h10, h11⟩)

private lemma star_multiTree {L : Multiset ℕ} (hL_ne : L ≠ 0) (hL_pos : ∀ x ∈ L, 0 < x) :
    HasMultiTree L.sum L {L.sum} := by
  have hS_pos : 0 < L.sum := by
    rcases Multiset.exists_mem_of_ne_zero hL_ne with ⟨a, ha⟩
    have := Multiset.sum_erase ha; have := hL_pos a ha; omega
  apply universal_multiTree (L.card + 1)
  · simp
  · exact hL_ne
  · exact Multiset.singleton_ne_zero _
  · exact hL_pos
  · intro y hy; rw [Multiset.mem_singleton.mp hy]; exact hS_pos
  · rfl
  · simp
  · set g := (L + {L.sum}).gcd
    have hge : ∀ x ∈ L, g ≤ x := fun x hx =>
      dvd_le_of_pos (hL_pos x hx) (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hx)))
    have hmul := multiset_sum_ge_mul_card (s := L) (m := g) hge
    simp only [Multiset.card_singleton, Nat.add_sub_cancel]
    rwa [mul_comm]

private lemma c2k_of_eq_list (L : List ℕ) (hk : 2 ≤ L.length) (hL : ∀ x ∈ L, 2 ≤ x) :
    ∃ (x y z : Perm (Fin L.sum)) (uE uO : Fin L.length → Fin L.sum),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = L.length ::ₘ L.length ::ₘ Multiset.replicate (L.sum - 2 * L.length) 1 ∧
      fullCycleType y = (L : Multiset ℕ) ∧
      fullCycleType z = (L : Multiset ℕ) ∧
      (∀ i : Fin L.length, oL y (uE i) = L[i.val] ∧
        oL y (uO ⟨(i.val + L.length - 1) % L.length, Nat.mod_lt _ (by omega)⟩) = L[i.val] ∧
        y.SameCycle (uE i) (uO ⟨(i.val + L.length - 1) % L.length, Nat.mod_lt _ (by omega)⟩)) ∧
      (∀ i : Fin L.length, oL z (uE i) = L[i.val] ∧ oL z (uO i) = L[i.val] ∧ z.SameCycle (uE i) (uO i)) ∧
      (∀ i : Fin L.length, oL x (y (uO i)) = L.length ∧ oL x (y (uE i)) = L.length ∧
        ¬ x.SameCycle (y (uO i)) (y (uE i))) ∧
      (∀ i j : Fin L.length, i ≠ j → ¬ y.SameCycle (uE i) (uE j)) ∧
      (∀ i j : Fin L.length, i ≠ j → ¬ z.SameCycle (uE i) (uE j)) ∧
      (∀ i j : Fin L.length, x.SameCycle (y (uO i)) (y (uO j)) ∧ x.SameCycle (y (uE i)) (y (uE j))) := by
  let eE : Fin L.length → ℕ := fun i => L[i.val] - 1
  let eO : Fin L.length → ℕ := fun _ => 1
  have heE : ∀ i, 1 ≤ eE i := fun i => by have := hL L[i.val] (List.getElem_mem i.isLt); dsimp [eE]; omega
  have hD : (∑ i : Fin L.length, (eE i + eO i)) = L.sum := by
    have h1 : (∑ i : Fin L.length, (eE i + eO i)) = ∑ i : Fin L.length, L[i.val] :=
      Finset.sum_congr rfl (fun i _ => by have := hL L[i.val] (List.getElem_mem i.isLt); dsimp [eE, eO]; omega)
    rw [h1]
    have h2 : L = List.ofFn (fun i : Fin L.length => L[i.val]) := by
      apply List.ext_getElem; simp; intro i hi _; simp
    conv_rhs => rw [h2, List.sum_ofFn]
  have hY : Multiset.ofList (List.ofFn fun i : Fin L.length => eE i + eO ⟨(i.val + L.length - 1) % L.length, Nat.mod_lt _ (by omega)⟩) =
      (L : Multiset ℕ) := by
    congr 1; apply List.ext_getElem; simp; intro i hi _
    have := hL L[i] (List.getElem_mem (by simp at hi; exact hi)); simp only [List.getElem_ofFn, eE, eO]; omega
  have hval : ∀ i : Fin L.length, eE i + eO i = L[i.val] := fun i => by
    have := hL L[i.val] (List.getElem_mem i.isLt); dsimp [eE, eO]; omega
  have hres := cycle_2k_of_edges L.length hk eE eO heE (fun _ => le_rfl)
  dsimp only at hres
  have hcast : ∀ {D1 D2 : ℕ} (h : D1 = D2)
      (P : (D : ℕ) → Prop), P D1 → P D2 := fun h _ hp => h ▸ hp
  rw [hY] at hres
  have hres' := hcast hD (fun D =>
    ∃ (x y z : Perm (Fin D)) (uE uO : Fin L.length → Fin D),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = L.length ::ₘ L.length ::ₘ Multiset.replicate (D - 2 * L.length) 1 ∧
      fullCycleType y = (L : Multiset ℕ) ∧
      fullCycleType z = (L : Multiset ℕ) ∧
      (∀ i : Fin L.length, oL y (uE i) = L[i.val] ∧
        oL y (uO ⟨(i.val + L.length - 1) % L.length, Nat.mod_lt _ (by omega)⟩) = L[i.val] ∧
        y.SameCycle (uE i) (uO ⟨(i.val + L.length - 1) % L.length, Nat.mod_lt _ (by omega)⟩)) ∧
      (∀ i : Fin L.length, oL z (uE i) = L[i.val] ∧ oL z (uO i) = L[i.val] ∧ z.SameCycle (uE i) (uO i)) ∧
      (∀ i : Fin L.length, oL x (y (uO i)) = L.length ∧ oL x (y (uE i)) = L.length ∧
        ¬ x.SameCycle (y (uO i)) (y (uE i))) ∧
      (∀ i j : Fin L.length, i ≠ j → ¬ y.SameCycle (uE i) (uE j)) ∧
      (∀ i j : Fin L.length, i ≠ j → ¬ z.SameCycle (uE i) (uE j)) ∧
      (∀ i j : Fin L.length, x.SameCycle (y (uO i)) (y (uO j)) ∧ x.SameCycle (y (uE i)) (y (uE j)))) (by
    rcases hres with ⟨x, y, z, uE, uO, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    exact ⟨x, y, z, uE, uO, h1, h2, h3, h4, h5, fun i => by simpa [eO, hval i] using h6 i,
      fun i => by simpa [hval i] using h7 i, h8, h9, h10, h11⟩)
  exact hres'

/-- General `2k`-cycle from two arbitrary degree lists `Y, Z` of length `k ≥ 2` (`≥ 2`, equal sum)
    satisfying the integer prefix-sum criterion: for `Q(i) = ∑_{j ≤ i} (Z[j] - Y[j])`,
    `∃ r0 : ℤ, 0 ≤ r0 ∧ ∀ i, 0 ≤ r0 + Q(i) ∧ r0 + Q_prev(i) ≤ (Y[i] : ℤ) - 2`. -/

private lemma cycle_2k_of_prefix (Y Z : List ℕ) (hk : 2 ≤ Y.length) (hlen : Z.length = Y.length)
    (hY2 : ∀ x ∈ Y, 2 ≤ x) (hZ2 : ∀ y ∈ Z, 2 ≤ y) (hsum : Y.sum = Z.sum)
    (r0 : ℤ) (hr0 : 0 ≤ r0)
    (hpref : ∀ i : Fin Y.length,
      let Qprev : ℤ := ∑ j : Fin Y.length, if j.val < i.val then (Z[j.val]'(by omega) : ℤ) - (Y[j.val] : ℤ) else 0
      let Qcur : ℤ := Qprev + ((Z[i.val]'(by omega) : ℤ) - (Y[i.val] : ℤ))
      0 ≤ r0 + Qcur ∧ r0 + Qprev ≤ (Y[i.val] : ℤ) - 2) :
    ∃ (x y z : Perm (Fin Y.sum)) (uE uO : Fin Y.length → Fin Y.sum),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = Y.length ::ₘ Y.length ::ₘ Multiset.replicate (Y.sum - 2 * Y.length) 1 ∧
      fullCycleType y = (Y : Multiset ℕ) ∧
      fullCycleType z = (Z : Multiset ℕ) ∧
      (∀ i : Fin Y.length, oL y (uE i) = Y[i.val] ∧
        oL y (uO ⟨(i.val + Y.length - 1) % Y.length, Nat.mod_lt _ (by omega)⟩) = Y[i.val] ∧
        y.SameCycle (uE i) (uO ⟨(i.val + Y.length - 1) % Y.length, Nat.mod_lt _ (by omega)⟩)) ∧
      (∀ i : Fin Y.length, oL z (uE i) = Z[i.val]'(by omega) ∧ oL z (uO i) = Z[i.val]'(by omega) ∧
        z.SameCycle (uE i) (uO i)) ∧
      (∀ i : Fin Y.length, oL x (y (uO i)) = Y.length ∧ oL x (y (uE i)) = Y.length ∧
        ¬ x.SameCycle (y (uO i)) (y (uE i))) ∧
      (∀ i j : Fin Y.length, i ≠ j → ¬ y.SameCycle (uE i) (uE j)) ∧
      (∀ i j : Fin Y.length, i ≠ j → ¬ z.SameCycle (uE i) (uE j)) ∧
      (∀ i j : Fin Y.length, x.SameCycle (y (uO i)) (y (uO j)) ∧ x.SameCycle (y (uE i)) (y (uE j))) := by
  have _ := hr0
  set k := Y.length
  let Δ : Fin k → ℤ := fun j => (Z[j.val]'(by omega) : ℤ) - (Y[j.val] : ℤ)
  let Qprev : Fin k → ℤ := fun i => ∑ j : Fin k, if j.val < i.val then Δ j else 0
  let Qcur : Fin k → ℤ := fun i => Qprev i + Δ i
  have hQ_sum0 : (∑ j : Fin k, Δ j) = 0 := by
    have hY_fn : (∑ j : Fin k, (Y[j.val] : ℤ)) = (Y.sum : ℤ) := by
      have : Y = List.ofFn (fun j : Fin k => Y[j.val]) := by
        apply List.ext_getElem; simp [k]; intro i hi _; simp
      have h1 : (∑ j : Fin k, Y[j.val]) = Y.sum := by conv_rhs => rw [this, List.sum_ofFn]
      exact_mod_cast h1
    have hZ_fn : (∑ j : Fin k, (Z[j.val]'(by omega) : ℤ)) = (Z.sum : ℤ) := by
      have : Z = List.ofFn (fun j : Fin k => Z[j.val]'(by omega)) := by
        apply List.ext_getElem; simp [k, hlen]; intro i hi _; simp
      have h1 : (∑ j : Fin k, Z[j.val]'(by omega)) = Z.sum := by conv_rhs => rw [this, List.sum_ofFn]
      exact_mod_cast h1
    dsimp [Δ]; rw [Finset.sum_sub_distrib, hZ_fn, hY_fn, hsum, sub_self]
  have hQ_pred : ∀ i : Fin k, Qcur ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩ = Qprev i := by
    intro i
    by_cases hi0 : i.val = 0
    · have hidx : (⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨k - 1, by omega⟩ := by
        apply Fin.ext; simp [hi0, Nat.mod_eq_of_lt (show k - 1 < k by omega)]
      rw [hidx]
      have hQp0 : Qprev i = 0 := by dsimp [Qprev]; simp [hi0]
      rw [hQp0]; dsimp [Qcur, Qprev]
      have h1 := (Finset.add_sum_erase (s := Finset.univ) (f := Δ) (Finset.mem_univ ⟨k - 1, by omega⟩))
      have h2 : ∑ j ∈ Finset.univ.erase ⟨k - 1, by omega⟩, Δ j =
          ∑ j : Fin k, if j.val < k - 1 then Δ j else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
        exact ⟨fun h => by have hjlt : j.val < k := j.isLt; have : j.val ≠ k - 1 := fun heq => h (Fin.ext heq); omega,
               fun h heq => by have := congrArg Fin.val heq; dsimp only at this; omega⟩
      rw [← h2, add_comm, h1, hQ_sum0]
    · have hidx : (⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨i.val - 1, by omega⟩ := by
        apply Fin.ext; dsimp only
        rw [show i.val + k - 1 = (i.val - 1) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hidx]; dsimp [Qcur, Qprev]
      have h1 := (Finset.add_sum_erase (s := Finset.univ) (f := fun j : Fin k => if j.val < i.val then Δ j else 0)
        (Finset.mem_univ ⟨i.val - 1, by omega⟩)).symm
      have h2 := (Finset.add_sum_erase (s := Finset.univ) (f := fun j : Fin k => if j.val < i.val - 1 then Δ j else 0)
        (Finset.mem_univ ⟨i.val - 1, by omega⟩)).symm
      have h3 : ∑ j ∈ Finset.univ.erase ⟨i.val - 1, by omega⟩, (if j.val < i.val then Δ j else 0) =
          ∑ j ∈ Finset.univ.erase ⟨i.val - 1, by omega⟩, (if j.val < i.val - 1 then Δ j else 0) := by
        apply Finset.sum_congr rfl; intro j hj
        have hne : j.val ≠ i.val - 1 := fun heq => (Finset.mem_erase.mp hj).1 (Fin.ext heq)
        by_cases hlt : j.val < i.val - 1
        · simp [hlt, show j.val < i.val by omega]
        · simp [hlt, show ¬ (j.val < i.val) by omega]
      rw [h1, h3, h2]; simp [show i.val - 1 < i.val by omega]; ring
  have hQprev_nn : ∀ i : Fin k, 0 ≤ r0 + Qprev i := fun i => by
    rw [← hQ_pred i]; exact (hpref ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩).1
  let eE : Fin k → ℕ := fun i => ((Y[i.val] : ℤ) - 2 - (r0 + Qprev i)).toNat + 1
  let eO : Fin k → ℕ := fun i => (r0 + Qcur i).toNat + 1
  have heE : ∀ i, 1 ≤ eE i := fun _ => by dsimp [eE]; omega
  have heO : ∀ i, 1 ≤ eO i := fun _ => by dsimp [eO]; omega
  have hY_eq : ∀ i : Fin k, eE i + eO ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩ = Y[i.val] := fun i => by
    dsimp only [eE, eO]; rw [hQ_pred i]
    have h1 := (hpref i).2; have h2 := hQprev_nn i
    have h3 : 2 ≤ Y[i.val] := hY2 _ (List.getElem_mem i.isLt)
    dsimp only [Qprev, Δ, k] at h1 h2 ⊢
    omega
  have hZ_eq : ∀ i : Fin k, eE i + eO i = Z[i.val]'(by omega) := fun i => by
    dsimp only [eE, eO]
    have h1 := (hpref i).1; have h2 := (hpref i).2; have h3 := hQprev_nn i
    have h5 : 2 ≤ Y[i.val] := hY2 _ (List.getElem_mem i.isLt)
    have h6 : 2 ≤ Z[i.val]'(by omega) := hZ2 _ (List.getElem_mem (by omega))
    dsimp only [Qcur, Qprev, Δ, k] at h1 h2 h3 ⊢
    omega
  have hD : (∑ i : Fin k, (eE i + eO i)) = Y.sum := by
    rw [Finset.sum_congr rfl (fun i _ => hZ_eq i)]
    have : Z = List.ofFn (fun i : Fin k => Z[i.val]'(by omega)) := by
      apply List.ext_getElem; simp [k, hlen]; intro i hi _; simp
    rw [hsum]; conv_rhs => rw [this, List.sum_ofFn]
  have hY_ms : Multiset.ofList (List.ofFn fun i : Fin k => eE i + eO ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩) =
      (Y : Multiset ℕ) := by
    congr 1; apply List.ext_getElem; simp [k]; intro i hi _; simpa using hY_eq ⟨i, by simp [k] at hi; exact hi⟩
  have hZ_ms : Multiset.ofList (List.ofFn fun i : Fin k => eE i + eO i) = (Z : Multiset ℕ) := by
    congr 1; apply List.ext_getElem; simp [k, hlen]; intro i hi _; simpa using hZ_eq ⟨i, by simp [k] at hi; exact hi⟩
  have hres := cycle_2k_of_edges k hk eE eO heE heO
  dsimp only at hres
  rw [hY_ms, hZ_ms] at hres
  have hcast : ∀ {D1 D2 : ℕ} (h : D1 = D2) (P : ℕ → Prop), P D1 → P D2 := fun h _ hp => h ▸ hp
  exact hcast hD (fun D =>
    ∃ (x y z : Perm (Fin D)) (uE uO : Fin k → Fin D),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = k ::ₘ k ::ₘ Multiset.replicate (D - 2 * k) 1 ∧
      fullCycleType y = (Y : Multiset ℕ) ∧ fullCycleType z = (Z : Multiset ℕ) ∧
      (∀ i : Fin k, oL y (uE i) = Y[i.val] ∧
        oL y (uO ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩) = Y[i.val] ∧
        y.SameCycle (uE i) (uO ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩)) ∧
      (∀ i : Fin k, oL z (uE i) = Z[i.val]'(by omega) ∧ oL z (uO i) = Z[i.val]'(by omega) ∧
        z.SameCycle (uE i) (uO i)) ∧
      (∀ i : Fin k, oL x (y (uO i)) = k ∧ oL x (y (uE i)) = k ∧ ¬ x.SameCycle (y (uO i)) (y (uE i))) ∧
      (∀ i j : Fin k, i ≠ j → ¬ y.SameCycle (uE i) (uE j)) ∧
      (∀ i j : Fin k, i ≠ j → ¬ z.SameCycle (uE i) (uE j)) ∧
      (∀ i j : Fin k, x.SameCycle (y (uO i)) (y (uO j)) ∧ x.SameCycle (y (uE i)) (y (uE j)))) (by
    rcases hres with ⟨x, y, z, uE, uO, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    exact ⟨x, y, z, uE, uO, h1, h2, h3, h4, h5, fun i => by simpa [hY_eq i] using h6 i,
      fun i => by simpa [hZ_eq i] using h7 i, h8, h9, h10, h11⟩)

/-- Attach an arbitrary multiset of white leaves `L1` (on `F1`) and `L2` (on `F2`) onto a tracked black vertex `u1/u2`
    of a `2`-face map, preserving all other tracked vertices and face cycles! -/

private lemma attach_white_stars_at_z {d f1 f2 s dz : ℕ} {B_all Z_rem L1 L2 : Multiset ℕ}
    (x y z : Perm (Fin d)) (u1 u2 : Fin d)
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    (hfx : fullCycleType x = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1)
    (hfy : fullCycleType y = B_all) (hfz : fullCycleType z = dz ::ₘ Z_rem)
    (hz1 : oL z u1 = dz) (hz2 : oL z u2 = dz) (hzsc : z.SameCycle u1 u2)
    (hx1 : oL x (y u1) = f1) (hx2 : oL x (y u2) = f2) (hxnot : ¬ x.SameCycle (y u1) (y u2))
    (hL1 : ∀ w ∈ L1, 0 < w) (hL2 : ∀ w ∈ L2, 0 < w) :
    ∃ (x' y' z' : Perm (Fin (d + L1.sum + L2.sum))) (emb : Fin d → Fin (d + L1.sum + L2.sum)),
      x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
      fullCycleType x' = (f1 + L1.card) ::ₘ (f2 + L2.card) ::ₘ Multiset.replicate (s + (L1.sum - L1.card) + (L2.sum - L2.card)) 1 ∧
      fullCycleType y' = B_all + L1 + L2 ∧
      fullCycleType z' = (dz + L1.sum + L2.sum) ::ₘ Z_rem ∧
      (∀ a b, z.SameCycle a b → z'.SameCycle (emb a) (emb b)) ∧
      (∀ a b, ¬ z.SameCycle u1 a → ¬ z.SameCycle a b → ¬ z'.SameCycle (emb a) (emb b)) ∧
      (∀ w, ¬ z.SameCycle u1 w → oL z' (emb w) = oL z w) ∧
      (∀ w, z.SameCycle u1 w → oL z' (emb w) = dz + L1.sum + L2.sum) ∧
      (∀ w, oL y' (emb w) = oL y w) ∧
      (∀ a b, y'.SameCycle (emb a) (emb b) ↔ y.SameCycle a b) ∧
      (∀ w, x.SameCycle (y u1) (y w) → oL x' (y' (emb w)) = f1 + L1.card ∧ x'.SameCycle (y' (emb u1)) (y' (emb w))) ∧
      (∀ w, x.SameCycle (y u2) (y w) → oL x' (y' (emb w)) = f2 + L2.card ∧ x'.SameCycle (y' (emb u2)) (y' (emb w))) ∧
      (∀ a b, x.SameCycle (y a) (y b) → x'.SameCycle (y' (emb a)) (y' (emb b))) ∧
      ¬ x'.SameCycle (y' (emb u1)) (y' (emb u2)) := by
  have _ := hz2
  have hstep1 : ∃ (x1 y1 z1 : Perm (Fin (d + L1.sum))) (emb1 : Fin d → Fin (d + L1.sum)),
      x1 * y1 * z1 = 1 ∧ Transitive x1 y1 z1 ∧
      fullCycleType x1 = (f1 + L1.card) ::ₘ f2 ::ₘ Multiset.replicate (s + (L1.sum - L1.card)) 1 ∧
      fullCycleType y1 = B_all + L1 ∧
      fullCycleType z1 = (dz + L1.sum) ::ₘ Z_rem ∧
      (∀ a b, z.SameCycle a b → z1.SameCycle (emb1 a) (emb1 b)) ∧
      (∀ a b, ¬ z.SameCycle u1 a → ¬ z.SameCycle a b → ¬ z1.SameCycle (emb1 a) (emb1 b)) ∧
      (∀ w, ¬ z.SameCycle u1 w → oL z1 (emb1 w) = oL z w) ∧
      (∀ w, z.SameCycle u1 w → oL z1 (emb1 w) = dz + L1.sum) ∧
      (∀ w, oL y1 (emb1 w) = oL y w) ∧
      (∀ a b, y1.SameCycle (emb1 a) (emb1 b) ↔ y.SameCycle a b) ∧
      (∀ w, x.SameCycle (y u1) (y w) → oL x1 (y1 (emb1 w)) = f1 + L1.card ∧ x1.SameCycle (y1 (emb1 u1)) (y1 (emb1 w))) ∧
      (∀ w, ¬ x.SameCycle (y u1) (y w) → oL x1 (y1 (emb1 w)) = oL x (y w) ∧ ¬ x1.SameCycle (y1 (emb1 u1)) (y1 (emb1 w))) ∧
      (∀ a b, x.SameCycle (y a) (y b) → x1.SameCycle (y1 (emb1 a)) (y1 (emb1 b))) := by
    by_cases hL10 : L1 = 0
    · subst hL10; simp only [Multiset.sum_zero, Multiset.card_zero, add_zero, Nat.sub_self]
      exact ⟨x, y, z, id, hxyz, htr, hfx, hfy, hfz, fun _ _ h => h, fun _ _ _ h => h, fun _ _ => rfl,
        fun w hw => (oL_of_sameCycle hw).symm.trans hz1, fun _ => rfl, fun _ _ => Iff.rfl,
        fun w hw => ⟨(oL_of_sameCycle hw).symm.trans hx1, hw⟩, fun w hw => ⟨rfl, hw⟩, fun _ _ h => h⟩
    · have hst : HasMultiTree L1.sum L1 (L1.sum ::ₘ 0) := by simpa using star_multiTree hL10 hL1
      rcases glue_multiTree_at_z_track x y z u1 hxyz htr (by rw [hfx, Multiset.cons_swap]) hfy hfz hz1 hx1 hst with
        ⟨x1, y1, z1, hfx1, hfy1, hfz1, hxyz1, htr1, hzsc1, hzdisj1, hzo_out1, hzo_in1, hxo_out1, hxo_in1, hxsc1, hyo1, hysc1⟩
      have hfx1' : fullCycleType x1 = (f1 + L1.card) ::ₘ f2 ::ₘ Multiset.replicate (s + (L1.sum - L1.card)) 1 := by
        rw [hfx1, Multiset.cons_swap]; simp
      have hfz1' : fullCycleType z1 = (dz + L1.sum) ::ₘ Z_rem := by simpa using hfz1
      exact ⟨x1, y1, z1, fun w => finSumFinEquiv (Sum.inl w), hxyz1, htr1, hfx1', hfy1, hfz1',
        hzsc1, hzdisj1, hzo_out1, hzo_in1, hyo1, hysc1,
        fun w hw => by simpa using hxo_in1 w hw, hxo_out1, hxsc1⟩
  rcases hstep1 with ⟨x1, y1, z1, emb1, hxyz1, htr1, hfx1, hfy1, hfz1, hzsc1, hzdisj1, hzo_out1, hzo_in1, hyo1, hysc1, hxo_in1, hxo_out1, hxsc1⟩
  by_cases hL20 : L2 = 0
  · subst hL20; simp only [Multiset.sum_zero, Multiset.card_zero, add_zero, Nat.sub_self]
    refine ⟨x1, y1, z1, emb1, hxyz1, htr1, hfx1, hfy1, hfz1, hzsc1, hzdisj1, hzo_out1, hzo_in1, hyo1, hysc1,
      hxo_in1, ?_, hxsc1, (hxo_out1 u2 hxnot).2⟩
    intro w hw
    have hnot1 : ¬ x.SameCycle (y u1) (y w) := fun h => hxnot (h.trans hw.symm)
    exact ⟨(hxo_out1 w hnot1).1.trans ((oL_of_sameCycle hw).symm.trans hx2), hxsc1 u2 w hw⟩
  · have hst2 : HasMultiTree L2.sum L2 (L2.sum ::ₘ 0) := by simpa using star_multiTree hL20 hL2
    have hz1_u2 : oL z1 (emb1 u2) = dz + L1.sum := hzo_in1 u2 hzsc
    have hx1_u2 : oL x1 (y1 (emb1 u2)) = f2 := by rw [(hxo_out1 u2 hxnot).1, hx2]
    rcases glue_multiTree_at_z_track x1 y1 z1 (emb1 u2) hxyz1 htr1 hfx1 hfy1 hfz1 hz1_u2 hx1_u2 hst2 with
      ⟨x2, y2, z2, hfx2, hfy2, hfz2, hxyz2, htr2, hzsc2, hzdisj2, hzo_out2, hzo_in2, hxo_out2, hxo_in2, hxsc2, hyo2, hysc2⟩
    let emb : Fin d → Fin (d + L1.sum + L2.sum) := fun w => finSumFinEquiv (Sum.inl (emb1 w))
    have hsc12 : z1.SameCycle (emb1 u1) (emb1 u2) := hzsc1 u1 u2 hzsc
    have hnot_x12 : ¬ x1.SameCycle (y1 (emb1 u2)) (y1 (emb1 u1)) := fun h => (hxo_out1 u2 hxnot).2 h.symm
    refine ⟨x2, y2, z2, emb, hxyz2, htr2, by simpa using hfx2, hfy2, by simpa using hfz2,
      fun a b hab => hzsc2 _ _ (hzsc1 a b hab),
      fun a b ha hab => hzdisj2 _ _ (fun h => hzdisj1 a u1 ha (fun h' => ha h'.symm) (hsc12.trans h).symm) (hzdisj1 a b ha hab),
      fun w hw => by dsimp only [emb]; rw [hzo_out2 _ (fun h => hzdisj1 w u1 hw (fun h' => hw h'.symm) (hsc12.trans h).symm), hzo_out1 w hw],
      fun w hw => hzo_in2 _ (hsc12.symm.trans (hzsc1 u1 w hw)),
      fun w => by rw [hyo2, hyo1],
      fun a b => (hysc2 _ _).trans (hysc1 a b),
      fun w hw => ?_, fun w hw => ?_, fun a b hab => hxsc2 _ _ (hxsc1 a b hab), ?_⟩
    · have h1 := hxo_in1 w hw
      have hnot2 : ¬ x1.SameCycle (y1 (emb1 u2)) (y1 (emb1 w)) := fun h => hnot_x12 (h.trans h1.2.symm)
      exact ⟨by rw [(hxo_out2 _ hnot2).1, h1.1], hxsc2 _ _ h1.2⟩
    · have h2 := hxo_in2 _ (hxsc1 u2 w hw)
      exact ⟨by change oL x2 (y2 (finSumFinEquiv (Sum.inl (emb1 w)))) = f2 + L2.card; rw [h2.1]; simp, h2.2⟩
    · exact fun h => (hxo_out2 _ hnot_x12).2 h.symm

/-- Symmetric twin of `attach_white_stars_at_z`: attaches black leaves `L1` (on `F1`) and `L2` (on `F2`)
    onto a tracked white vertex `u1/u2` of a `2`-face map! -/

private lemma attach_black_stars_at_y {d f1 f2 s dy : ℕ} {Y_rem C_all L1 L2 : Multiset ℕ}
    (x y z : Perm (Fin d)) (u1 u2 : Fin d)
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    (hfx : fullCycleType x = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1)
    (hfy : fullCycleType y = dy ::ₘ Y_rem) (hfz : fullCycleType z = C_all)
    (hy1 : oL y u1 = dy) (hy2 : oL y u2 = dy) (hysc : y.SameCycle u1 u2)
    (hx1 : oL x (y u1) = f1) (hx2 : oL x (y u2) = f2) (hxnot : ¬ x.SameCycle (y u1) (y u2))
    (hL1 : ∀ v ∈ L1, 0 < v) (hL2 : ∀ v ∈ L2, 0 < v) :
    ∃ (x' y' z' : Perm (Fin (d + L1.sum + L2.sum))) (emb : Fin d → Fin (d + L1.sum + L2.sum)),
      x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
      fullCycleType x' = (f1 + L1.card) ::ₘ (f2 + L2.card) ::ₘ Multiset.replicate (s + (L1.sum - L1.card) + (L2.sum - L2.card)) 1 ∧
      fullCycleType y' = (dy + L1.sum + L2.sum) ::ₘ Y_rem ∧
      fullCycleType z' = C_all + L1 + L2 ∧
      (∀ a b, y.SameCycle a b → y'.SameCycle (emb a) (emb b)) ∧
      (∀ a b, ¬ y.SameCycle u1 a → ¬ y.SameCycle a b → ¬ y'.SameCycle (emb a) (emb b)) ∧
      (∀ w, ¬ y.SameCycle u1 w → oL y' (emb w) = oL y w) ∧
      (∀ w, y.SameCycle u1 w → oL y' (emb w) = dy + L1.sum + L2.sum) ∧
      (∀ w, oL z' (emb w) = oL z w) ∧
      (∀ a b, z'.SameCycle (emb a) (emb b) ↔ z.SameCycle a b) ∧
      (∀ w, x.SameCycle (y u1) (y w) → oL x' (y' (emb w)) = f1 + L1.card ∧ x'.SameCycle (y' (emb u1)) (y' (emb w))) ∧
      (∀ w, x.SameCycle (y u2) (y w) → oL x' (y' (emb w)) = f2 + L2.card ∧ x'.SameCycle (y' (emb u2)) (y' (emb w))) ∧
      (∀ a b, x.SameCycle (y a) (y b) → x'.SameCycle (y' (emb a)) (y' (emb b))) ∧
      ¬ x'.SameCycle (y' (emb u1)) (y' (emb u2)) := by
  have _ := hy2
  have hstep1 : ∃ (x1 y1 z1 : Perm (Fin (d + L1.sum))) (emb1 : Fin d → Fin (d + L1.sum)),
      x1 * y1 * z1 = 1 ∧ Transitive x1 y1 z1 ∧
      fullCycleType x1 = (f1 + L1.card) ::ₘ f2 ::ₘ Multiset.replicate (s + (L1.sum - L1.card)) 1 ∧
      fullCycleType y1 = (dy + L1.sum) ::ₘ Y_rem ∧
      fullCycleType z1 = C_all + L1 ∧
      (∀ a b, y.SameCycle a b → y1.SameCycle (emb1 a) (emb1 b)) ∧
      (∀ a b, ¬ y.SameCycle u1 a → ¬ y.SameCycle a b → ¬ y1.SameCycle (emb1 a) (emb1 b)) ∧
      (∀ w, ¬ y.SameCycle u1 w → oL y1 (emb1 w) = oL y w) ∧
      (∀ w, y.SameCycle u1 w → oL y1 (emb1 w) = dy + L1.sum) ∧
      (∀ w, oL z1 (emb1 w) = oL z w) ∧
      (∀ a b, z1.SameCycle (emb1 a) (emb1 b) ↔ z.SameCycle a b) ∧
      (∀ w, x.SameCycle (y u1) (y w) → oL x1 (y1 (emb1 w)) = f1 + L1.card ∧ x1.SameCycle (y1 (emb1 u1)) (y1 (emb1 w))) ∧
      (∀ w, ¬ x.SameCycle (y u1) (y w) → oL x1 (y1 (emb1 w)) = oL x (y w) ∧ ¬ x1.SameCycle (y1 (emb1 u1)) (y1 (emb1 w))) ∧
      (∀ a b, x.SameCycle (y a) (y b) → x1.SameCycle (y1 (emb1 a)) (y1 (emb1 b))) := by
    by_cases hL10 : L1 = 0
    · subst hL10; simp only [Multiset.sum_zero, Multiset.card_zero, add_zero, Nat.sub_self]
      exact ⟨x, y, z, id, hxyz, htr, hfx, hfy, hfz, fun _ _ h => h, fun _ _ _ h => h, fun _ _ => rfl,
        fun w hw => (oL_of_sameCycle hw).symm.trans hy1, fun _ => rfl, fun _ _ => Iff.rfl,
        fun w hw => ⟨(oL_of_sameCycle hw).symm.trans hx1, hw⟩, fun w hw => ⟨rfl, hw⟩, fun _ _ h => h⟩
    · have hst : HasMultiTree L1.sum (L1.sum ::ₘ 0) L1 := by simpa using multiTree_symm (star_multiTree hL10 hL1)
      rcases glue_multiTree_at_y_track x y z u1 hxyz htr (by rw [hfx, Multiset.cons_swap]) hfy hfz hy1 hx1 hst with
        ⟨x1, y1, z1, hfx1, hfy1, hfz1, hxyz1, htr1, hysc1, hydisj1, hyo_out1, hyo_in1, hxo_out1, hxo_in1, hxsc1, hzo1, hzsc1⟩
      have hfx1' : fullCycleType x1 = (f1 + L1.card) ::ₘ f2 ::ₘ Multiset.replicate (s + (L1.sum - L1.card)) 1 := by
        rw [hfx1, Multiset.cons_swap]; simp
      have hfy1' : fullCycleType y1 = (dy + L1.sum) ::ₘ Y_rem := by simpa using hfy1
      exact ⟨x1, y1, z1, fun w => finSumFinEquiv (Sum.inl w), hxyz1, htr1, hfx1', hfy1', hfz1,
        hysc1, hydisj1, hyo_out1, hyo_in1, hzo1, hzsc1,
        fun w hw => by simpa using hxo_in1 w hw, hxo_out1, hxsc1⟩
  rcases hstep1 with ⟨x1, y1, z1, emb1, hxyz1, htr1, hfx1, hfy1, hfz1, hysc1, hydisj1, hyo_out1, hyo_in1, hzo1, hzsc1, hxo_in1, hxo_out1, hxsc1⟩
  by_cases hL20 : L2 = 0
  · subst hL20; simp only [Multiset.sum_zero, Multiset.card_zero, add_zero, Nat.sub_self]
    refine ⟨x1, y1, z1, emb1, hxyz1, htr1, hfx1, hfy1, hfz1, hysc1, hydisj1, hyo_out1, hyo_in1, hzo1, hzsc1,
      hxo_in1, ?_, hxsc1, (hxo_out1 u2 hxnot).2⟩
    intro w hw
    have hnot1 : ¬ x.SameCycle (y u1) (y w) := fun h => hxnot (h.trans hw.symm)
    exact ⟨(hxo_out1 w hnot1).1.trans ((oL_of_sameCycle hw).symm.trans hx2), hxsc1 u2 w hw⟩
  · have hst2 : HasMultiTree L2.sum (L2.sum ::ₘ 0) L2 := by simpa using multiTree_symm (star_multiTree hL20 hL2)
    have hy1_u2 : oL y1 (emb1 u2) = dy + L1.sum := hyo_in1 u2 hysc
    have hx1_u2 : oL x1 (y1 (emb1 u2)) = f2 := by rw [(hxo_out1 u2 hxnot).1, hx2]
    rcases glue_multiTree_at_y_track x1 y1 z1 (emb1 u2) hxyz1 htr1 hfx1 hfy1 hfz1 hy1_u2 hx1_u2 hst2 with
      ⟨x2, y2, z2, hfx2, hfy2, hfz2, hxyz2, htr2, hysc2, hydisj2, hyo_out2, hyo_in2, hxo_out2, hxo_in2, hxsc2, hzo2, hzsc2⟩
    let emb : Fin d → Fin (d + L1.sum + L2.sum) := fun w => finSumFinEquiv (Sum.inl (emb1 w))
    have hsc12 : y1.SameCycle (emb1 u1) (emb1 u2) := hysc1 u1 u2 hysc
    have hnot_x12 : ¬ x1.SameCycle (y1 (emb1 u2)) (y1 (emb1 u1)) := fun h => (hxo_out1 u2 hxnot).2 h.symm
    refine ⟨x2, y2, z2, emb, hxyz2, htr2, by simpa using hfx2, by simpa using hfy2, hfz2,
      fun a b hab => hysc2 _ _ (hysc1 a b hab),
      fun a b ha hab => hydisj2 _ _ (fun h => hydisj1 a u1 ha (fun h' => ha h'.symm) (hsc12.trans h).symm) (hydisj1 a b ha hab),
      fun w hw => by dsimp only [emb]; rw [hyo_out2 _ (fun h => hydisj1 w u1 hw (fun h' => hw h'.symm) (hsc12.trans h).symm), hyo_out1 w hw],
      fun w hw => hyo_in2 _ (hsc12.symm.trans (hysc1 u1 w hw)),
      fun w => by rw [hzo2, hzo1],
      fun a b => (hzsc2 _ _).trans (hzsc1 a b),
      fun w hw => ?_, fun w hw => ?_, fun a b hab => hxsc2 _ _ (hxsc1 a b hab), ?_⟩
    · have h1 := hxo_in1 w hw
      have hnot2 : ¬ x1.SameCycle (y1 (emb1 u2)) (y1 (emb1 w)) := fun h => hnot_x12 (h.trans h1.2.symm)
      exact ⟨by rw [(hxo_out2 _ hnot2).1, h1.1], hxsc2 _ _ h1.2⟩
    · have h2 := hxo_in2 _ (hxsc1 u2 w hw)
      exact ⟨by change oL x2 (y2 (finSumFinEquiv (Sum.inl (emb1 w)))) = f2 + L2.card; rw [h2.1]; simp, h2.2⟩
    · exact fun h => (hxo_out2 _ hnot_x12).2 h.symm

/-- Batch star-attachment on a tracked `2k`-cycle: attaches white `m`-stars (`r1 i` on `F1`, `r2 i` on `F2`)
    onto every black vertex `z_i` (`i : Fin k`), returning the updated map with ALL `k` white and black vertices tracked! -/

private lemma c2k_attach_m_stars_z {k D f1 f2 s m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {Y_deg Z_deg : Fin k → ℕ} {B_extra C_extra : Multiset ℕ}
    (x y z : Perm (Fin D)) (uE uO : Fin k → Fin D)
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    (hfx : fullCycleType x = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1)
    (hfy : fullCycleType y = Multiset.ofList (List.ofFn Y_deg) + B_extra)
    (hfz : fullCycleType z = Multiset.ofList (List.ofFn Z_deg) + C_extra)
    (hy : ∀ i : Fin k, oL y (uE i) = Y_deg i ∧
      oL y (uO ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩) = Y_deg i ∧
      y.SameCycle (uE i) (uO ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩))
    (hz : ∀ i : Fin k, oL z (uE i) = Z_deg i ∧ oL z (uO i) = Z_deg i ∧ z.SameCycle (uE i) (uO i))
    (hx : ∀ i : Fin k, oL x (y (uO i)) = f1 ∧ oL x (y (uE i)) = f2 ∧ ¬ x.SameCycle (y (uO i)) (y (uE i)))
    (hyd : ∀ i j : Fin k, i ≠ j → ¬ y.SameCycle (uE i) (uE j))
    (hzd : ∀ i j : Fin k, i ≠ j → ¬ z.SameCycle (uE i) (uE j))
    (hxsc : ∀ i j : Fin k, x.SameCycle (y (uO i)) (y (uO j)) ∧ x.SameCycle (y (uE i)) (y (uE j)))
    (r1 r2 : Fin k → ℕ) :
    let T1 := ∑ i : Fin k, r1 i
    let T2 := ∑ i : Fin k, r2 i
    let Z_new : Fin k → ℕ := fun i => Z_deg i + (r1 i + r2 i) * m
    ∃ (x' y' z' : Perm (Fin (D + (T1 + T2) * m))) (uE' uO' : Fin k → Fin (D + (T1 + T2) * m)),
      x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
      fullCycleType x' = (f1 + T1) ::ₘ (f2 + T2) ::ₘ Multiset.replicate (s + (T1 + T2) * (m - 1)) 1 ∧
      fullCycleType y' = Multiset.ofList (List.ofFn Y_deg) + B_extra + Multiset.replicate (T1 + T2) m ∧
      fullCycleType z' = Multiset.ofList (List.ofFn Z_new) + C_extra ∧
      (∀ i : Fin k, oL y' (uE' i) = Y_deg i ∧
        oL y' (uO' ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩) = Y_deg i ∧
        y'.SameCycle (uE' i) (uO' ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩)) ∧
      (∀ i : Fin k, oL z' (uE' i) = Z_new i ∧ oL z' (uO' i) = Z_new i ∧ z'.SameCycle (uE' i) (uO' i)) ∧
      (∀ i : Fin k, oL x' (y' (uO' i)) = f1 + T1 ∧ oL x' (y' (uE' i)) = f2 + T2 ∧
        ¬ x'.SameCycle (y' (uO' i)) (y' (uE' i))) ∧
      (∀ i j : Fin k, i ≠ j → ¬ y'.SameCycle (uE' i) (uE' j)) ∧
      (∀ i j : Fin k, i ≠ j → ¬ z'.SameCycle (uE' i) (uE' j)) ∧
      (∀ i j : Fin k, x'.SameCycle (y' (uO' i)) (y' (uO' j)) ∧ x'.SameCycle (y' (uE' i)) (y' (uE' j))) := by
  let S1 : ℕ → ℕ := fun n => ∑ i : Fin k, if i.val < n then r1 i else 0
  let S2 : ℕ → ℕ := fun n => ∑ i : Fin k, if i.val < n then r2 i else 0
  let zdeg : ℕ → Fin k → ℕ := fun n i => if i.val < n then Z_deg i + (r1 i + r2 i) * m else Z_deg i
  have hind : ∀ n (hn : n ≤ k),
      let Dn := D + (S1 n + S2 n) * m
      ∃ (x0 y0 z0 : Perm (Fin Dn)) (uE0 uO0 : Fin k → Fin Dn),
        x0 * y0 * z0 = 1 ∧ Transitive x0 y0 z0 ∧
        fullCycleType x0 = (f1 + S1 n) ::ₘ (f2 + S2 n) ::ₘ Multiset.replicate (s + (S1 n + S2 n) * (m - 1)) 1 ∧
        fullCycleType y0 = Multiset.ofList (List.ofFn Y_deg) + B_extra + Multiset.replicate (S1 n + S2 n) m ∧
        fullCycleType z0 = Multiset.ofList (List.ofFn (zdeg n)) + C_extra ∧
        (∀ i : Fin k, oL y0 (uE0 i) = Y_deg i ∧
          oL y0 (uO0 ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩) = Y_deg i ∧
          y0.SameCycle (uE0 i) (uO0 ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩)) ∧
        (∀ i : Fin k, oL z0 (uE0 i) = zdeg n i ∧ oL z0 (uO0 i) = zdeg n i ∧ z0.SameCycle (uE0 i) (uO0 i)) ∧
        (∀ i : Fin k, oL x0 (y0 (uO0 i)) = f1 + S1 n ∧ oL x0 (y0 (uE0 i)) = f2 + S2 n ∧
          ¬ x0.SameCycle (y0 (uO0 i)) (y0 (uE0 i))) ∧
        (∀ i j : Fin k, i ≠ j → ¬ y0.SameCycle (uE0 i) (uE0 j)) ∧
        (∀ i j : Fin k, i ≠ j → ¬ z0.SameCycle (uE0 i) (uE0 j)) ∧
        (∀ i j : Fin k, x0.SameCycle (y0 (uO0 i)) (y0 (uO0 j)) ∧ x0.SameCycle (y0 (uE0 i)) (y0 (uE0 j))) := by
    intro n; induction n with
    | zero =>
      intro _
      have hS10 : S1 0 = 0 := by simp [S1]
      have hS20 : S2 0 = 0 := by simp [S2]
      have hz0 : zdeg 0 = Z_deg := by funext i; simp [zdeg]
      have hD0 : D + (S1 0 + S2 0) * m = D := by simp [S1, S2]
      dsimp only; rw [hD0, hS10, hS20, hz0]; simp only [add_zero, zero_mul, Multiset.replicate_zero]
      exact ⟨x, y, z, uE, uO, hxyz, htr, hfx, hfy, hfz, hy, hz, hx, hyd, hzd, hxsc⟩
    | succ n ih =>
      intro hnk
      rcases ih (by omega) with ⟨x0, y0, z0, uE0, uO0, hxyz0, htr0, hfx0, hfy0, hfz0, hy0, hz0, hx0, hyd0, hzd0, hxsc0⟩
      let i0 : Fin k := ⟨n, hnk⟩
      have hS1s : S1 (n + 1) = S1 n + r1 i0 := by
        dsimp [S1]
        have h1 := (Finset.add_sum_erase (s := Finset.univ) (f := fun i : Fin k => if i.val < n + 1 then r1 i else 0) (Finset.mem_univ i0)).symm
        have h2 := (Finset.add_sum_erase (s := Finset.univ) (f := fun i : Fin k => if i.val < n then r1 i else 0) (Finset.mem_univ i0)).symm
        have h3 : ∑ a ∈ Finset.univ.erase i0, (if a.val < n + 1 then r1 a else 0) =
            ∑ a ∈ Finset.univ.erase i0, (if a.val < n then r1 a else 0) := by
          apply Finset.sum_congr rfl; intro a ha
          have hne : a.val ≠ n := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
          by_cases hlt : a.val < n
          · simp [hlt, Nat.lt_succ_of_lt hlt]
          · simp [hlt, show ¬ (a.val < n + 1) by omega]
        rw [h1, h2, h3]; simp [i0]; omega
      have hS2s : S2 (n + 1) = S2 n + r2 i0 := by
        dsimp [S2]
        have h1 := (Finset.add_sum_erase (s := Finset.univ) (f := fun i : Fin k => if i.val < n + 1 then r2 i else 0) (Finset.mem_univ i0)).symm
        have h2 := (Finset.add_sum_erase (s := Finset.univ) (f := fun i : Fin k => if i.val < n then r2 i else 0) (Finset.mem_univ i0)).symm
        have h3 : ∑ a ∈ Finset.univ.erase i0, (if a.val < n + 1 then r2 a else 0) =
            ∑ a ∈ Finset.univ.erase i0, (if a.val < n then r2 a else 0) := by
          apply Finset.sum_congr rfl; intro a ha
          have hne : a.val ≠ n := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
          by_cases hlt : a.val < n
          · simp [hlt, Nat.lt_succ_of_lt hlt]
          · simp [hlt, show ¬ (a.val < n + 1) by omega]
        rw [h1, h2, h3]; simp [i0]; omega
      have hz_erase : ∃ R : Multiset ℕ,
          Multiset.ofList (List.ofFn (zdeg n)) = Z_deg i0 ::ₘ R ∧
          Multiset.ofList (List.ofFn (zdeg (n + 1))) = (Z_deg i0 + (r1 i0 + r2 i0) * m) ::ₘ R := by
        have hcoe : ∀ h : Fin k → ℕ, Multiset.ofList (List.ofFn h) = (Finset.univ : Finset (Fin k)).val.map h := fun h => by
          rw [List.ofFn_eq_map]; rfl
        rw [hcoe, hcoe]
        have huniv : (Finset.univ : Finset (Fin k)).val = i0 ::ₘ (Finset.univ.erase i0).val :=
          (Multiset.cons_erase (Finset.mem_univ i0)).symm
        refine ⟨(Finset.univ.erase i0).val.map (zdeg n), ?_, ?_⟩
        · rw [huniv, Multiset.map_cons]; simp [zdeg, i0]
        · rw [huniv, Multiset.map_cons]; simp only [zdeg, i0, Nat.lt_succ_self, ↓reduceIte]; congr 1
          exact Multiset.map_congr rfl (fun a ha => by
            have hne : a.val ≠ n := fun h => (Finset.mem_erase.mp (show a ∈ Finset.univ.erase i0 from ha)).1 (Fin.ext h)
            by_cases hlt : a.val < n
            · simp [hlt, Nat.lt_succ_of_lt hlt]
            · simp [hlt, show ¬ (a.val < n + 1) by omega])
      rcases hz_erase with ⟨Rz, hRz0, hRz1⟩
      have hfz0' : fullCycleType z0 = Z_deg i0 ::ₘ (Rz + C_extra) := by rw [hfz0, hRz0, Multiset.cons_add]
      rcases attach_white_stars_at_z (L1 := Multiset.replicate (r1 i0) m) (L2 := Multiset.replicate (r2 i0) m)
        x0 y0 z0 (uO0 i0) (uE0 i0) hxyz0 htr0 hfx0 hfy0 hfz0'
        (by simpa [zdeg, i0] using (hz0 i0).2.1) (by simpa [zdeg, i0] using (hz0 i0).1) (hz0 i0).2.2.symm
        (hx0 i0).1 (hx0 i0).2.1 (hx0 i0).2.2
        (fun w hw => by rw [(Multiset.mem_replicate.mp hw).2]; omega)
        (fun w hw => by rw [(Multiset.mem_replicate.mp hw).2]; omega) with
        ⟨x1, y1, z1, emb, hxyz1, htr1, hfx1, hfy1, hfz1, hzsc1, hzdisj1, hzo_out1, hzo_in1, hyo1, hysc1, hx_in1, hx_in2, hxsc1, hnot_x1⟩
      have hD_eq : D + (S1 n + S2 n) * m + (Multiset.replicate (r1 i0) m).sum + (Multiset.replicate (r2 i0) m).sum =
          D + (S1 (n + 1) + S2 (n + 1)) * m := by
        simp only [Multiset.sum_replicate, smul_eq_mul, hS1s, hS2s]; ring
      have hcast : ∀ {D1 D2 : ℕ} (h : D1 = D2) (P : ℕ → Prop), P D1 → P D2 := fun h _ hp => h ▸ hp
      exact hcast hD_eq (fun Dn =>
        ∃ (x1 y1 z1 : Perm (Fin Dn)) (uE1 uO1 : Fin k → Fin Dn),
          x1 * y1 * z1 = 1 ∧ Transitive x1 y1 z1 ∧
          fullCycleType x1 = (f1 + S1 (n + 1)) ::ₘ (f2 + S2 (n + 1)) ::ₘ Multiset.replicate (s + (S1 (n + 1) + S2 (n + 1)) * (m - 1)) 1 ∧
          fullCycleType y1 = Multiset.ofList (List.ofFn Y_deg) + B_extra + Multiset.replicate (S1 (n + 1) + S2 (n + 1)) m ∧
          fullCycleType z1 = Multiset.ofList (List.ofFn (zdeg (n + 1))) + C_extra ∧
          (∀ i : Fin k, oL y1 (uE1 i) = Y_deg i ∧
            oL y1 (uO1 ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩) = Y_deg i ∧
            y1.SameCycle (uE1 i) (uO1 ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩)) ∧
          (∀ i : Fin k, oL z1 (uE1 i) = zdeg (n + 1) i ∧ oL z1 (uO1 i) = zdeg (n + 1) i ∧ z1.SameCycle (uE1 i) (uO1 i)) ∧
          (∀ i : Fin k, oL x1 (y1 (uO1 i)) = f1 + S1 (n + 1) ∧ oL x1 (y1 (uE1 i)) = f2 + S2 (n + 1) ∧
            ¬ x1.SameCycle (y1 (uO1 i)) (y1 (uE1 i))) ∧
          (∀ i j : Fin k, i ≠ j → ¬ y1.SameCycle (uE1 i) (uE1 j)) ∧
          (∀ i j : Fin k, i ≠ j → ¬ z1.SameCycle (uE1 i) (uE1 j)) ∧
          (∀ i j : Fin k, x1.SameCycle (y1 (uO1 i)) (y1 (uO1 j)) ∧ x1.SameCycle (y1 (uE1 i)) (y1 (uE1 j)))) (by
        refine ⟨x1, y1, z1, fun i => emb (uE0 i), fun i => emb (uO0 i), hxyz1, htr1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hfx1]; simp only [Multiset.card_replicate, Multiset.sum_replicate, smul_eq_mul, hS1s, hS2s, Nat.add_assoc]
          have h1 : r1 i0 * m - r1 i0 = r1 i0 * (m - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
          have h2 : r2 i0 * m - r2 i0 = r2 i0 * (m - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
          rw [show s + ((S1 n + S2 n) * (m - 1) + (r1 i0 * m - r1 i0 + (r2 i0 * m - r2 i0))) =
              s + (S1 n + (r1 i0 + (S2 n + r2 i0))) * (m - 1) by rw [h1, h2]; ring]
        · rw [hfy1, add_assoc, add_assoc, ← Multiset.replicate_add, ← Multiset.replicate_add, hS1s, hS2s]
          congr 2; omega
        · rw [hfz1, hRz1, Multiset.cons_add]; simp only [Multiset.sum_replicate, smul_eq_mul]; congr 1; ring
        · intro i; exact ⟨by rw [hyo1, (hy0 i).1], by rw [hyo1, (hy0 i).2.1], (hysc1 _ _).mpr (hy0 i).2.2⟩
        · intro i
          have hsc : z1.SameCycle (emb (uE0 i)) (emb (uO0 i)) := hzsc1 _ _ (hz0 i).2.2
          have hoE : oL z1 (emb (uE0 i)) = zdeg (n + 1) i := by
            by_cases hi : i = i0
            · subst hi; rw [hzo_in1 _ (hz0 i0).2.2.symm]; simp only [Multiset.sum_replicate, smul_eq_mul, zdeg, i0, Nat.lt_succ_self, ↓reduceIte]; ring
            · have hnot0 : ¬ z0.SameCycle (uO0 i0) (uE0 i) := fun h => hzd0 i0 i (Ne.symm hi) ((hz0 i0).2.2.trans h)
              rw [hzo_out1 _ hnot0, (hz0 i).1]
              have hne : i.val ≠ n := fun h => hi (Fin.ext h)
              by_cases hlt : i.val < n
              · simp [zdeg, hlt, Nat.lt_succ_of_lt hlt]
              · simp [zdeg, hlt, show ¬ (i.val < n + 1) by omega]
          exact ⟨hoE, by rw [← oL_of_sameCycle hsc, hoE], hsc⟩
        · intro i
          have h1 := hx_in1 (uO0 i) (hxsc0 i0 i).1
          have h2 := hx_in2 (uE0 i) (hxsc0 i0 i).2
          have hnot_i : ¬ x1.SameCycle (y1 (emb (uO0 i))) (y1 (emb (uE0 i))) := fun h =>
            hnot_x1 (h1.2.trans (h.trans h2.2.symm))
          exact ⟨by simpa [hS1s, Nat.add_assoc] using h1.1, by simpa [hS2s, Nat.add_assoc] using h2.1, hnot_i⟩
        · intro i j hij; exact mt (hysc1 _ _).mp (hyd0 i j hij)
        · intro i j hij
          by_cases hi : i = i0
          · subst hi
            have hnot_j : ¬ z0.SameCycle (uO0 i0) (uE0 j) := fun h => hzd0 i0 j hij ((hz0 i0).2.2.trans h)
            exact fun h => hzdisj1 (uE0 j) (uE0 i0) hnot_j (fun h' => hzd0 i0 j hij h'.symm) h.symm
          · have hnot_i : ¬ z0.SameCycle (uO0 i0) (uE0 i) := fun h => hzd0 i0 i (Ne.symm hi) ((hz0 i0).2.2.trans h)
            exact hzdisj1 (uE0 i) (uE0 j) hnot_i (hzd0 i j hij)
        · intro i j; exact ⟨hxsc1 _ _ (hxsc0 i j).1, hxsc1 _ _ (hxsc0 i j).2⟩)
  have hS1k : S1 k = ∑ i : Fin k, r1 i := Finset.sum_congr rfl (fun i _ => by simp [i.isLt])
  have hS2k : S2 k = ∑ i : Fin k, r2 i := Finset.sum_congr rfl (fun i _ => by simp [i.isLt])
  have hzk : zdeg k = fun i => Z_deg i + (r1 i + r2 i) * m := by funext i; simp [zdeg, i.isLt]
  have hzk' : ∀ i : Fin k, zdeg k i = Z_deg i + (r1 i + r2 i) * m := fun i => by simp [zdeg, i.isLt]
  have hDk : D + (S1 k + S2 k) * m = D + ((∑ i : Fin k, r1 i) + (∑ i : Fin k, r2 i)) * m := by rw [hS1k, hS2k]
  have hcastD : ∀ {D1 D2 : ℕ} (h : D1 = D2) (P : ℕ → Prop), P D1 → P D2 := fun h _ hp => h ▸ hp
  exact hcastD hDk (fun Dn =>
    ∃ (x' y' z' : Perm (Fin Dn)) (uE' uO' : Fin k → Fin Dn),
      x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
      fullCycleType x' = (f1 + ∑ i : Fin k, r1 i) ::ₘ (f2 + ∑ i : Fin k, r2 i) ::ₘ
        Multiset.replicate (s + ((∑ i : Fin k, r1 i) + (∑ i : Fin k, r2 i)) * (m - 1)) 1 ∧
      fullCycleType y' = Multiset.ofList (List.ofFn Y_deg) + B_extra +
        Multiset.replicate ((∑ i : Fin k, r1 i) + (∑ i : Fin k, r2 i)) m ∧
      fullCycleType z' = Multiset.ofList (List.ofFn fun i : Fin k => Z_deg i + (r1 i + r2 i) * m) + C_extra ∧
      (∀ i : Fin k, oL y' (uE' i) = Y_deg i ∧
        oL y' (uO' ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩) = Y_deg i ∧
        y'.SameCycle (uE' i) (uO' ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩)) ∧
      (∀ i : Fin k, oL z' (uE' i) = Z_deg i + (r1 i + r2 i) * m ∧
        oL z' (uO' i) = Z_deg i + (r1 i + r2 i) * m ∧ z'.SameCycle (uE' i) (uO' i)) ∧
      (∀ i : Fin k, oL x' (y' (uO' i)) = f1 + ∑ i : Fin k, r1 i ∧
        oL x' (y' (uE' i)) = f2 + ∑ i : Fin k, r2 i ∧ ¬ x'.SameCycle (y' (uO' i)) (y' (uE' i))) ∧
      (∀ i j : Fin k, i ≠ j → ¬ y'.SameCycle (uE' i) (uE' j)) ∧
      (∀ i j : Fin k, i ≠ j → ¬ z'.SameCycle (uE' i) (uE' j)) ∧
      (∀ i j : Fin k, x'.SameCycle (y' (uO' i)) (y' (uO' j)) ∧ x'.SameCycle (y' (uE' i)) (y' (uE' j)))) (by
    rcases hind k le_rfl with ⟨x0, y0, z0, uE0, uO0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    exact ⟨x0, y0, z0, uE0, uO0, h1, h2, h3.trans (by rw [hS1k, hS2k]), h4.trans (by rw [hS1k, hS2k]),
      h5.trans (by rw [hzk]), h6, fun i => by simpa only [hzk' i] using h7 i,
      fun i => ⟨(h8 i).1.trans (by rw [hS1k]), (h8 i).2.1.trans (by rw [hS2k]), (h8 i).2.2⟩, h9, h10, h11⟩)

/-- Symmetric `y`-side batch star-attachment on a tracked `2k`-cycle: attaches black `m`-stars (`r1 i` on `F1`,
    `r2 i` on `F2`) onto every white vertex `y_i` (`i : Fin k`)! -/

private lemma c2k_attach_m_stars_y {k D f1 f2 s m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {Y_deg Z_deg : Fin k → ℕ} {B_extra C_extra : Multiset ℕ}
    (x y z : Perm (Fin D)) (uE uO : Fin k → Fin D)
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    (hfx : fullCycleType x = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1)
    (hfy : fullCycleType y = Multiset.ofList (List.ofFn Y_deg) + B_extra)
    (hfz : fullCycleType z = Multiset.ofList (List.ofFn Z_deg) + C_extra)
    (hy : ∀ i : Fin k, oL y (uE i) = Y_deg i ∧
      oL y (uO ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩) = Y_deg i ∧
      y.SameCycle (uE i) (uO ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩))
    (hz : ∀ i : Fin k, oL z (uE i) = Z_deg i ∧ oL z (uO i) = Z_deg i ∧ z.SameCycle (uE i) (uO i))
    (hx : ∀ i : Fin k, oL x (y (uO i)) = f1 ∧ oL x (y (uE i)) = f2 ∧ ¬ x.SameCycle (y (uO i)) (y (uE i)))
    (hyd : ∀ i j : Fin k, i ≠ j → ¬ y.SameCycle (uE i) (uE j))
    (hzd : ∀ i j : Fin k, i ≠ j → ¬ z.SameCycle (uE i) (uE j))
    (hxsc : ∀ i j : Fin k, x.SameCycle (y (uO i)) (y (uO j)) ∧ x.SameCycle (y (uE i)) (y (uE j)))
    (r1 r2 : Fin k → ℕ) :
    let T1 := ∑ i : Fin k, r1 i
    let T2 := ∑ i : Fin k, r2 i
    let Y_new : Fin k → ℕ := fun i => Y_deg i + (r1 i + r2 i) * m
    ∃ (x' y' z' : Perm (Fin (D + (T1 + T2) * m))) (uE' uO' : Fin k → Fin (D + (T1 + T2) * m)),
      x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
      fullCycleType x' = (f1 + T1) ::ₘ (f2 + T2) ::ₘ Multiset.replicate (s + (T1 + T2) * (m - 1)) 1 ∧
      fullCycleType y' = Multiset.ofList (List.ofFn Y_new) + B_extra ∧
      fullCycleType z' = Multiset.ofList (List.ofFn Z_deg) + C_extra + Multiset.replicate (T1 + T2) m ∧
      (∀ i : Fin k, oL y' (uE' i) = Y_new i ∧
        oL y' (uO' ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩) = Y_new i ∧
        y'.SameCycle (uE' i) (uO' ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩)) ∧
      (∀ i : Fin k, oL z' (uE' i) = Z_deg i ∧ oL z' (uO' i) = Z_deg i ∧ z'.SameCycle (uE' i) (uO' i)) ∧
      (∀ i : Fin k, oL x' (y' (uO' i)) = f1 + T1 ∧ oL x' (y' (uE' i)) = f2 + T2 ∧
        ¬ x'.SameCycle (y' (uO' i)) (y' (uE' i))) ∧
      (∀ i j : Fin k, i ≠ j → ¬ y'.SameCycle (uE' i) (uE' j)) ∧
      (∀ i j : Fin k, i ≠ j → ¬ z'.SameCycle (uE' i) (uE' j)) ∧
      (∀ i j : Fin k, x'.SameCycle (y' (uO' i)) (y' (uO' j)) ∧ x'.SameCycle (y' (uE' i)) (y' (uE' j))) := by
  let S1 : ℕ → ℕ := fun n => ∑ i : Fin k, if i.val < n then r1 i else 0
  let S2 : ℕ → ℕ := fun n => ∑ i : Fin k, if i.val < n then r2 i else 0
  let ydeg : ℕ → Fin k → ℕ := fun n i => if i.val < n then Y_deg i + (r1 i + r2 i) * m else Y_deg i
  let predK : Fin k → Fin k := fun i => ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
  have hind : ∀ n (hn : n ≤ k),
      let Dn := D + (S1 n + S2 n) * m
      ∃ (x0 y0 z0 : Perm (Fin Dn)) (uE0 uO0 : Fin k → Fin Dn),
        x0 * y0 * z0 = 1 ∧ Transitive x0 y0 z0 ∧
        fullCycleType x0 = (f1 + S1 n) ::ₘ (f2 + S2 n) ::ₘ Multiset.replicate (s + (S1 n + S2 n) * (m - 1)) 1 ∧
        fullCycleType y0 = Multiset.ofList (List.ofFn (ydeg n)) + B_extra ∧
        fullCycleType z0 = Multiset.ofList (List.ofFn Z_deg) + C_extra + Multiset.replicate (S1 n + S2 n) m ∧
        (∀ i : Fin k, oL y0 (uE0 i) = ydeg n i ∧ oL y0 (uO0 (predK i)) = ydeg n i ∧ y0.SameCycle (uE0 i) (uO0 (predK i))) ∧
        (∀ i : Fin k, oL z0 (uE0 i) = Z_deg i ∧ oL z0 (uO0 i) = Z_deg i ∧ z0.SameCycle (uE0 i) (uO0 i)) ∧
        (∀ i : Fin k, oL x0 (y0 (uO0 i)) = f1 + S1 n ∧ oL x0 (y0 (uE0 i)) = f2 + S2 n ∧
          ¬ x0.SameCycle (y0 (uO0 i)) (y0 (uE0 i))) ∧
        (∀ i j : Fin k, i ≠ j → ¬ y0.SameCycle (uE0 i) (uE0 j)) ∧
        (∀ i j : Fin k, i ≠ j → ¬ z0.SameCycle (uE0 i) (uE0 j)) ∧
        (∀ i j : Fin k, x0.SameCycle (y0 (uO0 i)) (y0 (uO0 j)) ∧ x0.SameCycle (y0 (uE0 i)) (y0 (uE0 j))) := by
    intro n; induction n with
    | zero =>
      intro _
      have hS10 : S1 0 = 0 := by simp [S1]
      have hS20 : S2 0 = 0 := by simp [S2]
      have hy0 : ydeg 0 = Y_deg := by funext i; simp [ydeg]
      have hD0 : D + (S1 0 + S2 0) * m = D := by simp [S1, S2]
      dsimp only; rw [hD0, hS10, hS20, hy0]; simp only [add_zero, zero_mul, Multiset.replicate_zero]
      exact ⟨x, y, z, uE, uO, hxyz, htr, hfx, hfy, hfz, hy, hz, hx, hyd, hzd, hxsc⟩
    | succ n ih =>
      intro hnk
      rcases ih (by omega) with ⟨x0, y0, z0, uE0, uO0, hxyz0, htr0, hfx0, hfy0, hfz0, hy0, hz0, hx0, hyd0, hzd0, hxsc0⟩
      let i0 : Fin k := ⟨n, hnk⟩
      have hS1s : S1 (n + 1) = S1 n + r1 i0 := by
        dsimp [S1]
        have h1 := (Finset.add_sum_erase (s := Finset.univ) (f := fun i : Fin k => if i.val < n + 1 then r1 i else 0) (Finset.mem_univ i0)).symm
        have h2 := (Finset.add_sum_erase (s := Finset.univ) (f := fun i : Fin k => if i.val < n then r1 i else 0) (Finset.mem_univ i0)).symm
        have h3 : ∑ a ∈ Finset.univ.erase i0, (if a.val < n + 1 then r1 a else 0) =
            ∑ a ∈ Finset.univ.erase i0, (if a.val < n then r1 a else 0) := by
          apply Finset.sum_congr rfl; intro a ha
          have hne : a.val ≠ n := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
          by_cases hlt : a.val < n
          · simp [hlt, Nat.lt_succ_of_lt hlt]
          · simp [hlt, show ¬ (a.val < n + 1) by omega]
        rw [h1, h2, h3]; simp [i0]; omega
      have hS2s : S2 (n + 1) = S2 n + r2 i0 := by
        dsimp [S2]
        have h1 := (Finset.add_sum_erase (s := Finset.univ) (f := fun i : Fin k => if i.val < n + 1 then r2 i else 0) (Finset.mem_univ i0)).symm
        have h2 := (Finset.add_sum_erase (s := Finset.univ) (f := fun i : Fin k => if i.val < n then r2 i else 0) (Finset.mem_univ i0)).symm
        have h3 : ∑ a ∈ Finset.univ.erase i0, (if a.val < n + 1 then r2 a else 0) =
            ∑ a ∈ Finset.univ.erase i0, (if a.val < n then r2 a else 0) := by
          apply Finset.sum_congr rfl; intro a ha
          have hne : a.val ≠ n := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
          by_cases hlt : a.val < n
          · simp [hlt, Nat.lt_succ_of_lt hlt]
          · simp [hlt, show ¬ (a.val < n + 1) by omega]
        rw [h1, h2, h3]; simp [i0]; omega
      have hy_erase : ∃ R : Multiset ℕ,
          Multiset.ofList (List.ofFn (ydeg n)) = Y_deg i0 ::ₘ R ∧
          Multiset.ofList (List.ofFn (ydeg (n + 1))) = (Y_deg i0 + (r1 i0 + r2 i0) * m) ::ₘ R := by
        have hcoe : ∀ h : Fin k → ℕ, Multiset.ofList (List.ofFn h) = (Finset.univ : Finset (Fin k)).val.map h := fun h => by
          rw [List.ofFn_eq_map]; rfl
        rw [hcoe, hcoe]
        have huniv : (Finset.univ : Finset (Fin k)).val = i0 ::ₘ (Finset.univ.erase i0).val :=
          (Multiset.cons_erase (Finset.mem_univ i0)).symm
        refine ⟨(Finset.univ.erase i0).val.map (ydeg n), ?_, ?_⟩
        · rw [huniv, Multiset.map_cons]; simp [ydeg, i0]
        · rw [huniv, Multiset.map_cons]; simp only [ydeg, i0, Nat.lt_succ_self, ↓reduceIte]; congr 1
          exact Multiset.map_congr rfl (fun a ha => by
            have hne : a.val ≠ n := fun h => (Finset.mem_erase.mp (show a ∈ Finset.univ.erase i0 from ha)).1 (Fin.ext h)
            by_cases hlt : a.val < n
            · simp [hlt, Nat.lt_succ_of_lt hlt]
            · simp [hlt, show ¬ (a.val < n + 1) by omega])
      rcases hy_erase with ⟨Ry, hRy0, hRy1⟩
      have hfy0' : fullCycleType y0 = Y_deg i0 ::ₘ (Ry + B_extra) := by rw [hfy0, hRy0, Multiset.cons_add]
      have hx_not0 : ¬ x0.SameCycle (y0 (uO0 (predK i0))) (y0 (uE0 i0)) := fun h =>
        (hx0 i0).2.2 ((hxsc0 i0 (predK i0)).1.trans h)
      rcases attach_black_stars_at_y (L1 := Multiset.replicate (r1 i0) m) (L2 := Multiset.replicate (r2 i0) m)
        x0 y0 z0 (uO0 (predK i0)) (uE0 i0) hxyz0 htr0 hfx0 hfy0' hfz0
        (by simpa [ydeg, i0] using (hy0 i0).2.1) (by simpa [ydeg, i0] using (hy0 i0).1) (hy0 i0).2.2.symm
        (hx0 (predK i0)).1 (hx0 i0).2.1 hx_not0
        (fun w hw => by rw [(Multiset.mem_replicate.mp hw).2]; omega)
        (fun w hw => by rw [(Multiset.mem_replicate.mp hw).2]; omega) with
        ⟨x1, y1, z1, emb, hxyz1, htr1, hfx1, hfy1, hfz1, hysc1, hydisj1, hyo_out1, hyo_in1, hzo1, hzsc1, hx_in1, hx_in2, hxsc1, hnot_x1⟩
      have hD_eq : D + (S1 n + S2 n) * m + (Multiset.replicate (r1 i0) m).sum + (Multiset.replicate (r2 i0) m).sum =
          D + (S1 (n + 1) + S2 (n + 1)) * m := by
        simp only [Multiset.sum_replicate, smul_eq_mul, hS1s, hS2s]; ring
      have hcast : ∀ {D1 D2 : ℕ} (h : D1 = D2) (P : ℕ → Prop), P D1 → P D2 := fun h _ hp => h ▸ hp
      exact hcast hD_eq (fun Dn =>
        ∃ (x1 y1 z1 : Perm (Fin Dn)) (uE1 uO1 : Fin k → Fin Dn),
          x1 * y1 * z1 = 1 ∧ Transitive x1 y1 z1 ∧
          fullCycleType x1 = (f1 + S1 (n + 1)) ::ₘ (f2 + S2 (n + 1)) ::ₘ Multiset.replicate (s + (S1 (n + 1) + S2 (n + 1)) * (m - 1)) 1 ∧
          fullCycleType y1 = Multiset.ofList (List.ofFn (ydeg (n + 1))) + B_extra ∧
          fullCycleType z1 = Multiset.ofList (List.ofFn Z_deg) + C_extra + Multiset.replicate (S1 (n + 1) + S2 (n + 1)) m ∧
          (∀ i : Fin k, oL y1 (uE1 i) = ydeg (n + 1) i ∧ oL y1 (uO1 (predK i)) = ydeg (n + 1) i ∧ y1.SameCycle (uE1 i) (uO1 (predK i))) ∧
          (∀ i : Fin k, oL z1 (uE1 i) = Z_deg i ∧ oL z1 (uO1 i) = Z_deg i ∧ z1.SameCycle (uE1 i) (uO1 i)) ∧
          (∀ i : Fin k, oL x1 (y1 (uO1 i)) = f1 + S1 (n + 1) ∧ oL x1 (y1 (uE1 i)) = f2 + S2 (n + 1) ∧
            ¬ x1.SameCycle (y1 (uO1 i)) (y1 (uE1 i))) ∧
          (∀ i j : Fin k, i ≠ j → ¬ y1.SameCycle (uE1 i) (uE1 j)) ∧
          (∀ i j : Fin k, i ≠ j → ¬ z1.SameCycle (uE1 i) (uE1 j)) ∧
          (∀ i j : Fin k, x1.SameCycle (y1 (uO1 i)) (y1 (uO1 j)) ∧ x1.SameCycle (y1 (uE1 i)) (y1 (uE1 j)))) (by
        refine ⟨x1, y1, z1, fun i => emb (uE0 i), fun i => emb (uO0 i), hxyz1, htr1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hfx1]; simp only [Multiset.card_replicate, Multiset.sum_replicate, smul_eq_mul, hS1s, hS2s, Nat.add_assoc]
          have h1 : r1 i0 * m - r1 i0 = r1 i0 * (m - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
          have h2 : r2 i0 * m - r2 i0 = r2 i0 * (m - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
          rw [show s + ((S1 n + S2 n) * (m - 1) + (r1 i0 * m - r1 i0 + (r2 i0 * m - r2 i0))) =
              s + (S1 n + (r1 i0 + (S2 n + r2 i0))) * (m - 1) by rw [h1, h2]; ring]
        · rw [hfy1, hRy1, Multiset.cons_add]; simp only [Multiset.sum_replicate, smul_eq_mul]; congr 1; ring
        · rw [hfz1, add_assoc, add_assoc, ← Multiset.replicate_add, ← Multiset.replicate_add, hS1s, hS2s]
          congr 2; omega
        · intro i
          have hsc : y1.SameCycle (emb (uE0 i)) (emb (uO0 (predK i))) := hysc1 _ _ (hy0 i).2.2
          have hoE : oL y1 (emb (uE0 i)) = ydeg (n + 1) i := by
            by_cases hi : i = i0
            · subst hi; rw [hyo_in1 _ (hy0 i0).2.2.symm]; simp only [Multiset.sum_replicate, smul_eq_mul, ydeg, i0, Nat.lt_succ_self, ↓reduceIte]; ring
            · have hnot0 : ¬ y0.SameCycle (uO0 (predK i0)) (uE0 i) := fun h => hyd0 i0 i (Ne.symm hi) ((hy0 i0).2.2.trans h)
              rw [hyo_out1 _ hnot0, (hy0 i).1]
              have hne : i.val ≠ n := fun h => hi (Fin.ext h)
              by_cases hlt : i.val < n
              · simp [ydeg, hlt, Nat.lt_succ_of_lt hlt]
              · simp [ydeg, hlt, show ¬ (i.val < n + 1) by omega]
          exact ⟨hoE, by rw [← oL_of_sameCycle hsc, hoE], hsc⟩
        · intro i; exact ⟨by rw [hzo1, (hz0 i).1], by rw [hzo1, (hz0 i).2.1], (hzsc1 _ _).mpr (hz0 i).2.2⟩
        · intro i
          have h1 := hx_in1 (uO0 i) (hxsc0 (predK i0) i).1
          have h2 := hx_in2 (uE0 i) (hxsc0 i0 i).2
          have hnot_i : ¬ x1.SameCycle (y1 (emb (uO0 i))) (y1 (emb (uE0 i))) := fun h =>
            hnot_x1 (h1.2.trans (h.trans h2.2.symm))
          exact ⟨by simpa [hS1s, Nat.add_assoc] using h1.1, by simpa [hS2s, Nat.add_assoc] using h2.1, hnot_i⟩
        · intro i j hij
          by_cases hi : i = i0
          · subst hi
            have hnot_j : ¬ y0.SameCycle (uO0 (predK i0)) (uE0 j) := fun h => hyd0 i0 j hij ((hy0 i0).2.2.trans h)
            exact fun h => hydisj1 (uE0 j) (uE0 i0) hnot_j (fun h' => hyd0 i0 j hij h'.symm) h.symm
          · have hnot_i : ¬ y0.SameCycle (uO0 (predK i0)) (uE0 i) := fun h => hyd0 i0 i (Ne.symm hi) ((hy0 i0).2.2.trans h)
            exact hydisj1 (uE0 i) (uE0 j) hnot_i (hyd0 i j hij)
        · intro i j hij; exact mt (hzsc1 _ _).mp (hzd0 i j hij)
        · intro i j; exact ⟨hxsc1 _ _ (hxsc0 i j).1, hxsc1 _ _ (hxsc0 i j).2⟩)
  have hS1k : S1 k = ∑ i : Fin k, r1 i := Finset.sum_congr rfl (fun i _ => by simp [i.isLt])
  have hS2k : S2 k = ∑ i : Fin k, r2 i := Finset.sum_congr rfl (fun i _ => by simp [i.isLt])
  have hyk : ydeg k = fun i => Y_deg i + (r1 i + r2 i) * m := by funext i; simp [ydeg, i.isLt]
  have hyk' : ∀ i : Fin k, ydeg k i = Y_deg i + (r1 i + r2 i) * m := fun i => by simp [ydeg, i.isLt]
  have hDk : D + (S1 k + S2 k) * m = D + ((∑ i : Fin k, r1 i) + (∑ i : Fin k, r2 i)) * m := by rw [hS1k, hS2k]
  have hcastD : ∀ {D1 D2 : ℕ} (h : D1 = D2) (P : ℕ → Prop), P D1 → P D2 := fun h _ hp => h ▸ hp
  exact hcastD hDk (fun Dn =>
    ∃ (x' y' z' : Perm (Fin Dn)) (uE' uO' : Fin k → Fin Dn),
      x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
      fullCycleType x' = (f1 + ∑ i : Fin k, r1 i) ::ₘ (f2 + ∑ i : Fin k, r2 i) ::ₘ
        Multiset.replicate (s + ((∑ i : Fin k, r1 i) + (∑ i : Fin k, r2 i)) * (m - 1)) 1 ∧
      fullCycleType y' = Multiset.ofList (List.ofFn fun i : Fin k => Y_deg i + (r1 i + r2 i) * m) + B_extra ∧
      fullCycleType z' = Multiset.ofList (List.ofFn Z_deg) + C_extra +
        Multiset.replicate ((∑ i : Fin k, r1 i) + (∑ i : Fin k, r2 i)) m ∧
      (∀ i : Fin k, oL y' (uE' i) = Y_deg i + (r1 i + r2 i) * m ∧
        oL y' (uO' ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩) = Y_deg i + (r1 i + r2 i) * m ∧
        y'.SameCycle (uE' i) (uO' ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩)) ∧
      (∀ i : Fin k, oL z' (uE' i) = Z_deg i ∧ oL z' (uO' i) = Z_deg i ∧ z'.SameCycle (uE' i) (uO' i)) ∧
      (∀ i : Fin k, oL x' (y' (uO' i)) = f1 + ∑ i : Fin k, r1 i ∧
        oL x' (y' (uE' i)) = f2 + ∑ i : Fin k, r2 i ∧ ¬ x'.SameCycle (y' (uO' i)) (y' (uE' i))) ∧
      (∀ i j : Fin k, i ≠ j → ¬ y'.SameCycle (uE' i) (uE' j)) ∧
      (∀ i j : Fin k, i ≠ j → ¬ z'.SameCycle (uE' i) (uE' j)) ∧
      (∀ i j : Fin k, x'.SameCycle (y' (uO' i)) (y' (uO' j)) ∧ x'.SameCycle (y' (uE' i)) (y' (uE' j)))) (by
    rcases hind k le_rfl with ⟨x0, y0, z0, uE0, uO0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    exact ⟨x0, y0, z0, uE0, uO0, h1, h2, h3.trans (by rw [hS1k, hS2k]), h4.trans (by rw [hyk]),
      h5.trans (by rw [hS1k, hS2k]), fun i => by simpa only [hyk' i] using h6 i, h7,
      fun i => ⟨(h8 i).1.trans (by rw [hS1k]), (h8 i).2.1.trans (by rw [hS2k]), (h8 i).2.2⟩, h9, h10, h11⟩)

private def HasEdgeAt (d : ℕ) (a b c : Multiset ℕ) (w v : ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (u : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
    oL y u = w ∧ oL z u = v

/-- Leaf-free / arbitrary-parity `C_{2k}` equal-list base + `m`-stars attached to white vertices
    (`y`), adding `m^{T1+T2}` to `z` while preserving the full `uE, uO` invariant. -/

private lemma c2k_leaf_free_stars_y (L : List ℕ) (hk : 2 ≤ L.length) (hL : ∀ x ∈ L, 2 ≤ x)
    {m : ℕ} (hm : 2 ≤ m) (r1 r2 : Fin L.length → ℕ) :
    let k := L.length
    let T1 := ∑ i : Fin k, r1 i
    let T2 := ∑ i : Fin k, r2 i
    let Z_deg : Fin k → ℕ := fun i => L[i.val]
    let Y_new : Fin k → ℕ := fun i => L[i.val] + (r1 i + r2 i) * m
    ∃ (x y z : Perm (Fin (L.sum + (T1 + T2) * m)))
      (uE uO : Fin k → Fin (L.sum + (T1 + T2) * m)),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = (k + T1) ::ₘ (k + T2) ::ₘ
        Multiset.replicate (L.sum - 2 * k + (T1 + T2) * (m - 1)) 1 ∧
      fullCycleType y = Multiset.ofList (List.ofFn Y_new) ∧
      fullCycleType z = (L : Multiset ℕ) + Multiset.replicate (T1 + T2) m ∧
      (∀ i : Fin k, oL y (uE i) = Y_new i ∧
        oL y (uO ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩) = Y_new i ∧
        y.SameCycle (uE i) (uO ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩)) ∧
      (∀ i : Fin k, oL z (uE i) = Z_deg i ∧ oL z (uO i) = Z_deg i ∧ z.SameCycle (uE i) (uO i)) ∧
      (∀ i : Fin k, oL x (y (uO i)) = k + T1 ∧ oL x (y (uE i)) = k + T2 ∧
        ¬ x.SameCycle (y (uO i)) (y (uE i))) ∧
      (∀ i j : Fin k, i ≠ j → ¬ y.SameCycle (uE i) (uE j)) ∧
      (∀ i j : Fin k, i ≠ j → ¬ z.SameCycle (uE i) (uE j)) ∧
      (∀ i j : Fin k, x.SameCycle (y (uO i)) (y (uO j)) ∧ x.SameCycle (y (uE i)) (y (uE j))) := by
  intro k T1 T2 Z_deg Y_new
  rcases c2k_of_eq_list L hk hL with
    ⟨x0, y0, z0, uE0, uO0, hxyz0, htr0, hfx0, hfy0, hfz0, hy0, hz0, hx0, hyd0, hzd0, hxsc0⟩
  have hofFn : List.ofFn Z_deg = L := List.ofFn_getElem
  have hfy0' : fullCycleType y0 = Multiset.ofList (List.ofFn Z_deg) + 0 := by
    rw [hfy0, hofFn, add_zero]
  have hfz0' : fullCycleType z0 = Multiset.ofList (List.ofFn Z_deg) + 0 := by
    rw [hfz0, hofFn, add_zero]
  rcases c2k_attach_m_stars_y hk (by omega : 1 ≤ m) x0 y0 z0 uE0 uO0 hxyz0 htr0 hfx0
    hfy0' hfz0' hy0 hz0 hx0 hyd0 hzd0 hxsc0 r1 r2 with
    ⟨x, y, z, uE, uO, hxyz, htr, hfx, hfy, hfz, hy, hz, hx, hyd, hzd, hxsc⟩
  rw [add_zero] at hfy
  rw [hofFn, add_zero] at hfz
  exact ⟨x, y, z, uE, uO, hxyz, htr, hfx, hfy, hfz, hy, hz, hx, hyd, hzd, hxsc⟩

/-- Two-sided leaf-free / arbitrary-parity `C_{2k}` star-packing from an arbitrary
    non-equal `(Y, Z)` prefix-feasible cycle (`cycle_2k_of_prefix`), attaching `mb`-stars to `z`
    and `mc`-stars to `y` and returning `HasEdgeAt` at vertex `i₀`. -/

private lemma c2k_leaf_free_prefix_both_stars (Y Z : List ℕ) (hk : 2 ≤ Y.length)
    (hlen : Z.length = Y.length) (hY2 : ∀ x ∈ Y, 2 ≤ x) (hZ2 : ∀ y ∈ Z, 2 ≤ y)
    (hsum : Y.sum = Z.sum) (r0 : ℤ) (hr0 : 0 ≤ r0)
    (hpref : ∀ i : Fin Y.length,
      let Qprev : ℤ := ∑ j : Fin Y.length, if j.val < i.val then (Z[j.val]'(by omega) : ℤ) - (Y[j.val] : ℤ) else 0
      let Qcur : ℤ := Qprev + ((Z[i.val]'(by omega) : ℤ) - (Y[i.val] : ℤ))
      0 ≤ r0 + Qcur ∧ r0 + Qprev ≤ (Y[i.val] : ℤ) - 2)
    {mb mc : ℕ} (hmb : 2 ≤ mb) (hmc : 2 ≤ mc)
    (rz1 rz2 ry1 ry2 : Fin Y.length → ℕ) (i₀ : Fin Y.length) :
    let k := Y.length
    let Tz1 := ∑ i : Fin k, rz1 i
    let Tz2 := ∑ i : Fin k, rz2 i
    let Ty1 := ∑ i : Fin k, ry1 i
    let Ty2 := ∑ i : Fin k, ry2 i
    let Y_new : Fin k → ℕ := fun i => Y[i.val] + (ry1 i + ry2 i) * mc
    let Z_new : Fin k → ℕ := fun i => Z[i.val]'(by omega) + (rz1 i + rz2 i) * mb
    HasEdgeAt (Y.sum + (Tz1 + Tz2) * mb + (Ty1 + Ty2) * mc)
      ((k + Tz1 + Ty1) ::ₘ (k + Tz2 + Ty2) ::ₘ
        Multiset.replicate (Y.sum - 2 * k + (Tz1 + Tz2) * (mb - 1) + (Ty1 + Ty2) * (mc - 1)) 1)
      (Multiset.ofList (List.ofFn Y_new) + Multiset.replicate (Tz1 + Tz2) mb)
      (Multiset.ofList (List.ofFn Z_new) + Multiset.replicate (Ty1 + Ty2) mc)
      (Y_new i₀) (Z_new i₀) := by
  intro k Tz1 Tz2 Ty1 Ty2 Y_new Z_new
  rcases cycle_2k_of_prefix Y Z hk hlen hY2 hZ2 hsum r0 hr0 hpref with
    ⟨x0, y0, z0, uE0, uO0, hxyz0, htr0, hfx0, hfy0, hfz0, hy0, hz0, hx0, hyd0, hzd0, hxsc0⟩
  have hofY : List.ofFn (fun i : Fin k => Y[i.val]) = Y := List.ofFn_getElem
  have hofZ : List.ofFn (fun i : Fin k => Z[i.val]'(by omega)) = Z := by
    apply List.ext_getElem (by rw [List.length_ofFn, hlen])
    intro n h1 h2; simp
  have hfy0' : fullCycleType y0 = Multiset.ofList (List.ofFn (fun i : Fin k => Y[i.val])) + 0 := by
    rw [hfy0, hofY, add_zero]
  have hfz0' : fullCycleType z0 = Multiset.ofList (List.ofFn (fun i : Fin k => Z[i.val]'(by omega))) + 0 := by
    rw [hfz0, hofZ, add_zero]
  rcases c2k_attach_m_stars_z hk (by omega : 1 ≤ mb) x0 y0 z0 uE0 uO0 hxyz0 htr0 hfx0
    hfy0' hfz0' hy0 hz0 hx0 hyd0 hzd0 hxsc0 rz1 rz2 with
    ⟨x1, y1, z1, uE1, uO1, hxyz1, htr1, hfx1, hfy1, hfz1, hy1, hz1, hx1, hyd1, hzd1, hxsc1⟩
  have hfy1' : fullCycleType y1 =
      Multiset.ofList (List.ofFn (fun i : Fin k => Y[i.val])) + Multiset.replicate (Tz1 + Tz2) mb := by
    rw [hfy1, add_zero]
  rcases c2k_attach_m_stars_y hk (by omega : 1 ≤ mc) x1 y1 z1 uE1 uO1 hxyz1 htr1 hfx1
    hfy1' hfz1 hy1 hz1 hx1 hyd1 hzd1 hxsc1 ry1 ry2 with
    ⟨x2, y2, z2, uE2, uO2, hxyz2, htr2, hfx2, hfy2, hfz2, hy2, hz2, _, _, _, _⟩
  rw [add_zero] at hfz2
  exact ⟨x2, y2, z2, uE2 i₀, hxyz2, htr2, hfx2, hfy2, hfz2, (hy2 i₀).1, (hz2 i₀).1⟩

private lemma singleton_star_edgeAt {d v1 : ℕ} {cr : Multiset ℕ}
    (hv1 : 1 ≤ v1) (_hcr_ne : cr ≠ 0) (hcr_pos : ∀ y ∈ cr, 0 < y)
    (hsum : v1 + cr.sum = d) :
    HasMultiTreeEdgeAt d {d} (v1 ::ₘ cr) d v1 := by
  have hne : (v1 ::ₘ cr) ≠ 0 := Multiset.cons_ne_zero
  have hpos : ∀ y ∈ v1 ::ₘ cr, 0 < y := by
    intro y hy
    rcases Multiset.mem_cons.mp hy with rfl | hy'
    · omega
    · exact hcr_pos y hy'
  have hst := multiTree_symm (star_multiTree hne hpos)
  have hsum' : (v1 ::ₘ cr).sum = d := by rw [Multiset.sum_cons]; exact hsum
  have hmt : HasMultiTree d {d} (v1 ::ₘ cr) := by
    rw [← hsum']; exact hst
  rcases hmt with ⟨x, y, z, _, hxyz, htr, _, hfx, hfy, hfz, _, _⟩
  have hv_mem : v1 ∈ fullCycleType z := by rw [hfz]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hv_mem with ⟨u, hzu⟩
  have hyu : oL y u = d := oL_eq_of_fullCycleType_singleton hfy u
  exact ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩

private lemma ivt_2sided (Lb Lc : List ℕ)
    (hLb : Lb.Pairwise (· ≤ ·)) (hLc : Lc.Pairwise (· ≤ ·))
    {Gb Gc k jc : ℕ} (hGb : maxGapOk Gb Lb) (hGc : maxGapOk Gc Lc)
    (hk : k ≤ Lb.length) (hjc : jc ≤ Lc.length)
    {A B : ℤ} (hAB : A ≤ B)
    (hU : A ≤ (maxSum Lc jc : ℤ) - (minSum Lb k : ℤ))
    (hL : (minSum Lc jc : ℤ) - (maxSum Lb k : ℤ) ≤ B)
    (hGb_le : (Gb : ℤ) ≤ B - A + 1) (hGc_le : (Gc : ℤ) ≤ B - A + 1) :
    ∃ (B1 B2 C1 C2 : Multiset ℕ),
      B1 + B2 = (Lb : Multiset ℕ) ∧ C1 + C2 = (Lc : Multiset ℕ) ∧
      B1.card = k ∧ C1.card = jc ∧
      A ≤ (C1.sum : ℤ) - (B1.sum : ℤ) ∧ (C1.sum : ℤ) - (B1.sum : ℤ) ≤ B := by
  by_cases h1 : (minSum Lc jc : ℤ) - (minSum Lb k : ℤ) ≤ B
  · by_cases h1a : A ≤ (minSum Lc jc : ℤ) - (minSum Lb k : ℤ)
    · have hsb := list_split_take_drop Lb k hk
      have hsc := list_split_take_drop Lc jc hjc
      refine ⟨(Lb.take k : List ℕ), (Lb.drop k : List ℕ),
              (Lc.take jc : List ℕ), (Lc.drop jc : List ℕ),
              hsb.1, hsc.1, hsb.2.1, hsc.2.1, ?_, ?_⟩
      · rw [hsb.2.2, hsc.2.2]; exact h1a
      · rw [hsb.2.2, hsc.2.2]; exact h1
    · have hA_pos : 0 ≤ (minSum Lb k : ℤ) + A := by clear * - h1a; omega
      have hB_pos : 0 ≤ (minSum Lb k : ℤ) + B := by clear * - h1a hAB; omega
      set A' : ℕ := ((minSum Lb k : ℤ) + A).toNat
      set B' : ℕ := ((minSum Lb k : ℤ) + B).toNat
      have hA'_eq : (A' : ℤ) = (minSum Lb k : ℤ) + A := Int.toNat_of_nonneg hA_pos
      have hB'_eq : (B' : ℤ) = (minSum Lb k : ℤ) + B := Int.toNat_of_nonneg hB_pos
      have hAB' : A' ≤ B' := by clear * - hA'_eq hB'_eq hAB; omega
      have hmin' : minSum Lc jc ≤ B' := by clear * - hB'_eq h1; omega
      have hmax' : A' ≤ maxSum Lc jc := by clear * - hA'_eq hU; omega
      have hstep' : A' ≤ minSum Lc jc ∨ maxSum Lc jc ≤ B' ∨ Gc ≤ B' - A' + 1 := by
        right; right; clear * - hA'_eq hB'_eq hGc_le hAB; omega
      rcases discrete_ivt_sorted hLc hGc hjc hAB' hmin' hmax' hstep' with
        ⟨C1, C2, hCeq, hCcard, hCA, hCB⟩
      have hsb := list_split_take_drop Lb k hk
      refine ⟨(Lb.take k : List ℕ), (Lb.drop k : List ℕ), C1, C2,
              hsb.1, hCeq.symm, hsb.2.1, hCcard, ?_, ?_⟩
      · rw [hsb.2.2]; clear * - hA'_eq hCA; omega
      · rw [hsb.2.2]; clear * - hB'_eq hCB; omega
  · have hA_pos : 0 ≤ (minSum Lc jc : ℤ) - B := by clear * - h1; omega
    have hB_pos : 0 ≤ (minSum Lc jc : ℤ) - A := by clear * - h1 hAB; omega
    set A' : ℕ := ((minSum Lc jc : ℤ) - B).toNat
    set B' : ℕ := ((minSum Lc jc : ℤ) - A).toNat
    have hA'_eq : (A' : ℤ) = (minSum Lc jc : ℤ) - B := Int.toNat_of_nonneg hA_pos
    have hB'_eq : (B' : ℤ) = (minSum Lc jc : ℤ) - A := Int.toNat_of_nonneg hB_pos
    have hAB' : A' ≤ B' := by clear * - hA'_eq hB'_eq hAB; omega
    have hmin' : minSum Lb k ≤ B' := by clear * - hB'_eq h1 hAB; omega
    have hmax' : A' ≤ maxSum Lb k := by clear * - hA'_eq hL; omega
    have hstep' : A' ≤ minSum Lb k ∨ maxSum Lb k ≤ B' ∨ Gb ≤ B' - A' + 1 := by
      right; right; clear * - hA'_eq hB'_eq hGb_le hAB; omega
    rcases discrete_ivt_sorted hLb hGb hk hAB' hmin' hmax' hstep' with
      ⟨B1, B2, hBeq, hBcard, hBA, hBB⟩
    have hsc := list_split_take_drop Lc jc hjc
    refine ⟨B1, B2, (Lc.take jc : List ℕ), (Lc.drop jc : List ℕ),
            hBeq.symm, hsc.1, hBcard, hsc.2.1, ?_, ?_⟩
    · rw [hsc.2.2]; clear * - hB'_eq hBB; omega
    · rw [hsc.2.2]; clear * - hA'_eq hBA; omega

private lemma exists_max_ivt_or_jump (Lb Lc : List ℕ)
    (hLb : Lb.Pairwise (· ≤ ·)) (hLc : Lc.Pairwise (· ≤ ·))
    {Gb Gc f_free : ℕ} (hGb : maxGapOk Gb Lb) (hGc : maxGapOk Gc Lc)
    {dres A B : ℤ} (hAB : A ≤ B)
    (hGb_le : (Gb : ℤ) ≤ B - A + 1) (hGc_le : (Gc : ℤ) ≤ B - A + 1)
    (hf_le : f_free ≤ Lb.length + Lc.length)
    (hU_lo : A ≤ dres + (maxSum Lc (f_free - (f_free - Lc.length)) : ℤ) -
      (minSum Lb (f_free - Lc.length) : ℤ))
    (hL_hi : dres + (minSum Lc (f_free - min Lb.length f_free) : ℤ) -
      (maxSum Lb (min Lb.length f_free) : ℤ) ≤ B) :
    (∃ (B1 B2 C1 C2 : Multiset ℕ),
      B1 + B2 = (Lb : Multiset ℕ) ∧ C1 + C2 = (Lc : Multiset ℕ) ∧
      B1.card + C1.card = f_free ∧
      A ≤ dres + (C1.sum : ℤ) - (B1.sum : ℤ) ∧
      dres + (C1.sum : ℤ) - (B1.sum : ℤ) ≤ B) ∨
    (∃ k0, f_free - Lc.length ≤ k0 ∧ k0 < min Lb.length f_free ∧
      B < dres + (minSum Lc (f_free - k0) : ℤ) - (maxSum Lb k0 : ℤ) ∧
      dres + (maxSum Lc (f_free - (k0 + 1)) : ℤ) - (minSum Lb (k0 + 1) : ℤ) < A) := by
  have hk_le : f_free - Lc.length ≤ min Lb.length f_free := by clear * - hf_le; omega
  let P : ℕ → Prop := fun k => A ≤ dres + (maxSum Lc (f_free - k) : ℤ) - (minSum Lb k : ℤ)
  rcases exists_max_below (P := P) hk_le hU_lo with ⟨k0, hk0_lo, hk0_hi, hUk0, hmax_k0⟩
  by_cases hLk0 : dres + (minSum Lc (f_free - k0) : ℤ) - (maxSum Lb k0 : ℤ) ≤ B
  · left
    have hk0_b : k0 ≤ Lb.length := le_trans hk0_hi (min_le_left _ _)
    have hjc_c : f_free - k0 ≤ Lc.length := by clear * - hk0_lo; omega
    have hAB' : A - dres ≤ B - dres := by clear * - hAB; omega
    have hU' : A - dres ≤ (maxSum Lc (f_free - k0) : ℤ) - (minSum Lb k0 : ℤ) := by
      dsimp [P] at hUk0; clear * - hUk0; omega
    have hL' : (minSum Lc (f_free - k0) : ℤ) - (maxSum Lb k0 : ℤ) ≤ B - dres := by
      clear * - hLk0; omega
    have hGb' : (Gb : ℤ) ≤ (B - dres) - (A - dres) + 1 := by clear * - hGb_le; omega
    have hGc' : (Gc : ℤ) ≤ (B - dres) - (A - dres) + 1 := by clear * - hGc_le; omega
    rcases ivt_2sided Lb Lc hLb hLc hGb hGc hk0_b hjc_c hAB' hU' hL' hGb' hGc' with
      ⟨B1, B2, C1, C2, hBeq, hCeq, hBc, hCc, hlo, hhi⟩
    refine ⟨B1, B2, C1, C2, hBeq, hCeq, ?_, ?_, ?_⟩
    · have hk0_f : k0 ≤ f_free := le_trans hk0_hi (min_le_right _ _)
      clear * - hBc hCc hk0_f; omega
    · clear * - hlo; omega
    · clear * - hhi; omega
  · right
    have hk0_lt : k0 < min Lb.length f_free := by
      rcases eq_or_lt_of_le hk0_hi with rfl | hlt
      · exact absurd hL_hi hLk0
      · exact hlt
    have hUk1 : ¬ P (k0 + 1) := hmax_k0 hk0_lt
    dsimp [P] at hUk1
    exact ⟨k0, hk0_lo, hk0_lt, by clear * - hLk0; omega, by clear * - hUk1; omega⟩

private lemma maxGapOk_of_bounds {L : List ℕ} {lo hi : ℕ}
    (hlo : ∀ x ∈ L, lo ≤ x) (hhi : ∀ x ∈ L, x ≤ hi) :
    maxGapOk (hi - lo) L := by
  intro i hi_lt
  have h1 : lo ≤ L[i]'(by omega) := hlo _ (List.getElem_mem _)
  have h2 : L[i + 1]'hi_lt ≤ hi := hhi _ (List.getElem_mem _)
  clear * - h1 h2; omega

private lemma split_fin_fn (n : ℕ) (f : Fin n → ℕ) (t : ℕ) (ht : t ≤ ∑ i : Fin n, f i) :
    ∃ f1 f2 : Fin n → ℕ, (∀ i, f1 i + f2 i = f i) ∧ ∑ i : Fin n, f1 i = t := by
  induction n generalizing t with
  | zero => simp at ht; exact ⟨f, f, fun i => i.elim0, by simp [ht]⟩
  | succ m ih =>
    rw [Fin.sum_univ_succ] at ht
    let a := min t (f 0)
    have ha_le_f : a ≤ f 0 := min_le_right _ _
    have ha_le_t : a ≤ t := min_le_left _ _
    have hrem : t - a ≤ ∑ i : Fin m, f i.succ := by clear * - ht ha_le_f ha_le_t; omega
    rcases ih (fun i => f i.succ) (t - a) hrem with ⟨g1, g2, hg_eq, hg_sum⟩
    refine ⟨Fin.cons a g1, Fin.cons (f 0 - a) g2, ?_, ?_⟩
    · intro i; refine Fin.cases ?_ ?_ i
      · simp; clear * - ha_le_f; omega
      · intro j; simpa using hg_eq j
    · rw [Fin.sum_univ_succ]; simp [hg_sum]; clear * - ha_le_t; omega

private lemma minSum_zero (L : List ℕ) : minSum L 0 = 0 := by simp [minSum]

private lemma hasMultiTree_singleton_left {d : ℕ} {C : Multiset ℕ}
    (hC_ne : C ≠ 0) (hC_pos : ∀ y ∈ C, 0 < y) (hC_sum : C.sum = d) :
    HasMultiTree d {d} C := by
  have hd_pos : 0 < d := by
    rcases Multiset.exists_mem_of_ne_zero hC_ne with ⟨y, hy⟩
    have hy0 := hC_pos y hy
    have hle : y ≤ C.sum := by rw [← Multiset.cons_erase hy, Multiset.sum_cons]; exact Nat.le_add_right _ _
    clear * - hy0 hle hC_sum; omega
  refine universal_multiTree (1 + C.card) (by simp) (by simp) hC_ne
    (fun x hx => by rw [Multiset.mem_singleton] at hx; subst hx; exact hd_pos) hC_pos
    (by simp) hC_sum ?_
  set g := ({d} + C).gcd
  have hg_le : ∀ y ∈ C, g ≤ y := fun y hy =>
    Nat.le_of_dvd (hC_pos y hy) (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hy)))
  have h1 : g * C.card ≤ C.sum := multiset_sum_ge_mul_card_comm hg_le
  simpa [hC_sum] using h1

private lemma hasMultiTree_singleton_right {d : ℕ} {B : Multiset ℕ}
    (hB_ne : B ≠ 0) (hB_pos : ∀ x ∈ B, 0 < x) (hB_sum : B.sum = d) :
    HasMultiTree d B {d} :=
  multiTree_symm (hasMultiTree_singleton_left hB_ne hB_pos hB_sum)

/-- Unconditional marked-edge multi-tree when `|w - v|` is odd, `br = u ::ₘ A.map (2 * ·)`
    with `Odd u`, `3 ≤ u`, and `cr = B.map (2 * ·)`. -/

private lemma edgeAt_of_odd_unique {d w v u : ℕ} {A B : Multiset ℕ}
    (hw1 : 1 ≤ w) (hv1 : 1 ≤ v) (hodd_diff : Odd (Int.natAbs ((w : ℤ) - (v : ℤ))))
    (hu_odd : Odd u) (hu3 : 3 ≤ u)
    (hA_pos : ∀ a ∈ A, 1 ≤ a) (hB_pos : ∀ b ∈ B, 1 ≤ b)
    (hsumB : w + (u ::ₘ A.map (2 * ·)).sum = d) (hsumC : v + (B.map (2 * ·)).sum = d) :
    HasMultiTreeEdgeAt d (w ::ₘ u ::ₘ A.map (2 * ·)) (v ::ₘ B.map (2 * ·)) w v := by
  have hmap_sum : ∀ S : Multiset ℕ, (S.map (2 * ·)).sum = 2 * S.sum := fun S => by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih, mul_add]
  by_cases hB0 : B = 0
  · rw [hB0, Multiset.map_zero] at hsumC ⊢
    rw [Multiset.sum_zero, add_zero] at hsumC
    subst hsumC
    refine edgeAt_symm (singleton_star_edgeAt hw1 Multiset.cons_ne_zero (fun x hx => ?_) hsumB)
    rcases Multiset.mem_cons.mp hx with rfl | hx'
    · clear * - hu3; omega
    · rcases Multiset.mem_map.mp hx' with ⟨a, ha, rfl⟩
      have := hA_pos a ha; clear * - this; omega
  · have hne : w ≠ v := by
      intro h; subst h; simp at hodd_diff
    refine hasMultiTreeEdgeAt_of_ne hw1 hv1 hne Multiset.cons_ne_zero
      (by intro h; exact hB0 (Multiset.map_eq_zero.mp h))
      (fun x hx => by
        rcases Multiset.mem_cons.mp hx with rfl | hx'
        · clear * - hu3; omega
        · rcases Multiset.mem_map.mp hx' with ⟨a, ha, rfl⟩
          have := hA_pos a ha; clear * - this; omega)
      (fun y hy => by
        rcases Multiset.mem_map.mp hy with ⟨b, hb, rfl⟩
        have := hB_pos b hb; clear * - this; omega)
      hsumB hsumC ?_
    set g := (Int.natAbs ((w : ℤ) - (v : ℤ)) ::ₘ ((u ::ₘ A.map (2 * ·)) + B.map (2 * ·))).gcd
    have hg_dvd_diff : g ∣ Int.natAbs ((w : ℤ) - (v : ℤ)) :=
      Multiset.gcd_dvd (Multiset.mem_cons_self _ _)
    have hg_odd : Odd g := Odd.of_dvd_nat hodd_diff hg_dvd_diff
    have hg_cop2 : Nat.Coprime g 2 := by
      rcases hg_odd with ⟨m, hm⟩; rw [hm]; simp [Nat.Coprime]
    have hg_le_diff : g ≤ Int.natAbs ((w : ℤ) - (v : ℤ)) :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr (by clear * - hne; omega)) hg_dvd_diff
    have hg_le_u : g ≤ u :=
      Nat.le_of_dvd (by clear * - hu3; omega)
        (Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))))
    have hg_le_A : ∀ a ∈ A, g ≤ a := fun a ha => by
      have h1 : g ∣ 2 * a := Multiset.gcd_dvd (Multiset.mem_cons_of_mem
        (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_map.mpr ⟨a, ha, rfl⟩)))))
      exact Nat.le_of_dvd (hA_pos a ha) (hg_cop2.dvd_of_dvd_mul_left h1)
    have hg_le_B : ∀ b ∈ B, g ≤ b := fun b hb => by
      have h1 : g ∣ 2 * b := Multiset.gcd_dvd (Multiset.mem_cons_of_mem
        (Multiset.mem_add.mpr (Or.inr (Multiset.mem_map.mpr ⟨b, hb, rfl⟩))))
      exact Nat.le_of_dvd (hB_pos b hb) (hg_cop2.dvd_of_dvd_mul_left h1)
    have hAs : g * A.card ≤ A.sum := multiset_sum_ge_mul_card_comm hg_le_A
    have hBs : g * B.card ≤ B.sum := multiset_sum_ge_mul_card_comm hg_le_B
    have hX_s : w + (u + 2 * A.sum) = d := by simpa [Multiset.sum_cons, hmap_sum] using hsumB
    have hY_s : v + 2 * B.sum = d := by simpa [hmap_sum] using hsumC
    have h2max : 2 * (d - min w v) = (u + 2 * A.sum) + (2 * B.sum) + Int.natAbs ((w : ℤ) - (v : ℤ)) := by
      rcases le_total w v with hle | hle
      · have hmin : min w v = w := min_eq_left hle
        have habs : Int.natAbs ((w : ℤ) - (v : ℤ)) = v - w := by clear * - hle; omega
        rw [hmin, habs]; clear * - hX_s hY_s hle; omega
      · have hmin : min w v = v := min_eq_right hle
        have habs : Int.natAbs ((w : ℤ) - (v : ℤ)) = w - v := by clear * - hle; omega
        rw [hmin, habs]; clear * - hX_s hY_s hle; omega
    have hcard : (u ::ₘ A.map (2 * ·)).card + (B.map (2 * ·)).card = 1 + A.card + B.card := by
      simp; clear * -; omega
    rw [hcard]
    have h2lhs : 2 * (g * (1 + A.card + B.card)) = 2 * g + 2 * (g * A.card) + 2 * (g * B.card) := by ring
    clear * - h2lhs h2max hg_le_u hg_le_diff hAs hBs; omega

private lemma edgeAt_of_r_scaled_exact {d2 r w2 v2 : ℕ} {A2 B2 : Multiset ℕ}
    (hr : 2 ≤ r) (hw2 : 1 ≤ w2) (hv2 : 1 ≤ v2) (hne : w2 ≠ v2)
    (hA2_ne : A2 ≠ 0) (hB2_ne : B2 ≠ 0)
    (hA2_pos : ∀ a ∈ A2, 1 ≤ a) (hB2_pos : ∀ b ∈ B2, 1 ≤ b)
    (hsumB : w2 + (A2.map (r * ·)).sum = d2) (hsumC : v2 + (B2.map (r * ·)).sum = d2)
    (hbound : ∀ g : ℕ, 1 ≤ g →
      g ∣ Int.natAbs ((B2.sum : ℤ) - (A2.sum : ℤ)) →
      (∀ z ∈ A2 + B2, g ∣ z) →
      g * (A2.card + B2.card) ≤ max A2.sum B2.sum) :
    HasMultiTreeEdgeAt d2 (w2 ::ₘ A2.map (r * ·)) (v2 ::ₘ B2.map (r * ·)) w2 v2 := by
  have hmap_sum : ∀ S : Multiset ℕ, (S.map (r * ·)).sum = r * S.sum := fun S => by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih, mul_add]
  have hXA : (A2.map (r * ·)).sum = r * A2.sum := hmap_sum A2
  have hYB : (B2.map (r * ·)).sum = r * B2.sum := hmap_sum B2
  have hdiff_eq : Int.natAbs ((w2 : ℤ) - (v2 : ℤ)) = r * Int.natAbs ((B2.sum : ℤ) - (A2.sum : ℤ)) := by
    have h1 : (w2 : ℤ) - (v2 : ℤ) = (r : ℤ) * ((B2.sum : ℤ) - (A2.sum : ℤ)) := by
      have hB0 : w2 + r * A2.sum = d2 := by rw [← hXA]; exact hsumB
      have hC0 : v2 + r * B2.sum = d2 := by rw [← hYB]; exact hsumC
      have hB : (w2 : ℤ) + (r : ℤ) * (A2.sum : ℤ) = (d2 : ℤ) := by exact_mod_cast hB0
      have hC : (v2 : ℤ) + (r : ℤ) * (B2.sum : ℤ) = (d2 : ℤ) := by exact_mod_cast hC0
      linarith only [hB, hC]
    rw [h1, Int.natAbs_mul]; simp
  refine hasMultiTreeEdgeAt_of_ne hw2 hv2 hne
    (by intro h; exact hA2_ne (Multiset.map_eq_zero.mp h))
    (by intro h; exact hB2_ne (Multiset.map_eq_zero.mp h))
    (fun x hx => by
      rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩
      have := Nat.mul_le_mul hr (hA2_pos a ha); clear * - this; omega)
    (fun y hy => by
      rcases Multiset.mem_map.mp hy with ⟨b, hb, rfl⟩
      have := Nat.mul_le_mul hr (hB2_pos b hb); clear * - this; omega)
    hsumB hsumC ?_
  set G := (Int.natAbs ((w2 : ℤ) - (v2 : ℤ)) ::ₘ (A2.map (r * ·) + B2.map (r * ·))).gcd
  have hr_dvd_G : r ∣ G := by
    rw [Multiset.dvd_gcd]; intro z hz
    rcases Multiset.mem_cons.mp hz with rfl | hz'
    · rw [hdiff_eq]; exact dvd_mul_right r _
    · rcases Multiset.mem_add.mp hz' with ha | hb
      · rcases Multiset.mem_map.mp ha with ⟨a, _, rfl⟩; exact dvd_mul_right r a
      · rcases Multiset.mem_map.mp hb with ⟨b, _, rfl⟩; exact dvd_mul_right r b
  obtain ⟨g, hg_eq⟩ := hr_dvd_G
  have hg1 : 1 ≤ g := by
    have hG_pos : 0 < G := by
      refine Nat.pos_of_ne_zero fun h0 => ?_
      have := Multiset.gcd_dvd (s := Int.natAbs ((w2 : ℤ) - (v2 : ℤ)) ::ₘ (A2.map (r * ·) + B2.map (r * ·)))
        (Multiset.mem_cons_self _ _)
      change G ∣ _ at this; rw [h0, zero_dvd_iff] at this
      exact hne (by clear * - this; omega)
    rcases Nat.eq_zero_or_pos g with rfl | hp
    · rw [mul_zero] at hg_eq; clear * - hG_pos hg_eq; omega
    · exact hp
  have hg_dvd_diff : g ∣ Int.natAbs ((B2.sum : ℤ) - (A2.sum : ℤ)) := by
    have h1 : G ∣ Int.natAbs ((w2 : ℤ) - (v2 : ℤ)) := Multiset.gcd_dvd (Multiset.mem_cons_self _ _)
    rw [hg_eq, hdiff_eq] at h1
    exact (mul_dvd_mul_iff_left (by clear * - hr; omega : r ≠ 0)).mp h1
  have hg_dvd_mem : ∀ z ∈ A2 + B2, g ∣ z := fun z hz => by
    have h1 : G ∣ r * z := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (by
      rcases Multiset.mem_add.mp hz with ha | hb
      · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map.mpr ⟨z, ha, rfl⟩))
      · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map.mpr ⟨z, hb, rfl⟩))))
    rw [hg_eq] at h1
    exact (mul_dvd_mul_iff_left (by clear * - hr; omega : r ≠ 0)).mp h1
  have hbd := hbound g hg1 hg_dvd_diff hg_dvd_mem
  have hd_min : d2 - min w2 v2 = r * max A2.sum B2.sum := by
    rcases le_total A2.sum B2.sum with hle | hle
    · rw [max_eq_right hle]
      have hvw : v2 ≤ w2 := by
        have hmul := Nat.mul_le_mul_left r hle
        rw [hXA] at hsumB; rw [hYB] at hsumC; clear * - hsumB hsumC hmul; omega
      rw [min_eq_right hvw, ← hYB]; clear * - hsumC; omega
    · rw [max_eq_left hle]
      have hwv : w2 ≤ v2 := by
        have hmul := Nat.mul_le_mul_left r hle
        rw [hXA] at hsumB; rw [hYB] at hsumC; clear * - hsumB hsumC hmul; omega
      rw [min_eq_left hwv, ← hXA]; clear * - hsumB; omega
  rw [Multiset.card_map, Multiset.card_map, hg_eq, hd_min, mul_assoc]
  exact Nat.mul_le_mul_left r hbd

/-- Glue one multi-tree `T2` onto `Z[0] = L[0]` (Face 2) of `c2k_leaf_free_stars_y`
    (with NO `r1 0 = r2 0 = 0` restriction since `Z` is unmodified by `y`-stars). -/

private lemma glue_c2k_stars_y_1mt_at_z {d p q s m v_att d2 : ℕ} (L : List ℕ)
    (hk : 2 ≤ L.length) (hL : ∀ x ∈ L, 2 ≤ x) (hm : 2 ≤ m)
    (r1 r2 : Fin L.length → ℕ) {B C B2 C2 : Multiset ℕ}
    (hd_eq : p + q + s = d)
    (hd2_eq : L.sum + ((∑ i : Fin L.length, r1 i) + (∑ i : Fin L.length, r2 i)) * m + d2 = d)
    (hp_eq : L.length + (∑ i : Fin L.length, r1 i) = p)
    (hq_eq : L.length + (∑ i : Fin L.length, r2 i) + (B2.card + C2.card) = q)
    (h2_le : B2.card + C2.card ≤ d2)
    (hB_eq : B = Multiset.ofList (List.ofFn fun i : Fin L.length => L[i.val] + (r1 i + r2 i) * m) + B2)
    (hC_eq : C = (L[0]'(by omega) + v_att) ::ₘ
      (((L : Multiset ℕ).erase (L[0]'(by omega))) +
        Multiset.replicate ((∑ i : Fin L.length, r1 i) + (∑ i : Fin L.length, r2 i)) m) + C2)
    (ht2 : HasMultiTree d2 B2 (v_att ::ₘ C2)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases c2k_leaf_free_stars_y L hk hL hm r1 r2 with
    ⟨x0, y0, z0, uE, uO, hxyz0, htr0, hfx0, hfy0, hfz0, _, hz0, hx0, _, _, _⟩
  let i0 : Fin L.length := ⟨0, by omega⟩
  have hzE0 : oL z0 (uE i0) = L[0]'(by omega) := (hz0 i0).1
  have hxE0 : oL x0 (y0 (uE i0)) = L.length + ∑ i : Fin L.length, r2 i := (hx0 i0).2.1
  have hfx0' : fullCycleType x0 = p ::ₘ (L.length + ∑ i : Fin L.length, r2 i) ::ₘ
      Multiset.replicate (L.sum - 2 * L.length + ((∑ i : Fin L.length, r1 i) + (∑ i : Fin L.length, r2 i)) * (m - 1)) 1 := by
    rw [hfx0, hp_eq]
  have hmemL : L[0]'(by omega) ∈ (L : Multiset ℕ) := Multiset.mem_coe.mpr (List.getElem_mem _)
  have hfz0' : fullCycleType z0 = (L[0]'(by omega)) ::ₘ
      (((L : Multiset ℕ).erase (L[0]'(by omega))) +
        Multiset.replicate ((∑ i : Fin L.length, r1 i) + (∑ i : Fin L.length, r2 i)) m) := by
    rw [hfz0, ← Multiset.cons_add, Multiset.cons_erase hmemL]
  rcases glue_multiTree_at_z_track x0 y0 z0 (uE i0) hxyz0 htr0 hfx0' hfy0 hfz0' hzE0 hxE0 ht2 with
    ⟨x1, y1, z1, hfx1, hfy1, hfz1, hxyz1, htr1, _, _, _, _, _, _, _, _, _⟩
  refine realizable_cast hd2_eq ⟨x1, y1, z1, ?_, ?_, ?_, hxyz1, htr1⟩
  · rw [hfx1, hq_eq]
    have hL2 : 2 * L.length ≤ L.sum := by
      have h1 : 2 * (L : Multiset ℕ).card ≤ (L : Multiset ℕ).sum :=
        multiset_sum_ge_mul_card_comm (fun x hx => hL x (Multiset.mem_coe.mp hx))
      simpa using h1
    have hs_eq : (L.sum - 2 * L.length + ((∑ i : Fin L.length, r1 i) + (∑ i : Fin L.length, r2 i)) * (m - 1)) +
        (d2 - (B2.card + C2.card)) = s := by
      set T1 := ∑ i : Fin L.length, r1 i
      set T2 := ∑ i : Fin L.length, r2 i
      have hmul : (T1 + T2) * m = (T1 + T2) * (m - 1) + (T1 + T2) := by
        have := Nat.mul_add (T1 + T2) (m - 1) 1
        rw [Nat.sub_add_cancel (by clear * - hm; omega), mul_one] at this; exact this
      clear * - hd_eq hd2_eq hp_eq hq_eq h2_le hL2 hmul; omega
    rw [hs_eq]
  · rw [hfy1, hB_eq]
  · rw [hfz1, hC_eq, Multiset.cons_add]

/-- Stratum 1 `star_X0` closure (`2 * B1.sum ≤ mx - 2`, `B1.card = p - 1`):
    works uniformly for both Parity A and Parity B (`Odd (mx + my)`). -/

private lemma h3_s1_star_x0 {d p q s mx my u : ℕ} {X Y A B B1 B2 : Multiset ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p)
    (_hmx4 : 4 ≤ mx) (hmy4 : 4 ≤ my) (hodd_m : Odd (mx + my))
    (hu_odd : Odd u) (hu3 : 3 ≤ u)
    (hX_sum : X.sum = d) (hY_sum : Y.sum = d) (hXY_pq : X.card + Y.card = p + q)
    (hX_eq : X = mx ::ₘ u ::ₘ A.map (2 * ·)) (hY_eq : Y = my ::ₘ B.map (2 * ·))
    (hB_sp : B1 + B2 = B) (hA_pos : ∀ a ∈ A, 1 ≤ a) (hB_pos : ∀ b ∈ B, 1 ≤ b)
    (hB1_card : B1.card = p - 1) (hB1_sum : 2 * B1.sum + 2 ≤ mx) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = X ∧ fullCycleType z = Y ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hmap_sum : ∀ S : Multiset ℕ, (S.map (2 * ·)).sum = 2 * S.sum := fun S => by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih, mul_add]
  set w1 := 1 + 2 * B1.sum
  set w2 := mx - w1
  set v1 := 1
  set v2 := my - 1
  have hw1_ge : 1 ≤ w1 := by clear * -; omega
  have hw2_ge : 1 ≤ w2 := by dsimp only [w2, w1]; clear * - hB1_sum; omega
  have hv2_ge : 1 ≤ v2 := by dsimp only [v2]; clear * - hmy4; omega
  have hd1_eq : w1 = v1 + (B1.map (2 * ·)).sum := by rw [hmap_sum]
  have hd2_B : w2 + (u ::ₘ A.map (2 * ·)).sum = d - w1 := by
    have hXs : mx + (u ::ₘ A.map (2 * ·)).sum = d := by
      rw [← hX_sum, hX_eq]; exact (Multiset.sum_cons _ _).symm
    dsimp only [w2, w1]; clear * - hXs hB1_sum; omega
  have hd2_C : v2 + (B2.map (2 * ·)).sum = d - w1 := by
    have hYs : my + 2 * B1.sum + 2 * B2.sum = d := by
      have h1 : B1.sum + B2.sum = B.sum := by rw [← Multiset.sum_add, hB_sp]
      have h2 : Y.sum = my + 2 * B.sum := by rw [hY_eq, Multiset.sum_cons, hmap_sum]
      clear * - hY_sum h1 h2; omega
    rw [hmap_sum]; dsimp only [v2, w1]; clear * - hYs hB1_sum hmy4; omega
  have hB1_ne : B1.map (2 * ·) ≠ 0 := by
    intro h0; have := Multiset.map_eq_zero.mp h0
    have hc := congrArg Multiset.card this; rw [hB1_card, Multiset.card_zero] at hc; clear * - hc hp4; omega
  have ht1 : HasMultiTreeEdgeAt w1 (w1 ::ₘ 0) (v1 ::ₘ B1.map (2 * ·)) w1 v1 :=
    singleton_star_edgeAt (by clear * -; omega) hB1_ne
      (fun y hy => by
        rcases Multiset.mem_map.mp hy with ⟨b, hb, rfl⟩
        have := hB_pos b (by rw [← hB_sp]; exact Multiset.mem_add.mpr (Or.inl hb))
        clear * - this; omega) hd1_eq.symm
  have hodd_w2v2 : Odd (Int.natAbs ((w2 : ℤ) - (v2 : ℤ))) := by
    have hpar : (w2 : ℤ) + (v2 : ℤ) = (mx : ℤ) + (my : ℤ) - 2 - 2 * (B1.sum : ℤ) := by
      dsimp only [w2, v2, w1]; clear * - hB1_sum hmy4; omega
    have hodd_sum : Odd (w2 + v2) := by
      rcases hodd_m with ⟨m, hm⟩
      refine ⟨m - 1 - B1.sum, ?_⟩
      clear * - hpar hm hB1_sum hmy4; omega
    rcases le_total w2 v2 with hle | hle
    · have habs : Int.natAbs ((w2 : ℤ) - (v2 : ℤ)) = v2 - w2 := by clear * - hle; omega
      rw [habs]; rcases hodd_sum with ⟨m, hm⟩; exact ⟨m - w2, by clear * - hm hle; omega⟩
    · have habs : Int.natAbs ((w2 : ℤ) - (v2 : ℤ)) = w2 - v2 := by clear * - hle; omega
      rw [habs]; rcases hodd_sum with ⟨m, hm⟩; exact ⟨m - v2, by clear * - hm hle; omega⟩
  have ht2 : HasMultiTreeEdgeAt (d - w1) (w2 ::ₘ u ::ₘ A.map (2 * ·)) (v2 ::ₘ B2.map (2 * ·)) w2 v2 :=
    edgeAt_of_odd_unique hw2_ge hv2_ge hodd_w2v2 hu_odd hu3 hA_pos
      (fun b hb => hB_pos b (by rw [← hB_sp]; exact Multiset.mem_add.mpr (Or.inr hb)))
      hd2_B hd2_C
  rcases glue_2edge_multiTree ht1 ht2 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  have hd_sum : w1 + (d - w1) = d := by
    have hXs : mx + (u ::ₘ A.map (2 * ·)).sum = d := by
      rw [← hX_sum, hX_eq]; exact (Multiset.sum_cons _ _).symm
    dsimp only [w1]; clear * - hXs hB1_sum; omega
  refine realizable_cast hd_sum ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · have hc1 : (0 : Multiset ℕ).card + (B1.map (2 * ·)).card + 1 = p := by
      simp [hB1_card]; clear * - hp4; omega
    have hc2 : (u ::ₘ A.map (2 * ·)).card + (B2.map (2 * ·)).card + 1 = q := by
      have hXc : X.card = A.card + 2 := by rw [hX_eq]; simp
      have hYc : Y.card = B1.card + B2.card + 1 := by rw [hY_eq, ← hB_sp]; simp
      simp; clear * - hXc hYc hXY_pq hB1_card hp4; omega
    have h1_le : p ≤ w1 := by
      have h1 : 1 * B1.card ≤ B1.sum := multiset_sum_ge_mul_card_comm (fun b hb =>
        hB_pos b (by rw [← hB_sp]; exact Multiset.mem_add.mpr (Or.inl hb)))
      dsimp only [w1]; rw [one_mul, hB1_card] at h1; clear * - h1 hp4; omega
    have h2_le : q ≤ d - w1 := by
      have hA1 : 1 * A.card ≤ A.sum := multiset_sum_ge_mul_card_comm hA_pos
      have hB2_1 : 1 * B2.card ≤ B2.sum := multiset_sum_ge_mul_card_comm (fun b hb =>
        hB_pos b (by rw [← hB_sp]; exact Multiset.mem_add.mpr (Or.inr hb)))
      rw [hmap_sum] at hd2_C; rw [Multiset.sum_cons, hmap_sum] at hd2_B
      have hXc : X.card = A.card + 2 := by rw [hX_eq]; simp
      have hYc : Y.card = B1.card + B2.card + 1 := by rw [hY_eq, ← hB_sp]; simp
      clear * - hA1 hB2_1 hd2_B hd2_C hXc hYc hXY_pq hB1_card hp4 hw2_ge hv2_ge hu3; omega
    rw [hfx, hc1, hc2]
    have hrep : Multiset.replicate (w1 - p) 1 + Multiset.replicate (d - w1 - q) 1 = Multiset.replicate s 1 := by
      rw [← Multiset.replicate_add]; congr 1; clear * - hd_eq hd_sum h1_le h2_le; omega
    calc (p ::ₘ Multiset.replicate (w1 - p) 1) + (q ::ₘ Multiset.replicate (d - w1 - q) 1)
        = p ::ₘ q ::ₘ (Multiset.replicate (w1 - p) 1 + Multiset.replicate (d - w1 - q) 1) := by
            rw [Multiset.cons_add, Multiset.add_cons]
      _ = p ::ₘ q ::ₘ Multiset.replicate s 1 := by rw [hrep]
  · rw [hfy, hX_eq]; simp only [zero_add]
    have hwm : w1 + w2 = mx := by dsimp only [w2, w1]; clear * - hB1_sum; omega
    rw [hwm]
  · rw [hfz, hY_eq, ← hB_sp, Multiset.map_add]
    have hvm : v1 + v2 = my := by dsimp only [v1, v2]; clear * - hmy4; omega
    rw [hvm]

/-- Stratum 1 `star_Y0` closure (`2 * A1.sum ≤ my - 2`, `A1.card = p - 1`):
    works uniformly for both Parity A and Parity B (`Odd (mx + my)`). -/

private lemma h3_s1_star_y0 {d p q s mx my u : ℕ} {X Y A B A1 A2 : Multiset ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p)
    (hmx4 : 4 ≤ mx) (_hmy4 : 4 ≤ my) (hodd_m : Odd (mx + my))
    (hu_odd : Odd u) (hu3 : 3 ≤ u)
    (hX_sum : X.sum = d) (hY_sum : Y.sum = d) (hXY_pq : X.card + Y.card = p + q)
    (hX_eq : X = mx ::ₘ u ::ₘ A.map (2 * ·)) (hY_eq : Y = my ::ₘ B.map (2 * ·))
    (hA_sp : A1 + A2 = A) (hA_pos : ∀ a ∈ A, 1 ≤ a) (hB_pos : ∀ b ∈ B, 1 ≤ b)
    (hA1_card : A1.card = p - 1) (hA1_sum : 2 * A1.sum + 2 ≤ my) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = X ∧ fullCycleType z = Y ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hmap_sum : ∀ S : Multiset ℕ, (S.map (2 * ·)).sum = 2 * S.sum := fun S => by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih, mul_add]
  set w1 := 1
  set w2 := mx - 1
  set v1 := 1 + 2 * A1.sum
  set v2 := my - v1
  have hw2_ge : 1 ≤ w2 := by dsimp only [w2]; clear * - hmx4; omega
  have hv2_ge : 1 ≤ v2 := by dsimp only [v2, v1]; clear * - hA1_sum; omega
  have hd1_eq : v1 = w1 + (A1.map (2 * ·)).sum := by rw [hmap_sum]
  have hd2_B : w2 + (u ::ₘ A2.map (2 * ·)).sum = d - v1 := by
    have hXs : mx + u + 2 * A1.sum + 2 * A2.sum = d := by
      have h1 : A1.sum + A2.sum = A.sum := by rw [← Multiset.sum_add, hA_sp]
      have h2 : X.sum = mx + u + 2 * A.sum := by rw [hX_eq, Multiset.sum_cons, Multiset.sum_cons, hmap_sum]; clear * -; omega
      clear * - hX_sum h1 h2; omega
    rw [Multiset.sum_cons, hmap_sum]; dsimp only [w2, v1]; clear * - hXs hA1_sum hmx4; omega
  have hd2_C : v2 + (B.map (2 * ·)).sum = d - v1 := by
    have hYs : my + (B.map (2 * ·)).sum = d := by rw [← hY_sum, hY_eq, Multiset.sum_cons]
    dsimp only [v2, v1]; clear * - hYs hA1_sum; omega
  have hA1_ne : A1.map (2 * ·) ≠ 0 := by
    intro h0; have := Multiset.map_eq_zero.mp h0
    have hc := congrArg Multiset.card this; rw [hA1_card, Multiset.card_zero] at hc; clear * - hc hp4; omega
  have ht1 : HasMultiTreeEdgeAt v1 (w1 ::ₘ A1.map (2 * ·)) (v1 ::ₘ 0) w1 v1 :=
    edgeAt_symm (singleton_star_edgeAt (by clear * -; omega) hA1_ne
      (fun x hx => by
        rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩
        have := hA_pos a (by rw [← hA_sp]; exact Multiset.mem_add.mpr (Or.inl ha))
        clear * - this; omega) hd1_eq.symm)
  have hodd_w2v2 : Odd (Int.natAbs ((w2 : ℤ) - (v2 : ℤ))) := by
    have hpar : (w2 : ℤ) + (v2 : ℤ) = (mx : ℤ) + (my : ℤ) - 2 - 2 * (A1.sum : ℤ) := by
      dsimp only [w2, v2, v1]; clear * - hA1_sum hmx4; omega
    have hodd_sum : Odd (w2 + v2) := by
      rcases hodd_m with ⟨m, hm⟩
      refine ⟨m - 1 - A1.sum, ?_⟩
      clear * - hpar hm hA1_sum hmx4; omega
    rcases le_total w2 v2 with hle | hle
    · have habs : Int.natAbs ((w2 : ℤ) - (v2 : ℤ)) = v2 - w2 := by clear * - hle; omega
      rw [habs]; rcases hodd_sum with ⟨m, hm⟩; exact ⟨m - w2, by clear * - hm hle; omega⟩
    · have habs : Int.natAbs ((w2 : ℤ) - (v2 : ℤ)) = w2 - v2 := by clear * - hle; omega
      rw [habs]; rcases hodd_sum with ⟨m, hm⟩; exact ⟨m - v2, by clear * - hm hle; omega⟩
  have ht2 : HasMultiTreeEdgeAt (d - v1) (w2 ::ₘ u ::ₘ A2.map (2 * ·)) (v2 ::ₘ B.map (2 * ·)) w2 v2 :=
    edgeAt_of_odd_unique hw2_ge hv2_ge hodd_w2v2 hu_odd hu3
      (fun a ha => hA_pos a (by rw [← hA_sp]; exact Multiset.mem_add.mpr (Or.inr ha)))
      hB_pos hd2_B hd2_C
  rcases glue_2edge_multiTree ht1 ht2 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  have hd_sum : v1 + (d - v1) = d := by
    have hYs : my + (B.map (2 * ·)).sum = d := by rw [← hY_sum, hY_eq, Multiset.sum_cons]
    dsimp only [v1]; clear * - hYs hA1_sum; omega
  refine realizable_cast hd_sum ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · have hc1 : (A1.map (2 * ·)).card + (0 : Multiset ℕ).card + 1 = p := by
      simp [hA1_card]; clear * - hp4; omega
    have hc2 : (u ::ₘ A2.map (2 * ·)).card + (B.map (2 * ·)).card + 1 = q := by
      have hXc : X.card = A1.card + A2.card + 2 := by rw [hX_eq, ← hA_sp]; simp
      have hYc : Y.card = B.card + 1 := by rw [hY_eq]; simp
      simp; clear * - hXc hYc hXY_pq hA1_card hp4; omega
    have h1_le : p ≤ v1 := by
      have h1 : 1 * A1.card ≤ A1.sum := multiset_sum_ge_mul_card_comm (fun a ha =>
        hA_pos a (by rw [← hA_sp]; exact Multiset.mem_add.mpr (Or.inl ha)))
      dsimp only [v1]; rw [one_mul, hA1_card] at h1; clear * - h1 hp4; omega
    have h2_le : q ≤ d - v1 := by
      have hA2_1 : 1 * A2.card ≤ A2.sum := multiset_sum_ge_mul_card_comm (fun a ha =>
        hA_pos a (by rw [← hA_sp]; exact Multiset.mem_add.mpr (Or.inr ha)))
      have hB1 : 1 * B.card ≤ B.sum := multiset_sum_ge_mul_card_comm hB_pos
      rw [hmap_sum] at hd2_C; rw [Multiset.sum_cons, hmap_sum] at hd2_B
      have hXc : X.card = A1.card + A2.card + 2 := by rw [hX_eq, ← hA_sp]; simp
      have hYc : Y.card = B.card + 1 := by rw [hY_eq]; simp
      clear * - hA2_1 hB1 hd2_B hd2_C hXc hYc hXY_pq hA1_card hp4 hw2_ge hv2_ge hu3; omega
    rw [hfx, hc1, hc2]
    have hrep : Multiset.replicate (v1 - p) 1 + Multiset.replicate (d - v1 - q) 1 = Multiset.replicate s 1 := by
      rw [← Multiset.replicate_add]; congr 1; clear * - hd_eq hd_sum h1_le h2_le; omega
    calc (p ::ₘ Multiset.replicate (v1 - p) 1) + (q ::ₘ Multiset.replicate (d - v1 - q) 1)
        = p ::ₘ q ::ₘ (Multiset.replicate (v1 - p) 1 + Multiset.replicate (d - v1 - q) 1) := by
            rw [Multiset.cons_add, Multiset.add_cons]
      _ = p ::ₘ q ::ₘ Multiset.replicate s 1 := by rw [hrep]
  · rw [hfy, hX_eq, ← hA_sp, Multiset.map_add, Multiset.add_cons]
    have hwm : w1 + w2 = mx := by dsimp only [w1, w2]; clear * - hmx4; omega
    rw [hwm]
  · rw [hfz, hY_eq]; simp only [zero_add]
    have hvm : v1 + v2 = my := by dsimp only [v2, v1]; clear * - hA1_sum; omega
    rw [hvm]

/-- Stratum 1 `M1_u2` driver: glues `(mx, my)` (`Odd (mx + my)`) with `u ∈ X2_rem`
    (`T2` closes unconditionally via `edgeAt_of_odd_unique`; `T1` accepts any `HasMultiTreeEdgeAt`). -/

private lemma h3_s1_m1_u2_driver {d p q s mx my u : ℕ} {X Y A B A1 A2 B1 B2 : Multiset ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p)
    (_hmx4 : 4 ≤ mx) (_hmy4 : 4 ≤ my) (hodd_m : Odd (mx + my))
    (hu_odd : Odd u) (hu3 : 3 ≤ u)
    (hX_sum : X.sum = d) (hY_sum : Y.sum = d) (hXY_pq : X.card + Y.card = p + q)
    (hX_eq : X = mx ::ₘ u ::ₘ A.map (2 * ·)) (hY_eq : Y = my ::ₘ B.map (2 * ·))
    (hA_sp : A1 + A2 = A) (hB_sp : B1 + B2 = B)
    (hA_pos : ∀ a ∈ A, 1 ≤ a) (hB_pos : ∀ b ∈ B, 1 ≤ b)
    (hcard1 : A1.card + B1.card = p - 1)
    {w1 v1 : ℕ} (hw1_ge : 1 ≤ w1) (hw1_lt : w1 < mx) (hv1_ge : 1 ≤ v1) (hv1_lt : v1 < my)
    (hbal1 : w1 + 2 * A1.sum = v1 + 2 * B1.sum)
    (ht1 : HasMultiTreeEdgeAt (w1 + 2 * A1.sum) (w1 ::ₘ A1.map (2 * ·)) (v1 ::ₘ B1.map (2 * ·)) w1 v1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = X ∧ fullCycleType z = Y ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hmap_sum : ∀ S : Multiset ℕ, (S.map (2 * ·)).sum = 2 * S.sum := fun S => by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih, mul_add]
  set d1 := w1 + 2 * A1.sum
  set w2 := mx - w1
  set v2 := my - v1
  have hw2_ge : 1 ≤ w2 := by dsimp only [w2]; clear * - hw1_lt; omega
  have hv2_ge : 1 ≤ v2 := by dsimp only [v2]; clear * - hv1_lt; omega
  have hd2_B : w2 + (u ::ₘ A2.map (2 * ·)).sum = d - d1 := by
    have hXs : mx + u + 2 * A1.sum + 2 * A2.sum = d := by
      have h1 : A1.sum + A2.sum = A.sum := by rw [← Multiset.sum_add, hA_sp]
      have h2 : X.sum = mx + u + 2 * A.sum := by rw [hX_eq, Multiset.sum_cons, Multiset.sum_cons, hmap_sum]; clear * -; omega
      clear * - hX_sum h1 h2; omega
    rw [Multiset.sum_cons, hmap_sum]; dsimp only [w2, d1]; clear * - hXs hw1_lt; omega
  have hd2_C : v2 + (B2.map (2 * ·)).sum = d - d1 := by
    have hYs : my + 2 * B1.sum + 2 * B2.sum = d := by
      have h1 : B1.sum + B2.sum = B.sum := by rw [← Multiset.sum_add, hB_sp]
      have h2 : Y.sum = my + 2 * B.sum := by rw [hY_eq, Multiset.sum_cons, hmap_sum]
      clear * - hY_sum h1 h2; omega
    rw [hmap_sum]; dsimp only [v2, d1]; clear * - hYs hv1_lt hbal1; omega
  have hodd_w2v2 : Odd (Int.natAbs ((w2 : ℤ) - (v2 : ℤ))) := by
    have hpar_w1v1 : Even (w1 + v1) := by
      have : (w1 : ℤ) + (v1 : ℤ) = 2 * ((v1 : ℤ) + (B1.sum : ℤ) - (A1.sum : ℤ)) := by
        clear * - hbal1; omega
      refine ⟨v1 + B1.sum - A1.sum, ?_⟩
      clear * - hbal1; omega
    have hodd_sum : Odd (w2 + v2) := by
      rcases hodd_m with ⟨m, hm⟩
      rcases hpar_w1v1 with ⟨k, hk⟩
      refine ⟨m - k, ?_⟩
      dsimp only [w2, v2]; clear * - hm hk hw1_lt hv1_lt; omega
    rcases le_total w2 v2 with hle | hle
    · have habs : Int.natAbs ((w2 : ℤ) - (v2 : ℤ)) = v2 - w2 := by clear * - hle; omega
      rw [habs]; rcases hodd_sum with ⟨m, hm⟩; exact ⟨m - w2, by clear * - hm hle; omega⟩
    · have habs : Int.natAbs ((w2 : ℤ) - (v2 : ℤ)) = w2 - v2 := by clear * - hle; omega
      rw [habs]; rcases hodd_sum with ⟨m, hm⟩; exact ⟨m - v2, by clear * - hm hle; omega⟩
  have ht2 : HasMultiTreeEdgeAt (d - d1) (w2 ::ₘ u ::ₘ A2.map (2 * ·)) (v2 ::ₘ B2.map (2 * ·)) w2 v2 :=
    edgeAt_of_odd_unique hw2_ge hv2_ge hodd_w2v2 hu_odd hu3
      (fun a ha => hA_pos a (by rw [← hA_sp]; exact Multiset.mem_add.mpr (Or.inr ha)))
      (fun b hb => hB_pos b (by rw [← hB_sp]; exact Multiset.mem_add.mpr (Or.inr hb)))
      hd2_B hd2_C
  rcases glue_2edge_multiTree ht1 ht2 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  have hd_sum : d1 + (d - d1) = d := by
    have hXs : mx + u + 2 * A1.sum + 2 * A2.sum = d := by
      have h1 : A1.sum + A2.sum = A.sum := by rw [← Multiset.sum_add, hA_sp]
      have h2 : X.sum = mx + u + 2 * A.sum := by rw [hX_eq, Multiset.sum_cons, Multiset.sum_cons, hmap_sum]; clear * -; omega
      clear * - hX_sum h1 h2; omega
    dsimp only [d1]; clear * - hXs hw1_lt; omega
  refine realizable_cast hd_sum ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · have hc1 : (A1.map (2 * ·)).card + (B1.map (2 * ·)).card + 1 = p := by
      simp [hcard1]; clear * - hp4; omega
    have hc2 : (u ::ₘ A2.map (2 * ·)).card + (B2.map (2 * ·)).card + 1 = q := by
      have hXc : X.card = A1.card + A2.card + 2 := by rw [hX_eq, ← hA_sp]; simp
      have hYc : Y.card = B1.card + B2.card + 1 := by rw [hY_eq, ← hB_sp]; simp
      simp; clear * - hXc hYc hXY_pq hcard1 hp4; omega
    have h1_le : p ≤ d1 := by
      have hA1_1 : 1 * A1.card ≤ A1.sum := multiset_sum_ge_mul_card_comm (fun a ha =>
        hA_pos a (by rw [← hA_sp]; exact Multiset.mem_add.mpr (Or.inl ha)))
      have hB1_1 : 1 * B1.card ≤ B1.sum := multiset_sum_ge_mul_card_comm (fun b hb =>
        hB_pos b (by rw [← hB_sp]; exact Multiset.mem_add.mpr (Or.inl hb)))
      dsimp only [d1]; clear * - hA1_1 hB1_1 hbal1 hcard1 hw1_ge hv1_ge hp4; omega
    have h2_le : q ≤ d - d1 := by
      have hA2_1 : 1 * A2.card ≤ A2.sum := multiset_sum_ge_mul_card_comm (fun a ha =>
        hA_pos a (by rw [← hA_sp]; exact Multiset.mem_add.mpr (Or.inr ha)))
      have hB2_1 : 1 * B2.card ≤ B2.sum := multiset_sum_ge_mul_card_comm (fun b hb =>
        hB_pos b (by rw [← hB_sp]; exact Multiset.mem_add.mpr (Or.inr hb)))
      rw [hmap_sum] at hd2_C; rw [Multiset.sum_cons, hmap_sum] at hd2_B
      have hXc : X.card = A1.card + A2.card + 2 := by rw [hX_eq, ← hA_sp]; simp
      have hYc : Y.card = B1.card + B2.card + 1 := by rw [hY_eq, ← hB_sp]; simp
      clear * - hA2_1 hB2_1 hd2_B hd2_C hXc hYc hXY_pq hcard1 hp4 hw2_ge hv2_ge hu3; omega
    rw [hfx, hc1, hc2]
    have hrep : Multiset.replicate (d1 - p) 1 + Multiset.replicate (d - d1 - q) 1 = Multiset.replicate s 1 := by
      rw [← Multiset.replicate_add]; congr 1; clear * - hd_eq hd_sum h1_le h2_le; omega
    calc (p ::ₘ Multiset.replicate (d1 - p) 1) + (q ::ₘ Multiset.replicate (d - d1 - q) 1)
        = p ::ₘ q ::ₘ (Multiset.replicate (d1 - p) 1 + Multiset.replicate (d - d1 - q) 1) := by
            rw [Multiset.cons_add, Multiset.add_cons]
      _ = p ::ₘ q ::ₘ Multiset.replicate s 1 := by rw [hrep]
  · rw [hfy, hX_eq, ← hA_sp, Multiset.map_add, Multiset.add_cons]
    have hwm : w1 + w2 = mx := by dsimp only [w2]; clear * - hw1_lt; omega
    rw [hwm]
  · rw [hfz, hY_eq, ← hB_sp, Multiset.map_add]
    have hvm : v1 + v2 = my := by dsimp only [v2]; clear * - hv1_lt; omega
    rw [hvm]

/-- Parity A odd-glue driver: glues `(mx = 2*hx, 2*bg)` with `u = 2*hu + 1 ∈ X1_rem` and
    `my = 2*hy + 1 ∈ Y2_rem`, closing BOTH `T1` and `T2` unconditionally via `edgeAt_of_odd_unique`. -/

private lemma h3_s1_odd_glue_A_driver {d p q s hx hy hu bg : ℕ} {X Y A B A1 A2 B1 B2 : Multiset ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p)
    (hhx2 : 2 ≤ hx) (hhy2 : 2 ≤ hy) (hhu1 : 1 ≤ hu) (hbg1 : 1 ≤ bg)
    (hX_sum : X.sum = d) (hY_sum : Y.sum = d) (hXY_pq : X.card + Y.card = p + q)
    (hX_eq : X = (2 * hx) ::ₘ (2 * hu + 1) ::ₘ A.map (2 * ·))
    (hY_eq : Y = (2 * hy + 1) ::ₘ B.map (2 * ·))
    (hbg_mem : bg ∈ B) (hA_sp : A1 + A2 = A) (hB_sp : B1 + B2 = B.erase bg)
    (hA_pos : ∀ a ∈ A, 1 ≤ a) (hB_pos : ∀ b ∈ B, 1 ≤ b)
    (hcard1 : A1.card + B1.card = p - 2)
    (hlo : (hu : ℤ) + 2 - (bg : ℤ) ≤ (B1.sum : ℤ) - (A1.sum : ℤ))
    (hhi : (B1.sum : ℤ) - (A1.sum : ℤ) ≤ (hx : ℤ) + (hu : ℤ) - 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = X ∧ fullCycleType z = Y ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hmap_sum : ∀ S : Multiset ℕ, (S.map (2 * ·)).sum = 2 * S.sum := fun S => by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih, mul_add]
  set D : ℤ := (B1.sum : ℤ) - (A1.sum : ℤ)
  set delta : ℤ := 2 * (D - (hu : ℤ)) - 1
  set w1 : ℕ := if 0 ≤ delta then 1 + delta.toNat else 1
  set v1 : ℕ := if 0 ≤ delta then 1 else 1 + (-delta).toNat
  have hw1_ge : 1 ≤ w1 := by dsimp only [w1]; split_ifs <;> (clear * -; omega)
  have hv1_ge : 1 ≤ v1 := by dsimp only [v1]; split_ifs <;> (clear * -; omega)
  have hw1_lt : w1 < 2 * hx := by
    dsimp only [w1, delta, D]; split_ifs with h0 <;> (clear * - h0 hlo hhi hhx2 hbg1; omega)
  have hv1_lt : v1 < 2 * bg := by
    dsimp only [v1, delta, D]; split_ifs with h0 <;> (clear * - h0 hlo hhi hhx2 hbg1; omega)
  have hbal1 : w1 + (2 * hu + 1) + 2 * A1.sum = v1 + 2 * B1.sum := by
    dsimp only [w1, v1, delta, D]; split_ifs with h0 <;> (clear * - h0; omega)
  set w2 := 2 * hx - w1
  set v2 := 2 * bg - v1
  have hw2_ge : 1 ≤ w2 := by dsimp only [w2]; clear * - hw1_lt; omega
  have hv2_ge : 1 ≤ v2 := by dsimp only [v2]; clear * - hv1_lt; omega
  set d1 := w1 + (2 * hu + 1) + 2 * A1.sum
  have hd1_B : w1 + ((2 * hu + 1) ::ₘ A1.map (2 * ·)).sum = d1 := by
    rw [Multiset.sum_cons, hmap_sum]; dsimp only [d1]; clear * -; omega
  have hd1_C : v1 + (B1.map (2 * ·)).sum = d1 := by
    rw [hmap_sum]; dsimp only [d1]; clear * - hbal1; omega
  have hodd_d1 : Odd (Int.natAbs ((w1 : ℤ) - (v1 : ℤ))) := by
    have hdiff : (w1 : ℤ) - (v1 : ℤ) = delta := by
      dsimp only [w1, v1, delta, D]; split_ifs with h0 <;> (clear * - h0; omega)
    rw [hdiff]; dsimp only [delta]
    rcases le_or_gt 0 (2 * (D - (hu : ℤ)) - 1) with hnn | hneg
    · refine ⟨(D - (hu : ℤ) - 1).toNat, ?_⟩; clear * - hnn; omega
    · refine ⟨((hu : ℤ) - D).toNat, ?_⟩; clear * - hneg; omega
  have hodd_d2 : Odd (Int.natAbs ((w2 : ℤ) - (v2 : ℤ))) := by
    have hdiff : (w2 : ℤ) - (v2 : ℤ) = 2 * ((hx : ℤ) - (bg : ℤ) - D + (hu : ℤ)) + 1 := by
      have hw1' : w1 < 2 * hx := hw1_lt
      have hv1' : v1 < 2 * bg := hv1_lt
      dsimp only [w2, v2, w1, v1, delta, D] at hw1' hv1' ⊢
      split_ifs with h0
      · rw [if_pos h0] at hw1' hv1'; clear * - h0 hw1' hv1'; omega
      · rw [if_neg h0] at hw1' hv1'; clear * - h0 hw1' hv1'; omega
    rw [hdiff]
    set k : ℤ := (hx : ℤ) - (bg : ℤ) - D + (hu : ℤ)
    rcases le_or_gt 0 (2 * k + 1) with hnn | hneg
    · refine ⟨k.toNat, ?_⟩; clear * - hnn; omega
    · refine ⟨(-k - 1).toNat, ?_⟩; clear * - hneg; omega
  have hB_sum_er : bg + B1.sum + B2.sum = B.sum := by
    have h1 : B1.sum + B2.sum = (B.erase bg).sum := by rw [← Multiset.sum_add, hB_sp]
    have h2 : bg + (B.erase bg).sum = B.sum := by rw [← Multiset.sum_cons, Multiset.cons_erase hbg_mem]
    clear * - h1 h2; omega
  have hd2_B : w2 + (A2.map (2 * ·)).sum = d - d1 := by
    have hXs : 2 * hx + (2 * hu + 1) + 2 * A1.sum + 2 * A2.sum = d := by
      have h1 : A1.sum + A2.sum = A.sum := by rw [← Multiset.sum_add, hA_sp]
      have h2 : X.sum = 2 * hx + (2 * hu + 1) + 2 * A.sum := by
        rw [hX_eq, Multiset.sum_cons, Multiset.sum_cons, hmap_sum]; clear * -; omega
      clear * - hX_sum h1 h2; omega
    rw [hmap_sum]; dsimp only [w2, d1]; clear * - hXs hw1_lt; omega
  have hd2_C : v2 + ((2 * hy + 1) ::ₘ B2.map (2 * ·)).sum = d - d1 := by
    have hYs : (2 * hy + 1) + 2 * bg + 2 * B1.sum + 2 * B2.sum = d := by
      have h2 : Y.sum = (2 * hy + 1) + 2 * B.sum := by rw [hY_eq, Multiset.sum_cons, hmap_sum]
      clear * - hY_sum h2 hB_sum_er; omega
    rw [Multiset.sum_cons, hmap_sum]; dsimp only [v2, d1]; clear * - hYs hv1_lt hbal1; omega
  have ht1 : HasMultiTreeEdgeAt d1 (w1 ::ₘ (2 * hu + 1) ::ₘ A1.map (2 * ·)) (v1 ::ₘ B1.map (2 * ·)) w1 v1 :=
    edgeAt_of_odd_unique hw1_ge hv1_ge hodd_d1 ⟨hu, rfl⟩ (by clear * - hhu1; omega)
      (fun a ha => hA_pos a (by rw [← hA_sp]; exact Multiset.mem_add.mpr (Or.inl ha)))
      (fun b hb => hB_pos b (Multiset.mem_of_mem_erase (by rw [← hB_sp]; exact Multiset.mem_add.mpr (Or.inl hb))))
      hd1_B hd1_C
  have hodd_d2_sym : Odd (Int.natAbs ((v2 : ℤ) - (w2 : ℤ))) := by
    have : Int.natAbs ((v2 : ℤ) - (w2 : ℤ)) = Int.natAbs ((w2 : ℤ) - (v2 : ℤ)) := by
      rw [← Int.natAbs_neg]; congr 1; ring
    rw [this]; exact hodd_d2
  have ht2 : HasMultiTreeEdgeAt (d - d1) (w2 ::ₘ A2.map (2 * ·)) (v2 ::ₘ (2 * hy + 1) ::ₘ B2.map (2 * ·)) w2 v2 :=
    edgeAt_symm (edgeAt_of_odd_unique hv2_ge hw2_ge hodd_d2_sym ⟨hy, rfl⟩ (by clear * - hhy2; omega)
      (fun b hb => hB_pos b (Multiset.mem_of_mem_erase (by rw [← hB_sp]; exact Multiset.mem_add.mpr (Or.inr hb))))
      (fun a ha => hA_pos a (by rw [← hA_sp]; exact Multiset.mem_add.mpr (Or.inr ha)))
      hd2_C hd2_B)
  rcases glue_2edge_multiTree ht1 ht2 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  have hd_sum : d1 + (d - d1) = d := by
    have hXs : 2 * hx + (2 * hu + 1) + 2 * A1.sum + 2 * A2.sum = d := by
      have h1 : A1.sum + A2.sum = A.sum := by rw [← Multiset.sum_add, hA_sp]
      have h2 : X.sum = 2 * hx + (2 * hu + 1) + 2 * A.sum := by
        rw [hX_eq, Multiset.sum_cons, Multiset.sum_cons, hmap_sum]; clear * -; omega
      clear * - hX_sum h1 h2; omega
    dsimp only [d1]; clear * - hXs hw1_lt; omega
  refine realizable_cast hd_sum ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · have hc1 : ((2 * hu + 1) ::ₘ A1.map (2 * ·)).card + (B1.map (2 * ·)).card + 1 = p := by
      simp only [Multiset.card_cons, Multiset.card_map]; clear * - hcard1 hp4; omega
    have hc2 : (A2.map (2 * ·)).card + ((2 * hy + 1) ::ₘ B2.map (2 * ·)).card + 1 = q := by
      have hXc : X.card = A1.card + A2.card + 2 := by rw [hX_eq, ← hA_sp]; simp
      have hBc : B.card = 1 + B1.card + B2.card := by
        have h1 : B1.card + B2.card = (B.erase bg).card := by rw [← Multiset.card_add, hB_sp]
        have h2 : B.card = 1 + (B.erase bg).card := by
          have := congrArg Multiset.card (Multiset.cons_erase hbg_mem)
          rw [Multiset.card_cons] at this; clear * - this; omega
        clear * - h1 h2; omega
      have hYc : Y.card = B.card + 1 := by rw [hY_eq]; simp
      simp; clear * - hXc hYc hBc hXY_pq hcard1 hp4; omega
    have h1_le : p ≤ d1 := by
      have hA1_1 : 1 * A1.card ≤ A1.sum := multiset_sum_ge_mul_card_comm (fun a ha =>
        hA_pos a (by rw [← hA_sp]; exact Multiset.mem_add.mpr (Or.inl ha)))
      have hB1_1 : 1 * B1.card ≤ B1.sum := multiset_sum_ge_mul_card_comm (fun b hb =>
        hB_pos b (Multiset.mem_of_mem_erase (by rw [← hB_sp]; exact Multiset.mem_add.mpr (Or.inl hb))))
      dsimp only [d1]; clear * - hA1_1 hB1_1 hbal1 hcard1 hw1_ge hv1_ge hp4 hhu1; omega
    have h2_le : q ≤ d - d1 := by
      have hA2_1 : 1 * A2.card ≤ A2.sum := multiset_sum_ge_mul_card_comm (fun a ha =>
        hA_pos a (by rw [← hA_sp]; exact Multiset.mem_add.mpr (Or.inr ha)))
      have hB2_1 : 1 * B2.card ≤ B2.sum := multiset_sum_ge_mul_card_comm (fun b hb =>
        hB_pos b (Multiset.mem_of_mem_erase (by rw [← hB_sp]; exact Multiset.mem_add.mpr (Or.inr hb))))
      rw [hmap_sum] at hd2_B; rw [Multiset.sum_cons, hmap_sum] at hd2_C
      have hXc : X.card = A1.card + A2.card + 2 := by rw [hX_eq, ← hA_sp]; simp
      have hBc : B.card = 1 + B1.card + B2.card := by
        have h1 : B1.card + B2.card = (B.erase bg).card := by rw [← Multiset.card_add, hB_sp]
        have h2 : B.card = 1 + (B.erase bg).card := by
          have := congrArg Multiset.card (Multiset.cons_erase hbg_mem)
          rw [Multiset.card_cons] at this; clear * - this; omega
        clear * - h1 h2; omega
      have hYc : Y.card = B.card + 1 := by rw [hY_eq]; simp
      clear * - hA2_1 hB2_1 hd2_B hd2_C hXc hYc hBc hXY_pq hcard1 hp4 hw2_ge hv2_ge hhy2; omega
    rw [hfx, hc1, hc2]
    have hrep : Multiset.replicate (d1 - p) 1 + Multiset.replicate (d - d1 - q) 1 = Multiset.replicate s 1 := by
      rw [← Multiset.replicate_add]; congr 1; clear * - hd_eq hd_sum h1_le h2_le; omega
    calc (p ::ₘ Multiset.replicate (d1 - p) 1) + (q ::ₘ Multiset.replicate (d - d1 - q) 1)
        = p ::ₘ q ::ₘ (Multiset.replicate (d1 - p) 1 + Multiset.replicate (d - d1 - q) 1) := by
            rw [Multiset.cons_add, Multiset.add_cons]
      _ = p ::ₘ q ::ₘ Multiset.replicate s 1 := by rw [hrep]
  · rw [hfy, hX_eq, ← hA_sp, Multiset.map_add, Multiset.cons_add]
    have hwm : w1 + w2 = 2 * hx := by dsimp only [w2]; clear * - hw1_lt; omega
    rw [hwm]
  · rw [hfz, hY_eq]
    have hvm : v1 + v2 = 2 * bg := by dsimp only [v2]; clear * - hv1_lt; omega
    rw [hvm, ← Multiset.cons_erase hbg_mem, ← hB_sp, Multiset.map_cons, Multiset.map_add]
    simp only [Multiset.add_cons, Multiset.cons_swap]

/-- Parity A `B = 1^b` helper: closes via `glue_c2k_stars_y_1mt_at_z` given any `E1 ≤ hx ::ₘ A`
    with `2 ≤ E1.card ≤ p` and `p ≤ E1.sum ≤ b + 1`. -/

private lemma h3_s1_pA_B1_1mt_at_z {d p q s hx hy hu b : ℕ} {X Y A E1 E2 : Multiset ℕ}
    (hd_eq : p + q + s = d) (_hp4 : 4 ≤ p)
    (hhx2 : 2 ≤ hx) (hhy2 : 2 ≤ hy) (hhu1 : 1 ≤ hu)
    (hX_sum : X.sum = d) (hY_sum : Y.sum = d) (hXY_pq : X.card + Y.card = p + q)
    (hX_eq : X = (2 * hx) ::ₘ (2 * hu + 1) ::ₘ A.map (2 * ·))
    (hY_eq : Y = (2 * hy + 1) ::ₘ Multiset.replicate b 2)
    (hA_pos : ∀ a ∈ A, 1 ≤ a)
    (hE_sp : E1 + E2 = hx ::ₘ A)
    (hE1_c2 : 2 ≤ E1.card) (hE1_cp : E1.card ≤ p)
    (hE1_lo : p ≤ E1.sum) (hE1_hi : E1.sum ≤ b + 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = X ∧ fullCycleType z = Y ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hmap_sum : ∀ S : Multiset ℕ, (S.map (2 * ·)).sum = 2 * S.sum := fun S => by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih, mul_add]
  have hE_pos : ∀ e ∈ hx ::ₘ A, 1 ≤ e := fun e he => by
    rcases Multiset.mem_cons.mp he with rfl | ha
    · clear * - hhx2; omega
    · exact hA_pos e ha
  have hE1_pos : ∀ e ∈ E1, 1 ≤ e := fun e he => hE_pos e (by rw [← hE_sp]; exact Multiset.mem_add.mpr (Or.inl he))
  have hE2_pos : ∀ e ∈ E2, 1 ≤ e := fun e he => hE_pos e (by rw [← hE_sp]; exact Multiset.mem_add.mpr (Or.inr he))
  set k0 := E1.card
  set L : List ℕ := List.replicate k0 2
  have hL_len : L.length = k0 := List.length_replicate
  have hL_sum : L.sum = 2 * k0 := by simp [L]; ring
  set LE := E1.sort (· ≤ ·)
  have hLE_len : LE.length = k0 := Multiset.length_sort _
  have hLE_coe : (LE : Multiset ℕ) = E1 := Multiset.sort_eq _ _
  have hLE_pos : ∀ x ∈ LE, 1 ≤ x := fun x hx => hE1_pos x ((Multiset.mem_sort _).mp hx)
  set rtot : Fin L.length → ℕ := fun i => LE[i.val]'(by rw [hLE_len, ← hL_len]; exact i.isLt) - 1
  have hrtot_sum : ∑ i : Fin L.length, rtot i = E1.sum - k0 := by
    rw [← List.sum_ofFn]
    have h1 : List.ofFn rtot = LE.map (· - 1) := by
      apply List.ext_getElem
      · simp [hL_len, hLE_len]
      · intro i hi1 hi2; simp [rtot]
    rw [h1]
    have hmap_sub : ∀ (M : List ℕ), (∀ x ∈ M, 1 ≤ x) → (M.map (· - 1)).sum + M.length = M.sum := fun M hM => by
      induction M with
      | nil => simp
      | cons a t ih =>
        have ha := hM a (by simp)
        have ht := ih (fun x hx => hM x (by simp [hx]))
        simp only [List.map_cons, List.sum_cons, List.length_cons]; clear * - ha ht; omega
    have h2 := hmap_sub LE hLE_pos
    have h3 : LE.sum = E1.sum := by rw [← Multiset.sum_coe, hLE_coe]
    rw [hLE_len, h3] at h2; clear * - h2; omega
  have ht1_le : p - k0 ≤ ∑ i : Fin L.length, rtot i := by
    rw [hrtot_sum]; clear * - hE1_lo hE1_cp; omega
  rcases split_fin_fn L.length rtot (p - k0) ht1_le with ⟨r1, r2, hr_eq, hr1_sum⟩
  have hr_tot : (∑ i : Fin L.length, r1 i) + (∑ i : Fin L.length, r2 i) = E1.sum - k0 := by
    rw [← Finset.sum_add_distrib]; simp only [hr_eq]; exact hrtot_sum
  set B2 : Multiset ℕ := (2 * hu + 1) ::ₘ E2.map (2 * ·)
  set c2 : ℕ := b + 1 - E1.sum
  set C2 : Multiset ℕ := Multiset.replicate c2 2
  set v_att : ℕ := 2 * hy - 1
  set d2 : ℕ := v_att + 2 * c2
  have hX_sum_eq : 2 * hx + (2 * hu + 1) + 2 * A.sum = d := by
    rw [← hX_sum, hX_eq, Multiset.sum_cons, Multiset.sum_cons, hmap_sum]; clear * -; omega
  have hY_sum_eq : (2 * hy + 1) + 2 * b = d := by
    rw [← hY_sum, hY_eq, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]; clear * -; omega
  have hE12_sum : E1.sum + E2.sum = hx + A.sum := by
    have := congrArg Multiset.sum hE_sp; simpa using this
  have hB2_sum : B2.sum = d2 := by
    simp only [B2, Multiset.sum_cons, hmap_sum]
    dsimp only [d2, v_att, c2]
    clear * - hX_sum_eq hY_sum_eq hE12_sum hE1_hi hhy2; omega
  have hC2_sum : (v_att ::ₘ C2).sum = d2 := by
    simp only [C2, d2, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]; clear * -; omega
  have ht2 : HasMultiTree d2 B2 (v_att ::ₘ C2) := by
    by_cases hc20 : c2 = 0
    · have hC2_0 : C2 = 0 := by simp [C2, hc20]
      have hd2_v : d2 = v_att := by dsimp only [d2]; rw [hc20]; simp
      rw [hC2_0, ← hd2_v]
      exact hasMultiTree_singleton_right Multiset.cons_ne_zero (fun x hx => by
        rcases Multiset.mem_cons.mp hx with rfl | hx'
        · clear * - hhu1; omega
        · rcases Multiset.mem_map.mp hx' with ⟨e, he, rfl⟩
          have := hE2_pos e he; clear * - this; omega) hB2_sum
    · have hcop : Nat.gcd v_att 2 = 1 := by
        have hv_odd : Odd v_att := ⟨hy - 1, by dsimp only [v_att]; clear * - hhy2; omega⟩
        rcases hv_odd with ⟨m, hm⟩; rw [hm]; simp
      have hgcd1 : (B2 + (v_att ::ₘ C2)).gcd = 1 := by
        refine Nat.dvd_one.mp ?_; rw [← hcop]
        refine Nat.dvd_gcd (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _))))
          (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem
            (Multiset.mem_replicate.mpr ⟨hc20, rfl⟩)))))
      refine universal_multiTree (B2.card + (v_att ::ₘ C2).card) rfl Multiset.cons_ne_zero Multiset.cons_ne_zero
        (fun x hx => by
          rcases Multiset.mem_cons.mp hx with rfl | hx'
          · clear * - hhu1; omega
          · rcases Multiset.mem_map.mp hx' with ⟨e, he, rfl⟩
            have := hE2_pos e he; clear * - this; omega)
        (fun y hy => by
          rcases Multiset.mem_cons.mp hy with rfl | hy'
          · dsimp only [v_att]; clear * - hhy2; omega
          · rw [Multiset.mem_replicate] at hy'; rw [hy'.2]; decide)
        hB2_sum hC2_sum ?_
      rw [hgcd1, one_mul]
      have hE2_1 : 1 * E2.card ≤ E2.sum := multiset_sum_ge_mul_card_comm hE2_pos
      simp only [B2, C2, Multiset.card_cons, Multiset.card_map, Multiset.card_replicate]
      rw [Multiset.sum_cons, hmap_sum] at hB2_sum
      dsimp only [d2, v_att] at hB2_sum ⊢
      clear * - hE2_1 hB2_sum hhy2 hhu1; omega
  have hE1_ge_k0 : k0 ≤ E1.sum := by
    have := multiset_sum_ge_mul_card_comm hE1_pos; simpa [k0] using this
  have hE12_card : k0 + E2.card = 1 + A.card := by
    have := congrArg Multiset.card hE_sp
    simp only [Multiset.card_add, Multiset.card_cons] at this
    dsimp only [k0]; clear * - this; omega
  have hXc : X.card = A.card + 2 := by rw [hX_eq]; simp
  have hYc : Y.card = b + 1 := by rw [hY_eq]; simp
  refine glue_c2k_stars_y_1mt_at_z L (by rw [hL_len]; exact hE1_c2)
    (fun x hx => by rw [List.mem_replicate] at hx; rw [hx.2]) le_rfl r1 r2 hd_eq ?_ ?_ ?_ ?_ ?_ ?_ ht2
  · rw [hL_sum, hr_tot]; dsimp only [d2, v_att, c2]
    clear * - hY_sum_eq hE1_ge_k0 hE1_hi hhy2; omega
  · clear * - hL_len hr1_sum hE1_cp; omega
  · have hr2_sum : ∑ i : Fin L.length, r2 i = E1.sum - p := by
      clear * - hr_tot hr1_sum hE1_lo hE1_cp hE1_ge_k0; omega
    simp only [B2, C2, Multiset.card_cons, Multiset.card_map, Multiset.card_replicate]
    dsimp only [c2]
    clear * - hL_len hr2_sum hXc hYc hXY_pq hE12_card hE1_lo hE1_hi hE1_cp; omega
  · have hE2_1 : 1 * E2.card ≤ E2.sum := multiset_sum_ge_mul_card_comm hE2_pos
    simp only [B2, C2, Multiset.card_cons, Multiset.card_map, Multiset.card_replicate]
    rw [Multiset.sum_cons, hmap_sum] at hB2_sum
    dsimp only [d2, v_att] at hB2_sum ⊢
    clear * - hE2_1 hB2_sum hhy2 hhu1; omega
  · have hlist : List.ofFn (fun i : Fin L.length => L[i.val] + (r1 i + r2 i) * 2) = LE.map (2 * ·) := by
      apply List.ext_getElem
      · simp [hL_len, hLE_len]
      · intro i hi1 hi2
        have hiL : i < L.length := by simpa using hi1
        have hiLE : i < LE.length := by rw [hLE_len, ← hL_len]; exact hiL
        rw [List.getElem_ofFn, hr_eq, List.getElem_map]
        have hLi : L[i]'hiL = 2 := by simp [L]
        have hpos := hLE_pos (LE[i]'hiLE) (List.getElem_mem _)
        dsimp only [rtot]; rw [hLi]; clear * - hpos; omega
    rw [hlist]
    have hE1_map : (Multiset.ofList (LE.map (2 * ·))) = E1.map (2 * ·) := by
      rw [← Multiset.map_coe, hLE_coe]
    rw [hE1_map, hX_eq]
    have hmap_sp : (E1 + E2).map (2 * ·) = (2 * hx) ::ₘ A.map (2 * ·) := by
      rw [hE_sp, Multiset.map_cons]
    calc (2 * hx) ::ₘ (2 * hu + 1) ::ₘ A.map (2 * ·)
        = (2 * hu + 1) ::ₘ ((2 * hx) ::ₘ A.map (2 * ·)) := Multiset.cons_swap _ _ _
      _ = (2 * hu + 1) ::ₘ (E1.map (2 * ·) + E2.map (2 * ·)) := by rw [← hmap_sp, Multiset.map_add]
      _ = E1.map (2 * ·) + ((2 * hu + 1) ::ₘ E2.map (2 * ·)) := by
            rw [Multiset.add_cons]
  · have hL0 : L[0]'(by rw [hL_len]; clear * - hE1_c2; omega) = 2 := by simp [L]
    have hL_coe : (L : Multiset ℕ) = Multiset.replicate k0 2 := rfl
    have hL_er : ((L : Multiset ℕ).erase 2) = Multiset.replicate (k0 - 1) 2 := by
      rw [hL_coe]
      obtain ⟨m, hm⟩ : ∃ m, k0 = m + 1 := ⟨k0 - 1, by clear * - hE1_c2; omega⟩
      rw [hm, Multiset.replicate_succ, Multiset.erase_cons_head]; simp
    rw [hL0, hL_er, hr_tot, hY_eq]
    dsimp only [v_att, C2, c2]
    rw [Multiset.cons_add, add_assoc, ← Multiset.replicate_add, ← Multiset.replicate_add]
    congr 1
    · clear * - hhy2; omega
    · congr 1; clear * - hE1_c2 hE1_ge_k0 hE1_hi; omega

/-- Parity A `B = 1^b` prefix/stars closure when `|X| ≤ p` and `hy - hu + 1 ≤ hx`
    (covers both `u ≥ my` via `c2k_leaf_free_stars_y` and `u < my` via `c2k_leaf_free_prefix_both_stars`). -/

private lemma h3_s1_pA_B1_pref_y {d p q s hx hy hu b : ℕ} {X Y A : Multiset ℕ}
    (hd_eq : p + q + s = d) (hpq : p ≤ q)
    (hhx2 : 2 ≤ hx) (hhy2 : 2 ≤ hy) (hhu1 : 1 ≤ hu) (hA_card : 2 ≤ A.card)
    (hX_sum : X.sum = d) (hY_sum : Y.sum = d) (hXY_pq : X.card + Y.card = p + q)
    (hX_eq : X = (2 * hx) ::ₘ (2 * hu + 1) ::ₘ A.map (2 * ·))
    (hY_eq : Y = (2 * hy + 1) ::ₘ Multiset.replicate b 2)
    (hA_pos : ∀ a ∈ A, 1 ≤ a)
    (hk_le : A.card + 2 ≤ p) (hbound : hy ≤ hx + hu - 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = X ∧ fullCycleType z = Y ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hmap_sum : ∀ S : Multiset ℕ, (S.map (2 * ·)).sum = 2 * S.sum := fun S => by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih, mul_add]
  have hXc : X.card = A.card + 2 := by rw [hX_eq]; simp
  have hYc : Y.card = b + 1 := by rw [hY_eq]; simp
  have hXs : 2 * hx + (2 * hu + 1) + 2 * A.sum = d := by
    rw [← hX_sum, hX_eq, Multiset.sum_cons, Multiset.sum_cons, hmap_sum]; clear * -; omega
  have hYs : (2 * hy + 1) + 2 * b = d := by
    rw [← hY_sum, hY_eq, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]; clear * -; omega
  set k := A.card + 2
  have hk2 : 2 ≤ k := by clear * - hA_card; omega
  have hkp : k ≤ p := hk_le
  set LA := A.sort (· ≤ ·)
  have hLA_len : LA.length = A.card := Multiset.length_sort _
  have hLA_coe : (LA : Multiset ℕ) = A := Multiset.sort_eq _ _
  have hLA_pos : ∀ a ∈ LA, 1 ≤ a := fun a ha => hA_pos a ((Multiset.mem_sort _).mp ha)
  have hmap_sub : ∀ (M : List ℕ), (∀ x ∈ M, 1 ≤ x) → (M.map (· - 1)).sum + M.length = M.sum := fun M hM => by
    induction M with
    | nil => simp
    | cons a t ih =>
      have ha := hM a (by simp); have ht := ih (fun x hx => hM x (by simp [hx]))
      simp only [List.map_cons, List.sum_cons, List.length_cons]; clear * - ha ht; omega
  by_cases hge : hy ≤ hu
  · -- `u ≥ my`: `c2k_leaf_free_stars_y` with `L = (2*hy + 1) :: replicate (k - 1) 2`, `m = 2`!
    set L : List ℕ := (2 * hy + 1) :: List.replicate (k - 1) 2
    have hL_len : L.length = k := by simp [L]; clear * - hk2; omega
    have hL_sum : L.sum = (2 * hy + 1) + 2 * (k - 1) := by simp [L]; clear * -; omega
    set rtot : Fin L.length → ℕ := fun i =>
      if h0 : i.val = 0 then hu - hy
      else if h1 : i.val = 1 then hx - 1
      else LA[i.val - 2]'(by have hi : i.val < L.length := i.isLt; rw [hLA_len]; clear * - hi hL_len h0 h1; omega) - 1
    have hrtot_sum : ∑ i : Fin L.length, rtot i = (p - k) + (q - k) := by
      rw [← List.sum_ofFn]
      have hlist : List.ofFn rtot = (hu - hy) :: (hx - 1) :: LA.map (· - 1) := by
        apply List.ext_getElem
        · simp [hL_len, hLA_len]
        · intro i hi1 hi2
          rw [List.getElem_ofFn]
          rcases i with _ | j
          · simp [rtot]
          · rcases j with _ | m
            · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
              dsimp only [rtot]; rw [dif_neg (by omega), dif_pos rfl]
            · simp only [List.getElem_cons_succ, List.getElem_map]
              dsimp only [rtot]; rw [dif_neg (by omega), dif_neg (by omega)]; rfl
      rw [hlist, List.sum_cons, List.sum_cons]
      have h2 := hmap_sub LA hLA_pos
      have h3 : LA.sum = A.sum := by rw [← Multiset.sum_coe, hLA_coe]
      rw [hLA_len, h3] at h2
      clear * - h2 hXs hYs hge hXc hYc hXY_pq hkp hpq hhx2; omega
    have ht1_le : p - k ≤ ∑ i : Fin L.length, rtot i := by rw [hrtot_sum]; clear * -; omega
    rcases split_fin_fn L.length rtot (p - k) ht1_le with ⟨r1, r2, hr_eq, hr1_sum⟩
    have hr_tot : (∑ i : Fin L.length, r1 i) + (∑ i : Fin L.length, r2 i) = (p - k) + (q - k) := by
      rw [← Finset.sum_add_distrib]; simp only [hr_eq]; exact hrtot_sum
    rcases c2k_leaf_free_stars_y L (by rw [hL_len]; exact hk2)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · clear * - hhy2; omega
          · rw [List.mem_replicate] at hx'; rw [hx'.2])
        le_rfl r1 r2 with
      ⟨x, y, z, _, _, hxyz, htr, hfx, hfy, hfz, _, _, _, _, _, _⟩
    have hd_cast : L.sum + ((∑ i : Fin L.length, r1 i) + (∑ i : Fin L.length, r2 i)) * 2 = d := by
      rw [hL_sum, hr_tot]; clear * - hYs hXc hYc hXY_pq hkp hpq hk2; omega
    refine realizable_cast hd_cast ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
    · rw [hfx]
      have hp_e : L.length + ∑ i : Fin L.length, r1 i = p := by clear * - hL_len hr1_sum hkp; omega
      have hq_e : L.length + ∑ i : Fin L.length, r2 i = q := by clear * - hL_len hr_tot hr1_sum hkp hpq; omega
      have hs_e : L.sum - 2 * L.length + ((∑ i : Fin L.length, r1 i) + (∑ i : Fin L.length, r2 i)) * (2 - 1) = s := by
        rw [hL_sum, hr_tot]; clear * - hd_eq hL_len hYs hXc hYc hXY_pq hkp hpq hk2 hhy2; omega
      rw [hp_e, hq_e, hs_e]
    · rw [hfy]
      have hlist : List.ofFn (fun i : Fin L.length => L[i.val] + (r1 i + r2 i) * 2) =
          (2 * hu + 1) :: (2 * hx) :: LA.map (2 * ·) := by
        apply List.ext_getElem
        · simp [hL_len, hLA_len]
        · intro i hi1 hi2
          have hiL : i < L.length := by rw [List.length_ofFn] at hi1; exact hi1
          rw [List.getElem_ofFn, hr_eq]
          rcases i with _ | j
          · simp [L, rtot]; clear * - hge; omega
          · rcases j with _ | m
            · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
              have hL1 : L[1]'hiL = 2 := by simp [L]
              rw [hL1]; dsimp only [rtot]; rw [dif_neg (by omega), dif_pos rfl]; clear * - hhx2; omega
            · simp only [List.getElem_cons_succ, List.getElem_map]
              have hLm : L[m + 2]'hiL = 2 := by
                simp only [L, List.getElem_cons_succ, List.getElem_replicate]
              have hmLA : m < LA.length := by rw [hLA_len]; clear * - hiL hL_len; omega
              have hpos := hLA_pos (LA[m]'hmLA) (List.getElem_mem _)
              rw [hLm]; dsimp only [rtot]; rw [dif_neg (by omega), dif_neg (by omega)]
              change 2 + (LA[m]'hmLA - 1) * 2 = 2 * LA[m]'hmLA; clear * - hpos; omega
      rw [hlist]
      have h1 : Multiset.ofList ((2 * hu + 1) :: (2 * hx) :: LA.map (2 * ·)) =
          (2 * hu + 1) ::ₘ (2 * hx) ::ₘ A.map (2 * ·) := by
        change (2 * hu + 1) ::ₘ (2 * hx) ::ₘ (Multiset.ofList (LA.map (2 * ·))) = _
        rw [← Multiset.map_coe, hLA_coe]
      rw [h1, hX_eq, Multiset.cons_swap]
    · rw [hfz, hr_tot, hY_eq]
      change ((2 * hy + 1) ::ₘ Multiset.replicate (k - 1) 2) + Multiset.replicate ((p - k) + (q - k)) 2 = _
      rw [Multiset.cons_add, ← Multiset.replicate_add]
      congr 2; clear * - hXc hYc hXY_pq hkp hpq hk2; omega
  · -- `u < my` and `hy ≤ hx + hu - 1`: `c2k_leaf_free_prefix_both_stars` (swapped)!
    -- `Y0 = (2*hy + 1) :: replicate (k - 1) 2`, `Z0 = (2*hu + 1) :: replicate (k - 2) 2 ++ [2 + 2*(hy - hu)]`, `r0 = 2*(hy - hu)`!
    push Not at hge
    set Y0 : List ℕ := (2 * hy + 1) :: List.replicate (k - 1) 2
    set Z0 : List ℕ := (2 * hu + 1) :: List.replicate (k - 2) 2 ++ [2 + 2 * (hy - hu)]
    have hY0_len : Y0.length = k := by simp [Y0]; clear * - hk2; omega
    have hZ0_len : Z0.length = k := by simp [Z0]; clear * - hk2; omega
    have hY0_sum : Y0.sum = (2 * hy + 1) + 2 * (k - 1) := by simp [Y0]; clear * -; omega
    have hZ0_sum : Z0.sum = (2 * hy + 1) + 2 * (k - 1) := by
      simp [Z0]; clear * - hge hk2; omega
    have hY0_2 : ∀ x ∈ Y0, 2 ≤ x := fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · clear * - hhy2; omega
      · rw [List.mem_replicate] at hx'; rw [hx'.2]
    have hZ0_2 : ∀ y ∈ Z0, 2 ≤ y := fun y hy' => by
      rw [List.mem_append] at hy'
      rcases hy' with h1 | h2
      · rcases List.mem_cons.mp h1 with rfl | h1'
        · clear * - hhu1; omega
        · rw [List.mem_replicate] at h1'; rw [h1'.2]
      · simp at h2; clear * - h2; omega
    have hpref : ∀ i : Fin Y0.length,
        let Qprev : ℤ := ∑ j : Fin Y0.length, if j.val < i.val then (Z0[j.val]'(by rw [hZ0_len, ← hY0_len]; exact j.isLt) : ℤ) - (Y0[j.val] : ℤ) else 0
        let Qcur : ℤ := Qprev + ((Z0[i.val]'(by rw [hZ0_len, ← hY0_len]; exact i.isLt) : ℤ) - (Y0[i.val] : ℤ))
        0 ≤ ((2 * (hy - hu) : ℕ) : ℤ) + Qcur ∧ ((2 * (hy - hu) : ℕ) : ℤ) + Qprev ≤ (Y0[i.val] : ℤ) - 2 := by
      intro i
      have hterm : ∀ j : Fin Y0.length,
          (Z0[j.val]'(by rw [hZ0_len, ← hY0_len]; exact j.isLt) : ℤ) - (Y0[j.val] : ℤ) =
          if j.val = 0 then -((2 * (hy - hu) : ℕ) : ℤ)
          else if j.val = k - 1 then ((2 * (hy - hu) : ℕ) : ℤ) else 0 := fun j => by
        have hjlt : j.val < k := by rw [← hY0_len]; exact j.isLt
        rcases Nat.eq_zero_or_pos j.val with hj0 | hjp
        · simp only [hj0, ↓reduceIte]
          have hY00 : Y0[0]'(by rw [hY0_len]; clear * - hk2; omega) = 2 * hy + 1 := by simp [Y0]
          have hZ00 : Z0[0]'(by rw [hZ0_len]; clear * - hk2; omega) = 2 * hu + 1 := by simp [Z0]
          rw [hY00, hZ00]; clear * - hge; omega
        · have hjne0 : j.val ≠ 0 := by clear * - hjp; omega
          rw [if_neg hjne0]
          have hYj : Y0[j.val] = 2 := by
            obtain ⟨m, hm⟩ : ∃ m, j.val = m + 1 := ⟨j.val - 1, by clear * - hjp; omega⟩
            simp [Y0, hm]
          by_cases hjlast : j.val = k - 1
          · rw [if_pos hjlast, hYj]
            have hZj : Z0[j.val]'(by rw [hZ0_len, ← hY0_len]; exact j.isLt) = 2 + 2 * (hy - hu) := by
              have hlen1 : ((2 * hu + 1) :: List.replicate (k - 2) 2).length = k - 1 := by simp; clear * - hk2; omega
              dsimp only [Z0]; rw [List.getElem_append_right (by rw [hlen1]; exact le_of_eq hjlast.symm)]
              have hidx : j.val - ((2 * hu + 1) :: List.replicate (k - 2) 2).length = 0 := by rw [hlen1, hjlast]; simp
              simp only [hidx, List.getElem_singleton]
            rw [hZj]; clear * -; omega
          · rw [if_neg hjlast, hYj]
            have hZj : Z0[j.val]'(by rw [hZ0_len, ← hY0_len]; exact j.isLt) = 2 := by
              have hlen1 : ((2 * hu + 1) :: List.replicate (k - 2) 2).length = k - 1 := by simp; clear * - hk2; omega
              dsimp only [Z0]; rw [List.getElem_append_left (by rw [hlen1]; clear * - hjlt hjlast; omega)]
              obtain ⟨m, hm⟩ : ∃ m, j.val = m + 1 := ⟨j.val - 1, by clear * - hjp; omega⟩
              simp [hm]
            rw [hZj]; clear * -; omega
      have hQprev : (∑ j : Fin Y0.length, if j.val < i.val then
            (Z0[j.val]'(by rw [hZ0_len, ← hY0_len]; exact j.isLt) : ℤ) - (Y0[j.val] : ℤ) else 0) =
          if i.val = 0 then 0 else -((2 * (hy - hu) : ℕ) : ℤ) := by
        rcases Nat.eq_zero_or_pos i.val with hi0 | hip
        · simp [hi0]
        · rw [if_neg (by clear * - hip; omega)]
          have h0lt : (0 : ℕ) < Y0.length := by rw [hY0_len]; clear * - hk2; omega
          let j0 : Fin Y0.length := ⟨0, h0lt⟩
          rw [Finset.sum_eq_single j0]
          · simp [j0, hip, hterm j0]
          · intro j _ hjne
            have hjpos : 0 < j.val := Nat.pos_of_ne_zero fun h => hjne (Fin.ext h)
            by_cases hlt : j.val < i.val
            · rw [if_pos hlt, hterm j, if_neg (by clear * - hjpos; omega), if_neg (by
                have hi : i.val < Y0.length := i.isLt; clear * - hlt hi hY0_len; omega)]
            · rw [if_neg hlt]
          · intro h; exact absurd (Finset.mem_univ j0) h
      dsimp only
      rw [hQprev, hterm i]
      rcases Nat.eq_zero_or_pos i.val with hi0 | hip
      · have hY00 : Y0[i.val] = 2 * hy + 1 := by simp [Y0, hi0]
        rw [if_pos hi0, if_pos hi0, hY00]; clear * - hge hhu1; omega
      · have hine0 : i.val ≠ 0 := by clear * - hip; omega
        have hYi : Y0[i.val] = 2 := by
          obtain ⟨m, hm⟩ : ∃ m, i.val = m + 1 := ⟨i.val - 1, by clear * - hip; omega⟩
          simp [Y0, hm]
        rw [if_neg hine0, if_neg hine0, hYi]
        split_ifs <;> (clear * -; omega)
    set rtot : Fin Y0.length → ℕ := fun i =>
      if h0 : i.val = 0 then 0
      else if hl : i.val = k - 1 then hx - 1 - (hy - hu)
      else LA[i.val - 1]'(by have hi : i.val < Y0.length := i.isLt; rw [hLA_len]; clear * - hi hY0_len h0 hl; omega) - 1
    have hrtot_sum : ∑ i : Fin Y0.length, rtot i = (p - k) + (q - k) := by
      rw [← List.sum_ofFn]
      have hlist : List.ofFn rtot = 0 :: LA.map (· - 1) ++ [hx - 1 - (hy - hu)] := by
        apply List.ext_getElem
        · simp [hY0_len, hLA_len]
        · intro i hi1 hi2
          have hiY : i < Y0.length := by rw [List.length_ofFn] at hi1; exact hi1
          rw [List.getElem_ofFn]
          rcases Nat.eq_zero_or_pos i with rfl | hip
          · simp [rtot]
          · by_cases hlast : i = k - 1
            · subst hlast
              have hlen1 : (0 :: LA.map (· - 1)).length = k - 1 := by simp [hLA_len]; clear * -; omega
              rw [List.getElem_append_right (by rw [hlen1])]
              simp [rtot, hlen1, show k - 1 ≠ 0 by clear * - hk2; omega]
            · have hlt : i < k - 1 := by clear * - hiY hY0_len hlast; omega
              have hlen1 : (0 :: LA.map (· - 1)).length = k - 1 := by simp [hLA_len]; clear * -; omega
              rw [List.getElem_append_left (by rw [hlen1]; exact hlt)]
              obtain ⟨m, hm⟩ : ∃ m, i = m + 1 := ⟨i - 1, by clear * - hip; omega⟩
              subst hm
              simp only [List.getElem_cons_succ, List.getElem_map]
              dsimp only [rtot]; rw [dif_neg (by omega), dif_neg hlast]; rfl
      rw [hlist, List.sum_append, List.sum_cons, List.sum_singleton, zero_add]
      have h2 := hmap_sub LA hLA_pos
      have h3 : LA.sum = A.sum := by rw [← Multiset.sum_coe, hLA_coe]
      rw [hLA_len, h3] at h2
      clear * - h2 hXs hYs hge hbound hXc hYc hXY_pq hkp hpq hhx2; omega
    have ht1_le : p - k ≤ ∑ i : Fin Y0.length, rtot i := by rw [hrtot_sum]; clear * -; omega
    rcases split_fin_fn Y0.length rtot (p - k) ht1_le with ⟨rz1, rz2, hrz_eq, hrz1_sum⟩
    have hrz_tot : (∑ i : Fin Y0.length, rz1 i) + (∑ i : Fin Y0.length, rz2 i) = (p - k) + (q - k) := by
      rw [← Finset.sum_add_distrib]; simp only [hrz_eq]; exact hrtot_sum
    have hEdge := c2k_leaf_free_prefix_both_stars Y0 Z0 (by rw [hY0_len]; exact hk2)
      (by rw [hY0_len, hZ0_len]) hY0_2 hZ0_2 (by rw [hY0_sum, hZ0_sum])
      ((2 * (hy - hu) : ℕ) : ℤ) (Nat.cast_nonneg _) hpref
      (mb := 2) (mc := 2) le_rfl le_rfl rz1 rz2 (fun _ => 0) (fun _ => 0)
      ⟨0, by rw [hY0_len]; clear * - hk2; omega⟩
    rcases hEdge with ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
    have hd_cast : Y0.sum + ((∑ i, rz1 i) + (∑ i, rz2 i)) * 2 +
        ((∑ _ : Fin Y0.length, (0 : ℕ)) + (∑ _ : Fin Y0.length, (0 : ℕ))) * 2 = d := by
      simp only [Finset.sum_const_zero, add_zero, zero_mul, hY0_sum, hrz_tot]
      clear * - hYs hXc hYc hXY_pq hkp hpq hk2; omega
    refine ch_H1_realizable_swap_bc (realizable_cast hd_cast ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩)
    · rw [hfx]; simp only [Finset.sum_const_zero, add_zero, zero_mul]
      have hp_e : Y0.length + ∑ i, rz1 i = p := by clear * - hY0_len hrz1_sum hkp; omega
      have hq_e : Y0.length + ∑ i, rz2 i = q := by clear * - hY0_len hrz_tot hrz1_sum hkp hpq; omega
      have hs_e : Y0.sum - 2 * Y0.length + ((∑ i, rz1 i) + (∑ i, rz2 i)) * (2 - 1) = s := by
        rw [hY0_sum, hrz_tot]; clear * - hd_eq hY0_len hYs hXc hYc hXY_pq hkp hpq hk2 hhy2; omega
      rw [hp_e, hq_e, hs_e]
    · rw [hfy]; simp only [zero_mul, add_zero, hrz_tot]
      have hY0_fn : List.ofFn (fun i : Fin Y0.length => Y0[i.val]) = Y0 :=
        List.ext_getElem List.length_ofFn (fun _ _ _ => by rw [List.getElem_ofFn])
      rw [hY0_fn, hY_eq]
      change ((2 * hy + 1) ::ₘ Multiset.replicate (k - 1) 2) + Multiset.replicate ((p - k) + (q - k)) 2 = _
      rw [Multiset.cons_add, ← Multiset.replicate_add]
      congr 2; clear * - hXc hYc hXY_pq hkp hpq hk2; omega
    · rw [hfz]; simp only [Finset.sum_const_zero, add_zero, Multiset.replicate_zero]
      have hZ_list : List.ofFn (fun i : Fin Y0.length => Z0[i.val]'(by rw [hZ0_len, ← hY0_len]; exact i.isLt) + (rz1 i + rz2 i) * 2) =
          (2 * hu + 1) :: LA.map (2 * ·) ++ [2 * hx] := by
        apply List.ext_getElem
        · simp [hY0_len, hLA_len]
        · intro i hi1 hi2
          have hiY : i < Y0.length := by rw [List.length_ofFn] at hi1; exact hi1
          rw [List.getElem_ofFn, hrz_eq]
          rcases Nat.eq_zero_or_pos i with rfl | hip
          · simp [Z0, rtot]
          · by_cases hlast : i = k - 1
            · subst hlast
              have hlen1 : ((2 * hu + 1) :: List.replicate (k - 2) 2).length = k - 1 := by simp; clear * - hk2; omega
              have hlen2 : ((2 * hu + 1) :: LA.map (2 * ·)).length = k - 1 := by simp [hLA_len]; clear * -; omega
              dsimp only [Z0]
              rw [List.getElem_append_right (by rw [hlen1]), List.getElem_append_right (by rw [hlen2])]
              simp only [hlen1, hlen2, Nat.sub_self, List.getElem_singleton]
              dsimp only [rtot]; rw [dif_neg (by clear * - hk2; omega), dif_pos rfl]
              clear * - hbound hge hhx2; omega
            · have hlt : i < k - 1 := by clear * - hiY hY0_len hlast; omega
              have hlen1 : ((2 * hu + 1) :: List.replicate (k - 2) 2).length = k - 1 := by simp; clear * - hk2; omega
              have hlen2 : ((2 * hu + 1) :: LA.map (2 * ·)).length = k - 1 := by simp [hLA_len]; clear * -; omega
              dsimp only [Z0]
              rw [List.getElem_append_left (by rw [hlen1]; exact hlt), List.getElem_append_left (by rw [hlen2]; exact hlt)]
              obtain ⟨m, hm⟩ : ∃ m, i = m + 1 := ⟨i - 1, by clear * - hip; omega⟩
              subst hm
              have hpos := hLA_pos (LA[m]'(by rw [hLA_len]; clear * - hlt; omega)) (List.getElem_mem _)
              simp only [List.getElem_cons_succ, List.getElem_replicate, List.getElem_map]
              dsimp only [rtot]; rw [dif_neg (by clear * -; omega), dif_neg hlast]
              simp only [Nat.add_sub_cancel]; clear * - hpos; omega
      rw [hZ_list]
      have h1 : Multiset.ofList ((2 * hu + 1) :: LA.map (2 * ·) ++ [2 * hx]) =
          (2 * hx) ::ₘ (2 * hu + 1) ::ₘ A.map (2 * ·) := by
        rw [Multiset.coe_eq_coe.mpr (List.perm_append_singleton (2 * hx) ((2 * hu + 1) :: LA.map (2 * ·)))]
        change (2 * hx) ::ₘ (2 * hu + 1) ::ₘ Multiset.ofList (LA.map (2 * ·)) = _
        rw [← Multiset.map_coe, hLA_coe]
      rw [h1, hX_eq]

private lemma h3_s1_pA_B1_pref_z_A1 {d p q s hx hy hu b : ℕ} {X Y A : Multiset ℕ}
    (hd_eq : p + q + s = d) (hpq : p ≤ q)
    (hhx2 : 2 ≤ hx) (_hhy2 : 2 ≤ hy) (hhu1 : 1 ≤ hu) (hb3 : 3 ≤ b)
    (hX_sum : X.sum = d) (hY_sum : Y.sum = d) (hXY_pq : X.card + Y.card = p + q)
    (hX_eq : X = (2 * hx) ::ₘ (2 * hu + 1) ::ₘ A.map (2 * ·))
    (hY_eq : Y = (2 * hy + 1) ::ₘ Multiset.replicate b 2)
    (hA_all1 : ∀ a ∈ A, a = 1) (hb_le : b + 1 ≤ p) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = X ∧ fullCycleType z = Y ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hmap_sum : ∀ S : Multiset ℕ, (S.map (2 * ·)).sum = 2 * S.sum := fun S => by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih, mul_add]
  have hA_rep : A = Multiset.replicate A.card 1 := Multiset.eq_replicate.mpr ⟨rfl, hA_all1⟩
  have hA_sum : A.sum = A.card := by rw [hA_rep]; simp
  have hXc : X.card = A.card + 2 := by rw [hX_eq]; simp
  have hYc : Y.card = b + 1 := by rw [hY_eq]; simp
  have hXs : 2 * hx + (2 * hu + 1) + 2 * A.card = d := by
    rw [← hX_sum, hX_eq, Multiset.sum_cons, Multiset.sum_cons, hmap_sum, hA_sum]; clear * -; omega
  have hYs : (2 * hy + 1) + 2 * b = d := by
    rw [← hY_sum, hY_eq, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]; clear * -; omega
  set k := b + 1
  have hk2 : 2 ≤ k := by clear * - hb3; omega
  set my0 := 2 * hu + 2 * hx - 1
  set Y0 : List ℕ := my0 :: List.replicate b 2
  set Z0 : List ℕ := (2 * hu + 1) :: List.replicate (b - 1) 2 ++ [2 * hx]
  have hY0_len : Y0.length = k := by simp [Y0, k]
  have hZ0_len : Z0.length = k := by simp [Z0, k]; clear * - hb3; omega
  have hY0_sum : Y0.sum = my0 + 2 * b := by simp [Y0]; clear * -; omega
  have hZ0_sum : Z0.sum = my0 + 2 * b := by simp [Z0, my0]; clear * - hhx2 hhu1 hb3; omega
  have hY0_2 : ∀ x ∈ Y0, 2 ≤ x := fun x hx' => by
    rcases List.mem_cons.mp hx' with rfl | h'
    · dsimp only [my0]; clear * - hhx2 hhu1; omega
    · rw [List.mem_replicate] at h'; rw [h'.2]
  have hZ0_2 : ∀ y ∈ Z0, 2 ≤ y := fun y hy' => by
    rw [List.mem_append] at hy'
    rcases hy' with h1 | h2
    · rcases List.mem_cons.mp h1 with rfl | h1'
      · clear * - hhu1; omega
      · rw [List.mem_replicate] at h1'; rw [h1'.2]
    · simp at h2; clear * - h2 hhx2; omega
  have hpref : ∀ i : Fin Y0.length,
      let Qprev : ℤ := ∑ j : Fin Y0.length, if j.val < i.val then (Z0[j.val]'(by rw [hZ0_len, ← hY0_len]; exact j.isLt) : ℤ) - (Y0[j.val] : ℤ) else 0
      let Qcur : ℤ := Qprev + ((Z0[i.val]'(by rw [hZ0_len, ← hY0_len]; exact i.isLt) : ℤ) - (Y0[i.val] : ℤ))
      0 ≤ ((2 * hx - 2 : ℕ) : ℤ) + Qcur ∧ ((2 * hx - 2 : ℕ) : ℤ) + Qprev ≤ (Y0[i.val] : ℤ) - 2 := by
    intro i
    have hterm : ∀ j : Fin Y0.length,
        (Z0[j.val]'(by rw [hZ0_len, ← hY0_len]; exact j.isLt) : ℤ) - (Y0[j.val] : ℤ) =
        if j.val = 0 then -((2 * hx - 2 : ℕ) : ℤ)
        else if j.val = b then ((2 * hx - 2 : ℕ) : ℤ) else 0 := fun j => by
      have hjlt : j.val < k := by rw [← hY0_len]; exact j.isLt
      rcases Nat.eq_zero_or_pos j.val with hj0 | hjp
      · simp only [hj0, ↓reduceIte]
        have hY00 : Y0[0]'(by rw [hY0_len]; clear * - hk2; omega) = my0 := by simp [Y0]
        have hZ00 : Z0[0]'(by rw [hZ0_len]; clear * - hk2; omega) = 2 * hu + 1 := by simp [Z0]
        rw [hY00, hZ00]; dsimp only [my0]; clear * - hhx2 hhu1; omega
      · rw [if_neg (by clear * - hjp; omega)]
        have hYj : Y0[j.val] = 2 := by
          obtain ⟨m, hm⟩ : ∃ m, j.val = m + 1 := ⟨j.val - 1, by clear * - hjp; omega⟩
          simp [Y0, hm]
        by_cases hjlast : j.val = b
        · rw [if_pos hjlast, hYj]
          have hlen1 : ((2 * hu + 1) :: List.replicate (b - 1) 2).length = b := by simp; clear * - hb3; omega
          have hZj : Z0[j.val]'(by rw [hZ0_len, ← hY0_len]; exact j.isLt) = 2 * hx := by
            dsimp only [Z0]; rw [List.getElem_append_right (by rw [hlen1]; exact le_of_eq hjlast.symm)]
            simp [hlen1, hjlast]
          rw [hZj]; clear * - hhx2; omega
        · rw [if_neg hjlast, hYj]
          have hlen1 : ((2 * hu + 1) :: List.replicate (b - 1) 2).length = b := by simp; clear * - hb3; omega
          have hZj : Z0[j.val]'(by rw [hZ0_len, ← hY0_len]; exact j.isLt) = 2 := by
            dsimp only [Z0]; rw [List.getElem_append_left (by rw [hlen1]; clear * - hjlt hjlast; omega)]
            obtain ⟨m, hm⟩ : ∃ m, j.val = m + 1 := ⟨j.val - 1, by clear * - hjp; omega⟩
            simp [hm]
          rw [hZj]; clear * -; omega
    have hQprev : (∑ j : Fin Y0.length, if j.val < i.val then
          (Z0[j.val]'(by rw [hZ0_len, ← hY0_len]; exact j.isLt) : ℤ) - (Y0[j.val] : ℤ) else 0) =
        if i.val = 0 then 0 else -((2 * hx - 2 : ℕ) : ℤ) := by
      rcases Nat.eq_zero_or_pos i.val with hi0 | hip
      · simp [hi0]
      · rw [if_neg (by clear * - hip; omega)]
        let j0 : Fin Y0.length := ⟨0, by rw [hY0_len]; clear * - hk2; omega⟩
        rw [Finset.sum_eq_single j0]
        · simp [j0, hip, hterm j0]
        · intro j _ hjne
          have hjpos : 0 < j.val := Nat.pos_of_ne_zero fun h => hjne (Fin.ext h)
          by_cases hlt : j.val < i.val
          · rw [if_pos hlt, hterm j, if_neg (by clear * - hjpos; omega), if_neg (by
              have hi : i.val < Y0.length := i.isLt; clear * - hlt hi hY0_len; omega)]
          · rw [if_neg hlt]
        · intro h; exact absurd (Finset.mem_univ j0) h
    dsimp only
    rw [hQprev, hterm i]
    rcases Nat.eq_zero_or_pos i.val with hi0 | hip
    · have hY00 : Y0[i.val] = my0 := by simp [Y0, hi0]
      rw [if_pos hi0, if_pos hi0, hY00]; dsimp only [my0]; clear * - hhx2 hhu1; omega
    · have hYi : Y0[i.val] = 2 := by
        obtain ⟨m, hm⟩ : ∃ m, i.val = m + 1 := ⟨i.val - 1, by clear * - hip; omega⟩
        simp [Y0, hm]
      rw [if_neg (by clear * - hip; omega), if_neg (by clear * - hip; omega), hYi]
      split_ifs <;> (clear * -; omega)
  set ry1 : Fin Y0.length → ℕ := fun i => if i.val = 0 then p - k else 0
  set ry2 : Fin Y0.length → ℕ := fun i => if i.val = 0 then q - k else 0
  have hry1_sum : ∑ i : Fin Y0.length, ry1 i = p - k := by
    let j0 : Fin Y0.length := ⟨0, by rw [hY0_len]; clear * - hk2; omega⟩
    rw [Finset.sum_eq_single j0]
    · simp [ry1, j0]
    · intro j _ hjne; dsimp only [ry1]; rw [if_neg (fun h => hjne (Fin.ext h))]
    · intro h; exact absurd (Finset.mem_univ j0) h
  have hry2_sum : ∑ i : Fin Y0.length, ry2 i = q - k := by
    let j0 : Fin Y0.length := ⟨0, by rw [hY0_len]; clear * - hk2; omega⟩
    rw [Finset.sum_eq_single j0]
    · simp [ry2, j0]
    · intro j _ hjne; dsimp only [ry2]; rw [if_neg (fun h => hjne (Fin.ext h))]
    · intro h; exact absurd (Finset.mem_univ j0) h
  have hEdge := c2k_leaf_free_prefix_both_stars Y0 Z0 (by rw [hY0_len]; exact hk2)
    (by rw [hY0_len, hZ0_len]) hY0_2 hZ0_2 (by rw [hY0_sum, hZ0_sum])
    ((2 * hx - 2 : ℕ) : ℤ) (Nat.cast_nonneg _) hpref
    (mb := 2) (mc := 2) le_rfl le_rfl (fun _ => 0) (fun _ => 0) ry1 ry2
    ⟨0, by rw [hY0_len]; clear * - hk2; omega⟩
  rcases hEdge with ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
  have hA_ge : (p - k) + (q - k) + (b - 1) = A.card := by
    clear * - hXc hYc hXY_pq hb_le hpq hb3; dsimp only [k]; omega
  have hd_cast : Y0.sum + ((∑ _ : Fin Y0.length, (0 : ℕ)) + (∑ _ : Fin Y0.length, (0 : ℕ))) * 2 +
      ((∑ i, ry1 i) + (∑ i, ry2 i)) * 2 = d := by
    simp only [Finset.sum_const_zero, add_zero, zero_mul, hY0_sum, hry1_sum, hry2_sum]
    dsimp only [my0]; clear * - hXs hA_ge hhx2 hhu1 hb3; omega
  refine ch_H1_realizable_swap_bc (realizable_cast hd_cast ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩)
  · rw [hfx]; simp only [Finset.sum_const_zero, add_zero, zero_mul]
    have hp_e : Y0.length + ∑ i, ry1 i = p := by clear * - hY0_len hry1_sum hb_le; dsimp only [k] at hY0_len; omega
    have hq_e : Y0.length + ∑ i, ry2 i = q := by clear * - hY0_len hry2_sum hb_le hpq; dsimp only [k] at hY0_len; omega
    have hs_e : Y0.sum - 2 * Y0.length + ((∑ i, ry1 i) + (∑ i, ry2 i)) * (2 - 1) = s := by
      rw [hY0_sum, hry1_sum, hry2_sum]; dsimp only [my0, k] at hY0_len ⊢
      clear * - hd_eq hY0_len hXs hA_ge hhx2 hhu1 hb3 hb_le hpq; omega
    rw [hp_e, hq_e, hs_e]
  · rw [hfy]; simp only [Finset.sum_const_zero, add_zero, Multiset.replicate_zero]
    have hY_list : List.ofFn (fun i : Fin Y0.length => Y0[i.val] + (ry1 i + ry2 i) * 2) =
        (2 * hy + 1) :: List.replicate b 2 := by
      apply List.ext_getElem
      · simp [hY0_len, k]
      · intro i hi1 hi2
        rw [List.getElem_ofFn]
        rcases Nat.eq_zero_or_pos i with rfl | hip
        · simp only [Y0, ry1, ry2, ↓reduceIte, List.getElem_cons_zero]
          dsimp only [my0]; clear * - hXs hYs hA_ge hhx2 hhu1 hb3; omega
        · obtain ⟨m, hm⟩ : ∃ m, i = m + 1 := ⟨i - 1, by clear * - hip; omega⟩
          subst hm; simp [Y0, ry1, ry2]
    rw [hY_list, hY_eq]; rfl
  · rw [hfz]; simp only [zero_mul, add_zero, hry1_sum, hry2_sum]
    have hZ0_fn : List.ofFn (fun i : Fin Y0.length => Z0[i.val]'(by rw [hZ0_len, ← hY0_len]; exact i.isLt)) = Z0 :=
      List.ext_getElem (by rw [List.length_ofFn, hY0_len, hZ0_len]) (fun _ _ _ => by rw [List.getElem_ofFn])
    rw [hZ0_fn, hX_eq, hA_rep, Multiset.map_replicate, mul_one]
    have hZ0_ms : (Z0 : Multiset ℕ) = (2 * hx) ::ₘ (2 * hu + 1) ::ₘ Multiset.replicate (b - 1) 2 := by
      dsimp only [Z0]
      rw [Multiset.coe_eq_coe.mpr (List.perm_append_singleton (2 * hx) ((2 * hu + 1) :: List.replicate (b - 1) 2))]
      rfl
    rw [hZ0_ms, Multiset.cons_add, Multiset.cons_add, ← Multiset.replicate_add]
    congr 3; clear * - hA_ge; omega

/-- Parity A `B = 1^b` helper: closes via `M1_u2` with exact `A1 ⊆ A`, `B1 = 1^{p - 1 - A1.card}`
    given `1 ≤ A1.card ≤ p - 2`, `p - 1 - A1.card ≤ b`, and `p - 1 ≤ A1.sum ≤ hy + p - 2 - A1.card`. -/

private lemma h3_s1_pA_B1_m1u2 {d p q s hx hy hu b : ℕ} {X Y A A1 A2 : Multiset ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p)
    (hhx2 : 2 ≤ hx) (hhy2 : 2 ≤ hy) (hhu1 : 1 ≤ hu)
    (hX_sum : X.sum = d) (hY_sum : Y.sum = d) (hXY_pq : X.card + Y.card = p + q)
    (hX_eq : X = (2 * hx) ::ₘ (2 * hu + 1) ::ₘ A.map (2 * ·))
    (hY_eq : Y = (2 * hy + 1) ::ₘ Multiset.replicate b 2)
    (hA_pos : ∀ a ∈ A, 1 ≤ a) (hA_sp : A1 + A2 = A)
    (hA1_pos : 1 ≤ A1.card) (hA1_le : A1.card ≤ p - 2) (hb_ge : p - 1 - A1.card ≤ b)
    (hlo : p - 1 ≤ A1.sum) (hhi : A1.sum ≤ hy + p - 2 - A1.card) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = X ∧ fullCycleType z = Y ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set b1 := p - 1 - A1.card
  set B : Multiset ℕ := Multiset.replicate b 1
  set B1 : Multiset ℕ := Multiset.replicate b1 1
  set B2 : Multiset ℕ := Multiset.replicate (b - b1) 1
  have hB_sp : B1 + B2 = B := by
    rw [← Multiset.replicate_add]; congr 1; clear * - hb_ge; omega
  have hY_eq' : Y = (2 * hy + 1) ::ₘ B.map (2 * ·) := by
    rw [hY_eq]; simp [B]
  have hb1_pos : 1 ≤ b1 := by dsimp only [b1]; clear * - hA1_le hp4; omega
  have hB1_sum : B1.sum = b1 := by simp [B1]
  have hA1_gt_b1 : b1 < A1.sum := by dsimp only [b1]; clear * - hlo hA1_pos hp4; omega
  set w1 := 1
  set v1 := 1 + 2 * (A1.sum - b1)
  have hv1_lt : v1 < 2 * hy + 1 := by
    dsimp only [v1, b1]; clear * - hhi hA1_gt_b1 hA1_le hp4; omega
  have hbal1 : w1 + 2 * A1.sum = v1 + 2 * B1.sum := by
    rw [hB1_sum]; dsimp only [w1, v1]; clear * - hA1_gt_b1; omega
  have hmap_sum : ∀ S : Multiset ℕ, (S.map (2 * ·)).sum = 2 * S.sum := fun S => by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih, mul_add]
  refine h3_s1_m1_u2_driver hd_eq hp4 (by clear * - hhx2; omega) (by clear * - hhy2; omega)
    ⟨hx + hy, by ring⟩ ⟨hu, rfl⟩ (by clear * - hhu1; omega) hX_sum hY_sum hXY_pq hX_eq hY_eq'
    hA_sp hB_sp hA_pos (fun _ h => by rw [Multiset.mem_replicate] at h; rw [h.2])
    (by simp only [B1, Multiset.card_replicate]; dsimp only [b1]; clear * - hA1_le hp4; omega)
    le_rfl (by clear * - hhx2; omega) (by dsimp only [v1]; clear * -; omega) hv1_lt hbal1 ?_
  refine edgeAt_of_r_scaled_exact le_rfl le_rfl (by dsimp only [v1]; clear * -; omega)
    (by dsimp only [w1, v1]; clear * - hA1_gt_b1; omega)
    (Multiset.card_pos.mp hA1_pos) (Multiset.card_pos.mp (by rw [Multiset.card_replicate]; clear * - hb1_pos; omega))
    (fun a ha => hA_pos a (by rw [← hA_sp]; exact Multiset.mem_add.mpr (Or.inl ha)))
    (fun _ hb => by rw [Multiset.mem_replicate] at hb; rw [hb.2])
    (by rw [hmap_sum]) (by rw [hmap_sum]; exact hbal1.symm) ?_
  intro g _ _ hgmem
  have hg1 : g = 1 := Nat.dvd_one.mp (hgmem 1 (Multiset.mem_add.mpr (Or.inr
    (Multiset.mem_replicate.mpr ⟨by clear * - hb1_pos; omega, rfl⟩))))
  rw [hg1, one_mul]
  simp only [B1, Multiset.card_replicate]
  have h1 : A1.card + b1 = p - 1 := by dsimp only [b1]; clear * - hA1_le hp4; omega
  rw [h1]; exact le_trans hlo (le_max_left _ _)

private lemma multiset_split_minSum_le {M S R : Multiset ℕ} {k : ℕ}
    (hsp : M = S + R) (hS : S = ((M.sort (· ≤ ·)).take k : Multiset ℕ)) :
    ∀ x ∈ S, ∀ y ∈ R, x ≤ y := by
  set L := M.sort (· ≤ ·)
  have hL : (L : Multiset ℕ) = (L.take k : Multiset ℕ) + (L.drop k : Multiset ℕ) := by
    conv_lhs => rw [← List.take_append_drop k L]
    exact Multiset.coe_add (L.take k) (L.drop k)
  have hR : R = (L.drop k : Multiset ℕ) := by
    apply add_left_cancel (a := (L.take k : Multiset ℕ))
    rw [← hL, ← hS, ← hsp]; exact (Multiset.sort_eq _ _).symm
  have hpw : L.Pairwise (· ≤ ·) := Multiset.pairwise_sort M (· ≤ ·)
  rw [← List.take_append_drop k L, List.pairwise_append] at hpw
  intro x hx y hy
  rw [hS, Multiset.mem_coe] at hx
  rw [hR, Multiset.mem_coe] at hy
  exact hpw.2.2 x hx y hy

private lemma exists_first_maxSum_ge {M : Multiset ℕ} {lo hi target : ℕ}
    (hle : lo ≤ hi) (hhi : hi ≤ M.card) (ht : target ≤ maxSum (M.sort (· ≤ ·)) hi) :
    ∃ k, lo ≤ k ∧ k ≤ hi ∧ target ≤ maxSum (M.sort (· ≤ ·)) k ∧
      (lo < k → maxSum (M.sort (· ≤ ·)) (k - 1) < target) := by
  induction hlen : hi - lo generalizing hi with
  | zero =>
    have heq : hi = lo := by clear * - hlen hle; omega
    rw [heq] at ht ⊢
    exact ⟨lo, le_rfl, le_rfl, ht, fun h => by clear * - h; omega⟩
  | succ m ih =>
    have hlt : lo < hi := by clear * - hlen hle; omega
    by_cases hprev : target ≤ maxSum (M.sort (· ≤ ·)) (hi - 1)
    · rcases ih (by clear * - hlt; omega) (by clear * - hhi; omega) hprev (by clear * - hlen hlt; omega) with
        ⟨k, hklo, hkhi, hkt, hkmin⟩
      exact ⟨k, hklo, by clear * - hkhi; omega, hkt, hkmin⟩
    · push Not at hprev
      exact ⟨hi, hle, le_rfl, ht, fun _ => hprev⟩

private lemma ms_maxSum_succ_le_add_max {M : Multiset ℕ} {k w : ℕ}
    (hk : k + 1 ≤ M.card) (hle : ∀ x ∈ M, x ≤ w) :
    maxSum (M.sort (· ≤ ·)) (k + 1) ≤ maxSum (M.sort (· ≤ ·)) k + w := by
  exact maxSum_succ_le_add_max (L := M.sort (· ≤ ·)) (by rw [Multiset.length_sort]; clear * - hk; omega)
    (fun x hx => hle x ((Multiset.mem_sort _).mp hx))

/-- Helper: for any `{1, 2}`-multiset `M` with `1 ∈ M` and `2 ∈ M`, if `minSum M (k + 1) ≥ maxSum M k + 1`
    with `1 ≤ k` and `k + 1 ≤ M.card`, then either `M.card = k + 1` or `M.count 1 = 1`. -/

private lemma one_two_min_sub_max_ge_one {M : Multiset ℕ} {k : ℕ}
    (hk_pos : 1 ≤ k) (hk : k + 1 ≤ M.card) (hM12 : ∀ x ∈ M, x = 1 ∨ x = 2)
    (h1 : 1 ∈ M) (h2 : 2 ∈ M)
    (hdiff : maxSum (M.sort (· ≤ ·)) k + 1 ≤ minSum (M.sort (· ≤ ·)) (k + 1)) :
    M.card = k + 1 ∨ M.count 1 = 1 := by
  by_contra hne
  push Not at hne
  rcases hne with ⟨hcard_ne, hc1_ne⟩
  have hc1_ge1 : 1 ≤ M.count 1 := Multiset.count_pos.mpr h1
  have hc1_ge2 : 2 ≤ M.count 1 := by clear * - hc1_ge1 hc1_ne; omega
  have hcard_ge : k + 2 ≤ M.card := by clear * - hk hcard_ne; omega
  set c1 := M.count 1
  set c2 := M.count 2
  have hM_eq : M = Multiset.replicate c1 1 + Multiset.replicate c2 2 := by
    ext x
    rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
    by_cases hx1 : x = 1
    · subst hx1; simp [c1]
    · by_cases hx2 : x = 2
      · subst hx2; simp [c2]
      · simp only [if_neg (Ne.symm hx1), if_neg (Ne.symm hx2), add_zero]
        exact Multiset.count_eq_zero.mpr (fun hmem => by rcases hM12 x hmem with rfl | rfl <;> contradiction)
  have hc12 : c1 + c2 = M.card := by
    have := congrArg Multiset.card hM_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; exact this.symm
  by_cases hkc2 : k ≤ c2
  · have hSmax_le : Multiset.replicate k 2 ≤ M := by
      rw [hM_eq]; exact le_trans (Multiset.le_iff_count.mpr fun x => by
        simp only [Multiset.count_replicate]; split_ifs <;> (clear * - hkc2; omega)) (Multiset.le_add_left _ _)
    have hmax_ge : 2 * k ≤ maxSum (M.sort (· ≤ ·)) k := by
      have := submultiset_sum_le_maxSum hSmax_le (Multiset.card_replicate k 2)
      simp only [Multiset.sum_replicate, smul_eq_mul] at this; clear * - this; omega
    have hSmin_le : Multiset.replicate 2 1 + Multiset.replicate (k - 1) 2 ≤ M := by
      rw [hM_eq]
      exact add_le_add
        (Multiset.le_iff_count.mpr fun x => by simp only [Multiset.count_replicate]; split_ifs <;> (clear * - hc1_ge2; omega))
        (Multiset.le_iff_count.mpr fun x => by simp only [Multiset.count_replicate]; split_ifs <;> (clear * - hkc2; omega))
    have hmin_le : minSum (M.sort (· ≤ ·)) (k + 1) ≤ 2 * k := by
      have hcard_s : (Multiset.replicate 2 1 + Multiset.replicate (k - 1) 2).card = k + 1 := by
        simp; clear * - hk_pos; omega
      have := minSum_le_submultiset_sum0 hSmin_le hcard_s
      simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this
      clear * - this hk_pos; omega
    clear * - hdiff hmax_ge hmin_le; omega
  · push Not at hkc2
    have hSmax_le : Multiset.replicate (k - c2) 1 + Multiset.replicate c2 2 ≤ M := by
      rw [hM_eq]
      exact add_le_add
        (Multiset.le_iff_count.mpr fun x => by simp only [Multiset.count_replicate]; split_ifs <;> (clear * - hc12 hcard_ge hkc2; omega))
        le_rfl
    have hmax_ge : k + c2 ≤ maxSum (M.sort (· ≤ ·)) k := by
      have hcard_s : (Multiset.replicate (k - c2) 1 + Multiset.replicate c2 2).card = k := by
        simp; clear * - hkc2; omega
      have := submultiset_sum_le_maxSum hSmax_le hcard_s
      simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this
      clear * - this hkc2; omega
    set t1 := min (k + 1) c1
    have ht1_le_c1 : t1 ≤ c1 := min_le_right _ _
    have ht2_le_c2 : k + 1 - t1 ≤ c2 := by dsimp only [t1]; clear * - hc12 hcard_ge; omega
    have hSmin_le : Multiset.replicate t1 1 + Multiset.replicate (k + 1 - t1) 2 ≤ M := by
      rw [hM_eq]
      exact add_le_add
        (Multiset.le_iff_count.mpr fun x => by simp only [Multiset.count_replicate]; split_ifs <;> (clear * - ht1_le_c1; omega))
        (Multiset.le_iff_count.mpr fun x => by simp only [Multiset.count_replicate]; split_ifs <;> (clear * - ht2_le_c2; omega))
    have hmin_le : minSum (M.sort (· ≤ ·)) (k + 1) ≤ k + c2 := by
      have hcard_s : (Multiset.replicate t1 1 + Multiset.replicate (k + 1 - t1) 2).card = k + 1 := by
        simp; dsimp only [t1]; clear * -; omega
      have := minSum_le_submultiset_sum0 hSmin_le hcard_s
      simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this
      have hc2_pos : 1 ≤ c2 := Multiset.count_pos.mpr h2
      dsimp only [t1] at this; clear * - this hc12 hcard_ge hc2_pos; omega
    clear * - hdiff hmax_ge hmin_le; omega

private lemma h3_s1_pA_B1 {d p q s hx hy hu b : ℕ} {X Y A : Multiset ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hhx2 : 2 ≤ hx) (hhy2 : 2 ≤ hy) (hhu1 : 1 ≤ hu) (hhu_lt : hu < hx)
    (hA_card : 2 ≤ A.card) (hb3 : 3 ≤ b)
    (hX_sum : X.sum = d) (hY_sum : Y.sum = d) (hXY_pq : X.card + Y.card = p + q)
    (hX_eq : X = (2 * hx) ::ₘ (2 * hu + 1) ::ₘ A.map (2 * ·))
    (hY_eq : Y = (2 * hy + 1) ::ₘ Multiset.replicate b 2)
    (hA_pos : ∀ a ∈ A, 1 ≤ a) (hA_le_hx : ∀ a ∈ A, a ≤ hx)
    (hno_sX : p - 1 ≤ b → hx ≤ p - 1)
    (hno_sY : p - 1 ≤ A.card → hy ≤ minSum (A.sort (· ≤ ·)) (p - 1))
    (hno_og : (maxSum (List.replicate (b - 1) 1) ((p - 2) - ((p - 2) - (b - 1))) : ℤ) -
        (minSum (A.sort (· ≤ ·)) ((p - 2) - (b - 1)) : ℤ) < (hu : ℤ) + 1 ∨
      ∃ k0, (p - 2) - (b - 1) ≤ k0 ∧ k0 < min A.card (p - 2) ∧
        (hx : ℤ) + (hu : ℤ) - 1 < ((p - 2 - k0 : ℕ) : ℤ) - (maxSum (A.sort (· ≤ ·)) k0 : ℤ) ∧
        ((p - 2 - (k0 + 1) : ℕ) : ℤ) - (minSum (A.sort (· ≤ ·)) (k0 + 1) : ℤ) < (hu : ℤ) + 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = X ∧ fullCycleType z = Y ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hmap_sum : ∀ S : Multiset ℕ, (S.map (2 * ·)).sum = 2 * S.sum := fun S => by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih, mul_add]
  have hXc : X.card = A.card + 2 := by rw [hX_eq]; simp
  have hYc : Y.card = b + 1 := by rw [hY_eq]; simp
  have hAb_card : A.card + b = p + q - 3 := by clear * - hXc hYc hXY_pq hp4; omega
  have hsum_eq : hx + hu + A.sum = hy + b := by
    have hXs : 2 * hx + (2 * hu + 1) + 2 * A.sum = d := by
      rw [← hX_sum, hX_eq, Multiset.sum_cons, Multiset.sum_cons, hmap_sum]; clear * -; omega
    have hYs : (2 * hy + 1) + 2 * b = d := by
      rw [← hY_sum, hY_eq, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]; clear * -; omega
    clear * - hXs hYs; omega
  have hmax_rep1 : ∀ m n : ℕ, m ≤ n → maxSum (List.replicate n 1) m = m := fun m n hmn => by
    simp [maxSum, List.drop_replicate]; clear * - hmn; omega
  have hmax_all : ∀ M : Multiset ℕ, maxSum (M.sort (· ≤ ·)) M.card = M.sum := fun M => by
    rcases multiset_split_maxSum M M.card le_rfl with ⟨S, R, hsp, hSc, hSs, _, _⟩
    have hR0 : R = 0 := Multiset.card_eq_zero.mp (by
      have := congrArg Multiset.card hsp; rw [Multiset.card_add, hSc] at this; clear * - this; omega)
    rw [hR0, add_zero] at hsp; rw [← hSs, ← hsp]
  have hA_head_le : ∀ a ∈ A, (A.sort (· ≤ ·))[0]'(by rw [Multiset.length_sort]; clear * - hA_card; omega) ≤ a := fun a ha => by
    have hpw := Multiset.pairwise_sort A (· ≤ ·)
    have hmem : a ∈ A.sort (· ≤ ·) := (Multiset.mem_sort _).mpr ha
    rcases List.getElem_of_mem hmem with ⟨idx, hidx, rfl⟩
    rcases Nat.eq_zero_or_pos idx with rfl | hpos
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hpw 0 idx _ hidx hpos
  have hA_head_mem : (A.sort (· ≤ ·))[0]'(by rw [Multiset.length_sort]; clear * - hA_card; omega) ∈ A :=
    (Multiset.mem_sort _).mp (List.getElem_mem _)
  -- Subcase 1: `|X| ≤ p` (`A.card ≤ p - 2`)
  by_cases hA_le_p2 : A.card ≤ p - 2
  · by_cases hpref : hy ≤ hx + hu - 1
    · exact h3_s1_pA_B1_pref_y hd_eq hpq hhx2 hhy2 hhu1 hA_card hX_sum hY_sum hXY_pq
        hX_eq hY_eq hA_pos (by clear * - hA_le_p2 hp4; omega) hpref
    · push Not at hpref
      have hb_ge_p1 : p - 1 ≤ b := by clear * - hA_le_p2 hAb_card hpq hp4; omega
      have hAsum_ge_b : b ≤ A.sum := by clear * - hsum_eq hpref; omega
      have hhx_le_p1 : hx ≤ p - 1 := hno_sX hb_ge_p1
      by_cases hb_eq : b = p - 1
      · have hA_eq_p2 : A.card = p - 2 := by clear * - hb_eq hAb_card hA_le_p2 hpq hp4; omega
        have hsub0 : p - 2 - (b - 1) = 0 := by clear * - hb_eq hp4; omega
        rcases hno_og with hulo | ⟨k0, _, hk0_lt, hLk0, hUk1⟩
        · rw [hsub0, Nat.sub_zero, minSum_zero, hmax_rep1 (p - 2) (b - 1) (by clear * - hb_eq hp4; omega)] at hulo
          have hhy_ge_A : A.sum ≤ hy := by clear * - hulo hsum_eq hb_eq hhx2 hhu_lt hp4; omega
          exact h3_s1_pA_B1_m1u2 (A1 := A) (A2 := 0) hd_eq hp4 hhx2 hhy2 hhu1 hX_sum hY_sum hXY_pq
            hX_eq hY_eq hA_pos (add_zero _) (by clear * - hA_card; omega) hA_le_p2
            (by clear * - hb_eq hA_eq_p2 hp4; omega) (by clear * - hAsum_ge_b hb_eq; omega)
            (by rw [hA_eq_p2]; clear * - hhy_ge_A hp4; omega)
        · -- `b = p - 1`, `A.card = p - 2`, and JUMP at `k0`.
          have hk0_ltA : k0 < A.card := lt_of_lt_of_le hk0_lt (min_le_left _ _)
          have hk0_ltp : k0 < p - 2 := lt_of_lt_of_le hk0_lt (min_le_right _ _)
          have hamin_ge : hx - 1 ≤ (A.sort (· ≤ ·))[0]'(by rw [Multiset.length_sort]; clear * - hA_card; omega) := by
            have h1 := minSum_succ_le_head_add_maxSum (k := k0) (Multiset.pairwise_sort A (· ≤ ·))
              (by rw [Multiset.length_sort]; exact hk0_ltA)
            clear * - hLk0 hUk1 h1 hk0_ltp; omega
          have hA_ge_amin : ∀ a ∈ A, hx - 1 ≤ a := fun a ha => le_trans hamin_ge (hA_head_le a ha)
          have hhx_le_p3 : hx + hu ≤ p - 2 := by clear * - hLk0; omega
          rcases exists_first_maxSum_ge (M := A) (lo := 1) (hi := A.card) (target := p - 1)
              (by clear * - hA_card; omega) le_rfl (by rw [hmax_all A]; clear * - hAsum_ge_b hb_eq; omega) with
            ⟨k1, hk1_1, hk1_le, hmaxA_ge, hmaxA_min⟩
          rcases multiset_split_maxSum A k1 hk1_le with ⟨A1, A2, hA12, hA1c, hA1s, _, _⟩
          have hA12_s : A1.sum + A2.sum = A.sum := by
            have := congrArg Multiset.sum hA12; rw [Multiset.sum_add] at this; exact this.symm
          have hA2_c : A2.card = p - 2 - k1 := by
            have := congrArg Multiset.card hA12; rw [Multiset.card_add, hA1c, hA_eq_p2] at this; clear * - this; omega
          by_cases hspec : p = 5 ∧ hx = 2 ∧ A = 2 ::ₘ 1 ::ₘ {1}
          · rcases hspec with ⟨hp5_eq, hhx2_eq, hA_sp⟩
            refine h3_s1_pA_B1_1mt_at_z (E1 := 2 ::ₘ 2 ::ₘ {1}) (E2 := {1})
              hd_eq hp4 hhx2 hhy2 hhu1 hX_sum hY_sum hXY_pq hX_eq hY_eq hA_pos ?_
              (by decide) (by rw [hp5_eq]; decide) (by rw [hp5_eq]; decide) (by rw [hb_eq, hp5_eq]; decide)
            rw [hhx2_eq, hA_sp]
            simp only [Multiset.cons_add, Multiset.singleton_add]
          have hA1_hi : A1.sum ≤ hy + p - 2 - k1 := by
            by_cases hk1_eq1 : k1 = 1
            · subst hk1_eq1
              have hle1 : A1.sum ≤ A1.card * hx := multiset_sum_le_mul_card (fun a ha =>
                hA_le_hx a (by rw [hA12]; exact Multiset.mem_add.mpr (Or.inl ha)))
              rw [hA1c, one_mul] at hle1; clear * - hle1 hhx_le_p1 hhy2; omega
            · by_cases hhx3 : 3 ≤ hx
              · have hA2_sum : 2 * A2.card ≤ A2.sum := multiset_sum_ge_mul_card_comm (fun a ha => by
                  have := hA_ge_amin a (by rw [hA12]; exact Multiset.mem_add.mpr (Or.inr ha))
                  clear * - this hhx3; omega)
                have hk1_prev : 2 * (k1 - 1) ≤ p - 2 := by
                  have hlt := hmaxA_min (by clear * - hk1_1 hk1_eq1; omega)
                  rcases multiset_split_maxSum A (k1 - 1) (by clear * - hk1_le; omega) with ⟨S, _, hsp, hSc, hSs, _, _⟩
                  have hS_ge : 2 * S.card ≤ S.sum := multiset_sum_ge_mul_card_comm (fun a ha => by
                    have := hA_ge_amin a (by rw [hsp]; exact Multiset.mem_add.mpr (Or.inl ha))
                    clear * - this hhx3; omega)
                  rw [hSc, hSs] at hS_ge; clear * - hS_ge hlt; omega
                clear * - hsum_eq hb_eq hhx3 hhu1 hA12_s hA2_sum hA2_c hk1_prev hk1_1 hk1_le hA_eq_p2 hp4; omega
              · have hhx_eq2 : hx = 2 := by clear * - hhx2 hhx3; omega
                have hhu_eq1 : hu = 1 := by clear * - hhu1 hhu_lt hhx_eq2; omega
                have hp5 : 5 ≤ p := by clear * - hhx_le_p3 hhx_eq2 hhu_eq1; omega
                have hA12_vals : ∀ a ∈ A, a = 1 ∨ a = 2 := fun a ha => by
                  have h1 := hA_pos a ha; have h2 := hA_le_hx a ha; clear * - h1 h2 hhx_eq2; omega
                have h2A : 2 ∈ A := by
                  by_contra hno2
                  have h1 : A.sum ≤ A.card * 1 := multiset_sum_le_mul_card (fun a ha =>
                    le_of_eq ((hA12_vals a ha).resolve_right fun h => hno2 (h ▸ ha)))
                  rw [mul_one, hA_eq_p2] at h1; clear * - h1 hAsum_ge_b hb_eq hp4; omega
                have hA_c1_le1 : A.count 1 ≤ 1 := by
                  by_cases h1A : 1 ∈ A
                  · have hdiff : maxSum (A.sort (· ≤ ·)) k0 + 1 ≤ minSum (A.sort (· ≤ ·)) (k0 + 1) := by
                      clear * - hLk0 hUk1 hhx_eq2 hhu_eq1; omega
                    have hne_c : A.card ≠ k0 + 1 := by
                      clear * - hLk0 hhx_eq2 hhu_eq1 hA_eq_p2; omega
                    by_cases hk0_pos : 1 ≤ k0
                    · exact le_of_eq ((one_two_min_sub_max_ge_one hk0_pos (by clear * - hk0_lt; omega) hA12_vals h1A h2A hdiff).resolve_left hne_c)
                    · have hk0_0 : k0 = 0 := by clear * - hk0_pos; omega
                      have hmin1 : minSum (A.sort (· ≤ ·)) 1 ≤ 1 := by
                        have := minSum_le_submultiset_sum0 (Multiset.singleton_le.mpr h1A) (Multiset.card_singleton 1)
                        simpa using this
                      rw [hk0_0] at hUk1; simp only [zero_add] at hUk1
                      have hp_eq5 : p = 5 := by clear * - hUk1 hmin1 hhu_eq1 hp5; omega
                      have hA_c3 : A.card = 3 := by clear * - hA_eq_p2 hp_eq5; omega
                      have hr : A = Multiset.replicate (A.count 1) 1 + Multiset.replicate (A.count 2) 2 := by
                        ext x; rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
                        by_cases h1x : x = 1
                        · subst h1x; simp
                        · by_cases h2x : x = 2
                          · subst h2x; simp
                          · simp only [if_neg (Ne.symm h1x), if_neg (Ne.symm h2x), add_zero]
                            exact Multiset.count_eq_zero.mpr fun h => by rcases hA12_vals x h with rfl | rfl <;> contradiction
                      have hc12 : A.count 1 + A.count 2 = 3 := by
                        have := congrArg Multiset.card hr
                        simp only [Multiset.card_add, Multiset.card_replicate, hA_c3] at this; exact this.symm
                      have hc2_pos : 1 ≤ A.count 2 := Multiset.count_pos.mpr h2A
                      by_contra hgt1
                      have hc1_2 : A.count 1 = 2 := by clear * - hc12 hc2_pos hgt1; omega
                      have hc2_1 : A.count 2 = 1 := by clear * - hc12 hc1_2; omega
                      rw [hc1_2, hc2_1] at hr
                      exact hspec ⟨hp_eq5, hhx_eq2, by rw [hr]; decide⟩
                  · rw [Multiset.count_eq_zero.mpr h1A]; exact Nat.zero_le _
                have hc2_ge : p - 3 ≤ A.count 2 := by
                  have hr : A = Multiset.replicate (A.count 1) 1 + Multiset.replicate (A.count 2) 2 := by
                    ext x; rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
                    by_cases h1x : x = 1
                    · subst h1x; simp
                    · by_cases h2x : x = 2
                      · subst h2x; simp
                      · simp only [if_neg (Ne.symm h1x), if_neg (Ne.symm h2x), add_zero]
                        exact Multiset.count_eq_zero.mpr fun h => by rcases hA12_vals x h with rfl | rfl <;> contradiction
                  have := congrArg Multiset.card hr
                  simp only [Multiset.card_add, Multiset.card_replicate, hA_eq_p2] at this
                  clear * - this hA_c1_le1 hp5; omega
                have hA2_c1 : A2.count 1 ≤ 1 :=
                  le_trans (Multiset.count_le_of_le 1 (by rw [hA12]; exact Multiset.le_add_left _ _)) hA_c1_le1
                have hA2_sum : 2 * A2.card - 1 ≤ A2.sum := by
                  by_cases h1in : 1 ∈ A2
                  · have h1 := multiset_sum_ge_mul_card_comm (m := A2.erase 1) (fun a ha => by
                      rcases hA12_vals a (by rw [hA12]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_of_mem_erase ha))) with rfl | rfl
                      · exfalso; have := Multiset.count_pos.mpr ha; rw [Multiset.count_erase_self] at this; clear * - this hA2_c1; omega
                      · exact le_rfl)
                    have h2 : A2.sum = 1 + (A2.erase 1).sum := by rw [← Multiset.sum_cons, Multiset.cons_erase h1in]
                    have h3 : (A2.erase 1).card = A2.card - 1 := by rw [Multiset.card_erase_of_mem h1in]; rfl
                    rw [h3] at h1; clear * - h1 h2; omega
                  · have h1 := multiset_sum_ge_mul_card_comm (m := A2) (fun a ha => by
                      rcases hA12_vals a (by rw [hA12]; exact Multiset.mem_add.mpr (Or.inr ha)) with rfl | rfl
                      · exact absurd ha h1in
                      · exact le_rfl)
                    clear * - h1; omega
                have h2k1_le : 2 * k1 ≤ p := by
                  have hlt := hmaxA_min (by clear * - hk1_1 hk1_eq1; omega)
                  have hle : Multiset.replicate (k1 - 1) 2 ≤ A := Multiset.le_iff_count.mpr fun x => by
                    simp only [Multiset.count_replicate]; split_ifs with h
                    · subst h; clear * - hk1_le hA_eq_p2 hc2_ge hk1_1 hp5; omega
                    · exact Nat.zero_le _
                  have hge := submultiset_sum_le_maxSum hle (Multiset.card_replicate (k1 - 1) 2)
                  simp only [Multiset.sum_replicate, smul_eq_mul] at hge
                  clear * - hlt hge hk1_1; omega
                clear * - hsum_eq hb_eq hhx_eq2 hhu_eq1 hA12_s hA2_sum hA2_c h2k1_le hk1_le hA_eq_p2 hp5; omega
          exact h3_s1_pA_B1_m1u2 hd_eq hp4 hhx2 hhy2 hhu1 hX_sum hY_sum hXY_pq
            hX_eq hY_eq hA_pos hA12.symm (by rw [hA1c]; exact hk1_1)
            (by rw [hA1c]; clear * - hk1_le hA_eq_p2; omega)
            (by rw [hA1c]; clear * - hb_eq hp4; omega)
            (by rw [hA1s]; exact hmaxA_ge) (by rw [hA1c]; exact hA1_hi)
      · have hb_ge_p : p ≤ b := by clear * - hb_ge_p1 hb_eq; omega
        set E := hx ::ₘ A
        have hE_c : E.card = A.card + 1 := by simp [E]
        have hE_sum : E.sum = hx + A.sum := by simp [E]
        have hE_le : ∀ e ∈ E, e ≤ hx := fun e he => by
          rcases Multiset.mem_cons.mp he with rfl | ha
          · exact le_rfl
          · exact hA_le_hx e ha
        by_cases hE_hi : hx + A.sum ≤ b + 1
        · exact h3_s1_pA_B1_1mt_at_z (E1 := E) (E2 := 0) hd_eq hp4 hhx2 hhy2 hhu1 hX_sum hY_sum hXY_pq
            hX_eq hY_eq hA_pos (add_zero _) (by rw [hE_c]; clear * - hA_card; omega)
            (by rw [hE_c]; clear * - hA_le_p2 hp4; omega) (by rw [hE_sum]; clear * - hAsum_ge_b hb_ge_p; omega)
            (by rw [hE_sum]; exact hE_hi)
        · push Not at hE_hi
          rcases exists_first_maxSum_ge (M := E) (lo := 2) (hi := E.card) (target := p)
              (by rw [hE_c]; clear * - hA_card; omega) le_rfl
              (by rw [hmax_all E, hE_sum]; clear * - hE_hi hb_ge_p; omega) with
            ⟨k0', hk0'_2, hk0'_le, hmaxE_ge, hmaxE_min⟩
          by_cases hE_ok : maxSum (E.sort (· ≤ ·)) k0' ≤ b + 1
          · rcases multiset_split_maxSum E k0' hk0'_le with ⟨E1, E2, hsp, hc1, hs1, _, _⟩
            exact h3_s1_pA_B1_1mt_at_z hd_eq hp4 hhx2 hhy2 hhu1 hX_sum hY_sum hXY_pq
              hX_eq hY_eq hA_pos hsp.symm (by rw [hc1]; exact hk0'_2)
              (by rw [hc1]; clear * - hk0'_le hE_c hA_le_p2 hp4; omega)
              (by rw [hs1]; exact hmaxE_ge) (by rw [hs1]; exact hE_ok)
          · push Not at hE_ok
            have hE_up : maxSum (E.sort (· ≤ ·)) k0' ≤ p - 1 + hx := by
              by_cases h2 : k0' = 2
              · subst h2
                rcases multiset_split_maxSum E 2 hk0'_le with ⟨S, _, hsp, hSc, hSs, _, _⟩
                have hS_le : S.sum ≤ S.card * hx := multiset_sum_le_mul_card (fun e he =>
                  hE_le e (by rw [hsp]; exact Multiset.mem_add.mpr (Or.inl he)))
                rw [hSc, hSs] at hS_le; clear * - hS_le hhx_le_p1; omega
              · have hlt := hmaxE_min (by clear * - hk0'_2 h2; omega)
                have hstep := ms_maxSum_succ_le_add_max (M := E) (k := k0' - 1) (w := hx)
                  (by clear * - hk0'_2 hk0'_le; omega) hE_le
                have hk0'_eq : k0' - 1 + 1 = k0' := by clear * - hk0'_2; omega
                rw [hk0'_eq] at hstep; clear * - hlt hstep hp4; omega
            have hb_small : b ≤ p + hx - 3 := by clear * - hE_ok hE_up hp4; omega
            rcases exists_first_maxSum_ge (M := A) (lo := 1) (hi := A.card) (target := p - 1)
                (by clear * - hA_card; omega) le_rfl
                (by rw [hmax_all A]; clear * - hAsum_ge_b hb_ge_p; omega) with
              ⟨k1, hk1_1, hk1_le, hmaxA_ge, hmaxA_min⟩
            rcases multiset_split_maxSum A k1 hk1_le with ⟨A1, A2, hA12, hA1c, hA1s, _, _⟩
            have hA1_hi : A1.sum ≤ hy + p - 2 - k1 := by
              by_cases hk1_eq1 : k1 = 1
              · subst hk1_eq1
                have hle1 : A1.sum ≤ A1.card * hx := multiset_sum_le_mul_card (fun a ha =>
                  hA_le_hx a (by rw [hA12]; exact Multiset.mem_add.mpr (Or.inl ha)))
                rw [hA1c, one_mul] at hle1; clear * - hle1 hhx_le_p1 hhy2; omega
              · have hA1_up : A1.sum ≤ p - 2 + hx := by
                  have hlt := hmaxA_min (by clear * - hk1_1 hk1_eq1; omega)
                  have hstep := ms_maxSum_succ_le_add_max (M := A) (k := k1 - 1) (w := hx)
                    (by clear * - hk1_1 hk1_le; omega) hA_le_hx
                  have hk1_eq : k1 - 1 + 1 = k1 := by clear * - hk1_1; omega
                  rw [hk1_eq] at hstep; clear * - hA1s hlt hstep hp4; omega
                have hsub0 : p - 2 - (b - 1) = 0 := by clear * - hb_ge_p hp4; omega
                rcases hno_og with hulo | ⟨k0, _, hk0_lt, hLk0, hUk1⟩
                · rw [hsub0, Nat.sub_zero, minSum_zero, hmax_rep1 (p - 2) (b - 1) (by clear * - hb_ge_p hp4; omega)] at hulo
                  have hhu_eq : hu = p - 2 := by clear * - hulo hhu_lt hhx_le_p1; omega
                  have hhx_eq : hx = p - 1 := by clear * - hhu_eq hhu_lt hhx_le_p1; omega
                  clear * - hA1_up hpref hhu_eq hhx_eq hk1_le hA_le_p2 hp4; omega
                · have hk0_ltA : k0 < A.card := lt_of_lt_of_le hk0_lt (min_le_left _ _)
                  have hk0_ltp : k0 < p - 2 := lt_of_lt_of_le hk0_lt (min_le_right _ _)
                  have hamin_ge : hx - 1 ≤ (A.sort (· ≤ ·))[0]'(by rw [Multiset.length_sort]; clear * - hA_card; omega) := by
                    have h1 := minSum_succ_le_head_add_maxSum (k := k0) (Multiset.pairwise_sort A (· ≤ ·))
                      (by rw [Multiset.length_sort]; exact hk0_ltA)
                    clear * - hLk0 hUk1 h1 hk0_ltp; omega
                  have hA_ge_amin : ∀ a ∈ A, hx - 1 ≤ a := fun a ha => le_trans hamin_ge (hA_head_le a ha)
                  have hhx_le_p3 : hx + hu ≤ p - 2 := by clear * - hLk0; omega
                  have hhx3 : 3 ≤ hx := by clear * - hb_small hb_ge_p hp4; omega
                  have hA2_c : A2.card = A.card - k1 := by
                    have := congrArg Multiset.card hA12; rw [Multiset.card_add, hA1c] at this; clear * - this; omega
                  have hA2_sum : A2.card * (hx - 1) ≤ A2.sum := by
                    have := multiset_sum_ge_mul_card_comm (fun a ha =>
                      hA_ge_amin a (by rw [hA12]; exact Multiset.mem_add.mpr (Or.inr ha)))
                    simpa [mul_comm] using this
                  have hA12_s : A1.sum + A2.sum = A.sum := by
                    have := congrArg Multiset.sum hA12; rw [Multiset.sum_add] at this; exact this.symm
                  have hA_ge_phx : p - hx ≤ A.card := by clear * - hAb_card hpq hb_small hp4; omega
                  have hk1_prev : (k1 - 1) * (hx - 1) ≤ p - 2 := by
                    have hlt := hmaxA_min (by clear * - hk1_1 hk1_eq1; omega)
                    rcases multiset_split_maxSum A (k1 - 1) (by clear * - hk1_le; omega) with ⟨S, _, hsp, hSc, hSs, _, _⟩
                    have hS_ge : S.card * (hx - 1) ≤ S.sum := by
                      have := multiset_sum_ge_mul_card_comm (fun a ha =>
                        hA_ge_amin a (by rw [hsp]; exact Multiset.mem_add.mpr (Or.inl ha)))
                      simpa [mul_comm] using this
                    rw [hSc, hSs] at hS_ge; clear * - hS_ge hlt; omega
                  by_cases hhx4 : 4 ≤ hx
                  · by_contra hbad
                    push Not at hbad
                    have h1 : hu + 2 + (A.card - k1) * (hx - 1) ≤ k1 := by
                      rw [hA2_c] at hA2_sum
                      clear * - hbad hsum_eq hA12_s hA2_sum hb_small hk1_le hA_le_p2 hp4; omega
                    have h2 : (p - hx) * (hx - 1) + 3 ≤ k1 * hx := by
                      have h3 : (p - hx) * (hx - 1) ≤ A.card * (hx - 1) := Nat.mul_le_mul_right _ hA_ge_phx
                      have h4 : (A.card - k1) * (hx - 1) + k1 * (hx - 1) = A.card * (hx - 1) := by
                        rw [← add_mul, Nat.sub_add_cancel hk1_le]
                      have h5 : k1 * (hx - 1) + k1 = k1 * hx := by
                        have := Nat.mul_sub_left_distrib k1 hx 1; rw [mul_one] at this
                        have hk1_le_mul : k1 ≤ k1 * hx := Nat.le_mul_of_pos_right k1 (by clear * - hhx4; omega)
                        clear * - this hk1_le_mul; omega
                      clear * - h1 h3 h4 h5 hhu1; omega
                    have h2z : ((p : ℤ) - (hx : ℤ)) * ((hx : ℤ) - 1) + 3 ≤ (k1 : ℤ) * (hx : ℤ) := by
                      have hphx : hx ≤ p := by clear * - hhx_le_p3 hhu1; omega
                      have : (((p - hx) * (hx - 1) + 3 : ℕ) : ℤ) ≤ ((k1 * hx : ℕ) : ℤ) := Nat.cast_le.mpr h2
                      push_cast [Nat.cast_sub hphx, Nat.cast_sub (show 1 ≤ hx by clear * - hhx4; omega)] at this
                      exact this
                    have hk1z : ((k1 : ℤ) - 1) * ((hx : ℤ) - 1) ≤ (p : ℤ) - 2 := by
                      have : (((k1 - 1) * (hx - 1) : ℕ) : ℤ) ≤ ((p - 2 : ℕ) : ℤ) := Nat.cast_le.mpr hk1_prev
                      push_cast [Nat.cast_sub hk1_1, Nat.cast_sub (show 1 ≤ hx by clear * - hhx4; omega),
                        Nat.cast_sub (show 2 ≤ p by clear * - hp4; omega)] at this
                      exact this
                    have hpxz : (hx : ℤ) + 3 ≤ (p : ℤ) := by clear * - hhx_le_p3 hhu1; omega
                    have hhx4z : (4 : ℤ) ≤ (hx : ℤ) := by exact_mod_cast hhx4
                    nlinarith only [h2z, hk1z, hpxz, hhx4z]
                  · -- `hx = 3`, so `b = p`, every `e ∈ E` is `2` or `3`
                    have hhx_eq3 : hx = 3 := by clear * - hhx3 hhx4; omega
                    have hb_eqp : b = p := by clear * - hb_ge_p hb_small hhx_eq3; omega
                    have hp6 : 6 ≤ p := by clear * - hhx_le_p3 hhx_eq3 hhu1; omega
                    -- Since `maxSum E k0' ≥ b + 2 = p + 2`, `k0' ≥ 3` and `maxSum E (k0' - 1) = p - 1`,
                    -- so every one of the `k0'` largest elements of `E` equals `3`!
                    have hk0'_ge3 : 3 ≤ k0' := by
                      by_contra hlt3
                      have hk0'_eq2 : k0' = 2 := by clear * - hk0'_2 hlt3; omega
                      subst hk0'_eq2
                      rcases multiset_split_maxSum E 2 hk0'_le with ⟨S, _, hsp, hSc, hSs, _, _⟩
                      have hS_le : S.sum ≤ S.card * 3 := multiset_sum_le_mul_card (fun e he => by
                        have := hE_le e (by rw [hsp]; exact Multiset.mem_add.mpr (Or.inl he))
                        rw [hhx_eq3] at this; exact this)
                      rw [hSc, hSs] at hS_le; clear * - hS_le hE_ok hb_eqp hp6; omega
                    have hE_prev_lt : maxSum (E.sort (· ≤ ·)) (k0' - 1) ≤ p - 1 := by
                      have := hmaxE_min (by clear * - hk0'_ge3; omega); clear * - this; omega
                    have hE_eq_p2 : maxSum (E.sort (· ≤ ·)) k0' = p + 2 := by
                      have hstep := ms_maxSum_succ_le_add_max (M := E) (k := k0' - 1) (w := 3)
                        (by clear * - hk0'_ge3 hk0'_le; omega) (fun e he => by rw [← hhx_eq3]; exact hE_le e he)
                      have hkeq : k0' - 1 + 1 = k0' := by clear * - hk0'_ge3; omega
                      rw [hkeq] at hstep; clear * - hE_ok hb_eqp hE_prev_lt hstep hp6; omega
                    -- Every one of the `k0'` largest elements of `E` equals `3`.
                    rcases multiset_split_maxSum E k0' hk0'_le with ⟨SE, RE, hSEsp, hSEc, hSEs, _, _⟩
                    have hSE_all3 : ∀ e ∈ SE, e = 3 := by
                      intro e he
                      have he_le : e ≤ 3 := by rw [← hhx_eq3]; exact hE_le e (by rw [hSEsp]; exact Multiset.mem_add.mpr (Or.inl he))
                      by_contra hne3
                      have hS'_le : SE.erase e ≤ E := le_trans (Multiset.erase_le e SE) (by rw [hSEsp]; exact Multiset.le_add_right _ _)
                      have hS'_c : (SE.erase e).card = k0' - 1 := by rw [Multiset.card_erase_of_mem he, hSEc]; rfl
                      have h1 := submultiset_sum_le_maxSum hS'_le hS'_c
                      have h2 : SE.sum = e + (SE.erase e).sum := by rw [← Multiset.sum_cons, Multiset.cons_erase he]
                      clear * - h1 h2 hSEs hE_eq_p2 hE_prev_lt he_le hne3 hp6; omega
                    have hSE_sum3 : SE.sum = 3 * k0' := by
                      have h1 : SE.sum ≤ SE.card * 3 := multiset_sum_le_mul_card (fun e he => le_of_eq (hSE_all3 e he))
                      have h2 : 3 * SE.card ≤ SE.sum := multiset_sum_ge_mul_card_comm (fun e he => le_of_eq (hSE_all3 e he).symm)
                      rw [hSEc] at h1 h2; clear * - h1 h2; omega
                    have hSE_er_le : SE.erase 3 ≤ A := by
                      have h3mem : 3 ∈ SE := by
                        rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by rw [hSEc]; clear * - hk0'_ge3; omega)) with ⟨e, he⟩
                        rw [← hSE_all3 e he]; exact he
                      have hle : 3 ::ₘ (SE.erase 3) ≤ 3 ::ₘ A := by
                        rw [Multiset.cons_erase h3mem, ← hhx_eq3]; change SE ≤ E; rw [hSEsp]; exact Multiset.le_add_right _ _
                      exact (Multiset.cons_le_cons_iff 3).mp hle
                    have hmaxA_k0p : p - 1 ≤ maxSum (A.sort (· ≤ ·)) (k0' - 1) := by
                      have h3mem : 3 ∈ SE := by
                        rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by rw [hSEc]; clear * - hk0'_ge3; omega)) with ⟨e, he⟩
                        rw [← hSE_all3 e he]; exact he
                      have hc : (SE.erase 3).card = k0' - 1 := by rw [Multiset.card_erase_of_mem h3mem, hSEc]; rfl
                      have hs : (SE.erase 3).sum = p - 1 := by
                        have := congrArg Multiset.sum (Multiset.cons_erase h3mem)
                        rw [Multiset.sum_cons, hSEs, hE_eq_p2] at this; clear * - this hp6; omega
                      have := submultiset_sum_le_maxSum hSE_er_le hc
                      rw [hs] at this; exact this
                    have hk1_le_k0p : k1 ≤ k0' - 1 := by
                      by_contra hgt
                      have h1 : k1 - 1 ≥ k0' - 1 := by clear * - hgt; omega
                      have h2 : maxSum (A.sort (· ≤ ·)) (k0' - 1) ≤ maxSum (A.sort (· ≤ ·)) (k1 - 1) := by
                        rcases multiset_split_maxSum A (k0' - 1) (by clear * - hk1_le h1; omega) with ⟨S1, R1, hsp1, hSc1, hSs1, _, _⟩
                        rcases multiset_split_minSum R1 (k1 - 1 - (k0' - 1)) (by
                          have := congrArg Multiset.card hsp1; rw [Multiset.card_add, hSc1] at this
                          clear * - this hk1_le h1; omega) with ⟨S2, _, hsp2, hSc2, _, _, _⟩
                        have hle12 : S1 + S2 ≤ A := by
                          rw [hsp1]; exact add_le_add le_rfl (by rw [hsp2]; exact Multiset.le_add_right _ _)
                        have hc12 : (S1 + S2).card = k1 - 1 := by rw [Multiset.card_add, hSc1, hSc2]; clear * - h1; omega
                        have := submultiset_sum_le_maxSum hle12 hc12
                        rw [Multiset.sum_add, hSs1] at this; clear * - this; omega
                      have h3 := hmaxA_min (by clear * - hk1_1 hk1_eq1; omega)
                      clear * - hmaxA_k0p h2 h3; omega
                    have hA1_eq_p1 : A1.sum ≤ p + 1 := by
                      have hle : A1.sum ≤ A1.card * 3 := multiset_sum_le_mul_card (fun a ha => by
                        have := hA_le_hx a (by rw [hA12]; exact Multiset.mem_add.mpr (Or.inl ha))
                        rw [hhx_eq3] at this; exact this)
                      rw [hA1c] at hle; clear * - hle hk1_le_k0p hSE_sum3 hSEs hE_eq_p2; omega
                    have hhy_ge : p - 2 + k1 ≤ hy := by
                      have hA_s : A.sum ≥ 2 * A.card + k1 := by
                        have h1 : A1.sum ≥ 2 * k1 := by
                          have := multiset_sum_ge_mul_card_comm (fun a ha => by
                            have := hA_ge_amin a (by rw [hA12]; exact Multiset.mem_add.mpr (Or.inl ha))
                            rw [hhx_eq3] at this; exact this)
                          rw [hA1c] at this; exact this
                        have h2 : A2.sum ≥ 2 * (A.card - k1) := by
                          rw [hhx_eq3] at hA2_sum; clear * - hA2_sum hA2_c; omega
                        have h3 : 3 * k1 ≤ p - 1 := by clear * - hk1_le_k0p hSE_sum3 hSEs hE_eq_p2; omega
                        clear * - hA12_s hA1s hmaxA_ge h2 h3; omega
                      clear * - hsum_eq hhx_eq3 hhu1 hb_eqp hA_s hA_ge_phx; omega
                    clear * - hA1_eq_p1 hhy_ge hk1_le_k0p hSE_sum3 hSEs hE_eq_p2 hp6; omega
            exact h3_s1_pA_B1_m1u2 hd_eq hp4 hhx2 hhy2 hhu1 hX_sum hY_sum hXY_pq
              hX_eq hY_eq hA_pos hA12.symm (by rw [hA1c]; exact hk1_1)
              (by rw [hA1c]; clear * - hk1_le hA_le_p2; omega)
              (by rw [hA1c]; clear * - hb_ge_p1 hp4; omega)
              (by rw [hA1s]; exact hmaxA_ge) (by rw [hA1c]; exact hA1_hi)
  · -- Subcase 2: `|X| > p` (`p - 1 ≤ A.card`)
    push Not at hA_le_p2
    have hA_ge_p1 : p - 1 ≤ A.card := by clear * - hA_le_p2 hp4; omega
    have hhy_le : hy ≤ minSum (A.sort (· ≤ ·)) (p - 1) := hno_sY hA_ge_p1
    by_cases hb_le_p2 : b ≤ p - 2
    · by_cases hA_all1 : ∀ a ∈ A, a = 1
      · exact h3_s1_pA_B1_pref_z_A1 hd_eq hpq hhx2 hhy2 hhu1 hb3 hX_sum hY_sum hXY_pq
          hX_eq hY_eq hA_all1 (by clear * - hb_le_p2 hp4; omega)
      · push Not at hA_all1
        rcases hA_all1 with ⟨a_big, ha_big, ha_ne1⟩
        have ha_ge2 : 2 ≤ a_big := by have := hA_pos a_big ha_big; clear * - this ha_ne1; omega
        have hmax_p2 : p - 1 ≤ maxSum (A.sort (· ≤ ·)) (p - 2) := by
          rcases multiset_split_minSum (A.erase a_big) (p - 3) (by
            rw [Multiset.card_erase_of_mem ha_big, Nat.pred_eq_sub_one]; clear * - hA_ge_p1 hp4; omega) with
            ⟨S, _, hsp, hSc, _, _, _⟩
          have hle : a_big ::ₘ S ≤ A := by
            rw [← Multiset.cons_erase ha_big]; exact Multiset.cons_le_cons a_big (by rw [hsp]; exact Multiset.le_add_right _ _)
          have hc : (a_big ::ₘ S).card = p - 2 := by rw [Multiset.card_cons, hSc]; clear * - hp4; omega
          have h1 := submultiset_sum_le_maxSum hle hc
          have h2 : 1 * S.card ≤ S.sum := multiset_sum_ge_mul_card_comm (fun x hx =>
            hA_pos x (Multiset.mem_of_mem_erase (by rw [hsp]; exact Multiset.mem_add.mpr (Or.inl hx))))
          rw [Multiset.sum_cons] at h1; rw [one_mul, hSc] at h2; clear * - h1 h2 ha_ge2 hp4; omega
        set kmin := p - 1 - b
        have hkmin_1 : 1 ≤ kmin := by dsimp only [kmin]; clear * - hb_le_p2 hp4; omega
        have hkmin_le : kmin ≤ p - 2 := by dsimp only [kmin]; clear * - hb3 hp4; omega
        rcases exists_first_maxSum_ge (M := A) (lo := kmin) (hi := p - 2) (target := p - 1)
            hkmin_le (by clear * - hA_ge_p1; omega) hmax_p2 with
          ⟨k1, hk1_lo, hk1_hi, hmaxA_ge, hmaxA_min⟩
        rcases multiset_split_maxSum A k1 (by clear * - hk1_hi hA_ge_p1; omega) with ⟨A1, A2, hA12, hA1c, hA1s, _, _⟩
        have hA1_hi : A1.sum ≤ hy + p - 2 - k1 := by
          by_cases hk1_eq : k1 = kmin
          · have hle_sum : A1.sum ≤ A.sum := by
              have := congrArg Multiset.sum hA12; rw [Multiset.sum_add] at this; clear * - this; omega
            rw [hk1_eq]; dsimp only [kmin]; clear * - hle_sum hsum_eq hhx2 hhu1 hb_le_p2 hp4; omega
          · have hA1_up : A1.sum ≤ p - 2 + hx := by
              have hlt := hmaxA_min (by clear * - hk1_lo hk1_eq; omega)
              have hstep := ms_maxSum_succ_le_add_max (M := A) (k := k1 - 1) (w := hx)
                (by clear * - hk1_lo hkmin_1 hk1_hi hA_ge_p1; omega) hA_le_hx
              have hk1_e : k1 - 1 + 1 = k1 := by clear * - hk1_lo hkmin_1; omega
              rw [hk1_e] at hstep; clear * - hA1s hlt hstep hp4; omega
            have hsub_eq : p - 2 - (b - 1) = kmin := by dsimp only [kmin]; clear * - hb3 hb_le_p2 hp4; omega
            rcases hno_og with hulo | ⟨k0, hk0_lo, hk0_lt, hLk0, hUk1⟩
            · rw [hsub_eq, show p - 2 - kmin = b - 1 by dsimp only [kmin]; clear * - hb3 hb_le_p2 hp4; omega,
                hmax_rep1 (b - 1) (b - 1) le_rfl] at hulo
              rcases multiset_split_minSum A kmin (by clear * - hkmin_le hA_ge_p1; omega) with
                ⟨Smin, Rmin, hspM, hScM, hSsM, _, hSM_eq⟩
              have hordM := multiset_split_minSum_le hspM hSM_eq
              have hR_card : p - 2 ≤ Rmin.card := by
                have := congrArg Multiset.card hspM; rw [Multiset.card_add, hScM] at this
                dsimp only [kmin] at this; clear * - this hAb_card hpq hb_le_p2 hp4; omega
              have hR_sum : p - 1 ≤ Rmin.sum := by
                by_cases hbigR : a_big ∈ Rmin
                · have h1 := multiset_sum_ge_mul_card_comm (m := Rmin.erase a_big) (fun x hx => hA_pos x (by
                    rw [hspM]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_of_mem_erase hx))))
                  have h2 : Rmin.sum = a_big + (Rmin.erase a_big).sum := by
                    rw [← Multiset.sum_cons, Multiset.cons_erase hbigR]
                  have h3 : (Rmin.erase a_big).card = Rmin.card - 1 := by
                    rw [Multiset.card_erase_of_mem hbigR]; rfl
                  rw [one_mul, h3] at h1; clear * - h1 h2 hR_card ha_ge2 hp4; omega
                · have hbigS : a_big ∈ Smin :=
                    (Multiset.mem_add.mp (by rw [← hspM]; exact ha_big)).resolve_right hbigR
                  have h1 := multiset_sum_ge_mul_card_comm (m := Rmin) (fun y hyR => le_trans ha_ge2 (hordM a_big hbigS y hyR))
                  clear * - h1 hR_card hp4; omega
              have hAs : Smin.sum + Rmin.sum = A.sum := by
                have := congrArg Multiset.sum hspM; rw [Multiset.sum_add] at this; exact this.symm
              rw [hSsM] at hAs
              clear * - hA1_up hulo hsum_eq hAs hR_sum hk1_hi hp4; omega
            · have hk0_ltA : k0 < A.card := lt_of_lt_of_le hk0_lt (min_le_left _ _)
              have hk0_ltp : k0 < p - 2 := lt_of_lt_of_le hk0_lt (min_le_right _ _)
              have hamin_ge : hx - 1 ≤ (A.sort (· ≤ ·))[0]'(by rw [Multiset.length_sort]; clear * - hA_card; omega) := by
                have h1 := minSum_succ_le_head_add_maxSum (k := k0) (Multiset.pairwise_sort A (· ≤ ·))
                  (by rw [Multiset.length_sort]; exact hk0_ltA)
                clear * - hLk0 hUk1 h1 hk0_ltp; omega
              by_cases hhx3 : 3 ≤ hx
              · have hA_sum2 : 2 * A.card ≤ A.sum :=
                  multiset_sum_ge_mul_card_comm (fun a ha => by
                    have := le_trans hamin_ge (hA_head_le a ha); clear * - this hhx3; omega)
                clear * - hA1_up hsum_eq hA_sum2 hA_ge_p1 hb_le_p2 hk1_hi hhu1 hhx3 hp4; omega
              · have hhx_eq2 : hx = 2 := by clear * - hhx2 hhx3; omega
                have hhu_eq1 : hu = 1 := by clear * - hhu1 hhu_lt hhx_eq2; omega
                have hA12_vals : ∀ a ∈ A, a = 1 ∨ a = 2 := fun a ha => by
                  have h1 := hA_pos a ha; have h2 := hA_le_hx a ha; clear * - h1 h2 hhx_eq2; omega
                have ha_eq2 : a_big = 2 := by
                  have := hA_le_hx a_big ha_big; clear * - this ha_ge2 hhx_eq2; omega
                have h2mem : 2 ∈ A := ha_eq2 ▸ ha_big
                by_cases h1mem : 1 ∈ A
                · have hdiff : maxSum (A.sort (· ≤ ·)) k0 + 1 ≤ minSum (A.sort (· ≤ ·)) (k0 + 1) := by
                    clear * - hLk0 hUk1 hhx_eq2 hhu_eq1; omega
                  have hcard_ne : A.card ≠ k0 + 1 := by
                    have h1 : k0 + 2 ≤ p - 2 := by clear * - hLk0 hhx_eq2 hhu_eq1; omega
                    clear * - h1 hA_ge_p1; omega
                  have hc1_eq1 : A.count 1 = 1 :=
                    (one_two_min_sub_max_ge_one (by clear * - hk0_lo hb_le_p2 hp4; omega) (by clear * - hk0_lt; omega) hA12_vals h1mem h2mem hdiff).resolve_left hcard_ne
                  have hc2_eq : A.count 2 = A.card - 1 := by
                    have hA_rep : A = Multiset.replicate (A.count 1) 1 + Multiset.replicate (A.count 2) 2 := by
                      ext x; rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
                      by_cases h1x : x = 1
                      · subst h1x; simp
                      · by_cases h2x : x = 2
                        · subst h2x; simp
                        · simp only [if_neg (Ne.symm h1x), if_neg (Ne.symm h2x), add_zero]
                          exact Multiset.count_eq_zero.mpr fun h => by rcases hA12_vals x h with rfl | rfl <;> contradiction
                    have := congrArg Multiset.card hA_rep
                    simp only [Multiset.card_add, Multiset.card_replicate, hc1_eq1] at this
                    clear * - this; omega
                  have hA_sum_eq : A.sum = 2 * A.card - 1 := by
                    have hA_rep : A = Multiset.replicate 1 1 + Multiset.replicate (A.card - 1) 2 := by
                      ext x; rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
                      by_cases h1x : x = 1
                      · subst h1x; simp [hc1_eq1]
                      · by_cases h2x : x = 2
                        · subst h2x; simp [hc2_eq]
                        · simp only [if_neg (Ne.symm h1x), if_neg (Ne.symm h2x), add_zero]
                          exact Multiset.count_eq_zero.mpr fun h => by rcases hA12_vals x h with rfl | rfl <;> contradiction
                    have := congrArg Multiset.sum hA_rep
                    simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this
                    clear * - this hA_card; omega
                  have hmax_k0_ge : 2 * k0 ≤ maxSum (A.sort (· ≤ ·)) k0 := by
                    have hk0_le_c2 : k0 ≤ A.count 2 := by clear * - hk0_lt hc2_eq; omega
                    have hle : Multiset.replicate k0 2 ≤ A :=
                      Multiset.le_iff_count.mpr fun x => by
                        simp only [Multiset.count_replicate]; split_ifs with h
                        · subst h; exact hk0_le_c2
                        · exact Nat.zero_le _
                    have := submultiset_sum_le_maxSum hle (Multiset.card_replicate k0 2)
                    simp only [Multiset.sum_replicate, smul_eq_mul] at this; clear * - this; omega
                  have h2k1_le : 2 * k1 ≤ p := by
                    have hlt := hmaxA_min (by clear * - hk1_lo hk1_eq; omega)
                    have hk1p_le_c2 : k1 - 1 ≤ A.count 2 := by clear * - hk1_hi hc2_eq hA_ge_p1; omega
                    have hle : Multiset.replicate (k1 - 1) 2 ≤ A :=
                      Multiset.le_iff_count.mpr fun x => by
                        simp only [Multiset.count_replicate]; split_ifs with h
                        · subst h; exact hk1p_le_c2
                        · exact Nat.zero_le _
                    have hge := submultiset_sum_le_maxSum hle (Multiset.card_replicate (k1 - 1) 2)
                    simp only [Multiset.sum_replicate, smul_eq_mul] at hge
                    clear * - hlt hge hk1_lo hkmin_1; omega
                  clear * - hA1_up hhx_eq2 hhu_eq1 hsum_eq hA_sum_eq hA_ge_p1 hb_le_p2 hLk0 hmax_k0_ge h2k1_le; omega
                · have hA_sum2 : 2 * A.card ≤ A.sum :=
                    multiset_sum_ge_mul_card_comm (fun a ha => by
                      rcases hA12_vals a ha with rfl | rfl
                      · exact absurd ha h1mem
                      · exact le_rfl)
                  clear * - hA1_up hsum_eq hA_sum2 hA_ge_p1 hb_le_p2 hk1_hi hhu1 hhx2 hp4; omega
        exact h3_s1_pA_B1_m1u2 hd_eq hp4 hhx2 hhy2 hhu1 hX_sum hY_sum hXY_pq
          hX_eq hY_eq hA_pos hA12.symm (by rw [hA1c]; clear * - hk1_lo hkmin_1; omega)
          (by rw [hA1c]; exact hk1_hi) (by rw [hA1c]; dsimp only [kmin] at hk1_lo; clear * - hk1_lo; omega)
          (by rw [hA1s]; exact hmaxA_ge) (by rw [hA1c]; exact hA1_hi)
    · -- Subcase 2b: `p - 1 ≤ b` and `p - 1 ≤ A.card`
      push Not at hb_le_p2
      have hb_ge_p1 : p - 1 ≤ b := by clear * - hb_le_p2 hp4; omega
      have hhx_le_p1 : hx ≤ p - 1 := hno_sX hb_ge_p1
      have hsub0 : p - 2 - (b - 1) = 0 := by clear * - hb_ge_p1 hp4; omega
      set E := hx ::ₘ A
      have hE_c : E.card = A.card + 1 := by simp [E]
      have hE_le : ∀ e ∈ E, e ≤ hx := fun e he => by
        rcases Multiset.mem_cons.mp he with rfl | ha
        · exact le_rfl
        · exact hA_le_hx e ha
      rcases hno_og with hulo | ⟨k0, _, hk0_lt, hLk0, hUk1⟩
      · rw [hsub0, Nat.sub_zero, minSum_zero, hmax_rep1 (p - 2) (b - 1) (by clear * - hb_ge_p1 hp4; omega)] at hulo
        have hhu_eq : hu = p - 2 := by clear * - hulo hhu_lt hhx_le_p1; omega
        have hhx_eq : hx = p - 1 := by clear * - hhu_eq hhu_lt hhx_le_p1; omega
        by_cases h1A : 1 ∈ A
        · exact h3_s1_pA_B1_1mt_at_z (E1 := {hx, 1}) (E2 := A.erase 1) hd_eq hp4 hhx2 hhy2 hhu1
            hX_sum hY_sum hXY_pq hX_eq hY_eq hA_pos
            (by rw [show ({hx, 1} : Multiset ℕ) = hx ::ₘ 1 ::ₘ 0 from rfl, Multiset.cons_add, Multiset.cons_add, zero_add, Multiset.cons_erase h1A])
            (by simp) (by simp; clear * - hp4; omega)
            (by simp [hhx_eq]; clear * - hp4; omega) (by simp [hhx_eq]; clear * - hb_ge_p1 hp4; omega)
        · set amin := (A.sort (· ≤ ·))[0]'(by rw [Multiset.length_sort]; clear * - hA_card; omega)
          have hamin_mem : amin ∈ A := hA_head_mem
          have hamin_ge2 : 2 ≤ amin := by
            have := hA_pos amin hamin_mem
            have hne : amin ≠ 1 := fun h => h1A (h ▸ hamin_mem)
            clear * - this hne; omega
          by_cases hE2 : p - 1 + amin ≤ b + 1
          · exact h3_s1_pA_B1_1mt_at_z (E1 := {hx, amin}) (E2 := A.erase amin) hd_eq hp4 hhx2 hhy2 hhu1
              hX_sum hY_sum hXY_pq hX_eq hY_eq hA_pos
              (by rw [show ({hx, amin} : Multiset ℕ) = hx ::ₘ amin ::ₘ 0 from rfl, Multiset.cons_add, Multiset.cons_add, zero_add, Multiset.cons_erase hamin_mem])
              (by simp) (by simp; clear * - hp4; omega)
              (by simp [hhx_eq]; clear * - hamin_ge2; omega) (by simp [hhx_eq]; exact hE2)
          · push Not at hE2
            rcases multiset_split_minSum A (p - 2) (by clear * - hA_ge_p1; omega) with ⟨A1, A2, hsp, hc1, hs1, _, _⟩
            have hA1_ge : p - 1 ≤ A1.sum := by
              have h1 : 2 * A1.card ≤ A1.sum := multiset_sum_ge_mul_card_comm (fun a ha =>
                le_trans hamin_ge2 (hA_head_le a (by rw [hsp]; exact Multiset.mem_add.mpr (Or.inl ha))))
              rw [hc1] at h1; clear * - h1 hp4; omega
            have hA2_ge : amin ≤ A2.sum := by
              have hA2c : 1 ≤ A2.card := by
                have := congrArg Multiset.card hsp; rw [Multiset.card_add, hc1] at this
                clear * - this hA_ge_p1 hp4; omega
              rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hA2c) with ⟨a2, ha2⟩
              have h1 := hA_head_le a2 (by rw [hsp]; exact Multiset.mem_add.mpr (Or.inr ha2))
              have h2 : a2 ≤ A2.sum := by
                have := congrArg Multiset.sum (Multiset.cons_erase ha2); rw [Multiset.sum_cons] at this
                clear * - this; omega
              exact le_trans h1 h2
            have hAs : A1.sum + A2.sum = A.sum := by
              have := congrArg Multiset.sum hsp; rw [Multiset.sum_add] at this; exact this.symm
            exact h3_s1_pA_B1_m1u2 hd_eq hp4 hhx2 hhy2 hhu1 hX_sum hY_sum hXY_pq
              hX_eq hY_eq hA_pos hsp.symm (by rw [hc1]; clear * - hp4; omega) (by rw [hc1])
              (by rw [hc1]; clear * - hb_ge_p1 hp4; omega) hA1_ge
              (by rw [hc1]; clear * - hsum_eq hhx_eq hhu_eq hAs hA2_ge hE2 hp4; omega)
      · -- JUMP at `k0 < p - 2`
        have hk0_ltA : k0 < A.card := lt_of_lt_of_le hk0_lt (min_le_left _ _)
        have hk0_ltp : k0 < p - 2 := lt_of_lt_of_le hk0_lt (min_le_right _ _)
        have hamin_ge : hx - 1 ≤ (A.sort (· ≤ ·))[0]'(by rw [Multiset.length_sort]; clear * - hA_card; omega) := by
          have h1 := minSum_succ_le_head_add_maxSum (k := k0) (Multiset.pairwise_sort A (· ≤ ·))
            (by rw [Multiset.length_sort]; exact hk0_ltA)
          clear * - hLk0 hUk1 h1 hk0_ltp; omega
        have hhx_le_p3 : hx + hu ≤ p - 2 := by clear * - hLk0; omega
        by_cases hhx3 : 3 ≤ hx
        · by_cases hb_big : p + hx - 2 ≤ b
          · have hmaxE_p : p ≤ maxSum (E.sort (· ≤ ·)) p := by
              rcases multiset_split_maxSum E p (by rw [hE_c]; clear * - hA_ge_p1 hp4; omega) with ⟨S, _, hsp, hSc, hSs, _, _⟩
              have h1 : 2 * S.card ≤ S.sum := multiset_sum_ge_mul_card_comm (fun e he => by
                have heE : e ∈ E := by rw [hsp]; exact Multiset.mem_add.mpr (Or.inl he)
                rcases Multiset.mem_cons.mp heE with rfl | ha
                · clear * - hhx3; omega
                · have := le_trans hamin_ge (hA_head_le e ha); clear * - this hhx3; omega)
              rw [hSc, hSs] at h1; clear * - h1; omega
            rcases exists_first_maxSum_ge (M := E) (lo := 2) (hi := p) (target := p)
                (by clear * - hp4; omega) (by rw [hE_c]; clear * - hA_ge_p1 hp4; omega) hmaxE_p with
              ⟨k0', hk0'_2, hk0'_le, hmaxE_ge, hmaxE_min⟩
            have hE_up : maxSum (E.sort (· ≤ ·)) k0' ≤ b + 1 := by
              by_cases h2 : k0' = 2
              · subst h2
                rcases multiset_split_maxSum E 2 (by rw [hE_c]; clear * - hA_card; omega) with ⟨S, _, hsp, hSc, hSs, _, _⟩
                have hS_le : S.sum ≤ S.card * hx := multiset_sum_le_mul_card (fun e he =>
                  hE_le e (by rw [hsp]; exact Multiset.mem_add.mpr (Or.inl he)))
                rw [hSc, hSs] at hS_le; clear * - hS_le hhx_le_p1 hb_big; omega
              · have hlt := hmaxE_min (by clear * - hk0'_2 h2; omega)
                have hstep := ms_maxSum_succ_le_add_max (M := E) (k := k0' - 1) (w := hx)
                  (by clear * - hk0'_2 hk0'_le hE_c hA_ge_p1 hp4; omega) hE_le
                have hk0'_e : k0' - 1 + 1 = k0' := by clear * - hk0'_2; omega
                rw [hk0'_e] at hstep; clear * - hlt hstep hb_big hp4; omega
            rcases multiset_split_maxSum E k0' (by rw [hE_c]; clear * - hk0'_le hA_ge_p1 hp4; omega) with
              ⟨E1, E2, hsp, hc1, hs1, _, _⟩
            exact h3_s1_pA_B1_1mt_at_z hd_eq hp4 hhx2 hhy2 hhu1 hX_sum hY_sum hXY_pq
              hX_eq hY_eq hA_pos hsp.symm (by rw [hc1]; exact hk0'_2) (by rw [hc1]; exact hk0'_le)
              (by rw [hs1]; exact hmaxE_ge) (by rw [hs1]; exact hE_up)
          · push Not at hb_big
            set m := (A.sort (· ≤ ·))[0]'(by rw [Multiset.length_sort]; clear * - hA_card; omega)
            have hm2 : 2 ≤ m := by clear * - hamin_ge hhx3; omega
            have hm_le_hx : m ≤ hx := hA_le_hx m hA_head_mem
            have hhx_le_m1 : hx ≤ m + 1 := by clear * - hamin_ge; omega
            set k := (p + m - 2) / m
            have hk_ge2 : 2 ≤ k := by
              dsimp only [k]
              have hlt : 2 * m ≤ p + m - 2 := by clear * - hm_le_hx hhx_le_p3 hhu1; omega
              exact (Nat.le_div_iff_mul_le (by clear * - hm2; omega)).mpr hlt
            have hk_km1 : (k - 1) * m ≤ p - 2 := by
              have h1 : k * m ≤ p + m - 2 := Nat.div_mul_le_self (p + m - 2) m
              have h2 : (k - 1) * m + m = k * m := by
                rw [← Nat.add_one_mul, Nat.sub_add_cancel (by clear * - hk_ge2; omega)]
              clear * - h1 h2 hp4; omega
            have hk_km : p - 1 ≤ k * m := by
              have h1 := Nat.lt_div_mul_add (a := p + m - 2) (b := m) (by clear * - hm2; omega)
              dsimp only [k]; clear * - h1 hp4; omega
            have h2k_le_p : 2 * k ≤ p := by
              have h1 : 2 * (k - 1) ≤ (k - 1) * m := by
                rw [mul_comm]; exact Nat.mul_le_mul_left (k - 1) hm2
              clear * - h1 hk_km1 hk_ge2; omega
            rcases multiset_split_minSum A k (by clear * - h2k_le_p hA_ge_p1 hp4; omega) with
              ⟨A1, A2, hsp, hc1, hs1, _, hA1_eq⟩
            have hord := multiset_split_minSum_le hsp hA1_eq
            have hA1_lo : p - 1 ≤ A1.sum := by
              have h1 : m * A1.card ≤ A1.sum := multiset_sum_ge_mul_card_comm (fun a ha =>
                hA_head_le a (by rw [hsp]; exact Multiset.mem_add.mpr (Or.inl ha)))
              rw [hc1, mul_comm] at h1; exact le_trans hk_km h1
            have hA1_up : A1.sum ≤ p - 3 + m + k := by
              have hm_A1 : m ∈ A1 := by
                by_contra hnm
                have hm_A2 : m ∈ A2 := (Multiset.mem_add.mp (by rw [← hsp]; exact hA_head_mem)).resolve_left hnm
                rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by rw [hc1]; clear * - hk_ge2; omega)) with ⟨a1, ha1⟩
                have h1 := hord a1 ha1 m hm_A2
                have h2 := hA_head_le a1 (by rw [hsp]; exact Multiset.mem_add.mpr (Or.inl ha1))
                have ha1_eq : a1 = m := le_antisymm h1 h2
                exact hnm (ha1_eq ▸ ha1)
              have h1 : (A1.erase m).sum ≤ (A1.erase m).card * hx := multiset_sum_le_mul_card (fun a ha =>
                hA_le_hx a (by rw [hsp]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_of_mem_erase ha))))
              have h2 : A1.sum = m + (A1.erase m).sum := by rw [← Multiset.sum_cons, Multiset.cons_erase hm_A1]
              have h3 : (A1.erase m).card = k - 1 := by rw [Multiset.card_erase_of_mem hm_A1, hc1]; rfl
              rw [h3] at h1
              have h4 : (k - 1) * hx ≤ (k - 1) * (m + 1) := Nat.mul_le_mul_left _ hhx_le_m1
              rw [mul_add, mul_one] at h4
              clear * - h1 h2 h4 hk_km1 hk_ge2 hp4; omega
            have hhy_lo : (p - 1) * m + 4 ≤ hy + p := by
              have hAs : m * A.card ≤ A.sum := multiset_sum_ge_mul_card_comm hA_head_le
              have h1 : (p - 1) * m ≤ A.sum := le_trans (by rw [mul_comm]; exact Nat.mul_le_mul_left m hA_ge_p1) hAs
              clear * - hsum_eq h1 hb_big hhu1; omega
            have hpm : 2 * (p - 2) ≤ (p - 2) * m := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hm2
            have hpm2 : (p - 2) * m + m = (p - 1) * m := by
              rw [← Nat.add_one_mul, show p - 2 + 1 = p - 1 by clear * - hp4; omega]
            exact h3_s1_pA_B1_m1u2 hd_eq hp4 hhx2 hhy2 hhu1 hX_sum hY_sum hXY_pq
              hX_eq hY_eq hA_pos hsp.symm (by rw [hc1]; clear * - hk_ge2; omega)
              (by rw [hc1]; clear * - h2k_le_p hp4; omega) (by rw [hc1]; clear * - hb_ge_p1 h2k_le_p hp4; omega)
              hA1_lo (by rw [hc1]; clear * - hA1_up hhy_lo hpm hpm2 h2k_le_p hp4; omega)
        · -- `hx = 2`, `hu = 1`, `A ⊆ {1, 2}`
          have hhx_eq2 : hx = 2 := by clear * - hhx2 hhx3; omega
          have hhu_eq1 : hu = 1 := by clear * - hhu1 hhu_lt hhx_eq2; omega
          have hA12_vals : ∀ a ∈ A, a = 1 ∨ a = 2 := fun a ha => by
            have h1 := hA_pos a ha; have h2 := hA_le_hx a ha; clear * - h1 h2 hhx_eq2; omega
          have hE_rep : E = Multiset.replicate (A.count 1) 1 + Multiset.replicate (A.count 2 + 1) 2 := by
            ext x; simp only [E, hhx_eq2, Multiset.count_cons, Multiset.count_add, Multiset.count_replicate]
            by_cases h1x : x = 1
            · subst h1x; simp
            · by_cases h2x : x = 2
              · subst h2x; simp
              · simp only [if_neg h2x, if_neg (Ne.symm h1x), if_neg (Ne.symm h2x), add_zero]
                exact Multiset.count_eq_zero.mpr fun h => by rcases hA12_vals x h with rfl | rfl <;> contradiction
          have hc12 : A.count 1 + (A.count 2 + 1) = A.card + 1 := by
            have := congrArg Multiset.card hE_rep
            simp only [hE_c, Multiset.card_add, Multiset.card_replicate] at this; exact this.symm
          by_cases h1A : 1 ∈ A
          · have hc1_ge1 : 1 ≤ A.count 1 := Multiset.count_pos.mpr h1A
            set t2 := min (A.count 2 + 1) (p / 2)
            set t1 := p - 2 * t2
            have ht1_le : t1 ≤ A.count 1 := by
              dsimp only [t1, t2]
              rcases le_or_gt (p / 2) (A.count 2 + 1) with hle | hgt
              · rw [min_eq_right hle]; clear * - hc1_ge1; omega
              · rw [min_eq_left (le_of_lt hgt)]; clear * - hc12 hA_ge_p1 hgt hp4; omega
            have ht2_le : t2 ≤ A.count 2 + 1 := min_le_left _ _
            set E1 := Multiset.replicate t1 1 + Multiset.replicate t2 2
            set E2 := Multiset.replicate (A.count 1 - t1) 1 + Multiset.replicate (A.count 2 + 1 - t2) 2
            have hE12 : E1 + E2 = E := by
              rw [hE_rep]; dsimp only [E1, E2]
              calc Multiset.replicate t1 1 + Multiset.replicate t2 2 +
                    (Multiset.replicate (A.count 1 - t1) 1 + Multiset.replicate (A.count 2 + 1 - t2) 2)
                  = (Multiset.replicate t1 1 + Multiset.replicate (A.count 1 - t1) 1) +
                    (Multiset.replicate t2 2 + Multiset.replicate (A.count 2 + 1 - t2) 2) := by abel
                _ = Multiset.replicate (A.count 1) 1 + Multiset.replicate (A.count 2 + 1) 2 := by
                    rw [← Multiset.replicate_add, ← Multiset.replicate_add,
                      Nat.add_sub_cancel' ht1_le, Nat.add_sub_cancel' ht2_le]
            exact h3_s1_pA_B1_1mt_at_z hd_eq hp4 hhx2 hhy2 hhu1 hX_sum hY_sum hXY_pq
              hX_eq hY_eq hA_pos hE12
              (by simp only [E1, Multiset.card_add, Multiset.card_replicate]; dsimp only [t1, t2]; clear * - hp4; omega)
              (by simp only [E1, Multiset.card_add, Multiset.card_replicate]; dsimp only [t1, t2]; clear * - hp4; omega)
              (by simp only [E1, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]; dsimp only [t1, t2]; clear * -; omega)
              (by simp only [E1, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]; dsimp only [t1, t2]; clear * - hb_ge_p1; omega)
          · have hA_all2 : A = Multiset.replicate A.card 2 := by
              have hc10 : A.count 1 = 0 := Multiset.count_eq_zero.mpr h1A
              have hE2 : E = Multiset.replicate (A.card + 1) 2 := by
                rw [hE_rep, hc10, Multiset.replicate_zero, zero_add]
                congr 1; clear * - hc12 hc10; omega
              have h1 : hx ::ₘ A = 2 ::ₘ Multiset.replicate A.card 2 := by
                change E = _; rw [hE2, Multiset.replicate_succ]
              rw [hhx_eq2] at h1
              exact (Multiset.cons_inj_right 2).mp h1
            by_cases hpar : p % 2 = 0 ∨ p ≤ b
            · set t2 := (p + 1) / 2
              have ht2_le : t2 ≤ A.card + 1 := by dsimp only [t2]; clear * - hA_ge_p1 hp4; omega
              have hE2 : E = Multiset.replicate (A.card + 1) 2 := by
                set a0 := A.card; dsimp only [E]
                rw [hhx_eq2, hA_all2, ← Multiset.replicate_succ]
              exact h3_s1_pA_B1_1mt_at_z (E1 := Multiset.replicate t2 2) (E2 := Multiset.replicate (A.card + 1 - t2) 2)
                hd_eq hp4 hhx2 hhy2 hhu1 hX_sum hY_sum hXY_pq hX_eq hY_eq hA_pos
                (by change _ = E; rw [hE2, ← Multiset.replicate_add, Nat.add_sub_cancel' ht2_le])
                (by simp [t2]; clear * - hp4; omega) (by simp [t2]; clear * - hp4; omega)
                (by simp [t2]; clear * -; omega)
                (by simp [t2]; rcases hpar with hev | hbp
                    · clear * - hev hb_ge_p1; omega
                    · clear * - hbp; omega)
            · push Not at hpar
              have hb_eq_p1 : b = p - 1 := by clear * - hb_ge_p1 hpar; omega
              have hp5 : 5 ≤ p := by clear * - hp4 hpar; omega
              set t2 := (p - 1) / 2
              have ht2_le : t2 ≤ A.card := by dsimp only [t2]; clear * - hA_ge_p1 hp5; omega
              have hA_sum2 : A.sum = 2 * A.card := by rw [hA_all2]; simp; ring
              exact h3_s1_pA_B1_m1u2 (A1 := Multiset.replicate t2 2) (A2 := Multiset.replicate (A.card - t2) 2)
                hd_eq hp4 hhx2 hhy2 hhu1 hX_sum hY_sum hXY_pq hX_eq hY_eq hA_pos
                (by conv_rhs => rw [hA_all2]
                    rw [← Multiset.replicate_add, Nat.add_sub_cancel' ht2_le])
                (by simp [t2]; clear * - hp5; omega) (by simp [t2]; clear * - hp5; omega)
                (by simp [t2]; clear * - hb_eq_p1 hp5; omega)
                (by simp [t2]; clear * - hpar hp5; omega)
                (by simp [t2]; clear * - hsum_eq hhx_eq2 hhu_eq1 hA_sum2 hA_ge_p1 hb_eq_p1 hpar hp5; omega)

private lemma h3_s1_parityA_B1 {d p q s hx hy hu : ℕ} {X Y A B : Multiset ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hhx2 : 2 ≤ hx) (hhy2 : 2 ≤ hy) (hhu1 : 1 ≤ hu) (hhu_lt : hu < hx)
    (hA_card : 2 ≤ A.card) (hB_card : 3 ≤ B.card)
    (hX_sum : X.sum = d) (hY_sum : Y.sum = d) (hXY_pq : X.card + Y.card = p + q)
    (hX_eq : X = (2 * hx) ::ₘ (2 * hu + 1) ::ₘ A.map (2 * ·))
    (hY_eq : Y = (2 * hy + 1) ::ₘ B.map (2 * ·))
    (hA_pos : ∀ a ∈ A, 1 ≤ a) (hA_le_hx : ∀ a ∈ A, a ≤ hx)
    (hB_pos : ∀ b ∈ B, 1 ≤ b) (hB_le_hy : ∀ b ∈ B, b ≤ hy)
    (hBall1 : ∀ b ∈ B, b = 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = X ∧ fullCycleType z = Y ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hmap_sum : ∀ S : Multiset ℕ, (S.map (2 * ·)).sum = 2 * S.sum := fun S => by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih, mul_add]
  have hXc : X.card = A.card + 2 := by rw [hX_eq]; simp
  have hYc : Y.card = B.card + 1 := by rw [hY_eq]; simp
  have hAB_card : A.card + B.card = p + q - 3 := by clear * - hXc hYc hXY_pq hp4; omega
  have hsum_eq : hx + hu + A.sum = hy + B.sum := by
    have hXs : 2 * hx + (2 * hu + 1) + 2 * A.sum = d := by
      rw [← hX_sum, hX_eq, Multiset.sum_cons, Multiset.sum_cons, hmap_sum]; clear * -; omega
    have hYs : (2 * hy + 1) + 2 * B.sum = d := by rw [← hY_sum, hY_eq, Multiset.sum_cons, hmap_sum]
    clear * - hXs hYs; omega
  -- Step 1: Discharge `star_X0` and `star_Y0`
  by_cases hsX : p - 1 ≤ B.card ∧ minSum (B.sort (· ≤ ·)) (p - 1) ≤ hx - 1
  · rcases multiset_split_minSum B (p - 1) hsX.1 with ⟨B1, B2, hsp, hc1, hs1, _, _⟩
    exact h3_s1_star_x0 hd_eq hp4 (by clear * - hhx2; omega) (by clear * - hhy2; omega)
      ⟨hx + hy, by ring⟩ ⟨hu, rfl⟩ (by clear * - hhu1; omega) hX_sum hY_sum hXY_pq
      hX_eq hY_eq hsp.symm hA_pos hB_pos hc1 (by rw [hs1]; clear * - hsX hhx2; omega)
  by_cases hsY : p - 1 ≤ A.card ∧ minSum (A.sort (· ≤ ·)) (p - 1) ≤ hy - 1
  · rcases multiset_split_minSum A (p - 1) hsY.1 with ⟨A1, A2, hsp, hc1, hs1, _, _⟩
    exact h3_s1_star_y0 hd_eq hp4 (by clear * - hhx2; omega) (by clear * - hhy2; omega)
      ⟨hx + hy, by ring⟩ ⟨hu, rfl⟩ (by clear * - hhu1; omega) hX_sum hY_sum hXY_pq
      hX_eq hY_eq hsp.symm hA_pos hB_pos hc1 (by rw [hs1]; clear * - hsY hhy2; omega)
  have hno_sX : p - 1 ≤ B.card → hx ≤ minSum (B.sort (· ≤ ·)) (p - 1) := fun h => by
    by_contra hlt; exact hsX ⟨h, by clear * - hlt hhx2; omega⟩
  have hno_sY : p - 1 ≤ A.card → hy ≤ minSum (A.sort (· ≤ ·)) (p - 1) := fun h => by
    by_contra hlt; exact hsY ⟨h, by clear * - hlt hhy2; omega⟩
  -- Step 2: Let `bg = max(B)`, try `odd_glue_A(2*hx, 2*bg)` via `exists_max_ivt_or_jump`
  set LB_all := B.sort (· ≤ ·)
  have hLB_len : LB_all.length = B.card := Multiset.length_sort _
  set bg := LB_all[LB_all.length - 1]'(by rw [hLB_len]; clear * - hB_card; omega)
  have hbg_mem : bg ∈ B := (Multiset.mem_sort _).mp (List.getElem_mem _)
  have hB_le_bg : ∀ b ∈ B, b ≤ bg := fun b hb => by
    have hmem : b ∈ LB_all := (Multiset.mem_sort _).mpr hb
    rcases List.getElem_of_mem hmem with ⟨idx, hidx, rfl⟩
    by_cases hlast : idx = LB_all.length - 1
    · subst hlast; exact le_rfl
    · exact List.pairwise_iff_getElem.mp (Multiset.pairwise_sort B (· ≤ ·)) idx (LB_all.length - 1) hidx
        (by rw [hLB_len]; clear * - hB_card; omega) (by clear * - hidx hlast; omega)
  have hbg_pos : 1 ≤ bg := hB_pos bg hbg_mem
  have hbg_le_hy : bg ≤ hy := hB_le_hy bg hbg_mem
  set B' := B.erase bg
  have hB_er : bg ::ₘ B' = B := Multiset.cons_erase hbg_mem
  have hB'c : B'.card = B.card - 1 := by rw [Multiset.card_erase_of_mem hbg_mem]; rfl
  have hB's : bg + B'.sum = B.sum := by have := congrArg Multiset.sum hB_er; simpa using this
  have hB'_pos : ∀ b ∈ B', 1 ≤ b := fun b hb => hB_pos b (Multiset.mem_of_mem_erase hb)
  have hB'_le : ∀ b ∈ B', b ≤ bg := fun b hb => hB_le_bg b (Multiset.mem_of_mem_erase hb)
  set LA_l := A.sort (· ≤ ·)
  set LB_l := B'.sort (· ≤ ·)
  have hLA_len : LA_l.length = A.card := Multiset.length_sort _
  have hLB'_len : LB_l.length = B'.card := Multiset.length_sort _
  have hLA_coe : (LA_l : Multiset ℕ) = A := Multiset.sort_eq _ _
  have hLB'_coe : (LB_l : Multiset ℕ) = B' := Multiset.sort_eq _ _
  have hLA_pw : LA_l.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hLB'_pw : LB_l.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  set f := p - 2
  set Wlo : ℤ := (hu : ℤ) + 2 - (bg : ℤ)
  set Whi : ℤ := (hx : ℤ) + (hu : ℤ) - 1
  have hL_hi : (minSum LB_l (f - min LA_l.length f) : ℤ) - (maxSum LA_l (min LA_l.length f) : ℤ) ≤ Whi := by
    by_cases hAf : f ≤ A.card
    · have hm : min LA_l.length f = f := by rw [hLA_len]; exact min_eq_right hAf
      rw [hm, Nat.sub_self, minSum_zero]; dsimp only [Whi]; clear * - hhx2 hhu1; omega
    · push Not at hAf
      have hm : min LA_l.length f = A.card := by rw [hLA_len]; exact min_eq_left (le_of_lt hAf)
      rw [hm]
      have hmaxA : maxSum LA_l A.card = A.sum := by
        rcases multiset_split_maxSum A A.card le_rfl with ⟨S, R, hsp, hSc, hSs, _, _⟩
        have hR0 : R = 0 := Multiset.card_eq_zero.mp (by
          have := congrArg Multiset.card hsp; rw [Multiset.card_add, hSc] at this; clear * - this; omega)
        rw [hR0, add_zero] at hsp; rw [← hSs, ← hsp]
      have hminB_le : minSum LB_l (f - A.card) ≤ B'.sum := by
        rcases multiset_split_minSum B' (f - A.card) (by clear * - hAB_card hB'c hpq hp4; dsimp only [f]; omega) with
          ⟨S, R, hsp, _, hSs, _, _⟩
        have := congrArg Multiset.sum hsp; rw [Multiset.sum_add, hSs] at this; dsimp only [LB_l]; clear * - this; omega
      rw [hmaxA]; dsimp only [Whi]; clear * - hminB_le hB's hsum_eq hhy2 hbg_pos; omega
  have hog_or : (∃ A1 A2 B1 B2 : Multiset ℕ, A1 + A2 = A ∧ B1 + B2 = B' ∧
      A1.card + B1.card = f ∧ Wlo ≤ (B1.sum : ℤ) - (A1.sum : ℤ) ∧ (B1.sum : ℤ) - (A1.sum : ℤ) ≤ Whi) ∨
      ((maxSum LB_l (f - (f - B'.card)) : ℤ) - (minSum LA_l (f - B'.card) : ℤ) < Wlo ∨
       ∃ k0, f - B'.card ≤ k0 ∧ k0 < min A.card f ∧
         Whi < (minSum LB_l (f - k0) : ℤ) - (maxSum LA_l k0 : ℤ) ∧
         (maxSum LB_l (f - (k0 + 1)) : ℤ) - (minSum LA_l (k0 + 1) : ℤ) < Wlo) := by
    by_cases hUlo : Wlo ≤ (maxSum LB_l (f - (f - B'.card)) : ℤ) - (minSum LA_l (f - B'.card) : ℤ)
    · have hgapA : maxGapOk (hx - 1) LA_l :=
        maxGapOk_of_bounds (fun x hx' => hA_pos x ((Multiset.mem_sort _).mp hx'))
          (fun x hx' => hA_le_hx x ((Multiset.mem_sort _).mp hx'))
      have hgapB : maxGapOk (bg - 1) LB_l :=
        maxGapOk_of_bounds (fun x hx' => hB'_pos x ((Multiset.mem_sort _).mp hx'))
          (fun x hx' => hB'_le x ((Multiset.mem_sort _).mp hx'))
      have hres := exists_max_ivt_or_jump LA_l LB_l hLA_pw hLB'_pw hgapA hgapB (f_free := f) (dres := 0) (A := Wlo) (B := Whi)
        (by dsimp only [Wlo, Whi]; clear * - hhx2 hbg_pos; omega)
        (by dsimp only [Wlo, Whi]; clear * - hhx2 hbg_pos; omega)
        (by dsimp only [Wlo, Whi]; clear * - hhx2 hbg_pos; omega)
        (by rw [hLA_len, hLB'_len, hB'c]; dsimp only [f]; clear * - hAB_card hpq hp4; omega)
        (by rw [hLB'_len, zero_add]; exact hUlo)
        (by rw [zero_add]; exact hL_hi)
      rcases hres with ⟨A1, A2, B1, B2, hA12, hB12, hc, hlo, hhi⟩ | ⟨k0, h1, h2, h3, h4⟩
      · rw [hLA_coe] at hA12; rw [hLB'_coe] at hB12; rw [zero_add] at hlo hhi
        exact Or.inl ⟨A1, A2, B1, B2, hA12, hB12, hc, hlo, hhi⟩
      · rw [hLB'_len] at h1; rw [hLA_len] at h2; rw [zero_add] at h3 h4
        exact Or.inr (Or.inr ⟨k0, h1, h2, h3, h4⟩)
    · push Not at hUlo; exact Or.inr (Or.inl hUlo)
  rcases hog_or with ⟨A1, A2, B1, B2, hA12, hB12, hc, hlo, hhi⟩ | hno_og
  · exact h3_s1_odd_glue_A_driver hd_eq hp4 hhx2 hhy2 hhu1 hbg_pos hX_sum hY_sum hXY_pq
      hX_eq hY_eq hbg_mem hA12 hB12 hA_pos hB_pos hc hlo hhi
  -- Step 3: Split on `bg = 1` vs `2 ≤ bg`
  by_cases hbg1 : bg = 1
  · have hB_rep : B = Multiset.replicate B.card 1 := by
      ext x; rw [Multiset.count_replicate]; split_ifs with h
      · subst h
        have h1 : ∀ b ∈ B, b = 1 := fun b hb => le_antisymm (hbg1 ▸ hB_le_bg b hb) (hB_pos b hb)
        have h2 : B = Multiset.replicate B.card 1 :=
          Multiset.eq_replicate.mpr ⟨rfl, h1⟩
        conv_lhs => rw [h2]
        simp
      · exact Multiset.count_eq_zero.mpr fun hm => h (le_antisymm (hbg1 ▸ hB_le_bg x hm) (hB_pos x hm)).symm
    have hB'_rep : B' = Multiset.replicate (B.card - 1) 1 := by
      have h1 : 1 ::ₘ B' = 1 ::ₘ Multiset.replicate (B.card - 1) 1 := by
        conv_lhs => rw [← hbg1, hB_er, hB_rep]
        obtain ⟨m, hm⟩ : ∃ m, B.card = m + 1 := ⟨B.card - 1, by clear * - hB_card; omega⟩
        rw [hm, Multiset.replicate_succ]; simp
      exact (Multiset.cons_inj_right 1).mp h1
    have hLB'_eq : LB_l = List.replicate (B.card - 1) 1 := by
      have h1 : (LB_l : Multiset ℕ) = (List.replicate (B.card - 1) 1 : Multiset ℕ) := by
        rw [hLB'_coe, hB'_rep, Multiset.coe_replicate]
      have hperm := Multiset.coe_eq_coe.mp h1
      exact List.eq_replicate_iff.mpr ⟨by rw [hperm.length_eq, List.length_replicate],
        fun x hx => List.eq_of_mem_replicate (hperm.mem_iff.mp hx)⟩
    have hY_rep : Y = (2 * hy + 1) ::ₘ Multiset.replicate B.card 2 := by
      rw [hY_eq]; conv_lhs => rw [hB_rep]
      rw [Multiset.map_replicate]
    have hno_sX' : p - 1 ≤ B.card → hx ≤ p - 1 := fun h => by
      have h1 := hno_sX h
      have hmin : minSum (B.sort (· ≤ ·)) (p - 1) = p - 1 := by
        have h2 : B.sort (· ≤ ·) = List.replicate B.card 1 := by
          have h3 : ((B.sort (· ≤ ·)) : Multiset ℕ) = (List.replicate B.card 1 : Multiset ℕ) := by
            rw [Multiset.sort_eq]; conv_lhs => rw [hB_rep]
            rw [Multiset.coe_replicate]
          have hperm := Multiset.coe_eq_coe.mp h3
          exact List.eq_replicate_iff.mpr ⟨by rw [hperm.length_eq, List.length_replicate],
            fun x hx => List.eq_of_mem_replicate (hperm.mem_iff.mp hx)⟩
        rw [h2]; simp [minSum, List.take_replicate, h]
      rw [hmin] at h1; exact h1
    have hno_og' : (maxSum (List.replicate (B.card - 1) 1) ((p - 2) - ((p - 2) - (B.card - 1))) : ℤ) -
        (minSum (A.sort (· ≤ ·)) ((p - 2) - (B.card - 1)) : ℤ) < (hu : ℤ) + 1 ∨
      ∃ k0, (p - 2) - (B.card - 1) ≤ k0 ∧ k0 < min A.card (p - 2) ∧
        (hx : ℤ) + (hu : ℤ) - 1 < ((p - 2 - k0 : ℕ) : ℤ) - (maxSum (A.sort (· ≤ ·)) k0 : ℤ) ∧
        ((p - 2 - (k0 + 1) : ℕ) : ℤ) - (minSum (A.sort (· ≤ ·)) (k0 + 1) : ℤ) < (hu : ℤ) + 1 := by
      rcases hno_og with hulo | ⟨k0, hk0_1, hk0_2, hk0_3, hk0_4⟩
      · left; rw [hLB'_eq, hB'c] at hulo; dsimp only [f, Wlo, LA_l] at hulo
        rw [hbg1] at hulo; clear * - hulo; omega
      · right; refine ⟨k0, ?_, hk0_2, ?_, ?_⟩
        · rw [hB'c] at hk0_1; exact hk0_1
        · rw [hLB'_eq] at hk0_3
          have hmin : minSum (List.replicate (B.card - 1) 1) (f - k0) = f - k0 := by
            simp [minSum, List.take_replicate, show f - k0 ≤ B.card - 1 by rw [hB'c] at hk0_1; clear * - hk0_1; omega]
          rw [hmin] at hk0_3; exact hk0_3
        · rw [hLB'_eq] at hk0_4
          have hmax : maxSum (List.replicate (B.card - 1) 1) (f - (k0 + 1)) = f - (k0 + 1) := by
            simp only [maxSum, List.drop_replicate, List.length_replicate, List.sum_replicate, smul_eq_mul, mul_one]
            rw [hB'c] at hk0_1; clear * - hk0_1; omega
          rw [hmax] at hk0_4; dsimp only [Wlo, LA_l, f] at hk0_4; rw [hbg1] at hk0_4
          clear * - hk0_4; omega
    exact h3_s1_pA_B1 hd_eq hp4 hpq hhx2 hhy2 hhu1 hhu_lt hA_card hB_card hX_sum hY_sum hXY_pq
      hX_eq hY_rep hA_pos hA_le_hx hno_sX' hno_sY hno_og'
  -- Step 4: `2 ≤ bg`!
  exact absurd (hBall1 bg hbg_mem) hbg1

private lemma proof_H1 :
    root_H1 := by
  intro d p q s hx hy hu X Y A B_sc hd_eq hp4 hpq hhx2 hhy2 hhu1 hhu_lt
    hA_card hB_card hX_sum hY_sum hXY_pq hX_eq hY_eq hA_pos hA_le_hx hBall1
  exact h3_s1_parityA_B1 hd_eq hp4 hpq hhx2 hhy2 hhu1 hhu_lt hA_card hB_card
    hX_sum hY_sum hXY_pq hX_eq hY_eq hA_pos hA_le_hx
    (fun b hb => by rw [hBall1 b hb]) (fun b hb => by rw [hBall1 b hb]; omega) hBall1

private lemma multiset_coe_cons_eq {α : Type*} (a : α) (l : List α) :
    ((a :: l : List α) : Multiset α) = a ::ₘ (l : Multiset α) := rfl

private lemma c2k_leaf_free_stars_z (L : List ℕ) (hk : 2 ≤ L.length) (hL : ∀ x ∈ L, 2 ≤ x)
    {m : ℕ} (hm : 2 ≤ m) (r1 r2 : Fin L.length → ℕ) :
    let k := L.length
    let T1 := ∑ i : Fin k, r1 i
    let T2 := ∑ i : Fin k, r2 i
    let Y_deg : Fin k → ℕ := fun i => L[i.val]
    let Z_new : Fin k → ℕ := fun i => L[i.val] + (r1 i + r2 i) * m
    ∃ (x y z : Perm (Fin (L.sum + (T1 + T2) * m)))
      (uE uO : Fin k → Fin (L.sum + (T1 + T2) * m)),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = (k + T1) ::ₘ (k + T2) ::ₘ
        Multiset.replicate (L.sum - 2 * k + (T1 + T2) * (m - 1)) 1 ∧
      fullCycleType y = (L : Multiset ℕ) + Multiset.replicate (T1 + T2) m ∧
      fullCycleType z = Multiset.ofList (List.ofFn Z_new) ∧
      (∀ i : Fin k, oL y (uE i) = Y_deg i ∧
        oL y (uO ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩) = Y_deg i ∧
        y.SameCycle (uE i) (uO ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩)) ∧
      (∀ i : Fin k, oL z (uE i) = Z_new i ∧ oL z (uO i) = Z_new i ∧ z.SameCycle (uE i) (uO i)) ∧
      (∀ i : Fin k, oL x (y (uO i)) = k + T1 ∧ oL x (y (uE i)) = k + T2 ∧
        ¬ x.SameCycle (y (uO i)) (y (uE i))) ∧
      (∀ i j : Fin k, i ≠ j → ¬ y.SameCycle (uE i) (uE j)) ∧
      (∀ i j : Fin k, i ≠ j → ¬ z.SameCycle (uE i) (uE j)) ∧
      (∀ i j : Fin k, x.SameCycle (y (uO i)) (y (uO j)) ∧ x.SameCycle (y (uE i)) (y (uE j))) := by
  intro k T1 T2 Y_deg Z_new
  rcases c2k_of_eq_list L hk hL with
    ⟨x0, y0, z0, uE0, uO0, hxyz0, htr0, hfx0, hfy0, hfz0, hy0, hz0, hx0, hyd0, hzd0, hxsc0⟩
  have hofFn : List.ofFn Y_deg = L := List.ofFn_getElem
  have hfy0' : fullCycleType y0 = Multiset.ofList (List.ofFn Y_deg) + 0 := by
    rw [hfy0, hofFn, add_zero]
  have hfz0' : fullCycleType z0 = Multiset.ofList (List.ofFn Y_deg) + 0 := by
    rw [hfz0, hofFn, add_zero]
  rcases c2k_attach_m_stars_z hk (by omega : 1 ≤ m) x0 y0 z0 uE0 uO0 hxyz0 htr0 hfx0
    hfy0' hfz0' hy0 hz0 hx0 hyd0 hzd0 hxsc0 r1 r2 with
    ⟨x, y, z, uE, uO, hxyz, htr, hfx, hfy, hfz, hy, hz, hx, hyd, hzd, hxsc⟩
  rw [hofFn, add_zero] at hfy
  rw [add_zero] at hfz
  exact ⟨x, y, z, uE, uO, hxyz, htr, hfx, hfy, hfz, hy, hz, hx, hyd, hzd, hxsc⟩

/-- Leaf-free / arbitrary-parity `C_{2k}` equal-list base + `m`-stars attached to white vertices
    (`y`), adding `m^{T1+T2}` to `z` while preserving the full `uE, uO` invariant. -/

private lemma c4_of_sum_eq {y0 y1 z0 z1 : ℕ}
    (hy0 : 2 ≤ y0) (hy1 : 2 ≤ y1) (hz0 : 2 ≤ z0) (hz1 : 2 ≤ z1)
    (hsum : y0 + y1 = z0 + z1) :
    ∃ (x y z : Perm (Fin (y0 + y1))) (uE uO : Fin 2 → Fin (y0 + y1)),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = 2 ::ₘ 2 ::ₘ Multiset.replicate (y0 + y1 - 4) 1 ∧
      fullCycleType y = y0 ::ₘ {y1} ∧
      fullCycleType z = z0 ::ₘ {z1} ∧
      oL y (uE 0) = y0 ∧ oL y (uO 1) = y0 ∧ y.SameCycle (uE 0) (uO 1) ∧
      oL y (uE 1) = y1 ∧ oL y (uO 0) = y1 ∧ y.SameCycle (uE 1) (uO 0) ∧
      ¬ y.SameCycle (uE 0) (uE 1) ∧
      oL z (uE 0) = z0 ∧ oL z (uO 0) = z0 ∧ z.SameCycle (uE 0) (uO 0) ∧
      oL z (uE 1) = z1 ∧ oL z (uO 1) = z1 ∧ z.SameCycle (uE 1) (uO 1) ∧
      ¬ z.SameCycle (uE 0) (uE 1) ∧
      (∀ i : Fin 2, oL x (y (uO i)) = 2 ∧ oL x (y (uE i)) = 2 ∧
        ¬ x.SameCycle (y (uO i)) (y (uE i))) ∧
      x.SameCycle (y (uO 0)) (y (uO 1)) ∧ x.SameCycle (y (uE 0)) (y (uE 1)) := by
  by_cases hle : y0 ≤ z0
  · let eE : Fin 2 → ℕ := ![y0 - 1, z1 - 1]
    let eO : Fin 2 → ℕ := ![z0 - y0 + 1, 1]
    have heE : ∀ i : Fin 2, 1 ≤ eE i := by intro i; fin_cases i <;> dsimp [eE] <;> omega
    have heO : ∀ i : Fin 2, 1 ≤ eO i := by intro i; fin_cases i <;> dsimp [eO] <;> omega
    rcases cycle_2k_of_edges 2 le_rfl eE eO heE heO with
      ⟨x, y, z, uE, uO, hxyz, htr, hfx, hfy, hfz, hy, hz, hx, hyd, hzd, hxsc⟩
    have hD : (∑ i : Fin 2, (eE i + eO i)) = y0 + y1 := by
      simp [Fin.sum_univ_two, eE, eO]; clear * - hy0 hy1 hz0 hz1 hsum hle; omega
    have hfy' : fullCycleType y = y0 ::ₘ {y1} := by
      rw [hfy]; simp [List.ofFn_succ, eE, eO]
      have h1 : y0 - 1 + 1 = y0 := by clear * - hy0; omega
      have h2 : z1 - 1 + (z0 - y0 + 1) = y1 := by clear * - hy0 hy1 hz0 hz1 hsum hle; omega
      rw [h1, h2]; rfl
    have hfz' : fullCycleType z = z0 ::ₘ {z1} := by
      rw [hfz]; simp [List.ofFn_succ, eE, eO]
      have h1 : y0 - 1 + (z0 - y0 + 1) = z0 := by clear * - hy0 hz0 hle; omega
      have h2 : z1 - 1 + 1 = z1 := by clear * - hz1; omega
      rw [h1, h2]; rfl
    have hyE0 : oL y (uE 0) = y0 := by have := (hy 0).1; dsimp [eE, eO] at this; clear * - this hy0; omega
    have hyO1 : oL y (uO 1) = y0 := by have := (hy 0).2.1; dsimp [eE, eO] at this; clear * - this hy0; omega
    have hysc0 : y.SameCycle (uE 0) (uO 1) := (hy 0).2.2
    have hyE1 : oL y (uE 1) = y1 := by have := (hy 1).1; dsimp [eE, eO] at this; clear * - this hy0 hy1 hz0 hz1 hsum hle; omega
    have hyO0 : oL y (uO 0) = y1 := by have := (hy 1).2.1; dsimp [eE, eO] at this; clear * - this hy0 hy1 hz0 hz1 hsum hle; omega
    have hysc1 : y.SameCycle (uE 1) (uO 0) := (hy 1).2.2
    have hzE0 : oL z (uE 0) = z0 := by have := (hz 0).1; dsimp [eE, eO] at this; clear * - this hy0 hz0 hle; omega
    have hzO0 : oL z (uO 0) = z0 := by have := (hz 0).2.1; dsimp [eE, eO] at this; clear * - this hy0 hz0 hle; omega
    have hzsc0 : z.SameCycle (uE 0) (uO 0) := (hz 0).2.2
    have hzE1 : oL z (uE 1) = z1 := by have := (hz 1).1; dsimp [eE, eO] at this; clear * - this hz1; omega
    have hzO1 : oL z (uO 1) = z1 := by have := (hz 1).2.1; dsimp [eE, eO] at this; clear * - this hz1; omega
    have hzsc1 : z.SameCycle (uE 1) (uO 1) := (hz 1).2.2
    have hfx' : fullCycleType x = 2 ::ₘ 2 ::ₘ Multiset.replicate ((∑ i : Fin 2, (eE i + eO i)) - 4) 1 := by
      simpa using hfx
    have hyd01 : ¬ y.SameCycle (uE 0) (uE 1) := hyd 0 1 (by decide)
    have hzd01 : ¬ z.SameCycle (uE 0) (uE 1) := hzd 0 1 (by decide)
    have hxO01 : x.SameCycle (y (uO 0)) (y (uO 1)) := (hxsc 0 1).1
    have hxE01 : x.SameCycle (y (uE 0)) (y (uE 1)) := (hxsc 0 1).2
    have hpack :
        ∃ (x y z : Perm (Fin (∑ i : Fin 2, (eE i + eO i)))) (uE uO : Fin 2 → Fin (∑ i : Fin 2, (eE i + eO i))),
          x * y * z = 1 ∧ Transitive x y z ∧
          fullCycleType x = 2 ::ₘ 2 ::ₘ Multiset.replicate ((∑ i : Fin 2, (eE i + eO i)) - 4) 1 ∧
          fullCycleType y = y0 ::ₘ {y1} ∧ fullCycleType z = z0 ::ₘ {z1} ∧
          oL y (uE 0) = y0 ∧ oL y (uO 1) = y0 ∧ y.SameCycle (uE 0) (uO 1) ∧
          oL y (uE 1) = y1 ∧ oL y (uO 0) = y1 ∧ y.SameCycle (uE 1) (uO 0) ∧
          ¬ y.SameCycle (uE 0) (uE 1) ∧
          oL z (uE 0) = z0 ∧ oL z (uO 0) = z0 ∧ z.SameCycle (uE 0) (uO 0) ∧
          oL z (uE 1) = z1 ∧ oL z (uO 1) = z1 ∧ z.SameCycle (uE 1) (uO 1) ∧
          ¬ z.SameCycle (uE 0) (uE 1) ∧
          (∀ i : Fin 2, oL x (y (uO i)) = 2 ∧ oL x (y (uE i)) = 2 ∧
            ¬ x.SameCycle (y (uO i)) (y (uE i))) ∧
          x.SameCycle (y (uO 0)) (y (uO 1)) ∧ x.SameCycle (y (uE 0)) (y (uE 1)) :=
      ⟨x, y, z, uE, uO, hxyz, htr, hfx', hfy', hfz',
        hyE0, hyO1, hysc0, hyE1, hyO0, hysc1, hyd01,
        hzE0, hzO0, hzsc0, hzE1, hzO1, hzsc1, hzd01, hx, hxO01, hxE01⟩
    rwa [hD] at hpack
  · let eE : Fin 2 → ℕ := ![z0 - 1, y1 - 1]
    let eO : Fin 2 → ℕ := ![1, y0 - z0 + 1]
    have heE : ∀ i : Fin 2, 1 ≤ eE i := by intro i; fin_cases i <;> dsimp [eE] <;> omega
    have heO : ∀ i : Fin 2, 1 ≤ eO i := by intro i; fin_cases i <;> dsimp [eO] <;> omega
    rcases cycle_2k_of_edges 2 le_rfl eE eO heE heO with
      ⟨x, y, z, uE, uO, hxyz, htr, hfx, hfy, hfz, hy, hz, hx, hyd, hzd, hxsc⟩
    have hD : (∑ i : Fin 2, (eE i + eO i)) = y0 + y1 := by
      simp [Fin.sum_univ_two, eE, eO]; clear * - hy0 hy1 hz0 hz1 hsum hle; omega
    have hfy' : fullCycleType y = y0 ::ₘ {y1} := by
      rw [hfy]; simp [List.ofFn_succ, eE, eO]
      have h1 : z0 - 1 + (y0 - z0 + 1) = y0 := by clear * - hy0 hz0 hle; omega
      have h2 : y1 - 1 + 1 = y1 := by clear * - hy1; omega
      rw [h1, h2]; rfl
    have hfz' : fullCycleType z = z0 ::ₘ {z1} := by
      rw [hfz]; simp [List.ofFn_succ, eE, eO]
      have h1 : z0 - 1 + 1 = z0 := by clear * - hz0; omega
      have h2 : y1 - 1 + (y0 - z0 + 1) = z1 := by clear * - hy0 hy1 hz0 hz1 hsum hle; omega
      rw [h1, h2]; rfl
    have hyE0 : oL y (uE 0) = y0 := by have := (hy 0).1; dsimp [eE, eO] at this; clear * - this hy0 hz0 hle; omega
    have hyO1 : oL y (uO 1) = y0 := by have := (hy 0).2.1; dsimp [eE, eO] at this; clear * - this hy0 hz0 hle; omega
    have hysc0 : y.SameCycle (uE 0) (uO 1) := (hy 0).2.2
    have hyE1 : oL y (uE 1) = y1 := by have := (hy 1).1; dsimp [eE, eO] at this; clear * - this hy1; omega
    have hyO0 : oL y (uO 0) = y1 := by have := (hy 1).2.1; dsimp [eE, eO] at this; clear * - this hy1; omega
    have hysc1 : y.SameCycle (uE 1) (uO 0) := (hy 1).2.2
    have hzE0 : oL z (uE 0) = z0 := by have := (hz 0).1; dsimp [eE, eO] at this; clear * - this hz0; omega
    have hzO0 : oL z (uO 0) = z0 := by have := (hz 0).2.1; dsimp [eE, eO] at this; clear * - this hz0; omega
    have hzsc0 : z.SameCycle (uE 0) (uO 0) := (hz 0).2.2
    have hzE1 : oL z (uE 1) = z1 := by have := (hz 1).1; dsimp [eE, eO] at this; clear * - this hy0 hy1 hz0 hz1 hsum hle; omega
    have hzO1 : oL z (uO 1) = z1 := by have := (hz 1).2.1; dsimp [eE, eO] at this; clear * - this hy0 hy1 hz0 hz1 hsum hle; omega
    have hzsc1 : z.SameCycle (uE 1) (uO 1) := (hz 1).2.2
    have hfx' : fullCycleType x = 2 ::ₘ 2 ::ₘ Multiset.replicate ((∑ i : Fin 2, (eE i + eO i)) - 4) 1 := by
      simpa using hfx
    have hyd01 : ¬ y.SameCycle (uE 0) (uE 1) := hyd 0 1 (by decide)
    have hzd01 : ¬ z.SameCycle (uE 0) (uE 1) := hzd 0 1 (by decide)
    have hxO01 : x.SameCycle (y (uO 0)) (y (uO 1)) := (hxsc 0 1).1
    have hxE01 : x.SameCycle (y (uE 0)) (y (uE 1)) := (hxsc 0 1).2
    have hpack :
        ∃ (x y z : Perm (Fin (∑ i : Fin 2, (eE i + eO i)))) (uE uO : Fin 2 → Fin (∑ i : Fin 2, (eE i + eO i))),
          x * y * z = 1 ∧ Transitive x y z ∧
          fullCycleType x = 2 ::ₘ 2 ::ₘ Multiset.replicate ((∑ i : Fin 2, (eE i + eO i)) - 4) 1 ∧
          fullCycleType y = y0 ::ₘ {y1} ∧ fullCycleType z = z0 ::ₘ {z1} ∧
          oL y (uE 0) = y0 ∧ oL y (uO 1) = y0 ∧ y.SameCycle (uE 0) (uO 1) ∧
          oL y (uE 1) = y1 ∧ oL y (uO 0) = y1 ∧ y.SameCycle (uE 1) (uO 0) ∧
          ¬ y.SameCycle (uE 0) (uE 1) ∧
          oL z (uE 0) = z0 ∧ oL z (uO 0) = z0 ∧ z.SameCycle (uE 0) (uO 0) ∧
          oL z (uE 1) = z1 ∧ oL z (uO 1) = z1 ∧ z.SameCycle (uE 1) (uO 1) ∧
          ¬ z.SameCycle (uE 0) (uE 1) ∧
          (∀ i : Fin 2, oL x (y (uO i)) = 2 ∧ oL x (y (uE i)) = 2 ∧
            ¬ x.SameCycle (y (uO i)) (y (uE i))) ∧
          x.SameCycle (y (uO 0)) (y (uO 1)) ∧ x.SameCycle (y (uE 0)) (y (uE 1)) :=
      ⟨x, y, z, uE, uO, hxyz, htr, hfx', hfy', hfz',
        hyE0, hyO1, hysc0, hyE1, hyO0, hysc1, hyd01,
        hzE0, hzO0, hzsc0, hzE1, hzO1, hzsc1, hzd01, hx, hxO01, hxE01⟩
    rwa [hD] at hpack

private lemma glue_c4_yz {d p q s y0 y1 z0 z1 w1 v2 d1 d2 : ℕ}
    {B C B1 B2 C1 C2 : Multiset ℕ}
    (hy0 : 2 ≤ y0) (hy1 : 2 ≤ y1) (hz0 : 2 ≤ z0) (hz1 : 2 ≤ z1)
    (hsum0 : y0 + y1 = z0 + z1)
    (hd_eq : p + q + s = d) (hd12 : y0 + y1 + d1 + d2 = d)
    (hB_eq : B = (y0 + w1) ::ₘ y1 ::ₘ (B1 + B2))
    (hC_eq : C = (z0 + v2) ::ₘ z1 ::ₘ (C1 + C2))
    (hcard1 : 2 + (B1.card + C1.card) = p) (hcard2 : 2 + (B2.card + C2.card) = q)
    (h1_le : B1.card + C1.card ≤ d1) (h2_le : B2.card + C2.card ≤ d2)
    (ht1 : HasMultiTree d1 (w1 ::ₘ B1) C1)
    (ht2 : HasMultiTree d2 B2 (v2 ::ₘ C2)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases c4_of_sum_eq hy0 hy1 hz0 hz1 hsum0 with
    ⟨x0, y0p, z0p, uE, uO, hxyz0, htr0, hfx0, hfy0, hfz0,
     _, hyO1, _, _, _, _, _, hzE0, _, _, _, _, _, _, hx0, _, hxEsc⟩
  rcases glue_multiTree_at_y_track x0 y0p z0p (uO 1) hxyz0 htr0 hfx0 hfy0 hfz0
    hyO1 (hx0 1).1 ht1 with
    ⟨x1, y1p, z1p, hfx1, hfy1, hfz1, hxyz1, htr1, _, _, _, _, hx_other, _, _, hz_eq, _⟩
  have hE0_z : oL z1p (finSumFinEquiv (Sum.inl (uE 0))) = z0 :=
    (hz_eq (uE 0)).trans hzE0
  have hE0_x : oL x1 (y1p (finSumFinEquiv (Sum.inl (uE 0)))) = 2 := by
    have hnot : ¬ x0.SameCycle (y0p (uO 1)) (y0p (uE 0)) := fun hsc =>
      (hx0 1).2.2 (hsc.trans hxEsc)
    exact (hx_other (uE 0) hnot).1.trans (hx0 0).2.1
  have hfx1' : fullCycleType x1 = p ::ₘ 2 ::ₘ Multiset.replicate ((y0 + y1 - 4) + (d1 - (B1.card + C1.card))) 1 := by
    rw [hfx1, hcard1, Multiset.cons_swap]
  have hfz1' : fullCycleType z1p = z0 ::ₘ (z1 ::ₘ C1) := by
    rw [hfz1]; simp only [Multiset.cons_add, Multiset.singleton_add]
  rcases glue_multiTree_at_z_track x1 y1p z1p (finSumFinEquiv (Sum.inl (uE 0)))
    hxyz1 htr1 hfx1' hfy1 hfz1' hE0_z hE0_x ht2 with
    ⟨x2, y2p, z2p, hfx2, hfy2, hfz2, hxyz2, htr2, _, _, _, _, _, _, _, _, _⟩
  refine realizable_cast hd12 ⟨x2, y2p, z2p, ?_, ?_, ?_, hxyz2, htr2⟩
  · rw [hfx2, hcard2]
    have hs_eq : (y0 + y1 - 4) + (d1 - (B1.card + C1.card)) + (d2 - (B2.card + C2.card)) = s := by
      clear * - hy0 hy1 hd_eq hd12 hcard1 hcard2 h1_le h2_le; omega
    rw [hs_eq]
  · rw [hfy2, hB_eq]; simp only [Multiset.cons_add, Multiset.singleton_add]
  · rw [hfz2, hC_eq]; simp only [Multiset.cons_add]

private lemma glue_c2k_stars_z_1mt {d p q s m v_att d2 : ℕ} (L : List ℕ)
    (hk : 2 ≤ L.length) (hL : ∀ x ∈ L, 2 ≤ x) (hm : 2 ≤ m)
    (r1 r2 : Fin L.length → ℕ) {B C B2 C2 : Multiset ℕ}
    (hr0 : r1 ⟨0, by omega⟩ = 0 ∧ r2 ⟨0, by omega⟩ = 0)
    (hd_eq : p + q + s = d)
    (hd2_eq : L.sum + ((∑ i : Fin L.length, r1 i) + (∑ i : Fin L.length, r2 i)) * m + d2 = d)
    (hp_eq : L.length + (∑ i : Fin L.length, r1 i) = p)
    (hq_eq : L.length + (∑ i : Fin L.length, r2 i) + (B2.card + C2.card) = q)
    (h2_le : B2.card + C2.card ≤ d2)
    (hB_eq : B = (L : Multiset ℕ) + Multiset.replicate ((∑ i : Fin L.length, r1 i) + (∑ i : Fin L.length, r2 i)) m + B2)
    (hC_eq : C = (L[0]'(by omega) + v_att) ::ₘ
      ((Multiset.ofList (List.ofFn fun i : Fin L.length => L[i.val] + (r1 i + r2 i) * m)).erase (L[0]'(by omega))) + C2)
    (ht2 : HasMultiTree d2 B2 (v_att ::ₘ C2)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases c2k_leaf_free_stars_z L hk hL hm r1 r2 with
    ⟨x0, y0, z0, uE, uO, hxyz0, htr0, hfx0, hfy0, hfz0, _, hz0, hx0, _, _, _⟩
  let i0 : Fin L.length := ⟨0, by omega⟩
  have hZ0 : L[i0.val] + (r1 i0 + r2 i0) * m = L[0]'(by omega) := by
    simp [i0, hr0.1, hr0.2]
  have hzE0 : oL z0 (uE i0) = L[0]'(by omega) := by
    have := (hz0 i0).1; simpa [hZ0] using this
  have hxE0 : oL x0 (y0 (uE i0)) = L.length + ∑ i : Fin L.length, r2 i := (hx0 i0).2.1
  have hfx0' : fullCycleType x0 = p ::ₘ (L.length + ∑ i : Fin L.length, r2 i) ::ₘ
      Multiset.replicate (L.sum - 2 * L.length + ((∑ i : Fin L.length, r1 i) + (∑ i : Fin L.length, r2 i)) * (m - 1)) 1 := by
    rw [hfx0, hp_eq]
  have hmemZ : L[0]'(by omega) ∈ Multiset.ofList (List.ofFn fun i : Fin L.length => L[i.val] + (r1 i + r2 i) * m) := by
    rw [Multiset.mem_coe, List.mem_ofFn]; exact ⟨i0, hZ0⟩
  have hfz0' : fullCycleType z0 = (L[0]'(by omega)) ::ₘ
      ((Multiset.ofList (List.ofFn fun i : Fin L.length => L[i.val] + (r1 i + r2 i) * m)).erase (L[0]'(by omega))) := by
    rw [hfz0, Multiset.cons_erase hmemZ]
  rcases glue_multiTree_at_z_track x0 y0 z0 (uE i0) hxyz0 htr0 hfx0' hfy0 hfz0' hzE0 hxE0 ht2 with
    ⟨x1, y1, z1, hfx1, hfy1, hfz1, hxyz1, htr1, _, _, _, _, _, _, _, _, _⟩
  refine realizable_cast hd2_eq ⟨x1, y1, z1, ?_, ?_, ?_, hxyz1, htr1⟩
  · rw [hfx1, hq_eq]
    have hL2 : 2 * L.length ≤ L.sum := by
      have h1 : 2 * (L : Multiset ℕ).card ≤ (L : Multiset ℕ).sum :=
        multiset_sum_ge_mul_card_comm (fun x hx => hL x (Multiset.mem_coe.mp hx))
      simpa using h1
    have hs_eq : (L.sum - 2 * L.length + ((∑ i : Fin L.length, r1 i) + (∑ i : Fin L.length, r2 i)) * (m - 1)) +
        (d2 - (B2.card + C2.card)) = s := by
      set T1 := ∑ i : Fin L.length, r1 i
      set T2 := ∑ i : Fin L.length, r2 i
      have hmul : (T1 + T2) * m = (T1 + T2) * (m - 1) + (T1 + T2) := by
        have := Nat.mul_add (T1 + T2) (m - 1) 1
        rw [Nat.sub_add_cancel (by clear * - hm; omega), mul_one] at this; exact this
      clear * - hd_eq hd2_eq hp_eq hq_eq h2_le hL2 hmul; omega
    rw [hs_eq]
  · rw [hfy1, hB_eq]
  · rw [hfz1, hC_eq, Multiset.cons_add]

private lemma maxSum_zero (L : List ℕ) : maxSum L 0 = 0 := by simp [maxSum]

private lemma h3_s1_pA_ulo_c4 {d p q s hx hy bg : ℕ} {X Y A B : Multiset ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p)
    (hhx2 : 2 ≤ hx) (_hhy2 : 2 ≤ hy) (hbg2 : 2 ≤ bg)
    (hX_sum : X.sum = d) (hY_sum : Y.sum = d) (hXY_pq : X.card + Y.card = p + q)
    (hX_eq : X = (2 * hx) ::ₘ (2 * (hx - 1) + 1) ::ₘ A.map (2 * ·))
    (hY_eq : Y = (2 * hy + 1) ::ₘ B.map (2 * ·))
    (hA_pos : ∀ a ∈ A, 1 ≤ a) (hB_pos : ∀ b ∈ B, 1 ≤ b)
    (hA_card : 2 ≤ A.card) (hbg_mem : bg ∈ B)
    (hBc : B.card = p - 1) (hBs : B.sum = hx) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = X ∧ fullCycleType z = Y ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hmap_sum : ∀ S : Multiset ℕ, (S.map (2 * ·)).sum = 2 * S.sum := fun S => by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih, mul_add]
  rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (show 0 < A.card by clear * - hA_card; omega)) with ⟨a1, ha1⟩
  have ha1_pos : 1 ≤ a1 := hA_pos a1 ha1
  set A' := A.erase a1
  set B' := B.erase bg
  have hA_er : a1 ::ₘ A' = A := Multiset.cons_erase ha1
  have hB_er : bg ::ₘ B' = B := Multiset.cons_erase hbg_mem
  have hB's : B'.sum = hx - bg := by
    have := congrArg Multiset.sum hB_er; rw [Multiset.sum_cons, hBs] at this; clear * - this; omega
  have hB'c : B'.card = p - 2 := by
    have := congrArg Multiset.card hB_er; rw [Multiset.card_cons, hBc] at this; clear * - this; omega
  have hB'_pos : 1 ≤ B'.sum := by
    have h1 : 1 * B'.card ≤ B'.sum := multiset_sum_ge_mul_card_comm (fun b hb => hB_pos b (Multiset.mem_of_mem_erase hb))
    rw [one_mul, hB'c] at h1; clear * - h1 hp4; omega
  have hbg_lt_hx : bg < hx := by
    have := congrArg Multiset.sum hB_er; rw [Multiset.sum_cons, hBs] at this; clear * - this hB'_pos; omega
  have hA's : a1 + A'.sum = A.sum := by
    have := congrArg Multiset.sum hA_er; simpa using this
  have hsum_eq : 2 * hx - 1 + A.sum = hy + hx := by
    have hXs : 2 * hx + (2 * (hx - 1) + 1) + 2 * A.sum = d := by
      rw [← hX_sum, hX_eq, Multiset.sum_cons, Multiset.sum_cons, hmap_sum]; clear * -; omega
    have hYs : (2 * hy + 1) + 2 * B.sum = d := by rw [← hY_sum, hY_eq, Multiset.sum_cons, hmap_sum]
    rw [hBs] at hYs; clear * - hXs hYs hhx2; omega
  set y0 := 2 * bg
  set y1 := 2 * a1
  set z0 := 2 * a1
  set z1 := 2 * bg
  set w1 := 2 * (hx - bg)
  set v2 := 2 * hy + 1 - 2 * a1
  set d1 := w1
  set d2 := v2
  have hv2_eq : v2 = (2 * (hx - 1) + 1) + 2 * A'.sum := by
    dsimp only [v2]; clear * - hsum_eq hA's hhx2 ha1_pos; omega
  have ha1_lt_hy : 2 * a1 < 2 * hy + 1 := by
    have : 2 * (hx - 1) + 1 + 2 * A'.sum + 2 * a1 = 2 * hy + 1 := by
      clear * - hsum_eq hA's hhx2; omega
    clear * - this hhx2; omega
  have ht1 : HasMultiTree d1 {w1} (B'.map (2 * ·)) :=
    hasMultiTree_singleton_left (Multiset.card_pos.mp (by rw [Multiset.card_map, hB'c]; clear * - hp4; omega))
      (fun y hy' => by
        rcases Multiset.mem_map.mp hy' with ⟨b, hb, rfl⟩
        have := hB_pos b (Multiset.mem_of_mem_erase hb); clear * - this; omega)
      (by rw [hmap_sum, hB's])
  have ht2 : HasMultiTree d2 ((2 * (hx - 1) + 1) ::ₘ A'.map (2 * ·)) {v2} :=
    hasMultiTree_singleton_right Multiset.cons_ne_zero
      (fun x hx' => by
        rcases Multiset.mem_cons.mp hx' with rfl | hx''
        · clear * - hhx2; omega
        · rcases Multiset.mem_map.mp hx'' with ⟨a, ha, rfl⟩
          have := hA_pos a (Multiset.mem_of_mem_erase ha); clear * - this; omega)
      (by rw [Multiset.sum_cons, hmap_sum]; exact hv2_eq.symm)
  have hXc : X.card = A.card + 2 := by rw [hX_eq]; simp
  have hYc : Y.card = B.card + 1 := by rw [hY_eq]; simp
  have hA'c : A'.card + 1 = A.card := by have := congrArg Multiset.card hA_er; simpa using this
  refine glue_c4_yz (y0 := y0) (y1 := y1) (z0 := z0) (z1 := z1) (w1 := w1) (v2 := v2)
      (d1 := d1) (d2 := d2) (B1 := 0) (B2 := (2 * (hx - 1) + 1) ::ₘ A'.map (2 * ·))
      (C1 := B'.map (2 * ·)) (C2 := 0)
      (by dsimp only [y0]; clear * - hbg2; omega)
      (by dsimp only [y1]; clear * - ha1_pos; omega)
      (by dsimp only [z0]; clear * - ha1_pos; omega)
      (by dsimp only [z1]; clear * - hbg2; omega)
      (by dsimp only [y0, y1, z0, z1]; ring) hd_eq ?_ ?_ ?_ ?_ ?_ ?_ ?_ ht1 ht2
  · have hYs : (2 * hy + 1) + 2 * hx = d := by rw [← hY_sum, hY_eq, Multiset.sum_cons, hmap_sum, hBs]
    dsimp only [y0, y1, d1, d2, w1, v2]; clear * - hYs hbg_lt_hx ha1_lt_hy; omega
  · rw [zero_add, hX_eq, ← hA_er, Multiset.map_cons]
    have hw : y0 + w1 = 2 * hx := by dsimp only [y0, w1]; clear * - hbg_lt_hx; omega
    rw [hw]; dsimp only [y1]; congr 1; exact Multiset.cons_swap _ _ _
  · rw [add_zero, hY_eq, ← hB_er, Multiset.map_cons]
    have hv : z0 + v2 = 2 * hy + 1 := by dsimp only [z0, v2]; clear * - ha1_lt_hy; omega
    rw [hv]
  · simp [hB'c]; clear * - hp4; omega
  · simp; clear * - hXc hYc hXY_pq hBc hA'c hp4; omega
  · simp only [Multiset.card_zero, zero_add, Multiset.card_map, hB'c, d1, w1]
    have h1 : 1 * B'.card ≤ B'.sum := multiset_sum_ge_mul_card_comm (fun b hb => hB_pos b (Multiset.mem_of_mem_erase hb))
    rw [one_mul, hB'c, hB's] at h1; clear * - h1; omega
  · simp only [Multiset.card_cons, Multiset.card_map, Multiset.card_zero, add_zero, d2, hv2_eq]
    have h1 : 1 * A'.card ≤ A'.sum := multiset_sum_ge_mul_card_comm (fun a ha => hA_pos a (Multiset.mem_of_mem_erase ha))
    clear * - h1 hhx2; omega

private lemma h3_s1_pA_fam2_le {d p q s hy bg a : ℕ} {X Y B : Multiset ℕ}
    (hd_eq : p + q + s = d) (hpq : p ≤ q)
    (hhy2 : 2 ≤ hy) (hbg2 : 2 ≤ bg) (hbg_mem : bg ∈ B)
    (hX_sum : X.sum = d) (hY_sum : Y.sum = d) (hXY_pq : X.card + Y.card = p + q)
    (hX_eq : X = 4 ::ₘ 3 ::ₘ Multiset.replicate a 2)
    (hY_eq : Y = (2 * hy + 1) ::ₘ B.map (2 * ·))
    (hB_pos : ∀ b ∈ B, 1 ≤ b) (hB_card : 3 ≤ B.card) (hB_le_p : B.card + 1 ≤ p) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = X ∧ fullCycleType z = Y ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hmap_sum : ∀ S : Multiset ℕ, (S.map (2 * ·)).sum = 2 * S.sum := fun S => by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons x t ih => simp [ih, mul_add]
  set B' := B.erase bg
  have hB_er : bg ::ₘ B' = B := Multiset.cons_erase hbg_mem
  have hB'c : B'.card = B.card - 1 := by rw [Multiset.card_erase_of_mem hbg_mem]; rfl
  have hB's : bg + B'.sum = B.sum := by have := congrArg Multiset.sum hB_er; simpa using this
  set LB := B'.sort (· ≤ ·)
  have hLB_len : LB.length = B'.card := Multiset.length_sort _
  have hLB_coe : (LB : Multiset ℕ) = B' := Multiset.sort_eq _ _
  have hLB_pos : ∀ b ∈ LB, 1 ≤ b := fun b hb => hB_pos b (Multiset.mem_of_mem_erase ((Multiset.mem_sort _).mp hb))
  set k := B.card + 1
  set L : List ℕ := 3 :: 4 :: List.replicate (B.card - 1) 2
  have hL_len : L.length = k := by simp [L, k]; clear * - hB_card; omega
  have hL_sum : L.sum = 7 + 2 * (B.card - 1) := by simp [L]; clear * -; omega
  have hL2 : ∀ x ∈ L, 2 ≤ x := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx1
    · decide
    · rcases List.mem_cons.mp hx1 with rfl | hx2
      · decide
      · rw [List.mem_replicate] at hx2; rw [hx2.2]
  have hXs : 7 + 2 * a = d := by rw [← hX_sum, hX_eq]; simp; clear * -; omega
  have hYs : (2 * hy + 1) + 2 * B.sum = d := by rw [← hY_sum, hY_eq, Multiset.sum_cons, hmap_sum]
  have hXc : X.card = a + 2 := by rw [hX_eq]; simp
  have hYc : Y.card = B.card + 1 := by rw [hY_eq]; simp
  have ha_eq : a = (p - k) + (q - k) + (B.card - 1) := by
    dsimp only [k]; clear * - hXc hYc hXY_pq hB_le_p hpq hB_card; omega
  set rtot : Fin L.length → ℕ := fun i =>
    if h0 : i.val = 0 then hy - 1
    else if h1 : i.val = 1 then bg - 2
    else LB[i.val - 2]'(by have hi : i.val < L.length := i.isLt; rw [hLB_len, hB'c]; dsimp only [k] at hL_len; clear * - hi hL_len h0 h1; omega) - 1
  have hmap_sub : ∀ (M : List ℕ), (∀ x ∈ M, 1 ≤ x) → (M.map (· - 1)).sum + M.length = M.sum := fun M hM => by
    induction M with
    | nil => simp
    | cons x t ih =>
      have hx := hM x (by simp); have ht := ih (fun y hy => hM y (by simp [hy]))
      simp only [List.map_cons, List.sum_cons, List.length_cons]; clear * - hx ht; omega
  have hrtot_sum : ∑ i : Fin L.length, rtot i = (p - k) + (q - k) := by
    rw [← List.sum_ofFn]
    have hlist : List.ofFn rtot = (hy - 1) :: (bg - 2) :: LB.map (· - 1) := by
      apply List.ext_getElem
      · simp [hL_len, hLB_len, hB'c, k]; clear * - hB_card; omega
      · intro i hi1 hi2
        rw [List.getElem_ofFn]
        rcases i with _ | j
        · simp [rtot]
        · rcases j with _ | m
          · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
            dsimp only [rtot]; rw [dif_neg (by omega), dif_pos rfl]
          · simp only [List.getElem_cons_succ, List.getElem_map]
            dsimp only [rtot]; rw [dif_neg (by omega), dif_neg (by omega)]; rfl
    rw [hlist, List.sum_cons, List.sum_cons]
    have h2 := hmap_sub LB hLB_pos
    have h3 : LB.sum = B'.sum := by rw [← Multiset.sum_coe, hLB_coe]
    rw [hLB_len, h3, hB'c] at h2
    clear * - h2 hB's hXs hYs ha_eq hhy2 hbg2 hB_card; omega
  have ht1_le : p - k ≤ ∑ i : Fin L.length, rtot i := by rw [hrtot_sum]; clear * -; omega
  rcases split_fin_fn L.length rtot (p - k) ht1_le with ⟨r1, r2, hr_eq, hr1_sum⟩
  have hr_tot : (∑ i : Fin L.length, r1 i) + (∑ i : Fin L.length, r2 i) = (p - k) + (q - k) := by
    rw [← Finset.sum_add_distrib]; simp only [hr_eq]; exact hrtot_sum
  rcases c2k_leaf_free_stars_z L (by rw [hL_len]; dsimp only [k]; clear * - hB_card; omega) hL2 le_rfl r1 r2 with
    ⟨x, y, z, _, _, hxyz, htr, hfx, hfy, hfz, _, _, _, _, _, _⟩
  have hd_cast : L.sum + ((∑ i : Fin L.length, r1 i) + (∑ i : Fin L.length, r2 i)) * 2 = d := by
    rw [hL_sum, hr_tot]; clear * - hXs ha_eq; omega
  refine realizable_cast hd_cast ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx]
    have hp_e : L.length + ∑ i : Fin L.length, r1 i = p := by clear * - hL_len hr1_sum hB_le_p; dsimp only [k] at hL_len; omega
    have hq_e : L.length + ∑ i : Fin L.length, r2 i = q := by clear * - hL_len hr_tot hr1_sum hB_le_p hpq; dsimp only [k] at hL_len; omega
    have hs_e : L.sum - 2 * L.length + ((∑ i : Fin L.length, r1 i) + (∑ i : Fin L.length, r2 i)) * (2 - 1) = s := by
      rw [hL_sum, hr_tot]; dsimp only [k] at hL_len ⊢; clear * - hd_eq hL_len hXs ha_eq hB_le_p hpq hB_card; omega
    rw [hp_e, hq_e, hs_e]
  · rw [hfy, hr_tot, hX_eq]
    change (3 ::ₘ 4 ::ₘ Multiset.replicate (B.card - 1) 2) + Multiset.replicate ((p - k) + (q - k)) 2 = _
    rw [Multiset.cons_add, Multiset.cons_add, ← Multiset.replicate_add, Multiset.cons_swap]
    congr 3; clear * - ha_eq; omega
  · rw [hfz]
    have hlist : List.ofFn (fun i : Fin L.length => L[i.val] + (r1 i + r2 i) * 2) =
        (2 * hy + 1) :: (2 * bg) :: LB.map (2 * ·) := by
      apply List.ext_getElem
      · simp [hL_len, hLB_len, hB'c, k]; clear * - hB_card; omega
      · intro i hi1 hi2
        have hiL : i < L.length := by rw [List.length_ofFn] at hi1; exact hi1
        rw [List.getElem_ofFn, hr_eq]
        rcases i with _ | j
        · simp [L, rtot]; clear * - hhy2; omega
        · rcases j with _ | m
          · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
            have hL1 : L[1]'hiL = 4 := by simp [L]
            rw [hL1]; dsimp only [rtot]; rw [dif_neg (by omega), dif_pos rfl]; clear * - hbg2; omega
          · simp only [List.getElem_cons_succ, List.getElem_map]
            have hLm : L[m + 2]'hiL = 2 := by simp [L]
            have hmLB : m < LB.length := by rw [hLB_len, hB'c]; dsimp only [k] at hL_len; clear * - hiL hL_len; omega
            have hpos := hLB_pos (LB[m]'hmLB) (List.getElem_mem _)
            rw [hLm]; dsimp only [rtot]; rw [dif_neg (by omega), dif_neg (by omega)]
            change 2 + (LB[m]'hmLB - 1) * 2 = 2 * LB[m]'hmLB; clear * - hpos; omega
    rw [hlist]
    have h1 : Multiset.ofList ((2 * hy + 1) :: (2 * bg) :: LB.map (2 * ·)) =
        (2 * hy + 1) ::ₘ (2 * bg) ::ₘ B'.map (2 * ·) := by
      change (2 * hy + 1) ::ₘ (2 * bg) ::ₘ (Multiset.ofList (LB.map (2 * ·))) = _
      rw [← Multiset.map_coe, hLB_coe]
    rw [h1, hY_eq, ← hB_er, Multiset.map_cons]

private lemma h3_s1_pA_fam2_ge {d p q s hy bg a b : ℕ} {X Y : Multiset ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p)
    (hhy2 : 2 ≤ hy) (hbg2 : 2 ≤ bg) (_hbg_le : bg ≤ hy) (hb_ge : p ≤ b)
    (hX_sum : X.sum = d) (hY_sum : Y.sum = d) (hXY_pq : X.card + Y.card = p + q)
    (hX_eq : X = 4 ::ₘ 3 ::ₘ Multiset.replicate a 2)
    (hY_eq : Y = (2 * hy + 1) ::ₘ Multiset.replicate b (2 * bg)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = X ∧ fullCycleType z = Y ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hXs : 7 + 2 * a = d := by rw [← hX_sum, hX_eq]; simp; clear * -; omega
  have hYs : (2 * hy + 1) + b * (2 * bg) = d := by rw [← hY_sum, hY_eq]; simp
  have hYs' : (2 * hy + 1) + 2 * (b * bg) = d := by rw [← hYs]; ring
  have hXc : X.card = a + 2 := by rw [hX_eq]; simp
  have hYc : Y.card = b + 1 := by rw [hY_eq]; simp
  have ha_ge : (p - 1) * bg + (b - p + 1) * bg + hy = a + 3 := by
    have h1 : (p - 1) * bg + (b - p + 1) * bg = b * bg := by
      rw [← add_mul]; congr 1; clear * - hb_ge hp4; omega
    clear * - h1 hXs hYs'; omega
  set L : List ℕ := List.replicate p 2
  have hL_len : L.length = p := List.length_replicate
  have hL_sum : L.sum = 2 * p := by simp [L]; ring
  set r1 : Fin L.length → ℕ := fun _ => 0
  set r2 : Fin L.length → ℕ := fun i => if i.val = 0 then 0 else bg - 1
  have hr2_sum : ∑ i : Fin L.length, r2 i = (p - 1) * (bg - 1) := by
    have h1 : ∑ i : Fin L.length, r2 i = ∑ i : Fin L.length, (if i = ⟨0, by rw [hL_len]; clear * - hp4; omega⟩ then 0 else bg - 1) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [r2]; by_cases h : i.val = 0
      · rw [if_pos h, if_pos (Fin.ext h)]
      · rw [if_neg h, if_neg (fun he => h (congrArg Fin.val he))]
    rw [h1, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul]
    have hfc : (Finset.univ.filter fun i : Fin L.length => ¬ i = ⟨0, by rw [hL_len]; clear * - hp4; omega⟩).card = p - 1 := by
      rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, hL_len]
    rw [hfc]
  set a2 : ℕ := a - p - (p - 1) * (bg - 1)
  have hmul_bp : (b - p + 1) * (2 * bg) = 2 * ((b - p + 1) * bg) := by ring
  have ha2_eq : a2 + 4 = hy + (b - p + 1) * bg := by
    have h1 : p + (p - 1) * (bg - 1) = (p - 1) * bg + 1 := by
      have := Nat.mul_sub_left_distrib (p - 1) bg 1; rw [mul_one] at this
      have hle : p - 1 ≤ (p - 1) * bg := Nat.le_mul_of_pos_right _ (by clear * - hbg2; omega)
      clear * - this hle hp4; omega
    have h2 : p + (p - 1) * (bg - 1) ≤ a := by
      have h3 : (b - p + 1) * bg ≥ bg := by
        have : 1 ≤ b - p + 1 := by clear * -; omega
        simpa using Nat.mul_le_mul_right bg this
      clear * - ha_ge h1 h3 hbg2 hhy2; omega
    dsimp only [a2]; clear * - ha_ge h1 h2; omega
  set B2 : Multiset ℕ := 4 ::ₘ 3 ::ₘ Multiset.replicate a2 2
  set C2 : Multiset ℕ := Multiset.replicate (b - p + 1) (2 * bg)
  set v_att : ℕ := 2 * hy - 1
  set d2 : ℕ := v_att + (b - p + 1) * (2 * bg)
  have hB2_sum : B2.sum = d2 := by
    simp only [B2, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
    dsimp only [d2, v_att]; clear * - ha2_eq hmul_bp hhy2; omega
  have hC2_sum : (v_att ::ₘ C2).sum = d2 := by
    simp only [C2, d2, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
  have hgcd1 : (B2 + (v_att ::ₘ C2)).gcd = 1 := by
    refine Nat.dvd_one.mp ?_
    have h4 : (B2 + (v_att ::ₘ C2)).gcd ∣ 4 :=
      Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
    have h3 : (B2 + (v_att ::ₘ C2)).gcd ∣ 3 :=
      Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))))
    exact Nat.dvd_gcd h4 h3
  have ht2 : HasMultiTree d2 B2 (v_att ::ₘ C2) := by
    refine universal_multiTree (B2.card + (v_att ::ₘ C2).card) rfl Multiset.cons_ne_zero Multiset.cons_ne_zero
      (fun x hx => by
        rcases Multiset.mem_cons.mp hx with rfl | hx1
        · decide
        · rcases Multiset.mem_cons.mp hx1 with rfl | hx2
          · decide
          · rw [Multiset.mem_replicate] at hx2; rw [hx2.2]; decide)
      (fun y hy' => by
        rcases Multiset.mem_cons.mp hy' with rfl | hy1
        · dsimp only [v_att]; clear * - hhy2; omega
        · rw [Multiset.mem_replicate] at hy1; rw [hy1.2]; clear * - hbg2; omega)
      hB2_sum hC2_sum ?_
    rw [hgcd1, one_mul]
    simp only [B2, C2, Multiset.card_cons, Multiset.card_replicate]
    dsimp only [d2, v_att]
    have hbg_m : 2 * (b - p + 1) ≤ (b - p + 1) * (2 * bg) := by
      have := Nat.mul_le_mul_left (b - p + 1) (show 2 ≤ 2 * bg by clear * - hbg2; omega)
      simpa [mul_comm] using this
    clear * - ha2_eq hmul_bp hbg_m hhy2; omega
  refine glue_c2k_stars_z_1mt L (by rw [hL_len]; clear * - hp4; omega)
    (fun x hx => by rw [List.mem_replicate] at hx; rw [hx.2]) le_rfl r1 r2
    ⟨rfl, by simp [r2]⟩ hd_eq ?_ ?_ ?_ ?_ ?_ ?_ ht2
  · simp only [r1, Finset.sum_const_zero, zero_add, hL_sum, hr2_sum]
    dsimp only [d2, v_att]
    have hmul_p : (p - 1) * (2 * bg) = 2 * ((p - 1) * bg) := by ring
    have h1 : (p - 1) * (bg - 1) * 2 + 2 * p = 2 + (p - 1) * (2 * bg) := by
      have := Nat.mul_sub_left_distrib (p - 1) bg 1; rw [mul_one] at this
      have hle : p - 1 ≤ (p - 1) * bg := Nat.le_mul_of_pos_right _ (by clear * - hbg2; omega)
      clear * - this hle hmul_p hp4; omega
    have h2 : (p - 1) * (2 * bg) + (b - p + 1) * (2 * bg) = b * (2 * bg) := by
      rw [← add_mul]; congr 1; clear * - hb_ge hp4; omega
    clear * - hYs h1 h2 hhy2; omega
  · simp [r1, hL_len]
  · simp only [B2, C2, Multiset.card_cons, Multiset.card_replicate]
    have h1 : p + (p - 1) * (bg - 1) ≤ a := by
      have h2 : p + (p - 1) * (bg - 1) = (p - 1) * bg + 1 := by
        have := Nat.mul_sub_left_distrib (p - 1) bg 1; rw [mul_one] at this
        have hle : p - 1 ≤ (p - 1) * bg := Nat.le_mul_of_pos_right _ (by clear * - hbg2; omega)
        clear * - this hle hp4; omega
      have h3 : (b - p + 1) * bg ≥ bg := by
        have : 1 ≤ b - p + 1 := by clear * -; omega
        simpa using Nat.mul_le_mul_right bg this
      clear * - ha_ge h2 h3 hbg2 hhy2; omega
    dsimp only [a2]; clear * - hL_len hr2_sum hXc hYc hXY_pq h1 hb_ge hp4; omega
  · simp only [B2, C2, Multiset.card_cons, Multiset.card_replicate]
    dsimp only [d2, v_att]
    have hbg_m : 2 * (b - p + 1) ≤ (b - p + 1) * (2 * bg) := by
      have := Nat.mul_le_mul_left (b - p + 1) (show 2 ≤ 2 * bg by clear * - hbg2; omega)
      simpa [mul_comm] using this
    clear * - ha2_eq hmul_bp hbg_m hhy2; omega
  · simp only [r1, Finset.sum_const_zero, zero_add, hr2_sum, hX_eq, B2]
    have hL_coe : (L : Multiset ℕ) = Multiset.replicate p 2 := Multiset.coe_replicate p 2
    rw [hL_coe, ← Multiset.replicate_add, Multiset.add_cons, Multiset.add_cons, ← Multiset.replicate_add]
    have h1 : p + (p - 1) * (bg - 1) ≤ a := by
      have h2 : p + (p - 1) * (bg - 1) = (p - 1) * bg + 1 := by
        have := Nat.mul_sub_left_distrib (p - 1) bg 1; rw [mul_one] at this
        have hle : p - 1 ≤ (p - 1) * bg := Nat.le_mul_of_pos_right _ (by clear * - hbg2; omega)
        clear * - this hle hp4; omega
      have h3 : (b - p + 1) * bg ≥ bg := by
        have : 1 ≤ b - p + 1 := by clear * -; omega
        simpa using Nat.mul_le_mul_right bg this
      clear * - ha_ge h2 h3 hbg2 hhy2; omega
    congr 3; dsimp only [a2]; clear * - h1; omega
  · have hL0 : L[0]'(by rw [hL_len]; clear * - hp4; omega) = 2 := by simp [L]
    have hfn : List.ofFn (fun i : Fin L.length => L[i.val] + (r1 i + r2 i) * 2) =
        2 :: List.replicate (p - 1) (2 * bg) := by
      apply List.ext_getElem
      · simp [hL_len]; clear * - hp4; omega
      · intro i hi1 hi2
        rw [List.getElem_ofFn]
        rcases i with _ | m
        · simp [L, r1, r2]
        · simp only [L, r1, r2, List.getElem_replicate, List.getElem_cons_succ, zero_add]
          simp; clear * - hbg2; omega
    rw [hL0, hfn, hY_eq]
    rw [Multiset.cons_add, multiset_coe_cons_eq, Multiset.coe_replicate, Multiset.erase_cons_head]
    dsimp only [v_att, C2]
    rw [← Multiset.replicate_add]
    congr 1
    · clear * - hhy2; omega
    · congr 1; clear * - hb_ge hp4; omega

/-- Parity A helper for `A = hx^a, B = 2 ::ₘ 1^{b - 1}` via `glue_c2k_stars_y_1mt_at_z`
    using `L = 2^{k0}` (when `p ≤ k0 * hx ≤ b`) or `L = [2, 4] ++ 2^{k0 - 2}` (when `p + 1 ≤ k0 * hx ≤ b + 2`). -/

private lemma h3_s1_pA_fam4_1mt {d p q s hx hy hu a b k0 : ℕ} {X Y : Multiset ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p)
    (hhx2 : 2 ≤ hx) (hhy2 : 2 ≤ hy) (hhu1 : 1 ≤ hu)
    (hX_sum : X.sum = d) (hY_sum : Y.sum = d) (hXY_pq : X.card + Y.card = p + q)
    (hX_eq : X = (2 * hx) ::ₘ (2 * hu + 1) ::ₘ Multiset.replicate a (2 * hx))
    (hY_eq : Y = (2 * hy + 1) ::ₘ 4 ::ₘ Multiset.replicate (b - 1) 2)
    (hk0_2 : 2 ≤ k0) (hk0_a : k0 ≤ a + 1) (hk0_p : k0 ≤ p)
    (hmode : (p ≤ k0 * hx ∧ k0 * hx ≤ b) ∨ (p + 1 ≤ k0 * hx ∧ k0 * hx ≤ b + 2)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = X ∧ fullCycleType z = Y ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hXs : (a + 1) * (2 * hx) + (2 * hu + 1) = d := by
    rw [← hX_sum, hX_eq]; simp; ring
  have hYs : (2 * hy + 1) + 4 + 2 * (b - 1) = d := by
    rw [← hY_sum, hY_eq]; simp; clear * -; omega
  have hXc : X.card = a + 2 := by rw [hX_eq]; simp
  have hYc : Y.card = b + 1 := by
    rw [hY_eq]; simp; clear * - hmode hp4 hhx2 hk0_2; omega
  have hb_ge1 : 1 ≤ b := by
    rcases hmode with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (clear * - h1 h2 hp4; omega)
  have hmul_k0 : k0 * (2 * hx) = 2 * (k0 * hx) := by ring
  rcases hmode with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · -- Mode 1: `L = replicate k0 2`, `4 ∈ C2`
    set L : List ℕ := List.replicate k0 2
    have hL_len : L.length = k0 := List.length_replicate
    have hL_sum : L.sum = 2 * k0 := by simp [L]; ring
    set rtot : Fin L.length → ℕ := fun _ => hx - 1
    have hrtot_sum : ∑ i : Fin L.length, rtot i = k0 * (hx - 1) := by
      simp [rtot, hL_len]
    have htot_eq : k0 + k0 * (hx - 1) = k0 * hx := by
      have := Nat.mul_sub_left_distrib k0 hx 1; rw [mul_one] at this
      have hle : k0 ≤ k0 * hx := Nat.le_mul_of_pos_right _ (by clear * - hhx2; omega)
      clear * - this hle; omega
    have ht1_le : p - k0 ≤ ∑ i : Fin L.length, rtot i := by
      rw [hrtot_sum]; clear * - htot_eq hlo hk0_p; omega
    rcases split_fin_fn L.length rtot (p - k0) ht1_le with ⟨r1, r2, hr_eq, hr1_sum⟩
    have hr_tot : (∑ i : Fin L.length, r1 i) + (∑ i : Fin L.length, r2 i) = k0 * (hx - 1) := by
      rw [← Finset.sum_add_distrib]; simp only [hr_eq]; exact hrtot_sum
    set B2 : Multiset ℕ := (2 * hu + 1) ::ₘ Multiset.replicate (a + 1 - k0) (2 * hx)
    set C2 : Multiset ℕ := 4 ::ₘ Multiset.replicate (b - k0 * hx) 2
    set v_att : ℕ := 2 * hy - 1
    set d2 : ℕ := v_att + 4 + 2 * (b - k0 * hx)
    have hB2_sum : B2.sum = d2 := by
      simp only [B2, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
      have h1 : (a + 1 - k0) * (2 * hx) + k0 * (2 * hx) = (a + 1) * (2 * hx) := by
        rw [← add_mul, Nat.sub_add_cancel hk0_a]
      dsimp only [d2, v_att]; clear * - hXs hYs h1 hmul_k0 hhi hhy2 hb_ge1; omega
    have hC2_sum : (v_att ::ₘ C2).sum = d2 := by
      simp only [C2, d2, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]; clear * -; omega
    have hgcd1 : (B2 + (v_att ::ₘ C2)).gcd = 1 := by
      refine Nat.dvd_one.mp ?_
      have hcop : Nat.gcd v_att 4 = 1 := by
        have hodd : Odd v_att := ⟨hy - 1, by dsimp only [v_att]; clear * - hhy2; omega⟩
        rcases hodd with ⟨m, hm⟩; rw [hm]
        have h1 : Nat.gcd (2 * m + 1) 2 = 1 := by simp
        exact (Nat.coprime_mul_iff_right.mpr ⟨h1, h1⟩ : Nat.Coprime (2 * m + 1) (2 * 2))
      rw [← hcop]
      exact Nat.dvd_gcd
        (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _))))
        (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))))
    have h2_le : B2.card + C2.card ≤ d2 := by
      simp only [B2, C2, Multiset.card_cons, Multiset.card_replicate]
      rw [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul] at hB2_sum
      have h1 : 2 * (a + 1 - k0) ≤ (a + 1 - k0) * (2 * hx) := by
        have := Nat.mul_le_mul_left (a + 1 - k0) (show 2 ≤ 2 * hx by clear * - hhx2; omega)
        simpa [mul_comm] using this
      dsimp only [d2, v_att] at hB2_sum ⊢; clear * - h1 hB2_sum hhy2 hhu1; omega
    have ht2 : HasMultiTree d2 B2 (v_att ::ₘ C2) :=
      universal_multiTree (B2.card + (v_att ::ₘ C2).card) rfl Multiset.cons_ne_zero Multiset.cons_ne_zero
        (fun x hx' => by
          rcases Multiset.mem_cons.mp hx' with rfl | hx1
          · clear * - hhu1; omega
          · rw [Multiset.mem_replicate] at hx1; rw [hx1.2]; clear * - hhx2; omega)
        (fun y hy' => by
          rcases Multiset.mem_cons.mp hy' with rfl | hy1
          · dsimp only [v_att]; clear * - hhy2; omega
          · rcases Multiset.mem_cons.mp hy1 with rfl | hy2
            · decide
            · rw [Multiset.mem_replicate] at hy2; rw [hy2.2]; decide)
        hB2_sum hC2_sum (by
          have hc : (v_att ::ₘ C2).card = C2.card + 1 := Multiset.card_cons _ _
          rw [hgcd1, one_mul, hc]; clear * - h2_le; omega)
    refine glue_c2k_stars_y_1mt_at_z L (by rw [hL_len]; exact hk0_2)
      (fun x hx' => by rw [List.mem_replicate] at hx'; rw [hx'.2]) le_rfl r1 r2 hd_eq ?_ ?_ ?_ h2_le ?_ ?_ ht2
    · rw [hL_sum, hr_tot]; dsimp only [d2, v_att]; clear * - hYs htot_eq hhi hhy2 hb_ge1; omega
    · clear * - hL_len hr1_sum hk0_p; omega
    · simp only [B2, C2, Multiset.card_cons, Multiset.card_replicate]
      clear * - hL_len hr_tot hr1_sum htot_eq hlo hhi hk0_p hk0_a hXc hYc hXY_pq; omega
    · have hfn : List.ofFn (fun i : Fin L.length => L[i.val] + (r1 i + r2 i) * 2) =
          List.replicate k0 (2 * hx) := by
        apply List.ext_getElem
        · simp [hL_len]
        · intro i hi1 hi2
          rw [List.getElem_ofFn, hr_eq]; simp only [L, rtot, List.getElem_replicate]
          clear * - hhx2; omega
      rw [hfn, hX_eq]; dsimp only [B2]
      rw [Multiset.coe_replicate, Multiset.add_cons, ← Multiset.replicate_add,
        Nat.add_sub_cancel' hk0_a, Multiset.replicate_succ, Multiset.cons_swap]
    · have hL0 : L[0]'(by rw [hL_len]; clear * - hk0_2; omega) = 2 := by simp [L]
      have hL_er : (L : Multiset ℕ).erase 2 = Multiset.replicate (k0 - 1) 2 := by
        have hL_coe : (L : Multiset ℕ) = Multiset.replicate k0 2 := Multiset.coe_replicate k0 2
        rw [hL_coe]
        obtain ⟨m, hm⟩ : ∃ m, k0 = m + 1 := ⟨k0 - 1, by clear * - hk0_2; omega⟩
        rw [hm, Multiset.replicate_succ, Multiset.erase_cons_head]; simp
      rw [hL0, hL_er, hr_tot, hY_eq]; dsimp only [v_att, C2]
      rw [Multiset.cons_add, Multiset.add_cons, ← Multiset.replicate_add, ← Multiset.replicate_add]
      congr 1
      · clear * - hhy2; omega
      · congr 2; clear * - htot_eq hk0_2 hhi hb_ge1; omega
  · -- Mode 2: `L = 2 :: 4 :: replicate (k0 - 2) 2`, `4` already in `L`!
    set L : List ℕ := 2 :: 4 :: List.replicate (k0 - 2) 2
    have hL_len : L.length = k0 := by simp [L]; clear * - hk0_2; omega
    have hL_sum : L.sum = 2 * k0 + 2 := by simp [L]; clear * - hk0_2; omega
    set rtot : Fin L.length → ℕ := fun i => if i.val = 1 then hx - 2 else hx - 1
    have hrtot_sum : ∑ i : Fin L.length, rtot i = k0 * (hx - 1) - 1 := by
      have h1 : ∑ i : Fin L.length, rtot i =
          ∑ i : Fin L.length, (if i = ⟨1, by rw [hL_len]; clear * - hk0_2; omega⟩ then hx - 2 else hx - 1) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [rtot]; by_cases h : i.val = 1
        · rw [if_pos h, if_pos (Fin.ext h)]
        · rw [if_neg h, if_neg (fun he => h (congrArg Fin.val he))]
      rw [h1, Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
      have hfc1 : (Finset.univ.filter fun i : Fin L.length => i = ⟨1, by rw [hL_len]; clear * - hk0_2; omega⟩).card = 1 := by
        simp only [Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.card_singleton]
      have hfc2 : (Finset.univ.filter fun i : Fin L.length => ¬ i = ⟨1, by rw [hL_len]; clear * - hk0_2; omega⟩).card = k0 - 1 := by
        rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, hL_len]
      rw [hfc1, hfc2, one_mul]
      have hmul : (k0 - 1) * (hx - 1) + (hx - 1) = k0 * (hx - 1) := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (by clear * - hk0_2; omega)]
      clear * - hmul hhx2 hk0_2; omega
    have htot_eq : k0 + (k0 * (hx - 1) - 1) = k0 * hx - 1 := by
      have := Nat.mul_sub_left_distrib k0 hx 1; rw [mul_one] at this
      have hle : k0 ≤ k0 * hx := Nat.le_mul_of_pos_right _ (by clear * - hhx2; omega)
      have hpos : 1 ≤ k0 * (hx - 1) := by
        have := Nat.mul_le_mul (show 1 ≤ k0 by clear * - hk0_2; omega) (show 1 ≤ hx - 1 by clear * - hhx2; omega)
        simpa using this
      clear * - this hle hpos; omega
    have ht1_le : p - k0 ≤ ∑ i : Fin L.length, rtot i := by
      rw [hrtot_sum]; clear * - htot_eq hlo hk0_p; omega
    rcases split_fin_fn L.length rtot (p - k0) ht1_le with ⟨r1, r2, hr_eq, hr1_sum⟩
    have hr_tot : (∑ i : Fin L.length, r1 i) + (∑ i : Fin L.length, r2 i) = k0 * (hx - 1) - 1 := by
      rw [← Finset.sum_add_distrib]; simp only [hr_eq]; exact hrtot_sum
    set B2 : Multiset ℕ := (2 * hu + 1) ::ₘ Multiset.replicate (a + 1 - k0) (2 * hx)
    set c2 : ℕ := b + 2 - k0 * hx
    set C2 : Multiset ℕ := Multiset.replicate c2 2
    set v_att : ℕ := 2 * hy - 1
    set d2 : ℕ := v_att + 2 * c2
    have hB2_sum : B2.sum = d2 := by
      simp only [B2, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
      have h1 : (a + 1 - k0) * (2 * hx) + k0 * (2 * hx) = (a + 1) * (2 * hx) := by
        rw [← add_mul, Nat.sub_add_cancel hk0_a]
      dsimp only [d2, v_att, c2]; clear * - hXs hYs h1 hmul_k0 hhi hhy2 hb_ge1; omega
    have hC2_sum : (v_att ::ₘ C2).sum = d2 := by
      simp only [C2, d2, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]; clear * -; omega
    have h2_le : B2.card + C2.card ≤ d2 := by
      simp only [B2, C2, Multiset.card_cons, Multiset.card_replicate]
      rw [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul] at hB2_sum
      have h1 : 2 * (a + 1 - k0) ≤ (a + 1 - k0) * (2 * hx) := by
        have := Nat.mul_le_mul_left (a + 1 - k0) (show 2 ≤ 2 * hx by clear * - hhx2; omega)
        simpa [mul_comm] using this
      dsimp only [d2, v_att] at hB2_sum ⊢; clear * - h1 hB2_sum hhy2 hhu1; omega
    have ht2 : HasMultiTree d2 B2 (v_att ::ₘ C2) := by
      by_cases hc20 : c2 = 0
      · have hC2_0 : C2 = 0 := by simp [C2, hc20]
        have hd2_v : d2 = v_att := by dsimp only [d2]; rw [hc20]; simp
        rw [hC2_0, ← hd2_v]
        exact hasMultiTree_singleton_right Multiset.cons_ne_zero
          (fun x hx' => by
            rcases Multiset.mem_cons.mp hx' with rfl | hx1
            · clear * - hhu1; omega
            · rw [Multiset.mem_replicate] at hx1; rw [hx1.2]; clear * - hhx2; omega) hB2_sum
      · have hcop : Nat.gcd v_att 2 = 1 := by
          have hodd : Odd v_att := ⟨hy - 1, by dsimp only [v_att]; clear * - hhy2; omega⟩
          rcases hodd with ⟨m, hm⟩; rw [hm]; simp
        have hgcd1 : (B2 + (v_att ::ₘ C2)).gcd = 1 := by
          refine Nat.dvd_one.mp ?_; rw [← hcop]
          exact Nat.dvd_gcd
            (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _))))
            (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem
              (Multiset.mem_replicate.mpr ⟨hc20, rfl⟩)))))
        exact universal_multiTree (B2.card + (v_att ::ₘ C2).card) rfl Multiset.cons_ne_zero Multiset.cons_ne_zero
          (fun x hx' => by
            rcases Multiset.mem_cons.mp hx' with rfl | hx1
            · clear * - hhu1; omega
            · rw [Multiset.mem_replicate] at hx1; rw [hx1.2]; clear * - hhx2; omega)
          (fun y hy' => by
            rcases Multiset.mem_cons.mp hy' with rfl | hy1
            · dsimp only [v_att]; clear * - hhy2; omega
            · rw [Multiset.mem_replicate] at hy1; rw [hy1.2]; decide)
          hB2_sum hC2_sum (by
            have hc : (v_att ::ₘ C2).card = C2.card + 1 := Multiset.card_cons _ _
            rw [hgcd1, one_mul, hc]; clear * - h2_le; omega)
    refine glue_c2k_stars_y_1mt_at_z L (by rw [hL_len]; exact hk0_2)
      (fun x hx' => by
        rcases List.mem_cons.mp hx' with rfl | hx1
        · decide
        · rcases List.mem_cons.mp hx1 with rfl | hx2
          · decide
          · rw [List.mem_replicate] at hx2; rw [hx2.2]) le_rfl r1 r2 hd_eq ?_ ?_ ?_ h2_le ?_ ?_ ht2
    · rw [hL_sum, hr_tot]; dsimp only [d2, v_att, c2]; clear * - hYs htot_eq hhi hhy2 hb_ge1 hk0_2 hhx2; omega
    · clear * - hL_len hr1_sum hk0_p; omega
    · simp only [B2, C2, Multiset.card_cons, Multiset.card_replicate]
      dsimp only [c2]; clear * - hL_len hr_tot hr1_sum htot_eq hlo hhi hk0_p hk0_a hXc hYc hXY_pq; omega
    · have hfn : List.ofFn (fun i : Fin L.length => L[i.val] + (r1 i + r2 i) * 2) =
          List.replicate k0 (2 * hx) := by
        apply List.ext_getElem
        · simp [hL_len]
        · intro i hi1 hi2
          rw [List.getElem_ofFn, hr_eq]
          rcases i with _ | j
          · simp [L, rtot]; clear * - hhx2; omega
          · rcases j with _ | m
            · simp [L, rtot]; clear * - hhx2; omega
            · simp [L, rtot]; clear * - hhx2; omega
      rw [hfn, hX_eq]; dsimp only [B2]
      rw [Multiset.coe_replicate, Multiset.add_cons, ← Multiset.replicate_add,
        Nat.add_sub_cancel' hk0_a, Multiset.replicate_succ, Multiset.cons_swap]
    · have hL0 : L[0]'(by rw [hL_len]; clear * - hk0_2; omega) = 2 := by simp [L]
      have hL_er : (L : Multiset ℕ).erase 2 = 4 ::ₘ Multiset.replicate (k0 - 2) 2 := by
        change (2 ::ₘ 4 ::ₘ Multiset.replicate (k0 - 2) 2).erase 2 = _
        exact Multiset.erase_cons_head _ _
      rw [hL0, hL_er, hr_tot, hY_eq]; dsimp only [v_att, C2, c2]
      rw [Multiset.cons_add, Multiset.cons_add, Multiset.cons_add, ← Multiset.replicate_add, ← Multiset.replicate_add]
      congr 1
      · clear * - hhy2; omega
      · congr 2; clear * - htot_eq hk0_2 hhi hlo hb_ge1 hp4; omega

private lemma h3_s1_parityA_ge2 {d p q s hx hy hu : ℕ} {X Y A B : Multiset ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hhx2 : 2 ≤ hx) (hhy2 : 2 ≤ hy) (hhu1 : 1 ≤ hu) (hhu_lt : hu < hx)
    (hA_card : 2 ≤ A.card) (hB_card : 3 ≤ B.card)
    (hX_sum : X.sum = d) (hY_sum : Y.sum = d) (hXY_pq : X.card + Y.card = p + q)
    (hX_eq : X = (2 * hx) ::ₘ (2 * hu + 1) ::ₘ A.map (2 * ·))
    (hY_eq : Y = (2 * hy + 1) ::ₘ B.map (2 * ·))
    (hA_pos : ∀ a ∈ A, 1 ≤ a) (hA_le_hx : ∀ a ∈ A, a ≤ hx)
    (hB_pos : ∀ b ∈ B, 1 ≤ b) (hB_le_hy : ∀ b ∈ B, b ≤ hy)
    (h1mem : 1 ∈ A ∨ 1 ∈ B) (hBge2 : ∃ b ∈ B, 2 ≤ b) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = X ∧ fullCycleType z = Y ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hmap_sum : ∀ S : Multiset ℕ, (S.map (2 * ·)).sum = 2 * S.sum := fun S => by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih, mul_add]
  have hXc : X.card = A.card + 2 := by rw [hX_eq]; simp
  have hYc : Y.card = B.card + 1 := by rw [hY_eq]; simp
  have hAB_card : A.card + B.card = p + q - 3 := by clear * - hXc hYc hXY_pq hp4; omega
  have hsum_eq : hx + hu + A.sum = hy + B.sum := by
    have hXs : 2 * hx + (2 * hu + 1) + 2 * A.sum = d := by
      rw [← hX_sum, hX_eq, Multiset.sum_cons, Multiset.sum_cons, hmap_sum]; clear * -; omega
    have hYs : (2 * hy + 1) + 2 * B.sum = d := by rw [← hY_sum, hY_eq, Multiset.sum_cons, hmap_sum]
    clear * - hXs hYs; omega
  -- Step 1: Discharge `star_X0` and `star_Y0`
  by_cases hsX : p - 1 ≤ B.card ∧ minSum (B.sort (· ≤ ·)) (p - 1) ≤ hx - 1
  · rcases multiset_split_minSum B (p - 1) hsX.1 with ⟨B1, B2, hsp, hc1, hs1, _, _⟩
    exact h3_s1_star_x0 hd_eq hp4 (by clear * - hhx2; omega) (by clear * - hhy2; omega)
      ⟨hx + hy, by ring⟩ ⟨hu, rfl⟩ (by clear * - hhu1; omega) hX_sum hY_sum hXY_pq
      hX_eq hY_eq hsp.symm hA_pos hB_pos hc1 (by rw [hs1]; clear * - hsX hhx2; omega)
  by_cases hsY : p - 1 ≤ A.card ∧ minSum (A.sort (· ≤ ·)) (p - 1) ≤ hy - 1
  · rcases multiset_split_minSum A (p - 1) hsY.1 with ⟨A1, A2, hsp, hc1, hs1, _, _⟩
    exact h3_s1_star_y0 hd_eq hp4 (by clear * - hhx2; omega) (by clear * - hhy2; omega)
      ⟨hx + hy, by ring⟩ ⟨hu, rfl⟩ (by clear * - hhu1; omega) hX_sum hY_sum hXY_pq
      hX_eq hY_eq hsp.symm hA_pos hB_pos hc1 (by rw [hs1]; clear * - hsY hhy2; omega)
  have hno_sX : p - 1 ≤ B.card → hx ≤ minSum (B.sort (· ≤ ·)) (p - 1) := fun h => by
    by_contra hlt; exact hsX ⟨h, by clear * - hlt hhx2; omega⟩
  have hno_sY : p - 1 ≤ A.card → hy ≤ minSum (A.sort (· ≤ ·)) (p - 1) := fun h => by
    by_contra hlt; exact hsY ⟨h, by clear * - hlt hhy2; omega⟩
  -- Step 2: Let `bg = max(B)`, try `odd_glue_A(2*hx, 2*bg)` via `exists_max_ivt_or_jump`
  set LB_all := B.sort (· ≤ ·)
  have hLB_len : LB_all.length = B.card := Multiset.length_sort _
  set bg := LB_all[LB_all.length - 1]'(by rw [hLB_len]; clear * - hB_card; omega)
  have hbg_mem : bg ∈ B := (Multiset.mem_sort _).mp (List.getElem_mem _)
  have hB_le_bg : ∀ b ∈ B, b ≤ bg := fun b hb => by
    have hmem : b ∈ LB_all := (Multiset.mem_sort _).mpr hb
    rcases List.getElem_of_mem hmem with ⟨idx, hidx, rfl⟩
    by_cases hlast : idx = LB_all.length - 1
    · subst hlast; exact le_rfl
    · exact List.pairwise_iff_getElem.mp (Multiset.pairwise_sort B (· ≤ ·)) idx (LB_all.length - 1) hidx
        (by rw [hLB_len]; clear * - hB_card; omega) (by clear * - hidx hlast; omega)
  have hbg_pos : 1 ≤ bg := hB_pos bg hbg_mem
  have hbg_le_hy : bg ≤ hy := hB_le_hy bg hbg_mem
  set B' := B.erase bg
  have hB_er : bg ::ₘ B' = B := Multiset.cons_erase hbg_mem
  have hB'c : B'.card = B.card - 1 := by rw [Multiset.card_erase_of_mem hbg_mem]; rfl
  have hB's : bg + B'.sum = B.sum := by have := congrArg Multiset.sum hB_er; simpa using this
  have hB'_pos : ∀ b ∈ B', 1 ≤ b := fun b hb => hB_pos b (Multiset.mem_of_mem_erase hb)
  have hB'_le : ∀ b ∈ B', b ≤ bg := fun b hb => hB_le_bg b (Multiset.mem_of_mem_erase hb)
  set LA_l := A.sort (· ≤ ·)
  set LB_l := B'.sort (· ≤ ·)
  have hLA_len : LA_l.length = A.card := Multiset.length_sort _
  have hLB'_len : LB_l.length = B'.card := Multiset.length_sort _
  have hLA_coe : (LA_l : Multiset ℕ) = A := Multiset.sort_eq _ _
  have hLB'_coe : (LB_l : Multiset ℕ) = B' := Multiset.sort_eq _ _
  have hLA_pw : LA_l.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hLB'_pw : LB_l.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  set f := p - 2
  set Wlo : ℤ := (hu : ℤ) + 2 - (bg : ℤ)
  set Whi : ℤ := (hx : ℤ) + (hu : ℤ) - 1
  have hL_hi : (minSum LB_l (f - min LA_l.length f) : ℤ) - (maxSum LA_l (min LA_l.length f) : ℤ) ≤ Whi := by
    by_cases hAf : f ≤ A.card
    · have hm : min LA_l.length f = f := by rw [hLA_len]; exact min_eq_right hAf
      rw [hm, Nat.sub_self, minSum_zero]; dsimp only [Whi]; clear * - hhx2 hhu1; omega
    · push Not at hAf
      have hm : min LA_l.length f = A.card := by rw [hLA_len]; exact min_eq_left (le_of_lt hAf)
      rw [hm]
      have hmaxA : maxSum LA_l A.card = A.sum := by
        rcases multiset_split_maxSum A A.card le_rfl with ⟨S, R, hsp, hSc, hSs, _, _⟩
        have hR0 : R = 0 := Multiset.card_eq_zero.mp (by
          have := congrArg Multiset.card hsp; rw [Multiset.card_add, hSc] at this; clear * - this; omega)
        rw [hR0, add_zero] at hsp; rw [← hSs, ← hsp]
      have hminB_le : minSum LB_l (f - A.card) ≤ B'.sum := by
        rcases multiset_split_minSum B' (f - A.card) (by clear * - hAB_card hB'c hpq hp4; dsimp only [f]; omega) with
          ⟨S, R, hsp, _, hSs, _, _⟩
        have := congrArg Multiset.sum hsp; rw [Multiset.sum_add, hSs] at this; dsimp only [LB_l]; clear * - this; omega
      rw [hmaxA]; dsimp only [Whi]; clear * - hminB_le hB's hsum_eq hhy2 hbg_pos; omega
  have hog_or : (∃ A1 A2 B1 B2 : Multiset ℕ, A1 + A2 = A ∧ B1 + B2 = B' ∧
      A1.card + B1.card = f ∧ Wlo ≤ (B1.sum : ℤ) - (A1.sum : ℤ) ∧ (B1.sum : ℤ) - (A1.sum : ℤ) ≤ Whi) ∨
      ((maxSum LB_l (f - (f - B'.card)) : ℤ) - (minSum LA_l (f - B'.card) : ℤ) < Wlo ∨
       ∃ k0, f - B'.card ≤ k0 ∧ k0 < min A.card f ∧
         Whi < (minSum LB_l (f - k0) : ℤ) - (maxSum LA_l k0 : ℤ) ∧
         (maxSum LB_l (f - (k0 + 1)) : ℤ) - (minSum LA_l (k0 + 1) : ℤ) < Wlo) := by
    by_cases hUlo : Wlo ≤ (maxSum LB_l (f - (f - B'.card)) : ℤ) - (minSum LA_l (f - B'.card) : ℤ)
    · have hgapA : maxGapOk (hx - 1) LA_l :=
        maxGapOk_of_bounds (fun x hx' => hA_pos x ((Multiset.mem_sort _).mp hx'))
          (fun x hx' => hA_le_hx x ((Multiset.mem_sort _).mp hx'))
      have hgapB : maxGapOk (bg - 1) LB_l :=
        maxGapOk_of_bounds (fun x hx' => hB'_pos x ((Multiset.mem_sort _).mp hx'))
          (fun x hx' => hB'_le x ((Multiset.mem_sort _).mp hx'))
      have hres := exists_max_ivt_or_jump LA_l LB_l hLA_pw hLB'_pw hgapA hgapB (f_free := f) (dres := 0) (A := Wlo) (B := Whi)
        (by dsimp only [Wlo, Whi]; clear * - hhx2 hbg_pos; omega)
        (by dsimp only [Wlo, Whi]; clear * - hhx2 hbg_pos; omega)
        (by dsimp only [Wlo, Whi]; clear * - hhx2 hbg_pos; omega)
        (by rw [hLA_len, hLB'_len, hB'c]; dsimp only [f]; clear * - hAB_card hpq hp4; omega)
        (by rw [hLB'_len, zero_add]; exact hUlo)
        (by rw [zero_add]; exact hL_hi)
      rcases hres with ⟨A1, A2, B1, B2, hA12, hB12, hc, hlo, hhi⟩ | ⟨k0, h1, h2, h3, h4⟩
      · rw [hLA_coe] at hA12; rw [hLB'_coe] at hB12; rw [zero_add] at hlo hhi
        exact Or.inl ⟨A1, A2, B1, B2, hA12, hB12, hc, hlo, hhi⟩
      · rw [hLB'_len] at h1; rw [hLA_len] at h2; rw [zero_add] at h3 h4
        exact Or.inr (Or.inr ⟨k0, h1, h2, h3, h4⟩)
    · push Not at hUlo; exact Or.inr (Or.inl hUlo)
  rcases hog_or with ⟨A1, A2, B1, B2, hA12, hB12, hc, hlo, hhi⟩ | hno_og
  · exact h3_s1_odd_glue_A_driver hd_eq hp4 hhx2 hhy2 hhu1 hbg_pos hX_sum hY_sum hXY_pq
      hX_eq hY_eq hbg_mem hA12 hB12 hA_pos hB_pos hc hlo hhi
  -- Step 3: Split on `bg = 1` vs `2 ≤ bg`
  have hbg1 : bg ≠ 1 := fun h => by rcases hBge2 with ⟨b0, hb0, hb0_2⟩; have := hB_le_bg b0 hb0; clear * - this h hb0_2; omega
  -- Step 4: `2 ≤ bg`!
  have hbg2 : 2 ≤ bg := by clear * - hbg_pos hbg1; omega
  have hA_head_le : ∀ a ∈ A, LA_l[0]'(by rw [hLA_len]; clear * - hA_card; omega) ≤ a := fun a ha => by
    rcases List.getElem_of_mem ((Multiset.mem_sort (· ≤ ·)).mpr ha) with ⟨idx, hidx, h_eq⟩
    rw [← h_eq]
    rcases Nat.eq_zero_or_pos idx with rfl | hpos
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hLA_pw 0 idx _ hidx hpos
  have hB'_head_le : ∀ b ∈ B', LB_l[0]'(by rw [hLB'_len, hB'c]; clear * - hB_card; omega) ≤ b := fun b hb => by
    rcases List.getElem_of_mem ((Multiset.mem_sort (· ≤ ·)).mpr hb) with ⟨idx, hidx, h_eq⟩
    rw [← h_eq]
    rcases Nat.eq_zero_or_pos idx with rfl | hpos
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hLB'_pw 0 idx _ hidx hpos
  have h1mem' : 1 ∈ A ∨ 1 ∈ B' := by
    rcases h1mem with h1A | h1B
    · exact Or.inl h1A
    · right
      have hne : (1 : ℕ) ≠ bg := by clear * - hbg2; omega
      exact (Multiset.mem_erase_of_ne hne).mpr h1B
  rcases hno_og with hulo | ⟨k0, hk0_lo, hk0_lt, hLk0, hUk1⟩
  · -- ULO (`2 ≤ bg`)
    by_cases hB_ge_p1 : p - 1 ≤ B.card
    · -- ULO Case A (`B.card ≥ p - 1`, `k_lo = 0`): `hx = minSum B (p-1) = maxSum B (p-1) = hu + 1`!
      have hsub0 : f - B'.card = 0 := by rw [hB'c]; dsimp only [f]; clear * - hB_ge_p1 hp4; omega
      rw [hsub0, Nat.sub_zero, minSum_zero] at hulo
      have hmaxB_eq : maxSum (B.sort (· ≤ ·)) (p - 1) = bg + maxSum LB_l f := by
        rcases multiset_split_maxSum B' f (by rw [hB'c]; dsimp only [f]; clear * - hB_ge_p1 hp4; omega) with
          ⟨S', R', hsp', hSc', hSs', _, _⟩
        have hle1 : bg ::ₘ S' ≤ B := by
          rw [← hB_er]; exact Multiset.cons_le_cons bg (by rw [hsp']; exact Multiset.le_add_right _ _)
        have hge : bg + maxSum LB_l f ≤ maxSum (B.sort (· ≤ ·)) (p - 1) := by
          have := submultiset_sum_le_maxSum (k := p - 1) hle1 (by rw [Multiset.card_cons, hSc']; dsimp only [f]; clear * - hp4; omega)
          rw [Multiset.sum_cons, hSs'] at this; dsimp only [LB_l]; exact this
        rcases multiset_split_maxSum B (p - 1) hB_ge_p1 with ⟨S, R, hsp, hSc, hSs, _, _⟩
        have hle2 : maxSum (B.sort (· ≤ ·)) (p - 1) ≤ bg + maxSum LB_l f := by
          by_cases hbgS : bg ∈ S
          · have hS'_le : S.erase bg ≤ B' := by
              have h1 : bg ::ₘ (S.erase bg) ≤ bg ::ₘ B' := by
                rw [Multiset.cons_erase hbgS, hB_er, hsp]; exact Multiset.le_add_right _ _
              exact (Multiset.cons_le_cons_iff bg).mp h1
            have h1 := submultiset_sum_le_maxSum (k := f) hS'_le
              (by rw [Multiset.card_erase_of_mem hbgS, hSc, Nat.pred_eq_sub_one]; dsimp only [f]; clear * - hp4; omega)
            have h2 : S.sum = bg + (S.erase bg).sum := by rw [← Multiset.sum_cons, Multiset.cons_erase hbgS]
            dsimp only [LB_l]; clear * - h1 h2 hSs; omega
          · rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by rw [hSc]; clear * - hp4; omega)) with ⟨s0, hs0⟩
            have hs0_le : s0 ≤ bg := hB_le_bg s0 (by rw [hsp]; exact Multiset.mem_add.mpr (Or.inl hs0))
            have hS'_le : S.erase s0 ≤ B' := by
              have hbgR : bg ∈ R := (Multiset.mem_add.mp (by rw [← hsp]; exact hbg_mem)).resolve_left hbgS
              have h2 : bg ::ₘ (S + R.erase bg) = B := by
                rw [← Multiset.add_cons, Multiset.cons_erase hbgR, hsp]
              have h3 : S ≤ B' := (Multiset.cons_le_cons_iff bg).mp (by rw [hB_er, ← h2]; exact Multiset.cons_le_cons bg (Multiset.le_add_right _ _))
              exact le_trans (Multiset.erase_le s0 S) h3
            have h1 := submultiset_sum_le_maxSum (k := f) hS'_le
              (by rw [Multiset.card_erase_of_mem hs0, hSc, Nat.pred_eq_sub_one]; dsimp only [f]; clear * - hp4; omega)
            have h2 : S.sum = s0 + (S.erase s0).sum := by rw [← Multiset.sum_cons, Multiset.cons_erase hs0]
            dsimp only [LB_l]; clear * - h1 h2 hSs hs0_le; omega
        exact le_antisymm hle2 hge
      have hmin_le_max : minSum (B.sort (· ≤ ·)) (p - 1) ≤ maxSum (B.sort (· ≤ ·)) (p - 1) := by
        rcases multiset_split_minSum B (p - 1) hB_ge_p1 with ⟨S, _, hsp, hSc, hSs, _, _⟩
        rw [← hSs]; exact submultiset_sum_le_maxSum (by rw [hsp]; exact Multiset.le_add_right _ _) hSc
      have hhx_le_min : hx ≤ minSum (B.sort (· ≤ ·)) (p - 1) := hno_sX hB_ge_p1
      have hhu_eq : hu = hx - 1 := by dsimp only [Wlo] at hulo; clear * - hulo hmaxB_eq hmin_le_max hhx_le_min hhu_lt; omega
      have hmin_eq_hx : minSum (B.sort (· ≤ ·)) (p - 1) = hx := by
        dsimp only [Wlo] at hulo; clear * - hulo hmaxB_eq hmin_le_max hhx_le_min hhu_lt; omega
      have hmax_eq_hx : maxSum (B.sort (· ≤ ·)) (p - 1) = hx := by
        dsimp only [Wlo] at hulo; clear * - hulo hmaxB_eq hmin_le_max hhx_le_min hhu_lt; omega
      by_cases hB_eq_p1 : B.card = p - 1
      · have hB_sum_hx : B.sum = hx := by
          rcases multiset_split_minSum B (p - 1) hB_ge_p1 with ⟨S, R, hsp, hSc, hSs, _, _⟩
          have hR0 : R = 0 := Multiset.card_eq_zero.mp (by
            have := congrArg Multiset.card hsp; rw [Multiset.card_add, hSc, hB_eq_p1] at this; clear * - this; omega)
          rw [hR0, add_zero] at hsp; rw [hsp, hSs, hmin_eq_hx]
        exact h3_s1_pA_ulo_c4 hd_eq hp4 hhx2 hhy2 hbg2 hX_sum hY_sum hXY_pq
          (by rw [← hhu_eq]; exact hX_eq) hY_eq hA_pos hB_pos hA_card hbg_mem hB_eq_p1 hB_sum_hx
      · -- `p ≤ B.card` and `minSum B (p - 1) = maxSum B (p - 1)` ⇒ `B = bg^b` and `1 ∈ A` (Fam 3!)
        have hB_ge_p : p ≤ B.card := by clear * - hB_ge_p1 hB_eq_p1; omega
        have hB_all_bg : ∀ b ∈ B, b = bg := by
          intro b hb
          by_contra hne
          have hlt : b < bg := lt_of_le_of_ne (hB_le_bg b hb) hne
          have hb_B' : b ∈ B.erase bg := (Multiset.mem_erase_of_ne hne).mpr hb
          rcases multiset_split_minSum ((B.erase bg).erase b) (p - 2) (by
            rw [Multiset.card_erase_of_mem hb_B', Multiset.card_erase_of_mem hbg_mem,
              Nat.pred_eq_sub_one, Nat.pred_eq_sub_one]; clear * - hB_ge_p hp4; omega) with
            ⟨T, _, hspT, hScT, _, _, _⟩
          have hle_b : b ::ₘ T ≤ B := by
            rw [← Multiset.cons_erase hbg_mem]
            refine le_trans ?_ (Multiset.le_cons_self (B.erase bg) bg)
            rw [← Multiset.cons_erase hb_B']
            exact Multiset.cons_le_cons b (by rw [hspT]; exact Multiset.le_add_right _ _)
          have hle_bg : bg ::ₘ T ≤ B := by
            rw [← Multiset.cons_erase hbg_mem]
            exact Multiset.cons_le_cons bg (le_trans (by rw [hspT]; exact Multiset.le_add_right _ _) (Multiset.erase_le b _))
          have h1 := minSum_le_submultiset_sum0 (k := p - 1) hle_b (by rw [Multiset.card_cons, hScT]; clear * - hp4; omega)
          have h2 := submultiset_sum_le_maxSum (k := p - 1) hle_bg (by rw [Multiset.card_cons, hScT]; clear * - hp4; omega)
          rw [Multiset.sum_cons] at h1 h2
          clear * - h1 h2 hlt hmin_eq_hx hmax_eq_hx; omega
        have h1A : 1 ∈ A := by
          rcases h1mem with h | h
          · exact h
          · have := hB_all_bg 1 h; clear * - this hbg2; omega
        have hhx_eq_mul : hx = (p - 1) * bg := by
          rcases multiset_split_minSum B (p - 1) hB_ge_p1 with ⟨S, _, hsp, hSc, hSs, _, _⟩
          have h1 : S.sum ≤ S.card * bg := multiset_sum_le_mul_card (fun b hb => le_of_eq (hB_all_bg b (by rw [hsp]; exact Multiset.mem_add.mpr (Or.inl hb))))
          have h2 : bg * S.card ≤ S.sum := multiset_sum_ge_mul_card_comm (fun b hb => le_of_eq (hB_all_bg b (by rw [hsp]; exact Multiset.mem_add.mpr (Or.inl hb))).symm)
          rw [hSc, hSs, hmin_eq_hx] at h1 h2; rw [mul_comm] at h2; clear * - h1 h2; omega
        -- Close Fam 3 via `h3_s1_m1_u2_driver` with `A1 = {1}`, `B1 = bg^{p - 2}`!
        rcases multiset_split_minSum B (p - 2) (by clear * - hB_ge_p hp4; omega) with ⟨B1, B2, hBsp, hB1c, _, _, _⟩
        have hB1_sum : B1.sum = (p - 2) * bg := by
          have h1 : B1.sum ≤ B1.card * bg := multiset_sum_le_mul_card (fun b hb => le_of_eq (hB_all_bg b (by rw [hBsp]; exact Multiset.mem_add.mpr (Or.inl hb))))
          have h2 : bg * B1.card ≤ B1.sum := multiset_sum_ge_mul_card_comm (fun b hb => le_of_eq (hB_all_bg b (by rw [hBsp]; exact Multiset.mem_add.mpr (Or.inl hb))).symm)
          rw [hB1c] at h1 h2; rw [mul_comm] at h2; clear * - h1 h2; omega
        set w1 := 2 * ((p - 2) * bg) - 1
        have hw1_ge : 1 ≤ w1 := by
          have h1 : 2 * 2 ≤ (p - 2) * bg := Nat.mul_le_mul (by clear * - hp4; omega) hbg2
          dsimp only [w1]; clear * - h1; omega
        have hw1_lt : w1 < 2 * hx := by
          rw [hhx_eq_mul]
          have h1 : (p - 2) * bg + bg = (p - 1) * bg := by
            rw [← Nat.add_one_mul, show p - 2 + 1 = p - 1 by clear * - hp4; omega]
          dsimp only [w1]; clear * - h1 hbg2; omega
        have hbal1 : w1 + 2 * ({1} : Multiset ℕ).sum = 1 + 2 * B1.sum := by
          rw [Multiset.sum_singleton, hB1_sum]; dsimp only [w1]
          have h1 : 2 * 2 ≤ (p - 2) * bg := Nat.mul_le_mul (by clear * - hp4; omega) hbg2
          clear * - h1; omega
        refine h3_s1_m1_u2_driver (A1 := {1}) (A2 := A.erase 1) (B1 := B1) (B2 := B2)
          hd_eq hp4 (by clear * - hhx2; omega) (by clear * - hhy2; omega) ⟨hx + hy, by ring⟩
          ⟨hu, rfl⟩ (by clear * - hhu1; omega) hX_sum hY_sum hXY_pq hX_eq hY_eq
          (Multiset.cons_erase h1A) hBsp.symm hA_pos hB_pos
          (by rw [Multiset.card_singleton, hB1c]; clear * - hp4; omega)
          hw1_ge hw1_lt le_rfl (by clear * - hhy2; omega) hbal1 ?_
        refine edgeAt_of_r_scaled_exact le_rfl hw1_ge le_rfl
          (by dsimp only [w1]; have h1 : 2 * 2 ≤ (p - 2) * bg := Nat.mul_le_mul (by clear * - hp4; omega) hbg2; clear * - h1; omega)
          (Multiset.singleton_ne_zero 1) (Multiset.card_pos.mp (by rw [hB1c]; clear * - hp4; omega))
          (fun a ha => by rw [Multiset.mem_singleton] at ha; rw [ha])
          (fun b hb => hB_pos b (by rw [hBsp]; exact Multiset.mem_add.mpr (Or.inl hb)))
          (by rw [hmap_sum]) (by rw [hmap_sum]; exact hbal1.symm) ?_
        intro g _ _ hgmem
        have hg1 : g = 1 := Nat.dvd_one.mp (hgmem 1 (Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self 1))))
        rw [hg1, one_mul, Multiset.card_singleton, hB1c, hB1_sum]
        have h1 : 2 * (p - 2) ≤ (p - 2) * bg := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hbg2
        refine le_trans ?_ (le_max_right _ _); clear * - h1 hp4; omega
    · -- ULO Case B (`B.card ≤ p - 2`, `p - 1 ≤ A.card`, `k_lo = p - 1 - B.card ≥ 1`)
      push Not at hB_ge_p1
      have hB_le_p2 : B.card ≤ p - 2 := by clear * - hB_ge_p1 hp4; omega
      have hA_ge_p1 : p - 1 ≤ A.card := by clear * - hAB_card hB_le_p2 hpq hp4; omega
      set klo := p - 1 - B.card
      have hklo_eq : f - B'.card = klo := by rw [hB'c]; dsimp only [f, klo]; clear * - hB_card hB_le_p2 hp4; omega
      have hf_sub : f - (f - B'.card) = B'.card := by rw [hB'c]; dsimp only [f]; clear * - hB_card hB_le_p2 hp4; omega
      rw [hf_sub, hklo_eq] at hulo
      have hmaxB'_all : maxSum LB_l B'.card = B'.sum := by
        rcases multiset_split_maxSum B' B'.card le_rfl with ⟨S, R, hsp, hSc, hSs, _, _⟩
        have hR0 : R = 0 := Multiset.card_eq_zero.mp (by
          have := congrArg Multiset.card hsp; rw [Multiset.card_add, hSc] at this; clear * - this; omega)
        rw [hR0, add_zero] at hsp; rw [← hSs, ← hsp]
      rw [hmaxB'_all] at hulo
      have hB_sum_le : B.sum ≤ hu + 1 + minSum LA_l klo := by
        dsimp only [Wlo] at hulo; clear * - hulo hB's; omega
      have hhy_le : hy ≤ minSum LA_l (p - 1) := hno_sY hA_ge_p1
      rcases multiset_split_minSum A klo (by dsimp only [klo]; clear * - hA_ge_p1 hB_card hp4; omega) with
        ⟨Slo, Rlo, hspLo, hScLo, hSsLo, _, _⟩
      have hRlo_c : p - 2 ≤ Rlo.card := by
        have := congrArg Multiset.card hspLo; rw [Multiset.card_add, hScLo] at this
        dsimp only [klo] at this; clear * - this hAB_card hB_le_p2 hpq hp4; omega
      have hAs_lo : minSum LA_l klo + Rlo.sum = A.sum := by
        have := congrArg Multiset.sum hspLo; rw [Multiset.sum_add, hSsLo] at this; exact this.symm
      have hRlo_ge_max : maxSum LA_l (p - 2) ≤ Rlo.sum := by
        -- `Rlo` contains the `Rlo.card` largest elements of `A`, so `Rlo.sum = maxSum A Rlo.card ≥ maxSum A (p - 2)`.
        rcases multiset_split_minSum A klo (by dsimp only [klo]; clear * - hA_ge_p1 hB_card hp4; omega) with
          ⟨S1, R1, hsp1, hSc1, hSs1, _, _⟩
        have hR1_s : R1.sum = Rlo.sum := by
          have h1 := congrArg Multiset.sum hsp1; have h2 := congrArg Multiset.sum hspLo
          rw [Multiset.sum_add, hSs1] at h1; rw [Multiset.sum_add, hSsLo] at h2; clear * - h1 h2; omega
        have hR1_c : R1.card = A.card - klo := by
          have := congrArg Multiset.card hsp1; rw [Multiset.card_add, hSc1] at this; clear * - this; omega
        -- `minSum A klo + maxSum A (A.card - klo) = A.sum` since `S1` is smallest `klo` and `R1` is largest `A.card - klo`!
        have hR1_eq : R1.sum = maxSum LA_l (A.card - klo) := by
          have hle1 : R1.sum ≤ maxSum LA_l (A.card - klo) :=
            submultiset_sum_le_maxSum (by rw [hsp1]; exact Multiset.le_add_left _ _) hR1_c
          rcases multiset_split_maxSum A (A.card - klo) (Nat.sub_le _ _) with ⟨Tmax, Tmin, hspT, hScT, hSsT, _, _⟩
          have hTmin_c : Tmin.card = klo := by
            have := congrArg Multiset.card hspT; rw [Multiset.card_add, hScT] at this
            clear * - this hA_ge_p1 hB_card hp4; dsimp only [klo] at this ⊢; omega
          have hTmin_ge := minSum_le_submultiset_sum0 (M := A) (by rw [hspT]; exact Multiset.le_add_left _ _) hTmin_c
          have hTs := congrArg Multiset.sum hspT; rw [Multiset.sum_add, hSsT] at hTs
          have h1s := congrArg Multiset.sum hsp1; rw [Multiset.sum_add, hSs1] at h1s
          dsimp only [LA_l] at hle1 ⊢; clear * - hle1 hTmin_ge hTs h1s; omega
        rw [← hR1_s, hR1_eq]
        rcases multiset_split_maxSum A (p - 2) (by clear * - hA_ge_p1; omega) with ⟨T1, U1, hspU, hScU, hSsU, _, _⟩
        rcases multiset_split_minSum U1 (A.card - klo - (p - 2)) (by
          have := congrArg Multiset.card hspU; rw [Multiset.card_add, hScU] at this
          have hRc : p - 2 ≤ A.card - klo := by dsimp only [klo]; clear * - hAB_card hB_le_p2 hpq hp4; omega
          clear * - this hRc; omega) with ⟨T2, _, hspU2, hScU2, _, _, _⟩
        have hle12 : T1 + T2 ≤ A := by
          rw [hspU]; exact add_le_add le_rfl (by rw [hspU2]; exact Multiset.le_add_right _ _)
        have hc12 : (T1 + T2).card = A.card - klo := by
          rw [Multiset.card_add, hScU, hScU2]
          have hRc : p - 2 ≤ A.card - klo := by dsimp only [klo]; clear * - hAB_card hB_le_p2 hpq hp4; omega
          clear * - hRc; omega
        have := submultiset_sum_le_maxSum hle12 hc12
        rw [Multiset.sum_add, hSsU] at this; dsimp only [LA_l]; clear * - this; omega
      have hhy_ge_max : hx - 1 + maxSum LA_l (p - 2) ≤ hy := by
        clear * - hsum_eq hB_sum_le hAs_lo hRlo_ge_max hhx2; omega
      have hamin_ge : hx - 1 ≤ LA_l[0]'(by rw [hLA_len]; clear * - hA_card; omega) := by
        have h1 := minSum_succ_le_head_add_maxSum (k := p - 2) hLA_pw (by rw [hLA_len]; clear * - hA_ge_p1 hp4; omega)
        have hp_e : p - 2 + 1 = p - 1 := by clear * - hp4; omega
        rw [hp_e] at h1; clear * - h1 hhy_le hhy_ge_max; omega
      by_cases hamin2 : 2 ≤ LA_l[0]'(by rw [hLA_len]; clear * - hA_card; omega)
      · -- `a_min ≥ 2` ⇒ `1 ∈ B`! Close via `M1_u2` with `B1 = {1}`, `A1 = minSum A (p - 2)`!
        have h1B : 1 ∈ B := by
          rcases h1mem with h1A | h1B
          · have := hA_head_le 1 h1A; clear * - this hamin2; omega
          · exact h1B
        rcases multiset_split_minSum A (p - 2) (by clear * - hA_ge_p1; omega) with ⟨A1, A2, hAsp, hA1c, hA1s, _, _⟩
        have hA1_ge : 2 * (p - 2) ≤ A1.sum := by
          have h1 := multiset_sum_ge_mul_card_comm (fun a ha =>
            le_trans hamin2 (hA_head_le a (by rw [hAsp]; exact Multiset.mem_add.mpr (Or.inl ha))))
          rw [hA1c] at h1; exact h1
        have hA1_le_max : A1.sum ≤ maxSum LA_l (p - 2) :=
          submultiset_sum_le_maxSum (by rw [hAsp]; exact Multiset.le_add_right _ _) hA1c
        set v1 := 1 + 2 * (A1.sum - 1)
        have hv1_lt : v1 < 2 * hy + 1 := by
          dsimp only [v1]; clear * - hA1_le_max hhy_ge_max hhx2 hA1_ge hp4; omega
        have hbal1 : 1 + 2 * A1.sum = v1 + 2 * ({1} : Multiset ℕ).sum := by
          rw [Multiset.sum_singleton]; dsimp only [v1]; clear * - hA1_ge hp4; omega
        refine h3_s1_m1_u2_driver (A1 := A1) (A2 := A2) (B1 := {1}) (B2 := B.erase 1)
          hd_eq hp4 (by clear * - hhx2; omega) (by clear * - hhy2; omega) ⟨hx + hy, by ring⟩
          ⟨hu, rfl⟩ (by clear * - hhu1; omega) hX_sum hY_sum hXY_pq hX_eq hY_eq
          hAsp.symm (Multiset.cons_erase h1B) hA_pos hB_pos
          (by rw [hA1c, Multiset.card_singleton]; clear * - hp4; omega)
          le_rfl (by clear * - hhx2; omega) (by dsimp only [v1]; clear * -; omega) hv1_lt hbal1 ?_
        refine edgeAt_of_r_scaled_exact le_rfl le_rfl (by dsimp only [v1]; clear * -; omega)
          (by dsimp only [v1]; clear * - hA1_ge hp4; omega)
          (Multiset.card_pos.mp (by rw [hA1c]; clear * - hp4; omega)) (Multiset.singleton_ne_zero 1)
          (fun a ha => hA_pos a (by rw [hAsp]; exact Multiset.mem_add.mpr (Or.inl ha)))
          (fun b hb => by rw [Multiset.mem_singleton] at hb; rw [hb])
          (by rw [hmap_sum]) (by rw [hmap_sum]; exact hbal1.symm) ?_
        intro g _ _ hgmem
        have hg1 : g = 1 := Nat.dvd_one.mp (hgmem 1 (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self 1))))
        rw [hg1, one_mul, hA1c, Multiset.card_singleton]
        refine le_trans ?_ (le_max_left _ _); clear * - hA1_ge hp4; omega
      · -- `a_min = 1`, so `hx = 2, hu = 1`, `A ⊆ {1, 2}`!
        have hhx_eq2 : hx = 2 := by clear * - hhx2 hamin_ge hamin2; omega
        have hhu_eq1 : hu = 1 := by clear * - hhu1 hhu_lt hhx_eq2; omega
        have hA12_vals : ∀ a ∈ A, a = 1 ∨ a = 2 := fun a ha => by
          have h1 := hA_pos a ha; have h2 := hA_le_hx a ha; clear * - h1 h2 hhx_eq2; omega
        by_cases h2A : 2 ∈ A
        · have h1A : 1 ∈ A := by
            have hmem : LA_l[0]'(by rw [hLA_len]; clear * - hA_card; omega) ∈ A :=
              (Multiset.mem_sort _).mp (List.getElem_mem _)
            have heq1 : LA_l[0]'(by rw [hLA_len]; clear * - hA_card; omega) = 1 := by
              have := hA_pos _ hmem; clear * - this hamin2; omega
            exact heq1 ▸ hmem
          have hdiff : maxSum LA_l (p - 2) + 1 ≤ minSum LA_l (p - 1) := by
            clear * - hhy_le hhy_ge_max hhx_eq2; omega
          have hdisj := one_two_min_sub_max_ge_one (k := p - 2) (by clear * - hp4; omega) (by clear * - hA_ge_p1 hp4; omega)
            hA12_vals h1A h2A (by rw [show p - 2 + 1 = p - 1 by clear * - hp4; omega]; exact hdiff)
          have hc1_eq1 : A.count 1 = 1 := by
            rcases hdisj with hA_eq | hc1
            · -- `A.card = p - 1` ⇒ `B.card = p - 2, klo = 1`, `B.sum ≤ 3`, impossible since `B.card ≥ 3, bg ≥ 2`!
              have hB_eq : B.card = p - 2 := by clear * - hA_eq hAB_card hB_le_p2 hpq hp4; omega
              have hklo1 : klo = 1 := by dsimp only [klo]; clear * - hB_eq hp4; omega
              have hmin1 : minSum LA_l 1 ≤ 1 := by
                have := minSum_le_submultiset_sum0 (Multiset.singleton_le.mpr h1A) (Multiset.card_singleton 1)
                simpa using this
              have hB_sum_ge4 : 4 ≤ B.sum := by
                have h1 : 1 * B'.card ≤ B'.sum := multiset_sum_ge_mul_card_comm hB'_pos
                rw [one_mul, hB'c] at h1; clear * - h1 hB's hB_card hbg2; omega
              rw [hklo1] at hB_sum_le; clear * - hB_sum_le hmin1 hhu_eq1 hB_sum_ge4; omega
            · exact hc1
          -- `A = 1 ::ₘ 2^{A.card - 1}`! Close via `M1_u2` with `A1 = 1 ::ₘ 2^{p - 3}`, `B1 = {b_min}`!
          have hA_rep : A = 1 ::ₘ Multiset.replicate (A.card - 1) 2 := by
            have hc2_eq : A.count 2 = A.card - 1 := by
              have hr : A = Multiset.replicate (A.count 1) 1 + Multiset.replicate (A.count 2) 2 := by
                ext x; rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
                by_cases h1x : x = 1
                · subst h1x; simp
                · by_cases h2x : x = 2
                  · subst h2x; simp
                  · simp only [if_neg (Ne.symm h1x), if_neg (Ne.symm h2x), add_zero]
                    exact Multiset.count_eq_zero.mpr fun h => by rcases hA12_vals x h with rfl | rfl <;> contradiction
              have := congrArg Multiset.card hr
              simp only [Multiset.card_add, Multiset.card_replicate, hc1_eq1] at this; clear * - this; omega
            ext x; rw [Multiset.count_cons, Multiset.count_replicate]
            by_cases h1x : x = 1
            · subst h1x; simp [hc1_eq1]
            · by_cases h2x : x = 2
              · subst h2x; simp [hc2_eq]
              · simp only [if_neg h1x, if_neg (Ne.symm h2x), add_zero]
                exact Multiset.count_eq_zero.mpr fun h => by rcases hA12_vals x h with rfl | rfl <;> contradiction
          set bmin := (B.sort (· ≤ ·))[0]'(by rw [Multiset.length_sort]; clear * - hB_card; omega)
          have hbmin_mem : bmin ∈ B := (Multiset.mem_sort _).mp (List.getElem_mem _)
          have hbmin_le : 3 * bmin ≤ B.sum := by
            have h1 : bmin * B.card ≤ B.sum := multiset_sum_ge_mul_card_comm (fun b hb => by
              rcases List.getElem_of_mem ((Multiset.mem_sort (· ≤ ·)).mpr hb) with ⟨idx, hidx, h_eq⟩
              rw [← h_eq]
              rcases Nat.eq_zero_or_pos idx with rfl | hpos
              · exact le_rfl
              · exact List.pairwise_iff_getElem.mp (Multiset.pairwise_sort B (· ≤ ·)) 0 idx _ hidx hpos)
            have h2 := Nat.mul_le_mul_left bmin hB_card
            clear * - h1 h2; omega
          have hmin_klo_le : minSum LA_l klo ≤ 2 * klo - 1 := by
            have hle : 1 ::ₘ Multiset.replicate (klo - 1) 2 ≤ A := by
              rw [hA_rep]; exact Multiset.cons_le_cons 1 (Multiset.le_iff_count.mpr fun x => by
                simp only [Multiset.count_replicate]; split_ifs
                · dsimp only [klo]; clear * - hA_ge_p1 hB_card hp4; omega
                · exact Nat.zero_le _)
            have h1 := minSum_le_submultiset_sum0 (k := klo) hle (by simp; clear * - hB_le_p2 hp4; omega)
            simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul] at h1
            dsimp only [LA_l]; dsimp only [klo] at h1 ⊢; clear * - h1 hB_le_p2 hp4; omega
          have hA_sum_eq : A.sum = 2 * A.card - 1 := by rw [hA_rep]; simp; clear * - hA_card; omega
          have hhy_ge : 2 * p - 3 ≤ hy := by
            dsimp only [klo] at hB_sum_le hmin_klo_le
            clear * - hsum_eq hhx_eq2 hhu_eq1 hA_sum_eq hB_sum_le hmin_klo_le hAB_card hpq hB_le_p2 hp4; omega
          have hbmin_lt : bmin < 2 * p - 5 := by
            dsimp only [klo] at hB_sum_le hmin_klo_le
            clear * - hbmin_le hB_sum_le hmin_klo_le hhu_eq1 hB_card hB_le_p2 hp4; omega
          set A1 : Multiset ℕ := 1 ::ₘ Multiset.replicate (p - 3) 2
          set A2 : Multiset ℕ := Multiset.replicate (A.card - (p - 2)) 2
          have hA12 : A1 + A2 = A := by
            rw [hA_rep]; dsimp only [A1, A2]
            rw [Multiset.cons_add, ← Multiset.replicate_add]
            congr 2; clear * - hA_ge_p1 hp4; omega
          have hA1s : A1.sum = 2 * p - 5 := by simp [A1]; clear * - hp4; omega
          set v1 := 1 + 2 * (A1.sum - bmin)
          have hv1_lt : v1 < 2 * hy + 1 := by
            have hbmin_pos : 1 ≤ bmin := hB_pos bmin hbmin_mem
            dsimp only [v1]; rw [hA1s]; clear * - hhy_ge hbmin_pos hbmin_lt hp4; omega
          have hbal1 : 1 + 2 * A1.sum = v1 + 2 * ({bmin} : Multiset ℕ).sum := by
            rw [Multiset.sum_singleton]; dsimp only [v1]; rw [hA1s]; clear * - hbmin_lt; omega
          refine h3_s1_m1_u2_driver (A1 := A1) (A2 := A2) (B1 := {bmin}) (B2 := B.erase bmin)
            hd_eq hp4 (by clear * - hhx2; omega) (by clear * - hhy2; omega) ⟨hx + hy, by ring⟩
            ⟨hu, rfl⟩ (by clear * - hhu1; omega) hX_sum hY_sum hXY_pq hX_eq hY_eq
            hA12 (Multiset.cons_erase hbmin_mem) hA_pos hB_pos
            (by simp [A1]; clear * - hp4; omega)
            le_rfl (by clear * - hhx2; omega) (by dsimp only [v1]; clear * -; omega) hv1_lt hbal1 ?_
          refine edgeAt_of_r_scaled_exact le_rfl le_rfl (by dsimp only [v1]; clear * -; omega)
            (by dsimp only [v1]; rw [hA1s]; clear * - hbmin_lt; omega)
            Multiset.cons_ne_zero (Multiset.singleton_ne_zero bmin)
            (fun a ha => hA_pos a (by rw [← hA12]; exact Multiset.mem_add.mpr (Or.inl ha)))
            (fun b hb => by rw [Multiset.mem_singleton] at hb; rw [hb]; exact hB_pos bmin hbmin_mem)
            (by rw [hmap_sum]) (by rw [hmap_sum]; exact hbal1.symm) ?_
          intro g _ _ hgmem
          have hg1 : g = 1 := Nat.dvd_one.mp (hgmem 1 (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
          rw [hg1, one_mul, hA1s]
          simp only [A1, Multiset.card_cons, Multiset.card_replicate, Multiset.card_singleton]
          refine le_trans ?_ (le_max_left _ _); clear * - hp4; omega
        · -- `2 ∉ A` ⇒ `A = 1^a`, `B.card + 1 ≤ p` → `h3_s1_pA_fam2_le`!
          have hA_rep : A = Multiset.replicate A.card 1 :=
            Multiset.eq_replicate.mpr ⟨rfl, fun a ha => (hA12_vals a ha).resolve_right (fun h => h2A (h ▸ ha))⟩
          have hX_rep : X = 4 ::ₘ 3 ::ₘ Multiset.replicate A.card 2 := by
            rw [hX_eq, hhx_eq2, hhu_eq1]; conv_lhs => rw [hA_rep]
            rw [Multiset.map_replicate]
          exact h3_s1_pA_fam2_le hd_eq hpq hhy2 hbg2 hbg_mem hX_sum hY_sum hXY_pq
            hX_rep hY_eq hB_pos hB_card (by clear * - hB_le_p2 hp4; omega)
  · -- JUMP (`2 ≤ bg`) at `k0`
    have hstepA := minSum_succ_le_head_add_maxSum (k := k0) hLA_pw (by rw [hLA_len]; clear * - hk0_lt; omega)
    have hstepB := minSum_succ_le_head_add_maxSum (k := f - (k0 + 1)) hLB'_pw
      (by rw [hLB'_len, hB'c]; rw [hB'c] at hk0_lo; clear * - hk0_lo hk0_lt; omega)
    have hfk_e : f - (k0 + 1) + 1 = f - k0 := by clear * - hk0_lt; omega
    rw [hfk_e] at hstepB
    set amin := LA_l[0]'(by rw [hLA_len]; clear * - hA_card; omega)
    set b'min := LB_l[0]'(by rw [hLB'_len, hB'c]; clear * - hB_card; omega)
    have hamin_le : amin ≤ hx := hA_le_hx amin ((Multiset.mem_sort _).mp (List.getElem_mem _))
    have hb'min_le : b'min ≤ bg := hB'_le b'min ((Multiset.mem_sort _).mp (List.getElem_mem _))
    have hsum_ab : hx + bg - 1 ≤ amin + b'min := by
      dsimp only [Wlo, Whi] at hLk0 hUk1; clear * - hLk0 hUk1 hstepA hstepB; omega
    rcases h1mem' with h1A | h1B'
    · -- Case 1a: `1 ∈ A` ⇒ `amin = 1`, `hx = 2`, `hu = 1`, `B = bg^b`!
      have hamin_eq1 : amin = 1 := le_antisymm (hA_head_le 1 h1A) (hA_pos amin ((Multiset.mem_sort _).mp (List.getElem_mem _)))
      have hhx_eq2 : hx = 2 := by clear * - hsum_ab hamin_eq1 hb'min_le hhx2; omega
      have hhu_eq1 : hu = 1 := by clear * - hhu1 hhu_lt hhx_eq2; omega
      have hb'min_eq : b'min = bg := by clear * - hsum_ab hamin_eq1 hhx_eq2 hb'min_le; omega
      have hB_all_bg : ∀ b ∈ B, b = bg := fun b hb => by
        by_cases hbe : b = bg
        · exact hbe
        · exact le_antisymm (hB_le_bg b hb) (hb'min_eq ▸ hB'_head_le b ((Multiset.mem_erase_of_ne hbe).mpr hb))
      have hB_rep : B = Multiset.replicate B.card bg := Multiset.eq_replicate.mpr ⟨rfl, hB_all_bg⟩
      have hB'_rep : B' = Multiset.replicate (B.card - 1) bg := by
        have h1 : bg ::ₘ B' = bg ::ₘ Multiset.replicate (B.card - 1) bg := by
          conv_lhs => rw [hB_er, hB_rep]
          obtain ⟨m, hm⟩ : ∃ m, B.card = m + 1 := ⟨B.card - 1, by clear * - hB_card; omega⟩
          rw [hm, Multiset.replicate_succ]; simp
        exact (Multiset.cons_inj_right bg).mp h1
      have hLB'_eq : LB_l = List.replicate (B.card - 1) bg := by
        have h1 : (LB_l : Multiset ℕ) = (List.replicate (B.card - 1) bg : Multiset ℕ) := by
          rw [hLB'_coe, hB'_rep, Multiset.coe_replicate]
        have hperm := Multiset.coe_eq_coe.mp h1
        exact List.eq_replicate_iff.mpr ⟨by rw [hperm.length_eq, List.length_replicate],
          fun x hx => List.eq_of_mem_replicate (hperm.mem_iff.mp hx)⟩
      have hA12_vals : ∀ a ∈ A, a = 1 ∨ a = 2 := fun a ha => by
        have h1 := hA_pos a ha; have h2 := hA_le_hx a ha; clear * - h1 h2 hhx_eq2; omega
      by_cases h2A : 2 ∈ A
      · -- `2 ∈ A` and `1 ∈ A`: forces `A.count 1 = 1` and `(f - k0) * bg = 3 + 2 * k0`!
        have hminB : minSum LB_l (f - k0) = (f - k0) * bg := by
          rw [hLB'_eq]; simp [minSum, List.take_replicate, show f - k0 ≤ B.card - 1 by rw [hB'c] at hk0_lo; clear * - hk0_lo; omega]
        have hmaxB : maxSum LB_l (f - (k0 + 1)) = (f - (k0 + 1)) * bg := by
          rw [hLB'_eq]; simp only [maxSum, List.drop_replicate, List.length_replicate, List.sum_replicate, smul_eq_mul]
          congr 1; rw [hB'c] at hk0_lo; clear * - hk0_lo; omega
        rw [hminB] at hLk0; rw [hmaxB] at hUk1
        have hfk_mul : (f - (k0 + 1)) * bg + bg = (f - k0) * bg := by
          rw [← Nat.add_one_mul, hfk_e]
        have hdiffA : maxSum LA_l k0 + 1 ≤ minSum LA_l (k0 + 1) := by
          dsimp only [Wlo, Whi] at hLk0 hUk1; clear * - hLk0 hUk1 hfk_mul hhx_eq2 hhu_eq1; omega
        have hk0_pos : 1 ≤ k0 := by
          by_contra hk00
          have hk0_eq0 : k0 = 0 := by clear * - hk00; omega
          have hmin1 : minSum LA_l 1 ≤ 1 := by
            have := minSum_le_submultiset_sum0 (Multiset.singleton_le.mpr h1A) (Multiset.card_singleton 1)
            dsimp only [LA_l]; simpa using this
          rw [hk0_eq0] at hLk0 hUk1 hfk_mul
          rw [Nat.sub_zero] at hLk0 hfk_mul
          rw [maxSum_zero] at hLk0
          simp only [zero_add] at hUk1 hfk_mul
          have h4f : 2 * 2 ≤ f * bg := Nat.mul_le_mul (by dsimp only [f]; clear * - hp4; omega) hbg2
          dsimp only [Whi] at hLk0; dsimp only [Wlo] at hUk1
          rw [hhx_eq2, hhu_eq1] at hLk0; rw [hhu_eq1] at hUk1
          clear * - hLk0 hUk1 hfk_mul hmin1 h4f; omega
        have hcard_ne : A.card ≠ k0 + 1 := by
          intro hA_eq
          have hmax_ge : A.sum - 1 ≤ maxSum LA_l k0 := by
            have h1 := submultiset_sum_le_maxSum (k := k0) (Multiset.erase_le 1 A)
              (by rw [Multiset.card_erase_of_mem h1A, hA_eq, Nat.pred_eq_sub_one]; clear * -; omega)
            have h2 : A.sum = 1 + (A.erase 1).sum := by rw [← Multiset.sum_cons, Multiset.cons_erase h1A]
            dsimp only [LA_l]; clear * - h1 h2; omega
          have hB_sum_ge : (f - k0 + 1) * bg ≤ B.sum := by
            have h1 : B.sum = B.card * bg := by (conv_lhs => rw [hB_rep]); simp
            rw [h1]; exact Nat.mul_le_mul_right bg (by rw [hB'c] at hk0_lo; clear * - hk0_lo hB_card; omega)
          dsimp only [Whi] at hLk0; rw [hhx_eq2, hhu_eq1] at hLk0
          have hbg_fk : (f - k0) * bg + bg ≤ B.sum := by rw [← Nat.add_one_mul]; exact hB_sum_ge
          have hA_sum_pos : 1 ≤ A.sum := by
            have := multiset_sum_ge_mul_card_comm hA_pos; rw [one_mul] at this; clear * - this hA_card; omega
          clear * - hsum_eq hhx_eq2 hhu_eq1 hmax_ge hA_sum_pos hbg_fk hLk0 hbg_le_hy hbg2; omega
        have hc1_eq1 : A.count 1 = 1 :=
          (one_two_min_sub_max_ge_one hk0_pos (by clear * - hk0_lt; omega) hA12_vals h1A h2A hdiffA).resolve_left hcard_ne
        have hA_rep : A = 1 ::ₘ Multiset.replicate (A.card - 1) 2 := by
          have hc2_eq : A.count 2 = A.card - 1 := by
            have hr : A = Multiset.replicate (A.count 1) 1 + Multiset.replicate (A.count 2) 2 := by
              ext x; rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
              by_cases h1x : x = 1
              · subst h1x; simp
              · by_cases h2x : x = 2
                · subst h2x; simp
                · simp only [if_neg (Ne.symm h1x), if_neg (Ne.symm h2x), add_zero]
                  exact Multiset.count_eq_zero.mpr fun h => by rcases hA12_vals x h with rfl | rfl <;> contradiction
            have := congrArg Multiset.card hr
            simp only [Multiset.card_add, Multiset.card_replicate, hc1_eq1] at this; clear * - this; omega
          ext x; rw [Multiset.count_cons, Multiset.count_replicate]
          by_cases h1x : x = 1
          · subst h1x; simp [hc1_eq1]
          · by_cases h2x : x = 2
            · subst h2x; simp [hc2_eq]
            · simp only [if_neg h1x, if_neg (Ne.symm h2x), add_zero]
              exact Multiset.count_eq_zero.mpr fun h => by rcases hA12_vals x h with rfl | rfl <;> contradiction
        have hmaxA_eq : maxSum LA_l k0 = 2 * k0 := by
          have hle1 : Multiset.replicate k0 2 ≤ A := by
            rw [hA_rep]; exact le_trans (Multiset.le_iff_count.mpr fun x => by
              simp only [Multiset.count_replicate]; split_ifs <;> (clear * - hk0_lt; omega)) (Multiset.le_cons_self _ _)
          have hge := submultiset_sum_le_maxSum hle1 (Multiset.card_replicate k0 2)
          simp only [Multiset.sum_replicate, smul_eq_mul] at hge
          rcases multiset_split_maxSum A k0 (by clear * - hk0_lt; omega) with ⟨S, _, hsp, hSc, hSs, _, _⟩
          have hle2 := multiset_sum_le_mul_card (fun a ha => by
            have := hA_le_hx a (by rw [hsp]; exact Multiset.mem_add.mpr (Or.inl ha)); rw [hhx_eq2] at this; exact this)
          rw [hSc, hSs] at hle2; dsimp only [LA_l]; clear * - hge hle2; omega
        have hminA_eq : minSum LA_l (k0 + 1) = 2 * k0 + 1 := by
          have hle1 : 1 ::ₘ Multiset.replicate k0 2 ≤ A := by
            rw [hA_rep]; exact Multiset.cons_le_cons 1 (Multiset.le_iff_count.mpr fun x => by
              simp only [Multiset.count_replicate]; split_ifs <;> (clear * - hk0_lt; omega))
          have hle := minSum_le_submultiset_sum0 (k := k0 + 1) hle1 (by simp)
          simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul] at hle
          dsimp only [LA_l] at hdiffA hmaxA_eq ⊢; clear * - hle hdiffA hmaxA_eq; omega
        have hfk_eq : (f - k0) * bg = 2 * k0 + 3 := by
          dsimp only [Wlo, Whi] at hLk0 hUk1
          rw [hmaxA_eq] at hLk0; rw [hminA_eq] at hUk1
          clear * - hLk0 hUk1 hfk_mul hhx_eq2 hhu_eq1; omega
        have hA_card_ge : k0 + 2 ≤ A.card := by
          have hAs : A.sum = 2 * A.card - 1 := by (conv_lhs => rw [hA_rep]); simp; clear * - hA_card; omega
          have hBs : B.sum = B.card * bg := by (conv_lhs => rw [hB_rep]); simp
          have hB_ge : (f - k0 + 1) * bg ≤ B.sum := by
            rw [hBs]; exact Nat.mul_le_mul_right bg (by rw [hB'c] at hk0_lo; clear * - hk0_lo hB_card; omega)
          rw [Nat.add_one_mul, hfk_eq] at hB_ge
          clear * - hsum_eq hhx_eq2 hhu_eq1 hAs hB_ge hbg_le_hy hbg2; omega
        -- Close via `M1_u2` with `A1 = 2^{k0 + 1}`, `B1 = bg^{f - k0}` (`w1 = 3, v1 = 1`)!
        set A1 : Multiset ℕ := Multiset.replicate (k0 + 1) 2
        set A2 : Multiset ℕ := 1 ::ₘ Multiset.replicate (A.card - 1 - (k0 + 1)) 2
        have hA12 : A1 + A2 = A := by
          conv_rhs => rw [hA_rep]
          dsimp only [A1, A2]
          rw [Multiset.add_cons, ← Multiset.replicate_add]
          congr 2; clear * - hA_card_ge; omega
        set B1 : Multiset ℕ := Multiset.replicate (f - k0) bg
        set B2 : Multiset ℕ := Multiset.replicate (B.card - (f - k0)) bg
        have hB12 : B1 + B2 = B := by
          conv_rhs => rw [hB_rep]
          dsimp only [B1, B2]
          rw [← Multiset.replicate_add, Nat.add_sub_cancel' (by rw [hB'c] at hk0_lo; clear * - hk0_lo hB_card; omega)]
        have hbal1 : 3 + 2 * A1.sum = 1 + 2 * B1.sum := by
          simp only [A1, B1, Multiset.sum_replicate, smul_eq_mul]
          clear * - hfk_eq; omega
        refine h3_s1_m1_u2_driver (A1 := A1) (A2 := A2) (B1 := B1) (B2 := B2)
          hd_eq hp4 (by clear * - hhx2; omega) (by clear * - hhy2; omega) ⟨hx + hy, by ring⟩
          ⟨hu, rfl⟩ (by clear * - hhu1; omega) hX_sum hY_sum hXY_pq hX_eq hY_eq
          hA12 hB12 hA_pos hB_pos
          (by simp only [A1, B1, Multiset.card_replicate]; dsimp only [f]; clear * - hk0_lt hp4; omega)
          (by decide) (by rw [hhx_eq2]; decide) le_rfl (by clear * - hhy2; omega) hbal1 ?_
        refine edgeAt_of_r_scaled_exact le_rfl (by decide) le_rfl (by decide)
          (Multiset.card_pos.mp (by simp [A1])) (Multiset.card_pos.mp (by simp [B1]; clear * - hk0_lt; omega))
          (fun a ha => by rw [Multiset.mem_replicate] at ha; rw [ha.2]; decide)
          (fun b hb => by rw [Multiset.mem_replicate] at hb; rw [hb.2]; clear * - hbg2; omega)
          (by rw [hmap_sum]) (by rw [hmap_sum]; exact hbal1.symm) ?_
        intro g _ hgdiff _
        have hdiff1 : Int.natAbs ((B1.sum : ℤ) - (A1.sum : ℤ)) = 1 := by
          simp only [A1, B1, Multiset.sum_replicate, smul_eq_mul]; clear * - hfk_eq; omega
        rw [hdiff1] at hgdiff
        have hg1 : g = 1 := Nat.dvd_one.mp hgdiff
        rw [hg1, one_mul]
        simp only [A1, B1, Multiset.card_replicate, Multiset.sum_replicate, smul_eq_mul]
        have h2f : 2 * (f - k0) ≤ (f - k0) * bg := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hbg2
        refine le_trans ?_ (le_max_right _ _); clear * - h2f hfk_eq hk0_lt; omega
      · -- `2 ∉ A` ⇒ `A = 1^a`, `B = bg^b` (Fam 2!)
        have hA_rep : A = Multiset.replicate A.card 1 :=
          Multiset.eq_replicate.mpr ⟨rfl, fun a ha => (hA12_vals a ha).resolve_right (fun h => h2A (h ▸ ha))⟩
        have hX_rep : X = 4 ::ₘ 3 ::ₘ Multiset.replicate A.card 2 := by
          rw [hX_eq, hhx_eq2, hhu_eq1]; conv_lhs => rw [hA_rep]
          rw [Multiset.map_replicate]
        by_cases hb_le : B.card + 1 ≤ p
        · exact h3_s1_pA_fam2_le hd_eq hpq hhy2 hbg2 hbg_mem hX_sum hY_sum hXY_pq
            hX_rep hY_eq hB_pos hB_card hb_le
        · push Not at hb_le
          have hY_rep : Y = (2 * hy + 1) ::ₘ Multiset.replicate B.card (2 * bg) := by
            rw [hY_eq]; conv_lhs => rw [hB_rep]
            rw [Multiset.map_replicate]
          exact h3_s1_pA_fam2_ge hd_eq hp4 hhy2 hbg2 hbg_le_hy (by clear * - hb_le; omega) hX_sum hY_sum hXY_pq
            hX_rep hY_rep
    · -- Case 1b: `1 ∈ B'` ⇒ `b'min = 1`, `bg = 2`, `A = hx^a` (Fam 4!)
      have hb'min_eq1 : b'min = 1 := le_antisymm (hB'_head_le 1 h1B') (hB'_pos b'min ((Multiset.mem_sort _).mp (List.getElem_mem _)))
      have hbg_eq2 : bg = 2 := by clear * - hsum_ab hb'min_eq1 hamin_le hbg2; omega
      have hamin_eq : amin = hx := by clear * - hsum_ab hb'min_eq1 hbg_eq2 hamin_le; omega
      have hA_all_hx : ∀ a ∈ A, a = hx := fun a ha => le_antisymm (hA_le_hx a ha) (hamin_eq ▸ hA_head_le a ha)
      have hA_rep : A = Multiset.replicate A.card hx := Multiset.eq_replicate.mpr ⟨rfl, hA_all_hx⟩
      have hB'12 : ∀ b ∈ B', b = 1 ∨ b = 2 := fun b hb => by
        have h1 := hB'_pos b hb; have h2 := hB'_le b hb; clear * - h1 h2 hbg_eq2; omega
      have hLA_eq : LA_l = List.replicate A.card hx := by
        have h1 : (LA_l : Multiset ℕ) = (List.replicate A.card hx : Multiset ℕ) := by
          rw [hLA_coe]; conv_lhs => rw [hA_rep]
          rw [Multiset.coe_replicate]
        have hperm := Multiset.coe_eq_coe.mp h1
        exact List.eq_replicate_iff.mpr ⟨by rw [hperm.length_eq, List.length_replicate],
          fun x hx' => List.eq_of_mem_replicate (hperm.mem_iff.mp hx')⟩
      have hmaxA_k0 : maxSum LA_l k0 = k0 * hx := by
        rw [hLA_eq]; simp only [maxSum, List.drop_replicate, List.length_replicate, List.sum_replicate, smul_eq_mul]
        congr 1; clear * - hk0_lt; omega
      have hminA_k1 : minSum LA_l (k0 + 1) = (k0 + 1) * hx := by
        rw [hLA_eq]; simp [minSum, List.take_replicate, show k0 + 1 ≤ A.card by clear * - hk0_lt; omega]
      rw [hmaxA_k0] at hLk0; rw [hminA_k1] at hUk1
      set target := (k0 + 1) * hx + hu
      have hkhx : k0 * hx + hx = (k0 + 1) * hx := by ring
      have hstepB' : minSum LB_l (f - k0) ≤ b'min + maxSum LB_l (f - (k0 + 1)) := hstepB
      have hminB'_eq : minSum LB_l (f - k0) = target := by
        dsimp only [Wlo, Whi, target] at hLk0 hUk1 ⊢
        rw [hbg_eq2] at hUk1; rw [hb'min_eq1] at hstepB'
        clear * - hLk0 hUk1 hstepB' hkhx; omega
      have hmaxB'_eq : maxSum LB_l (f - (k0 + 1)) = target - 1 := by
        dsimp only [Wlo, Whi, target] at hLk0 hUk1 ⊢
        rw [hbg_eq2] at hUk1; rw [hb'min_eq1] at hstepB'
        clear * - hLk0 hUk1 hstepB' hkhx hminB'_eq; omega
      -- Case 1: `p - 1 ≤ target` → `M1_u2` with `A1 = hx^{k0 + 1}`, `B1 = minSum B' (f - k0)`!
      by_cases htarget : p - 1 ≤ target
      · rcases multiset_split_minSum B' (f - k0) (by clear * - hk0_lo; omega) with
          ⟨B1, B2', hB'sp, hB1c, hB1s, _, hB1_eq⟩
        have hordB := multiset_split_minSum_le hB'sp hB1_eq
        have h1B1 : 1 ∈ B1 := by
          by_contra hnm
          have h1B2 : 1 ∈ B2' := (Multiset.mem_add.mp (by rw [← hB'sp]; exact h1B')).resolve_left hnm
          rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by rw [hB1c]; clear * - hk0_lt; omega)) with ⟨b1, hb1⟩
          have hle := hordB b1 hb1 1 h1B2
          have hge := hB'_pos b1 (by rw [hB'sp]; exact Multiset.mem_add.mpr (Or.inl hb1))
          exact hnm ((le_antisymm hle hge) ▸ hb1)
        set A1 : Multiset ℕ := Multiset.replicate (k0 + 1) hx
        set A2 : Multiset ℕ := Multiset.replicate (A.card - (k0 + 1)) hx
        have hA12 : A1 + A2 = A := by
          conv_rhs => rw [hA_rep]
          dsimp only [A1, A2]
          rw [← Multiset.replicate_add, Nat.add_sub_cancel' (by clear * - hk0_lt; omega)]
        have hB12 : B1 + (bg ::ₘ B2') = B := by
          rw [Multiset.add_cons, ← hB'sp, hB_er]
        have hB1s_t : B1.sum = target := by rw [hB1s]; exact hminB'_eq
        set w1 := 1 + 2 * hu
        have hbal1 : w1 + 2 * A1.sum = 1 + 2 * B1.sum := by
          rw [hB1s_t]; simp only [A1, Multiset.sum_replicate, smul_eq_mul]
          dsimp only [w1, target]; clear * -; omega
        refine h3_s1_m1_u2_driver (A1 := A1) (A2 := A2) (B1 := B1) (B2 := bg ::ₘ B2')
          hd_eq hp4 (by clear * - hhx2; omega) (by clear * - hhy2; omega) ⟨hx + hy, by ring⟩
          ⟨hu, rfl⟩ (by clear * - hhu1; omega) hX_sum hY_sum hXY_pq hX_eq hY_eq
          hA12 hB12 hA_pos hB_pos
          (by simp only [A1, Multiset.card_replicate, hB1c]; dsimp only [f]; clear * - hk0_lt hp4; omega)
          (by dsimp only [w1]; clear * -; omega) (by dsimp only [w1]; clear * - hhu_lt; omega)
          le_rfl (by clear * - hhy2; omega) hbal1 ?_
        refine edgeAt_of_r_scaled_exact le_rfl (by dsimp only [w1]; clear * -; omega) le_rfl
          (by dsimp only [w1]; clear * - hhu1; omega)
          (Multiset.card_pos.mp (by simp [A1])) (Multiset.card_pos.mp (by rw [hB1c]; clear * - hk0_lt; omega))
          (fun a ha => by rw [Multiset.mem_replicate] at ha; rw [ha.2]; clear * - hhx2; omega)
          (fun b hb => hB'_pos b (by rw [hB'sp]; exact Multiset.mem_add.mpr (Or.inl hb)))
          (by rw [hmap_sum]) (by rw [hmap_sum]; exact hbal1.symm) ?_
        intro g _ _ hgmem
        have hg1 : g = 1 := Nat.dvd_one.mp (hgmem 1 (Multiset.mem_add.mpr (Or.inr h1B1)))
        rw [hg1, one_mul, hB1s_t, hB1c]; simp only [A1, Multiset.card_replicate]
        refine le_trans ?_ (le_max_right _ _); dsimp only [f] at htarget ⊢; clear * - htarget hk0_lt hp4; omega
      · -- `target ≤ p - 2`
        push Not at htarget
        by_cases h2B' : 2 ∈ B'
        · -- Case 2: `2 ∈ B'`, `target ≤ p - 2` ⇒ `B'.card = f - k0`! Close via `M1_u2` with `k = ⌈(p - 1) / hx⌉`!
          have hfk1_pos : 1 ≤ f - (k0 + 1) := by
            by_contra h0
            have heq0 : f - (k0 + 1) = 0 := by clear * - h0; omega
            rw [heq0, maxSum_zero] at hmaxB'_eq
            dsimp only [target] at hmaxB'_eq
            have := Nat.mul_le_mul_left (k0 + 1) hhx2
            clear * - hmaxB'_eq this hhu1; omega
          have hdisj := one_two_min_sub_max_ge_one (M := B') (k := f - (k0 + 1)) hfk1_pos
            (by rw [hfk_e]; clear * - hk0_lo; omega) hB'12 h1B' h2B'
            (by rw [hfk_e]; dsimp only [LB_l] at hminB'_eq hmaxB'_eq; rw [hminB'_eq, hmaxB'_eq]; dsimp only [target]; clear * - hhx2 hhu1; omega)
          have hB'_eq_m : B'.card = f - k0 := by
            rcases hdisj with hcm | hc1
            · rw [hfk_e] at hcm; exact hcm
            · -- `B'.count 1 = 1` ⇒ `target = 2*(f - k0) - 1`, contradicting `target ≤ p - 2`!
              have hmin_ge : 2 * (f - k0) - 1 ≤ minSum LB_l (f - k0) := by
                rcases multiset_split_minSum B' (f - k0) (by clear * - hk0_lo; omega) with
                  ⟨S, _, hsp, hSc, hSs, _, _⟩
                have hS_le : S ≤ B' := by rw [hsp]; exact Multiset.le_add_right _ _
                have h1S : S.count 1 ≤ 1 := le_trans (Multiset.count_le_of_le 1 hS_le) (le_of_eq hc1)
                have hS2 : ∀ x ∈ S.erase 1, 2 ≤ x := fun x hx => by
                  rcases hB'12 x (by rw [hsp]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_of_mem_erase hx))) with rfl | rfl
                  · exfalso; have := Multiset.count_pos.mpr hx
                    rw [Multiset.count_erase_self] at this; clear * - this h1S; omega
                  · exact le_rfl
                by_cases h1in : 1 ∈ S
                · have h1 := multiset_sum_ge_mul_card_comm hS2
                  have h2 : S.sum = 1 + (S.erase 1).sum := by rw [← Multiset.sum_cons, Multiset.cons_erase h1in]
                  have h3 : (S.erase 1).card = f - k0 - 1 := by rw [Multiset.card_erase_of_mem h1in, hSc, Nat.pred_eq_sub_one]
                  rw [h3] at h1; dsimp only [LB_l]; clear * - h1 h2 hSs hk0_lt; omega
                · have h1 := multiset_sum_ge_mul_card_comm (m := S) (fun x hx => by
                    rcases hB'12 x (by rw [hsp]; exact Multiset.mem_add.mpr (Or.inl hx)) with rfl | rfl
                    · exact absurd hx h1in
                    · exact le_rfl)
                  rw [hSc, hSs] at h1; dsimp only [LB_l]; clear * - h1 hk0_lt; omega
              rw [hminB'_eq] at hmin_ge
              have htarget_ge : 2 * k0 + 3 ≤ target := by
                dsimp only [target]; have := Nat.mul_le_mul_left (k0 + 1) hhx2; clear * - this hhu1; omega
              dsimp only [f] at hmin_ge; clear * - hmin_ge htarget_ge htarget hk0_lt hp4; omega
          have hB'_sum_eq : B'.sum = target := by
            rcases multiset_split_minSum B' (f - k0) (by rw [hB'_eq_m]) with ⟨S, R, hsp, hSc, hSs, _, _⟩
            have hR0 : R = 0 := Multiset.card_eq_zero.mp (by
              have := congrArg Multiset.card hsp; rw [Multiset.card_add, hSc, hB'_eq_m] at this; clear * - this; omega)
            rw [hR0, add_zero] at hsp; rw [hsp, hSs]; exact hminB'_eq
          have hB_sum_eq : B.sum = target + 2 := by rw [← hB's, hbg_eq2, hB'_sum_eq]; clear * -; omega
          have hB'_sum_gt : f - k0 + 1 ≤ target := by
            have h1 := multiset_sum_ge_mul_card_comm (m := B'.erase 2) (fun x hx => hB'_pos x (Multiset.mem_of_mem_erase hx))
            have h2 : B'.sum = 2 + (B'.erase 2).sum := by rw [← Multiset.sum_cons, Multiset.cons_erase h2B']
            have h3 : (B'.erase 2).card = f - k0 - 1 := by rw [Multiset.card_erase_of_mem h2B', hB'_eq_m, Nat.pred_eq_sub_one]
            rw [one_mul, h3] at h1; clear * - h1 h2 hB'_sum_eq hk0_lt; omega
          have hp6 : 6 ≤ p := by
            dsimp only [f] at hB'_sum_gt; dsimp only [target] at htarget hB'_sum_gt
            have := Nat.mul_le_mul_left (k0 + 1) hhx2; clear * - this hhu1 htarget hB'_sum_gt hp4; omega
          set k := (p + hx - 2) / hx
          have hk_ge : k0 + 2 ≤ k := by
            dsimp only [k]
            have h1 : (k0 + 2) * hx ≤ p + hx - 2 := by
              dsimp only [target] at htarget
              have : (k0 + 1) * hx + hx = (k0 + 2) * hx := by ring
              clear * - this htarget hhu1; omega
            exact (Nat.le_div_iff_mul_le (by clear * - hhx2; omega)).mpr h1
          have hk_lo : p - 1 ≤ k * hx := by
            have := Nat.lt_div_mul_add (a := p + hx - 2) (b := hx) (by clear * - hhx2; omega)
            dsimp only [k]; clear * - this hp4; omega
          have hk_hi : k * hx ≤ p - 2 + hx := by
            have h1 : k * hx ≤ p + hx - 2 := Nat.div_mul_le_self (p + hx - 2) hx
            clear * - h1 hp4; omega
          have h2k_le : 2 * k ≤ p := by
            have h1 : 2 * (k - 1) ≤ (k - 1) * hx := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hhx2
            have h2 : (k - 1) * hx + hx = k * hx := by rw [← Nat.add_one_mul, Nat.sub_add_cancel (by clear * - hk_ge; omega)]
            clear * - h1 h2 hk_hi hp4; omega
          set b1 := p - 1 - k
          have hb1_le : b1 ≤ B'.card := by rw [hB'_eq_m]; dsimp only [b1, f]; clear * - hk_ge hp4; omega
          have hb1_ge1 : 1 ≤ b1 := by dsimp only [b1]; clear * - h2k_le hp4; omega
          have hA_ge_p2 : p - 2 ≤ A.card := by
            have hBc_eq : B.card = f - k0 + 1 := by clear * - hB'c hB'_eq_m hB_card; omega
            dsimp only [f] at hBc_eq; clear * - hAB_card hBc_eq hpq hp4; omega
          rcases multiset_split_minSum B' b1 hb1_le with ⟨B1, B2', hB'sp, hB1c, hB1s, _, hB1_eq⟩
          have hordB := multiset_split_minSum_le hB'sp hB1_eq
          have h1B1 : 1 ∈ B1 := by
            by_contra hnm
            have h1B2 : 1 ∈ B2' := (Multiset.mem_add.mp (by rw [← hB'sp]; exact h1B')).resolve_left hnm
            rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by rw [hB1c]; exact hb1_ge1)) with ⟨b0, hb0⟩
            exact hnm ((le_antisymm (hordB b0 hb0 1 h1B2) (hB'_pos b0 (by rw [hB'sp]; exact Multiset.mem_add.mpr (Or.inl hb0)))) ▸ hb0)
          have hB1_le : B1.sum ≤ target := by
            have := congrArg Multiset.sum hB'sp; rw [Multiset.sum_add, hB'_sum_eq] at this; clear * - this; omega
          have hB1_ge : b1 ≤ B1.sum := by
            have := multiset_sum_ge_mul_card_comm (fun b hb => hB'_pos b (by rw [hB'sp]; exact Multiset.mem_add.mpr (Or.inl hb)))
            rw [one_mul, hB1c] at this; exact this
          set A1 : Multiset ℕ := Multiset.replicate k hx
          set A2 : Multiset ℕ := Multiset.replicate (A.card - k) hx
          have hA12 : A1 + A2 = A := by
            conv_rhs => rw [hA_rep]
            dsimp only [A1, A2]
            rw [← Multiset.replicate_add, Nat.add_sub_cancel' (by clear * - h2k_le hA_ge_p2 hp4; omega)]
          have hB12 : B1 + (bg ::ₘ B2') = B := by
            rw [Multiset.add_cons, ← hB'sp, hB_er]
          have hA1s : A1.sum = k * hx := by simp [A1]
          have hA_sum_eq : A.sum = A.card * hx := by (conv_lhs => rw [hA_rep]); simp
          have hhy_ge : (p - 1) * hx + 1 ≤ hy + p := by
            have h1 : (p - 2) * hx ≤ A.sum := by rw [hA_sum_eq]; exact Nat.mul_le_mul_right hx hA_ge_p2
            have h2 : (p - 2) * hx + hx = (p - 1) * hx := by
              rw [← Nat.add_one_mul, show p - 2 + 1 = p - 1 by clear * - hp4; omega]
            clear * - hsum_eq h1 h2 hB_sum_eq htarget hhu1; omega
          have hpm_ge : 2 * (p - 2) ≤ (p - 2) * hx := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hhx2
          have hpm2 : (p - 2) * hx + hx = (p - 1) * hx := by
            rw [← Nat.add_one_mul, show p - 2 + 1 = p - 1 by clear * - hp4; omega]
          set v1 := 1 + 2 * (A1.sum - B1.sum)
          have hA1_gt_B1 : B1.sum < A1.sum := by rw [hA1s]; clear * - hB1_le htarget hk_lo; omega
          have hv1_lt : v1 < 2 * hy + 1 := by
            dsimp only [v1, b1] at hB1_ge ⊢; rw [hA1s]
            clear * - hk_hi hB1_ge hhy_ge hpm_ge hpm2 h2k_le hp6; omega
          have hbal1 : 1 + 2 * A1.sum = v1 + 2 * B1.sum := by dsimp only [v1]; clear * - hA1_gt_B1; omega
          refine h3_s1_m1_u2_driver (A1 := A1) (A2 := A2) (B1 := B1) (B2 := bg ::ₘ B2')
            hd_eq hp4 (by clear * - hhx2; omega) (by clear * - hhy2; omega) ⟨hx + hy, by ring⟩
            ⟨hu, rfl⟩ (by clear * - hhu1; omega) hX_sum hY_sum hXY_pq hX_eq hY_eq
            hA12 hB12 hA_pos hB_pos
            (by simp only [A1, Multiset.card_replicate, hB1c]; dsimp only [b1]; clear * - h2k_le hp4; omega)
            le_rfl (by clear * - hhx2; omega) (by dsimp only [v1]; clear * -; omega) hv1_lt hbal1 ?_
          refine edgeAt_of_r_scaled_exact le_rfl le_rfl (by dsimp only [v1]; clear * -; omega)
            (by dsimp only [v1]; clear * - hA1_gt_B1; omega)
            (Multiset.card_pos.mp (by simp [A1]; clear * - hk_ge; omega))
            (Multiset.card_pos.mp (by rw [hB1c]; exact hb1_ge1))
            (fun a ha => by rw [Multiset.mem_replicate] at ha; rw [ha.2]; clear * - hhx2; omega)
            (fun b hb => hB'_pos b (by rw [hB'sp]; exact Multiset.mem_add.mpr (Or.inl hb)))
            (by rw [hmap_sum]) (by rw [hmap_sum]; exact hbal1.symm) ?_
          intro g _ _ hgmem
          have hg1 : g = 1 := Nat.dvd_one.mp (hgmem 1 (Multiset.mem_add.mpr (Or.inr h1B1)))
          rw [hg1, one_mul, hA1s, hB1c]; simp only [A1, Multiset.card_replicate]
          refine le_trans ?_ (le_max_left _ _); dsimp only [b1]; clear * - hk_lo h2k_le hp4; omega
        · -- Case 3: `2 ∉ B'` ⇒ `B = 2 ::ₘ 1^{b - 1}`, `target = f - k0`!
          have hB'_rep : B' = Multiset.replicate (B.card - 1) 1 := by
            rw [← hB'c]; exact Multiset.eq_replicate.mpr ⟨rfl, fun b hb => (hB'12 b hb).resolve_right (fun h => h2B' (h ▸ hb))⟩
          have hB_rep : B = 2 ::ₘ Multiset.replicate (B.card - 1) 1 := by
            conv_lhs => rw [← hB_er, hbg_eq2, hB'_rep]
          have hX_rep : X = (2 * hx) ::ₘ (2 * hu + 1) ::ₘ Multiset.replicate A.card (2 * hx) := by
            rw [hX_eq]; conv_lhs => rw [hA_rep]
            rw [Multiset.map_replicate]
          have hY_rep : Y = (2 * hy + 1) ::ₘ 4 ::ₘ Multiset.replicate (B.card - 1) 2 := by
            rw [hY_eq]; conv_lhs => rw [hB_rep]
            rw [Multiset.map_cons, Multiset.map_replicate]
          have htarget_eq : target = f - k0 := by
            have hLB'_1 : LB_l = List.replicate (B.card - 1) 1 := by
              have h1 : (LB_l : Multiset ℕ) = (List.replicate (B.card - 1) 1 : Multiset ℕ) := by
                rw [hLB'_coe, hB'_rep, Multiset.coe_replicate]
              have hperm := Multiset.coe_eq_coe.mp h1
              exact List.eq_replicate_iff.mpr ⟨by rw [hperm.length_eq, List.length_replicate],
                fun x hx' => List.eq_of_mem_replicate (hperm.mem_iff.mp hx')⟩
            rw [hLB'_1] at hminB'_eq
            simp [minSum, List.take_replicate, show f - k0 ≤ B.card - 1 by rw [hB'c] at hk0_lo; clear * - hk0_lo; omega] at hminB'_eq
            exact hminB'_eq.symm
          have hhx_le_p3 : hx + hu ≤ p - 2 := by
            have h1 : hx ≤ (k0 + 1) * hx := Nat.le_mul_of_pos_left hx (Nat.succ_pos k0)
            dsimp only [target, f] at htarget_eq; clear * - h1 htarget_eq; omega
          have hp5 : 5 ≤ p := by clear * - hhx_le_p3 hhx2 hhu1; omega
          have hA_sum_eq : A.sum = A.card * hx := by (conv_lhs => rw [hA_rep]); simp
          have hB_sum_eq : B.sum = B.card + 1 := by (conv_lhs => rw [hB_rep]); simp; clear * - hB_card; omega
          by_cases hb_ge1 : p + hx - 1 ≤ B.card
          · -- Mode 1 (`k0p = ⌈p / hx⌉`): `p ≤ k0p * hx ≤ B.card`!
            set k0p := (p + hx - 1) / hx
            have hk0p_lo : p ≤ k0p * hx := by
              have := Nat.lt_div_mul_add (a := p + hx - 1) (b := hx) (by clear * - hhx2; omega)
              dsimp only [k0p]; clear * - this; omega
            have hk0p_hi : k0p * hx ≤ p + hx - 1 := Nat.div_mul_le_self (p + hx - 1) hx
            have hk0p_2 : 2 ≤ k0p := by
              dsimp only [k0p]
              have h1 : 2 * hx ≤ p + hx - 1 := by clear * - hhx_le_p3 hhu1; omega
              exact (Nat.le_div_iff_mul_le (by clear * - hhx2; omega)).mpr h1
            have hk0p_p : k0p ≤ p := by
              have h1 : 2 * k0p ≤ k0p * hx := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hhx2
              clear * - h1 hk0p_hi hhx_le_p3 hhu1; omega
            have hk0p_a : k0p ≤ A.card + 1 := by
              by_contra hgt
              have hle : A.card + 1 ≤ k0p - 1 := by clear * - hgt; omega
              have h1 : (A.card + 1) * hx ≤ (k0p - 1) * hx := Nat.mul_le_mul_right hx hle
              have h2 : (k0p - 1) * hx + hx = k0p * hx := by rw [← Nat.add_one_mul, Nat.sub_add_cancel (by clear * - hk0p_2; omega)]
              have h3 : (A.card + 1) * hx = hx + A.sum := by rw [hA_sum_eq, Nat.add_one_mul]; ring
              clear * - h1 h2 h3 hk0p_hi hsum_eq hB_sum_eq hb_ge1 hhy2 hhu_lt; omega
            exact h3_s1_pA_fam4_1mt hd_eq hp4 hhx2 hhy2 hhu1 hX_sum hY_sum hXY_pq
              hX_rep hY_rep hk0p_2 hk0p_a hk0p_p (Or.inl ⟨hk0p_lo, le_trans hk0p_hi hb_ge1⟩)
          · by_cases hb_eq2 : B.card = p + hx - 2
            · -- Mode 2 (`k0q = ⌈(p + 1) / hx⌉`): `p + 1 ≤ k0q * hx ≤ B.card + 2`!
              set k0q := (p + hx) / hx
              have hk0q_lo : p + 1 ≤ k0q * hx := by
                have := Nat.lt_div_mul_add (a := p + hx) (b := hx) (by clear * - hhx2; omega)
                dsimp only [k0q]; clear * - this; omega
              have hk0q_hi : k0q * hx ≤ p + hx := Nat.div_mul_le_self (p + hx) hx
              have hk0q_2 : 2 ≤ k0q := by
                dsimp only [k0q]
                have h1 : 2 * hx ≤ p + hx := by clear * - hhx_le_p3 hhu1; omega
                exact (Nat.le_div_iff_mul_le (by clear * - hhx2; omega)).mpr h1
              have hk0q_p : k0q ≤ p := by
                have h1 : 2 * k0q ≤ k0q * hx := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hhx2
                clear * - h1 hk0q_hi hhx_le_p3 hhu1 hp5; omega
              have hk0q_a : k0q ≤ A.card + 1 := by
                by_contra hgt
                have hle : A.card + 1 ≤ k0q - 1 := by clear * - hgt; omega
                have h1 : (A.card + 1) * hx ≤ (k0q - 1) * hx := Nat.mul_le_mul_right hx hle
                have h2 : (k0q - 1) * hx + hx = k0q * hx := by rw [← Nat.add_one_mul, Nat.sub_add_cancel (by clear * - hk0q_2; omega)]
                have h3 : (A.card + 1) * hx = hx + A.sum := by rw [hA_sum_eq, Nat.add_one_mul]; ring
                clear * - h1 h2 h3 hk0q_hi hsum_eq hB_sum_eq hb_eq2 hhy2 hhu_lt; omega
              exact h3_s1_pA_fam4_1mt hd_eq hp4 hhx2 hhy2 hhu1 hX_sum hY_sum hXY_pq
                hX_rep hY_rep hk0q_2 hk0q_a hk0q_p (Or.inr ⟨hk0q_lo, by clear * - hk0q_hi hb_eq2; omega⟩)
            · -- Case 3c (`B.card ≤ p + hx - 3`): `M1_u2` with `k = ⌈(p - 1) / hx⌉`, `B1 = 1^{p - 1 - k}`!
              have hb_small : B.card ≤ p + hx - 3 := by clear * - hb_ge1 hb_eq2; omega
              set k := (p + hx - 2) / hx
              have hk_ge : k0 + 2 ≤ k := by
                dsimp only [k]
                have h1 : (k0 + 2) * hx ≤ p + hx - 2 := by
                  dsimp only [target] at htarget
                  have : (k0 + 1) * hx + hx = (k0 + 2) * hx := by ring
                  clear * - this htarget hhu1; omega
                exact (Nat.le_div_iff_mul_le (by clear * - hhx2; omega)).mpr h1
              have hk_lo : p - 1 ≤ k * hx := by
                have := Nat.lt_div_mul_add (a := p + hx - 2) (b := hx) (by clear * - hhx2; omega)
                dsimp only [k]; clear * - this hp4; omega
              have hk_hi : k * hx ≤ p - 2 + hx := by
                have h1 : k * hx ≤ p + hx - 2 := Nat.div_mul_le_self (p + hx - 2) hx
                clear * - h1 hp4; omega
              have h2k_le : 2 * k ≤ p := by
                have h1 : 2 * (k - 1) ≤ (k - 1) * hx := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hhx2
                have h2 : (k - 1) * hx + hx = k * hx := by rw [← Nat.add_one_mul, Nat.sub_add_cancel (by clear * - hk_ge; omega)]
                clear * - h1 h2 hk_hi hp4; omega
              set b1 := p - 1 - k
              have hb1_ge1 : 1 ≤ b1 := by dsimp only [b1]; clear * - h2k_le hp4; omega
              have hb1_le_c1 : b1 ≤ B.card - 1 := by
                rw [hB'c] at hk0_lo; dsimp only [b1, f] at hk0_lo ⊢; clear * - hk0_lo hk_ge hp4; omega
              have hA_ge_phx : p - hx ≤ A.card := by clear * - hAB_card hpq hb_small hhx_le_p3 hp5; omega
              have hk_le_A : k ≤ A.card := by
                by_cases hhx3 : 3 ≤ hx
                · have h1 : (k - 1) * hx ≤ p - 2 := by
                    have h2 : (k - 1) * hx + hx = k * hx := by rw [← Nat.add_one_mul, Nat.sub_add_cancel (by clear * - hk_ge; omega)]
                    clear * - h2 hk_hi hp4; omega
                  have h2 : p - 1 ≤ (p - hx) * hx := by
                    have hpz : (hx : ℤ) + 3 ≤ (p : ℤ) := by clear * - hhx_le_p3 hhu1; omega
                    have hxz : (3 : ℤ) ≤ (hx : ℤ) := by exact_mod_cast hhx3
                    have hz : ((p : ℤ) - 1) ≤ ((p : ℤ) - (hx : ℤ)) * (hx : ℤ) := by nlinarith only [hpz, hxz]
                    have hphx : hx ≤ p := by clear * - hhx_le_p3 hhu1; omega
                    have : ((p - 1 : ℕ) : ℤ) ≤ (((p - hx) * hx : ℕ) : ℤ) := by
                      push_cast [Nat.cast_sub (show 1 ≤ p by clear * - hp4; omega), Nat.cast_sub hphx]; exact hz
                    exact Nat.cast_le.mp this
                  have h3 : (k - 1) * hx < (p - hx) * hx := by clear * - h1 h2 hp4; omega
                  have h4 : k - 1 < p - hx := (Nat.mul_lt_mul_right (by clear * - hhx3; omega)).mp h3
                  clear * - h4 hA_ge_phx; omega
                · have hhx_eq2 : hx = 2 := by clear * - hhx2 hhx3; omega
                  clear * - h2k_le hA_ge_phx hhx_eq2 hp4; omega
              set A1 : Multiset ℕ := Multiset.replicate k hx
              set A2 : Multiset ℕ := Multiset.replicate (A.card - k) hx
              have hA12 : A1 + A2 = A := by
                conv_rhs => rw [hA_rep]
                dsimp only [A1, A2]
                rw [← Multiset.replicate_add, Nat.add_sub_cancel' hk_le_A]
              set B1 : Multiset ℕ := Multiset.replicate b1 1
              set B2 : Multiset ℕ := 2 ::ₘ Multiset.replicate (B.card - 1 - b1) 1
              have hB12 : B1 + B2 = B := by
                conv_rhs => rw [hB_rep]
                dsimp only [B1, B2]
                rw [Multiset.add_cons, ← Multiset.replicate_add, Nat.add_sub_cancel' hb1_le_c1]
              have hA1s : A1.sum = k * hx := by simp [A1]
              have hB1s : B1.sum = b1 := by simp [B1]
              have hA1_gt_B1 : B1.sum < A1.sum := by
                rw [hA1s, hB1s]; dsimp only [b1]; clear * - hk_lo hk_ge hp4; omega
              set v1 := 1 + 2 * (A1.sum - B1.sum)
              have hv1_lt : v1 < 2 * hy + 1 := by
                dsimp only [v1]; rw [hA1s, hB1s]
                by_cases hhx3 : 3 ≤ hx
                · have hphx : hx ≤ p := by clear * - hhx_le_p3 hhu1; omega
                  have hhy_z : ((p : ℤ) - (hx : ℤ) + 1) * (hx : ℤ) + 1 - ((p : ℤ) + (hx : ℤ) - 2) ≤ (hy : ℤ) := by
                    have hAs : (p - hx) * hx ≤ A.sum := by rw [hA_sum_eq]; exact Nat.mul_le_mul_right hx hA_ge_phx
                    have hAs_z : ((p : ℤ) - (hx : ℤ)) * (hx : ℤ) ≤ (A.sum : ℤ) := by
                      have hcast : (((p - hx) * hx : ℕ) : ℤ) ≤ (A.sum : ℤ) := Nat.cast_le.mpr hAs
                      rw [Nat.cast_mul, Nat.cast_sub hphx] at hcast; exact hcast
                    have hsum_z : (hx : ℤ) + (hu : ℤ) + (A.sum : ℤ) = (hy : ℤ) + (B.card : ℤ) + 1 := by
                      clear * - hsum_eq hB_sum_eq; omega
                    have hb_z : (B.card : ℤ) ≤ (p : ℤ) + (hx : ℤ) - 3 := by clear * - hb_small hp5; omega
                    have hhu_z : (1 : ℤ) ≤ (hu : ℤ) := by exact_mod_cast hhu1
                    linarith only [hAs_z, hsum_z, hb_z, hhu_z]
                  have hkh_z : (k : ℤ) * (hx : ℤ) - (b1 : ℤ) ≤ (hx : ℤ) + (k : ℤ) - 1 := by
                    dsimp only [b1]; clear * - hk_hi h2k_le hp4; omega
                  have h2k_z : 2 * (k : ℤ) ≤ (p : ℤ) := by exact_mod_cast h2k_le
                  have hpx_z : (hx : ℤ) + 3 ≤ (p : ℤ) := by clear * - hhx_le_p3 hhu1; omega
                  have hxz : (3 : ℤ) ≤ (hx : ℤ) := by exact_mod_cast hhx3
                  have hgoal_z : (k : ℤ) * (hx : ℤ) - (b1 : ℤ) + 1 ≤ (hy : ℤ) := by
                    nlinarith only [hhy_z, hkh_z, h2k_z, hpx_z, hxz]
                  clear * - hgoal_z hA1_gt_B1 hA1s hB1s; omega
                · have hhx_eq2 : hx = 2 := by clear * - hhx2 hhx3; omega
                  have hhu_eq1 : hu = 1 := by clear * - hhu1 hhu_lt hhx_eq2; omega
                  rw [hhx_eq2] at hA_sum_eq hb_small hk_hi ⊢
                  dsimp only [b1] at h2k_le ⊢
                  by_cases hp6 : 6 ≤ p
                  · clear * - hsum_eq hA_sum_eq hB_sum_eq hAB_card hpq hb_small hhx_eq2 hhu_eq1 h2k_le hk_hi hp6; omega
                  · have hp_eq5 : p = 5 := by clear * - hp5 hp6; omega
                    have hb_eq4 : B.card = 4 := by
                      rw [hB'c] at hk0_lo; dsimp only [f] at hk0_lo
                      dsimp only [target, f] at htarget_eq; rw [hhx_eq2, hhu_eq1] at htarget_eq
                      clear * - hk0_lo htarget_eq hb_small hp_eq5 hB_card; omega
                    have hA_ge3 : 3 ≤ A.card := by clear * - hAB_card hpq hp_eq5 hb_eq4; omega
                    clear * - hsum_eq hA_sum_eq hB_sum_eq hb_eq4 hA_ge3 hhx_eq2 hhu_eq1 h2k_le hk_hi hp_eq5; omega
              have hbal1 : 1 + 2 * A1.sum = v1 + 2 * B1.sum := by dsimp only [v1]; clear * - hA1_gt_B1; omega
              refine h3_s1_m1_u2_driver (A1 := A1) (A2 := A2) (B1 := B1) (B2 := B2)
                hd_eq hp4 (by clear * - hhx2; omega) (by clear * - hhy2; omega) ⟨hx + hy, by ring⟩
                ⟨hu, rfl⟩ (by clear * - hhu1; omega) hX_sum hY_sum hXY_pq hX_eq hY_eq
                hA12 hB12 hA_pos hB_pos
                (by simp only [A1, B1, Multiset.card_replicate]; dsimp only [b1]; clear * - h2k_le hp4; omega)
                le_rfl (by clear * - hhx2; omega) (by dsimp only [v1]; clear * -; omega) hv1_lt hbal1 ?_
              refine edgeAt_of_r_scaled_exact le_rfl le_rfl (by dsimp only [v1]; clear * -; omega)
                (by dsimp only [v1]; clear * - hA1_gt_B1; omega)
                (Multiset.card_pos.mp (by simp [A1]; clear * - hk_ge; omega))
                (Multiset.card_pos.mp (by simp [B1]; clear * - hb1_ge1; omega))
                (fun a ha => by rw [Multiset.mem_replicate] at ha; rw [ha.2]; clear * - hhx2; omega)
                (fun b hb => by rw [Multiset.mem_replicate] at hb; rw [hb.2])
                (by rw [hmap_sum]) (by rw [hmap_sum]; exact hbal1.symm) ?_
              intro g _ _ hgmem
              have hg1 : g = 1 := Nat.dvd_one.mp (hgmem 1 (Multiset.mem_add.mpr (Or.inr
                (Multiset.mem_replicate.mpr ⟨by clear * - hb1_ge1; omega, rfl⟩))))
              rw [hg1, one_mul, hA1s]; simp only [A1, B1, Multiset.card_replicate]
              refine le_trans ?_ (le_max_left _ _); dsimp only [b1]; clear * - hk_lo h2k_le hp4; omega

private lemma proof_H2 :
    root_H2 := by
  intro d p q s hx hy hu X Y A B_sc hd_eq hp4 hpq hhx2 hhy2 hhu1 hhu_lt
    hA_card hB_card hX_sum hY_sum hXY_pq hX_eq hY_eq hA_pos hA_le_hx hB_pos hB_le_hy h1mem hBge2
  exact h3_s1_parityA_ge2 hd_eq hp4 hpq hhx2 hhy2 hhu1 hhu_lt hA_card hB_card
    hX_sum hY_sum hXY_pq hX_eq hY_eq hA_pos hA_le_hx hB_pos hB_le_hy h1mem hBge2

private lemma root_main :
    root_H1 → root_H2 →
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2 d p q s w v B C _hd10 hp4 hpq _hs2 hpqs hB hC hB4 hC4 hBC_pq
    _hB6 _hC6 _hs8 _hsb hB2 hC2 hwB hBmax hvC hCmax hv4 hvw _hm1 h2in hodd1
  have hw4 : 4 ≤ w := le_trans hv4 hvw
  have hsum_odd : ((B.erase w).filter Odd).card + ((C.erase v).filter Odd).card = 1 := by
    rw [← Multiset.card_add, ← Multiset.filter_add]; exact hodd1
  rcases Nat.eq_zero_or_pos ((B.erase w).filter Odd).card with hB0 | hBpos
  · have hC1 : ((C.erase v).filter Odd).card = 1 := by omega
    exact realizable_swap_bc (oriented_reduce h1 h2 hpqs hp4 hpq hC hB hC4 hB4 (by omega)
      hC2 hB2 hvC hCmax hv4 hwB hBmax hw4 h2in.symm hC1 hB0)
  · have hB1 : ((B.erase w).filter Odd).card = 1 := by omega
    have hC0 : ((C.erase v).filter Odd).card = 0 := by omega
    exact oriented_reduce h1 h2 hpqs hp4 hpq hB hC hB4 hC4 hBC_pq
      hB2 hC2 hwB hBmax hw4 hvC hCmax hv4 h2in hB1 hC0

private lemma solution_impl : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 :=
  root_main proof_H1 proof_H2

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 :=
  OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2.solution_impl
