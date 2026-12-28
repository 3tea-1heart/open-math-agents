import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1

-- Direct proof of H3.R1.H4 (Stratum 2: c2 = 1, 3 <= M2.gcd odd, all 5 leaves combined)
-- Credit: @pokemonlover1234
--
-- Combines n1 = 0, p <= n1, and all 3 subcases of 1 <= n1 <= p - 1 into a single self-contained proof.

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4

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
  ∀ (d p q s mx my r : ℕ) (X Y A B_sc : Multiset ℕ),
    p + q + s = d → 4 ≤ p → p ≤ q → 3 ≤ r → Odd r → 3 ≤ mx → 3 ≤ my →
    X.sum = d → Y.sum = d → X.card + Y.card = p + q →
    X = mx ::ₘ 2 ::ₘ A.map (r * ·) → Y = my ::ₘ B_sc.map (r * ·) →
    2 ≤ A.card → 3 ≤ B_sc.card →
    (∀ a ∈ A, 2 ≤ a) → (∀ b ∈ B_sc, 2 ≤ b) →
    (∀ a ∈ A, r * a ≤ mx) → (∀ b ∈ B_sc, r * b ≤ my) →
    (A + B_sc).gcd = 1 →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = X ∧ fullCycleType z = Y ∧
      x * y * z = 1 ∧ Transitive x y z

private def root_H2 : Prop :=
  ∀ (d p q s mx my r : ℕ) (X Y A B_sc : Multiset ℕ),
    p + q + s = d → 4 ≤ p → p ≤ q → 3 ≤ r → Odd r → 3 ≤ mx → 3 ≤ my →
    X.sum = d → Y.sum = d → X.card + Y.card = p + q →
    X = mx ::ₘ 2 ::ₘ A.map (r * ·) → Y = my ::ₘ B_sc.map (r * ·) →
    2 ≤ A.card → 3 ≤ B_sc.card →
    (∀ a ∈ A, 1 ≤ a) → (∀ b ∈ B_sc, 1 ≤ b) →
    (∀ a ∈ A, r * a ≤ mx) → (∀ b ∈ B_sc, r * b ≤ my) →
    p ≤ A.count 1 + B_sc.count 1 →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = X ∧ fullCycleType z = Y ∧
      x * y * z = 1 ∧ Transitive x y z

private def root_H3 : Prop :=
  ∀ (d p q s mx my r : ℕ) (X Y A B_sc : Multiset ℕ),
    p + q + s = d → 4 ≤ p → p ≤ q → 3 ≤ r → Odd r → 3 ≤ mx → 3 ≤ my →
    X.sum = d → Y.sum = d → X.card + Y.card = p + q →
    X = mx ::ₘ 2 ::ₘ A.map (r * ·) → Y = my ::ₘ B_sc.map (r * ·) →
    2 ≤ A.card → 3 ≤ B_sc.card →
    (∀ a ∈ A, 1 ≤ a) → (∀ b ∈ B_sc, 1 ≤ b) →
    (∀ a ∈ A, r * a ≤ mx) → (∀ b ∈ B_sc, r * b ≤ my) →
    1 ≤ A.count 1 + B_sc.count 1 → A.count 1 + B_sc.count 1 ≤ p - 1 →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = X ∧ fullCycleType z = Y ∧
      x * y * z = 1 ∧ Transitive x y z

private lemma norm_reduce (h1 : root_H1) (h2 : root_H2) (h3 : root_H3) {d p q s mx my : ℕ} {X Y : Multiset ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hX_sum : X.sum = d) (hY_sum : Y.sum = d)
    (hX_card4 : 4 ≤ X.card) (hY_card4 : 4 ≤ Y.card)
    (hXY_pq : X.card + Y.card = p + q)
    (hX_ge2 : ∀ x ∈ X, 2 ≤ x) (hY_ge2 : ∀ y ∈ Y, 2 ≤ y)
    (hmx_mem : mx ∈ X) (hX_le : ∀ x ∈ X, x ≤ mx)
    (hmy_mem : my ∈ Y) (hY_le : ∀ y ∈ Y, y ≤ my)
    (hmx3 : 3 ≤ mx) (hmy3 : 3 ≤ my)
    (h2_X : 2 ∈ X.erase mx)
    (hr3 : 3 ≤ (((X.erase mx) + (Y.erase my)).erase 2).gcd)
    (hr_odd : Odd (((X.erase mx) + (Y.erase my)).erase 2).gcd) :
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = X ∧ fullCycleType z = Y ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set r := (((X.erase mx) + (Y.erase my)).erase 2).gcd
  set Xp := (X.erase mx).erase 2
  set Yp := Y.erase my
  have hM2_eq : ((X.erase mx) + (Y.erase my)).erase 2 = Xp + Yp := Multiset.erase_add_left_pos _ h2_X
  have hr_dvd_X : ∀ x ∈ Xp, r ∣ x := fun x hx =>
    Multiset.gcd_dvd (by rw [hM2_eq]; exact Multiset.mem_add.mpr (Or.inl hx))
  have hr_dvd_Y : ∀ y ∈ Yp, r ∣ y := fun y hy =>
    Multiset.gcd_dvd (by rw [hM2_eq]; exact Multiset.mem_add.mpr (Or.inr hy))
  set A := Xp.map (· / r)
  set B_sc := Yp.map (· / r)
  have hXp_map : A.map (r * ·) = Xp := by
    rw [Multiset.map_map]; conv_rhs => rw [← Multiset.map_id' Xp]
    exact Multiset.map_congr rfl fun x hx => Nat.mul_div_cancel' (hr_dvd_X x hx)
  have hYp_map : B_sc.map (r * ·) = Yp := by
    rw [Multiset.map_map]; conv_rhs => rw [← Multiset.map_id' Yp]
    exact Multiset.map_congr rfl fun y hy => Nat.mul_div_cancel' (hr_dvd_Y y hy)
  have hX_eq : X = mx ::ₘ 2 ::ₘ A.map (r * ·) := by
    rw [hXp_map, Multiset.cons_erase h2_X, Multiset.cons_erase hmx_mem]
  have hY_eq : Y = my ::ₘ B_sc.map (r * ·) := by rw [hYp_map, Multiset.cons_erase hmy_mem]
  have hA_card : 2 ≤ A.card := by
    rw [Multiset.card_map, Multiset.card_erase_of_mem h2_X, Nat.pred_eq_sub_one,
      Multiset.card_erase_of_mem hmx_mem, Nat.pred_eq_sub_one]; omega
  have hB_card : 3 ≤ B_sc.card := by
    rw [Multiset.card_map, Multiset.card_erase_of_mem hmy_mem, Nat.pred_eq_sub_one]; omega
  have hA_pos : ∀ a ∈ A, 1 ≤ a := fun a ha => by
    rcases Multiset.mem_map.mp ha with ⟨x, hx, rfl⟩
    have hx2 : 2 ≤ x := hX_ge2 x (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hx))
    have hmul : r * (x / r) = x := Nat.mul_div_cancel' (hr_dvd_X x hx)
    by_contra h0; push Not at h0
    have hzero : x / r = 0 := Nat.lt_one_iff.mp h0
    rw [hzero, mul_zero] at hmul; omega
  have hB_pos : ∀ b ∈ B_sc, 1 ≤ b := fun b hb => by
    rcases Multiset.mem_map.mp hb with ⟨y, hy, rfl⟩
    have hy2 : 2 ≤ y := hY_ge2 y (Multiset.mem_of_mem_erase hy)
    have hmul : r * (y / r) = y := Nat.mul_div_cancel' (hr_dvd_Y y hy)
    by_contra h0; push Not at h0
    have hzero : y / r = 0 := Nat.lt_one_iff.mp h0
    rw [hzero, mul_zero] at hmul; omega
  have hA_le_mx : ∀ a ∈ A, r * a ≤ mx := fun a ha => by
    rcases Multiset.mem_map.mp ha with ⟨x, hx, rfl⟩
    rw [Nat.mul_div_cancel' (hr_dvd_X x hx)]
    exact hX_le x (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hx))
  have hB_le_my : ∀ b ∈ B_sc, r * b ≤ my := fun b hb => by
    rcases Multiset.mem_map.mp hb with ⟨y, hy, rfl⟩
    rw [Nat.mul_div_cancel' (hr_dvd_Y y hy)]
    exact hY_le y (Multiset.mem_of_mem_erase hy)
  have hAB_gcd : (A + B_sc).gcd = 1 := by
    refine Nat.dvd_one.mp ?_
    set g := (A + B_sc).gcd
    have hrg_dvd : r * g ∣ r := by
      change r * g ∣ (((X.erase mx) + (Y.erase my)).erase 2).gcd
      rw [hM2_eq, Multiset.dvd_gcd]
      intro z hz
      rcases Multiset.mem_add.mp hz with hzX | hzY
      · have hgz : g ∣ z / r := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_map.mpr ⟨z, hzX, rfl⟩)))
        have hmul := Nat.mul_dvd_mul_left r hgz
        rwa [Nat.mul_div_cancel' (hr_dvd_X z hzX)] at hmul
      · have hgz : g ∣ z / r := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_map.mpr ⟨z, hzY, rfl⟩)))
        have hmul := Nat.mul_dvd_mul_left r hgz
        rwa [Nat.mul_div_cancel' (hr_dvd_Y z hzY)] at hmul
    exact (mul_dvd_mul_iff_left (by omega : r ≠ 0)).mp (by simpa using hrg_dvd)
  by_cases hn0 : A.count 1 + B_sc.count 1 = 0
  · have hA_ge2 : ∀ a ∈ A, 2 ≤ a := fun a ha => by
      have h1' := hA_pos a ha
      have hne1 : a ≠ 1 := fun h => by subst h; have := Multiset.count_pos.mpr ha; omega
      omega
    have hB_ge2 : ∀ b ∈ B_sc, 2 ≤ b := fun b hb => by
      have h1' := hB_pos b hb
      have hne1 : b ≠ 1 := fun h => by subst h; have := Multiset.count_pos.mpr hb; omega
      omega
    exact h1 d p q s mx my r X Y A B_sc hd_eq hp4 hpq hr3 hr_odd hmx3 hmy3
      hX_sum hY_sum hXY_pq hX_eq hY_eq hA_card hB_card hA_ge2 hB_ge2 hA_le_mx hB_le_my hAB_gcd
  · by_cases hle : A.count 1 + B_sc.count 1 ≤ p - 1
    · exact h3 d p q s mx my r X Y A B_sc hd_eq hp4 hpq hr3 hr_odd hmx3 hmy3
        hX_sum hY_sum hXY_pq hX_eq hY_eq hA_card hB_card hA_pos hB_pos hA_le_mx hB_le_my (by omega) hle
    · exact h2 d p q s mx my r X Y A B_sc hd_eq hp4 hpq hr3 hr_odd hmx3 hmy3
        hX_sum hY_sum hXY_pq hX_eq hY_eq hA_card hB_card hA_pos hB_pos hA_le_mx hB_le_my (by omega)

private def sub_H3_H1 : Prop :=
  ∀ (d p q s mx my r : ℕ) (X Y A B_sc A1r A1f A2r A2f B1r B1f B2r B2f : Multiset ℕ),
    p + q + s = d → 4 ≤ p → p ≤ q → 3 ≤ r → Odd r → 3 ≤ mx → 3 ≤ my →
    X.sum = d → Y.sum = d → X.card + Y.card = p + q →
    X = mx ::ₘ 2 ::ₘ A.map (r * ·) → Y = my ::ₘ B_sc.map (r * ·) →
    2 ≤ A.card → 3 ≤ B_sc.card →
    (∀ a ∈ A, 1 ≤ a) → (∀ b ∈ B_sc, 1 ≤ b) →
    (∀ a ∈ A, r * a ≤ mx) → (∀ b ∈ B_sc, r * b ≤ my) →
    (A1r + A1f) + (A2r + A2f) = A → (B1r + B1f) + (B2r + B2f) = B_sc →
    (∀ x ∈ A1r, x = 1) → (∀ y ∈ B1r, y = 1) → A2r + B2r = {1} →
    (∀ x ∈ A1f, 2 ≤ x) → (∀ x ∈ A2f, 2 ≤ x) →
    (∀ y ∈ B1f, 2 ≤ y) → (∀ y ∈ B2f, 2 ≤ y) →
    (A1r + A1f).card + (B1r + B1f).card = p - 2 →
    (A2r + A2f).sum = (B2r + B2f).sum →
    ¬ (∃ a_g b_g : ℕ, ∃ A_f A_r B_f B_r : Multiset ℕ,
      a_g ∈ A ∧ (∀ a ∈ A, a ≤ a_g) ∧ b_g ∈ B_sc ∧ (∀ b ∈ B_sc, b ≤ b_g) ∧
      A_f + A_r = A.erase a_g ∧ B_f + B_r = B_sc.erase b_g ∧ A_r + B_r = {1} ∧
      (if r * b_g = 3 then (1 : ℤ) else -(((r * b_g - 4) / r : ℕ) : ℤ)) ≤
        (((B_f.sort (· ≤ ·)).drop ((B_f.sort (· ≤ ·)).length - ((p - 2) - ((p - 2) - B_f.card)))).sum : ℤ) -
        (((A_f.sort (· ≤ ·)).take ((p - 2) - B_f.card)).sum : ℤ) ∧
      (((B_f.sort (· ≤ ·)).take ((p - 2) - min A_f.card (p - 2))).sum : ℤ) -
        (((A_f.sort (· ≤ ·)).drop ((A_f.sort (· ≤ ·)).length - min A_f.card (p - 2))).sum : ℤ) ≤ (a_g : ℤ)) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = X ∧ fullCycleType z = Y ∧
      x * y * z = 1 ∧ Transitive x y z

private def sub_H3_H2 : Prop :=
  ∀ (d p q s mx my r : ℕ) (X Y A B_sc : Multiset ℕ),
    p + q + s = d → 4 ≤ p → p ≤ q → 3 ≤ r → Odd r → 3 ≤ mx → 3 ≤ my →
    X.sum = d → Y.sum = d → X.card + Y.card = p + q →
    X = mx ::ₘ 2 ::ₘ A.map (r * ·) → Y = my ::ₘ B_sc.map (r * ·) →
    2 ≤ A.card → 3 ≤ B_sc.card →
    (∀ a ∈ A, 1 ≤ a) → (∀ b ∈ B_sc, 1 ≤ b) →
    (∀ a ∈ A, r * a ≤ mx) → (∀ b ∈ B_sc, r * b ≤ my) →
    (((∀ a ∈ A, a = 1) ∧ (∀ b ∈ B_sc, b = 1)) ∨
      (r = 3 ∧ (∀ a ∈ A, a = 1) ∧ ∃ bg, 2 ≤ bg ∧ ∀ b ∈ B_sc, b = bg) ∨
      (r = 3 ∧ (∃ ag, 2 ≤ ag ∧ ∀ a ∈ A, a = ag) ∧ (∀ b ∈ B_sc, b = 1)) ∨
      (∃ a_g b_g : ℕ, ∃ A_f A_r B_f B_r : Multiset ℕ,
        a_g ∈ A ∧ (∀ a ∈ A, a ≤ a_g) ∧ b_g ∈ B_sc ∧ (∀ b ∈ B_sc, b ≤ b_g) ∧
        A_f + A_r = A.erase a_g ∧ B_f + B_r = B_sc.erase b_g ∧ A_r + B_r = {1} ∧
        (if r * b_g = 3 then (1 : ℤ) else -(((r * b_g - 4) / r : ℕ) : ℤ)) ≤
          (((B_f.sort (· ≤ ·)).drop ((B_f.sort (· ≤ ·)).length - ((p - 2) - ((p - 2) - B_f.card)))).sum : ℤ) -
          (((A_f.sort (· ≤ ·)).take ((p - 2) - B_f.card)).sum : ℤ) ∧
        (((B_f.sort (· ≤ ·)).take ((p - 2) - min A_f.card (p - 2))).sum : ℤ) -
          (((A_f.sort (· ≤ ·)).drop ((A_f.sort (· ≤ ·)).length - min A_f.card (p - 2))).sum : ℤ) ≤ (a_g : ℤ))) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = X ∧ fullCycleType z = Y ∧
      x * y * z = 1 ∧ Transitive x y z

private def sub_H3_H3 : Prop :=
  ∀ (d p q s mx my r : ℕ) (X Y A B_sc : Multiset ℕ),
    p + q + s = d → 4 ≤ p → p ≤ q → 3 ≤ r → Odd r → 3 ≤ mx → 3 ≤ my →
    X.sum = d → Y.sum = d → X.card + Y.card = p + q →
    X = mx ::ₘ 2 ::ₘ A.map (r * ·) → Y = my ::ₘ B_sc.map (r * ·) →
    2 ≤ A.card → 3 ≤ B_sc.card →
    (∀ a ∈ A, 1 ≤ a) → (∀ b ∈ B_sc, 1 ≤ b) →
    (∀ a ∈ A, r * a ≤ mx) → (∀ b ∈ B_sc, r * b ≤ my) →
    1 ≤ A.count 1 + B_sc.count 1 → A.count 1 + B_sc.count 1 ≤ p - 1 →
    ¬ (∃ A1r A1f A2r A2f B1r B1f B2r B2f : Multiset ℕ,
      (A1r + A1f) + (A2r + A2f) = A ∧ (B1r + B1f) + (B2r + B2f) = B_sc ∧
      (∀ x ∈ A1r, x = 1) ∧ (∀ y ∈ B1r, y = 1) ∧ A2r + B2r = {1} ∧
      (∀ x ∈ A1f, 2 ≤ x) ∧ (∀ x ∈ A2f, 2 ≤ x) ∧ (∀ y ∈ B1f, 2 ≤ y) ∧ (∀ y ∈ B2f, 2 ≤ y) ∧
      (A1r + A1f).card + (B1r + B1f).card = p - 2 ∧ (A2r + A2f).sum = (B2r + B2f).sum) →
    ¬ ((∀ a ∈ A, a = 1) ∧ (∀ b ∈ B_sc, b = 1)) →
    ¬ (r = 3 ∧ (∀ a ∈ A, a = 1) ∧ ∃ bg, 2 ≤ bg ∧ ∀ b ∈ B_sc, b = bg) →
    ¬ (r = 3 ∧ (∃ ag, 2 ≤ ag ∧ ∀ a ∈ A, a = ag) ∧ (∀ b ∈ B_sc, b = 1)) →
    ¬ (∃ a_g b_g : ℕ, ∃ A_f A_r B_f B_r : Multiset ℕ,
      a_g ∈ A ∧ (∀ a ∈ A, a ≤ a_g) ∧ b_g ∈ B_sc ∧ (∀ b ∈ B_sc, b ≤ b_g) ∧
      A_f + A_r = A.erase a_g ∧ B_f + B_r = B_sc.erase b_g ∧ A_r + B_r = {1} ∧
      (if r * b_g = 3 then (1 : ℤ) else -(((r * b_g - 4) / r : ℕ) : ℤ)) ≤
        (((B_f.sort (· ≤ ·)).drop ((B_f.sort (· ≤ ·)).length - ((p - 2) - ((p - 2) - B_f.card)))).sum : ℤ) -
        (((A_f.sort (· ≤ ·)).take ((p - 2) - B_f.card)).sum : ℤ) ∧
      (((B_f.sort (· ≤ ·)).take ((p - 2) - min A_f.card (p - 2))).sum : ℤ) -
        (((A_f.sort (· ≤ ·)).drop ((A_f.sort (· ≤ ·)).length - min A_f.card (p - 2))).sum : ℤ) ≤ (a_g : ℤ)) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = X ∧ fullCycleType z = Y ∧
      x * y * z = 1 ∧ Transitive x y z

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

private def minSum (L : List ℕ) (k : ℕ) : ℕ := (L.take k).sum

private def maxSum (L : List ℕ) (k : ℕ) : ℕ := (L.drop (L.length - k)).sum

private lemma list_getElem_mono_of_pairwise {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    {i j : ℕ} (hij : i ≤ j) (hj : j < L.length) : L[i] ≤ L[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hsort i j (by omega) hj hlt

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

private lemma minSum_le_submultiset_sum0 {M S : Multiset ℕ} {k : ℕ}
    (hle : S ≤ M) (hcard : S.card = k) :
    minSum (M.sort (· ≤ ·)) k ≤ S.sum := by
  by_cases hk0 : k = 0
  · subst hk0; simp [minSum]
  · exact minSum_le_submultiset_sum hle hcard (by omega)

private lemma multiset_sum_ge_mul_card_comm {m : Multiset ℕ} {k : ℕ} (h : ∀ x ∈ m, k ≤ x) :
    k * m.card ≤ m.sum := by
  simpa [mul_comm] using multiset_sum_ge_mul_card h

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

private lemma card_le_sub_min_of_ge2 {d w1 v1 : ℕ} {br cr : Multiset ℕ}
    (hbr2 : ∀ x ∈ br, 2 ≤ x) (hcr2 : ∀ y ∈ cr, 2 ≤ y)
    (hbsum : w1 + br.sum = d) (hcsum : v1 + cr.sum = d) :
    br.card + cr.card ≤ d - min w1 v1 := by
  have h1 : br.card * 2 ≤ br.sum := multiset_sum_ge_mul_card hbr2
  have h2 : cr.card * 2 ≤ cr.sum := multiset_sum_ge_mul_card hcr2
  clear * - h1 h2 hbsum hcsum; omega

private lemma glue_2edge_driver {d p q s wg vg w1 w2 v1 v2 : ℕ}
    {B C B1 B2 C1 C2 : Multiset ℕ}
    (hd_eq : p + q + s = d)
    (hB_eq : B = wg ::ₘ (B1 + B2)) (hC_eq : C = vg ::ₘ (C1 + C2))
    (hw_eq : w1 + w2 = wg) (hv_eq : v1 + v2 = vg)
    (hcard1 : B1.card + C1.card + 1 = p) (hcard2 : B2.card + C2.card + 1 = q)
    (hB_sum : B.sum = d)
    (hbal1 : w1 + B1.sum = v1 + C1.sum)
    (hB1_ge2 : ∀ x ∈ B1, 2 ≤ x) (hC1_ge2 : ∀ y ∈ C1, 2 ≤ y)
    (hB2_ge2 : ∀ x ∈ B2, 2 ≤ x) (hC2_ge2 : ∀ y ∈ C2, 2 ≤ y)
    (hw1 : 1 ≤ w1) (hv1 : 1 ≤ v1) (hw2 : 1 ≤ w2) (hv2 : 1 ≤ v2)
    (ht1 : HasMultiTreeEdgeAt (w1 + B1.sum) (w1 ::ₘ B1) (v1 ::ₘ C1) w1 v1)
    (ht2 : HasMultiTreeEdgeAt (w2 + B2.sum) (w2 ::ₘ B2) (v2 ::ₘ C2) w2 v2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hd12 : (w1 + B1.sum) + (w2 + B2.sum) = d := by
    have hBs : wg + (B1.sum + B2.sum) = d := by
      simpa [hB_eq, Multiset.sum_cons, Multiset.sum_add] using hB_sum
    clear * - hBs hw_eq; omega
  have hp_le : p ≤ w1 + B1.sum := by
    have h1 := multiset_sum_ge_mul_card hB1_ge2
    have h2 := multiset_sum_ge_mul_card hC1_ge2
    clear * - h1 h2 hcard1 hbal1 hw1 hv1; omega
  have hq_le : q ≤ w2 + B2.sum := by
    have h1 := multiset_sum_ge_mul_card hB2_ge2
    have h2 := multiset_sum_ge_mul_card hC2_ge2
    have hbal2 : w2 + B2.sum = v2 + C2.sum := by
      -- Extract from ht2: fullCycleType y = w2 :: B2, z = v2 :: C2!
      rcases ht2 with ⟨_, y2, z2, _, _, _, _, hy2, hz2, _, _⟩
      have hsy := fullCycleType_sum y2
      have hsz := fullCycleType_sum z2
      rw [hy2, Multiset.sum_cons] at hsy
      rw [hz2, Multiset.sum_cons] at hsz
      clear * - hsy hsz; omega
    clear * - h1 h2 hcard2 hbal2 hw2 hv2; omega
  rcases glue_2edge_multiTree ht1 ht2 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine realizable_cast hd12 ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, hcard1, hcard2]
    have hs_eq : (w1 + B1.sum - p) + (w2 + B2.sum - q) = s := by
      clear * - hd12 hd_eq hp_le hq_le; omega
    rw [Multiset.cons_add, Multiset.add_cons, ← Multiset.replicate_add, hs_eq]
  · rw [hfy, hw_eq, ← hB_eq]
  · rw [hfz, hv_eq, ← hC_eq]

/-- Universal `w1 ≠ v1` marked-edge multi-tree whenever `2 ∈ br + cr` and every other element
    of `br + cr` is `≥ 3` (automatic in Section 5 since `M.count 2 = 1`, ZERO odd needed!). -/

private lemma edgeAt_of_unique_two {d w1 v1 : ℕ} {br cr : Multiset ℕ}
    (hw1 : 1 ≤ w1) (hv1 : 1 ≤ v1) (hne : w1 ≠ v1)
    (hbr2 : ∀ x ∈ br, 2 ≤ x) (hcr2 : ∀ y ∈ cr, 2 ≤ y)
    (hbsum : w1 + br.sum = d) (hcsum : v1 + cr.sum = d)
    (h2 : 2 ∈ br + cr) (her_ge3 : ∀ z ∈ (br + cr).erase 2, 3 ≤ z) :
    HasMultiTreeEdgeAt d (w1 ::ₘ br) (v1 ::ₘ cr) w1 v1 := by
  by_cases hB0 : br = 0
  · subst hB0; simp only [Multiset.sum_zero, add_zero] at hbsum; subst hbsum
    have hcr_ne : cr ≠ 0 := by intro hc0; subst hc0; simp at hcsum; exact hne hcsum.symm
    exact singleton_star_edgeAt hv1 hcr_ne (fun y hy => by have := hcr2 y hy; clear * - this; omega) hcsum
  · by_cases hC0 : cr = 0
    · subst hC0; simp only [Multiset.sum_zero, add_zero] at hcsum; subst hcsum
      exact edgeAt_symm (singleton_star_edgeAt hw1 hB0
        (fun x hx => by have := hbr2 x hx; clear * - this; omega) hbsum)
    · set g := (Int.natAbs ((w1 : ℤ) - (v1 : ℤ)) ::ₘ (br + cr)).gcd with hg_def
      have hg_le2 : g ≤ 2 := Nat.le_of_dvd (by decide) (Multiset.gcd_dvd (Multiset.mem_cons_of_mem h2))
      have hbound : g * (br.card + cr.card) ≤ d - min w1 v1 := by
        by_cases hg1 : g ≤ 1
        · exact le_trans (Nat.mul_le_mul_right _ hg1) (by simpa using card_le_sub_min_of_ge2 hbr2 hcr2 hbsum hcsum)
        · have hg2 : g = 2 := by clear * - hg1 hg_le2; omega
          have h2d : 2 * (d - min w1 v1) = Int.natAbs ((w1 : ℤ) - (v1 : ℤ)) + (br + cr).sum := by
            rw [Multiset.sum_add]; clear * - hbsum hcsum; omega
          have hd_diff : 2 ≤ Int.natAbs ((w1 : ℤ) - (v1 : ℤ)) := by
            have := Nat.le_of_dvd (by clear * - hne; omega)
              (show g ∣ Int.natAbs ((w1 : ℤ) - (v1 : ℤ)) from Multiset.gcd_dvd (Multiset.mem_cons_self _ _))
            clear * - this hg2; omega
          have her_ge4 : ∀ z ∈ (br + cr).erase 2, 4 ≤ z := fun z hz => by
            have h3 := her_ge3 z hz
            have hd : 2 ∣ z := hg2 ▸ Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_of_mem_erase hz))
            rcases hd with ⟨m, rfl⟩; clear * - h3; omega
          have hsum_er := multiset_sum_ge_mul_card her_ge4
          have hss : 2 + ((br + cr).erase 2).sum = (br + cr).sum := by
            have := congrArg Multiset.sum (Multiset.cons_erase h2); simpa [Multiset.sum_cons] using this
          have hcs : ((br + cr).erase 2).card + 1 = br.card + cr.card := by
            have := congrArg Multiset.card (Multiset.cons_erase h2); simpa [Multiset.card_cons, Multiset.card_add] using this
          rw [hg2]; clear * - h2d hd_diff hsum_er hss hcs; omega
      exact hasMultiTreeEdgeAt_of_ne hw1 hv1 hne hB0 hC0
        (fun x hx => by have := hbr2 x hx; clear * - this; omega)
        (fun y hy => by have := hcr2 y hy; clear * - this; omega) hbsum hcsum hbound

/-- Core Stratum 2 scaled `T2` validity lemma: if `X2 = r * A2`, `Y2 = r * B2`, `w2 ≠ v2`,
    and `g_sc * (2 * (|A2| + |B2|) - 1) ≤ A2.sum + B2.sum` for the scaled gcd `g_sc`, then
    `HasMultiTreeEdgeAt d2 (w2 ::ₘ X2) (v2 ::ₘ Y2) w2 v2` holds. -/

private lemma edgeAt_of_r_scaled {d2 r w2 v2 : ℕ} {A2 B2 : Multiset ℕ}
    (hr : 2 ≤ r) (hw2 : 1 ≤ w2) (hv2 : 1 ≤ v2) (hne : w2 ≠ v2)
    (hA2_ne : A2 ≠ 0) (hB2_ne : B2 ≠ 0)
    (hA2_pos : ∀ a ∈ A2, 1 ≤ a) (hB2_pos : ∀ b ∈ B2, 1 ≤ b)
    (hsumB : w2 + (A2.map (r * ·)).sum = d2) (hsumC : v2 + (B2.map (r * ·)).sum = d2)
    (hbound : ∀ g : ℕ, 1 ≤ g →
      g ∣ Int.natAbs ((B2.sum : ℤ) - (A2.sum : ℤ)) →
      (∀ z ∈ A2 + B2, g ∣ z) →
      (2 * (A2.card + B2.card) - 1) * g ≤ A2.sum + B2.sum) :
    HasMultiTreeEdgeAt d2 (w2 ::ₘ A2.map (r * ·)) (v2 ::ₘ B2.map (r * ·)) w2 v2 := by
  have hmap_sum : ∀ S : Multiset ℕ, (S.map (r * ·)).sum = r * S.sum := fun S => by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih, mul_add]
  have hXA : (A2.map (r * ·)).sum = r * A2.sum := hmap_sum A2
  have hYB : (B2.map (r * ·)).sum = r * B2.sum := hmap_sum B2
  have hdiff_eq : Int.natAbs ((w2 : ℤ) - (v2 : ℤ)) = r * Int.natAbs ((B2.sum : ℤ) - (A2.sum : ℤ)) := by
    have h1 : (w2 : ℤ) - (v2 : ℤ) = (r : ℤ) * ((B2.sum : ℤ) - (A2.sum : ℤ)) := by
      have : (w2 : ℤ) + (r : ℤ) * (A2.sum : ℤ) = (v2 : ℤ) + (r : ℤ) * (B2.sum : ℤ) := by
        exact_mod_cast (show w2 + r * A2.sum = v2 + r * B2.sum by rw [← hXA, ← hYB, hsumB, hsumC])
      linarith
    rw [h1, Int.natAbs_mul, Int.natAbs_natCast]
  set g0 := (Int.natAbs ((w2 : ℤ) - (v2 : ℤ)) ::ₘ (A2.map (r * ·) + B2.map (r * ·))).gcd with hg0_def
  have hr_dvd_g0 : r ∣ g0 := by
    rw [hg0_def, Multiset.dvd_gcd]
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · rw [hdiff_eq]; exact dvd_mul_right r _
    · rcases Multiset.mem_add.mp hx with hxA | hxB
      · rcases Multiset.mem_map.mp hxA with ⟨a, _, rfl⟩; exact dvd_mul_right r a
      · rcases Multiset.mem_map.mp hxB with ⟨b, _, rfl⟩; exact dvd_mul_right r b
  rcases hr_dvd_g0 with ⟨gs, hgs_eq⟩
  have hg0_pos : 0 < g0 := by
    have hne0 : Int.natAbs ((w2 : ℤ) - (v2 : ℤ)) ≠ 0 := by
      intro h; exact hne (by clear * - h; omega)
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have hd : g0 ∣ Int.natAbs ((w2 : ℤ) - (v2 : ℤ)) :=
      Multiset.gcd_dvd (Multiset.mem_cons_self _ _)
    rw [h0, zero_dvd_iff] at hd; exact hne0 hd
  have hgs_pos : 1 ≤ gs := by
    by_contra h; push Not at h
    have : gs = 0 := by clear * - h; omega
    rw [this, mul_zero] at hgs_eq; clear * - hg0_pos hgs_eq; omega
  have hgs_diff : gs ∣ Int.natAbs ((B2.sum : ℤ) - (A2.sum : ℤ)) := by
    have hd : g0 ∣ Int.natAbs ((w2 : ℤ) - (v2 : ℤ)) :=
      Multiset.gcd_dvd (Multiset.mem_cons_self _ _)
    rw [hgs_eq, hdiff_eq] at hd
    exact (mul_dvd_mul_iff_left (by clear * - hr; omega : r ≠ 0)).mp hd
  have hgs_mem : ∀ z ∈ A2 + B2, gs ∣ z := by
    intro z hz
    have hrz : r * z ∈ A2.map (r * ·) + B2.map (r * ·) := by
      rcases Multiset.mem_add.mp hz with hzA | hzB
      · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map.mpr ⟨z, hzA, rfl⟩))
      · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map.mpr ⟨z, hzB, rfl⟩))
    have hd : g0 ∣ r * z := Multiset.gcd_dvd (Multiset.mem_cons_of_mem hrz)
    rw [hgs_eq] at hd
    exact (mul_dvd_mul_iff_left (by clear * - hr; omega : r ≠ 0)).mp hd
  have hsum_dvd : ∀ S : Multiset ℕ, (∀ z ∈ S, gs ∣ z) → gs ∣ S.sum := fun S hS => by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.sum_cons]
      exact dvd_add (hS a (Multiset.mem_cons_self _ _)) (ih fun z hz => hS z (Multiset.mem_cons_of_mem hz))
  rcases hsum_dvd A2 (fun z hz => hgs_mem z (Multiset.mem_add.mpr (Or.inl hz))) with ⟨qA, hqA⟩
  rcases hsum_dvd B2 (fun z hz => hgs_mem z (Multiset.mem_add.mpr (Or.inr hz))) with ⟨qB, hqB⟩
  have hAB_ne : A2.sum ≠ B2.sum := by
    intro h; rw [h] at hXA; rw [hXA, ← hYB] at hsumB; clear * - hne hsumB hsumC; omega
  have hq_ne : qA ≠ qB := fun h => hAB_ne (by rw [hqA, hqB, h])
  have hbd := hbound gs hgs_pos hgs_diff hgs_mem
  rw [hqA, hqB, ← mul_add] at hbd
  have hq_sum : 2 * (A2.card + B2.card) - 1 ≤ qA + qB := by
    have : (2 * (A2.card + B2.card) - 1) * gs ≤ (qA + qB) * gs := by
      rw [mul_comm (qA + qB) gs]; exact hbd
    exact Nat.le_of_mul_le_mul_right this (by clear * - hgs_pos; omega)
  have hmax_q : A2.card + B2.card ≤ max qA qB := by clear * - hq_ne hq_sum; omega
  have hmax_sum : (A2.card + B2.card) * gs ≤ max A2.sum B2.sum := by
    have h1 := Nat.mul_le_mul_right gs hmax_q
    rcases le_total qA qB with hle | hle
    · rw [max_eq_right hle] at h1
      have h2 : max A2.sum B2.sum = B2.sum := max_eq_right (by rw [hqA, hqB]; exact Nat.mul_le_mul_left gs hle)
      rw [h2, hqB, mul_comm gs qB]; exact h1
    · rw [max_eq_left hle] at h1
      have h2 : max A2.sum B2.sum = A2.sum := max_eq_left (by rw [hqA, hqB]; exact Nat.mul_le_mul_left gs hle)
      rw [h2, hqA, mul_comm gs qA]; exact h1
  have hd2_min : d2 - min w2 v2 = r * max A2.sum B2.sum := by
    rcases le_total w2 v2 with hle | hle
    · rw [min_eq_left hle]
      have hAB : B2.sum ≤ A2.sum := by
        have : r * B2.sum ≤ r * A2.sum := by rw [← hXA, ← hYB]; clear * - hle hsumB hsumC; omega
        exact Nat.le_of_mul_le_mul_left this (by clear * - hr; omega)
      rw [max_eq_left hAB, ← hXA]; clear * - hsumB; omega
    · rw [min_eq_right hle]
      have hAB : A2.sum ≤ B2.sum := by
        have : r * A2.sum ≤ r * B2.sum := by rw [← hXA, ← hYB]; clear * - hle hsumB hsumC; omega
        exact Nat.le_of_mul_le_mul_left this (by clear * - hr; omega)
      rw [max_eq_right hAB, ← hYB]; clear * - hsumC; omega
  refine hasMultiTreeEdgeAt_of_ne hw2 hv2 hne (by simpa using hA2_ne) (by simpa using hB2_ne)
    (fun x hx => by
      rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩
      have := Nat.mul_le_mul hr (hA2_pos a ha); clear * - this; omega)
    (fun y hy => by
      rcases Multiset.mem_map.mp hy with ⟨b, hb, rfl⟩
      have := Nat.mul_le_mul hr (hB2_pos b hb); clear * - this; omega)
    hsumB hsumC ?_
  rw [← hg0_def, hgs_eq, hd2_min, Multiset.card_map, Multiset.card_map]
  have h1 := Nat.mul_le_mul_left r hmax_sum
  have h2 : r * gs * (A2.card + B2.card) = r * ((A2.card + B2.card) * gs) := by ring
  rw [h2]; exact h1

private lemma edgeAt_of_r_scaled_one {d2 r w2 v2 : ℕ} {A2 B2 : Multiset ℕ}
    (hr : 2 ≤ r) (hw2 : 1 ≤ w2) (hv2 : 1 ≤ v2) (hne : w2 ≠ v2)
    (hA2_ne : A2 ≠ 0) (hB2_ne : B2 ≠ 0)
    (hA2_pos : ∀ a ∈ A2, 1 ≤ a) (hB2_pos : ∀ b ∈ B2, 1 ≤ b)
    (hsumB : w2 + (A2.map (r * ·)).sum = d2) (hsumC : v2 + (B2.map (r * ·)).sum = d2)
    (h1_mem : 1 ∈ A2 + B2) (h1_cnt : (A2 + B2).count 1 ≤ 1) :
    HasMultiTreeEdgeAt d2 (w2 ::ₘ A2.map (r * ·)) (v2 ::ₘ B2.map (r * ·)) w2 v2 := by
  refine edgeAt_of_r_scaled hr hw2 hv2 hne hA2_ne hB2_ne hA2_pos hB2_pos hsumB hsumC ?_
  intro g _ _ hgmem
  have hg_eq1 : g = 1 := Nat.dvd_one.mp (hgmem 1 h1_mem)
  rw [hg_eq1, mul_one]
  set M := A2 + B2
  have hMer : M = 1 ::ₘ M.erase 1 := (Multiset.cons_erase h1_mem).symm
  have hge2 : ∀ z ∈ M.erase 1, 2 ≤ z := fun z hz => by
    have hpos : 1 ≤ z := by
      rcases Multiset.mem_add.mp (Multiset.mem_of_mem_erase hz) with ha | hb
      · exact hA2_pos z ha
      · exact hB2_pos z hb
    have hne1 : z ≠ 1 := by
      intro h; subst h
      have hc := Multiset.count_pos.mpr hz
      rw [Multiset.count_erase_self] at hc; clear * - h1_cnt hc; omega
    clear * - hpos hne1; omega
  have hsum_er : 2 * (M.erase 1).card ≤ (M.erase 1).sum := multiset_sum_ge_mul_card_comm hge2
  have hM_sum : M.sum = 1 + (M.erase 1).sum := by conv_lhs => rw [hMer]; rw [Multiset.sum_cons]
  have hM_card : M.card = 1 + (M.erase 1).card := by
    conv_lhs => rw [hMer]
    rw [Multiset.card_cons]; omega
  have hMs : M.sum = A2.sum + B2.sum := Multiset.sum_add A2 B2
  have hMc : M.card = A2.card + B2.card := Multiset.card_add A2 B2
  clear * - hsum_er hM_sum hM_card hMs hMc; omega

private lemma h3_s2_m1_driver {d p q s mx my r : ℕ} {X Y A B_sc A1 A2 B1 B2 : Multiset ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (_hpq : p ≤ q)
    (hr3 : 3 ≤ r) (hmx3 : 3 ≤ mx) (hmy3 : 3 ≤ my)
    (hX_sum : X.sum = d) (hY_sum : Y.sum = d) (hXY_pq : X.card + Y.card = p + q)
    (hX_eq : X = mx ::ₘ 2 ::ₘ A.map (r * ·)) (hY_eq : Y = my ::ₘ B_sc.map (r * ·))
    (hA_split : A1 + A2 = A) (hB_split : B1 + B2 = B_sc)
    (hA_pos : ∀ a ∈ A, 1 ≤ a) (hB_pos : ∀ b ∈ B_sc, 1 ≤ b)
    (hcard1 : A1.card + B1.card = p - 2)
    (hD_lo : (4 : ℤ) - (my : ℤ) ≤ (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ)))
    (hD_hi : (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ)) ≤ (mx : ℤ))
    (hD_ne_tie : (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ)) ≠ (mx : ℤ) - (my : ℤ) + 2)
    (ht2_ok : ∀ {d2 w2 v2 : ℕ}, 1 ≤ w2 → 1 ≤ v2 → w2 ≠ v2 →
      w2 + (A2.map (r * ·)).sum = d2 → v2 + (B2.map (r * ·)).sum = d2 →
      HasMultiTreeEdgeAt d2 (w2 ::ₘ A2.map (r * ·)) (v2 ::ₘ B2.map (r * ·)) w2 v2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = X ∧ fullCycleType z = Y ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hmap_sum : ∀ S : Multiset ℕ, (S.map (r * ·)).sum = r * S.sum := fun S => by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih, mul_add]
  set X1 := 2 ::ₘ A1.map (r * ·) with hX1_def
  set X2 := A2.map (r * ·) with hX2_def
  set Y1 := B1.map (r * ·) with hY1_def
  set Y2 := B2.map (r * ·) with hY2_def
  have hΔ : (Y1.sum : ℤ) - (X1.sum : ℤ) = (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ)) - 2 := by
    simp only [hX1_def, hY1_def, Multiset.sum_cons, hmap_sum]; push_cast; ring
  have hΔ_lo : (2 : ℤ) - (my : ℤ) ≤ (Y1.sum : ℤ) - (X1.sum : ℤ) := by clear * - hΔ hD_lo; omega
  have hΔ_hi : (Y1.sum : ℤ) - (X1.sum : ℤ) ≤ (mx : ℤ) - 2 := by clear * - hΔ hD_hi; omega
  have hΔ_ne0 : (Y1.sum : ℤ) - (X1.sum : ℤ) ≠ 0 := by
    intro h
    have hr2 : (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ)) = 2 := by clear * - h hΔ; omega
    have hdivN : r ∣ 2 := Int.ofNat_dvd.mp ⟨(B1.sum : ℤ) - (A1.sum : ℤ), hr2.symm⟩
    have := Nat.le_of_dvd (by decide) hdivN; clear * - hr3 this; omega
  have hΔ_ne_tie : (Y1.sum : ℤ) - (X1.sum : ℤ) ≠ (mx : ℤ) - (my : ℤ) := by
    clear * - hΔ hD_ne_tie; omega
  have hw_choose : ∃ w1 v1 : ℕ, 1 ≤ w1 ∧ w1 < mx ∧ 1 ≤ v1 ∧ v1 < my ∧
      (w1 : ℤ) - (v1 : ℤ) = (Y1.sum : ℤ) - (X1.sum : ℤ) := by
    by_cases hpos : (0 : ℤ) < (Y1.sum : ℤ) - (X1.sum : ℤ)
    · refine ⟨((Y1.sum : ℤ) - (X1.sum : ℤ) + 1).toNat, 1, ?_, ?_, le_rfl, ?_, ?_⟩ <;>
        (clear * - hpos hΔ_hi hmy3; omega)
    · refine ⟨1, (1 - ((Y1.sum : ℤ) - (X1.sum : ℤ))).toNat, le_rfl, ?_, ?_, ?_, ?_⟩ <;>
        (clear * - hpos hΔ_lo hmx3; omega)
  rcases hw_choose with ⟨w1, v1, hw1_1, hw1_lt, hv1_1, hv1_lt, hwv1⟩
  have hw2_1 : 1 ≤ mx - w1 := by clear * - hw1_lt; omega
  have hv2_1 : 1 ≤ my - v1 := by clear * - hv1_lt; omega
  have hne1 : w1 ≠ v1 := by intro h; rw [h, sub_self] at hwv1; exact hΔ_ne0 hwv1.symm
  have hne2 : mx - w1 ≠ my - v1 := by
    intro h; apply hΔ_ne_tie; clear * - hw1_lt hv1_lt hwv1 h; omega
  have hX_split : X = mx ::ₘ (X1 + X2) := by
    rw [hX_eq, hX1_def, hX2_def, Multiset.cons_add, ← Multiset.map_add, hA_split]
  have hY_split : Y = my ::ₘ (Y1 + Y2) := by
    rw [hY_eq, hY1_def, hY2_def, ← Multiset.map_add, hB_split]
  have hX1_ge2 : ∀ x ∈ X1, 2 ≤ x := fun x hx => by
    rw [hX1_def] at hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact le_rfl
    · rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩
      have := Nat.mul_le_mul hr3 (hA_pos a (by rw [← hA_split]; exact Multiset.mem_add.mpr (Or.inl ha)))
      clear * - this; omega
  have hX2_ge2 : ∀ x ∈ X2, 2 ≤ x := fun x hx => by
    rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩
    have := Nat.mul_le_mul hr3 (hA_pos a (by rw [← hA_split]; exact Multiset.mem_add.mpr (Or.inr ha)))
    clear * - this; omega
  have hY1_ge2 : ∀ y ∈ Y1, 2 ≤ y := fun y hy => by
    rcases Multiset.mem_map.mp hy with ⟨b, hb, rfl⟩
    have := Nat.mul_le_mul hr3 (hB_pos b (by rw [← hB_split]; exact Multiset.mem_add.mpr (Or.inl hb)))
    clear * - this; omega
  have hY2_ge2 : ∀ y ∈ Y2, 2 ≤ y := fun y hy => by
    rcases Multiset.mem_map.mp hy with ⟨b, hb, rfl⟩
    have := Nat.mul_le_mul hr3 (hB_pos b (by rw [← hB_split]; exact Multiset.mem_add.mpr (Or.inr hb)))
    clear * - this; omega
  have hcard1' : X1.card + Y1.card + 1 = p := by
    simp only [hX1_def, hY1_def, Multiset.card_cons, Multiset.card_map]; clear * - hcard1 hp4; omega
  have hcard2' : X2.card + Y2.card + 1 = q := by
    have hXc : X.card = 1 + X1.card + X2.card := by rw [hX_split]; simp; omega
    have hYc : Y.card = 1 + Y1.card + Y2.card := by rw [hY_split]; simp; omega
    clear * - hXY_pq hXc hYc hcard1'; omega
  have hsum1 : w1 + X1.sum = v1 + Y1.sum := by clear * - hwv1; omega
  have hsum2 : (mx - w1) + X2.sum = (my - v1) + Y2.sum := by
    have hXs : X.sum = mx + X1.sum + X2.sum := by rw [hX_split]; simp; omega
    have hYs : Y.sum = my + Y1.sum + Y2.sum := by rw [hY_split]; simp; omega
    clear * - hX_sum hY_sum hXs hYs hsum1 hw1_lt hv1_lt; omega
  have ht1 : HasMultiTreeEdgeAt (w1 + X1.sum) (w1 ::ₘ X1) (v1 ::ₘ Y1) w1 v1 := by
    by_cases hY10 : Y1 = 0
    · rw [hY10] at hsum1 ⊢
      have hX1_ne : X1 ≠ 0 := Multiset.cons_ne_zero
      have hdv : w1 + X1.sum = v1 := by simpa using hsum1
      rw [hdv]
      exact edgeAt_symm (singleton_star_edgeAt hw1_1 hX1_ne
        (fun x hx => by have := hX1_ge2 x hx; clear * - this; omega) hdv)
    · refine edgeAt_of_unique_two hw1_1 hv1_1 hne1 hX1_ge2 hY1_ge2 rfl hsum1.symm
        (Multiset.mem_add.mpr (Or.inl (by rw [hX1_def]; exact Multiset.mem_cons_self _ _))) ?_
      intro z hz
      have h1 : (X1 + Y1).erase 2 = A1.map (r * ·) + B1.map (r * ·) := by
        rw [hX1_def, hY1_def, Multiset.cons_add, Multiset.erase_cons_head]
      rw [h1] at hz
      rcases Multiset.mem_add.mp hz with hzA | hzB
      · rcases Multiset.mem_map.mp hzA with ⟨a, ha, rfl⟩
        have := Nat.mul_le_mul hr3 (hA_pos a (by rw [← hA_split]; exact Multiset.mem_add.mpr (Or.inl ha)))
        clear * - this; omega
      · rcases Multiset.mem_map.mp hzB with ⟨b, hb, rfl⟩
        have := Nat.mul_le_mul hr3 (hB_pos b (by rw [← hB_split]; exact Multiset.mem_add.mpr (Or.inl hb)))
        clear * - this; omega
  have ht2 : HasMultiTreeEdgeAt ((mx - w1) + X2.sum) ((mx - w1) ::ₘ X2) ((my - v1) ::ₘ Y2) (mx - w1) (my - v1) :=
    ht2_ok hw2_1 hv2_1 hne2 rfl hsum2.symm
  exact glue_2edge_driver hd_eq hX_split hY_split
    (Nat.add_sub_of_le (le_of_lt hw1_lt)) (Nat.add_sub_of_le (le_of_lt hv1_lt))
    hcard1' hcard2' hX_sum hsum1 hX1_ge2 hY1_ge2 hX2_ge2 hY2_ge2
    hw1_1 hv1_1 hw2_1 hv2_1 ht1 ht2

/-- Driver for Stratum 2 alt-glue `(r * a_g, r * b_g)` with `2 ∈ X1`, `(mx, my)` in `T2`, and
    coprime `my, r` (or coprime `cA, cB` + `my`) guaranteeing `gcd(T2) = 1`. -/

private lemma h3_s2_alt_driver {d p q s mx my r a_g b_g : ℕ}
    {X Y A_rem B_rem A1 A2 B1 B2 : Multiset ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p)
    (hr3 : 3 ≤ r) (hmx3 : 3 ≤ mx) (hmy3 : 3 ≤ my)
    (hag1 : 1 ≤ a_g) (hbg1 : 1 ≤ b_g)
    (hX_sum : X.sum = d) (hY_sum : Y.sum = d) (hXY_pq : X.card + Y.card = p + q)
    (hX_eq : X = (r * a_g) ::ₘ mx ::ₘ 2 ::ₘ A_rem.map (r * ·))
    (hY_eq : Y = (r * b_g) ::ₘ my ::ₘ B_rem.map (r * ·))
    (hA_split : A1 + A2 = A_rem) (hB_split : B1 + B2 = B_rem)
    (hA_pos : ∀ a ∈ A_rem, 1 ≤ a) (hB_pos : ∀ b ∈ B_rem, 1 ≤ b)
    (hcard1 : A1.card + B1.card = p - 2)
    (hD_lo : (4 : ℤ) - (r : ℤ) * (b_g : ℤ) ≤ (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ)))
    (hD_hi : (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ)) ≤ (r : ℤ) * (a_g : ℤ))
    (hgcd_t2 : (mx ::ₘ A2.map (r * ·) + (my ::ₘ B2.map (r * ·))).gcd = 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = X ∧ fullCycleType z = Y ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hmap_sum : ∀ S : Multiset ℕ, (S.map (r * ·)).sum = r * S.sum := fun S => by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih, mul_add]
  have hrag3 : 3 ≤ r * a_g := by have := Nat.mul_le_mul hr3 hag1; clear * - this; omega
  have hrbg3 : 3 ≤ r * b_g := by have := Nat.mul_le_mul hr3 hbg1; clear * - this; omega
  set X1 := 2 ::ₘ A1.map (r * ·) with hX1_def
  set X2 := mx ::ₘ A2.map (r * ·) with hX2_def
  set Y1 := B1.map (r * ·) with hY1_def
  set Y2 := my ::ₘ B2.map (r * ·) with hY2_def
  have hΔ : (Y1.sum : ℤ) - (X1.sum : ℤ) = (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ)) - 2 := by
    simp only [hX1_def, hY1_def, Multiset.sum_cons, hmap_sum]; push_cast; ring
  have hΔ_lo : (2 : ℤ) - (r * b_g : ℕ) ≤ (Y1.sum : ℤ) - (X1.sum : ℤ) := by
    rw [Nat.cast_mul]; clear * - hΔ hD_lo; omega
  have hΔ_hi : (Y1.sum : ℤ) - (X1.sum : ℤ) ≤ (r * a_g : ℕ) - 2 := by
    rw [Nat.cast_mul]; clear * - hΔ hD_hi; omega
  have hΔ_ne0 : (Y1.sum : ℤ) - (X1.sum : ℤ) ≠ 0 := by
    intro h
    have hr2 : (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ)) = 2 := by clear * - h hΔ; omega
    have hdiv : r ∣ 2 := Int.ofNat_dvd.mp ⟨(B1.sum : ℤ) - (A1.sum : ℤ), hr2.symm⟩
    have := Nat.le_of_dvd (by decide) hdiv; clear * - hr3 this; omega
  have hΔ_ne_tie : (Y1.sum : ℤ) - (X1.sum : ℤ) ≠ (r * a_g : ℕ) - (r * b_g : ℕ) := by
    intro h
    rw [Nat.cast_mul, Nat.cast_mul] at h
    have hr2 : (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ) - ((a_g : ℤ) - (b_g : ℤ))) = 2 := by
      have hexp : (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ) - ((a_g : ℤ) - (b_g : ℤ))) =
          (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ)) - ((r : ℤ) * (a_g : ℤ) - (r : ℤ) * (b_g : ℤ)) := by ring
      linarith only [hexp, h, hΔ]
    have hdiv : r ∣ 2 := Int.ofNat_dvd.mp ⟨_, hr2.symm⟩
    have := Nat.le_of_dvd (by decide) hdiv; clear * - hr3 this; omega
  have hw_choose : ∃ w1 v1 : ℕ, 1 ≤ w1 ∧ w1 < r * a_g ∧ 1 ≤ v1 ∧ v1 < r * b_g ∧
      (w1 : ℤ) - (v1 : ℤ) = (Y1.sum : ℤ) - (X1.sum : ℤ) := by
    by_cases hpos : (0 : ℤ) < (Y1.sum : ℤ) - (X1.sum : ℤ)
    · refine ⟨((Y1.sum : ℤ) - (X1.sum : ℤ) + 1).toNat, 1, ?_, ?_, le_rfl, ?_, ?_⟩ <;>
        (clear * - hpos hΔ_hi hrbg3; omega)
    · refine ⟨1, (1 - ((Y1.sum : ℤ) - (X1.sum : ℤ))).toNat, le_rfl, ?_, ?_, ?_, ?_⟩ <;>
        (clear * - hpos hΔ_lo hrag3; omega)
  rcases hw_choose with ⟨w1, v1, hw1_1, hw1_lt, hv1_1, hv1_lt, hwv1⟩
  have hw2_1 : 1 ≤ r * a_g - w1 := by clear * - hw1_lt; omega
  have hv2_1 : 1 ≤ r * b_g - v1 := by clear * - hv1_lt; omega
  have hne1 : w1 ≠ v1 := by intro h; rw [h, sub_self] at hwv1; exact hΔ_ne0 hwv1.symm
  have hne2 : r * a_g - w1 ≠ r * b_g - v1 := by
    intro h; apply hΔ_ne_tie; clear * - hw1_lt hv1_lt hwv1 h; omega
  have hX_split : X = (r * a_g) ::ₘ (X1 + X2) := by
    rw [hX_eq, hX1_def, hX2_def, Multiset.cons_add, Multiset.add_cons, Multiset.cons_swap 2 mx,
      ← Multiset.map_add, hA_split]
  have hY_split : Y = (r * b_g) ::ₘ (Y1 + Y2) := by
    rw [hY_eq, hY1_def, hY2_def, Multiset.add_cons, ← Multiset.map_add, hB_split]
  have hX1_ge2 : ∀ x ∈ X1, 2 ≤ x := fun x hx => by
    rw [hX1_def] at hx; rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact le_rfl
    · rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩
      have := Nat.mul_le_mul hr3 (hA_pos a (by rw [← hA_split]; exact Multiset.mem_add.mpr (Or.inl ha)))
      clear * - this; omega
  have hX2_ge2 : ∀ x ∈ X2, 2 ≤ x := fun x hx => by
    rw [hX2_def] at hx; rcases Multiset.mem_cons.mp hx with rfl | hx
    · clear * - hmx3; omega
    · rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩
      have := Nat.mul_le_mul hr3 (hA_pos a (by rw [← hA_split]; exact Multiset.mem_add.mpr (Or.inr ha)))
      clear * - this; omega
  have hY1_ge2 : ∀ y ∈ Y1, 2 ≤ y := fun y hy => by
    rcases Multiset.mem_map.mp hy with ⟨b, hb, rfl⟩
    have := Nat.mul_le_mul hr3 (hB_pos b (by rw [← hB_split]; exact Multiset.mem_add.mpr (Or.inl hb)))
    clear * - this; omega
  have hY2_ge2 : ∀ y ∈ Y2, 2 ≤ y := fun y hy => by
    rw [hY2_def] at hy; rcases Multiset.mem_cons.mp hy with rfl | hy
    · clear * - hmy3; omega
    · rcases Multiset.mem_map.mp hy with ⟨b, hb, rfl⟩
      have := Nat.mul_le_mul hr3 (hB_pos b (by rw [← hB_split]; exact Multiset.mem_add.mpr (Or.inr hb)))
      clear * - this; omega
  have hsum1 : w1 + X1.sum = v1 + Y1.sum := by clear * - hwv1; omega
  have hsum2 : (r * a_g - w1) + X2.sum = (r * b_g - v1) + Y2.sum := by
    have hXs : X.sum = r * a_g + X1.sum + X2.sum := by rw [hX_split]; simp; omega
    have hYs : Y.sum = r * b_g + Y1.sum + Y2.sum := by rw [hY_split]; simp; omega
    clear * - hX_sum hY_sum hXs hYs hsum1 hw1_lt hv1_lt; omega
  have hcard1' : X1.card + Y1.card + 1 = p := by
    simp only [hX1_def, hY1_def, Multiset.card_cons, Multiset.card_map]; clear * - hcard1 hp4; omega
  have hcard2' : X2.card + Y2.card + 1 = q := by
    have hXc : X.card = 1 + X1.card + X2.card := by rw [hX_split]; simp; omega
    have hYc : Y.card = 1 + Y1.card + Y2.card := by rw [hY_split]; simp; omega
    clear * - hXY_pq hXc hYc hcard1'; omega
  have ht1 : HasMultiTreeEdgeAt (w1 + X1.sum) (w1 ::ₘ X1) (v1 ::ₘ Y1) w1 v1 := by
    refine edgeAt_of_unique_two hw1_1 hv1_1 hne1 hX1_ge2 hY1_ge2 rfl hsum1.symm
      (Multiset.mem_add.mpr (Or.inl (by rw [hX1_def]; exact Multiset.mem_cons_self _ _))) ?_
    intro z hz
    have h1 : (X1 + Y1).erase 2 = A1.map (r * ·) + B1.map (r * ·) := by
      rw [hX1_def, hY1_def, Multiset.cons_add, Multiset.erase_cons_head]
    rw [h1] at hz
    rcases Multiset.mem_add.mp hz with hzA | hzB
    · rcases Multiset.mem_map.mp hzA with ⟨a, ha, rfl⟩
      have := Nat.mul_le_mul hr3 (hA_pos a (by rw [← hA_split]; exact Multiset.mem_add.mpr (Or.inl ha)))
      clear * - this; omega
    · rcases Multiset.mem_map.mp hzB with ⟨b, hb, rfl⟩
      have := Nat.mul_le_mul hr3 (hB_pos b (by rw [← hB_split]; exact Multiset.mem_add.mpr (Or.inl hb)))
      clear * - this; omega
  have ht2 : HasMultiTreeEdgeAt ((r * a_g - w1) + X2.sum) ((r * a_g - w1) ::ₘ X2) ((r * b_g - v1) ::ₘ Y2)
      (r * a_g - w1) (r * b_g - v1) := by
    refine hasMultiTreeEdgeAt_of_ne hw2_1 hv2_1 hne2 Multiset.cons_ne_zero Multiset.cons_ne_zero
      (fun x hx => by have := hX2_ge2 x hx; clear * - this; omega)
      (fun y hy => by have := hY2_ge2 y hy; clear * - this; omega) rfl hsum2.symm ?_
    have hg1 : (Int.natAbs (((r * a_g - w1 : ℕ) : ℤ) - ((r * b_g - v1 : ℕ) : ℤ)) ::ₘ (X2 + Y2)).gcd = 1 := by
      rw [Multiset.gcd_cons, hgcd_t2]; simp
    rw [hg1, one_mul]
    exact card_le_sub_min_of_ge2 hX2_ge2 hY2_ge2 rfl hsum2.symm
  exact glue_2edge_driver hd_eq hX_split hY_split
    (Nat.add_sub_of_le (le_of_lt hw1_lt)) (Nat.add_sub_of_le (le_of_lt hv1_lt))
    hcard1' hcard2' hX_sum hsum1 hX1_ge2 hY1_ge2 hX2_ge2 hY2_ge2
    hw1_1 hv1_1 hw2_1 hv2_1 ht1 ht2

/-- Driver for Stratum 2 `2 ∈ X2` splits: `X1 = A1.map (r * ·)`, `X2 = 2 ::ₘ A2.map (r * ·)`,
    `Y1 = B1.map (r * ·)`, `Y2 = B2.map (r * ·)`. Automatically proves `T2` via `edgeAt_of_unique_two`. -/

private lemma h3_s2_m1_2inX2_driver {d p q s mx my r : ℕ}
    {X Y A B_sc A1 A2 B1 B2 : Multiset ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p)
    (hr3 : 3 ≤ r) (hmx3 : 3 ≤ mx) (hmy3 : 3 ≤ my)
    (hX_sum : X.sum = d) (hY_sum : Y.sum = d) (hXY_pq : X.card + Y.card = p + q)
    (hX_eq : X = mx ::ₘ 2 ::ₘ A.map (r * ·)) (hY_eq : Y = my ::ₘ B_sc.map (r * ·))
    (hA_split : A1 + A2 = A) (hB_split : B1 + B2 = B_sc)
    (hA_pos : ∀ a ∈ A, 1 ≤ a) (hB_pos : ∀ b ∈ B_sc, 1 ≤ b)
    (hcard1 : A1.card + B1.card = p - 1)
    (hD_lo : (2 : ℤ) - (my : ℤ) ≤ (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ)))
    (hD_hi : (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ)) ≤ (mx : ℤ) - 2)
    (hD_ne0 : (B1.sum : ℤ) - (A1.sum : ℤ) ≠ 0)
    (hD_ne_tie : (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ)) ≠ (mx : ℤ) - (my : ℤ))
    (ht1 : ∀ {d1 w1 v1 : ℕ}, 1 ≤ w1 → 1 ≤ v1 → w1 ≠ v1 →
      w1 + (A1.map (r * ·)).sum = d1 → v1 + (B1.map (r * ·)).sum = d1 →
      HasMultiTreeEdgeAt d1 (w1 ::ₘ A1.map (r * ·)) (v1 ::ₘ B1.map (r * ·)) w1 v1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = X ∧ fullCycleType z = Y ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hmap_sum : ∀ S : Multiset ℕ, (S.map (r * ·)).sum = r * S.sum := fun S => by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih, mul_add]
  set X1 := A1.map (r * ·) with hX1_def
  set X2 := 2 ::ₘ A2.map (r * ·) with hX2_def
  set Y1 := B1.map (r * ·) with hY1_def
  set Y2 := B2.map (r * ·) with hY2_def
  have hΔ : (Y1.sum : ℤ) - (X1.sum : ℤ) = (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ)) := by
    simp only [hX1_def, hY1_def, hmap_sum]; push_cast; ring
  have hΔ_lo : (2 : ℤ) - (my : ℤ) ≤ (Y1.sum : ℤ) - (X1.sum : ℤ) := by rw [hΔ]; exact hD_lo
  have hΔ_hi : (Y1.sum : ℤ) - (X1.sum : ℤ) ≤ (mx : ℤ) - 2 := by rw [hΔ]; exact hD_hi
  have hΔ_ne0 : (Y1.sum : ℤ) - (X1.sum : ℤ) ≠ 0 := by
    rw [hΔ]; intro h; rcases mul_eq_zero.mp h with hr0 | hd0
    · clear * - hr3 hr0; omega
    · exact hD_ne0 hd0
  have hΔ_ne_tie : (Y1.sum : ℤ) - (X1.sum : ℤ) ≠ (mx : ℤ) - (my : ℤ) := by rw [hΔ]; exact hD_ne_tie
  have hw_choose : ∃ w1 v1 : ℕ, 1 ≤ w1 ∧ w1 < mx ∧ 1 ≤ v1 ∧ v1 < my ∧
      (w1 : ℤ) - (v1 : ℤ) = (Y1.sum : ℤ) - (X1.sum : ℤ) := by
    by_cases hpos : (0 : ℤ) < (Y1.sum : ℤ) - (X1.sum : ℤ)
    · refine ⟨((Y1.sum : ℤ) - (X1.sum : ℤ) + 1).toNat, 1, ?_, ?_, le_rfl, ?_, ?_⟩ <;>
        (clear * - hpos hΔ_hi hmy3; omega)
    · refine ⟨1, (1 - ((Y1.sum : ℤ) - (X1.sum : ℤ))).toNat, le_rfl, ?_, ?_, ?_, ?_⟩ <;>
        (clear * - hpos hΔ_lo hmx3; omega)
  rcases hw_choose with ⟨w1, v1, hw1_1, hw1_lt, hv1_1, hv1_lt, hwv1⟩
  have hw2_1 : 1 ≤ mx - w1 := by clear * - hw1_lt; omega
  have hv2_1 : 1 ≤ my - v1 := by clear * - hv1_lt; omega
  have hne1 : w1 ≠ v1 := by intro h; rw [h, sub_self] at hwv1; exact hΔ_ne0 hwv1.symm
  have hne2 : mx - w1 ≠ my - v1 := by intro h; apply hΔ_ne_tie; clear * - hw1_lt hv1_lt hwv1 h; omega
  have hX_split : X = mx ::ₘ (X1 + X2) := by
    rw [hX_eq, hX1_def, hX2_def, Multiset.add_cons, ← Multiset.map_add, hA_split]
  have hY_split : Y = my ::ₘ (Y1 + Y2) := by
    rw [hY_eq, hY1_def, hY2_def, ← Multiset.map_add, hB_split]
  have hX1_ge2 : ∀ x ∈ X1, 2 ≤ x := fun x hx => by
    rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩
    have := Nat.mul_le_mul hr3 (hA_pos a (by rw [← hA_split]; exact Multiset.mem_add.mpr (Or.inl ha)))
    clear * - this; omega
  have hX2_ge2 : ∀ x ∈ X2, 2 ≤ x := fun x hx => by
    rw [hX2_def] at hx; rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact le_rfl
    · rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩
      have := Nat.mul_le_mul hr3 (hA_pos a (by rw [← hA_split]; exact Multiset.mem_add.mpr (Or.inr ha)))
      clear * - this; omega
  have hY1_ge2 : ∀ y ∈ Y1, 2 ≤ y := fun y hy => by
    rcases Multiset.mem_map.mp hy with ⟨b, hb, rfl⟩
    have := Nat.mul_le_mul hr3 (hB_pos b (by rw [← hB_split]; exact Multiset.mem_add.mpr (Or.inl hb)))
    clear * - this; omega
  have hY2_ge2 : ∀ y ∈ Y2, 2 ≤ y := fun y hy => by
    rcases Multiset.mem_map.mp hy with ⟨b, hb, rfl⟩
    have := Nat.mul_le_mul hr3 (hB_pos b (by rw [← hB_split]; exact Multiset.mem_add.mpr (Or.inr hb)))
    clear * - this; omega
  have hsum1 : w1 + X1.sum = v1 + Y1.sum := by clear * - hwv1; omega
  have hsum2 : (mx - w1) + X2.sum = (my - v1) + Y2.sum := by
    have hXs : X.sum = mx + X1.sum + X2.sum := by rw [hX_split]; simp; omega
    have hYs : Y.sum = my + Y1.sum + Y2.sum := by rw [hY_split]; simp; omega
    clear * - hX_sum hY_sum hXs hYs hsum1 hw1_lt hv1_lt; omega
  have hcard1' : X1.card + Y1.card + 1 = p := by
    simp only [hX1_def, hY1_def, Multiset.card_map]; clear * - hcard1 hp4; omega
  have hcard2' : X2.card + Y2.card + 1 = q := by
    have hXc : X.card = 1 + X1.card + X2.card := by rw [hX_split]; simp; omega
    have hYc : Y.card = 1 + Y1.card + Y2.card := by rw [hY_split]; simp; omega
    clear * - hXY_pq hXc hYc hcard1'; omega
  have ht2 : HasMultiTreeEdgeAt ((mx - w1) + X2.sum) ((mx - w1) ::ₘ X2) ((my - v1) ::ₘ Y2)
      (mx - w1) (my - v1) := by
    refine edgeAt_of_unique_two hw2_1 hv2_1 hne2 hX2_ge2 hY2_ge2 rfl hsum2.symm
      (Multiset.mem_add.mpr (Or.inl (by rw [hX2_def]; exact Multiset.mem_cons_self _ _))) ?_
    intro z hz
    have h1 : (X2 + Y2).erase 2 = A2.map (r * ·) + B2.map (r * ·) := by
      rw [hX2_def, hY2_def, Multiset.cons_add, Multiset.erase_cons_head]
    rw [h1] at hz
    rcases Multiset.mem_add.mp hz with hzA | hzB
    · rcases Multiset.mem_map.mp hzA with ⟨a, ha, rfl⟩
      have := Nat.mul_le_mul hr3 (hA_pos a (by rw [← hA_split]; exact Multiset.mem_add.mpr (Or.inr ha)))
      clear * - this; omega
    · rcases Multiset.mem_map.mp hzB with ⟨b, hb, rfl⟩
      have := Nat.mul_le_mul hr3 (hB_pos b (by rw [← hB_split]; exact Multiset.mem_add.mpr (Or.inr hb)))
      clear * - this; omega
  exact glue_2edge_driver hd_eq hX_split hY_split
    (Nat.add_sub_of_le (le_of_lt hw1_lt)) (Nat.add_sub_of_le (le_of_lt hv1_lt))
    hcard1' hcard2' hX_sum hsum1 hX1_ge2 hY1_ge2 hX2_ge2 hY2_ge2
    hw1_1 hv1_1 hw2_1 hv2_1 (ht1 hw1_1 hv1_1 hne1 rfl hsum1.symm) ht2

private lemma minSum_zero (L : List ℕ) : minSum L 0 = 0 := by simp [minSum]

private lemma multiset_exists_max {M : Multiset ℕ} (hM : M ≠ 0) :
    ∃ m ∈ M, ∀ x ∈ M, x ≤ m := by
  induction M using Multiset.induction_on with
  | empty => exact absurd rfl hM
  | cons a s ih =>
    by_cases hs : s = 0
    · subst hs; exact ⟨a, Multiset.mem_cons_self _ _, fun x hx =>
        le_of_eq (Multiset.mem_singleton.mp (by simpa using hx))⟩
    · rcases ih hs with ⟨m, hm, hle⟩
      by_cases ham : a ≤ m
      · exact ⟨m, Multiset.mem_cons_of_mem hm, fun x hx => by
          rcases Multiset.mem_cons.mp hx with rfl | hx'
          · exact ham
          · exact hle x hx'⟩
      · exact ⟨a, Multiset.mem_cons_self _ _, fun x hx => by
          rcases Multiset.mem_cons.mp hx with rfl | hx'
          · exact le_rfl
          · exact le_trans (hle x hx') (by clear * - ham; omega)⟩

private lemma minSum_eq_self_of_count_one {M : Multiset ℕ} {k : ℕ}
    (hpos : ∀ x ∈ M, 1 ≤ x) (hcnt : k ≤ M.count 1) :
    minSum (M.sort (· ≤ ·)) k = k := by
  have hk_le : k ≤ M.card := le_trans hcnt (Multiset.count_le_card 1 M)
  have hrep : Multiset.replicate k 1 ≤ M := Multiset.le_iff_count.mpr fun a => by
    rw [Multiset.count_replicate]; split_ifs with ha
    · subst ha; exact hcnt
    · exact Nat.zero_le _
  have hle : minSum (M.sort (· ≤ ·)) k ≤ k := by
    have h1 := minSum_le_submultiset_sum0 hrep (Multiset.card_replicate k 1)
    simpa using h1
  have hge : k ≤ minSum (M.sort (· ≤ ·)) k := by
    rcases multiset_split_minSum M k hk_le with ⟨M1, M2, hM, hc1, hs1, _, _⟩
    have h1 : 1 * M1.card ≤ M1.sum := multiset_sum_ge_mul_card_comm (fun x hx =>
      hpos x (by rw [hM]; exact Multiset.mem_add.mpr (Or.inl hx)))
    rw [one_mul, hc1, hs1] at h1; exact h1
  exact le_antisymm hle hge

/-- Helper: if `M = M1 + M2` and `k ≤ M1.card` and `a ∈ M`, then `minSum ((M.erase a).sort (· ≤ ·)) k ≤ M1.sum`
    when `a` is maximal in `M` (`∀ x ∈ M, x ≤ a`) and `k ≤ (M.erase a).card`. -/

private lemma minSum_erase_max_le_subsum {M M1 M2 : Multiset ℕ} {a k : ℕ}
    (hsp : M1 + M2 = M) (ha : a ∈ M) (hmax : ∀ x ∈ M, x ≤ a)
    (hk1 : k ≤ M1.card) (hker : k ≤ (M.erase a).card) :
    minSum ((M.erase a).sort (· ≤ ·)) k ≤ M1.sum := by
  by_cases ha2 : a ∈ M2
  · have hM1_le : M1 ≤ M.erase a := by
      rw [← hsp, Multiset.erase_add_right_pos _ ha2]; exact Multiset.le_add_right _ _
    rcases multiset_split_minSum M1 k hk1 with ⟨S, R, hS, hSc, _, _, _⟩
    have hS_le : S ≤ M.erase a := le_trans (by rw [hS]; exact Multiset.le_add_right _ _) hM1_le
    have h1 := minSum_le_submultiset_sum0 hS_le hSc
    have h2 : S.sum ≤ M1.sum := by rw [hS, Multiset.sum_add]; exact Nat.le_add_right _ _
    exact le_trans h1 h2
  · have ha1 : a ∈ M1 := by
      rw [← hsp] at ha; rcases Multiset.mem_add.mp ha with h1 | h2
      · exact h1
      · exact absurd h2 ha2
    by_cases hk_lt : k ≤ (M1.erase a).card
    · have hM1_le : M1.erase a ≤ M.erase a := Multiset.erase_le_erase a (by rw [← hsp]; exact Multiset.le_add_right _ _)
      rcases multiset_split_minSum (M1.erase a) k hk_lt with ⟨S, R, hS, hSc, _, _, _⟩
      have hS_le : S ≤ M.erase a := le_trans (by rw [hS]; exact Multiset.le_add_right _ _) hM1_le
      have h1 := minSum_le_submultiset_sum0 hS_le hSc
      have h2 : S.sum ≤ (M1.erase a).sum := by rw [hS, Multiset.sum_add]; exact Nat.le_add_right _ _
      have h3 : (M1.erase a).sum ≤ M1.sum := by
        have hce := Multiset.cons_erase ha1; conv_rhs => rw [← hce, Multiset.sum_cons]
        exact Nat.le_add_left _ _
      exact le_trans (le_trans h1 h2) h3
    · have hM2_ne : M2 ≠ 0 := by
        intro h20; rw [h20, add_zero] at hsp; rw [hsp] at hk_lt; exact hk_lt hker
      rcases Multiset.exists_mem_of_ne_zero hM2_ne with ⟨x, hx⟩
      have hk_eq : k = M1.card := by
        rw [Multiset.card_erase_of_mem ha1, Nat.pred_eq_sub_one] at hk_lt
        clear * - hk1 hk_lt; omega
      set S := x ::ₘ M1.erase a
      have hS_le : S ≤ M.erase a := by
        have h1 : M.erase a = M1.erase a + M2 := by rw [← hsp, Multiset.erase_add_left_pos _ ha1]
        rw [h1, ← Multiset.cons_erase hx, Multiset.add_cons]
        exact Multiset.cons_le_cons x (Multiset.le_add_right _ _)
      have hSc : S.card = k := by
        rw [Multiset.card_cons, Multiset.card_erase_of_mem ha1, Nat.pred_eq_sub_one, hk_eq]
        have := Multiset.card_pos_iff_exists_mem.mpr ⟨a, ha1⟩; clear * - this; omega
      have h1 := minSum_le_submultiset_sum0 hS_le hSc
      have hx_le : x ≤ a := hmax x (by rw [← hsp]; exact Multiset.mem_add.mpr (Or.inr hx))
      have hSs : S.sum ≤ M1.sum := by
        have h2 : M1.sum = a + (M1.erase a).sum := by rw [← Multiset.sum_cons, Multiset.cons_erase ha1]
        simp only [S, Multiset.sum_cons]; clear * - h2 hx_le; omega
      exact le_trans h1 hSs

/-- Convenience wrapper for `h3_s2_m1_driver` when `(A2 + B2).count 1 = 1` (handles `A2 = 0` and
    `B2 = 0` via singleton stars and `A2 ≠ 0 ∧ B2 ≠ 0` via `edgeAt_of_r_scaled_one`). -/

private lemma h3_s2_n1_m1_call {d p q s mx my r : ℕ} {X Y A B_sc A1 A2 B1 B2 : Multiset ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hr3 : 3 ≤ r) (hmx3 : 3 ≤ mx) (hmy3 : 3 ≤ my)
    (hX_sum : X.sum = d) (hY_sum : Y.sum = d) (hXY_pq : X.card + Y.card = p + q)
    (hX_eq : X = mx ::ₘ 2 ::ₘ A.map (r * ·)) (hY_eq : Y = my ::ₘ B_sc.map (r * ·))
    (hA_split : A1 + A2 = A) (hB_split : B1 + B2 = B_sc)
    (hA_pos : ∀ a ∈ A, 1 ≤ a) (hB_pos : ∀ b ∈ B_sc, 1 ≤ b)
    (hcard1 : A1.card + B1.card = p - 2)
    (hD_lo : (4 : ℤ) - (my : ℤ) ≤ (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ)))
    (hD_hi : (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ)) ≤ (mx : ℤ))
    (hD_ne_tie : (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ)) ≠ (mx : ℤ) - (my : ℤ) + 2)
    (h1_mem : 1 ∈ A2 + B2) (h1_cnt : (A2 + B2).count 1 ≤ 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = X ∧ fullCycleType z = Y ∧
      x * y * z = 1 ∧ Transitive x y z := by
  refine h3_s2_m1_driver hd_eq hp4 hpq hr3 hmx3 hmy3 hX_sum hY_sum hXY_pq hX_eq hY_eq
    hA_split hB_split hA_pos hB_pos hcard1 hD_lo hD_hi hD_ne_tie ?_
  intro d2 w2 v2 hw2 hv2 hne2 hsumB hsumC
  by_cases hA20 : A2 = 0
  · subst hA20; simp only [Multiset.map_zero, Multiset.sum_zero, add_zero] at hsumB ⊢; subst hsumB
    have hB2_ne : B2 ≠ 0 := by intro h0; subst h0; simp at hsumC; exact hne2 hsumC.symm
    exact singleton_star_edgeAt hv2 (by simpa using hB2_ne) (fun y hy => by
      rcases Multiset.mem_map.mp hy with ⟨b, hb, rfl⟩
      have := Nat.mul_le_mul hr3 (hB_pos b (by rw [← hB_split]; exact Multiset.mem_add.mpr (Or.inr hb)))
      clear * - this; omega) hsumC
  · by_cases hB20 : B2 = 0
    · subst hB20; simp only [Multiset.map_zero, Multiset.sum_zero, add_zero] at hsumC ⊢; subst hsumC
      exact edgeAt_symm (singleton_star_edgeAt hw2 (by simpa using hA20) (fun x hx => by
        rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩
        have := Nat.mul_le_mul hr3 (hA_pos a (by rw [← hA_split]; exact Multiset.mem_add.mpr (Or.inr ha)))
        clear * - this; omega) hsumB)
    · exact edgeAt_of_r_scaled_one (by clear * - hr3; omega) hw2 hv2 hne2 hA20 hB20
        (fun a ha => hA_pos a (by rw [← hA_split]; exact Multiset.mem_add.mpr (Or.inr ha)))
        (fun b hb => hB_pos b (by rw [← hB_split]; exact Multiset.mem_add.mpr (Or.inr hb)))
        hsumB hsumC h1_mem h1_cnt

/-- Tie-breaker for Stratum 2 `1 ≤ n1 ≤ p - 1`: given a balanced-1 `M1` split hitting `D = D_tie`
    (`A2.sum = B2.sum`, `A2r + B2r = {1}`), closes via same-split alt-glue, 1-swaps, `1`-swaps,
    transfers, `h3_s2_m1_2inX2_driver`, or `h3_s2_alt_xy`. -/

private lemma h3_s2_n1_break_tie {d p q s mx my r : ℕ}
    {X Y A B_sc A1r A1f A2r A2f B1r B1f B2r B2f : Multiset ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hr3 : 3 ≤ r) (hr_odd : Odd r) (hmx3 : 3 ≤ mx) (hmy3 : 3 ≤ my)
    (hX_sum : X.sum = d) (hY_sum : Y.sum = d) (hXY_pq : X.card + Y.card = p + q)
    (hX_eq : X = mx ::ₘ 2 ::ₘ A.map (r * ·)) (hY_eq : Y = my ::ₘ B_sc.map (r * ·))
    (hA_card : 2 ≤ A.card) (hB_card : 3 ≤ B_sc.card)
    (hA_pos : ∀ a ∈ A, 1 ≤ a) (hB_pos : ∀ b ∈ B_sc, 1 ≤ b)
    (hA_le_mx : ∀ a ∈ A, r * a ≤ mx) (hB_le_my : ∀ b ∈ B_sc, r * b ≤ my)
    (hA_sp : (A1r + A1f) + (A2r + A2f) = A) (hB_sp : (B1r + B1f) + (B2r + B2f) = B_sc)
    (hA1r_1 : ∀ x ∈ A1r, x = 1) (hB1r_1 : ∀ y ∈ B1r, y = 1)
    (h2r_1 : A2r + B2r = {1})
    (hA1f_2 : ∀ x ∈ A1f, 2 ≤ x) (hA2f_2 : ∀ x ∈ A2f, 2 ≤ x)
    (hB1f_2 : ∀ y ∈ B1f, 2 ≤ y) (hB2f_2 : ∀ y ∈ B2f, 2 ≤ y)
    (hcard1 : (A1r + A1f).card + (B1r + B1f).card = p - 2)
    (htie : (A2r + A2f).sum = (B2r + B2f).sum)
    (hnot_Alt : ¬ (∃ a_g b_g : ℕ, ∃ A_f A_r B_f B_r : Multiset ℕ,
      a_g ∈ A ∧ (∀ a ∈ A, a ≤ a_g) ∧ b_g ∈ B_sc ∧ (∀ b ∈ B_sc, b ≤ b_g) ∧
      A_f + A_r = A.erase a_g ∧ B_f + B_r = B_sc.erase b_g ∧ A_r + B_r = {1} ∧
      (if r * b_g = 3 then (1 : ℤ) else -(((r * b_g - 4) / r : ℕ) : ℤ)) ≤
        (((B_f.sort (· ≤ ·)).drop ((B_f.sort (· ≤ ·)).length - ((p - 2) - ((p - 2) - B_f.card)))).sum : ℤ) -
        (((A_f.sort (· ≤ ·)).take ((p - 2) - B_f.card)).sum : ℤ) ∧
      (((B_f.sort (· ≤ ·)).take ((p - 2) - min A_f.card (p - 2))).sum : ℤ) -
        (((A_f.sort (· ≤ ·)).drop ((A_f.sort (· ≤ ·)).length - min A_f.card (p - 2))).sum : ℤ) ≤ (a_g : ℤ))) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = X ∧ fullCycleType z = Y ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set A1 := A1r + A1f; set A2 := A2r + A2f; set B1 := B1r + B1f; set B2 := B2r + B2f
  have hmap_sum : ∀ S : Multiset ℕ, (S.map (r * ·)).sum = r * S.sum := fun S => by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih, mul_add]
  have hXc : X.card = A.card + 2 := by rw [hX_eq]; simp
  have hYc : Y.card = B_sc.card + 1 := by rw [hY_eq]; simp
  have hAB_sum_card : A.card + B_sc.card = p + q - 3 := by clear * - hXc hYc hXY_pq hp4; omega
  have hD_tie : (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ)) = (mx : ℤ) - (my : ℤ) + 2 := by
    have hXs : X.sum = mx + 2 + r * A1.sum + r * A2.sum := by
      rw [hX_eq, ← hA_sp]; simp only [Multiset.sum_cons, Multiset.map_add, Multiset.sum_add, hmap_sum]; ring
    have hYs : Y.sum = my + r * B1.sum + r * B2.sum := by
      rw [hY_eq, ← hB_sp]; simp only [Multiset.sum_cons, Multiset.map_add, Multiset.sum_add, hmap_sum]; ring
    have heq : (mx : ℤ) + 2 + (r : ℤ) * (A1.sum : ℤ) + (r : ℤ) * (A2.sum : ℤ) =
        (my : ℤ) + (r : ℤ) * (B1.sum : ℤ) + (r : ℤ) * (B2.sum : ℤ) := by
      exact_mod_cast (show mx + 2 + r * A1.sum + r * A2.sum = my + r * B1.sum + r * B2.sum by rw [← hXs, ← hYs, hX_sum, hY_sum])
    have htieZ : (A2.sum : ℤ) = (B2.sum : ℤ) := by exact_mod_cast htie
    rw [htieZ] at heq; rw [mul_sub]; linarith only [heq]
  have hgcd_of_1 : ∀ {U V : Multiset ℕ}, 1 ∈ U + V →
      (mx ::ₘ U.map (r * ·) + (my ::ₘ V.map (r * ·))).gcd = 1 := by
    intro U V h1mem
    refine Nat.dvd_one.mp ?_
    set G := (mx ::ₘ U.map (r * ·) + (my ::ₘ V.map (r * ·))).gcd
    have hG_mx : G ∣ mx := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
    have hG_my : G ∣ my := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
    have hG_r : G ∣ r := by
      rcases Multiset.mem_add.mp h1mem with h1A | h1B
      · exact Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_map.mpr ⟨1, h1A, mul_one r⟩))))
      · exact Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem (Multiset.mem_map.mpr ⟨1, h1B, mul_one r⟩))))
    have hG_2 : G ∣ 2 := by
      have h2eq : ((2 : ℕ) : ℤ) = (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ)) + (my : ℤ) - (mx : ℤ) := by
        change (2 : ℤ) = _; linarith only [hD_tie]
      have h2dvd : (G : ℤ) ∣ ((2 : ℕ) : ℤ) := by
        rw [h2eq]
        exact dvd_sub (dvd_add (dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr hG_r) _) (Int.ofNat_dvd.mpr hG_my))
          (Int.ofNat_dvd.mpr hG_mx)
      exact Int.ofNat_dvd.mp h2dvd
    have hcop_2r : Nat.gcd 2 r = 1 := by rcases hr_odd with ⟨m, rfl⟩; simp [Nat.gcd_comm]
    rw [← hcop_2r]; exact Nat.dvd_gcd hG_2 hG_r
  have h2r_cases : (A2r = {1} ∧ B2r = 0) ∨ (A2r = 0 ∧ B2r = {1}) := by
    have hle : A2r ≤ {1} := by rw [← h2r_1]; exact Multiset.le_add_right _ _
    rcases Multiset.le_singleton.mp hle with h0 | h1
    · right; rw [h0, zero_add] at h2r_1; exact ⟨h0, h2r_1⟩
    · left; rw [h1] at h2r_1
      exact ⟨h1, by have := congrArg Multiset.card h2r_1; simpa using this⟩
  have hA2f_ne : A2f ≠ 0 := by
    intro h0
    rcases h2r_cases with ⟨hA2r, hB2r⟩ | ⟨hA2r, hB2r⟩
    · dsimp only [A2, B2] at htie; rw [hA2r, hB2r, h0] at htie; simp only [add_zero, zero_add, Multiset.sum_singleton] at htie
      have hB2f_ne : B2f ≠ 0 := fun hb0 => by rw [hb0] at htie; simp at htie
      rcases Multiset.exists_mem_of_ne_zero hB2f_ne with ⟨y, hy⟩
      have hy2 : 2 ≤ y := hB2f_2 y hy
      have hle : y ≤ B2f.sum := by
        rw [← Multiset.cons_erase hy, Multiset.sum_cons]; exact Nat.le_add_right _ _
      clear * - htie hy2 hle; omega
    · dsimp only [A2, B2] at htie; rw [hA2r, hB2r, h0] at htie
      simp only [Multiset.sum_add, Multiset.sum_singleton, Multiset.sum_zero, zero_add] at htie
      clear * - htie; omega
  have hB2f_ne : B2f ≠ 0 := by
    intro h0
    rcases h2r_cases with ⟨hA2r, hB2r⟩ | ⟨hA2r, hB2r⟩
    · dsimp only [A2, B2] at htie; rw [hA2r, hB2r, h0] at htie
      simp only [Multiset.sum_add, Multiset.sum_singleton, Multiset.sum_zero, zero_add] at htie
      clear * - htie; omega
    · dsimp only [A2, B2] at htie; rw [hA2r, hB2r, h0] at htie; simp only [add_zero, zero_add, Multiset.sum_singleton] at htie
      rcases Multiset.exists_mem_of_ne_zero hA2f_ne with ⟨x, hx⟩
      have hx2 : 2 ≤ x := hA2f_2 x hx
      have hle : x ≤ A2f.sum := by rw [← Multiset.cons_erase hx, Multiset.sum_cons]; exact Nat.le_add_right _ _
      clear * - htie hx2 hle; omega
  have hA2_cnt1 : (A2 + B2).count 1 = 1 := by
    have h1 : A2 + B2 = (A2r + B2r) + (A2f + B2f) := by simp only [A2, B2]; abel
    rw [h1, h2r_1, Multiset.count_add, Multiset.count_singleton_self]
    have h0 : (A2f + B2f).count 1 = 0 := Multiset.count_eq_zero.mpr (fun hm => by
      rcases Multiset.mem_add.mp hm with h | h
      · have h_o := hA2f_2 1 h; clear * - h_o; omega
      · have h_o := hB2f_2 1 h; clear * - h_o; omega)
    rw [h0]
  -- Move 0: Same `(A1, B1)` alt-glue with any `ag ∈ A2f, bg ∈ B2f`!
  by_cases hM0 : ∃ ag ∈ A2f, ∃ bg ∈ B2f,
      (4 : ℤ) - (r : ℤ) * (bg : ℤ) ≤ (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ)) ∧
      (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ)) ≤ (r : ℤ) * (ag : ℤ)
  · rcases hM0 with ⟨ag, hag, bg, hbg, hlo, hhi⟩
    have hagA : ag ∈ A := by rw [← hA_sp]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inr hag)))
    have hbgB : bg ∈ B_sc := by rw [← hB_sp]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inr hbg)))
    have hA_er : A1 + (A2r + A2f.erase ag) = A.erase ag := by
      rw [← hA_sp, Multiset.erase_add_right_pos A1 (Multiset.mem_add.mpr (Or.inr hag)),
        Multiset.erase_add_right_pos A2r hag]
    have hB_er : B1 + (B2r + B2f.erase bg) = B_sc.erase bg := by
      rw [← hB_sp, Multiset.erase_add_right_pos B1 (Multiset.mem_add.mpr (Or.inr hbg)),
        Multiset.erase_add_right_pos B2r hbg]
    have hX_alt : X = (r * ag) ::ₘ mx ::ₘ 2 ::ₘ (A.erase ag).map (r * ·) := by
      conv_lhs => rw [hX_eq, ← Multiset.cons_erase hagA, Multiset.map_cons, Multiset.cons_swap 2 (r * ag), Multiset.cons_swap mx (r * ag)]
    have hY_alt : Y = (r * bg) ::ₘ my ::ₘ (B_sc.erase bg).map (r * ·) := by
      conv_lhs => rw [hY_eq, ← Multiset.cons_erase hbgB, Multiset.map_cons, Multiset.cons_swap my (r * bg)]
    have h1_in : 1 ∈ (A2r + A2f.erase ag) + (B2r + B2f.erase bg) := by
      have heq : (A2r + A2f.erase ag) + (B2r + B2f.erase bg) = (A2r + B2r) + (A2f.erase ag + B2f.erase bg) := by abel
      rw [heq, h2r_1]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self 1))
    exact h3_s2_alt_driver hd_eq hp4 hr3 hmx3 hmy3 (by have h_o := hA2f_2 ag hag; clear * - h_o; omega)
      (by have h_o := hB2f_2 bg hbg; clear * - h_o; omega) hX_sum hY_sum hXY_pq hX_alt hY_alt hA_er hB_er
      (fun a ha => hA_pos a (Multiset.mem_of_mem_erase ha))
      (fun b hb => hB_pos b (Multiset.mem_of_mem_erase hb)) hcard1 hlo hhi (hgcd_of_1 h1_in)
  -- Move 1: 1-swap in `A_f` or `B_f`!
  have hswapA : ∀ (x1 x2 : ℕ), x1 ∈ A1f → x2 ∈ A2f → x1 ≠ x2 →
      (4 : ℤ) - (my : ℤ) ≤ (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ) + (x1 : ℤ) - (x2 : ℤ)) →
      (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ) + (x1 : ℤ) - (x2 : ℤ)) ≤ (mx : ℤ) →
      ∃ x y z : Perm (Fin d), fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = X ∧ fullCycleType z = Y ∧ x * y * z = 1 ∧ Transitive x y z := by
    intro x1 x2 hx1 hx2 hne hlo hhi
    set A1' := A1r + (x2 ::ₘ A1f.erase x1)
    set A2' := A2r + (x1 ::ₘ A2f.erase x2)
    have hsp' : A1' + A2' = A := by
      rw [← hA_sp]
      have h1 : x1 ::ₘ A1f.erase x1 + (x2 ::ₘ A2f.erase x2) = A1f + A2f := by
        rw [Multiset.cons_erase hx1, Multiset.cons_erase hx2]
      have h2 : (x2 ::ₘ A1f.erase x1) + (x1 ::ₘ A2f.erase x2) = A1f + A2f := by
        rw [← h1]; simp only [Multiset.cons_add, Multiset.add_cons, Multiset.cons_swap x2 x1]
      calc A1' + A2' = (A1r + A2r) + ((x2 ::ₘ A1f.erase x1) + (x1 ::ₘ A2f.erase x2)) := by dsimp only [A1', A2']; abel
        _ = (A1r + A2r) + (A1f + A2f) := by rw [h2]
        _ = A1 + A2 := by dsimp only [A1, A2]; abel
    have hA1'_sum : (A1'.sum : ℤ) = (A1.sum : ℤ) - (x1 : ℤ) + (x2 : ℤ) := by
      have h1 : A1f.sum = x1 + (A1f.erase x1).sum := by rw [← Multiset.sum_cons, Multiset.cons_erase hx1]
      simp only [A1', A1, Multiset.sum_add, Multiset.sum_cons]; clear * - h1; omega
    have hcard1' : A1'.card + B1.card = p - 2 := by
      have hc : (x2 ::ₘ A1f.erase x1).card = A1f.card := by
        rw [Multiset.card_cons, Multiset.card_erase_of_mem hx1, Nat.pred_eq_sub_one]
        have := Multiset.card_pos_iff_exists_mem.mpr ⟨x1, hx1⟩; clear * - this; omega
      simp only [A1', A1, Multiset.card_add, hc] at hcard1 ⊢; exact hcard1
    have hdiff_eq : (B1.sum : ℤ) - (A1'.sum : ℤ) = (B1.sum : ℤ) - (A1.sum : ℤ) + (x1 : ℤ) - (x2 : ℤ) := by
      linarith only [hA1'_sum]
    have hcnt1' : (A2' + B2).count 1 = 1 := by
      have h1 : A2' + B2 = (A2r + B2r) + ((x1 ::ₘ A2f.erase x2) + B2f) := by dsimp only [A2', B2]; abel
      rw [h1, h2r_1, Multiset.count_add, Multiset.count_singleton_self]
      have h0 : ((x1 ::ₘ A2f.erase x2) + B2f).count 1 = 0 := Multiset.count_eq_zero.mpr (fun hm => by
        rcases Multiset.mem_add.mp hm with h | h
        · rcases Multiset.mem_cons.mp h with rfl | h'
          · have h_o := hA1f_2 1 hx1; clear * - h_o; omega
          · have h_o := hA2f_2 1 (Multiset.mem_of_mem_erase h'); clear * - h_o; omega
        · have h_o := hB2f_2 1 h; clear * - h_o; omega)
      rw [h0]
    refine h3_s2_n1_m1_call hd_eq hp4 hpq hr3 hmx3 hmy3 hX_sum hY_sum hXY_pq hX_eq hY_eq
      hsp' hB_sp hA_pos hB_pos hcard1' (by rw [hdiff_eq]; exact hlo) (by rw [hdiff_eq]; exact hhi)
      (by rw [hdiff_eq]; intro h
          have hexp : (r : ℤ) * ((x1 : ℤ) - (x2 : ℤ)) =
              (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ) + (x1 : ℤ) - (x2 : ℤ)) -
              (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ)) := by ring
          have h0 : (r : ℤ) * ((x1 : ℤ) - (x2 : ℤ)) = 0 := by linarith only [hexp, h, hD_tie]
          rcases mul_eq_zero.mp h0 with hr0 | hx0
          · clear * - hr3 hr0; omega
          · exact hne (by clear * - hx0; omega))
      (Multiset.count_pos.mp (by clear * - hcnt1'; omega)) (by clear * - hcnt1'; omega)
  have hswapB : ∀ (y1 y2 : ℕ), y1 ∈ B1f → y2 ∈ B2f → y1 ≠ y2 →
      (4 : ℤ) - (my : ℤ) ≤ (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ) + (y2 : ℤ) - (y1 : ℤ)) →
      (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ) + (y2 : ℤ) - (y1 : ℤ)) ≤ (mx : ℤ) →
      ∃ x y z : Perm (Fin d), fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = X ∧ fullCycleType z = Y ∧ x * y * z = 1 ∧ Transitive x y z := by
    intro y1 y2 hy1 hy2 hne hlo hhi
    set B1' := B1r + (y2 ::ₘ B1f.erase y1)
    set B2' := B2r + (y1 ::ₘ B2f.erase y2)
    have hsp' : B1' + B2' = B_sc := by
      rw [← hB_sp]
      have h1 : y1 ::ₘ B1f.erase y1 + (y2 ::ₘ B2f.erase y2) = B1f + B2f := by
        rw [Multiset.cons_erase hy1, Multiset.cons_erase hy2]
      have h2 : (y2 ::ₘ B1f.erase y1) + (y1 ::ₘ B2f.erase y2) = B1f + B2f := by
        rw [← h1]; simp only [Multiset.cons_add, Multiset.add_cons, Multiset.cons_swap y2 y1]
      calc B1' + B2' = (B1r + B2r) + ((y2 ::ₘ B1f.erase y1) + (y1 ::ₘ B2f.erase y2)) := by dsimp only [B1', B2']; abel
        _ = (B1r + B2r) + (B1f + B2f) := by rw [h2]
        _ = B1 + B2 := by dsimp only [B1, B2]; abel
    have hB1'_sum : (B1'.sum : ℤ) = (B1.sum : ℤ) - (y1 : ℤ) + (y2 : ℤ) := by
      have h1 : B1f.sum = y1 + (B1f.erase y1).sum := by rw [← Multiset.sum_cons, Multiset.cons_erase hy1]
      simp only [B1', B1, Multiset.sum_add, Multiset.sum_cons]; clear * - h1; omega
    have hcard1' : A1.card + B1'.card = p - 2 := by
      have hc : (y2 ::ₘ B1f.erase y1).card = B1f.card := by
        rw [Multiset.card_cons, Multiset.card_erase_of_mem hy1, Nat.pred_eq_sub_one]
        have := Multiset.card_pos_iff_exists_mem.mpr ⟨y1, hy1⟩; clear * - this; omega
      simp only [B1', B1, Multiset.card_add, hc] at hcard1 ⊢; exact hcard1
    have hdiff_eq : (B1'.sum : ℤ) - (A1.sum : ℤ) = (B1.sum : ℤ) - (A1.sum : ℤ) + (y2 : ℤ) - (y1 : ℤ) := by
      linarith only [hB1'_sum]
    have hcnt1' : (A2 + B2').count 1 = 1 := by
      have h1 : A2 + B2' = (A2r + B2r) + (A2f + (y1 ::ₘ B2f.erase y2)) := by dsimp only [A2, B2']; abel
      rw [h1, h2r_1, Multiset.count_add, Multiset.count_singleton_self]
      have h0 : (A2f + (y1 ::ₘ B2f.erase y2)).count 1 = 0 := Multiset.count_eq_zero.mpr (fun hm => by
        rcases Multiset.mem_add.mp hm with h | h
        · have h_o := hA2f_2 1 h; clear * - h_o; omega
        · rcases Multiset.mem_cons.mp h with rfl | h'
          · have h_o := hB1f_2 1 hy1; clear * - h_o; omega
          · have h_o := hB2f_2 1 (Multiset.mem_of_mem_erase h'); clear * - h_o; omega)
      rw [h0]
    refine h3_s2_n1_m1_call hd_eq hp4 hpq hr3 hmx3 hmy3 hX_sum hY_sum hXY_pq hX_eq hY_eq
      hA_sp hsp' hA_pos hB_pos hcard1' (by rw [hdiff_eq]; exact hlo) (by rw [hdiff_eq]; exact hhi)
      (by rw [hdiff_eq]; intro h
          have hexp : (r : ℤ) * ((y2 : ℤ) - (y1 : ℤ)) =
              (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ) + (y2 : ℤ) - (y1 : ℤ)) -
              (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ)) := by ring
          have h0 : (r : ℤ) * ((y2 : ℤ) - (y1 : ℤ)) = 0 := by linarith only [hexp, h, hD_tie]
          rcases mul_eq_zero.mp h0 with hr0 | hy0
          · clear * - hr3 hr0; omega
          · exact hne (by clear * - hy0; omega))
      (Multiset.count_pos.mp (by clear * - hcnt1'; omega)) (by clear * - hcnt1'; omega)
  by_cases hltA : ∃ x1 ∈ A1f, ∃ x2 ∈ A2f, x1 < x2
  · rcases hltA with ⟨x1, hx1, x2, hx2, hlt⟩
    have hx2_le : r * x2 ≤ mx := hA_le_mx x2 (by rw [← hA_sp]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inr hx2))))
    have hx1_ge : 6 ≤ r * x1 := by have := Nat.mul_le_mul hr3 (hA1f_2 x1 hx1); clear * - this; omega
    have hexp : (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ) + (x1 : ℤ) - (x2 : ℤ)) =
        (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ)) + (r : ℤ) * (x1 : ℤ) - (r : ℤ) * (x2 : ℤ) := by ring
    exact hswapA x1 x2 hx1 hx2 (ne_of_lt hlt)
      (by have h1 : (r : ℤ) * (x2 : ℤ) ≤ (mx : ℤ) := by exact_mod_cast hx2_le
          have h2 : (6 : ℤ) ≤ (r : ℤ) * (x1 : ℤ) := by exact_mod_cast hx1_ge
          linarith only [hexp, hD_tie, h1, h2])
      (by have h1 : (r : ℤ) * (x1 : ℤ) < (r : ℤ) * (x2 : ℤ) := by nlinarith only [hr3, hlt]
          linarith only [hexp, hD_tie, h1, hmy3])
  by_cases hltB : ∃ y1 ∈ B1f, ∃ y2 ∈ B2f, y1 < y2
  · rcases hltB with ⟨y1, hy1, y2, hy2, hlt⟩
    have hy2_le : r * y2 ≤ my := hB_le_my y2 (by rw [← hB_sp]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inr hy2))))
    have hy1_ge : 6 ≤ r * y1 := by have := Nat.mul_le_mul hr3 (hB1f_2 y1 hy1); clear * - this; omega
    have hexp : (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ) + (y2 : ℤ) - (y1 : ℤ)) =
        (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ)) + (r : ℤ) * (y2 : ℤ) - (r : ℤ) * (y1 : ℤ) := by ring
    exact hswapB y1 y2 hy1 hy2 (ne_of_lt hlt)
      (by have h1 : (r : ℤ) * (y1 : ℤ) < (r : ℤ) * (y2 : ℤ) := by nlinarith only [hr3, hlt]
          linarith only [hexp, hD_tie, h1, hmx3])
      (by have h1 : (r : ℤ) * (y2 : ℤ) ≤ (my : ℤ) := by exact_mod_cast hy2_le
          have h2 : (6 : ℤ) ≤ (r : ℤ) * (y1 : ℤ) := by exact_mod_cast hy1_ge
          linarith only [hexp, hD_tie, h1, h2])
  by_cases hgtA : ∃ x1 ∈ A1f, ∃ x2 ∈ A2f, x2 < x1 ∧ r * x1 ≤ my - 2 + r * x2
  · rcases hgtA with ⟨x1, hx1, x2, hx2, hlt, hbd⟩
    have hexp : (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ) + (x1 : ℤ) - (x2 : ℤ)) =
        (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ)) + (r : ℤ) * (x1 : ℤ) - (r : ℤ) * (x2 : ℤ) := by ring
    exact hswapA x1 x2 hx1 hx2 (ne_of_gt hlt)
      (by have h1 : (r : ℤ) * (x2 : ℤ) < (r : ℤ) * (x1 : ℤ) := by nlinarith only [hr3, hlt]
          linarith only [hexp, hD_tie, h1, hmx3])
      (by have h1 : (r : ℤ) * (x1 : ℤ) ≤ (my : ℤ) - 2 + (r : ℤ) * (x2 : ℤ) := by
            have h1' : ((r * x1 : ℕ) : ℤ) ≤ ((my - 2 + r * x2 : ℕ) : ℤ) := by exact_mod_cast hbd
            rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul] at h1'; clear * - h1' hmy3; omega
          linarith only [hexp, hD_tie, h1])
  by_cases hgtB : ∃ y1 ∈ B1f, ∃ y2 ∈ B2f, y2 < y1 ∧ r * y1 ≤ mx - 2 + r * y2
  · rcases hgtB with ⟨y1, hy1, y2, hy2, hlt, hbd⟩
    have hexp : (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ) + (y2 : ℤ) - (y1 : ℤ)) =
        (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ)) + (r : ℤ) * (y2 : ℤ) - (r : ℤ) * (y1 : ℤ) := by ring
    exact hswapB y1 y2 hy1 hy2 (ne_of_gt hlt)
      (by have h1 : (r : ℤ) * (y1 : ℤ) ≤ (mx : ℤ) - 2 + (r : ℤ) * (y2 : ℤ) := by
            have h1' : ((r * y1 : ℕ) : ℤ) ≤ ((mx - 2 + r * y2 : ℕ) : ℤ) := by exact_mod_cast hbd
            rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul] at h1'; clear * - h1' hmx3; omega
          linarith only [hexp, hD_tie, h1])
      (by have h1 : (r : ℤ) * (y2 : ℤ) < (r : ℤ) * (y1 : ℤ) := by nlinarith only [hr3, hlt]
          linarith only [hexp, hD_tie, h1, hmy3])
  -- Move 2: Swap `1 ∈ A1r` with `1 ∈ B2r` (or `1 ∈ B1r` with `1 ∈ A2r`)!
  by_cases hM2a : 1 ∈ A1r ∧ B2r = {1} ∧ 2 * r + 2 ≤ my
  · rcases hM2a with ⟨h1A1, hB2r_eq, hmy_ge⟩
    have hA2r0 : A2r = 0 := by
      rcases h2r_cases with ⟨_, h0⟩ | ⟨h0, _⟩
      · exfalso; rw [hB2r_eq] at h0; exact Multiset.singleton_ne_zero 1 h0
      · exact h0
    set A1' := A1r.erase 1 + A1f; set A2' := {1} + A2f
    set B1' := (1 ::ₘ B1r) + B1f; set B2' := B2f
    have hAsp' : A1' + A2' = A := by
      dsimp only [A1, A2] at hA_sp; rw [← hA_sp, hA2r0, zero_add]
      have h1 : A1r.erase 1 + {1} = A1r := by rw [add_comm, Multiset.singleton_add, Multiset.cons_erase h1A1]
      calc A1' + A2' = (A1r.erase 1 + {1}) + (A1f + A2f) := by dsimp only [A1', A2']; abel
        _ = A1r + (A1f + A2f) := by rw [h1]
        _ = (A1r + A1f) + A2f := by abel
    have hBsp' : B1' + B2' = B_sc := by
      dsimp only [B1, B2] at hB_sp; rw [← hB_sp, hB2r_eq]
      calc B1' + B2' = (B1r + {1}) + (B1f + B2f) := by dsimp only [B1', B2']; rw [add_comm B1r {1}, Multiset.singleton_add]; abel
        _ = (B1r + B1f) + ({1} + B2f) := by abel
    have hdiff' : (B1'.sum : ℤ) - (A1'.sum : ℤ) = (B1.sum : ℤ) - (A1.sum : ℤ) + 2 := by
      have h1 : A1r.sum = 1 + (A1r.erase 1).sum := by rw [← Multiset.sum_cons, Multiset.cons_erase h1A1]
      simp only [A1', B1', A1, B1, Multiset.sum_add, Multiset.sum_cons, Nat.cast_add, Nat.cast_one]
      rw [h1, Nat.cast_add, Nat.cast_one]; ring
    have hcard1' : A1'.card + B1'.card = p - 2 := by
      have hcA : A1r.card = 1 + (A1r.erase 1).card := by
        rw [Multiset.card_erase_of_mem h1A1, Nat.pred_eq_sub_one]
        have := Multiset.card_pos_iff_exists_mem.mpr ⟨1, h1A1⟩; clear * - this; omega
      simp only [A1', B1', A1, B1, Multiset.card_add, Multiset.card_cons] at hcard1 ⊢; clear * - hcard1 hcA; omega
    have hcnt1' : (A2' + B2').count 1 = 1 := by
      have h1 : A2' + B2' = {1} + (A2f + B2f) := by dsimp only [A2', B2']; abel
      rw [h1, Multiset.count_add, Multiset.count_singleton_self]
      have h0 : (A2f + B2f).count 1 = 0 := Multiset.count_eq_zero.mpr (fun hm => by
        rcases Multiset.mem_add.mp hm with h | h
        · have h_o := hA2f_2 1 h; clear * - h_o; omega
        · have h_o := hB2f_2 1 h; clear * - h_o; omega)
      rw [h0]
    have hexp : (r : ℤ) * ((B1'.sum : ℤ) - (A1'.sum : ℤ)) = (mx : ℤ) - (my : ℤ) + 2 + 2 * (r : ℤ) := by
      rw [hdiff', mul_add, hD_tie]; ring
    refine h3_s2_n1_m1_call hd_eq hp4 hpq hr3 hmx3 hmy3 hX_sum hY_sum hXY_pq hX_eq hY_eq
      hAsp' hBsp' hA_pos hB_pos hcard1'
      (by rw [hexp]; clear * - hr3 hmx3; omega)
      (by rw [hexp]; clear * - hmy_ge; omega)
      (by rw [hexp]; clear * - hr3; omega)
      (Multiset.count_pos.mp (by clear * - hcnt1'; omega)) (by clear * - hcnt1'; omega)
  by_cases hM2b : 1 ∈ B1r ∧ A2r = {1} ∧ 2 * r + 2 ≤ mx
  · rcases hM2b with ⟨h1B1, hA2r_eq, hmx_ge⟩
    have hB2r0 : B2r = 0 := by
      rcases h2r_cases with ⟨_, h0⟩ | ⟨h0, _⟩
      · exact h0
      · exfalso; rw [hA2r_eq] at h0; exact Multiset.singleton_ne_zero 1 h0
    set A1' := (1 ::ₘ A1r) + A1f; set A2' := A2f
    set B1' := B1r.erase 1 + B1f; set B2' := {1} + B2f
    have hAsp' : A1' + A2' = A := by
      dsimp only [A1, A2] at hA_sp; rw [← hA_sp, hA2r_eq]
      calc A1' + A2' = (A1r + {1}) + (A1f + A2f) := by dsimp only [A1', A2']; rw [add_comm A1r {1}, Multiset.singleton_add]; abel
        _ = (A1r + A1f) + ({1} + A2f) := by abel
    have hBsp' : B1' + B2' = B_sc := by
      dsimp only [B1, B2] at hB_sp; rw [← hB_sp, hB2r0, zero_add]
      have h1 : B1r.erase 1 + {1} = B1r := by rw [add_comm, Multiset.singleton_add, Multiset.cons_erase h1B1]
      calc B1' + B2' = (B1r.erase 1 + {1}) + (B1f + B2f) := by dsimp only [B1', B2']; abel
        _ = B1r + (B1f + B2f) := by rw [h1]
        _ = (B1r + B1f) + B2f := by abel
    have hdiff' : (B1'.sum : ℤ) - (A1'.sum : ℤ) = (B1.sum : ℤ) - (A1.sum : ℤ) - 2 := by
      have h1 : B1r.sum = 1 + (B1r.erase 1).sum := by rw [← Multiset.sum_cons, Multiset.cons_erase h1B1]
      simp only [A1', B1', A1, B1, Multiset.sum_add, Multiset.sum_cons, Nat.cast_add, Nat.cast_one]
      rw [h1, Nat.cast_add, Nat.cast_one]; ring
    have hcard1' : A1'.card + B1'.card = p - 2 := by
      have hcB : B1r.card = 1 + (B1r.erase 1).card := by
        rw [Multiset.card_erase_of_mem h1B1, Nat.pred_eq_sub_one]
        have := Multiset.card_pos_iff_exists_mem.mpr ⟨1, h1B1⟩; clear * - this; omega
      simp only [A1', B1', A1, B1, Multiset.card_add, Multiset.card_cons] at hcard1 ⊢; clear * - hcard1 hcB; omega
    have hcnt1' : (A2' + B2').count 1 = 1 := by
      have h1 : A2' + B2' = {1} + (A2f + B2f) := by dsimp only [A2', B2']; abel
      rw [h1, Multiset.count_add, Multiset.count_singleton_self]
      have h0 : (A2f + B2f).count 1 = 0 := Multiset.count_eq_zero.mpr (fun hm => by
        rcases Multiset.mem_add.mp hm with h | h
        · have h_o := hA2f_2 1 h; clear * - h_o; omega
        · have h_o := hB2f_2 1 h; clear * - h_o; omega)
      rw [h0]
    have hexp : (r : ℤ) * ((B1'.sum : ℤ) - (A1'.sum : ℤ)) = (mx : ℤ) - (my : ℤ) + 2 - 2 * (r : ℤ) := by
      rw [hdiff', mul_sub, hD_tie]; ring
    refine h3_s2_n1_m1_call hd_eq hp4 hpq hr3 hmx3 hmy3 hX_sum hY_sum hXY_pq hX_eq hY_eq
      hAsp' hBsp' hA_pos hB_pos hcard1'
      (by rw [hexp]; clear * - hmx_ge; omega)
      (by rw [hexp]; clear * - hr3 hmy3; omega)
      (by rw [hexp]; clear * - hr3; omega)
      (Multiset.count_pos.mp (by clear * - hcnt1'; omega)) (by clear * - hcnt1'; omega)
  -- Move 3: Transfer `(x2 ∈ A2f, y1 ∈ B1f)` or `(y2 ∈ B2f, x1 ∈ A1f)`!
  by_cases hM3a : ∃ x2 ∈ A2f, ∃ y1 ∈ B1f, r * (x2 + y1) ≤ mx - 2
  · rcases hM3a with ⟨x2, hx2, y1, hy1, hbd⟩
    set A1' := A1r + (x2 ::ₘ A1f); set A2' := A2r + A2f.erase x2
    set B1' := B1r + B1f.erase y1; set B2' := B2r + (y1 ::ₘ B2f)
    have hAsp' : A1' + A2' = A := by
      rw [← hA_sp]
      have h1 : (x2 ::ₘ A1f) + A2f.erase x2 = A1f + A2f := by
        rw [Multiset.cons_add, add_comm A1f, ← Multiset.cons_add, Multiset.cons_erase hx2, add_comm]
      calc A1' + A2' = (A1r + A2r) + ((x2 ::ₘ A1f) + A2f.erase x2) := by dsimp only [A1', A2']; abel
        _ = (A1r + A2r) + (A1f + A2f) := by rw [h1]
        _ = A1 + A2 := by dsimp only [A1, A2]; abel
    have hBsp' : B1' + B2' = B_sc := by
      rw [← hB_sp]
      have h1 : B1f.erase y1 + (y1 ::ₘ B2f) = B1f + B2f := by
        rw [Multiset.add_cons, ← Multiset.cons_add, Multiset.cons_erase hy1]
      calc B1' + B2' = (B1r + B2r) + (B1f.erase y1 + (y1 ::ₘ B2f)) := by dsimp only [B1', B2']; abel
        _ = (B1r + B2r) + (B1f + B2f) := by rw [h1]
        _ = B1 + B2 := by dsimp only [B1, B2]; abel
    have hdiff' : (B1'.sum : ℤ) - (A1'.sum : ℤ) = (B1.sum : ℤ) - (A1.sum : ℤ) - (x2 : ℤ) - (y1 : ℤ) := by
      have h1 : B1f.sum = y1 + (B1f.erase y1).sum := by rw [← Multiset.sum_cons, Multiset.cons_erase hy1]
      simp only [A1', B1', A1, B1, Multiset.sum_add, Multiset.sum_cons, Nat.cast_add]
      rw [h1, Nat.cast_add]; ring
    have hcard1' : A1'.card + B1'.card = p - 2 := by
      have hc : B1f.card = 1 + (B1f.erase y1).card := by
        rw [Multiset.card_erase_of_mem hy1, Nat.pred_eq_sub_one]
        have := Multiset.card_pos_iff_exists_mem.mpr ⟨y1, hy1⟩; clear * - this; omega
      simp only [A1', B1', A1, B1, Multiset.card_add, Multiset.card_cons] at hcard1 ⊢; clear * - hcard1 hc; omega
    have hcnt1' : (A2' + B2').count 1 = 1 := by
      have h1 : A2' + B2' = (A2r + B2r) + (A2f.erase x2 + (y1 ::ₘ B2f)) := by dsimp only [A2', B2']; abel
      rw [h1, h2r_1, Multiset.count_add, Multiset.count_singleton_self]
      have h0 : (A2f.erase x2 + (y1 ::ₘ B2f)).count 1 = 0 := Multiset.count_eq_zero.mpr (fun hm => by
        rcases Multiset.mem_add.mp hm with h | h
        · have h_o := hA2f_2 1 (Multiset.mem_of_mem_erase h); clear * - h_o; omega
        · rcases Multiset.mem_cons.mp h with rfl | h'
          · have h_o := hB1f_2 1 hy1; clear * - h_o; omega
          · have h_o := hB2f_2 1 h'; clear * - h_o; omega)
      rw [h0]
    have hexp : (r : ℤ) * ((B1'.sum : ℤ) - (A1'.sum : ℤ)) = (mx : ℤ) - (my : ℤ) + 2 - (r : ℤ) * ((x2 : ℤ) + (y1 : ℤ)) := by
      rw [hdiff']; linarith only [hD_tie]
    have hbdZ : (r : ℤ) * ((x2 : ℤ) + (y1 : ℤ)) ≤ (mx : ℤ) - 2 := by
      have h1 : ((r * (x2 + y1) : ℕ) : ℤ) ≤ ((mx - 2 : ℕ) : ℤ) := by exact_mod_cast hbd
      rw [Nat.cast_mul, Nat.cast_add] at h1; clear * - h1 hmx3; omega
    have hpos_xy : 4 ≤ x2 + y1 := by have h_o1 := hA2f_2 x2 hx2; have h_o2 := hB1f_2 y1 hy1; clear * - h_o1 h_o2; omega
    refine h3_s2_n1_m1_call hd_eq hp4 hpq hr3 hmx3 hmy3 hX_sum hY_sum hXY_pq hX_eq hY_eq
      hAsp' hBsp' hA_pos hB_pos hcard1'
      (by rw [hexp]; linarith only [hbdZ])
      (by rw [hexp]; nlinarith only [hr3, hpos_xy, hmy3])
      (by rw [hexp]; nlinarith only [hr3, hpos_xy])
      (Multiset.count_pos.mp (by clear * - hcnt1'; omega)) (by clear * - hcnt1'; omega)
  by_cases hM3b : ∃ y2 ∈ B2f, ∃ x1 ∈ A1f, r * (x1 + y2) ≤ my - 2
  · rcases hM3b with ⟨y2, hy2, x1, hx1, hbd⟩
    set A1' := A1r + A1f.erase x1; set A2' := A2r + (x1 ::ₘ A2f)
    set B1' := B1r + (y2 ::ₘ B1f); set B2' := B2r + B2f.erase y2
    have hAsp' : A1' + A2' = A := by
      rw [← hA_sp]
      have h1 : A1f.erase x1 + (x1 ::ₘ A2f) = A1f + A2f := by
        rw [Multiset.add_cons, ← Multiset.cons_add, Multiset.cons_erase hx1]
      calc A1' + A2' = (A1r + A2r) + (A1f.erase x1 + (x1 ::ₘ A2f)) := by dsimp only [A1', A2']; abel
        _ = (A1r + A2r) + (A1f + A2f) := by rw [h1]
        _ = A1 + A2 := by dsimp only [A1, A2]; abel
    have hBsp' : B1' + B2' = B_sc := by
      rw [← hB_sp]
      have h1 : (y2 ::ₘ B1f) + B2f.erase y2 = B1f + B2f := by
        rw [Multiset.cons_add, add_comm B1f, ← Multiset.cons_add, Multiset.cons_erase hy2, add_comm]
      calc B1' + B2' = (B1r + B2r) + ((y2 ::ₘ B1f) + B2f.erase y2) := by dsimp only [B1', B2']; abel
        _ = (B1r + B2r) + (B1f + B2f) := by rw [h1]
        _ = B1 + B2 := by dsimp only [B1, B2]; abel
    have hdiff' : (B1'.sum : ℤ) - (A1'.sum : ℤ) = (B1.sum : ℤ) - (A1.sum : ℤ) + (x1 : ℤ) + (y2 : ℤ) := by
      have h1 : A1f.sum = x1 + (A1f.erase x1).sum := by rw [← Multiset.sum_cons, Multiset.cons_erase hx1]
      simp only [A1', B1', A1, B1, Multiset.sum_add, Multiset.sum_cons, Nat.cast_add]
      rw [h1, Nat.cast_add]; ring
    have hcard1' : A1'.card + B1'.card = p - 2 := by
      have hc : A1f.card = 1 + (A1f.erase x1).card := by
        rw [Multiset.card_erase_of_mem hx1, Nat.pred_eq_sub_one]
        have := Multiset.card_pos_iff_exists_mem.mpr ⟨x1, hx1⟩; clear * - this; omega
      simp only [A1', B1', A1, B1, Multiset.card_add, Multiset.card_cons] at hcard1 ⊢; clear * - hcard1 hc; omega
    have hcnt1' : (A2' + B2').count 1 = 1 := by
      have h1 : A2' + B2' = (A2r + B2r) + ((x1 ::ₘ A2f) + B2f.erase y2) := by dsimp only [A2', B2']; abel
      rw [h1, h2r_1, Multiset.count_add, Multiset.count_singleton_self]
      have h0 : ((x1 ::ₘ A2f) + B2f.erase y2).count 1 = 0 := Multiset.count_eq_zero.mpr (fun hm => by
        rcases Multiset.mem_add.mp hm with h | h
        · rcases Multiset.mem_cons.mp h with rfl | h'
          · have h_o := hA1f_2 1 hx1; clear * - h_o; omega
          · have h_o := hA2f_2 1 h'; clear * - h_o; omega
        · have h_o := hB2f_2 1 (Multiset.mem_of_mem_erase h); clear * - h_o; omega)
      rw [h0]
    have hexp : (r : ℤ) * ((B1'.sum : ℤ) - (A1'.sum : ℤ)) = (mx : ℤ) - (my : ℤ) + 2 + (r : ℤ) * ((x1 : ℤ) + (y2 : ℤ)) := by
      rw [hdiff']; linarith only [hD_tie]
    have hbdZ : (r : ℤ) * ((x1 : ℤ) + (y2 : ℤ)) ≤ (my : ℤ) - 2 := by
      have h1 : ((r * (x1 + y2) : ℕ) : ℤ) ≤ ((my - 2 : ℕ) : ℤ) := by exact_mod_cast hbd
      rw [Nat.cast_mul, Nat.cast_add] at h1; clear * - h1 hmy3; omega
    have hpos_xy : 4 ≤ x1 + y2 := by have h_o1 := hA1f_2 x1 hx1; have h_o2 := hB2f_2 y2 hy2; clear * - h_o1 h_o2; omega
    refine h3_s2_n1_m1_call hd_eq hp4 hpq hr3 hmx3 hmy3 hX_sum hY_sum hXY_pq hX_eq hY_eq
      hAsp' hBsp' hA_pos hB_pos hcard1'
      (by rw [hexp]; nlinarith only [hr3, hpos_xy, hmx3])
      (by rw [hexp]; linarith only [hbdZ])
      (by rw [hexp]; nlinarith only [hr3, hpos_xy])
      (Multiset.count_pos.mp (by clear * - hcnt1'; omega)) (by clear * - hcnt1'; omega)
  push Not at hM0 hltA hltB hgtA hgtB hM3a hM3b
  rcases Multiset.exists_mem_of_ne_zero hA2f_ne with ⟨x2, hx2⟩
  rcases Multiset.exists_mem_of_ne_zero hB2f_ne with ⟨y2, hy2⟩
  have hx2_ge2 : 2 ≤ x2 := hA2f_2 x2 hx2
  have hy2_ge2 : 2 ≤ y2 := hB2f_2 y2 hy2
  -- From `¬ Move 0`, either `D_tie > x2` (Case U) or `r * D_tie < 4 - r * y2` (Case L)!
  by_cases hCaseU : (x2 : ℤ) < (B1.sum : ℤ) - (A1.sum : ℤ)
  · have hD_ge3 : (3 : ℤ) ≤ (B1.sum : ℤ) - (A1.sum : ℤ) := by clear * - hCaseU hx2_ge2; omega
    have hmx_big : 4 * r - 2 ≤ mx := by
      have hmy_r : r ≤ my := by
        have := hB_le_my y2 (by rw [← hB_sp]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inr hy2))))
        have h1 := Nat.mul_le_mul_left r (by clear * - hy2_ge2; omega : 1 ≤ y2)
        clear * - this h1; omega
      have h1 : (3 : ℤ) * (r : ℤ) ≤ (mx : ℤ) - (my : ℤ) + 2 := by
        have : (3 : ℤ) * (r : ℤ) ≤ (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ)) := by nlinarith only [hr3, hD_ge3]
        linarith only [this, hD_tie]
      clear * - h1 hmy_r hr3; omega
    by_cases hB1f_ne : B1f ≠ 0
    · rcases Multiset.exists_mem_of_ne_zero hB1f_ne with ⟨y1, hy1⟩
      have hy1_ge2 : 2 ≤ y1 := hB1f_2 y1 hy1
      have hy1_le : r * y1 ≤ my := hB_le_my y1 (by rw [← hB_sp]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr hy1))))
      have hM3a_f : mx - 2 < r * (x2 + y1) := hM3a x2 hx2 y1 hy1
      have hr_eq3 : r = 3 ∧ (B1.sum : ℤ) - (A1.sum : ℤ) = (x2 : ℤ) + 1 ∧ my = 3 * y1 ∧ mx = 3 * (x2 + y1) + 1 := by
        have h1 : (r : ℤ) * ((x2 : ℤ) + 1) ≤ (mx : ℤ) - (my : ℤ) + 2 := by
          have : (x2 : ℤ) + 1 ≤ (B1.sum : ℤ) - (A1.sum : ℤ) := by clear * - hCaseU; omega
          have h2 : (r : ℤ) * ((x2 : ℤ) + 1) ≤ (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ)) := by nlinarith only [hr3, this]
          linarith only [h2, hD_tie]
        have h2 : (mx : ℤ) - 1 ≤ (r : ℤ) * ((x2 : ℤ) + (y1 : ℤ)) := by
          have : ((mx - 2 : ℕ) : ℤ) < ((r * (x2 + y1) : ℕ) : ℤ) := by exact_mod_cast hM3a_f
          rw [Nat.cast_mul, Nat.cast_add] at this; clear * - this hmx3; omega
        have h3 : (r : ℤ) * (y1 : ℤ) ≤ (my : ℤ) := by exact_mod_cast hy1_le
        have hr3_eq : r = 3 := by
          have : (r : ℤ) ≤ 3 := by nlinarith only [h1, h2, h3]
          clear * - this hr3; omega
        have hmy_eq : my = 3 * y1 := by rw [hr3_eq] at h1 h2 h3; clear * - h1 h2 h3; omega
        have hmx_eq : mx = 3 * (x2 + y1) + 1 := by rw [hr3_eq] at h1 h2 h3; clear * - h1 h2 h3 hmy_eq; omega
        have hD_eq : (B1.sum : ℤ) - (A1.sum : ℤ) = (x2 : ℤ) + 1 := by
          rw [hr3_eq, hmy_eq, hmx_eq] at hD_tie; clear * - hD_tie; omega
        exact ⟨hr3_eq, hD_eq, hmy_eq, hmx_eq⟩
      rcases hr_eq3 with ⟨hr3_eq, hD_eq, hmy_eq, hmx_eq⟩
      subst hr3_eq
      have hB2f_eq_y1 : ∀ y ∈ B2f, y = y1 := fun y hy => by
        have hy_le : y ≤ y1 := by
          have := hB_le_my y (by rw [← hB_sp]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inr hy))))
          clear * - this hmy_eq; omega
        rcases eq_or_lt_of_le hy_le with rfl | hlt
        · rfl
        · exfalso; have := hgtB y1 hy1 y hy hlt; clear * - this hmx_eq hx2_ge2; omega
      by_cases h1inT1 : A1r = 0 ∧ B1r = 0
      · -- `n1 = 1`: `A1' = x2 ::ₘ A1, B1' = B1` (`D' = 1`) closes via `h3_s2_m1_2inX2_driver`!
        set A1' := x2 ::ₘ A1; set A2' := A2r + A2f.erase x2
        have hAsp' : A1' + A2' = A := by
          rw [← hA_sp]
          have h1 : (x2 ::ₘ A1f) + A2f.erase x2 = A1f + A2f := by
            rw [Multiset.cons_add, add_comm A1f, ← Multiset.cons_add, Multiset.cons_erase hx2, add_comm]
          calc A1' + A2' = (A1r + A2r) + ((x2 ::ₘ A1f) + A2f.erase x2) := by
                dsimp only [A1', A2', A1]; simp only [Multiset.cons_add, Multiset.add_cons]; abel
            _ = (A1r + A2r) + (A1f + A2f) := by rw [h1]
            _ = A1 + A2 := by dsimp only [A1, A2]; abel
        have hdiff1 : (B1.sum : ℤ) - (A1'.sum : ℤ) = 1 := by
          simp only [A1', Multiset.sum_cons, Nat.cast_add]; linarith only [hD_eq]
        refine h3_s2_m1_2inX2_driver hd_eq hp4 le_rfl hmx3 hmy3 hX_sum hY_sum hXY_pq hX_eq hY_eq
          hAsp' hB_sp hA_pos hB_pos
          (by simp only [A1', Multiset.card_cons]; clear * - hcard1 hp4; omega)
          (by rw [hdiff1]; clear * - hmy_eq hy1_ge2; omega)
          (by rw [hdiff1]; clear * - hmx_eq hx2_ge2 hy1_ge2; omega)
          (by rw [hdiff1]; decide)
          (by rw [hdiff1]; clear * - hmx_eq hmy_eq hx2_ge2; omega) ?_
        intro d1 w1 v1 hw1 hv1 hne1 hsumB hsumC
        have hB1_ne : B1 ≠ 0 := Multiset.card_pos.mp (by
          simp only [B1, Multiset.card_add]; have h_o := Multiset.card_pos.mpr hB1f_ne; clear * - h_o; omega)
        refine edgeAt_of_r_scaled (by decide) hw1 hv1 hne1 Multiset.cons_ne_zero hB1_ne
          (fun a ha => hA_pos a (by rw [← hAsp']; exact Multiset.mem_add.mpr (Or.inl ha)))
          (fun b hb => hB_pos b (by rw [← hB_sp]; exact Multiset.mem_add.mpr (Or.inl hb)))
          hsumB hsumC ?_
        intro g _ hgdiff _
        rw [hdiff1] at hgdiff
        have hg1 : g = 1 := Nat.dvd_one.mp (by simpa using hgdiff)
        rw [hg1, mul_one]
        have hge2 : ∀ z ∈ A1' + B1, 2 ≤ z := fun z hz => by
          rcases Multiset.mem_add.mp hz with ha | hb
          · rcases Multiset.mem_cons.mp ha with rfl | ha'
            · exact hx2_ge2
            · simp only [A1, h1inT1.1, zero_add] at ha'; exact hA1f_2 z ha'
          · simp only [B1, h1inT1.2, zero_add] at hb; exact hB1f_2 z hb
        have hsum_ge := multiset_sum_ge_mul_card_comm hge2
        rw [Multiset.card_add, Multiset.sum_add] at hsum_ge; clear * - hsum_ge; omega
      · -- `n1 ≥ 2`: either `|A2f| ≥ 2` (alt-glue with `D' = 0` or `2`), or `|A2f| = 1` (impossible!).
        have hA2f_ge2 : 2 ≤ A2f.card := by
          by_contra hc; push Not at hc
          have hc1 : A2f.card = 1 := by have := Multiset.card_pos.mpr hA2f_ne; clear * - hc this; omega
          have hA2f_sing : A2f = {x2} := by
            have h1 : A2f.erase x2 = 0 := Multiset.card_eq_zero.mp (by rw [Multiset.card_erase_of_mem hx2, hc1]; rfl)
            have h2 := Multiset.cons_erase hx2; rw [h1] at h2; simpa using h2.symm
          have hB2f_sum : B2f.sum = B2f.card * y1 := by
            have hsc : ∀ (S : Multiset ℕ), (∀ z ∈ S, z = y1) → S.sum = S.card * y1 := fun S hS => by
              induction S using Multiset.induction_on with
              | empty => simp
              | cons b t ih =>
                rw [Multiset.sum_cons, Multiset.card_cons, hS b (Multiset.mem_cons_self _ _),
                  ih (fun z hz => hS z (Multiset.mem_cons_of_mem hz))]; ring
            exact hsc B2f hB2f_eq_y1
          have hB1f_le : ∀ y ∈ B1f, y ≤ y1 := fun y hy => by
            have := hB_le_my y (by rw [← hB_sp]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr hy))))
            clear * - this hmy_eq; omega
          have hB1f_sum_le : B1f.sum ≤ B1f.card * y1 := by
            have hsc : ∀ (S : Multiset ℕ), (∀ z ∈ S, z ≤ y1) → S.sum ≤ S.card * y1 := fun S hS => by
              induction S using Multiset.induction_on with
              | empty => simp
              | cons b t ih =>
                rw [Multiset.sum_cons, Multiset.card_cons, add_mul, one_mul]
                have h_o1 := hS b (Multiset.mem_cons_self _ _)
                have h_o2 := ih (fun z hz => hS z (Multiset.mem_cons_of_mem hz)); clear * - h_o1 h_o2; omega
            exact hsc B1f hB1f_le
          have hA1r_sum : A1r.sum = A1r.card := by
            have hsc : ∀ (S : Multiset ℕ), (∀ z ∈ S, z = 1) → S.sum = S.card := fun S hS => by
              induction S using Multiset.induction_on with
              | empty => simp
              | cons b t ih => rw [Multiset.sum_cons, Multiset.card_cons, hS b (Multiset.mem_cons_self _ _), ih (fun z hz => hS z (Multiset.mem_cons_of_mem hz))]; clear * -; omega
            exact hsc A1r hA1r_1
          have hB1r_sum : B1r.sum = B1r.card := by
            have hsc : ∀ (S : Multiset ℕ), (∀ z ∈ S, z = 1) → S.sum = S.card := fun S hS => by
              induction S using Multiset.induction_on with
              | empty => simp
              | cons b t ih => rw [Multiset.sum_cons, Multiset.card_cons, hS b (Multiset.mem_cons_self _ _), ih (fun z hz => hS z (Multiset.mem_cons_of_mem hz))]; clear * -; omega
            exact hsc B1r hB1r_1
          have hA2B2_card : A2.card + B2.card = q - 1 := by
            have hcA : A1.card + A2.card = A.card := by rw [← Multiset.card_add, hA_sp]
            have hcB : B1.card + B2.card = B_sc.card := by rw [← Multiset.card_add, hB_sp]
            clear * - hcA hcB hcard1 hAB_sum_card hp4 hpq; omega
          have hT1_sum_bd : B1.sum ≤ (p - 3) * y1 + 1 + A1.sum := by
            have hB1_eq : B1.sum = B1r.card + B1f.sum := by simp [B1, hB1r_sum]
            have hA1_ge : A1r.card ≤ A1.sum := by simp [A1, hA1r_sum]
            have htot : A1r.card + B1r.card + B1f.card ≤ p - 2 := by
              simp only [A1, B1, Multiset.card_add] at hcard1; clear * - hcard1; omega
            have hpos1 : 1 ≤ A1r.card + B1r.card := by
              by_contra h0; push Not at h0
              exact h1inT1 ⟨Multiset.card_eq_zero.mp (by clear * - h0; omega), Multiset.card_eq_zero.mp (by clear * - h0; omega)⟩
            have h1 : B1r.card + B1f.card * y1 ≤ (p - 3) * y1 + 1 + A1r.card := by
              by_cases hB1r0 : B1r.card = 0
              · have hA1r1 : 1 ≤ A1r.card := by clear * - hpos1 hB1r0; omega
                have hB1fc : B1f.card ≤ p - 3 := by clear * - htot hA1r1; omega
                have := Nat.mul_le_mul_right y1 hB1fc; clear * - this hB1r0; omega
              · have hB1r1 : 1 ≤ B1r.card := by clear * - hB1r0; omega
                have h2 : (B1r.card - 1) * 1 ≤ (B1r.card - 1) * y1 := Nat.mul_le_mul_left _ (by clear * - hy1_ge2; omega)
                have h3 : B1r.card - 1 + B1f.card ≤ p - 3 := by clear * - htot hB1r1; omega
                have h4 := Nat.mul_le_mul_right y1 h3
                rw [add_mul] at h4; clear * - h2 h4 hB1r1; omega
            clear * - hB1_eq hA1_ge hB1f_sum_le h1; omega
          rcases h2r_cases with ⟨hA2r, hB2r⟩ | ⟨hA2r, hB2r⟩
          · -- `A2 = {1, x2}, B2 = y1^m`: `m ≥ p - 3`, `x2 + 1 = m * y1`, while `D_tie = x2 + 1 ≤ (p - 3)*y1`!
            have hm_ge : p - 3 ≤ B2f.card := by
              have hcA2 : A2.card = 2 := by simp [A2, hA2r, hA2f_sing]
              have hcB2 : B2.card = B2f.card := by simp [B2, hB2r]
              clear * - hA2B2_card hcA2 hcB2 hpq hp4; omega
            have hx2_eq : x2 + 1 = B2f.card * y1 := by
              dsimp only [A2, B2] at htie; rw [hA2r, hB2r, hA2f_sing] at htie; simp only [zero_add, Multiset.sum_add, Multiset.sum_singleton] at htie
              rw [hB2f_sum] at htie; clear * - htie; omega
            have hA1r_or_B1r : B1r ≠ 0 → False := fun hne => by
              rcases Multiset.exists_mem_of_ne_zero hne with ⟨b, hb⟩
              rw [hB1r_1 b hb] at hb
              exact hM2b ⟨hb, hA2r, by clear * - hmx_big; omega⟩
            have hB1r0 : B1r = 0 := by by_contra hne; exact hA1r_or_B1r hne
            have hA1r_pos : 1 ≤ A1r.card := by
              by_contra h0; push Not at h0
              exact h1inT1 ⟨Multiset.card_eq_zero.mp (by clear * - h0; omega), hB1r0⟩
            have hB1f_c : B1f.card ≤ p - 3 := by
              simp only [A1, B1, Multiset.card_add] at hcard1; clear * - hcard1 hA1r_pos; omega
            have hD_le : B1.sum ≤ (p - 3) * y1 := by
              simp only [B1, hB1r0, zero_add]
              exact le_trans hB1f_sum_le (Nat.mul_le_mul_right y1 hB1f_c)
            have hA1_pos : 1 ≤ A1.sum := by simp only [A1, Multiset.sum_add, hA1r_sum]; clear * - hA1r_pos; omega
            have hm_mul : (p - 3) * y1 ≤ B2f.card * y1 := Nat.mul_le_mul_right y1 hm_ge
            clear * - hD_eq hD_le hA1_pos hx2_eq hm_mul; omega
          · -- `A2 = {x2}, B2 = {1} + y1^m`: `m ≥ p - 3`, `x2 = 1 + m * y1`, `D_tie = 2 + m * y1 > (p - 3) * y1 + 1`!
            have hm_ge : p - 3 ≤ B2f.card := by
              have hcA2 : A2.card = 1 := by simp [A2, hA2r, hA2f_sing]
              have hcB2 : B2.card = 1 + B2f.card := by simp [B2, hB2r]; clear * -; omega
              clear * - hA2B2_card hcA2 hcB2 hpq hp4; omega
            have hx2_eq : x2 = 1 + B2f.card * y1 := by
              dsimp only [A2, B2] at htie; rw [hA2r, hB2r, hA2f_sing] at htie; simp only [zero_add, Multiset.sum_add, Multiset.sum_singleton] at htie
              rw [hB2f_sum] at htie; exact htie
            have hm_mul : (p - 3) * y1 ≤ B2f.card * y1 := Nat.mul_le_mul_right y1 hm_ge
            clear * - hD_eq hT1_sum_bd hx2_eq hm_mul; omega
        -- `2 ≤ A2f.card`: pick `x2' ∈ A2f.erase x2` (also `= x2` since `¬ Move 0` forced `D_tie = x2' + 1` too!).
        have hA2f_er_ne : A2f.erase x2 ≠ 0 := Multiset.card_pos.mp (by
          rw [Multiset.card_erase_of_mem hx2, Nat.pred_eq_sub_one]; clear * - hA2f_ge2; omega)
        rcases Multiset.exists_mem_of_ne_zero hA2f_er_ne with ⟨x2', hx2'⟩
        have hx2'_A2f : x2' ∈ A2f := Multiset.mem_of_mem_erase hx2'
        have hx2'_eq : x2' = x2 := by
          have h1 : (x2' : ℤ) < (B1.sum : ℤ) - (A1.sum : ℤ) := by
            by_contra hle; push Not at hle
            have hM0' := hM0 x2' hx2'_A2f y2 hy2 (by rw [hD_eq]; clear * - hx2_ge2 hy2_ge2; omega)
            clear * - hle hM0'; omega
          have h2 : mx - 2 < 3 * (x2' + y1) := hM3a x2' hx2'_A2f y1 hy1
          clear * - h1 h2 hD_eq hmx_eq; omega
        have hx2_A : x2 ∈ A := by rw [← hA_sp]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inr hx2)))
        have hy2_B : y2 ∈ B_sc := by rw [← hB_sp]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inr hy2)))
        have hX_alt : X = (3 * x2) ::ₘ mx ::ₘ 2 ::ₘ (A.erase x2).map (3 * ·) := by
          conv_lhs => rw [hX_eq, ← Multiset.cons_erase hx2_A, Multiset.map_cons, Multiset.cons_swap 2 (3 * x2), Multiset.cons_swap mx (3 * x2)]
        have hY_alt : Y = (3 * y2) ::ₘ my ::ₘ (B_sc.erase y2).map (3 * ·) := by
          conv_lhs => rw [hY_eq, ← Multiset.cons_erase hy2_B, Multiset.map_cons, Multiset.cons_swap my (3 * y2)]
        by_cases hB1r_ne : B1r ≠ 0
        · -- Move `x2' ∈ A2f.erase x2` into `A1`, `1 ∈ B1r` into `B2`: `D' = 0` in `h3_s2_alt_driver`!
          rcases Multiset.exists_mem_of_ne_zero hB1r_ne with ⟨u, hu⟩
          rw [hB1r_1 u hu] at hu
          set A1' := x2' ::ₘ A1
          set A2' := A2r + (A2f.erase x2).erase x2'
          set B1' := B1r.erase 1 + B1f
          set B2' := (1 ::ₘ B2r) + B2f.erase y2
          have hAsp' : A1' + A2' = A.erase x2 := by
            rw [← hA_sp, Multiset.erase_add_right_pos A1 (Multiset.mem_add.mpr (Or.inr hx2)),
              Multiset.erase_add_right_pos A2r hx2]
            have h1 : x2' ::ₘ (A2f.erase x2).erase x2' = A2f.erase x2 := Multiset.cons_erase hx2'
            calc A1' + A2' = A1 + (A2r + (x2' ::ₘ (A2f.erase x2).erase x2')) := by
                  dsimp only [A1', A2']; simp only [Multiset.cons_add, Multiset.add_cons]
              _ = A1 + (A2r + A2f.erase x2) := by rw [h1]
          have hBsp' : B1' + B2' = B_sc.erase y2 := by
            rw [← hB_sp, Multiset.erase_add_right_pos B1 (Multiset.mem_add.mpr (Or.inr hy2)),
              Multiset.erase_add_right_pos B2r hy2]
            have h1 : 1 ::ₘ B1r.erase 1 = B1r := Multiset.cons_erase hu
            calc B1' + B2' = (1 ::ₘ B1r.erase 1) + B1f + (B2r + B2f.erase y2) := by
                  dsimp only [B1', B2']; simp only [Multiset.cons_add, Multiset.add_cons]
              _ = B1 + (B2r + B2f.erase y2) := by rw [h1]
          have hdiff0 : (B1'.sum : ℤ) - (A1'.sum : ℤ) = 0 := by
            have h1 : B1r.sum = 1 + (B1r.erase 1).sum := by rw [← Multiset.sum_cons, Multiset.cons_erase hu]
            have hB1s : (B1.sum : ℤ) = 1 + ((B1r.erase 1).sum : ℤ) + (B1f.sum : ℤ) := by
              simp only [B1, Multiset.sum_add, h1, Nat.cast_add, Nat.cast_one]
            simp only [A1', B1', Multiset.sum_cons, Multiset.sum_add, Nat.cast_add]
            rw [hx2'_eq]; linarith only [hB1s, hD_eq]
          have hcard1' : A1'.card + B1'.card = p - 2 := by
            have hc : B1r.card = 1 + (B1r.erase 1).card := by
              rw [Multiset.card_erase_of_mem hu, Nat.pred_eq_sub_one]
              have := Multiset.card_pos_iff_exists_mem.mpr ⟨1, hu⟩; clear * - this; omega
            simp only [A1', B1', B1, Multiset.card_cons, Multiset.card_add] at hcard1 ⊢; clear * - hcard1 hc; omega
          have h1_in : 1 ∈ A2' + B2' := Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
          refine h3_s2_alt_driver hd_eq hp4 le_rfl hmx3 hmy3 (by clear * - hx2_ge2; omega)
            (by clear * - hy2_ge2; omega) hX_sum hY_sum hXY_pq hX_alt hY_alt hAsp' hBsp'
            (fun a ha => hA_pos a (Multiset.mem_of_mem_erase ha))
            (fun b hb => hB_pos b (Multiset.mem_of_mem_erase hb)) hcard1'
            (by rw [hdiff0]; clear * - hy2_ge2; omega)
            (by rw [hdiff0]; clear * - hx2_ge2; omega) (hgcd_of_1 h1_in)
        · -- `B1r = 0`, so `A1r ≠ 0`: swap `1 ∈ A1r` with `x2' ∈ A2f.erase x2` (`D' = 2`) in `h3_s2_alt_driver`!
          have hB1r0 : B1r = 0 := by push Not at hB1r_ne; exact hB1r_ne
          have hA1r_ne : A1r ≠ 0 := fun h0 => h1inT1 ⟨h0, hB1r0⟩
          rcases Multiset.exists_mem_of_ne_zero hA1r_ne with ⟨u, hu⟩
          rw [hA1r_1 u hu] at hu
          set A1' := x2' ::ₘ (A1r.erase 1 + A1f)
          set A2' := (1 ::ₘ A2r) + (A2f.erase x2).erase x2'
          set B2' := B2r + B2f.erase y2
          have hAsp' : A1' + A2' = A.erase x2 := by
            rw [← hA_sp, Multiset.erase_add_right_pos A1 (Multiset.mem_add.mpr (Or.inr hx2)),
              Multiset.erase_add_right_pos A2r hx2]
            have h1 : 1 ::ₘ A1r.erase 1 = A1r := Multiset.cons_erase hu
            have h2 : x2' ::ₘ (A2f.erase x2).erase x2' = A2f.erase x2 := Multiset.cons_erase hx2'
            calc A1' + A2' = (1 ::ₘ A1r.erase 1) + A1f + (A2r + (x2' ::ₘ (A2f.erase x2).erase x2')) := by
                  dsimp only [A1', A2']; simp only [Multiset.cons_add, Multiset.add_cons, Multiset.cons_swap x2' 1]
              _ = A1 + (A2r + A2f.erase x2) := by rw [h1, h2]
          have hBsp' : B1 + B2' = B_sc.erase y2 := by
            rw [← hB_sp, Multiset.erase_add_right_pos B1 (Multiset.mem_add.mpr (Or.inr hy2)),
              Multiset.erase_add_right_pos B2r hy2]
          have hdiff2 : (B1.sum : ℤ) - (A1'.sum : ℤ) = 2 := by
            have h1 : A1r.sum = 1 + (A1r.erase 1).sum := by rw [← Multiset.sum_cons, Multiset.cons_erase hu]
            have hA1s : (A1.sum : ℤ) = 1 + ((A1r.erase 1).sum : ℤ) + (A1f.sum : ℤ) := by
              simp only [A1, Multiset.sum_add, h1, Nat.cast_add, Nat.cast_one]
            simp only [A1', Multiset.sum_cons, Multiset.sum_add, Nat.cast_add]
            rw [hx2'_eq]; linarith only [hA1s, hD_eq]
          have hcard1' : A1'.card + B1.card = p - 2 := by
            have hc : A1r.card = 1 + (A1r.erase 1).card := by
              rw [Multiset.card_erase_of_mem hu, Nat.pred_eq_sub_one]
              have := Multiset.card_pos_iff_exists_mem.mpr ⟨1, hu⟩; clear * - this; omega
            simp only [A1', A1, Multiset.card_cons, Multiset.card_add] at hcard1 ⊢; clear * - hcard1 hc; omega
          have h1_in : 1 ∈ A2' + B2' := Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
          refine h3_s2_alt_driver hd_eq hp4 le_rfl hmx3 hmy3 (by clear * - hx2_ge2; omega)
            (by clear * - hy2_ge2; omega) hX_sum hY_sum hXY_pq hX_alt hY_alt hAsp' hBsp'
            (fun a ha => hA_pos a (Multiset.mem_of_mem_erase ha))
            (fun b hb => hB_pos b (Multiset.mem_of_mem_erase hb)) hcard1'
            (by rw [hdiff2]; clear * - hy2_ge2; omega)
            (by rw [hdiff2]; clear * - hx2_ge2; omega) (hgcd_of_1 h1_in)
    · -- `B1f = 0`: `B1 = B1r` is all `1`s; `A2r = {1}` contradicts Move 2, `B2r = {1}` closes via `h3_s2_alt_xy`!
      have hB1f0 : B1f = 0 := by push Not at hB1f_ne; exact hB1f_ne
      have hB1_eq : B1 = B1r := by simp [B1, hB1f0]
      have hB1r_sum : B1r.sum = B1r.card := by
        have hsc : ∀ (S : Multiset ℕ), (∀ z ∈ S, z = 1) → S.sum = S.card := fun S hS => by
          induction S using Multiset.induction_on with
          | empty => simp
          | cons b t ih => rw [Multiset.sum_cons, Multiset.card_cons, hS b (Multiset.mem_cons_self _ _), ih (fun z hz => hS z (Multiset.mem_cons_of_mem hz))]; clear * -; omega
        exact hsc B1r hB1r_1
      have hB1r_ge3 : 3 ≤ B1r.card := by
        rw [hB1_eq, hB1r_sum] at hD_ge3; clear * - hD_ge3; omega
      have h1_B1r : 1 ∈ B1r := by
        rcases Multiset.exists_mem_of_ne_zero ((Multiset.card_pos (s := B1r)).mp (by clear * - hB1r_ge3; omega)) with ⟨u, hu⟩
        rwa [hB1r_1 u hu] at hu
      rcases h2r_cases with ⟨hA2r, _⟩ | ⟨hA2r, hB2r⟩
      · exfalso; exact hM2b ⟨h1_B1r, hA2r, by clear * - hmx_big hr3; omega⟩
      · -- `B2r = {1}, A2r = 0`: call `h3_s2_alt_xy` with `B_r = {1}`!
        obtain ⟨a_g, ha_g, hA_le_ag⟩ := multiset_exists_max (Multiset.card_pos.mp (by clear * - hA_card; omega : 0 < A.card))
        obtain ⟨b_g, hb_g, hB_le_bg⟩ := multiset_exists_max (Multiset.card_pos.mp (by clear * - hB_card; omega : 0 < B_sc.card))
        have hbg_ge2 : 2 ≤ b_g := le_trans hy2_ge2 (hB_le_bg y2 (by rw [← hB_sp]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inr hy2)))))
        have h1_Brem : 1 ∈ B_sc.erase b_g := (Multiset.mem_erase_of_ne (by clear * - hbg_ge2; omega)).mpr
          (by rw [← hB_sp]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl h1_B1r))))
        set A_rem := A.erase a_g; set B_f := (B_sc.erase b_g).erase 1
        have hArem_c : A_rem.card = A.card - 1 := by rw [Multiset.card_erase_of_mem ha_g, Nat.pred_eq_sub_one]
        have hBf_c : B_f.card = B_sc.card - 2 := by
          rw [Multiset.card_erase_of_mem h1_Brem, Nat.pred_eq_sub_one, Multiset.card_erase_of_mem hb_g, Nat.pred_eq_sub_one]
          clear * -; omega
        have hB1_c : B1r.card + A1.card = p - 2 := by rw [← hB1_eq, add_comm]; exact hcard1
        have hB_c : B_sc.card = B1r.card + 1 + B2f.card := by
          have := congrArg Multiset.card hB_sp; rw [Multiset.card_add, hB1_eq] at this
          simp only [B2, hB2r, Multiset.card_add, Multiset.card_singleton] at this; clear * - this; omega
        have hA_c : A.card = A1.card + A2f.card := by
          have := congrArg Multiset.card hA_sp; simp only [A2, hA2r, zero_add, Multiset.card_add] at this; exact this.symm
        exfalso
        refine hnot_Alt ⟨a_g, b_g, A_rem, 0, B_f, {1}, ha_g, hA_le_ag, hb_g, hB_le_bg,
          add_zero _, by rw [add_comm, Multiset.singleton_add, Multiset.cons_erase h1_Brem],
          zero_add _, ?_, ?_⟩
        · -- `(B-LO)`
          change (if r * b_g = 3 then (1 : ℤ) else -(((r * b_g - 4) / r : ℕ) : ℤ)) ≤ (maxSum (B_f.sort (· ≤ ·)) ((p - 2) - ((p - 2) - B_f.card)) : ℤ) - (minSum (A_rem.sort (· ≤ ·)) ((p - 2) - B_f.card) : ℤ)
          have hL_le1 : (if r * b_g = 3 then (1 : ℤ) else -(((r * b_g - 4) / r : ℕ) : ℤ)) ≤ 1 := by
            split_ifs
            · exact le_rfl
            · exact le_trans (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg _)) (by decide)
          by_cases hBf_ge : p - 2 ≤ B_f.card
          · have hsub : p - 2 - B_f.card = 0 := Nat.sub_eq_zero_of_le hBf_ge
            rw [hsub, Nat.sub_zero, minSum_zero, Nat.cast_zero, sub_zero]
            have hmax2 : 2 ≤ maxSum (B_f.sort (· ≤ ·)) (p - 2) := by
              rcases multiset_split_maxSum B_f (p - 2) hBf_ge with ⟨S, _, hsp, hSc, hSs, _, _⟩
              have h1 : 1 * S.card ≤ S.sum := multiset_sum_ge_mul_card_comm (fun b hb => by
                have hb' : b ∈ B_f := by rw [hsp]; exact Multiset.mem_add.mpr (Or.inl hb)
                exact hB_pos b (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hb')))
              rw [one_mul, hSc, hSs] at h1; clear * - h1 hp4; omega
            clear * - hL_le1 hmax2; omega
          · push Not at hBf_ge
            have hsub_eq : p - 2 - (p - 2 - B_f.card) = B_f.card := by clear * - hBf_ge; omega
            rw [hsub_eq]
            have hmaxB : maxSum (B_f.sort (· ≤ ·)) B_f.card = B_f.sum := by
              rcases multiset_split_maxSum B_f B_f.card le_rfl with ⟨S, R, hsp, hSc, hSs, _, _⟩
              have hR0 : R = 0 := Multiset.card_eq_zero.mp (by have := congrArg Multiset.card hsp; rw [Multiset.card_add, hSc] at this; clear * - this; omega)
              rw [hR0, add_zero] at hsp; rw [← hSs, ← hsp]
            have hBf_sum : B_f.sum + b_g + 1 = B_sc.sum := by
              have h1 : B_f.sum + 1 = (B_sc.erase b_g).sum := by rw [add_comm, ← Multiset.sum_cons, Multiset.cons_erase h1_Brem]
              have h2 : (B_sc.erase b_g).sum + b_g = B_sc.sum := by rw [add_comm, ← Multiset.sum_cons, Multiset.cons_erase hb_g]
              clear * - h1 h2; omega
            have hB2f_ge_bg : b_g ≤ B2f.sum := by
              have hbg_in : b_g ∈ B2f := by
                rw [← hB_sp] at hb_g; rcases Multiset.mem_add.mp hb_g with h1 | h2
                · rw [hB1_eq] at h1; have := hB1r_1 b_g h1; clear * - this hbg_ge2; omega
                · rcases Multiset.mem_add.mp h2 with h21 | h22
                  · rw [hB2r, Multiset.mem_singleton] at h21; clear * - h21 hbg_ge2; omega
                  · exact h22
              rw [← Multiset.cons_erase hbg_in, Multiset.sum_cons]; exact Nat.le_add_right _ _
            have hBf_ge_B1 : B1r.card ≤ B_f.sum := by
              have hBs : B_sc.sum = B1r.card + 1 + B2f.sum := by
                rw [← hB_sp, Multiset.sum_add, hB1_eq, hB1r_sum]
                simp only [B2, hB2r, Multiset.sum_add, Multiset.sum_singleton]; clear * -; omega
              clear * - hBf_sum hBs hB2f_ge_bg; omega
            have hk_le_A1 : p - 2 - B_f.card ≤ A1.card := by
              have hB2fc : 1 ≤ B2f.card := Multiset.card_pos.mpr hB2f_ne
              clear * - hBf_c hB_c hB1_c hB2fc; omega
            have hminA_le : minSum (A_rem.sort (· ≤ ·)) (p - 2 - B_f.card) ≤ A1.sum :=
              minSum_erase_max_le_subsum hA_sp ha_g hA_le_ag hk_le_A1
                (by rw [hArem_c, hA_c]; have := Multiset.card_pos.mpr hA2f_ne; clear * - hk_le_A1 this; omega)
            rw [hmaxB]
            rw [hB1_eq, hB1r_sum] at hD_ge3
            clear * - hL_le1 hBf_ge_B1 hminA_le hD_ge3; omega
        · -- `(B-HI)`
          change (minSum (B_f.sort (· ≤ ·)) ((p - 2) - min A_rem.card (p - 2)) : ℤ) - (maxSum (A_rem.sort (· ≤ ·)) (min A_rem.card (p - 2)) : ℤ) ≤ (a_g : ℤ)
          by_cases hArem_ge : p - 2 ≤ A_rem.card
          · rw [min_eq_right hArem_ge, Nat.sub_self, minSum_zero, Nat.cast_zero, zero_sub]
            have := hA_pos a_g ha_g; clear * - this; omega
          · push Not at hArem_ge
            rw [min_eq_left (le_of_lt hArem_ge)]
            have hmaxA : maxSum (A_rem.sort (· ≤ ·)) A_rem.card = A_rem.sum := by
              rcases multiset_split_maxSum A_rem A_rem.card le_rfl with ⟨S, R, hsp, hSc, hSs, _, _⟩
              have hR0 : R = 0 := Multiset.card_eq_zero.mp (by have := congrArg Multiset.card hsp; rw [Multiset.card_add, hSc] at this; clear * - this; omega)
              rw [hR0, add_zero] at hsp; rw [← hSs, ← hsp]
            have hArem_sum : A_rem.sum + a_g = A.sum := by
              rw [add_comm, ← Multiset.sum_cons, Multiset.cons_erase ha_g]
            have hBf_cnt1 : B1r.card ≤ B_f.count 1 := by
              rw [Multiset.count_erase_self, Multiset.count_erase_of_ne (by clear * - hbg_ge2; omega)]
              have hBc1 : B1r.card + 1 ≤ B_sc.count 1 := by
                rw [← hB_sp, Multiset.count_add, hB1_eq]
                have hB1c : B1r.count 1 = B1r.card := by
                  have hrep : B1r = Multiset.replicate B1r.card 1 := Multiset.eq_replicate.mpr ⟨rfl, hB1r_1⟩
                  conv_lhs => rw [hrep]; exact Multiset.count_replicate_self _ _
                have hB2c : 1 ≤ B2.count 1 := by simp [B2, hB2r]
                clear * - hB1c hB2c; omega
              clear * - hBc1; omega
            have hm_le_B1r : p - 2 - A_rem.card ≤ B1r.card := by
              have hA2fc : 1 ≤ A2f.card := Multiset.card_pos.mpr hA2f_ne
              clear * - hArem_c hA_c hB1_c hA2fc hA_card; omega
            have hminB : minSum (B_f.sort (· ≤ ·)) (p - 2 - A_rem.card) = p - 2 - A_rem.card :=
              minSum_eq_self_of_count_one
                (fun b hb => hB_pos b (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hb)))
                (le_trans hm_le_B1r hBf_cnt1)
            have hm_le_B2f : p - 2 - A_rem.card ≤ B2f.card + 1 := by
              clear * - hArem_c hAB_sum_card hpq hB_c hB1_c hA_card hp4; omega
            have hB2f_2sum : 2 * B2f.card ≤ B2f.sum := multiset_sum_ge_mul_card_comm hB2f_2
            have hA2_eq_B2 : A2f.sum = 1 + B2f.sum := by
              dsimp only [A2, B2] at htie; rw [hA2r, hB2r] at htie; simpa using htie
            have hA2_le_A : A2f.sum ≤ A.sum := by
              rw [← hA_sp]; simp only [A2, hA2r, zero_add, Multiset.sum_add]; exact Nat.le_add_left _ _
            rw [hminB, hmaxA]; clear * - hArem_sum hm_le_B2f hB2f_2sum hA2_eq_B2 hA2_le_A; omega
  · -- Case L: `¬ (x2 < D_tie)` ⇒ `r * D_tie < 4 - r * y2`!
    push Not at hCaseU
    have hCaseL : (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ)) < (4 : ℤ) - (r : ℤ) * (y2 : ℤ) := by
      by_contra hge; push Not at hge
      have hM0' := hM0 x2 hx2 y2 hy2 hge
      have hr3Z : (3 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr3
      nlinarith only [hM0', hr3Z, hCaseU]
    have hD_le_neg1 : (B1.sum : ℤ) - (A1.sum : ℤ) ≤ 1 - (y2 : ℤ) := by
      have h1 : (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ) + (y2 : ℤ)) ≤ 3 := by linarith only [hCaseL]
      have h2 : (B1.sum : ℤ) - (A1.sum : ℤ) + (y2 : ℤ) ≤ 1 := by nlinarith only [h1, hr3]
      clear * - h2; omega
    have hmy_big : 3 * r - 1 ≤ my := by
      have hmx_r : r ≤ mx := by
        have := hA_le_mx x2 (by rw [← hA_sp]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inr hx2))))
        have h1 := Nat.mul_le_mul_left r (by clear * - hx2_ge2; omega : 1 ≤ x2)
        clear * - this h1; omega
      have h1 : (2 : ℤ) * (r : ℤ) - 3 ≤ (my : ℤ) - (mx : ℤ) - 2 := by
        have h2 : (r : ℤ) * (y2 : ℤ) ≥ 2 * (r : ℤ) := by nlinarith only [hr3, hy2_ge2]
        linarith only [hCaseL, hD_tie, h2]
      clear * - h1 hmx_r hr3; omega
    by_cases hA1f_ne : A1f ≠ 0
    · rcases Multiset.exists_mem_of_ne_zero hA1f_ne with ⟨x1, hx1⟩
      have hx1_ge2 : 2 ≤ x1 := hA1f_2 x1 hx1
      have hx1_le : r * x1 ≤ mx := hA_le_mx x1 (by rw [← hA_sp]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr hx1))))
      have hM3b_f : my - 2 < r * (x1 + y2) := hM3b y2 hy2 x1 hx1
      have hr_eq3 : r = 3 ∧ (B1.sum : ℤ) - (A1.sum : ℤ) = 1 - (y2 : ℤ) ∧ 3 * x1 ≤ mx ∧ mx ≤ 3 * x1 + 2 ∧ my = mx + 3 * y2 - 1 := by
        have h1 : (my : ℤ) - 1 ≤ (r : ℤ) * ((x1 : ℤ) + (y2 : ℤ)) := by
          have : ((my - 2 : ℕ) : ℤ) < ((r * (x1 + y2) : ℕ) : ℤ) := by exact_mod_cast hM3b_f
          rw [Nat.cast_mul, Nat.cast_add] at this; clear * - this hmy3; omega
        have h2 : (r : ℤ) * (x1 : ℤ) ≤ (mx : ℤ) := by exact_mod_cast hx1_le
        have h3 : (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ) + (y2 : ℤ)) ≤ 3 := by linarith only [hCaseL]
        have hr3_eq : r = 3 := by
          by_contra hne3
          have hr5 : 5 ≤ r := by rcases hr_odd with ⟨m0, rfl⟩; clear * - hr3 hne3; omega
          have hle0 : (B1.sum : ℤ) - (A1.sum : ℤ) + (y2 : ℤ) ≤ 0 := by nlinarith only [h3, hr5]
          have hmul0 : (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ) + (y2 : ℤ)) ≤ 0 := by nlinarith only [hle0, hr5]
          linarith only [hmul0, hD_tie, h1, h2]
        have hDy : (B1.sum : ℤ) - (A1.sum : ℤ) = 1 - (y2 : ℤ) := by
          rw [hr3_eq] at h1 h2 h3 hD_tie; clear * - h1 h2 h3 hD_tie; omega
        have hmx_lo : 3 * x1 ≤ mx := by rw [hr3_eq] at hx1_le; exact hx1_le
        have hmy_rel : my = mx + 3 * y2 - 1 := by
          rw [hr3_eq, hDy] at hD_tie; clear * - hD_tie hy2_ge2; omega
        have hmx_hi : mx ≤ 3 * x1 + 2 := by
          rw [hr3_eq] at h1; rw [mul_add] at h1; clear * - h1 hmy_rel hy2_ge2; omega
        exact ⟨hr3_eq, hDy, hmx_lo, hmx_hi, hmy_rel⟩
      rcases hr_eq3 with ⟨hr3_eq, hD_eq, hmx_lo, hmx_hi, hmy_rel⟩
      subst hr3_eq
      have hA2f_eq_x1 : ∀ x ∈ A2f, x = x1 := fun x hx => by
        have hx_le : x ≤ x1 := by
          have := hA_le_mx x (by rw [← hA_sp]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inr hx))))
          clear * - this hmx_hi; omega
        rcases eq_or_lt_of_le hx_le with rfl | hlt
        · rfl
        · exfalso; have := hgtA x1 hx1 x hx hlt; clear * - this hmy_rel hmx_lo hy2_ge2; omega
      have hA1f_eq_x1 : ∀ x ∈ A1f, x = x1 := fun x hx => by
        have hx_le : x ≤ x1 := by
          have := hA_le_mx x (by rw [← hA_sp]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr hx))))
          clear * - this hmx_hi; omega
        have hx_ge : x2 ≤ x := hltA x hx x2 hx2
        rw [hA2f_eq_x1 x2 hx2] at hx_ge; exact le_antisymm hx_le hx_ge
      have hB2f_eq_y2 : ∀ y ∈ B2f, y = y2 := fun y hy => by
        have h1 : 3 * ((B1.sum : ℤ) - (A1.sum : ℤ)) < 4 - 3 * (y : ℤ) := by
          by_contra hge; push Not at hge
          have hM0' := hM0 x2 hx2 y hy hge
          rw [hD_eq] at hM0'; clear * - hM0' hx2_ge2 hy2_ge2; omega
        have h2 : my - 2 < 3 * (x1 + y) := hM3b y hy x1 hx1
        clear * - h1 h2 hD_eq hmy_rel hmx_lo; omega
      have hB1f_cases : ∀ y ∈ B1f, y = y2 ∨ y = x1 + y2 := fun y hy => by
        have hy_ge : y2 ≤ y := hltB y hy y2 hy2
        rcases eq_or_lt_of_le hy_ge with rfl | hlt
        · left; rfl
        · right
          have h1 := hgtB y hy y2 hy2 hlt
          have h2 : 3 * y ≤ my := hB_le_my y (by rw [← hB_sp]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr hy))))
          clear * - h1 h2 hmy_rel hmx_lo hmx_hi hx1_ge2 hy2_ge2; omega
      -- Helper for `h3_s2_m1_2inX2_driver` with `A1' = x2 ::ₘ A1, B1' = B1` when `(A1r + B1r).card ≤ 1`!
      have hclose_2inX2 : (A1r + B1r).card ≤ 1 →
          ∃ x y z : Perm (Fin d), fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
            fullCycleType y = X ∧ fullCycleType z = Y ∧ x * y * z = 1 ∧ Transitive x y z := by
        intro hcnt1_le
        set A1' := x2 ::ₘ A1; set A2' := A2r + A2f.erase x2
        have hAsp' : A1' + A2' = A := by
          rw [← hA_sp]
          have h1 : (x2 ::ₘ A1f) + A2f.erase x2 = A1f + A2f := by
            rw [Multiset.cons_add, add_comm A1f, ← Multiset.cons_add, Multiset.cons_erase hx2, add_comm]
          calc A1' + A2' = (A1r + A2r) + ((x2 ::ₘ A1f) + A2f.erase x2) := by
                dsimp only [A1', A2', A1]; simp only [Multiset.cons_add, Multiset.add_cons]; abel
            _ = (A1r + A2r) + (A1f + A2f) := by rw [h1]
            _ = A1 + A2 := by dsimp only [A1, A2]; abel
        have hx2_eq_x1 : x2 = x1 := hA2f_eq_x1 x2 hx2
        have hdiff' : (B1.sum : ℤ) - (A1'.sum : ℤ) = 1 - (x1 : ℤ) - (y2 : ℤ) := by
          simp only [A1', Multiset.sum_cons, Nat.cast_add]; rw [hx2_eq_x1]; linarith only [hD_eq]
        refine h3_s2_m1_2inX2_driver hd_eq hp4 le_rfl hmx3 hmy3 hX_sum hY_sum hXY_pq hX_eq hY_eq
          hAsp' hB_sp hA_pos hB_pos
          (by simp only [A1', Multiset.card_cons]; clear * - hcard1 hp4; omega)
          (by rw [hdiff']; clear * - hmy_rel hmx_lo hx1_ge2 hy2_ge2; omega)
          (by rw [hdiff']; clear * - hmx_lo hx1_ge2 hy2_ge2; omega)
          (by rw [hdiff']; clear * - hx1_ge2 hy2_ge2; omega)
          (by rw [hdiff']; clear * - hmy_rel hmx_lo hx1_ge2 hy2_ge2; omega) ?_
        intro d1 w1 v1 hw1 hv1 hne1 hsumB hsumC
        by_cases hB10 : B1 = 0
        · simp only [hB10, Multiset.map_zero, Multiset.sum_zero, add_zero] at hsumC ⊢; subst hsumC
          exact edgeAt_symm (singleton_star_edgeAt hw1 (by simp [A1']) (fun x hx => by
            rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩
            have := Nat.mul_le_mul (by decide : 3 ≤ 3) (hA_pos a (by rw [← hAsp']; exact Multiset.mem_add.mpr (Or.inl ha)))
            clear * - this; omega) hsumB)
        · by_cases h1in : 1 ∈ A1' + B1
          · refine edgeAt_of_r_scaled_one (by decide) hw1 hv1 hne1 Multiset.cons_ne_zero hB10
              (fun a ha => hA_pos a (by rw [← hAsp']; exact Multiset.mem_add.mpr (Or.inl ha)))
              (fun b hb => hB_pos b (by rw [← hB_sp]; exact Multiset.mem_add.mpr (Or.inl hb)))
              hsumB hsumC h1in ?_
            have h1 : A1' + B1 = (A1r + B1r) + ((x2 ::ₘ A1f) + B1f) := by
              dsimp only [A1', A1, B1]; simp only [Multiset.cons_add, Multiset.add_cons]; congr 1; abel
            rw [h1, Multiset.count_add]
            have h0 : ((x2 ::ₘ A1f) + B1f).count 1 = 0 := Multiset.count_eq_zero.mpr (fun hm => by
              rcases Multiset.mem_add.mp hm with h | h
              · rcases Multiset.mem_cons.mp h with rfl | h'
                · clear * - hx2_ge2; omega
                · have h_o := hA1f_2 1 h'; clear * - h_o; omega
              · have h_o := hB1f_2 1 h; clear * - h_o; omega)
            rw [h0, add_zero]; exact le_trans (Multiset.count_le_card 1 _) hcnt1_le
          · refine edgeAt_of_r_scaled (by decide) hw1 hv1 hne1 Multiset.cons_ne_zero hB10
              (fun a ha => hA_pos a (by rw [← hAsp']; exact Multiset.mem_add.mpr (Or.inl ha)))
              (fun b hb => hB_pos b (by rw [← hB_sp]; exact Multiset.mem_add.mpr (Or.inl hb)))
              hsumB hsumC ?_
            intro g _ _ hgmem
            have hA1r0 : A1r = 0 := Multiset.card_eq_zero.mp (by
              by_contra hne; rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (Nat.pos_of_ne_zero hne)) with ⟨u, hu⟩
              rw [hA1r_1 u hu] at hu
              exact h1in (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hu))))))
            have hB1r0 : B1r = 0 := Multiset.card_eq_zero.mp (by
              by_contra hne; rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (Nat.pos_of_ne_zero hne)) with ⟨u, hu⟩
              rw [hB1r_1 u hu] at hu
              exact h1in (Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inl hu)))))
            have hgx1 : g ∣ x1 := by rw [← hx2_eq_x1]; exact hgmem x2 (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
            have hgy2 : g ∣ y2 := by
              have hB1f_ne' : B1f ≠ 0 := by intro hb0; exact hB10 (by simp [B1, hB1r0, hb0])
              rcases Multiset.exists_mem_of_ne_zero hB1f_ne' with ⟨y, hy⟩
              have hgy : g ∣ y := hgmem y (Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inr hy))))
              rcases hB1f_cases y hy with rfl | rfl
              · exact hgy
              · exact (Nat.dvd_add_right hgx1).mp hgy
            have hA2f_s : A2f.sum = A2f.card * x1 := by
              have hsc : ∀ (S : Multiset ℕ), (∀ z ∈ S, z = x1) → S.sum = S.card * x1 := fun S hS => by
                induction S using Multiset.induction_on with
                | empty => simp
                | cons a t ih => rw [Multiset.sum_cons, Multiset.card_cons, hS a (Multiset.mem_cons_self _ _), ih (fun z hz => hS z (Multiset.mem_cons_of_mem hz))]; ring
              exact hsc A2f hA2f_eq_x1
            have hB2f_s : B2f.sum = B2f.card * y2 := by
              have hsc : ∀ (S : Multiset ℕ), (∀ z ∈ S, z = y2) → S.sum = S.card * y2 := fun S hS => by
                induction S using Multiset.induction_on with
                | empty => simp
                | cons b t ih => rw [Multiset.sum_cons, Multiset.card_cons, hS b (Multiset.mem_cons_self _ _), ih (fun z hz => hS z (Multiset.mem_cons_of_mem hz))]; ring
              exact hsc B2f hB2f_eq_y2
            have hg1 : g = 1 := Nat.dvd_one.mp (by
              rcases h2r_cases with ⟨hA2r, hB2r⟩ | ⟨hA2r, hB2r⟩
              · dsimp only [A2, B2] at htie; rw [hA2r, hB2r] at htie; simp only [Multiset.sum_add, Multiset.sum_singleton, zero_add] at htie
                rw [hA2f_s, hB2f_s] at htie
                have h1 : g ∣ A2f.card * x1 := dvd_mul_of_dvd_right hgx1 _
                have h2 : g ∣ B2f.card * y2 := dvd_mul_of_dvd_right hgy2 _
                rw [← htie] at h2; exact (Nat.dvd_add_left h1).mp h2
              · dsimp only [A2, B2] at htie; rw [hA2r, hB2r] at htie; simp only [Multiset.sum_add, Multiset.sum_singleton, zero_add] at htie
                rw [hA2f_s, hB2f_s] at htie
                have h1 : g ∣ A2f.card * x1 := dvd_mul_of_dvd_right hgx1 _
                have h2 : g ∣ B2f.card * y2 := dvd_mul_of_dvd_right hgy2 _
                rw [htie] at h1; exact (Nat.dvd_add_left h2).mp h1)
            rw [hg1, mul_one]
            have hge2 : ∀ z ∈ A1' + B1, 2 ≤ z := fun z hz => by
              rcases Multiset.mem_add.mp hz with ha | hb
              · rcases Multiset.mem_cons.mp ha with rfl | ha'
                · exact hx2_ge2
                · simp only [A1, hA1r0, zero_add] at ha'; exact hA1f_2 z ha'
              · simp only [B1, hB1r0, zero_add] at hb; exact hB1f_2 z hb
            have hsum_ge := multiset_sum_ge_mul_card_comm hge2
            rw [Multiset.card_add, Multiset.sum_add] at hsum_ge; clear * - hsum_ge; omega
      by_cases hcnt1 : (A1r + B1r).card ≤ 1
      · exact hclose_2inX2 hcnt1
      · push Not at hcnt1
        by_cases hB2f_ge2 : 2 ≤ B2f.card
        · -- `2 ≤ B2f.card`: swap `1 ∈ B1r` with `y2'` (`D' = 0`) or move `1 ∈ A1r` + `y2'` (`D' = 2`) in `h3_s2_alt_driver`!
          have hB2f_er_ne : B2f.erase y2 ≠ 0 := Multiset.card_pos.mp (by
            rw [Multiset.card_erase_of_mem hy2, Nat.pred_eq_sub_one]; clear * - hB2f_ge2; omega)
          rcases Multiset.exists_mem_of_ne_zero hB2f_er_ne with ⟨y2', hy2'⟩
          have hy2'_eq : y2' = y2 := hB2f_eq_y2 y2' (Multiset.mem_of_mem_erase hy2')
          have hx2_A : x2 ∈ A := by rw [← hA_sp]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inr hx2)))
          have hy2_B : y2 ∈ B_sc := by rw [← hB_sp]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inr hy2)))
          have hX_alt : X = (3 * x2) ::ₘ mx ::ₘ 2 ::ₘ (A.erase x2).map (3 * ·) := by
            conv_lhs => rw [hX_eq, ← Multiset.cons_erase hx2_A, Multiset.map_cons, Multiset.cons_swap 2 (3 * x2), Multiset.cons_swap mx (3 * x2)]
          have hY_alt : Y = (3 * y2) ::ₘ my ::ₘ (B_sc.erase y2).map (3 * ·) := by
            conv_lhs => rw [hY_eq, ← Multiset.cons_erase hy2_B, Multiset.map_cons, Multiset.cons_swap my (3 * y2)]
          by_cases hB1r_ne : B1r ≠ 0
          · rcases Multiset.exists_mem_of_ne_zero hB1r_ne with ⟨u, hu⟩
            rw [hB1r_1 u hu] at hu
            set A2' := A2r + A2f.erase x2
            set B1' := y2' ::ₘ (B1r.erase 1 + B1f)
            set B2' := (1 ::ₘ B2r) + (B2f.erase y2).erase y2'
            have hAsp' : A1 + A2' = A.erase x2 := by
              rw [← hA_sp, Multiset.erase_add_right_pos A1 (Multiset.mem_add.mpr (Or.inr hx2)),
                Multiset.erase_add_right_pos A2r hx2]
            have hBsp' : B1' + B2' = B_sc.erase y2 := by
              rw [← hB_sp, Multiset.erase_add_right_pos B1 (Multiset.mem_add.mpr (Or.inr hy2)),
                Multiset.erase_add_right_pos B2r hy2]
              have h1 : 1 ::ₘ B1r.erase 1 = B1r := Multiset.cons_erase hu
              have h2 : y2' ::ₘ (B2f.erase y2).erase y2' = B2f.erase y2 := Multiset.cons_erase hy2'
              calc B1' + B2' = (1 ::ₘ B1r.erase 1) + B1f + (B2r + (y2' ::ₘ (B2f.erase y2).erase y2')) := by
                    dsimp only [B1', B2']; simp only [Multiset.cons_add, Multiset.add_cons, Multiset.cons_swap y2' 1]
                _ = B1 + (B2r + B2f.erase y2) := by rw [h1, h2]
            have hdiff0 : (B1'.sum : ℤ) - (A1.sum : ℤ) = 0 := by
              have h1 : B1r.sum = 1 + (B1r.erase 1).sum := by rw [← Multiset.sum_cons, Multiset.cons_erase hu]
              have hB1s : (B1.sum : ℤ) = 1 + ((B1r.erase 1).sum : ℤ) + (B1f.sum : ℤ) := by
                simp only [B1, Multiset.sum_add, h1, Nat.cast_add, Nat.cast_one]
              simp only [B1', Multiset.sum_cons, Multiset.sum_add, Nat.cast_add]
              rw [hy2'_eq]; linarith only [hB1s, hD_eq]
            have hcard1' : A1.card + B1'.card = p - 2 := by
              have hc : B1r.card = 1 + (B1r.erase 1).card := by
                rw [Multiset.card_erase_of_mem hu, Nat.pred_eq_sub_one]
                have := Multiset.card_pos_iff_exists_mem.mpr ⟨1, hu⟩; clear * - this; omega
              simp only [B1', B1, Multiset.card_cons, Multiset.card_add] at hcard1 ⊢; clear * - hcard1 hc; omega
            have h1_in : 1 ∈ A2' + B2' := Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
            refine h3_s2_alt_driver hd_eq hp4 le_rfl hmx3 hmy3 (by clear * - hx2_ge2; omega)
              (by clear * - hy2_ge2; omega) hX_sum hY_sum hXY_pq hX_alt hY_alt hAsp' hBsp'
              (fun a ha => hA_pos a (Multiset.mem_of_mem_erase ha))
              (fun b hb => hB_pos b (Multiset.mem_of_mem_erase hb)) hcard1'
              (by rw [hdiff0]; clear * - hy2_ge2; omega)
              (by rw [hdiff0]; clear * - hx2_ge2; omega) (hgcd_of_1 h1_in)
          · have hB1r0 : B1r = 0 := by push Not at hB1r_ne; exact hB1r_ne
            have hA1r_ne : A1r ≠ 0 := Multiset.card_pos.mp (by rw [hB1r0, add_zero] at hcnt1; clear * - hcnt1; omega)
            rcases Multiset.exists_mem_of_ne_zero hA1r_ne with ⟨u, hu⟩
            rw [hA1r_1 u hu] at hu
            set A1' := A1r.erase 1 + A1f
            set A2' := (1 ::ₘ A2r) + A2f.erase x2
            set B1' := y2' ::ₘ B1
            set B2' := B2r + (B2f.erase y2).erase y2'
            have hAsp' : A1' + A2' = A.erase x2 := by
              rw [← hA_sp, Multiset.erase_add_right_pos A1 (Multiset.mem_add.mpr (Or.inr hx2)),
                Multiset.erase_add_right_pos A2r hx2]
              have h1 : 1 ::ₘ A1r.erase 1 = A1r := Multiset.cons_erase hu
              calc A1' + A2' = (1 ::ₘ A1r.erase 1) + A1f + (A2r + A2f.erase x2) := by
                    dsimp only [A1', A2']; simp only [Multiset.cons_add, Multiset.add_cons]
                _ = A1 + (A2r + A2f.erase x2) := by rw [h1]
            have hBsp' : B1' + B2' = B_sc.erase y2 := by
              rw [← hB_sp, Multiset.erase_add_right_pos B1 (Multiset.mem_add.mpr (Or.inr hy2)),
                Multiset.erase_add_right_pos B2r hy2]
              have h2 : y2' ::ₘ (B2f.erase y2).erase y2' = B2f.erase y2 := Multiset.cons_erase hy2'
              calc B1' + B2' = B1 + (B2r + (y2' ::ₘ (B2f.erase y2).erase y2')) := by
                    dsimp only [B1', B2']; simp only [Multiset.cons_add, Multiset.add_cons]
                _ = B1 + (B2r + B2f.erase y2) := by rw [h2]
            have hdiff2 : (B1'.sum : ℤ) - (A1'.sum : ℤ) = 2 := by
              have h1 : A1r.sum = 1 + (A1r.erase 1).sum := by rw [← Multiset.sum_cons, Multiset.cons_erase hu]
              have hA1s : (A1.sum : ℤ) = 1 + ((A1r.erase 1).sum : ℤ) + (A1f.sum : ℤ) := by
                simp only [A1, Multiset.sum_add, h1, Nat.cast_add, Nat.cast_one]
              simp only [A1', B1', Multiset.sum_cons, Multiset.sum_add, Nat.cast_add]
              rw [hy2'_eq]; linarith only [hA1s, hD_eq]
            have hcard1' : A1'.card + B1'.card = p - 2 := by
              have hc : A1r.card = 1 + (A1r.erase 1).card := by
                rw [Multiset.card_erase_of_mem hu, Nat.pred_eq_sub_one]
                have := Multiset.card_pos_iff_exists_mem.mpr ⟨1, hu⟩; clear * - this; omega
              simp only [A1', B1', A1, Multiset.card_cons, Multiset.card_add] at hcard1 ⊢; clear * - hcard1 hc; omega
            have h1_in : 1 ∈ A2' + B2' := Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
            refine h3_s2_alt_driver hd_eq hp4 le_rfl hmx3 hmy3 (by clear * - hx2_ge2; omega)
              (by clear * - hy2_ge2; omega) hX_sum hY_sum hXY_pq hX_alt hY_alt hAsp' hBsp'
              (fun a ha => hA_pos a (Multiset.mem_of_mem_erase ha))
              (fun b hb => hB_pos b (Multiset.mem_of_mem_erase hb)) hcard1'
              (by rw [hdiff2]; clear * - hy2_ge2; omega)
              (by rw [hdiff2]; clear * - hx2_ge2; omega) (hgcd_of_1 h1_in)
        · -- `B2f.card = 1` and `2 ≤ (A1r + B1r).card`: impossible!
          exfalso
          push Not at hB2f_ge2
          have hc1 : B2f.card = 1 := by have := Multiset.card_pos.mpr hB2f_ne; clear * - hB2f_ge2 this; omega
          have hB2f_sing : B2f = {y2} := by
            have h1 : B2f.erase y2 = 0 := Multiset.card_eq_zero.mp (by rw [Multiset.card_erase_of_mem hy2, hc1]; rfl)
            have h2 := Multiset.cons_erase hy2; rw [h1] at h2; simpa using h2.symm
          have hA2f_s : A2f.sum = A2f.card * x1 := by
            have hsc : ∀ (S : Multiset ℕ), (∀ z ∈ S, z = x1) → S.sum = S.card * x1 := fun S hS => by
              induction S using Multiset.induction_on with
              | empty => simp
              | cons a t ih => rw [Multiset.sum_cons, Multiset.card_cons, hS a (Multiset.mem_cons_self _ _), ih (fun z hz => hS z (Multiset.mem_cons_of_mem hz))]; ring
            exact hsc A2f hA2f_eq_x1
          have hA1f_s : A1f.sum = A1f.card * x1 := by
            have hsc : ∀ (S : Multiset ℕ), (∀ z ∈ S, z = x1) → S.sum = S.card * x1 := fun S hS => by
              induction S using Multiset.induction_on with
              | empty => simp
              | cons a t ih => rw [Multiset.sum_cons, Multiset.card_cons, hS a (Multiset.mem_cons_self _ _), ih (fun z hz => hS z (Multiset.mem_cons_of_mem hz))]; ring
            exact hsc A1f hA1f_eq_x1
          have hA1r_s : A1r.sum = A1r.card := by
            have hsc : ∀ (S : Multiset ℕ), (∀ z ∈ S, z = 1) → S.sum = S.card := fun S hS => by
              induction S using Multiset.induction_on with
              | empty => simp
              | cons a t ih => rw [Multiset.sum_cons, Multiset.card_cons, hS a (Multiset.mem_cons_self _ _), ih (fun z hz => hS z (Multiset.mem_cons_of_mem hz))]; clear * -; omega
            exact hsc A1r hA1r_1
          have hB1_ge_c : B1.card ≤ B1.sum := by
            have h1 : 1 * B1.card ≤ B1.sum := multiset_sum_ge_mul_card_comm (fun b hb => hB_pos b (by rw [← hB_sp]; exact Multiset.mem_add.mpr (Or.inl hb)))
            simpa using h1
          have hA2B2_card : A2.card + B2.card = q - 1 := by
            have hcA : A1.card + A2.card = A.card := by rw [← Multiset.card_add, hA_sp]
            have hcB : B1.card + B2.card = B_sc.card := by rw [← Multiset.card_add, hB_sp]
            clear * - hcA hcB hcard1 hAB_sum_card hp4 hpq; omega
          have hB_sp_c : B1.card + B2.card = B_sc.card := by rw [← Multiset.card_add, hB_sp]
          rcases h2r_cases with ⟨hA2r, hB2r⟩ | ⟨hA2r, hB2r⟩
          · -- `A2 = {1} + x1^m, B2 = {y2}`: `B2.card = 1`, so `B1.card ≥ 2`, `A1.card ≤ p - 4`, `m ≥ p - 3`!
            have hcB2 : B2.card = 1 := by simp [B2, hB2r, hB2f_sing]
            have hcA2 : A2.card = 1 + A2f.card := by simp [A2, hA2r]; clear * -; omega
            have hm_ge : p - 3 ≤ A2f.card := by clear * - hA2B2_card hcA2 hcB2 hpq hp4; omega
            have hB1_ge2 : 2 ≤ B1.card := by clear * - hB_sp_c hcB2 hB_card; omega
            have hA1_le : A1.card ≤ p - 4 := by clear * - hcard1 hB1_ge2 hp4; omega
            have hA1_sum_le : A1.sum ≤ (p - 4) * x1 := by
              have h1 : A1r.card * 1 ≤ A1r.card * x1 := Nat.mul_le_mul_left _ (by clear * - hx1_ge2; omega)
              have h2 : A1.sum ≤ A1.card * x1 := by
                simp only [A1, Multiset.sum_add, Multiset.card_add, hA1r_s, hA1f_s, add_mul]; clear * - h1; omega
              exact le_trans h2 (Nat.mul_le_mul_right x1 hA1_le)
            have hy2_eq : y2 = 1 + A2f.card * x1 := by
              dsimp only [A2, B2] at htie; rw [hA2r, hB2r, hB2f_sing] at htie; simp only [zero_add, Multiset.sum_add, Multiset.sum_singleton] at htie
              rw [hA2f_s] at htie; exact htie.symm
            have hm_mul : (p - 3) * x1 ≤ A2f.card * x1 := Nat.mul_le_mul_right x1 hm_ge
            have hpx : (p - 4) * x1 + x1 = (p - 3) * x1 := by
              rw [← add_one_mul]; congr 1; clear * - hp4; omega
            clear * - hD_eq hy2_eq hA1_sum_le hm_mul hpx hx1_ge2; omega
          · -- `A2 = x1^m, B2 = {1, y2}`: `A1r = 0` (by `¬ Move 2` since `my ≥ 8`), so `B1r.card ≥ 2` ⇒ `A1.card ≤ p - 4`!
            have hA1r0 : A1r = 0 := by
              by_contra hne
              rcases Multiset.exists_mem_of_ne_zero hne with ⟨u, hu⟩
              rw [hA1r_1 u hu] at hu
              exact hM2a ⟨hu, hB2r, by clear * - hmy_rel hmx_lo hx1_ge2 hy2_ge2; omega⟩
            have hB1r_ge2 : 2 ≤ B1r.card := by rw [hA1r0, zero_add] at hcnt1; exact hcnt1
            have hcB2 : B2.card = 2 := by simp [B2, hB2r, hB2f_sing]
            have hcA2 : A2.card = A2f.card := by simp [A2, hA2r]
            have hm_ge : p - 3 ≤ A2f.card := by clear * - hA2B2_card hcA2 hcB2 hpq hp4; omega
            have hA1_le : A1.card ≤ p - 4 := by
              have hB1c : 2 ≤ B1.card := by simp only [B1, Multiset.card_add]; clear * - hB1r_ge2; omega
              clear * - hcard1 hB1c hp4; omega
            have hA1_sum_le : A1.sum ≤ (p - 4) * x1 := by
              simp only [A1, hA1r0, zero_add, hA1f_s]
              exact Nat.mul_le_mul_right x1 (by simp only [A1, hA1r0, zero_add] at hA1_le; exact hA1_le)
            have hy2_eq : y2 + 1 = A2f.card * x1 := by
              dsimp only [A2, B2] at htie; rw [hA2r, hB2r, hB2f_sing] at htie; simp only [zero_add, Multiset.sum_add, Multiset.sum_singleton] at htie
              rw [hA2f_s] at htie; clear * - htie; omega
            have hm_mul : (p - 3) * x1 ≤ A2f.card * x1 := Nat.mul_le_mul_right x1 hm_ge
            have hpx : (p - 4) * x1 + x1 = (p - 3) * x1 := by
              rw [← add_one_mul]; congr 1; clear * - hp4; omega
            have hB1_ge2 : 2 ≤ B1.sum := by
              have h1 : 2 ≤ B1.card := by simp only [B1, Multiset.card_add]; clear * - hB1r_ge2; omega
              exact le_trans h1 hB1_ge_c
            clear * - hD_eq hy2_eq hA1_sum_le hm_mul hpx hB1_ge2 hx1_ge2; omega
    · -- `A1f = 0`: `A1 = A1r` is all `1`s; `B2r = {1}` contradicts Move 2, `A2r = {1}` closes via `h3_s2_alt_xy`!
      have hA1f0 : A1f = 0 := by push Not at hA1f_ne; exact hA1f_ne
      have hA1_eq : A1 = A1r := by simp [A1, hA1f0]
      have hA1r_sum : A1r.sum = A1r.card := by
        have hsc : ∀ (S : Multiset ℕ), (∀ z ∈ S, z = 1) → S.sum = S.card := fun S hS => by
          induction S using Multiset.induction_on with
          | empty => simp
          | cons a t ih => rw [Multiset.sum_cons, Multiset.card_cons, hS a (Multiset.mem_cons_self _ _), ih (fun z hz => hS z (Multiset.mem_cons_of_mem hz))]; clear * -; omega
        exact hsc A1r hA1r_1
      have hA1r_ge1 : 1 ≤ A1r.card := by
        rw [hA1_eq, hA1r_sum] at hD_le_neg1; clear * - hD_le_neg1 hy2_ge2; omega
      have h1_A1r : 1 ∈ A1r := by
        rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hA1r_ge1) with ⟨u, hu⟩
        rwa [hA1r_1 u hu] at hu
      rcases h2r_cases with ⟨hA2r, hB2r⟩ | ⟨_, hB2r⟩
      · -- `A2r = {1}, B2r = 0`: call `h3_s2_alt_xy` with `A_r = {1}`!
        obtain ⟨a_g, ha_g, hA_le_ag⟩ := multiset_exists_max (Multiset.card_pos.mp (by clear * - hA_card; omega : 0 < A.card))
        obtain ⟨b_g, hb_g, hB_le_bg⟩ := multiset_exists_max (Multiset.card_pos.mp (by clear * - hB_card; omega : 0 < B_sc.card))
        have hag_ge2 : 2 ≤ a_g := le_trans hx2_ge2 (hA_le_ag x2 (by rw [← hA_sp]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inr hx2)))))
        have hbg_ge2 : 2 ≤ b_g := le_trans hy2_ge2 (hB_le_bg y2 (by rw [← hB_sp]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inr hy2)))))
        have h1_Arem : 1 ∈ A.erase a_g := (Multiset.mem_erase_of_ne (by clear * - hag_ge2; omega)).mpr
          (by rw [← hA_sp]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl h1_A1r))))
        set A_f := (A.erase a_g).erase 1; set B_rem := B_sc.erase b_g
        have hAf_c : A_f.card = A.card - 2 := by
          rw [Multiset.card_erase_of_mem h1_Arem, Nat.pred_eq_sub_one, Multiset.card_erase_of_mem ha_g, Nat.pred_eq_sub_one]; clear * -; omega
        have hBrem_c : B_rem.card = B_sc.card - 1 := by rw [Multiset.card_erase_of_mem hb_g, Nat.pred_eq_sub_one]
        have hA1_c : A1r.card + B1.card = p - 2 := by rw [← hA1_eq]; exact hcard1
        have hA_c : A.card = A1r.card + 1 + A2f.card := by
          have := congrArg Multiset.card hA_sp; rw [Multiset.card_add, hA1_eq] at this
          simp only [A2, hA2r, Multiset.card_add, Multiset.card_singleton] at this; clear * - this; omega
        have hB_c : B_sc.card = B1.card + B2f.card := by
          have := congrArg Multiset.card hB_sp; simp only [B2, hB2r, zero_add, Multiset.card_add] at this; exact this.symm
        exfalso
        refine hnot_Alt ⟨a_g, b_g, A_f, {1}, B_rem, 0, ha_g, hA_le_ag, hb_g, hB_le_bg,
          by rw [add_comm, Multiset.singleton_add, Multiset.cons_erase h1_Arem],
          add_zero _, add_zero _, ?_, ?_⟩
        · -- `(A-LO)`
          change (if r * b_g = 3 then (1 : ℤ) else -(((r * b_g - 4) / r : ℕ) : ℤ)) ≤ (maxSum (B_rem.sort (· ≤ ·)) ((p - 2) - ((p - 2) - B_rem.card)) : ℤ) - (minSum (A_f.sort (· ≤ ·)) ((p - 2) - B_rem.card) : ℤ)
          have hL_bg2 : (if r * b_g = 3 then (1 : ℤ) else -(((r * b_g - 4) / r : ℕ) : ℤ)) + (b_g : ℤ) ≤ 2 := by
            split_ifs with h3
            · have := Nat.mul_le_mul hr3 hbg_ge2; clear * - h3 this; omega
            · have h1 : r * (b_g - 2) ≤ r * b_g - 4 := by
                have h2 : r * (b_g - 2) + 2 * r = r * b_g := by
                  have : (b_g - 2) + 2 = b_g := by clear * - hbg_ge2; omega
                  calc r * (b_g - 2) + 2 * r = r * ((b_g - 2) + 2) := by ring
                    _ = r * b_g := by rw [this]
                clear * - h2 hr3; omega
              have h2 : b_g - 2 ≤ (r * b_g - 4) / r := by
                have := Nat.div_le_div_right (c := r) h1
                rwa [Nat.mul_div_cancel_left _ (by clear * - hr3; omega)] at this
              have h2Z : ((b_g - 2 : ℕ) : ℤ) ≤ (((r * b_g - 4) / r : ℕ) : ℤ) := by exact_mod_cast h2
              clear * - h2Z hbg_ge2; omega
          by_cases hBrem_ge : p - 2 ≤ B_rem.card
          · have hsub : p - 2 - B_rem.card = 0 := Nat.sub_eq_zero_of_le hBrem_ge
            rw [hsub, Nat.sub_zero, minSum_zero, Nat.cast_zero, sub_zero]
            have hmax2 : 2 ≤ maxSum (B_rem.sort (· ≤ ·)) (p - 2) := by
              rcases multiset_split_maxSum B_rem (p - 2) hBrem_ge with ⟨S, _, hsp, hSc, hSs, _, _⟩
              have h1 : 1 * S.card ≤ S.sum := multiset_sum_ge_mul_card_comm (fun b hb => by
                have hb' : b ∈ B_rem := by rw [hsp]; exact Multiset.mem_add.mpr (Or.inl hb)
                exact hB_pos b (Multiset.mem_of_mem_erase hb'))
              rw [one_mul, hSc, hSs] at h1; clear * - h1 hp4; omega
            clear * - hL_bg2 hbg_ge2 hmax2; omega
          · push Not at hBrem_ge
            have hsub_eq : p - 2 - (p - 2 - B_rem.card) = B_rem.card := by clear * - hBrem_ge; omega
            rw [hsub_eq]
            have hmaxB : maxSum (B_rem.sort (· ≤ ·)) B_rem.card = B_rem.sum := by
              rcases multiset_split_maxSum B_rem B_rem.card le_rfl with ⟨S, R, hsp, hSc, hSs, _, _⟩
              have hR0 : R = 0 := Multiset.card_eq_zero.mp (by have := congrArg Multiset.card hsp; rw [Multiset.card_add, hSc] at this; clear * - this; omega)
              rw [hR0, add_zero] at hsp; rw [← hSs, ← hsp]
            have hBrem_sum : B_rem.sum + b_g = B_sc.sum := by
              rw [add_comm, ← Multiset.sum_cons, Multiset.cons_erase hb_g]
            have hAf_cnt1 : A1r.card ≤ A_f.count 1 := by
              rw [Multiset.count_erase_self, Multiset.count_erase_of_ne (by clear * - hag_ge2; omega)]
              have hAc1 : A1r.card + 1 ≤ A.count 1 := by
                rw [← hA_sp, Multiset.count_add, hA1_eq]
                have hA1c : A1r.count 1 = A1r.card := by
                  have hrep : A1r = Multiset.replicate A1r.card 1 := Multiset.eq_replicate.mpr ⟨rfl, hA1r_1⟩
                  conv_lhs => rw [hrep]; exact Multiset.count_replicate_self _ _
                have hA2c : 1 ≤ A2.count 1 := by simp [A2, hA2r]
                clear * - hA1c hA2c; omega
              clear * - hAc1; omega
            have hm_le_A1r : p - 2 - B_rem.card ≤ A1r.card := by
              have hB2fc : 1 ≤ B2f.card := Multiset.card_pos.mpr hB2f_ne
              clear * - hBrem_c hB_c hA1_c hB2fc hB_card; omega
            have hminA : minSum (A_f.sort (· ≤ ·)) (p - 2 - B_rem.card) = p - 2 - B_rem.card :=
              minSum_eq_self_of_count_one
                (fun a ha => hA_pos a (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase ha)))
                (le_trans hm_le_A1r hAf_cnt1)
            have hm_le_A2f : p - 2 - B_rem.card ≤ A2f.card + 1 - B1.card := by
              clear * - hBrem_c hAB_sum_card hpq hA_c hA1_c hB_card hp4; omega
            have hB1_sum : B1.card ≤ B1.sum := by
              have h1 : 1 * B1.card ≤ B1.sum := multiset_sum_ge_mul_card_comm (fun b hb => hB_pos b (by rw [← hB_sp]; exact Multiset.mem_add.mpr (Or.inl hb)))
              simpa using h1
            have hA2f_2sum : 2 * A2f.card ≤ A2f.sum := multiset_sum_ge_mul_card_comm hA2f_2
            have hB2f_2sum : 2 * B2f.card ≤ B2f.sum := multiset_sum_ge_mul_card_comm hB2f_2
            have hB2_eq_A2 : B2f.sum = 1 + A2f.sum := by
              dsimp only [A2, B2] at htie; rw [hA2r, hB2r] at htie; simpa using htie.symm
            have hBs_eq : B_sc.sum = B1.sum + B2f.sum := by
              rw [← hB_sp]; simp only [B2, hB2r, zero_add, Multiset.sum_add]
            rw [hmaxB, hminA]
            by_cases hB1_0 : B1.card = 0
            · have hB2fc : 3 ≤ B2f.card := by clear * - hB_c hB1_0 hB_card; omega
              clear * - hBrem_sum hL_bg2 hm_le_A2f hB2f_2sum hB2_eq_A2 hBs_eq hA2f_2sum hB2fc; omega
            · clear * - hBrem_sum hL_bg2 hm_le_A2f hB1_sum hA2f_2sum hB2_eq_A2 hBs_eq hB1_0; omega
        · -- `(A-HI)`
          change (minSum (B_rem.sort (· ≤ ·)) ((p - 2) - min A_f.card (p - 2)) : ℤ) - (maxSum (A_f.sort (· ≤ ·)) (min A_f.card (p - 2)) : ℤ) ≤ (a_g : ℤ)
          by_cases hAf_ge : p - 2 ≤ A_f.card
          · rw [min_eq_right hAf_ge, Nat.sub_self, minSum_zero, Nat.cast_zero, zero_sub]
            clear * - hag_ge2; omega
          · push Not at hAf_ge
            rw [min_eq_left (le_of_lt hAf_ge)]
            have hmaxA : maxSum (A_f.sort (· ≤ ·)) A_f.card = A_f.sum := by
              rcases multiset_split_maxSum A_f A_f.card le_rfl with ⟨S, R, hsp, hSc, hSs, _, _⟩
              have hR0 : R = 0 := Multiset.card_eq_zero.mp (by have := congrArg Multiset.card hsp; rw [Multiset.card_add, hSc] at this; clear * - this; omega)
              rw [hR0, add_zero] at hsp; rw [← hSs, ← hsp]
            have hAf_sum : A_f.sum + a_g + 1 = A.sum := by
              have h1 : A_f.sum + 1 = (A.erase a_g).sum := by rw [add_comm, ← Multiset.sum_cons, Multiset.cons_erase h1_Arem]
              have h2 : (A.erase a_g).sum + a_g = A.sum := by rw [add_comm, ← Multiset.sum_cons, Multiset.cons_erase ha_g]
              clear * - h1 h2; omega
            have hk_le_B1 : p - 2 - A_f.card ≤ B1.card := by
              have hA2fc : 1 ≤ A2f.card := Multiset.card_pos.mpr hA2f_ne
              clear * - hAf_c hA_c hA1_c hA2fc; omega
            have hminB_le : minSum (B_rem.sort (· ≤ ·)) (p - 2 - A_f.card) ≤ B1.sum :=
              minSum_erase_max_le_subsum hB_sp hb_g hB_le_bg hk_le_B1
                (by rw [hBrem_c, hB_c]; have := Multiset.card_pos.mpr hB2f_ne; clear * - hk_le_B1 this; omega)
            have hAs_ge : A1r.card + 1 ≤ A.sum := by
              rw [← hA_sp]; simp only [A1, A2, hA1f0, hA2r, add_zero, Multiset.sum_add, Multiset.sum_singleton, hA1r_sum]; clear * -; omega
            rw [hmaxA]; rw [hA1_eq, hA1r_sum] at hD_le_neg1
            clear * - hAf_sum hminB_le hAs_ge hD_le_neg1 hy2_ge2; omega
      · exfalso; exact hM2a ⟨h1_A1r, hB2r, by clear * - hmy_big hr3; omega⟩

/-- Helper: jump resolution for `h3_s2_n1_le` (`M1` jump at `k0` forces `r = 3`, `my = 3 * qy`,
    constant tails `A_f = qx^|Af|, B_f = qy^|Bf|`, and closes via `n1 = 1` or `Alt-XY`). -/

private lemma proof_H3_H1 :
    sub_H3_H1 := by
  intro d p q s mx my r X Y A B_sc A1r A1f A2r A2f B1r B1f B2r B2f
    hd_eq hp4 hpq hr3 hr_odd hmx3 hmy3 hX_sum hY_sum hXY_pq hX_eq hY_eq
    hA_card hB_card hA_pos hB_pos hA_le hB_le hAsp hBsp hA1r hB1r h2r
    hA1f hA2f hB1f hB2f hc1 hsum hnot_Alt
  exact h3_s2_n1_break_tie hd_eq hp4 hpq hr3 hr_odd hmx3 hmy3 hX_sum hY_sum hXY_pq hX_eq hY_eq
    hA_card hB_card hA_pos hB_pos hA_le hB_le hAsp hBsp hA1r hB1r h2r hA1f hA2f hB1f hB2f hc1 hsum hnot_Alt

private def maxGapOk (G : ℕ) (L : List ℕ) : Prop :=
  ∀ i (hi : i + 1 < L.length), L[i + 1] ≤ L[i] + G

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

private lemma list_split_take_drop (L : List ℕ) (k : ℕ) (hk : k ≤ L.length) :
    ((L.take k : List ℕ) : Multiset ℕ) + ((L.drop k : List ℕ) : Multiset ℕ) = (L : Multiset ℕ) ∧
    ((L.take k : List ℕ) : Multiset ℕ).card = k ∧
    ((L.take k : List ℕ) : Multiset ℕ).sum = minSum L k := by
  refine ⟨by rw [Multiset.coe_add, List.take_append_drop], ?_, ?_⟩
  · simp [List.length_take, Nat.min_eq_left hk]
  · simp [minSum]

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

private lemma sl_H3_H2_realizable_swap_bc {d : ℕ} {a b c : Multiset ℕ}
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

/-- Leaf-free / arbitrary-parity `C_{2k}` equal-list base + `m`-stars attached to black vertices
    (`z`), producing `(k + T1, k + T2)` faces, `L + m^{T1+T2}` on `y`, and `L[i] + (r1 i + r2 i)*m`
    on `z` while preserving the full `uE, uO` invariant for chaining. -/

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

/-- Universal `w1 ≠ v1` marked-edge multi-tree whenever `2 ∈ br + cr` and every other element
    of `br + cr` is `≥ 3` (automatic in Section 5 since `M.count 2 = 1`, ZERO odd needed!). -/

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

private lemma glue_c2k_stars_y_1mt {d p q s m w_att d2 : ℕ} (L : List ℕ)
    (hk : 2 ≤ L.length) (hL : ∀ x ∈ L, 2 ≤ x) (hm : 2 ≤ m)
    (r1 r2 : Fin L.length → ℕ) {B C B2 C2 : Multiset ℕ}
    (hr0 : r1 ⟨0, by omega⟩ = 0 ∧ r2 ⟨0, by omega⟩ = 0)
    (hd_eq : p + q + s = d)
    (hd2_eq : L.sum + ((∑ i : Fin L.length, r1 i) + (∑ i : Fin L.length, r2 i)) * m + d2 = d)
    (hp_eq : L.length + (∑ i : Fin L.length, r1 i) = p)
    (hq_eq : L.length + (∑ i : Fin L.length, r2 i) + (B2.card + C2.card) = q)
    (h2_le : B2.card + C2.card ≤ d2)
    (hB_eq : B = (L[0]'(by omega) + w_att) ::ₘ
      ((Multiset.ofList (List.ofFn fun i : Fin L.length => L[i.val] + (r1 i + r2 i) * m)).erase (L[0]'(by omega))) + B2)
    (hC_eq : C = (L : Multiset ℕ) + Multiset.replicate ((∑ i : Fin L.length, r1 i) + (∑ i : Fin L.length, r2 i)) m + C2)
    (ht2 : HasMultiTree d2 (w_att ::ₘ B2) C2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  exact sl_H3_H2_realizable_swap_bc (glue_c2k_stars_z_1mt L hk hL hm r1 r2 hr0 hd_eq hd2_eq hp_eq
    (by rw [add_comm C2.card B2.card]; exact hq_eq) (by rw [add_comm]; exact h2_le) hC_eq hB_eq
    (multiTree_symm ht2))

private lemma glue_c2k_const_1mt_z {d p q s r v_att d2 : ℕ}
    (hp2 : 2 ≤ p) (hr2 : 2 ≤ r) {B C B2 C2 : Multiset ℕ}
    (hd_eq : p + q + s = d) (hd2_eq : p * r + d2 = d)
    (hq_eq : p + (B2.card + C2.card) = q) (h2_le : B2.card + C2.card ≤ d2)
    (hB_eq : B = Multiset.replicate p r + B2)
    (hC_eq : C = (r + v_att) ::ₘ (Multiset.replicate (p - 1) r + C2))
    (ht2 : HasMultiTree d2 B2 (v_att ::ₘ C2)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let L : List ℕ := List.replicate p r
  have hlen : L.length = p := List.length_replicate
  have hsum : L.sum = p * r := by simp [L]
  have hL2 : ∀ x ∈ L, 2 ≤ x := fun x hx => by
    rw [List.mem_replicate] at hx; rw [hx.2]; exact hr2
  have hL0 : L[0]'(by rw [hlen]; omega) = r := by simp [L]
  have hofFn : (Multiset.ofList (List.ofFn fun i : Fin L.length => L[i.val] + (0 + 0) * r)) =
      Multiset.replicate p r := by
    have h1 : (List.ofFn fun i : Fin L.length => L[i.val] + (0 + 0) * r) = List.replicate p r := by
      apply List.ext_getElem (by simp [hlen])
      intro i hi1 hi2; simp [L]
    rw [h1]; rfl
  have her : (Multiset.replicate p r).erase r = Multiset.replicate (p - 1) r := by
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by clear * - hp2; omega⟩
    rw [Multiset.replicate_succ, Multiset.erase_cons_head]; simp
  refine glue_c2k_stars_z_1mt L (by rw [hlen]; exact hp2) hL2 hr2 (fun _ => 0) (fun _ => 0)
    ⟨rfl, rfl⟩ hd_eq ?_ ?_ ?_ h2_le ?_ ?_ ht2
  · simp [hsum, hd2_eq]
  · simp [hlen]
  · simp [hlen, hq_eq]
  · simp only [Finset.sum_const_zero, add_zero, Multiset.replicate_zero, hB_eq]; rfl
  · simp only [hL0, hofFn, her, hC_eq, Multiset.cons_add]

private lemma glue_c2k_const_1mt_y {d p q s r w_att d2 : ℕ}
    (hp2 : 2 ≤ p) (hr2 : 2 ≤ r) {B C B2 C2 : Multiset ℕ}
    (hd_eq : p + q + s = d) (hd2_eq : p * r + d2 = d)
    (hq_eq : p + (B2.card + C2.card) = q) (h2_le : B2.card + C2.card ≤ d2)
    (hB_eq : B = (r + w_att) ::ₘ (Multiset.replicate (p - 1) r + B2))
    (hC_eq : C = Multiset.replicate p r + C2)
    (ht2 : HasMultiTree d2 (w_att ::ₘ B2) C2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z :=
  sl_H3_H2_realizable_swap_bc (glue_c2k_const_1mt_z hp2 hr2 hd_eq hd2_eq
    (by rw [add_comm C2.card B2.card]; exact hq_eq) (by rw [add_comm]; exact h2_le)
    hC_eq hB_eq (multiTree_symm ht2))

/-- Core Stratum 2 scaled `T2` validity lemma: if `X2 = r * A2`, `Y2 = r * B2`, `w2 ≠ v2`,
    and `g_sc * (2 * (|A2| + |B2|) - 1) ≤ A2.sum + B2.sum` for the scaled gcd `g_sc`, then
    `HasMultiTreeEdgeAt d2 (w2 ::ₘ X2) (v2 ::ₘ Y2) w2 v2` holds. -/

private lemma h3_s2_m1_star_x0 {d p q s mx my r : ℕ} {X Y A B_sc : Multiset ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (_hpq : p ≤ q)
    (hr3 : 3 ≤ r) (hmx3 : 3 ≤ mx) (hmy3 : 3 ≤ my)
    (hX_sum : X.sum = d) (hY_sum : Y.sum = d) (hXY_pq : X.card + Y.card = p + q)
    (hX_eq : X = mx ::ₘ 2 ::ₘ A.map (r * ·)) (hY_eq : Y = my ::ₘ B_sc.map (r * ·))
    (hA_pos : ∀ a ∈ A, 1 ≤ a) (hB_pos : ∀ b ∈ B_sc, 1 ≤ b)
    {B1 B2 : Multiset ℕ} (hB_split : B1 + B2 = B_sc) (hB1_card : B1.card = p - 1)
    (hB1_sum : r * B1.sum ≤ mx - 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = X ∧ fullCycleType z = Y ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hmap_sum : ∀ S : Multiset ℕ, (S.map (r * ·)).sum = r * S.sum := fun S => by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih, mul_add]
  have hB1_ne : B1 ≠ 0 := Multiset.card_pos.mp (by clear * - hp4 hB1_card; omega)
  set X1 : Multiset ℕ := 0 with hX1_def
  set X2 : Multiset ℕ := 2 ::ₘ A.map (r * ·) with hX2_def
  set Y1 : Multiset ℕ := B1.map (r * ·) with hY1_def
  set Y2 : Multiset ℕ := B2.map (r * ·) with hY2_def
  have hX_split : X = mx ::ₘ (X1 + X2) := by rw [hX_eq, hX1_def, hX2_def, zero_add]
  have hY_split : Y = my ::ₘ (Y1 + Y2) := by rw [hY_eq, hY1_def, hY2_def, ← Multiset.map_add, hB_split]
  have hX1_ge2 : ∀ x ∈ X1, 2 ≤ x := fun x hx => by simp [hX1_def] at hx
  have hX2_ge2 : ∀ x ∈ X2, 2 ≤ x := fun x hx => by
    rw [hX2_def] at hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact le_rfl
    · rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩
      have := Nat.mul_le_mul hr3 (hA_pos a ha); clear * - this; omega
  have hY1_ge2 : ∀ y ∈ Y1, 2 ≤ y := fun y hy => by
    rcases Multiset.mem_map.mp hy with ⟨b, hb, rfl⟩
    have := Nat.mul_le_mul hr3 (hB_pos b (by rw [← hB_split]; exact Multiset.mem_add.mpr (Or.inl hb)))
    clear * - this; omega
  have hY2_ge2 : ∀ y ∈ Y2, 2 ≤ y := fun y hy => by
    rcases Multiset.mem_map.mp hy with ⟨b, hb, rfl⟩
    have := Nat.mul_le_mul hr3 (hB_pos b (by rw [← hB_split]; exact Multiset.mem_add.mpr (Or.inr hb)))
    clear * - this; omega
  set w1 : ℕ := 1 + r * B1.sum
  have hw1_1 : 1 ≤ w1 := by clear * -; omega
  have hw1_lt : w1 < mx := by clear * - hB1_sum hmx3; omega
  have hv1_lt : 1 < my := by clear * - hmy3; omega
  have hsum1 : w1 + X1.sum = 1 + Y1.sum := by simp [w1, hX1_def, hY1_def, hmap_sum]
  have hXs : X.sum = mx + 2 + r * A.sum := by
    rw [hX_eq, hX2_def]; simp only [Multiset.sum_cons, hmap_sum]; ring
  have hYs : Y.sum = my + r * B1.sum + r * B2.sum := by
    rw [hY_eq, ← hB_split]; simp only [Multiset.sum_cons, Multiset.map_add, Multiset.sum_add, hmap_sum]; ring
  have hsum2 : (mx - w1) + X2.sum = (my - 1) + Y2.sum := by
    have hX2s : X2.sum = 2 + r * A.sum := by simp [hX2_def, hmap_sum]
    have hY2s : Y2.sum = r * B2.sum := by simp [hY2_def, hmap_sum]
    clear * - hX_sum hY_sum hXs hYs hX2s hY2s hw1_lt hmy3; omega
  have hne2 : mx - w1 ≠ my - 1 := by
    intro h
    have hdiff : (mx : ℤ) - (my : ℤ) = (r : ℤ) * (B1.sum : ℤ) := by
      have : mx - (1 + r * B1.sum) = my - 1 := h
      clear * - this hw1_lt hmy3; omega
    have hsum_eq : (mx : ℤ) + 2 + (r : ℤ) * (A.sum : ℤ) = (my : ℤ) + (r : ℤ) * (B1.sum : ℤ) + (r : ℤ) * (B2.sum : ℤ) := by
      exact_mod_cast (show mx + 2 + r * A.sum = my + r * B1.sum + r * B2.sum by rw [← hXs, ← hYs, hX_sum, hY_sum])
    have hr2 : (r : ℤ) * ((B2.sum : ℤ) - (A.sum : ℤ)) = 2 := by linarith
    have hdiv : r ∣ 2 := Int.ofNat_dvd.mp ⟨(B2.sum : ℤ) - (A.sum : ℤ), hr2.symm⟩
    have := Nat.le_of_dvd (by decide) hdiv; clear * - hr3 this; omega
  have ht1 : HasMultiTreeEdgeAt (w1 + X1.sum) (w1 ::ₘ X1) (1 ::ₘ Y1) w1 1 := by
    rw [hX1_def, Multiset.sum_zero, add_zero]
    exact singleton_star_edgeAt le_rfl (by simpa [hY1_def] using hB1_ne)
      (fun y hy => by have := hY1_ge2 y hy; clear * - this; omega)
      (by simp [w1, hY1_def, hmap_sum])
  have ht2 : HasMultiTreeEdgeAt ((mx - w1) + X2.sum) ((mx - w1) ::ₘ X2) ((my - 1) ::ₘ Y2) (mx - w1) (my - 1) := by
    by_cases hY20 : Y2 = 0
    · rw [hY20] at hsum2 ⊢
      have hdv : mx - w1 + X2.sum = my - 1 := by simpa using hsum2
      rw [hdv]
      exact edgeAt_symm (singleton_star_edgeAt (by clear * - hw1_lt; omega) Multiset.cons_ne_zero
        (fun x hx => by have := hX2_ge2 x hx; clear * - this; omega) hdv)
    · refine edgeAt_of_unique_two (by clear * - hw1_lt; omega) (by clear * - hmy3; omega) hne2
        hX2_ge2 hY2_ge2 rfl hsum2.symm
        (Multiset.mem_add.mpr (Or.inl (by rw [hX2_def]; exact Multiset.mem_cons_self _ _))) ?_
      intro z hz
      have h1 : (X2 + Y2).erase 2 = A.map (r * ·) + B2.map (r * ·) := by
        rw [hX2_def, hY2_def, Multiset.cons_add, Multiset.erase_cons_head]
      rw [h1] at hz
      rcases Multiset.mem_add.mp hz with hzA | hzB
      · rcases Multiset.mem_map.mp hzA with ⟨a, ha, rfl⟩
        have := Nat.mul_le_mul hr3 (hA_pos a ha); clear * - this; omega
      · rcases Multiset.mem_map.mp hzB with ⟨b, hb, rfl⟩
        have := Nat.mul_le_mul hr3 (hB_pos b (by rw [← hB_split]; exact Multiset.mem_add.mpr (Or.inr hb)))
        clear * - this; omega
  have hcard1' : X1.card + Y1.card + 1 = p := by
    simp only [hX1_def, hY1_def, Multiset.card_zero, zero_add, Multiset.card_map, hB1_card]
    clear * - hp4; omega
  have hcard2' : X2.card + Y2.card + 1 = q := by
    have hXc : X.card = 1 + X1.card + X2.card := by rw [hX_split]; simp; omega
    have hYc : Y.card = 1 + Y1.card + Y2.card := by rw [hY_split]; simp; omega
    clear * - hXY_pq hXc hYc hcard1'; omega
  exact glue_2edge_driver hd_eq hX_split hY_split
    (Nat.add_sub_of_le (le_of_lt hw1_lt)) (Nat.add_sub_of_le (le_of_lt hv1_lt))
    hcard1' hcard2' hX_sum hsum1 hX1_ge2 hY1_ge2 hX2_ge2 hY2_ge2
    hw1_1 le_rfl (by clear * - hw1_lt; omega) (by clear * - hmy3; omega) ht1 ht2

private lemma h3_s2_m1_star_y0 {d p q s mx my r : ℕ} {X Y A B_sc : Multiset ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (_hpq : p ≤ q)
    (hr3 : 3 ≤ r) (hmx3 : 3 ≤ mx) (hmy3 : 3 ≤ my)
    (hX_sum : X.sum = d) (hY_sum : Y.sum = d) (hXY_pq : X.card + Y.card = p + q)
    (hX_eq : X = mx ::ₘ 2 ::ₘ A.map (r * ·)) (hY_eq : Y = my ::ₘ B_sc.map (r * ·))
    (hA_pos : ∀ a ∈ A, 1 ≤ a) (hB_pos : ∀ b ∈ B_sc, 1 ≤ b)
    {A1 A2 : Multiset ℕ} (hA_split : A1 + A2 = A) (hA1_card : A1.card = p - 1)
    (hA1_sum : r * A1.sum ≤ my - 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = X ∧ fullCycleType z = Y ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hmap_sum : ∀ S : Multiset ℕ, (S.map (r * ·)).sum = r * S.sum := fun S => by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih, mul_add]
  have hA1_ne : A1 ≠ 0 := Multiset.card_pos.mp (by clear * - hp4 hA1_card; omega)
  set X1 : Multiset ℕ := A1.map (r * ·) with hX1_def
  set X2 : Multiset ℕ := 2 ::ₘ A2.map (r * ·) with hX2_def
  set Y1 : Multiset ℕ := 0 with hY1_def
  set Y2 : Multiset ℕ := B_sc.map (r * ·) with hY2_def
  have hX_split : X = mx ::ₘ (X1 + X2) := by
    rw [hX_eq, hX1_def, hX2_def, Multiset.add_cons, ← Multiset.map_add, hA_split]
  have hY_split : Y = my ::ₘ (Y1 + Y2) := by rw [hY_eq, hY1_def, hY2_def, zero_add]
  have hX1_ge2 : ∀ x ∈ X1, 2 ≤ x := fun x hx => by
    rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩
    have := Nat.mul_le_mul hr3 (hA_pos a (by rw [← hA_split]; exact Multiset.mem_add.mpr (Or.inl ha)))
    clear * - this; omega
  have hX2_ge2 : ∀ x ∈ X2, 2 ≤ x := fun x hx => by
    rw [hX2_def] at hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact le_rfl
    · rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩
      have := Nat.mul_le_mul hr3 (hA_pos a (by rw [← hA_split]; exact Multiset.mem_add.mpr (Or.inr ha)))
      clear * - this; omega
  have hY1_ge2 : ∀ y ∈ Y1, 2 ≤ y := fun y hy => by simp [hY1_def] at hy
  have hY2_ge2 : ∀ y ∈ Y2, 2 ≤ y := fun y hy => by
    rcases Multiset.mem_map.mp hy with ⟨b, hb, rfl⟩
    have := Nat.mul_le_mul hr3 (hB_pos b hb); clear * - this; omega
  set v1 : ℕ := 1 + r * A1.sum
  have hw1_lt : 1 < mx := by clear * - hmx3; omega
  have hv1_1 : 1 ≤ v1 := by clear * -; omega
  have hv1_lt : v1 < my := by clear * - hA1_sum hmy3; omega
  have hsum1 : 1 + X1.sum = v1 + Y1.sum := by simp [v1, hX1_def, hY1_def, hmap_sum]
  have hXs : X.sum = mx + 2 + r * A1.sum + r * A2.sum := by
    rw [hX_eq, ← hA_split]; simp only [Multiset.sum_cons, Multiset.map_add, Multiset.sum_add, hmap_sum]; ring
  have hYs : Y.sum = my + r * B_sc.sum := by
    rw [hY_eq, hY2_def]; simp only [Multiset.sum_cons, hmap_sum]
  have hsum2 : (mx - 1) + X2.sum = (my - v1) + Y2.sum := by
    have hX2s : X2.sum = 2 + r * A2.sum := by simp [hX2_def, hmap_sum]
    have hY2s : Y2.sum = r * B_sc.sum := by simp [hY2_def, hmap_sum]
    clear * - hX_sum hY_sum hXs hYs hX2s hY2s hv1_lt hmx3; omega
  have hne2 : mx - 1 ≠ my - v1 := by
    intro h
    have hdiff : (my : ℤ) - (mx : ℤ) = (r : ℤ) * (A1.sum : ℤ) := by
      have : mx - 1 = my - (1 + r * A1.sum) := h
      clear * - this hv1_lt hmx3; omega
    have hsum_eq : (mx : ℤ) + 2 + (r : ℤ) * (A1.sum : ℤ) + (r : ℤ) * (A2.sum : ℤ) = (my : ℤ) + (r : ℤ) * (B_sc.sum : ℤ) := by
      exact_mod_cast (show mx + 2 + r * A1.sum + r * A2.sum = my + r * B_sc.sum by rw [← hXs, ← hYs, hX_sum, hY_sum])
    have hr2 : (r : ℤ) * ((B_sc.sum : ℤ) - (A2.sum : ℤ)) = 2 := by linarith
    have hdiv : r ∣ 2 := Int.ofNat_dvd.mp ⟨(B_sc.sum : ℤ) - (A2.sum : ℤ), hr2.symm⟩
    have := Nat.le_of_dvd (by decide) hdiv; clear * - hr3 this; omega
  have ht1 : HasMultiTreeEdgeAt (1 + X1.sum) (1 ::ₘ X1) (v1 ::ₘ Y1) 1 v1 := by
    have hdv : 1 + X1.sum = v1 := by simpa [hY1_def] using hsum1
    rw [hY1_def, hdv]
    exact edgeAt_symm (singleton_star_edgeAt le_rfl (by simpa [hX1_def] using hA1_ne)
      (fun x hx => by have := hX1_ge2 x hx; clear * - this; omega) hdv)
  have ht2 : HasMultiTreeEdgeAt ((mx - 1) + X2.sum) ((mx - 1) ::ₘ X2) ((my - v1) ::ₘ Y2) (mx - 1) (my - v1) := by
    by_cases hY20 : Y2 = 0
    · rw [hY20] at hsum2 ⊢
      have hdv : mx - 1 + X2.sum = my - v1 := by simpa using hsum2
      rw [hdv]
      exact edgeAt_symm (singleton_star_edgeAt (by clear * - hmx3; omega) Multiset.cons_ne_zero
        (fun x hx => by have := hX2_ge2 x hx; clear * - this; omega) hdv)
    · refine edgeAt_of_unique_two (by clear * - hmx3; omega) (by clear * - hv1_lt; omega) hne2
        hX2_ge2 hY2_ge2 rfl hsum2.symm
        (Multiset.mem_add.mpr (Or.inl (by rw [hX2_def]; exact Multiset.mem_cons_self _ _))) ?_
      intro z hz
      have h1 : (X2 + Y2).erase 2 = A2.map (r * ·) + B_sc.map (r * ·) := by
        rw [hX2_def, hY2_def, Multiset.cons_add, Multiset.erase_cons_head]
      rw [h1] at hz
      rcases Multiset.mem_add.mp hz with hzA | hzB
      · rcases Multiset.mem_map.mp hzA with ⟨a, ha, rfl⟩
        have := Nat.mul_le_mul hr3 (hA_pos a (by rw [← hA_split]; exact Multiset.mem_add.mpr (Or.inr ha)))
        clear * - this; omega
      · rcases Multiset.mem_map.mp hzB with ⟨b, hb, rfl⟩
        have := Nat.mul_le_mul hr3 (hB_pos b hb); clear * - this; omega
  have hcard1' : X1.card + Y1.card + 1 = p := by
    simp only [hX1_def, hY1_def, Multiset.card_zero, add_zero, Multiset.card_map, hA1_card]
    clear * - hp4; omega
  have hcard2' : X2.card + Y2.card + 1 = q := by
    have hXc : X.card = 1 + X1.card + X2.card := by rw [hX_split]; simp; omega
    have hYc : Y.card = 1 + Y1.card + Y2.card := by rw [hY_split]; simp; omega
    clear * - hXY_pq hXc hYc hcard1'; omega
  exact glue_2edge_driver hd_eq hX_split hY_split
    (Nat.add_sub_of_le (le_of_lt hw1_lt)) (Nat.add_sub_of_le (le_of_lt hv1_lt))
    hcard1' hcard2' hX_sum hsum1 hX1_ge2 hY1_ge2 hX2_ge2 hY2_ge2
    le_rfl hv1_1 (by clear * - hmx3; omega) (by clear * - hv1_lt; omega) ht1 ht2

private lemma h3_s2_c2k_pref_check {r v0 k : ℕ} (hr3 : 3 ≤ r) (hv0_2 : 2 ≤ v0) (hk2 : 2 ≤ k) :
    let Y0 : List ℕ := (v0 + r - 2) :: 2 :: List.replicate (k - 2) r
    let Z0 : List ℕ := v0 :: List.replicate (k - 1) r
    ∀ i : Fin Y0.length,
      let Qprev : ℤ := ∑ j : Fin Y0.length, if j.val < i.val then
        (Z0[j.val]'(by have hj := j.isLt; simp [Y0, Z0] at hj ⊢; clear * - hj hk2; omega) : ℤ) - (Y0[j.val] : ℤ) else 0
      let Qcur : ℤ := Qprev + ((Z0[i.val]'(by have hi := i.isLt; simp [Y0, Z0] at hi ⊢; clear * - hi hk2; omega) : ℤ) - (Y0[i.val] : ℤ))
      0 ≤ ((r : ℤ) - 2) + Qcur ∧ ((r : ℤ) - 2) + Qprev ≤ (Y0[i.val] : ℤ) - 2 := by
  intro Y0 Z0 i
  have hY0_len : Y0.length = k := by simp [Y0]; clear * - hk2; omega
  have hZ0_len : Z0.length = k := by simp [Z0]; clear * - hk2; omega
  have hdiff : ∀ j : Fin Y0.length,
      (Z0[j.val]'(by rw [hZ0_len, ← hY0_len]; exact j.isLt) : ℤ) - (Y0[j.val] : ℤ) =
      if j.val = 0 then (2 : ℤ) - (r : ℤ)
      else if j.val = 1 then (r : ℤ) - 2
      else 0 := by
    intro ⟨jv, hj⟩
    rcases jv with _ | _ | m
    · simp only [Y0, Z0, List.getElem_cons_zero, ↓reduceIte]; clear * - hv0_2 hr3; omega
    · simp only [Y0, Z0, List.getElem_cons_succ, List.getElem_cons_zero, List.getElem_replicate,
        ↓reduceIte]; clear * - hr3; omega
    · simp only [Y0, Z0, List.getElem_cons_succ, List.getElem_replicate,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      simp
  have hQprev : (∑ j : Fin Y0.length, if j.val < i.val then (Z0[j.val]'(by rw [hZ0_len, ← hY0_len]; exact j.isLt) : ℤ) - (Y0[j.val] : ℤ) else 0) =
      if i.val = 0 then 0 else if i.val = 1 then (2 : ℤ) - (r : ℤ) else 0 := by
    have hsimp : (∑ j : Fin Y0.length, if j.val < i.val then (Z0[j.val]'(by rw [hZ0_len, ← hY0_len]; exact j.isLt) : ℤ) - (Y0[j.val] : ℤ) else 0) =
        ∑ j : Fin Y0.length, if j.val < i.val then
          (if j.val = 0 then (2 : ℤ) - (r : ℤ) else if j.val = 1 then (r : ℤ) - 2 else 0) else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hdiff j]
    rw [hsimp]
    have h0_lt : 0 < Y0.length := by rw [hY0_len]; clear * - hk2; omega
    have h1_lt : 1 < Y0.length := by rw [hY0_len]; clear * - hk2; omega
    let i0 : Fin Y0.length := ⟨0, h0_lt⟩
    let i1 : Fin Y0.length := ⟨1, h1_lt⟩
    have hi01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; simp [i0, i1] at this
    have hsum2 : (∑ j : Fin Y0.length, if j.val < i.val then
        (if j.val = 0 then (2 : ℤ) - (r : ℤ) else if j.val = 1 then (r : ℤ) - 2 else 0) else 0) =
        (if 0 < i.val then (2 : ℤ) - (r : ℤ) else 0) + (if 1 < i.val then (r : ℤ) - 2 else 0) := by
      rw [Finset.sum_eq_add i0 i1 hi01
        (fun c _ ⟨hc0, hc1⟩ => by
          have hv0 : c.val ≠ 0 := fun h => hc0 (Fin.ext h)
          have hv1 : c.val ≠ 1 := fun h => hc1 (Fin.ext h)
          simp [hv0, hv1])
        (fun h => absurd (Finset.mem_univ i0) h)
        (fun h => absurd (Finset.mem_univ i1) h)]
      simp [i0, i1]
    rw [hsum2]
    obtain ⟨iv, hiv⟩ := i
    rcases iv with _ | _ | m
    · simp
    · simp
    · simp
  dsimp only
  rw [hQprev, hdiff i]
  obtain ⟨iv, hiv⟩ := i
  rcases iv with _ | _ | m
  · simp only [Y0, List.getElem_cons_zero, ↓reduceIte]; clear * - hv0_2 hr3; omega
  · simp only [Y0, List.getElem_cons_succ, List.getElem_cons_zero, ↓reduceIte]
    clear * - hr3; omega
  · have hne0 : m + 2 ≠ 0 := by omega
    have hne1 : m + 2 ≠ 1 := by omega
    simp only [Y0, List.getElem_cons_succ, List.getElem_replicate, hne0, hne1, ↓reduceIte]
    clear * - hr3; omega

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

/-- Stratum 2 `c2k_leaf_free_prefix_both_stars` closure when `k = p + q - 1 - (d - v0)/r`
    satisfies `2 ≤ k ≤ min(p, |X|, |Y|)` and `A.count 1 ≥ |X| - k`, `B_sc.count 1 ≥ |Y| - k`. -/

private lemma h3_s2_c2k_pref {d p q s mx my r v0 k : ℕ} {X Y A B_sc : Multiset ℕ}
    (hd_eq : p + q + s = d) (hpq : p ≤ q)
    (hr3 : 3 ≤ r) (hv0_2 : 2 ≤ v0) (hv0_le : v0 ≤ my) (hmx_ge : v0 + r - 2 ≤ mx)
    (hd_v0 : r ∣ (d - v0)) (hmy_v0 : r ∣ (my - v0))
    (hk_eq : k + (d - v0) / r = p + q - 1)
    (hk2 : 2 ≤ k) (hkp : k ≤ p) (hkX : k ≤ X.card) (hkY : k ≤ Y.card)
    (hX_sum : X.sum = d) (hY_sum : Y.sum = d) (hXY_pq : X.card + Y.card = p + q)
    (hX_eq : X = mx ::ₘ 2 ::ₘ A.map (r * ·)) (hY_eq : Y = my ::ₘ B_sc.map (r * ·))
    (hA_pos : ∀ a ∈ A, 1 ≤ a) (hB_pos : ∀ b ∈ B_sc, 1 ≤ b)
    (hA_cnt1 : X.card - k ≤ A.count 1) (hB_cnt1 : Y.card - k ≤ B_sc.count 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = X ∧ fullCycleType z = Y ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hmap_sum : ∀ S : Multiset ℕ, (S.map (r * ·)).sum = r * S.sum := fun S => by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih, mul_add]
  have hA_sub : Multiset.replicate (X.card - k) 1 ≤ A := Multiset.le_iff_count.mpr fun a => by
    rw [Multiset.count_replicate]; split_ifs with ha
    · subst ha; exact hA_cnt1
    · exact Nat.zero_le _
  have hB_sub : Multiset.replicate (Y.card - k) 1 ≤ B_sc := Multiset.le_iff_count.mpr fun b => by
    rw [Multiset.count_replicate]; split_ifs with hb
    · subst hb; exact hB_cnt1
    · exact Nat.zero_le _
  obtain ⟨A_top, hA_top⟩ := Multiset.le_iff_exists_add.mp hA_sub
  obtain ⟨B_top, hB_top⟩ := Multiset.le_iff_exists_add.mp hB_sub
  have hA_card : A.card = X.card - 2 := by rw [hX_eq]; simp
  have hB_card : B_sc.card = Y.card - 1 := by rw [hY_eq]; simp
  have hAtop_card : A_top.card = k - 2 := by
    have := congrArg Multiset.card hA_top; simp at this; clear * - this hA_card hk2 hkX; omega
  have hBtop_card : B_top.card = k - 1 := by
    have := congrArg Multiset.card hB_top; simp at this; clear * - this hB_card hk2 hkY; omega
  set La := A_top.toList with hLa_def
  set Lb := B_top.toList with hLb_def
  have hLa_len : La.length = k - 2 := by simp [hLa_def, hAtop_card]
  have hLb_len : Lb.length = k - 1 := by simp [hLb_def, hBtop_card]
  have hLa_pos : ∀ a ∈ La, 1 ≤ a := fun a ha => hA_pos a (by
    rw [hA_top]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_toList.mp ha)))
  have hLb_pos : ∀ b ∈ Lb, 1 ≤ b := fun b hb => hB_pos b (by
    rw [hB_top]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_toList.mp hb)))
  let Y0 : List ℕ := (v0 + r - 2) :: 2 :: List.replicate (k - 2) r
  let Z0 : List ℕ := v0 :: List.replicate (k - 1) r
  have hY0_len : Y0.length = k := by simp [Y0]; clear * - hk2; omega
  have hZ0_len : Z0.length = k := by simp [Z0]; clear * - hk2; omega
  have hY0_sum : Y0.sum = v0 + (k - 1) * r := by
    simp only [Y0, List.sum_cons, List.sum_replicate, smul_eq_mul]
    have hmul : (k - 1) * r = r + (k - 2) * r := by
      have : k - 1 = 1 + (k - 2) := by clear * - hk2; omega
      rw [this, add_mul, one_mul]
    clear * - hmul hv0_2 hr3; omega
  have hZ0_sum : Z0.sum = v0 + (k - 1) * r := by simp [Z0]
  have hY0_2 : ∀ x ∈ Y0, 2 ≤ x := fun x hx => by
    simp only [Y0, List.mem_cons, List.mem_replicate] at hx
    rcases hx with rfl | rfl | ⟨_, rfl⟩ <;> (clear * - hv0_2 hr3; omega)
  have hZ0_2 : ∀ y ∈ Z0, 2 ≤ y := fun y hy => by
    simp only [Z0, List.mem_cons, List.mem_replicate] at hy
    rcases hy with rfl | ⟨_, rfl⟩ <;> (clear * - hv0_2 hr3; omega)
  have hd_ge_v0 : v0 ≤ d := le_trans hv0_le (by rw [← hY_sum, hY_eq]; simp)
  have hmx_div : r ∣ (mx - (v0 + r - 2)) := by
    rcases hd_v0 with ⟨kd, hkd⟩
    have hXs : X.sum = mx + 2 + r * A.sum := by rw [hX_eq]; simp [hmap_sum]; ring
    have hd_eq2 : d = v0 + r * kd := by clear * - hkd hd_ge_v0; omega
    have h1 : mx + 2 + r * A.sum = v0 + r * kd := by rw [← hXs, hX_sum, hd_eq2]
    have h2 : r * A.sum + r ≤ r * kd := by clear * - h1 hmx_ge hv0_2 hr3; omega
    have h4 : A.sum + 1 ≤ kd := Nat.le_of_mul_le_mul_left (by rw [mul_add, mul_one]; exact h2) (by clear * - hr3; omega)
    refine ⟨kd - 1 - A.sum, ?_⟩
    have h5 : r * (kd - 1 - A.sum) + r * A.sum + r = r * kd := by
      have : (kd - 1 - A.sum) + A.sum + 1 = kd := by clear * - h4; omega
      calc r * (kd - 1 - A.sum) + r * A.sum + r = r * ((kd - 1 - A.sum) + A.sum + 1) := by ring
        _ = r * kd := by rw [this]
    clear * - h1 h5 hmx_ge hv0_2 hr3; omega
  let dy : Fin Y0.length → ℕ := fun i =>
    if h0 : i.val = 0 then (mx - (v0 + r - 2)) / r
    else if h1 : i.val = 1 then 0
    else La[i.val - 2]'(by have := i.isLt; clear * - this h0 h1 hY0_len hLa_len; omega) - 1
  let dz : Fin Y0.length → ℕ := fun i =>
    if h0 : i.val = 0 then (my - v0) / r
    else Lb[i.val - 1]'(by have := i.isLt; clear * - this h0 hY0_len hLb_len; omega) - 1
  have hmap_sub : ∀ (L : List ℕ), (∀ a ∈ L, 1 ≤ a) → (L.map (· - 1)).sum = L.sum - L.length := by
    intro L hL
    induction L with
    | nil => simp
    | cons a t ih =>
      have ha : 1 ≤ a := hL a (by simp)
      have ht : t.length ≤ t.sum := by
        have h1 : 1 * (t : Multiset ℕ).card ≤ (t : Multiset ℕ).sum :=
          multiset_sum_ge_mul_card_comm (fun x hx => hL x (by simp [Multiset.mem_coe.mp hx]))
        simpa using h1
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih (fun x hx => hL x (by simp [hx]))]
      clear * - ha ht; omega
  have hsub2 : r * (p + q - 1 - k) = d - v0 := by
    have : (d - v0) / r = p + q - 1 - k := Nat.eq_sub_of_add_eq' hk_eq
    rw [← this, Nat.mul_div_cancel' hd_v0]
  have hmul_sum : r * (X.card - k) + r * (Y.card - k) + r * (k - 1) = r * (p + q - 1 - k) := by
    have : (X.card - k) + (Y.card - k) + (k - 1) = p + q - 1 - k := by
      clear * - hXY_pq hk2 hkX hkY; omega
    rw [← this]; ring
  have hsum_dy : ∑ i : Fin Y0.length, dy i = Y.card - k := by
    have hY0_sum_top : (mx - (v0 + r - 2)) + r * (A_top.sum - (k - 2)) = r * (Y.card - k) := by
      have hXs : X.sum = mx + 2 + r * (X.card - k) + r * A_top.sum := by
        conv_lhs => rw [hX_eq, hA_top]
        simp only [Multiset.sum_cons, Multiset.map_add, Multiset.sum_add,
          Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul, mul_one, hmap_sum]; ring
      have hAtop_ge : k - 2 ≤ A_top.sum := by
        have h1 : 1 * A_top.card ≤ A_top.sum :=
          multiset_sum_ge_mul_card_comm (fun a ha => hA_pos a (by rw [hA_top]; exact Multiset.mem_add.mpr (Or.inr ha)))
        simpa [hAtop_card] using h1
      have hsub1 : r * (A_top.sum - (k - 2)) + r * (k - 2) = r * A_top.sum := by
        rw [← mul_add, Nat.sub_add_cancel hAtop_ge]
      have hmul_k : r * (k - 1) = r + r * (k - 2) := by
        have : k - 1 = 1 + (k - 2) := by clear * - hk2; omega
        rw [this, mul_add, mul_one]
      clear * - hX_sum hXs hsub1 hsub2 hmul_sum hmul_k hmx_ge hv0_2 hr3 hd_ge_v0; omega
    have hLa_sub : ∑ i : Fin Y0.length, dy i = (mx - (v0 + r - 2)) / r + (A_top.sum - (k - 2)) := by
      rw [← List.sum_ofFn]
      have hlist : List.ofFn dy = (mx - (v0 + r - 2)) / r :: 0 :: La.map (· - 1) := by
        apply List.ext_getElem
        · simp [hY0_len, hLa_len]; clear * - hk2; omega
        · intro i hi1 hi2
          rw [List.getElem_ofFn]
          rcases i with _ | _ | j
          · simp [dy]
          · have h1lt : 1 < Y0.length := by rw [hY0_len]; clear * - hk2; omega
            simp [dy, Nat.mod_eq_of_lt h1lt]
          · simp [dy]
      rw [hlist, List.sum_cons, List.sum_cons, zero_add, hmap_sub La hLa_pos, hLa_len]
      have hLas : La.sum = A_top.sum := by simp [hLa_def]
      rw [hLas]
    rw [hLa_sub]
    have hmul : r * ((mx - (v0 + r - 2)) / r + (A_top.sum - (k - 2))) = r * (Y.card - k) := by
      rw [mul_add, Nat.mul_div_cancel' hmx_div, hY0_sum_top]
    exact Nat.eq_of_mul_eq_mul_left (by clear * - hr3; omega) hmul
  have hsum_dz : ∑ i : Fin Y0.length, dz i = X.card - k := by
    have hZ0_sum_top : (my - v0) + r * (B_top.sum - (k - 1)) = r * (X.card - k) := by
      have hYs : Y.sum = my + r * (Y.card - k) + r * B_top.sum := by
        conv_lhs => rw [hY_eq, hB_top]
        simp only [Multiset.sum_cons, Multiset.map_add, Multiset.sum_add,
          Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul, mul_one, hmap_sum]; ring
      have hBtop_ge : k - 1 ≤ B_top.sum := by
        have h1 : 1 * B_top.card ≤ B_top.sum :=
          multiset_sum_ge_mul_card_comm (fun b hb => hB_pos b (by rw [hB_top]; exact Multiset.mem_add.mpr (Or.inr hb)))
        simpa [hBtop_card] using h1
      have hsub1 : r * (B_top.sum - (k - 1)) + r * (k - 1) = r * B_top.sum := by
        rw [← mul_add, Nat.sub_add_cancel hBtop_ge]
      clear * - hY_sum hYs hsub1 hsub2 hmul_sum hv0_le hd_ge_v0; omega
    have hLb_sub : ∑ i : Fin Y0.length, dz i = (my - v0) / r + (B_top.sum - (k - 1)) := by
      rw [← List.sum_ofFn]
      have hlist : List.ofFn dz = (my - v0) / r :: Lb.map (· - 1) := by
        apply List.ext_getElem
        · simp [hY0_len, hLb_len]; clear * - hk2; omega
        · intro i hi1 hi2
          rw [List.getElem_ofFn]
          rcases i with _ | j
          · simp [dz]
          · simp [dz]
      rw [hlist, List.sum_cons, hmap_sub Lb hLb_pos, hLb_len]
      have hLbs : Lb.sum = B_top.sum := by simp [hLb_def]
      rw [hLbs]
    rw [hLb_sub]
    have hmul : r * ((my - v0) / r + (B_top.sum - (k - 1))) = r * (X.card - k) := by
      rw [mul_add, Nat.mul_div_cancel' hmy_v0, hZ0_sum_top]
    exact Nat.eq_of_mul_eq_mul_left (by clear * - hr3; omega) hmul
  set t1_z := min (p - k) (X.card - k)
  have ht1z_le : t1_z ≤ ∑ i : Fin Y0.length, dz i := by rw [hsum_dz]; exact min_le_right _ _
  have ht1y_le : (p - k) - t1_z ≤ ∑ i : Fin Y0.length, dy i := by
    rw [hsum_dy]; clear * - hXY_pq hkp hpq hkX hkY; omega
  rcases split_fin_fn Y0.length dz t1_z ht1z_le with ⟨rz1, rz2, hrz_eq, hrz1_sum⟩
  rcases split_fin_fn Y0.length dy ((p - k) - t1_z) ht1y_le with ⟨ry1, ry2, hry_eq, hry1_sum⟩
  have hrz_tot : (∑ i : Fin Y0.length, rz1 i) + (∑ i : Fin Y0.length, rz2 i) = X.card - k := by
    rw [← Finset.sum_add_distrib]; simp only [hrz_eq]; exact hsum_dz
  have hry_tot : (∑ i : Fin Y0.length, ry1 i) + (∑ i : Fin Y0.length, ry2 i) = Y.card - k := by
    rw [← Finset.sum_add_distrib]; simp only [hry_eq]; exact hsum_dy
  have hEdge := c2k_leaf_free_prefix_both_stars Y0 Z0 (by rw [hY0_len]; exact hk2)
    (by rw [hY0_len, hZ0_len]) hY0_2 hZ0_2 (by rw [hY0_sum, hZ0_sum])
    ((r : ℤ) - 2) (by clear * - hr3; omega) (h3_s2_c2k_pref_check hr3 hv0_2 hk2)
    (mb := r) (mc := r) (by clear * - hr3; omega) (by clear * - hr3; omega)
    rz1 rz2 ry1 ry2 ⟨0, by rw [hY0_len]; clear * - hk2; omega⟩
  rcases hEdge with ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
  have hD_eq : Y0.sum + ((∑ i, rz1 i) + (∑ i, rz2 i)) * r + ((∑ i, ry1 i) + (∑ i, ry2 i)) * r = d := by
    rw [hY0_sum, hrz_tot, hry_tot]
    have hd_div : ((d - v0) / r) * r = d - v0 := by rw [mul_comm]; exact Nat.mul_div_cancel' hd_v0
    have hsum_k : (k - 1) + (X.card - k) + (Y.card - k) = (d - v0) / r := by
      clear * - hk_eq hXY_pq hk2 hkX hkY; omega
    have h1 : (k - 1) * r + (X.card - k) * r + (Y.card - k) * r = d - v0 := by
      rw [← add_mul, ← add_mul, hsum_k, hd_div]
    clear * - h1 hd_ge_v0; omega
  refine realizable_cast hD_eq ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx]
    have hp_e : Y0.length + ∑ i, rz1 i + ∑ i, ry1 i = p := by
      rw [hrz1_sum, hry1_sum, hY0_len]; clear * - hkp; omega
    have hq_e : Y0.length + ∑ i, rz2 i + ∑ i, ry2 i = q := by
      clear * - hp_e hY0_len hrz_tot hry_tot hXY_pq hkX hkY; omega
    have hs_e : Y0.sum - 2 * Y0.length + ((∑ i, rz1 i) + (∑ i, rz2 i)) * (r - 1) +
        ((∑ i, ry1 i) + (∑ i, ry2 i)) * (r - 1) = s := by
      have hY0_2k : 2 * Y0.length ≤ Y0.sum := by
        rw [hY0_len, hY0_sum]; have := Nat.mul_le_mul_left (k - 1) hr3; clear * - this hv0_2 hk2; omega
      have hm1 : ((∑ i, rz1 i) + (∑ i, rz2 i)) * r = ((∑ i, rz1 i) + (∑ i, rz2 i)) * (r - 1) + ((∑ i, rz1 i) + (∑ i, rz2 i)) := by
        have := Nat.mul_add ((∑ i, rz1 i) + (∑ i, rz2 i)) (r - 1) 1
        rw [Nat.sub_add_cancel (by clear * - hr3; omega), mul_one] at this; exact this
      have hm2 : ((∑ i, ry1 i) + (∑ i, ry2 i)) * r = ((∑ i, ry1 i) + (∑ i, ry2 i)) * (r - 1) + ((∑ i, ry1 i) + (∑ i, ry2 i)) := by
        have := Nat.mul_add ((∑ i, ry1 i) + (∑ i, ry2 i)) (r - 1) 1
        rw [Nat.sub_add_cancel (by clear * - hr3; omega), mul_one] at this; exact this
      clear * - hD_eq hd_eq hp_e hq_e hY0_2k hm1 hm2; omega
    rw [hp_e, hq_e, hs_e]
  · rw [hfy, hrz_tot]
    have hYnew : List.ofFn (fun i : Fin Y0.length => Y0[i.val] + (ry1 i + ry2 i) * r) =
        mx :: 2 :: La.map (r * ·) := by
      apply List.ext_getElem
      · simp [hY0_len, hLa_len]; clear * - hk2; omega
      · intro i hi1 hi2
        rw [List.getElem_ofFn, hry_eq]
        rcases i with _ | _ | j
        · simp only [Y0, dy, List.getElem_cons_zero, ↓reduceDIte]
          rw [mul_comm, Nat.mul_div_cancel' hmx_div]; clear * - hmx_ge; omega
        · simp [Y0, dy]
        · simp only [Y0, dy, List.getElem_cons_succ, List.getElem_replicate, List.getElem_map]
          have hne0 : j + 2 ≠ 0 := by omega
          have hne1 : j + 2 ≠ 1 := by omega
          simp only [hne0, hne1, ↓reduceDIte]
          have ha1 : 1 ≤ La[j]'(by clear * - hi2; simp at hi2; exact hi2) := hLa_pos _ (List.getElem_mem _)
          calc r + (La[j]'(by clear * - hi2; simp at hi2; exact hi2) - 1) * r
              = (1 + (La[j]'(by clear * - hi2; simp at hi2; exact hi2) - 1)) * r := by ring
            _ = La[j]'(by clear * - hi2; simp at hi2; exact hi2) * r := by rw [Nat.add_sub_cancel' ha1]
            _ = r * La[j]'(by clear * - hi2; simp at hi2; exact hi2) := mul_comm _ _
    rw [hYnew]
    conv_rhs => rw [hX_eq, hA_top, Multiset.map_add, Multiset.map_replicate, mul_one]
    have hLa_coe : (La.map (r * ·) : Multiset ℕ) = A_top.map (r * ·) := by
      rw [hLa_def, ← Multiset.map_coe, Multiset.coe_toList]
    change (mx ::ₘ 2 ::ₘ (La.map (r * ·) : Multiset ℕ)) + Multiset.replicate (X.card - k) r = _
    rw [hLa_coe, Multiset.cons_add, Multiset.cons_add, add_comm (A_top.map (r * ·))]
  · rw [hfz, hry_tot]
    have hZnew : List.ofFn (fun i : Fin Y0.length => Z0[i.val]'(by omega) + (rz1 i + rz2 i) * r) =
        my :: Lb.map (r * ·) := by
      apply List.ext_getElem
      · simp [hY0_len, hLb_len]; clear * - hk2; omega
      · intro i hi1 hi2
        rw [List.getElem_ofFn, hrz_eq]
        rcases i with _ | j
        · simp only [Z0, dz, List.getElem_cons_zero, ↓reduceDIte]
          rw [mul_comm, Nat.mul_div_cancel' hmy_v0]; clear * - hv0_le; omega
        · simp only [Z0, dz, List.getElem_cons_succ, List.getElem_replicate, List.getElem_map]
          have hne0 : j + 1 ≠ 0 := by omega
          simp only [hne0, ↓reduceDIte]
          have hb1 : 1 ≤ Lb[j]'(by clear * - hi2; simp at hi2; exact hi2) := hLb_pos _ (List.getElem_mem _)
          calc r + (Lb[j]'(by clear * - hi2; simp at hi2; exact hi2) - 1) * r
              = (1 + (Lb[j]'(by clear * - hi2; simp at hi2; exact hi2) - 1)) * r := by ring
            _ = Lb[j]'(by clear * - hi2; simp at hi2; exact hi2) * r := by rw [Nat.add_sub_cancel' hb1]
            _ = r * Lb[j]'(by clear * - hi2; simp at hi2; exact hi2) := mul_comm _ _
    rw [hZnew]
    conv_rhs => rw [hY_eq, hB_top, Multiset.map_add, Multiset.map_replicate, mul_one]
    have hLb_coe : (Lb.map (r * ·) : Multiset ℕ) = B_top.map (r * ·) := by
      rw [hLb_def, ← Multiset.map_coe, Multiset.coe_toList]
    change (my ::ₘ (Lb.map (r * ·) : Multiset ℕ)) + Multiset.replicate (Y.card - k) r = _
    rw [hLb_coe, Multiset.cons_add, add_comm (B_top.map (r * ·))]

/-- Stratum 2 all-`r` tail closure (`A = 1^a, B_sc = 1^b`): completely closed by
    `star_x0`, `star_y0`, `c2k_pref`, `c2p_1mt_z`, and `c2p_1mt_y`. -/

private lemma h3_s2_all_r {d p q s mx my r a b : ℕ} {X Y : Multiset ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hr3 : 3 ≤ r) (hr_odd : Odd r) (hmx_ge : r ≤ mx) (hmy_ge : r ≤ my)
    (_ha2 : 2 ≤ a) (_hb3 : 3 ≤ b)
    (hX_sum : X.sum = d) (hY_sum : Y.sum = d) (hXY_pq : X.card + Y.card = p + q)
    (hX_eq : X = mx ::ₘ 2 ::ₘ Multiset.replicate a r)
    (hY_eq : Y = my ::ₘ Multiset.replicate b r) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = X ∧ fullCycleType z = Y ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hmy3 : 3 ≤ my := le_trans hr3 hmy_ge
  set A := Multiset.replicate a 1
  set B_sc := Multiset.replicate b 1
  have hX_map : X = mx ::ₘ 2 ::ₘ A.map (r * ·) := by rw [hX_eq]; simp [A]
  have hY_map : Y = my ::ₘ B_sc.map (r * ·) := by rw [hY_eq]; simp [B_sc]
  have hA_pos : ∀ x ∈ A, 1 ≤ x := fun x hx => by
    rw [Multiset.mem_replicate] at hx; rw [hx.2]
  have hB_pos : ∀ y ∈ B_sc, 1 ≤ y := fun y hy => by
    rw [Multiset.mem_replicate] at hy; rw [hy.2]
  have hX_card : X.card = a + 2 := by rw [hX_eq]; simp
  have hY_card : Y.card = b + 1 := by rw [hY_eq]; simp
  have hXs : X.sum = mx + 2 + a * r := by rw [hX_eq]; simp; ring
  have hYs : Y.sum = my + b * r := by rw [hY_eq]; simp
  by_cases hstarX : p - 1 ≤ b ∧ r * (p - 1) ≤ mx - 2
  · refine h3_s2_m1_star_x0 hd_eq hp4 hpq hr3 (by clear * - hr3 hmx_ge; omega) hmy3
      hX_sum hY_sum hXY_pq hX_map hY_map hA_pos hB_pos
      (B1 := Multiset.replicate (p - 1) 1) (B2 := Multiset.replicate (b - (p - 1)) 1) ?_
      (by simp) (by simpa using hstarX.2)
    rw [← Multiset.replicate_add, Nat.add_sub_cancel' hstarX.1]
  by_cases hstarY : p - 1 ≤ a ∧ r * (p - 1) ≤ my - 2
  · refine h3_s2_m1_star_y0 hd_eq hp4 hpq hr3 (by clear * - hr3 hmx_ge; omega) hmy3
      hX_sum hY_sum hXY_pq hX_map hY_map hA_pos hB_pos
      (A1 := Multiset.replicate (p - 1) 1) (A2 := Multiset.replicate (a - (p - 1)) 1) ?_
      (by simp) (by simpa using hstarY.2)
    rw [← Multiset.replicate_add, Nat.add_sub_cancel' hstarY.1]
  let v0 : ℕ := if my % r = 0 then r else if 2 ≤ my % r then my % r else r + 1
  have hv0_2 : 2 ≤ v0 := by
    dsimp only [v0]; split_ifs with h0 h2
    · clear * - hr3; omega
    · exact h2
    · clear * - hr3; omega
  have hv0_le : v0 ≤ my := by
    dsimp only [v0]; split_ifs with h0 h2
    · exact hmy_ge
    · exact Nat.mod_le my r
    · have hmod1 : my % r = 1 := by clear * - h0 h2; omega
      have hdiv := Nat.div_add_mod my r
      have hq_pos : 1 ≤ my / r := by
        by_contra hq; push Not at hq
        rw [Nat.lt_one_iff.mp hq, mul_zero, zero_add] at hdiv; clear * - hdiv hmod1 hmy3; omega
      have := Nat.mul_le_mul_left r hq_pos; clear * - this hdiv hmod1; omega
  have hmy_v0 : r ∣ (my - v0) := by
    dsimp only [v0]; split_ifs with h0 h2
    · have hdiv := Nat.div_add_mod my r
      rw [h0, add_zero] at hdiv
      have hq_pos : 1 ≤ my / r := by
        by_contra hq; push Not at hq
        rw [Nat.lt_one_iff.mp hq, mul_zero] at hdiv; clear * - hdiv hmy3; omega
      refine ⟨my / r - 1, ?_⟩
      have : r * (my / r - 1) + r = r * (my / r) := by rw [← mul_add_one, Nat.sub_add_cancel hq_pos]
      clear * - this hdiv; omega
    · exact ⟨my / r, by have := Nat.div_add_mod my r; clear * - this; omega⟩
    · have hmod1 : my % r = 1 := by clear * - h0 h2; omega
      have hdiv := Nat.div_add_mod my r
      have hq_pos : 1 ≤ my / r := by
        by_contra hq; push Not at hq
        rw [Nat.lt_one_iff.mp hq, mul_zero, zero_add] at hdiv; clear * - hdiv hmod1 hmy3; omega
      refine ⟨my / r - 1, ?_⟩
      have : r * (my / r - 1) + r = r * (my / r) := by rw [← mul_add_one, Nat.sub_add_cancel hq_pos]
      clear * - this hdiv hmod1; omega
  have hmx_v0 : v0 + r - 2 ≤ mx := by
    have hmod_eq : (mx + 2) % r = my % r := by
      have h1 : mx + 2 + a * r = my + b * r := by rw [← hXs, ← hYs, hX_sum, hY_sum]
      have h2 := congrArg (· % r) h1
      simpa [Nat.add_mul_mod_self_right] using h2
    have hdiv := Nat.div_add_mod mx r
    have hq_pos : 1 ≤ mx / r := by
      by_contra hq; push Not at hq
      rw [Nat.lt_one_iff.mp hq, mul_zero, zero_add] at hdiv
      have := Nat.mod_lt mx (by clear * - hr3; omega : 0 < r)
      clear * - hdiv this hmx_ge; omega
    dsimp only [v0]; split_ifs with h0 h2
    · have hmx_mod : mx % r = r - 2 := by
        have h1 : (mx % r + 2) % r = 0 := by
          rw [← h0, ← hmod_eq]; simp [Nat.add_mod]
        have h2 : mx % r < r := Nat.mod_lt mx (by clear * - hr3; omega)
        by_cases hlt2 : mx % r + 2 < r
        · rw [Nat.mod_eq_of_lt hlt2] at h1; clear * - h1; omega
        · have h3 : (mx % r + 2) % r = mx % r + 2 - r := by
            rw [Nat.mod_eq_sub_mod (by clear * - hlt2; omega), Nat.mod_eq_of_lt (by clear * - h2 hr3; omega)]
          rw [h3] at h1; clear * - h1 h2 hlt2 hr3; omega
      have := Nat.mul_le_mul_left r hq_pos; clear * - this hdiv hmx_mod hr3; omega
    · have hmx_mod : mx % r = my % r - 2 := by
        have h1 : (mx % r + 2) % r = my % r := by
          rw [← Nat.add_mod_left, Nat.add_comm, ← Nat.add_mod_left]; simpa [add_comm] using hmod_eq
        have h2' : mx % r < r := Nat.mod_lt mx (by clear * - hr3; omega)
        by_cases hlt2 : mx % r + 2 < r
        · rw [Nat.mod_eq_of_lt hlt2] at h1; clear * - h1; omega
        · have h3 : (mx % r + 2) % r = mx % r + 2 - r := by
            rw [Nat.mod_eq_sub_mod (by clear * - hlt2; omega), Nat.mod_eq_of_lt (by clear * - h2' hr3; omega)]
          rw [h3] at h1; clear * - h1 h2 h2' hr3; omega
      have := Nat.mul_le_mul_left r hq_pos; clear * - this hdiv hmx_mod h2 hr3; omega
    · have hmod1 : my % r = 1 := by clear * - h0 h2; omega
      have hmx_mod : mx % r = r - 1 := by
        have h1 : (mx % r + 2) % r = 1 := by
          rw [← hmod1, ← hmod_eq]; simp [Nat.add_mod]
        have h2' : mx % r < r := Nat.mod_lt mx (by clear * - hr3; omega)
        by_cases hlt2 : mx % r + 2 < r
        · rw [Nat.mod_eq_of_lt hlt2] at h1; clear * - h1; omega
        · have h3 : (mx % r + 2) % r = mx % r + 2 - r := by
            rw [Nat.mod_eq_sub_mod (by clear * - hlt2; omega), Nat.mod_eq_of_lt (by clear * - h2' hr3; omega)]
          rw [h3] at h1; clear * - h1 h2' hr3; omega
      have := Nat.mul_le_mul_left r hq_pos; clear * - this hdiv hmx_mod hr3; omega
  have hd_v0 : r ∣ (d - v0) := by
    rcases hmy_v0 with ⟨km, hkm⟩
    refine ⟨km + b, ?_⟩
    rw [mul_add, ← hkm, mul_comm r b]
    have : d = my + b * r := by rw [← hY_sum, hYs]
    clear * - this hv0_le; omega
  have hd_div_eq : (d - v0) / r = (my - v0) / r + b := by
    have hmul : r * ((d - v0) / r) = r * ((my - v0) / r + b) := by
      rw [Nat.mul_div_cancel' hd_v0, mul_add, Nat.mul_div_cancel' hmy_v0, mul_comm r b]
      have : d = my + b * r := by rw [← hY_sum, hYs]
      clear * - this hv0_le; omega
    exact Nat.eq_of_mul_eq_mul_left (by clear * - hr3; omega) hmul
  have ha_ge_m : (my - v0) / r ≤ a := by
    by_contra hlt; push Not at hlt
    have h1 : r * (a + 1) ≤ my - v0 := by
      have := Nat.mul_le_mul_left r hlt; rwa [Nat.mul_div_cancel' hmy_v0] at this
    have hmy_big : r * a + r + 2 ≤ my := by
      rw [mul_add, mul_one] at h1; clear * - h1 hv0_2 hv0_le; omega
    have hmx_big : r * b + r ≤ mx := by
      have : mx + 2 + a * r = my + b * r := by rw [← hXs, ← hYs, hX_sum, hY_sum]
      rw [mul_comm r a] at hmy_big; rw [mul_comm r b]; clear * - this hmy_big; omega
    by_cases hbp : p - 1 ≤ b
    · apply hstarX; refine ⟨hbp, ?_⟩
      have := Nat.mul_le_mul_left r hbp; clear * - this hmx_big hr3; omega
    · apply hstarY
      have hap : p - 1 ≤ a := by clear * - hbp hX_card hY_card hXY_pq hpq; omega
      refine ⟨hap, ?_⟩
      have := Nat.mul_le_mul_left r hap; clear * - this hmy_big hr3; omega
  set k : ℕ := a + 2 - (my - v0) / r with hk_def
  have hk_eq : k + (d - v0) / r = p + q - 1 := by
    rw [hd_div_eq]; clear * - ha_ge_m hX_card hY_card hXY_pq hk_def; omega
  have hk2 : 2 ≤ k := by clear * - ha_ge_m hk_def; omega
  have hkX : k ≤ X.card := by
    rw [hX_card, hk_def]; exact Nat.sub_le (a + 2) _
  have hkY : k ≤ Y.card := by
    rw [hY_card]
    have hmul : r * k ≤ r * (b + 1) := by
      have h1 : r * k = r * (a + 2) - (my - v0) := by
        rw [hk_def, Nat.mul_sub_left_distrib, Nat.mul_div_cancel' hmy_v0]
      have h2 : mx + 2 + r * a = my + r * b := by
        have : mx + 2 + a * r = my + b * r := by rw [← hXs, ← hYs, hX_sum, hY_sum]
        rw [mul_comm a r, mul_comm b r] at this; exact this
      rw [h1]; rw [mul_add, mul_add, mul_one]; clear * - h2 hmx_v0 hv0_le hv0_2 hr3; omega
    exact Nat.le_of_mul_le_mul_left hmul (by clear * - hr3; omega)
  by_cases hkp : k ≤ p
  · exact h3_s2_c2k_pref hd_eq hpq hr3 hv0_2 hv0_le hmx_v0 hd_v0 hmy_v0 hk_eq hk2 hkp hkX hkY
      hX_sum hY_sum hXY_pq hX_map hY_map hA_pos hB_pos
      (by simp [A]; clear * - hk2 hX_card; omega)
      (by simp [B_sc]; clear * - hk2 hY_card; omega)
  push Not at hkp
  have ha_ge : p - 1 + (my - v0) / r ≤ a := by
    clear * - hkp ha_ge_m hk_def; omega
  have ha_ge_p1 : p - 1 ≤ a := Nat.le_of_add_right_le ha_ge
  have hb_ge : p ≤ b := by
    have h1 : r * p ≤ r * b := by
      have h2 : mx + 2 + r * a = my + r * b := by
        have : mx + 2 + a * r = my + b * r := by rw [← hXs, ← hYs, hX_sum, hY_sum]
        rw [mul_comm a r, mul_comm b r] at this; exact this
      have h3 : r * (p - 1) + (my - v0) ≤ r * a := by
        have := Nat.mul_le_mul_left r ha_ge
        rwa [mul_add, Nat.mul_div_cancel' hmy_v0] at this
      have h4 : r * p = r * (p - 1) + r := by
        have : p = (p - 1) + 1 := by clear * - hp4; omega
        conv_lhs => rw [this]; rw [mul_add, mul_one]
      clear * - h2 h3 h4 hmx_v0 hv0_le hv0_2 hr3; omega
    exact Nat.le_of_mul_le_mul_left h1 (by clear * - hr3; omega)
  have hcop_2r : Nat.gcd 2 r = 1 := by
    rcases hr_odd with ⟨m, rfl⟩; simp [Nat.gcd_comm]
  have hbr_lt : b * r < d := by rw [← hY_sum, hYs]; clear * - hmy3; omega
  have hpr_le : p * r < d := by
    have := Nat.mul_le_mul_right r hb_ge; clear * - this hbr_lt; omega
  by_cases hmx_gt : r < mx
  · set B2 := 2 ::ₘ Multiset.replicate (a - (p - 1)) r
    set C2 := my ::ₘ Multiset.replicate (b - p) r
    set d2 := d - p * r
    have hB2_sum : (mx - r) + B2.sum = d2 := by
      have h1 : B2.sum = 2 + (a - (p - 1)) * r := by simp [B2]
      have h2 : (a - (p - 1)) * r + (p - 1) * r = a * r := by
        rw [← add_mul, Nat.sub_add_cancel ha_ge_p1]
      have h3 : p * r = (p - 1) * r + r := by
        have : p = (p - 1) + 1 := by clear * - hp4; omega
        conv_lhs => rw [this]; rw [add_mul, one_mul]
      clear * - h1 h2 h3 hX_sum hXs hmx_gt hpr_le; omega
    have hC2_sum : C2.sum = d2 := by
      have h1 : C2.sum = my + (b - p) * r := by simp [C2]
      have h2 : (b - p) * r + p * r = b * r := by rw [← add_mul, Nat.sub_add_cancel hb_ge]
      clear * - h1 h2 hY_sum hYs hpr_le; omega
    have hcard_le : ((mx - r) ::ₘ B2).card + C2.card ≤ d2 := by
      have hB2c : B2.card = 1 + (a - (p - 1)) := by simp [B2]; omega
      have hC2c : C2.card = 1 + (b - p) := by simp [C2]; omega
      have hB2s : 2 + 3 * (a - (p - 1)) ≤ B2.sum := by
        simp only [B2, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
        have := Nat.mul_le_mul_left (a - (p - 1)) hr3; clear * - this; omega
      have hC2s : 3 + 3 * (b - p) ≤ C2.sum := by
        simp only [C2, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
        have := Nat.mul_le_mul_left (b - p) hr3; clear * - this hmy3; omega
      rw [Multiset.card_cons, hB2c, hC2c]; clear * - hB2s hC2s hB2_sum hC2_sum hmx_gt; omega
    have ht2 : HasMultiTree d2 ((mx - r) ::ₘ B2) C2 := by
      by_cases hC2_sing : b - p = 0
      · have hC2_eq : C2 = {my} := by simp [C2, hC2_sing]
        rw [hC2_eq]; rw [hC2_eq] at hC2_sum
        have hd2_my : d2 = my := by simpa using hC2_sum.symm
        rw [hd2_my]
        have hpos : ∀ x ∈ (mx - r) ::ₘ B2, 0 < x := fun x hx => by
          rcases Multiset.mem_cons.mp hx with rfl | hx
          · clear * - hmx_gt; omega
          · rcases Multiset.mem_cons.mp hx with rfl | hx
            · omega
            · rw [Multiset.mem_replicate] at hx; rw [hx.2]; clear * - hr3; omega
        have hsum_eq : ((mx - r) ::ₘ B2).sum = my := by rw [Multiset.sum_cons, hB2_sum, hd2_my]
        rw [← hsum_eq]; exact star_multiTree Multiset.cons_ne_zero hpos
      · refine universal_multiTree (((mx - r) ::ₘ B2).card + C2.card) rfl Multiset.cons_ne_zero Multiset.cons_ne_zero ?_ ?_
          (by rw [Multiset.sum_cons, hB2_sum]) hC2_sum ?_
        · intro x hx
          rcases Multiset.mem_cons.mp hx with rfl | hx
          · clear * - hmx_gt; omega
          · rcases Multiset.mem_cons.mp hx with rfl | hx
            · omega
            · rw [Multiset.mem_replicate] at hx; rw [hx.2]; clear * - hr3; omega
        · intro y hy
          rcases Multiset.mem_cons.mp hy with rfl | hy
          · clear * - hmy3; omega
          · rw [Multiset.mem_replicate] at hy; rw [hy.2]; clear * - hr3; omega
        · have hg1 : ((mx - r) ::ₘ B2 + C2).gcd = 1 := by
            refine Nat.dvd_one.mp ?_
            have h2m : 2 ∈ (mx - r) ::ₘ B2 + C2 := Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
            have hrm : r ∈ (mx - r) ::ₘ B2 + C2 := Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem (Multiset.mem_replicate.mpr ⟨hC2_sing, rfl⟩)))
            rw [← hcop_2r]; exact Nat.dvd_gcd (Multiset.gcd_dvd h2m) (Multiset.gcd_dvd hrm)
          rw [hg1, one_mul]; exact le_trans (Nat.sub_le _ 1) hcard_le
    refine glue_c2k_const_1mt_y (by clear * - hp4; omega) (by clear * - hr3; omega) hd_eq
      (Nat.add_sub_of_le (le_of_lt hpr_le)) ?_ (by clear * - hcard_le; simp at hcard_le; omega) ?_ ?_ ht2
    · simp only [B2, C2, Multiset.card_cons, Multiset.card_replicate]
      clear * - hX_card hY_card hXY_pq ha_ge_p1 hb_ge hp4; omega
    · have hadd : r + (mx - r) = mx := Nat.add_sub_of_le (le_of_lt hmx_gt)
      rw [hadd, hX_eq]; simp only [B2, Multiset.add_cons, ← Multiset.replicate_add]
      rw [Nat.add_sub_cancel' ha_ge_p1]
    · rw [hY_eq]; simp only [C2, Multiset.add_cons, ← Multiset.replicate_add, Nat.add_sub_cancel' hb_ge]
  · have hmx_eq : mx = r := by clear * - hmx_ge hmx_gt; omega
    have hv0_eq2 : v0 = 2 := by clear * - hmx_v0 hmx_eq hv0_2 hr3; omega
    have hmy_ge_r2 : r ≤ my - v0 := by
      rcases hmy_v0 with ⟨km, hkm⟩
      have hkm_pos : 1 ≤ km := by
        by_contra h0; push Not at h0
        rw [Nat.lt_one_iff.mp h0, mul_zero] at hkm; clear * - hkm hv0_eq2 hv0_le hmy3; omega
      have := Nat.mul_le_mul_left r hkm_pos; clear * - this hkm; omega
    have hmy_gt : r < my := by clear * - hmy_ge_r2 hv0_eq2 hv0_le; omega
    have ha_p : p ≤ a := by
      have hm1 : 1 ≤ (my - v0) / r := by
        have := Nat.div_le_div_right (c := r) hmy_ge_r2
        rwa [Nat.div_self (by clear * - hr3; omega)] at this
      clear * - ha_ge hm1 hp4; omega
    set B2 := mx ::ₘ 2 ::ₘ Multiset.replicate (a - p) r
    set C2 := Multiset.replicate (b - (p - 1)) r
    set d2 := d - p * r
    have hB2_sum : B2.sum = d2 := by
      have h1 : B2.sum = mx + 2 + (a - p) * r := by simp [B2]; ring
      have h2 : (a - p) * r + p * r = a * r := by rw [← add_mul, Nat.sub_add_cancel ha_p]
      clear * - h1 h2 hX_sum hXs hpr_le; omega
    have hC2_sum : (my - r) + C2.sum = d2 := by
      have h1 : C2.sum = (b - (p - 1)) * r := by simp [C2]
      have h2 : (b - (p - 1)) * r + (p - 1) * r = b * r := by
        rw [← add_mul, Nat.sub_add_cancel (by clear * - hb_ge; omega)]
      have h3 : p * r = (p - 1) * r + r := by
        have : p = (p - 1) + 1 := by clear * - hp4; omega
        conv_lhs => rw [this]; rw [add_mul, one_mul]
      clear * - h1 h2 h3 hY_sum hYs hmy_gt hpr_le; omega
    have hcard_le : B2.card + ((my - r) ::ₘ C2).card ≤ d2 := by
      have hB2c : B2.card = 2 + (a - p) := by simp [B2]; omega
      have hC2c : C2.card = b - (p - 1) := by simp [C2]
      have hB2s : 5 + 3 * (a - p) ≤ B2.sum := by
        simp only [B2, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
        have := Nat.mul_le_mul_left (a - p) hr3; clear * - this hmx_ge hr3; omega
      have hC2s : 3 * (b - (p - 1)) ≤ C2.sum := by
        simp only [C2, Multiset.sum_replicate, smul_eq_mul]
        have := Nat.mul_le_mul_left (b - (p - 1)) hr3; clear * - this; omega
      rw [hB2c, Multiset.card_cons, hC2c]; clear * - hB2s hC2s hB2_sum hC2_sum hmy_gt; omega
    have ht2 : HasMultiTree d2 B2 ((my - r) ::ₘ C2) := by
      refine universal_multiTree (B2.card + ((my - r) ::ₘ C2).card) rfl Multiset.cons_ne_zero Multiset.cons_ne_zero ?_ ?_
        hB2_sum (by rw [Multiset.sum_cons, hC2_sum]) ?_
      · intro x hx
        rcases Multiset.mem_cons.mp hx with rfl | hx
        · clear * - hmx_ge hr3; omega
        · rcases Multiset.mem_cons.mp hx with rfl | hx
          · omega
          · rw [Multiset.mem_replicate] at hx; rw [hx.2]; clear * - hr3; omega
      · intro y hy
        rcases Multiset.mem_cons.mp hy with rfl | hy
        · clear * - hmy_gt; omega
        · rw [Multiset.mem_replicate] at hy; rw [hy.2]; clear * - hr3; omega
      · have hg1 : (B2 + (my - r) ::ₘ C2).gcd = 1 := by
          refine Nat.dvd_one.mp ?_
          have h2m : 2 ∈ B2 + (my - r) ::ₘ C2 := Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
          have hrm : r ∈ B2 + (my - r) ::ₘ C2 := Multiset.mem_add.mpr (Or.inl (by rw [← hmx_eq]; exact Multiset.mem_cons_self _ _))
          rw [← hcop_2r]; exact Nat.dvd_gcd (Multiset.gcd_dvd h2m) (Multiset.gcd_dvd hrm)
        rw [hg1, one_mul]; exact le_trans (Nat.sub_le _ 1) hcard_le
    refine glue_c2k_const_1mt_z (by clear * - hp4; omega) (by clear * - hr3; omega) hd_eq
      (Nat.add_sub_of_le (le_of_lt hpr_le)) ?_ (by clear * - hcard_le; simp at hcard_le; omega) ?_ ?_ ht2
    · simp only [B2, C2, Multiset.card_cons, Multiset.card_replicate]
      clear * - hX_card hY_card hXY_pq ha_p hb_ge hp4; omega
    · rw [hX_eq]; simp only [B2, Multiset.add_cons, ← Multiset.replicate_add, Nat.add_sub_cancel' ha_p]
    · have hadd : r + (my - r) = my := Nat.add_sub_of_le (le_of_lt hmy_gt)
      rw [hadd, hY_eq]; simp only [C2, ← Multiset.replicate_add, Nat.add_sub_cancel' (by clear * - hb_ge; omega : p - 1 ≤ b)]

/-- Driver for Stratum 2 alt-glue `(r * a_g, r * b_g)` with `2 ∈ X1`, `(mx, my)` in `T2`, and
    coprime `my, r` (or coprime `cA, cB` + `my`) guaranteeing `gcd(T2) = 1`. -/

private lemma h3_s2_r3_J1 {d p q s mx my a b bg : ℕ} {X Y : Multiset ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hmx3 : 3 ≤ mx) (hbg2 : 2 ≤ bg) (hmy_ge : 3 * bg ≤ my)
    (_ha2 : 2 ≤ a) (hb3 : 3 ≤ b)
    (hX_sum : X.sum = d) (hY_sum : Y.sum = d) (hXY_pq : X.card + Y.card = p + q)
    (hX_eq : X = mx ::ₘ 2 ::ₘ Multiset.replicate a 3)
    (hY_eq : Y = my ::ₘ Multiset.replicate b (3 * bg)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = X ∧ fullCycleType z = Y ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hmy3 : 3 ≤ my := by clear * - hbg2 hmy_ge; omega
  have hXc : X.card = a + 2 := by rw [hX_eq]; simp
  have hYc : Y.card = b + 1 := by rw [hY_eq]; simp
  have hXs : X.sum = mx + 2 + 3 * a := by rw [hX_eq]; simp; ring
  have hYs : Y.sum = my + 3 * bg * b := by rw [hY_eq]; simp; ring
  have hsum_eq : mx + 2 + 3 * a = my + 3 * bg * b := by rw [← hXs, ← hYs, hX_sum, hY_sum]
  set A := Multiset.replicate a 1
  set B_sc := Multiset.replicate b bg
  have hX_map : X = mx ::ₘ 2 ::ₘ A.map (3 * ·) := by rw [hX_eq]; simp [A]
  have hY_map : Y = my ::ₘ B_sc.map (3 * ·) := by rw [hY_eq]; simp [B_sc]
  have hA_pos : ∀ x ∈ A, 1 ≤ x := fun x hx => by rw [Multiset.mem_replicate] at hx; rw [hx.2]
  have hB_pos : ∀ y ∈ B_sc, 1 ≤ y := fun y hy => by rw [Multiset.mem_replicate] at hy; rw [hy.2]; clear * - hbg2; omega
  by_cases hstarX : p - 1 ≤ b ∧ 3 * bg * (p - 1) ≤ mx - 2
  · refine h3_s2_m1_star_x0 hd_eq hp4 hpq le_rfl hmx3 hmy3 hX_sum hY_sum hXY_pq hX_map hY_map hA_pos hB_pos
      (B1 := Multiset.replicate (p - 1) bg) (B2 := Multiset.replicate (b - (p - 1)) bg) ?_
      (by simp) ?_
    · rw [← Multiset.replicate_add, Nat.add_sub_cancel' hstarX.1]
    · simp only [Multiset.sum_replicate, smul_eq_mul]
      have h1 : 3 * ((p - 1) * bg) = 3 * bg * (p - 1) := by ring
      rw [h1]; exact hstarX.2
  by_cases hstarY : p - 1 ≤ a ∧ 3 * (p - 1) ≤ my - 2
  · refine h3_s2_m1_star_y0 hd_eq hp4 hpq le_rfl hmx3 hmy3 hX_sum hY_sum hXY_pq hX_map hY_map hA_pos hB_pos
      (A1 := Multiset.replicate (p - 1) 1) (A2 := Multiset.replicate (a - (p - 1)) 1) ?_
      (by simp) (by simpa using hstarY.2)
    rw [← Multiset.replicate_add, Nat.add_sub_cancel' hstarY.1]
  set t : ℕ := if mx ≤ my + 1 then 0 else (mx - my - 2) / (3 * bg) + 1 with ht_def
  have ht_le_mx : 3 * bg * t ≤ mx := by
    dsimp only [t]; split_ifs with hle
    · simp
    · have hdiv := Nat.div_add_mod (mx - my - 2) (3 * bg)
      have h1 : 3 * bg * ((mx - my - 2) / (3 * bg)) ≤ mx - my - 2 := by clear * - hdiv; omega
      rw [mul_add, mul_one]; clear * - h1 hmy_ge hle; omega
  set mx0 : ℕ := mx - 3 * bg * t with hmx0_def
  have hmx0_le : mx0 ≤ my + 1 := by
    dsimp only [mx0, t]; split_ifs with hle
    · simpa using hle
    · have hdiv := Nat.div_add_mod (mx - my - 2) (3 * bg)
      have hmod := Nat.mod_lt (mx - my - 2) (by clear * - hbg2; omega : 0 < 3 * bg)
      rw [mul_add, mul_one]; clear * - hdiv hmod hle hmy_ge hbg2; omega
  have hmx0_ge3 : 3 ≤ mx0 := by
    dsimp only [mx0, t]; split_ifs with hle
    · simpa using hmx3
    · have hdiv := Nat.div_add_mod (mx - my - 2) (3 * bg)
      have h1 : 3 * bg * ((mx - my - 2) / (3 * bg)) ≤ mx - my - 2 := by clear * - hdiv; omega
      have hge2 : 2 ≤ mx - 3 * bg * ((mx - my - 2) / (3 * bg) + 1) := by
        rw [mul_add, mul_one]; clear * - h1 hmy_ge hle; omega
      by_cases hgt : 3 * bg < my
      · rw [mul_add, mul_one]; clear * - h1 hgt hle; omega
      · have hmy_eq : my = 3 * bg := by clear * - hmy_ge hgt; omega
        have hmx_mod : mx % 3 = 1 := by
          have h2 : (mx + 2) % 3 = 0 := by
            have : (mx + 2 + 3 * a) % 3 = (3 * bg + 3 * bg * b) % 3 := by rw [hsum_eq, hmy_eq]
            have h3 : (3 * bg + 3 * bg * b) % 3 = 0 := by
              have : 3 * bg + 3 * bg * b = 3 * (bg + bg * b) := by ring
              rw [this, Nat.mul_mod_right]
            rw [h3, add_comm, mul_comm 3 a, Nat.mul_add_mod_self_right] at this; exact this
          clear * - h2; omega
        have hmx0_mod : (mx - 3 * bg * ((mx - my - 2) / (3 * bg) + 1)) % 3 = 1 := by
          have h3 : mx = (mx - 3 * bg * ((mx - my - 2) / (3 * bg) + 1)) +
              3 * (bg * ((mx - my - 2) / (3 * bg) + 1)) := by
            have hle' : 3 * bg * ((mx - my - 2) / (3 * bg) + 1) ≤ mx := by
              rw [mul_add, mul_one]; clear * - h1 hmy_ge hle; omega
            have hassoc : 3 * bg * ((mx - my - 2) / (3 * bg) + 1) =
                3 * (bg * ((mx - my - 2) / (3 * bg) + 1)) := by ring
            clear * - hle' hassoc; omega
          have h4 := congrArg (· % 3) h3
          rw [Nat.add_mul_mod_self_left] at h4; rw [← h4, hmx_mod]
        clear * - hge2 hmx0_mod; omega
  have hdiv3_my : 3 ∣ (my + 1 - mx0) := by
    have h1 : mx0 + 3 * (bg * t) = mx := by
      have : 3 * (bg * t) = 3 * bg * t := by ring
      rw [this]; exact Nat.sub_add_cancel ht_le_mx
    have h2 : (my + 1 - mx0) % 3 = 0 := by
      have h3 : (mx0 + 2 + 3 * (bg * t + a)) = my + 3 * (bg * b) := by
        have : mx0 + 2 + 3 * (bg * t + a) = (mx0 + 3 * (bg * t)) + 2 + 3 * a := by ring
        rw [this, h1, hsum_eq]; ring
      have h4 := congrArg (· % 3) h3
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at h4
      have h5 : my + 1 = (my + 1 - mx0) + mx0 := by clear * - hmx0_le; omega
      clear * - h4 h5; omega
    exact Nat.dvd_of_mod_eq_zero h2
  have ht_le_b1 : t ≤ b - 1 := by
    by_cases hle : mx ≤ my + 1
    · have : t = 0 := if_pos hle
      rw [this]; exact Nat.zero_le _
    · by_contra hbt; push Not at hbt
      have htb : b ≤ t := by clear * - hbt hb3; omega
      have ht_ge1 : 1 ≤ t := by clear * - htb hb3; omega
      have ht1_le : 3 * bg * (t - 1) ≤ mx - my - 2 := by
        have : t - 1 = (mx - my - 2) / (3 * bg) := by simp [t, hle]
        rw [this]; exact Nat.mul_div_le _ _
      have hba : 3 * bg * (b - 1) ≤ 3 * bg * (t - 1) := Nat.mul_le_mul_left _ (by clear * - htb; omega)
      have ha_bd : 3 * a + 4 ≤ my := by
        have h1 : 3 * bg * (b - 1) + 3 * bg = 3 * bg * b := by
          rw [← mul_add_one, Nat.sub_add_cancel (by clear * - hb3; omega)]
        clear * - hsum_eq ht1_le hba h1 hmy_ge hle; omega
      by_cases hbp : p - 1 ≤ b
      · apply hstarX; refine ⟨hbp, ?_⟩
        have h1 : 3 * bg * (p - 1) ≤ 3 * bg * t := Nat.mul_le_mul_left _ (le_trans hbp htb)
        clear * - h1 ht_le_mx hmx0_ge3 hmx0_def; omega
      · apply hstarY
        have hap : p - 1 ≤ a := by clear * - hbp hXc hYc hXY_pq hpq; omega
        refine ⟨hap, ?_⟩
        have h1 : 3 * (p - 1) ≤ 3 * a := Nat.mul_le_mul_left 3 hap
        clear * - h1 ha_bd; omega
  set k : ℕ := b + 1 - t with hk_def
  have hk2 : 2 ≤ k := by clear * - ht_le_b1 hb3 hk_def; omega
  by_cases hkp : k ≤ p
  · set v0 : ℕ := mx0 - 1
    have hv0_2 : 2 ≤ v0 := by clear * - hmx0_ge3; dsimp only [v0]; omega
    set Y0 : List ℕ := (v0 + 3 - 2) :: 2 :: List.replicate (k - 2) 3
    set Z0 : List ℕ := v0 :: List.replicate (k - 1) 3
    have hY0_len : Y0.length = k := by simp [Y0]; clear * - hk2; omega
    have hZ0_len : Z0.length = k := by simp [Z0]; clear * - hk2; omega
    have hY0_sum : Y0.sum = v0 + (k - 1) * 3 := by
      simp only [Y0, List.sum_cons, List.sum_replicate, smul_eq_mul]
      have : v0 + 3 - 2 = v0 + 1 := by clear * -; omega
      rw [this]; clear * - hk2; omega
    have hZ0_sum : Z0.sum = v0 + (k - 1) * 3 := by simp [Z0]
    have hY0_2 : ∀ x ∈ Y0, 2 ≤ x := fun x hx => by
      simp only [Y0, List.mem_cons, List.mem_replicate] at hx
      rcases hx with rfl | rfl | ⟨_, rfl⟩ <;> (clear * - hv0_2; omega)
    have hZ0_2 : ∀ y ∈ Z0, 2 ≤ y := fun y hy => by
      simp only [Z0, List.mem_cons, List.mem_replicate] at hy
      rcases hy with rfl | ⟨_, rfl⟩ <;> (clear * - hv0_2; omega)
    let dy : Fin Y0.length → ℕ := fun i => if i.val = 0 then t else 0
    let dz : Fin Y0.length → ℕ := fun i => if i.val = 0 then (my - v0) / 3 else bg - 1
    have hsum_dy : ∑ i : Fin Y0.length, dy i = t := by
      let i0 : Fin Y0.length := ⟨0, by rw [hY0_len]; clear * - hk2; omega⟩
      rw [Finset.sum_eq_single i0]
      · simp [dy, i0]
      · intro j _ hne; simp only [dy]; split_ifs with h
        · exfalso; exact hne (Fin.ext h)
        · rfl
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hmy_v0_eq : my - v0 = my + 1 - mx0 := by clear * - hmx0_ge3 hmx0_le; dsimp only [v0]; omega
    have hsum_dz : ∑ i : Fin Y0.length, dz i = a - (k - 2) := by
      let i0 : Fin Y0.length := ⟨0, by rw [hY0_len]; clear * - hk2; omega⟩
      have hterm : ∀ i : Fin Y0.length, dz i = if i = i0 then (my - v0) / 3 else bg - 1 := fun i => by
        by_cases h0 : i.val = 0
        · have hi0 : i = i0 := Fin.ext h0; simp [dz, hi0, i0]
        · have hne0 : i ≠ i0 := fun h => h0 (congrArg Fin.val h); simp only [dz, h0, hne0, ↓reduceIte]
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.filter_eq' Finset.univ i0, if_pos (Finset.mem_univ _), Finset.sum_singleton]
      have hfc : (Finset.univ.filter (fun x : Fin Y0.length => ¬ x = i0)).card = k - 1 := by
        have h1 : Finset.univ.filter (fun x : Fin Y0.length => ¬ x = i0) = Finset.univ.erase i0 := by
          ext x; simp
        rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, hY0_len]
      rw [Finset.sum_const, smul_eq_mul, hfc]
      have hmul : 3 * ((my - v0) / 3 + (k - 1) * (bg - 1)) + 3 * (k - 2) = 3 * a := by
        rw [mul_add, Nat.mul_div_cancel' (by rw [hmy_v0_eq]; exact hdiv3_my), hmy_v0_eq]
        have hbg1 : (k - 1) * (bg - 1) + (k - 1) = (k - 1) * bg := by
          rw [← mul_add_one, Nat.sub_add_cancel (by clear * - hbg2; omega)]
        have hk_b : (k - 1) + t = b := by clear * - ht_le_b1 hb3 hk_def; omega
        have hbt_eq : 3 * bg * (k - 1) + 3 * bg * t = 3 * bg * b := by rw [← mul_add, hk_b]
        have hmx_t : mx0 + 3 * bg * t = mx := Nat.sub_add_cancel ht_le_mx
        have h3k : 3 * ((k - 1) * (bg - 1)) + 3 * (k - 1) = 3 * bg * (k - 1) := by
          have : 3 * ((k - 1) * (bg - 1) + (k - 1)) = 3 * ((k - 1) * bg) := congrArg (3 * ·) hbg1
          linarith only [this]
        clear * - h3k hbt_eq hmx_t hsum_eq hmx0_ge3 hmx0_le hk2; omega
      have h3a : 3 * (k - 2) ≤ 3 * a := by clear * - hmul; omega
      have hk2_a : k - 2 ≤ a := Nat.le_of_mul_le_mul_left h3a (by decide)
      have hmul2 : 3 * ((my - v0) / 3 + (k - 1) * (bg - 1)) = 3 * (a - (k - 2)) := by
        have hsub : 3 * (a - (k - 2)) + 3 * (k - 2) = 3 * a := by rw [← mul_add, Nat.sub_add_cancel hk2_a]
        clear * - hmul hsub; omega
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hmul2
    have hk2_le_a : k - 2 ≤ a := by
      have h1 : (my - v0) / 3 + (k - 1) * (bg - 1) + (k - 2) = a := by
        have hmul : 3 * ((my - v0) / 3 + (k - 1) * (bg - 1) + (k - 2)) = 3 * a := by
          rw [mul_add, mul_add, Nat.mul_div_cancel' (by rw [hmy_v0_eq]; exact hdiv3_my), hmy_v0_eq]
          have hbg1 : (k - 1) * (bg - 1) + (k - 1) = (k - 1) * bg := by
            rw [← mul_add_one, Nat.sub_add_cancel (by clear * - hbg2; omega)]
          have hk_b : (k - 1) + t = b := by clear * - ht_le_b1 hb3 hk_def; omega
          have hbt_eq : 3 * bg * (k - 1) + 3 * bg * t = 3 * bg * b := by rw [← mul_add, hk_b]
          have hmx_t : mx0 + 3 * bg * t = mx := Nat.sub_add_cancel ht_le_mx
          have h3k : 3 * ((k - 1) * (bg - 1)) + 3 * (k - 1) = 3 * bg * (k - 1) := by
            have : 3 * ((k - 1) * (bg - 1) + (k - 1)) = 3 * ((k - 1) * bg) := congrArg (3 * ·) hbg1
            linarith only [this]
          clear * - h3k hbt_eq hmx_t hsum_eq hmx0_ge3 hmx0_le hk2; omega
        exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hmul
      clear * - h1; omega
    set t1_z := min (p - k) (a - (k - 2))
    have ht1z_le : t1_z ≤ ∑ i : Fin Y0.length, dz i := by rw [hsum_dz]; exact min_le_right _ _
    have ht1y_le : (p - k) - t1_z ≤ ∑ i : Fin Y0.length, dy i := by
      rw [hsum_dy]; clear * - hXc hYc hXY_pq hkp hpq hk2 hk_def ht_le_b1 hk2_le_a; omega
    rcases split_fin_fn Y0.length dz t1_z ht1z_le with ⟨rz1, rz2, hrz_eq, hrz1_sum⟩
    rcases split_fin_fn Y0.length dy ((p - k) - t1_z) ht1y_le with ⟨ry1, ry2, hry_eq, hry1_sum⟩
    have hrz_tot : (∑ i : Fin Y0.length, rz1 i) + (∑ i : Fin Y0.length, rz2 i) = a - (k - 2) := by
      rw [← Finset.sum_add_distrib]; simp only [hrz_eq]; exact hsum_dz
    have hry_tot : (∑ i : Fin Y0.length, ry1 i) + (∑ i : Fin Y0.length, ry2 i) = t := by
      rw [← Finset.sum_add_distrib]; simp only [hry_eq]; exact hsum_dy
    have hEdge := c2k_leaf_free_prefix_both_stars Y0 Z0 (by rw [hY0_len]; exact hk2)
      (by rw [hY0_len, hZ0_len]) hY0_2 hZ0_2 (by rw [hY0_sum, hZ0_sum])
      ((3 : ℤ) - 2) (by decide) (h3_s2_c2k_pref_check (r := 3) (v0 := v0) (k := k) le_rfl hv0_2 hk2)
      (mb := 3) (mc := 3 * bg) (by decide) (by clear * - hbg2; omega)
      rz1 rz2 ry1 ry2 ⟨0, by rw [hY0_len]; clear * - hk2; omega⟩
    rcases hEdge with ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
    have hD_eq : Y0.sum + ((∑ i, rz1 i) + (∑ i, rz2 i)) * 3 + ((∑ i, ry1 i) + (∑ i, ry2 i)) * (3 * bg) = d := by
      rw [hY0_sum, hrz_tot, hry_tot, ← hX_sum, hXs]
      have hmx_t : mx0 + 3 * bg * t = mx := Nat.sub_add_cancel ht_le_mx
      have h3a : (a - (k - 2)) * 3 + (k - 2) * 3 = 3 * a := by
        rw [← add_mul, Nat.sub_add_cancel hk2_le_a, mul_comm]
      have h3k : (k - 1) * 3 = 3 + (k - 2) * 3 := by clear * - hk2; omega
      have htmul : t * (3 * bg) = 3 * bg * t := mul_comm _ _
      rw [htmul]; clear * - hmx_t h3a h3k hmx0_ge3; dsimp only [v0]; omega
    refine realizable_cast hD_eq ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
    · rw [hfx]
      have hp_e : Y0.length + ∑ i, rz1 i + ∑ i, ry1 i = p := by
        rw [hrz1_sum, hry1_sum, hY0_len]; clear * - hkp; omega
      have hq_e : Y0.length + ∑ i, rz2 i + ∑ i, ry2 i = q := by
        clear * - hp_e hY0_len hrz_tot hry_tot hXc hYc hXY_pq hk2 hk_def ht_le_b1 hk2_le_a; omega
      have hs_e : Y0.sum - 2 * Y0.length + ((∑ i, rz1 i) + (∑ i, rz2 i)) * (3 - 1) +
          ((∑ i, ry1 i) + (∑ i, ry2 i)) * (3 * bg - 1) = s := by
        have hY0_2k : 2 * Y0.length ≤ Y0.sum := by rw [hY0_len, hY0_sum]; clear * - hv0_2 hk2; omega
        have hm1 : ((∑ i, rz1 i) + (∑ i, rz2 i)) * 3 =
            ((∑ i, rz1 i) + (∑ i, rz2 i)) * (3 - 1) + ((∑ i, rz1 i) + (∑ i, rz2 i)) := by clear * -; omega
        have hm2 : ((∑ i, ry1 i) + (∑ i, ry2 i)) * (3 * bg) =
            ((∑ i, ry1 i) + (∑ i, ry2 i)) * (3 * bg - 1) + ((∑ i, ry1 i) + (∑ i, ry2 i)) := by
          have := Nat.mul_add ((∑ i, ry1 i) + (∑ i, ry2 i)) (3 * bg - 1) 1
          rw [Nat.sub_add_cancel (by clear * - hbg2; omega), mul_one] at this; exact this
        clear * - hD_eq hd_eq hp_e hq_e hY0_2k hm1 hm2; omega
      rw [hp_e, hq_e, hs_e]
    · rw [hfy, hrz_tot]
      have hYnew : List.ofFn (fun i : Fin Y0.length => Y0[i.val] + (ry1 i + ry2 i) * (3 * bg)) =
          mx :: 2 :: List.replicate (k - 2) 3 := by
        apply List.ext_getElem
        · simp [hY0_len]; clear * - hk2; omega
        · intro i hi1 hi2
          rw [List.getElem_ofFn, hry_eq]
          rcases i with _ | _ | j
          · simp only [Y0, dy, List.getElem_cons_zero, ↓reduceIte]
            have hmx_t : mx0 + 3 * bg * t = mx := Nat.sub_add_cancel ht_le_mx
            have htmul : t * (3 * bg) = 3 * bg * t := mul_comm _ _
            rw [htmul]; clear * - hmx_t hmx0_ge3; dsimp only [v0]; omega
          · simp [Y0, dy]
          · simp [Y0, dy]
      rw [hYnew, hX_eq]
      change (mx ::ₘ 2 ::ₘ (List.replicate (k - 2) 3 : Multiset ℕ)) + Multiset.replicate (a - (k - 2)) 3 = _
      rw [Multiset.coe_replicate, Multiset.cons_add, Multiset.cons_add, ← Multiset.replicate_add,
        Nat.add_sub_cancel' hk2_le_a]
    · rw [hfz, hry_tot]
      have hZnew : List.ofFn (fun i : Fin Y0.length => Z0[i.val]'(by rw [hZ0_len, ← hY0_len]; exact i.isLt) + (rz1 i + rz2 i) * 3) =
          my :: List.replicate (k - 1) (3 * bg) := by
        apply List.ext_getElem
        · simp [hY0_len]; clear * - hk2; omega
        · intro i hi1 hi2
          rw [List.getElem_ofFn, hrz_eq]
          rcases i with _ | j
          · simp only [Z0, dz, List.getElem_cons_zero, ↓reduceIte]
            have h1 : (my - v0) / 3 * 3 = my - v0 := by
              rw [mul_comm]; exact Nat.mul_div_cancel' (by rw [hmy_v0_eq]; exact hdiv3_my)
            rw [h1]; clear * - hmx0_ge3 hmx0_le; dsimp only [v0]; omega
          · simp only [Z0, dz, List.getElem_cons_succ, List.getElem_replicate, Nat.succ_ne_zero, ↓reduceIte]
            have : 3 + (bg - 1) * 3 = 3 * bg := by
              rw [mul_comm (bg - 1) 3, add_comm, ← mul_add_one, Nat.sub_add_cancel (by clear * - hbg2; omega)]
            exact this
      rw [hZnew, hY_eq]
      change (my ::ₘ (List.replicate (k - 1) (3 * bg) : Multiset ℕ)) + Multiset.replicate t (3 * bg) = _
      rw [Multiset.coe_replicate, Multiset.cons_add, ← Multiset.replicate_add]
      congr 2; clear * - ht_le_b1 hb3 hk_def; omega
  · push Not at hkp
    have hpt_le_b : p + t ≤ b := by clear * - hkp ht_le_b1 hb3 hk_def; omega
    set L : List ℕ := List.replicate (p - 1) 3
    have hL_len : L.length = p - 1 := List.length_replicate
    have hk2L : 2 ≤ L.length := by rw [hL_len]; clear * - hp4; omega
    let r1 : Fin L.length → ℕ := fun i => if i.val = 1 then 1 else 0
    let r2 : Fin L.length → ℕ := fun i => if i.val = 0 then 0 else if i.val = 1 then bg - 2 else bg - 1
    have hr1_sum : ∑ i : Fin L.length, r1 i = 1 := by
      let i1 : Fin L.length := ⟨1, by clear * - hk2L; omega⟩
      rw [Finset.sum_eq_single i1]
      · simp [r1, i1]
      · intro j _ hne; simp only [r1]; split_ifs with h
        · exfalso; exact hne (Fin.ext h)
        · rfl
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hr12_sum : (∑ i : Fin L.length, r1 i) + (∑ i : Fin L.length, r2 i) = (p - 2) * (bg - 1) := by
      rw [← Finset.sum_add_distrib]
      let i0 : Fin L.length := ⟨0, by clear * - hk2L; omega⟩
      have hterm : ∀ i : Fin L.length, r1 i + r2 i = if i = i0 then 0 else bg - 1 := fun i => by
        by_cases h0 : i.val = 0
        · have hi0 : i = i0 := Fin.ext h0; simp [r1, r2, hi0, i0]
        · have hne0 : i ≠ i0 := fun h => h0 (congrArg Fin.val h)
          by_cases h1 : i.val = 1
          · simp [r1, r2, h1, hne0]; clear * - hbg2; omega
          · simp [r1, r2, h0, h1, hne0]
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul]
      have hfc : (Finset.univ.filter (fun x : Fin L.length => ¬ x = i0)).card = p - 2 := by
        have h1 : Finset.univ.filter (fun x : Fin L.length => ¬ x = i0) = Finset.univ.erase i0 := by
          ext x; simp
        rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, hL_len]; clear * - hp4; omega
      rw [hfc]
    have ha_ge_bd : (p - 2) * bg + 3 ≤ a := by
      have h3a : 3 * a + 3 ≥ 3 * bg * p := by
        have hmx_t : mx0 + 3 * bg * t = mx := Nat.sub_add_cancel ht_le_mx
        have hbp_t : 3 * bg * p + 3 * bg * t ≤ 3 * bg * b := by
          rw [← mul_add]; exact Nat.mul_le_mul_left _ hpt_le_b
        clear * - hsum_eq hmx_t hbp_t hmx0_le; omega
      have ha_p : bg * p ≤ a + 1 := Nat.le_of_mul_le_mul_left (by
        have h1 : 3 * (bg * p) = 3 * bg * p := by ring
        rw [h1, mul_add, mul_one]; exact h3a) (by decide)
      have hbp_split : bg * p = (p - 2) * bg + 2 * bg := by
        have : p = (p - 2) + 2 := by clear * - hp4; omega
        conv_lhs => rw [this, mul_add, mul_comm bg (p - 2), mul_comm bg 2]
      clear * - ha_p hbp_split hbg2; omega
    set a2 : ℕ := a - (p - 1) - (p - 2) * (bg - 1)
    have hp_sum_eq : (p - 1) + (p - 2) * (bg - 1) = (p - 2) * bg + 1 := by
      have : (p - 2) * (bg - 1) + (p - 2) = (p - 2) * bg := by
        rw [← mul_add_one, Nat.sub_add_cancel (by clear * - hbg2; omega)]
      clear * - this hp4; omega
    have ha2_eq : a2 + (p - 1) + (p - 2) * (bg - 1) = a := by clear * - ha_ge_bd hp_sum_eq; dsimp only [a2]; omega
    have ha2_ge2 : 2 ≤ a2 := by clear * - ha_ge_bd hp_sum_eq; dsimp only [a2]; omega
    set d2 : ℕ := mx + 2 + 3 * a2
    set B2 : Multiset ℕ := mx ::ₘ 2 ::ₘ Multiset.replicate a2 3
    set C2 : Multiset ℕ := Multiset.replicate (b + 2 - p) (3 * bg)
    set v_att : ℕ := my - 3
    have hL_sum : L.sum = 3 * (p - 1) := by simp [L]; ring
    have hd2_eq : L.sum + ((∑ i : Fin L.length, r1 i) + (∑ i : Fin L.length, r2 i)) * 3 + d2 = d := by
      rw [hL_sum, hr12_sum, ← hX_sum, hXs]; dsimp only [d2]
      have : 3 * a2 + 3 * (p - 1) + 3 * ((p - 2) * (bg - 1)) = 3 * a := by rw [← mul_add, ← mul_add, ha2_eq]
      clear * - this; omega
    have hB2_sum : B2.sum = d2 := by simp [B2, d2]; ring
    have hC2_sum : (v_att ::ₘ C2).sum = d2 := by
      have h1 : 3 * (p - 1) + ((p - 2) * (bg - 1)) * 3 = 3 + (p - 2) * (3 * bg) := by
        have h2a : (p - 2) * (bg - 1) + (p - 2) = (p - 2) * bg := by
          rw [← mul_add_one, Nat.sub_add_cancel (by clear * - hbg2; omega)]
        have h2b : p - 1 = (p - 2) + 1 := by clear * - hp4; omega
        rw [h2b]; linarith only [h2a]
      have h2 : (v_att ::ₘ C2).sum = (my - 3) + (b + 2 - p) * (3 * bg) := by simp [v_att, C2]
      have h3 : (b + 2 - p) * (3 * bg) + (p - 2) * (3 * bg) = 3 * bg * b := by
        rw [← add_mul, mul_comm (3 * bg) b]; congr 1; clear * - hpt_le_b hp4; omega
      rw [hL_sum, hr12_sum, ← hY_sum, hYs] at hd2_eq
      clear * - h1 h2 h3 hd2_eq hmy3; omega
    have h2_le : B2.card + C2.card ≤ d2 := by
      have hBc : B2.card = 2 + a2 := by simp [B2]; clear * -; omega
      have hCc : C2.card = b + 2 - p := by simp [C2]
      have hC3 : 3 * (b + 2 - p) ≤ (v_att ::ₘ C2).sum := by
        simp only [C2, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
        have := Nat.mul_le_mul_left (b + 2 - p) (by clear * - hbg2; omega : 3 ≤ 3 * bg)
        clear * - this; omega
      rw [hC2_sum] at hC3; rw [hBc, hCc]; clear * - hC3 hmx3 ha2_ge2; dsimp only [d2] at hC3 ⊢; omega
    have ht2 : HasMultiTree d2 B2 (v_att ::ₘ C2) := by
      refine universal_multiTree (B2.card + (v_att ::ₘ C2).card) rfl Multiset.cons_ne_zero Multiset.cons_ne_zero ?_ ?_
        hB2_sum hC2_sum ?_
      · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hx
        · clear * - hmx3; omega
        · rcases Multiset.mem_cons.mp hx with rfl | hx
          · decide
          · rw [Multiset.mem_replicate] at hx; rw [hx.2]; decide
      · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hy
        · clear * - hbg2 hmy_ge; dsimp only [v_att]; omega
        · rw [Multiset.mem_replicate] at hy; rw [hy.2]; clear * - hbg2; omega
      · have hg1 : (B2 + (v_att ::ₘ C2)).gcd = 1 := by
          refine Nat.dvd_one.mp ?_
          have h2m : 2 ∈ B2 + (v_att ::ₘ C2) := Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
          have h3m : 3 ∈ B2 + (v_att ::ₘ C2) := Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_replicate.mpr ⟨by clear * - ha2_ge2; omega, rfl⟩))))
          have := Nat.dvd_gcd (Multiset.gcd_dvd h2m) (Multiset.gcd_dvd h3m); simpa using this
        rw [hg1, one_mul, Multiset.card_cons v_att C2, ← Nat.add_assoc, Nat.add_sub_cancel]; exact h2_le
    refine glue_c2k_stars_z_1mt L hk2L (fun x hx => by rw [List.mem_replicate] at hx; rw [hx.2]; decide)
      (by decide) r1 r2 ⟨by simp [r1], by simp [r2]⟩ hd_eq hd2_eq
      (by rw [hr1_sum, hL_len]; clear * - hp4; omega)
      (by have hBc : B2.card = 2 + a2 := by simp [B2]; clear * -; omega
          have hCc : C2.card = b + 2 - p := by simp [C2]
          have h1 : 1 ≤ (p - 2) * (bg - 1) := Nat.mul_le_mul (by clear * - hp4; omega : 1 ≤ p - 2) (by clear * - hbg2; omega : 1 ≤ bg - 1)
          have hr2_sum : ∑ i : Fin L.length, r2 i = (p - 2) * (bg - 1) - 1 := by clear * - hr1_sum hr12_sum h1; omega
          rw [hr2_sum, hL_len, hBc, hCc]; clear * - ha2_eq hXc hYc hXY_pq hp4 hpt_le_b h1; omega)
      h2_le ?_ ?_ ht2
    · rw [hX_eq, hr12_sum]
      have hL_coe : (L : Multiset ℕ) = Multiset.replicate (p - 1) 3 := Multiset.coe_replicate _ _
      rw [hL_coe]; simp only [B2]
      have h1 : Multiset.replicate (p - 1) 3 + Multiset.replicate ((p - 2) * (bg - 1)) 3 +
          (mx ::ₘ 2 ::ₘ Multiset.replicate a2 3) =
          mx ::ₘ 2 ::ₘ (Multiset.replicate a2 3 + Multiset.replicate (p - 1) 3 + Multiset.replicate ((p - 2) * (bg - 1)) 3) := by
        simp only [Multiset.add_cons]; congr 1; congr 1; abel
      rw [h1, ← Multiset.replicate_add, ← Multiset.replicate_add, ha2_eq]
    · have hL0 : L[0]'(by clear * - hk2L; omega) = 3 := by simp [L]
      have hof : List.ofFn (fun i : Fin L.length => L[i.val] + (r1 i + r2 i) * 3) =
          3 :: List.replicate (p - 2) (3 * bg) := by
        apply List.ext_getElem
        · simp [hL_len]; clear * - hp4; omega
        · intro i hi1 hi2
          rw [List.getElem_ofFn]
          rcases i with _ | j
          · simp [L, r1, r2]
          · simp only [List.getElem_cons_succ, List.getElem_replicate]
            have hLi : L[j + 1]'(by clear * - hi1; simp at hi1; exact hi1) = 3 := by simp [L]
            rw [hLi]
            by_cases hj0 : j = 0
            · subst hj0; simp only [r1, r2]; simp; clear * - hbg2; omega
            · have hne1 : j + 1 ≠ 1 := by clear * - hj0; omega
              simp only [r1, r2, Nat.succ_ne_zero, hne1, ↓reduceIte, zero_add]
              rw [mul_comm (bg - 1) 3, add_comm, ← mul_add_one, Nat.sub_add_cancel (by clear * - hbg2; omega)]
      rw [hof, hL0]
      have hadd : 3 + v_att = my := by clear * - hmy3; dsimp only [v_att]; omega
      rw [hadd]
      change Y = my ::ₘ (3 ::ₘ (List.replicate (p - 2) (3 * bg) : Multiset ℕ)).erase 3 + C2
      rw [Multiset.erase_cons_head, Multiset.coe_replicate, Multiset.cons_add,
        ← Multiset.replicate_add, hY_eq]
      congr 2; clear * - hpt_le_b hp4; omega

/-- Stratum 2 `r = 3` jump family J2: `A = ag^a`, `B_sc = 1^b` with `2 ≤ ag`.
    Closed unconditionally via `c2k_leaf_free_prefix_both_stars` and `glue_c2k_stars_y_1mt`. -/

private lemma h3_s2_r3_J2 {d p q s mx my a b ag : ℕ} {X Y : Multiset ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hag2 : 2 ≤ ag) (hmx_ge : 3 * ag ≤ mx) (hmy3 : 3 ≤ my)
    (_ha2 : 2 ≤ a) (hb3 : 3 ≤ b)
    (hX_sum : X.sum = d) (hY_sum : Y.sum = d) (hXY_pq : X.card + Y.card = p + q)
    (hX_eq : X = mx ::ₘ 2 ::ₘ Multiset.replicate a (3 * ag))
    (hY_eq : Y = my ::ₘ Multiset.replicate b 3) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = X ∧ fullCycleType z = Y ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hXc : X.card = a + 2 := by rw [hX_eq]; simp
  have hYc : Y.card = b + 1 := by rw [hY_eq]; simp
  have hXs : X.sum = mx + 2 + 3 * ag * a := by rw [hX_eq]; simp; ring
  have hYs : Y.sum = my + 3 * b := by rw [hY_eq]; simp; ring
  have hsum_eq : mx + 2 + 3 * ag * a = my + 3 * b := by rw [← hXs, ← hYs, hX_sum, hY_sum]
  set t : ℕ := if my + 1 ≤ mx then 0 else (my - mx) / (3 * ag) + 1 with ht_def
  have ht_le_my : 3 * ag * t ≤ my := by
    dsimp only [t]; split_ifs with hle
    · simp
    · have hdiv := Nat.div_add_mod (my - mx) (3 * ag)
      have h1 : 3 * ag * ((my - mx) / (3 * ag)) ≤ my - mx := by clear * - hdiv; omega
      rw [mul_add, mul_one]; clear * - h1 hmx_ge hle; omega
  set my0 : ℕ := my - 3 * ag * t with hmy0_def
  have hmy0_le : my0 + 1 ≤ mx := by
    dsimp only [my0, t]; split_ifs with hle
    · simpa using hle
    · have hdiv := Nat.div_add_mod (my - mx) (3 * ag)
      have hmod := Nat.mod_lt (my - mx) (by clear * - hag2; omega : 0 < 3 * ag)
      rw [mul_add, mul_one]; clear * - hdiv hmod hle hmx_ge hag2; omega
  have hmy0_ge2 : 2 ≤ my0 := by
    dsimp only [my0, t]; split_ifs with hle
    · clear * - hmy3; simp; omega
    · have hdiv := Nat.div_add_mod (my - mx) (3 * ag)
      have h1 : 3 * ag * ((my - mx) / (3 * ag)) ≤ my - mx := by clear * - hdiv; omega
      have hge0 : mx - 3 * ag ≤ my - 3 * ag * ((my - mx) / (3 * ag) + 1) := by
        rw [mul_add, mul_one]; clear * - h1 hmx_ge hle; omega
      by_cases hgt2 : 3 * ag + 2 ≤ mx
      · clear * - hge0 hgt2; omega
      · have hmy_mod : my % 3 = (mx + 2) % 3 := by
          have h3 : (mx + 2 + 3 * (ag * a)) % 3 = (my + 3 * b) % 3 := by
            have : mx + 2 + 3 * (ag * a) = mx + 2 + 3 * ag * a := by ring
            rw [this, hsum_eq]
          rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at h3; exact h3.symm
        have hmy0_mod : (my - 3 * ag * ((my - mx) / (3 * ag) + 1)) % 3 = (mx + 2) % 3 := by
          have h3 : my = (my - 3 * ag * ((my - mx) / (3 * ag) + 1)) +
              3 * (ag * ((my - mx) / (3 * ag) + 1)) := by
            have hle' : 3 * ag * ((my - mx) / (3 * ag) + 1) ≤ my := by
              rw [mul_add, mul_one]; clear * - h1 hmx_ge hle; omega
            have hassoc : 3 * ag * ((my - mx) / (3 * ag) + 1) =
                3 * (ag * ((my - mx) / (3 * ag) + 1)) := by ring
            clear * - hle' hassoc; omega
          have h4 := congrArg (· % 3) h3
          rw [Nat.add_mul_mod_self_left] at h4; rw [← h4, hmy_mod]
        have hmx_cases : mx = 3 * ag ∨ mx = 3 * ag + 1 := by clear * - hmx_ge hgt2; omega
        rcases hmx_cases with hmx0 | hmx1
        · rw [hmx0] at hmy0_mod ⊢
          have h2 : (3 * ag + 2) % 3 = 2 := by rw [add_comm, Nat.add_mul_mod_self_left]
          rw [h2] at hmy0_mod; clear * - hmy0_mod; omega
        · rw [hmx1] at hmy0_mod hge0 ⊢
          have h3 : (3 * ag + 1 + 2) % 3 = 0 := by
            have : 3 * ag + 1 + 2 = 3 * (ag + 1) := by ring
            rw [this, Nat.mul_mod_right]
          rw [h3] at hmy0_mod; clear * - hge0 hmy0_mod; omega
  have hdiv3_mx : 3 ∣ (mx - (my0 + 1)) := by
    have h1 : my0 + 3 * (ag * t) = my := by
      have : 3 * (ag * t) = 3 * ag * t := by ring
      rw [this]; exact Nat.sub_add_cancel ht_le_my
    have h2 : (mx - (my0 + 1)) % 3 = 0 := by
      have h3 : mx + 2 + 3 * (ag * a) = my0 + 3 * (ag * t + b) := by
        have : my0 + 3 * (ag * t + b) = (my0 + 3 * (ag * t)) + 3 * b := by ring
        rw [this, h1, ← hsum_eq]; ring
      have h4 := congrArg (· % 3) h3
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at h4
      have h5 : mx = (mx - (my0 + 1)) + (my0 + 1) := by clear * - hmy0_le; omega
      clear * - h4 h5; omega
    exact Nat.dvd_of_mod_eq_zero h2
  have ht_le_a : t ≤ a := by
    by_cases hle : my + 1 ≤ mx
    · have : t = 0 := if_pos hle
      rw [this]; exact Nat.zero_le _
    · by_contra hat; push Not at hat
      have ht1 : a ≤ t - 1 := by clear * - hat; omega
      have ht1_le : 3 * ag * (t - 1) ≤ my - mx := by
        have : t - 1 = (my - mx) / (3 * ag) := by simp [t, hle]
        rw [this]; exact Nat.mul_div_le _ _
      have ha_le : 3 * ag * a ≤ 3 * ag * (t - 1) := Nat.mul_le_mul_left _ ht1
      clear * - hsum_eq ht1_le ha_le hb3 hle; omega
  set k : ℕ := a + 2 - t with hk_def
  have hk2 : 2 ≤ k := by clear * - ht_le_a hk_def; omega
  by_cases hkp : k ≤ p
  · set Y0 : List ℕ := (my0 + 3 - 2) :: 2 :: List.replicate (k - 2) 3
    set Z0 : List ℕ := my0 :: List.replicate (k - 1) 3
    have hY0_len : Y0.length = k := by simp [Y0]; clear * - hk2; omega
    have hZ0_len : Z0.length = k := by simp [Z0]; clear * - hk2; omega
    have hY0_sum : Y0.sum = my0 + (k - 1) * 3 := by
      simp only [Y0, List.sum_cons, List.sum_replicate, smul_eq_mul]
      have : my0 + 3 - 2 = my0 + 1 := by clear * -; omega
      rw [this]; clear * - hk2; omega
    have hZ0_sum : Z0.sum = my0 + (k - 1) * 3 := by simp [Z0]
    have hY0_2 : ∀ x ∈ Y0, 2 ≤ x := fun x hx => by
      simp only [Y0, List.mem_cons, List.mem_replicate] at hx
      rcases hx with rfl | rfl | ⟨_, rfl⟩ <;> (clear * - hmy0_ge2; omega)
    have hZ0_2 : ∀ y ∈ Z0, 2 ≤ y := fun y hy => by
      simp only [Z0, List.mem_cons, List.mem_replicate] at hy
      rcases hy with rfl | ⟨_, rfl⟩ <;> (clear * - hmy0_ge2; omega)
    let dz : Fin Y0.length → ℕ := fun i => if i.val = 0 then t else 0
    let dy : Fin Y0.length → ℕ := fun i =>
      if i.val = 0 then (mx - (my0 + 1)) / 3 else if i.val = 1 then 0 else ag - 1
    have hsum_dz : ∑ i : Fin Y0.length, dz i = t := by
      let i0 : Fin Y0.length := ⟨0, by rw [hY0_len]; clear * - hk2; omega⟩
      rw [Finset.sum_eq_single i0]
      · simp [dz, i0]
      · intro j _ hne; simp only [dz]; split_ifs with h
        · exfalso; exact hne (Fin.ext h)
        · rfl
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hdy_total_eq : (mx - (my0 + 1)) / 3 + (k - 2) * (ag - 1) + (k - 1) = b := by
      have hmul : 3 * ((mx - (my0 + 1)) / 3 + (k - 2) * (ag - 1) + (k - 1)) = 3 * b := by
        rw [mul_add, mul_add, Nat.mul_div_cancel' hdiv3_mx]
        have hag1 : (k - 2) * (ag - 1) + (k - 2) = (k - 2) * ag := by
          rw [← mul_add_one, Nat.sub_add_cancel (by clear * - hag2; omega)]
        have hk_a : (k - 2) + t = a := by clear * - ht_le_a hk_def; omega
        have hat_eq : 3 * ag * (k - 2) + 3 * ag * t = 3 * ag * a := by rw [← mul_add, hk_a]
        have hmy_t : my0 + 3 * ag * t = my := Nat.sub_add_cancel ht_le_my
        have h3k : 3 * ((k - 2) * (ag - 1)) + 3 * (k - 2) = 3 * ag * (k - 2) := by
          have : 3 * ((k - 2) * (ag - 1) + (k - 2)) = 3 * ((k - 2) * ag) := congrArg (3 * ·) hag1
          linarith only [this]
        clear * - h3k hat_eq hmy_t hsum_eq hmy0_le hk2; omega
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hmul
    have hk1_le_b : k - 1 ≤ b := by clear * - hdy_total_eq; omega
    have hsum_dy : ∑ i : Fin Y0.length, dy i = b - (k - 1) := by
      let i0 : Fin Y0.length := ⟨0, by rw [hY0_len]; clear * - hk2; omega⟩
      let i1 : Fin Y0.length := ⟨1, by rw [hY0_len]; clear * - hk2; omega⟩
      have hi01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; simp [i0, i1] at this
      have hsplit : ∑ i : Fin Y0.length, dy i = dy i0 + dy i1 +
          ∑ i ∈ (Finset.univ.erase i0).erase i1, dy i := by
        rw [← Finset.add_sum_erase Finset.univ dy (Finset.mem_univ i0)]
        rw [← Finset.add_sum_erase (Finset.univ.erase i0) dy
          (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩)]
        ring
      rw [hsplit]
      have h0 : dy i0 = (mx - (my0 + 1)) / 3 := by simp [dy, i0]
      have h1 : dy i1 = 0 := by have hi1v : i1.val = 1 := rfl; simp only [dy, hi1v]; simp
      have hrest : ∀ i ∈ (Finset.univ.erase i0).erase i1, dy i = ag - 1 := fun i hi => by
        have hne1 : i.val ≠ 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        have hne0 : i.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
        simp only [dy, hne0, hne1, ↓reduceIte]
      rw [h0, h1, add_zero, Finset.sum_congr rfl hrest, Finset.sum_const, smul_eq_mul]
      have hcard : ((Finset.univ.erase i0).erase i1).card = k - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩),
          Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_fin, hY0_len]
        clear * - hk2; omega
      rw [hcard]; clear * - hdy_total_eq; omega
    set t1_z := min (p - k) t
    have ht1z_le : t1_z ≤ ∑ i : Fin Y0.length, dz i := by rw [hsum_dz]; exact min_le_right _ _
    have ht1y_le : (p - k) - t1_z ≤ ∑ i : Fin Y0.length, dy i := by
      rw [hsum_dy]; clear * - hXc hYc hXY_pq hkp hpq hk2 hk_def ht_le_a hk1_le_b; omega
    rcases split_fin_fn Y0.length dz t1_z ht1z_le with ⟨rz1, rz2, hrz_eq, hrz1_sum⟩
    rcases split_fin_fn Y0.length dy ((p - k) - t1_z) ht1y_le with ⟨ry1, ry2, hry_eq, hry1_sum⟩
    have hrz_tot : (∑ i : Fin Y0.length, rz1 i) + (∑ i : Fin Y0.length, rz2 i) = t := by
      rw [← Finset.sum_add_distrib]; simp only [hrz_eq]; exact hsum_dz
    have hry_tot : (∑ i : Fin Y0.length, ry1 i) + (∑ i : Fin Y0.length, ry2 i) = b - (k - 1) := by
      rw [← Finset.sum_add_distrib]; simp only [hry_eq]; exact hsum_dy
    have hEdge := c2k_leaf_free_prefix_both_stars Y0 Z0 (by rw [hY0_len]; exact hk2)
      (by rw [hY0_len, hZ0_len]) hY0_2 hZ0_2 (by rw [hY0_sum, hZ0_sum])
      ((3 : ℤ) - 2) (by decide) (h3_s2_c2k_pref_check (r := 3) (v0 := my0) (k := k) le_rfl hmy0_ge2 hk2)
      (mb := 3 * ag) (mc := 3) (by clear * - hag2; omega) (by decide)
      rz1 rz2 ry1 ry2 ⟨0, by rw [hY0_len]; clear * - hk2; omega⟩
    rcases hEdge with ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
    have hD_eq : Y0.sum + ((∑ i, rz1 i) + (∑ i, rz2 i)) * (3 * ag) + ((∑ i, ry1 i) + (∑ i, ry2 i)) * 3 = d := by
      rw [hY0_sum, hrz_tot, hry_tot, ← hY_sum, hYs]
      have hmy_t : my0 + 3 * ag * t = my := Nat.sub_add_cancel ht_le_my
      have h3b : (b - (k - 1)) * 3 + (k - 1) * 3 = 3 * b := by
        rw [← add_mul, Nat.sub_add_cancel hk1_le_b, mul_comm]
      have htmul : t * (3 * ag) = 3 * ag * t := mul_comm _ _
      rw [htmul]; clear * - hmy_t h3b; omega
    refine realizable_cast hD_eq ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
    · rw [hfx]
      have hp_e : Y0.length + ∑ i, rz1 i + ∑ i, ry1 i = p := by
        rw [hrz1_sum, hry1_sum, hY0_len]; clear * - hkp; omega
      have hq_e : Y0.length + ∑ i, rz2 i + ∑ i, ry2 i = q := by
        clear * - hp_e hY0_len hrz_tot hry_tot hXc hYc hXY_pq hk2 hk_def ht_le_a hk1_le_b; omega
      have hs_e : Y0.sum - 2 * Y0.length + ((∑ i, rz1 i) + (∑ i, rz2 i)) * (3 * ag - 1) +
          ((∑ i, ry1 i) + (∑ i, ry2 i)) * (3 - 1) = s := by
        have hY0_2k : 2 * Y0.length ≤ Y0.sum := by rw [hY0_len, hY0_sum]; clear * - hmy0_ge2 hk2; omega
        have hm1 : ((∑ i, rz1 i) + (∑ i, rz2 i)) * (3 * ag) =
            ((∑ i, rz1 i) + (∑ i, rz2 i)) * (3 * ag - 1) + ((∑ i, rz1 i) + (∑ i, rz2 i)) := by
          have := Nat.mul_add ((∑ i, rz1 i) + (∑ i, rz2 i)) (3 * ag - 1) 1
          rw [Nat.sub_add_cancel (by clear * - hag2; omega), mul_one] at this; exact this
        have hm2 : ((∑ i, ry1 i) + (∑ i, ry2 i)) * 3 =
            ((∑ i, ry1 i) + (∑ i, ry2 i)) * (3 - 1) + ((∑ i, ry1 i) + (∑ i, ry2 i)) := by clear * -; omega
        clear * - hD_eq hd_eq hp_e hq_e hY0_2k hm1 hm2; omega
      rw [hp_e, hq_e, hs_e]
    · rw [hfy, hrz_tot]
      have hYnew : List.ofFn (fun i : Fin Y0.length => Y0[i.val] + (ry1 i + ry2 i) * 3) =
          mx :: 2 :: List.replicate (k - 2) (3 * ag) := by
        apply List.ext_getElem
        · simp [hY0_len]; clear * - hk2; omega
        · intro i hi1 hi2
          rw [List.getElem_ofFn, hry_eq]
          rcases i with _ | _ | j
          · simp only [Y0, dy, List.getElem_cons_zero, ↓reduceIte]
            have h1 : (mx - (my0 + 1)) / 3 * 3 = mx - (my0 + 1) := by
              rw [mul_comm]; exact Nat.mul_div_cancel' hdiv3_mx
            rw [h1]; clear * - hmy0_le; omega
          · simp [Y0, dy]
          · simp only [Y0, dy, List.getElem_cons_succ, List.getElem_replicate,
              Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
            have hne1 : j + 2 ≠ 1 := by clear * -; omega
            simp only [hne1, ↓reduceIte]
            rw [mul_comm (ag - 1) 3, add_comm, ← mul_add_one, Nat.sub_add_cancel (by clear * - hag2; omega)]
      rw [hYnew, hX_eq]
      change (mx ::ₘ 2 ::ₘ (List.replicate (k - 2) (3 * ag) : Multiset ℕ)) + Multiset.replicate t (3 * ag) = _
      rw [Multiset.coe_replicate, Multiset.cons_add, Multiset.cons_add, ← Multiset.replicate_add]
      congr 3; clear * - ht_le_a hk_def; omega
    · rw [hfz, hry_tot]
      have hZnew : List.ofFn (fun i : Fin Y0.length => Z0[i.val]'(by rw [hZ0_len, ← hY0_len]; exact i.isLt) + (rz1 i + rz2 i) * (3 * ag)) =
          my :: List.replicate (k - 1) 3 := by
        apply List.ext_getElem
        · simp [hY0_len]; clear * - hk2; omega
        · intro i hi1 hi2
          rw [List.getElem_ofFn, hrz_eq]
          rcases i with _ | j
          · simp only [Z0, dz, List.getElem_cons_zero, ↓reduceIte]
            rw [mul_comm t (3 * ag)]; exact Nat.sub_add_cancel ht_le_my
          · simp [Z0, dz]
      rw [hZnew, hY_eq]
      change (my ::ₘ (List.replicate (k - 1) 3 : Multiset ℕ)) + Multiset.replicate (b - (k - 1)) 3 = _
      rw [Multiset.coe_replicate, Multiset.cons_add, ← Multiset.replicate_add,
        Nat.add_sub_cancel' hk1_le_b]
  · push Not at hkp
    have hpt_le_a : p - 1 + t ≤ a := by clear * - hkp ht_le_a hk_def hp4; omega
    set L : List ℕ := List.replicate (p - 1) 3
    have hL_len : L.length = p - 1 := List.length_replicate
    have hk2L : 2 ≤ L.length := by rw [hL_len]; clear * - hp4; omega
    let r1 : Fin L.length → ℕ := fun i => if i.val = 1 then 1 else 0
    let r2 : Fin L.length → ℕ := fun i => if i.val = 0 then 0 else if i.val = 1 then ag - 2 else ag - 1
    have hr1_sum : ∑ i : Fin L.length, r1 i = 1 := by
      let i1 : Fin L.length := ⟨1, by clear * - hk2L; omega⟩
      rw [Finset.sum_eq_single i1]
      · simp [r1, i1]
      · intro j _ hne; simp only [r1]; split_ifs with h
        · exfalso; exact hne (Fin.ext h)
        · rfl
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hr12_sum : (∑ i : Fin L.length, r1 i) + (∑ i : Fin L.length, r2 i) = (p - 2) * (ag - 1) := by
      rw [← Finset.sum_add_distrib]
      let i0 : Fin L.length := ⟨0, by clear * - hk2L; omega⟩
      have hterm : ∀ i : Fin L.length, r1 i + r2 i = if i = i0 then 0 else ag - 1 := fun i => by
        by_cases h0 : i.val = 0
        · have hi0 : i = i0 := Fin.ext h0; simp [r1, r2, hi0, i0]
        · have hne0 : i ≠ i0 := fun h => h0 (congrArg Fin.val h)
          by_cases h1 : i.val = 1
          · simp [r1, r2, h1, hne0]; clear * - hag2; omega
          · simp [r1, r2, h0, h1, hne0]
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul]
      have hfc : (Finset.univ.filter (fun x : Fin L.length => ¬ x = i0)).card = p - 2 := by
        have h1 : Finset.univ.filter (fun x : Fin L.length => ¬ x = i0) = Finset.univ.erase i0 := by
          ext x; simp
        rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, hL_len]; clear * - hp4; omega
      rw [hfc]
    have hb_ge_bd : (p - 2) * ag + 3 ≤ b := by
      have h3b : 3 * ag * (p - 1) + 3 ≤ 3 * b := by
        have hmy_t : my0 + 3 * ag * t = my := Nat.sub_add_cancel ht_le_my
        have hap_t : 3 * ag * (p - 1) + 3 * ag * t ≤ 3 * ag * a := by
          rw [← mul_add]; exact Nat.mul_le_mul_left _ hpt_le_a
        clear * - hsum_eq hmy_t hap_t hmy0_le; omega
      have hb_p : ag * (p - 1) + 1 ≤ b := Nat.le_of_mul_le_mul_left (by
        have h1 : 3 * (ag * (p - 1) + 1) = 3 * ag * (p - 1) + 3 := by ring
        rw [h1]; exact h3b) (by decide)
      have hap_split : ag * (p - 1) = (p - 2) * ag + ag := by
        have : p - 1 = (p - 2) + 1 := by clear * - hp4; omega
        conv_lhs => rw [this, mul_add, mul_one, mul_comm ag (p - 2)]
      clear * - hb_p hap_split hag2; omega
    set b2 : ℕ := b - (p - 1) - (p - 2) * (ag - 1)
    have hp_sum_eq : (p - 1) + (p - 2) * (ag - 1) = (p - 2) * ag + 1 := by
      have : (p - 2) * (ag - 1) + (p - 2) = (p - 2) * ag := by
        rw [← mul_add_one, Nat.sub_add_cancel (by clear * - hag2; omega)]
      clear * - this hp4; omega
    have hb2_eq : b2 + (p - 1) + (p - 2) * (ag - 1) = b := by clear * - hb_ge_bd hp_sum_eq; dsimp only [b2]; omega
    have hb2_ge2 : 2 ≤ b2 := by clear * - hb_ge_bd hp_sum_eq; dsimp only [b2]; omega
    set d2 : ℕ := my + 3 * b2
    set B2 : Multiset ℕ := 2 ::ₘ Multiset.replicate (a + 2 - p) (3 * ag)
    set C2 : Multiset ℕ := my ::ₘ Multiset.replicate b2 3
    set w_att : ℕ := mx - 3
    have hL_sum : L.sum = 3 * (p - 1) := by simp [L]; ring
    have hd2_eq : L.sum + ((∑ i : Fin L.length, r1 i) + (∑ i : Fin L.length, r2 i)) * 3 + d2 = d := by
      rw [hL_sum, hr12_sum, ← hY_sum, hYs]; dsimp only [d2]
      have : 3 * b2 + 3 * (p - 1) + 3 * ((p - 2) * (ag - 1)) = 3 * b := by rw [← mul_add, ← mul_add, hb2_eq]
      clear * - this; omega
    have hC2_sum : C2.sum = d2 := by simp [C2, d2]; ring
    have hB2_sum : (w_att ::ₘ B2).sum = d2 := by
      have h1 : 3 * (p - 1) + ((p - 2) * (ag - 1)) * 3 = 3 + (p - 2) * (3 * ag) := by
        have h2a : (p - 2) * (ag - 1) + (p - 2) = (p - 2) * ag := by
          rw [← mul_add_one, Nat.sub_add_cancel (by clear * - hag2; omega)]
        have h2b : p - 1 = (p - 2) + 1 := by clear * - hp4; omega
        rw [h2b]; linarith only [h2a]
      have h2 : (w_att ::ₘ B2).sum = (mx - 3) + 2 + (a + 2 - p) * (3 * ag) := by simp [w_att, B2]; ring
      have h3 : (a + 2 - p) * (3 * ag) + (p - 2) * (3 * ag) = 3 * ag * a := by
        rw [← add_mul, mul_comm (3 * ag) a]; congr 1; clear * - hpt_le_a hp4; omega
      rw [hL_sum, hr12_sum, ← hX_sum, hXs] at hd2_eq
      clear * - h1 h2 h3 hd2_eq hmx_ge hag2; omega
    have h2_le : B2.card + C2.card ≤ d2 := by
      have hBc : B2.card = 1 + (a + 2 - p) := by simp [B2]; clear * -; omega
      have hCc : C2.card = 1 + b2 := by simp [C2]; clear * -; omega
      have hB3 : 3 * (a + 2 - p) ≤ (w_att ::ₘ B2).sum := by
        simp only [B2, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
        have := Nat.mul_le_mul_left (a + 2 - p) (by clear * - hag2; omega : 3 ≤ 3 * ag)
        clear * - this; omega
      rw [hB2_sum] at hB3; rw [hBc, hCc]; clear * - hB3 hmy3 hb2_ge2; dsimp only [d2] at hB3 ⊢; omega
    have ht2 : HasMultiTree d2 (w_att ::ₘ B2) C2 := by
      refine universal_multiTree ((w_att ::ₘ B2).card + C2.card) rfl Multiset.cons_ne_zero Multiset.cons_ne_zero ?_ ?_
        hB2_sum hC2_sum ?_
      · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hx
        · clear * - hag2 hmx_ge; dsimp only [w_att]; omega
        · rcases Multiset.mem_cons.mp hx with rfl | hx
          · decide
          · rw [Multiset.mem_replicate] at hx; rw [hx.2]; clear * - hag2; omega
      · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hy
        · clear * - hmy3; omega
        · rw [Multiset.mem_replicate] at hy; rw [hy.2]; decide
      · have hg1 : ((w_att ::ₘ B2) + C2).gcd = 1 := by
          refine Nat.dvd_one.mp ?_
          have h2m : 2 ∈ (w_att ::ₘ B2) + C2 := Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
          have h3m : 3 ∈ (w_att ::ₘ B2) + C2 := Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem (Multiset.mem_replicate.mpr ⟨by clear * - hb2_ge2; omega, rfl⟩)))
          have := Nat.dvd_gcd (Multiset.gcd_dvd h2m) (Multiset.gcd_dvd h3m); simpa using this
        rw [hg1, one_mul, Multiset.card_cons w_att B2]; clear * - h2_le; omega
    refine glue_c2k_stars_y_1mt L hk2L (fun x hx => by rw [List.mem_replicate] at hx; rw [hx.2]; decide)
      (by decide) r1 r2 ⟨by simp [r1], by simp [r2]⟩ hd_eq hd2_eq
      (by rw [hr1_sum, hL_len]; clear * - hp4; omega)
      (by have hBc : B2.card = 1 + (a + 2 - p) := by simp [B2]; clear * -; omega
          have hCc : C2.card = 1 + b2 := by simp [C2]; clear * -; omega
          have h1 : 1 ≤ (p - 2) * (ag - 1) := Nat.mul_le_mul (by clear * - hp4; omega : 1 ≤ p - 2) (by clear * - hag2; omega : 1 ≤ ag - 1)
          have hr2_sum : ∑ i : Fin L.length, r2 i = (p - 2) * (ag - 1) - 1 := by clear * - hr1_sum hr12_sum h1; omega
          rw [hr2_sum, hL_len, hBc, hCc]; clear * - hb2_eq hXc hYc hXY_pq hp4 hpt_le_a h1; omega)
      h2_le ?_ ?_ ht2
    · have hL0 : L[0]'(by clear * - hk2L; omega) = 3 := by simp [L]
      have hof : List.ofFn (fun i : Fin L.length => L[i.val] + (r1 i + r2 i) * 3) =
          3 :: List.replicate (p - 2) (3 * ag) := by
        apply List.ext_getElem
        · simp [hL_len]; clear * - hp4; omega
        · intro i hi1 hi2
          rw [List.getElem_ofFn]
          rcases i with _ | j
          · simp [L, r1, r2]
          · simp only [List.getElem_cons_succ, List.getElem_replicate]
            have hLi : L[j + 1]'(by clear * - hi1; simp at hi1; exact hi1) = 3 := by simp [L]
            rw [hLi]
            by_cases hj0 : j = 0
            · subst hj0; simp only [r1, r2]; simp; clear * - hag2; omega
            · have hne1 : j + 1 ≠ 1 := by clear * - hj0; omega
              simp only [r1, r2, Nat.succ_ne_zero, hne1, ↓reduceIte, zero_add]
              rw [mul_comm (ag - 1) 3, add_comm, ← mul_add_one, Nat.sub_add_cancel (by clear * - hag2; omega)]
      rw [hof, hL0]
      have hadd : 3 + w_att = mx := by clear * - hmx_ge hag2; dsimp only [w_att]; omega
      rw [hadd]
      change X = mx ::ₘ (3 ::ₘ (List.replicate (p - 2) (3 * ag) : Multiset ℕ)).erase 3 + B2
      rw [Multiset.erase_cons_head, Multiset.coe_replicate, Multiset.cons_add, hX_eq]
      simp only [B2, Multiset.add_cons]
      congr 1; rw [← Multiset.replicate_add]; congr 2; clear * - hpt_le_a hp4; omega
    · rw [hY_eq, hr12_sum]
      have hL_coe : (L : Multiset ℕ) = Multiset.replicate (p - 1) 3 := Multiset.coe_replicate _ _
      rw [hL_coe]; simp only [C2]
      have h1 : Multiset.replicate (p - 1) 3 + Multiset.replicate ((p - 2) * (ag - 1)) 3 +
          (my ::ₘ Multiset.replicate b2 3) =
          my ::ₘ (Multiset.replicate b2 3 + Multiset.replicate (p - 1) 3 + Multiset.replicate ((p - 2) * (ag - 1)) 3) := by
        simp only [Multiset.add_cons]; congr 1; abel
      rw [h1, ← Multiset.replicate_add, ← Multiset.replicate_add, hb2_eq]

private lemma multiset_replicate_le_of_le {m n a : ℕ} (h : m ≤ n) :
    Multiset.replicate m a ≤ Multiset.replicate n a :=
  Multiset.le_iff_count.mpr fun x => by
    simp only [Multiset.count_replicate]; split_ifs
    · exact h
    · exact le_rfl

/-- General Stratum 2 `Alt-XY` solver: glues `(r * a_g, r * b_g)` with one `1` reserved in `T2`
    (`A_r + B_r = {1}`), resolving both IVT hits and all `r = 3` constant-tail jumps. -/

private lemma h3_s2_alt_xy {d p q s mx my r a_g b_g : ℕ}
    {X Y A B_sc A_f A_r B_f B_r : Multiset ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hr3 : 3 ≤ r) (hr_odd : Odd r) (hmx3 : 3 ≤ mx) (hmy3 : 3 ≤ my)
    (hX_sum : X.sum = d) (hY_sum : Y.sum = d) (hXY_pq : X.card + Y.card = p + q)
    (hX_eq : X = mx ::ₘ 2 ::ₘ A.map (r * ·)) (hY_eq : Y = my ::ₘ B_sc.map (r * ·))
    (hA_card : 2 ≤ A.card) (hB_card : 3 ≤ B_sc.card)
    (hA_pos : ∀ a ∈ A, 1 ≤ a) (hB_pos : ∀ b ∈ B_sc, 1 ≤ b)
    (hA_le_mx : ∀ a ∈ A, r * a ≤ mx) (hB_le_my : ∀ b ∈ B_sc, r * b ≤ my)
    (ha_g : a_g ∈ A) (hA_le_ag : ∀ a ∈ A, a ≤ a_g)
    (hb_g : b_g ∈ B_sc) (hB_le_bg : ∀ b ∈ B_sc, b ≤ b_g)
    (hA_sp : A_f + A_r = A.erase a_g) (hB_sp : B_f + B_r = B_sc.erase b_g)
    (h1_r : A_r + B_r = {1})
    (hU_lo : (if r * b_g = 3 then (1 : ℤ) else -(((r * b_g - 4) / r : ℕ) : ℤ)) ≤
      (maxSum (B_f.sort (· ≤ ·)) ((p - 2) - ((p - 2) - B_f.card)) : ℤ) -
      (minSum (A_f.sort (· ≤ ·)) ((p - 2) - B_f.card) : ℤ))
    (hL_hi : (minSum (B_f.sort (· ≤ ·)) ((p - 2) - min A_f.card (p - 2)) : ℤ) -
      (maxSum (A_f.sort (· ≤ ·)) (min A_f.card (p - 2)) : ℤ) ≤ (a_g : ℤ)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = X ∧ fullCycleType z = Y ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hmap_sum : ∀ S : Multiset ℕ, (S.map (r * ·)).sum = r * S.sum := fun S => by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih, mul_add]
  have hag1 : 1 ≤ a_g := hA_pos a_g ha_g
  have hbg1 : 1 ≤ b_g := hB_pos b_g hb_g
  have hX_alt : X = (r * a_g) ::ₘ mx ::ₘ 2 ::ₘ (A.erase a_g).map (r * ·) := by
    conv_lhs => rw [hX_eq, ← Multiset.cons_erase ha_g, Multiset.map_cons, Multiset.cons_swap 2 (r * a_g), Multiset.cons_swap mx (r * a_g)]
  have hY_alt : Y = (r * b_g) ::ₘ my ::ₘ (B_sc.erase b_g).map (r * ·) := by
    conv_lhs => rw [hY_eq, ← Multiset.cons_erase hb_g, Multiset.map_cons, Multiset.cons_swap my (r * b_g)]
  have hgcd_of_1 : ∀ {A2 B2 : Multiset ℕ}, 1 ∈ A2 + B2 →
      (mx ::ₘ A2.map (r * ·) + (my ::ₘ B2.map (r * ·))).gcd = 1 := by
    intro A2 B2 h1mem
    refine Nat.dvd_one.mp ?_
    set G := (mx ::ₘ A2.map (r * ·) + (my ::ₘ B2.map (r * ·))).gcd
    have hG_mx : G ∣ mx := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
    have hG_my : G ∣ my := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
    have hG_r : G ∣ r := by
      rcases Multiset.mem_add.mp h1mem with h1A | h1B
      · exact Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_map.mpr ⟨1, h1A, mul_one r⟩))))
      · exact Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem (Multiset.mem_map.mpr ⟨1, h1B, mul_one r⟩))))
    have hG_2 : G ∣ 2 := by
      have hXs : X.sum = mx + 2 + r * A.sum := by rw [hX_eq]; simp [hmap_sum]; ring
      have hYs : Y.sum = my + r * B_sc.sum := by rw [hY_eq]; simp [hmap_sum]
      have hsumZ : (mx : ℤ) + 2 + (r : ℤ) * (A.sum : ℤ) = (my : ℤ) + (r : ℤ) * (B_sc.sum : ℤ) := by
        exact_mod_cast (show mx + 2 + r * A.sum = my + r * B_sc.sum by rw [← hXs, ← hYs, hX_sum, hY_sum])
      have h2eq : ((2 : ℕ) : ℤ) = (r : ℤ) * ((B_sc.sum : ℤ) - (A.sum : ℤ)) + (my : ℤ) - (mx : ℤ) := by
        change (2 : ℤ) = _; linarith only [hsumZ]
      have h2dvd : (G : ℤ) ∣ ((2 : ℕ) : ℤ) := by
        rw [h2eq]
        exact dvd_sub (dvd_add (dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr hG_r) _) (Int.ofNat_dvd.mpr hG_my))
          (Int.ofNat_dvd.mpr hG_mx)
      exact Int.ofNat_dvd.mp h2dvd
    have hcop_2r : Nat.gcd 2 r = 1 := by rcases hr_odd with ⟨m, rfl⟩; simp [Nat.gcd_comm]
    rw [← hcop_2r]; exact Nat.dvd_gcd hG_2 hG_r
  set L_alt : ℤ := if r * b_g = 3 then 1 else -(((r * b_g - 4) / r : ℕ) : ℤ) with hL_def
  set La := A_f.sort (· ≤ ·) with hLa_def
  set Lb := B_f.sort (· ≤ ·) with hLb_def
  have hLa_len : La.length = A_f.card := Multiset.length_sort _
  have hLb_len : Lb.length = B_f.card := Multiset.length_sort _
  have hLa_pw : La.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hLb_pw : Lb.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hLa_coe : (La : Multiset ℕ) = A_f := Multiset.sort_eq _ _
  have hLb_coe : (Lb : Multiset ℕ) = B_f := Multiset.sort_eq _ _
  have hAf_le : ∀ a ∈ La, 1 ≤ a ∧ a ≤ a_g := fun a ha => by
    have ha' : a ∈ A_f := (Multiset.mem_sort _).mp ha
    have haA : a ∈ A := Multiset.mem_of_mem_erase (by rw [← hA_sp]; exact Multiset.mem_add.mpr (Or.inl ha'))
    exact ⟨hA_pos a haA, hA_le_ag a haA⟩
  have hBf_le : ∀ b ∈ Lb, 1 ≤ b ∧ b ≤ b_g := fun b hb => by
    have hb' : b ∈ B_f := (Multiset.mem_sort _).mp hb
    have hbB : b ∈ B_sc := Multiset.mem_of_mem_erase (by rw [← hB_sp]; exact Multiset.mem_add.mpr (Or.inl hb'))
    exact ⟨hB_pos b hbB, hB_le_bg b hbB⟩
  have hGb : maxGapOk (a_g - 1) La :=
    maxGapOk_of_bounds (fun x hx => (hAf_le x hx).1) (fun x hx => (hAf_le x hx).2)
  have hGc : maxGapOk (b_g - 1) Lb :=
    maxGapOk_of_bounds (fun y hy => (hBf_le y hy).1) (fun y hy => (hBf_le y hy).2)
  have hL_le_1 : L_alt ≤ 1 := by
    dsimp only [L_alt]; split_ifs
    · exact le_rfl
    · exact le_trans (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg _)) (by decide)
  have hAB : L_alt ≤ (a_g : ℤ) := by clear * - hL_le_1 hag1; omega
  have hL_bg_bd : (b_g : ℤ) - 2 ≤ -L_alt := by
    dsimp only [L_alt]; split_ifs with h3
    · have hbg_eq1 : b_g = 1 := by
        have hmul := Nat.mul_le_mul hr3 hbg1
        by_contra hne; have h2 : 2 ≤ b_g := by clear * - hbg1 hne; omega
        have h6 := Nat.mul_le_mul hr3 h2; clear * - h3 h6; omega
      rw [hbg_eq1]; clear * -; omega
    · have h4 : 4 ≤ r * b_g := by
        have := Nat.mul_le_mul hr3 hbg1; clear * - h3 this; omega
      by_cases hbg2 : 2 ≤ b_g
      · have h1 : r * (b_g - 2) ≤ r * b_g - 4 := by
          have h2 : r * (b_g - 2) + 2 * r = r * b_g := by
            have : (b_g - 2) + 2 = b_g := by clear * - hbg2; omega
            calc r * (b_g - 2) + 2 * r = r * ((b_g - 2) + 2) := by ring
              _ = r * b_g := by rw [this]
          clear * - h2 hr3; omega
        have h2 : b_g - 2 ≤ (r * b_g - 4) / r := by
          have := Nat.div_le_div_right (c := r) h1
          rwa [Nat.mul_div_cancel_left _ (by clear * - hr3; omega)] at this
        have h2Z : ((b_g - 2 : ℕ) : ℤ) ≤ (((r * b_g - 4) / r : ℕ) : ℤ) := by exact_mod_cast h2
        clear * - h2Z hbg2; omega
      · have hbg_eq1 : b_g = 1 := by clear * - hbg1 hbg2; omega
        have h0 : (0 : ℤ) ≤ (((r * 1 - 4) / r : ℕ) : ℤ) := Nat.cast_nonneg _
        rw [hbg_eq1]; simp only [Nat.cast_one, neg_neg]; linarith only [h0]
  have hGb_le : ((a_g - 1 : ℕ) : ℤ) ≤ (a_g : ℤ) - L_alt + 1 := by clear * - hL_le_1 hag1; omega
  have hGc_le : ((b_g - 1 : ℕ) : ℤ) ≤ (a_g : ℤ) - L_alt + 1 := by clear * - hL_bg_bd hag1 hbg1; omega
  have hAB_f_card : A_f.card + B_f.card = A.card + B_sc.card - 3 := by
    have hcA : A_f.card + A_r.card = A.card - 1 := by
      rw [← Multiset.card_add, hA_sp, Multiset.card_erase_of_mem ha_g, Nat.pred_eq_sub_one]
    have hcB : B_f.card + B_r.card = B_sc.card - 1 := by
      rw [← Multiset.card_add, hB_sp, Multiset.card_erase_of_mem hb_g, Nat.pred_eq_sub_one]
    have hcR : A_r.card + B_r.card = 1 := by rw [← Multiset.card_add, h1_r]; simp
    clear * - hcA hcB hcR hA_card hB_card; omega
  have hf_le : p - 2 ≤ La.length + Lb.length := by
    have hXc : X.card = A.card + 2 := by rw [hX_eq]; simp
    have hYc : Y.card = B_sc.card + 1 := by rw [hY_eq]; simp
    rw [hLa_len, hLb_len, hAB_f_card]; clear * - hXc hYc hXY_pq hpq hp4; omega
  have hL_to_r : ∀ D : ℤ, L_alt ≤ D → (4 : ℤ) - (r : ℤ) * (b_g : ℤ) ≤ (r : ℤ) * D := by
    intro D hLD
    dsimp only [L_alt] at hLD; split_ifs at hLD with h3
    · have h3Z : (r : ℤ) * (b_g : ℤ) = 3 := by exact_mod_cast h3
      nlinarith only [hLD, h3Z, hr3]
    · have h4 : 4 ≤ r * b_g := by have := Nat.mul_le_mul hr3 hbg1; clear * - h3 this; omega
      have hmul : r * ((r * b_g - 4) / r) ≤ r * b_g - 4 := Nat.mul_div_le _ _
      have hmulZ : (r : ℤ) * (((r * b_g - 4) / r : ℕ) : ℤ) ≤ (r : ℤ) * (b_g : ℤ) - 4 := by
        have h1 : ((r * ((r * b_g - 4) / r) : ℕ) : ℤ) ≤ ((r * b_g - 4 : ℕ) : ℤ) := by exact_mod_cast hmul
        rw [Nat.cast_mul] at h1
        have h2 : ((r * b_g - 4 : ℕ) : ℤ) = (r : ℤ) * (b_g : ℤ) - 4 := by
          have h2' : ((r * b_g - 4 + 4 : ℕ) : ℤ) = ((r * b_g : ℕ) : ℤ) := by rw [Nat.sub_add_cancel h4]
          rw [Nat.cast_add, Nat.cast_mul] at h2'; clear * - h2'; omega
        linarith only [h1, h2]
      nlinarith only [hLD, hmulZ, hr3]
  rcases exists_max_ivt_or_jump La Lb hLa_pw hLb_pw hGb hGc (dres := 0) hAB hGb_le hGc_le hf_le
      (by simpa [hLb_len] using hU_lo) (by simpa [hLa_len] using hL_hi) with
    ⟨A1, A2f, B1, B2f, hA12, hB12, hcard1, hlo, hhi⟩ | ⟨k0, hk0_lo, hk0_lt, hLk0, hUk1⟩
  · rw [hLa_coe] at hA12; rw [hLb_coe] at hB12
    have hA_sp2 : A1 + (A2f + A_r) = A.erase a_g := by rw [← add_assoc, hA12, hA_sp]
    have hB_sp2 : B1 + (B2f + B_r) = B_sc.erase b_g := by rw [← add_assoc, hB12, hB_sp]
    have h1_in2 : 1 ∈ (A2f + A_r) + (B2f + B_r) := by
      have : A_r + B_r ≤ (A2f + A_r) + (B2f + B_r) := by
        have heq : (A2f + A_r) + (B2f + B_r) = (A_r + B_r) + (A2f + B2f) := by abel
        rw [heq]; exact Multiset.le_add_right _ _
      exact Multiset.mem_of_le this (by rw [h1_r]; exact Multiset.mem_singleton_self 1)
    refine h3_s2_alt_driver hd_eq hp4 hr3 hmx3 hmy3 hag1 hbg1 hX_sum hY_sum hXY_pq hX_alt hY_alt
      hA_sp2 hB_sp2 (fun a ha => hA_pos a (Multiset.mem_of_mem_erase ha))
      (fun b hb => hB_pos b (Multiset.mem_of_mem_erase hb)) hcard1
      (hL_to_r _ (by simpa using hlo))
      (by have hhi' : (B1.sum : ℤ) - (A1.sum : ℤ) ≤ (a_g : ℤ) := by simpa using hhi
          nlinarith only [hhi', hr3])
      (hgcd_of_1 h1_in2)
  · simp only [zero_add] at hLk0 hUk1
    have hk0_lt_A : k0 < La.length := lt_of_lt_of_le hk0_lt (min_le_left _ _)
    have hk0_lt_f : k0 < p - 2 := lt_of_lt_of_le hk0_lt (min_le_right _ _)
    have hLa_pos : 0 < La.length := by clear * - hk0_lt_A; omega
    have hLb_pos : 0 < Lb.length := by clear * - hk0_lo hk0_lt_f; omega
    have hm_lt_B : p - 2 - (k0 + 1) < Lb.length := by clear * - hk0_lo hk0_lt_f; omega
    have hstepA : minSum La (k0 + 1) ≤ La[0]'hLa_pos + maxSum La k0 :=
      minSum_succ_le_head_add_maxSum hLa_pw hk0_lt_A
    have hstepB0 := minSum_succ_le_head_add_maxSum hLb_pw hm_lt_B
    have hsub_eq : p - 2 - (k0 + 1) + 1 = p - 2 - k0 := by clear * - hk0_lt_f; omega
    rw [hsub_eq] at hstepB0
    have hstepB : minSum Lb (p - 2 - k0) ≤ Lb[0]'hLb_pos + maxSum Lb (p - 2 - (k0 + 1)) := hstepB0
    have hLa0_le : La[0]'hLa_pos ≤ a_g := (hAf_le _ (List.getElem_mem _)).2
    have hLb0_le : Lb[0]'hLb_pos ≤ b_g := (hBf_le _ (List.getElem_mem _)).2
    have hgap : (a_g : ℤ) + 2 - L_alt ≤ (La[0]'hLa_pos : ℤ) + (Lb[0]'hLb_pos : ℤ) := by
      clear * - hLk0 hUk1 hstepA hstepB; omega
    have hL_eq : -L_alt = (b_g : ℤ) - 2 := by clear * - hgap hLa0_le hLb0_le hL_bg_bd; omega
    have hLa0_eq : La[0]'hLa_pos = a_g := by clear * - hgap hLa0_le hLb0_le hL_eq; omega
    have hLb0_eq : Lb[0]'hLb_pos = b_g := by clear * - hgap hLa0_le hLb0_le hL_eq; omega
    have hr_eq3 : r = 3 := by
      by_contra hne3
      have hr5 : 5 ≤ r := by rcases hr_odd with ⟨m, rfl⟩; clear * - hr3 hne3; omega
      dsimp only [L_alt] at hL_eq; split_ifs at hL_eq with h3
      · have := Nat.mul_le_mul hr5 hbg1; clear * - h3 this; omega
      · have h1 : r * (b_g - 1) ≤ r * b_g - 4 := by
          have h2 : r * (b_g - 1) + r = r * b_g := by rw [← mul_add_one, Nat.sub_add_cancel hbg1]
          clear * - h2 hr5; omega
        have h2 : b_g - 1 ≤ (r * b_g - 4) / r := by
          have := Nat.div_le_div_right (c := r) h1
          rwa [Nat.mul_div_cancel_left _ (by clear * - hr5; omega)] at this
        have h2Z : ((b_g - 1 : ℕ) : ℤ) ≤ (((r * b_g - 4) / r : ℕ) : ℤ) := by exact_mod_cast h2
        clear * - h2Z hL_eq hbg1; omega
    have hAf_const : ∀ a ∈ A_f, a = a_g := fun a ha => by
      have haL : a ∈ La := (Multiset.mem_sort _).mpr ha
      have hge : La[0]'hLa_pos ≤ a := by
        rcases List.getElem_of_mem haL with ⟨i, hi, rfl⟩
        rcases Nat.eq_zero_or_pos i with rfl | hip
        · exact le_rfl
        · exact (List.pairwise_iff_getElem.mp hLa_pw) 0 i hLa_pos hi hip
      exact le_antisymm (hAf_le a haL).2 (hLa0_eq ▸ hge)
    have hBf_const : ∀ b ∈ B_f, b = b_g := fun b hb => by
      have hbL : b ∈ Lb := (Multiset.mem_sort _).mpr hb
      have hge : Lb[0]'hLb_pos ≤ b := by
        rcases List.getElem_of_mem hbL with ⟨i, hi, rfl⟩
        rcases Nat.eq_zero_or_pos i with rfl | hip
        · exact le_rfl
        · exact (List.pairwise_iff_getElem.mp hLb_pw) 0 i hLb_pos hi hip
      exact le_antisymm (hBf_le b hbL).2 (hLb0_eq ▸ hge)
    have hAf_rep : A_f = Multiset.replicate A_f.card a_g :=
      Multiset.eq_replicate.mpr ⟨rfl, hAf_const⟩
    have hBf_rep : B_f = Multiset.replicate B_f.card b_g :=
      Multiset.eq_replicate.mpr ⟨rfl, hBf_const⟩
    have hminA_k0 : maxSum La k0 = k0 * a_g := by
      have h1 := list_split_take_drop La (La.length - k0) (by clear * - hk0_lt_A; omega)
      have htake : ∀ x ∈ La.drop (La.length - k0), x = a_g := fun x hx =>
        hAf_const x ((Multiset.mem_sort _).mp (List.mem_of_mem_drop hx))
      have hlen : (La.drop (La.length - k0)).length = k0 := by simp; clear * - hk0_lt_A; omega
      have hsum_c : ∀ (L : List ℕ), (∀ x ∈ L, x = a_g) → L.sum = L.length * a_g := fun L hL => by
        induction L with
        | nil => simp
        | cons x t ih => simp [hL x (by simp), ih (fun z hz => hL z (by simp [hz])), add_mul]; ring
      simpa [maxSum, hlen] using hsum_c _ htake
    have hminB_k0 : minSum Lb (p - 2 - k0) = (p - 2 - k0) * b_g := by
      have htake : ∀ y ∈ Lb.take (p - 2 - k0), y = b_g := fun y hy =>
        hBf_const y ((Multiset.mem_sort _).mp (List.mem_of_mem_take hy))
      have hlen : (Lb.take (p - 2 - k0)).length = p - 2 - k0 := by simp; clear * - hk0_lo hk0_lt_f; omega
      have hsum_c : ∀ (L : List ℕ), (∀ y ∈ L, y = b_g) → L.sum = L.length * b_g := fun L hL => by
        induction L with
        | nil => simp
        | cons y t ih => simp [hL y (by simp), ih (fun z hz => hL z (by simp [hz])), add_mul]; ring
      simpa [minSum, hlen] using hsum_c _ htake
    have hLk0_eq : ((p - 2 - k0 : ℕ) : ℤ) * (b_g : ℤ) - (k0 : ℤ) * (a_g : ℤ) = (a_g : ℤ) + 1 := by
      have h1 : (maxSum La k0 : ℤ) = (k0 : ℤ) * (a_g : ℤ) := by exact_mod_cast hminA_k0
      have h2 : (minSum Lb (p - 2 - k0) : ℤ) = ((p - 2 - k0 : ℕ) : ℤ) * (b_g : ℤ) := by exact_mod_cast hminB_k0
      have h3 : (minSum La (k0 + 1) : ℤ) ≤ (a_g : ℤ) + (k0 : ℤ) * (a_g : ℤ) := by
        rw [← h1, ← hLa0_eq]; exact_mod_cast hstepA
      have h4 : ((p - 2 - k0 : ℕ) : ℤ) * (b_g : ℤ) ≤ (b_g : ℤ) + (maxSum Lb (p - 2 - (k0 + 1)) : ℤ) := by
        rw [← h2, ← hLb0_eq]; exact_mod_cast hstepB
      clear * - hLk0 hUk1 h1 h2 h3 h4 hL_eq; omega
    subst hr_eq3
    by_cases hag2 : 2 ≤ a_g
    · by_cases hbg2 : 2 ≤ b_g
      · -- `2 ≤ a_g ∧ 2 ≤ b_g`: close via `h3_s2_m1_2inX2_driver` with `A1' = a_g^{k0+1}`, `B1' = b_g^{p-2-k0}`!
        set A1' := Multiset.replicate (k0 + 1) a_g
        set B1' := Multiset.replicate (p - 2 - k0) b_g
        have hA1'_le : A1' ≤ A := by
          have hle1 : A1' ≤ A_f := by
            rw [hAf_rep]; exact multiset_replicate_le_of_le (by rw [← hLa_len]; clear * - hk0_lt_A; omega)
          have hle2 : A_f ≤ A.erase a_g := by rw [← hA_sp]; exact Multiset.le_add_right _ _
          exact le_trans (le_trans hle1 hle2) (Multiset.erase_le _ _)
        have hB1'_le : B1' ≤ B_sc := by
          have hle1 : B1' ≤ B_f := by
            rw [hBf_rep]; exact multiset_replicate_le_of_le (by rw [← hLb_len]; clear * - hk0_lo hk0_lt_f; omega)
          have hle2 : B_f ≤ B_sc.erase b_g := by rw [← hB_sp]; exact Multiset.le_add_right _ _
          exact le_trans (le_trans hle1 hle2) (Multiset.erase_le _ _)
        obtain ⟨A2', hA_sp'⟩ := Multiset.le_iff_exists_add.mp hA1'_le
        obtain ⟨B2', hB_sp'⟩ := Multiset.le_iff_exists_add.mp hB1'_le
        have hdiff1 : (B1'.sum : ℤ) - (A1'.sum : ℤ) = 1 := by
          have hAs : (A1'.sum : ℤ) = ((k0 : ℤ) + 1) * (a_g : ℤ) := by
            simp only [A1', Multiset.sum_replicate, smul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          have hBs : (B1'.sum : ℤ) = ((p - 2 - k0 : ℕ) : ℤ) * (b_g : ℤ) := by
            simp only [B1', Multiset.sum_replicate, smul_eq_mul, Nat.cast_mul]
          rw [hAs, hBs]; linarith only [hLk0_eq]
        have hmx6 : 6 ≤ mx := by have := hA_le_mx a_g ha_g; clear * - this hag2; omega
        have hmy6 : 6 ≤ my := by have := hB_le_my b_g hb_g; clear * - this hbg2; omega
        refine h3_s2_m1_2inX2_driver hd_eq hp4 le_rfl hmx3 hmy3 hX_sum hY_sum hXY_pq hX_eq hY_eq
          hA_sp'.symm hB_sp'.symm hA_pos hB_pos
          (by simp only [A1', B1', Multiset.card_replicate]; clear * - hk0_lt_f hp4; omega)
          (by rw [hdiff1]; clear * - hmy6; omega)
          (by rw [hdiff1]; clear * - hmx6; omega)
          (by rw [hdiff1]; decide)
          (by rw [hdiff1]; intro h
              have hXs : X.sum = mx + 2 + 3 * A.sum := by rw [hX_eq]; simp [hmap_sum]; ring
              have hYs : Y.sum = my + 3 * B_sc.sum := by rw [hY_eq]; simp [hmap_sum]
              have hsumZ : (mx : ℤ) + 2 + 3 * (A.sum : ℤ) = (my : ℤ) + 3 * (B_sc.sum : ℤ) := by
                exact_mod_cast (show mx + 2 + 3 * A.sum = my + 3 * B_sc.sum by rw [← hXs, ← hYs, hX_sum, hY_sum])
              have h' : (3 : ℤ) = (mx : ℤ) - (my : ℤ) := by simpa using h
              have hdiv3 : ((3 : ℕ) : ℤ) ∣ ((2 : ℕ) : ℤ) := ⟨(B_sc.sum : ℤ) - (A.sum : ℤ) - 1, by
                change (2 : ℤ) = (3 : ℤ) * _; linarith only [hsumZ, h']⟩
              have hle := Nat.le_of_dvd (by decide) (Int.ofNat_dvd.mp hdiv3); exact absurd hle (by decide)) ?_
        intro d1 w1 v1 hw1 hv1 hne1 hsumB hsumC
        have hA1'_ne : A1' ≠ 0 := Multiset.card_pos.mp (by simp [A1'])
        have hB1'_ne : B1' ≠ 0 := Multiset.card_pos.mp (by
          simp only [B1', Multiset.card_replicate]; clear * - hk0_lt_f; omega)
        refine edgeAt_of_r_scaled (by decide) hw1 hv1 hne1 hA1'_ne hB1'_ne
          (fun a ha => by rw [Multiset.mem_replicate] at ha; rw [ha.2]; clear * - hag2; omega)
          (fun b hb => by rw [Multiset.mem_replicate] at hb; rw [hb.2]; clear * - hbg2; omega)
          hsumB hsumC ?_
        intro g _ hgdiff _
        rw [hdiff1] at hgdiff
        have hg1 : g = 1 := Nat.dvd_one.mp (by simpa using hgdiff)
        rw [hg1, mul_one]
        have hge2 : ∀ z ∈ A1' + B1', 2 ≤ z := fun z hz => by
          rcases Multiset.mem_add.mp hz with ha | hb
          · rw [Multiset.mem_replicate] at ha; rw [ha.2]; exact hag2
          · rw [Multiset.mem_replicate] at hb; rw [hb.2]; exact hbg2
        have hsum_ge := multiset_sum_ge_mul_card_comm hge2
        rw [Multiset.card_add, Multiset.sum_add] at hsum_ge; clear * - hsum_ge; omega
      · -- `2 ≤ a_g ∧ b_g = 1`: swap `1 ∈ A_r` into `A1` at `k0+1`, or call `h3_s2_r3_J2`!
        have hbg_eq1 : b_g = 1 := by clear * - hbg1 hbg2; omega
        have hB_all1 : B_sc = Multiset.replicate B_sc.card 1 :=
          Multiset.eq_replicate.mpr ⟨rfl, fun b hb => le_antisymm (hbg_eq1 ▸ hB_le_bg b hb) (hB_pos b hb)⟩
        by_cases hAr0 : A_r = 0
        · have hA_all : A = Multiset.replicate A.card a_g := by
            have h1 : A = a_g ::ₘ A_f := by rw [← Multiset.cons_erase ha_g, ← hA_sp, hAr0, add_zero]
            refine Multiset.eq_replicate.mpr ⟨rfl, fun a ha => ?_⟩
            rw [h1] at ha; rcases Multiset.mem_cons.mp ha with rfl | ha'
            · rfl
            · exact hAf_const a ha'
          refine h3_s2_r3_J2 hd_eq hp4 hpq hag2 (hA_le_mx a_g ha_g) hmy3 hA_card hB_card
            hX_sum hY_sum hXY_pq ?_ ?_
          · conv_lhs => rw [hX_eq, hA_all, Multiset.map_replicate]
          · conv_lhs => rw [hY_eq, hB_all1, Multiset.map_replicate, mul_one]
        · have hAr_eq : A_r = {1} := by
            have h1 : A_r ≤ {1} := by rw [← h1_r]; exact Multiset.le_add_right _ _
            rcases Multiset.le_singleton.mp h1 with h0 | h1'
            · exact absurd h0 hAr0
            · exact h1'
          have hBr_eq : B_r = 0 := by
            rw [hAr_eq] at h1_r
            have := congrArg Multiset.card h1_r; simpa using this
          set A1' : Multiset ℕ := 1 ::ₘ Multiset.replicate k0 a_g
          set B1' : Multiset ℕ := Multiset.replicate (p - 2 - (k0 + 1)) 1
          have hA1'_le : A1' ≤ A.erase a_g := by
            rw [← hA_sp, hAf_rep, hAr_eq]
            have h1 : Multiset.replicate k0 a_g ≤ Multiset.replicate A_f.card a_g :=
              multiset_replicate_le_of_le (by rw [← hLa_len]; clear * - hk0_lt_A; omega)
            have h2 : A1' = Multiset.replicate k0 a_g + {1} := by rw [add_comm, Multiset.singleton_add]
            rw [h2]; exact add_le_add h1 le_rfl
          have hB1'_le : B1' ≤ B_sc.erase b_g := by
            rw [← hB_sp, hBf_rep, hBr_eq, add_zero, hbg_eq1]
            exact multiset_replicate_le_of_le (by rw [← hLb_len]; clear * - hm_lt_B; omega)
          obtain ⟨A2', hA_sp'⟩ := Multiset.le_iff_exists_add.mp hA1'_le
          obtain ⟨B2', hB_sp'⟩ := Multiset.le_iff_exists_add.mp hB1'_le
          have h1_in_B2' : 1 ∈ B2' := by
            have hB2_card : 1 ≤ B2'.card := by
              have hc : B1'.card + B2'.card = B_f.card := by
                rw [← Multiset.card_add, ← hB_sp', ← hB_sp, hBr_eq, add_zero]
              simp only [B1', Multiset.card_replicate] at hc
              rw [← hLb_len] at hc; clear * - hc hm_lt_B; omega
            rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hB2_card) with ⟨b, hb⟩
            have hbB : b ∈ B_sc := Multiset.mem_of_mem_erase (by rw [hB_sp']; exact Multiset.mem_add.mpr (Or.inr hb))
            have hb1 : b = 1 := le_antisymm (hbg_eq1 ▸ hB_le_bg b hbB) (hB_pos b hbB)
            rwa [hb1] at hb
          have hdiff' : (B1'.sum : ℤ) - (A1'.sum : ℤ) = (a_g : ℤ) - 1 := by
            have hAs : (A1'.sum : ℤ) = 1 + (k0 : ℤ) * (a_g : ℤ) := by
              simp only [A1', Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, Nat.cast_add, Nat.cast_one, Nat.cast_mul]
            have hBs : (B1'.sum : ℤ) = ((p - 2 - (k0 + 1) : ℕ) : ℤ) := by
              simp only [B1', Multiset.sum_replicate, smul_eq_mul, mul_one]
            rw [hbg_eq1, Nat.cast_one, mul_one] at hLk0_eq
            have hsubZ : ((p - 2 - (k0 + 1) : ℕ) : ℤ) + 1 = ((p - 2 - k0 : ℕ) : ℤ) := by
              clear * - hk0_lt_f; omega
            linarith only [hAs, hBs, hLk0_eq, hsubZ]
          refine h3_s2_alt_driver hd_eq hp4 le_rfl hmx3 hmy3 hag1 hbg1 hX_sum hY_sum hXY_pq hX_alt hY_alt
            hA_sp'.symm hB_sp'.symm (fun a ha => hA_pos a (Multiset.mem_of_mem_erase ha))
            (fun b hb => hB_pos b (Multiset.mem_of_mem_erase hb))
            (by simp only [A1', B1', Multiset.card_cons, Multiset.card_replicate]; clear * - hk0_lt_f; omega)
            (by rw [hdiff', hbg_eq1]; clear * - hag2; omega)
            (by rw [hdiff']; clear * - hag2; omega)
            (hgcd_of_1 (Multiset.mem_add.mpr (Or.inr h1_in_B2')))
    · -- `a_g = 1`: either `b_g = 1` (`h3_s2_all_r`), or `2 ≤ b_g` (`swap` or `h3_s2_r3_J1`)!
      have hag_eq1 : a_g = 1 := by clear * - hag1 hag2; omega
      have hA_all1 : A = Multiset.replicate A.card 1 :=
        Multiset.eq_replicate.mpr ⟨rfl, fun a ha => le_antisymm (hag_eq1 ▸ hA_le_ag a ha) (hA_pos a ha)⟩
      by_cases hbg2 : 2 ≤ b_g
      · by_cases hBr0 : B_r = 0
        · have hB_all : B_sc = Multiset.replicate B_sc.card b_g := by
            have h1 : B_sc = b_g ::ₘ B_f := by rw [← Multiset.cons_erase hb_g, ← hB_sp, hBr0, add_zero]
            refine Multiset.eq_replicate.mpr ⟨rfl, fun b hb => ?_⟩
            rw [h1] at hb; rcases Multiset.mem_cons.mp hb with rfl | hb'
            · rfl
            · exact hBf_const b hb'
          refine h3_s2_r3_J1 hd_eq hp4 hpq hmx3 hbg2 (hB_le_my b_g hb_g) hA_card hB_card
            hX_sum hY_sum hXY_pq ?_ ?_
          · conv_lhs => rw [hX_eq, hA_all1, Multiset.map_replicate, mul_one]
          · conv_lhs => rw [hY_eq, hB_all, Multiset.map_replicate]
        · have hBr_eq : B_r = {1} := by
            have h1 : B_r ≤ {1} := by rw [← h1_r]; exact Multiset.le_add_left _ _
            rcases Multiset.le_singleton.mp h1 with h0 | h1'
            · exact absurd h0 hBr0
            · exact h1'
          have hAr_eq : A_r = 0 := by
            rw [hBr_eq] at h1_r
            have := congrArg Multiset.card h1_r; simpa using this
          set A1' : Multiset ℕ := Multiset.replicate k0 1
          set B1' : Multiset ℕ := 1 ::ₘ Multiset.replicate (p - 2 - k0 - 1) b_g
          have hA1'_le : A1' ≤ A.erase a_g := by
            rw [← hA_sp, hAf_rep, hAr_eq, add_zero, hag_eq1]
            exact multiset_replicate_le_of_le (by rw [← hLa_len]; clear * - hk0_lt_A; omega)
          have hB1'_le : B1' ≤ B_sc.erase b_g := by
            rw [← hB_sp, hBf_rep, hBr_eq]
            have h1 : Multiset.replicate (p - 2 - k0 - 1) b_g ≤ Multiset.replicate B_f.card b_g :=
              multiset_replicate_le_of_le (by rw [← hLb_len]; clear * - hk0_lo hk0_lt_f; omega)
            have h2 : B1' = Multiset.replicate (p - 2 - k0 - 1) b_g + {1} := by rw [add_comm, Multiset.singleton_add]
            rw [h2]; exact add_le_add h1 le_rfl
          obtain ⟨A2', hA_sp'⟩ := Multiset.le_iff_exists_add.mp hA1'_le
          obtain ⟨B2', hB_sp'⟩ := Multiset.le_iff_exists_add.mp hB1'_le
          have h1_in_A2' : 1 ∈ A2' := by
            have hA2_card : 1 ≤ A2'.card := by
              have hc : A1'.card + A2'.card = A_f.card := by
                rw [← Multiset.card_add, ← hA_sp', ← hA_sp, hAr_eq, add_zero]
              simp only [A1', Multiset.card_replicate] at hc
              rw [← hLa_len] at hc; clear * - hc hk0_lt_A; omega
            rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hA2_card) with ⟨a, ha⟩
            have haA : a ∈ A := Multiset.mem_of_mem_erase (by rw [hA_sp']; exact Multiset.mem_add.mpr (Or.inr ha))
            have ha1 : a = 1 := le_antisymm (hag_eq1 ▸ hA_le_ag a haA) (hA_pos a haA)
            rwa [ha1] at ha
          have hdiff' : (B1'.sum : ℤ) - (A1'.sum : ℤ) = 3 - (b_g : ℤ) := by
            have hAs : (A1'.sum : ℤ) = (k0 : ℤ) := by
              simp only [A1', Multiset.sum_replicate, smul_eq_mul, mul_one]
            have hBs : (B1'.sum : ℤ) = 1 + ((p - 2 - k0 - 1 : ℕ) : ℤ) * (b_g : ℤ) := by
              simp only [B1', Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, Nat.cast_add, Nat.cast_one, Nat.cast_mul]
            rw [hag_eq1, Nat.cast_one, mul_one] at hLk0_eq
            have hsubZ : ((p - 2 - k0 - 1 : ℕ) : ℤ) + 1 = ((p - 2 - k0 : ℕ) : ℤ) := by
              clear * - hk0_lt_f; omega
            have hmulZ : ((p - 2 - k0 - 1 : ℕ) : ℤ) * (b_g : ℤ) + (b_g : ℤ) =
                ((p - 2 - k0 : ℕ) : ℤ) * (b_g : ℤ) := by
              have := congrArg (· * (b_g : ℤ)) hsubZ; linarith only [this]
            linarith only [hAs, hBs, hLk0_eq, hmulZ]
          refine h3_s2_alt_driver hd_eq hp4 le_rfl hmx3 hmy3 hag1 hbg1 hX_sum hY_sum hXY_pq hX_alt hY_alt
            hA_sp'.symm hB_sp'.symm (fun a ha => hA_pos a (Multiset.mem_of_mem_erase ha))
            (fun b hb => hB_pos b (Multiset.mem_of_mem_erase hb))
            (by simp only [A1', B1', Multiset.card_cons, Multiset.card_replicate]; clear * - hk0_lt_f; omega)
            (by rw [hdiff']; clear * - hbg2; omega)
            (by rw [hdiff', hag_eq1]; clear * - hbg2; omega)
            (hgcd_of_1 (Multiset.mem_add.mpr (Or.inl h1_in_A2')))
      · have hbg_eq1 : b_g = 1 := by clear * - hbg1 hbg2; omega
        have hB_all1 : B_sc = Multiset.replicate B_sc.card 1 :=
          Multiset.eq_replicate.mpr ⟨rfl, fun b hb => le_antisymm (hbg_eq1 ▸ hB_le_bg b hb) (hB_pos b hb)⟩
        refine h3_s2_all_r hd_eq hp4 hpq le_rfl hr_odd hmx3 hmy3 hA_card hB_card
          hX_sum hY_sum hXY_pq ?_ ?_
        · conv_lhs => rw [hX_eq, hA_all1, Multiset.map_replicate, mul_one]
        · conv_lhs => rw [hY_eq, hB_all1, Multiset.map_replicate, mul_one]

/-- Stratum 2 case `n1 ≥ p`: closes via `star_x0`, `star_y0`, `Alt-XY(A_r={1})`, `Alt-XY(B_r={1})`,
    and the two exact `r = 3` `c2k_pref` rigidity corners. -/

private lemma proof_H3_H2 :
    sub_H3_H2 := by
  intro d p q s mx my r X Y A B_sc hd_eq hp4 hpq hr3 hr_odd hmx3 hmy3
    hX_sum hY_sum hXY_pq hX_eq hY_eq hA_card hB_card hA_pos hB_pos hA_le hB_le hcase
  have hA_ne : A ≠ 0 := Multiset.card_pos.mp (by clear * - hA_card; omega)
  have hB_ne : B_sc ≠ 0 := Multiset.card_pos.mp (by clear * - hB_card; omega)
  obtain ⟨a0, ha0⟩ := Multiset.exists_mem_of_ne_zero hA_ne
  obtain ⟨b0, hb0⟩ := Multiset.exists_mem_of_ne_zero hB_ne
  have hmx_r : r ≤ mx := le_trans (by have := Nat.mul_le_mul_left r (hA_pos a0 ha0); simpa using this) (hA_le a0 ha0)
  have hmy_r : r ≤ my := le_trans (by have := Nat.mul_le_mul_left r (hB_pos b0 hb0); simpa using this) (hB_le b0 hb0)
  rcases hcase with ⟨hA1, hB1⟩ | ⟨rfl, hA1, bg, hbg2, hBconst⟩ | ⟨rfl, ⟨ag, hag2, hAconst⟩, hB1⟩ |
    ⟨a_g, b_g, A_f, A_r, B_f, B_r, hag, hA_le_ag, hbg, hB_le_bg, hAsp, hBsp, h1r, hUlo, hLhi⟩
  · have hA_rep : A = Multiset.replicate A.card 1 := Multiset.eq_replicate.mpr ⟨rfl, hA1⟩
    have hB_rep : B_sc = Multiset.replicate B_sc.card 1 := Multiset.eq_replicate.mpr ⟨rfl, hB1⟩
    refine h3_s2_all_r hd_eq hp4 hpq hr3 hr_odd hmx_r hmy_r hA_card hB_card hX_sum hY_sum hXY_pq ?_ ?_
    · conv_lhs => rw [hX_eq, hA_rep, Multiset.map_replicate, mul_one]
    · conv_lhs => rw [hY_eq, hB_rep, Multiset.map_replicate, mul_one]
  · have hA_rep : A = Multiset.replicate A.card 1 := Multiset.eq_replicate.mpr ⟨rfl, hA1⟩
    have hB_rep : B_sc = Multiset.replicate B_sc.card bg := Multiset.eq_replicate.mpr ⟨rfl, hBconst⟩
    have hbg_le : 3 * bg ≤ my := by rw [← hBconst b0 hb0]; exact hB_le b0 hb0
    refine h3_s2_r3_J1 hd_eq hp4 hpq hmx3 hbg2 hbg_le hA_card hB_card hX_sum hY_sum hXY_pq ?_ ?_
    · conv_lhs => rw [hX_eq, hA_rep, Multiset.map_replicate, mul_one]
    · conv_lhs => rw [hY_eq, hB_rep, Multiset.map_replicate]
  · have hA_rep : A = Multiset.replicate A.card ag := Multiset.eq_replicate.mpr ⟨rfl, hAconst⟩
    have hB_rep : B_sc = Multiset.replicate B_sc.card 1 := Multiset.eq_replicate.mpr ⟨rfl, hB1⟩
    have hag_le : 3 * ag ≤ mx := by rw [← hAconst a0 ha0]; exact hA_le a0 ha0
    refine h3_s2_r3_J2 hd_eq hp4 hpq hag2 hag_le hmy3 hA_card hB_card hX_sum hY_sum hXY_pq ?_ ?_
    · conv_lhs => rw [hX_eq, hA_rep, Multiset.map_replicate]
    · conv_lhs => rw [hY_eq, hB_rep, Multiset.map_replicate, mul_one]
  · exact h3_s2_alt_xy hd_eq hp4 hpq hr3 hr_odd hmx3 hmy3 hX_sum hY_sum hXY_pq hX_eq hY_eq
      hA_card hB_card hA_pos hB_pos hA_le hB_le hag hA_le_ag hbg hB_le_bg hAsp hBsp h1r
      (by simpa [minSum, maxSum] using hUlo) (by simpa [minSum, maxSum] using hLhi)

private lemma minSum_add_maxSum_compl (L : List ℕ) {k : ℕ} (hk : k ≤ L.length) :
    minSum L k + maxSum L (L.length - k) = L.sum := by
  rw [minSum, maxSum, show L.length - (L.length - k) = k by omega,
    ← List.sum_append, List.take_append_drop]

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

private lemma minSum_erase_max_le_maxSum_add_max {S : Multiset ℕ} {a_g f t : ℕ}
    (_hS_ge2 : ∀ x ∈ S, 2 ≤ x) (_ha_g : a_g ∈ S) (hmax : ∀ x ∈ S, x ≤ a_g)
    (hf : f < S.card) (ht : t ≤ f + 1) (ht_er : t ≤ (S.erase a_g).card) :
    minSum ((S.erase a_g).sort (· ≤ ·)) t ≤ maxSum (S.sort (· ≤ ·)) f + a_g := by
  by_cases htf : t ≤ f
  · rcases multiset_split_minSum (S.erase a_g) t ht_er with ⟨M1, M2, hsp, hMc, hMs, _, _⟩
    have hM1_le : M1 ≤ S := le_trans (by rw [hsp]; exact Multiset.le_add_right _ _) (Multiset.erase_le _ _)
    have h1 : M1.sum ≤ maxSum (S.sort (· ≤ ·)) t := submultiset_sum_le_maxSum hM1_le hMc
    have h2 : maxSum (S.sort (· ≤ ·)) t ≤ maxSum (S.sort (· ≤ ·)) f := by
      rcases multiset_split_maxSum S t (le_trans htf (le_of_lt hf)) with ⟨T1, T2, hT, hTc, hTs, _, _⟩
      rcases multiset_split_minSum T2 (f - t) (by
        have := congrArg Multiset.card hT; rw [Multiset.card_add, hTc] at this; clear * - this hf htf; omega) with ⟨U1, U2, hU, hUc, _, _, _⟩
      have hTU_le : T1 + U1 ≤ S := by
        rw [hT, hU, ← add_assoc]; exact Multiset.le_add_right _ _
      have hTU_c : (T1 + U1).card = f := by rw [Multiset.card_add, hTc, hUc]; clear * - htf; omega
      have h3 := submultiset_sum_le_maxSum hTU_le hTU_c
      rw [Multiset.sum_add, hTs] at h3; clear * - h3; omega
    rw [← hMs]; exact le_trans (le_trans h1 h2) (Nat.le_add_right _ _)
  · have ht_eq : t = f + 1 := by clear * - ht htf; omega
    subst ht_eq
    rcases multiset_split_minSum (S.erase a_g) (f + 1) ht_er with ⟨M1, M2, hsp, hMc, hMs, _, _⟩
    have hM1_ne : M1 ≠ 0 := Multiset.card_pos.mp (by rw [hMc]; clear * -; omega)
    rcases Multiset.exists_mem_of_ne_zero hM1_ne with ⟨x, hx⟩
    have hM1'_le : M1.erase x ≤ S :=
      le_trans (Multiset.erase_le _ _) (le_trans (by rw [hsp]; exact Multiset.le_add_right _ _) (Multiset.erase_le _ _))
    have hM1'_c : (M1.erase x).card = f := by
      rw [Multiset.card_erase_of_mem hx, Nat.pred_eq_sub_one, hMc]; clear * -; omega
    have h1 := submultiset_sum_le_maxSum hM1'_le hM1'_c
    have hx_le : x ≤ a_g := hmax x (Multiset.mem_of_mem_erase (by rw [hsp]; exact Multiset.mem_add.mpr (Or.inl hx)))
    have hM1s : M1.sum = x + (M1.erase x).sum := by rw [← Multiset.sum_cons, Multiset.cons_erase hx]
    rw [← hMs, hM1s]; clear * - h1 hx_le; omega

private lemma minSum_ones_add {c t : ℕ} {S : Multiset ℕ} (_hS2 : ∀ x ∈ S, 2 ≤ x) (ht : t ≤ S.card) :
    minSum ((Multiset.replicate c 1 + S).sort (· ≤ ·)) (c + t) ≤ c + minSum (S.sort (· ≤ ·)) t := by
  rcases multiset_split_minSum S t ht with ⟨S1, S2, hsp, hSc, hSs, _, _⟩
  have hle : Multiset.replicate c 1 + S1 ≤ Multiset.replicate c 1 + S :=
    add_le_add le_rfl (by rw [hsp]; exact Multiset.le_add_right _ _)
  have hc : (Multiset.replicate c 1 + S1).card = c + t := by simp [hSc]
  have h1 := minSum_le_submultiset_sum0 hle hc
  simpa [hSs] using h1

/-- Helper: jump resolution for `h3_s2_n1_le` (`M1` jump at `k0` forces `r = 3`, `my = 3 * qy`,
    constant tails `A_f = qx^|Af|, B_f = qy^|Bf|`, and closes via `n1 = 1` or `Alt-XY`). -/

private lemma h3_s2_n1_le_jump {d p q s mx my r a_g b_g k0 : ℕ}
    {X Y A B_sc A_f B_f : Multiset ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hr3 : 3 ≤ r) (hmx3 : 3 ≤ mx) (hmy3 : 3 ≤ my)
    (hX_sum : X.sum = d) (hY_sum : Y.sum = d) (hXY_pq : X.card + Y.card = p + q)
    (hX_eq : X = mx ::ₘ 2 ::ₘ A.map (r * ·)) (hY_eq : Y = my ::ₘ B_sc.map (r * ·))
    (hA_pos : ∀ a ∈ A, 1 ≤ a) (hB_pos : ∀ b ∈ B_sc, 1 ≤ b)
    (hA_le_mx : ∀ a ∈ A, r * a ≤ mx) (hB_le_my : ∀ b ∈ B_sc, r * b ≤ my)
    (ha_g : a_g ∈ A) (hA_le_ag : ∀ a ∈ A, a ≤ a_g)
    (hb_g : b_g ∈ B_sc) (hB_le_bg : ∀ b ∈ B_sc, b ≤ b_g)
    (hsum_eq : mx + 2 + r * A.sum = my + r * B_sc.sum)
    (hAB_sum_card : A.card + B_sc.card = p + q - 3)
    (hn1_pos : 1 ≤ A.count 1 + B_sc.count 1) (hn1_le : A.count 1 + B_sc.count 1 ≤ p - 1)
    (hA_split_1 : Multiset.replicate (A.count 1) 1 + A_f = A)
    (hB_split_1 : Multiset.replicate (B_sc.count 1) 1 + B_f = B_sc)
    (hAf_ge2 : ∀ a ∈ A_f, 2 ≤ a) (hBf_ge2 : ∀ b ∈ B_f, 2 ≤ b)
    (hAltA : ¬ (1 ∈ A ∧
      (if r * b_g = 3 then (1 : ℤ) else -(((r * b_g - 4) / r : ℕ) : ℤ)) ≤
        (maxSum ((B_sc.erase b_g).sort (· ≤ ·)) ((p - 2) - ((p - 2) - (B_sc.erase b_g).card)) : ℤ) -
        (minSum (((A.erase a_g).erase 1).sort (· ≤ ·)) ((p - 2) - (B_sc.erase b_g).card) : ℤ) ∧
      (minSum ((B_sc.erase b_g).sort (· ≤ ·)) ((p - 2) - min ((A.erase a_g).erase 1).card (p - 2)) : ℤ) -
        (maxSum (((A.erase a_g).erase 1).sort (· ≤ ·)) (min ((A.erase a_g).erase 1).card (p - 2)) : ℤ) ≤ (a_g : ℤ)))
    (hAltB : ¬ (1 ∈ B_sc ∧
      (if r * b_g = 3 then (1 : ℤ) else -(((r * b_g - 4) / r : ℕ) : ℤ)) ≤
        (maxSum (((B_sc.erase b_g).erase 1).sort (· ≤ ·)) ((p - 2) - ((p - 2) - ((B_sc.erase b_g).erase 1).card)) : ℤ) -
        (minSum ((A.erase a_g).sort (· ≤ ·)) ((p - 2) - ((B_sc.erase b_g).erase 1).card) : ℤ) ∧
      (minSum (((B_sc.erase b_g).erase 1).sort (· ≤ ·)) ((p - 2) - min (A.erase a_g).card (p - 2)) : ℤ) -
        (maxSum ((A.erase a_g).sort (· ≤ ·)) (min (A.erase a_g).card (p - 2)) : ℤ) ≤ (a_g : ℤ)))
    (hk0_lo : (p - 1 - (A.count 1 + B_sc.count 1)) - (B_f.sort (· ≤ ·)).length ≤ k0)
    (hk0_lt : k0 < min (A_f.sort (· ≤ ·)).length (p - 1 - (A.count 1 + B_sc.count 1)))
    (hLk0 : ((mx / r : ℕ) : ℤ) <
      (((if B_sc.count 1 ≤ A.count 1 then B_sc.count 1 else B_sc.count 1 - 1 : ℕ) : ℤ) -
        ((if B_sc.count 1 ≤ A.count 1 then A.count 1 - 1 else A.count 1 : ℕ) : ℤ)) +
      (minSum (B_f.sort (· ≤ ·)) ((p - 1 - (A.count 1 + B_sc.count 1)) - k0) : ℤ) -
      (maxSum (A_f.sort (· ≤ ·)) k0 : ℤ))
    (hUk1 : (((if B_sc.count 1 ≤ A.count 1 then B_sc.count 1 else B_sc.count 1 - 1 : ℕ) : ℤ) -
        ((if B_sc.count 1 ≤ A.count 1 then A.count 1 - 1 else A.count 1 : ℕ) : ℤ)) +
      (maxSum (B_f.sort (· ≤ ·)) ((p - 1 - (A.count 1 + B_sc.count 1)) - (k0 + 1)) : ℤ) -
      (minSum (A_f.sort (· ≤ ·)) (k0 + 1) : ℤ) <
      (if my = 3 then (1 : ℤ) else -(((my - 4) / r : ℕ) : ℤ))) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = X ∧ fullCycleType z = Y ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set cA1 := A.count 1; set cB1 := B_sc.count 1
  set A_rem := A.erase a_g; set B_rem := B_sc.erase b_g
  set L_alt : ℤ := if r * b_g = 3 then 1 else -(((r * b_g - 4) / r : ℕ) : ℤ)
  set A1r_c : ℕ := if cB1 ≤ cA1 then cA1 - 1 else cA1
  set B1r_c : ℕ := if cB1 ≤ cA1 then cB1 else cB1 - 1
  set A2r_c : ℕ := if cB1 ≤ cA1 then 1 else 0
  set B2r_c : ℕ := if cB1 ≤ cA1 then 0 else 1
  set f : ℕ := p - 1 - (cA1 + cB1)
  set dres : ℤ := (B1r_c : ℤ) - (A1r_c : ℤ)
  set qx : ℕ := mx / r; set qy : ℕ := my / r
  set L_my : ℤ := if my = 3 then 1 else -(((my - 4) / r : ℕ) : ℤ)
  set La := A_f.sort (· ≤ ·); set Lb := B_f.sort (· ≤ ·)
  have hLa_len : La.length = A_f.card := Multiset.length_sort _
  have hLb_len : Lb.length = B_f.card := Multiset.length_sort _
  have hLa_pw : La.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hLb_pw : Lb.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hA_card_sp : cA1 + A_f.card = A.card := by have := congrArg Multiset.card hA_split_1; simpa using this
  have hB_card_sp : cB1 + B_f.card = B_sc.card := by have := congrArg Multiset.card hB_split_1; simpa using this
  have hA_sum_sp : cA1 + A_f.sum = A.sum := by have := congrArg Multiset.sum hA_split_1; simpa using this
  have hB_sum_sp : cB1 + B_f.sum = B_sc.sum := by have := congrArg Multiset.sum hB_split_1; simpa using this
  have hf_eq : A1r_c + B1r_c + f = p - 2 := by
    dsimp only [A1r_c, B1r_c, f]; split_ifs with h_if <;> (clear * - h_if hn1_pos hn1_le hp4; omega)
  have hqx_ge_ag : a_g ≤ qx := by
    have := Nat.div_le_div_right (c := r) (hA_le_mx a_g ha_g)
    rwa [Nat.mul_div_cancel_left a_g (by clear * - hr3; omega)] at this
  have hqy_ge_bg : b_g ≤ qy := by
    have := Nat.div_le_div_right (c := r) (hB_le_my b_g hb_g)
    rwa [Nat.mul_div_cancel_left b_g (by clear * - hr3; omega)] at this
  have hAf_le_qx : ∀ a ∈ La, 2 ≤ a ∧ a ≤ qx := fun a ha => by
    have ha' : a ∈ A_f := (Multiset.mem_sort _).mp ha
    have haA : a ∈ A := by rw [← hA_split_1]; exact Multiset.mem_add.mpr (Or.inr ha')
    exact ⟨hAf_ge2 a ha', le_trans (hA_le_ag a haA) hqx_ge_ag⟩
  have hBf_le_qy : ∀ b ∈ Lb, 2 ≤ b ∧ b ≤ qy := fun b hb => by
    have hb' : b ∈ B_f := (Multiset.mem_sort _).mp hb
    have hbB : b ∈ B_sc := by rw [← hB_split_1]; exact Multiset.mem_add.mpr (Or.inr hb')
    exact ⟨hBf_ge2 b hb', le_trans (hB_le_bg b hbB) hqy_ge_bg⟩
  have hk0_lt_A : k0 < La.length := lt_of_lt_of_le hk0_lt (min_le_left _ _)
  have hk0_lt_f : k0 < f := lt_of_lt_of_le hk0_lt (min_le_right _ _)
  have hLa_pos : 0 < La.length := by clear * - hk0_lt_A; omega
  have hLb_pos : 0 < Lb.length := by clear * - hk0_lo hk0_lt_f; omega
  have hm_lt_B : f - (k0 + 1) < Lb.length := by clear * - hk0_lo hk0_lt_f; omega
  have hstepA : minSum La (k0 + 1) ≤ La[0]'hLa_pos + maxSum La k0 :=
    minSum_succ_le_head_add_maxSum hLa_pw hk0_lt_A
  have hstepB0 := minSum_succ_le_head_add_maxSum hLb_pw hm_lt_B
  have hsub_eq : f - (k0 + 1) + 1 = f - k0 := by clear * - hk0_lt_f; omega
  rw [hsub_eq] at hstepB0
  have hstepB : minSum Lb (f - k0) ≤ Lb[0]'hLb_pos + maxSum Lb (f - (k0 + 1)) := hstepB0
  have hLa0_le : La[0]'hLa_pos ≤ qx := (hAf_le_qx _ (List.getElem_mem _)).2
  have hLb0_le : Lb[0]'hLb_pos ≤ qy := (hBf_le_qy _ (List.getElem_mem _)).2
  have hqx_ge2 : 2 ≤ qx := le_trans (hAf_le_qx _ (List.getElem_mem _)).1 hLa0_le
  have hqy_ge2 : 2 ≤ qy := le_trans (hBf_le_qy _ (List.getElem_mem _)).1 hLb0_le
  have hmy_ge6 : 6 ≤ my := by
    have h1 : 3 * 2 ≤ r * qy := Nat.mul_le_mul hr3 hqy_ge2
    have h2 : r * qy ≤ my := Nat.mul_div_le my r
    clear * - h1 h2; omega
  have hLmy_bd : (qy : ℤ) - 2 ≤ -L_my := by
    have hne3 : my ≠ 3 := by clear * - hmy_ge6; omega
    dsimp only [L_my]; rw [if_neg hne3]
    have h1 : r * (qy - 2) ≤ my - 4 := by
      have h2 : r * qy ≤ my := Nat.mul_div_le my r
      have h3' : r * (qy - 2) + 2 * r = r * qy := by
        have : (qy - 2) + 2 = qy := by clear * - hqy_ge2; omega
        calc r * (qy - 2) + 2 * r = r * ((qy - 2) + 2) := by ring
          _ = r * qy := by rw [this]
      clear * - h2 h3' hr3; omega
    have h2 : qy - 2 ≤ (my - 4) / r := by
      have := Nat.div_le_div_right (c := r) h1
      rwa [Nat.mul_div_cancel_left _ (by clear * - hr3; omega)] at this
    have h2Z : ((qy - 2 : ℕ) : ℤ) ≤ (((my - 4) / r : ℕ) : ℤ) := by exact_mod_cast h2
    clear * - h2Z hqy_ge2; omega
  have hLk0' : (qx : ℤ) < dres + (minSum Lb (f - k0) : ℤ) - (maxSum La k0 : ℤ) := hLk0
  have hUk1' : dres + (maxSum Lb (f - (k0 + 1)) : ℤ) - (minSum La (k0 + 1) : ℤ) < L_my := hUk1
  have hgap : (qx : ℤ) + 2 - L_my ≤ (La[0]'hLa_pos : ℤ) + (Lb[0]'hLb_pos : ℤ) := by
    clear * - hLk0' hUk1' hstepA hstepB; omega
  have hL_eq : -L_my = (qy : ℤ) - 2 := by clear * - hgap hLa0_le hLb0_le hLmy_bd; omega
  have hLa0_eq : La[0]'hLa_pos = qx := by clear * - hgap hLa0_le hLb0_le hL_eq; omega
  have hLb0_eq : Lb[0]'hLb_pos = qy := by clear * - hgap hLa0_le hLb0_le hL_eq; omega
  have hr_eq3 : r = 3 ∧ my = 3 * qy := by
    have hne3_my : my ≠ 3 := by clear * - hmy_ge6; omega
    dsimp only [L_my] at hL_eq; rw [if_neg hne3_my] at hL_eq
    have hdiv_eq : (my - 4) / r = qy - 2 := by clear * - hL_eq hqy_ge2; omega
    have hdiv_m : r * qy + my % r = my := Nat.div_add_mod my r
    have hmod_m := Nat.mod_lt my (by clear * - hr3; omega : 0 < r)
    have hdiv4 := Nat.div_add_mod (my - 4) r
    have hmod4 := Nat.mod_lt (my - 4) (by clear * - hr3; omega : 0 < r)
    rw [hdiv_eq] at hdiv4
    have h1 : r * (qy - 2) + 2 * r = r * qy := by
      have : (qy - 2) + 2 = qy := by clear * - hqy_ge2; omega
      calc r * (qy - 2) + 2 * r = r * ((qy - 2) + 2) := by ring
        _ = r * qy := by rw [this]
    have hr3' : r = 3 := by clear * - hdiv_m hmod_m hdiv4 hmod4 h1 hr3 hmy_ge6; omega
    have hmy_eq : my = 3 * qy := by rw [hr3'] at hdiv_m hmod_m hdiv4 hmod4 h1; clear * - hdiv_m hmod_m hdiv4 hmod4 h1 hmy_ge6; omega
    exact ⟨hr3', hmy_eq⟩
  rcases hr_eq3 with ⟨hr3_eq, hmy_eq⟩
  subst hr3_eq
  have hAf_const : ∀ a ∈ A_f, a = qx := fun a ha => by
    have haL : a ∈ La := (Multiset.mem_sort _).mpr ha
    have hge : La[0]'hLa_pos ≤ a := by
      rcases List.getElem_of_mem haL with ⟨i, hi, rfl⟩
      rcases Nat.eq_zero_or_pos i with rfl | hip
      · exact le_rfl
      · exact (List.pairwise_iff_getElem.mp hLa_pw) 0 i hLa_pos hi hip
    exact le_antisymm (hAf_le_qx a haL).2 (hLa0_eq ▸ hge)
  have hBf_const : ∀ b ∈ B_f, b = qy := fun b hb => by
    have hbL : b ∈ Lb := (Multiset.mem_sort _).mpr hb
    have hge : Lb[0]'hLb_pos ≤ b := by
      rcases List.getElem_of_mem hbL with ⟨i, hi, rfl⟩
      rcases Nat.eq_zero_or_pos i with rfl | hip
      · exact le_rfl
      · exact (List.pairwise_iff_getElem.mp hLb_pw) 0 i hLb_pos hi hip
    exact le_antisymm (hBf_le_qy b hbL).2 (hLb0_eq ▸ hge)
  have hAf_rep : A_f = Multiset.replicate A_f.card qx := Multiset.eq_replicate.mpr ⟨rfl, hAf_const⟩
  have hBf_rep : B_f = Multiset.replicate B_f.card qy := Multiset.eq_replicate.mpr ⟨rfl, hBf_const⟩
  have hag_eq_qx : a_g = qx := by
    have hmem : qx ∈ A_f := by
      rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by rw [← hLa_len]; exact hLa_pos)) with ⟨a, ha⟩
      rwa [hAf_const a ha] at ha
    exact le_antisymm hqx_ge_ag (hA_le_ag qx (by rw [← hA_split_1]; exact Multiset.mem_add.mpr (Or.inr hmem)))
  have hbg_eq_qy : b_g = qy := by
    have hmem : qy ∈ B_f := by
      rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by rw [← hLb_len]; exact hLb_pos)) with ⟨b, hb⟩
      rwa [hBf_const b hb] at hb
    exact le_antisymm hqy_ge_bg (hB_le_bg qy (by rw [← hB_split_1]; exact Multiset.mem_add.mpr (Or.inr hmem)))
  have hmaxA_k0 : maxSum La k0 = k0 * qx := by
    have htake : ∀ x ∈ La.drop (La.length - k0), x = qx := fun x hx =>
      hAf_const x ((Multiset.mem_sort _).mp (List.mem_of_mem_drop hx))
    have hlen : (La.drop (La.length - k0)).length = k0 := by simp; clear * - hk0_lt_A; omega
    have hsc : ∀ (L : List ℕ), (∀ x ∈ L, x = qx) → L.sum = L.length * qx := fun L hL => by
      induction L with
      | nil => simp
      | cons x t ih => simp [hL x (by simp), ih (fun z hz => hL z (by simp [hz])), add_mul]; ring
    simpa [maxSum, hlen] using hsc _ htake
  have hminB_k0 : minSum Lb (f - k0) = (f - k0) * qy := by
    have htake : ∀ y ∈ Lb.take (f - k0), y = qy := fun y hy =>
      hBf_const y ((Multiset.mem_sort _).mp (List.mem_of_mem_take hy))
    have hlen : (Lb.take (f - k0)).length = f - k0 := by simp; clear * - hk0_lo hk0_lt_f; omega
    have hsc : ∀ (L : List ℕ), (∀ y ∈ L, y = qy) → L.sum = L.length * qy := fun L hL => by
      induction L with
      | nil => simp
      | cons y t ih => simp [hL y (by simp), ih (fun z hz => hL z (by simp [hz])), add_mul]; ring
    simpa [minSum, hlen] using hsc _ htake
  have hLk0_eq : dres + ((f - k0 : ℕ) : ℤ) * (qy : ℤ) - (k0 : ℤ) * (qx : ℤ) = (qx : ℤ) + 1 := by
    have h1 : (maxSum La k0 : ℤ) = (k0 : ℤ) * (qx : ℤ) := by exact_mod_cast hmaxA_k0
    have h2 : (minSum Lb (f - k0) : ℤ) = ((f - k0 : ℕ) : ℤ) * (qy : ℤ) := by exact_mod_cast hminB_k0
    have h3 : (minSum La (k0 + 1) : ℤ) ≤ (qx : ℤ) + (k0 : ℤ) * (qx : ℤ) := by
      rw [← h1, ← hLa0_eq]; exact_mod_cast hstepA
    have h4 : ((f - k0 : ℕ) : ℤ) * (qy : ℤ) ≤ (qy : ℤ) + (maxSum Lb (f - (k0 + 1)) : ℤ) := by
      rw [← h2, ← hLb0_eq]; exact_mod_cast hstepB
    clear * - hLk0' hUk1' h1 h2 h3 h4 hL_eq; omega
  by_cases hn1_eq1 : cA1 + cB1 = 1
  · have hdres0 : dres = 0 := by
      dsimp only [dres, A1r_c, B1r_c]; split_ifs with h_if <;> (clear * - h_if hn1_eq1; omega)
    set A1' := Multiset.replicate (k0 + 1) qx
    set B1' := Multiset.replicate (f - k0) qy
    have hA1'_le : A1' ≤ A := by
      have h1 : A1' ≤ A_f := by rw [hAf_rep]; exact multiset_replicate_le_of_le (by rw [← hLa_len]; clear * - hk0_lt_A; omega)
      exact le_trans h1 (by rw [← hA_split_1]; exact Multiset.le_add_left _ _)
    have hB1'_le : B1' ≤ B_sc := by
      have h1 : B1' ≤ B_f := by rw [hBf_rep]; exact multiset_replicate_le_of_le (by rw [← hLb_len]; clear * - hk0_lo hk0_lt_f; omega)
      exact le_trans h1 (by rw [← hB_split_1]; exact Multiset.le_add_left _ _)
    obtain ⟨A2', hA_sp'⟩ := Multiset.le_iff_exists_add.mp hA1'_le
    obtain ⟨B2', hB_sp'⟩ := Multiset.le_iff_exists_add.mp hB1'_le
    have hdiff1 : (B1'.sum : ℤ) - (A1'.sum : ℤ) = 1 := by
      have hAs : (A1'.sum : ℤ) = ((k0 : ℤ) + 1) * (qx : ℤ) := by
        simp only [A1', Multiset.sum_replicate, smul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hBs : (B1'.sum : ℤ) = ((f - k0 : ℕ) : ℤ) * (qy : ℤ) := by
        simp only [B1', Multiset.sum_replicate, smul_eq_mul, Nat.cast_mul]
      rw [hdres0, zero_add] at hLk0_eq; rw [hAs, hBs]; linarith only [hLk0_eq]
    have hmx6 : 6 ≤ mx := by have := hA_le_mx a_g ha_g; rw [hag_eq_qx] at this; clear * - this hqx_ge2; omega
    refine h3_s2_m1_2inX2_driver hd_eq hp4 le_rfl hmx3 hmy3 hX_sum hY_sum hXY_pq hX_eq hY_eq
      hA_sp'.symm hB_sp'.symm hA_pos hB_pos
      (by simp only [A1', B1', Multiset.card_replicate]; clear * - hk0_lt_f hn1_eq1 hp4; dsimp only [f] at hk0_lt_f ⊢; omega)
      (by rw [hdiff1]; clear * - hmy_ge6; omega)
      (by rw [hdiff1]; clear * - hmx6; omega)
      (by rw [hdiff1]; decide)
      (by rw [hdiff1]; intro h
          have hsumZ : (mx : ℤ) + 2 + 3 * (A.sum : ℤ) = (my : ℤ) + 3 * (B_sc.sum : ℤ) := by exact_mod_cast hsum_eq
          have h' : (3 : ℤ) = (mx : ℤ) - (my : ℤ) := by simpa using h
          have hdiv3 : ((3 : ℕ) : ℤ) ∣ ((2 : ℕ) : ℤ) := ⟨(B_sc.sum : ℤ) - (A.sum : ℤ) - 1, by
            change (2 : ℤ) = (3 : ℤ) * _; linarith only [hsumZ, h']⟩
          have hle := Nat.le_of_dvd (by decide) (Int.ofNat_dvd.mp hdiv3); exact absurd hle (by decide)) ?_
    intro d1 w1 v1 hw1 hv1 hne1 hsumB hsumC
    have hA1'_ne : A1' ≠ 0 := Multiset.card_pos.mp (by simp [A1'])
    have hB1'_ne : B1' ≠ 0 := Multiset.card_pos.mp (by simp only [B1', Multiset.card_replicate]; clear * - hk0_lt_f; omega)
    refine edgeAt_of_r_scaled (by decide) hw1 hv1 hne1 hA1'_ne hB1'_ne
      (fun a ha => by rw [Multiset.mem_replicate] at ha; rw [ha.2]; clear * - hqx_ge2; omega)
      (fun b hb => by rw [Multiset.mem_replicate] at hb; rw [hb.2]; clear * - hqy_ge2; omega)
      hsumB hsumC ?_
    intro g _ hgdiff _
    rw [hdiff1] at hgdiff
    have hg1 : g = 1 := Nat.dvd_one.mp (by simpa using hgdiff)
    rw [hg1, mul_one]
    have hge2 : ∀ z ∈ A1' + B1', 2 ≤ z := fun z hz => by
      rcases Multiset.mem_add.mp hz with ha | hb
      · rw [Multiset.mem_replicate] at ha; rw [ha.2]; exact hqx_ge2
      · rw [Multiset.mem_replicate] at hb; rw [hb.2]; exact hqy_ge2
    have hsum_ge := multiset_sum_ge_mul_card_comm hge2
    rw [Multiset.card_add, Multiset.sum_add] at hsum_ge; clear * - hsum_ge; omega
  · exfalso
    have hn1_ge2 : 2 ≤ cA1 + cB1 := by clear * - hn1_pos hn1_eq1; omega
    have hmx_eq : mx = 3 * qx + 1 := by
      have hdiv : 3 * qx + mx % 3 = mx := Nat.div_add_mod mx 3
      have hmod : mx % 3 = 1 := by
        have h1 : (mx + 2 + 3 * A.sum) % 3 = (3 * qy + 3 * B_sc.sum) % 3 := by rw [← hmy_eq, hsum_eq]
        have h2 : (3 * qy + 3 * B_sc.sum) % 3 = 0 := by
          have : 3 * qy + 3 * B_sc.sum = 3 * (qy + B_sc.sum) := by ring
          rw [this, Nat.mul_mod_right]
        rw [h2, Nat.add_mul_mod_self_left] at h1; clear * - h1; omega
      clear * - hdiv hmod; omega
    have hBA_tot : (B_sc.sum : ℤ) - (A.sum : ℤ) = (qx : ℤ) - (qy : ℤ) + 1 := by
      have hsumZ : (3 * qx + 1 : ℤ) + 2 + 3 * (A.sum : ℤ) = (3 * qy : ℤ) + 3 * (B_sc.sum : ℤ) := by
        rw [hmx_eq, hmy_eq] at hsum_eq; exact_mod_cast hsum_eq
      linarith only [hsumZ]
    have hA2_minus_B2 : (A2r_c : ℤ) + ((A_f.card - k0 : ℕ) : ℤ) * (qx : ℤ) =
        (B2r_c : ℤ) + ((B_f.card - (f - k0) : ℕ) : ℤ) * (qy : ℤ) + (qy : ℤ) := by
      have hA_s : (A.sum : ℤ) = (A1r_c : ℤ) + (A2r_c : ℤ) + (k0 : ℤ) * (qx : ℤ) + ((A_f.card - k0 : ℕ) : ℤ) * (qx : ℤ) := by
        have h1 : A1r_c + A2r_c = cA1 := by dsimp only [A1r_c, A2r_c]; split_ifs with h_if <;> (clear * - h_if hn1_pos; omega)
        have h2 : A_f.sum = A_f.card * qx := by rw [hAf_rep]; simp
        have h3 : k0 + (A_f.card - k0) = A_f.card := by rw [← hLa_len]; clear * - hk0_lt_A; omega
        have h4 : k0 * qx + (A_f.card - k0) * qx = A_f.card * qx := by rw [← add_mul, h3]
        have h5 : A.sum = A1r_c + A2r_c + k0 * qx + (A_f.card - k0) * qx := by clear * - hA_sum_sp h1 h2 h4; omega
        exact_mod_cast h5
      have hB_s : (B_sc.sum : ℤ) = (B1r_c : ℤ) + (B2r_c : ℤ) + ((f - k0 : ℕ) : ℤ) * (qy : ℤ) + ((B_f.card - (f - k0) : ℕ) : ℤ) * (qy : ℤ) := by
        have h1 : B1r_c + B2r_c = cB1 := by dsimp only [B1r_c, B2r_c]; split_ifs with h_if <;> (clear * - h_if hn1_pos; omega)
        have h2 : B_f.sum = B_f.card * qy := by rw [hBf_rep]; simp
        have h3 : (f - k0) + (B_f.card - (f - k0)) = B_f.card := by rw [← hLb_len]; clear * - hk0_lo hk0_lt_f; omega
        have h4 : (f - k0) * qy + (B_f.card - (f - k0)) * qy = B_f.card * qy := by rw [← add_mul, h3]
        have h5 : B_sc.sum = B1r_c + B2r_c + (f - k0) * qy + (B_f.card - (f - k0)) * qy := by clear * - hB_sum_sp h1 h2 h4; omega
        exact_mod_cast h5
      linarith only [hBA_tot, hLk0_eq, hA_s, hB_s]
    have hA2B2_c : (A2r_c + (A_f.card - k0)) + (B2r_c + (B_f.card - (f - k0))) = q - 1 := by
      have h1 : A1r_c + A2r_c = cA1 := by dsimp only [A1r_c, A2r_c]; split_ifs with h_if <;> (clear * - h_if hn1_pos; omega)
      have h2 : B1r_c + B2r_c = cB1 := by dsimp only [B1r_c, B2r_c]; split_ifs with h_if <;> (clear * - h_if hn1_pos; omega)
      have h3 : k0 ≤ A_f.card := by rw [← hLa_len]; exact le_of_lt hk0_lt_A
      have h4 : f - k0 ≤ B_f.card := by rw [← hLb_len]; clear * - hk0_lo hk0_lt_f; omega
      clear * - h1 h2 h3 h4 hA_card_sp hB_card_sp hAB_sum_card hf_eq hp4 hpq hk0_lt_f; omega
    have hAf_ge_k02 : k0 + 2 ≤ A_f.card := by
      by_contra hlt; push Not at hlt
      have heq1 : A_f.card - k0 = 1 := by rw [hLa_len] at hk0_lt_A; clear * - hlt hk0_lt_A; omega
      have hB2f_ge : p - 3 ≤ B_f.card - (f - k0) := by
        have h2rc : A2r_c + B2r_c = 1 := by dsimp only [A2r_c, B2r_c]; split_ifs with h_if <;> (clear * - h_if; omega)
        clear * - hA2B2_c heq1 h2rc hpq hp4; omega
      have hfk_bd : dres + ((f - k0 : ℕ) : ℤ) * (qy : ℤ) ≤ ((p - 2 : ℕ) : ℤ) * (qy : ℤ) - (qy : ℤ) + 1 := by
        have h1 : dres ≤ (cA1 + cB1 : ℤ) - 1 := by dsimp only [dres, A1r_c, B1r_c]; split_ifs with h_if <;> (clear * - h_if hn1_pos; omega)
        have h2 : (f - k0 : ℕ) ≤ f := Nat.sub_le f k0
        have h3 : ((f - k0 : ℕ) : ℤ) * (qy : ℤ) ≤ (f : ℤ) * (qy : ℤ) := by nlinarith only [h2, hqy_ge2]
        have h4 : (f : ℤ) = (p - 2 : ℕ) - ((cA1 + cB1 : ℤ) - 1) := by
          dsimp only [f]; clear * - hp4 hn1_pos hn1_le; omega
        nlinarith only [h1, h3, h4, hn1_ge2, hqy_ge2]
      have hqx1 : (qx : ℤ) + 1 ≤ dres + ((f - k0 : ℕ) : ℤ) * (qy : ℤ) := by
        have h0 : (0 : ℤ) ≤ (k0 : ℤ) * (qx : ℤ) := by positivity
        linarith only [hLk0_eq, h0]
      have h2rc : (A2r_c : ℤ) - (B2r_c : ℤ) ≤ 1 := by dsimp only [A2r_c, B2r_c]; split_ifs with h_if <;> (clear * - h_if; omega)
      have hqx_geZ : ((p - 2 : ℕ) : ℤ) * (qy : ℤ) ≤ (qx : ℤ) + 1 := by
        rw [heq1, Nat.cast_one, one_mul] at hA2_minus_B2
        have h1' : ((p - 3 : ℕ) : ℤ) * (qy : ℤ) ≤ ((B_f.card - (f - k0) : ℕ) : ℤ) * (qy : ℤ) := by nlinarith only [hB2f_ge, hqy_ge2]
        have h2' : ((p - 3 : ℕ) : ℤ) * (qy : ℤ) + (qy : ℤ) = ((p - 2 : ℕ) : ℤ) * (qy : ℤ) := by
          have : ((p - 3 : ℕ) : ℤ) + 1 = ((p - 2 : ℕ) : ℤ) := by clear * - hp4; omega
          nlinarith only [this]
        linarith only [hA2_minus_B2, h1', h2', h2rc]
      linarith only [hqx_geZ, hqx1, hfk_bd, hqy_ge2]
    have hBf_ge_fk1 : f - k0 + 1 ≤ B_f.card := by
      by_contra hlt; push Not at hlt
      have heq0 : B_f.card - (f - k0) = 0 := by clear * - hlt; omega
      have hA2f_ge : p - 2 ≤ A_f.card - k0 + A2r_c := by
        have h2rc : A2r_c + B2r_c = 1 := by dsimp only [A2r_c, B2r_c]; split_ifs with h_if <;> (clear * - h_if; omega)
        clear * - hA2B2_c heq0 h2rc hpq hp4; omega
      have hqy_le : (qy : ℤ) ≤ (f : ℤ) * (qx : ℤ) + ((cA1 + cB1 : ℤ) - 1) + 1 := by
        have h1 : 1 ≤ f - k0 := by clear * - hk0_lt_f; omega
        have h2 : (qy : ℤ) ≤ ((f - k0 : ℕ) : ℤ) * (qy : ℤ) := by nlinarith only [h1, hqy_ge2]
        have h3 : -dres ≤ (cA1 + cB1 : ℤ) - 1 := by dsimp only [dres, A1r_c, B1r_c]; split_ifs with h_if <;> (clear * - h_if hn1_pos; omega)
        have h4 : (k0 + 1 : ℤ) * (qx : ℤ) ≤ (f : ℤ) * (qx : ℤ) := by nlinarith only [hk0_lt_f, hqx_ge2]
        linarith only [h2, hLk0_eq, h3, h4]
      have hf_eqZ : (f : ℤ) = (p - 2 : ℕ) - ((cA1 + cB1 : ℤ) - 1) := by
        dsimp only [f]; clear * - hp4 hn1_pos hn1_le; omega
      have hqy_ge_strong : ((p - 2 : ℕ) : ℤ) * (qx : ℤ) - 1 ≤ (qy : ℤ) := by
        rw [heq0, Nat.cast_zero, zero_mul, add_zero] at hA2_minus_B2
        have hA2f_m : p - 2 ≤ A_f.card - k0 := by
          by_cases hA2r1 : A2r_c = 1
          · have hB2r0 : B2r_c = 0 := by dsimp only [A2r_c, B2r_c] at hA2r1 ⊢; split_ifs at hA2r1 ⊢ with h_if; clear * - hA2r1 h_if; omega
            clear * - hA2B2_c heq0 hA2r1 hB2r0 hpq hp4; omega
          · have hA2r0 : A2r_c = 0 := by dsimp only [A2r_c] at hA2r1 ⊢; split_ifs at hA2r1 ⊢ with h_if <;> (clear * - hA2r1 h_if; omega)
            clear * - hA2f_ge hA2r0; omega
        have h1 : ((p - 2 : ℕ) : ℤ) * (qx : ℤ) ≤ ((A_f.card - k0 : ℕ) : ℤ) * (qx : ℤ) := by nlinarith only [hA2f_m, hqx_ge2]
        have hB2r_le1 : (B2r_c : ℤ) ≤ 1 := by dsimp only [B2r_c]; split_ifs with h_if <;> (clear * - h_if; omega)
        linarith only [hA2_minus_B2, h1, hB2r_le1]
      have hn1_ge2Z : (2 : ℤ) ≤ (cA1 : ℤ) + (cB1 : ℤ) := by exact_mod_cast hn1_ge2
      have hqx_ge2Z : (2 : ℤ) ≤ (qx : ℤ) := by exact_mod_cast hqx_ge2
      by_cases hA2r1 : A2r_c = 1
      · have hB2r0 : B2r_c = 0 := by dsimp only [A2r_c, B2r_c] at hA2r1 ⊢; split_ifs at hA2r1 ⊢ with h_if; clear * - hA2r1 h_if; omega
        have hA2f_m : p - 2 ≤ A_f.card - k0 := by clear * - hA2B2_c heq0 hA2r1 hB2r0 hpq hp4; omega
        have h1 : ((p - 2 : ℕ) : ℤ) * (qx : ℤ) ≤ ((A_f.card - k0 : ℕ) : ℤ) * (qx : ℤ) := by nlinarith only [hA2f_m, hqx_ge2]
        rw [heq0, Nat.cast_zero, zero_mul, add_zero, hA2r1, hB2r0, Nat.cast_one, Nat.cast_zero] at hA2_minus_B2
        nlinarith only [hA2_minus_B2, h1, hqy_le, hf_eqZ, hn1_ge2Z, hqx_ge2Z]
      · have hA2r0 : A2r_c = 0 := by dsimp only [A2r_c] at hA2r1 ⊢; split_ifs at hA2r1 ⊢ with h_if <;> (clear * - hA2r1 h_if; omega)
        have hlt_ab : cA1 < cB1 := by
          by_contra hle; push Not at hle
          dsimp only [A2r_c] at hA2r0; rw [if_pos hle] at hA2r0; exact absurd hA2r0 (by decide)
        have hdres_nn : (0 : ℤ) ≤ dres := by
          dsimp only [dres, A1r_c, B1r_c]; split_ifs with hle <;> (clear * - hle hlt_ab; omega)
        have hqy_le2 : (qy : ℤ) ≤ (f : ℤ) * (qx : ℤ) + 1 := by
          have h1 : 1 ≤ f - k0 := by clear * - hk0_lt_f; omega
          have h2 : (qy : ℤ) ≤ ((f - k0 : ℕ) : ℤ) * (qy : ℤ) := by nlinarith only [h1, hqy_ge2]
          have h4 : (k0 + 1 : ℤ) * (qx : ℤ) ≤ (f : ℤ) * (qx : ℤ) := by nlinarith only [hk0_lt_f, hqx_ge2]
          linarith only [h2, hLk0_eq, hdres_nn, h4]
        have hn1_eq2Z : (cA1 : ℤ) + (cB1 : ℤ) = 2 := by
          nlinarith only [hqy_ge_strong, hqy_le2, hf_eqZ, hn1_ge2Z, hqx_ge2Z]
        have hn1_eq2 : cA1 + cB1 = 2 := by clear * - hn1_eq2Z; omega
        have hdres_eq1 : dres = 1 := by
          dsimp only [dres, A1r_c, B1r_c]; split_ifs with hle <;> (clear * - hle hlt_ab hn1_eq2; omega)
        have hqy_le3 : (qy : ℤ) ≤ (f : ℤ) * (qx : ℤ) := by
          have h1 : 1 ≤ f - k0 := by clear * - hk0_lt_f; omega
          have h2 : (qy : ℤ) ≤ ((f - k0 : ℕ) : ℤ) * (qy : ℤ) := by nlinarith only [h1, hqy_ge2]
          have h4 : (k0 + 1 : ℤ) * (qx : ℤ) ≤ (f : ℤ) * (qx : ℤ) := by nlinarith only [hk0_lt_f, hqx_ge2]
          linarith only [h2, hLk0_eq, hdres_eq1, h4]
        nlinarith only [hqy_ge_strong, hqy_le3, hf_eqZ, hn1_eq2Z, hqx_ge2Z]
    have hL_alt_eq : L_alt = 2 - (qy : ℤ) := by
      dsimp only [L_alt]; rw [hbg_eq_qy]
      split_ifs with h3
      · clear * - h3 hqy_ge2; omega
      · have hdiv : (3 * qy - 4) / 3 = qy - 2 := by
          have h1 : 3 * qy - 4 = 3 * (qy - 2) + 2 := by clear * - hqy_ge2; omega
          rw [h1, Nat.mul_add_div (by decide : 0 < 3)]; rfl
        rw [hdiv]; clear * - hqy_ge2; omega
    have hag_in_Af : a_g ∈ A_f := by
      rw [hAf_rep, hag_eq_qx]; exact Multiset.mem_replicate.mpr ⟨by clear * - hAf_ge_k02; omega, rfl⟩
    have hbg_in_Bf : b_g ∈ B_f := by
      rw [hBf_rep, hbg_eq_qy]; exact Multiset.mem_replicate.mpr ⟨by clear * - hBf_ge_fk1; omega, rfl⟩
    by_cases hlt_cA1 : cB1 ≤ cA1
    · have hcA1_pos : 1 ≤ cA1 := by clear * - hlt_cA1 hn1_ge2; omega
      have h1A : 1 ∈ A := Multiset.count_pos.mp hcA1_pos
      have hA_er_sp : Multiset.replicate (cA1 - 1) 1 + Multiset.replicate (A_f.card - 1) qx = A_rem.erase 1 := by
        have h1 : A_f.erase a_g = Multiset.replicate (A_f.card - 1) qx := by
          rw [hAf_rep, hag_eq_qx]; obtain ⟨m, hm⟩ : ∃ m, A_f.card = m + 1 := ⟨A_f.card - 1, by clear * - hAf_ge_k02; omega⟩
          rw [hm, Multiset.replicate_succ, Multiset.erase_cons_head]; simp
        have h2 : (Multiset.replicate cA1 1).erase 1 = Multiset.replicate (cA1 - 1) 1 := by
          obtain ⟨m, hm⟩ : ∃ m, cA1 = m + 1 := ⟨cA1 - 1, by clear * - hcA1_pos; omega⟩
          rw [hm, Multiset.replicate_succ, Multiset.erase_cons_head]; simp
        have h3 : Multiset.replicate cA1 1 + A_f.erase a_g = A_rem := by
          dsimp only [A_rem]; rw [← hA_split_1, Multiset.erase_add_right_pos _ hag_in_Af]
        rw [← h3, Multiset.erase_add_left_pos _ (Multiset.mem_replicate.mpr ⟨by clear * - hcA1_pos; omega, rfl⟩), h1, h2]
      have hB_er_sp : Multiset.replicate cB1 1 + Multiset.replicate (B_f.card - 1) qy = B_rem := by
        have h1 : B_f.erase b_g = Multiset.replicate (B_f.card - 1) qy := by
          rw [hBf_rep, hbg_eq_qy]; obtain ⟨m, hm⟩ : ∃ m, B_f.card = m + 1 := ⟨B_f.card - 1, by clear * - hBf_ge_fk1; omega⟩
          rw [hm, Multiset.replicate_succ, Multiset.erase_cons_head]; simp
        dsimp only [B_rem]; rw [← hB_split_1, Multiset.erase_add_right_pos _ hbg_in_Bf, h1]
      set A1_w := Multiset.replicate (cA1 - 1) 1 + Multiset.replicate (k0 + 1) qx
      set B1_w := Multiset.replicate cB1 1 + Multiset.replicate (f - k0 - 1) qy
      have hA1w_le : A1_w ≤ A_rem.erase 1 := by
        rw [← hA_er_sp]; exact add_le_add le_rfl (multiset_replicate_le_of_le (by clear * - hAf_ge_k02; omega))
      have hB1w_le : B1_w ≤ B_rem := by
        rw [← hB_er_sp]; exact add_le_add le_rfl (multiset_replicate_le_of_le (by clear * - hBf_ge_fk1 hk0_lt_f; omega))
      have hA1w_sum : (B1_w.sum : ℤ) - (A1_w.sum : ℤ) = 1 - (qy : ℤ) := by
        have h1 : (A1_w.sum : ℤ) = ((cA1 - 1 : ℕ) : ℤ) + ((k0 : ℤ) + 1) * (qx : ℤ) := by
          simp only [A1_w, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
        have h2 : (B1_w.sum : ℤ) = (cB1 : ℤ) + ((f - k0 - 1 : ℕ) : ℤ) * (qy : ℤ) := by
          simp only [B1_w, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one, Nat.cast_add, Nat.cast_mul]
        have h3 : ((f - k0 - 1 : ℕ) : ℤ) * (qy : ℤ) + (qy : ℤ) = ((f - k0 : ℕ) : ℤ) * (qy : ℤ) := by
          have : ((f - k0 - 1 : ℕ) : ℤ) + 1 = ((f - k0 : ℕ) : ℤ) := by clear * - hk0_lt_f; omega
          nlinarith only [this]
        have hdres_eq : dres = (cB1 : ℤ) - ((cA1 - 1 : ℕ) : ℤ) := by dsimp only [dres, A1r_c, B1r_c]; rw [if_pos hlt_cA1, if_pos hlt_cA1]
        rw [hdres_eq] at hLk0_eq; linarith only [h1, h2, h3, hLk0_eq]
      apply hAltA; refine ⟨h1A, ?_, ?_⟩
      · set A1_u := Multiset.replicate (cA1 - 1) 1 + Multiset.replicate k0 qx
        set B1_u := Multiset.replicate cB1 1 + Multiset.replicate (f - k0) qy
        have hA1u_le : A1_u ≤ A_rem.erase 1 := by
          rw [← hA_er_sp]; exact add_le_add le_rfl (multiset_replicate_le_of_le (by clear * - hAf_ge_k02; omega))
        have hB1u_le : B1_u ≤ B_rem := by
          rw [← hB_er_sp]; exact add_le_add le_rfl (multiset_replicate_le_of_le (by clear * - hBf_ge_fk1; omega))
        have hcard_u : A1_u.card + B1_u.card = p - 2 := by
          simp only [A1_u, B1_u, Multiset.card_add, Multiset.card_replicate]
          have : A1r_c = cA1 - 1 ∧ B1r_c = cB1 := ⟨if_pos hlt_cA1, if_pos hlt_cA1⟩
          clear * - hf_eq this hk0_lt_f; omega
        have hklo_le : (p - 2) - B_rem.card ≤ A1_u.card := by
          have hBc : B1_u.card ≤ B_rem.card := Multiset.card_le_card hB1u_le
          clear * - hcard_u hBc; omega
        obtain ⟨B2_u, hBu_sp⟩ := Multiset.le_iff_exists_add.mp hB1u_le
        set d_c := A1_u.card - ((p - 2) - B_rem.card)
        rcases multiset_split_minSum A1_u ((p - 2) - B_rem.card) hklo_le with ⟨S_A, _, hSA, hSAc, _, _, _⟩
        have hSA_le : S_A ≤ A_rem.erase 1 := le_trans (by rw [hSA]; exact Multiset.le_add_right _ _) hA1u_le
        have hminA := minSum_le_submultiset_sum0 hSA_le hSAc
        have hSA_sum : S_A.sum ≤ A1_u.sum := by rw [hSA, Multiset.sum_add]; exact Nat.le_add_right _ _
        have hd_le_B2 : d_c ≤ B2_u.card := by
          have hcB := congrArg Multiset.card hBu_sp; rw [Multiset.card_add] at hcB
          clear * - hcB hcard_u hklo_le; dsimp only [d_c]; omega
        rcases multiset_split_minSum B2_u d_c hd_le_B2 with ⟨S_B, _, hSB, hSBc, _, _, _⟩
        have hB_le : B1_u + S_B ≤ B_rem := by rw [hBu_sp, hSB, ← add_assoc]; exact Multiset.le_add_right _ _
        have hB_c : (B1_u + S_B).card = (p - 2) - ((p - 2) - B_rem.card) := by
          rw [Multiset.card_add, hSBc]; have hcB := congrArg Multiset.card hBu_sp; rw [Multiset.card_add] at hcB
          clear * - hcB hcard_u hklo_le; dsimp only [d_c]; omega
        have hmaxB := submultiset_sum_le_maxSum hB_le hB_c
        have hB_sum : B1_u.sum ≤ (B1_u + S_B).sum := by (conv_rhs => rw [Multiset.sum_add]); exact Nat.le_add_right _ _
        have hB1u_diff : (B1_u.sum : ℤ) - (A1_u.sum : ℤ) = (qx : ℤ) + 1 := by
          have h1 : (A1_u.sum : ℤ) = ((cA1 - 1 : ℕ) : ℤ) + (k0 : ℤ) * (qx : ℤ) := by
            simp only [A1_u, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one, Nat.cast_add, Nat.cast_mul]
          have h2 : (B1_u.sum : ℤ) = (cB1 : ℤ) + ((f - k0 : ℕ) : ℤ) * (qy : ℤ) := by
            simp only [B1_u, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one, Nat.cast_add, Nat.cast_mul]
          have hdres_eq : dres = (cB1 : ℤ) - ((cA1 - 1 : ℕ) : ℤ) := by dsimp only [dres, A1r_c, B1r_c]; rw [if_pos hlt_cA1, if_pos hlt_cA1]
          rw [hdres_eq] at hLk0_eq; linarith only [h1, h2, hLk0_eq]
        change L_alt ≤ _; rw [hL_alt_eq]; clear * - hminA hSA_sum hmaxB hB_sum hB1u_diff hqx_ge2 hqy_ge2; omega
      · have hcard_w : A1_w.card + B1_w.card = p - 2 := by
          simp only [A1_w, B1_w, Multiset.card_add, Multiset.card_replicate]
          have : A1r_c = cA1 - 1 ∧ B1r_c = cB1 := ⟨if_pos hlt_cA1, if_pos hlt_cA1⟩
          clear * - hf_eq this hk0_lt_f; omega
        have hA1w_le_khi : A1_w.card ≤ min (A_rem.erase 1).card (p - 2) :=
          le_min (Multiset.card_le_card hA1w_le) (by clear * - hcard_w; omega)
        obtain ⟨A2_w, hAw_sp⟩ := Multiset.le_iff_exists_add.mp hA1w_le
        set d_c := min (A_rem.erase 1).card (p - 2) - A1_w.card
        have hd_le_A2 : d_c ≤ A2_w.card := by
          have hcA := congrArg Multiset.card hAw_sp; rw [Multiset.card_add] at hcA
          clear * - hcA hA1w_le_khi; dsimp only [d_c]; omega
        rcases multiset_split_minSum A2_w d_c hd_le_A2 with ⟨S_A, _, hSA, hSAc, _, _, _⟩
        have hA_le : A1_w + S_A ≤ A_rem.erase 1 := by rw [hAw_sp, hSA, ← add_assoc]; exact Multiset.le_add_right _ _
        have hA_c : (A1_w + S_A).card = min (A_rem.erase 1).card (p - 2) := by
          rw [Multiset.card_add, hSAc]; clear * - hA1w_le_khi; dsimp only [d_c]; omega
        have hmaxA := submultiset_sum_le_maxSum hA_le hA_c
        have hB_k : (p - 2) - min (A_rem.erase 1).card (p - 2) ≤ B1_w.card := by clear * - hcard_w hA1w_le_khi; omega
        rcases multiset_split_minSum B1_w ((p - 2) - min (A_rem.erase 1).card (p - 2)) hB_k with ⟨S_B, _, hSB, hSBc, _, _, _⟩
        have hSB_le : S_B ≤ B_rem := le_trans (by rw [hSB]; exact Multiset.le_add_right _ _) hB1w_le
        have hminB := minSum_le_submultiset_sum0 hSB_le hSBc
        have hSB_sum : S_B.sum ≤ B1_w.sum := by rw [hSB, Multiset.sum_add]; exact Nat.le_add_right _ _
        have hA_sum : A1_w.sum ≤ (A1_w + S_A).sum := by (conv_rhs => rw [Multiset.sum_add]); exact Nat.le_add_right _ _
        rw [hag_eq_qx]; clear * - hmaxA hminB hSB_sum hA_sum hA1w_sum hqx_ge2 hqy_ge2; omega
    · have hcB1_pos : 1 ≤ cB1 := by clear * - hlt_cA1 hn1_ge2; omega
      have h1B : 1 ∈ B_sc := Multiset.count_pos.mp hcB1_pos
      have hA_er_sp : Multiset.replicate cA1 1 + Multiset.replicate (A_f.card - 1) qx = A_rem := by
        have h1 : A_f.erase a_g = Multiset.replicate (A_f.card - 1) qx := by
          rw [hAf_rep, hag_eq_qx]; obtain ⟨m, hm⟩ : ∃ m, A_f.card = m + 1 := ⟨A_f.card - 1, by clear * - hAf_ge_k02; omega⟩
          rw [hm, Multiset.replicate_succ, Multiset.erase_cons_head]; simp
        dsimp only [A_rem]; rw [← hA_split_1, Multiset.erase_add_right_pos _ hag_in_Af, h1]
      have hB_er_sp : Multiset.replicate (cB1 - 1) 1 + Multiset.replicate (B_f.card - 1) qy = B_rem.erase 1 := by
        have h1 : B_f.erase b_g = Multiset.replicate (B_f.card - 1) qy := by
          rw [hBf_rep, hbg_eq_qy]; obtain ⟨m, hm⟩ : ∃ m, B_f.card = m + 1 := ⟨B_f.card - 1, by clear * - hBf_ge_fk1; omega⟩
          rw [hm, Multiset.replicate_succ, Multiset.erase_cons_head]; simp
        have h2 : (Multiset.replicate cB1 1).erase 1 = Multiset.replicate (cB1 - 1) 1 := by
          obtain ⟨m, hm⟩ : ∃ m, cB1 = m + 1 := ⟨cB1 - 1, by clear * - hcB1_pos; omega⟩
          rw [hm, Multiset.replicate_succ, Multiset.erase_cons_head]; simp
        have h3 : Multiset.replicate cB1 1 + B_f.erase b_g = B_rem := by
          dsimp only [B_rem]; rw [← hB_split_1, Multiset.erase_add_right_pos _ hbg_in_Bf]
        rw [← h3, Multiset.erase_add_left_pos _ (Multiset.mem_replicate.mpr ⟨by clear * - hcB1_pos; omega, rfl⟩), h1, h2]
      set A1_w := Multiset.replicate cA1 1 + Multiset.replicate (k0 + 1) qx
      set B1_w := Multiset.replicate (cB1 - 1) 1 + Multiset.replicate (f - k0 - 1) qy
      have hA1w_le : A1_w ≤ A_rem := by
        rw [← hA_er_sp]; exact add_le_add le_rfl (multiset_replicate_le_of_le (by clear * - hAf_ge_k02; omega))
      have hB1w_le : B1_w ≤ B_rem.erase 1 := by
        rw [← hB_er_sp]; exact add_le_add le_rfl (multiset_replicate_le_of_le (by clear * - hBf_ge_fk1 hk0_lt_f; omega))
      have hA1w_sum : (B1_w.sum : ℤ) - (A1_w.sum : ℤ) = 1 - (qy : ℤ) := by
        have h1 : (A1_w.sum : ℤ) = (cA1 : ℤ) + ((k0 : ℤ) + 1) * (qx : ℤ) := by
          simp only [A1_w, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
        have h2 : (B1_w.sum : ℤ) = ((cB1 - 1 : ℕ) : ℤ) + ((f - k0 - 1 : ℕ) : ℤ) * (qy : ℤ) := by
          simp only [B1_w, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one, Nat.cast_add, Nat.cast_mul]
        have h3 : ((f - k0 - 1 : ℕ) : ℤ) * (qy : ℤ) + (qy : ℤ) = ((f - k0 : ℕ) : ℤ) * (qy : ℤ) := by
          have : ((f - k0 - 1 : ℕ) : ℤ) + 1 = ((f - k0 : ℕ) : ℤ) := by clear * - hk0_lt_f; omega
          nlinarith only [this]
        have hdres_eq : dres = ((cB1 - 1 : ℕ) : ℤ) - (cA1 : ℤ) := by dsimp only [dres, A1r_c, B1r_c]; rw [if_neg hlt_cA1, if_neg hlt_cA1]
        rw [hdres_eq] at hLk0_eq; linarith only [h1, h2, h3, hLk0_eq]
      apply hAltB; refine ⟨h1B, ?_, ?_⟩
      · set A1_u := Multiset.replicate cA1 1 + Multiset.replicate k0 qx
        set B1_u := Multiset.replicate (cB1 - 1) 1 + Multiset.replicate (f - k0) qy
        have hA1u_le : A1_u ≤ A_rem := by
          rw [← hA_er_sp]; exact add_le_add le_rfl (multiset_replicate_le_of_le (by clear * - hAf_ge_k02; omega))
        have hB1u_le : B1_u ≤ B_rem.erase 1 := by
          rw [← hB_er_sp]; exact add_le_add le_rfl (multiset_replicate_le_of_le (by clear * - hBf_ge_fk1; omega))
        have hcard_u : A1_u.card + B1_u.card = p - 2 := by
          simp only [A1_u, B1_u, Multiset.card_add, Multiset.card_replicate]
          have : A1r_c = cA1 ∧ B1r_c = cB1 - 1 := ⟨if_neg hlt_cA1, if_neg hlt_cA1⟩
          clear * - hf_eq this hk0_lt_f; omega
        have hklo_le : (p - 2) - (B_rem.erase 1).card ≤ A1_u.card := by
          have hBc : B1_u.card ≤ (B_rem.erase 1).card := Multiset.card_le_card hB1u_le
          clear * - hcard_u hBc; omega
        obtain ⟨B2_u, hBu_sp⟩ := Multiset.le_iff_exists_add.mp hB1u_le
        set d_c := A1_u.card - ((p - 2) - (B_rem.erase 1).card)
        rcases multiset_split_minSum A1_u ((p - 2) - (B_rem.erase 1).card) hklo_le with ⟨S_A, _, hSA, hSAc, _, _, _⟩
        have hSA_le : S_A ≤ A_rem := le_trans (by rw [hSA]; exact Multiset.le_add_right _ _) hA1u_le
        have hminA := minSum_le_submultiset_sum0 hSA_le hSAc
        have hSA_sum : S_A.sum ≤ A1_u.sum := by rw [hSA, Multiset.sum_add]; exact Nat.le_add_right _ _
        have hd_le_B2 : d_c ≤ B2_u.card := by
          have hcB := congrArg Multiset.card hBu_sp; rw [Multiset.card_add] at hcB
          clear * - hcB hcard_u hklo_le; dsimp only [d_c]; omega
        rcases multiset_split_minSum B2_u d_c hd_le_B2 with ⟨S_B, _, hSB, hSBc, _, _, _⟩
        have hB_le : B1_u + S_B ≤ B_rem.erase 1 := by rw [hBu_sp, hSB, ← add_assoc]; exact Multiset.le_add_right _ _
        have hB_c : (B1_u + S_B).card = (p - 2) - ((p - 2) - (B_rem.erase 1).card) := by
          rw [Multiset.card_add, hSBc]; have hcB := congrArg Multiset.card hBu_sp; rw [Multiset.card_add] at hcB
          clear * - hcB hcard_u hklo_le; dsimp only [d_c]; omega
        have hmaxB := submultiset_sum_le_maxSum hB_le hB_c
        have hB_sum : B1_u.sum ≤ (B1_u + S_B).sum := by (conv_rhs => rw [Multiset.sum_add]); exact Nat.le_add_right _ _
        have hB1u_diff : (B1_u.sum : ℤ) - (A1_u.sum : ℤ) = (qx : ℤ) + 1 := by
          have h1 : (A1_u.sum : ℤ) = (cA1 : ℤ) + (k0 : ℤ) * (qx : ℤ) := by
            simp only [A1_u, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one, Nat.cast_add, Nat.cast_mul]
          have h2 : (B1_u.sum : ℤ) = ((cB1 - 1 : ℕ) : ℤ) + ((f - k0 : ℕ) : ℤ) * (qy : ℤ) := by
            simp only [B1_u, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one, Nat.cast_add, Nat.cast_mul]
          have hdres_eq : dres = ((cB1 - 1 : ℕ) : ℤ) - (cA1 : ℤ) := by dsimp only [dres, A1r_c, B1r_c]; rw [if_neg hlt_cA1, if_neg hlt_cA1]
          rw [hdres_eq] at hLk0_eq; linarith only [h1, h2, hLk0_eq]
        change L_alt ≤ _; rw [hL_alt_eq]; clear * - hminA hSA_sum hmaxB hB_sum hB1u_diff hqx_ge2 hqy_ge2; omega
      · have hcard_w : A1_w.card + B1_w.card = p - 2 := by
          simp only [A1_w, B1_w, Multiset.card_add, Multiset.card_replicate]
          have : A1r_c = cA1 ∧ B1r_c = cB1 - 1 := ⟨if_neg hlt_cA1, if_neg hlt_cA1⟩
          clear * - hf_eq this hk0_lt_f; omega
        have hA1w_le_khi : A1_w.card ≤ min A_rem.card (p - 2) :=
          le_min (Multiset.card_le_card hA1w_le) (by clear * - hcard_w; omega)
        obtain ⟨A2_w, hAw_sp⟩ := Multiset.le_iff_exists_add.mp hA1w_le
        set d_c := min A_rem.card (p - 2) - A1_w.card
        have hd_le_A2 : d_c ≤ A2_w.card := by
          have hcA := congrArg Multiset.card hAw_sp; rw [Multiset.card_add] at hcA
          clear * - hcA hA1w_le_khi; dsimp only [d_c]; omega
        rcases multiset_split_minSum A2_w d_c hd_le_A2 with ⟨S_A, _, hSA, hSAc, _, _, _⟩
        have hA_le : A1_w + S_A ≤ A_rem := by rw [hAw_sp, hSA, ← add_assoc]; exact Multiset.le_add_right _ _
        have hA_c : (A1_w + S_A).card = min A_rem.card (p - 2) := by
          rw [Multiset.card_add, hSAc]; clear * - hA1w_le_khi; dsimp only [d_c]; omega
        have hmaxA := submultiset_sum_le_maxSum hA_le hA_c
        have hB_k : (p - 2) - min A_rem.card (p - 2) ≤ B1_w.card := by clear * - hcard_w hA1w_le_khi; omega
        rcases multiset_split_minSum B1_w ((p - 2) - min A_rem.card (p - 2)) hB_k with ⟨S_B, _, hSB, hSBc, _, _, _⟩
        have hSB_le : S_B ≤ B_rem.erase 1 := le_trans (by rw [hSB]; exact Multiset.le_add_right _ _) hB1w_le
        have hminB := minSum_le_submultiset_sum0 hSB_le hSBc
        have hSB_sum : S_B.sum ≤ B1_w.sum := by rw [hSB, Multiset.sum_add]; exact Nat.le_add_right _ _
        have hA_sum : A1_w.sum ≤ (A1_w + S_A).sum := by (conv_rhs => rw [Multiset.sum_add]); exact Nat.le_add_right _ _
        rw [hag_eq_qx]; clear * - hmaxA hminB hSB_sum hA_sum hA1w_sum hqx_ge2 hqy_ge2; omega

/-- Stratum 2 case `1 ≤ n1 ≤ p - 1`: tries stars, `all_r`, `r = 3 ∧ J1/J2`, `Alt-XY(A/B)`, then
    runs balanced-1 `M1`, proving bounds & `n1 = 1` on jump from `¬ Alt-XY`, and resolving ties
    via `h3_s2_n1_break_tie`. -/

private lemma h3_s2_n1_le_core {d p q s mx my r : ℕ} {X Y A B_sc : Multiset ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hr3 : 3 ≤ r) (hr_odd : Odd r) (hmx3 : 3 ≤ mx) (hmy3 : 3 ≤ my)
    (hX_sum : X.sum = d) (hY_sum : Y.sum = d) (hXY_pq : X.card + Y.card = p + q)
    (hX_eq : X = mx ::ₘ 2 ::ₘ A.map (r * ·)) (hY_eq : Y = my ::ₘ B_sc.map (r * ·))
    (hA_card : 2 ≤ A.card) (hB_card : 3 ≤ B_sc.card)
    (hA_pos : ∀ a ∈ A, 1 ≤ a) (hB_pos : ∀ b ∈ B_sc, 1 ≤ b)
    (hA_le_mx : ∀ a ∈ A, r * a ≤ mx) (hB_le_my : ∀ b ∈ B_sc, r * b ≤ my)
    (hn1_pos : 1 ≤ A.count 1 + B_sc.count 1) (hn1_le : A.count 1 + B_sc.count 1 ≤ p - 1)
    (hnot_tie : ¬ (∃ A1r A1f A2r A2f B1r B1f B2r B2f : Multiset ℕ,
      (A1r + A1f) + (A2r + A2f) = A ∧ (B1r + B1f) + (B2r + B2f) = B_sc ∧
      (∀ x ∈ A1r, x = 1) ∧ (∀ y ∈ B1r, y = 1) ∧ A2r + B2r = {1} ∧
      (∀ x ∈ A1f, 2 ≤ x) ∧ (∀ x ∈ A2f, 2 ≤ x) ∧ (∀ y ∈ B1f, 2 ≤ y) ∧ (∀ y ∈ B2f, 2 ≤ y) ∧
      (A1r + A1f).card + (B1r + B1f).card = p - 2 ∧ (A2r + A2f).sum = (B2r + B2f).sum))
    (hnot_all1 : ¬ ((∀ a ∈ A, a = 1) ∧ (∀ b ∈ B_sc, b = 1)))
    (hnot_J1 : ¬ (r = 3 ∧ (∀ a ∈ A, a = 1) ∧ ∃ bg, 2 ≤ bg ∧ ∀ b ∈ B_sc, b = bg))
    (hnot_J2 : ¬ (r = 3 ∧ (∃ ag, 2 ≤ ag ∧ ∀ a ∈ A, a = ag) ∧ (∀ b ∈ B_sc, b = 1)))
    (hnot_Alt : ¬ (∃ a_g b_g : ℕ, ∃ A_f A_r B_f B_r : Multiset ℕ,
      a_g ∈ A ∧ (∀ a ∈ A, a ≤ a_g) ∧ b_g ∈ B_sc ∧ (∀ b ∈ B_sc, b ≤ b_g) ∧
      A_f + A_r = A.erase a_g ∧ B_f + B_r = B_sc.erase b_g ∧ A_r + B_r = {1} ∧
      (if r * b_g = 3 then (1 : ℤ) else -(((r * b_g - 4) / r : ℕ) : ℤ)) ≤
        (((B_f.sort (· ≤ ·)).drop ((B_f.sort (· ≤ ·)).length - ((p - 2) - ((p - 2) - B_f.card)))).sum : ℤ) -
        (((A_f.sort (· ≤ ·)).take ((p - 2) - B_f.card)).sum : ℤ) ∧
      (((B_f.sort (· ≤ ·)).take ((p - 2) - min A_f.card (p - 2))).sum : ℤ) -
        (((A_f.sort (· ≤ ·)).drop ((A_f.sort (· ≤ ·)).length - min A_f.card (p - 2))).sum : ℤ) ≤ (a_g : ℤ))) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = X ∧ fullCycleType z = Y ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hmap_sum : ∀ S : Multiset ℕ, (S.map (r * ·)).sum = r * S.sum := fun S => by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih, mul_add]
  have hXc : X.card = A.card + 2 := by rw [hX_eq]; simp
  have hYc : Y.card = B_sc.card + 1 := by rw [hY_eq]; simp
  have hXs : X.sum = mx + 2 + r * A.sum := by rw [hX_eq]; simp [hmap_sum]; ring
  have hYs : Y.sum = my + r * B_sc.sum := by rw [hY_eq]; simp [hmap_sum]
  have hsum_eq : mx + 2 + r * A.sum = my + r * B_sc.sum := by rw [← hXs, ← hYs, hX_sum, hY_sum]
  have hAB_sum_card : A.card + B_sc.card = p + q - 3 := by clear * - hXc hYc hXY_pq hp4; omega
  have hA_ne : A ≠ 0 := Multiset.card_pos.mp (by clear * - hA_card; omega)
  have hB_ne : B_sc ≠ 0 := Multiset.card_pos.mp (by clear * - hB_card; omega)
  obtain ⟨a_g, ha_g, hA_le_ag⟩ := multiset_exists_max hA_ne
  obtain ⟨b_g, hb_g, hB_le_bg⟩ := multiset_exists_max hB_ne
  have hag1 : 1 ≤ a_g := hA_pos a_g ha_g
  have hbg1 : 1 ≤ b_g := hB_pos b_g hb_g
  have hmx_r : r ≤ mx := le_trans (by have := Nat.mul_le_mul_left r hag1; simpa using this) (hA_le_mx a_g ha_g)
  have hmy_r : r ≤ my := le_trans (by have := Nat.mul_le_mul_left r hbg1; simpa using this) (hB_le_my b_g hb_g)
  -- Discharge `a_g = 1 ∧ b_g = 1`, `r = 3 ∧ J1`, `r = 3 ∧ J2`
  have hall1 : ¬ (a_g = 1 ∧ b_g = 1) := fun h =>
    hnot_all1 ⟨fun a ha => le_antisymm (h.1 ▸ hA_le_ag a ha) (hA_pos a ha),
               fun b hb => le_antisymm (h.2 ▸ hB_le_bg b hb) (hB_pos b hb)⟩
  have hJ1 : ¬ (r = 3 ∧ (∀ a ∈ A, a = 1) ∧ 2 ≤ b_g ∧ (∀ b ∈ B_sc, b = b_g)) :=
    fun ⟨hr3_eq, hA1, hbg2, hBconst⟩ => hnot_J1 ⟨hr3_eq, hA1, b_g, hbg2, hBconst⟩
  have hJ2 : ¬ (r = 3 ∧ 2 ≤ a_g ∧ (∀ a ∈ A, a = a_g) ∧ (∀ b ∈ B_sc, b = 1)) :=
    fun ⟨hr3_eq, hag2, hAconst, hB1⟩ => hnot_J2 ⟨hr3_eq, ⟨a_g, hag2, hAconst⟩, hB1⟩
  -- Helper lemmas for `Alt-XY` bounds
  set A_rem := A.erase a_g
  set B_rem := B_sc.erase b_g
  have h1_Arem : 1 ∈ A → 1 ∈ A_rem := fun h1A => by
    by_cases hag_eq : a_g = 1
    · have hAll : ∀ a ∈ A, a = 1 := fun a ha => le_antisymm (hag_eq ▸ hA_le_ag a ha) (hA_pos a ha)
      have hne : A_rem ≠ 0 := Multiset.card_pos.mp (by rw [Multiset.card_erase_of_mem ha_g, Nat.pred_eq_sub_one]; clear * - hA_card; omega)
      rcases Multiset.exists_mem_of_ne_zero hne with ⟨a, ha⟩; rwa [hAll a (Multiset.mem_of_mem_erase ha)] at ha
    · exact (Multiset.mem_erase_of_ne (Ne.symm hag_eq)).mpr h1A
  have h1_Brem : 1 ∈ B_sc → 1 ∈ B_rem := fun h1B => by
    by_cases hbg_eq : b_g = 1
    · have hAll : ∀ b ∈ B_sc, b = 1 := fun b hb => le_antisymm (hbg_eq ▸ hB_le_bg b hb) (hB_pos b hb)
      have hne : B_rem ≠ 0 := Multiset.card_pos.mp (by rw [Multiset.card_erase_of_mem hb_g, Nat.pred_eq_sub_one]; clear * - hB_card; omega)
      rcases Multiset.exists_mem_of_ne_zero hne with ⟨b, hb⟩; rwa [hAll b (Multiset.mem_of_mem_erase hb)] at hb
    · exact (Multiset.mem_erase_of_ne (Ne.symm hbg_eq)).mpr h1B
  set L_alt : ℤ := if r * b_g = 3 then 1 else -(((r * b_g - 4) / r : ℕ) : ℤ)
  have hL_le1 : L_alt ≤ 1 := by
    dsimp only [L_alt]; split_ifs
    · exact le_rfl
    · exact le_trans (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg _)) (by decide)
  have hL_bg2 : L_alt + (b_g : ℤ) ≤ 2 := by
    dsimp only [L_alt]; split_ifs with h3
    · have hbg_eq1 : b_g = 1 := by
        by_contra hne; have h2 : 2 ≤ b_g := by clear * - hbg1 hne; omega
        have h6 := Nat.mul_le_mul hr3 h2; clear * - h3 h6; omega
      rw [hbg_eq1]; clear * -; omega
    · by_cases hbg2 : 2 ≤ b_g
      · have h1 : r * (b_g - 2) ≤ r * b_g - 4 := by
          have h2 : r * (b_g - 2) + 2 * r = r * b_g := by
            have : (b_g - 2) + 2 = b_g := by clear * - hbg2; omega
            calc r * (b_g - 2) + 2 * r = r * ((b_g - 2) + 2) := by ring
              _ = r * b_g := by rw [this]
          clear * - h2 hr3; omega
        have h2 : b_g - 2 ≤ (r * b_g - 4) / r := by
          have := Nat.div_le_div_right (c := r) h1
          rwa [Nat.mul_div_cancel_left _ (by clear * - hr3; omega)] at this
        have h2Z : ((b_g - 2 : ℕ) : ℤ) ≤ (((r * b_g - 4) / r : ℕ) : ℤ) := by exact_mod_cast h2
        clear * - h2Z hbg2; omega
      · have hbg_eq1 : b_g = 1 := by clear * - hbg1 hbg2; omega
        have h0 : (0 : ℤ) ≤ (((r * 1 - 4) / r : ℕ) : ℤ) := Nat.cast_nonneg _
        rw [hbg_eq1]; simp only [Nat.cast_one]; linarith only [h0]
  -- Try `Alt-XY(A_r = {1})` and `Alt-XY(B_r = {1})` first!
  by_cases hAltA : 1 ∈ A ∧
      L_alt ≤ (maxSum (B_rem.sort (· ≤ ·)) ((p - 2) - ((p - 2) - B_rem.card)) : ℤ) -
        (minSum ((A_rem.erase 1).sort (· ≤ ·)) ((p - 2) - B_rem.card) : ℤ) ∧
      (minSum (B_rem.sort (· ≤ ·)) ((p - 2) - min (A_rem.erase 1).card (p - 2)) : ℤ) -
        (maxSum ((A_rem.erase 1).sort (· ≤ ·)) (min (A_rem.erase 1).card (p - 2)) : ℤ) ≤ (a_g : ℤ)
  · exfalso
    exact hnot_Alt ⟨a_g, b_g, A_rem.erase 1, {1}, B_rem, 0, ha_g, hA_le_ag, hb_g, hB_le_bg,
      by rw [add_comm, Multiset.singleton_add, Multiset.cons_erase (h1_Arem hAltA.1)],
      add_zero _, add_zero _, by simpa [minSum, maxSum, L_alt] using hAltA.2.1,
      by simpa [minSum, maxSum] using hAltA.2.2⟩
  by_cases hAltB : 1 ∈ B_sc ∧
      L_alt ≤ (maxSum ((B_rem.erase 1).sort (· ≤ ·)) ((p - 2) - ((p - 2) - (B_rem.erase 1).card)) : ℤ) -
        (minSum (A_rem.sort (· ≤ ·)) ((p - 2) - (B_rem.erase 1).card) : ℤ) ∧
      (minSum ((B_rem.erase 1).sort (· ≤ ·)) ((p - 2) - min A_rem.card (p - 2)) : ℤ) -
        (maxSum (A_rem.sort (· ≤ ·)) (min A_rem.card (p - 2)) : ℤ) ≤ (a_g : ℤ)
  · exfalso
    exact hnot_Alt ⟨a_g, b_g, A_rem, 0, B_rem.erase 1, {1}, ha_g, hA_le_ag, hb_g, hB_le_bg,
      add_zero _, by rw [add_comm, Multiset.singleton_add, Multiset.cons_erase (h1_Brem hAltB.1)],
      zero_add _, by simpa [minSum, maxSum, L_alt] using hAltB.2.1,
      by simpa [minSum, maxSum] using hAltB.2.2⟩
  clear hnot_all1 hnot_J1 hnot_J2 hnot_Alt
  -- Balanced 1-reservation in `M1`:
  set cA1 := A.count 1; set cB1 := B_sc.count 1
  set A_f := A.filter (2 ≤ ·); set B_f := B_sc.filter (2 ≤ ·)
  have hA_split_1 : Multiset.replicate cA1 1 + A_f = A := by
    have h1 := Multiset.filter_add_not (fun x : ℕ => x = 1) A
    have hfl1 : A.filter (fun x => x = 1) = Multiset.replicate cA1 1 :=
      Multiset.eq_replicate.mpr ⟨by simp [cA1, Multiset.count_eq_card_filter_eq, eq_comm], fun x hx => (Multiset.mem_filter.mp hx).2⟩
    have hfl2 : A.filter (fun x => ¬ x = 1) = A_f := by
      refine Multiset.filter_congr fun x hx => ?_
      have := hA_pos x hx; constructor <;> (intro h; clear * - this h; omega)
    rw [hfl1, hfl2] at h1; exact h1
  have hB_split_1 : Multiset.replicate cB1 1 + B_f = B_sc := by
    have h1 := Multiset.filter_add_not (fun y : ℕ => y = 1) B_sc
    have hfl1 : B_sc.filter (fun y => y = 1) = Multiset.replicate cB1 1 :=
      Multiset.eq_replicate.mpr ⟨by simp [cB1, Multiset.count_eq_card_filter_eq, eq_comm], fun y hy => (Multiset.mem_filter.mp hy).2⟩
    have hfl2 : B_sc.filter (fun y => ¬ y = 1) = B_f := by
      refine Multiset.filter_congr fun y hy => ?_
      have := hB_pos y hy; constructor <;> (intro h; clear * - this h; omega)
    rw [hfl1, hfl2] at h1; exact h1
  have hA_card_sp : cA1 + A_f.card = A.card := by
    have := congrArg Multiset.card hA_split_1; simpa using this
  have hB_card_sp : cB1 + B_f.card = B_sc.card := by
    have := congrArg Multiset.card hB_split_1; simpa using this
  have hA_sum_sp : cA1 + A_f.sum = A.sum := by
    have := congrArg Multiset.sum hA_split_1; simpa using this
  have hB_sum_sp : cB1 + B_f.sum = B_sc.sum := by
    have := congrArg Multiset.sum hB_split_1; simpa using this
  have hAf_ge2 : ∀ a ∈ A_f, 2 ≤ a := fun a ha => (Multiset.mem_filter.mp ha).2
  have hBf_ge2 : ∀ b ∈ B_f, 2 ≤ b := fun b hb => (Multiset.mem_filter.mp hb).2
  set A1r_c : ℕ := if cB1 ≤ cA1 then cA1 - 1 else cA1
  set B1r_c : ℕ := if cB1 ≤ cA1 then cB1 else cB1 - 1
  set A2r_c : ℕ := if cB1 ≤ cA1 then 1 else 0
  set B2r_c : ℕ := if cB1 ≤ cA1 then 0 else 1
  set A1r := Multiset.replicate A1r_c 1
  set B1r := Multiset.replicate B1r_c 1
  set A2r := Multiset.replicate A2r_c 1
  set B2r := Multiset.replicate B2r_c 1
  have hA12r : A1r + A2r = Multiset.replicate cA1 1 := by
    rw [← Multiset.replicate_add]; congr 1; dsimp only [A1r_c, A2r_c]; split_ifs with h_if <;> (clear * - h_if hn1_pos; omega)
  have hB12r : B1r + B2r = Multiset.replicate cB1 1 := by
    rw [← Multiset.replicate_add]; congr 1; dsimp only [B1r_c, B2r_c]; split_ifs with h_if <;> (clear * - h_if hn1_pos; omega)
  have h2r_1 : A2r + B2r = {1} := by
    rw [← Multiset.replicate_add]; dsimp only [A2r_c, B2r_c]; split_ifs <;> simp
  set f : ℕ := p - 1 - (cA1 + cB1)
  have hf_eq : A1r_c + B1r_c + f = p - 2 := by
    dsimp only [A1r_c, B1r_c, f]; split_ifs with h_if <;> (clear * - h_if hn1_pos hn1_le hp4; omega)
  set dres : ℤ := (B1r_c : ℤ) - (A1r_c : ℤ)
  set qx : ℕ := mx / r
  set qy : ℕ := my / r
  set U_mx : ℤ := (qx : ℤ)
  set L_my : ℤ := if my = 3 then 1 else -(((my - 4) / r : ℕ) : ℤ)
  have hqx_ge1 : 1 ≤ qx := by
    have := Nat.div_le_div_right (c := r) hmx_r; rwa [Nat.div_self (by clear * - hr3; omega)] at this
  have hqy_ge1 : 1 ≤ qy := by
    have := Nat.div_le_div_right (c := r) hmy_r; rwa [Nat.div_self (by clear * - hr3; omega)] at this
  have hqx_ge_ag : a_g ≤ qx := by
    have := Nat.div_le_div_right (c := r) (hA_le_mx a_g ha_g)
    rwa [Nat.mul_div_cancel_left a_g (by clear * - hr3; omega)] at this
  have hqy_ge_bg : b_g ≤ qy := by
    have := Nat.div_le_div_right (c := r) (hB_le_my b_g hb_g)
    rwa [Nat.mul_div_cancel_left b_g (by clear * - hr3; omega)] at this
  have hLmy_bd : (qy : ℤ) - 2 ≤ -L_my := by
    dsimp only [L_my]; split_ifs with h3
    · have hr_eq3 : r = 3 := by clear * - hr3 hmy_r h3; omega
      have : qy = 1 := by dsimp only [qy]; rw [h3, hr_eq3]
      rw [this]; clear * -; omega
    · by_cases hqy2 : 2 ≤ qy
      · have h1 : r * (qy - 2) ≤ my - 4 := by
          have h2 : r * qy ≤ my := Nat.mul_div_le my r
          have h3' : r * (qy - 2) + 2 * r = r * qy := by
            have : (qy - 2) + 2 = qy := by clear * - hqy2; omega
            calc r * (qy - 2) + 2 * r = r * ((qy - 2) + 2) := by ring
              _ = r * qy := by rw [this]
          clear * - h2 h3' hr3; omega
        have h2 : qy - 2 ≤ (my - 4) / r := by
          have := Nat.div_le_div_right (c := r) h1
          rwa [Nat.mul_div_cancel_left _ (by clear * - hr3; omega)] at this
        have h2Z : ((qy - 2 : ℕ) : ℤ) ≤ (((my - 4) / r : ℕ) : ℤ) := by exact_mod_cast h2
        clear * - h2Z hqy2; omega
      · have hqy1 : qy = 1 := by clear * - hqy_ge1 hqy2; omega
        have h0 : (0 : ℤ) ≤ (((my - 4) / r : ℕ) : ℤ) := Nat.cast_nonneg _
        rw [hqy1]; simp only [Nat.cast_one, neg_neg]; linarith only [h0]
  have hLmy_le1 : L_my ≤ 1 := by
    dsimp only [L_my]; split_ifs
    · exact le_rfl
    · exact le_trans (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg _)) (by decide)
  have hLmy_to_r : ∀ D : ℤ, L_my ≤ D → (4 : ℤ) - (my : ℤ) ≤ (r : ℤ) * D := by
    intro D hLD
    have hr3Z : (3 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr3
    dsimp only [L_my] at hLD; split_ifs at hLD with h3
    · rw [h3]; simp only [Nat.cast_ofNat]; nlinarith only [hLD, hr3Z]
    · have h4 : 4 ≤ my := by clear * - hmy3 h3; omega
      have hmul : r * ((my - 4) / r) ≤ my - 4 := Nat.mul_div_le _ _
      have hmulZ : (r : ℤ) * (((my - 4) / r : ℕ) : ℤ) ≤ (my : ℤ) - 4 := by
        have h1 : ((r * ((my - 4) / r) : ℕ) : ℤ) ≤ ((my - 4 : ℕ) : ℤ) := by exact_mod_cast hmul
        rw [Nat.cast_mul] at h1; clear * - h1 h4; omega
      nlinarith only [hLD, hmulZ, hr3Z]
  have hUmx_to_r : ∀ D : ℤ, D ≤ U_mx → (r : ℤ) * D ≤ (mx : ℤ) := fun D hDU => by
    have hr3Z : (3 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr3
    have hmul : r * qx ≤ mx := Nat.mul_div_le mx r
    have hmulZ : (r : ℤ) * (qx : ℤ) ≤ (mx : ℤ) := by exact_mod_cast hmul
    nlinarith only [hDU, hmulZ, hr3Z]
  have hUmx_ge_diff : (B_sc.sum : ℤ) - (A.sum : ℤ) ≤ U_mx := by
    have hr3Z : (3 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr3
    have h1 : (r : ℤ) * ((B_sc.sum : ℤ) - (A.sum : ℤ)) ≤ (mx : ℤ) - 1 := by
      have hsumZ : (mx : ℤ) + 2 + (r : ℤ) * (A.sum : ℤ) = (my : ℤ) + (r : ℤ) * (B_sc.sum : ℤ) := by
        exact_mod_cast hsum_eq
      have hmy3Z : (3 : ℤ) ≤ (my : ℤ) := by exact_mod_cast hmy3
      linarith only [hsumZ, hmy3Z]
    have hdiv := Nat.div_add_mod mx r
    have hmod := Nat.mod_lt mx (by clear * - hr3; omega : 0 < r)
    have hmx_lt : (mx : ℤ) < (r : ℤ) * ((qx : ℤ) + 1) := by
      have : mx < r * (qx + 1) := by dsimp only [qx]; rw [mul_add, mul_one]; clear * - hdiv hmod; omega
      exact_mod_cast this
    nlinarith only [h1, hmx_lt, hr3Z]
  set La := A_f.sort (· ≤ ·); set Lb := B_f.sort (· ≤ ·)
  have hLa_len : La.length = A_f.card := Multiset.length_sort _
  have hLb_len : Lb.length = B_f.card := Multiset.length_sort _
  have hLa_pw : La.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hLb_pw : Lb.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hLa_coe : (La : Multiset ℕ) = A_f := Multiset.sort_eq _ _
  have hLb_coe : (Lb : Multiset ℕ) = B_f := Multiset.sort_eq _ _
  have hAf_le_qx : ∀ a ∈ La, 2 ≤ a ∧ a ≤ qx := fun a ha => by
    have ha' : a ∈ A_f := (Multiset.mem_sort _).mp ha
    have haA : a ∈ A := by rw [← hA_split_1]; exact Multiset.mem_add.mpr (Or.inr ha')
    exact ⟨hAf_ge2 a ha', le_trans (hA_le_ag a haA) hqx_ge_ag⟩
  have hBf_le_qy : ∀ b ∈ Lb, 2 ≤ b ∧ b ≤ qy := fun b hb => by
    have hb' : b ∈ B_f := (Multiset.mem_sort _).mp hb
    have hbB : b ∈ B_sc := by rw [← hB_split_1]; exact Multiset.mem_add.mpr (Or.inr hb')
    exact ⟨hBf_ge2 b hb', le_trans (hB_le_bg b hbB) hqy_ge_bg⟩
  have hGb : maxGapOk (qx - 2) La := maxGapOk_of_bounds (fun x hx => (hAf_le_qx x hx).1) (fun x hx => (hAf_le_qx x hx).2)
  have hGc : maxGapOk (qy - 2) Lb := maxGapOk_of_bounds (fun y hy => (hBf_le_qy y hy).1) (fun y hy => (hBf_le_qy y hy).2)
  have hf_le : f ≤ La.length + Lb.length := by
    rw [hLa_len, hLb_len]; clear * - hA_card_sp hB_card_sp hAB_sum_card hpq hp4 hn1_pos hn1_le; dsimp only [f]; omega
  -- Prove `M1` upper endpoint `L_M1(k_hi) ≤ U_mx` (else `Alt-XY` already held!)
  have hM1_L_hi : dres + (minSum Lb (f - min La.length f) : ℤ) - (maxSum La (min La.length f) : ℤ) ≤ U_mx := by
    by_contra hHI; push Not at hHI
    by_cases hAf_le_f : A_f.card ≤ f
    · -- `|A_f| ≤ f`: `A2.sum ≤ 1 < 2 ≤ B2.sum`, so `L_M1(k_hi) < B_sc.sum - A.sum ≤ U_mx`, contradiction!
      rw [hLa_len, min_eq_left hAf_le_f] at hHI
      have hmaxA : maxSum La A_f.card = A_f.sum := by
        rcases multiset_split_maxSum A_f A_f.card le_rfl with ⟨S, R, hsp, hSc, hSs, _, _⟩
        have hR0 : R = 0 := Multiset.card_eq_zero.mp (by have := congrArg Multiset.card hsp; rw [Multiset.card_add, hSc] at this; clear * - this; omega)
        rw [hR0, add_zero] at hsp; rw [← hSs, ← hsp]
      have hB2_card : f - A_f.card ≤ B_f.card := by rw [← hLa_len, ← hLb_len]; clear * - hf_le; omega
      rcases multiset_split_minSum B_f (f - A_f.card) hB2_card with ⟨B1f, B2f, hBsp, hB1c, hB1s, _, _⟩
      have hB2_ge2 : 2 ≤ (B2r + B2f).card := by
        have hcB : B1f.card + B2f.card = B_f.card := by rw [← Multiset.card_add, ← hBsp]
        have h2rc : A2r_c + B2r_c = 1 := by dsimp only [A2r_c, B2r_c]; split_ifs with h_if <;> (clear * - h_if; omega)
        simp only [B2r, Multiset.card_add, Multiset.card_replicate]
        clear * - hcB hB1c hA_card_sp hB_card_sp hAB_sum_card hf_eq h2rc hp4 hpq hAf_le_f; dsimp only [A1r_c, B1r_c, A2r_c, B2r_c] at *; split_ifs at * <;> omega
      have hB2_sum_ge2 : 2 ≤ B2r_c + B2f.sum := by
        have h1 : 1 * B2f.card ≤ B2f.sum := multiset_sum_ge_mul_card_comm (fun b hb => by
          have h_o := hBf_ge2 b (by rw [hBsp]; exact Multiset.mem_add.mpr (Or.inr hb)); clear * - h_o; omega)
        simp only [B2r, Multiset.card_add, Multiset.card_replicate] at hB2_ge2; clear * - h1 hB2_ge2; omega
      have hB_s : B_sc.sum = B1r_c + B2r_c + B1f.sum + B2f.sum := by
        have h1 : B1r_c + B2r_c = cB1 := by dsimp only [B1r_c, B2r_c]; split_ifs with h_if <;> (clear * - h_if hn1_pos; omega)
        have h2 : B1f.sum + B2f.sum = B_f.sum := by rw [← Multiset.sum_add, ← hBsp]
        clear * - hB_sum_sp h1 h2; omega
      have hA_s : A.sum = A1r_c + A2r_c + A_f.sum := by
        have h1 : A1r_c + A2r_c = cA1 := by dsimp only [A1r_c, A2r_c]; split_ifs with h_if <;> (clear * - h_if hn1_pos; omega)
        clear * - hA_sum_sp h1; omega
      have hA2r_le1 : A2r_c ≤ 1 := by dsimp only [A2r_c]; split_ifs with h_if <;> (clear * - h_if; omega)
      rw [hmaxA, ← hB1s] at hHI
      clear * - hHI hUmx_ge_diff hB_s hA_s hB2_sum_ge2 hA2r_le1; dsimp only [dres] at hHI; omega
    · -- `f < A_f.card`: proves `Alt-XY(B_r = {1})` (or `Alt-XY(A_r = {1})` in `r=3, b_g=1` corner), contradiction!
      push Not at hAf_le_f
      rw [hLa_len, min_eq_right (le_of_lt hAf_le_f), Nat.sub_self, minSum_zero, Nat.cast_zero, add_zero] at hHI
      have hlt_cA1 : ¬ cB1 ≤ cA1 := by
        intro hgt; have hd1 : dres ≤ 1 := by dsimp only [dres, A1r_c, B1r_c]; rw [if_pos hgt, if_pos hgt]; clear * - hgt hn1_pos; omega
        clear * - hHI hd1 hqx_ge1; omega
      have hcB1_pos : 1 ≤ cB1 := by clear * - hlt_cA1 hn1_pos; omega
      have h1B : 1 ∈ B_sc := Multiset.count_pos.mp hcB1_pos
      have hdres_eq : dres = (cB1 - 1 : ℕ) - (cA1 : ℤ) := by
        dsimp only [dres, A1r_c, B1r_c]; rw [if_neg hlt_cA1, if_neg hlt_cA1]
      have hB1_big : (qx : ℤ) + 1 + (cA1 : ℤ) + (maxSum La f : ℤ) ≤ (cB1 - 1 : ℕ) := by
        rw [hdres_eq] at hHI; clear * - hHI; omega
      have hag_ge2 : 2 ≤ a_g := by
        rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by clear * - hAf_le_f; omega : 0 < A_f.card)) with ⟨a, ha⟩
        exact le_trans (hAf_ge2 a ha) (hA_le_ag a (by rw [← hA_split_1]; exact Multiset.mem_add.mpr (Or.inr ha)))
      have hag_in_Af : a_g ∈ A_f := Multiset.mem_filter.mpr ⟨ha_g, hag_ge2⟩
      have hArem_sp : Multiset.replicate cA1 1 + A_f.erase a_g = A_rem := by
        dsimp only [A_rem]; rw [← hA_split_1, Multiset.erase_add_right_pos _ hag_in_Af]
      have hBrem_c : B_rem.card = B_sc.card - 1 := by rw [Multiset.card_erase_of_mem hb_g, Nat.pred_eq_sub_one]
      have hArem_c : A_rem.card = A.card - 1 := by rw [Multiset.card_erase_of_mem ha_g, Nat.pred_eq_sub_one]
      -- First prove `(B-HI)` holds for `Alt-XY(B_r = {1})`!
      have hB_HI_ok : (minSum ((B_rem.erase 1).sort (· ≤ ·)) ((p - 2) - min A_rem.card (p - 2)) : ℤ) -
          (maxSum (A_rem.sort (· ≤ ·)) (min A_rem.card (p - 2)) : ℤ) ≤ (a_g : ℤ) := by
        by_cases hArem_ge : p - 2 ≤ A_rem.card
        · rw [min_eq_right hArem_ge, Nat.sub_self, minSum_zero, Nat.cast_zero, zero_sub]; clear * - hag1; omega
        · push Not at hArem_ge
          rw [min_eq_left (le_of_lt hArem_ge)]
          have hmaxA : maxSum (A_rem.sort (· ≤ ·)) A_rem.card = A_rem.sum := by
            rcases multiset_split_maxSum A_rem A_rem.card le_rfl with ⟨S, R, hsp, hSc, hSs, _, _⟩
            have hR0 : R = 0 := Multiset.card_eq_zero.mp (by have := congrArg Multiset.card hsp; rw [Multiset.card_add, hSc] at this; clear * - this; omega)
            rw [hR0, add_zero] at hsp; rw [← hSs, ← hsp]
          have hArem_sum : A_rem.sum + a_g = A.sum := by rw [add_comm, ← Multiset.sum_cons, Multiset.cons_erase ha_g]
          have hm_le_cB1 : p - 2 - A_rem.card ≤ cB1 - 1 := by
            dsimp only [f] at hAf_le_f; clear * - hArem_c hA_card_sp hAf_le_f hA_card hp4 hn1_pos hn1_le hlt_cA1; omega
          have hBf_cnt1 : p - 2 - A_rem.card ≤ (B_rem.erase 1).count 1 := by
            by_cases hbg1' : b_g = 1
            · have hAll : ∀ b ∈ B_sc, b = 1 := fun b hb => le_antisymm (hbg1' ▸ hB_le_bg b hb) (hB_pos b hb)
              have hBf_all : B_rem.erase 1 = Multiset.replicate (B_rem.erase 1).card 1 :=
                Multiset.eq_replicate.mpr ⟨rfl, fun b hb => hAll b (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hb))⟩
              rw [hBf_all, Multiset.count_replicate_self, Multiset.card_erase_of_mem (h1_Brem h1B),
                Nat.pred_eq_sub_one, hBrem_c]
              clear * - hArem_c hAB_sum_card hpq hA_card hB_card hp4; omega
            · rw [Multiset.count_erase_self, Multiset.count_erase_of_ne (Ne.symm hbg1')]
              exact hm_le_cB1
          have hminB : minSum ((B_rem.erase 1).sort (· ≤ ·)) (p - 2 - A_rem.card) = p - 2 - A_rem.card :=
            minSum_eq_self_of_count_one (fun b hb => hB_pos b (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hb))) hBf_cnt1
          have hm_le_Bf : p - 2 - A_rem.card ≤ B_f.card + 1 := by
            dsimp only [f] at hAf_le_f; clear * - hArem_c hAB_sum_card hpq hB_card_sp hA_card hp4 hn1_pos hn1_le hAf_le_f; omega
          have hBf_2sum : 2 * B_f.card ≤ B_f.sum := multiset_sum_ge_mul_card_comm hBf_ge2
          have hA_big : 2 + 2 * B_f.card ≤ A.sum := by
            have h1 : (B_sc.sum : ℤ) - (A.sum : ℤ) + 1 + (cA1 : ℤ) + (maxSum La f : ℤ) ≤ (cB1 - 1 : ℕ) :=
              le_trans (by clear * - hUmx_ge_diff; omega) hB1_big
            clear * - h1 hB_sum_sp hBf_2sum hcB1_pos; omega
          rw [hminB, hmaxA]; clear * - hArem_sum hm_le_Bf hA_big; omega
      -- Now check `(B-LO)`: since `¬ Alt-XY(B)`, `(B-LO)` must fail!
      have hB_LO_fail : (maxSum ((B_rem.erase 1).sort (· ≤ ·)) ((p - 2) - ((p - 2) - (B_rem.erase 1).card)) : ℤ) -
          (minSum (A_rem.sort (· ≤ ·)) ((p - 2) - (B_rem.erase 1).card) : ℤ) < L_alt := by
        by_contra h; push Not at h; exact hAltB ⟨h1B, h, hB_HI_ok⟩
      have hBf_lt : (B_rem.erase 1).card < p - 2 := by
        by_contra hge; push Not at hge
        have hsub : p - 2 - (B_rem.erase 1).card = 0 := Nat.sub_eq_zero_of_le hge
        rw [hsub, Nat.sub_zero, minSum_zero, Nat.cast_zero, sub_zero] at hB_LO_fail
        have hmax2 : 2 ≤ maxSum ((B_rem.erase 1).sort (· ≤ ·)) (p - 2) := by
          rcases multiset_split_maxSum (B_rem.erase 1) (p - 2) hge with ⟨S, _, hsp, hSc, hSs, _, _⟩
          have h1 : 1 * S.card ≤ S.sum := multiset_sum_ge_mul_card_comm (fun b hb =>
            hB_pos b (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase (by rw [hsp]; exact Multiset.mem_add.mpr (Or.inl hb)))))
          rw [one_mul, hSc, hSs] at h1; clear * - h1 hp4; omega
        clear * - hB_LO_fail hmax2 hL_le1; omega
      have hsub_eq : p - 2 - (p - 2 - (B_rem.erase 1).card) = (B_rem.erase 1).card := by clear * - hBf_lt; omega
      rw [hsub_eq] at hB_LO_fail
      have hmaxB : maxSum ((B_rem.erase 1).sort (· ≤ ·)) (B_rem.erase 1).card = (B_rem.erase 1).sum := by
        rcases multiset_split_maxSum (B_rem.erase 1) (B_rem.erase 1).card le_rfl with ⟨S, R, hsp, hSc, hSs, _, _⟩
        have hR0 : R = 0 := Multiset.card_eq_zero.mp (by have := congrArg Multiset.card hsp; rw [Multiset.card_add, hSc] at this; clear * - this; omega)
        rw [hR0, add_zero] at hsp; rw [← hSs, ← hsp]
      have hBer_sum : (B_rem.erase 1).sum + b_g + 1 = B_sc.sum := by
        have h1 : (B_rem.erase 1).sum + 1 = B_rem.sum := by rw [add_comm, ← Multiset.sum_cons, Multiset.cons_erase (h1_Brem h1B)]
        have h2 : B_rem.sum + b_g = B_sc.sum := by rw [add_comm, ← Multiset.sum_cons, Multiset.cons_erase hb_g]
        clear * - h1 h2; omega
      have hBer_c : (B_rem.erase 1).card = cB1 + B_f.card - 2 := by
        rw [Multiset.card_erase_of_mem (h1_Brem h1B), Nat.pred_eq_sub_one, hBrem_c, ← hB_card_sp]; clear * -; omega
      by_cases hk_lt_cA1 : p - 2 - (B_rem.erase 1).card < cA1
      · have hArem_cnt1 : cA1 ≤ A_rem.count 1 := by
          rw [← hArem_sp, Multiset.count_add, Multiset.count_replicate_self]; exact Nat.le_add_right _ _
        have hminA_eq : minSum (A_rem.sort (· ≤ ·)) (p - 2 - (B_rem.erase 1).card) = p - 2 - (B_rem.erase 1).card :=
          minSum_eq_self_of_count_one (fun a ha => hA_pos a (Multiset.mem_of_mem_erase ha)) (le_trans (le_of_lt hk_lt_cA1) hArem_cnt1)
        have hBf_pos : 1 ≤ B_f.card := by
          dsimp only [f] at hAf_le_f; clear * - hk_lt_cA1 hBer_c hB_card_sp hB_card hp4 hn1_pos hn1_le; omega
        have hbg2 : 2 ≤ b_g := by
          rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hBf_pos) with ⟨b, hb⟩
          exact le_trans (hBf_ge2 b hb) (hB_le_bg b (by rw [← hB_split_1]; exact Multiset.mem_add.mpr (Or.inr hb)))
        have hbg_le_Bf : b_g ≤ B_f.sum := by
          have hbg_Bf : b_g ∈ B_f := Multiset.mem_filter.mpr ⟨hb_g, hbg2⟩
          rw [← Multiset.cons_erase hbg_Bf, Multiset.sum_cons]; exact Nat.le_add_right _ _
        rw [hmaxB, hminA_eq] at hB_LO_fail
        clear * - hB_LO_fail hBer_sum hB_sum_sp hbg_le_Bf hB1_big hqx_ge1 hL_le1 hk_lt_cA1 hcB1_pos; omega
      set t := p - 2 - (B_rem.erase 1).card - cA1
      have hk_split : p - 2 - (B_rem.erase 1).card = cA1 + t := by
        dsimp only [t]; clear * - hk_lt_cA1; omega
      have ht_le : t ≤ f + 1 - B_f.card := by
        dsimp only [t, f]; clear * - hBer_c hBf_lt hB_card_sp hB_card hp4 hn1_pos hn1_le; omega
      have ht_er : t ≤ (A_f.erase a_g).card := by
        rw [Multiset.card_erase_of_mem hag_in_Af, Nat.pred_eq_sub_one]
        dsimp only [t, f] at *; clear * - ht_le hAf_le_f hA_card_sp hB_card_sp hAB_sum_card hpq hBer_c hBf_lt hB_card hp4 hn1_pos hn1_le; omega
      have hminA_le : minSum (A_rem.sort (· ≤ ·)) (p - 2 - (B_rem.erase 1).card) ≤ cA1 + maxSum La f + a_g := by
        rw [hk_split, ← hArem_sp]
        have h1 := minSum_ones_add (c := cA1) (t := t) (fun a ha => hAf_ge2 a (Multiset.mem_of_mem_erase ha)) ht_er
        have h2 := minSum_erase_max_le_maxSum_add_max hAf_ge2 hag_in_Af (fun a ha => hA_le_ag a (by rw [← hA_split_1]; exact Multiset.mem_add.mpr (Or.inr ha))) hAf_le_f (by clear * - ht_le; omega) ht_er
        dsimp only [La]; clear * - h1 h2; omega
      rw [hmaxB] at hB_LO_fail
      by_cases hbg2 : 2 ≤ b_g
      · have hB_ge : cB1 + 2 ≤ B_sc.sum := by
          have h1 : b_g ∈ B_f := Multiset.mem_filter.mpr ⟨hb_g, hbg2⟩
          have h2 : 2 ≤ B_f.sum := by rw [← Multiset.cons_erase h1, Multiset.sum_cons]; clear * - hbg2; omega
          clear * - hB_sum_sp h2; omega
        clear * - hB_LO_fail hBer_sum hL_bg2 hminA_le hB1_big hqx_ge_ag hB_ge hcB1_pos; omega
      · -- `b_g = 1` (`B_sc = 1^b`, `B_f = 0`)!
        have hbg_eq1 : b_g = 1 := by clear * - hbg1 hbg2; omega
        have hB_all1 : ∀ b ∈ B_sc, b = 1 := fun b hb => le_antisymm (hbg_eq1 ▸ hB_le_bg b hb) (hB_pos b hb)
        have hBf0 : B_f = 0 := Multiset.card_eq_zero.mp (by
          by_contra hne; rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (Nat.pos_of_ne_zero hne)) with ⟨b, hb⟩
          have h1 := hB_all1 b (by rw [← hB_split_1]; exact Multiset.mem_add.mpr (Or.inr hb))
          have h2 := hBf_ge2 b hb; clear * - h1 h2; omega)
        have hBsum_eq : B_sc.sum = cB1 := by rw [← hB_sum_sp, hBf0]; simp
        have hL_eq1 : L_alt = 1 := by
          by_contra hne1
          have hle0 : L_alt ≤ 0 := by clear * - hL_le1 hne1; omega
          clear * - hB_LO_fail hBer_sum hbg_eq1 hBsum_eq hle0 hminA_le hB1_big hqx_ge_ag hcB1_pos; omega
        have hr_eq3 : r = 3 := by
          dsimp only [L_alt] at hL_eq1; split_ifs at hL_eq1 with h3
          · rw [hbg_eq1, mul_one] at h3; exact h3
          · have h0 : (0 : ℤ) ≤ (((r * b_g - 4) / r : ℕ) : ℤ) := Nat.cast_nonneg _
            linarith only [hL_eq1, h0]
        -- Check `minSum((A_f.erase a_g).sort, f + 1) = maxSum La f + a_g` ⇒ all of `A_f` is `= a_g`!
        have ht_eq : t = f + 1 := by
          have hBf0c : B_f.card = 0 := by rw [hBf0]; rfl
          clear * - hBer_c hBf0c hBf_lt hB_card_sp hB_card hp4 hn1_pos hn1_le; dsimp only [t, f]; omega
        have hmin_eq_max : minSum ((A_f.erase a_g).sort (· ≤ ·)) (f + 1) = maxSum La f + a_g := by
          have h1 : minSum ((A_f.erase a_g).sort (· ≤ ·)) (f + 1) ≤ maxSum La f + a_g :=
            minSum_erase_max_le_maxSum_add_max hAf_ge2 hag_in_Af (fun a ha => hA_le_ag a (by rw [← hA_split_1]; exact Multiset.mem_add.mpr (Or.inr ha))) hAf_le_f le_rfl (ht_eq ▸ ht_er)
          have h2 : minSum (A_rem.sort (· ≤ ·)) (cA1 + (f + 1)) ≤ cA1 + minSum ((A_f.erase a_g).sort (· ≤ ·)) (f + 1) := by
            rw [← hArem_sp]; exact minSum_ones_add (fun a ha => hAf_ge2 a (Multiset.mem_of_mem_erase ha)) (ht_eq ▸ ht_er)
          rw [hk_split, ht_eq] at hB_LO_fail
          clear * - hB_LO_fail hBer_sum hbg_eq1 hBsum_eq hL_eq1 h1 h2 hB1_big hqx_ge_ag hcB1_pos; omega
        have hAf_const : ∀ a ∈ A_f, a = a_g := by
          rcases multiset_split_minSum (A_f.erase a_g) (f + 1) (ht_eq ▸ ht_er) with ⟨S, R, hsp, hSc, hSs, _, hS_take⟩
          have hS_le_ag : ∀ x ∈ S, x ≤ a_g := fun x hx =>
            hA_le_ag x (by rw [← hA_split_1]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_of_mem_erase (by rw [hsp]; exact Multiset.mem_add.mpr (Or.inl hx)))))
          have hS_all : ∀ x ∈ S, x = a_g := fun x hx => by
            have hSer_le : S.erase x ≤ A_f :=
              le_trans (Multiset.erase_le _ _) (le_trans (by rw [hsp]; exact Multiset.le_add_right _ _) (Multiset.erase_le _ _))
            have hSer_c : (S.erase x).card = f := by
              rw [Multiset.card_erase_of_mem hx, Nat.pred_eq_sub_one, hSc]; clear * -; omega
            have hSer_max : (S.erase x).sum ≤ maxSum La f := submultiset_sum_le_maxSum hSer_le hSer_c
            have hSs_sp : S.sum = x + (S.erase x).sum := by rw [← Multiset.sum_cons, Multiset.cons_erase hx]
            have hx_le : x ≤ a_g := hS_le_ag x hx
            rw [← hSs] at hmin_eq_max; clear * - hmin_eq_max hSer_max hSs_sp hx_le; omega
          set L_er := (A_f.erase a_g).sort (· ≤ ·)
          have hLer_pos : 0 < L_er.length := by rw [Multiset.length_sort]; have h_o := ht_eq ▸ ht_er; clear * - h_o; omega
          have hLer0_in : L_er[0]'hLer_pos ∈ S := by
            rw [hS_take, Multiset.mem_coe]
            have h0lt : 0 < (L_er.take (f + 1)).length := by simp [hLer_pos]
            have heq : (L_er.take (f + 1))[0]'h0lt = L_er[0]'hLer_pos := List.getElem_take
            rw [← heq]; exact List.getElem_mem _
          have hLer0_eq : L_er[0]'hLer_pos = a_g := hS_all _ hLer0_in
          intro a ha
          by_cases ha_eq : a = a_g
          · exact ha_eq
          · have ha_L : a ∈ L_er := (Multiset.mem_sort _).mpr ((Multiset.mem_erase_of_ne ha_eq).mpr ha)
            rcases List.getElem_of_mem ha_L with ⟨i, hi, rfl⟩
            have hge : L_er[0]'hLer_pos ≤ L_er[i]'hi := by
              rcases Nat.eq_zero_or_pos i with rfl | hip
              · exact le_rfl
              · exact (List.pairwise_iff_getElem.mp (Multiset.pairwise_sort _ _)) 0 i hLer_pos hi hip
            exact le_antisymm (hA_le_ag _ (by rw [← hA_split_1]; exact Multiset.mem_add.mpr (Or.inr ha))) (hLer0_eq ▸ hge)
        by_cases hcA1_0 : cA1 = 0
        · -- `A = a_g^a, B_sc = 1^b, r = 3`: contradicts `hJ2`!
          have hA_eq_Af : A = A_f := by rw [← hA_split_1, hcA1_0]; simp
          exact hJ2 ⟨hr_eq3, hag_ge2, fun a ha => hAf_const a (hA_eq_Af ▸ ha), hB_all1⟩
        · -- `1 ≤ cA1`: `Alt-XY(A_r = {1})` holds, contradicting `hAltA`!
          have h1A : 1 ∈ A := Multiset.count_pos.mp (by clear * - hcA1_0; omega)
          apply hAltA; refine ⟨h1A, ?_, ?_⟩
          · -- `(A-LO)`
            have hBrem_lt : B_rem.card < p - 2 := by
              have hBf0c : B_f.card = 0 := by rw [hBf0]; rfl
              clear * - hBrem_c hB_card_sp hBf0c hBer_c hBf_lt hcA1_0 hB_card hp4 hn1_pos hn1_le; omega
            have hsub_eq : p - 2 - (p - 2 - B_rem.card) = B_rem.card := by clear * - hBrem_lt; omega
            rw [hsub_eq]
            have hmaxB : maxSum (B_rem.sort (· ≤ ·)) B_rem.card = cB1 - 1 := by
              have hrep : B_rem = Multiset.replicate (cB1 - 1) 1 :=
                Multiset.eq_replicate.mpr ⟨by rw [hBrem_c, ← hB_card_sp, hBf0]; simp, fun b hb => hB_all1 b (Multiset.mem_of_mem_erase hb)⟩
              rcases multiset_split_maxSum B_rem B_rem.card le_rfl with ⟨S, R, hsp, hSc, hSs, _, _⟩
              have hR0 : R = 0 := Multiset.card_eq_zero.mp (by have := congrArg Multiset.card hsp; rw [Multiset.card_add, hSc] at this; clear * - this; omega)
              rw [hR0, add_zero] at hsp; rw [← hSs, ← hsp, hrep]; simp
            have hAf_sp2 : Multiset.replicate (cA1 - 1) 1 + A_f.erase a_g = A_rem.erase 1 := by
              rw [← hArem_sp, Multiset.erase_add_left_pos _ (Multiset.mem_replicate.mpr ⟨hcA1_0, rfl⟩)]
              have : (Multiset.replicate cA1 1).erase 1 = Multiset.replicate (cA1 - 1) 1 := by
                obtain ⟨m, hm⟩ : ∃ m, cA1 = m + 1 := ⟨cA1 - 1, by clear * - hcA1_0; omega⟩
                rw [hm, Multiset.replicate_succ, Multiset.erase_cons_head]; simp
              rw [this]
            have hk_eq2 : p - 2 - B_rem.card = (cA1 - 1) + (f + 1) := by
              have hBf0c : B_f.card = 0 := by rw [hBf0]; rfl
              clear * - hBrem_c hB_card_sp hBf0c hcA1_0 hB_card hp4 hn1_pos hn1_le; dsimp only [f]; omega
            have hminA2 : minSum ((A_rem.erase 1).sort (· ≤ ·)) (p - 2 - B_rem.card) ≤ (cA1 - 1) + (maxSum La f + a_g) := by
              rw [hk_eq2, ← hAf_sp2]
              have h1 := minSum_ones_add (c := cA1 - 1) (t := f + 1) (fun a ha => hAf_ge2 a (Multiset.mem_of_mem_erase ha)) (ht_eq ▸ ht_er)
              rw [hmin_eq_max] at h1; exact h1
            rw [hmaxB, hL_eq1]; clear * - hminA2 hB1_big hqx_ge_ag hcA1_0 hcB1_pos; omega
          · -- `(A-HI)`
            by_cases hge : p - 2 ≤ (A_rem.erase 1).card
            · rw [min_eq_right hge, Nat.sub_self, minSum_zero, Nat.cast_zero, zero_sub]; clear * - hag1; omega
            · push Not at hge
              rw [min_eq_left (le_of_lt hge)]
              have hmaxA : maxSum ((A_rem.erase 1).sort (· ≤ ·)) (A_rem.erase 1).card = (A_rem.erase 1).sum := by
                rcases multiset_split_maxSum (A_rem.erase 1) (A_rem.erase 1).card le_rfl with ⟨S, R, hsp, hSc, hSs, _, _⟩
                have hR0 : R = 0 := Multiset.card_eq_zero.mp (by have := congrArg Multiset.card hsp; rw [Multiset.card_add, hSc] at this; clear * - this; omega)
                rw [hR0, add_zero] at hsp; rw [← hSs, ← hsp]
              have hAer_sum : (A_rem.erase 1).sum + a_g + 1 = A.sum := by
                have h1 : (A_rem.erase 1).sum + 1 = A_rem.sum := by rw [add_comm, ← Multiset.sum_cons, Multiset.cons_erase (h1_Arem h1A)]
                have h2 : A_rem.sum + a_g = A.sum := by rw [add_comm, ← Multiset.sum_cons, Multiset.cons_erase ha_g]
                clear * - h1 h2; omega
              have hminB : minSum (B_rem.sort (· ≤ ·)) (p - 2 - (A_rem.erase 1).card) = p - 2 - (A_rem.erase 1).card := by
                have hrep : B_rem = Multiset.replicate B_rem.card 1 :=
                  Multiset.eq_replicate.mpr ⟨rfl, fun b hb => hB_all1 b (Multiset.mem_of_mem_erase hb)⟩
                refine minSum_eq_self_of_count_one (fun b hb => hB_pos b (Multiset.mem_of_mem_erase hb)) ?_
                rw [hrep, Multiset.count_replicate_self, hBrem_c]
                rw [Multiset.card_erase_of_mem (h1_Arem h1A), Nat.pred_eq_sub_one, hArem_c]
                clear * - hAB_sum_card hpq hA_card hB_card hp4; omega
              have hAer_c : (A_rem.erase 1).card = A.card - 2 := by
                rw [Multiset.card_erase_of_mem (h1_Arem h1A), Nat.pred_eq_sub_one, hArem_c]; clear * -; omega
              have hA_big : p - 2 - (A_rem.erase 1).card + 1 ≤ A.sum := by
                have h1 : (B_sc.sum : ℤ) - (A.sum : ℤ) + 1 + (cA1 : ℤ) + (maxSum La f : ℤ) ≤ (cB1 - 1 : ℕ) :=
                  le_trans (by clear * - hUmx_ge_diff; omega) hB1_big
                have h2 : 2 * f ≤ maxSum La f := by
                  rcases multiset_split_maxSum A_f f (le_of_lt hAf_le_f) with ⟨T, _, hT, hTc, hTs, _, _⟩
                  have := multiset_sum_ge_mul_card_comm (fun a ha => hAf_ge2 a (by rw [hT]; exact Multiset.mem_add.mpr (Or.inl ha)))
                  rw [hTc, hTs] at this; exact this
                have h3 : p - 2 - (A_rem.erase 1).card ≤ 2 := by
                  have hBf0c : B_f.card = 0 := by rw [hBf0]; rfl
                  dsimp only [f] at hAf_le_f
                  clear * - hAer_c hA_card_sp hB_card_sp hBf0c hAB_sum_card hpq hp4 hn1_pos hn1_le hAf_le_f; omega
                clear * - h1 h2 h3 hBsum_eq hcB1_pos hcA1_0; omega
              rw [hminB, hmaxA]; clear * - hAer_sum hA_big; omega
  -- Prove `M1` lower endpoint `L_my ≤ U_M1(k_lo)` (symmetric proof from `¬ Alt-XY`)!
  have hM1_U_lo : L_my ≤ dres + (maxSum Lb (f - (f - Lb.length)) : ℤ) - (minSum La (f - Lb.length) : ℤ) := by
    by_contra hLO; push Not at hLO
    have hD_lo_r : (my : ℤ) + (r : ℤ) * (dres + (maxSum Lb (f - (f - Lb.length)) : ℤ) - (minSum La (f - Lb.length) : ℤ)) ≤ 3 := by
      have hr3Z : (3 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr3
      have h1 : dres + (maxSum Lb (f - (f - Lb.length)) : ℤ) - (minSum La (f - Lb.length) : ℤ) ≤ L_my - 1 := by clear * - hLO; omega
      dsimp only [L_my] at h1; split_ifs at h1 with h3
      · rw [h3]; simp only [Nat.cast_ofNat]; nlinarith only [h1, hr3Z]
      · have h4 : 4 ≤ my := by clear * - hmy3 h3; omega
        have hdiv := Nat.div_add_mod (my - 4) r
        have hmod := Nat.mod_lt (my - 4) (by clear * - hr3; omega : 0 < r)
        have hlt : my - 4 < r * ((my - 4) / r + 1) := by rw [mul_add, mul_one]; clear * - hdiv hmod; omega
        have hltZ : (my : ℤ) - 4 < (r : ℤ) * ((((my - 4) / r : ℕ) : ℤ) + 1) := by
          have : ((my - 4 : ℕ) : ℤ) < ((r * ((my - 4) / r + 1) : ℕ) : ℤ) := by exact_mod_cast hlt
          rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at this; clear * - this h4; omega
        nlinarith only [h1, hltZ, hr3]
    have hB_minus_A : (dres + (maxSum Lb (f - (f - Lb.length)) : ℤ) - (minSum La (f - Lb.length) : ℤ)) + 1 ≤
        (B_sc.sum : ℤ) - (A.sum : ℤ) := by
      have hsumZ : (my : ℤ) + (r : ℤ) * ((B_sc.sum : ℤ) - (A.sum : ℤ)) = (mx : ℤ) + 2 := by
        have : (mx : ℤ) + 2 + (r : ℤ) * (A.sum : ℤ) = (my : ℤ) + (r : ℤ) * (B_sc.sum : ℤ) := by exact_mod_cast hsum_eq
        linarith only [this]
      have hdiff : (r : ℤ) * (((B_sc.sum : ℤ) - (A.sum : ℤ)) -
          (dres + (maxSum Lb (f - (f - Lb.length)) : ℤ) - (minSum La (f - Lb.length) : ℤ))) ≥ (r : ℤ) - 1 := by
        linarith only [hsumZ, hD_lo_r, hmx_r]
      nlinarith only [hdiff, hr3]
    by_cases hBf_le_f : B_f.card ≤ f
    · -- `|B_f| ≤ f`: `B2.sum ≤ 1 < 2 ≤ A2.sum`, contradicting `hB_minus_A`!
      rw [hLb_len] at hB_minus_A
      have hsub_eq : f - (f - B_f.card) = B_f.card := by clear * - hBf_le_f; omega
      rw [hsub_eq] at hB_minus_A
      have hmaxB : maxSum Lb B_f.card = B_f.sum := by
        rcases multiset_split_maxSum B_f B_f.card le_rfl with ⟨S, R, hsp, hSc, hSs, _, _⟩
        have hR0 : R = 0 := Multiset.card_eq_zero.mp (by have := congrArg Multiset.card hsp; rw [Multiset.card_add, hSc] at this; clear * - this; omega)
        rw [hR0, add_zero] at hsp; rw [← hSs, ← hsp]
      have hA2_card : f - B_f.card ≤ A_f.card := by rw [← hLa_len, ← hLb_len]; clear * - hf_le; omega
      rcases multiset_split_minSum A_f (f - B_f.card) hA2_card with ⟨A1f, A2f, hAsp, hA1c, hA1s, _, _⟩
      have hA2_ge2 : 2 ≤ A2r_c + A2f.card := by
        have hcA : A1f.card + A2f.card = A_f.card := by rw [← Multiset.card_add, ← hAsp]
        have h2rc : A2r_c + B2r_c = 1 := by dsimp only [A2r_c, B2r_c]; split_ifs with h_if <;> (clear * - h_if; omega)
        clear * - hcA hA1c hA_card_sp hB_card_sp hAB_sum_card hf_eq h2rc hp4 hpq hBf_le_f; dsimp only [A1r_c, B1r_c, A2r_c, B2r_c] at *; split_ifs at * <;> omega
      have hA2_sum_ge2 : 2 ≤ A2r_c + A2f.sum := by
        have h1 : 1 * A2f.card ≤ A2f.sum := multiset_sum_ge_mul_card_comm (fun a ha => by
          have h_o := hAf_ge2 a (by rw [hAsp]; exact Multiset.mem_add.mpr (Or.inr ha)); clear * - h_o; omega)
        clear * - h1 hA2_ge2; omega
      have hA_s : A.sum = A1r_c + A2r_c + A1f.sum + A2f.sum := by
        have h1 : A1r_c + A2r_c = cA1 := by dsimp only [A1r_c, A2r_c]; split_ifs with h_if <;> (clear * - h_if hn1_pos; omega)
        have h2 : A1f.sum + A2f.sum = A_f.sum := by rw [← Multiset.sum_add, ← hAsp]
        clear * - hA_sum_sp h1 h2; omega
      have hB_s : B_sc.sum = B1r_c + B2r_c + B_f.sum := by
        have h1 : B1r_c + B2r_c = cB1 := by dsimp only [B1r_c, B2r_c]; split_ifs with h_if <;> (clear * - h_if hn1_pos; omega)
        clear * - hB_sum_sp h1; omega
      have hB2r_le1 : B2r_c ≤ 1 := by dsimp only [B2r_c]; split_ifs with h_if <;> (clear * - h_if; omega)
      rw [hmaxB, ← hA1s] at hB_minus_A
      clear * - hB_minus_A hA_s hB_s hA2_sum_ge2 hB2r_le1; dsimp only [dres] at hB_minus_A; omega
    · -- `f < B_f.card`: proves `Alt-XY(A_r = {1})` (or `Alt-XY(B_r = {1})` in `r = 3, A = 1^a` corner), contradiction!
      push Not at hBf_le_f
      rw [hLb_len] at hLO hD_lo_r hB_minus_A
      have hsub0 : f - B_f.card = 0 := Nat.sub_eq_zero_of_le (le_of_lt hBf_le_f)
      rw [hsub0, Nat.sub_zero, minSum_zero, Nat.cast_zero, sub_zero] at hLO hD_lo_r hB_minus_A
      have hbg_ge2 : 2 ≤ b_g := by
        rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by clear * - hBf_le_f; omega : 0 < B_f.card)) with ⟨b, hb⟩
        exact le_trans (hBf_ge2 b hb) (hB_le_bg b (by rw [← hB_split_1]; exact Multiset.mem_add.mpr (Or.inr hb)))
      have hbg_in_Bf : b_g ∈ B_f := Multiset.mem_filter.mpr ⟨hb_g, hbg_ge2⟩
      have hBrem_sp : Multiset.replicate cB1 1 + B_f.erase b_g = B_rem := by
        dsimp only [B_rem]; rw [← hB_split_1, Multiset.erase_add_right_pos _ hbg_in_Bf]
      have hgt_cA1 : cB1 ≤ cA1 := by
        by_contra hle
        have h1 : (0 : ℤ) ≤ dres + (maxSum Lb f : ℤ) := by
          dsimp only [dres, A1r_c, B1r_c]; rw [if_neg hle, if_neg hle]; clear * - hle hn1_pos; omega
        have hmy6 : 6 ≤ my := by
          have h_m := hB_le_my b_g hb_g; have h_2 := Nat.mul_le_mul hr3 hbg_ge2; clear * - h_m h_2; omega
        have hr3Z : (3 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr3
        have hmy6Z : (6 : ℤ) ≤ (my : ℤ) := by exact_mod_cast hmy6
        nlinarith only [hD_lo_r, h1, hr3Z, hmy6Z]
      have hcA1_pos : 1 ≤ cA1 := by clear * - hgt_cA1 hn1_pos; omega
      have h1A : 1 ∈ A := Multiset.count_pos.mp hcA1_pos
      have hdres_eq : dres = (cB1 : ℤ) - (cA1 - 1 : ℕ) := by
        dsimp only [dres, A1r_c, B1r_c]; rw [if_pos hgt_cA1, if_pos hgt_cA1]
      have hA1_big : (cB1 : ℤ) + (maxSum Lb f : ℤ) + (b_g : ℤ) - 1 ≤ (cA1 - 1 : ℕ) := by
        have hmy_bg : (r : ℤ) * (b_g : ℤ) ≤ (my : ℤ) := by exact_mod_cast hB_le_my b_g hb_g
        rw [hdres_eq] at hD_lo_r
        have h1 : (r : ℤ) * ((b_g : ℤ) + (cB1 : ℤ) + (maxSum Lb f : ℤ) - ((cA1 - 1 : ℕ) : ℤ)) ≤ 3 := by
          linarith only [hD_lo_r, hmy_bg]
        nlinarith only [h1, hr3]
      have hA1_big_r5 : 5 ≤ r → (cB1 : ℤ) + (maxSum Lb f : ℤ) + (b_g : ℤ) ≤ (cA1 - 1 : ℕ) := fun hr5 => by
        have hmy_bg : (r : ℤ) * (b_g : ℤ) ≤ (my : ℤ) := by exact_mod_cast hB_le_my b_g hb_g
        rw [hdres_eq] at hD_lo_r
        have h1 : (r : ℤ) * ((b_g : ℤ) + (cB1 : ℤ) + (maxSum Lb f : ℤ) - ((cA1 - 1 : ℕ) : ℤ)) ≤ 3 := by
          linarith only [hD_lo_r, hmy_bg]
        nlinarith only [h1, hr5]
      have hArem_c : A_rem.card = A.card - 1 := by rw [Multiset.card_erase_of_mem ha_g, Nat.pred_eq_sub_one]
      have hBrem_c : B_rem.card = B_sc.card - 1 := by rw [Multiset.card_erase_of_mem hb_g, Nat.pred_eq_sub_one]
      -- First prove `(A-LO)` holds for `Alt-XY(A_r = {1})`!
      have hA_LO_ok : L_alt ≤ (maxSum (B_rem.sort (· ≤ ·)) ((p - 2) - ((p - 2) - B_rem.card)) : ℤ) -
          (minSum ((A_rem.erase 1).sort (· ≤ ·)) ((p - 2) - B_rem.card) : ℤ) := by
        by_cases hBrem_ge : p - 2 ≤ B_rem.card
        · have hsub : p - 2 - B_rem.card = 0 := Nat.sub_eq_zero_of_le hBrem_ge
          rw [hsub, Nat.sub_zero, minSum_zero, Nat.cast_zero, sub_zero]
          have hmax2 : 2 ≤ maxSum (B_rem.sort (· ≤ ·)) (p - 2) := by
            rcases multiset_split_maxSum B_rem (p - 2) hBrem_ge with ⟨S, _, hsp, hSc, hSs, _, _⟩
            have h1 : 1 * S.card ≤ S.sum := multiset_sum_ge_mul_card_comm (fun b hb => by
              have hb' : b ∈ B_rem := by rw [hsp]; exact Multiset.mem_add.mpr (Or.inl hb)
              exact hB_pos b (Multiset.mem_of_mem_erase hb'))
            rw [one_mul, hSc, hSs] at h1; clear * - h1 hp4; omega
          clear * - hmax2 hL_le1; omega
        · push Not at hBrem_ge
          have hsub_eq : p - 2 - (p - 2 - B_rem.card) = B_rem.card := by clear * - hBrem_ge; omega
          rw [hsub_eq]
          have hmaxB : maxSum (B_rem.sort (· ≤ ·)) B_rem.card = B_rem.sum := by
            rcases multiset_split_maxSum B_rem B_rem.card le_rfl with ⟨S, R, hsp, hSc, hSs, _, _⟩
            have hR0 : R = 0 := Multiset.card_eq_zero.mp (by have := congrArg Multiset.card hsp; rw [Multiset.card_add, hSc] at this; clear * - this; omega)
            rw [hR0, add_zero] at hsp; rw [← hSs, ← hsp]
          have hBrem_sum : B_rem.sum + b_g = B_sc.sum := by rw [add_comm, ← Multiset.sum_cons, Multiset.cons_erase hb_g]
          have hm_le_cA1 : p - 2 - B_rem.card ≤ cA1 - 1 := by
            clear * - hBrem_c hB_card_sp hBf_le_f hB_card hp4 hn1_pos hn1_le; dsimp only [f] at hBf_le_f; omega
          have hAf_cnt1 : p - 2 - B_rem.card ≤ (A_rem.erase 1).count 1 := by
            by_cases hag1' : a_g = 1
            · have hAll : ∀ a ∈ A, a = 1 := fun a ha => le_antisymm (hag1' ▸ hA_le_ag a ha) (hA_pos a ha)
              have hAf_all : A_rem.erase 1 = Multiset.replicate (A_rem.erase 1).card 1 :=
                Multiset.eq_replicate.mpr ⟨rfl, fun a ha => hAll a (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase ha))⟩
              rw [hAf_all, Multiset.count_replicate_self, Multiset.card_erase_of_mem (h1_Arem h1A),
                Nat.pred_eq_sub_one, hArem_c]
              clear * - hBrem_c hAB_sum_card hpq hA_card hB_card hp4; omega
            · rw [Multiset.count_erase_self, Multiset.count_erase_of_ne (Ne.symm hag1')]
              exact hm_le_cA1
          have hminA : minSum ((A_rem.erase 1).sort (· ≤ ·)) (p - 2 - B_rem.card) = p - 2 - B_rem.card :=
            minSum_eq_self_of_count_one (fun a ha => hA_pos a (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase ha))) hAf_cnt1
          have hm_le_Af : p - 2 - B_rem.card ≤ A_f.card + 1 := by
            dsimp only [f] at hBf_le_f; clear * - hBrem_c hAB_sum_card hpq hA_card_sp hB_card_sp hB_card hp4 hn1_pos hn1_le hBf_le_f; omega
          have hAf_2sum : 2 * A_f.card ≤ A_f.sum := multiset_sum_ge_mul_card_comm hAf_ge2
          have hB_big : 2 + 2 * A_f.card + cB1 + maxSum Lb f ≤ B_sc.sum := by
            rw [hdres_eq] at hB_minus_A; clear * - hB_minus_A hA_sum_sp hAf_2sum hcA1_pos; omega
          have hBrem_ge2 : 2 ≤ B_rem.sum := by
            have h1 : 1 * B_rem.card ≤ B_rem.sum := multiset_sum_ge_mul_card_comm (fun b hb => hB_pos b (Multiset.mem_of_mem_erase hb))
            clear * - h1 hBrem_c hB_card; omega
          rw [hmaxB, hminA]
          clear * - hBrem_sum hL_bg2 hbg_ge2 hBrem_ge2 hm_le_Af hB_big; omega
      -- Now `(A-HI)` must fail!
      have hA_HI_fail : (a_g : ℤ) < (minSum (B_rem.sort (· ≤ ·)) ((p - 2) - min (A_rem.erase 1).card (p - 2)) : ℤ) -
          (maxSum ((A_rem.erase 1).sort (· ≤ ·)) (min (A_rem.erase 1).card (p - 2)) : ℤ) := by
        by_contra h; push Not at h; exact hAltA ⟨h1A, hA_LO_ok, h⟩
      have hAf_lt : (A_rem.erase 1).card < p - 2 := by
        by_contra hge; push Not at hge
        rw [min_eq_right hge, Nat.sub_self, minSum_zero, Nat.cast_zero, zero_sub] at hA_HI_fail
        clear * - hA_HI_fail hag1; omega
      rw [min_eq_left (le_of_lt hAf_lt)] at hA_HI_fail
      have hmaxA : maxSum ((A_rem.erase 1).sort (· ≤ ·)) (A_rem.erase 1).card = (A_rem.erase 1).sum := by
        rcases multiset_split_maxSum (A_rem.erase 1) (A_rem.erase 1).card le_rfl with ⟨S, R, hsp, hSc, hSs, _, _⟩
        have hR0 : R = 0 := Multiset.card_eq_zero.mp (by have := congrArg Multiset.card hsp; rw [Multiset.card_add, hSc] at this; clear * - this; omega)
        rw [hR0, add_zero] at hsp; rw [← hSs, ← hsp]
      have hAer_sum : (A_rem.erase 1).sum + a_g + 1 = A.sum := by
        have h1 : (A_rem.erase 1).sum + 1 = A_rem.sum := by rw [add_comm, ← Multiset.sum_cons, Multiset.cons_erase (h1_Arem h1A)]
        have h2 : A_rem.sum + a_g = A.sum := by rw [add_comm, ← Multiset.sum_cons, Multiset.cons_erase ha_g]
        clear * - h1 h2; omega
      have hAer_c : (A_rem.erase 1).card = cA1 + A_f.card - 2 := by
        rw [Multiset.card_erase_of_mem (h1_Arem h1A), Nat.pred_eq_sub_one, hArem_c, ← hA_card_sp]; clear * -; omega
      by_cases hk_lt_cB1 : p - 2 - (A_rem.erase 1).card < cB1
      · have hBrem_cnt1 : cB1 ≤ B_rem.count 1 := by
          rw [← hBrem_sp, Multiset.count_add, Multiset.count_replicate_self]; exact Nat.le_add_right _ _
        have hminB_eq : minSum (B_rem.sort (· ≤ ·)) (p - 2 - (A_rem.erase 1).card) = p - 2 - (A_rem.erase 1).card :=
          minSum_eq_self_of_count_one (fun b hb => hB_pos b (Multiset.mem_of_mem_erase hb)) (le_trans (le_of_lt hk_lt_cB1) hBrem_cnt1)
        have hAf_pos : 1 ≤ A_f.card := by
          clear * - hk_lt_cB1 hAer_c hA_card_sp hA_card hp4 hn1_pos hn1_le; omega
        have hag2 : 2 ≤ a_g := by
          rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hAf_pos) with ⟨a, ha⟩
          exact le_trans (hAf_ge2 a ha) (hA_le_ag a (by rw [← hA_split_1]; exact Multiset.mem_add.mpr (Or.inr ha)))
        have hag_le_Af : a_g ≤ A_f.sum := by
          have hag_Af : a_g ∈ A_f := Multiset.mem_filter.mpr ⟨ha_g, hag2⟩
          rw [← Multiset.cons_erase hag_Af, Multiset.sum_cons]; exact Nat.le_add_right _ _
        rw [hmaxA, hminB_eq] at hA_HI_fail
        clear * - hA_HI_fail hAer_sum hA_sum_sp hag_le_Af hA1_big hbg_ge2 hk_lt_cB1 hcA1_pos hag1; omega
      set t := p - 2 - (A_rem.erase 1).card - cB1
      have hk_split : p - 2 - (A_rem.erase 1).card = cB1 + t := by
        dsimp only [t]; clear * - hk_lt_cB1; omega
      have ht_le : t ≤ f + 1 - A_f.card := by
        dsimp only [t, f]; clear * - hAer_c hAf_lt hA_card_sp hA_card hp4 hn1_pos hn1_le; omega
      have ht_er : t ≤ (B_f.erase b_g).card := by
        rw [Multiset.card_erase_of_mem hbg_in_Bf, Nat.pred_eq_sub_one]
        dsimp only [t, f] at *; clear * - ht_le hBf_le_f hA_card_sp hB_card_sp hAB_sum_card hpq hAer_c hAf_lt hA_card hp4 hn1_pos hn1_le; omega
      rw [hmaxA] at hA_HI_fail
      by_cases hAf_pos : 1 ≤ A_f.card
      · have ht_le_f : t ≤ f := by clear * - ht_le hAf_pos; omega
        have hminB_le : minSum (B_rem.sort (· ≤ ·)) (p - 2 - (A_rem.erase 1).card) ≤ cB1 + maxSum Lb f := by
          rw [hk_split, ← hBrem_sp]
          have h1 := minSum_ones_add (c := cB1) (t := t) (fun b hb => hBf_ge2 b (Multiset.mem_of_mem_erase hb)) ht_er
          rcases multiset_split_minSum (B_f.erase b_g) t ht_er with ⟨M1, _, hsp, hMc, hMs, _, _⟩
          have hM1_le : M1 ≤ B_f := le_trans (by rw [hsp]; exact Multiset.le_add_right _ _) (Multiset.erase_le _ _)
          have h2 : M1.sum ≤ maxSum Lb t := submultiset_sum_le_maxSum hM1_le hMc
          have h3 : maxSum Lb t ≤ maxSum Lb f := by
            rcases multiset_split_maxSum B_f t (le_trans ht_le_f (le_of_lt hBf_le_f)) with ⟨T1, T2, hT, hTc, hTs, _, _⟩
            rcases multiset_split_minSum T2 (f - t) (by
              have := congrArg Multiset.card hT; rw [Multiset.card_add, hTc] at this; clear * - this hBf_le_f ht_le_f; omega) with ⟨U1, _, hU, hUc, _, _, _⟩
            have hTU_le : T1 + U1 ≤ B_f := by rw [hT, hU, ← add_assoc]; exact Multiset.le_add_right _ _
            have hTU_c : (T1 + U1).card = f := by rw [Multiset.card_add, hTc, hUc]; clear * - ht_le_f; omega
            have h4 := submultiset_sum_le_maxSum hTU_le hTU_c
            dsimp only [Lb]; rw [Multiset.sum_add, hTs] at h4; clear * - h4; omega
          rw [hMs] at h2; clear * - h1 h2 h3; omega
        have hA_ge : cA1 + 2 ≤ A.sum := by
          have h2 := multiset_sum_ge_mul_card_comm hAf_ge2
          clear * - hA_sum_sp h2 hAf_pos; omega
        clear * - hA_HI_fail hAer_sum hminB_le hA1_big hbg_ge2 hA_ge hcA1_pos; omega
      · -- `A_f = 0` (`A = 1^a`, `a_g = 1`): forces `r = 3` and `B_f = b_g^|Bf|`!
        have hAf0 : A_f = 0 := Multiset.card_eq_zero.mp (by clear * - hAf_pos; omega)
        have hA_all1 : ∀ a ∈ A, a = 1 := fun a ha => by
          rw [← hA_split_1, hAf0, add_zero] at ha; exact (Multiset.mem_replicate.mp ha).2
        have hAsum_eq : A.sum = cA1 := by rw [← hA_sum_sp, hAf0]; simp
        have hminB_le : minSum (B_rem.sort (· ≤ ·)) (p - 2 - (A_rem.erase 1).card) ≤ cB1 + maxSum Lb f + b_g := by
          rw [hk_split, ← hBrem_sp]
          have h1 := minSum_ones_add (c := cB1) (t := t) (fun b hb => hBf_ge2 b (Multiset.mem_of_mem_erase hb)) ht_er
          have h2 := minSum_erase_max_le_maxSum_add_max hBf_ge2 hbg_in_Bf (fun b hb => hB_le_bg b (by rw [← hB_split_1]; exact Multiset.mem_add.mpr (Or.inr hb))) hBf_le_f (by clear * - ht_le; omega) ht_er
          dsimp only [Lb]; clear * - h1 h2; omega
        have hr_eq3 : r = 3 := by
          by_contra hne3
          have hr5 : 5 ≤ r := by rcases hr_odd with ⟨m0, rfl⟩; clear * - hr3 hne3; omega
          have hbig := hA1_big_r5 hr5
          clear * - hA_HI_fail hAer_sum hAsum_eq hminB_le hbig hcA1_pos; omega
        have ht_eq : t = f + 1 := by
          have hAf0c : A_f.card = 0 := by rw [hAf0]; rfl
          dsimp only [t, f]; clear * - hAer_c hAf0c hAf_lt hA_card_sp hA_card hp4 hn1_pos hn1_le; omega
        have hmin_eq_max : minSum ((B_f.erase b_g).sort (· ≤ ·)) (f + 1) = maxSum Lb f + b_g := by
          have h1 : minSum ((B_f.erase b_g).sort (· ≤ ·)) (f + 1) ≤ maxSum Lb f + b_g :=
            minSum_erase_max_le_maxSum_add_max hBf_ge2 hbg_in_Bf (fun b hb => hB_le_bg b (by rw [← hB_split_1]; exact Multiset.mem_add.mpr (Or.inr hb))) hBf_le_f le_rfl (ht_eq ▸ ht_er)
          have h2 : minSum (B_rem.sort (· ≤ ·)) (cB1 + (f + 1)) ≤ cB1 + minSum ((B_f.erase b_g).sort (· ≤ ·)) (f + 1) := by
            rw [← hBrem_sp]; exact minSum_ones_add (fun b hb => hBf_ge2 b (Multiset.mem_of_mem_erase hb)) (ht_eq ▸ ht_er)
          rw [hk_split, ht_eq] at hA_HI_fail
          clear * - hA_HI_fail hAer_sum hAsum_eq h1 h2 hA1_big hcA1_pos; omega
        have hBf_const : ∀ b ∈ B_f, b = b_g := by
          rcases multiset_split_minSum (B_f.erase b_g) (f + 1) (ht_eq ▸ ht_er) with ⟨S, R, hsp, hSc, hSs, _, hS_take⟩
          have hS_le_bg : ∀ y ∈ S, y ≤ b_g := fun y hy =>
            hB_le_bg y (by rw [← hB_split_1]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_of_mem_erase (by rw [hsp]; exact Multiset.mem_add.mpr (Or.inl hy)))))
          have hS_all : ∀ y ∈ S, y = b_g := fun y hy => by
            have hSer_le : S.erase y ≤ B_f :=
              le_trans (Multiset.erase_le _ _) (le_trans (by rw [hsp]; exact Multiset.le_add_right _ _) (Multiset.erase_le _ _))
            have hSer_c : (S.erase y).card = f := by
              rw [Multiset.card_erase_of_mem hy, Nat.pred_eq_sub_one, hSc]; clear * -; omega
            have hSer_max : (S.erase y).sum ≤ maxSum Lb f := submultiset_sum_le_maxSum hSer_le hSer_c
            have hSs_sp : S.sum = y + (S.erase y).sum := by rw [← Multiset.sum_cons, Multiset.cons_erase hy]
            have hy_le : y ≤ b_g := hS_le_bg y hy
            rw [← hSs] at hmin_eq_max; clear * - hmin_eq_max hSer_max hSs_sp hy_le; omega
          set L_er := (B_f.erase b_g).sort (· ≤ ·)
          have hLer_pos : 0 < L_er.length := by rw [Multiset.length_sort]; have h_o := ht_eq ▸ ht_er; clear * - h_o; omega
          have hLer0_in : L_er[0]'hLer_pos ∈ S := by
            rw [hS_take, Multiset.mem_coe]
            have h0lt : 0 < (L_er.take (f + 1)).length := by simp [hLer_pos]
            have heq : (L_er.take (f + 1))[0]'h0lt = L_er[0]'hLer_pos := List.getElem_take
            rw [← heq]; exact List.getElem_mem _
          have hLer0_eq : L_er[0]'hLer_pos = b_g := hS_all _ hLer0_in
          intro b hb
          by_cases hb_eq : b = b_g
          · exact hb_eq
          · have hb_L : b ∈ L_er := (Multiset.mem_sort _).mpr ((Multiset.mem_erase_of_ne hb_eq).mpr hb)
            rcases List.getElem_of_mem hb_L with ⟨i, hi, rfl⟩
            have hge : L_er[0]'hLer_pos ≤ L_er[i]'hi := by
              rcases Nat.eq_zero_or_pos i with rfl | hip
              · exact le_rfl
              · exact (List.pairwise_iff_getElem.mp (Multiset.pairwise_sort _ _)) 0 i hLer_pos hi hip
            exact le_antisymm (hB_le_bg _ (by rw [← hB_split_1]; exact Multiset.mem_add.mpr (Or.inr hb))) (hLer0_eq ▸ hge)
        by_cases hcB1_0 : cB1 = 0
        · have hB_eq_Bf : B_sc = B_f := by rw [← hB_split_1, hcB1_0]; simp
          exact hJ1 ⟨hr_eq3, hA_all1, hbg_ge2, fun b hb => hBf_const b (hB_eq_Bf ▸ hb)⟩
        · -- `1 ≤ cB1`: `Alt-XY(B_r = {1})` holds, contradicting `hAltB`!
          have h1B : 1 ∈ B_sc := Multiset.count_pos.mp (by clear * - hcB1_0; omega)
          apply hAltB; refine ⟨h1B, ?_, ?_⟩
          · -- `(B-LO)`
            by_cases hge : p - 2 ≤ (B_rem.erase 1).card
            · have hsub : p - 2 - (B_rem.erase 1).card = 0 := Nat.sub_eq_zero_of_le hge
              rw [hsub, Nat.sub_zero, minSum_zero, Nat.cast_zero, sub_zero]
              have hmax2 : 2 ≤ maxSum ((B_rem.erase 1).sort (· ≤ ·)) (p - 2) := by
                rcases multiset_split_maxSum (B_rem.erase 1) (p - 2) hge with ⟨S, _, hsp, hSc, hSs, _, _⟩
                have h1 : 1 * S.card ≤ S.sum := multiset_sum_ge_mul_card_comm (fun b hb =>
                  hB_pos b (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase (by rw [hsp]; exact Multiset.mem_add.mpr (Or.inl hb)))))
                rw [one_mul, hSc, hSs] at h1; clear * - h1 hp4; omega
              clear * - hmax2 hL_le1; omega
            · push Not at hge
              have hsub_eq : p - 2 - (p - 2 - (B_rem.erase 1).card) = (B_rem.erase 1).card := by clear * - hge; omega
              rw [hsub_eq]
              have hmaxB : maxSum ((B_rem.erase 1).sort (· ≤ ·)) (B_rem.erase 1).card = (B_rem.erase 1).sum := by
                rcases multiset_split_maxSum (B_rem.erase 1) (B_rem.erase 1).card le_rfl with ⟨S, R, hsp, hSc, hSs, _, _⟩
                have hR0 : R = 0 := Multiset.card_eq_zero.mp (by have := congrArg Multiset.card hsp; rw [Multiset.card_add, hSc] at this; clear * - this; omega)
                rw [hR0, add_zero] at hsp; rw [← hSs, ← hsp]
              have hBer_sum : (B_rem.erase 1).sum + b_g + 1 = B_sc.sum := by
                have h1 : (B_rem.erase 1).sum + 1 = B_rem.sum := by rw [add_comm, ← Multiset.sum_cons, Multiset.cons_erase (h1_Brem h1B)]
                have h2 : B_rem.sum + b_g = B_sc.sum := by rw [add_comm, ← Multiset.sum_cons, Multiset.cons_erase hb_g]
                clear * - h1 h2; omega
              have hBer_c : (B_rem.erase 1).card = cB1 + B_f.card - 2 := by
                rw [Multiset.card_erase_of_mem (h1_Brem h1B), Nat.pred_eq_sub_one, hBrem_c, ← hB_card_sp]; clear * -; omega
              have hminA : minSum (A_rem.sort (· ≤ ·)) (p - 2 - (B_rem.erase 1).card) = p - 2 - (B_rem.erase 1).card := by
                have hrep : A_rem = Multiset.replicate A_rem.card 1 :=
                  Multiset.eq_replicate.mpr ⟨rfl, fun a ha => hA_all1 a (Multiset.mem_of_mem_erase ha)⟩
                refine minSum_eq_self_of_count_one (fun a ha => hA_pos a (Multiset.mem_of_mem_erase ha)) ?_
                rw [hrep, Multiset.count_replicate_self, hArem_c, hBer_c]
                clear * - hAB_sum_card hpq hA_card hB_card_sp hB_card hp4; omega
              have hBf_ge2_c : 2 ≤ B_f.card := by
                have hAf0c : A_f.card = 0 := by rw [hAf0]; rfl
                dsimp only [f] at hBf_le_f; clear * - hBf_le_f hA_card_sp hAf0c hB_card_sp hAB_sum_card hpq hp4 hn1_pos hn1_le hB_card; omega
              have hk_le1 : p - 2 - (B_rem.erase 1).card ≤ 1 := by
                have hAf0c : A_f.card = 0 := by rw [hAf0]; rfl
                dsimp only [f] at hBf_le_f; clear * - hBer_c hA_card_sp hAf0c hB_card_sp hAB_sum_card hpq hp4 hn1_pos hn1_le hcB1_0 hBf_le_f; omega
              have hBer_ge2 : 2 ≤ (B_rem.erase 1).sum := by
                have h1 : B_f.erase b_g ≤ B_rem.erase 1 := by
                  rw [← hBrem_sp, Multiset.erase_add_left_pos _ (Multiset.mem_replicate.mpr ⟨hcB1_0, rfl⟩)]
                  exact Multiset.le_add_left _ _
                have h2 : 2 * (B_f.erase b_g).card ≤ (B_f.erase b_g).sum :=
                  multiset_sum_ge_mul_card_comm (fun b hb => hBf_ge2 b (Multiset.mem_of_mem_erase hb))
                have h3 : (B_f.erase b_g).card = B_f.card - 1 := by rw [Multiset.card_erase_of_mem hbg_in_Bf, Nat.pred_eq_sub_one]
                have h4 : (B_f.erase b_g).sum ≤ (B_rem.erase 1).sum := by
                  obtain ⟨R, hR⟩ := Multiset.le_iff_exists_add.mp h1; rw [hR, Multiset.sum_add]; exact Nat.le_add_right _ _
                clear * - h2 h3 h4 hBf_ge2_c; omega
              rw [hmaxB, hminA]
              have hL0 : L_alt ≤ 0 := by clear * - hL_bg2 hbg_ge2; omega
              clear * - hBer_ge2 hk_le1 hL0; omega
          · -- `(B-HI)`
            have hArem_lt : A_rem.card < p - 2 := by
              have hAf0c : A_f.card = 0 := by rw [hAf0]; rfl
              clear * - hArem_c hA_card_sp hAf0c hAer_c hAf_lt hcB1_0 hA_card hp4 hn1_pos hn1_le; omega
            rw [min_eq_left (le_of_lt hArem_lt)]
            have hmaxA : maxSum (A_rem.sort (· ≤ ·)) A_rem.card = cA1 - 1 := by
              have hrep : A_rem = Multiset.replicate (cA1 - 1) 1 :=
                Multiset.eq_replicate.mpr ⟨by rw [hArem_c, ← hA_card_sp, hAf0]; simp, fun a ha => hA_all1 a (Multiset.mem_of_mem_erase ha)⟩
              rcases multiset_split_maxSum A_rem A_rem.card le_rfl with ⟨S, R, hsp, hSc, hSs, _, _⟩
              have hR0 : R = 0 := Multiset.card_eq_zero.mp (by have := congrArg Multiset.card hsp; rw [Multiset.card_add, hSc] at this; clear * - this; omega)
              rw [hR0, add_zero] at hsp; rw [← hSs, ← hsp, hrep]; simp
            have hBf_sp2 : Multiset.replicate (cB1 - 1) 1 + B_f.erase b_g = B_rem.erase 1 := by
              rw [← hBrem_sp, Multiset.erase_add_left_pos _ (Multiset.mem_replicate.mpr ⟨hcB1_0, rfl⟩)]
              have : (Multiset.replicate cB1 1).erase 1 = Multiset.replicate (cB1 - 1) 1 := by
                obtain ⟨m, hm⟩ : ∃ m, cB1 = m + 1 := ⟨cB1 - 1, by clear * - hcB1_0; omega⟩
                rw [hm, Multiset.replicate_succ, Multiset.erase_cons_head]; simp
              rw [this]
            have hk_eq2 : p - 2 - A_rem.card = (cB1 - 1) + (f + 1) := by
              have hAf0c : A_f.card = 0 := by rw [hAf0]; rfl
              clear * - hArem_c hA_card_sp hAf0c hcB1_0 hA_card hp4 hn1_pos hn1_le; dsimp only [f]; omega
            have hminB2 : minSum ((B_rem.erase 1).sort (· ≤ ·)) (p - 2 - A_rem.card) ≤ (cB1 - 1) + (maxSum Lb f + b_g) := by
              rw [hk_eq2, ← hBf_sp2]
              have h1 := minSum_ones_add (c := cB1 - 1) (t := f + 1) (fun b hb => hBf_ge2 b (Multiset.mem_of_mem_erase hb)) (ht_eq ▸ ht_er)
              rw [hmin_eq_max] at h1; exact h1
            have hag_eq1 : a_g = 1 := hA_all1 a_g ha_g
            rw [hmaxA, hag_eq1]; clear * - hminB2 hA1_big hcB1_0 hcA1_pos; omega
  -- Now run `exists_max_ivt_or_jump` on `[L_my, U_mx]`!
  have hAB_M1 : L_my ≤ U_mx := by clear * - hLmy_le1 hqx_ge1; omega
  have hGb_le : ((qx - 2 : ℕ) : ℤ) ≤ U_mx - L_my + 1 := by clear * - hLmy_le1 hqx_ge1; omega
  have hGc_le : ((qy - 2 : ℕ) : ℤ) ≤ U_mx - L_my + 1 := by clear * - hLmy_bd hqx_ge1 hqy_ge1; omega
  rcases exists_max_ivt_or_jump La Lb hLa_pw hLb_pw hGb hGc (dres := dres) hAB_M1 hGb_le hGc_le hf_le
      hM1_U_lo hM1_L_hi with
    ⟨A1f, A2f, B1f, B2f, hA12f, hB12f, hcard_f, hlo, hhi⟩ | ⟨k0, hk0_lo, hk0_lt, hLk0, hUk1⟩
  · -- HIT! Assemble `A1 = A1r + A1f, A2 = A2r + A2f, B1 = B1r + B1f, B2 = B2r + B2f`!
    rw [hLa_coe] at hA12f; rw [hLb_coe] at hB12f
    set A1 := A1r + A1f; set A2 := A2r + A2f; set B1 := B1r + B1f; set B2 := B2r + B2f
    have hA_sp : A1 + A2 = A := by
      calc A1 + A2 = (A1r + A2r) + (A1f + A2f) := by dsimp only [A1, A2]; abel
        _ = Multiset.replicate cA1 1 + A_f := by rw [hA12r, hA12f]
        _ = A := hA_split_1
    have hB_sp : B1 + B2 = B_sc := by
      calc B1 + B2 = (B1r + B2r) + (B1f + B2f) := by dsimp only [B1, B2]; abel
        _ = Multiset.replicate cB1 1 + B_f := by rw [hB12r, hB12f]
        _ = B_sc := hB_split_1
    have hcard1 : A1.card + B1.card = p - 2 := by
      simp only [A1, B1, A1r, B1r, Multiset.card_add, Multiset.card_replicate]
      clear * - hcard_f hf_eq; omega
    have hdiff_eq : (B1.sum : ℤ) - (A1.sum : ℤ) = dres + (B1f.sum : ℤ) - (A1f.sum : ℤ) := by
      simp only [A1, B1, A1r, B1r, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one,
        Nat.cast_add]; dsimp only [dres]; ring
    by_cases hne_tie : (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ)) ≠ (mx : ℤ) - (my : ℤ) + 2
    · have hcnt1 : (A2 + B2).count 1 = 1 := by
        have h1 : A2 + B2 = (A2r + B2r) + (A2f + B2f) := by dsimp only [A2, B2]; abel
        rw [h1, h2r_1, Multiset.count_add, Multiset.count_singleton_self]
        have h0 : (A2f + B2f).count 1 = 0 := Multiset.count_eq_zero.mpr (fun hm => by
          rcases Multiset.mem_add.mp hm with h | h
          · have h_o := hAf_ge2 1 (by rw [← hA12f]; exact Multiset.mem_add.mpr (Or.inr h)); clear * - h_o; omega
          · have h_o := hBf_ge2 1 (by rw [← hB12f]; exact Multiset.mem_add.mpr (Or.inr h)); clear * - h_o; omega)
        rw [h0]
      exact h3_s2_n1_m1_call hd_eq hp4 hpq hr3 hmx3 hmy3 hX_sum hY_sum hXY_pq hX_eq hY_eq
        hA_sp hB_sp hA_pos hB_pos hcard1
        (hLmy_to_r _ (by rw [hdiff_eq]; exact hlo)) (hUmx_to_r _ (by rw [hdiff_eq]; exact hhi))
        hne_tie (Multiset.count_pos.mp (by clear * - hcnt1; omega)) (by clear * - hcnt1; omega)
    · push Not at hne_tie
      have htie : A2.sum = B2.sum := by
        have hAs : A1.sum + A2.sum = A.sum := by rw [← Multiset.sum_add, hA_sp]
        have hBs : B1.sum + B2.sum = B_sc.sum := by rw [← Multiset.sum_add, hB_sp]
        have hsumZ : (mx : ℤ) + 2 + (r : ℤ) * ((A1.sum : ℤ) + (A2.sum : ℤ)) =
            (my : ℤ) + (r : ℤ) * ((B1.sum : ℤ) + (B2.sum : ℤ)) := by
          rw [← Nat.cast_add, hAs, ← Nat.cast_add, hBs]; exact_mod_cast hsum_eq
        have h0 : (r : ℤ) * ((B2.sum : ℤ) - (A2.sum : ℤ)) = 0 := by linarith only [hsumZ, hne_tie]
        rcases mul_eq_zero.mp h0 with hr0 | h0'
        · clear * - hr3 hr0; omega
        · clear * - h0'; omega
      exact absurd ⟨A1r, A1f, A2r, A2f, B1r, B1f, B2r, B2f, hA_sp, hB_sp,
        fun x hx => (Multiset.mem_replicate.mp hx).2, fun y hy => (Multiset.mem_replicate.mp hy).2,
        h2r_1, fun x hx => hAf_ge2 x (by rw [← hA12f]; exact Multiset.mem_add.mpr (Or.inl hx)),
        fun x hx => hAf_ge2 x (by rw [← hA12f]; exact Multiset.mem_add.mpr (Or.inr hx)),
        fun y hy => hBf_ge2 y (by rw [← hB12f]; exact Multiset.mem_add.mpr (Or.inl hy)),
        fun y hy => hBf_ge2 y (by rw [← hB12f]; exact Multiset.mem_add.mpr (Or.inr hy)),
        hcard1, htie⟩ hnot_tie
  · exact h3_s2_n1_le_jump hd_eq hp4 hpq hr3 hmx3 hmy3 hX_sum hY_sum hXY_pq hX_eq hY_eq
      hA_pos hB_pos hA_le_mx hB_le_my ha_g hA_le_ag hb_g hB_le_bg hsum_eq hAB_sum_card
      hn1_pos hn1_le hA_split_1 hB_split_1 hAf_ge2 hBf_ge2 hAltA hAltB hk0_lo hk0_lt
      hLk0 hUk1

private lemma proof_H3_H3 :
    sub_H3_H3 := by
  intro d p q s mx my r X Y A B_sc hd_eq hp4 hpq hr3 hr_odd hmx3 hmy3
    hX_sum hY_sum hXY_pq hX_eq hY_eq hA_card hB_card hA_pos hB_pos hA_le hB_le
    hn1_pos hn1_le hnot_tie hnot_all1 hnot_J1 hnot_J2 hnot_Alt
  exact h3_s2_n1_le_core hd_eq hp4 hpq hr3 hr_odd hmx3 hmy3 hX_sum hY_sum hXY_pq hX_eq hY_eq
    hA_card hB_card hA_pos hB_pos hA_le hB_le hn1_pos hn1_le hnot_tie hnot_all1 hnot_J1 hnot_J2 hnot_Alt

private lemma sub_main_H3 :
    sub_H3_H1 → sub_H3_H2 → sub_H3_H3 →
    root_H3 := by
  intro h1 h2 h3 d p q s mx my r X Y A B_sc hd_eq hp4 hpq hr3 hr_odd hmx3 hmy3
    hX_sum hY_sum hXY_pq hX_eq hY_eq hA_card hB_card hA_pos hB_pos hA_le hB_le hn1_pos hn1_le
  by_cases hAlt : ∃ a_g b_g : ℕ, ∃ A_f A_r B_f B_r : Multiset ℕ,
      a_g ∈ A ∧ (∀ a ∈ A, a ≤ a_g) ∧ b_g ∈ B_sc ∧ (∀ b ∈ B_sc, b ≤ b_g) ∧
      A_f + A_r = A.erase a_g ∧ B_f + B_r = B_sc.erase b_g ∧ A_r + B_r = {1} ∧
      (if r * b_g = 3 then (1 : ℤ) else -(((r * b_g - 4) / r : ℕ) : ℤ)) ≤
        (((B_f.sort (· ≤ ·)).drop ((B_f.sort (· ≤ ·)).length - ((p - 2) - ((p - 2) - B_f.card)))).sum : ℤ) -
        (((A_f.sort (· ≤ ·)).take ((p - 2) - B_f.card)).sum : ℤ) ∧
      (((B_f.sort (· ≤ ·)).take ((p - 2) - min A_f.card (p - 2))).sum : ℤ) -
        (((A_f.sort (· ≤ ·)).drop ((A_f.sort (· ≤ ·)).length - min A_f.card (p - 2))).sum : ℤ) ≤ (a_g : ℤ)
  · exact h2 d p q s mx my r X Y A B_sc hd_eq hp4 hpq hr3 hr_odd hmx3 hmy3
      hX_sum hY_sum hXY_pq hX_eq hY_eq hA_card hB_card hA_pos hB_pos hA_le hB_le (Or.inr (Or.inr (Or.inr hAlt)))
  · by_cases htie : ∃ A1r A1f A2r A2f B1r B1f B2r B2f : Multiset ℕ,
        (A1r + A1f) + (A2r + A2f) = A ∧ (B1r + B1f) + (B2r + B2f) = B_sc ∧
        (∀ x ∈ A1r, x = 1) ∧ (∀ y ∈ B1r, y = 1) ∧ A2r + B2r = {1} ∧
        (∀ x ∈ A1f, 2 ≤ x) ∧ (∀ x ∈ A2f, 2 ≤ x) ∧ (∀ y ∈ B1f, 2 ≤ y) ∧ (∀ y ∈ B2f, 2 ≤ y) ∧
        (A1r + A1f).card + (B1r + B1f).card = p - 2 ∧ (A2r + A2f).sum = (B2r + B2f).sum
    · rcases htie with ⟨A1r, A1f, A2r, A2f, B1r, B1f, B2r, B2f,
        hAsp, hBsp, hA1r, hB1r, h2r, hA1f, hA2f, hB1f, hB2f, hc1, hsum⟩
      exact h1 d p q s mx my r X Y A B_sc A1r A1f A2r A2f B1r B1f B2r B2f
        hd_eq hp4 hpq hr3 hr_odd hmx3 hmy3 hX_sum hY_sum hXY_pq hX_eq hY_eq
        hA_card hB_card hA_pos hB_pos hA_le hB_le hAsp hBsp hA1r hB1r h2r
        hA1f hA2f hB1f hB2f hc1 hsum hAlt
    · by_cases hall1 : (∀ a ∈ A, a = 1) ∧ (∀ b ∈ B_sc, b = 1)
      · exact h2 d p q s mx my r X Y A B_sc hd_eq hp4 hpq hr3 hr_odd hmx3 hmy3
          hX_sum hY_sum hXY_pq hX_eq hY_eq hA_card hB_card hA_pos hB_pos hA_le hB_le (Or.inl hall1)
      · by_cases hJ1 : r = 3 ∧ (∀ a ∈ A, a = 1) ∧ ∃ bg, 2 ≤ bg ∧ ∀ b ∈ B_sc, b = bg
        · exact h2 d p q s mx my r X Y A B_sc hd_eq hp4 hpq hr3 hr_odd hmx3 hmy3
            hX_sum hY_sum hXY_pq hX_eq hY_eq hA_card hB_card hA_pos hB_pos hA_le hB_le (Or.inr (Or.inl hJ1))
        · by_cases hJ2 : r = 3 ∧ (∃ ag, 2 ≤ ag ∧ ∀ a ∈ A, a = ag) ∧ (∀ b ∈ B_sc, b = 1)
          · exact h2 d p q s mx my r X Y A B_sc hd_eq hp4 hpq hr3 hr_odd hmx3 hmy3
              hX_sum hY_sum hXY_pq hX_eq hY_eq hA_card hB_card hA_pos hB_pos hA_le hB_le (Or.inr (Or.inr (Or.inl hJ2)))
          · exact h3 d p q s mx my r X Y A B_sc hd_eq hp4 hpq hr3 hr_odd hmx3 hmy3
              hX_sum hY_sum hXY_pq hX_eq hY_eq hA_card hB_card hA_pos hB_pos hA_le hB_le
              hn1_pos hn1_le htie hall1 hJ1 hJ2 hAlt

private lemma proof_H3 : root_H3 := sub_main_H3 proof_H3_H1 proof_H3_H2 proof_H3_H3

private lemma maxSum_zero (L : List ℕ) : maxSum L 0 = 0 := by simp [maxSum]

private lemma h3_s2_n1_ge_p {d p q s mx my r : ℕ} {X Y A B_sc : Multiset ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hr3 : 3 ≤ r) (hr_odd : Odd r) (hmx3 : 3 ≤ mx) (hmy3 : 3 ≤ my)
    (hX_sum : X.sum = d) (hY_sum : Y.sum = d) (hXY_pq : X.card + Y.card = p + q)
    (hX_eq : X = mx ::ₘ 2 ::ₘ A.map (r * ·)) (hY_eq : Y = my ::ₘ B_sc.map (r * ·))
    (hA_card : 2 ≤ A.card) (hB_card : 3 ≤ B_sc.card)
    (hA_pos : ∀ a ∈ A, 1 ≤ a) (hB_pos : ∀ b ∈ B_sc, 1 ≤ b)
    (hA_le_mx : ∀ a ∈ A, r * a ≤ mx) (hB_le_my : ∀ b ∈ B_sc, r * b ≤ my)
    (hn1 : p ≤ A.count 1 + B_sc.count 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = X ∧ fullCycleType z = Y ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hmap_sum : ∀ S : Multiset ℕ, (S.map (r * ·)).sum = r * S.sum := fun S => by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih, mul_add]
  have hXc : X.card = A.card + 2 := by rw [hX_eq]; simp
  have hYc : Y.card = B_sc.card + 1 := by rw [hY_eq]; simp
  have hXs : X.sum = mx + 2 + r * A.sum := by rw [hX_eq]; simp [hmap_sum]; ring
  have hYs : Y.sum = my + r * B_sc.sum := by rw [hY_eq]; simp [hmap_sum]
  have hsum_eq : mx + 2 + r * A.sum = my + r * B_sc.sum := by rw [← hXs, ← hYs, hX_sum, hY_sum]
  have hAB_sum_card : A.card + B_sc.card = p + q - 3 := by clear * - hXc hYc hXY_pq hp4; omega
  by_cases hstarX : p - 1 ≤ B_sc.card ∧ r * minSum (B_sc.sort (· ≤ ·)) (p - 1) ≤ mx - 2
  · rcases multiset_split_minSum B_sc (p - 1) hstarX.1 with ⟨B1, B2, hBsp, hB1c, hB1s, _, _⟩
    exact h3_s2_m1_star_x0 hd_eq hp4 hpq hr3 hmx3 hmy3 hX_sum hY_sum hXY_pq hX_eq hY_eq
      hA_pos hB_pos hBsp.symm hB1c (by rw [hB1s]; exact hstarX.2)
  by_cases hstarY : p - 1 ≤ A.card ∧ r * minSum (A.sort (· ≤ ·)) (p - 1) ≤ my - 2
  · rcases multiset_split_minSum A (p - 1) hstarY.1 with ⟨A1, A2, hAsp, hA1c, hA1s, _, _⟩
    exact h3_s2_m1_star_y0 hd_eq hp4 hpq hr3 hmx3 hmy3 hX_sum hY_sum hXY_pq hX_eq hY_eq
      hA_pos hB_pos hAsp.symm hA1c (by rw [hA1s]; exact hstarY.2)
  have hA_ne : A ≠ 0 := Multiset.card_pos.mp (by clear * - hA_card; omega)
  have hB_ne : B_sc ≠ 0 := Multiset.card_pos.mp (by clear * - hB_card; omega)
  obtain ⟨a_g, ha_g, hA_le_ag⟩ := multiset_exists_max hA_ne
  obtain ⟨b_g, hb_g, hB_le_bg⟩ := multiset_exists_max hB_ne
  have hag1 : 1 ≤ a_g := hA_pos a_g ha_g
  have hbg1 : 1 ≤ b_g := hB_pos b_g hb_g
  have hmx_r : r ≤ mx := le_trans (by have := Nat.mul_le_mul_left r hag1; simpa using this) (hA_le_mx a_g ha_g)
  have hmy_r : r ≤ my := le_trans (by have := Nat.mul_le_mul_left r hbg1; simpa using this) (hB_le_my b_g hb_g)
  by_cases hall1 : a_g = 1 ∧ b_g = 1
  · have hA_all1 : A = Multiset.replicate A.card 1 :=
      Multiset.eq_replicate.mpr ⟨rfl, fun a ha => le_antisymm (hall1.1 ▸ hA_le_ag a ha) (hA_pos a ha)⟩
    have hB_all1 : B_sc = Multiset.replicate B_sc.card 1 :=
      Multiset.eq_replicate.mpr ⟨rfl, fun b hb => le_antisymm (hall1.2 ▸ hB_le_bg b hb) (hB_pos b hb)⟩
    refine h3_s2_all_r hd_eq hp4 hpq hr3 hr_odd hmx_r hmy_r hA_card hB_card
      hX_sum hY_sum hXY_pq ?_ ?_
    · conv_lhs => rw [hX_eq, hA_all1, Multiset.map_replicate, mul_one]
    · conv_lhs => rw [hY_eq, hB_all1, Multiset.map_replicate, mul_one]
  set A_rem := A.erase a_g
  set B_rem := B_sc.erase b_g
  have h1_Arem : 1 ∈ A → 1 ∈ A_rem := fun h1A => by
    by_cases hag_eq : a_g = 1
    · have hAll : ∀ a ∈ A, a = 1 := fun a ha => le_antisymm (hag_eq ▸ hA_le_ag a ha) (hA_pos a ha)
      have hne : A_rem ≠ 0 := Multiset.card_pos.mp (by
        rw [Multiset.card_erase_of_mem ha_g, Nat.pred_eq_sub_one]; clear * - hA_card; omega)
      rcases Multiset.exists_mem_of_ne_zero hne with ⟨a, ha⟩
      rwa [hAll a (Multiset.mem_of_mem_erase ha)] at ha
    · exact (Multiset.mem_erase_of_ne (Ne.symm hag_eq)).mpr h1A
  have h1_Brem : 1 ∈ B_sc → 1 ∈ B_rem := fun h1B => by
    by_cases hbg_eq : b_g = 1
    · have hAll : ∀ b ∈ B_sc, b = 1 := fun b hb => le_antisymm (hbg_eq ▸ hB_le_bg b hb) (hB_pos b hb)
      have hne : B_rem ≠ 0 := Multiset.card_pos.mp (by
        rw [Multiset.card_erase_of_mem hb_g, Nat.pred_eq_sub_one]; clear * - hB_card; omega)
      rcases Multiset.exists_mem_of_ne_zero hne with ⟨b, hb⟩
      rwa [hAll b (Multiset.mem_of_mem_erase hb)] at hb
    · exact (Multiset.mem_erase_of_ne (Ne.symm hbg_eq)).mpr h1B
  set L_alt : ℤ := if r * b_g = 3 then 1 else -(((r * b_g - 4) / r : ℕ) : ℤ) with hL_def
  have hL_le1 : L_alt ≤ 1 := by
    dsimp only [L_alt]; split_ifs
    · exact le_rfl
    · exact le_trans (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg _)) (by decide)
  have hL_bg2 : L_alt + (b_g : ℤ) ≤ 2 := by
    dsimp only [L_alt]; split_ifs with h3
    · have hbg_eq1 : b_g = 1 := by
        by_contra hne; have h2 : 2 ≤ b_g := by clear * - hbg1 hne; omega
        have h6 := Nat.mul_le_mul hr3 h2; clear * - h3 h6; omega
      rw [hbg_eq1]; clear * -; omega
    · by_cases hbg2 : 2 ≤ b_g
      · have h1 : r * (b_g - 2) ≤ r * b_g - 4 := by
          have h2 : r * (b_g - 2) + 2 * r = r * b_g := by
            have : (b_g - 2) + 2 = b_g := by clear * - hbg2; omega
            calc r * (b_g - 2) + 2 * r = r * ((b_g - 2) + 2) := by ring
              _ = r * b_g := by rw [this]
          clear * - h2 hr3; omega
        have h2 : b_g - 2 ≤ (r * b_g - 4) / r := by
          have := Nat.div_le_div_right (c := r) h1
          rwa [Nat.mul_div_cancel_left _ (by clear * - hr3; omega)] at this
        have h2Z : ((b_g - 2 : ℕ) : ℤ) ≤ (((r * b_g - 4) / r : ℕ) : ℤ) := by exact_mod_cast h2
        clear * - h2Z hbg2; omega
      · have hbg_eq1 : b_g = 1 := by clear * - hbg1 hbg2; omega
        have h0 : (0 : ℤ) ≤ (((r * 1 - 4) / r : ℕ) : ℤ) := Nat.cast_nonneg _
        rw [hbg_eq1]; simp only [Nat.cast_one]; linarith only [h0]
  have hL_bg1_r5 : 5 ≤ r → L_alt + (b_g : ℤ) ≤ 1 := fun hr5 => by
    dsimp only [L_alt]; split_ifs with h3
    · have := Nat.mul_le_mul hr5 hbg1; clear * - h3 this; omega
    · have h1 : r * (b_g - 1) ≤ r * b_g - 4 := by
        have h2 : r * (b_g - 1) + r = r * b_g := by rw [← mul_add_one, Nat.sub_add_cancel hbg1]
        clear * - h2 hr5; omega
      have h2 : b_g - 1 ≤ (r * b_g - 4) / r := by
        have := Nat.div_le_div_right (c := r) h1
        rwa [Nat.mul_div_cancel_left _ (by clear * - hr5; omega)] at this
      have h2Z : ((b_g - 1 : ℕ) : ℤ) ≤ (((r * b_g - 4) / r : ℕ) : ℤ) := by exact_mod_cast h2
      clear * - h2Z hbg1; omega
  -- Try Alt-XY with `A_r = {1}`
  by_cases hAltA : 1 ∈ A ∧
      L_alt ≤ (maxSum (B_rem.sort (· ≤ ·)) ((p - 2) - ((p - 2) - B_rem.card)) : ℤ) -
        (minSum ((A_rem.erase 1).sort (· ≤ ·)) ((p - 2) - B_rem.card) : ℤ) ∧
      (minSum (B_rem.sort (· ≤ ·)) ((p - 2) - min (A_rem.erase 1).card (p - 2)) : ℤ) -
        (maxSum ((A_rem.erase 1).sort (· ≤ ·)) (min (A_rem.erase 1).card (p - 2)) : ℤ) ≤ (a_g : ℤ)
  · exact h3_s2_alt_xy (A_f := A_rem.erase 1) (A_r := {1}) (B_f := B_rem) (B_r := 0)
      hd_eq hp4 hpq hr3 hr_odd hmx3 hmy3 hX_sum hY_sum hXY_pq hX_eq hY_eq hA_card hB_card
      hA_pos hB_pos hA_le_mx hB_le_my ha_g hA_le_ag hb_g hB_le_bg
      (by rw [add_comm, Multiset.singleton_add, Multiset.cons_erase (h1_Arem hAltA.1)])
      (add_zero _) (add_zero _) hAltA.2.1 hAltA.2.2
  -- Try Alt-XY with `B_r = {1}`
  by_cases hAltB : 1 ∈ B_sc ∧
      L_alt ≤ (maxSum ((B_rem.erase 1).sort (· ≤ ·)) ((p - 2) - ((p - 2) - (B_rem.erase 1).card)) : ℤ) -
        (minSum (A_rem.sort (· ≤ ·)) ((p - 2) - (B_rem.erase 1).card) : ℤ) ∧
      (minSum ((B_rem.erase 1).sort (· ≤ ·)) ((p - 2) - min A_rem.card (p - 2)) : ℤ) -
        (maxSum (A_rem.sort (· ≤ ·)) (min A_rem.card (p - 2)) : ℤ) ≤ (a_g : ℤ)
  · exact h3_s2_alt_xy (A_f := A_rem) (A_r := 0) (B_f := B_rem.erase 1) (B_r := {1})
      hd_eq hp4 hpq hr3 hr_odd hmx3 hmy3 hX_sum hY_sum hXY_pq hX_eq hY_eq hA_card hB_card
      hA_pos hB_pos hA_le_mx hB_le_my ha_g hA_le_ag hb_g hB_le_bg
      (add_zero _) (by rw [add_comm, Multiset.singleton_add, Multiset.cons_erase (h1_Brem hAltB.1)])
      (zero_add _) hAltB.2.1 hAltB.2.2
  have hArem_c : A_rem.card = A.card - 1 := by rw [Multiset.card_erase_of_mem ha_g, Nat.pred_eq_sub_one]
  have hBrem_c : B_rem.card = B_sc.card - 1 := by rw [Multiset.card_erase_of_mem hb_g, Nat.pred_eq_sub_one]
  have hA_cnt_le : A.count 1 ≤ A.card := Multiset.count_le_card 1 A
  have hB_cnt_le : B_sc.count 1 ≤ B_sc.card := Multiset.count_le_card 1 B_sc
  -- Helper: `(B-HI)` failure (`|A| ≤ p - 2` and `1 ∈ B_sc` and `L_B(k_hi) > a_g`) forces `r = 3, my = 3, B_sc = 1^b`!
  have hB_HI_close : 1 ∈ B_sc →
      (a_g : ℤ) < (minSum ((B_rem.erase 1).sort (· ≤ ·)) ((p - 2) - min A_rem.card (p - 2)) : ℤ) -
        (maxSum (A_rem.sort (· ≤ ·)) (min A_rem.card (p - 2)) : ℤ) →
      ∃ x y z : Perm (Fin d), fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = X ∧ fullCycleType z = Y ∧ x * y * z = 1 ∧ Transitive x y z := by
    intro h1B hHI
    have hA_lt : A_rem.card < p - 2 := by
      by_contra hge; push Not at hge
      rw [min_eq_right hge, Nat.sub_self, minSum_zero, Nat.cast_zero, zero_sub] at hHI
      clear * - hHI hag1; omega
    have hA_le_p2 : A.card ≤ p - 2 := by clear * - hA_lt hArem_c hA_card; omega
    have hB_ge_p1 : p - 1 ≤ B_sc.card := by clear * - hA_le_p2 hAB_sum_card hpq; omega
    have hmin_eq : min A_rem.card (p - 2) = A_rem.card := min_eq_left (le_of_lt hA_lt)
    rw [hmin_eq] at hHI
    have hmaxA_eq : maxSum (A_rem.sort (· ≤ ·)) A_rem.card = A_rem.sum := by
      rcases multiset_split_maxSum A_rem A_rem.card le_rfl with ⟨S, R, hsp, hSc, hSs, _, _⟩
      have hR0 : R = 0 := Multiset.card_eq_zero.mp (by have := congrArg Multiset.card hsp; rw [Multiset.card_add, hSc] at this; clear * - this; omega)
      rw [hR0, add_zero] at hsp; rw [← hSs, ← hsp]
    have hArem_sum : A_rem.sum + a_g = A.sum := by
      rw [add_comm, ← Multiset.sum_cons, Multiset.cons_erase ha_g]
    set m := p - 1 - A.card
    have hm_eq : p - 2 - A_rem.card = m := by clear * - hArem_c hA_card hA_le_p2 hp4; dsimp only [m]; omega
    rw [hm_eq, hmaxA_eq] at hHI
    have hBf_cnt1 : m ≤ (B_rem.erase 1).count 1 := by
      have hBcnt : p - A.card ≤ B_sc.count 1 := by clear * - hn1 hA_cnt_le; omega
      by_cases hbg_eq1 : b_g = 1
      · have hAll : ∀ b ∈ B_sc, b = 1 := fun b hb => le_antisymm (hbg_eq1 ▸ hB_le_bg b hb) (hB_pos b hb)
        have hBf_all : B_rem.erase 1 = Multiset.replicate (B_rem.erase 1).card 1 :=
          Multiset.eq_replicate.mpr ⟨rfl, fun b hb => hAll b (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hb))⟩
        rw [hBf_all, Multiset.count_replicate_self, Multiset.card_erase_of_mem (h1_Brem h1B),
          Nat.pred_eq_sub_one, hBrem_c]
        clear * - hB_ge_p1 hA_card hp4 hAB_sum_card hpq; dsimp only [m]; omega
      · rw [Multiset.count_erase_self, Multiset.count_erase_of_ne (Ne.symm hbg_eq1)]
        clear * - hBcnt hA_le_p2; dsimp only [m]; omega
    have hminB_eq : minSum ((B_rem.erase 1).sort (· ≤ ·)) m = m :=
      minSum_eq_self_of_count_one (fun b hb => hB_pos b (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hb))) hBf_cnt1
    rw [hminB_eq] at hHI
    have hA_sum_lt : A.sum + 1 ≤ m := by clear * - hHI hArem_sum; omega
    have hnot_sX : mx - 1 ≤ r * minSum (B_sc.sort (· ≤ ·)) (p - 1) := by
      by_contra hlt; push Not at hlt; exact hstarX ⟨hB_ge_p1, by clear * - hlt; omega⟩
    rcases multiset_split_minSum B_sc (p - 1) hB_ge_p1 with ⟨Bs1, Bs2, hBsp, hBs1c, hBs1s, _, _⟩
    have hBs2_card : m - 1 ≤ Bs2.card := by
      have hc := congrArg Multiset.card hBsp; rw [Multiset.card_add, hBs1c] at hc
      clear * - hc hAB_sum_card hpq hA_le_p2 hp4; dsimp only [m]; omega
    have hBs2_sum : m - 1 ≤ Bs2.sum := by
      have h1 : 1 * Bs2.card ≤ Bs2.sum := multiset_sum_ge_mul_card_comm (fun b hb =>
        hB_pos b (by rw [hBsp]; exact Multiset.mem_add.mpr (Or.inr hb)))
      clear * - h1 hBs2_card; omega
    have hBsum_sp : B_sc.sum = minSum (B_sc.sort (· ≤ ·)) (p - 1) + Bs2.sum := by
      conv_lhs => rw [hBsp, Multiset.sum_add, hBs1s]
    have hmy_eq3 : my = 3 := by
      have h1 : my + r * Bs2.sum ≤ 3 + r * A.sum := by
        rw [hBsum_sp, mul_add] at hsum_eq; clear * - hsum_eq hnot_sX hmx3; omega
      have h2 : r * A.sum ≤ r * Bs2.sum := Nat.mul_le_mul_left r (by clear * - hA_sum_lt hBs2_sum; omega)
      clear * - h1 h2 hmy3; omega
    have hr_eq3 : r = 3 := by clear * - hr3 hmy_r hmy_eq3; omega
    have hbg_eq1 : b_g = 1 := by
      have h1 := hB_le_my b_g hb_g; rw [hr_eq3, hmy_eq3] at h1; clear * - h1 hbg1; omega
    have hB_all1 : B_sc = Multiset.replicate B_sc.card 1 :=
      Multiset.eq_replicate.mpr ⟨rfl, fun b hb => le_antisymm (hbg_eq1 ▸ hB_le_bg b hb) (hB_pos b hb)⟩
    have hAs_ge_c : A.card ≤ A.sum := by
      have h1 : 1 * A.card ≤ A.sum := multiset_sum_ge_mul_card_comm hA_pos; simpa using h1
    have hd_eq_3 : d = 3 + 3 * B_sc.card := by
      rw [← hY_sum, hYs, hr_eq3, hmy_eq3, hB_all1]; simp
    have hd3 : 3 ∣ (d - 3) := ⟨B_sc.card, by clear * - hd_eq_3; omega⟩
    have hd_div : (d - 3) / 3 = B_sc.card := by
      have h1 : 3 * ((d - 3) / 3) = 3 * B_sc.card := by rw [Nat.mul_div_cancel' hd3]; clear * - hd_eq_3; omega
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) h1
    subst hr_eq3
    have hmx4 : 4 ≤ mx := by rw [hmy_eq3] at hsum_eq; clear * - hsum_eq hmx3; omega
    refine h3_s2_c2k_pref (r := 3) (v0 := 3) (k := X.card) hd_eq hpq le_rfl (by decide)
      (by rw [hmy_eq3]) (by clear * - hmx4; omega) hd3 (by rw [hmy_eq3]; simp)
      (by rw [hd_div, hXc]; clear * - hAB_sum_card hp4; omega)
      (by rw [hXc]; clear * - hA_card; omega)
      (by rw [hXc]; clear * - hA_sum_lt hAs_ge_c hA_le_p2; dsimp only [m] at hA_sum_lt; omega)
      le_rfl (by rw [hXc, hYc]; clear * - hA_le_p2 hB_ge_p1 hp4; omega)
      hX_sum hY_sum hXY_pq hX_eq hY_eq hA_pos hB_pos
      (by rw [Nat.sub_self]; exact Nat.zero_le _)
      (by rw [hB_all1, Multiset.count_replicate_self, hYc, hXc]; clear * - hA_card; omega)
  -- Helper: `(A-LO)` failure (`|B_sc| ≤ p - 2` and `1 ∈ A` and `U_A(k_lo) < L_alt`) forces `r = 3, A = 1^a, mx ∈ {3,4,5}`!
  have hA_LO_close : 1 ∈ A →
      (maxSum (B_rem.sort (· ≤ ·)) ((p - 2) - ((p - 2) - B_rem.card)) : ℤ) -
        (minSum ((A_rem.erase 1).sort (· ≤ ·)) ((p - 2) - B_rem.card) : ℤ) < L_alt →
      ∃ x y z : Perm (Fin d), fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = X ∧ fullCycleType z = Y ∧ x * y * z = 1 ∧ Transitive x y z := by
    intro h1A hLO
    have hB_lt : B_rem.card < p - 2 := by
      by_contra hge; push Not at hge
      have hsub : p - 2 - B_rem.card = 0 := Nat.sub_eq_zero_of_le hge
      rw [hsub, Nat.sub_zero, minSum_zero, Nat.cast_zero, sub_zero] at hLO
      have hmax_ge : 2 ≤ maxSum (B_rem.sort (· ≤ ·)) (p - 2) := by
        rcases multiset_split_maxSum B_rem (p - 2) hge with ⟨S, _, hsp, hSc, hSs, _, _⟩
        have h1 : 1 * S.card ≤ S.sum := multiset_sum_ge_mul_card_comm (fun b hb => by
          have hb' : b ∈ B_rem := by rw [hsp]; exact Multiset.mem_add.mpr (Or.inl hb)
          exact hB_pos b (Multiset.mem_of_mem_erase hb'))
        rw [one_mul, hSc, hSs] at h1; clear * - h1 hp4; omega
      clear * - hLO hmax_ge hL_le1; omega
    have hB_le_p2 : B_sc.card ≤ p - 2 := by clear * - hB_lt hBrem_c hB_card; omega
    have hA_ge_p1 : p - 1 ≤ A.card := by clear * - hB_le_p2 hAB_sum_card hpq; omega
    have hsub_eq : p - 2 - (p - 2 - B_rem.card) = B_rem.card := by clear * - hB_lt; omega
    rw [hsub_eq] at hLO
    have hmaxB_eq : maxSum (B_rem.sort (· ≤ ·)) B_rem.card = B_rem.sum := by
      rcases multiset_split_maxSum B_rem B_rem.card le_rfl with ⟨S, R, hsp, hSc, hSs, _, _⟩
      have hR0 : R = 0 := Multiset.card_eq_zero.mp (by have := congrArg Multiset.card hsp; rw [Multiset.card_add, hSc] at this; clear * - this; omega)
      rw [hR0, add_zero] at hsp; rw [← hSs, ← hsp]
    have hBrem_sum : B_rem.sum + b_g = B_sc.sum := by
      rw [add_comm, ← Multiset.sum_cons, Multiset.cons_erase hb_g]
    set m := p - 1 - B_sc.card
    have hm_eq : p - 2 - B_rem.card = m := by clear * - hBrem_c hB_card hB_le_p2 hp4; dsimp only [m]; omega
    rw [hm_eq, hmaxB_eq] at hLO
    have hAf_cnt1 : m ≤ (A_rem.erase 1).count 1 := by
      have hAcnt : p - B_sc.card ≤ A.count 1 := by clear * - hn1 hB_cnt_le; omega
      by_cases hag_eq1 : a_g = 1
      · have hAll : ∀ a ∈ A, a = 1 := fun a ha => le_antisymm (hag_eq1 ▸ hA_le_ag a ha) (hA_pos a ha)
        have hAf_all : A_rem.erase 1 = Multiset.replicate (A_rem.erase 1).card 1 :=
          Multiset.eq_replicate.mpr ⟨rfl, fun a ha => hAll a (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase ha))⟩
        rw [hAf_all, Multiset.count_replicate_self, Multiset.card_erase_of_mem (h1_Arem h1A),
          Nat.pred_eq_sub_one, hArem_c]
        clear * - hA_ge_p1 hB_card hp4 hAB_sum_card hpq; dsimp only [m]; omega
      · rw [Multiset.count_erase_self, Multiset.count_erase_of_ne (Ne.symm hag_eq1)]
        clear * - hAcnt hB_le_p2; dsimp only [m]; omega
    have hminA_eq : minSum ((A_rem.erase 1).sort (· ≤ ·)) m = m :=
      minSum_eq_self_of_count_one (fun a ha => hA_pos a (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase ha))) hAf_cnt1
    rw [hminA_eq] at hLO
    have hBsum_le : B_sc.sum ≤ m + 1 := by clear * - hLO hBrem_sum hL_bg2; omega
    have hBsum_le_r5 : 5 ≤ r → B_sc.sum ≤ m := fun hr5 => by
      have := hL_bg1_r5 hr5; clear * - hLO hBrem_sum this; omega
    have hBrem_ge2 : 2 ≤ B_rem.sum := by
      have h1 : 1 * B_rem.card ≤ B_rem.sum := multiset_sum_ge_mul_card_comm (fun b hb => hB_pos b (Multiset.mem_of_mem_erase hb))
      clear * - h1 hBrem_c hB_card; omega
    have hm_ge2 : 2 ≤ m := by clear * - hLO hBrem_ge2 hL_le1; omega
    have hnot_sY : my - 1 ≤ r * minSum (A.sort (· ≤ ·)) (p - 1) := by
      by_contra hlt; push Not at hlt; exact hstarY ⟨hA_ge_p1, by clear * - hlt; omega⟩
    rcases multiset_split_minSum A (p - 1) hA_ge_p1 with ⟨As1, As2, hAsp, hAs1c, hAs1s, hAs2s, _⟩
    have hAs2_card : m - 1 ≤ As2.card := by
      have hc := congrArg Multiset.card hAsp; rw [Multiset.card_add, hAs1c] at hc
      clear * - hc hAB_sum_card hpq hB_le_p2 hp4; dsimp only [m]; omega
    have hAs2_sum : m - 1 ≤ As2.sum := by
      have h1 : 1 * As2.card ≤ As2.sum := multiset_sum_ge_mul_card_comm (fun a ha =>
        hA_pos a (by rw [hAsp]; exact Multiset.mem_add.mpr (Or.inr ha)))
      clear * - h1 hAs2_card; omega
    have hAsum_sp : A.sum = minSum (A.sort (· ≤ ·)) (p - 1) + As2.sum := by
      conv_lhs => rw [hAsp, Multiset.sum_add, hAs1s]
    have hmx_ineq : mx + 1 + r * As2.sum ≤ r * B_sc.sum := by
      rw [hAsum_sp, mul_add] at hsum_eq; clear * - hsum_eq hnot_sY hmy3; omega
    have hag_eq1 : a_g = 1 := by
      by_contra hag2
      have hAs2_ge_m : m ≤ As2.sum := by
        have hsub : As2.card = A.card - (p - 1) := by
          have hc := congrArg Multiset.card hAsp; rw [Multiset.card_add, hAs1c] at hc; clear * - hc; omega
        have hS_le : (a_g ::ₘ Multiset.replicate 0 1) ≤ A := by simpa using Multiset.singleton_le.mpr ha_g
        have hA_er_card : As2.card - 1 ≤ (A.erase a_g).card := by
          rw [Multiset.card_erase_of_mem ha_g, Nat.pred_eq_sub_one]; clear * - hsub hp4; omega
        rcases multiset_split_minSum (A.erase a_g) (As2.card - 1) hA_er_card with ⟨R1, R2, hR, hRc, _, _, _⟩
        have hT_le : a_g ::ₘ R1 ≤ A := by
          rw [← Multiset.cons_erase ha_g]; exact Multiset.cons_le_cons a_g (by rw [hR]; exact Multiset.le_add_right _ _)
        have hT_c : (a_g ::ₘ R1).card = A.card - (p - 1) := by
          rw [Multiset.card_cons, hRc, ← hsub]; clear * - hAs2_card hm_ge2; omega
        have hmax := submultiset_sum_le_maxSum hT_le hT_c
        rw [← hAs2s, Multiset.sum_cons] at hmax
        have hR1_ge : 1 * R1.card ≤ R1.sum := multiset_sum_ge_mul_card_comm (fun a ha =>
          hA_pos a (Multiset.mem_of_mem_erase (by rw [hR]; exact Multiset.mem_add.mpr (Or.inl ha))))
        rw [one_mul, hRc] at hR1_ge; clear * - hmax hR1_ge hAs2_card hm_ge2 hag1 hag2; omega
      have h1 : r * B_sc.sum ≤ r * m + r := by
        have := Nat.mul_le_mul_left r hBsum_le; rw [mul_add, mul_one] at this; exact this
      have h2 : r * m ≤ r * As2.sum := Nat.mul_le_mul_left r hAs2_ge_m
      have hmx_2r : 2 * r ≤ mx := by
        have := hA_le_mx a_g ha_g; have h2a : 2 ≤ a_g := by clear * - hag1 hag2; omega
        have hmul := Nat.mul_le_mul_left r h2a; clear * - this hmul; omega
      clear * - hmx_ineq h1 h2 hmx_2r; omega
    have hr_eq3 : r = 3 := by
      by_contra hne3
      have hr5 : 5 ≤ r := by rcases hr_odd with ⟨m0, rfl⟩; clear * - hr3 hne3; omega
      have hB_m := hBsum_le_r5 hr5
      have h1 : r * B_sc.sum ≤ r * (m - 1) + r := by
        have : B_sc.sum ≤ (m - 1) + 1 := by clear * - hB_m hm_ge2; omega
        have := Nat.mul_le_mul_left r this; rwa [mul_add, mul_one] at this
      have h2 : r * (m - 1) ≤ r * As2.sum := Nat.mul_le_mul_left r hAs2_sum
      clear * - hmx_ineq h1 h2 hmx_r; omega
    have hA_all1 : A = Multiset.replicate A.card 1 :=
      Multiset.eq_replicate.mpr ⟨rfl, fun a ha => le_antisymm (hag_eq1 ▸ hA_le_ag a ha) (hA_pos a ha)⟩
    have hmx_le5 : mx ≤ 5 := by
      have h1 : 3 * B_sc.sum ≤ 3 * (m - 1) + 6 := by
        have : B_sc.sum ≤ (m - 1) + 2 := by clear * - hBsum_le hm_ge2; omega
        clear * - this; omega
      have h2 : 3 * (m - 1) ≤ 3 * As2.sum := Nat.mul_le_mul_left 3 hAs2_sum
      rw [hr_eq3] at hmx_ineq; clear * - hmx_ineq h1 h2; omega
    subst hr_eq3
    set v0 : ℕ := mx - 1
    have hv0_2 : 2 ≤ v0 := by clear * - hmx3; dsimp only [v0]; omega
    have hA_sum_eq : A.sum = A.card := by rw [hA_all1]; simp
    have hd_eq_3 : d = v0 + 3 * (A.card + 1) := by
      rw [← hX_sum, hXs, hA_sum_eq]; dsimp only [v0]; clear * - hmx3; omega
    have hd3 : 3 ∣ (d - v0) := ⟨A.card + 1, by clear * - hd_eq_3; omega⟩
    have hd_div : (d - v0) / 3 = A.card + 1 := by
      have h1 : 3 * ((d - v0) / 3) = 3 * (A.card + 1) := by rw [Nat.mul_div_cancel' hd3]; clear * - hd_eq_3; omega
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) h1
    have hB_le_A : B_sc.sum ≤ A.card := by
      have h1 : A.card = p - 1 + As2.card := by
        have hc := congrArg Multiset.card hAsp; rw [Multiset.card_add, hAs1c] at hc; exact hc
      clear * - h1 hBsum_le hAs2_card hB_card hB_le_p2 hm_ge2; dsimp only [m] at hBsum_le hAs2_card; omega
    have hmy_eq : my = v0 + 3 * (A.card + 1 - B_sc.sum) := by
      rw [hA_sum_eq] at hsum_eq
      have h1 : 3 * (A.card + 1 - B_sc.sum) + 3 * B_sc.sum = 3 * (A.card + 1) := by
        rw [← mul_add, Nat.sub_add_cancel (by clear * - hB_le_A; omega)]
      dsimp only [v0]; clear * - hsum_eq h1 hmx3; omega
    refine h3_s2_c2k_pref (r := 3) (v0 := v0) (k := Y.card) hd_eq hpq le_rfl hv0_2
      (by clear * - hmy_eq; omega) (by dsimp only [v0]; clear * - hmx3; omega)
      hd3 ⟨A.card + 1 - B_sc.sum, by clear * - hmy_eq; omega⟩
      (by rw [hd_div, hYc]; clear * - hAB_sum_card hp4; omega)
      (by rw [hYc]; clear * - hB_card; omega)
      (by rw [hYc]; clear * - hB_le_p2 hp4; omega)
      (by rw [hXc, hYc]; clear * - hB_le_p2 hA_ge_p1; omega)
      le_rfl hX_sum hY_sum hXY_pq hX_eq hY_eq hA_pos hB_pos
      (by rw [hA_all1, Multiset.count_replicate_self, hXc, hYc]; clear * - hB_card; omega)
      (by rw [Nat.sub_self]; exact Nat.zero_le _)
  -- Now dispatch: at least one of `1 ∈ A` or `1 ∈ B_sc` holds; analyze why both `Alt-XY` failed!
  by_cases h1A : 1 ∈ A
  · by_cases h1B : 1 ∈ B_sc
    · by_cases hB_hi : (a_g : ℤ) < (minSum ((B_rem.erase 1).sort (· ≤ ·)) ((p - 2) - min A_rem.card (p - 2)) : ℤ) -
          (maxSum (A_rem.sort (· ≤ ·)) (min A_rem.card (p - 2)) : ℤ)
      · exact hB_HI_close h1B hB_hi
      · by_cases hA_lo : (maxSum (B_rem.sort (· ≤ ·)) ((p - 2) - ((p - 2) - B_rem.card)) : ℤ) -
            (minSum ((A_rem.erase 1).sort (· ≤ ·)) ((p - 2) - B_rem.card) : ℤ) < L_alt
        · exact hA_LO_close h1A hA_lo
        · exfalso
          push Not at hB_hi hA_lo
          have hA_hi : (a_g : ℤ) < (minSum (B_rem.sort (· ≤ ·)) ((p - 2) - min (A_rem.erase 1).card (p - 2)) : ℤ) -
              (maxSum ((A_rem.erase 1).sort (· ≤ ·)) (min (A_rem.erase 1).card (p - 2)) : ℤ) := by
            by_contra h; push Not at h; exact hAltA ⟨h1A, hA_lo, h⟩
          have hB_lo : (maxSum ((B_rem.erase 1).sort (· ≤ ·)) ((p - 2) - ((p - 2) - (B_rem.erase 1).card)) : ℤ) -
              (minSum (A_rem.sort (· ≤ ·)) ((p - 2) - (B_rem.erase 1).card) : ℤ) < L_alt := by
            by_contra h; push Not at h; exact hAltB ⟨h1B, h, hB_hi⟩
          have hAf_lt : (A_rem.erase 1).card < p - 2 := by
            by_contra hge; push Not at hge
            rw [min_eq_right hge, Nat.sub_self, minSum_zero, Nat.cast_zero, zero_sub] at hA_hi
            clear * - hA_hi hag1; omega
          have hA_le_p1 : A.card ≤ p - 1 := by
            rw [Multiset.card_erase_of_mem (h1_Arem h1A), Nat.pred_eq_sub_one, hArem_c] at hAf_lt
            clear * - hAf_lt hA_card hp4; omega
          have hBf_lt : (B_rem.erase 1).card < p - 2 := by
            by_contra hge; push Not at hge
            have hsub : p - 2 - (B_rem.erase 1).card = 0 := Nat.sub_eq_zero_of_le hge
            rw [hsub, Nat.sub_zero, minSum_zero, Nat.cast_zero, sub_zero] at hB_lo
            have hmax_ge : 2 ≤ maxSum ((B_rem.erase 1).sort (· ≤ ·)) (p - 2) := by
              rcases multiset_split_maxSum (B_rem.erase 1) (p - 2) hge with ⟨S, _, hsp, hSc, hSs, _, _⟩
              have h1 : 1 * S.card ≤ S.sum := multiset_sum_ge_mul_card_comm (fun b hb =>
                hB_pos b (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase (by rw [hsp]; exact Multiset.mem_add.mpr (Or.inl hb)))))
              rw [one_mul, hSc, hSs] at h1; clear * - h1 hp4; omega
            clear * - hB_lo hmax_ge hL_le1; omega
          have hB_le_p1 : B_sc.card ≤ p - 1 := by
            rw [Multiset.card_erase_of_mem (h1_Brem h1B), Nat.pred_eq_sub_one, hBrem_c] at hBf_lt
            clear * - hBf_lt hB_card hp4; omega
          by_cases hA_eq_p1 : A.card = p - 1
          · -- `A.card = p - 1` and `1 ∈ B_rem`: `minSum(B_rem, 1) = 1`, contradicting `hA_hi`!
            have hAf_c : (A_rem.erase 1).card = p - 3 := by
              rw [Multiset.card_erase_of_mem (h1_Arem h1A), Nat.pred_eq_sub_one, hArem_c, hA_eq_p1]
              clear * - hp4; omega
            rw [hAf_c, min_eq_left (by clear * - hp4; omega)] at hA_hi
            have hsub1 : p - 2 - (p - 3) = 1 := by clear * - hp4; omega
            rw [hsub1] at hA_hi
            have hmin1 : minSum (B_rem.sort (· ≤ ·)) 1 = 1 :=
              minSum_eq_self_of_count_one (fun b hb => hB_pos b (Multiset.mem_of_mem_erase hb))
                (Multiset.count_pos.mpr (h1_Brem h1B))
            have hmaxA : maxSum ((A_rem.erase 1).sort (· ≤ ·)) (p - 3) = (A_rem.erase 1).sum := by
              rcases multiset_split_maxSum (A_rem.erase 1) (p - 3) (by rw [hAf_c]) with ⟨S, R, hsp, hSc, hSs, _, _⟩
              have hR0 : R = 0 := Multiset.card_eq_zero.mp (by have := congrArg Multiset.card hsp; rw [Multiset.card_add, hSc, hAf_c] at this; clear * - this; omega)
              rw [hR0, add_zero] at hsp; rw [← hSs, ← hsp]
            have hA_sum_ge : 1 ≤ (A_rem.erase 1).sum := by
              have h1 : 1 * (A_rem.erase 1).card ≤ (A_rem.erase 1).sum :=
                multiset_sum_ge_mul_card_comm (fun a ha => hA_pos a (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase ha)))
              rw [one_mul, hAf_c] at h1; clear * - h1 hp4; omega
            rw [hmin1, hmaxA] at hA_hi; clear * - hA_hi hA_sum_ge hag1; omega
          · have hA_le_p2 : A.card ≤ p - 2 := by clear * - hA_le_p1 hA_eq_p1; omega
            have hB_eq_p1 : B_sc.card = p - 1 := by clear * - hA_le_p2 hB_le_p1 hAB_sum_card hpq; omega
            have hA_eq_p2 : A.card = p - 2 := by clear * - hA_le_p2 hB_eq_p1 hAB_sum_card hpq; omega
            -- `|A| = p - 2, |B_sc| = p - 1`: `B_rem.card = p - 2`! Check `(B-LO)` -> forces `p = 4, B_sc = {1,1,1}`!
            have hBf_c : (B_rem.erase 1).card = p - 3 := by
              rw [Multiset.card_erase_of_mem (h1_Brem h1B), Nat.pred_eq_sub_one, hBrem_c, hB_eq_p1]
              clear * - hp4; omega
            rw [hBf_c] at hB_lo
            have hsub1 : p - 2 - (p - 3) = 1 := by clear * - hp4; omega
            rw [hsub1] at hB_lo
            have hsub2 : p - 2 - 1 = p - 3 := by clear * - hp4; omega
            rw [hsub2] at hB_lo
            have hminA1 : minSum (A_rem.sort (· ≤ ·)) 1 = 1 :=
              minSum_eq_self_of_count_one (fun a ha => hA_pos a (Multiset.mem_of_mem_erase ha))
                (Multiset.count_pos.mpr (h1_Arem h1A))
            have hmaxB : maxSum ((B_rem.erase 1).sort (· ≤ ·)) (p - 3) = (B_rem.erase 1).sum := by
              rcases multiset_split_maxSum (B_rem.erase 1) (p - 3) (by rw [hBf_c]) with ⟨S, R, hsp, hSc, hSs, _, _⟩
              have hR0 : R = 0 := Multiset.card_eq_zero.mp (by have := congrArg Multiset.card hsp; rw [Multiset.card_add, hSc, hBf_c] at this; clear * - this; omega)
              rw [hR0, add_zero] at hsp; rw [← hSs, ← hsp]
            have hBf_sum_ge : p - 3 ≤ (B_rem.erase 1).sum := by
              have h1 : 1 * (B_rem.erase 1).card ≤ (B_rem.erase 1).sum :=
                multiset_sum_ge_mul_card_comm (fun b hb => hB_pos b (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hb)))
              rw [one_mul, hBf_c] at h1; exact h1
            rw [hminA1, hmaxB] at hB_lo
            have hp_eq4 : p = 4 := by clear * - hB_lo hBf_sum_ge hL_le1 hp4; omega
            have hL_eq1 : L_alt = 1 := by clear * - hB_lo hBf_sum_ge hp_eq4 hL_le1; omega
            have hB_sum_eq3 : B_sc.sum = 3 := by
              have hbg_eq1 : b_g = 1 := by clear * - hL_eq1 hL_bg2 hbg1; omega
              have hAll : B_sc = Multiset.replicate B_sc.card 1 :=
                Multiset.eq_replicate.mpr ⟨rfl, fun b hb => le_antisymm (hbg_eq1 ▸ hB_le_bg b hb) (hB_pos b hb)⟩
              rw [hAll, Multiset.sum_replicate, smul_eq_mul, mul_one, hB_eq_p1, hp_eq4]
            have hBrem_all1 : B_rem = Multiset.replicate 2 1 := by
              have hbg_eq1 : b_g = 1 := by clear * - hL_eq1 hL_bg2 hbg1; omega
              have hAll : ∀ b ∈ B_rem, b = 1 := fun b hb =>
                le_antisymm (hbg_eq1 ▸ hB_le_bg b (Multiset.mem_of_mem_erase hb)) (hB_pos b (Multiset.mem_of_mem_erase hb))
              exact Multiset.eq_replicate.mpr ⟨by rw [hBrem_c, hB_eq_p1, hp_eq4], hAll⟩
            -- Now `p = 4, A.card = 2, A_rem.erase 1 = 0`, `minSum(B_rem, 2) = 2`, so `hA_hi` says `a_g < 2` -> `A = {1, 1}`, `B_sc = {1, 1, 1}`!
            have hAf0 : (A_rem.erase 1).card = 0 := by
              rw [Multiset.card_erase_of_mem (h1_Arem h1A), Nat.pred_eq_sub_one, hArem_c, hA_eq_p2, hp_eq4]
            rw [hAf0, hp_eq4] at hA_hi
            simp only [Nat.min_eq_left (Nat.zero_le 2), Nat.sub_zero, maxSum_zero] at hA_hi
            simp only [Nat.cast_zero, sub_zero] at hA_hi
            have hminB2 : minSum (B_rem.sort (· ≤ ·)) 2 = 2 := by
              rw [hBrem_all1]
              exact minSum_eq_self_of_count_one (fun b hb => by rw [Multiset.mem_replicate] at hb; rw [hb.2]) (by simp)
            rw [hminB2] at hA_hi
            have hag_eq1 : a_g = 1 := by clear * - hA_hi hag1; omega
            have hbg_eq1 : b_g = 1 := by clear * - hL_eq1 hL_bg2 hbg1; omega
            exact hall1 ⟨hag_eq1, hbg_eq1⟩
    · -- `1 ∈ A ∧ 1 ∉ B_sc`: ALL `n1 ≥ p` ones are in `A`, so `|A| ≥ p`, `(A-HI)` CANNOT fail!
      have hB_cnt0 : B_sc.count 1 = 0 := Multiset.count_eq_zero.mpr h1B
      have hA_ge_p : p ≤ A.card := by clear * - hn1 hB_cnt0 hA_cnt_le; omega
      have hAf_ge : p - 2 ≤ (A_rem.erase 1).card := by
        rw [Multiset.card_erase_of_mem (h1_Arem h1A), Nat.pred_eq_sub_one, hArem_c]
        clear * - hA_ge_p hp4; omega
      have hA_hi_ok : (minSum (B_rem.sort (· ≤ ·)) ((p - 2) - min (A_rem.erase 1).card (p - 2)) : ℤ) -
          (maxSum ((A_rem.erase 1).sort (· ≤ ·)) (min (A_rem.erase 1).card (p - 2)) : ℤ) ≤ (a_g : ℤ) := by
        rw [min_eq_right hAf_ge, Nat.sub_self, minSum_zero, Nat.cast_zero, zero_sub]
        clear * - hag1; omega
      have hA_lo : (maxSum (B_rem.sort (· ≤ ·)) ((p - 2) - ((p - 2) - B_rem.card)) : ℤ) -
          (minSum ((A_rem.erase 1).sort (· ≤ ·)) ((p - 2) - B_rem.card) : ℤ) < L_alt := by
        by_contra h; push Not at h; exact hAltA ⟨h1A, h, hA_hi_ok⟩
      exact hA_LO_close h1A hA_lo
  · -- `1 ∉ A`: ALL `n1 ≥ p` ones are in `B_sc`, so `|B_sc| ≥ p`, `(B-LO)` CANNOT fail!
    have hA_cnt0 : A.count 1 = 0 := Multiset.count_eq_zero.mpr h1A
    have hB_ge_p : p ≤ B_sc.card := by clear * - hn1 hA_cnt0 hB_cnt_le; omega
    have h1B : 1 ∈ B_sc := Multiset.count_pos.mp (by clear * - hn1 hA_cnt0 hp4; omega)
    have hBf_ge : p - 2 ≤ (B_rem.erase 1).card := by
      rw [Multiset.card_erase_of_mem (h1_Brem h1B), Nat.pred_eq_sub_one, hBrem_c]
      clear * - hB_ge_p hp4; omega
    have hB_lo_ok : L_alt ≤ (maxSum ((B_rem.erase 1).sort (· ≤ ·)) ((p - 2) - ((p - 2) - (B_rem.erase 1).card)) : ℤ) -
        (minSum (A_rem.sort (· ≤ ·)) ((p - 2) - (B_rem.erase 1).card) : ℤ) := by
      have hsub : p - 2 - (B_rem.erase 1).card = 0 := Nat.sub_eq_zero_of_le hBf_ge
      rw [hsub, Nat.sub_zero, minSum_zero, Nat.cast_zero, sub_zero]
      have hmax_ge : 2 ≤ maxSum ((B_rem.erase 1).sort (· ≤ ·)) (p - 2) := by
        rcases multiset_split_maxSum (B_rem.erase 1) (p - 2) hBf_ge with ⟨S, _, hsp, hSc, hSs, _, _⟩
        have h1 : 1 * S.card ≤ S.sum := multiset_sum_ge_mul_card_comm (fun b hb =>
          hB_pos b (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase (by rw [hsp]; exact Multiset.mem_add.mpr (Or.inl hb)))))
        rw [one_mul, hSc, hSs] at h1; clear * - h1 hp4; omega
      clear * - hmax_ge hL_le1; omega
    have hB_hi : (a_g : ℤ) < (minSum ((B_rem.erase 1).sort (· ≤ ·)) ((p - 2) - min A_rem.card (p - 2)) : ℤ) -
        (maxSum (A_rem.sort (· ≤ ·)) (min A_rem.card (p - 2)) : ℤ) := by
      by_contra h; push Not at h; exact hAltB ⟨h1B, hB_lo_ok, h⟩
    exact hB_HI_close h1B hB_hi

/-- Convenience wrapper for `h3_s2_m1_driver` when `(A2 + B2).count 1 = 1` (handles `A2 = 0` and
    `B2 = 0` via singleton stars and `A2 ≠ 0 ∧ B2 ≠ 0` via `edgeAt_of_r_scaled_one`). -/

private lemma proof_H2 :
    root_H2 := by
  intro d p q s mx my r X Y A B_sc hd_eq hp4 hpq hr3 hr_odd hmx3 hmy3
    hX_sum hY_sum hXY_pq hX_eq hY_eq hA_card hB_card hA_pos hB_pos hA_le hB_le hn1_ge
  exact h3_s2_n1_ge_p hd_eq hp4 hpq hr3 hr_odd hmx3 hmy3 hX_sum hY_sum hXY_pq hX_eq hY_eq
    hA_card hB_card hA_pos hB_pos hA_le hB_le hn1_ge

private lemma multiset_sort_spec (M : Multiset ℕ) :
    let L := M.sort (· ≤ ·)
    L.Pairwise (· ≤ ·) ∧ (L : Multiset ℕ) = M ∧ L.length = M.card ∧ L.sum = M.sum ∧
    (∀ x, x ∈ L ↔ x ∈ M) := by
  refine ⟨Multiset.pairwise_sort M (· ≤ ·), Multiset.sort_eq M (· ≤ ·),
    Multiset.length_sort (· ≤ ·), ?_, fun x => Multiset.mem_sort (· ≤ ·)⟩
  rw [← Multiset.sum_coe, Multiset.sort_eq]

/-- Universal `w1 ≠ v1` marked-edge multi-tree whenever `2 ∈ br + cr` and every other element
    of `br + cr` is `≥ 3` (automatic in Section 5 since `M.count 2 = 1`, ZERO odd needed!). -/

private lemma edgeAt_of_r_scaled_pair {d2 r w2 v2 a0 a1 : ℕ} {A2 B2 : Multiset ℕ}
    (hr : 2 ≤ r) (hw2 : 1 ≤ w2) (hv2 : 1 ≤ v2) (hne : w2 ≠ v2)
    (hA2_ne : A2 ≠ 0) (hB2_ne : B2 ≠ 0)
    (ha0 : 2 ≤ a0) (hndvd : ¬ a0 ∣ a1)
    (hge : ∀ z ∈ A2 + B2, a0 ≤ z)
    (hsumB : w2 + (A2.map (r * ·)).sum = d2) (hsumC : v2 + (B2.map (r * ·)).sum = d2)
    (hdiv : ∀ g : ℕ, 1 ≤ g →
      g ∣ Int.natAbs ((B2.sum : ℤ) - (A2.sum : ℤ)) →
      (∀ z ∈ A2 + B2, g ∣ z) → g ∣ a0 ∧ g ∣ a1) :
    HasMultiTreeEdgeAt d2 (w2 ::ₘ A2.map (r * ·)) (v2 ::ₘ B2.map (r * ·)) w2 v2 := by
  refine edgeAt_of_r_scaled hr hw2 hv2 hne hA2_ne hB2_ne
    (fun a ha => by have := hge a (Multiset.mem_add.mpr (Or.inl ha)); clear * - ha0 this; omega)
    (fun b hb => by have := hge b (Multiset.mem_add.mpr (Or.inr hb)); clear * - ha0 this; omega)
    hsumB hsumC ?_
  intro g hg1 hgdiff hgmem
  have h2g : 2 * g ≤ a0 := by
    rcases eq_or_lt_of_le hg1 with rfl | hg2
    · clear * - ha0; omega
    · rcases hdiv g hg1 hgdiff hgmem with ⟨⟨k, hk⟩, hga1⟩
      have hk_ne0 : k ≠ 0 := fun h => by rw [h, mul_zero] at hk; clear * - ha0 hk; omega
      have hk_ne1 : k ≠ 1 := fun h => by rw [h, mul_one] at hk; rw [hk] at hndvd; exact hndvd hga1
      have hk2 : 2 ≤ k := by clear * - hk_ne0 hk_ne1; omega
      have := Nat.mul_le_mul_left g hk2; clear * - this hk; omega
  have hsum_ge : (2 * g) * (A2 + B2).card ≤ (A2 + B2).sum :=
    multiset_sum_ge_mul_card_comm (fun z hz => le_trans h2g (hge z hz))
  rw [Multiset.sum_add, Multiset.card_add] at hsum_ge
  have hsub : (2 * (A2.card + B2.card) - 1) * g ≤ 2 * g * (A2.card + B2.card) := by
    have : 2 * g * (A2.card + B2.card) = (2 * (A2.card + B2.card)) * g := by ring
    rw [this]; exact Nat.mul_le_mul_right g (Nat.sub_le _ _)
  exact le_trans hsub hsum_ge

private lemma h3_s2_n0_const_tie {d p q s mx my r cA cB : ℕ}
    {X Y A B_sc A1 A2 B1 B2 : Multiset ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p)
    (hr3 : 3 ≤ r) (hr_odd : Odd r) (hmx3 : 3 ≤ mx) (hmy3 : 3 ≤ my)
    (hcA2 : 2 ≤ cA) (hcB2 : 2 ≤ cB) (hcop_AB : Nat.Coprime cA cB)
    (hX_sum : X.sum = d) (hY_sum : Y.sum = d) (hXY_pq : X.card + Y.card = p + q)
    (hX_eq : X = mx ::ₘ 2 ::ₘ A.map (r * ·)) (hY_eq : Y = my ::ₘ B_sc.map (r * ·))
    (hA_split : A1 + A2 = A) (hB_split : B1 + B2 = B_sc)
    (hA_const : ∀ a ∈ A, a = cA) (hB_const : ∀ b ∈ B_sc, b = cB)
    (hA_le : ∀ a ∈ A, r * a ≤ mx)
    (hcard1 : A1.card + B1.card = p - 2)
    (hA2_ne : A2 ≠ 0) (hB2_ne : B2 ≠ 0) (htie : A2.sum = B2.sum) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = X ∧ fullCycleType z = Y ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hmap_sum : ∀ S : Multiset ℕ, (S.map (r * ·)).sum = r * S.sum := fun S => by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih, mul_add]
  have hsum_const : ∀ (S : Multiset ℕ) (c : ℕ), (∀ x ∈ S, x = c) → S.sum = S.card * c := fun S c hS => by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      rw [Multiset.sum_cons, Multiset.card_cons, hS a (Multiset.mem_cons_self _ _),
        ih (fun x hx => hS x (Multiset.mem_cons_of_mem hx))]; ring
  have hA2_c : ∀ a ∈ A2, a = cA := fun a ha => hA_const a (by rw [← hA_split]; exact Multiset.mem_add.mpr (Or.inr ha))
  have hB2_c : ∀ b ∈ B2, b = cB := fun b hb => hB_const b (by rw [← hB_split]; exact Multiset.mem_add.mpr (Or.inr hb))
  have hB1_c : ∀ b ∈ B1, b = cB := fun b hb => hB_const b (by rw [← hB_split]; exact Multiset.mem_add.mpr (Or.inl hb))
  have hA2s : A2.sum = A2.card * cA := hsum_const A2 cA hA2_c
  have hB2s : B2.sum = B2.card * cB := hsum_const B2 cB hB2_c
  have hcA_memA2 : cA ∈ A2 := by
    rcases Multiset.exists_mem_of_ne_zero hA2_ne with ⟨a, ha⟩; rwa [hA2_c a ha] at ha
  have hcB_memB2 : cB ∈ B2 := by
    rcases Multiset.exists_mem_of_ne_zero hB2_ne with ⟨b, hb⟩; rwa [hB2_c b hb] at hb
  have hrcA_le : r * cA ≤ mx := hA_le cA (by rw [← hA_split]; exact Multiset.mem_add.mpr (Or.inr hcA_memA2))
  have hD_tie_eq : (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ)) = (mx : ℤ) - (my : ℤ) + 2 := by
    have hXs : X.sum = mx + 2 + r * A1.sum + r * A2.sum := by
      rw [hX_eq, ← hA_split]; simp only [Multiset.sum_cons, Multiset.map_add, Multiset.sum_add, hmap_sum]; ring
    have hYs : Y.sum = my + r * B1.sum + r * B2.sum := by
      rw [hY_eq, ← hB_split]; simp only [Multiset.sum_cons, Multiset.map_add, Multiset.sum_add, hmap_sum]; ring
    have heq : (mx : ℤ) + 2 + (r : ℤ) * (A1.sum : ℤ) + (r : ℤ) * (A2.sum : ℤ) =
        (my : ℤ) + (r : ℤ) * (B1.sum : ℤ) + (r : ℤ) * (B2.sum : ℤ) := by
      exact_mod_cast (show mx + 2 + r * A1.sum + r * A2.sum = my + r * B1.sum + r * B2.sum by rw [← hXs, ← hYs, hX_sum, hY_sum])
    have htieZ : (A2.sum : ℤ) = (B2.sum : ℤ) := by exact_mod_cast htie
    rw [htieZ] at heq; rw [mul_sub]; linarith only [heq]
  by_cases hD_eq_cA : (B1.sum : ℤ) - (A1.sum : ℤ) = (cA : ℤ)
  · set A2' := A2.erase cA
    set B2' := B2.erase cB
    have hA_er : A = cA ::ₘ (A1 + A2') := by
      rw [← hA_split, ← Multiset.add_cons, Multiset.cons_erase hcA_memA2]
    have hB_er : B_sc = cB ::ₘ (B1 + B2') := by
      rw [← hB_split, ← Multiset.add_cons, Multiset.cons_erase hcB_memB2]
    have hX_alt : X = (r * cA) ::ₘ mx ::ₘ 2 ::ₘ (A1 + A2').map (r * ·) := by
      rw [hX_eq, hA_er, Multiset.map_cons, Multiset.cons_swap 2 (r * cA), Multiset.cons_swap mx (r * cA)]
    have hY_alt : Y = (r * cB) ::ₘ my ::ₘ (B1 + B2').map (r * ·) := by
      rw [hY_eq, hB_er, Multiset.map_cons, Multiset.cons_swap my (r * cB)]
    have hgcd_t2 : (mx ::ₘ A2'.map (r * ·) + (my ::ₘ B2'.map (r * ·))).gcd = 1 := by
      refine Nat.dvd_one.mp ?_
      set G := (mx ::ₘ A2'.map (r * ·) + (my ::ₘ B2'.map (r * ·))).gcd
      have hG_mx : G ∣ mx := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
      have hG_my : G ∣ my := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
      have hA2_ge : cB ∣ A2.card := hcop_AB.symm.dvd_of_dvd_mul_right ⟨B2.card, by rw [← hA2s, htie, hB2s, mul_comm]⟩
      have hB2_ge : cA ∣ B2.card := hcop_AB.dvd_of_dvd_mul_right ⟨A2.card, by rw [← hB2s, ← htie, hA2s, mul_comm]⟩
      have hA2_cB : cB ≤ A2.card := Nat.le_of_dvd (Multiset.card_pos.mpr hA2_ne) hA2_ge
      have hB2_cA : cA ≤ B2.card := Nat.le_of_dvd (Multiset.card_pos.mpr hB2_ne) hB2_ge
      have hA2'_ne : A2' ≠ 0 := Multiset.card_pos.mp (by rw [Multiset.card_erase_of_mem hcA_memA2, Nat.pred_eq_sub_one]; clear * - hA2_cB hcB2; omega)
      have hB2'_ne : B2' ≠ 0 := Multiset.card_pos.mp (by rw [Multiset.card_erase_of_mem hcB_memB2, Nat.pred_eq_sub_one]; clear * - hB2_cA hcA2; omega)
      have hcA_in : cA ∈ A2' := by
        rcases Multiset.exists_mem_of_ne_zero hA2'_ne with ⟨a, ha⟩
        rwa [hA2_c a (Multiset.mem_of_mem_erase ha)] at ha
      have hcB_in : cB ∈ B2' := by
        rcases Multiset.exists_mem_of_ne_zero hB2'_ne with ⟨b, hb⟩
        rwa [hB2_c b (Multiset.mem_of_mem_erase hb)] at hb
      have hG_rcA : G ∣ r * cA := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_map.mpr ⟨cA, hcA_in, rfl⟩))))
      have hG_rcB : G ∣ r * cB := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem (Multiset.mem_map.mpr ⟨cB, hcB_in, rfl⟩))))
      have hG_r : G ∣ r := by
        have h1 : G ∣ Nat.gcd (r * cA) (r * cB) := Nat.dvd_gcd hG_rcA hG_rcB
        rwa [Nat.gcd_mul_left, hcop_AB.gcd_eq_one, mul_one] at h1
      have hG_2 : G ∣ 2 := by
        have hG_rZ : (G : ℤ) ∣ (r : ℤ) := Int.ofNat_dvd.mpr hG_r
        have hG_diff : (G : ℤ) ∣ (mx : ℤ) - (my : ℤ) + 2 :=
          dvd_trans hG_rZ ⟨(B1.sum : ℤ) - (A1.sum : ℤ), hD_tie_eq.symm⟩
        have h2Z : (G : ℤ) ∣ ((mx : ℤ) - (my : ℤ) + 2) - ((mx : ℤ) - (my : ℤ)) :=
          dvd_sub hG_diff (dvd_sub (Int.ofNat_dvd.mpr hG_mx) (Int.ofNat_dvd.mpr hG_my))
        exact Int.ofNat_dvd.mp (by simpa using h2Z)
      have hcop_2r : Nat.gcd 2 r = 1 := by rcases hr_odd with ⟨m, rfl⟩; simp [Nat.gcd_comm]
      rw [← hcop_2r]; exact Nat.dvd_gcd hG_2 hG_r
    refine h3_s2_alt_driver hd_eq hp4 hr3 hmx3 hmy3 (by clear * - hcA2; omega) (by clear * - hcB2; omega)
      hX_sum hY_sum hXY_pq hX_alt hY_alt rfl rfl
      (fun a ha => by rw [hA_const a (by rw [hA_er]; exact Multiset.mem_cons_of_mem ha)]; clear * - hcA2; omega)
      (fun b hb => by rw [hB_const b (by rw [hB_er]; exact Multiset.mem_cons_of_mem hb)]; clear * - hcB2; omega)
      hcard1 ?_ ?_ hgcd_t2
    · rw [hD_eq_cA]
      have h1 : 12 ≤ r * (cA + cB) := Nat.mul_le_mul hr3 (by clear * - hcA2 hcB2; omega : 4 ≤ cA + cB)
      rw [mul_add] at h1
      have h2 : (12 : ℤ) ≤ (r : ℤ) * (cA : ℤ) + (r : ℤ) * (cB : ℤ) := by exact_mod_cast h1
      linarith only [h2]
    · rw [hD_eq_cA]
  · set A1' := cA ::ₘ A1
    set A2' := A2.erase cA
    have hA_sp' : A1' + A2' = A := by
      rw [← hA_split, Multiset.cons_add, add_comm A1, ← Multiset.cons_add, Multiset.cons_erase hcA_memA2, add_comm]
    have hcard1' : A1'.card + B1.card = p - 1 := by
      rw [Multiset.card_cons]; clear * - hcard1 hp4; omega
    have hdiff' : (B1.sum : ℤ) - (A1'.sum : ℤ) = (B1.sum : ℤ) - (A1.sum : ℤ) - (cA : ℤ) := by
      simp only [A1', Multiset.sum_cons, Nat.cast_add]; ring
    have hrcA_ge6 : 6 ≤ r * cA := by have := Nat.mul_le_mul hr3 hcA2; clear * - this; omega
    have hr_mul : (r : ℤ) * ((B1.sum : ℤ) - (A1'.sum : ℤ)) = (mx : ℤ) - (my : ℤ) + 2 - (r : ℤ) * (cA : ℤ) := by
      rw [hdiff', mul_sub, hD_tie_eq]
    refine h3_s2_m1_2inX2_driver hd_eq hp4 hr3 hmx3 hmy3 hX_sum hY_sum hXY_pq hX_eq hY_eq
      hA_sp' hB_split (fun a ha => by rw [hA_const a ha]; clear * - hcA2; omega)
      (fun b hb => by rw [hB_const b hb]; clear * - hcB2; omega) hcard1'
      (by rw [hr_mul]
          have h1 : (r : ℤ) * (cA : ℤ) ≤ (mx : ℤ) := by exact_mod_cast hrcA_le
          linarith only [h1])
      (by rw [hr_mul]
          have h1 : (6 : ℤ) ≤ (r : ℤ) * (cA : ℤ) := by exact_mod_cast hrcA_ge6
          linarith only [h1, hmy3])
      (by rw [hdiff']; intro h; exact hD_eq_cA (by linarith only [h]))
      (by rw [hr_mul]; intro h
          have h1 : (6 : ℤ) ≤ (r : ℤ) * (cA : ℤ) := by exact_mod_cast hrcA_ge6
          linarith only [h, h1]) ?_
    intro d1 w1 v1 hw1 hv1 hne1 hsumB hsumC
    by_cases hB10 : B1 = 0
    · have hY10 : B1.map (r * ·) = 0 := by simp [hB10]
      rw [hY10] at hsumC ⊢
      have hdv : d1 = v1 := by simpa using hsumC.symm
      rw [hdv] at hsumB ⊢
      exact edgeAt_symm (singleton_star_edgeAt hw1 (by simp [A1'])
        (fun x hx => by
          rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩
          rw [hA_const a (by rw [← hA_sp']; exact Multiset.mem_add.mpr (Or.inl ha))]
          clear * - hrcA_ge6; omega) hsumB)
    · refine edgeAt_of_r_scaled (by clear * - hr3; omega) hw1 hv1 hne1 Multiset.cons_ne_zero hB10
        (fun a ha => by rw [hA_const a (by rw [← hA_sp']; exact Multiset.mem_add.mpr (Or.inl ha))]; clear * - hcA2; omega)
        (fun b hb => by rw [hB1_c b hb]; clear * - hcB2; omega) hsumB hsumC ?_
      intro g _ _ hgmem
      have hgcA : g ∣ cA := hgmem cA (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
      have hgcB : g ∣ cB := by
        rcases Multiset.exists_mem_of_ne_zero hB10 with ⟨b, hb⟩
        rw [← hB1_c b hb]; exact hgmem b (Multiset.mem_add.mpr (Or.inr hb))
      have hg1 : g = 1 := Nat.dvd_one.mp (by rw [← hcop_AB.gcd_eq_one]; exact Nat.dvd_gcd hgcA hgcB)
      rw [hg1, mul_one]
      have hge2 : ∀ z ∈ A1' + B1, 2 ≤ z := fun z hz => by
        rcases Multiset.mem_add.mp hz with ha | hb
        · rw [hA_const z (by rw [← hA_sp']; exact Multiset.mem_add.mpr (Or.inl ha))]; exact hcA2
        · rw [hB1_c z hb]; exact hcB2
      have hsum_ge : 2 * (A1' + B1).card ≤ (A1' + B1).sum := multiset_sum_ge_mul_card_comm hge2
      rw [Multiset.card_add, Multiset.sum_add] at hsum_ge; clear * - hsum_ge; omega

/-- General tie-breaker for Stratum 2 `n1 = 0`: given `(A1, A2, B1, B2)` hitting `D = D_tie`
    with `a0 ::ₘ {a1} ≤ A2 + B2`, breaks the tie via 1-swap, transfer, `2 ∈ X2`, star, or `h3_s2_n0_const_tie`. -/

private lemma h3_s2_n0_break_tie {d p q s mx my r a0 a1 : ℕ}
    {X Y A B_sc A1 A2 B1 B2 : Multiset ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hr3 : 3 ≤ r) (hr_odd : Odd r) (hmx3 : 3 ≤ mx) (hmy3 : 3 ≤ my)
    (ha0 : 2 ≤ a0) (hndvd : ¬ a0 ∣ a1)
    (hX_sum : X.sum = d) (hY_sum : Y.sum = d) (hXY_pq : X.card + Y.card = p + q)
    (hX_eq : X = mx ::ₘ 2 ::ₘ A.map (r * ·)) (hY_eq : Y = my ::ₘ B_sc.map (r * ·))
    (hA_split : A1 + A2 = A) (hB_split : B1 + B2 = B_sc)
    (hA_ge : ∀ a ∈ A, a0 ≤ a) (hB_ge : ∀ b ∈ B_sc, a0 ≤ b)
    (hA_le : ∀ a ∈ A, r * a ≤ mx) (hB_le : ∀ b ∈ B_sc, r * b ≤ my)
    (hAB_gcd : (A + B_sc).gcd = 1)
    (hcard1 : A1.card + B1.card = p - 2)
    (hA2_ne : A2 ≠ 0) (hB2_ne : B2 ≠ 0) (htie : A2.sum = B2.sum)
    (hpair : a0 ::ₘ {a1} ≤ A2 + B2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = X ∧ fullCycleType z = Y ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hmap_sum : ∀ S : Multiset ℕ, (S.map (r * ·)).sum = r * S.sum := fun S => by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih, mul_add]
  have hA_pos : ∀ a ∈ A, 1 ≤ a := fun a ha => by have := hA_ge a ha; clear * - ha0 this; omega
  have hB_pos : ∀ b ∈ B_sc, 1 ≤ b := fun b hb => by have := hB_ge b hb; clear * - ha0 this; omega
  have hD_tie : (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ)) = (mx : ℤ) - (my : ℤ) + 2 := by
    have hXs : X.sum = mx + 2 + r * A1.sum + r * A2.sum := by
      rw [hX_eq, ← hA_split]; simp only [Multiset.sum_cons, Multiset.map_add, Multiset.sum_add, hmap_sum]; ring
    have hYs : Y.sum = my + r * B1.sum + r * B2.sum := by
      rw [hY_eq, ← hB_split]; simp only [Multiset.sum_cons, Multiset.map_add, Multiset.sum_add, hmap_sum]; ring
    have heq : (mx : ℤ) + 2 + (r : ℤ) * (A1.sum : ℤ) + (r : ℤ) * (A2.sum : ℤ) =
        (my : ℤ) + (r : ℤ) * (B1.sum : ℤ) + (r : ℤ) * (B2.sum : ℤ) := by
      exact_mod_cast (show mx + 2 + r * A1.sum + r * A2.sum = my + r * B1.sum + r * B2.sum by rw [← hXs, ← hYs, hX_sum, hY_sum])
    have htieZ : (A2.sum : ℤ) = (B2.sum : ℤ) := by exact_mod_cast htie
    rw [htieZ] at heq; rw [mul_sub]; linarith only [heq]
  have hpair_mem0 : a0 ∈ A2 + B2 := Multiset.mem_of_le hpair (Multiset.mem_cons_self _ _)
  have hpair_mem1 : a1 ∈ A2 + B2 := Multiset.mem_of_le hpair (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _))
  have hswapA : ∀ (x1 x2 : ℕ), x1 ∈ A1 → x2 ∈ A2 → x1 ≠ x2 →
      (4 : ℤ) - (my : ℤ) ≤ (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ) + (x1 : ℤ) - (x2 : ℤ)) →
      (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ) + (x1 : ℤ) - (x2 : ℤ)) ≤ (mx : ℤ) →
      ∃ x y z : Perm (Fin d), fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = X ∧ fullCycleType z = Y ∧ x * y * z = 1 ∧ Transitive x y z := by
    intro x1 x2 hx1 hx2 hne hlo hhi
    set A1' := x2 ::ₘ A1.erase x1
    set A2' := x1 ::ₘ A2.erase x2
    have hsp' : A1' + A2' = A := by
      rw [← hA_split]
      have h1 : x1 ::ₘ A1.erase x1 + (x2 ::ₘ A2.erase x2) = A1 + A2 := by
        rw [Multiset.cons_erase hx1, Multiset.cons_erase hx2]
      rw [← h1]; simp only [A1', A2', Multiset.cons_add, Multiset.add_cons, Multiset.cons_swap x2 x1]
    have hsumA1' : (A1'.sum : ℤ) = (A1.sum : ℤ) - (x1 : ℤ) + (x2 : ℤ) := by
      have h1 : A1.sum = x1 + (A1.erase x1).sum := by rw [← Multiset.sum_cons, Multiset.cons_erase hx1]
      have h2 : A1'.sum = x2 + (A1.erase x1).sum := Multiset.sum_cons _ _
      clear * - h1 h2; omega
    have hsumA2' : (A2'.sum : ℤ) = (A2.sum : ℤ) - (x2 : ℤ) + (x1 : ℤ) := by
      have h1 : A2.sum = x2 + (A2.erase x2).sum := by rw [← Multiset.sum_cons, Multiset.cons_erase hx2]
      have h2 : A2'.sum = x1 + (A2.erase x2).sum := Multiset.sum_cons _ _
      clear * - h1 h2; omega
    have hcard1' : A1'.card + B1.card = p - 2 := by
      have hc : A1'.card = A1.card := by
        rw [Multiset.card_cons, Multiset.card_erase_of_mem hx1, Nat.pred_eq_sub_one]
        have := Multiset.card_pos_iff_exists_mem.mpr ⟨x1, hx1⟩; clear * - this; omega
      rw [hc]; exact hcard1
    have hdiff_eq : (B1.sum : ℤ) - (A1'.sum : ℤ) = (B1.sum : ℤ) - (A1.sum : ℤ) + (x1 : ℤ) - (x2 : ℤ) := by
      linarith only [hsumA1']
    refine h3_s2_m1_driver hd_eq hp4 hpq hr3 hmx3 hmy3 hX_sum hY_sum hXY_pq hX_eq hY_eq
      hsp' hB_split hA_pos hB_pos hcard1' (by rw [hdiff_eq]; exact hlo) (by rw [hdiff_eq]; exact hhi)
      (by rw [hdiff_eq]; intro h
          have hexp : (r : ℤ) * ((x1 : ℤ) - (x2 : ℤ)) =
              (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ) + (x1 : ℤ) - (x2 : ℤ)) -
              (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ)) := by ring
          have h0 : (r : ℤ) * ((x1 : ℤ) - (x2 : ℤ)) = 0 := by linarith only [hexp, h, hD_tie]
          rcases mul_eq_zero.mp h0 with hr0 | hx0
          · clear * - hr3 hr0; omega
          · exact hne (by clear * - hx0; omega)) ?_
    intro d2 w2 v2 hw2 hv2 hne2 hsumB hsumC
    refine edgeAt_of_r_scaled_pair (by clear * - hr3; omega) hw2 hv2 hne2 Multiset.cons_ne_zero hB2_ne
      ha0 hndvd (fun z hz => by
        rcases Multiset.mem_add.mp hz with ha | hb
        · exact hA_ge z (by rw [← hsp']; exact Multiset.mem_add.mpr (Or.inr ha))
        · exact hB_ge z (by rw [← hB_split]; exact Multiset.mem_add.mpr (Or.inr hb)))
      hsumB hsumC ?_
    intro g _ hgdiff hgmem
    have hgx1 : g ∣ x1 := hgmem x1 (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
    have hgd : g ∣ Int.natAbs ((x2 : ℤ) - (x1 : ℤ)) := by
      have h1 : (B2.sum : ℤ) - (A2'.sum : ℤ) = (x2 : ℤ) - (x1 : ℤ) := by
        have : (A2.sum : ℤ) = (B2.sum : ℤ) := by exact_mod_cast htie
        linarith only [this, hsumA2']
      rwa [h1] at hgdiff
    have hgx2 : g ∣ x2 := by
      have hgdZ : (g : ℤ) ∣ (x2 : ℤ) - (x1 : ℤ) := Int.ofNat_dvd_left.mpr hgd
      have hgx1Z : (g : ℤ) ∣ (x1 : ℤ) := Int.ofNat_dvd.mpr hgx1
      have hsum : (g : ℤ) ∣ ((x2 : ℤ) - (x1 : ℤ)) + (x1 : ℤ) := dvd_add hgdZ hgx1Z
      rw [sub_add_cancel] at hsum; exact Int.ofNat_dvd.mp hsum
    have hgz_old : ∀ z ∈ A2 + B2, g ∣ z := fun z hz => by
      by_cases hzx2 : z = x2
      · rw [hzx2]; exact hgx2
      · have hz' : z ∈ A2' + B2 := by
          rcases Multiset.mem_add.mp hz with ha | hb
          · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem ((Multiset.mem_erase_of_ne hzx2).mpr ha)))
          · exact Multiset.mem_add.mpr (Or.inr hb)
        exact hgmem z hz'
    exact ⟨hgz_old a0 hpair_mem0, hgz_old a1 hpair_mem1⟩
  have hswapB : ∀ (y1 y2 : ℕ), y1 ∈ B1 → y2 ∈ B2 → y1 ≠ y2 →
      (4 : ℤ) - (my : ℤ) ≤ (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ) + (y2 : ℤ) - (y1 : ℤ)) →
      (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ) + (y2 : ℤ) - (y1 : ℤ)) ≤ (mx : ℤ) →
      ∃ x y z : Perm (Fin d), fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = X ∧ fullCycleType z = Y ∧ x * y * z = 1 ∧ Transitive x y z := by
    intro y1 y2 hy1 hy2 hne hlo hhi
    set B1' := y2 ::ₘ B1.erase y1
    set B2' := y1 ::ₘ B2.erase y2
    have hsp' : B1' + B2' = B_sc := by
      rw [← hB_split]
      have h1 : y1 ::ₘ B1.erase y1 + (y2 ::ₘ B2.erase y2) = B1 + B2 := by
        rw [Multiset.cons_erase hy1, Multiset.cons_erase hy2]
      rw [← h1]; simp only [B1', B2', Multiset.cons_add, Multiset.add_cons, Multiset.cons_swap y2 y1]
    have hsumB1' : (B1'.sum : ℤ) = (B1.sum : ℤ) - (y1 : ℤ) + (y2 : ℤ) := by
      have h1 : B1.sum = y1 + (B1.erase y1).sum := by rw [← Multiset.sum_cons, Multiset.cons_erase hy1]
      have h2 : B1'.sum = y2 + (B1.erase y1).sum := Multiset.sum_cons _ _
      clear * - h1 h2; omega
    have hsumB2' : (B2'.sum : ℤ) = (B2.sum : ℤ) - (y2 : ℤ) + (y1 : ℤ) := by
      have h1 : B2.sum = y2 + (B2.erase y2).sum := by rw [← Multiset.sum_cons, Multiset.cons_erase hy2]
      have h2 : B2'.sum = y1 + (B2.erase y2).sum := Multiset.sum_cons _ _
      clear * - h1 h2; omega
    have hcard1' : A1.card + B1'.card = p - 2 := by
      have hc : B1'.card = B1.card := by
        rw [Multiset.card_cons, Multiset.card_erase_of_mem hy1, Nat.pred_eq_sub_one]
        have := Multiset.card_pos_iff_exists_mem.mpr ⟨y1, hy1⟩; clear * - this; omega
      rw [hc]; exact hcard1
    have hdiff_eq : (B1'.sum : ℤ) - (A1.sum : ℤ) = (B1.sum : ℤ) - (A1.sum : ℤ) + (y2 : ℤ) - (y1 : ℤ) := by
      linarith only [hsumB1']
    refine h3_s2_m1_driver hd_eq hp4 hpq hr3 hmx3 hmy3 hX_sum hY_sum hXY_pq hX_eq hY_eq
      hA_split hsp' hA_pos hB_pos hcard1' (by rw [hdiff_eq]; exact hlo) (by rw [hdiff_eq]; exact hhi)
      (by rw [hdiff_eq]; intro h
          have hexp : (r : ℤ) * ((y2 : ℤ) - (y1 : ℤ)) =
              (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ) + (y2 : ℤ) - (y1 : ℤ)) -
              (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ)) := by ring
          have h0 : (r : ℤ) * ((y2 : ℤ) - (y1 : ℤ)) = 0 := by linarith only [hexp, h, hD_tie]
          rcases mul_eq_zero.mp h0 with hr0 | hy0
          · clear * - hr3 hr0; omega
          · exact hne (by clear * - hy0; omega)) ?_
    intro d2 w2 v2 hw2 hv2 hne2 hsumB hsumC
    refine edgeAt_of_r_scaled_pair (by clear * - hr3; omega) hw2 hv2 hne2 hA2_ne Multiset.cons_ne_zero
      ha0 hndvd (fun z hz => by
        rcases Multiset.mem_add.mp hz with ha | hb
        · exact hA_ge z (by rw [← hA_split]; exact Multiset.mem_add.mpr (Or.inr ha))
        · exact hB_ge z (by rw [← hsp']; exact Multiset.mem_add.mpr (Or.inr hb)))
      hsumB hsumC ?_
    intro g _ hgdiff hgmem
    have hgy1 : g ∣ y1 := hgmem y1 (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
    have hgd : g ∣ Int.natAbs ((y1 : ℤ) - (y2 : ℤ)) := by
      have h1 : (B2'.sum : ℤ) - (A2.sum : ℤ) = (y1 : ℤ) - (y2 : ℤ) := by
        have : (A2.sum : ℤ) = (B2.sum : ℤ) := by exact_mod_cast htie
        linarith only [this, hsumB2']
      rwa [h1] at hgdiff
    have hgy2 : g ∣ y2 := by
      have hgdZ : (g : ℤ) ∣ (y1 : ℤ) - (y2 : ℤ) := Int.ofNat_dvd_left.mpr hgd
      have hgy1Z : (g : ℤ) ∣ (y1 : ℤ) := Int.ofNat_dvd.mpr hgy1
      have hsub : (g : ℤ) ∣ (y1 : ℤ) - ((y1 : ℤ) - (y2 : ℤ)) := dvd_sub hgy1Z hgdZ
      rw [sub_sub_cancel] at hsub; exact Int.ofNat_dvd.mp hsub
    have hgz_old : ∀ z ∈ A2 + B2, g ∣ z := fun z hz => by
      by_cases hzy2 : z = y2
      · rw [hzy2]; exact hgy2
      · have hz' : z ∈ A2 + B2' := by
          rcases Multiset.mem_add.mp hz with ha | hb
          · exact Multiset.mem_add.mpr (Or.inl ha)
          · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem ((Multiset.mem_erase_of_ne hzy2).mpr hb)))
        exact hgmem z hz'
    exact ⟨hgz_old a0 hpair_mem0, hgz_old a1 hpair_mem1⟩
  by_cases hltA : ∃ x1 ∈ A1, ∃ x2 ∈ A2, x1 < x2
  · rcases hltA with ⟨x1, hx1, x2, hx2, hlt⟩
    have hx2_le : r * x2 ≤ mx := hA_le x2 (by rw [← hA_split]; exact Multiset.mem_add.mpr (Or.inr hx2))
    have hx1_ge : 6 ≤ r * x1 := by
      have := Nat.mul_le_mul hr3 (le_trans ha0 (hA_ge x1 (by rw [← hA_split]; exact Multiset.mem_add.mpr (Or.inl hx1))))
      clear * - this; omega
    have hexp : (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ) + (x1 : ℤ) - (x2 : ℤ)) =
        (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ)) + (r : ℤ) * (x1 : ℤ) - (r : ℤ) * (x2 : ℤ) := by ring
    exact hswapA x1 x2 hx1 hx2 (ne_of_lt hlt)
      (by have h1 : (r : ℤ) * (x2 : ℤ) ≤ (mx : ℤ) := by exact_mod_cast hx2_le
          have h2 : (6 : ℤ) ≤ (r : ℤ) * (x1 : ℤ) := by exact_mod_cast hx1_ge
          linarith only [hexp, hD_tie, h1, h2])
      (by have h1 : (r : ℤ) * (x1 : ℤ) < (r : ℤ) * (x2 : ℤ) := by nlinarith only [hr3, hlt]
          linarith only [hexp, hD_tie, h1, hmy3])
  by_cases hltB : ∃ y1 ∈ B1, ∃ y2 ∈ B2, y1 < y2
  · rcases hltB with ⟨y1, hy1, y2, hy2, hlt⟩
    have hy2_le : r * y2 ≤ my := hB_le y2 (by rw [← hB_split]; exact Multiset.mem_add.mpr (Or.inr hy2))
    have hy1_ge : 6 ≤ r * y1 := by
      have := Nat.mul_le_mul hr3 (le_trans ha0 (hB_ge y1 (by rw [← hB_split]; exact Multiset.mem_add.mpr (Or.inl hy1))))
      clear * - this; omega
    have hexp : (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ) + (y2 : ℤ) - (y1 : ℤ)) =
        (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ)) + (r : ℤ) * (y2 : ℤ) - (r : ℤ) * (y1 : ℤ) := by ring
    exact hswapB y1 y2 hy1 hy2 (ne_of_lt hlt)
      (by have h1 : (r : ℤ) * (y1 : ℤ) < (r : ℤ) * (y2 : ℤ) := by nlinarith only [hr3, hlt]
          linarith only [hexp, hD_tie, h1, hmx3])
      (by have h1 : (r : ℤ) * (y2 : ℤ) ≤ (my : ℤ) := by exact_mod_cast hy2_le
          have h2 : (6 : ℤ) ≤ (r : ℤ) * (y1 : ℤ) := by exact_mod_cast hy1_ge
          linarith only [hexp, hD_tie, h1, h2])
  by_cases hgtA : ∃ x1 ∈ A1, ∃ x2 ∈ A2, x2 < x1 ∧ r * x1 ≤ my - 2 + r * x2
  · rcases hgtA with ⟨x1, hx1, x2, hx2, hlt, hbd⟩
    have hexp : (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ) + (x1 : ℤ) - (x2 : ℤ)) =
        (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ)) + (r : ℤ) * (x1 : ℤ) - (r : ℤ) * (x2 : ℤ) := by ring
    exact hswapA x1 x2 hx1 hx2 (ne_of_gt hlt)
      (by have h1 : (r : ℤ) * (x2 : ℤ) < (r : ℤ) * (x1 : ℤ) := by nlinarith only [hr3, hlt]
          linarith only [hexp, hD_tie, h1, hmx3])
      (by have h1 : (r : ℤ) * (x1 : ℤ) ≤ (my : ℤ) - 2 + (r : ℤ) * (x2 : ℤ) := by
            have h1' : (r * x1 : ℤ) ≤ ((my - 2 + r * x2 : ℕ) : ℤ) := by exact_mod_cast hbd
            rw [Nat.cast_add, Nat.cast_mul] at h1'; clear * - h1' hmy3; omega
          linarith only [hexp, hD_tie, h1])
  by_cases hgtB : ∃ y1 ∈ B1, ∃ y2 ∈ B2, y2 < y1 ∧ r * y1 ≤ mx - 2 + r * y2
  · rcases hgtB with ⟨y1, hy1, y2, hy2, hlt, hbd⟩
    have hexp : (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ) + (y2 : ℤ) - (y1 : ℤ)) =
        (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ)) + (r : ℤ) * (y2 : ℤ) - (r : ℤ) * (y1 : ℤ) := by ring
    exact hswapB y1 y2 hy1 hy2 (ne_of_gt hlt)
      (by have h1 : (r : ℤ) * (y1 : ℤ) ≤ (mx : ℤ) - 2 + (r : ℤ) * (y2 : ℤ) := by
            have h1' : (r * y1 : ℤ) ≤ ((mx - 2 + r * y2 : ℕ) : ℤ) := by exact_mod_cast hbd
            rw [Nat.cast_add, Nat.cast_mul] at h1'; clear * - h1' hmx3; omega
          linarith only [hexp, hD_tie, h1])
      (by have h1 : (r : ℤ) * (y2 : ℤ) < (r : ℤ) * (y1 : ℤ) := by nlinarith only [hr3, hlt]
          linarith only [hexp, hD_tie, h1, hmy3])
  push Not at hltA hltB hgtA hgtB
  by_cases hneqA : ∃ x1 ∈ A1, ∃ x2 ∈ A2, x2 < x1
  · rcases hneqA with ⟨x1, hx1, x2, hx2, hlt⟩
    have hbig : my - 2 + r * x2 < r * x1 := hgtA x1 hx1 x2 hx2 hlt
    have hx1_le : r * x1 ≤ mx := hA_le x1 (by rw [← hA_split]; exact Multiset.mem_add.mpr (Or.inl hx1))
    have hmx_gt_my : my < mx := by
      have h1 : 6 ≤ r * x2 := by
        have := Nat.mul_le_mul hr3 (le_trans ha0 (hA_ge x2 (by rw [← hA_split]; exact Multiset.mem_add.mpr (Or.inr hx2))))
        clear * - this; omega
      clear * - hbig hx1_le h1; omega
    have hB1_ne : B1 ≠ 0 := by
      intro hB0; rw [hB0, Multiset.sum_zero, Nat.cast_zero, zero_sub, mul_neg] at hD_tie
      have hnn : (0 : ℤ) ≤ (r : ℤ) * (A1.sum : ℤ) := by positivity
      linarith only [hD_tie, hnn, hmx_gt_my]
    rcases Multiset.exists_mem_of_ne_zero hB1_ne with ⟨y1, hy1⟩
    have hy1_le : r * y1 ≤ my := hB_le y1 (by rw [← hB_split]; exact Multiset.mem_add.mpr (Or.inl hy1))
    have hB2_const : ∀ y2 ∈ B2, y2 = y1 := fun y2 hy2 => by
      rcases eq_or_lt_of_le (hltB y1 hy1 y2 hy2) with rfl | hlt2
      · rfl
      · exfalso
        have h1 := hgtB y1 hy1 y2 hy2 hlt2
        have h2 : 6 ≤ r * y2 := by
          have := Nat.mul_le_mul hr3 (le_trans ha0 (hB_ge y2 (by rw [← hB_split]; exact Multiset.mem_add.mpr (Or.inr hy2))))
          clear * - this; omega
        clear * - h1 hy1_le hmx_gt_my h2; omega
    have hA2_ge2 : 2 ≤ A2.card := by
      by_contra hc; push Not at hc
      have hc1 : A2.card = 1 := by have := Multiset.card_pos.mpr hA2_ne; clear * - hc this; omega
      have hA2_eq : A2 = {x2} := by
        have h1 : A2.erase x2 = 0 := Multiset.card_eq_zero.mp (by rw [Multiset.card_erase_of_mem hx2, hc1]; rfl)
        have h2 := Multiset.cons_erase hx2; rw [h1] at h2; simpa using h2.symm
      have hB2_sum : B2.sum = B2.card * y1 := by
        have hsc : ∀ (S : Multiset ℕ), (∀ z ∈ S, z = y1) → S.sum = S.card * y1 := fun S hS => by
          induction S using Multiset.induction_on with
          | empty => simp
          | cons b t ih =>
            rw [Multiset.sum_cons, Multiset.card_cons, hS b (Multiset.mem_cons_self _ _),
              ih (fun z hz => hS z (Multiset.mem_cons_of_mem hz))]; ring
        exact hsc B2 hB2_const
      have hx2_eq : x2 = B2.card * y1 := by rw [← hB2_sum, ← htie, hA2_eq]; simp
      have hy1_dvd : ∀ z ∈ A2 + B2, y1 ∣ z := fun z hz => by
        rcases Multiset.mem_add.mp hz with ha | hb
        · rw [hA2_eq, Multiset.mem_singleton] at ha; rw [ha, hx2_eq]; exact dvd_mul_left y1 _
        · rw [hB2_const z hb]
      have ha0_le_y1 : a0 ≤ y1 := hB_ge y1 (by rw [← hB_split]; exact Multiset.mem_add.mpr (Or.inl hy1))
      have hy1_le_a0 : y1 ≤ a0 := Nat.le_of_dvd (by clear * - ha0; omega) (hy1_dvd a0 hpair_mem0)
      have := hy1_dvd a1 hpair_mem1; rw [← le_antisymm ha0_le_y1 hy1_le_a0] at this; exact hndvd this
    by_cases hsum_le : r * y1 + r * x2 ≤ mx - 2
    · set A1' := x2 ::ₘ A1
      set A2' := A2.erase x2
      set B1' := B1.erase y1
      set B2' := y1 ::ₘ B2
      have hA_sp' : A1' + A2' = A := by
        rw [← hA_split, Multiset.cons_add, add_comm A1, ← Multiset.cons_add, Multiset.cons_erase hx2, add_comm]
      have hB_sp' : B1' + B2' = B_sc := by
        rw [← hB_split, Multiset.add_cons, ← Multiset.cons_add, Multiset.cons_erase hy1]
      have hA2'_ne : A2' ≠ 0 := Multiset.card_pos.mp (by rw [Multiset.card_erase_of_mem hx2, Nat.pred_eq_sub_one]; clear * - hA2_ge2; omega)
      have hsum_diff : (B1'.sum : ℤ) - (A1'.sum : ℤ) = (B1.sum : ℤ) - (A1.sum : ℤ) - (y1 : ℤ) - (x2 : ℤ) := by
        have h1 : B1.sum = y1 + B1'.sum := by rw [← Multiset.sum_cons, Multiset.cons_erase hy1]
        have h2 : A1'.sum = x2 + A1.sum := Multiset.sum_cons _ _
        clear * - h1 h2; omega
      have hcard1' : A1'.card + B1'.card = p - 2 := by
        rw [Multiset.card_cons, Multiset.card_erase_of_mem hy1, Nat.pred_eq_sub_one]
        have := Multiset.card_pos_iff_exists_mem.mpr ⟨y1, hy1⟩; clear * - this hcard1; omega
      have hexp : (r : ℤ) * ((B1'.sum : ℤ) - (A1'.sum : ℤ)) =
          (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ)) - ((r : ℤ) * (y1 : ℤ) + (r : ℤ) * (x2 : ℤ)) := by
        rw [hsum_diff]; ring
      refine h3_s2_m1_driver hd_eq hp4 hpq hr3 hmx3 hmy3 hX_sum hY_sum hXY_pq hX_eq hY_eq
        hA_sp' hB_sp' hA_pos hB_pos hcard1'
        (by rw [hexp]
            have h1 : (r : ℤ) * (y1 : ℤ) + (r : ℤ) * (x2 : ℤ) ≤ (mx : ℤ) - 2 := by
              have h1' : ((r * y1 + r * x2 : ℕ) : ℤ) ≤ ((mx - 2 : ℕ) : ℤ) := by exact_mod_cast hsum_le
              rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul] at h1'; clear * - h1' hmx3; omega
            linarith only [hD_tie, h1])
        (by rw [hexp]
            have hnn : (0 : ℤ) ≤ (r : ℤ) * (y1 : ℤ) + (r : ℤ) * (x2 : ℤ) := by positivity
            linarith only [hD_tie, hnn, hmy3])
        (by rw [hexp]; intro h
            have h1 : 1 ≤ y1 := hB_pos y1 (by rw [← hB_split]; exact Multiset.mem_add.mpr (Or.inl hy1))
            have h2 : 1 ≤ x2 := hA_pos x2 (by rw [← hA_split]; exact Multiset.mem_add.mpr (Or.inr hx2))
            nlinarith only [h, hD_tie, hr3, h1, h2]) ?_
      intro d2 w2 v2 hw2 hv2 hne2 hsumB hsumC
      refine edgeAt_of_r_scaled_pair (by clear * - hr3; omega) hw2 hv2 hne2 hA2'_ne Multiset.cons_ne_zero
        ha0 hndvd (fun z hz => by
          rcases Multiset.mem_add.mp hz with ha | hb
          · exact hA_ge z (by rw [← hA_sp']; exact Multiset.mem_add.mpr (Or.inr ha))
          · exact hB_ge z (by rw [← hB_sp']; exact Multiset.mem_add.mpr (Or.inr hb)))
        hsumB hsumC ?_
      intro g _ hgdiff hgmem
      have hgy1 : g ∣ y1 := hgmem y1 (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
      have hgd : g ∣ y1 + x2 := by
        have h1 : (B2'.sum : ℤ) - (A2'.sum : ℤ) = (y1 : ℤ) + (x2 : ℤ) := by
          have hA2s : A2.sum = x2 + A2'.sum := by rw [← Multiset.sum_cons, Multiset.cons_erase hx2]
          have hB2's : B2'.sum = y1 + B2.sum := Multiset.sum_cons _ _
          clear * - hA2s hB2's htie; omega
        rw [h1] at hgdiff
        have hpos : Int.natAbs ((y1 : ℤ) + (x2 : ℤ)) = y1 + x2 := by exact_mod_cast Int.natAbs_natCast (y1 + x2)
        rwa [hpos] at hgdiff
      have hgx2 : g ∣ x2 := (Nat.dvd_add_right hgy1).mp hgd
      have hgz_old : ∀ z ∈ A2 + B2, g ∣ z := fun z hz => by
        by_cases hzx2 : z = x2
        · rw [hzx2]; exact hgx2
        · have hz' : z ∈ A2' + B2' := by
            rcases Multiset.mem_add.mp hz with ha | hb
            · exact Multiset.mem_add.mpr (Or.inl ((Multiset.mem_erase_of_ne hzx2).mpr ha))
            · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hb))
          exact hgmem z hz'
      exact ⟨hgz_old a0 hpair_mem0, hgz_old a1 hpair_mem1⟩
    · push Not at hsum_le
      have hsum_le_rx1 : r * (y1 + x2) ≤ r * x1 := by
        have h1 : r * (y1 + x2) < r * x1 + 2 := by rw [mul_add]; clear * - hbig hy1_le; omega
        have hlt2 : y1 + x2 < x1 + 1 := by
          by_contra hge; push Not at hge
          have := Nat.mul_le_mul_left r hge; rw [mul_add, mul_one] at this; clear * - this h1 hr3; omega
        exact Nat.mul_le_mul_left r (by clear * - hlt2; omega)
      have heq_sum : y1 + x2 = x1 := by
        have h1 : r * (y1 + x2) = r * x1 := by
          have h2 : mx - 1 ≤ r * (y1 + x2) := by rw [mul_add]; clear * - hsum_le; omega
          have hlt_sub : x1 < y1 + x2 + 1 := by
            by_contra hge; push Not at hge
            have := Nat.mul_le_mul_left r hge; rw [mul_add, mul_one] at this; clear * - this h2 hx1_le hr3; omega
          exact le_antisymm hsum_le_rx1 (Nat.mul_le_mul_left r (by clear * - hlt_sub; omega))
        exact Nat.eq_of_mul_eq_mul_left (by clear * - hr3; omega) h1
      have hrx1_eq : r * x1 = r * y1 + r * x2 := by rw [← mul_add, heq_sum]
      have hmx_mod_le : mx - r * x1 ≤ 1 := by clear * - hsum_le hx1_le hrx1_eq; omega
      have hmy_mod_le : my - r * y1 ≤ 1 := by clear * - hbig hrx1_eq hy1_le; omega
      have hmy_mod : (mx + 2) % r = my % r := by
        have hdvd : (r : ℤ) ∣ (mx : ℤ) + 2 - (my : ℤ) := ⟨(B1.sum : ℤ) - (A1.sum : ℤ), by linarith only [hD_tie]⟩
        exact_mod_cast Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
      have hmx_rem : mx % r = mx - r * x1 := by
        have : mx = r * x1 + (mx - r * x1) := by clear * - hx1_le; omega
        conv_lhs => rw [this]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by clear * - hmx_mod_le hr3; omega)]
      have hmy_rem : my % r = my - r * y1 := by
        have : my = r * y1 + (my - r * y1) := by clear * - hy1_le; omega
        conv_lhs => rw [this]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by clear * - hmy_mod_le hr3; omega)]
      have hrem_eq : (mx % r + 2) % r = my % r := by rw [← hmy_mod]; simp [Nat.add_mod]
      have hr_eq3 : r = 3 ∧ mx - r * x1 = 1 ∧ my - r * y1 = 0 := by
        by_cases hlt_r : mx % r + 2 < r
        · rw [Nat.mod_eq_of_lt hlt_r] at hrem_eq; clear * - hrem_eq hmy_rem hmy_mod_le; omega
        · have hsub : (mx % r + 2) % r = mx % r + 2 - r := by
            rw [Nat.mod_eq_sub_mod (by clear * - hlt_r; omega),
              Nat.mod_eq_of_lt (by clear * - hmx_rem hmx_mod_le hr3; omega)]
          rw [hsub] at hrem_eq; clear * - hrem_eq hmx_rem hmx_mod_le hmy_rem hmy_mod_le hr3 hlt_r; omega
      set A1' := x2 ::ₘ A1
      set A2' := A2.erase x2
      have hA_sp' : A1' + A2' = A := by
        rw [← hA_split, Multiset.cons_add, add_comm A1, ← Multiset.cons_add, Multiset.cons_erase hx2, add_comm]
      have hdiff1 : (B1.sum : ℤ) - (A1'.sum : ℤ) = 1 := by
        have h1 : (A1'.sum : ℤ) = (x2 : ℤ) + (A1.sum : ℤ) := by simp [A1']
        have h2 : (r : ℤ) * ((B1.sum : ℤ) - (A1'.sum : ℤ)) = 3 := by
          have hexp : (r : ℤ) * ((B1.sum : ℤ) - (A1'.sum : ℤ)) =
              (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ)) - (r : ℤ) * (x2 : ℤ) := by rw [h1]; ring
          have hm1 : (mx : ℤ) - (my : ℤ) + 2 - (r : ℤ) * (x2 : ℤ) = 3 := by
            have h3Z : (r : ℤ) * (x1 : ℤ) = (r : ℤ) * (y1 : ℤ) + (r : ℤ) * (x2 : ℤ) := by exact_mod_cast hrx1_eq
            have hmxZ : (mx : ℤ) = (r : ℤ) * (x1 : ℤ) + 1 := by
              have : mx = r * x1 + 1 := by clear * - hr_eq3 hx1_le; omega
              exact_mod_cast this
            have hmyZ : (my : ℤ) = (r : ℤ) * (y1 : ℤ) := by
              have : my = r * y1 := by clear * - hr_eq3 hy1_le; omega
              exact_mod_cast this
            linarith only [h3Z, hmxZ, hmyZ]
          linarith only [hexp, hD_tie, hm1]
        rw [hr_eq3.1] at h2; clear * - h2; omega
      have hmx_ge5 : 5 ≤ mx := by
        have h1 : 2 ≤ x2 := le_trans ha0 (hA_ge x2 (by rw [← hA_split]; exact Multiset.mem_add.mpr (Or.inr hx2)))
        have h2 : 2 ≤ y1 := le_trans ha0 (hB_ge y1 (by rw [← hB_split]; exact Multiset.mem_add.mpr (Or.inl hy1)))
        have h3 : 3 * 4 ≤ r * x1 := by rw [hr_eq3.1]; clear * - h1 h2 heq_sum; omega
        clear * - h3 hx1_le; omega
      refine h3_s2_m1_2inX2_driver hd_eq hp4 hr3 hmx3 hmy3 hX_sum hY_sum hXY_pq hX_eq hY_eq
        hA_sp' hB_split hA_pos hB_pos (by rw [Multiset.card_cons]; clear * - hcard1 hp4; omega)
        (by rw [hdiff1, mul_one, hr_eq3.1]; clear * - hmy3; omega)
        (by rw [hdiff1, mul_one, hr_eq3.1]; clear * - hmx_ge5; omega)
        (by rw [hdiff1]; decide)
        (by rw [hdiff1, mul_one, hr_eq3.1]
            have hmx1 : mx = 3 * x1 + 1 := by rw [hr_eq3.1] at hx1_le hr_eq3; clear * - hx1_le hr_eq3; omega
            have hmy0 : my = 3 * y1 := by rw [hr_eq3.1] at hy1_le hr_eq3; clear * - hy1_le hr_eq3; omega
            clear * - hmx1 hmy0; omega) ?_
      intro d1 w1 v1 hw1 hv1 hne1 hsumB hsumC
      refine edgeAt_of_r_scaled (by clear * - hr3; omega) hw1 hv1 hne1 Multiset.cons_ne_zero hB1_ne
        (fun a ha => hA_pos a (by rw [← hA_sp']; exact Multiset.mem_add.mpr (Or.inl ha)))
        (fun b hb => hB_pos b (by rw [← hB_split]; exact Multiset.mem_add.mpr (Or.inl hb))) hsumB hsumC ?_
      intro g _ hgdiff _
      rw [hdiff1] at hgdiff
      have hg1 : g = 1 := Nat.dvd_one.mp hgdiff
      rw [hg1, mul_one]
      have hge2 : ∀ z ∈ A1' + B1, 2 ≤ z := fun z hz => by
        rcases Multiset.mem_add.mp hz with ha | hb
        · exact le_trans ha0 (hA_ge z (by rw [← hA_sp']; exact Multiset.mem_add.mpr (Or.inl ha)))
        · exact le_trans ha0 (hB_ge z (by rw [← hB_split]; exact Multiset.mem_add.mpr (Or.inl hb)))
      have hsum_ge : 2 * (A1' + B1).card ≤ (A1' + B1).sum := multiset_sum_ge_mul_card_comm hge2
      rw [Multiset.card_add, Multiset.sum_add] at hsum_ge; clear * - hsum_ge; omega
  by_cases hneqB : ∃ y1 ∈ B1, ∃ y2 ∈ B2, y2 < y1
  · rcases hneqB with ⟨y1, hy1, y2, hy2, hlt⟩
    have hbig : mx - 2 + r * y2 < r * y1 := hgtB y1 hy1 y2 hy2 hlt
    have hy1_le : r * y1 ≤ my := hB_le y1 (by rw [← hB_split]; exact Multiset.mem_add.mpr (Or.inl hy1))
    have hmy_gt_mx : mx < my := by
      have h1 : 6 ≤ r * y2 := by
        have := Nat.mul_le_mul hr3 (le_trans ha0 (hB_ge y2 (by rw [← hB_split]; exact Multiset.mem_add.mpr (Or.inr hy2))))
        clear * - this; omega
      clear * - hbig hy1_le h1; omega
    have hA1_ne : A1 ≠ 0 := by
      intro hA0; rw [hA0, Multiset.sum_zero, Nat.cast_zero, sub_zero] at hD_tie
      have hB1_nonneg : (0 : ℤ) ≤ (r : ℤ) * (B1.sum : ℤ) := by positivity
      have hdiv : (r : ℤ) ∣ (mx : ℤ) - (my : ℤ) + 2 := ⟨(B1.sum : ℤ), hD_tie.symm⟩
      have hlt0 : (mx : ℤ) - (my : ℤ) + 2 ≤ 1 := by clear * - hmy_gt_mx; omega
      have hne1 : (mx : ℤ) - (my : ℤ) + 2 ≠ 1 := fun h => by
        rw [h] at hdiv; have hdiv1 : (r : ℤ) ∣ ((1 : ℕ) : ℤ) := by simpa using hdiv
        have h1 := Nat.le_of_dvd (by decide) (Int.ofNat_dvd.mp hdiv1); clear * - hr3 h1; omega
      have hne0 : (mx : ℤ) - (my : ℤ) + 2 ≠ 0 := fun h => by
        rw [h] at hD_tie
        have hB1s0 : B1.sum = 0 := by
          rcases mul_eq_zero.mp hD_tie with hr0 | hb0; clear * - hr3 hr0; omega; clear * - hb0; omega
        have hB1_ne : B1 ≠ 0 := by
          intro hb0; rw [hA0, hb0] at hcard1; simp at hcard1; clear * - hp4 hcard1; omega
        rcases Multiset.exists_mem_of_ne_zero hB1_ne with ⟨b, hb⟩
        have hb1 := hB_pos b (by rw [← hB_split]; exact Multiset.mem_add.mpr (Or.inl hb))
        have hble := Multiset.le_sum_of_mem hb; clear * - hble hb1 hB1s0; omega
      clear * - hD_tie hB1_nonneg hlt0 hne1 hne0; omega
    rcases Multiset.exists_mem_of_ne_zero hA1_ne with ⟨x1, hx1⟩
    have hx1_le : r * x1 ≤ mx := hA_le x1 (by rw [← hA_split]; exact Multiset.mem_add.mpr (Or.inl hx1))
    push Not at hneqA
    have hA2_const : ∀ x2 ∈ A2, x2 = x1 := fun x2 hx2 =>
      le_antisymm (hltA x1 hx1 x2 hx2) (hneqA x1 hx1 x2 hx2)
    have hB2_ge2 : 2 ≤ B2.card := by
      by_contra hc; push Not at hc
      have hc1 : B2.card = 1 := by have := Multiset.card_pos.mpr hB2_ne; clear * - hc this; omega
      have hB2_eq : B2 = {y2} := by
        have h1 : B2.erase y2 = 0 := Multiset.card_eq_zero.mp (by rw [Multiset.card_erase_of_mem hy2, hc1]; rfl)
        have h2 := Multiset.cons_erase hy2; rw [h1] at h2; simpa using h2.symm
      have hA2_sum : A2.sum = A2.card * x1 := by
        have hsc : ∀ (S : Multiset ℕ), (∀ z ∈ S, z = x1) → S.sum = S.card * x1 := fun S hS => by
          induction S using Multiset.induction_on with
          | empty => simp
          | cons a t ih =>
            rw [Multiset.sum_cons, Multiset.card_cons, hS a (Multiset.mem_cons_self _ _),
              ih (fun z hz => hS z (Multiset.mem_cons_of_mem hz))]; ring
        exact hsc A2 hA2_const
      have hy2_eq : y2 = A2.card * x1 := by rw [← hA2_sum, htie, hB2_eq]; simp
      have hx1_dvd : ∀ z ∈ A2 + B2, x1 ∣ z := fun z hz => by
        rcases Multiset.mem_add.mp hz with ha | hb
        · rw [hA2_const z ha]
        · rw [hB2_eq, Multiset.mem_singleton] at hb; rw [hb, hy2_eq]; exact dvd_mul_left x1 _
      have ha0_le : a0 ≤ x1 := hA_ge x1 (by rw [← hA_split]; exact Multiset.mem_add.mpr (Or.inl hx1))
      have hx1_le' : x1 ≤ a0 := Nat.le_of_dvd (by clear * - ha0; omega) (hx1_dvd a0 hpair_mem0)
      have := hx1_dvd a1 hpair_mem1; rw [← le_antisymm ha0_le hx1_le'] at this; exact hndvd this
    by_cases hsum_le : r * x1 + r * y2 ≤ my - 2
    · set A1' := A1.erase x1
      set A2' := x1 ::ₘ A2
      set B1' := y2 ::ₘ B1
      set B2' := B2.erase y2
      have hA_sp' : A1' + A2' = A := by
        rw [← hA_split, Multiset.add_cons, ← Multiset.cons_add, Multiset.cons_erase hx1]
      have hB_sp' : B1' + B2' = B_sc := by
        rw [← hB_split, Multiset.cons_add, add_comm B1, ← Multiset.cons_add, Multiset.cons_erase hy2, add_comm]
      have hB2'_ne : B2' ≠ 0 := Multiset.card_pos.mp (by rw [Multiset.card_erase_of_mem hy2, Nat.pred_eq_sub_one]; clear * - hB2_ge2; omega)
      have hsum_diff : (B1'.sum : ℤ) - (A1'.sum : ℤ) = (B1.sum : ℤ) - (A1.sum : ℤ) + (x1 : ℤ) + (y2 : ℤ) := by
        have h1 : A1.sum = x1 + A1'.sum := by rw [← Multiset.sum_cons, Multiset.cons_erase hx1]
        have h2 : B1'.sum = y2 + B1.sum := Multiset.sum_cons _ _
        clear * - h1 h2; omega
      have hcard1' : A1'.card + B1'.card = p - 2 := by
        rw [Multiset.card_erase_of_mem hx1, Nat.pred_eq_sub_one, Multiset.card_cons]
        have := Multiset.card_pos_iff_exists_mem.mpr ⟨x1, hx1⟩; clear * - this hcard1; omega
      have hexp : (r : ℤ) * ((B1'.sum : ℤ) - (A1'.sum : ℤ)) =
          (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ)) + ((r : ℤ) * (x1 : ℤ) + (r : ℤ) * (y2 : ℤ)) := by
        rw [hsum_diff]; ring
      refine h3_s2_m1_driver hd_eq hp4 hpq hr3 hmx3 hmy3 hX_sum hY_sum hXY_pq hX_eq hY_eq
        hA_sp' hB_sp' hA_pos hB_pos hcard1'
        (by rw [hexp]
            have hnn : (0 : ℤ) ≤ (r : ℤ) * (x1 : ℤ) + (r : ℤ) * (y2 : ℤ) := by positivity
            linarith only [hD_tie, hnn, hmx3])
        (by rw [hexp]
            have h1 : (r : ℤ) * (x1 : ℤ) + (r : ℤ) * (y2 : ℤ) ≤ (my : ℤ) - 2 := by
              have h1' : ((r * x1 + r * y2 : ℕ) : ℤ) ≤ ((my - 2 : ℕ) : ℤ) := by exact_mod_cast hsum_le
              rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul] at h1'; clear * - h1' hmy3; omega
            linarith only [hD_tie, h1])
        (by rw [hexp]; intro h
            have h1 : 1 ≤ x1 := hA_pos x1 (by rw [← hA_split]; exact Multiset.mem_add.mpr (Or.inl hx1))
            have h2 : 1 ≤ y2 := hB_pos y2 (by rw [← hB_split]; exact Multiset.mem_add.mpr (Or.inr hy2))
            nlinarith only [h, hD_tie, hr3, h1, h2]) ?_
      intro d2 w2 v2 hw2 hv2 hne2 hsumB hsumC
      refine edgeAt_of_r_scaled_pair (by clear * - hr3; omega) hw2 hv2 hne2 Multiset.cons_ne_zero hB2'_ne
        ha0 hndvd (fun z hz => by
          rcases Multiset.mem_add.mp hz with ha | hb
          · exact hA_ge z (by rw [← hA_sp']; exact Multiset.mem_add.mpr (Or.inr ha))
          · exact hB_ge z (by rw [← hB_sp']; exact Multiset.mem_add.mpr (Or.inr hb)))
        hsumB hsumC ?_
      intro g _ hgdiff hgmem
      have hgx1 : g ∣ x1 := hgmem x1 (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
      have hgd : g ∣ x1 + y2 := by
        have h1 : (B2'.sum : ℤ) - (A2'.sum : ℤ) = -((x1 : ℤ) + (y2 : ℤ)) := by
          have hB2s : B2.sum = y2 + B2'.sum := by rw [← Multiset.sum_cons, Multiset.cons_erase hy2]
          have hA2's : A2'.sum = x1 + A2.sum := Multiset.sum_cons _ _
          clear * - hB2s hA2's htie; omega
        rw [h1, Int.natAbs_neg] at hgdiff
        have hpos : Int.natAbs ((x1 : ℤ) + (y2 : ℤ)) = x1 + y2 := by exact_mod_cast Int.natAbs_natCast (x1 + y2)
        rwa [hpos] at hgdiff
      have hgy2 : g ∣ y2 := (Nat.dvd_add_right hgx1).mp hgd
      have hgz_old : ∀ z ∈ A2 + B2, g ∣ z := fun z hz => by
        by_cases hzy2 : z = y2
        · rw [hzy2]; exact hgy2
        · have hz' : z ∈ A2' + B2' := by
            rcases Multiset.mem_add.mp hz with ha | hb
            · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem ha))
            · exact Multiset.mem_add.mpr (Or.inr ((Multiset.mem_erase_of_ne hzy2).mpr hb))
          exact hgmem z hz'
      exact ⟨hgz_old a0 hpair_mem0, hgz_old a1 hpair_mem1⟩
    · push Not at hsum_le
      have hsum_le_ry1 : r * (x1 + y2) ≤ r * y1 := by
        have h1 : r * (x1 + y2) < r * y1 + 2 := by rw [mul_add]; clear * - hbig hx1_le; omega
        have hlt2 : x1 + y2 < y1 + 1 := by
          by_contra hge; push Not at hge
          have := Nat.mul_le_mul_left r hge; rw [mul_add, mul_one] at this; clear * - this h1 hr3; omega
        exact Nat.mul_le_mul_left r (by clear * - hlt2; omega)
      have heq_sum : x1 + y2 = y1 := by
        have h1 : r * (x1 + y2) = r * y1 := by
          have h2 : my - 1 ≤ r * (x1 + y2) := by rw [mul_add]; clear * - hsum_le; omega
          have hlt_sub : y1 < x1 + y2 + 1 := by
            by_contra hge; push Not at hge
            have := Nat.mul_le_mul_left r hge; rw [mul_add, mul_one] at this; clear * - this h2 hy1_le hr3; omega
          exact le_antisymm hsum_le_ry1 (Nat.mul_le_mul_left r (by clear * - hlt_sub; omega))
        exact Nat.eq_of_mul_eq_mul_left (by clear * - hr3; omega) h1
      have hry1_eq : r * y1 = r * x1 + r * y2 := by rw [← mul_add, heq_sum]
      have hmy_mod_le : my - r * y1 ≤ 1 := by clear * - hsum_le hy1_le hry1_eq; omega
      have hmx_mod_le : mx - r * x1 ≤ 1 := by clear * - hbig hry1_eq hx1_le; omega
      have hmy_mod : (mx + 2) % r = my % r := by
        have hdvd : (r : ℤ) ∣ (mx : ℤ) + 2 - (my : ℤ) := ⟨(B1.sum : ℤ) - (A1.sum : ℤ), by linarith only [hD_tie]⟩
        exact_mod_cast Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
      have hmx_rem : mx % r = mx - r * x1 := by
        have : mx = r * x1 + (mx - r * x1) := by clear * - hx1_le; omega
        conv_lhs => rw [this]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by clear * - hmx_mod_le hr3; omega)]
      have hmy_rem : my % r = my - r * y1 := by
        have : my = r * y1 + (my - r * y1) := by clear * - hy1_le; omega
        conv_lhs => rw [this]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by clear * - hmy_mod_le hr3; omega)]
      have hrem_eq : (mx % r + 2) % r = my % r := by rw [← hmy_mod]; simp [Nat.add_mod]
      have hr_eq3 : r = 3 ∧ mx - r * x1 = 1 ∧ my - r * y1 = 0 := by
        by_cases hlt_r : mx % r + 2 < r
        · rw [Nat.mod_eq_of_lt hlt_r] at hrem_eq; clear * - hrem_eq hmy_rem hmy_mod_le; omega
        · have hsub : (mx % r + 2) % r = mx % r + 2 - r := by
            rw [Nat.mod_eq_sub_mod (by clear * - hlt_r; omega),
              Nat.mod_eq_of_lt (by clear * - hmx_rem hmx_mod_le hr3; omega)]
          rw [hsub] at hrem_eq; clear * - hrem_eq hmx_rem hmx_mod_le hmy_rem hmy_mod_le hr3 hlt_r; omega
      set B1' := y2 ::ₘ B1
      set B2' := B2.erase y2
      have hB_sp' : B1' + B2' = B_sc := by
        rw [← hB_split, Multiset.cons_add, add_comm B1, ← Multiset.cons_add, Multiset.cons_erase hy2, add_comm]
      have hdiff1 : (B1'.sum : ℤ) - (A1.sum : ℤ) = 1 := by
        have h1 : (B1'.sum : ℤ) = (y2 : ℤ) + (B1.sum : ℤ) := by simp [B1']
        have h2 : (r : ℤ) * ((B1'.sum : ℤ) - (A1.sum : ℤ)) = 3 := by
          have hexp : (r : ℤ) * ((B1'.sum : ℤ) - (A1.sum : ℤ)) =
              (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ)) + (r : ℤ) * (y2 : ℤ) := by rw [h1]; ring
          have hm1 : (mx : ℤ) - (my : ℤ) + 2 + (r : ℤ) * (y2 : ℤ) = 3 := by
            have h3Z : (r : ℤ) * (y1 : ℤ) = (r : ℤ) * (x1 : ℤ) + (r : ℤ) * (y2 : ℤ) := by exact_mod_cast hry1_eq
            have hmxZ : (mx : ℤ) = (r : ℤ) * (x1 : ℤ) + 1 := by
              have : mx = r * x1 + 1 := by clear * - hr_eq3 hx1_le; omega
              exact_mod_cast this
            have hmyZ : (my : ℤ) = (r : ℤ) * (y1 : ℤ) := by
              have : my = r * y1 := by clear * - hr_eq3 hy1_le; omega
              exact_mod_cast this
            linarith only [h3Z, hmxZ, hmyZ]
          linarith only [hexp, hD_tie, hm1]
        rw [hr_eq3.1] at h2; clear * - h2; omega
      have hmx_ge5 : 5 ≤ mx := by
        have h1 : 2 ≤ x1 := le_trans ha0 (hA_ge x1 (by rw [← hA_split]; exact Multiset.mem_add.mpr (Or.inl hx1)))
        have h3 : 3 * 2 ≤ r * x1 := by rw [hr_eq3.1]; clear * - h1; omega
        clear * - h3 hx1_le; omega
      refine h3_s2_m1_2inX2_driver hd_eq hp4 hr3 hmx3 hmy3 hX_sum hY_sum hXY_pq hX_eq hY_eq
        hA_split hB_sp' hA_pos hB_pos (by rw [Multiset.card_cons]; clear * - hcard1 hp4; omega)
        (by rw [hdiff1, mul_one, hr_eq3.1]; clear * - hmy3; omega)
        (by rw [hdiff1, mul_one, hr_eq3.1]; clear * - hmx_ge5; omega)
        (by rw [hdiff1]; decide)
        (by rw [hdiff1, mul_one, hr_eq3.1]
            have hmx1 : mx = 3 * x1 + 1 := by rw [hr_eq3.1] at hx1_le hr_eq3; clear * - hx1_le hr_eq3; omega
            have hmy0 : my = 3 * y1 := by rw [hr_eq3.1] at hy1_le hr_eq3; clear * - hy1_le hr_eq3; omega
            clear * - hmx1 hmy0; omega) ?_
      intro d1 w1 v1 hw1 hv1 hne1 hsumB hsumC
      refine edgeAt_of_r_scaled (by clear * - hr3; omega) hw1 hv1 hne1 hA1_ne Multiset.cons_ne_zero
        (fun a ha => hA_pos a (by rw [← hA_split]; exact Multiset.mem_add.mpr (Or.inl ha)))
        (fun b hb => hB_pos b (by rw [← hB_sp']; exact Multiset.mem_add.mpr (Or.inl hb))) hsumB hsumC ?_
      intro g _ hgdiff _
      rw [hdiff1] at hgdiff
      have hg1 : g = 1 := Nat.dvd_one.mp hgdiff
      rw [hg1, mul_one]
      have hge2 : ∀ z ∈ A1 + B1', 2 ≤ z := fun z hz => by
        rcases Multiset.mem_add.mp hz with ha | hb
        · exact le_trans ha0 (hA_ge z (by rw [← hA_split]; exact Multiset.mem_add.mpr (Or.inl ha)))
        · exact le_trans ha0 (hB_ge z (by rw [← hB_sp']; exact Multiset.mem_add.mpr (Or.inl hb)))
      have hsum_ge : 2 * (A1 + B1').card ≤ (A1 + B1').sum := multiset_sum_ge_mul_card_comm hge2
      rw [Multiset.card_add, Multiset.sum_add] at hsum_ge; clear * - hsum_ge; omega
  push Not at hneqA hneqB
  have hA_eq_if : A1 ≠ 0 → ∃ cA, ∀ a ∈ A, a = cA := fun hne => by
    rcases Multiset.exists_mem_of_ne_zero hne with ⟨x1, hx1⟩
    rcases Multiset.exists_mem_of_ne_zero hA2_ne with ⟨x2, hx2⟩
    refine ⟨x2, fun a ha => ?_⟩
    rw [← hA_split] at ha; rcases Multiset.mem_add.mp ha with ha1 | ha2
    · exact le_antisymm (hneqA a ha1 x2 hx2) (hltA a ha1 x2 hx2)
    · have h1 : x1 = x2 := le_antisymm (hneqA x1 hx1 x2 hx2) (hltA x1 hx1 x2 hx2)
      have h2 : x1 = a := le_antisymm (hneqA x1 hx1 a ha2) (hltA x1 hx1 a ha2)
      rw [← h2, h1]
  have hB_eq_if : B1 ≠ 0 → ∃ cB, ∀ b ∈ B_sc, b = cB := fun hne => by
    rcases Multiset.exists_mem_of_ne_zero hne with ⟨y1, hy1⟩
    rcases Multiset.exists_mem_of_ne_zero hB2_ne with ⟨y2, hy2⟩
    refine ⟨y2, fun b hb => ?_⟩
    rw [← hB_split] at hb; rcases Multiset.mem_add.mp hb with hb1 | hb2
    · exact le_antisymm (hneqB b hb1 y2 hy2) (hltB b hb1 y2 hy2)
    · have h1 : y1 = y2 := le_antisymm (hneqB y1 hy1 y2 hy2) (hltB y1 hy1 y2 hy2)
      have h2 : y1 = b := le_antisymm (hneqB y1 hy1 b hb2) (hltB y1 hy1 b hb2)
      rw [← h2, h1]
  have hboth_const : ∀ cA cB, (∀ a ∈ A, a = cA) → (∀ b ∈ B_sc, b = cB) →
      ∃ x y z : Perm (Fin d), fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = X ∧ fullCycleType z = Y ∧ x * y * z = 1 ∧ Transitive x y z := by
    intro cA cB hAc hBc
    have hcA_mem : cA ∈ A := by
      rcases Multiset.exists_mem_of_ne_zero hA2_ne with ⟨a, ha⟩
      have haA : a ∈ A := by rw [← hA_split]; exact Multiset.mem_add.mpr (Or.inr ha)
      rwa [hAc a haA] at haA
    have hcB_mem : cB ∈ B_sc := by
      rcases Multiset.exists_mem_of_ne_zero hB2_ne with ⟨b, hb⟩
      have hbB : b ∈ B_sc := by rw [← hB_split]; exact Multiset.mem_add.mpr (Or.inr hb)
      rwa [hBc b hbB] at hbB
    have hcop_AB : Nat.Coprime cA cB := by
      rw [Nat.Coprime]
      refine Nat.dvd_one.mp ?_
      rw [← hAB_gcd, Multiset.dvd_gcd]
      intro z hz
      rcases Multiset.mem_add.mp hz with ha | hb
      · rw [hAc z ha]; exact Nat.gcd_dvd_left cA cB
      · rw [hBc z hb]; exact Nat.gcd_dvd_right cA cB
    exact h3_s2_n0_const_tie hd_eq hp4 hr3 hr_odd hmx3 hmy3
      (le_trans ha0 (hA_ge cA hcA_mem)) (le_trans ha0 (hB_ge cB hcB_mem)) hcop_AB
      hX_sum hY_sum hXY_pq hX_eq hY_eq hA_split hB_split hAc hBc hA_le hcard1 hA2_ne hB2_ne htie
  by_cases hA10 : A1 = 0
  · have hB1_ne : B1 ≠ 0 := Multiset.card_pos.mp (by rw [hA10, Multiset.card_zero, zero_add] at hcard1; clear * - hp4 hcard1; omega)
    rcases hB_eq_if hB1_ne with ⟨cB, hBc⟩
    have hex_ndvd : ∃ x0 ∈ A2, ¬ cB ∣ x0 := by
      by_contra hall; push Not at hall
      have hcB_dvd : cB ∣ (A + B_sc).gcd := by
        rw [Multiset.dvd_gcd]; intro z hz
        rcases Multiset.mem_add.mp hz with ha | hb
        · rw [← hA_split, hA10, zero_add] at ha; exact hall z ha
        · rw [hBc z hb]
      rw [hAB_gcd] at hcB_dvd
      have hcB_ge2 : 2 ≤ cB := by
        rcases Multiset.exists_mem_of_ne_zero hB1_ne with ⟨b, hb⟩
        have hbB : b ∈ B_sc := by rw [← hB_split]; exact Multiset.mem_add.mpr (Or.inl hb)
        rw [← hBc b hbB]; exact le_trans ha0 (hB_ge b hbB)
      have := Nat.le_of_dvd (by decide) hcB_dvd; clear * - this hcB_ge2; omega
    rcases hex_ndvd with ⟨x0, hx0, hndvd_x0⟩
    set A1' := ({x0} : Multiset ℕ)
    set A2' := A2.erase x0
    have hA_sp' : A1' + A2' = A := by
      rw [← hA_split, hA10, zero_add, Multiset.singleton_add, Multiset.cons_erase hx0]
    have hx0_le : r * x0 ≤ mx := hA_le x0 (by rw [← hA_split]; exact Multiset.mem_add.mpr (Or.inr hx0))
    have hx0_ge2 : 2 ≤ x0 := le_trans ha0 (hA_ge x0 (by rw [← hA_split]; exact Multiset.mem_add.mpr (Or.inr hx0)))
    have hB1_sum : B1.sum = B1.card * cB := by
      have hsc : ∀ (S : Multiset ℕ), (∀ z ∈ S, z = cB) → S.sum = S.card * cB := fun S hS => by
        induction S using Multiset.induction_on with
        | empty => simp
        | cons b t ih =>
          rw [Multiset.sum_cons, Multiset.card_cons, hS b (Multiset.mem_cons_self _ _),
            ih (fun z hz => hS z (Multiset.mem_cons_of_mem hz))]; ring
      exact hsc B1 (fun b hb => hBc b (by rw [← hB_split]; exact Multiset.mem_add.mpr (Or.inl hb)))
    rw [hA10, Multiset.sum_zero, Nat.cast_zero, sub_zero] at hD_tie
    have hrx0_ge6 : 6 ≤ r * x0 := by have := Nat.mul_le_mul hr3 hx0_ge2; clear * - this; omega
    have hr_mul : (r : ℤ) * ((B1.sum : ℤ) - (A1'.sum : ℤ)) = (mx : ℤ) - (my : ℤ) + 2 - (r : ℤ) * (x0 : ℤ) := by
      simp only [A1', Multiset.sum_singleton]; rw [mul_sub, hD_tie]
    refine h3_s2_m1_2inX2_driver hd_eq hp4 hr3 hmx3 hmy3 hX_sum hY_sum hXY_pq hX_eq hY_eq
      hA_sp' hB_split hA_pos hB_pos
      (by simp only [A1', Multiset.card_singleton]; rw [hA10, Multiset.card_zero, zero_add] at hcard1; clear * - hcard1 hp4; omega)
      (by rw [hr_mul]
          have h1 : (r : ℤ) * (x0 : ℤ) ≤ (mx : ℤ) := by exact_mod_cast hx0_le
          linarith only [h1])
      (by rw [hr_mul]
          have h1 : (6 : ℤ) ≤ (r : ℤ) * (x0 : ℤ) := by exact_mod_cast hrx0_ge6
          linarith only [h1, hmy3])
      (by simp only [A1', Multiset.sum_singleton]; intro h
          have h1 : B1.sum = x0 := by clear * - h; omega
          rw [hB1_sum] at h1; exact hndvd_x0 ⟨B1.card, by rw [← h1, mul_comm]⟩)
      (by rw [hr_mul]; intro h
          have h1 : (6 : ℤ) ≤ (r : ℤ) * (x0 : ℤ) := by exact_mod_cast hrx0_ge6
          linarith only [h, h1]) ?_
    intro d1 w1 v1 hw1 hv1 hne1 hsumB hsumC
    refine edgeAt_of_r_scaled (by clear * - hr3; omega) hw1 hv1 hne1 (Multiset.singleton_ne_zero _) hB1_ne
      (fun a ha => by rw [Multiset.mem_singleton.mp ha]; clear * - hx0_ge2; omega)
      (fun b hb => hB_pos b (by rw [← hB_split]; exact Multiset.mem_add.mpr (Or.inl hb))) hsumB hsumC ?_
    intro g _ _ hgmem
    have hgx0 : g ∣ x0 := hgmem x0 (Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self _)))
    have hgcB : g ∣ cB := by
      rcases Multiset.exists_mem_of_ne_zero hB1_ne with ⟨b, hb⟩
      rw [← hBc b (by rw [← hB_split]; exact Multiset.mem_add.mpr (Or.inl hb))]
      exact hgmem b (Multiset.mem_add.mpr (Or.inr hb))
    have h2g : 2 * g ≤ cB := by
      rcases hgcB with ⟨k, hk⟩
      have hk0 : k ≠ 0 := fun h => by
        rw [h, mul_zero] at hk
        rcases Multiset.exists_mem_of_ne_zero hB1_ne with ⟨b, hb⟩
        have hb1 := hB_pos b (by rw [← hB_split]; exact Multiset.mem_add.mpr (Or.inl hb))
        rw [hBc b (by rw [← hB_split]; exact Multiset.mem_add.mpr (Or.inl hb)), hk] at hb1; omega
      have hk1 : k ≠ 1 := fun h => by rw [h, mul_one] at hk; rw [hk] at hndvd_x0; exact hndvd_x0 hgx0
      have := Nat.mul_le_mul_left g (by clear * - hk0 hk1; omega : 2 ≤ k); clear * - this hk; omega
    have hg_le_x0 : g ≤ x0 := Nat.le_of_dvd (by clear * - hx0_ge2; omega) hgx0
    have hmul_B1 : 2 * g * B1.card ≤ B1.sum := by
      rw [hB1_sum, mul_comm B1.card cB]; exact Nat.mul_le_mul_right B1.card h2g
    simp only [A1', Multiset.card_singleton, Multiset.sum_singleton]
    have hsub : (2 * (1 + B1.card) - 1) * g = g + 2 * g * B1.card := by
      have h1 : 2 * (1 + B1.card) - 1 = 1 + 2 * B1.card := by omega
      rw [h1]; ring
    rw [hsub]; clear * - hg_le_x0 hmul_B1; omega
  · by_cases hB10 : B1 = 0
    · rcases hA_eq_if hA10 with ⟨cA, hAc⟩
      have hcA_mem : cA ∈ A := by
        rcases Multiset.exists_mem_of_ne_zero hA10 with ⟨a, ha⟩
        have haA : a ∈ A := by rw [← hA_split]; exact Multiset.mem_add.mpr (Or.inl ha)
        rwa [hAc a haA] at haA
      have hrcA_le : r * cA ≤ mx := hA_le cA hcA_mem
      have hcA_memA2 : cA ∈ A2 := by
        rcases Multiset.exists_mem_of_ne_zero hA2_ne with ⟨a, ha⟩
        rwa [hAc a (by rw [← hA_split]; exact Multiset.mem_add.mpr (Or.inr ha))] at ha
      set A1_s := cA ::ₘ A1
      set A2_s := A2.erase cA
      have hA_sp_s : A1_s + A2_s = A := by
        rw [← hA_split, Multiset.cons_add, add_comm A1, ← Multiset.cons_add, Multiset.cons_erase hcA_memA2, add_comm]
      have hA1s_card : A1_s.card = p - 1 := by
        rw [Multiset.card_cons]; rw [hB10, Multiset.card_zero, add_zero] at hcard1; clear * - hcard1 hp4; omega
      have hA1s_sum : r * A1_s.sum ≤ my - 2 := by
        rw [hB10, Multiset.sum_zero, Nat.cast_zero, zero_sub, mul_neg] at hD_tie
        have hs : A1_s.sum = cA + A1.sum := Multiset.sum_cons _ _
        rw [hs, mul_add]
        have h2 : (r : ℤ) * (cA : ℤ) ≤ (mx : ℤ) := by exact_mod_cast hrcA_le
        have h3 : (r : ℤ) * (cA : ℤ) + (r : ℤ) * (A1.sum : ℤ) ≤ (my : ℤ) - 2 := by linarith only [hD_tie, h2]
        have h3' : ((r * cA + r * A1.sum : ℕ) : ℤ) ≤ (my : ℤ) - 2 := by
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul]; exact h3
        clear * - h3' hmy3; omega
      exact h3_s2_m1_star_y0 hd_eq hp4 hpq hr3 hmx3 hmy3 hX_sum hY_sum hXY_pq hX_eq hY_eq
        hA_pos hB_pos hA_sp_s hA1s_card hA1s_sum
    · rcases hA_eq_if hA10 with ⟨cA, hAc⟩
      rcases hB_eq_if hB10 with ⟨cB, hBc⟩
      exact hboth_const cA cB hAc hBc

private lemma two_mul_minSum_le_sum {M : Multiset ℕ} {k : ℕ} (hk : 2 * k ≤ M.card) :
    2 * minSum (M.sort (· ≤ ·)) k ≤ M.sum := by
  have hk_le : k ≤ M.card := by omega
  rcases multiset_split_minSum M k hk_le with ⟨M1, M2, hM, hc1, hs1, _, _⟩
  have hc2 : k ≤ M2.card := by
    have : M.card = M1.card + M2.card := by rw [hM, Multiset.card_add]
    clear * - this hc1 hk; omega
  rcases multiset_split_minSum M2 k hc2 with ⟨S, R, hM2, hSc, _, _, _⟩
  have hS_le : S ≤ M := by
    rw [hM, hM2, ← add_assoc]; exact le_trans (Multiset.le_add_left S M1) (Multiset.le_add_right _ R)
  have hS_ge : minSum (M.sort (· ≤ ·)) k ≤ S.sum := minSum_le_submultiset_sum0 hS_le hSc
  have hMsum : M.sum = M1.sum + (S.sum + R.sum) := by rw [hM, hM2, Multiset.sum_add, Multiset.sum_add]
  clear * - hMsum hs1 hS_ge; omega

/-- Stratum 2 case `1 ∉ A + B_sc`: reserves a non-dividing pair `(a0, a1)` (or `(a1, b_min)` when
    `A = {a0, a1}` and `∀ b ∈ B_sc, a0 ∣ b`), runs `exists_max_ivt_or_jump`, and resolves ties/jumps. -/

private lemma h3_s2_n0 {d p q s mx my r : ℕ} {X Y A B_sc : Multiset ℕ}
    (hd_eq : p + q + s = d) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hr3 : 3 ≤ r) (hr_odd : Odd r) (hmx3 : 3 ≤ mx) (hmy3 : 3 ≤ my)
    (hX_sum : X.sum = d) (hY_sum : Y.sum = d) (hXY_pq : X.card + Y.card = p + q)
    (hX_eq : X = mx ::ₘ 2 ::ₘ A.map (r * ·)) (hY_eq : Y = my ::ₘ B_sc.map (r * ·))
    (hA_card : 2 ≤ A.card) (hB_card : 3 ≤ B_sc.card)
    (hA_ge2 : ∀ a ∈ A, 2 ≤ a) (hB_ge2 : ∀ b ∈ B_sc, 2 ≤ b)
    (hA_le : ∀ a ∈ A, r * a ≤ mx) (hB_le : ∀ b ∈ B_sc, r * b ≤ my)
    (hAB_gcd : (A + B_sc).gcd = 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = X ∧ fullCycleType z = Y ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hmap_sum : ∀ S : Multiset ℕ, (S.map (r * ·)).sum = r * S.sum := fun S => by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih, mul_add]
  have hA_pos : ∀ a ∈ A, 1 ≤ a := fun a ha => by have := hA_ge2 a ha; clear * - this; omega
  have hB_pos : ∀ b ∈ B_sc, 1 ≤ b := fun b hb => by have := hB_ge2 b hb; clear * - this; omega
  have hAB_ne : A + B_sc ≠ 0 := Multiset.card_pos.mp (by rw [Multiset.card_add]; clear * - hA_card hB_card; omega)
  have hAB_ge2 : ∀ z ∈ A + B_sc, 2 ≤ z := fun z hz => by
    rcases Multiset.mem_add.mp hz with ha | hb; exact hA_ge2 z ha; exact hB_ge2 z hb
  have hsp_all := multiset_sort_spec (A + B_sc)
  set Lall := (A + B_sc).sort (· ≤ ·)
  have hLall_pos : 0 < Lall.length := by rw [hsp_all.2.2.1]; exact Multiset.card_pos.mpr hAB_ne
  set a0 := Lall[0]'hLall_pos
  have ha0_mem : a0 ∈ A + B_sc := (hsp_all.2.2.2.2 a0).mp (List.getElem_mem hLall_pos)
  have ha0_ge2 : 2 ≤ a0 := hAB_ge2 a0 ha0_mem
  have ha0_le : ∀ z ∈ A + B_sc, a0 ≤ z := fun z hz => by
    rcases List.getElem_of_mem ((hsp_all.2.2.2.2 z).mpr hz) with ⟨i, hi, rfl⟩
    exact list_getElem_mono_of_pairwise hsp_all.1 (Nat.zero_le i) hi
  have hA_ge_a0 : ∀ a ∈ A, a0 ≤ a := fun a ha => ha0_le a (Multiset.mem_add.mpr (Or.inl ha))
  have hB_ge_a0 : ∀ b ∈ B_sc, a0 ≤ b := fun b hb => ha0_le b (Multiset.mem_add.mpr (Or.inr hb))
  have hmx_2r : 2 * r ≤ mx := by
    rcases Multiset.exists_mem_of_ne_zero ((Multiset.card_pos (s := A)).mp (by clear * - hA_card; omega)) with ⟨a, ha⟩
    have h1 := Nat.mul_le_mul_left r (hA_ge2 a ha); have h2 := hA_le a ha
    rw [mul_comm r 2] at h1; exact le_trans h1 h2
  have hmy_2r : 2 * r ≤ my := by
    rcases Multiset.exists_mem_of_ne_zero ((Multiset.card_pos (s := B_sc)).mp (by clear * - hB_card; omega)) with ⟨b, hb⟩
    have h1 := Nat.mul_le_mul_left r (hB_ge2 b hb); have h2 := hB_le b hb
    rw [mul_comm r 2] at h1; exact le_trans h1 h2
  have hmx6 : 6 ≤ mx := by clear * - hr3 hmx_2r; omega
  have hmy6 : 6 ≤ my := by clear * - hr3 hmy_2r; omega
  have hD_tot : (r : ℤ) * ((B_sc.sum : ℤ) - (A.sum : ℤ)) = (mx : ℤ) - (my : ℤ) + 2 := by
    have hXs : X.sum = mx + 2 + r * A.sum := by rw [hX_eq]; simp [hmap_sum]; ring
    have hYs : Y.sum = my + r * B_sc.sum := by rw [hY_eq]; simp [hmap_sum]
    have h1 : (mx : ℤ) + 2 + (r : ℤ) * (A.sum : ℤ) = (my : ℤ) + (r : ℤ) * (B_sc.sum : ℤ) := by
      exact_mod_cast (show mx + 2 + r * A.sum = my + r * B_sc.sum by rw [← hXs, ← hYs, hX_sum, hY_sum])
    rw [mul_sub]; linarith only [h1]
  have hAB_card : A.card + B_sc.card = p + q - 3 := by
    have hXc : X.card = A.card + 2 := by rw [hX_eq]; simp
    have hYc : Y.card = B_sc.card + 1 := by rw [hY_eq]; simp
    clear * - hXY_pq hXc hYc; omega
  have hrun_ivt : ∀ (A_f A_r B_f B_r : Multiset ℕ),
      A_f + A_r = A → B_f + B_r = B_sc →
      A_r.card + B_r.card = 2 → 1 ≤ A_f.card → 1 ≤ B_f.card →
      (A_r.card = 2 → a0 ∈ A_r) → (B_r.card = 2 → a0 ∈ B_r) →
      (∃ (A1 A2_f B1 B2_f : Multiset ℕ),
        A1 + A2_f = A_f ∧ B1 + B2_f = B_f ∧ A1.card + B1.card = p - 2 ∧
        (4 : ℤ) - (my : ℤ) ≤ (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ)) ∧
        (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ)) ≤ (mx : ℤ)) ∨
      (∃ x y z : Perm (Fin d), fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = X ∧ fullCycleType z = Y ∧ x * y * z = 1 ∧ Transitive x y z) := by
    intro A_f A_r B_f B_r hA_sp hB_sp hR_card hAf1 hBf1 hAr2 hBr2
    set La := A_f.sort (· ≤ ·)
    set Lb := B_f.sort (· ≤ ·)
    have hspA := multiset_sort_spec A_f
    have hspB := multiset_sort_spec B_f
    have hLa_len : La.length = A_f.card := hspA.2.2.1
    have hLb_len : Lb.length = B_f.card := hspB.2.2.1
    set qx := mx / r
    set qy := my / r
    have hqx2 : 2 ≤ qx := (Nat.le_div_iff_mul_le (by clear * - hr3; omega)).mpr hmx_2r
    have hqy2 : 2 ≤ qy := (Nat.le_div_iff_mul_le (by clear * - hr3; omega)).mpr hmy_2r
    set L_tgt : ℤ := -(((my - 4) / r : ℕ) : ℤ)
    set U_tgt : ℤ := (qx : ℤ)
    have hL_ok : (4 : ℤ) - (my : ℤ) ≤ (r : ℤ) * L_tgt := by
      have h1 : r * ((my - 4) / r) ≤ my - 4 := Nat.mul_div_le (my - 4) r
      have h2 : (r : ℤ) * (((my - 4) / r : ℕ) : ℤ) ≤ (my : ℤ) - 4 := by
        have h1Z : ((r * ((my - 4) / r) : ℕ) : ℤ) ≤ ((my - 4 : ℕ) : ℤ) := by exact_mod_cast h1
        rw [Nat.cast_mul] at h1Z; clear * - h1Z hmy6; omega
      simp only [L_tgt, mul_neg]; linarith only [h2]
    have hU_ok : (r : ℤ) * U_tgt ≤ (mx : ℤ) := by
      have h1 : r * qx ≤ mx := Nat.mul_div_le mx r
      have h1Z : ((r * qx : ℕ) : ℤ) ≤ (mx : ℤ) := by exact_mod_cast h1
      rw [Nat.cast_mul] at h1Z; exact h1Z
    have hmy_div_ge : qy - 2 ≤ (my - 4) / r := by
      have h1 : r * (qy - 2) ≤ my - 4 := by
        have h2 : r * qy ≤ my := Nat.mul_div_le my r
        have h3 : r * (qy - 2) + 2 * r = r * qy := by
          have : qy - 2 + 2 = qy := by clear * - hqy2; omega
          conv_rhs => rw [← this, mul_add, mul_comm r 2]
        clear * - h2 h3 hr3; omega
      exact (Nat.le_div_iff_mul_le (by clear * - hr3; omega)).mpr (by rw [mul_comm]; exact h1)
    have hW_ge : (qx : ℤ) + (qy : ℤ) - 2 ≤ U_tgt - L_tgt := by
      simp only [U_tgt, L_tgt, sub_neg_eq_add]; clear * - hmy_div_ge hqy2; omega
    have hLa_bd : ∀ a ∈ La, 2 ≤ a ∧ a ≤ qx := fun a ha => by
      have ha' : a ∈ A := by rw [← hA_sp]; exact Multiset.mem_add.mpr (Or.inl ((hspA.2.2.2.2 a).mp ha))
      exact ⟨hA_ge2 a ha', (Nat.le_div_iff_mul_le (by clear * - hr3; omega)).mpr (by rw [mul_comm]; exact hA_le a ha')⟩
    have hLb_bd : ∀ b ∈ Lb, 2 ≤ b ∧ b ≤ qy := fun b hb => by
      have hb' : b ∈ B_sc := by rw [← hB_sp]; exact Multiset.mem_add.mpr (Or.inl ((hspB.2.2.2.2 b).mp hb))
      exact ⟨hB_ge2 b hb', (Nat.le_div_iff_mul_le (by clear * - hr3; omega)).mpr (by rw [mul_comm]; exact hB_le b hb')⟩
    have hGa : maxGapOk (qx - 2) La := maxGapOk_of_bounds (fun x hx => (hLa_bd x hx).1) (fun x hx => (hLa_bd x hx).2)
    have hGb : maxGapOk (qy - 2) Lb := maxGapOk_of_bounds (fun x hx => (hLb_bd x hx).1) (fun x hx => (hLb_bd x hx).2)
    have hAfBf : A_f.card + B_f.card = p + q - 5 := by
      have hAc : A_f.card + A_r.card = A.card := by rw [← Multiset.card_add, hA_sp]
      have hBc : B_f.card + B_r.card = B_sc.card := by rw [← Multiset.card_add, hB_sp]
      clear * - hAc hBc hR_card hAB_card; omega
    have hN_le : p - 2 ≤ La.length + Lb.length := by rw [hLa_len, hLb_len, hAfBf]; clear * - hp4 hpq; omega
    have hL_hi : (0 : ℤ) + (minSum Lb (p - 2 - min La.length (p - 2)) : ℤ) -
        (maxSum La (min La.length (p - 2)) : ℤ) ≤ U_tgt := by
      rw [zero_add]
      by_cases hle : p - 2 ≤ La.length
      · rw [min_eq_right hle, Nat.sub_self]
        have h0 : minSum Lb 0 = 0 := by simp [minSum]
        rw [h0]; simp only [Nat.cast_zero, zero_sub, U_tgt]; clear * - hqx2; omega
      · push Not at hle
        rw [min_eq_left (le_of_lt hle)]
        have hmax_all : maxSum La La.length = A_f.sum := by
          have := minSum_add_maxSum_compl La (Nat.zero_le La.length)
          have h0 : minSum La 0 = 0 := by simp [minSum]
          rw [h0, zero_add, Nat.sub_zero, hspA.2.2.2.1] at this; exact this
        rw [hmax_all]
        set mB := p - 2 - La.length
        have h2mB : 2 * mB ≤ B_f.card := by dsimp only [mB]; rw [hLa_len] at hle ⊢; clear * - hAfBf hAf1 hpq hle; omega
        have h2min := two_mul_minSum_le_sum (M := B_f) h2mB
        have hAr_bound : (r : ℤ) * (A_r.sum : ℤ) - (r : ℤ) * (A_f.sum : ℤ) ≤ (mx : ℤ) := by
          by_cases h0 : A_r.card = 0
          · have hAr0 : A_r = 0 := Multiset.card_eq_zero.mp h0
            rw [hAr0, Multiset.sum_zero, Nat.cast_zero, mul_zero, zero_sub]
            have hnn : (0 : ℤ) ≤ (r : ℤ) * (A_f.sum : ℤ) := by positivity
            linarith only [hnn, hmx6]
          · by_cases h1 : A_r.card = 1
            · rcases Multiset.card_eq_one.mp h1 with ⟨x, hx⟩
              rw [hx, Multiset.sum_singleton]
              have hx_le : r * x ≤ mx := hA_le x (by rw [← hA_sp, hx]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _)))
              have h1Z : (r : ℤ) * (x : ℤ) ≤ (mx : ℤ) := by exact_mod_cast hx_le
              have hnn : (0 : ℤ) ≤ (r : ℤ) * (A_f.sum : ℤ) := by positivity
              linarith only [h1Z, hnn]
            · have h2 : A_r.card = 2 := by clear * - h0 h1 hR_card; omega
              have ha0_in : a0 ∈ A_r := hAr2 h2
              have h1' : (A_r.erase a0).card = 1 := by rw [Multiset.card_erase_of_mem ha0_in, h2]; rfl
              rcases Multiset.card_eq_one.mp h1' with ⟨x, hx⟩
              have hAr_eq : A_r = a0 ::ₘ {x} := by have := Multiset.cons_erase ha0_in; rw [hx] at this; exact this.symm
              have hx_le : r * x ≤ mx := hA_le x (by rw [← hA_sp, hAr_eq]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _))))
              rcases Multiset.exists_mem_of_ne_zero ((Multiset.card_pos (s := A_f)).mp (by clear * - hAf1; omega)) with ⟨af, haf⟩
              have haf_ge : a0 ≤ af := hA_ge_a0 af (by rw [← hA_sp]; exact Multiset.mem_add.mpr (Or.inl haf))
              have haf_le : af ≤ A_f.sum := Multiset.le_sum_of_mem haf
              have hAr_s : A_r.sum = a0 + x := by rw [hAr_eq]; simp
              have h1Z : (r : ℤ) * (x : ℤ) ≤ (mx : ℤ) := by exact_mod_cast hx_le
              have h2Z : (r : ℤ) * (a0 : ℤ) ≤ (r : ℤ) * (A_f.sum : ℤ) := by
                have := Nat.mul_le_mul_left r (le_trans haf_ge haf_le); exact_mod_cast this
              rw [hAr_s, Nat.cast_add, mul_add]; linarith only [h1Z, h2Z]
        have hAs : A_f.sum + A_r.sum = A.sum := by rw [← Multiset.sum_add, hA_sp]
        have hBs : B_f.sum + B_r.sum = B_sc.sum := by rw [← Multiset.sum_add, hB_sp]
        have hlt_2mx : 2 * (r : ℤ) * ((minSum Lb mB : ℤ) - (A_f.sum : ℤ)) < 2 * (mx : ℤ) := by
          have h2Z : (2 : ℤ) * (minSum Lb mB : ℤ) ≤ (B_f.sum : ℤ) := by exact_mod_cast h2min
          have h2r : (2 : ℤ) * (r : ℤ) * (minSum Lb mB : ℤ) ≤ (r : ℤ) * (B_f.sum : ℤ) := by nlinarith only [h2Z, hr3]
          have hBr_nn : (0 : ℤ) ≤ (r : ℤ) * (B_r.sum : ℤ) := by positivity
          have hAsr : (r : ℤ) * (A_f.sum : ℤ) + (r : ℤ) * (A_r.sum : ℤ) = (r : ℤ) * (A.sum : ℤ) := by
            have : r * A_f.sum + r * A_r.sum = r * A.sum := by rw [← mul_add, hAs]
            exact_mod_cast this
          have hBsr : (r : ℤ) * (B_f.sum : ℤ) + (r : ℤ) * (B_r.sum : ℤ) = (r : ℤ) * (B_sc.sum : ℤ) := by
            have : r * B_f.sum + r * B_r.sum = r * B_sc.sum := by rw [← mul_add, hBs]
            exact_mod_cast this
          have hD_exp : (r : ℤ) * (B_sc.sum : ℤ) - (r : ℤ) * (A.sum : ℤ) = (mx : ℤ) - (my : ℤ) + 2 := by
            rw [← mul_sub]; exact hD_tot
          rw [mul_sub]; linarith only [h2r, hBr_nn, hAsr, hBsr, hD_exp, hAr_bound, hmy6]
        have hlt_mx : (r : ℤ) * ((minSum Lb mB : ℤ) - (A_f.sum : ℤ)) < (mx : ℤ) := by linarith only [hlt_2mx]
        by_contra hgt; push Not at hgt
        have hge_qx1 : (qx : ℤ) + 1 ≤ (minSum Lb mB : ℤ) - (A_f.sum : ℤ) := by clear * - hgt; omega
        have hmul : (r : ℤ) * ((qx : ℤ) + 1) ≤ (r : ℤ) * ((minSum Lb mB : ℤ) - (A_f.sum : ℤ)) := by nlinarith only [hge_qx1, hr3]
        have hdiv_lt : (mx : ℤ) < (r : ℤ) * ((qx : ℤ) + 1) := by
          have h1 := Nat.div_add_mod mx r; have h2 := Nat.mod_lt mx (by clear * - hr3; omega : 0 < r)
          have h3 : mx < r * (qx + 1) := by dsimp only [qx]; rw [mul_add, mul_one]; clear * - h1 h2; omega
          exact_mod_cast h3
        linarith only [hlt_mx, hmul, hdiv_lt]
    have hU_lo : L_tgt ≤ (0 : ℤ) + (maxSum Lb (p - 2 - (p - 2 - Lb.length)) : ℤ) -
        (minSum La (p - 2 - Lb.length) : ℤ) := by
      rw [zero_add]
      by_cases hle : p - 2 ≤ Lb.length
      · have hsub0 : p - 2 - Lb.length = 0 := Nat.sub_eq_zero_of_le hle
        rw [hsub0, Nat.sub_zero]
        have h0 : minSum La 0 = 0 := by simp [minSum]
        rw [h0]; simp only [Nat.cast_zero, sub_zero, L_tgt]; omega
      · push Not at hle
        have hsub : p - 2 - (p - 2 - Lb.length) = Lb.length := by clear * - hle; omega
        rw [hsub]
        have hmax_all : maxSum Lb Lb.length = B_f.sum := by
          have := minSum_add_maxSum_compl Lb (Nat.zero_le Lb.length)
          have h0 : minSum Lb 0 = 0 := by simp [minSum]
          rw [h0, zero_add, Nat.sub_zero, hspB.2.2.2.1] at this; exact this
        rw [hmax_all]
        set kA := p - 2 - Lb.length
        have h2kA : 2 * kA ≤ A_f.card := by dsimp only [kA]; rw [hLb_len] at hle ⊢; clear * - hAfBf hBf1 hpq hle; omega
        have h2min := two_mul_minSum_le_sum (M := A_f) h2kA
        have hBr_bound : (r : ℤ) * (B_r.sum : ℤ) - (r : ℤ) * (B_f.sum : ℤ) ≤ (my : ℤ) := by
          by_cases h0 : B_r.card = 0
          · have hBr0 : B_r = 0 := Multiset.card_eq_zero.mp h0
            rw [hBr0, Multiset.sum_zero, Nat.cast_zero, mul_zero, zero_sub]
            have hnn : (0 : ℤ) ≤ (r : ℤ) * (B_f.sum : ℤ) := by positivity
            linarith only [hnn, hmy6]
          · by_cases h1 : B_r.card = 1
            · rcases Multiset.card_eq_one.mp h1 with ⟨y, hy⟩
              rw [hy, Multiset.sum_singleton]
              have hy_le : r * y ≤ my := hB_le y (by rw [← hB_sp, hy]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _)))
              have h1Z : (r : ℤ) * (y : ℤ) ≤ (my : ℤ) := by exact_mod_cast hy_le
              have hnn : (0 : ℤ) ≤ (r : ℤ) * (B_f.sum : ℤ) := by positivity
              linarith only [h1Z, hnn]
            · have h2 : B_r.card = 2 := by clear * - h0 h1 hR_card; omega
              have ha0_in : a0 ∈ B_r := hBr2 h2
              have h1' : (B_r.erase a0).card = 1 := by rw [Multiset.card_erase_of_mem ha0_in, h2]; rfl
              rcases Multiset.card_eq_one.mp h1' with ⟨y, hy⟩
              have hBr_eq : B_r = a0 ::ₘ {y} := by have := Multiset.cons_erase ha0_in; rw [hy] at this; exact this.symm
              have hy_le : r * y ≤ my := hB_le y (by rw [← hB_sp, hBr_eq]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _))))
              rcases Multiset.exists_mem_of_ne_zero ((Multiset.card_pos (s := B_f)).mp (by clear * - hBf1; omega)) with ⟨bf, hbf⟩
              have hbf_ge : a0 ≤ bf := hB_ge_a0 bf (by rw [← hB_sp]; exact Multiset.mem_add.mpr (Or.inl hbf))
              have hbf_le : bf ≤ B_f.sum := Multiset.le_sum_of_mem hbf
              have hBr_s : B_r.sum = a0 + y := by rw [hBr_eq]; simp
              have h1Z : (r : ℤ) * (y : ℤ) ≤ (my : ℤ) := by exact_mod_cast hy_le
              have h2Z : (r : ℤ) * (a0 : ℤ) ≤ (r : ℤ) * (B_f.sum : ℤ) := by
                have := Nat.mul_le_mul_left r (le_trans hbf_ge hbf_le); exact_mod_cast this
              rw [hBr_s, Nat.cast_add, mul_add]; linarith only [h1Z, h2Z]
        have hAs : A_f.sum + A_r.sum = A.sum := by rw [← Multiset.sum_add, hA_sp]
        have hBs : B_f.sum + B_r.sum = B_sc.sum := by rw [← Multiset.sum_add, hB_sp]
        have hge_bd : (8 : ℤ) - 2 * (my : ℤ) ≤ 2 * (r : ℤ) * ((B_f.sum : ℤ) - (minSum La kA : ℤ)) := by
          have h2Z : (2 : ℤ) * (minSum La kA : ℤ) ≤ (A_f.sum : ℤ) := by exact_mod_cast h2min
          have h2r : (2 : ℤ) * (r : ℤ) * (minSum La kA : ℤ) ≤ (r : ℤ) * (A_f.sum : ℤ) := by nlinarith only [h2Z, hr3]
          have hAr_nn : (0 : ℤ) ≤ (r : ℤ) * (A_r.sum : ℤ) := by positivity
          have hAsr : (r : ℤ) * (A_f.sum : ℤ) + (r : ℤ) * (A_r.sum : ℤ) = (r : ℤ) * (A.sum : ℤ) := by
            have : r * A_f.sum + r * A_r.sum = r * A.sum := by rw [← mul_add, hAs]
            exact_mod_cast this
          have hBsr : (r : ℤ) * (B_f.sum : ℤ) + (r : ℤ) * (B_r.sum : ℤ) = (r : ℤ) * (B_sc.sum : ℤ) := by
            have : r * B_f.sum + r * B_r.sum = r * B_sc.sum := by rw [← mul_add, hBs]
            exact_mod_cast this
          have hD_exp : (r : ℤ) * (B_sc.sum : ℤ) - (r : ℤ) * (A.sum : ℤ) = (mx : ℤ) - (my : ℤ) + 2 := by
            rw [← mul_sub]; exact hD_tot
          rw [mul_sub]; linarith only [h2r, hAr_nn, hAsr, hBsr, hD_exp, hBr_bound, hmx6]
        have hge_4my : (4 : ℤ) - (my : ℤ) ≤ (r : ℤ) * ((B_f.sum : ℤ) - (minSum La kA : ℤ)) := by linarith only [hge_bd]
        by_contra hlt; push Not at hlt
        have hle_L1 : (B_f.sum : ℤ) - (minSum La kA : ℤ) ≤ L_tgt - 1 := by clear * - hlt; omega
        have hmul : (r : ℤ) * ((B_f.sum : ℤ) - (minSum La kA : ℤ)) ≤ (r : ℤ) * (L_tgt - 1) := by nlinarith only [hle_L1, hr3]
        have hdiv_gt : (r : ℤ) * (L_tgt - 1) < (4 : ℤ) - (my : ℤ) := by
          have h1 := Nat.div_add_mod (my - 4) r; have h2 := Nat.mod_lt (my - 4) (by clear * - hr3; omega : 0 < r)
          have h3 : my - 4 < r * ((my - 4) / r + 1) := by rw [mul_add, mul_one]; clear * - h1 h2; omega
          have h3Z : (my : ℤ) - 4 < (r : ℤ) * ((((my - 4) / r : ℕ) : ℤ) + 1) := by
            have h3' : ((my - 4 : ℕ) : ℤ) < ((r * ((my - 4) / r + 1) : ℕ) : ℤ) := by exact_mod_cast h3
            rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h3'; clear * - h3' hmy6; omega
          have hneg : (r : ℤ) * (L_tgt - 1) = -((r : ℤ) * ((((my - 4) / r : ℕ) : ℤ) + 1)) := by
            simp only [L_tgt]; ring
          linarith only [h3Z, hneg]
        linarith only [hge_4my, hmul, hdiv_gt]
    rcases exists_max_ivt_or_jump La Lb hspA.1 hspB.1 hGa hGb (dres := 0) (A := L_tgt) (B := U_tgt)
      (by simp only [L_tgt, U_tgt]; omega)
      (by clear * - hW_ge hqx2 hqy2; omega) (by clear * - hW_ge hqx2 hqy2; omega) hN_le hU_lo hL_hi with
      ⟨A1, A2_f, B1, B2_f, hA12, hB12, hcard1, hlo, hhi⟩ | ⟨k0, hk0_lo, hk0_lt, hLk, hUk1⟩
    · left
      rw [hspA.2.1] at hA12; rw [hspB.2.1] at hB12; rw [zero_add] at hlo hhi
      exact ⟨A1, A2_f, B1, B2_f, hA12, hB12, hcard1,
        le_trans hL_ok (by nlinarith only [hlo, hr3]), le_trans (by nlinarith only [hhi, hr3]) hU_ok⟩
    · right
      rw [zero_add] at hLk hUk1
      have hLa_pos : 0 < La.length := by rw [hLa_len]; exact hAf1
      have hLb_pos : 0 < Lb.length := by rw [hLb_len]; exact hBf1
      have hk0_lt_A : k0 < La.length := lt_of_lt_of_le hk0_lt (min_le_left _ _)
      have hk0_lt_f : k0 < p - 2 := lt_of_lt_of_le hk0_lt (min_le_right _ _)
      have hm_lt_B : p - 2 - (k0 + 1) < Lb.length := by clear * - hk0_lo hk0_lt_f; omega
      have hstepA : minSum La (k0 + 1) ≤ La[0]'hLa_pos + maxSum La k0 := minSum_succ_le_head_add_maxSum hspA.1 hk0_lt_A
      have hstepB0 := minSum_succ_le_head_add_maxSum hspB.1 hm_lt_B
      have hsub_eq : p - 2 - (k0 + 1) + 1 = p - 2 - k0 := by clear * - hk0_lt_f; omega
      rw [hsub_eq] at hstepB0
      have hstepB : minSum Lb (p - 2 - k0) ≤ Lb[0]'hLb_pos + maxSum Lb (p - 2 - (k0 + 1)) := hstepB0
      have hLa0_le : La[0]'hLa_pos ≤ qx := (hLa_bd _ (List.getElem_mem hLa_pos)).2
      have hLb0_le : Lb[0]'hLb_pos ≤ qy := (hLb_bd _ (List.getElem_mem hLb_pos)).2
      have hgap_eq : U_tgt - L_tgt + 2 ≤ (La[0]'hLa_pos : ℤ) + (Lb[0]'hLb_pos : ℤ) := by
        clear * - hLk hUk1 hstepA hstepB; omega
      have hdiv_eq : (my - 4) / r = qy - 2 := by
        simp only [U_tgt, L_tgt, sub_neg_eq_add] at hgap_eq
        clear * - hgap_eq hLa0_le hLb0_le hmy_div_ge hqy2; omega
      have hLa0_eq : La[0]'hLa_pos = qx := by
        simp only [U_tgt, L_tgt, sub_neg_eq_add, hdiv_eq] at hgap_eq
        clear * - hgap_eq hLa0_le hLb0_le hqy2; omega
      have hLb0_eq : Lb[0]'hLb_pos = qy := by
        simp only [U_tgt, L_tgt, sub_neg_eq_add, hdiv_eq] at hgap_eq
        clear * - hgap_eq hLa0_le hLb0_le hqy2; omega
      have hr_eq3 : r = 3 ∧ my % 3 = 0 := by
        have hlt_mul : my - 4 < r * (qy - 1) := by
          have h1 := Nat.div_add_mod (my - 4) r; have h2 := Nat.mod_lt (my - 4) (by clear * - hr3; omega : 0 < r)
          rw [hdiv_eq] at h1
          have h3 : r * (qy - 2) + r = r * (qy - 1) := by
            rw [← mul_add_one]; congr 1; clear * - hqy2; omega
          clear * - h1 h2 h3; omega
        have hmy_ge : r * qy ≤ my := Nat.mul_div_le my r
        have hmy_eq_mul : r * (qy - 1) + r = r * qy := by
          rw [← mul_add_one, Nat.sub_add_cancel (by clear * - hqy2; omega)]
        have hr3_eq : r = 3 := by clear * - hlt_mul hmy_ge hmy_eq_mul hr3; omega
        rw [hr3_eq] at hlt_mul hmy_ge hmy_eq_mul
        have hmy_eq : my = 3 * qy := by clear * - hlt_mul hmy_ge hmy_eq_mul; omega
        exact ⟨hr3_eq, by rw [hmy_eq]; omega⟩
      have hAf_const : ∀ a ∈ A_f, a = qx := fun a ha => by
        rcases List.getElem_of_mem ((hspA.2.2.2.2 a).mpr ha) with ⟨i, hi, rfl⟩
        exact le_antisymm (hLa_bd _ (List.getElem_mem hi)).2
          (hLa0_eq ▸ list_getElem_mono_of_pairwise hspA.1 (Nat.zero_le i) hi)
      have hBf_const : ∀ b ∈ B_f, b = qy := fun b hb => by
        rcases List.getElem_of_mem ((hspB.2.2.2.2 b).mpr hb) with ⟨i, hi, rfl⟩
        exact le_antisymm (hLb_bd _ (List.getElem_mem hi)).2
          (hLb0_eq ▸ list_getElem_mono_of_pairwise hspB.1 (Nat.zero_le i) hi)
      have hLk_eq : (minSum Lb (p - 2 - k0) : ℤ) - (maxSum La k0 : ℤ) = (qx : ℤ) + 1 := by
        simp only [U_tgt, L_tgt, sub_neg_eq_add, hdiv_eq] at hLk hUk1 hgap_eq
        clear * - hLk hUk1 hstepA hstepB hLa0_eq hLb0_eq hqy2; omega
      rcases multiset_split_minSum A_f (k0 + 1) (by rw [← hLa_len]; exact hk0_lt_A) with ⟨A1', A2_f', hA12', hcA1', hsA1', _, _⟩
      rcases multiset_split_minSum B_f (p - 2 - k0) (by rw [← hLb_len]; clear * - hm_lt_B hsub_eq; omega) with ⟨B1', B2_f', hB12', hcB1', hsB1', _, _⟩
      have hsum_const : ∀ (S : Multiset ℕ) (c : ℕ), (∀ z ∈ S, z = c) → S.sum = S.card * c := fun S c hS => by
        induction S using Multiset.induction_on with
        | empty => simp
        | cons z t ih =>
          rw [Multiset.sum_cons, Multiset.card_cons, hS z (Multiset.mem_cons_self _ _),
            ih (fun w hw => hS w (Multiset.mem_cons_of_mem hw))]; ring
      have hA1'_s : A1'.sum = (k0 + 1) * qx := by
        rw [hsum_const A1' qx (fun a ha => hAf_const a (by rw [hA12']; exact Multiset.mem_add.mpr (Or.inl ha))), hcA1']
      have hmaxA_s : maxSum La k0 = k0 * qx := by
        rcases multiset_split_minSum A_f (A_f.card - k0) (Nat.sub_le _ _) with ⟨M1, M2, hM, hc1, _, hs2, _⟩
        have hsub : A_f.card - (A_f.card - k0) = k0 := by rw [← hLa_len]; clear * - hk0_lt_A; omega
        rw [hsub] at hs2
        have hc2 : M2.card = k0 := by
          have : A_f.card = M1.card + M2.card := by rw [hM, Multiset.card_add]
          rw [← hLa_len] at this hc1; clear * - this hc1 hk0_lt_A; omega
        rw [← hs2, hsum_const M2 qx (fun a ha => hAf_const a (by rw [hM]; exact Multiset.mem_add.mpr (Or.inr ha))), hc2]
      have hdiff1 : (B1'.sum : ℤ) - (A1'.sum : ℤ) = 1 := by
        rw [hsB1', hA1'_s]; rw [hmaxA_s] at hLk_eq
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hLk_eq ⊢; linarith only [hLk_eq]
      have hmx_mod : (mx + 2) % 3 = 0 := by
        have hdvd : (r : ℤ) ∣ (mx : ℤ) + 2 - (my : ℤ) := ⟨(B_sc.sum : ℤ) - (A.sum : ℤ), by linarith only [hD_tot]⟩
        rw [hr_eq3.1] at hdvd
        have h1 : (mx + 2) % 3 = my % 3 := by exact_mod_cast Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
        rw [h1, hr_eq3.2]
      have hmx_ge7 : 7 ≤ mx := by
        have h1 := Nat.div_add_mod mx 3; have h2 : mx % 3 = 1 := by clear * - hmx_mod; omega
        have hqx_def : qx = mx / 3 := by dsimp only [qx]; rw [hr_eq3.1]
        have h3 : 3 * 2 ≤ 3 * qx := Nat.mul_le_mul_left 3 hqx2
        rw [← hqx_def] at h1; clear * - h1 h2 h3; omega
      have hB1'_ne : B1' ≠ 0 := Multiset.card_pos.mp (by rw [hcB1']; clear * - hk0_lt_f; omega)
      refine h3_s2_m1_2inX2_driver hd_eq hp4 hr3 hmx3 hmy3 hX_sum hY_sum hXY_pq hX_eq hY_eq
        (A1 := A1') (A2 := A2_f' + A_r) (B1 := B1') (B2 := B2_f' + B_r)
        (by rw [← add_assoc, ← hA12', hA_sp]) (by rw [← add_assoc, ← hB12', hB_sp])
        hA_pos hB_pos (by rw [hcA1', hcB1']; clear * - hk0_lt_f; omega)
        (by rw [hdiff1, mul_one, hr_eq3.1]; clear * - hmy6; omega)
        (by rw [hdiff1, mul_one, hr_eq3.1]; clear * - hmx_ge7; omega)
        (by rw [hdiff1]; decide)
        (by rw [hdiff1, mul_one, hr_eq3.1]; clear * - hmx_mod hr_eq3; omega) ?_
      intro d1 w1 v1 hw1 hv1 hne1 hsumB hsumC
      refine edgeAt_of_r_scaled (by clear * - hr3; omega) hw1 hv1 hne1
        (Multiset.card_pos.mp (by rw [hcA1']; omega)) hB1'_ne
        (fun a ha => hA_pos a (by rw [← hA_sp, hA12']; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl ha)))))
        (fun b hb => hB_pos b (by rw [← hB_sp, hB12']; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl hb)))))
        hsumB hsumC ?_
      intro g _ hgdiff _
      rw [hdiff1] at hgdiff
      have hg1 : g = 1 := Nat.dvd_one.mp hgdiff
      rw [hg1, mul_one]
      have hge2 : ∀ z ∈ A1' + B1', 2 ≤ z := fun z hz => by
        rcases Multiset.mem_add.mp hz with ha | hb
        · exact hA_ge2 z (by rw [← hA_sp, hA12']; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl ha))))
        · exact hB_ge2 z (by rw [← hB_sp, hB12']; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl hb))))
      have hsum_ge : 2 * (A1' + B1').card ≤ (A1' + B1').sum := multiset_sum_ge_mul_card_comm hge2
      rw [Multiset.card_add, Multiset.sum_add] at hsum_ge; clear * - hsum_ge; omega
  have hfinish_pair : ∀ (a1 : ℕ), ¬ a0 ∣ a1 → ∀ (A_f A_r B_f B_r : Multiset ℕ),
      A_f + A_r = A → B_f + B_r = B_sc →
      A_r.card + B_r.card = 2 → 1 ≤ A_f.card → 1 ≤ B_f.card →
      a0 ::ₘ {a1} ≤ A_r + B_r →
      ∃ x y z : Perm (Fin d), fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = X ∧ fullCycleType z = Y ∧ x * y * z = 1 ∧ Transitive x y z := by
    intro a1 hndvd A_f A_r B_f B_r hA_sp hB_sp hR_card hAf1 hBf1 hpairR
    have hAr2 : A_r.card = 2 → a0 ∈ A_r := fun h2 => by
      have hBr0 : B_r = 0 := Multiset.card_eq_zero.mp (by clear * - h2 hR_card; omega)
      rw [hBr0, add_zero] at hpairR; exact Multiset.mem_of_le hpairR (Multiset.mem_cons_self _ _)
    have hBr2 : B_r.card = 2 → a0 ∈ B_r := fun h2 => by
      have hAr0 : A_r = 0 := Multiset.card_eq_zero.mp (by clear * - h2 hR_card; omega)
      rw [hAr0, zero_add] at hpairR; exact Multiset.mem_of_le hpairR (Multiset.mem_cons_self _ _)
    rcases hrun_ivt A_f A_r B_f B_r hA_sp hB_sp hR_card hAf1 hBf1 hAr2 hBr2 with
      ⟨A1, A2_f, B1, B2_f, hA12, hB12, hcard1, hlo, hhi⟩ | hdone
    · set A2 := A2_f + A_r
      set B2 := B2_f + B_r
      have hA_sp2 : A1 + A2 = A := by rw [← add_assoc, hA12, hA_sp]
      have hB_sp2 : B1 + B2 = B_sc := by rw [← add_assoc, hB12, hB_sp]
      have hpair2 : a0 ::ₘ {a1} ≤ A2 + B2 := by
        refine le_trans hpairR ?_
        have : A2 + B2 = (A2_f + B2_f) + (A_r + B_r) := by simp only [A2, B2]; abel
        rw [this]; exact Multiset.le_add_left _ _
      by_cases htie_eq : (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ)) = (mx : ℤ) - (my : ℤ) + 2
      · have hA2B2 : A2.sum = B2.sum := by
          have hAs : A1.sum + A2.sum = A.sum := by rw [← Multiset.sum_add, hA_sp2]
          have hBs : B1.sum + B2.sum = B_sc.sum := by rw [← Multiset.sum_add, hB_sp2]
          have hAsZ : (A1.sum : ℤ) + (A2.sum : ℤ) = (A.sum : ℤ) := by exact_mod_cast hAs
          have hBsZ : (B1.sum : ℤ) + (B2.sum : ℤ) = (B_sc.sum : ℤ) := by exact_mod_cast hBs
          have hexp : (r : ℤ) * ((B2.sum : ℤ) - (A2.sum : ℤ)) =
              (r : ℤ) * ((B_sc.sum : ℤ) - (A.sum : ℤ)) - (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ)) := by
            rw [← hAsZ, ← hBsZ]; ring
          have h1 : (r : ℤ) * ((B2.sum : ℤ) - (A2.sum : ℤ)) = 0 := by linarith only [hexp, hD_tot, htie_eq]
          rcases mul_eq_zero.mp h1 with hr0 | h0; clear * - hr3 hr0; omega; clear * - h0; omega
        have hA2_ne : A2 ≠ 0 := by
          intro h0; rw [h0, Multiset.sum_zero] at hA2B2
          have hB2_0 : B2 = 0 := by
            by_contra hne; rcases Multiset.exists_mem_of_ne_zero hne with ⟨b, hb⟩
            have hb1 := hB_pos b (by rw [← hB_sp2]; exact Multiset.mem_add.mpr (Or.inr hb))
            have hble := Multiset.le_sum_of_mem hb; clear * - hble hb1 hA2B2; omega
          have := Multiset.card_le_card hpair2; rw [h0, hB2_0] at this; simp at this
        have hB2_ne : B2 ≠ 0 := by
          intro h0; rw [h0, Multiset.sum_zero] at hA2B2
          rcases Multiset.exists_mem_of_ne_zero hA2_ne with ⟨a, ha⟩
          have ha1 := hA_pos a (by rw [← hA_sp2]; exact Multiset.mem_add.mpr (Or.inr ha))
          have hale := Multiset.le_sum_of_mem ha; clear * - hale ha1 hA2B2; omega
        exact h3_s2_n0_break_tie hd_eq hp4 hpq hr3 hr_odd hmx3 hmy3 ha0_ge2 hndvd
          hX_sum hY_sum hXY_pq hX_eq hY_eq hA_sp2 hB_sp2 hA_ge_a0 hB_ge_a0 hA_le hB_le hAB_gcd
          hcard1 hA2_ne hB2_ne hA2B2 hpair2
      · refine h3_s2_m1_driver hd_eq hp4 hpq hr3 hmx3 hmy3 hX_sum hY_sum hXY_pq hX_eq hY_eq
          hA_sp2 hB_sp2 hA_pos hB_pos hcard1 hlo hhi htie_eq ?_
        intro d2 w2 v2 hw2 hv2 hne2 hsumB hsumC
        by_cases hA20 : A2 = 0
        · have hB2_ne : B2 ≠ 0 := by
            intro h0; have := Multiset.card_le_card hpair2; rw [hA20, h0] at this; simp at this
          rw [hA20, Multiset.map_zero, Multiset.sum_zero, add_zero] at hsumB
          rw [hA20, Multiset.map_zero, ← hsumB]
          rw [← hsumB] at hsumC
          exact singleton_star_edgeAt hv2 (by simp [hB2_ne])
            (fun y hy => by
              rcases Multiset.mem_map.mp hy with ⟨b, hb, rfl⟩
              have := Nat.mul_le_mul hr3 (hB_pos b (by rw [← hB_sp2]; exact Multiset.mem_add.mpr (Or.inr hb)))
              clear * - this; omega) hsumC
        · by_cases hB20 : B2 = 0
          · rw [hB20, Multiset.map_zero, Multiset.sum_zero, add_zero] at hsumC
            rw [hB20, Multiset.map_zero, ← hsumC]
            rw [← hsumC] at hsumB
            exact edgeAt_symm (singleton_star_edgeAt hw2 (by simp [hA20])
              (fun x hx => by
                rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩
                have := Nat.mul_le_mul hr3 (hA_pos a (by rw [← hA_sp2]; exact Multiset.mem_add.mpr (Or.inr ha)))
                clear * - this; omega) hsumB)
          · exact edgeAt_of_r_scaled_pair (by clear * - hr3; omega) hw2 hv2 hne2 hA20 hB20 ha0_ge2 hndvd
              (fun z hz => by
                rcases Multiset.mem_add.mp hz with ha | hb
                · exact hA_ge_a0 z (by rw [← hA_sp2]; exact Multiset.mem_add.mpr (Or.inr ha))
                · exact hB_ge_a0 z (by rw [← hB_sp2]; exact Multiset.mem_add.mpr (Or.inr hb)))
              hsumB hsumC (fun g _ _ hg =>
                ⟨hg a0 (Multiset.mem_of_le hpair2 (Multiset.mem_cons_self _ _)),
                 hg a1 (Multiset.mem_of_le hpair2 (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _)))⟩)
    · exact hdone
  by_cases hexB : ∃ a1 ∈ B_sc, ¬ a0 ∣ a1
  · rcases hexB with ⟨a1, ha1_B, hndvd⟩
    by_cases ha0_B : a0 ∈ B_sc
    · have hne01 : a0 ≠ a1 := fun h => hndvd (h ▸ dvd_refl a0)
      have ha1_er : a1 ∈ B_sc.erase a0 := (Multiset.mem_erase_of_ne hne01.symm).mpr ha1_B
      set B_f := (B_sc.erase a0).erase a1
      refine hfinish_pair a1 hndvd A 0 B_f (a0 ::ₘ {a1}) (add_zero A) ?_ (by simp)
        (by clear * - hA_card; omega) ?_ (by simp)
      · rw [add_comm, Multiset.cons_add, Multiset.singleton_add, Multiset.cons_erase ha1_er, Multiset.cons_erase ha0_B]
      · rw [Multiset.card_erase_of_mem ha1_er, Multiset.card_erase_of_mem ha0_B, Nat.pred_eq_sub_one, Nat.pred_eq_sub_one]; clear * - hB_card; omega
    · have ha0_A : a0 ∈ A := by rcases Multiset.mem_add.mp ha0_mem with h | h; exact h; exact (ha0_B h).elim
      refine hfinish_pair a1 hndvd (A.erase a0) {a0} (B_sc.erase a1) {a1}
        (by rw [add_comm, Multiset.singleton_add, Multiset.cons_erase ha0_A])
        (by rw [add_comm, Multiset.singleton_add, Multiset.cons_erase ha1_B])
        (by simp) (by rw [Multiset.card_erase_of_mem ha0_A, Nat.pred_eq_sub_one]; clear * - hA_card; omega)
        (by rw [Multiset.card_erase_of_mem ha1_B, Nat.pred_eq_sub_one]; clear * - hB_card; omega)
        (by rw [Multiset.singleton_add])
  · push Not at hexB
    have hexA : ∃ a1 ∈ A, ¬ a0 ∣ a1 := by
      by_contra hall; push Not at hall
      have hdvd : a0 ∣ (A + B_sc).gcd := by
        rw [Multiset.dvd_gcd]; intro z hz
        rcases Multiset.mem_add.mp hz with ha | hb; exact hall z ha; exact hexB z hb
      rw [hAB_gcd] at hdvd; have := Nat.le_of_dvd (by decide) hdvd; clear * - this ha0_ge2; omega
    rcases hexA with ⟨a1, ha1_A, hndvd⟩
    by_cases ha0_B : a0 ∈ B_sc
    · refine hfinish_pair a1 hndvd (A.erase a1) {a1} (B_sc.erase a0) {a0}
        (by rw [add_comm, Multiset.singleton_add, Multiset.cons_erase ha1_A])
        (by rw [add_comm, Multiset.singleton_add, Multiset.cons_erase ha0_B])
        (by simp) (by rw [Multiset.card_erase_of_mem ha1_A, Nat.pred_eq_sub_one]; clear * - hA_card; omega)
        (by rw [Multiset.card_erase_of_mem ha0_B, Nat.pred_eq_sub_one]; clear * - hB_card; omega)
        (by rw [add_comm ({a1} : Multiset ℕ), Multiset.singleton_add])
    · have ha0_A : a0 ∈ A := by rcases Multiset.mem_add.mp ha0_mem with h | h; exact h; exact (ha0_B h).elim
      have hne01 : a0 ≠ a1 := fun h => hndvd (h ▸ dvd_refl a0)
      have ha1_er : a1 ∈ A.erase a0 := (Multiset.mem_erase_of_ne hne01.symm).mpr ha1_A
      by_cases hA3 : 3 ≤ A.card
      · set A_f := (A.erase a0).erase a1
        refine hfinish_pair a1 hndvd A_f (a0 ::ₘ {a1}) B_sc 0 ?_ (add_zero B_sc) (by simp)
          (by rw [Multiset.card_erase_of_mem ha1_er, Multiset.card_erase_of_mem ha0_A, Nat.pred_eq_sub_one, Nat.pred_eq_sub_one]; clear * - hA3; omega)
          (by clear * - hB_card; omega) (by simp)
        rw [add_comm, Multiset.cons_add, Multiset.singleton_add, Multiset.cons_erase ha1_er, Multiset.cons_erase ha0_A]
      · have hA2_eq : A.card = 2 := by clear * - hA_card hA3; omega
        have hAf_eq : A.erase a1 = {a0} := by
          have hc : (A.erase a1).card = 1 := by rw [Multiset.card_erase_of_mem ha1_A, hA2_eq]; rfl
          have hmem : a0 ∈ A.erase a1 := (Multiset.mem_erase_of_ne hne01).mpr ha0_A
          have her0 : (A.erase a1).erase a0 = 0 := Multiset.card_eq_zero.mp (by rw [Multiset.card_erase_of_mem hmem, hc]; rfl)
          have hce := Multiset.cons_erase hmem; rw [her0] at hce; simpa using hce.symm
        rcases Multiset.exists_mem_of_ne_zero ((Multiset.card_pos (s := B_sc)).mp (by clear * - hB_card; omega)) with ⟨b0, hb0⟩
        rcases hrun_ivt (A.erase a1) {a1} (B_sc.erase b0) {b0}
          (by rw [add_comm, Multiset.singleton_add, Multiset.cons_erase ha1_A])
          (by rw [add_comm, Multiset.singleton_add, Multiset.cons_erase hb0])
          (by simp) (by rw [hAf_eq]; simp)
          (by rw [Multiset.card_erase_of_mem hb0, Nat.pred_eq_sub_one]; clear * - hB_card; omega)
          (by intro h; simp at h) (by intro h; simp at h) with
          ⟨A1, A2_f, B1, B2_f, hA12, hB12, hcard1, hlo, hhi⟩ | hdone
        · set A2 := A2_f + {a1}
          set B2 := B2_f + {b0}
          have hA_sp2 : A1 + A2 = A := by rw [← add_assoc, hA12, add_comm, Multiset.singleton_add, Multiset.cons_erase ha1_A]
          have hB_sp2 : B1 + B2 = B_sc := by rw [← add_assoc, hB12, add_comm, Multiset.singleton_add, Multiset.cons_erase hb0]
          have hA2_ne : A2 ≠ 0 := by intro h; simp [A2] at h
          have hB2_ne : B2 ≠ 0 := by intro h; simp [B2] at h
          by_cases hA10 : A1 = 0
          · have hA2_pair : A2 = a0 ::ₘ {a1} := by
              rw [hA10, zero_add, hAf_eq] at hA12; simp [A2, hA12]
            have hpair2 : a0 ::ₘ {a1} ≤ A2 + B2 := by rw [hA2_pair]; exact Multiset.le_add_right _ _
            by_cases htie_eq : (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ)) = (mx : ℤ) - (my : ℤ) + 2
            · have hA2B2 : A2.sum = B2.sum := by
                have hAs : A1.sum + A2.sum = A.sum := by rw [← Multiset.sum_add, hA_sp2]
                have hBs : B1.sum + B2.sum = B_sc.sum := by rw [← Multiset.sum_add, hB_sp2]
                have hAsZ : (A1.sum : ℤ) + (A2.sum : ℤ) = (A.sum : ℤ) := by exact_mod_cast hAs
                have hBsZ : (B1.sum : ℤ) + (B2.sum : ℤ) = (B_sc.sum : ℤ) := by exact_mod_cast hBs
                have hexp : (r : ℤ) * ((B2.sum : ℤ) - (A2.sum : ℤ)) =
                    (r : ℤ) * ((B_sc.sum : ℤ) - (A.sum : ℤ)) - (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ)) := by
                  rw [← hAsZ, ← hBsZ]; ring
                have h1 : (r : ℤ) * ((B2.sum : ℤ) - (A2.sum : ℤ)) = 0 := by linarith only [hexp, hD_tot, htie_eq]
                rcases mul_eq_zero.mp h1 with hr0 | h0; clear * - hr3 hr0; omega; clear * - h0; omega
              exact h3_s2_n0_break_tie hd_eq hp4 hpq hr3 hr_odd hmx3 hmy3 ha0_ge2 hndvd
                hX_sum hY_sum hXY_pq hX_eq hY_eq hA_sp2 hB_sp2 hA_ge_a0 hB_ge_a0 hA_le hB_le hAB_gcd
                hcard1 hA2_ne hB2_ne hA2B2 hpair2
            · refine h3_s2_m1_driver hd_eq hp4 hpq hr3 hmx3 hmy3 hX_sum hY_sum hXY_pq hX_eq hY_eq
                hA_sp2 hB_sp2 hA_pos hB_pos hcard1 hlo hhi htie_eq ?_
              intro d2 w2 v2 hw2 hv2 hne2 hsumB hsumC
              exact edgeAt_of_r_scaled_pair (by clear * - hr3; omega) hw2 hv2 hne2 hA2_ne hB2_ne ha0_ge2 hndvd
                (fun z hz => by
                  rcases Multiset.mem_add.mp hz with ha | hb
                  · exact hA_ge_a0 z (by rw [← hA_sp2]; exact Multiset.mem_add.mpr (Or.inr ha))
                  · exact hB_ge_a0 z (by rw [← hB_sp2]; exact Multiset.mem_add.mpr (Or.inr hb)))
                hsumB hsumC (fun g _ _ hg =>
                  ⟨hg a0 (Multiset.mem_of_le hpair2 (Multiset.mem_cons_self _ _)),
                   hg a1 (Multiset.mem_of_le hpair2 (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _)))⟩)
          · have hA2f0 : A2_f = 0 := by
              have h1 : A1.card + A2_f.card = 1 := by rw [← Multiset.card_add, hA12, hAf_eq]; simp
              have h2 : 1 ≤ A1.card := Multiset.card_pos.mpr hA10
              exact Multiset.card_eq_zero.mp (by clear * - h1 h2; omega)
            have hA2_sing : A2 = {a1} := by simp [A2, hA2f0]
            have ha0_dvd_B2 : a0 ∣ B2.sum := by
              have hd : ∀ S : Multiset ℕ, (∀ b ∈ S, a0 ∣ b) → a0 ∣ S.sum := fun S hS => by
                induction S using Multiset.induction_on with
                | empty => simp
                | cons b t ih =>
                  rw [Multiset.sum_cons]
                  exact dvd_add (hS b (Multiset.mem_cons_self _ _)) (ih (fun z hz => hS z (Multiset.mem_cons_of_mem hz)))
              exact hd B2 (fun b hb => hexB b (by rw [← hB_sp2]; exact Multiset.mem_add.mpr (Or.inr hb)))
            have hne_tie : (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ)) ≠ (mx : ℤ) - (my : ℤ) + 2 := by
              intro htie_eq
              have hA2B2 : A2.sum = B2.sum := by
                have hAs : A1.sum + A2.sum = A.sum := by rw [← Multiset.sum_add, hA_sp2]
                have hBs : B1.sum + B2.sum = B_sc.sum := by rw [← Multiset.sum_add, hB_sp2]
                have hAsZ : (A1.sum : ℤ) + (A2.sum : ℤ) = (A.sum : ℤ) := by exact_mod_cast hAs
                have hBsZ : (B1.sum : ℤ) + (B2.sum : ℤ) = (B_sc.sum : ℤ) := by exact_mod_cast hBs
                have hexp : (r : ℤ) * ((B2.sum : ℤ) - (A2.sum : ℤ)) =
                    (r : ℤ) * ((B_sc.sum : ℤ) - (A.sum : ℤ)) - (r : ℤ) * ((B1.sum : ℤ) - (A1.sum : ℤ)) := by
                  rw [← hAsZ, ← hBsZ]; ring
                have h1 : (r : ℤ) * ((B2.sum : ℤ) - (A2.sum : ℤ)) = 0 := by linarith only [hexp, hD_tot, htie_eq]
                rcases mul_eq_zero.mp h1 with hr0 | h0; clear * - hr3 hr0; omega; clear * - h0; omega
              rw [hA2_sing, Multiset.sum_singleton] at hA2B2
              exact hndvd (hA2B2 ▸ ha0_dvd_B2)
            refine h3_s2_m1_driver hd_eq hp4 hpq hr3 hmx3 hmy3 hX_sum hY_sum hXY_pq hX_eq hY_eq
              hA_sp2 hB_sp2 hA_pos hB_pos hcard1 hlo hhi hne_tie ?_
            intro d2 w2 v2 hw2 hv2 hne2 hsumB hsumC
            refine edgeAt_of_r_scaled (by clear * - hr3; omega) hw2 hv2 hne2 hA2_ne hB2_ne
              (fun a ha => hA_pos a (by rw [← hA_sp2]; exact Multiset.mem_add.mpr (Or.inr ha)))
              (fun b hb => hB_pos b (by rw [← hB_sp2]; exact Multiset.mem_add.mpr (Or.inr hb)))
              hsumB hsumC ?_
            intro g _ _ hgmem
            have hga1 : g ∣ a1 := hgmem a1 (Multiset.mem_add.mpr (Or.inl (by rw [hA2_sing]; exact Multiset.mem_singleton_self _)))
            have h2g_B2 : ∀ b ∈ B2, 2 * g ≤ b := fun b hb => by
              have hgb : g ∣ b := hgmem b (Multiset.mem_add.mpr (Or.inr hb))
              rcases hgb with ⟨k, hk⟩
              have hb2 : 2 ≤ b := hB_ge2 b (by rw [← hB_sp2]; exact Multiset.mem_add.mpr (Or.inr hb))
              have hk0 : k ≠ 0 := fun h => by rw [h, mul_zero] at hk; clear * - hk hb2; omega
              have hk1 : k ≠ 1 := fun h => by
                rw [h, mul_one] at hk
                have ha0_b : a0 ∣ b := hexB b (by rw [← hB_sp2]; exact Multiset.mem_add.mpr (Or.inr hb))
                rw [hk] at ha0_b; exact hndvd (dvd_trans ha0_b hga1)
              have := Nat.mul_le_mul_left g (by clear * - hk0 hk1; omega : 2 ≤ k); clear * - this hk; omega
            have hg_a1 : g ≤ a1 := Nat.le_of_dvd (by have := hA_ge2 a1 ha1_A; clear * - this; omega) hga1
            have hB2_sum_ge : 2 * g * B2.card ≤ B2.sum := multiset_sum_ge_mul_card_comm h2g_B2
            rw [hA2_sing, Multiset.card_singleton, Multiset.sum_singleton]
            have hsub : (2 * (1 + B2.card) - 1) * g = g + 2 * g * B2.card := by
              have h1 : 2 * (1 + B2.card) - 1 = 1 + 2 * B2.card := by omega
              rw [h1]; ring
            rw [hsub]; clear * - hg_a1 hB2_sum_ge; omega
        · exact hdone

/-- Stratum 2 `r = 3` jump family J1: `A = 1^a`, `B_sc = bg^b` with `2 ≤ bg`.
    Closed via `star_x0`, `star_y0`, `c2k_leaf_free_prefix_both_stars`, and `glue_c2k_stars_z_1mt`. -/

private lemma proof_H1 :
    root_H1 := by
  intro d p q s mx my r X Y A B_sc hd_eq hp4 hpq hr3 hr_odd hmx3 hmy3
    hX_sum hY_sum hXY_pq hX_eq hY_eq hA_card hB_card hA_ge2 hB_ge2 hA_le hB_le hAB_gcd
  exact h3_s2_n0 hd_eq hp4 hpq hr3 hr_odd hmx3 hmy3 hX_sum hY_sum hXY_pq hX_eq hY_eq
    hA_card hB_card hA_ge2 hB_ge2 hA_le hB_le hAB_gcd

private lemma root_main :
    root_H1 → root_H2 → root_H3 →
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H4 := by
  intro h1 h2 h3 d p q s w v B C hp4 hpq hd_eq hB_sum hC_sum hB4 hC4 hBC_pq
    hB2 hC2 hwB hB_le hvC hC_le hv4 hvw hc2_1 hr3 hr_odd
  have h2_mem : 2 ∈ B.erase w + C.erase v := Multiset.count_pos.mp (by omega)
  rcases Multiset.mem_add.mp h2_mem with h2B | h2C
  · exact norm_reduce h1 h2 h3 hd_eq hp4 hpq hB_sum hC_sum hB4 hC4 hBC_pq
      hB2 hC2 hwB hB_le hvC hC_le (by omega) (by omega) h2B hr3 hr_odd
  · exact realizable_swap_bc (norm_reduce h1 h2 h3 hd_eq hp4 hpq hC_sum hB_sum hC4 hB4
      (by rw [add_comm]; exact hBC_pq) hC2 hB2 hvC hC_le hwB hB_le (by omega) (by omega) h2C
      (by rw [add_comm]; exact hr3) (by rw [add_comm]; exact hr_odd))

private lemma solution_impl : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H4 :=
  root_main proof_H1 proof_H2 proof_H3

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4

theorem OMA.solution : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H4 :=
  OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4.solution_impl
