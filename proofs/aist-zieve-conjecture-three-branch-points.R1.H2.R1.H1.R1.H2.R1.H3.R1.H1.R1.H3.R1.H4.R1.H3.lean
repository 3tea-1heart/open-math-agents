import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1

-- Direct proof of H4.R1.H3 (Konig Structures I-A, I-B, II-A, II-B: all 8 leaves combined)
-- Credit: @pokemonlover1234
--
-- Combines I-A, I-B1, I-B2, II-A, II-B1 (Lok, Lfail B>=5, Lfail B=4), and II-B2 into a single proof of H4.R1.H3.

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points
open Multiset (add_cons card_add card_cons card_eq_one card_eq_zero card_erase_of_mem card_le_card card_nsmul_le_sum card_pos card_replicate card_singleton card_zero cons_add cons_erase cons_le_cons cons_ne_zero cons_swap count_add count_eq_zero count_le_of_le count_pos count_replicate eq_of_le_of_card_le eq_replicate eq_zero_of_forall_notMem erase_add_left_pos erase_add_right_pos erase_cons_head erase_le erase_le_erase exists_mem_of_ne_zero gcd_dvd induction_on le_add_left le_add_right le_iff_count le_sum_of_mem length_sort map_cons mem_add mem_coe mem_cons mem_cons_of_mem mem_cons_self mem_erase_of_ne mem_map mem_of_le mem_of_mem_erase mem_replicate mem_singleton mem_singleton_self mem_sort ofList pair_comm pairwise_sort replicate_add replicate_succ single_le_sum singleton_add singleton_le sort_eq sum_add sum_coe sum_cons sum_replicate sum_singleton sum_zero)
open List (ext_getElem getElem_mem ofFn take_append_drop)
open Finset (add_sum_erase card_bij card_product card_univ disjoint_left mem_erase mem_filter mem_image mem_union mem_univ sum_congr)
open Subgroup (closure_induction closure_le subset_closure zpow_mem)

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

private lemma bipartite_2matching_or_cover {A B : Multiset ℕ} (R : ℕ → ℕ → Prop) :
    (∃ a1 a2 c1 c2 : ℕ, ∃ A_rem B_rem : Multiset ℕ,
      A = a1 ::ₘ a2 ::ₘ A_rem ∧ B = c1 ::ₘ c2 ::ₘ B_rem ∧ R a1 c1 ∧ R a2 c2) ∨
    (∃ a0 : ℕ, ∃ A_rem : Multiset ℕ, A = a0 ::ₘ A_rem ∧ ∀ a ∈ A_rem, ∀ c ∈ B, ¬ R a c) ∨
    (∃ c0 : ℕ, ∃ B_rem : Multiset ℕ, B = c0 ::ₘ B_rem ∧ ∀ a ∈ A, ∀ c ∈ B_rem, ¬ R a c) ∨
    (∀ a ∈ A, ∀ c ∈ B, ¬ R a c) := by
  by_cases hnone : ∀ a ∈ A, ∀ c ∈ B, ¬ R a c
  · exact Or.inr (Or.inr (Or.inr hnone))
  push Not at hnone
  rcases hnone with ⟨a1, ha1, c1, hc1, hR1⟩
  by_cases h2 : ∃ a2 ∈ A.erase a1, ∃ c2 ∈ B.erase c1, R a2 c2
  · rcases h2 with ⟨a2, ha2, c2, hc2, hR2⟩
    refine Or.inl ⟨a1, a2, c1, c2, (A.erase a1).erase a2, (B.erase c1).erase c2, ?_, ?_, hR1, hR2⟩
    · rw [Multiset.cons_erase ha2, Multiset.cons_erase ha1]
    · rw [Multiset.cons_erase hc2, Multiset.cons_erase hc1]
  push Not at h2
  by_cases hc2_ex : ∃ c2 ∈ B.erase c1, R a1 c2
  · by_cases ha2_ex : ∃ a2 ∈ A.erase a1, R a2 c1
    · rcases hc2_ex with ⟨c2, hc2, hR12⟩
      rcases ha2_ex with ⟨a2, ha2, hR21⟩
      refine Or.inl ⟨a1, a2, c2, c1, (A.erase a1).erase a2, (B.erase c1).erase c2, ?_, ?_, hR12, hR21⟩
      · rw [Multiset.cons_erase ha2, Multiset.cons_erase ha1]
      · rw [Multiset.cons_swap, Multiset.cons_erase hc2, Multiset.cons_erase hc1]
    · push Not at ha2_ex
      refine Or.inr (Or.inl ⟨a1, A.erase a1, (Multiset.cons_erase ha1).symm, fun a ha c hc => ?_⟩)
      have hB_eq : B = c1 ::ₘ B.erase c1 := (Multiset.cons_erase hc1).symm
      rw [hB_eq] at hc; rcases Multiset.mem_cons.mp hc with rfl | hc'
      · exact ha2_ex a ha
      · exact h2 a ha c hc'
  · push Not at hc2_ex
    refine Or.inr (Or.inr (Or.inl ⟨c1, B.erase c1, (Multiset.cons_erase hc1).symm, fun a ha c hc => ?_⟩))
    have hA_eq : A = a1 ::ₘ A.erase a1 := (Multiset.cons_erase ha1).symm
    rw [hA_eq] at ha; rcases Multiset.mem_cons.mp ha with rfl | ha'
    · exact hc2_ex c hc
    · exact h2 a ha' c hc

private lemma multiset_pair_tail_eq {a b c : ℕ} (h : a ::ₘ b ::ₘ 0 = a ::ₘ c ::ₘ 0) : b = c := by
  have h1 := congrArg (fun s => s.erase a) h
  simp only [Multiset.erase_cons_head] at h1
  have hm : b ∈ c ::ₘ 0 := by rw [← h1]; exact Multiset.mem_cons_self _ _
  exact Multiset.mem_singleton.mp hm

private lemma multiset_split_pair_of_le_add {u v : ℕ} {X Y : Multiset ℕ}
    (h : u ::ₘ v ::ₘ 0 ≤ X + Y) :
    ∃ pX pY Xr Yr : Multiset ℕ,
      X = pX + Xr ∧ Y = pY + Yr ∧ pX + pY = u ::ₘ v ::ₘ 0 := by
  have hu : u ∈ X + Y := Multiset.mem_of_le h (Multiset.mem_cons_self _ _)
  rcases Multiset.mem_add.mp hu with huX | huY
  · have hv : v ∈ X.erase u + Y := by
      have h1 : v ::ₘ 0 ≤ (X + Y).erase u := by
        rw [← Multiset.erase_cons_head u (v ::ₘ 0)]; exact Multiset.erase_le_erase u h
      rw [Multiset.erase_add_left_pos Y huX] at h1
      exact Multiset.mem_of_le h1 (Multiset.mem_cons_self _ _)
    rcases Multiset.mem_add.mp hv with hvX | hvY
    · refine ⟨u ::ₘ v ::ₘ 0, 0, (X.erase u).erase v, Y, ?_, (zero_add Y).symm, add_zero _⟩
      rw [Multiset.cons_add, Multiset.cons_add, zero_add, Multiset.cons_erase hvX, Multiset.cons_erase huX]
    · refine ⟨u ::ₘ 0, v ::ₘ 0, X.erase u, Y.erase v, ?_, ?_, ?_⟩
      · rw [Multiset.cons_add, zero_add, Multiset.cons_erase huX]
      · rw [Multiset.cons_add, zero_add, Multiset.cons_erase hvY]
      · simp only [Multiset.cons_add, zero_add]
  · have hv : v ∈ X + Y.erase u := by
      have h1 : v ::ₘ 0 ≤ (X + Y).erase u := by
        rw [← Multiset.erase_cons_head u (v ::ₘ 0)]; exact Multiset.erase_le_erase u h
      rw [Multiset.erase_add_right_pos X huY] at h1
      exact Multiset.mem_of_le h1 (Multiset.mem_cons_self _ _)
    rcases Multiset.mem_add.mp hv with hvX | hvY
    · refine ⟨v ::ₘ 0, u ::ₘ 0, X.erase v, Y.erase u, ?_, ?_, ?_⟩
      · rw [Multiset.cons_add, zero_add, Multiset.cons_erase hvX]
      · rw [Multiset.cons_add, zero_add, Multiset.cons_erase huY]
      · simp only [Multiset.cons_add, zero_add, Multiset.cons_swap]
    · refine ⟨0, u ::ₘ v ::ₘ 0, X, (Y.erase u).erase v, (zero_add X).symm, ?_, zero_add _⟩
      rw [Multiset.cons_add, Multiset.cons_add, zero_add, Multiset.cons_erase hvY, Multiset.cons_erase huY]

private def root_H1 : Prop :=
  ∀ (d p q s w v a b c d_el h1 h2 a0 : ℕ) (B C : Multiset ℕ),
    4 ≤ v → v ≤ w → 4 ≤ p → p ≤ q → p + q + s = d →
    B.sum = d → C.sum = d → C.gcd = 1 →
    4 ≤ B.card → 4 ≤ C.card → B.card + C.card = p + q →
    (∀ x ∈ B, 3 ≤ x) → (∀ y ∈ C, 3 ≤ y) →
    w ∈ B → (∀ x ∈ B, x ≤ w) → v ∈ C → (∀ y ∈ C, y ≤ v) →
    a ::ₘ b ::ₘ c ::ₘ d_el ::ₘ 0 ≤ B.erase w + C.erase v →
    (∀ g ∈ B.erase w + C.erase v, ¬ (g ∣ a ∧ g ∣ b)) →
    (∀ g ∈ B.erase w + C.erase v, ¬ (g ∣ c ∧ g ∣ d_el)) →
    (∀ g ∈ B.erase w + C.erase v, ¬ (g ∣ h1 ∧ g ∣ h2)) →
    a0 ∈ B.erase w →
    (∀ x ∈ (B.erase w).erase a0, ∀ y ∈ C.erase v, ¬ (∀ g ∈ B.erase w + C.erase v, ¬ (g ∣ x ∧ g ∣ y))) →
    h1 ::ₘ h2 ::ₘ 0 ≤ (B.erase w).erase a0 →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z

private def root_H2 : Prop :=
  ∀ (d p q s w v a b c d_el h1 h2 c0 : ℕ) (B C : Multiset ℕ),
    4 ≤ v → v ≤ w → 4 ≤ p → p ≤ q → p + q + s = d →
    B.sum = d → C.sum = d → C.gcd = 1 →
    4 ≤ B.card → 4 ≤ C.card → B.card + C.card = p + q →
    (∀ x ∈ B, 3 ≤ x) → (∀ y ∈ C, 3 ≤ y) →
    w ∈ B → (∀ x ∈ B, x ≤ w) → v ∈ C → (∀ y ∈ C, y ≤ v) →
    a ::ₘ b ::ₘ c ::ₘ d_el ::ₘ 0 ≤ B.erase w + C.erase v →
    (∀ g ∈ B.erase w + C.erase v, ¬ (g ∣ a ∧ g ∣ b)) →
    (∀ g ∈ B.erase w + C.erase v, ¬ (g ∣ c ∧ g ∣ d_el)) →
    (∀ g ∈ B.erase w + C.erase v, ¬ (g ∣ h1 ∧ g ∣ h2)) →
    c0 ∈ C.erase v →
    (∀ x ∈ B.erase w, ∀ y ∈ (C.erase v).erase c0, ¬ (∀ g ∈ B.erase w + C.erase v, ¬ (g ∣ x ∧ g ∣ y))) →
    h1 ::ₘ h2 ::ₘ 0 ≤ B.erase w →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z

private def root_H3 : Prop :=
  ∀ (d p q s w v a b c d_el h1 h2 c0 : ℕ) (B C : Multiset ℕ),
    4 ≤ v → v < w → 4 ≤ p → p ≤ q → p + q + s = d →
    B.sum = d → C.sum = d → B.gcd = 1 →
    4 ≤ B.card → 4 ≤ C.card → B.card + C.card = p + q →
    (∀ x ∈ B, 3 ≤ x) → (∀ y ∈ C, 3 ≤ y) →
    w ∈ B → (∀ x ∈ B, x ≤ w) → v ∈ C → (∀ y ∈ C, y ≤ v) →
    a ::ₘ b ::ₘ c ::ₘ d_el ::ₘ 0 ≤ B.erase w + C.erase v →
    (∀ g ∈ B.erase w + C.erase v, ¬ (g ∣ a ∧ g ∣ b)) →
    (∀ g ∈ B.erase w + C.erase v, ¬ (g ∣ c ∧ g ∣ d_el)) →
    (∀ g ∈ B.erase w + C.erase v, ¬ (g ∣ h1 ∧ g ∣ h2)) →
    c0 ∈ C.erase v →
    (∀ x ∈ B.erase w, ∀ y ∈ (C.erase v).erase c0, ¬ (∀ g ∈ B.erase w + C.erase v, ¬ (g ∣ x ∧ g ∣ y))) →
    h1 ::ₘ h2 ::ₘ 0 ≤ (C.erase v).erase c0 →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z

private def root_H4 : Prop :=
  ∀ (d p q s w v a b c d_el h1 h2 a0 : ℕ) (B C : Multiset ℕ),
    4 ≤ v → v < w → 4 ≤ p → p ≤ q → p + q + s = d →
    B.sum = d → C.sum = d → B.gcd = 1 →
    4 ≤ B.card → 4 ≤ C.card → B.card + C.card = p + q →
    (∀ x ∈ B, 3 ≤ x) → (∀ y ∈ C, 3 ≤ y) →
    w ∈ B → (∀ x ∈ B, x ≤ w) → v ∈ C → (∀ y ∈ C, y ≤ v) →
    a ::ₘ b ::ₘ c ::ₘ d_el ::ₘ 0 ≤ B.erase w + C.erase v →
    (∀ g ∈ B.erase w + C.erase v, ¬ (g ∣ a ∧ g ∣ b)) →
    (∀ g ∈ B.erase w + C.erase v, ¬ (g ∣ c ∧ g ∣ d_el)) →
    (∀ g ∈ B.erase w + C.erase v, ¬ (g ∣ h1 ∧ g ∣ h2)) →
    a0 ∈ B.erase w →
    (∀ x ∈ (B.erase w).erase a0, ∀ y ∈ C.erase v, ¬ (∀ g ∈ B.erase w + C.erase v, ¬ (g ∣ x ∧ g ∣ y))) →
    h1 ::ₘ h2 ::ₘ 0 ≤ C.erase v →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z

private def NoDivIn (M : Multiset ℕ) (a b : ℕ) : Prop :=
  ∀ g ∈ M, ¬ (g ∣ a ∧ g ∣ b)

private lemma multiset_ne_zero_of_mem {s : Multiset ℕ} {a : ℕ} (h : a ∈ s) : s ≠ 0 :=
  fun h0 => by rw [h0] at h; exact Multiset.notMem_zero a h

private lemma multiset_min_exists {s : Multiset ℕ} (hs : s ≠ 0) :
    ∃ x ∈ s, ∀ y ∈ s, x ≤ y := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a t ih =>
    by_cases ht : t = 0
    · refine ⟨a, Multiset.mem_cons_self _ _, fun y hy => ?_⟩
      rw [ht] at hy; rw [Multiset.mem_singleton.mp hy]
    · rcases ih ht with ⟨m, hm, hmin⟩
      by_cases ham : a ≤ m
      · refine ⟨a, Multiset.mem_cons_self _ _, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hy'; exact le_rfl; exact le_trans ham (hmin y hy')
      · refine ⟨m, Multiset.mem_cons_of_mem hm, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hy'; omega; exact hmin y hy'

private lemma list_getElem_mono_of_pairwise {L : List ℕ} (hs : L.Pairwise (· ≤ ·))
    {i j : ℕ} (hij : i ≤ j) (hj : j < L.length) :
    L[i]'(lt_of_le_of_lt hij hj) ≤ L[j]'hj := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hs i j (lt_of_lt_of_le hlt (le_of_lt hj)) hj hlt

private lemma div_pair_sum_add_two_le {d1 d2 y : ℕ}
    (hd1 : 3 ≤ d1) (hd2 : 3 ≤ d2) (hy0 : 0 < y)
    (h1y : d1 ∣ y) (h2y : d2 ∣ y) (h12 : ¬ d1 ∣ d2) (h21 : ¬ d2 ∣ d1) :
    d1 + d2 + 2 ≤ y := by
  have haux : ∀ a b : ℕ, 3 ≤ a → a < b → a ∣ y → b ∣ y → ¬ a ∣ b → a + b + 2 ≤ y := by
    intro a b ha hab hay hby hnab
    rcases hby with ⟨q, hq⟩
    have hq2 : 2 ≤ q := by
      by_contra hlt
      have hq01 : q = 0 ∨ q = 1 := by clear * - hlt; omega
      rcases hq01 with rfl | rfl
      · rw [mul_zero] at hq; clear * - hq hy0; omega
      · rw [mul_one] at hq; rw [hq] at hay; exact hnab hay
    by_cases hq3 : 3 ≤ q
    · have : 3 * b ≤ b * q := calc 3 * b ≤ q * b := Nat.mul_le_mul_right b hq3
        _ = b * q := mul_comm q b
      clear * - this hq hab ha; omega
    · have hq_eq : q = 2 := by clear * - hq2 hq3; omega
      rw [hq_eq] at hq
      rcases hay with ⟨r, hr⟩
      have hr3 : 3 ≤ r := by
        by_contra hlt
        have hr012 : r = 0 ∨ r = 1 ∨ r = 2 := by clear * - hlt; omega
        rcases hr012 with rfl | rfl | rfl
        · rw [mul_zero] at hr; clear * - hr hy0; omega
        · rw [mul_one] at hr; clear * - hr hq hab; omega
        · rw [hq] at hr; clear * - hr hab; omega
      have h3a : 3 * a ≤ a * r := calc 3 * a ≤ r * a := Nat.mul_le_mul_right a hr3
        _ = a * r := mul_comm r a
      have h3a_2b : 3 * a ≤ 2 * b := by clear * - h3a hr hq; omega
      by_cases ha4 : 4 ≤ a
      · clear * - h3a_2b hq ha4; omega
      · have ha3 : a = 3 := by clear * - ha ha4; omega
        rw [ha3] at hnab hr
        have h3_dvd_2b : 3 ∣ 2 * b := ⟨r, by rw [mul_comm 2 b, ← hq]; exact hr⟩
        have h3_dvd_b : 3 ∣ b := (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 3 2)) h3_dvd_2b
        exact absurd h3_dvd_b hnab
  by_cases hlt : d1 < d2
  · exact haux d1 d2 hd1 hlt h1y h2y h12
  · have hne : d1 ≠ d2 := fun h => h12 (h ▸ dvd_refl d1)
    have h2 : d2 + d1 + 2 ≤ y := haux d2 d1 hd2 (by clear * - hlt hne; omega) h2y h1y h21
    clear * - h2; omega

private lemma multiset_exists_min_dvd {M : Multiset ℕ} {g : ℕ}
    (hM3 : ∀ x ∈ M, 3 ≤ x) (hg : g ∈ M) :
    ∃ d ∈ M, d ∣ g ∧ ∀ t ∈ M, t ∣ d → t = d := by
  set S := M.filter (fun t => t ∣ g)
  have hS_ne : S ≠ 0 := multiset_ne_zero_of_mem (Multiset.mem_filter.mpr ⟨hg, dvd_refl g⟩)
  rcases multiset_min_exists hS_ne with ⟨d, hd_S, hd_min⟩
  rcases Multiset.mem_filter.mp hd_S with ⟨hd_M, hd_g⟩
  refine ⟨d, hd_M, hd_g, fun t ht htd => ?_⟩
  have htg : t ∣ g := dvd_trans htd hd_g
  have hle1 : d ≤ t := hd_min t (Multiset.mem_filter.mpr ⟨ht, htg⟩)
  have hle2 : t ≤ d := Nat.le_of_dvd (by have := hM3 d hd_M; clear * - this; omega) htd
  clear * - hle1 hle2; omega

private lemma nodiv_of_min_elem {M : Multiset ℕ} {d u : ℕ}
    (hd_min : ∀ t ∈ M, t ∣ d → t = d) (hnd : ¬ d ∣ u) :
    NoDivIn M d u := fun t ht ⟨htd, htu⟩ => by
  have heq := hd_min t ht htd
  rw [heq] at htu; exact hnd htu

/-- Helper: given `M` (`∀ x ∈ M, 3 ≤ x`) with two disjoint `NoDivIn M` pairs `(a, b), (c, d)`,
    an element `y_min ∈ M`, and a `NoDivIn M` pair `(h1, h2)` that both share divisors in `M`
    with `y_min`, extracts disjoint `e1 ::ₘ e2 ::ₘ u2 ::ₘ v2 ::ₘ 0 ≤ M` where `e1, e2` have no
    proper divisors in `M`, `e1 ≠ e2`, `e1 ∣ y_min`, `e2 ∣ y_min`, `e1 + e2 + 2 ≤ y_min`,
    `NoDivIn M e1 e2`, `NoDivIn M u2 v2`, AND `e1, e2 ≤ max h1 h2` (in fact either both
    divide `h1`/`h2` or one divides a witness `u ∈ M` not div by `d1`/`d2`). -/

private lemma nc_extract_min_pair_and_second {M : Multiset ℕ} {a b c d h1 h2 y_min : ℕ}
    (hM3 : ∀ x ∈ M, 3 ≤ x)
    (h2nd : a ::ₘ b ::ₘ c ::ₘ d ::ₘ 0 ≤ M) (hnd_ab : NoDivIn M a b) (hnd_cd : NoDivIn M c d)
    (hy_mem : y_min ∈ M)
    (hnd_h : NoDivIn M h1 h2)
    (hsh1 : ¬ NoDivIn M h1 y_min) (hsh2 : ¬ NoDivIn M h2 y_min) :
    ∃ e1 e2 u2 v2 : ℕ,
      e1 ::ₘ e2 ::ₘ u2 ::ₘ v2 ::ₘ 0 ≤ M ∧
      NoDivIn M e1 e2 ∧ NoDivIn M u2 v2 ∧
      e1 ≠ e2 ∧ e1 ∣ y_min ∧ e2 ∣ y_min ∧ e1 + e2 + 2 ≤ y_min ∧
      (∀ t ∈ M, t ∣ e1 → t = e1) ∧ (∀ t ∈ M, t ∣ e2 → t = e2) ∧
      ((e1 ∣ h1 ∧ e2 ∣ h2) ∨
        ((e1 ∣ h1 ∧ u2 ∣ h2 ∨ e1 ∣ h2 ∧ u2 ∣ h1) ∧ e2 ∣ v2 ∧ (∀ t ∈ M, t ∣ u2 → t = u2))) := by
  have hy3 : 3 ≤ y_min := hM3 y_min hy_mem
  have hex1 : ∃ g1 ∈ M, g1 ∣ h1 ∧ g1 ∣ y_min := by
    by_contra h; push Not at h; exact hsh1 (fun g hg ⟨h1g, h2g⟩ => h g hg h1g h2g)
  have hex2 : ∃ g2 ∈ M, g2 ∣ h2 ∧ g2 ∣ y_min := by
    by_contra h; push Not at h; exact hsh2 (fun g hg ⟨h1g, h2g⟩ => h g hg h1g h2g)
  rcases hex1 with ⟨g1, hg1_M, hg1_h1, hg1_y⟩
  rcases hex2 with ⟨g2, hg2_M, hg2_h2, hg2_y⟩
  rcases multiset_exists_min_dvd hM3 hg1_M with ⟨d1, hd1_M, hd1_g1, hd1_min⟩
  rcases multiset_exists_min_dvd hM3 hg2_M with ⟨d2, hd2_M, hd2_g2, hd2_min⟩
  have hd1_h1 : d1 ∣ h1 := dvd_trans hd1_g1 hg1_h1
  have hd1_y : d1 ∣ y_min := dvd_trans hd1_g1 hg1_y
  have hd2_h2 : d2 ∣ h2 := dvd_trans hd2_g2 hg2_h2
  have hd2_y : d2 ∣ y_min := dvd_trans hd2_g2 hg2_y
  have hd1_3 : 3 ≤ d1 := hM3 d1 hd1_M
  have hd2_3 : 3 ≤ d2 := hM3 d2 hd2_M
  have hnd_12 : ¬ d1 ∣ d2 := fun hd => hnd_h d1 hd1_M ⟨hd1_h1, dvd_trans hd hd2_h2⟩
  have hnd_21 : ¬ d2 ∣ d1 := fun hd => hnd_h d2 hd2_M ⟨dvd_trans hd hd1_h1, hd2_h2⟩
  have hd12_ne : d1 ≠ d2 := fun h => hnd_12 (h ▸ dvd_refl d1)
  have hsum12 : d1 + d2 + 2 ≤ y_min := div_pair_sum_add_two_le hd1_3 hd2_3 (by clear * - hy3; omega) hd1_y hd2_y hnd_12 hnd_21
  have hnd_d12 : NoDivIn M d1 d2 := nodiv_of_min_elem hd1_min hnd_12
  have hd2_er1 : d2 ∈ M.erase d1 := (Multiset.mem_erase_of_ne (Ne.symm hd12_ne)).mpr hd2_M
  set M' := (M.erase d1).erase d2
  have hM_eq : M = d1 ::ₘ d2 ::ₘ M' := by rw [Multiset.cons_erase hd2_er1, Multiset.cons_erase hd1_M]
  by_cases hM'_nd : ∃ u2 v2 : ℕ, u2 ::ₘ v2 ::ₘ 0 ≤ M' ∧ NoDivIn M u2 v2
  · rcases hM'_nd with ⟨u2, v2, huv_le, hnd_uv⟩
    refine ⟨d1, d2, u2, v2, ?_, hnd_d12, hnd_uv, hd12_ne, hd1_y, hd2_y, hsum12, hd1_min, hd2_min, Or.inl ⟨hd1_h1, hd2_h2⟩⟩
    rw [hM_eq]; exact Multiset.cons_le_cons d1 (Multiset.cons_le_cons d2 huv_le)
  · push Not at hM'_nd
    -- M' has NO NoDivIn M pair! First show S1 = {u ∈ M' | ¬ d1 ∣ u} ≠ 0 and S2 = {v ∈ M' | ¬ d2 ∣ v} ≠ 0.
    have h4_not_in_all_dvd : ∀ (q0 x0 : ℕ), q0 ∈ M → (∀ z ∈ M.erase x0, q0 ∣ z) → False := by
      intro q0 x0 hq0 hall
      have hcount_le : (a ::ₘ b ::ₘ c ::ₘ d ::ₘ 0).count x0 ≤ M.count x0 := Multiset.count_le_of_le x0 h2nd
      -- Either {a, b} ≤ M.erase x0 or {c, d} ≤ M.erase x0!
      have hsub : (a ::ₘ b ::ₘ 0 ≤ M.erase x0) ∨ (c ::ₘ d ::ₘ 0 ≤ M.erase x0) := by
        by_cases hx_ab : x0 ∈ a ::ₘ b ::ₘ 0
        · right
          rw [Multiset.le_iff_count]; intro z
          have hle := Multiset.count_le_of_le z h2nd
          by_cases hzx : z = x0
          · subst hzx; rw [Multiset.count_erase_self]
            have h1 : 1 ≤ (a ::ₘ b ::ₘ 0).count z := Multiset.count_pos.mpr hx_ab
            have h2 : (a ::ₘ b ::ₘ c ::ₘ d ::ₘ 0).count z = (a ::ₘ b ::ₘ 0).count z + (c ::ₘ d ::ₘ 0).count z := by
              rw [show a ::ₘ b ::ₘ c ::ₘ d ::ₘ 0 = (a ::ₘ b ::ₘ 0) + (c ::ₘ d ::ₘ 0) by simp only [← Multiset.singleton_add]; abel, Multiset.count_add]
            clear * - hle h1 h2; omega
          · rw [Multiset.count_erase_of_ne hzx]
            have h2 : (a ::ₘ b ::ₘ c ::ₘ d ::ₘ 0).count z = (a ::ₘ b ::ₘ 0).count z + (c ::ₘ d ::ₘ 0).count z := by
              rw [show a ::ₘ b ::ₘ c ::ₘ d ::ₘ 0 = (a ::ₘ b ::ₘ 0) + (c ::ₘ d ::ₘ 0) by simp only [← Multiset.singleton_add]; abel, Multiset.count_add]
            clear * - hle h2; omega
        · left
          rw [Multiset.le_iff_count]; intro z
          have hle := Multiset.count_le_of_le z h2nd
          by_cases hzx : z = x0
          · subst hzx; rw [Multiset.count_eq_zero.mpr hx_ab]; exact Nat.zero_le _
          · rw [Multiset.count_erase_of_ne hzx]
            have h2 : (a ::ₘ b ::ₘ c ::ₘ d ::ₘ 0).count z = (a ::ₘ b ::ₘ 0).count z + (c ::ₘ d ::ₘ 0).count z := by
              rw [show a ::ₘ b ::ₘ c ::ₘ d ::ₘ 0 = (a ::ₘ b ::ₘ 0) + (c ::ₘ d ::ₘ 0) by simp only [← Multiset.singleton_add]; abel, Multiset.count_add]
            clear * - hle h2; omega
      rcases hsub with hab | hcd
      · exact hnd_ab q0 hq0 ⟨hall a (Multiset.mem_of_le hab (Multiset.mem_cons_self _ _)),
          hall b (Multiset.mem_of_le hab (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))⟩
      · exact hnd_cd q0 hq0 ⟨hall c (Multiset.mem_of_le hcd (Multiset.mem_cons_self _ _)),
          hall d (Multiset.mem_of_le hcd (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))⟩
    have hex_S1 : ∃ u ∈ M', ¬ d1 ∣ u := by
      by_contra h; push Not at h
      refine h4_not_in_all_dvd d1 d2 hd1_M (fun z hz => ?_)
      have hM_er2 : M.erase d2 = d1 ::ₘ M' := by rw [hM_eq, Multiset.cons_swap, Multiset.erase_cons_head]
      rw [hM_er2] at hz; rcases Multiset.mem_cons.mp hz with rfl | hz; exact dvd_refl _; exact h z hz
    have hex_S2 : ∃ v ∈ M', ¬ d2 ∣ v := by
      by_contra h; push Not at h
      refine h4_not_in_all_dvd d2 d1 hd2_M (fun z hz => ?_)
      have hM_er1 : M.erase d1 = d2 ::ₘ M' := by rw [hM_eq, Multiset.erase_cons_head]
      rw [hM_er1] at hz; rcases Multiset.mem_cons.mp hz with rfl | hz; exact dvd_refl _; exact h z hz
    -- Show ∃ u v, u ::ₘ v ::ₘ 0 ≤ M' ∧ ¬ d1 ∣ u ∧ ¬ d2 ∣ v!
    have hex_uv : ∃ u v : ℕ, u ::ₘ v ::ₘ 0 ≤ M' ∧ ¬ d1 ∣ u ∧ ¬ d2 ∣ v := by
      rcases hex_S1 with ⟨u0, hu0_M', hu0_nd1⟩
      by_cases hv_ex : ∃ v ∈ M'.erase u0, ¬ d2 ∣ v
      · rcases hv_ex with ⟨v0, hv0_er, hv0_nd2⟩
        exact ⟨u0, v0, by rw [← Multiset.cons_erase hu0_M']; exact Multiset.cons_le_cons u0 (Multiset.singleton_le.mpr hv0_er), hu0_nd1, hv0_nd2⟩
      · push Not at hv_ex
        -- Every z ∈ M'.erase u0 has d2 ∣ z! Since hex_S2, we must have ¬ d2 ∣ u0.
        have hu0_nd2 : ¬ d2 ∣ u0 := by
          rcases hex_S2 with ⟨v1, hv1_M', hv1_nd2⟩
          by_cases hvu : v1 = u0
          · rwa [← hvu]
          · exact absurd (hv_ex v1 ((Multiset.mem_erase_of_ne hvu).mpr hv1_M')) hv1_nd2
        by_cases hu_ex : ∃ u ∈ M'.erase u0, ¬ d1 ∣ u
        · rcases hu_ex with ⟨u1, hu1_er, hu1_nd1⟩
          refine ⟨u1, u0, ?_, hu1_nd1, hu0_nd2⟩
          rw [← Multiset.cons_erase hu0_M', Multiset.cons_swap]
          exact Multiset.cons_le_cons u0 (Multiset.singleton_le.mpr hu1_er)
        · -- Every z ∈ M'.erase u0 has d1 ∣ z ∧ d2 ∣ z, AND M' has no NoDivIn M pair -> NO elem of M'.erase u0 can be in a NoDivIn M pair!
          push Not at hu_ex
          exfalso
          have hno_in_rem : ∀ z ∈ M'.erase u0, ∀ w ∈ M, z ::ₘ w ::ₘ 0 ≤ M → ¬ NoDivIn M z w := by
            intro z hz w _ hzw hnd_zw
            have hM_u0 : M = d1 ::ₘ d2 ::ₘ u0 ::ₘ M'.erase u0 := by rw [hM_eq, Multiset.cons_erase hu0_M']
            have hw_in : w ∈ (M.erase z) := by
              rw [Multiset.le_iff_count] at hzw
              have hcz := hzw w
              rw [← Multiset.count_pos]
              by_cases hwz : w = z
              · subst hwz; rw [Multiset.count_erase_self]
                have : (w ::ₘ w ::ₘ 0).count w = 2 := by simp
                rw [this] at hcz; clear * - hcz; omega
              · rw [Multiset.count_erase_of_ne hwz]
                have : (z ::ₘ w ::ₘ 0).count w = 1 := by simp [hwz]
                rw [this] at hcz; clear * - hcz; omega
            have hMerz : M.erase z = d1 ::ₘ d2 ::ₘ u0 ::ₘ (M'.erase u0).erase z := by
              conv_lhs => rw [hM_u0, ← Multiset.cons_erase hz]
              have : d1 ::ₘ d2 ::ₘ u0 ::ₘ z ::ₘ (M'.erase u0).erase z = z ::ₘ d1 ::ₘ d2 ::ₘ u0 ::ₘ (M'.erase u0).erase z := by
                simp only [← Multiset.singleton_add]; abel
              rw [this, Multiset.erase_cons_head]
            rw [hMerz] at hw_in
            rcases Multiset.mem_cons.mp hw_in with hw1 | hw_in
            · exact hnd_zw d1 hd1_M ⟨hu_ex z hz, hw1 ▸ dvd_refl _⟩
            · rcases Multiset.mem_cons.mp hw_in with hw2 | hw_in
              · exact hnd_zw d2 hd2_M ⟨hv_ex z hz, hw2 ▸ dvd_refl _⟩
              · rcases Multiset.mem_cons.mp hw_in with hw3 | hw_in
                · exact hM'_nd z u0 (by rw [← Multiset.cons_erase hu0_M', Multiset.cons_swap]; exact Multiset.cons_le_cons u0 (Multiset.singleton_le.mpr hz)) (hw3 ▸ hnd_zw)
                · exact hnd_zw d1 hd1_M ⟨hu_ex z hz, hu_ex w (Multiset.mem_of_mem_erase hw_in)⟩
          -- Therefore a ::ₘ b ::ₘ c ::ₘ d ::ₘ 0 ≤ d1 ::ₘ d2 ::ₘ u0 ::ₘ 0 (card 4 ≤ 3, contradiction)!
          have hM_u0 : M = (d1 ::ₘ d2 ::ₘ u0 ::ₘ 0) + M'.erase u0 := by
            conv_lhs => rw [hM_eq, ← Multiset.cons_erase hu0_M']
            simp only [← Multiset.singleton_add]; abel
          have hle3 : a ::ₘ b ::ₘ c ::ₘ d ::ₘ 0 ≤ d1 ::ₘ d2 ::ₘ u0 ::ₘ 0 := by
            rw [Multiset.le_iff_count]; intro z
            by_cases hz : z ∈ M'.erase u0
            · by_cases hza : z = a
              · exfalso; exact hno_in_rem a (hza ▸ hz) b (Multiset.mem_of_le h2nd (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
                  (le_trans (Multiset.cons_le_cons a (Multiset.cons_le_cons b (Multiset.zero_le _))) h2nd) hnd_ab
              · by_cases hzb : z = b
                · exfalso; exact hno_in_rem b (hzb ▸ hz) a (Multiset.mem_of_le h2nd (Multiset.mem_cons_self _ _))
                    (le_trans (by rw [Multiset.cons_swap]; exact Multiset.cons_le_cons a (Multiset.cons_le_cons b (Multiset.zero_le _))) h2nd)
                    (fun g hg ⟨h1, h2⟩ => hnd_ab g hg ⟨h2, h1⟩)
                · by_cases hzc : z = c
                  · exfalso; exact hno_in_rem c (hzc ▸ hz) d (Multiset.mem_of_le h2nd (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))))
                      (le_trans (by
                        have : c ::ₘ d ::ₘ 0 ≤ a ::ₘ b ::ₘ c ::ₘ d ::ₘ 0 := by
                          rw [show a ::ₘ b ::ₘ c ::ₘ d ::ₘ 0 = (a ::ₘ b ::ₘ 0) + (c ::ₘ d ::ₘ 0) by simp only [← Multiset.singleton_add]; abel]
                          exact Multiset.le_add_left _ _
                        exact this) h2nd) hnd_cd
                  · by_cases hzd : z = d
                    · exfalso; exact hno_in_rem d (hzd ▸ hz) c (Multiset.mem_of_le h2nd (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))))
                        (le_trans (by
                          have : d ::ₘ c ::ₘ 0 ≤ a ::ₘ b ::ₘ c ::ₘ d ::ₘ 0 := by
                            rw [show a ::ₘ b ::ₘ c ::ₘ d ::ₘ 0 = (a ::ₘ b ::ₘ 0) + (d ::ₘ c ::ₘ 0) by simp only [← Multiset.singleton_add]; abel]
                            exact Multiset.le_add_left _ _
                          exact this) h2nd) (fun g hg ⟨h1, h2⟩ => hnd_cd g hg ⟨h2, h1⟩)
                    · have h0 : (a ::ₘ b ::ₘ c ::ₘ d ::ₘ 0).count z = 0 := by
                        simp [hza, hzb, hzc, hzd]
                      rw [h0]; exact Nat.zero_le _
            · have hcz := Multiset.count_le_of_le z h2nd
              rw [hM_u0, Multiset.count_add, Multiset.count_eq_zero.mpr hz, add_zero] at hcz; exact hcz
          have := Multiset.card_le_card hle3; simp at this
    rcases hex_uv with ⟨u, v, huv_le, hu_nd1, hv_nd2⟩
    have hnot_uv : ¬ NoDivIn M u v := hM'_nd u v huv_le
    have hex_g : ∃ g ∈ M, g ∣ u ∧ g ∣ v := by
      by_contra h; push Not at h; exact hnot_uv (fun g hg ⟨hgu, hgv⟩ => h g hg hgu hgv)
    rcases hex_g with ⟨g, hg_M, hgu, hgv⟩
    rcases multiset_exists_min_dvd hM3 hg_M with ⟨e, he_M, he_g, he_min⟩
    have he_u : e ∣ u := dvd_trans he_g hgu
    have he_v : e ∣ v := dvd_trans he_g hgv
    have he_3 : 3 ≤ e := hM3 e he_M
    have he_ne1 : e ≠ d1 := fun h => hu_nd1 (h ▸ he_u)
    have he_ne2 : e ≠ d2 := fun h => hv_nd2 (h ▸ he_v)
    have he_M' : e ∈ M' := (Multiset.mem_erase_of_ne he_ne2).mpr ((Multiset.mem_erase_of_ne he_ne1).mpr he_M)
    have hy_ne1 : y_min ≠ d1 := by clear * - hsum12 hd2_3; omega
    have hy_ne2 : y_min ≠ d2 := by clear * - hsum12 hd1_3; omega
    have hy_M' : y_min ∈ M' := (Multiset.mem_erase_of_ne hy_ne2).mpr ((Multiset.mem_erase_of_ne hy_ne1).mpr hy_mem)
    have he_nd_1 : ¬ d1 ∣ e := fun h => hu_nd1 (dvd_trans h he_u)
    have he_nd_2 : ¬ d2 ∣ e := fun h => hv_nd2 (dvd_trans h he_v)
    have he_ne_y : e ≠ y_min := fun h => he_nd_1 (h ▸ hd1_y)
    have hey_le : e ::ₘ y_min ::ₘ 0 ≤ M' := by
      rw [← Multiset.cons_erase he_M']
      exact Multiset.cons_le_cons e (Multiset.singleton_le.mpr ((Multiset.mem_erase_of_ne (Ne.symm he_ne_y)).mpr hy_M'))
    have he_y : e ∣ y_min := by
      by_contra hnd; exact hM'_nd e y_min hey_le (nodiv_of_min_elem he_min hnd)
    have hnd_e1 : ¬ e ∣ d1 := fun h => he_ne1 (hd1_min e he_M h)
    have hnd_e2 : ¬ e ∣ d2 := fun h => he_ne2 (hd2_min e he_M h)
    have hsum_1e : d1 + e + 2 ≤ y_min := div_pair_sum_add_two_le hd1_3 he_3 (by clear * - hy3; omega) hd1_y he_y he_nd_1 hnd_e1
    have hsum_2e : d2 + e + 2 ≤ y_min := div_pair_sum_add_two_le hd2_3 he_3 (by clear * - hy3; omega) hd2_y he_y he_nd_2 hnd_e2
    by_cases hue : u = e
    · subst hue
      refine ⟨d1, u, d2, v, ?_, nodiv_of_min_elem hd1_min he_nd_1, nodiv_of_min_elem hd2_min hv_nd2,
        Ne.symm he_ne1, hd1_y, he_y, hsum_1e, hd1_min, he_min, Or.inr ⟨Or.inl ⟨hd1_h1, hd2_h2⟩, he_v, hd2_min⟩⟩
      rw [hM_eq]
      have : d1 ::ₘ u ::ₘ d2 ::ₘ v ::ₘ 0 = d1 ::ₘ d2 ::ₘ u ::ₘ v ::ₘ 0 := by simp only [← Multiset.singleton_add]; abel
      rw [this]; exact Multiset.cons_le_cons d1 (Multiset.cons_le_cons d2 huv_le)
    · have hu_er : u ∈ M'.erase e := (Multiset.mem_erase_of_ne hue).mpr (Multiset.mem_of_le huv_le (Multiset.mem_cons_self _ _))
      have heu_le : e ::ₘ u ::ₘ 0 ≤ M' := by
        rw [← Multiset.cons_erase he_M']; exact Multiset.cons_le_cons e (Multiset.singleton_le.mpr hu_er)
      refine ⟨d2, e, d1, u, ?_, nodiv_of_min_elem hd2_min he_nd_2, nodiv_of_min_elem hd1_min hu_nd1,
        Ne.symm he_ne2, hd2_y, he_y, hsum_2e, hd2_min, he_min, Or.inr ⟨Or.inr ⟨hd2_h2, hd1_h1⟩, he_u, hd1_min⟩⟩
      rw [hM_eq]
      have : d2 ::ₘ e ::ₘ d1 ::ₘ u ::ₘ 0 = d1 ::ₘ d2 ::ₘ e ::ₘ u ::ₘ 0 := by simp only [← Multiset.singleton_add]; abel
      rw [this]; exact Multiset.cons_le_cons d1 (Multiset.cons_le_cons d2 heu_le)

private def sub_H2_H1 : Prop :=
  ∀ (d p q s w v y_min e1 e2 u2 v2 c0 : ℕ) (B C p2B p2C LbM LcM : Multiset ℕ),
    4 ≤ v → v ≤ w → 4 ≤ p → p ≤ q → p + q + s = d →
    B.sum = d → C.sum = d → C.gcd = 1 →
    4 ≤ B.card → 4 ≤ C.card → B.card + C.card = p + q →
    (∀ x ∈ B, 3 ≤ x) → (∀ y ∈ C, 3 ≤ y) →
    w ∈ B → (∀ x ∈ B, x ≤ w) → v ∈ C → (∀ y ∈ C, y ≤ v) →
    c0 ∈ C.erase v →
    (∀ x ∈ B.erase w, ∀ y ∈ (C.erase v).erase c0, ¬ (∀ g ∈ B.erase w + C.erase v, ¬ (g ∣ x ∧ g ∣ y))) →
    y_min ∈ (C.erase v).erase c0 → (∀ y ∈ (C.erase v).erase c0, y_min ≤ y) →
    B.erase w = (e1 ::ₘ e2 ::ₘ 0) + p2B + LbM →
    C.erase v = 0 + p2C + LcM →
    p2B + p2C = u2 ::ₘ v2 ::ₘ 0 →
    (∀ g ∈ B.erase w + C.erase v, ¬ (g ∣ e1 ∧ g ∣ e2)) →
    (∀ g ∈ B.erase w + C.erase v, ¬ (g ∣ u2 ∧ g ∣ v2)) →
    e1 ∣ y_min → e2 ∣ y_min → e1 + e2 + 2 ≤ y_min →
    (∀ t ∈ B.erase w + C.erase v, t ∣ e1 → t = e1) →
    (∀ t ∈ B.erase w + C.erase v, t ∣ e2 → t = e2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z

private def sub_H2_H2 : Prop :=
  ∀ (d p q s w v y_min eb u2 v2 c0 : ℕ) (B C LbM : Multiset ℕ),
    4 ≤ v → v ≤ w → 4 ≤ p → p ≤ q → p + q + s = d →
    B.sum = d → C.sum = d → C.gcd = 1 →
    4 ≤ B.card → 4 ≤ C.card → B.card + C.card = p + q →
    (∀ x ∈ B, 3 ≤ x) → (∀ y ∈ C, 3 ≤ y) →
    w ∈ B → (∀ x ∈ B, x ≤ w) → v ∈ C → (∀ y ∈ C, y ≤ v) →
    c0 ∈ C.erase v →
    (∀ x ∈ B.erase w, ∀ y ∈ (C.erase v).erase c0, ¬ (∀ g ∈ B.erase w + C.erase v, ¬ (g ∣ x ∧ g ∣ y))) →
    y_min ∈ (C.erase v).erase c0 → (∀ y ∈ (C.erase v).erase c0, y_min ≤ y) →
    B.erase w = (eb ::ₘ 0) + (u2 ::ₘ v2 ::ₘ 0) + LbM →
    (∀ g ∈ B.erase w + C.erase v, ¬ (g ∣ eb ∧ g ∣ c0)) →
    (∀ g ∈ B.erase w + C.erase v, ¬ (g ∣ u2 ∧ g ∣ v2)) →
    eb ∣ y_min → c0 ∣ y_min → eb + c0 + 2 ≤ y_min →
    (∀ t ∈ B.erase w + C.erase v, t ∣ eb → t = eb) →
    (∀ t ∈ B.erase w + C.erase v, t ∣ c0 → t = c0) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z

private lemma _aP {α β : Type*} [DecidableEq β]
   (s:Multiset α) (f : α → β) (k : β) :
   (s.map f).count k=(s.filter (fun a => f a=k)).card:=by
 induction s using induction_on with
 | empty => simp
 | cons a t ih =>
   by_cases h:f a=k
   · simp [h,ih]
   · simp [h,Ne.symm h,ih]

private lemma _bv {s:Multiset ℕ} {g : ℕ} (_hg:0 < g) (hdvd : ∀ x ∈ s,g ∣ x) :
   (s.map (· / g)).map (g * ·)=s∧(s.map (· / g)).sum * g=s.sum:=by
 induction s using induction_on with
 | empty => simp
 | cons a t ih =>
   have ha:g ∣ a:=hdvd a (mem_cons_self _ _);have ht:=ih (fun x hx => hdvd x (mem_cons_of_mem hx));refine ⟨?_,?_⟩
   · simp only [map_cons,ht.1,Nat.mul_div_cancel' ha]
   · simp only [map_cons,sum_cons,Nat.add_mul,ht.2,Nat.div_mul_cancel ha]

private lemma _au {s:Multiset ℕ} (hs:s≠ 0) :
   ∃ x ∈ s,∀ y ∈ s,x≤ y:=by
 induction s using induction_on with
 | empty => exact absurd rfl hs
 | cons a t ih =>
   by_cases ht:t=0
   · subst ht;exact ⟨a,by simp,fun y hy => by simp at hy;omega⟩
   · rcases ih ht with ⟨m,hm,hmin⟩
     by_cases ham:a≤ m
     · refine ⟨a,mem_cons_self _ _,fun y hy => ?_⟩;rcases mem_cons.mp hy with rfl | hyt
       · exact le_rfl
       · exact le_trans ham (hmin y hyt)
     · refine ⟨m,mem_cons_of_mem hm,fun y hy => ?_⟩;rcases mem_cons.mp hy with rfl | hyt
       · omega
       · exact hmin y hyt

private lemma _aK {s:Multiset ℕ} (hs:s≠ 0) :
   ∃ x ∈ s,∀ y ∈ s,y≤ x:=by
 induction s using induction_on with
 | empty => exact absurd rfl hs
 | cons a t ih =>
   by_cases ht:t=0
   · subst ht;exact ⟨a,by simp,fun y hy => by simp at hy;omega⟩
   · rcases ih ht with ⟨m,hm,hmax⟩
     by_cases hma:m≤ a
     · refine ⟨a,mem_cons_self _ _,fun y hy => ?_⟩;rcases mem_cons.mp hy with rfl | hyt
       · exact le_rfl
       · exact le_trans (hmax y hyt) hma
     · refine ⟨m,mem_cons_of_mem hm,fun y hy => ?_⟩;rcases mem_cons.mp hy with rfl | hyt
       · omega
       · exact hmax y hyt

private lemma _h {s:Multiset ℕ} {m : ℕ} (h : ∀ x ∈ s,m≤ x) :
   s.card * m≤ s.sum:=by
 induction s using induction_on with
 | empty => simp
 | cons a t ih =>
   have ha:=h a (mem_cons_self _ _);have ht:=ih (fun x hx => h x (mem_cons_of_mem hx));simp only [card_cons,sum_cons,Nat.add_mul,one_mul];omega

private lemma _a5 {s:Multiset ℕ} (hs:s≠ 0) (hpos : ∀ x ∈ s,0 < x) :
   0 < s.gcd:=by
 rcases exists_mem_of_ne_zero hs with ⟨x,hx⟩
 by_contra h0
 have hg0:s.gcd=0:=by omega
 have hx0:x=0:=by
   have:=gcd_dvd hx;rw [hg0] at this;exact zero_dvd_iff.mp this
 exact (hpos x hx).ne' hx0

private lemma _av {d : ℕ} {b c:Multiset ℕ} {x : ℕ}
   (hb2:2≤ b.card) (hc2:2≤ c.card)
   (hbsum:b.sum=d) (hcsum:c.sum=d) (hle:b.card+c.card - 1≤ d)
   (hxb : ∀ y ∈ b,x≤ y) (hxc : ∀ y ∈ c,x≤ y) :
   x≤ d+2 - (b.card+c.card):=by
 have h1:b.card * x≤ d:=hbsum ▸ _h hxb;have h2:c.card * x≤ d:=hcsum ▸ _h hxc
 have h3:(b.card+c.card) * x≤ 2 * d:=by rw [Nat.add_mul];omega
 set u:=b.card+c.card;set f:=d+2 - u
 have hu4:4≤ u:=by omega
 have hf1:1≤ f:=by omega
 have hd_eq:d=u+f - 2:=by omega
 by_contra hgt
 have hxf:f+1≤ x:=by omega
 have hmul:u * (f+1)≤ u * x:=Nat.mul_le_mul_left u hxf
 have hbound2:u * (f+1)+4≤ 2 * u+2 * f:=by omega
 zify at hu4 hf1 hbound2
 nlinarith

private lemma _s {s:Multiset ℕ} {a : ℕ} (h:a ∈ s):s≠ 0:=by
 rintro rfl;simp at h

private lemma _S (s:Multiset ℕ) (a : ℕ):s+{a}=a::ₘs:=by
 rw [add_comm];rfl

private lemma _aE (a b : ℕ) (s:Multiset ℕ) :
   (a::ₘs)+{b}=(b::ₘs)+{a}:=by
 rw [_S,_S,cons_swap]

private lemma _c5 {s:Multiset ℕ} {a b : ℕ} (ha:a ∈ s) (hb:b ∈ s.erase a) :
   a ∈ s.erase b:=by
 by_cases hab:a=b
 · subst hab;exact hb
 · exact (mem_erase_of_ne hab).mpr ha

private lemma _bq {g x : ℕ} (hx:0 < x) (hdvd:g ∣ x):g≤ x :=
 Nat.le_of_dvd hx hdvd

private lemma _aH {α : Type*} (a : α) (l:List α) :
   ((a :: l:List α):Multiset α)=a::ₘ(l:Multiset α):=rfl

private lemma _j {m:Multiset ℕ} {k : ℕ}
   (h : ∀ x ∈ m,x=k):m=Multiset.replicate m.card k :=
 Multiset.eq_replicate_card.mpr h

private def _bj (G : ℕ) (L:List ℕ):Prop :=
 ∀ i (hi:i+1 < L.length),L[i+1]≤ L[i]+G

private def _f (L:List ℕ) (k : ℕ) : ℕ := (L.take k).sum

private def _d (L:List ℕ) (k : ℕ) : ℕ := (L.drop (L.length - k)).sum

private lemma _y {L:List ℕ} (hsort:L.Pairwise (· ≤ ·))
   {i j : ℕ} (hij:i≤ j) (hj:j < L.length):L[i]≤ L[j]:=by
 rcases eq_or_lt_of_le hij with rfl | hlt
 · exact le_rfl
 · exact List.pairwise_iff_getElem.mp hsort i j (by omega) hj hlt

private lemma _aA {L:List ℕ} {k : ℕ} (hk:k≤ L.length) :
   (Finset.univ.filter (fun i:Fin L.length => i.val < k)).sum (fun i => L[i.val])=_f L k:=by
 classical
 induction L generalizing k with
 | nil =>
   have hk0:k=0:=by simpa using hk
   subst hk0;simp [_f]
 | cons a t ih =>
   cases k with
   | zero => simp [_f]
   | succ k' =>
     have hk':k'≤ t.length:=by simpa using hk
     have hih:(Finset.univ.filter (fun i:Fin t.length => i.val < k')).sum (fun i => t[i.val]) =
         (t.take k').sum:=by
       simpa [_f] using ih hk'
     rw [_f,List.take_succ_cons,List.sum_cons,← hih]
     have h0:(0:Fin (a :: t).length) ∈
         Finset.univ.filter (fun i:Fin (a :: t).length => i.val < k'+1):=by simp
     rw [← add_sum_erase _ (fun i:Fin (a :: t).length => (a :: t)[i.val]) h0]
     congr 1
     let e:Fin t.length ↪ Fin (a :: t).length :=
       ⟨Fin.succ,Fin.succ_injective _⟩
     have heq:(Finset.univ.filter (fun i:Fin (a :: t).length => i.val < k'+1)).erase 0 =
         (Finset.univ.filter (fun i:Fin t.length => i.val < k')).map e:=by
       ext x
       simp only [mem_erase,mem_filter,mem_univ,true_and,Finset.mem_map,e];constructor
       · rintro ⟨hx0,hxk⟩
         cases x using Fin.cases with
         | zero => exact absurd rfl hx0
         | succ j => exact ⟨j,by simpa using hxk,rfl⟩
       · rintro ⟨j,hjk,rfl⟩
         exact ⟨Fin.succ_ne_zero j,by simpa using hjk⟩
     rw [heq,Finset.sum_map];rfl

private lemma _b8 {L:List ℕ} {k : ℕ} (hk:k≤ L.length) :
   (Finset.univ.filter (fun i:Fin L.length => L.length - k≤ i.val)).sum (fun i => L[i.val]) =
     _d L k:=by
 classical
 have hcomp:(Finset.univ.filter (fun i:Fin L.length => i.val < L.length - k)) ∪
     (Finset.univ.filter (fun i:Fin L.length => L.length - k≤ i.val))=Finset.univ:=by
   ext i;simp only [mem_union,mem_filter,mem_univ,true_and,iff_true];omega
 have hdisj:Disjoint
     (Finset.univ.filter (fun i:Fin L.length => i.val < L.length - k))
     (Finset.univ.filter (fun i:Fin L.length => L.length - k≤ i.val)):=by
   rw [disjoint_left];intro i h1 h2;simp only [mem_filter,mem_univ,true_and] at h1 h2;omega
 have htot:(Finset.univ:Finset (Fin L.length)).sum (fun i => L[i.val])=L.sum:=by
   have h1:=_aA (L:=L) (k:=L.length) le_rfl
   have h2:Finset.univ.filter (fun i:Fin L.length => i.val < L.length)=Finset.univ:=by
     ext i;simp
   rw [h2,_f,List.take_length] at h1;exact h1
 have hsum:=Finset.sum_union hdisj (f:=fun i:Fin L.length => L[i.val])
 rw [hcomp,htot,_aA (by omega:L.length - k≤ L.length)] at hsum
 have htd:=congrArg List.sum (take_append_drop (L.length - k) L);rw [List.sum_append] at htd;rw [_f] at hsum;rw [_d];omega

private lemma _aY {n k : ℕ} (hk:k≤ n) :
   (Finset.univ.filter (fun i:Fin n => i.val < k)).card=k:=by
 induction n generalizing k with
 | zero =>
   have hk0:k=0:=by omega
   subst hk0;simp
 | succ n ih =>
   cases k with
   | zero => simp
   | succ k' =>
     have hk':k'≤ n:=by omega
     have h0:(0:Fin (n+1)) ∈ Finset.univ.filter (fun i:Fin (n+1) => i.val < k'+1):=by simp
     rw [← Finset.card_erase_add_one h0];let e:Fin n ↪ Fin (n+1):=⟨Fin.succ,Fin.succ_injective _⟩
     have heq:(Finset.univ.filter (fun i:Fin (n+1) => i.val < k'+1)).erase 0 =
         (Finset.univ.filter (fun i:Fin n => i.val < k')).map e:=by
       ext x
       simp only [mem_erase,mem_filter,mem_univ,true_and,Finset.mem_map,e];constructor
       · rintro ⟨hx0,hxk⟩
         cases x using Fin.cases with
         | zero => exact absurd rfl hx0
         | succ j => exact ⟨j,by simpa using hxk,rfl⟩
       · rintro ⟨j,hjk,rfl⟩
         exact ⟨Fin.succ_ne_zero j,by simpa using hjk⟩
     rw [heq,Finset.card_map,ih hk']

private lemma _aX {n k : ℕ} (hk:k≤ n) :
   (Finset.univ.filter (fun i:Fin n => n - k≤ i.val)).card=k:=by
 have hcomp:(Finset.univ.filter (fun i:Fin n => i.val < n - k)) ∪
     (Finset.univ.filter (fun i:Fin n => n - k≤ i.val))=Finset.univ:=by
   ext i;simp only [mem_union,mem_filter,mem_univ,true_and,iff_true];omega
 have hdisj:Disjoint
     (Finset.univ.filter (fun i:Fin n => i.val < n - k))
     (Finset.univ.filter (fun i:Fin n => n - k≤ i.val)):=by
   rw [disjoint_left];intro i h1 h2;simp only [mem_filter,mem_univ,true_and] at h1 h2;omega
 have h:=Finset.card_union_of_disjoint hdisj
 rw [hcomp,card_univ,Fintype.card_fin,_aY (by omega:n - k≤ n)] at h
 omega

private lemma _bz {n k : ℕ} (hk:k≤ n) (S:Finset (Fin n)) (hcard:S.card=k)
   (hne:S≠ Finset.univ.filter (fun i:Fin n => n - k≤ i.val)) :
   ∃ (i:Fin n) (hi:i.val+1 < n),i ∈ S∧⟨i.val+1,hi⟩ ∉ S:=by
 by_contra hall
 push Not at hall
 have hup : ∀ i:Fin n,i ∈ S→ ∀ j:Fin n,i.val≤ j.val→ j ∈ S:=by
   intro i hi j hij
   obtain ⟨d,hd⟩ : ∃ d,j.val=i.val+d:=⟨j.val - i.val,by omega⟩
   induction d generalizing j with
   | zero =>
     have:j=i:=Fin.ext (by omega)
     exact this ▸ hi
   | succ d ih =>
     have hlt:i.val+d < n:=by omega
     have hprev:(⟨i.val+d,hlt⟩:Fin n) ∈ S:=ih ⟨i.val+d,hlt⟩ (Nat.le_add_right _ _) rfl
     have hnext:=hall ⟨i.val+d,hlt⟩ (by dsimp;omega) hprev
     have:j=⟨i.val+d+1,by omega⟩:=Fin.ext (by omega)
     exact this ▸ hnext
 have hsub:S ⊆ Finset.univ.filter (fun i:Fin n => n - k≤ i.val):=by
   intro i hi;rw [mem_filter];refine ⟨mem_univ _,?_⟩
   by_contra hlt
   push Not at hlt
   have hge:Finset.univ.filter (fun j:Fin n => i.val≤ j.val) ⊆ S:=by
     intro j hj;exact hup i hi j (mem_filter.mp hj).2
   have hc1:=Finset.card_le_card hge
   have hc2:(Finset.univ.filter (fun j:Fin n => i.val≤ j.val)).card=n - i.val:=by
     have:=_aX (n:=n) (k:=n - i.val) (by omega)
     have heq:n - (n - i.val)=i.val:=by omega
     rwa [heq] at this
   rw [hc2,hcard] at hc1;omega
 exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [_aX hk,hcard]))

private lemma _ar {L:List ℕ} (S:Finset (Fin L.length)) :
   ∃ s₁ s₂ : Multiset ℕ,(L:Multiset ℕ)=s₁ + s₂ ∧
     s₁.card=S.card∧s₁.sum=S.sum (fun i => L[i.val]):=by
 classical
 let s₁ : Multiset ℕ := S.val.map (fun i => L[i.val]);let s₂ : Multiset ℕ := (Finset.univ \ S).val.map (fun i => L[i.val]);refine ⟨s₁,s₂,?_,?_,?_⟩
 · have hval:S.val+(Finset.univ \ S).val=(Finset.univ:Finset (Fin L.length)).val:=by
     have hu:S.disjUnion (Finset.univ \ S) Finset.disjoint_sdiff=Finset.univ:=by
       rw [Finset.disjUnion_eq_union,Finset.union_sdiff_of_subset (Finset.subset_univ S)]
     exact congrArg Finset.val hu
   have hmap:s₁ + s₂ = ((Finset.univ:Finset (Fin L.length)).val).map (fun i => L[i.val]):=by
     dsimp only [s₁,s₂];rw [← Multiset.map_add,hval]
   rw [hmap]
   have hfl:((Finset.univ:Finset (Fin L.length)).val).map (fun i => L[i.val])=(L:Multiset ℕ):=by
     have h1:(Finset.univ:Finset (Fin L.length)).val=(List.finRange L.length:Multiset (Fin L.length)):=by
       simp [Fin.univ_def]
     have hmap_eq:(List.finRange L.length).map (fun i => L[i.val])=L:=by
       apply ext_getElem
       · simp
       · intro i h1 h2;simp
     rw [h1,Multiset.map_coe,hmap_eq]
   exact hfl.symm
 · simp [s₁]
 · rfl

private lemma _a8 {L:List ℕ} (_hsort:L.Pairwise (· ≤ ·))
   {G k A B : ℕ} (hgap:_bj G L) (hk:k≤ L.length) (hAB:A≤ B)
   (hmin_le:_f L k≤ B) (hmax_ge:A≤ _d L k)
   (hstep:A≤ _f L k∨_d L k≤ B∨G≤ B - A+1) :
   ∃ s₁ s₂ : Multiset ℕ,(L:Multiset ℕ)=s₁ + s₂ ∧
     s₁.card=k∧A≤ s₁.sum∧s₁.sum≤ B:=by
 classical
 rcases hstep with hlo | hhi | hG
 · let S:=Finset.univ.filter (fun i:Fin L.length => i.val < k);rcases _ar (L:=L) S with ⟨s₁,s₂,hsp,hcard,hsum⟩
   exact ⟨s₁,s₂,hsp,by rw [hcard,_aY hk],by rw [hsum,_aA hk];exact hlo,
     by rw [hsum,_aA hk];exact hmin_le⟩
 · let S:=Finset.univ.filter (fun i:Fin L.length => L.length - k≤ i.val);rcases _ar (L:=L) S with ⟨s₁,s₂,hsp,hcard,hsum⟩
   exact ⟨s₁,s₂,hsp,by rw [hcard,_aX hk],by rw [hsum,_b8 hk];exact hmax_ge,
     by rw [hsum,_b8 hk];exact hhi⟩
 · have hwalk : ∀ (rem : ℕ) (S:Finset (Fin L.length)),
       S.card=k→ S.sum (fun i => L[i.val])≤ B →
       k * L.length - S.sum (fun i => i.val)≤ rem →
       ∃ T:Finset (Fin L.length),T.card=k ∧
         A≤ T.sum (fun i => L[i.val])∧T.sum (fun i => L[i.val])≤ B:=by
     intro rem
     induction rem with
     | zero =>
       intro S hcard hle hrem
       have hSmax:S.sum (fun i => i.val) < k * L.length∨k=0:=by
         by_cases hk0:k=0
         · exact Or.inr hk0
         · left
           have:S.sum (fun i => i.val) < S.sum (fun _ => L.length) :=
             Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) (fun i _ => i.isLt)
           simpa [hcard] using this
       rcases hSmax with hlt | rfl
       · omega
       · have hS0:S = ∅ := Finset.card_eq_zero.mp hcard;subst hS0
         have hA0:A=0:=by
           have:=hmax_ge;simp [_d] at this;omega
         exact ⟨∅,rfl,by simp [hA0],by simp⟩
     | succ rem ih =>
       intro S hcard hle hrem
       by_cases hge:A≤ S.sum (fun i => L[i.val])
       · exact ⟨S,hcard,hge,hle⟩
       · have hne:S≠ Finset.univ.filter (fun i:Fin L.length => L.length - k≤ i.val):=by
           intro heq;rw [heq,_b8 hk] at hge;exact hge hmax_ge
         rcases _bz hk S hcard hne with ⟨i,hi,hi_in,hj_not⟩;let j:Fin L.length:=⟨i.val+1,hi⟩;let S':=insert j (S.erase i)
         have hj_ne_i:j≠ i:=by intro h;have:=congrArg Fin.val h;dsimp [j] at this;omega
         have hj_not_er:j ∉ S.erase i:=fun h => hj_not (Finset.mem_of_mem_erase h)
         have hcard':S'.card=k:=by
           rw [Finset.card_insert_of_notMem hj_not_er,Finset.card_erase_of_mem hi_in,hcard]
           have:0 < k:=by rw [← hcard];exact Finset.card_pos.mpr ⟨i,hi_in⟩
           omega
         have hsum_er:(S.erase i).sum (fun x => L[x.val])+L[i.val]=S.sum (fun x => L[x.val]) :=
           Finset.sum_erase_add S (fun x => L[x.val]) hi_in
         have hsum':S'.sum (fun x => L[x.val])=(S.erase i).sum (fun x => L[x.val])+L[i.val+1]:=by
           rw [Finset.sum_insert hj_not_er];dsimp [j];omega
         have hgap_ij:L[i.val+1]≤ L[i.val]+G:=hgap i.val hi
         have hle':S'.sum (fun x => L[x.val])≤ B:=by omega
         have hidx_er:(S.erase i).sum (fun x => x.val)+i.val=S.sum (fun x => x.val) :=
           Finset.sum_erase_add S (fun x => x.val) hi_in
         have hidx':S'.sum (fun x => x.val)=S.sum (fun x => x.val)+1:=by
           rw [Finset.sum_insert hj_not_er];dsimp [j];omega
         have hlt_tot:S.sum (fun x => x.val) < k * L.length:=by
           have:S.sum (fun x => x.val) < S.sum (fun _ => L.length) :=
             Finset.sum_lt_sum_of_nonempty ⟨i,hi_in⟩ (fun x _ => x.isLt)
           simpa [hcard] using this
         exact ih S' hcard' hle' (by omega)
   let S0:=Finset.univ.filter (fun i:Fin L.length => i.val < k)
   rcases hwalk (k * L.length) S0 (_aY hk) (by rw [_aA hk];exact hmin_le) (by omega)
     with ⟨T,hTcard,hTge,hTle⟩
   rcases _ar (L:=L) T with ⟨s₁,s₂,hsp,hcard,hsum⟩
   exact ⟨s₁,s₂,hsp,by rw [hcard,hTcard],by rw [hsum];exact hTge,by rw [hsum];exact hTle⟩

private lemma _cj (L:List ℕ) {j k : ℕ} (hjk:j≤ k):_f L j≤ _f L k:=by
 rw [_f,_f]
 have h:(L.take k).take j=L.take j:=by rw [List.take_take,Nat.min_eq_left hjk]
 rw [← h];have:=congrArg List.sum (take_append_drop j (L.take k));rw [List.sum_append] at this;omega

private lemma _bn (L:List ℕ) {j k : ℕ} (hjk:j≤ k):_d L j≤ _d L k:=by
 rw [_d,_d]
 have h:(L.drop (L.length - k)).drop (L.length - j - (L.length - k))=L.drop (L.length - j):=by
   rw [List.drop_drop];congr 1;omega
 rw [← h];have:=congrArg List.sum (take_append_drop (L.length - j - (L.length - k)) (L.drop (L.length - k)));rw [List.sum_append] at this;omega

private lemma _ab {L:List ℕ} (hsort:L.Pairwise (· ≤ ·)) {k : ℕ} (hk:k≤ L.length) :
   _f L k≤ _d L k:=by
 have h1:_f L k=((List.finRange k).map (fun i:Fin k => L[i.val]'(by omega))).sum:=by
   rw [_f]
   have ht:L.take k=(List.finRange k).map (fun i:Fin k => L[i.val]'(by omega)):=by
     apply ext_getElem
     · simp [List.length_take,Nat.min_eq_left hk]
     · intro i h1 h2;simp
   rw [ht]
 have h2:_d L k=((List.finRange k).map (fun i:Fin k => L[L.length - k+i.val]'(by omega))).sum:=by
   rw [_d]
   have hd:L.drop (L.length - k)=(List.finRange k).map (fun i:Fin k => L[L.length - k+i.val]'(by omega)):=by
     apply ext_getElem
     · simp [List.length_drop];omega
     · intro i h1 h2;simp
   rw [hd]
 rw [h1,h2]
 have hsum_le : ∀ {α : Type} (l:List α) (f g : α → ℕ),
     (∀ x ∈ l,f x≤ g x)→ (l.map f).sum≤ (l.map g).sum:=by
   intro α l f g hfg
   induction l with
   | nil => simp
   | cons a t ih =>
     simp only [List.map_cons,List.sum_cons]
     have ha:=hfg a (by simp)
     have ht:=ih (fun x hx => hfg x (by simp [hx]))
     omega
 exact hsum_le (List.finRange k) _ _ (fun i _ => by
   have hi:=i.isLt
   exact _y hsort (by omega) (by omega))

private lemma _cg {lo hi : ℕ} (hlohi:lo≤ hi)
   (P₁ P₂ P₃ Q₁ Q₂ Q₃ : ℕ → Prop)
   (hP_hi:P₁ hi∧P₂ hi∧P₃ hi)
   (hQ_lo:Q₁ lo∧Q₂ lo∧Q₃ lo)
   (hnojump : ∀ k,lo≤ k→ k < hi →
     (¬ P₁ k→ Q₁ (k+1)∧Q₂ (k+1)∧Q₃ (k+1)) ∧
     (¬ P₂ k→ Q₁ (k+1)∧Q₂ (k+1)∧Q₃ (k+1)) ∧
     (¬ P₃ k→ Q₁ (k+1)∧Q₂ (k+1)∧Q₃ (k+1))) :
   ∃ k,lo≤ k∧k≤ hi∧P₁ k∧P₂ k∧P₃ k∧Q₁ k∧Q₂ k∧Q₃ k:=by
 classical
 let P : ℕ → Prop:=fun k => P₁ k∧P₂ k∧P₃ k
 have hex : ∃ n,n≤ hi - lo∧P (lo+n):=⟨hi - lo,le_rfl,by rwa [Nat.add_sub_of_le hlohi]⟩
 let n₀ := Nat.find hex;have hn₀_spec:n₀ ≤ hi - lo∧P (lo+n₀):=Nat.find_spec hex
 have hk_hi:lo+n₀ ≤ hi:=by omega
 by_cases hn0:n₀ = 0
 · refine ⟨lo,le_rfl,hlohi,?_,?_,?_,hQ_lo.1,hQ_lo.2.1,hQ_lo.2.2⟩
   · have:=hn₀_spec.2.1;rwa [hn0,Nat.add_zero] at this
   · have:=hn₀_spec.2.2.1;rwa [hn0,Nat.add_zero] at this
   · have:=hn₀_spec.2.2.2;rwa [hn0,Nat.add_zero] at this
 · have hlt:n₀ - 1 < n₀ := by omega
   have hnot : ¬ (n₀ - 1≤ hi - lo∧P (lo+(n₀ - 1))):=Nat.find_min hex hlt
   have hnotP : ¬ P (lo+(n₀ - 1)):=fun h => hnot ⟨by omega,h⟩
   have hkm:lo+(n₀ - 1)+1=lo+n₀ := by omega
   have hnj:=hnojump (lo+(n₀ - 1)) (by omega) (by omega)
   have hQ:Q₁ (lo+n₀)∧Q₂ (lo+n₀)∧Q₃ (lo+n₀):=by
     rw [← hkm]
     by_cases h1:P₁ (lo+(n₀ - 1))
     · by_cases h2:P₂ (lo+(n₀ - 1))
       · exact hnj.2.2 (fun h3 => hnotP ⟨h1,h2,h3⟩)
       · exact hnj.2.1 h2
     · exact hnj.1 h1
   exact ⟨lo+n₀,by omega,hk_hi,hn₀_spec.2.1,hn₀_spec.2.2.1,hn₀_spec.2.2.2,
     hQ.1,hQ.2.1,hQ.2.2⟩

private lemma _b3 (L:List ℕ) (k : ℕ) (hk:k≤ L.length) :
   ((L.take k:List ℕ):Multiset ℕ)+((L.drop k:List ℕ):Multiset ℕ)=(L:Multiset ℕ) ∧
   ((L.take k:List ℕ):Multiset ℕ).card=k ∧
   ((L.take k:List ℕ):Multiset ℕ).sum=_f L k:=by
 refine ⟨by rw [Multiset.coe_add,take_append_drop],?_,?_⟩
 · simp [List.length_take,Nat.min_eq_left hk]
 · simp [_f]

private lemma _aJ {L:List ℕ} {c : ℕ} (h : ∀ x ∈ L,x=c) :
   L.sum=L.length * c:=by
 induction L with
 | nil => simp
 | cons a tl ih =>
   simp only [List.sum_cons,List.length_cons,Nat.add_mul,one_mul];have ha:=h a (List.mem_cons.mpr (Or.inl rfl));have ht:=ih (fun x hx => h x (List.mem_cons.mpr (Or.inr hx)));omega

private lemma _N {L:List ℕ} {c k : ℕ} (h : ∀ x ∈ L,x=c) (hk:k≤ L.length) :
   _f L k=k * c:=by
 rw [_f,_aJ (fun x hx => h x (List.mem_of_mem_take hx)),
   List.length_take_of_le hk]

private lemma _M {L:List ℕ} {c k : ℕ} (h : ∀ x ∈ L,x=c) (hk:k≤ L.length) :
   _d L k=k * c:=by
 rw [_d,_aJ (fun x hx => h x (List.mem_of_mem_drop hx)),
   List.length_drop,show L.length - (L.length - k)=k by omega]

private lemma _bD (M:Multiset ℕ) (k : ℕ) (hk:k≤ M.card) :
   ∃ M1 M2:Multiset ℕ,M=M1+M2∧M1.card=k∧M1.sum=_f (M.sort (· ≤ ·)) k ∧
     M2.sum=_d (M.sort (· ≤ ·)) (M.card - k) ∧
     (M1:Multiset ℕ)=((M.sort (· ≤ ·)).take k:List ℕ):=by
 set L:=M.sort (· ≤ ·)
 have hlen:L.length=M.card:=length_sort (· ≤ ·)
 have hcoe:(L:Multiset ℕ)=M:=sort_eq M (· ≤ ·)
 refine ⟨((L.take k:List ℕ):Multiset ℕ),
   ((L.drop k:List ℕ):Multiset ℕ),?_,?_,?_,?_,?_⟩
 · rw [Multiset.coe_add,take_append_drop,hcoe]
 · simp [List.length_take];omega
 · simp [_f]
 · simp only [_d,hlen];rw [show M.card - (M.card - k)=k by omega];simp
 · rfl

private lemma _Z {L:List ℕ} (hsort:L.Pairwise (· ≤ ·))
   {k : ℕ} (hk:k < L.length) :
   _f L (k+1)≤ L[0]'(by omega)+_d L k:=by
 have h1:_f L (k+1)=L[0]'(by omega)+(L.tail.take k).sum:=by
   cases L with
   | nil => simp at hk
   | cons a t => simp [_f,List.take_succ_cons,List.sum_cons]
 rw [h1]
 have h2:(L.tail.take k).sum≤ (L.drop (L.length - k)).sum:=by
   have hlen1:(L.tail.take k).length=k:=by simp;omega
   have hlen2:(L.drop (L.length - k)).length=k:=by simp;omega
   have hpw : ∀ (A B:List ℕ) (_hlen:A.length=B.length),
       (∀ (i : ℕ) (hi:i < A.length),A[i]≤ B[i]'(by omega))→ A.sum≤ B.sum:=by
     intro A
     induction A with
     | nil => intro B hlen _;cases B <;> simp_all
     | cons x xs ih =>
       intro B hlen hle
       cases B with
       | nil => simp at hlen
       | cons y ys =>
         simp only [List.sum_cons]
         have h0:x≤ y:=hle 0 (by simp)
         have htail:xs.sum≤ ys.sum:=ih ys (by simpa using hlen) (fun i hi => by
           have:=hle (i+1) (by simp;omega);simpa using this)
         omega
   apply hpw _ _ (by omega)
   intro i hi
   have hi_k:i < k:=by omega
   have hlt1:i+1 < L.length:=by omega
   have hlt2:L.length - k+i < L.length:=by omega
   have hget1:(L.tail.take k)[i]=L[i+1]'hlt1:=by
     rw [List.getElem_take,List.getElem_tail]
   have hget2:(L.drop (L.length - k))[i]'(by omega)=L[L.length - k+i]'hlt2:=by
     rw [List.getElem_drop]
   rw [hget1,hget2]
   have hle_idx:i+1≤ L.length - k+i:=by omega
   rcases eq_or_lt_of_le hle_idx with heq | hlt_idx
   · simp only [heq];exact le_rfl
   · exact List.pairwise_iff_getElem.mp hsort (i+1) (L.length - k+i) hlt1 hlt2 hlt_idx
 unfold _d;omega

private lemma _g {m:Multiset ℕ} {k : ℕ} (h : ∀ x ∈ m,k≤ x) :
   k * m.card≤ m.sum:=by
 simpa [mul_comm] using _h h

private lemma _bs {m:Multiset ℕ} {k : ℕ} (h : ∀ x ∈ m,x≤ k) :
   m.sum≤ m.card * k:=by
 induction m using induction_on with
 | empty => simp
 | cons a t ih =>
   have ha:=h a (mem_cons_self _ _);have ht:=ih (fun x hx => h x (mem_cons_of_mem hx));simp only [sum_cons,card_cons,Nat.add_mul,one_mul];clear * - ha ht;omega

private noncomputable def _U {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   Finset α := by
 classical
 exact Finset.univ.filter (fun x => p.SameCycle a x)

private noncomputable def oL {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) : ℕ :=
 (_U p a).card

private lemma _q {α : Type*} [Fintype α] [DecidableEq α] {p:Perm α} {a x : α} :
   x ∈ _U p a↔p.SameCycle a x:=by
 classical
 simp [_U]

private lemma _c4 {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   a ∈ _U p a :=
 _q.mpr (SameCycle.refl p a)

private lemma _bB {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a b : α} (h:p.SameCycle a b):_U p a=_U p b:=by
 ext x
 simp only [_q];exact ⟨fun hx => h.symm.trans hx,fun hx => h.trans hx⟩

private lemma _b7 {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a b : α} (h : ¬ p.SameCycle a b):Disjoint (_U p a) (_U p b):=by
 rw [disjoint_left];intro x ha hb;exact h ((_q.mp ha).trans (_q.mp hb).symm)

private lemma _ba {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a : α} (h:p a=a):_U p a={a}:=by
 ext x
 simp only [_q,Finset.mem_singleton];exact ⟨fun hx => (hx.eq_of_left h).symm,fun hx => hx ▸ SameCycle.refl p a⟩

private lemma _am {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a : α} (h:p a≠ a):_U p a=(p.cycleOf a).support:=by
 classical
 ext x
 rw [_q,mem_support_cycleOf_iff];exact ⟨fun hx => ⟨hx,mem_support.mpr h⟩,fun ⟨hx,_⟩ => hx⟩

private lemma _cb {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   0 < oL p a :=
 Finset.card_pos.mpr ⟨a,_c4 p a⟩

private lemma _ad {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   oL p a=1↔p a=a:=by
 classical
 constructor
 · intro h1
   by_contra hne
   have hcyc:(p.cycleOf a).IsCycle:=isCycle_cycleOf p hne;have h2:2≤ (p.cycleOf a).support.card:=hcyc.two_le_card_support;rw [← _am hne] at h2;change 2≤ oL p a at h2;omega
 · intro h;simp [oL,_ba h]

private lemma _aN {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a : α} (h:p a≠ a):oL p a=(p.cycleOf a).support.card:=by
 simp [oL,_am h]

private lemma _l {α : Type*} [Fintype α] [DecidableEq α]
   {p:Perm α} {a b : α} (h:p.SameCycle a b):oL p a=oL p b:=by
 simp [oL,_bB h]

private lemma _ai {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
   oL p⁻¹ a=oL p a:=by
 have horb:_U p⁻¹ a=_U p a:=by
   ext x
   simp only [_q]
   exact ⟨fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩,
     fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩⟩
 simp [oL,horb]

private lemma _aw {d : ℕ} (p:Perm (Fin d)):p.cycleType.sum≤ d:=by
 rw [sum_cycleType];simpa using Finset.card_le_univ p.support

private lemma _w {α : Type*} (p:Perm α) (x : α):p (p⁻¹ x)=x :=
 p.apply_symm_apply x

private lemma _V {α : Type*} (p:Perm α) (x : α):p⁻¹ (p x)=x :=
 p.symm_apply_apply x

private lemma _J {α : Type*} {p:Perm α} {a b : α} {k : ℕ}
   (hk:(p ^ k) a=b):p.SameCycle a b :=
 ⟨(k : ℤ),by simpa [zpow_natCast] using hk⟩

private lemma _t {α : Type*} (p:Perm α) (a b : α) :
   p⁻¹.SameCycle a b↔p.SameCycle a b :=
 ⟨fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩,
  fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩⟩

private lemma _x {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   ∀ x : α,(swap a b * p).SameCycle a x↔p.SameCycle a x∨p.SameCycle b x:=by
 classical
 let q:Perm α := swap a b * p
 have hstep : ∀ u : α,∀ n : ℕ,(∀ k < n,(p ^ k) u≠ p⁻¹ a∧(p ^ k) u≠ p⁻¹ b) →
     (q ^ n) u=(p ^ n) u:=by
   intro u n
   induction n with
   | zero => intro _;rfl
   | succ n ih =>
     intro hr;have ihn:(q ^ n) u=(p ^ n) u:=ih (fun k hk => hr k (Nat.lt_succ_of_lt hk));rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,ihn]
     have hna:p ((p ^ n) u)≠ a:=by
       intro h;have:=congrArg (fun z => p⁻¹ z) h;rw [_V p] at this;exact (hr n (Nat.lt_succ_self n)).1 this
     have hnb:p ((p ^ n) u)≠ b:=by
       intro h;have:=congrArg (fun z => p⁻¹ z) h;rw [_V p] at this;exact (hr n (Nat.lt_succ_self n)).2 this
     change swap a b (p ((p ^ n) u))=p ((p ^ n) u);exact swap_apply_of_ne_of_ne hna hnb
 have hqa : ∀ y,p.SameCycle a y→ q.SameCycle a y:=by
   intro y hy;obtain ⟨m,hm⟩:=hy.exists_nat_pow_eq;have hex : ∃ n : ℕ,(p ^ n) a=y:=⟨m,hm⟩;let n:=Nat.find hex;have hn:(p ^ n) a=y:=Nat.find_spec hex
   have hr : ∀ k < n,(p ^ k) a≠ p⁻¹ a∧(p ^ k) a≠ p⁻¹ b:=by
     intro k hk;refine ⟨?_,?_⟩
     · intro h
       have h1:(p ^ (k+1)) a=a:=by rw [pow_succ',Perm.mul_apply,h,_w p]
       have hlt:n - (k+1) < n:=by omega
       have h2:(p ^ (n - (k+1))) a=y:=by
         have h3:(p ^ (n - (k+1))) ((p ^ (k+1)) a)=(p ^ n) a:=by
           rw [← Perm.mul_apply,← pow_add,Nat.sub_add_cancel (by omega)]
         rw [h1,hn] at h3;exact h3
       exact Nat.find_min hex hlt h2
     · intro h;apply hab
       have h1:(p ^ (k+1)) a=b:=by rw [pow_succ',Perm.mul_apply,h,_w p]
       exact _J h1
   exact _J (by rw [hstep a n hr,hn])
 have hqab:q.SameCycle a b:=by
   have hp:p.SameCycle a (p⁻¹ a):=⟨-1,by simp⟩
   have h1:q.SameCycle a (p⁻¹ a):=hqa (p⁻¹ a) hp
   have h2:q (p⁻¹ a)=b:=by
     change swap a b (p (p⁻¹ a))=b;rw [_w p,swap_apply_left]
   exact h1.trans ⟨1,by simpa using h2⟩
 have hqb : ∀ y,p.SameCycle b y→ q.SameCycle b y:=by
   intro y hy;obtain ⟨m,hm⟩:=hy.exists_nat_pow_eq;have hex : ∃ n : ℕ,(p ^ n) b=y:=⟨m,hm⟩;let n:=Nat.find hex;have hn:(p ^ n) b=y:=Nat.find_spec hex
   have hr : ∀ k < n,(p ^ k) b≠ p⁻¹ a∧(p ^ k) b≠ p⁻¹ b:=by
     intro k hk;refine ⟨?_,?_⟩
     · intro h;apply hab
       have h1:(p ^ (k+1)) b=a:=by rw [pow_succ',Perm.mul_apply,h,_w p]
       exact (_J h1).symm
     · intro h
       have h1:(p ^ (k+1)) b=b:=by rw [pow_succ',Perm.mul_apply,h,_w p]
       have hlt:n - (k+1) < n:=by omega
       have h2:(p ^ (n - (k+1))) b=y:=by
         have h3:(p ^ (n - (k+1))) ((p ^ (k+1)) b)=(p ^ n) b:=by
           rw [← Perm.mul_apply,← pow_add,Nat.sub_add_cancel (by omega)]
         rw [h1,hn] at h3;exact h3
       exact Nat.find_min hex hlt h2
   exact _J (by rw [hstep b n hr,hn])
 have hclosed : ∀ u,(p.SameCycle a u∨p.SameCycle b u) →
     (p.SameCycle a (q u)∨p.SameCycle b (q u)):=by
   intro u hu;change p.SameCycle a (swap a b (p u))∨p.SameCycle b (swap a b (p u))
   by_cases h1:p u=a
   · rw [h1,swap_apply_left];exact Or.inr (SameCycle.refl p b)
   · by_cases h2:p u=b
     · rw [h2,swap_apply_right];exact Or.inl (SameCycle.refl p a)
     · rw [swap_apply_of_ne_of_ne h1 h2];rcases hu with ha | hb
       · exact Or.inl (sameCycle_apply_right.mpr ha)
       · exact Or.inr (sameCycle_apply_right.mpr hb)
 have hpow : ∀ n : ℕ,p.SameCycle a ((q ^ n) a)∨p.SameCycle b ((q ^ n) a):=by
   intro n
   induction n with
   | zero => exact Or.inl (SameCycle.refl p a)
   | succ n ih => rw [pow_succ',Perm.mul_apply];exact hclosed _ ih
 intro x;constructor
 · intro hx;obtain ⟨n,hn⟩:=hx.exists_nat_pow_eq;rw [← hn];exact hpow n
 · intro hx;rcases hx with ha | hb
   · exact hqa x ha
   · exact hqab.trans (hqb x hb)

private lemma _aL {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b x y : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   (swap a b * p).SameCycle x y↔p.SameCycle x y:=by
 have hfix : ∀ z,p.SameCycle x z→ (swap a b * p) z=p z:=by
   intro z hz;change swap a b (p z)=p z;apply swap_apply_of_ne_of_ne
   · intro h;exact ha (h ▸ sameCycle_apply_right.mpr hz).symm
   · intro h;exact hb (h ▸ sameCycle_apply_right.mpr hz).symm
 have hpow : ∀ k : ℕ,((swap a b * p) ^ k) x=(p ^ k) x:=by
   intro k
   induction k with
   | zero => rfl
   | succ k ih =>
     rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,ih];exact hfix _ (_J rfl)
 constructor
 · intro hq;obtain ⟨n,hn⟩:=hq.exists_nat_pow_eq;rw [hpow n] at hn;exact _J hn
 · intro hp;obtain ⟨n,hn⟩:=hp.exists_nat_pow_eq
   exact _J (by rw [hpow n,hn])

private lemma _o {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   ∀ x : α,(p * swap a b).SameCycle a x↔p.SameCycle a x∨p.SameCycle b x:=by
 intro x
 have hconj:p * swap a b=p * (swap a b * p) * p⁻¹ := by group
 rw [hconj]
 have h1:(p * (swap a b * p) * p⁻¹).SameCycle a x ↔
     (swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x):=by
   constructor
   · rintro ⟨k,hk⟩
     refine ⟨k,?_⟩;have:=congrArg (fun z => p⁻¹ z) hk;rw [conj_zpow] at this;simpa using this
   · rintro ⟨k,hk⟩
     refine ⟨k,?_⟩;rw [conj_zpow];change p (((swap a b * p) ^ k) (p⁻¹ a))=x;rw [hk,_w p]
 rw [h1]
 have hpa:(swap a b * p).SameCycle a (p⁻¹ a) :=
   (_x p hab (p⁻¹ a)).mpr (Or.inl ⟨-1,by simp⟩)
 have h2:(swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x)↔(swap a b * p).SameCycle a (p⁻¹ x) :=
   ⟨fun h => hpa.trans h,fun h => hpa.symm.trans h⟩
 rw [h2,_x p hab (p⁻¹ x)];simp [sameCycle_symm_apply_right]

private lemma _a2 {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b x y : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   (p * swap a b).SameCycle x y↔p.SameCycle x y:=by
 have hconj:p * swap a b=p * (swap a b * p) * p⁻¹ := by group
 rw [hconj]
 have h1:(p * (swap a b * p) * p⁻¹).SameCycle x y ↔
     (swap a b * p).SameCycle (p⁻¹ x) (p⁻¹ y):=by
   constructor
   · rintro ⟨k,hk⟩
     refine ⟨k,?_⟩;have:=congrArg (fun z => p⁻¹ z) hk;rw [conj_zpow] at this;simpa using this
   · rintro ⟨k,hk⟩
     refine ⟨k,?_⟩;rw [conj_zpow];change p (((swap a b * p) ^ k) (p⁻¹ x))=y;rw [hk,_w p]
 rw [h1];have ha' : ¬ p.SameCycle a (p⁻¹ x):=fun h => ha (sameCycle_symm_apply_right.mp h);have hb' : ¬ p.SameCycle b (p⁻¹ x):=fun h => hb (sameCycle_symm_apply_right.mp h);rw [_aL p ha' hb']
 exact ⟨fun h => by
     have:=sameCycle_apply_left.mpr (sameCycle_apply_right.mpr h)
     simpa using this,
   fun h => sameCycle_symm_apply_left.mpr (sameCycle_symm_apply_right.mpr h)⟩

private lemma _aZ {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   oL (swap a b * p) a=oL p a+oL p b:=by
 have horb:_U (swap a b * p) a=_U p a ∪ _U p b:=by
   ext x
   simp only [_q,mem_union];exact _x p hab x
 simp only [oL,horb,Finset.card_union_of_disjoint (_b7 hab)]

private lemma _ax {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   oL (p * swap a b) a=oL p a+oL p b:=by
 have horb:_U (p * swap a b) a=_U p a ∪ _U p b:=by
   ext x
   simp only [_q,mem_union];exact _o p hab x
 simp only [oL,horb,Finset.card_union_of_disjoint (_b7 hab)]

private lemma _bo {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   oL (swap a b * p) x=oL p x:=by
 have horb:_U (swap a b * p) x=_U p x:=by
   ext y
   simp only [_q];exact _aL p ha hb
 simp [oL,horb]

private lemma _aS {α : Type*} [Fintype α] [DecidableEq α]
   (p:Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   oL (p * swap a b) x=oL p x:=by
 have horb:_U (p * swap a b) x=_U p x:=by
   ext y
   simp only [_q];exact _a2 p ha hb
 simp [oL,horb]

private def _u {m : ℕ} (p:Perm (Fin m)):Perm (Fin (m+1)) where
 toFun:=Fin.cases 0 (fun i => (p i).succ)
 invFun:=Fin.cases 0 (fun i => (p⁻¹ i).succ)
 left_inv:=Fin.cases rfl (fun i => by simp)
 right_inv:=Fin.cases rfl (fun i => by simp)

private lemma _a3 {m : ℕ} (p:Perm (Fin m)):_u p 0=0:=rfl

private lemma _H {m : ℕ} (p:Perm (Fin m)) (i:Fin m) :
   _u p i.succ=(p i).succ:=rfl

private lemma _c7 {m : ℕ}:_u (1:Perm (Fin m))=1:=by
 ext x;exact Fin.cases rfl (fun _ => rfl) x

private lemma _bF {m : ℕ} (p q:Perm (Fin m)):_u (p * q)=_u p * _u q:=by
 ext x;exact Fin.cases rfl (fun _ => rfl) x

private lemma _ch {m : ℕ} (p:Perm (Fin m)) (k : ℕ) :
   _u (p ^ k)=(_u p) ^ k:=by
 induction k with
 | zero => exact _c7
 | succ k ih => rw [pow_succ,pow_succ,_bF,ih]

private lemma _L {m : ℕ} (p:Perm (Fin m)) (i j:Fin m) :
   (_u p).SameCycle i.succ j.succ↔p.SameCycle i j:=by
 constructor
 · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq;rw [← _ch,_H] at hk;exact _J (Fin.succ_injective _ hk)
 · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq
   exact _J (by rw [← _ch,_H,hk])

private lemma _A {m : ℕ} (p:Perm (Fin m)) (i:Fin m) :
   ¬ (_u p).SameCycle i.succ 0:=by
 intro h;have:=h.symm.eq_of_left (_a3 p);exact Fin.succ_ne_zero i this.symm

private lemma _bh {m : ℕ} (p:Perm (Fin m)) (a b:Fin m) :
   (_u p).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 have hinv:(_u p)⁻¹ = _u p⁻¹ := by
   apply Equiv.ext;intro v
   refine Fin.cases ?_ (fun i => ?_) v
   · rw [Perm.inv_eq_iff_eq];simp [_a3]
   · rw [Perm.inv_eq_iff_eq];simp [_H]
 have hpow : ∀ n : ℤ,(_u p ^ n) a.succ=((p ^ n) a).succ:=by
   intro n
   induction n using Int.induction_on with
   | zero => simp
   | succ n ih =>
     rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply,ih,
       _H,zpow_add,zpow_one,Perm.mul_apply]
   | pred n ih =>
     rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,ih,
       hinv,_H,zpow_add,zpow_neg_one,Perm.mul_apply]
 constructor
 · rintro ⟨k,hk⟩;refine ⟨k,?_⟩;rw [hpow] at hk;exact Fin.succ_injective _ hk
 · rintro ⟨k,hk⟩;refine ⟨k,?_⟩;rw [hpow,hk]

private lemma _ac {m : ℕ} (p:Perm (Fin m)):oL (_u p) 0=1 :=
 (_ad (_u p) 0).mpr (_a3 p)

private lemma _P {m : ℕ} (p:Perm (Fin m)) (i:Fin m) :
   oL (_u p) i.succ=oL p i:=by
 have hbij:_U (_u p) i.succ=(_U p i).image Fin.succ:=by
   ext x
   refine Fin.cases ?_ (fun j => ?_) x
   · simp [_q,_A]
   · simp only [_q,mem_image,_L,Fin.succ_inj];exact ⟨fun h => ⟨j,h,rfl⟩,fun ⟨k,hk,hkj⟩ => hkj ▸ hk⟩
 simp only [oL,hbij,Finset.card_image_of_injective _ (Fin.succ_injective m)]

private lemma _c6 {m : ℕ} (p:Perm (Fin m)) :
   (_u p).cycleType=p.cycleType:=by
 let f:Fin m ≃ {x:Fin (m+1) // x≠ 0} :=
   { toFun:=fun i => ⟨i.succ,Fin.succ_ne_zero i⟩
     invFun:=fun x => x.1.pred x.2
     left_inv:=fun i => Fin.pred_succ i
     right_inv:=fun x => Subtype.ext (Fin.succ_pred x.1 x.2) }
 have h:_u p=p.extendDomain f:=by
   apply Equiv.ext;intro x
   refine Fin.cases ?_ (fun i => ?_) x
   · rw [_a3]
     symm
     exact Equiv.Perm.extendDomain_apply_not_subtype p f (b:=(0:Fin (m+1))) (by simp)
   · rw [_H]
     symm
     exact Equiv.Perm.extendDomain_apply_image p f i
 rw [h,Equiv.Perm.cycleType_extendDomain f]

private lemma _D {m : ℕ} (p:Perm (Fin m)) (u a b:Fin m) :
   (_u p * swap u.succ (0:Fin (m+1))).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 let t:Perm (Fin (m+1)):=swap u.succ 0;let q:Perm (Fin (m+1)):=_u p * t
 have hq0:q 0=(p u).succ:=by simp [q,t,_H]
 have hqu:q u.succ=0:=by simp [q,t,_a3]
 have hqne : ∀ i:Fin m,i≠ u→ q i.succ=(p i).succ:=by
   intro i hi;have hne:i.succ≠ u.succ:=fun h => hi (Fin.succ_injective _ h);simp [q,t,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero i),_H]
 have hstep : ∀ i:Fin m,q.SameCycle i.succ (p i).succ:=by
   intro i
   by_cases hi:i=u
   · rw [hi];refine ⟨(2 : ℕ),?_⟩;rw [zpow_natCast,sq,Perm.mul_apply,hqu,hq0]
   · exact ⟨1,by simp [hqne i hi]⟩
 constructor
 · intro h
   by_contra hne
   have hinv : ∀ v:Fin (m+1),
       (v=0→ p.SameCycle a u) →
       (∀ i:Fin m,v=i.succ→ p.SameCycle a i) →
       (q v=0→ p.SameCycle a u)∧(∀ j:Fin m,q v=j.succ→ p.SameCycle a j):=by
     intro v
     refine Fin.cases ?_ (fun i => ?_) v
     · intro h0 _;have hau:p.SameCycle a u:=h0 rfl;rw [hq0]
       exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
         fun j hj => by rw [← Fin.succ_injective _ hj];exact hau.trans ⟨1,rfl⟩⟩
     · intro _ hs;have hai:p.SameCycle a i:=hs i rfl
       by_cases hi:i=u
       · rw [hi,hqu];exact ⟨fun _ => hi ▸ hai,fun j hj => absurd hj.symm (Fin.succ_ne_zero j)⟩
       · rw [hqne i hi]
         exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
           fun j hj => by rw [← Fin.succ_injective _ hj];exact hai.trans ⟨1,rfl⟩⟩
   have hinv_back : ∀ v:Fin (m+1),
       (v=0→ p.SameCycle a u) →
       (∀ i:Fin m,v=i.succ→ p.SameCycle a i) →
       (q⁻¹ v=0→ p.SameCycle a u)∧(∀ j:Fin m,q⁻¹ v=j.succ→ p.SameCycle a j):=by
     have hqinv0:q⁻¹ 0=u.succ:=by rw [Perm.inv_eq_iff_eq];exact hqu.symm
     have hqinvpu:q⁻¹ (p u).succ=0:=by rw [Perm.inv_eq_iff_eq];exact hq0.symm
     intro v
     refine Fin.cases ?_ (fun i => ?_) v
     · intro h0 _;rw [hqinv0]
       exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
         fun j hj => by rw [← Fin.succ_injective _ hj];exact h0 rfl⟩
     · intro _ hs;have hai:p.SameCycle a i:=hs i rfl
       by_cases hi:i=p u
       · subst hi;rw [hqinvpu]
         exact ⟨fun _ => hai.trans ⟨-1,by simp⟩,fun j hj => absurd hj.symm (Fin.succ_ne_zero j)⟩
       · have hne':p⁻¹ i≠ u:=fun heq => hi (by rw [← heq];simp)
         have hqinv:q⁻¹ i.succ=(p⁻¹ i).succ:=by
           rw [Perm.inv_eq_iff_eq];rw [hqne (p⁻¹ i) hne'];simp
         rw [hqinv]
         exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
           fun j hj => by rw [← Fin.succ_injective _ hj];exact hai.trans ⟨-1,rfl⟩⟩
   rcases h with ⟨k,hk⟩
   have hpred : ∀ n : ℤ,
       ((q ^ n) a.succ=0→ p.SameCycle a u) ∧
       (∀ j:Fin m,(q ^ n) a.succ=j.succ→ p.SameCycle a j):=by
     intro n
     induction n using Int.induction_on with
     | zero =>
       simp only [zpow_zero,Perm.coe_one,id_eq]
       exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
         fun j hj => by rw [Fin.succ_injective _ hj]⟩
     | succ n ih =>
       rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply]
       exact hinv _ ih.1 ih.2
     | pred n ih =>
       rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply]
       exact hinv_back _ ih.1 ih.2
   exact hne ((hpred k).2 b hk)
 · rintro ⟨k,hk⟩
   have hpow : ∀ n : ℤ,q.SameCycle a.succ ((p ^ n) a).succ:=by
     intro n
     induction n using Int.induction_on with
     | zero => simpa using SameCycle.refl q a.succ
     | succ n ih =>
       rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply]
       exact ih.trans (hstep ((p ^ (n : ℤ)) a))
     | pred n ih =>
       rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply]
       have hs:=hstep (p⁻¹ ((p ^ (-(n : ℤ))) a));rw [_w] at hs;exact ih.trans hs.symm
   have:=hpow k
   rwa [hk] at this

private lemma _aj {m : ℕ} (p:Perm (Fin m)) (u a b:Fin m) :
   (swap u.succ (0:Fin (m+1)) * _u p).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 have hinv_eq:(swap u.succ (0:Fin (m+1)) * _u p)⁻¹ = _u p⁻¹ * swap u.succ 0:=by
   rw [mul_inv_rev,swap_inv]
   congr 1
 rw [← _t,hinv_eq,_D,_t]

private def _a {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)):Perm (Fin (d₁ + d₂)) :=
 finSumFinEquiv.permCongr (Equiv.Perm.sumCongr p₁ p₂)

private lemma _W {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (i:Fin d₁) :
   _a p₁ p₂ (finSumFinEquiv (Sum.inl i))=finSumFinEquiv (Sum.inl (p₁ i)):=by
 simp [_a]

private lemma _a9 {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (j:Fin d₂) :
   _a p₁ p₂ (finSumFinEquiv (Sum.inr j))=finSumFinEquiv (Sum.inr (p₂ j)):=by
 simp [_a]

private lemma _bp {d₁ d₂ : ℕ} :
   _a (1:Perm (Fin d₁)) (1:Perm (Fin d₂))=1:=by
 apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
 cases s <;> simp [_a]

private lemma _b6 {d₁ d₂ : ℕ} (p₁ q₁ : Perm (Fin d₁)) (p₂ q₂ : Perm (Fin d₂)) :
   _a (p₁ * q₁) (p₂ * q₂)=_a p₁ p₂ * _a q₁ q₂ := by
 apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
 cases s <;> simp [_a]

private lemma _ap {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
   (_a p₁ p₂)⁻¹ = _a p₁⁻¹ p₂⁻¹ :=
 (eq_inv_of_mul_eq_one_right (by rw [← _b6,mul_inv_cancel,mul_inv_cancel,_bp])).symm

private lemma _b1 {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (k : ℤ) (i:Fin d₁) :
   (_a p₁ p₂ ^ k) (finSumFinEquiv (Sum.inl i))=finSumFinEquiv (Sum.inl ((p₁ ^ k) i)):=by
 induction k using Int.induction_on generalizing i with
 | zero => simp
 | succ n ih =>
   rw [zpow_add,zpow_one,Perm.mul_apply,_W,ih,zpow_add,zpow_one,Perm.mul_apply]
 | pred n ih =>
   rw [show -(n : ℤ) - 1 = -(n : ℤ)+(-1) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,
     _ap,_W,ih,zpow_add,zpow_neg_one,Perm.mul_apply]

private lemma _bx {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (k : ℤ) (j:Fin d₂) :
   (_a p₁ p₂ ^ k) (finSumFinEquiv (Sum.inr j))=finSumFinEquiv (Sum.inr ((p₂ ^ k) j)):=by
 induction k using Int.induction_on generalizing j with
 | zero => simp
 | succ n ih =>
   rw [zpow_add,zpow_one,Perm.mul_apply,_a9,ih,zpow_add,zpow_one,Perm.mul_apply]
 | pred n ih =>
   rw [show -(n : ℤ) - 1 = -(n : ℤ)+(-1) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,
     _ap,_a9,ih,zpow_add,zpow_neg_one,Perm.mul_apply]

private lemma _aV {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a b:Fin d₁) :
   (_a p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔
     p₁.SameCycle a b:=by
 constructor
 · rintro ⟨k,hk⟩
   rw [_b1] at hk;have:=finSumFinEquiv.injective hk;exact ⟨k,Sum.inl.inj this⟩
 · rintro ⟨k,rfl⟩
   exact ⟨k,_b1 p₁ p₂ k a⟩

private lemma _aW {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a b:Fin d₂) :
   (_a p₁ p₂).SameCycle (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr b)) ↔
     p₂.SameCycle a b:=by
 constructor
 · rintro ⟨k,hk⟩
   rw [_bx] at hk;have:=finSumFinEquiv.injective hk;exact ⟨k,Sum.inr.inj this⟩
 · rintro ⟨k,rfl⟩
   exact ⟨k,_bx p₁ p₂ k a⟩

private lemma _k {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a:Fin d₁) (b:Fin d₂) :
   ¬ (_a p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inr b)):=by
 rintro ⟨k,hk⟩
 rw [_b1] at hk;have:=finSumFinEquiv.injective hk;exact Sum.inl_ne_inr this

private lemma _I {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (a:Fin d₁) :
   oL (_a p₁ p₂) (finSumFinEquiv (Sum.inl a))=oL p₁ a:=by
 classical
 have h:_U (_a p₁ p₂) (finSumFinEquiv (Sum.inl a)) =
     (_U p₁ a).image (fun i => finSumFinEquiv (Sum.inl i)):=by
   ext x
   obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl i =>
     simp only [_q,mem_image,_aV];constructor
     · intro hi;exact ⟨i,hi,rfl⟩
     · rintro ⟨j,hj,hjeq⟩
       have:=Sum.inl.inj (finSumFinEquiv.injective hjeq);exact this ▸ hj
   | inr j =>
     simp only [_q,mem_image];constructor
     · intro hsc;exact absurd hsc (_k p₁ p₂ a j)
     · rintro ⟨_,_,heq⟩;exact absurd (finSumFinEquiv.injective heq) Sum.inl_ne_inr
 rw [oL,oL,h,Finset.card_image_of_injective];intro i j hij;exact Sum.inl.inj (finSumFinEquiv.injective hij)

private lemma _a1 {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (b:Fin d₂) :
   oL (_a p₁ p₂) (finSumFinEquiv (Sum.inr b))=oL p₂ b:=by
 classical
 have h:_U (_a p₁ p₂) (finSumFinEquiv (Sum.inr b)) =
     (_U p₂ b).image (fun j => finSumFinEquiv (Sum.inr j)):=by
   ext x
   obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl i =>
     simp only [_q,mem_image];constructor
     · intro hsc;exact absurd hsc.symm (_k p₁ p₂ i b)
     · rintro ⟨_,_,heq⟩;exact absurd (finSumFinEquiv.injective heq) Sum.inr_ne_inl
   | inr j =>
     simp only [_q,mem_image,_aW];constructor
     · intro hj;exact ⟨j,hj,rfl⟩
     · rintro ⟨k,hk,hkeq⟩
       have:=Sum.inr.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
 rw [oL,oL,h,Finset.card_image_of_injective];intro i j hij;exact Sum.inr.inj (finSumFinEquiv.injective hij)

private lemma _bi {d : ℕ} (p q:Perm (Fin d)) :
   fullCycleType (q * p * q⁻¹)=fullCycleType p:=by
 simp [fullCycleType]

private lemma _m {d : ℕ} (p:Perm (Fin d)) :
   fullCycleType p⁻¹ = fullCycleType p:=by
 simp [fullCycleType]

private lemma _c3 {d d' : ℕ} (h:d=d') {a b c:Multiset ℕ}
   (hr : ∃ x y z:Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z) :
   ∃ x y z:Perm (Fin d'),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 subst h;exact hr

private lemma _r {d : ℕ} {x y z:Perm (Fin d)} (hxyz:x * y * z=1) :
   Transitive x y z ↔ ∀ i j:Fin d,∃ g ∈ Subgroup.closure ({y,z}:Set (Perm (Fin d))),g i=j:=by
 have heq:Subgroup.closure ({x,y,z}:Set (Perm (Fin d))) =
     Subgroup.closure ({y,z}:Set (Perm (Fin d))):=by
   apply le_antisymm
   · rw [closure_le];intro u hu;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu;rcases hu with rfl | rfl | rfl
     · have hx:u=(y * z)⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using hxyz)
       rw [hx]
       exact Subgroup.inv_mem _ (Subgroup.mul_mem _
         (subset_closure (by simp)) (subset_closure (by simp)))
     · exact subset_closure (by simp)
     · exact subset_closure (by simp)
   · exact Subgroup.closure_mono (by intro u hu;rcases hu with rfl | rfl <;> simp)
 change (∀ i j:Fin d,∃ g ∈ Subgroup.closure ({x,y,z}:Set (Perm (Fin d))),g i=j)↔_;rw [heq]

private lemma _aF {d : ℕ} {x y z:Perm (Fin d)} (hxyz:x * y * z=1) :
   Transitive x y z ↔
     ∀ i j:Fin d,∃ g ∈ Subgroup.closure ({x,y}:Set (Perm (Fin d))),g i=j:=by
 have heq:Subgroup.closure ({x,y,z}:Set (Perm (Fin d))) =
     Subgroup.closure ({x,y}:Set (Perm (Fin d))):=by
   apply le_antisymm
   · rw [closure_le];intro g hg;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg;rcases hg with hg | hg | hg
     · rw [hg];exact subset_closure (by simp)
     · rw [hg];exact subset_closure (by simp)
     · rw [hg];have hz:z=(x * y)⁻¹ := eq_inv_of_mul_eq_one_right hxyz;rw [hz]
       exact Subgroup.inv_mem _ (Subgroup.mul_mem _
         (subset_closure (by simp)) (subset_closure (by simp)))
   · exact Subgroup.closure_mono (by
       intro g hg;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg ⊢;tauto)
 simp only [OMA.S_aist_zieve_conjecture_three_branch_points.Transitive,heq]

private lemma _bU {d : ℕ} {a b c:Multiset ℕ}
   (h : ∃ x y z:Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z) :
   ∃ x y z:Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=c∧fullCycleType z=b ∧
     x * y * z=1∧Transitive x y z:=by
 rcases h with ⟨x,y,z,hx,hy,hz,hxyz,htr⟩
 refine ⟨x⁻¹,z⁻¹,y⁻¹,by rw [_m,hx],by rw [_m,hz],
   by rw [_m,hy],?_,?_⟩
 · have h1:y * z=x⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz)
   have h2:z⁻¹ * y⁻¹ = x:=by
     have:=congrArg Inv.inv h1;simpa [mul_inv_rev] using this
   rw [mul_assoc,h2,inv_mul_cancel]
 · intro i j;rcases htr i j with ⟨g,hg,hgj⟩;refine ⟨g,?_,hgj⟩
   have hsub:Subgroup.closure ({x,y,z}:Set (Perm (Fin d))) ≤
       Subgroup.closure ({x⁻¹,z⁻¹,y⁻¹}:Set (Perm (Fin d))):=by
     rw [closure_le];intro u hu;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu;rcases hu with rfl | rfl | rfl
     · simpa using Subgroup.inv_mem _
         (subset_closure (by simp:u⁻¹ ∈ ({u⁻¹,z⁻¹,y⁻¹}:Set (Perm (Fin d)))))
     · simpa using Subgroup.inv_mem _
         (subset_closure (by simp:u⁻¹ ∈ ({x⁻¹,z⁻¹,u⁻¹}:Set (Perm (Fin d)))))
     · simpa using Subgroup.inv_mem _
         (subset_closure (by simp:u⁻¹ ∈ ({x⁻¹,u⁻¹,y⁻¹}:Set (Perm (Fin d)))))
   exact hsub hg

private lemma _ah {d : ℕ} (p:Perm (Fin d)) {a b:Fin d}
   (hab : ¬ p.SameCycle a b) :
   fullCycleType (swap a b * p)+{oL p a,oL p b}=fullCycleType p+{oL p a+oL p b}:=by
 classical
 let q:=swap a b * p;have hne:a≠ b:=fun h => hab (h ▸ SameCycle.refl p a);let ca:=p.cycleOf a;let cb:=p.cycleOf b;let qa:=q.cycleOf a;let r:=p * ca⁻¹ * cb⁻¹
 have hca_inv : ∀ x,p.SameCycle a x→ ca⁻¹ x=p⁻¹ x:=by
   intro x hx;rw [inv_eq_iff_eq];have h1:p.SameCycle a (p⁻¹ x):=sameCycle_symm_apply_right.mpr hx;rw [h1.cycleOf_apply,_w p]
 have hca_inv_not : ∀ x,¬ p.SameCycle a x→ ca⁻¹ x=x:=by
   intro x hx;rw [inv_eq_iff_eq];exact (cycleOf_apply_of_not_sameCycle hx).symm
 have hcb_inv : ∀ x,p.SameCycle b x→ cb⁻¹ x=p⁻¹ x:=by
   intro x hx;rw [inv_eq_iff_eq];have h1:p.SameCycle b (p⁻¹ x):=sameCycle_symm_apply_right.mpr hx;rw [h1.cycleOf_apply,_w p]
 have hcb_inv_not : ∀ x,¬ p.SameCycle b x→ cb⁻¹ x=x:=by
   intro x hx;rw [inv_eq_iff_eq];exact (cycleOf_apply_of_not_sameCycle hx).symm
 have hdisj_ab:ca.Disjoint cb:=by
   intro x
   by_cases hx:p.SameCycle a x
   · right;exact cycleOf_apply_of_not_sameCycle (fun h => hab (hx.trans h.symm))
   · left;exact cycleOf_apply_of_not_sameCycle hx
 have hr_a : ∀ x,p.SameCycle a x→ r x=x:=by
   intro x hx;have hnb : ¬ p.SameCycle b x:=fun h => hab (hx.trans h.symm);change p (ca⁻¹ (cb⁻¹ x))=x;rw [hcb_inv_not x hnb,hca_inv x hx,_w p]
 have hr_b : ∀ x,p.SameCycle b x→ r x=x:=by
   intro x hx;have hna : ¬ p.SameCycle a x:=fun h => hab (h.trans hx.symm);have hna' : ¬ p.SameCycle a (p⁻¹ x):=fun h => hna (sameCycle_symm_apply_right.mp h);change p (ca⁻¹ (cb⁻¹ x))=x;rw [hcb_inv x hx,hca_inv_not (p⁻¹ x) hna',_w p]
 have hdisj_ra:r.Disjoint ca:=by
   intro x
   by_cases hx:p.SameCycle a x
   · exact Or.inl (hr_a x hx)
   · exact Or.inr (cycleOf_apply_of_not_sameCycle hx)
 have hdisj_rb:r.Disjoint cb:=by
   intro x
   by_cases hx:p.SameCycle b x
   · exact Or.inl (hr_b x hx)
   · exact Or.inr (cycleOf_apply_of_not_sameCycle hx)
 have hp_eq:p=ca * cb * r:=by
   have h1:ca * cb=cb * ca:=hdisj_ab.commute;have h2:r * ca=ca * r:=hdisj_ra.commute;have h3:r * cb=cb * r:=hdisj_rb.commute;have h4:ca * cb⁻¹ = cb⁻¹ * ca:=hdisj_ab.inv_right.commute
   calc p=p * (ca⁻¹ * ca) * (cb⁻¹ * cb):=by simp
     _=(p * ca⁻¹ * cb⁻¹) * cb * ca:=by
       calc p * (ca⁻¹ * ca) * (cb⁻¹ * cb)
         = p * ca⁻¹ * (ca * cb⁻¹) * cb:=by simp [mul_assoc]
         _=p * ca⁻¹ * (cb⁻¹ * ca) * cb:=by rw [h4]
         _=(p * ca⁻¹ * cb⁻¹) * (ca * cb):=by simp [mul_assoc]
         _=(p * ca⁻¹ * cb⁻¹) * (cb * ca):=by rw [h1]
         _=(p * ca⁻¹ * cb⁻¹) * cb * ca:=by simp [mul_assoc]
     _=r * cb * ca:=rfl
     _=cb * r * ca:=by rw [h3]
     _=cb * (r * ca):=by rw [mul_assoc]
     _=cb * (ca * r):=by rw [h2]
     _=(cb * ca) * r:=by rw [← mul_assoc]
     _=(ca * cb) * r:=by rw [h1]
 have horb_q:_U q a=_U p a ∪ _U p b:=by
   ext x
   simp only [_q,mem_union];exact _x p hab x
 have hqa_ne:q a≠ a:=by
   intro h;have hqab:q.SameCycle a b:=(_x p hab b).mpr (Or.inr (SameCycle.refl p b));exact hne (hqab.eq_of_left h)
 have hqa_cyc:qa.IsCycle:=isCycle_cycleOf q hqa_ne
 have hqa_card:qa.support.card=oL p a+oL p b:=by
   rw [← _am hqa_ne,horb_q,
     Finset.card_union_of_disjoint (_b7 hab)]
   rfl
 have hdisj_qar:qa.Disjoint r:=by
   intro x
   by_cases hx:p.SameCycle a x∨p.SameCycle b x
   · rcases hx with ha | hb
     · exact Or.inr (hr_a x ha)
     · exact Or.inr (hr_b x hb)
   · left;exact cycleOf_apply_of_not_sameCycle (fun h => hx ((_x p hab x).mp h))
 have hq_eq:q=qa * r:=by
   apply Equiv.ext;intro x
   by_cases hx:p.SameCycle a x∨p.SameCycle b x
   · have hrx:r x=x:=by rcases hx with ha | hb;exact hr_a x ha;exact hr_b x hb
     have hqx:q.SameCycle a x:=(_x p hab x).mpr hx;change q x=qa (r x);rw [hrx,hqx.cycleOf_apply]
   · push Not at hx
     have hrx:r x=p x:=by
       change p (ca⁻¹ (cb⁻¹ x))=p x;rw [hcb_inv_not x hx.2,hca_inv_not x hx.1]
     have hnq : ¬ q.SameCycle a (p x):=fun h => by
       rcases (_x p hab (p x)).mp h with h1 | h2
       · exact hx.1 (sameCycle_apply_right.mp h1)
       · exact hx.2 (sameCycle_apply_right.mp h2)
     have hqapx:qa (p x)=p x:=cycleOf_apply_of_not_sameCycle hnq
     have hqx:q x=p x:=by
       change swap a b (p x)=p x;apply swap_apply_of_ne_of_ne
       · intro h;exact hx.1 (sameCycle_apply_right.mp (h ▸ SameCycle.refl p a))
       · intro h;exact hx.2 (sameCycle_apply_right.mp (h ▸ SameCycle.refl p b))
     change q x=qa (r x);rw [hrx,hqapx,hqx]
 have hq_ct:q.cycleType={oL p a+oL p b}+r.cycleType:=by
   rw [hq_eq,hdisj_qar.cycleType_mul,hqa_cyc.cycleType,hqa_card]
 have hp_ct:p.cycleType=ca.cycleType+cb.cycleType+r.cycleType:=by
   have hdisj_abr:(ca * cb).Disjoint r:=hdisj_ra.symm.mul_left hdisj_rb.symm;rw [hp_eq,hdisj_abr.cycleType_mul,hdisj_ab.cycleType_mul]
 have hunit : ∀ u:Fin d,
     (p.cycleOf u).cycleType+(if p u=u then {1} else 0)={oL p u} ∧
     (p.cycleOf u).cycleType.sum+(if p u=u then 1 else 0)=oL p u:=by
   intro u
   by_cases hu:p u=u
   · have h1:p.cycleOf u=1:=(cycleOf_eq_one_iff p).mpr hu;have h2:oL p u=1:=(_ad p u).mpr hu;simp [hu,h1,h2]
   · have h1:(p.cycleOf u).IsCycle:=isCycle_cycleOf p hu;have h2:oL p u=(p.cycleOf u).support.card:=_aN hu;simp [hu,h1.cycleType,h2]
 have hua:=hunit a;have hub:=hunit b;have hqle:=_aw q;have hple:=_aw p
 have hfix_cnt:(if p a=a then 1 else 0)+(if p b=b then 1 else 0) +
     (d - q.cycleType.sum)=d - p.cycleType.sum:=by
   have h1:q.cycleType.sum=oL p a+oL p b+r.cycleType.sum:=by rw [hq_ct];simp
   have h2:p.cycleType.sum=ca.cycleType.sum+cb.cycleType.sum+r.cycleType.sum:=by
     rw [hp_ct];simp [add_assoc]
   have h3:ca.cycleType.sum+(if p a=a then 1 else 0)=oL p a:=hua.2;have h4:cb.cycleType.sum+(if p b=b then 1 else 0)=oL p b:=hub.2;omega
 have hrep:Multiset.replicate (d - p.cycleType.sum) 1 =
     (if p a=a then {1} else 0)+(if p b=b then {1} else 0) +
     Multiset.replicate (d - q.cycleType.sum) 1:=by
   rw [← hfix_cnt,replicate_add,replicate_add]
   congr 1;congr 1
   · split_ifs <;> simp
   · split_ifs <;> simp
 change q.cycleType+Multiset.replicate (d - q.cycleType.sum) 1+{oL p a,oL p b} =
   p.cycleType+Multiset.replicate (d - p.cycleType.sum) 1+{oL p a+oL p b}
 rw [hrep,hq_ct,hp_ct];have hpair:({oL p a,oL p b}:Multiset ℕ)={oL p a}+{oL p b}:=rfl;rw [hpair,← hua.1,← hub.1];simp only [ca,cb];abel

private lemma _Q {d : ℕ} (p:Perm (Fin d)) {a b:Fin d}
   (hab : ¬ p.SameCycle a b) :
   fullCycleType (p * swap a b)+{oL p a,oL p b}=fullCycleType p+{oL p a+oL p b}:=by
 have h:p * swap a b=p * (swap a b * p) * p⁻¹ := by group
 rw [h,_bi];exact _ah p hab

private lemma _aR {m : ℕ} {p:Perm (Fin m)}
   (hp:fullCycleType p={m}) (u:Fin m):oL p u=m:=by
 have hpos:0 < m:=Fin.pos u
 by_cases hm1:m=1
 · subst hm1;have hpu:p u=u:=Subsingleton.elim _ _;exact (_ad p u).mpr hpu
 · have h2:2≤ m:=by omega
   have hct:p.cycleType={m}:=by
     have h1 : ∀ k ∈ p.cycleType,2≤ k:=fun k hk => two_le_of_mem_cycleType hk
     have hsub:p.cycleType≤ fullCycleType p:=by simp [fullCycleType]
     rw [hp] at hsub;rcases Multiset.le_singleton.mp hsub with h0 | hfull
     · exfalso
       have hsum:(fullCycleType p).sum=m:=by rw [hp];simp
       have hcard:(fullCycleType p).card=1:=by rw [hp];simp
       simp only [fullCycleType,h0,zero_add,sum_zero,Nat.sub_zero,
         card_replicate] at hcard
       omega
     · exact hfull
   have hsupp:p.support.card=m:=by
     rw [← sum_cycleType,hct];simp
   have hsu:p.support=Finset.univ:=Finset.eq_univ_of_card _ (by simpa using hsupp)
   have hne:p u≠ u:=mem_support.mp (hsu ▸ mem_univ u)
   have hcyc:p.IsCycle:=by
     rw [← Equiv.Perm.card_cycleType_eq_one,hct];simp
   have horb:_U p u=Finset.univ:=by
     ext x
     simp only [_q,mem_univ,iff_true];exact hcyc.sameCycle hne (mem_support.mp (hsu ▸ mem_univ x))
   simp [oL,horb]

private lemma _aa {m : ℕ} (p:Perm (Fin m)) :
   fullCycleType (_u p)=fullCycleType p+{1}:=by
 have hle:=_aw p;simp only [fullCycleType,_c6]
 have hsub:m+1 - p.cycleType.sum=(m - p.cycleType.sum)+1:=by omega
 rw [hsub,replicate_add,Multiset.replicate_one,add_assoc]

private lemma _B {d : ℕ} (p:Perm (Fin d)) (m : ℕ) :
   m * (fullCycleType p).count m=(Finset.univ.filter (fun u:Fin d => oL p u=m)).card:=by
 classical
 rcases m with _ | _ | m'
 · rw [zero_mul,eq_comm,Finset.card_eq_zero,Finset.filter_eq_empty_iff];intro u _;exact (_cb p u).ne'
 · change 1 * (fullCycleType p).count 1=(Finset.univ.filter (fun u:Fin d => oL p u=1)).card
   have hct:(fullCycleType p).count 1=d - p.cycleType.sum:=by
     simp only [fullCycleType,count_add,Multiset.count_replicate_self]
     have h0:p.cycleType.count 1=0:=count_eq_zero.mpr (fun h => by
       have:=p.two_le_of_mem_cycleType h;omega)
     omega
   rw [one_mul,hct,Perm.sum_cycleType]
   have hfilt:Finset.univ.filter (fun u:Fin d => oL p u=1)=Finset.univ \ p.support:=by
     ext u;simp [_ad,Perm.mem_support]
   rw [hfilt,Finset.card_sdiff,Finset.inter_univ,card_univ,Fintype.card_fin]
 · set k:=m'+2
   have hct:(fullCycleType p).count k=(p.cycleFactorsFinset.filter (fun c => c.support.card=k)).card:=by
     have hne1:1≠ k:=by omega
     simp only [fullCycleType,count_add,Multiset.count_replicate,hne1,↓reduceIte,add_zero];rw [Perm.cycleType_def,_aP];rfl
   rw [hct];let S:=p.cycleFactorsFinset.filter (fun c => c.support.card=k)
   have hbi:Finset.univ.filter (fun u:Fin d => oL p u=k)=S.biUnion (fun c => c.support):=by
     ext u
     simp only [mem_filter,mem_univ,true_and,Finset.mem_biUnion,S];constructor
     · intro ho
       have hu_ne:p u≠ u:=fun hfix => by rw [(_ad p u).mpr hfix] at ho;omega
       have hcy:p.cycleOf u ∈ p.cycleFactorsFinset :=
         p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hu_ne)
       refine ⟨p.cycleOf u,⟨hcy,?_⟩,?_⟩
       · rw [← _aN hu_ne];exact ho
       · rw [Perm.mem_support,Perm.cycleOf_apply_self];exact hu_ne
     · rintro ⟨c,⟨hc_mem,hc_card⟩,hu_in⟩
       have hcu:c u=p u:=(p.mem_cycleFactorsFinset_iff.mp hc_mem).2 u hu_in
       have hu_ne:p u≠ u:=by rw [← hcu];exact Perm.mem_support.mp hu_in
       have hc_eq:p.cycleOf u=c:=by
         have h1:p.cycleOf u ∈ p.cycleFactorsFinset :=
           p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hu_ne)
         by_contra hne
         have hd:=p.cycleFactorsFinset_pairwise_disjoint h1 hc_mem hne u;rcases hd with h0 | h0
         · rw [Perm.cycleOf_apply_self] at h0;exact hu_ne h0
         · exact Perm.mem_support.mp hu_in h0
       rw [_aN hu_ne,hc_eq,hc_card]
   rw [hbi,Finset.card_biUnion]
   · calc k * S.card = ∑ _c ∈ S,k:=by rw [Finset.sum_const,smul_eq_mul,mul_comm]
       _ = ∑ c ∈ S,c.support.card:=sum_congr rfl (fun c hc => (mem_filter.mp hc).2.symm)
   · intro c1 hc1 c2 hc2 hne;have hd:=p.cycleFactorsFinset_pairwise_disjoint (mem_filter.mp hc1).1 (mem_filter.mp hc2).1 hne;exact hd.disjoint_support

private lemma _i {d m : ℕ} {p:Perm (Fin d)}
   (hm:m ∈ fullCycleType p) : ∃ u:Fin d,oL p u=m:=by
 classical
 have hpos:0 < (fullCycleType p).count m:=Multiset.count_pos.mpr hm
 have hm_pos:0 < m:=by
   by_contra h0
   have hm0:m=0:=by omega
   subst hm0;simp only [fullCycleType,mem_add,mem_replicate] at hm;rcases hm with h | ⟨_,h⟩
   · have:=p.two_le_of_mem_cycleType h;omega
   · omega
 have hcard:0 < (Finset.univ.filter (fun u:Fin d => oL p u=m)).card:=by
   rw [← _B];exact Nat.mul_pos hm_pos hpos
 rcases Finset.card_pos.mp hcard with ⟨u,hu⟩;exact ⟨u,(mem_filter.mp hu).2⟩

private lemma _bK {d : ℕ} (p:Perm (Fin d)) (u:Fin d) :
   oL p u ∈ fullCycleType p:=by
 classical
 rw [← Multiset.count_pos];have h1:=_B p (oL p u)
 have hmem:u ∈ Finset.univ.filter (fun v:Fin d => oL p v=oL p u):=by simp
 have hpos:0 < (Finset.univ.filter (fun v:Fin d => oL p v=oL p u)).card :=
   Finset.card_pos.mpr ⟨u,hmem⟩
 rw [← h1] at hpos;exact Nat.pos_of_mul_pos_left hpos

private lemma _F {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
   fullCycleType (_a p₁ p₂)=fullCycleType p₁ + fullCycleType p₂ := by
 classical
 ext m
 by_cases hm:m=0
 · subst hm
   have h0 : ∀ {d : ℕ} (p:Perm (Fin d)),(fullCycleType p).count 0=0:=fun p =>
     count_eq_zero.mpr (fun hmem => by
       simp only [fullCycleType,mem_add,mem_replicate] at hmem;rcases hmem with hct | ⟨_,h1⟩
       · have:=two_le_of_mem_cycleType hct;omega
       · omega)
   rw [count_add,h0,h0,h0]
 · have hm_pos:0 < m:=Nat.pos_of_ne_zero hm;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [count_add,mul_add,_B,_B,_B]
   have hpart:(Finset.univ.filter (fun x:Fin (d₁ + d₂) => oL (_a p₁ p₂) x=m)) =
       (Finset.univ.filter (fun i:Fin d₁ => oL p₁ i=m)).image (fun i => finSumFinEquiv (Sum.inl i)) ∪
       (Finset.univ.filter (fun j:Fin d₂ => oL p₂ j=m)).image (fun j => finSumFinEquiv (Sum.inr j)):=by
     ext x
     obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
     cases s with
     | inl i =>
       simp only [mem_filter,mem_univ,true_and,mem_union,
         mem_image,_I]
       constructor
       · intro hi;left;exact ⟨i,hi,rfl⟩
       · rintro (⟨k,hk,hkeq⟩ | ⟨k,_,hkeq⟩)
         · have:=Sum.inl.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
         · exact absurd (finSumFinEquiv.injective hkeq) Sum.inr_ne_inl
     | inr j =>
       simp only [mem_filter,mem_univ,true_and,mem_union,
         mem_image,_a1]
       constructor
       · intro hj;right;exact ⟨j,hj,rfl⟩
       · rintro (⟨k,_,hkeq⟩ | ⟨k,hk,hkeq⟩)
         · exact absurd (finSumFinEquiv.injective hkeq) Sum.inl_ne_inr
         · have:=Sum.inr.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
   have hdisj:Disjoint
       ((Finset.univ.filter (fun i:Fin d₁ => oL p₁ i=m)).image (fun i => finSumFinEquiv (Sum.inl i)))
       ((Finset.univ.filter (fun j:Fin d₂ => oL p₂ j=m)).image (fun j => finSumFinEquiv (Sum.inr j))):=by
     rw [disjoint_left];intro x hx1 hx2;rcases mem_image.mp hx1 with ⟨i,_,rfl⟩;rcases mem_image.mp hx2 with ⟨j,_,heq⟩;exact Sum.inr_ne_inl (finSumFinEquiv.injective heq)
   rw [hpart,Finset.card_union_of_disjoint hdisj,
     Finset.card_image_of_injective _ (fun a b h => Sum.inl.inj (finSumFinEquiv.injective h)),
     Finset.card_image_of_injective _ (fun a b h => Sum.inr.inj (finSumFinEquiv.injective h))]

private lemma _b0 {d₁ d₂ : ℕ}
   {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
   (u₁ : Fin d₁) (u₂ : Fin d₂) :
   let i₁ := finSumFinEquiv (Sum.inl u₁);let i₂ := finSumFinEquiv (Sum.inr u₂);let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁));let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
   (_a x₁ x₂ * swap j₁ j₂) * (_a y₁ y₂ * swap i₁ i₂) * _a z₁ z₂ = 1:=by
 intro i₁ i₂ j₁ j₂
 have hcomm:swap j₁ j₂ * _a y₁ y₂ = _a y₁ y₂ * swap i₁ i₂ := by
   apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl a =>
     simp only [Perm.mul_apply,_W]
     by_cases ha:a=u₁
     · subst ha;have h1:swap i₁ i₂ (finSumFinEquiv (Sum.inl a))=i₂ := swap_apply_left i₁ i₂;have h2:swap j₁ j₂ (finSumFinEquiv (Sum.inl (y₁ a)))=j₂ := swap_apply_left j₁ j₂;rw [h1,h2];exact (_a9 y₁ y₂ u₂).symm
     · have hne1:finSumFinEquiv (Sum.inl a)≠ i₁ := fun h => ha (Sum.inl.inj (finSumFinEquiv.injective h));have hne2:finSumFinEquiv (Sum.inl a)≠ i₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
       have hne3:finSumFinEquiv (Sum.inl (y₁ a))≠ j₁ := fun h =>
         ha (y₁.injective (Sum.inl.inj (finSumFinEquiv.injective h)))
       have hne4:finSumFinEquiv (Sum.inl (y₁ a))≠ j₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h);rw [swap_apply_of_ne_of_ne hne1 hne2,swap_apply_of_ne_of_ne hne3 hne4,_W]
   | inr b =>
     simp only [Perm.mul_apply,_a9]
     by_cases hb:b=u₂
     · subst hb;have h1:swap i₁ i₂ (finSumFinEquiv (Sum.inr b))=i₁ := swap_apply_right i₁ i₂;have h2:swap j₁ j₂ (finSumFinEquiv (Sum.inr (y₂ b)))=j₁ := swap_apply_right j₁ j₂;rw [h1,h2];exact (_W y₁ y₂ u₁).symm
     · have hne1:finSumFinEquiv (Sum.inr b)≠ i₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h);have hne2:finSumFinEquiv (Sum.inr b)≠ i₂ := fun h => hb (Sum.inr.inj (finSumFinEquiv.injective h));have hne3:finSumFinEquiv (Sum.inr (y₂ b))≠ j₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h)
       have hne4:finSumFinEquiv (Sum.inr (y₂ b))≠ j₂ := fun h =>
         hb (y₂.injective (Sum.inr.inj (finSumFinEquiv.injective h)))
       rw [swap_apply_of_ne_of_ne hne1 hne2,swap_apply_of_ne_of_ne hne3 hne4,_a9]
 calc (_a x₁ x₂ * swap j₁ j₂) * (_a y₁ y₂ * swap i₁ i₂) * _a z₁ z₂
     = _a x₁ x₂ * (swap j₁ j₂ * _a y₁ y₂) * swap i₁ i₂ * _a z₁ z₂ := by group
   _=_a x₁ x₂ * (_a y₁ y₂ * swap i₁ i₂) * swap i₁ i₂ * _a z₁ z₂ := by rw [hcomm]
   _=_a x₁ x₂ * _a y₁ y₂ * (swap i₁ i₂ * swap i₁ i₂) * _a z₁ z₂ := by group
   _=_a x₁ x₂ * _a y₁ y₂ * _a z₁ z₂ := by rw [swap_mul_self,mul_one]
   _=_a (x₁ * y₁ * z₁) (x₂ * y₂ * z₂):=by rw [_b6,_b6]
   _=1:=by rw [hxyz₁,hxyz₂,_bp]

private lemma _aO {d₁ d₂ : ℕ}
   {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
   (htr₁ : Transitive x₁ y₁ z₁) (htr₂ : Transitive x₂ y₂ z₂)
   (u₁ : Fin d₁) (u₂ : Fin d₂) :
   let i₁ := finSumFinEquiv (Sum.inl u₁);let i₂ := finSumFinEquiv (Sum.inr u₂);let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁));let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
   Transitive (_a x₁ x₂ * swap j₁ j₂) (_a y₁ y₂ * swap i₁ i₂) (_a z₁ z₂):=by
 intro i₁ i₂ j₁ j₂;have hxyz':=_b0 hxyz₁ hxyz₂ u₁ u₂;rw [_r hxyz'];set y':=_a y₁ y₂ * swap i₁ i₂;set z':=_a z₁ z₂;set G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (d₁ + d₂))))
 have hy'_mem:y' ∈ G:=subset_closure (by simp)
 have hz'_mem:z' ∈ G:=subset_closure (by simp)
 have hnot : ¬ (_a y₁ y₂).SameCycle i₁ i₂ := _k y₁ y₂ u₁ u₂
 have hstep_y : ∀ a b:Fin (d₁ + d₂),(_a y₁ y₂).SameCycle a b→ ∃ g ∈ G,g a=b:=by
   intro a b hab
   have hsc:y'.SameCycle a b:=by
     by_cases ha1:(_a y₁ y₂).SameCycle i₁ a
     · have hb1:(_a y₁ y₂).SameCycle i₁ b:=ha1.trans hab;have h1:=(_o (_a y₁ y₂) hnot a).mpr (Or.inl ha1);have h2:=(_o (_a y₁ y₂) hnot b).mpr (Or.inl hb1);exact h1.symm.trans h2
     · by_cases ha2:(_a y₁ y₂).SameCycle i₂ a
       · have hb2:(_a y₁ y₂).SameCycle i₂ b:=ha2.trans hab;have h1:=(_o (_a y₁ y₂) hnot a).mpr (Or.inr ha2);have h2:=(_o (_a y₁ y₂) hnot b).mpr (Or.inr hb2);exact h1.symm.trans h2
       · exact (_a2 (_a y₁ y₂) ha1 ha2).mpr hab
   rcases hsc with ⟨k,hk⟩;exact ⟨y' ^ k,zpow_mem G hy'_mem k,hk⟩
 have hreach_inl : ∀ a b:Fin d₁,
     ∃ g ∈ G,g (finSumFinEquiv (Sum.inl a))=finSumFinEquiv (Sum.inl b):=by
   intro a b;have h1:=(_r hxyz₁).mp htr₁ a b;rcases h1 with ⟨g₁,hg₁,rfl⟩
   induction hg₁ using closure_induction generalizing a with
   | mem x hx =>
     simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx;rcases hx with hxy | hxz
     · rw [hxy];exact hstep_y _ _ ((_aV y₁ y₂ a (y₁ a)).mpr ⟨1,by simp⟩)
     · rw [hxz];exact ⟨z',hz'_mem,_W z₁ z₂ a⟩
   | one => exact ⟨1,Subgroup.one_mem G,rfl⟩
   | mul x₁ x₂ _ _ ih1 ih2 =>
     rcases ih2 a with ⟨g2,hg2,heq2⟩;rcases ih1 (x₂ a) with ⟨g1,hg1,heq1⟩
     exact ⟨g1 * g2,Subgroup.mul_mem G hg1 hg2,by rw [Perm.mul_apply,heq2,heq1];rfl⟩
   | inv x _ ih =>
     rcases ih (x⁻¹ a) with ⟨g,hg,heq⟩;rw [_w] at heq;exact ⟨g⁻¹,Subgroup.inv_mem G hg,(Perm.inv_eq_iff_eq).mpr heq.symm⟩
 have hreach_inr : ∀ a b:Fin d₂,
     ∃ g ∈ G,g (finSumFinEquiv (Sum.inr a))=finSumFinEquiv (Sum.inr b):=by
   intro a b;have h2:=(_r hxyz₂).mp htr₂ a b;rcases h2 with ⟨g₂,hg₂,rfl⟩
   induction hg₂ using closure_induction generalizing a with
   | mem x hx =>
     simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx;rcases hx with hxy | hxz
     · rw [hxy];exact hstep_y _ _ ((_aW y₁ y₂ a (y₂ a)).mpr ⟨1,by simp⟩)
     · rw [hxz];exact ⟨z',hz'_mem,_a9 z₁ z₂ a⟩
   | one => exact ⟨1,Subgroup.one_mem G,rfl⟩
   | mul x₁ x₂ _ _ ih1 ih2 =>
     rcases ih2 a with ⟨g2,hg2,heq2⟩;rcases ih1 (x₂ a) with ⟨g1,hg1,heq1⟩
     exact ⟨g1 * g2,Subgroup.mul_mem G hg1 hg2,by rw [Perm.mul_apply,heq2,heq1];rfl⟩
   | inv x _ ih =>
     rcases ih (x⁻¹ a) with ⟨g,hg,heq⟩;rw [_w] at heq;exact ⟨g⁻¹,Subgroup.inv_mem G hg,(Perm.inv_eq_iff_eq).mpr heq.symm⟩
 have hbridge : ∃ g ∈ G,g i₁ = finSumFinEquiv (Sum.inr (y₂ u₂)):=by
   refine ⟨y',hy'_mem,?_⟩;change _a y₁ y₂ (swap i₁ i₂ i₁)=finSumFinEquiv (Sum.inr (y₂ u₂));rw [swap_apply_left,_a9]
 intro p q;obtain ⟨sp,rfl⟩:=finSumFinEquiv.surjective p;obtain ⟨sq,rfl⟩:=finSumFinEquiv.surjective q
 cases sp with
 | inl a =>
   cases sq with
   | inl b => exact hreach_inl a b
   | inr b =>
     rcases hreach_inl a u₁ with ⟨g1,hg1,heq1⟩;rcases hbridge with ⟨gb,hgb,heqb⟩;rcases hreach_inr (y₂ u₂) b with ⟨g2,hg2,heq2⟩
     exact ⟨g2 * gb * g1,Subgroup.mul_mem G (Subgroup.mul_mem G hg2 hgb) hg1,by
       rw [Perm.mul_apply,Perm.mul_apply,heq1,show finSumFinEquiv (Sum.inl u₁)=i₁ from rfl,
         heqb,heq2]⟩
 | inr a =>
   cases sq with
   | inr b => exact hreach_inr a b
   | inl b =>
     rcases hreach_inr a (y₂ u₂) with ⟨g1,hg1,heq1⟩;rcases hbridge with ⟨gb,hgb,heqb⟩;rcases hreach_inl u₁ b with ⟨g2,hg2,heq2⟩
     have hbinv:gb⁻¹ (finSumFinEquiv (Sum.inr (y₂ u₂)))=i₁ :=
       (Perm.inv_eq_iff_eq).mpr heqb.symm
     exact ⟨g2 * gb⁻¹ * g1,Subgroup.mul_mem G (Subgroup.mul_mem G hg2 (Subgroup.inv_mem G hgb)) hg1,by
       rw [Perm.mul_apply,Perm.mul_apply,heq1,hbinv,
         show i₁ = finSumFinEquiv (Sum.inl u₁) from rfl,heq2]⟩

private lemma _ci {m : ℕ} {x y z:Perm (Fin m)} (hxyz:x * y * z=1)
   (htr:Transitive x y z) (u:Fin m) :
   let t:=swap u.succ (0:Fin (m+1));let ty:=swap (y u).succ (0:Fin (m+1));let x':=_u x * ty;let y':=_u y;let z':=t * _u z
   x' * y' * z'=1∧Transitive x' y' z' ∧
   fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1} ∧
   fullCycleType y'=fullCycleType y+{1} ∧
   fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1} ∧
   oL y' 0=1∧oL z' 0=oL z u+1∧z'.SameCycle u.succ 0 ∧
   (∀ e:Fin m,¬ z.SameCycle u e→ oL z' e.succ=oL z e ∧ ¬ z'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,z.SameCycle u e→ oL z' e.succ=oL z e+1∧z'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,oL y' e.succ=oL y e∧(∀ f:Fin m,y'.SameCycle e.succ f.succ↔y.SameCycle e f)):=by
 intro t ty x' y' z'
 have hty_conj:ty * _u y=_u y * t:=by
   ext v
   refine Fin.cases ?_ (fun i => ?_) v
   · simp [t,ty,_a3,_H]
   · by_cases hi:i=u
     · subst hi;simp [t,ty,_a3,_H]
     · have hne1:i.succ≠ u.succ:=fun h => hi (Fin.succ_injective _ h);have hne2:(y i).succ≠ (y u).succ:=fun h => hi (y.injective (Fin.succ_injective _ h))
       simp [t,ty,_H,swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero i),
         swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero (y i))]
 have hmul:x' * y' * z'=1:=by
   calc x' * y' * z'=_u x * (ty * _u y) * (t * _u z):=by simp [x',y',z',mul_assoc]
     _=_u x * (_u y * t) * (t * _u z):=by rw [hty_conj]
     _=_u x * _u y * (t * t) * _u z:=by group
     _=_u x * _u y * _u z:=by simp [t]
     _=_u (x * y * z):=by rw [← _bF,← _bF]
     _=1:=by rw [hxyz,_c7]
 have htr':Transitive x' y' z':=by
   rw [_r hmul];have htr_yz:=(_r hxyz).mp htr;let G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (m+1))))
   have hy':y' ∈ G:=subset_closure (by simp)
   have hz':z' ∈ G:=subset_closure (by simp)
   have h0u:z' 0=u.succ:=by simp [z',t,_a3]
   have hstep : ∀ a:Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)∧(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨⟨y',hy',rfl⟩,?_⟩
     by_cases haz:z a=u
     · exact ⟨z' * z',G.mul_mem hz' hz',by simp [z',t,_H,_a3,haz]⟩
     · have hne:(z a).succ≠ u.succ:=fun h => haz (Fin.succ_injective _ h)
       exact ⟨z',hz',by simp [z',t,_H,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (z a))]⟩
   have hlift : ∀ g0 ∈ Subgroup.closure ({y,z}:Set (Perm (Fin m))),
       ∀ a:Fin m,∃ g ∈ G,g a.succ=(g0 a).succ:=by
     intro g0 hg0
     induction hg0 using closure_induction with
     | mem s hs =>
       intro a;rcases hs with rfl | rfl
       · exact (hstep a).1
       · exact (hstep a).2
     | one => intro a;exact ⟨1,G.one_mem,rfl⟩
     | mul f1 f2 _ _ ih1 ih2 =>
       intro a;rcases ih2 a with ⟨g2,hg2,h2⟩;rcases ih1 (f2 a) with ⟨g1,hg1,h1⟩
       exact ⟨g1 * g2,G.mul_mem hg1 hg2,by simp [h2,h1]⟩
     | inv f _ ih =>
       intro a;rcases ih (f⁻¹ a) with ⟨g,hg,h⟩;refine ⟨g⁻¹,G.inv_mem hg,?_⟩
       have h':g (f⁻¹ a).succ=a.succ:=by simpa using h
       rw [← h',_V g]
   have hreach0 : ∀ i:Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases htr_yz u i with ⟨g0,hg0,hgi⟩;rcases hlift g0 hg0 u with ⟨g,hg,hgg⟩
     exact ⟨g * z',G.mul_mem hg hz',by simp [h0u,hgg,hgi]⟩
   intro i j
   have h0i : ∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 i
   have h0j : ∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 j
   rcases h0i with ⟨gi,hgi,hi⟩;rcases h0j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩
 have hnx : ¬ (_u x).SameCycle (y u).succ 0:=_A x (y u);have hnz : ¬ (_u z).SameCycle u.succ 0:=_A z u
 have hfx:fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1}:=by
   have h:=_Q (_u x) hnx;rw [_aa,_P,_ac] at h;have hpair:({oL x (y u),1}:Multiset ℕ)={oL x (y u)}+{1}:=rfl;rw [hpair] at h;simpa [x',ty,add_assoc,add_comm,add_left_comm] using h
 have hfy:fullCycleType y'=fullCycleType y+{1}:=_aa y
 have hfz:fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1}:=by
   have h:=_ah (_u z) hnz;rw [_aa,_P,_ac] at h;have hpair:({oL z u,1}:Multiset ℕ)={oL z u}+{1}:=rfl;rw [hpair] at h;simpa [z',t,add_assoc,add_comm,add_left_comm] using h
 have hz_sc0:z'.SameCycle u.succ 0 :=
   (_x (_u z) hnz 0).mpr (Or.inr (SameCycle.refl _ 0))
 have hoL_y0:oL y' 0=1:=_ac y
 have hoL_z0:oL z' 0=oL z u+1:=by
   rw [← _l hz_sc0,_aZ (_u z) hnz,_P,_ac]
 refine ⟨hmul,htr',hfx,hfy,hfz,hoL_y0,hoL_z0,hz_sc0,?_,?_,?_⟩
 · intro e hne
   have h1 : ¬ (_u z).SameCycle u.succ e.succ:=fun h =>
     hne ((_L z u e).mp h)
   have h2 : ¬ (_u z).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _A z e h.symm
   refine ⟨by rw [_bo (_u z) h1 h2,_P],fun hsc => ?_⟩
   rcases (_x (_u z) hnz e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1:(_u z).SameCycle u.succ e.succ:=(_L z u e).mpr hse
   have hsc:z'.SameCycle u.succ e.succ :=
     (_x (_u z) hnz e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _l hsc,_aZ (_u z) hnz,_P,_ac,
     _l hse]
 · intro e;exact ⟨_P y e,fun f => _L y e f⟩

private lemma _ca {m : ℕ} {x y z:Perm (Fin m)} (hxyz:x * y * z=1)
   (htr:Transitive x y z) (u:Fin m) :
   let t:=swap u.succ (0:Fin (m+1));let x':=t * _u x * t;let y':=t * _u y;let z':=_u z * t
   x' * y' * z'=1∧Transitive x' y' z' ∧
   fullCycleType x'=fullCycleType x+{1} ∧
   fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1} ∧
   fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1} ∧
   (∀ e:Fin m,¬ y.SameCycle u e→ oL y' e.succ=oL y e ∧ ¬ y'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,y.SameCycle u e→ oL y' e.succ=oL y e+1∧y'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,¬ z.SameCycle u e→ oL z' e.succ=oL z e ∧ ¬ z'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,z.SameCycle u e→ oL z' e.succ=oL z e+1∧z'.SameCycle u.succ e.succ):=by
 intro t x' y' z'
 have hmul:x' * y' * z'=1:=by
   calc x' * y' * z'=t * _u x * (t * t) * _u y * _u z * t:=by
         simp only [x',y',z',mul_assoc]
     _=t * (_u x * _u y * _u z) * t:=by simp [t,mul_assoc]
     _=t * _u (x * y * z) * t:=by rw [← _bF,← _bF]
     _=1:=by rw [hxyz,_c7,mul_one];simp [t]
 have htr':Transitive x' y' z':=by
   rw [_r hmul];have htr_yz:=(_r hxyz).mp htr;let G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (m+1))))
   have hy':y' ∈ G:=subset_closure (by simp)
   have hz':z' ∈ G:=subset_closure (by simp)
   have h0u:y' 0=u.succ:=by simp [y',t,_a3]
   have hstep : ∀ a:Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)∧(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨?_,?_⟩
     · by_cases hay:y a=u
       · exact ⟨y' * y',G.mul_mem hy' hy',by simp [y',t,_H,_a3,hay]⟩
       · have hne:(y a).succ≠ u.succ:=fun h => hay (Fin.succ_injective _ h)
         exact ⟨y',hy',by simp [y',t,_H,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (y a))]⟩
     · by_cases hau:a=u
       · subst hau
         exact ⟨z' * z',G.mul_mem hz' hz',by simp [z',t,_a3,_H]⟩
       · have hne:a.succ≠ u.succ:=fun h => hau (Fin.succ_injective _ h)
         exact ⟨z',hz',by simp [z',t,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a),_H]⟩
   have hlift : ∀ g0 ∈ Subgroup.closure ({y,z}:Set (Perm (Fin m))),
       ∀ a:Fin m,∃ g ∈ G,g a.succ=(g0 a).succ:=by
     intro g0 hg0
     induction hg0 using closure_induction with
     | mem s hs =>
       intro a;rcases hs with rfl | rfl
       · exact (hstep a).1
       · exact (hstep a).2
     | one => intro a;exact ⟨1,G.one_mem,rfl⟩
     | mul f1 f2 _ _ ih1 ih2 =>
       intro a;rcases ih2 a with ⟨g2,hg2,h2⟩;rcases ih1 (f2 a) with ⟨g1,hg1,h1⟩
       exact ⟨g1 * g2,G.mul_mem hg1 hg2,by simp [h2,h1]⟩
     | inv f _ ih =>
       intro a;rcases ih (f⁻¹ a) with ⟨g,hg,h⟩;refine ⟨g⁻¹,G.inv_mem hg,?_⟩
       have h':g (f⁻¹ a).succ=a.succ:=by simpa using h
       rw [← h',_V g]
   have hreach0 : ∀ i:Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases htr_yz u i with ⟨g0,hg0,hgi⟩;rcases hlift g0 hg0 u with ⟨g,hg,hgg⟩
     exact ⟨g * y',G.mul_mem hg hy',by simp [h0u,hgg,hgi]⟩
   intro i j
   have h0i : ∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 i
   have h0j : ∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 j
   rcases h0i with ⟨gi,hgi,hi⟩;rcases h0j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩
 have hny : ¬ (_u y).SameCycle u.succ 0:=_A y u;have hnz : ¬ (_u z).SameCycle u.succ 0:=_A z u
 have hfx:fullCycleType x'=fullCycleType x+{1}:=by
   have htinv:t=t⁻¹ := by simp [t]
   rw [show x'=t * _u x * t⁻¹ by rw [← htinv],_bi,_aa]
 have hfy:fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1}:=by
   have h:=_ah (_u y) hny;rw [_aa,_P,_ac] at h;have hpair:({oL y u,1}:Multiset ℕ)={oL y u}+{1}:=rfl;rw [hpair] at h;simpa [y',t,add_assoc,add_comm,add_left_comm] using h
 have hfz:fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1}:=by
   have h:=_Q (_u z) hnz;rw [_aa,_P,_ac] at h;have hpair:({oL z u,1}:Multiset ℕ)={oL z u}+{1}:=rfl;rw [hpair] at h;simpa [z',t,add_assoc,add_comm,add_left_comm] using h
 refine ⟨hmul,htr',hfx,hfy,hfz,?_,?_,?_,?_⟩
 · intro e hne
   have h1 : ¬ (_u y).SameCycle u.succ e.succ:=fun h =>
     hne ((_L y u e).mp h)
   have h2 : ¬ (_u y).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _A y e h.symm
   refine ⟨by rw [_bo (_u y) h1 h2,_P],fun hsc => ?_⟩
   rcases (_x (_u y) hny e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1:(_u y).SameCycle u.succ e.succ:=(_L y u e).mpr hse
   have hsc:y'.SameCycle u.succ e.succ :=
     (_x (_u y) hny e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _l hsc,_aZ (_u y) hny,_P,_ac,
     _l hse]
 · intro e hne
   have h1 : ¬ (_u z).SameCycle u.succ e.succ:=fun h =>
     hne ((_L z u e).mp h)
   have h2 : ¬ (_u z).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _A z e h.symm
   refine ⟨by rw [_aS (_u z) h1 h2,_P],fun hsc => ?_⟩
   rcases (_o (_u z) hnz e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1:(_u z).SameCycle u.succ e.succ:=(_L z u e).mpr hse
   have hsc:z'.SameCycle u.succ e.succ :=
     (_o (_u z) hnz e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _l hsc,_ax (_u z) hnz,_P,_ac,
     _l hse]

private def _e (d : ℕ) (b c:Multiset ℕ):Prop :=
 ∃ (x y z:Perm (Fin d)) (g:Fin d),
   x * y * z=1∧Transitive x y z ∧
   oL x g=b.card+c.card - 1 ∧
   fullCycleType x=(b.card+c.card - 1)::ₘMultiset.replicate (d - (b.card+c.card - 1)) 1 ∧
   fullCycleType y=b∧fullCycleType z=c ∧
   (∀ u:Fin d,∃ w:Fin d,y.SameCycle u w∧x.SameCycle g (y w)) ∧
   (∀ u:Fin d,∃ w:Fin d,z.SameCycle u w∧x.SameCycle g (y w))

private lemma _T {d d' : ℕ} (h:d=d') {b c:Multiset ℕ}
   (ht:_e d b c):_e d' b c:=by
 subst h;exact ht

private lemma _E {d : ℕ} {b c:Multiset ℕ}
   (ht:_e d b c):_e d c b:=by
 rcases ht with ⟨x,y,z,g,hxyz,htr,hgoL,hfx,hfy,hfz,hyf,hzf⟩
 have hxyz':x⁻¹ * z⁻¹ * y⁻¹ = 1:=by
   calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
     _=(x⁻¹ * (x * y * z) * x)⁻¹ := by group
     _=1:=by rw [hxyz];group
 have htr':Transitive x⁻¹ z⁻¹ y⁻¹ := by
   have hsub:Subgroup.closure ({x,y,z}:Set (Perm (Fin d))) ≤
       Subgroup.closure ({x⁻¹,z⁻¹,y⁻¹}:Set (Perm (Fin d))):=by
     rw [closure_le];intro s hs;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hs
     rcases hs with hs | hs | hs <;> rw [hs]
     · exact inv_inv x ▸ Subgroup.inv_mem _ (subset_closure (by simp))
     · exact inv_inv y ▸ Subgroup.inv_mem _ (subset_closure (by simp))
     · exact inv_inv z ▸ Subgroup.inv_mem _ (subset_closure (by simp))
   intro i j;rcases htr i j with ⟨p,hp,hij⟩;exact ⟨p,hsub hp,hij⟩
 have hzi:z⁻¹ = x * y:=by
   calc z⁻¹ = (x * y * z) * z⁻¹ := by rw [hxyz,one_mul]
     _=x * y:=by group
 have hface_iff : ∀ w:Fin d,x⁻¹.SameCycle g (z⁻¹ w)↔x.SameCycle g (y w):=by
   intro w;rw [_t,hzi,Perm.mul_apply]
   exact ⟨fun h => h.trans ⟨-1,by simp⟩,fun h => h.trans ⟨1,rfl⟩⟩
 have hgoL_inv:oL x⁻¹ g=oL x g:=by
   simp only [oL];congr 1;ext v;simp only [_q];exact _t x g v
 refine ⟨x⁻¹,z⁻¹,y⁻¹,g,hxyz',htr',?_,?_,?_,?_,?_,?_⟩
 · rw [hgoL_inv,hgoL,add_comm]
 · rw [_m,hfx,add_comm]
 · rw [_m,hfz]
 · rw [_m,hfy]
 · intro u;rcases hzf u with ⟨w,hw1,hw2⟩;exact ⟨w,(_t z u w).mpr hw1,(hface_iff w).mpr hw2⟩
 · intro u;rcases hyf u with ⟨w,hw1,hw2⟩;exact ⟨w,(_t y u w).mpr hw1,(hface_iff w).mpr hw2⟩

private lemma _bR:_e 1 {1} {1}:=by
 refine ⟨1,1,1,0,by simp,fun i j => ⟨1,Subgroup.one_mem _,Subsingleton.elim _ _⟩,
   ?_,?_,?_,?_,
   fun u => ⟨0,by rw [Subsingleton.elim u 0],by simp⟩,
   fun u => ⟨0,by rw [Subsingleton.elim u 0],by simp⟩⟩
 · simp [oL,_ba (rfl:(1:Perm (Fin 1)) 0=0)]
 · simp [fullCycleType]
 · simp [fullCycleType]
 · simp [fullCycleType]

private lemma _bS (r : ℕ) :
   ∀ {d k s1 s2 : ℕ} {b c:Multiset ℕ},
   k≤ d →
   (∃ (x y z:Perm (Fin d)) (g u:Fin d),
     x * y * z=1∧Transitive x y z ∧
     oL x g=k ∧
     fullCycleType x=k::ₘMultiset.replicate (d - k) 1 ∧
     fullCycleType y=s1::ₘb∧fullCycleType z=s2::ₘc ∧
     oL y u=s1∧oL z u=s2 ∧
     (∀ v:Fin d,∃ w:Fin d,y.SameCycle v w∧x.SameCycle g (y w)) ∧
     (∀ v:Fin d,∃ w:Fin d,z.SameCycle v w∧x.SameCycle g (y w))) →
   ∃ (x y z:Perm (Fin (d+r))) (g u:Fin (d+r)),
     x * y * z=1∧Transitive x y z ∧
     oL x g=k ∧
     fullCycleType x=k::ₘMultiset.replicate (d+r - k) 1 ∧
     fullCycleType y=(s1+r)::ₘb∧fullCycleType z=(s2+r)::ₘc ∧
     oL y u=s1+r∧oL z u=s2+r ∧
     (∀ v:Fin (d+r),∃ w:Fin (d+r),y.SameCycle v w∧x.SameCycle g (y w)) ∧
     (∀ v:Fin (d+r),∃ w:Fin (d+r),z.SameCycle v w∧x.SameCycle g (y w)):=by
 induction r with
 | zero => intro d k s1 s2 b c _ h;simpa using h
 | succ r ih =>
   intro d k s1 s2 b c hk h0;rcases ih hk h0 with ⟨x,y,z,g,u,hxyz,htr,hgoL,hfx,hfy,hfz,hyu,hzu,hyf,hzf⟩;rcases _ca hxyz htr u with ⟨hxyz',htr',hfx',hfy',hfz',_,hy_sc,_,hz_sc⟩;let t:=swap u.succ (0:Fin (d+r+1));let x':=t * _u x * t;let y':=t * _u y;let z':=_u z * t;let g':=t g.succ
   have hsc_x' : ∀ a b:Fin (d+r+1),x'.SameCycle a b↔(_u x).SameCycle (t a) (t b):=by
     intro a b
     have hconj:x'=t * _u x * t⁻¹ := by simp [x',t]
     rw [hconj];constructor
     · rintro ⟨n,hn⟩
       refine ⟨n,?_⟩;have h1:(t * _u x * t⁻¹) ^ n=t * (_u x) ^ n * t⁻¹ := conj_zpow;rw [h1,Perm.mul_apply,Perm.mul_apply] at hn;have h2:=congrArg t hn
       have hti:t⁻¹ a=t a:=by simp [t]
       rw [hti] at h2;simpa [t] using h2
     · rintro ⟨n,hn⟩
       refine ⟨n,?_⟩;have h1:(t * _u x * t⁻¹) ^ n=t * (_u x) ^ n * t⁻¹ := conj_zpow;rw [h1,Perm.mul_apply,Perm.mul_apply]
       have hti:t⁻¹ a=t a:=by simp [t]
       rw [hti,hn];simp [t]
   have hgoL':oL x' g'=k:=by
     have hcard:(_U x' g').card=(_U (_u x) g.succ).card:=by
       refine card_bij (fun a _ => t a) ?_ ?_ ?_
       · intro a ha;rw [_q] at ha ⊢;rw [hsc_x'] at ha;simpa [g',t] using ha
       · intro a1 _ a2 _ h;exact t.injective h
       · intro b hb;rw [_q] at hb
         refine ⟨t b,?_,by simp [t]⟩
         rw [_q,hsc_x'];simpa [g',t] using hb
     rw [oL,hcard,← oL,_P,hgoL]
   have hfx'':fullCycleType x'=k::ₘMultiset.replicate (d+(r+1) - k) 1:=by
     change fullCycleType (t * _u x * t)=_;rw [hfx',hfx]
     have hrep:Multiset.replicate (d+r - k) 1+{1}=Multiset.replicate (d+(r+1) - k) 1:=by
       rw [add_comm,singleton_add,← Multiset.replicate_succ];congr 1;omega
     rw [cons_add,hrep]
   have hfy'':fullCycleType y'=(s1+(r+1))::ₘb:=by
     rw [hfy,hyu] at hfy'
     have h1:fullCycleType y'+{s1+r}=(s1+(r+1))::ₘb+{s1+r}:=by
       rw [hfy',show s1+r+1=s1+(r+1) by omega]
       simp only [← singleton_add];abel
     exact add_right_cancel h1
   have hfz'':fullCycleType z'=(s2+(r+1))::ₘc:=by
     rw [hfz,hzu] at hfz'
     have h1:fullCycleType z'+{s2+r}=(s2+(r+1))::ₘc+{s2+r}:=by
       rw [hfz',show s2+r+1=s2+(r+1) by omega]
       simp only [← singleton_add];abel
     exact add_right_cancel h1
   have hy_face_lift : ∀ e:Fin (d+r),x.SameCycle g (y e)→ x'.SameCycle g' (y' e.succ):=by
     intro e he;rw [hsc_x']
     have h1:t g'=g.succ:=by simp [g',t]
     have h2:t (y' e.succ)=(y e).succ:=by simp [y',t,_H]
     rw [h1,h2,_bh];exact he
   have h0_y:y'.SameCycle 0 u.succ:=⟨1,by simp [y',t,_a3]⟩
   have h0_z:z'.SameCycle u.succ 0:=⟨1,by simp [z',t,_a3]⟩
   refine ⟨x',y',z',g',u.succ,hxyz',htr',hgoL',hfx'',hfy'',hfz'',
     by rw [(hy_sc u (SameCycle.refl _ _)).1,hyu];omega,
     by rw [(hz_sc u (SameCycle.refl _ _)).1,hzu];omega,?_,?_⟩
   · intro v
     refine Fin.cases ?_ (fun e => ?_) v
     · rcases hyf u with ⟨w,hw1,hw2⟩;exact ⟨w.succ,h0_y.trans ((_aj y u u w).mpr hw1),hy_face_lift w hw2⟩
     · rcases hyf e with ⟨w,hw1,hw2⟩;exact ⟨w.succ,(_aj y u e w).mpr hw1,hy_face_lift w hw2⟩
   · intro v
     refine Fin.cases ?_ (fun e => ?_) v
     · rcases hzf u with ⟨w,hw1,hw2⟩;exact ⟨w.succ,h0_z.symm.trans ((_D z u u w).mpr hw1),hy_face_lift w hw2⟩
     · rcases hzf e with ⟨w,hw1,hw2⟩;exact ⟨w.succ,(_D z u e w).mpr hw1,hy_face_lift w hw2⟩

private lemma _R {d m y0 : ℕ} {b c:Multiset ℕ}
   (hm:1≤ m) (hmy:m < y0) (hk_le:b.card+c.card≤ d)
   (ht:_e d b ((y0 - m)::ₘc)) :
   _e (d+m) (m::ₘb) (y0::ₘc):=by
 rcases ht with ⟨x,y,z,g,hxyz,htr,hgoL,hfx,hfy,hfz,hyf,hzf⟩
 have hmem:y0 - m ∈ fullCycleType z:=by rw [hfz];exact mem_cons_self _ _
 rcases _i hmem with ⟨u0,hu0⟩;rcases hzf u0 with ⟨u,hu_sc,hu_face⟩
 have hu_oL:oL z u=y0 - m:=by rw [← _l hu_sc,hu0]
 have hxu_oL:oL x (y u)=b.card+((y0 - m)::ₘc).card - 1:=by
   rw [← _l hu_face,hgoL]
 rcases _ci hxyz htr u with ⟨hxyz1,htr1,hfx1,hfy1,hfz1,hy0,hz0,hz_sc0,_,_,hy_sc1⟩;let x1:=_u x * swap (y u).succ (0:Fin (d+1));let y1:=_u y;let z1:=swap u.succ (0:Fin (d+1)) * _u z;let g1:Fin (d+1):=g.succ
 have hk_eq:b.card+((y0 - m)::ₘc).card - 1=b.card+c.card:=by simp
 have hgoL1:oL x1 g1=b.card+c.card+1:=by
   have hsc_gu:x1.SameCycle g1 (y u).succ:=(_D x (y u) g (y u)).mpr hu_face;rw [_l hsc_gu];have hns : ¬ (_u x).SameCycle (y u).succ 0:=_A x (y u);have ho:=_ax (_u x) hns;rw [_P,_ac,hxu_oL,hk_eq] at ho;exact ho
 have hfx1':fullCycleType x1=(b.card+c.card+1)::ₘMultiset.replicate (d+1 - (b.card+c.card+1)) 1:=by
   rw [hfx,hxu_oL,hk_eq] at hfx1
   have h1:fullCycleType x1+{b.card+c.card} =
       ((b.card+c.card+1)::ₘMultiset.replicate (d+1 - (b.card+c.card+1)) 1)+{b.card+c.card}:=by
     rw [hfx1]
     have hrep:d+1 - (b.card+c.card+1)=d - (b.card+c.card):=by omega
     rw [hrep];simp only [← singleton_add];abel
   exact add_right_cancel h1
 have hfy1':fullCycleType y1=1::ₘb:=by
   rw [hfy1,hfy,add_comm,singleton_add]
 have hfz1':fullCycleType z1=(y0 - m+1)::ₘc:=by
   rw [hfz,hu_oL] at hfz1
   have h1:fullCycleType z1+{y0 - m}=(y0 - m+1)::ₘc+{y0 - m}:=by
     rw [hfz1];simp only [← singleton_add];abel
   exact add_right_cancel h1
 have hx1_g0:x1.SameCycle g1 0:=by
   have hsc_gu:x1.SameCycle g1 (y u).succ:=(_D x (y u) g (y u)).mpr hu_face
   exact hsc_gu.trans ⟨1,by simp [x1,_a3]⟩
 have hyf1 : ∀ v:Fin (d+1),∃ w:Fin (d+1),y1.SameCycle v w∧x1.SameCycle g1 (y1 w):=by
   intro v
   refine Fin.cases ?_ (fun e => ?_) v
   · exact ⟨0,SameCycle.refl _ _,by simpa [y1,_a3] using hx1_g0⟩
   · rcases hyf e with ⟨w,hw1,hw2⟩
     exact ⟨w.succ,(_bh y e w).mpr hw1,
       by simpa [y1,_H] using (_D x (y u) g (y w)).mpr hw2⟩
 have hzf1 : ∀ v:Fin (d+1),∃ w:Fin (d+1),z1.SameCycle v w∧x1.SameCycle g1 (y1 w):=by
   intro v
   refine Fin.cases ?_ (fun e => ?_) v
   · exact ⟨0,SameCycle.refl _ _,by simpa [y1,_a3] using hx1_g0⟩
   · rcases hzf e with ⟨w,hw1,hw2⟩
     exact ⟨w.succ,(_aj z u e w).mpr hw1,
       by simpa [y1,_H] using (_D x (y u) g (y w)).mpr hw2⟩
 have hbase1 : ∃ (x1 y1 z1:Perm (Fin (d+1))) (g1 u1:Fin (d+1)),
     x1 * y1 * z1=1∧Transitive x1 y1 z1 ∧
     oL x1 g1=b.card+c.card+1 ∧
     fullCycleType x1=(b.card+c.card+1)::ₘMultiset.replicate (d+1 - (b.card+c.card+1)) 1 ∧
     fullCycleType y1=1::ₘb∧fullCycleType z1=(y0 - m+1)::ₘc ∧
     oL y1 u1=1∧oL z1 u1=y0 - m+1 ∧
     (∀ v:Fin (d+1),∃ w:Fin (d+1),y1.SameCycle v w∧x1.SameCycle g1 (y1 w)) ∧
     (∀ v:Fin (d+1),∃ w:Fin (d+1),z1.SameCycle v w∧x1.SameCycle g1 (y1 w)) :=
   ⟨x1,y1,z1,g1,0,hxyz1,htr1,hgoL1,hfx1',hfy1',hfz1',hy0,by rw [hz0,hu_oL],hyf1,hzf1⟩
 rcases _bS (m - 1) (by omega) hbase1 with
   ⟨xf,yf,zf,gf,_,hxyzf,htrf,hgoLf,hfxf,hfyf,hfzf,_,_,hyff,hzff⟩
 have hdim:d+1+(m - 1)=d+m:=by omega
 have h1m:1+(m - 1)=m:=by omega
 have hy0m:y0 - m+1+(m - 1)=y0:=by omega
 have hcard_eq:(m::ₘb).card+(y0::ₘc).card - 1=b.card+c.card+1:=by simp;omega
 rw [h1m] at hfyf;rw [hy0m] at hfzf
 exact _T hdim ⟨xf,yf,zf,gf,hxyzf,htrf,by rw [hcard_eq];exact hgoLf,
   by rw [hcard_eq];exact hfxf,hfyf,hfzf,hyff,hzff⟩

private lemma _bY {d g : ℕ} {b c:Multiset ℕ} (_hd:1≤ d) (hg:1≤ g)
   (ht:_e d b c) :
   _e (d * g) (b.map (g * ·)) (c.map (g * ·)):=by
 by_cases hg1:g=1
 · subst hg1;simp only [mul_one,one_mul,Multiset.map_id'];exact ht
 have hg2:2≤ g:=by omega
 rcases ht with ⟨x,y,z,gf,hxyz,htr,hgoL,hfx,hfy,hfz,hyf,hzf⟩
 let z0:Fin g:=⟨0,by omega⟩
 let glast:Fin g:=⟨g - 1,by omega⟩
 have hnot0 : ¬ (0 < z0.val):=by change ¬ (0 < 0);omega
 have hnot_glast : ¬ (glast.val+1 < g):=by change ¬ (g - 1+1 < g);omega
 let Xp:Perm (Fin d × Fin g) :=
   { toFun:=fun p => if p.2=z0 then (x p.1,z0) else p
     invFun:=fun p => if p.2=z0 then (x⁻¹ p.1,z0) else p
     left_inv:=fun ⟨e,k⟩ => by by_cases hk:k=z0 <;> simp [hk]
     right_inv:=fun ⟨e,k⟩ => by by_cases hk:k=z0 <;> simp [hk] }
 let Yp:Perm (Fin d × Fin g) :=
   { toFun:=fun p => if h:p.2.val+1 < g then (p.1,⟨p.2.val+1,h⟩) else (y p.1,z0)
     invFun:=fun p => if h:0 < p.2.val then (p.1,⟨p.2.val - 1,by omega⟩) else (y⁻¹ p.1,glast)
     left_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk:k.val+1 < g
       · rw [dif_pos hk];dsimp only;rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)];exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
       · have hkl:k=glast:=Fin.ext (by change k.val=g - 1;omega)
         rw [dif_neg hk];dsimp only;rw [dif_neg hnot0,_V,hkl]
     right_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk:0 < k.val
       · have hlt:k.val - 1+1 < g:=by omega
         rw [dif_pos hk];dsimp only;rw [dif_pos hlt];exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
       · have hkz:k=z0:=Fin.ext (by change k.val=0;omega)
         rw [dif_neg hk];dsimp only
         rw [dif_neg hnot_glast,_w,hkz] }
 let Zp:Perm (Fin d × Fin g) :=
   { toFun:=fun p => if h:0 < p.2.val then (p.1,⟨p.2.val - 1,by omega⟩) else (z p.1,glast)
     invFun:=fun p => if h:p.2.val+1 < g then (p.1,⟨p.2.val+1,h⟩) else (z⁻¹ p.1,z0)
     left_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk:0 < k.val
       · have hlt:k.val - 1+1 < g:=by omega
         rw [dif_pos hk];dsimp only;rw [dif_pos hlt];exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
       · have hkz:k=z0:=Fin.ext (by change k.val=0;omega)
         rw [dif_neg hk];dsimp only;rw [dif_neg hnot_glast,_V,hkz]
     right_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk:k.val+1 < g
       · rw [dif_pos hk];dsimp only;rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)];exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
       · have hkl:k=glast:=Fin.ext (by change k.val=g - 1;omega)
         rw [dif_neg hk];dsimp only
         rw [dif_neg hnot0,_w,hkl] }
 have hXYZ:Xp * Yp * Zp=1:=by
   apply Equiv.ext;rintro ⟨e,k⟩;change Xp (Yp (Zp (e,k)))=(e,k)
   by_cases hk:0 < k.val
   · have hZp_v:Zp (e,k)=(e,⟨k.val - 1,by omega⟩):=by simp [Zp,hk]
     have hlt:k.val - 1+1 < g:=by omega
     have hkeq:(⟨k.val - 1+1,hlt⟩:Fin g)=k:=Fin.ext (by change k.val - 1+1=k.val;omega)
     have hYp_v:Yp (e,⟨k.val - 1,by omega⟩)=(e,k):=by
       change (if h:k.val - 1+1 < g then (e,⟨k.val - 1+1,h⟩) else (y e,z0))=(e,k);rw [dif_pos hlt,hkeq]
     have hne0:k≠ z0:=fun h => by have:=congrArg Fin.val h;change k.val=0 at this;omega
     have hXp_v:Xp (e,k)=(e,k):=by simp [Xp,hne0]
     rw [hZp_v,hYp_v,hXp_v]
   · have hkz:k=z0:=Fin.ext (by change k.val=0;omega)
     have hZp_v:Zp (e,k)=(z e,glast):=by simp [Zp,hk]
     have hYp_v:Yp (z e,glast)=(y (z e),z0):=by
       change (if h:glast.val+1 < g then (z e,⟨glast.val+1,h⟩) else (y (z e),z0))=_;rw [dif_neg hnot_glast]
     have hXp_v:Xp (y (z e),z0)=(x (y (z e)),z0):=by simp [Xp]
     have hxyz_e:x (y (z e))=e:=by
       have:=congrArg (fun p:Perm (Fin d) => p e) hxyz;simpa [Perm.mul_apply] using this
     rw [hZp_v,hYp_v,hXp_v,hxyz_e,hkz]
 have hYp_pow : ∀ (e:Fin d) (j : ℕ) (hj:j < g),(Yp ^ j) (e,z0)=(e,⟨j,hj⟩):=by
   intro e j
   induction j with
   | zero => intro _;simp [z0]
   | succ j ih =>
     intro hj
     rw [pow_succ',Perm.mul_apply,ih (by omega)]
     simp only [Yp,Equiv.coe_fn_mk,hj,↓reduceDIte]
 have hYp_g : ∀ e:Fin d,(Yp ^ g) (e,z0)=(y e,z0):=by
   intro e
   have hpow:Yp ^ g=Yp * Yp ^ (g - 1):=by rw [← pow_succ',Nat.sub_add_cancel hg]
   rw [hpow,Perm.mul_apply,hYp_pow e (g - 1) (by omega)]
   have hnot : ¬ (g - 1+1 < g):=by omega
   simp only [Yp,Equiv.coe_fn_mk,hnot,↓reduceDIte]
 have hYp_mg : ∀ (e:Fin d) (n : ℤ),(Yp ^ (n * (g : ℤ))) (e,z0)=((y ^ n) e,z0):=by
   intro e n
   induction n using Int.induction_on with
   | zero => simp
   | succ n ih =>
     have h1:((n : ℤ)+1) * (g : ℤ)=(g : ℤ)+(n : ℤ) * (g : ℤ):=by ring
     have h2:(n : ℤ)+1=1+(n : ℤ):=by ring
     rw [h1,zpow_add,Perm.mul_apply,ih,h2,zpow_add,zpow_one,Perm.mul_apply,zpow_natCast];exact hYp_g ((y ^ (n : ℤ)) e)
   | pred n ih =>
     have h1:(-(n : ℤ) - 1) * (g : ℤ) = -(g : ℤ)+(-(n : ℤ)) * (g : ℤ):=by ring
     have h2 : -(n : ℤ) - 1 = -1 + -(n : ℤ):=by ring
     rw [h1,zpow_add,Perm.mul_apply,ih,h2,zpow_add,zpow_neg_one,Perm.mul_apply,zpow_neg];rw [Perm.inv_eq_iff_eq,zpow_natCast,hYp_g,_w]
 have hZp_pow_down : ∀ (e:Fin d) (j : ℕ),j < g→ (Zp ^ j) (e,glast)=(e,⟨g - 1 - j,by omega⟩):=by
   intro e j
   induction j with
   | zero => intro _;simp [glast]
   | succ j ih =>
     intro hj
     rw [pow_succ',Perm.mul_apply,ih (by omega)]
     have hpos:0 < g - 1 - j:=by omega
     simp only [Zp,Equiv.coe_fn_mk,hpos,↓reduceDIte]
     exact Prod.ext rfl (Fin.ext (by change g - 1 - j - 1=g - 1 - (j+1);omega))
 have hZp_g : ∀ e:Fin d,(Zp ^ g) (e,z0)=(z e,z0):=by
   intro e
   have hpow:Zp ^ g=Zp ^ (g - 1) * Zp:=by rw [← pow_succ,Nat.sub_add_cancel hg]
   rw [hpow,Perm.mul_apply]
   have hz_step:Zp (e,z0)=(z e,glast):=by
     simp only [Zp,Equiv.coe_fn_mk,hnot0,↓reduceDIte]
   rw [hz_step,hZp_pow_down (z e) (g - 1) (by omega)]
   exact Prod.ext rfl (Fin.ext (by change g - 1 - (g - 1)=0;omega))
 have hZp_mg : ∀ (e:Fin d) (n : ℤ),(Zp ^ (n * (g : ℤ))) (e,z0)=((z ^ n) e,z0):=by
   intro e n
   induction n using Int.induction_on with
   | zero => simp
   | succ n ih =>
     have h1:((n : ℤ)+1) * (g : ℤ)=(g : ℤ)+(n : ℤ) * (g : ℤ):=by ring
     have h2:(n : ℤ)+1=1+(n : ℤ):=by ring
     rw [h1,zpow_add,Perm.mul_apply,ih,h2,zpow_add,zpow_one,Perm.mul_apply,zpow_natCast];exact hZp_g ((z ^ (n : ℤ)) e)
   | pred n ih =>
     have h1:(-(n : ℤ) - 1) * (g : ℤ) = -(g : ℤ)+(-(n : ℤ)) * (g : ℤ):=by ring
     have h2 : -(n : ℤ) - 1 = -1 + -(n : ℤ):=by ring
     rw [h1,zpow_add,Perm.mul_apply,ih,h2,zpow_add,zpow_neg_one,Perm.mul_apply,zpow_neg];rw [Perm.inv_eq_iff_eq,zpow_natCast,hZp_g,_w]
 have hYp_sc_k : ∀ (e:Fin d) (k:Fin g),Yp.SameCycle (e,z0) (e,k):=fun e k =>
   ⟨k.val,by simpa using hYp_pow e k.val k.isLt⟩
 have hZp_sc_k : ∀ (e:Fin d) (k:Fin g),Zp.SameCycle (e,glast) (e,k):=fun e k =>
   ⟨((g - 1 - k.val : ℕ) : ℤ),by
     rw [zpow_natCast]
     have h:=hZp_pow_down e (g - 1 - k.val) (by omega)
     have heq:(⟨g - 1 - (g - 1 - k.val),by omega⟩:Fin g)=k:=Fin.ext (by change g - 1 - (g - 1 - k.val)=k.val;omega)
     simpa [heq] using h⟩
 have hYp_sc_iff : ∀ (e1 e2:Fin d) (k1 k2:Fin g),Yp.SameCycle (e1,k1) (e2,k2)↔y.SameCycle e1 e2:=by
   intro e1 e2 k1 k2
   have hred:Yp.SameCycle (e1,k1) (e2,k2)↔Yp.SameCycle (e1,z0) (e2,z0) :=
     ⟨fun h => (hYp_sc_k e1 k1).trans (h.trans (hYp_sc_k e2 k2).symm),
      fun h => (hYp_sc_k e1 k1).symm.trans (h.trans (hYp_sc_k e2 k2))⟩
   rw [hred];constructor
   · rintro ⟨m,hm⟩
     let q : ℤ := m / (g : ℤ);let r : ℤ := m % (g : ℤ)
     have hm_eq:m=r+q * (g : ℤ):=by
       have:=Int.emod_add_mul_ediv m (g : ℤ);linarith
     have hr0:0≤ r:=Int.emod_nonneg m (by positivity)
     have hrg:r < (g : ℤ):=Int.emod_lt_of_pos m (by positivity)
     rw [hm_eq,zpow_add,Perm.mul_apply,hYp_mg] at hm;have hrn:r=(r.toNat : ℤ):=(Int.toNat_of_nonneg hr0).symm
     rw [hrn,zpow_natCast,hYp_pow ((y ^ q) e1) r.toNat (by omega)] at hm
     have h1:(y ^ q) e1=e2:=congrArg Prod.fst hm;exact ⟨q,h1⟩
   · rintro ⟨n,hn⟩
     exact ⟨n * (g : ℤ),by rw [hYp_mg,hn]⟩
 have hZp_sc_iff : ∀ (e1 e2:Fin d) (k1 k2:Fin g),Zp.SameCycle (e1,k1) (e2,k2)↔z.SameCycle e1 e2:=by
   intro e1 e2 k1 k2
   have hsc0 : ∀ (e:Fin d) (k:Fin g),Zp.SameCycle (e,z0) (e,k):=fun e k =>
     (hZp_sc_k e z0).symm.trans (hZp_sc_k e k)
   have hred:Zp.SameCycle (e1,k1) (e2,k2)↔Zp.SameCycle (e1,z0) (e2,z0) :=
     ⟨fun h => (hsc0 e1 k1).trans (h.trans (hsc0 e2 k2).symm),
      fun h => (hsc0 e1 k1).symm.trans (h.trans (hsc0 e2 k2))⟩
   rw [hred];constructor
   · rintro ⟨m,hm⟩
     let q : ℤ := m / (g : ℤ);let r : ℤ := m % (g : ℤ)
     have hm_eq:m=r+q * (g : ℤ):=by
       have:=Int.emod_add_mul_ediv m (g : ℤ);linarith
     have hr0:0≤ r:=Int.emod_nonneg m (by positivity)
     have hrg:r < (g : ℤ):=Int.emod_lt_of_pos m (by positivity)
     rw [hm_eq,zpow_add,Perm.mul_apply,hZp_mg] at hm
     by_cases hr_zero:r=0
     · rw [hr_zero,zpow_zero,Perm.coe_one,id_eq] at hm;exact ⟨q,congrArg Prod.fst hm⟩
     · have hr1:r=(r.toNat - 1 : ℕ)+1:=by omega
       have hr_lt:r.toNat - 1 < g:=by omega
       rw [hr1,zpow_add_one,Perm.mul_apply] at hm
       have hz_s:Zp ((z ^ q) e1,z0)=(z ((z ^ q) e1),glast):=by simp [Zp,z0]
       rw [hz_s,zpow_natCast,hZp_pow_down (z ((z ^ q) e1)) (r.toNat - 1) hr_lt] at hm;have h2:=congrArg (fun p:Fin d × Fin g => p.2.val) hm;simp [z0] at h2;omega
   · rintro ⟨n,hn⟩
     exact ⟨n * (g : ℤ),by rw [hZp_mg,hn]⟩
 have hXp_pow : ∀ (e:Fin d) (n : ℤ),(Xp ^ n) (e,z0)=((x ^ n) e,z0):=by
   intro e n
   induction n using Int.induction_on with
   | zero => simp
   | succ n ih =>
     rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply,ih,
       zpow_add,zpow_one,Perm.mul_apply]
     simp [Xp]
   | pred n ih =>
     rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,ih,
       zpow_add,zpow_neg_one,Perm.mul_apply]
     rw [Perm.inv_eq_iff_eq];simp [Xp]
 have hXp_sc0 : ∀ (e1 e2:Fin d) (k:Fin g),Xp.SameCycle (e1,z0) (e2,k)↔k=z0∧x.SameCycle e1 e2:=by
   intro e1 e2 k;constructor
   · rintro ⟨n,hn⟩;rw [hXp_pow] at hn
     exact ⟨(congrArg Prod.snd hn).symm,⟨n,congrArg Prod.fst hn⟩⟩
   · rintro ⟨rfl,⟨n,hn⟩⟩;exact ⟨n,by rw [hXp_pow,hn]⟩
 have hXp_fix : ∀ (e:Fin d) (k:Fin g),k≠ z0→ Xp (e,k)=(e,k):=fun e k hk => by simp [Xp,hk]
 let φ : Fin d × Fin g ≃ Fin (d * g):=finProdFinEquiv
 let Φ : Perm (Fin d × Fin g) ≃* Perm (Fin (d * g)) :=
   MulEquiv.mk φ.permCongr (fun a b => by apply Equiv.ext;intro u;simp [Equiv.permCongr_apply])
 have hΦ_apply : ∀ (P:Perm (Fin d × Fin g)) (u:Fin d × Fin g),Φ P (φ u) = φ (P u):=fun P u => by
   simp [Φ,Equiv.permCongr_apply]
 let X := Φ Xp;let Y := Φ Yp;let Z := Φ Zp
 have hXYZ':X * Y * Z=1:=by
   change Φ Xp * Φ Yp * Φ Zp=1;rw [← map_mul,← map_mul,hXYZ,map_one]
 have htr':Transitive X Y Z:=by
   rw [_r hXYZ'];have htr_yz:=(_r hxyz).mp htr;let G:=Subgroup.closure ({Y,Z}:Set (Perm (Fin (d * g))))
   have hY_mem:Y ∈ G:=subset_closure (by simp)
   have hZ_mem:Z ∈ G:=subset_closure (by simp)
   have hlift_k : ∀ (e:Fin d) (k:Fin g),∃ p ∈ G,p (φ (e,z0)) = φ (e,k):=fun e k =>
     ⟨Y ^ k.val,G.pow_mem hY_mem _,by
       change (Φ Yp ^ k.val) (φ (e,z0)) = φ (e,k)
       rw [← map_pow,hΦ_apply,hYp_pow e k.val k.isLt]⟩
   have hlift_yz : ∀ p0 ∈ Subgroup.closure ({y,z}:Set (Perm (Fin d))),
       ∀ e:Fin d,∃ p ∈ G,p (φ (e,z0)) = φ (p0 e,z0):=by
     intro p0 hp0
     induction hp0 using closure_induction with
     | mem s hs =>
       intro e;rcases hs with rfl | rfl
       · exact ⟨Y ^ g,G.pow_mem hY_mem _,by
           change (Φ Yp ^ g) (φ (e,z0))=_
           rw [← map_pow,hΦ_apply,hYp_g]⟩
       · exact ⟨Z ^ g,G.pow_mem hZ_mem _,by
           change (Φ Zp ^ g) (φ (e,z0))=_
           rw [← map_pow,hΦ_apply,hZp_g]⟩
     | one => intro e;exact ⟨1,G.one_mem,rfl⟩
     | mul a b _ _ iha ihb =>
       intro e;rcases ihb e with ⟨pb,hpb,hb⟩;rcases iha (b e) with ⟨pa,hpa,ha⟩
       exact ⟨pa * pb,G.mul_mem hpa hpb,by rw [Perm.mul_apply,hb,ha];rfl⟩
     | inv a _ iha =>
       intro e;rcases iha (a⁻¹ e) with ⟨pa,hpa,ha⟩;refine ⟨pa⁻¹,G.inv_mem hpa,?_⟩;rw [Perm.inv_eq_iff_eq];simpa using ha.symm
   intro i j;rcases φ.surjective i with ⟨⟨ei,ki⟩,rfl⟩;rcases φ.surjective j with ⟨⟨ej,kj⟩,rfl⟩;rcases hlift_k ei ki with ⟨p1,hp1,h1⟩;rcases htr_yz ei ej with ⟨p0,hp0,h0⟩;rcases hlift_yz p0 hp0 ei with ⟨p2,hp2,h2⟩;rcases hlift_k ej kj with ⟨p3,hp3,h3⟩;refine ⟨p3 * p2 * p1⁻¹,G.mul_mem (G.mul_mem hp3 hp2) (G.inv_mem hp1),?_⟩;rw [Perm.mul_apply,Perm.mul_apply,Perm.inv_eq_iff_eq.mpr h1.symm,h2,h0,h3]
 have hsc_congr : ∀ (P:Perm (Fin d × Fin g)) (u v:Fin d × Fin g),
     (Φ P).SameCycle (φ u) (φ v)↔P.SameCycle u v:=by
   intro P u v;constructor
   · rintro ⟨n,hn⟩;refine ⟨n,?_⟩
     rw [← map_zpow,hΦ_apply] at hn;exact φ.injective hn
   · rintro ⟨n,hn⟩;refine ⟨n,?_⟩
     rw [← map_zpow,hΦ_apply,hn]
 have hoL_congr : ∀ (P:Perm (Fin d × Fin g)) (u:Fin d × Fin g),
     oL (Φ P) (φ u)=oL P u:=by
   intro P u;simp only [oL];refine card_bij (fun a _ => φ.symm a) ?_ ?_ ?_
   · intro a ha;rw [_q] at ha ⊢
     have:=(hsc_congr P u (φ.symm a)).mp (by simpa using ha);exact this
   · intro a1 _ a2 _ h;exact φ.symm.injective h
   · intro v hv;refine ⟨φ v,?_,φ.symm_apply_apply v⟩;rw [_q,hsc_congr];exact _q.mp hv
 have hoL_Y : ∀ (e:Fin d) (k:Fin g),oL Yp (e,k)=g * oL y e:=by
   intro e k
   have horb:_U Yp (e,k)=_U y e ×ˢ Finset.univ:=by
     ext ⟨e',k'⟩;simp [_q,hYp_sc_iff]
   rw [oL,horb,card_product,card_univ,Fintype.card_fin,mul_comm,← oL]
 have hoL_Z : ∀ (e:Fin d) (k:Fin g),oL Zp (e,k)=g * oL z e:=by
   intro e k
   have horb:_U Zp (e,k)=_U z e ×ˢ Finset.univ:=by
     ext ⟨e',k'⟩;simp [_q,hZp_sc_iff]
   rw [oL,horb,card_product,card_univ,Fintype.card_fin,mul_comm,← oL]
 have hoL_X0 : ∀ e:Fin d,oL Xp (e,z0)=oL x e:=by
   intro e;simp only [oL];refine card_bij (fun p _ => p.1) ?_ ?_ ?_
   · intro ⟨e',k'⟩ h;rw [_q,hXp_sc0] at h;exact _q.mpr h.2
   · intro ⟨e1,k1⟩ h1 ⟨e2,k2⟩ h2 heq;rw [_q,hXp_sc0] at h1 h2;exact Prod.ext heq (h1.1.trans h2.1.symm)
   · intro e' he';exact ⟨(e',z0),_q.mpr ((hXp_sc0 e e' z0).mpr ⟨rfl,_q.mp he'⟩),rfl⟩
 have hoL_Xk : ∀ (e:Fin d) (k:Fin g),k≠ z0→ oL Xp (e,k)=1:=fun e k hk =>
   (_ad Xp (e,k)).mpr (hXp_fix e k hk)
 have hmap_fct : ∀ (P:Perm (Fin d × Fin g)) (p:Perm (Fin d)),
     (∀ e k,oL P (e,k)=g * oL p e) →
     fullCycleType (Φ P)=(fullCycleType p).map (g * ·):=by
   intro P p hoL_P
   classical
   ext m
   by_cases hm0:m=0
   · subst hm0
     have h1:(fullCycleType (Φ P)).count 0=0:=count_eq_zero.mpr (fun h => by
       rcases _i h with ⟨u,hu⟩;exact (_cb _ u).ne' hu)
     have h2:((fullCycleType p).map (g * ·)).count 0=0:=count_eq_zero.mpr (fun h => by
       rcases mem_map.mp h with ⟨q,hq,h0⟩;rcases _i hq with ⟨u,hu⟩;have hq_pos:0 < q:=hu ▸ _cb p u
       exact (Nat.mul_pos (by omega:0 < g) hq_pos).ne' h0)
     rw [h1,h2]
   have hm_pos:0 < m:=Nat.pos_of_ne_zero hm0;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [_B]
   have hcard_eq:(Finset.univ.filter (fun u:Fin (d * g) => oL (Φ P) u=m)).card =
       (Finset.univ.filter (fun u:Fin d × Fin g => g * oL p u.1=m)).card:=by
     refine card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
     · intro u hu;rw [mem_filter] at hu ⊢;refine ⟨mem_univ _,?_⟩;have h1:=hoL_P (φ.symm u).1 (φ.symm u).2;rw [Prod.mk.eta] at h1;rw [← h1,← hoL_congr,Equiv.apply_symm_apply];exact hu.2
     · intro u1 _ u2 _ h;exact φ.symm.injective h
     · intro v hv;rw [mem_filter] at hv;refine ⟨φ v,?_,φ.symm_apply_apply v⟩;rw [mem_filter];refine ⟨mem_univ _,?_⟩;rw [hoL_congr,hoL_P];exact hv.2
   rw [hcard_eq]
   by_cases hdvd:g ∣ m
   · rcases hdvd with ⟨q,rfl⟩
     have hfilt:Finset.univ.filter (fun u:Fin d × Fin g => g * oL p u.1=g * q) =
         (Finset.univ.filter (fun e:Fin d => oL p e=q)) ×ˢ Finset.univ:=by
       ext ⟨e,k⟩;simp [Nat.mul_right_inj (by omega:g≠ 0)]
     rw [hfilt,card_product,card_univ,Fintype.card_fin,← _B]
     have hcnt:((fullCycleType p).map (g * ·)).count (g * q)=(fullCycleType p).count q:=by
       rw [Multiset.count_map_eq_count' (fun a => g * a) (fullCycleType p)
         (fun a b h => Nat.eq_of_mul_eq_mul_left (by omega) h) q]
     rw [hcnt];ring
   · have hemp:Finset.univ.filter (fun u:Fin d × Fin g => g * oL p u.1=m) = ∅ := by
       rw [Finset.filter_eq_empty_iff];intro ⟨e,k⟩ _ h;exact hdvd ⟨oL p e,h.symm⟩
     have hcnt0:((fullCycleType p).map (g * ·)).count m=0:=count_eq_zero.mpr (fun h => by
       rcases mem_map.mp h with ⟨q,_,hq⟩;exact hdvd ⟨q,hq.symm⟩)
     rw [hemp,Finset.card_empty,hcnt0,mul_zero]
 have hfx':fullCycleType X=(b.card+c.card - 1)::ₘMultiset.replicate (d * g - (b.card+c.card - 1)) 1:=by
   classical
   have hX_add:fullCycleType X=fullCycleType x+Multiset.replicate (d * (g - 1)) 1:=by
     ext m
     by_cases hm0:m=0
     · subst hm0
       have h1:(fullCycleType X).count 0=0:=count_eq_zero.mpr (fun h => by
         rcases _i h with ⟨u,hu⟩;exact (_cb _ u).ne' hu)
       have h2:(fullCycleType x+Multiset.replicate (d * (g - 1)) 1).count 0=0:=by
         simp only [count_add,Multiset.count_replicate,one_ne_zero,↓reduceIte,add_zero]
         exact count_eq_zero.mpr (fun h => by
           rcases _i h with ⟨u,hu⟩;exact (_cb _ u).ne' hu)
       rw [h1,h2]
     have hm_pos:0 < m:=Nat.pos_of_ne_zero hm0;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [_B,count_add,mul_add,_B]
     have hcard_eq:(Finset.univ.filter (fun u:Fin (d * g) => oL X u=m)).card =
         (Finset.univ.filter (fun u:Fin d × Fin g => oL Xp u=m)).card:=by
       refine card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
       · intro u hu;rw [mem_filter] at hu ⊢
         exact ⟨mem_univ _,by rw [← hoL_congr];simpa using hu.2⟩
       · intro u1 _ u2 _ h;exact φ.symm.injective h
       · intro v hv;rw [mem_filter] at hv
         exact ⟨φ v,mem_filter.mpr ⟨mem_univ _,by rw [hoL_congr];exact hv.2⟩,φ.symm_apply_apply v⟩
     rw [hcard_eq]
     by_cases hm1:m=1
     · subst hm1
       have hpart:Finset.univ.filter (fun u:Fin d × Fin g => oL Xp u=1) =
           ((Finset.univ.filter (fun e:Fin d => oL x e=1)) ×ˢ ({z0}:Finset (Fin g))) ∪
           (Finset.univ ×ˢ (Finset.univ.erase z0)):=by
         ext ⟨e,k⟩
         simp only [mem_filter,mem_univ,true_and,mem_union,Finset.mem_product,
           Finset.mem_singleton,mem_erase]
         by_cases hk:k=z0
         · subst hk;simp [hoL_X0]
         · simp [hk,hoL_Xk e k hk]
       rw [hpart,Finset.card_union_of_disjoint,card_product,card_product,
         Finset.card_singleton,mul_one,card_univ,Fintype.card_fin,
         Finset.card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
         Multiset.count_replicate_self,one_mul]
       rw [disjoint_left];intro ⟨e,k⟩ h1 h2;simp only [Finset.mem_product,Finset.mem_singleton,mem_erase] at h1 h2;exact h2.2.1 h1.2
     · have hfilt:Finset.univ.filter (fun u:Fin d × Fin g => oL Xp u=m) =
           (Finset.univ.filter (fun e:Fin d => oL x e=m)) ×ˢ ({z0}:Finset (Fin g)):=by
         ext ⟨e,k⟩
         simp only [mem_filter,mem_univ,true_and,Finset.mem_product,Finset.mem_singleton]
         by_cases hk:k=z0
         · subst hk;simp [hoL_X0]
         · simp [hk,hoL_Xk e k hk,Ne.symm hm1]
       rw [hfilt,card_product,Finset.card_singleton,mul_one,Multiset.count_replicate,
         if_neg (Ne.symm hm1),mul_zero,add_zero]
   rw [hX_add,hfx,cons_add,← replicate_add]
   congr 1
   have hkd:b.card+c.card - 1≤ d:=by
     have h1:=congrArg Multiset.sum hfx
     have hsumx:(fullCycleType x).sum=d:=by
       simp only [fullCycleType,sum_add,sum_replicate,smul_eq_mul,mul_one];have:=_aw x;omega
     rw [hsumx] at h1;simp only [sum_cons,sum_replicate,smul_eq_mul,mul_one] at h1;omega
   have:d - (b.card+c.card - 1)+d * (g - 1)=d * g - (b.card+c.card - 1):=by
     have hdg:d+d * (g - 1)=d * g:=by
       calc d+d * (g - 1)=d * 1+d * (g - 1):=by ring
         _=d * (1+(g - 1)):=by rw [← Nat.mul_add]
         _=d * g:=by congr 1;omega
     omega
   rw [this]
 have hcard_map:(b.map (g * ·)).card+(c.map (g * ·)).card - 1=b.card+c.card - 1:=by simp
 refine ⟨X,Y,Z,φ (gf,z0),hXYZ',htr',?_,?_,?_,?_,?_,?_⟩
 · rw [hcard_map,hoL_congr,hoL_X0,hgoL]
 · rw [hcard_map];exact hfx'
 · rw [← hfy];exact hmap_fct Yp y hoL_Y
 · rw [← hfz];exact hmap_fct Zp z hoL_Z
 · intro u;rcases φ.surjective u with ⟨⟨e,k⟩,rfl⟩;rcases hyf e with ⟨w,hw1,hw2⟩;refine ⟨φ (w,glast),(hsc_congr Yp _ _).mpr ((hYp_sc_iff e w k glast).mpr hw1),?_⟩
   have hYw:Y (φ (w,glast)) = φ (y w,z0):=by
     rw [show Y = Φ Yp from rfl,hΦ_apply]
     congr 1
     change (if h:glast.val+1 < g then (w,⟨glast.val+1,h⟩) else (y w,z0))=(y w,z0);rw [dif_neg hnot_glast]
   rw [hYw,hsc_congr,hXp_sc0];exact ⟨rfl,hw2⟩
 · intro u;rcases φ.surjective u with ⟨⟨e,k⟩,rfl⟩;rcases hzf e with ⟨w,hw1,hw2⟩;refine ⟨φ (w,glast),(hsc_congr Zp _ _).mpr ((hZp_sc_iff e w k glast).mpr hw1),?_⟩
   have hYw:Y (φ (w,glast)) = φ (y w,z0):=by
     rw [show Y = Φ Yp from rfl,hΦ_apply]
     congr 1
     change (if h:glast.val+1 < g then (w,⟨glast.val+1,h⟩) else (y w,z0))=(y w,z0);rw [dif_neg hnot_glast]
   rw [hYw,hsc_congr,hXp_sc0];exact ⟨rfl,hw2⟩

private lemma _aB {d xb yc : ℕ} {b c:Multiset ℕ}
   (hb3:3≤ b.card) (hc3:3≤ c.card)
   (hbpos : ∀ x ∈ b,0 < x) (hcpos : ∀ x ∈ c,0 < x)
   (hbsum:b.sum=d) (hcsum:c.sum=d)
   (hg1:(b+c).gcd=1) (hle:b.card+c.card - 1≤ d)
   (hxb_in:xb ∈ b) (hxb_b : ∀ y ∈ b,xb≤ y) (hxb_c : ∀ y ∈ c,xb≤ y)
   (hyc_in:yc ∈ c) (hxb_lt:xb < yc) :
   ∃ y ∈ c,xb < y ∧
     ((b.erase xb)+((y - xb)::ₘ(c.erase y))).gcd * (b.card+c.card - 2)≤ d - xb:=by
 set b_rest:=b.erase xb
 have hbr_sum:b_rest.sum=d - xb:=by
   have:=congrArg Multiset.sum (cons_erase hxb_in);rw [hbsum,sum_cons] at this;dsimp only [b_rest];omega
 have hbr_card:b_rest.card=b.card - 1:=card_erase_of_mem hxb_in;set c1:=(yc - xb)::ₘ(c.erase yc);set g1:=(b_rest+c1).gcd
 by_cases h1:g1 * (b.card+c.card - 2)≤ d - xb
 · exact ⟨yc,hyc_in,hxb_lt,h1⟩
 · have hxb_gap:xb≤ d+2 - (b.card+c.card) :=
     _av (by omega) (by omega) hbsum hcsum hle hxb_b hxb_c
   have hg1_ge2:2≤ g1:=by
     have hg1_pos:0 < g1:=_a5 (by simp [c1]) (fun z hz => by
       rcases mem_add.mp hz with h | h
       · exact hbpos z (mem_of_mem_erase h)
       · rcases mem_cons.mp h with rfl | h'
         · omega
         · exact hcpos z (mem_of_mem_erase h'))
     by_contra hlt;have hg1_1:g1=1:=by omega
     rw [hg1_1,one_mul] at h1;omega
   have hce_ne:c.erase yc≠ 0:=by
     intro h0;have:=congrArg Multiset.card h0;rw [card_erase_of_mem hyc_in] at this;simp at this;omega
   rcases exists_mem_of_ne_zero hce_ne with ⟨y2,hy2_er⟩;have hy2_in:y2 ∈ c:=mem_of_mem_erase hy2_er;have hg1_dvd_br : ∀ z ∈ b_rest,g1 ∣ z:=fun z hz => gcd_dvd (mem_add.mpr (Or.inl hz))
   have hg1_dvd_c1 : ∀ z ∈ c.erase yc,g1 ∣ z:=fun z hz =>
     gcd_dvd (mem_add.mpr (Or.inr (mem_cons_of_mem hz)))
   have hg1_dvd_sub1:g1 ∣ yc - xb:=gcd_dvd (mem_add.mpr (Or.inr (mem_cons_self _ _)))
   have hg1_ndvd_xb : ¬ g1 ∣ xb:=by
     intro hdvd
     have hdvd_yc:g1 ∣ yc:=by
       have:yc=(yc - xb)+xb:=by omega
       rw [this];exact Nat.dvd_add hg1_dvd_sub1 hdvd
     have hall : ∀ z ∈ b+c,g1 ∣ z:=by
       intro z hz;rcases mem_add.mp hz with h | h
       · by_cases hzx:z=xb;rwa [hzx];exact hg1_dvd_br z ((mem_erase_of_ne hzx).mpr h)
       · by_cases hzy:z=yc;rwa [hzy];exact hg1_dvd_c1 z ((mem_erase_of_ne hzy).mpr h)
     have h1':g1 ∣ (b+c).gcd:=Multiset.dvd_gcd.mpr hall
     rw [hg1] at h1';have:=Nat.le_of_dvd (by decide) h1';omega
   have hxb_lt2:xb < y2:=by
     have hle2:xb≤ y2:=hxb_c y2 hy2_in;have hne2:y2≠ xb:=fun h => hg1_ndvd_xb (h ▸ hg1_dvd_c1 y2 hy2_er);omega
   set c2:=(y2 - xb)::ₘ(c.erase y2);set g2:=(b_rest+c2).gcd
   by_cases h2:g2 * (b.card+c.card - 2)≤ d - xb
   · exact ⟨y2,hy2_in,hxb_lt2,h2⟩
   · exfalso
     have hg2_ge2:2≤ g2:=by
       have hg2_pos:0 < g2:=_a5 (by simp [c2]) (fun z hz => by
         rcases mem_add.mp hz with h | h
         · exact hbpos z (mem_of_mem_erase h)
         · rcases mem_cons.mp h with rfl | h'
           · omega
           · exact hcpos z (mem_of_mem_erase h'))
       by_contra hlt;have hg2_1:g2=1:=by omega
       rw [hg2_1,one_mul] at h2;omega
     have hg2_dvd_br : ∀ z ∈ b_rest,g2 ∣ z:=fun z hz => gcd_dvd (mem_add.mpr (Or.inl hz))
     have hg2_dvd_c2 : ∀ z ∈ c.erase y2,g2 ∣ z:=fun z hz =>
       gcd_dvd (mem_add.mpr (Or.inr (mem_cons_of_mem hz)))
     have hcop:Nat.Coprime g1 g2:=by
       rw [Nat.Coprime];apply Nat.eq_one_of_dvd_one;set p:=Nat.gcd g1 g2;have hp1:p ∣ g1:=Nat.gcd_dvd_left g1 g2;have hp2:p ∣ g2:=Nat.gcd_dvd_right g1 g2;have hp_yc:p ∣ yc:=dvd_trans hp2 (hg2_dvd_c2 yc (_c5 hyc_in hy2_er))
       have hp_xb:p ∣ xb:=by
         have hsub:p ∣ yc - xb:=dvd_trans hp1 hg1_dvd_sub1
         have:xb=yc - (yc - xb):=by omega
         rw [this];exact Nat.dvd_sub hp_yc hsub
       have hall : ∀ z ∈ b+c,p ∣ z:=by
         intro z hz;rcases mem_add.mp hz with h | h
         · by_cases hzx:z=xb;rwa [hzx];exact dvd_trans hp1 (hg1_dvd_br z ((mem_erase_of_ne hzx).mpr h))
         · by_cases hzy:z=yc;rwa [hzy];exact dvd_trans hp1 (hg1_dvd_c1 z ((mem_erase_of_ne hzy).mpr h))
       rw [← hg1];exact Multiset.dvd_gcd.mpr hall
     have hbr_ge:b_rest.card * (g1 * g2)≤ b_rest.sum:=by
       apply _h;intro z hz;exact Nat.le_of_dvd (hbpos z (mem_of_mem_erase hz)) (hcop.mul_dvd_of_dvd_of_dvd (hg1_dvd_br z hz) (hg2_dvd_br z hz))
     set c_rem:=(c.erase yc).erase y2
     have hcr_card:c_rem.card=c.card - 2:=by
       dsimp only [c_rem];rw [card_erase_of_mem hy2_er,card_erase_of_mem hyc_in];simp only [Nat.pred_eq_sub_one];omega
     have hcr_ge:c_rem.card * (g1 * g2)≤ c_rem.sum:=by
       apply _h;intro z hz;have hz1:z ∈ c.erase yc:=mem_of_mem_erase hz;have hzc:z ∈ c:=mem_of_mem_erase hz1
       have hz2:z ∈ c.erase y2:=by
         have h1':=cons_erase hy2_er;have h2':=cons_erase hyc_in
         have h3':c=y2::ₘyc::ₘc_rem:=by
           rw [← h2',← h1',cons_swap]
         have h4':c.erase y2=yc::ₘc_rem:=by rw [h3',erase_cons_head]
         rw [h4'];exact mem_cons_of_mem hz
       exact Nat.le_of_dvd (hcpos z hzc) (hcop.mul_dvd_of_dvd_of_dvd (hg1_dvd_c1 z hz1) (hg2_dvd_c2 z hz2))
     have hcr_sum_le:c_rem.sum+2≤ d - xb:=by
       have h1':=congrArg Multiset.sum (cons_erase hy2_er);have h2':=congrArg Multiset.sum (cons_erase hyc_in);rw [hcsum,sum_cons] at h2';rw [sum_cons] at h1';have hyc_pos:=hcpos yc hyc_in;dsimp only [c_rem];omega
     have hsum_ineq:(b.card+c.card - 3) * (g1 * g2)+2≤ 2 * (d - xb):=by
       have hA:(b.card - 1) * (g1 * g2)≤ d - xb:=by rwa [hbr_card,hbr_sum] at hbr_ge
       have hB:(c.card - 2) * (g1 * g2)+2≤ d - xb:=by
         rw [hcr_card] at hcr_ge;omega
       have hC:(b.card+c.card - 3) * (g1 * g2)=(b.card - 1) * (g1 * g2)+(c.card - 2) * (g1 * g2):=by
         rw [← Nat.add_mul];congr 1;omega
       omega
     have hne_g:g1≠ g2:=by
       intro heq
       have:g1 ∣ Nat.gcd g1 g1:=by rw [Nat.gcd_self]
       rw [Nat.Coprime,← heq] at hcop;rw [hcop] at this
       have:=Nat.le_of_dvd (by decide) this;omega
     set mn:=min g1 g2
     have hmn_pos:0 < mn:=by omega
     have h3mn:3 * mn≤ g1 * g2:=by
       by_cases hle':g1≤ g2
       · have hmn_eq:mn=g1:=min_eq_left hle'
         have hg2_3:3≤ g2:=by omega
         rw [hmn_eq,mul_comm 3 g1];exact Nat.mul_le_mul_left g1 hg2_3
       · have hmn_eq:mn=g2:=min_eq_right (le_of_not_ge hle')
         have hg1_3:3≤ g1:=by omega
         rw [hmn_eq];exact Nat.mul_le_mul_right g2 hg1_3
     have hmn_lt:d - xb < mn * (b.card+c.card - 2):=by
       by_cases hle':g1≤ g2
       · have hmn_eq:mn=g1:=min_eq_left hle';rw [hmn_eq];omega
       · have hmn_eq:mn=g2:=min_eq_right (le_of_not_ge hle');rw [hmn_eq];omega
     have hcontra:3 * mn * (b.card+c.card - 3) < 2 * mn * (b.card+c.card - 2):=by
       have hL:(b.card+c.card - 3) * (3 * mn)≤ (b.card+c.card - 3) * (g1 * g2) :=
         Nat.mul_le_mul_left _ h3mn
       have hL':3 * mn * (b.card+c.card - 3)=(b.card+c.card - 3) * (3 * mn):=by ring
       have hR':2 * mn * (b.card+c.card - 2)=2 * (mn * (b.card+c.card - 2)):=by ring
       omega
     have hcontra2:mn * (3 * (b.card+c.card - 3)) < mn * (2 * (b.card+c.card - 2)):=by
       calc mn * (3 * (b.card+c.card - 3))=3 * mn * (b.card+c.card - 3):=by ring
         _ < 2 * mn * (b.card+c.card - 2):=hcontra
         _=mn * (2 * (b.card+c.card - 2)):=by ring
     have hcontra3:3 * (b.card+c.card - 3) < 2 * (b.card+c.card - 2) :=
       Nat.lt_of_mul_lt_mul_left hcontra2
     omega

private lemma _v (n : ℕ) :
   ∀ {d : ℕ} {b c:Multiset ℕ},
   b.card+c.card=n →
   b≠ 0→ c≠ 0 →
   (∀ x ∈ b,0 < x)→ (∀ x ∈ c,0 < x) →
   b.sum=d→ c.sum=d →
   (b+c).gcd * (b.card+c.card - 1)≤ d →
   _e d b c:=by
 induction n using Nat.strong_induction_on with
 | h n ih =>
   have h_gcd1 : ∀ {d : ℕ} {b c:Multiset ℕ},
       b.card+c.card=n →
       b≠ 0→ c≠ 0 →
       (∀ x ∈ b,0 < x)→ (∀ x ∈ c,0 < x) →
       b.sum=d→ c.sum=d →
       (b+c).gcd=1→ b.card+c.card - 1≤ d →
       _e d b c:=by
     intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgcd hle;have hb_pos_c:1≤ b.card:=card_pos.mpr hb0;have hc_pos_c:1≤ c.card:=card_pos.mpr hc0
     by_cases hb1:b.card=1
     · rcases card_eq_one.mp hb1 with ⟨bv,rfl⟩
       have hbv:bv=d:=by simpa using hbsum
       subst bv
       have hn1:1+c.card=n:=by simpa using hn
       by_cases hc1:c.card=1
       · rcases card_eq_one.mp hc1 with ⟨cv,rfl⟩
         have hcv:cv=d:=by simpa using hcsum
         subst cv
         have hd1:d=1:=by
           have hdvd:d ∣ ({d}+{d}:Multiset ℕ).gcd:=Multiset.dvd_gcd.mpr (fun x hx => by
             simp only [mem_add,mem_singleton] at hx
             rcases hx with rfl | rfl <;> exact dvd_refl _)
           rw [hgcd] at hdvd
           have hd_pos:0 < d:=hbpos d (by simp)
           have:=Nat.le_of_dvd (by decide) hdvd
           omega
         subst hd1;exact _bR
       · rcases exists_mem_of_ne_zero hc0 with ⟨c0,hc0_in⟩;set c_rest:=c.erase c0
         have hcr_ne:c_rest≠ 0:=by
           intro h0;have:=congrArg Multiset.card h0;rw [card_erase_of_mem hc0_in] at this;simp at this;omega
         have hcr_pos : ∀ x ∈ c_rest,0 < x:=fun x hx => hcpos x (mem_of_mem_erase hx)
         have hcr_sum:c_rest.sum=d - c0:=by
           have:=congrArg Multiset.sum (cons_erase hc0_in);rw [hcsum,sum_cons] at this;dsimp only [c_rest];omega
         have hc0_lt:c0 < d:=by
           rcases exists_mem_of_ne_zero hcr_ne with ⟨z,hz⟩;have h1:=le_sum_of_mem hz;have h2:=hcr_pos z hz;omega
         have hcr_card:c_rest.card=c.card - 1:=card_erase_of_mem hc0_in
         have hgd':({d - c0}+c_rest).gcd * (({d - c0}:Multiset ℕ).card+c_rest.card - 1)≤ d - c0:=by
           have h1:c_rest.card * ({d - c0}+c_rest).gcd≤ c_rest.sum :=
             _h (fun z hz => Nat.le_of_dvd (hcr_pos z hz)
               (gcd_dvd (mem_add.mpr (Or.inr hz))))
           simp only [card_singleton];rw [hcr_sum] at h1
           have:1+c_rest.card - 1=c_rest.card:=by omega
           rw [this,mul_comm];exact h1
         have hsub:=ih (n - 1) (by omega) (d:=d - c0) (b:={d - c0}) (c:=c_rest)
           (by simp [hcr_card];omega) (by simp) hcr_ne (by intro x hx;simp at hx;omega) hcr_pos
           (by simp) hcr_sum hgd'
         have hsub_s:=_E hsub
         have hcr_le:c_rest.card+(0:Multiset ℕ).card≤ d - c0:=by
           have:=_h (m:=1) (s:=c_rest) (fun z hz => hcr_pos z hz);simp [hcr_sum] at this ⊢;omega
         have hatt:=_R (d:=d - c0) (m:=c0) (y0:=d) (b:=c_rest) (c:=0)
           (hcpos c0 hc0_in) hc0_lt hcr_le hsub_s
         have hres:=_E (_T (d':=d) (by omega) hatt)
         rwa [cons_erase hc0_in] at hres
     · by_cases hc1:c.card=1
       · rcases card_eq_one.mp hc1 with ⟨cv,rfl⟩
         have hcv:cv=d:=by simpa using hcsum
         subst cv
         have hn1:b.card+1=n:=by simpa using hn
         rcases exists_mem_of_ne_zero hb0 with ⟨b0,hb0_in⟩;set b_rest:=b.erase b0
         have hbr_ne:b_rest≠ 0:=by
           intro h0;have:=congrArg Multiset.card h0;rw [card_erase_of_mem hb0_in] at this;simp at this;omega
         have hbr_pos : ∀ x ∈ b_rest,0 < x:=fun x hx => hbpos x (mem_of_mem_erase hx)
         have hbr_sum:b_rest.sum=d - b0:=by
           have:=congrArg Multiset.sum (cons_erase hb0_in);rw [hbsum,sum_cons] at this;dsimp only [b_rest];omega
         have hb0_lt:b0 < d:=by
           rcases exists_mem_of_ne_zero hbr_ne with ⟨z,hz⟩;have h1:=le_sum_of_mem hz;have h2:=hbr_pos z hz;omega
         have hbr_card:b_rest.card=b.card - 1:=card_erase_of_mem hb0_in
         have hgd':(b_rest+{d - b0}).gcd * (b_rest.card+({d - b0}:Multiset ℕ).card - 1)≤ d - b0:=by
           have h1:b_rest.card * (b_rest+{d - b0}).gcd≤ b_rest.sum :=
             _h (fun z hz => Nat.le_of_dvd (hbr_pos z hz)
               (gcd_dvd (mem_add.mpr (Or.inl hz))))
           simp only [card_singleton];rw [hbr_sum] at h1
           have:b_rest.card+1 - 1=b_rest.card:=by omega
           rw [this,mul_comm];exact h1
         have hsub:=ih (n - 1) (by omega) (d:=d - b0) (b:=b_rest) (c:={d - b0})
           (by simp [hbr_card];omega) hbr_ne (by simp) hbr_pos (by intro x hx;simp at hx;omega)
           hbr_sum (by simp) hgd'
         have hbr_le:b_rest.card+(0:Multiset ℕ).card≤ d - b0:=by
           have:=_h (m:=1) (s:=b_rest) (fun z hz => hbr_pos z hz);simp [hbr_sum] at this ⊢;omega
         have hatt:=_R (d:=d - b0) (m:=b0) (y0:=d) (b:=b_rest) (c:=0)
           (hbpos b0 hb0_in) hb0_lt hbr_le hsub
         have hres:=_T (d':=d) (by omega) hatt
         rwa [cons_erase hb0_in] at hres
       ·
         have hb2:2≤ b.card:=by omega
         have hc2:2≤ c.card:=by omega
         have hcase_card2 : ∀ {b' c':Multiset ℕ},
             b'.card=2→ 2≤ c'.card→ b'.card+c'.card=n →
             (∀ x ∈ b',0 < x)→ (∀ x ∈ c',0 < x) →
             b'.sum=d→ c'.sum=d→ (b'+c').gcd=1→ b'.card+c'.card - 1≤ d →
             _e d b' c':=by
           intro b' c' hb'2 hc'2 hn' hb'pos hc'pos hb'sum hc'sum hgcd' hle';rcases Multiset.card_eq_two.mp hb'2 with ⟨u1,u2,rfl⟩
           have hord : ∃ b1 b2 : ℕ,({u1,u2}:Multiset ℕ)={b1,b2}∧b1≤ b2:=by
             by_cases h12:u1≤ u2
             · exact ⟨u1,u2,rfl,h12⟩
             · exact ⟨u2,u1,pair_comm u1 u2,by omega⟩
           rcases hord with ⟨b1,b2,hpair,hb12⟩;rw [hpair] at hb'pos hb'sum hgcd' hle' hn' ⊢
           have hn'':2+c'.card=n:=by simpa using hn'
           have hle'':2+c'.card - 1≤ d:=by simpa using hle'
           have hc'_ne:c'≠ 0:=card_pos.mp (by omega)
           rcases _aK hc'_ne with ⟨cmax,hcmax_in,hcmax_ge⟩
           have hb1_pos:0 < b1:=hb'pos b1 (by simp)
           have hb2_pos:0 < b2:=hb'pos b2 (by simp)
           have hb12_sum:b1+b2=d:=by simpa using hb'sum
           by_cases hlt_max:b1 < cmax
           · set c_er:=c'.erase cmax;set c2:=(cmax - b1)::ₘc_er
             have hc2_sum:c2.sum=d - b1:=by
               have:=congrArg Multiset.sum (cons_erase hcmax_in);rw [hc'sum,sum_cons] at this;simp only [c2,c_er,sum_cons];omega
             have hc2_pos : ∀ z ∈ c2,0 < z:=fun z hz => by
               rcases mem_cons.mp hz with rfl | h'
               · omega
               · exact hc'pos z (mem_of_mem_erase h')
             have hc2_card:c2.card=c'.card:=by
               simp only [c2,card_cons,c_er,card_erase_of_mem hcmax_in,Nat.pred_eq_sub_one];omega
             have hgd2:({b2}+c2).gcd * (({b2}:Multiset ℕ).card+c2.card - 1)≤ d - b1:=by
               have h1:c2.card * ({b2}+c2).gcd≤ c2.sum :=
                 _h (fun z hz => Nat.le_of_dvd (hc2_pos z hz)
                   (gcd_dvd (mem_add.mpr (Or.inr hz))))
               simp only [card_singleton];rw [hc2_sum] at h1
               have:1+c2.card - 1=c2.card:=by omega
               rw [this,mul_comm];exact h1
             have hsub:=ih (n - 1) (by omega) (d:=d - b1) (b:={b2}) (c:=c2)
               (by simp [hc2_card];omega) (by simp) (by simp [c2])
               (fun z hz => by simp at hz;omega) hc2_pos (by simp;omega) hc2_sum hgd2
             have hle_att:({b2}:Multiset ℕ).card+c_er.card≤ d - b1:=by
               have h1:=_h (m:=1) (s:=c2) (fun z hz => hc2_pos z hz);simp only [mul_one,hc2_sum,c2,card_cons] at h1;simp only [card_singleton];omega
             have hatt:=_R (d:=d - b1) (m:=b1) (y0:=cmax) (b:={b2}) (c:=c_er)
               hb1_pos hlt_max hle_att hsub
             have hres:=_T (d':=d) (by omega) hatt
             have hbe:(b1::ₘ({b2}:Multiset ℕ))={b1,b2}:=rfl;rw [hbe,cons_erase hcmax_in] at hres;exact hres
           ·
             rcases _au hc'_ne with ⟨x,hx_in,hx_le⟩;set c_er:=c'.erase x
             have hcer_ne:c_er≠ 0:=by
               intro h0;have:=congrArg Multiset.card h0;rw [card_erase_of_mem hx_in] at this;simp at this;omega
             have hcer_pos : ∀ z ∈ c_er,0 < z:=fun z hz => hc'pos z (mem_of_mem_erase hz)
             have hcer_sum:c_er.sum=d - x:=by
               have:=congrArg Multiset.sum (cons_erase hx_in);rw [hc'sum,sum_cons] at this;dsimp only [c_er];omega
             have hcer_card:c_er.card=c'.card - 1:=card_erase_of_mem hx_in
             have hx_lt_b2:x < b2:=by
               by_contra hge
               have hxe:x=b2:=by have:=hx_le cmax hcmax_in;omega
               have hb1e:b1=b2:=by have:=hx_le cmax hcmax_in;omega
               have hcall : ∀ z ∈ c',z=b2:=fun z hz => by
                 have:=hx_le z hz;have:=hcmax_ge z hz;omega
               have hcs:c'.sum=c'.card * b2:=by
                 have h1:c'=Multiset.replicate c'.card b2:=eq_replicate.mpr ⟨rfl,hcall⟩
                 conv_lhs => rw [h1];simp [smul_eq_mul]
               have hgcd_all:b2 ∣ ({b1,b2}+c').gcd:=Multiset.dvd_gcd.mpr (fun z hz => by
                 rcases mem_add.mp hz with h | h
                 · simp at h;rcases h with rfl | rfl
                   · rw [hb1e]
                   · exact dvd_refl _
                 · rw [hcall z h])
               rw [hgcd'] at hgcd_all
               have hb2_1:b2=1:=by have:=Nat.le_of_dvd (by decide) hgcd_all;omega
               rw [hb2_1] at hb1e hcs hb12_sum hle';simp at hle' hcs hb12_sum;omega
             have hx_le_gap:x≤ d+2 - (2+c'.card) :=
               _av (b:={b1,b2}) (c:=c') (by simp) hc'2 (by simp;omega) hc'sum
                 (by simp at hle' ⊢;omega) (fun z hz => by simp at hz;rcases hz with rfl | rfl <;> have:=hx_le cmax hcmax_in <;> omega) hx_le
             have htry_b2:(({b1,b2 - x}:Multiset ℕ)+c_er).gcd * (2+c_er.card - 1)≤ d - x→ _e d {b1,b2} c':=by
               intro hgd1
               have hsub:=ih (n - 1) (by omega) (d:=d - x) (b:={b1,b2 - x}) (c:=c_er)
                 (by simp [hcer_card];omega) (by simp) hcer_ne
                 (fun z hz => by simp at hz;rcases hz with rfl | rfl <;> omega) hcer_pos
                 (by simp;omega) hcer_sum (by simpa using hgd1)
               have hsub_s:=_E hsub;have hpair_sw:({b1,b2 - x}:Multiset ℕ)=(b2 - x)::ₘ{b1}:=pair_comm _ _;rw [hpair_sw] at hsub_s
               have hatt:=_R (d:=d - x) (m:=x) (y0:=b2) (b:=c_er) (c:={b1})
                 (hc'pos x hx_in) hx_lt_b2 (by simp [hcer_card];omega) hsub_s
               have hres:=_E (_T (d':=d) (by omega) hatt)
               have hbe:(b2::ₘ({b1}:Multiset ℕ))={b1,b2}:=pair_comm _ _;rw [hbe,cons_erase hx_in] at hres;exact hres
             by_cases hgd1:(({b1,b2 - x}:Multiset ℕ)+c_er).gcd * (2+c_er.card - 1)≤ d - x
             · exact htry_b2 hgd1
             ·
               set g1:=(({b1,b2 - x}:Multiset ℕ)+c_er).gcd;have hgd1_gt:d - x < g1 * (2+c_er.card - 1):=Nat.lt_of_not_le hgd1
               have hg1_pos:0 < g1:=_a5 (by simp) (fun z hz => by
                 rcases mem_add.mp hz with h | h
                 · simp at h;rcases h with rfl | rfl <;> omega
                 · exact hcer_pos z h)
               have hg1_dvd_cer : ∀ z ∈ c_er,g1 ∣ z:=fun z hz => gcd_dvd (mem_add.mpr (Or.inr hz))
               have hg1_ge:c_er.card * g1≤ d - x:=by
                 rw [← hcer_sum];exact _h (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg1_dvd_cer z hz))
               have hg1_dvd_sum:g1 ∣ d - x:=by
                 have h1:g1 ∣ b1:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                 have h2:g1 ∣ b2 - x:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                 have:d - x=b1+(b2 - x):=by omega
                 rw [this];exact Nat.dvd_add h1 h2
               have hcer_eq_g1:d - x=c_er.card * g1:=by
                 rcases hg1_dvd_sum with ⟨q,hq⟩
                 have hq1:c_er.card≤ q:=Nat.le_of_mul_le_mul_left (by rw [mul_comm,← hq];exact hg1_ge) hg1_pos
                 have hq2:q < c_er.card+1:=by
                   have:g1 * q < g1 * (2+c_er.card - 1):=by rw [← hq];exact hgd1_gt
                   have:=Nat.lt_of_mul_lt_mul_left this;omega
                 have hqe:q=c_er.card:=by omega
                 rw [hq,hqe,mul_comm]
               have hall_g1 : ∀ z ∈ c_er,z=g1:=by
                 intro z hz;have hz_ge:g1≤ z:=Nat.le_of_dvd (hcer_pos z hz) (hg1_dvd_cer z hz)
                 by_contra hne
                 have hz_gt:g1+1≤ z:=by omega
                 have hrest:=_h (s:=c_er.erase z) (m:=g1)
                   (fun w hw => Nat.le_of_dvd (hcer_pos w (mem_of_mem_erase hw))
                     (hg1_dvd_cer w (mem_of_mem_erase hw)))
                 have hs:=congrArg Multiset.sum (cons_erase hz);have hc':=card_erase_of_mem hz;rw [hc',Nat.pred_eq_sub_one] at hrest;rw [hcer_sum,hcer_eq_g1,sum_cons] at hs
                 have:c_er.card * g1=(c_er.card - 1) * g1+g1:=by
                   have h1:1≤ c_er.card:=card_pos.mpr hcer_ne
                   conv_lhs => rw [(by omega:c_er.card=(c_er.card - 1)+1)]
                   rw [Nat.add_mul,one_mul]
                 omega
               have hg1_ndvd_x : ¬ g1 ∣ x:=by
                 intro hdx
                 have hdb1:g1 ∣ b1:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                 have hdb2x:g1 ∣ b2 - x:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                 have hdb2:g1 ∣ b2:=by
                   have:b2=(b2 - x)+x:=by omega
                   rw [this];exact Nat.dvd_add hdb2x hdx
                 have hall : ∀ z ∈ ({b1,b2}:Multiset ℕ)+c',g1 ∣ z:=by
                   intro z hz;rcases mem_add.mp hz with h | h
                   · simp at h;rcases h with rfl | rfl
                     · exact hdb1
                     · exact hdb2
                   · by_cases hzx:z=x
                     · rwa [hzx]
                     · exact hg1_dvd_cer z ((mem_erase_of_ne hzx).mpr h)
                 have h1:=Multiset.dvd_gcd.mpr hall;rw [hgcd'] at h1
                 have hg1_1:g1=1:=by have:=Nat.le_of_dvd (by decide) h1;omega
                 rw [hg1_1,one_mul] at hgd1_gt;omega
               have hx_lt_b1:x < b1:=by
                 rcases exists_mem_of_ne_zero hcer_ne with ⟨z0,hz0⟩;have hz0_eq:z0=g1:=hall_g1 z0 hz0;have hz0_in:z0 ∈ c':=mem_of_mem_erase hz0;have hle1:x≤ g1:=hz0_eq ▸ hx_le z0 hz0_in;have hne1:x≠ g1:=fun h => hg1_ndvd_x (h ▸ dvd_refl g1);have hle2:g1≤ b1:=le_trans (hz0_eq ▸ hcmax_ge z0 hz0_in) (le_of_not_gt hlt_max);omega
               set g2:=(({b2,b1 - x}:Multiset ℕ)+c_er).gcd
               have hgd2:g2 * (2+c_er.card - 1)≤ d - x:=by
                 by_contra h2
                 have h2_gt:d - x < g2 * (2+c_er.card - 1):=Nat.lt_of_not_le h2;have hg2_dvd_cer : ∀ z ∈ c_er,g2 ∣ z:=fun z hz => gcd_dvd (mem_add.mpr (Or.inr hz))
                 have hg2_ge:c_er.card * g2≤ d - x:=by
                   rw [← hcer_sum];exact _h (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg2_dvd_cer z hz))
                 have hg2_dvd_sum:g2 ∣ d - x:=by
                   have h1:g2 ∣ b2:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                   have h2':g2 ∣ b1 - x:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                   have:d - x=b2+(b1 - x):=by omega
                   rw [this];exact Nat.dvd_add h1 h2'
                 rcases hg2_dvd_sum with ⟨q,hq⟩
                 have hg2_pos:0 < g2:=_a5 (by simp) (fun z hz => by
                   rcases mem_add.mp hz with h | h
                   · simp at h;rcases h with rfl | rfl <;> omega
                   · exact hcer_pos z h)
                 have hq1:c_er.card≤ q:=Nat.le_of_mul_le_mul_left (by rw [mul_comm,← hq];exact hg2_ge) hg2_pos
                 have hq2:q < c_er.card+1:=by
                   have:g2 * q < g2 * (2+c_er.card - 1):=by rw [← hq];exact h2_gt
                   have:=Nat.lt_of_mul_lt_mul_left this;omega
                 have hcer_eq_g2:d - x=c_er.card * g2:=by rw [hq,(by omega:q=c_er.card),mul_comm]
                 have hg12:g1=g2:=Nat.eq_of_mul_eq_mul_left (card_pos.mpr hcer_ne) (hcer_eq_g1.symm.trans hcer_eq_g2)
                 have hdb2:g1 ∣ b2:=hg12 ▸ gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                 have hdb2x:g1 ∣ b2 - x:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                 have:x=b2 - (b2 - x):=by omega
                 exact hg1_ndvd_x (this ▸ Nat.dvd_sub hdb2 hdb2x)
               have hsub:=ih (n - 1) (by omega) (d:=d - x) (b:={b2,b1 - x}) (c:=c_er)
                 (by simp [hcer_card];omega) (by simp) hcer_ne
                 (fun z hz => by simp at hz;rcases hz with rfl | rfl <;> omega) hcer_pos
                 (by simp;omega) hcer_sum
                 (by change g2 * (({b2,b1 - x}:Multiset ℕ).card+c_er.card - 1)≤ d - x;simpa using hgd2)
               have hsub_s:=_E hsub;have hpair_sw:({b2,b1 - x}:Multiset ℕ)=(b1 - x)::ₘ{b2}:=pair_comm _ _;rw [hpair_sw] at hsub_s
               have hatt:=_R (d:=d - x) (m:=x) (y0:=b1) (b:=c_er) (c:={b2})
                 (hc'pos x hx_in) hx_lt_b1 (by simp [hcer_card];omega) hsub_s
               have hres:=_E (_T (d':=d) (by omega) hatt)
               have hbe:(b1::ₘ({b2}:Multiset ℕ))={b1,b2}:=rfl;rw [hbe,cons_erase hx_in] at hres;exact hres
         by_cases hb2':b.card=2
         · exact hcase_card2 hb2' hc2 hn hbpos hcpos hbsum hcsum hgcd hle
         · by_cases hc2':c.card=2
           · exact _E (hcase_card2 hc2' hb2 (by omega) hcpos hbpos hcsum hbsum
               (by rwa [add_comm]) (by omega))
           · have hb3:3≤ b.card:=by omega
             have hc3:3≤ c.card:=by omega
             rcases _au hb0 with ⟨xb,hxb_in,hxb_le⟩;rcases _au hc0 with ⟨xc,hxc_in,hxc_le⟩;rcases _aK hc0 with ⟨yc,hyc_in,hyc_ge⟩;rcases _aK hb0 with ⟨yb,hyb_in,hyb_ge⟩
             have hnot_all_eq : ¬ (yc≤ xb∧yb≤ xc):=by
               rintro ⟨h1,h2⟩
               have hall : ∀ z ∈ b+c,z=xb:=by
                 intro z hz;rcases mem_add.mp hz with h | h
                 · have:=hxb_le z h;have:=hyb_ge z h;have:=hxc_le yc hyc_in;omega
                 · have:=hxc_le z h;have:=hyc_ge z h;have:=hxb_le yb hyb_in;omega
               have hgd_xb:xb ∣ (b+c).gcd:=Multiset.dvd_gcd.mpr (fun z hz => by rw [hall z hz])
               rw [hgcd] at hgd_xb
               have hxb1:xb=1:=by
                 have:=hbpos xb hxb_in;have:=Nat.le_of_dvd (by decide) hgd_xb;omega
               have hbs:b.sum=b.card:=by
                 have h1':b=Multiset.replicate b.card 1:=eq_replicate.mpr ⟨rfl,fun z hz => hxb1 ▸ hall z (mem_add.mpr (Or.inl hz))⟩
                 conv_lhs => rw [h1'];simp
               have hcs:c.sum=c.card:=by
                 have h1':c=Multiset.replicate c.card 1:=eq_replicate.mpr ⟨rfl,fun z hz => hxb1 ▸ hall z (mem_add.mpr (Or.inr hz))⟩
                 conv_lhs => rw [h1'];simp
               omega
             by_cases hside:xb≤ xc∧xb < yc
             · rcases _aB hb3 hc3 hbpos hcpos hbsum hcsum hgcd hle
                   hxb_in hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz)) hyc_in hside.2 with
                 ⟨y,hy_in,hxb_lty,hgd_next⟩
               set b_er:=b.erase xb;set c_er:=c.erase y
               have hber_sum:b_er.sum=d - xb:=by
                 have:=congrArg Multiset.sum (cons_erase hxb_in);rw [hbsum,sum_cons] at this;dsimp only [b_er];omega
               have hcer_sum:((y - xb)::ₘc_er).sum=d - xb:=by
                 have:=congrArg Multiset.sum (cons_erase hy_in);rw [hcsum,sum_cons] at this;simp only [sum_cons,c_er];omega
               have hber_card:b_er.card=b.card - 1:=card_erase_of_mem hxb_in;have hcer_card:c_er.card=c.card - 1:=card_erase_of_mem hy_in
               have hxb_gap:xb≤ d+2 - (b.card+c.card) :=
                 _av hb2 hc2 hbsum hcsum hle hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz))
               have hsub:=ih (n - 1) (by omega) (d:=d - xb) (b:=b_er) (c:=(y - xb)::ₘc_er)
                 (by simp [hber_card,hcer_card];omega)
                 (card_pos.mp (by omega)) (by simp)
                 (fun z hz => hbpos z (mem_of_mem_erase hz))
                 (fun z hz => by rcases mem_cons.mp hz with rfl | h';omega;exact hcpos z (mem_of_mem_erase h'))
                 hber_sum hcer_sum (by simpa [hber_card,hcer_card,(by omega:b.card - 1+(c.card - 1+1) - 1=b.card+c.card - 2)] using hgd_next)
               have hatt:=_R (d:=d - xb) (m:=xb) (y0:=y) (b:=b_er) (c:=c_er)
                 (hbpos xb hxb_in) hxb_lty (by omega) hsub
               have hxb_le_d:xb≤ d:=hbsum ▸ le_sum_of_mem hxb_in
               have hres:=_T (d':=d) (by omega) hatt
               rw [cons_erase hxb_in,cons_erase hy_in] at hres;exact hres
             · have hside2:xc≤ xb∧xc < yb:=by
                 have h1:xb≤ yb:=hxb_le yb hyb_in;have h2:xc≤ yc:=hxc_le yc hyc_in
                 by_cases hle':xb≤ xc
                 · have:yc≤ xb:=by omega
                   omega
                 · omega
               rcases _aB hc3 hb3 hcpos hbpos hcsum hbsum (by rwa [add_comm]) (by omega)
                   hxc_in hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz)) hyb_in hside2.2 with
                 ⟨y,hy_in,hxc_lty,hgd_next⟩
               set c_er:=c.erase xc;set b_er:=b.erase y
               have hcer_sum:c_er.sum=d - xc:=by
                 have:=congrArg Multiset.sum (cons_erase hxc_in);rw [hcsum,sum_cons] at this;dsimp only [c_er];omega
               have hber_sum:((y - xc)::ₘb_er).sum=d - xc:=by
                 have:=congrArg Multiset.sum (cons_erase hy_in);rw [hbsum,sum_cons] at this;simp only [sum_cons,b_er];omega
               have hcer_card:c_er.card=c.card - 1:=card_erase_of_mem hxc_in;have hber_card:b_er.card=b.card - 1:=card_erase_of_mem hy_in
               have hxc_gap:xc≤ d+2 - (c.card+b.card) :=
                 _av hc2 hb2 hcsum hbsum (by omega) hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz))
               have hsub:=ih (n - 1) (by omega) (d:=d - xc) (b:=c_er) (c:=(y - xc)::ₘb_er)
                 (by simp [hcer_card,hber_card];omega)
                 (card_pos.mp (by omega)) (by simp)
                 (fun z hz => hcpos z (mem_of_mem_erase hz))
                 (fun z hz => by rcases mem_cons.mp hz with rfl | h';omega;exact hbpos z (mem_of_mem_erase h'))
                 hcer_sum hber_sum (by simpa [hcer_card,hber_card,(by omega:c.card - 1+(b.card - 1+1) - 1=c.card+b.card - 2)] using hgd_next)
               have hatt:=_R (d:=d - xc) (m:=xc) (y0:=y) (b:=c_er) (c:=b_er)
                 (hcpos xc hxc_in) hxc_lty (by omega) hsub
               have hxc_le_d:xc≤ d:=hcsum ▸ le_sum_of_mem hxc_in
               have hres:=_E (_T (d':=d) (by omega) hatt)
               rw [cons_erase hxc_in,cons_erase hy_in] at hres;exact hres
   intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgd
   have hbc_ne:b+c≠ 0:=by
     intro h;have:=congrArg Multiset.card h;simp at this;exact hb0 this.1
   have hbc_pos : ∀ x ∈ b+c,0 < x:=fun x hx => by
     rcases mem_add.mp hx with h | h;exact hbpos x h;exact hcpos x h
   have hg_pos:0 < (b+c).gcd:=_a5 hbc_ne hbc_pos
   have hd_pos:1≤ d:=by
     rcases exists_mem_of_ne_zero hb0 with ⟨x,hx⟩;have h1:x≤ b.sum:=le_sum_of_mem hx;have:=hbpos x hx;omega
   set g:=(b+c).gcd;have hgb : ∀ x ∈ b,g ∣ x:=fun x hx => gcd_dvd (mem_add.mpr (Or.inl hx));have hgc : ∀ x ∈ c,g ∣ x:=fun x hx => gcd_dvd (mem_add.mpr (Or.inr hx));have hdb:=_bv hg_pos hgb;have hdc:=_bv hg_pos hgc
   have hdg:g ∣ d:=by rw [← hbsum];exact ⟨(b.map (· / g)).sum,by rw [← hdb.2,mul_comm]⟩
   set b':=b.map (· / g)
   set c':=c.map (· / g)
   set d':=d / g
   have hb'sum:b'.sum=d':=by
     apply Nat.eq_of_mul_eq_mul_right hg_pos;rw [hdb.2,hbsum,Nat.div_mul_cancel hdg]
   have hc'sum:c'.sum=d':=by
     apply Nat.eq_of_mul_eq_mul_right hg_pos;rw [hdc.2,hcsum,Nat.div_mul_cancel hdg]
   have hb'pos : ∀ y ∈ b',0 < y:=fun y hy => by
     rcases mem_map.mp hy with ⟨x,hx,rfl⟩;exact Nat.div_pos (Nat.le_of_dvd (hbpos x hx) (hgb x hx)) hg_pos
   have hc'pos : ∀ y ∈ c',0 < y:=fun y hy => by
     rcases mem_map.mp hy with ⟨x,hx,rfl⟩;exact Nat.div_pos (Nat.le_of_dvd (hcpos x hx) (hgc x hx)) hg_pos
   have hg'_eq1:(b'+c').gcd=1:=by
     apply Nat.eq_one_of_dvd_one
     have hdvd_all : ∀ x ∈ b+c,g * (b'+c').gcd ∣ x:=by
       intro x hx;have hgx:g ∣ x:=gcd_dvd hx
       have hx_in:x / g ∈ b'+c':=by
         rcases mem_add.mp hx with h | h
         · exact mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ h))
         · exact mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ h))
       have h3:=Nat.mul_dvd_mul_left g (gcd_dvd hx_in)
       rwa [Nat.mul_div_cancel' hgx] at h3
     have h5:g * (b'+c').gcd≤ g:=Nat.le_of_dvd hg_pos (Multiset.dvd_gcd.mpr hdvd_all)
     have hpos':0 < (b'+c').gcd:=_a5 (by simp [b',c',hb0]) (fun y hy => by
       rcases mem_add.mp hy with h | h;exact hb'pos y h;exact hc'pos y h)
     have hle1:(b'+c').gcd≤ 1:=Nat.le_of_mul_le_mul_left (by simpa using h5:g * (b'+c').gcd≤ g * 1) hg_pos
     have heq1:(b'+c').gcd=1:=by omega
     rw [heq1]
   have hd'_pos:1≤ d':=Nat.div_pos (Nat.le_of_dvd hd_pos hdg) hg_pos
   have hle':b'.card+c'.card - 1≤ d':=by
     rw [Multiset.card_map,Multiset.card_map]
     have:g * (b.card+c.card - 1)≤ g * d':=by rwa [Nat.mul_div_cancel' hdg]
     exact Nat.le_of_mul_le_mul_left this hg_pos
   have ht':=h_gcd1 (d:=d') (b:=b') (c:=c') (by simp [b',c',hn]) (by simp [b',hb0]) (by simp [c',hc0])
     hb'pos hc'pos hb'sum hc'sum hg'_eq1 hle'
   have hinf:=_bY hd'_pos hg_pos ht';rw [hdb.1,hdc.1] at hinf;exact _T (Nat.div_mul_cancel hdg) hinf

private def _b (d : ℕ) (b c:Multiset ℕ) (w v : ℕ):Prop :=
 ∃ (x y z:Perm (Fin d)) (u:Fin d),
   x * y * z=1∧Transitive x y z ∧
   fullCycleType x=(b.card+c.card - 1)::ₘMultiset.replicate (d - (b.card+c.card - 1)) 1 ∧
   fullCycleType y=b∧fullCycleType z=c ∧
   oL y u=w∧oL z u=v

private lemma _X {d d' : ℕ} (h:d=d') {b c:Multiset ℕ} {w v : ℕ}
   (ht:_b d b c w v):_b d' b c w v:=by
 subst h;exact ht

private lemma _ay {d : ℕ} {b c:Multiset ℕ} {w v : ℕ}
   (ht:_b d b c w v):_b d c b v w:=by
 rcases ht with ⟨x,y,z,u,hxyz,htr,hfx,hfy,hfz,hyu,hzu⟩
 have hxyz':x⁻¹ * z⁻¹ * y⁻¹ = 1:=by
   calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
     _=(x⁻¹ * (x * y * z) * x)⁻¹ := by group
     _=1:=by rw [hxyz];group
 have htr':Transitive x⁻¹ z⁻¹ y⁻¹ := by
   have hsub:Subgroup.closure ({x,y,z}:Set (Perm (Fin d))) ≤
       Subgroup.closure ({x⁻¹,z⁻¹,y⁻¹}:Set (Perm (Fin d))):=by
     rw [closure_le];intro g hg;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg;rcases hg with hg | hg | hg
     · rw [hg];simpa using Subgroup.inv_mem _
         (subset_closure (by simp:x⁻¹ ∈ ({x⁻¹,z⁻¹,y⁻¹}:Set (Perm (Fin d)))))
     · rw [hg];simpa using Subgroup.inv_mem _
         (subset_closure (by simp:y⁻¹ ∈ ({x⁻¹,z⁻¹,y⁻¹}:Set (Perm (Fin d)))))
     · rw [hg];simpa using Subgroup.inv_mem _
         (subset_closure (by simp:z⁻¹ ∈ ({x⁻¹,z⁻¹,y⁻¹}:Set (Perm (Fin d)))))
   intro i j;rcases htr i j with ⟨g,hg,hgi⟩;exact ⟨g,hsub hg,hgi⟩
 refine ⟨x⁻¹,z⁻¹,y⁻¹,u,hxyz',htr',?_,?_,?_,?_,?_⟩
 · rw [_m,hfx,add_comm c.card b.card]
 · rw [_m,hfz]
 · rw [_m,hfy]
 · rw [_ai,hzu]
 · rw [_ai,hyu]

private lemma _bC {d₁ d₂ : ℕ}
   {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
   (htr₁ : Transitive x₁ y₁ z₁) (htr₂ : Transitive x₂ y₂ z₂)
   (u₁ : Fin d₁) (u₂ : Fin d₂) :
   let e₁ := finSumFinEquiv (Sum.inl u₁);let e₂ := finSumFinEquiv (Sum.inr u₂);let τ := swap e₁ e₂
   Transitive (_a x₁ x₂) (_a y₁ y₂ * τ) (τ * _a z₁ z₂):=by
 intro e₁ e₂ τ;let x':Perm (Fin (d₁ + d₂)):=_a x₁ x₂;let y':Perm (Fin (d₁ + d₂)):=_a y₁ y₂ * τ;let z':Perm (Fin (d₁ + d₂)) := τ * _a z₁ z₂
 have hxyz':x' * y' * z'=1:=by
   calc x' * y' * z'=_a x₁ x₂ * _a y₁ y₂ * (τ * τ) * _a z₁ z₂ := by
         simp only [x',y',z',mul_assoc]
     _=_a (x₁ * y₁ * z₁) (x₂ * y₂ * z₂):=by
         simp only [τ,swap_mul_self,mul_one,← _b6]
     _=1:=by rw [hxyz₁,hxyz₂,_bp]
 rw [_aF hxyz'];let H:=Subgroup.closure ({x',y'}:Set (Perm (Fin (d₁ + d₂))));have hx'H:x' ∈ H:=subset_closure (Set.mem_insert x' _);have hy'H:y' ∈ H:=subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton y'));have hdisj : ¬ (_a y₁ y₂).SameCycle e₁ e₂ := _k y₁ y₂ u₁ u₂
 have hsc_e1_e2:y'.SameCycle e₁ e₂ :=
   (_o (_a y₁ y₂) hdisj e₂).mpr (Or.inr (SameCycle.refl _ e₂))
 have hsc_e1_y1u1:y'.SameCycle e₁ (finSumFinEquiv (Sum.inl (y₁ u₁))) :=
   (_o (_a y₁ y₂) hdisj _).mpr
     (Or.inl ⟨1,by rw [zpow_one];exact _W y₁ y₂ u₁⟩)
 have hsc_e2_y2u2:y'.SameCycle e₂ (finSumFinEquiv (Sum.inr (y₂ u₂))) :=
   hsc_e1_e2.symm.trans ((_o (_a y₁ y₂) hdisj _).mpr
     (Or.inr ⟨1,by rw [zpow_one];exact _a9 y₁ y₂ u₂⟩))
 rcases hsc_e1_y1u1 with ⟨k₁,hk₁⟩;rcases hsc_e2_y2u2 with ⟨k₂,hk₂⟩;rcases hsc_e1_e2 with ⟨km,hkm⟩

 let P₁ : Fin d₁ → Prop:=fun i => ∃ g ∈ H,g e₁ = finSumFinEquiv (Sum.inl i);have hP1_u1:P₁ u₁ := ⟨1,H.one_mem,rfl⟩
 have hP1_all : ∀ i:Fin d₁,P₁ i:=by
   let K₁ : Subgroup (Perm (Fin d₁)):={
     carrier:={ g₁ | ∀ i,P₁ i↔P₁ (g₁ i) }
     mul_mem':=fun ha hb i => (hb i).trans (ha _)
     one_mem':=fun _ => Iff.rfl
     inv_mem':=fun {a} ha i => by
       have:=(ha (a⁻¹ i)).symm;simpa using this
   }
   have hle₁ : Subgroup.closure ({x₁,y₁}:Set (Perm (Fin d₁)))≤ K₁ := by
     rw [closure_le];intro g₁ hg₁;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg₁;rcases hg₁ with hg₁ | hg₁
     · rw [hg₁];intro i;constructor
       · rintro ⟨g,hg,hgi⟩
         exact ⟨x' * g,H.mul_mem hx'H hg,by rw [Perm.mul_apply,hgi,_W]⟩
       · rintro ⟨g,hg,hgi⟩
         refine ⟨x'⁻¹ * g,H.mul_mem (H.inv_mem hx'H) hg,?_⟩;rw [Perm.mul_apply,hgi];change (_a x₁ x₂)⁻¹ (finSumFinEquiv (Sum.inl (x₁ i)))=_;rw [_ap,_W,_V]
     · rw [hg₁];intro i;constructor
       · rintro ⟨g,hg,hgi⟩
         by_cases hi:i=u₁
         · subst hi;exact ⟨y' ^ k₁,zpow_mem H hy'H k₁,hk₁⟩
         · have hne1:finSumFinEquiv (Sum.inl i)≠ e₁ := fun h =>
             hi (Sum.inl.inj (finSumFinEquiv.injective h))
           have hne2:finSumFinEquiv (Sum.inl i)≠ e₂ := fun h =>
             Sum.inl_ne_inr (finSumFinEquiv.injective h)
           refine ⟨y' * g,H.mul_mem hy'H hg,?_⟩;rw [Perm.mul_apply,hgi];change _a y₁ y₂ (τ (finSumFinEquiv (Sum.inl i)))=_;rw [swap_apply_of_ne_of_ne hne1 hne2,_W]
       · rintro ⟨g,hg,hgi⟩
         by_cases hi:i=u₁
         · subst hi;exact hP1_u1
         · have hne1:finSumFinEquiv (Sum.inl i)≠ e₁ := fun h =>
             hi (Sum.inl.inj (finSumFinEquiv.injective h))
           have hne2:finSumFinEquiv (Sum.inl i)≠ e₂ := fun h =>
             Sum.inl_ne_inr (finSumFinEquiv.injective h)
           refine ⟨y'⁻¹ * g,H.mul_mem (H.inv_mem hy'H) hg,?_⟩;rw [Perm.mul_apply,hgi]
           have hinv:y'⁻¹ = τ * _a y₁⁻¹ y₂⁻¹ := by
             simp only [y',τ,mul_inv_rev,swap_inv,_ap]
           rw [hinv,Perm.mul_apply,_W,_V,
             swap_apply_of_ne_of_ne hne1 hne2]
   intro i;rcases ((_aF hxyz₁).mp htr₁) u₁ i with ⟨g₁,hg₁,hgi⟩;exact hgi ▸ (hle₁ hg₁ u₁).mp hP1_u1

 let P₂ : Fin d₂ → Prop:=fun j => ∃ g ∈ H,g e₂ = finSumFinEquiv (Sum.inr j);have hP2_u2:P₂ u₂ := ⟨1,H.one_mem,rfl⟩
 have hP2_all : ∀ j:Fin d₂,P₂ j:=by
   let K₂ : Subgroup (Perm (Fin d₂)):={
     carrier:={ g₂ | ∀ j,P₂ j↔P₂ (g₂ j) }
     mul_mem':=fun ha hb j => (hb j).trans (ha _)
     one_mem':=fun _ => Iff.rfl
     inv_mem':=fun {a} ha j => by
       have:=(ha (a⁻¹ j)).symm;simpa using this
   }
   have hle₂ : Subgroup.closure ({x₂,y₂}:Set (Perm (Fin d₂)))≤ K₂ := by
     rw [closure_le];intro g₂ hg₂;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg₂;rcases hg₂ with hg₂ | hg₂
     · rw [hg₂];intro j;constructor
       · rintro ⟨g,hg,hgj⟩
         exact ⟨x' * g,H.mul_mem hx'H hg,by rw [Perm.mul_apply,hgj,_a9]⟩
       · rintro ⟨g,hg,hgj⟩
         refine ⟨x'⁻¹ * g,H.mul_mem (H.inv_mem hx'H) hg,?_⟩;rw [Perm.mul_apply,hgj];change (_a x₁ x₂)⁻¹ (finSumFinEquiv (Sum.inr (x₂ j)))=_;rw [_ap,_a9,_V]
     · rw [hg₂];intro j;constructor
       · rintro ⟨g,hg,hgj⟩
         by_cases hj:j=u₂
         · subst hj;exact ⟨y' ^ k₂,zpow_mem H hy'H k₂,hk₂⟩
         · have hne1:finSumFinEquiv (Sum.inr j)≠ e₁ := fun h =>
             Sum.inr_ne_inl (finSumFinEquiv.injective h)
           have hne2:finSumFinEquiv (Sum.inr j)≠ e₂ := fun h =>
             hj (Sum.inr.inj (finSumFinEquiv.injective h))
           refine ⟨y' * g,H.mul_mem hy'H hg,?_⟩;rw [Perm.mul_apply,hgj];change _a y₁ y₂ (τ (finSumFinEquiv (Sum.inr j)))=_;rw [swap_apply_of_ne_of_ne hne1 hne2,_a9]
       · rintro ⟨g,hg,hgj⟩
         by_cases hj:j=u₂
         · subst hj;exact hP2_u2
         · have hne1:finSumFinEquiv (Sum.inr j)≠ e₁ := fun h =>
             Sum.inr_ne_inl (finSumFinEquiv.injective h)
           have hne2:finSumFinEquiv (Sum.inr j)≠ e₂ := fun h =>
             hj (Sum.inr.inj (finSumFinEquiv.injective h))
           refine ⟨y'⁻¹ * g,H.mul_mem (H.inv_mem hy'H) hg,?_⟩;rw [Perm.mul_apply,hgj]
           have hinv:y'⁻¹ = τ * _a y₁⁻¹ y₂⁻¹ := by
             simp only [y',τ,mul_inv_rev,swap_inv,_ap]
           rw [hinv,Perm.mul_apply,_a9,_V,
             swap_apply_of_ne_of_ne hne1 hne2]
   intro j;rcases ((_aF hxyz₂).mp htr₂) u₂ j with ⟨g₂,hg₂,hgj⟩;exact hgj ▸ (hle₂ hg₂ u₂).mp hP2_u2

 have hfrom_e1 : ∀ v:Fin (d₁ + d₂),∃ g ∈ H,g e₁ = v:=by
   intro v;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective v
   cases s with
   | inl i => exact hP1_all i
   | inr j =>
     rcases hP2_all j with ⟨g,hg,hgj⟩;refine ⟨g * y' ^ km,H.mul_mem hg (zpow_mem H hy'H km),?_⟩;rw [Perm.mul_apply,hkm,hgj]
 intro a b;rcases hfrom_e1 a with ⟨ga,hga,hgae⟩;rcases hfrom_e1 b with ⟨gb,hgb,hgbe⟩;refine ⟨gb * ga⁻¹,H.mul_mem hgb (H.inv_mem hga),?_⟩;rw [Perm.mul_apply,← hgae,_V,hgbe]

private lemma _bG {d₁ d₂ w₁ w₂ v₁ v₂ : ℕ}
   {b₁' b₂' c₁' c₂':Multiset ℕ}
   (ht₁ : _b d₁ (w₁ ::ₘ b₁') (v₁ ::ₘ c₁') w₁ v₁)
   (ht₂ : _b d₂ (w₂ ::ₘ b₂') (v₂ ::ₘ c₂') w₂ v₂) :
   ∃ x y z:Perm (Fin (d₁ + d₂)),
     fullCycleType x =
       ((b₁'.card+c₁'.card+1)::ₘMultiset.replicate (d₁ - (b₁'.card+c₁'.card+1)) 1) +
       ((b₂'.card+c₂'.card+1)::ₘMultiset.replicate (d₂ - (b₂'.card+c₂'.card+1)) 1) ∧
     fullCycleType y=(w₁ + w₂)::ₘ(b₁'+b₂') ∧
     fullCycleType z=(v₁ + v₂)::ₘ(c₁'+c₂') ∧
     x * y * z=1∧Transitive x y z:=by
 rcases ht₁ with ⟨x₁,y₁,z₁,u₁,hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hyu₁,hzu₁⟩;rcases ht₂ with ⟨x₂,y₂,z₂,u₂,hxyz₂,htr₂,hfx₂,hfy₂,hfz₂,hyu₂,hzu₂⟩;let e₁ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl u₁ : Fin d₁ ⊕ Fin d₂);let e₂ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr u₂ : Fin d₁ ⊕ Fin d₂);let τ := swap e₁ e₂;let x':=_a x₁ x₂;let y':=_a y₁ y₂ * τ;let z' := τ * _a z₁ z₂
 have hxyz':x' * y' * z'=1:=by
   calc x' * y' * z'=_a x₁ x₂ * _a y₁ y₂ * (τ * τ) * _a z₁ z₂ := by
         simp only [x',y',z',mul_assoc]
     _=_a (x₁ * y₁ * z₁) (x₂ * y₂ * z₂):=by
         simp only [τ,swap_mul_self,mul_one,← _b6]
     _=1:=by rw [hxyz₁,hxyz₂,_bp]
 have htr':Transitive x' y' z' :=
   _bC hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂
 have hfx':fullCycleType x' =
     ((b₁'.card+c₁'.card+1)::ₘMultiset.replicate (d₁ - (b₁'.card+c₁'.card+1)) 1) +
     ((b₂'.card+c₂'.card+1)::ₘMultiset.replicate (d₂ - (b₂'.card+c₂'.card+1)) 1):=by
   rw [_F,hfx₁,hfx₂]
   have h1:(w₁ ::ₘ b₁').card+(v₁ ::ₘ c₁').card - 1=b₁'.card+c₁'.card+1:=by
     simp only [card_cons];omega
   have h2:(w₂ ::ₘ b₂').card+(v₂ ::ₘ c₂').card - 1=b₂'.card+c₂'.card+1:=by
     simp only [card_cons];omega
   rw [h1,h2]
 have hfy':fullCycleType y'=(w₁ + w₂)::ₘ(b₁'+b₂'):=by
   have hmerge:=_Q (_a y₁ y₂) (_k y₁ y₂ u₁ u₂);rw [_I,_a1,hyu₁,hyu₂,_F,hfy₁,hfy₂] at hmerge
   have hcancel:fullCycleType y'+(w₁ ::ₘ {w₂}) =
       ((w₁ + w₂)::ₘ(b₁'+b₂'))+(w₁ ::ₘ {w₂}):=by
     calc fullCycleType y'+(w₁ ::ₘ {w₂})
         = (w₁ ::ₘ b₁')+(w₂ ::ₘ b₂')+{w₁ + w₂}:=hmerge
       _=((w₁ + w₂)::ₘ(b₁'+b₂'))+(w₁ ::ₘ {w₂}):=by
           rw [cons_add,add_cons,_S,
             cons_add,add_cons,_S]
   exact add_right_cancel hcancel
 have hfz':fullCycleType z'=(v₁ + v₂)::ₘ(c₁'+c₂'):=by
   have hmerge:=_ah (_a z₁ z₂) (_k z₁ z₂ u₁ u₂);rw [_I,_a1,hzu₁,hzu₂,_F,hfz₁,hfz₂] at hmerge
   have hcancel:fullCycleType z'+(v₁ ::ₘ {v₂}) =
       ((v₁ + v₂)::ₘ(c₁'+c₂'))+(v₁ ::ₘ {v₂}):=by
     calc fullCycleType z'+(v₁ ::ₘ {v₂})
         = (v₁ ::ₘ c₁')+(v₂ ::ₘ c₂')+{v₁ + v₂}:=hmerge
       _=((v₁ + v₂)::ₘ(c₁'+c₂'))+(v₁ ::ₘ {v₂}):=by
           rw [cons_add,add_cons,_S,
             cons_add,add_cons,_S]
   exact add_right_cancel hcancel
 exact ⟨x',y',z',hfx',hfy',hfz',hxyz',htr'⟩

private lemma _aG {d v : ℕ} {b_rem c_rem:Multiset ℕ}
   (hv2:2≤ v) (hd1:1≤ d) (hle:b_rem.card+c_rem.card+1≤ d)
   (hmt:_e (d - 1) b_rem ((v - 1)::ₘc_rem)) :
   _b d (1::ₘb_rem) (v::ₘc_rem) 1 v:=by
 have hcard_sub:b_rem.card+((v - 1)::ₘc_rem).card - 1=b_rem.card+c_rem.card:=by
   simp only [card_cons];omega
 rcases hmt with ⟨x₀,y₀,z₀,g,hxyz₀,htr₀,hgoL,hfx₀,hfy₀,hfz₀,_,hzf₀⟩;rcases _i (hfz₀ ▸ mem_cons_self (v - 1) c_rem) with ⟨u₀,hu₀⟩;rcases hzf₀ u₀ with ⟨u₁,hzu₁,hxu₁⟩
 have hoL_z:oL z₀ u₁ = v - 1:=by rw [← _l hzu₁,hu₀]
 have hoL_x:oL x₀ (y₀ u₁)=b_rem.card+c_rem.card:=by
   rw [← _l hxu₁,hgoL,hcard_sub]
 rcases _ci hxyz₀ htr₀ u₁ with ⟨hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hy0,hz0,_,_,_,_⟩
 have hfx_eq:fullCycleType (_u x₀ * swap (y₀ u₁).succ 0) =
     (b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1:=by
   rw [hoL_x,hfx₀,hcard_sub] at hfx₁
   have hrep:d - 1 - (b_rem.card+c_rem.card)=d - (b_rem.card+c_rem.card+1):=by omega
   rw [hrep] at hfx₁
   have hcancel:fullCycleType (_u x₀ * swap (y₀ u₁).succ 0)+{b_rem.card+c_rem.card} =
       ((b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
       {b_rem.card+c_rem.card}:=by
     calc fullCycleType (_u x₀ * swap (y₀ u₁).succ 0)+{b_rem.card+c_rem.card}
         = ((b_rem.card+c_rem.card) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card+1}:=hfx₁
       _=((b_rem.card+c_rem.card+1) ::ₘ
             Multiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
           {b_rem.card+c_rem.card}:=_aE _ _ _
   exact add_right_cancel hcancel
 have hfy_eq:fullCycleType (_u y₀)=1::ₘb_rem:=by
   rw [hfy₁,hfy₀,_S]
 have hfz_eq:fullCycleType (swap u₁.succ 0 * _u z₀)=v::ₘc_rem:=by
   rw [hoL_z,hfz₀,show v - 1+1=v by omega] at hfz₁
   have hcancel:fullCycleType (swap u₁.succ 0 * _u z₀)+{v - 1}=(v::ₘc_rem)+{v - 1}:=by
     calc fullCycleType (swap u₁.succ 0 * _u z₀)+{v - 1}
         = ((v - 1)::ₘc_rem)+{v}:=hfz₁
       _=(v::ₘc_rem)+{v - 1}:=_aE _ _ _
   exact add_right_cancel hcancel
 have hdim:d - 1+1=d:=by omega
 apply _X hdim
 refine ⟨_u x₀ * swap (y₀ u₁).succ 0,_u y₀,swap u₁.succ 0 * _u z₀,0,
   hxyz₁,htr₁,?_,hfy_eq,hfz_eq,hy0,by rw [hz0,hoL_z];omega⟩
 have hcard_eq:(1::ₘb_rem).card+(v::ₘc_rem).card - 1=b_rem.card+c_rem.card+1:=by
   simp only [card_cons];omega
 rw [hcard_eq,show d - 1+1 - (b_rem.card+c_rem.card+1)=d - (b_rem.card+c_rem.card+1) by omega]
 exact hfx_eq

private lemma _bJ {d w : ℕ} {b_rem c_rem:Multiset ℕ}
   (hw2:2≤ w) (hd1:1≤ d) (hle:b_rem.card+c_rem.card+1≤ d)
   (hmt:_e (d - 1) ((w - 1)::ₘb_rem) c_rem) :
   _b d (w::ₘb_rem) (1::ₘc_rem) w 1 :=
 _ay (_aG hw2 hd1 (by omega) (_E hmt))

private lemma _a7 {d : ℕ} (p:Perm (Fin d)):(fullCycleType p).sum=d:=by
 simp only [fullCycleType,sum_add,sum_replicate,smul_eq_mul,mul_one];have:=_aw p;omega

private lemma _c2 {m : ℕ} {x y:Perm (Fin m)} (u:Fin m) :
   let t:=swap u.succ (0:Fin (m+1));let x':=t * _u x * t;let y':=t * _u y
   (∀ v:Fin m,oL x' (y' v.succ)=oL x (y v)) ∧
   (∀ a b:Fin m,x'.SameCycle (y' a.succ) (y' b.succ)↔x.SameCycle (y a) (y b)):=by
 intro t x' y';have ht2:t * t=1:=swap_mul_self _ _;have htinv:t⁻¹ = t:=swap_inv _ _
 have htt : ∀ z:Fin (m+1),t (t z)=z:=fun z => by rw [← Perm.mul_apply,ht2];rfl
 have hy_eq : ∀ v:Fin m,y' v.succ=t (y v).succ:=fun v => by
   simp only [y',Perm.mul_apply,_H]
 have hsc_conj : ∀ p q:Fin (m+1),x'.SameCycle (t p) (t q)↔(_u x).SameCycle p q:=by
   intro p q
   have hx'eq:x'=t * _u x * t⁻¹ := by rw [htinv]
   constructor
   · rintro ⟨n,hn⟩
     refine ⟨n,?_⟩;rw [hx'eq,conj_zpow,Perm.mul_apply,Perm.mul_apply,htinv,htt] at hn
     exact t.injective (by simpa [Perm.mul_apply] using hn)
   · rintro ⟨n,hn⟩
     refine ⟨n,?_⟩;rw [hx'eq,conj_zpow,Perm.mul_apply,Perm.mul_apply,htinv,htt,hn]
 constructor
 · intro v;rw [hy_eq v]
   have hcard:oL x' (t (y v).succ)=oL (_u x) (y v).succ:=by
     simp only [oL];refine card_bij (fun w _ => t w) ?_ ?_ ?_
     · intro w hw;rw [_q] at hw ⊢
       have hw':x'.SameCycle (t (y v).succ) (t (t w)):=by rwa [htt]
       exact (hsc_conj (y v).succ (t w)).mp hw'
     · intro w1 _ w2 _ h;exact t.injective h
     · intro w hw;refine ⟨t w,?_,htt w⟩;rw [_q] at hw ⊢;exact (hsc_conj (y v).succ w).mpr hw
   rw [hcard,_P]
 · intro a b;rw [hy_eq a,hy_eq b,hsc_conj];exact _L x (y a) (y b)

private lemma _c1 {d w v : ℕ} {br cr:Multiset ℕ}
   (ht:_b d (w::ₘbr) (v::ₘcr) w v) :
   _b (d+1) ((w+1)::ₘbr) ((v+1)::ₘcr) (w+1) (v+1):=by
 rcases ht with ⟨x,y,z,u,hxyz,htr,hfx,hfy,hfz,hyu,hzu⟩
 have hcard:(w::ₘbr).card+(v::ₘcr).card - 1=br.card+cr.card+1:=by simp;omega
 have hcard':((w+1)::ₘbr).card+((v+1)::ₘcr).card - 1=br.card+cr.card+1:=by simp;omega
 rw [hcard] at hfx;rcases _ca hxyz htr u with ⟨hxyz',htr',hfx',hfy',hfz',_,hy_same,_,hz_same⟩;let t:=swap u.succ (0:Fin (d+1));let x':=t * _u x * t;let y':=t * _u y;let z':=_u z * t
 have hfx_eq:fullCycleType x'=(br.card+cr.card+1)::ₘMultiset.replicate (d+1 - (br.card+cr.card+1)) 1:=by
   change fullCycleType x'=fullCycleType x+{1} at hfx';rw [hfx',hfx,cons_add]
   have hrep:Multiset.replicate (d - (br.card+cr.card+1)) 1+{1} =
       Multiset.replicate (d+1 - (br.card+cr.card+1)) 1:=by
     have hle:br.card+cr.card+1≤ d:=by
       have hsum_x:(fullCycleType x).sum=d:=_a7 x;rw [hfx,sum_cons,sum_replicate,smul_eq_mul] at hsum_x;omega
     rw [add_comm,singleton_add,← Multiset.replicate_succ];congr 1;omega
   rw [hrep]
 have hfy_eq:fullCycleType y'=(w+1)::ₘbr:=by
   change fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1} at hfy';rw [hfy,hyu] at hfy'
   have h2:fullCycleType y'+{w}=((w+1)::ₘbr)+{w}:=by
     rw [hfy'];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hfz_eq:fullCycleType z'=(v+1)::ₘcr:=by
   change fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1} at hfz';rw [hfz,hzu] at hfz'
   have h2:fullCycleType z'+{v}=((v+1)::ₘcr)+{v}:=by
     rw [hfz'];simp only [← singleton_add];abel
   exact add_right_cancel h2
 refine ⟨x',y',z',u.succ,hxyz',htr',?_,hfy_eq,hfz_eq,
   by rw [(hy_same u (SameCycle.refl _ _)).1,hyu],
   by rw [(hz_same u (SameCycle.refl _ _)).1,hzu]⟩
 rw [hcard'];exact hfx_eq

private lemma _bm (t : ℕ) :
   ∀ {d w v : ℕ} {br cr:Multiset ℕ},
   _b d (w::ₘbr) (v::ₘcr) w v →
   _b (d+t) ((w+t)::ₘbr) ((v+t)::ₘcr) (w+t) (v+t):=by
 induction t with
 | zero => intro d w v br cr ht;simpa using ht
 | succ t ih =>
   intro d w v br cr ht;have h1:=_c1 (ih ht);simpa [Nat.add_assoc] using h1

private lemma _br {d w v : ℕ} {br cr:Multiset ℕ}
   (hw1:1≤ w) (hv1:1≤ v) (hne:w≠ v)
   (hbr_ne:br≠ 0) (hcr_ne:cr≠ 0)
   (hbr_pos : ∀ x ∈ br,0 < x) (hcr_pos : ∀ y ∈ cr,0 < y)
   (hbsum:w+br.sum=d) (hcsum:v+cr.sum=d)
   (hgcd:((Int.natAbs ((w : ℤ) - (v : ℤ)))::ₘ(br+cr)).gcd * (br.card+cr.card)≤ d - min w v) :
   _b d (w::ₘbr) (v::ₘcr) w v:=by
 rcases lt_or_gt_of_ne hne with hlt | hgt
 · have hmin:min w v=w:=Nat.min_eq_left (le_of_lt hlt)
   have habs:Int.natAbs ((w : ℤ) - (v : ℤ))=v - w:=by omega
   rw [hmin,habs] at hgcd
   have hpos_g:0 < ((v - w)::ₘ(br+cr)).gcd :=
     _a5 cons_ne_zero (fun x hx => by
       rcases mem_cons.mp hx with rfl | h'
       · omega
       · rcases mem_add.mp h' with hb | hc;exact hbr_pos x hb;exact hcr_pos x hc)
   have hle_d:br.card+cr.card+1≤ d - (w - 1):=by
     have:1 * (br.card+cr.card)≤ ((v - w)::ₘ(br+cr)).gcd * (br.card+cr.card) :=
       Nat.mul_le_mul_right _ hpos_g
     clear * - this hgcd hw1 hbsum;omega
   have hmt:_e (d - w) br ((v - w)::ₘcr):=by
     apply _v (br.card+cr.card+1)
     · simp;omega
     · exact hbr_ne
     · exact cons_ne_zero
     · exact hbr_pos
     · intro y hy;rcases mem_cons.mp hy with rfl | hy';omega;exact hcr_pos y hy'
     · omega
     · simp only [sum_cons];omega
     · have hcomm:br+((v - w)::ₘcr)=(v - w)::ₘ(br+cr):=by
         simp only [← singleton_add];abel
       rw [hcomm];simp only [card_cons];exact hgcd
   have he1:_b (d - (w - 1)) (1::ₘbr) ((v - w+1)::ₘcr) 1 (v - w+1) :=
     _aG (by omega) (by clear * - hw1 hlt hbsum;omega) hle_d
       (by simpa [show d - (w - 1) - 1=d - w by omega,show v - w+1 - 1=v - w by omega] using hmt)
   have hsh:=_bm (w - 1) he1
   have h1:d - (w - 1)+(w - 1)=d:=by clear * - hw1 hbsum;omega
   have h2:1+(w - 1)=w:=by omega
   have h3:v - w+1+(w - 1)=v:=by omega
   rw [h2,h3] at hsh;exact _X h1 hsh
 · have hmin:min w v=v:=Nat.min_eq_right (le_of_lt hgt)
   have habs:Int.natAbs ((w : ℤ) - (v : ℤ))=w - v:=by omega
   rw [hmin,habs] at hgcd
   have hpos_g:0 < ((w - v)::ₘ(br+cr)).gcd :=
     _a5 cons_ne_zero (fun x hx => by
       rcases mem_cons.mp hx with rfl | h'
       · omega
       · rcases mem_add.mp h' with hb | hc;exact hbr_pos x hb;exact hcr_pos x hc)
   have hle_d:cr.card+br.card+1≤ d - (v - 1):=by
     have:1 * (br.card+cr.card)≤ ((w - v)::ₘ(br+cr)).gcd * (br.card+cr.card) :=
       Nat.mul_le_mul_right _ hpos_g
     clear * - this hgcd hv1 hcsum;omega
   have hmt:_e (d - v) ((w - v)::ₘbr) cr:=by
     apply _v (br.card+cr.card+1)
     · simp;omega
     · exact cons_ne_zero
     · exact hcr_ne
     · intro x hx;rcases mem_cons.mp hx with rfl | hx';omega;exact hbr_pos x hx'
     · exact hcr_pos
     · simp only [sum_cons];omega
     · omega
     · have hcomm:((w - v)::ₘbr)+cr=(w - v)::ₘ(br+cr):=by
         simp only [← singleton_add];abel
       rw [hcomm];simp only [card_cons]
       rwa [show br.card+1+cr.card - 1=br.card+cr.card by omega]
   have he1:_b (d - (v - 1)) ((w - v+1)::ₘbr) (1::ₘcr) (w - v+1) 1 :=
     _bJ (by omega) (by clear * - hv1 hgt hcsum;omega)
       (by clear * - hle_d;omega)
       (by simpa [show d - (v - 1) - 1=d - v by omega,show w - v+1 - 1=w - v by omega] using hmt)
   have hsh:=_bm (v - 1) he1
   have h1:d - (v - 1)+(v - 1)=d:=by clear * - hv1 hcsum;omega
   have h2:w - v+1+(v - 1)=w:=by omega
   have h3:1+(v - 1)=v:=by omega
   rw [h2,h3] at hsh;exact _X h1 hsh

private lemma _bl (t : ℕ) (ht:1≤ t):_e t {t} {t}:=by
 apply _v 2
 · simp
 · exact Multiset.singleton_ne_zero _
 · exact Multiset.singleton_ne_zero _
 · intro x hx;rw [mem_singleton.mp hx];omega
 · intro y hy;rw [mem_singleton.mp hy];omega
 · simp
 · simp
 · simp only [card_singleton];have:({t}+{t}:Multiset ℕ).gcd≤ t :=
     _bq ht (gcd_dvd (by simp))
   omega

private lemma _bd {d r1 r2 : ℕ} {br cr:Multiset ℕ}
   (hbr_ne:br≠ 0) (hcr_ne:cr≠ 0)
   (hr1:r1 ∈ br+cr) (hr2:r2 ∈ br+cr)
   (hge2 : ∀ x ∈ br+cr,2≤ x)
   (hbsum:br.sum=d) (hcsum:cr.sum=d)
   (hnodiv : ∀ g : ℕ,2≤ g→ g ∣ r1→ g ∣ r2→ g ∉ br+cr) :
   _e d br cr:=by
 apply _v (br.card+cr.card)
 · rfl
 · exact hbr_ne
 · exact hcr_ne
 · intro x hx;have:=hge2 x (mem_add.mpr (Or.inl hx));omega
 · intro y hy;have:=hge2 y (mem_add.mpr (Or.inr hy));omega
 · exact hbsum
 · exact hcsum
 · set g:=(br+cr).gcd
   by_cases hg1:g≤ 1
   · have hsum2:=_h (s:=br+cr) (m:=2) hge2;rw [card_add,sum_add,hbsum,hcsum] at hsum2;have hsub:br.card+cr.card - 1≤ br.card+cr.card:=Nat.sub_le _ _
     have hle1:g * (br.card+cr.card - 1)≤ br.card+cr.card - 1:=by nlinarith only [hg1]
     omega
   · have hg2:2≤ g:=by omega
     have hnot:g ∉ br+cr:=hnodiv g hg2 (gcd_dvd hr1) (gcd_dvd hr2)
     have h2g : ∀ x ∈ br+cr,2 * g≤ x:=fun x hx => by
       rcases gcd_dvd hx with ⟨k,rfl⟩;have hx2:=hge2 _ hx
       have hk0:k≠ 0:=by intro hk;subst hk;omega
       have hk1:k≠ 1:=by intro hk;subst hk;rw [mul_one] at hx;exact hnot hx
       have hk2:2≤ k:=by omega
       nlinarith only [hk2,hg2]
     have hsum2g:=_h (s:=br+cr) (m:=2 * g) h2g;rw [card_add,sum_add,hbsum,hcsum] at hsum2g
     have hmul:(br.card+cr.card) * (2 * g)=2 * (g * (br.card+cr.card)):=by ring
     have hsub:g * (br.card+cr.card - 1)≤ g * (br.card+cr.card) :=
       Nat.mul_le_mul_left g (Nat.sub_le _ _)
     omega

private lemma _Y {dL dR t : ℕ} {brL crL brR crR:Multiset ℕ}
   (ht1:1≤ t) (hdL:1≤ dL)
   (hL:_e dL brL (t::ₘcrL))
   (hR:_e dR (t::ₘbrR) crR) :
   _b (dL+1+dR) ((t+1)::ₘ(brL+brR)) ((t+1)::ₘ(crL+crR)) (t+1) (t+1):=by
 have hfL_le:brL.card+(t::ₘcrL).card≤ dL+1:=by
   rcases hL with ⟨x,_,_,_,_,_,_,hfx,_,_,_,_⟩;have hsum:=_a7 x;rw [hfx,sum_cons,sum_replicate,smul_eq_mul,mul_one] at hsum
   have hne:1≤ brL.card+(t::ₘcrL).card:=by simp only [card_cons];omega
   omega
 have hE1:_b (dL+1) (1::ₘbrL) ((t+1)::ₘcrL) 1 (t+1) :=
   _aG (by omega) (by omega) (by simp only [card_cons] at hfL_le ⊢;omega)
     (by simpa using hL)
 rcases hE1 with ⟨x₁,y₁,z₁,u₁,hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hyu₁,hzu₁⟩;rcases hR with ⟨x₂,y₂,z₂,g₂,hxyz₂,htr₂,hgoL₂,hfx₂,hfy₂,hfz₂,hyf₂,_⟩
 have hf1_eq:(1::ₘbrL).card+((t+1)::ₘcrL).card - 1=brL.card+crL.card+1:=by simp;omega
 have hf2_eq:(t::ₘbrR).card+crR.card - 1=brR.card+crR.card:=by simp
 rw [hf1_eq] at hfx₁

 have hxyu₁ : oL x₁ (y₁ u₁)=brL.card+crL.card+1:=by
   have hy1_fix:y₁ u₁ = u₁ := (_ad y₁ u₁).mp hyu₁
   have hz1_ne:z₁ u₁ ≠ u₁ := fun h => by
     have:=(_ad z₁ u₁).mpr h;omega
   have hx1_ne:x₁ (y₁ u₁)≠ y₁ u₁ := by
     intro h;rw [hy1_fix] at h
     have ha:(x₁ * y₁ * z₁) u₁ = u₁ := by rw [hxyz₁];rfl
     simp only [Perm.mul_apply] at ha;have h2:y₁ (z₁ u₁)=u₁ := x₁.injective (ha.trans h.symm);exact hz1_ne (y₁.injective (h2.trans hy1_fix.symm))
   have hne1:oL x₁ (y₁ u₁)≠ 1:=fun h => hx1_ne ((_ad x₁ (y₁ u₁)).mp h);have hmem:oL x₁ (y₁ u₁) ∈ fullCycleType x₁ := _bK x₁ (y₁ u₁);rw [hfx₁,mem_cons] at hmem;rcases hmem with h | h
   · exact h
   · rw [mem_replicate] at h;exact absurd h.2 hne1
 have ht_mem:t ∈ fullCycleType y₂ := by rw [hfy₂];exact mem_cons_self _ _
 rcases _i ht_mem with ⟨w₂0,hw₂0⟩;rcases hyf₂ w₂0 with ⟨u₂,hysc₂,hxsc₂⟩
 have hyu₂ : oL y₂ u₂ = t:=by rw [← _l hysc₂,hw₂0]
 have hxyu₂ : oL x₂ (y₂ u₂)=brR.card+crR.card:=by rw [← _l hxsc₂,hgoL₂,hf2_eq]
 let i₁ : Fin (dL+1+dR):=finSumFinEquiv (Sum.inl u₁);let i₂ : Fin (dL+1+dR):=finSumFinEquiv (Sum.inr u₂);let j₁ : Fin (dL+1+dR):=finSumFinEquiv (Sum.inl (y₁ u₁));let j₂ : Fin (dL+1+dR):=finSumFinEquiv (Sum.inr (y₂ u₂));let X:=_a x₁ x₂ * swap j₁ j₂;let Y:=_a y₁ y₂ * swap i₁ i₂;let Z:=_a z₁ z₂;have hXYZ:X * Y * Z=1:=_b0 hxyz₁ hxyz₂ u₁ u₂;have htr:Transitive X Y Z:=_aO hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂;have hnot_x : ¬ (_a x₁ x₂).SameCycle j₁ j₂ := _k x₁ x₂ (y₁ u₁) (y₂ u₂);have hnot_y : ¬ (_a y₁ y₂).SameCycle i₁ i₂ := _k y₁ y₂ u₁ u₂
 have hfx:fullCycleType X=(((t+1)::ₘ(brL+brR)).card+((t+1)::ₘ(crL+crR)).card - 1) ::ₘ
     Multiset.replicate ((dL+1+dR) - (((t+1)::ₘ(brL+brR)).card+((t+1)::ₘ(crL+crR)).card - 1)) 1:=by
   have h:=_Q (_a x₁ x₂) hnot_x;rw [_F,_I,_a1,hfx₁,hfx₂,hf2_eq,hxyu₁,hxyu₂] at h
   have hcard_tot:((t+1)::ₘ(brL+brR)).card+((t+1)::ₘ(crL+crR)).card - 1 =
       (brL.card+crL.card+1)+(brR.card+crR.card):=by
     simp only [card_cons,card_add];omega
   have hrep_tot:(dL+1 - (brL.card+crL.card+1))+(dR - (brR.card+crR.card)) =
       (dL+1+dR) - ((brL.card+crL.card+1)+(brR.card+crR.card)):=by
     have h1:brL.card+crL.card+1≤ dL+1:=by
       have hs:=_a7 x₁;rw [hfx₁,sum_cons,sum_replicate,smul_eq_mul,mul_one] at hs;omega
     have h2:brR.card+crR.card≤ dR:=by
       have hs:=_a7 x₂;rw [hfx₂,hf2_eq,sum_cons,sum_replicate,smul_eq_mul,mul_one] at hs;omega
     omega
   rw [hcard_tot]
   have h2:fullCycleType X+({brL.card+crL.card+1}+{brR.card+crR.card}) =
       (((brL.card+crL.card+1)+(brR.card+crR.card)) ::ₘ
         Multiset.replicate ((dL+1+dR) - ((brL.card+crL.card+1)+(brR.card+crR.card))) 1) +
       ({brL.card+crL.card+1}+{brR.card+crR.card}):=by
     calc fullCycleType X+({brL.card+crL.card+1}+{brR.card+crR.card})
         = fullCycleType X+{brL.card+crL.card+1,brR.card+crR.card}:=rfl
       _=((brL.card+crL.card+1)::ₘMultiset.replicate (dL+1 - (brL.card+crL.card+1)) 1) +
           ((brR.card+crR.card)::ₘMultiset.replicate (dR - (brR.card+crR.card)) 1) +
           {(brL.card+crL.card+1)+(brR.card+crR.card)}:=h
       _=(((brL.card+crL.card+1)+(brR.card+crR.card)) ::ₘ
             Multiset.replicate ((dL+1+dR) - ((brL.card+crL.card+1)+(brR.card+crR.card))) 1) +
           ({brL.card+crL.card+1}+{brR.card+crR.card}):=by
           rw [← hrep_tot,replicate_add];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hfy:fullCycleType Y=(t+1)::ₘ(brL+brR):=by
   have h:=_Q (_a y₁ y₂) hnot_y;rw [_F,_I,_a1,hfy₁,hfy₂,hyu₁,hyu₂] at h
   have h2:fullCycleType Y+({1}+{t})=((t+1)::ₘ(brL+brR))+({1}+{t}):=by
     calc fullCycleType Y+({1}+{t})=fullCycleType Y+{1,t}:=rfl
       _=(1::ₘbrL)+(t::ₘbrR)+{1+t}:=h
       _=((t+1)::ₘ(brL+brR))+({1}+{t}):=by
           rw [show 1+t=t+1 by omega];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hfz:fullCycleType Z=(t+1)::ₘ(crL+crR):=by
   rw [show Z=_a z₁ z₂ from rfl,_F,hfz₁,hfz₂];simp only [← singleton_add];abel
 have hYu:oL Y i₁ = t+1:=by
   rw [show Y=_a y₁ y₂ * swap i₁ i₂ from rfl,_ax (_a y₁ y₂) hnot_y,
     _I,_a1,hyu₁,hyu₂];omega
 have hZu:oL Z i₁ = t+1:=by
   rw [show Z=_a z₁ z₂ from rfl,_I,hzu₁]
 exact ⟨X,Y,Z,i₁,hXYZ,htr,hfx,hfy,hfz,hYu,hZu⟩

private lemma _ag {d t : ℕ} {br cr:Multiset ℕ}
   (ht1:1≤ t) (hd1:1≤ d) (ht_mem:t ∈ cr)
   (hmt:_e d br cr) :
   _b (d+t+1) ((t+1)::ₘbr) ((t+1)::ₘcr) (t+1) (t+1):=by
 have hce:t::ₘcr.erase t=cr:=cons_erase ht_mem;rw [← hce] at hmt;have h:=_Y ht1 hd1 hmt (_bl t ht1)
 have hcast:d+1+t=d+t+1:=by omega
 have h1:=_X hcast h;rw [add_zero] at h1
 have hcr:cr.erase t+{t}=cr:=by rw [add_comm,singleton_add,hce]
 rwa [hcr] at h1

private lemma _bf {d t : ℕ} {br cr:Multiset ℕ}
   (ht1:1≤ t) (hd1:1≤ d) (ht_mem:t ∈ br)
   (hmt:_e d br cr) :
   _b (d+t+1) ((t+1)::ₘbr) ((t+1)::ₘcr) (t+1) (t+1) :=
 _ay (_ag ht1 hd1 ht_mem (_E hmt))

private lemma _b4 {b0 A r1 r2 t_max y : ℕ} {C2:Multiset ℕ}
   (hb0_2:2≤ b0) (hA2:2≤ A)
   (hC2_card:2≤ C2.card) (hC2_bd : ∀ z ∈ C2,2≤ z)
   (hsum:C2.sum=A * b0)
   (hr1:r1 ∈ Multiset.replicate A b0+C2) (hr2:r2 ∈ Multiset.replicate A b0+C2)
   (hnodiv : ∀ g : ℕ,2≤ g→ g ∣ r1→ g ∣ r2→ g ∉ Multiset.replicate A b0+C2)
   (hgt_all : ∀ c ∈ C2,t_max < c)
   (hy_mem:y ∈ C2) (hy_mod:y % b0≠ 0) (ht_le:b0 - y % b0≤ t_max) :
   _b (A * b0+(b0 - y % b0)+1)
     (((b0 - y % b0)+1)::ₘMultiset.replicate A b0)
     (((b0 - y % b0)+1)::ₘC2) ((b0 - y % b0)+1) ((b0 - y % b0)+1):=by
 set r:=y % b0;set t:=b0 - r
 have hr_lt:r < b0:=Nat.mod_lt y (by omega)
 have ht1:1≤ t:=by omega
 have hyt_dvd:b0 ∣ (y+t):=by
   have h1:y=b0 * (y / b0)+r:=(Nat.div_add_mod y b0).symm;refine ⟨y / b0+1,?_⟩
   conv_lhs => rw [h1]
   rw [mul_add,mul_one];dsimp [t];omega
 set x:=(y+t) / b0;have hxb0:x * b0=y+t:=Nat.div_mul_cancel hyt_dvd
 have hx1:1≤ x:=by
   have hle:b0≤ y+t:=by have:=Nat.mod_le y b0;omega
   exact Nat.div_pos hle (by omega)
 have hCrem_ne:C2.erase y≠ 0:=card_pos.mp (by
   have:=Multiset.card_erase_add_one hy_mem;omega)
 have hCrem_sum:(C2.erase y).sum+y=A * b0:=by
   have:=Multiset.sum_erase hy_mem;omega
 have hCrem_gt:t < (C2.erase y).sum:=by
   rcases exists_mem_of_ne_zero hCrem_ne with ⟨y',hy'⟩;have hy'_gt:t_max < y':=hgt_all y' (mem_of_mem_erase hy');have hy'_le:y'≤ (C2.erase y).sum:=le_sum_of_mem hy';omega
 have hx_lt_A:x < A:=by
   have:x * b0 < A * b0:=by omega
   exact Nat.lt_of_mul_lt_mul_right this
 have hL:_e (x * b0) (Multiset.replicate x b0) (t::ₘ{y}):=by
   apply _v (x+2)
   · simp
   · exact card_pos.mp (by simp;omega)
   · exact cons_ne_zero
   · intro a ha;rw [mem_replicate] at ha;omega
   · intro a ha;rcases mem_cons.mp ha with rfl | ha'
     · omega
     · rw [mem_singleton.mp ha'];have:=hC2_bd y hy_mem;omega
   · simp [sum_replicate,smul_eq_mul]
   · simp only [sum_cons,sum_singleton];omega
   · set gL:=(Multiset.replicate x b0+(t::ₘ{y})).gcd
     have hgb0:gL ∣ b0:=gcd_dvd (mem_add.mpr (Or.inl (mem_replicate.mpr ⟨by omega,rfl⟩)))
     have hgy:gL ∣ y:=gcd_dvd (mem_add.mpr (Or.inr (mem_cons_of_mem (Multiset.mem_singleton_self _))))
     have hne_b0:gL≠ b0:=fun h => by
       rw [h] at hgy;exact hy_mod (Nat.mod_eq_zero_of_dvd hgy)
     have h2gL:2 * gL≤ b0:=by
       rcases hgb0 with ⟨q,hq⟩
       have hq0:q≠ 0:=by intro h;subst h;omega
       have hq1:q≠ 1:=by intro h;subst h;rw [mul_one] at hq;exact hne_b0 hq.symm
       have hq2:2≤ q:=by omega
       nlinarith only [hq,hq2]
     have hcard_L:(Multiset.replicate x b0).card+(t::ₘ{y}).card - 1=x+1:=by simp
     rw [hcard_L];nlinarith only [h2gL,hx1]
 have hR:_e ((A - x) * b0+t) (t::ₘMultiset.replicate (A - x) b0) (C2.erase y):=by
   apply _v ((A - x)+1+(C2.erase y).card)
   · simp only [card_cons,card_replicate]
   · exact cons_ne_zero
   · exact hCrem_ne
   · intro a ha;rcases mem_cons.mp ha with rfl | ha'
     · omega
     · rw [mem_replicate] at ha';omega
   · intro a ha;have:=hC2_bd a (mem_of_mem_erase ha);omega
   · simp only [sum_cons,sum_replicate,smul_eq_mul];omega
   · have h1:x * b0+(A - x) * b0=A * b0:=by
       rw [← Nat.add_mul,Nat.add_sub_cancel' (le_of_lt hx_lt_A)]
     omega
   · set gR:=((t::ₘMultiset.replicate (A - x) b0)+C2.erase y).gcd
     have hcard_R:(t::ₘMultiset.replicate (A - x) b0).card+(C2.erase y).card - 1 =
         (A - x)+(C2.erase y).card:=by simp only [card_cons,card_replicate];omega
     rw [hcard_R]
     by_cases hg1:gR≤ 1
     · have h2c:=_h (s:=C2.erase y) (m:=2)
         (fun a ha => hC2_bd a (mem_of_mem_erase ha))
       have hsum_R:(C2.erase y).sum=(A - x) * b0+t:=by
         have h1:x * b0+(A - x) * b0=A * b0:=by
           rw [← Nat.add_mul,Nat.add_sub_cancel' (le_of_lt hx_lt_A)]
         omega
       nlinarith only [hg1,h2c,hsum_R,hb0_2,ht1]
     · have hg2:2≤ gR:=by omega
       have hgb0:gR ∣ b0:=gcd_dvd (mem_add.mpr (Or.inl
         (mem_cons_of_mem (mem_replicate.mpr ⟨by omega,rfl⟩))))
       have hgt:gR ∣ t:=gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self _ _)))
       have hgy:gR ∣ y:=by
         have hd1:gR ∣ (x * b0):=dvd_mul_of_dvd_right hgb0 x;rw [hxb0] at hd1;exact (Nat.dvd_add_left hgt).mp hd1
       have hgdvd_all : ∀ a ∈ Multiset.replicate A b0+C2,gR ∣ a:=fun a ha => by
         rcases mem_add.mp ha with hb | hc
         · rw [mem_replicate] at hb;rw [hb.2];exact hgb0
         · by_cases hay:a=y
           · rw [hay];exact hgy
           · exact gcd_dvd (mem_add.mpr (Or.inr ((mem_erase_of_ne hay).mpr hc)))
       have hnot_mem:gR ∉ Multiset.replicate A b0+C2 :=
         hnodiv gR hg2 (hgdvd_all r1 hr1) (hgdvd_all r2 hr2)
       have h2g_b0:2 * gR≤ b0:=by
         rcases hgb0 with ⟨q,hq⟩
         have hq0:q≠ 0:=by intro h;subst h;omega
         have hq1:q≠ 1:=by
           intro h;subst h;rw [mul_one] at hq
           exact hnot_mem (mem_add.mpr (Or.inl (mem_replicate.mpr ⟨by omega,hq.symm⟩)))
         have hq2:2≤ q:=by omega
         nlinarith only [hq,hq2]
       have h2g_cr : ∀ a ∈ C2.erase y,2 * gR≤ a:=fun a ha => by
         have hga:=hgdvd_all a (mem_add.mpr (Or.inr (mem_of_mem_erase ha)));rcases hga with ⟨q,hq⟩;have ha2:=hC2_bd a (mem_of_mem_erase ha)
         have hq0:q≠ 0:=by intro h;subst h;omega
         have hq1:q≠ 1:=by
           intro h;subst h;rw [mul_one] at hq;exact hnot_mem (mem_add.mpr (Or.inr (hq ▸ mem_of_mem_erase ha)))
         have hq2:2≤ q:=by omega
         nlinarith only [hq,hq2]
       have hsum_cr:=_h h2g_cr
       have hsum_R:(C2.erase y).sum=(A - x) * b0+t:=by
         have h1:x * b0+(A - x) * b0=A * b0:=by
           rw [← Nat.add_mul,Nat.add_sub_cancel' (le_of_lt hx_lt_A)]
         omega
       have hmul_b:(A - x) * (2 * gR)≤ (A - x) * b0:=Nat.mul_le_mul_left _ h2g_b0;nlinarith only [hsum_cr,hsum_R,hmul_b,ht1]
 have hsp:=_Y ht1 (by nlinarith only [hx1,hb0_2]) hL hR
 have hdim:x * b0+1+((A - x) * b0+t)=A * b0+t+1:=by
   have h1:x * b0+(A - x) * b0=A * b0:=by
     rw [← Nat.add_mul,Nat.add_sub_cancel' (le_of_lt hx_lt_A)]
   omega
 have hsp':=_X hdim hsp
 have hrep_B:Multiset.replicate x b0+Multiset.replicate (A - x) b0=Multiset.replicate A b0:=by
   rw [← replicate_add,Nat.add_sub_cancel' (le_of_lt hx_lt_A)]
 have hce_C:{y}+C2.erase y=C2:=by rw [singleton_add,cons_erase hy_mem]
 rw [hrep_B,hce_C] at hsp';exact hsp'

private lemma _b5 {b0 A t_max y0 : ℕ} {C2:Multiset ℕ}
   (hb0_ge3:3≤ b0) (ht_le_tmax:b0 - 2≤ t_max)
   (hC2_bd : ∀ z ∈ C2,2≤ z) (hsum:C2.sum=A * b0)
   (hgt_all : ∀ c ∈ C2,t_max < c)
   (hall_mod1 : ∀ y ∈ C2,y % b0=0∨y % b0=1)
   (hy0_mem:y0 ∈ C2) (hy0_mod1:y0 % b0=1) :
   _b (A * b0+(b0 - 2)+1)
     (((b0 - 2)+1)::ₘMultiset.replicate A b0)
     (((b0 - 2)+1)::ₘC2) ((b0 - 2)+1) ((b0 - 2)+1):=by
 set ones:=C2.filter (fun y => y % b0=1)
 have hones_card:3≤ ones.card:=by
   have hsum_mod:C2.sum % b0=ones.card % b0:=by
     have : ∀ s:Multiset ℕ,(∀ y ∈ s,y % b0=0∨y % b0=1) →
         s.sum % b0=(s.filter (fun y => y % b0=1)).card % b0:=by
       intro s;induction s using induction_on with
       | empty => intro _;simp
       | cons a s ih =>
         intro hall;have ha:=hall a (mem_cons_self _ _);have hs:=ih (fun y hy => hall y (mem_cons_of_mem hy));rcases ha with ha0 | ha1
         · rw [sum_cons,Nat.add_mod,ha0,zero_add,Nat.mod_mod,hs,
             Multiset.filter_cons_of_neg s (by omega)]
         · rw [sum_cons,Nat.add_mod,ha1,hs,
             Multiset.filter_cons_of_pos (p:=fun y => y % b0=1) s ha1,card_cons]
           conv_rhs => rw [Nat.add_mod,Nat.mod_eq_of_lt (by clear * - hb0_ge3;omega:1 < b0),add_comm]
     exact this C2 hall_mod1
   rw [hsum,Nat.mul_mod_left] at hsum_mod;have hdvd:b0 ∣ ones.card:=Nat.dvd_of_mod_eq_zero hsum_mod.symm
   have hpos:0 < ones.card:=card_pos.mpr (_s
     (Multiset.mem_filter.mpr ⟨hy0_mem,hy0_mod1⟩))
   exact le_trans hb0_ge3 (Nat.le_of_dvd hpos hdvd)
 have hones_ne1:ones≠ 0:=card_pos.mp (by omega)
 rcases exists_mem_of_ne_zero hones_ne1 with ⟨y1,hy1_o⟩;have hy1_mem:y1 ∈ C2:=(Multiset.mem_filter.mp hy1_o).1;have hy1_m:y1 % b0=1:=(Multiset.mem_filter.mp hy1_o).2
 have hones_ne2:ones.erase y1≠ 0:=card_pos.mp (by
   have:=Multiset.card_erase_add_one hy1_o;omega)
 rcases exists_mem_of_ne_zero hones_ne2 with ⟨y2,hy2_o1⟩;have hy2_o:y2 ∈ ones:=mem_of_mem_erase hy2_o1;have hy2_m:y2 % b0=1:=(Multiset.mem_filter.mp hy2_o).2
 have hones_ne3:(ones.erase y1).erase y2≠ 0:=card_pos.mp (by
   have h1:=Multiset.card_erase_add_one hy1_o
   have h2:=Multiset.card_erase_add_one hy2_o1;omega)
 rcases exists_mem_of_ne_zero hones_ne3 with ⟨y3,hy3_o2⟩;have hy3_m:y3 % b0=1:=(Multiset.mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hy3_o2))).2
 have hle_C2:y1::ₘy2::ₘ{y3}≤ C2:=by
   have h1:y1::ₘy2::ₘ{y3}≤ ones:=by
     have h3:{y3}≤ (ones.erase y1).erase y2:=Multiset.singleton_le.mpr hy3_o2;have h2:=Multiset.cons_le_cons y2 h3;rw [cons_erase hy2_o1] at h2;have h1':=Multiset.cons_le_cons y1 h2
     rwa [cons_erase hy1_o] at h1'
   exact le_trans h1 (Multiset.filter_le _ _)
 rcases Multiset.le_iff_exists_add.mp hle_C2 with ⟨C2_rest,hC2_sp⟩;set C2_rem:=y3::ₘC2_rest
 have hC2_eq:y1::ₘy2::ₘC2_rem=C2:=by
   rw [hC2_sp];simp only [C2_rem,← singleton_add];abel
 set t:=b0 - 2
 have ht1:1≤ t:=by omega
 have hyt_dvd:b0 ∣ (y1+y2+t):=by
   have h1:y1=b0 * (y1 / b0)+1:=by rw [← hy1_m];exact (Nat.div_add_mod y1 b0).symm
   have h2:y2=b0 * (y2 / b0)+1:=by rw [← hy2_m];exact (Nat.div_add_mod y2 b0).symm
   refine ⟨y1 / b0+y2 / b0+1,?_⟩
   conv_lhs => rw [h1,h2]
   rw [mul_add,mul_add,mul_one];dsimp [t];omega
 set x:=(y1+y2+t) / b0;have hxb0:x * b0=y1+y2+t:=Nat.div_mul_cancel hyt_dvd
 have hx1:1≤ x:=Nat.div_pos (by have:=hC2_bd y1 hy1_mem;omega) (by omega)
 have hCrem_sum:C2_rem.sum+y1+y2=A * b0:=by
   have:=congrArg Multiset.sum hC2_eq;simp only [sum_cons] at this;omega
 have hy3_gt:t < C2_rem.sum:=by
   have hy3_in:y3 ∈ C2:=hC2_eq ▸ mem_cons_of_mem (mem_cons_of_mem (mem_cons_self _ _));have h1:=hgt_all y3 hy3_in;have h2:y3≤ C2_rem.sum:=le_sum_of_mem (mem_cons_self _ _);omega
 have hx_lt_A:x < A:=Nat.lt_of_mul_lt_mul_right (by omega:x * b0 < A * b0)
 have hL:_e (x * b0) (Multiset.replicate x b0) (t::ₘy1::ₘ{y2}):=by
   apply _v (x+3)
   · simp
   · exact card_pos.mp (by simp;omega)
   · exact cons_ne_zero
   · intro a ha;rw [mem_replicate] at ha;omega
   · intro a ha;rcases mem_cons.mp ha with rfl | ha1
     · omega
     · rcases mem_cons.mp ha1 with ha_eq | ha2
       · rw [ha_eq];have:=hC2_bd y1 hy1_mem;omega
       · rw [mem_singleton.mp ha2];have:=hC2_bd y2 (hC2_eq ▸ mem_cons_of_mem (mem_cons_self _ _));omega
   · simp [sum_replicate,smul_eq_mul]
   · simp only [sum_cons,sum_singleton];omega
   · set gL:=(Multiset.replicate x b0+(t::ₘy1::ₘ{y2})).gcd
     have hgb0:gL ∣ b0:=gcd_dvd (mem_add.mpr (Or.inl (mem_replicate.mpr ⟨by omega,rfl⟩)))
     have hgy1:gL ∣ y1:=gcd_dvd (mem_add.mpr (Or.inr (mem_cons_of_mem (mem_cons_self _ _))))
     have hgL1:gL=1:=by
       have h1:gL ∣ (y1 % b0):=(Nat.dvd_mod_iff hgb0).mpr hgy1;rw [hy1_m] at h1;exact Nat.eq_one_of_dvd_one h1
     have hcard_L:(Multiset.replicate x b0).card+(t::ₘy1::ₘ{y2}).card - 1=x+2:=by simp
     rw [hgL1,one_mul,hcard_L];nlinarith only [hb0_ge3,hx1]
 have hR:_e ((A - x) * b0+t) (t::ₘMultiset.replicate (A - x) b0) C2_rem:=by
   apply _v ((A - x)+1+C2_rem.card)
   · simp only [card_cons,card_replicate]
   · exact cons_ne_zero
   · exact cons_ne_zero
   · intro a ha;rcases mem_cons.mp ha with rfl | ha'
     · omega
     · rw [mem_replicate] at ha';omega
   · intro a ha;have:=hC2_bd a (hC2_eq ▸ mem_cons_of_mem (mem_cons_of_mem ha));omega
   · simp only [sum_cons,sum_replicate,smul_eq_mul];omega
   · have h1:x * b0+(A - x) * b0=A * b0:=by
       rw [← Nat.add_mul,Nat.add_sub_cancel' (le_of_lt hx_lt_A)]
     omega
   · set gR:=((t::ₘMultiset.replicate (A - x) b0)+C2_rem).gcd
     have hgb0:gR ∣ b0:=gcd_dvd (mem_add.mpr (Or.inl
       (mem_cons_of_mem (mem_replicate.mpr ⟨by omega,rfl⟩))))
     have hgy3:gR ∣ y3:=gcd_dvd (mem_add.mpr (Or.inr (mem_cons_self _ _)))
     have hgR1:gR=1:=by
       have h1:gR ∣ (y3 % b0):=(Nat.dvd_mod_iff hgb0).mpr hgy3;rw [hy3_m] at h1;exact Nat.eq_one_of_dvd_one h1
     have hcard_R:(t::ₘMultiset.replicate (A - x) b0).card+C2_rem.card - 1=(A - x)+C2_rem.card:=by
       simp only [card_cons,card_replicate];omega
     rw [hgR1,one_mul,hcard_R]
     have h2c:=_h (s:=C2_rem) (m:=2)
       (fun a ha => hC2_bd a (hC2_eq ▸ mem_cons_of_mem (mem_cons_of_mem ha)))
     have hsum_R:C2_rem.sum=(A - x) * b0+t:=by
       have h1:x * b0+(A - x) * b0=A * b0:=by
         rw [← Nat.add_mul,Nat.add_sub_cancel' (le_of_lt hx_lt_A)]
       omega
     nlinarith only [h2c,hsum_R,hb0_ge3,ht1]
 have hsp:=_Y ht1 (by nlinarith only [hx1,hb0_ge3]) hL hR
 have hdim:x * b0+1+((A - x) * b0+t)=A * b0+t+1:=by
   have h1:x * b0+(A - x) * b0=A * b0:=by
     rw [← Nat.add_mul,Nat.add_sub_cancel' (le_of_lt hx_lt_A)]
   omega
 have hsp':=_X hdim hsp
 have hrep_B:Multiset.replicate x b0+Multiset.replicate (A - x) b0=Multiset.replicate A b0:=by
   rw [← replicate_add,Nat.add_sub_cancel' (le_of_lt hx_lt_A)]
 have hC_eq':(y1::ₘ{y2})+C2_rem=C2:=by
   rw [← hC2_eq];simp only [← singleton_add];abel
 rw [hrep_B,hC_eq'] at hsp';exact hsp'

private lemma _as {w v b0 A r1 r2 : ℕ} {C2:Multiset ℕ}
   (hw3:3≤ w) (hwv:w≤ v) (hwv7:7≤ w+v)
   (hb0_2:2≤ b0) (hb0_w:b0≤ w) (hA2:2≤ A)
   (hC2_card:2≤ C2.card) (hC2_bd : ∀ y ∈ C2,2≤ y∧y≤ v)
   (hsum:C2.sum=A * b0)
   (hr1:r1 ∈ Multiset.replicate A b0+C2) (hr2:r2 ∈ Multiset.replicate A b0+C2)
   (hnodiv : ∀ g : ℕ,2≤ g→ g ∣ r1→ g ∣ r2→ g ∉ Multiset.replicate A b0+C2) :
   ∃ t,1≤ t∧t≤ w - 2∧2 * t+5≤ w+v ∧
     _b (A * b0+t+1) ((t+1)::ₘMultiset.replicate A b0) ((t+1)::ₘC2) (t+1) (t+1):=by
 set t_max:=if w=v then w - 3 else w - 2
 have htmax_bd:t_max≤ w - 2∧2 * t_max+5≤ w+v:=by
   by_cases heq:w=v
   · simp only [t_max,heq,↓reduceIte];omega
   · simp only [t_max,heq,↓reduceIte];omega
 have hB2_ne:Multiset.replicate A b0≠ 0:=card_pos.mp (by simp;omega)
 have hC2_ne:C2≠ 0:=card_pos.mp (by omega)
 have hge2_all : ∀ x ∈ Multiset.replicate A b0+C2,2≤ x:=fun x hx => by
   rcases mem_add.mp hx with hb | hc
   · rw [mem_replicate] at hb;omega
   · exact (hC2_bd x hc).1
 by_cases hcase1 : ∃ c ∈ C2,c≤ t_max
 · rcases hcase1 with ⟨c,hc_mem,hc_le⟩;have hc2:2≤ c:=(hC2_bd c hc_mem).1
   have hmt:_e (A * b0) (Multiset.replicate A b0) C2 :=
     _bd hB2_ne hC2_ne hr1 hr2 hge2_all
       (by simp [sum_replicate,smul_eq_mul]) hsum hnodiv
   exact ⟨c,by omega,by omega,by omega,
     _ag (by omega) (by nlinarith only [hA2,hb0_2]) hc_mem hmt⟩
 push Not at hcase1
 have hex_ndvd : ∃ y0 ∈ C2,¬ (b0 ∣ y0):=by
   by_contra hall
   push Not at hall
   have hb0_dvd : ∀ x ∈ Multiset.replicate A b0+C2,b0 ∣ x:=fun x hx => by
     rcases mem_add.mp hx with hb | hc
     · rw [mem_replicate] at hb;rw [hb.2]
     · exact hall x hc
   exact hnodiv b0 hb0_2 (hb0_dvd r1 hr1) (hb0_dvd r2 hr2)
     (mem_add.mpr (Or.inl (mem_replicate.mpr ⟨by omega,rfl⟩)))
 by_cases hcase2 : ∃ y ∈ C2,y % b0≠ 0∧b0 - y % b0≤ t_max
 · rcases hcase2 with ⟨y,hy_mem,hy_mod,ht_le⟩
   have hr_lt:y % b0 < b0:=Nat.mod_lt y (by omega)
   exact ⟨b0 - y % b0,by omega,by omega,by omega,
     _b4 hb0_2 hA2 hC2_card (fun z hz => (hC2_bd z hz).1)
       hsum hr1 hr2 hnodiv hcase1 hy_mem hy_mod ht_le⟩
 push Not at hcase2
 have hall_mod1 : ∀ y ∈ C2,y % b0=0∨y % b0=1:=by
   intro y hy
   by_cases h0:y % b0=0
   · exact Or.inl h0
   · right;have hgt:t_max < b0 - y % b0:=hcase2 y hy h0
     by_cases hwv_eq:w=v
     · simp only [t_max,hwv_eq,↓reduceIte] at hgt
       by_cases hb0_eq:b0=w
       · have hy_lt:y < b0:=by
           have hle:=(hC2_bd y hy).2;have hne:y≠ b0:=fun h => h0 (by rw [h,Nat.mod_self])
           omega
         have hmod_eq:y % b0=y:=Nat.mod_eq_of_lt hy_lt
         have hy2:y=2:=by have:=(hC2_bd y hy).1;omega
         have hb0_4:b0=4:=by
           have h1:=hcase1 y hy;simp only [t_max,hwv_eq,↓reduceIte] at h1;omega
         exfalso
         have h2dvd_all : ∀ z ∈ Multiset.replicate A b0+C2,2 ∣ z:=fun z hz => by
           rcases mem_add.mp hz with hb | hc
           · rw [mem_replicate] at hb;rw [hb.2,hb0_4];decide
           · have hz2:=(hC2_bd z hc).1;have hzw:=(hC2_bd z hc).2
             by_cases hz3:z=3
             · exfalso
               have h3:=hcase2 z hc (by rw [hz3,hb0_4];decide)
               simp only [t_max,hwv_eq,↓reduceIte,hz3,hb0_4] at h3;omega
             · have:z=2∨z=4:=by omega
               rcases this with rfl | rfl <;> decide
         exact hnodiv 2 le_rfl (h2dvd_all r1 hr1) (h2dvd_all r2 hr2)
           (mem_add.mpr (Or.inr (hy2 ▸ hy)))
       · omega
     · simp only [t_max,hwv_eq,↓reduceIte] at hgt;omega
 rcases hex_ndvd with ⟨y0,hy0_mem,hy0_ndvd⟩
 have hy0_mod1:y0 % b0=1:=by
   rcases hall_mod1 y0 hy0_mem with h0 | h1
   · exact absurd (Nat.dvd_of_mod_eq_zero h0) hy0_ndvd
   · exact h1
 have hb0_ge3:3≤ b0:=by
   by_contra hlt
   have hb0_2eq:b0=2:=by omega
   have hgt:=hcase2 y0 hy0_mem (by omega)
   rw [hy0_mod1,hb0_2eq] at hgt
   by_cases hwv_eq:w=v
   · simp only [t_max,hwv_eq,↓reduceIte] at hgt;omega
   · simp only [t_max,hwv_eq,↓reduceIte] at hgt;omega
 have ht_le_tmax:b0 - 2≤ t_max:=by
   by_cases hwv_eq:w=v
   · simp only [t_max,hwv_eq,↓reduceIte]
     have hb0_ne:b0≠ w:=fun h => by
       have hle:=(hC2_bd y0 hy0_mem).2
       have hlt:y0 < b0:=by
         have hne:y0≠ b0:=fun he => by rw [he,Nat.mod_self] at hy0_mod1;omega
         omega
       rw [Nat.mod_eq_of_lt hlt] at hy0_mod1;have:=(hC2_bd y0 hy0_mem).1;omega
     omega
   · simp only [t_max,hwv_eq,↓reduceIte];omega
 exact ⟨b0 - 2,by omega,by omega,by omega,
   _b5 hb0_ge3 ht_le_tmax (fun z hz => (hC2_bd z hz).1)
     hsum hcase1 hall_mod1 hy0_mem hy0_mod1⟩

private lemma _aI {d₁ d₂ f₁ f₂ s₁ v₀ v_t : ℕ}
   {B₁ C₁_rem B_t C_t:Multiset ℕ}
   (x₁ y₁ z₁ : Perm (Fin d₁)) (u₀ : Fin d₁)
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (htr₁ : Transitive x₁ y₁ z₁)
   (hfx₁ : fullCycleType x₁ = f₁ ::ₘ f₂ ::ₘ Multiset.replicate s₁ 1)
   (hfy₁ : fullCycleType y₁ = B₁)
   (hfz₁ : fullCycleType z₁ = v₀ ::ₘ C₁_rem)
   (hzu₀ : oL z₁ u₀ = v₀) (hxyu₀ : oL x₁ (y₁ u₀)=f₂)
   (ht:_e d₂ B_t (v_t::ₘC_t)) :
   ∃ (x y z:Perm (Fin (d₁ + d₂))),
     fullCycleType x=f₁ ::ₘ (f₂ + (B_t.card+C_t.card)) ::ₘ
       Multiset.replicate (s₁ + (d₂ - (B_t.card+C_t.card))) 1 ∧
     fullCycleType y=B₁ + B_t ∧
     fullCycleType z=(v₀ + v_t)::ₘ(C₁_rem+C_t) ∧
     x * y * z=1∧Transitive x y z ∧
     (∀ a b:Fin d₁,z₁.SameCycle a b→ z.SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b))) ∧
     (∀ a b:Fin d₁,¬ z₁.SameCycle u₀ a→ ¬ z₁.SameCycle a b →
       ¬ z.SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b))) ∧
     (∀ w:Fin d₁,¬ z₁.SameCycle u₀ w→ oL z (finSumFinEquiv (Sum.inl w))=oL z₁ w) ∧
     (∀ w:Fin d₁,z₁.SameCycle u₀ w→ oL z (finSumFinEquiv (Sum.inl w))=v₀ + v_t) ∧
     (∀ w:Fin d₁,¬ x₁.SameCycle (y₁ u₀) (y₁ w) →
       oL x (y (finSumFinEquiv (Sum.inl w)))=oL x₁ (y₁ w) ∧
       ¬ x.SameCycle (y (finSumFinEquiv (Sum.inl u₀))) (y (finSumFinEquiv (Sum.inl w)))) ∧
     (∀ w:Fin d₁,x₁.SameCycle (y₁ u₀) (y₁ w) →
       oL x (y (finSumFinEquiv (Sum.inl w)))=f₂ + (B_t.card+C_t.card) ∧
       x.SameCycle (y (finSumFinEquiv (Sum.inl u₀))) (y (finSumFinEquiv (Sum.inl w)))) ∧
     (∀ a b:Fin d₁,x₁.SameCycle (y₁ a) (y₁ b) →
       x.SameCycle (y (finSumFinEquiv (Sum.inl a))) (y (finSumFinEquiv (Sum.inl b)))) ∧
     (∀ w:Fin d₁,oL y (finSumFinEquiv (Sum.inl w))=oL y₁ w) ∧
     (∀ a b:Fin d₁,y.SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔
       y₁.SameCycle a b):=by
 rcases ht with ⟨x₂,y₂,z₂,g₂,hxyz₂,htr₂,hgoL₂,hfx₂,hfy₂,hfz₂,_,hzf₂⟩
 have hv_mem:v_t ∈ fullCycleType z₂ := by rw [hfz₂];exact mem_cons_self _ _
 rcases _i hv_mem with ⟨w₂0,hw₂0⟩;rcases hzf₂ w₂0 with ⟨u₂,hzsc₂,hxsc₂⟩
 have hzu₂ : oL z₂ u₂ = v_t:=by rw [← _l hzsc₂,hw₂0]
 have hfT_eq:B_t.card+(v_t::ₘC_t).card - 1=B_t.card+C_t.card:=by simp
 have hxyu₂ : oL x₂ (y₂ u₂)=B_t.card+C_t.card:=by rw [← _l hxsc₂,hgoL₂,hfT_eq]
 have hxyz₁':x₁⁻¹ * z₁⁻¹ * y₁⁻¹ = 1:=by
   have h1:y₁ * z₁ = x₁⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz₁)
   rw [mul_assoc,← mul_inv_rev,h1,inv_inv,inv_mul_cancel]
 have hxyz₂':x₂⁻¹ * z₂⁻¹ * y₂⁻¹ = 1:=by
   have h1:y₂ * z₂ = x₂⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz₂)
   rw [mul_assoc,← mul_inv_rev,h1,inv_inv,inv_mul_cancel]
 have htr₁':Transitive x₁⁻¹ z₁⁻¹ y₁⁻¹ := by
   rw [_r hxyz₁'];rw [_r hxyz₁] at htr₁
   have hle:Subgroup.closure ({y₁,z₁}:Set (Perm (Fin d₁))) ≤
       Subgroup.closure ({z₁⁻¹,y₁⁻¹}:Set (Perm (Fin d₁))):=by
     rw [closure_le];intro q hq;rcases Set.mem_insert_iff.mp hq with hqy | hq'
     · rw [hqy,← inv_inv y₁];exact Subgroup.inv_mem _ (subset_closure (by simp))
     · rw [Set.mem_singleton_iff.mp hq',← inv_inv z₁]
       exact Subgroup.inv_mem _ (subset_closure (by simp))
   intro a b;rcases htr₁ a b with ⟨p,hp,hpa⟩;exact ⟨p,hle hp,hpa⟩
 have htr₂':Transitive x₂⁻¹ z₂⁻¹ y₂⁻¹ := by
   rw [_r hxyz₂'];rw [_r hxyz₂] at htr₂
   have hle:Subgroup.closure ({y₂,z₂}:Set (Perm (Fin d₂))) ≤
       Subgroup.closure ({z₂⁻¹,y₂⁻¹}:Set (Perm (Fin d₂))):=by
     rw [closure_le];intro q hq;rcases Set.mem_insert_iff.mp hq with hqy | hq'
     · rw [hqy,← inv_inv y₂];exact Subgroup.inv_mem _ (subset_closure (by simp))
     · rw [Set.mem_singleton_iff.mp hq',← inv_inv z₂]
       exact Subgroup.inv_mem _ (subset_closure (by simp))
   intro a b;rcases htr₂ a b with ⟨p,hp,hpa⟩;exact ⟨p,hle hp,hpa⟩
 let i₁ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl u₀);let i₂ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr u₂);let j₁ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl (z₁⁻¹ u₀));let j₂ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr (z₂⁻¹ u₂));let X':=_a x₁⁻¹ x₂⁻¹ * swap j₁ j₂;let Z':=_a z₁⁻¹ z₂⁻¹ * swap i₁ i₂;let Y':=_a y₁⁻¹ y₂⁻¹;have halg':X' * Z' * Y'=1:=_b0 hxyz₁' hxyz₂' u₀ u₂;have htr':Transitive X' Z' Y':=_aO hxyz₁' hxyz₂' htr₁' htr₂' u₀ u₂;let x:=X'⁻¹;let y:=Y'⁻¹;let z:=Z'⁻¹
 have hxyz:x * y * z=1:=by
   have h1:Z' * Y'=X'⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using halg')
   have h2:Y'⁻¹ * Z'⁻¹ = X':=by rw [← mul_inv_rev,h1,inv_inv]
   rw [mul_assoc,h2,inv_mul_cancel]
 have htr:Transitive x y z:=by
   rw [_r hxyz];rw [_r halg'] at htr'
   have hle:Subgroup.closure ({Z',Y'}:Set (Perm (Fin (d₁ + d₂)))) ≤
       Subgroup.closure ({y,z}:Set (Perm (Fin (d₁ + d₂)))):=by
     rw [closure_le];intro q hq;rcases Set.mem_insert_iff.mp hq with hqz | hq'
     · rw [hqz,← inv_inv Z'];exact Subgroup.inv_mem _ (subset_closure (by simp [z]))
     · rw [Set.mem_singleton_iff.mp hq',← inv_inv Y']
       exact Subgroup.inv_mem _ (subset_closure (by simp [y]))
   intro a b;rcases htr' a b with ⟨p,hp,hpa⟩;exact ⟨p,hle hp,hpa⟩
 have hsc_x_z1:x₁.SameCycle (z₁⁻¹ u₀) (y₁ u₀):=by
   have h1:x₁ (y₁ u₀)=z₁⁻¹ u₀ := by
     have ha:(x₁ * y₁ * z₁) (z₁⁻¹ u₀)=z₁⁻¹ u₀ := by rw [hxyz₁];rfl
     simp only [Perm.mul_apply] at ha;rw [← Perm.mul_apply z₁ z₁⁻¹,mul_inv_cancel,Perm.one_apply] at ha;exact ha
   exact ⟨-1,by rw [zpow_neg_one,Perm.inv_eq_iff_eq];exact h1.symm⟩
 have hsc_x_z2:x₂.SameCycle (z₂⁻¹ u₂) (y₂ u₂):=by
   have h1:x₂ (y₂ u₂)=z₂⁻¹ u₂ := by
     have ha:(x₂ * y₂ * z₂) (z₂⁻¹ u₂)=z₂⁻¹ u₂ := by rw [hxyz₂];rfl
     simp only [Perm.mul_apply] at ha;rw [← Perm.mul_apply z₂ z₂⁻¹,mul_inv_cancel,Perm.one_apply] at ha;exact ha
   exact ⟨-1,by rw [zpow_neg_one,Perm.inv_eq_iff_eq];exact h1.symm⟩
 have hnot_x : ¬ (_a x₁⁻¹ x₂⁻¹).SameCycle j₁ j₂ :=
   _k x₁⁻¹ x₂⁻¹ (z₁⁻¹ u₀) (z₂⁻¹ u₂)
 have hnot_z : ¬ (_a z₁⁻¹ z₂⁻¹).SameCycle i₁ i₂ :=
   _k z₁⁻¹ z₂⁻¹ u₀ u₂
 have hfx:fullCycleType x=f₁ ::ₘ (f₂ + (B_t.card+C_t.card)) ::ₘ
     Multiset.replicate (s₁ + (d₂ - (B_t.card+C_t.card))) 1:=by
   have h:=_Q (_a x₁⁻¹ x₂⁻¹) hnot_x
   rw [_F,_I,_a1,_m,_m,
     _ai,_ai,hfx₁,hfx₂,hfT_eq,_l hsc_x_z1,hxyu₀,
     _l hsc_x_z2,hxyu₂] at h
   rw [← _m X'] at h
   have h2:fullCycleType x+({f₂}+{B_t.card+C_t.card}) =
       (f₁ ::ₘ (f₂ + (B_t.card+C_t.card))::ₘMultiset.replicate (s₁ + (d₂ - (B_t.card+C_t.card))) 1) +
       ({f₂}+{B_t.card+C_t.card}):=by
     calc fullCycleType x+({f₂}+{B_t.card+C_t.card})
         = fullCycleType x+{f₂,B_t.card+C_t.card}:=rfl
       _=(f₁ ::ₘ f₂ ::ₘ Multiset.replicate s₁ 1) +
           ((B_t.card+C_t.card)::ₘMultiset.replicate (d₂ - (B_t.card+C_t.card)) 1) +
           {f₂ + (B_t.card+C_t.card)}:=h
       _=(f₁ ::ₘ (f₂ + (B_t.card+C_t.card))::ₘMultiset.replicate (s₁ + (d₂ - (B_t.card+C_t.card))) 1) +
           ({f₂}+{B_t.card+C_t.card}):=by
           rw [replicate_add];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hy_eq:y=_a y₁ y₂ := by simp [y,Y',_ap]
 have hfy:fullCycleType y=B₁ + B_t:=by rw [hy_eq,_F,hfy₁,hfy₂]
 have hfz:fullCycleType z=(v₀ + v_t)::ₘ(C₁_rem+C_t):=by
   have h:=_Q (_a z₁⁻¹ z₂⁻¹) hnot_z
   rw [_F,_I,_a1,_m,_m,
     _ai,_ai,hfz₁,hfz₂,hzu₀,hzu₂] at h
   rw [← _m Z'] at h
   have h2:fullCycleType z+({v₀}+{v_t})=((v₀ + v_t)::ₘ(C₁_rem+C_t))+({v₀}+{v_t}):=by
     calc fullCycleType z+({v₀}+{v_t})
         = fullCycleType z+{v₀,v_t}:=rfl
       _=(v₀ ::ₘ C₁_rem)+(v_t::ₘC_t)+{v₀ + v_t}:=h
       _=((v₀ + v_t)::ₘ(C₁_rem+C_t))+({v₀}+{v_t}):=by simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hsc_inv_iff : ∀ {n : ℕ} (p:Perm (Fin n)) (a b:Fin n),p⁻¹.SameCycle a b↔p.SameCycle a b :=
   fun p a b => ⟨fun ⟨k,hk⟩ => ⟨-k,by simpa using hk⟩,fun ⟨k,hk⟩ => ⟨-k,by simpa using hk⟩⟩
 have hps_sc_inl : ∀ {n m : ℕ} (p:Perm (Fin n)) (q:Perm (Fin m)) (a b:Fin n),
     (_a p q).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b))↔p.SameCycle a b:=by
   intro n m p q a b;constructor
   · rintro ⟨k,hk⟩;refine ⟨k,?_⟩
     have hpow : ∀ (r : ℤ) (u:Fin n),((_a p q) ^ r) (finSumFinEquiv (Sum.inl u)) =
         finSumFinEquiv (Sum.inl ((p ^ r) u)):=by
       intro r;induction r using Int.induction_on with
       | zero => intro u;rfl
       | succ r ih => intro u;rw [show (r : ℤ)+1=1+(r : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply,ih,_W,zpow_add,zpow_one,Perm.mul_apply]
       | pred r ih => intro u;rw [show -(r : ℤ) - 1 = -1 + -(r : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,ih,_ap,_W,zpow_add,zpow_neg_one,Perm.mul_apply]
     rw [hpow] at hk;exact Sum.inl.inj (finSumFinEquiv.injective hk)
   · rintro ⟨k,hk⟩;refine ⟨k,?_⟩
     have hpow : ∀ (r : ℤ) (u:Fin n),((_a p q) ^ r) (finSumFinEquiv (Sum.inl u)) =
         finSumFinEquiv (Sum.inl ((p ^ r) u)):=by
       intro r;induction r using Int.induction_on with
       | zero => intro u;rfl
       | succ r ih => intro u;rw [show (r : ℤ)+1=1+(r : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply,ih,_W,zpow_add,zpow_one,Perm.mul_apply]
       | pred r ih => intro u;rw [show -(r : ℤ) - 1 = -1 + -(r : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,ih,_ap,_W,zpow_add,zpow_neg_one,Perm.mul_apply]
     rw [hpow,hk]
 have hy_inl : ∀ w:Fin d₁,y (finSumFinEquiv (Sum.inl w))=finSumFinEquiv (Sum.inl (y₁ w)):=fun w => by
   rw [hy_eq,_W]
 refine ⟨x,y,z,hfx,hfy,hfz,hxyz,htr,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · intro a b hab;rw [show z=Z'⁻¹ from rfl,hsc_inv_iff]
   by_cases ha:z₁.SameCycle u₀ a
   · have h1:Z'.SameCycle i₁ (finSumFinEquiv (Sum.inl a)) :=
       (_o (_a z₁⁻¹ z₂⁻¹) hnot_z _).mpr
         (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr ha)))
     have h2:Z'.SameCycle i₁ (finSumFinEquiv (Sum.inl b)) :=
       (_o (_a z₁⁻¹ z₂⁻¹) hnot_z _).mpr
         (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr (ha.trans hab))))
     exact h1.symm.trans h2
   · have ha1 : ¬ (_a z₁⁻¹ z₂⁻¹).SameCycle i₁ (finSumFinEquiv (Sum.inl a)):=fun h =>
       ha ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h))
     have ha2 : ¬ (_a z₁⁻¹ z₂⁻¹).SameCycle i₂ (finSumFinEquiv (Sum.inl a)):=fun h =>
       _k z₁⁻¹ z₂⁻¹ a u₂ h.symm
     exact (_a2 (_a z₁⁻¹ z₂⁻¹) ha1 ha2).mpr
       ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hab))
 · intro a b ha hab hsc;rw [show z=Z'⁻¹ from rfl,hsc_inv_iff] at hsc
   have ha1 : ¬ (_a z₁⁻¹ z₂⁻¹).SameCycle i₁ (finSumFinEquiv (Sum.inl a)):=fun h =>
     ha ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h))
   have ha2 : ¬ (_a z₁⁻¹ z₂⁻¹).SameCycle i₂ (finSumFinEquiv (Sum.inl a)):=fun h =>
     _k z₁⁻¹ z₂⁻¹ a u₂ h.symm
   exact hab ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp
     ((_a2 (_a z₁⁻¹ z₂⁻¹) ha1 ha2).mp hsc)))
 · intro w hw
   have hw1 : ¬ (_a z₁⁻¹ z₂⁻¹).SameCycle i₁ (finSumFinEquiv (Sum.inl w)):=fun h =>
     hw ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h))
   have hw2 : ¬ (_a z₁⁻¹ z₂⁻¹).SameCycle i₂ (finSumFinEquiv (Sum.inl w)):=fun h =>
     _k z₁⁻¹ z₂⁻¹ w u₂ h.symm
   rw [show z=Z'⁻¹ from rfl,_ai,_aS (_a z₁⁻¹ z₂⁻¹) hw1 hw2,
     _I,_ai]
 · intro w hw
   have hsc:Z'.SameCycle i₁ (finSumFinEquiv (Sum.inl w)) :=
     (_o (_a z₁⁻¹ z₂⁻¹) hnot_z _).mpr
       (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hw)))
   rw [show z=Z'⁻¹ from rfl,_ai,← _l hsc,
     _ax (_a z₁⁻¹ z₂⁻¹) hnot_z,_I,_a1,
     _ai,_ai,hzu₀,hzu₂]
 · intro w hw
   have hw1 : ¬ (_a x₁⁻¹ x₂⁻¹).SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ w))):=fun h =>
     hw (hsc_x_z1.symm.trans ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h)))
   have hw2 : ¬ (_a x₁⁻¹ x₂⁻¹).SameCycle j₂ (finSumFinEquiv (Sum.inl (y₁ w))):=fun h =>
     _k x₁⁻¹ x₂⁻¹ (y₁ w) (z₂⁻¹ u₂) h.symm
   constructor
   · rw [hy_inl,show x=X'⁻¹ from rfl,_ai,_aS (_a x₁⁻¹ x₂⁻¹) hw1 hw2,
       _I,_ai]
   · rw [hy_inl,hy_inl,show x=X'⁻¹ from rfl,hsc_inv_iff];intro hsc
     have hj1:X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ u₀))) :=
       (_o (_a x₁⁻¹ x₂⁻¹) hnot_x _).mpr
         (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hsc_x_z1)))
     have hjw:=(_o (_a x₁⁻¹ x₂⁻¹) hnot_x _).mp (hj1.trans hsc);rcases hjw with h1 | h2
     · exact hw1 h1
     · exact hw2 h2
 · intro w hw
   have hj1:X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ u₀))) :=
     (_o (_a x₁⁻¹ x₂⁻¹) hnot_x _).mpr
       (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hsc_x_z1)))
   have hjw:X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ w))) :=
     (_o (_a x₁⁻¹ x₂⁻¹) hnot_x _).mpr
       (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr (hsc_x_z1.trans hw))))
   constructor
   · rw [hy_inl,show x=X'⁻¹ from rfl,_ai,← _l hjw,
       _ax (_a x₁⁻¹ x₂⁻¹) hnot_x,_I,_a1,
       _ai,_ai,_l hsc_x_z1,hxyu₀,_l hsc_x_z2,hxyu₂]
   · rw [hy_inl,hy_inl,show x=X'⁻¹ from rfl,hsc_inv_iff];exact hj1.symm.trans hjw
 · intro a b hab;rw [hy_inl,hy_inl,show x=X'⁻¹ from rfl,hsc_inv_iff]
   by_cases ha:x₁.SameCycle (y₁ u₀) (y₁ a)
   · have h1:X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ a))) :=
       (_o (_a x₁⁻¹ x₂⁻¹) hnot_x _).mpr
         (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr (hsc_x_z1.trans ha))))
     have h2:X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ b))) :=
       (_o (_a x₁⁻¹ x₂⁻¹) hnot_x _).mpr
         (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr (hsc_x_z1.trans (ha.trans hab)))))
     exact h1.symm.trans h2
   · have ha1 : ¬ (_a x₁⁻¹ x₂⁻¹).SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ a))):=fun h =>
       ha (hsc_x_z1.symm.trans ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h)))
     have ha2 : ¬ (_a x₁⁻¹ x₂⁻¹).SameCycle j₂ (finSumFinEquiv (Sum.inl (y₁ a))):=fun h =>
       _k x₁⁻¹ x₂⁻¹ (y₁ a) (z₂⁻¹ u₂) h.symm
     exact (_a2 (_a x₁⁻¹ x₂⁻¹) ha1 ha2).mpr
       ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hab))
 · intro w;rw [hy_eq,_I]
 · intro a b;rw [hy_eq];exact hps_sc_inl y₁ y₂ a b

private lemma _al {d₁ d₂ f₁ f₂ s₁ w₀ w_t : ℕ}
   {B₁_rem C₁ B_t C_t:Multiset ℕ}
   (x₁ y₁ z₁ : Perm (Fin d₁)) (u₀ : Fin d₁)
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (htr₁ : Transitive x₁ y₁ z₁)
   (hfx₁ : fullCycleType x₁ = f₁ ::ₘ f₂ ::ₘ Multiset.replicate s₁ 1)
   (hfy₁ : fullCycleType y₁ = w₀ ::ₘ B₁_rem)
   (hfz₁ : fullCycleType z₁ = C₁)
   (hyu₀ : oL y₁ u₀ = w₀) (hxyu₀ : oL x₁ (y₁ u₀)=f₂)
   (ht:_e d₂ (w_t::ₘB_t) C_t) :
   ∃ (x y z:Perm (Fin (d₁ + d₂))),
     fullCycleType x=f₁ ::ₘ (f₂ + (B_t.card+C_t.card)) ::ₘ
       Multiset.replicate (s₁ + (d₂ - (B_t.card+C_t.card))) 1 ∧
     fullCycleType y=(w₀ + w_t)::ₘ(B₁_rem+B_t) ∧
     fullCycleType z=C₁ + C_t ∧
     x * y * z=1∧Transitive x y z ∧
     (∀ a b:Fin d₁,y₁.SameCycle a b→ y.SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b))) ∧
     (∀ a b:Fin d₁,¬ y₁.SameCycle u₀ a→ ¬ y₁.SameCycle a b →
       ¬ y.SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b))) ∧
     (∀ w:Fin d₁,¬ y₁.SameCycle u₀ w→ oL y (finSumFinEquiv (Sum.inl w))=oL y₁ w) ∧
     (∀ w:Fin d₁,y₁.SameCycle u₀ w→ oL y (finSumFinEquiv (Sum.inl w))=w₀ + w_t) ∧
     (∀ w:Fin d₁,¬ x₁.SameCycle (y₁ u₀) (y₁ w) →
       oL x (y (finSumFinEquiv (Sum.inl w)))=oL x₁ (y₁ w) ∧
       ¬ x.SameCycle (y (finSumFinEquiv (Sum.inl u₀))) (y (finSumFinEquiv (Sum.inl w)))) ∧
     (∀ w:Fin d₁,x₁.SameCycle (y₁ u₀) (y₁ w) →
       oL x (y (finSumFinEquiv (Sum.inl w)))=f₂ + (B_t.card+C_t.card) ∧
       x.SameCycle (y (finSumFinEquiv (Sum.inl u₀))) (y (finSumFinEquiv (Sum.inl w)))) ∧
     (∀ a b:Fin d₁,x₁.SameCycle (y₁ a) (y₁ b) →
       x.SameCycle (y (finSumFinEquiv (Sum.inl a))) (y (finSumFinEquiv (Sum.inl b)))) ∧
     (∀ w:Fin d₁,oL z (finSumFinEquiv (Sum.inl w))=oL z₁ w) ∧
     (∀ a b:Fin d₁,z.SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔
       z₁.SameCycle a b):=by
 have hxyz₁':x₁⁻¹ * z₁⁻¹ * y₁⁻¹ = 1:=by
   have h1:y₁ * z₁ = x₁⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz₁)
   rw [mul_assoc,← mul_inv_rev,h1,inv_inv,inv_mul_cancel]
 have htr₁':Transitive x₁⁻¹ z₁⁻¹ y₁⁻¹ := by
   rw [_r hxyz₁'];rw [_r hxyz₁] at htr₁
   have hle:Subgroup.closure ({y₁,z₁}:Set (Perm (Fin d₁))) ≤
       Subgroup.closure ({z₁⁻¹,y₁⁻¹}:Set (Perm (Fin d₁))):=by
     rw [closure_le];intro q hq;rcases Set.mem_insert_iff.mp hq with hqy | hq'
     · rw [hqy,← inv_inv y₁];exact Subgroup.inv_mem _ (subset_closure (by simp))
     · rw [Set.mem_singleton_iff.mp hq',← inv_inv z₁]
       exact Subgroup.inv_mem _ (subset_closure (by simp))
   intro a b;rcases htr₁ a b with ⟨p,hp,hpa⟩;exact ⟨p,hle hp,hpa⟩
 have hz1_eq : ∀ w:Fin d₁,z₁⁻¹ w=x₁ (y₁ w):=fun w => by
   have h1:z₁⁻¹ = x₁ * y₁ := by
     calc z₁⁻¹ = (x₁ * y₁ * z₁) * z₁⁻¹ := by rw [hxyz₁,one_mul]
       _=x₁ * y₁ := by group
   rw [h1,Perm.mul_apply]
 have hsc_x1 : ∀ a b:Fin d₁,x₁⁻¹.SameCycle (z₁⁻¹ a) (z₁⁻¹ b)↔x₁.SameCycle (y₁ a) (y₁ b):=by
   intro a b;rw [_t,hz1_eq a,hz1_eq b]
   have h1:x₁.SameCycle (y₁ a) (x₁ (y₁ a)):=⟨1,by simp⟩
   have h2:x₁.SameCycle (y₁ b) (x₁ (y₁ b)):=⟨1,by simp⟩
   exact ⟨fun h => h1.trans (h.trans h2.symm),fun h => h1.symm.trans (h.trans h2)⟩
 have hoL_x1 : ∀ w:Fin d₁,oL x₁⁻¹ (z₁⁻¹ w)=oL x₁ (y₁ w):=fun w => by
   rw [_ai,hz1_eq w]
   exact (_l (⟨1,by simp⟩:x₁.SameCycle (y₁ w) (x₁ (y₁ w)))).symm
 rcases _aI x₁⁻¹ z₁⁻¹ y₁⁻¹ u₀ hxyz₁' htr₁'
   (by rw [_m,hfx₁]) (by rw [_m,hfz₁])
   (by rw [_m,hfy₁]) (by rw [_ai,hyu₀])
   (by rw [hoL_x1,hxyu₀]) (_E ht) with
   ⟨X,Y,Z,hfx,hfy,hfz,hXYZ,htrX,hzsc,hzdisj,hzo_out,hzo_in,
     hxo_out,hxo_in,hxsc,hyo,hysc⟩
 let x:=X⁻¹;let y:=Z⁻¹;let z:=Y⁻¹
 have hxyz:x * y * z=1:=by
   have h1:Y * Z=X⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hXYZ)
   have h2:Z⁻¹ * Y⁻¹ = X:=by rw [← mul_inv_rev,h1,inv_inv]
   rw [mul_assoc,h2,inv_mul_cancel]
 have htr:Transitive x y z:=by
   rw [_r hxyz];rw [_r hXYZ] at htrX
   have hle:Subgroup.closure ({Y,Z}:Set (Perm (Fin (d₁ + d₂)))) ≤
       Subgroup.closure ({y,z}:Set (Perm (Fin (d₁ + d₂)))):=by
     rw [closure_le];intro q hq;rcases Set.mem_insert_iff.mp hq with hqY | hq'
     · rw [hqY,← inv_inv Y];exact Subgroup.inv_mem _ (subset_closure (by simp [z]))
     · rw [Set.mem_singleton_iff.mp hq',← inv_inv Z]
       exact Subgroup.inv_mem _ (subset_closure (by simp [y]))
   intro a b;rcases htrX a b with ⟨p,hp,hpa⟩;exact ⟨p,hle hp,hpa⟩
 have hY_eq : ∀ w:Fin (d₁ + d₂),y w=x⁻¹ (Y w):=fun w => by
   have h1:Z⁻¹ = X * Y:=by
     calc Z⁻¹ = (X * Y * Z) * Z⁻¹ := by rw [hXYZ,one_mul]
       _=X * Y:=by group
   change Z⁻¹ w=X (Y w);rw [h1,Perm.mul_apply]
 have hoL_x : ∀ w:Fin (d₁ + d₂),oL x (y w)=oL X (Y w):=fun w => by
   rw [hY_eq w];change oL X⁻¹ (X (Y w))=oL X (Y w)
   rw [_ai];exact (_l (⟨1,by simp⟩:X.SameCycle (Y w) (X (Y w)))).symm
 have hsc_x : ∀ a b:Fin (d₁ + d₂),x.SameCycle (y a) (y b)↔X.SameCycle (Y a) (Y b):=by
   intro a b;rw [hY_eq a,hY_eq b];change X⁻¹.SameCycle (X (Y a)) (X (Y b))↔_;rw [_t]
   have h1:X.SameCycle (Y a) (X (Y a)):=⟨1,by simp⟩
   have h2:X.SameCycle (Y b) (X (Y b)):=⟨1,by simp⟩
   exact ⟨fun h => h1.trans (h.trans h2.symm),fun h => h1.symm.trans (h.trans h2)⟩
 have hcard_comm:C_t.card+B_t.card=B_t.card+C_t.card:=add_comm _ _;refine ⟨x,y,z,?_,?_,?_,hxyz,htr,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · rw [_m,hfx,hcard_comm]
 · rw [_m,hfz]
 · rw [_m,hfy]
 · intro a b hab;rw [_t];exact hzsc a b ((_t _ _ _).mpr hab)
 · intro a b h1 h3;rw [_t];exact hzdisj a b (mt (_t _ _ _).mp h1) (mt (_t _ _ _).mp h3)
 · intro w hw;rw [_ai,hzo_out w (mt (_t _ _ _).mp hw),_ai]
 · intro w hw;rw [_ai,hzo_in w ((_t _ _ _).mpr hw)]
 · intro w hw;have h1:=hxo_out w (mt (hsc_x1 u₀ w).mp hw);rw [hoL_x,h1.1,hoL_x1,hsc_x];exact ⟨rfl,h1.2⟩
 · intro w hw;have h1:=hxo_in w ((hsc_x1 u₀ w).mpr hw);rw [hoL_x,h1.1,hcard_comm,hsc_x];exact ⟨rfl,h1.2⟩
 · intro a b hab;rw [hsc_x];exact hxsc a b ((hsc_x1 a b).mpr hab)
 · intro w;rw [_ai,hyo w,_ai]
 · intro a b;rw [_t,hysc a b,_t]

private lemma _bI {d f1 f2 s w0 v0 : ℕ} {B_rem C_rem:Multiset ℕ}
   (x y z:Perm (Fin d)) (u:Fin d)
   (hxyz:x * y * z=1) (htr:Transitive x y z)
   (hfx:fullCycleType x=f1::ₘf2::ₘMultiset.replicate s 1)
   (hfy:fullCycleType y=w0::ₘB_rem)
   (hfz:fullCycleType z=v0::ₘC_rem)
   (hyu:oL y u=w0) (hzu:oL z u=v0) :
   ∃ (x' y' z':Perm (Fin (d+1))),
     x' * y' * z'=1∧Transitive x' y' z' ∧
     fullCycleType x'=f1::ₘf2::ₘMultiset.replicate (s+1) 1 ∧
     fullCycleType y'=(w0+1)::ₘB_rem ∧
     fullCycleType z'=(v0+1)::ₘC_rem ∧
     (∀ w:Fin d,oL x' (y' w.succ)=oL x (y w)) ∧
     (∀ a b:Fin d,x'.SameCycle (y' a.succ) (y' b.succ)↔x.SameCycle (y a) (y b)) ∧
     (∀ w:Fin d,y.SameCycle u w→ oL y' w.succ=oL y w+1∧y'.SameCycle u.succ w.succ) ∧
     (∀ w:Fin d,¬ y.SameCycle u w→ oL y' w.succ=oL y w ∧ ¬ y'.SameCycle u.succ w.succ) ∧
     (∀ a b:Fin d,y'.SameCycle a.succ b.succ↔y.SameCycle a b) ∧
     (∀ w:Fin d,z.SameCycle u w→ oL z' w.succ=oL z w+1∧z'.SameCycle u.succ w.succ) ∧
     (∀ w:Fin d,¬ z.SameCycle u w→ oL z' w.succ=oL z w ∧ ¬ z'.SameCycle u.succ w.succ) ∧
     (∀ a b:Fin d,z'.SameCycle a.succ b.succ↔z.SameCycle a b):=by
 rcases _ca hxyz htr u with ⟨hxyz',htr',hfx',hfy',hfz',hy_out,hy_in,hz_out,hz_in⟩;let t:=swap u.succ (0:Fin (d+1));let x':=t * _u x * t;let y':=t * _u y;let z':=_u z * t;have hxpres:=_c2 (x:=x) (y:=y) u
 have hfx_eq:fullCycleType x'=f1::ₘf2::ₘMultiset.replicate (s+1) 1:=by
   change fullCycleType x'=fullCycleType x+{1} at hfx'
   rw [hfx',hfx,cons_add,cons_add,add_comm (Multiset.replicate s 1) {1},
     singleton_add,Multiset.replicate_succ]
 have hfy_eq:fullCycleType y'=(w0+1)::ₘB_rem:=by
   change fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1} at hfy';rw [hfy,hyu] at hfy'
   exact add_right_cancel (by rw [hfy'];simp only [← singleton_add];abel :
     fullCycleType y'+{w0}=((w0+1)::ₘB_rem)+{w0})
 have hfz_eq:fullCycleType z'=(v0+1)::ₘC_rem:=by
   change fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1} at hfz';rw [hfz,hzu] at hfz'
   exact add_right_cancel (by rw [hfz'];simp only [← singleton_add];abel :
     fullCycleType z'+{v0}=((v0+1)::ₘC_rem)+{v0})

 have hy_sc_iff : ∀ a b:Fin d,y'.SameCycle a.succ b.succ↔y.SameCycle a b:=by
   intro a b
   by_cases ha:y.SameCycle u a
   · constructor
     · intro h;by_cases hb:y.SameCycle u b
       · exact ha.symm.trans hb
       · exfalso;exact (hy_out b hb).2 ((hy_in a ha).2.trans h)
     · intro hab;exact (hy_in a ha).2.symm.trans (hy_in b (ha.trans hab)).2
   · constructor
     · intro h;by_cases hb:y.SameCycle u b
       · exfalso;exact (hy_out a ha).2 ((hy_in b hb).2.trans h.symm)
       ·
         have hstep : ∀ w:Fin d,¬ y.SameCycle u w→ y' w.succ=(y w).succ:=fun w hw => by
           have hne1:(y w).succ≠ u.succ:=fun h =>
             hw (SameCycle.symm ⟨1,by rw [zpow_one];exact Fin.succ_injective _ h⟩)
           have hne2:(y w).succ≠ 0:=Fin.succ_ne_zero _;simp only [y',t,Perm.mul_apply,_H,swap_apply_of_ne_of_ne hne1 hne2]
         have hpow : ∀ n : ℕ,(y' ^ n) a.succ=((y ^ n) a).succ:=by
           intro n;induction n with
           | zero => rfl
           | succ n ih =>
             rw [pow_succ',Perm.mul_apply,ih,hstep ((y ^ n) a) (fun h => ha (h.trans ⟨-(n : ℤ),by simp [zpow_neg]⟩))]
             rw [pow_succ',Perm.mul_apply]
         obtain ⟨m,hm_eq⟩:=Equiv.Perm.SameCycle.exists_nat_pow_eq (f:=y') h
         exact ⟨(m : ℤ),by rw [zpow_natCast];exact Fin.succ_injective _ (by rw [← hpow m,hm_eq])⟩
     · intro hab
       have hstep : ∀ w:Fin d,¬ y.SameCycle u w→ y' w.succ=(y w).succ:=fun w hw => by
         have hne1:(y w).succ≠ u.succ:=fun h =>
           hw (SameCycle.symm ⟨1,by rw [zpow_one];exact Fin.succ_injective _ h⟩)
         have hne2:(y w).succ≠ 0:=Fin.succ_ne_zero _;simp only [y',t,Perm.mul_apply,_H,swap_apply_of_ne_of_ne hne1 hne2]
       have hpow : ∀ n : ℕ,(y' ^ n) a.succ=((y ^ n) a).succ:=by
         intro n;induction n with
         | zero => rfl
         | succ n ih =>
           rw [pow_succ',Perm.mul_apply,ih,hstep ((y ^ n) a) (fun h => ha (h.trans ⟨-(n : ℤ),by simp [zpow_neg]⟩))]
           rw [pow_succ',Perm.mul_apply]
       obtain ⟨m,hm_eq⟩:=(Equiv.Perm.SameCycle.exists_nat_pow_eq (f:=y) hab)
       exact ⟨(m : ℤ),by rw [zpow_natCast,hpow m,hm_eq]⟩
 have hz_sc_iff : ∀ a b:Fin d,z'.SameCycle a.succ b.succ↔z.SameCycle a b:=by
   intro a b
   by_cases ha:z.SameCycle u a
   · constructor
     · intro h;by_cases hb:z.SameCycle u b
       · exact ha.symm.trans hb
       · exfalso;exact (hz_out b hb).2 ((hz_in a ha).2.trans h)
     · intro hab;exact (hz_in a ha).2.symm.trans (hz_in b (ha.trans hab)).2
   · constructor
     · intro h;by_cases hb:z.SameCycle u b
       · exfalso;exact (hz_out a ha).2 ((hz_in b hb).2.trans h.symm)
       · have hstep : ∀ w:Fin d,¬ z.SameCycle u w→ z' w.succ=(z w).succ:=fun w hw => by
           have hne1:w.succ≠ u.succ:=fun h => hw (by rw [Fin.succ_injective _ h])
           have hne2:w.succ≠ 0:=Fin.succ_ne_zero _;simp only [z',t,Perm.mul_apply,swap_apply_of_ne_of_ne hne1 hne2,_H]
         have hpow : ∀ n : ℕ,(z' ^ n) a.succ=((z ^ n) a).succ:=by
           intro n;induction n with
           | zero => rfl
           | succ n ih =>
             rw [pow_succ',Perm.mul_apply,ih,hstep ((z ^ n) a) (fun h => ha (h.trans ⟨-(n : ℤ),by simp [zpow_neg]⟩))]
             rw [pow_succ',Perm.mul_apply]
         obtain ⟨m,hm_eq⟩:=(Equiv.Perm.SameCycle.exists_nat_pow_eq (f:=z') h)
         exact ⟨(m : ℤ),by rw [zpow_natCast];exact Fin.succ_injective _ (by rw [← hpow m,hm_eq])⟩
     · intro hab
       have hstep : ∀ w:Fin d,¬ z.SameCycle u w→ z' w.succ=(z w).succ:=fun w hw => by
         have hne1:w.succ≠ u.succ:=fun h => hw (by rw [Fin.succ_injective _ h])
         have hne2:w.succ≠ 0:=Fin.succ_ne_zero _;simp only [z',t,Perm.mul_apply,swap_apply_of_ne_of_ne hne1 hne2,_H]
       have hpow : ∀ n : ℕ,(z' ^ n) a.succ=((z ^ n) a).succ:=by
         intro n;induction n with
         | zero => rfl
         | succ n ih =>
           rw [pow_succ',Perm.mul_apply,ih,hstep ((z ^ n) a) (fun h => ha (h.trans ⟨-(n : ℤ),by simp [zpow_neg]⟩))]
           rw [pow_succ',Perm.mul_apply]
       obtain ⟨m,hm_eq⟩:=(Equiv.Perm.SameCycle.exists_nat_pow_eq (f:=z) hab)
       exact ⟨(m : ℤ),by rw [zpow_natCast,hpow m,hm_eq]⟩
 exact ⟨x',y',z',hxyz',htr',hfx_eq,hfy_eq,hfz_eq,hxpres.1,hxpres.2,
   hy_in,hy_out,hy_sc_iff,hz_in,hz_out,hz_sc_iff⟩

private lemma _b9 (t : ℕ) :
   ∀ {d f1 f2 s w0 v0 : ℕ} {B_rem C_rem:Multiset ℕ}
   (x y z:Perm (Fin d)) (u:Fin d),
   x * y * z=1→ Transitive x y z →
   fullCycleType x=f1::ₘf2::ₘMultiset.replicate s 1 →
   fullCycleType y=w0::ₘB_rem →
   fullCycleType z=v0::ₘC_rem →
   oL y u=w0→ oL z u=v0 →
   ∃ (x' y' z':Perm (Fin (d+t))) (emb:Fin d→ Fin (d+t)),
     x' * y' * z'=1∧Transitive x' y' z' ∧
     fullCycleType x'=f1::ₘf2::ₘMultiset.replicate (s+t) 1 ∧
     fullCycleType y'=(w0+t)::ₘB_rem ∧
     fullCycleType z'=(v0+t)::ₘC_rem ∧
     (∀ w:Fin d,oL x' (y' (emb w))=oL x (y w)) ∧
     (∀ a b:Fin d,x'.SameCycle (y' (emb a)) (y' (emb b))↔x.SameCycle (y a) (y b)) ∧
     (∀ w:Fin d,y.SameCycle u w→ oL y' (emb w)=oL y w+t) ∧
     (∀ w:Fin d,¬ y.SameCycle u w→ oL y' (emb w)=oL y w) ∧
     (∀ a b:Fin d,y'.SameCycle (emb a) (emb b)↔y.SameCycle a b) ∧
     (∀ w:Fin d,z.SameCycle u w→ oL z' (emb w)=oL z w+t) ∧
     (∀ w:Fin d,¬ z.SameCycle u w→ oL z' (emb w)=oL z w) ∧
     (∀ a b:Fin d,z'.SameCycle (emb a) (emb b)↔z.SameCycle a b):=by
 induction t with
 | zero =>
   intro d f1 f2 s w0 v0 B_rem C_rem x y z u hxyz htr hfx hfy hfz hyu hzu
   exact ⟨x,y,z,id,hxyz,htr,by simpa using hfx,by simpa using hfy,by simpa using hfz,
     fun _ => rfl,fun _ _ => Iff.rfl,fun _ _ => by simp,fun _ _ => rfl,
     fun _ _ => Iff.rfl,fun _ _ => by simp,fun _ _ => rfl,fun _ _ => Iff.rfl⟩
 | succ t ih =>
   intro d f1 f2 s w0 v0 B_rem C_rem x y z u hxyz htr hfx hfy hfz hyu hzu
   rcases ih x y z u hxyz htr hfx hfy hfz hyu hzu with
     ⟨x1,y1,z1,emb1,hxyz1,htr1,hfx1,hfy1,hfz1,hxo1,hxsc1,hyin1,hyout1,hysc1,hzin1,hzout1,hzsc1⟩
   rcases _bI x1 y1 z1 (emb1 u) hxyz1 htr1 hfx1 hfy1 hfz1
     (by rw [hyin1 u (SameCycle.refl _ _),hyu])
     (by rw [hzin1 u (SameCycle.refl _ _),hzu]) with
     ⟨x2,y2,z2,hxyz2,htr2,hfx2,hfy2,hfz2,hxo2,hxsc2,hyin2,hyout2,hysc2,hzin2,hzout2,hzsc2⟩
   refine ⟨x2,y2,z2,fun w => (emb1 w).succ,hxyz2,htr2,
     by simpa [Nat.add_assoc] using hfx2,by simpa [Nat.add_assoc] using hfy2,
     by simpa [Nat.add_assoc] using hfz2,
     fun w => (hxo2 (emb1 w)).trans (hxo1 w),
     fun a b => (hxsc2 (emb1 a) (emb1 b)).trans (hxsc1 a b),
     fun w hw => by rw [(hyin2 (emb1 w) ((hysc1 u w).mpr hw)).1,hyin1 w hw];omega,
     fun w hw => by rw [(hyout2 (emb1 w) (mt (hysc1 u w).mp hw)).1,hyout1 w hw],
     fun a b => (hysc2 (emb1 a) (emb1 b)).trans (hysc1 a b),
     fun w hw => by rw [(hzin2 (emb1 w) ((hzsc1 u w).mpr hw)).1,hzin1 w hw];omega,
     fun w hw => by rw [(hzout2 (emb1 w) (mt (hzsc1 u w).mp hw)).1,hzout1 w hw],
     fun a b => (hzsc2 (emb1 a) (emb1 b)).trans (hzsc1 a b)⟩

private lemma _cc (k : ℕ) (hk:2≤ k) :
   ∃ (x y z:Perm (Fin (2 * k))) (uE uO:Fin k→ Fin (2 * k)),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x=k::ₘk::ₘMultiset.replicate 0 1 ∧
     fullCycleType y=Multiset.replicate k 2 ∧
     fullCycleType z=Multiset.replicate k 2 ∧
     (∀ i:Fin k,oL y (uE i)=2∧oL y (uO i)=2 ∧
       y.SameCycle (uE ⟨(i.val+1) % k,Nat.mod_lt _ (by omega)⟩) (uO i)) ∧
     (∀ i:Fin k,oL z (uE i)=2∧oL z (uO i)=2∧z.SameCycle (uE i) (uO i)) ∧
     (∀ i:Fin k,oL x (y (uO i))=k∧oL x (y (uE i))=k ∧ ¬ x.SameCycle (y (uO i)) (y (uE i))) ∧
     (∀ i j:Fin k,i≠ j→ ¬ y.SameCycle (uE i) (uE j)) ∧
     (∀ i j:Fin k,i≠ j→ ¬ z.SameCycle (uE i) (uE j)) ∧
     (∀ i j:Fin k,x.SameCycle (y (uO i)) (y (uO j))∧x.SameCycle (y (uE i)) (y (uE j))):=by
 have hk0:0 < k:=by omega
 let stepK:Fin k→ Fin k:=fun i => ⟨(i.val+1) % k,Nat.mod_lt _ hk0⟩;let predK:Fin k→ Fin k:=fun i => ⟨(i.val+k - 1) % k,Nat.mod_lt _ hk0⟩
 have hsp : ∀ i:Fin k,stepK (predK i)=i:=fun i => by
   apply Fin.ext;dsimp [stepK,predK];rw [Nat.mod_add_mod]
   rw [show i.val+k - 1+1=i.val+k by omega,Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]
 have hps : ∀ i:Fin k,predK (stepK i)=i:=fun i => by
   apply Fin.ext;dsimp [stepK,predK]
   rw [show (i.val+1) % k+k - 1=(i.val+1) % k+(k - 1) by omega,Nat.mod_add_mod,
     show i.val+1+(k - 1)=i.val+k by omega,Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]
 let Yp:Perm (Fin k × Fin 2) :=
   { toFun:=fun p => (p.1,if p.2.val=0 then 1 else 0)
     invFun:=fun p => (p.1,if p.2.val=0 then 1 else 0)
     left_inv:=fun ⟨i,j⟩ => by fin_cases j <;> rfl
     right_inv:=fun ⟨i,j⟩ => by fin_cases j <;> rfl }
 let Zp:Perm (Fin k × Fin 2) :=
   { toFun:=fun p => if p.2.val=0 then (stepK p.1,1) else (predK p.1,0)
     invFun:=fun p => if p.2.val=0 then (stepK p.1,1) else (predK p.1,0)
     left_inv:=fun ⟨i,j⟩ => by fin_cases j <;> simp [hsp,hps]
     right_inv:=fun ⟨i,j⟩ => by fin_cases j <;> simp [hsp,hps] }
 let Xp:Perm (Fin k × Fin 2) :=
   { toFun:=fun p => if p.2.val=0 then (predK p.1,0) else (stepK p.1,1)
     invFun:=fun p => if p.2.val=0 then (stepK p.1,0) else (predK p.1,1)
     left_inv:=fun ⟨i,j⟩ => by fin_cases j <;> simp [hsp,hps]
     right_inv:=fun ⟨i,j⟩ => by fin_cases j <;> simp [hsp,hps] }
 have hXYZp:Xp * Yp * Zp=1:=by
   apply Equiv.ext;rintro ⟨i,j⟩;fin_cases j <;> simp [Xp,Yp,Zp,hsp,hps]
 have hYp_sc : ∀ p q:Fin k × Fin 2,Yp.SameCycle p q↔p.1=q.1:=by
   rintro ⟨i1,j1⟩ ⟨i2,j2⟩;constructor
   · rintro ⟨n,hn⟩
     have hf : ∀ (z : ℤ) (a:Fin k × Fin 2),((Yp ^ z) a).1=a.1:=fun z => by
       induction z using Int.induction_on with
       | zero => intro a;rfl
       | succ n ih =>
         intro a;rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply]
         have hs : ∀ b:Fin k × Fin 2,(Yp b).1=b.1:=fun ⟨_,_⟩ => rfl;rw [hs,ih]
       | pred n ih =>
         intro a;rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply]
         have hs : ∀ b:Fin k × Fin 2,(Yp⁻¹ b).1=b.1:=fun ⟨_,_⟩ => rfl;rw [hs,ih]
     exact (hf n (i1,j1)).symm.trans (congrArg Prod.fst hn)
   · intro h;dsimp only at h;subst h
     fin_cases j1 <;> fin_cases j2
     · exact SameCycle.refl _ _
     · exact ⟨1,rfl⟩
     · exact ⟨1,rfl⟩
     · exact SameCycle.refl _ _
 have hZp_sc : ∀ p q:Fin k × Fin 2,Zp.SameCycle p q ↔
     (if p.2.val=0 then p.1 else predK p.1)=(if q.2.val=0 then q.1 else predK q.1):=by
   rintro ⟨i1,j1⟩ ⟨i2,j2⟩
   have htag : ∀ a:Fin k × Fin 2,
       (if (Zp a).2.val=0 then (Zp a).1 else predK (Zp a).1) =
       (if a.2.val=0 then a.1 else predK a.1):=fun ⟨i,j⟩ => by fin_cases j <;> simp [Zp,hps]
   have htag_inv : ∀ a:Fin k × Fin 2,
       (if (Zp⁻¹ a).2.val=0 then (Zp⁻¹ a).1 else predK (Zp⁻¹ a).1) =
       (if a.2.val=0 then a.1 else predK a.1):=fun ⟨i,j⟩ => by fin_cases j <;> simp [Zp,hps]
   constructor
   · rintro ⟨n,hn⟩
     have hf : ∀ (z : ℤ) (a:Fin k × Fin 2),
         (if ((Zp ^ z) a).2.val=0 then ((Zp ^ z) a).1 else predK ((Zp ^ z) a).1) =
         (if a.2.val=0 then a.1 else predK a.1):=fun z => by
       induction z using Int.induction_on with
       | zero => intro a;rfl
       | succ n ih =>
         intro a;rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply,htag,ih]
       | pred n ih =>
         intro a;rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,htag_inv,ih]
     exact (hf n (i1,j1)).symm.trans (by rw [hn])
   · intro h;fin_cases j1 <;> fin_cases j2 <;> simp at h
     · subst h;exact SameCycle.refl _ _
     · exact ⟨1,by simp [Zp,h,hsp]⟩
     · exact ⟨1,by simp [Zp,h]⟩
     · have:i1=i2:=by rw [← hsp i1,← hsp i2,h]
       subst this;exact SameCycle.refl _ _
 have hXp_pow0 : ∀ (n : ℕ) (i:Fin k),(Xp ^ n) (i,(0:Fin 2))=(⟨(i.val+k * n - n) % k,Nat.mod_lt _ hk0⟩,0):=by
   intro n;induction n with
   | zero => intro i;simp [Nat.mod_eq_of_lt i.isLt]
   | succ n ih =>
     intro i;rw [pow_succ',Perm.mul_apply,ih i]
     show (predK ⟨(i.val+k * n - n) % k,_⟩,0)=_
     refine Prod.ext (Fin.ext ?_) rfl;dsimp [predK]
     have h1:(i.val+k * n - n) % k+k - 1=(i.val+k * n - n) % k+(k - 1):=by omega
     rw [h1,Nat.mod_add_mod];congr 1;have:n≤ k * n:=Nat.le_mul_of_pos_left n hk0;have:k * (n+1)=k * n+k:=Nat.mul_succ k n;omega
 have hXp_pow1 : ∀ (n : ℕ) (i:Fin k),(Xp ^ n) (i,(1:Fin 2))=(⟨(i.val+n) % k,Nat.mod_lt _ hk0⟩,1):=by
   intro n;induction n with
   | zero => intro i;simp [Nat.mod_eq_of_lt i.isLt]
   | succ n ih =>
     intro i;rw [pow_succ',Perm.mul_apply,ih i]
     show (stepK ⟨(i.val+n) % k,_⟩,1)=_
     refine Prod.ext (Fin.ext ?_) rfl;dsimp [stepK];rw [Nat.mod_add_mod];congr 1
 have hXp_sc : ∀ p q:Fin k × Fin 2,Xp.SameCycle p q↔p.2=q.2:=by
   rintro ⟨i1,j1⟩ ⟨i2,j2⟩;constructor
   · rintro ⟨n,hn⟩
     have hf : ∀ (z : ℤ) (a:Fin k × Fin 2),((Xp ^ z) a).2=a.2:=fun z => by
       induction z using Int.induction_on with
       | zero => intro a;rfl
       | succ n ih =>
         intro a;rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply]
         have hs : ∀ b:Fin k × Fin 2,(Xp b).2=b.2:=fun ⟨_,j⟩ => by fin_cases j <;> rfl
         rw [hs,ih]
       | pred n ih =>
         intro a;rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply]
         have hs : ∀ b:Fin k × Fin 2,(Xp⁻¹ b).2=b.2:=fun ⟨_,j⟩ => by fin_cases j <;> rfl
         rw [hs,ih]
     exact (hf n (i1,j1)).symm.trans (congrArg Prod.snd hn)
   · intro h;dsimp only at h;subst h;fin_cases j1
     · refine ⟨((i1.val+k - i2.val) % k : ℕ),?_⟩;change (Xp ^ (((i1.val+k - i2.val) % k : ℕ) : ℤ)) (i1,(0:Fin 2))=(i2,(0:Fin 2));rw [zpow_natCast,hXp_pow0];refine Prod.ext (Fin.ext ?_) rfl;dsimp only;set m:=(i1.val+k - i2.val) % k;have hmk:m < k:=Nat.mod_lt _ hk0;have hm_le:m≤ k * m:=Nat.le_mul_of_pos_left m hk0
       have h1:(i1.val+k * m - m) % k=(i1.val+(k - 1) * m) % k:=by
         congr 1;have:k * m=(k - 1) * m+m:=by rw [Nat.sub_mul,one_mul];omega
         omega
       have h2:i1.val+(k - 1) * m+m=i1.val+k * m:=by
         have:(k - 1) * m+m=k * m:=by rw [Nat.sub_mul,one_mul];omega
         omega
       have hmod:(i1.val+(k - 1) * m) % k=i2.val:=by
         have hsub:(i2.val+m) % k=i1.val % k:=by
           dsimp [m];rw [Nat.add_mod_mod,show i2.val+(i1.val+k - i2.val)=i1.val+k by omega,Nat.add_mod_right]
         have h3:(i2.val+m) % k=i1.val:=by rwa [Nat.mod_eq_of_lt i1.isLt] at hsub
         have h4:((i1.val+(k - 1) * m)+m) % k=(i2.val+m) % k:=by
           rw [h2,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i1.isLt,h3]
         have h5:(i1.val+(k - 1) * m) % k=i2.val % k:=by
           have:=congrArg (fun t => (t+(k - m)) % k) h4;simp only [Nat.mod_add_mod] at this
           rw [show i1.val+(k - 1) * m+m+(k - m)=i1.val+(k - 1) * m+k by omega,
             show i2.val+m+(k - m)=i2.val+k by omega,Nat.add_mod_right,Nat.add_mod_right] at this
           exact this
         rwa [Nat.mod_eq_of_lt i2.isLt] at h5
       rw [h1,hmod]
     · refine ⟨((i2.val+k - i1.val) % k : ℕ),?_⟩;change (Xp ^ (((i2.val+k - i1.val) % k : ℕ) : ℤ)) (i1,(1:Fin 2))=(i2,(1:Fin 2));rw [zpow_natCast,hXp_pow1];refine Prod.ext (Fin.ext ?_) rfl;dsimp only
       rw [Nat.add_mod_mod,show i1.val+(i2.val+k - i1.val)=i2.val+k by omega,
         Nat.add_mod_right,Nat.mod_eq_of_lt i2.isLt]

 let φ : Fin k × Fin 2 ≃ Fin (2 * k):=finProdFinEquiv.trans (finCongr (Nat.mul_comm k 2))
 let Φ : Perm (Fin k × Fin 2) ≃* Perm (Fin (2 * k)) :=
   { toEquiv:=Equiv.permCongr φ
     map_mul':=fun a b => by ext w;simp [Equiv.permCongr_apply] }
 have hΦ_app : ∀ (P:Perm (Fin k × Fin 2)) (a:Fin k × Fin 2),(Φ P) (φ a) = φ (P a):=fun P a => by
   change (Equiv.permCongr φ P) (φ a) = φ (P a);simp [Equiv.permCongr_apply]
 let x := Φ Xp;let y := Φ Yp;let z := Φ Zp
 have hxyz:x * y * z=1:=by
   change Φ Xp * Φ Yp * Φ Zp=1;rw [← map_mul,← map_mul,hXYZp,map_one]
 have htr:Transitive x y z:=by
   rw [_aF hxyz];let H:=Subgroup.closure ({x,y}:Set (Perm (Fin (2 * k))))
   have hxH:x ∈ H:=subset_closure (by simp)
   have hyH:y ∈ H:=subset_closure (by simp)
   have h0 : ∀ p:Fin k × Fin 2,∃ g ∈ H,g (φ (⟨0,hk0⟩,0)) = φ p:=by
     rintro ⟨i,j⟩
     have hsc0:Xp.SameCycle (⟨0,hk0⟩,(0:Fin 2)) (i,0):=(hXp_sc _ _).mpr rfl;rcases hsc0 with ⟨n,hn⟩
     have hto0 : ∃ g ∈ H,g (φ (⟨0,hk0⟩,0)) = φ (i,0) :=
       ⟨x ^ n,zpow_mem H hxH n,by
         rw [show x ^ n = Φ (Xp ^ n) from (map_zpow Φ Xp n).symm,hΦ_app,hn]⟩
     fin_cases j
     · exact hto0
     · rcases hto0 with ⟨g,hg,hgi⟩
       exact ⟨y * g,H.mul_mem hyH hg,by
         rw [Perm.mul_apply,hgi];exact (hΦ_app Yp (i,0)).trans (by simp [Yp])⟩
   intro a b;rcases h0 (φ.symm a) with ⟨ga,hga,hgea⟩;rcases h0 (φ.symm b) with ⟨gb,hgb,hgeb⟩;rw [Equiv.apply_symm_apply] at hgea hgeb
   exact ⟨gb * ga⁻¹,H.mul_mem hgb (H.inv_mem hga),by rw [Perm.mul_apply,← hgea,_V,hgeb]⟩
 have hsc_congr : ∀ (P:Perm (Fin k × Fin 2)) (a b:Fin k × Fin 2),
     (Φ P).SameCycle (φ a) (φ b)↔P.SameCycle a b:=fun P a b => by
   constructor
   · rintro ⟨n,hn⟩;refine ⟨n,?_⟩
     rw [← map_zpow Φ P n,hΦ_app] at hn;exact φ.injective hn
   · rintro ⟨n,hn⟩;refine ⟨n,?_⟩
     rw [← map_zpow Φ P n,hΦ_app,hn]
 have hoL_congr : ∀ (P:Perm (Fin k × Fin 2)) (a:Fin k × Fin 2),
     oL (Φ P) (φ a)=(Finset.univ.filter (fun b:Fin k × Fin 2 => P.SameCycle a b)).card:=fun P a => by
   simp only [oL];refine card_bij (fun w _ => φ.symm w) ?_ ?_ ?_
   · intro w hw;rw [_q] at hw;rw [mem_filter]
     exact ⟨mem_univ _,(hsc_congr P a (φ.symm w)).mp (by simpa using hw)⟩
   · intro w1 _ w2 _ h;exact φ.symm.injective h
   · intro b hb;rw [mem_filter] at hb
     exact ⟨φ b,by rw [_q];exact (hsc_congr P a b).mpr hb.2,Equiv.symm_apply_apply φ b⟩
 have hoL_y : ∀ a:Fin k × Fin 2,oL y (φ a)=2:=fun ⟨i,j⟩ => by
   rw [hoL_congr Yp (i,j)]
   have hset:Finset.univ.filter (fun b:Fin k × Fin 2 => Yp.SameCycle (i,j) b)={(i,0),(i,1)}:=by
     ext ⟨i',j'⟩;simp only [mem_filter,mem_univ,true_and,hYp_sc,
       Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
     fin_cases j'
     · change i=i'↔(i'=i∧(0:Fin 2)=0∨i'=i∧(0:Fin 2)=1);simp [eq_comm]
     · change i=i'↔(i'=i∧(1:Fin 2)=0∨i'=i∧(1:Fin 2)=1);simp [eq_comm]
   rw [hset,Finset.card_pair (fun h => by have:=congrArg Prod.snd h;simp at this)]
 have hoL_z : ∀ a:Fin k × Fin 2,oL z (φ a)=2:=fun ⟨i,j⟩ => by
   rw [hoL_congr Zp (i,j)];set i0:Fin k:=if j.val=0 then i else predK i
   have hset:Finset.univ.filter (fun b:Fin k × Fin 2 => Zp.SameCycle (i,j) b)={(i0,0),(stepK i0,1)}:=by
     ext ⟨i',j'⟩;simp only [mem_filter,mem_univ,true_and,hZp_sc,
       Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
     fin_cases j'
     · change i0=i'↔(i'=i0∧(0:Fin 2)=0∨i'=stepK i0∧(0:Fin 2)=1);simp [eq_comm]
     · change i0=predK i'↔(i'=i0∧(1:Fin 2)=0∨i'=stepK i0∧(1:Fin 2)=1)
       simp only [show ((1:Fin 2)=0)↔False by decide,
         and_false,false_or,and_true]
       exact ⟨fun h => by rw [h,hsp],fun h => by rw [h,hps]⟩
   rw [hset,Finset.card_pair (fun h => by have:=congrArg Prod.snd h;simp at this)]
 have hoL_x : ∀ a:Fin k × Fin 2,oL x (φ a)=k:=fun ⟨i,j⟩ => by
   rw [hoL_congr Xp (i,j)]
   have hset:Finset.univ.filter (fun b:Fin k × Fin 2 => Xp.SameCycle (i,j) b) =
       Finset.univ.image (fun i':Fin k => (i',j)):=by
     ext ⟨i',j'⟩;simp [hXp_sc,eq_comm]
   rw [hset,Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h),Finset.card_fin]

 have hfy:fullCycleType y=Multiset.replicate k 2:=by
   have hall : ∀ a:Fin (2 * k),oL y a=2:=fun a => by rw [← φ.apply_symm_apply a];exact hoL_y _
   have hmem : ∀ m ∈ fullCycleType y,m=2:=fun m hm => by
     rcases _i hm with ⟨a,ha⟩;rw [← ha,hall a]
   have hsum:=_a7 y;have hrep:=eq_replicate.mpr ⟨rfl,hmem⟩;rw [hrep,sum_replicate,smul_eq_mul] at hsum;rw [hrep];congr 1;omega
 have hfz:fullCycleType z=Multiset.replicate k 2:=by
   have hall : ∀ a:Fin (2 * k),oL z a=2:=fun a => by rw [← φ.apply_symm_apply a];exact hoL_z _
   have hmem : ∀ m ∈ fullCycleType z,m=2:=fun m hm => by
     rcases _i hm with ⟨a,ha⟩;rw [← ha,hall a]
   have hsum:=_a7 z;have hrep:=eq_replicate.mpr ⟨rfl,hmem⟩;rw [hrep,sum_replicate,smul_eq_mul] at hsum;rw [hrep];congr 1;omega
 have hfx:fullCycleType x=k::ₘk::ₘMultiset.replicate 0 1:=by
   have hall : ∀ a:Fin (2 * k),oL x a=k:=fun a => by rw [← φ.apply_symm_apply a];exact hoL_x _
   have hmem : ∀ m ∈ fullCycleType x,m=k:=fun m hm => by
     rcases _i hm with ⟨a,ha⟩;rw [← ha,hall a]
   have hsum:=_a7 x;have hrep:=eq_replicate.mpr ⟨rfl,hmem⟩;rw [hrep,sum_replicate,smul_eq_mul] at hsum
   have hc:(fullCycleType x).card=2:=by nlinarith only [hsum,hk]
   rw [hrep,hc];simp
 refine ⟨x,y,z,fun i => φ (i,0),fun i => φ (stepK i,1),hxyz,htr,hfx,hfy,hfz,?_,?_,?_,?_,?_,?_⟩
 · intro i;exact ⟨hoL_y _,hoL_y _,(hsc_congr Yp _ _).mpr ((hYp_sc _ _).mpr rfl)⟩
 · intro i;exact ⟨hoL_z _,hoL_z _,(hsc_congr Zp _ _).mpr ((hZp_sc _ _).mpr (by simp [hps]))⟩
 · intro i
   have hy1:y (φ (stepK i,1)) = φ (stepK i,0):=(hΦ_app Yp (stepK i,1)).trans (by simp [Yp])
   have hy2:y (φ (i,0)) = φ (i,1):=(hΦ_app Yp (i,0)).trans (by simp [Yp])
   rw [hy1,hy2]
   exact ⟨hoL_x _,hoL_x _,fun h => by have:=(hXp_sc _ _).mp ((hsc_congr Xp _ _).mp h);simp at this⟩
 · intro i j hij h;exact hij ((hYp_sc _ _).mp ((hsc_congr Yp _ _).mp h))
 · intro i j hij h;have:=(hZp_sc _ _).mp ((hsc_congr Zp _ _).mp h);simp at this;exact hij this
 · intro i j
   have hyO : ∀ r:Fin k,y (φ (stepK r,1)) = φ (stepK r,0):=fun r => (hΦ_app Yp (stepK r,1)).trans (by simp [Yp])
   have hyE : ∀ r:Fin k,y (φ (r,0)) = φ (r,1):=fun r => (hΦ_app Yp (r,0)).trans (by simp [Yp])
   rw [hyO i,hyO j,hyE i,hyE j];exact ⟨(hsc_congr Xp _ _).mpr ((hXp_sc _ _).mpr rfl),(hsc_congr Xp _ _).mpr ((hXp_sc _ _).mpr rfl)⟩

private lemma _bX (k : ℕ) (hk:2≤ k) (eE eO:Fin k→ ℕ)
   (heE : ∀ i,1≤ eE i) (heO : ∀ i,1≤ eO i) :
   let D := ∑ i:Fin k,(eE i+eO i)
   let predK:Fin k→ Fin k:=fun i => ⟨(i.val+k - 1) % k,Nat.mod_lt _ (by omega)⟩
   let _stepK:Fin k→ Fin k:=fun i => ⟨(i.val+1) % k,Nat.mod_lt _ (by omega)⟩
   ∃ (x y z:Perm (Fin D)) (uE uO:Fin k→ Fin D),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x=k::ₘk::ₘMultiset.replicate (D - 2 * k) 1 ∧
     fullCycleType y=ofList (ofFn fun i:Fin k => eE i+eO (predK i)) ∧
     fullCycleType z=ofList (ofFn fun i:Fin k => eE i+eO i) ∧
     (∀ i:Fin k,oL y (uE i)=eE i+eO (predK i) ∧
       oL y (uO (predK i))=eE i+eO (predK i)∧y.SameCycle (uE i) (uO (predK i))) ∧
     (∀ i:Fin k,oL z (uE i)=eE i+eO i∧oL z (uO i)=eE i+eO i∧z.SameCycle (uE i) (uO i)) ∧
     (∀ i:Fin k,oL x (y (uO i))=k∧oL x (y (uE i))=k ∧ ¬ x.SameCycle (y (uO i)) (y (uE i))) ∧
     (∀ i j:Fin k,i≠ j→ ¬ y.SameCycle (uE i) (uE j)) ∧
     (∀ i j:Fin k,i≠ j→ ¬ z.SameCycle (uE i) (uE j)) ∧
     (∀ i j:Fin k,x.SameCycle (y (uO i)) (y (uO j))∧x.SameCycle (y (uE i)) (y (uE j))):=by
 intro D predK stepK
 have hk0:0 < k:=by omega
 have hsp : ∀ i:Fin k,stepK (predK i)=i:=fun i => by
   apply Fin.ext;dsimp [stepK,predK];rw [Nat.mod_add_mod]
   rw [show i.val+k - 1+1=i.val+k by omega,Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]
 have hps : ∀ i:Fin k,predK (stepK i)=i:=fun i => by
   apply Fin.ext;dsimp [stepK,predK]
   rw [show (i.val+1) % k+k - 1=(i.val+1) % k+(k - 1) by omega,Nat.mod_add_mod,
     show i.val+1+(k - 1)=i.val+k by omega,Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]

 let a:Fin k→ ℕ := fun i => eE i - 1;let b:Fin k→ ℕ := fun i => eO i - 1;let eE_n : ℕ → Fin k→ ℕ := fun n i => if i.val < n then eE i else 1;let eO_n : ℕ → Fin k→ ℕ := fun n i => if i.val < n then eO i else 1
 have hstep_ind : ∀ n : ℕ,n≤ k →
     let Dn := ∑ i:Fin k,(eE_n n i+eO_n n i)
     ∃ (x y z:Perm (Fin Dn)) (uE uO:Fin k→ Fin Dn),
       x * y * z=1∧Transitive x y z ∧
       fullCycleType x=k::ₘk::ₘMultiset.replicate (Dn - 2 * k) 1 ∧
       fullCycleType y=ofList (ofFn fun i:Fin k => eE_n n i+eO_n n (predK i)) ∧
       fullCycleType z=ofList (ofFn fun i:Fin k => eE_n n i+eO_n n i) ∧
       (∀ i:Fin k,oL y (uE i)=eE_n n i+eO_n n (predK i) ∧
         oL y (uO (predK i))=eE_n n i+eO_n n (predK i)∧y.SameCycle (uE i) (uO (predK i))) ∧
       (∀ i:Fin k,oL z (uE i)=eE_n n i+eO_n n i∧oL z (uO i)=eE_n n i+eO_n n i∧z.SameCycle (uE i) (uO i)) ∧
       (∀ i:Fin k,oL x (y (uO i))=k∧oL x (y (uE i))=k ∧ ¬ x.SameCycle (y (uO i)) (y (uE i))) ∧
       (∀ i j:Fin k,i≠ j→ ¬ y.SameCycle (uE i) (uE j)) ∧
       (∀ i j:Fin k,i≠ j→ ¬ z.SameCycle (uE i) (uE j)) ∧
       (∀ i j:Fin k,x.SameCycle (y (uO i)) (y (uO j))∧x.SameCycle (y (uE i)) (y (uE j))):=by
   intro n
   induction n with
   | zero =>
     intro _
     have hD0:(∑ i:Fin k,(eE_n 0 i+eO_n 0 i))=2 * k:=by
       simp [eE_n,eO_n,mul_comm]
     have hY0:ofList (ofFn fun i:Fin k => eE_n 0 i+eO_n 0 (predK i))=Multiset.replicate k 2:=by
       have h1:(ofFn fun i:Fin k => eE_n 0 i+eO_n 0 (predK i))=List.replicate k 2:=by
         apply ext_getElem;simp;intro i hi _;simp [eE_n,eO_n]
       rw [h1];rfl
     have hZ0:ofList (ofFn fun i:Fin k => eE_n 0 i+eO_n 0 i)=Multiset.replicate k 2:=by
       have h1:(ofFn fun i:Fin k => eE_n 0 i+eO_n 0 i)=List.replicate k 2:=by
         apply ext_getElem;simp;intro i hi _;simp [eE_n,eO_n]
       rw [h1];rfl
     dsimp only;rw [hD0,hY0,hZ0,Nat.sub_self];rcases _cc k hk with ⟨x,y,z,uE,uO,hxyz,htr,hfx,hfy,hfz,hy1,hz1,hx1,hyd,hzd,hxsc⟩;refine ⟨x,y,z,uE,uO,hxyz,htr,hfx,hfy,hfz,?_,hz1,hx1,hyd,hzd,hxsc⟩;intro i;have h1:=hy1 (predK i)
     have hsp':(⟨((predK i).val+1) % k,Nat.mod_lt _ (by omega)⟩:Fin k)=i:=hsp i
     rw [hsp'] at h1;exact ⟨(hy1 i).1,h1.2.1,h1.2.2⟩
   | succ n ih =>
     intro hnk
     rcases ih (by omega) with ⟨x0,y0,z0,uE0,uO0,hxyz0,htr0,hfx0,hfy0,hfz0,hy0,hz0,hx0,hyd0,hzd0,hxsc0⟩
     let i0:Fin k:=⟨n,by omega⟩
     let j0:Fin k:=stepK i0

     have hofFn_erase : ∀ (f g:Fin k→ ℕ) (idx:Fin k),(∀ r,r≠ idx→ f r=g r) →
         ∃ R:Multiset ℕ,
           ofList (ofFn f)=f idx::ₘR ∧
           ofList (ofFn g)=g idx::ₘR:=by
       intro f g idx hother
       have hcoe : ∀ h:Fin k→ ℕ,ofList (ofFn h)=(Finset.univ:Finset (Fin k)).val.map h:=by
         intro h;rw [List.ofFn_eq_map];rfl
       rw [hcoe f,hcoe g]
       have huniv:(Finset.univ:Finset (Fin k)).val=idx::ₘ(Finset.univ.erase idx).val:=by
         exact (cons_erase (mem_univ idx)).symm
       refine ⟨(Finset.univ.erase idx).val.map f,?_,?_⟩
       · rw [huniv,map_cons]
       · rw [huniv,map_cons];congr 1;exact Multiset.map_congr rfl (fun r hr => (hother r (mem_erase.mp (show r ∈ Finset.univ.erase idx from hr)).1).symm)

     set tE:=eE i0 - 1;let eE_mid:Fin k→ ℕ := fun i => if i.val < n+1 then eE i else 1
     have hY_mid_eq : ∀ r:Fin k,r≠ i0 →
         eE_n n r+eO_n n (predK r)=eE_mid r+eO_n n (predK r):=fun r hr => by
       have hne:r.val≠ n:=fun h => hr (Fin.ext h)
       congr 1;dsimp only [eE_n,eE_mid]
       by_cases hlt:r.val < n
       · rw [if_pos hlt,if_pos (by omega)]
       · rw [if_neg hlt,if_neg (by omega)]
     have hZ_mid_eq : ∀ r:Fin k,r≠ i0 →
         eE_n n r+eO_n n r=eE_mid r+eO_n n r:=fun r hr => by
       have hne:r.val≠ n:=fun h => hr (Fin.ext h)
       congr 1;dsimp only [eE_n,eE_mid]
       by_cases hlt:r.val < n
       · rw [if_pos hlt,if_pos (by omega)]
       · rw [if_neg hlt,if_neg (by omega)]
     rcases hofFn_erase _ _ i0 hY_mid_eq with ⟨RY1,hY0_sp,hY1_sp⟩;rcases hofFn_erase _ _ i0 hZ_mid_eq with ⟨RZ1,hZ0_sp,hZ1_sp⟩
     have hi0_eE0:eE_n n i0=1:=by simp [eE_n,i0]
     have hi0_eEm:eE_mid i0=eE i0:=by simp [eE_mid,i0]
     have hY1_val:eE_n n i0+eO_n n (predK i0)+tE=eE_mid i0+eO_n n (predK i0):=by
       rw [hi0_eE0,hi0_eEm];have:=heE i0;omega
     have hZ1_val:eE_n n i0+eO_n n i0+tE=eE_mid i0+eO_n n i0:=by
       rw [hi0_eE0,hi0_eEm];have:=heE i0;omega
     rcases _b9 tE x0 y0 z0 (uE0 i0) hxyz0 htr0 hfx0
       (hfy0.trans hY0_sp) (hfz0.trans hZ0_sp) (hy0 i0).1 (hz0 i0).1 with
       ⟨x1,y1,z1,emb1,hxyz1,htr1,hfx1,hfy1,hfz1,hxo1,hxsc1,hyin1,hyout1,hysc1,hzin1,hzout1,hzsc1⟩
     rw [hY1_val,← hY1_sp] at hfy1;rw [hZ1_val,← hZ1_sp] at hfz1

     set tO:=eO i0 - 1
     have hY_fin_eq : ∀ r:Fin k,r≠ j0 →
         eE_mid r+eO_n n (predK r)=eE_n (n+1) r+eO_n (n+1) (predK r):=fun r hr => by
       have hpr_ne:predK r≠ i0:=fun h => hr (by rw [← hsp r,h])
       have hne:(predK r).val≠ n:=fun h => hpr_ne (Fin.ext h);dsimp only [eE_mid,eE_n,eO_n];congr 1
       by_cases hlt:(predK r).val < n
       · rw [if_pos hlt,if_pos (by omega)]
       · rw [if_neg hlt,if_neg (by omega)]
     have hZ_fin_eq : ∀ r:Fin k,r≠ i0 →
         eE_mid r+eO_n n r=eE_n (n+1) r+eO_n (n+1) r:=fun r hr => by
       have hne:r.val≠ n:=fun h => hr (Fin.ext h);dsimp only [eE_mid,eE_n,eO_n];congr 1
       by_cases hlt:r.val < n
       · rw [if_pos hlt,if_pos (by omega)]
       · rw [if_neg hlt,if_neg (by omega)]
     rcases hofFn_erase _ _ j0 hY_fin_eq with ⟨RY2,hY1_sp2,hY2_sp⟩;rcases hofFn_erase _ _ i0 hZ_fin_eq with ⟨RZ2,hZ1_sp2,hZ2_sp⟩
     have hi0_eO0:eO_n n i0=1:=by simp [eO_n,i0]
     have hi0_eOf:eO_n (n+1) i0=eO i0:=by simp [eO_n,i0]
     have hpr_j0:predK j0=i0:=hps i0
     have hY2_val:eE_mid j0+eO_n n (predK j0)+tO=eE_n (n+1) j0+eO_n (n+1) (predK j0):=by
       rw [hpr_j0,hi0_eO0,hi0_eOf];have:=heO i0;simp only [eE_mid,eE_n];omega
     have hZ2_val:eE_mid i0+eO_n n i0+tO=eE_n (n+1) i0+eO_n (n+1) i0:=by
       rw [hi0_eO0,hi0_eOf];have:=heO i0;simp only [eE_mid,eE_n];omega
     have hj0_ne_i0:j0≠ i0:=fun h => by
       have:=congrArg Fin.val h;dsimp [j0,stepK,i0] at this
       by_cases hlt:n+1 < k
       · rw [Nat.mod_eq_of_lt hlt] at this;omega
       · have h1:n+1=k:=by omega
         rw [h1,Nat.mod_self] at this;omega
     have hy1_uO:oL y1 (emb1 (uO0 i0))=eE_mid j0+eO_n n (predK j0):=by
       have hnot_sc : ¬ y0.SameCycle (uE0 i0) (uO0 i0):=fun h =>
         hyd0 i0 j0 hj0_ne_i0.symm (h.trans (by rw [← hpr_j0];exact (hy0 j0).2.2.symm))
       rw [hyout1 (uO0 i0) hnot_sc];have h1:=(hy0 j0).2.1;rw [hpr_j0] at h1;rw [h1,← hpr_j0,hY_mid_eq j0 hj0_ne_i0]
     have hz1_uO:oL z1 (emb1 (uO0 i0))=eE_mid i0+eO_n n i0:=by
       rw [hzin1 (uO0 i0) (hz0 i0).2.2,(hz0 i0).2.1,hZ1_val]
     rcases _b9 tO x1 y1 z1 (emb1 (uO0 i0)) hxyz1 htr1 hfx1
       (hfy1.trans hY1_sp2) (hfz1.trans hZ1_sp2) hy1_uO hz1_uO with
       ⟨x2,y2,z2,emb2,hxyz2,htr2,hfx2,hfy2,hfz2,hxo2,hxsc2,hyin2,hyout2,hysc2,hzin2,hzout2,hzsc2⟩
     rw [hY2_val,← hY2_sp] at hfy2;rw [hZ2_val,← hZ2_sp] at hfz2

     have hD_step:(∑ i:Fin k,(eE_n n i+eO_n n i))+tE+tO =
         ∑ i:Fin k,(eE_n (n+1) i+eO_n (n+1) i):=by
       have h1:(∑ i:Fin k,(eE_n (n+1) i+eO_n (n+1) i)) =
           (eE_n (n+1) i0+eO_n (n+1) i0) + ∑ i ∈ Finset.univ.erase i0,(eE_n (n+1) i+eO_n (n+1) i) :=
         (add_sum_erase _ _ (mem_univ i0)).symm
       have h2:(∑ i:Fin k,(eE_n n i+eO_n n i)) =
           (eE_n n i0+eO_n n i0) + ∑ i ∈ Finset.univ.erase i0,(eE_n n i+eO_n n i) :=
         (add_sum_erase _ _ (mem_univ i0)).symm
       have h3 : ∑ i ∈ Finset.univ.erase i0,(eE_n (n+1) i+eO_n (n+1) i) =
           ∑ i ∈ Finset.univ.erase i0,(eE_n n i+eO_n n i):=by
         apply sum_congr rfl;intro i hi;have hne:i.val≠ n:=fun h => (mem_erase.mp hi).1 (Fin.ext h)
         by_cases hlt:i.val < n
         · simp [eE_n,eO_n,hlt,Nat.lt_succ_of_lt hlt]
         · have hnot : ¬ (i.val < n+1):=by omega
           simp [eE_n,eO_n,hlt,hnot]
       have h4:eE_n (n+1) i0=eE i0:=by simp [eE_n,i0]
       rw [h1,h2,h3,h4,hi0_eE0,hi0_eO0,hi0_eOf];have:=heE i0;have:=heO i0;omega
     have hDn_ge:2 * k≤ ∑ i:Fin k,(eE_n n i+eO_n n i):=by
       have h1 : ∑ i:Fin k,2≤ ∑ i:Fin k,(eE_n n i+eO_n n i):=by
         apply Finset.sum_le_sum;intro i _
         have:=heE i;have:=heO i;dsimp [eE_n,eO_n];split_ifs <;> omega
       simpa [mul_comm] using h1
     have hrep_eq:(∑ i:Fin k,(eE_n n i+eO_n n i)) - 2 * k+tE+tO =
         (∑ i:Fin k,(eE_n (n+1) i+eO_n (n+1) i)) - 2 * k:=by omega
     rw [hrep_eq] at hfx2;let emb:=fun w => emb2 (emb1 w)

     have hy2_all : ∀ i:Fin k,oL y2 (emb (uE0 i))=eE_n (n+1) i+eO_n (n+1) (predK i) ∧
         oL y2 (emb (uO0 (predK i)))=eE_n (n+1) i+eO_n (n+1) (predK i) ∧
         y2.SameCycle (emb (uE0 i)) (emb (uO0 (predK i))):=by
       intro i
       have hsc12:y2.SameCycle (emb (uE0 i)) (emb (uO0 (predK i))) :=
         (hysc2 _ _).mpr ((hysc1 _ _).mpr (hy0 i).2.2)
       have hoL_E:oL y2 (emb (uE0 i))=eE_n (n+1) i+eO_n (n+1) (predK i):=by
         have hoL1:oL y1 (emb1 (uE0 i))=eE_mid i+eO_n n (predK i):=by
           by_cases hi:i=i0
           · subst hi;rw [hyin1 _ (SameCycle.refl _ _),(hy0 i0).1,hY1_val]
           · rw [hyout1 _ (hyd0 i0 i (Ne.symm hi)),(hy0 i).1,hY_mid_eq i hi]
         by_cases hj:i=j0
         · subst hj
           have hsc_u:y1.SameCycle (emb1 (uO0 i0)) (emb1 (uE0 j0)) :=
             (hysc1 _ _).mpr (by rw [← hpr_j0];exact (hy0 j0).2.2.symm)
           rw [hyin2 _ hsc_u,hoL1,hY2_val]
         · have hnot_u : ¬ y1.SameCycle (emb1 (uO0 i0)) (emb1 (uE0 i)):=fun h => by
             have h0:=(hysc1 _ _).mp h
             have h1':y0.SameCycle (uE0 j0) (uO0 i0):=by rw [← hpr_j0];exact (hy0 j0).2.2
             exact hyd0 j0 i (Ne.symm hj) (h1'.trans h0)
           rw [hyout2 _ hnot_u,hoL1,hY_fin_eq i hj]
       exact ⟨hoL_E,by rw [← _l hsc12,hoL_E],hsc12⟩
     have hz2_all : ∀ i:Fin k,oL z2 (emb (uE0 i))=eE_n (n+1) i+eO_n (n+1) i ∧
         oL z2 (emb (uO0 i))=eE_n (n+1) i+eO_n (n+1) i ∧
         z2.SameCycle (emb (uE0 i)) (emb (uO0 i)):=by
       intro i
       have hsc12:z2.SameCycle (emb (uE0 i)) (emb (uO0 i)) :=
         (hzsc2 _ _).mpr ((hzsc1 _ _).mpr (hz0 i).2.2)
       have hoL_E:oL z2 (emb (uE0 i))=eE_n (n+1) i+eO_n (n+1) i:=by
         by_cases hi:i=i0
         · subst hi;rw [hzin2 _ ((hzsc1 _ _).mpr (hz0 i0).2.2.symm),hzin1 _ (SameCycle.refl _ _),(hz0 i0).1,hZ1_val,hZ2_val]
         · have hnot1 : ¬ z0.SameCycle (uE0 i0) (uE0 i):=hzd0 i0 i (Ne.symm hi)
           have hnot2 : ¬ z1.SameCycle (emb1 (uO0 i0)) (emb1 (uE0 i)):=fun h =>
             hnot1 ((hz0 i0).2.2.trans ((hzsc1 _ _).mp h))
           rw [hzout2 _ hnot2,hzout1 _ hnot1,(hz0 i).1,hZ_mid_eq i hi,hZ_fin_eq i hi]
       exact ⟨hoL_E,by rw [← _l hsc12,hoL_E],hsc12⟩

     have hcast : ∀ {D1 D2 : ℕ} (hD:D1=D2) (x y z:Perm (Fin D1)) (uE uO:Fin k→ Fin D1),
         x * y * z=1→ Transitive x y z →
         fullCycleType x=k::ₘk::ₘMultiset.replicate (D2 - 2 * k) 1 →
         fullCycleType y=ofList (ofFn fun i:Fin k => eE_n (n+1) i+eO_n (n+1) (predK i)) →
         fullCycleType z=ofList (ofFn fun i:Fin k => eE_n (n+1) i+eO_n (n+1) i) →
         (∀ i:Fin k,oL y (uE i)=eE_n (n+1) i+eO_n (n+1) (predK i) ∧
           oL y (uO (predK i))=eE_n (n+1) i+eO_n (n+1) (predK i)∧y.SameCycle (uE i) (uO (predK i))) →
         (∀ i:Fin k,oL z (uE i)=eE_n (n+1) i+eO_n (n+1) i ∧
           oL z (uO i)=eE_n (n+1) i+eO_n (n+1) i∧z.SameCycle (uE i) (uO i)) →
         (∀ i:Fin k,oL x (y (uO i))=k∧oL x (y (uE i))=k ∧ ¬ x.SameCycle (y (uO i)) (y (uE i))) →
         (∀ i j:Fin k,i≠ j→ ¬ y.SameCycle (uE i) (uE j)) →
         (∀ i j:Fin k,i≠ j→ ¬ z.SameCycle (uE i) (uE j)) →
         (∀ i j:Fin k,x.SameCycle (y (uO i)) (y (uO j))∧x.SameCycle (y (uE i)) (y (uE j))) →
         ∃ (x' y' z':Perm (Fin D2)) (uE' uO':Fin k→ Fin D2),
           x' * y' * z'=1∧Transitive x' y' z' ∧
           fullCycleType x'=k::ₘk::ₘMultiset.replicate (D2 - 2 * k) 1 ∧
           fullCycleType y'=ofList (ofFn fun i:Fin k => eE_n (n+1) i+eO_n (n+1) (predK i)) ∧
           fullCycleType z'=ofList (ofFn fun i:Fin k => eE_n (n+1) i+eO_n (n+1) i) ∧
           (∀ i:Fin k,oL y' (uE' i)=eE_n (n+1) i+eO_n (n+1) (predK i) ∧
             oL y' (uO' (predK i))=eE_n (n+1) i+eO_n (n+1) (predK i)∧y'.SameCycle (uE' i) (uO' (predK i))) ∧
           (∀ i:Fin k,oL z' (uE' i)=eE_n (n+1) i+eO_n (n+1) i ∧
             oL z' (uO' i)=eE_n (n+1) i+eO_n (n+1) i∧z'.SameCycle (uE' i) (uO' i)) ∧
           (∀ i:Fin k,oL x' (y' (uO' i))=k∧oL x' (y' (uE' i))=k ∧ ¬ x'.SameCycle (y' (uO' i)) (y' (uE' i))) ∧
           (∀ i j:Fin k,i≠ j→ ¬ y'.SameCycle (uE' i) (uE' j)) ∧
           (∀ i j:Fin k,i≠ j→ ¬ z'.SameCycle (uE' i) (uE' j)) ∧
           (∀ i j:Fin k,x'.SameCycle (y' (uO' i)) (y' (uO' j))∧x'.SameCycle (y' (uE' i)) (y' (uE' j))):=by
       intro D1 D2 hD;subst hD;intro x y z uE uO h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11;exact ⟨x,y,z,uE,uO,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩
     exact hcast hD_step x2 y2 z2 (fun i => emb (uE0 i)) (fun i => emb (uO0 i))
       hxyz2 htr2 hfx2 hfy2 hfz2 hy2_all hz2_all
       (fun i => ⟨(hxo2 _).trans ((hxo1 _).trans (hx0 i).1),(hxo2 _).trans ((hxo1 _).trans (hx0 i).2.1),
         fun h => (hx0 i).2.2 ((hxsc1 _ _).mp ((hxsc2 _ _).mp h))⟩)
       (fun i j hij h => hyd0 i j hij ((hysc1 _ _).mp ((hysc2 _ _).mp h)))
       (fun i j hij h => hzd0 i j hij ((hzsc1 _ _).mp ((hzsc2 _ _).mp h)))
       (fun i j => ⟨(hxsc2 _ _).mpr ((hxsc1 _ _).mpr (hxsc0 i j).1),
         (hxsc2 _ _).mpr ((hxsc1 _ _).mpr (hxsc0 i j).2)⟩)
 have hfinal:=hstep_ind k le_rfl
 have hDeq:(∑ i:Fin k,(eE_n k i+eO_n k i))=D:=by
   apply sum_congr rfl;intro i _;simp [eE_n,eO_n,i.isLt]
 have hYeq' : ∀ i:Fin k,eE_n k i+eO_n k (predK i)=eE i+eO (predK i):=fun i => by
   simp [eE_n,eO_n,i.isLt,(predK i).isLt]
 have hZeq' : ∀ i:Fin k,eE_n k i+eO_n k i=eE i+eO i:=fun i => by
   simp [eE_n,eO_n,i.isLt]
 have hYeq:(fun i:Fin k => eE_n k i+eO_n k (predK i))=(fun i:Fin k => eE i+eO (predK i)) :=
   funext hYeq'
 have hZeq:(fun i:Fin k => eE_n k i+eO_n k i)=(fun i:Fin k => eE i+eO i) :=
   funext hZeq'
 have hcastD : ∀ {D1 D2 : ℕ} (h:D1=D2) (P : ℕ → Prop),P D1→ P D2:=fun h _ hp => h ▸ hp
 exact hcastD hDeq (fun D0 =>
   ∃ (x y z:Perm (Fin D0)) (uE uO:Fin k→ Fin D0),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x=k::ₘk::ₘMultiset.replicate (D0 - 2 * k) 1 ∧
     fullCycleType y=ofList (ofFn fun i:Fin k => eE i+eO (predK i)) ∧
     fullCycleType z=ofList (ofFn fun i:Fin k => eE i+eO i) ∧
     (∀ i:Fin k,oL y (uE i)=eE i+eO (predK i) ∧
       oL y (uO (predK i))=eE i+eO (predK i)∧y.SameCycle (uE i) (uO (predK i))) ∧
     (∀ i:Fin k,oL z (uE i)=eE i+eO i∧oL z (uO i)=eE i+eO i∧z.SameCycle (uE i) (uO i)) ∧
     (∀ i:Fin k,oL x (y (uO i))=k∧oL x (y (uE i))=k ∧ ¬ x.SameCycle (y (uO i)) (y (uE i))) ∧
     (∀ i j:Fin k,i≠ j→ ¬ y.SameCycle (uE i) (uE j)) ∧
     (∀ i j:Fin k,i≠ j→ ¬ z.SameCycle (uE i) (uE j)) ∧
     (∀ i j:Fin k,x.SameCycle (y (uO i)) (y (uO j))∧x.SameCycle (y (uE i)) (y (uE j)))) (by
   rcases hfinal with ⟨x,y,z,uE,uO,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩
   have h4':fullCycleType y=ofList (ofFn fun i:Fin k => eE i+eO (predK i)) :=
     h4.trans (congrArg (ofList ∘ ofFn) hYeq)
   have h5':fullCycleType z=ofList (ofFn fun i:Fin k => eE i+eO i) :=
     h5.trans (congrArg (ofList ∘ ofFn) hZeq)
   exact ⟨x,y,z,uE,uO,h1,h2,h3,h4',h5',fun i => by simpa only [hYeq' i] using h6 i,
     fun i => by simpa only [hZeq' i] using h7 i,h8,h9,h10,h11⟩)

private lemma _bk {L:Multiset ℕ} (hL_ne:L≠ 0) (hL_pos : ∀ x ∈ L,0 < x) :
   _e L.sum L {L.sum}:=by
 have hS_pos:0 < L.sum:=by
   rcases exists_mem_of_ne_zero hL_ne with ⟨a,ha⟩;have:=Multiset.sum_erase ha;have:=hL_pos a ha;omega
 apply _v (L.card+1)
 · simp
 · exact hL_ne
 · exact Multiset.singleton_ne_zero _
 · exact hL_pos
 · intro y hy;rw [mem_singleton.mp hy];exact hS_pos
 · rfl
 · simp
 · set g:=(L+{L.sum}).gcd
   have hge : ∀ x ∈ L,g≤ x:=fun x hx =>
     _bq (hL_pos x hx) (gcd_dvd (mem_add.mpr (Or.inl hx)))
   have hmul:=_h (s:=L) (m:=g) hge;simp only [card_singleton,Nat.add_sub_cancel]
   rwa [mul_comm]

private lemma _bP (Y Z:List ℕ) (hk:2≤ Y.length) (hlen:Z.length=Y.length)
   (hY2 : ∀ x ∈ Y,2≤ x) (hZ2 : ∀ y ∈ Z,2≤ y) (hsum:Y.sum=Z.sum)
   (r0 : ℤ) (hr0:0≤ r0)
   (hpref : ∀ i:Fin Y.length,
     let Qprev : ℤ := ∑ j:Fin Y.length,if j.val < i.val then (Z[j.val]'(by omega) : ℤ) - (Y[j.val] : ℤ) else 0
     let Qcur : ℤ := Qprev+((Z[i.val]'(by omega) : ℤ) - (Y[i.val] : ℤ))
     0≤ r0+Qcur∧r0+Qprev≤ (Y[i.val] : ℤ) - 2) :
   ∃ (x y z:Perm (Fin Y.sum)) (uE uO:Fin Y.length→ Fin Y.sum),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x=Y.length::ₘY.length::ₘMultiset.replicate (Y.sum - 2 * Y.length) 1 ∧
     fullCycleType y=(Y:Multiset ℕ) ∧
     fullCycleType z=(Z:Multiset ℕ) ∧
     (∀ i:Fin Y.length,oL y (uE i)=Y[i.val] ∧
       oL y (uO ⟨(i.val+Y.length - 1) % Y.length,Nat.mod_lt _ (by omega)⟩)=Y[i.val] ∧
       y.SameCycle (uE i) (uO ⟨(i.val+Y.length - 1) % Y.length,Nat.mod_lt _ (by omega)⟩)) ∧
     (∀ i:Fin Y.length,oL z (uE i)=Z[i.val]'(by omega)∧oL z (uO i)=Z[i.val]'(by omega) ∧
       z.SameCycle (uE i) (uO i)) ∧
     (∀ i:Fin Y.length,oL x (y (uO i))=Y.length∧oL x (y (uE i))=Y.length ∧
       ¬ x.SameCycle (y (uO i)) (y (uE i))) ∧
     (∀ i j:Fin Y.length,i≠ j→ ¬ y.SameCycle (uE i) (uE j)) ∧
     (∀ i j:Fin Y.length,i≠ j→ ¬ z.SameCycle (uE i) (uE j)) ∧
     (∀ i j:Fin Y.length,x.SameCycle (y (uO i)) (y (uO j))∧x.SameCycle (y (uE i)) (y (uE j))):=by
 have _:=hr0;set k:=Y.length
 let Δ : Fin k→ ℤ := fun j => (Z[j.val]'(by omega) : ℤ) - (Y[j.val] : ℤ)
 let Qprev:Fin k→ ℤ := fun i => ∑ j:Fin k,if j.val < i.val then Δ j else 0;let Qcur:Fin k→ ℤ := fun i => Qprev i + Δ i
 have hQ_sum0:(∑ j:Fin k,Δ j)=0:=by
   have hY_fn:(∑ j:Fin k,(Y[j.val] : ℤ))=(Y.sum : ℤ):=by
     have:Y=ofFn (fun j:Fin k => Y[j.val]):=by
       apply ext_getElem;simp [k];intro i hi _;simp
     have h1:(∑ j:Fin k,Y[j.val])=Y.sum:=by conv_rhs => rw [this,List.sum_ofFn]
     exact_mod_cast h1
   have hZ_fn:(∑ j:Fin k,(Z[j.val]'(by omega) : ℤ))=(Z.sum : ℤ):=by
     have:Z=ofFn (fun j:Fin k => Z[j.val]'(by omega)):=by
       apply ext_getElem;simp [k,hlen];intro i hi _;simp
     have h1:(∑ j:Fin k,Z[j.val]'(by omega))=Z.sum:=by conv_rhs => rw [this,List.sum_ofFn]
     exact_mod_cast h1
   dsimp [Δ];rw [Finset.sum_sub_distrib,hZ_fn,hY_fn,hsum,sub_self]
 have hQ_pred : ∀ i:Fin k,Qcur ⟨(i.val+k - 1) % k,Nat.mod_lt _ (by omega)⟩=Qprev i:=by
   intro i
   by_cases hi0:i.val=0
   · have hidx:(⟨(i.val+k - 1) % k,Nat.mod_lt _ (by omega)⟩:Fin k)=⟨k - 1,by omega⟩:=by
       apply Fin.ext;simp [hi0,Nat.mod_eq_of_lt (show k - 1 < k by omega)]
     rw [hidx]
     have hQp0:Qprev i=0:=by dsimp [Qprev];simp [hi0]
     rw [hQp0];dsimp [Qcur,Qprev]
     have h1:=(add_sum_erase (s:=Finset.univ) (f := Δ) (mem_univ ⟨k - 1,by omega⟩))
     have h2 : ∑ j ∈ Finset.univ.erase ⟨k - 1,by omega⟩,Δ j =
         ∑ j:Fin k,if j.val < k - 1 then Δ j else 0:=by
       rw [← Finset.sum_filter];refine sum_congr ?_ (fun _ _ => rfl)
       ext j;simp only [mem_erase,mem_univ,and_true,mem_filter,true_and]
       exact ⟨fun h => by have hjlt:j.val < k:=j.isLt;have:j.val≠ k - 1:=fun heq => h (Fin.ext heq);omega,
              fun h heq => by have:=congrArg Fin.val heq;dsimp only at this;omega⟩
     rw [← h2,add_comm,h1,hQ_sum0]
   · have hidx:(⟨(i.val+k - 1) % k,Nat.mod_lt _ (by omega)⟩:Fin k)=⟨i.val - 1,by omega⟩:=by
       apply Fin.ext;dsimp only
       rw [show i.val+k - 1=(i.val - 1)+k by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
     rw [hidx];dsimp [Qcur,Qprev]
     have h1:=(add_sum_erase (s:=Finset.univ) (f:=fun j:Fin k => if j.val < i.val then Δ j else 0)
       (mem_univ ⟨i.val - 1,by omega⟩)).symm
     have h2:=(add_sum_erase (s:=Finset.univ) (f:=fun j:Fin k => if j.val < i.val - 1 then Δ j else 0)
       (mem_univ ⟨i.val - 1,by omega⟩)).symm
     have h3 : ∑ j ∈ Finset.univ.erase ⟨i.val - 1,by omega⟩,(if j.val < i.val then Δ j else 0) =
         ∑ j ∈ Finset.univ.erase ⟨i.val - 1,by omega⟩,(if j.val < i.val - 1 then Δ j else 0):=by
       apply sum_congr rfl;intro j hj;have hne:j.val≠ i.val - 1:=fun heq => (mem_erase.mp hj).1 (Fin.ext heq)
       by_cases hlt:j.val < i.val - 1
       · simp [hlt,show j.val < i.val by omega]
       · simp [hlt,show ¬ (j.val < i.val) by omega]
     rw [h1,h3,h2];simp [show i.val - 1 < i.val by omega];ring
 have hQprev_nn : ∀ i:Fin k,0≤ r0+Qprev i:=fun i => by
   rw [← hQ_pred i];exact (hpref ⟨(i.val+k - 1) % k,Nat.mod_lt _ (by omega)⟩).1
 let eE:Fin k→ ℕ := fun i => ((Y[i.val] : ℤ) - 2 - (r0+Qprev i)).toNat+1;let eO:Fin k→ ℕ := fun i => (r0+Qcur i).toNat+1
 have heE : ∀ i,1≤ eE i:=fun _ => by dsimp [eE];omega
 have heO : ∀ i,1≤ eO i:=fun _ => by dsimp [eO];omega
 have hY_eq : ∀ i:Fin k,eE i+eO ⟨(i.val+k - 1) % k,Nat.mod_lt _ (by omega)⟩=Y[i.val]:=fun i => by
   dsimp only [eE,eO];rw [hQ_pred i];have h1:=(hpref i).2;have h2:=hQprev_nn i;have h3:2≤ Y[i.val]:=hY2 _ (getElem_mem i.isLt);dsimp only [Qprev,Δ,k] at h1 h2 ⊢;omega
 have hZ_eq : ∀ i:Fin k,eE i+eO i=Z[i.val]'(by omega):=fun i => by
   dsimp only [eE,eO];have h1:=(hpref i).1;have h2:=(hpref i).2;have h3:=hQprev_nn i;have h5:2≤ Y[i.val]:=hY2 _ (getElem_mem i.isLt)
   have h6:2≤ Z[i.val]'(by omega):=hZ2 _ (getElem_mem (by omega))
   dsimp only [Qcur,Qprev,Δ,k] at h1 h2 h3 ⊢;omega
 have hD:(∑ i:Fin k,(eE i+eO i))=Y.sum:=by
   rw [sum_congr rfl (fun i _ => hZ_eq i)]
   have:Z=ofFn (fun i:Fin k => Z[i.val]'(by omega)):=by
     apply ext_getElem;simp [k,hlen];intro i hi _;simp
   rw [hsum];conv_rhs => rw [this,List.sum_ofFn]
 have hY_ms:ofList (ofFn fun i:Fin k => eE i+eO ⟨(i.val+k - 1) % k,Nat.mod_lt _ (by omega)⟩) =
     (Y:Multiset ℕ):=by
   congr 1;apply ext_getElem;simp [k];intro i hi _;simpa using hY_eq ⟨i,by simp [k] at hi;exact hi⟩
 have hZ_ms:ofList (ofFn fun i:Fin k => eE i+eO i)=(Z:Multiset ℕ):=by
   congr 1;apply ext_getElem;simp [k,hlen];intro i hi _;simpa using hZ_eq ⟨i,by simp [k] at hi;exact hi⟩
 have hres:=_bX k hk eE eO heE heO;dsimp only at hres;rw [hY_ms,hZ_ms] at hres;have hcast : ∀ {D1 D2 : ℕ} (h:D1=D2) (P : ℕ → Prop),P D1→ P D2:=fun h _ hp => h ▸ hp
 exact hcast hD (fun D =>
   ∃ (x y z:Perm (Fin D)) (uE uO:Fin k→ Fin D),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x=k::ₘk::ₘMultiset.replicate (D - 2 * k) 1 ∧
     fullCycleType y=(Y:Multiset ℕ)∧fullCycleType z=(Z:Multiset ℕ) ∧
     (∀ i:Fin k,oL y (uE i)=Y[i.val] ∧
       oL y (uO ⟨(i.val+k - 1) % k,Nat.mod_lt _ (by omega)⟩)=Y[i.val] ∧
       y.SameCycle (uE i) (uO ⟨(i.val+k - 1) % k,Nat.mod_lt _ (by omega)⟩)) ∧
     (∀ i:Fin k,oL z (uE i)=Z[i.val]'(by omega)∧oL z (uO i)=Z[i.val]'(by omega) ∧
       z.SameCycle (uE i) (uO i)) ∧
     (∀ i:Fin k,oL x (y (uO i))=k∧oL x (y (uE i))=k ∧ ¬ x.SameCycle (y (uO i)) (y (uE i))) ∧
     (∀ i j:Fin k,i≠ j→ ¬ y.SameCycle (uE i) (uE j)) ∧
     (∀ i j:Fin k,i≠ j→ ¬ z.SameCycle (uE i) (uE j)) ∧
     (∀ i j:Fin k,x.SameCycle (y (uO i)) (y (uO j))∧x.SameCycle (y (uE i)) (y (uE j)))) (by
   rcases hres with ⟨x,y,z,uE,uO,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩
   exact ⟨x,y,z,uE,uO,h1,h2,h3,h4,h5,fun i => by simpa [hY_eq i] using h6 i,
     fun i => by simpa [hZ_eq i] using h7 i,h8,h9,h10,h11⟩)

private def _p (d p q s : ℕ) (B C:Multiset ℕ):Prop :=
 ∃ x y z:Perm (Fin d),
   fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
   fullCycleType y=B∧fullCycleType z=C ∧
   x * y * z=1∧Transitive x y z

private lemma _b2 {d d' p q s : ℕ} (h:d=d') {B C:Multiset ℕ}
   (hr:_p d p q s B C):_p d' p q s B C :=
 _c3 h hr

private lemma _bb {d p q s : ℕ} {B C:Multiset ℕ}
   (hr:_p d q p s B C):_p d p q s B C:=by
 rcases hr with ⟨x,y,z,hx,hy,hz,hxyz,htr⟩
 exact ⟨x,y,z,by rw [hx,cons_swap],hy,hz,hxyz,htr⟩

private lemma _bO {d p q s : ℕ} {B C:Multiset ℕ}
   (hr:_p d p q s C B):_p d p q s B C :=
 _bU hr

private lemma _C {d v1 : ℕ} {cr:Multiset ℕ}
   (hv1:1≤ v1) (hcr_pos : ∀ y ∈ cr,0 < y) (hsum:v1+cr.sum=d) :
   _b d {d} (v1::ₘcr) d v1:=by
 have hL_ne:(v1::ₘcr)≠ 0:=cons_ne_zero
 have hL_pos : ∀ y ∈ v1::ₘcr,0 < y:=fun y hy => by
   rcases mem_cons.mp hy with rfl | hmem
   · clear * - hv1;omega
   · exact hcr_pos y hmem
 have hmt0:_e (v1::ₘcr).sum (v1::ₘcr) {(v1::ₘcr).sum} :=
   _bk hL_ne hL_pos
 have hsum':(v1::ₘcr).sum=d:=by rw [sum_cons];exact hsum
 have hmt:_e d {d} (v1::ₘcr) :=
   _E (_T hsum' (by simpa [hsum'] using hmt0))
 rcases hmt with ⟨x,y,z,_,hxyz,htr,_,hfx,hfy,hfz,_,_⟩
 have hv1_mem:v1 ∈ fullCycleType z:=by rw [hfz];exact mem_cons_self _ _
 rcases _i hv1_mem with ⟨u,hzu⟩;have hyu:oL y u=d:=_aR hfy u;exact ⟨x,y,z,u,hxyz,htr,hfx,hfy,hfz,hyu,hzu⟩

private lemma _G {d w1 v1 : ℕ} {br cr:Multiset ℕ}
   (hw1:1≤ w1) (hv1:1≤ v1) (hne:w1≠ v1)
   (hbr_ne:br≠ 0) (hcr_ne:cr≠ 0)
   (hbr_pos : ∀ x ∈ br,0 < x) (hcr_pos : ∀ y ∈ cr,0 < y)
   (hbsum:w1+br.sum=d) (hcsum:v1+cr.sum=d)
   (hgn:((Int.natAbs ((w1 : ℤ) - (v1 : ℤ)))::ₘ(br+cr)).gcd ∉ br+cr) :
   _b d (w1::ₘbr) (v1::ₘcr) w1 v1:=by
 apply _br hw1 hv1 hne hbr_ne hcr_ne hbr_pos hcr_pos hbsum hcsum;set g:=((Int.natAbs ((w1 : ℤ) - (v1 : ℤ)))::ₘ(br+cr)).gcd
 have hge2g : ∀ x ∈ br+cr,2 * g≤ x:=by
   intro x hx
   have hpos:0 < x:=by
     rcases mem_add.mp hx with h | h
     · exact hbr_pos x h
     · exact hcr_pos x h
   have hdvd:g ∣ x:=gcd_dvd (mem_cons_of_mem hx);have hxne:x≠ g:=fun heq => hgn (heq ▸ hx);rcases hdvd with ⟨k,rfl⟩
   have hk2:2≤ k:=by
     by_contra hlt
     have hk01:k=0∨k=1:=by clear * - hlt;omega
     rcases hk01 with rfl | rfl
     · simp at hpos
     · simp at hxne
   exact le_trans (by rw [mul_comm]) (Nat.mul_le_mul_left g hk2)
 have hsb:2 * g * br.card≤ br.sum :=
   _g (fun x hx => hge2g x (mem_add.mpr (Or.inl hx)))
 have hsc:2 * g * cr.card≤ cr.sum :=
   _g (fun y hy => hge2g y (mem_add.mpr (Or.inr hy)))
 have htot:2 * (g * (br.card+cr.card))≤ br.sum+cr.sum:=by
   have:2 * (g * (br.card+cr.card))=2 * g * br.card+2 * g * cr.card:=by ring
   clear * - this hsb hsc;omega
 have hbd:br.sum+cr.sum+1≤ 2 * (d - min w1 v1):=by
   clear * - hne hbsum hcsum;omega
 clear * - htot hbd;omega

private lemma _bc {d : ℕ} {br cr:Multiset ℕ}
   (hbr_ne:br≠ 0) (hcr_ne:cr≠ 0)
   (hbr_pos : ∀ x ∈ br,0 < x) (hcr_pos : ∀ y ∈ cr,0 < y)
   (hbsum:br.sum=d) (hcsum:cr.sum=d)
   (hgn:(br+cr).gcd ∉ br+cr) :
   _e d br cr:=by
 apply _v (br.card+cr.card) rfl hbr_ne hcr_ne hbr_pos hcr_pos hbsum hcsum;set g:=(br+cr).gcd
 have hge2g : ∀ x ∈ br+cr,2 * g≤ x:=by
   intro x hx
   have hpos:0 < x:=by
     rcases mem_add.mp hx with h | h
     · exact hbr_pos x h
     · exact hcr_pos x h
   have hdvd:g ∣ x:=gcd_dvd hx;have hxne:x≠ g:=fun heq => hgn (heq ▸ hx);rcases hdvd with ⟨k,rfl⟩
   have hk2:2≤ k:=by
     by_contra hlt
     have hk01:k=0∨k=1:=by clear * - hlt;omega
     rcases hk01 with rfl | rfl
     · simp at hpos
     · simp at hxne
   exact le_trans (by rw [mul_comm]) (Nat.mul_le_mul_left g hk2)
 have hsb:2 * g * br.card≤ br.sum :=
   _g (fun x hx => hge2g x (mem_add.mpr (Or.inl hx)))
 have hsc:2 * g * cr.card≤ cr.sum :=
   _g (fun y hy => hge2g y (mem_add.mpr (Or.inr hy)))
 have htot:2 * (g * (br.card+cr.card))≤ 2 * d:=by
   have:2 * (g * (br.card+cr.card))=2 * g * br.card+2 * g * cr.card:=by ring
   clear * - this hsb hsc hbsum hcsum;omega
 have hle:g * (br.card+cr.card - 1)≤ g * (br.card+cr.card) :=
   Nat.mul_le_mul_left g (Nat.sub_le _ 1)
 clear * - htot hle;omega

private lemma _af {d w1 : ℕ} {br cr:Multiset ℕ}
   (hw1:1≤ w1) (hcr_ne:cr≠ 0)
   (hlt : ∀ x ∈ br+cr,w1 < x)
   (hbsum:w1+br.sum=d) (hcsum:cr.sum=d) :
   _e d (w1::ₘbr) cr:=by
 have hbr_pos : ∀ x ∈ w1::ₘbr,0 < x:=fun x hx => by
   rcases mem_cons.mp hx with rfl | h
   · clear * - hw1;omega
   · have:=hlt x (mem_add.mpr (Or.inl h));clear * - this hw1;omega
 have hcr_pos : ∀ y ∈ cr,0 < y:=fun y hy => by
   have:=hlt y (mem_add.mpr (Or.inr hy));clear * - this hw1;omega
 apply _v ((w1::ₘbr).card+cr.card) rfl cons_ne_zero
   hcr_ne hbr_pos hcr_pos (by rw [sum_cons];exact hbsum) hcsum
 set g:=((w1::ₘbr)+cr).gcd
 have hgw1:g≤ w1:=_bq (by clear * - hw1;omega)
   (gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self _ _))))
 have hge2g : ∀ x ∈ br+cr,2 * g≤ x:=by
   intro x hx;have hgt:w1 < x:=hlt x hx
   have hdvd:g ∣ x:=by
     apply gcd_dvd;rcases mem_add.mp hx with h | h
     · exact mem_add.mpr (Or.inl (mem_cons_of_mem h))
     · exact mem_add.mpr (Or.inr h)
   rcases hdvd with ⟨k,rfl⟩
   have hk2:2≤ k:=by
     by_contra hlt2
     have hk01:k=0∨k=1:=by clear * - hlt2;omega
     rcases hk01 with rfl | rfl
     · clear * - hgt hw1;omega
     · simp at hgt;clear * - hgt hgw1;omega
   exact le_trans (by rw [mul_comm]) (Nat.mul_le_mul_left g hk2)
 have hsb:2 * g * br.card≤ br.sum :=
   _g (fun x hx => hge2g x (mem_add.mpr (Or.inl hx)))
 have hsc:2 * g * cr.card≤ cr.sum :=
   _g (fun y hy => hge2g y (mem_add.mpr (Or.inr hy)))
 have hcard:(w1::ₘbr).card+cr.card - 1=br.card+cr.card:=by
   rw [card_cons];omega
 rw [hcard]
 have htot:2 * (g * (br.card+cr.card))≤ br.sum+cr.sum:=by
   have:2 * (g * (br.card+cr.card))=2 * g * br.card+2 * g * cr.card:=by ring
   clear * - this hsb hsc;omega
 clear * - htot hbsum hcsum hw1;omega

private lemma _ck {y1 y2 z1 z2 : ℕ}
   (hy1:2≤ y1) (hy2:2≤ y2) (hz1:2≤ z1) (hz2:2≤ z2)
   (hsum:y1+y2=z1+z2) :
   ∃ (x y z:Perm (Fin (y1+y2))) (u1 u2:Fin (y1+y2)),
     x * y * z=1∧Transitive x y z ∧
     fullCycleType x=2::ₘ2::ₘMultiset.replicate (y1+y2 - 4) 1 ∧
     fullCycleType y=y1::ₘ{y2} ∧
     fullCycleType z=z1::ₘ{z2} ∧
     oL y u1=y1∧oL y u2=y2 ∧ ¬ y.SameCycle u1 u2 ∧
     oL z u2=z2 ∧
     oL x (y u1)=2∧oL x (y u2)=2 ∧ ¬ x.SameCycle (y u1) (y u2):=by
 let Y:List ℕ := [y1,y2];let Z:List ℕ := [z1,z2];let r0 : ℤ := max 0 ((y1 : ℤ) - (z1 : ℤ));have hr0:0≤ r0:=le_max_left _ _
 have hY2 : ∀ a ∈ Y,2≤ a:=by
   intro a ha;simp [Y] at ha;rcases ha with rfl | rfl <;> assumption
 have hZ2 : ∀ a ∈ Z,2≤ a:=by
   intro a ha;simp [Z] at ha;rcases ha with rfl | rfl <;> assumption
 have hYsum:Y.sum=y1+y2:=by simp [Y]
 have hZsum:Z.sum=z1+z2:=by simp [Z]
 have hpref : ∀ i:Fin Y.length,
     let Qprev : ℤ := ∑ j:Fin Y.length,
       if j.val < i.val then (Z[j.val]'(by have:=j.isLt;simp [Y,Z] at this ⊢;omega) : ℤ) - (Y[j.val] : ℤ) else 0
     let Qcur : ℤ := Qprev+((Z[i.val]'(by have:=i.isLt;simp [Y,Z] at this ⊢;omega) : ℤ) - (Y[i.val] : ℤ))
     0≤ r0+Qcur∧r0+Qprev≤ (Y[i.val] : ℤ) - 2:=by
   intro ⟨iv,hiv⟩;have hYlen:Y.length=2:=rfl
   have hiv2:iv=0∨iv=1:=by clear * - hiv hYlen;omega
   rcases hiv2 with rfl | rfl
   · have hQp:(∑ j:Fin Y.length,if j.val < 0 then
         (Z[j.val]'(by have:=j.isLt;simp [Y,Z] at this ⊢;omega) : ℤ) - (Y[j.val] : ℤ) else 0)=0:=by
       apply Finset.sum_eq_zero;intro j _;simp
     dsimp only;rw [hQp,zero_add,add_zero];have hY0:Y[0]=y1:=rfl;have hZ0:Z[0]=z1:=rfl;rw [hY0,hZ0];dsimp only [r0];clear * - hy1 hy2 hz1 hz2 hsum;omega
   · have hQp:(∑ j:Fin Y.length,if j.val < 1 then
         (Z[j.val]'(by have:=j.isLt;simp [Y,Z] at this ⊢;omega) : ℤ) - (Y[j.val] : ℤ) else 0) =
         (z1 : ℤ) - (y1 : ℤ):=by
       rw [Finset.sum_eq_single (⟨0,by simp [Y]⟩:Fin Y.length)]
       · simp [Y,Z]
       · intro j _ hj;have hne0:j.val≠ 0:=fun h0 => hj (Fin.ext h0)
         simp [show ¬ j.val < 1 by clear * - hne0;omega]
       · simp
     dsimp only;rw [hQp];have hY1:Y[1]=y2:=rfl;have hZ1:Z[1]=z2:=rfl;rw [hY1,hZ1];dsimp only [r0];clear * - hy1 hy2 hz1 hz2 hsum;omega
 rcases _bP Y Z (by simp [Y]) rfl hY2 hZ2 (by rw [hYsum,hZsum,hsum]) r0 hr0 hpref with
   ⟨x,y,z,uE,uO,hxyz,htr,hfx,hfy,hfz,hy_tr,hz_tr,hx_tr,hyd,_,_⟩
 have hcast_eq:Y.sum=y1+y2:=hYsum
 let i0:Fin Y.length:=⟨0,by simp [Y]⟩
 let i1:Fin Y.length:=⟨1,by simp [Y]⟩
 have h01:(⟨(i0.val+Y.length - 1) % Y.length,Nat.mod_lt _ (by simp [Y])⟩:Fin Y.length)=i1:=by
   ext;rfl
 have hy0:=hy_tr i0;rw [h01] at hy0;have hy1_tr:=hy_tr i1;have hz1_tr:=hz_tr i1;have hx1_tr:=hx_tr i1
 have hne01:i0≠ i1:=by intro h;have:=congrArg Fin.val h;simp [i0,i1] at this
 have hyd01:=hyd i0 i1 hne01;have hny : ¬ y.SameCycle (uO i1) (uE i1):=fun h => hyd01 (hy0.2.2.trans h)
 have hres : ∀ {D : ℕ} (hD:Y.sum=D),
     ∃ (x0 y0 z0:Perm (Fin D)) (u1 u2:Fin D),
       x0 * y0 * z0=1∧Transitive x0 y0 z0 ∧
       fullCycleType x0=2::ₘ2::ₘMultiset.replicate (D - 4) 1 ∧
       fullCycleType y0=y1::ₘ{y2} ∧
       fullCycleType z0=z1::ₘ{z2} ∧
       oL y0 u1=y1∧oL y0 u2=y2 ∧ ¬ y0.SameCycle u1 u2 ∧
       oL z0 u2=z2 ∧
       oL x0 (y0 u1)=2∧oL x0 (y0 u2)=2 ∧ ¬ x0.SameCycle (y0 u1) (y0 u2):=by
   intro D hD;subst hD
   refine ⟨x,y,z,uO i1,uE i1,hxyz,htr,?_,?_,?_,
     hy0.2.1,hy1_tr.1,hny,hz1_tr.1,hx1_tr.1,hx1_tr.2.1,hx1_tr.2.2⟩
   · simpa [Y] using hfx
   · rw [hfy];simp [Y,_aH]
   · rw [hfz];simp [Z,_aH]
 exact hres hcast_eq

private lemma _c8 {d p q s y1 y2 z1 z2 d1 d2 w1 w2 : ℕ}
   {B C B1 B2 C1 C2:Multiset ℕ}
   (hy1:2≤ y1) (hy2:2≤ y2) (hz1:2≤ z1) (hz2:2≤ z2)
   (hsum0:y1+y2=z1+z2)
   (hB_eq:B=(y1+w1)::ₘ(y2+w2)::ₘ(B1+B2))
   (hC_eq:C=z1::ₘz2::ₘ(C1+C2))
   (hd_eq:y1+y2+d1+d2=d)
   (hpq_s:p+q+s=d)
   (hcard1:B1.card+C1.card+2=p) (hcard2:B2.card+C2.card+2=q)
   (hd1_ge:B1.card+C1.card≤ d1) (hd2_ge:B2.card+C2.card≤ d2)
   (ht1:_e d1 (w1::ₘB1) C1)
   (ht2:_e d2 (w2::ₘB2) C2) :
   _p d p q s B C:=by
 rcases _ck hy1 hy2 hz1 hz2 hsum0 with
   ⟨x0,y0,z0,u1,u2,hxyz0,htr0,hfx0,hfy0,hfz0,hyu1,hyu2,hny12,_,hxu1,hxu2,hnx12⟩
 rcases _al x0 y0 z0 u1 hxyz0 htr0 hfx0 hfy0 hfz0 hyu1 hxu1 ht1 with
   ⟨x1,y1',z1',hfx1,hfy1,hfz1,hxyz1,htr1,_,_,hy_not,_,hx_not,_,_,_,_⟩
 let u2':Fin (y1+y2+d1):=finSumFinEquiv (Sum.inl u2)
 have hyu2':oL y1' u2'=y2:=by rw [hy_not u2 hny12,hyu2]
 have hxu2':oL x1 (y1' u2')=2:=by rw [(hx_not u2 hnx12).1,hxu2]
 have hfx1':fullCycleType x1=(2+(B1.card+C1.card))::ₘ2 ::ₘ
     Multiset.replicate (y1+y2 - 4+(d1 - (B1.card+C1.card))) 1:=by
   rw [hfx1,cons_swap]
 have hfy1':fullCycleType y1'=y2::ₘ((y1+w1)::ₘB1):=by
   rw [hfy1];simp only [← singleton_add];abel
 rcases _al x1 y1' z1' u2' hxyz1 htr1 hfx1' hfy1' hfz1 hyu2' hxu2' ht2 with
   ⟨x2,y2',z2',hfx2,hfy2,hfz2,hxyz2,htr2,_,_,_,_,_,_,_,_,_⟩
 apply _b2 hd_eq;refine ⟨x2,y2',z2',?_,?_,?_,hxyz2,htr2⟩
 · rw [hfx2]
   have h1:2+(B1.card+C1.card)=p:=by clear * - hcard1;omega
   have h2:2+(B2.card+C2.card)=q:=by clear * - hcard2;omega
   have hs:y1+y2 - 4+(d1 - (B1.card+C1.card))+(d2 - (B2.card+C2.card))=s:=by
     clear * - hy1 hy2 hd_eq hpq_s hcard1 hcard2 hd1_ge hd2_ge;omega
   rw [h1,h2,hs]
 · rw [hfy2,hB_eq];simp only [← singleton_add];abel
 · rw [hfz2,hC_eq];simp only [← singleton_add];abel

private lemma _c9 {d p q s y1 y2 z1 z2 d1 d2 w1 v2 : ℕ}
   {B C B1 B2 C1 C2:Multiset ℕ}
   (hy1:2≤ y1) (hy2:2≤ y2) (hz1:2≤ z1) (hz2:2≤ z2)
   (hsum0:y1+y2=z1+z2)
   (hB_eq:B=(y1+w1)::ₘy2::ₘ(B1+B2))
   (hC_eq:C=z1::ₘ(z2+v2)::ₘ(C1+C2))
   (hd_eq:y1+y2+d1+d2=d)
   (hpq_s:p+q+s=d)
   (hcard1:B1.card+C1.card+2=p) (hcard2:B2.card+C2.card+2=q)
   (hd1_ge:B1.card+C1.card≤ d1) (hd2_ge:B2.card+C2.card≤ d2)
   (ht1:_e d1 (w1::ₘB1) C1)
   (ht2:_e d2 B2 (v2::ₘC2)) :
   _p d p q s B C:=by
 rcases _ck hy1 hy2 hz1 hz2 hsum0 with
   ⟨x0,y0,z0,u1,u2,hxyz0,htr0,hfx0,hfy0,hfz0,hyu1,_,_,hzu2,hxu1,hxu2,hnx12⟩
 rcases _al x0 y0 z0 u1 hxyz0 htr0 hfx0 hfy0 hfz0 hyu1 hxu1 ht1 with
   ⟨x1,y1',z1',hfx1,hfy1,hfz1,hxyz1,htr1,_,_,_,_,hx_not,_,_,hz_pres,_⟩
 let u2':Fin (y1+y2+d1):=finSumFinEquiv (Sum.inl u2)
 have hzu2':oL z1' u2'=z2:=by rw [hz_pres u2,hzu2]
 have hxu2':oL x1 (y1' u2')=2:=by rw [(hx_not u2 hnx12).1,hxu2]
 have hfx1':fullCycleType x1=(2+(B1.card+C1.card))::ₘ2 ::ₘ
     Multiset.replicate (y1+y2 - 4+(d1 - (B1.card+C1.card))) 1:=by
   rw [hfx1,cons_swap]
 have hfz1':fullCycleType z1'=z2::ₘ(z1::ₘC1):=by
   rw [hfz1];simp only [← singleton_add];abel
 rcases _aI x1 y1' z1' u2' hxyz1 htr1 hfx1' hfy1 hfz1' hzu2' hxu2' ht2 with
   ⟨x2,y2',z2',hfx2,hfy2,hfz2,hxyz2,htr2,_,_,_,_,_,_,_,_,_⟩
 apply _b2 hd_eq;refine ⟨x2,y2',z2',?_,?_,?_,hxyz2,htr2⟩
 · rw [hfx2]
   have h1:2+(B1.card+C1.card)=p:=by clear * - hcard1;omega
   have h2:2+(B2.card+C2.card)=q:=by clear * - hcard2;omega
   have hs:y1+y2 - 4+(d1 - (B1.card+C1.card))+(d2 - (B2.card+C2.card))=s:=by
     clear * - hy1 hy2 hd_eq hpq_s hcard1 hcard2 hd1_ge hd2_ge;omega
   rw [h1,h2,hs]
 · rw [hfy2,hB_eq];simp only [← singleton_add];abel
 · rw [hfz2,hC_eq];simp only [← singleton_add];abel

private lemma _ak {d p q s d1 d2 w1 w2 v1 v2 : ℕ}
   {B C B1 B2 C1 C2:Multiset ℕ}
   (hB_eq:B=(w1+w2)::ₘ(B1+B2))
   (hC_eq:C=(v1+v2)::ₘ(C1+C2))
   (hd_eq:d1+d2=d) (hpq_s:p+q+s=d)
   (hcards:(B1.card+C1.card+1=p∧B2.card+C2.card+1=q) ∨
     (B1.card+C1.card+1=q∧B2.card+C2.card+1=p))
   (hd1_ge:B1.card+C1.card+1≤ d1) (hd2_ge:B2.card+C2.card+1≤ d2)
   (ht1:_b d1 (w1::ₘB1) (v1::ₘC1) w1 v1)
   (ht2:_b d2 (w2::ₘB2) (v2::ₘC2) w2 v2) :
   _p d p q s B C:=by
 rcases _bG ht1 ht2 with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩;apply _b2 hd_eq
 refine ⟨x,y,z,?_,by rw [hfy,hB_eq],by rw [hfz,hC_eq],hxyz,htr⟩
 rw [hfx];set f1:=B1.card+C1.card+1;set f2:=B2.card+C2.card+1
 have hrep:Multiset.replicate (d1 - f1) 1+Multiset.replicate (d2 - f2) 1 =
     Multiset.replicate s 1:=by
   rw [← replicate_add]
   have hsum_s:(d1 - f1)+(d2 - f2)=s:=by
     rcases hcards with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> (clear * - hd_eq hpq_s h1 h2 hd1_ge hd2_ge;omega)
   rw [hsum_s]
 have hsimp:(f1::ₘMultiset.replicate (d1 - f1) 1)+(f2::ₘMultiset.replicate (d2 - f2) 1) =
     f1::ₘf2::ₘMultiset.replicate s 1:=by
   rw [← hrep];simp only [← singleton_add];abel
 rw [hsimp];rcases hcards with ⟨h1,h2⟩ | ⟨h1,h2⟩
 · rw [h1,h2]
 · rw [h1,h2,cons_swap]

private lemma _a4 {d1 w1 v1 : ℕ} {B1 C1:Multiset ℕ}
   (hw1:1≤ w1) (hv1:1≤ v1)
   (hB2 : ∀ x ∈ B1,2≤ x) (hC2 : ∀ y ∈ C1,2≤ y)
   (hbsum:w1+B1.sum=d1) (hcsum:v1+C1.sum=d1) :
   B1.card+C1.card+1≤ d1:=by
 have hsb:2 * B1.card≤ B1.sum:=_g hB2;have hsc:2 * C1.card≤ C1.sum:=_g hC2;clear * - hw1 hv1 hsb hsc hbsum hcsum;omega

private lemma _cf {lo hi : ℕ} (hlohi:lo≤ hi) (P Q : ℕ → Prop)
   (hP_hi:P hi) (hQ_lo:Q lo)
   (hnojump : ∀ k,lo≤ k→ k < hi→ ¬ P k→ Q (k+1)) :
   ∃ k,lo≤ k∧k≤ hi∧P k∧Q k:=by
 rcases _cg hlohi P P P Q Q Q ⟨hP_hi,hP_hi,hP_hi⟩ ⟨hQ_lo,hQ_lo,hQ_lo⟩
   (fun k hlo hlt => ⟨fun h => ⟨hnojump k hlo hlt h,hnojump k hlo hlt h,hnojump k hlo hlt h⟩,
     fun h => ⟨hnojump k hlo hlt h,hnojump k hlo hlt h,hnojump k hlo hlt h⟩,
     fun h => ⟨hnojump k hlo hlt h,hnojump k hlo hlt h,hnojump k hlo hlt h⟩⟩) with
   ⟨k,h1,h2,hP,_,_,hQ,_,_⟩
 exact ⟨k,h1,h2,hP,hQ⟩

private lemma _aM {L:List ℕ} {lo hi : ℕ}
   (hsort:L.Pairwise (· ≤ ·)) (hbd : ∀ x ∈ L,lo≤ x∧x≤ hi) :
   _bj (hi - lo) L:=by
 intro i hi_lt;have h1:=hbd L[i] (getElem_mem _);have h2:=hbd L[i+1] (getElem_mem _);have hle:=_y hsort (Nat.le_succ i) hi_lt;clear * - h1 h2 hle;omega

private lemma _an {L:List ℕ} {G k : ℕ}
   (hsort:L.Pairwise (· ≤ ·)) (hgap:_bj G L) (hk:k≤ L.length)
   (hlt:_f L k < _d L k) :
   ∃ s1 s2:Multiset ℕ,(L:Multiset ℕ)=s1+s2∧s1.card=k ∧
     _f L k+1≤ s1.sum∧s1.sum≤ _f L k+G:=by
 have hG1:1≤ G:=by
   by_contra h0
   have hG0:G=0:=by clear * - h0;omega
   have hconst : ∀ i (hi:i < L.length),L[i]=L[0]'(by clear * - hi;omega):=by
     intro i hi
     induction i with
     | zero => rfl
     | succ j ih =>
       have h1:=hgap j hi;have h2:=_y hsort (Nat.le_succ j) hi;simp only [Nat.succ_eq_add_one] at h2 ⊢
       have h3:=ih (by clear * - hi;omega)
       clear * - h1 h2 h3 hG0;omega
   have hall : ∀ x ∈ L,x=L[0]'(by
       have hpos:0 < L.length:=by
         by_contra hlen0
         have hk0:k=0:=by clear * - hk hlen0;omega
         subst hk0;simp [_f,_d] at hlt
       exact hpos):=by
     intro x hx;rcases List.mem_iff_getElem.mp hx with ⟨i,hi,rfl⟩;exact hconst i hi
   have h1:=_N hall hk;have h2:=_M hall hk;clear * - h1 h2 hlt;omega
 exact _a8 hsort hgap hk (by clear * - hG1;omega)
   (by clear * - hG1;omega) (by clear * - hlt;omega) (Or.inr (Or.inr (by clear * - hG1;omega)))

private lemma _aT {L:List ℕ} {G k : ℕ}
   (hsort:L.Pairwise (· ≤ ·)) (hgap:_bj G L) (hk:k≤ L.length)
   (hlt:_f L k < _d L k) :
   ∃ s1 s2:Multiset ℕ,(L:Multiset ℕ)=s1+s2∧s1.card=k ∧
     _d L k - G≤ s1.sum∧s1.sum+1≤ _d L k:=by
 have hG1:1≤ G:=by
   by_contra h0
   have hG0:G=0:=by clear * - h0;omega
   have hconst : ∀ i (hi:i < L.length),L[i]=L[0]'(by clear * - hi;omega):=by
     intro i hi
     induction i with
     | zero => rfl
     | succ j ih =>
       have h1:=hgap j hi;have h2:=_y hsort (Nat.le_succ j) hi;simp only [Nat.succ_eq_add_one] at h2 ⊢
       have h3:=ih (by clear * - hi;omega)
       clear * - h1 h2 h3 hG0;omega
   have hall : ∀ x ∈ L,x=L[0]'(by
       have hpos:0 < L.length:=by
         by_contra hlen0
         have hk0:k=0:=by clear * - hk hlen0;omega
         subst hk0;simp [_f,_d] at hlt
       exact hpos):=by
     intro x hx;rcases List.mem_iff_getElem.mp hx with ⟨i,hi,rfl⟩;exact hconst i hi
   have h1:=_N hall hk;have h2:=_M hall hk;clear * - h1 h2 hlt;omega
 have hstep:_d L k - G≤ _f L k∨_d L k≤ _d L k - 1 ∨
     G≤ (_d L k - 1) - (_d L k - G)+1:=by
   by_cases hG:G≤ _d L k
   · exact Or.inr (Or.inr (by clear * - hG hG1;omega))
   · exact Or.inl (by clear * - hG;omega)
 rcases _a8 hsort hgap hk (by clear * - hG1 hlt;omega)
   (by clear * - hlt;omega) (by clear * - hG1 hlt;omega) hstep with
   ⟨s1,s2,hsp,hc,hlo,hhi⟩
 exact ⟨s1,s2,hsp,hc,hlo,by clear * - hhi hlt;omega⟩

private def _O (gw gv : ℕ) (Δ : ℤ):Prop :=
 -((gv : ℤ) - 2)≤ Δ ∧ Δ ≤ (gw : ℤ) - 2 ∧ Δ ≠ 0 ∧ Δ ≠ (gw : ℤ) - (gv : ℤ)

private lemma _ao {L:List ℕ} {k : ℕ} (hk:k≤ L.length) :
   ∃ s1 s2:Multiset ℕ,(L:Multiset ℕ)=s1+s2∧s1.card=k∧s1.sum=_f L k:=by
 have h:=_b3 L k hk;exact ⟨(L.take k:List ℕ),(L.drop k:List ℕ),h.1.symm,h.2.1,h.2.2⟩

private lemma _aD {L:List ℕ} {k : ℕ} (hk:k≤ L.length) :
   ∃ s1 s2:Multiset ℕ,(L:Multiset ℕ)=s1+s2∧s1.card=k∧s1.sum=_d L k:=by
 have h:=_b3 L (L.length - k) (Nat.sub_le _ _)
 refine ⟨(L.drop (L.length - k):List ℕ),(L.take (L.length - k):List ℕ),
   by rw [add_comm,h.1],?_,rfl⟩
 have hlen:(L.drop (L.length - k)).length=k:=by simp;clear * - hk;omega
 simpa using hlen

private lemma _bM {gw gv k r sb0 sc0 : ℕ} {Lb Lc:List ℕ}
   (hgv4:4≤ gv) (hgvw:gv≤ gw)
   (hLb_s:Lb.Pairwise (· ≤ ·)) (hLc_s:Lc.Pairwise (· ≤ ·))
   (hLb_bd : ∀ x ∈ Lb,3≤ x∧x≤ gw) (hLc_bd : ∀ y ∈ Lc,3≤ y∧y≤ gv)
   (hk:k≤ Lb.length) (hr:r≤ Lc.length)
   (hL_le:(sc0+_f Lc r : ℤ) - (sb0+_d Lb k : ℤ)≤ (gw : ℤ) - 2)
   (hU_ge : -((gv : ℤ) - 2)≤ (sc0+_d Lc r : ℤ) - (sb0+_f Lb k : ℤ)) :
   (∃ B1 B2 C1 C2:Multiset ℕ,
     (Lb:Multiset ℕ)=B1+B2∧(Lc:Multiset ℕ)=C1+C2 ∧
     B1.card=k∧C1.card=r ∧
     _O gw gv ((sc0+C1.sum : ℤ) - (sb0+B1.sum : ℤ))) ∨
   (gv < gw∧(_f Lc r=_d Lc r∨_f Lb k=_d Lb k) ∧
     ∃ B1 B2 C1 C2:Multiset ℕ,
       (Lb:Multiset ℕ)=B1+B2∧(Lc:Multiset ℕ)=C1+C2 ∧
       B1.card=k∧C1.card=r ∧
       (sc0+C1.sum : ℤ) - (sb0+B1.sum : ℤ)=(gw : ℤ) - (gv : ℤ)) ∨
   (_f Lc r=_d Lc r ∧
     (sc0+_d Lc r : ℤ) - (sb0+_f Lb k : ℤ)=0 ∧
     (_f Lb k=_d Lb k ∨
       (sc0+_f Lc r : ℤ) - (sb0+_d Lb k : ℤ)≤ -((gv : ℤ) - 1))):=by
 set b_lo:=_f Lb k;set b_hi:=_d Lb k;set c_lo:=_f Lc r;set c_hi:=_d Lc r;have hb_le:b_lo≤ b_hi:=_ab hLb_s hk;have hc_le:c_lo≤ c_hi:=_ab hLc_s hr;have hgapB:_bj (gw - 3) Lb:=_aM hLb_s hLb_bd;have hgapC:_bj (gv - 3) Lc:=_aM hLc_s hLc_bd

 rcases _ao hk with ⟨Bmin,BminR,hBmin_sp,hBmin_c,hBmin_s⟩;rcases _aD hk with ⟨Bmax,BmaxR,hBmax_sp,hBmax_c,hBmax_s⟩;rcases _ao hr with ⟨Cmin,CminR,hCmin_sp,hCmin_c,hCmin_s⟩;rcases _aD hr with ⟨Cmax,CmaxR,hCmax_sp,hCmax_c,hCmax_s⟩
 by_cases hL_ok:_O gw gv ((sc0+c_lo : ℤ) - (sb0+b_hi : ℤ))
 · exact Or.inl ⟨Bmax,BmaxR,Cmin,CminR,hBmax_sp,hCmin_sp,hBmax_c,hCmin_c,
     by rwa [hBmax_s,hCmin_s]⟩
 by_cases hU_ok:_O gw gv ((sc0+c_hi : ℤ) - (sb0+b_lo : ℤ))
 · exact Or.inl ⟨Bmin,BminR,Cmax,CmaxR,hBmin_sp,hCmax_sp,hBmin_c,hCmax_c,
     by rwa [hBmin_s,hCmax_s]⟩
 by_cases hMm_ok:_O gw gv ((sc0+c_lo : ℤ) - (sb0+b_lo : ℤ))
 · exact Or.inl ⟨Bmin,BminR,Cmin,CminR,hBmin_sp,hCmin_sp,hBmin_c,hCmin_c,
     by rwa [hBmin_s,hCmin_s]⟩
 by_cases hMx_ok:_O gw gv ((sc0+c_hi : ℤ) - (sb0+b_hi : ℤ))
 · exact Or.inl ⟨Bmax,BmaxR,Cmax,CmaxR,hBmax_sp,hCmax_sp,hBmax_c,hCmax_c,
     by rwa [hBmax_s,hCmax_s]⟩

 have hCsweep_neg : ∀ (sB : ℕ) (B1 B2:Multiset ℕ),
     (Lb:Multiset ℕ)=B1+B2→ B1.card=k→ B1.sum=sB →
     (sc0+c_lo : ℤ) - (sb0+sB : ℤ)≤ -1 →
     -((gv : ℤ) - 2)≤ (sc0+c_hi : ℤ) - (sb0+sB : ℤ) →
     ∃ B1' B2' C1 C2:Multiset ℕ,
       (Lb:Multiset ℕ)=B1'+B2'∧(Lc:Multiset ℕ)=C1+C2 ∧
       B1'.card=k∧C1.card=r ∧
       _O gw gv ((sc0+C1.sum : ℤ) - (sb0+B1'.sum : ℤ)):=by
   intro sB B1 B2 hsp hc hs hlo_neg hhi_neg
   have hge1:sc0+1≤ sb0+sB:=by clear * - hlo_neg;omega
   let Bw : ℕ := sb0+sB - sc0 - 1;let Aw : ℕ := sb0+sB - sc0 - (gv - 2)
   have hAB:Aw≤ Bw:=by clear * - hgv4;omega
   have hmin_le:c_lo≤ Bw:=by clear * - hlo_neg;omega
   have hmax_ge:Aw≤ c_hi:=by clear * - hhi_neg hgv4;omega
   have hstep:Aw≤ c_lo∨c_hi≤ Bw∨gv - 3≤ Bw - Aw+1:=by
     by_cases hbig:gv - 2≤ sb0+sB - sc0
     · exact Or.inr (Or.inr (by clear * - hbig hgv4 hge1;omega))
     · exact Or.inl (by clear * - hbig;omega)
   rcases _a8 hLc_s hgapC hr hAB hmin_le hmax_ge hstep with
     ⟨C1,C2,hCsp,hCc,hClo,hChi⟩
   refine ⟨B1,B2,C1,C2,hsp,hCsp,hc,hCc,?_⟩;rw [hs]
   refine ⟨?_,?_,?_,?_⟩ <;> (clear * - hClo hChi hgv4 hgvw hge1;omega)

 by_cases hMmin_neg:(sc0+c_lo : ℤ) - (sb0+b_lo : ℤ)≤ -1
 · exact Or.inl (hCsweep_neg b_lo Bmin BminR hBmin_sp hBmin_c hBmin_s hMmin_neg hU_ge)
 have hMmin_nn:0≤ (sc0+c_lo : ℤ) - (sb0+b_lo : ℤ):=by clear * - hMmin_neg;omega

 by_cases hL_neg:(sc0+c_lo : ℤ) - (sb0+b_hi : ℤ)≤ -1
 · by_cases hMmax_ge : -((gv : ℤ) - 2)≤ (sc0+c_hi : ℤ) - (sb0+b_hi : ℤ)
   · exact Or.inl (hCsweep_neg b_hi Bmax BmaxR hBmax_sp hBmax_c hBmax_s hL_neg hMmax_ge)
   have hMmax_lt:(sc0+c_hi : ℤ) - (sb0+b_hi : ℤ)≤ -((gv : ℤ) - 1):=by
     clear * - hMmax_ge;omega
   have hb_lt:b_lo < b_hi:=by clear * - hMmin_nn hL_neg;omega

   by_cases hc_lt:c_lo < c_hi
   ·
     have hMmin_cases:(sc0+c_lo : ℤ) - (sb0+b_lo : ℤ)=0 ∨
         (gv < gw∧(sc0+c_lo : ℤ) - (sb0+b_lo : ℤ)=(gw : ℤ) - (gv : ℤ)) ∨
         (gw : ℤ) - 1≤ (sc0+c_lo : ℤ) - (sb0+b_lo : ℤ):=by
       unfold _O at hMm_ok
       clear * - hMm_ok hMmin_nn hgv4 hgvw;omega
     rcases hMmin_cases with hMm0 | ⟨hgv_lt,hMmdiff⟩ | hMmbig
     ·
       rcases _an hLc_s hgapC hr hc_lt with ⟨C1,C2,hCsp,hCc,hClo,hChi⟩
       by_cases hC1_ne:(sc0+C1.sum : ℤ) - (sb0+b_lo : ℤ)≠ (gw : ℤ) - (gv : ℤ)
       · refine Or.inl ⟨Bmin,BminR,C1,C2,hBmin_sp,hCsp,hBmin_c,hCc,?_⟩;rw [hBmin_s]
         refine ⟨?_,?_,?_,hC1_ne⟩ <;> (clear * - hMm0 hClo hChi hgv4 hgvw;omega)
       have hC1_eq:(sc0+C1.sum : ℤ) - (sb0+b_lo : ℤ)=(gw : ℤ) - (gv : ℤ):=by
         clear * - hC1_ne;omega
       rcases _an hLb_s hgapB hk hb_lt with ⟨B1,B2,hBsp,hBc,hBlo,hBhi⟩
       by_cases hB1_ok:B1.sum≤ b_lo+(gv - 2)
       · refine Or.inl ⟨B1,B2,Cmin,CminR,hBsp,hCmin_sp,hBc,hCmin_c,?_⟩;rw [hCmin_s]
         refine ⟨?_,?_,?_,?_⟩ <;> (clear * - hMm0 hBlo hB1_ok hgv4 hgvw;omega)
       ·
         refine Or.inl ⟨B1,B2,C1,C2,hBsp,hCsp,hBc,hCc,?_⟩
         refine ⟨?_,?_,?_,?_⟩ <;> (clear * - hMm0 hC1_eq hClo hChi hBlo hBhi hB1_ok hgv4 hgvw;omega)
     ·
       rcases _an hLc_s hgapC hr hc_lt with ⟨C1,C2,hCsp,hCc,hClo,hChi⟩;refine Or.inl ⟨Bmin,BminR,C1,C2,hBmin_sp,hCsp,hBmin_c,hCc,?_⟩;rw [hBmin_s]
       refine ⟨?_,?_,?_,?_⟩ <;> (clear * - hgv_lt hMmdiff hClo hChi hgv4 hgvw;omega)
     ·
       have hge_w:sb0+(gw - 2)≤ sc0+c_lo:=by clear * - hMmbig hgv4 hgvw;omega
       let Aw : ℕ := sc0+c_lo - sb0 - (gw - 2);let Bw : ℕ := sc0+c_lo - sb0 - 1
       have hAB:Aw≤ Bw:=by clear * - hgv4 hgvw;omega
       have hmin_le:b_lo≤ Bw:=by clear * - hMmbig hgv4 hgvw;omega
       have hmax_ge:Aw≤ b_hi:=by clear * - hL_neg hgv4 hgvw;omega
       have hstep:Aw≤ b_lo∨b_hi≤ Bw∨gw - 3≤ Bw - Aw+1:=by
         by_cases hbig:gw - 2≤ sc0+c_lo - sb0
         · exact Or.inr (Or.inr (by clear * - hbig hgv4 hgvw;omega))
         · exact Or.inl (by clear * - hbig;omega)
       rcases _a8 hLb_s hgapB hk hAB hmin_le hmax_ge hstep with
         ⟨B1,B2,hBsp,hBc,hBlo,hBhi⟩
       by_cases hne_diff:(sc0+c_lo : ℤ) - (sb0+B1.sum : ℤ)≠ (gw : ℤ) - (gv : ℤ)
       · refine Or.inl ⟨B1,B2,Cmin,CminR,hBsp,hCmin_sp,hBc,hCmin_c,?_⟩;rw [hCmin_s]
         refine ⟨?_,?_,?_,hne_diff⟩ <;> (clear * - hBlo hBhi hgv4 hgvw hge_w;omega)
       · have heq_diff:(sc0+c_lo : ℤ) - (sb0+B1.sum : ℤ)=(gw : ℤ) - (gv : ℤ):=by
           clear * - hne_diff;omega
         rcases _an hLc_s hgapC hr hc_lt with ⟨C1,C2,hCsp,hCc,hClo,hChi⟩;refine Or.inl ⟨B1,B2,C1,C2,hBsp,hCsp,hBc,hCc,?_⟩
         refine ⟨?_,?_,?_,?_⟩ <;> (clear * - heq_diff hClo hChi hgv4 hgvw;omega)
   ·
     have hc_eq:c_lo=c_hi:=by clear * - hc_le hc_lt;omega
     have hU_cases:(sc0+c_hi : ℤ) - (sb0+b_lo : ℤ)=0 ∨
         (gv < gw∧(sc0+c_hi : ℤ) - (sb0+b_lo : ℤ)=(gw : ℤ) - (gv : ℤ)) ∨
         (gw : ℤ) - 1≤ (sc0+c_hi : ℤ) - (sb0+b_lo : ℤ):=by
       unfold _O at hU_ok
       clear * - hU_ok hMmin_nn hc_eq hgv4 hgvw;omega
     rcases hU_cases with hU0 | ⟨hgv_lt,hUdiff⟩ | hUbig
     · exact Or.inr (Or.inr ⟨hc_eq,hU0,Or.inr (by clear * - hMmax_lt hc_eq;omega)⟩)
     · exact Or.inr (Or.inl ⟨hgv_lt,Or.inl hc_eq,Bmin,BminR,Cmax,CmaxR,
         hBmin_sp,hCmax_sp,hBmin_c,hCmax_c,by rw [hBmin_s,hCmax_s];exact hUdiff⟩)
     ·
       have hge_w:sb0+(gw - 2)≤ sc0+c_lo:=by clear * - hUbig hc_eq hgv4 hgvw;omega
       let Aw : ℕ := sc0+c_lo - sb0 - (gw - 2);let Bw : ℕ := sc0+c_lo - sb0 - 1
       have hAB:Aw≤ Bw:=by clear * - hgv4 hgvw;omega
       have hmin_le:b_lo≤ Bw:=by clear * - hUbig hc_eq hgv4 hgvw;omega
       have hmax_ge:Aw≤ b_hi:=by clear * - hL_neg hgv4 hgvw;omega
       have hstep:Aw≤ b_lo∨b_hi≤ Bw∨gw - 3≤ Bw - Aw+1:=by
         by_cases hbig:gw - 2≤ sc0+c_lo - sb0
         · exact Or.inr (Or.inr (by clear * - hbig hgv4 hgvw;omega))
         · exact Or.inl (by clear * - hbig;omega)
       rcases _a8 hLb_s hgapB hk hAB hmin_le hmax_ge hstep with
         ⟨B1,B2,hBsp,hBc,hBlo,hBhi⟩
       by_cases hne_diff:(sc0+c_lo : ℤ) - (sb0+B1.sum : ℤ)≠ (gw : ℤ) - (gv : ℤ)
       · refine Or.inl ⟨B1,B2,Cmin,CminR,hBsp,hCmin_sp,hBc,hCmin_c,?_⟩;rw [hCmin_s]
         refine ⟨?_,?_,?_,hne_diff⟩ <;> (clear * - hBlo hBhi hgv4 hgvw hge_w;omega)
       · have heq_diff:(sc0+c_lo : ℤ) - (sb0+B1.sum : ℤ)=(gw : ℤ) - (gv : ℤ):=by
           clear * - hne_diff;omega
         have hgv_lt:gv < gw:=by clear * - heq_diff hBhi hge_w hgv4 hgvw;omega
         exact Or.inr (Or.inl ⟨hgv_lt,Or.inl hc_eq,B1,B2,Cmin,CminR,
           hBsp,hCmin_sp,hBc,hCmin_c,by rw [hCmin_s];exact heq_diff⟩)
 ·
   have hL_cases:(sc0+c_lo : ℤ) - (sb0+b_hi : ℤ)=0 ∨
       (gv < gw∧(sc0+c_lo : ℤ) - (sb0+b_hi : ℤ)=(gw : ℤ) - (gv : ℤ)):=by
     unfold _O at hL_ok
     clear * - hL_ok hL_neg hL_le hgv4 hgvw;omega
   rcases hL_cases with hL0 | ⟨hgv_lt,hLdiff⟩
   · by_cases hc_lt:c_lo < c_hi
     · rcases _an hLc_s hgapC hr hc_lt with ⟨C1,C2,hCsp,hCc,hClo,hChi⟩
       by_cases hC1_ne:(sc0+C1.sum : ℤ) - (sb0+b_hi : ℤ)≠ (gw : ℤ) - (gv : ℤ)
       · refine Or.inl ⟨Bmax,BmaxR,C1,C2,hBmax_sp,hCsp,hBmax_c,hCc,?_⟩;rw [hBmax_s]
         refine ⟨?_,?_,?_,hC1_ne⟩ <;> (clear * - hL0 hClo hChi hgv4 hgvw;omega)
       have hC1_eq:(sc0+C1.sum : ℤ) - (sb0+b_hi : ℤ)=(gw : ℤ) - (gv : ℤ):=by
         clear * - hC1_ne;omega
       by_cases hb_lt:b_lo < b_hi
       · rcases _aT hLb_s hgapB hk hb_lt with ⟨B1,B2,hBsp,hBc,hBlo,hBhi⟩
         by_cases hB1_ne:(sc0+c_lo : ℤ) - (sb0+B1.sum : ℤ)≠ (gw : ℤ) - (gv : ℤ)
         · refine Or.inl ⟨B1,B2,Cmin,CminR,hBsp,hCmin_sp,hBc,hCmin_c,?_⟩;rw [hCmin_s]
           refine ⟨?_,?_,?_,hB1_ne⟩ <;> (clear * - hL0 hBlo hBhi hgv4 hgvw;omega)
         have hB1_eq:(sc0+c_lo : ℤ) - (sb0+B1.sum : ℤ)=(gw : ℤ) - (gv : ℤ):=by
           clear * - hB1_ne;omega

         refine Or.inl ⟨B1,B2,C1,C2,hBsp,hCsp,hBc,hCc,?_⟩
         refine ⟨?_,?_,?_,?_⟩ <;>
           (clear * - hL0 hC1_eq hB1_eq hClo hChi hBlo hBhi hgv4 hgvw;omega)
       · have hb_eq:b_lo=b_hi:=by clear * - hb_le hb_lt;omega
         have hgv_lt:gv < gw:=by clear * - hL0 hC1_eq hClo;omega
         exact Or.inr (Or.inl ⟨hgv_lt,Or.inr hb_eq,Bmax,BmaxR,C1,C2,
           hBmax_sp,hCsp,hBmax_c,hCc,by rw [hBmax_s];exact hC1_eq⟩)
     · have hc_eq:c_lo=c_hi:=by clear * - hc_le hc_lt;omega
       by_cases hb_lt:b_lo < b_hi
       · rcases _aT hLb_s hgapB hk hb_lt with ⟨B1,B2,hBsp,hBc,hBlo,hBhi⟩
         by_cases hB1_ne:(sc0+c_lo : ℤ) - (sb0+B1.sum : ℤ)≠ (gw : ℤ) - (gv : ℤ)
         · refine Or.inl ⟨B1,B2,Cmin,CminR,hBsp,hCmin_sp,hBc,hCmin_c,?_⟩;rw [hCmin_s]
           refine ⟨?_,?_,?_,hB1_ne⟩ <;> (clear * - hL0 hBlo hBhi hgv4 hgvw;omega)
         have hB1_eq:(sc0+c_lo : ℤ) - (sb0+B1.sum : ℤ)=(gw : ℤ) - (gv : ℤ):=by
           clear * - hB1_ne;omega
         have hgv_lt:gv < gw:=by clear * - hL0 hB1_eq hBhi;omega
         exact Or.inr (Or.inl ⟨hgv_lt,Or.inl hc_eq,B1,B2,Cmin,CminR,
           hBsp,hCmin_sp,hBc,hCmin_c,by rw [hCmin_s];exact hB1_eq⟩)
       · have hb_eq:b_lo=b_hi:=by clear * - hb_le hb_lt;omega
         exact Or.inr (Or.inr ⟨hc_eq,by clear * - hL0 hc_eq hb_eq;omega,Or.inl hb_eq⟩)
   ·
     by_cases hc_lt:c_lo < c_hi
     · rcases _an hLc_s hgapC hr hc_lt with ⟨C1,C2,hCsp,hCc,hClo,hChi⟩;refine Or.inl ⟨Bmax,BmaxR,C1,C2,hBmax_sp,hCsp,hBmax_c,hCc,?_⟩;rw [hBmax_s]
       refine ⟨?_,?_,?_,?_⟩ <;> (clear * - hgv_lt hLdiff hClo hChi hgv4 hgvw;omega)
     · have hc_eq:c_lo=c_hi:=by clear * - hc_le hc_lt;omega
       exact Or.inr (Or.inl ⟨hgv_lt,Or.inl hc_eq,Bmax,BmaxR,Cmin,CminR,
         hBmax_sp,hCmin_sp,hBmax_c,hCmin_c,by rw [hBmax_s,hCmin_s];exact hLdiff⟩)

private lemma _aQ {d w1 : ℕ} {br cr:Multiset ℕ}
   (hw1:1≤ w1) (hcr_ne:cr≠ 0)
   (hbr_pos : ∀ x ∈ br,0 < x) (hcr_pos : ∀ y ∈ cr,0 < y)
   (hbsum:w1+br.sum=d) (hcsum:cr.sum=d)
   (hgn:(w1::ₘ(br+cr)).gcd ∉ br+cr) :
   _e d (w1::ₘbr) cr:=by
 have hw_pos : ∀ x ∈ w1::ₘbr,0 < x:=fun x hx => by
   rcases mem_cons.mp hx with rfl | h
   · clear * - hw1;omega
   · exact hbr_pos x h
 apply _v ((w1::ₘbr).card+cr.card) rfl cons_ne_zero
   hcr_ne hw_pos hcr_pos (by rw [sum_cons];exact hbsum) hcsum
 rw [cons_add];set g:=(w1::ₘ(br+cr)).gcd
 have hge2g : ∀ x ∈ br+cr,2 * g≤ x:=by
   intro x hx
   have hpos:0 < x:=by
     rcases mem_add.mp hx with h | h
     · exact hbr_pos x h
     · exact hcr_pos x h
   have hdvd:g ∣ x:=gcd_dvd (mem_cons_of_mem hx);have hxne:x≠ g:=fun heq => hgn (heq ▸ hx);rcases hdvd with ⟨k,rfl⟩
   have hk2:2≤ k:=by
     by_contra hlt;have hk01:k=0∨k=1:=by clear * - hlt;omega
     rcases hk01 with rfl | rfl
     · simp at hpos
     · simp at hxne
   exact le_trans (by rw [mul_comm]) (Nat.mul_le_mul_left g hk2)
 have hsb:2 * g * br.card≤ br.sum :=
   _g (fun x hx => hge2g x (mem_add.mpr (Or.inl hx)))
 have hsc:2 * g * cr.card≤ cr.sum :=
   _g (fun y hy => hge2g y (mem_add.mpr (Or.inr hy)))
 have hcard:(w1::ₘbr).card+cr.card - 1=br.card+cr.card:=by
   rw [card_cons];clear * -;omega
 rw [hcard]
 have htot:2 * (g * (br.card+cr.card))≤ br.sum+cr.sum:=by
   have:2 * (g * (br.card+cr.card))=2 * g * br.card+2 * g * cr.card:=by ring
   clear * - this hsb hsc;omega
 clear * - htot hbsum hcsum hw1;omega

private lemma _a6 {M S:Multiset ℕ} {a b : ℕ}
   (ha:a ∈ S) (hb:b ∈ S) (hle:S≤ M) (hnd:NoDivIn M a b) (k : ℕ) :
   (k::ₘS).gcd ∉ S:=by
 intro hmem;have hgM:(k::ₘS).gcd ∈ M:=mem_of_le hle hmem;have hga:(k::ₘS).gcd ∣ a:=gcd_dvd (mem_cons_of_mem ha);have hgb:(k::ₘS).gcd ∣ b:=gcd_dvd (mem_cons_of_mem hb);exact hnd _ hgM ⟨hga,hgb⟩

private lemma _bE {d w1 a b : ℕ} {M br cr:Multiset ℕ}
   (hw1:1≤ w1) (hcr_ne:cr≠ 0)
   (hbr_pos : ∀ x ∈ br,0 < x) (hcr_pos : ∀ y ∈ cr,0 < y)
   (hbsum:w1+br.sum=d) (hcsum:cr.sum=d)
   (ha:a ∈ br+cr) (hb:b ∈ br+cr) (hle:br+cr≤ M) (hnd:NoDivIn M a b) :
   _e d (w1::ₘbr) cr :=
 _aQ hw1 hcr_ne hbr_pos hcr_pos hbsum hcsum
   (_a6 ha hb hle hnd w1)

private lemma _ae {d p q s gw gv : ℕ} {B C B1 B2 C1 C2:Multiset ℕ}
   (hgv3:3≤ gv) (hgvw:gv≤ gw)
   (hB_eq:B=gw::ₘ(B1+B2)) (hC_eq:C=gv::ₘ(C1+C2))
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hpq_s:p+q+s=d)
   (hcards:(B1.card+C1.card+1=p∧B2.card+C2.card+1=q) ∨
     (B1.card+C1.card+1=q∧B2.card+C2.card+1=p))
   (hB_ge2 : ∀ x ∈ B,2≤ x) (hC_ge2 : ∀ y ∈ C,2≤ y)
   (hDelta:_O gw gv ((C1.sum : ℤ) - (B1.sum : ℤ)))
   (hT1_ok:B1=0∨C1=0 ∨
     ((Int.natAbs ((C1.sum : ℤ) - (B1.sum : ℤ)))::ₘ(B1+C1)).gcd ∉ B1+C1)
   (hT2_ok:B2=0∨C2=0 ∨
     ((Int.natAbs (((gw : ℤ) - (gv : ℤ)) - ((C1.sum : ℤ) - (B1.sum : ℤ))))::ₘ(B2+C2)).gcd ∉
       B2+C2) :
   _p d p q s B C:=by
 have hB1_2 : ∀ x ∈ B1,2≤ x:=fun x hx =>
   hB_ge2 x (by rw [hB_eq];exact mem_cons_of_mem (mem_add.mpr (Or.inl hx)))
 have hB2_2 : ∀ x ∈ B2,2≤ x:=fun x hx =>
   hB_ge2 x (by rw [hB_eq];exact mem_cons_of_mem (mem_add.mpr (Or.inr hx)))
 have hC1_2 : ∀ y ∈ C1,2≤ y:=fun y hy =>
   hC_ge2 y (by rw [hC_eq];exact mem_cons_of_mem (mem_add.mpr (Or.inl hy)))
 have hC2_2 : ∀ y ∈ C2,2≤ y:=fun y hy =>
   hC_ge2 y (by rw [hC_eq];exact mem_cons_of_mem (mem_add.mpr (Or.inr hy)))
 have hB1_pos : ∀ x ∈ B1,0 < x:=fun x hx => by have:=hB1_2 x hx;clear * - this;omega
 have hB2_pos : ∀ x ∈ B2,0 < x:=fun x hx => by have:=hB2_2 x hx;clear * - this;omega
 have hC1_pos : ∀ y ∈ C1,0 < y:=fun y hy => by have:=hC1_2 y hy;clear * - this;omega
 have hC2_pos : ∀ y ∈ C2,0 < y:=fun y hy => by have:=hC2_2 y hy;clear * - this;omega
 have hBs:gw+B1.sum+B2.sum=d:=by
   have:=congrArg Multiset.sum hB_eq;rw [hB_sum,sum_cons,sum_add] at this;clear * - this;omega
 have hCs:gv+C1.sum+C2.sum=d:=by
   have:=congrArg Multiset.sum hC_eq;rw [hC_sum,sum_cons,sum_add] at this;clear * - this;omega
 rcases hDelta with ⟨hDlo,hDhi,hD0,hDdiff⟩;let w1 : ℕ := if B1.sum < C1.sum then 1+(C1.sum - B1.sum) else 1;let v1 : ℕ := if B1.sum < C1.sum then 1 else 1+(B1.sum - C1.sum);let w2 : ℕ := gw - w1;let v2 : ℕ := gv - v1
 have hw1_ge:1≤ w1:=by dsimp [w1];split_ifs <;> omega
 have hv1_ge:1≤ v1:=by dsimp [v1];split_ifs <;> omega
 have hw1_lt:w1 < gw:=by dsimp [w1];split_ifs with hlt <;> (clear * - hDhi hgv3 hgvw hlt;omega)
 have hv1_lt:v1 < gv:=by dsimp [v1];split_ifs with hlt <;> (clear * - hDlo hgv3 hgvw hlt;omega)
 have hw2_ge:1≤ w2:=by clear * - hw1_lt;omega
 have hv2_ge:1≤ v2:=by clear * - hv1_lt;omega
 have hgw_eq:w1+w2=gw:=by clear * - hw1_lt;dsimp [w2];omega
 have hgv_eq:v1+v2=gv:=by clear * - hv1_lt;dsimp [v2];omega
 have hbal1:w1+B1.sum=v1+C1.sum:=by dsimp [w1,v1];split_ifs <;> omega
 have hbal2:w2+B2.sum=v2+C2.sum:=by clear * - hbal1 hBs hCs hgw_eq hgv_eq;omega
 have hne1:w1≠ v1:=by dsimp [w1,v1];split_ifs with hlt <;> (clear * - hD0 hlt;omega)
 have hne2:w2≠ v2:=by
   have:(w2 : ℤ) - (v2 : ℤ)=((gw : ℤ) - (gv : ℤ)) - ((C1.sum : ℤ) - (B1.sum : ℤ)):=by
     clear * - hbal1 hgw_eq hgv_eq;omega
   clear * - this hDdiff;omega
 have habs1:Int.natAbs ((w1 : ℤ) - (v1 : ℤ))=Int.natAbs ((C1.sum : ℤ) - (B1.sum : ℤ)):=by
   have:(w1 : ℤ) - (v1 : ℤ)=(C1.sum : ℤ) - (B1.sum : ℤ):=by clear * - hbal1;omega
   rw [this]
 have habs2:Int.natAbs ((w2 : ℤ) - (v2 : ℤ)) =
     Int.natAbs (((gw : ℤ) - (gv : ℤ)) - ((C1.sum : ℤ) - (B1.sum : ℤ))):=by
   have:(w2 : ℤ) - (v2 : ℤ)=((gw : ℤ) - (gv : ℤ)) - ((C1.sum : ℤ) - (B1.sum : ℤ)):=by
     clear * - hbal1 hgw_eq hgv_eq;omega
   rw [this]
 have ht1:_b (w1+B1.sum) (w1::ₘB1) (v1::ₘC1) w1 v1:=by
   by_cases hB1_0:B1=0
   · subst hB1_0;simp only [sum_zero,add_zero] at hbal1 ⊢;exact _C hv1_ge hC1_pos hbal1.symm
   · by_cases hC1_0:C1=0
     · subst hC1_0;simp only [sum_zero,add_zero] at hbal1 ⊢;exact _X hbal1.symm (_ay (_C hw1_ge hB1_pos hbal1))
     · rcases hT1_ok with h0 | h0 | hgn1
       · exact absurd h0 hB1_0
       · exact absurd h0 hC1_0
       · exact _G hw1_ge hv1_ge hne1 hB1_0 hC1_0 hB1_pos hC1_pos
           rfl hbal1.symm (by rwa [habs1])
 have ht2:_b (w2+B2.sum) (w2::ₘB2) (v2::ₘC2) w2 v2:=by
   by_cases hB2_0:B2=0
   · subst hB2_0;simp only [sum_zero,add_zero] at hbal2 ⊢;exact _C hv2_ge hC2_pos hbal2.symm
   · by_cases hC2_0:C2=0
     · subst hC2_0;simp only [sum_zero,add_zero] at hbal2 ⊢;exact _X hbal2.symm (_ay (_C hw2_ge hB2_pos hbal2))
     · rcases hT2_ok with h0 | h0 | hgn2
       · exact absurd h0 hB2_0
       · exact absurd h0 hC2_0
       · exact _G hw2_ge hv2_ge hne2 hB2_0 hC2_0 hB2_pos hC2_pos
           rfl hbal2.symm (by rwa [habs2])
 exact _ak (by rw [hgw_eq];exact hB_eq) (by rw [hgv_eq];exact hC_eq)
   (by clear * - hBs hgw_eq;omega) hpq_s hcards
   (_a4 hw1_ge hv1_ge hB1_2 hC1_2 rfl hbal1.symm)
   (_a4 hw2_ge hv2_ge hB2_2 hC2_2 rfl hbal2.symm) ht1 ht2

private lemma _bt {gw gv k r sb0 sc0 : ℕ} {Lb Lc:List ℕ}
   (hgv3:3≤ gv) (hgvw:gv≤ gw)
   (hLb_s:Lb.Pairwise (· ≤ ·)) (hLc_s:Lc.Pairwise (· ≤ ·))
   (hLb_bd : ∀ x ∈ Lb,3≤ x∧x≤ gw) (hLc_bd : ∀ y ∈ Lc,3≤ y∧y≤ gv)
   (hk:k≤ Lb.length) (hr:r≤ Lc.length)
   (hL_le:(sc0+_f Lc r : ℤ) - (sb0+_d Lb k : ℤ)≤ (gw : ℤ) - 2)
   (hU_ge : -((gv : ℤ) - 2)≤ (sc0+_d Lc r : ℤ) - (sb0+_f Lb k : ℤ)) :
   (∃ B1 B2 C1 C2:Multiset ℕ,
     (Lb:Multiset ℕ)=B1+B2∧(Lc:Multiset ℕ)=C1+C2 ∧
     B1.card=k∧C1.card=r ∧
     _O gw gv ((sc0+C1.sum : ℤ) - (sb0+B1.sum : ℤ))) ∨
   (gv < gw∧(_f Lc r=_d Lc r∨_f Lb k=_d Lb k) ∧
     ∃ B1 B2 C1 C2:Multiset ℕ,
       (Lb:Multiset ℕ)=B1+B2∧(Lc:Multiset ℕ)=C1+C2 ∧
       B1.card=k∧C1.card=r ∧
       (sc0+C1.sum : ℤ) - (sb0+B1.sum : ℤ)=(gw : ℤ) - (gv : ℤ)) ∨
   (_f Lc r=_d Lc r ∧
     (sc0+_d Lc r : ℤ) - (sb0+_f Lb k : ℤ)=0 ∧
     (_f Lb k=_d Lb k ∨
       (sc0+_f Lc r : ℤ) - (sb0+_d Lb k : ℤ)≤ -((gv : ℤ) - 1))):=by
 by_cases hgv4:4≤ gv
 · exact _bM hgv4 hgvw hLb_s hLc_s hLb_bd hLc_bd hk hr hL_le hU_ge
 have hgv_eq3:gv=3:=by clear * - hgv3 hgv4;omega
 have hall3 : ∀ y ∈ Lc,y=3:=fun y hy => by have:=hLc_bd y hy;clear * - this hgv_eq3;omega
 have hc_eq:_f Lc r=_d Lc r:=by
   rw [_N hall3 hr,_M hall3 hr]
 set b_lo:=_f Lb k;set b_hi:=_d Lb k;set c_lo:=_f Lc r;have hb_le:b_lo≤ b_hi:=_ab hLb_s hk;have hgapB:_bj (gw - 3) Lb:=_aM hLb_s hLb_bd;rcases _ao hk with ⟨Bmin,BminR,hBmin_sp,hBmin_c,hBmin_s⟩;rcases _aD hk with ⟨Bmax,BmaxR,hBmax_sp,hBmax_c,hBmax_s⟩;rcases _ao hr with ⟨Cmin,CminR,hCmin_sp,hCmin_c,hCmin_s⟩
 by_cases hL_ok:_O gw gv ((sc0+c_lo : ℤ) - (sb0+b_hi : ℤ))
 · exact Or.inl ⟨Bmax,BmaxR,Cmin,CminR,hBmax_sp,hCmin_sp,hBmax_c,hCmin_c,by rwa [hBmax_s,hCmin_s]⟩
 by_cases hU_ok:_O gw gv ((sc0+c_lo : ℤ) - (sb0+b_lo : ℤ))
 · exact Or.inl ⟨Bmin,BminR,Cmin,CminR,hBmin_sp,hCmin_sp,hBmin_c,hCmin_c,by rwa [hBmin_s,hCmin_s]⟩
 have hU_ge' : -((gv : ℤ) - 2)≤ (sc0+c_lo : ℤ) - (sb0+b_lo : ℤ):=by
   rw [show c_lo=_d Lc r from hc_eq];exact hU_ge
 have hU_cases:(sc0+c_lo : ℤ) - (sb0+b_lo : ℤ)=0 ∨
     (gv < gw∧(sc0+c_lo : ℤ) - (sb0+b_lo : ℤ)=(gw : ℤ) - (gv : ℤ)) ∨
     (gw : ℤ) - 1≤ (sc0+c_lo : ℤ) - (sb0+b_lo : ℤ):=by
   unfold _O at hU_ok;clear * - hU_ok hU_ge' hgv3 hgvw;omega
 rcases hU_cases with hU0 | ⟨hgv_lt,hUdiff⟩ | hUbig
 · have hL_or:b_lo=b_hi∨(sc0+c_lo : ℤ) - (sb0+b_hi : ℤ)≤ -((gv : ℤ) - 1):=by
     by_cases heq:b_lo=b_hi
     · exact Or.inl heq
     · right;unfold _O at hL_ok;clear * - hL_ok hU0 hb_le heq hgv_eq3 hgvw;omega
   exact Or.inr (Or.inr ⟨hc_eq,by rw [← hc_eq];exact hU0,hL_or⟩)
 · exact Or.inr (Or.inl ⟨hgv_lt,Or.inl hc_eq,Bmin,BminR,Cmin,CminR,
     hBmin_sp,hCmin_sp,hBmin_c,hCmin_c,by rw [hBmin_s,hCmin_s];exact hUdiff⟩)
 · by_cases hL_neg:(sc0+c_lo : ℤ) - (sb0+b_hi : ℤ)≤ -1
   · have hge_w:sb0+(gw - 2)≤ sc0+c_lo:=by clear * - hUbig hgv3 hgvw;omega
     let Aw : ℕ := sc0+c_lo - sb0 - (gw - 2);let Bw : ℕ := sc0+c_lo - sb0 - 1
     have hAB:Aw≤ Bw:=by clear * - hgv3 hgvw;omega
     have hmin_le:b_lo≤ Bw:=by clear * - hUbig hgv3 hgvw;omega
     have hmax_ge:Aw≤ b_hi:=by clear * - hL_neg hgv3 hgvw;omega
     have hstep:Aw≤ b_lo∨b_hi≤ Bw∨gw - 3≤ Bw - Aw+1:=by
       by_cases hbig:gw - 2≤ sc0+c_lo - sb0
       · exact Or.inr (Or.inr (by clear * - hbig hgv3 hgvw;omega))
       · exact Or.inl (by clear * - hbig;omega)
     rcases _a8 hLb_s hgapB hk hAB hmin_le hmax_ge hstep with
       ⟨B1,B2,hBsp,hBc,hBlo,hBhi⟩
     by_cases hne_diff:(sc0+c_lo : ℤ) - (sb0+B1.sum : ℤ)≠ (gw : ℤ) - (gv : ℤ)
     · refine Or.inl ⟨B1,B2,Cmin,CminR,hBsp,hCmin_sp,hBc,hCmin_c,?_⟩
       rw [hCmin_s];refine ⟨?_,?_,?_,hne_diff⟩ <;> (clear * - hBlo hBhi hgv3 hgvw hge_w;omega)
     · have heq_diff:(sc0+c_lo : ℤ) - (sb0+B1.sum : ℤ)=(gw : ℤ) - (gv : ℤ):=by
         clear * - hne_diff;omega
       have hgv_lt:gv < gw:=by clear * - heq_diff hBhi hge_w hgv3 hgvw;omega
       exact Or.inr (Or.inl ⟨hgv_lt,Or.inl hc_eq,B1,B2,Cmin,CminR,
         hBsp,hCmin_sp,hBc,hCmin_c,by rw [hCmin_s];exact heq_diff⟩)
   · have hL_cases:(sc0+c_lo : ℤ) - (sb0+b_hi : ℤ)=0 ∨
         (gv < gw∧(sc0+c_lo : ℤ) - (sb0+b_hi : ℤ)=(gw : ℤ) - (gv : ℤ)):=by
       unfold _O at hL_ok;clear * - hL_ok hL_neg hL_le hgv3 hgvw;omega
     rcases hL_cases with hL0 | ⟨hgv_lt,hLdiff⟩
     · have hb_lt:b_lo < b_hi:=by clear * - hUbig hL0 hgv3 hgvw;omega
       rcases _aT hLb_s hgapB hk hb_lt with ⟨B1,B2,hBsp,hBc,hBlo,hBhi⟩
       by_cases hne_diff:(sc0+c_lo : ℤ) - (sb0+B1.sum : ℤ)≠ (gw : ℤ) - (gv : ℤ)
       · refine Or.inl ⟨B1,B2,Cmin,CminR,hBsp,hCmin_sp,hBc,hCmin_c,?_⟩
         rw [hCmin_s];refine ⟨?_,?_,?_,hne_diff⟩ <;> (clear * - hL0 hBlo hBhi hgv3 hgvw;omega)
       · have heq_diff:(sc0+c_lo : ℤ) - (sb0+B1.sum : ℤ)=(gw : ℤ) - (gv : ℤ):=by
           clear * - hne_diff;omega
         have hgv_lt:gv < gw:=by clear * - hL0 heq_diff hBhi;omega
         exact Or.inr (Or.inl ⟨hgv_lt,Or.inl hc_eq,B1,B2,Cmin,CminR,
           hBsp,hCmin_sp,hBc,hCmin_c,by rw [hCmin_s];exact heq_diff⟩)
     · exact Or.inr (Or.inl ⟨hgv_lt,Or.inl hc_eq,Bmax,BmaxR,Cmin,CminR,
         hBmax_sp,hCmin_sp,hBmax_c,hCmin_c,by rw [hBmax_s,hCmin_s];exact hLdiff⟩)

private lemma _bZ {gw gv r1 r2 : ℕ} {B_tie C_tie:Multiset ℕ}
   (hgv3:3≤ gv) (hgv_lt:gv < gw)
   (hB_ne:B_tie≠ 0) (hC_ne:C_tie≠ 0)
   (hB_bd : ∀ x ∈ B_tie,3≤ x∧x≤ gw) (hC_bd : ∀ y ∈ C_tie,3≤ y∧y≤ gv)
   (hsum_eq:B_tie.sum=C_tie.sum)
   (hr1:r1 ∈ B_tie+C_tie) (hr2:r2 ∈ B_tie+C_tie)
   (hnd:NoDivIn (B_tie+C_tie) r1 r2)
   (hcond:(∃ t ∈ B_tie+C_tie,t≤ gv - 2) ∨
     (∃ c0,∀ y ∈ C_tie,y=c0) ∨
     (∃ b0,b0≤ gv ∧ ∀ x ∈ B_tie,x=b0)) :
   ∃ t,1≤ t∧t+2≤ gv ∧
     _b (B_tie.sum+t+1) ((t+1)::ₘB_tie) ((t+1)::ₘC_tie) (t+1) (t+1):=by
 have hB_pos : ∀ x ∈ B_tie,0 < x:=fun x hx => by have:=(hB_bd x hx).1;clear * - this;omega
 have hC_pos : ∀ y ∈ C_tie,0 < y:=fun y hy => by have:=(hC_bd y hy).1;clear * - this;omega
 have hsum_pos:1≤ B_tie.sum:=by
   rcases exists_mem_of_ne_zero hB_ne with ⟨x,hx⟩;have hx3:=(hB_bd x hx).1;have hle:=single_le_sum (fun _ _ => Nat.zero_le _) x hx;clear * - hx3 hle;omega
 have hstar_of_le : ∀ t ∈ B_tie+C_tie,t≤ gv - 2 →
     ∃ t',1≤ t'∧t'+2≤ gv ∧
       _b (B_tie.sum+t'+1) ((t'+1)::ₘB_tie) ((t'+1)::ₘC_tie) (t'+1) (t'+1):=by
   intro t ht_mem ht_le
   have ht3:3≤ t:=by
     rcases mem_add.mp ht_mem with h | h
     · exact (hB_bd t h).1
     · exact (hC_bd t h).1
   have hmt:_e B_tie.sum B_tie C_tie :=
     _bc hB_ne hC_ne hB_pos hC_pos rfl hsum_eq.symm (by
       intro hg_mem;exact hnd _ hg_mem ⟨gcd_dvd hr1,gcd_dvd hr2⟩)
   refine ⟨t,by clear * - ht3;omega,by clear * - ht_le ht3;omega,?_⟩
   rcases mem_add.mp ht_mem with hB_t | hC_t
   · exact _bf (by clear * - ht3;omega) hsum_pos hB_t hmt
   · exact _ag (by clear * - ht3;omega) hsum_pos hC_t hmt
 rcases hcond with ⟨t,ht_mem,ht_le⟩ | ⟨c0,hC_const⟩ | ⟨b0,hb0_le,hB_const⟩
 · exact hstar_of_le t ht_mem ht_le
 · have hC_rep:C_tie=Multiset.replicate C_tie.card c0:=_j hC_const;rcases exists_mem_of_ne_zero hC_ne with ⟨y0,hy0⟩;have hc0_eq:y0=c0:=hC_const y0 hy0
   have hc0_bd:3≤ c0∧c0≤ gv:=by rw [← hc0_eq];exact hC_bd y0 hy0
   have hC_sum:B_tie.sum=C_tie.card * c0:=by
     rw [hsum_eq];nth_rw 1 [hC_rep];rw [sum_replicate,smul_eq_mul]
   by_cases hC2:2≤ C_tie.card
   · have hB2:2≤ B_tie.card:=by
       by_contra hlt
       have hB1:B_tie.card=1:=by
         have hpos:0 < B_tie.card:=card_pos.mpr hB_ne;clear * - hlt hpos;omega
       rcases card_eq_one.mp hB1 with ⟨b,hB_sing⟩
       have hb_eq:b=C_tie.card * c0:=by rw [← sum_singleton b,← hB_sing];exact hC_sum
       have hc0_dvd : ∀ u ∈ B_tie+C_tie,c0 ∣ u:=fun u hu => by
         rcases mem_add.mp hu with h | h
         · rw [hB_sing,mem_singleton] at h;rw [h,hb_eq];exact dvd_mul_left c0 _
         · rw [hC_const u h]
       exact hnd c0 (mem_add.mpr (Or.inr (hc0_eq ▸ hy0))) ⟨hc0_dvd r1 hr1,hc0_dvd r2 hr2⟩
     have htt_sym:=_as (w:=gv) (v:=gw) (b0:=c0) (A:=C_tie.card)
       (r1:=r1) (r2:=r2) (C2:=B_tie)
       hgv3 (by clear * - hgv_lt;omega) (by clear * - hgv3 hgv_lt;omega)
       (by clear * - hc0_bd;omega) hc0_bd.2 hC2 hB2
       (fun x hx => ⟨by have:=(hB_bd x hx).1;clear * - this;omega,(hB_bd x hx).2⟩)
       hC_sum
       (by rw [← hC_rep,add_comm];exact hr1) (by rw [← hC_rep,add_comm];exact hr2)
       (fun g _ hgr1 hgr2 hg_mem => by
         rw [← hC_rep,add_comm] at hg_mem;exact hnd g hg_mem ⟨hgr1,hgr2⟩)
     rcases htt_sym with ⟨t,ht1,ht_le,_,htt⟩
     refine ⟨t,ht1,by clear * - ht_le hgv3;omega,?_⟩
     exact _X (by rw [hC_sum]) (_ay (by rw [← hC_rep] at htt;exact htt))
   · have hC1:C_tie.card=1:=by
       have hpos:0 < C_tie.card:=card_pos.mpr hC_ne;clear * - hC2 hpos;omega
     have hBs:B_tie.sum=c0:=by rw [hC_sum,hC1,one_mul]
     have hB2:2≤ B_tie.card:=by
       by_contra hlt
       have hB1:B_tie.card=1:=by
         have hpos:0 < B_tie.card:=card_pos.mpr hB_ne;clear * - hlt hpos;omega
       rcases card_eq_one.mp hB1 with ⟨b,hB_sing⟩
       have hb_eq:b=c0:=by rw [← sum_singleton b,← hB_sing];exact hBs
       have hc0_dvd : ∀ u ∈ B_tie+C_tie,c0 ∣ u:=fun u hu => by
         rcases mem_add.mp hu with h | h
         · rw [hB_sing,mem_singleton] at h;rw [h,hb_eq]
         · rw [hC_const u h]
       exact hnd c0 (mem_add.mpr (Or.inr (hc0_eq ▸ hy0))) ⟨hc0_dvd r1 hr1,hc0_dvd r2 hr2⟩
     rcases exists_mem_of_ne_zero hB_ne with ⟨x,hx⟩
     have hx_er_ne:B_tie.erase x≠ 0:=fun h0 => by
       have:=congrArg Multiset.card h0;rw [card_erase_of_mem hx] at this;simp at this;clear * - this hB2;omega
     rcases exists_mem_of_ne_zero hx_er_ne with ⟨x',hx'⟩;have h3':=(hB_bd x' (mem_of_mem_erase hx')).1
     have hadd:x+x'≤ B_tie.sum:=by
       have hcons:B_tie=x::ₘB_tie.erase x:=(cons_erase hx).symm;have hs1:=congrArg Multiset.sum hcons;rw [sum_cons] at hs1;have hs2:=single_le_sum (fun _ _ => Nat.zero_le _) x' hx';clear * - hs1 hs2;omega
     exact hstar_of_le x (mem_add.mpr (Or.inl hx)) (by clear * - hadd h3' hBs hc0_bd;omega)
 · have hB_rep:B_tie=Multiset.replicate B_tie.card b0:=_j hB_const;rcases exists_mem_of_ne_zero hB_ne with ⟨x0,hx0⟩;have hb0_eq:x0=b0:=hB_const x0 hx0
   have hb0_3:3≤ b0:=by rw [← hb0_eq];exact (hB_bd x0 hx0).1
   have hB_sum:C_tie.sum=B_tie.card * b0:=by
     rw [← hsum_eq];nth_rw 1 [hB_rep];rw [sum_replicate,smul_eq_mul]
   by_cases hB2:2≤ B_tie.card
   · have hC2:2≤ C_tie.card:=by
       by_contra hlt
       have hC1:C_tie.card=1:=by
         have hpos:0 < C_tie.card:=card_pos.mpr hC_ne;clear * - hlt hpos;omega
       rcases card_eq_one.mp hC1 with ⟨c,hC_sing⟩
       have hc_eq:c=B_tie.card * b0:=by rw [← sum_singleton c,← hC_sing];exact hB_sum
       have hb0_dvd : ∀ u ∈ B_tie+C_tie,b0 ∣ u:=fun u hu => by
         rcases mem_add.mp hu with h | h
         · rw [hB_const u h]
         · rw [hC_sing,mem_singleton] at h;rw [h,hc_eq];exact dvd_mul_left b0 _
       exact hnd b0 (mem_add.mpr (Or.inl (hb0_eq ▸ hx0))) ⟨hb0_dvd r1 hr1,hb0_dvd r2 hr2⟩
     have htt:=_as (w:=gv) (v:=gw) (b0:=b0) (A:=B_tie.card)
       (r1:=r1) (r2:=r2) (C2:=C_tie)
       hgv3 (by clear * - hgv_lt;omega) (by clear * - hgv3 hgv_lt;omega)
       (by clear * - hb0_3;omega) hb0_le hB2 hC2
       (fun y hy => ⟨by have:=(hC_bd y hy).1;clear * - this;omega,
         le_trans (hC_bd y hy).2 (by clear * - hgv_lt;omega)⟩)
       hB_sum
       (by rw [← hB_rep];exact hr1) (by rw [← hB_rep];exact hr2)
       (fun g _ hgr1 hgr2 hg_mem => by rw [← hB_rep] at hg_mem;exact hnd g hg_mem ⟨hgr1,hgr2⟩)
     rcases htt with ⟨t,ht1,ht_le,_,htt'⟩
     refine ⟨t,ht1,by clear * - ht_le hgv3;omega,?_⟩
     exact _X (by rw [hsum_eq,hB_sum]) (by rw [← hB_rep] at htt';exact htt')
   · have hB1:B_tie.card=1:=by
       have hpos:0 < B_tie.card:=card_pos.mpr hB_ne;clear * - hB2 hpos;omega
     have hCs:C_tie.sum=b0:=by rw [hB_sum,hB1,one_mul]
     have hC2:2≤ C_tie.card:=by
       by_contra hlt
       have hC1:C_tie.card=1:=by
         have hpos:0 < C_tie.card:=card_pos.mpr hC_ne;clear * - hlt hpos;omega
       rcases card_eq_one.mp hC1 with ⟨c,hC_sing⟩
       have hc_eq:c=b0:=by rw [← sum_singleton c,← hC_sing];exact hCs
       have hb0_dvd : ∀ u ∈ B_tie+C_tie,b0 ∣ u:=fun u hu => by
         rcases mem_add.mp hu with h | h
         · rw [hB_const u h]
         · rw [hC_sing,mem_singleton] at h;rw [h,hc_eq]
       exact hnd b0 (mem_add.mpr (Or.inl (hb0_eq ▸ hx0))) ⟨hb0_dvd r1 hr1,hb0_dvd r2 hr2⟩
     rcases exists_mem_of_ne_zero hC_ne with ⟨y,hy⟩
     have hy_er_ne:C_tie.erase y≠ 0:=fun h0 => by
       have:=congrArg Multiset.card h0;rw [card_erase_of_mem hy] at this;simp at this;clear * - this hC2;omega
     rcases exists_mem_of_ne_zero hy_er_ne with ⟨y',hy'⟩;have h3':=(hC_bd y' (mem_of_mem_erase hy')).1
     have hadd:y+y'≤ C_tie.sum:=by
       have hcons:C_tie=y::ₘC_tie.erase y:=(cons_erase hy).symm;have hs1:=congrArg Multiset.sum hcons;rw [sum_cons] at hs1;have hs2:=single_le_sum (fun _ _ => Nat.zero_le _) y' hy';clear * - hs1 hs2;omega
     exact hstar_of_le y (mem_add.mpr (Or.inr hy)) (by clear * - hadd h3' hCs hb0_le;omega)

private lemma _be {S:Multiset ℕ}
   (hS_ne:S≠ 0) (hS_pos : ∀ y ∈ S,0 < y) :
   _e S.sum {S.sum} S:=by
 have hsum_pos:0 < S.sum:=by
   rcases exists_mem_of_ne_zero hS_ne with ⟨y,hy⟩;have h1:=hS_pos y hy;have h2:=single_le_sum (fun _ _ => Nat.zero_le _) y hy;clear * - h1 h2;omega
 have h1_pos : ∀ x ∈ ({S.sum}:Multiset ℕ),0 < x:=fun x hx => by
   rw [mem_singleton] at hx;rwa [hx]
 apply _v (({S.sum}:Multiset ℕ).card+S.card) rfl
   (Multiset.singleton_ne_zero _) hS_ne h1_pos hS_pos (sum_singleton _) rfl
 set g:=(({S.sum}:Multiset ℕ)+S).gcd
 have hg_le : ∀ y ∈ S,g≤ y:=fun y hy =>
   Nat.le_of_dvd (hS_pos y hy) (gcd_dvd (mem_add.mpr (Or.inr hy)))
 have hmul:g * S.card≤ S.sum:=_g hg_le
 have hcard:({S.sum}:Multiset ℕ).card+S.card - 1=S.card:=by simp
 rw [hcard];exact hmul

private lemma _aq {M:Multiset ℕ} {a : ℕ} (ha:a≤ M.card) :
   _f (M.sort (· ≤ ·)) a+_d (M.sort (· ≤ ·)) (M.card - a)=M.sum:=by
 rcases _bD M a ha with ⟨M1,M2,hsp,_,hs1,hs2,_⟩;have h:=congrArg Multiset.sum hsp;rw [sum_add,hs1,hs2] at h;exact h.symm

private lemma _c0 {lo hi : ℕ} (hlohi:lo≤ hi) (P Q : ℕ → Prop)
   (hP_hi:P hi) (hQ_lo:Q lo) :
   (∃ k,lo≤ k∧k≤ hi∧P k∧Q k)∨(∃ k,lo≤ k∧k < hi ∧ ¬ P k ∧ ¬ Q (k+1)):=by
 by_cases h : ∃ k,lo≤ k∧k≤ hi∧P k∧Q k
 · exact Or.inl h
 · right;by_contra hnj;push Not at hnj;exact h (_cf hlohi P Q hP_hi hQ_lo (fun k h1 h2 hnp => hnj k h1 h2 hnp))

private lemma _aC {L:List ℕ} {m : ℕ} (hm:0 < m) (hpos:0 < L.length) :
   L[0]'hpos ∈ ((L.take m:List ℕ):Multiset ℕ) :=
 mem_coe.mpr (List.mem_iff_getElem.mpr
   ⟨0,by rw [List.length_take];omega,by simp [List.getElem_take]⟩)

private lemma _bV {d p q s w a1 b1 a2 b2 : ℕ}
   {B C Bp Cp B1 B2 C1 C2:Multiset ℕ}
   (hw4:4≤ w)
   (hB_eq:B=w::ₘBp) (hC_eq:C=w::ₘCp)
   (hBp_sp:Bp=B1+B2) (hCp_sp:Cp=C1+C2)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hpq_s:p+q+s=d)
   (hcards:(B1.card+C1.card+1=p∧B2.card+C2.card+1=q) ∨
     (B1.card+C1.card+1=q∧B2.card+C2.card+1=p))
   (hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ w) (hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ w)
   (hp1_le:a1::ₘb1::ₘ0≤ B1+C1) (hnd1:NoDivIn (Bp+Cp) a1 b1)
   (hp2_le:a2::ₘb2::ₘ0≤ B2+C2) (hnd2:NoDivIn (Bp+Cp) a2 b2)
   (hbal:C1.sum=B1.sum)
   (hnot_const : ¬ ((∃ b0,∀ x ∈ Bp,x=b0)∧(∃ c0,∀ y ∈ Cp,y=c0))) :
   _p d p q s B C:=by
 have hB_ge2 : ∀ x ∈ B,2≤ x:=fun x hx => by
   rw [hB_eq] at hx;rcases mem_cons.mp hx with rfl | hx
   · clear * - hw4;omega
   · have:=(hB_bd x hx).1;clear * - this;omega
 have hC_ge2 : ∀ y ∈ C,2≤ y:=fun y hy => by
   rw [hC_eq] at hy;rcases mem_cons.mp hy with rfl | hy
   · clear * - hw4;omega
   · have:=(hC_bd y hy).1;clear * - this;omega
 have hbal2:C2.sum=B2.sum:=by
   have hb:=congrArg Multiset.sum (show B=w::ₘ(B1+B2) by rw [hB_eq,hBp_sp])
   have hc:=congrArg Multiset.sum (show C=w::ₘ(C1+C2) by rw [hC_eq,hCp_sp])
   rw [hB_sum,sum_cons,sum_add] at hb;rw [hC_sum,sum_cons,sum_add] at hc;clear * - hb hc hbal;omega
 have hB1_ne:B1≠ 0:=by
   intro h0
   have hC1s:C1.sum=0:=by rw [hbal,h0,sum_zero]
   have hC1_0:C1=0:=eq_zero_of_forall_notMem (fun y hy => by
     have h1:=(hC_bd y (by rw [hCp_sp];exact mem_add.mpr (Or.inl hy))).1
     have h2:=single_le_sum (fun _ _ => Nat.zero_le _) y hy
     clear * - h1 h2 hC1s;omega)
   rw [h0,hC1_0,zero_add] at hp1_le;have:=card_le_card hp1_le;simp at this
 have hC1_ne:C1≠ 0:=by
   intro h0
   have hB1s:B1.sum=0:=by rw [← hbal,h0,sum_zero]
   have hB1_0:B1=0:=eq_zero_of_forall_notMem (fun x hx => by
     have h1:=(hB_bd x (by rw [hBp_sp];exact mem_add.mpr (Or.inl hx))).1
     have h2:=single_le_sum (fun _ _ => Nat.zero_le _) x hx
     clear * - h1 h2 hB1s;omega)
   rw [hB1_0,h0,zero_add] at hp1_le;have:=card_le_card hp1_le;simp at this
 have hB2_ne:B2≠ 0:=by
   intro h0
   have hC2s:C2.sum=0:=by rw [hbal2,h0,sum_zero]
   have hC2_0:C2=0:=eq_zero_of_forall_notMem (fun y hy => by
     have h1:=(hC_bd y (by rw [hCp_sp];exact mem_add.mpr (Or.inr hy))).1
     have h2:=single_le_sum (fun _ _ => Nat.zero_le _) y hy
     clear * - h1 h2 hC2s;omega)
   rw [h0,hC2_0,zero_add] at hp2_le;have:=card_le_card hp2_le;simp at this
 have hC2_ne:C2≠ 0:=by
   intro h0
   have hB2s:B2.sum=0:=by rw [← hbal2,h0,sum_zero]
   have hB2_0:B2=0:=eq_zero_of_forall_notMem (fun x hx => by
     have h1:=(hB_bd x (by rw [hBp_sp];exact mem_add.mpr (Or.inr hx))).1
     have h2:=single_le_sum (fun _ _ => Nat.zero_le _) x hx
     clear * - h1 h2 hB2s;omega)
   rw [hB2_0,h0,zero_add] at hp2_le;have:=card_le_card hp2_le;simp at this

 have hswapB : ∀ x1 ∈ B1,∀ x2 ∈ B2,x1≠ x2→ _p d p q s B C:=by
   intro x1 hx1 x2 hx2 hne;set B1':=x2::ₘB1.erase x1;set B2':=x1::ₘB2.erase x2
   have hBp':Bp=B1'+B2':=by
     have h1:=(cons_erase hx1).symm;have h2:=(cons_erase hx2).symm;rw [hBp_sp];nth_rw 1 [h1];nth_rw 1 [h2];dsimp [B1',B2'];simp only [← singleton_add];abel
   have hB1'_s:B1'.sum+x1=B1.sum+x2:=by
     have h1:=congrArg Multiset.sum (cons_erase hx1).symm;simp only [B1',sum_cons] at h1 ⊢;clear * - h1;omega
   have hx1_bd:=hB_bd x1 (by rw [hBp_sp];exact mem_add.mpr (Or.inl hx1))
   have hx2_bd:=hB_bd x2 (by rw [hBp_sp];exact mem_add.mpr (Or.inr hx2))
   have hvd:_O w w ((C1.sum : ℤ) - (B1'.sum : ℤ)):=by
     refine ⟨?_,?_,?_,?_⟩ <;> (clear * - hB1'_s hbal hx1_bd hx2_bd hne hw4;omega)
   have hcards':(B1'.card+C1.card+1=p∧B2'.card+C2.card+1=q) ∨
       (B1'.card+C1.card+1=q∧B2'.card+C2.card+1=p):=by
     have h1:B1'.card=B1.card:=by
       simp only [B1',card_cons,card_erase_of_mem hx1,Nat.pred_eq_sub_one];have:=card_pos.mpr hB1_ne;clear * - this;omega
     have h2:B2'.card=B2.card:=by
       simp only [B2',card_cons,card_erase_of_mem hx2,Nat.pred_eq_sub_one];have:=card_pos.mpr hB2_ne;clear * - this;omega
     rwa [h1,h2]
   have habs_eq:Int.natAbs ((C1.sum : ℤ) - (B1'.sum : ℤ))=Int.natAbs ((x1 : ℤ) - (x2 : ℤ)):=by
     have:(C1.sum : ℤ) - (B1'.sum : ℤ)=(x1 : ℤ) - (x2 : ℤ):=by clear * - hB1'_s hbal;omega
     rw [this]
   have habs2_eq:Int.natAbs (((w : ℤ) - (w : ℤ)) - ((C1.sum : ℤ) - (B1'.sum : ℤ))) =
       Int.natAbs ((x1 : ℤ) - (x2 : ℤ)):=by
     have:((w : ℤ) - (w : ℤ)) - ((C1.sum : ℤ) - (B1'.sum : ℤ)) = -((x1 : ℤ) - (x2 : ℤ)):=by
       clear * - hB1'_s hbal;omega
     rw [this,Int.natAbs_neg]
   have hT1_ok:B1'=0∨C1=0 ∨
       ((Int.natAbs ((C1.sum : ℤ) - (B1'.sum : ℤ)))::ₘ(B1'+C1)).gcd ∉ B1'+C1:=by
     right;right;rw [habs_eq];intro hmem;set g:=(Int.natAbs ((x1 : ℤ) - (x2 : ℤ))::ₘ(B1'+C1)).gcd
     have hgM:g ∈ Bp+Cp:=by
       have hle:B1'+C1≤ Bp+Cp:=by
         rw [hBp',hCp_sp];exact add_le_add (le_add_right _ _) (le_add_right _ _)
       exact mem_of_le hle hmem
     have hgd:g ∣ Int.natAbs ((x1 : ℤ) - (x2 : ℤ)):=gcd_dvd (mem_cons_self _ _);have hgx2:g ∣ x2:=gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inl (mem_cons_self x2 _))))
     have hgx1:g ∣ x1:=by
       by_cases hlt:x2≤ x1
       · have habs:Int.natAbs ((x1 : ℤ) - (x2 : ℤ))=x1 - x2:=by clear * - hlt;omega
         rw [habs] at hgd
         have:=Nat.dvd_add hgx2 hgd;rwa [show x2+(x1 - x2)=x1 by clear * - hlt;omega] at this
       · have habs:Int.natAbs ((x1 : ℤ) - (x2 : ℤ))=x2 - x1:=by clear * - hlt;omega
         rw [habs] at hgd
         have:=Nat.dvd_sub hgx2 hgd;rwa [show x2 - (x2 - x1)=x1 by clear * - hlt;omega] at this
     have hgdvd_all : ∀ u ∈ B1+C1,g ∣ u:=fun u hu => by
       rcases mem_add.mp hu with huB | huC
       · by_cases hu1:u=x1
         · rw [hu1];exact hgx1
         · exact gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inl
             (mem_cons_of_mem ((mem_erase_of_ne hu1).mpr huB)))))
       · exact gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr huC)))
     have ha1_mem:a1 ∈ B1+C1:=mem_of_le hp1_le (mem_cons_self a1 _);have hb1_mem:b1 ∈ B1+C1:=mem_of_le hp1_le (mem_cons_of_mem (mem_cons_self b1 _));exact hnd1 g hgM ⟨hgdvd_all a1 ha1_mem,hgdvd_all b1 hb1_mem⟩
   have hT2_ok:B2'=0∨C2=0 ∨
       ((Int.natAbs (((w : ℤ) - (w : ℤ)) - ((C1.sum : ℤ) - (B1'.sum : ℤ))))::ₘ(B2'+C2)).gcd ∉
         B2'+C2:=by
     right;right;rw [habs2_eq];intro hmem;set g:=(Int.natAbs ((x1 : ℤ) - (x2 : ℤ))::ₘ(B2'+C2)).gcd
     have hgM:g ∈ Bp+Cp:=by
       have hle:B2'+C2≤ Bp+Cp:=by
         rw [hBp',hCp_sp];exact add_le_add (le_add_left _ _) (le_add_left _ _)
       exact mem_of_le hle hmem
     have hgd:g ∣ Int.natAbs ((x1 : ℤ) - (x2 : ℤ)):=gcd_dvd (mem_cons_self _ _);have hgx1:g ∣ x1:=gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inl (mem_cons_self x1 _))))
     have hgx2:g ∣ x2:=by
       by_cases hlt:x2≤ x1
       · have habs:Int.natAbs ((x1 : ℤ) - (x2 : ℤ))=x1 - x2:=by clear * - hlt;omega
         rw [habs] at hgd
         have:=Nat.dvd_sub hgx1 hgd;rwa [show x1 - (x1 - x2)=x2 by clear * - hlt;omega] at this
       · have habs:Int.natAbs ((x1 : ℤ) - (x2 : ℤ))=x2 - x1:=by clear * - hlt;omega
         rw [habs] at hgd
         have:=Nat.dvd_add hgx1 hgd;rwa [show x1+(x2 - x1)=x2 by clear * - hlt;omega] at this
     have hgdvd_all : ∀ u ∈ B2+C2,g ∣ u:=fun u hu => by
       rcases mem_add.mp hu with huB | huC
       · by_cases hu2:u=x2
         · rw [hu2];exact hgx2
         · exact gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inl
             (mem_cons_of_mem ((mem_erase_of_ne hu2).mpr huB)))))
       · exact gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr huC)))
     have ha2_mem:a2 ∈ B2+C2:=mem_of_le hp2_le (mem_cons_self a2 _);have hb2_mem:b2 ∈ B2+C2:=mem_of_le hp2_le (mem_cons_of_mem (mem_cons_self b2 _));exact hnd2 g hgM ⟨hgdvd_all a2 ha2_mem,hgdvd_all b2 hb2_mem⟩
   exact _ae (by clear * - hw4;omega) le_rfl
     (by rw [hB_eq,hBp']) (by rw [hC_eq,hCp_sp]) hB_sum hC_sum hpq_s hcards'
     hB_ge2 hC_ge2 hvd hT1_ok hT2_ok
 by_cases hBdiff : ∃ x1 ∈ B1,∃ x2 ∈ B2,x1≠ x2
 · rcases hBdiff with ⟨x1,hx1,x2,hx2,hne⟩;exact hswapB x1 hx1 x2 hx2 hne
 · push Not at hBdiff;rcases exists_mem_of_ne_zero hB1_ne with ⟨b0,hb0⟩;rcases exists_mem_of_ne_zero hB2_ne with ⟨b0',hb0'⟩;have hb0_eq:b0=b0':=hBdiff b0 hb0 b0' hb0'
   have hBp_const : ∀ x ∈ Bp,x=b0:=fun x hx => by
     rw [hBp_sp] at hx;rcases mem_add.mp hx with hx1 | hx2
     · rw [hBdiff x hx1 b0' hb0',hb0_eq]
     · exact (hBdiff b0 hb0 x hx2).symm
   have hCdiff : ∃ y1 ∈ C1,∃ y2 ∈ C2,y1≠ y2:=by
     by_contra hall;push Not at hall
     rcases exists_mem_of_ne_zero hC1_ne with ⟨c0,hc0⟩;rcases exists_mem_of_ne_zero hC2_ne with ⟨c0',hc0'⟩;have hc0_eq:c0=c0':=hall c0 hc0 c0' hc0'
     have hCp_const : ∀ y ∈ Cp,y=c0:=fun y hy => by
       rw [hCp_sp] at hy;rcases mem_add.mp hy with hy1 | hy2
       · rw [hall y hy1 c0' hc0',hc0_eq]
       · exact (hall c0 hc0 y hy2).symm
     exact hnot_const ⟨⟨b0,hBp_const⟩,⟨c0,hCp_const⟩⟩
   rcases hCdiff with ⟨y1,hy1,y2,hy2,hne⟩

   have hnd1':NoDivIn (Cp+Bp) a1 b1:=fun g hg h => hnd1 g (by rwa [add_comm]) h
   have hnd2':NoDivIn (Cp+Bp) a2 b2:=fun g hg h => hnd2 g (by rwa [add_comm]) h
   have hcards_sw:(C1.card+B1.card+1=p∧C2.card+B2.card+1=q) ∨
       (C1.card+B1.card+1=q∧C2.card+B2.card+1=p):=by
     rcases hcards with ⟨h1,h2⟩ | ⟨h1,h2⟩
     · exact Or.inl ⟨by clear * - h1;omega,by clear * - h2;omega⟩
     · exact Or.inr ⟨by clear * - h1;omega,by clear * - h2;omega⟩

   apply _bO;set C1':=y2::ₘC1.erase y1;set C2':=y1::ₘC2.erase y2
   have hCp':Cp=C1'+C2':=by
     have h1:=(cons_erase hy1).symm;have h2:=(cons_erase hy2).symm;rw [hCp_sp];nth_rw 1 [h1];nth_rw 1 [h2];dsimp [C1',C2'];simp only [← singleton_add];abel
   have hC1'_s:C1'.sum+y1=C1.sum+y2:=by
     have h1:=congrArg Multiset.sum (cons_erase hy1).symm;simp only [C1',sum_cons] at h1 ⊢;clear * - h1;omega
   have hy1_bd:=hC_bd y1 (by rw [hCp_sp];exact mem_add.mpr (Or.inl hy1))
   have hy2_bd:=hC_bd y2 (by rw [hCp_sp];exact mem_add.mpr (Or.inr hy2))
   have hvd:_O w w ((B1.sum : ℤ) - (C1'.sum : ℤ)):=by
     refine ⟨?_,?_,?_,?_⟩ <;> (clear * - hC1'_s hbal hy1_bd hy2_bd hne hw4;omega)
   have hcards':(C1'.card+B1.card+1=p∧C2'.card+B2.card+1=q) ∨
       (C1'.card+B1.card+1=q∧C2'.card+B2.card+1=p):=by
     have h1:C1'.card=C1.card:=by
       simp only [C1',card_cons,card_erase_of_mem hy1,Nat.pred_eq_sub_one];have:=card_pos.mpr hC1_ne;clear * - this;omega
     have h2:C2'.card=C2.card:=by
       simp only [C2',card_cons,card_erase_of_mem hy2,Nat.pred_eq_sub_one];have:=card_pos.mpr hC2_ne;clear * - this;omega
     rwa [h1,h2]
   have habs_eq:Int.natAbs ((B1.sum : ℤ) - (C1'.sum : ℤ))=Int.natAbs ((y1 : ℤ) - (y2 : ℤ)):=by
     have:(B1.sum : ℤ) - (C1'.sum : ℤ)=(y1 : ℤ) - (y2 : ℤ):=by clear * - hC1'_s hbal;omega
     rw [this]
   have habs2_eq:Int.natAbs (((w : ℤ) - (w : ℤ)) - ((B1.sum : ℤ) - (C1'.sum : ℤ))) =
       Int.natAbs ((y1 : ℤ) - (y2 : ℤ)):=by
     have:((w : ℤ) - (w : ℤ)) - ((B1.sum : ℤ) - (C1'.sum : ℤ)) = -((y1 : ℤ) - (y2 : ℤ)):=by
       clear * - hC1'_s hbal;omega
     rw [this,Int.natAbs_neg]
   have hT1_ok:C1'=0∨B1=0 ∨
       ((Int.natAbs ((B1.sum : ℤ) - (C1'.sum : ℤ)))::ₘ(C1'+B1)).gcd ∉ C1'+B1:=by
     right;right;rw [habs_eq];intro hmem;set g:=(Int.natAbs ((y1 : ℤ) - (y2 : ℤ))::ₘ(C1'+B1)).gcd
     have hgM:g ∈ Cp+Bp:=by
       have hle:C1'+B1≤ Cp+Bp:=by
         rw [hCp',hBp_sp];exact add_le_add (le_add_right _ _) (le_add_right _ _)
       exact mem_of_le hle hmem
     have hgd:g ∣ Int.natAbs ((y1 : ℤ) - (y2 : ℤ)):=gcd_dvd (mem_cons_self _ _);have hgy2:g ∣ y2:=gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inl (mem_cons_self y2 _))))
     have hgy1:g ∣ y1:=by
       by_cases hlt:y2≤ y1
       · have habs:Int.natAbs ((y1 : ℤ) - (y2 : ℤ))=y1 - y2:=by clear * - hlt;omega
         rw [habs] at hgd
         have:=Nat.dvd_add hgy2 hgd;rwa [show y2+(y1 - y2)=y1 by clear * - hlt;omega] at this
       · have habs:Int.natAbs ((y1 : ℤ) - (y2 : ℤ))=y2 - y1:=by clear * - hlt;omega
         rw [habs] at hgd
         have:=Nat.dvd_sub hgy2 hgd;rwa [show y2 - (y2 - y1)=y1 by clear * - hlt;omega] at this
     have hgdvd_all : ∀ u ∈ B1+C1,g ∣ u:=fun u hu => by
       rcases mem_add.mp hu with huB | huC
       · exact gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr huB)))
       · by_cases hu1:u=y1
         · rw [hu1];exact hgy1
         · exact gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inl
             (mem_cons_of_mem ((mem_erase_of_ne hu1).mpr huC)))))
     have ha1_mem:a1 ∈ B1+C1:=mem_of_le hp1_le (mem_cons_self a1 _);have hb1_mem:b1 ∈ B1+C1:=mem_of_le hp1_le (mem_cons_of_mem (mem_cons_self b1 _));exact hnd1' g hgM ⟨hgdvd_all a1 ha1_mem,hgdvd_all b1 hb1_mem⟩
   have hT2_ok:C2'=0∨B2=0 ∨
       ((Int.natAbs (((w : ℤ) - (w : ℤ)) - ((B1.sum : ℤ) - (C1'.sum : ℤ))))::ₘ(C2'+B2)).gcd ∉
         C2'+B2:=by
     right;right;rw [habs2_eq];intro hmem;set g:=(Int.natAbs ((y1 : ℤ) - (y2 : ℤ))::ₘ(C2'+B2)).gcd
     have hgM:g ∈ Cp+Bp:=by
       have hle:C2'+B2≤ Cp+Bp:=by
         rw [hCp',hBp_sp];exact add_le_add (le_add_left _ _) (le_add_left _ _)
       exact mem_of_le hle hmem
     have hgd:g ∣ Int.natAbs ((y1 : ℤ) - (y2 : ℤ)):=gcd_dvd (mem_cons_self _ _);have hgy1:g ∣ y1:=gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inl (mem_cons_self y1 _))))
     have hgy2:g ∣ y2:=by
       by_cases hlt:y2≤ y1
       · have habs:Int.natAbs ((y1 : ℤ) - (y2 : ℤ))=y1 - y2:=by clear * - hlt;omega
         rw [habs] at hgd
         have:=Nat.dvd_sub hgy1 hgd;rwa [show y1 - (y1 - y2)=y2 by clear * - hlt;omega] at this
       · have habs:Int.natAbs ((y1 : ℤ) - (y2 : ℤ))=y2 - y1:=by clear * - hlt;omega
         rw [habs] at hgd
         have:=Nat.dvd_add hgy1 hgd;rwa [show y1+(y2 - y1)=y2 by clear * - hlt;omega] at this
     have hgdvd_all : ∀ u ∈ B2+C2,g ∣ u:=fun u hu => by
       rcases mem_add.mp hu with huB | huC
       · exact gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inr huB)))
       · by_cases hu2:u=y2
         · rw [hu2];exact hgy2
         · exact gcd_dvd (mem_cons_of_mem (mem_add.mpr (Or.inl
             (mem_cons_of_mem ((mem_erase_of_ne hu2).mpr huC)))))
     have ha2_mem:a2 ∈ B2+C2:=mem_of_le hp2_le (mem_cons_self a2 _);have hb2_mem:b2 ∈ B2+C2:=mem_of_le hp2_le (mem_cons_of_mem (mem_cons_self b2 _));exact hnd2' g hgM ⟨hgdvd_all a2 ha2_mem,hgdvd_all b2 hb2_mem⟩
   exact _ae (by clear * - hw4;omega) le_rfl
     (by rw [hC_eq,hCp']) (by rw [hB_eq,hBp_sp]) hC_sum hB_sum hpq_s hcards'
     hC_ge2 hB_ge2 hvd hT1_ok hT2_ok

private lemma _by {d p q s gw gv f1 k a1 b1 a2 b2 : ℕ}
   {B C Bp Cp p1B p1C p2B p2C LbM LcM:Multiset ℕ}
   (hgv3:3≤ gv) (hgvw:gv≤ gw) (hp4:4≤ p) (hpq:p≤ q)
   (hf1:f1=p∨f1=q)
   (hB_eq:B=gw::ₘBp) (hC_eq:C=gv::ₘCp)
   (hBp_eq:Bp=p1B+p2B+LbM) (hCp_eq:Cp=p1C+p2C+LcM)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hpq_s:p+q+s=d)
   (hBC_pq:B.card+C.card=p+q)
   (hB_ge3 : ∀ x ∈ Bp,3≤ x) (hC_ge3 : ∀ y ∈ Cp,3≤ y)
   (hLb_bd : ∀ x ∈ LbM,3≤ x∧x≤ gw) (hLc_bd : ∀ y ∈ LcM,3≤ y∧y≤ gv)
   (hp1_card:p1B.card+p1C.card=2) (_hp2_card:p2B.card+p2C.card=2)
   (hp1_le:a1::ₘb1::ₘ0≤ p1B+p1C) (hnd1:NoDivIn (Bp+Cp) a1 b1)
   (hp2_le:a2::ₘb2::ₘ0≤ p2B+p2C) (hnd2:NoDivIn (Bp+Cp) a2 b2)
   (hk_le:k≤ LbM.card) (hr_le:f1 - 3 - k≤ LcM.card) (hk_f1:k≤ f1 - 3)
   (hL_le:(p1C.sum+_f (LcM.sort (· ≤ ·)) (f1 - 3 - k) : ℤ) -
     (p1B.sum+_d (LbM.sort (· ≤ ·)) k : ℤ)≤ (gw : ℤ) - 2)
   (hU_ge : -((gv : ℤ) - 2)≤ (p1C.sum+_d (LcM.sort (· ≤ ·)) (f1 - 3 - k) : ℤ) -
     (p1B.sum+_f (LbM.sort (· ≤ ·)) k : ℤ))
   (htie_wv : ∀ B1f B2f C1f C2f:Multiset ℕ,
     LbM=B1f+B2f→ LcM=C1f+C2f→ B1f.card=k→ C1f.card=f1 - 3 - k →
     gv < gw→ ((p1C+C1f).sum : ℤ) - ((p1B+B1f).sum : ℤ)=(gw : ℤ) - (gv : ℤ) →
     _p d p q s B C)
   (htie0 : ∀ B1f B2f C1f C2f:Multiset ℕ,
     LbM=B1f+B2f→ LcM=C1f+C2f→ B1f.card=k→ C1f.card=f1 - 3 - k →
     (p1C+C1f).sum=(p1B+B1f).sum →
     _p d p q s B C) :
   _p d p q s B C:=by
 set Lb:=LbM.sort (· ≤ ·);set Lc:=LcM.sort (· ≤ ·)
 have hLb_coe:(Lb:Multiset ℕ)=LbM:=sort_eq LbM (· ≤ ·)
 have hLc_coe:(Lc:Multiset ℕ)=LcM:=sort_eq LcM (· ≤ ·)
 have hLb_len:Lb.length=LbM.card:=length_sort (· ≤ ·)
 have hLc_len:Lc.length=LcM.card:=length_sort (· ≤ ·)
 have hLb_s:Lb.Pairwise (· ≤ ·):=pairwise_sort LbM (· ≤ ·)
 have hLc_s:Lc.Pairwise (· ≤ ·):=pairwise_sort LcM (· ≤ ·)
 have hLb_bd' : ∀ x ∈ Lb,3≤ x∧x≤ gw:=fun x hx =>
   hLb_bd x (by rw [← hLb_coe];exact mem_coe.mpr hx)
 have hLc_bd' : ∀ y ∈ Lc,3≤ y∧y≤ gv:=fun y hy =>
   hLc_bd y (by rw [← hLc_coe];exact mem_coe.mpr hy)
 have hB_ge2 : ∀ x ∈ B,2≤ x:=fun x hx => by
   rw [hB_eq] at hx;rcases mem_cons.mp hx with rfl | hx
   · clear * - hgv3 hgvw;omega
   · have:=hB_ge3 x hx;clear * - this;omega
 have hC_ge2 : ∀ y ∈ C,2≤ y:=fun y hy => by
   rw [hC_eq] at hy;rcases mem_cons.mp hy with rfl | hy
   · clear * - hgv3;omega
   · have:=hC_ge3 y hy;clear * - this;omega
 set r:=f1 - 3 - k
 have hf1_ge4:4≤ f1:=by rcases hf1 with rfl | rfl <;> (clear * - hp4 hpq;omega)
 rcases _bt hgv3 hgvw hLb_s hLc_s hLb_bd' hLc_bd'
   (by rw [hLb_len];exact hk_le) (by rw [hLc_len];exact hr_le) hL_le hU_ge with
   ⟨B1f,B2f,C1f,C2f,hBsp,hCsp,hB1c,hC1c,hvd⟩ |
   ⟨hgv_lt,_,B1f,B2f,C1f,C2f,hBsp,hCsp,hB1c,hC1c,hdiff⟩ |
   ⟨hc_eq,hU0,_⟩
 ·
   have hLb_sp:LbM=B1f+B2f:=by rw [← hLb_coe,hBsp]
   have hLc_sp:LcM=C1f+C2f:=by rw [← hLc_coe,hCsp]
   set B1:=p1B+B1f;set B2:=p2B+B2f;set C1:=p1C+C1f;set C2:=p2C+C2f
   have hBp_sp:Bp=B1+B2:=by rw [hBp_eq,hLb_sp];dsimp [B1,B2];abel
   have hCp_sp:Cp=C1+C2:=by rw [hCp_eq,hLc_sp];dsimp [C1,C2];abel
   have hcards:(B1.card+C1.card+1=p∧B2.card+C2.card+1=q) ∨
       (B1.card+C1.card+1=q∧B2.card+C2.card+1=p):=by
     have h1:B1.card+C1.card+1=f1:=by
       simp only [B1,C1,card_add,hB1c,hC1c,r];clear * - hp1_card hk_f1 hf1_ge4;omega
     have htot:B1.card+C1.card+1+(B2.card+C2.card+1)=p+q:=by
       have hBc:=congrArg Multiset.card (show B=gw::ₘ(B1+B2) by rw [hB_eq,hBp_sp])
       have hCc:=congrArg Multiset.card (show C=gv::ₘ(C1+C2) by rw [hC_eq,hCp_sp])
       simp only [card_cons,card_add] at hBc hCc;clear * - hBC_pq hBc hCc;omega
     rcases hf1 with rfl | rfl
     · exact Or.inl ⟨h1,by clear * - h1 htot;omega⟩
     · exact Or.inr ⟨h1,by clear * - h1 htot;omega⟩
   have hT1_le:B1+C1≤ Bp+Cp:=by
     rw [hBp_sp,hCp_sp];exact add_le_add (le_add_right _ _) (le_add_right _ _)
   have hT2_le:B2+C2≤ Bp+Cp:=by
     rw [hBp_sp,hCp_sp];exact add_le_add (le_add_left _ _) (le_add_left _ _)
   have hp1_in:p1B+p1C≤ B1+C1:=by
     dsimp [B1,C1];rw [show p1B+B1f+(p1C+C1f)=(p1B+p1C)+(B1f+C1f) by abel]
     exact le_add_right _ _
   have hp2_in:p2B+p2C≤ B2+C2:=by
     dsimp [B2,C2];rw [show p2B+B2f+(p2C+C2f)=(p2B+p2C)+(B2f+C2f) by abel]
     exact le_add_right _ _
   have hvd':_O gw gv ((C1.sum : ℤ) - (B1.sum : ℤ)):=by
     simpa [B1,C1,sum_add] using hvd
   exact _ae hgv3 hgvw (by rw [hB_eq,hBp_sp]) (by rw [hC_eq,hCp_sp])
     hB_sum hC_sum hpq_s hcards hB_ge2 hC_ge2 hvd'
     (Or.inr (Or.inr (_a6 (mem_of_le (le_trans hp1_le hp1_in) (mem_cons_self _ _))
       (mem_of_le (le_trans hp1_le hp1_in) (mem_cons_of_mem (mem_cons_self _ _))) hT1_le hnd1 _)))
     (Or.inr (Or.inr (_a6 (mem_of_le (le_trans hp2_le hp2_in) (mem_cons_self _ _))
       (mem_of_le (le_trans hp2_le hp2_in) (mem_cons_of_mem (mem_cons_self _ _))) hT2_le hnd2 _)))
 ·
   exact htie_wv B1f B2f C1f C2f (by rw [← hLb_coe,hBsp]) (by rw [← hLc_coe,hCsp])
     hB1c hC1c hgv_lt (by simpa [sum_add] using hdiff)
 ·
   rcases _ao (L:=Lb) (k:=k) (by rw [hLb_len];exact hk_le) with ⟨B1f,B2f,hBsp,hB1c,hB1s⟩
   rcases _aD (L:=Lc) (k:=r) (by rw [hLc_len];exact hr_le) with ⟨C1f,C2f,hCsp,hC1c,hC1s⟩
   exact htie0 B1f B2f C1f C2f (by rw [← hLb_coe,hBsp]) (by rw [← hLc_coe,hCsp]) hB1c hC1c
     (by simp only [sum_add,hB1s,hC1s];clear * - hU0;omega)

private lemma _at {d p q s gw gv a1 b1 a2 b2 : ℕ}
   {B C Bp Cp B1 B2 C1 C2:Multiset ℕ}
   (hgv3:3≤ gv) (hgv_lt:gv < gw)
   (hB_eq:B=gw::ₘBp) (hC_eq:C=gv::ₘCp)
   (hBp_sp:Bp=B1+B2) (hCp_sp:Cp=C1+C2)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hpq_s:p+q+s=d)
   (hcards:(B1.card+C1.card+1=p∧B2.card+C2.card+1=q) ∨
     (B1.card+C1.card+1=q∧B2.card+C2.card+1=p))
   (hB_ge3 : ∀ x ∈ Bp,3≤ x) (hC_ge3 : ∀ y ∈ Cp,3≤ y)
   (hB2_le : ∀ x ∈ B2,x≤ gw) (hC2_le : ∀ y ∈ C2,y≤ gv)
   (hp1_le:a1::ₘb1::ₘ0≤ B1+C1) (hnd1:NoDivIn (Bp+Cp) a1 b1)
   (hp2_le:a2::ₘb2::ₘ0≤ B2+C2) (hnd2:NoDivIn (Bp+Cp) a2 b2)
   (hdiff:(C1.sum : ℤ) - (B1.sum : ℤ)=(gw : ℤ) - (gv : ℤ))
   (hcond:(∃ t ∈ B2+C2,t≤ gv - 2)∨(∃ c0,∀ y ∈ C2,y=c0) ∨
     (∃ b0,b0≤ gv ∧ ∀ x ∈ B2,x=b0)) :
   _p d p q s B C:=by
 have hB2_sum_eq:B2.sum=C2.sum:=by
   have hb:=congrArg Multiset.sum (show B=gw::ₘ(B1+B2) by rw [hB_eq,hBp_sp])
   have hc:=congrArg Multiset.sum (show C=gv::ₘ(C1+C2) by rw [hC_eq,hCp_sp])
   rw [hB_sum,sum_cons,sum_add] at hb;rw [hC_sum,sum_cons,sum_add] at hc;clear * - hb hc hdiff;omega
 have hB2_bd : ∀ x ∈ B2,3≤ x∧x≤ gw:=fun x hx =>
   ⟨hB_ge3 x (by rw [hBp_sp];exact mem_add.mpr (Or.inr hx)),hB2_le x hx⟩
 have hC2_bd : ∀ y ∈ C2,3≤ y∧y≤ gv:=fun y hy =>
   ⟨hC_ge3 y (by rw [hCp_sp];exact mem_add.mpr (Or.inr hy)),hC2_le y hy⟩
 have hB2_ne:B2≠ 0:=by
   intro h0
   have hC2s:C2.sum=0:=by rw [← hB2_sum_eq,h0,sum_zero]
   have hC2_0:C2=0:=eq_zero_of_forall_notMem (fun y hy => by
     have h1:=(hC2_bd y hy).1;have h2:=single_le_sum (fun _ _ => Nat.zero_le _) y hy
     clear * - h1 h2 hC2s;omega)
   rw [h0,hC2_0,zero_add] at hp2_le;have:=card_le_card hp2_le;simp at this
 have hC2_ne:C2≠ 0:=by
   intro h0
   have hB2s:B2.sum=0:=by rw [hB2_sum_eq,h0,sum_zero]
   have hB2_0:B2=0:=eq_zero_of_forall_notMem (fun x hx => by
     have h1:=(hB2_bd x hx).1;have h2:=single_le_sum (fun _ _ => Nat.zero_le _) x hx
     clear * - h1 h2 hB2s;omega)
   rw [hB2_0,h0,zero_add] at hp2_le;have:=card_le_card hp2_le;simp at this
 have hT2_le:B2+C2≤ Bp+Cp:=by
   rw [hBp_sp,hCp_sp];exact add_le_add (le_add_left _ _) (le_add_left _ _)
 have hnd2':NoDivIn (B2+C2) a2 b2:=fun g hg => hnd2 g (mem_of_le hT2_le hg)
 rcases _bZ hgv3 hgv_lt hB2_ne hC2_ne hB2_bd hC2_bd hB2_sum_eq
   (mem_of_le hp2_le (mem_cons_self _ _))
   (mem_of_le hp2_le (mem_cons_of_mem (mem_cons_self _ _)))
   hnd2' hcond with ⟨t,ht1,ht_le,ht2⟩
 set w2:=t+1;set v2:=t+1;set w1:=gw - w2;set v1:=gv - v2
 have hw1_ge:1≤ w1:=by dsimp [w1,w2];clear * - ht_le hgv_lt;omega
 have hv1_ge:1≤ v1:=by dsimp [v1,v2];clear * - ht_le;omega
 have hgw_eq:w1+w2=gw:=by dsimp [w1,w2];clear * - ht_le hgv_lt;omega
 have hgv_eq:v1+v2=gv:=by dsimp [v1,v2];clear * - ht_le;omega
 have hne1:w1≠ v1:=by clear * - hgw_eq hgv_eq hgv_lt;omega
 have hbal1:w1+B1.sum=v1+C1.sum:=by clear * - hgw_eq hgv_eq hdiff;omega
 have hB1_pos : ∀ x ∈ B1,0 < x:=fun x hx => by
   have:=hB_ge3 x (by rw [hBp_sp];exact mem_add.mpr (Or.inl hx));clear * - this;omega
 have hC1_pos : ∀ y ∈ C1,0 < y:=fun y hy => by
   have:=hC_ge3 y (by rw [hCp_sp];exact mem_add.mpr (Or.inl hy));clear * - this;omega
 have hB1_2 : ∀ x ∈ B1,2≤ x:=fun x hx => by
   have:=hB_ge3 x (by rw [hBp_sp];exact mem_add.mpr (Or.inl hx));clear * - this;omega
 have hC1_2 : ∀ y ∈ C1,2≤ y:=fun y hy => by
   have:=hC_ge3 y (by rw [hCp_sp];exact mem_add.mpr (Or.inl hy));clear * - this;omega
 have hB2_2 : ∀ x ∈ B2,2≤ x:=fun x hx => by have:=(hB2_bd x hx).1;clear * - this;omega
 have hC2_2 : ∀ y ∈ C2,2≤ y:=fun y hy => by have:=(hC2_bd y hy).1;clear * - this;omega
 have hT1_le:B1+C1≤ Bp+Cp:=by
   rw [hBp_sp,hCp_sp];exact add_le_add (le_add_right _ _) (le_add_right _ _)
 have ht1:_b (w1+B1.sum) (w1::ₘB1) (v1::ₘC1) w1 v1:=by
   by_cases hB1_0:B1=0
   · subst hB1_0;simp only [sum_zero,add_zero] at hbal1 ⊢;exact _C hv1_ge hC1_pos hbal1.symm
   · by_cases hC1_0:C1=0
     · subst hC1_0;simp only [sum_zero,add_zero] at hbal1 ⊢;exact _X hbal1.symm (_ay (_C hw1_ge hB1_pos hbal1))
     · exact _G hw1_ge hv1_ge hne1 hB1_0 hC1_0 hB1_pos hC1_pos
         rfl hbal1.symm (_a6
           (mem_of_le hp1_le (mem_cons_self _ _))
           (mem_of_le hp1_le (mem_cons_of_mem (mem_cons_self _ _)))
           hT1_le hnd1 _)
 have hd_eq:(w1+B1.sum)+(B2.sum+t+1)=d:=by
   have hb:=congrArg Multiset.sum (show B=gw::ₘ(B1+B2) by rw [hB_eq,hBp_sp])
   rw [hB_sum,sum_cons,sum_add] at hb;clear * - hb hgw_eq;omega
 exact _ak (by rw [hgw_eq,hB_eq,hBp_sp]) (by rw [hgv_eq,hC_eq,hCp_sp])
   hd_eq hpq_s hcards
   (_a4 hw1_ge hv1_ge hB1_2 hC1_2 rfl hbal1.symm)
   (_a4 (show 1≤ t+1 by omega) (show 1≤ t+1 by omega) hB2_2 hC2_2
     (by omega) (by clear * - hB2_sum_eq;omega)) ht1 ht2

private lemma _bW {d p q s gw gv a1 b1 a2 b2 : ℕ}
   {B C Bp Cp B1 B2 C1 C2:Multiset ℕ}
   (hgv3:3≤ gv) (hgv_lt:gv < gw)
   (hB_eq:B=gw::ₘBp) (hC_eq:C=gv::ₘCp)
   (hBp_sp:Bp=B1+B2) (hCp_sp:Cp=C1+C2)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hpq_s:p+q+s=d)
   (hcards:(B1.card+C1.card+1=p∧B2.card+C2.card+1=q) ∨
     (B1.card+C1.card+1=q∧B2.card+C2.card+1=p))
   (hB_ge3 : ∀ x ∈ Bp,3≤ x) (hC_ge3 : ∀ y ∈ Cp,3≤ y)
   (hB1_le : ∀ x ∈ B1,x≤ gw) (hC1_le : ∀ y ∈ C1,y≤ gv)
   (hp1_le:a1::ₘb1::ₘ0≤ B1+C1) (hnd1:NoDivIn (Bp+Cp) a1 b1)
   (hp2_le:a2::ₘb2::ₘ0≤ B2+C2) (hnd2:NoDivIn (Bp+Cp) a2 b2)
   (hbal:C1.sum=B1.sum)
   (hcond:(∃ t ∈ B1+C1,t≤ gv - 2)∨(∃ c0,∀ y ∈ C1,y=c0) ∨
     (∃ b0,b0≤ gv ∧ ∀ x ∈ B1,x=b0)) :
   _p d p q s B C:=by
 have hdiff2:(C2.sum : ℤ) - (B2.sum : ℤ)=(gw : ℤ) - (gv : ℤ):=by
   have hb:=congrArg Multiset.sum (show B=gw::ₘ(B1+B2) by rw [hB_eq,hBp_sp])
   have hc:=congrArg Multiset.sum (show C=gv::ₘ(C1+C2) by rw [hC_eq,hCp_sp])
   rw [hB_sum,sum_cons,sum_add] at hb;rw [hC_sum,sum_cons,sum_add] at hc;clear * - hb hc hbal;omega
 have hcards':(B2.card+C2.card+1=p∧B1.card+C1.card+1=q) ∨
     (B2.card+C2.card+1=q∧B1.card+C1.card+1=p):=by
   rcases hcards with ⟨h1,h2⟩ | ⟨h1,h2⟩
   · exact Or.inr ⟨h2,h1⟩
   · exact Or.inl ⟨h2,h1⟩
 exact _at hgv3 hgv_lt hB_eq hC_eq (by rw [hBp_sp,add_comm])
   (by rw [hCp_sp,add_comm]) hB_sum hC_sum hpq_s hcards' hB_ge3 hC_ge3 hB1_le hC1_le
   hp2_le hnd2 hp1_le hnd1 hdiff2 hcond

private lemma _z {d p q s_rem gw gv : ℕ} {s : ℤ}
   {B C Bp Cp B1 B2 C1 C2:Multiset ℕ}
   (hgv3:3≤ gv) (_hs_lo : -1≤ s) (hs_hi:s≤ 1)
   (hB_eq:B=gw::ₘBp) (hC_eq:C=gv::ₘCp)
   (hBp_sp:Bp=B1+B2) (hCp_sp:Cp=C1+C2)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hpq_s:p+q+s_rem=d)
   (hcards:(B1.card+C1.card+1=p∧B2.card+C2.card+1=q) ∨
     (B1.card+C1.card+1=q∧B2.card+C2.card+1=p))
   (hB_ge3 : ∀ x ∈ Bp,3≤ x) (hC_ge3 : ∀ y ∈ Cp,3≤ y)
   (hdiff:(C1.sum : ℤ) - (B1.sum : ℤ)=(gw : ℤ)+s)
   (hT1 : ∃ z1 ∈ C1,(z1 : ℤ)≤ (gw : ℤ)+s - 1∧C1.erase z1≠ 0 ∧
     (B1=0∨(gw : ℤ)+s - (z1 : ℤ)≤ 2 ∨
       ∃ u1 v1,u1 ∈ B1+C1.erase z1∧v1 ∈ B1+C1.erase z1∧NoDivIn (Bp+Cp) u1 v1))
   (hT2:(∃ y2 ∈ B2,(y2 : ℤ)≤ (gv : ℤ)+s - 1∧B2.erase y2≠ 0 ∧
       (C2=0∨(gv : ℤ)+s - (y2 : ℤ)≤ 2 ∨
         ∃ u2 v2,u2 ∈ B2.erase y2+C2∧v2 ∈ B2.erase y2+C2∧NoDivIn (Bp+Cp) u2 v2)) ∨
     (2≤ (gv : ℤ)+s ∧ ∃ bt ∈ B2,(gv : ℤ)+s+1≤ (bt : ℤ)∧C2≠ 0 ∧
       (B2.erase bt=0∨(bt : ℤ) - ((gv : ℤ)+s)≤ 2 ∨
         ∃ u2 v2,u2 ∈ B2.erase bt+C2∧v2 ∈ B2.erase bt+C2∧NoDivIn (Bp+Cp) u2 v2))) :
   _p d p q s_rem B C:=by
 have hB1_3 : ∀ x ∈ B1,3≤ x:=fun x hx => hB_ge3 x (by rw [hBp_sp];exact mem_add.mpr (Or.inl hx))
 have hB2_3 : ∀ x ∈ B2,3≤ x:=fun x hx => hB_ge3 x (by rw [hBp_sp];exact mem_add.mpr (Or.inr hx))
 have hC1_3 : ∀ y ∈ C1,3≤ y:=fun y hy => hC_ge3 y (by rw [hCp_sp];exact mem_add.mpr (Or.inl hy))
 have hC2_3 : ∀ y ∈ C2,3≤ y:=fun y hy => hC_ge3 y (by rw [hCp_sp];exact mem_add.mpr (Or.inr hy))
 have hB2C2:(B2.sum : ℤ) - (C2.sum : ℤ)=(gv : ℤ)+s:=by
   have hb:=congrArg Multiset.sum (show B=gw::ₘ(B1+B2) by rw [hB_eq,hBp_sp])
   have hc:=congrArg Multiset.sum (show C=gv::ₘ(C1+C2) by rw [hC_eq,hCp_sp])
   rw [hB_sum,sum_cons,sum_add] at hb;rw [hC_sum,sum_cons,sum_add] at hc;clear * - hb hc hdiff;omega
 have hmk_mt : ∀ (d0 ex : ℕ) (X Y:Multiset ℕ),1≤ ex→ Y≠ 0 →
     (∀ x ∈ X,3≤ x)→ (∀ y ∈ Y,3≤ y)→ ex+X.sum=d0→ Y.sum=d0 →
     X+Y≤ Bp+Cp →
     (X=0∨ex≤ 2 ∨ ∃ u v,u ∈ X+Y∧v ∈ X+Y∧NoDivIn (Bp+Cp) u v) →
     _e d0 (ex::ₘX) Y:=by
   intro d0 ex X Y hex hY_ne hX3 hY3 hXs hYs hle hok
   have hX_pos : ∀ x ∈ X,0 < x:=fun x hx => by have:=hX3 x hx;clear * - this;omega
   have hY_pos : ∀ y ∈ Y,0 < y:=fun y hy => by have:=hY3 y hy;clear * - this;omega
   rcases hok with rfl | hex2 | ⟨u,v,hu,hv,hnd⟩
   · simp only [sum_zero,add_zero] at hXs;subst hXs;rw [← hYs];exact _be hY_ne hY_pos
   · refine _af hex hY_ne (fun w hw => ?_) hXs hYs;rcases mem_add.mp hw with h | h
     · have:=hX3 w h;clear * - this hex2;omega
     · have:=hY3 w h;clear * - this hex2;omega
   · exact _bE hex hY_ne hX_pos hY_pos hXs hYs hu hv hle hnd
 rcases hT1 with ⟨z1,hz1_mem,hz1_le,hC1'_ne,hT1_ok⟩;set C1':=C1.erase z1;have hz1_3:3≤ z1:=hC1_3 z1 hz1_mem;have hC1_cons:C1=z1::ₘC1':=(cons_erase hz1_mem).symm
 have hC1'_s:C1'.sum+z1=C1.sum:=by
   have:=congrArg Multiset.sum hC1_cons;rw [sum_cons] at this;clear * - this;omega
 have hC1'_c:C1'.card+1=C1.card:=by
   have:=congrArg Multiset.card hC1_cons;rw [card_cons] at this;clear * - this;omega
 set w1 : ℕ := ((gw : ℤ)+s - (z1 : ℤ)).toNat;set y1 : ℕ := ((z1 : ℤ) - s).toNat
 have hw1_eq:(w1 : ℤ)=(gw : ℤ)+s - (z1 : ℤ):=by dsimp [w1];clear * - hz1_le;omega
 have hy1_eq:(y1 : ℤ)=(z1 : ℤ) - s:=by dsimp [y1];clear * - hz1_3 hs_hi;omega
 have hw1_ge1:1≤ w1:=by clear * - hw1_eq hz1_le;omega
 have hy1_ge2:2≤ y1:=by clear * - hy1_eq hz1_3 hs_hi;omega
 have hy1w1:y1+w1=gw:=by clear * - hw1_eq hy1_eq;omega
 have hT1_sum:w1+B1.sum=C1'.sum:=by clear * - hw1_eq hC1'_s hdiff;omega
 have hC1'_3 : ∀ y ∈ C1',3≤ y:=fun y hy => hC1_3 y (mem_of_mem_erase hy)
 have hT1_le:B1+C1'≤ Bp+Cp:=by
   rw [hBp_sp,hCp_sp];exact add_le_add (le_add_right _ _) (le_trans (Multiset.erase_le z1 C1) (le_add_right _ _))
 have ht1:_e C1'.sum (w1::ₘB1) C1':=by
   refine hmk_mt C1'.sum w1 B1 C1' hw1_ge1 hC1'_ne hB1_3 hC1'_3 hT1_sum rfl hT1_le ?_;rcases hT1_ok with h0 | hw2 | ⟨u,v,hu,hv,hnd⟩
   · exact Or.inl h0
   · exact Or.inr (Or.inl (by clear * - hw1_eq hw2;omega))
   · exact Or.inr (Or.inr ⟨u,v,hu,hv,hnd⟩)
 have hd1_ge:B1.card+C1'.card≤ C1'.sum:=by
   have hgb:=_g hB1_3;have hgc:=_g hC1'_3;clear * - hgb hgc hT1_sum;omega
 rcases hT2 with ⟨y2,hy2_mem,hy2_le,hB2'_ne,hT2_ok⟩ | ⟨hgvs2,bt,hbt_mem,hbt_ge,hC2_ne,hT2_ok⟩
 ·
   set B2':=B2.erase y2;have hy2_3:3≤ y2:=hB2_3 y2 hy2_mem;have hB2_cons:B2=y2::ₘB2':=(cons_erase hy2_mem).symm
   have hB2'_s:B2'.sum+y2=B2.sum:=by
     have:=congrArg Multiset.sum hB2_cons;rw [sum_cons] at this;clear * - this;omega
   have hB2'_c:B2'.card+1=B2.card:=by
     have:=congrArg Multiset.card hB2_cons;rw [card_cons] at this;clear * - this;omega
   set v2 : ℕ := ((gv : ℤ)+s - (y2 : ℤ)).toNat;set z2 : ℕ := ((y2 : ℤ) - s).toNat
   have hv2_eq:(v2 : ℤ)=(gv : ℤ)+s - (y2 : ℤ):=by dsimp [v2];clear * - hy2_le;omega
   have hz2_eq:(z2 : ℤ)=(y2 : ℤ) - s:=by dsimp [z2];clear * - hy2_3 hs_hi;omega
   have hv2_ge1:1≤ v2:=by clear * - hv2_eq hy2_le;omega
   have hz2_ge2:2≤ z2:=by clear * - hz2_eq hy2_3 hs_hi;omega
   have hz2v2:z2+v2=gv:=by clear * - hv2_eq hz2_eq;omega
   have hsum0:y1+y2=z1+z2:=by clear * - hy1_eq hz2_eq;omega
   have hT2_sum:v2+C2.sum=B2'.sum:=by clear * - hv2_eq hB2'_s hB2C2;omega
   have hB2'_3 : ∀ x ∈ B2',3≤ x:=fun x hx => hB2_3 x (mem_of_mem_erase hx)
   have hT2_le:C2+B2'≤ Bp+Cp:=by
     rw [hBp_sp,hCp_sp,add_comm C2 B2'];exact add_le_add (le_trans (Multiset.erase_le y2 B2) (le_add_left _ _)) (le_add_left _ _)
   have ht2:_e B2'.sum B2' (v2::ₘC2):=by
     apply _E;refine hmk_mt B2'.sum v2 C2 B2' hv2_ge1 hB2'_ne hC2_3 hB2'_3 hT2_sum rfl hT2_le ?_;rcases hT2_ok with h0 | hv2' | ⟨u,v,hu,hv,hnd⟩
     · exact Or.inl h0
     · exact Or.inr (Or.inl (by clear * - hv2_eq hv2';omega))
     · exact Or.inr (Or.inr ⟨u,v,by rwa [add_comm C2 B2'],by rwa [add_comm C2 B2'],hnd⟩)
   have hB_eq':B=(y1+w1)::ₘy2::ₘ(B1+B2'):=by
     rw [hy1w1,hB_eq,hBp_sp,hB2_cons];simp only [← singleton_add];abel
   have hC_eq':C=z1::ₘ(z2+v2)::ₘ(C1'+C2):=by
     rw [hz2v2,hC_eq,hCp_sp,hC1_cons];simp only [← singleton_add];abel
   have hd_eq:y1+y2+C1'.sum+B2'.sum=d:=by
     have hb:=congrArg Multiset.sum hB_eq';rw [hB_sum,sum_cons,sum_cons,sum_add] at hb;clear * - hb hT1_sum;omega
   have hd2_ge:B2'.card+C2.card≤ B2'.sum:=by
     have hgb:=_g hB2'_3;have hgc:=_g hC2_3;clear * - hgb hgc hT2_sum;omega
   rcases hcards with ⟨h1,h2⟩ | ⟨h1,h2⟩
   · exact _c9 hy1_ge2 (by clear * - hy2_3;omega) (by clear * - hz1_3;omega) hz2_ge2
       hsum0 hB_eq' hC_eq' hd_eq hpq_s (by clear * - h1 hC1'_c;omega) (by clear * - h2 hB2'_c;omega)
       hd1_ge hd2_ge ht1 ht2
   · exact _bb (_c9 hy1_ge2 (by clear * - hy2_3;omega) (by clear * - hz1_3;omega) hz2_ge2
       hsum0 hB_eq' hC_eq' hd_eq (by clear * - hpq_s;omega)
       (by clear * - h1 hC1'_c;omega) (by clear * - h2 hB2'_c;omega) hd1_ge hd2_ge ht1 ht2)
 ·
   set B2':=B2.erase bt;have hB2_cons:B2=bt::ₘB2':=(cons_erase hbt_mem).symm
   have hB2'_s:B2'.sum+bt=B2.sum:=by
     have:=congrArg Multiset.sum hB2_cons;rw [sum_cons] at this;clear * - this;omega
   have hB2'_c:B2'.card+1=B2.card:=by
     have:=congrArg Multiset.card hB2_cons;rw [card_cons] at this;clear * - this;omega
   set y2 : ℕ := ((gv : ℤ)+s).toNat;set w2 : ℕ := ((bt : ℤ) - ((gv : ℤ)+s)).toNat
   have hy2_eq:(y2 : ℤ)=(gv : ℤ)+s:=by dsimp [y2];clear * - hgvs2;omega
   have hw2_eq:(w2 : ℤ)=(bt : ℤ) - ((gv : ℤ)+s):=by dsimp [w2];clear * - hbt_ge;omega
   have hy2_ge2:2≤ y2:=by clear * - hy2_eq hgvs2;omega
   have hw2_ge1:1≤ w2:=by clear * - hw2_eq hbt_ge;omega
   have hy2w2:y2+w2=bt:=by clear * - hy2_eq hw2_eq;omega
   have hsum0:y1+y2=z1+gv:=by clear * - hy1_eq hy2_eq;omega
   have hT2_sum:w2+B2'.sum=C2.sum:=by clear * - hw2_eq hB2'_s hB2C2;omega
   have hB2'_3 : ∀ x ∈ B2',3≤ x:=fun x hx => hB2_3 x (mem_of_mem_erase hx)
   have hT2_le:B2'+C2≤ Bp+Cp:=by
     rw [hBp_sp,hCp_sp];exact add_le_add (le_trans (Multiset.erase_le bt B2) (le_add_left _ _)) (le_add_left _ _)
   have ht2:_e C2.sum (w2::ₘB2') C2:=by
     refine hmk_mt C2.sum w2 B2' C2 hw2_ge1 hC2_ne hB2'_3 hC2_3 hT2_sum rfl hT2_le ?_;rcases hT2_ok with h0 | hw2' | ⟨u,v,hu,hv,hnd⟩
     · exact Or.inl h0
     · exact Or.inr (Or.inl (by clear * - hw2_eq hw2';omega))
     · exact Or.inr (Or.inr ⟨u,v,hu,hv,hnd⟩)
   have hB_eq':B=(y1+w1)::ₘ(y2+w2)::ₘ(B1+B2'):=by
     rw [hy1w1,hy2w2,hB_eq,hBp_sp,hB2_cons];simp only [← singleton_add];abel
   have hC_eq':C=z1::ₘgv::ₘ(C1'+C2):=by
     rw [hC_eq,hCp_sp,hC1_cons];simp only [← singleton_add];abel
   have hd_eq:y1+y2+C1'.sum+C2.sum=d:=by
     have hc:=congrArg Multiset.sum hC_eq';rw [hC_sum,sum_cons,sum_cons,sum_add] at hc;clear * - hc hsum0;omega
   have hd2_ge:B2'.card+C2.card≤ C2.sum:=by
     have hgb:=_g hB2'_3;have hgc:=_g hC2_3;clear * - hgb hgc hT2_sum;omega
   rcases hcards with ⟨h1,h2⟩ | ⟨h1,h2⟩
   · exact _c8 hy1_ge2 hy2_ge2 (by clear * - hz1_3;omega) (by clear * - hgv3;omega)
       hsum0 hB_eq' hC_eq' hd_eq hpq_s (by clear * - h1 hC1'_c;omega) (by clear * - h2 hB2'_c;omega)
       hd1_ge hd2_ge ht1 ht2
   · exact _bb (_c8 hy1_ge2 hy2_ge2 (by clear * - hz1_3;omega) (by clear * - hgv3;omega)
       hsum0 hB_eq' hC_eq' hd_eq (by clear * - hpq_s;omega)
       (by clear * - h1 hC1'_c;omega) (by clear * - h2 hB2'_c;omega) hd1_ge hd2_ge ht1 ht2)

private lemma _az {d p q gw gv : ℕ} {p1B p1C p2B p2C LbM LcM:Multiset ℕ}
   (hp4:4≤ p) (hpq:p≤ q)
   (hBs:gw+p1B.sum+p2B.sum+LbM.sum=d)
   (hCs:gv+p1C.sum+p2C.sum+LcM.sum=d)
   (hcard_tot:LbM.card+LcM.card+6=p+q)
   (_hLb_lt:LbM.card < p - 3) :
   2 * ((p1C.sum+_f (LcM.sort (· ≤ ·)) (p - 3 - LbM.card) : ℤ) -
     (p1B.sum+_d (LbM.sort (· ≤ ·)) LbM.card : ℤ)) ≤
     (gw : ℤ) - (gv : ℤ)+(p1C.sum : ℤ)+(p2B.sum : ℤ) -
     (p1B.sum : ℤ) - (p2C.sum : ℤ) - (LbM.sum : ℤ):=by
 set Lc:=LcM.sort (· ≤ ·)
 have hLc_len:Lc.length=LcM.card:=length_sort (· ≤ ·)
 have hLc_s:Lc.Pairwise (· ≤ ·):=pairwise_sort LcM (· ≤ ·)
 have hLb_all:_d (LbM.sort (· ≤ ·)) LbM.card=LbM.sum:=by
   unfold _d;rw [length_sort,Nat.sub_self,List.drop_zero,← sum_coe,sort_eq]
 set r:=p - 3 - LbM.card
 have hr_le:r≤ LcM.card:=by clear * - hcard_tot hp4 hpq;omega
 have hsum_Lc:=_aq (M:=LcM) hr_le
 have hcomp:_f Lc r≤ _d Lc (LcM.card - r):=by
   have hle1:_f Lc r≤ _d Lc r:=_ab hLc_s (by rw [hLc_len];exact hr_le)
   have hr_le_rem:r≤ LcM.card - r:=by dsimp [r];clear * - hcard_tot hp4 hpq;omega
   have hle2:_d Lc r≤ _d Lc (LcM.card - r):=_bn Lc hr_le_rem;exact le_trans hle1 hle2
 have hsum_Lc':_f (LcM.sort (· ≤ ·)) (p - 3 - LbM.card) +
     _d (LcM.sort (· ≤ ·)) (LcM.card - (p - 3 - LbM.card))=LcM.sum:=hsum_Lc
 have hcomp':_f (LcM.sort (· ≤ ·)) (p - 3 - LbM.card) ≤
     _d (LcM.sort (· ≤ ·)) (LcM.card - (p - 3 - LbM.card)):=hcomp
 dsimp only [Lc,r];rw [hLb_all];clear * - hBs hCs hsum_Lc' hcomp';omega

private lemma _bQ {d p q gw gv : ℕ} {p1B p1C p2B p2C LbM LcM:Multiset ℕ}
   (hp4:4≤ p) (hpq:p≤ q)
   (hBs:gw+p1B.sum+p2B.sum+LbM.sum=d)
   (hCs:gv+p1C.sum+p2C.sum+LcM.sum=d)
   (hcard_tot:LbM.card+LcM.card+6=p+q)
   (_hLc_lt:LcM.card < p - 3) :
   (gw : ℤ) - (gv : ℤ)+(p1C.sum : ℤ)+(p2B.sum : ℤ) -
     (p1B.sum : ℤ) - (p2C.sum : ℤ)+(LcM.sum : ℤ) ≤
     2 * ((p1C.sum+_d (LcM.sort (· ≤ ·)) LcM.card : ℤ) -
       (p1B.sum+_f (LbM.sort (· ≤ ·)) (p - 3 - LcM.card) : ℤ)):=by
 set Lb:=LbM.sort (· ≤ ·)
 have hLb_len:Lb.length=LbM.card:=length_sort (· ≤ ·)
 have hLb_s:Lb.Pairwise (· ≤ ·):=pairwise_sort LbM (· ≤ ·)
 have hLc_all:_d (LcM.sort (· ≤ ·)) LcM.card=LcM.sum:=by
   unfold _d;rw [length_sort,Nat.sub_self,List.drop_zero,← sum_coe,sort_eq]
 set k:=p - 3 - LcM.card
 have hk_le:k≤ LbM.card:=by clear * - hcard_tot hp4 hpq;omega
 have hsum_Lb:=_aq (M:=LbM) hk_le
 have hcomp:_f Lb k≤ _d Lb (LbM.card - k):=by
   have hle1:_f Lb k≤ _d Lb k:=_ab hLb_s (by rw [hLb_len];exact hk_le)
   have hk_le_rem:k≤ LbM.card - k:=by dsimp [k];clear * - hcard_tot hp4 hpq;omega
   have hle2:_d Lb k≤ _d Lb (LbM.card - k):=_bn Lb hk_le_rem;exact le_trans hle1 hle2
 have hsum_Lb':_f (LbM.sort (· ≤ ·)) (p - 3 - LcM.card) +
     _d (LbM.sort (· ≤ ·)) (LbM.card - (p - 3 - LcM.card))=LbM.sum:=hsum_Lb
 have hcomp':_f (LbM.sort (· ≤ ·)) (p - 3 - LcM.card) ≤
     _d (LbM.sort (· ≤ ·)) (LbM.card - (p - 3 - LcM.card)):=hcomp
 dsimp only [Lb,k];rw [hLc_all];clear * - hBs hCs hsum_Lb' hcomp';omega

private lemma _bw {M:Multiset ℕ} {g : ℕ}
   (hM3 : ∀ x ∈ M,3≤ x) (hg:g ∈ M) :
   ∃ d ∈ M,d ∣ g ∧ ∀ t ∈ M,t ∣ d→ t=d:=by
 set S:=M.filter (fun t => t ∣ g);have hS_ne:S≠ 0:=_s (Multiset.mem_filter.mpr ⟨hg,dvd_refl g⟩);rcases _au hS_ne with ⟨d,hd_S,hd_min⟩;rcases Multiset.mem_filter.mp hd_S with ⟨hd_M,hd_g⟩;refine ⟨d,hd_M,hd_g,fun t ht htd => ?_⟩;have htg:t ∣ g:=dvd_trans htd hd_g;have hle1:d≤ t:=hd_min t (Multiset.mem_filter.mpr ⟨ht,htg⟩)
 have hle2:t≤ d:=Nat.le_of_dvd (by have:=hM3 d hd_M;clear * - this;omega) htd
 clear * - hle1 hle2;omega

private lemma _bL {gv m : ℕ} {B_tie C_tie:Multiset ℕ}
   (hgv4:4≤ gv) (_hm1:1≤ m) (hB_c2:2≤ B_tie.card)
   (hB_ge : ∀ x ∈ B_tie,gv - 1≤ x)
   (hC_eq:C_tie=gv::ₘMultiset.replicate m (gv - 1))
   (hsum_eq:B_tie.sum=C_tie.sum) :
   ∃ t,1≤ t∧t+2≤ gv ∧
     _b (B_tie.sum+t+1) ((t+1)::ₘB_tie) ((t+1)::ₘC_tie) (t+1) (t+1):=by
 set y:=gv - 1
 have hy3:3≤ y:=by dsimp [y];clear * - hgv4;omega
 have hC_sum:C_tie.sum=(m+1) * y+1:=by
   rw [hC_eq,sum_cons,sum_replicate,smul_eq_mul,add_mul,one_mul];dsimp [y];clear * - hgv4;omega

 have hex_b0 : ∃ b0 ∈ B_tie,b0 % y≠ 0:=by
   by_contra h;push Not at h
   have hd:y ∣ B_tie.sum:=Multiset.dvd_sum (fun x hx => Nat.dvd_of_mod_eq_zero (h x hx));rw [hsum_eq,hC_sum] at hd;have h1:y ∣ ((m+1) * y):=dvd_mul_left y (m+1);have h2:y ∣ 1:=(Nat.dvd_add_right h1).mp hd;have:=Nat.le_of_dvd Nat.one_pos h2;clear * - this hy3;omega
 rcases hex_b0 with ⟨b0,hb0_mem,hb0_mod⟩;set q_b:=b0 / y;set t:=b0 % y
 have ht1:1≤ t:=by dsimp [t];clear * - hb0_mod;omega
 have ht_lt:t < y:=Nat.mod_lt b0 (by clear * - hy3;omega)
 have ht_le:t+2≤ gv:=by dsimp [y] at ht_lt;clear * - ht_lt hgv4;omega
 have hb0_div:q_b * y+t=b0:=by
   dsimp [q_b,t];rw [mul_comm];exact Nat.div_add_mod b0 y
 have hb0_ge_y:y≤ b0:=hB_ge b0 hb0_mem
 have hqb_ge1:1≤ q_b:=by
   by_contra h0;have:q_b=0:=Nat.eq_zero_of_not_pos h0
   rw [this,zero_mul,zero_add] at hb0_div;clear * - hb0_div ht_lt hb0_ge_y;omega

 set brR:=B_tie.erase b0
 have hbrR_ne:brR≠ 0:=by
   intro h0;have:=congrArg Multiset.card (cons_erase hb0_mem).symm;rw [show B_tie.erase b0=brR from rfl,h0,card_cons,card_zero] at this;clear * - this hB_c2;omega
 rcases exists_mem_of_ne_zero hbrR_ne with ⟨b1,hb1_mem⟩
 have hbrR_ge_y:y≤ brR.sum:=le_trans (hB_ge b1 (mem_of_mem_erase hb1_mem))
   (single_le_sum (fun _ _ => Nat.zero_le _) b1 hb1_mem)
 have hb0_add_brR:b0+brR.sum=B_tie.sum:=by
   have:=congrArg Multiset.sum (cons_erase hb0_mem).symm;rw [sum_cons] at this;exact this.symm
 have hqb_le_m:q_b≤ m:=by
   by_contra hgt
   have h1:(m+1) * y≤ q_b * y:=Nat.mul_le_mul_right y (by omega)
   clear * - h1 hb0_div hb0_add_brR hbrR_ge_y hsum_eq hC_sum ht1 hy3;omega

 set crL:=Multiset.replicate q_b y;set crR:=gv::ₘMultiset.replicate (m - q_b) y
 have hC_sp:C_tie=crL+crR:=by
   rw [hC_eq];dsimp [crL,crR,y]
   rw [add_cons,← replicate_add,show q_b+(m - q_b)=m by clear * - hqb_le_m;omega]
 have hB_sp:B_tie={b0}+brR:=by rw [singleton_add,cons_erase hb0_mem]
 have hL_sum:t+crL.sum=b0:=by
   dsimp [crL];rw [sum_replicate,smul_eq_mul];exact by clear * - hb0_div;omega
 have hR_sum:t+brR.sum=crR.sum:=by
   have hc:=congrArg Multiset.sum hC_sp;rw [sum_add] at hc;clear * - hc hL_sum hb0_add_brR hsum_eq;omega
 have hmtL:_e b0 {b0} (t::ₘcrL):=by
   apply _E
   have hpos : ∀ z ∈ t::ₘcrL,0 < z:=fun z hz => by
     rcases mem_cons.mp hz with rfl | hz
     · clear * - ht1;omega
     · rw [(mem_replicate.mp hz).2];clear * - hy3;omega
   have hmt0:=_bk (L:=t::ₘcrL) cons_ne_zero hpos
   have hs:(t::ₘcrL).sum=b0:=by rw [sum_cons];exact hL_sum
   exact _T hs (by simpa [hs] using hmt0)
 have hmtR:_e crR.sum (t::ₘbrR) crR:=by
   refine _af ht1 cons_ne_zero (fun w hw => ?_) hR_sum rfl;rcases mem_add.mp hw with h | h
   · have:=hB_ge w (mem_of_mem_erase h);clear * - this ht_lt;omega
   · rcases mem_cons.mp h with rfl | h
     · dsimp [y] at ht_lt;clear * - ht_lt hgv4;omega
     · rw [(mem_replicate.mp h).2];clear * - ht_lt;omega
 have hd_eq:b0+1+crR.sum=B_tie.sum+t+1:=by
   clear * - hR_sum hb0_add_brR;omega
 refine ⟨t,ht1,ht_le,?_⟩
 have hsplit:=_Y ht1 (by clear * - hb0_ge_y hy3;omega) hmtL hmtR
 rw [← hB_sp,← hC_sp] at hsplit;exact _X hd_eq hsplit

private lemma _K {M:Multiset ℕ} {x y : ℕ}
   (hM3 : ∀ g ∈ M,3≤ g) (hne:x≠ y) (hdiff:(x : ℤ) - (y : ℤ)≤ 2∧(y : ℤ) - (x : ℤ)≤ 2) :
   NoDivIn M x y:=fun g hg ⟨hgx,hgy⟩ => by
 have hg3:3≤ g:=hM3 g hg
 by_cases hxy:y≤ x
 · have hd:g ∣ (x - y):=Nat.dvd_sub hgx hgy
   have hle:=Nat.le_of_dvd (by clear * - hne hxy;omega) hd
   clear * - hle hg3 hdiff;omega
 · have hd:g ∣ (y - x):=Nat.dvd_sub hgy hgx
   have hle:=Nat.le_of_dvd (by clear * - hne hxy;omega) hd
   clear * - hle hg3 hdiff;omega

private lemma _bA {d p q s_rem gv f1 k a1 b1 a2 b2 : ℕ}
   {B C Bp Cp p1B p1C p2B p2C LbM LcM:Multiset ℕ}
   (hgv4:4≤ gv) (hp4:4≤ p) (hpq:p≤ q) (hf1:f1=p∨f1=q)
   (hB_eq:B=(gv+1)::ₘBp) (hC_eq:C=gv::ₘCp)
   (hBp_eq:Bp=p1B+p2B+LbM) (hCp_eq:Cp=p1C+p2C+LcM)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hpq_s:p+q+s_rem=d)
   (hBC_pq:B.card+C.card=p+q)
   (hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ gv+1) (hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ gv)
   (hp1_card:p1B.card+p1C.card=2) (hp2_card:p2B.card+p2C.card=2)
   (hp1_le:a1::ₘb1::ₘ0≤ p1B+p1C) (hnd1:NoDivIn (Bp+Cp) a1 b1)
   (hp2_le:a2::ₘb2::ₘ0≤ p2B+p2C) (hnd2:NoDivIn (Bp+Cp) a2 b2)
   (hLb_all : ∀ x ∈ LbM,x=gv) (hLc_all : ∀ y ∈ LcM,y=gv)
   (hk_lo:f1 - 3 - min (f1 - 3) LcM.card≤ k) (hk_lt:k < min (f1 - 3) LbM.card)
   (hL_eq:(p1C.sum+_f (LcM.sort (· ≤ ·)) (f1 - 3 - k) : ℤ) -
     (p1B.sum+_d (LbM.sort (· ≤ ·)) k : ℤ)=(gv : ℤ)+1)
   (hU_eq:(p1C.sum+_d (LcM.sort (· ≤ ·)) (f1 - 3 - (k+1)) : ℤ) -
     (p1B.sum+_f (LbM.sort (· ≤ ·)) (k+1) : ℤ) = -((gv : ℤ) - 1))
   (hside:p2C=0∨p2B=0) :
   _p d p q s_rem B C:=by
 have hB_ge3 : ∀ x ∈ Bp,3≤ x:=fun x hx => (hB_bd x hx).1;have hC_ge3 : ∀ y ∈ Cp,3≤ y:=fun y hy => (hC_bd y hy).1
 set Lb:=LbM.sort (· ≤ ·);set Lc:=LcM.sort (· ≤ ·)
 have hLb_len:Lb.length=LbM.card:=length_sort (· ≤ ·)
 have hLc_len:Lc.length=LcM.card:=length_sort (· ≤ ·)
 have hLb_coe:(Lb:Multiset ℕ)=LbM:=sort_eq LbM (· ≤ ·)
 have hLc_coe:(Lc:Multiset ℕ)=LcM:=sort_eq LcM (· ≤ ·)
 set r:=f1 - 3 - k
 have hk_lt_Lb:k < Lb.length:=by rw [hLb_len];exact lt_of_lt_of_le hk_lt (Nat.min_le_right _ _)
 have hk_lt_m1:k < f1 - 3:=lt_of_lt_of_le hk_lt (Nat.min_le_left _ _)
 have hr_ge1:1≤ r:=by dsimp [r];clear * - hk_lt_m1;omega
 have hr_le_Lc:r≤ Lc.length:=by rw [hLc_len];dsimp [r];clear * - hk_lo;omega
 have hcard_tot:LbM.card+LcM.card+6=p+q:=by
   have h1:=congrArg Multiset.card (show B=(gv+1)::ₘ(p1B+p2B+LbM) by rw [hB_eq,hBp_eq])
   have h2:=congrArg Multiset.card (show C=gv::ₘ(p1C+p2C+LcM) by rw [hC_eq,hCp_eq])
   simp only [card_cons,card_add] at h1 h2;clear * - h1 h2 hp1_card hp2_card hBC_pq;omega
 have hgv_in_Lb:gv ∈ LbM:=by
   have hpos:0 < Lb.length:=by clear * - hk_lt_Lb;omega
   have hm:Lb[0]'hpos ∈ LbM:=by rw [← hLb_coe];exact mem_coe.mpr (getElem_mem hpos)
   rwa [hLb_all _ hm] at hm
 have hgv_in_Lc:gv ∈ LcM:=by
   have hpos:0 < Lc.length:=by clear * - hr_ge1 hr_le_Lc;omega
   have hm:Lc[0]'hpos ∈ LcM:=by rw [← hLc_coe];exact mem_coe.mpr (getElem_mem hpos)
   rwa [hLc_all _ hm] at hm
 have hLb_rep:LbM=Multiset.replicate LbM.card gv:=_j hLb_all;have hLc_rep:LcM=Multiset.replicate LcM.card gv:=_j hLc_all;rcases hside with hp2C0 | hp2B0
 ·
   set B1Lf:=Multiset.replicate k gv;set B2Lf:=Multiset.replicate (LbM.card - k) gv;set C1Lf:=Multiset.replicate r gv;set C2Lf:=Multiset.replicate (LcM.card - r) gv
   have hB_sp:LbM=B1Lf+B2Lf:=by
     dsimp [B1Lf,B2Lf];rw [← replicate_add,show k+(LbM.card - k)=LbM.card by rw [← hLb_len];clear * - hk_lt_Lb;omega];exact hLb_rep
   have hC_sp:LcM=C1Lf+C2Lf:=by
     dsimp [C1Lf,C2Lf];rw [← replicate_add,show r+(LcM.card - r)=LcM.card by rw [← hLc_len];clear * - hr_le_Lc;omega];exact hLc_rep
   set B1L:=p1B+B1Lf;set B2L:=p2B+B2Lf;set C1L:=p1C+C1Lf;set C2L:=p2C+C2Lf
   have hBp_L:Bp=B1L+B2L:=by rw [hBp_eq,hB_sp];dsimp [B1L,B2L];abel
   have hCp_L:Cp=C1L+C2L:=by rw [hCp_eq,hC_sp];dsimp [C1L,C2L];abel
   have hms_Lc:_f Lc r=r * gv :=
     _N (fun y hy => hLc_all y (by rw [← hLc_coe];exact mem_coe.mpr hy)) hr_le_Lc
   have hmx_Lb:_d Lb k=k * gv :=
     _M (fun x hx => hLb_all x (by rw [← hLb_coe];exact mem_coe.mpr hx)) (by clear * - hk_lt_Lb;omega)
   have hdiff_L:(C1L.sum : ℤ) - (B1L.sum : ℤ)=((gv+1 : ℕ) : ℤ)+0:=by
     simp only [B1L,C1L,B1Lf,C1Lf,sum_add,sum_replicate,smul_eq_mul,add_zero];rw [hms_Lc,hmx_Lb] at hL_eq;exact hL_eq
   have hcards_L:(B1L.card+C1L.card+1=p∧B2L.card+C2L.card+1=q) ∨
       (B1L.card+C1L.card+1=q∧B2L.card+C2L.card+1=p):=by
     have h1:B1L.card+C1L.card+1=f1:=by
       simp only [B1L,C1L,B1Lf,C1Lf,card_add,card_replicate];dsimp [r];clear * - hp1_card hk_lt_m1 hp4 hpq hf1;omega
     have h2:B2L.card+C2L.card+1=p+q - f1:=by
       have ht:B1L.card+C1L.card+1+(B2L.card+C2L.card+1)=p+q:=by
         have hb:=congrArg Multiset.card (show B=(gv+1)::ₘ(B1L+B2L) by rw [hB_eq,hBp_L])
         have hc:=congrArg Multiset.card (show C=gv::ₘ(C1L+C2L) by rw [hC_eq,hCp_L])
         simp only [card_cons,card_add] at hb hc;clear * - hb hc hBC_pq;omega
       clear * - h1 ht;omega
     rcases hf1 with rfl | rfl
     · exact Or.inl ⟨h1,by clear * - h2;omega⟩
     · exact Or.inr ⟨h1,by clear * - h2;omega⟩
   have hgv_C1Lf:gv ∈ C1Lf:=mem_replicate.mpr ⟨by clear * - hr_ge1;omega,rfl⟩
   have hgv_B2Lf:gv ∈ B2Lf:=mem_replicate.mpr ⟨by rw [← hLb_len];clear * - hk_lt_Lb;omega,rfl⟩
   have hC1L'_ne:C1L.erase gv≠ 0:=by
     intro h0
     have hC1s:C1L.sum=gv:=by
       have hmem:gv ∈ C1L:=mem_add.mpr (Or.inr hgv_C1Lf);have:=congrArg Multiset.sum (cons_erase hmem).symm;rw [h0,sum_cons,sum_zero,add_zero] at this;exact this
     clear * - hdiff_L hC1s;omega
   have hp1_in_C1L':a1 ∈ B1L+C1L.erase gv∧b1 ∈ B1L+C1L.erase gv:=by
     have h1:B1L+C1L.erase gv=(p1B+p1C)+(B1Lf+C1Lf.erase gv):=by
       dsimp [B1L,C1L];rw [erase_add_right_pos p1C hgv_C1Lf];abel
     rw [h1]
     exact ⟨mem_add.mpr (Or.inl (mem_of_le hp1_le (mem_cons_self _ _))),
       mem_add.mpr (Or.inl (mem_of_le hp1_le (mem_cons_of_mem (mem_cons_self _ _))))⟩
   have hT1 : ∃ z1 ∈ C1L,(z1 : ℤ)≤ ((gv+1 : ℕ) : ℤ)+0 - 1∧C1L.erase z1≠ 0 ∧
       (B1L=0∨((gv+1 : ℕ) : ℤ)+0 - (z1 : ℤ)≤ 2 ∨
         ∃ u1 v1,u1 ∈ B1L+C1L.erase z1∧v1 ∈ B1L+C1L.erase z1∧NoDivIn (Bp+Cp) u1 v1) :=
     ⟨gv,mem_add.mpr (Or.inr hgv_C1Lf),by omega,hC1L'_ne,
       Or.inr (Or.inr ⟨a1,b1,hp1_in_C1L'.1,hp1_in_C1L'.2,hnd1⟩)⟩

   have hp2B_eq:p2B=a2::ₘb2::ₘ0:=by
     rw [hp2C0,add_zero] at hp2_le
     have hc:(a2::ₘb2::ₘ0:Multiset ℕ).card=p2B.card:=by
       rw [hp2C0,card_zero,add_zero] at hp2_card;simpa using hp2_card.symm
     exact (Multiset.eq_of_le_of_card_le hp2_le (le_of_eq hc.symm)).symm
   have hB2C2:(B2L.sum : ℤ) - (C2L.sum : ℤ)=(gv : ℤ):=by
     have hb:=congrArg Multiset.sum (show B=(gv+1)::ₘ(B1L+B2L) by rw [hB_eq,hBp_L])
     have hc:=congrArg Multiset.sum (show C=gv::ₘ(C1L+C2L) by rw [hC_eq,hCp_L])
     rw [hB_sum,sum_cons,sum_add] at hb;rw [hC_sum,sum_cons,sum_add] at hc;clear * - hb hc hdiff_L;omega
   have ha2_bd:3≤ a2∧a2≤ gv+1:=hB_bd a2 (by rw [hBp_eq,hp2B_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_cons_self _ _)))))
   have hb2_bd:3≤ b2∧b2≤ gv+1:=hB_bd b2 (by rw [hBp_eq,hp2B_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_cons_of_mem (mem_cons_self _ _))))))

   by_cases hgt:a2=gv+1∨b2=gv+1
   · have hgv1_in:gv+1 ∈ B2L:=by
       dsimp [B2L];rw [hp2B_eq];rcases hgt with rfl | rfl
       · exact mem_add.mpr (Or.inl (mem_cons_self _ _))
       · exact mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_self _ _)))
     have hC2L_ne:C2L≠ 0:=by
       intro h0;rw [h0,sum_zero] at hB2C2;have h1:gv+1≤ B2L.sum:=single_le_sum (fun _ _ => Nat.zero_le _) (gv+1) hgv1_in;clear * - h1 hB2C2;omega
     exact _z (s:=0) (by clear * - hgv4;omega) (by omega) (by omega)
       hB_eq hC_eq hBp_L hCp_L hB_sum hC_sum hpq_s hcards_L hB_ge3 hC_ge3 hdiff_L hT1
       (Or.inr ⟨by clear * - hgv4;omega,gv+1,hgv1_in,by omega,hC2L_ne,Or.inr (Or.inl (by omega))⟩)
   ·
     push Not at hgt
     have hB2_sum_ex:a2+b2+(LbM.card - k) * gv=gv+(LcM.card - r) * gv:=by
       have h1:B2L.sum=a2+b2+(LbM.card - k) * gv:=by
         simp only [B2L,hp2B_eq,B2Lf,sum_add,sum_cons,sum_zero,sum_replicate,smul_eq_mul,add_zero]
       have h2:C2L.sum=(LcM.card - r) * gv:=by
         simp only [C2L,hp2C0,C2Lf,zero_add,sum_replicate,smul_eq_mul]
       clear * - hB2C2 h1 h2;omega
     have hnot_both : ¬ (a2=gv∧b2=gv):=fun ⟨h1,h2⟩ =>
       hnd2 gv (by rw [hBp_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr hgv_in_Lb))))
         ⟨h1 ▸ dvd_refl gv,h2 ▸ dvd_refl gv⟩
     have ha2b2_eq:a2+b2=gv:=by
       have hlt2:a2+b2 < 2 * gv:=by clear * - ha2_bd hb2_bd hgt hnot_both;omega
       have hd:gv ∣ (a2+b2):=by
         by_cases hle:LbM.card - k≤ LcM.card - r+1
         · refine ⟨(LcM.card - r+1) - (LbM.card - k),?_⟩
           have h1:((LcM.card - r+1) - (LbM.card - k)) * gv+(LbM.card - k) * gv=(LcM.card - r+1) * gv:=by
             rw [← add_mul,Nat.sub_add_cancel hle]
           have h2:(LcM.card - r+1) * gv=gv+(LcM.card - r) * gv:=by ring
           rw [mul_comm];clear * - h1 h2 hB2_sum_ex;omega
         · exfalso
           have h1:(LcM.card - r+2) * gv≤ (LbM.card - k) * gv:=Nat.mul_le_mul_right gv (by omega)
           have h2:(LcM.card - r+2) * gv=2 * gv+(LcM.card - r) * gv:=by ring
           clear * - h1 h2 hB2_sum_ex ha2_bd hb2_bd;omega
       rcases hd with ⟨m,hm⟩
       have hm1:m=1:=by
         by_contra hne
         have h02:m=0∨2≤ m:=by omega
         rcases h02 with rfl | hm2
         · rw [mul_zero] at hm;clear * - hm ha2_bd;omega
         · have:2 * gv≤ gv * m:=calc 2 * gv≤ m * gv:=Nat.mul_le_mul_right gv hm2
             _=gv * m:=mul_comm m gv
           clear * - this hm hlt2;omega
       rw [hm1,mul_one] at hm;exact hm

     have hnd_b2_gv:NoDivIn (Bp+Cp) b2 gv:=fun g hg ⟨hgb,hgv_d⟩ => by
       have hga:g ∣ a2:=by
         have:=Nat.dvd_sub hgv_d hgb;rwa [show gv - b2=a2 by clear * - ha2b2_eq;omega] at this
       exact hnd2 g hg ⟨hga,hgb⟩
     have ha2_in:a2 ∈ B2L:=by dsimp [B2L];rw [hp2B_eq];exact mem_add.mpr (Or.inl (mem_cons_self _ _))
     have hB2L'_eq:B2L.erase a2=(b2::ₘ0)+B2Lf:=by
       show (p2B+B2Lf).erase a2=(b2::ₘ0)+B2Lf
       rw [hp2B_eq,erase_add_left_pos B2Lf (mem_cons_self _ _),erase_cons_head]
     have hB2L'_ne:B2L.erase a2≠ 0:=by rw [hB2L'_eq,cons_add];exact cons_ne_zero
     exact _z (s:=0) (by clear * - hgv4;omega) (by omega) (by omega)
       hB_eq hC_eq hBp_L hCp_L hB_sum hC_sum hpq_s hcards_L hB_ge3 hC_ge3 hdiff_L hT1
       (Or.inl ⟨a2,ha2_in,by clear * - ha2b2_eq hb2_bd;omega,hB2L'_ne,
         Or.inr (Or.inr ⟨b2,gv,
           by rw [hB2L'_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inl (mem_cons_self _ _)))),
           by rw [hB2L'_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr hgv_B2Lf))),
           hnd_b2_gv⟩)⟩)
 ·
   set B1Uf:=Multiset.replicate (k+1) gv;set B2Uf:=Multiset.replicate (LbM.card - (k+1)) gv;set C1Uf:=Multiset.replicate (r - 1) gv;set C2Uf:=Multiset.replicate (LcM.card - (r - 1)) gv
   have hB_sp:LbM=B1Uf+B2Uf:=by
     show LbM=Multiset.replicate (k+1) gv+Multiset.replicate (LbM.card - (k+1)) gv
     rw [← replicate_add,show k+1+(LbM.card - (k+1))=LbM.card by rw [← hLb_len];clear * - hk_lt_Lb;omega];exact hLb_rep
   have hC_sp:LcM=C1Uf+C2Uf:=by
     dsimp [C1Uf,C2Uf];rw [← replicate_add,show r - 1+(LcM.card - (r - 1))=LcM.card by rw [← hLc_len];clear * - hr_ge1 hr_le_Lc;omega];exact hLc_rep
   set B1U:=p1B+B1Uf;set B2U:=p2B+B2Uf;set C1U:=p1C+C1Uf;set C2U:=p2C+C2Uf
   have hBp_U:Bp=B2U+B1U:=by rw [hBp_eq,hB_sp];dsimp [B1U,B2U];abel
   have hCp_U:Cp=C2U+C1U:=by rw [hCp_eq,hC_sp];dsimp [C1U,C2U];abel
   have hr_sub:f1 - 3 - (k+1)=r - 1:=by dsimp [r];clear * - hk_lt_m1;omega
   have hms_Lb:_f Lb (k+1)=(k+1) * gv :=
     _N (fun x hx => hLb_all x (by rw [← hLb_coe];exact mem_coe.mpr hx)) (by clear * - hk_lt_Lb;omega)
   have hmx_Lc:_d Lc (r - 1)=(r - 1) * gv :=
     _M (fun y hy => hLc_all y (by rw [← hLc_coe];exact mem_coe.mpr hy)) (by clear * - hr_ge1 hr_le_Lc;omega)
   have hB1C1_U:(C1U.sum : ℤ) - (B1U.sum : ℤ) = -((gv : ℤ) - 1):=by
     simp only [B1U,C1U,B1Uf,C1Uf,sum_add,sum_replicate,smul_eq_mul];rw [hr_sub,hmx_Lc,hms_Lb] at hU_eq;exact hU_eq
   have hdiff_U:(C2U.sum : ℤ) - (B2U.sum : ℤ)=((gv+1 : ℕ) : ℤ)+(-1):=by
     have hb:=congrArg Multiset.sum (show B=(gv+1)::ₘ(B2U+B1U) by rw [hB_eq,hBp_U])
     have hc:=congrArg Multiset.sum (show C=gv::ₘ(C2U+C1U) by rw [hC_eq,hCp_U])
     rw [hB_sum,sum_cons,sum_add] at hb;rw [hC_sum,sum_cons,sum_add] at hc;clear * - hb hc hB1C1_U;omega
   have hcards_U:(B2U.card+C2U.card+1=p∧B1U.card+C1U.card+1=q) ∨
       (B2U.card+C2U.card+1=q∧B1U.card+C1U.card+1=p):=by
     have h1:B1U.card+C1U.card+1=f1:=by
       simp only [B1U,C1U,B1Uf,C1Uf,card_add,card_replicate];dsimp [r];clear * - hp1_card hk_lt_m1 hp4 hpq hf1;omega
     have h2:B2U.card+C2U.card+1=p+q - f1:=by
       have ht:B2U.card+C2U.card+1+(B1U.card+C1U.card+1)=p+q:=by
         have hb:=congrArg Multiset.card (show B=(gv+1)::ₘ(B2U+B1U) by rw [hB_eq,hBp_U])
         have hc:=congrArg Multiset.card (show C=gv::ₘ(C2U+C1U) by rw [hC_eq,hCp_U])
         simp only [card_cons,card_add] at hb hc;clear * - hb hc hBC_pq;omega
       clear * - h1 ht;omega
     rcases hf1 with rfl | rfl
     · exact Or.inr ⟨by clear * - h2;omega,h1⟩
     · exact Or.inl ⟨by clear * - h2;omega,h1⟩
   have hp2C_eq:p2C=a2::ₘb2::ₘ0:=by
     rw [hp2B0,zero_add] at hp2_le
     have hc:(a2::ₘb2::ₘ0:Multiset ℕ).card=p2C.card:=by
       rw [hp2B0,card_zero,zero_add] at hp2_card;simpa using hp2_card.symm
     exact (Multiset.eq_of_le_of_card_le hp2_le (le_of_eq hc.symm)).symm
   have ha2_bd:3≤ a2∧a2≤ gv:=hC_bd a2 (by rw [hCp_eq,hp2C_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_cons_self _ _)))))
   have hb2_bd:3≤ b2∧b2≤ gv:=hC_bd b2 (by rw [hCp_eq,hp2C_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_cons_of_mem (mem_cons_self _ _))))))
   have hnot_both : ¬ (a2=gv∧b2=gv):=fun ⟨h1,h2⟩ =>
     hnd2 gv (by rw [hCp_eq];exact mem_add.mpr (Or.inr (mem_add.mpr (Or.inr hgv_in_Lc))))
       ⟨h1 ▸ dvd_refl gv,h2 ▸ dvd_refl gv⟩
   have hC2_sum_ex:a2+b2+(LcM.card - (r - 1)) * gv=gv+(LbM.card - (k+1)) * gv:=by
     have h1:C2U.sum=a2+b2+(LcM.card - (r - 1)) * gv:=by
       simp only [C2U,hp2C_eq,C2Uf,sum_add,sum_cons,sum_zero,sum_replicate,smul_eq_mul,add_zero]
     have h2:B2U.sum=(LbM.card - (k+1)) * gv:=by
       simp only [B2U,hp2B0,B2Uf,zero_add,sum_replicate,smul_eq_mul]
     clear * - hdiff_U h1 h2;omega
   have ha2b2_eq:a2+b2=gv:=by
     have hlt2:a2+b2 < 2 * gv:=by clear * - ha2_bd hb2_bd hnot_both;omega
     have hd:gv ∣ (a2+b2):=by
       by_cases hle:LcM.card - (r - 1)≤ LbM.card - (k+1)+1
       · refine ⟨(LbM.card - (k+1)+1) - (LcM.card - (r - 1)),?_⟩
         have h1:((LbM.card - (k+1)+1) - (LcM.card - (r - 1))) * gv+(LcM.card - (r - 1)) * gv=(LbM.card - (k+1)+1) * gv:=by
           rw [← add_mul,Nat.sub_add_cancel hle]
         have h2:(LbM.card - (k+1)+1) * gv=gv+(LbM.card - (k+1)) * gv:=by ring
         rw [mul_comm];clear * - h1 h2 hC2_sum_ex;omega
       · exfalso
         have h1:(LbM.card - (k+1)+2) * gv≤ (LcM.card - (r - 1)) * gv:=Nat.mul_le_mul_right gv (by omega)
         have h2:(LbM.card - (k+1)+2) * gv=2 * gv+(LbM.card - (k+1)) * gv:=by ring
         clear * - h1 h2 hC2_sum_ex ha2_bd hb2_bd;omega
     rcases hd with ⟨m,hm⟩
     have hm1:m=1:=by
       by_contra hne
       have h02:m=0∨2≤ m:=by omega
       rcases h02 with rfl | hm2
       · rw [mul_zero] at hm;clear * - hm ha2_bd;omega
       · have:2 * gv≤ gv * m:=calc 2 * gv≤ m * gv:=Nat.mul_le_mul_right gv hm2
           _=gv * m:=mul_comm m gv
         clear * - this hm hlt2;omega
     rw [hm1,mul_one] at hm;exact hm
   have hnd_b2_gv:NoDivIn (Bp+Cp) b2 gv:=fun g hg ⟨hgb,hgv_d⟩ => by
     have hga:g ∣ a2:=by
       have:=Nat.dvd_sub hgv_d hgb;rwa [show gv - b2=a2 by clear * - ha2b2_eq;omega] at this
     exact hnd2 g hg ⟨hga,hgb⟩
   have ha2_in:a2 ∈ C2U:=by dsimp [C2U];rw [hp2C_eq];exact mem_add.mpr (Or.inl (mem_cons_self _ _))
   have hC2U'_eq:C2U.erase a2=(b2::ₘ0)+C2Uf:=by
     show (p2C+C2Uf).erase a2=(b2::ₘ0)+C2Uf
     rw [hp2C_eq,erase_add_left_pos C2Uf (mem_cons_self _ _),erase_cons_head]
   have hC2U'_ne:C2U.erase a2≠ 0:=by rw [hC2U'_eq,cons_add];exact cons_ne_zero
   have hgv_C2Uf:gv ∈ C2Uf:=mem_replicate.mpr ⟨by rw [← hLc_len];clear * - hr_ge1 hr_le_Lc;omega,rfl⟩
   have hgv_B1Uf:gv ∈ B1Uf:=mem_replicate.mpr ⟨by omega,rfl⟩
   have hC1U_ne:C1U≠ 0:=by
     intro h0;rw [h0,sum_zero] at hB1C1_U;have h1:gv≤ B1U.sum:=single_le_sum (fun _ _ => Nat.zero_le _) gv (mem_add.mpr (Or.inr hgv_B1Uf));clear * - h1 hB1C1_U;omega
   exact _z (s := -1) (by clear * - hgv4;omega) le_rfl (by omega)
     hB_eq hC_eq hBp_U hCp_U hB_sum hC_sum hpq_s hcards_U hB_ge3 hC_ge3 hdiff_U
     ⟨a2,ha2_in,by clear * - ha2b2_eq hb2_bd;omega,hC2U'_ne,
       Or.inr (Or.inr ⟨b2,gv,
         by rw [hC2U'_eq];exact mem_add.mpr (Or.inr (mem_add.mpr (Or.inl (mem_cons_self _ _)))),
         by rw [hC2U'_eq];exact mem_add.mpr (Or.inr (mem_add.mpr (Or.inr hgv_C2Uf))),
         hnd_b2_gv⟩)⟩
     (Or.inr ⟨by clear * - hgv4;omega,gv,mem_add.mpr (Or.inr hgv_B1Uf),by omega,hC1U_ne,
       Or.inr (Or.inl (by omega))⟩)

private lemma _cd {d p q s_rem gw gv f1 k a1 b1 a2 b2 : ℕ}
   {B C Bp Cp p1B p1C p2B p2C LbM LcM:Multiset ℕ}
   (hgv4:4≤ gv) (_hgvw:gv≤ gw) (hp4:4≤ p) (hpq:p≤ q) (hf1:f1=p∨f1=q)
   (hB_eq:B=gw::ₘBp) (hC_eq:C=gv::ₘCp)
   (hBp_eq:Bp=p1B+p2B+LbM) (hCp_eq:Cp=p1C+p2C+LcM)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hpq_s:p+q+s_rem=d)
   (hBC_pq:B.card+C.card=p+q)
   (hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ gw) (hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ gv)
   (hp1_card:p1B.card+p1C.card=2) (_hp2_card:p2B.card+p2C.card=2)
   (hp1_le:a1::ₘb1::ₘ0≤ p1B+p1C) (hnd1:NoDivIn (Bp+Cp) a1 b1)
   (hp2_le:a2::ₘb2::ₘ0≤ p2B+p2C) (hnd2:NoDivIn (Bp+Cp) a2 b2)
   (hk_lo:f1 - 3 - min (f1 - 3) LcM.card≤ k) (hk_lt:k < min (f1 - 3) LbM.card)
   (hL_ge:(gw : ℤ) - 1≤ (p1C.sum+_f (LcM.sort (· ≤ ·)) (f1 - 3 - k) : ℤ) -
     (p1B.sum+_d (LbM.sort (· ≤ ·)) k : ℤ))
   (hU_le:(p1C.sum+_d (LcM.sort (· ≤ ·)) (f1 - 3 - (k+1)) : ℤ) -
     (p1B.sum+_f (LbM.sort (· ≤ ·)) (k+1) : ℤ)≤ -((gv : ℤ) - 1))
   (hrigid:gw≤ gv+1 →
     let b0:=(LbM.sort (· ≤ ·))[0]'(by rw [length_sort];have:=lt_of_lt_of_le hk_lt (Nat.min_le_right _ _);clear * - this;omega)
     let c0:=(LcM.sort (· ≤ ·))[0]'(by rw [length_sort];have:=lt_of_lt_of_le hk_lt (Nat.min_le_left _ _);clear * - this hk_lo;omega)
     let sL : ℤ := (p1C.sum+_f (LcM.sort (· ≤ ·)) (f1 - 3 - k) : ℤ) - (p1B.sum+_d (LbM.sort (· ≤ ·)) k : ℤ) - (gw : ℤ)
     let sU : ℤ := -((p1C.sum+_d (LcM.sort (· ≤ ·)) (f1 - 3 - (k+1)) : ℤ) - (p1B.sum+_f (LbM.sort (· ≤ ·)) (k+1) : ℤ)) - (gv : ℤ)
     ¬ ((c0 : ℤ)≤ (gw : ℤ)+sL - 1∧(b0 : ℤ)≠ (gv : ℤ)+sL) →
     ¬ ((c0 : ℤ)≤ (gw : ℤ)+sU - 1∧(b0 : ℤ)≠ (gv : ℤ)+sU) →
     _p d p q s_rem B C) :
   _p d p q s_rem B C:=by
 have hB_ge3 : ∀ x ∈ Bp,3≤ x:=fun x hx => (hB_bd x hx).1;have hC_ge3 : ∀ y ∈ Cp,3≤ y:=fun y hy => (hC_bd y hy).1
 set Lb:=LbM.sort (· ≤ ·);set Lc:=LcM.sort (· ≤ ·)
 have hLb_len:Lb.length=LbM.card:=length_sort (· ≤ ·)
 have hLc_len:Lc.length=LcM.card:=length_sort (· ≤ ·)
 have hLb_s:Lb.Pairwise (· ≤ ·):=pairwise_sort LbM (· ≤ ·)
 have hLc_s:Lc.Pairwise (· ≤ ·):=pairwise_sort LcM (· ≤ ·)
 have hLb_coe:(Lb:Multiset ℕ)=LbM:=sort_eq LbM (· ≤ ·)
 have hLc_coe:(Lc:Multiset ℕ)=LcM:=sort_eq LcM (· ≤ ·)
 set r:=f1 - 3 - k
 have hk_lt_Lb:k < Lb.length:=by rw [hLb_len];exact lt_of_lt_of_le hk_lt (Nat.min_le_right _ _)
 have hk_lt_m1:k < f1 - 3:=lt_of_lt_of_le hk_lt (Nat.min_le_left _ _)
 have hr_ge1:1≤ r:=by dsimp [r];clear * - hk_lt_m1;omega
 have hr_le_Lc:r≤ Lc.length:=by rw [hLc_len];dsimp [r];clear * - hk_lo;omega
 have hr_sub:f1 - 3 - (k+1)=r - 1:=by dsimp [r];clear * - hk_lt_m1;omega
 have hLb_pos:0 < Lb.length:=by clear * - hk_lt_Lb;omega
 have hLc_pos:0 < Lc.length:=by clear * - hr_ge1 hr_le_Lc;omega
 set b0:=Lb[0]'hLb_pos;set c0:=Lc[0]'hLc_pos
 have hb0_in:b0 ∈ LbM:=by rw [← hLb_coe];exact mem_coe.mpr (getElem_mem hLb_pos)
 have hc0_in:c0 ∈ LcM:=by rw [← hLc_coe];exact mem_coe.mpr (getElem_mem hLc_pos)
 have hb0_bd:=hB_bd b0 (by rw [hBp_eq];exact mem_add.mpr (Or.inr hb0_in))
 have hc0_bd:=hC_bd c0 (by rw [hCp_eq];exact mem_add.mpr (Or.inr hc0_in))
 have hstepB:_f Lb (k+1)≤ b0+_d Lb k:=by
   have:=_Z hLb_s hk_lt_Lb;clear * - this;omega
 have hstepC:_f Lc r≤ c0+_d Lc (r - 1):=by
   have h1:=_Z hLc_s (show r - 1 < Lc.length by clear * - hr_ge1 hr_le_Lc;omega)
   rw [show r - 1+1=r by clear * - hr_ge1;omega] at h1;clear * - h1;omega
 set sL : ℤ := (p1C.sum+_f Lc r : ℤ) - (p1B.sum+_d Lb k : ℤ) - (gw : ℤ);set sU : ℤ := -((p1C.sum+_d Lc (r - 1) : ℤ) - (p1B.sum+_f Lb (k+1) : ℤ)) - (gv : ℤ)
 have hsL_lo : -1≤ sL:=by dsimp [sL];clear * - hL_ge;omega
 have hsU_lo : -1≤ sU:=by dsimp [sU];rw [hr_sub] at hU_le;clear * - hU_le;omega
 have hsum_s:sL+sU≤ ((b0 : ℤ) - (gw : ℤ))+((c0 : ℤ) - (gv : ℤ)):=by
   dsimp [sL,sU];clear * - hstepB hstepC;omega
 have hsL_hi:sL≤ 1:=by clear * - hsum_s hsU_lo hb0_bd hc0_bd;omega
 have hsU_hi:sU≤ 1:=by clear * - hsum_s hsL_lo hb0_bd hc0_bd;omega

 have htry_L:(c0 : ℤ)≤ (gw : ℤ)+sL - 1→ (b0 : ℤ)≠ (gv : ℤ)+sL→ _p d p q s_rem B C:=by
   intro hc0_le hb0_ne;set B1Lf:Multiset ℕ := (Lb.drop (Lb.length - k):Multiset ℕ);set B2Lf:Multiset ℕ := (Lb.take (Lb.length - k):Multiset ℕ);set C1Lf:Multiset ℕ := (Lc.take r:Multiset ℕ);set C2Lf:Multiset ℕ := (Lc.drop r:Multiset ℕ)
   have hB_sp:LbM=B1Lf+B2Lf:=by
     rw [add_comm];dsimp [B1Lf,B2Lf];rw [take_append_drop,hLb_coe]
   have hC_sp:LcM=C1Lf+C2Lf:=by
     dsimp [C1Lf,C2Lf];rw [take_append_drop,hLc_coe]
   set B1L:=p1B+B1Lf;set B2L:=p2B+B2Lf;set C1L:=p1C+C1Lf;set C2L:=p2C+C2Lf
   have hBp_L:Bp=B1L+B2L:=by rw [hBp_eq,hB_sp];dsimp [B1L,B2L];abel
   have hCp_L:Cp=C1L+C2L:=by rw [hCp_eq,hC_sp];dsimp [C1L,C2L];abel
   have hdiff_L:(C1L.sum : ℤ) - (B1L.sum : ℤ)=(gw : ℤ)+sL:=by
     have h1:B1Lf.sum=_d Lb k:=rfl;have h2:C1Lf.sum=_f Lc r:=rfl;simp only [B1L,C1L,sum_add,h1,h2];dsimp [sL];omega
   have hcards_L:(B1L.card+C1L.card+1=p∧B2L.card+C2L.card+1=q) ∨
       (B1L.card+C1L.card+1=q∧B2L.card+C2L.card+1=p):=by
     have h1:B1L.card+C1L.card+1=f1:=by
       have hcB:B1Lf.card=k:=by dsimp [B1Lf];rw [List.length_drop];clear * - hk_lt_Lb;omega
       have hcC:C1Lf.card=r:=by dsimp [C1Lf];rw [List.length_take];clear * - hr_le_Lc;omega
       simp only [B1L,C1L,card_add,hcB,hcC];dsimp [r];clear * - hp1_card hk_lt_m1 hp4 hpq hf1;omega
     have h2:B2L.card+C2L.card+1=p+q - f1:=by
       have ht:B1L.card+C1L.card+1+(B2L.card+C2L.card+1)=p+q:=by
         have hb:=congrArg Multiset.card (show B=gw::ₘ(B1L+B2L) by rw [hB_eq,hBp_L])
         have hc:=congrArg Multiset.card (show C=gv::ₘ(C1L+C2L) by rw [hC_eq,hCp_L])
         simp only [card_cons,card_add] at hb hc;clear * - hb hc hBC_pq;omega
       clear * - h1 ht;omega
     rcases hf1 with rfl | rfl
     · exact Or.inl ⟨h1,by clear * - h2;omega⟩
     · exact Or.inr ⟨h1,by clear * - h2;omega⟩
   have hc0_C1Lf:c0 ∈ C1Lf:=_aC (by clear * - hr_ge1;omega) hLc_pos
   have hb0_B2Lf:b0 ∈ B2Lf:=_aC (by clear * - hk_lt_Lb;omega) hLb_pos
   have hC1L'_ne:C1L.erase c0≠ 0:=by
     intro h0;have hc0_in1:c0 ∈ C1L:=mem_add.mpr (Or.inr hc0_C1Lf)
     have hC1s:C1L.sum=c0:=by
       have:=congrArg Multiset.sum (cons_erase hc0_in1).symm;rw [h0,sum_cons,sum_zero,add_zero] at this;exact this
     clear * - hdiff_L hC1s hc0_le;omega
   have hp1_in_C1L':a1 ∈ B1L+C1L.erase c0∧b1 ∈ B1L+C1L.erase c0:=by
     have h1:B1L+C1L.erase c0=(p1B+p1C)+(B1Lf+C1Lf.erase c0):=by
       dsimp [B1L,C1L];rw [erase_add_right_pos p1C hc0_C1Lf];abel
     rw [h1]
     exact ⟨mem_add.mpr (Or.inl (mem_of_le hp1_le (mem_cons_self _ _))),
       mem_add.mpr (Or.inl (mem_of_le hp1_le (mem_cons_of_mem (mem_cons_self _ _))))⟩
   have hp2_in_B2L':a2 ∈ B2L.erase b0+C2L∧b2 ∈ B2L.erase b0+C2L:=by
     have h1:B2L.erase b0+C2L=(p2B+p2C)+(B2Lf.erase b0+C2Lf):=by
       dsimp [B2L,C2L];rw [erase_add_right_pos p2B hb0_B2Lf];abel
     rw [h1]
     exact ⟨mem_add.mpr (Or.inl (mem_of_le hp2_le (mem_cons_self _ _))),
       mem_add.mpr (Or.inl (mem_of_le hp2_le (mem_cons_of_mem (mem_cons_self _ _))))⟩
   have hT1 : ∃ z1 ∈ C1L,(z1 : ℤ)≤ (gw : ℤ)+sL - 1∧C1L.erase z1≠ 0 ∧
       (B1L=0∨(gw : ℤ)+sL - (z1 : ℤ)≤ 2 ∨
         ∃ u1 v1,u1 ∈ B1L+C1L.erase z1∧v1 ∈ B1L+C1L.erase z1∧NoDivIn (Bp+Cp) u1 v1) :=
     ⟨c0,mem_add.mpr (Or.inr hc0_C1Lf),hc0_le,hC1L'_ne,
       Or.inr (Or.inr ⟨a1,b1,hp1_in_C1L'.1,hp1_in_C1L'.2,hnd1⟩)⟩
   have hB2C2:(B2L.sum : ℤ) - (C2L.sum : ℤ)=(gv : ℤ)+sL:=by
     have hb:=congrArg Multiset.sum (show B=gw::ₘ(B1L+B2L) by rw [hB_eq,hBp_L])
     have hc:=congrArg Multiset.sum (show C=gv::ₘ(C1L+C2L) by rw [hC_eq,hCp_L])
     rw [hB_sum,sum_cons,sum_add] at hb;rw [hC_sum,sum_cons,sum_add] at hc;clear * - hb hc hdiff_L;omega
   by_cases hlt:(b0 : ℤ)≤ (gv : ℤ)+sL - 1
   · have hB2L'_ne:B2L.erase b0≠ 0:=by
       intro h0;have hb0_in2:b0 ∈ B2L:=mem_add.mpr (Or.inr hb0_B2Lf)
       have hB2s:B2L.sum=b0:=by
         have:=congrArg Multiset.sum (cons_erase hb0_in2).symm;rw [h0,sum_cons,sum_zero,add_zero] at this;exact this
       clear * - hB2C2 hB2s hlt;omega
     exact _z (s:=sL) (by clear * - hgv4;omega) hsL_lo hsL_hi
       hB_eq hC_eq hBp_L hCp_L hB_sum hC_sum hpq_s hcards_L hB_ge3 hC_ge3 hdiff_L hT1
       (Or.inl ⟨b0,mem_add.mpr (Or.inr hb0_B2Lf),hlt,hB2L'_ne,
         Or.inr (Or.inr ⟨a2,b2,hp2_in_B2L'.1,hp2_in_B2L'.2,hnd2⟩)⟩)
   · have hgt:(gv : ℤ)+sL+1≤ (b0 : ℤ):=by clear * - hlt hb0_ne;omega
     have hC2L_ne:C2L≠ 0:=by
       intro h0;rw [h0,sum_zero] at hB2C2;have h1:b0≤ B2L.sum:=single_le_sum (fun _ _ => Nat.zero_le _) b0 (mem_add.mpr (Or.inr hb0_B2Lf));clear * - h1 hB2C2 hgt;omega
     exact _z (s:=sL) (by clear * - hgv4;omega) hsL_lo hsL_hi
       hB_eq hC_eq hBp_L hCp_L hB_sum hC_sum hpq_s hcards_L hB_ge3 hC_ge3 hdiff_L hT1
       (Or.inr ⟨by clear * - hgv4 hsL_lo;omega,b0,mem_add.mpr (Or.inr hb0_B2Lf),hgt,hC2L_ne,
         Or.inr (Or.inr ⟨a2,b2,hp2_in_B2L'.1,hp2_in_B2L'.2,hnd2⟩)⟩)

 have htry_U:(c0 : ℤ)≤ (gw : ℤ)+sU - 1→ (b0 : ℤ)≠ (gv : ℤ)+sU→ _p d p q s_rem B C:=by
   intro hc0_le hb0_ne;set B1Uf:Multiset ℕ := (Lb.take (k+1):Multiset ℕ);set B2Uf:Multiset ℕ := (Lb.drop (k+1):Multiset ℕ);set C1Uf:Multiset ℕ := (Lc.drop (Lc.length - (r - 1)):Multiset ℕ);set C2Uf:Multiset ℕ := (Lc.take (Lc.length - (r - 1)):Multiset ℕ)
   have hB_sp:LbM=B1Uf+B2Uf:=by
     dsimp [B1Uf,B2Uf];rw [take_append_drop,hLb_coe]
   have hC_sp:LcM=C1Uf+C2Uf:=by
     rw [add_comm];dsimp [C1Uf,C2Uf];rw [take_append_drop,hLc_coe]
   set B1U:=p1B+B1Uf;set B2U:=p2B+B2Uf;set C1U:=p1C+C1Uf;set C2U:=p2C+C2Uf
   have hBp_U:Bp=B2U+B1U:=by rw [hBp_eq,hB_sp];dsimp [B1U,B2U];abel
   have hCp_U:Cp=C2U+C1U:=by rw [hCp_eq,hC_sp];dsimp [C1U,C2U];abel
   have hB1C1_U:(C1U.sum : ℤ) - (B1U.sum : ℤ) = -((gv : ℤ)+sU):=by
     have h1:B1Uf.sum=_f Lb (k+1):=rfl;have h2:C1Uf.sum=_d Lc (r - 1):=rfl;simp only [B1U,C1U,sum_add,h1,h2];dsimp [sU];omega
   have hdiff_U:(C2U.sum : ℤ) - (B2U.sum : ℤ)=(gw : ℤ)+sU:=by
     have hb:=congrArg Multiset.sum (show B=gw::ₘ(B2U+B1U) by rw [hB_eq,hBp_U])
     have hc:=congrArg Multiset.sum (show C=gv::ₘ(C2U+C1U) by rw [hC_eq,hCp_U])
     rw [hB_sum,sum_cons,sum_add] at hb;rw [hC_sum,sum_cons,sum_add] at hc;clear * - hb hc hB1C1_U;omega
   have hcards_U:(B2U.card+C2U.card+1=p∧B1U.card+C1U.card+1=q) ∨
       (B2U.card+C2U.card+1=q∧B1U.card+C1U.card+1=p):=by
     have h1:B1U.card+C1U.card+1=f1:=by
       have hcB:B1Uf.card=k+1:=by dsimp [B1Uf];rw [List.length_take];clear * - hk_lt_Lb;omega
       have hcC:C1Uf.card=r - 1:=by dsimp [C1Uf];rw [List.length_drop];clear * - hr_ge1 hr_le_Lc;omega
       simp only [B1U,C1U,card_add,hcB,hcC];dsimp [r];clear * - hp1_card hk_lt_m1 hp4 hpq hf1;omega
     have h2:B2U.card+C2U.card+1=p+q - f1:=by
       have ht:B2U.card+C2U.card+1+(B1U.card+C1U.card+1)=p+q:=by
         have hb:=congrArg Multiset.card (show B=gw::ₘ(B2U+B1U) by rw [hB_eq,hBp_U])
         have hc:=congrArg Multiset.card (show C=gv::ₘ(C2U+C1U) by rw [hC_eq,hCp_U])
         simp only [card_cons,card_add] at hb hc;clear * - hb hc hBC_pq;omega
       clear * - h1 ht;omega
     rcases hf1 with rfl | rfl
     · exact Or.inr ⟨by clear * - h2;omega,h1⟩
     · exact Or.inl ⟨by clear * - h2;omega,h1⟩
   have hc0_C2Uf:c0 ∈ C2Uf:=_aC (by clear * - hr_ge1 hr_le_Lc;omega) hLc_pos
   have hb0_B1Uf:b0 ∈ B1Uf:=_aC (by omega) hLb_pos
   have hC2U'_ne:C2U.erase c0≠ 0:=by
     intro h0;have hc0_in2:c0 ∈ C2U:=mem_add.mpr (Or.inr hc0_C2Uf)
     have hC2s:C2U.sum=c0:=by
       have:=congrArg Multiset.sum (cons_erase hc0_in2).symm;rw [h0,sum_cons,sum_zero,add_zero] at this;exact this
     clear * - hdiff_U hC2s hc0_le;omega
   have hp2_in_C2U':a2 ∈ B2U+C2U.erase c0∧b2 ∈ B2U+C2U.erase c0:=by
     have h1:B2U+C2U.erase c0=(p2B+p2C)+(B2Uf+C2Uf.erase c0):=by
       dsimp [B2U,C2U];rw [erase_add_right_pos p2C hc0_C2Uf];abel
     rw [h1]
     exact ⟨mem_add.mpr (Or.inl (mem_of_le hp2_le (mem_cons_self _ _))),
       mem_add.mpr (Or.inl (mem_of_le hp2_le (mem_cons_of_mem (mem_cons_self _ _))))⟩
   have hp1_in_B1U':a1 ∈ B1U.erase b0+C1U∧b1 ∈ B1U.erase b0+C1U:=by
     have h1:B1U.erase b0+C1U=(p1B+p1C)+(B1Uf.erase b0+C1Uf):=by
       dsimp [B1U,C1U];rw [erase_add_right_pos p1B hb0_B1Uf];abel
     rw [h1]
     exact ⟨mem_add.mpr (Or.inl (mem_of_le hp1_le (mem_cons_self _ _))),
       mem_add.mpr (Or.inl (mem_of_le hp1_le (mem_cons_of_mem (mem_cons_self _ _))))⟩
   have hT1U : ∃ z1 ∈ C2U,(z1 : ℤ)≤ (gw : ℤ)+sU - 1∧C2U.erase z1≠ 0 ∧
       (B2U=0∨(gw : ℤ)+sU - (z1 : ℤ)≤ 2 ∨
         ∃ u1 v1,u1 ∈ B2U+C2U.erase z1∧v1 ∈ B2U+C2U.erase z1∧NoDivIn (Bp+Cp) u1 v1) :=
     ⟨c0,mem_add.mpr (Or.inr hc0_C2Uf),hc0_le,hC2U'_ne,
       Or.inr (Or.inr ⟨a2,b2,hp2_in_C2U'.1,hp2_in_C2U'.2,hnd2⟩)⟩
   by_cases hlt:(b0 : ℤ)≤ (gv : ℤ)+sU - 1
   · have hB1U'_ne:B1U.erase b0≠ 0:=by
       intro h0;have hb0_in1:b0 ∈ B1U:=mem_add.mpr (Or.inr hb0_B1Uf)
       have hB1s:B1U.sum=b0:=by
         have:=congrArg Multiset.sum (cons_erase hb0_in1).symm;rw [h0,sum_cons,sum_zero,add_zero] at this;exact this
       clear * - hB1C1_U hB1s hlt;omega
     exact _z (s:=sU) (by clear * - hgv4;omega) hsU_lo hsU_hi
       hB_eq hC_eq hBp_U hCp_U hB_sum hC_sum hpq_s hcards_U hB_ge3 hC_ge3 hdiff_U hT1U
       (Or.inl ⟨b0,mem_add.mpr (Or.inr hb0_B1Uf),hlt,hB1U'_ne,
         Or.inr (Or.inr ⟨a1,b1,hp1_in_B1U'.1,hp1_in_B1U'.2,hnd1⟩)⟩)
   · have hgt:(gv : ℤ)+sU+1≤ (b0 : ℤ):=by clear * - hlt hb0_ne;omega
     have hC1U_ne:C1U≠ 0:=by
       intro h0;rw [h0,sum_zero] at hB1C1_U;have h1:b0≤ B1U.sum:=single_le_sum (fun _ _ => Nat.zero_le _) b0 (mem_add.mpr (Or.inr hb0_B1Uf));clear * - h1 hB1C1_U hgt;omega
     exact _z (s:=sU) (by clear * - hgv4;omega) hsU_lo hsU_hi
       hB_eq hC_eq hBp_U hCp_U hB_sum hC_sum hpq_s hcards_U hB_ge3 hC_ge3 hdiff_U hT1U
       (Or.inr ⟨by clear * - hgv4 hsU_lo;omega,b0,mem_add.mpr (Or.inr hb0_B1Uf),hgt,hC1U_ne,
         Or.inr (Or.inr ⟨a1,b1,hp1_in_B1U'.1,hp1_in_B1U'.2,hnd1⟩)⟩)
 by_cases hL_ok:(c0 : ℤ)≤ (gw : ℤ)+sL - 1∧(b0 : ℤ)≠ (gv : ℤ)+sL
 · exact htry_L hL_ok.1 hL_ok.2
 · by_cases hU_ok:(c0 : ℤ)≤ (gw : ℤ)+sU - 1∧(b0 : ℤ)≠ (gv : ℤ)+sU
   · exact htry_U hU_ok.1 hU_ok.2
   ·
     have hgw_le:gw≤ gv+1:=by
       by_contra hgt
       have hc_ok:(c0 : ℤ)≤ (gw : ℤ)+sL - 1:=by clear * - hc0_bd hsL_lo hgt;omega
       have hb_eq:(b0 : ℤ)=(gv : ℤ)+sL:=by
         by_contra hne;exact hL_ok ⟨hc_ok,hne⟩
       clear * - hsum_s hsU_lo hb_eq hc0_bd hgt;omega
     exact hrigid hgw_le hL_ok hU_ok

private lemma _bg {d p q s_rem gv f1 k a1 b1 : ℕ}
   {B C Bp Cp p1B p1C p2B p2C LbM LcM:Multiset ℕ}
   (hgv4:4≤ gv) (hp4:4≤ p) (hpq:p≤ q) (hf1:f1=p∨f1=q)
   (hB_eq:B=(gv+1)::ₘBp) (hC_eq:C=gv::ₘCp)
   (hBp_eq:Bp=p1B+p2B+LbM) (hCp_eq:Cp=p1C+p2C+LcM)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hpq_s:p+q+s_rem=d)
   (hBC_pq:B.card+C.card=p+q)
   (hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ gv+1) (hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ gv)
   (hp1_card:p1B.card+p1C.card=2) (hp1B0:p1B=0)
   (hp1_le:a1::ₘb1::ₘ0≤ p1B+p1C) (hnd1:NoDivIn (Bp+Cp) a1 b1)
   (hLb_all : ∀ x ∈ LbM,x=gv) (hLc_all : ∀ y ∈ LcM,y=gv)
   (hk_lo:f1 - 3 - min (f1 - 3) LcM.card≤ k) (hk_lt:k < min (f1 - 3) LbM.card)
   (hL_eq:(p1C.sum+_f (LcM.sort (· ≤ ·)) (f1 - 3 - k) : ℤ) -
     (p1B.sum+_d (LbM.sort (· ≤ ·)) k : ℤ)=(gv : ℤ)) :
   _p d p q s_rem B C:=by
 have hB_ge3 : ∀ x ∈ Bp,3≤ x:=fun x hx => (hB_bd x hx).1;have hC_ge3 : ∀ y ∈ Cp,3≤ y:=fun y hy => (hC_bd y hy).1
 set Lb:=LbM.sort (· ≤ ·);set Lc:=LcM.sort (· ≤ ·)
 have hLb_len:Lb.length=LbM.card:=length_sort (· ≤ ·)
 have hLc_len:Lc.length=LcM.card:=length_sort (· ≤ ·)
 have hLb_coe:(Lb:Multiset ℕ)=LbM:=sort_eq LbM (· ≤ ·)
 have hLc_coe:(Lc:Multiset ℕ)=LcM:=sort_eq LcM (· ≤ ·)
 set r:=f1 - 3 - k
 have hk_lt_Lb:k < Lb.length:=by rw [hLb_len];exact lt_of_lt_of_le hk_lt (Nat.min_le_right _ _)
 have hk_lt_m1:k < f1 - 3:=lt_of_lt_of_le hk_lt (Nat.min_le_left _ _)
 have hr_ge1:1≤ r:=by dsimp [r];clear * - hk_lt_m1;omega
 have hr_le_Lc:r≤ Lc.length:=by rw [hLc_len];dsimp [r];clear * - hk_lo;omega
 have hLb_rep:LbM=Multiset.replicate LbM.card gv:=_j hLb_all;have hLc_rep:LcM=Multiset.replicate LcM.card gv:=_j hLc_all
 have hgv_in_Lc:gv ∈ LcM:=by
   have hpos:0 < Lc.length:=by clear * - hr_ge1 hr_le_Lc;omega
   have hm:Lc[0]'hpos ∈ LcM:=by rw [← hLc_coe];exact mem_coe.mpr (getElem_mem hpos)
   rwa [hLc_all _ hm] at hm
 set B1Lf:=Multiset.replicate k gv;set B2Lf:=Multiset.replicate (LbM.card - k) gv;set C1Lf:=Multiset.replicate r gv;set C2Lf:=Multiset.replicate (LcM.card - r) gv
 have hB_sp:LbM=B1Lf+B2Lf:=by
   dsimp [B1Lf,B2Lf];rw [← replicate_add,show k+(LbM.card - k)=LbM.card by rw [← hLb_len];clear * - hk_lt_Lb;omega];exact hLb_rep
 have hC_sp:LcM=C1Lf+C2Lf:=by
   dsimp [C1Lf,C2Lf];rw [← replicate_add,show r+(LcM.card - r)=LcM.card by rw [← hLc_len];clear * - hr_le_Lc;omega];exact hLc_rep
 set B1L:=p1B+B1Lf;set B2L:=p2B+B2Lf;set C1L:=p1C+C1Lf;set C2L:=p2C+C2Lf
 have hBp_L:Bp=B1L+B2L:=by rw [hBp_eq,hB_sp];dsimp [B1L,B2L];abel
 have hCp_L:Cp=C1L+C2L:=by rw [hCp_eq,hC_sp];dsimp [C1L,C2L];abel
 have hms_Lc:_f Lc r=r * gv :=
   _N (fun y hy => hLc_all y (by rw [← hLc_coe];exact mem_coe.mpr hy)) hr_le_Lc
 have hmx_Lb:_d Lb k=k * gv :=
   _M (fun x hx => hLb_all x (by rw [← hLb_coe];exact mem_coe.mpr hx)) (by clear * - hk_lt_Lb;omega)
 have hdiff_L:(C1L.sum : ℤ) - (B1L.sum : ℤ)=((gv+1 : ℕ) : ℤ)+(-1):=by
   simp only [B1L,C1L,B1Lf,C1Lf,sum_add,sum_replicate,smul_eq_mul];rw [hms_Lc,hmx_Lb] at hL_eq;clear * - hL_eq;omega
 have hcards_L:(B1L.card+C1L.card+1=p∧B2L.card+C2L.card+1=q) ∨
     (B1L.card+C1L.card+1=q∧B2L.card+C2L.card+1=p):=by
   have h1:B1L.card+C1L.card+1=f1:=by
     simp only [B1L,C1L,B1Lf,C1Lf,card_add,card_replicate];dsimp [r];clear * - hp1_card hk_lt_m1 hp4 hpq hf1;omega
   have h2:B2L.card+C2L.card+1=p+q - f1:=by
     have ht:B1L.card+C1L.card+1+(B2L.card+C2L.card+1)=p+q:=by
       have hb:=congrArg Multiset.card (show B=(gv+1)::ₘ(B1L+B2L) by rw [hB_eq,hBp_L])
       have hc:=congrArg Multiset.card (show C=gv::ₘ(C1L+C2L) by rw [hC_eq,hCp_L])
       simp only [card_cons,card_add] at hb hc;clear * - hb hc hBC_pq;omega
     clear * - h1 ht;omega
   rcases hf1 with rfl | rfl
   · exact Or.inl ⟨h1,by clear * - h2;omega⟩
   · exact Or.inr ⟨h1,by clear * - h2;omega⟩
 have hp1C_eq:p1C=a1::ₘb1::ₘ0:=by
   rw [hp1B0,zero_add] at hp1_le
   have hc:(a1::ₘb1::ₘ0:Multiset ℕ).card=p1C.card:=by
     rw [hp1B0,card_zero,zero_add] at hp1_card;simpa using hp1_card.symm
   exact (Multiset.eq_of_le_of_card_le hp1_le (le_of_eq hc.symm)).symm
 have ha1_bd:3≤ a1∧a1≤ gv:=hC_bd a1 (by rw [hCp_eq,hp1C_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inl (mem_cons_self _ _)))))
 have hb1_bd:3≤ b1∧b1≤ gv:=hC_bd b1 (by rw [hCp_eq,hp1C_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_self _ _))))))
 have hnot_both : ¬ (a1=gv∧b1=gv):=fun ⟨h1,h2⟩ =>
   hnd1 gv (by rw [hCp_eq];exact mem_add.mpr (Or.inr (mem_add.mpr (Or.inr hgv_in_Lc))))
     ⟨h1 ▸ dvd_refl gv,h2 ▸ dvd_refl gv⟩
 have hC1_sum_ex:a1+b1+r * gv=gv+k * gv:=by
   have h1:C1L.sum=a1+b1+r * gv:=by
     simp only [C1L,hp1C_eq,C1Lf,sum_add,sum_cons,sum_zero,sum_replicate,smul_eq_mul,add_zero]
   have h2:B1L.sum=k * gv:=by
     simp only [B1L,hp1B0,B1Lf,zero_add,sum_replicate,smul_eq_mul]
   clear * - hdiff_L h1 h2;omega
 have ha1b1_eq:a1+b1=gv:=by
   have hlt2:a1+b1 < 2 * gv:=by clear * - ha1_bd hb1_bd hnot_both;omega
   have hd:gv ∣ (a1+b1):=by
     by_cases hle:r≤ k+1
     · refine ⟨(k+1) - r,?_⟩
       have h1:((k+1) - r) * gv+r * gv=(k+1) * gv:=by rw [← add_mul,Nat.sub_add_cancel hle]
       have h2:(k+1) * gv=gv+k * gv:=by ring
       rw [mul_comm];clear * - h1 h2 hC1_sum_ex;omega
     · exfalso
       have h1:(k+2) * gv≤ r * gv:=Nat.mul_le_mul_right gv (by omega)
       have h2:(k+2) * gv=2 * gv+k * gv:=by ring
       clear * - h1 h2 hC1_sum_ex ha1_bd hb1_bd;omega
   rcases hd with ⟨m,hm⟩
   have hm1:m=1:=by
     by_contra hne
     have h02:m=0∨2≤ m:=by omega
     rcases h02 with rfl | hm2
     · rw [mul_zero] at hm;clear * - hm ha1_bd;omega
     · have:2 * gv≤ gv * m:=calc 2 * gv≤ m * gv:=Nat.mul_le_mul_right gv hm2
         _=gv * m:=mul_comm m gv
       clear * - this hm hlt2;omega
   rw [hm1,mul_one] at hm;exact hm
 have hnd_b1_gv:NoDivIn (Bp+Cp) b1 gv:=fun g hg ⟨hgb,hgv_d⟩ => by
   have hga:g ∣ a1:=by
     have:=Nat.dvd_sub hgv_d hgb;rwa [show gv - b1=a1 by clear * - ha1b1_eq;omega] at this
   exact hnd1 g hg ⟨hga,hgb⟩
 have ha1_in:a1 ∈ C1L:=by dsimp [C1L];rw [hp1C_eq];exact mem_add.mpr (Or.inl (mem_cons_self _ _))
 have hC1L'_eq:C1L.erase a1=(b1::ₘ0)+C1Lf:=by
   show (p1C+C1Lf).erase a1=(b1::ₘ0)+C1Lf
   rw [hp1C_eq,erase_add_left_pos C1Lf (mem_cons_self _ _),erase_cons_head]
 have hC1L'_ne:C1L.erase a1≠ 0:=by rw [hC1L'_eq,cons_add];exact cons_ne_zero
 have hgv_C1Lf:gv ∈ C1Lf:=mem_replicate.mpr ⟨by clear * - hr_ge1;omega,rfl⟩
 have hgv_B2Lf:gv ∈ B2Lf:=mem_replicate.mpr ⟨by rw [← hLb_len];clear * - hk_lt_Lb;omega,rfl⟩
 have hB2C2:(B2L.sum : ℤ) - (C2L.sum : ℤ)=(gv : ℤ) - 1:=by
   have hb:=congrArg Multiset.sum (show B=(gv+1)::ₘ(B1L+B2L) by rw [hB_eq,hBp_L])
   have hc:=congrArg Multiset.sum (show C=gv::ₘ(C1L+C2L) by rw [hC_eq,hCp_L])
   rw [hB_sum,sum_cons,sum_add] at hb;rw [hC_sum,sum_cons,sum_add] at hc;clear * - hb hc hdiff_L;omega
 have hC2L_ne:C2L≠ 0:=by
   intro h0;rw [h0,sum_zero] at hB2C2;have h1:gv≤ B2L.sum:=single_le_sum (fun _ _ => Nat.zero_le _) gv (mem_add.mpr (Or.inr hgv_B2Lf));clear * - h1 hB2C2;omega
 exact _z (s := -1) (by clear * - hgv4;omega) le_rfl (by omega)
   hB_eq hC_eq hBp_L hCp_L hB_sum hC_sum hpq_s hcards_L hB_ge3 hC_ge3 hdiff_L
   ⟨a1,ha1_in,by clear * - ha1b1_eq hb1_bd;omega,hC1L'_ne,
     Or.inr (Or.inr ⟨b1,gv,
       by rw [hC1L'_eq];exact mem_add.mpr (Or.inr (mem_add.mpr (Or.inl (mem_cons_self _ _)))),
       by rw [hC1L'_eq];exact mem_add.mpr (Or.inr (mem_add.mpr (Or.inr hgv_C1Lf))),
       hnd_b1_gv⟩)⟩
   (Or.inr ⟨by clear * - hgv4;omega,gv,mem_add.mpr (Or.inr hgv_B2Lf),by omega,hC2L_ne,
     Or.inr (Or.inl (by omega))⟩)

private lemma _bT {d p q s gw gv d_div a1 b1 a2 b2 : ℕ}
   {B C Bp Cp B1 B2 C1 C2:Multiset ℕ}
   (hgv4:4≤ gv) (hgv_lt:gv < gw) (hpq:p≤ q) (hd_div3:3≤ d_div)
   (hB_eq:B=gw::ₘBp) (hC_eq:C=gv::ₘCp)
   (hBp_sp:Bp=B1+B2) (hCp_sp:Cp=C1+C2)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hpq_s:p+q+s=d)
   (hcards:B1.card+C1.card+1=p∧B2.card+C2.card+1=q)
   (hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ gw) (hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ gv)
   (hp1_le:a1::ₘb1::ₘ0≤ B1+C1) (hnd1:NoDivIn (Bp+Cp) a1 b1)
   (hp2_le:a2::ₘb2::ₘ0≤ B2+C2) (hnd2:NoDivIn (Bp+Cp) a2 b2)
   (hdiff:(C1.sum : ℤ) - (B1.sum : ℤ)=(gw : ℤ) - (gv : ℤ))
   (hdiv_C:(∀ y ∈ C2,d_div ∣ y) ∨
     (∃ c0 ∈ C2,(∀ y ∈ C2.erase c0,d_div ∣ y)∧(∀ y ∈ C1,d_div ∣ y) ∧
       (∀ x ∈ B2,∀ y ∈ C2.erase c0,¬ NoDivIn (Bp+Cp) x y)∧2≤ B1.card)) :
   _p d p q s B C:=by
 have hB_ge3 : ∀ x ∈ Bp,3≤ x:=fun x hx => (hB_bd x hx).1;have hC_ge3 : ∀ y ∈ Cp,3≤ y:=fun y hy => (hC_bd y hy).1
 have hB2_le : ∀ x ∈ B2,x≤ gw:=fun x hx => (hB_bd x (by rw [hBp_sp];exact mem_add.mpr (Or.inr hx))).2
 have hC2_le : ∀ y ∈ C2,y≤ gv:=fun y hy => (hC_bd y (by rw [hCp_sp];exact mem_add.mpr (Or.inr hy))).2
 by_cases hsm : ∃ t ∈ B2+C2,t≤ gv - 2
 · exact _at (by clear * - hgv4;omega) hgv_lt hB_eq hC_eq hBp_sp hCp_sp hB_sum hC_sum
     hpq_s (Or.inl hcards) hB_ge3 hC_ge3 hB2_le hC2_le hp1_le hnd1 hp2_le hnd2 hdiff (Or.inl hsm)
 · push Not at hsm
   have hB2_ge : ∀ x ∈ B2,gv - 1≤ x:=fun x hx => by
     have:=hsm x (mem_add.mpr (Or.inl hx));clear * - this hgv4;omega
   have hC2_ge : ∀ y ∈ C2,gv - 1≤ y:=fun y hy => by
     have:=hsm y (mem_add.mpr (Or.inr hy));clear * - this hgv4;omega

   have hnot_both_div : ¬ (d_div ∣ (gv - 1)∧d_div ∣ gv):=fun ⟨h1,h2⟩ => by
     have hd:d_div ∣ 1:=by
       have:=Nat.dvd_sub h2 h1;rwa [show gv - (gv - 1)=1 by clear * - hgv4;omega] at this
     have:=Nat.le_of_dvd Nat.one_pos hd;clear * - this hd_div3;omega
   rcases hdiv_C with hall_div | ⟨c0,hc0_C2,her_div,hC1_div,hcov_C,hB1_c2⟩
   ·
     have hC2_const : ∃ k0,∀ y ∈ C2,y=k0:=by
       by_cases hdv:d_div ∣ gv
       · refine ⟨gv,fun y hy => ?_⟩;have h1:=hC2_ge y hy;have h2:=hC2_le y hy
         by_contra hne;have:y=gv - 1:=by clear * - h1 h2 hne;omega
         rw [this] at hy;exact hnot_both_div ⟨hall_div _ hy,hdv⟩
       · refine ⟨gv - 1,fun y hy => ?_⟩;have h1:=hC2_ge y hy;have h2:=hC2_le y hy
         by_contra hne;have:y=gv:=by clear * - h1 h2 hne;omega
         rw [this] at hy;exact hdv (hall_div _ hy)
     exact _at (by clear * - hgv4;omega) hgv_lt hB_eq hC_eq hBp_sp hCp_sp hB_sum hC_sum
       hpq_s (Or.inl hcards) hB_ge3 hC_ge3 hB2_le hC2_le hp1_le hnd1 hp2_le hnd2 hdiff (Or.inr (Or.inl hC2_const))
   ·
     by_cases hC2_const : ∃ k0,∀ y ∈ C2,y=k0
     · exact _at (by clear * - hgv4;omega) hgv_lt hB_eq hC_eq hBp_sp hCp_sp hB_sum hC_sum
         hpq_s (Or.inl hcards) hB_ge3 hC_ge3 hB2_le hC2_le hp1_le hnd1 hp2_le hnd2 hdiff (Or.inr (Or.inl hC2_const))
     ·

       have hC2er_ne:C2.erase c0≠ 0:=by
         intro h0;apply hC2_const;refine ⟨c0,fun y hy => ?_⟩;rw [← cons_erase hc0_C2,h0] at hy;exact mem_singleton.mp hy
       have hB2_sum_eq:B2.sum=C2.sum:=by
         have hb:=congrArg Multiset.sum (show B=gw::ₘ(B1+B2) by rw [hB_eq,hBp_sp])
         have hc:=congrArg Multiset.sum (show C=gv::ₘ(C1+C2) by rw [hC_eq,hCp_sp])
         rw [hB_sum,sum_cons,sum_add] at hb;rw [hC_sum,sum_cons,sum_add] at hc;clear * - hb hc hdiff;omega
       by_cases hdv:d_div ∣ gv
       ·
         have hC2er_all : ∀ y ∈ C2.erase c0,y=gv:=fun y hy => by
           have h1:=hC2_ge y (mem_of_mem_erase hy);have h2:=hC2_le y (mem_of_mem_erase hy)
           by_contra hne;have:y=gv - 1:=by clear * - h1 h2 hne;omega
           rw [this] at hy;exact hnot_both_div ⟨her_div _ hy,hdv⟩
         have hc0_eq:c0=gv - 1:=by
           have h1:=hC2_ge c0 hc0_C2;have h2:=hC2_le c0 hc0_C2
           by_contra hne;have hc0':c0=gv:=by clear * - h1 h2 hne;omega
           apply hC2_const;refine ⟨gv,fun y hy => ?_⟩;rw [← cons_erase hc0_C2] at hy;rcases mem_cons.mp hy with rfl | hy;exact hc0';exact hC2er_all y hy
         set m:=(C2.erase c0).card;have hm1:1≤ m:=card_pos.mpr hC2er_ne
         have hgv_in_er:gv ∈ C2.erase c0:=by
           rcases exists_mem_of_ne_zero hC2er_ne with ⟨y,hy⟩
           rwa [hC2er_all y hy] at hy
         have hC2_rep:C2=(gv - 1)::ₘMultiset.replicate m gv:=by
           dsimp [m];conv_lhs => rw [← cons_erase hc0_C2,_j hC2er_all,hc0_eq]
           rw [hc0_eq]
         have hC2_sum:C2.sum=(gv - 1)+m * gv:=by
           rw [hC2_rep,sum_cons,sum_replicate,smul_eq_mul]

         have hno_mod_m1 : ∀ x ∈ B2,x % gv≠ gv - 1:=fun x hx hmod => by
           refine hcov_C x hx gv hgv_in_er (fun g hg ⟨hgx,hgv_d⟩ => ?_);have hdiv:gv * (x / gv)+x % gv=x:=Nat.div_add_mod x gv;rw [hmod] at hdiv
           have hg_m1:g ∣ (gv - 1):=by
             have h1:g ∣ (gv * (x / gv)):=dvd_mul_of_dvd_left hgv_d _
             have:=Nat.dvd_sub hgx h1;rwa [show x - gv * (x / gv)=gv - 1 by clear * - hdiv;omega] at this
           have hg1:g ∣ 1:=by
             have:=Nat.dvd_sub hgv_d hg_m1;rwa [show gv - (gv - 1)=1 by clear * - hgv4;omega] at this
           have hg3:3≤ g:=by rcases mem_add.mp hg with h | h;exact (hB_bd g h).1;exact (hC_bd g h).1
           have:=Nat.le_of_dvd Nat.one_pos hg1;clear * - this hg3;omega

         have hex_b0 : ∃ b0 ∈ B2,1≤ b0 % gv∧b0 % gv≤ gv - 2:=by
           by_contra h;push Not at h
           have hall0 : ∀ x ∈ B2,gv ∣ x:=fun x hx => by
             have h1:x % gv < gv:=Nat.mod_lt x (by clear * - hgv4;omega)
             have h2:=hno_mod_m1 x hx
             have h0:x % gv=0:=by
               by_contra hne;have:=h x hx (by omega);clear * - this h1 h2 hgv4;omega
             exact Nat.dvd_of_mod_eq_zero h0
           have hd:gv ∣ B2.sum:=Multiset.dvd_sum hall0;rw [hB2_sum_eq,hC2_sum] at hd;have h1:gv ∣ (gv - 1):=(Nat.dvd_add_left (dvd_mul_left gv m)).mp hd
           have:=Nat.le_of_dvd (by clear * - hgv4;omega) h1;clear * - this hgv4;omega
         rcases hex_b0 with ⟨b0,hb0_mem,ht1,ht_le_m2⟩

         have hB2_c2:2≤ B2.card:=by
           by_contra hlt
           have hB2_ne:B2≠ 0:=_s hb0_mem
           have hB2_c1:B2.card=1:=by have:=card_pos.mpr hB2_ne;clear * - this hlt;omega
           rcases card_eq_one.mp hB2_c1 with ⟨u,hu⟩
           have hb0_u:b0=u:=mem_singleton.mp (by rw [← hu];exact hb0_mem)
           have hu_val:u=(gv - 1)+m * gv:=by rw [← hC2_sum,← hB2_sum_eq,hu,sum_singleton]
           have hmod:b0 % gv=gv - 1:=by
             rw [hb0_u,hu_val,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by clear * - hgv4;omega)]
           exact hno_mod_m1 b0 hb0_mem hmod
         set q_b:=b0 / gv;set t:=b0 % gv
         have hb0_div:q_b * gv+t=b0:=by dsimp [q_b,t];rw [mul_comm];exact Nat.div_add_mod b0 gv
         have hbrR_ne:B2.erase b0≠ 0:=by
           intro h0;have:=congrArg Multiset.card (cons_erase hb0_mem).symm;rw [h0,card_cons,card_zero] at this;clear * - this hB2_c2;omega
         rcases exists_mem_of_ne_zero hbrR_ne with ⟨b1,hb1_mem⟩
         have hbrR_ge:gv - 1≤ (B2.erase b0).sum:=le_trans (hB2_ge b1 (mem_of_mem_erase hb1_mem))
           (single_le_sum (fun _ _ => Nat.zero_le _) b1 hb1_mem)
         have hb0_add:b0+(B2.erase b0).sum=B2.sum:=by
           have:=congrArg Multiset.sum (cons_erase hb0_mem).symm;rw [sum_cons] at this;exact this.symm
         have hqb_le_m:q_b≤ m:=by
           by_contra hgt
           have h1:(m+1) * gv≤ q_b * gv:=Nat.mul_le_mul_right gv (by omega)
           have hmul:(m+1) * gv=m * gv+gv:=by ring
           clear * - h1 hmul hb0_div hb0_add hbrR_ge hB2_sum_eq hC2_sum ht1 hgv4;omega
         set crL:=Multiset.replicate q_b gv;set crR:=(gv - 1)::ₘMultiset.replicate (m - q_b) gv
         have hC_sp:C2=crL+crR:=by
           rw [hC2_rep];dsimp [crL,crR]
           rw [add_cons,← replicate_add,show q_b+(m - q_b)=m by clear * - hqb_le_m;omega]
         have hB_sp:B2={b0}+B2.erase b0:=by rw [singleton_add,cons_erase hb0_mem]
         have hL_sum:t+crL.sum=b0:=by dsimp [crL];rw [sum_replicate,smul_eq_mul];clear * - hb0_div;omega
         have hR_sum:t+(B2.erase b0).sum=crR.sum:=by
           have hc:=congrArg Multiset.sum hC_sp;rw [sum_add] at hc;clear * - hc hL_sum hb0_add hB2_sum_eq;omega
         have hmtL:_e b0 {b0} (t::ₘcrL):=by
           apply _E
           have hpos : ∀ z ∈ t::ₘcrL,0 < z:=fun z hz => by
             rcases mem_cons.mp hz with rfl | hz
             · clear * - ht1;omega
             · rw [(mem_replicate.mp hz).2];clear * - hgv4;omega
           have hmt0:=_bk (L:=t::ₘcrL) cons_ne_zero hpos
           have hs:(t::ₘcrL).sum=b0:=by rw [sum_cons];exact hL_sum
           exact _T hs (by simpa [hs] using hmt0)
         have hmtR:_e crR.sum (t::ₘB2.erase b0) crR:=by
           refine _af ht1 cons_ne_zero (fun w hw => ?_) hR_sum rfl;rcases mem_add.mp hw with h | h
           · have:=hB2_ge w (mem_of_mem_erase h);clear * - this ht_le_m2 hgv4;omega
           · rcases mem_cons.mp h with rfl | h
             · clear * - ht_le_m2 hgv4;omega
             · rw [(mem_replicate.mp h).2];clear * - ht_le_m2 hgv4;omega
         have hsplit:=_Y ht1 (by have:=hB2_ge b0 hb0_mem;clear * - this hgv4;omega) hmtL hmtR
         rw [← hB_sp,← hC_sp] at hsplit
         have ht2:_b (B2.sum+t+1) ((t+1)::ₘB2) ((t+1)::ₘC2) (t+1) (t+1) :=
           _X (by clear * - hR_sum hb0_add;omega) hsplit
         set w2:=t+1;set v2:=t+1;set w1:=gw - w2;set v1:=gv - v2
         have hw1_ge:1≤ w1:=by dsimp [w1,w2];clear * - ht_le_m2 hgv_lt hgv4;omega
         have hv1_ge:1≤ v1:=by dsimp [v1,v2];clear * - ht_le_m2 hgv4;omega
         have hgw_eq:w1+w2=gw:=by dsimp [w1,w2];clear * - ht_le_m2 hgv_lt hgv4;omega
         have hgv_eq:v1+v2=gv:=by dsimp [v1,v2];clear * - ht_le_m2 hgv4;omega
         have hbal1:w1+B1.sum=v1+C1.sum:=by clear * - hgw_eq hgv_eq hdiff;omega
         have hB1_pos : ∀ x ∈ B1,0 < x:=fun x hx => by have:=hB_ge3 x (by rw [hBp_sp];exact mem_add.mpr (Or.inl hx));omega
         have hC1_pos : ∀ y ∈ C1,0 < y:=fun y hy => by have:=hC_ge3 y (by rw [hCp_sp];exact mem_add.mpr (Or.inl hy));omega
         have hB1_2 : ∀ x ∈ B1,2≤ x:=fun x hx => by have:=hB_ge3 x (by rw [hBp_sp];exact mem_add.mpr (Or.inl hx));omega
         have hC1_2 : ∀ y ∈ C1,2≤ y:=fun y hy => by have:=hC_ge3 y (by rw [hCp_sp];exact mem_add.mpr (Or.inl hy));omega
         have hB2_2 : ∀ x ∈ B2,2≤ x:=fun x hx => by have:=hB_ge3 x (by rw [hBp_sp];exact mem_add.mpr (Or.inr hx));omega
         have hC2_2 : ∀ y ∈ C2,2≤ y:=fun y hy => by have:=hC_ge3 y (by rw [hCp_sp];exact mem_add.mpr (Or.inr hy));omega
         have hT1_le:B1+C1≤ Bp+Cp:=by rw [hBp_sp,hCp_sp];exact add_le_add (le_add_right _ _) (le_add_right _ _)
         have ht1:_b (w1+B1.sum) (w1::ₘB1) (v1::ₘC1) w1 v1:=by
           by_cases hB1_0:B1=0
           · rw [hB1_0] at hbal1 ⊢;simp only [sum_zero,add_zero] at hbal1 ⊢;exact _C hv1_ge hC1_pos hbal1.symm
           · by_cases hC1_0:C1=0
             · rw [hC1_0] at hbal1 ⊢;simp only [sum_zero,add_zero] at hbal1 ⊢;exact _X hbal1.symm (_ay (_C hw1_ge hB1_pos hbal1))
             · exact _G hw1_ge hv1_ge (by clear * - hgw_eq hgv_eq hgv_lt;omega)
                 hB1_0 hC1_0 hB1_pos hC1_pos rfl hbal1.symm (_a6
                   (mem_of_le hp1_le (mem_cons_self _ _))
                   (mem_of_le hp1_le (mem_cons_of_mem (mem_cons_self _ _)))
                   hT1_le hnd1 _)
         have hd_eq:(w1+B1.sum)+(B2.sum+t+1)=d:=by
           have hb:=congrArg Multiset.sum (show B=gw::ₘ(B1+B2) by rw [hB_eq,hBp_sp])
           rw [hB_sum,sum_cons,sum_add] at hb;clear * - hb hgw_eq;omega
         exact _ak (by rw [hgw_eq,hB_eq,hBp_sp]) (by rw [hgv_eq,hC_eq,hCp_sp])
           hd_eq hpq_s (Or.inl hcards)
           (_a4 hw1_ge hv1_ge hB1_2 hC1_2 rfl hbal1.symm)
           (_a4 (show 1≤ t+1 by omega) (show 1≤ t+1 by omega) hB2_2 hC2_2
             (by omega) (by clear * - hB2_sum_eq;omega)) ht1 ht2
       ·
         have hC2er_all : ∀ y ∈ C2.erase c0,y=gv - 1:=fun y hy => by
           have h1:=hC2_ge y (mem_of_mem_erase hy);have h2:=hC2_le y (mem_of_mem_erase hy)
           by_contra hne;have:y=gv:=by clear * - h1 h2 hne;omega
           rw [this] at hy;exact hdv (her_div _ hy)
         have hc0_eq:c0=gv:=by
           have h1:=hC2_ge c0 hc0_C2;have h2:=hC2_le c0 hc0_C2
           by_contra hne;have hc0':c0=gv - 1:=by clear * - h1 h2 hne;omega
           apply hC2_const;refine ⟨gv - 1,fun y hy => ?_⟩;rw [← cons_erase hc0_C2] at hy;rcases mem_cons.mp hy with rfl | hy;exact hc0';exact hC2er_all y hy
         set m:=(C2.erase c0).card;have hm1:1≤ m:=card_pos.mpr hC2er_ne
         have hC2_rep:C2=gv::ₘMultiset.replicate m (gv - 1):=by
           dsimp [m];conv_lhs => rw [← cons_erase hc0_C2,_j hC2er_all,hc0_eq]
           rw [hc0_eq]
         by_cases hB2_c2:2≤ B2.card
         · rcases _bL hgv4 hm1 hB2_c2 hB2_ge hC2_rep hB2_sum_eq with ⟨t,ht1,ht_le,ht2⟩;set w2:=t+1;set v2:=t+1;set w1:=gw - w2;set v1:=gv - v2
           have hw1_ge:1≤ w1:=by dsimp [w1,w2];clear * - ht_le hgv_lt;omega
           have hv1_ge:1≤ v1:=by dsimp [v1,v2];clear * - ht_le;omega
           have hgw_eq:w1+w2=gw:=by dsimp [w1,w2];clear * - ht_le hgv_lt;omega
           have hgv_eq:v1+v2=gv:=by dsimp [v1,v2];clear * - ht_le;omega
           have hbal1:w1+B1.sum=v1+C1.sum:=by clear * - hgw_eq hgv_eq hdiff;omega
           have hB1_pos : ∀ x ∈ B1,0 < x:=fun x hx => by have:=hB_ge3 x (by rw [hBp_sp];exact mem_add.mpr (Or.inl hx));omega
           have hC1_pos : ∀ y ∈ C1,0 < y:=fun y hy => by have:=hC_ge3 y (by rw [hCp_sp];exact mem_add.mpr (Or.inl hy));omega
           have hB1_2 : ∀ x ∈ B1,2≤ x:=fun x hx => by have:=hB_ge3 x (by rw [hBp_sp];exact mem_add.mpr (Or.inl hx));omega
           have hC1_2 : ∀ y ∈ C1,2≤ y:=fun y hy => by have:=hC_ge3 y (by rw [hCp_sp];exact mem_add.mpr (Or.inl hy));omega
           have hB2_2 : ∀ x ∈ B2,2≤ x:=fun x hx => by have:=hB_ge3 x (by rw [hBp_sp];exact mem_add.mpr (Or.inr hx));omega
           have hC2_2 : ∀ y ∈ C2,2≤ y:=fun y hy => by have:=hC_ge3 y (by rw [hCp_sp];exact mem_add.mpr (Or.inr hy));omega
           have hT1_le:B1+C1≤ Bp+Cp:=by rw [hBp_sp,hCp_sp];exact add_le_add (le_add_right _ _) (le_add_right _ _)
           have ht1:_b (w1+B1.sum) (w1::ₘB1) (v1::ₘC1) w1 v1:=by
             by_cases hB1_0:B1=0
             · rw [hB1_0] at hbal1 ⊢;simp only [sum_zero,add_zero] at hbal1 ⊢;exact _C hv1_ge hC1_pos hbal1.symm
             · by_cases hC1_0:C1=0
               · rw [hC1_0] at hbal1 ⊢;simp only [sum_zero,add_zero] at hbal1 ⊢;exact _X hbal1.symm (_ay (_C hw1_ge hB1_pos hbal1))
               · exact _G hw1_ge hv1_ge (by clear * - hgw_eq hgv_eq hgv_lt;omega)
                   hB1_0 hC1_0 hB1_pos hC1_pos rfl hbal1.symm (_a6
                     (mem_of_le hp1_le (mem_cons_self _ _))
                     (mem_of_le hp1_le (mem_cons_of_mem (mem_cons_self _ _)))
                     hT1_le hnd1 _)
           have hd_eq:(w1+B1.sum)+(B2.sum+t+1)=d:=by
             have hb:=congrArg Multiset.sum (show B=gw::ₘ(B1+B2) by rw [hB_eq,hBp_sp])
             rw [hB_sum,sum_cons,sum_add] at hb;clear * - hb hgw_eq;omega
           exact _ak (by rw [hgw_eq,hB_eq,hBp_sp]) (by rw [hgv_eq,hC_eq,hCp_sp])
             hd_eq hpq_s (Or.inl hcards)
             (_a4 hw1_ge hv1_ge hB1_2 hC1_2 rfl hbal1.symm)
             (_a4 (show 1≤ t+1 by omega) (show 1≤ t+1 by omega) hB2_2 hC2_2
               (by omega) (by clear * - hB2_sum_eq;omega)) ht1 ht2
         ·
           exfalso
           have hB2_ne:B2≠ 0:=by
             intro h0;rw [h0,sum_zero,hC2_rep,sum_cons] at hB2_sum_eq;clear * - hB2_sum_eq hgv4;omega
           have hB2_c1:B2.card=1:=by
             have:=card_pos.mpr hB2_ne;clear * - this hB2_c2;omega
           rcases card_eq_one.mp hB2_c1 with ⟨u2,hu2_eq⟩
           have hu2_le:u2≤ gw:=hB2_le u2 (by rw [hu2_eq];exact Multiset.mem_singleton_self u2)
           have hu2_val:u2=gv+m * (gv - 1):=by
             rw [hu2_eq,sum_singleton,hC2_rep,sum_cons,sum_replicate,smul_eq_mul] at hB2_sum_eq;exact hB2_sum_eq
           have hC1_le:C1.sum≤ C1.card * (gv - 1):=by
             have hle : ∀ y ∈ C1,y≤ gv - 1:=fun y hy => by
               have h2:=(hC_bd y (by rw [hCp_sp];exact mem_add.mpr (Or.inl hy))).2
               have hne:y≠ gv:=fun h => hdv (h ▸ hC1_div y hy);clear * - h2 hne;omega
             have:=_bs hle;clear * - this;omega
           have hB1_ge:6≤ B1.sum:=by
             have h1:=_g (fun x hx => hB_ge3 x (by rw [hBp_sp];exact mem_add.mpr (Or.inl hx)))
             clear * - h1 hB1_c2;omega
           have hm_lt:m < C1.card:=by
             by_contra hge
             have hmul:C1.card * (gv - 1)≤ m * (gv - 1):=Nat.mul_le_mul_right (gv - 1) (by omega)
             clear * - hu2_le hu2_val hdiff hC1_le hB1_ge hmul hgv4;omega
           have hC2_c:C2.card=m+1:=by rw [hC2_rep,card_cons,card_replicate]
           clear * - hcards hB2_c1 hC2_c hB1_c2 hm_lt hpq;omega

private lemma _bN {d p q s_rem gw gv f1 k a1 b1 a2 b2 : ℕ}
   {B C Bp Cp p1B p1C p2B p2C LbM LcM:Multiset ℕ}
   (hgv4:4≤ gv) (hgvw:gv≤ gw) (hgw_le:gw≤ gv+1) (hp4:4≤ p) (hpq:p≤ q) (hf1:f1=p∨f1=q)
   (hB_eq:B=gw::ₘBp) (hC_eq:C=gv::ₘCp)
   (hBp_eq:Bp=p1B+p2B+LbM) (hCp_eq:Cp=p1C+p2C+LcM)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hpq_s:p+q+s_rem=d)
   (hBC_pq:B.card+C.card=p+q) (_hBp3:3≤ Bp.card)
   (hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ gw) (hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ gv)
   (hp1_card:p1B.card+p1C.card=2) (hp2_card:p2B.card+p2C.card=2)
   (hp1_le:a1::ₘb1::ₘ0≤ p1B+p1C) (hnd1:NoDivIn (Bp+Cp) a1 b1)
   (hp2_le:a2::ₘb2::ₘ0≤ p2B+p2C) (hnd2:NoDivIn (Bp+Cp) a2 b2)
   (hk_lo:f1 - 3 - min (f1 - 3) LcM.card≤ k) (hk_lt:k < min (f1 - 3) LbM.card)
   (hL_ge:(gw : ℤ) - 1≤ (p1C.sum+_f (LcM.sort (· ≤ ·)) (f1 - 3 - k) : ℤ) -
     (p1B.sum+_d (LbM.sort (· ≤ ·)) k : ℤ))
   (hU_le:(p1C.sum+_d (LcM.sort (· ≤ ·)) (f1 - 3 - (k+1)) : ℤ) -
     (p1B.sum+_f (LbM.sort (· ≤ ·)) (k+1) : ℤ)≤ -((gv : ℤ) - 1))
   (hL_fail : ¬ (((LcM.sort (· ≤ ·))[0]'(by rw [length_sort];have:=lt_of_lt_of_le hk_lt (Nat.min_le_left _ _);clear * - this hk_lo;omega) : ℤ) ≤
     (gw : ℤ)+((p1C.sum+_f (LcM.sort (· ≤ ·)) (f1 - 3 - k) : ℤ) - (p1B.sum+_d (LbM.sort (· ≤ ·)) k : ℤ) - (gw : ℤ)) - 1 ∧
     ((LbM.sort (· ≤ ·))[0]'(by rw [length_sort];have:=lt_of_lt_of_le hk_lt (Nat.min_le_right _ _);clear * - this;omega) : ℤ) ≠
     (gv : ℤ)+((p1C.sum+_f (LcM.sort (· ≤ ·)) (f1 - 3 - k) : ℤ) - (p1B.sum+_d (LbM.sort (· ≤ ·)) k : ℤ) - (gw : ℤ))))
   (hU_fail : ¬ (((LcM.sort (· ≤ ·))[0]'(by rw [length_sort];have:=lt_of_lt_of_le hk_lt (Nat.min_le_left _ _);clear * - this hk_lo;omega) : ℤ) ≤
     (gw : ℤ)+(-((p1C.sum+_d (LcM.sort (· ≤ ·)) (f1 - 3 - (k+1)) : ℤ) - (p1B.sum+_f (LbM.sort (· ≤ ·)) (k+1) : ℤ)) - (gv : ℤ)) - 1 ∧
     ((LbM.sort (· ≤ ·))[0]'(by rw [length_sort];have:=lt_of_lt_of_le hk_lt (Nat.min_le_right _ _);clear * - this;omega) : ℤ) ≠
     (gv : ℤ)+(-((p1C.sum+_d (LcM.sort (· ≤ ·)) (f1 - 3 - (k+1)) : ℤ) - (p1B.sum+_f (LbM.sort (· ≤ ·)) (k+1) : ℤ)) - (gv : ℤ))))
   (hcov :
     (∃ a0 ∈ Bp,(∀ x ∈ Bp.erase a0,∀ y ∈ Cp,¬ NoDivIn (Bp+Cp) x y) ∧
       (gw=gv→ ∀ y ∈ Cp,y≤ gv - 1) ∧
       (LbM.card=1→ (∀ y ∈ LcM,y=gv - 1)→ gw=gv→ (∀ x ∈ LbM,x=gv)→ False) ∧
       (LbM.card=1→ (∀ y ∈ LcM,y=gv)→ gw=gv+1→ (∀ x ∈ LbM,x=gv+1)→ False) ∧
       (gw=gv+1→ (∀ y ∈ LcM,y=gv)→ (∃ m,LbM=(gv - 1)::ₘMultiset.replicate m gv)→ False) ∧
       (gw=gv+1→ (∀ y ∈ LcM,y=gv)→ (∃ m,LbM=(gv+1)::ₘMultiset.replicate m gv)→ False) ∧
       (gw=gv→ (∀ y ∈ LcM,y=gv - 1)→ (∃ m,1≤ m∧LbM=gv::ₘMultiset.replicate m (gv - 1))→ False)) ∨
     (∃ c0 ∈ Cp,(∀ x ∈ Bp,∀ y ∈ Cp.erase c0,¬ NoDivIn (Bp+Cp) x y) ∧
       (LcM.card=1→ (∀ y ∈ LcM,y=gv)→ (∃ x ∈ LbM,∃ y ∈ LcM,NoDivIn (Bp+Cp) x y)→ False) ∧
       (gw=gv→ (∀ x ∈ LbM,x=gv)→ (∃ m,LcM=(gv - 1)::ₘMultiset.replicate m gv) →
         (∃ x ∈ LbM,∃ y ∈ LcM,NoDivIn (Bp+Cp) x y)→ False) ∧
       (gw=gv→ (∀ x ∈ LbM,x=gv - 1)→ (∃ m,1≤ m∧LcM=gv::ₘMultiset.replicate m (gv - 1)) →
         (∃ x ∈ LbM,∃ y ∈ LcM,NoDivIn (Bp+Cp) x y)→ False) ∧
       (gw=gv→ LcM.card=1→ (∀ y ∈ LcM,y=gv - 1) →
         (∃ x ∈ LbM,∃ y ∈ LcM,NoDivIn (Bp+Cp) x y)→ False)))

   (hmod1 :
     (∀ m0,(m0=gv - 1∨m0=gv)→ (∀ x ∈ LbM,x=m0)→ (∀ y ∈ LcM,y=m0) →
         ¬ ((m0 : ℤ) ∣ ((p1C.sum : ℤ) - (p1B.sum : ℤ))) ∧
         (gw=gv+1→ m0=gv →
           (p1C.sum+_f (LcM.sort (· ≤ ·)) (f1 - 3 - k) : ℤ) - (p1B.sum+_d (LbM.sort (· ≤ ·)) k : ℤ)=(gv : ℤ)+1 →
           (p2C=0∨p2B=0))) ∨
     (gv < gw∧p1B=0∧(gw=gv+1→ (∀ x ∈ LbM,x=gv)→ (∀ y ∈ LcM,y=gv) →
         (p1C.sum+_f (LcM.sort (· ≤ ·)) (f1 - 3 - k) : ℤ) - (p1B.sum+_d (LbM.sort (· ≤ ·)) k : ℤ)=(gv : ℤ)+1 →
         _p d p q s_rem B C))) :
   _p d p q s_rem B C:=by
 have hM3 : ∀ g ∈ Bp+Cp,3≤ g:=fun g hg => by
   rcases mem_add.mp hg with h | h;exact (hB_bd g h).1;exact (hC_bd g h).1
 set Lb:=LbM.sort (· ≤ ·);set Lc:=LcM.sort (· ≤ ·)
 have hLb_len:Lb.length=LbM.card:=length_sort (· ≤ ·)
 have hLc_len:Lc.length=LcM.card:=length_sort (· ≤ ·)
 have hLb_s:Lb.Pairwise (· ≤ ·):=pairwise_sort LbM (· ≤ ·)
 have hLc_s:Lc.Pairwise (· ≤ ·):=pairwise_sort LcM (· ≤ ·)
 have hLb_coe:(Lb:Multiset ℕ)=LbM:=sort_eq LbM (· ≤ ·)
 have hLc_coe:(Lc:Multiset ℕ)=LcM:=sort_eq LcM (· ≤ ·)
 set r:=f1 - 3 - k
 have hk_lt_Lb:k < Lb.length:=by rw [hLb_len];exact lt_of_lt_of_le hk_lt (Nat.min_le_right _ _)
 have hk_lt_m1:k < f1 - 3:=lt_of_lt_of_le hk_lt (Nat.min_le_left _ _)
 have hr_ge1:1≤ r:=by dsimp [r];clear * - hk_lt_m1;omega
 have hr_le_Lc:r≤ Lc.length:=by rw [hLc_len];dsimp [r];clear * - hk_lo;omega
 have hr_sub:f1 - 3 - (k+1)=r - 1:=by dsimp [r];clear * - hk_lt_m1;omega
 have hLb_pos:0 < Lb.length:=by clear * - hk_lt_Lb;omega
 have hLc_pos:0 < Lc.length:=by clear * - hr_ge1 hr_le_Lc;omega
 set b0:=Lb[0]'hLb_pos;set c0:=Lc[0]'hLc_pos
 have hb0_in:b0 ∈ LbM:=by rw [← hLb_coe];exact mem_coe.mpr (getElem_mem hLb_pos)
 have hc0_in:c0 ∈ LcM:=by rw [← hLc_coe];exact mem_coe.mpr (getElem_mem hLc_pos)
 have hb0_min : ∀ x ∈ LbM,b0≤ x:=fun x hx => by
   have hx':x ∈ Lb:=(mem_sort (· ≤ ·)).mpr hx
   rcases List.mem_iff_getElem.mp hx' with ⟨i,hi,rfl⟩;exact _y hLb_s (Nat.zero_le i) hi
 have hc0_min : ∀ y ∈ LcM,c0≤ y:=fun y hy => by
   have hy':y ∈ Lc:=(mem_sort (· ≤ ·)).mpr hy
   rcases List.mem_iff_getElem.mp hy' with ⟨i,hi,rfl⟩;exact _y hLc_s (Nat.zero_le i) hi
 have hb0_bd:=hB_bd b0 (by rw [hBp_eq];exact mem_add.mpr (Or.inr hb0_in))
 have hc0_bd:=hC_bd c0 (by rw [hCp_eq];exact mem_add.mpr (Or.inr hc0_in))
 have hstepB:_f Lb (k+1)≤ b0+_d Lb k:=by
   have:=_Z hLb_s hk_lt_Lb;clear * - this;omega
 have hstepC:_f Lc r≤ c0+_d Lc (r - 1):=by
   have h1:=_Z hLc_s (show r - 1 < Lc.length by clear * - hr_ge1 hr_le_Lc;omega)
   rw [show r - 1+1=r by clear * - hr_ge1;omega] at h1;clear * - h1;omega
 set sL : ℤ := (p1C.sum+_f Lc r : ℤ) - (p1B.sum+_d Lb k : ℤ) - (gw : ℤ);set sU : ℤ := -((p1C.sum+_d Lc (r - 1) : ℤ) - (p1B.sum+_f Lb (k+1) : ℤ)) - (gv : ℤ)
 have hsL_lo : -1≤ sL:=by dsimp [sL];clear * - hL_ge;omega
 have hsU_lo : -1≤ sU:=by dsimp [sU];rw [hr_sub] at hU_le;clear * - hU_le;omega
 have hsum_s:sL+sU≤ ((b0 : ℤ) - (gw : ℤ))+((c0 : ℤ) - (gv : ℤ)):=by
   dsimp [sL,sU];clear * - hstepB hstepC;omega
 have hgap2:(gw - b0)+(gv - c0)≤ 2:=by clear * - hsum_s hsL_lo hsU_lo hb0_bd hc0_bd;omega
 have hL_fail' : ¬ ((c0 : ℤ)≤ (gw : ℤ)+sL - 1∧(b0 : ℤ)≠ (gv : ℤ)+sL):=hL_fail
 have hU_fail' : ¬ ((c0 : ℤ)≤ (gw : ℤ)+sU - 1∧(b0 : ℤ)≠ (gv : ℤ)+sU):=by
   dsimp [sU,c0,b0,Lb,Lc];rw [← hr_sub];exact hU_fail

 have hclose_all_eq : ∀ m0,(m0=gv - 1∨m0=gv)→ (∀ x ∈ LbM,x=m0)→ (∀ y ∈ LcM,y=m0) →
     _p d p q s_rem B C:=by
   intro m0 hm0 hLb_all hLc_all
   have hm0_pos:0 < m0:=by rcases hm0 with h | h <;> (clear * - h hgv4;omega)
   have hms_Lc:_f Lc r=r * m0:=_N (fun y hy => hLc_all y (by rw [← hLc_coe];exact mem_coe.mpr hy)) hr_le_Lc
   have hmx_Lb:_d Lb k=k * m0:=_M (fun x hx => hLb_all x (by rw [← hLb_coe];exact mem_coe.mpr hx)) (by clear * - hk_lt_Lb;omega)
   have hms_Lb:_f Lb (k+1)=(k+1) * m0:=_N (fun x hx => hLb_all x (by rw [← hLb_coe];exact mem_coe.mpr hx)) (by clear * - hk_lt_Lb;omega)
   have hmx_Lc:_d Lc (r - 1)=(r - 1) * m0:=_M (fun y hy => hLc_all y (by rw [← hLc_coe];exact mem_coe.mpr hy)) (by clear * - hr_ge1 hr_le_Lc;omega)
   have hb0_eq:b0=m0:=hLb_all b0 hb0_in;have hc0_eq:c0=m0:=hLc_all c0 hc0_in
   have hsL_sU:sL+sU=2 * (m0 : ℤ) - (gw : ℤ) - (gv : ℤ):=by
     have h1:((r : ℤ) * (m0 : ℤ) - ((r - 1 : ℕ) : ℤ) * (m0 : ℤ))=(m0 : ℤ):=by
       have:(r : ℤ) - ((r - 1 : ℕ) : ℤ)=1:=by clear * - hr_ge1;omega
       nlinarith only [this]
     have h2:(((k+1 : ℕ) : ℤ) * (m0 : ℤ) - (k : ℤ) * (m0 : ℤ))=(m0 : ℤ):=by push_cast;ring
     have hsL_eq1:sL=(p1C.sum : ℤ)+(r : ℤ) * (m0 : ℤ) - ((p1B.sum : ℤ)+(k : ℤ) * (m0 : ℤ)) - (gw : ℤ):=by
       dsimp [sL];rw [hms_Lc,hmx_Lb];push_cast;ring
     have hsU_eq1:sU = -((p1C.sum : ℤ)+((r - 1 : ℕ) : ℤ) * (m0 : ℤ) - ((p1B.sum : ℤ)+((k+1 : ℕ) : ℤ) * (m0 : ℤ))) - (gv : ℤ):=by
       dsimp [sU];rw [hms_Lb,hmx_Lc];push_cast;ring
     clear * - hsL_eq1 hsU_eq1 h1 h2;linarith
   have hL_val:(p1C.sum : ℤ) - (p1B.sum : ℤ)+((r : ℤ) - (k : ℤ)) * (m0 : ℤ)=(gw : ℤ)+sL:=by
     dsimp [sL];rw [hms_Lc,hmx_Lb];push_cast;ring

   have hcases:(gw=gv∧m0=gv - 1∧sL = -1)∨(gw=gv∧m0=gv∧sL=0) ∨
       (gw=gv+1∧m0=gv∧sL = -1)∨(gw=gv+1∧m0=gv∧sL=0∧sU = -1):=by
     rcases hm0 with hm0_eq | hm0_eq
     · by_cases hge:gw=gv
       · left;refine ⟨hge,hm0_eq,?_⟩;clear * - hge hm0_eq hsL_sU hsL_lo hsU_lo hgv4;omega
       · exfalso;clear * - hgvw hgw_le hge hm0_eq hsL_sU hsL_lo hsU_lo hgv4;omega
     · by_cases hge:gw=gv
       · right;left;refine ⟨hge,hm0_eq,?_⟩;rw [hb0_eq,hc0_eq,hm0_eq,hge] at hL_fail' hU_fail';clear * - hge hm0_eq hsL_sU hsL_lo hsU_lo hL_fail' hU_fail';omega
       · have hgw1:gw=gv+1:=by clear * - hgvw hgw_le hge;omega
         rw [hb0_eq,hc0_eq,hm0_eq,hgw1] at hL_fail' hU_fail'
         have:sL = -1∨(sL=0∧sU = -1):=by clear * - hgw1 hm0_eq hsL_sU hsL_lo hsU_lo hL_fail' hU_fail';omega
         rcases this with hs | ⟨hs1,hs2⟩
         · exact Or.inr (Or.inr (Or.inl ⟨hgw1,hm0_eq,hs⟩))
         · exact Or.inr (Or.inr (Or.inr ⟨hgw1,hm0_eq,hs1,hs2⟩))
   rcases hmod1 with h1 | ⟨hgv_lt,hp1B0,hclose_p1⟩
   · rcases h1 m0 hm0 hLb_all hLc_all with ⟨hnd_m0,hgv1_ok⟩;rcases hcases with ⟨hgw0,hm0_eq,hsL_eq⟩ | ⟨hgw0,hm0_eq,hsL_eq⟩ | ⟨hgw1,hm0_eq,hsL_eq⟩ | ⟨hgw1,hm0_eq,hsL_eq,hsU_eq⟩
     · exfalso;refine hnd_m0 ⟨1 - ((r : ℤ) - (k : ℤ)),?_⟩
       rw [hgw0,hm0_eq,hsL_eq] at hL_val;have hcast:((gv - 1 : ℕ) : ℤ)=(gv : ℤ) - 1:=by clear * - hgv4;omega
       rw [hcast] at hL_val;rw [hm0_eq,hcast];ring_nf at hL_val ⊢;linarith
     · exfalso;refine hnd_m0 ⟨1 - ((r : ℤ) - (k : ℤ)),?_⟩;rw [hgw0,hm0_eq,hsL_eq] at hL_val;rw [hm0_eq];ring_nf at hL_val ⊢;linarith
     · exfalso;refine hnd_m0 ⟨1 - ((r : ℤ) - (k : ℤ)),?_⟩;rw [hgw1,hm0_eq,hsL_eq] at hL_val;rw [Nat.cast_add,Nat.cast_one] at hL_val;rw [hm0_eq];ring_nf at hL_val ⊢;linarith
     · subst hgw1;have hLb_gv : ∀ x ∈ LbM,x=gv:=fun x hx => (hLb_all x hx).trans hm0_eq;have hLc_gv : ∀ y ∈ LcM,y=gv:=fun y hy => (hLc_all y hy).trans hm0_eq
       have hL_eq:(p1C.sum+_f (LcM.sort (· ≤ ·)) (f1 - 3 - k) : ℤ) - (p1B.sum+_d (LbM.sort (· ≤ ·)) k : ℤ)=(gv : ℤ)+1:=by
         dsimp [sL,r,Lb,Lc] at hsL_eq;clear * - hsL_eq;omega
       have hU_eq:(p1C.sum+_d (LcM.sort (· ≤ ·)) (f1 - 3 - (k+1)) : ℤ) - (p1B.sum+_f (LbM.sort (· ≤ ·)) (k+1) : ℤ) = -((gv : ℤ) - 1):=by
         dsimp [sU,Lb,Lc] at hsU_eq;rw [hr_sub];clear * - hsU_eq;omega
       exact _bA hgv4 hp4 hpq hf1 hB_eq hC_eq hBp_eq hCp_eq hB_sum hC_sum hpq_s
         hBC_pq hB_bd hC_bd hp1_card hp2_card hp1_le hnd1 hp2_le hnd2 hLb_gv hLc_gv hk_lo hk_lt
         hL_eq hU_eq (hgv1_ok rfl hm0_eq hL_eq)
   ·
     rcases hcases with ⟨hgw0,hm0_eq,hsL_eq⟩ | ⟨hgw0,hm0_eq,hsL_eq⟩ | ⟨hgw1,hm0_eq,hsL_eq⟩ | ⟨hgw1,hm0_eq,hsL_eq,_⟩
     · exfalso;clear * - hgw0 hgv_lt;omega
     · exfalso;clear * - hgw0 hgv_lt;omega
     · subst hgw1;have hLb_gv : ∀ x ∈ LbM,x=gv:=fun x hx => (hLb_all x hx).trans hm0_eq;have hLc_gv : ∀ y ∈ LcM,y=gv:=fun y hy => (hLc_all y hy).trans hm0_eq
       have hL_eq:(p1C.sum+_f (LcM.sort (· ≤ ·)) (f1 - 3 - k) : ℤ) - (p1B.sum+_d (LbM.sort (· ≤ ·)) k : ℤ)=(gv : ℤ):=by
         dsimp [sL,r,Lb,Lc] at hsL_eq;clear * - hsL_eq;omega
       exact _bg hgv4 hp4 hpq hf1 hB_eq hC_eq hBp_eq hCp_eq hB_sum hC_sum hpq_s
         hBC_pq hB_bd hC_bd hp1_card hp1B0 hp1_le hnd1 hLb_gv hLc_gv hk_lo hk_lt hL_eq
     · have hLb_gv : ∀ x ∈ LbM,x=gv:=fun x hx => (hLb_all x hx).trans hm0_eq;have hLc_gv : ∀ y ∈ LcM,y=gv:=fun y hy => (hLc_all y hy).trans hm0_eq
       exact hclose_p1 hgw1 hLb_gv hLc_gv (by dsimp [sL] at hsL_eq;clear * - hsL_eq hgw1;omega)
 have hc0_ge_m1:gv - 1≤ c0:=by
   clear * - hsum_s hsL_lo hsU_lo hL_fail' hgvw hb0_bd hc0_bd hgv4;omega

 by_cases hbc_eq:b0=c0
 ·
   have hc0_cases:(c0=gv - 1∧gw=gv)∨c0=gv:=by
     clear * - hbc_eq hgap2 hgvw hgw_le hb0_bd hc0_bd;omega
   rcases hc0_cases with ⟨hc0_m1,hgw0⟩ | hc0_gv
   ·
     have hb0_m1:b0=gv - 1:=by clear * - hbc_eq hc0_m1;omega

     have hsL_m1:sL = -1:=by clear * - hsum_s hsL_lo hsU_lo hb0_m1 hc0_m1 hgw0 hgv4;omega
     have hsU_m1:sU = -1:=by clear * - hsum_s hsL_lo hsU_lo hb0_m1 hc0_m1 hgw0 hgv4;omega

     have hmaxB_eq:_f Lb (k+1)=b0+_d Lb k:=by
       dsimp [sL,sU] at hsL_m1 hsU_m1;clear * - hstepB hstepC hsL_m1 hsU_m1 hb0_m1 hc0_m1 hgw0 hgv4;omega
     have hmaxC_eq:_f Lc r=c0+_d Lc (r - 1):=by
       dsimp [sL,sU] at hsL_m1 hsU_m1;clear * - hstepB hstepC hsL_m1 hsU_m1 hb0_m1 hc0_m1 hgw0 hgv4;omega

     by_cases hLb_all : ∀ x ∈ LbM,x=gv - 1
     · by_cases hLc_all : ∀ y ∈ LcM,y=gv - 1
       · exact hclose_all_eq (gv - 1) (Or.inl rfl) hLb_all hLc_all
       · exfalso
         have hex_y : ∃ y ∈ LcM,y=gv:=by
           push Not at hLc_all;rcases hLc_all with ⟨y,hy,hne⟩
           have h1:=hc0_min y hy;have h2:=(hC_bd y (by rw [hCp_eq];exact mem_add.mpr (Or.inr hy))).2
           exact ⟨y,hy,by clear * - h1 h2 hne hc0_m1;omega⟩
         rcases hex_y with ⟨y_gv,hy_Lc_raw,hy_gv_eq⟩;have hy_Lc:gv ∈ LcM:=hy_gv_eq ▸ hy_Lc_raw
         have hnd_m1:NoDivIn (Bp+Cp) (gv - 1) gv:=_K hM3 (by clear * - hgv4;omega) (by clear * - hgv4;omega)
         rcases hcov with ⟨_,_,_,hBcov_le,_,_,_,_,_⟩ | ⟨c0_v,_,hcovC,_,_,hC_rep_m1,_⟩
         · have:=hBcov_le hgw0 gv (by rw [hCp_eq];exact mem_add.mpr (Or.inr hy_Lc))
           clear * - this hgv4;omega
         ·
           have hc0v_eq:gv=c0_v:=by
             by_contra hne
             exact hcovC (gv - 1) (by rw [hBp_eq];exact mem_add.mpr (Or.inr (hb0_m1 ▸ hb0_in)))
               gv ((mem_erase_of_ne hne).mpr (by rw [hCp_eq];exact mem_add.mpr (Or.inr hy_Lc))) hnd_m1
           have her_all : ∀ y ∈ LcM.erase gv,y=gv - 1:=fun y hy => by
             have h1:=hc0_min y (mem_of_mem_erase hy)
             have h2:=(hC_bd y (by rw [hCp_eq];exact mem_add.mpr (Or.inr (mem_of_mem_erase hy)))).2
             by_contra hne
             have hy_gv:y=gv:=by clear * - h1 h2 hne hc0_m1;omega
             have hy_Cp:y ∈ Cp.erase c0_v:=by
               rw [← hc0v_eq,hCp_eq,erase_add_right_pos (p1C+p2C) hy_Lc];exact mem_add.mpr (Or.inr hy)
             exact hcovC (gv - 1) (by rw [hBp_eq];exact mem_add.mpr (Or.inr (hb0_m1 ▸ hb0_in))) y hy_Cp (hy_gv ▸ hnd_m1)
           have hm1:1≤ (LcM.erase gv).card:=card_pos.mpr (_s
             ((mem_erase_of_ne (by clear * - hgv4;omega)).mpr (hc0_m1 ▸ hc0_in)))
           refine hC_rep_m1 hgw0 hLb_all ⟨(LcM.erase gv).card,hm1,?_⟩ ⟨gv - 1,hb0_m1 ▸ hb0_in,gv,hy_Lc,hnd_m1⟩
           conv_lhs => rw [← cons_erase hy_Lc,_j her_all]
     ·
       exfalso;push Not at hLb_all;rcases hLb_all with ⟨x,hx_Lb,hx_ne⟩
       have hx_gv:x=gv:=by
         have h1:=hb0_min x hx_Lb;have h2:=(hB_bd x (by rw [hBp_eq];exact mem_add.mpr (Or.inr hx_Lb))).2
         clear * - h1 h2 hx_ne hb0_m1 hgw0;omega
       have hnd_1m:NoDivIn (Bp+Cp) gv (gv - 1):=_K hM3 (by clear * - hgv4;omega) (by clear * - hgv4;omega)
       rcases hcov with ⟨a0,_,hcovB,hBcov_le,_,_,_,_,hB_rep_m1⟩ | ⟨c0_v,_,hcovC,_,_,_,hC_c1_m1⟩
       ·
         have hLc_all : ∀ y ∈ LcM,y=gv - 1:=fun y hy => by
           have h1:=hc0_min y hy
           have h2:=hBcov_le hgw0 y (by rw [hCp_eq];exact mem_add.mpr (Or.inr hy))
           clear * - h1 h2 hc0_m1;omega
         have ha0_eq:gv=a0:=by
           by_contra hne
           exact hcovB gv ((mem_erase_of_ne hne).mpr (by rw [hBp_eq];exact mem_add.mpr (Or.inr (hx_gv ▸ hx_Lb))))
             (gv - 1) (by rw [hCp_eq];exact mem_add.mpr (Or.inr (hc0_m1 ▸ hc0_in))) hnd_1m
         have her_all : ∀ z ∈ LbM.erase gv,z=gv - 1:=fun z hz => by
           have h1:=hb0_min z (mem_of_mem_erase hz)
           have h2:=(hB_bd z (by rw [hBp_eq];exact mem_add.mpr (Or.inr (mem_of_mem_erase hz)))).2
           by_contra hne
           have hz_gv:z=gv:=by clear * - h1 h2 hne hb0_m1 hgw0;omega
           have hz_Bp:z ∈ Bp.erase a0:=by
             rw [← ha0_eq,hBp_eq,erase_add_right_pos (p1B+p2B) (hx_gv ▸ hx_Lb)];exact mem_add.mpr (Or.inr hz)
           exact hcovB z hz_Bp (gv - 1) (by rw [hCp_eq];exact mem_add.mpr (Or.inr (hc0_m1 ▸ hc0_in))) (hz_gv ▸ hnd_1m)
         have hm1:1≤ (LbM.erase gv).card:=card_pos.mpr (_s
           ((mem_erase_of_ne (by clear * - hgv4;omega)).mpr (hb0_m1 ▸ hb0_in)))
         have hgv_Lb:gv ∈ LbM:=hx_gv ▸ hx_Lb;refine hB_rep_m1 hgw0 hLc_all ⟨(LbM.erase gv).card,hm1,?_⟩
         conv_lhs => rw [← cons_erase hgv_Lb,_j her_all]
       ·
         have hc0v_eq:gv - 1=c0_v:=by
           by_contra hne
           exact hcovC gv (by rw [hBp_eq];exact mem_add.mpr (Or.inr (hx_gv ▸ hx_Lb)))
             (gv - 1) ((mem_erase_of_ne hne).mpr (by rw [hCp_eq];exact mem_add.mpr (Or.inr (hc0_m1 ▸ hc0_in)))) hnd_1m
         have hLc_c1:LcM.card=1:=by
           by_contra hne
           have h2:2≤ LcM.card:=by have:=card_pos.mpr (_s hc0_in);clear * - this hne;omega
           have hne_er:LcM.erase (gv - 1)≠ 0:=by
             intro h0;have:=congrArg Multiset.card (cons_erase (hc0_m1 ▸ hc0_in)).symm;rw [h0,card_cons,card_zero] at this;clear * - this h2;omega
           rcases exists_mem_of_ne_zero hne_er with ⟨y1,hy1_er⟩;have h1:=hc0_min y1 (mem_of_mem_erase hy1_er)
           have h2:=(hC_bd y1 (by rw [hCp_eq];exact mem_add.mpr (Or.inr (mem_of_mem_erase hy1_er)))).2
           have hy1_Cp:y1 ∈ Cp.erase c0_v:=by
             rw [← hc0v_eq,hCp_eq,erase_add_right_pos (p1C+p2C) (hc0_m1 ▸ hc0_in)];exact mem_add.mpr (Or.inr hy1_er)
           by_cases hy1_gv:y1=gv
           · exact hcovC (gv - 1) (by rw [hBp_eq];exact mem_add.mpr (Or.inr (hb0_m1 ▸ hb0_in))) y1 hy1_Cp
               (hy1_gv ▸ _K (x:=gv - 1) (y:=gv) hM3 (by clear * - hgv4;omega) (by clear * - hgv4;omega))
           · have hy1_m1:y1=gv - 1:=by clear * - h1 h2 hc0_m1 hy1_gv;omega
             exact hcovC gv (by rw [hBp_eq];exact mem_add.mpr (Or.inr (hx_gv ▸ hx_Lb))) y1 hy1_Cp (hy1_m1 ▸ hnd_1m)
         have hLc_all : ∀ y ∈ LcM,y=gv - 1:=fun y hy => by
           have hgm1_Lc:gv - 1 ∈ LcM:=hc0_m1 ▸ hc0_in;have h1:=congrArg Multiset.card (cons_erase hgm1_Lc).symm;rw [hLc_c1,card_cons] at h1
           have h0:LcM.erase (gv - 1)=0:=card_eq_zero.mp (by omega)
           rw [← cons_erase hgm1_Lc,h0] at hy;exact mem_singleton.mp hy
         exact hC_c1_m1 hgw0 hLc_c1 hLc_all ⟨gv,hx_gv ▸ hx_Lb,gv - 1,hc0_m1 ▸ hc0_in,hnd_1m⟩
   ·
     have hb0_gv:b0=gv:=by clear * - hbc_eq hc0_gv;omega
     have hLc_all : ∀ y ∈ LcM,y=gv:=fun y hy => by
       have h1:=hc0_min y hy;have h2:=(hC_bd y (by rw [hCp_eq];exact mem_add.mpr (Or.inr hy))).2
       clear * - h1 h2 hc0_gv;omega
     by_cases hLb_all : ∀ x ∈ LbM,x=gv
     · exact hclose_all_eq gv (Or.inr rfl) hLb_all hLc_all
     ·
       exfalso;push Not at hLb_all;rcases hLb_all with ⟨x,hx_Lb,hx_ne⟩
       have hx_eq:x=gv+1:=by
         have h1:=hb0_min x hx_Lb;have h2:=(hB_bd x (by rw [hBp_eq];exact mem_add.mpr (Or.inr hx_Lb))).2
         clear * - h1 h2 hx_ne hb0_gv hgw_le;omega
       have hgw1:gw=gv+1:=by
         have h2:=(hB_bd x (by rw [hBp_eq];exact mem_add.mpr (Or.inr hx_Lb))).2
         clear * - h2 hx_eq hgw_le;omega
       have hnd_1:NoDivIn (Bp+Cp) (gv+1) gv:=_K hM3 (by omega) (by omega)
       rcases hcov with ⟨a0,_,hcovB,_,_,_,_,hB_rep_p1,_⟩ | ⟨c0_v,_,hcovC,hC_c1_gv,_,_,_⟩
       ·
         have ha0_eq:gv+1=a0:=by
           by_contra hne
           exact hcovB (gv+1) ((mem_erase_of_ne hne).mpr (by rw [hBp_eq];exact mem_add.mpr (Or.inr (hx_eq ▸ hx_Lb))))
             gv (by rw [hCp_eq];exact mem_add.mpr (Or.inr (hc0_gv ▸ hc0_in))) hnd_1
         have her_all : ∀ z ∈ LbM.erase (gv+1),z=gv:=fun z hz => by
           have h1:=hb0_min z (mem_of_mem_erase hz)
           have h2:=(hB_bd z (by rw [hBp_eq];exact mem_add.mpr (Or.inr (mem_of_mem_erase hz)))).2
           by_contra hne
           have hz1:z=gv+1:=by clear * - h1 h2 hne hb0_gv hgw1;omega
           have hz_Bp:z ∈ Bp.erase a0:=by
             rw [← ha0_eq,hBp_eq,erase_add_right_pos (p1B+p2B) (hx_eq ▸ hx_Lb)];exact mem_add.mpr (Or.inr hz)
           exact hcovB z hz_Bp gv (by rw [hCp_eq];exact mem_add.mpr (Or.inr (hc0_gv ▸ hc0_in))) (hz1 ▸ hnd_1)
         have hgp1_Lb:gv+1 ∈ LbM:=hx_eq ▸ hx_Lb;refine hB_rep_p1 hgw1 hLc_all ⟨(LbM.erase (gv+1)).card,?_⟩
         conv_lhs => rw [← cons_erase hgp1_Lb,_j her_all]
       ·
         have hc0v_eq:gv=c0_v:=by
           by_contra hne
           exact hcovC (gv+1) (by rw [hBp_eq];exact mem_add.mpr (Or.inr (hx_eq ▸ hx_Lb)))
             gv ((mem_erase_of_ne hne).mpr (by rw [hCp_eq];exact mem_add.mpr (Or.inr (hc0_gv ▸ hc0_in)))) hnd_1
         have hLc_c1:LcM.card=1:=by
           by_contra hne
           have h2:2≤ LcM.card:=by have:=card_pos.mpr (_s hc0_in);clear * - this hne;omega
           have hne_er:LcM.erase gv≠ 0:=by
             intro h0;have:=congrArg Multiset.card (cons_erase (hc0_gv ▸ hc0_in)).symm;rw [h0,card_cons,card_zero] at this;clear * - this h2;omega
           rcases exists_mem_of_ne_zero hne_er with ⟨y1,hy1_er⟩;have hy1_eq:y1=gv:=hLc_all y1 (mem_of_mem_erase hy1_er)
           have hy1_Cp:y1 ∈ Cp.erase c0_v:=by
             rw [← hc0v_eq,hCp_eq,erase_add_right_pos (p1C+p2C) (hc0_gv ▸ hc0_in)];exact mem_add.mpr (Or.inr hy1_er)
           exact hcovC (gv+1) (by rw [hBp_eq];exact mem_add.mpr (Or.inr (hx_eq ▸ hx_Lb)))
             y1 hy1_Cp (hy1_eq ▸ hnd_1)
         exact hC_c1_gv hLc_c1 hLc_all ⟨gv+1,hx_eq ▸ hx_Lb,gv,hc0_gv ▸ hc0_in,hnd_1⟩
 ·
   exfalso
   have hnd_bc:NoDivIn (Bp+Cp) b0 c0:=_K hM3 hbc_eq (by
     clear * - hc0_ge_m1 hgap2 hgvw hgw_le hb0_bd hc0_bd hgv4;omega)
   rcases hcov with ⟨a0,_,hcovB,hBcov_le,hB_c1_eq,hB_c1_p1,hB_rep_gm1,_,_⟩ | ⟨c0_v,_,hcovC,hC_c1_gv,hC_rep_gv,_,_⟩
   ·
     have hb0_eq_a0:b0=a0:=by
       by_contra hne
       exact hcovB b0 ((mem_erase_of_ne hne).mpr (by rw [hBp_eq];exact mem_add.mpr (Or.inr hb0_in)))
         c0 (by rw [hCp_eq];exact mem_add.mpr (Or.inr hc0_in)) hnd_bc

     have hLb_er_eq : ∀ x ∈ LbM.erase b0,x=c0:=fun x hx => by
       have h1:=hb0_min x (mem_of_mem_erase hx)
       have h2:=(hB_bd x (by rw [hBp_eq];exact mem_add.mpr (Or.inr (mem_of_mem_erase hx)))).2
       by_contra hne
       have hnd_xc:NoDivIn (Bp+Cp) x c0:=_K hM3 hne (by
         clear * - hc0_ge_m1 h1 h2 hgap2 hgvw hgw_le hb0_bd hc0_bd hgv4;omega)
       have hx_Bp:x ∈ Bp.erase a0:=by
         rw [← hb0_eq_a0,hBp_eq,erase_add_right_pos (p1B+p2B) hb0_in];exact mem_add.mpr (Or.inr hx)
       exact hcovB x hx_Bp c0 (by rw [hCp_eq];exact mem_add.mpr (Or.inr hc0_in)) hnd_xc
     by_cases hc0_gv:c0=gv
     · have hLc_all : ∀ y ∈ LcM,y=gv:=fun y hy => by
         have h1:=hc0_min y hy;have h2:=(hC_bd y (by rw [hCp_eq];exact mem_add.mpr (Or.inr hy))).2
         clear * - h1 h2 hc0_gv;omega
       by_cases hgw0:gw=gv
       · have:=hBcov_le hgw0 gv (by rw [hCp_eq];exact mem_add.mpr (Or.inr (hc0_gv ▸ hc0_in)))
         clear * - this hgv4;omega
       · have hgw1:gw=gv+1:=by clear * - hgvw hgw_le hgw0;omega
         by_cases hb1:b0=gv+1
         · have hLb_c1:LbM.card=1:=by
             by_contra hne
             have h2:2≤ LbM.card:=by have:=card_pos.mpr (_s hb0_in);clear * - this hne;omega
             have hne_er:LbM.erase b0≠ 0:=by
               intro h0;have:=congrArg Multiset.card (cons_erase hb0_in).symm;rw [h0,card_cons,card_zero] at this;clear * - this h2;omega
             rcases exists_mem_of_ne_zero hne_er with ⟨x1,hx1_er⟩;have h1:=hb0_min x1 (mem_of_mem_erase hx1_er);have h2:=hLb_er_eq x1 hx1_er;clear * - h1 h2 hb1 hc0_gv;omega
           have hLb_all : ∀ x ∈ LbM,x=gv+1:=fun x hx => by
             have h1:=hb0_min x hx;have h2:=(hB_bd x (by rw [hBp_eq];exact mem_add.mpr (Or.inr hx))).2
             clear * - h1 h2 hb1 hgw1;omega
           exact hB_c1_p1 hLb_c1 hLc_all hgw1 hLb_all
         · have hb_m1:b0=gv - 1:=by clear * - hb1 hbc_eq hc0_gv hgap2 hgw1 hb0_bd;omega
           have hrep:=_j (fun x hx => (hLb_er_eq x hx).trans hc0_gv);refine hB_rep_gm1 hgw1 hLc_all ⟨(LbM.erase b0).card,?_⟩
           rw [← hrep];conv_lhs => rw [← cons_erase hb0_in]
           exact congrArg (· ::ₘ LbM.erase b0) hb_m1
     ·
       have hc0_m1:c0=gv - 1:=by clear * - hc0_ge_m1 hc0_gv hc0_bd;omega
       have hgw0:gw=gv:=by
         clear * - hc0_m1 hgap2 hbc_eq hL_fail' hU_fail' hsL_lo hsU_lo hsum_s hgvw hgw_le hb0_bd hc0_bd hgv4;omega
       have hb0_gv:b0=gv:=by clear * - hc0_m1 hbc_eq hgap2 hgw0 hb0_bd;omega
       have hLb_c1:LbM.card=1:=by
         by_contra hne
         have h2:2≤ LbM.card:=by have:=card_pos.mpr (_s hb0_in);clear * - this hne;omega
         have hne_er:LbM.erase b0≠ 0:=by
           intro h0;have:=congrArg Multiset.card (cons_erase hb0_in).symm;rw [h0,card_cons,card_zero] at this;clear * - this h2;omega
         rcases exists_mem_of_ne_zero hne_er with ⟨x1,hx1_er⟩;have h1:=hb0_min x1 (mem_of_mem_erase hx1_er);have h2:=hLb_er_eq x1 hx1_er;clear * - h1 h2 hb0_gv hc0_m1 hgv4;omega
       have hLb_all : ∀ x ∈ LbM,x=gv:=fun x hx => by
         have h1:=hb0_min x hx;have h2:=(hB_bd x (by rw [hBp_eq];exact mem_add.mpr (Or.inr hx))).2
         clear * - h1 h2 hb0_gv hgw0;omega
       have hLc_all : ∀ y ∈ LcM,y=gv - 1:=fun y hy => by
         have h1:=hc0_min y hy
         have h2:=hBcov_le hgw0 y (by rw [hCp_eq];exact mem_add.mpr (Or.inr hy))
         clear * - h1 h2 hc0_m1;omega
       exact hB_c1_eq hLb_c1 hLc_all hgw0 hLb_all
   ·
     have hc0_eq_v:c0=c0_v:=by
       by_contra hne
       exact hcovC b0 (by rw [hBp_eq];exact mem_add.mpr (Or.inr hb0_in))
         c0 ((mem_erase_of_ne hne).mpr (by rw [hCp_eq];exact mem_add.mpr (Or.inr hc0_in))) hnd_bc
     have hLc_er_eq : ∀ y ∈ LcM.erase c0,y=b0:=fun y hy => by
       have h1:=hc0_min y (mem_of_mem_erase hy)
       have h2:=(hC_bd y (by rw [hCp_eq];exact mem_add.mpr (Or.inr (mem_of_mem_erase hy)))).2
       by_contra hne
       have hnd_by:NoDivIn (Bp+Cp) b0 y:=_K hM3 (Ne.symm hne) (by
         clear * - hc0_ge_m1 h1 h2 hgap2 hgvw hgw_le hb0_bd hc0_bd hgv4;omega)
       have hy_Cp:y ∈ Cp.erase c0_v:=by
         rw [← hc0_eq_v,hCp_eq,erase_add_right_pos (p1C+p2C) hc0_in];exact mem_add.mpr (Or.inr hy)
       exact hcovC b0 (by rw [hBp_eq];exact mem_add.mpr (Or.inr hb0_in)) y hy_Cp hnd_by
     by_cases hc0_gv:c0=gv
     · have hLc_all : ∀ y ∈ LcM,y=gv:=fun y hy => by
         have h1:=hc0_min y hy;have h2:=(hC_bd y (by rw [hCp_eq];exact mem_add.mpr (Or.inr hy))).2
         clear * - h1 h2 hc0_gv;omega
       have hLc_c1:LcM.card=1:=by
         by_contra hne
         have h2:2≤ LcM.card:=by have:=card_pos.mpr (_s hc0_in);clear * - this hne;omega
         have hne_er:LcM.erase c0≠ 0:=by
           intro h0;have:=congrArg Multiset.card (cons_erase hc0_in).symm;rw [h0,card_cons,card_zero] at this;clear * - this h2;omega
         rcases exists_mem_of_ne_zero hne_er with ⟨y1,hy1_er⟩;have h1:=hLc_all y1 (mem_of_mem_erase hy1_er);have h2:=hLc_er_eq y1 hy1_er;clear * - h1 h2 hc0_gv hbc_eq;omega
       exact hC_c1_gv hLc_c1 hLc_all ⟨b0,hb0_in,c0,hc0_in,hnd_bc⟩
     ·
       have hc0_m1:c0=gv - 1:=by clear * - hc0_ge_m1 hc0_gv hc0_bd;omega
       have hgw0:gw=gv:=by
         clear * - hc0_m1 hgap2 hbc_eq hL_fail' hU_fail' hsL_lo hsU_lo hsum_s hgvw hgw_le hb0_bd hc0_bd hgv4;omega
       have hb0_gv:b0=gv:=by clear * - hc0_m1 hbc_eq hgap2 hgw0 hb0_bd;omega
       have hLb_all : ∀ x ∈ LbM,x=gv:=fun x hx => by
         have h1:=hb0_min x hx;have h2:=(hB_bd x (by rw [hBp_eq];exact mem_add.mpr (Or.inr hx))).2
         clear * - h1 h2 hb0_gv hgw0;omega
       have hrep:=_j (fun y hy => (hLc_er_eq y hy).trans hb0_gv);refine hC_rep_gv hgw0 hLb_all ⟨(LcM.erase c0).card,?_⟩ ⟨b0,hb0_in,c0,hc0_in,hnd_bc⟩
       rw [← hrep];conv_lhs => rw [← cons_erase hc0_in]
       exact congrArg (· ::ₘ LcM.erase c0) hc0_m1

private lemma _aU {a b c : ℕ} (h:a::ₘb::ₘ0=a::ₘc::ₘ0):b=c:=by
 have h1:=congrArg (fun s => s.erase a) h;simp only [erase_cons_head] at h1
 have hm:b ∈ c::ₘ0:=by rw [← h1];exact mem_cons_self _ _
 exact mem_singleton.mp hm

private lemma _bH {M:Multiset ℕ} {x : ℕ} (hx:x ∈ M) :
   x≤ _d (M.sort (· ≤ ·)) 1:=by
 set L:=M.sort (· ≤ ·)
 have hpos:0 < L.length:=by rw [length_sort];exact card_pos.mpr (_s hx)
 have hLs:L.Pairwise (· ≤ ·):=pairwise_sort M (· ≤ ·)
 have hxL:x ∈ L:=(mem_sort (· ≤ ·)).mpr hx
 rcases List.mem_iff_getElem.mp hxL with ⟨i,hi,rfl⟩
 have hle:L[i]'hi≤ L[L.length - 1]'(by omega) :=
   _y hLs (by omega) (by omega)
 have hmx:_d L 1=L[L.length - 1]'(by omega):=by
   unfold _d
   rw [List.drop_eq_getElem_cons (show L.length - 1 < L.length by omega)]
   have hdrop:L.drop (L.length - 1+1)=[]:=List.drop_eq_nil_iff.mpr (by omega)
   rw [hdrop,List.sum_cons,List.sum_nil,add_zero]
 omega

private lemma _ce {d p q s gw gv d_div a1 b1 a2 b2 : ℕ}
   {B C Bp Cp p1B p1C p2B p2C LbM LcM:Multiset ℕ}
   (hgv4:4≤ gv) (hgvw:gv≤ gw) (hp4:4≤ p) (hpq:p≤ q) (hd_div3:3≤ d_div)
   (hB_eq:B=gw::ₘBp) (hC_eq:C=gv::ₘCp)
   (hBp_eq:Bp=p1B+p2B+LbM) (hCp_eq:Cp=p1C+p2C+LcM)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hpq_s:p+q+s=d)
   (hBC_pq:B.card+C.card=p+q) (_hBp3:3≤ Bp.card)
   (hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ gw) (hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ gv)
   (hnot_const : ¬ ((∃ b0,∀ x ∈ Bp,x=b0)∧(∃ c0,∀ y ∈ Cp,y=c0)))
   (hp1_card:p1B.card+p1C.card=2) (hp2_card:p2B.card+p2C.card=2)
   (hp1_le:a1::ₘb1::ₘ0≤ p1B+p1C) (hnd1:NoDivIn (Bp+Cp) a1 b1)
   (hp2_le:a2::ₘb2::ₘ0≤ p2B+p2C) (hnd2:NoDivIn (Bp+Cp) a2 b2)
   (hp1_sm : ∃ t ∈ p1B+p1C,t≤ gv - 2)
   (hdiv_C:(∀ y ∈ Cp,d_div ∣ y) ∨
     (∃ c0 ∈ Cp,(∀ y ∈ Cp.erase c0,d_div ∣ y)∧(∀ x ∈ Bp,∀ y ∈ Cp.erase c0,¬ NoDivIn (Bp+Cp) x y) ∧
       (c0 ∈ p1C∨2≤ p1B.card)))
   (hL_hi:(p1C.sum+_f (LcM.sort (· ≤ ·)) (p - 3 - min (p - 3) LbM.card) : ℤ) -
     (p1B.sum+_d (LbM.sort (· ≤ ·)) (min (p - 3) LbM.card) : ℤ)≤ (gw : ℤ) - 2)
   (hU_lo : -((gv : ℤ) - 2)≤ (p1C.sum+_d (LcM.sort (· ≤ ·)) (p - 3 - (p - 3 - min (p - 3) LcM.card)) : ℤ) -
     (p1B.sum+_f (LbM.sort (· ≤ ·)) (p - 3 - min (p - 3) LcM.card) : ℤ))
   (hrigid_S1 : ∀ k (hk1:p - 3 - min (p - 3) LcM.card≤ k) (hk2:k < min (p - 3) LbM.card),gw≤ gv+1 →
     (gw : ℤ) - 1≤ (p1C.sum+_f (LcM.sort (· ≤ ·)) (p - 3 - k) : ℤ) -
       (p1B.sum+_d (LbM.sort (· ≤ ·)) k : ℤ) →
     (p1C.sum+_d (LcM.sort (· ≤ ·)) (p - 3 - (k+1)) : ℤ) -
       (p1B.sum+_f (LbM.sort (· ≤ ·)) (k+1) : ℤ)≤ -((gv : ℤ) - 1) →
     ¬ (((LcM.sort (· ≤ ·))[0]'(by rw [length_sort];have:=lt_of_lt_of_le hk2 (Nat.min_le_left _ _);clear * - this hk1;omega) : ℤ) ≤
       (gw : ℤ)+((p1C.sum+_f (LcM.sort (· ≤ ·)) (p - 3 - k) : ℤ) - (p1B.sum+_d (LbM.sort (· ≤ ·)) k : ℤ) - (gw : ℤ)) - 1 ∧
       ((LbM.sort (· ≤ ·))[0]'(by rw [length_sort];have:=lt_of_lt_of_le hk2 (Nat.min_le_right _ _);clear * - this;omega) : ℤ) ≠
       (gv : ℤ)+((p1C.sum+_f (LcM.sort (· ≤ ·)) (p - 3 - k) : ℤ) - (p1B.sum+_d (LbM.sort (· ≤ ·)) k : ℤ) - (gw : ℤ))) →
     ¬ (((LcM.sort (· ≤ ·))[0]'(by rw [length_sort];have:=lt_of_lt_of_le hk2 (Nat.min_le_left _ _);clear * - this hk1;omega) : ℤ) ≤
       (gw : ℤ)+(-((p1C.sum+_d (LcM.sort (· ≤ ·)) (p - 3 - (k+1)) : ℤ) - (p1B.sum+_f (LbM.sort (· ≤ ·)) (k+1) : ℤ)) - (gv : ℤ)) - 1 ∧
       ((LbM.sort (· ≤ ·))[0]'(by rw [length_sort];have:=lt_of_lt_of_le hk2 (Nat.min_le_right _ _);clear * - this;omega) : ℤ) ≠
       (gv : ℤ)+(-((p1C.sum+_d (LcM.sort (· ≤ ·)) (p - 3 - (k+1)) : ℤ) - (p1B.sum+_f (LbM.sort (· ≤ ·)) (k+1) : ℤ)) - (gv : ℤ))) →
     _p d p q s B C) :
   _p d p q s B C:=by
 have hB_ge3 : ∀ x ∈ Bp,3≤ x:=fun x hx => (hB_bd x hx).1;have hC_ge3 : ∀ y ∈ Cp,3≤ y:=fun y hy => (hC_bd y hy).1
 have hLb_bd : ∀ x ∈ LbM,3≤ x∧x≤ gw:=fun x hx => hB_bd x (by rw [hBp_eq];exact mem_add.mpr (Or.inr hx))
 have hLc_bd : ∀ y ∈ LcM,3≤ y∧y≤ gv:=fun y hy => hC_bd y (by rw [hCp_eq];exact mem_add.mpr (Or.inr hy))
 have hcard_tot:LbM.card+LcM.card+6=p+q:=by
   have hb:=congrArg Multiset.card (show B=gw::ₘ(p1B+p2B+LbM) by rw [hB_eq,hBp_eq])
   have hc:=congrArg Multiset.card (show C=gv::ₘ(p1C+p2C+LcM) by rw [hC_eq,hCp_eq])
   simp only [card_cons,card_add] at hb hc;clear * - hb hc hBC_pq hp1_card hp2_card;omega
 set k_lo:=p - 3 - min (p - 3) LcM.card;set k_hi:=min (p - 3) LbM.card
 have hk_lohi:k_lo≤ k_hi:=by dsimp [k_lo,k_hi];clear * - hcard_tot hp4 hpq;omega
 rcases _c0 hk_lohi
   (fun k => (p1C.sum+_f (LcM.sort (· ≤ ·)) (p - 3 - k) : ℤ) -
     (p1B.sum+_d (LbM.sort (· ≤ ·)) k : ℤ)≤ (gw : ℤ) - 2)
   (fun k => -((gv : ℤ) - 2)≤ (p1C.sum+_d (LcM.sort (· ≤ ·)) (p - 3 - k) : ℤ) -
     (p1B.sum+_f (LbM.sort (· ≤ ·)) k : ℤ)) hL_hi hU_lo with
   ⟨k,hk1,hk2,hLk,hUk⟩ | ⟨k,hk1,hk2,hL_gt,hU_lt⟩
 ·
   refine _by (by clear * - hgv4;omega) hgvw hp4 hpq (Or.inl rfl)
     hB_eq hC_eq hBp_eq hCp_eq hB_sum hC_sum hpq_s hBC_pq hB_ge3 hC_ge3 hLb_bd hLc_bd
     hp1_card hp2_card hp1_le hnd1 hp2_le hnd2
     (le_trans hk2 (Nat.min_le_right _ _)) (by dsimp [k_lo] at hk1;clear * - hk1;omega)
     (le_trans hk2 (Nat.min_le_left _ _)) hLk hUk ?_ ?_
   ·
     intro B1f B2f C1f C2f hLb_sp hLc_sp hB1c hC1c hgv_lt hdiff;set B1:=p1B+B1f;set B2:=p2B+B2f;set C1:=p1C+C1f;set C2:=p2C+C2f
     have hBp_sp:Bp=B1+B2:=by rw [hBp_eq,hLb_sp];dsimp [B1,B2];abel
     have hCp_sp:Cp=C1+C2:=by rw [hCp_eq,hLc_sp];dsimp [C1,C2];abel
     have hcards:B1.card+C1.card+1=p∧B2.card+C2.card+1=q:=by
       have h1:B1.card+C1.card+1=p:=by
         simp only [B1,C1,card_add,hB1c,hC1c];have hkf:k≤ p - 3:=le_trans hk2 (Nat.min_le_left _ _);clear * - hp1_card hkf hp4;omega
       have htot:B1.card+C1.card+1+(B2.card+C2.card+1)=p+q:=by
         have hb:=congrArg Multiset.card (show B=gw::ₘ(B1+B2) by rw [hB_eq,hBp_sp])
         have hc:=congrArg Multiset.card (show C=gv::ₘ(C1+C2) by rw [hC_eq,hCp_sp])
         simp only [card_cons,card_add] at hb hc;clear * - hb hc hBC_pq;omega
       exact ⟨h1,by clear * - h1 htot;omega⟩
     have hp1_in:a1::ₘb1::ₘ0≤ B1+C1:=le_trans hp1_le (by
       dsimp [B1,C1];rw [show p1B+B1f+(p1C+C1f)=(p1B+p1C)+(B1f+C1f) by abel];exact le_add_right _ _)
     have hp2_in:a2::ₘb2::ₘ0≤ B2+C2:=le_trans hp2_le (by
       dsimp [B2,C2];rw [show p2B+B2f+(p2C+C2f)=(p2B+p2C)+(B2f+C2f) by abel];exact le_add_right _ _)
     have hdiv_C2:(∀ y ∈ C2,d_div ∣ y) ∨
         (∃ c0 ∈ C2,(∀ y ∈ C2.erase c0,d_div ∣ y)∧(∀ y ∈ C1,d_div ∣ y) ∧
           (∀ x ∈ B2,∀ y ∈ C2.erase c0,¬ NoDivIn (Bp+Cp) x y)∧2≤ B1.card):=by
       rcases hdiv_C with hall | ⟨c0,hc0_Cp,her_div,hcov_C,hc0_or⟩
       · exact Or.inl (fun y hy => hall y (by rw [hCp_sp];exact mem_add.mpr (Or.inr hy)))
       · by_cases hc0_C2:c0 ∈ C2
         · rcases hc0_or with hc0_p1 | hp1B2
           ·
             left;intro y hy
             have hC1_c0:c0 ∈ C1:=by dsimp [C1];exact mem_add.mpr (Or.inl hc0_p1)
             have hy_er:y ∈ Cp.erase c0:=by
               rw [hCp_sp,erase_add_left_pos C2 hC1_c0];exact mem_add.mpr (Or.inr hy)
             exact her_div y hy_er
           · right;refine ⟨c0,hc0_C2,fun y hy => ?_,fun y hy => ?_,fun x hx y hy => ?_,?_⟩
             · exact her_div y (by rw [hCp_sp,erase_add_right_pos C1 hc0_C2];exact mem_add.mpr (Or.inr hy))
             · exact her_div y (by rw [hCp_sp,erase_add_right_pos C1 hc0_C2];exact mem_add.mpr (Or.inl hy))
             · exact hcov_C x (by rw [hBp_sp];exact mem_add.mpr (Or.inr hx))
                 y (by rw [hCp_sp,erase_add_right_pos C1 hc0_C2];exact mem_add.mpr (Or.inr hy))
             · dsimp [B1];rw [card_add];clear * - hp1B2;omega
         · left;intro y hy;have hy_ne:y≠ c0:=fun h => hc0_C2 (h ▸ hy)
           exact her_div y ((mem_erase_of_ne hy_ne).mpr (by rw [hCp_sp];exact mem_add.mpr (Or.inr hy)))
     exact _bT hgv4 hgv_lt hpq hd_div3 hB_eq hC_eq hBp_sp hCp_sp hB_sum hC_sum
       hpq_s hcards hB_bd hC_bd hp1_in hnd1 hp2_in hnd2 hdiff hdiv_C2
   ·
     intro B1f B2f C1f C2f hLb_sp hLc_sp hB1c hC1c hbal;set B1:=p1B+B1f;set B2:=p2B+B2f;set C1:=p1C+C1f;set C2:=p2C+C2f
     have hBp_sp:Bp=B1+B2:=by rw [hBp_eq,hLb_sp];dsimp [B1,B2];abel
     have hCp_sp:Cp=C1+C2:=by rw [hCp_eq,hLc_sp];dsimp [C1,C2];abel
     have hcards:(B1.card+C1.card+1=p∧B2.card+C2.card+1=q) ∨
         (B1.card+C1.card+1=q∧B2.card+C2.card+1=p):=by
       have h1:B1.card+C1.card+1=p:=by
         simp only [B1,C1,card_add,hB1c,hC1c];have hkf:k≤ p - 3:=le_trans hk2 (Nat.min_le_left _ _);clear * - hp1_card hkf hp4;omega
       have htot:B1.card+C1.card+1+(B2.card+C2.card+1)=p+q:=by
         have hb:=congrArg Multiset.card (show B=gw::ₘ(B1+B2) by rw [hB_eq,hBp_sp])
         have hc:=congrArg Multiset.card (show C=gv::ₘ(C1+C2) by rw [hC_eq,hCp_sp])
         simp only [card_cons,card_add] at hb hc;clear * - hb hc hBC_pq;omega
       exact Or.inl ⟨h1,by clear * - h1 htot;omega⟩
     have hp1_in:a1::ₘb1::ₘ0≤ B1+C1:=le_trans hp1_le (by
       dsimp [B1,C1];rw [show p1B+B1f+(p1C+C1f)=(p1B+p1C)+(B1f+C1f) by abel];exact le_add_right _ _)
     have hp2_in:a2::ₘb2::ₘ0≤ B2+C2:=le_trans hp2_le (by
       dsimp [B2,C2];rw [show p2B+B2f+(p2C+C2f)=(p2B+p2C)+(B2f+C2f) by abel];exact le_add_right _ _)
     rcases lt_or_eq_of_le hgvw with hgv_lt | hgv_eq
     · rcases hp1_sm with ⟨t,ht_p1,ht_le⟩
       have ht_T1:t ∈ B1+C1:=mem_of_le (by
         dsimp [B1,C1];rw [show p1B+B1f+(p1C+C1f)=(p1B+p1C)+(B1f+C1f) by abel];exact le_add_right _ _) ht_p1
       exact _bW (by clear * - hgv4;omega) hgv_lt hB_eq hC_eq hBp_sp hCp_sp hB_sum hC_sum
         hpq_s hcards hB_ge3 hC_ge3
         (fun x hx => (hB_bd x (by rw [hBp_sp];exact mem_add.mpr (Or.inl hx))).2)
         (fun y hy => (hC_bd y (by rw [hCp_sp];exact mem_add.mpr (Or.inl hy))).2)
         hp1_in hnd1 hp2_in hnd2 hbal (Or.inl ⟨t,ht_T1,ht_le⟩)
     · subst hgv_eq
       exact _bV hgv4 hB_eq hC_eq hBp_sp hCp_sp hB_sum hC_sum hpq_s hcards
         hB_bd hC_bd hp1_in hnd1 hp2_in hnd2 hbal hnot_const
 ·
   have hL_ge:(gw : ℤ) - 1≤ (p1C.sum+_f (LcM.sort (· ≤ ·)) (p - 3 - k) : ℤ) -
       (p1B.sum+_d (LbM.sort (· ≤ ·)) k : ℤ):=by clear * - hL_gt;omega
   have hU_le:(p1C.sum+_d (LcM.sort (· ≤ ·)) (p - 3 - (k+1)) : ℤ) -
       (p1B.sum+_f (LbM.sort (· ≤ ·)) (k+1) : ℤ)≤ -((gv : ℤ) - 1):=by clear * - hU_lt;omega
   exact _cd hgv4 hgvw hp4 hpq (Or.inl rfl) hB_eq hC_eq hBp_eq hCp_eq hB_sum hC_sum hpq_s
     hBC_pq hB_bd hC_bd hp1_card hp2_card hp1_le hnd1 hp2_le hnd2 hk1 hk2 hL_ge hU_le
     (fun hgw_le hLf hUf => hrigid_S1 k hk1 hk2 hgw_le hL_ge hU_le hLf hUf)

private lemma proof_H2_H1 :
   sub_H2_H1:=by
 intro d p q s w v y_min e1 e2 u2 v2 c0_cov B C p2B p2C LbM LcM
   hgv4 hgvw hp4 hpq hpq_s hB_sum hC_sum hC_gcd hB4 hC4 hBC_pq hB3 hC3 hwB hwmax hvC hvmax
   hc0_Cp hcovC hym_T hym_min hBp_eq_in hCp_eq_in hp2_eq hnd_e hnd_uv he1_ym he2_ym hsum_e he1_min he2_min
 set gw:=w;set gv:=v;set Bp:=B.erase gw;set Cp:=C.erase gv;set T_cov:=Cp.erase c0_cov;have hT_eq:T_cov=Cp.erase c0_cov:=rfl;have hB_eq:B=gw::ₘBp:=(cons_erase hwB).symm;have hC_eq:C=gv::ₘCp:=(cons_erase hvC).symm
 have hBp3:3≤ Bp.card:=by
   have:=congrArg Multiset.card hB_eq;rw [card_cons] at this;clear * - this hB4;omega
 have hCp3:3≤ Cp.card:=by
   have:=congrArg Multiset.card hC_eq;rw [card_cons] at this;clear * - this hC4;omega
 have hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ gw:=fun x hx => ⟨hB3 x (mem_of_mem_erase hx),hwmax x (mem_of_mem_erase hx)⟩;have hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ gv:=fun y hy => ⟨hC3 y (mem_of_mem_erase hy),hvmax y (mem_of_mem_erase hy)⟩
 have hM3 : ∀ x ∈ Bp+Cp,3≤ x:=fun x hx => by rcases mem_add.mp hx with h | h;exact (hB_bd x h).1;exact (hC_bd x h).1
 have hym_bd:3≤ y_min∧y_min≤ gv:=hC_bd y_min (mem_of_mem_erase hym_T);let p1B:Multiset ℕ := e1::ₘe2::ₘ0;let p1C:Multiset ℕ := 0;have hp1C_0:p1C.card=0:=rfl;have hp1_eq:p1B+p1C=e1::ₘe2::ₘ0:=add_zero _
 have hp1_card:p1B.card+p1C.card=2:=by dsimp [p1B,p1C];simp
 have hp2_card:p2B.card+p2C.card=2:=by rw [← card_add,hp2_eq];simp
 have hBp1:Bp=p1B+(p2B+LbM):=by rw [hBp_eq_in,add_assoc]
 have hBp_eq:Bp=p1B+p2B+LbM:=hBp_eq_in;have hCp_eq:Cp=p1C+p2C+LcM:=hCp_eq_in
 have he1_3:3≤ e1:=(hB_bd e1 (by rw [hBp_eq_in];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inl (mem_cons_self _ _)))))).1
 have he2_3:3≤ e2:=(hB_bd e2 (by rw [hBp_eq_in];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_self _ _))))))).1
 have h4_le:e1::ₘe2::ₘu2::ₘv2::ₘ0≤ Bp+Cp:=by
   rw [hBp_eq_in,hCp_eq_in,zero_add]
   have h1:(e1::ₘe2::ₘ0)+(p2B+p2C)+(LbM+LcM)=(e1::ₘe2::ₘ0)+p2B+LbM+(p2C+LcM):=by abel
   rw [← h1,hp2_eq]
   rw [show e1::ₘe2::ₘu2::ₘv2::ₘ0=(e1::ₘe2::ₘ0)+(u2::ₘv2::ₘ0) by simp only [← singleton_add];abel];exact le_add_right _ _
 have hu2_ne_v2:u2≠ v2:=fun h => hnd_uv u2 (mem_of_le h4_le (mem_cons_of_mem (mem_cons_of_mem (mem_cons_self _ _)))) ⟨dvd_refl _,h ▸ dvd_refl _⟩
 have hnot_const : ¬ ((∃ b0,∀ x ∈ Bp,x=b0)∧(∃ c0,∀ y ∈ Cp,y=c0)):=by
   rintro ⟨⟨b0,hb0⟩,_⟩
   have h1:e1 ∈ Bp:=by rw [hBp_eq_in];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inl (mem_cons_self _ _))))
   have h2:e2 ∈ Bp:=by rw [hBp_eq_in];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_self _ _)))))
   have heq:e1=e2:=by rw [hb0 e1 h1,hb0 e2 h2]
   exact hnd_e e1 (mem_add.mpr (Or.inl h1)) ⟨dvd_refl _,heq ▸ dvd_refl _⟩
 change _p d p q s B C;have hp1C0:p1C=0:=card_eq_zero.mp hp1C_0
 have hp1B_eq:p1B=e1::ₘe2::ₘ0:=rfl
 have he1_Bp:e1 ∈ Bp:=by rw [hBp1,hp1B_eq];exact mem_add.mpr (Or.inl (mem_cons_self _ _))
 have he1_div_T : ∀ y ∈ Cp.erase c0_cov,e1 ∣ y:=fun y hy => by
   by_contra hnd;exact hcovC e1 he1_Bp y hy (nodiv_of_min_elem he1_min hnd)

 have hrun_IB1 : ∀ (p2B' p2C' LbM' LcM':Multiset ℕ) (a2' b2' : ℕ),
     Bp=(e1::ₘe2::ₘ0)+p2B'+LbM'→ Cp=0+p2C'+LcM' →
     p2B'.card+p2C'.card=2→ a2'::ₘb2'::ₘ0≤ p2B'+p2C'→ NoDivIn (Bp+Cp) a2' b2' →
     (0+_f (LcM'.sort (· ≤ ·)) (p - 3 - min (p - 3) LbM'.card) : ℤ) -
       ((e1::ₘe2::ₘ0:Multiset ℕ).sum+_d (LbM'.sort (· ≤ ·)) (min (p - 3) LbM'.card) : ℤ)≤ (gw : ℤ) - 2 →
     _p d p q s B C:=by
   intro p2B' p2C' LbM' LcM' a2' b2' hBp' hCp' hp2c' hp2le' hnd2' hL_hi'
   have hcard_tot':LbM'.card+LcM'.card+6=p+q:=by
     have hb:=congrArg Multiset.card (show B=gw::ₘ((e1::ₘe2::ₘ0)+p2B'+LbM') by rw [hB_eq,hBp'])
     have hc:=congrArg Multiset.card (show C=gv::ₘ(0+p2C'+LcM') by rw [hC_eq,hCp'])
     simp only [card_cons,card_add,card_zero] at hb hc;clear * - hb hc hBC_pq hp2c';omega
   have hp2C2_c0:p2C'.card=2→ c0_cov ∈ p2C'∧LcM'≤ Cp.erase c0_cov:=fun h2 => by
     have hp2B'0:p2B'=0:=card_eq_zero.mp (by clear * - h2 hp2c';omega)
     rw [hp2B'0,zero_add] at hp2le'
     have hsub:a2'::ₘb2'::ₘ0≤ Cp:=by rw [hCp',zero_add];exact le_trans hp2le' (le_add_right _ _)
     have hc0_in:c0_cov ∈ p2C':=by
       by_contra hnot
       have ha_er:a2' ∈ Cp.erase c0_cov:=(mem_erase_of_ne (fun h => hnot (by rw [← h];exact mem_of_le hp2le' (mem_cons_self _ _)))).mpr
         (mem_of_le hsub (mem_cons_self _ _))
       have hb_er:b2' ∈ Cp.erase c0_cov:=(mem_erase_of_ne (fun h => hnot (by rw [← h];exact mem_of_le hp2le' (mem_cons_of_mem (mem_cons_self _ _))))).mpr
         (mem_of_le hsub (mem_cons_of_mem (mem_cons_self _ _)))
       exact hnd2' e1 (mem_add.mpr (Or.inl he1_Bp)) ⟨he1_div_T a2' ha_er,he1_div_T b2' hb_er⟩
     refine ⟨hc0_in,?_⟩;rw [hCp',zero_add,erase_add_left_pos LcM' hc0_in];exact le_add_left _ _

   have hU_lo' : -((gv : ℤ) - 2)≤ (0+_d (LcM'.sort (· ≤ ·)) (p - 3 - (p - 3 - min (p - 3) LcM'.card)) : ℤ) -
       ((e1::ₘe2::ₘ0:Multiset ℕ).sum+_f (LbM'.sort (· ≤ ·)) (p - 3 - min (p - 3) LcM'.card) : ℤ):=by
     have hp1s:(e1::ₘe2::ₘ0:Multiset ℕ).sum=e1+e2:=by simp

     have hex_T : ∃ y ∈ LcM',y_min≤ y:=by
       by_cases h2:p2C'.card=2
       · have hpos:0 < LcM'.card:=by
           have hc:=congrArg Multiset.card hCp';rw [card_add,card_add,card_zero,zero_add] at hc;clear * - hc hCp3 h2;omega
         rcases exists_mem_of_ne_zero (card_pos.mp hpos) with ⟨y,hy⟩;exact ⟨y,hy,hym_min y (hT_eq.symm ▸ mem_of_le (hp2C2_c0 h2).2 hy)⟩
       · have hp2C_le1:p2C'.card≤ 1:=by clear * - h2 hp2c';omega
         have hLc_c2:2≤ LcM'.card:=by
           have hc:=congrArg Multiset.card hCp';rw [card_add,card_add,card_zero,zero_add] at hc;clear * - hc hCp3 hp2C_le1;omega
         by_cases hc0_in:c0_cov ∈ LcM'
         · have hne_er:LcM'.erase c0_cov≠ 0:=by
             intro h0;have:=congrArg Multiset.card (cons_erase hc0_in).symm;rw [h0,card_cons,card_zero] at this;clear * - this hLc_c2;omega
           rcases exists_mem_of_ne_zero hne_er with ⟨y,hy⟩;refine ⟨y,mem_of_mem_erase hy,hym_min y (hT_eq.symm ▸ ?_)⟩;rw [hCp',zero_add,erase_add_right_pos p2C' hc0_in];exact mem_add.mpr (Or.inr hy)
         · rcases exists_mem_of_ne_zero (card_pos.mp (by omega:0 < LcM'.card)) with ⟨y,hy⟩
           have hne:y≠ c0_cov:=fun h => hc0_in (h ▸ hy)
           exact ⟨y,hy,hym_min y (hT_eq.symm ▸ (mem_erase_of_ne hne).mpr (by rw [hCp',zero_add];exact mem_add.mpr (Or.inr hy)))⟩
     by_cases hLc_ge:p - 3≤ LcM'.card
     · rw [Nat.min_eq_left hLc_ge,Nat.sub_self,Nat.sub_zero,hp1s];simp only [_f,List.take_zero,List.sum_nil,zero_add];rcases hex_T with ⟨y0,hy0_Lc,hy0_ge⟩
       have hmx_ge:y0≤ _d (LcM'.sort (· ≤ ·)) (p - 3) :=
         le_trans (_bH hy0_Lc) (_bn _ (by clear * - hp4;omega))
       clear * - hmx_ge hy0_ge hsum_e hgv4;omega
     · have hLc_lt:LcM'.card < p - 3:=by omega
       rw [Nat.min_eq_right (le_of_lt hLc_lt),show p - 3 - (p - 3 - LcM'.card)=LcM'.card by clear * - hLc_lt;omega]
       have hBs':gw+(e1::ₘe2::ₘ0:Multiset ℕ).sum+p2B'.sum+LbM'.sum=d:=by
         have:=congrArg Multiset.sum (show B=gw::ₘ((e1::ₘe2::ₘ0)+p2B'+LbM') by rw [hB_eq,hBp'])
         rw [hB_sum,sum_cons,sum_add,sum_add] at this;clear * - this;omega
       have hCs':gv+(0:Multiset ℕ).sum+p2C'.sum+LcM'.sum=d:=by
         have:=congrArg Multiset.sum (show C=gv::ₘ(0+p2C'+LcM') by rw [hC_eq,hCp'])
         rw [hC_sum,sum_cons,sum_add,sum_add] at this;clear * - this;omega
       have havg:=_bQ hp4 hpq hBs' hCs' hcard_tot' hLc_lt;simp only [sum_zero] at havg;rcases hex_T with ⟨y0,hy0_Lc,hy0_ge⟩;have hLc_sum:y_min≤ LcM'.sum:=le_trans hy0_ge (single_le_sum (fun _ _ => Nat.zero_le _) y0 hy0_Lc);rw [hp1s] at havg ⊢
       by_cases h2:p2C'.card=2
       · have hp2B'0:p2B'=0:=card_eq_zero.mp (by clear * - h2 hp2c';omega)
         rw [hp2B'0,zero_add] at hp2le'
         have hp2C'_eq:p2C'=a2'::ₘb2'::ₘ0 :=
           (Multiset.eq_of_le_of_card_le hp2le' (by rw [h2];simp)).symm
         have ha2_le:a2'≤ gv:=(hC_bd a2' (by rw [hCp',hp2C'_eq,zero_add];exact mem_add.mpr (Or.inl (mem_cons_self _ _)))).2
         have hb2_le:b2'≤ gv:=(hC_bd b2' (by rw [hCp',hp2C'_eq,zero_add];exact mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_self _ _))))).2
         have hab_ne:a2'≠ b2':=fun h => hnd2' a2' (mem_add.mpr (Or.inr (by rw [hCp',hp2C'_eq,zero_add];exact mem_add.mpr (Or.inl (mem_cons_self _ _))))) ⟨dvd_refl _,h ▸ dvd_refl _⟩
         have hp2C'_sum:p2C'.sum≤ 2 * gv - 1:=by rw [hp2C'_eq];simp only [sum_cons,sum_zero,add_zero];clear * - ha2_le hb2_le hab_ne;omega
         clear * - havg hLc_sum hp2C'_sum hsum_e hgvw hgv4;omega
       · have hp2C'_le1:p2C'.card≤ 1:=by clear * - h2 hp2c';omega
         have hp2C'_sum:p2C'.sum≤ gv:=by
           rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp2C'_le1 with h0 | h1
           · rw [card_eq_zero.mp h0,sum_zero];exact Nat.zero_le _
           · rcases card_eq_one.mp h1 with ⟨c2,hc2⟩
             rw [hc2,sum_singleton];exact (hC_bd c2 (by rw [hCp',hc2,zero_add];exact mem_add.mpr (Or.inl (Multiset.mem_singleton_self c2)))).2
         have hp2B'_sum:3≤ p2B'.sum:=by
           have h1:1≤ p2B'.card:=by clear * - hp2c' hp2C'_le1;omega
           rcases exists_mem_of_ne_zero (card_pos.mp h1) with ⟨b2,hb2⟩
           exact le_trans (hB_bd b2 (by rw [hBp'];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr hb2))))).1
             (single_le_sum (fun _ _ => Nat.zero_le _) b2 hb2)
         clear * - havg hLc_sum hp2C'_sum hp2B'_sum hsum_e hgvw hgv4;omega
   refine _ce hgv4 hgvw hp4 hpq he1_3 hB_eq hC_eq hBp' hCp' hB_sum hC_sum hpq_s hBC_pq hBp3
     hB_bd hC_bd hnot_const (by simp) hp2c' (by simp) hnd_e hp2le' hnd2'
     ⟨e1,mem_add.mpr (Or.inl (mem_cons_self _ _)),by clear * - hsum_e he2_3 hym_bd;omega⟩
     (Or.inr ⟨c0_cov,hc0_Cp,he1_div_T,hcovC,Or.inr (by simp)⟩)
     (by simpa using hL_hi') (by simpa using hU_lo') ?_
   intro k hk1 hk2 hgw_le hL_ge hU_le hLf hUf
   refine _bN hgv4 hgvw hgw_le hp4 hpq (Or.inl rfl) hB_eq hC_eq hBp' hCp'
     hB_sum hC_sum hpq_s hBC_pq hBp3 hB_bd hC_bd (by simp) hp2c' (by simp) hnd_e hp2le' hnd2'
     hk1 hk2 hL_ge hU_le hLf hUf ?_ ?_
   · right
     have hLc1_no:LcM'.card=1→ ∀ x ∈ LbM',∀ y ∈ LcM',¬ NoDivIn (Bp+Cp) x y:=fun h1 x hx y hy => by
       have hp2C2:p2C'.card=2:=by
         have hc:=congrArg Multiset.card hCp';rw [card_add,card_add,card_zero,zero_add,h1] at hc;clear * - hc hCp3 hp2c';omega
       exact hcovC x (by rw [hBp'];exact mem_add.mpr (Or.inr hx)) y (mem_of_le (hp2C2_c0 hp2C2).2 hy)
     refine ⟨c0_cov,hc0_Cp,hcovC,
       fun h1 _ ⟨x,hx,y,hy,hnd⟩ => hLc1_no h1 x hx y hy hnd,?_,?_,
       fun _ h1 _ ⟨x,hx,y,hy,hnd⟩ => hLc1_no h1 x hx y hy hnd⟩
     ·
       intro hgw0 hLb_all ⟨m,hLc_rep⟩ ⟨x,hx,y,hy,hnd⟩
       have hm1:1≤ m:=by
         by_contra h0;have hm0:m=0:=by omega
         rw [hm0,Multiset.replicate_zero] at hLc_rep
         exact hLc1_no (by rw [hLc_rep,card_cons,card_zero]) x hx y hy hnd
       have hr_ge1:1≤ p - 3 - k:=by have:=lt_of_lt_of_le hk2 (Nat.min_le_left _ _);clear * - this;omega
       have hr_le:p - 3 - k≤ m+1:=by
         have h1:p - 3 - k≤ LcM'.card:=by clear * - hk1;omega
         rwa [hLc_rep,card_cons,card_replicate] at h1
       have hk_lt_Lb:k < LbM'.card:=lt_of_lt_of_le hk2 (Nat.min_le_right _ _)
       have hmxB:_d (LbM'.sort (· ≤ ·)) k=k * gv :=
         _M (fun z hz => hLb_all z (by rw [← sort_eq LbM' (· ≤ ·)];exact mem_coe.mpr hz))
           (by rw [length_sort];clear * - hk_lt_Lb;omega)
       have hmsB:_f (LbM'.sort (· ≤ ·)) (k+1)=(k+1) * gv :=
         _N (fun z hz => hLb_all z (by rw [← sort_eq LbM' (· ≤ ·)];exact mem_coe.mpr hz))
           (by rw [length_sort];clear * - hk_lt_Lb;omega)
       have hmsC_le:_f (LcM'.sort (· ≤ ·)) (p - 3 - k)≤ (p - 3 - k) * gv:=by
         have hlen:((LcM'.sort (· ≤ ·)).take (p - 3 - k)).length=p - 3 - k :=
           List.length_take_of_le (by rw [length_sort,hLc_rep,card_cons,card_replicate];exact hr_le)
         have hsum:=Multiset.sum_le_card_nsmul (s:=(((LcM'.sort (· ≤ ·)).take (p - 3 - k):List ℕ):Multiset ℕ)) (n:=gv)
           (fun z hz => (hC_bd z (by rw [hCp',zero_add];exact mem_add.mpr (Or.inr ((mem_sort (· ≤ ·)).mp (List.mem_of_mem_take (mem_coe.mp hz)))))).2)
         rw [show (((LcM'.sort (· ≤ ·)).take (p - 3 - k):List ℕ):Multiset ℕ).card=p - 3 - k from hlen,smul_eq_mul,sum_coe] at hsum
         exact hsum
       have hmxC_ge:(p - 3 - (k+1)) * gv≤ _d (LcM'.sort (· ≤ ·)) (p - 3 - (k+1)):=by
         have hr1_le_m:p - 3 - (k+1)≤ m:=by clear * - hr_le hr_ge1;omega
         have hLc_s_eq:LcM'.sort (· ≤ ·)=(gv - 1) :: List.replicate m gv:=by
           have h1:((gv - 1) :: List.replicate m gv:List ℕ).Pairwise (· ≤ ·):=by
             rw [List.pairwise_cons];refine ⟨fun z hz => by rw [List.mem_replicate.mp hz |>.2];omega,?_⟩
             rw [List.pairwise_replicate];exact Or.inr le_rfl
           have h2:(((gv - 1) :: List.replicate m gv:List ℕ):Multiset ℕ)=LcM':=by
             rw [hLc_rep,_aH,Multiset.coe_replicate]
           exact List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h1 h2)
             (pairwise_sort LcM' (· ≤ ·)) h1 (Multiset.coe_eq_coe.mp (by rw [sort_eq,h2]))
         unfold _d;rw [hLc_s_eq,List.length_cons,List.length_replicate]
         have hdrop:(List.drop (m+1 - (p - 3 - (k+1))) ((gv - 1) :: List.replicate m gv)) =
             List.replicate (p - 3 - (k+1)) gv:=by
           have hpos:1≤ m+1 - (p - 3 - (k+1)):=by clear * - hr1_le_m;omega
           rw [show m+1 - (p - 3 - (k+1))=(m - (p - 3 - (k+1)))+1 by clear * - hr1_le_m;omega,
             List.drop_succ_cons,List.drop_replicate]
           rw [show m - (m - (p - 3 - (k+1)))=p - 3 - (k+1) by clear * - hr1_le_m;omega]
         rw [hdrop,List.sum_replicate,smul_eq_mul]
       simp only [sum_zero,sum_cons,add_zero] at hL_ge hU_le;rw [hmxB] at hL_ge;rw [hmsB] at hU_le
       have hr_gt_k:k+2≤ p - 3 - k:=by
         by_contra hlt;have hle:p - 3 - k≤ k+1:=by omega
         have hmul:(p - 3 - k) * gv≤ (k+1) * gv:=Nat.mul_le_mul_right gv hle
         have h1:(k+1) * gv=k * gv+gv:=by ring
         clear * - hL_ge hmsC_le hmul h1 hgw0 he1_3 he2_3;omega
       have hmul2:(k+1) * gv≤ (p - 3 - (k+1)) * gv:=Nat.mul_le_mul_right gv (by clear * - hr_gt_k;omega)
       clear * - hU_le hmxC_ge hmul2 hsum_e hym_bd;omega
     ·
       intro hgw0 hLb_all ⟨m,hm1,hLc_rep⟩ _
       have hr_ge1:1≤ p - 3 - k:=by have:=lt_of_lt_of_le hk2 (Nat.min_le_left _ _);clear * - this;omega
       have hr_le:p - 3 - k≤ m+1:=by
         have h1:p - 3 - k≤ LcM'.card:=by clear * - hk1;omega
         rwa [hLc_rep,card_cons,card_replicate] at h1
       have hk_lt_Lb:k < LbM'.card:=lt_of_lt_of_le hk2 (Nat.min_le_right _ _)
       have hmxB:_d (LbM'.sort (· ≤ ·)) k=k * (gv - 1) :=
         _M (fun z hz => hLb_all z (by rw [← sort_eq LbM' (· ≤ ·)];exact mem_coe.mpr hz))
           (by rw [length_sort];clear * - hk_lt_Lb;omega)
       have hmsB:_f (LbM'.sort (· ≤ ·)) (k+1)=(k+1) * (gv - 1) :=
         _N (fun z hz => hLb_all z (by rw [← sort_eq LbM' (· ≤ ·)];exact mem_coe.mpr hz))
           (by rw [length_sort];clear * - hk_lt_Lb;omega)
       have hmsC_le:_f (LcM'.sort (· ≤ ·)) (p - 3 - k)≤ (p - 3 - k) * (gv - 1)+1:=by
         have htot:LcM'.sum=(m+1) * (gv - 1)+1:=by
           rw [hLc_rep,sum_cons,sum_replicate,smul_eq_mul,add_mul,one_mul];clear * - hgv4;omega
         have hLc_ge : ∀ z ∈ LcM',gv - 1≤ z:=fun z hz => by
           rw [hLc_rep] at hz;rcases mem_cons.mp hz with rfl | hz;omega;rw [(mem_replicate.mp hz).2]
         have hrem:(LcM'.card - (p - 3 - k)) * (gv - 1)≤ _d (LcM'.sort (· ≤ ·)) (LcM'.card - (p - 3 - k)):=by
           have hlen:((LcM'.sort (· ≤ ·)).drop (p - 3 - k)).length=LcM'.card - (p - 3 - k):=by rw [List.length_drop,length_sort]
           have hsum:=Multiset.card_nsmul_le_sum (s:=(((LcM'.sort (· ≤ ·)).drop (p - 3 - k):List ℕ):Multiset ℕ)) (a:=gv - 1)
             (fun z hz => hLc_ge z ((mem_sort (· ≤ ·)).mp (List.mem_of_mem_drop (mem_coe.mp hz))))
           have hde:(LcM'.sort (· ≤ ·)).length - (LcM'.card - (p - 3 - k))=p - 3 - k:=by
             rw [length_sort];rw [hLc_rep,card_cons,card_replicate] at *;clear * - hr_le;omega
           rw [show (((LcM'.sort (· ≤ ·)).drop (p - 3 - k):List ℕ):Multiset ℕ).card=LcM'.card - (p - 3 - k) from hlen,smul_eq_mul,sum_coe] at hsum
           unfold _d;rw [hde];exact hsum
         have hsp:=_aq (M:=LcM') (a:=p - 3 - k) (by rw [hLc_rep,card_cons,card_replicate];exact hr_le)
         have hmul:(p - 3 - k) * (gv - 1)+(LcM'.card - (p - 3 - k)) * (gv - 1)=(m+1) * (gv - 1):=by
           rw [← add_mul,Nat.add_sub_of_le (by rw [hLc_rep,card_cons,card_replicate];exact hr_le),hLc_rep,card_cons,card_replicate]
         clear * - hsp htot hrem hmul;omega
       have hmxC_ge:(p - 3 - (k+1)) * (gv - 1)+1≤ _d (LcM'.sort (· ≤ ·)) (p - 3 - (k+1)):=by
         have hLc_s_eq:LcM'.sort (· ≤ ·)=List.replicate m (gv - 1) ++ [gv]:=by
           have h1:(List.replicate m (gv - 1) ++ [gv]:List ℕ).Pairwise (· ≤ ·):=by
             rw [List.pairwise_append];refine ⟨by rw [List.pairwise_replicate];exact Or.inr le_rfl,
               List.pairwise_singleton _ _,fun a ha b hb => ?_⟩
             rw [(List.mem_replicate.mp ha).2,List.mem_singleton.mp hb];omega
           have h2:((List.replicate m (gv - 1) ++ [gv]:List ℕ):Multiset ℕ)=LcM':=by
             rw [hLc_rep,← Multiset.coe_add,Multiset.coe_replicate,Multiset.coe_singleton,add_comm,singleton_add]
           exact List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h1 h2)
             (pairwise_sort LcM' (· ≤ ·)) h1 (Multiset.coe_eq_coe.mp (by rw [sort_eq,h2]))
         have hr_gt_k:k+2≤ p - 3 - k:=by
           simp only [sum_zero,sum_cons,add_zero] at hL_ge;rw [hmxB] at hL_ge
           by_contra hlt;have hle:p - 3 - k≤ k+1:=by omega
           have hmul:(p - 3 - k) * (gv - 1)≤ (k+1) * (gv - 1):=Nat.mul_le_mul_right (gv - 1) hle
           have h1:(k+1) * (gv - 1)=k * (gv - 1)+(gv - 1):=by ring
           clear * - hL_ge hmsC_le hmul h1 hgw0 he1_3 he2_3 hgv4;omega
         have hr1_ge1:1≤ p - 3 - (k+1):=by clear * - hr_gt_k;omega
         have hr1_le:p - 3 - (k+1)≤ m+1:=by clear * - hr_le;omega
         unfold _d;rw [hLc_s_eq,List.length_append,List.length_replicate,List.length_singleton]
         have hd_le_m:m+1 - (p - 3 - (k+1))≤ m:=by clear * - hr1_ge1;omega
         rw [List.drop_append_of_le_length (by rw [List.length_replicate];exact hd_le_m),
           List.drop_replicate,List.sum_append,List.sum_replicate,List.sum_singleton,smul_eq_mul]
         have h1:(m - (m+1 - (p - 3 - (k+1))))+1=p - 3 - (k+1):=by clear * - hr1_ge1 hr1_le;omega
         have h2:(m - (m+1 - (p - 3 - (k+1)))) * (gv - 1)+(gv - 1)=(p - 3 - (k+1)) * (gv - 1):=by
           conv_rhs => rw [← h1,add_mul,one_mul]
         clear * - h2 hgv4;omega
       simp only [sum_zero,sum_cons,add_zero] at hL_ge hU_le;rw [hmxB] at hL_ge;rw [hmsB] at hU_le
       have hr_gt_k:k+2≤ p - 3 - k:=by
         by_contra hlt;have hle:p - 3 - k≤ k+1:=by omega
         have hmul:(p - 3 - k) * (gv - 1)≤ (k+1) * (gv - 1):=Nat.mul_le_mul_right (gv - 1) hle
         have h1:(k+1) * (gv - 1)=k * (gv - 1)+(gv - 1):=by ring
         clear * - hL_ge hmsC_le hmul h1 hgw0 he1_3 he2_3 hgv4;omega
       have hmul2:(k+1) * (gv - 1)≤ (p - 3 - (k+1)) * (gv - 1):=Nat.mul_le_mul_right (gv - 1) (by clear * - hr_gt_k;omega)
       clear * - hU_le hmxC_ge hmul2 hsum_e hym_bd hgv4;omega
   · left;intro m0 hm0 hLb_all hLc_all
     have hm0_ge:gv - 1≤ m0:=by rcases hm0 with h | h <;> (clear * - h;omega)
     refine ⟨?_,fun hgw1 hm0_gv hL_eq => ?_⟩
     · simp only [sum_zero,sum_cons,add_zero,Nat.cast_zero,zero_sub,dvd_neg];intro hd
       have hdN:m0 ∣ (e1+e2):=Int.ofNat_dvd.mp (by exact_mod_cast hd)
       have hle:=Nat.le_of_dvd (by clear * - he1_3 he2_3;omega) hdN
       clear * - hle hsum_e hym_bd hm0_ge;omega
     ·
       exfalso
       have hr_le:p - 3 - k≤ LcM'.card:=by clear * - hk1;omega
       have hk_lt_Lb:k < LbM'.card:=lt_of_lt_of_le hk2 (Nat.min_le_right _ _)
       have hms:_f (LcM'.sort (· ≤ ·)) (p - 3 - k)=(p - 3 - k) * gv :=
         _N (fun y hy => (hLc_all y (by rw [← sort_eq LcM' (· ≤ ·)];exact mem_coe.mpr hy)).trans hm0_gv)
           (by rw [length_sort];exact hr_le)
       have hmx:_d (LbM'.sort (· ≤ ·)) k=k * gv :=
         _M (fun x hx => (hLb_all x (by rw [← sort_eq LbM' (· ≤ ·)];exact mem_coe.mpr hx)).trans hm0_gv)
           (by rw [length_sort];clear * - hk_lt_Lb;omega)
       simp only [sum_zero,sum_cons,add_zero] at hL_eq;rw [hms,hmx] at hL_eq
       have hd:(gv : ℤ) ∣ ((e1+e2 : ℕ)+1 : ℤ):=by
         refine ⟨((p - 3 - k : ℕ) : ℤ) - (k : ℤ) - 1,?_⟩;push_cast at hL_eq ⊢;linarith
       have hdN:gv ∣ (e1+e2+1):=Int.ofNat_dvd.mp (by exact_mod_cast hd)
       have hle:=Nat.le_of_dvd (by clear * - he1_3 he2_3;omega) hdN
       clear * - hle hsum_e hym_bd;omega

 by_cases hL_ok:(0+_f (LcM.sort (· ≤ ·)) (p - 3 - min (p - 3) LbM.card) : ℤ) -
     ((e1::ₘe2::ₘ0:Multiset ℕ).sum+_d (LbM.sort (· ≤ ·)) (min (p - 3) LbM.card) : ℤ)≤ (gw : ℤ) - 2
 · exact hrun_IB1 p2B p2C LbM LcM u2 v2 (by rw [← hp1B_eq];exact hBp_eq) (by rw [← hp1C0];exact hCp_eq)
     hp2_card (by rw [hp2_eq]) hnd_uv hL_ok
 · have hcard_tot:LbM.card+LcM.card+6=p+q:=by
     have hb:=congrArg Multiset.card (show B=gw::ₘ(p1B+p2B+LbM) by rw [hB_eq,hBp_eq])
     have hc:=congrArg Multiset.card (show C=gv::ₘ(p1C+p2C+LcM) by rw [hC_eq,hCp_eq])
     simp only [card_cons,card_add] at hb hc;clear * - hb hc hBC_pq hp1_card hp2_card;omega
   have hLb_lt:LbM.card < p - 3:=by
     by_contra hge;rw [Nat.min_eq_left (by omega),Nat.sub_self] at hL_ok
     simp only [_f,List.take_zero,List.sum_nil] at hL_ok
     exact hL_ok (by clear * - hgv4 hgvw;omega)
   have hBs:gw+(e1::ₘe2::ₘ0:Multiset ℕ).sum+p2B.sum+LbM.sum=d:=by
     have:=congrArg Multiset.sum (show B=gw::ₘ((e1::ₘe2::ₘ0)+p2B+LbM) by rw [hB_eq,hBp_eq,hp1B_eq])
     rw [hB_sum,sum_cons,sum_add,sum_add] at this;clear * - this;omega
   have hCs:gv+(0:Multiset ℕ).sum+p2C.sum+LcM.sum=d:=by
     have:=congrArg Multiset.sum (show C=gv::ₘ(0+p2C+LcM) by rw [hC_eq,hCp_eq,hp1C0])
     rw [hC_sum,sum_cons,sum_add,sum_add] at this;clear * - this;omega
   have havgL:=_az hp4 hpq hBs hCs hcard_tot hLb_lt;rw [Nat.min_eq_right (le_of_lt hLb_lt)] at hL_ok;simp only [sum_zero,sum_cons,add_zero] at havgL hL_ok
   have hp2B2:p2B.card=2:=by
     by_contra hne
     have hp2B_le1:p2B.card≤ 1:=by clear * - hne hp2_card;omega
     have hp2C_ge1:1≤ p2C.card:=by clear * - hp2B_le1 hp2_card;omega
     have hp2B_sum:p2B.sum≤ gw:=by
       rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp2B_le1 with h0 | h1
       · rw [card_eq_zero.mp h0,sum_zero];exact Nat.zero_le _
       · rcases card_eq_one.mp h1 with ⟨b2,hb2⟩;rw [hb2,sum_singleton]
         exact (hB_bd b2 (by rw [hBp_eq,hb2];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (Multiset.mem_singleton_self b2)))))).2
     have hp2C_sum:3≤ p2C.sum:=by
       rcases exists_mem_of_ne_zero (card_pos.mp hp2C_ge1) with ⟨c2,hc2⟩
       exact le_trans (hC_bd c2 (by rw [hCp_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr hc2))))).1
         (single_le_sum (fun _ _ => Nat.zero_le _) c2 hc2)
     clear * - havgL hL_ok hp2B_sum hp2C_sum he1_3 he2_3 hgv4;omega
   have hp2C0:p2C=0:=card_eq_zero.mp (by clear * - hp2B2 hp2_card;omega)
   have hp2B_eq:p2B=u2::ₘv2::ₘ0:=by rw [hp2C0,add_zero] at hp2_eq;exact hp2_eq
   have hLcM_eq_Cp:LcM=Cp:=by rw [hCp_eq,hp1C0,hp2C0,zero_add,zero_add]
   have hu2_bd:3≤ u2∧u2≤ gw:=hB_bd u2 (by rw [hBp_eq,hp2B_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_cons_self _ _)))))
   have hv2_bd:3≤ v2∧v2≤ gw:=hB_bd v2 (by rw [hBp_eq,hp2B_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_cons_of_mem (mem_cons_self _ _))))))
   have hgw_ge2:gv+2≤ gw:=by
     rw [hp2B_eq,hp2C0] at havgL;simp only [sum_cons,sum_zero,add_zero] at havgL;clear * - havgL hL_ok hu2_bd hv2_bd hu2_ne_v2 he1_3 he2_3;omega
   have hcase3_IB1 : ∀ (x1 x2 uu vv : ℕ),
       x1::ₘx2::ₘ0=e1::ₘe2::ₘ0→ uu::ₘvv::ₘ0=u2::ₘv2::ₘ0 →
       NoDivIn (Bp+Cp) x1 uu→ NoDivIn (Bp+Cp) x2 vv→ _p d p q s B C:=by
     intro x1 x2 uu vv hx_eq huv_eq hnd1' hnd2'
     have hx1_ge3:3≤ x1:=by
       have:x1 ∈ e1::ₘe2::ₘ0:=by rw [← hx_eq];exact mem_cons_self _ _
       rcases mem_cons.mp this with rfl | h2;exact he1_3;rw [mem_singleton.mp h2];exact he2_3
     have hx2_ge3:3≤ x2:=by
       have:x2 ∈ e1::ₘe2::ₘ0:=by rw [← hx_eq];exact mem_cons_of_mem (mem_cons_self _ _)
       rcases mem_cons.mp this with rfl | h2;exact he1_3;rw [mem_singleton.mp h2];exact he2_3
     have hx_sum:x1+x2=e1+e2:=by have:=congrArg Multiset.sum hx_eq;simpa using this
     have huu_bd:3≤ uu∧uu≤ gw:=by
       have:uu ∈ u2::ₘv2::ₘ0:=by rw [← huv_eq];exact mem_cons_self _ _
       rcases mem_cons.mp this with rfl | h2;exact hu2_bd;rw [mem_singleton.mp h2];exact hv2_bd
     have hvv_bd:3≤ vv∧vv≤ gw:=by
       have:vv ∈ u2::ₘv2::ₘ0:=by rw [← huv_eq];exact mem_cons_of_mem (mem_cons_self _ _)
       rcases mem_cons.mp this with rfl | h2;exact hu2_bd;rw [mem_singleton.mp h2];exact hv2_bd
     have hBp':Bp=(x1::ₘuu::ₘ0)+(x2::ₘvv::ₘ0)+LbM:=by
       rw [hBp_eq,hp1B_eq,hp2B_eq,← hx_eq,← huv_eq];simp only [← singleton_add];abel
     have hCp':Cp=0+0+LcM:=by rw [hCp_eq,hp1C0,hp2C0]
     have hBs':gw+(x1::ₘuu::ₘ0:Multiset ℕ).sum+(x2::ₘvv::ₘ0:Multiset ℕ).sum+LbM.sum=d:=by
       have:=congrArg Multiset.sum (show B=gw::ₘ((x1::ₘuu::ₘ0)+(x2::ₘvv::ₘ0)+LbM) by rw [hB_eq,hBp'])
       rw [hB_sum,sum_cons,sum_add,sum_add] at this;clear * - this;omega
     have hL_hi':((0:Multiset ℕ).sum+_f (LcM.sort (· ≤ ·)) (p - 3 - min (p - 3) LbM.card) : ℤ) -
         ((x1::ₘuu::ₘ0:Multiset ℕ).sum+_d (LbM.sort (· ≤ ·)) (min (p - 3) LbM.card) : ℤ)≤ (gw : ℤ) - 2:=by
       rw [Nat.min_eq_right (le_of_lt hLb_lt)]
       have havg':=_az hp4 hpq hBs' (by rw [hp2C0] at hCs;exact hCs) hcard_tot hLb_lt
       simp only [sum_zero,sum_cons,add_zero] at havg' ⊢;clear * - havg' hx1_ge3 hx2_ge3 hx_sum hsum_e hym_bd huu_bd hvv_bd;omega
     have hU_lo' : -((gv : ℤ) - 2)≤ ((0:Multiset ℕ).sum+_d (LcM.sort (· ≤ ·)) (p - 3 - (p - 3 - min (p - 3) LcM.card)) : ℤ) -
         ((x1::ₘuu::ₘ0:Multiset ℕ).sum+_f (LbM.sort (· ≤ ·)) (p - 3 - min (p - 3) LcM.card) : ℤ):=by
       set k_lo:=p - 3 - min (p - 3) LcM.card
       have hk_lo_le:k_lo≤ LbM.card:=by dsimp [k_lo];clear * - hcard_tot hp4 hpq;omega
       have hmsB_le:_f (LbM.sort (· ≤ ·)) k_lo≤ _d (LbM.sort (· ≤ ·)) LbM.card :=
         le_trans (_cj _ hk_lo_le) (_ab (pairwise_sort LbM (· ≤ ·)) (by rw [length_sort]))
       have hr_le:p - 3 - LbM.card≤ p - 3 - k_lo:=by clear * - hk_lo_le;omega
       have hmxC_ge:_f (LcM.sort (· ≤ ·)) (p - 3 - LbM.card)≤ _d (LcM.sort (· ≤ ·)) (p - 3 - k_lo) :=
         le_trans (_ab (pairwise_sort LcM (· ≤ ·)) (by rw [length_sort];clear * - hcard_tot hp4 hpq;omega))
           (_bn _ hr_le)
       simp only [sum_zero,sum_cons,add_zero];clear * - hL_ok hmsB_le hmxC_ge hx_sum hx2_ge3 huu_bd hgv4;omega
     exact _ce hgv4 hgvw hp4 hpq he1_3 hB_eq hC_eq hBp' hCp' hB_sum hC_sum hpq_s hBC_pq hBp3
       hB_bd hC_bd hnot_const (by simp) (by simp) (by simp) hnd1' (by simp) hnd2'
       ⟨x1,mem_add.mpr (Or.inl (mem_cons_self _ _)),by clear * - hx_sum hx2_ge3 hsum_e hym_bd;omega⟩
       (Or.inr ⟨c0_cov,hc0_Cp,he1_div_T,hcovC,Or.inr (by simp)⟩)
       hL_hi' hU_lo' (fun _ _ _ hgw_le _ _ _ _ => by exfalso;clear * - hgw_le hgw_ge2;omega)
   by_cases hc3a:NoDivIn (Bp+Cp) e1 u2∧NoDivIn (Bp+Cp) e2 v2
   · exact hcase3_IB1 e1 e2 u2 v2 rfl rfl hc3a.1 hc3a.2
   · by_cases hc3b:NoDivIn (Bp+Cp) e1 v2∧NoDivIn (Bp+Cp) e2 u2
     · exact hcase3_IB1 e1 e2 v2 u2 rfl (cons_swap _ _ _) hc3b.1 hc3b.2
     · have hex_uv : ∃ uu vv,uu::ₘvv::ₘ0=u2::ₘv2::ₘ0∧e1 ∣ vv∧e2 ∣ vv ∧ ¬ e1 ∣ uu ∧ ¬ e2 ∣ uu:=by
         have h1_not_both : ¬ (e1 ∣ u2∧e1 ∣ v2):=fun ⟨h1,h2⟩ => hnd_uv e1 (mem_of_le h4_le (mem_cons_self _ _)) ⟨h1,h2⟩;have h2_not_both : ¬ (e2 ∣ u2∧e2 ∣ v2):=fun ⟨h1,h2⟩ => hnd_uv e2 (mem_of_le h4_le (mem_cons_of_mem (mem_cons_self _ _))) ⟨h1,h2⟩
         by_cases h1u:e1 ∣ u2
         · have h1nv : ¬ e1 ∣ v2:=fun h => h1_not_both ⟨h1u,h⟩
           have h2u:e2 ∣ u2:=by by_contra h2nu;exact hc3b ⟨nodiv_of_min_elem he1_min h1nv,nodiv_of_min_elem he2_min h2nu⟩
           exact ⟨v2,u2,cons_swap _ _ _,h1u,h2u,h1nv,fun h => h2_not_both ⟨h2u,h⟩⟩
         · have h2v:e2 ∣ v2:=by by_contra h2nv;exact hc3a ⟨nodiv_of_min_elem he1_min h1u,nodiv_of_min_elem he2_min h2nv⟩
           have h2nu : ¬ e2 ∣ u2:=fun h => h2_not_both ⟨h,h2v⟩
           have h1v:e1 ∣ v2:=by by_contra h1nv;exact hc3b ⟨nodiv_of_min_elem he1_min h1nv,nodiv_of_min_elem he2_min h2nu⟩
           exact ⟨u2,v2,rfl,h1v,h2v,h1u,h2nu⟩
       rcases hex_uv with ⟨uu,vv,huv_eq,he1_vv,he2_vv,he1_nuu,he2_nuu⟩
       have huu_Bp:uu ∈ Bp:=by
         rw [hBp_eq,hp2B_eq,← huv_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_cons_self _ _))))
       have hvv_bd:3≤ vv∧vv≤ gw:=by
         have:vv ∈ u2::ₘv2::ₘ0:=by rw [← huv_eq];exact mem_cons_of_mem (mem_cons_self _ _)
         rcases mem_cons.mp this with rfl | h2;exact hu2_bd;rw [mem_singleton.mp h2];exact hv2_bd
       have hnd_uuvv:NoDivIn (Bp+Cp) uu vv:=fun g hg ⟨h1,h2⟩ => by
         have h12:(uu=u2∧vv=v2)∨(uu=v2∧vv=u2):=by
           have hm:uu ∈ u2::ₘv2::ₘ0:=by rw [← huv_eq];exact mem_cons_self _ _
           rcases mem_cons.mp hm with rfl | h'
           · left;exact ⟨rfl,_aU huv_eq⟩
           · right;have h':=mem_singleton.mp h';subst h';exact ⟨rfl,_aU (huv_eq.trans (cons_swap _ _ _))⟩
         rcases h12 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩;exact hnd_uv g hg ⟨h1,h2⟩;exact hnd_uv g hg ⟨h2,h1⟩
       have hnot_uy : ¬ NoDivIn (Bp+Cp) uu y_min:=hcovC uu huu_Bp y_min (hT_eq ▸ hym_T)
       have hex_g : ∃ g ∈ Bp+Cp,g ∣ uu∧g ∣ y_min:=by
         by_contra h;push Not at h;exact hnot_uy (fun g hg ⟨h1,h2⟩ => h g hg h1 h2)
       rcases hex_g with ⟨g,hg_M,hg_uu,hg_ym⟩;rcases _bw hM3 hg_M with ⟨g0,hg0_M,hg0_g,hg0_min⟩;have hg0_uu:g0 ∣ uu:=dvd_trans hg0_g hg_uu;have hg0_ym:g0 ∣ y_min:=dvd_trans hg0_g hg_ym;have hg0_3:3≤ g0:=hM3 g0 hg0_M;have hg0_ne_e1:g0≠ e1:=fun h => he1_nuu (h ▸ hg0_uu);have hg0_ne_e2:g0≠ e2:=fun h => he2_nuu (h ▸ hg0_uu);have hg0_nvv : ¬ g0 ∣ vv:=fun h => hnd_uuvv g0 hg0_M ⟨hg0_uu,h⟩;have hg0_ne_vv:g0≠ vv:=fun h => hg0_nvv (h ▸ dvd_refl _);have hnd_g0_vv:NoDivIn (Bp+Cp) g0 vv:=nodiv_of_min_elem hg0_min hg0_nvv
       have hsum_g0:g0+e1+2≤ y_min:=div_pair_sum_add_two_le hg0_3 he1_3 (by clear * - hym_bd;omega)
         hg0_ym he1_ym (fun h => hg0_ne_e1 (he1_min g0 hg0_M h)) (fun h => he1_nuu (dvd_trans h hg0_uu))
       have hg0_ne_uu:g0≠ uu:=fun h => by
         subst h;rw [hp2B_eq,← huv_eq,hp2C0] at havgL;simp only [sum_cons,sum_zero,add_zero] at havgL;clear * - havgL hL_ok hsum_g0 hym_bd hvv_bd he1_3 he2_3;omega
       rcases mem_add.mp hg0_M with hg0_Bp | hg0_Cp
       ·
         have hg0_Lb:g0 ∈ LbM:=by
           rw [hBp_eq,hp1B_eq,hp2B_eq,← huv_eq] at hg0_Bp;rcases mem_add.mp hg0_Bp with h12 | hLb
           · rcases mem_add.mp h12 with h1 | h2
             · rcases mem_cons.mp h1 with rfl | h1';exact absurd rfl hg0_ne_e1;exact absurd (mem_singleton.mp h1') hg0_ne_e2
             · rcases mem_cons.mp h2 with rfl | h2';exact absurd rfl hg0_ne_uu;exact absurd (mem_singleton.mp h2') hg0_ne_vv
           · exact hLb
         have hBp':Bp=(e1::ₘe2::ₘ0)+(g0::ₘvv::ₘ0)+(uu::ₘLbM.erase g0):=by
           conv_lhs => rw [hBp_eq,hp1B_eq,hp2B_eq,← huv_eq,← cons_erase hg0_Lb]
           simp only [← singleton_add];abel
         have hCp':Cp=0+0+LcM:=by rw [hCp_eq,hp1C0,hp2C0]
         have hLb'_card:(uu::ₘLbM.erase g0).card=LbM.card:=by
           rw [card_cons,card_erase_of_mem hg0_Lb,Nat.pred_eq_sub_one];have:=card_pos.mpr (_s hg0_Lb);omega
         refine hrun_IB1 (g0::ₘvv::ₘ0) 0 (uu::ₘLbM.erase g0) LcM g0 vv hBp' hCp' (by simp) (by simp) hnd_g0_vv ?_
         have hlt':(uu::ₘLbM.erase g0).card < p - 3:=by rw [hLb'_card];exact hLb_lt
         rw [Nat.min_eq_right (le_of_lt hlt')]
         have hBs':gw+(e1::ₘe2::ₘ0:Multiset ℕ).sum+(g0::ₘvv::ₘ0:Multiset ℕ).sum+(uu::ₘLbM.erase g0).sum=d:=by
           have:=congrArg Multiset.sum (show B=gw::ₘ((e1::ₘe2::ₘ0)+(g0::ₘvv::ₘ0)+(uu::ₘLbM.erase g0)) by rw [hB_eq,hBp'])
           rw [hB_sum,sum_cons,sum_add,sum_add] at this;clear * - this;omega
         have havg':=_az hp4 hpq hBs' (by rw [hp2C0] at hCs;exact hCs) (by rw [hLb'_card];exact hcard_tot) hlt'
         simp only [sum_zero,sum_cons,add_zero] at havg' ⊢;clear * - havg' hsum_g0 hym_bd hvv_bd he1_3 he2_3;omega
       ·
         have hBp':Bp=(e1::ₘe2::ₘ0)+(vv::ₘ0)+(uu::ₘLbM):=by
           rw [hBp_eq,hp1B_eq,hp2B_eq,← huv_eq];simp only [← singleton_add];abel
         have hCp':Cp=0+(g0::ₘ0)+Cp.erase g0:=by
           rw [zero_add,cons_add,zero_add,cons_erase hg0_Cp]
         refine hrun_IB1 (vv::ₘ0) (g0::ₘ0) (uu::ₘLbM) (Cp.erase g0) vv g0 hBp' hCp'
           (by simp) (by simp) (fun g hg ⟨h1,h2⟩ => hnd_g0_vv g hg ⟨h2,h1⟩) ?_
         by_cases hge:p - 3≤ (uu::ₘLbM).card
         · rw [Nat.min_eq_left hge,Nat.sub_self];simp only [_f,List.take_zero,List.sum_nil];clear * - hgv4 hgvw;omega
         · have hlt':(uu::ₘLbM).card < p - 3:=by omega
           rw [Nat.min_eq_right (le_of_lt hlt')]
           have hBs':gw+(e1::ₘe2::ₘ0:Multiset ℕ).sum+(vv::ₘ0:Multiset ℕ).sum+(uu::ₘLbM).sum=d:=by
             have:=congrArg Multiset.sum (show B=gw::ₘ((e1::ₘe2::ₘ0)+(vv::ₘ0)+(uu::ₘLbM)) by rw [hB_eq,hBp'])
             rw [hB_sum,sum_cons,sum_add,sum_add] at this;clear * - this;omega
           have hCs':gv+(0:Multiset ℕ).sum+(g0::ₘ0:Multiset ℕ).sum+(Cp.erase g0).sum=d:=by
             have:=congrArg Multiset.sum (show C=gv::ₘ(0+(g0::ₘ0)+Cp.erase g0) by conv_lhs => rw [hC_eq,hCp'])
             rw [hC_sum,sum_cons,sum_add,sum_add] at this;clear * - this;omega
           have hct':(uu::ₘLbM).card+(Cp.erase g0).card+6=p+q:=by
             have hb:=congrArg Multiset.card (show B=gw::ₘ((e1::ₘe2::ₘ0)+(vv::ₘ0)+(uu::ₘLbM)) by rw [hB_eq,hBp'])
             have hc:=congrArg Multiset.card (show C=gv::ₘ(0+(g0::ₘ0)+Cp.erase g0) by conv_lhs => rw [hC_eq,hCp'])
             simp only [card_cons,card_add,card_zero] at hb hc ⊢;clear * - hb hc hBC_pq;omega
           have havg':=_az hp4 hpq hBs' hCs' hct' hlt';simp only [sum_zero,sum_cons,add_zero] at havg' ⊢;clear * - havg' hvv_bd he1_3 he2_3 hg0_3;omega

private lemma sl_H2_H2__bQ {L:List ℕ} (hpos:0 < L.length):_f L 1=L[0]'hpos:=by
 unfold _f
 rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hpos) with ⟨hd,tl,hL⟩;simp [hL]

private lemma proof_H2_H2 :
   sub_H2_H2:=by
 intro d p q s w v y_min eb u2 v2 c0_cov B C LbM
   hgv4 hgvw hp4 hpq hpq_s hB_sum hC_sum hC_gcd hB4 hC4 hBC_pq hB3 hC3 hwB hwmax hvC hvmax
   hc0_Cp hcovC hym_T hym_min hBp_eq_in hnd_bc hnd_uv heb_ym hc0_ym hsum_bc heb_min hc0_min
 set gw:=w;set gv:=v;set Bp:=B.erase gw;set Cp:=C.erase gv;let T_cov:=Cp.erase c0_cov;have hT_eq:T_cov=Cp.erase c0_cov:=rfl;have hB_eq:B=gw::ₘBp:=(cons_erase hwB).symm;have hC_eq:C=gv::ₘCp:=(cons_erase hvC).symm
 have hBp3:3≤ Bp.card:=by
   have:=congrArg Multiset.card hB_eq;rw [card_cons] at this;clear * - this hB4;omega
 have hCp3:3≤ Cp.card:=by
   have:=congrArg Multiset.card hC_eq;rw [card_cons] at this;clear * - this hC4;omega
 have hT2:2≤ T_cov.card:=by
   dsimp [T_cov];rw [card_erase_of_mem hc0_Cp,Nat.pred_eq_sub_one];clear * - hCp3;omega
 have hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ gw:=fun x hx => ⟨hB3 x (mem_of_mem_erase hx),hwmax x (mem_of_mem_erase hx)⟩;have hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ gv:=fun y hy => ⟨hC3 y (mem_of_mem_erase hy),hvmax y (mem_of_mem_erase hy)⟩
 have hM3 : ∀ x ∈ Bp+Cp,3≤ x:=fun x hx => by rcases mem_add.mp hx with h | h;exact (hB_bd x h).1;exact (hC_bd x h).1
 have hym_bd:3≤ y_min∧y_min≤ gv:=hC_bd y_min (mem_of_mem_erase hym_T);let LcM:=Cp.erase c0_cov;have hLcM_eq:LcM=Cp.erase c0_cov:=rfl;let p1B:Multiset ℕ := eb::ₘ0;let p1C:Multiset ℕ := c0_cov::ₘ0;let p2B:Multiset ℕ := u2::ₘv2::ₘ0;let p2C:Multiset ℕ := 0;have hp1B_eq:p1B=eb::ₘ0:=rfl;have hp1C_eq:p1C=c0_cov::ₘ0:=rfl;have hp2B_eq:p2B=u2::ₘv2::ₘ0:=rfl;have hp2C0:p2C=0:=rfl;have hBp_eq:Bp=p1B+p2B+LbM:=hBp_eq_in
 have hCp_eq:Cp=p1C+p2C+LcM:=by
   dsimp [p1C,p2C,LcM];simpa [cons_add] using (cons_erase hc0_Cp).symm
 have hp1_card:p1B.card+p1C.card=2:=by dsimp [p1B,p1C];simp
 have hp2_card:p2B.card+p2C.card=2:=by dsimp [p2B,p2C];simp
 have heb_Bp:eb ∈ Bp:=by rw [hBp_eq_in];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inl (mem_cons_self _ _))))
 have heb_3:3≤ eb:=(hB_bd eb heb_Bp).1;have hc0_3:3≤ c0_cov:=(hC_bd c0_cov hc0_Cp).1
 have heb_div_T : ∀ y ∈ Cp.erase c0_cov,eb ∣ y:=fun y hy => by
   by_contra hnd;exact hcovC eb heb_Bp y hy (nodiv_of_min_elem heb_min hnd)
 have hnot_const : ¬ ((∃ b0,∀ x ∈ Bp,x=b0)∧(∃ c0,∀ y ∈ Cp,y=c0)):=by
   rintro ⟨⟨b0,hb0⟩,_⟩
   have h1:u2 ∈ Bp:=by rw [hBp_eq_in];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_cons_self _ _))))
   have h2:v2 ∈ Bp:=by rw [hBp_eq_in];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_cons_of_mem (mem_cons_self _ _)))))
   have heq:u2=v2:=by rw [hb0 u2 h1,hb0 v2 h2]
   exact hnd_uv u2 (mem_add.mpr (Or.inl h1)) ⟨dvd_refl _,heq ▸ dvd_refl _⟩
 have hcard_tot:LbM.card+LcM.card+6=p+q:=by
   have hb:=congrArg Multiset.card (show B=gw::ₘ(p1B+p2B+LbM) by rw [hB_eq,hBp_eq])
   have hc:=congrArg Multiset.card (show C=gv::ₘ(p1C+p2C+LcM) by rw [hC_eq,hCp_eq])
   simp only [card_cons,card_add] at hb hc;clear * - hb hc hBC_pq hp1_card hp2_card;omega
 change _p d p q s B C

 have hrun_IB2 : ∀ (b1' a2' b2' : ℕ) (LbM':Multiset ℕ),
     Bp=(b1'::ₘ0)+(a2'::ₘb2'::ₘ0)+LbM' →
     NoDivIn (Bp+Cp) b1' c0_cov→ NoDivIn (Bp+Cp) a2' b2' →
     (c0_cov+_f (LcM.sort (· ≤ ·)) (p - 3 - min (p - 3) LbM'.card) : ℤ) -
       (b1'+_d (LbM'.sort (· ≤ ·)) (min (p - 3) LbM'.card) : ℤ)≤ (gw : ℤ) - 2 →
     -((gv : ℤ) - 2)≤ (c0_cov+_d (LcM.sort (· ≤ ·)) (p - 3 - (p - 3 - min (p - 3) LcM.card)) : ℤ) -
       (b1'+_f (LbM'.sort (· ≤ ·)) (p - 3 - min (p - 3) LcM.card) : ℤ) →
     _p d p q s B C:=by
   intro b1' a2' b2' LbM' hBp' hnd1' hnd2' hL_hi' hU_lo'
   have hb1'_bd:3≤ b1'∧b1'≤ gw:=hB_bd b1' (by rw [hBp'];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inl (mem_cons_self _ _)))))
   have hCp':Cp=(c0_cov::ₘ0)+0+LcM:=by rw [hCp_eq,hp1C_eq,hp2C0]
   refine _ce hgv4 hgvw hp4 hpq heb_3 hB_eq hC_eq hBp' hCp' hB_sum hC_sum hpq_s hBC_pq hBp3
     hB_bd hC_bd hnot_const (by simp) (by simp) (by simp) hnd1' (by simp) hnd2'
     ⟨c0_cov,mem_add.mpr (Or.inr (mem_cons_self _ _)),by clear * - hsum_bc heb_3 hym_bd;omega⟩
     (Or.inr ⟨c0_cov,hc0_Cp,heb_div_T,hcovC,Or.inl (mem_cons_self _ _)⟩)
     (by simpa using hL_hi') (by simpa using hU_lo') ?_
   intro k hk1 hk2 hgw_le hL_ge hU_le hLf hUf
   refine _bN hgv4 hgvw hgw_le hp4 hpq (Or.inl rfl) hB_eq hC_eq hBp' hCp'
     hB_sum hC_sum hpq_s hBC_pq hBp3 hB_bd hC_bd (by simp) (by simp) (by simp) hnd1' (by simp) hnd2'
     hk1 hk2 hL_ge hU_le hLf hUf ?_ ?_
   · right
     have hno_cross : ∀ x ∈ LbM',∀ y ∈ LcM,¬ NoDivIn (Bp+Cp) x y:=fun x hx y hy =>
       hcovC x (by rw [hBp'];exact mem_add.mpr (Or.inr hx)) y (hLcM_eq ▸ hy)
     exact ⟨c0_cov,hc0_Cp,hcovC,
       fun _ _ ⟨x,hx,y,hy,hnd⟩ => hno_cross x hx y hy hnd,
       fun _ _ _ ⟨x,hx,y,hy,hnd⟩ => hno_cross x hx y hy hnd,
       fun _ _ _ ⟨x,hx,y,hy,hnd⟩ => hno_cross x hx y hy hnd,
       fun _ _ _ ⟨x,hx,y,hy,hnd⟩ => hno_cross x hx y hy hnd⟩
   · left;intro m0 hm0 _ _
     have hm0_ge:gv - 1≤ m0:=by rcases hm0 with rfl | rfl <;> omega
     have hne_bc:b1'≠ c0_cov:=fun h => hnd1' c0_cov (mem_add.mpr (Or.inr hc0_Cp)) ⟨h ▸ dvd_refl _,dvd_refl _⟩;refine ⟨?_,fun _ _ _ => Or.inl rfl⟩;simp only [sum_cons,sum_zero,add_zero];intro hd
     have habs:Int.natAbs ((c0_cov : ℤ) - (b1' : ℤ))≠ 0:=by clear * - hne_bc;omega
     have hdN:m0 ∣ Int.natAbs ((c0_cov : ℤ) - (b1' : ℤ)):=Int.natCast_dvd.mp hd;have hle:=Nat.le_of_dvd (Nat.pos_of_ne_zero habs) hdN
     have hsub_lt:Int.natAbs ((c0_cov : ℤ) - (b1' : ℤ)) < m0:=by
       rcases hm0 with rfl | rfl
       ·
         clear * - hb1'_bd hc0_3 hsum_bc hym_bd heb_3 hgw_le hgv4;omega
       · clear * - hb1'_bd hc0_3 hsum_bc hym_bd heb_3 hgw_le hgv4;omega
     clear * - hle hsub_lt;omega

 have hU_lo_init : -((gv : ℤ) - 2)≤ (c0_cov+_d (LcM.sort (· ≤ ·)) (p - 3 - (p - 3 - min (p - 3) LcM.card)) : ℤ) -
     (eb+_f (LbM.sort (· ≤ ·)) (p - 3 - min (p - 3) LcM.card) : ℤ):=by
   by_cases hLc_ge:p - 3≤ LcM.card
   · rw [Nat.min_eq_left hLc_ge,Nat.sub_self,Nat.sub_zero];simp only [_f,List.take_zero,List.sum_nil]
     have hmx_ge:y_min≤ _d (LcM.sort (· ≤ ·)) (p - 3):=by
       have h1:_f (LcM.sort (· ≤ ·)) 1≤ _d (LcM.sort (· ≤ ·)) (p - 3) :=
         le_trans (_ab (pairwise_sort LcM (· ≤ ·)) (by rw [length_sort];clear * - hLc_ge hp4;omega))
           (_bn _ (by clear * - hp4;omega))
       have hpos:0 < (LcM.sort (· ≤ ·)).length:=by rw [length_sort];clear * - hLc_ge hp4;omega
       have hmem:(LcM.sort (· ≤ ·))[0]'hpos ∈ T_cov :=
         hT_eq.symm ▸ hLcM_eq ▸ ((Multiset.mem_sort (· ≤ ·)).mp (getElem_mem hpos))
       have hms1:_f (LcM.sort (· ≤ ·)) 1=(LcM.sort (· ≤ ·))[0]'hpos:=by
         exact sl_H2_H2__bQ hpos
       have hge:=hym_min _ hmem;clear * - h1 hms1 hge;omega
     clear * - hmx_ge hsum_bc hc0_3 hgv4;omega
   · have hLc_lt:LcM.card < p - 3:=by omega
     rw [Nat.min_eq_right (le_of_lt hLc_lt),show p - 3 - (p - 3 - LcM.card)=LcM.card by clear * - hLc_lt;omega]
     have hBs:gw+(eb::ₘ0:Multiset ℕ).sum+(u2::ₘv2::ₘ0:Multiset ℕ).sum+LbM.sum=d:=by
       have:=congrArg Multiset.sum (show B=gw::ₘ((eb::ₘ0)+(u2::ₘv2::ₘ0)+LbM) by rw [hB_eq,hBp_eq,hp1B_eq,hp2B_eq])
       rw [hB_sum,sum_cons,sum_add,sum_add] at this;clear * - this;omega
     have hCs:gv+(c0_cov::ₘ0:Multiset ℕ).sum+(0:Multiset ℕ).sum+LcM.sum=d:=by
       have:=congrArg Multiset.sum (show C=gv::ₘ((c0_cov::ₘ0)+0+LcM) by rw [hC_eq,hCp_eq,hp1C_eq,hp2C0])
       rw [hC_sum,sum_cons,sum_add,sum_add] at this;clear * - this;omega
     have havg:=_bQ hp4 hpq hBs hCs hcard_tot hLc_lt;simp only [sum_cons,sum_zero,add_zero] at havg
     have hLc_sum:2 * y_min≤ LcM.sum:=by
       have h1:LcM.card * y_min≤ LcM.sum:=by
         have:=Multiset.card_nsmul_le_sum (s:=LcM) (a:=y_min) (fun y hy => hym_min y hy);simpa [smul_eq_mul] using this
       have hLc2:2≤ LcM.card:=by rw [hLcM_eq,← hT_eq];exact hT2
       exact le_trans (Nat.mul_le_mul_right y_min hLc2) h1
     have hu2_ge3:3≤ u2:=(hB_bd u2 (by rw [hBp_eq,hp2B_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_cons_self _ _)))))).1
     have hv2_ge3:3≤ v2:=(hB_bd v2 (by rw [hBp_eq,hp2B_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_cons_of_mem (mem_cons_self _ _))))))).1
     clear * - havg hLc_sum hsum_bc hc0_3 hu2_ge3 hv2_ge3 hgvw hgv4;omega
 by_cases hL_ok:(c0_cov+_f (LcM.sort (· ≤ ·)) (p - 3 - min (p - 3) LbM.card) : ℤ) -
     (eb+_d (LbM.sort (· ≤ ·)) (min (p - 3) LbM.card) : ℤ)≤ (gw : ℤ) - 2
 · exact hrun_IB2 eb u2 v2 LbM (by rw [hBp_eq,hp1B_eq,hp2B_eq]) hnd_bc hnd_uv hL_ok hU_lo_init
 · have hLb_lt:LbM.card < p - 3:=by
     by_contra hge;rw [Nat.min_eq_left (by omega),Nat.sub_self] at hL_ok
     simp only [_f,List.take_zero,List.sum_nil] at hL_ok
     exact hL_ok (by clear * - hsum_bc heb_3 hym_bd hgvw;omega)
   rw [Nat.min_eq_right (le_of_lt hLb_lt)] at hL_ok
   have hu2_bd:3≤ u2∧u2≤ gw:=hB_bd u2 (by rw [hBp_eq,hp2B_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_cons_self _ _)))))
   have hv2_bd:3≤ v2∧v2≤ gw:=hB_bd v2 (by rw [hBp_eq,hp2B_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_cons_of_mem (mem_cons_self _ _))))))

   have hcase3_IB2 : ∀ (uu vv : ℕ),uu::ₘvv::ₘ0=u2::ₘv2::ₘ0 →
       NoDivIn (Bp+Cp) eb uu→ NoDivIn (Bp+Cp) vv c0_cov→ _p d p q s B C:=by
     intro uu vv huv_eq hnd_eu hnd_vc
     have huu_bd:3≤ uu∧uu≤ gw:=by
       have:uu ∈ u2::ₘv2::ₘ0:=by rw [← huv_eq];exact mem_cons_self _ _
       rcases mem_cons.mp this with rfl | h2;exact hu2_bd;rw [mem_singleton.mp h2];exact hv2_bd
     have hvv_bd:3≤ vv∧vv≤ gw:=by
       have:vv ∈ u2::ₘv2::ₘ0:=by rw [← huv_eq];exact mem_cons_of_mem (mem_cons_self _ _)
       rcases mem_cons.mp this with rfl | h2;exact hu2_bd;rw [mem_singleton.mp h2];exact hv2_bd
     have hBp':Bp=(vv::ₘ0)+(eb::ₘuu::ₘ0)+LbM:=by
       rw [hBp_eq,hp1B_eq,hp2B_eq,← huv_eq];simp only [← singleton_add];abel
     have hBs':gw+(vv::ₘ0:Multiset ℕ).sum+(eb::ₘuu::ₘ0:Multiset ℕ).sum+LbM.sum=d:=by
       have:=congrArg Multiset.sum (show B=gw::ₘ((vv::ₘ0)+(eb::ₘuu::ₘ0)+LbM) by rw [hB_eq,hBp'])
       rw [hB_sum,sum_cons,sum_add,sum_add] at this;clear * - this;omega
     have hCs':gv+(c0_cov::ₘ0:Multiset ℕ).sum+(0:Multiset ℕ).sum+LcM.sum=d:=by
       have:=congrArg Multiset.sum (show C=gv::ₘ((c0_cov::ₘ0)+0+LcM) by rw [hC_eq,hCp_eq,hp1C_eq,hp2C0])
       rw [hC_sum,sum_cons,sum_add,sum_add] at this;clear * - this;omega
     have hL_hi':(c0_cov+_f (LcM.sort (· ≤ ·)) (p - 3 - min (p - 3) LbM.card) : ℤ) -
         (vv+_d (LbM.sort (· ≤ ·)) (min (p - 3) LbM.card) : ℤ)≤ (gw : ℤ) - 2:=by
       rw [Nat.min_eq_right (le_of_lt hLb_lt)];have havg':=_az hp4 hpq hBs' hCs' hcard_tot hLb_lt;simp only [sum_cons,sum_zero,add_zero] at havg' ⊢;clear * - havg' hsum_bc hym_bd huu_bd hvv_bd;omega
     have hU_lo' : -((gv : ℤ) - 2)≤ (c0_cov+_d (LcM.sort (· ≤ ·)) (p - 3 - (p - 3 - min (p - 3) LcM.card)) : ℤ) -
         (vv+_f (LbM.sort (· ≤ ·)) (p - 3 - min (p - 3) LcM.card) : ℤ):=by
       set k_lo:=p - 3 - min (p - 3) LcM.card
       have hk_lo_le:k_lo≤ LbM.card:=by dsimp [k_lo];clear * - hcard_tot hp4 hpq;omega
       have hmsB_le:_f (LbM.sort (· ≤ ·)) k_lo≤ _d (LbM.sort (· ≤ ·)) LbM.card :=
         le_trans (_cj _ hk_lo_le) (_ab (pairwise_sort LbM (· ≤ ·)) (by rw [length_sort]))
       have hmxC_ge:_f (LcM.sort (· ≤ ·)) (p - 3 - LbM.card)≤ _d (LcM.sort (· ≤ ·)) (p - 3 - k_lo) :=
         le_trans (_ab (pairwise_sort LcM (· ≤ ·)) (by rw [length_sort];clear * - hcard_tot hp4 hpq;omega))
           (_bn _ (by clear * - hk_lo_le;omega))
       clear * - hL_ok hmsB_le hmxC_ge heb_3 hvv_bd hgv4;omega
     exact hrun_IB2 vv eb uu LbM hBp' hnd_vc hnd_eu hL_hi' hU_lo'
   by_cases hc3a:NoDivIn (Bp+Cp) eb u2∧NoDivIn (Bp+Cp) v2 c0_cov
   · exact hcase3_IB2 u2 v2 rfl hc3a.1 hc3a.2
   · by_cases hc3b:NoDivIn (Bp+Cp) eb v2∧NoDivIn (Bp+Cp) u2 c0_cov
     · exact hcase3_IB2 v2 u2 (cons_swap _ _ _) hc3b.1 hc3b.2
     ·
       have hex_uv : ∃ uu vv,uu::ₘvv::ₘ0=u2::ₘv2::ₘ0∧eb ∣ vv∧c0_cov ∣ vv ∧ ¬ eb ∣ uu ∧ ¬ c0_cov ∣ uu:=by
         have h1_nb : ¬ (eb ∣ u2∧eb ∣ v2):=fun ⟨h1,h2⟩ => hnd_uv eb (mem_add.mpr (Or.inl heb_Bp)) ⟨h1,h2⟩;have h2_nb : ¬ (c0_cov ∣ u2∧c0_cov ∣ v2):=fun ⟨h1,h2⟩ => hnd_uv c0_cov (mem_add.mpr (Or.inr hc0_Cp)) ⟨h1,h2⟩
         have hsym : ∀ z,¬ c0_cov ∣ z→ NoDivIn (Bp+Cp) z c0_cov:=fun z hz g hg ⟨h1,h2⟩ =>
           nodiv_of_min_elem hc0_min hz g hg ⟨h2,h1⟩
         by_cases h1u:eb ∣ u2
         · have h1nv : ¬ eb ∣ v2:=fun h => h1_nb ⟨h1u,h⟩
           have h2u:c0_cov ∣ u2:=by by_contra h2nu;exact hc3b ⟨nodiv_of_min_elem heb_min h1nv,hsym u2 h2nu⟩
           exact ⟨v2,u2,cons_swap _ _ _,h1u,h2u,h1nv,fun h => h2_nb ⟨h2u,h⟩⟩
         · have h2v:c0_cov ∣ v2:=by by_contra h2nv;exact hc3a ⟨nodiv_of_min_elem heb_min h1u,hsym v2 h2nv⟩
           have h2nu : ¬ c0_cov ∣ u2:=fun h => h2_nb ⟨h,h2v⟩
           have h1v:eb ∣ v2:=by by_contra h1nv;exact hc3b ⟨nodiv_of_min_elem heb_min h1nv,hsym u2 h2nu⟩
           exact ⟨u2,v2,rfl,h1v,h2v,h1u,h2nu⟩
       rcases hex_uv with ⟨uu,vv,huv_eq,heb_vv,hc0_vv,heb_nuu,hc0_nuu⟩
       have huu_Bp:uu ∈ Bp:=by
         rw [hBp_eq,hp2B_eq,← huv_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_cons_self _ _))))
       have hvv_bd:3≤ vv∧vv≤ gw:=by
         have:vv ∈ u2::ₘv2::ₘ0:=by rw [← huv_eq];exact mem_cons_of_mem (mem_cons_self _ _)
         rcases mem_cons.mp this with rfl | h2;exact hu2_bd;rw [mem_singleton.mp h2];exact hv2_bd
       have hnd_uuvv:NoDivIn (Bp+Cp) uu vv:=fun g hg ⟨h1,h2⟩ => by
         have h12:(uu=u2∧vv=v2)∨(uu=v2∧vv=u2):=by
           have hm:uu ∈ u2::ₘv2::ₘ0:=by rw [← huv_eq];exact mem_cons_self _ _
           rcases mem_cons.mp hm with rfl | h'
           · left;exact ⟨rfl,_aU huv_eq⟩
           · right;have h':=mem_singleton.mp h';subst h';exact ⟨rfl,_aU (huv_eq.trans (cons_swap _ _ _))⟩
         rcases h12 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩;exact hnd_uv g hg ⟨h1,h2⟩;exact hnd_uv g hg ⟨h2,h1⟩
       have hnot_uy : ¬ NoDivIn (Bp+Cp) uu y_min:=hcovC uu huu_Bp y_min (hT_eq ▸ hym_T)
       have hex_g : ∃ g ∈ Bp+Cp,g ∣ uu∧g ∣ y_min:=by
         by_contra h;push Not at h;exact hnot_uy (fun g hg ⟨h1,h2⟩ => h g hg h1 h2)
       rcases hex_g with ⟨g,hg_M,hg_uu,hg_ym⟩;rcases _bw hM3 hg_M with ⟨g0,hg0_M,hg0_g,hg0_min⟩;have hg0_uu:g0 ∣ uu:=dvd_trans hg0_g hg_uu;have hg0_ym:g0 ∣ y_min:=dvd_trans hg0_g hg_ym;have hg0_3:3≤ g0:=hM3 g0 hg0_M;have hg0_ne_eb:g0≠ eb:=fun h => heb_nuu (h ▸ hg0_uu);have hg0_ne_c0:g0≠ c0_cov:=fun h => hc0_nuu (h ▸ hg0_uu);have hg0_nvv : ¬ g0 ∣ vv:=fun h => hnd_uuvv g0 hg0_M ⟨hg0_uu,h⟩;have hg0_ne_vv:g0≠ vv:=fun h => hg0_nvv (h ▸ dvd_refl _);have hnd_g0_vv:NoDivIn (Bp+Cp) g0 vv:=nodiv_of_min_elem hg0_min hg0_nvv
       have hsum_g0c:g0+c0_cov+2≤ y_min:=div_pair_sum_add_two_le hg0_3 hc0_3 (by clear * - hym_bd;omega)
         hg0_ym hc0_ym (fun h => hg0_ne_c0 (hc0_min g0 hg0_M h)) (fun h => hc0_nuu (dvd_trans h hg0_uu))
       have hg0_notCp:g0 ∉ Cp:=fun h => by
         have h1:=hym_min g0 (hT_eq.symm ▸ (mem_erase_of_ne hg0_ne_c0).mpr h);clear * - h1 hsum_g0c hc0_3;omega
       have hg0_Bp:g0 ∈ Bp:=(mem_add.mp hg0_M).resolve_right hg0_notCp
       have hBs_init:gw+(eb::ₘ0:Multiset ℕ).sum+(u2::ₘv2::ₘ0:Multiset ℕ).sum+LbM.sum=d:=by
         have:=congrArg Multiset.sum (show B=gw::ₘ((eb::ₘ0)+(u2::ₘv2::ₘ0)+LbM) by rw [hB_eq,hBp_eq,hp1B_eq,hp2B_eq])
         rw [hB_sum,sum_cons,sum_add,sum_add] at this;clear * - this;omega
       have hCs_init:gv+(c0_cov::ₘ0:Multiset ℕ).sum+(0:Multiset ℕ).sum+LcM.sum=d:=by
         have:=congrArg Multiset.sum (show C=gv::ₘ((c0_cov::ₘ0)+0+LcM) by rw [hC_eq,hCp_eq,hp1C_eq,hp2C0])
         rw [hC_sum,sum_cons,sum_add,sum_add] at this;clear * - this;omega
       have hg0_ne_uu:g0≠ uu:=fun h => by
         subst h;have havg:=_az hp4 hpq hBs_init hCs_init hcard_tot hLb_lt
         have huvs:u2+v2=g0+vv:=by have:=congrArg Multiset.sum huv_eq;simpa using this.symm
         simp only [sum_cons,sum_zero,add_zero] at havg;clear * - havg hL_ok huvs hsum_g0c hym_bd hvv_bd heb_3;omega
       have hg0_Lb:g0 ∈ LbM:=by
         rw [hBp_eq,hp1B_eq,hp2B_eq,← huv_eq] at hg0_Bp;rcases mem_add.mp hg0_Bp with h12 | hLb
         · rcases mem_add.mp h12 with h1 | h2
           · exact absurd (mem_singleton.mp h1) hg0_ne_eb
           · rcases mem_cons.mp h2 with rfl | h2';exact absurd rfl hg0_ne_uu;exact absurd (mem_singleton.mp h2') hg0_ne_vv
         · exact hLb
       have hBp':Bp=(eb::ₘ0)+(g0::ₘvv::ₘ0)+(uu::ₘLbM.erase g0):=by
         conv_lhs => rw [hBp_eq,hp1B_eq,hp2B_eq,← huv_eq,← cons_erase hg0_Lb]
         simp only [← singleton_add];abel
       have hLb'_card:(uu::ₘLbM.erase g0).card=LbM.card:=by
         rw [card_cons,card_erase_of_mem hg0_Lb,Nat.pred_eq_sub_one];have:=card_pos.mpr (_s hg0_Lb);omega
       have hlt':(uu::ₘLbM.erase g0).card < p - 3:=by rw [hLb'_card];exact hLb_lt
       have hBs':gw+(eb::ₘ0:Multiset ℕ).sum+(g0::ₘvv::ₘ0:Multiset ℕ).sum+(uu::ₘLbM.erase g0).sum=d:=by
         have:=congrArg Multiset.sum (show B=gw::ₘ((eb::ₘ0)+(g0::ₘvv::ₘ0)+(uu::ₘLbM.erase g0)) by rw [hB_eq,hBp'])
         rw [hB_sum,sum_cons,sum_add,sum_add] at this;clear * - this;omega
       have hL_hi':(c0_cov+_f (LcM.sort (· ≤ ·)) (p - 3 - min (p - 3) (uu::ₘLbM.erase g0).card) : ℤ) -
           (eb+_d ((uu::ₘLbM.erase g0).sort (· ≤ ·)) (min (p - 3) (uu::ₘLbM.erase g0).card) : ℤ)≤ (gw : ℤ) - 2:=by
         rw [Nat.min_eq_right (le_of_lt hlt')]
         have havg':=_az hp4 hpq hBs' hCs_init (by rw [hLb'_card];exact hcard_tot) hlt'
         simp only [sum_cons,sum_zero,add_zero] at havg' ⊢;clear * - havg' hsum_g0c hym_bd hvv_bd heb_3;omega
       have hU_lo' : -((gv : ℤ) - 2)≤ (c0_cov+_d (LcM.sort (· ≤ ·)) (p - 3 - (p - 3 - min (p - 3) LcM.card)) : ℤ) -
           (eb+_f ((uu::ₘLbM.erase g0).sort (· ≤ ·)) (p - 3 - min (p - 3) LcM.card) : ℤ):=by
         by_cases hLc_ge:p - 3≤ LcM.card
         · rw [Nat.min_eq_left hLc_ge,Nat.sub_self,Nat.sub_zero] at hU_lo_init ⊢;exact hU_lo_init
         · have hLc_lt:LcM.card < p - 3:=by omega
           rw [Nat.min_eq_right (le_of_lt hLc_lt),show p - 3 - (p - 3 - LcM.card)=LcM.card by clear * - hLc_lt;omega]
           have havg':=_bQ hp4 hpq hBs' hCs_init (by rw [hLb'_card];exact hcard_tot) hLc_lt
           simp only [sum_cons,sum_zero,add_zero] at havg'
           have hLc_sum:2 * y_min≤ LcM.sum:=by
             have h1:LcM.card * y_min≤ LcM.sum:=by
               have:=Multiset.card_nsmul_le_sum (s:=LcM) (a:=y_min) (fun y hy => hym_min y hy);simpa [smul_eq_mul] using this
             have hLc2:2≤ LcM.card:=by rw [hLcM_eq,← hT_eq];exact hT2
             exact le_trans (Nat.mul_le_mul_right y_min hLc2) h1
           clear * - havg' hLc_sum hsum_bc hc0_3 hg0_3 hvv_bd hgvw hgv4;omega
       exact hrun_IB2 eb g0 vv (uu::ₘLbM.erase g0) hBp' hnd_bc hnd_g0_vv hL_hi' hU_lo'

private lemma sub_main_H2 :
    sub_H2_H1 → sub_H2_H2 → root_H2 := by
  intro h1 h2 d p q s w v a b c d_el h1_el h2_el c0 B C hv4 hvw hp4 hpq hpq_s
    hB_sum hC_sum hC_gcd hB4 hC4 hBC_pq hB3 hC3 hwB hwmax hvC hvmax
    h2nd hnd_ab hnd_cd hnd_h hc0_Cp hcovC hh_le
  set Bp := B.erase w; set Cp := C.erase v; set T := Cp.erase c0
  have hCp3 : 3 ≤ Cp.card := by
    have := Multiset.card_erase_add_one hvC; dsimp [Cp]; clear * - this hC4; omega
  have hT2 : 2 ≤ T.card := by
    dsimp [T]; rw [Multiset.card_erase_of_mem hc0_Cp, Nat.pred_eq_sub_one]; clear * - hCp3; omega
  set L := T.sort (· ≤ ·)
  have hpos : 0 < L.length := by rw [Multiset.length_sort]; clear * - hT2; omega
  set y_min := L[0]'hpos
  have hym_T : y_min ∈ T := by rw [← Multiset.sort_eq T (· ≤ ·)]; exact Multiset.mem_coe.mpr (List.getElem_mem hpos)
  have hym_min : ∀ y ∈ T, y_min ≤ y := fun y hy => by
    rcases List.mem_iff_getElem.mp ((Multiset.mem_sort (· ≤ ·)).mpr hy) with ⟨i, hi, rfl⟩
    exact list_getElem_mono_of_pairwise (Multiset.pairwise_sort T (· ≤ ·)) (Nat.zero_le i) hi
  have hym_Cp : y_min ∈ Cp := Multiset.mem_of_mem_erase hym_T
  have hM3 : ∀ x ∈ Bp + Cp, 3 ≤ x := fun x hx => by
    rcases Multiset.mem_add.mp hx with h | h
    · exact hB3 x (Multiset.mem_of_mem_erase h)
    · exact hC3 x (Multiset.mem_of_mem_erase h)
  have hsh1 : ¬ NoDivIn (Bp + Cp) h1_el y_min :=
    hcovC h1_el (Multiset.mem_of_le hh_le (Multiset.mem_cons_self _ _)) y_min hym_T
  have hsh2 : ¬ NoDivIn (Bp + Cp) h2_el y_min :=
    hcovC h2_el (Multiset.mem_of_le hh_le (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))) y_min hym_T
  rcases nc_extract_min_pair_and_second hM3 h2nd hnd_ab hnd_cd (Multiset.mem_add.mpr (Or.inr hym_Cp))
    hnd_h hsh1 hsh2 with ⟨e1, e2, u2, v2, h4_le, hnd_e, hnd_uv, he12_ne, he1_ym, he2_ym, hsum_e, he1_min, he2_min, _⟩
  have he1_3 : 3 ≤ e1 := hM3 e1 (Multiset.mem_of_le h4_le (Multiset.mem_cons_self _ _))
  have he2_3 : 3 ≤ e2 := hM3 e2 (Multiset.mem_of_le h4_le (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
  have he1_notT : e1 ∉ T := fun h => by have := hym_min e1 h; clear * - this hsum_e he2_3; omega
  have he2_notT : e2 ∉ T := fun h => by have := hym_min e2 h; clear * - this hsum_e he1_3; omega
  have he_le : e1 ::ₘ e2 ::ₘ 0 ≤ Bp + Cp := le_trans (Multiset.cons_le_cons e1 (Multiset.cons_le_cons e2 (Multiset.zero_le _))) h4_le
  rcases multiset_split_pair_of_le_add he_le with ⟨p1B, p1C, Br1, Cr1, hBp1, hCp1, hp1_eq⟩
  have huv_le : u2 ::ₘ v2 ::ₘ 0 ≤ Br1 + Cr1 := by
    have h1' : (p1B + p1C) + (u2 ::ₘ v2 ::ₘ 0) ≤ (p1B + p1C) + (Br1 + Cr1) := by
      rw [show (p1B + p1C) + (Br1 + Cr1) = (p1B + Br1) + (p1C + Cr1) by abel, ← hBp1, ← hCp1, hp1_eq]
      simpa only [Multiset.cons_add, zero_add] using h4_le
    exact (add_le_add_iff_left (p1B + p1C)).mp h1'
  rcases multiset_split_pair_of_le_add huv_le with ⟨p2B, p2C, LbM, LcM, hBr1, hCr1, hp2_eq⟩
  have hBp_eq : Bp = p1B + p2B + LbM := by rw [hBp1, hBr1, add_assoc]
  have hCp_eq : Cp = p1C + p2C + LcM := by rw [hCp1, hCr1, add_assoc]
  have hp1_card : p1B.card + p1C.card = 2 := by rw [← Multiset.card_add, hp1_eq]; simp
  have hp2_card : p2B.card + p2C.card = 2 := by rw [← Multiset.card_add, hp2_eq]; simp
  have hp1C_le1 : p1C.card ≤ 1 := by
    by_contra hgt
    have h2' : p1C.card = 2 := by clear * - hgt hp1_card; omega
    have hp1B0 : p1B = 0 := Multiset.card_eq_zero.mp (by clear * - h2' hp1_card; omega)
    rw [hp1B0, zero_add] at hp1_eq
    have hle_Cp : e1 ::ₘ e2 ::ₘ 0 ≤ Cp := by rw [hCp1, hp1_eq]; exact Multiset.le_add_right _ _
    by_cases h1' : e1 = c0
    · have hne : e2 ≠ c0 := by rwa [← h1', ne_comm]
      exact he2_notT ((Multiset.mem_erase_of_ne hne).mpr (Multiset.mem_of_le hle_Cp (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))))
    · exact he1_notT ((Multiset.mem_erase_of_ne h1').mpr (Multiset.mem_of_le hle_Cp (Multiset.mem_cons_self _ _)))
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp1C_le1 with hp1C_0 | hp1C_1
  · have hp1C0 : p1C = 0 := Multiset.card_eq_zero.mp hp1C_0
    have hp1B_eq : p1B = e1 ::ₘ e2 ::ₘ 0 := by rw [hp1C0, add_zero] at hp1_eq; exact hp1_eq
    exact h1 d p q s w v y_min e1 e2 u2 v2 c0 B C p2B p2C LbM LcM
      hv4 hvw hp4 hpq hpq_s hB_sum hC_sum hC_gcd hB4 hC4 hBC_pq hB3 hC3 hwB hwmax hvC hvmax
      hc0_Cp hcovC hym_T hym_min (by rw [← hp1B_eq]; exact hBp_eq) (by rw [← hp1C0]; exact hCp_eq)
      hp2_eq hnd_e hnd_uv he1_ym he2_ym hsum_e he1_min he2_min
  · have hp1B1 : p1B.card = 1 := by clear * - hp1C_1 hp1_card; omega
    rcases Multiset.card_eq_one.mp hp1B1 with ⟨eb, hp1B_eq0⟩
    rcases Multiset.card_eq_one.mp hp1C_1 with ⟨ec, hp1C_eq0⟩
    have hp1B_eq : p1B = eb ::ₘ 0 := hp1B_eq0
    have hp1C_eq : p1C = ec ::ₘ 0 := hp1C_eq0
    have hec_eq : ec = c0 := by
      by_contra hne
      have hec_Cp : ec ∈ Cp := by rw [hCp1, hp1C_eq]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))
      have hec_T : ec ∈ T := (Multiset.mem_erase_of_ne hne).mpr hec_Cp
      have hec_e : ec ∈ e1 ::ₘ e2 ::ₘ 0 := by rw [← hp1_eq, hp1C_eq]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _))
      rcases Multiset.mem_cons.mp hec_e with rfl | h2'; exact he1_notT hec_T; rw [Multiset.mem_singleton.mp h2'] at hec_T; exact he2_notT hec_T
    rw [hec_eq] at hp1C_eq
    have he_perm : eb ::ₘ c0 ::ₘ 0 = e1 ::ₘ e2 ::ₘ 0 := by rw [← hp1_eq, hp1B_eq, hp1C_eq]; simp
    have hsum_bc : eb + c0 + 2 ≤ y_min := by
      have : eb + c0 = e1 + e2 := by have := congrArg Multiset.sum he_perm; simpa using this
      clear * - this hsum_e; omega
    have heb_min : ∀ t ∈ Bp + Cp, t ∣ eb → t = eb := by
      have : eb ∈ e1 ::ₘ e2 ::ₘ 0 := by rw [← he_perm]; exact Multiset.mem_cons_self _ _
      rcases Multiset.mem_cons.mp this with rfl | h2'; exact he1_min; rw [Multiset.mem_singleton.mp h2']; exact he2_min
    have hc0_min : ∀ t ∈ Bp + Cp, t ∣ c0 → t = c0 := by
      have : c0 ∈ e1 ::ₘ e2 ::ₘ 0 := by rw [← he_perm]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
      rcases Multiset.mem_cons.mp this with rfl | h2'; exact he1_min; rw [Multiset.mem_singleton.mp h2']; exact he2_min
    have heb_ym : eb ∣ y_min := by
      have : eb ∈ e1 ::ₘ e2 ::ₘ 0 := by rw [← he_perm]; exact Multiset.mem_cons_self _ _
      rcases Multiset.mem_cons.mp this with rfl | h2'; exact he1_ym; rw [Multiset.mem_singleton.mp h2']; exact he2_ym
    have hc0_ym : c0 ∣ y_min := by
      have : c0 ∈ e1 ::ₘ e2 ::ₘ 0 := by rw [← he_perm]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
      rcases Multiset.mem_cons.mp this with rfl | h2'; exact he1_ym; rw [Multiset.mem_singleton.mp h2']; exact he2_ym
    have hnd_bc : NoDivIn (Bp + Cp) eb c0 := fun g hg ⟨h1', h2'⟩ => by
      have h12 : (eb = e1 ∧ c0 = e2) ∨ (eb = e2 ∧ c0 = e1) := by
        have hm : eb ∈ e1 ::ₘ e2 ::ₘ 0 := by rw [← he_perm]; exact Multiset.mem_cons_self _ _
        rcases Multiset.mem_cons.mp hm with rfl | h'
        · left; exact ⟨rfl, multiset_pair_tail_eq he_perm⟩
        · right; have h' := Multiset.mem_singleton.mp h'; subst h'; exact ⟨rfl, multiset_pair_tail_eq (he_perm.trans (Multiset.cons_swap _ _ _))⟩
      rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hnd_e g hg ⟨h1', h2'⟩; exact hnd_e g hg ⟨h2', h1'⟩
    have heb_Bp : eb ∈ Bp := by rw [hBp1, hp1B_eq]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))
    have heb_div_T : ∀ y ∈ T, eb ∣ y := fun y hy => by
      by_contra hnd; exact hcovC eb heb_Bp y hy (nodiv_of_min_elem heb_min hnd)
    have hCr1_eq : Cr1 = T := by
      have := congrArg (fun M => M.erase c0) hCp1
      rw [hp1C_eq, Multiset.erase_add_left_pos Cr1 (Multiset.mem_cons_self _ _), Multiset.erase_cons_head, zero_add] at this
      exact this.symm
    have hp2C0 : p2C = 0 := Multiset.eq_zero_of_forall_notMem (fun y hy => by
      have hy_T : y ∈ T := by rw [← hCr1_eq, hCr1]; exact Multiset.mem_add.mpr (Or.inl hy)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (show p2B.card ≤ 1 by
        have := Multiset.card_pos.mpr (multiset_ne_zero_of_mem hy); clear * - this hp2_card; omega) with hb0 | hb1
      · have hp2B0 : p2B = 0 := Multiset.card_eq_zero.mp hb0
        rw [hp2B0, zero_add] at hp2_eq
        have hu_T : u2 ∈ T := by rw [← hCr1_eq, hCr1, hp2_eq]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))
        have hv_T : v2 ∈ T := by rw [← hCr1_eq, hCr1, hp2_eq]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
        exact hnd_uv eb (Multiset.mem_add.mpr (Or.inl heb_Bp)) ⟨heb_div_T u2 hu_T, heb_div_T v2 hv_T⟩
      · rcases Multiset.card_eq_one.mp hb1 with ⟨xb, hxb⟩
        have hxb_Bp : xb ∈ Bp := by rw [hBp_eq, hxb]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self xb))))
        have hp2C1 : p2C = {y} := by
          have hc : p2C.card = 1 := by clear * - hb1 hp2_card; omega
          rcases Multiset.card_eq_one.mp hc with ⟨y', hy'⟩
          rw [hy'] at hy; rw [hy', Multiset.mem_singleton.mp hy]
        have hperm : xb ::ₘ y ::ₘ 0 = u2 ::ₘ v2 ::ₘ 0 := by rw [← hp2_eq, hxb, hp2C1]; simp
        have hnd_xy : NoDivIn (Bp + Cp) xb y := fun g hg ⟨h1', h2'⟩ => by
          have hm : xb ∈ u2 ::ₘ v2 ::ₘ 0 := by rw [← hperm]; exact Multiset.mem_cons_self _ _
          rcases Multiset.mem_cons.mp hm with rfl | h'
          · have hy' := multiset_pair_tail_eq hperm; subst hy'; exact hnd_uv g hg ⟨h1', h2'⟩
          · have hx' := Multiset.mem_singleton.mp h'; subst hx'; have hy' := multiset_pair_tail_eq (hperm.trans (Multiset.cons_swap _ _ _)); subst hy'; exact hnd_uv g hg ⟨h2', h1'⟩
        exact hcovC xb hxb_Bp y hy_T hnd_xy)
    have hp2B_eq : p2B = u2 ::ₘ v2 ::ₘ 0 := by rw [hp2C0, add_zero] at hp2_eq; exact hp2_eq
    exact h2 d p q s w v y_min eb u2 v2 c0 B C LbM
      hv4 hvw hp4 hpq hpq_s hB_sum hC_sum hC_gcd hB4 hC4 hBC_pq hB3 hC3 hwB hwmax hvC hvmax
      hc0_Cp hcovC hym_T hym_min (by rw [← hp1B_eq, ← hp2B_eq]; exact hBp_eq)
      hnd_bc hnd_uv heb_ym hc0_ym hsum_bc heb_min hc0_min

private lemma proof_H2 : root_H2 := sub_main_H2 proof_H2_H1 proof_H2_H2

private def sub_H4_H1 : Prop :=
  ∀ (d p q s w v x_min e1 e2 u2 v2 a0 : ℕ) (B C p2B p2C LbM LcM : Multiset ℕ),
    4 ≤ v → v < w → 4 ≤ p → p ≤ q → p + q + s = d →
    B.sum = d → C.sum = d → B.gcd = 1 →
    4 ≤ B.card → 4 ≤ C.card → B.card + C.card = p + q →
    (∀ x ∈ B, 3 ≤ x) → (∀ y ∈ C, 3 ≤ y) →
    w ∈ B → (∀ x ∈ B, x ≤ w) → v ∈ C → (∀ y ∈ C, y ≤ v) →
    a0 ∈ B.erase w →
    (∀ x ∈ (B.erase w).erase a0, ∀ y ∈ C.erase v, ¬ (∀ g ∈ B.erase w + C.erase v, ¬ (g ∣ x ∧ g ∣ y))) →
    x_min ∈ (B.erase w).erase a0 → (∀ x ∈ (B.erase w).erase a0, x_min ≤ x) →
    B.erase w = 0 + p2B + LbM →
    C.erase v = (e1 ::ₘ e2 ::ₘ 0) + p2C + LcM →
    p2B + p2C = u2 ::ₘ v2 ::ₘ 0 →
    (∀ g ∈ B.erase w + C.erase v, ¬ (g ∣ e1 ∧ g ∣ e2)) →
    (∀ g ∈ B.erase w + C.erase v, ¬ (g ∣ u2 ∧ g ∣ v2)) →
    e1 ∣ x_min → e2 ∣ x_min → e1 + e2 + 2 ≤ x_min →
    ((e1 + e2 + ((LcM.sort (· ≤ ·)).take (p - 3 - min (p - 3) LbM.card)).sum : ℕ) : ℤ) -
      (((LbM.sort (· ≤ ·)).drop ((LbM.sort (· ≤ ·)).length - min (p - 3) LbM.card)).sum : ℤ) ≤ (w : ℤ) - 2 →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z

private def sub_H4_H2 : Prop :=
  ∀ (d p q s w v x_min e1 e2 u2 v2 a0 : ℕ) (B C p2B p2C LbM LcM : Multiset ℕ),
    4 ≤ v → v < w → 4 ≤ p → p ≤ q → p + q + s = d →
    B.sum = d → C.sum = d → B.gcd = 1 →
    5 ≤ B.card → 4 ≤ C.card → B.card + C.card = p + q →
    (∀ x ∈ B, 3 ≤ x) → (∀ y ∈ C, 3 ≤ y) →
    w ∈ B → (∀ x ∈ B, x ≤ w) → v ∈ C → (∀ y ∈ C, y ≤ v) →
    a0 ∈ B.erase w →
    (∀ x ∈ (B.erase w).erase a0, ∀ y ∈ C.erase v, ¬ (∀ g ∈ B.erase w + C.erase v, ¬ (g ∣ x ∧ g ∣ y))) →
    x_min ∈ (B.erase w).erase a0 → (∀ x ∈ (B.erase w).erase a0, x_min ≤ x) →
    B.erase w = 0 + p2B + LbM →
    C.erase v = (e1 ::ₘ e2 ::ₘ 0) + p2C + LcM →
    p2B + p2C = u2 ::ₘ v2 ::ₘ 0 →
    (∀ g ∈ B.erase w + C.erase v, ¬ (g ∣ e1 ∧ g ∣ e2)) →
    (∀ g ∈ B.erase w + C.erase v, ¬ (g ∣ u2 ∧ g ∣ v2)) →
    e1 ∣ x_min → e2 ∣ x_min → e1 + e2 + 2 ≤ x_min →
    (∀ t ∈ B.erase w + C.erase v, t ∣ e1 → t = e1) →
    (∀ t ∈ B.erase w + C.erase v, t ∣ e2 → t = e2) →
    ¬ (((e1 + e2 + ((LcM.sort (· ≤ ·)).take (p - 3 - min (p - 3) LbM.card)).sum : ℕ) : ℤ) -
      (((LbM.sort (· ≤ ·)).drop ((LbM.sort (· ≤ ·)).length - min (p - 3) LbM.card)).sum : ℤ) ≤ (w : ℤ) - 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z

private def sub_H4_H3 : Prop :=
  ∀ (d p q s w v x_min e1 e2 u2 v2 a0 : ℕ) (B C p2B p2C LbM LcM : Multiset ℕ),
    4 ≤ v → v < w → 4 ≤ p → p ≤ q → p + q + s = d →
    B.sum = d → C.sum = d → B.gcd = 1 →
    B.card = 4 → 4 ≤ C.card → B.card + C.card = p + q →
    (∀ x ∈ B, 3 ≤ x) → (∀ y ∈ C, 3 ≤ y) →
    w ∈ B → (∀ x ∈ B, x ≤ w) → v ∈ C → (∀ y ∈ C, y ≤ v) →
    a0 ∈ B.erase w →
    (∀ x ∈ (B.erase w).erase a0, ∀ y ∈ C.erase v, ¬ (∀ g ∈ B.erase w + C.erase v, ¬ (g ∣ x ∧ g ∣ y))) →
    x_min ∈ (B.erase w).erase a0 → (∀ x ∈ (B.erase w).erase a0, x_min ≤ x) →
    B.erase w = 0 + p2B + LbM →
    C.erase v = (e1 ::ₘ e2 ::ₘ 0) + p2C + LcM →
    p2B + p2C = u2 ::ₘ v2 ::ₘ 0 →
    (∀ g ∈ B.erase w + C.erase v, ¬ (g ∣ e1 ∧ g ∣ e2)) →
    (∀ g ∈ B.erase w + C.erase v, ¬ (g ∣ u2 ∧ g ∣ v2)) →
    e1 ∣ x_min → e2 ∣ x_min → e1 + e2 + 2 ≤ x_min →
    (∀ t ∈ B.erase w + C.erase v, t ∣ e1 → t = e1) →
    (∀ t ∈ B.erase w + C.erase v, t ∣ e2 → t = e2) →
    ¬ (((e1 + e2 + ((LcM.sort (· ≤ ·)).take (p - 3 - min (p - 3) LbM.card)).sum : ℕ) : ℤ) -
      (((LbM.sort (· ≤ ·)).drop ((LbM.sort (· ≤ ·)).length - min (p - 3) LbM.card)).sum : ℤ) ≤ (w : ℤ) - 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z

private def sub_H4_H4 : Prop :=
  ∀ (d p q s w v x_min e1 e2 u2 v2 a0 : ℕ) (B C p1B p1C p2B p2C Br1 LbM LcM : Multiset ℕ),
    4 ≤ v → v < w → 4 ≤ p → p ≤ q → p + q + s = d →
    B.sum = d → C.sum = d → B.gcd = 1 →
    4 ≤ B.card → 4 ≤ C.card → B.card + C.card = p + q →
    (∀ x ∈ B, 3 ≤ x) → (∀ y ∈ C, 3 ≤ y) →
    w ∈ B → (∀ x ∈ B, x ≤ w) → v ∈ C → (∀ y ∈ C, y ≤ v) →
    a0 ∈ B.erase w →
    (∀ x ∈ (B.erase w).erase a0, ∀ y ∈ C.erase v, ¬ (∀ g ∈ B.erase w + C.erase v, ¬ (g ∣ x ∧ g ∣ y))) →
    x_min ∈ (B.erase w).erase a0 → (∀ x ∈ (B.erase w).erase a0, x_min ≤ x) →
    B.erase w = p1B + Br1 → Br1 = p2B + LbM →
    C.erase v = p1C + (p2C + LcM) →
    p1B + p1C = e1 ::ₘ e2 ::ₘ 0 → p2B + p2C = u2 ::ₘ v2 ::ₘ 0 → p1B.card = 1 →
    (∀ g ∈ B.erase w + C.erase v, ¬ (g ∣ e1 ∧ g ∣ e2)) →
    (∀ g ∈ B.erase w + C.erase v, ¬ (g ∣ u2 ∧ g ∣ v2)) →
    e1 ≤ v → e2 ≤ v → e1 ∣ x_min → e2 ∣ x_min → e1 + e2 + 2 ≤ x_min →
    (∀ t ∈ B.erase w + C.erase v, t ∣ e1 → t = e1) →
    (∀ t ∈ B.erase w + C.erase v, t ∣ e2 → t = e2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z

private lemma sl_H4_H1__bi {gv a b : ℕ} {B_tie C_tie:Multiset ℕ}
   (hgv4:4≤ gv) (ha1:1≤ a) (hb2:2≤ b) (hB_c2:2≤ B_tie.card)
   (hB_ge : ∀ x ∈ B_tie,gv - 1≤ x) (hex_big : ∃ x ∈ B_tie,gv+1≤ x)
   (hC_eq:C_tie=Multiset.replicate a gv+Multiset.replicate b (gv - 1))
   (hsum_eq:B_tie.sum=C_tie.sum) :
   ∃ t,1≤ t∧t+2≤ gv ∧
     _b (B_tie.sum+t+1) ((t+1)::ₘB_tie) ((t+1)::ₘC_tie) (t+1) (t+1):=by
 set y:=gv - 1
 have hy3:3≤ y:=by dsimp [y];clear * - hgv4;omega
 have hC_sum:C_tie.sum=(a+b) * y+a:=by
   rw [hC_eq,sum_add,sum_replicate,sum_replicate,smul_eq_mul,smul_eq_mul]
   have hgv_eq:gv=y+1:=by dsimp [y];clear * - hgv4;omega
   have h1:a * gv=a * y+a:=by rw [hgv_eq];ring
   have h2:(a+b) * y=a * y+b * y:=by ring
   clear * - h1 h2;omega
 rcases hex_big with ⟨b0,hb0_mem,hb0_big⟩
 have hbrR_ne:B_tie.erase b0≠ 0:=by
   intro h0;have:=congrArg Multiset.card (cons_erase hb0_mem).symm;rw [h0,card_cons,card_zero] at this;clear * - this hB_c2;omega
 rcases exists_mem_of_ne_zero hbrR_ne with ⟨b1,hb1_mem⟩
 have hbrR_ge:y≤ (B_tie.erase b0).sum:=le_trans (hB_ge b1 (mem_of_mem_erase hb1_mem))
   (single_le_sum (fun _ _ => Nat.zero_le _) b1 hb1_mem)
 have hb0_add:b0+(B_tie.erase b0).sum=B_tie.sum:=by
   have:=congrArg Multiset.sum (cons_erase hb0_mem).symm;rw [sum_cons] at this;exact this.symm
 have hb0_le:b0≤ C_tie.sum - y:=by clear * - hb0_add hbrR_ge hsum_eq;omega
 have hb0_lo:y+2≤ b0:=by dsimp [y];clear * - hb0_big hgv4;omega
 let lo : ℕ → ℕ := fun m => m * y+(m - b);let hi : ℕ → ℕ := fun m => m * y+min a m
 have hstep : ∀ m,1≤ m→ m≤ a+b - 2→ lo (m+1)≤ hi m+(y - 1):=by
   intro m hm1 hm_le;dsimp [lo,hi]
   have hmul:(m+1) * y=m * y+y:=by ring
   by_cases hmb:m+1≤ b
   · have h0:m+1 - b=0:=by clear * - hmb;omega
     have hmin:1≤ min a m:=le_min ha1 hm1;clear * - hmul h0 hmin hy3;omega
   · by_cases hma:m≤ a
     · have hmin:min a m=m:=min_eq_right hma;clear * - hmul hmin hmb hb2 hy3;omega
     · have hmin:min a m=a:=min_eq_left (by omega)
       clear * - hmul hmin hmb hm_le hb2 hy3;omega

 have hhi_top:b0≤ hi (a+b - 1):=by
   dsimp [hi]
   have hmin:min a (a+b - 1)=a:=min_eq_left (by clear * - hb2;omega)
   have hmul:(a+b - 1) * y+y=(a+b) * y:=by
     have:(a+b - 1)+1=a+b:=by clear * - ha1 hb2;omega
     calc (a+b - 1) * y+y=((a+b - 1)+1) * y:=by ring
       _=(a+b) * y:=by rw [this]
   rw [hmin];clear * - hb0_le hC_sum hmul hy3;omega
 have hex_m : ∃ m,1≤ m∧m≤ a+b - 1∧lo m≤ b0 - 1∧b0≤ hi m+(y - 1):=by

   have hwalk : ∀ k,k≤ a+b - 1→ 1≤ a+b - 1 - k→ lo (a+b - 1 - k)≤ b0 - 1 →
       ∃ m,a+b - 1 - k≤ m∧m≤ a+b - 1∧lo m≤ b0 - 1∧b0≤ hi m+(y - 1):=by
     intro k
     induction k with
     | zero =>
       intro _ h1 hlo;refine ⟨a+b - 1,le_rfl,le_rfl,hlo,by clear * - hhi_top;omega⟩
     | succ k ih =>
       intro hk h1 hlo;set m:=a+b - 1 - (k+1)
       by_cases hok:b0≤ hi m+(y - 1)
       · exact ⟨m,le_rfl,by dsimp [m];omega,hlo,hok⟩
       · have hm_le:m≤ a+b - 2:=by dsimp [m];clear * - hk h1;omega
         have hm1_eq:m+1=a+b - 1 - k:=by dsimp [m];clear * - hk;omega
         have hlo_next:lo (m+1)≤ b0 - 1:=by
           have:=hstep m h1 hm_le;clear * - this hok;omega
         rcases ih (by omega) (by clear * - hm1_eq h1;omega) (by rwa [← hm1_eq]) with ⟨m',hm'1,hm'2,hlo',hhi'⟩
         exact ⟨m',by clear * - hm'1 hm1_eq;omega,hm'2,hlo',hhi'⟩
   have hlo1:lo 1≤ b0 - 1:=by
     dsimp [lo];rw [one_mul,show 1 - b=0 by clear * - hb2;omega,add_zero]
     clear * - hb0_lo;omega
   have hsub:a+b - 1 - (a+b - 2)=1:=by clear * - ha1 hb2;omega
   rcases hwalk (a+b - 2) (by clear * - ha1 hb2;omega) (by rw [hsub]) (by rwa [hsub]) with ⟨m,hm1,hm2,hlo,hhi⟩
   exact ⟨m,by clear * - hm1 hsub;omega,hm2,hlo,hhi⟩
 rcases hex_m with ⟨m,hm1,hm_le,hlo,hhi⟩;set s:=min (b0 - 1) (hi m)
 have hs_lo:lo m≤ s:=le_min hlo (by
   dsimp [lo,hi];have:m - b≤ min a m:=by clear * - hm_le;omega
   clear * - this;omega)
 have hs_hi:s≤ hi m:=min_le_right _ _;have hs_lt:s≤ b0 - 1:=min_le_left _ _
 have hs_ge:b0≤ s+(y - 1):=by dsimp [s];clear * - hhi hy3 hb0_lo;omega
 set j:=s - m * y
 have hj_le_a:j≤ a:=by dsimp [j];dsimp [hi] at hs_hi;have:=min_le_left a m;clear * - hs_hi this;omega
 have hj_le_m:j≤ m:=by dsimp [j];dsimp [hi] at hs_hi;have:=min_le_right a m;clear * - hs_hi this;omega
 have hmj_le_b:m - j≤ b:=by dsimp [j];dsimp [lo] at hs_lo;clear * - hs_lo hj_le_m;omega
 have hs_eq:m * y+j=s:=by dsimp [j];dsimp [lo] at hs_lo;clear * - hs_lo;omega
 set t:=b0 - s
 have ht1:1≤ t:=by dsimp [t];clear * - hs_lt hb0_lo;omega
 have ht_lt:t < y:=by dsimp [t];clear * - hs_ge hy3;omega
 have ht_le:t+2≤ gv:=by dsimp [y] at ht_lt;clear * - ht_lt hgv4;omega
 set crL:=Multiset.replicate j gv+Multiset.replicate (m - j) y;set crR:=Multiset.replicate (a - j) gv+Multiset.replicate (b - (m - j)) y
 have hC_sp:C_tie=crL+crR:=by
   rw [hC_eq];dsimp [crL,crR,y]
   rw [show Multiset.replicate j gv+Multiset.replicate (m - j) (gv - 1) +
       (Multiset.replicate (a - j) gv+Multiset.replicate (b - (m - j)) (gv - 1)) =
       (Multiset.replicate j gv+Multiset.replicate (a - j) gv) +
       (Multiset.replicate (m - j) (gv - 1)+Multiset.replicate (b - (m - j)) (gv - 1)) by abel]
   rw [← replicate_add,← replicate_add,
     show j+(a - j)=a by clear * - hj_le_a;omega,
     show (m - j)+(b - (m - j))=b by clear * - hmj_le_b;omega]
 have hcrL_sum:crL.sum=s:=by
   dsimp [crL];rw [sum_add,sum_replicate,sum_replicate,smul_eq_mul,smul_eq_mul]
   have hgv_eq:gv=y+1:=by dsimp [y];clear * - hgv4;omega
   have h1:j * gv=j * y+j:=by rw [hgv_eq];ring
   have h2:j * y+(m - j) * y=m * y:=by rw [← add_mul,Nat.add_sub_of_le hj_le_m]
   clear * - h1 h2 hs_eq;omega
 have hcrR_ne:crR≠ 0:=by
   intro h0;have:=congrArg Multiset.card hC_sp;rw [hC_eq,h0,add_zero,card_add,card_replicate,card_replicate] at this;dsimp [crL] at this;rw [card_add,card_replicate,card_replicate] at this;clear * - this hm_le hj_le_m ha1 hb2;omega
 have hL_sum:t+crL.sum=b0:=by rw [hcrL_sum];dsimp [t];clear * - hs_lt hb0_lo;omega
 have hR_sum:t+(B_tie.erase b0).sum=crR.sum:=by
   have hc:=congrArg Multiset.sum hC_sp;rw [sum_add] at hc;clear * - hc hL_sum hb0_add hsum_eq;omega
 have hB_sp:B_tie={b0}+B_tie.erase b0:=by rw [singleton_add,cons_erase hb0_mem]
 have hmtL:_e b0 {b0} (t::ₘcrL):=by
   apply _E
   have hpos : ∀ z ∈ t::ₘcrL,0 < z:=fun z hz => by
     rcases mem_cons.mp hz with rfl | hz
     · clear * - ht1;omega
     · rcases mem_add.mp hz with h | h
       · rw [(mem_replicate.mp h).2];clear * - hgv4;omega
       · rw [(mem_replicate.mp h).2];clear * - hy3;omega
   have hmt0:=_bk (L:=t::ₘcrL) cons_ne_zero hpos
   have hs:(t::ₘcrL).sum=b0:=by rw [sum_cons];exact hL_sum
   exact _T hs (by simpa [hs] using hmt0)
 have hmtR:_e crR.sum (t::ₘB_tie.erase b0) crR:=by
   refine _af ht1 hcrR_ne (fun w hw => ?_) hR_sum rfl;rcases mem_add.mp hw with h | h
   · have:=hB_ge w (mem_of_mem_erase h);clear * - this ht_lt;omega
   · rcases mem_add.mp h with h | h
     · rw [(mem_replicate.mp h).2];dsimp [y] at ht_lt;clear * - ht_lt hgv4;omega
     · rw [(mem_replicate.mp h).2];clear * - ht_lt;omega
 have hsplit:=_Y ht1 (by clear * - hb0_lo hy3;omega) hmtL hmtR
 rw [← hB_sp,← hC_sp] at hsplit
 exact ⟨t,ht1,ht_le,_X (by clear * - hR_sum hb0_add;omega) hsplit⟩

private lemma sl_H4_H1__bl {gv a b : ℕ} {Bp Cp B_tie C_tie:Multiset ℕ}
   (hgv4:4≤ gv) (ha1:1≤ a) (hb1:1≤ b) (hB_c2:2≤ B_tie.card)
   (hB_le_Bp:B_tie≤ Bp) (hC_le_Cp:C_tie≤ Cp)
   (hB_ge : ∀ x ∈ B_tie,gv - 1≤ x) (hex_big : ∃ x ∈ B_tie,gv+1≤ x)
   (hB_bd : ∀ x ∈ Bp,3≤ x) (hC_bd : ∀ y ∈ Cp,3≤ y)
   (hC_eq:C_tie=Multiset.replicate a gv+Multiset.replicate b (gv - 1))
   (hsum_eq:B_tie.sum=C_tie.sum)
   (hcov:(∃ a0 ∈ Bp,∀ x ∈ Bp.erase a0,∀ y ∈ Cp,¬ NoDivIn (Bp+Cp) x y) ∨
     (∃ c0 ∈ Cp,∀ x ∈ Bp,∀ y ∈ Cp.erase c0,¬ NoDivIn (Bp+Cp) x y)) :
   ∃ t,1≤ t∧t+2≤ gv ∧
     _b (B_tie.sum+t+1) ((t+1)::ₘB_tie) ((t+1)::ₘC_tie) (t+1) (t+1):=by
 by_cases hb2:2≤ b
 · exact sl_H4_H1__bi hgv4 ha1 hb2 hB_c2 hB_ge hex_big hC_eq hsum_eq
 · have hb_eq1:b=1:=by clear * - hb1 hb2;omega
   subst hb_eq1
   have hC_rep:C_tie=(gv - 1)::ₘMultiset.replicate a gv:=by
     rw [hC_eq,Multiset.replicate_one,add_comm,singleton_add]
   have hC_sum:C_tie.sum=(gv - 1)+a * gv:=by
     rw [hC_rep,sum_cons,sum_replicate,smul_eq_mul]
   by_cases hmod_mid : ∃ b0 ∈ B_tie,1≤ b0 % gv∧b0 % gv≤ gv - 2
   · rcases hmod_mid with ⟨b0,hb0_mem,ht1,ht_le_m2⟩;set q_b:=b0 / gv;set t:=b0 % gv
     have hb0_div:q_b * gv+t=b0:=by dsimp [q_b,t];rw [mul_comm];exact Nat.div_add_mod b0 gv
     have hbrR_ne:B_tie.erase b0≠ 0:=by
       intro h0;have:=congrArg Multiset.card (cons_erase hb0_mem).symm;rw [h0,card_cons,card_zero] at this;clear * - this hB_c2;omega
     rcases exists_mem_of_ne_zero hbrR_ne with ⟨b1,hb1_mem⟩
     have hbrR_ge:gv - 1≤ (B_tie.erase b0).sum:=le_trans (hB_ge b1 (mem_of_mem_erase hb1_mem))
       (single_le_sum (fun _ _ => Nat.zero_le _) b1 hb1_mem)
     have hb0_add:b0+(B_tie.erase b0).sum=B_tie.sum:=by
       have:=congrArg Multiset.sum (cons_erase hb0_mem).symm;rw [sum_cons] at this;exact this.symm
     have hqb_le_a:q_b≤ a:=by
       by_contra hgt;have h1:(a+1) * gv≤ q_b * gv:=Nat.mul_le_mul_right gv (by omega)
       have hmul:(a+1) * gv=a * gv+gv:=by ring
       clear * - h1 hmul hb0_div hb0_add hbrR_ge hsum_eq hC_sum ht1 hgv4;omega
     set crL:=Multiset.replicate q_b gv;set crR:=(gv - 1)::ₘMultiset.replicate (a - q_b) gv
     have hC_sp:C_tie=crL+crR:=by
       rw [hC_rep];dsimp [crL,crR]
       rw [add_cons,← replicate_add,show q_b+(a - q_b)=a by clear * - hqb_le_a;omega]
     have hB_sp:B_tie={b0}+B_tie.erase b0:=by rw [singleton_add,cons_erase hb0_mem]
     have hL_sum:t+crL.sum=b0:=by dsimp [crL];rw [sum_replicate,smul_eq_mul];clear * - hb0_div;omega
     have hR_sum:t+(B_tie.erase b0).sum=crR.sum:=by
       have hc:=congrArg Multiset.sum hC_sp;rw [sum_add] at hc;clear * - hc hL_sum hb0_add hsum_eq;omega
     have hmtL:_e b0 {b0} (t::ₘcrL):=by
       apply _E
       have hpos : ∀ z ∈ t::ₘcrL,0 < z:=fun z hz => by
         rcases mem_cons.mp hz with rfl | hz
         · clear * - ht1;omega
         · rw [(mem_replicate.mp hz).2];clear * - hgv4;omega
       have hmt0:=_bk (L:=t::ₘcrL) cons_ne_zero hpos
       have hs:(t::ₘcrL).sum=b0:=by rw [sum_cons];exact hL_sum
       exact _T hs (by simpa [hs] using hmt0)
     have hmtR:_e crR.sum (t::ₘB_tie.erase b0) crR:=by
       refine _af ht1 cons_ne_zero (fun w hw => ?_) hR_sum rfl;rcases mem_add.mp hw with h | h
       · have:=hB_ge w (mem_of_mem_erase h);clear * - this ht_le_m2 hgv4;omega
       · rcases mem_cons.mp h with rfl | h
         · clear * - ht_le_m2 hgv4;omega
         · rw [(mem_replicate.mp h).2];clear * - ht_le_m2 hgv4;omega
     have hsplit:=_Y ht1 (by have:=hB_ge b0 hb0_mem;clear * - this hgv4;omega) hmtL hmtR
     rw [← hB_sp,← hC_sp] at hsplit
     exact ⟨t,ht1,by clear * - ht_le_m2 hgv4;omega,_X (by clear * - hR_sum hb0_add;omega) hsplit⟩
   · push Not at hmod_mid
     by_cases hmod0 : ∃ b0 ∈ B_tie,b0 % gv=0
     ·
       rcases hmod0 with ⟨b0,hb0_mem,hb0_m0⟩;set q_b:=b0 / gv
       have hb0_eq:q_b * gv=b0:=by
         have:=Nat.div_add_mod b0 gv;rw [hb0_m0,add_zero,mul_comm] at this;exact this
       have hqb_ge1:1≤ q_b:=by
         have hb0_ge:=hB_ge b0 hb0_mem
         by_contra h0;have hqb0:q_b=0:=Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
         rw [hqb0,zero_mul] at hb0_eq;clear * - hb0_eq hgv4 hb0_ge;omega
       have hbrR_ne:B_tie.erase b0≠ 0:=by
         intro h0;have:=congrArg Multiset.card (cons_erase hb0_mem).symm;rw [h0,card_cons,card_zero] at this;clear * - this hB_c2;omega
       rcases exists_mem_of_ne_zero hbrR_ne with ⟨b1,hb1_mem⟩
       have hbrR_ge:gv - 1≤ (B_tie.erase b0).sum:=le_trans (hB_ge b1 (mem_of_mem_erase hb1_mem))
         (single_le_sum (fun _ _ => Nat.zero_le _) b1 hb1_mem)
       have hb0_add:b0+(B_tie.erase b0).sum=B_tie.sum:=by
         have:=congrArg Multiset.sum (cons_erase hb0_mem).symm;rw [sum_cons] at this;exact this.symm
       have hqb_le_a:q_b≤ a:=by
         by_contra hgt;have h1:(a+1) * gv≤ q_b * gv:=Nat.mul_le_mul_right gv (by omega)
         have hmul:(a+1) * gv=a * gv+gv:=by ring
         clear * - h1 hmul hb0_eq hb0_add hbrR_ge hsum_eq hC_sum hgv4;omega
       set crL:=(gv - 1)::ₘMultiset.replicate (q_b - 1) gv;set crR:=Multiset.replicate (a - (q_b - 1)) gv
       have hC_sp:C_tie=crL+crR:=by
         rw [hC_rep];dsimp [crL,crR]
         rw [cons_add,← replicate_add,show (q_b - 1)+(a - (q_b - 1))=a by clear * - hqb_ge1 hqb_le_a;omega]
       have hB_sp:B_tie={b0}+B_tie.erase b0:=by rw [singleton_add,cons_erase hb0_mem]
       have hL_sum:1+crL.sum=b0:=by
         dsimp [crL];rw [sum_cons,sum_replicate,smul_eq_mul]
         have h1:(q_b - 1) * gv+gv=q_b * gv:=by
           rw [← Nat.add_one_mul,Nat.sub_add_cancel hqb_ge1]
         clear * - h1 hb0_eq hgv4;omega
       have hR_sum:1+(B_tie.erase b0).sum=crR.sum:=by
         have hc:=congrArg Multiset.sum hC_sp;rw [sum_add] at hc;clear * - hc hL_sum hb0_add hsum_eq;omega
       have hcrR_ne:crR≠ 0:=by
         dsimp [crR];intro h0;have:=congrArg Multiset.card h0;rw [card_replicate,card_zero] at this;clear * - this hqb_ge1 hqb_le_a;omega
       have hmtL:_e b0 {b0} (1::ₘcrL):=by
         apply _E
         have hpos : ∀ z ∈ 1::ₘcrL,0 < z:=fun z hz => by
           rcases mem_cons.mp hz with rfl | hz
           · omega
           · rcases mem_cons.mp hz with rfl | hz
             · clear * - hgv4;omega
             · rw [(mem_replicate.mp hz).2];clear * - hgv4;omega
         have hmt0:=_bk (L:=1::ₘcrL) cons_ne_zero hpos
         have hs:(1::ₘcrL).sum=b0:=by rw [sum_cons];exact hL_sum
         exact _T hs (by simpa [hs] using hmt0)
       have hmtR:_e crR.sum (1::ₘB_tie.erase b0) crR:=by
         refine _af le_rfl hcrR_ne (fun w hw => ?_) hR_sum rfl;rcases mem_add.mp hw with h | h
         · have:=hB_ge w (mem_of_mem_erase h);clear * - this hgv4;omega
         · rw [(mem_replicate.mp h).2];clear * - hgv4;omega
       have hsplit:=_Y le_rfl (by have:=hB_ge b0 hb0_mem;clear * - this hgv4;omega) hmtL hmtR
       rw [← hB_sp,← hC_sp] at hsplit
       exact ⟨1,le_rfl,by clear * - hgv4;omega,_X (by clear * - hR_sum hb0_add;omega) hsplit⟩
     ·
       exfalso;push Not at hmod0
       have hall_m1 : ∀ x ∈ B_tie,x % gv=gv - 1:=fun x hx => by
         have hlt:x % gv < gv:=Nat.mod_lt x (by clear * - hgv4;omega)
         have hne0:=hmod0 x hx
         have hge1:1≤ x % gv:=by omega
         have hgt:=hmod_mid x hx hge1;clear * - hlt hgt;omega
       have hnd_all : ∀ x ∈ B_tie,NoDivIn (Bp+Cp) x gv:=fun x hx g hg ⟨hgx,hgv_d⟩ => by
         have hdiv:=Nat.div_add_mod x gv;rw [hall_m1 x hx] at hdiv
         have hgm1:g ∣ (gv - 1):=by
           have:=Nat.dvd_sub hgx (dvd_mul_of_dvd_left hgv_d (x / gv))
           rwa [show x - gv * (x / gv)=gv - 1 by clear * - hdiv;omega] at this
         have hg1:g ∣ 1:=by
           have:=Nat.dvd_sub hgv_d hgm1;rwa [show gv - (gv - 1)=1 by clear * - hgv4;omega] at this
         have hg3:3≤ g:=by rcases mem_add.mp hg with h | h;exact hB_bd g h;exact hC_bd g h
         have:=Nat.le_of_dvd Nat.one_pos hg1;clear * - this hg3;omega
       have hgv_Cp:gv ∈ Cp:=mem_of_le hC_le_Cp (by rw [hC_rep];exact mem_cons_of_mem (mem_replicate.mpr ⟨by omega,rfl⟩))
       rcases hcov with ⟨a0,_,hcovB⟩ | ⟨c0,_,hcovC⟩
       ·
         have hcard_le1:B_tie.card≤ 1:=by
           by_contra h2
           rcases exists_mem_of_ne_zero (card_pos.mp (by omega:0 < B_tie.card)) with ⟨x1,hx1⟩
           have hne_er:B_tie.erase x1≠ 0:=by
             intro h0;have:=congrArg Multiset.card (cons_erase hx1).symm;rw [h0,card_cons,card_zero] at this;clear * - this h2;omega
           rcases exists_mem_of_ne_zero hne_er with ⟨x2,hx2⟩
           by_cases h1:x1=a0
           · have hx2_Bp:x2 ∈ Bp.erase a0:=mem_of_le (h1 ▸ Multiset.erase_le_erase x1 hB_le_Bp) hx2;exact hcovB x2 hx2_Bp gv hgv_Cp (hnd_all x2 (mem_of_mem_erase hx2))
           · exact hcovB x1 ((mem_erase_of_ne h1).mpr (mem_of_le hB_le_Bp hx1)) gv hgv_Cp (hnd_all x1 hx1)
         clear * - hcard_le1 hB_c2;omega
       ·
         rcases exists_mem_of_ne_zero (card_pos.mp (by omega:0 < B_tie.card)) with ⟨x0,hx0⟩
         have hgv_eq_c0:gv=c0:=by
           by_contra hne;exact hcovC x0 (mem_of_le hB_le_Bp hx0) gv ((mem_erase_of_ne hne).mpr hgv_Cp) (hnd_all x0 hx0)
         have ha_eq1:a=1:=by
           by_contra hne
           have ha2:2≤ a:=by clear * - ha1 hne;omega
           have hgv_er:gv ∈ C_tie.erase c0:=by
             rw [← hgv_eq_c0,hC_rep,Multiset.erase_cons_tail _ (by clear * - hgv4;omega)]
             have:gv ∈ (Multiset.replicate a gv).erase gv:=by
               rw [show a=(a - 1)+1 by omega,replicate_succ,erase_cons_head]
               exact mem_replicate.mpr ⟨by omega,rfl⟩
             exact mem_cons_of_mem this
           exact hcovC x0 (mem_of_le hB_le_Bp hx0) gv (mem_of_le (Multiset.erase_le_erase c0 hC_le_Cp) hgv_er) (hnd_all x0 hx0)
         rcases hex_big with ⟨xb,hxb_mem,hxb_big⟩
         have hbrR_ne:B_tie.erase xb≠ 0:=by
           intro h0;have:=congrArg Multiset.card (cons_erase hxb_mem).symm;rw [h0,card_cons,card_zero] at this;clear * - this hB_c2;omega
         rcases exists_mem_of_ne_zero hbrR_ne with ⟨x2,hx2⟩
         have hadd:xb+(B_tie.erase xb).sum=B_tie.sum:=by
           have:=congrArg Multiset.sum (cons_erase hxb_mem).symm;rw [sum_cons] at this;exact this.symm
         have h2ge:=le_trans (hB_ge x2 (mem_of_mem_erase hx2)) (single_le_sum (fun _ _ => Nat.zero_le _) x2 hx2);rw [ha_eq1,one_mul] at hC_sum;clear * - hadd hxb_big h2ge hsum_eq hC_sum hgv4;omega

private lemma sl_H4_H1__bO {d p q s gw gv a1 b1 a2 b2 : ℕ}
   {B C Bp Cp p1B p1C p2B p2C B1f B2f C1f C2f:Multiset ℕ}
   (hgv4:4≤ gv) (hgv_lt:gv < gw) (hpq:p≤ q)
   (hB_eq:B=gw::ₘBp) (hC_eq:C=gv::ₘCp)
   (hBp_sp:Bp=(p1B+B1f)+(p2B+B2f)) (hCp_sp:Cp=(p1C+C1f)+(p2C+C2f))
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hpq_s:p+q+s=d)
   (hBp3:3≤ Bp.card) (hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ gw) (hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ gv)
   (hp1_card:p1B.card+p1C.card=2) (hp2_card:p2B.card+p2C.card=2)
   (hp1_le:a1::ₘb1::ₘ0≤ p1B+p1C) (hnd1:NoDivIn (Bp+Cp) a1 b1)
   (hp2_le:a2::ₘb2::ₘ0≤ p2B+p2C) (hnd2:NoDivIn (Bp+Cp) a2 b2)
   (hcov:(∃ a0 ∈ Bp,∀ x ∈ Bp.erase a0,∀ y ∈ Cp,¬ NoDivIn (Bp+Cp) x y) ∨
     (∃ c0 ∈ Cp,∀ x ∈ Bp,∀ y ∈ Cp.erase c0,¬ NoDivIn (Bp+Cp) x y))
   (hcards:(p1B+B1f).card+(p1C+C1f).card+1=p∧(p2B+B2f).card+(p2C+C2f).card+1=q)
   (hdiff:((p1C+C1f).sum : ℤ) - ((p1B+B1f).sum : ℤ)=(gw : ℤ) - (gv : ℤ)) :
   _p d p q s B C:=by
 have hB_ge3 : ∀ x ∈ Bp,3≤ x:=fun x hx => (hB_bd x hx).1;have hC_ge3 : ∀ y ∈ Cp,3≤ y:=fun y hy => (hC_bd y hy).1
 have hB_ge2 : ∀ x ∈ B,2≤ x:=fun x hx => by
   rw [hB_eq] at hx;rcases mem_cons.mp hx with rfl | hx;omega;have:=hB_ge3 x hx;omega
 have hC_ge2 : ∀ y ∈ C,2≤ y:=fun y hy => by
   rw [hC_eq] at hy;rcases mem_cons.mp hy with rfl | hy;omega;have:=hC_ge3 y hy;omega
 have hM3 : ∀ z ∈ Bp+Cp,3≤ z:=fun z hz => by
   rcases mem_add.mp hz with h | h;exact hB_ge3 z h;exact hC_ge3 z h
 set B1:=p1B+B1f;set B2:=p2B+B2f;set C1:=p1C+C1f;set C2:=p2C+C2f
 have hp1_in:a1::ₘb1::ₘ0≤ B1+C1:=le_trans hp1_le (by
   dsimp [B1,C1];rw [show p1B+B1f+(p1C+C1f)=(p1B+p1C)+(B1f+C1f) by abel];exact le_add_right _ _)
 have hp2_in:a2::ₘb2::ₘ0≤ B2+C2:=le_trans hp2_le (by
   dsimp [B2,C2];rw [show p2B+B2f+(p2C+C2f)=(p2B+p2C)+(B2f+C2f) by abel];exact le_add_right _ _)
 have hB2_sum_eq:B2.sum=C2.sum:=by
   have hb:=congrArg Multiset.sum (show B=gw::ₘ(B1+B2) by rw [hB_eq,hBp_sp])
   have hc:=congrArg Multiset.sum (show C=gv::ₘ(C1+C2) by rw [hC_eq,hCp_sp])
   rw [hB_sum,sum_cons,sum_add] at hb;rw [hC_sum,sum_cons,sum_add] at hc;clear * - hb hc hdiff;omega
 by_cases hcond:(∃ t ∈ B2+C2,t≤ gv - 2)∨(∃ c0,∀ y ∈ C2,y=c0)∨(∃ b0,b0≤ gv ∧ ∀ x ∈ B2,x=b0)
 · exact _at (by clear * - hgv4;omega) hgv_lt hB_eq hC_eq hBp_sp hCp_sp hB_sum hC_sum
     hpq_s (Or.inl hcards) hB_ge3 hC_ge3
     (fun x hx => (hB_bd x (by rw [hBp_sp];exact mem_add.mpr (Or.inr hx))).2)
     (fun y hy => (hC_bd y (by rw [hCp_sp];exact mem_add.mpr (Or.inr hy))).2)
     hp1_in hnd1 hp2_in hnd2 hdiff hcond
 · push Not at hcond;rcases hcond with ⟨hno_sm,hC2_nc,hB2_nc⟩
   have hB2_ge : ∀ x ∈ B2,gv - 1≤ x:=fun x hx => by have:=hno_sm x (mem_add.mpr (Or.inl hx));clear * - this;omega
   have hC2_rng : ∀ y ∈ C2,gv - 1≤ y∧y≤ gv:=fun y hy =>
     ⟨by have:=hno_sm y (mem_add.mpr (Or.inr hy));clear * - this;omega,
      (hC_bd y (by rw [hCp_sp];exact mem_add.mpr (Or.inr hy))).2⟩
   set a:=C2.count gv;set b:=C2.count (gv - 1)
   have ha1:1≤ a:=by
     by_contra h0;have ha0:a=0:=by clear * - h0;omega
     rcases hC2_nc (gv - 1) with ⟨y,hy,hne⟩;have h1:=hC2_rng y hy
     have hne_gv:y≠ gv:=fun h => by rw [h] at hy;have:=count_pos.mpr hy;clear * - this ha0;omega
     clear * - h1 hne hne_gv;omega
   have hb1:1≤ b:=by
     by_contra h0;have hb0:b=0:=by clear * - h0;omega
     rcases hC2_nc gv with ⟨y,hy,hne⟩;have h1:=hC2_rng y hy
     have hne_m1:y≠ gv - 1:=fun h => by rw [h] at hy;have:=count_pos.mpr hy;clear * - this hb0;omega
     clear * - h1 hne hne_m1;omega
   have hC2_eq:C2=Multiset.replicate a gv+Multiset.replicate b (gv - 1):=by
     ext y;conv_rhs => rw [count_add,count_replicate,count_replicate]
     by_cases h1:y=gv
     · rw [h1];simp [show gv - 1≠ gv by clear * - hgv4;omega,a]
     · by_cases h2:y=gv - 1
       · rw [h2];simp [show gv≠ gv - 1 by clear * - hgv4;omega,b]
       · simp only [Ne.symm h1,Ne.symm h2,↓reduceIte,add_zero]
         exact count_eq_zero.mpr (fun hy => by have:=hC2_rng y hy;clear * - this h1 h2;omega)
   have hgv_C2:gv ∈ C2:=by rw [hC2_eq];exact mem_add.mpr (Or.inl (mem_replicate.mpr ⟨by clear * - ha1;omega,rfl⟩))
   have hm1_C2:gv - 1 ∈ C2:=by rw [hC2_eq];exact mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by clear * - hb1;omega,rfl⟩))
   by_cases hB2_c2:2≤ B2.card
   · have hex_big : ∃ x ∈ B2,gv+1≤ x:=by
       by_contra h;push Not at h
       have hBle : ∀ x ∈ B2,x≤ gv:=fun x hx => by have:=h x hx;clear * - this;omega
       have hgvB:gv ∈ B2:=by
         by_contra hnot;rcases hB2_nc (gv - 1) (by clear * - hgv4;omega) with ⟨x,hx,hne⟩
         have h1:=hB2_ge x hx;have h2:=hBle x hx;have hne2:x≠ gv:=fun he => hnot (he ▸ hx);clear * - h1 h2 hne hne2;omega
       have hm1B:gv - 1 ∈ B2:=by
         by_contra hnot;rcases hB2_nc gv le_rfl with ⟨x,hx,hne⟩
         have h1:=hB2_ge x hx;have h2:=hBle x hx;have hne2:x≠ gv - 1:=fun he => hnot (he ▸ hx);clear * - h1 h2 hne hne2;omega
       have hnd:NoDivIn (Bp+Cp) gv (gv - 1):=_K hM3 (by clear * - hgv4;omega) (by clear * - hgv4;omega)
       have hnd':NoDivIn (Bp+Cp) (gv - 1) gv:=fun g hg ⟨h1,h2⟩ => hnd g hg ⟨h2,h1⟩;rcases hcov with ⟨a0,_,hcovB⟩ | ⟨c0,_,hcovC⟩
       · by_cases h1:gv=a0
         · exact hcovB (gv - 1) ((mem_erase_of_ne (by clear * - h1 hgv4;omega)).mpr (by rw [hBp_sp];exact mem_add.mpr (Or.inr hm1B)))
             gv (by rw [hCp_sp];exact mem_add.mpr (Or.inr hgv_C2)) hnd'
         · exact hcovB gv ((mem_erase_of_ne h1).mpr (by rw [hBp_sp];exact mem_add.mpr (Or.inr hgvB)))
             (gv - 1) (by rw [hCp_sp];exact mem_add.mpr (Or.inr hm1_C2)) hnd
       · by_cases h1:gv=c0
         · exact hcovC gv (by rw [hBp_sp];exact mem_add.mpr (Or.inr hgvB))
             (gv - 1) ((mem_erase_of_ne (by clear * - h1 hgv4;omega)).mpr (by rw [hCp_sp];exact mem_add.mpr (Or.inr hm1_C2))) hnd
         · exact hcovC (gv - 1) (by rw [hBp_sp];exact mem_add.mpr (Or.inr hm1B))
             gv ((mem_erase_of_ne h1).mpr (by rw [hCp_sp];exact mem_add.mpr (Or.inr hgv_C2))) hnd'
     rcases sl_H4_H1__bl hgv4 ha1 hb1 hB2_c2 (by rw [hBp_sp];exact le_add_left _ _)
       (by rw [hCp_sp];exact le_add_left _ _) hB2_ge hex_big hB_ge3 hC_ge3 hC2_eq hB2_sum_eq hcov with
       ⟨t,ht1,ht_le,ht2⟩
     set w2:=t+1;set v2:=t+1;set w1:=gw - w2;set v1:=gv - v2
     have hw1_ge:1≤ w1:=by dsimp [w1,w2];clear * - ht_le hgv_lt;omega
     have hv1_ge:1≤ v1:=by dsimp [v1,v2];clear * - ht_le;omega
     have hgw_eq:w1+w2=gw:=by dsimp [w1,w2];clear * - ht_le hgv_lt;omega
     have hgv_eq:v1+v2=gv:=by dsimp [v1,v2];clear * - ht_le;omega
     have hbal1:w1+B1.sum=v1+C1.sum:=by clear * - hgw_eq hgv_eq hdiff;omega
     have hB1_pos : ∀ x ∈ B1,0 < x:=fun x hx => by have:=hB_ge3 x (by rw [hBp_sp];exact mem_add.mpr (Or.inl hx));clear * - this;omega
     have hC1_pos : ∀ y ∈ C1,0 < y:=fun y hy => by have:=hC_ge3 y (by rw [hCp_sp];exact mem_add.mpr (Or.inl hy));clear * - this;omega
     have hB1_2 : ∀ x ∈ B1,2≤ x:=fun x hx => by have:=hB_ge3 x (by rw [hBp_sp];exact mem_add.mpr (Or.inl hx));clear * - this;omega
     have hC1_2 : ∀ y ∈ C1,2≤ y:=fun y hy => by have:=hC_ge3 y (by rw [hCp_sp];exact mem_add.mpr (Or.inl hy));clear * - this;omega
     have hB2_2 : ∀ x ∈ B2,2≤ x:=fun x hx => by have:=hB_ge3 x (by rw [hBp_sp];exact mem_add.mpr (Or.inr hx));clear * - this;omega
     have hC2_2 : ∀ y ∈ C2,2≤ y:=fun y hy => by have:=hC_ge3 y (by rw [hCp_sp];exact mem_add.mpr (Or.inr hy));clear * - this;omega
     have hT1_le:B1+C1≤ Bp+Cp:=by rw [hBp_sp,hCp_sp];exact add_le_add (le_add_right _ _) (le_add_right _ _)
     have ht1_mt:_b (w1+B1.sum) (w1::ₘB1) (v1::ₘC1) w1 v1:=by
       by_cases hB1_0:B1=0
       · rw [hB1_0] at hbal1 ⊢;simp only [sum_zero,add_zero] at hbal1 ⊢;exact _C hv1_ge hC1_pos hbal1.symm
       · by_cases hC1_0:C1=0
         · rw [hC1_0] at hbal1 ⊢;simp only [sum_zero,add_zero] at hbal1 ⊢;exact _X hbal1.symm (_ay (_C hw1_ge hB1_pos hbal1))
         · exact _G hw1_ge hv1_ge (by clear * - hgw_eq hgv_eq hgv_lt;omega)
             hB1_0 hC1_0 hB1_pos hC1_pos rfl hbal1.symm (_a6
               (mem_of_le hp1_in (mem_cons_self _ _))
               (mem_of_le hp1_in (mem_cons_of_mem (mem_cons_self _ _))) hT1_le hnd1 _)
     have hd_eq:(w1+B1.sum)+(B2.sum+t+1)=d:=by
       have hb:=congrArg Multiset.sum (show B=gw::ₘ(B1+B2) by rw [hB_eq,hBp_sp])
       rw [hB_sum,sum_cons,sum_add] at hb;clear * - hb hgw_eq;omega
     exact _ak (by rw [hgw_eq,hB_eq,hBp_sp]) (by rw [hgv_eq,hC_eq,hCp_sp])
       hd_eq hpq_s (Or.inl hcards)
       (_a4 hw1_ge hv1_ge hB1_2 hC1_2 rfl hbal1.symm)
       (_a4 (show 1≤ t+1 by clear * - ht1;omega) (show 1≤ t+1 by clear * - ht1;omega) hB2_2 hC2_2 (by clear * -;omega) (by clear * - hB2_sum_eq;omega))
       ht1_mt ht2
   ·
     have hB2_ne:B2≠ 0:=by
       intro h0;rw [h0,sum_zero,hC2_eq,sum_add,sum_replicate,sum_replicate,smul_eq_mul,smul_eq_mul] at hB2_sum_eq;have h1:1 * gv≤ a * gv:=Nat.mul_le_mul_right gv ha1;clear * - hB2_sum_eq h1 hgv4;omega
     have hB2_c1:B2.card=1:=by have:=card_pos.mpr hB2_ne;clear * - this hB2_c2;omega
     rcases card_eq_one.mp hB2_c1 with ⟨b0,hb0_eq⟩
     have hb0_val:b0=a * gv+b * (gv - 1):=by
       rw [hb0_eq,sum_singleton,hC2_eq,sum_add,sum_replicate,sum_replicate,smul_eq_mul,smul_eq_mul] at hB2_sum_eq;exact hB2_sum_eq
     have hb0_le_gw:b0≤ gw:=(hB_bd b0 (by rw [hBp_sp,hb0_eq];exact mem_add.mpr (Or.inr (mem_singleton_self b0)))).2
     have hB1_c2:2≤ B1.card:=by
       have:=congrArg Multiset.card hBp_sp;rw [card_add,hB2_c1] at this;clear * - this hBp3;omega
     have hB1_sum6:6≤ B1.sum:=by
       have:=Multiset.card_nsmul_le_sum (s:=B1) (a:=3) (fun x hx => hB_ge3 x (by rw [hBp_sp];exact mem_add.mpr (Or.inl hx)))
       rw [smul_eq_mul] at this;clear * - this hB1_c2;omega
     have hab_eq:a+b=q - 2:=by
       have hc2:C2.card=a+b:=by rw [hC2_eq,card_add,card_replicate,card_replicate]
       clear * - hc2 hB2_c1 hcards;omega
     have hC1_card_le:C1.card≤ q - 3:=by clear * - hcards hB1_c2 hpq;omega
     have hb_ge6:6≤ b:=by
       have hC1_le:C1.sum≤ C1.card * gv:=by
         have:=Multiset.sum_le_card_nsmul (s:=C1) (n:=gv) (fun y hy => (hC_bd y (by rw [hCp_sp];exact mem_add.mpr (Or.inl hy))).2)
         simpa [smul_eq_mul] using this
       have h1:C1.card * gv≤ (q - 3) * gv:=Nat.mul_le_mul_right gv hC1_card_le
       have h2:b0=(a+b) * gv - b:=by
         have hbg:b * (gv - 1)+b=b * gv:=by
           have:=Nat.mul_sub_left_distrib b gv 1;rw [mul_one] at this
           have hle:b≤ b * gv:=Nat.le_mul_of_pos_right b (by clear * - hgv4;omega)
           clear * - this hle;omega
         have hadd:(a+b) * gv=a * gv+b * gv:=by ring
         clear * - hb0_val hbg hadd;omega
       have h3:(a+b) * gv=(q - 3) * gv+gv:=by
         rw [hab_eq,show q - 2=(q - 3)+1 by clear * - hab_eq ha1 hb1;omega,add_mul,one_mul]
       clear * - hC1_le h1 h2 h3 hb0_le_gw hdiff hB1_sum6 hgv4;omega
     have hC1_gv_ge3:3≤ C1.count gv:=by
       by_contra hlt
       have hle2:C1.count gv≤ 2:=by clear * - hlt;omega
       have hC1_le:C1.sum≤ C1.card * (gv - 1)+C1.count gv:=by
         have hsp:C1=Multiset.replicate (C1.count gv) gv+C1.filter (· ≠ gv):=by
           ext y;conv_rhs => rw [count_add,count_replicate,Multiset.count_filter]
           by_cases hy:y=gv
           · simp [hy]
           · simp [hy,Ne.symm hy]
         have hfil_le:(C1.filter (· ≠ gv)).sum≤ (C1.filter (· ≠ gv)).card * (gv - 1):=by
           have:=Multiset.sum_le_card_nsmul (s:=C1.filter (· ≠ gv)) (n:=gv - 1) (fun y hy => by
             rcases Multiset.mem_filter.mp hy with ⟨hy1,hne⟩
             have hbd:=(hC_bd y (by rw [hCp_sp];exact mem_add.mpr (Or.inl hy1))).2
             clear * - hbd hne;omega)
           simpa [smul_eq_mul] using this
         have hsc:=congrArg Multiset.sum hsp;conv_rhs at hsc => rw [sum_add,sum_replicate,smul_eq_mul]
         have hcc:=congrArg Multiset.card hsp;conv_rhs at hcc => rw [card_add,card_replicate]
         have hmul:C1.count gv * gv=C1.count gv * (gv - 1)+C1.count gv:=by
           have h1:=Nat.mul_sub_left_distrib (C1.count gv) gv 1;rw [mul_one] at h1
           have h2:C1.count gv≤ C1.count gv * gv:=Nat.le_mul_of_pos_right _ (by clear * - hgv4;omega)
           clear * - h1 h2;omega
         have hadd:C1.card * (gv - 1)=C1.count gv * (gv - 1)+(C1.filter (· ≠ gv)).card * (gv - 1):=by rw [hcc,add_mul]
         clear * - hsc hfil_le hmul hadd;omega
       have h1:C1.card * (gv - 1)≤ (q - 3) * (gv - 1):=Nat.mul_le_mul_right (gv - 1) hC1_card_le
       have h2:b0=(q - 3) * (gv - 1)+(gv - 1)+a:=by
         have hma:a * gv=a * (gv - 1)+a:=by
           have:=Nat.mul_sub_left_distrib a gv 1;rw [mul_one] at this
           have hle:a≤ a * gv:=Nat.le_mul_of_pos_right a (by clear * - hgv4;omega)
           clear * - this hle;omega
         have hadd:(a+b) * (gv - 1)=a * (gv - 1)+b * (gv - 1):=by ring
         have hq:(a+b) * (gv - 1)=(q - 3) * (gv - 1)+(gv - 1):=by
           rw [hab_eq,show q - 2=(q - 3)+1 by clear * - hab_eq ha1 hb1;omega,add_mul,one_mul]
         clear * - hb0_val hma hadd hq;omega
       clear * - hC1_le h1 h2 hle2 hb0_le_gw hdiff hB1_sum6 ha1 hgv4;omega
     have hgv_C1f:gv ∈ C1f:=by
       have h1:C1.count gv=p1C.count gv+C1f.count gv:=count_add gv p1C C1f
       have hp1_le2:p1C.count gv≤ 2:=le_trans (Multiset.count_le_card gv p1C) (by clear * - hp1_card;omega)
       exact count_pos.mp (by clear * - h1 hp1_le2 hC1_gv_ge3;omega)
     have hm1_C2f:gv - 1 ∈ C2f:=by
       have h1:C2.count (gv - 1)=p2C.count (gv - 1)+C2f.count (gv - 1):=count_add (gv - 1) p2C C2f
       have h2:C2.count (gv - 1)=b:=by
         rw [hC2_eq,count_add,count_replicate,count_replicate]
         simp [show gv≠ gv - 1 by clear * - hgv4;omega]
       have hp2_le2:p2C.count (gv - 1)≤ 2:=le_trans (Multiset.count_le_card (gv - 1) p2C) (by clear * - hp2_card;omega)
       exact count_pos.mp (by clear * - h1 h2 hp2_le2 hb_ge6;omega)
     set C1':=p1C+((gv - 1)::ₘC1f.erase gv);set C2':=p2C+(gv::ₘC2f.erase (gv - 1))
     have hCp_sw:Cp=C1'+C2':=by
       conv_lhs => rw [hCp_sp]
       dsimp [C1,C2,C1',C2']
       conv_lhs => rw [← cons_erase hgv_C1f,← cons_erase hm1_C2f]
       simp only [← singleton_add];abel
     have hC1'_sum:C1'.sum+1=C1.sum:=by
       dsimp [C1,C1']
       have h1:C1f.sum=gv+(C1f.erase gv).sum:=by
         have:=congrArg Multiset.sum (cons_erase hgv_C1f).symm;rw [sum_cons] at this;exact this
       simp only [sum_add,sum_cons];clear * - h1 hgv4;omega
     have hgw_sub_gv:2≤ gw - gv:=by
       have h1:1 * gv≤ a * gv:=Nat.mul_le_mul_right gv ha1;have h2:6 * (gv - 1)≤ b * (gv - 1):=Nat.mul_le_mul_right (gv - 1) hb_ge6;clear * - hb0_val hb0_le_gw h1 h2 hgv4;omega
     have hvd:_O gw gv ((C1'.sum : ℤ) - (B1.sum : ℤ)):=by
       refine ⟨?_,?_,?_,?_⟩ <;> (clear * - hC1'_sum hdiff hgw_sub_gv hgv4;omega)
     have hcards':(B1.card+C1'.card+1=p∧B2.card+C2'.card+1=q) ∨
         (B1.card+C1'.card+1=q∧B2.card+C2'.card+1=p):=by
       have hc1:C1'.card=C1.card:=by
         dsimp [C1,C1'];rw [card_add,card_add,card_cons,card_erase_of_mem hgv_C1f,Nat.pred_eq_sub_one];have:=card_pos.mpr (_s hgv_C1f);clear * - this;omega
       have hc2:C2'.card=C2.card:=by
         dsimp [C2,C2'];rw [card_add,card_add,card_cons,card_erase_of_mem hm1_C2f,Nat.pred_eq_sub_one];have:=card_pos.mpr (_s hm1_C2f);clear * - this;omega
       exact Or.inl (by rw [hc1,hc2];exact hcards)
     have hT1'_le:B1+C1'≤ Bp+Cp:=by rw [hBp_sp,hCp_sw];exact add_le_add (le_add_right _ _) (le_add_right _ _)
     have hT2'_le:B2+C2'≤ Bp+Cp:=by rw [hBp_sp,hCp_sw];exact add_le_add (le_add_left _ _) (le_add_left _ _)
     have hp1_in':a1::ₘb1::ₘ0≤ B1+C1':=le_trans hp1_le (by
       dsimp [B1,C1'];rw [show p1B+B1f+(p1C+((gv - 1)::ₘC1f.erase gv))=(p1B+p1C)+(B1f+((gv - 1)::ₘC1f.erase gv)) by abel];exact le_add_right _ _)
     have hp2_in':a2::ₘb2::ₘ0≤ B2+C2':=le_trans hp2_le (by
       dsimp [B2,C2'];rw [show p2B+B2f+(p2C+(gv::ₘC2f.erase (gv - 1)))=(p2B+p2C)+(B2f+(gv::ₘC2f.erase (gv - 1))) by abel];exact le_add_right _ _)
     exact _ae (by clear * - hgv4;omega) (le_of_lt hgv_lt)
       (by rw [hB_eq,hBp_sp]) (by rw [hC_eq,hCp_sw]) hB_sum hC_sum hpq_s hcards' hB_ge2 hC_ge2 hvd
       (Or.inr (Or.inr (_a6 (mem_of_le hp1_in' (mem_cons_self _ _))
         (mem_of_le hp1_in' (mem_cons_of_mem (mem_cons_self _ _))) hT1'_le hnd1 _)))
       (Or.inr (Or.inr (_a6 (mem_of_le hp2_in' (mem_cons_self _ _))
         (mem_of_le hp2_in' (mem_cons_of_mem (mem_cons_self _ _))) hT2'_le hnd2 _)))

private lemma sl_H4_H1__bR {d p q s gw gv a1 b1 a2 b2 : ℕ}
   {B C Bp Cp p1B p1C p2B p2C B1f B2f C1f C2f:Multiset ℕ}
   (hgv4:4≤ gv) (hgv_lt:gv < gw)
   (hB_eq:B=gw::ₘBp) (hC_eq:C=gv::ₘCp)
   (hBp_sp:Bp=(p1B+B1f)+(p2B+B2f)) (hCp_sp:Cp=(p1C+C1f)+(p2C+C2f))
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hpq_s:p+q+s=d)
   (hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ gw) (hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ gv)
   (hp1_card:p1B.card+p1C.card=2)
   (hp1_le:a1::ₘb1::ₘ0≤ p1B+p1C) (hnd1:NoDivIn (Bp+Cp) a1 b1)
   (hp2_le:a2::ₘb2::ₘ0≤ p2B+p2C) (hnd2:NoDivIn (Bp+Cp) a2 b2)
   (hcov:(∃ a0 ∈ Bp,∀ x ∈ Bp.erase a0,∀ y ∈ Cp,¬ NoDivIn (Bp+Cp) x y) ∨
     (∃ c0 ∈ Cp,∀ x ∈ Bp,∀ y ∈ Cp.erase c0,¬ NoDivIn (Bp+Cp) x y))
   (hC2f_of_c1:(p1B+B1f).card=1→ (∀ y ∈ p1C+C1f,gv - 1≤ y)→ C2f≠ 0)
   (hcards:(p1B+B1f).card+(p1C+C1f).card+1=p∧(p2B+B2f).card+(p2C+C2f).card+1=q)
   (hbal:(p1C+C1f).sum=(p1B+B1f).sum) :
   _p d p q s B C:=by
 have hB_ge3 : ∀ x ∈ Bp,3≤ x:=fun x hx => (hB_bd x hx).1;have hC_ge3 : ∀ y ∈ Cp,3≤ y:=fun y hy => (hC_bd y hy).1
 have hB_ge2 : ∀ x ∈ B,2≤ x:=fun x hx => by
   rw [hB_eq] at hx;rcases mem_cons.mp hx with rfl | hx;clear * - hgv4 hgv_lt;omega;have:=hB_ge3 x hx;clear * - this;omega
 have hC_ge2 : ∀ y ∈ C,2≤ y:=fun y hy => by
   rw [hC_eq] at hy;rcases mem_cons.mp hy with rfl | hy;clear * - hgv4;omega;have:=hC_ge3 y hy;clear * - this;omega
 have hM3 : ∀ z ∈ Bp+Cp,3≤ z:=fun z hz => by
   rcases mem_add.mp hz with h | h;exact hB_ge3 z h;exact hC_ge3 z h
 set B1:=p1B+B1f;set B2:=p2B+B2f;set C1:=p1C+C1f;set C2:=p2C+C2f
 have hp1_in:a1::ₘb1::ₘ0≤ B1+C1:=le_trans hp1_le (by
   dsimp [B1,C1];rw [show p1B+B1f+(p1C+C1f)=(p1B+p1C)+(B1f+C1f) by abel];exact le_add_right _ _)
 have hp2_in:a2::ₘb2::ₘ0≤ B2+C2:=le_trans hp2_le (by
   dsimp [B2,C2];rw [show p2B+B2f+(p2C+C2f)=(p2B+p2C)+(B2f+C2f) by abel];exact le_add_right _ _)
 by_cases hcond:(∃ t ∈ B1+C1,t≤ gv - 2)∨(∃ c0,∀ y ∈ C1,y=c0)∨(∃ b0,b0≤ gv ∧ ∀ x ∈ B1,x=b0)
 · exact _bW (by clear * - hgv4;omega) hgv_lt hB_eq hC_eq hBp_sp hCp_sp hB_sum hC_sum
     hpq_s (Or.inl hcards) hB_ge3 hC_ge3
     (fun x hx => (hB_bd x (by rw [hBp_sp];exact mem_add.mpr (Or.inl hx))).2)
     (fun y hy => (hC_bd y (by rw [hCp_sp];exact mem_add.mpr (Or.inl hy))).2)
     hp1_in hnd1 hp2_in hnd2 hbal hcond
 · push Not at hcond;rcases hcond with ⟨hno_sm,hC1_nc,hB1_nc⟩
   have hB1_ge : ∀ x ∈ B1,gv - 1≤ x:=fun x hx => by have:=hno_sm x (mem_add.mpr (Or.inl hx));clear * - this;omega
   have hC1_rng : ∀ y ∈ C1,gv - 1≤ y∧y≤ gv:=fun y hy =>
     ⟨by have:=hno_sm y (mem_add.mpr (Or.inr hy));clear * - this;omega,
      (hC_bd y (by rw [hCp_sp];exact mem_add.mpr (Or.inl hy))).2⟩
   set a:=C1.count gv;set b:=C1.count (gv - 1)
   have ha1:1≤ a:=by
     by_contra h0;have ha0:a=0:=by clear * - h0;omega
     rcases hC1_nc (gv - 1) with ⟨y,hy,hne⟩;have h1:=hC1_rng y hy
     have hne_gv:y≠ gv:=fun h => by rw [h] at hy;have:=count_pos.mpr hy;clear * - this ha0;omega
     clear * - h1 hne hne_gv;omega
   have hb1:1≤ b:=by
     by_contra h0;have hb0:b=0:=by clear * - h0;omega
     rcases hC1_nc gv with ⟨y,hy,hne⟩;have h1:=hC1_rng y hy
     have hne_m1:y≠ gv - 1:=fun h => by rw [h] at hy;have:=count_pos.mpr hy;clear * - this hb0;omega
     clear * - h1 hne hne_m1;omega
   have hC1_eq:C1=Multiset.replicate a gv+Multiset.replicate b (gv - 1):=by
     ext y;conv_rhs => rw [count_add,count_replicate,count_replicate]
     by_cases h1:y=gv
     · rw [h1];simp [show gv - 1≠ gv by clear * - hgv4;omega,a]
     · by_cases h2:y=gv - 1
       · rw [h2];simp [show gv≠ gv - 1 by clear * - hgv4;omega,b]
       · simp only [Ne.symm h1,Ne.symm h2,↓reduceIte,add_zero]
         exact count_eq_zero.mpr (fun hy => by have:=hC1_rng y hy;clear * - this h1 h2;omega)
   have hgv_C1:gv ∈ C1:=by rw [hC1_eq];exact mem_add.mpr (Or.inl (mem_replicate.mpr ⟨by clear * - ha1;omega,rfl⟩))
   have hm1_C1:gv - 1 ∈ C1:=by rw [hC1_eq];exact mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by clear * - hb1;omega,rfl⟩))
   by_cases hB1_c2:2≤ B1.card
   · have hex_big : ∃ x ∈ B1,gv+1≤ x:=by
       by_contra h;push Not at h
       have hBle : ∀ x ∈ B1,x≤ gv:=fun x hx => by have:=h x hx;clear * - this;omega
       have hgvB:gv ∈ B1:=by
         by_contra hnot;rcases hB1_nc (gv - 1) (by clear * - hgv4;omega) with ⟨x,hx,hne⟩
         have h1:=hB1_ge x hx;have h2:=hBle x hx;have hne2:x≠ gv:=fun he => hnot (he ▸ hx);clear * - h1 h2 hne hne2;omega
       have hm1B:gv - 1 ∈ B1:=by
         by_contra hnot;rcases hB1_nc gv le_rfl with ⟨x,hx,hne⟩
         have h1:=hB1_ge x hx;have h2:=hBle x hx;have hne2:x≠ gv - 1:=fun he => hnot (he ▸ hx);clear * - h1 h2 hne hne2;omega
       have hnd:NoDivIn (Bp+Cp) gv (gv - 1):=_K hM3 (by clear * - hgv4;omega) (by clear * - hgv4;omega)
       have hnd':NoDivIn (Bp+Cp) (gv - 1) gv:=fun g hg ⟨h1,h2⟩ => hnd g hg ⟨h2,h1⟩;rcases hcov with ⟨a0,_,hcovB⟩ | ⟨c0,_,hcovC⟩
       · by_cases h1:gv=a0
         · exact hcovB (gv - 1) ((mem_erase_of_ne (by clear * - h1 hgv4;omega)).mpr (by rw [hBp_sp];exact mem_add.mpr (Or.inl hm1B)))
             gv (by rw [hCp_sp];exact mem_add.mpr (Or.inl hgv_C1)) hnd'
         · exact hcovB gv ((mem_erase_of_ne h1).mpr (by rw [hBp_sp];exact mem_add.mpr (Or.inl hgvB)))
             (gv - 1) (by rw [hCp_sp];exact mem_add.mpr (Or.inl hm1_C1)) hnd
       · by_cases h1:gv=c0
         · exact hcovC gv (by rw [hBp_sp];exact mem_add.mpr (Or.inl hgvB))
             (gv - 1) ((mem_erase_of_ne (by clear * - h1 hgv4;omega)).mpr (by rw [hCp_sp];exact mem_add.mpr (Or.inl hm1_C1))) hnd
         · exact hcovC (gv - 1) (by rw [hBp_sp];exact mem_add.mpr (Or.inl hm1B))
             gv ((mem_erase_of_ne h1).mpr (by rw [hCp_sp];exact mem_add.mpr (Or.inl hgv_C1))) hnd'
     rcases sl_H4_H1__bl hgv4 ha1 hb1 hB1_c2 (by rw [hBp_sp];exact le_add_right _ _)
       (by rw [hCp_sp];exact le_add_right _ _) hB1_ge hex_big hB_ge3 hC_ge3 hC1_eq hbal.symm hcov with
       ⟨t,ht1,ht_le,ht1_mt⟩
     set w1:=t+1;set v1:=t+1;set w2:=gw - w1;set v2:=gv - v1
     have hw2_ge:1≤ w2:=by dsimp [w2,w1];clear * - ht_le hgv_lt;omega
     have hv2_ge:1≤ v2:=by dsimp [v2,v1];clear * - ht_le;omega
     have hgw_eq:w1+w2=gw:=by dsimp [w2,w1];clear * - ht_le hgv_lt;omega
     have hgv_eq:v1+v2=gv:=by dsimp [v2,v1];clear * - ht_le;omega
     have hbal2:w2+B2.sum=v2+C2.sum:=by
       have hb:=congrArg Multiset.sum (show B=gw::ₘ(B1+B2) by rw [hB_eq,hBp_sp])
       have hc:=congrArg Multiset.sum (show C=gv::ₘ(C1+C2) by rw [hC_eq,hCp_sp])
       rw [hB_sum,sum_cons,sum_add] at hb;rw [hC_sum,sum_cons,sum_add] at hc;clear * - hb hc hbal hgw_eq hgv_eq;omega
     have hB2_pos : ∀ x ∈ B2,0 < x:=fun x hx => by have:=hB_ge3 x (by rw [hBp_sp];exact mem_add.mpr (Or.inr hx));clear * - this;omega
     have hC2_pos : ∀ y ∈ C2,0 < y:=fun y hy => by have:=hC_ge3 y (by rw [hCp_sp];exact mem_add.mpr (Or.inr hy));clear * - this;omega
     have hB1_2 : ∀ x ∈ B1,2≤ x:=fun x hx => by have:=hB_ge3 x (by rw [hBp_sp];exact mem_add.mpr (Or.inl hx));clear * - this;omega
     have hC1_2 : ∀ y ∈ C1,2≤ y:=fun y hy => by have:=hC_ge3 y (by rw [hCp_sp];exact mem_add.mpr (Or.inl hy));clear * - this;omega
     have hB2_2 : ∀ x ∈ B2,2≤ x:=fun x hx => by have:=hB_ge3 x (by rw [hBp_sp];exact mem_add.mpr (Or.inr hx));clear * - this;omega
     have hC2_2 : ∀ y ∈ C2,2≤ y:=fun y hy => by have:=hC_ge3 y (by rw [hCp_sp];exact mem_add.mpr (Or.inr hy));clear * - this;omega
     have hT2_le:B2+C2≤ Bp+Cp:=by rw [hBp_sp,hCp_sp];exact add_le_add (le_add_left _ _) (le_add_left _ _)
     have ht2_mt:_b (w2+B2.sum) (w2::ₘB2) (v2::ₘC2) w2 v2:=by
       by_cases hB2_0:B2=0
       · rw [hB2_0] at hbal2 ⊢;simp only [sum_zero,add_zero] at hbal2 ⊢;exact _C hv2_ge hC2_pos hbal2.symm
       · by_cases hC2_0:C2=0
         · rw [hC2_0] at hbal2 ⊢;simp only [sum_zero,add_zero] at hbal2 ⊢;exact _X hbal2.symm (_ay (_C hw2_ge hB2_pos hbal2))
         · exact _G hw2_ge hv2_ge (by clear * - hgw_eq hgv_eq hgv_lt;omega)
             hB2_0 hC2_0 hB2_pos hC2_pos rfl hbal2.symm (_a6
               (mem_of_le hp2_in (mem_cons_self _ _))
               (mem_of_le hp2_in (mem_cons_of_mem (mem_cons_self _ _))) hT2_le hnd2 _)
     have hd_eq:(B1.sum+t+1)+(w2+B2.sum)=d:=by
       have hb:=congrArg Multiset.sum (show B=gw::ₘ(B1+B2) by rw [hB_eq,hBp_sp])
       rw [hB_sum,sum_cons,sum_add] at hb;clear * - hb hgw_eq;omega
     exact _ak (by rw [hgw_eq,hB_eq,hBp_sp]) (by rw [hgv_eq,hC_eq,hCp_sp])
       hd_eq hpq_s (Or.inl hcards)
       (_a4 (show 1≤ t+1 by clear * - ht1;omega) (show 1≤ t+1 by clear * - ht1;omega) hB1_2 hC1_2 (by clear * -;omega) (by clear * - hbal;omega))
       (_a4 hw2_ge hv2_ge hB2_2 hC2_2 rfl hbal2.symm) ht1_mt ht2_mt
   ·
     have hB1_ne:B1≠ 0:=by
       intro h0;rw [h0,sum_zero,hC1_eq,sum_add,sum_replicate,sum_replicate,smul_eq_mul,smul_eq_mul] at hbal;have h1:1 * gv≤ a * gv:=Nat.mul_le_mul_right gv ha1;clear * - hbal h1 hgv4;omega
     have hB1_c1:B1.card=1:=by have:=card_pos.mpr hB1_ne;clear * - this hB1_c2;omega
     rcases card_eq_one.mp hB1_c1 with ⟨b0,hb0_eq⟩
     have hb0_val:b0=a * gv+b * (gv - 1):=by
       rw [hb0_eq,sum_singleton,hC1_eq,sum_add,sum_replicate,sum_replicate,smul_eq_mul,smul_eq_mul] at hbal;exact hbal.symm
     have hb0_le_gw:b0≤ gw:=(hB_bd b0 (by rw [hBp_sp,hb0_eq];exact mem_add.mpr (Or.inl (mem_singleton_self b0)))).2
     have hgw_sub_gv:gv - 1≤ gw - gv:=by
       have h1:1 * gv≤ a * gv:=Nat.mul_le_mul_right gv ha1;have h2:1 * (gv - 1)≤ b * (gv - 1):=Nat.mul_le_mul_right (gv - 1) hb1;clear * - hb0_val hb0_le_gw h1 h2 hgv4;omega
     have hC2f_ne:C2f≠ 0:=hC2f_of_c1 hB1_c1 (fun y hy => (hC1_rng y hy).1);rcases exists_mem_of_ne_zero hC2f_ne with ⟨y2,hy2_C2f⟩
     have hy2_bd:3≤ y2∧y2≤ gv:=hC_bd y2 (by rw [hCp_sp];exact mem_add.mpr (Or.inr (mem_add.mpr (Or.inr hy2_C2f))))
     have hdo_swap : ∀ (y1 : ℕ),y1 ∈ C1→ _O gw gv ((y2 : ℤ) - (y1 : ℤ)) →
         (Int.natAbs ((y2 : ℤ) - (y1 : ℤ))=1 ∨
           ∃ r1 r2,r1 ∈ B1+(y2::ₘC1.erase y1)∧r2 ∈ B1+(y2::ₘC1.erase y1) ∧
             NoDivIn (B1+(y2::ₘC1.erase y1)) r1 r2)→ _p d p q s B C:=by
       intro y1 hy1_C1 hvd ht1_ok;set C1':=y2::ₘC1.erase y1;set C2':=p2C+(y1::ₘC2f.erase y2)
       have hCp_sw:Cp=C1'+C2':=by
         conv_lhs => rw [hCp_sp]
         dsimp [C2,C1',C2']
         conv_lhs => rw [← cons_erase hy1_C1,← cons_erase hy2_C2f]
         simp only [← singleton_add];abel
       have hdelta':(C1'.sum : ℤ) - (B1.sum : ℤ)=(y2 : ℤ) - (y1 : ℤ):=by
         have h1:C1.sum=y1+(C1.erase y1).sum:=by
           have:=congrArg Multiset.sum (cons_erase hy1_C1).symm;rw [sum_cons] at this;exact this
         dsimp [C1'];rw [sum_cons];clear * - h1 hbal;omega
       have hcards':(B1.card+C1'.card+1=p∧B2.card+C2'.card+1=q) ∨
           (B1.card+C1'.card+1=q∧B2.card+C2'.card+1=p):=by
         have hc1:C1'.card=C1.card:=by
           dsimp [C1'];rw [card_cons,card_erase_of_mem hy1_C1,Nat.pred_eq_sub_one];have:=card_pos.mpr (_s hy1_C1);clear * - this;omega
         have hc2:C2'.card=C2.card:=by
           dsimp [C2,C2'];rw [card_add,card_add,card_cons,card_erase_of_mem hy2_C2f,Nat.pred_eq_sub_one];have:=card_pos.mpr (_s hy2_C2f);clear * - this;omega
         exact Or.inl (by rw [hc1,hc2];exact hcards)
       have hT2'_le:B2+C2'≤ Bp+Cp:=by rw [hBp_sp,hCp_sw];exact add_le_add (le_add_left _ _) (le_add_left _ _)
       have hp2_in':a2::ₘb2::ₘ0≤ B2+C2':=le_trans hp2_le (by
         dsimp [B2,C2'];rw [show p2B+B2f+(p2C+(y1::ₘC2f.erase y2))=(p2B+p2C)+(B2f+(y1::ₘC2f.erase y2)) by abel];exact le_add_right _ _)
       refine _ae (by clear * - hgv4;omega) (le_of_lt hgv_lt)
         (by rw [hB_eq,hBp_sp]) (by rw [hC_eq,hCp_sw]) hB_sum hC_sum hpq_s hcards' hB_ge2 hC_ge2
         (by rwa [hdelta']) ?_
         (Or.inr (Or.inr (_a6 (mem_of_le hp2_in' (mem_cons_self _ _))
           (mem_of_le hp2_in' (mem_cons_of_mem (mem_cons_self _ _))) hT2'_le hnd2 _)))
       rcases ht1_ok with h1 | ⟨r1,r2,hr1,hr2,hnd_r⟩
       · right;right;intro hmem;set g:=(Int.natAbs ((C1'.sum : ℤ) - (B1.sum : ℤ))::ₘ(B1+C1')).gcd
         have hgd:g ∣ 1:=by rw [← h1,← hdelta'];exact gcd_dvd (mem_cons_self _ _)
         have hg3:3≤ g:=by
           rcases mem_add.mp hmem with h | h
           · exact hB_ge3 g (by rw [hBp_sp];exact mem_add.mpr (Or.inl h))
           · exact hC_ge3 g (by rw [hCp_sw];exact mem_add.mpr (Or.inl h))
         have:=Nat.le_of_dvd Nat.one_pos hgd;clear * - this hg3;omega
       · right;right;intro hmem;exact hnd_r _ hmem ⟨gcd_dvd (mem_cons_of_mem hr1),gcd_dvd (mem_cons_of_mem hr2)⟩
     by_cases hy2_gv:y2=gv
     · exact hdo_swap (gv - 1) hm1_C1 ⟨by clear * - hy2_gv hgv4;omega,by clear * - hy2_gv hgv4 hgv_lt;omega,
         by clear * - hy2_gv hgv4 hgw_sub_gv;omega,by clear * - hy2_gv hgv4 hgw_sub_gv;omega⟩
         (Or.inl (by clear * - hy2_gv hgv4;omega))
     · by_cases hy2_m1:y2=gv - 1
       · exact hdo_swap gv hgv_C1 ⟨by clear * - hy2_m1 hgv4;omega,by clear * - hy2_m1 hgv4 hgv_lt;omega,
           by clear * - hy2_m1 hgv4 hgw_sub_gv;omega,by clear * - hy2_m1 hgv4 hgw_sub_gv;omega⟩
           (Or.inl (by clear * - hy2_m1 hgv4;omega))
       · have hy2_le_m2:y2≤ gv - 2:=by clear * - hy2_bd hy2_gv hy2_m1;omega
         by_cases hC1f_ne:C1f≠ 0
         · rcases exists_mem_of_ne_zero hC1f_ne with ⟨y1,hy1_C1f⟩;have hy1_C1:y1 ∈ C1:=mem_add.mpr (Or.inr hy1_C1f);have hy1_rng:=hC1_rng y1 hy1_C1
           have hp1_keep:a1::ₘb1::ₘ0≤ B1+(y2::ₘC1.erase y1):=by
             have:p1B+p1C≤ B1+(y2::ₘC1.erase y1):=by
               dsimp [B1,C1];rw [erase_add_right_pos p1C hy1_C1f]
               rw [show p1B+B1f+(y2::ₘ(p1C+C1f.erase y1))=(p1B+p1C)+(B1f+(y2::ₘC1f.erase y1)) by simp only [← singleton_add];abel]
               exact le_add_right _ _
             exact le_trans hp1_le this
           have hT1'_le_M:B1+(y2::ₘC1.erase y1)≤ Bp+Cp:=by
             have hCp_sw:Cp=(y2::ₘC1.erase y1)+(p2C+(y1::ₘC2f.erase y2)):=by
               conv_lhs => rw [hCp_sp]
               dsimp [C2]
               conv_lhs => rw [← cons_erase hy1_C1,← cons_erase hy2_C2f]
               simp only [← singleton_add];abel
             rw [hBp_sp,hCp_sw];exact add_le_add (le_add_right _ _) (le_add_right _ _)
           exact hdo_swap y1 hy1_C1 ⟨by clear * - hy1_rng hy2_bd hy2_le_m2 hgv4;omega,
             by clear * - hy1_rng hy2_bd hy2_le_m2 hgv4 hgv_lt;omega,
             by clear * - hy1_rng hy2_bd hy2_le_m2 hgv4;omega,
             by clear * - hy1_rng hy2_bd hy2_le_m2 hgv4 hgw_sub_gv;omega⟩
             (Or.inr ⟨a1,b1,mem_of_le hp1_keep (mem_cons_self _ _),
               mem_of_le hp1_keep (mem_cons_of_mem (mem_cons_self _ _)),
               fun g hg => hnd1 g (mem_of_le hT1'_le_M hg)⟩)
         · push Not at hC1f_ne
           have hC1_le2:C1.card≤ 2:=by dsimp [C1];rw [hC1f_ne,add_zero];clear * - hp1_card;omega
           have hC1_ab:C1.card=a+b:=by rw [hC1_eq];simp
           have ha_eq1:a=1:=by clear * - hC1_ab hC1_le2 ha1 hb1;omega
           have hb_eq1:b=1:=by clear * - hC1_ab hC1_le2 ha1 hb1;omega
           have hb0_2gv:b0=2 * gv - 1:=by rw [hb0_val,ha_eq1,hb_eq1,one_mul,one_mul];clear * - hgv4;omega
           have hgv_in_er:gv ∈ C1.erase (gv - 1):=(mem_erase_of_ne (by clear * - hgv4;omega)).mpr hgv_C1
           refine hdo_swap (gv - 1) hm1_C1 ⟨by clear * - hy2_bd hy2_le_m2 hgv4;omega,
             by clear * - hy2_bd hy2_le_m2 hgv4 hgv_lt;omega,
             by clear * - hy2_bd hy2_le_m2 hgv4;omega,
             by clear * - hy2_bd hy2_le_m2 hgv4 hgw_sub_gv;omega⟩
             (Or.inr ⟨b0,gv,mem_add.mpr (Or.inl (by rw [hb0_eq];exact mem_singleton_self b0)),
               mem_add.mpr (Or.inr (mem_cons_of_mem hgv_in_er)),fun g hg ⟨hgb0,hggv⟩ => ?_⟩)
           have hCp_sw:Cp=(y2::ₘC1.erase (gv - 1))+(p2C+((gv - 1)::ₘC2f.erase y2)):=by
             conv_lhs => rw [hCp_sp]
             dsimp [C2]
             conv_lhs => rw [← cons_erase hm1_C1,← cons_erase hy2_C2f]
             simp only [← singleton_add];abel
           have hg3:3≤ g:=by
             rcases mem_add.mp hg with h | h
             · exact hB_ge3 g (by rw [hBp_sp];exact mem_add.mpr (Or.inl h))
             · exact hC_ge3 g (by rw [hCp_sw];exact mem_add.mpr (Or.inl h))
           have hg1:g ∣ 1:=by
             have:=Nat.dvd_sub (dvd_mul_of_dvd_right hggv 2) hgb0
             rwa [show 2 * gv - b0=1 by clear * - hb0_2gv hgv4;omega] at this
           have:=Nat.le_of_dvd Nat.one_pos hg1;clear * - this hg3;omega

private lemma sl_H4_H1__cb {d p q s gw gv a1 b1 a2 b2 : ℕ}
   {B C Bp Cp p1B p1C p2B p2C LbM LcM:Multiset ℕ}
   (hgv4:4≤ gv) (hgv_lt:gv < gw) (hp4:4≤ p) (hpq:p≤ q)
   (hB_eq:B=gw::ₘBp) (hC_eq:C=gv::ₘCp)
   (hBp_eq:Bp=p1B+p2B+LbM) (hCp_eq:Cp=p1C+p2C+LcM)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hpq_s:p+q+s=d)
   (hBC_pq:B.card+C.card=p+q) (hBp3:3≤ Bp.card)
   (hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ gw) (hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ gv)
   (hp1_card:p1B.card+p1C.card=2) (hp2_card:p2B.card+p2C.card=2)
   (hp1_le:a1::ₘb1::ₘ0≤ p1B+p1C) (hnd1:NoDivIn (Bp+Cp) a1 b1)
   (hp2_le:a2::ₘb2::ₘ0≤ p2B+p2C) (hnd2:NoDivIn (Bp+Cp) a2 b2)
   (hcov:(∃ a0 ∈ Bp,∀ x ∈ Bp.erase a0,∀ y ∈ Cp,¬ NoDivIn (Bp+Cp) x y) ∨
     (∃ c0 ∈ Cp,∀ x ∈ Bp,∀ y ∈ Cp.erase c0,¬ NoDivIn (Bp+Cp) x y))
   (hB1_c1_C2f : ∀ B1f B2f C1f C2f:Multiset ℕ,
     LbM=B1f+B2f→ LcM=C1f+C2f→ (p1B+B1f).card=1 →
     (∀ y ∈ p1C+C1f,gv - 1≤ y)→ (p1C+C1f).sum=(p1B+B1f).sum→ C2f≠ 0)
   (hL_hi:(p1C.sum+_f (LcM.sort (· ≤ ·)) (p - 3 - min (p - 3) LbM.card) : ℤ) -
     (p1B.sum+_d (LbM.sort (· ≤ ·)) (min (p - 3) LbM.card) : ℤ)≤ (gw : ℤ) - 2)
   (hU_lo : -((gv : ℤ) - 2)≤ (p1C.sum+_d (LcM.sort (· ≤ ·)) (p - 3 - (p - 3 - min (p - 3) LcM.card)) : ℤ) -
     (p1B.sum+_f (LbM.sort (· ≤ ·)) (p - 3 - min (p - 3) LcM.card) : ℤ))
   (hrigid_S2 : ∀ k (hk1:p - 3 - min (p - 3) LcM.card≤ k) (hk2:k < min (p - 3) LbM.card),gw≤ gv+1 →
     (gw : ℤ) - 1≤ (p1C.sum+_f (LcM.sort (· ≤ ·)) (p - 3 - k) : ℤ) -
       (p1B.sum+_d (LbM.sort (· ≤ ·)) k : ℤ) →
     (p1C.sum+_d (LcM.sort (· ≤ ·)) (p - 3 - (k+1)) : ℤ) -
       (p1B.sum+_f (LbM.sort (· ≤ ·)) (k+1) : ℤ)≤ -((gv : ℤ) - 1) →
     ¬ (((LcM.sort (· ≤ ·))[0]'(by rw [length_sort];have:=lt_of_lt_of_le hk2 (Nat.min_le_left _ _);clear * - this hk1;omega) : ℤ) ≤
       (gw : ℤ)+((p1C.sum+_f (LcM.sort (· ≤ ·)) (p - 3 - k) : ℤ) - (p1B.sum+_d (LbM.sort (· ≤ ·)) k : ℤ) - (gw : ℤ)) - 1 ∧
       ((LbM.sort (· ≤ ·))[0]'(by rw [length_sort];have:=lt_of_lt_of_le hk2 (Nat.min_le_right _ _);clear * - this;omega) : ℤ) ≠
       (gv : ℤ)+((p1C.sum+_f (LcM.sort (· ≤ ·)) (p - 3 - k) : ℤ) - (p1B.sum+_d (LbM.sort (· ≤ ·)) k : ℤ) - (gw : ℤ))) →
     ¬ (((LcM.sort (· ≤ ·))[0]'(by rw [length_sort];have:=lt_of_lt_of_le hk2 (Nat.min_le_left _ _);clear * - this hk1;omega) : ℤ) ≤
       (gw : ℤ)+(-((p1C.sum+_d (LcM.sort (· ≤ ·)) (p - 3 - (k+1)) : ℤ) - (p1B.sum+_f (LbM.sort (· ≤ ·)) (k+1) : ℤ)) - (gv : ℤ)) - 1 ∧
       ((LbM.sort (· ≤ ·))[0]'(by rw [length_sort];have:=lt_of_lt_of_le hk2 (Nat.min_le_right _ _);clear * - this;omega) : ℤ) ≠
       (gv : ℤ)+(-((p1C.sum+_d (LcM.sort (· ≤ ·)) (p - 3 - (k+1)) : ℤ) - (p1B.sum+_f (LbM.sort (· ≤ ·)) (k+1) : ℤ)) - (gv : ℤ))) →
     _p d p q s B C) :
   _p d p q s B C:=by
 have hB_ge3 : ∀ x ∈ Bp,3≤ x:=fun x hx => (hB_bd x hx).1;have hC_ge3 : ∀ y ∈ Cp,3≤ y:=fun y hy => (hC_bd y hy).1
 have hLb_bd : ∀ x ∈ LbM,3≤ x∧x≤ gw:=fun x hx => hB_bd x (by rw [hBp_eq];exact mem_add.mpr (Or.inr hx))
 have hLc_bd : ∀ y ∈ LcM,3≤ y∧y≤ gv:=fun y hy => hC_bd y (by rw [hCp_eq];exact mem_add.mpr (Or.inr hy))
 have hcard_tot:LbM.card+LcM.card+6=p+q:=by
   have hb:=congrArg Multiset.card (show B=gw::ₘ(p1B+p2B+LbM) by rw [hB_eq,hBp_eq])
   have hc:=congrArg Multiset.card (show C=gv::ₘ(p1C+p2C+LcM) by rw [hC_eq,hCp_eq])
   simp only [card_cons,card_add] at hb hc;clear * - hb hc hBC_pq hp1_card hp2_card;omega
 set k_lo:=p - 3 - min (p - 3) LcM.card;set k_hi:=min (p - 3) LbM.card
 have hk_lohi:k_lo≤ k_hi:=by dsimp [k_lo,k_hi];clear * - hcard_tot hp4 hpq;omega
 rcases _c0 hk_lohi
   (fun k => (p1C.sum+_f (LcM.sort (· ≤ ·)) (p - 3 - k) : ℤ) -
     (p1B.sum+_d (LbM.sort (· ≤ ·)) k : ℤ)≤ (gw : ℤ) - 2)
   (fun k => -((gv : ℤ) - 2)≤ (p1C.sum+_d (LcM.sort (· ≤ ·)) (p - 3 - k) : ℤ) -
     (p1B.sum+_f (LbM.sort (· ≤ ·)) k : ℤ)) hL_hi hU_lo with
   ⟨k,hk1,hk2,hLk,hUk⟩ | ⟨k,hk1,hk2,hL_gt,hU_lt⟩
 · refine _by (by clear * - hgv4;omega) (le_of_lt hgv_lt) hp4 hpq (Or.inl rfl)
     hB_eq hC_eq hBp_eq hCp_eq hB_sum hC_sum hpq_s hBC_pq hB_ge3 hC_ge3 hLb_bd hLc_bd
     hp1_card hp2_card hp1_le hnd1 hp2_le hnd2
     (le_trans hk2 (Nat.min_le_right _ _)) (by dsimp [k_lo] at hk1;clear * - hk1;omega)
     (le_trans hk2 (Nat.min_le_left _ _)) hLk hUk ?_ ?_
   · intro B1f B2f C1f C2f hLb_sp hLc_sp hB1c hC1c _ hdiff
     have hBp_sp:Bp=(p1B+B1f)+(p2B+B2f):=by rw [hBp_eq,hLb_sp];abel
     have hCp_sp:Cp=(p1C+C1f)+(p2C+C2f):=by rw [hCp_eq,hLc_sp];abel
     have hcards:(p1B+B1f).card+(p1C+C1f).card+1=p∧(p2B+B2f).card+(p2C+C2f).card+1=q:=by
       have h1:(p1B+B1f).card+(p1C+C1f).card+1=p:=by
         simp only [card_add,hB1c,hC1c];have hkf:k≤ p - 3:=le_trans hk2 (Nat.min_le_left _ _);clear * - hp1_card hkf hp4;omega
       have htot:(p1B+B1f).card+(p1C+C1f).card+1+((p2B+B2f).card+(p2C+C2f).card+1)=p+q:=by
         have hb:=congrArg Multiset.card (show B=gw::ₘ((p1B+B1f)+(p2B+B2f)) by rw [hB_eq,hBp_sp])
         have hc:=congrArg Multiset.card (show C=gv::ₘ((p1C+C1f)+(p2C+C2f)) by rw [hC_eq,hCp_sp])
         simp only [card_cons,card_add] at hb hc ⊢;clear * - hb hc hBC_pq;omega
       exact ⟨h1,by clear * - h1 htot;omega⟩
     exact sl_H4_H1__bO hgv4 hgv_lt hpq hB_eq hC_eq hBp_sp hCp_sp hB_sum hC_sum hpq_s
       hBp3 hB_bd hC_bd hp1_card hp2_card hp1_le hnd1 hp2_le hnd2 hcov hcards hdiff
   · intro B1f B2f C1f C2f hLb_sp hLc_sp hB1c hC1c hbal
     have hBp_sp:Bp=(p1B+B1f)+(p2B+B2f):=by rw [hBp_eq,hLb_sp];abel
     have hCp_sp:Cp=(p1C+C1f)+(p2C+C2f):=by rw [hCp_eq,hLc_sp];abel
     have hcards:(p1B+B1f).card+(p1C+C1f).card+1=p∧(p2B+B2f).card+(p2C+C2f).card+1=q:=by
       have h1:(p1B+B1f).card+(p1C+C1f).card+1=p:=by
         simp only [card_add,hB1c,hC1c];have hkf:k≤ p - 3:=le_trans hk2 (Nat.min_le_left _ _);clear * - hp1_card hkf hp4;omega
       have htot:(p1B+B1f).card+(p1C+C1f).card+1+((p2B+B2f).card+(p2C+C2f).card+1)=p+q:=by
         have hb:=congrArg Multiset.card (show B=gw::ₘ((p1B+B1f)+(p2B+B2f)) by rw [hB_eq,hBp_sp])
         have hc:=congrArg Multiset.card (show C=gv::ₘ((p1C+C1f)+(p2C+C2f)) by rw [hC_eq,hCp_sp])
         simp only [card_cons,card_add] at hb hc ⊢;clear * - hb hc hBC_pq;omega
       exact ⟨h1,by clear * - h1 htot;omega⟩
     exact sl_H4_H1__bR hgv4 hgv_lt hB_eq hC_eq hBp_sp hCp_sp hB_sum hC_sum hpq_s
       hB_bd hC_bd hp1_card hp1_le hnd1 hp2_le hnd2 hcov
       (fun h1 h2 => hB1_c1_C2f B1f B2f C1f C2f hLb_sp hLc_sp h1 h2 hbal) hcards hbal
 · have hL_ge:(gw : ℤ) - 1≤ (p1C.sum+_f (LcM.sort (· ≤ ·)) (p - 3 - k) : ℤ) -
       (p1B.sum+_d (LbM.sort (· ≤ ·)) k : ℤ):=by clear * - hL_gt;omega
   have hU_le:(p1C.sum+_d (LcM.sort (· ≤ ·)) (p - 3 - (k+1)) : ℤ) -
       (p1B.sum+_f (LbM.sort (· ≤ ·)) (k+1) : ℤ)≤ -((gv : ℤ) - 1):=by clear * - hU_lt;omega
   exact _cd hgv4 (le_of_lt hgv_lt) hp4 hpq (Or.inl rfl) hB_eq hC_eq hBp_eq hCp_eq hB_sum hC_sum hpq_s
     hBC_pq hB_bd hC_bd hp1_card hp2_card hp1_le hnd1 hp2_le hnd2 hk1 hk2 hL_ge hU_le
     (fun hgw_le hLf hUf => hrigid_S2 k hk1 hk2 hgw_le hL_ge hU_le hLf hUf)

private lemma proof_H4_H1 :
   sub_H4_H1:=by
 intro d p q s w v x_min e1 e2 u2 v2 a0_cov B C p2B p2C LbM LcM
   hgv4 hgv_lt hp4 hpq hpq_s hB_sum hC_sum hB_gcd hB4_in hC4 hBC_pq hB3 hC3 hwB hwmax hvC hvmax
   ha0_Bp hcovB hxm_T hxm_min hBp_eq_in hCp_eq_in hp2_eq hnd_e hnd_uv he1_xm he2_xm hsum_e hL_ok_raw
 set gw:=w;set gv:=v;set Bp:=B.erase gw;set Cp:=C.erase gv;set T_cov:=Bp.erase a0_cov;have hT_eq:T_cov=Bp.erase a0_cov:=rfl;have hB_eq:B=gw::ₘBp:=(cons_erase hwB).symm;have hC_eq:C=gv::ₘCp:=(cons_erase hvC).symm
 have hB4:4≤ B.card:=by omega
 have hBp3:3≤ Bp.card:=by
   have:=congrArg Multiset.card hB_eq;rw [card_cons] at this;clear * - this hB4;omega
 have hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ gw:=fun x hx => ⟨hB3 x (mem_of_mem_erase hx),hwmax x (mem_of_mem_erase hx)⟩;have hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ gv:=fun y hy => ⟨hC3 y (mem_of_mem_erase hy),hvmax y (mem_of_mem_erase hy)⟩
 have hM3 : ∀ x ∈ Bp+Cp,3≤ x:=fun x hx => by rcases mem_add.mp hx with h | h;exact (hB_bd x h).1;exact (hC_bd x h).1
 have hxm_bd:3≤ x_min∧x_min≤ gw:=hB_bd x_min (mem_of_mem_erase hxm_T)
 have hcov_weak:(∃ a0 ∈ Bp,∀ x ∈ Bp.erase a0,∀ y ∈ Cp,¬ NoDivIn (Bp+Cp) x y) ∨
     (∃ c0 ∈ Cp,∀ x ∈ Bp,∀ y ∈ Cp.erase c0,¬ NoDivIn (Bp+Cp) x y):=Or.inl ⟨a0_cov,ha0_Bp,hcovB⟩
 let p1B:Multiset ℕ := 0;let p1C:Multiset ℕ := e1::ₘe2::ₘ0;have hp1B0:p1B=0:=rfl;have hp1C_eq:p1C=e1::ₘe2::ₘ0:=rfl;have hp1_eq:p1B+p1C=e1::ₘe2::ₘ0:=zero_add _
 have hp1_card:p1B.card+p1C.card=2:=by dsimp [p1B,p1C];simp
 have hp2_card:p2B.card+p2C.card=2:=by rw [← card_add,hp2_eq];simp
 have hBp_eq:Bp=p1B+p2B+LbM:=hBp_eq_in;have hCp_eq:Cp=p1C+p2C+LcM:=hCp_eq_in
 have hCp1:Cp=p1C+(p2C+LcM):=by rw [hCp_eq_in,add_assoc]
 have he1_Cp:e1 ∈ Cp:=by rw [hCp_eq_in];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inl (mem_cons_self _ _))))
 have he2_Cp:e2 ∈ Cp:=by rw [hCp_eq_in];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_self _ _)))))
 have he1_3:3≤ e1:=(hC_bd e1 he1_Cp).1;have he2_3:3≤ e2:=(hC_bd e2 he2_Cp).1;have he12_le_gv:e1≤ gv∧e2≤ gv:=⟨(hC_bd e1 he1_Cp).2,(hC_bd e2 he2_Cp).2⟩
 have he12_ne:e1≠ e2:=fun h => hnd_e e1 (mem_add.mpr (Or.inr he1_Cp)) ⟨dvd_refl _,h ▸ dvd_refl _⟩
 have hB1_c1_of_xmin : ∀ (p2B' p2C' LbM' LcM' : Multiset ℕ) (a1' b1' a2' b2' : ℕ),
     Bp=0+p2B'+LbM'→ Cp=(a1'::ₘb1'::ₘ0)+p2C'+LcM' →
     p2B'.card+p2C'.card=2→ a2'::ₘb2'::ₘ0≤ p2B'+p2C'→ (∀ g ∈ Bp+Cp, ¬ (g ∣ a2' ∧ g ∣ b2')) →
     (a1'+5≤ x_min∨b1'+5≤ x_min) →
     ∀ B1f B2f C1f C2f : Multiset ℕ,
       LbM'=B1f+B2f→ LcM'=C1f+C2f→ (0+B1f).card=1 →
       (∀ y ∈ (a1'::ₘb1'::ₘ0)+C1f,gv - 1≤ y)→ ((a1'::ₘb1'::ₘ0)+C1f).sum=(0+B1f).sum→ C2f≠ 0:=by
   intro p2B' p2C' LbM' LcM' a1' b1' a2' b2' hBp' hCp' hp2c' hp2le' hnd2' hxm_ge B1f B2f C1f C2f hLb_sp hLc_sp hB1c hC1_ge hbal hC2f0
   have hB1_c1:B1f.card=1:=by simpa using hB1c
   rcases card_eq_one.mp hB1_c1 with ⟨b0,hb0⟩;have ha1_ge:gv - 1≤ a1':=hC1_ge a1' (mem_add.mpr (Or.inl (mem_cons_self _ _)));have hb1_ge:gv - 1≤ b1':=hC1_ge b1' (mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_self _ _))))
   have hxmin_ge:gv+4≤ x_min:=by rcases hxm_ge with h | h <;> (clear * - h ha1_ge hb1_ge hgv4;omega)
   have hb0_ge:2 * (gv - 1)≤ b0:=by
     have h1:a1'+b1'≤ ((a1'::ₘb1'::ₘ0)+C1f).sum:=by rw [sum_add,sum_cons,sum_cons,sum_zero,add_zero];omega
     rw [hbal,zero_add,hb0,sum_singleton] at h1;clear * - h1 ha1_ge hb1_ge;omega
   have hb0_le_gw:b0≤ gw:=(hB_bd b0 (by rw [hBp',zero_add,hLb_sp,hb0];exact mem_add.mpr (Or.inr (mem_add.mpr (Or.inl (mem_singleton_self b0)))))).2
   have hB2_eq:p2B'+B2f=Bp.erase b0:=by
     have h1:Bp=b0::ₘ(p2B'+B2f):=by rw [hBp',zero_add,hLb_sp,hb0];simp only [← singleton_add];abel
     rw [h1,erase_cons_head]
   have hB2_c2:2≤ (p2B'+B2f).card:=by
     rw [hB2_eq,card_erase_of_mem (by rw [hBp',zero_add,hLb_sp,hb0];exact mem_add.mpr (Or.inr (mem_add.mpr (Or.inl (mem_singleton_self b0))))),Nat.pred_eq_sub_one];clear * - hBp3;omega
   have hB2_sum:x_min+3≤ (p2B'+B2f).sum:=by

     have hex_T : ∃ x ∈ p2B'+B2f,x_min≤ x:=by
       rcases exists_mem_of_ne_zero (card_pos.mp (by omega:0 < (p2B'+B2f).card)) with ⟨x1,hx1⟩
       have hne_er:(p2B'+B2f).erase x1≠ 0:=by
         intro h0;have:=congrArg Multiset.card (cons_erase hx1).symm;rw [h0,card_cons,card_zero] at this;clear * - this hB2_c2;omega
       rcases exists_mem_of_ne_zero hne_er with ⟨x2,hx2⟩
       by_cases h1:x1=a0_cov
       · have hsub:(p2B'+B2f).erase x1≤ Bp.erase a0_cov:=h1 ▸ Multiset.erase_le_erase x1 (by rw [hB2_eq];exact erase_le _ _)
         exact ⟨x2,mem_of_mem_erase hx2,hxm_min x2 (mem_of_le hsub hx2)⟩
       · exact ⟨x1,hx1,hxm_min x1 ((mem_erase_of_ne h1).mpr (by rw [hB2_eq] at hx1;exact mem_of_mem_erase hx1))⟩
     rcases hex_T with ⟨x1,hx1,hx1_ge⟩
     have hne_er:(p2B'+B2f).erase x1≠ 0:=by
       intro h0;have:=congrArg Multiset.card (cons_erase hx1).symm;rw [h0,card_cons,card_zero] at this;clear * - this hB2_c2;omega
     rcases exists_mem_of_ne_zero hne_er with ⟨x2,hx2⟩
     have hx2_3:3≤ x2:=(hB_bd x2 (by rw [hB2_eq] at hx2;exact mem_of_mem_erase (mem_of_mem_erase hx2))).1
     have hadd:=congrArg Multiset.sum (cons_erase hx1).symm;rw [sum_cons] at hadd;have h2le:=single_le_sum (fun _ _ => Nat.zero_le _) x2 hx2;clear * - hadd hx1_ge hx2_3 h2le;omega
   have hp2C'_sum:p2C'.sum≤ 2 * gv - 1:=by
     by_cases h2:p2C'.card=2
     · have hp2B'0:p2B'=0:=card_eq_zero.mp (by clear * - h2 hp2c';omega)
       rw [hp2B'0,zero_add] at hp2le'
       have hp2C'_eq:p2C'=a2'::ₘb2'::ₘ0:=(eq_of_le_of_card_le hp2le' (by rw [h2];simp)).symm
       have ha2_le:a2'≤ gv:=(hC_bd a2' (by rw [hCp',hp2C'_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_cons_self _ _)))))).2
       have hb2_le:b2'≤ gv:=(hC_bd b2' (by rw [hCp',hp2C'_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_cons_of_mem (mem_cons_self _ _))))))).2
       have hab_ne:a2'≠ b2':=fun h => hnd2' a2' (mem_add.mpr (Or.inr (by rw [hCp',hp2C'_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_cons_self _ _))))))) ⟨dvd_refl _,h ▸ dvd_refl _⟩
       rw [hp2C'_eq];simp only [sum_cons,sum_zero,add_zero];clear * - ha2_le hb2_le hab_ne;omega
     · have hle1:p2C'.card≤ 1:=by clear * - h2 hp2c';omega
       rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
       · rw [card_eq_zero.mp h0,sum_zero];exact Nat.zero_le _
       · rcases card_eq_one.mp h1 with ⟨c2,hc2⟩;rw [hc2,sum_singleton]
         have:=(hC_bd c2 (by rw [hCp',hc2];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_singleton_self c2)))))).2
         clear * - this hgv4;omega
   have hbal2:(p2B'+B2f).sum+gw=(p2C'+C2f).sum+gv:=by
     have hb:=congrArg Multiset.sum (show B=gw::ₘ((0+B1f)+(p2B'+B2f)) by rw [hB_eq,hBp',hLb_sp];abel)
     have hc:=congrArg Multiset.sum (show C=gv::ₘ(((a1'::ₘb1'::ₘ0)+C1f)+(p2C'+C2f)) by rw [hC_eq,hCp',hLc_sp];abel)
     rw [hB_sum,sum_cons,sum_add] at hb;rw [hC_sum,sum_cons,sum_add] at hc;clear * - hb hc hbal;omega
   rw [hC2f0,add_zero] at hbal2;clear * - hbal2 hB2_sum hp2C'_sum hxmin_ge hb0_ge hb0_le_gw hgv4;omega


 have hrun_IIB1 : ∀ (e1' e2' a2' b2' : ℕ) (p2B' p2C' LbM' LcM':Multiset ℕ),
     Bp=0+p2B'+LbM'→ Cp=(e1'::ₘe2'::ₘ0)+p2C'+LcM' →
     p2B'.card+p2C'.card=2→ a2'::ₘb2'::ₘ0≤ p2B'+p2C' →
     NoDivIn (Bp+Cp) e1' e2'→ NoDivIn (Bp+Cp) a2' b2'→ e1'+e2'+2≤ x_min →
     ((e1'::ₘe2'::ₘ0:Multiset ℕ).sum+_f (LcM'.sort (· ≤ ·)) (p - 3 - min (p - 3) LbM'.card) : ℤ) -
       ((0:Multiset ℕ).sum+_d (LbM'.sort (· ≤ ·)) (min (p - 3) LbM'.card) : ℤ)≤ (gw : ℤ) - 2 →
     _p d p q s B C:=by
   intro e1' e2' a2' b2' p2B' p2C' LbM' LcM' hBp' hCp' hp2c' hp2le' hnd1' hnd2' hsum_e' hL_hi'
   have he1'_3:3≤ e1':=(hC_bd e1' (by rw [hCp'];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inl (mem_cons_self _ _)))))).1
   have he2'_3:3≤ e2':=(hC_bd e2' (by rw [hCp'];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_self _ _))))))).1
   have hcard_tot':LbM'.card+LcM'.card+6=p+q:=by
     have hb:=congrArg Multiset.card (show B=gw::ₘ(0+p2B'+LbM') by rw [hB_eq,hBp'])
     have hc:=congrArg Multiset.card (show C=gv::ₘ((e1'::ₘe2'::ₘ0)+p2C'+LcM') by rw [hC_eq,hCp'])
     simp only [card_cons,card_add,card_zero] at hb hc;clear * - hb hc hBC_pq hp2c';omega
   have hU_lo' : -((gv : ℤ) - 2)≤ ((e1'::ₘe2'::ₘ0:Multiset ℕ).sum+_d (LcM'.sort (· ≤ ·)) (p - 3 - (p - 3 - min (p - 3) LcM'.card)) : ℤ) -
       ((0:Multiset ℕ).sum+_f (LbM'.sort (· ≤ ·)) (p - 3 - min (p - 3) LcM'.card) : ℤ):=by
     by_cases hLc_ge:p - 3≤ LcM'.card
     · rw [Nat.min_eq_left hLc_ge,Nat.sub_self,Nat.sub_zero];simp only [_f,List.take_zero,List.sum_nil,sum_zero,sum_cons,add_zero];clear * - he1'_3 he2'_3 hgv4;omega
     · have hLc_lt:LcM'.card < p - 3:=by omega
       rw [Nat.min_eq_right (le_of_lt hLc_lt),show p - 3 - (p - 3 - LcM'.card)=LcM'.card by clear * - hLc_lt;omega]
       have hBs':gw+(0:Multiset ℕ).sum+p2B'.sum+LbM'.sum=d:=by
         have:=congrArg Multiset.sum (show B=gw::ₘ(0+p2B'+LbM') by rw [hB_eq,hBp'])
         rw [hB_sum,sum_cons,sum_add,sum_add] at this;clear * - this;omega
       have hCs':gv+(e1'::ₘe2'::ₘ0:Multiset ℕ).sum+p2C'.sum+LcM'.sum=d:=by
         have:=congrArg Multiset.sum (show C=gv::ₘ((e1'::ₘe2'::ₘ0)+p2C'+LcM') by rw [hC_eq,hCp'])
         rw [hC_sum,sum_cons,sum_add,sum_add] at this;clear * - this;omega
       have havg:=_bQ hp4 hpq hBs' hCs' hcard_tot' hLc_lt
       have hp2C'_sum:p2C'.sum≤ 2 * gv - 1:=by
         by_cases h2:p2C'.card=2
         · have hp2B'0:p2B'=0:=card_eq_zero.mp (by clear * - h2 hp2c';omega)
           rw [hp2B'0,zero_add] at hp2le'
           have hp2C'_eq:p2C'=a2'::ₘb2'::ₘ0:=(eq_of_le_of_card_le hp2le' (by rw [h2];simp)).symm
           have ha2_le:a2'≤ gv:=(hC_bd a2' (by rw [hCp',hp2C'_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_cons_self _ _)))))).2
           have hb2_le:b2'≤ gv:=(hC_bd b2' (by rw [hCp',hp2C'_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_cons_of_mem (mem_cons_self _ _))))))).2
           have hab_ne:a2'≠ b2':=fun h => hnd2' a2' (mem_add.mpr (Or.inr (by rw [hCp',hp2C'_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_cons_self _ _))))))) ⟨dvd_refl _,h ▸ dvd_refl _⟩
           rw [hp2C'_eq];simp only [sum_cons,sum_zero,add_zero];clear * - ha2_le hb2_le hab_ne;omega
         · have hle1:p2C'.card≤ 1:=by clear * - h2 hp2c';omega
           rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
           · rw [card_eq_zero.mp h0,sum_zero];exact Nat.zero_le _
           · rcases card_eq_one.mp h1 with ⟨c2,hc2⟩;rw [hc2,sum_singleton]
             have:=(hC_bd c2 (by rw [hCp',hc2];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_singleton_self c2)))))).2
             clear * - this hgv4;omega
       simp only [sum_zero,sum_cons,add_zero] at havg ⊢;clear * - havg hp2C'_sum he1'_3 he2'_3 hgv_lt hgv4;omega
   refine sl_H4_H1__cb hgv4 hgv_lt hp4 hpq hB_eq hC_eq hBp' hCp' hB_sum hC_sum hpq_s hBC_pq hBp3
     hB_bd hC_bd (by simp) hp2c' (by simp) hnd1' hp2le' hnd2' hcov_weak
     (hB1_c1_of_xmin p2B' p2C' LbM' LcM' e1' e2' a2' b2' hBp' hCp' hp2c' hp2le' hnd2' (Or.inl (by clear * - hsum_e' he2'_3;omega)))
     hL_hi' hU_lo' ?_
   intro k hk1 hk2 hgw_le hL_ge hU_le hLf hUf
   refine _bN hgv4 (le_of_lt hgv_lt) hgw_le hp4 hpq (Or.inl rfl) hB_eq hC_eq hBp' hCp'
     hB_sum hC_sum hpq_s hBC_pq hBp3 hB_bd hC_bd (by simp) hp2c' (by simp) hnd1' hp2le' hnd2'
     hk1 hk2 hL_ge hU_le hLf hUf ?_ ?_
   · left
     refine ⟨a0_cov,ha0_Bp,hcovB,fun h0 => by omega,fun _ _ h0 => by omega,?_,?_,?_,fun h0 => by omega⟩
     ·
       intro hLb1 hLc_all hgw1 hLb_all
       have hk0:k=0:=by have:=lt_of_lt_of_le hk2 (Nat.min_le_right _ _);clear * - this hLb1;omega
       rw [hk0] at hU_le
       have hmsB1:_f (LbM'.sort (· ≤ ·)) 1=gv+1:=by
         have:=_N (L:=LbM'.sort (· ≤ ·)) (k:=1) (fun x hx => hLb_all x (by rw [← sort_eq LbM' (· ≤ ·)];exact mem_coe.mpr hx))
           (by rw [length_sort,hLb1]);simpa using this
       simp only [sum_zero,sum_cons,add_zero,zero_add] at hU_le;rw [hmsB1] at hU_le;clear * - hU_le he1'_3 he2'_3;omega
     ·
       intro hgw1 hLc_all ⟨m,hLb_rep⟩;have hk_lt_Lb:k < LbM'.card:=lt_of_lt_of_le hk2 (Nat.min_le_right _ _)
       have hr_ge1:1≤ p - 3 - k:=by have:=lt_of_lt_of_le hk2 (Nat.min_le_left _ _);clear * - this;omega
       have hr_le:p - 3 - k≤ LcM'.card:=by clear * - hk1;omega
       have hmsC:_f (LcM'.sort (· ≤ ·)) (p - 3 - k)=(p - 3 - k) * gv :=
         _N (fun y hy => hLc_all y (by rw [← sort_eq LcM' (· ≤ ·)];exact mem_coe.mpr hy)) (by rw [length_sort];exact hr_le)
       have hmxC:_d (LcM'.sort (· ≤ ·)) (p - 3 - (k+1))=(p - 3 - (k+1)) * gv :=
         _M (fun y hy => hLc_all y (by rw [← sort_eq LcM' (· ≤ ·)];exact mem_coe.mpr hy))
           (by rw [length_sort];clear * - hr_le;omega)
       have hLb_s_eq:LbM'.sort (· ≤ ·)=(gv - 1) :: List.replicate m gv:=by
         have h1:((gv - 1) :: List.replicate m gv:List ℕ).Pairwise (· ≤ ·):=by
           rw [List.pairwise_cons];refine ⟨fun z hz => by rw [(List.mem_replicate.mp hz).2];omega,?_⟩
           rw [List.pairwise_replicate];exact Or.inr le_rfl
         have h2:(((gv - 1) :: List.replicate m gv:List ℕ):Multiset ℕ)=LbM':=by rw [hLb_rep,_aH,Multiset.coe_replicate]
         exact List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h1 h2)
           (pairwise_sort LbM' (· ≤ ·)) h1 (Multiset.coe_eq_coe.mp (by rw [sort_eq,h2]))
       have hk_le_m:k≤ m:=by rw [hLb_rep,card_cons,card_replicate] at hk_lt_Lb;omega
       have hmxB:_d (LbM'.sort (· ≤ ·)) k=k * gv:=by
         unfold _d;rw [hLb_s_eq,List.length_cons,List.length_replicate,
           show m+1 - k=(m - k)+1 by omega,List.drop_succ_cons,List.drop_replicate,
           show m - (m - k)=k by omega,List.sum_replicate,smul_eq_mul]
       have hmsB:_f (LbM'.sort (· ≤ ·)) (k+1)=(k+1) * gv - 1:=by
         unfold _f;rw [hLb_s_eq,List.take_succ_cons,List.take_replicate,Nat.min_eq_left hk_le_m,
           List.sum_cons,List.sum_replicate,smul_eq_mul]
         have h1:(k+1) * gv=gv+k * gv:=by ring
         clear * - h1 hgv4;omega
       simp only [sum_zero,sum_cons,add_zero] at hL_ge hU_le;rw [hmsC,hmxB] at hL_ge;rw [hmxC,hmsB] at hU_le
       have hr_ge_k1:k+1≤ p - 3 - k:=by
         by_contra hlt;have hle:p - 3 - k≤ k:=by omega
         have hmul:=Nat.mul_le_mul_right gv hle;clear * - hL_ge hmul hsum_e' hxm_bd hgw1;omega
       have hmul2:k * gv≤ (p - 3 - (k+1)) * gv:=Nat.mul_le_mul_right gv (by clear * - hr_ge_k1;omega)
       have h1:(k+1) * gv=k * gv+gv:=by ring
       clear * - hU_le hmul2 h1 he1'_3 he2'_3 hgv4;omega
     ·
       intro hgw1 hLc_all ⟨m,hLb_rep⟩;have hk_lt_Lb:k < LbM'.card:=lt_of_lt_of_le hk2 (Nat.min_le_right _ _)
       have hr_ge1:1≤ p - 3 - k:=by have:=lt_of_lt_of_le hk2 (Nat.min_le_left _ _);clear * - this;omega
       have hr_le:p - 3 - k≤ LcM'.card:=by clear * - hk1;omega
       have hmsC:_f (LcM'.sort (· ≤ ·)) (p - 3 - k)=(p - 3 - k) * gv :=
         _N (fun y hy => hLc_all y (by rw [← sort_eq LcM' (· ≤ ·)];exact mem_coe.mpr hy)) (by rw [length_sort];exact hr_le)
       have hmxC:_d (LcM'.sort (· ≤ ·)) (p - 3 - (k+1))=(p - 3 - (k+1)) * gv :=
         _M (fun y hy => hLc_all y (by rw [← sort_eq LcM' (· ≤ ·)];exact mem_coe.mpr hy))
           (by rw [length_sort];clear * - hr_le;omega)
       have hLb_ge : ∀ x ∈ LbM',gv≤ x:=fun x hx => by
         rw [hLb_rep] at hx;rcases mem_cons.mp hx with rfl | hx;omega;rw [(mem_replicate.mp hx).2]
       have hmxB_ge:k * gv≤ _d (LbM'.sort (· ≤ ·)) k:=by
         have h1:k * gv≤ _f (LbM'.sort (· ≤ ·)) k:=by
           have hlen:((LbM'.sort (· ≤ ·)).take k).length=k:=List.length_take_of_le (by rw [length_sort];omega)
           have hsum:=Multiset.card_nsmul_le_sum (s:=(((LbM'.sort (· ≤ ·)).take k:List ℕ):Multiset ℕ)) (a:=gv)
             (fun x hx => hLb_ge x ((mem_sort (· ≤ ·)).mp (List.mem_of_mem_take (mem_coe.mp hx))))
           rw [show (((LbM'.sort (· ≤ ·)).take k:List ℕ):Multiset ℕ).card=k from hlen,smul_eq_mul,Multiset.sum_coe] at hsum
           exact hsum
         exact le_trans h1 (_ab (pairwise_sort LbM' (· ≤ ·)) (by rw [length_sort];omega))
       have hmsB_le:_f (LbM'.sort (· ≤ ·)) (k+1)≤ (k+1) * gv+1:=by
         have htot:LbM'.sum=(m+1) * gv+1:=by rw [hLb_rep,sum_cons,sum_replicate,smul_eq_mul];ring
         have hrem:(LbM'.card - (k+1)) * gv≤ _d (LbM'.sort (· ≤ ·)) (LbM'.card - (k+1)):=by
           have hlen:((LbM'.sort (· ≤ ·)).drop (k+1)).length=LbM'.card - (k+1):=by rw [List.length_drop,length_sort]
           have hsum:=Multiset.card_nsmul_le_sum (s:=(((LbM'.sort (· ≤ ·)).drop (k+1):List ℕ):Multiset ℕ)) (a:=gv)
             (fun x hx => hLb_ge x ((mem_sort (· ≤ ·)).mp (List.mem_of_mem_drop (mem_coe.mp hx))))
           have hde:(LbM'.sort (· ≤ ·)).length - (LbM'.card - (k+1))=k+1:=by rw [length_sort];omega
           rw [show (((LbM'.sort (· ≤ ·)).drop (k+1):List ℕ):Multiset ℕ).card=LbM'.card - (k+1) from hlen,smul_eq_mul,Multiset.sum_coe] at hsum
           unfold _d;rw [hde];exact hsum
         have hsp:=_aq (M:=LbM') (a:=k+1) (by omega)
         have hLb_c:LbM'.card=m+1:=by rw [hLb_rep,card_cons,card_replicate]
         have hmul:(k+1) * gv+(LbM'.card - (k+1)) * gv=(m+1) * gv:=by rw [← add_mul,Nat.add_sub_of_le (by omega),hLb_c]
         clear * - hsp htot hrem hmul;omega
       simp only [sum_zero,sum_cons,add_zero] at hL_ge hU_le;rw [hmsC] at hL_ge;rw [hmxC] at hU_le
       have hr_ge_k1:k+1≤ p - 3 - k:=by
         by_contra hlt;have hle:p - 3 - k≤ k:=by omega
         have hmul:=Nat.mul_le_mul_right gv hle;clear * - hL_ge hmxB_ge hmul hsum_e' hxm_bd hgw1;omega
       have hmul2:k * gv≤ (p - 3 - (k+1)) * gv:=Nat.mul_le_mul_right gv (by clear * - hr_ge_k1;omega)
       have h1:(k+1) * gv=k * gv+gv:=by ring
       clear * - hU_le hmsB_le hmul2 h1 he1'_3 he2'_3 hgv4;omega
   · right;refine ⟨hgv_lt,rfl,fun hgw1 hLb_all hLc_all hL_eq => ?_⟩;exfalso
     have hr_le:p - 3 - k≤ LcM'.card:=by clear * - hk1;omega
     have hk_lt_Lb:k < LbM'.card:=lt_of_lt_of_le hk2 (Nat.min_le_right _ _)
     have hms:_f (LcM'.sort (· ≤ ·)) (p - 3 - k)=(p - 3 - k) * gv :=
       _N (fun y hy => hLc_all y (by rw [← sort_eq LcM' (· ≤ ·)];exact mem_coe.mpr hy)) (by rw [length_sort];exact hr_le)
     have hmx:_d (LbM'.sort (· ≤ ·)) k=k * gv :=
       _M (fun x hx => hLb_all x (by rw [← sort_eq LbM' (· ≤ ·)];exact mem_coe.mpr hx))
         (by rw [length_sort];clear * - hk_lt_Lb;omega)
     simp only [sum_zero,sum_cons,add_zero] at hL_eq;rw [hms,hmx] at hL_eq
     have hd:(gv : ℤ) ∣ ((e1'+e2' : ℕ) - 1 : ℤ):=by
       refine ⟨(k : ℤ)+1 - ((p - 3 - k : ℕ) : ℤ),?_⟩;push_cast at hL_eq ⊢;linarith
     have hdN:gv ∣ (e1'+e2' - 1):=Int.ofNat_dvd.mp (by rw [Nat.cast_sub (by clear * - he1'_3 he2'_3;omega),Nat.cast_one];exact hd)
     have hle:=Nat.le_of_dvd (by clear * - he1'_3 he2'_3;omega) hdN
     clear * - hle hsum_e' hxm_bd hgw1;omega
 have hL_ok:((e1::ₘe2::ₘ0:Multiset ℕ).sum+_f (LcM.sort (· ≤ ·)) (p - 3 - min (p - 3) LbM.card) : ℤ) -
     ((0:Multiset ℕ).sum+_d (LbM.sort (· ≤ ·)) (min (p - 3) LbM.card) : ℤ)≤ (gw : ℤ) - 2:=by
   simpa [_f,_d,sum_cons,sum_zero] using hL_ok_raw
 change _p d p q s B C
 exact hrun_IIB1 e1 e2 u2 v2 p2B p2C LbM LcM hBp_eq_in hCp_eq_in hp2_card (by rw [hp2_eq]) hnd_e hnd_uv hsum_e hL_ok

private lemma proof_H4_H2 :
   sub_H4_H2:=by
 intro d p q s w v x_min e1 e2 u2 v2 a0_cov B C p2B p2C LbM LcM
   hgv4 hgv_lt hp4 hpq hpq_s hB_sum hC_sum hB_gcd hB5 hC4 hBC_pq hB3 hC3 hwB hwmax hvC hvmax
   ha0_Bp hcovB hxm_T hxm_min hBp_eq_in hCp_eq_in hp2_eq hnd_e hnd_uv he1_xm he2_xm hsum_e he1_min he2_min hL_ok_raw
 set gw:=w;set gv:=v;set Bp:=B.erase gw;set Cp:=C.erase gv;set T_cov:=Bp.erase a0_cov;have hT_eq:T_cov=Bp.erase a0_cov:=rfl;have hB_eq:B=gw::ₘBp:=(cons_erase hwB).symm;have hC_eq:C=gv::ₘCp:=(cons_erase hvC).symm
 have hB4:4≤ B.card:=by omega
 have hBp3:3≤ Bp.card:=by
   have:=congrArg Multiset.card hB_eq;rw [card_cons] at this;clear * - this hB4;omega
 have hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ gw:=fun x hx => ⟨hB3 x (mem_of_mem_erase hx),hwmax x (mem_of_mem_erase hx)⟩;have hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ gv:=fun y hy => ⟨hC3 y (mem_of_mem_erase hy),hvmax y (mem_of_mem_erase hy)⟩
 have hM3 : ∀ x ∈ Bp+Cp,3≤ x:=fun x hx => by rcases mem_add.mp hx with h | h;exact (hB_bd x h).1;exact (hC_bd x h).1
 have hxm_bd:3≤ x_min∧x_min≤ gw:=hB_bd x_min (mem_of_mem_erase hxm_T)
 have hcov_weak:(∃ a0 ∈ Bp,∀ x ∈ Bp.erase a0,∀ y ∈ Cp,¬ NoDivIn (Bp+Cp) x y) ∨
     (∃ c0 ∈ Cp,∀ x ∈ Bp,∀ y ∈ Cp.erase c0,¬ NoDivIn (Bp+Cp) x y):=Or.inl ⟨a0_cov,ha0_Bp,hcovB⟩
 let p1B:Multiset ℕ := 0;let p1C:Multiset ℕ := e1::ₘe2::ₘ0;have hp1B0:p1B=0:=rfl;have hp1C_eq:p1C=e1::ₘe2::ₘ0:=rfl;have hp1_eq:p1B+p1C=e1::ₘe2::ₘ0:=zero_add _
 have hp1_card:p1B.card+p1C.card=2:=by dsimp [p1B,p1C];simp
 have hp2_card:p2B.card+p2C.card=2:=by rw [← card_add,hp2_eq];simp
 have hBp_eq:Bp=p1B+p2B+LbM:=hBp_eq_in;have hCp_eq:Cp=p1C+p2C+LcM:=hCp_eq_in
 have hCp1:Cp=p1C+(p2C+LcM):=by rw [hCp_eq_in,add_assoc]
 have he1_Cp:e1 ∈ Cp:=by rw [hCp_eq_in];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inl (mem_cons_self _ _))))
 have he2_Cp:e2 ∈ Cp:=by rw [hCp_eq_in];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_self _ _)))))
 have he1_3:3≤ e1:=(hC_bd e1 he1_Cp).1;have he2_3:3≤ e2:=(hC_bd e2 he2_Cp).1;have he12_le_gv:e1≤ gv∧e2≤ gv:=⟨(hC_bd e1 he1_Cp).2,(hC_bd e2 he2_Cp).2⟩
 have he12_ne:e1≠ e2:=fun h => hnd_e e1 (mem_add.mpr (Or.inr he1_Cp)) ⟨dvd_refl _,h ▸ dvd_refl _⟩
 have hB1_c1_of_xmin : ∀ (p2B' p2C' LbM' LcM' : Multiset ℕ) (a1' b1' a2' b2' : ℕ),
     Bp=0+p2B'+LbM'→ Cp=(a1'::ₘb1'::ₘ0)+p2C'+LcM' →
     p2B'.card+p2C'.card=2→ a2'::ₘb2'::ₘ0≤ p2B'+p2C'→ (∀ g ∈ Bp+Cp, ¬ (g ∣ a2' ∧ g ∣ b2')) →
     (a1'+5≤ x_min∨b1'+5≤ x_min) →
     ∀ B1f B2f C1f C2f : Multiset ℕ,
       LbM'=B1f+B2f→ LcM'=C1f+C2f→ (0+B1f).card=1 →
       (∀ y ∈ (a1'::ₘb1'::ₘ0)+C1f,gv - 1≤ y)→ ((a1'::ₘb1'::ₘ0)+C1f).sum=(0+B1f).sum→ C2f≠ 0:=by
   intro p2B' p2C' LbM' LcM' a1' b1' a2' b2' hBp' hCp' hp2c' hp2le' hnd2' hxm_ge B1f B2f C1f C2f hLb_sp hLc_sp hB1c hC1_ge hbal hC2f0
   have hB1_c1:B1f.card=1:=by simpa using hB1c
   rcases card_eq_one.mp hB1_c1 with ⟨b0,hb0⟩;have ha1_ge:gv - 1≤ a1':=hC1_ge a1' (mem_add.mpr (Or.inl (mem_cons_self _ _)));have hb1_ge:gv - 1≤ b1':=hC1_ge b1' (mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_self _ _))))
   have hxmin_ge:gv+4≤ x_min:=by rcases hxm_ge with h | h <;> (clear * - h ha1_ge hb1_ge hgv4;omega)
   have hb0_ge:2 * (gv - 1)≤ b0:=by
     have h1:a1'+b1'≤ ((a1'::ₘb1'::ₘ0)+C1f).sum:=by rw [sum_add,sum_cons,sum_cons,sum_zero,add_zero];omega
     rw [hbal,zero_add,hb0,sum_singleton] at h1;clear * - h1 ha1_ge hb1_ge;omega
   have hb0_le_gw:b0≤ gw:=(hB_bd b0 (by rw [hBp',zero_add,hLb_sp,hb0];exact mem_add.mpr (Or.inr (mem_add.mpr (Or.inl (mem_singleton_self b0)))))).2
   have hB2_eq:p2B'+B2f=Bp.erase b0:=by
     have h1:Bp=b0::ₘ(p2B'+B2f):=by rw [hBp',zero_add,hLb_sp,hb0];simp only [← singleton_add];abel
     rw [h1,erase_cons_head]
   have hB2_c2:2≤ (p2B'+B2f).card:=by
     rw [hB2_eq,card_erase_of_mem (by rw [hBp',zero_add,hLb_sp,hb0];exact mem_add.mpr (Or.inr (mem_add.mpr (Or.inl (mem_singleton_self b0))))),Nat.pred_eq_sub_one];clear * - hBp3;omega
   have hB2_sum:x_min+3≤ (p2B'+B2f).sum:=by

     have hex_T : ∃ x ∈ p2B'+B2f,x_min≤ x:=by
       rcases exists_mem_of_ne_zero (card_pos.mp (by omega:0 < (p2B'+B2f).card)) with ⟨x1,hx1⟩
       have hne_er:(p2B'+B2f).erase x1≠ 0:=by
         intro h0;have:=congrArg Multiset.card (cons_erase hx1).symm;rw [h0,card_cons,card_zero] at this;clear * - this hB2_c2;omega
       rcases exists_mem_of_ne_zero hne_er with ⟨x2,hx2⟩
       by_cases h1:x1=a0_cov
       · have hsub:(p2B'+B2f).erase x1≤ Bp.erase a0_cov:=h1 ▸ Multiset.erase_le_erase x1 (by rw [hB2_eq];exact erase_le _ _)
         exact ⟨x2,mem_of_mem_erase hx2,hxm_min x2 (mem_of_le hsub hx2)⟩
       · exact ⟨x1,hx1,hxm_min x1 ((mem_erase_of_ne h1).mpr (by rw [hB2_eq] at hx1;exact mem_of_mem_erase hx1))⟩
     rcases hex_T with ⟨x1,hx1,hx1_ge⟩
     have hne_er:(p2B'+B2f).erase x1≠ 0:=by
       intro h0;have:=congrArg Multiset.card (cons_erase hx1).symm;rw [h0,card_cons,card_zero] at this;clear * - this hB2_c2;omega
     rcases exists_mem_of_ne_zero hne_er with ⟨x2,hx2⟩
     have hx2_3:3≤ x2:=(hB_bd x2 (by rw [hB2_eq] at hx2;exact mem_of_mem_erase (mem_of_mem_erase hx2))).1
     have hadd:=congrArg Multiset.sum (cons_erase hx1).symm;rw [sum_cons] at hadd;have h2le:=single_le_sum (fun _ _ => Nat.zero_le _) x2 hx2;clear * - hadd hx1_ge hx2_3 h2le;omega
   have hp2C'_sum:p2C'.sum≤ 2 * gv - 1:=by
     by_cases h2:p2C'.card=2
     · have hp2B'0:p2B'=0:=card_eq_zero.mp (by clear * - h2 hp2c';omega)
       rw [hp2B'0,zero_add] at hp2le'
       have hp2C'_eq:p2C'=a2'::ₘb2'::ₘ0:=(eq_of_le_of_card_le hp2le' (by rw [h2];simp)).symm
       have ha2_le:a2'≤ gv:=(hC_bd a2' (by rw [hCp',hp2C'_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_cons_self _ _)))))).2
       have hb2_le:b2'≤ gv:=(hC_bd b2' (by rw [hCp',hp2C'_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_cons_of_mem (mem_cons_self _ _))))))).2
       have hab_ne:a2'≠ b2':=fun h => hnd2' a2' (mem_add.mpr (Or.inr (by rw [hCp',hp2C'_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_cons_self _ _))))))) ⟨dvd_refl _,h ▸ dvd_refl _⟩
       rw [hp2C'_eq];simp only [sum_cons,sum_zero,add_zero];clear * - ha2_le hb2_le hab_ne;omega
     · have hle1:p2C'.card≤ 1:=by clear * - h2 hp2c';omega
       rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
       · rw [card_eq_zero.mp h0,sum_zero];exact Nat.zero_le _
       · rcases card_eq_one.mp h1 with ⟨c2,hc2⟩;rw [hc2,sum_singleton]
         have:=(hC_bd c2 (by rw [hCp',hc2];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_singleton_self c2)))))).2
         clear * - this hgv4;omega
   have hbal2:(p2B'+B2f).sum+gw=(p2C'+C2f).sum+gv:=by
     have hb:=congrArg Multiset.sum (show B=gw::ₘ((0+B1f)+(p2B'+B2f)) by rw [hB_eq,hBp',hLb_sp];abel)
     have hc:=congrArg Multiset.sum (show C=gv::ₘ(((a1'::ₘb1'::ₘ0)+C1f)+(p2C'+C2f)) by rw [hC_eq,hCp',hLc_sp];abel)
     rw [hB_sum,sum_cons,sum_add] at hb;rw [hC_sum,sum_cons,sum_add] at hc;clear * - hb hc hbal;omega
   rw [hC2f0,add_zero] at hbal2;clear * - hbal2 hB2_sum hp2C'_sum hxmin_ge hb0_ge hb0_le_gw hgv4;omega


 have hrun_IIB1 : ∀ (e1' e2' a2' b2' : ℕ) (p2B' p2C' LbM' LcM':Multiset ℕ),
     Bp=0+p2B'+LbM'→ Cp=(e1'::ₘe2'::ₘ0)+p2C'+LcM' →
     p2B'.card+p2C'.card=2→ a2'::ₘb2'::ₘ0≤ p2B'+p2C' →
     NoDivIn (Bp+Cp) e1' e2'→ NoDivIn (Bp+Cp) a2' b2'→ e1'+e2'+2≤ x_min →
     ((e1'::ₘe2'::ₘ0:Multiset ℕ).sum+_f (LcM'.sort (· ≤ ·)) (p - 3 - min (p - 3) LbM'.card) : ℤ) -
       ((0:Multiset ℕ).sum+_d (LbM'.sort (· ≤ ·)) (min (p - 3) LbM'.card) : ℤ)≤ (gw : ℤ) - 2 →
     _p d p q s B C:=by
   intro e1' e2' a2' b2' p2B' p2C' LbM' LcM' hBp' hCp' hp2c' hp2le' hnd1' hnd2' hsum_e' hL_hi'
   have he1'_3:3≤ e1':=(hC_bd e1' (by rw [hCp'];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inl (mem_cons_self _ _)))))).1
   have he2'_3:3≤ e2':=(hC_bd e2' (by rw [hCp'];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_self _ _))))))).1
   have hcard_tot':LbM'.card+LcM'.card+6=p+q:=by
     have hb:=congrArg Multiset.card (show B=gw::ₘ(0+p2B'+LbM') by rw [hB_eq,hBp'])
     have hc:=congrArg Multiset.card (show C=gv::ₘ((e1'::ₘe2'::ₘ0)+p2C'+LcM') by rw [hC_eq,hCp'])
     simp only [card_cons,card_add,card_zero] at hb hc;clear * - hb hc hBC_pq hp2c';omega
   have hU_lo' : -((gv : ℤ) - 2)≤ ((e1'::ₘe2'::ₘ0:Multiset ℕ).sum+_d (LcM'.sort (· ≤ ·)) (p - 3 - (p - 3 - min (p - 3) LcM'.card)) : ℤ) -
       ((0:Multiset ℕ).sum+_f (LbM'.sort (· ≤ ·)) (p - 3 - min (p - 3) LcM'.card) : ℤ):=by
     by_cases hLc_ge:p - 3≤ LcM'.card
     · rw [Nat.min_eq_left hLc_ge,Nat.sub_self,Nat.sub_zero];simp only [_f,List.take_zero,List.sum_nil,sum_zero,sum_cons,add_zero];clear * - he1'_3 he2'_3 hgv4;omega
     · have hLc_lt:LcM'.card < p - 3:=by omega
       rw [Nat.min_eq_right (le_of_lt hLc_lt),show p - 3 - (p - 3 - LcM'.card)=LcM'.card by clear * - hLc_lt;omega]
       have hBs':gw+(0:Multiset ℕ).sum+p2B'.sum+LbM'.sum=d:=by
         have:=congrArg Multiset.sum (show B=gw::ₘ(0+p2B'+LbM') by rw [hB_eq,hBp'])
         rw [hB_sum,sum_cons,sum_add,sum_add] at this;clear * - this;omega
       have hCs':gv+(e1'::ₘe2'::ₘ0:Multiset ℕ).sum+p2C'.sum+LcM'.sum=d:=by
         have:=congrArg Multiset.sum (show C=gv::ₘ((e1'::ₘe2'::ₘ0)+p2C'+LcM') by rw [hC_eq,hCp'])
         rw [hC_sum,sum_cons,sum_add,sum_add] at this;clear * - this;omega
       have havg:=_bQ hp4 hpq hBs' hCs' hcard_tot' hLc_lt
       have hp2C'_sum:p2C'.sum≤ 2 * gv - 1:=by
         by_cases h2:p2C'.card=2
         · have hp2B'0:p2B'=0:=card_eq_zero.mp (by clear * - h2 hp2c';omega)
           rw [hp2B'0,zero_add] at hp2le'
           have hp2C'_eq:p2C'=a2'::ₘb2'::ₘ0:=(eq_of_le_of_card_le hp2le' (by rw [h2];simp)).symm
           have ha2_le:a2'≤ gv:=(hC_bd a2' (by rw [hCp',hp2C'_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_cons_self _ _)))))).2
           have hb2_le:b2'≤ gv:=(hC_bd b2' (by rw [hCp',hp2C'_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_cons_of_mem (mem_cons_self _ _))))))).2
           have hab_ne:a2'≠ b2':=fun h => hnd2' a2' (mem_add.mpr (Or.inr (by rw [hCp',hp2C'_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_cons_self _ _))))))) ⟨dvd_refl _,h ▸ dvd_refl _⟩
           rw [hp2C'_eq];simp only [sum_cons,sum_zero,add_zero];clear * - ha2_le hb2_le hab_ne;omega
         · have hle1:p2C'.card≤ 1:=by clear * - h2 hp2c';omega
           rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
           · rw [card_eq_zero.mp h0,sum_zero];exact Nat.zero_le _
           · rcases card_eq_one.mp h1 with ⟨c2,hc2⟩;rw [hc2,sum_singleton]
             have:=(hC_bd c2 (by rw [hCp',hc2];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_singleton_self c2)))))).2
             clear * - this hgv4;omega
       simp only [sum_zero,sum_cons,add_zero] at havg ⊢;clear * - havg hp2C'_sum he1'_3 he2'_3 hgv_lt hgv4;omega
   refine sl_H4_H1__cb hgv4 hgv_lt hp4 hpq hB_eq hC_eq hBp' hCp' hB_sum hC_sum hpq_s hBC_pq hBp3
     hB_bd hC_bd (by simp) hp2c' (by simp) hnd1' hp2le' hnd2' hcov_weak
     (hB1_c1_of_xmin p2B' p2C' LbM' LcM' e1' e2' a2' b2' hBp' hCp' hp2c' hp2le' hnd2' (Or.inl (by clear * - hsum_e' he2'_3;omega)))
     hL_hi' hU_lo' ?_
   intro k hk1 hk2 hgw_le hL_ge hU_le hLf hUf
   refine _bN hgv4 (le_of_lt hgv_lt) hgw_le hp4 hpq (Or.inl rfl) hB_eq hC_eq hBp' hCp'
     hB_sum hC_sum hpq_s hBC_pq hBp3 hB_bd hC_bd (by simp) hp2c' (by simp) hnd1' hp2le' hnd2'
     hk1 hk2 hL_ge hU_le hLf hUf ?_ ?_
   · left
     refine ⟨a0_cov,ha0_Bp,hcovB,fun h0 => by omega,fun _ _ h0 => by omega,?_,?_,?_,fun h0 => by omega⟩
     ·
       intro hLb1 hLc_all hgw1 hLb_all
       have hk0:k=0:=by have:=lt_of_lt_of_le hk2 (Nat.min_le_right _ _);clear * - this hLb1;omega
       rw [hk0] at hU_le
       have hmsB1:_f (LbM'.sort (· ≤ ·)) 1=gv+1:=by
         have:=_N (L:=LbM'.sort (· ≤ ·)) (k:=1) (fun x hx => hLb_all x (by rw [← sort_eq LbM' (· ≤ ·)];exact mem_coe.mpr hx))
           (by rw [length_sort,hLb1]);simpa using this
       simp only [sum_zero,sum_cons,add_zero,zero_add] at hU_le;rw [hmsB1] at hU_le;clear * - hU_le he1'_3 he2'_3;omega
     ·
       intro hgw1 hLc_all ⟨m,hLb_rep⟩;have hk_lt_Lb:k < LbM'.card:=lt_of_lt_of_le hk2 (Nat.min_le_right _ _)
       have hr_ge1:1≤ p - 3 - k:=by have:=lt_of_lt_of_le hk2 (Nat.min_le_left _ _);clear * - this;omega
       have hr_le:p - 3 - k≤ LcM'.card:=by clear * - hk1;omega
       have hmsC:_f (LcM'.sort (· ≤ ·)) (p - 3 - k)=(p - 3 - k) * gv :=
         _N (fun y hy => hLc_all y (by rw [← sort_eq LcM' (· ≤ ·)];exact mem_coe.mpr hy)) (by rw [length_sort];exact hr_le)
       have hmxC:_d (LcM'.sort (· ≤ ·)) (p - 3 - (k+1))=(p - 3 - (k+1)) * gv :=
         _M (fun y hy => hLc_all y (by rw [← sort_eq LcM' (· ≤ ·)];exact mem_coe.mpr hy))
           (by rw [length_sort];clear * - hr_le;omega)
       have hLb_s_eq:LbM'.sort (· ≤ ·)=(gv - 1) :: List.replicate m gv:=by
         have h1:((gv - 1) :: List.replicate m gv:List ℕ).Pairwise (· ≤ ·):=by
           rw [List.pairwise_cons];refine ⟨fun z hz => by rw [(List.mem_replicate.mp hz).2];omega,?_⟩
           rw [List.pairwise_replicate];exact Or.inr le_rfl
         have h2:(((gv - 1) :: List.replicate m gv:List ℕ):Multiset ℕ)=LbM':=by rw [hLb_rep,_aH,Multiset.coe_replicate]
         exact List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h1 h2)
           (pairwise_sort LbM' (· ≤ ·)) h1 (Multiset.coe_eq_coe.mp (by rw [sort_eq,h2]))
       have hk_le_m:k≤ m:=by rw [hLb_rep,card_cons,card_replicate] at hk_lt_Lb;omega
       have hmxB:_d (LbM'.sort (· ≤ ·)) k=k * gv:=by
         unfold _d;rw [hLb_s_eq,List.length_cons,List.length_replicate,
           show m+1 - k=(m - k)+1 by omega,List.drop_succ_cons,List.drop_replicate,
           show m - (m - k)=k by omega,List.sum_replicate,smul_eq_mul]
       have hmsB:_f (LbM'.sort (· ≤ ·)) (k+1)=(k+1) * gv - 1:=by
         unfold _f;rw [hLb_s_eq,List.take_succ_cons,List.take_replicate,Nat.min_eq_left hk_le_m,
           List.sum_cons,List.sum_replicate,smul_eq_mul]
         have h1:(k+1) * gv=gv+k * gv:=by ring
         clear * - h1 hgv4;omega
       simp only [sum_zero,sum_cons,add_zero] at hL_ge hU_le;rw [hmsC,hmxB] at hL_ge;rw [hmxC,hmsB] at hU_le
       have hr_ge_k1:k+1≤ p - 3 - k:=by
         by_contra hlt;have hle:p - 3 - k≤ k:=by omega
         have hmul:=Nat.mul_le_mul_right gv hle;clear * - hL_ge hmul hsum_e' hxm_bd hgw1;omega
       have hmul2:k * gv≤ (p - 3 - (k+1)) * gv:=Nat.mul_le_mul_right gv (by clear * - hr_ge_k1;omega)
       have h1:(k+1) * gv=k * gv+gv:=by ring
       clear * - hU_le hmul2 h1 he1'_3 he2'_3 hgv4;omega
     ·
       intro hgw1 hLc_all ⟨m,hLb_rep⟩;have hk_lt_Lb:k < LbM'.card:=lt_of_lt_of_le hk2 (Nat.min_le_right _ _)
       have hr_ge1:1≤ p - 3 - k:=by have:=lt_of_lt_of_le hk2 (Nat.min_le_left _ _);clear * - this;omega
       have hr_le:p - 3 - k≤ LcM'.card:=by clear * - hk1;omega
       have hmsC:_f (LcM'.sort (· ≤ ·)) (p - 3 - k)=(p - 3 - k) * gv :=
         _N (fun y hy => hLc_all y (by rw [← sort_eq LcM' (· ≤ ·)];exact mem_coe.mpr hy)) (by rw [length_sort];exact hr_le)
       have hmxC:_d (LcM'.sort (· ≤ ·)) (p - 3 - (k+1))=(p - 3 - (k+1)) * gv :=
         _M (fun y hy => hLc_all y (by rw [← sort_eq LcM' (· ≤ ·)];exact mem_coe.mpr hy))
           (by rw [length_sort];clear * - hr_le;omega)
       have hLb_ge : ∀ x ∈ LbM',gv≤ x:=fun x hx => by
         rw [hLb_rep] at hx;rcases mem_cons.mp hx with rfl | hx;omega;rw [(mem_replicate.mp hx).2]
       have hmxB_ge:k * gv≤ _d (LbM'.sort (· ≤ ·)) k:=by
         have h1:k * gv≤ _f (LbM'.sort (· ≤ ·)) k:=by
           have hlen:((LbM'.sort (· ≤ ·)).take k).length=k:=List.length_take_of_le (by rw [length_sort];omega)
           have hsum:=Multiset.card_nsmul_le_sum (s:=(((LbM'.sort (· ≤ ·)).take k:List ℕ):Multiset ℕ)) (a:=gv)
             (fun x hx => hLb_ge x ((mem_sort (· ≤ ·)).mp (List.mem_of_mem_take (mem_coe.mp hx))))
           rw [show (((LbM'.sort (· ≤ ·)).take k:List ℕ):Multiset ℕ).card=k from hlen,smul_eq_mul,sum_coe] at hsum
           exact hsum
         exact le_trans h1 (_ab (pairwise_sort LbM' (· ≤ ·)) (by rw [length_sort];omega))
       have hmsB_le:_f (LbM'.sort (· ≤ ·)) (k+1)≤ (k+1) * gv+1:=by
         have htot:LbM'.sum=(m+1) * gv+1:=by rw [hLb_rep,sum_cons,sum_replicate,smul_eq_mul];ring
         have hrem:(LbM'.card - (k+1)) * gv≤ _d (LbM'.sort (· ≤ ·)) (LbM'.card - (k+1)):=by
           have hlen:((LbM'.sort (· ≤ ·)).drop (k+1)).length=LbM'.card - (k+1):=by rw [List.length_drop,length_sort]
           have hsum:=Multiset.card_nsmul_le_sum (s:=(((LbM'.sort (· ≤ ·)).drop (k+1):List ℕ):Multiset ℕ)) (a:=gv)
             (fun x hx => hLb_ge x ((mem_sort (· ≤ ·)).mp (List.mem_of_mem_drop (mem_coe.mp hx))))
           have hde:(LbM'.sort (· ≤ ·)).length - (LbM'.card - (k+1))=k+1:=by rw [length_sort];omega
           rw [show (((LbM'.sort (· ≤ ·)).drop (k+1):List ℕ):Multiset ℕ).card=LbM'.card - (k+1) from hlen,smul_eq_mul,sum_coe] at hsum
           unfold _d;rw [hde];exact hsum
         have hsp:=_aq (M:=LbM') (a:=k+1) (by omega)
         have hLb_c:LbM'.card=m+1:=by rw [hLb_rep,card_cons,card_replicate]
         have hmul:(k+1) * gv+(LbM'.card - (k+1)) * gv=(m+1) * gv:=by rw [← add_mul,Nat.add_sub_of_le (by omega),hLb_c]
         clear * - hsp htot hrem hmul;omega
       simp only [sum_zero,sum_cons,add_zero] at hL_ge hU_le;rw [hmsC] at hL_ge;rw [hmxC] at hU_le
       have hr_ge_k1:k+1≤ p - 3 - k:=by
         by_contra hlt;have hle:p - 3 - k≤ k:=by omega
         have hmul:=Nat.mul_le_mul_right gv hle;clear * - hL_ge hmxB_ge hmul hsum_e' hxm_bd hgw1;omega
       have hmul2:k * gv≤ (p - 3 - (k+1)) * gv:=Nat.mul_le_mul_right gv (by clear * - hr_ge_k1;omega)
       have h1:(k+1) * gv=k * gv+gv:=by ring
       clear * - hU_le hmsB_le hmul2 h1 he1'_3 he2'_3 hgv4;omega
   · right;refine ⟨hgv_lt,rfl,fun hgw1 hLb_all hLc_all hL_eq => ?_⟩;exfalso
     have hr_le:p - 3 - k≤ LcM'.card:=by clear * - hk1;omega
     have hk_lt_Lb:k < LbM'.card:=lt_of_lt_of_le hk2 (Nat.min_le_right _ _)
     have hms:_f (LcM'.sort (· ≤ ·)) (p - 3 - k)=(p - 3 - k) * gv :=
       _N (fun y hy => hLc_all y (by rw [← sort_eq LcM' (· ≤ ·)];exact mem_coe.mpr hy)) (by rw [length_sort];exact hr_le)
     have hmx:_d (LbM'.sort (· ≤ ·)) k=k * gv :=
       _M (fun x hx => hLb_all x (by rw [← sort_eq LbM' (· ≤ ·)];exact mem_coe.mpr hx))
         (by rw [length_sort];clear * - hk_lt_Lb;omega)
     simp only [sum_zero,sum_cons,add_zero] at hL_eq;rw [hms,hmx] at hL_eq
     have hd:(gv : ℤ) ∣ ((e1'+e2' : ℕ) - 1 : ℤ):=by
       refine ⟨(k : ℤ)+1 - ((p - 3 - k : ℕ) : ℤ),?_⟩;push_cast at hL_eq ⊢;linarith
     have hdN:gv ∣ (e1'+e2' - 1):=Int.ofNat_dvd.mp (by rw [Nat.cast_sub (by clear * - he1'_3 he2'_3;omega),Nat.cast_one];exact hd)
     have hle:=Nat.le_of_dvd (by clear * - he1'_3 he2'_3;omega) hdN
     clear * - hle hsum_e' hxm_bd hgw1;omega
 have he1_div_T : ∀ x ∈ Bp.erase a0_cov,e1 ∣ x:=fun x hx => by
   by_contra hnd;exact hcovB x hx e1 he1_Cp (fun g hg ⟨h1,h2⟩ => nodiv_of_min_elem he1_min hnd g hg ⟨h2,h1⟩)
 have he2_div_T : ∀ x ∈ Bp.erase a0_cov,e2 ∣ x:=fun x hx => by
   by_contra hnd;exact hcovB x hx e2 he2_Cp (fun g hg ⟨h1,h2⟩ => nodiv_of_min_elem he2_min hnd g hg ⟨h2,h1⟩)
 have hL_ok : ¬ (((e1::ₘe2::ₘ0:Multiset ℕ).sum+_f (LcM.sort (· ≤ ·)) (p - 3 - min (p - 3) LbM.card) : ℤ) -
     ((0:Multiset ℕ).sum+_d (LbM.sort (· ≤ ·)) (min (p - 3) LbM.card) : ℤ)≤ (gw : ℤ) - 2):=by
   intro h;exact hL_ok_raw (by simpa [_f,_d,sum_cons,sum_zero] using h)
 change _p d p q s B C
 have hcard_tot:LbM.card+LcM.card+6=p+q:=by
   have hb:=congrArg Multiset.card (show B=gw::ₘ(p1B+p2B+LbM) by rw [hB_eq,hBp_eq])
   have hc:=congrArg Multiset.card (show C=gv::ₘ(p1C+p2C+LcM) by rw [hC_eq,hCp_eq])
   simp only [card_cons,card_add] at hb hc;clear * - hb hc hBC_pq hp1_card hp2_card;omega
 have hp2B2_a0:p2B.card=2→ a0_cov ∈ p2B∧LbM≤ Bp.erase a0_cov:=fun h2 => by
   have hp2C0:p2C=0:=card_eq_zero.mp (by clear * - h2 hp2_card;omega)
   rw [hp2C0,add_zero] at hp2_eq
   have ha0_in:a0_cov ∈ p2B:=by
     by_contra hnot
     have hu_er:u2 ∈ Bp.erase a0_cov:=(mem_erase_of_ne (fun h => hnot (by rw [← h,hp2_eq];exact mem_cons_self _ _))).mpr
       (by rw [hBp_eq,hp1B0,zero_add,hp2_eq];exact mem_add.mpr (Or.inl (mem_cons_self _ _)))
     have hv_er:v2 ∈ Bp.erase a0_cov:=(mem_erase_of_ne (fun h => hnot (by rw [← h,hp2_eq];exact mem_cons_of_mem (mem_cons_self _ _)))).mpr
       (by rw [hBp_eq,hp1B0,zero_add,hp2_eq];exact mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_self _ _))))
     exact hnd_uv e1 (mem_add.mpr (Or.inr he1_Cp)) ⟨he1_div_T u2 hu_er,he1_div_T v2 hv_er⟩
   refine ⟨ha0_in,?_⟩;rw [hBp_eq,hp1B0,zero_add,erase_add_left_pos LbM ha0_in];exact le_add_left _ _
 have hex_Lb_T : ∃ x ∈ LbM,x_min≤ x:=by
   by_cases h2:p2B.card=2
   · have hpos:0 < LbM.card:=by
       have hc:=congrArg Multiset.card hBp_eq;rw [hp1B0,zero_add,card_add,h2] at hc;clear * - hc hBp3;omega
     rcases exists_mem_of_ne_zero (card_pos.mp hpos) with ⟨x,hx⟩;exact ⟨x,hx,hxm_min x (hT_eq.symm ▸ mem_of_le (hp2B2_a0 h2).2 hx)⟩
   · have hle1:p2B.card≤ 1:=by clear * - h2 hp2_card;omega
     have hLb_c2:2≤ LbM.card:=by
       have hc:=congrArg Multiset.card hBp_eq;rw [hp1B0,zero_add,card_add] at hc;clear * - hc hBp3 hle1;omega
     by_cases ha0_in:a0_cov ∈ LbM
     · have hne_er:LbM.erase a0_cov≠ 0:=by
         intro h0;have:=congrArg Multiset.card (cons_erase ha0_in).symm;rw [h0,card_cons,card_zero] at this;clear * - this hLb_c2;omega
       rcases exists_mem_of_ne_zero hne_er with ⟨x,hx⟩;refine ⟨x,mem_of_mem_erase hx,hxm_min x (hT_eq.symm ▸ ?_)⟩;rw [hBp_eq,hp1B0,zero_add,erase_add_right_pos p2B ha0_in];exact mem_add.mpr (Or.inr hx)
     · rcases exists_mem_of_ne_zero (card_pos.mp (by omega:0 < LbM.card)) with ⟨x,hx⟩
       have hne:x≠ a0_cov:=fun h => ha0_in (h ▸ hx)
       exact ⟨x,hx,hxm_min x (hT_eq.symm ▸ (mem_erase_of_ne hne).mpr (by rw [hBp_eq,hp1B0,zero_add];exact mem_add.mpr (Or.inr hx)))⟩
 have hLb_lt:LbM.card < p - 3:=by
   by_contra hge
   rw [Nat.min_eq_left (by omega),Nat.sub_self] at hL_ok
   simp only [_f,List.take_zero,List.sum_nil,sum_zero,sum_cons,add_zero] at hL_ok;rcases hex_Lb_T with ⟨x0,hx0_Lb,hx0_ge⟩
   have hmx_ge:x0≤ _d (LbM.sort (· ≤ ·)) (p - 3) :=
     le_trans (_bH hx0_Lb) (_bn _ (by clear * - hp4;omega))
   exact hL_ok (by clear * - hmx_ge hx0_ge hsum_e hgv4 hgv_lt;omega)
 rw [Nat.min_eq_right (le_of_lt hLb_lt)] at hL_ok
 have hBs:gw+(0:Multiset ℕ).sum+p2B.sum+LbM.sum=d:=by
   have:=congrArg Multiset.sum (show B=gw::ₘ(0+p2B+LbM) by rw [hB_eq,hBp_eq,hp1B0])
   rw [hB_sum,sum_cons,sum_add,sum_add] at this;clear * - this;omega
 have hCs:gv+(e1::ₘe2::ₘ0:Multiset ℕ).sum+p2C.sum+LcM.sum=d:=by
   have:=congrArg Multiset.sum (show C=gv::ₘ((e1::ₘe2::ₘ0)+p2C+LcM) by rw [hC_eq,hCp_eq,hp1C_eq])
   rw [hC_sum,sum_cons,sum_add,sum_add] at this;clear * - this;omega
 have havgL:=_az hp4 hpq hBs hCs hcard_tot hLb_lt;simp only [sum_zero,sum_cons,add_zero] at havgL hL_ok
 have hp2B2:p2B.card=2:=by
   by_contra hne
   have hle1:p2B.card≤ 1:=by clear * - hne hp2_card;omega
   have hp2B_sum:p2B.sum≤ gw:=by
     rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
     · rw [card_eq_zero.mp h0,sum_zero];exact Nat.zero_le _
     · rcases card_eq_one.mp h1 with ⟨b2,hb2⟩
       rw [hb2,sum_singleton];exact (hB_bd b2 (by rw [hBp_eq,hb2];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_singleton_self b2)))))).2
   have hp2C_sum:3≤ p2C.sum:=by
     have h1:1≤ p2C.card:=by clear * - hp2_card hle1;omega
     rcases exists_mem_of_ne_zero (card_pos.mp h1) with ⟨c2,hc2⟩
     exact le_trans (hC_bd c2 (by rw [hCp_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr hc2))))).1
       (single_le_sum (fun _ _ => Nat.zero_le _) c2 hc2)
   rcases hex_Lb_T with ⟨x0,hx0_Lb,hx0_ge⟩;have hLb_sum:x_min≤ LbM.sum:=le_trans hx0_ge (single_le_sum (fun _ _ => Nat.zero_le _) x0 hx0_Lb);clear * - havgL hL_ok hp2B_sum hp2C_sum hLb_sum hsum_e hgv4;omega
 have hp2C0:p2C=0:=card_eq_zero.mp (by clear * - hp2B2 hp2_card;omega)
 rcases hp2B2_a0 hp2B2 with ⟨ha0_p2B,hLb_le_T⟩
 have hx2_ex : ∃ x2,p2B=a0_cov::ₘx2::ₘ0∧NoDivIn (Bp+Cp) a0_cov x2:=by
   have hc:(p2B.erase a0_cov).card=1:=by rw [card_erase_of_mem ha0_p2B,Nat.pred_eq_sub_one,hp2B2]
   rcases card_eq_one.mp hc with ⟨x2,hx2⟩
   have hp2B_eq:p2B=a0_cov::ₘx2::ₘ0:=by rw [← cons_erase ha0_p2B,hx2];rfl
   have hperm:a0_cov::ₘx2::ₘ0=u2::ₘv2::ₘ0:=by rw [← hp2B_eq,← hp2_eq,hp2C0,add_zero]
   refine ⟨x2,hp2B_eq,fun g hg ⟨h1,h2⟩ => ?_⟩
   have hm:a0_cov ∈ u2::ₘv2::ₘ0:=by rw [← hperm];exact mem_cons_self _ _
   rcases mem_cons.mp hm with rfl | h'
   · have hx:=_aU hperm;subst hx;exact hnd_uv g hg ⟨h1,h2⟩
   · have ha:=mem_singleton.mp h';subst ha;have hx:=_aU (hperm.trans (cons_swap _ _ _));subst hx;exact hnd_uv g hg ⟨h2,h1⟩
 rcases hx2_ex with ⟨x2,hp2B_eq,hnd_ax2⟩
 have hLcM_eq:LcM=(Cp.erase e1).erase e2:=by
   have h1:Cp=e1::ₘe2::ₘLcM:=by rw [hCp_eq,hp1C_eq,hp2C0,add_zero];simp only [cons_add,zero_add]
   rw [h1,erase_cons_head,erase_cons_head]
 have hx2_T:x2 ∈ Bp.erase a0_cov:=by
   rw [hBp_eq,hp1B0,zero_add,hp2B_eq,erase_add_left_pos LbM (mem_cons_self _ _),erase_cons_head];exact mem_add.mpr (Or.inl (mem_singleton_self x2))

 have hclose_axmin : ∀ (LbM':Multiset ℕ),Bp=0+(a0_cov::ₘx_min::ₘ0)+LbM' →
     LbM'≤ Bp.erase a0_cov→ NoDivIn (Bp+Cp) a0_cov x_min→ _p d p q s B C:=by
   intro LbM' hBp' hLb'_T hnd_axm
   have hLb'_card:LbM'.card=LbM.card:=by
     have h1:=congrArg Multiset.card hBp_eq;have h2:=congrArg Multiset.card hBp';rw [hp1B0,zero_add,hp2B_eq] at h1;rw [zero_add] at h2;simp only [card_add,card_cons,card_zero] at h1 h2;omega
   have hLb'_lt:LbM'.card < p - 3:=by rw [hLb'_card];exact hLb_lt
   have hLb'_pos:1≤ LbM'.card:=by
     have h2:=congrArg Multiset.card hBp';rw [zero_add] at h2;simp only [card_add,card_cons,card_zero] at h2;clear * - h2 hBp3;omega
   by_cases hLb'_c2:2≤ LbM'.card
   · refine hrun_IIB1 e1 e2 a0_cov x_min (a0_cov::ₘx_min::ₘ0) 0 LbM' LcM hBp'
       (by rw [← hp1C_eq,← hp2C0];exact hCp_eq) (by simp) (by simp) hnd_e hnd_axm hsum_e ?_
     rw [Nat.min_eq_right (le_of_lt hLb'_lt)]
     have hBs':gw+(0:Multiset ℕ).sum+(a0_cov::ₘx_min::ₘ0:Multiset ℕ).sum+LbM'.sum=d:=by
       have:=congrArg Multiset.sum (show B=gw::ₘ(0+(a0_cov::ₘx_min::ₘ0)+LbM') by rw [hB_eq,hBp'])
       rw [hB_sum,sum_cons,sum_add,sum_add] at this;clear * - this;omega
     have hCs':gv+(e1::ₘe2::ₘ0:Multiset ℕ).sum+(0:Multiset ℕ).sum+LcM.sum=d:=by rw [hp2C0] at hCs;exact hCs
     have havg':=_az hp4 hpq hBs' hCs' (by rw [hLb'_card];exact hcard_tot) hLb'_lt
     have hLb'_sum:2 * x_min≤ LbM'.sum:=by
       have h1:=Multiset.card_nsmul_le_sum (s:=LbM') (a:=x_min) (fun x hx => hxm_min x (hT_eq.symm ▸ mem_of_le hLb'_T hx));rw [smul_eq_mul] at h1;exact le_trans (Nat.mul_le_mul_right x_min hLb'_c2) h1
     have ha0_le:a0_cov≤ gw:=(hB_bd a0_cov ha0_Bp).2;simp only [sum_zero,sum_cons,add_zero] at havg' ⊢;clear * - havg' hLb'_sum ha0_le hsum_e hgv4;omega
   · exfalso
     have hBp4:4≤ Bp.card:=by have:=congrArg Multiset.card hB_eq;rw [card_cons] at this;clear * - this hB5;omega
     have hLb2:2≤ LbM'.card:=by have:=congrArg Multiset.card hBp';rw [zero_add,card_add,card_cons,card_cons,card_zero] at this;clear * - this hBp4;omega
     exact hLb'_c2 hLb2

 by_cases hx2_eq:x2=x_min
 · subst hx2_eq
   exact hclose_axmin LbM (by rw [hp1B0,hp2B_eq] at hBp_eq;exact hBp_eq) hLb_le_T hnd_ax2
 ·
   have hxm_Lb:x_min ∈ LbM:=by
     have h1:x_min ∈ Bp.erase a0_cov:=hT_eq ▸ hxm_T;rw [hBp_eq,hp1B0,zero_add,hp2B_eq,erase_add_left_pos LbM (mem_cons_self _ _),erase_cons_head] at h1;rcases mem_add.mp h1 with h2 | hLb
     · exact absurd (mem_singleton.mp h2).symm hx2_eq
     · exact hLb
   by_cases hnd_axm:NoDivIn (Bp+Cp) a0_cov x_min
   ·
     have hBp':Bp=0+(a0_cov::ₘx_min::ₘ0)+(x2::ₘLbM.erase x_min):=by
       conv_lhs => rw [hBp_eq,hp1B0,hp2B_eq,← cons_erase hxm_Lb]
       simp only [← singleton_add];abel
     have hLb'_T:x2::ₘLbM.erase x_min≤ Bp.erase a0_cov:=by
       rw [hBp',zero_add,erase_add_left_pos _ (mem_cons_self _ _),erase_cons_head];exact le_add_left _ _
     exact hclose_axmin (x2::ₘLbM.erase x_min) hBp' hLb'_T hnd_axm
   ·
     have hex_g : ∃ g ∈ Bp+Cp,g ∣ a0_cov∧g ∣ x_min:=by
       by_contra h;push Not at h;exact hnd_axm (fun g hg ⟨h1,h2⟩ => h g hg h1 h2)
     rcases hex_g with ⟨g,hg_M,hg_a0,hg_xm⟩;rcases _bw hM3 hg_M with ⟨g0,hg0_M,hg0_g,hg0_min⟩;have hg0_a0:g0 ∣ a0_cov:=dvd_trans hg0_g hg_a0;have hg0_xm:g0 ∣ x_min:=dvd_trans hg0_g hg_xm;have hg0_3:3≤ g0:=hM3 g0 hg0_M;have hg0_nx2 : ¬ g0 ∣ x2:=fun h => hnd_ax2 g0 hg0_M ⟨hg0_a0,h⟩;have hg0_ne_e1:g0≠ e1:=fun h => hg0_nx2 (h ▸ he1_div_T x2 hx2_T);have hg0_ne_e2:g0≠ e2:=fun h => hg0_nx2 (h ▸ he2_div_T x2 hx2_T)
     have hg0_ne_xm:g0≠ x_min:=fun h => by
       subst h;exact hnd_ax2 e1 (mem_add.mpr (Or.inr he1_Cp)) ⟨dvd_trans he1_xm hg0_a0,he1_div_T x2 hx2_T⟩
     have hg0_lt_xm:g0 < x_min:=lt_of_le_of_ne (Nat.le_of_dvd (by clear * - hxm_bd;omega) hg0_xm) hg0_ne_xm
     have hnd_g0x2:NoDivIn (Bp+Cp) g0 x2:=nodiv_of_min_elem hg0_min hg0_nx2

     have hg0_ne_a0:g0≠ a0_cov:=fun h => by
       subst h;have hnd_g0_e1 : ¬ g0 ∣ e1:=fun hd => hg0_ne_e1 (he1_min g0 hg0_M hd);have hnd_e1_g0 : ¬ e1 ∣ g0:=fun hd => hnd_ax2 e1 (mem_add.mpr (Or.inr he1_Cp)) ⟨hd,he1_div_T x2 hx2_T⟩;have hnd_g0_e2 : ¬ g0 ∣ e2:=fun hd => hg0_ne_e2 (he2_min g0 hg0_M hd);have hnd_e2_g0 : ¬ e2 ∣ g0:=fun hd => hnd_ax2 e2 (mem_add.mpr (Or.inr he2_Cp)) ⟨hd,he2_div_T x2 hx2_T⟩
       have hs1:g0+e1+2≤ x_min:=div_pair_sum_add_two_le hg0_3 he1_3 (by clear * - hxm_bd;omega) hg0_xm he1_xm hnd_g0_e1 hnd_e1_g0
       have hs2:g0+e2+2≤ x_min:=div_pair_sum_add_two_le hg0_3 he2_3 (by clear * - hxm_bd;omega) hg0_xm he2_xm hnd_g0_e2 hnd_e2_g0
       have h3sum:e1+e2+g0≤ x_min+gv - 4:=by
         by_cases hmin_le:min e1 e2≤ gv - 2
         · rcases le_total e1 e2 with h12 | h21
           · rw [min_eq_left h12] at hmin_le;clear * - hs2 hmin_le hgv4;omega
           · rw [min_eq_right h21] at hmin_le;clear * - hs1 hmin_le hgv4;omega
         ·
           have he12_sum:e1+e2=2 * gv - 1:=by clear * - hmin_le he12_le_gv he12_ne;omega
           have hcop:Nat.Coprime (gv - 1) gv:=by
             have:=Nat.coprime_self_add_left.mpr (Nat.coprime_one_left (gv - 1))
             rwa [show (gv - 1)+1=gv by clear * - hgv4;omega,Nat.coprime_comm] at this
           have hd_prod:(gv - 1) * gv ∣ x_min:=by
             have h1:(gv - 1) ∣ x_min:=by
               have:e1=gv - 1∨e2=gv - 1:=by clear * - hmin_le he12_le_gv he12_ne;omega
               rcases this with rfl | rfl;exact he1_xm;exact he2_xm
             have h2:gv ∣ x_min:=by
               have:e1=gv∨e2=gv:=by clear * - hmin_le he12_le_gv he12_ne;omega
               rcases this with rfl | rfl;exact he1_xm;exact he2_xm
             exact hcop.mul_dvd_of_dvd_of_dvd h1 h2
           have h2g0:2 * g0≤ x_min:=by
             rcases hg0_xm with ⟨k,hk⟩
             have hk2:2≤ k:=by
               by_contra hlt;have:k=0∨k=1:=by omega
               rcases this with rfl | rfl
               · rw [mul_zero] at hk;clear * - hk hxm_bd;omega
               · rw [mul_one] at hk;exact hg0_ne_xm hk.symm
             have:=Nat.mul_le_mul_left g0 hk2;rw [mul_comm] at this;clear * - this hk;omega
           by_cases hgv5:5≤ gv
           · have hxm_ge:(gv - 1) * gv≤ x_min:=Nat.le_of_dvd (by clear * - hxm_bd;omega) hd_prod
             have hq:2 * gv+6≤ (gv - 1) * gv:=by
               have h1:gv=(gv - 1)+1:=by clear * - hgv5;omega
               have h2:4≤ gv - 1:=by clear * - hgv5;omega
               calc 2 * gv+6=2 * (gv - 1)+8:=by clear * - h1;omega
                 _≤ 4 * (gv - 1)+(gv - 1):=by clear * - h2;omega
                 _=5 * (gv - 1):=by ring
                 _≤ gv * (gv - 1):=Nat.mul_le_mul_right _ hgv5
                 _=(gv - 1) * gv:=mul_comm _ _
             clear * - h2g0 hxm_ge hq he12_sum hgv5;omega
           · have hgv_eq4:gv=4:=by clear * - hgv4 hgv5;omega
             have hxm_ne12:x_min≠ 12:=fun h12 => by
               rw [h12] at hg0_xm
               have hg0_le6:g0≤ 6:=by clear * - h2g0 h12;omega
               have h34:(e1=3∧e2=4)∨(e1=4∧e2=3):=by clear * - hgv_eq4 hmin_le he12_le_gv he12_ne;omega
               clear * - hg0_3 hg0_le6 hg0_xm hnd_g0_e1 hnd_e1_g0 hnd_g0_e2 hnd_e2_g0 h34
               rcases h34 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> interval_cases g0 <;> simp_all
             have h12_dvd:12 ∣ x_min:=by rw [hgv_eq4] at hd_prod;simpa using hd_prod
             have hxm_ge24:24≤ x_min:=by
               rcases h12_dvd with ⟨k,hk⟩
               have hk2:2≤ k:=by
                 by_contra hlt
                 have:k=0∨k=1:=by omega
                 rcases this with rfl | rfl
                 · rw [mul_zero] at hk;clear * - hk hxm_bd;omega
                 · rw [mul_one] at hk;exact hxm_ne12 hk
               clear * - hk hk2;omega
             clear * - h2g0 hxm_ge24 he12_sum hgv_eq4;omega
       have hLb_sum:x_min≤ LbM.sum:=single_le_sum (fun _ _ => Nat.zero_le _) x_min hxm_Lb;have hx2_le:x2≤ gw:=(hB_bd x2 (mem_of_mem_erase hx2_T)).2;rw [hp2B_eq,hp2C0] at havgL;simp only [sum_cons,sum_zero,add_zero] at havgL;clear * - havgL hL_ok h3sum hLb_sum hx2_le hgv4;omega

     have hg0_notBp:g0 ∉ Bp:=fun h => by
       have h1:=hxm_min g0 (hT_eq.symm ▸ (mem_erase_of_ne hg0_ne_a0).mpr h);clear * - h1 hg0_lt_xm;omega
     have hg0_Cp:g0 ∈ Cp:=(mem_add.mp hg0_M).resolve_left hg0_notBp
     have hg0_Lc:g0 ∈ LcM:=by
       rw [hCp_eq,hp1C_eq,hp2C0,add_zero] at hg0_Cp;rcases mem_add.mp hg0_Cp with h12 | hLc
       · rcases mem_cons.mp h12 with rfl | h';exact absurd rfl hg0_ne_e1;exact absurd (mem_singleton.mp h') hg0_ne_e2
       · exact hLc
     have hBp':Bp=0+(x2::ₘ0)+(a0_cov::ₘLbM):=by
       rw [hBp_eq,hp1B0,hp2B_eq];simp only [← singleton_add];abel
     have hCp':Cp=(e1::ₘe2::ₘ0)+(g0::ₘ0)+LcM.erase g0:=by
       conv_lhs => rw [hCp_eq,hp1C_eq,hp2C0,add_zero,← cons_erase hg0_Lc]
       simp only [← singleton_add];abel
     refine hrun_IIB1 e1 e2 x2 g0 (x2::ₘ0) (g0::ₘ0) (a0_cov::ₘLbM) (LcM.erase g0)
       hBp' hCp' (by simp) (by simp) hnd_e (fun g hg ⟨h1,h2⟩ => hnd_g0x2 g hg ⟨h2,h1⟩) hsum_e ?_
     by_cases hge:p - 3≤ (a0_cov::ₘLbM).card
     · rw [Nat.min_eq_left hge,Nat.sub_self];simp only [_f,List.take_zero,List.sum_nil,sum_zero,sum_cons,add_zero];have hxm_in':x_min ∈ a0_cov::ₘLbM:=mem_cons_of_mem hxm_Lb
       have hmx_ge:x_min≤ _d ((a0_cov::ₘLbM).sort (· ≤ ·)) (p - 3) :=
         le_trans (_bH hxm_in') (_bn _ (by clear * - hp4;omega))
       clear * - hmx_ge hsum_e hgv4 hgv_lt;omega
     · have hlt':(a0_cov::ₘLbM).card < p - 3:=by omega
       rw [Nat.min_eq_right (le_of_lt hlt')]
       have hBs':gw+(0:Multiset ℕ).sum+(x2::ₘ0:Multiset ℕ).sum+(a0_cov::ₘLbM).sum=d:=by
         have:=congrArg Multiset.sum (show B=gw::ₘ(0+(x2::ₘ0)+(a0_cov::ₘLbM)) by rw [hB_eq,hBp'])
         rw [hB_sum,sum_cons,sum_add,sum_add] at this;clear * - this;omega
       have hCs':gv+(e1::ₘe2::ₘ0:Multiset ℕ).sum+(g0::ₘ0:Multiset ℕ).sum+(LcM.erase g0).sum=d:=by
         have:=congrArg Multiset.sum (show C=gv::ₘ((e1::ₘe2::ₘ0)+(g0::ₘ0)+LcM.erase g0) by rw [hC_eq,hCp'])
         rw [hC_sum,sum_cons,sum_add,sum_add] at this;clear * - this;omega
       have hct':(a0_cov::ₘLbM).card+(LcM.erase g0).card+6=p+q:=by
         have hb:=congrArg Multiset.card (show B=gw::ₘ(0+(x2::ₘ0)+(a0_cov::ₘLbM)) by rw [hB_eq,hBp'])
         have hc:=congrArg Multiset.card (show C=gv::ₘ((e1::ₘe2::ₘ0)+(g0::ₘ0)+LcM.erase g0) by rw [hC_eq,hCp'])
         simp only [card_cons,card_add,card_zero] at hb hc ⊢;clear * - hb hc hBC_pq;omega
       have havg':=_az hp4 hpq hBs' hCs' hct' hlt';have hx2_le:x2≤ gw:=(hB_bd x2 (mem_of_mem_erase hx2_T)).2
       have hLb'_sum:x_min+3≤ (a0_cov::ₘLbM).sum:=by
         rw [sum_cons];have h1:3≤ a0_cov:=(hB_bd a0_cov ha0_Bp).1;have h2:x_min≤ LbM.sum:=single_le_sum (fun _ _ => Nat.zero_le _) x_min hxm_Lb;clear * - h1 h2;omega
       simp only [sum_zero,sum_cons,add_zero] at havg' hLb'_sum ⊢;clear * - havg' hx2_le hLb'_sum hsum_e hg0_3 hgv4;omega

private lemma sl_H4_H3__am {d w1 : ℕ} {br cr:Multiset ℕ}
   (hw1:1≤ w1) (hcr_ne:cr≠ 0)
   (hbr_pos : ∀ x ∈ br,0 < x) (hcr_pos : ∀ y ∈ cr,0 < y)
   (hbsum:w1+br.sum=d) (hcsum:cr.sum=d)
   (hgn:((w1::ₘbr)+cr).gcd ∉ br+cr) :
   _e d (w1::ₘbr) cr:=by
 have hbr_pos' : ∀ x ∈ w1::ₘbr,0 < x:=fun x hx => by
   rcases mem_cons.mp hx with rfl | h
   · clear * - hw1;omega
   · exact hbr_pos x h
 apply _v ((w1::ₘbr).card+cr.card) rfl cons_ne_zero
   hcr_ne hbr_pos' hcr_pos (by rw [sum_cons];exact hbsum) hcsum
 set g:=((w1::ₘbr)+cr).gcd
 have hge2g : ∀ x ∈ br+cr,2 * g≤ x:=by
   intro x hx
   have hpos:0 < x:=by
     rcases mem_add.mp hx with h | h
     · exact hbr_pos x h
     · exact hcr_pos x h
   have hdvd:g ∣ x:=by
     apply gcd_dvd;rcases mem_add.mp hx with h | h
     · exact mem_add.mpr (Or.inl (mem_cons_of_mem h))
     · exact mem_add.mpr (Or.inr h)
   have hxne:x≠ g:=fun heq => hgn (heq ▸ hx);rcases hdvd with ⟨k,rfl⟩
   have hk2:2≤ k:=by
     by_contra hlt
     have hk01:k=0∨k=1:=by clear * - hlt;omega
     rcases hk01 with rfl | rfl
     · simp at hpos
     · simp at hxne
   exact le_trans (by rw [mul_comm]) (Nat.mul_le_mul_left g hk2)
 have hsb:2 * g * br.card≤ br.sum :=
   _g (fun x hx => hge2g x (mem_add.mpr (Or.inl hx)))
 have hsc:2 * g * cr.card≤ cr.sum :=
   _g (fun y hy => hge2g y (mem_add.mpr (Or.inr hy)))
 have hcard:(w1::ₘbr).card+cr.card - 1=br.card+cr.card:=by
   rw [card_cons];omega
 rw [hcard]
 have htot:2 * (g * (br.card+cr.card))≤ br.sum+cr.sum:=by
   have:2 * (g * (br.card+cr.card))=2 * g * br.card+2 * g * cr.card:=by ring
   clear * - this hsb hsc;omega
 clear * - htot hbsum hcsum hw1;omega

private lemma sl_H4_H3__bN {d p q s_rem gw gv f1 k a1 b1 a2 b2 : ℕ}
   {B C Bp Cp p1B p1C p2B p2C LbM LcM:Multiset ℕ}
   (hgv4:4≤ gv) (hgvw:gv≤ gw) (hgw_le:gw≤ gv+1) (hp4:4≤ p) (hpq:p≤ q) (hf1:f1=p∨f1=q)
   (hB_eq:B=gw::ₘBp) (hC_eq:C=gv::ₘCp)
   (hBp_eq:Bp=p1B+p2B+LbM) (hCp_eq:Cp=p1C+p2C+LcM)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hpq_s:p+q+s_rem=d)
   (hBC_pq:B.card+C.card=p+q) (_hBp3:3≤ Bp.card)
   (hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ gw) (hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ gv)
   (hp1_card:p1B.card+p1C.card=2) (hp2_card:p2B.card+p2C.card=2)
   (hp1_le:a1::ₘb1::ₘ0≤ p1B+p1C) (hnd1:NoDivIn (Bp+Cp) a1 b1)
   (hp2_le:a2::ₘb2::ₘ0≤ p2B+p2C) (hnd2:NoDivIn (Bp+Cp) a2 b2)
   (hk_lo:f1 - 3 - min (f1 - 3) LcM.card≤ k) (hk_lt:k < min (f1 - 3) LbM.card)
   (hL_ge:(gw : ℤ) - 1≤ (p1C.sum+_f (LcM.sort (· ≤ ·)) (f1 - 3 - k) : ℤ) -
     (p1B.sum+_d (LbM.sort (· ≤ ·)) k : ℤ))
   (hU_le:(p1C.sum+_d (LcM.sort (· ≤ ·)) (f1 - 3 - (k+1)) : ℤ) -
     (p1B.sum+_f (LbM.sort (· ≤ ·)) (k+1) : ℤ)≤ -((gv : ℤ) - 1))
   (hL_fail : ¬ (((LcM.sort (· ≤ ·))[0]'(by rw [length_sort];have:=lt_of_lt_of_le hk_lt (Nat.min_le_left _ _);clear * - this hk_lo;omega) : ℤ) ≤
     (gw : ℤ)+((p1C.sum+_f (LcM.sort (· ≤ ·)) (f1 - 3 - k) : ℤ) - (p1B.sum+_d (LbM.sort (· ≤ ·)) k : ℤ) - (gw : ℤ)) - 1 ∧
     ((LbM.sort (· ≤ ·))[0]'(by rw [length_sort];have:=lt_of_lt_of_le hk_lt (Nat.min_le_right _ _);clear * - this;omega) : ℤ) ≠
     (gv : ℤ)+((p1C.sum+_f (LcM.sort (· ≤ ·)) (f1 - 3 - k) : ℤ) - (p1B.sum+_d (LbM.sort (· ≤ ·)) k : ℤ) - (gw : ℤ))))
   (hU_fail : ¬ (((LcM.sort (· ≤ ·))[0]'(by rw [length_sort];have:=lt_of_lt_of_le hk_lt (Nat.min_le_left _ _);clear * - this hk_lo;omega) : ℤ) ≤
     (gw : ℤ)+(-((p1C.sum+_d (LcM.sort (· ≤ ·)) (f1 - 3 - (k+1)) : ℤ) - (p1B.sum+_f (LbM.sort (· ≤ ·)) (k+1) : ℤ)) - (gv : ℤ)) - 1 ∧
     ((LbM.sort (· ≤ ·))[0]'(by rw [length_sort];have:=lt_of_lt_of_le hk_lt (Nat.min_le_right _ _);clear * - this;omega) : ℤ) ≠
     (gv : ℤ)+(-((p1C.sum+_d (LcM.sort (· ≤ ·)) (f1 - 3 - (k+1)) : ℤ) - (p1B.sum+_f (LbM.sort (· ≤ ·)) (k+1) : ℤ)) - (gv : ℤ))))
   (hcov :
     (∃ a0 ∈ Bp,(∀ x ∈ Bp.erase a0,∀ y ∈ Cp,¬ NoDivIn (Bp+Cp) x y) ∧
       (gw=gv→ ∀ y ∈ Cp,y≤ gv - 1) ∧
       (LbM.card=1→ (∀ y ∈ LcM,y=gv - 1)→ gw=gv→ (∀ x ∈ LbM,x=gv)→ False) ∧
       (LbM.card=1→ (∀ y ∈ LcM,y=gv)→ gw=gv+1→ (∀ x ∈ LbM,x=gv+1)→ False) ∧
       (gw=gv+1→ (∀ y ∈ LcM,y=gv)→ (∃ m,LbM=(gv - 1)::ₘMultiset.replicate m gv)→ False) ∧
       (gw=gv+1→ (∀ y ∈ LcM,y=gv)→ (∃ m,LbM=(gv+1)::ₘMultiset.replicate m gv)→ False) ∧
       (gw=gv→ (∀ y ∈ LcM,y=gv - 1)→ (∃ m,1≤ m∧LbM=gv::ₘMultiset.replicate m (gv - 1))→ False)) ∨
     (∃ c0 ∈ Cp,(∀ x ∈ Bp,∀ y ∈ Cp.erase c0,¬ NoDivIn (Bp+Cp) x y) ∧
       (LcM.card=1→ (∀ y ∈ LcM,y=gv)→ (∃ x ∈ LbM,∃ y ∈ LcM,NoDivIn (Bp+Cp) x y)→ False) ∧
       (gw=gv→ (∀ x ∈ LbM,x=gv)→ (∃ m,LcM=(gv - 1)::ₘMultiset.replicate m gv) →
         (∃ x ∈ LbM,∃ y ∈ LcM,NoDivIn (Bp+Cp) x y)→ False) ∧
       (gw=gv→ (∀ x ∈ LbM,x=gv - 1)→ (∃ m,1≤ m∧LcM=gv::ₘMultiset.replicate m (gv - 1)) →
         (∃ x ∈ LbM,∃ y ∈ LcM,NoDivIn (Bp+Cp) x y)→ False) ∧
       (gw=gv→ LcM.card=1→ (∀ y ∈ LcM,y=gv - 1) →
         (∃ x ∈ LbM,∃ y ∈ LcM,NoDivIn (Bp+Cp) x y)→ False)))

   (hmod1 :
     gv < gw∧p1B=0∧(gw=gv+1→ (∀ x ∈ LbM,x=gv)→ (∀ y ∈ LcM,y=gv) →
         (p1C.sum+_f (LcM.sort (· ≤ ·)) (f1 - 3 - k) : ℤ) - (p1B.sum+_d (LbM.sort (· ≤ ·)) k : ℤ)=(gv : ℤ)+1 →
         _p d p q s_rem B C)) :
   _p d p q s_rem B C:=by
 have hM3 : ∀ g ∈ Bp+Cp,3≤ g:=fun g hg => by
   rcases mem_add.mp hg with h | h;exact (hB_bd g h).1;exact (hC_bd g h).1
 set Lb:=LbM.sort (· ≤ ·);set Lc:=LcM.sort (· ≤ ·)
 have hLb_len:Lb.length=LbM.card:=length_sort (· ≤ ·)
 have hLc_len:Lc.length=LcM.card:=length_sort (· ≤ ·)
 have hLb_s:Lb.Pairwise (· ≤ ·):=pairwise_sort LbM (· ≤ ·)
 have hLc_s:Lc.Pairwise (· ≤ ·):=pairwise_sort LcM (· ≤ ·)
 have hLb_coe:(Lb:Multiset ℕ)=LbM:=sort_eq LbM (· ≤ ·)
 have hLc_coe:(Lc:Multiset ℕ)=LcM:=sort_eq LcM (· ≤ ·)
 set r:=f1 - 3 - k
 have hk_lt_Lb:k < Lb.length:=by rw [hLb_len];exact lt_of_lt_of_le hk_lt (Nat.min_le_right _ _)
 have hk_lt_m1:k < f1 - 3:=lt_of_lt_of_le hk_lt (Nat.min_le_left _ _)
 have hr_ge1:1≤ r:=by dsimp [r];clear * - hk_lt_m1;omega
 have hr_le_Lc:r≤ Lc.length:=by rw [hLc_len];dsimp [r];clear * - hk_lo;omega
 have hr_sub:f1 - 3 - (k+1)=r - 1:=by dsimp [r];clear * - hk_lt_m1;omega
 have hLb_pos:0 < Lb.length:=by clear * - hk_lt_Lb;omega
 have hLc_pos:0 < Lc.length:=by clear * - hr_ge1 hr_le_Lc;omega
 set b0:=Lb[0]'hLb_pos;set c0:=Lc[0]'hLc_pos
 have hb0_in:b0 ∈ LbM:=by rw [← hLb_coe];exact mem_coe.mpr (getElem_mem hLb_pos)
 have hc0_in:c0 ∈ LcM:=by rw [← hLc_coe];exact mem_coe.mpr (getElem_mem hLc_pos)
 have hb0_min : ∀ x ∈ LbM,b0≤ x:=fun x hx => by
   have hx':x ∈ Lb:=(mem_sort (· ≤ ·)).mpr hx
   rcases List.mem_iff_getElem.mp hx' with ⟨i,hi,rfl⟩;exact _y hLb_s (Nat.zero_le i) hi
 have hc0_min : ∀ y ∈ LcM,c0≤ y:=fun y hy => by
   have hy':y ∈ Lc:=(mem_sort (· ≤ ·)).mpr hy
   rcases List.mem_iff_getElem.mp hy' with ⟨i,hi,rfl⟩;exact _y hLc_s (Nat.zero_le i) hi
 have hb0_bd:=hB_bd b0 (by rw [hBp_eq];exact mem_add.mpr (Or.inr hb0_in))
 have hc0_bd:=hC_bd c0 (by rw [hCp_eq];exact mem_add.mpr (Or.inr hc0_in))
 have hstepB:_f Lb (k+1)≤ b0+_d Lb k:=by
   have:=_Z hLb_s hk_lt_Lb;clear * - this;omega
 have hstepC:_f Lc r≤ c0+_d Lc (r - 1):=by
   have h1:=_Z hLc_s (show r - 1 < Lc.length by clear * - hr_ge1 hr_le_Lc;omega)
   rw [show r - 1+1=r by clear * - hr_ge1;omega] at h1;clear * - h1;omega
 set sL : ℤ := (p1C.sum+_f Lc r : ℤ) - (p1B.sum+_d Lb k : ℤ) - (gw : ℤ);set sU : ℤ := -((p1C.sum+_d Lc (r - 1) : ℤ) - (p1B.sum+_f Lb (k+1) : ℤ)) - (gv : ℤ)
 have hsL_lo : -1≤ sL:=by dsimp [sL];clear * - hL_ge;omega
 have hsU_lo : -1≤ sU:=by dsimp [sU];rw [hr_sub] at hU_le;clear * - hU_le;omega
 have hsum_s:sL+sU≤ ((b0 : ℤ) - (gw : ℤ))+((c0 : ℤ) - (gv : ℤ)):=by
   dsimp [sL,sU];clear * - hstepB hstepC;omega
 have hgap2:(gw - b0)+(gv - c0)≤ 2:=by clear * - hsum_s hsL_lo hsU_lo hb0_bd hc0_bd;omega
 have hL_fail' : ¬ ((c0 : ℤ)≤ (gw : ℤ)+sL - 1∧(b0 : ℤ)≠ (gv : ℤ)+sL):=hL_fail
 have hU_fail' : ¬ ((c0 : ℤ)≤ (gw : ℤ)+sU - 1∧(b0 : ℤ)≠ (gv : ℤ)+sU):=by
   dsimp [sU,c0,b0,Lb,Lc];rw [← hr_sub];exact hU_fail

 have hclose_all_eq : ∀ m0,(m0=gv - 1∨m0=gv)→ (∀ x ∈ LbM,x=m0)→ (∀ y ∈ LcM,y=m0) →
     _p d p q s_rem B C:=by
   intro m0 hm0 hLb_all hLc_all
   have hm0_pos:0 < m0:=by rcases hm0 with h | h <;> (clear * - h hgv4;omega)
   have hms_Lc:_f Lc r=r * m0:=_N (fun y hy => hLc_all y (by rw [← hLc_coe];exact mem_coe.mpr hy)) hr_le_Lc
   have hmx_Lb:_d Lb k=k * m0:=_M (fun x hx => hLb_all x (by rw [← hLb_coe];exact mem_coe.mpr hx)) (by clear * - hk_lt_Lb;omega)
   have hms_Lb:_f Lb (k+1)=(k+1) * m0:=_N (fun x hx => hLb_all x (by rw [← hLb_coe];exact mem_coe.mpr hx)) (by clear * - hk_lt_Lb;omega)
   have hmx_Lc:_d Lc (r - 1)=(r - 1) * m0:=_M (fun y hy => hLc_all y (by rw [← hLc_coe];exact mem_coe.mpr hy)) (by clear * - hr_ge1 hr_le_Lc;omega)
   have hb0_eq:b0=m0:=hLb_all b0 hb0_in;have hc0_eq:c0=m0:=hLc_all c0 hc0_in
   have hsL_sU:sL+sU=2 * (m0 : ℤ) - (gw : ℤ) - (gv : ℤ):=by
     have h1:((r : ℤ) * (m0 : ℤ) - ((r - 1 : ℕ) : ℤ) * (m0 : ℤ))=(m0 : ℤ):=by
       have:(r : ℤ) - ((r - 1 : ℕ) : ℤ)=1:=by clear * - hr_ge1;omega
       nlinarith only [this]
     have h2:(((k+1 : ℕ) : ℤ) * (m0 : ℤ) - (k : ℤ) * (m0 : ℤ))=(m0 : ℤ):=by push_cast;ring
     have hsL_eq1:sL=(p1C.sum : ℤ)+(r : ℤ) * (m0 : ℤ) - ((p1B.sum : ℤ)+(k : ℤ) * (m0 : ℤ)) - (gw : ℤ):=by
       dsimp [sL];rw [hms_Lc,hmx_Lb];push_cast;ring
     have hsU_eq1:sU = -((p1C.sum : ℤ)+((r - 1 : ℕ) : ℤ) * (m0 : ℤ) - ((p1B.sum : ℤ)+((k+1 : ℕ) : ℤ) * (m0 : ℤ))) - (gv : ℤ):=by
       dsimp [sU];rw [hms_Lb,hmx_Lc];push_cast;ring
     clear * - hsL_eq1 hsU_eq1 h1 h2;linarith
   have hL_val:(p1C.sum : ℤ) - (p1B.sum : ℤ)+((r : ℤ) - (k : ℤ)) * (m0 : ℤ)=(gw : ℤ)+sL:=by
     dsimp [sL];rw [hms_Lc,hmx_Lb];push_cast;ring

   have hcases:(gw=gv∧m0=gv - 1∧sL = -1)∨(gw=gv∧m0=gv∧sL=0) ∨
       (gw=gv+1∧m0=gv∧sL = -1)∨(gw=gv+1∧m0=gv∧sL=0∧sU = -1):=by
     rcases hm0 with hm0_eq | hm0_eq
     · by_cases hge:gw=gv
       · left;refine ⟨hge,hm0_eq,?_⟩;clear * - hge hm0_eq hsL_sU hsL_lo hsU_lo hgv4;omega
       · exfalso;clear * - hgvw hgw_le hge hm0_eq hsL_sU hsL_lo hsU_lo hgv4;omega
     · by_cases hge:gw=gv
       · right;left;refine ⟨hge,hm0_eq,?_⟩;rw [hb0_eq,hc0_eq,hm0_eq,hge] at hL_fail' hU_fail';clear * - hge hm0_eq hsL_sU hsL_lo hsU_lo hL_fail' hU_fail';omega
       · have hgw1:gw=gv+1:=by clear * - hgvw hgw_le hge;omega
         rw [hb0_eq,hc0_eq,hm0_eq,hgw1] at hL_fail' hU_fail'
         have:sL = -1∨(sL=0∧sU = -1):=by clear * - hgw1 hm0_eq hsL_sU hsL_lo hsU_lo hL_fail' hU_fail';omega
         rcases this with hs | ⟨hs1,hs2⟩
         · exact Or.inr (Or.inr (Or.inl ⟨hgw1,hm0_eq,hs⟩))
         · exact Or.inr (Or.inr (Or.inr ⟨hgw1,hm0_eq,hs1,hs2⟩))
   rcases hmod1 with ⟨hgv_lt,hp1B0,hclose_p1⟩
   ·
     rcases hcases with ⟨hgw0,hm0_eq,hsL_eq⟩ | ⟨hgw0,hm0_eq,hsL_eq⟩ | ⟨hgw1,hm0_eq,hsL_eq⟩ | ⟨hgw1,hm0_eq,hsL_eq,_⟩
     · exfalso;clear * - hgw0 hgv_lt;omega
     · exfalso;clear * - hgw0 hgv_lt;omega
     · subst hgw1;have hLb_gv : ∀ x ∈ LbM,x=gv:=fun x hx => (hLb_all x hx).trans hm0_eq;have hLc_gv : ∀ y ∈ LcM,y=gv:=fun y hy => (hLc_all y hy).trans hm0_eq
       have hL_eq:(p1C.sum+_f (LcM.sort (· ≤ ·)) (f1 - 3 - k) : ℤ) - (p1B.sum+_d (LbM.sort (· ≤ ·)) k : ℤ)=(gv : ℤ):=by
         dsimp [sL,r,Lb,Lc] at hsL_eq;clear * - hsL_eq;omega
       exact _bg hgv4 hp4 hpq hf1 hB_eq hC_eq hBp_eq hCp_eq hB_sum hC_sum hpq_s
         hBC_pq hB_bd hC_bd hp1_card hp1B0 hp1_le hnd1 hLb_gv hLc_gv hk_lo hk_lt hL_eq
     · have hLb_gv : ∀ x ∈ LbM,x=gv:=fun x hx => (hLb_all x hx).trans hm0_eq;have hLc_gv : ∀ y ∈ LcM,y=gv:=fun y hy => (hLc_all y hy).trans hm0_eq
       exact hclose_p1 hgw1 hLb_gv hLc_gv (by dsimp [sL] at hsL_eq;clear * - hsL_eq hgw1;omega)
 have hc0_ge_m1:gv - 1≤ c0:=by
   clear * - hsum_s hsL_lo hsU_lo hL_fail' hgvw hb0_bd hc0_bd hgv4;omega

 by_cases hbc_eq:b0=c0
 ·
   have hc0_cases:(c0=gv - 1∧gw=gv)∨c0=gv:=by
     clear * - hbc_eq hgap2 hgvw hgw_le hb0_bd hc0_bd;omega
   rcases hc0_cases with ⟨hc0_m1,hgw0⟩ | hc0_gv
   · exfalso;have:=hmod1.1;clear * - this hgw0;omega
   ·
     have hb0_gv:b0=gv:=by clear * - hbc_eq hc0_gv;omega
     have hLc_all : ∀ y ∈ LcM,y=gv:=fun y hy => by
       have h1:=hc0_min y hy;have h2:=(hC_bd y (by rw [hCp_eq];exact mem_add.mpr (Or.inr hy))).2
       clear * - h1 h2 hc0_gv;omega
     by_cases hLb_all : ∀ x ∈ LbM,x=gv
     · exact hclose_all_eq gv (Or.inr rfl) hLb_all hLc_all
     ·
       exfalso;push Not at hLb_all;rcases hLb_all with ⟨x,hx_Lb,hx_ne⟩
       have hx_eq:x=gv+1:=by
         have h1:=hb0_min x hx_Lb;have h2:=(hB_bd x (by rw [hBp_eq];exact mem_add.mpr (Or.inr hx_Lb))).2
         clear * - h1 h2 hx_ne hb0_gv hgw_le;omega
       have hgw1:gw=gv+1:=by
         have h2:=(hB_bd x (by rw [hBp_eq];exact mem_add.mpr (Or.inr hx_Lb))).2
         clear * - h2 hx_eq hgw_le;omega
       have hnd_1:NoDivIn (Bp+Cp) (gv+1) gv:=_K hM3 (by omega) (by omega)
       rcases hcov with ⟨a0,_,hcovB,_,_,_,_,hB_rep_p1,_⟩ | ⟨c0_v,_,hcovC,hC_c1_gv,_,_,_⟩
       ·
         have ha0_eq:gv+1=a0:=by
           by_contra hne
           exact hcovB (gv+1) ((mem_erase_of_ne hne).mpr (by rw [hBp_eq];exact mem_add.mpr (Or.inr (hx_eq ▸ hx_Lb))))
             gv (by rw [hCp_eq];exact mem_add.mpr (Or.inr (hc0_gv ▸ hc0_in))) hnd_1
         have her_all : ∀ z ∈ LbM.erase (gv+1),z=gv:=fun z hz => by
           have h1:=hb0_min z (mem_of_mem_erase hz)
           have h2:=(hB_bd z (by rw [hBp_eq];exact mem_add.mpr (Or.inr (mem_of_mem_erase hz)))).2
           by_contra hne
           have hz1:z=gv+1:=by clear * - h1 h2 hne hb0_gv hgw1;omega
           have hz_Bp:z ∈ Bp.erase a0:=by
             rw [← ha0_eq,hBp_eq,erase_add_right_pos (p1B+p2B) (hx_eq ▸ hx_Lb)];exact mem_add.mpr (Or.inr hz)
           exact hcovB z hz_Bp gv (by rw [hCp_eq];exact mem_add.mpr (Or.inr (hc0_gv ▸ hc0_in))) (hz1 ▸ hnd_1)
         have hgp1_Lb:gv+1 ∈ LbM:=hx_eq ▸ hx_Lb;refine hB_rep_p1 hgw1 hLc_all ⟨(LbM.erase (gv+1)).card,?_⟩
         conv_lhs => rw [← cons_erase hgp1_Lb,_j her_all]
       ·
         have hc0v_eq:gv=c0_v:=by
           by_contra hne
           exact hcovC (gv+1) (by rw [hBp_eq];exact mem_add.mpr (Or.inr (hx_eq ▸ hx_Lb)))
             gv ((mem_erase_of_ne hne).mpr (by rw [hCp_eq];exact mem_add.mpr (Or.inr (hc0_gv ▸ hc0_in)))) hnd_1
         have hLc_c1:LcM.card=1:=by
           by_contra hne
           have h2:2≤ LcM.card:=by have:=card_pos.mpr (_s hc0_in);clear * - this hne;omega
           have hne_er:LcM.erase gv≠ 0:=by
             intro h0;have:=congrArg Multiset.card (cons_erase (hc0_gv ▸ hc0_in)).symm;rw [h0,card_cons,card_zero] at this;clear * - this h2;omega
           rcases exists_mem_of_ne_zero hne_er with ⟨y1,hy1_er⟩;have hy1_eq:y1=gv:=hLc_all y1 (mem_of_mem_erase hy1_er)
           have hy1_Cp:y1 ∈ Cp.erase c0_v:=by
             rw [← hc0v_eq,hCp_eq,erase_add_right_pos (p1C+p2C) (hc0_gv ▸ hc0_in)];exact mem_add.mpr (Or.inr hy1_er)
           exact hcovC (gv+1) (by rw [hBp_eq];exact mem_add.mpr (Or.inr (hx_eq ▸ hx_Lb)))
             y1 hy1_Cp (hy1_eq ▸ hnd_1)
         exact hC_c1_gv hLc_c1 hLc_all ⟨gv+1,hx_eq ▸ hx_Lb,gv,hc0_gv ▸ hc0_in,hnd_1⟩
 ·
   exfalso
   have hnd_bc:NoDivIn (Bp+Cp) b0 c0:=_K hM3 hbc_eq (by
     clear * - hc0_ge_m1 hgap2 hgvw hgw_le hb0_bd hc0_bd hgv4;omega)
   rcases hcov with ⟨a0,_,hcovB,hBcov_le,hB_c1_eq,hB_c1_p1,hB_rep_gm1,_,_⟩ | ⟨c0_v,_,hcovC,hC_c1_gv,hC_rep_gv,_,_⟩
   ·
     have hb0_eq_a0:b0=a0:=by
       by_contra hne
       exact hcovB b0 ((mem_erase_of_ne hne).mpr (by rw [hBp_eq];exact mem_add.mpr (Or.inr hb0_in)))
         c0 (by rw [hCp_eq];exact mem_add.mpr (Or.inr hc0_in)) hnd_bc

     have hLb_er_eq : ∀ x ∈ LbM.erase b0,x=c0:=fun x hx => by
       have h1:=hb0_min x (mem_of_mem_erase hx)
       have h2:=(hB_bd x (by rw [hBp_eq];exact mem_add.mpr (Or.inr (mem_of_mem_erase hx)))).2
       by_contra hne
       have hnd_xc:NoDivIn (Bp+Cp) x c0:=_K hM3 hne (by
         clear * - hc0_ge_m1 h1 h2 hgap2 hgvw hgw_le hb0_bd hc0_bd hgv4;omega)
       have hx_Bp:x ∈ Bp.erase a0:=by
         rw [← hb0_eq_a0,hBp_eq,erase_add_right_pos (p1B+p2B) hb0_in];exact mem_add.mpr (Or.inr hx)
       exact hcovB x hx_Bp c0 (by rw [hCp_eq];exact mem_add.mpr (Or.inr hc0_in)) hnd_xc
     by_cases hc0_gv:c0=gv
     · have hLc_all : ∀ y ∈ LcM,y=gv:=fun y hy => by
         have h1:=hc0_min y hy;have h2:=(hC_bd y (by rw [hCp_eq];exact mem_add.mpr (Or.inr hy))).2
         clear * - h1 h2 hc0_gv;omega
       by_cases hgw0:gw=gv
       · have:=hBcov_le hgw0 gv (by rw [hCp_eq];exact mem_add.mpr (Or.inr (hc0_gv ▸ hc0_in)))
         clear * - this hgv4;omega
       · have hgw1:gw=gv+1:=by clear * - hgvw hgw_le hgw0;omega
         by_cases hb1:b0=gv+1
         · have hLb_c1:LbM.card=1:=by
             by_contra hne
             have h2:2≤ LbM.card:=by have:=card_pos.mpr (_s hb0_in);clear * - this hne;omega
             have hne_er:LbM.erase b0≠ 0:=by
               intro h0;have:=congrArg Multiset.card (cons_erase hb0_in).symm;rw [h0,card_cons,card_zero] at this;clear * - this h2;omega
             rcases exists_mem_of_ne_zero hne_er with ⟨x1,hx1_er⟩;have h1:=hb0_min x1 (mem_of_mem_erase hx1_er);have h2:=hLb_er_eq x1 hx1_er;clear * - h1 h2 hb1 hc0_gv;omega
           have hLb_all : ∀ x ∈ LbM,x=gv+1:=fun x hx => by
             have h1:=hb0_min x hx;have h2:=(hB_bd x (by rw [hBp_eq];exact mem_add.mpr (Or.inr hx))).2
             clear * - h1 h2 hb1 hgw1;omega
           exact hB_c1_p1 hLb_c1 hLc_all hgw1 hLb_all
         · have hb_m1:b0=gv - 1:=by clear * - hb1 hbc_eq hc0_gv hgap2 hgw1 hb0_bd;omega
           have hrep:=_j (fun x hx => (hLb_er_eq x hx).trans hc0_gv);refine hB_rep_gm1 hgw1 hLc_all ⟨(LbM.erase b0).card,?_⟩
           rw [← hrep];conv_lhs => rw [← cons_erase hb0_in]
           exact congrArg (· ::ₘ LbM.erase b0) hb_m1
     ·
       have hc0_m1:c0=gv - 1:=by clear * - hc0_ge_m1 hc0_gv hc0_bd;omega
       have hgw0:gw=gv:=by
         clear * - hc0_m1 hgap2 hbc_eq hL_fail' hU_fail' hsL_lo hsU_lo hsum_s hgvw hgw_le hb0_bd hc0_bd hgv4;omega
       have hb0_gv:b0=gv:=by clear * - hc0_m1 hbc_eq hgap2 hgw0 hb0_bd;omega
       have hLb_c1:LbM.card=1:=by
         by_contra hne
         have h2:2≤ LbM.card:=by have:=card_pos.mpr (_s hb0_in);clear * - this hne;omega
         have hne_er:LbM.erase b0≠ 0:=by
           intro h0;have:=congrArg Multiset.card (cons_erase hb0_in).symm;rw [h0,card_cons,card_zero] at this;clear * - this h2;omega
         rcases exists_mem_of_ne_zero hne_er with ⟨x1,hx1_er⟩;have h1:=hb0_min x1 (mem_of_mem_erase hx1_er);have h2:=hLb_er_eq x1 hx1_er;clear * - h1 h2 hb0_gv hc0_m1 hgv4;omega
       have hLb_all : ∀ x ∈ LbM,x=gv:=fun x hx => by
         have h1:=hb0_min x hx;have h2:=(hB_bd x (by rw [hBp_eq];exact mem_add.mpr (Or.inr hx))).2
         clear * - h1 h2 hb0_gv hgw0;omega
       have hLc_all : ∀ y ∈ LcM,y=gv - 1:=fun y hy => by
         have h1:=hc0_min y hy
         have h2:=hBcov_le hgw0 y (by rw [hCp_eq];exact mem_add.mpr (Or.inr hy))
         clear * - h1 h2 hc0_m1;omega
       exact hB_c1_eq hLb_c1 hLc_all hgw0 hLb_all
   ·
     have hc0_eq_v:c0=c0_v:=by
       by_contra hne
       exact hcovC b0 (by rw [hBp_eq];exact mem_add.mpr (Or.inr hb0_in))
         c0 ((mem_erase_of_ne hne).mpr (by rw [hCp_eq];exact mem_add.mpr (Or.inr hc0_in))) hnd_bc
     have hLc_er_eq : ∀ y ∈ LcM.erase c0,y=b0:=fun y hy => by
       have h1:=hc0_min y (mem_of_mem_erase hy)
       have h2:=(hC_bd y (by rw [hCp_eq];exact mem_add.mpr (Or.inr (mem_of_mem_erase hy)))).2
       by_contra hne
       have hnd_by:NoDivIn (Bp+Cp) b0 y:=_K hM3 (Ne.symm hne) (by
         clear * - hc0_ge_m1 h1 h2 hgap2 hgvw hgw_le hb0_bd hc0_bd hgv4;omega)
       have hy_Cp:y ∈ Cp.erase c0_v:=by
         rw [← hc0_eq_v,hCp_eq,erase_add_right_pos (p1C+p2C) hc0_in];exact mem_add.mpr (Or.inr hy)
       exact hcovC b0 (by rw [hBp_eq];exact mem_add.mpr (Or.inr hb0_in)) y hy_Cp hnd_by
     by_cases hc0_gv:c0=gv
     · have hLc_all : ∀ y ∈ LcM,y=gv:=fun y hy => by
         have h1:=hc0_min y hy;have h2:=(hC_bd y (by rw [hCp_eq];exact mem_add.mpr (Or.inr hy))).2
         clear * - h1 h2 hc0_gv;omega
       have hLc_c1:LcM.card=1:=by
         by_contra hne
         have h2:2≤ LcM.card:=by have:=card_pos.mpr (_s hc0_in);clear * - this hne;omega
         have hne_er:LcM.erase c0≠ 0:=by
           intro h0;have:=congrArg Multiset.card (cons_erase hc0_in).symm;rw [h0,card_cons,card_zero] at this;clear * - this h2;omega
         rcases exists_mem_of_ne_zero hne_er with ⟨y1,hy1_er⟩;have h1:=hLc_all y1 (mem_of_mem_erase hy1_er);have h2:=hLc_er_eq y1 hy1_er;clear * - h1 h2 hc0_gv hbc_eq;omega
       exact hC_c1_gv hLc_c1 hLc_all ⟨b0,hb0_in,c0,hc0_in,hnd_bc⟩
     ·
       have hc0_m1:c0=gv - 1:=by clear * - hc0_ge_m1 hc0_gv hc0_bd;omega
       have hgw0:gw=gv:=by
         clear * - hc0_m1 hgap2 hbc_eq hL_fail' hU_fail' hsL_lo hsU_lo hsum_s hgvw hgw_le hb0_bd hc0_bd hgv4;omega
       have hb0_gv:b0=gv:=by clear * - hc0_m1 hbc_eq hgap2 hgw0 hb0_bd;omega
       have hLb_all : ∀ x ∈ LbM,x=gv:=fun x hx => by
         have h1:=hb0_min x hx;have h2:=(hB_bd x (by rw [hBp_eq];exact mem_add.mpr (Or.inr hx))).2
         clear * - h1 h2 hb0_gv hgw0;omega
       have hrep:=_j (fun y hy => (hLc_er_eq y hy).trans hb0_gv);refine hC_rep_gv hgw0 hLb_all ⟨(LcM.erase c0).card,?_⟩ ⟨b0,hb0_in,c0,hc0_in,hnd_bc⟩
       rw [← hrep];conv_lhs => rw [← cons_erase hc0_in]
       exact congrArg (· ::ₘ LcM.erase c0) hc0_m1

private lemma sl_H4_H3__c3 {d p q s gw gv e1 e2 a0_cov x_min x3 : ℕ} {B C Bp Cp LcM:Multiset ℕ}
   (hgv4:4≤ gv) (hgv_lt:gv < gw) (_hp4:4≤ p) (hpq:p≤ q) (hp5:5≤ p)
   (hB_eq:B=gw::ₘBp) (hC_eq:C=gv::ₘCp)
   (hBp_eq:Bp=(a0_cov::ₘx_min::ₘ0)+{x3}) (hCp_eq:Cp=(e1::ₘe2::ₘ0)+LcM)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hpq_s:p+q+s=d)
   (hBC_pq:B.card+C.card=p+q)
   (hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ gw) (hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ gv)
   (hnd_e:NoDivIn (Bp+Cp) e1 e2) (hnd_ax:NoDivIn (Bp+Cp) a0_cov x_min)
   (hsum_e:e1+e2+2≤ x_min) (hxmin_le_x3:x_min≤ x3)
   (he1_le_mid:e1≤ (LcM.sort (· ≤ ·))[p - 4]'(by
     rw [length_sort]
     have hb:=congrArg Multiset.card (show B=gw::ₘ((a0_cov::ₘx_min::ₘ0)+{x3}) by rw [hB_eq,hBp_eq])
     have hc:=congrArg Multiset.card (show C=gv::ₘ((e1::ₘe2::ₘ0)+LcM) by rw [hC_eq,hCp_eq])
     simp only [card_cons,card_add,card_singleton,card_zero] at hb hc
     clear * - hb hc hBC_pq hp5 hpq;omega))
   (hL_ge:(gw : ℤ) - 1≤ (e1+e2+_f (LcM.sort (· ≤ ·)) (p - 4) : ℤ) - (x3 : ℤ)) :
   _p d p q s B C:=by
 have hB_ge3 : ∀ x ∈ Bp,3≤ x:=fun x hx => (hB_bd x hx).1;have hC_ge3 : ∀ y ∈ Cp,3≤ y:=fun y hy => (hC_bd y hy).1
 set Lc:=LcM.sort (· ≤ ·)
 have hLc_len:Lc.length=LcM.card:=length_sort (· ≤ ·)
 have hLc_s:Lc.Pairwise (· ≤ ·):=pairwise_sort LcM (· ≤ ·)
 have hLc_coe:(Lc:Multiset ℕ)=LcM:=sort_eq LcM (· ≤ ·)
 have hLc_card:LcM.card=p+q - 7:=by
   have hb:=congrArg Multiset.card (show B=gw::ₘ((a0_cov::ₘx_min::ₘ0)+{x3}) by rw [hB_eq,hBp_eq])
   have hc:=congrArg Multiset.card (show C=gv::ₘ((e1::ₘe2::ₘ0)+LcM) by rw [hC_eq,hCp_eq])
   simp only [card_cons,card_add,card_singleton,card_zero] at hb hc;clear * - hb hc hBC_pq hp5 hpq;omega
 have hr_le:p - 4≤ Lc.length:=by rw [hLc_len,hLc_card];clear * - hp5 hpq;omega
 have hmid_lt:p - 4 < Lc.length:=by rw [hLc_len,hLc_card];clear * - hp5 hpq;omega
 set c_mid:=Lc[p - 4]'hmid_lt

 have hms_add_mid:_f Lc (p - 4)+c_mid≤ _d Lc (q - 3):=by
   have hdrop_eq:Lc.drop (p - 4)=c_mid :: Lc.drop (p - 3):=by
     have:=List.drop_eq_getElem_cons hmid_lt
     rwa [show p - 4+1=p - 3 by clear * - hp5;omega] at this
   have hmx_q3:_d Lc (q - 3)=c_mid+_d Lc (q - 4):=by
     unfold _d
     have h1:Lc.length - (q - 3)=p - 4:=by rw [hLc_len,hLc_card];clear * - hp5 hpq;omega
     have h2:Lc.length - (q - 4)=p - 3:=by rw [hLc_len,hLc_card];clear * - hp5 hpq;omega
     rw [h1,h2,hdrop_eq,List.sum_cons]
   have hle:_f Lc (p - 4)≤ _d Lc (q - 4) :=
     le_trans (_ab hLc_s hr_le) (_bn Lc (by clear * - hp5 hpq;omega))
   rw [hmx_q3];clear * - hle;omega
 have hsp_sum:_f Lc (p - 4)+_d Lc (q - 3)=LcM.sum:=by
   have h1:=_aq (M:=LcM) (a:=p - 4) (by rw [hLc_card];clear * - hp5 hpq;omega)
   rwa [show LcM.card - (p - 4)=q - 3 by rw [hLc_card];clear * - hp5 hpq;omega] at h1
 have hBs:gw+a0_cov+x_min+x3=d:=by
   have:=congrArg Multiset.sum (show B=gw::ₘ((a0_cov::ₘx_min::ₘ0)+{x3}) by rw [hB_eq,hBp_eq])
   rw [hB_sum,sum_cons,sum_add,sum_cons,sum_cons,sum_zero,sum_singleton,add_zero] at this;clear * - this;omega
 have hCs:gv+e1+e2+LcM.sum=d:=by
   have:=congrArg Multiset.sum (show C=gv::ₘ((e1::ₘe2::ₘ0)+LcM) by rw [hC_eq,hCp_eq])
   rw [hC_sum,sum_cons,sum_add,sum_cons,sum_cons,sum_zero,add_zero] at this;clear * - this;omega
 have ha0_bd:3≤ a0_cov∧a0_cov≤ gw:=hB_bd a0_cov (by rw [hBp_eq];exact mem_add.mpr (Or.inl (mem_cons_self _ _)))
 have hxmin_bd:3≤ x_min∧x_min≤ gw:=hB_bd x_min (by rw [hBp_eq];exact mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_self _ _))))
 have hx3_bd:3≤ x3∧x3≤ gw:=hB_bd x3 (by rw [hBp_eq];exact mem_add.mpr (Or.inr (mem_singleton_self x3)))
 have he1_bd:3≤ e1∧e1≤ gv:=hC_bd e1 (by rw [hCp_eq];exact mem_add.mpr (Or.inl (mem_cons_self _ _)))
 have he2_bd:3≤ e2∧e2≤ gv:=hC_bd e2 (by rw [hCp_eq];exact mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_self _ _))))
 have hcmid_ge3:3≤ c_mid:=(hC_bd c_mid (by rw [hCp_eq];exact mem_add.mpr (Or.inr (by rw [← hLc_coe];exact mem_coe.mpr (getElem_mem hmid_lt))))).1
 set sL : ℤ := (e1+e2+_f Lc (p - 4) : ℤ) - (x3 : ℤ) - (gw : ℤ)
 have hsL_lo : -1≤ sL:=by dsimp [sL];clear * - hL_ge;omega
 have hsL_hi:sL≤ 0:=by
   have h2L:2 * ((e1+e2+_f Lc (p - 4) : ℤ) - (x3 : ℤ)) ≤
       (gw : ℤ) - (gv : ℤ)+(e1 : ℤ)+(e2 : ℤ)+(a0_cov : ℤ)+(x_min : ℤ) - (x3 : ℤ) - (c_mid : ℤ):=by
     clear * - hBs hCs hsp_sum hms_add_mid;omega
   dsimp [sL];clear * - h2L he1_le_mid he2_bd hxmin_le_x3 ha0_bd;omega
 have hxmin_ge:gv+3≤ x_min:=by
   have h2L:2 * ((e1+e2+_f Lc (p - 4) : ℤ) - (x3 : ℤ)) ≤
       (gw : ℤ) - (gv : ℤ)+(e1 : ℤ)+(e2 : ℤ)+(a0_cov : ℤ)+(x_min : ℤ) - (x3 : ℤ) - (c_mid : ℤ):=by
     clear * - hBs hCs hsp_sum hms_add_mid;omega
   clear * - h2L hL_ge hxmin_le_x3 ha0_bd hcmid_ge3 hsum_e;omega
 have hgw_ge2:gv+2≤ gw:=by clear * - hxmin_ge hxmin_bd;omega

 rcases _ao (L:=Lc) (k:=p - 4) hr_le with ⟨C1f,C2f,hLc_sp,hC1f_c,hC1f_s⟩
 have hLcM_sp:LcM=C1f+C2f:=by rw [← hLc_coe,hLc_sp]
 set B1:=({x3}:Multiset ℕ);set B2:=a0_cov::ₘx_min::ₘ0;set C1:=(e1::ₘe2::ₘ0)+C1f;set C2:=C2f
 have hBp_L:Bp=B1+B2:=by rw [hBp_eq];dsimp [B1,B2];exact add_comm _ _
 have hCp_L:Cp=C1+C2:=by rw [hCp_eq,hLcM_sp];dsimp [C1,C2];abel
 have hdiff_L:(C1.sum : ℤ) - (B1.sum : ℤ)=(gw : ℤ)+sL:=by
   dsimp [B1,C1,sL];simp only [sum_add,sum_cons,sum_singleton,hC1f_s];omega
 have hC1f_ne:C1f≠ 0:=card_pos.mp (by clear * - hC1f_c hp5;omega)
 rcases exists_mem_of_ne_zero hC1f_ne with ⟨y1,hy1_C1f⟩;have hy1_C1:y1 ∈ C1:=mem_add.mpr (Or.inr hy1_C1f)
 have hy1_bd:3≤ y1∧y1≤ gv:=hC_bd y1 (by rw [hCp_L];exact mem_add.mpr (Or.inl hy1_C1))
 have hC2_c:C2.card=q - 3:=by
   have:=congrArg Multiset.card hLcM_sp;rw [card_add,hC1f_c,hLc_card] at this;clear * - this hp5 hpq;omega
 have hC2_ne:C2≠ 0:=card_pos.mp (by rw [hC2_c];clear * - hp5 hpq;omega)
 have hB2_sum_diff:(B2.sum : ℤ) - (C2.sum : ℤ)=(gv : ℤ)+sL:=by
   have hb:=congrArg Multiset.sum (show B=gw::ₘ(B1+B2) by rw [hB_eq,hBp_L])
   have hc:=congrArg Multiset.sum (show C=gv::ₘ(C1+C2) by rw [hC_eq,hCp_L])
   rw [hB_sum,sum_cons,sum_add] at hb;rw [hC_sum,sum_cons,sum_add] at hc;clear * - hb hc hdiff_L;omega

 set gv_s : ℕ := (gv+sL).toNat
 have hgv_s_eq:(gv_s : ℤ)=(gv : ℤ)+sL:=by dsimp [gv_s];clear * - hgv4 hsL_lo;omega
 have hgv_s_ge3:3≤ gv_s:=by clear * - hgv_s_eq hgv4 hsL_lo;omega
 have hgv_s_le:gv_s≤ gv:=by clear * - hgv_s_eq hsL_hi;omega
 set gw_s : ℕ := (gw+sL).toNat
 have hgw_s_eq:(gw_s : ℤ)=(gw : ℤ)+sL:=by dsimp [gw_s];clear * - hgv4 hgv_lt hsL_lo;omega
 have hy1_lt_gws:y1+1≤ gw_s:=by clear * - hy1_bd hgw_ge2 hgw_s_eq hsL_lo;omega
 set w1:=gw_s - y1
 have hw1_ge1:1≤ w1:=by dsimp [w1];clear * - hy1_lt_gws;omega
 have hC1'_eq:C1.erase y1=(e1::ₘe2::ₘ0)+C1f.erase y1:=by
   dsimp [C1];rw [erase_add_right_pos _ hy1_C1f]
 have hC1'_ne:C1.erase y1≠ 0:=by rw [hC1'_eq,cons_add];exact cons_ne_zero
 have hT1_sum:w1+B1.sum=(C1.erase y1).sum:=by
   have h1:C1.sum=y1+(C1.erase y1).sum:=by
     have:=congrArg Multiset.sum (cons_erase hy1_C1).symm;rw [sum_cons] at this;exact this
   dsimp [w1];clear * - h1 hdiff_L hgw_s_eq hy1_lt_gws;omega
 have hT1_le_M:B1+C1.erase y1≤ Bp+Cp:=by
   rw [hBp_L,hCp_L];exact add_le_add (le_add_right _ _) (le_trans (erase_le _ _) (le_add_right _ _))
 have ht1:_e (C1.erase y1).sum (w1::ₘB1) (C1.erase y1):=by
   refine sl_H4_H3__am hw1_ge1 hC1'_ne
     (fun x hx => by have:=hB_ge3 x (by rw [hBp_L];exact mem_add.mpr (Or.inl hx));omega)
     (fun y hy => by have:=hC_ge3 y (by rw [hCp_L];exact mem_add.mpr (Or.inl (mem_of_mem_erase hy)));omega)
     hT1_sum rfl (fun hmem => ?_)
   have he1_in:e1 ∈ B1+C1.erase y1:=mem_add.mpr (Or.inr (by rw [hC1'_eq];exact mem_add.mpr (Or.inl (mem_cons_self _ _))))
   have he2_in:e2 ∈ B1+C1.erase y1:=mem_add.mpr (Or.inr (by rw [hC1'_eq];exact mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_self _ _)))))
   exact hnd_e _ (mem_of_le hT1_le_M hmem)
     ⟨gcd_dvd (by rw [cons_add];exact mem_cons_of_mem he1_in),
      gcd_dvd (by rw [cons_add];exact mem_cons_of_mem he2_in)⟩
 have hd1_ge:B1.card+(C1.erase y1).card≤ (C1.erase y1).sum:=by
   have h1:=card_nsmul_le_sum (s:=B1) (a:=3) (fun x hx => hB_ge3 x (by rw [hBp_L];exact mem_add.mpr (Or.inl hx)))
   have h2:=card_nsmul_le_sum (s:=C1.erase y1) (a:=3) (fun y hy => hC_ge3 y (by rw [hCp_L];exact mem_add.mpr (Or.inl (mem_of_mem_erase hy))))
   rw [smul_eq_mul] at h1 h2;clear * - h1 h2 hT1_sum;omega
 have hcard1:B1.card+(C1.erase y1).card+2=p:=by
   have hc1:C1.card=p - 2:=by dsimp [C1];rw [card_add,hC1f_c];simp;clear * - hp5;omega
   rw [card_erase_of_mem hy1_C1,Nat.pred_eq_sub_one,hc1];dsimp [B1];rw [card_singleton];clear * - hp5;omega

 by_cases ha0_lt:a0_cov+1≤ gv_s
 ·
   set v2:=gv_s - a0_cov
   have hv2_ge1:1≤ v2:=by dsimp [v2];clear * - ha0_lt;omega
   have hT2_sum:v2+C2.sum=x_min:=by
     have hb2s:B2.sum=a0_cov+x_min:=by dsimp [B2];simp
     dsimp [v2];clear * - hb2s hB2_sum_diff hgv_s_eq ha0_lt;omega
   have ht2:_e x_min {x_min} (v2::ₘC2):=by
     have hpos : ∀ y ∈ v2::ₘC2,0 < y:=fun y hy => by
       rcases mem_cons.mp hy with rfl | hy
       · clear * - hv2_ge1;omega
       · have:=hC_ge3 y (by rw [hCp_L];exact mem_add.mpr (Or.inr hy));omega
     have hmt:=_E (_bk (L:=v2::ₘC2) cons_ne_zero hpos)
     have hs:(v2::ₘC2).sum=x_min:=by rw [sum_cons];exact hT2_sum
     exact _T hs (by simpa [hs] using hmt)
   have hd2_ge:({x_min}:Multiset ℕ).card+C2.card≤ x_min:=by
     have h2:=card_nsmul_le_sum (s:=C2) (a:=3) (fun y hy => hC_ge3 y (by rw [hCp_L];exact mem_add.mpr (Or.inr hy)))
     rw [smul_eq_mul] at h2;rw [card_singleton];clear * - h2 hT2_sum hv2_ge1;omega
   have hcard2:({x_min}:Multiset ℕ).card+C2.card+2=q:=by
     rw [card_singleton,hC2_c];clear * - hp5 hpq;omega

   set y1_b:=gw - w1;set z2_b:=gv - v2
   have hy1_b_eq:y1_b+w1=gw:=Nat.sub_add_cancel (by dsimp [w1];clear * - hgw_s_eq hsL_hi hy1_lt_gws;omega)
   have hz2_b_eq:z2_b+v2=gv:=Nat.sub_add_cancel (by dsimp [v2];clear * - hgv_s_le;omega)
   have hy1_b_ge2:2≤ y1_b:=by dsimp [y1_b,w1];clear * - hy1_bd hgw_s_eq hsL_hi hy1_lt_gws;omega
   have hz2_b_ge2:2≤ z2_b:=by dsimp [z2_b,v2];clear * - ha0_bd hgv_s_le ha0_lt;omega
   have hsum0:y1_b+a0_cov=y1+z2_b:=by
     dsimp [y1_b,z2_b,w1,v2];clear * - hy1_lt_gws ha0_lt hgw_s_eq hgv_s_eq hgv_s_le hsL_hi;omega
   have hd_eq:y1_b+a0_cov+(C1.erase y1).sum+x_min=d:=by
     have h1:B1.sum=x3:=by dsimp [B1];simp
     clear * - hBs hy1_b_eq hT1_sum h1;omega
   refine _c9 hy1_b_ge2 (by clear * - ha0_bd;omega) (by clear * - hy1_bd;omega) hz2_b_ge2 hsum0
     ?_ ?_ hd_eq hpq_s hcard1 hcard2 hd1_ge hd2_ge ht1 ht2
   · rw [hy1_b_eq,hB_eq,hBp_L];dsimp [B1,B2];simp only [← singleton_add];abel
   · rw [hz2_b_eq];conv_lhs => rw [hC_eq,hCp_L,← cons_erase hy1_C1]
     simp only [← singleton_add];abel
 ·
   have ha0_ge:gv_s≤ a0_cov:=by omega

   have hdo_yy : ∀ (bt ob : ℕ),bt::ₘob::ₘ0=B2→ gv_s+1≤ bt →
       (((bt - gv_s)::ₘ({ob}:Multiset ℕ))+C2).gcd ∉ ({ob}:Multiset ℕ)+C2 →
       _p d p q s B C:=by
     intro bt ob hbt_eq hbt_gt hgn;set w2:=bt - gv_s
     have hw2_ge1:1≤ w2:=by dsimp [w2];clear * - hbt_gt;omega
     have hob_bd:3≤ ob∧ob≤ gw:=hB_bd ob (by rw [hBp_L,← hbt_eq];exact mem_add.mpr (Or.inr (mem_cons_of_mem (mem_cons_self _ _))))
     have hT2_sum:w2+({ob}:Multiset ℕ).sum=C2.sum:=by
       have hb2s:B2.sum=bt+ob:=by rw [← hbt_eq];simp
       rw [sum_singleton];dsimp [w2];clear * - hb2s hB2_sum_diff hgv_s_eq hbt_gt;omega
     have ht2:_e C2.sum (w2::ₘ({ob}:Multiset ℕ)) C2 :=
       sl_H4_H3__am hw2_ge1 hC2_ne
         (fun x hx => by rw [mem_singleton.mp hx];clear * - hob_bd;omega)
         (fun y hy => by have:=hC_ge3 y (by rw [hCp_L];exact mem_add.mpr (Or.inr hy));omega)
         hT2_sum rfl hgn
     have hd2_ge:({ob}:Multiset ℕ).card+C2.card≤ C2.sum:=by
       have h2:=card_nsmul_le_sum (s:=C2) (a:=3) (fun y hy => hC_ge3 y (by rw [hCp_L];exact mem_add.mpr (Or.inr hy)))
       rw [smul_eq_mul] at h2;rw [card_singleton];clear * - h2 hC2_c hp5 hpq;omega
     have hcard2:({ob}:Multiset ℕ).card+C2.card+2=q:=by
       rw [card_singleton,hC2_c];clear * - hp5 hpq;omega
     set y1_b:=gw - w1
     have hy1_b_eq:y1_b+w1=gw:=Nat.sub_add_cancel (by dsimp [w1];clear * - hgw_s_eq hsL_hi hy1_lt_gws;omega)
     have hy2_b_eq:gv_s+w2=bt:=Nat.add_sub_of_le (by clear * - hbt_gt;omega)
     have hy1_b_ge2:2≤ y1_b:=by dsimp [y1_b,w1];clear * - hy1_bd hgw_s_eq hsL_hi hy1_lt_gws;omega
     have hsum0:y1_b+gv_s=y1+gv:=by
       dsimp [y1_b,w1];clear * - hy1_lt_gws hgw_s_eq hgv_s_eq hsL_hi;omega
     have hd_eq:y1_b+gv_s+(C1.erase y1).sum+C2.sum=d:=by
       have h1:C1.sum=y1+(C1.erase y1).sum:=by
         have:=congrArg Multiset.sum (cons_erase hy1_C1).symm;rw [sum_cons] at this;exact this
       have hc:=congrArg Multiset.sum (show C=gv::ₘ(C1+C2) by rw [hC_eq,hCp_L])
       rw [hC_sum,sum_cons,sum_add] at hc;clear * - hc h1 hsum0;omega
     refine _c8 hy1_b_ge2 (by clear * - hgv_s_ge3;omega) (by clear * - hy1_bd;omega) (by clear * - hgv4;omega) hsum0
       ?_ ?_ hd_eq hpq_s hcard1 hcard2 hd1_ge hd2_ge ht1 ht2
     · rw [hy1_b_eq,hy2_b_eq,hB_eq,hBp_L,← hbt_eq];simp only [← singleton_add];abel
     · conv_lhs => rw [hC_eq,hCp_L,← cons_erase hy1_C1]
       simp only [← singleton_add];abel
   have hxmin_gt:gv_s+1≤ x_min:=by clear * - hxmin_ge hgv_s_le;omega
   by_cases hgn_xm:(((x_min - gv_s)::ₘ({a0_cov}:Multiset ℕ))+C2).gcd ∉ ({a0_cov}:Multiset ℕ)+C2
   · exact hdo_yy x_min a0_cov (cons_swap _ _ _) hxmin_gt hgn_xm
   · push Not at hgn_xm;set g1:=(((x_min - gv_s)::ₘ({a0_cov}:Multiset ℕ))+C2).gcd
     have hg1_a0:g1 ∣ a0_cov:=gcd_dvd (by rw [cons_add];exact mem_cons_of_mem (mem_add.mpr (Or.inl (mem_singleton_self a0_cov))))
     have hg1_w:g1 ∣ (x_min - gv_s):=gcd_dvd (by rw [cons_add];exact mem_cons_self _ _)
     have hg1_C2 : ∀ y ∈ C2,g1 ∣ y:=fun y hy => gcd_dvd (by rw [cons_add];exact mem_cons_of_mem (mem_add.mpr (Or.inr hy)))
     have hg1_M:g1 ∈ Bp+Cp:=by
       rcases mem_add.mp hgn_xm with h | h
       · rw [mem_singleton.mp h];exact mem_add.mpr (Or.inl (by rw [hBp_eq];exact mem_add.mpr (Or.inl (mem_cons_self _ _))))
       · exact mem_add.mpr (Or.inr (by rw [hCp_L];exact mem_add.mpr (Or.inr h)))
     by_cases ha0_eq:a0_cov=gv_s
     · exfalso
       have hg1_xm:g1 ∣ x_min:=by
         have:=Nat.dvd_add hg1_w (ha0_eq ▸ hg1_a0)
         rwa [Nat.sub_add_cancel (by clear * - hxmin_gt;omega)] at this
       exact hnd_ax g1 hg1_M ⟨hg1_a0,hg1_xm⟩
     · have ha0_gt:gv_s+1≤ a0_cov:=by clear * - ha0_ge ha0_eq;omega
       refine hdo_yy a0_cov x_min rfl ha0_gt (fun hgn_a0 => ?_);set g2:=(((a0_cov - gv_s)::ₘ({x_min}:Multiset ℕ))+C2).gcd
       have hg2_xm:g2 ∣ x_min:=gcd_dvd (by rw [cons_add];exact mem_cons_of_mem (mem_add.mpr (Or.inl (mem_singleton_self x_min))))
       have hg2_C2 : ∀ y ∈ C2,g2 ∣ y:=fun y hy => gcd_dvd (by rw [cons_add];exact mem_cons_of_mem (mem_add.mpr (Or.inr hy)))

       have hg1_in_C2:g1 ∈ C2:=by
         rcases mem_add.mp hgn_xm with h | h
         · have hg1_a0_eq:g1=a0_cov:=mem_singleton.mp h;rcases exists_mem_of_ne_zero hC2_ne with ⟨y0,hy0_C2⟩
           have hy0_bd:=hC_bd y0 (by rw [hCp_L];exact mem_add.mpr (Or.inr hy0_C2))
           have hle:=Nat.le_of_dvd (by clear * - hy0_bd;omega) (hg1_C2 y0 hy0_C2)
           have hg1_eq_y0:g1=y0:=by clear * - hle hy0_bd hg1_a0_eq ha0_gt hgv_s_eq hsL_lo;omega
           rwa [hg1_eq_y0]
         · exact h
       have hg2_in_C2:g2 ∈ C2:=by
         rcases mem_add.mp hgn_a0 with h | h
         · exfalso;have hg2_xm_eq:g2=x_min:=mem_singleton.mp h;rcases exists_mem_of_ne_zero hC2_ne with ⟨y0,hy0_C2⟩
           have hy0_bd:=hC_bd y0 (by rw [hCp_L];exact mem_add.mpr (Or.inr hy0_C2))
           have hle:=Nat.le_of_dvd (by clear * - hy0_bd;omega) (hg2_C2 y0 hy0_C2)
           clear * - hle hy0_bd hg2_xm_eq hxmin_ge;omega
         · exact h
       have hg12_eq:g1=g2:=Nat.dvd_antisymm (hg1_C2 g2 hg2_in_C2) (hg2_C2 g1 hg1_in_C2);exact hnd_ax g1 hg1_M ⟨hg1_a0,hg12_eq ▸ hg2_xm⟩

private lemma proof_H4_H3 :
   sub_H4_H3:=by
 intro d p q s w v x_min e1 e2 u2 v2 a0_cov B C p2B p2C LbM LcM
   hgv4 hgv_lt hp4 hpq hpq_s hB_sum hC_sum hB_gcd hB_eq4 hC4 hBC_pq hB3 hC3 hwB hwmax hvC hvmax
   ha0_Bp hcovB hxm_T hxm_min hBp_eq_in hCp_eq_in hp2_eq hnd_e hnd_uv he1_xm he2_xm hsum_e he1_min he2_min hL_ok_raw
 set gw:=w;set gv:=v;set Bp:=B.erase gw;set Cp:=C.erase gv;set T_cov:=Bp.erase a0_cov;have hT_eq:T_cov=Bp.erase a0_cov:=rfl;have hB_eq:B=gw::ₘBp:=(cons_erase hwB).symm;have hC_eq:C=gv::ₘCp:=(cons_erase hvC).symm
 have hB4:4≤ B.card:=by omega
 have hBp3:3≤ Bp.card:=by
   have:=congrArg Multiset.card hB_eq;rw [card_cons] at this;clear * - this hB4;omega
 have hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ gw:=fun x hx => ⟨hB3 x (mem_of_mem_erase hx),hwmax x (mem_of_mem_erase hx)⟩;have hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ gv:=fun y hy => ⟨hC3 y (mem_of_mem_erase hy),hvmax y (mem_of_mem_erase hy)⟩
 have hM3 : ∀ x ∈ Bp+Cp,3≤ x:=fun x hx => by rcases mem_add.mp hx with h | h;exact (hB_bd x h).1;exact (hC_bd x h).1
 have hxm_bd:3≤ x_min∧x_min≤ gw:=hB_bd x_min (mem_of_mem_erase hxm_T)
 have hcov_weak:(∃ a0 ∈ Bp,∀ x ∈ Bp.erase a0,∀ y ∈ Cp,¬ NoDivIn (Bp+Cp) x y) ∨
     (∃ c0 ∈ Cp,∀ x ∈ Bp,∀ y ∈ Cp.erase c0,¬ NoDivIn (Bp+Cp) x y):=Or.inl ⟨a0_cov,ha0_Bp,hcovB⟩
 let p1B:Multiset ℕ := 0;let p1C:Multiset ℕ := e1::ₘe2::ₘ0;have hp1B0:p1B=0:=rfl;have hp1C_eq:p1C=e1::ₘe2::ₘ0:=rfl;have hp1_eq:p1B+p1C=e1::ₘe2::ₘ0:=zero_add _
 have hp1_card:p1B.card+p1C.card=2:=by dsimp [p1B,p1C];simp
 have hp2_card:p2B.card+p2C.card=2:=by rw [← card_add,hp2_eq];simp
 have hBp_eq:Bp=p1B+p2B+LbM:=hBp_eq_in;have hCp_eq:Cp=p1C+p2C+LcM:=hCp_eq_in
 have hCp1:Cp=p1C+(p2C+LcM):=by rw [hCp_eq_in,add_assoc]
 have he1_Cp:e1 ∈ Cp:=by rw [hCp_eq_in];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inl (mem_cons_self _ _))))
 have he2_Cp:e2 ∈ Cp:=by rw [hCp_eq_in];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_self _ _)))))
 have he1_3:3≤ e1:=(hC_bd e1 he1_Cp).1;have he2_3:3≤ e2:=(hC_bd e2 he2_Cp).1;have he12_le_gv:e1≤ gv∧e2≤ gv:=⟨(hC_bd e1 he1_Cp).2,(hC_bd e2 he2_Cp).2⟩
 have he12_ne:e1≠ e2:=fun h => hnd_e e1 (mem_add.mpr (Or.inr he1_Cp)) ⟨dvd_refl _,h ▸ dvd_refl _⟩
 have he1_lt_xm:e1 < x_min:=by clear * - hsum_e he2_3;omega
 have hB1_c1_of_xmin : ∀ (p2B' p2C' LbM' LcM' : Multiset ℕ) (a1' b1' a2' b2' : ℕ),
     Bp=0+p2B'+LbM'→ Cp=(a1'::ₘb1'::ₘ0)+p2C'+LcM' →
     p2B'.card+p2C'.card=2→ a2'::ₘb2'::ₘ0≤ p2B'+p2C'→ (∀ g ∈ Bp+Cp, ¬ (g ∣ a2' ∧ g ∣ b2')) →
     (a1'+5≤ x_min∨b1'+5≤ x_min) →
     ∀ B1f B2f C1f C2f : Multiset ℕ,
       LbM'=B1f+B2f→ LcM'=C1f+C2f→ (0+B1f).card=1 →
       (∀ y ∈ (a1'::ₘb1'::ₘ0)+C1f,gv - 1≤ y)→ ((a1'::ₘb1'::ₘ0)+C1f).sum=(0+B1f).sum→ C2f≠ 0:=by
   intro p2B' p2C' LbM' LcM' a1' b1' a2' b2' hBp' hCp' hp2c' hp2le' hnd2' hxm_ge B1f B2f C1f C2f hLb_sp hLc_sp hB1c hC1_ge hbal hC2f0
   have hB1_c1:B1f.card=1:=by simpa using hB1c
   rcases card_eq_one.mp hB1_c1 with ⟨b0,hb0⟩;have ha1_ge:gv - 1≤ a1':=hC1_ge a1' (mem_add.mpr (Or.inl (mem_cons_self _ _)));have hb1_ge:gv - 1≤ b1':=hC1_ge b1' (mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_self _ _))))
   have hxmin_ge:gv+4≤ x_min:=by rcases hxm_ge with h | h <;> (clear * - h ha1_ge hb1_ge hgv4;omega)
   have hb0_ge:2 * (gv - 1)≤ b0:=by
     have h1:a1'+b1'≤ ((a1'::ₘb1'::ₘ0)+C1f).sum:=by rw [sum_add,sum_cons,sum_cons,sum_zero,add_zero];omega
     rw [hbal,zero_add,hb0,sum_singleton] at h1;clear * - h1 ha1_ge hb1_ge;omega
   have hb0_le_gw:b0≤ gw:=(hB_bd b0 (by rw [hBp',zero_add,hLb_sp,hb0];exact mem_add.mpr (Or.inr (mem_add.mpr (Or.inl (mem_singleton_self b0)))))).2
   have hB2_eq:p2B'+B2f=Bp.erase b0:=by
     have h1:Bp=b0::ₘ(p2B'+B2f):=by rw [hBp',zero_add,hLb_sp,hb0];simp only [← singleton_add];abel
     rw [h1,erase_cons_head]
   have hB2_c2:2≤ (p2B'+B2f).card:=by
     rw [hB2_eq,card_erase_of_mem (by rw [hBp',zero_add,hLb_sp,hb0];exact mem_add.mpr (Or.inr (mem_add.mpr (Or.inl (mem_singleton_self b0))))),Nat.pred_eq_sub_one];clear * - hBp3;omega
   have hB2_sum:x_min+3≤ (p2B'+B2f).sum:=by

     have hex_T : ∃ x ∈ p2B'+B2f,x_min≤ x:=by
       rcases exists_mem_of_ne_zero (card_pos.mp (by omega:0 < (p2B'+B2f).card)) with ⟨x1,hx1⟩
       have hne_er:(p2B'+B2f).erase x1≠ 0:=by
         intro h0;have:=congrArg Multiset.card (cons_erase hx1).symm;rw [h0,card_cons,card_zero] at this;clear * - this hB2_c2;omega
       rcases exists_mem_of_ne_zero hne_er with ⟨x2,hx2⟩
       by_cases h1:x1=a0_cov
       · have hsub:(p2B'+B2f).erase x1≤ Bp.erase a0_cov:=h1 ▸ Multiset.erase_le_erase x1 (by rw [hB2_eq];exact erase_le _ _)
         exact ⟨x2,mem_of_mem_erase hx2,hxm_min x2 (mem_of_le hsub hx2)⟩
       · exact ⟨x1,hx1,hxm_min x1 ((mem_erase_of_ne h1).mpr (by rw [hB2_eq] at hx1;exact mem_of_mem_erase hx1))⟩
     rcases hex_T with ⟨x1,hx1,hx1_ge⟩
     have hne_er:(p2B'+B2f).erase x1≠ 0:=by
       intro h0;have:=congrArg Multiset.card (cons_erase hx1).symm;rw [h0,card_cons,card_zero] at this;clear * - this hB2_c2;omega
     rcases exists_mem_of_ne_zero hne_er with ⟨x2,hx2⟩
     have hx2_3:3≤ x2:=(hB_bd x2 (by rw [hB2_eq] at hx2;exact mem_of_mem_erase (mem_of_mem_erase hx2))).1
     have hadd:=congrArg Multiset.sum (cons_erase hx1).symm;rw [sum_cons] at hadd;have h2le:=single_le_sum (fun _ _ => Nat.zero_le _) x2 hx2;clear * - hadd hx1_ge hx2_3 h2le;omega
   have hp2C'_sum:p2C'.sum≤ 2 * gv - 1:=by
     by_cases h2:p2C'.card=2
     · have hp2B'0:p2B'=0:=card_eq_zero.mp (by clear * - h2 hp2c';omega)
       rw [hp2B'0,zero_add] at hp2le'
       have hp2C'_eq:p2C'=a2'::ₘb2'::ₘ0:=(Multiset.eq_of_le_of_card_le hp2le' (by rw [h2];simp)).symm
       have ha2_le:a2'≤ gv:=(hC_bd a2' (by rw [hCp',hp2C'_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_cons_self _ _)))))).2
       have hb2_le:b2'≤ gv:=(hC_bd b2' (by rw [hCp',hp2C'_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_cons_of_mem (mem_cons_self _ _))))))).2
       have hab_ne:a2'≠ b2':=fun h => hnd2' a2' (mem_add.mpr (Or.inr (by rw [hCp',hp2C'_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_cons_self _ _))))))) ⟨dvd_refl _,h ▸ dvd_refl _⟩
       rw [hp2C'_eq];simp only [sum_cons,sum_zero,add_zero];clear * - ha2_le hb2_le hab_ne;omega
     · have hle1:p2C'.card≤ 1:=by clear * - h2 hp2c';omega
       rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
       · rw [card_eq_zero.mp h0,sum_zero];exact Nat.zero_le _
       · rcases card_eq_one.mp h1 with ⟨c2,hc2⟩;rw [hc2,sum_singleton]
         have:=(hC_bd c2 (by rw [hCp',hc2];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_singleton_self c2)))))).2
         clear * - this hgv4;omega
   have hbal2:(p2B'+B2f).sum+gw=(p2C'+C2f).sum+gv:=by
     have hb:=congrArg Multiset.sum (show B=gw::ₘ((0+B1f)+(p2B'+B2f)) by rw [hB_eq,hBp',hLb_sp];abel)
     have hc:=congrArg Multiset.sum (show C=gv::ₘ(((a1'::ₘb1'::ₘ0)+C1f)+(p2C'+C2f)) by rw [hC_eq,hCp',hLc_sp];abel)
     rw [hB_sum,sum_cons,sum_add] at hb;rw [hC_sum,sum_cons,sum_add] at hc;clear * - hb hc hbal;omega
   rw [hC2f0,add_zero] at hbal2;clear * - hbal2 hB2_sum hp2C'_sum hxmin_ge hb0_ge hb0_le_gw hgv4;omega


 have hrun_IIB1 : ∀ (e1' e2' a2' b2' : ℕ) (p2B' p2C' LbM' LcM':Multiset ℕ),
     Bp=0+p2B'+LbM'→ Cp=(e1'::ₘe2'::ₘ0)+p2C'+LcM' →
     p2B'.card+p2C'.card=2→ a2'::ₘb2'::ₘ0≤ p2B'+p2C' →
     NoDivIn (Bp+Cp) e1' e2'→ NoDivIn (Bp+Cp) a2' b2'→ e1'+e2'+2≤ x_min →
     ((e1'::ₘe2'::ₘ0:Multiset ℕ).sum+_f (LcM'.sort (· ≤ ·)) (p - 3 - min (p - 3) LbM'.card) : ℤ) -
       ((0:Multiset ℕ).sum+_d (LbM'.sort (· ≤ ·)) (min (p - 3) LbM'.card) : ℤ)≤ (gw : ℤ) - 2 →
     _p d p q s B C:=by
   intro e1' e2' a2' b2' p2B' p2C' LbM' LcM' hBp' hCp' hp2c' hp2le' hnd1' hnd2' hsum_e' hL_hi'
   have he1'_3:3≤ e1':=(hC_bd e1' (by rw [hCp'];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inl (mem_cons_self _ _)))))).1
   have he2'_3:3≤ e2':=(hC_bd e2' (by rw [hCp'];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_self _ _))))))).1
   have hcard_tot':LbM'.card+LcM'.card+6=p+q:=by
     have hb:=congrArg Multiset.card (show B=gw::ₘ(0+p2B'+LbM') by rw [hB_eq,hBp'])
     have hc:=congrArg Multiset.card (show C=gv::ₘ((e1'::ₘe2'::ₘ0)+p2C'+LcM') by rw [hC_eq,hCp'])
     simp only [card_cons,card_add,card_zero] at hb hc;clear * - hb hc hBC_pq hp2c';omega
   have hU_lo' : -((gv : ℤ) - 2)≤ ((e1'::ₘe2'::ₘ0:Multiset ℕ).sum+_d (LcM'.sort (· ≤ ·)) (p - 3 - (p - 3 - min (p - 3) LcM'.card)) : ℤ) -
       ((0:Multiset ℕ).sum+_f (LbM'.sort (· ≤ ·)) (p - 3 - min (p - 3) LcM'.card) : ℤ):=by
     by_cases hLc_ge:p - 3≤ LcM'.card
     · rw [Nat.min_eq_left hLc_ge,Nat.sub_self,Nat.sub_zero];simp only [_f,List.take_zero,List.sum_nil,sum_zero,sum_cons,add_zero];clear * - he1'_3 he2'_3 hgv4;omega
     · have hLc_lt:LcM'.card < p - 3:=by omega
       rw [Nat.min_eq_right (le_of_lt hLc_lt),show p - 3 - (p - 3 - LcM'.card)=LcM'.card by clear * - hLc_lt;omega]
       have hBs':gw+(0:Multiset ℕ).sum+p2B'.sum+LbM'.sum=d:=by
         have:=congrArg Multiset.sum (show B=gw::ₘ(0+p2B'+LbM') by rw [hB_eq,hBp'])
         rw [hB_sum,sum_cons,sum_add,sum_add] at this;clear * - this;omega
       have hCs':gv+(e1'::ₘe2'::ₘ0:Multiset ℕ).sum+p2C'.sum+LcM'.sum=d:=by
         have:=congrArg Multiset.sum (show C=gv::ₘ((e1'::ₘe2'::ₘ0)+p2C'+LcM') by rw [hC_eq,hCp'])
         rw [hC_sum,sum_cons,sum_add,sum_add] at this;clear * - this;omega
       have havg:=_bQ hp4 hpq hBs' hCs' hcard_tot' hLc_lt
       have hp2C'_sum:p2C'.sum≤ 2 * gv - 1:=by
         by_cases h2:p2C'.card=2
         · have hp2B'0:p2B'=0:=card_eq_zero.mp (by clear * - h2 hp2c';omega)
           rw [hp2B'0,zero_add] at hp2le'
           have hp2C'_eq:p2C'=a2'::ₘb2'::ₘ0:=(Multiset.eq_of_le_of_card_le hp2le' (by rw [h2];simp)).symm
           have ha2_le:a2'≤ gv:=(hC_bd a2' (by rw [hCp',hp2C'_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_cons_self _ _)))))).2
           have hb2_le:b2'≤ gv:=(hC_bd b2' (by rw [hCp',hp2C'_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_cons_of_mem (mem_cons_self _ _))))))).2
           have hab_ne:a2'≠ b2':=fun h => hnd2' a2' (mem_add.mpr (Or.inr (by rw [hCp',hp2C'_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_cons_self _ _))))))) ⟨dvd_refl _,h ▸ dvd_refl _⟩
           rw [hp2C'_eq];simp only [sum_cons,sum_zero,add_zero];clear * - ha2_le hb2_le hab_ne;omega
         · have hle1:p2C'.card≤ 1:=by clear * - h2 hp2c';omega
           rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
           · rw [card_eq_zero.mp h0,sum_zero];exact Nat.zero_le _
           · rcases card_eq_one.mp h1 with ⟨c2,hc2⟩;rw [hc2,sum_singleton]
             have:=(hC_bd c2 (by rw [hCp',hc2];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_singleton_self c2)))))).2
             clear * - this hgv4;omega
       simp only [sum_zero,sum_cons,add_zero] at havg ⊢;clear * - havg hp2C'_sum he1'_3 he2'_3 hgv_lt hgv4;omega
   refine sl_H4_H1__cb hgv4 hgv_lt hp4 hpq hB_eq hC_eq hBp' hCp' hB_sum hC_sum hpq_s hBC_pq hBp3
     hB_bd hC_bd (by simp) hp2c' (by simp) hnd1' hp2le' hnd2' hcov_weak
     (hB1_c1_of_xmin p2B' p2C' LbM' LcM' e1' e2' a2' b2' hBp' hCp' hp2c' hp2le' hnd2' (Or.inl (by clear * - hsum_e' he2'_3;omega)))
     hL_hi' hU_lo' ?_
   intro k hk1 hk2 hgw_le hL_ge hU_le hLf hUf
   refine sl_H4_H3__bN hgv4 (le_of_lt hgv_lt) hgw_le hp4 hpq (Or.inl rfl) hB_eq hC_eq hBp' hCp'
     hB_sum hC_sum hpq_s hBC_pq hBp3 hB_bd hC_bd (by simp) hp2c' (by simp) hnd1' hp2le' hnd2'
     hk1 hk2 hL_ge hU_le hLf hUf ?_ ?_
   · left
     refine ⟨a0_cov,ha0_Bp,hcovB,fun h0 => by omega,fun _ _ h0 => by omega,?_,?_,?_,fun h0 => by omega⟩
     ·
       intro hLb1 hLc_all hgw1 hLb_all
       have hk0:k=0:=by have:=lt_of_lt_of_le hk2 (Nat.min_le_right _ _);clear * - this hLb1;omega
       rw [hk0] at hU_le
       have hmsB1:_f (LbM'.sort (· ≤ ·)) 1=gv+1:=by
         have:=_N (L:=LbM'.sort (· ≤ ·)) (k:=1) (fun x hx => hLb_all x (by rw [← sort_eq LbM' (· ≤ ·)];exact mem_coe.mpr hx))
           (by rw [length_sort,hLb1]);simpa using this
       simp only [sum_zero,sum_cons,add_zero,zero_add] at hU_le;rw [hmsB1] at hU_le;clear * - hU_le he1'_3 he2'_3;omega
     ·
       intro hgw1 hLc_all ⟨m,hLb_rep⟩;have hk_lt_Lb:k < LbM'.card:=lt_of_lt_of_le hk2 (Nat.min_le_right _ _)
       have hr_ge1:1≤ p - 3 - k:=by have:=lt_of_lt_of_le hk2 (Nat.min_le_left _ _);clear * - this;omega
       have hr_le:p - 3 - k≤ LcM'.card:=by clear * - hk1;omega
       have hmsC:_f (LcM'.sort (· ≤ ·)) (p - 3 - k)=(p - 3 - k) * gv :=
         _N (fun y hy => hLc_all y (by rw [← sort_eq LcM' (· ≤ ·)];exact mem_coe.mpr hy)) (by rw [length_sort];exact hr_le)
       have hmxC:_d (LcM'.sort (· ≤ ·)) (p - 3 - (k+1))=(p - 3 - (k+1)) * gv :=
         _M (fun y hy => hLc_all y (by rw [← sort_eq LcM' (· ≤ ·)];exact mem_coe.mpr hy))
           (by rw [length_sort];clear * - hr_le;omega)
       have hLb_s_eq:LbM'.sort (· ≤ ·)=(gv - 1) :: List.replicate m gv:=by
         have h1:((gv - 1) :: List.replicate m gv:List ℕ).Pairwise (· ≤ ·):=by
           rw [List.pairwise_cons];refine ⟨fun z hz => by rw [(List.mem_replicate.mp hz).2];omega,?_⟩
           rw [List.pairwise_replicate];exact Or.inr le_rfl
         have h2:(((gv - 1) :: List.replicate m gv:List ℕ):Multiset ℕ)=LbM':=by rw [hLb_rep,_aH,Multiset.coe_replicate]
         exact List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h1 h2)
           (pairwise_sort LbM' (· ≤ ·)) h1 (Multiset.coe_eq_coe.mp (by rw [sort_eq,h2]))
       have hk_le_m:k≤ m:=by rw [hLb_rep,card_cons,card_replicate] at hk_lt_Lb;omega
       have hmxB:_d (LbM'.sort (· ≤ ·)) k=k * gv:=by
         unfold _d;rw [hLb_s_eq,List.length_cons,List.length_replicate,
           show m+1 - k=(m - k)+1 by omega,List.drop_succ_cons,List.drop_replicate,
           show m - (m - k)=k by omega,List.sum_replicate,smul_eq_mul]
       have hmsB:_f (LbM'.sort (· ≤ ·)) (k+1)=(k+1) * gv - 1:=by
         unfold _f;rw [hLb_s_eq,List.take_succ_cons,List.take_replicate,Nat.min_eq_left hk_le_m,
           List.sum_cons,List.sum_replicate,smul_eq_mul]
         have h1:(k+1) * gv=gv+k * gv:=by ring
         clear * - h1 hgv4;omega
       simp only [sum_zero,sum_cons,add_zero] at hL_ge hU_le;rw [hmsC,hmxB] at hL_ge;rw [hmxC,hmsB] at hU_le
       have hr_ge_k1:k+1≤ p - 3 - k:=by
         by_contra hlt;have hle:p - 3 - k≤ k:=by omega
         have hmul:=Nat.mul_le_mul_right gv hle;clear * - hL_ge hmul hsum_e' hxm_bd hgw1;omega
       have hmul2:k * gv≤ (p - 3 - (k+1)) * gv:=Nat.mul_le_mul_right gv (by clear * - hr_ge_k1;omega)
       have h1:(k+1) * gv=k * gv+gv:=by ring
       clear * - hU_le hmul2 h1 he1'_3 he2'_3 hgv4;omega
     ·
       intro hgw1 hLc_all ⟨m,hLb_rep⟩;have hk_lt_Lb:k < LbM'.card:=lt_of_lt_of_le hk2 (Nat.min_le_right _ _)
       have hr_ge1:1≤ p - 3 - k:=by have:=lt_of_lt_of_le hk2 (Nat.min_le_left _ _);clear * - this;omega
       have hr_le:p - 3 - k≤ LcM'.card:=by clear * - hk1;omega
       have hmsC:_f (LcM'.sort (· ≤ ·)) (p - 3 - k)=(p - 3 - k) * gv :=
         _N (fun y hy => hLc_all y (by rw [← sort_eq LcM' (· ≤ ·)];exact mem_coe.mpr hy)) (by rw [length_sort];exact hr_le)
       have hmxC:_d (LcM'.sort (· ≤ ·)) (p - 3 - (k+1))=(p - 3 - (k+1)) * gv :=
         _M (fun y hy => hLc_all y (by rw [← sort_eq LcM' (· ≤ ·)];exact mem_coe.mpr hy))
           (by rw [length_sort];clear * - hr_le;omega)
       have hLb_ge : ∀ x ∈ LbM',gv≤ x:=fun x hx => by
         rw [hLb_rep] at hx;rcases mem_cons.mp hx with rfl | hx;omega;rw [(mem_replicate.mp hx).2]
       have hmxB_ge:k * gv≤ _d (LbM'.sort (· ≤ ·)) k:=by
         have h1:k * gv≤ _f (LbM'.sort (· ≤ ·)) k:=by
           have hlen:((LbM'.sort (· ≤ ·)).take k).length=k:=List.length_take_of_le (by rw [length_sort];omega)
           have hsum:=card_nsmul_le_sum (s:=(((LbM'.sort (· ≤ ·)).take k:List ℕ):Multiset ℕ)) (a:=gv)
             (fun x hx => hLb_ge x ((mem_sort (· ≤ ·)).mp (List.mem_of_mem_take (mem_coe.mp hx))))
           rw [show (((LbM'.sort (· ≤ ·)).take k:List ℕ):Multiset ℕ).card=k from hlen,smul_eq_mul,sum_coe] at hsum
           exact hsum
         exact le_trans h1 (_ab (pairwise_sort LbM' (· ≤ ·)) (by rw [length_sort];omega))
       have hmsB_le:_f (LbM'.sort (· ≤ ·)) (k+1)≤ (k+1) * gv+1:=by
         have htot:LbM'.sum=(m+1) * gv+1:=by rw [hLb_rep,sum_cons,sum_replicate,smul_eq_mul];ring
         have hrem:(LbM'.card - (k+1)) * gv≤ _d (LbM'.sort (· ≤ ·)) (LbM'.card - (k+1)):=by
           have hlen:((LbM'.sort (· ≤ ·)).drop (k+1)).length=LbM'.card - (k+1):=by rw [List.length_drop,length_sort]
           have hsum:=card_nsmul_le_sum (s:=(((LbM'.sort (· ≤ ·)).drop (k+1):List ℕ):Multiset ℕ)) (a:=gv)
             (fun x hx => hLb_ge x ((mem_sort (· ≤ ·)).mp (List.mem_of_mem_drop (mem_coe.mp hx))))
           have hde:(LbM'.sort (· ≤ ·)).length - (LbM'.card - (k+1))=k+1:=by rw [length_sort];omega
           rw [show (((LbM'.sort (· ≤ ·)).drop (k+1):List ℕ):Multiset ℕ).card=LbM'.card - (k+1) from hlen,smul_eq_mul,sum_coe] at hsum
           unfold _d;rw [hde];exact hsum
         have hsp:=_aq (M:=LbM') (a:=k+1) (by omega)
         have hLb_c:LbM'.card=m+1:=by rw [hLb_rep,card_cons,card_replicate]
         have hmul:(k+1) * gv+(LbM'.card - (k+1)) * gv=(m+1) * gv:=by rw [← add_mul,Nat.add_sub_of_le (by omega),hLb_c]
         clear * - hsp htot hrem hmul;omega
       simp only [sum_zero,sum_cons,add_zero] at hL_ge hU_le;rw [hmsC] at hL_ge;rw [hmxC] at hU_le
       have hr_ge_k1:k+1≤ p - 3 - k:=by
         by_contra hlt;have hle:p - 3 - k≤ k:=by omega
         have hmul:=Nat.mul_le_mul_right gv hle;clear * - hL_ge hmxB_ge hmul hsum_e' hxm_bd hgw1;omega
       have hmul2:k * gv≤ (p - 3 - (k+1)) * gv:=Nat.mul_le_mul_right gv (by clear * - hr_ge_k1;omega)
       have h1:(k+1) * gv=k * gv+gv:=by ring
       clear * - hU_le hmsB_le hmul2 h1 he1'_3 he2'_3 hgv4;omega
   · refine ⟨hgv_lt,rfl,fun hgw1 hLb_all hLc_all hL_eq => ?_⟩;exfalso
     have hr_le:p - 3 - k≤ LcM'.card:=by clear * - hk1;omega
     have hk_lt_Lb:k < LbM'.card:=lt_of_lt_of_le hk2 (Nat.min_le_right _ _)
     have hms:_f (LcM'.sort (· ≤ ·)) (p - 3 - k)=(p - 3 - k) * gv :=
       _N (fun y hy => hLc_all y (by rw [← sort_eq LcM' (· ≤ ·)];exact mem_coe.mpr hy)) (by rw [length_sort];exact hr_le)
     have hmx:_d (LbM'.sort (· ≤ ·)) k=k * gv :=
       _M (fun x hx => hLb_all x (by rw [← sort_eq LbM' (· ≤ ·)];exact mem_coe.mpr hx))
         (by rw [length_sort];clear * - hk_lt_Lb;omega)
     simp only [sum_zero,sum_cons,add_zero] at hL_eq;rw [hms,hmx] at hL_eq
     have hd:(gv : ℤ) ∣ ((e1'+e2' : ℕ) - 1 : ℤ):=by
       refine ⟨(k : ℤ)+1 - ((p - 3 - k : ℕ) : ℤ),?_⟩;push_cast at hL_eq ⊢;linarith
     have hdN:gv ∣ (e1'+e2' - 1):=Int.ofNat_dvd.mp (by rw [Nat.cast_sub (by clear * - he1'_3 he2'_3;omega),Nat.cast_one];exact hd)
     have hle:=Nat.le_of_dvd (by clear * - he1'_3 he2'_3;omega) hdN
     clear * - hle hsum_e' hxm_bd hgw1;omega
 have he1_div_T : ∀ x ∈ Bp.erase a0_cov,e1 ∣ x:=fun x hx => by
   by_contra hnd;exact hcovB x hx e1 he1_Cp (fun g hg ⟨h1,h2⟩ => nodiv_of_min_elem he1_min hnd g hg ⟨h2,h1⟩)
 have he2_div_T : ∀ x ∈ Bp.erase a0_cov,e2 ∣ x:=fun x hx => by
   by_contra hnd;exact hcovB x hx e2 he2_Cp (fun g hg ⟨h1,h2⟩ => nodiv_of_min_elem he2_min hnd g hg ⟨h2,h1⟩)
 have hL_ok : ¬ (((e1::ₘe2::ₘ0:Multiset ℕ).sum+_f (LcM.sort (· ≤ ·)) (p - 3 - min (p - 3) LbM.card) : ℤ) -
     ((0:Multiset ℕ).sum+_d (LbM.sort (· ≤ ·)) (min (p - 3) LbM.card) : ℤ)≤ (gw : ℤ) - 2):=by
   intro h;exact hL_ok_raw (by simpa [_f,_d,sum_cons,sum_zero] using h)
 change _p d p q s B C
 have hcard_tot:LbM.card+LcM.card+6=p+q:=by
   have hb:=congrArg Multiset.card (show B=gw::ₘ(p1B+p2B+LbM) by rw [hB_eq,hBp_eq])
   have hc:=congrArg Multiset.card (show C=gv::ₘ(p1C+p2C+LcM) by rw [hC_eq,hCp_eq])
   simp only [card_cons,card_add] at hb hc;clear * - hb hc hBC_pq hp1_card hp2_card;omega
 have hp2B2_a0:p2B.card=2→ a0_cov ∈ p2B∧LbM≤ Bp.erase a0_cov:=fun h2 => by
   have hp2C0:p2C=0:=card_eq_zero.mp (by clear * - h2 hp2_card;omega)
   rw [hp2C0,add_zero] at hp2_eq
   have ha0_in:a0_cov ∈ p2B:=by
     by_contra hnot
     have hu_er:u2 ∈ Bp.erase a0_cov:=(mem_erase_of_ne (fun h => hnot (by rw [← h,hp2_eq];exact mem_cons_self _ _))).mpr
       (by rw [hBp_eq,hp1B0,zero_add,hp2_eq];exact mem_add.mpr (Or.inl (mem_cons_self _ _)))
     have hv_er:v2 ∈ Bp.erase a0_cov:=(mem_erase_of_ne (fun h => hnot (by rw [← h,hp2_eq];exact mem_cons_of_mem (mem_cons_self _ _)))).mpr
       (by rw [hBp_eq,hp1B0,zero_add,hp2_eq];exact mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_self _ _))))
     exact hnd_uv e1 (mem_add.mpr (Or.inr he1_Cp)) ⟨he1_div_T u2 hu_er,he1_div_T v2 hv_er⟩
   refine ⟨ha0_in,?_⟩;rw [hBp_eq,hp1B0,zero_add,erase_add_left_pos LbM ha0_in];exact le_add_left _ _
 have hex_Lb_T : ∃ x ∈ LbM,x_min≤ x:=by
   by_cases h2:p2B.card=2
   · have hpos:0 < LbM.card:=by
       have hc:=congrArg Multiset.card hBp_eq;rw [hp1B0,zero_add,card_add,h2] at hc;clear * - hc hBp3;omega
     rcases exists_mem_of_ne_zero (card_pos.mp hpos) with ⟨x,hx⟩;exact ⟨x,hx,hxm_min x (hT_eq.symm ▸ mem_of_le (hp2B2_a0 h2).2 hx)⟩
   · have hle1:p2B.card≤ 1:=by clear * - h2 hp2_card;omega
     have hLb_c2:2≤ LbM.card:=by
       have hc:=congrArg Multiset.card hBp_eq;rw [hp1B0,zero_add,card_add] at hc;clear * - hc hBp3 hle1;omega
     by_cases ha0_in:a0_cov ∈ LbM
     · have hne_er:LbM.erase a0_cov≠ 0:=by
         intro h0;have:=congrArg Multiset.card (cons_erase ha0_in).symm;rw [h0,card_cons,card_zero] at this;clear * - this hLb_c2;omega
       rcases exists_mem_of_ne_zero hne_er with ⟨x,hx⟩;refine ⟨x,mem_of_mem_erase hx,hxm_min x (hT_eq.symm ▸ ?_)⟩;rw [hBp_eq,hp1B0,zero_add,erase_add_right_pos p2B ha0_in];exact mem_add.mpr (Or.inr hx)
     · rcases exists_mem_of_ne_zero (card_pos.mp (by omega:0 < LbM.card)) with ⟨x,hx⟩
       have hne:x≠ a0_cov:=fun h => ha0_in (h ▸ hx)
       exact ⟨x,hx,hxm_min x (hT_eq.symm ▸ (mem_erase_of_ne hne).mpr (by rw [hBp_eq,hp1B0,zero_add];exact mem_add.mpr (Or.inr hx)))⟩
 have hLb_lt:LbM.card < p - 3:=by
   by_contra hge
   rw [Nat.min_eq_left (by omega),Nat.sub_self] at hL_ok
   simp only [_f,List.take_zero,List.sum_nil,sum_zero,sum_cons,add_zero] at hL_ok;rcases hex_Lb_T with ⟨x0,hx0_Lb,hx0_ge⟩
   have hmx_ge:x0≤ _d (LbM.sort (· ≤ ·)) (p - 3) :=
     le_trans (_bH hx0_Lb) (_bn _ (by clear * - hp4;omega))
   exact hL_ok (by clear * - hmx_ge hx0_ge hsum_e hgv4 hgv_lt;omega)
 rw [Nat.min_eq_right (le_of_lt hLb_lt)] at hL_ok
 have hBs:gw+(0:Multiset ℕ).sum+p2B.sum+LbM.sum=d:=by
   have:=congrArg Multiset.sum (show B=gw::ₘ(0+p2B+LbM) by rw [hB_eq,hBp_eq,hp1B0])
   rw [hB_sum,sum_cons,sum_add,sum_add] at this;clear * - this;omega
 have hCs:gv+(e1::ₘe2::ₘ0:Multiset ℕ).sum+p2C.sum+LcM.sum=d:=by
   have:=congrArg Multiset.sum (show C=gv::ₘ((e1::ₘe2::ₘ0)+p2C+LcM) by rw [hC_eq,hCp_eq,hp1C_eq])
   rw [hC_sum,sum_cons,sum_add,sum_add] at this;clear * - this;omega
 have havgL:=_az hp4 hpq hBs hCs hcard_tot hLb_lt;simp only [sum_zero,sum_cons,add_zero] at havgL hL_ok
 have hp2B2:p2B.card=2:=by
   by_contra hne
   have hle1:p2B.card≤ 1:=by clear * - hne hp2_card;omega
   have hp2B_sum:p2B.sum≤ gw:=by
     rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
     · rw [card_eq_zero.mp h0,sum_zero];exact Nat.zero_le _
     · rcases card_eq_one.mp h1 with ⟨b2,hb2⟩
       rw [hb2,sum_singleton];exact (hB_bd b2 (by rw [hBp_eq,hb2];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_singleton_self b2)))))).2
   have hp2C_sum:3≤ p2C.sum:=by
     have h1:1≤ p2C.card:=by clear * - hp2_card hle1;omega
     rcases exists_mem_of_ne_zero (card_pos.mp h1) with ⟨c2,hc2⟩
     exact le_trans (hC_bd c2 (by rw [hCp_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr hc2))))).1
       (single_le_sum (fun _ _ => Nat.zero_le _) c2 hc2)
   rcases hex_Lb_T with ⟨x0,hx0_Lb,hx0_ge⟩;have hLb_sum:x_min≤ LbM.sum:=le_trans hx0_ge (single_le_sum (fun _ _ => Nat.zero_le _) x0 hx0_Lb);clear * - havgL hL_ok hp2B_sum hp2C_sum hLb_sum hsum_e hgv4;omega
 have hp2C0:p2C=0:=card_eq_zero.mp (by clear * - hp2B2 hp2_card;omega)
 rcases hp2B2_a0 hp2B2 with ⟨ha0_p2B,hLb_le_T⟩
 have hx2_ex : ∃ x2,p2B=a0_cov::ₘx2::ₘ0∧NoDivIn (Bp+Cp) a0_cov x2:=by
   have hc:(p2B.erase a0_cov).card=1:=by rw [card_erase_of_mem ha0_p2B,Nat.pred_eq_sub_one,hp2B2]
   rcases card_eq_one.mp hc with ⟨x2,hx2⟩
   have hp2B_eq:p2B=a0_cov::ₘx2::ₘ0:=by rw [← cons_erase ha0_p2B,hx2];rfl
   have hperm:a0_cov::ₘx2::ₘ0=u2::ₘv2::ₘ0:=by rw [← hp2B_eq,← hp2_eq,hp2C0,add_zero]
   refine ⟨x2,hp2B_eq,fun g hg ⟨h1,h2⟩ => ?_⟩
   have hm:a0_cov ∈ u2::ₘv2::ₘ0:=by rw [← hperm];exact mem_cons_self _ _
   rcases mem_cons.mp hm with rfl | h'
   · have hx:=_aU hperm;subst hx;exact hnd_uv g hg ⟨h1,h2⟩
   · have ha:=mem_singleton.mp h';subst ha;have hx:=_aU (hperm.trans (cons_swap _ _ _));subst hx;exact hnd_uv g hg ⟨h2,h1⟩
 rcases hx2_ex with ⟨x2,hp2B_eq,hnd_ax2⟩
 have hLcM_eq:LcM=(Cp.erase e1).erase e2:=by
   have h1:Cp=e1::ₘe2::ₘLcM:=by rw [hCp_eq,hp1C_eq,hp2C0,add_zero];simp only [cons_add,zero_add]
   rw [h1,erase_cons_head,erase_cons_head]
 have hx2_T:x2 ∈ Bp.erase a0_cov:=by
   rw [hBp_eq,hp1B0,zero_add,hp2B_eq,erase_add_left_pos LbM (mem_cons_self _ _),erase_cons_head];exact mem_add.mpr (Or.inl (mem_singleton_self x2))

 have hclose_axmin : ∀ (LbM':Multiset ℕ),Bp=0+(a0_cov::ₘx_min::ₘ0)+LbM' →
     LbM'≤ Bp.erase a0_cov→ NoDivIn (Bp+Cp) a0_cov x_min→ _p d p q s B C:=by
   intro LbM' hBp' hLb'_T hnd_axm
   have hLb'_card:LbM'.card=LbM.card:=by
     have h1:=congrArg Multiset.card hBp_eq;have h2:=congrArg Multiset.card hBp';rw [hp1B0,zero_add,hp2B_eq] at h1;rw [zero_add] at h2;simp only [card_add,card_cons,card_zero] at h1 h2;omega
   have hLb'_lt:LbM'.card < p - 3:=by rw [hLb'_card];exact hLb_lt
   have hLb'_pos:1≤ LbM'.card:=by
     have h2:=congrArg Multiset.card hBp';rw [zero_add] at h2;simp only [card_add,card_cons,card_zero] at h2;clear * - h2 hBp3;omega
   by_cases hLb'_c2:2≤ LbM'.card
   · exfalso
     have hBp_eq3:Bp.card=3:=by have:=congrArg Multiset.card hB_eq;rw [card_cons] at this;clear * - this hB_eq4;omega
     have hLb_eq1:LbM'.card=1:=by have:=congrArg Multiset.card hBp';rw [zero_add,card_add,card_cons,card_cons,card_zero] at this;clear * - this hBp_eq3;omega
     clear * - hLb'_c2 hLb_eq1;omega
   ·
     have hLb'_c1:LbM'.card=1:=by clear * - hLb'_pos hLb'_c2;omega
     rcases card_eq_one.mp hLb'_c1 with ⟨x3,hx3_eq⟩
     have hp5:5≤ p:=by clear * - hLb'_lt hLb'_c1;omega
     have hx3_ge:x_min≤ x3:=hxm_min x3 (hT_eq.symm ▸ mem_of_le hLb'_T (by rw [hx3_eq];exact mem_singleton_self x3))

     have hclose_with_ea : ∀ (ea eb : ℕ) (LcM':Multiset ℕ)
         (hCp_arg:Cp=(ea::ₘeb::ₘ0)+0+LcM'),NoDivIn (Bp+Cp) ea eb→ ea+eb+2≤ x_min →
         (ea≤ (LcM'.sort (· ≤ ·))[p - 4]'(by
           rw [length_sort]
           have hb:=congrArg Multiset.card (show B=gw::ₘ(0+(a0_cov::ₘx_min::ₘ0)+{x3}) by rw [hB_eq,hBp',hx3_eq])
           have hc:=congrArg Multiset.card (show C=gv::ₘ((ea::ₘeb::ₘ0)+0+LcM') by rw [hC_eq,hCp_arg])
           simp only [card_cons,card_add,card_singleton,card_zero] at hb hc
           clear * - hb hc hBC_pq hp5 hpq;omega)) →
         _p d p q s B C:=by
       intro ea eb LcM' hCp' hnd_ea hsum_ea hea_mid
       by_cases hLok:((ea::ₘeb::ₘ0:Multiset ℕ).sum+_f (LcM'.sort (· ≤ ·)) (p - 3 - min (p - 3) ({x3}:Multiset ℕ).card) : ℤ) -
           ((0:Multiset ℕ).sum+_d (({x3}:Multiset ℕ).sort (· ≤ ·)) (min (p - 3) ({x3}:Multiset ℕ).card) : ℤ)≤ (gw : ℤ) - 2
       · exact hrun_IIB1 ea eb a0_cov x_min (a0_cov::ₘx_min::ₘ0) 0 {x3} LcM' (by rw [← hx3_eq];exact hBp')
           hCp' (by simp) (by simp) hnd_ea hnd_axm hsum_ea hLok
       · have hmx1:_d (({x3}:Multiset ℕ).sort (· ≤ ·)) 1=x3:=by simp [_d]
         simp only [card_singleton,Nat.min_eq_right (show 1≤ p - 3 by clear * - hp5;omega),
           show p - 3 - 1=p - 4 by clear * - hp5;omega,hmx1,sum_zero,sum_cons,add_zero] at hLok
         exact sl_H4_H3__c3 hgv4 hgv_lt hp4 hpq hp5 hB_eq hC_eq (by rw [hBp',hx3_eq,zero_add])
           (by rw [hCp',add_zero]) hB_sum hC_sum hpq_s hBC_pq hB_bd hC_bd hnd_ea hnd_axm hsum_ea hx3_ge
           hea_mid (by clear * - hLok;omega)
     have hLc_pos:0 < (LcM.sort (· ≤ ·)).length:=by
       rw [length_sort];clear * - hcard_tot hLb'_card hLb'_c1 hp5 hpq;omega
     set c_min:=(LcM.sort (· ≤ ·))[0]'hLc_pos
     have hcmin_Lc:c_min ∈ LcM:=by rw [← sort_eq LcM (· ≤ ·)];exact mem_coe.mpr (getElem_mem hLc_pos)
     have hcmin_min : ∀ y ∈ LcM,c_min≤ y:=fun y hy => by
       rcases List.mem_iff_getElem.mp ((mem_sort (· ≤ ·)).mpr hy) with ⟨i,hi,rfl⟩
       exact _y (pairwise_sort LcM (· ≤ ·)) (Nat.zero_le i) hi
     by_cases h1le:e1≤ c_min
     · refine hclose_with_ea e1 e2 LcM (by rw [← hp1C_eq,← hp2C0];exact hCp_eq) hnd_e hsum_e ?_
       exact le_trans h1le (_y (pairwise_sort LcM (· ≤ ·)) (Nat.zero_le _) _)
     · by_cases h2le:e2≤ c_min
       · refine hclose_with_ea e2 e1 LcM (by rw [cons_swap,← hp1C_eq,← hp2C0];exact hCp_eq)
           (fun g hg ⟨h1,h2⟩ => hnd_e g hg ⟨h2,h1⟩) (by clear * - hsum_e;omega) ?_
         exact le_trans h2le (_y (pairwise_sort LcM (· ≤ ·)) (Nat.zero_le _) _)
       ·
         have hcmin_Cp:c_min ∈ Cp:=by rw [hCp_eq];exact mem_add.mpr (Or.inr hcmin_Lc)
         have hnot_cx : ¬ NoDivIn (Bp+Cp) x_min c_min:=hcovB x_min (hT_eq ▸ hxm_T) c_min hcmin_Cp
         have hex_g1 : ∃ g ∈ Bp+Cp,g ∣ x_min∧g ∣ c_min:=by
           by_contra h;push Not at h;exact hnot_cx (fun g hg ⟨h1,h2⟩ => h g hg h1 h2)
         rcases hex_g1 with ⟨g,hg_M,hg_xm,hg_cm⟩;rcases _bw hM3 hg_M with ⟨g1,hg1_M,hg1_g,hg1_min⟩;have hg1_xm:g1 ∣ x_min:=dvd_trans hg1_g hg_xm;have hg1_cm:g1 ∣ c_min:=dvd_trans hg1_g hg_cm;have hg1_3:3≤ g1:=hM3 g1 hg1_M
         have hg1_le_cm:g1≤ c_min:=Nat.le_of_dvd (by have:=(hC_bd c_min hcmin_Cp).1;omega) hg1_cm
         have hg1_lt_e1:g1 < e1:=by clear * - hg1_le_cm h1le;omega
         have hg1_lt_e2:g1 < e2:=by clear * - hg1_le_cm h2le;omega
         have hg1_ne_a0:g1≠ a0_cov:=fun h => hnd_axm g1 hg1_M ⟨h ▸ dvd_refl _,hg1_xm⟩
         have hg1_notBp:g1 ∉ Bp:=fun h => by
           have h1:=hxm_min g1 (hT_eq.symm ▸ (mem_erase_of_ne hg1_ne_a0).mpr h);clear * - h1 hg1_lt_e1 he1_lt_xm;omega
         have hg1_Cp:g1 ∈ Cp:=(mem_add.mp hg1_M).resolve_left hg1_notBp
         have hg1_Lc:g1 ∈ LcM:=by
           rw [hCp_eq,hp1C_eq,hp2C0,add_zero] at hg1_Cp;rcases mem_add.mp hg1_Cp with h12 | hLc
           · rcases mem_cons.mp h12 with rfl | h';omega;rw [mem_singleton.mp h'] at hg1_lt_e2;omega
           · exact hLc
         have hnd_g1e1:NoDivIn (Bp+Cp) g1 e1:=nodiv_of_min_elem hg1_min (fun h => by
           have:=he1_min g1 hg1_M h;clear * - this hg1_lt_e1;omega)
         have hsum_g1e1:g1+e1+2≤ x_min:=div_pair_sum_add_two_le hg1_3 he1_3 (by clear * - hxm_bd;omega)
           hg1_xm he1_xm (fun h => by have:=he1_min g1 hg1_M h;clear * - this hg1_lt_e1;omega)
           (fun h => by have:=Nat.le_of_dvd (by omega) h;clear * - this hg1_lt_e1;omega)
         set LcM':=e2::ₘLcM.erase g1
         have hCp':Cp=(g1::ₘe1::ₘ0)+0+LcM':=by
           rw [hCp_eq,hp1C_eq,hp2C0,add_zero,← cons_erase hg1_Lc];dsimp [LcM'];simp only [← singleton_add];abel
         refine hclose_with_ea g1 e1 LcM' hCp' hnd_g1e1 hsum_g1e1 ?_
         have hg1_le_all : ∀ y ∈ LcM',g1≤ y:=fun y hy => by
           dsimp [LcM'] at hy;rcases mem_cons.mp hy with rfl | hy
           · clear * - hg1_lt_e2;omega
           · exact le_trans hg1_le_cm (hcmin_min y (mem_of_mem_erase hy))
         exact hg1_le_all _ ((mem_sort (· ≤ ·)).mp (getElem_mem _))

 by_cases hx2_eq:x2=x_min
 · subst hx2_eq
   exact hclose_axmin LbM (by rw [hp1B0,hp2B_eq] at hBp_eq;exact hBp_eq) hLb_le_T hnd_ax2
 ·
   have hxm_Lb:x_min ∈ LbM:=by
     have h1:x_min ∈ Bp.erase a0_cov:=hT_eq ▸ hxm_T;rw [hBp_eq,hp1B0,zero_add,hp2B_eq,erase_add_left_pos LbM (mem_cons_self _ _),erase_cons_head] at h1;rcases mem_add.mp h1 with h2 | hLb
     · exact absurd (mem_singleton.mp h2).symm hx2_eq
     · exact hLb
   by_cases hnd_axm:NoDivIn (Bp+Cp) a0_cov x_min
   ·
     have hBp':Bp=0+(a0_cov::ₘx_min::ₘ0)+(x2::ₘLbM.erase x_min):=by
       conv_lhs => rw [hBp_eq,hp1B0,hp2B_eq,← cons_erase hxm_Lb]
       simp only [← singleton_add];abel
     have hLb'_T:x2::ₘLbM.erase x_min≤ Bp.erase a0_cov:=by
       rw [hBp',zero_add,erase_add_left_pos _ (mem_cons_self _ _),erase_cons_head];exact le_add_left _ _
     exact hclose_axmin (x2::ₘLbM.erase x_min) hBp' hLb'_T hnd_axm
   ·
     have hex_g : ∃ g ∈ Bp+Cp,g ∣ a0_cov∧g ∣ x_min:=by
       by_contra h;push Not at h;exact hnd_axm (fun g hg ⟨h1,h2⟩ => h g hg h1 h2)
     rcases hex_g with ⟨g,hg_M,hg_a0,hg_xm⟩;rcases _bw hM3 hg_M with ⟨g0,hg0_M,hg0_g,hg0_min⟩;have hg0_a0:g0 ∣ a0_cov:=dvd_trans hg0_g hg_a0;have hg0_xm:g0 ∣ x_min:=dvd_trans hg0_g hg_xm;have hg0_3:3≤ g0:=hM3 g0 hg0_M;have hg0_nx2 : ¬ g0 ∣ x2:=fun h => hnd_ax2 g0 hg0_M ⟨hg0_a0,h⟩;have hg0_ne_e1:g0≠ e1:=fun h => hg0_nx2 (h ▸ he1_div_T x2 hx2_T);have hg0_ne_e2:g0≠ e2:=fun h => hg0_nx2 (h ▸ he2_div_T x2 hx2_T)
     have hg0_ne_xm:g0≠ x_min:=fun h => by
       subst h;exact hnd_ax2 e1 (mem_add.mpr (Or.inr he1_Cp)) ⟨dvd_trans he1_xm hg0_a0,he1_div_T x2 hx2_T⟩
     have hg0_lt_xm:g0 < x_min:=lt_of_le_of_ne (Nat.le_of_dvd (by clear * - hxm_bd;omega) hg0_xm) hg0_ne_xm
     have hnd_g0x2:NoDivIn (Bp+Cp) g0 x2:=nodiv_of_min_elem hg0_min hg0_nx2

     have hg0_ne_a0:g0≠ a0_cov:=fun h => by
       subst h;have hnd_g0_e1 : ¬ g0 ∣ e1:=fun hd => hg0_ne_e1 (he1_min g0 hg0_M hd);have hnd_e1_g0 : ¬ e1 ∣ g0:=fun hd => hnd_ax2 e1 (mem_add.mpr (Or.inr he1_Cp)) ⟨hd,he1_div_T x2 hx2_T⟩;have hnd_g0_e2 : ¬ g0 ∣ e2:=fun hd => hg0_ne_e2 (he2_min g0 hg0_M hd);have hnd_e2_g0 : ¬ e2 ∣ g0:=fun hd => hnd_ax2 e2 (mem_add.mpr (Or.inr he2_Cp)) ⟨hd,he2_div_T x2 hx2_T⟩
       have hs1:g0+e1+2≤ x_min:=div_pair_sum_add_two_le hg0_3 he1_3 (by clear * - hxm_bd;omega) hg0_xm he1_xm hnd_g0_e1 hnd_e1_g0
       have hs2:g0+e2+2≤ x_min:=div_pair_sum_add_two_le hg0_3 he2_3 (by clear * - hxm_bd;omega) hg0_xm he2_xm hnd_g0_e2 hnd_e2_g0
       have h3sum:e1+e2+g0≤ x_min+gv - 4:=by
         by_cases hmin_le:min e1 e2≤ gv - 2
         · rcases le_total e1 e2 with h12 | h21
           · rw [min_eq_left h12] at hmin_le;clear * - hs2 hmin_le hgv4;omega
           · rw [min_eq_right h21] at hmin_le;clear * - hs1 hmin_le hgv4;omega
         ·
           have he12_sum:e1+e2=2 * gv - 1:=by clear * - hmin_le he12_le_gv he12_ne;omega
           have hcop:Nat.Coprime (gv - 1) gv:=by
             have:=Nat.coprime_self_add_left.mpr (Nat.coprime_one_left (gv - 1))
             rwa [show (gv - 1)+1=gv by clear * - hgv4;omega,Nat.coprime_comm] at this
           have hd_prod:(gv - 1) * gv ∣ x_min:=by
             have h1:(gv - 1) ∣ x_min:=by
               have:e1=gv - 1∨e2=gv - 1:=by clear * - hmin_le he12_le_gv he12_ne;omega
               rcases this with rfl | rfl;exact he1_xm;exact he2_xm
             have h2:gv ∣ x_min:=by
               have:e1=gv∨e2=gv:=by clear * - hmin_le he12_le_gv he12_ne;omega
               rcases this with rfl | rfl;exact he1_xm;exact he2_xm
             exact hcop.mul_dvd_of_dvd_of_dvd h1 h2
           have h2g0:2 * g0≤ x_min:=by
             rcases hg0_xm with ⟨k,hk⟩
             have hk2:2≤ k:=by
               by_contra hlt;have:k=0∨k=1:=by omega
               rcases this with rfl | rfl
               · rw [mul_zero] at hk;clear * - hk hxm_bd;omega
               · rw [mul_one] at hk;exact hg0_ne_xm hk.symm
             have:=Nat.mul_le_mul_left g0 hk2;rw [mul_comm] at this;clear * - this hk;omega
           by_cases hgv5:5≤ gv
           · have hxm_ge:(gv - 1) * gv≤ x_min:=Nat.le_of_dvd (by clear * - hxm_bd;omega) hd_prod
             have hq:2 * gv+6≤ (gv - 1) * gv:=by
               have h1:gv=(gv - 1)+1:=by clear * - hgv5;omega
               have h2:4≤ gv - 1:=by clear * - hgv5;omega
               calc 2 * gv+6=2 * (gv - 1)+8:=by clear * - h1;omega
                 _≤ 4 * (gv - 1)+(gv - 1):=by clear * - h2;omega
                 _=5 * (gv - 1):=by ring
                 _≤ gv * (gv - 1):=Nat.mul_le_mul_right _ hgv5
                 _=(gv - 1) * gv:=mul_comm _ _
             clear * - h2g0 hxm_ge hq he12_sum hgv5;omega
           · have hgv_eq4:gv=4:=by clear * - hgv4 hgv5;omega
             have hxm_ne12:x_min≠ 12:=fun h12 => by
               rw [h12] at hg0_xm
               have hg0_le6:g0≤ 6:=by clear * - h2g0 h12;omega
               have h34:(e1=3∧e2=4)∨(e1=4∧e2=3):=by clear * - hgv_eq4 hmin_le he12_le_gv he12_ne;omega
               clear * - hg0_3 hg0_le6 hg0_xm hnd_g0_e1 hnd_e1_g0 hnd_g0_e2 hnd_e2_g0 h34
               rcases h34 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> interval_cases g0 <;> simp_all
             have h12_dvd:12 ∣ x_min:=by rw [hgv_eq4] at hd_prod;simpa using hd_prod
             have hxm_ge24:24≤ x_min:=by
               rcases h12_dvd with ⟨k,hk⟩
               have hk2:2≤ k:=by
                 by_contra hlt
                 have:k=0∨k=1:=by omega
                 rcases this with rfl | rfl
                 · rw [mul_zero] at hk;clear * - hk hxm_bd;omega
                 · rw [mul_one] at hk;exact hxm_ne12 hk
               clear * - hk hk2;omega
             clear * - h2g0 hxm_ge24 he12_sum hgv_eq4;omega
       have hLb_sum:x_min≤ LbM.sum:=single_le_sum (fun _ _ => Nat.zero_le _) x_min hxm_Lb;have hx2_le:x2≤ gw:=(hB_bd x2 (mem_of_mem_erase hx2_T)).2;rw [hp2B_eq,hp2C0] at havgL;simp only [sum_cons,sum_zero,add_zero] at havgL;clear * - havgL hL_ok h3sum hLb_sum hx2_le hgv4;omega

     have hg0_notBp:g0 ∉ Bp:=fun h => by
       have h1:=hxm_min g0 (hT_eq.symm ▸ (mem_erase_of_ne hg0_ne_a0).mpr h);clear * - h1 hg0_lt_xm;omega
     have hg0_Cp:g0 ∈ Cp:=(mem_add.mp hg0_M).resolve_left hg0_notBp
     have hg0_Lc:g0 ∈ LcM:=by
       rw [hCp_eq,hp1C_eq,hp2C0,add_zero] at hg0_Cp;rcases mem_add.mp hg0_Cp with h12 | hLc
       · rcases mem_cons.mp h12 with rfl | h';exact absurd rfl hg0_ne_e1;exact absurd (mem_singleton.mp h') hg0_ne_e2
       · exact hLc
     have hBp':Bp=0+(x2::ₘ0)+(a0_cov::ₘLbM):=by
       rw [hBp_eq,hp1B0,hp2B_eq];simp only [← singleton_add];abel
     have hCp':Cp=(e1::ₘe2::ₘ0)+(g0::ₘ0)+LcM.erase g0:=by
       conv_lhs => rw [hCp_eq,hp1C_eq,hp2C0,add_zero,← cons_erase hg0_Lc]
       simp only [← singleton_add];abel
     refine hrun_IIB1 e1 e2 x2 g0 (x2::ₘ0) (g0::ₘ0) (a0_cov::ₘLbM) (LcM.erase g0)
       hBp' hCp' (by simp) (by simp) hnd_e (fun g hg ⟨h1,h2⟩ => hnd_g0x2 g hg ⟨h2,h1⟩) hsum_e ?_
     by_cases hge:p - 3≤ (a0_cov::ₘLbM).card
     · rw [Nat.min_eq_left hge,Nat.sub_self];simp only [_f,List.take_zero,List.sum_nil,sum_zero,sum_cons,add_zero];have hxm_in':x_min ∈ a0_cov::ₘLbM:=mem_cons_of_mem hxm_Lb
       have hmx_ge:x_min≤ _d ((a0_cov::ₘLbM).sort (· ≤ ·)) (p - 3) :=
         le_trans (_bH hxm_in') (_bn _ (by clear * - hp4;omega))
       clear * - hmx_ge hsum_e hgv4 hgv_lt;omega
     · have hlt':(a0_cov::ₘLbM).card < p - 3:=by omega
       rw [Nat.min_eq_right (le_of_lt hlt')]
       have hBs':gw+(0:Multiset ℕ).sum+(x2::ₘ0:Multiset ℕ).sum+(a0_cov::ₘLbM).sum=d:=by
         have:=congrArg Multiset.sum (show B=gw::ₘ(0+(x2::ₘ0)+(a0_cov::ₘLbM)) by rw [hB_eq,hBp'])
         rw [hB_sum,sum_cons,sum_add,sum_add] at this;clear * - this;omega
       have hCs':gv+(e1::ₘe2::ₘ0:Multiset ℕ).sum+(g0::ₘ0:Multiset ℕ).sum+(LcM.erase g0).sum=d:=by
         have:=congrArg Multiset.sum (show C=gv::ₘ((e1::ₘe2::ₘ0)+(g0::ₘ0)+LcM.erase g0) by rw [hC_eq,hCp'])
         rw [hC_sum,sum_cons,sum_add,sum_add] at this;clear * - this;omega
       have hct':(a0_cov::ₘLbM).card+(LcM.erase g0).card+6=p+q:=by
         have hb:=congrArg Multiset.card (show B=gw::ₘ(0+(x2::ₘ0)+(a0_cov::ₘLbM)) by rw [hB_eq,hBp'])
         have hc:=congrArg Multiset.card (show C=gv::ₘ((e1::ₘe2::ₘ0)+(g0::ₘ0)+LcM.erase g0) by rw [hC_eq,hCp'])
         simp only [card_cons,card_add,card_zero] at hb hc ⊢;clear * - hb hc hBC_pq;omega
       have havg':=_az hp4 hpq hBs' hCs' hct' hlt';have hx2_le:x2≤ gw:=(hB_bd x2 (mem_of_mem_erase hx2_T)).2
       have hLb'_sum:x_min+3≤ (a0_cov::ₘLbM).sum:=by
         rw [sum_cons];have h1:3≤ a0_cov:=(hB_bd a0_cov ha0_Bp).1;have h2:x_min≤ LbM.sum:=single_le_sum (fun _ _ => Nat.zero_le _) x_min hxm_Lb;clear * - h1 h2;omega
       simp only [sum_zero,sum_cons,add_zero] at havg' hLb'_sum ⊢;clear * - havg' hx2_le hLb'_sum hsum_e hg0_3 hgv4;omega

private lemma sl_H4_H4__c3 {d p q s gv f1 k a0_cov c2 : ℕ}
   {B C Bp Cp p1C LbM LcM:Multiset ℕ}
   (hgv4:4≤ gv) (hp4:4≤ p) (hpq:p≤ q) (hf1:f1=p∨f1=q)
   (hB_eq:B=(gv+1)::ₘBp) (hC_eq:C=gv::ₘCp)
   (hBp_eq:Bp=0+(a0_cov::ₘ0)+LbM) (hCp_eq:Cp=p1C+(c2::ₘ0)+LcM)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hpq_s:p+q+s=d)
   (hBC_pq:B.card+C.card=p+q)
   (hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ gv+1) (hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ gv)
   (hp1C_c:p1C.card=2) (ha0_le:a0_cov+1≤ gv)
   (hnd2:NoDivIn (Bp+Cp) a0_cov c2)
   (hLb_all : ∀ x ∈ LbM,x=gv) (hLc_all : ∀ y ∈ LcM,y=gv)
   (hk_lo:f1 - 3 - min (f1 - 3) LcM.card≤ k) (hk_lt:k < min (f1 - 3) LbM.card)
   (hL_eq:(p1C.sum+_f (LcM.sort (· ≤ ·)) (f1 - 3 - k) : ℤ) -
     ((0:Multiset ℕ).sum+_d (LbM.sort (· ≤ ·)) k : ℤ)=(gv : ℤ)+1) :
   _p d p q s B C:=by
 have hB_ge3 : ∀ x ∈ Bp,3≤ x:=fun x hx => (hB_bd x hx).1;have hC_ge3 : ∀ y ∈ Cp,3≤ y:=fun y hy => (hC_bd y hy).1;set r:=f1 - 3 - k;have hk_lt_Lb:k < LbM.card:=lt_of_lt_of_le hk_lt (Nat.min_le_right _ _);have hk_lt_m1:k < f1 - 3:=lt_of_lt_of_le hk_lt (Nat.min_le_left _ _)
 have hr_ge1:1≤ r:=by dsimp [r];clear * - hk_lt_m1;omega
 have hr_le_Lc:r≤ LcM.card:=by dsimp [r];clear * - hk_lo;omega
 have hLb_rep:LbM=Multiset.replicate LbM.card gv:=_j hLb_all;have hLc_rep:LcM=Multiset.replicate LcM.card gv:=_j hLc_all;set B1:=Multiset.replicate k gv;set B2:=(a0_cov::ₘ0)+Multiset.replicate (LbM.card - k) gv;set C1:=p1C+Multiset.replicate r gv;set C2:=(c2::ₘ0)+Multiset.replicate (LcM.card - r) gv
 have hBp_sp:Bp=B1+B2:=by
   rw [hBp_eq,zero_add,hLb_rep];dsimp [B1,B2];simp only [← singleton_add]
   calc ({a0_cov}:Multiset ℕ)+Multiset.replicate LbM.card gv
       = ({a0_cov}:Multiset ℕ)+(Multiset.replicate k gv+Multiset.replicate (LbM.card - k) gv):=by
         rw [← replicate_add,Nat.add_sub_of_le (le_of_lt hk_lt_Lb)]
     _=Multiset.replicate k gv+({a0_cov}+Multiset.replicate (LbM.card - k) gv):=by abel
 have hCp_sp:Cp=C1+C2:=by
   rw [hCp_eq,hLc_rep];dsimp [C1,C2];simp only [← singleton_add]
   calc p1C+({c2}:Multiset ℕ)+Multiset.replicate LcM.card gv
       = p1C+({c2}:Multiset ℕ)+(Multiset.replicate r gv+Multiset.replicate (LcM.card - r) gv):=by
         rw [← replicate_add,Nat.add_sub_of_le hr_le_Lc]
     _=p1C+Multiset.replicate r gv+({c2}+Multiset.replicate (LcM.card - r) gv):=by abel
 have hms_Lc:_f (LcM.sort (· ≤ ·)) (f1 - 3 - k)=r * gv :=
   _N (fun y hy => hLc_all y (by rw [← sort_eq LcM (· ≤ ·)];exact mem_coe.mpr hy))
     (by rw [length_sort];exact hr_le_Lc)
 have hmx_Lb:_d (LbM.sort (· ≤ ·)) k=k * gv :=
   _M (fun x hx => hLb_all x (by rw [← sort_eq LbM (· ≤ ·)];exact mem_coe.mpr hx))
     (by rw [length_sort];clear * - hk_lt_Lb;omega)
 have hdiff:(C1.sum : ℤ) - (B1.sum : ℤ)=(gv : ℤ)+1:=by
   dsimp [B1,C1];rw [sum_add,sum_replicate,sum_replicate,smul_eq_mul,smul_eq_mul];simp only [sum_zero] at hL_eq;rw [hms_Lc,hmx_Lb] at hL_eq;clear * - hL_eq;omega
 have hB2C2:(B2.sum : ℤ) - (C2.sum : ℤ)=(gv : ℤ):=by
   have hb:=congrArg Multiset.sum (show B=(gv+1)::ₘ(B1+B2) by rw [hB_eq,hBp_sp])
   have hc:=congrArg Multiset.sum (show C=gv::ₘ(C1+C2) by rw [hC_eq,hCp_sp])
   rw [hB_sum,sum_cons,sum_add] at hb;rw [hC_sum,sum_cons,sum_add] at hc;clear * - hb hc hdiff;omega
 have hcards:(B1.card+C1.card+1=p∧B2.card+C2.card+1=q) ∨
     (B1.card+C1.card+1=q∧B2.card+C2.card+1=p):=by
   have h1:B1.card+C1.card+1=f1:=by
     dsimp [B1,C1,r];rw [card_add,card_replicate,card_replicate,hp1C_c];clear * - hk_lt_m1 hp4 hpq hf1;omega
   have htot:B1.card+C1.card+1+(B2.card+C2.card+1)=p+q:=by
     have hb:=congrArg Multiset.card (show B=(gv+1)::ₘ(B1+B2) by rw [hB_eq,hBp_sp])
     have hc:=congrArg Multiset.card (show C=gv::ₘ(C1+C2) by rw [hC_eq,hCp_sp])
     simp only [card_cons,card_add] at hb hc ⊢;clear * - hb hc hBC_pq;omega
   rcases hf1 with rfl | rfl
   · exact Or.inl ⟨h1,by clear * - h1 htot;omega⟩
   · exact Or.inr ⟨h1,by clear * - h1 htot;omega⟩
 have hgv_C1:gv ∈ C1:=mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by clear * - hr_ge1;omega,rfl⟩))
 set C1':=C1.erase gv;set B2':=Multiset.replicate (LbM.card - k) gv;have hB2_eq:B2=a0_cov::ₘB2':=rfl;have hC1_cons:C1=gv::ₘC1':=(cons_erase hgv_C1).symm
 have hB2'_ne:B2'≠ 0:=by
   dsimp [B2'];intro h0;have:=congrArg Multiset.card h0;rw [card_replicate,card_zero] at this;clear * - this hk_lt_Lb;omega
 have hC1'_ne:C1'≠ 0:=by
   intro h0;have:=congrArg Multiset.card hC1_cons;rw [h0,card_cons,card_zero] at this
   have hc1:3≤ C1.card:=by dsimp [C1];rw [card_add,card_replicate,hp1C_c];clear * - hr_ge1;omega
   clear * - this hc1;omega
 have hC1'_s:C1'.sum+gv=C1.sum:=by
   have:=congrArg Multiset.sum hC1_cons;rw [sum_cons] at this;clear * - this;omega
 have hC1'_c:C1'.card+1=C1.card:=by
   have:=congrArg Multiset.card hC1_cons;rw [card_cons] at this;clear * - this;omega
 have hB2'_s:B2'.sum+a0_cov=B2.sum:=by
   have:=congrArg Multiset.sum hB2_eq;rw [sum_cons] at this;clear * - this;omega
 have hB2'_c:B2'.card+1=B2.card:=by
   have:=congrArg Multiset.card hB2_eq;rw [card_cons] at this;clear * - this;omega
 have hT1_sum:1+B1.sum=C1'.sum:=by clear * - hC1'_s hdiff;omega
 have ht1:_e C1'.sum (1::ₘB1) C1':=by
   refine _af le_rfl hC1'_ne (fun w hw => ?_) hT1_sum rfl;rcases mem_add.mp hw with h | h
   · have:=hB_ge3 w (by rw [hBp_sp];exact mem_add.mpr (Or.inl h));omega
   · have:=hC_ge3 w (by rw [hCp_sp];exact mem_add.mpr (Or.inl (mem_of_mem_erase h)));omega
 set v2:=gv - a0_cov
 have hv2_ge1:1≤ v2:=by dsimp [v2];clear * - ha0_le;omega
 have hT2_sum:v2+C2.sum=B2'.sum:=by dsimp [v2];clear * - hB2'_s hB2C2 ha0_le;omega
 have ht2:_e B2'.sum B2' (v2::ₘC2):=by
   apply _E
   refine sl_H4_H3__am hv2_ge1 hB2'_ne
     (fun y hy => by have:=hC_ge3 y (by rw [hCp_sp];exact mem_add.mpr (Or.inr hy));omega)
     (fun x hx => by have:=hB_ge3 x (by rw [hBp_sp,hB2_eq];exact mem_add.mpr (Or.inr (mem_cons_of_mem hx)));omega)
     hT2_sum rfl (fun hmem => ?_)
   set g:=((v2::ₘC2)+B2').gcd
   have hg_v2:g ∣ v2:=gcd_dvd (by rw [cons_add];exact mem_cons_self _ _)
   have hg_c2:g ∣ c2:=gcd_dvd (by rw [cons_add];exact mem_cons_of_mem (mem_add.mpr (Or.inl (mem_add.mpr (Or.inl (mem_cons_self _ _))))))
   have hg_gv:g ∣ gv:=gcd_dvd (by rw [cons_add];exact mem_cons_of_mem (mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by clear * - hk_lt_Lb;omega,rfl⟩))))
   have hg_a0:g ∣ a0_cov:=by
     have:=Nat.dvd_sub hg_gv hg_v2;rwa [show gv - v2=a0_cov by dsimp [v2];clear * - ha0_le;omega] at this
   have hg_M:g ∈ Bp+Cp:=by
     rcases mem_add.mp hmem with h | h
     · exact mem_add.mpr (Or.inr (by rw [hCp_sp];exact mem_add.mpr (Or.inr h)))
     · exact mem_add.mpr (Or.inl (by rw [hBp_sp,hB2_eq];exact mem_add.mpr (Or.inr (mem_cons_of_mem h))))
   exact hnd2 g hg_M ⟨hg_a0,hg_c2⟩
 have ha0_ge3:3≤ a0_cov:=hB_ge3 a0_cov (by rw [hBp_sp,hB2_eq];exact mem_add.mpr (Or.inr (mem_cons_self _ _)))
 have hB_c4:B=(gv+1)::ₘa0_cov::ₘ(B1+B2'):=by
   rw [hB_eq,hBp_sp,hB2_eq];simp only [← singleton_add];abel
 have hC_c4:C=gv::ₘ(a0_cov+v2)::ₘ(C1'+C2):=by
   rw [show a0_cov+v2=gv by dsimp [v2];clear * - ha0_le;omega]
   conv_lhs => rw [hC_eq,hCp_sp,← cons_erase hgv_C1]
   simp only [← singleton_add];abel
 have hd_eq:gv+a0_cov+C1'.sum+B2'.sum=d:=by
   have hb:=congrArg Multiset.sum hB_c4;rw [hB_sum,sum_cons,sum_cons,sum_add] at hb;clear * - hb hT1_sum;omega
 have hd1_ge:B1.card+C1'.card≤ C1'.sum:=by
   have h1:=card_nsmul_le_sum (s:=B1) (a:=3) (fun x hx => hB_ge3 x (by rw [hBp_sp];exact mem_add.mpr (Or.inl hx)))
   have h2:=card_nsmul_le_sum (s:=C1') (a:=3) (fun y hy => hC_ge3 y (by rw [hCp_sp];exact mem_add.mpr (Or.inl (mem_of_mem_erase hy))))
   rw [smul_eq_mul] at h1 h2;clear * - h1 h2 hT1_sum;omega
 have hd2_ge:B2'.card+C2.card≤ B2'.sum:=by
   have h1:=card_nsmul_le_sum (s:=B2') (a:=3) (fun x hx => hB_ge3 x (by rw [hBp_sp,hB2_eq];exact mem_add.mpr (Or.inr (mem_cons_of_mem hx))))
   have h2:=card_nsmul_le_sum (s:=C2) (a:=3) (fun y hy => hC_ge3 y (by rw [hCp_sp];exact mem_add.mpr (Or.inr hy)))
   rw [smul_eq_mul] at h1 h2;clear * - h1 h2 hT2_sum;omega
 rcases hcards with ⟨hcp,hcq⟩ | ⟨hcq,hcp⟩
 · exact _c9 (by clear * - hgv4;omega) (by clear * - ha0_ge3;omega) (by clear * - hgv4;omega) (by clear * - ha0_ge3;omega)
     rfl hB_c4 hC_c4 hd_eq hpq_s (by clear * - hC1'_c hcp;omega) (by clear * - hB2'_c hcq;omega)
     hd1_ge hd2_ge ht1 ht2
 · exact _bb (_c9 (by clear * - hgv4;omega) (by clear * - ha0_ge3;omega) (by clear * - hgv4;omega) (by clear * - ha0_ge3;omega)
     rfl hB_c4 hC_c4 hd_eq (by clear * - hpq_s;omega) (by clear * - hC1'_c hcq;omega) (by clear * - hB2'_c hcp;omega)
     hd1_ge hd2_ge ht1 ht2)

private lemma sl_H4_H4__cj {d p q s gw gv a0_cov x_min e1 e2 u2 v2 : ℕ}
   {B C Bp Cp T_cov p1B p1C p2B p2C Br1 LbM LcM:Multiset ℕ}
   (hgv4:4≤ gv) (hgv_lt:gv < gw) (hp4:4≤ p) (hpq:p≤ q)
   (hB_eq:B=gw::ₘBp) (hC_eq:C=gv::ₘCp)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hpq_s:p+q+s=d)
   (hBC_pq:B.card+C.card=p+q) (hBp3:3≤ Bp.card)
   (hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ gw) (hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ gv)
   (hM3 : ∀ x ∈ Bp+Cp,3≤ x)
   (ha0_Bp:a0_cov ∈ Bp) (hcovB : ∀ x ∈ Bp.erase a0_cov,∀ y ∈ Cp,¬ NoDivIn (Bp+Cp) x y)
   (hT_eq:T_cov=Bp.erase a0_cov) (hT2:2≤ T_cov.card)
   (hxm_T:x_min ∈ T_cov) (hxm_min : ∀ x ∈ T_cov,x_min≤ x)
   (hxm_bd:3≤ x_min∧x_min≤ gw)
   (he1_notT:e1 ∉ T_cov) (he2_notT:e2 ∉ T_cov)
   (he12_le_gv:e1≤ gv∧e2≤ gv) (hsum_e:e1+e2+2≤ x_min)
   (he1_min : ∀ t ∈ Bp+Cp,t ∣ e1→ t=e1) (he2_min : ∀ t ∈ Bp+Cp,t ∣ e2→ t=e2)
   (he1_xm:e1 ∣ x_min) (he2_xm:e2 ∣ x_min)
   (hnd_e:NoDivIn (Bp+Cp) e1 e2) (hnd_uv:NoDivIn (Bp+Cp) u2 v2)
   (hBp1:Bp=p1B+Br1) (hCp1:Cp=p1C+(p2C+LcM))
   (hBr1:Br1=p2B+LbM)
   (hBp_eq:Bp=p1B+p2B+LbM) (hCp_eq:Cp=p1C+p2C+LcM)
   (hp1_eq:p1B+p1C=e1::ₘe2::ₘ0) (hp2_eq:p2B+p2C=u2::ₘv2::ₘ0)
   (hp1_card:p1B.card+p1C.card=2) (hp2_card:p2B.card+p2C.card=2)
   (hp1B_1:p1B.card=1)
   (hcov_weak:(∃ a0 ∈ Bp,∀ x ∈ Bp.erase a0,∀ y ∈ Cp,¬ NoDivIn (Bp+Cp) x y) ∨
     (∃ c0 ∈ Cp,∀ x ∈ Bp,∀ y ∈ Cp.erase c0,¬ NoDivIn (Bp+Cp) x y))
   (hB1_c1_of_xmin : ∀ (p2B' p2C' LbM' LcM':Multiset ℕ) (a1' b1' a2' b2' : ℕ),
     Bp=0+p2B'+LbM'→ Cp=(a1'::ₘb1'::ₘ0)+p2C'+LcM' →
     p2B'.card+p2C'.card=2→ a2'::ₘb2'::ₘ0≤ p2B'+p2C'→ NoDivIn (Bp+Cp) a2' b2' →
     (a1'+5≤ x_min∨b1'+5≤ x_min) →
     ∀ B1f B2f C1f C2f:Multiset ℕ,
       LbM'=B1f+B2f→ LcM'=C1f+C2f→ (0+B1f).card=1 →
       (∀ y ∈ (a1'::ₘb1'::ₘ0)+C1f,gv - 1≤ y)→ ((a1'::ₘb1'::ₘ0)+C1f).sum=(0+B1f).sum→ C2f≠ 0) :
   _p d p q s B C:=by
 have hp1C1:p1C.card=1:=by clear * - hp1B_1 hp1_card;omega
 rcases card_eq_one.mp hp1B_1 with ⟨eb,hp1B_eq0⟩;rcases card_eq_one.mp hp1C1 with ⟨ec,hp1C_eq0⟩;have hp1B_eq:p1B=eb::ₘ0:=hp1B_eq0;have hp1C_eq:p1C=ec::ₘ0:=hp1C_eq0
 have heb_eq:eb=a0_cov:=by
   by_contra hne
   have heb_Bp:eb ∈ Bp:=by rw [hBp1,hp1B_eq];exact mem_add.mpr (Or.inl (mem_cons_self _ _))
   have heb_T:eb ∈ T_cov:=hT_eq.symm ▸ (mem_erase_of_ne hne).mpr heb_Bp
   have heb_e:eb ∈ e1::ₘe2::ₘ0:=by rw [← hp1_eq,hp1B_eq];exact mem_add.mpr (Or.inl (mem_cons_self _ _))
   rcases mem_cons.mp heb_e with rfl | h2;exact he1_notT heb_T;rw [mem_singleton.mp h2] at heb_T;exact he2_notT heb_T
 rw [heb_eq] at hp1B_eq
 have he_perm:a0_cov::ₘec::ₘ0=e1::ₘe2::ₘ0:=by rw [← hp1_eq,hp1B_eq,hp1C_eq];simp
 have ha0_3:3≤ a0_cov:=(hB_bd a0_cov ha0_Bp).1
 have hec_Cp:ec ∈ Cp:=by rw [hCp1,hp1C_eq];exact mem_add.mpr (Or.inl (mem_cons_self _ _))
 have hec_bd:3≤ ec∧ec≤ gv:=hC_bd ec hec_Cp
 have ha0_le_gv:a0_cov≤ gv:=by
   have:a0_cov ∈ e1::ₘe2::ₘ0:=by rw [← he_perm];exact mem_cons_self _ _
   rcases mem_cons.mp this with rfl | h2;exact he12_le_gv.1;rw [mem_singleton.mp h2];exact he12_le_gv.2
 have hsum_ac:a0_cov+ec+2≤ x_min:=by
   have:a0_cov+ec=e1+e2:=by have:=congrArg Multiset.sum he_perm;simpa using this
   clear * - this hsum_e;omega
 have ha0_min : ∀ t ∈ Bp+Cp,t ∣ a0_cov→ t=a0_cov:=by
   have:a0_cov ∈ e1::ₘe2::ₘ0:=by rw [← he_perm];exact mem_cons_self _ _
   rcases mem_cons.mp this with rfl | h2;exact he1_min;rw [mem_singleton.mp h2];exact he2_min
 have hec_min : ∀ t ∈ Bp+Cp,t ∣ ec→ t=ec:=by
   have:ec ∈ e1::ₘe2::ₘ0:=by rw [← he_perm];exact mem_cons_of_mem (mem_cons_self _ _)
   rcases mem_cons.mp this with rfl | h2;exact he1_min;rw [mem_singleton.mp h2];exact he2_min
 have ha0_xm:a0_cov ∣ x_min:=by
   have:a0_cov ∈ e1::ₘe2::ₘ0:=by rw [← he_perm];exact mem_cons_self _ _
   rcases mem_cons.mp this with rfl | h2;exact he1_xm;rw [mem_singleton.mp h2];exact he2_xm
 have hec_xm:ec ∣ x_min:=by
   have:ec ∈ e1::ₘe2::ₘ0:=by rw [← he_perm];exact mem_cons_of_mem (mem_cons_self _ _)
   rcases mem_cons.mp this with rfl | h2;exact he1_xm;rw [mem_singleton.mp h2];exact he2_xm
 have hnd_ac:NoDivIn (Bp+Cp) a0_cov ec:=fun g hg ⟨h1,h2⟩ => by
   have hm:a0_cov ∈ e1::ₘe2::ₘ0:=by rw [← he_perm];exact mem_cons_self _ _
   rcases mem_cons.mp hm with rfl | h'
   · have hx:=_aU he_perm;subst hx;exact hnd_e g hg ⟨h1,h2⟩
   · have ha:=mem_singleton.mp h';subst ha;have hx:=_aU (he_perm.trans (cons_swap _ _ _));subst hx;exact hnd_e g hg ⟨h2,h1⟩
 have hec_div_T : ∀ x ∈ Bp.erase a0_cov,ec ∣ x:=fun x hx => by
   by_contra hnd;exact hcovB x hx ec hec_Cp (fun g hg ⟨h1,h2⟩ => nodiv_of_min_elem hec_min hnd g hg ⟨h2,h1⟩)
 have hBr1_eq:Br1=Bp.erase a0_cov:=by
   have:=congrArg (fun M => M.erase a0_cov) hBp1;rw [hp1B_eq,Multiset.erase_add_left_pos Br1 (mem_cons_self _ _),erase_cons_head,zero_add] at this;exact this.symm

 have hp2B0:p2B=0:=Multiset.eq_zero_of_forall_notMem (fun x hx => by
   have hx_T:x ∈ Bp.erase a0_cov:=by rw [← hBr1_eq,hBr1];exact mem_add.mpr (Or.inl hx)
   rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (show p2C.card≤ 1 by
     have:=card_pos.mpr (_s hx);clear * - this hp2_card;omega) with hc0 | hc1
   · have hp2C0:p2C=0:=card_eq_zero.mp hc0;rw [hp2C0,add_zero] at hp2_eq
     have hu_T:u2 ∈ Bp.erase a0_cov:=by rw [← hBr1_eq,hBr1,hp2_eq];exact mem_add.mpr (Or.inl (mem_cons_self _ _))
     have hv_T:v2 ∈ Bp.erase a0_cov:=by rw [← hBr1_eq,hBr1,hp2_eq];exact mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_self _ _)))
     exact hnd_uv ec (mem_add.mpr (Or.inr hec_Cp)) ⟨hec_div_T u2 hu_T,hec_div_T v2 hv_T⟩
   · rcases card_eq_one.mp hc1 with ⟨yc,hyc⟩
     have hyc_Cp:yc ∈ Cp:=by rw [hCp_eq,hyc];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_singleton_self yc))))
     have hp2B1:p2B={x}:=by
       have hc:p2B.card=1:=by clear * - hc1 hp2_card;omega
       rcases card_eq_one.mp hc with ⟨x',hx'⟩;rw [hx'] at hx;rw [hx',mem_singleton.mp hx]
     have hperm:x::ₘyc::ₘ0=u2::ₘv2::ₘ0:=by rw [← hp2_eq,hp2B1,hyc];simp
     have hnd_xy:NoDivIn (Bp+Cp) x yc:=fun g hg ⟨h1,h2⟩ => by
       have hm:x ∈ u2::ₘv2::ₘ0:=by rw [← hperm];exact mem_cons_self _ _
       rcases mem_cons.mp hm with rfl | h'
       · have hy:=_aU hperm;subst hy;exact hnd_uv g hg ⟨h1,h2⟩
       · have hx':=mem_singleton.mp h';subst hx';have hy:=_aU (hperm.trans (cons_swap _ _ _));subst hy;exact hnd_uv g hg ⟨h2,h1⟩
     exact hcovB x hx_T yc hyc_Cp hnd_xy)
 have hp2C_eq:p2C=u2::ₘv2::ₘ0:=by rw [hp2B0,zero_add] at hp2_eq;exact hp2_eq
 have hLbM_eq:LbM=Bp.erase a0_cov:=by rw [← hBr1_eq,hBr1,hp2B0,zero_add]
 have hLb_c2:2≤ LbM.card:=by rw [hLbM_eq,← hT_eq];exact hT2
 have hcard_tot:LbM.card+LcM.card+6=p+q:=by
   have hb:=congrArg Multiset.card (show B=gw::ₘ(p1B+p2B+LbM) by rw [hB_eq,hBp_eq])
   have hc:=congrArg Multiset.card (show C=gv::ₘ(p1C+p2C+LcM) by rw [hC_eq,hCp_eq])
   simp only [card_cons,card_add] at hb hc;clear * - hb hc hBC_pq hp1_card hp2_card;omega
 have hLb_sum:2 * x_min≤ LbM.sum:=by
   have h1:=card_nsmul_le_sum (s:=LbM) (a:=x_min) (fun x hx => hxm_min x (hT_eq.symm ▸ (hLbM_eq ▸ hx)));rw [smul_eq_mul] at h1;exact le_trans (Nat.mul_le_mul_right x_min hLb_c2) h1

 have hL_hi_init:((ec::ₘ0:Multiset ℕ).sum+_f (LcM.sort (· ≤ ·)) (p - 3 - min (p - 3) LbM.card) : ℤ) -
     ((a0_cov::ₘ0:Multiset ℕ).sum+_d (LbM.sort (· ≤ ·)) (min (p - 3) LbM.card) : ℤ)≤ (gw : ℤ) - 2:=by
   by_cases hLb_ge:p - 3≤ LbM.card
   · rw [Nat.min_eq_left hLb_ge,Nat.sub_self];simp only [_f,List.take_zero,List.sum_nil,sum_cons,sum_zero,add_zero];clear * - hec_bd ha0_3 hgv_lt;omega
   · have hLb_lt:LbM.card < p - 3:=by omega
     rw [Nat.min_eq_right (le_of_lt hLb_lt)]
     have hBs:gw+(a0_cov::ₘ0:Multiset ℕ).sum+(0:Multiset ℕ).sum+LbM.sum=d:=by
       have:=congrArg Multiset.sum (show B=gw::ₘ((a0_cov::ₘ0)+0+LbM) by rw [hB_eq,hBp_eq,hp1B_eq,hp2B0])
       rw [hB_sum,sum_cons,sum_add,sum_add] at this;clear * - this;omega
     have hCs:gv+(ec::ₘ0:Multiset ℕ).sum+(u2::ₘv2::ₘ0:Multiset ℕ).sum+LcM.sum=d:=by
       have:=congrArg Multiset.sum (show C=gv::ₘ((ec::ₘ0)+(u2::ₘv2::ₘ0)+LcM) by rw [hC_eq,hCp_eq,hp1C_eq,hp2C_eq])
       rw [hC_sum,sum_cons,sum_add,sum_add] at this;clear * - this;omega
     have havg:=_az hp4 hpq hBs hCs hcard_tot hLb_lt;simp only [sum_cons,sum_zero,add_zero] at havg ⊢;clear * - havg hec_bd ha0_3 hLb_sum hsum_ac;omega
 by_cases hU_ok : -((gv : ℤ) - 2)≤ ((ec::ₘ0:Multiset ℕ).sum+_d (LcM.sort (· ≤ ·)) (p - 3 - (p - 3 - min (p - 3) LcM.card)) : ℤ) -
     ((a0_cov::ₘ0:Multiset ℕ).sum+_f (LbM.sort (· ≤ ·)) (p - 3 - min (p - 3) LcM.card) : ℤ)
 ·
   refine sl_H4_H1__cb hgv4 hgv_lt hp4 hpq hB_eq hC_eq (by rw [hBp_eq,hp1B_eq,hp2B0]) (by rw [hCp_eq,hp1C_eq,hp2C_eq])
     hB_sum hC_sum hpq_s hBC_pq hBp3 hB_bd hC_bd (by simp) (by simp) (by simp) hnd_ac (by simp) hnd_uv hcov_weak
     (fun B1f B2f C1f C2f _ _ hB1c hC1_ge hbal => by
       exfalso
       have hB1f0:B1f=0:=by simpa [card_add] using hB1c
       have hC1_c2:2≤ ((ec::ₘ0)+C1f).card:=by

         by_cases h0:C1f=0
         · rw [hB1f0,h0,add_zero,add_zero,sum_cons,sum_cons,sum_zero,add_zero,add_zero] at hbal;exact absurd hbal.symm (fun h => hnd_ac a0_cov (mem_add.mpr (Or.inl ha0_Bp)) ⟨dvd_refl _,h ▸ dvd_refl _⟩)
         · rw [card_add,card_cons,card_zero];have:=card_pos.mpr h0;omega
       have hC1_s:2 * (gv - 1)≤ ((ec::ₘ0)+C1f).sum:=by
         have h1:=card_nsmul_le_sum (s:=(ec::ₘ0)+C1f) (a:=gv - 1) hC1_ge;rw [smul_eq_mul] at h1;exact le_trans (Nat.mul_le_mul_right (gv - 1) hC1_c2) h1
       rw [hB1f0,add_zero,sum_cons,sum_zero,add_zero] at hbal
       clear * - hC1_s hbal ha0_le_gv hgv4;omega)
     hL_hi_init hU_ok ?_
   intro k hk1 hk2 hgw_le hL_ge hU_le hLf hUf
   refine _bN hgv4 (le_of_lt hgv_lt) hgw_le hp4 hpq (Or.inl rfl) hB_eq hC_eq
     (by rw [hBp_eq,hp1B_eq,hp2B0]) (by rw [hCp_eq,hp1C_eq,hp2C_eq])
     hB_sum hC_sum hpq_s hBC_pq hBp3 hB_bd hC_bd (by simp) (by simp) (by simp) hnd_ac (by simp) hnd_uv
     hk1 hk2 hL_ge hU_le hLf hUf ?_ ?_
   · left
     refine ⟨a0_cov,ha0_Bp,hcovB,fun h0 => by omega,fun _ _ h0 => by omega,
       fun hLb1 _ _ _ => by clear * - hLb1 hLb_c2;omega,?_,?_,fun h0 => by omega⟩
     · intro _ _ ⟨m,hLb_rep⟩
       have hm1:1≤ m:=by
         have:=congrArg Multiset.card hLb_rep;rw [card_cons,card_replicate] at this;clear * - this hLb_c2;omega
       have hd1:ec ∣ (gv - 1):=hec_div_T (gv - 1) (hLbM_eq ▸ (by rw [hLb_rep];exact mem_cons_self _ _))
       have hd2:ec ∣ gv:=hec_div_T gv (hLbM_eq ▸ (by rw [hLb_rep];exact mem_cons_of_mem (mem_replicate.mpr ⟨by omega,rfl⟩)))
       have hd_one:ec ∣ 1:=by have:=Nat.dvd_sub hd2 hd1;rwa [show gv - (gv - 1)=1 by clear * - hgv4;omega] at this
       have:=Nat.le_of_dvd Nat.one_pos hd_one;clear * - this hec_bd;omega
     · intro _ _ ⟨m,hLb_rep⟩
       have hm1:1≤ m:=by
         have:=congrArg Multiset.card hLb_rep;rw [card_cons,card_replicate] at this;clear * - this hLb_c2;omega
       have hd1:ec ∣ (gv+1):=hec_div_T (gv+1) (hLbM_eq ▸ (by rw [hLb_rep];exact mem_cons_self _ _))
       have hd2:ec ∣ gv:=hec_div_T gv (hLbM_eq ▸ (by rw [hLb_rep];exact mem_cons_of_mem (mem_replicate.mpr ⟨by omega,rfl⟩)))
       have hd_one:ec ∣ 1:=by have:=Nat.dvd_sub hd1 hd2;rwa [show gv+1 - gv=1 by omega] at this
       have:=Nat.le_of_dvd Nat.one_pos hd_one;clear * - this hec_bd;omega
   · left;intro m0 hm0 _ _
     have hm0_ge:gv - 1≤ m0:=by rcases hm0 with rfl | rfl <;> omega
     have hne_ac:a0_cov≠ ec:=fun h => hnd_ac a0_cov (mem_add.mpr (Or.inl ha0_Bp)) ⟨dvd_refl _,h ▸ dvd_refl _⟩;refine ⟨?_,fun _ _ _ => Or.inr rfl⟩;simp only [sum_cons,sum_zero,add_zero];intro hd
     have habs:Int.natAbs ((ec : ℤ) - (a0_cov : ℤ))≠ 0:=by clear * - hne_ac;omega
     have hdN:m0 ∣ Int.natAbs ((ec : ℤ) - (a0_cov : ℤ)):=Int.natCast_dvd.mp hd;have hle:=Nat.le_of_dvd (Nat.pos_of_ne_zero habs) hdN;clear * - hle hsum_ac hxm_bd hgw_le ha0_3 hec_bd hm0_ge hgv4;omega
 ·
   have hu2_Cp:u2 ∈ Cp:=by rw [hCp_eq,hp2C_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_cons_self _ _))))
   have hv2_Cp:v2 ∈ Cp:=by rw [hCp_eq,hp2C_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_cons_of_mem (mem_cons_self _ _)))))
   have hu2_bd:3≤ u2∧u2≤ gv:=hC_bd u2 hu2_Cp;have hv2_bd:3≤ v2∧v2≤ gv:=hC_bd v2 hv2_Cp

   have hrun_IIB2_swap : ∀ (c1a c1b c2' : ℕ) (LcM':Multiset ℕ),
       Cp=(c1a::ₘc1b::ₘ0)+(c2'::ₘ0)+LcM' →
       NoDivIn (Bp+Cp) c1a c1b→ NoDivIn (Bp+Cp) a0_cov c2' →
       c1a+a0_cov+2≤ x_min→ _p d p q s B C:=by
     intro c1a c1b c2' LcM' hCp' hnd1' hnd2' hsum_ca
     have hc1a_bd:3≤ c1a∧c1a≤ gv:=hC_bd c1a (by rw [hCp'];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inl (mem_cons_self _ _)))))
     have hc1b_bd:3≤ c1b∧c1b≤ gv:=hC_bd c1b (by rw [hCp'];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_self _ _))))))
     have hc2'_bd:3≤ c2'∧c2'≤ gv:=hC_bd c2' (by rw [hCp'];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_cons_self _ _)))))
     have hBp':Bp=0+(a0_cov::ₘ0)+LbM:=by rw [hBp_eq,hp1B_eq,hp2B0];simp only [zero_add,add_zero]
     have hct':LbM.card+LcM'.card+6=p+q:=by
       have hb:=congrArg Multiset.card (show B=gw::ₘ(0+(a0_cov::ₘ0)+LbM) by rw [hB_eq,hBp'])
       have hc:=congrArg Multiset.card (show C=gv::ₘ((c1a::ₘc1b::ₘ0)+(c2'::ₘ0)+LcM') by rw [hC_eq,hCp'])
       simp only [card_cons,card_add,card_zero] at hb hc ⊢;clear * - hb hc hBC_pq;omega
     have hBs':gw+(0:Multiset ℕ).sum+(a0_cov::ₘ0:Multiset ℕ).sum+LbM.sum=d:=by
       have:=congrArg Multiset.sum (show B=gw::ₘ(0+(a0_cov::ₘ0)+LbM) by rw [hB_eq,hBp'])
       rw [hB_sum,sum_cons,sum_add,sum_add] at this;clear * - this;omega
     have hCs':gv+(c1a::ₘc1b::ₘ0:Multiset ℕ).sum+(c2'::ₘ0:Multiset ℕ).sum+LcM'.sum=d:=by
       have:=congrArg Multiset.sum (show C=gv::ₘ((c1a::ₘc1b::ₘ0)+(c2'::ₘ0)+LcM') by rw [hC_eq,hCp'])
       rw [hC_sum,sum_cons,sum_add,sum_add] at this;clear * - this;omega
     have hL_hi':((c1a::ₘc1b::ₘ0:Multiset ℕ).sum+_f (LcM'.sort (· ≤ ·)) (p - 3 - min (p - 3) LbM.card) : ℤ) -
         ((0:Multiset ℕ).sum+_d (LbM.sort (· ≤ ·)) (min (p - 3) LbM.card) : ℤ)≤ (gw : ℤ) - 2:=by
       by_cases hLb_ge:p - 3≤ LbM.card
       · rw [Nat.min_eq_left hLb_ge,Nat.sub_self];simp only [_f,List.take_zero,List.sum_nil,sum_zero,sum_cons,add_zero]
         have hmx_ge:x_min≤ _d (LbM.sort (· ≤ ·)) (p - 3):=by
           rcases exists_mem_of_ne_zero (card_pos.mp (by clear * - hLb_ge hp4;omega:0 < LbM.card)) with ⟨x0,hx0⟩
           have h1:x0≤ _d (LbM.sort (· ≤ ·)) (p - 3):=le_trans (_bH hx0) (_bn _ (by clear * - hp4;omega))
           have hge:=hxm_min x0 (hT_eq.symm ▸ (hLbM_eq ▸ hx0));clear * - h1 hge;omega
         clear * - hmx_ge hsum_ca ha0_3 hc1b_bd hgv_lt;omega
       · have hLb_lt:LbM.card < p - 3:=by omega
         rw [Nat.min_eq_right (le_of_lt hLb_lt)];have havg:=_az hp4 hpq hBs' hCs' hct' hLb_lt;simp only [sum_zero,sum_cons,add_zero] at havg ⊢;clear * - havg hLb_sum hsum_ca hc1a_bd hc1b_bd hc2'_bd ha0_3 hgv_lt;omega
     have hU_lo' : -((gv : ℤ) - 2)≤ ((c1a::ₘc1b::ₘ0:Multiset ℕ).sum+_d (LcM'.sort (· ≤ ·)) (p - 3 - (p - 3 - min (p - 3) LcM'.card)) : ℤ) -
         ((0:Multiset ℕ).sum+_f (LbM.sort (· ≤ ·)) (p - 3 - min (p - 3) LcM'.card) : ℤ):=by
       by_cases hLc_ge:p - 3≤ LcM'.card
       · rw [Nat.min_eq_left hLc_ge,Nat.sub_self,Nat.sub_zero];simp only [_f,List.take_zero,List.sum_nil,sum_zero,sum_cons,add_zero];clear * - hc1a_bd hc1b_bd hgv4;omega
       · have hLc_lt:LcM'.card < p - 3:=by omega
         rw [Nat.min_eq_right (le_of_lt hLc_lt),show p - 3 - (p - 3 - LcM'.card)=LcM'.card by clear * - hLc_lt;omega]
         have havg:=_bQ hp4 hpq hBs' hCs' hct' hLc_lt;simp only [sum_zero,sum_cons,add_zero] at havg ⊢;clear * - havg hc1a_bd hc1b_bd hc2'_bd ha0_3 hgv_lt hgv4;omega
     refine sl_H4_H1__cb hgv4 hgv_lt hp4 hpq hB_eq hC_eq hBp' hCp' hB_sum hC_sum hpq_s hBC_pq hBp3
       hB_bd hC_bd (by simp) (by simp) (by simp) hnd1' (by simp) hnd2' hcov_weak
       (hB1_c1_of_xmin (a0_cov::ₘ0) (c2'::ₘ0) LbM LcM' c1a c1b a0_cov c2' hBp' hCp' (by simp) (by simp) hnd2'
         (Or.inl (by clear * - hsum_ca ha0_3;omega)))
       hL_hi' hU_lo' ?_
     intro k hk1 hk2 hgw_le hL_ge hU_le hLf hUf
     refine _bN hgv4 (le_of_lt hgv_lt) hgw_le hp4 hpq (Or.inl rfl) hB_eq hC_eq hBp' hCp'
       hB_sum hC_sum hpq_s hBC_pq hBp3 hB_bd hC_bd (by simp) (by simp) (by simp) hnd1' (by simp) hnd2'
       hk1 hk2 hL_ge hU_le hLf hUf ?_ ?_
     · left
       refine ⟨a0_cov,ha0_Bp,hcovB,fun h0 => by omega,fun _ _ h0 => by omega,
         fun hLb1 _ _ _ => by clear * - hLb1 hLb_c2;omega,?_,?_,fun h0 => by omega⟩
       · intro _ _ ⟨m,hLb_rep⟩
         have hm1:1≤ m:=by have:=congrArg Multiset.card hLb_rep;rw [card_cons,card_replicate] at this;clear * - this hLb_c2;omega
         have hd1:ec ∣ (gv - 1):=hec_div_T (gv - 1) (hLbM_eq ▸ (by rw [hLb_rep];exact mem_cons_self _ _))
         have hd2:ec ∣ gv:=hec_div_T gv (hLbM_eq ▸ (by rw [hLb_rep];exact mem_cons_of_mem (mem_replicate.mpr ⟨by omega,rfl⟩)))
         have hd_one:ec ∣ 1:=by have:=Nat.dvd_sub hd2 hd1;rwa [show gv - (gv - 1)=1 by clear * - hgv4;omega] at this
         have:=Nat.le_of_dvd Nat.one_pos hd_one;clear * - this hec_bd;omega
       · intro _ _ ⟨m,hLb_rep⟩
         have hm1:1≤ m:=by have:=congrArg Multiset.card hLb_rep;rw [card_cons,card_replicate] at this;clear * - this hLb_c2;omega
         have hd1:ec ∣ (gv+1):=hec_div_T (gv+1) (hLbM_eq ▸ (by rw [hLb_rep];exact mem_cons_self _ _))
         have hd2:ec ∣ gv:=hec_div_T gv (hLbM_eq ▸ (by rw [hLb_rep];exact mem_cons_of_mem (mem_replicate.mpr ⟨by omega,rfl⟩)))
         have hd_one:ec ∣ 1:=by have:=Nat.dvd_sub hd1 hd2;rwa [show gv+1 - gv=1 by omega] at this
         have:=Nat.le_of_dvd Nat.one_pos hd_one;clear * - this hec_bd;omega
     · right;refine ⟨hgv_lt,rfl,fun hgw1 hLb_all hLc_all hL_eq => ?_⟩;have hxm_eq_gv:x_min=gv:=hLb_all x_min (hLbM_eq.symm ▸ (hT_eq ▸ hxm_T))
       have ha0_lt_gv:a0_cov+1≤ gv:=by clear * - hsum_ac hxm_eq_gv hec_bd;omega
       exact sl_H4_H4__c3 hgv4 hp4 hpq (Or.inl rfl) (by rw [← hgw1];exact hB_eq) hC_eq hBp' hCp'
         hB_sum hC_sum hpq_s hBC_pq (by rw [← hgw1];exact hB_bd) hC_bd (by simp) ha0_lt_gv hnd2'
         hLb_all hLc_all hk1 hk2 hL_eq

   by_cases hc3a:NoDivIn (Bp+Cp) a0_cov u2∧NoDivIn (Bp+Cp) ec v2
   · exact hrun_IIB2_swap ec v2 u2 LcM (by rw [hCp_eq,hp1C_eq,hp2C_eq];simp only [← singleton_add];abel)
       hc3a.2 hc3a.1 (by clear * - hsum_ac;omega)
   · by_cases hc3b:NoDivIn (Bp+Cp) a0_cov v2∧NoDivIn (Bp+Cp) ec u2
     · exact hrun_IIB2_swap ec u2 v2 LcM (by rw [hCp_eq,hp1C_eq,hp2C_eq];simp only [← singleton_add];abel)
         hc3b.2 hc3b.1 (by clear * - hsum_ac;omega)
     · have hex_uv : ∃ uu vv,uu::ₘvv::ₘ0=u2::ₘv2::ₘ0∧a0_cov ∣ vv∧ec ∣ vv ∧ ¬ a0_cov ∣ uu ∧ ¬ ec ∣ uu:=by
         have h1_nb : ¬ (a0_cov ∣ u2∧a0_cov ∣ v2):=fun ⟨h1,h2⟩ => hnd_uv a0_cov (mem_add.mpr (Or.inl ha0_Bp)) ⟨h1,h2⟩;have h2_nb : ¬ (ec ∣ u2∧ec ∣ v2):=fun ⟨h1,h2⟩ => hnd_uv ec (mem_add.mpr (Or.inr hec_Cp)) ⟨h1,h2⟩
         by_cases h1u:a0_cov ∣ u2
         · have h1nv : ¬ a0_cov ∣ v2:=fun h => h1_nb ⟨h1u,h⟩
           have h2u:ec ∣ u2:=by by_contra h2nu;exact hc3b ⟨nodiv_of_min_elem ha0_min h1nv,nodiv_of_min_elem hec_min h2nu⟩
           exact ⟨v2,u2,cons_swap _ _ _,h1u,h2u,h1nv,fun h => h2_nb ⟨h2u,h⟩⟩
         · have h2v:ec ∣ v2:=by by_contra h2nv;exact hc3a ⟨nodiv_of_min_elem ha0_min h1u,nodiv_of_min_elem hec_min h2nv⟩
           have h2nu : ¬ ec ∣ u2:=fun h => h2_nb ⟨h,h2v⟩
           have h1v:a0_cov ∣ v2:=by by_contra h1nv;exact hc3b ⟨nodiv_of_min_elem ha0_min h1nv,nodiv_of_min_elem hec_min h2nu⟩
           exact ⟨u2,v2,rfl,h1v,h2v,h1u,h2nu⟩
       rcases hex_uv with ⟨uu,vv,huv_eq,ha0_vv,hec_vv,ha0_nuu,hec_nuu⟩
       have huu_Cp:uu ∈ Cp:=by
         rw [hCp_eq,hp2C_eq,← huv_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_cons_self _ _))))
       have hnd_uuvv:NoDivIn (Bp+Cp) uu vv:=fun g hg ⟨h1,h2⟩ => by
         have hm:uu ∈ u2::ₘv2::ₘ0:=by rw [← huv_eq];exact mem_cons_self _ _
         rcases mem_cons.mp hm with rfl | h'
         · have hv:=_aU huv_eq;subst hv;exact hnd_uv g hg ⟨h1,h2⟩
         · have hu:=mem_singleton.mp h';subst hu;have hv:=_aU (huv_eq.trans (cons_swap _ _ _));subst hv;exact hnd_uv g hg ⟨h2,h1⟩
       have hnot_xu : ¬ NoDivIn (Bp+Cp) x_min uu:=hcovB x_min (hT_eq ▸ hxm_T) uu huu_Cp
       have hex_g : ∃ g ∈ Bp+Cp,g ∣ x_min∧g ∣ uu:=by
         by_contra h;push Not at h;exact hnot_xu (fun g hg ⟨h1,h2⟩ => h g hg h1 h2)
       rcases hex_g with ⟨g,hg_M,hg_xm,hg_uu⟩;rcases _bw hM3 hg_M with ⟨g0,hg0_M,hg0_g,hg0_min⟩;have hg0_xm:g0 ∣ x_min:=dvd_trans hg0_g hg_xm;have hg0_uu:g0 ∣ uu:=dvd_trans hg0_g hg_uu;have hg0_3:3≤ g0:=hM3 g0 hg0_M;have hg0_ne_a0:g0≠ a0_cov:=fun h => ha0_nuu (h ▸ hg0_uu);have hg0_ne_ec:g0≠ ec:=fun h => hec_nuu (h ▸ hg0_uu);have hg0_nvv : ¬ g0 ∣ vv:=fun h => hnd_uuvv g0 hg0_M ⟨hg0_uu,h⟩;have hg0_ne_vv:g0≠ vv:=fun h => hg0_nvv (h ▸ dvd_refl _);have hnd_g0vv:NoDivIn (Bp+Cp) g0 vv:=nodiv_of_min_elem hg0_min hg0_nvv
       have hsum_g0a:g0+a0_cov+2≤ x_min:=div_pair_sum_add_two_le hg0_3 ha0_3 (by clear * - hxm_bd;omega)
         hg0_xm ha0_xm (fun h => hg0_ne_a0 (ha0_min g0 hg0_M h)) (fun h => ha0_nuu (dvd_trans h hg0_uu))
       by_cases hg0_eq_uu:g0=uu
       ·
         subst hg0_eq_uu
         exact hrun_IIB2_swap g0 vv ec LcM (by rw [hCp_eq,hp1C_eq,hp2C_eq,← huv_eq];simp only [← singleton_add];abel)
           hnd_uuvv hnd_ac hsum_g0a
       ·
         have hg0_notBp:g0 ∉ Bp:=fun h => by
           have h1:=hxm_min g0 (hT_eq.symm ▸ (mem_erase_of_ne hg0_ne_a0).mpr h);clear * - h1 hsum_g0a ha0_3;omega
         have hg0_Cp:g0 ∈ Cp:=(mem_add.mp hg0_M).resolve_left hg0_notBp
         have hg0_Lc:g0 ∈ LcM:=by
           rw [hCp_eq,hp1C_eq,hp2C_eq,← huv_eq] at hg0_Cp;rcases mem_add.mp hg0_Cp with h12 | hLc
           · rcases mem_add.mp h12 with h1 | h2
             · exact absurd (mem_singleton.mp h1) hg0_ne_ec
             · rcases mem_cons.mp h2 with rfl | h2';exact absurd rfl hg0_eq_uu;exact absurd (mem_singleton.mp h2') hg0_ne_vv
           · exact hLc
         have hnd_a0uu:NoDivIn (Bp+Cp) a0_cov uu:=nodiv_of_min_elem ha0_min ha0_nuu
         exact hrun_IIB2_swap g0 vv uu (ec::ₘLcM.erase g0)
           (by
             conv_lhs => rw [hCp_eq,hp1C_eq,hp2C_eq,← huv_eq,← cons_erase hg0_Lc]
             simp only [← singleton_add];abel)
           hnd_g0vv hnd_a0uu hsum_g0a

private lemma proof_H4_H4 :
   sub_H4_H4:=by
 intro d p q s w v x_min e1 e2 u2 v2 a0_cov B C p1B p1C p2B p2C Br1 LbM LcM
   hgv4 hgv_lt hp4 hpq hpq_s hB_sum hC_sum _hB_gcd hB4 hC4 hBC_pq hB3 hC3 hwB hwmax hvC hvmax
   ha0_Bp hcovB hxm_T hxm_min hBp1 hBr1 hCp1_cr1 hp1_eq hp2_eq hp1B_1
   hnd_e hnd_uv he1_le he2_le he1_xm he2_xm hsum_e he1_min he2_min
 set gw:=w;set gv:=v;set Bp:=B.erase gw;set Cp:=C.erase gv;set T_cov:=Bp.erase a0_cov;have hT_eq:T_cov=Bp.erase a0_cov:=rfl;have hB_eq:B=gw::ₘBp:=(cons_erase hwB).symm;have hC_eq:C=gv::ₘCp:=(cons_erase hvC).symm
 have hBp3:3≤ Bp.card:=by
   have:=congrArg Multiset.card hB_eq;rw [card_cons] at this;clear * - this hB4;omega
 have hT2:2≤ T_cov.card:=by
   dsimp [T_cov];rw [card_erase_of_mem ha0_Bp,Nat.pred_eq_sub_one];clear * - hBp3;omega
 have hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ gw:=fun x hx => ⟨hB3 x (mem_of_mem_erase hx),hwmax x (mem_of_mem_erase hx)⟩;have hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ gv:=fun y hy => ⟨hC3 y (mem_of_mem_erase hy),hvmax y (mem_of_mem_erase hy)⟩
 have hM3 : ∀ x ∈ Bp+Cp,3≤ x:=fun x hx => by rcases mem_add.mp hx with h | h;exact (hB_bd x h).1;exact (hC_bd x h).1
 have hxm_bd:3≤ x_min∧x_min≤ gw:=hB_bd x_min (mem_of_mem_erase hxm_T)
 have hBp_eq:Bp=p1B+p2B+LbM:=by rw [hBp1,hBr1,add_assoc]
 have hCp_eq:Cp=p1C+p2C+LcM:=by rw [hCp1_cr1,add_assoc]
 have hp1_card:p1B.card+p1C.card=2:=by rw [← card_add,hp1_eq];simp
 have hp2_card:p2B.card+p2C.card=2:=by rw [← card_add,hp2_eq];simp
 have he1_3:3≤ e1:=hM3 e1 (by
   have hm:e1 ∈ p1B+p1C:=by rw [hp1_eq];exact mem_cons_self _ _
   rcases mem_add.mp hm with h | h
   · exact mem_add.mpr (Or.inl (by rw [hBp1];exact mem_add.mpr (Or.inl h)))
   · exact mem_add.mpr (Or.inr (by rw [hCp1_cr1];exact mem_add.mpr (Or.inl h))))
 have he2_3:3≤ e2:=hM3 e2 (by
   have hm:e2 ∈ p1B+p1C:=by rw [hp1_eq];exact mem_cons_of_mem (mem_cons_self _ _)
   rcases mem_add.mp hm with h | h
   · exact mem_add.mpr (Or.inl (by rw [hBp1];exact mem_add.mpr (Or.inl h)))
   · exact mem_add.mpr (Or.inr (by rw [hCp1_cr1];exact mem_add.mpr (Or.inl h))))
 have he1_notT:e1 ∉ T_cov:=fun h => by have:=hxm_min e1 h;clear * - this hsum_e he2_3;omega
 have he2_notT:e2 ∉ T_cov:=fun h => by have:=hxm_min e2 h;clear * - this hsum_e he1_3;omega
 have hcov_weak:(∃ a0 ∈ Bp,∀ x ∈ Bp.erase a0,∀ y ∈ Cp,¬ NoDivIn (Bp+Cp) x y) ∨
     (∃ c0 ∈ Cp,∀ x ∈ Bp,∀ y ∈ Cp.erase c0,¬ NoDivIn (Bp+Cp) x y):=Or.inl ⟨a0_cov,ha0_Bp,hcovB⟩
 have hB1_c1_of_xmin : ∀ (p2B' p2C' LbM' LcM' : Multiset ℕ) (a1' b1' a2' b2' : ℕ),
     Bp=0+p2B'+LbM'→ Cp=(a1'::ₘb1'::ₘ0)+p2C'+LcM' →
     p2B'.card+p2C'.card=2→ a2'::ₘb2'::ₘ0≤ p2B'+p2C'→ (∀ g ∈ Bp+Cp, ¬ (g ∣ a2' ∧ g ∣ b2')) →
     (a1'+5≤ x_min∨b1'+5≤ x_min) →
     ∀ B1f B2f C1f C2f : Multiset ℕ,
       LbM'=B1f+B2f→ LcM'=C1f+C2f→ (0+B1f).card=1 →
       (∀ y ∈ (a1'::ₘb1'::ₘ0)+C1f,gv - 1≤ y)→ ((a1'::ₘb1'::ₘ0)+C1f).sum=(0+B1f).sum→ C2f≠ 0:=by
   intro p2B' p2C' LbM' LcM' a1' b1' a2' b2' hBp' hCp' hp2c' hp2le' hnd2' hxm_ge B1f B2f C1f C2f hLb_sp hLc_sp hB1c hC1_ge hbal hC2f0
   have hB1_c1:B1f.card=1:=by simpa using hB1c
   rcases card_eq_one.mp hB1_c1 with ⟨b0,hb0⟩;have ha1_ge:gv - 1≤ a1':=hC1_ge a1' (mem_add.mpr (Or.inl (mem_cons_self _ _)));have hb1_ge:gv - 1≤ b1':=hC1_ge b1' (mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_self _ _))))
   have hxmin_ge:gv+4≤ x_min:=by rcases hxm_ge with h | h <;> (clear * - h ha1_ge hb1_ge hgv4;omega)
   have hb0_ge:2 * (gv - 1)≤ b0:=by
     have h1:a1'+b1'≤ ((a1'::ₘb1'::ₘ0)+C1f).sum:=by rw [sum_add,sum_cons,sum_cons,sum_zero,add_zero];omega
     rw [hbal,zero_add,hb0,sum_singleton] at h1;clear * - h1 ha1_ge hb1_ge;omega
   have hb0_le_gw:b0≤ gw:=(hB_bd b0 (by rw [hBp',zero_add,hLb_sp,hb0];exact mem_add.mpr (Or.inr (mem_add.mpr (Or.inl (mem_singleton_self b0)))))).2
   have hB2_eq:p2B'+B2f=Bp.erase b0:=by
     have h1:Bp=b0::ₘ(p2B'+B2f):=by rw [hBp',zero_add,hLb_sp,hb0];simp only [← singleton_add];abel
     rw [h1,erase_cons_head]
   have hB2_c2:2≤ (p2B'+B2f).card:=by
     rw [hB2_eq,card_erase_of_mem (by rw [hBp',zero_add,hLb_sp,hb0];exact mem_add.mpr (Or.inr (mem_add.mpr (Or.inl (mem_singleton_self b0))))),Nat.pred_eq_sub_one];clear * - hBp3;omega
   have hB2_sum:x_min+3≤ (p2B'+B2f).sum:=by

     have hex_T : ∃ x ∈ p2B'+B2f,x_min≤ x:=by
       rcases exists_mem_of_ne_zero (card_pos.mp (by omega:0 < (p2B'+B2f).card)) with ⟨x1,hx1⟩
       have hne_er:(p2B'+B2f).erase x1≠ 0:=by
         intro h0;have:=congrArg Multiset.card (cons_erase hx1).symm;rw [h0,card_cons,card_zero] at this;clear * - this hB2_c2;omega
       rcases exists_mem_of_ne_zero hne_er with ⟨x2,hx2⟩
       by_cases h1:x1=a0_cov
       · have hsub:(p2B'+B2f).erase x1≤ Bp.erase a0_cov:=h1 ▸ Multiset.erase_le_erase x1 (by rw [hB2_eq];exact erase_le _ _)
         exact ⟨x2,mem_of_mem_erase hx2,hxm_min x2 (mem_of_le hsub hx2)⟩
       · exact ⟨x1,hx1,hxm_min x1 ((mem_erase_of_ne h1).mpr (by rw [hB2_eq] at hx1;exact mem_of_mem_erase hx1))⟩
     rcases hex_T with ⟨x1,hx1,hx1_ge⟩
     have hne_er:(p2B'+B2f).erase x1≠ 0:=by
       intro h0;have:=congrArg Multiset.card (cons_erase hx1).symm;rw [h0,card_cons,card_zero] at this;clear * - this hB2_c2;omega
     rcases exists_mem_of_ne_zero hne_er with ⟨x2,hx2⟩
     have hx2_3:3≤ x2:=(hB_bd x2 (by rw [hB2_eq] at hx2;exact mem_of_mem_erase (mem_of_mem_erase hx2))).1
     have hadd:=congrArg Multiset.sum (cons_erase hx1).symm;rw [sum_cons] at hadd;have h2le:=single_le_sum (fun _ _ => Nat.zero_le _) x2 hx2;clear * - hadd hx1_ge hx2_3 h2le;omega
   have hp2C'_sum:p2C'.sum≤ 2 * gv - 1:=by
     by_cases h2:p2C'.card=2
     · have hp2B'0:p2B'=0:=card_eq_zero.mp (by clear * - h2 hp2c';omega)
       rw [hp2B'0,zero_add] at hp2le'
       have hp2C'_eq:p2C'=a2'::ₘb2'::ₘ0:=(Multiset.eq_of_le_of_card_le hp2le' (by rw [h2];simp)).symm
       have ha2_le:a2'≤ gv:=(hC_bd a2' (by rw [hCp',hp2C'_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_cons_self _ _)))))).2
       have hb2_le:b2'≤ gv:=(hC_bd b2' (by rw [hCp',hp2C'_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_cons_of_mem (mem_cons_self _ _))))))).2
       have hab_ne:a2'≠ b2':=fun h => hnd2' a2' (mem_add.mpr (Or.inr (by rw [hCp',hp2C'_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_cons_self _ _))))))) ⟨dvd_refl _,h ▸ dvd_refl _⟩
       rw [hp2C'_eq];simp only [sum_cons,sum_zero,add_zero];clear * - ha2_le hb2_le hab_ne;omega
     · have hle1:p2C'.card≤ 1:=by clear * - h2 hp2c';omega
       rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
       · rw [card_eq_zero.mp h0,sum_zero];exact Nat.zero_le _
       · rcases card_eq_one.mp h1 with ⟨c2,hc2⟩;rw [hc2,sum_singleton]
         have:=(hC_bd c2 (by rw [hCp',hc2];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_singleton_self c2)))))).2
         clear * - this hgv4;omega
   have hbal2:(p2B'+B2f).sum+gw=(p2C'+C2f).sum+gv:=by
     have hb:=congrArg Multiset.sum (show B=gw::ₘ((0+B1f)+(p2B'+B2f)) by rw [hB_eq,hBp',hLb_sp];abel)
     have hc:=congrArg Multiset.sum (show C=gv::ₘ(((a1'::ₘb1'::ₘ0)+C1f)+(p2C'+C2f)) by rw [hC_eq,hCp',hLc_sp];abel)
     rw [hB_sum,sum_cons,sum_add] at hb;rw [hC_sum,sum_cons,sum_add] at hc;clear * - hb hc hbal;omega
   rw [hC2f0,add_zero] at hbal2;clear * - hbal2 hB2_sum hp2C'_sum hxmin_ge hb0_ge hb0_le_gw hgv4;omega

 change _p d p q s B C
 exact sl_H4_H4__cj hgv4 hgv_lt hp4 hpq hB_eq hC_eq hB_sum hC_sum hpq_s hBC_pq hBp3 hB_bd hC_bd hM3
   ha0_Bp hcovB hT_eq hT2 hxm_T hxm_min hxm_bd he1_notT he2_notT ⟨he1_le,he2_le⟩ hsum_e
   he1_min he2_min he1_xm he2_xm hnd_e hnd_uv hBp1 hCp1_cr1 hBr1 hBp_eq hCp_eq
   hp1_eq hp2_eq hp1_card hp2_card hp1B_1 hcov_weak hB1_c1_of_xmin

private lemma sub_main_H4 :
    sub_H4_H1 → sub_H4_H2 → sub_H4_H3 → sub_H4_H4 → root_H4 := by
  intro h1 h2 h3 h4 d p q s w v a b c d_el h1_el h2_el a0 B C hv4 hlt hp4 hpq hpq_s
    hB_sum hC_sum hB_gcd hB4 hC4 hBC_pq hB3 hC3 hwB hwmax hvC hvmax
    h2nd hnd_ab hnd_cd hnd_h ha0_Bp hcovB hh_le
  set Bp := B.erase w; set Cp := C.erase v; set T := Bp.erase a0
  have hBp3 : 3 ≤ Bp.card := by
    have := Multiset.card_erase_add_one hwB; dsimp [Bp]; clear * - this hB4; omega
  have hT2 : 2 ≤ T.card := by
    dsimp [T]; rw [Multiset.card_erase_of_mem ha0_Bp, Nat.pred_eq_sub_one]; clear * - hBp3; omega
  set L := T.sort (· ≤ ·)
  have hpos : 0 < L.length := by rw [Multiset.length_sort]; clear * - hT2; omega
  set x_min := L[0]'hpos
  have hxm_T : x_min ∈ T := by rw [← Multiset.sort_eq T (· ≤ ·)]; exact Multiset.mem_coe.mpr (List.getElem_mem hpos)
  have hxm_min : ∀ x ∈ T, x_min ≤ x := fun x hx => by
    rcases List.mem_iff_getElem.mp ((Multiset.mem_sort (· ≤ ·)).mpr hx) with ⟨i, hi, rfl⟩
    exact list_getElem_mono_of_pairwise (Multiset.pairwise_sort T (· ≤ ·)) (Nat.zero_le i) hi
  have hxm_Bp : x_min ∈ Bp := Multiset.mem_of_mem_erase hxm_T
  have hM3 : ∀ x ∈ Bp + Cp, 3 ≤ x := fun x hx => by
    rcases Multiset.mem_add.mp hx with h | h
    · exact hB3 x (Multiset.mem_of_mem_erase h)
    · exact hC3 x (Multiset.mem_of_mem_erase h)
  have hC_bd : ∀ y ∈ Cp, 3 ≤ y ∧ y ≤ v := fun y hy =>
    ⟨hC3 y (Multiset.mem_of_mem_erase hy), hvmax y (Multiset.mem_of_mem_erase hy)⟩
  have hh1_le_gv : h1_el ≤ v := (hC_bd h1_el (Multiset.mem_of_le hh_le (Multiset.mem_cons_self _ _))).2
  have hh2_le_gv : h2_el ≤ v := (hC_bd h2_el (Multiset.mem_of_le hh_le (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))).2
  have hsh1 : ¬ NoDivIn (Bp + Cp) h1_el x_min := fun hnd =>
    hcovB x_min hxm_T h1_el (Multiset.mem_of_le hh_le (Multiset.mem_cons_self _ _)) (fun g hg ⟨h1', h2'⟩ => hnd g hg ⟨h2', h1'⟩)
  have hsh2 : ¬ NoDivIn (Bp + Cp) h2_el x_min := fun hnd =>
    hcovB x_min hxm_T h2_el (Multiset.mem_of_le hh_le (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))) (fun g hg ⟨h1', h2'⟩ => hnd g hg ⟨h2', h1'⟩)
  rcases nc_extract_min_pair_and_second hM3 h2nd hnd_ab hnd_cd (Multiset.mem_add.mpr (Or.inl hxm_Bp))
    hnd_h hsh1 hsh2 with ⟨e1, e2, u2, v2, h4_le, hnd_e, hnd_uv, he12_ne, he1_xm, he2_xm, hsum_e, he1_min, he2_min, hdom⟩
  have he1_3 : 3 ≤ e1 := hM3 e1 (Multiset.mem_of_le h4_le (Multiset.mem_cons_self _ _))
  have he2_3 : 3 ≤ e2 := hM3 e2 (Multiset.mem_of_le h4_le (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
  have he1_lt_xm : e1 < x_min := by clear * - hsum_e he2_3; omega
  have he2_lt_xm : e2 < x_min := by clear * - hsum_e he1_3; omega
  have he1_notT : e1 ∉ T := fun h => by have := hxm_min e1 h; clear * - this he1_lt_xm; omega
  have he2_notT : e2 ∉ T := fun h => by have := hxm_min e2 h; clear * - this he2_lt_xm; omega
  have he12_le_gv : e1 ≤ v ∧ e2 ≤ v := by
    rcases hdom with ⟨h1d, h2d⟩ | ⟨h1u, he2_v2, hu2_min⟩
    · have hh1_pos : 0 < h1_el := by have := (hC_bd h1_el (Multiset.mem_of_le hh_le (Multiset.mem_cons_self _ _))).1; omega
      have hh2_pos : 0 < h2_el := by have := (hC_bd h2_el (Multiset.mem_of_le hh_le (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))).1; omega
      exact ⟨le_trans (Nat.le_of_dvd hh1_pos h1d) hh1_le_gv, le_trans (Nat.le_of_dvd hh2_pos h2d) hh2_le_gv⟩
    · have he1_le : e1 ≤ v := by
        rcases h1u with ⟨hd, _⟩ | ⟨hd, _⟩
        · exact le_trans (Nat.le_of_dvd (by have := (hC_bd h1_el (Multiset.mem_of_le hh_le (Multiset.mem_cons_self _ _))).1; omega) hd) hh1_le_gv
        · exact le_trans (Nat.le_of_dvd (by have := (hC_bd h2_el (Multiset.mem_of_le hh_le (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))).1; omega) hd) hh2_le_gv
      have hu2_le : u2 ≤ v := by
        rcases h1u with ⟨_, hd⟩ | ⟨_, hd⟩
        · exact le_trans (Nat.le_of_dvd (by have := (hC_bd h2_el (Multiset.mem_of_le hh_le (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))).1; omega) hd) hh2_le_gv
        · exact le_trans (Nat.le_of_dvd (by have := (hC_bd h1_el (Multiset.mem_of_le hh_le (Multiset.mem_cons_self _ _))).1; omega) hd) hh1_le_gv
      refine ⟨he1_le, ?_⟩
      by_contra hgt
      have he2_gt : v < e2 := by omega
      have he2_notCp : e2 ∉ Cp := fun h => by have := (hC_bd e2 h).2; clear * - this he2_gt; omega
      have hv2_ge : e2 ≤ v2 := Nat.le_of_dvd (by have := hM3 v2 (Multiset.mem_of_le h4_le (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))))); omega) he2_v2
      have hv2_notCp : v2 ∉ Cp := fun h => by have := (hC_bd v2 h).2; clear * - this he2_gt hv2_ge; omega
      have he2_Bp : e2 ∈ Bp := (Multiset.mem_add.mp (Multiset.mem_of_le h4_le (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))).resolve_right he2_notCp
      have he2_eq_a0 : e2 = a0 := by by_contra hne; exact he2_notT ((Multiset.mem_erase_of_ne hne).mpr he2_Bp)
      have hev_le_Bp : e2 ::ₘ v2 ::ₘ 0 ≤ Bp := by
        have hsub : e2 ::ₘ v2 ::ₘ 0 ≤ Bp + Cp := by
          have h4' : (e2 ::ₘ v2 ::ₘ 0) + (e1 ::ₘ u2 ::ₘ 0) ≤ Bp + Cp := by
            rwa [show (e2 ::ₘ v2 ::ₘ 0) + (e1 ::ₘ u2 ::ₘ 0) = e1 ::ₘ e2 ::ₘ u2 ::ₘ v2 ::ₘ 0 by simp only [← Multiset.singleton_add]; abel]
          exact le_trans (Multiset.le_add_right _ _) h4'
        rw [Multiset.le_iff_count]; intro z
        have hcz := Multiset.count_le_of_le z hsub
        by_cases hz : z ∈ e2 ::ₘ v2 ::ₘ 0
        · have hnot : z ∉ Cp := by rcases Multiset.mem_cons.mp hz with rfl | h'; exact he2_notCp; rw [Multiset.mem_singleton.mp h']; exact hv2_notCp
          rwa [Multiset.count_add, Multiset.count_eq_zero.mpr hnot, add_zero] at hcz
        · rw [Multiset.count_eq_zero.mpr hz]; exact Nat.zero_le _
      have hv2_er : v2 ∈ Bp.erase a0 := by
        have h1' := Multiset.erase_le_erase e2 hev_le_Bp
        rw [Multiset.erase_cons_head, he2_eq_a0] at h1'
        exact Multiset.mem_of_le h1' (Multiset.mem_singleton_self v2)
      have hu2_notBp : u2 ∉ Bp := fun h => by
        by_cases h1' : u2 = a0
        · clear * - h1' he2_eq_a0 hu2_le he2_gt; omega
        · have := hxm_min u2 ((Multiset.mem_erase_of_ne h1').mpr h)
          clear * - this hu2_le he2_gt he2_lt_xm; omega
      have hu2_Cp : u2 ∈ Cp := (Multiset.mem_add.mp (Multiset.mem_of_le h4_le (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))))).resolve_left hu2_notBp
      have hu2_dvd_v2 : u2 ∣ v2 := by
        by_contra hnd; exact hcovB v2 hv2_er u2 hu2_Cp (fun g hg ⟨h1', h2'⟩ => nodiv_of_min_elem hu2_min hnd g hg ⟨h2', h1'⟩)
      exact hnd_uv u2 (Multiset.mem_add.mpr (Or.inr hu2_Cp)) ⟨dvd_refl _, hu2_dvd_v2⟩
  have he_le : e1 ::ₘ e2 ::ₘ 0 ≤ Bp + Cp := le_trans (Multiset.cons_le_cons e1 (Multiset.cons_le_cons e2 (Multiset.zero_le _))) h4_le
  rcases multiset_split_pair_of_le_add he_le with ⟨p1B, p1C, Br1, Cr1, hBp1, hCp1, hp1_eq⟩
  have huv_le : u2 ::ₘ v2 ::ₘ 0 ≤ Br1 + Cr1 := by
    have h1' : (p1B + p1C) + (u2 ::ₘ v2 ::ₘ 0) ≤ (p1B + p1C) + (Br1 + Cr1) := by
      rw [show (p1B + p1C) + (Br1 + Cr1) = (p1B + Br1) + (p1C + Cr1) by abel, ← hBp1, ← hCp1, hp1_eq]
      simpa only [Multiset.cons_add, zero_add] using h4_le
    exact (add_le_add_iff_left (p1B + p1C)).mp h1'
  rcases multiset_split_pair_of_le_add huv_le with ⟨p2B, p2C, LbM, LcM, hBr1, hCr1, hp2_eq⟩
  have hBp_eq : Bp = p1B + p2B + LbM := by rw [hBp1, hBr1, add_assoc]
  have hCp_eq : Cp = p1C + p2C + LcM := by rw [hCp1, hCr1, add_assoc]
  have hp1_card : p1B.card + p1C.card = 2 := by rw [← Multiset.card_add, hp1_eq]; simp
  have hp1B_le1 : p1B.card ≤ 1 := by
    by_contra hgt; have h2' : p1B.card = 2 := by clear * - hgt hp1_card; omega
    have hp1C0 : p1C = 0 := Multiset.card_eq_zero.mp (by clear * - h2' hp1_card; omega)
    rw [hp1C0, add_zero] at hp1_eq
    have hle_Bp : e1 ::ₘ e2 ::ₘ 0 ≤ Bp := by rw [hBp1, hp1_eq]; exact Multiset.le_add_right _ _
    by_cases h1' : e1 = a0
    · have hne : e2 ≠ a0 := by rwa [← h1', ne_comm]
      exact he2_notT ((Multiset.mem_erase_of_ne hne).mpr (Multiset.mem_of_le hle_Bp (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))))
    · exact he1_notT ((Multiset.mem_erase_of_ne h1').mpr (Multiset.mem_of_le hle_Bp (Multiset.mem_cons_self _ _)))
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp1B_le1 with hp1B_0 | hp1B_1
  · have hp1B0 : p1B = 0 := Multiset.card_eq_zero.mp hp1B_0
    have hp1C_eq : p1C = e1 ::ₘ e2 ::ₘ 0 := by rw [hp1B0, zero_add] at hp1_eq; exact hp1_eq
    by_cases hLok : ((e1 + e2 + ((LcM.sort (· ≤ ·)).take (p - 3 - min (p - 3) LbM.card)).sum : ℕ) : ℤ) -
        (((LbM.sort (· ≤ ·)).drop ((LbM.sort (· ≤ ·)).length - min (p - 3) LbM.card)).sum : ℤ) ≤ (w : ℤ) - 2
    · exact h1 d p q s w v x_min e1 e2 u2 v2 a0 B C p2B p2C LbM LcM
        hv4 hlt hp4 hpq hpq_s hB_sum hC_sum hB_gcd hB4 hC4 hBC_pq hB3 hC3 hwB hwmax hvC hvmax
        ha0_Bp hcovB hxm_T hxm_min (by rw [← hp1B0]; exact hBp_eq) (by rw [← hp1C_eq]; exact hCp_eq)
        hp2_eq hnd_e hnd_uv he1_xm he2_xm hsum_e hLok
    · by_cases hB5 : 5 ≤ B.card
      · exact h2 d p q s w v x_min e1 e2 u2 v2 a0 B C p2B p2C LbM LcM
          hv4 hlt hp4 hpq hpq_s hB_sum hC_sum hB_gcd hB5 hC4 hBC_pq hB3 hC3 hwB hwmax hvC hvmax
          ha0_Bp hcovB hxm_T hxm_min (by rw [← hp1B0]; exact hBp_eq) (by rw [← hp1C_eq]; exact hCp_eq)
          hp2_eq hnd_e hnd_uv he1_xm he2_xm hsum_e he1_min he2_min hLok
      · have hB_eq4 : B.card = 4 := by clear * - hB4 hB5; omega
        exact h3 d p q s w v x_min e1 e2 u2 v2 a0 B C p2B p2C LbM LcM
          hv4 hlt hp4 hpq hpq_s hB_sum hC_sum hB_gcd hB_eq4 hC4 hBC_pq hB3 hC3 hwB hwmax hvC hvmax
          ha0_Bp hcovB hxm_T hxm_min (by rw [← hp1B0]; exact hBp_eq) (by rw [← hp1C_eq]; exact hCp_eq)
          hp2_eq hnd_e hnd_uv he1_xm he2_xm hsum_e he1_min he2_min hLok
  · exact h4 d p q s w v x_min e1 e2 u2 v2 a0 B C p1B p1C p2B p2C Br1 LbM LcM
      hv4 hlt hp4 hpq hpq_s hB_sum hC_sum hB_gcd hB4 hC4 hBC_pq hB3 hC3 hwB hwmax hvC hvmax
      ha0_Bp hcovB hxm_T hxm_min hBp1 hBr1 (show Cp = p1C + (p2C + LcM) by rw [hCp1, hCr1]) hp1_eq hp2_eq hp1B_1
      hnd_e hnd_uv he12_le_gv.1 he12_le_gv.2 he1_xm he2_xm hsum_e he1_min he2_min

private lemma proof_H4 : root_H4 := sub_main_H4 proof_H4_H1 proof_H4_H2 proof_H4_H3 proof_H4_H4

private lemma ch_H1__b1 {M:Multiset ℕ} {a b c d h1 h2 y_min : ℕ}
   (hM3 : ∀ x ∈ M,3≤ x)
   (h2nd:a::ₘb::ₘc::ₘd::ₘ0≤ M) (hnd_ab:NoDivIn M a b) (hnd_cd:NoDivIn M c d)
   (hy_mem:y_min ∈ M)
   (hnd_h:NoDivIn M h1 h2)
   (hsh1 : ¬ NoDivIn M h1 y_min) (hsh2 : ¬ NoDivIn M h2 y_min) :
   ∃ e1 e2 u2 v2 : ℕ,
     e1::ₘe2::ₘu2::ₘv2::ₘ0≤ M ∧
     NoDivIn M e1 e2∧NoDivIn M u2 v2 ∧
     e1≠ e2∧e1 ∣ y_min∧e2 ∣ y_min∧e1+e2+2≤ y_min ∧
     (∀ t ∈ M,t ∣ e1→ t=e1)∧(∀ t ∈ M,t ∣ e2→ t=e2) ∧
     ((e1 ∣ h1∧e2 ∣ h2) ∨
       ((e1 ∣ h1∧u2 ∣ h2∨e1 ∣ h2∧u2 ∣ h1)∧e2 ∣ v2∧(∀ t ∈ M,t ∣ u2→ t=u2))):=by
 have hy3:3≤ y_min:=hM3 y_min hy_mem
 have hex1 : ∃ g1 ∈ M,g1 ∣ h1∧g1 ∣ y_min:=by
   by_contra h;push Not at h;exact hsh1 (fun g hg ⟨h1g,h2g⟩ => h g hg h1g h2g)
 have hex2 : ∃ g2 ∈ M,g2 ∣ h2∧g2 ∣ y_min:=by
   by_contra h;push Not at h;exact hsh2 (fun g hg ⟨h1g,h2g⟩ => h g hg h1g h2g)
 rcases hex1 with ⟨g1,hg1_M,hg1_h1,hg1_y⟩;rcases hex2 with ⟨g2,hg2_M,hg2_h2,hg2_y⟩;rcases _bw hM3 hg1_M with ⟨d1,hd1_M,hd1_g1,hd1_min⟩;rcases _bw hM3 hg2_M with ⟨d2,hd2_M,hd2_g2,hd2_min⟩;have hd1_h1:d1 ∣ h1:=dvd_trans hd1_g1 hg1_h1;have hd1_y:d1 ∣ y_min:=dvd_trans hd1_g1 hg1_y;have hd2_h2:d2 ∣ h2:=dvd_trans hd2_g2 hg2_h2;have hd2_y:d2 ∣ y_min:=dvd_trans hd2_g2 hg2_y;have hd1_3:3≤ d1:=hM3 d1 hd1_M;have hd2_3:3≤ d2:=hM3 d2 hd2_M;have hnd_12 : ¬ d1 ∣ d2:=fun hd => hnd_h d1 hd1_M ⟨hd1_h1,dvd_trans hd hd2_h2⟩;have hnd_21 : ¬ d2 ∣ d1:=fun hd => hnd_h d2 hd2_M ⟨dvd_trans hd hd1_h1,hd2_h2⟩;have hd12_ne:d1≠ d2:=fun h => hnd_12 (h ▸ dvd_refl d1)
 have hsum12:d1+d2+2≤ y_min:=div_pair_sum_add_two_le hd1_3 hd2_3 (by clear * - hy3;omega) hd1_y hd2_y hnd_12 hnd_21
 have hnd_d12:NoDivIn M d1 d2:=nodiv_of_min_elem hd1_min hnd_12;have hd2_er1:d2 ∈ M.erase d1:=(mem_erase_of_ne (Ne.symm hd12_ne)).mpr hd2_M;set M':=(M.erase d1).erase d2
 have hM_eq:M=d1::ₘd2::ₘM':=by rw [cons_erase hd2_er1,cons_erase hd1_M]
 by_cases hM'_nd : ∃ u2 v2 : ℕ,u2::ₘv2::ₘ0≤ M'∧NoDivIn M u2 v2
 · rcases hM'_nd with ⟨u2,v2,huv_le,hnd_uv⟩;refine ⟨d1,d2,u2,v2,?_,hnd_d12,hnd_uv,hd12_ne,hd1_y,hd2_y,hsum12,hd1_min,hd2_min,Or.inl ⟨hd1_h1,hd2_h2⟩⟩;rw [hM_eq];exact cons_le_cons d1 (cons_le_cons d2 huv_le)
 · push Not at hM'_nd

   have h4_not_in_all_dvd : ∀ (q0 x0 : ℕ),q0 ∈ M→ (∀ z ∈ M.erase x0,q0 ∣ z)→ False:=by
     intro q0 x0 hq0 hall;have hcount_le:(a::ₘb::ₘc::ₘd::ₘ0).count x0≤ M.count x0:=count_le_of_le x0 h2nd

     have hsub:(a::ₘb::ₘ0≤ M.erase x0)∨(c::ₘd::ₘ0≤ M.erase x0):=by
       by_cases hx_ab:x0 ∈ a::ₘb::ₘ0
       · right;rw [le_iff_count];intro z;have hle:=count_le_of_le z h2nd
         by_cases hzx:z=x0
         · subst hzx;rw [Multiset.count_erase_self];have h1:1≤ (a::ₘb::ₘ0).count z:=count_pos.mpr hx_ab
           have h2:(a::ₘb::ₘc::ₘd::ₘ0).count z=(a::ₘb::ₘ0).count z+(c::ₘd::ₘ0).count z:=by
             rw [show a::ₘb::ₘc::ₘd::ₘ0=(a::ₘb::ₘ0)+(c::ₘd::ₘ0) by simp only [← singleton_add];abel,count_add]
           clear * - hle h1 h2;omega
         · rw [Multiset.count_erase_of_ne hzx]
           have h2:(a::ₘb::ₘc::ₘd::ₘ0).count z=(a::ₘb::ₘ0).count z+(c::ₘd::ₘ0).count z:=by
             rw [show a::ₘb::ₘc::ₘd::ₘ0=(a::ₘb::ₘ0)+(c::ₘd::ₘ0) by simp only [← singleton_add];abel,count_add]
           clear * - hle h2;omega
       · left;rw [le_iff_count];intro z;have hle:=count_le_of_le z h2nd
         by_cases hzx:z=x0
         · subst hzx;rw [count_eq_zero.mpr hx_ab];exact Nat.zero_le _
         · rw [Multiset.count_erase_of_ne hzx]
           have h2:(a::ₘb::ₘc::ₘd::ₘ0).count z=(a::ₘb::ₘ0).count z+(c::ₘd::ₘ0).count z:=by
             rw [show a::ₘb::ₘc::ₘd::ₘ0=(a::ₘb::ₘ0)+(c::ₘd::ₘ0) by simp only [← singleton_add];abel,count_add]
           clear * - hle h2;omega
     rcases hsub with hab | hcd
     · exact hnd_ab q0 hq0 ⟨hall a (mem_of_le hab (mem_cons_self _ _)),
         hall b (mem_of_le hab (mem_cons_of_mem (mem_cons_self _ _)))⟩
     · exact hnd_cd q0 hq0 ⟨hall c (mem_of_le hcd (mem_cons_self _ _)),
         hall d (mem_of_le hcd (mem_cons_of_mem (mem_cons_self _ _)))⟩
   have hex_S1 : ∃ u ∈ M',¬ d1 ∣ u:=by
     by_contra h;push Not at h
     refine h4_not_in_all_dvd d1 d2 hd1_M (fun z hz => ?_)
     have hM_er2:M.erase d2=d1::ₘM':=by rw [hM_eq,cons_swap,erase_cons_head]
     rw [hM_er2] at hz;rcases mem_cons.mp hz with rfl | hz;exact dvd_refl _;exact h z hz
   have hex_S2 : ∃ v ∈ M',¬ d2 ∣ v:=by
     by_contra h;push Not at h
     refine h4_not_in_all_dvd d2 d1 hd2_M (fun z hz => ?_)
     have hM_er1:M.erase d1=d2::ₘM':=by rw [hM_eq,erase_cons_head]
     rw [hM_er1] at hz;rcases mem_cons.mp hz with rfl | hz;exact dvd_refl _;exact h z hz

   have hex_uv : ∃ u v : ℕ,u::ₘv::ₘ0≤ M' ∧ ¬ d1 ∣ u ∧ ¬ d2 ∣ v:=by
     rcases hex_S1 with ⟨u0,hu0_M',hu0_nd1⟩
     by_cases hv_ex : ∃ v ∈ M'.erase u0,¬ d2 ∣ v
     · rcases hv_ex with ⟨v0,hv0_er,hv0_nd2⟩
       exact ⟨u0,v0,by rw [← cons_erase hu0_M'];exact cons_le_cons u0 (singleton_le.mpr hv0_er),hu0_nd1,hv0_nd2⟩
     · push Not at hv_ex

       have hu0_nd2 : ¬ d2 ∣ u0:=by
         rcases hex_S2 with ⟨v1,hv1_M',hv1_nd2⟩
         by_cases hvu:v1=u0
         · rwa [← hvu]
         · exact absurd (hv_ex v1 ((mem_erase_of_ne hvu).mpr hv1_M')) hv1_nd2
       by_cases hu_ex : ∃ u ∈ M'.erase u0,¬ d1 ∣ u
       · rcases hu_ex with ⟨u1,hu1_er,hu1_nd1⟩;refine ⟨u1,u0,?_,hu1_nd1,hu0_nd2⟩;rw [← cons_erase hu0_M',cons_swap];exact cons_le_cons u0 (singleton_le.mpr hu1_er)
       ·
         push Not at hu_ex;exfalso
         have hno_in_rem : ∀ z ∈ M'.erase u0,∀ w ∈ M,z::ₘw::ₘ0≤ M→ ¬ NoDivIn M z w:=by
           intro z hz w _ hzw hnd_zw
           have hM_u0:M=d1::ₘd2::ₘu0::ₘM'.erase u0:=by rw [hM_eq,cons_erase hu0_M']
           have hw_in:w ∈ (M.erase z):=by
             rw [le_iff_count] at hzw;have hcz:=hzw w;rw [← count_pos]
             by_cases hwz:w=z
             · subst hwz;rw [Multiset.count_erase_self]
               have:(w::ₘw::ₘ0).count w=2:=by simp
               rw [this] at hcz;clear * - hcz;omega
             · rw [Multiset.count_erase_of_ne hwz]
               have:(z::ₘw::ₘ0).count w=1:=by simp [hwz]
               rw [this] at hcz;clear * - hcz;omega
           have hMerz:M.erase z=d1::ₘd2::ₘu0::ₘ(M'.erase u0).erase z:=by
             conv_lhs => rw [hM_u0,← cons_erase hz]
             have:d1::ₘd2::ₘu0::ₘz::ₘ(M'.erase u0).erase z=z::ₘd1::ₘd2::ₘu0::ₘ(M'.erase u0).erase z:=by
               simp only [← singleton_add];abel
             rw [this,erase_cons_head]
           rw [hMerz] at hw_in;rcases mem_cons.mp hw_in with hw1 | hw_in
           · exact hnd_zw d1 hd1_M ⟨hu_ex z hz,hw1 ▸ dvd_refl _⟩
           · rcases mem_cons.mp hw_in with hw2 | hw_in
             · exact hnd_zw d2 hd2_M ⟨hv_ex z hz,hw2 ▸ dvd_refl _⟩
             · rcases mem_cons.mp hw_in with hw3 | hw_in
               · exact hM'_nd z u0 (by rw [← cons_erase hu0_M',cons_swap];exact cons_le_cons u0 (singleton_le.mpr hz)) (hw3 ▸ hnd_zw)
               · exact hnd_zw d1 hd1_M ⟨hu_ex z hz,hu_ex w (mem_of_mem_erase hw_in)⟩

         have hM_u0:M=(d1::ₘd2::ₘu0::ₘ0)+M'.erase u0:=by
           conv_lhs => rw [hM_eq,← cons_erase hu0_M']
           simp only [← singleton_add];abel
         have hle3:a::ₘb::ₘc::ₘd::ₘ0≤ d1::ₘd2::ₘu0::ₘ0:=by
           rw [le_iff_count];intro z
           by_cases hz:z ∈ M'.erase u0
           · by_cases hza:z=a
             · exfalso;exact hno_in_rem a (hza ▸ hz) b (mem_of_le h2nd (mem_cons_of_mem (mem_cons_self _ _)))
                 (le_trans (cons_le_cons a (cons_le_cons b (Multiset.zero_le _))) h2nd) hnd_ab
             · by_cases hzb:z=b
               · exfalso;exact hno_in_rem b (hzb ▸ hz) a (mem_of_le h2nd (mem_cons_self _ _))
                   (le_trans (by rw [cons_swap];exact cons_le_cons a (cons_le_cons b (Multiset.zero_le _))) h2nd)
                   (fun g hg ⟨h1,h2⟩ => hnd_ab g hg ⟨h2,h1⟩)
               · by_cases hzc:z=c
                 · exfalso;exact hno_in_rem c (hzc ▸ hz) d (mem_of_le h2nd (mem_cons_of_mem (mem_cons_of_mem (mem_cons_of_mem (mem_cons_self _ _)))))
                     (le_trans (by
                       have:c::ₘd::ₘ0≤ a::ₘb::ₘc::ₘd::ₘ0:=by
                         rw [show a::ₘb::ₘc::ₘd::ₘ0=(a::ₘb::ₘ0)+(c::ₘd::ₘ0) by simp only [← singleton_add];abel]
                         exact le_add_left _ _
                       exact this) h2nd) hnd_cd
                 · by_cases hzd:z=d
                   · exfalso;exact hno_in_rem d (hzd ▸ hz) c (mem_of_le h2nd (mem_cons_of_mem (mem_cons_of_mem (mem_cons_self _ _))))
                       (le_trans (by
                         have:d::ₘc::ₘ0≤ a::ₘb::ₘc::ₘd::ₘ0:=by
                           rw [show a::ₘb::ₘc::ₘd::ₘ0=(a::ₘb::ₘ0)+(d::ₘc::ₘ0) by simp only [← singleton_add];abel]
                           exact le_add_left _ _
                         exact this) h2nd) (fun g hg ⟨h1,h2⟩ => hnd_cd g hg ⟨h2,h1⟩)
                   · have h0:(a::ₘb::ₘc::ₘd::ₘ0).count z=0:=by
                       simp [hza,hzb,hzc,hzd]
                     rw [h0];exact Nat.zero_le _
           · have hcz:=count_le_of_le z h2nd;rw [hM_u0,count_add,count_eq_zero.mpr hz,add_zero] at hcz;exact hcz
         have:=card_le_card hle3;simp at this
   rcases hex_uv with ⟨u,v,huv_le,hu_nd1,hv_nd2⟩;have hnot_uv : ¬ NoDivIn M u v:=hM'_nd u v huv_le
   have hex_g : ∃ g ∈ M,g ∣ u∧g ∣ v:=by
     by_contra h;push Not at h;exact hnot_uv (fun g hg ⟨hgu,hgv⟩ => h g hg hgu hgv)
   rcases hex_g with ⟨g,hg_M,hgu,hgv⟩;rcases _bw hM3 hg_M with ⟨e,he_M,he_g,he_min⟩;have he_u:e ∣ u:=dvd_trans he_g hgu;have he_v:e ∣ v:=dvd_trans he_g hgv;have he_3:3≤ e:=hM3 e he_M;have he_ne1:e≠ d1:=fun h => hu_nd1 (h ▸ he_u);have he_ne2:e≠ d2:=fun h => hv_nd2 (h ▸ he_v);have he_M':e ∈ M':=(mem_erase_of_ne he_ne2).mpr ((mem_erase_of_ne he_ne1).mpr he_M)
   have hy_ne1:y_min≠ d1:=by clear * - hsum12 hd2_3;omega
   have hy_ne2:y_min≠ d2:=by clear * - hsum12 hd1_3;omega
   have hy_M':y_min ∈ M':=(mem_erase_of_ne hy_ne2).mpr ((mem_erase_of_ne hy_ne1).mpr hy_mem);have he_nd_1 : ¬ d1 ∣ e:=fun h => hu_nd1 (dvd_trans h he_u);have he_nd_2 : ¬ d2 ∣ e:=fun h => hv_nd2 (dvd_trans h he_v);have he_ne_y:e≠ y_min:=fun h => he_nd_1 (h ▸ hd1_y)
   have hey_le:e::ₘy_min::ₘ0≤ M':=by
     rw [← cons_erase he_M'];exact cons_le_cons e (singleton_le.mpr ((mem_erase_of_ne (Ne.symm he_ne_y)).mpr hy_M'))
   have he_y:e ∣ y_min:=by
     by_contra hnd;exact hM'_nd e y_min hey_le (nodiv_of_min_elem he_min hnd)
   have hnd_e1 : ¬ e ∣ d1:=fun h => he_ne1 (hd1_min e he_M h);have hnd_e2 : ¬ e ∣ d2:=fun h => he_ne2 (hd2_min e he_M h)
   have hsum_1e:d1+e+2≤ y_min:=div_pair_sum_add_two_le hd1_3 he_3 (by clear * - hy3;omega) hd1_y he_y he_nd_1 hnd_e1
   have hsum_2e:d2+e+2≤ y_min:=div_pair_sum_add_two_le hd2_3 he_3 (by clear * - hy3;omega) hd2_y he_y he_nd_2 hnd_e2
   by_cases hue:u=e
   · subst hue
     refine ⟨d1,u,d2,v,?_,nodiv_of_min_elem hd1_min he_nd_1,nodiv_of_min_elem hd2_min hv_nd2,
       Ne.symm he_ne1,hd1_y,he_y,hsum_1e,hd1_min,he_min,Or.inr ⟨Or.inl ⟨hd1_h1,hd2_h2⟩,he_v,hd2_min⟩⟩
     rw [hM_eq]
     have:d1::ₘu::ₘd2::ₘv::ₘ0=d1::ₘd2::ₘu::ₘv::ₘ0:=by simp only [← singleton_add];abel
     rw [this];exact cons_le_cons d1 (cons_le_cons d2 huv_le)
   · have hu_er:u ∈ M'.erase e:=(mem_erase_of_ne hue).mpr (mem_of_le huv_le (mem_cons_self _ _))
     have heu_le:e::ₘu::ₘ0≤ M':=by
       rw [← cons_erase he_M'];exact cons_le_cons e (singleton_le.mpr hu_er)
     refine ⟨d2,e,d1,u,?_,nodiv_of_min_elem hd2_min he_nd_2,nodiv_of_min_elem hd1_min hu_nd1,
       Ne.symm he_ne2,hd2_y,he_y,hsum_2e,hd2_min,he_min,Or.inr ⟨Or.inr ⟨hd2_h2,hd1_h1⟩,he_u,hd1_min⟩⟩
     rw [hM_eq]
     have:d2::ₘe::ₘd1::ₘu::ₘ0=d1::ₘd2::ₘe::ₘu::ₘ0:=by simp only [← singleton_add];abel
     rw [this];exact cons_le_cons d1 (cons_le_cons d2 heu_le)

private lemma ch_H1__aB {u v : ℕ} {X Y:Multiset ℕ}
   (h:u::ₘv::ₘ0≤ X+Y) :
   ∃ pX pY Xr Yr:Multiset ℕ,
     X=pX+Xr∧Y=pY+Yr∧pX+pY=u::ₘv::ₘ0:=by
 have hu:u ∈ X+Y:=mem_of_le h (mem_cons_self _ _);rcases mem_add.mp hu with huX | huY
 · have hv:v ∈ X.erase u+Y:=by
     have h1:v::ₘ0≤ (X+Y).erase u:=by
       rw [← erase_cons_head u (v::ₘ0)];exact Multiset.erase_le_erase u h
     rw [erase_add_left_pos Y huX] at h1;exact mem_of_le h1 (mem_cons_self _ _)
   rcases mem_add.mp hv with hvX | hvY
   · refine ⟨u::ₘv::ₘ0,0,(X.erase u).erase v,Y,?_,(zero_add Y).symm,add_zero _⟩;rw [cons_add,cons_add,zero_add,cons_erase hvX,cons_erase huX]
   · refine ⟨u::ₘ0,v::ₘ0,X.erase u,Y.erase v,?_,?_,?_⟩
     · rw [cons_add,zero_add,cons_erase huX]
     · rw [cons_add,zero_add,cons_erase hvY]
     · simp only [cons_add,zero_add]
 · have hv:v ∈ X+Y.erase u:=by
     have h1:v::ₘ0≤ (X+Y).erase u:=by
       rw [← erase_cons_head u (v::ₘ0)];exact Multiset.erase_le_erase u h
     rw [erase_add_right_pos X huY] at h1;exact mem_of_le h1 (mem_cons_self _ _)
   rcases mem_add.mp hv with hvX | hvY
   · refine ⟨v::ₘ0,u::ₘ0,X.erase v,Y.erase u,?_,?_,?_⟩
     · rw [cons_add,zero_add,cons_erase hvX]
     · rw [cons_add,zero_add,cons_erase huY]
     · simp only [cons_add,zero_add,cons_swap]
   · refine ⟨0,u::ₘv::ₘ0,X,(Y.erase u).erase v,(zero_add X).symm,?_,zero_add _⟩;rw [cons_add,cons_add,zero_add,cons_erase hvY,cons_erase huY]

private lemma ch_H1__bQ {d p q s gw gv a b c d_el h1 h2 : ℕ} {B C Bp Cp:Multiset ℕ}
   (hgv4:4≤ gv) (hgvw:gv≤ gw) (hp4:4≤ p) (hpq:p≤ q)
   (hB_eq:B=gw::ₘBp) (hC_eq:C=gv::ₘCp)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hpq_s:p+q+s=d)
   (hBC_pq:B.card+C.card=p+q) (hBp3:3≤ Bp.card) (hCp3:3≤ Cp.card)
   (hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ gw) (hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ gv)
   (hC_gcd:C.gcd=1)
   (h2nd:a::ₘb::ₘc::ₘd_el::ₘ0≤ Bp+Cp)
   (hnd_ab:NoDivIn (Bp+Cp) a b) (hnd_cd:NoDivIn (Bp+Cp) c d_el)
   (hnd_h:NoDivIn (Bp+Cp) h1 h2)
   (hcov : ∃ a0 ∈ Bp,(∀ x ∈ Bp.erase a0,∀ y ∈ Cp,¬ NoDivIn (Bp+Cp) x y)∧h1::ₘh2::ₘ0≤ Bp.erase a0) :
   _p d p q s B C:=by
 have hM3 : ∀ x ∈ Bp+Cp,3≤ x:=fun x hx => by
   rcases mem_add.mp hx with h | h;exact (hB_bd x h).1;exact (hC_bd x h).1
 have hnot_const : ¬ ((∃ b0,∀ x ∈ Bp,x=b0)∧(∃ c0,∀ y ∈ Cp,y=c0)):=by
   rintro ⟨⟨b0,hb0⟩,_⟩
   rcases hcov with ⟨a0,_,_,hle⟩;have hh1:h1 ∈ Bp:=mem_of_mem_erase (mem_of_le hle (mem_cons_self _ _));have hh2:h2 ∈ Bp:=mem_of_mem_erase (mem_of_le hle (mem_cons_of_mem (mem_cons_self _ _)))
   have h12:h1=h2:=by rw [hb0 h1 hh1,hb0 h2 hh2]
   exact hnd_h h1 (mem_add.mpr (Or.inl hh1)) ⟨dvd_refl _,h12 ▸ dvd_refl _⟩

 have hT_ex : ∃ (T_cov:Multiset ℕ) (y_min : ℕ),
     2≤ T_cov.card∧T_cov≤ Cp∧y_min ∈ T_cov∧(∀ y ∈ T_cov,y_min≤ y) ∧
     ¬ NoDivIn (Bp+Cp) h1 y_min ∧ ¬ NoDivIn (Bp+Cp) h2 y_min ∧
     (∃ a0 ∈ Bp,(∀ x ∈ Bp.erase a0,∀ y ∈ Cp,¬ NoDivIn (Bp+Cp) x y)∧T_cov=Cp):=by
   rcases hcov with ⟨a0,ha0_Bp,hcovB,hh_le⟩
   set L:=Cp.sort (· ≤ ·)
   have hpos:0 < L.length:=by rw [length_sort];clear * - hCp3;omega
   set ym:=L[0]'hpos
   have hym_in:ym ∈ Cp:=by rw [← sort_eq Cp (· ≤ ·)];exact mem_coe.mpr (getElem_mem hpos)
   have hym_min : ∀ y ∈ Cp,ym≤ y:=fun y hy => by
     rcases List.mem_iff_getElem.mp ((mem_sort (· ≤ ·)).mpr hy) with ⟨i,hi,rfl⟩
     exact _y (pairwise_sort Cp (· ≤ ·)) (Nat.zero_le i) hi
   exact ⟨Cp,ym,by clear * - hCp3;omega,le_rfl,hym_in,hym_min,
     hcovB h1 (mem_of_le hh_le (mem_cons_self _ _)) ym hym_in,
     hcovB h2 (mem_of_le hh_le (mem_cons_of_mem (mem_cons_self _ _))) ym hym_in,
     ⟨a0,ha0_Bp,hcovB,rfl⟩⟩
 rcases hT_ex with ⟨T_cov,y_min,hT2,hT_le_Cp,hym_T,hym_min,hsh1,hsh2,hTcov_cases⟩;have hym_Cp:y_min ∈ Cp:=mem_of_le hT_le_Cp hym_T;have hym_bd:3≤ y_min∧y_min≤ gv:=hC_bd y_min hym_Cp
 rcases ch_H1__b1 hM3 h2nd hnd_ab hnd_cd (mem_add.mpr (Or.inr hym_Cp))
   hnd_h hsh1 hsh2 with ⟨e1,e2,u2,v2,h4_le,hnd_e,hnd_uv,he12_ne,he1_ym,he2_ym,hsum_e,he1_min,he2_min,_⟩
 have he1_3:3≤ e1:=hM3 e1 (mem_of_le h4_le (mem_cons_self _ _));have he2_3:3≤ e2:=hM3 e2 (mem_of_le h4_le (mem_cons_of_mem (mem_cons_self _ _)))
 have he1_lt_ym:e1 < y_min:=by clear * - hsum_e he2_3;omega
 have he2_lt_ym:e2 < y_min:=by clear * - hsum_e he1_3;omega
 have he1_notT:e1 ∉ T_cov:=fun h => by have:=hym_min e1 h;clear * - this he1_lt_ym;omega
 have he2_notT:e2 ∉ T_cov:=fun h => by have:=hym_min e2 h;clear * - this he2_lt_ym;omega

 have he_le:e1::ₘe2::ₘ0≤ Bp+Cp:=le_trans (cons_le_cons e1 (cons_le_cons e2 (Multiset.zero_le _))) h4_le;rcases ch_H1__aB he_le with ⟨p1B,p1C,Br1,Cr1,hBp1,hCp1,hp1_eq⟩
 have huv_le:u2::ₘv2::ₘ0≤ Br1+Cr1:=by
   have h1:(p1B+p1C)+(u2::ₘv2::ₘ0)≤ (p1B+p1C)+(Br1+Cr1):=by
     rw [show (p1B+p1C)+(Br1+Cr1)=(p1B+Br1)+(p1C+Cr1) by abel,← hBp1,← hCp1,hp1_eq]
     simpa only [cons_add,zero_add] using h4_le
   exact (add_le_add_iff_left (p1B+p1C)).mp h1
 rcases ch_H1__aB huv_le with ⟨p2B,p2C,LbM,LcM,hBr1,hCr1,hp2_eq⟩
 have hBp_eq:Bp=p1B+p2B+LbM:=by rw [hBp1,hBr1,add_assoc]
 have hCp_eq:Cp=p1C+p2C+LcM:=by rw [hCp1,hCr1,add_assoc]
 have hp1_card:p1B.card+p1C.card=2:=by rw [← card_add,hp1_eq];simp
 have hp2_card:p2B.card+p2C.card=2:=by rw [← card_add,hp2_eq];simp
 have hu2_ne_v2:u2≠ v2:=fun h => hnd_uv u2 (mem_of_le h4_le (mem_cons_of_mem (mem_cons_of_mem (mem_cons_self _ _)))) ⟨dvd_refl _,h ▸ dvd_refl _⟩

 rcases hTcov_cases with ⟨a0_cov,ha0_Bp,hcovB,hT_eq⟩
 ·
   have hp1C0:p1C=0:=eq_zero_of_forall_notMem (fun y hy => by
     have hy_e:y ∈ e1::ₘe2::ₘ0:=by rw [← hp1_eq];exact mem_add.mpr (Or.inr hy)
     have hy_Cp:y ∈ Cp:=by rw [hCp1];exact mem_add.mpr (Or.inl hy)
     rw [← hT_eq] at hy_Cp;rcases mem_cons.mp hy_e with rfl | h2
     · exact he1_notT hy_Cp
     · rw [mem_singleton.mp h2] at hy_Cp;exact he2_notT hy_Cp)
   have hp1B_eq:p1B=e1::ₘe2::ₘ0:=by rw [hp1C0,add_zero] at hp1_eq;exact hp1_eq

   have hd_ex : ∃ d_div ∈ Bp.erase a0_cov,3≤ d_div∧(∀ y ∈ Cp,d_div ∣ y) ∧ ¬ d_div ∣ gv:=by
     have hsub:e1::ₘe2::ₘ0≤ Bp:=by rw [hBp1,hp1B_eq];exact le_add_right _ _
     have hex_er : ∃ d_div,(d_div=e1∨d_div=e2)∧d_div ∈ Bp.erase a0_cov:=by
       by_cases h1:e1=a0_cov
       · refine ⟨e2,Or.inr rfl,?_⟩
         have hne:e2≠ a0_cov:=by rwa [← h1,ne_comm]
         exact (mem_erase_of_ne hne).mpr (mem_of_le hsub (mem_cons_of_mem (mem_cons_self _ _)))
       · exact ⟨e1,Or.inl rfl,(mem_erase_of_ne h1).mpr (mem_of_le hsub (mem_cons_self _ _))⟩
     rcases hex_er with ⟨d_div,hd_or,hd_er⟩
     have hd_min : ∀ t ∈ Bp+Cp,t ∣ d_div→ t=d_div:=by rcases hd_or with rfl | rfl;exact he1_min;exact he2_min
     have hd_3:3≤ d_div:=by rcases hd_or with rfl | rfl;exact he1_3;exact he2_3
     have hd_Cp : ∀ y ∈ Cp,d_div ∣ y:=fun y hy => by
       have hnot:=hcovB d_div hd_er y hy
       by_contra hnd;exact hnot (nodiv_of_min_elem hd_min hnd)
     have hd_ngv : ¬ d_div ∣ gv:=fun hdg => by
       have hC_dvd:d_div ∣ C.gcd:=Multiset.dvd_gcd.mpr (fun y hy => by
         rw [hC_eq] at hy;rcases mem_cons.mp hy with rfl | hy;exact hdg;exact hd_Cp y hy)
       rw [hC_gcd] at hC_dvd;have:=Nat.le_of_dvd Nat.one_pos hC_dvd;clear * - this hd_3;omega
     exact ⟨d_div,hd_er,hd_3,hd_Cp,hd_ngv⟩
   rcases hd_ex with ⟨d_div,_,hd_div3,hd_Cp,hd_ngv⟩;have hgv_not_Cp:gv ∉ Cp:=fun h => hd_ngv (hd_Cp gv h)
   have hCp_le_m1 : ∀ y ∈ Cp,y≤ gv - 1:=fun y hy => by
     have h1:=(hC_bd y hy).2;have hne:y≠ gv:=fun h => hgv_not_Cp (h ▸ hy);clear * - h1 hne;omega

   have hrun_IA : ∀ (p2B' p2C' LbM' LcM':Multiset ℕ) (a2' b2' : ℕ),
       Bp=(e1::ₘe2::ₘ0)+p2B'+LbM'→ Cp=0+p2C'+LcM' →
       p2B'.card+p2C'.card=2→ a2'::ₘb2'::ₘ0≤ p2B'+p2C'→ NoDivIn (Bp+Cp) a2' b2' →
       (0+_f (LcM'.sort (· ≤ ·)) (p - 3 - min (p - 3) LbM'.card) : ℤ) -
         ((e1::ₘe2::ₘ0:Multiset ℕ).sum+_d (LbM'.sort (· ≤ ·)) (min (p - 3) LbM'.card) : ℤ)≤ (gw : ℤ) - 2 →
       _p d p q s B C:=by
     intro p2B' p2C' LbM' LcM' a2' b2' hBp' hCp' hp2c' hp2le' hnd2' hL_hi'
     have hcard_tot':LbM'.card+LcM'.card+6=p+q:=by
       have hb:=congrArg Multiset.card (show B=gw::ₘ((e1::ₘe2::ₘ0)+p2B'+LbM') by rw [hB_eq,hBp'])
       have hc:=congrArg Multiset.card (show C=gv::ₘ(0+p2C'+LcM') by rw [hC_eq,hCp'])
       simp only [card_cons,card_add,card_zero] at hb hc;clear * - hb hc hBC_pq hp2c';omega

     have hp2C'_le1:p2C'.card≤ 1:=by
       by_contra hgt
       have h2:p2C'.card=2:=by clear * - hgt hp2c';omega
       have hp2B'0:p2B'=0:=card_eq_zero.mp (by clear * - h2 hp2c';omega)
       rw [hp2B'0,zero_add] at hp2le'
       have ha2_Cp:a2' ∈ Cp:=by rw [hCp',zero_add];exact mem_add.mpr (Or.inl (mem_of_le hp2le' (mem_cons_self _ _)))
       have hb2_Cp:b2' ∈ Cp:=by rw [hCp',zero_add];exact mem_add.mpr (Or.inl (mem_of_le hp2le' (mem_cons_of_mem (mem_cons_self _ _))))
       have hd_M:d_div ∈ Bp+Cp:=mem_add.mpr (Or.inl (mem_of_mem_erase ‹d_div ∈ Bp.erase a0_cov›));exact hnd2' d_div hd_M ⟨hd_Cp a2' ha2_Cp,hd_Cp b2' hb2_Cp⟩
     have hU_lo' : -((gv : ℤ) - 2)≤ (0+_d (LcM'.sort (· ≤ ·)) (p - 3 - (p - 3 - min (p - 3) LcM'.card)) : ℤ) -
         ((e1::ₘe2::ₘ0:Multiset ℕ).sum+_f (LbM'.sort (· ≤ ·)) (p - 3 - min (p - 3) LcM'.card) : ℤ):=by
       have hp1s:(e1::ₘe2::ₘ0:Multiset ℕ).sum=e1+e2:=by simp
       by_cases hLc_ge:p - 3≤ LcM'.card
       · rw [Nat.min_eq_left hLc_ge,Nat.sub_self,Nat.sub_zero,hp1s];simp only [_f,List.take_zero,List.sum_nil,zero_add]
         have hmx_ge:y_min≤ _d (LcM'.sort (· ≤ ·)) (p - 3):=by
           have h1:_f (LcM'.sort (· ≤ ·)) 1≤ _d (LcM'.sort (· ≤ ·)) (p - 3) :=
             le_trans (_ab (pairwise_sort LcM' (· ≤ ·)) (by rw [length_sort];clear * - hLc_ge hp4;omega))
               (_bn _ (by clear * - hp4;omega))
           have hpos:0 < (LcM'.sort (· ≤ ·)).length:=by rw [length_sort];clear * - hLc_ge hp4;omega
           have hmem:(LcM'.sort (· ≤ ·))[0]'hpos ∈ Cp:=by
             rw [hCp',zero_add];exact mem_add.mpr (Or.inr ((mem_sort (· ≤ ·)).mp (getElem_mem hpos)))
           have hms1:_f (LcM'.sort (· ≤ ·)) 1=(LcM'.sort (· ≤ ·))[0]'hpos:=by
             exact sl_H2_H2__bQ hpos
           have hge:=hym_min _ (hT_eq.symm ▸ hmem);clear * - h1 hms1 hge;omega
         clear * - hmx_ge hsum_e hgv4;omega
       · have hLc_lt:LcM'.card < p - 3:=by omega
         rw [Nat.min_eq_right (le_of_lt hLc_lt),show p - 3 - (p - 3 - LcM'.card)=LcM'.card by clear * - hLc_lt;omega]
         have hBs':gw+(e1::ₘe2::ₘ0:Multiset ℕ).sum+p2B'.sum+LbM'.sum=d:=by
           have:=congrArg Multiset.sum (show B=gw::ₘ((e1::ₘe2::ₘ0)+p2B'+LbM') by rw [hB_eq,hBp'])
           rw [hB_sum,sum_cons,sum_add,sum_add] at this;clear * - this;omega
         have hCs':gv+(0:Multiset ℕ).sum+p2C'.sum+LcM'.sum=d:=by
           have:=congrArg Multiset.sum (show C=gv::ₘ(0+p2C'+LcM') by rw [hC_eq,hCp'])
           rw [hC_sum,sum_cons,sum_add,sum_add] at this;clear * - this;omega
         have havg:=_bQ hp4 hpq hBs' hCs' hcard_tot' hLc_lt;simp only [sum_zero] at havg
         have hLc_c2:2≤ LcM'.card:=by
           have hc:=congrArg Multiset.card hCp';rw [card_add,card_add,card_zero,zero_add] at hc;clear * - hc hCp3 hp2C'_le1;omega
         have hLc_sum:2 * y_min≤ LcM'.sum:=by
           have h1:LcM'.card * y_min≤ LcM'.sum:=by
             have:=Multiset.card_nsmul_le_sum (s:=LcM') (a:=y_min) (fun y hy => hym_min y (hT_eq.symm ▸ (by rw [hCp',zero_add];exact mem_add.mpr (Or.inr hy))))
             simpa [smul_eq_mul] using this
           have h2:2 * y_min≤ LcM'.card * y_min:=Nat.mul_le_mul_right y_min hLc_c2;exact le_trans h2 h1
         have hp2C'_le:p2C'.sum≤ gv:=by
           rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp2C'_le1 with h0 | h1
           · rw [card_eq_zero.mp h0,sum_zero];exact Nat.zero_le _
           · rcases card_eq_one.mp h1 with ⟨c2,hc2⟩
             rw [hc2,sum_singleton];exact (hC_bd c2 (by rw [hCp',hc2,zero_add];exact mem_add.mpr (Or.inl (Multiset.mem_singleton_self c2)))).2
         have hp2B'_ge:3≤ p2B'.sum:=by
           have h1:1≤ p2B'.card:=by clear * - hp2c' hp2C'_le1;omega
           rcases exists_mem_of_ne_zero (card_pos.mp h1) with ⟨b2,hb2⟩
           exact le_trans (hB_bd b2 (by rw [hBp'];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr hb2))))).1
             (single_le_sum (fun _ _ => Nat.zero_le _) b2 hb2)
         rw [hp1s] at havg ⊢;clear * - havg hLc_sum hp2C'_le hp2B'_ge hsum_e hgvw hgv4 he1_3 he2_3;omega
     refine _ce hgv4 hgvw hp4 hpq hd_div3 hB_eq hC_eq hBp' hCp' hB_sum hC_sum hpq_s hBC_pq hBp3
       hB_bd hC_bd hnot_const (by simp) hp2c' (by simp) hnd_e hp2le' hnd2'
       ⟨e1,mem_add.mpr (Or.inl (mem_cons_self _ _)),by clear * - hsum_e he2_3 hym_bd;omega⟩
       (Or.inl hd_Cp) (by simpa using hL_hi') (by simpa using hU_lo') ?_
     intro k hk1 hk2 hgw_le hL_ge hU_le hLf hUf
     refine _bN hgv4 hgvw hgw_le hp4 hpq (Or.inl rfl) hB_eq hC_eq hBp' hCp'
       hB_sum hC_sum hpq_s hBC_pq hBp3 hB_bd hC_bd (by simp) hp2c' (by simp) hnd_e hp2le' hnd2'
       hk1 hk2 hL_ge hU_le hLf hUf ?_ ?_
     · left;refine ⟨a0_cov,ha0_Bp,hcovB,fun _ => hCp_le_m1,?_,?_,?_,?_,?_⟩
       ·
         intro hLb1 hLc_all hgw0 hLb_all
         have hk0:k=0:=by have:=lt_of_lt_of_le hk2 (Nat.min_le_right _ _);clear * - this hLb1;omega
         subst hk0
         have hr_le:p - 3≤ LcM'.card:=by clear * - hk1;omega
         have hms:_f (LcM'.sort (· ≤ ·)) (p - 3)=(p - 3) * (gv - 1) :=
           _N (fun y hy => hLc_all y (by rw [← sort_eq LcM' (· ≤ ·)];exact mem_coe.mpr hy))
             (by rw [length_sort];exact hr_le)
         have hmx:_d (LcM'.sort (· ≤ ·)) (p - 3 - 1)=(p - 4) * (gv - 1):=by
           rw [show p - 3 - 1=p - 4 by clear * - hp4;omega]
           exact _M (fun y hy => hLc_all y (by rw [← sort_eq LcM' (· ≤ ·)];exact mem_coe.mpr hy))
             (by rw [length_sort];clear * - hr_le hp4;omega)
         have hmsB1:_f (LbM'.sort (· ≤ ·)) 1=gv:=by
           have h1:=_N (L:=LbM'.sort (· ≤ ·)) (k:=1) (fun x hx => hLb_all x (by rw [← sort_eq LbM' (· ≤ ·)];exact mem_coe.mpr hx))
             (by rw [length_sort,hLb1])
           simpa using h1
         have hym_m1:y_min≤ gv - 1:=hCp_le_m1 y_min hym_Cp;rw [Nat.sub_zero,hms] at hL_ge;rw [hmx,hmsB1] at hU_le
         simp only [sum_zero,sum_cons,add_zero,_d,
           Nat.sub_zero,List.drop_length,List.sum_nil] at hL_ge
         simp only [sum_zero,sum_cons,add_zero] at hU_le
         have hstep:(p - 3) * (gv - 1)=(p - 4) * (gv - 1)+(gv - 1):=by
           have h1:p - 3=(p - 4)+1:=by clear * - hp4;omega
           rw [h1,add_mul,one_mul]
         have hp5:1≤ p - 4:=by
           by_contra h0
           have h0':p - 4=0:=by omega
           rw [h0',zero_mul] at hstep;clear * - hL_ge hstep hgw0 he1_3 he2_3;omega
         have he_ge:gv - 1≤ (p - 4) * (gv - 1):=by
           simpa using Nat.mul_le_mul_right (gv - 1) hp5
         clear * - hL_ge hU_le hstep he_ge hgw0 hsum_e hym_m1 he1_3 he2_3 hgv4;omega
       · intro _ hLc_all _ _;exact hgv_not_Cp (by
           have hpos:0 < LcM'.card:=by have:=lt_of_lt_of_le hk2 (Nat.min_le_left _ _);clear * - this hk1;omega
           rcases exists_mem_of_ne_zero (card_pos.mp hpos) with ⟨y,hy⟩
           rw [← hLc_all y hy,hCp',zero_add];exact mem_add.mpr (Or.inr hy))
       · intro _ hLc_all _;exact hgv_not_Cp (by
           have hpos:0 < LcM'.card:=by have:=lt_of_lt_of_le hk2 (Nat.min_le_left _ _);clear * - this hk1;omega
           rcases exists_mem_of_ne_zero (card_pos.mp hpos) with ⟨y,hy⟩
           rw [← hLc_all y hy,hCp',zero_add];exact mem_add.mpr (Or.inr hy))
       · intro _ hLc_all _;exact hgv_not_Cp (by
           have hpos:0 < LcM'.card:=by have:=lt_of_lt_of_le hk2 (Nat.min_le_left _ _);clear * - this hk1;omega
           rcases exists_mem_of_ne_zero (card_pos.mp hpos) with ⟨y,hy⟩
           rw [← hLc_all y hy,hCp',zero_add];exact mem_add.mpr (Or.inr hy))
       ·
         intro hgw0 hLc_all ⟨m,hm1,hLb_rep⟩
         have hr_ge1:1≤ p - 3 - k:=by have:=lt_of_lt_of_le hk2 (Nat.min_le_left _ _);clear * - this;omega
         have hr_le:p - 3 - k≤ LcM'.card:=by clear * - hk1;omega
         have hmsC:_f (LcM'.sort (· ≤ ·)) (p - 3 - k)=(p - 3 - k) * (gv - 1) :=
           _N (fun y hy => hLc_all y (by rw [← sort_eq LcM' (· ≤ ·)];exact mem_coe.mpr hy))
             (by rw [length_sort];exact hr_le)
         have hmxC:_d (LcM'.sort (· ≤ ·)) (p - 3 - (k+1))=(p - 3 - (k+1)) * (gv - 1) :=
           _M (fun y hy => hLc_all y (by rw [← sort_eq LcM' (· ≤ ·)];exact mem_coe.mpr hy))
             (by rw [length_sort];clear * - hr_le;omega)
         have hk_lt_Lb:k < LbM'.card:=lt_of_lt_of_le hk2 (Nat.min_le_right _ _)
         have hLb_card:LbM'.card=m+1:=by rw [hLb_rep,card_cons,card_replicate]
         have hLb_ge : ∀ x ∈ LbM',gv - 1≤ x:=fun x hx => by
           rw [hLb_rep] at hx;rcases mem_cons.mp hx with rfl | hx;omega;rw [(mem_replicate.mp hx).2]
         have hmxB_ge:k * (gv - 1)≤ _d (LbM'.sort (· ≤ ·)) k:=by
           have h1:k * (gv - 1)≤ _f (LbM'.sort (· ≤ ·)) k:=by
             have hlen:((LbM'.sort (· ≤ ·)).take k).length=k:=List.length_take_of_le (by rw [length_sort];omega)
             have hsum:=Multiset.card_nsmul_le_sum (s:=(((LbM'.sort (· ≤ ·)).take k:List ℕ):Multiset ℕ)) (a:=gv - 1)
               (fun x hx => hLb_ge x ((mem_sort (· ≤ ·)).mp (List.mem_of_mem_take (mem_coe.mp hx))))
             rw [show (((LbM'.sort (· ≤ ·)).take k:List ℕ):Multiset ℕ).card=k from hlen,smul_eq_mul,sum_coe] at hsum
             exact hsum
           exact le_trans h1 (_ab (pairwise_sort LbM' (· ≤ ·)) (by rw [length_sort];omega))
         have hmsB_le:_f (LbM'.sort (· ≤ ·)) (k+1)≤ (k+1) * (gv - 1)+1:=by
           have htot:LbM'.sum=(m+1) * (gv - 1)+1:=by
             rw [hLb_rep,sum_cons,sum_replicate,smul_eq_mul,add_mul,one_mul];clear * - hgv4;omega
           have hrem_ge:(LbM'.card - (k+1)) * (gv - 1)≤ _d (LbM'.sort (· ≤ ·)) (LbM'.card - (k+1)):=by
             have hlen:((LbM'.sort (· ≤ ·)).drop (k+1)).length=LbM'.card - (k+1):=by rw [List.length_drop,length_sort]
             have hsum:=Multiset.card_nsmul_le_sum (s:=(((LbM'.sort (· ≤ ·)).drop (k+1):List ℕ):Multiset ℕ)) (a:=gv - 1)
               (fun x hx => hLb_ge x ((mem_sort (· ≤ ·)).mp (List.mem_of_mem_drop (mem_coe.mp hx))))
             have hdrop_eq:(LbM'.sort (· ≤ ·)).length - (LbM'.card - (k+1))=k+1:=by rw [length_sort];clear * - hk_lt_Lb;omega
             rw [show (((LbM'.sort (· ≤ ·)).drop (k+1):List ℕ):Multiset ℕ).card=LbM'.card - (k+1) from hlen,smul_eq_mul,sum_coe] at hsum
             unfold _d;rw [hdrop_eq];exact hsum
           have hsp:=_aq (M:=LbM') (a:=k+1) (by clear * - hk_lt_Lb;omega)
           have hmul:(k+1) * (gv - 1)+(LbM'.card - (k+1)) * (gv - 1)=(m+1) * (gv - 1):=by
             rw [← add_mul,Nat.add_sub_of_le (by clear * - hk_lt_Lb;omega),hLb_card]
           clear * - hsp htot hrem_ge hmul;omega
         have hym_m1:y_min≤ gv - 1:=hCp_le_m1 y_min hym_Cp;simp only [sum_zero,sum_cons,add_zero] at hL_ge hU_le;rw [hmsC] at hL_ge;rw [hmxC] at hU_le
         have hr_gt_k:k+2≤ p - 3 - k:=by
           by_contra hlt
           have hle:p - 3 - k≤ k+1:=by omega
           have hmul:(p - 3 - k) * (gv - 1)≤ (k+1) * (gv - 1):=Nat.mul_le_mul_right (gv - 1) hle
           have h1:(k+1) * (gv - 1)=k * (gv - 1)+(gv - 1):=by ring
           clear * - hL_ge hmxB_ge hmul h1 hgw0 he1_3 he2_3;omega
         have hmul2:(k+1) * (gv - 1)≤ (p - 3 - (k+1)) * (gv - 1):=Nat.mul_le_mul_right (gv - 1) (by clear * - hr_gt_k;omega)
         clear * - hU_le hmsB_le hmul2 hsum_e hym_m1 hgv4;omega
     · left;intro m0 hm0 _ hLc_all
       have hm0_eq:m0=gv - 1:=by
         rcases hm0 with rfl | rfl;rfl;exfalso;apply hgv_not_Cp
         have hpos:0 < LcM'.card:=by have:=lt_of_lt_of_le hk2 (Nat.min_le_left _ _);clear * - this hk1;omega
         rcases exists_mem_of_ne_zero (card_pos.mp hpos) with ⟨y,hy⟩;rw [← hLc_all y hy,hCp',zero_add];exact mem_add.mpr (Or.inr hy)
       refine ⟨?_,fun _ hgv_eq => by clear * - hm0_eq hgv_eq hgv4;omega⟩
       simp only [sum_zero,sum_cons,add_zero,Nat.cast_zero,zero_sub,dvd_neg];intro hd
       have hdN:m0 ∣ (e1+e2):=Int.ofNat_dvd.mp (by exact_mod_cast hd)
       have hle:=Nat.le_of_dvd (by clear * - he1_3 he2_3;omega) hdN
       have hym_m1:y_min≤ gv - 1:=hCp_le_m1 y_min hym_Cp;clear * - hle hsum_e hym_m1 hm0_eq;omega

   by_cases hL_ok:(0+_f (LcM.sort (· ≤ ·)) (p - 3 - min (p - 3) LbM.card) : ℤ) -
       ((e1::ₘe2::ₘ0:Multiset ℕ).sum+_d (LbM.sort (· ≤ ·)) (min (p - 3) LbM.card) : ℤ)≤ (gw : ℤ) - 2
   · exact hrun_IA p2B p2C LbM LcM u2 v2 (by rw [← hp1B_eq];exact hBp_eq) (by rw [← hp1C0];exact hCp_eq)
       hp2_card (by rw [hp2_eq]) hnd_uv hL_ok
   ·
     have hcard_tot:LbM.card+LcM.card+6=p+q:=by
       have hb:=congrArg Multiset.card (show B=gw::ₘ(p1B+p2B+LbM) by rw [hB_eq,hBp_eq])
       have hc:=congrArg Multiset.card (show C=gv::ₘ(p1C+p2C+LcM) by rw [hC_eq,hCp_eq])
       simp only [card_cons,card_add] at hb hc;clear * - hb hc hBC_pq hp1_card hp2_card;omega
     have hLb_lt:LbM.card < p - 3:=by
       by_contra hge
       have h1:min (p - 3) LbM.card=p - 3:=Nat.min_eq_left (by omega)
       rw [h1,Nat.sub_self] at hL_ok;simp only [_f,List.take_zero,List.sum_nil] at hL_ok
       exact hL_ok (by clear * - hgv4 hgvw;omega)
     have hBs:gw+(e1::ₘe2::ₘ0:Multiset ℕ).sum+p2B.sum+LbM.sum=d:=by
       have:=congrArg Multiset.sum (show B=gw::ₘ((e1::ₘe2::ₘ0)+p2B+LbM) by rw [hB_eq,hBp_eq,hp1B_eq])
       rw [hB_sum,sum_cons,sum_add,sum_add] at this;clear * - this;omega
     have hCs:gv+(0:Multiset ℕ).sum+p2C.sum+LcM.sum=d:=by
       have:=congrArg Multiset.sum (show C=gv::ₘ(0+p2C+LcM) by rw [hC_eq,hCp_eq,hp1C0])
       rw [hC_sum,sum_cons,sum_add,sum_add] at this;clear * - this;omega
     have havgL:=_az hp4 hpq hBs hCs hcard_tot hLb_lt;rw [Nat.min_eq_right (le_of_lt hLb_lt)] at hL_ok;simp only [sum_zero,sum_cons,add_zero] at havgL hL_ok
     have hp2B2:p2B.card=2:=by
       by_contra hne
       have hp2B_le1:p2B.card≤ 1:=by clear * - hne hp2_card;omega
       have hp2C_ge1:1≤ p2C.card:=by clear * - hp2B_le1 hp2_card;omega
       have hp2B_sum:p2B.sum≤ gw:=by
         rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp2B_le1 with h0 | h1
         · rw [card_eq_zero.mp h0,sum_zero];exact Nat.zero_le _
         · rcases card_eq_one.mp h1 with ⟨b2,hb2⟩;rw [hb2,sum_singleton]
           exact (hB_bd b2 (by rw [hBp_eq,hb2];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (Multiset.mem_singleton_self b2)))))).2
       have hp2C_sum:3≤ p2C.sum:=by
         rcases exists_mem_of_ne_zero (card_pos.mp hp2C_ge1) with ⟨c2,hc2⟩
         exact le_trans (hC_bd c2 (by rw [hCp_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr hc2))))).1
           (single_le_sum (fun _ _ => Nat.zero_le _) c2 hc2)
       clear * - havgL hL_ok hp2B_sum hp2C_sum he1_3 he2_3 hgv4;omega
     have hp2C0:p2C=0:=card_eq_zero.mp (by clear * - hp2B2 hp2_card;omega)
     have hp2B_eq:p2B=u2::ₘv2::ₘ0:=by rw [hp2C0,add_zero] at hp2_eq;exact hp2_eq
     have hLcM_eq_Cp:LcM=Cp:=by rw [hCp_eq,hp1C0,hp2C0,zero_add,zero_add]
     have hu2_bd:3≤ u2∧u2≤ gw:=hB_bd u2 (by rw [hBp_eq,hp2B_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_cons_self _ _)))))
     have hv2_bd:3≤ v2∧v2≤ gw:=hB_bd v2 (by rw [hBp_eq,hp2B_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_cons_of_mem (mem_cons_self _ _))))))
     have hgw_ge2:gv+2≤ gw:=by
       rw [hp2B_eq,hp2C0] at havgL;simp only [sum_cons,sum_zero,add_zero] at havgL;clear * - havgL hL_ok hu2_bd hv2_bd hu2_ne_v2 he1_3 he2_3;omega

     have hcase3_IA : ∀ (x1 x2 uu vv : ℕ),
         x1::ₘx2::ₘ0=e1::ₘe2::ₘ0→ uu::ₘvv::ₘ0=u2::ₘv2::ₘ0 →
         NoDivIn (Bp+Cp) x1 uu→ NoDivIn (Bp+Cp) x2 vv→ _p d p q s B C:=by
       intro x1 x2 uu vv hx_eq huv_eq hnd1' hnd2'
       have hx1_ge3:3≤ x1:=by
         have:x1 ∈ e1::ₘe2::ₘ0:=by rw [← hx_eq];exact mem_cons_self _ _
         rcases mem_cons.mp this with rfl | h2;exact he1_3;rw [mem_singleton.mp h2];exact he2_3
       have hx2_ge3:3≤ x2:=by
         have:x2 ∈ e1::ₘe2::ₘ0:=by rw [← hx_eq];exact mem_cons_of_mem (mem_cons_self _ _)
         rcases mem_cons.mp this with rfl | h2;exact he1_3;rw [mem_singleton.mp h2];exact he2_3
       have hx_sum:x1+x2=e1+e2:=by have:=congrArg Multiset.sum hx_eq;simpa using this
       have huv_sum:uu+vv=u2+v2:=by have:=congrArg Multiset.sum huv_eq;simpa using this
       have huu_bd:3≤ uu∧uu≤ gw:=by
         have:uu ∈ u2::ₘv2::ₘ0:=by rw [← huv_eq];exact mem_cons_self _ _
         rcases mem_cons.mp this with rfl | h2;exact hu2_bd;rw [mem_singleton.mp h2];exact hv2_bd
       have hvv_bd:3≤ vv∧vv≤ gw:=by
         have:vv ∈ u2::ₘv2::ₘ0:=by rw [← huv_eq];exact mem_cons_of_mem (mem_cons_self _ _)
         rcases mem_cons.mp this with rfl | h2;exact hu2_bd;rw [mem_singleton.mp h2];exact hv2_bd
       have hBp':Bp=(x1::ₘuu::ₘ0)+(x2::ₘvv::ₘ0)+LbM:=by
         rw [hBp_eq,hp1B_eq,hp2B_eq,← hx_eq,← huv_eq];simp only [← singleton_add];abel
       have hCp':Cp=0+0+LcM:=by rw [hCp_eq,hp1C0,hp2C0]
       have hBs':gw+(x1::ₘuu::ₘ0:Multiset ℕ).sum+(x2::ₘvv::ₘ0:Multiset ℕ).sum+LbM.sum=d:=by
         have:=congrArg Multiset.sum (show B=gw::ₘ((x1::ₘuu::ₘ0)+(x2::ₘvv::ₘ0)+LbM) by rw [hB_eq,hBp'])
         rw [hB_sum,sum_cons,sum_add,sum_add] at this;clear * - this;omega
       have hL_hi':((0:Multiset ℕ).sum+_f (LcM.sort (· ≤ ·)) (p - 3 - min (p - 3) LbM.card) : ℤ) -
           ((x1::ₘuu::ₘ0:Multiset ℕ).sum+_d (LbM.sort (· ≤ ·)) (min (p - 3) LbM.card) : ℤ)≤ (gw : ℤ) - 2:=by
         rw [Nat.min_eq_right (le_of_lt hLb_lt)]
         have havg':=_az hp4 hpq hBs' (by rw [hp2C0] at hCs;exact hCs) hcard_tot hLb_lt
         simp only [sum_zero,sum_cons,add_zero] at havg' ⊢;clear * - havg' hx1_ge3 hx2_ge3 hx_sum hsum_e hym_bd huu_bd hvv_bd;omega
       have hU_lo' : -((gv : ℤ) - 2)≤ ((0:Multiset ℕ).sum+_d (LcM.sort (· ≤ ·)) (p - 3 - (p - 3 - min (p - 3) LcM.card)) : ℤ) -
           ((x1::ₘuu::ₘ0:Multiset ℕ).sum+_f (LbM.sort (· ≤ ·)) (p - 3 - min (p - 3) LcM.card) : ℤ):=by
         set k_lo:=p - 3 - min (p - 3) LcM.card
         have hk_lo_le:k_lo≤ LbM.card:=by dsimp [k_lo];clear * - hcard_tot hp4 hpq;omega
         have hmsB_le:_f (LbM.sort (· ≤ ·)) k_lo≤ _d (LbM.sort (· ≤ ·)) LbM.card :=
           le_trans (_cj _ hk_lo_le) (_ab (pairwise_sort LbM (· ≤ ·)) (by rw [length_sort]))
         have hr_le:p - 3 - LbM.card≤ p - 3 - k_lo:=by clear * - hk_lo_le;omega
         have hmxC_ge:_f (LcM.sort (· ≤ ·)) (p - 3 - LbM.card)≤ _d (LcM.sort (· ≤ ·)) (p - 3 - k_lo) :=
           le_trans (_ab (pairwise_sort LcM (· ≤ ·)) (by rw [length_sort];clear * - hcard_tot hp4 hpq;omega))
             (_bn _ hr_le)
         simp only [sum_zero,sum_cons,add_zero];clear * - hL_ok hmsB_le hmxC_ge hx_sum hx2_ge3 huu_bd hgv4;omega
       exact _ce hgv4 hgvw hp4 hpq hd_div3 hB_eq hC_eq hBp' hCp' hB_sum hC_sum hpq_s hBC_pq hBp3
         hB_bd hC_bd hnot_const (by simp) (by simp) (by simp) hnd1' (by simp) hnd2'
         ⟨x1,mem_add.mpr (Or.inl (mem_cons_self _ _)),by clear * - hx_sum hx2_ge3 hsum_e hym_bd;omega⟩
         (Or.inl hd_Cp) hL_hi' hU_lo' (fun _ _ _ hgw_le _ _ _ _ => by exfalso;clear * - hgw_le hgw_ge2;omega)
     by_cases hc3a:NoDivIn (Bp+Cp) e1 u2∧NoDivIn (Bp+Cp) e2 v2
     · exact hcase3_IA e1 e2 u2 v2 rfl rfl hc3a.1 hc3a.2
     · by_cases hc3b:NoDivIn (Bp+Cp) e1 v2∧NoDivIn (Bp+Cp) e2 u2
       · exact hcase3_IA e1 e2 v2 u2 rfl (cons_swap _ _ _) hc3b.1 hc3b.2
       ·
         have hex_uv : ∃ uu vv,uu::ₘvv::ₘ0=u2::ₘv2::ₘ0∧e1 ∣ vv∧e2 ∣ vv ∧ ¬ e1 ∣ uu ∧ ¬ e2 ∣ uu:=by
           have h1_not_both : ¬ (e1 ∣ u2∧e1 ∣ v2):=fun ⟨h1,h2⟩ => hnd_uv e1 (mem_of_le h4_le (mem_cons_self _ _)) ⟨h1,h2⟩;have h2_not_both : ¬ (e2 ∣ u2∧e2 ∣ v2):=fun ⟨h1,h2⟩ => hnd_uv e2 (mem_of_le h4_le (mem_cons_of_mem (mem_cons_self _ _))) ⟨h1,h2⟩
           by_cases h1u:e1 ∣ u2
           · have h1nv : ¬ e1 ∣ v2:=fun h => h1_not_both ⟨h1u,h⟩
             have h2u:e2 ∣ u2:=by
               by_contra h2nu;exact hc3b ⟨nodiv_of_min_elem he1_min h1nv,nodiv_of_min_elem he2_min h2nu⟩
             exact ⟨v2,u2,cons_swap _ _ _,h1u,h2u,h1nv,fun h => h2_not_both ⟨h2u,h⟩⟩
           · have h2v:e2 ∣ v2:=by
               by_contra h2nv;exact hc3a ⟨nodiv_of_min_elem he1_min h1u,nodiv_of_min_elem he2_min h2nv⟩
             have h2nu : ¬ e2 ∣ u2:=fun h => h2_not_both ⟨h,h2v⟩
             have h1v:e1 ∣ v2:=by
               by_contra h1nv;exact hc3b ⟨nodiv_of_min_elem he1_min h1nv,nodiv_of_min_elem he2_min h2nu⟩
             exact ⟨u2,v2,rfl,h1v,h2v,h1u,h2nu⟩
         rcases hex_uv with ⟨uu,vv,huv_eq,he1_vv,he2_vv,he1_nuu,he2_nuu⟩
         have huu_bd:3≤ uu∧uu≤ gw:=by
           have:uu ∈ u2::ₘv2::ₘ0:=by rw [← huv_eq];exact mem_cons_self _ _
           rcases mem_cons.mp this with rfl | h2;exact hu2_bd;rw [mem_singleton.mp h2];exact hv2_bd
         have hvv_bd:3≤ vv∧vv≤ gw:=by
           have:vv ∈ u2::ₘv2::ₘ0:=by rw [← huv_eq];exact mem_cons_of_mem (mem_cons_self _ _)
           rcases mem_cons.mp this with rfl | h2;exact hu2_bd;rw [mem_singleton.mp h2];exact hv2_bd
         have hnd_uuvv:NoDivIn (Bp+Cp) uu vv:=fun g hg ⟨h1,h2⟩ => by
           have h12:(uu=u2∧vv=v2)∨(uu=v2∧vv=u2):=by
             have hm:uu ∈ u2::ₘv2::ₘ0:=by rw [← huv_eq];exact mem_cons_self _ _
             rcases mem_cons.mp hm with rfl | h'
             · left;refine ⟨rfl,?_⟩;exact _aU huv_eq
             · right;have h':=mem_singleton.mp h';subst h';refine ⟨rfl,?_⟩;exact _aU (huv_eq.trans (cons_swap _ _ _))
           rcases h12 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩;exact hnd_uv g hg ⟨h1,h2⟩;exact hnd_uv g hg ⟨h2,h1⟩
         by_cases hnd_uy:NoDivIn (Bp+Cp) uu y_min
         ·
           have hBp':Bp=(e1::ₘe2::ₘ0)+(uu::ₘ0)+(vv::ₘLbM):=by
             rw [hBp_eq,hp1B_eq,hp2B_eq,← huv_eq];simp only [← singleton_add];abel
           have hCp':Cp=0+(y_min::ₘ0)+Cp.erase y_min:=by
             rw [zero_add,cons_add,zero_add,cons_erase hym_Cp]
           refine hrun_IA (uu::ₘ0) (y_min::ₘ0) (vv::ₘLbM) (Cp.erase y_min) uu y_min hBp' hCp'
             (by simp) (by simp) hnd_uy ?_
           by_cases hge:p - 3≤ (vv::ₘLbM).card
           · rw [Nat.min_eq_left hge,Nat.sub_self];simp only [_f,List.take_zero,List.sum_nil];clear * - hgv4 hgvw;omega
           · have hlt:(vv::ₘLbM).card < p - 3:=by omega
             rw [Nat.min_eq_right (le_of_lt hlt)]
             have hBs':gw+(e1::ₘe2::ₘ0:Multiset ℕ).sum+(uu::ₘ0:Multiset ℕ).sum+(vv::ₘLbM).sum=d:=by
               have:=congrArg Multiset.sum (show B=gw::ₘ((e1::ₘe2::ₘ0)+(uu::ₘ0)+(vv::ₘLbM)) by rw [hB_eq,hBp'])
               rw [hB_sum,sum_cons,sum_add,sum_add] at this;clear * - this;omega
             have hCs':gv+(0:Multiset ℕ).sum+(y_min::ₘ0:Multiset ℕ).sum+(Cp.erase y_min).sum=d:=by
               have:=congrArg Multiset.sum (show C=gv::ₘ(0+(y_min::ₘ0)+Cp.erase y_min) by conv_lhs => rw [hC_eq,hCp'])
               rw [hC_sum,sum_cons,sum_add,sum_add] at this;clear * - this;omega
             have hct':(vv::ₘLbM).card+(Cp.erase y_min).card+6=p+q:=by
               have hb:=congrArg Multiset.card (show B=gw::ₘ((e1::ₘe2::ₘ0)+(uu::ₘ0)+(vv::ₘLbM)) by rw [hB_eq,hBp'])
               have hc:=congrArg Multiset.card (show C=gv::ₘ(0+(y_min::ₘ0)+Cp.erase y_min) by conv_lhs => rw [hC_eq,hCp'])
               simp only [card_cons,card_add,card_zero] at hb hc ⊢;clear * - hb hc hBC_pq;omega
             have havg':=_az hp4 hpq hBs' hCs' hct' hlt;simp only [sum_zero,sum_cons,add_zero] at havg' ⊢;clear * - havg' huu_bd he1_3 he2_3 hym_bd;omega
         ·
           have hex_g : ∃ g ∈ Bp+Cp,g ∣ uu∧g ∣ y_min:=by
             by_contra h;push Not at h;exact hnd_uy (fun g hg ⟨h1,h2⟩ => h g hg h1 h2)
           rcases hex_g with ⟨g,hg_M,hg_uu,hg_ym⟩;rcases _bw hM3 hg_M with ⟨g0,hg0_M,hg0_g,hg0_min⟩;have hg0_uu:g0 ∣ uu:=dvd_trans hg0_g hg_uu;have hg0_ym:g0 ∣ y_min:=dvd_trans hg0_g hg_ym;have hg0_3:3≤ g0:=hM3 g0 hg0_M;have hg0_ne_e1:g0≠ e1:=fun h => he1_nuu (h ▸ hg0_uu);have hg0_ne_e2:g0≠ e2:=fun h => he2_nuu (h ▸ hg0_uu);have hg0_nvv : ¬ g0 ∣ vv:=fun h => hnd_uuvv g0 hg0_M ⟨hg0_uu,h⟩;have hg0_ne_vv:g0≠ vv:=fun h => hg0_nvv (h ▸ dvd_refl _);have hnd_g0_vv:NoDivIn (Bp+Cp) g0 vv:=nodiv_of_min_elem hg0_min hg0_nvv;have hnd_e1_g0 : ¬ e1 ∣ g0:=fun h => he1_nuu (dvd_trans h hg0_uu);have hnd_g0_e1 : ¬ g0 ∣ e1:=fun h => hg0_ne_e1 (he1_min g0 hg0_M h)
           have hsum_g0:g0+e1+2≤ y_min:=div_pair_sum_add_two_le hg0_3 he1_3 (by clear * - hym_bd;omega) hg0_ym he1_ym hnd_g0_e1 hnd_e1_g0
           have hg0_lt_ym:g0 < y_min:=by clear * - hsum_g0 he1_3;omega
           have hg0_notCp:g0 ∉ Cp:=fun h => by have:=hym_min g0 (hT_eq.symm ▸ h);clear * - this hg0_lt_ym;omega
           have hg0_Bp:g0 ∈ Bp:=(mem_add.mp hg0_M).resolve_right hg0_notCp

           have hg0_ne_uu:g0≠ uu:=fun h => by
             subst h;rw [hp2B_eq,← huv_eq,hp2C0] at havgL;simp only [sum_cons,sum_zero,add_zero] at havgL;clear * - havgL hL_ok hsum_g0 hym_bd hvv_bd he1_3 he2_3;omega

           have hg0_Lb:g0 ∈ LbM:=by
             rw [hBp_eq,hp1B_eq,hp2B_eq,← huv_eq] at hg0_Bp;rcases mem_add.mp hg0_Bp with h12 | hLb
             · rcases mem_add.mp h12 with h1 | h2
               · rcases mem_cons.mp h1 with rfl | h1';exact absurd rfl hg0_ne_e1;exact absurd (mem_singleton.mp h1') hg0_ne_e2
               · rcases mem_cons.mp h2 with rfl | h2';exact absurd rfl hg0_ne_uu;exact absurd (mem_singleton.mp h2') hg0_ne_vv
             · exact hLb
           have hBp':Bp=(e1::ₘe2::ₘ0)+(g0::ₘvv::ₘ0)+(uu::ₘLbM.erase g0):=by
             conv_lhs => rw [hBp_eq,hp1B_eq,hp2B_eq,← huv_eq,← cons_erase hg0_Lb]
             simp only [← singleton_add];abel
           have hCp':Cp=0+0+LcM:=by rw [hCp_eq,hp1C0,hp2C0]
           have hLb'_card:(uu::ₘLbM.erase g0).card=LbM.card:=by
             rw [card_cons,card_erase_of_mem hg0_Lb,Nat.pred_eq_sub_one];have:=card_pos.mpr (_s hg0_Lb);omega
           refine hrun_IA (g0::ₘvv::ₘ0) 0 (uu::ₘLbM.erase g0) LcM g0 vv hBp' hCp' (by simp) (by simp) hnd_g0_vv ?_
           have hlt':(uu::ₘLbM.erase g0).card < p - 3:=by rw [hLb'_card];exact hLb_lt
           rw [Nat.min_eq_right (le_of_lt hlt')]
           have hBs':gw+(e1::ₘe2::ₘ0:Multiset ℕ).sum+(g0::ₘvv::ₘ0:Multiset ℕ).sum+(uu::ₘLbM.erase g0).sum=d:=by
             have:=congrArg Multiset.sum (show B=gw::ₘ((e1::ₘe2::ₘ0)+(g0::ₘvv::ₘ0)+(uu::ₘLbM.erase g0)) by rw [hB_eq,hBp'])
             rw [hB_sum,sum_cons,sum_add,sum_add] at this;clear * - this;omega
           have hCs':gv+(0:Multiset ℕ).sum+(0:Multiset ℕ).sum+LcM.sum=d:=by
             rw [hp2C0] at hCs;exact hCs
           have havg':=_az hp4 hpq hBs' hCs' (by rw [hLb'_card];exact hcard_tot) hlt'
           simp only [sum_zero,sum_cons,add_zero] at havg' ⊢;clear * - havg' hsum_g0 hym_bd hvv_bd he1_3 he2_3;omega

private lemma proof_H1 :
   root_H1:=by
 intro d p q s w v a b c d_el h1 h2 a0 B C hv4 hvw hp4 hpq hpq_s hB_sum hC_sum hC_gcd
   hB4 hC4 hBC_pq hB3 hC3 hwB hwmax hvC hvmax h2nd hnd_ab hnd_cd hnd_h ha0 hcovB hh_le
 set Bp:=B.erase w;set Cp:=C.erase v;have hB_eq:B=w::ₘBp:=(cons_erase hwB).symm;have hC_eq:C=v::ₘCp:=(cons_erase hvC).symm
 have hBp3:3≤ Bp.card:=by
   have:=congrArg Multiset.card hB_eq;rw [card_cons] at this;clear * - this hB4;omega
 have hCp3:3≤ Cp.card:=by
   have:=congrArg Multiset.card hC_eq;rw [card_cons] at this;clear * - this hC4;omega
 have hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ w:=fun x hx => ⟨hB3 x (mem_of_mem_erase hx),hwmax x (mem_of_mem_erase hx)⟩;have hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ v:=fun y hy => ⟨hC3 y (mem_of_mem_erase hy),hvmax y (mem_of_mem_erase hy)⟩;change _p d p q s B C
 exact ch_H1__bQ hv4 hvw hp4 hpq hB_eq hC_eq hB_sum hC_sum hpq_s hBC_pq
   hBp3 hCp3 hB_bd hC_bd hC_gcd h2nd hnd_ab hnd_cd hnd_h ⟨a0,ha0,hcovB,hh_le⟩

private lemma ch_H3__bN {d p q s gw gv a b c d_el h1 h2 : ℕ} {B C Bp Cp:Multiset ℕ}
   (hgv4:4≤ gv) (hgv_lt:gv < gw) (hp4:4≤ p) (hpq:p≤ q)
   (hB_eq:B=gw::ₘBp) (hC_eq:C=gv::ₘCp)
   (hB_sum:B.sum=d) (hC_sum:C.sum=d) (hpq_s:p+q+s=d)
   (hBC_pq:B.card+C.card=p+q) (hBp3:3≤ Bp.card) (hCp3:3≤ Cp.card)
   (hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ gw) (hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ gv)
   (hB_gcd:B.gcd=1)
   (h2nd:a::ₘb::ₘc::ₘd_el::ₘ0≤ Bp+Cp)
   (hnd_ab:NoDivIn (Bp+Cp) a b) (hnd_cd:NoDivIn (Bp+Cp) c d_el)
   (hnd_h:NoDivIn (Bp+Cp) h1 h2)
   (hcov : ∃ c0 ∈ Cp,(∀ x ∈ Bp,∀ y ∈ Cp.erase c0,¬ NoDivIn (Bp+Cp) x y)∧h1::ₘh2::ₘ0≤ Cp.erase c0) :
   _p d p q s B C:=by

 have hM3 : ∀ x ∈ Bp+Cp,3≤ x:=fun x hx => by
   rcases mem_add.mp hx with h | h;exact (hB_bd x h).1;exact (hC_bd x h).1
 have hT_ex : ∃ (T_cov:Multiset ℕ) (x_min : ℕ),
     2≤ T_cov.card∧T_cov≤ Bp∧x_min ∈ T_cov∧(∀ x ∈ T_cov,x_min≤ x) ∧
     ¬ NoDivIn (Bp+Cp) h1 x_min ∧ ¬ NoDivIn (Bp+Cp) h2 x_min ∧
     (∃ c0 ∈ Cp,(∀ x ∈ Bp,∀ y ∈ Cp.erase c0,¬ NoDivIn (Bp+Cp) x y)∧T_cov=Bp):=by
   rcases hcov with ⟨c0,hc0_Cp,hcovC,hh_le⟩
   set L:=Bp.sort (· ≤ ·)
   have hpos:0 < L.length:=by rw [length_sort];clear * - hBp3;omega
   set xm:=L[0]'hpos
   have hxm_in:xm ∈ Bp:=by rw [← sort_eq Bp (· ≤ ·)];exact mem_coe.mpr (getElem_mem hpos)
   have hxm_min : ∀ x ∈ Bp,xm≤ x:=fun x hx => by
     rcases List.mem_iff_getElem.mp ((mem_sort (· ≤ ·)).mpr hx) with ⟨i,hi,rfl⟩
     exact _y (pairwise_sort Bp (· ≤ ·)) (Nat.zero_le i) hi
   exact ⟨Bp,xm,by clear * - hBp3;omega,le_rfl,hxm_in,hxm_min,
     fun hnd => hcovC xm hxm_in h1 (mem_of_le hh_le (mem_cons_self _ _)) (fun g hg ⟨h1,h2⟩ => hnd g hg ⟨h2,h1⟩),
     fun hnd => hcovC xm hxm_in h2 (mem_of_le hh_le (mem_cons_of_mem (mem_cons_self _ _))) (fun g hg ⟨h1,h2⟩ => hnd g hg ⟨h2,h1⟩),
     ⟨c0,hc0_Cp,hcovC,rfl⟩⟩
 rcases hT_ex with ⟨T_cov,x_min,hT2,hT_le_Bp,hxm_T,hxm_min,hsh1,hsh2,hTcov_cases⟩;have hxm_Bp:x_min ∈ Bp:=mem_of_le hT_le_Bp hxm_T;have hxm_bd:3≤ x_min∧x_min≤ gw:=hB_bd x_min hxm_Bp
 have hh1_le_gv:h1≤ gv:=by
   rcases hcov with ⟨_,_,_,hle⟩;exact (hC_bd h1 (mem_of_mem_erase (mem_of_le hle (mem_cons_self _ _)))).2
 have hh2_le_gv:h2≤ gv:=by
   rcases hcov with ⟨_,_,_,hle⟩;exact (hC_bd h2 (mem_of_mem_erase (mem_of_le hle (mem_cons_of_mem (mem_cons_self _ _))))).2
 rcases ch_H1__b1 hM3 h2nd hnd_ab hnd_cd (mem_add.mpr (Or.inl hxm_Bp))
   hnd_h hsh1 hsh2 with ⟨e1,e2,u2,v2,h4_le,hnd_e,hnd_uv,he12_ne,he1_xm,he2_xm,hsum_e,he1_min,he2_min,hdom⟩
 have he1_3:3≤ e1:=hM3 e1 (mem_of_le h4_le (mem_cons_self _ _));have he2_3:3≤ e2:=hM3 e2 (mem_of_le h4_le (mem_cons_of_mem (mem_cons_self _ _)))
 have he1_lt_xm:e1 < x_min:=by clear * - hsum_e he2_3;omega
 have he2_lt_xm:e2 < x_min:=by clear * - hsum_e he1_3;omega
 have he1_notT:e1 ∉ T_cov:=fun h => by have:=hxm_min e1 h;clear * - this he1_lt_xm;omega
 have he2_notT:e2 ∉ T_cov:=fun h => by have:=hxm_min e2 h;clear * - this he2_lt_xm;omega

 have he12_le_gv:e1≤ gv∧e2≤ gv:=by
   have hh1_pos:0 < h1:=by
     rcases hcov with ⟨_,_,_,hle⟩;have:=hM3 h1 (mem_add.mpr (Or.inr (mem_of_mem_erase (mem_of_le hle (mem_cons_self _ _)))));omega
   have hh2_pos:0 < h2:=by
     rcases hcov with ⟨_,_,_,hle⟩;have:=hM3 h2 (mem_add.mpr (Or.inr (mem_of_mem_erase (mem_of_le hle (mem_cons_of_mem (mem_cons_self _ _))))));omega
   rcases hdom with ⟨h1d,h2d⟩ | ⟨h1u,he2_v2,_⟩
   · exact ⟨le_trans (Nat.le_of_dvd hh1_pos h1d) hh1_le_gv,le_trans (Nat.le_of_dvd hh2_pos h2d) hh2_le_gv⟩
   · have he1_le:e1≤ gv:=by
       rcases h1u with ⟨hd,_⟩ | ⟨hd,_⟩
       · exact le_trans (Nat.le_of_dvd hh1_pos hd) hh1_le_gv
       · exact le_trans (Nat.le_of_dvd hh2_pos hd) hh2_le_gv
     refine ⟨he1_le,?_⟩
     by_contra hgt
     have he2_gt:gv < e2:=by omega
     have he2_notCp:e2 ∉ Cp:=fun h => by have:=(hC_bd e2 h).2;clear * - this he2_gt;omega
     have hv2_ge:e2≤ v2:=Nat.le_of_dvd (by have:=hM3 v2 (mem_of_le h4_le (mem_cons_of_mem (mem_cons_of_mem (mem_cons_of_mem (mem_cons_self _ _)))));omega) he2_v2
     have hv2_notCp:v2 ∉ Cp:=fun h => by have:=(hC_bd v2 h).2;clear * - this he2_gt hv2_ge;omega
     rcases hTcov_cases with ⟨_,_,_,hT_eq⟩;exact he2_notT (hT_eq.symm ▸ (mem_add.mp (mem_of_le h4_le (mem_cons_of_mem (mem_cons_self _ _)))).resolve_right he2_notCp)

 have he_le:e1::ₘe2::ₘ0≤ Bp+Cp:=le_trans (cons_le_cons e1 (cons_le_cons e2 (Multiset.zero_le _))) h4_le;rcases ch_H1__aB he_le with ⟨p1B,p1C,Br1,Cr1,hBp1,hCp1,hp1_eq⟩
 have huv_le:u2::ₘv2::ₘ0≤ Br1+Cr1:=by
   have h1:(p1B+p1C)+(u2::ₘv2::ₘ0)≤ (p1B+p1C)+(Br1+Cr1):=by
     rw [show (p1B+p1C)+(Br1+Cr1)=(p1B+Br1)+(p1C+Cr1) by abel,← hBp1,← hCp1,hp1_eq]
     simpa only [cons_add,zero_add] using h4_le
   exact (add_le_add_iff_left (p1B+p1C)).mp h1
 rcases ch_H1__aB huv_le with ⟨p2B,p2C,LbM,LcM,hBr1,hCr1,hp2_eq⟩
 have hBp_eq:Bp=p1B+p2B+LbM:=by rw [hBp1,hBr1,add_assoc]
 have hCp_eq:Cp=p1C+p2C+LcM:=by rw [hCp1,hCr1,add_assoc]
 have hp1_card:p1B.card+p1C.card=2:=by rw [← card_add,hp1_eq];simp
 have hp2_card:p2B.card+p2C.card=2:=by rw [← card_add,hp2_eq];simp
 have hcov_weak:(∃ a0 ∈ Bp,∀ x ∈ Bp.erase a0,∀ y ∈ Cp,¬ NoDivIn (Bp+Cp) x y) ∨
     (∃ c0 ∈ Cp,∀ x ∈ Bp,∀ y ∈ Cp.erase c0,¬ NoDivIn (Bp+Cp) x y):=by
   rcases hTcov_cases with ⟨c0,hc0,hcovC,_⟩;exact Or.inr ⟨c0,hc0,hcovC⟩

 have hB1_c1_of_xmin : ∀ (p2B' p2C' LbM' LcM':Multiset ℕ) (a1' b1' a2' b2' : ℕ),
     Bp=0+p2B'+LbM'→ Cp=(a1'::ₘb1'::ₘ0)+p2C'+LcM' →
     p2B'.card+p2C'.card=2→ a2'::ₘb2'::ₘ0≤ p2B'+p2C'→ NoDivIn (Bp+Cp) a2' b2' →
     (a1'+5≤ x_min∨b1'+5≤ x_min) →
     ∀ B1f B2f C1f C2f:Multiset ℕ,
       LbM'=B1f+B2f→ LcM'=C1f+C2f→ (0+B1f).card=1 →
       (∀ y ∈ (a1'::ₘb1'::ₘ0)+C1f,gv - 1≤ y)→ ((a1'::ₘb1'::ₘ0)+C1f).sum=(0+B1f).sum→ C2f≠ 0:=by
   intro p2B' p2C' LbM' LcM' a1' b1' a2' b2' hBp' hCp' hp2c' hp2le' hnd2' hxm_ge B1f B2f C1f C2f hLb_sp hLc_sp hB1c hC1_ge hbal hC2f0
   have hB1_c1:B1f.card=1:=by simpa using hB1c
   rcases card_eq_one.mp hB1_c1 with ⟨b0,hb0⟩;have ha1_ge:gv - 1≤ a1':=hC1_ge a1' (mem_add.mpr (Or.inl (mem_cons_self _ _)));have hb1_ge:gv - 1≤ b1':=hC1_ge b1' (mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_self _ _))))
   have hxmin_ge:gv+4≤ x_min:=by rcases hxm_ge with h | h <;> (clear * - h ha1_ge hb1_ge hgv4;omega)
   have hb0_ge:2 * (gv - 1)≤ b0:=by
     have h1:a1'+b1'≤ ((a1'::ₘb1'::ₘ0)+C1f).sum:=by rw [sum_add,sum_cons,sum_cons,sum_zero,add_zero];omega
     rw [hbal,zero_add,hb0,sum_singleton] at h1;clear * - h1 ha1_ge hb1_ge;omega
   have hb0_le_gw:b0≤ gw:=(hB_bd b0 (by rw [hBp',zero_add,hLb_sp,hb0];exact mem_add.mpr (Or.inr (mem_add.mpr (Or.inl (mem_singleton_self b0)))))).2
   have hB2_eq:p2B'+B2f=Bp.erase b0:=by
     have h1:Bp=b0::ₘ(p2B'+B2f):=by rw [hBp',zero_add,hLb_sp,hb0];simp only [← singleton_add];abel
     rw [h1,erase_cons_head]
   have hB2_c2:2≤ (p2B'+B2f).card:=by
     rw [hB2_eq,card_erase_of_mem (by rw [hBp',zero_add,hLb_sp,hb0];exact mem_add.mpr (Or.inr (mem_add.mpr (Or.inl (mem_singleton_self b0))))),Nat.pred_eq_sub_one];clear * - hBp3;omega
   have hB2_sum:x_min+3≤ (p2B'+B2f).sum:=by

     have hex_T : ∃ x ∈ p2B'+B2f,x_min≤ x:=by
       rcases hTcov_cases with ⟨_,_,_,hT_eq⟩
       rcases exists_mem_of_ne_zero (card_pos.mp (by omega:0 < (p2B'+B2f).card)) with ⟨x,hx⟩
       exact ⟨x,hx,hxm_min x (hT_eq.symm ▸ (by rw [hB2_eq] at hx;exact mem_of_mem_erase hx))⟩
     rcases hex_T with ⟨x1,hx1,hx1_ge⟩
     have hne_er:(p2B'+B2f).erase x1≠ 0:=by
       intro h0;have:=congrArg Multiset.card (cons_erase hx1).symm;rw [h0,card_cons,card_zero] at this;clear * - this hB2_c2;omega
     rcases exists_mem_of_ne_zero hne_er with ⟨x2,hx2⟩
     have hx2_3:3≤ x2:=(hB_bd x2 (by rw [hB2_eq] at hx2;exact mem_of_mem_erase (mem_of_mem_erase hx2))).1
     have hadd:=congrArg Multiset.sum (cons_erase hx1).symm;rw [sum_cons] at hadd;have h2le:=single_le_sum (fun _ _ => Nat.zero_le _) x2 hx2;clear * - hadd hx1_ge hx2_3 h2le;omega
   have hp2C'_sum:p2C'.sum≤ 2 * gv - 1:=by
     by_cases h2:p2C'.card=2
     · have hp2B'0:p2B'=0:=card_eq_zero.mp (by clear * - h2 hp2c';omega)
       rw [hp2B'0,zero_add] at hp2le'
       have hp2C'_eq:p2C'=a2'::ₘb2'::ₘ0:=(Multiset.eq_of_le_of_card_le hp2le' (by rw [h2];simp)).symm
       have ha2_le:a2'≤ gv:=(hC_bd a2' (by rw [hCp',hp2C'_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_cons_self _ _)))))).2
       have hb2_le:b2'≤ gv:=(hC_bd b2' (by rw [hCp',hp2C'_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_cons_of_mem (mem_cons_self _ _))))))).2
       have hab_ne:a2'≠ b2':=fun h => hnd2' a2' (mem_add.mpr (Or.inr (by rw [hCp',hp2C'_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_cons_self _ _))))))) ⟨dvd_refl _,h ▸ dvd_refl _⟩
       rw [hp2C'_eq];simp only [sum_cons,sum_zero,add_zero];clear * - ha2_le hb2_le hab_ne;omega
     · have hle1:p2C'.card≤ 1:=by clear * - h2 hp2c';omega
       rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
       · rw [card_eq_zero.mp h0,sum_zero];exact Nat.zero_le _
       · rcases card_eq_one.mp h1 with ⟨c2,hc2⟩;rw [hc2,sum_singleton]
         have:=(hC_bd c2 (by rw [hCp',hc2];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_singleton_self c2)))))).2
         clear * - this hgv4;omega
   have hbal2:(p2B'+B2f).sum+gw=(p2C'+C2f).sum+gv:=by
     have hb:=congrArg Multiset.sum (show B=gw::ₘ((0+B1f)+(p2B'+B2f)) by rw [hB_eq,hBp',hLb_sp];abel)
     have hc:=congrArg Multiset.sum (show C=gv::ₘ(((a1'::ₘb1'::ₘ0)+C1f)+(p2C'+C2f)) by rw [hC_eq,hCp',hLc_sp];abel)
     rw [hB_sum,sum_cons,sum_add] at hb;rw [hC_sum,sum_cons,sum_add] at hc;clear * - hb hc hbal;omega
   rw [hC2f0,add_zero] at hbal2;clear * - hbal2 hB2_sum hp2C'_sum hxmin_ge hb0_ge hb0_le_gw hgv4;omega

 rcases hTcov_cases with ⟨c0_cov,hc0_Cp,hcovC,hT_eq⟩
 ·
   have hp1B0:p1B=0:=Multiset.eq_zero_of_forall_notMem (fun x hx => by
     have hx_e:x ∈ e1::ₘe2::ₘ0:=by rw [← hp1_eq];exact mem_add.mpr (Or.inl hx)
     have hx_T:x ∈ T_cov:=hT_eq.symm ▸ (by rw [hBp1];exact mem_add.mpr (Or.inl hx))
     rcases mem_cons.mp hx_e with rfl | h2;exact he1_notT hx_T;rw [mem_singleton.mp h2] at hx_T;exact he2_notT hx_T)
   have hp1C_eq:p1C=e1::ₘe2::ₘ0:=by rw [hp1B0,zero_add] at hp1_eq;exact hp1_eq
   have hd_Bp : ∃ d_div ∈ Cp,(∀ x ∈ Bp,d_div ∣ x):=by
     have hsub:e1::ₘe2::ₘ0≤ Cp:=by rw [hCp1,hp1C_eq];exact le_add_right _ _
     by_cases h1:e1=c0_cov
     · have hne:e2≠ c0_cov:=by rwa [← h1,ne_comm]
       have he2_er:e2 ∈ Cp.erase c0_cov:=(mem_erase_of_ne hne).mpr (mem_of_le hsub (mem_cons_of_mem (mem_cons_self _ _)))
       exact ⟨e2,mem_of_mem_erase he2_er,fun x hx => by by_contra hnd;exact hcovC x hx e2 he2_er (fun g hg ⟨h1,h2⟩ => nodiv_of_min_elem he2_min hnd g hg ⟨h2,h1⟩)⟩
     · have he1_er:e1 ∈ Cp.erase c0_cov:=(mem_erase_of_ne h1).mpr (mem_of_le hsub (mem_cons_self _ _))
       exact ⟨e1,mem_of_mem_erase he1_er,fun x hx => by by_contra hnd;exact hcovC x hx e1 he1_er (fun g hg ⟨h1,h2⟩ => nodiv_of_min_elem he1_min hnd g hg ⟨h2,h1⟩)⟩
   rcases hd_Bp with ⟨d_div,hd_Cp,hd_allB⟩
   have hp2B_le1:p2B.card≤ 1:=by
     by_contra hgt;have h2:p2B.card=2:=by clear * - hgt hp2_card;omega
     have hp2C0:p2C=0:=card_eq_zero.mp (by clear * - h2 hp2_card;omega)
     rw [hp2C0,add_zero] at hp2_eq
     have hu_Bp:u2 ∈ Bp:=by rw [hBp_eq,hp1B0,zero_add,hp2_eq];exact mem_add.mpr (Or.inl (mem_cons_self _ _))
     have hv_Bp:v2 ∈ Bp:=by rw [hBp_eq,hp1B0,zero_add,hp2_eq];exact mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_self _ _)))
     exact hnd_uv d_div (mem_add.mpr (Or.inr hd_Cp)) ⟨hd_allB u2 hu_Bp,hd_allB v2 hv_Bp⟩
   have hcard_tot:LbM.card+LcM.card+6=p+q:=by
     have hb:=congrArg Multiset.card (show B=gw::ₘ(p1B+p2B+LbM) by rw [hB_eq,hBp_eq])
     have hc:=congrArg Multiset.card (show C=gv::ₘ(p1C+p2C+LcM) by rw [hC_eq,hCp_eq])
     simp only [card_cons,card_add] at hb hc;clear * - hb hc hBC_pq hp1_card hp2_card;omega
   have hBs:gw+p1B.sum+p2B.sum+LbM.sum=d:=by
     have:=congrArg Multiset.sum (show B=gw::ₘ(p1B+p2B+LbM) by rw [hB_eq,hBp_eq])
     rw [hB_sum,sum_cons,sum_add,sum_add] at this;clear * - this;omega
   have hCs:gv+p1C.sum+p2C.sum+LcM.sum=d:=by
     have:=congrArg Multiset.sum (show C=gv::ₘ(p1C+p2C+LcM) by rw [hC_eq,hCp_eq])
     rw [hC_sum,sum_cons,sum_add,sum_add] at this;clear * - this;omega
   have hp1Cs:p1C.sum=e1+e2:=by rw [hp1C_eq];simp
   have hp1Bs:p1B.sum=0:=by rw [hp1B0,sum_zero]

   have hL_hi:(p1C.sum+_f (LcM.sort (· ≤ ·)) (p - 3 - min (p - 3) LbM.card) : ℤ) -
       (p1B.sum+_d (LbM.sort (· ≤ ·)) (min (p - 3) LbM.card) : ℤ)≤ (gw : ℤ) - 2:=by
     rw [hp1Cs,hp1Bs]
     by_cases hLb_ge:p - 3≤ LbM.card
     · rw [Nat.min_eq_left hLb_ge,Nat.sub_self];simp only [_f,List.take_zero,List.sum_nil]
       have hmx_ge:x_min≤ _d (LbM.sort (· ≤ ·)) (p - 3):=by
         rcases exists_mem_of_ne_zero (card_pos.mp (by clear * - hLb_ge hp4;omega:0 < LbM.card)) with ⟨x0,hx0⟩
         have h1:x0≤ _d (LbM.sort (· ≤ ·)) (p - 3):=le_trans (_bH hx0) (_bn _ (by clear * - hp4;omega))
         have hge:=hxm_min x0 (hT_eq.symm ▸ (by rw [hBp_eq];exact mem_add.mpr (Or.inr hx0)))
         clear * - h1 hge;omega
       clear * - hmx_ge hsum_e hgv4 hgv_lt;omega
     · have hLb_lt:LbM.card < p - 3:=by omega
       rw [Nat.min_eq_right (le_of_lt hLb_lt)];have havg:=_az hp4 hpq hBs hCs hcard_tot hLb_lt;rw [hp1Cs,hp1Bs] at havg
       have hLb_c2:2≤ LbM.card:=by
         have hc:=congrArg Multiset.card hBp_eq;rw [hp1B0,zero_add,card_add] at hc;clear * - hc hBp3 hp2B_le1;omega
       have hLb_sum:2 * x_min≤ LbM.sum:=by
         have h1:=Multiset.card_nsmul_le_sum (s:=LbM) (a:=x_min) (fun x hx => hxm_min x (hT_eq.symm ▸ (by rw [hBp_eq];exact mem_add.mpr (Or.inr hx))))
         rw [smul_eq_mul] at h1;exact le_trans (Nat.mul_le_mul_right x_min hLb_c2) h1
       have hp2B_sum:p2B.sum≤ gw:=by
         rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp2B_le1 with h0 | h1
         · rw [card_eq_zero.mp h0,sum_zero];exact Nat.zero_le _
         · rcases card_eq_one.mp h1 with ⟨b2,hb2⟩
           rw [hb2,sum_singleton];exact (hB_bd b2 (by rw [hBp_eq,hb2];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_singleton_self b2)))))).2
       have hp2C_sum:3≤ p2C.sum:=by
         have h1:1≤ p2C.card:=by clear * - hp2_card hp2B_le1;omega
         rcases exists_mem_of_ne_zero (card_pos.mp h1) with ⟨c2,hc2⟩
         exact le_trans (hC_bd c2 (by rw [hCp_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr hc2))))).1
           (single_le_sum (fun _ _ => Nat.zero_le _) c2 hc2)
       clear * - havg hLb_sum hp2B_sum hp2C_sum hsum_e hgv4 hgv_lt he1_3 he2_3;omega
   have hU_lo : -((gv : ℤ) - 2)≤ (p1C.sum+_d (LcM.sort (· ≤ ·)) (p - 3 - (p - 3 - min (p - 3) LcM.card)) : ℤ) -
       (p1B.sum+_f (LbM.sort (· ≤ ·)) (p - 3 - min (p - 3) LcM.card) : ℤ):=by
     rw [hp1Cs,hp1Bs]
     by_cases hLc_ge:p - 3≤ LcM.card
     · rw [Nat.min_eq_left hLc_ge,Nat.sub_self,Nat.sub_zero];simp only [_f,List.take_zero,List.sum_nil];clear * - he1_3 he2_3 hgv4;omega
     · have hLc_lt:LcM.card < p - 3:=by omega
       rw [Nat.min_eq_right (le_of_lt hLc_lt),show p - 3 - (p - 3 - LcM.card)=LcM.card by clear * - hLc_lt;omega]
       have havg:=_bQ hp4 hpq hBs hCs hcard_tot hLc_lt;rw [hp1Cs,hp1Bs] at havg
       have hp2C_sum:p2C.sum≤ 2 * gv - 1:=by
         by_cases h2:p2C.card=2
         · have hp2B0:p2B=0:=card_eq_zero.mp (by clear * - h2 hp2_card;omega)
           rw [hp2B0,zero_add] at hp2_eq
           have hu_le:u2≤ gv:=(hC_bd u2 (by rw [hCp_eq,hp2_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_cons_self _ _)))))).2
           have hv_le:v2≤ gv:=(hC_bd v2 (by rw [hCp_eq,hp2_eq];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_cons_of_mem (mem_cons_self _ _))))))).2
           have huv_ne:u2≠ v2:=fun h => hnd_uv u2 (mem_of_le h4_le (mem_cons_of_mem (mem_cons_of_mem (mem_cons_self _ _)))) ⟨dvd_refl _,h ▸ dvd_refl _⟩;rw [hp2_eq];simp only [sum_cons,sum_zero,add_zero];clear * - hu_le hv_le huv_ne;omega
         · have hle1:p2C.card≤ 1:=by clear * - h2 hp2_card;omega
           rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
           · rw [card_eq_zero.mp h0,sum_zero];exact Nat.zero_le _
           · rcases card_eq_one.mp h1 with ⟨c2,hc2⟩;rw [hc2,sum_singleton]
             have:=(hC_bd c2 (by rw [hCp_eq,hc2];exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_singleton_self c2)))))).2
             clear * - this hgv4;omega
       clear * - havg hp2C_sum he1_3 he2_3 hgv_lt hgv4;omega
   refine sl_H4_H1__cb hgv4 hgv_lt hp4 hpq hB_eq hC_eq hBp_eq hCp_eq hB_sum hC_sum hpq_s hBC_pq hBp3
     hB_bd hC_bd hp1_card hp2_card (by rw [hp1_eq]) hnd_e (by rw [hp2_eq]) hnd_uv hcov_weak
     (by
       rw [hp1B0,hp1C_eq]
       exact hB1_c1_of_xmin p2B p2C LbM LcM e1 e2 u2 v2 (by rw [← hp1B0];exact hBp_eq)
         (by rw [← hp1C_eq];exact hCp_eq) hp2_card (by rw [hp2_eq]) hnd_uv (Or.inl (by clear * - hsum_e he2_3;omega)))
     hL_hi hU_lo ?_
   intro k hk1 hk2 hgw_le hL_ge hU_le hLf hUf
   refine _bN hgv4 (le_of_lt hgv_lt) hgw_le hp4 hpq (Or.inl rfl) hB_eq hC_eq hBp_eq hCp_eq
     hB_sum hC_sum hpq_s hBC_pq hBp3 hB_bd hC_bd hp1_card hp2_card (by rw [hp1_eq]) hnd_e (by rw [hp2_eq]) hnd_uv
     hk1 hk2 hL_ge hU_le hLf hUf ?_ ?_
   · right
     refine ⟨c0_cov,hc0_Cp,hcovC,?_,fun h0 => by omega,fun h0 => by omega,fun h0 => by omega⟩

     intro hLc1 hLc_all _
     have hr_eq1:p - 3 - k=1:=by
       have h1:=lt_of_lt_of_le hk2 (Nat.min_le_left _ _);clear * - h1 hk1 hLc1;omega
     have hmsC:_f (LcM.sort (· ≤ ·)) (p - 3 - k)=gv:=by
       rw [hr_eq1];have:=_N (L:=LcM.sort (· ≤ ·)) (k:=1) (fun y hy => hLc_all y (by rw [← sort_eq LcM (· ≤ ·)];exact mem_coe.mpr hy))
         (by rw [length_sort,hLc1]);simpa using this
     have hk0:k=0:=by
       by_contra hne;have hk_ge1:1≤ k:=by omega
       have hmxB_ge:x_min≤ _d (LbM.sort (· ≤ ·)) k:=by
         have hk_lt_Lb:k < LbM.card:=lt_of_lt_of_le hk2 (Nat.min_le_right _ _)
         have hpos:0 < (LbM.sort (· ≤ ·)).length:=by rw [length_sort];omega
         have hmem:(LbM.sort (· ≤ ·))[0]'hpos ∈ Bp:=by rw [hBp_eq];exact mem_add.mpr (Or.inr ((mem_sort (· ≤ ·)).mp (getElem_mem hpos)))
         have hms1:_f (LbM.sort (· ≤ ·)) 1=(LbM.sort (· ≤ ·))[0]'hpos:=by
           exact sl_H2_H2__bQ hpos
         have h1:=le_trans (_ab (pairwise_sort LbM (· ≤ ·)) (by rw [length_sort];omega)) (_bn _ hk_ge1)
         have hge:=hxm_min _ (hT_eq.symm ▸ hmem);clear * - h1 hms1 hge;omega
       rw [hp1Cs,hp1Bs,hmsC] at hL_ge;clear * - hL_ge hmxB_ge hsum_e hgv_lt;omega
     rw [hk0,hp1Cs,hp1Bs] at hU_le
     have hr1_0:p - 3 - (0+1)=0:=by clear * - hr_eq1 hk0;omega
     rw [hr1_0] at hU_le;simp only [_d,Nat.sub_zero,List.drop_length,List.sum_nil,zero_add] at hU_le
     have hmsB1_le:_f (LbM.sort (· ≤ ·)) 1≤ gw:=by
       have hpos:0 < (LbM.sort (· ≤ ·)).length:=by rw [length_sort];have:=lt_of_lt_of_le hk2 (Nat.min_le_right _ _);omega
       have hms1:_f (LbM.sort (· ≤ ·)) 1=(LbM.sort (· ≤ ·))[0]'hpos:=by
         exact sl_H2_H2__bQ hpos
       have hbd:=(hB_bd ((LbM.sort (· ≤ ·))[0]'hpos) (by rw [hBp_eq];exact mem_add.mpr (Or.inr ((mem_sort (· ≤ ·)).mp (getElem_mem hpos))))).2
       clear * - hms1 hbd;omega
     clear * - hU_le hmsB1_le he1_3 he2_3 hgw_le;omega
   · right;refine ⟨hgv_lt,hp1B0,fun hgw1 hLb_all hLc_all hL_eq => ?_⟩

     exfalso
     have hr_le:p - 3 - k≤ LcM.card:=by clear * - hk1;omega
     have hk_lt_Lb:k < LbM.card:=lt_of_lt_of_le hk2 (Nat.min_le_right _ _)
     have hms:_f (LcM.sort (· ≤ ·)) (p - 3 - k)=(p - 3 - k) * gv :=
       _N (fun y hy => hLc_all y (by rw [← sort_eq LcM (· ≤ ·)];exact mem_coe.mpr hy))
         (by rw [length_sort];exact hr_le)
     have hmx:_d (LbM.sort (· ≤ ·)) k=k * gv :=
       _M (fun x hx => hLb_all x (by rw [← sort_eq LbM (· ≤ ·)];exact mem_coe.mpr hx))
         (by rw [length_sort];clear * - hk_lt_Lb;omega)
     rw [hp1Cs,hp1Bs,hms,hmx] at hL_eq
     have hd:(gv : ℤ) ∣ ((e1+e2 : ℕ) - 1 : ℤ):=by
       refine ⟨(k : ℤ)+1 - ((p - 3 - k : ℕ) : ℤ),?_⟩;push_cast at hL_eq ⊢;linarith
     have hdN:gv ∣ (e1+e2 - 1):=Int.ofNat_dvd.mp (by rw [Nat.cast_sub (by clear * - he1_3 he2_3;omega),Nat.cast_one];exact hd)
     have hle:=Nat.le_of_dvd (by clear * - he1_3 he2_3;omega) hdN
     clear * - hle hsum_e hxm_bd hgw1;omega

private lemma proof_H3 :
   root_H3:=by
 intro d p q s w v a b c d_el h1 h2 c0 B C hv4 hlt hp4 hpq hpq_s hB_sum hC_sum hB_gcd
   hB4 hC4 hBC_pq hB3 hC3 hwB hwmax hvC hvmax h2nd hnd_ab hnd_cd hnd_h hc0 hcovC hh_le
 set Bp:=B.erase w;set Cp:=C.erase v;have hB_eq:B=w::ₘBp:=(cons_erase hwB).symm;have hC_eq:C=v::ₘCp:=(cons_erase hvC).symm
 have hBp3:3≤ Bp.card:=by
   have:=congrArg Multiset.card hB_eq;rw [card_cons] at this;clear * - this hB4;omega
 have hCp3:3≤ Cp.card:=by
   have:=congrArg Multiset.card hC_eq;rw [card_cons] at this;clear * - this hC4;omega
 have hB_bd : ∀ x ∈ Bp,3≤ x∧x≤ w:=fun x hx => ⟨hB3 x (mem_of_mem_erase hx),hwmax x (mem_of_mem_erase hx)⟩;have hC_bd : ∀ y ∈ Cp,3≤ y∧y≤ v:=fun y hy => ⟨hC3 y (mem_of_mem_erase hy),hvmax y (mem_of_mem_erase hy)⟩;change _p d p q s B C
 exact ch_H3__bN hv4 hlt hp4 hpq hB_eq hC_eq hB_sum hC_sum hpq_s hBC_pq
   hBp3 hCp3 hB_bd hC_bd hB_gcd h2nd hnd_ab hnd_cd hnd_h ⟨c0,hc0,hcovC,hh_le⟩

private lemma root_main :
    root_H1 → root_H2 → root_H3 → root_H4 →
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4 d p q s w v B C hv4 hvw hp4 hpq hpq_s hB_sum hC_sum hB_gcd hC_gcd
    hB4 hC4 hBC_pq hB3 hC3 hwB hwmax hvC hvmax _hm1 hnc h2nd_ex
  rcases h2nd_ex with ⟨a, b, c, d_el, h2nd, hnd_ab, hnd_cd⟩
  set Bp := B.erase w; set Cp := C.erase v
  have hBp_pos : 0 < Bp.card := by
    have := Multiset.card_erase_add_one hwB; dsimp [Bp]; clear * - this hB4; omega
  have hcover : (∃ a0 ∈ Bp, ∀ x ∈ Bp.erase a0, ∀ y ∈ Cp, ¬ (∀ g ∈ Bp + Cp, ¬ (g ∣ x ∧ g ∣ y))) ∨
      (∃ c0 ∈ Cp, ∀ x ∈ Bp, ∀ y ∈ Cp.erase c0, ¬ (∀ g ∈ Bp + Cp, ¬ (g ∣ x ∧ g ∣ y))) := by
    rcases bipartite_2matching_or_cover (A := Bp) (B := Cp) (fun x y => ∀ g ∈ Bp + Cp, ¬ (g ∣ x ∧ g ∣ y)) with
      h2m | ⟨a0, A_rem, hBp_a, hcov⟩ | ⟨c0, B_rem, hCp_c, hcov⟩ | hnone
    · exact absurd h2m hnc
    · refine Or.inl ⟨a0, by rw [hBp_a]; exact Multiset.mem_cons_self _ _, fun x hx y hy => ?_⟩
      rw [hBp_a, Multiset.erase_cons_head] at hx; exact hcov x hx y hy
    · refine Or.inr ⟨c0, by rw [hCp_c]; exact Multiset.mem_cons_self _ _, fun x hx y hy => ?_⟩
      rw [hCp_c, Multiset.erase_cons_head] at hy; exact hcov x hx y hy
    · rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hBp_pos) with ⟨a0, ha0⟩
      exact Or.inl ⟨a0, ha0, fun x hx y hy => hnone x (Multiset.mem_of_mem_erase hx) y hy⟩
  have hab_le : a ::ₘ b ::ₘ 0 ≤ Bp + Cp :=
    le_trans (Multiset.cons_le_cons a (Multiset.cons_le_cons b (Multiset.zero_le _))) h2nd
  rcases multiset_split_pair_of_le_add hab_le with ⟨p1B, p1C, Br1, Cr1, hBp1, hCp1, hp1_eq⟩
  have hcd_le : c ::ₘ d_el ::ₘ 0 ≤ Br1 + Cr1 := by
    have h1' : (p1B + p1C) + (c ::ₘ d_el ::ₘ 0) ≤ (p1B + p1C) + (Br1 + Cr1) := by
      rw [show (p1B + p1C) + (Br1 + Cr1) = (p1B + Br1) + (p1C + Cr1) by abel, ← hBp1, ← hCp1, hp1_eq]
      simpa only [Multiset.cons_add, zero_add] using h2nd
    exact (add_le_add_iff_left (p1B + p1C)).mp h1'
  rcases multiset_split_pair_of_le_add hcd_le with ⟨p2B, p2C, LbM, LcM, hBr1, hCr1, hp2_eq⟩
  have hBp_eq : Bp = p1B + p2B + LbM := by rw [hBp1, hBr1, add_assoc]
  have hCp_eq : Cp = p1C + p2C + LcM := by rw [hCp1, hCr1, add_assoc]
  have hp1_card : p1B.card + p1C.card = 2 := by rw [← Multiset.card_add, hp1_eq]; simp
  have hp2_card : p2B.card + p2C.card = 2 := by rw [← Multiset.card_add, hp2_eq]; simp
  rcases hcover with ⟨a0, ha0_Bp, hcovB⟩ | ⟨c0, hc0_Cp, hcovC⟩
  · by_cases h1B : a ::ₘ b ::ₘ 0 ≤ Bp.erase a0
    · exact h1 d p q s w v a b c d_el a b a0 B C hv4 hvw hp4 hpq hpq_s hB_sum hC_sum hC_gcd
        hB4 hC4 hBC_pq hB3 hC3 hwB hwmax hvC hvmax h2nd hnd_ab hnd_cd hnd_ab ha0_Bp hcovB h1B
    · by_cases h2B : c ::ₘ d_el ::ₘ 0 ≤ Bp.erase a0
      · exact h1 d p q s w v a b c d_el c d_el a0 B C hv4 hvw hp4 hpq hpq_s hB_sum hC_sum hC_gcd
          hB4 hC4 hBC_pq hB3 hC3 hwB hwmax hvC hvmax h2nd hnd_ab hnd_cd hnd_cd ha0_Bp hcovB h2B
      · by_cases h1C : a ::ₘ b ::ₘ 0 ≤ Cp
        · rcases eq_or_lt_of_le hvw with rfl | hlt
          · exact realizable_swap_bc (h2 d p q s v v a b c d_el a b a0 C B hv4 le_rfl hp4 hpq hpq_s
              hC_sum hB_sum hB_gcd hC4 hB4 (by omega) hC3 hB3 hvC hvmax hwB hwmax
              (by rwa [add_comm]) (fun g hg => hnd_ab g (by rwa [add_comm]))
              (fun g hg => hnd_cd g (by rwa [add_comm])) (fun g hg => hnd_ab g (by rwa [add_comm]))
              ha0_Bp (fun x hx y hy hnd => hcovB y hy x hx (fun g hg ⟨hg1, hg2⟩ => hnd g (by rwa [add_comm]) ⟨hg2, hg1⟩)) h1C)
          · exact h4 d p q s w v a b c d_el a b a0 B C hv4 hlt hp4 hpq hpq_s hB_sum hC_sum hB_gcd
              hB4 hC4 hBC_pq hB3 hC3 hwB hwmax hvC hvmax h2nd hnd_ab hnd_cd hnd_ab ha0_Bp hcovB h1C
        · by_cases h2C : c ::ₘ d_el ::ₘ 0 ≤ Cp
          · rcases eq_or_lt_of_le hvw with rfl | hlt
            · exact realizable_swap_bc (h2 d p q s v v a b c d_el c d_el a0 C B hv4 le_rfl hp4 hpq hpq_s
                hC_sum hB_sum hB_gcd hC4 hB4 (by omega) hC3 hB3 hvC hvmax hwB hwmax
                (by rwa [add_comm]) (fun g hg => hnd_ab g (by rwa [add_comm]))
                (fun g hg => hnd_cd g (by rwa [add_comm])) (fun g hg => hnd_cd g (by rwa [add_comm]))
                ha0_Bp (fun x hx y hy hnd => hcovB y hy x hx (fun g hg ⟨hg1, hg2⟩ => hnd g (by rwa [add_comm]) ⟨hg2, hg1⟩)) h2C)
            · exact h4 d p q s w v a b c d_el c d_el a0 B C hv4 hlt hp4 hpq hpq_s hB_sum hC_sum hB_gcd
                hB4 hC4 hBC_pq hB3 hC3 hwB hwmax hvC hvmax h2nd hnd_ab hnd_cd hnd_cd ha0_Bp hcovB h2C
          · exfalso
            have hp1B_ne : p1B ≠ 0 := fun h0 => h1C (by rw [h0, zero_add] at hp1_eq; rw [hCp1, hp1_eq]; exact Multiset.le_add_right _ _)
            have hp2B_ne : p2B ≠ 0 := fun h0 => h2C (by rw [h0, zero_add] at hp2_eq; rw [hCp_eq, hp2_eq]; exact le_trans (Multiset.le_add_left _ _) (Multiset.le_add_right _ _))
            have ha0_in_p1 : a0 ∈ p1B := by
              by_contra hnot
              have hp1B_le : p1B ≤ Bp.erase a0 := by
                rw [hBp_eq, Multiset.le_iff_count]; intro z
                by_cases hz : z = a0
                · subst hz; rw [Multiset.count_eq_zero.mpr hnot]; exact Nat.zero_le _
                · rw [Multiset.count_erase_of_ne hz, Multiset.count_add, Multiset.count_add]; omega
              by_cases hc : p1C = 0
              · rw [hc, add_zero] at hp1_eq; exact h1B (hp1_eq ▸ hp1B_le)
              · rcases Multiset.exists_mem_of_ne_zero hp1B_ne with ⟨x, hx⟩
                rcases Multiset.exists_mem_of_ne_zero hc with ⟨y, hy⟩
                have hp1B1 : p1B = {x} := by
                  have h1' : p1B.card = 1 := by have ha1 := Multiset.card_pos.mpr hp1B_ne; have ha2 := Multiset.card_pos.mpr hc; clear * - ha1 ha2 hp1_card; omega
                  rcases Multiset.card_eq_one.mp h1' with ⟨x', hx'⟩; rw [hx'] at hx; rw [hx', Multiset.mem_singleton.mp hx]
                have hp1C1 : p1C = {y} := by
                  have h1' : p1C.card = 1 := by have ha1 := Multiset.card_pos.mpr hp1B_ne; have ha2 := Multiset.card_pos.mpr hc; clear * - ha1 ha2 hp1_card; omega
                  rcases Multiset.card_eq_one.mp h1' with ⟨y', hy'⟩; rw [hy'] at hy; rw [hy', Multiset.mem_singleton.mp hy]
                have hperm : x ::ₘ y ::ₘ 0 = a ::ₘ b ::ₘ 0 := by rw [← hp1_eq, hp1B1, hp1C1]; simp
                have hnd_xy : ∀ g ∈ Bp + Cp, ¬ (g ∣ x ∧ g ∣ y) := fun g hg ⟨h1', h2'⟩ => by
                  have hm : x ∈ a ::ₘ b ::ₘ 0 := by rw [← hperm]; exact Multiset.mem_cons_self _ _
                  rcases Multiset.mem_cons.mp hm with rfl | h'
                  · have hy' := multiset_pair_tail_eq hperm; subst hy'; exact hnd_ab g hg ⟨h1', h2'⟩
                  · have hx' := Multiset.mem_singleton.mp h'; subst hx'; have hy' := multiset_pair_tail_eq (hperm.trans (Multiset.cons_swap _ _ _)); subst hy'; exact hnd_ab g hg ⟨h2', h1'⟩
                exact hcovB x (Multiset.mem_of_le hp1B_le hx) y (by rw [hCp1]; exact Multiset.mem_add.mpr (Or.inl hy)) hnd_xy
            have hp2B_le : p2B ≤ Bp.erase a0 := by
              rw [hBp_eq, Multiset.erase_add_left_pos LbM (Multiset.mem_add.mpr (Or.inl ha0_in_p1)),
                Multiset.erase_add_left_pos p2B ha0_in_p1]
              exact le_trans (Multiset.le_add_left _ _) (Multiset.le_add_right _ _)
            by_cases hc : p2C = 0
            · rw [hc, add_zero] at hp2_eq; exact h2B (hp2_eq ▸ hp2B_le)
            · rcases Multiset.exists_mem_of_ne_zero hp2B_ne with ⟨x, hx⟩
              rcases Multiset.exists_mem_of_ne_zero hc with ⟨y, hy⟩
              have hp2B1 : p2B = {x} := by
                have h1' : p2B.card = 1 := by have ha1 := Multiset.card_pos.mpr hp2B_ne; have ha2 := Multiset.card_pos.mpr hc; clear * - ha1 ha2 hp2_card; omega
                rcases Multiset.card_eq_one.mp h1' with ⟨x', hx'⟩; rw [hx'] at hx; rw [hx', Multiset.mem_singleton.mp hx]
              have hp2C1 : p2C = {y} := by
                have h1' : p2C.card = 1 := by have ha1 := Multiset.card_pos.mpr hp2B_ne; have ha2 := Multiset.card_pos.mpr hc; clear * - ha1 ha2 hp2_card; omega
                rcases Multiset.card_eq_one.mp h1' with ⟨y', hy'⟩; rw [hy'] at hy; rw [hy', Multiset.mem_singleton.mp hy]
              have hperm : x ::ₘ y ::ₘ 0 = c ::ₘ d_el ::ₘ 0 := by rw [← hp2_eq, hp2B1, hp2C1]; simp
              have hnd_xy : ∀ g ∈ Bp + Cp, ¬ (g ∣ x ∧ g ∣ y) := fun g hg ⟨h1', h2'⟩ => by
                have hm : x ∈ c ::ₘ d_el ::ₘ 0 := by rw [← hperm]; exact Multiset.mem_cons_self _ _
                rcases Multiset.mem_cons.mp hm with rfl | h'
                · have hy' := multiset_pair_tail_eq hperm; subst hy'; exact hnd_cd g hg ⟨h1', h2'⟩
                · have hx' := Multiset.mem_singleton.mp h'; subst hx'; have hy' := multiset_pair_tail_eq (hperm.trans (Multiset.cons_swap _ _ _)); subst hy'; exact hnd_cd g hg ⟨h2', h1'⟩
              exact hcovB x (Multiset.mem_of_le hp2B_le hx) y (by rw [hCp_eq]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr hy)))) hnd_xy
  · by_cases h1B : a ::ₘ b ::ₘ 0 ≤ Bp
    · exact h2 d p q s w v a b c d_el a b c0 B C hv4 hvw hp4 hpq hpq_s hB_sum hC_sum hC_gcd
        hB4 hC4 hBC_pq hB3 hC3 hwB hwmax hvC hvmax h2nd hnd_ab hnd_cd hnd_ab hc0_Cp hcovC h1B
    · by_cases h2B : c ::ₘ d_el ::ₘ 0 ≤ Bp
      · exact h2 d p q s w v a b c d_el c d_el c0 B C hv4 hvw hp4 hpq hpq_s hB_sum hC_sum hC_gcd
          hB4 hC4 hBC_pq hB3 hC3 hwB hwmax hvC hvmax h2nd hnd_ab hnd_cd hnd_cd hc0_Cp hcovC h2B
      · by_cases h1C : a ::ₘ b ::ₘ 0 ≤ Cp.erase c0
        · rcases eq_or_lt_of_le hvw with rfl | hlt
          · exact realizable_swap_bc (h1 d p q s v v a b c d_el a b c0 C B hv4 le_rfl hp4 hpq hpq_s
              hC_sum hB_sum hB_gcd hC4 hB4 (by omega) hC3 hB3 hvC hvmax hwB hwmax
              (by rwa [add_comm]) (fun g hg => hnd_ab g (by rwa [add_comm]))
              (fun g hg => hnd_cd g (by rwa [add_comm])) (fun g hg => hnd_ab g (by rwa [add_comm]))
              hc0_Cp (fun x hx y hy hnd => hcovC y hy x hx (fun g hg ⟨hg1, hg2⟩ => hnd g (by rwa [add_comm]) ⟨hg2, hg1⟩)) h1C)
          · exact h3 d p q s w v a b c d_el a b c0 B C hv4 hlt hp4 hpq hpq_s hB_sum hC_sum hB_gcd
              hB4 hC4 hBC_pq hB3 hC3 hwB hwmax hvC hvmax h2nd hnd_ab hnd_cd hnd_ab hc0_Cp hcovC h1C
        · by_cases h2C : c ::ₘ d_el ::ₘ 0 ≤ Cp.erase c0
          · rcases eq_or_lt_of_le hvw with rfl | hlt
            · exact realizable_swap_bc (h1 d p q s v v a b c d_el c d_el c0 C B hv4 le_rfl hp4 hpq hpq_s
                hC_sum hB_sum hB_gcd hC4 hB4 (by omega) hC3 hB3 hvC hvmax hwB hwmax
                (by rwa [add_comm]) (fun g hg => hnd_ab g (by rwa [add_comm]))
                (fun g hg => hnd_cd g (by rwa [add_comm])) (fun g hg => hnd_cd g (by rwa [add_comm]))
                hc0_Cp (fun x hx y hy hnd => hcovC y hy x hx (fun g hg ⟨hg1, hg2⟩ => hnd g (by rwa [add_comm]) ⟨hg2, hg1⟩)) h2C)
            · exact h3 d p q s w v a b c d_el c d_el c0 B C hv4 hlt hp4 hpq hpq_s hB_sum hC_sum hB_gcd
                hB4 hC4 hBC_pq hB3 hC3 hwB hwmax hvC hvmax h2nd hnd_ab hnd_cd hnd_cd hc0_Cp hcovC h2C
          · exfalso
            have hp1C_ne : p1C ≠ 0 := fun h0 => h1B (by rw [h0, add_zero] at hp1_eq; rw [hBp1, hp1_eq]; exact Multiset.le_add_right _ _)
            have hp2C_ne : p2C ≠ 0 := fun h0 => h2B (by rw [h0, add_zero] at hp2_eq; rw [hBp_eq, hp2_eq]; exact le_trans (Multiset.le_add_left _ _) (Multiset.le_add_right _ _))
            have hc0_in_p1 : c0 ∈ p1C := by
              by_contra hnot
              have hp1C_le : p1C ≤ Cp.erase c0 := by
                rw [hCp_eq, Multiset.le_iff_count]; intro z
                by_cases hz : z = c0
                · subst hz; rw [Multiset.count_eq_zero.mpr hnot]; exact Nat.zero_le _
                · rw [Multiset.count_erase_of_ne hz, Multiset.count_add, Multiset.count_add]; omega
              by_cases hb : p1B = 0
              · rw [hb, zero_add] at hp1_eq; exact h1C (hp1_eq ▸ hp1C_le)
              · rcases Multiset.exists_mem_of_ne_zero hb with ⟨x, hx⟩
                rcases Multiset.exists_mem_of_ne_zero hp1C_ne with ⟨y, hy⟩
                have hp1B1 : p1B = {x} := by
                  have h1' : p1B.card = 1 := by have ha1 := Multiset.card_pos.mpr hb; have ha2 := Multiset.card_pos.mpr hp1C_ne; clear * - ha1 ha2 hp1_card; omega
                  rcases Multiset.card_eq_one.mp h1' with ⟨x', hx'⟩; rw [hx'] at hx; rw [hx', Multiset.mem_singleton.mp hx]
                have hp1C1 : p1C = {y} := by
                  have h1' : p1C.card = 1 := by have ha1 := Multiset.card_pos.mpr hb; have ha2 := Multiset.card_pos.mpr hp1C_ne; clear * - ha1 ha2 hp1_card; omega
                  rcases Multiset.card_eq_one.mp h1' with ⟨y', hy'⟩; rw [hy'] at hy; rw [hy', Multiset.mem_singleton.mp hy]
                have hperm : x ::ₘ y ::ₘ 0 = a ::ₘ b ::ₘ 0 := by rw [← hp1_eq, hp1B1, hp1C1]; simp
                have hnd_xy : ∀ g ∈ Bp + Cp, ¬ (g ∣ x ∧ g ∣ y) := fun g hg ⟨h1', h2'⟩ => by
                  have hm : x ∈ a ::ₘ b ::ₘ 0 := by rw [← hperm]; exact Multiset.mem_cons_self _ _
                  rcases Multiset.mem_cons.mp hm with rfl | h'
                  · have hy' := multiset_pair_tail_eq hperm; subst hy'; exact hnd_ab g hg ⟨h1', h2'⟩
                  · have hx' := Multiset.mem_singleton.mp h'; subst hx'; have hy' := multiset_pair_tail_eq (hperm.trans (Multiset.cons_swap _ _ _)); subst hy'; exact hnd_ab g hg ⟨h2', h1'⟩
                exact hcovC x (by rw [hBp1]; exact Multiset.mem_add.mpr (Or.inl hx)) y (Multiset.mem_of_le hp1C_le hy) hnd_xy
            have hp2C_le : p2C ≤ Cp.erase c0 := by
              rw [hCp_eq, Multiset.erase_add_left_pos LcM (Multiset.mem_add.mpr (Or.inl hc0_in_p1)),
                Multiset.erase_add_left_pos p2C hc0_in_p1]
              exact le_trans (Multiset.le_add_left _ _) (Multiset.le_add_right _ _)
            by_cases hb : p2B = 0
            · rw [hb, zero_add] at hp2_eq; exact h2C (hp2_eq ▸ hp2C_le)
            · rcases Multiset.exists_mem_of_ne_zero hb with ⟨x, hx⟩
              rcases Multiset.exists_mem_of_ne_zero hp2C_ne with ⟨y, hy⟩
              have hp2B1 : p2B = {x} := by
                have h1' : p2B.card = 1 := by have ha1 := Multiset.card_pos.mpr hb; have ha2 := Multiset.card_pos.mpr hp2C_ne; clear * - ha1 ha2 hp2_card; omega
                rcases Multiset.card_eq_one.mp h1' with ⟨x', hx'⟩; rw [hx'] at hx; rw [hx', Multiset.mem_singleton.mp hx]
              have hp2C1 : p2C = {y} := by
                have h1' : p2C.card = 1 := by have ha1 := Multiset.card_pos.mpr hb; have ha2 := Multiset.card_pos.mpr hp2C_ne; clear * - ha1 ha2 hp2_card; omega
                rcases Multiset.card_eq_one.mp h1' with ⟨y', hy'⟩; rw [hy'] at hy; rw [hy', Multiset.mem_singleton.mp hy]
              have hperm : x ::ₘ y ::ₘ 0 = c ::ₘ d_el ::ₘ 0 := by rw [← hp2_eq, hp2B1, hp2C1]; simp
              have hnd_xy : ∀ g ∈ Bp + Cp, ¬ (g ∣ x ∧ g ∣ y) := fun g hg ⟨h1', h2'⟩ => by
                have hm : x ∈ c ::ₘ d_el ::ₘ 0 := by rw [← hperm]; exact Multiset.mem_cons_self _ _
                rcases Multiset.mem_cons.mp hm with rfl | h'
                · have hy' := multiset_pair_tail_eq hperm; subst hy'; exact hnd_cd g hg ⟨h1', h2'⟩
                · have hx' := Multiset.mem_singleton.mp h'; subst hx'; have hy' := multiset_pair_tail_eq (hperm.trans (Multiset.cons_swap _ _ _)); subst hy'; exact hnd_cd g hg ⟨h2', h1'⟩
              exact hcovC x (by rw [hBp_eq]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr hx)))) y (Multiset.mem_of_le hp2C_le hy) hnd_xy

private lemma solution_impl : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1.H3 :=
  root_main proof_H1 proof_H2 proof_H3 proof_H4

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3

theorem OMA.solution : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1.H3 :=
  OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3.solution_impl
