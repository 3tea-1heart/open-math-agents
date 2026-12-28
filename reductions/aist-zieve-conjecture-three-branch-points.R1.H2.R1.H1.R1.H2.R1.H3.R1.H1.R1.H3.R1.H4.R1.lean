/-
Credit: @pokemonlover1234

Lossless 4-way terminal reduction of stratum H4 (`4 <= w`, `m = 1`, `4 <= p`, `2 not in B`, `2 not in C`)
of `aist-zieve-conjecture-three-branch-points`.

First deduces `3 <= x` for all `x in B + C` and `4 <= v <= w` from `2 not in B`, `2 not in C`, and
`C.gcd = 1`. Then splits into four disjoint structural strata via the multiset non-divisor trichotomy
(`multiset_two_nodiv_or_aag_or_triple`, proved directly inside this reduction):
  H1: Both-tail-constant or 2-value rigid (`B subset {w-1, w}` and `C subset {v-1, v}`);
  H2: General gap >= 2 (`CROSS_2M`: two disjoint cross-side no-common-divisor pairs);
  H3: General gap >= 2, `not CROSS_2M`, and `TWO_NODIV` (two disjoint no-common-divisor pairs in `B' + C'`);
  H4: General gap >= 2, `not CROSS_2M`, and `ALMOST_ALL_G` or `TRIPLE`.
-/

import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1

open OMA.S_aist_zieve_conjecture_three_branch_points

private lemma multiset_min_exists {s : Multiset ℕ} (hs : s ≠ 0) :
    ∃ x ∈ s, ∀ y ∈ s, x ≤ y := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a t ih =>
    by_cases ht : t = 0
    · subst ht
      exact ⟨a, Multiset.mem_cons_self a 0, fun y hy => by
        rw [Multiset.mem_cons] at hy
        rcases hy with rfl | h0
        · exact le_rfl
        · exact absurd h0 (Multiset.notMem_zero y)⟩
    · rcases ih ht with ⟨m, hm_mem, hm_le⟩
      by_cases ham : a ≤ m
      · refine ⟨a, Multiset.mem_cons_self a t, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · exact le_rfl
        · exact le_trans ham (hm_le y hyt)
      · refine ⟨m, Multiset.mem_cons_of_mem hm_mem, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · omega
        · exact hm_le y hyt

private lemma multiset_two_nodiv_or_aag_or_triple {M : Multiset ℕ}
    (hcard : 6 ≤ M.card) (hM3 : ∀ u ∈ M, 3 ≤ u) (hgcd : M.gcd = 1) :
    (∃ a b c d : ℕ, a ::ₘ b ::ₘ c ::ₘ d ::ₘ 0 ≤ M ∧
      (∀ g ∈ M, ¬ (g ∣ a ∧ g ∣ b)) ∧ (∀ g ∈ M, ¬ (g ∣ c ∧ g ∣ d))) ∨
    (∃ g ∈ M, ∃ x0 ∈ M.erase g, ¬ g ∣ x0 ∧ ∀ u ∈ M.erase x0, g ∣ u) ∨
    (∃ x1 x2 x3 : ℕ, ∃ M_rem : Multiset ℕ,
      M = x1 ::ₘ x2 ::ₘ x3 ::ₘ M_rem ∧
      3 ≤ x1 ∧ x1 < x2 ∧ x2 < x3 ∧ ¬ x1 ∣ x2 ∧ ¬ x1 ∣ x3 ∧ ¬ x2 ∣ x3 ∧
      ∀ u ∈ M_rem, x1 ∣ u ∧ x2 ∣ u ∧ x3 ∣ u) := by
  have hM_ne : M ≠ 0 := Multiset.card_pos.mp (by clear * - hcard; omega)
  rcases multiset_min_exists hM_ne with ⟨x1, hx1_mem, hx1_min⟩
  have hx1_3 : 3 ≤ x1 := hM3 x1 hx1_mem
  have hnd_x1 : ∀ u, ¬ x1 ∣ u → ∀ g ∈ M, ¬ (g ∣ x1 ∧ g ∣ u) := fun u hnd g hg ⟨hg1, hgu⟩ => by
    have hle : g ≤ x1 := Nat.le_of_dvd (by clear * - hx1_3; omega) hg1
    have hge : x1 ≤ g := hx1_min g hg
    have hgeq : g = x1 := by clear * - hle hge; omega
    rw [hgeq] at hgu; exact hnd hgu
  set S1 := (M.erase x1).filter (fun u => ¬ x1 ∣ u)
  have hS1_ne : S1 ≠ 0 := by
    intro h0
    have hd : x1 ∣ M.gcd := Multiset.dvd_gcd.mpr (fun u hu => by
      by_cases hu1 : u = x1
      · rw [hu1]
      · have huer : u ∈ M.erase x1 := (Multiset.mem_erase_of_ne hu1).mpr hu
        by_contra hnd
        have : u ∈ S1 := Multiset.mem_filter.mpr ⟨huer, hnd⟩
        rw [h0] at this; exact Multiset.notMem_zero u this)
    rw [hgcd] at hd
    have := Nat.le_of_dvd Nat.one_pos hd; clear * - this hx1_3; omega
  rcases multiset_min_exists hS1_ne with ⟨x2, hx2_S1, hx2_min⟩
  rcases Multiset.mem_filter.mp hx2_S1 with ⟨hx2_er1, hx1_nd_x2⟩
  have hx2_mem : x2 ∈ M := Multiset.mem_of_mem_erase hx2_er1
  have hx1_lt_x2 : x1 < x2 := by
    have hle := hx1_min x2 hx2_mem
    have hne : x2 ≠ x1 := fun h => hx1_nd_x2 (h ▸ dvd_refl x1)
    clear * - hle hne; omega
  have hx2_3 : 3 ≤ x2 := hM3 x2 hx2_mem
  have hM_eq1 : M = x1 ::ₘ x2 ::ₘ (M.erase x1).erase x2 := by
    rw [Multiset.cons_erase hx2_er1, Multiset.cons_erase hx1_mem]
  set M1 := (M.erase x1).erase x2
  have hnd_x2 : ∀ u, ¬ x2 ∣ u → ∀ g ∈ M, ¬ (g ∣ x2 ∧ g ∣ u) := fun u hnd g hg ⟨hg2, hgu⟩ => by
    have hle : g ≤ x2 := Nat.le_of_dvd (by clear * - hx2_3; omega) hg2
    by_cases hgx2 : g = x2
    · rw [hgx2] at hgu; exact hnd hgu
    · have hlt : g < x2 := by clear * - hle hgx2; omega
      by_cases hgx1 : g = x1
      · rw [hgx1] at hg2; exact hx1_nd_x2 hg2
      · have hger : g ∈ M.erase x1 := (Multiset.mem_erase_of_ne hgx1).mpr hg
        by_cases hd1 : x1 ∣ g
        · exact hx1_nd_x2 (dvd_trans hd1 hg2)
        · have hgS1 : g ∈ S1 := Multiset.mem_filter.mpr ⟨hger, hd1⟩
          have := hx2_min g hgS1; clear * - this hlt; omega
  set S2 := M1.filter (fun u => ¬ x1 ∣ u)
  by_cases hS2_0 : S2 = 0
  · right; left
    refine ⟨x1, hx1_mem, x2, hx2_er1, hx1_nd_x2, fun u hu => ?_⟩
    have hM_er2 : M.erase x2 = x1 ::ₘ M1 := by
      rw [hM_eq1, Multiset.cons_swap, Multiset.erase_cons_head]
    rw [hM_er2] at hu
    rcases Multiset.mem_cons.mp hu with rfl | hu1
    · exact dvd_refl _
    · by_contra hnd
      have : u ∈ S2 := Multiset.mem_filter.mpr ⟨hu1, hnd⟩
      rw [hS2_0] at this; exact Multiset.notMem_zero u this
  · rcases multiset_min_exists hS2_0 with ⟨x3, hx3_S2, hx3_min⟩
    rcases Multiset.mem_filter.mp hx3_S2 with ⟨hx3_M1, hx1_nd_x3⟩
    set M2 := M1.erase x3
    have hM_eq2 : M = x1 ::ₘ x2 ::ₘ x3 ::ₘ M2 := by
      rw [hM_eq1, Multiset.cons_erase hx3_M1]
    have hx2_le_x3 : x2 ≤ x3 := hx2_min x3 (Multiset.mem_filter.mpr ⟨Multiset.mem_of_mem_erase hx3_M1, hx1_nd_x3⟩)
    by_cases hx1_M2 : x1 ∈ M2
    · left
      refine ⟨x1, x2, x1, x3, ?_, hnd_x1 x2 hx1_nd_x2, hnd_x1 x3 hx1_nd_x3⟩
      rw [hM_eq2, ← Multiset.cons_erase hx1_M2]
      have h1 : x1 ::ₘ x2 ::ₘ x3 ::ₘ x1 ::ₘ M2.erase x1 =
          (x1 ::ₘ x2 ::ₘ x1 ::ₘ x3 ::ₘ 0) + M2.erase x1 := by
        simp only [← Multiset.singleton_add]; abel
      rw [h1]; exact Multiset.le_add_right _ _
    · by_cases hu_x2 : ∃ u ∈ M2, ¬ x2 ∣ u
      · rcases hu_x2 with ⟨u, hu_M2, hx2_nd_u⟩
        left
        refine ⟨x1, x3, x2, u, ?_, hnd_x1 x3 hx1_nd_x3, hnd_x2 u hx2_nd_u⟩
        rw [hM_eq2, ← Multiset.cons_erase hu_M2]
        have h1 : x1 ::ₘ x2 ::ₘ x3 ::ₘ u ::ₘ M2.erase u =
            (x1 ::ₘ x3 ::ₘ x2 ::ₘ u ::ₘ 0) + M2.erase u := by
          simp only [← Multiset.singleton_add]; abel
        rw [h1]; exact Multiset.le_add_right _ _
      · push Not at hu_x2
        by_cases hx2_dvd_x3 : x2 ∣ x3
        · right; left
          have hx1_nd_of_x2 : ¬ x2 ∣ x1 := fun h => by
            have := Nat.le_of_dvd (by clear * - hx1_3; omega) h; clear * - this hx1_lt_x2; omega
          have hx1_er2 : x1 ∈ M.erase x2 := by
            rw [hM_eq1, Multiset.cons_swap, Multiset.erase_cons_head]; exact Multiset.mem_cons_self x1 _
          refine ⟨x2, hx2_mem, x1, hx1_er2, hx1_nd_of_x2, fun u hu => ?_⟩
          have hM_er1 : M.erase x1 = x2 ::ₘ x3 ::ₘ M2 := by rw [hM_eq2, Multiset.erase_cons_head]
          rw [hM_er1] at hu
          rcases Multiset.mem_cons.mp hu with rfl | hu
          · exact dvd_refl _
          · rcases Multiset.mem_cons.mp hu with rfl | hu
            · exact hx2_dvd_x3
            · exact hu_x2 u hu
        · have hx2_lt_x3 : x2 < x3 := by
            have hne : x3 ≠ x2 := fun h => hx2_dvd_x3 (h ▸ dvd_refl x2)
            clear * - hx2_le_x3 hne; omega
          by_cases hu_x1 : ∃ u ∈ M2, ¬ x1 ∣ u
          · rcases hu_x1 with ⟨u, hu_M2, hx1_nd_u⟩
            left
            refine ⟨x1, u, x2, x3, ?_, hnd_x1 u hx1_nd_u, hnd_x2 x3 hx2_dvd_x3⟩
            rw [hM_eq2, ← Multiset.cons_erase hu_M2]
            have h1 : x1 ::ₘ x2 ::ₘ x3 ::ₘ u ::ₘ M2.erase u =
                (x1 ::ₘ u ::ₘ x2 ::ₘ x3 ::ₘ 0) + M2.erase u := by
              simp only [← Multiset.singleton_add]; abel
            rw [h1]; exact Multiset.le_add_right _ _
          · push Not at hu_x1
            by_cases hu_x3 : ∃ u ∈ M2, ¬ x3 ∣ u
            · rcases hu_x3 with ⟨u, hu_M2, hx3_nd_u⟩
              have hnd_x3 : ∀ g ∈ M, ¬ (g ∣ x3 ∧ g ∣ u) := fun g hg ⟨hg3, hgu⟩ => by
                rw [hM_eq2] at hg
                rcases Multiset.mem_cons.mp hg with rfl | hg
                · exact hx1_nd_x3 hg3
                · rcases Multiset.mem_cons.mp hg with rfl | hg
                  · exact hx2_dvd_x3 hg3
                  · rcases Multiset.mem_cons.mp hg with rfl | hg
                    · exact hx3_nd_u hgu
                    · exact hx1_nd_x3 (dvd_trans (hu_x1 g hg) hg3)
              left
              refine ⟨x1, x2, x3, u, ?_, hnd_x1 x2 hx1_nd_x2, hnd_x3⟩
              rw [hM_eq2, ← Multiset.cons_erase hu_M2]
              have h1 : x1 ::ₘ x2 ::ₘ x3 ::ₘ u ::ₘ M2.erase u =
                  (x1 ::ₘ x2 ::ₘ x3 ::ₘ u ::ₘ 0) + M2.erase u := by
                simp only [← Multiset.singleton_add]; abel
              rw [h1]; exact Multiset.le_add_right _ _
            · push Not at hu_x3
              right; right
              exact ⟨x1, x2, x3, M2, hM_eq2, hx1_3, hx1_lt_x2, hx2_lt_x3,
                hx1_nd_x2, hx1_nd_x3, hx2_dvd_x3, fun u hu => ⟨hu_x1 u hu, hu_x2 u hu, hu_x3 u hu⟩⟩

/-- Stratum H1: Both-tail-constant or 2-value rigid (`B ⊆ {w - 1, w}` and `C ⊆ {v - 1, v}`). -/
def H1 : Prop :=
  ∀ (d p q s w v : ℕ) (B C : Multiset ℕ),
    4 ≤ v → v ≤ w → 4 ≤ p → p ≤ q → p + q + s = d →
    B.sum = d → C.sum = d → B.gcd = 1 → C.gcd = 1 →
    4 ≤ B.card → 4 ≤ C.card → B.card + C.card = p + q →
    (∀ x ∈ B, 3 ≤ x) → (∀ y ∈ C, 3 ≤ y) →
    w ∈ B → (∀ x ∈ B, x ≤ w) → v ∈ C → (∀ y ∈ C, y ≤ v) →
    ((B.erase w) + (C.erase v)).gcd = 1 →
    (((∃ b0, ∀ x ∈ B.erase w, x = b0) ∧ (∃ c0, ∀ y ∈ C.erase v, y = c0)) ∨
      ¬ ((∃ x ∈ B.erase w, x ≤ w - 2) ∨ (∃ y ∈ C.erase v, y ≤ v - 2))) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Stratum H2: General gap >= 2 with two disjoint cross-side no-divisor pairs (`CROSS_2M`). -/
def H2 : Prop :=
  ∀ (d p q s w v : ℕ) (B C : Multiset ℕ),
    4 ≤ v → v ≤ w → 4 ≤ p → p ≤ q → p + q + s = d →
    B.sum = d → C.sum = d → B.gcd = 1 → C.gcd = 1 →
    4 ≤ B.card → 4 ≤ C.card → B.card + C.card = p + q →
    (∀ x ∈ B, 3 ≤ x) → (∀ y ∈ C, 3 ≤ y) →
    w ∈ B → (∀ x ∈ B, x ≤ w) → v ∈ C → (∀ y ∈ C, y ≤ v) →
    ((B.erase w) + (C.erase v)).gcd = 1 →
    ¬ ((∃ b0, ∀ x ∈ B.erase w, x = b0) ∧ (∃ c0, ∀ y ∈ C.erase v, y = c0)) →
    ((∃ x ∈ B.erase w, x ≤ w - 2) ∨ (∃ y ∈ C.erase v, y ≤ v - 2)) →
    (∃ a1 a2 c1 c2 : ℕ, ∃ B_rem C_rem : Multiset ℕ,
      B.erase w = a1 ::ₘ a2 ::ₘ B_rem ∧ C.erase v = c1 ::ₘ c2 ::ₘ C_rem ∧
      (∀ g ∈ B.erase w + C.erase v, ¬ (g ∣ a1 ∧ g ∣ c1)) ∧
      (∀ g ∈ B.erase w + C.erase v, ¬ (g ∣ a2 ∧ g ∣ c2))) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Stratum H3: General gap >= 2, `¬ CROSS_2M`, and `TWO_NODIV`. -/
def H3 : Prop :=
  ∀ (d p q s w v : ℕ) (B C : Multiset ℕ),
    4 ≤ v → v ≤ w → 4 ≤ p → p ≤ q → p + q + s = d →
    B.sum = d → C.sum = d → B.gcd = 1 → C.gcd = 1 →
    4 ≤ B.card → 4 ≤ C.card → B.card + C.card = p + q →
    (∀ x ∈ B, 3 ≤ x) → (∀ y ∈ C, 3 ≤ y) →
    w ∈ B → (∀ x ∈ B, x ≤ w) → v ∈ C → (∀ y ∈ C, y ≤ v) →
    ((B.erase w) + (C.erase v)).gcd = 1 →
    ¬ (∃ a1 a2 c1 c2 : ℕ, ∃ B_rem C_rem : Multiset ℕ,
      B.erase w = a1 ::ₘ a2 ::ₘ B_rem ∧ C.erase v = c1 ::ₘ c2 ::ₘ C_rem ∧
      (∀ g ∈ B.erase w + C.erase v, ¬ (g ∣ a1 ∧ g ∣ c1)) ∧
      (∀ g ∈ B.erase w + C.erase v, ¬ (g ∣ a2 ∧ g ∣ c2))) →
    (∃ a b c d_el : ℕ, a ::ₘ b ::ₘ c ::ₘ d_el ::ₘ 0 ≤ B.erase w + C.erase v ∧
      (∀ g ∈ B.erase w + C.erase v, ¬ (g ∣ a ∧ g ∣ b)) ∧
      (∀ g ∈ B.erase w + C.erase v, ¬ (g ∣ c ∧ g ∣ d_el))) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Stratum H4: General gap >= 2, `¬ CROSS_2M`, and `ALMOST_ALL_G` or `TRIPLE`. -/
def H4 : Prop :=
  ∀ (d p q s w v : ℕ) (B C : Multiset ℕ),
    4 ≤ v → v ≤ w → 4 ≤ p → p ≤ q → p + q + s = d →
    B.sum = d → C.sum = d → B.gcd = 1 → C.gcd = 1 →
    4 ≤ B.card → 4 ≤ C.card → B.card + C.card = p + q →
    (∀ x ∈ B, 3 ≤ x) → (∀ y ∈ C, 3 ≤ y) →
    w ∈ B → (∀ x ∈ B, x ≤ w) → v ∈ C → (∀ y ∈ C, y ≤ v) →
    ((B.erase w) + (C.erase v)).gcd = 1 →
    ((∃ g ∈ B.erase w + C.erase v, ∃ x0 ∈ (B.erase w + C.erase v).erase g,
        ¬ g ∣ x0 ∧ ∀ u ∈ (B.erase w + C.erase v).erase x0, g ∣ u) ∨
      (∃ x1 x2 x3 : ℕ, ∃ M_rem : Multiset ℕ,
        B.erase w + C.erase v = x1 ::ₘ x2 ::ₘ x3 ::ₘ M_rem ∧
        3 ≤ x1 ∧ x1 < x2 ∧ x2 < x3 ∧ ¬ x1 ∣ x2 ∧ ¬ x1 ∣ x3 ∧ ¬ x2 ∣ x3 ∧
        ∀ u ∈ M_rem, x1 ∣ u ∧ x2 ∣ u ∧ x3 ∣ u)) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z

theorem main :
    H1 → H2 → H3 → H4 →
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H4 := by
  intro h1 h2 h3 h4 d p q s w v B C _hd10 _hp3 hpq _hs2 hpq_s hB hC hB4 hC4 hBC_pq
    _hB6 _hC6 _hs8 _hBCs hB2 hC2 hwB hwmax hvC hvmax hv3 hvw _hw4 hm1 hp4 h2nB h2nC
  have hB_sum : B.sum = d := hB.2.1
  have hC_sum : C.sum = d := hC.2.1
  have hB_gcd : B.gcd = 1 := hB.2.2.2
  have hC_gcd : C.gcd = 1 := hC.2.2.2
  have hB3 : ∀ x ∈ B, 3 ≤ x := fun x hx => by
    have h2 := hB2 x hx
    have hne : x ≠ 2 := fun h => h2nB (h ▸ hx)
    clear * - h2 hne; omega
  have hC3 : ∀ y ∈ C, 3 ≤ y := fun y hy => by
    have h2 := hC2 y hy
    have hne : y ≠ 2 := fun h => h2nC (h ▸ hy)
    clear * - h2 hne; omega
  have hv4 : 4 ≤ v := by
    by_contra hlt
    have hv_eq3 : v = 3 := by clear * - hv3 hlt; omega
    have h3dvd : 3 ∣ C.gcd := Multiset.dvd_gcd.mpr (fun y hy => by
      have h1 := hC3 y hy; have h2 := hvmax y hy
      have hy3 : y = 3 := by clear * - h1 h2 hv_eq3; omega
      rw [hy3])
    rw [hC_gcd] at h3dvd; have := Nat.le_of_dvd Nat.one_pos h3dvd; omega
  by_cases hconst : (∃ b0, ∀ x ∈ B.erase w, x = b0) ∧ (∃ c0, ∀ y ∈ C.erase v, y = c0)
  · exact h1 d p q s w v B C hv4 hvw hp4 hpq hpq_s hB_sum hC_sum hB_gcd hC_gcd
      hB4 hC4 hBC_pq hB3 hC3 hwB hwmax hvC hvmax hm1 (Or.inl hconst)
  by_cases hgap2 : (∃ x ∈ B.erase w, x ≤ w - 2) ∨ (∃ y ∈ C.erase v, y ≤ v - 2)
  · by_cases h2m : ∃ a1 a2 c1 c2 : ℕ, ∃ B_rem C_rem : Multiset ℕ,
        B.erase w = a1 ::ₘ a2 ::ₘ B_rem ∧ C.erase v = c1 ::ₘ c2 ::ₘ C_rem ∧
        (∀ g ∈ B.erase w + C.erase v, ¬ (g ∣ a1 ∧ g ∣ c1)) ∧
        (∀ g ∈ B.erase w + C.erase v, ¬ (g ∣ a2 ∧ g ∣ c2))
    · exact h2 d p q s w v B C hv4 hvw hp4 hpq hpq_s hB_sum hC_sum hB_gcd hC_gcd
        hB4 hC4 hBC_pq hB3 hC3 hwB hwmax hvC hvmax hm1 hconst hgap2 h2m
    · have hM6 : 6 ≤ (B.erase w + C.erase v).card := by
        have hb := Multiset.card_erase_add_one hwB
        have hc := Multiset.card_erase_add_one hvC
        rw [Multiset.card_add]; clear * - hb hc hB4 hC4; omega
      have hM3 : ∀ u ∈ B.erase w + C.erase v, 3 ≤ u := fun u hu => by
        rcases Multiset.mem_add.mp hu with h | h
        · exact hB3 u (Multiset.mem_of_mem_erase h)
        · exact hC3 u (Multiset.mem_of_mem_erase h)
      rcases multiset_two_nodiv_or_aag_or_triple hM6 hM3 hm1 with h2nd | haag | htri
      · exact h3 d p q s w v B C hv4 hvw hp4 hpq hpq_s hB_sum hC_sum hB_gcd hC_gcd
          hB4 hC4 hBC_pq hB3 hC3 hwB hwmax hvC hvmax hm1 h2m h2nd
      · exact h4 d p q s w v B C hv4 hvw hp4 hpq hpq_s hB_sum hC_sum hB_gcd hC_gcd
          hB4 hC4 hBC_pq hB3 hC3 hwB hwmax hvC hvmax hm1 (Or.inl haag)
      · exact h4 d p q s w v B C hv4 hvw hp4 hpq hpq_s hB_sum hC_sum hB_gcd hC_gcd
          hB4 hC4 hBC_pq hB3 hC3 hwB hwmax hvC hvmax hm1 (Or.inr htri)
  · exact h1 d p q s w v B C hv4 hvw hp4 hpq hpq_s hB_sum hC_sum hB_gcd hC_gcd
      hB4 hC4 hBC_pq hB3 hC3 hwB hwmax hvC hvmax hm1 (Or.inr hgap2)

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1
