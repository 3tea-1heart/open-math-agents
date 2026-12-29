/-
Credit: @pokemonlover1234

Lossless 4-way reduction of `H3` (`4 <= w`, `((B.erase w) + (C.erase v)).gcd = 1`, `4 <= p`, `2 in B or 2 in C`):
partitions by `v = 3` vs `4 <= v` and the odd-element / 2-multiplicity / residual-gcd structure of
`M = B.erase w + C.erase v`:
  H1: `v = 3` (all `C` cycles in `{2, 3}`, `4 <= w`);
  H2: `4 <= v` and Stratum 1 (`(M.filter Odd).card = 1`, unique odd element in `M`);
  H3: `4 <= v` and Stratum 3 (`2 <= (M.filter Odd).card` and `(2 <= M.count 2 or (M.erase 2).gcd = 1)`);
  H4: `4 <= v` and Stratum 2 (`M.count 2 = 1` and `3 <= (M.erase 2).gcd` with `Odd (M.erase 2).gcd`).
-/

import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1

open OMA.S_aist_zieve_conjecture_three_branch_points

/-- Stratum H1: `v = 3` (`4 <= w`, `C <= {2, 3}`, `2 in B or 2 in C`). -/
def H1 : Prop :=
  ∀ (d p q s w : ℕ) (B C : Multiset ℕ),
    10 ≤ d → 4 ≤ p → p ≤ q → 2 ≤ s → p + q + s = d →
    Branch d B → Branch d C →
    4 ≤ B.card → 4 ≤ C.card → B.card + C.card = p + q →
    B.card + 6 ≤ d → C.card + 6 ≤ d → s + 8 ≤ d →
    (B.card ≤ s + 2 ∨ C.card ≤ s + 2) →
    (∀ x ∈ B, 2 ≤ x) → (∀ y ∈ C, 2 ≤ y) →
    w ∈ B → (∀ x ∈ B, x ≤ w) → 3 ∈ C → (∀ y ∈ C, y ≤ 3) →
    4 ≤ w → ((B.erase w) + (C.erase 3)).gcd = 1 → (2 ∈ B ∨ 2 ∈ C) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Stratum H2: `4 <= v <= w` and Stratum 1 (`(M.filter Odd).card = 1`). -/
def H2 : Prop :=
  ∀ (d p q s w v : ℕ) (B C : Multiset ℕ),
    10 ≤ d → 4 ≤ p → p ≤ q → 2 ≤ s → p + q + s = d →
    Branch d B → Branch d C →
    4 ≤ B.card → 4 ≤ C.card → B.card + C.card = p + q →
    B.card + 6 ≤ d → C.card + 6 ≤ d → s + 8 ≤ d →
    (B.card ≤ s + 2 ∨ C.card ≤ s + 2) →
    (∀ x ∈ B, 2 ≤ x) → (∀ y ∈ C, 2 ≤ y) →
    w ∈ B → (∀ x ∈ B, x ≤ w) → v ∈ C → (∀ y ∈ C, y ≤ v) →
    4 ≤ v → v ≤ w → ((B.erase w) + (C.erase v)).gcd = 1 → (2 ∈ B ∨ 2 ∈ C) →
    (((B.erase w) + (C.erase v)).filter Odd).card = 1 →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Stratum H3: `4 <= v <= w` and Stratum 3 (`2 <= odd_count(M)` and `(2 <= M.count 2 or (M.erase 2).gcd = 1)`). -/
def H3 : Prop :=
  ∀ (d p q s w v : ℕ) (B C : Multiset ℕ),
    4 ≤ p → p ≤ q → p + q + s = d →
    B.sum = d → C.sum = d → B.gcd = 1 → C.gcd = 1 →
    4 ≤ B.card → 4 ≤ C.card → B.card + C.card = p + q →
    (∀ x ∈ B, 2 ≤ x) → (∀ y ∈ C, 2 ≤ y) →
    w ∈ B → (∀ x ∈ B, x ≤ w) → v ∈ C → (∀ y ∈ C, y ≤ v) →
    4 ≤ v → v ≤ w →
    2 ≤ (((B.erase w) + (C.erase v)).filter Odd).card →
    (2 ≤ ((B.erase w) + (C.erase v)).count 2 ∨
      (((B.erase w) + (C.erase v)).count 2 = 1 ∧ (((B.erase w) + (C.erase v)).erase 2).gcd = 1)) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Stratum H4: `4 <= v <= w` and Stratum 2 (`M.count 2 = 1`, `3 <= (M.erase 2).gcd`, `Odd (M.erase 2).gcd`). -/
def H4 : Prop :=
  ∀ (d p q s w v : ℕ) (B C : Multiset ℕ),
    4 ≤ p → p ≤ q → p + q + s = d →
    B.sum = d → C.sum = d →
    4 ≤ B.card → 4 ≤ C.card → B.card + C.card = p + q →
    (∀ x ∈ B, 2 ≤ x) → (∀ y ∈ C, 2 ≤ y) →
    w ∈ B → (∀ x ∈ B, x ≤ w) → v ∈ C → (∀ y ∈ C, y ≤ v) →
    4 ≤ v → v ≤ w →
    ((B.erase w) + (C.erase v)).count 2 = 1 →
    3 ≤ (((B.erase w) + (C.erase v)).erase 2).gcd →
    Odd (((B.erase w) + (C.erase v)).erase 2).gcd →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z

theorem main :
    H1 → H2 → H3 → H4 →
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 d p q s w v B C hd10 _hp3 hpq hs2 hpq_s hB hC hB4 hC4 hBC_pq
    hB6 hC6 hs8 hsb hB2 hC2 hwB hwmax hvC hvmax hv3 hvw hw4 hm1 hp4 h2in
  rcases eq_or_lt_of_le hv3 with rfl | hv4_lt
  · exact h1 d p q s w B C hd10 hp4 hpq hs2 hpq_s hB hC hB4 hC4 hBC_pq
      hB6 hC6 hs8 hsb hB2 hC2 hwB hwmax hvC hvmax hw4 hm1 h2in
  · have hv4 : 4 ≤ v := hv4_lt
    set M := B.erase w + C.erase v
    have h2M : 2 ∈ M := by
      rcases h2in with h2B | h2C
      · exact Multiset.mem_add.mpr (Or.inl ((Multiset.mem_erase_of_ne (by omega)).mpr h2B))
      · exact Multiset.mem_add.mpr (Or.inr ((Multiset.mem_erase_of_ne (by omega)).mpr h2C))
    have hc2_pos : 1 ≤ M.count 2 := Multiset.count_pos.mpr h2M
    have hodd_pos : 1 ≤ (M.filter Odd).card := by
      by_contra h0
      have hcard0 : (M.filter Odd).card = 0 := by omega
      have h2dvd : 2 ∣ M.gcd := Multiset.dvd_gcd.mpr (fun x hx => by
        by_contra hne
        have hodd : Odd x := Nat.not_even_iff_odd.mp (fun ⟨k, hk⟩ => hne ⟨k, by omega⟩)
        have hmem : x ∈ M.filter Odd := Multiset.mem_filter.mpr ⟨hx, hodd⟩
        have hpos : 0 < (M.filter Odd).card := Multiset.card_pos.mpr (fun he => by rw [he] at hmem; exact Multiset.notMem_zero _ hmem)
        omega)
      rw [hm1] at h2dvd
      have := Nat.le_of_dvd Nat.one_pos h2dvd; omega
    by_cases hodd1 : (M.filter Odd).card = 1
    · exact h2 d p q s w v B C hd10 hp4 hpq hs2 hpq_s hB hC hB4 hC4 hBC_pq
        hB6 hC6 hs8 hsb hB2 hC2 hwB hwmax hvC hvmax hv4 hvw hm1 h2in hodd1
    · have hodd2 : 2 ≤ (M.filter Odd).card := by omega
      by_cases hc2_2 : 2 ≤ M.count 2
      · exact h3 d p q s w v B C hp4 hpq hpq_s hB.2.1 hC.2.1 hB.2.2.2 hC.2.2.2 hB4 hC4 hBC_pq
          hB2 hC2 hwB hwmax hvC hvmax hv4 hvw hodd2 (Or.inl hc2_2)
      · have hc2_1 : M.count 2 = 1 := by omega
        set r := (M.erase 2).gcd
        have hex_odd : ∃ u ∈ M.erase 2, Odd u := by
          have hne : M.filter Odd ≠ 0 := Multiset.card_pos.mp (by omega)
          rcases Multiset.exists_mem_of_ne_zero hne with ⟨u, hu⟩
          rcases Multiset.mem_filter.mp hu with ⟨huM, hu_odd⟩
          have hne2 : u ≠ 2 := by rintro rfl; rcases hu_odd with ⟨k, hk⟩; omega
          exact ⟨u, (Multiset.mem_erase_of_ne hne2).mpr huM, hu_odd⟩
        rcases hex_odd with ⟨u, hu_er, hu_odd⟩
        have hr_dvd_u : r ∣ u := Multiset.gcd_dvd hu_er
        have hr_odd : Odd r := by
          rcases hr_dvd_u with ⟨k, hk⟩
          rcases Nat.even_or_odd r with ⟨m, hm⟩ | hodd
          · exfalso; rcases hu_odd with ⟨t, ht⟩
            have h2u : u = 2 * (m * k) := by rw [hk, hm]; ring
            omega
          · exact hodd
        by_cases hr1 : r = 1
        · exact h3 d p q s w v B C hp4 hpq hpq_s hB.2.1 hC.2.1 hB.2.2.2 hC.2.2.2 hB4 hC4 hBC_pq
            hB2 hC2 hwB hwmax hvC hvmax hv4 hvw hodd2 (Or.inr ⟨hc2_1, hr1⟩)
        · have hr3 : 3 ≤ r := by rcases hr_odd with ⟨k, hk⟩; omega
          exact h4 d p q s w v B C hp4 hpq hpq_s hB.2.1 hC.2.1 hB4 hC4 hBC_pq
            hB2 hC2 hwB hwmax hvC hvmax hv4 hvw hc2_1 hr3 hr_odd

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1
