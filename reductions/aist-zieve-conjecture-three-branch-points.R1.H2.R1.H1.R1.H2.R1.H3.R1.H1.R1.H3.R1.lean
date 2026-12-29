import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R1.H3.R1 (Leaf-free two-sided r = 2)
-- Credit: @pokemonlover1234
--
-- Lossless 4-way terminal reduction of H3.R1.H1.R1.H3 (genus-0, min(r) = 2 with 2 not in the r = 2
-- partition A, and both remaining partitions B, C leaf-free with 1 not in B, 1 not in C).
-- Unpacks the unique r = 2 partition A = p :: q :: replicate s 1 (3 <= p <= q, 2 <= s, p + q + s = d),
-- extracts maximal degrees w = max(B) >= max(C) = v >= 3 by B/C symmetry, and splits along the
-- four disjoint, terminal structural strata of m = ((B.erase w) + (C.erase v)).gcd:
-- H1: w = 3 (both B, C subset {2, 3}) or 2 <= m (Coprime(g, m) scaled C_{2k}/2-edge regime).
-- H2: 4 <= w, m = 1, p = 3 (minimal face: zero T1 gcd constraint + C_6 star-packing).
-- H3: 4 <= w, m = 1, 4 <= p, 2 in B or 2 in C (V2/M1 2-edge Helly + C_{2k}/C_4 rigid corners).
-- H4: 4 <= w, m = 1, 4 <= p, 2 not in B and 2 not in C (all parts >= 3, 4 <= v <= w).

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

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

private lemma multiset_gcd_pos {s : Multiset ℕ} (hs : s ≠ 0) (hpos : ∀ x ∈ s, 0 < x) :
    0 < s.gcd := by
  rcases Multiset.exists_mem_of_ne_zero hs with ⟨x, hx⟩
  by_contra h0
  have hg0 : s.gcd = 0 := by omega
  have hx0 : x = 0 := by
    have := Multiset.gcd_dvd hx
    rw [hg0] at this; exact zero_dvd_iff.mp this
  exact (hpos x hx).ne' hx0

private lemma fullCycleType_inv {d : ℕ} (p : Perm (Fin d)) :
    fullCycleType p⁻¹ = fullCycleType p := by
  simp [fullCycleType]

private lemma realizable_swap_bc {d : ℕ} {a b c : Multiset ℕ}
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

private lemma a_split_r2 {d : ℕ} {a : Multiset ℕ} (ha : Branch d a)
    (hr2 : (a.filter (2 ≤ ·)).card = 2) :
    ∃ p q : ℕ, 2 ≤ p ∧ p ≤ q ∧ a = p ::ₘ q ::ₘ Multiset.replicate (a.count 1) 1 := by
  have hne : a.filter (2 ≤ ·) ≠ 0 := Multiset.card_pos.mp (by omega)
  rcases multiset_min_exists hne with ⟨p, hp_f, hp_le⟩
  have her_card : ((a.filter (2 ≤ ·)).erase p).card = 1 := by
    rw [Multiset.card_erase_of_mem hp_f, hr2]; rfl
  rcases Multiset.card_eq_one.mp her_card with ⟨q, hq_er⟩
  have hfilt_eq : a.filter (2 ≤ ·) = p ::ₘ {q} := by
    rw [← Multiset.cons_erase hp_f, hq_er]
  have hq_f : q ∈ a.filter (2 ≤ ·) := by rw [hfilt_eq]; simp
  have ha_lt2 : a.filter (fun x => ¬ 2 ≤ x) = Multiset.replicate (a.count 1) 1 := by
    ext x; rw [Multiset.count_filter, Multiset.count_replicate]
    by_cases hx1 : x = 1
    · subst hx1; simp
    · simp only [if_neg (Ne.symm hx1)]
      split_ifs with h
      · rfl
      · exact Multiset.count_eq_zero.mpr (fun hm => by have := ha.1 x hm; omega)
  refine ⟨p, q, (Multiset.mem_filter.mp hp_f).2, hp_le q hq_f, ?_⟩
  have h1 := Multiset.filter_add_not (2 ≤ ·) a
  rw [hfilt_eq, ha_lt2] at h1
  conv_lhs => rw [← h1]
  simp only [← Multiset.singleton_add]; abel

/-- Cyclic rotation of realizability `(a, b, c) -> (b, c, a)`. -/
private lemma realizable_rot_abc {d : ℕ} {a b c : Multiset ℕ}
    (h : ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = b ∧ fullCycleType y = c ∧ fullCycleType z = a ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  have hxyz' : y * z * x = 1 := by
    calc y * z * x = x⁻¹ * (x * y * z) * x := by group
      _ = 1 := by rw [hxyz]; group
  have htr' : Transitive y z x := by
    have hset : ({x, y, z} : Set (Perm (Fin d))) = {y, z, x} := by
      ext g; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    intro i j
    rcases htr i j with ⟨g, hg, hgi⟩
    exact ⟨g, hset ▸ hg, hgi⟩
  exact ⟨y, z, x, hfy, hfz, hfx, hxyz', htr'⟩

private lemma mem_one_of_r2_ge4 {d : ℕ} {A : Multiset ℕ}
    (hA : Branch d A) (hA4 : 4 ≤ A.card) (hr2 : (A.filter (2 ≤ ·)).card = 2) : 1 ∈ A := by
  have hsp := congrArg Multiset.card (Multiset.filter_add_not (2 ≤ ·) A)
  rw [Multiset.card_add, hr2] at hsp
  have hpos : 0 < (A.filter (fun x => ¬ 2 ≤ x)).card := by omega
  rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hpos) with ⟨x, hx⟩
  rcases Multiset.mem_filter.mp hx with ⟨hxA, hxn2⟩
  have hxpos := hA.1 x hxA
  have hx1 : x = 1 := by omega
  rwa [← hx1]

private lemma max_ge3_of_branch_ge2 {d w : ℕ} {M : Multiset ℕ}
    (hM : Branch d M) (hM2 : ∀ x ∈ M, 2 ≤ x) (hMmax : ∀ x ∈ M, x ≤ w) : 3 ≤ w := by
  by_contra hlt
  have h2dvd : 2 ∣ M.gcd := Multiset.dvd_gcd.mpr (fun x hx => by
    have h1 := hM2 x hx
    have h2 := hMmax x hx
    have hx2 : x = 2 := by omega
    rw [hx2])
  rw [hM.2.2.2] at h2dvd
  have := Nat.le_of_dvd Nat.one_pos h2dvd
  omega

/-- Stratum H1: `w = 3` (`B, C ⊆ {2, 3}`) or `2 ≤ ((B.erase w) + (C.erase v)).gcd`. -/
def H1 : Prop :=
  ∀ (d p q s w v : ℕ) (B C : Multiset ℕ),
    10 ≤ d → 3 ≤ p → p ≤ q → 2 ≤ s → p + q + s = d →
    Branch d B → Branch d C →
    4 ≤ B.card → 4 ≤ C.card → B.card + C.card = p + q →
    B.card + 6 ≤ d → C.card + 6 ≤ d → s + 8 ≤ d →
    (B.card ≤ s + 2 ∨ C.card ≤ s + 2) →
    (∀ x ∈ B, 2 ≤ x) → (∀ y ∈ C, 2 ≤ y) →
    w ∈ B → (∀ x ∈ B, x ≤ w) → v ∈ C → (∀ y ∈ C, y ≤ v) →
    3 ≤ v → v ≤ w →
    (w = 3 ∨ 2 ≤ ((B.erase w) + (C.erase v)).gcd) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Stratum H2: `4 ≤ w`, `((B.erase w) + (C.erase v)).gcd = 1`, and `p = 3`. -/
def H2 : Prop :=
  ∀ (d p q s w v : ℕ) (B C : Multiset ℕ),
    10 ≤ d → 3 ≤ p → p ≤ q → 2 ≤ s → p + q + s = d →
    Branch d B → Branch d C →
    4 ≤ B.card → 4 ≤ C.card → B.card + C.card = p + q →
    B.card + 6 ≤ d → C.card + 6 ≤ d → s + 8 ≤ d →
    (B.card ≤ s + 2 ∨ C.card ≤ s + 2) →
    (∀ x ∈ B, 2 ≤ x) → (∀ y ∈ C, 2 ≤ y) →
    w ∈ B → (∀ x ∈ B, x ≤ w) → v ∈ C → (∀ y ∈ C, y ≤ v) →
    3 ≤ v → v ≤ w →
    4 ≤ w → ((B.erase w) + (C.erase v)).gcd = 1 → p = 3 →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Stratum H3: `4 ≤ w`, `((B.erase w) + (C.erase v)).gcd = 1`, `4 ≤ p`, and `2 ∈ B ∨ 2 ∈ C`. -/
def H3 : Prop :=
  ∀ (d p q s w v : ℕ) (B C : Multiset ℕ),
    10 ≤ d → 3 ≤ p → p ≤ q → 2 ≤ s → p + q + s = d →
    Branch d B → Branch d C →
    4 ≤ B.card → 4 ≤ C.card → B.card + C.card = p + q →
    B.card + 6 ≤ d → C.card + 6 ≤ d → s + 8 ≤ d →
    (B.card ≤ s + 2 ∨ C.card ≤ s + 2) →
    (∀ x ∈ B, 2 ≤ x) → (∀ y ∈ C, 2 ≤ y) →
    w ∈ B → (∀ x ∈ B, x ≤ w) → v ∈ C → (∀ y ∈ C, y ≤ v) →
    3 ≤ v → v ≤ w →
    4 ≤ w → ((B.erase w) + (C.erase v)).gcd = 1 → 4 ≤ p → (2 ∈ B ∨ 2 ∈ C) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Stratum H4: `4 ≤ w`, `((B.erase w) + (C.erase v)).gcd = 1`, `4 ≤ p`, `2 ∉ B`, and `2 ∉ C`. -/
def H4 : Prop :=
  ∀ (d p q s w v : ℕ) (B C : Multiset ℕ),
    10 ≤ d → 3 ≤ p → p ≤ q → 2 ≤ s → p + q + s = d →
    Branch d B → Branch d C →
    4 ≤ B.card → 4 ≤ C.card → B.card + C.card = p + q →
    B.card + 6 ≤ d → C.card + 6 ≤ d → s + 8 ≤ d →
    (B.card ≤ s + 2 ∨ C.card ≤ s + 2) →
    (∀ x ∈ B, 2 ≤ x) → (∀ y ∈ C, 2 ≤ y) →
    w ∈ B → (∀ x ∈ B, x ≤ w) → v ∈ C → (∀ y ∈ C, y ≤ v) →
    3 ≤ v → v ≤ w →
    4 ≤ w → ((B.erase w) + (C.erase v)).gcd = 1 → 4 ≤ p → 2 ∉ B → 2 ∉ C →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z

theorem main :
    H1 → H2 → H3 → H4 →
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4 d hd10 a b c ha hb hc ha4 hab hbc hcard_sum hc6 _ _ _ hr2 h2nb h2nc h1na h1bc _ _ _ _
  have hdisp_or : ∀ {p q s w v : ℕ} {B C : Multiset ℕ},
      3 ≤ p → p ≤ q → 2 ≤ s → p + q + s = d →
      Branch d B → Branch d C →
      4 ≤ B.card → 4 ≤ C.card → B.card + C.card = p + q →
      B.card + 6 ≤ d → C.card + 6 ≤ d → s + 8 ≤ d →
      (B.card ≤ s + 2 ∨ C.card ≤ s + 2) →
      (∀ x ∈ B, 2 ≤ x) → (∀ y ∈ C, 2 ≤ y) →
      w ∈ B → (∀ x ∈ B, x ≤ w) → v ∈ C → (∀ y ∈ C, y ≤ v) →
      3 ≤ v → v ≤ w →
      ∃ x y z : Equiv.Perm (Fin d),
        fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = B ∧ fullCycleType z = C ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro p q s w v B C hp3 hpq hs2 hd_eq hB hC hB4 hC4 hBC_pq hB6 hC6 hs8 hmin_s
      hB2 hC2 hwB hwmax hvC hvmax hv3 hvw
    by_cases hw3 : w = 3
    · exact h1 d p q s w v B C hd10 hp3 hpq hs2 hd_eq hB hC hB4 hC4 hBC_pq hB6 hC6 hs8
        hmin_s hB2 hC2 hwB hwmax hvC hvmax hv3 hvw (Or.inl hw3)
    have hw4 : 4 ≤ w := by omega
    set m := ((B.erase w) + (C.erase v)).gcd
    have hm_pos : 0 < m := by
      apply multiset_gcd_pos
      · intro h0
        have hc0 := congrArg Multiset.card h0
        have hcb := Multiset.card_erase_add_one hwB
        simp only [Multiset.card_add, Multiset.card_zero] at hc0
        omega
      · intro x hx
        rcases Multiset.mem_add.mp hx with hxb | hxc
        · have := hB2 x (Multiset.mem_of_mem_erase hxb); omega
        · have := hC2 x (Multiset.mem_of_mem_erase hxc); omega
    by_cases hm2 : 2 ≤ m
    · exact h1 d p q s w v B C hd10 hp3 hpq hs2 hd_eq hB hC hB4 hC4 hBC_pq hB6 hC6 hs8
        hmin_s hB2 hC2 hwB hwmax hvC hvmax hv3 hvw (Or.inr hm2)
    have hm1 : m = 1 := by omega
    by_cases hp_eq3 : p = 3
    · exact h2 d p q s w v B C hd10 hp3 hpq hs2 hd_eq hB hC hB4 hC4 hBC_pq hB6 hC6 hs8
        hmin_s hB2 hC2 hwB hwmax hvC hvmax hv3 hvw hw4 hm1 hp_eq3
    have hp4 : 4 ≤ p := by omega
    by_cases h2in : 2 ∈ B ∨ 2 ∈ C
    · exact h3 d p q s w v B C hd10 hp3 hpq hs2 hd_eq hB hC hB4 hC4 hBC_pq hB6 hC6 hs8
        hmin_s hB2 hC2 hwB hwmax hvC hvmax hv3 hvw hw4 hm1 hp4 h2in
    push Not at h2in
    exact h4 d p q s w v B C hd10 hp3 hpq hs2 hd_eq hB hC hB4 hC4 hBC_pq hB6 hC6 hs8
      hmin_s hB2 hC2 hwB hwmax hvC hvmax hv3 hvw hw4 hm1 hp4 h2in.1 h2in.2
  have hdisp_ABC : ∀ {A B₀ C₀ : Multiset ℕ},
      Branch d A → Branch d B₀ → Branch d C₀ →
      4 ≤ A.card → 4 ≤ B₀.card → 4 ≤ C₀.card →
      A.card + B₀.card + C₀.card = d + 2 →
      A.card + 6 ≤ d → B₀.card + 6 ≤ d → C₀.card + 6 ≤ d →
      (B₀.card ≤ A.card ∨ C₀.card ≤ A.card) →
      (A.filter (2 ≤ ·)).card = 2 → 2 ∉ A → 1 ∉ B₀ → 1 ∉ C₀ →
      ∃ x y z : Equiv.Perm (Fin d),
        fullCycleType x = A ∧ fullCycleType y = B₀ ∧ fullCycleType z = C₀ ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro A B₀ C₀ hA hB hC hA4 hB4 hC4 hcs hA6 hB6 hC6 hmin_A hAr2 h2nA h1nB h1nC
    rcases a_split_r2 hA hAr2 with ⟨p, q, hp2, hpq, hA_eq⟩
    set s := A.count 1
    have hp3 : 3 ≤ p := by
      have hpm : p ∈ A := by rw [hA_eq]; exact Multiset.mem_cons_self _ _
      have hne2 : p ≠ 2 := fun h => h2nA (h ▸ hpm)
      omega
    have hA_card : A.card = s + 2 := by
      have := congrArg Multiset.card hA_eq
      simp only [Multiset.card_cons, Multiset.card_replicate] at this
      omega
    have hs2 : 2 ≤ s := by omega
    have hs8 : s + 8 ≤ d := by omega
    have hd_eq : p + q + s = d := by
      have := congrArg Multiset.sum hA_eq
      rw [hA.2.1] at this
      simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one] at this
      omega
    have hBC_pq : B₀.card + C₀.card = p + q := by omega
    have hmin_s : B₀.card ≤ s + 2 ∨ C₀.card ≤ s + 2 := by rwa [← hA_card]
    have hB2 : ∀ x ∈ B₀, 2 ≤ x := fun x hx => by
      have hpos := hB.1 x hx
      have hne1 : x ≠ 1 := fun h => h1nB (h ▸ hx)
      omega
    have hC2 : ∀ y ∈ C₀, 2 ≤ y := fun y hy => by
      have hpos := hC.1 y hy
      have hne1 : y ≠ 1 := fun h => h1nC (h ▸ hy)
      omega
    have hB_ne : B₀ ≠ 0 := Multiset.card_pos.mp (by omega)
    have hC_ne : C₀ ≠ 0 := Multiset.card_pos.mp (by omega)
    rcases multiset_max_exists hB_ne with ⟨w₀, hw₀B, hw₀max⟩
    rcases multiset_max_exists hC_ne with ⟨v₀, hv₀C, hv₀max⟩
    have hw₀3 : 3 ≤ w₀ := max_ge3_of_branch_ge2 hB hB2 hw₀max
    have hv₀3 : 3 ≤ v₀ := max_ge3_of_branch_ge2 hC hC2 hv₀max
    rw [hA_eq]
    by_cases hle : v₀ ≤ w₀
    · exact hdisp_or hp3 hpq hs2 hd_eq hB hC hB4 hC4 hBC_pq hB6 hC6 hs8
        hmin_s hB2 hC2 hw₀B hw₀max hv₀C hv₀max hv₀3 hle
    · exact realizable_swap_bc (hdisp_or hp3 hpq hs2 hd_eq hC hB hC4 hB4
        (by omega) hC6 hB6 hs8 hmin_s.symm hC2 hB2 hv₀C hv₀max hw₀B hw₀max hw₀3 (by omega))
  rcases hr2 with hbr2 | hcr2
  · have h1b : 1 ∈ b := mem_one_of_r2_ge4 hb (by omega) hbr2
    have h1nc : 1 ∉ c := by
      rcases h1bc with ⟨_, h⟩ | ⟨hnb, _⟩
      · exact h
      · exact absurd h1b hnb
    have hres := hdisp_ABC hb hc ha (by omega) (by omega) ha4
      (by omega) (by omega) hc6 (by omega) (Or.inr hab) hbr2 (h2nb hbr2) h1nc h1na
    exact realizable_rot_abc (realizable_rot_abc hres)
  · have h1c : 1 ∈ c := mem_one_of_r2_ge4 hc (by omega) hcr2
    have h1nb : 1 ∉ b := by
      rcases h1bc with ⟨_, hnc⟩ | ⟨h, _⟩
      · exact absurd h1c hnc
      · exact h
    have hres := hdisp_ABC hc ha hb (by omega) ha4 (by omega)
      (by omega) hc6 (by omega) (by omega) (Or.inl (le_trans hab hbc)) hcr2 (h2nc hcr2) h1na h1nb
    exact realizable_rot_abc hres

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
