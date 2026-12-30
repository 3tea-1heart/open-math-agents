import OMAStatements.S_oeis_a207642_c2
import Mathlib

namespace OMA.OEISA207642C2

open OMA.S_oeis_a207642_c2

open OMA.S_oeis_a207642_c2

open Polynomial

theorem prod_expand (k : ℕ) (S : Finset ℕ) :
    ∏ j ∈ S, (1 + (X : ℕ[X]) ^ (k + j)) = ∑ u ∈ S.powerset, X ^ (∑ j ∈ u, (k + j)) := by
  have h : ∀ j ∈ S, (1 + (X : ℕ[X]) ^ (k + j)) = X ^ (k + j) + 1 := by
    intro j _
    rw [add_comm]
  rw [Finset.prod_congr rfl h, Finset.prod_add]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.prod_const_one, mul_one, Finset.prod_pow_eq_pow_sum]

theorem a_eq (N : ℕ) :
    a N = ∑ k ∈ Finset.range (N + 1), ∑ u ∈ (Finset.range k).powerset,
      if N = k + ∑ j ∈ u, (k + j) then 1 else 0 := by
  unfold a
  rw [finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro k _
  rw [prod_expand, Finset.mul_sum, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro u _
  rw [← pow_add, coeff_X_pow]

def PP (n : ℕ) : Finset (Finset ℕ) :=
  (Finset.Ico 1 (n + 1)).powerset.filter (fun t => ∑ j ∈ t, j = n)

theorem mem_PP (n : ℕ) (t : Finset ℕ) :
    t ∈ PP n ↔ t ⊆ Finset.Ico 1 (n + 1) ∧ ∑ j ∈ t, j = n := by
  unfold PP
  rw [Finset.mem_filter, Finset.mem_powerset]

theorem parts_sum_toFinset {n : ℕ} (p : Nat.Partition n) (hp : p.parts.Nodup) :
    ∑ j ∈ p.parts.toFinset, j = n := by
  rw [Finset.sum_eq_multiset_sum, Multiset.toFinset_val, hp.dedup, Multiset.map_id']
  exact p.parts_sum

theorem bijN (n : ℕ) (F : Finset ℕ → ℕ) :
    ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n => p.parts.Nodup), F p.parts.toFinset
      = ∑ t ∈ PP n, F t := by
  apply Finset.sum_bij (fun p _ => p.parts.toFinset)
  · intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    rw [mem_PP]
    refine ⟨?_, parts_sum_toFinset p hp'⟩
    intro j hj
    have hj' := Multiset.mem_toFinset.mp hj
    have h1 := p.parts_pos hj'
    have h2 := Multiset.le_sum_of_mem hj'
    rw [p.parts_sum] at h2
    rw [Finset.mem_Ico]
    omega
  · intro p hp q hq h
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    have h0 : p.parts.toFinset = q.parts.toFinset := h
    have h' := congrArg Finset.val h0
    rw [Multiset.toFinset_val, Multiset.toFinset_val, hp'.dedup, hq'.dedup] at h'
    exact Nat.Partition.ext h'
  · intro t ht
    rw [mem_PP] at ht
    refine ⟨⟨t.val, ?_, ?_⟩, ?_, ?_⟩
    · intro i hi
      have h := ht.1 (Finset.mem_def.mpr hi)
      rw [Finset.mem_Ico] at h
      omega
    · have h := ht.2
      rw [Finset.sum_eq_multiset_sum, Multiset.map_id'] at h
      exact h
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, t.nodup⟩
    · exact Finset.val_toFinset t
  · intro p _
    rfl

abbrev Kc (t : Finset ℕ) : Prop := ∀ x ∈ t, ∀ y ∈ t, x ≤ 1 + 2 * y

abbrev Mn (m : ℕ) (t : Finset ℕ) : Prop := m ∈ t ∧ ∀ x ∈ t, m ≤ x

def Fk (t : Finset ℕ) : ℕ := if Kc t then 1 else 0

theorem b_eq (n : ℕ) : b n = ∑ t ∈ PP n, Fk t := by
  rw [← bijN n Fk]
  unfold b
  rw [Finset.card_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hN : p.parts.Nodup
  · rw [if_pos hN]
    have hiff : (p.parts.Nodup ∧ ∀ x ∈ p.parts, ∀ y ∈ p.parts, x ≤ 1 + 2 * y)
        ↔ Kc p.parts.toFinset := by
      constructor
      · intro h x hx y hy
        exact h.2 x (Multiset.mem_toFinset.mp hx) y (Multiset.mem_toFinset.mp hy)
      · intro h
        exact ⟨hN, fun x hx y hy =>
          h x (Multiset.mem_toFinset.mpr hx) y (Multiset.mem_toFinset.mpr hy)⟩
    unfold Fk
    by_cases hK : Kc p.parts.toFinset
    · rw [if_pos hK, if_pos (hiff.2 hK)]
    · rw [if_neg hK, if_neg (fun h => hK (hiff.1 h))]
  · rw [if_neg hN,
      if_neg (show ¬ (p.parts.Nodup ∧ ∀ x ∈ p.parts, ∀ y ∈ p.parts, x ≤ 1 + 2 * y) from
        fun h => hN h.1)]

theorem min_unique (n : ℕ) (hn : 1 ≤ n) (t : Finset ℕ) (ht : t ∈ PP n) :
    ∑ m ∈ Finset.range (n + 1), (if Mn m t then 1 else 0) = 1 := by
  rw [mem_PP] at ht
  have hne : t.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hs := ht.2
    rw [h, Finset.sum_empty] at hs
    omega
  have hmem := Finset.min'_mem t hne
  have hlt : t.min' hne < n + 1 := by
    have h := ht.1 hmem
    rw [Finset.mem_Ico] at h
    omega
  rw [Finset.sum_eq_single (t.min' hne)]
  · rw [if_pos (show Mn (t.min' hne) t from ⟨hmem, fun x hx => Finset.min'_le t x hx⟩)]
  · intro m _ hm
    have hno : ¬ Mn m t := by
      rintro ⟨h1, h2⟩
      exact hm (le_antisymm (h2 _ hmem) (Finset.min'_le t m h1))
    rw [if_neg hno]
  · intro h
    exact absurd (Finset.mem_range.mpr hlt) h

theorem claimB (n m : ℕ) (hn : 2 ≤ n) :
    (∑ t ∈ PP n, if (Kc t ∧ Mn m t) then 1 else 0)
      = ∑ u ∈ (Finset.range (m + 1)).powerset,
          if n + 1 = m + 1 + ∑ j ∈ u, (m + 1 + j) then 1 else 0 := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    trans 0
    · apply Finset.sum_eq_zero
      intro t ht
      rw [mem_PP] at ht
      have hno : ¬ (Kc t ∧ Mn 0 t) := by
        rintro ⟨_, h1, _⟩
        have h := ht.1 h1
        rw [Finset.mem_Ico] at h
        omega
      rw [if_neg hno]
    · symm
      apply Finset.sum_eq_zero
      intro u hu
      have h1 : ∑ j ∈ u, (0 + 1 + j) ≤ ∑ j ∈ Finset.range (0 + 1), (0 + 1 + j) :=
        Finset.sum_le_sum_of_subset (Finset.mem_powerset.mp hu)
      rw [Finset.sum_range_succ, Finset.sum_range_zero] at h1
      have hno : ¬ (n + 1 = 0 + 1 + ∑ j ∈ u, (0 + 1 + j)) := by omega
      rw [if_neg hno]
  · rw [← Finset.card_filter, ← Finset.card_filter]
    symm
    apply Finset.card_bij (fun u _ => insert m (u.image (fun j => j + (m + 1))))
    · intro u hu
      rw [Finset.mem_filter, Finset.mem_powerset] at hu
      obtain ⟨hsub, heq⟩ := hu
      have hjm : ∀ j ∈ u, j ≤ m := by
        intro j hj
        have h := Finset.mem_range.mp (hsub hj)
        omega
      have hnot : m ∉ u.image (fun j => j + (m + 1)) := by
        intro h
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
        omega
      have hsw : ∑ j ∈ u, (j + (m + 1)) = ∑ j ∈ u, (m + 1 + j) :=
        Finset.sum_congr rfl (fun j _ => by omega)
      have hsum : ∑ x ∈ insert m (u.image (fun j => j + (m + 1))), x = n := by
        rw [Finset.sum_insert hnot,
          Finset.sum_image (fun a _ b _ h => Nat.add_right_cancel h)]
        omega
      have hb : ∀ z ∈ insert m (u.image (fun j => j + (m + 1))), m ≤ z ∧ z ≤ 2 * m + 1 := by
        intro z hz
        rw [Finset.mem_insert, Finset.mem_image] at hz
        rcases hz with hz | ⟨j, hj, hz⟩
        · omega
        · have h := hjm j hj
          omega
      rw [Finset.mem_filter, mem_PP]
      refine ⟨⟨?_, hsum⟩, ?_, Finset.mem_insert_self m _, fun x hx => (hb x hx).1⟩
      · intro x hx
        have h1 := hb x hx
        have h2 : x ≤ ∑ y ∈ insert m (u.image (fun j => j + (m + 1))), y :=
          Finset.single_le_sum (f := fun y => y) (fun i _ => Nat.zero_le _) hx
        rw [Finset.mem_Ico]
        omega
      · intro x hx y hy
        have h1 := hb x hx
        have h2 := hb y hy
        omega
    · intro u hu u' hu' h
      have h' : insert m (u.image (fun j => j + (m + 1)))
          = insert m (u'.image (fun j => j + (m + 1))) := h
      ext j
      have key : ∀ (w : Finset ℕ),
          j ∈ w ↔ j + (m + 1) ∈ insert m (w.image (fun j => j + (m + 1))) := by
        intro w
        rw [Finset.mem_insert, Finset.mem_image]
        constructor
        · intro hj
          exact Or.inr ⟨j, hj, rfl⟩
        · rintro (h1 | ⟨i, hi, h1⟩)
          · omega
          · have e : i = j := by omega
            rw [← e]
            exact hi
      rw [key u, key u', h']
    · intro t ht
      rw [Finset.mem_filter, mem_PP] at ht
      obtain ⟨⟨hsub, hsum⟩, hK, hmt, hmin⟩ := ht
      have hE : ∀ x ∈ t.erase m, m + 1 ≤ x ∧ x ≤ 2 * m + 1 := by
        intro x hx
        have hx' := Finset.mem_erase.mp hx
        have h1 := hmin x hx'.2
        have h2 := hK x hx'.2 m hmt
        have h3 := hx'.1
        omega
      have e2 : m + ∑ x ∈ t.erase m, x = ∑ x ∈ t, x :=
        Finset.add_sum_erase t (fun x => x) hmt
      refine ⟨(t.erase m).image (fun x => x - (m + 1)), ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨?_, ?_⟩
        · intro j hj
          obtain ⟨x, hx, hxj⟩ := Finset.mem_image.mp hj
          have h := hE x hx
          rw [Finset.mem_range]
          omega
        · have e1 : ∑ x ∈ t.erase m, (m + 1 + (x - (m + 1))) = ∑ x ∈ t.erase m, x :=
            Finset.sum_congr rfl (fun x hx => by
              have h := hE x hx
              omega)
          rw [Finset.sum_image (fun a ha b hb h => by
            have h' : a - (m + 1) = b - (m + 1) := h
            have h1 := hE a ha
            have h2 := hE b hb
            omega), e1]
          omega
      · show insert m (((t.erase m).image (fun x => x - (m + 1))).image
          (fun j => j + (m + 1))) = t
        have e3 : ((t.erase m).image (fun x => x - (m + 1))).image (fun j => j + (m + 1))
            = t.erase m := by
          ext y
          rw [Finset.mem_image]
          constructor
          · rintro ⟨z, hz, hzy⟩
            obtain ⟨x, hx, hxz⟩ := Finset.mem_image.mp hz
            have h := hE x hx
            have e : x = y := by omega
            rw [← e]
            exact hx
          · intro hy
            have h := hE y hy
            exact ⟨y - (m + 1), Finset.mem_image.mpr ⟨y, hy, rfl⟩, by omega⟩
        rw [e3, Finset.insert_erase hmt]

theorem main' : 
    ∀ n : ℕ, 2 ≤ n → a (n + 1) = b n
    := by
  intro n hn
  rw [a_eq (n + 1), b_eq n, Finset.sum_range_succ']
  have hG0 : (∑ u ∈ (Finset.range 0).powerset,
      if n + 1 = 0 + ∑ j ∈ u, (0 + j) then 1 else 0) = 0 := by
    simp
  rw [hG0, add_zero]
  have hR : ∑ t ∈ PP n, Fk t
      = ∑ m ∈ Finset.range (n + 1), ∑ t ∈ PP n, (if (Kc t ∧ Mn m t) then 1 else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t ht
    have h1 := min_unique n (by omega) t ht
    unfold Fk
    by_cases hK : Kc t
    · have h2 : ∑ m ∈ Finset.range (n + 1), (if (Kc t ∧ Mn m t) then 1 else 0)
          = ∑ m ∈ Finset.range (n + 1), (if Mn m t then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro m _
        by_cases hM : Mn m t
        · rw [if_pos hM, if_pos (show Kc t ∧ Mn m t from ⟨hK, hM⟩)]
        · rw [if_neg hM, if_neg (show ¬ (Kc t ∧ Mn m t) from fun h => hM h.2)]
      rw [if_pos hK, h2, h1]
    · rw [if_neg hK]
      symm
      apply Finset.sum_eq_zero
      intro m _
      rw [if_neg (show ¬ (Kc t ∧ Mn m t) from fun h => hK h.1)]
  rw [hR]
  apply Finset.sum_congr rfl
  intro m _
  exact (claimB n m hn).symm

end OMA.OEISA207642C2

theorem OMA.solution : type_of% @OMA.S_oeis_a207642_c2.main := by
  exact OMA.OEISA207642C2.main'
