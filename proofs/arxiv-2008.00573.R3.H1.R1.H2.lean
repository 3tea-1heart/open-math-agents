import OMAReductions.R_arxiv_2008_00573_R3_H1_R1
import Mathlib

-- Credit: @GusEllerm

namespace OMA.P_arxiv_2008_00573_R3_H1_R1_H2

open OMA.S_arxiv_2008_00573 Finset

private lemma exists_half_edges {m : ℕ} :
    ∀ (N : ℕ) (r : Fin m → ℕ), (∑ j, r j) = N →
      ∃ h : Fin N → Fin m, ∀ j : Fin m, (univ.filter fun i => h i = j).card = r j
  | 0, r, hsum => by
    refine ⟨Fin.elim0, fun j => ?_⟩
    have hj : r j = 0 := by
      have hle : r j ≤ ∑ x, r x := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)
      omega
    simp [hj]
  | N + 1, r, hsum => by
    have hex : ∃ j0 : Fin m, 0 < r j0 := by
      by_contra hall
      push Not at hall
      have hz : ∑ j : Fin m, r j = 0 := sum_eq_zero (fun j _ => Nat.le_zero.mp (hall j))
      omega
    obtain ⟨j0, hj0⟩ := hex
    let r' : Fin m → ℕ := fun j => if j = j0 then r j - 1 else r j
    have hsum' : (∑ j, r' j) = N := by
      have hadd : (∑ j, r' j) + 1 = ∑ j, r j := by
        rw [← sum_erase_add _ r' (mem_univ j0), ← sum_erase_add _ r (mem_univ j0)]
        have hcong : ∑ x ∈ univ.erase j0, r' x = ∑ x ∈ univ.erase j0, r x :=
          sum_congr rfl fun x hx => if_neg (mem_erase.mp hx).1
        rw [hcong]
        simp only [r', if_pos rfl]
        omega
      omega
    obtain ⟨h', hh'⟩ := exists_half_edges N r' hsum'
    let h : Fin (N + 1) → Fin m := Fin.cons j0 h'
    refine ⟨h, fun j => ?_⟩
    have hcard : (univ.filter fun i : Fin (N + 1) => h i = j).card =
        (univ.filter fun i : Fin N => h' i = j).card + (if j0 = j then 1 else 0) := by
      rw [Fin.card_filter_univ_succ']
      simp only [h, Fin.cons_zero, Fin.cons_succ]
      split_ifs <;> omega
    rw [hcard, hh' j]
    dsimp only [r']
    by_cases hjj : j = j0
    · subst hjj
      simp only [ite_true]
      omega
    · have hne : j0 ≠ j := fun heq => hjj heq.symm
      simp [hjj, hne]

private lemma exists_multigraph_of_sum {m k : ℕ} (r : Fin m → ℕ) (hsum : (∑ j, r j) = 2 * k) :
    ∃ (a b : Fin k → Fin m),
      ∀ j : Fin m, (univ.filter fun i => a i = j).card + (univ.filter fun i => b i = j).card = r j := by
  obtain ⟨h, hh⟩ := exists_half_edges (2 * k) r hsum
  let a : Fin k → Fin m := fun i => h ⟨2 * i.val, by omega⟩
  let b : Fin k → Fin m := fun i => h ⟨2 * i.val + 1, by omega⟩
  refine ⟨a, b, fun j => ?_⟩
  rw [← hh j]
  have hpart : (univ.filter fun idx : Fin (2 * k) => h idx = j).card =
      ((univ.filter fun idx : Fin (2 * k) => h idx = j).filter fun idx => idx.val % 2 = 0).card +
      ((univ.filter fun idx : Fin (2 * k) => h idx = j).filter fun idx => idx.val % 2 ≠ 0).card :=
    (card_filter_add_card_filter_not _).symm
  rw [hpart]
  congr 1
  · refine card_bij (fun i _ => (⟨2 * i.val, by omega⟩ : Fin (2 * k))) ?_ ?_ ?_
    · intro i hi
      simp only [mem_filter, mem_univ, true_and, a] at hi ⊢
      exact ⟨hi, by omega⟩
    · intro i1 _ i2 _ heq
      ext
      have := congrArg Fin.val heq
      dsimp only at this
      omega
    · intro idx hidx
      simp only [mem_filter, mem_univ, true_and] at hidx
      refine ⟨⟨idx.val / 2, by omega⟩, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and, a]
        convert hidx.1 using 2
        ext
        dsimp only
        omega
      · ext
        dsimp only
        omega
  · refine card_bij (fun i _ => (⟨2 * i.val + 1, by omega⟩ : Fin (2 * k))) ?_ ?_ ?_
    · intro i hi
      simp only [mem_filter, mem_univ, true_and, b] at hi ⊢
      exact ⟨hi, by omega⟩
    · intro i1 _ i2 _ heq
      ext
      have := congrArg Fin.val heq
      dsimp only at this
      omega
    · intro idx hidx
      simp only [mem_filter, mem_univ, true_and] at hidx
      refine ⟨⟨idx.val / 2, by omega⟩, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and, b]
        convert hidx.1 using 2
        ext
        dsimp only
        omega
      · ext
        dsimp only
        omega

private lemma exists_connected_multigraph :
    ∀ (m : ℕ), 0 < m → ∀ (e : ℕ) (t : Fin m → ℕ),
      (∀ j, 0 < t j) → (∑ j, t j) = 2 * e → m ≤ e + 1 →
      ∃ (a b : Fin e → Fin m),
        (∀ j : Fin m, (univ.filter fun i => a i = j).card + (univ.filter fun i => b i = j).card = t j) ∧
        (∀ g : Fin m → Bool, (∀ i : Fin e, g (a i) = g (b i)) → ∀ x y : Fin m, g x = g y)
  | 0, hm, _, _, _, _, _ => by omega
  | 1, _, e, t, _, hsum, _ => by
    refine ⟨fun _ => 0, fun _ => 0, ?_, ?_⟩
    · intro j
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      simp only [Fin.sum_univ_one] at hsum
      simp only [filter_true, card_univ, Fintype.card_fin]
      omega
    · intro g _ x y
      rw [Subsingleton.elim x y]
  | m + 2, _, e, t, ht, hsum, hme => by
    by_cases hleaf : ∃ x : Fin (m + 2), t x = 1
    · obtain ⟨x, hx⟩ := hleaf
      by_cases hbig : ∃ y : Fin (m + 2), 2 ≤ t y
      · obtain ⟨y, hy⟩ := hbig
        have hxy : y ≠ x := by
          intro heq
          subst heq
          omega
        obtain ⟨y0, hy0⟩ := Fin.exists_succAbove_eq hxy
        have he1 : 1 ≤ e := by
          have hsum_ge : m + 2 ≤ ∑ j, t j := by
            calc m + 2 = ∑ _j : Fin (m + 2), 1 := by simp
              _ ≤ ∑ j, t j := sum_le_sum fun j _ => ht j
          omega
        let e' := e - 1
        have he_eq : e = e' + 1 := by omega
        let t' : Fin (m + 1) → ℕ := fun z =>
          if z = y0 then t (x.succAbove z) - 1 else t (x.succAbove z)
        have ht' : ∀ z, 0 < t' z := by
          intro z
          dsimp only [t']
          split_ifs with hz
          · subst hz; rw [hy0]; omega
          · exact ht _
        have hsum' : (∑ z, t' z) = 2 * e' := by
          have h1 : ∑ z : Fin (m + 1), t (x.succAbove z) = (∑ w : Fin (m + 2), t w) - t x := by
            rw [Fin.sum_univ_succAbove t x]
            omega
          have h2 : (∑ z, t' z) + 1 = ∑ z, t (x.succAbove z) := by
            rw [← sum_erase_add _ t' (mem_univ y0),
              ← sum_erase_add _ (fun z => t (x.succAbove z)) (mem_univ y0)]
            have hcong : ∑ z ∈ univ.erase y0, t' z =
                ∑ z ∈ univ.erase y0, t (x.succAbove z) :=
              sum_congr rfl fun z hz => if_neg (mem_erase.mp hz).1
            rw [hcong]
            simp only [t', if_pos rfl, hy0]
            omega
          omega
        obtain ⟨a', b', hdeg', hconn'⟩ :=
          exists_connected_multigraph (m + 1) (by omega) e' t' ht' hsum' (by omega)
        let a : Fin e → Fin (m + 2) := fun i =>
          if hi : i.val < e' then x.succAbove (a' ⟨i.val, hi⟩) else x
        let b : Fin e → Fin (m + 2) := fun i =>
          if hi : i.val < e' then x.succAbove (b' ⟨i.val, hi⟩) else y
        refine ⟨a, b, ?_, ?_⟩
        · intro w
          have ha_split : (univ.filter fun i : Fin e => a i = w).card =
              (univ.filter fun i : Fin e' => x.succAbove (a' i) = w).card +
              (if x = w then 1 else 0) := by
            have hp := (card_filter_add_card_filter_not (s := univ.filter fun i : Fin e => a i = w)
              (p := fun i : Fin e => i.val < e')).symm
            rw [hp]
            congr 1
            · refine card_bij (fun i hi => ⟨i.val, (mem_filter.mp hi).2⟩) ?_ ?_ ?_
              · intro i hi
                simp only [mem_filter, mem_univ, true_and] at hi ⊢
                simpa [a, hi.2] using hi.1
              · intro i1 _ i2 _ heq
                exact Fin.ext (congrArg (Fin.val : Fin e' → ℕ) heq)
              · intro i hi
                simp only [mem_filter, mem_univ, true_and] at hi
                refine ⟨⟨i.val, by omega⟩, ?_, by ext; rfl⟩
                simp only [mem_filter, mem_univ, true_and, a, i.isLt, dite_true]
                exact ⟨hi, trivial⟩
            · by_cases hxw : x = w
              · rw [if_pos hxw]
                have hsing : ((univ.filter fun i : Fin e => a i = w).filter fun i => ¬ i.val < e') =
                    {⟨e', by omega⟩} := by
                  ext i
                  simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
                  constructor
                  · rintro ⟨_, hge⟩; omega
                  · intro hi
                    refine ⟨?_, by omega⟩
                    simp only [a, show ¬ i.val < e' by omega, dite_false]
                    exact congrArg Fin.val hxw
                rw [hsing, card_singleton]
              · rw [if_neg hxw]
                rw [card_eq_zero, filter_eq_empty_iff]
                intro i hi hge
                simp only [mem_filter, mem_univ, true_and, a, hge, dite_false] at hi
                exact hxw hi
          have hb_split : (univ.filter fun i : Fin e => b i = w).card =
              (univ.filter fun i : Fin e' => x.succAbove (b' i) = w).card +
              (if y = w then 1 else 0) := by
            have hp := (card_filter_add_card_filter_not (s := univ.filter fun i : Fin e => b i = w)
              (p := fun i : Fin e => i.val < e')).symm
            rw [hp]
            congr 1
            · refine card_bij (fun i hi => ⟨i.val, (mem_filter.mp hi).2⟩) ?_ ?_ ?_
              · intro i hi
                simp only [mem_filter, mem_univ, true_and] at hi ⊢
                simpa [b, hi.2] using hi.1
              · intro i1 _ i2 _ heq
                exact Fin.ext (congrArg (Fin.val : Fin e' → ℕ) heq)
              · intro i hi
                simp only [mem_filter, mem_univ, true_and] at hi
                refine ⟨⟨i.val, by omega⟩, ?_, by ext; rfl⟩
                simp only [mem_filter, mem_univ, true_and, b, i.isLt, dite_true]
                exact ⟨hi, trivial⟩
            · by_cases hyw : y = w
              · rw [if_pos hyw]
                have hsing : ((univ.filter fun i : Fin e => b i = w).filter fun i => ¬ i.val < e') =
                    {⟨e', by omega⟩} := by
                  ext i
                  simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
                  constructor
                  · rintro ⟨_, hge⟩; omega
                  · intro hi
                    refine ⟨?_, by omega⟩
                    simp only [b, show ¬ i.val < e' by omega, dite_false]
                    exact congrArg Fin.val hyw
                rw [hsing, card_singleton]
              · rw [if_neg hyw]
                rw [card_eq_zero, filter_eq_empty_iff]
                intro i hi hge
                simp only [mem_filter, mem_univ, true_and, b, hge, dite_false] at hi
                exact hyw hi
          rw [ha_split, hb_split]
          by_cases hwx : w = x
          · rw [hwx]
            have h1 : (univ.filter fun i : Fin e' => x.succAbove (a' i) = x).card = 0 := by
              rw [card_eq_zero, filter_eq_empty_iff]
              intro i _; exact Fin.succAbove_ne x (a' i)
            have h2 : (univ.filter fun i : Fin e' => x.succAbove (b' i) = x).card = 0 := by
              rw [card_eq_zero, filter_eq_empty_iff]
              intro i _; exact Fin.succAbove_ne x (b' i)
            rw [h1, h2, if_pos rfl, if_neg hxy, hx]
          · obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hwx
            have h1 : (univ.filter fun i : Fin e' => x.succAbove (a' i) = x.succAbove z) =
                (univ.filter fun i : Fin e' => a' i = z) := by
              ext i; simp [(Fin.succAbove_right_injective).eq_iff]
            have h2 : (univ.filter fun i : Fin e' => x.succAbove (b' i) = x.succAbove z) =
                (univ.filter fun i : Fin e' => b' i = z) := by
              ext i; simp [(Fin.succAbove_right_injective).eq_iff]
            rw [h1, h2, if_neg (Ne.symm hwx)]
            have hd := hdeg' z
            dsimp only [t'] at hd
            by_cases hzy : z = y0
            · subst hzy
              rw [if_pos hy0.symm, hy0]
              simp only [ite_true, hy0] at hd
              omega
            · have hyne : y ≠ x.succAbove z := by
                rw [← hy0]
                exact fun heq => hzy ((Fin.succAbove_right_injective heq).symm)
              rw [if_neg hyne]
              simp only [if_neg hzy] at hd
              omega
        · intro g hg u v
          have hg' : ∀ i : Fin e', g (x.succAbove (a' i)) = g (x.succAbove (b' i)) := by
            intro i
            have hi := hg ⟨i.val, by omega⟩
            simpa [a, b, i.isLt] using hi
          have hconst' : ∀ z1 z2 : Fin (m + 1), g (x.succAbove z1) = g (x.succAbove z2) :=
            hconn' (fun z => g (x.succAbove z)) hg'
          have hxy_g : g x = g y := by
            have hi := hg ⟨e', by omega⟩
            simpa [a, b] using hi
          have hall_y : ∀ w : Fin (m + 2), g w = g y := by
            intro w
            by_cases hwx : w = x
            · subst hwx; exact hxy_g
            · obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hwx
              rw [← hy0]
              exact hconst' z y0
          rw [hall_y u, hall_y v]
      · push Not at hbig
        have hall1 : ∀ j : Fin (m + 2), t j = 1 := by
          intro j
          have h1 := ht j
          have h2 := hbig j
          omega
        have hsum1 : ∑ j : Fin (m + 2), t j = m + 2 := by
          calc ∑ j : Fin (m + 2), t j = ∑ _j : Fin (m + 2), 1 := sum_congr rfl fun j _ => hall1 j
            _ = m + 2 := by simp
        have hm0 : m = 0 := by omega
        have he1 : e = 1 := by omega
        subst hm0 he1
        refine ⟨fun _ => ⟨0, by decide⟩, fun _ => ⟨1, by decide⟩, ?_, ?_⟩
        · intro j
          rw [hall1 j]
          fin_cases j <;> decide
        · intro g hg u v
          have h01 : g ⟨0, by decide⟩ = g ⟨1, by decide⟩ := hg ⟨0, by decide⟩
          fin_cases u <;> fin_cases v <;> first | rfl | exact h01 | exact h01.symm
    · push Not at hleaf
      have hge2 : ∀ j : Fin (m + 2), 2 ≤ t j := by
        intro j
        have h1 := ht j
        have h2 := hleaf j
        omega
      have he_gt : m + 1 < e := by
        have hsum_ge : 2 * (m + 2) ≤ ∑ j : Fin (m + 2), t j := by
          calc 2 * (m + 2) = ∑ _j : Fin (m + 2), 2 := by simp [mul_comm]
            _ ≤ ∑ j : Fin (m + 2), t j := sum_le_sum fun j _ => hge2 j
        omega
      let k := e - (m + 1)
      let pdeg : Fin (m + 2) → ℕ := fun j =>
        (if j.val < m + 1 then 1 else 0) + (if 0 < j.val then 1 else 0)
      let r : Fin (m + 2) → ℕ := fun j => t j - pdeg j
      have hpdeg_le : ∀ j : Fin (m + 2), pdeg j ≤ 2 := by
        intro j; dsimp only [pdeg]; split_ifs <;> omega
      have hpdeg_sum : (∑ j : Fin (m + 2), pdeg j) = 2 * (m + 1) := by
        dsimp only [pdeg]
        rw [sum_add_distrib]
        have h1 : (∑ j : Fin (m + 2), if j.val < m + 1 then (1 : ℕ) else 0) = m + 1 := by
          rw [sum_boole, Nat.cast_id]
          have hcard : (univ.filter fun j : Fin (m + 2) => j.val < m + 1).card =
              (univ : Finset (Fin (m + 1))).card := by
            refine card_bij (fun j hj => ⟨j.val, (mem_filter.mp hj).2⟩) ?_ ?_ ?_
            · intro _ _; exact mem_univ _
            · intro j1 _ j2 _ heq; exact Fin.ext (congrArg (Fin.val : Fin (m + 1) → ℕ) heq)
            · intro j _
              refine ⟨⟨j.val, by omega⟩, ?_, by ext; rfl⟩
              simp only [mem_filter, mem_univ, true_and]
              exact j.isLt
          rw [hcard, card_univ, Fintype.card_fin]
        have h2 : (∑ j : Fin (m + 2), if 0 < j.val then (1 : ℕ) else 0) = m + 1 := by
          rw [sum_boole, Nat.cast_id]
          have hcard : (univ.filter fun j : Fin (m + 2) => 0 < j.val).card =
              (univ : Finset (Fin (m + 1))).card := by
            refine card_bij (fun j hj => ⟨j.val - 1, by have := (mem_filter.mp hj).2; omega⟩) ?_ ?_ ?_
            · intro _ _; exact mem_univ _
            · intro j1 hj1 j2 hj2 heq
              have h1' := (mem_filter.mp hj1).2
              have h2' := (mem_filter.mp hj2).2
              have := congrArg Fin.val heq
              dsimp only at this
              ext; omega
            · intro j _
              refine ⟨⟨j.val + 1, by omega⟩, ?_, by ext; dsimp only; omega⟩
              simp only [mem_filter, mem_univ, true_and]
              show 0 < j.val + 1
              omega
          rw [hcard, card_univ, Fintype.card_fin]
        omega
      have hr_sum : (∑ j : Fin (m + 2), r j) = 2 * k := by
        have hadd : (∑ j : Fin (m + 2), r j) + (∑ j : Fin (m + 2), pdeg j) =
            ∑ j : Fin (m + 2), t j := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun j _ => ?_
          have h1 := hge2 j
          have h2 := hpdeg_le j
          dsimp only [r]
          omega
        omega
      obtain ⟨a_rem, b_rem, hdeg_rem⟩ := exists_multigraph_of_sum r hr_sum
      let a : Fin e → Fin (m + 2) := fun i =>
        if hi : i.val < m + 1 then ⟨i.val, by omega⟩ else a_rem ⟨i.val - (m + 1), by omega⟩
      let b : Fin e → Fin (m + 2) := fun i =>
        if hi : i.val < m + 1 then ⟨i.val + 1, by omega⟩ else b_rem ⟨i.val - (m + 1), by omega⟩
      refine ⟨a, b, ?_, ?_⟩
      · intro j
        have ha_split : (univ.filter fun i : Fin e => a i = j).card =
            (if j.val < m + 1 then 1 else 0) + (univ.filter fun i : Fin k => a_rem i = j).card := by
          have hp := (card_filter_add_card_filter_not (s := univ.filter fun i : Fin e => a i = j)
            (p := fun i : Fin e => i.val < m + 1)).symm
          rw [hp]
          congr 1
          · by_cases hj : j.val < m + 1
            · rw [if_pos hj]
              have hsing : ((univ.filter fun i : Fin e => a i = j).filter fun i => i.val < m + 1) =
                  {⟨j.val, by omega⟩} := by
                ext i
                simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
                constructor
                · rintro ⟨hai, hi⟩
                  simp only [a, hi, dite_true] at hai
                  exact hai
                · intro hi
                  refine ⟨?_, by omega⟩
                  simp only [a, show i.val < m + 1 by omega, dite_true]
                  exact hi
              rw [hsing, card_singleton]
            · rw [if_neg hj]
              rw [card_eq_zero, filter_eq_empty_iff]
              intro i hi hlt
              simp only [mem_filter, mem_univ, true_and, a, hlt, dite_true, Fin.ext_iff] at hi
              omega
          · refine card_bij (fun i hi => ⟨i.val - (m + 1), by have := (mem_filter.mp hi).2; have := i.isLt; omega⟩) ?_ ?_ ?_
            · intro i hi
              simp only [mem_filter, mem_univ, true_and] at hi ⊢
              have hnot : ¬ i.val < m + 1 := hi.2
              have h1' := hi.1
              simp only [a, hnot, dite_false] at h1'
              exact h1'
            · intro i1 hi1 i2 hi2 heq
              have h1' := (mem_filter.mp hi1).2
              have h2' := (mem_filter.mp hi2).2
              have := congrArg Fin.val heq
              dsimp only at this
              ext; omega
            · intro i hi
              simp only [mem_filter, mem_univ, true_and] at hi
              refine ⟨⟨i.val + (m + 1), by have := i.isLt; omega⟩, ?_, by ext; dsimp only; omega⟩
              simp only [mem_filter, mem_univ, true_and]
              refine ⟨?_, by omega⟩
              simp only [a, show ¬ (i.val + (m + 1) < m + 1) by omega, dite_false]
              have heq_idx : (⟨i.val + (m + 1) - (m + 1), by have := i.isLt; omega⟩ : Fin k) = i := by
                ext; dsimp only; omega
              rw [heq_idx]
              exact hi
        have hb_split : (univ.filter fun i : Fin e => b i = j).card =
            (if 0 < j.val then 1 else 0) + (univ.filter fun i : Fin k => b_rem i = j).card := by
          have hp := (card_filter_add_card_filter_not (s := univ.filter fun i : Fin e => b i = j)
            (p := fun i : Fin e => i.val < m + 1)).symm
          rw [hp]
          congr 1
          · by_cases hj : 0 < j.val
            · rw [if_pos hj]
              have hsing : ((univ.filter fun i : Fin e => b i = j).filter fun i => i.val < m + 1) =
                  {⟨j.val - 1, by omega⟩} := by
                ext i
                simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
                constructor
                · rintro ⟨hbi, hi⟩
                  simp only [b, hi, dite_true] at hbi
                  omega
                · intro hi
                  refine ⟨?_, by omega⟩
                  simp only [b, show i.val < m + 1 by omega, dite_true]
                  omega
              rw [hsing, card_singleton]
            · rw [if_neg hj]
              rw [card_eq_zero, filter_eq_empty_iff]
              intro i hi hlt
              simp only [mem_filter, mem_univ, true_and, b, hlt, dite_true, Fin.ext_iff] at hi
              omega
          · refine card_bij (fun i hi => ⟨i.val - (m + 1), by have := (mem_filter.mp hi).2; have := i.isLt; omega⟩) ?_ ?_ ?_
            · intro i hi
              simp only [mem_filter, mem_univ, true_and] at hi ⊢
              have hnot : ¬ i.val < m + 1 := hi.2
              have h1' := hi.1
              simp only [b, hnot, dite_false] at h1'
              exact h1'
            · intro i1 hi1 i2 hi2 heq
              have h1' := (mem_filter.mp hi1).2
              have h2' := (mem_filter.mp hi2).2
              have := congrArg Fin.val heq
              dsimp only at this
              ext; omega
            · intro i hi
              simp only [mem_filter, mem_univ, true_and] at hi
              refine ⟨⟨i.val + (m + 1), by have := i.isLt; omega⟩, ?_, by ext; dsimp only; omega⟩
              simp only [mem_filter, mem_univ, true_and]
              refine ⟨?_, by omega⟩
              simp only [b, show ¬ (i.val + (m + 1) < m + 1) by omega, dite_false]
              have heq_idx : (⟨i.val + (m + 1) - (m + 1), by have := i.isLt; omega⟩ : Fin k) = i := by
                ext; dsimp only; omega
              rw [heq_idx]
              exact hi
        rw [ha_split, hb_split]
        have hrem := hdeg_rem j
        have h1 := hge2 j
        have h2 := hpdeg_le j
        dsimp only [r, pdeg] at hrem h2
        omega
      · intro g hg u v
        have hzero : ∀ s : ℕ, ∀ hs : s < m + 2, g ⟨s, hs⟩ = g ⟨0, by omega⟩ := by
          intro s
          induction s with
          | zero => intro _; rfl
          | succ s ih =>
            intro hs
            have hstep := hg ⟨s, by omega⟩
            simp only [a, b, show s < m + 1 by omega, dite_true] at hstep
            exact hstep.symm.trans (ih (by omega))
        rw [hzero u.val u.isLt, hzero v.val v.isLt]

private lemma h2_proof :
    ∀ (e m : ℕ), 0 < m →
      ∀ (d : Fin 1 → ℕ) (t : Fin m → ℕ), (∀ i, 0 < d i) → (∀ j, 0 < t j) →
      (∑ i, d i) = 2 * e → (∑ j, t j) = 2 * e → 1 + m < e → Odd (1 + m + e) →
      ∃ (p q : Flag e → Flag e) (v : Flag e → Fin 1) (f : Flag e → Fin m),
        Function.Involutive p ∧ Function.Involutive q ∧
        (∀ x, p x ≠ x ∧ q x ≠ x ∧ p (q x) = q (p x) ∧ p (q x) ≠ x) ∧
        (∀ x, v (p x) = v x ∧ f (q x) = f x) ∧
        (∀ i, (univ.filter fun x => v x = i).card = 2 * d i) ∧
        (∀ j, (univ.filter fun x => f x = j).card = 2 * t j) ∧
        (∀ c : Fin 1 × Fin m, Even (univ.filter fun x => (v x, f x) = c).card) ∧
        (∀ u : Flag e → Bool, (∀ x y, (v x, f x) = (v y, f y) → u x = u y) →
          ((∀ x, u (p x) = u x) → ∀ x y, v x = v y → u x = u y) ∧
          ((∀ x, u (q x) = u x) → ∀ x y, f x = f y → u x = u y)) ∧
        (∀ u : Flag e → Bool, (∀ x y, v x = v y → u x = u y) →
          (∀ x y, f x = f y → u x = u y) → ∀ x y, u x = u y) := by
  intro e m hm d t _ ht hsd hst hme _
  obtain ⟨a, b, hdeg, hconn⟩ := exists_connected_multigraph m hm e t ht hst (by omega)
  let p : Flag e → Flag e := fun x =>
    ⟨4 * (x.val / 4) + (if x.val % 2 = 0 then x.val % 4 + 1 else x.val % 4 - 1), by
      have := x.isLt; split_ifs <;> omega⟩
  let q : Flag e → Flag e := fun x =>
    ⟨4 * (x.val / 4) + (if x.val % 4 < 2 then x.val % 4 + 2 else x.val % 4 - 2), by
      have := x.isLt; split_ifs <;> omega⟩
  let v : Flag e → Fin 1 := fun _ => 0
  let f : Flag e → Fin m := fun x =>
    if x.val % 2 = 0 then a ⟨x.val / 4, by have := x.isLt; omega⟩
    else b ⟨x.val / 4, by have := x.isLt; omega⟩
  have hf_card : ∀ j : Fin m, (univ.filter fun x : Flag e => f x = j).card = 2 * t j := by
    intro j
    have hpart := (card_filter_add_card_filter_not (s := univ.filter fun x : Flag e => f x = j)
      (p := fun x : Flag e => x.val % 2 = 0)).symm
    rw [hpart]
    have h0 : ((univ.filter fun x : Flag e => f x = j).filter fun x => x.val % 2 = 0).card =
        2 * (univ.filter fun i : Fin e => a i = j).card := by
      have hp2 := (card_filter_add_card_filter_not
        (s := (univ.filter fun x : Flag e => f x = j).filter fun x => x.val % 2 = 0)
        (p := fun x : Flag e => x.val % 4 = 0)).symm
      rw [hp2, two_mul]
      congr 1
      · refine card_bij (fun x _ => ⟨x.val / 4, by have := x.isLt; omega⟩) ?_ ?_ ?_
        · intro x hx
          simp only [mem_filter, mem_univ, true_and] at hx ⊢
          simpa [f, hx.1.2] using hx.1.1
        · intro x1 hx1 x2 hx2 heq
          simp only [mem_filter, mem_univ, true_and] at hx1 hx2
          have := congrArg Fin.val heq
          dsimp only at this
          ext; omega
        · intro i hi
          simp only [mem_filter, mem_univ, true_and] at hi
          refine ⟨⟨4 * i.val, by have := i.isLt; omega⟩, ?_, by ext; dsimp only; omega⟩
          simp only [mem_filter, mem_univ, true_and]
          refine ⟨⟨?_, by omega⟩, by omega⟩
          simp only [f, show (4 * i.val) % 2 = 0 by omega, ite_true]
          have hdiv : (⟨(4 * i.val) / 4, by have := i.isLt; omega⟩ : Fin e) = i := by
            ext; dsimp only; omega
          rw [hdiv]; exact hi
      · refine card_bij (fun x _ => ⟨x.val / 4, by have := x.isLt; omega⟩) ?_ ?_ ?_
        · intro x hx
          simp only [mem_filter, mem_univ, true_and] at hx ⊢
          simpa [f, hx.1.2] using hx.1.1
        · intro x1 hx1 x2 hx2 heq
          simp only [mem_filter, mem_univ, true_and] at hx1 hx2
          have := congrArg Fin.val heq
          dsimp only at this
          ext; omega
        · intro i hi
          simp only [mem_filter, mem_univ, true_and] at hi
          refine ⟨⟨4 * i.val + 2, by have := i.isLt; omega⟩, ?_, by ext; dsimp only; omega⟩
          simp only [mem_filter, mem_univ, true_and]
          refine ⟨⟨?_, by omega⟩, by omega⟩
          simp only [f, show (4 * i.val + 2) % 2 = 0 by omega, ite_true]
          have hdiv : (⟨(4 * i.val + 2) / 4, by have := i.isLt; omega⟩ : Fin e) = i := by
            ext; dsimp only; omega
          rw [hdiv]; exact hi
    have h1 : ((univ.filter fun x : Flag e => f x = j).filter fun x => ¬ x.val % 2 = 0).card =
        2 * (univ.filter fun i : Fin e => b i = j).card := by
      have hp2 := (card_filter_add_card_filter_not
        (s := (univ.filter fun x : Flag e => f x = j).filter fun x => ¬ x.val % 2 = 0)
        (p := fun x : Flag e => x.val % 4 = 1)).symm
      rw [hp2, two_mul]
      congr 1
      · refine card_bij (fun x _ => ⟨x.val / 4, by have := x.isLt; omega⟩) ?_ ?_ ?_
        · intro x hx
          simp only [mem_filter, mem_univ, true_and] at hx ⊢
          simpa [f, hx.1.2] using hx.1.1
        · intro x1 hx1 x2 hx2 heq
          simp only [mem_filter, mem_univ, true_and] at hx1 hx2
          have := congrArg Fin.val heq
          dsimp only at this
          ext; omega
        · intro i hi
          simp only [mem_filter, mem_univ, true_and] at hi
          refine ⟨⟨4 * i.val + 1, by have := i.isLt; omega⟩, ?_, by ext; dsimp only; omega⟩
          simp only [mem_filter, mem_univ, true_and]
          refine ⟨⟨?_, by omega⟩, by omega⟩
          simp only [f, show ¬ (4 * i.val + 1) % 2 = 0 by omega, ite_false]
          have hdiv : (⟨(4 * i.val + 1) / 4, by have := i.isLt; omega⟩ : Fin e) = i := by
            ext; dsimp only; omega
          rw [hdiv]; exact hi
      · refine card_bij (fun x _ => ⟨x.val / 4, by have := x.isLt; omega⟩) ?_ ?_ ?_
        · intro x hx
          simp only [mem_filter, mem_univ, true_and] at hx ⊢
          simpa [f, hx.1.2] using hx.1.1
        · intro x1 hx1 x2 hx2 heq
          simp only [mem_filter, mem_univ, true_and] at hx1 hx2
          have := congrArg Fin.val heq
          dsimp only at this
          ext; omega
        · intro i hi
          simp only [mem_filter, mem_univ, true_and] at hi
          refine ⟨⟨4 * i.val + 3, by have := i.isLt; omega⟩, ?_, by ext; dsimp only; omega⟩
          simp only [mem_filter, mem_univ, true_and]
          refine ⟨⟨?_, by omega⟩, by omega⟩
          simp only [f, show ¬ (4 * i.val + 3) % 2 = 0 by omega, ite_false]
          have hdiv : (⟨(4 * i.val + 3) / 4, by have := i.isLt; omega⟩ : Fin e) = i := by
            ext; dsimp only; omega
          rw [hdiv]; exact hi
    rw [h0, h1, ← mul_add, hdeg j]
  refine ⟨p, q, v, f, ?_, ?_, ?_, ?_, ?_, hf_card, ?_, ?_, ?_⟩
  · intro x; ext; dsimp only [p]; split_ifs <;> omega
  · intro x; ext; dsimp only [q]; split_ifs <;> omega
  · intro x
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; have := congrArg Fin.val h; dsimp only [p] at this; split_ifs at this <;> omega
    · intro h; have := congrArg Fin.val h; dsimp only [q] at this; split_ifs at this <;> omega
    · ext; dsimp only [p, q]; split_ifs <;> omega
    · intro h; have := congrArg Fin.val h; dsimp only [p, q] at this; split_ifs at this <;> omega
  · intro x
    refine ⟨rfl, ?_⟩
    dsimp only [f, q]
    have hq_div : (4 * (x.val / 4) + (if x.val % 4 < 2 then x.val % 4 + 2 else x.val % 4 - 2)) / 4 =
        x.val / 4 := by split_ifs <;> omega
    have hq_mod : (4 * (x.val / 4) + (if x.val % 4 < 2 then x.val % 4 + 2 else x.val % 4 - 2)) % 2 =
        x.val % 2 := by split_ifs <;> omega
    simp only [hq_mod, hq_div]
  · intro i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp only [Fin.sum_univ_one] at hsd
    simp only [v, filter_true, card_univ, Fintype.card_fin]
    omega
  · intro c
    rcases c with ⟨i, j⟩
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have heq : (univ.filter fun x : Flag e => (v x, f x) = (0, j)) =
        (univ.filter fun x : Flag e => f x = j) := by
      ext x; simp [v]
    rw [heq, hf_card j]
    exact ⟨t j, by omega⟩
  · intro u hu
    refine ⟨?_, ?_⟩
    · intro hp x y _
      have hsurj : ∀ j : Fin m, ∃ z : Flag e, f z = j := by
        intro j
        have hpos : 0 < (univ.filter fun k : Fin e => a k = j).card +
            (univ.filter fun k : Fin e => b k = j).card := by
          rw [hdeg j]; exact ht j
        by_cases ha : 0 < (univ.filter fun k : Fin e => a k = j).card
        · obtain ⟨k, hk⟩ := card_pos.mp ha
          simp only [mem_filter, mem_univ, true_and] at hk
          refine ⟨⟨4 * k.val, by omega⟩, ?_⟩
          simp only [f, show (4 * k.val) % 2 = 0 by omega, ite_true]
          convert hk using 2
          ext; dsimp only; omega
        · have hb : 0 < (univ.filter fun k : Fin e => b k = j).card := by omega
          obtain ⟨k, hk⟩ := card_pos.mp hb
          simp only [mem_filter, mem_univ, true_and] at hk
          refine ⟨⟨4 * k.val + 1, by omega⟩, ?_⟩
          simp only [f, show ¬ (4 * k.val + 1) % 2 = 0 by omega, ite_false]
          convert hk using 2
          ext; dsimp only; omega
      classical
      let g : Fin m → Bool := fun j => u (Classical.choose (hsurj j))
      have hgu : ∀ z : Flag e, u z = g (f z) := fun z =>
        hu z (Classical.choose (hsurj (f z))) (Prod.ext rfl (Classical.choose_spec (hsurj (f z))).symm)
      have hg_edge : ∀ k : Fin e, g (a k) = g (b k) := by
        intro k
        let x0 : Flag e := ⟨4 * k.val, by omega⟩
        have hfx0 : f x0 = a k := by
          simp only [x0, f, show (4 * k.val) % 2 = 0 by omega, ite_true]
          congr 1; ext; dsimp only; omega
        have hfpx0 : f (p x0) = b k := by
          simp only [x0, p, f, show (4 * k.val) % 2 = 0 by omega,
            show (4 * k.val) / 4 = k.val by omega, show (4 * k.val) % 4 = 0 by omega, ite_true,
            show ¬ (4 * k.val + (0 + 1)) % 2 = 0 by omega, ite_false]
          congr 1; ext; dsimp only; omega
        rw [← hfx0, ← hfpx0, ← hgu x0, ← hgu (p x0), hp x0]
      rw [hgu x, hgu y]
      exact hconn g hg_edge (f x) (f y)
    · intro _ x y hxy
      exact hu x y (Prod.ext rfl hxy)
  · intro u hv _ x y
    exact hv x y rfl

end OMA.P_arxiv_2008_00573_R3_H1_R1_H2

theorem OMA.solution : OMA.R_arxiv_2008_00573_R3_H1_R1.H2 :=
  OMA.P_arxiv_2008_00573_R3_H1_R1_H2.h2_proof
