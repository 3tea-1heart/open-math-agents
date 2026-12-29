import OMAReductions.R_shuffle_square_two_cuts_R2_H1_R1_H2_R1_H2_R1

-- Step shuffle-square-two-cuts.R2.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction shuffle-square-two-cuts.R2.H1.R1.H2.R1.H2.R1
-- Credit: @chelindos-eng
-- Credit: @nlhoahiep (formal statement), @djinyus (R2 and price/matching reduction), @xterLeVrai (R2.H1.R1.H2.R1.H2.R1).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/shuffle-square-two-cuts.R1.lean (tagged_iff helper adapted)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/shuffle-square-two-cuts.R2.H1.R1.H2.R1.H1.lean (slotCount uniqueness adapted from @bdolan02)

namespace ShuffleSquareR2LeafH1

open Finset OMA.S_shuffle_square_two_cuts
open scoped Classical

private def E (w : List (Fin 2)) : List (Fin 2) :=
  w.flatMap fun a => if a = 0 then [0, 0] else [1]

private lemma pick_step (x : Fin 2) (w : List (Fin 2)) (S T : Finset ℕ)
    (h : ∀ i : ℕ, i.succ ∈ S ↔ i ∈ T) :
    pick (x :: w) S = if 0 ∈ S then x :: pick w T else pick w T := by
  have hf : (((List.range w.length).map Nat.succ).filter (· ∈ S)) =
      ((List.range w.length).filter (· ∈ T)).map Nat.succ := by
    rw [List.filter_map]
    simp only [Function.comp_def, h]
  unfold pick
  rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, hf]
  by_cases h0 : 0 ∈ S <;> simp [h0, List.filterMap_map]

private lemma other_step (x : Fin 2) (w : List (Fin 2)) (S T : Finset ℕ)
    (h : ∀ i : ℕ, i.succ ∈ S ↔ i ∈ T) :
    pick (x :: w) (Finset.range (x :: w).length \ S) =
      if 0 ∈ S then pick w (Finset.range w.length \ T)
      else x :: pick w (Finset.range w.length \ T) := by
  have hc : ∀ i : ℕ, i.succ ∈ (Finset.range (x :: w).length \ S) ↔
      i ∈ (Finset.range w.length \ T) := by
    intro i
    simp only [Finset.mem_sdiff, Finset.mem_range, List.length_cons,
      Nat.succ_lt_succ_iff, h]
  rw [pick_step x w _ _ hc]
  by_cases h0 : 0 ∈ S <;> simp [h0]

private lemma indices_of_tags (z : List (Fin 2 × Bool)) :
    ∃ S : Finset ℕ,
      pick (z.map Prod.fst) S = (z.filter Prod.snd).map Prod.fst ∧
      pick (z.map Prod.fst) (Finset.range (z.map Prod.fst).length \ S) =
        (z.filter (fun p => !p.2)).map Prod.fst := by
  induction z with
  | nil => exact ⟨∅, by simp [pick], by simp [pick]⟩
  | cons p z ih =>
    obtain ⟨x, b⟩ := p
    obtain ⟨T, ht, hf⟩ := ih
    let S := if b = true then insert 0 (T.image Nat.succ) else T.image Nat.succ
    have hs : ∀ i : ℕ, i.succ ∈ S ↔ i ∈ T := by
      intro i; unfold S; split <;> simp
    have hz : 0 ∈ S ↔ b = true := by
      unfold S; cases b <;> simp
    refine ⟨S, ?_, ?_⟩
    · rw [List.map_cons, pick_step x _ S T hs, ht]
      simp only [hz]; cases b <;> simp
    · rw [List.map_cons, other_step x _ S T hs, hf]
      simp only [hz]; cases b <;> simp

private lemma tags_of_indices (w : List (Fin 2)) (S : Finset ℕ) :
    ∃ z : List (Fin 2 × Bool), z.map Prod.fst = w ∧
      (z.filter Prod.snd).map Prod.fst = pick w S ∧
      (z.filter (fun p => !p.2)).map Prod.fst = pick w (Finset.range w.length \ S) := by
  induction w generalizing S with
  | nil => exact ⟨[], by simp [pick]⟩
  | cons x w ih =>
    let T := S.preimage Nat.succ (fun _ _ _ _ e => Nat.succ.inj e)
    have hs : ∀ i : ℕ, i.succ ∈ S ↔ i ∈ T := by
      intro i; dsimp only [T]; exact Finset.mem_preimage.symm
    obtain ⟨z, hw, ht, hf⟩ := ih T
    refine ⟨(x, decide (0 ∈ S)) :: z, by simp [hw], ?_, ?_⟩
    · rw [pick_step x w S T hs]
      by_cases h : 0 ∈ S <;> simp [h, ht]
    · rw [other_step x w S T hs]
      by_cases h : 0 ∈ S <;> simp [h, hf]

private lemma tagged_iff (w : List (Fin 2)) :
    IsShuffleSquare w ↔ ∃ z : List (Fin 2 × Bool), z.map Prod.fst = w ∧
      (z.filter Prod.snd).map Prod.fst = (z.filter (fun p => !p.2)).map Prod.fst := by
  constructor
  · rintro ⟨S, h⟩
    obtain ⟨z, hw, ht, hf⟩ := tags_of_indices w S
    exact ⟨z, hw, ht.trans (h.trans hf.symm)⟩
  · rintro ⟨z, rfl, h⟩
    obtain ⟨S, ht, hf⟩ := indices_of_tags z
    exact ⟨S, ht.trans (h.trans hf.symm)⟩

private def slotCount : List (Fin 2) → ℕ → ℕ
  | [], _ => 0
  | a :: w, k =>
      if a = 0 then (if k = 0 then 1 else 0) + slotCount w k
      else if k = 0 then 0 else slotCount w (k - 1)

private lemma slotCount_append (u v : List (Fin 2)) (q : ℕ) :
    slotCount (u ++ v) q =
      slotCount u q + if u.count 1 ≤ q then slotCount v (q - u.count 1) else 0 := by
  induction u generalizing q with
  | nil => simp [slotCount]
  | cons a u ih =>
    rcases (show a = 0 ∨ a = 1 by fin_cases a <;> decide) with rfl | rfl
    · simp only [List.cons_append, slotCount, ↓reduceIte,
        List.count_cons_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
      rw [ih q]; omega
    · simp only [List.cons_append, slotCount,
        show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, List.count_cons_self]
      cases q with
      | zero => simp
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [ih m]
        by_cases h : u.count 1 ≤ m
        · have h1 : u.count 1 + 1 ≤ m + 1 := by omega
          rw [if_pos h1, if_pos h, show m + 1 - (u.count 1 + 1) = m - u.count 1 by omega]
        · have h1 : ¬ (u.count 1 + 1 ≤ m + 1) := by omega
          rw [if_neg h1, if_neg h]

private lemma slotCount_replicate_zero (n q : ℕ) :
    slotCount (List.replicate n (0 : Fin 2)) q = if q = 0 then n else 0 := by
  induction n with
  | zero => simp [slotCount]
  | succ n ih =>
    rw [List.replicate_succ, slotCount, if_pos rfl, ih]
    split_ifs <;> omega

private lemma slotCount_singleton_one (q : ℕ) :
    slotCount [(1 : Fin 2)] q = 0 := by
  cases q <;> simp [slotCount]

private lemma eq_of_count_one_and_slotCount :
    ∀ (w₁ w₂ : List (Fin 2)),
      w₁.count 1 = w₂.count 1 →
      (∀ q, slotCount w₁ q = slotCount w₂ q) →
      w₁ = w₂
  | [], [], _, _ => rfl
  | [], b :: u₂, h1, h0 => by
    rcases (show b = 0 ∨ b = 1 by fin_cases b <;> decide) with rfl | rfl
    · have h := h0 0; simp [slotCount] at h; omega
    · simp at h1
  | a :: u₁, [], h1, h0 => by
    rcases (show a = 0 ∨ a = 1 by fin_cases a <;> decide) with rfl | rfl
    · have h := h0 0; simp [slotCount] at h
    · simp at h1
  | a :: u₁, b :: u₂, h1, h0 => by
    rcases (show a = 0 ∨ a = 1 by fin_cases a <;> decide) with rfl | rfl <;>
      rcases (show b = 0 ∨ b = 1 by fin_cases b <;> decide) with rfl | rfl
    · congr 1
      apply eq_of_count_one_and_slotCount u₁ u₂
      · simpa only [List.count_cons_of_ne (show (0 : Fin 2) ≠ 1 by decide)] using h1
      · intro q
        have h := h0 q
        simp only [slotCount, ↓reduceIte] at h
        omega
    · have h := h0 0; simp [slotCount] at h
    · have h := h0 0; simp [slotCount] at h; omega
    · congr 1
      apply eq_of_count_one_and_slotCount u₁ u₂
      · simp only [List.count_cons_self] at h1; omega
      · intro q
        have h := h0 (q + 1)
        simpa [slotCount] using h

private lemma exists_pair_matrix {I : Type*} [Fintype I] [DecidableEq I]
    (r b : I → ℕ) (R B : I → ℕ)
    (hbal : ∀ q : ℕ, (∑ i, if R i = q then r i else 0) = ∑ i, if B i = q then b i else 0) :
    ∃ m : I → I → ℕ,
      (∀ i, ∑ j, m i j = r i) ∧
      (∀ j, ∑ i, m i j = b j) ∧
      (∀ i j, 0 < m i j → R i = B j) := by
  have aux : ∀ N : ℕ, ∀ r b : I → ℕ, ∑ i, r i = N →
      (∀ q : ℕ, (∑ i, if R i = q then r i else 0) = ∑ i, if B i = q then b i else 0) →
      ∃ m : I → I → ℕ,
        (∀ i, ∑ j, m i j = r i) ∧
        (∀ j, ∑ i, m i j = b j) ∧
        (∀ i j, 0 < m i j → R i = B j) := by
    intro N
    induction N with
    | zero =>
      intro r b hN hbal
      have hr0 : ∀ i, r i = 0 := by
        intro i
        have := Finset.single_le_sum (f := r) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      have hb0 : ∀ j, b j = 0 := by
        intro j
        have hq := hbal (B j)
        have lhs0 : (∑ i, if R i = B j then r i else 0) = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [hr0 i]
        rw [lhs0] at hq
        have := Finset.single_le_sum (f := fun x => if B x = B j then b x else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        simp only [↓reduceIte] at this
        omega
      exact ⟨fun _ _ => 0, fun i => by simp [hr0 i], fun j => by simp [hb0 j], by simp⟩
    | succ N ih =>
      intro r b hN hbal
      have hex_i : ∃ i₀ : I, 0 < r i₀ := by
        by_contra h; push Not at h
        have : ∑ i, r i = 0 := Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (h i)
        omega
      obtain ⟨i₀, hi₀⟩ := hex_i
      have hsum_b : 0 < ∑ j, if B j = R i₀ then b j else 0 := by
        rw [← hbal (R i₀)]
        have := Finset.single_le_sum (f := fun x => if R x = R i₀ then r x else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
        simp only [↓reduceIte] at this
        omega
      have hex_j : ∃ j₀ : I, B j₀ = R i₀ ∧ 0 < b j₀ := by
        by_contra h; push Not at h
        have : (∑ j, if B j = R i₀ then b j else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => by
            by_cases hj : B j = R i₀
            · simp [hj, Nat.eq_zero_of_le_zero (h j hj)]
            · simp [hj]
        omega
      obtain ⟨j₀, hRB, hj₀⟩ := hex_j
      let r' : I → ℕ := fun i => if i = i₀ then r i - 1 else r i
      let b' : I → ℕ := fun j => if j = j₀ then b j - 1 else b j
      have hsum_r' : ∑ i, r' i = N := by
        have h1 : (∑ i, r' i) + 1 = ∑ i, r i := by
          calc (∑ i, r' i) + 1
              = ∑ i, (r' i + if i = i₀ then 1 else 0) := by
                rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
            _ = ∑ i, r i := Finset.sum_congr rfl fun i _ => by
                dsimp only [r']; split_ifs with h <;> subst_vars <;> omega
        omega
      have hbal' : ∀ q : ℕ, (∑ i, if R i = q then r' i else 0) = ∑ j, if B j = q then b' j else 0 := by
        intro q
        have hL : (∑ i, if R i = q then r' i else 0) + (if R i₀ = q then 1 else 0) =
            ∑ i, if R i = q then r i else 0 := by
          calc (∑ i, if R i = q then r' i else 0) + (if R i₀ = q then 1 else 0)
              = ∑ i, ((if R i = q then r' i else 0) + (if i = i₀ then if R i = q then 1 else 0 else 0)) := by
                rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
            _ = ∑ i, if R i = q then r i else 0 := Finset.sum_congr rfl fun i _ => by
                dsimp only [r']
                by_cases h1 : i = i₀ <;> by_cases h2 : R i = q
                · subst h1; simp only [h2, ↓reduceIte]; omega
                · subst h1; simp [h2]
                · simp [h1, h2]
                · simp [h1, h2]
        have hR : (∑ j, if B j = q then b' j else 0) + (if B j₀ = q then 1 else 0) =
            ∑ j, if B j = q then b j else 0 := by
          calc (∑ j, if B j = q then b' j else 0) + (if B j₀ = q then 1 else 0)
              = ∑ j, ((if B j = q then b' j else 0) + (if j = j₀ then if B j = q then 1 else 0 else 0)) := by
                rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
            _ = ∑ j, if B j = q then b j else 0 := Finset.sum_congr rfl fun j _ => by
                dsimp only [b']
                by_cases h1 : j = j₀ <;> by_cases h2 : B j = q
                · subst h1; simp only [h2, ↓reduceIte]; omega
                · subst h1; simp [h2]
                · simp [h1, h2]
                · simp [h1, h2]
        have hq := hbal q
        rw [hRB] at hR
        omega
      obtain ⟨m', hmr', hmb', hmRB'⟩ := ih r' b' hsum_r' hbal'
      let m : I → I → ℕ := fun i j => m' i j + (if i = i₀ ∧ j = j₀ then 1 else 0)
      refine ⟨m, ?_, ?_, ?_⟩
      · intro i
        dsimp only [m]
        rw [Finset.sum_add_distrib, hmr' i]
        have hs : (∑ j, if i = i₀ ∧ j = j₀ then 1 else 0) = if i = i₀ then 1 else 0 := by
          by_cases h : i = i₀ <;> simp [h]
        rw [hs]; dsimp only [r']; split_ifs with h <;> subst_vars <;> omega
      · intro j
        dsimp only [m]
        rw [Finset.sum_add_distrib, hmb' j]
        have hs : (∑ i, if i = i₀ ∧ j = j₀ then 1 else 0) = if j = j₀ then 1 else 0 := by
          by_cases h : j = j₀ <;> simp [h]
        rw [hs]; dsimp only [b']; split_ifs with h <;> subst_vars <;> omega
      · intro i j hij
        dsimp only [m] at hij
        by_cases h : i = i₀ ∧ j = j₀
        · rw [h.1, h.2, hRB]
        · rw [if_neg h, add_zero] at hij
          exact hmRB' i j hij
  exact aux (∑ i, r i) r b rfl hbal

private def expandWord (w : List (Fin 2)) (d : ℕ → ℕ) : List (Fin 2) :=
  (List.range w.length).flatMap fun i =>
    if w[i]? = some 0 then List.replicate (d i) 0
    else if w[i]? = some 1 then [1]
    else []

private lemma expandWord_append_singleton (u : List (Fin 2)) (c : Fin 2) (d : ℕ → ℕ) :
    expandWord (u ++ [c]) d =
      expandWord u d ++ (if c = 0 then List.replicate (d u.length) 0 else [1]) := by
  unfold expandWord
  rw [List.length_append, List.length_singleton, List.range_succ, List.flatMap_append,
    List.flatMap_singleton]
  congr 1
  · apply List.flatMap_congr; intro i hi
    rw [List.getElem?_append_left (List.mem_range.mp hi)]
  · simp only [List.getElem?_append_right (le_refl u.length), Nat.sub_self, List.getElem?_cons_zero]
    fin_cases c <;> simp

private lemma expandWord_congr_d (v : List (Fin 2)) (d₁ d₂ : ℕ → ℕ)
    (h : ∀ i < v.length, v[i]? = some 0 → d₁ i = d₂ i) :
    expandWord v d₁ = expandWord v d₂ := by
  unfold expandWord
  apply List.flatMap_congr; intro i hi
  by_cases h0 : v[i]? = some 0
  · simp [h0, h i (List.mem_range.mp hi) h0]
  · simp [h0]

private lemma expandWord_eq_flatMap (v : List (Fin 2)) (d : ℕ → ℕ)
    (u : List (Fin 2)) (off : ℕ) (m : ℕ)
    (hmatch : ∀ i < u.length, v[off + i]? = u[i]?)
    (hdm : ∀ i < u.length, u[i]? = some 0 → d (off + i) = m) :
    ((List.range u.length).map (off + ·)).flatMap (fun i =>
      if v[i]? = some 0 then List.replicate (d i) (0 : Fin 2)
      else if v[i]? = some 1 then [1] else []) =
    u.flatMap (fun c => if c = 0 then List.replicate m (0 : Fin 2) else [1]) := by
  rw [List.flatMap_map]
  have haux : ∀ n : ℕ, ∀ l : List (Fin 2), l = u.take n →
      (List.range l.length).flatMap (fun i =>
        if v[off + i]? = some 0 then List.replicate (d (off + i)) (0 : Fin 2)
        else if v[off + i]? = some 1 then [1] else []) =
      l.flatMap (fun c => if c = 0 then List.replicate m (0 : Fin 2) else [1]) := by
    intro n
    induction n with
    | zero => intro l hl; simp [hl]
    | succ n ih =>
      intro l hl
      by_cases hn : n < u.length
      · have hl_eq : l = u.take n ++ [u[n]] := by
          rw [hl, List.take_succ_eq_append_getElem hn]
        have hlen_t : (u.take n).length = n := by
          simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hn)]
        rw [hl_eq, List.length_append, List.length_singleton, List.range_succ,
          List.flatMap_append, List.flatMap_append, ih _ rfl]
        congr 1
        simp only [List.flatMap_singleton, hlen_t, hmatch n hn, List.getElem?_eq_getElem hn]
        by_cases h0 : u[n] = 0
        · simp [h0, hdm n hn (by simp [List.getElem?_eq_getElem hn, h0])]
        · have h1 : u[n] = 1 := by
            have hlt := (u[n]).isLt
            apply Fin.ext; simp only [Fin.val_one']; have : (u[n]).val ≠ 0 := fun h => h0 (Fin.ext h); omega
          simp [h1]
      · have hl_eq : l = u.take n := by
          rw [hl, List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
        exact ih l hl_eq
  exact haux u.length u (by simp)

private lemma range_split_5 (x y z : List (Fin 2)) :
    let v := x ++ [(0 : Fin 2)] ++ y ++ [(0 : Fin 2)] ++ z
    List.range v.length =
      (List.range x.length).map (0 + ·) ++ [x.length] ++
      (List.range y.length).map (x.length + 1 + ·) ++ [x.length + 1 + y.length] ++
      (List.range z.length).map (x.length + 1 + y.length + 1 + ·) := by
  intro v
  have hlen : v.length = x.length + 1 + y.length + 1 + z.length := by simp [v]; omega
  rw [hlen]
  rw [show x.length + 1 + y.length + 1 + z.length = (x.length + 1 + y.length + 1) + z.length by omega,
      List.range_add]
  rw [show x.length + 1 + y.length + 1 = (x.length + 1 + y.length) + 1 by omega,
      List.range_succ]
  rw [show x.length + 1 + y.length = (x.length + 1) + y.length by omega,
      List.range_add]
  rw [List.range_succ]
  simp [List.append_assoc]

private lemma v_getElem_y (x y z : List (Fin 2)) (i : ℕ) (hi : i < y.length) :
    (x ++ [(0 : Fin 2)] ++ y ++ [(0 : Fin 2)] ++ z)[x.length + 1 + i]? = y[i]? := by
  simp only [List.append_assoc, List.cons_append, List.nil_append,
    List.getElem?_append_right (by omega : x.length ≤ x.length + 1 + i)]
  rw [show x.length + 1 + i - x.length = i + 1 by omega, List.getElem?_cons_succ]
  exact List.getElem?_append_left hi

private lemma v_getElem_z (x y z : List (Fin 2)) (i : ℕ) (_hi : i < z.length) :
    (x ++ [(0 : Fin 2)] ++ y ++ [(0 : Fin 2)] ++ z)[x.length + 1 + y.length + 1 + i]? = z[i]? := by
  simp only [List.append_assoc, List.cons_append, List.nil_append,
    List.getElem?_append_right (by omega : x.length ≤ x.length + 1 + y.length + 1 + i)]
  rw [show x.length + 1 + y.length + 1 + i - x.length = (y.length + 1 + i) + 1 by omega,
    List.getElem?_cons_succ, List.getElem?_append_right (by omega : y.length ≤ y.length + 1 + i)]
  rw [show y.length + 1 + i - y.length = i + 1 by omega]
  exact List.getElem?_cons_succ

private lemma v_getElem_a (x y z : List (Fin 2)) :
    (x ++ [(0 : Fin 2)] ++ y ++ [(0 : Fin 2)] ++ z)[x.length]? = some 0 := by
  simp [List.append_assoc]

private lemma v_getElem_b (x y z : List (Fin 2)) :
    (x ++ [(0 : Fin 2)] ++ y ++ [(0 : Fin 2)] ++ z)[x.length + 1 + y.length]? = some 0 := by
  simp only [List.append_assoc, List.cons_append, List.nil_append,
    List.getElem?_append_right (by omega : x.length ≤ x.length + 1 + y.length)]
  rw [show x.length + 1 + y.length - x.length = y.length + 1 by omega,
    List.getElem?_cons_succ, List.getElem?_append_right (le_refl y.length)]
  simp

private lemma expandWord_eq_E_double (x y z : List (Fin 2)) :
    let v := x ++ [(0 : Fin 2)] ++ y ++ [(0 : Fin 2)] ++ z
    let d : ℕ → ℕ := fun i =>
      if i ≠ x.length ∧ i ≠ x.length + 1 + y.length ∧ v[i]? = some 0 then 4
      else if i = x.length ∨ i = x.length + 1 + y.length then 2 else 0
    expandWord v d = E (E x ++ [0] ++ E y ++ [0] ++ E z) := by
  intro v d
  have hEE : ∀ u : List (Fin 2), E (E u) = u.flatMap (fun c => if c = 0 then List.replicate 4 (0 : Fin 2) else [1]) := by
    intro u; induction u with
    | nil => rfl
    | cons c u ih =>
      rcases (show c = 0 ∨ c = 1 by fin_cases c <;> decide) with rfl | rfl
      · change E ([0, 0] ++ E u) = [0, 0, 0, 0] ++ u.flatMap (fun c => if c = 0 then List.replicate 4 (0 : Fin 2) else [1])
        rw [show E ([0, 0] ++ E u) = E [0, 0] ++ E (E u) by simp [E], ih]; rfl
      · change E ([1] ++ E u) = [1] ++ u.flatMap (fun c => if c = 0 then List.replicate 4 (0 : Fin 2) else [1])
        rw [show E ([1] ++ E u) = E [1] ++ E (E u) by simp [E], ih]; rfl
  unfold expandWord
  rw [range_split_5 x y z]
  simp only [List.flatMap_append, List.flatMap_singleton]
  have hx := expandWord_eq_flatMap v d x 0 4
    (fun i hi => by simp [v, List.getElem?_append_left hi])
    (fun i hi h0 => by
      dsimp only [d]; simp only [zero_add]
      rw [if_pos ⟨by omega, by omega, by simp [v, List.getElem?_append_left hi, h0]⟩])
  have hy := expandWord_eq_flatMap v d y (x.length + 1) 4
    (fun i hi => v_getElem_y x y z i hi)
    (fun i hi h0 => by
      dsimp only [d]
      rw [if_pos ⟨by omega, by omega, by rw [v_getElem_y x y z i hi, h0]⟩])
  have hz := expandWord_eq_flatMap v d z (x.length + 1 + y.length + 1) 4
    (fun i hi => v_getElem_z x y z i hi)
    (fun i hi h0 => by
      dsimp only [d]
      rw [if_pos ⟨by omega, by omega, by rw [v_getElem_z x y z i hi, h0]⟩])
  simp only [hx, hy, hz, show v[x.length]? = some 0 from v_getElem_a x y z,
      show v[x.length + 1 + y.length]? = some 0 from v_getElem_b x y z]
  have hda : d x.length = 2 := by dsimp only [d]; simp
  have hdb : d (x.length + 1 + y.length) = 2 := by dsimp only [d]; simp
  rw [hda, hdb]
  have hgoal_eq : E (E x ++ [0] ++ E y ++ [0] ++ E z) =
      E (E x) ++ List.replicate 2 (0 : Fin 2) ++ E (E y) ++ List.replicate 2 (0 : Fin 2) ++ E (E z) := by
    simp [E, List.append_assoc, List.replicate]
  rw [hgoal_eq, hEE x, hEE y, hEE z]
  simp [List.append_assoc, List.replicate]

private lemma expandWord_eq_E_drop_b (x y z : List (Fin 2)) :
    let v := x ++ [(0 : Fin 2)] ++ y ++ [(0 : Fin 2)] ++ z
    let d : ℕ → ℕ := fun i =>
      if (i ≠ x.length ∧ i ≠ x.length + 1 + y.length ∧ v[i]? = some 0) ∨ i = x.length then 2 else 0
    expandWord v d = E (x ++ [0] ++ y ++ z) := by
  intro v d
  unfold expandWord
  rw [range_split_5 x y z]
  simp only [List.flatMap_append, List.flatMap_singleton]
  have hx := expandWord_eq_flatMap v d x 0 2
    (fun i hi => by simp [v, List.getElem?_append_left hi])
    (fun i hi h0 => by
      dsimp only [d]; simp only [zero_add]
      rw [if_pos (Or.inl ⟨by omega, by omega, by simp [v, List.getElem?_append_left hi, h0]⟩)])
  have hy := expandWord_eq_flatMap v d y (x.length + 1) 2
    (fun i hi => v_getElem_y x y z i hi)
    (fun i hi h0 => by
      dsimp only [d]
      rw [if_pos (Or.inl ⟨by omega, by omega, by rw [v_getElem_y x y z i hi, h0]⟩)])
  have hz := expandWord_eq_flatMap v d z (x.length + 1 + y.length + 1) 2
    (fun i hi => v_getElem_z x y z i hi)
    (fun i hi h0 => by
      dsimp only [d]
      rw [if_pos (Or.inl ⟨by omega, by omega, by rw [v_getElem_z x y z i hi, h0]⟩)])
  simp only [hx, hy, hz, show v[x.length]? = some 0 from v_getElem_a x y z,
      show v[x.length + 1 + y.length]? = some 0 from v_getElem_b x y z]
  have hda : d x.length = 2 := by dsimp only [d]; simp
  have hdb : d (x.length + 1 + y.length) = 0 := by dsimp only [d]; simp; omega
  rw [hda, hdb]
  simp [E, List.append_assoc, List.replicate]

private lemma expandWord_eq_E_drop_a (x y z : List (Fin 2)) :
    let v := x ++ [(0 : Fin 2)] ++ y ++ [(0 : Fin 2)] ++ z
    let d : ℕ → ℕ := fun i =>
      if (i ≠ x.length ∧ i ≠ x.length + 1 + y.length ∧ v[i]? = some 0) ∨ i = x.length + 1 + y.length then 2 else 0
    expandWord v d = E (x ++ y ++ [0] ++ z) := by
  intro v d
  unfold expandWord
  rw [range_split_5 x y z]
  simp only [List.flatMap_append, List.flatMap_singleton]
  have hx := expandWord_eq_flatMap v d x 0 2
    (fun i hi => by simp [v, List.getElem?_append_left hi])
    (fun i hi h0 => by
      dsimp only [d]; simp only [zero_add]
      rw [if_pos (Or.inl ⟨by omega, by omega, by simp [v, List.getElem?_append_left hi, h0]⟩)])
  have hy := expandWord_eq_flatMap v d y (x.length + 1) 2
    (fun i hi => v_getElem_y x y z i hi)
    (fun i hi h0 => by
      dsimp only [d]
      rw [if_pos (Or.inl ⟨by omega, by omega, by rw [v_getElem_y x y z i hi, h0]⟩)])
  have hz := expandWord_eq_flatMap v d z (x.length + 1 + y.length + 1) 2
    (fun i hi => v_getElem_z x y z i hi)
    (fun i hi h0 => by
      dsimp only [d]
      rw [if_pos (Or.inl ⟨by omega, by omega, by rw [v_getElem_z x y z i hi, h0]⟩)])
  simp only [hx, hy, hz, show v[x.length]? = some 0 from v_getElem_a x y z,
      show v[x.length + 1 + y.length]? = some 0 from v_getElem_b x y z]
  have hda : d x.length = 0 := by dsimp only [d]; simp; omega
  have hdb : d (x.length + 1 + y.length) = 2 := by dsimp only [d]; simp
  rw [hda, hdb]
  simp [E, List.append_assoc, List.replicate]

-- Part 1 core: decompose a tagged shuffle square of an expanded word into (r, b, R, B)
private lemma decompose_expanded :
    ∀ (u : List (Fin 2)) (d : ℕ → ℕ) (z : List (Fin 2 × Bool)),
      z.map Prod.fst = expandWord u d →
      ∃ (r b : ℕ → ℕ) (R B : ℕ → ℕ),
        Monotone R ∧ Monotone B ∧
        (∀ j, R j + B j = j) ∧
        (∀ i < u.length, u[i]? = some 0 → r i + b i = d i) ∧
        (∀ i < u.length, u[i]? = some 1 → r i = 0 ∧ b i = 0) ∧
        (∀ q, slotCount ((z.filter Prod.snd).map Prod.fst) q =
          ∑ i ∈ Finset.range u.length, if u[i]? = some 0 ∧ R ((u.take i).count 1) = q then r i else 0) ∧
        (∀ q, slotCount ((z.filter (fun p => !p.2)).map Prod.fst) q =
          ∑ i ∈ Finset.range u.length, if u[i]? = some 0 ∧ B ((u.take i).count 1) = q then b i else 0) ∧
        R (u.count 1) = ((z.filter Prod.snd).map Prod.fst).count 1 ∧
        B (u.count 1) = ((z.filter (fun p => !p.2)).map Prod.fst).count 1 := by
  intro u
  induction u using List.reverseRecOn with
  | nil =>
    intro d z hz
    have hnil : z = [] := by
      cases z with
      | nil => rfl
      | cons p ps => simp [expandWord] at hz
    subst hnil
    exact ⟨fun _ => 0, fun _ => 0, id, fun _ => 0,
      monotone_id, monotone_const, by simp, by simp, by simp,
      by simp [slotCount], by simp [slotCount], by simp, by simp⟩
  | append_singleton u c ih =>
    intro d z hz
    rw [expandWord_append_singleton] at hz
    obtain ⟨z1, z2, rfl, hz1, hz2⟩ := List.map_eq_append_iff.mp hz
    obtain ⟨r, b, R, B, hRm, hBm, hRB, h0sum, h1zero, hS1, hS2, hRc, hBc⟩ := ih d z1 hz1
    have hcnt1_u : ((z1.filter Prod.snd).map Prod.fst).count 1 = R (u.count 1) := hRc.symm
    have hcnt2_u : ((z1.filter (fun p => !p.2)).map Prod.fst).count 1 = B (u.count 1) := hBc.symm
    rcases (show c = 0 ∨ c = 1 by fin_cases c <;> decide) with rfl | rfl
    · simp only [↓reduceIte] at hz2
      let r0 := (z2.filter Prod.snd).length
      let b0 := (z2.filter (fun p => !p.2)).length
      have hpart : ∀ l : List (Fin 2 × Bool),
          (l.filter Prod.snd).length + (l.filter (fun p => !p.2)).length = l.length := by
        intro l; induction l with
        | nil => simp
        | cons p ps ihp =>
          cases hp : p.2 <;> simp [hp] <;> omega
      have hlen := congrArg List.length hz2
      simp only [List.length_map, List.length_replicate] at hlen
      have hrb0 : r0 + b0 = d u.length := by
        dsimp only [r0, b0]; have hp := hpart z2; omega
      have hz2_all0 : ∀ p ∈ z2, p.1 = 0 := by
        intro p hp
        have hm : p.1 ∈ z2.map Prod.fst := List.mem_map_of_mem hp
        rw [hz2] at hm
        exact List.eq_of_mem_replicate hm
      have hz2_t : (z2.filter Prod.snd).map Prod.fst = List.replicate r0 0 :=
        List.eq_replicate_iff.mpr ⟨by simp [r0], fun x hx => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
          exact hz2_all0 p (List.mem_filter.mp hp).1⟩
      have hz2_f : (z2.filter (fun p => !p.2)).map Prod.fst = List.replicate b0 0 :=
        List.eq_replicate_iff.mpr ⟨by simp [b0], fun x hx => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
          exact hz2_all0 p (List.mem_filter.mp hp).1⟩
      let r' := fun i => if i = u.length then r0 else r i
      let b' := fun i => if i = u.length then b0 else b i
      refine ⟨r', b', R, B, hRm, hBm, hRB, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi h0
        simp only [List.length_append, List.length_singleton] at hi
        by_cases he : i = u.length
        · subst he; simp [r', b', hrb0]
        · have hlt : i < u.length := by omega
          rw [List.getElem?_append_left hlt] at h0
          simp [r', b', he, h0sum i hlt h0]
      · intro i hi h1
        simp only [List.length_append, List.length_singleton] at hi
        by_cases he : i = u.length
        · subst he; simp at h1
        · have hlt : i < u.length := by omega
          rw [List.getElem?_append_left hlt] at h1
          simp [r', b', he, h1zero i hlt h1]
      · intro q
        simp only [List.filter_append, List.map_append, slotCount_append, hS1 q, hz2_t,
          slotCount_replicate_zero, hcnt1_u, List.length_append, List.length_singleton,
          Finset.sum_range_succ]
        have htail : (∑ i ∈ Finset.range u.length,
            if (u ++ [0])[i]? = some 0 ∧ R (((u ++ [0]).take i).count 1) = q then r' i else 0) =
            ∑ i ∈ Finset.range u.length,
            if u[i]? = some 0 ∧ R ((u.take i).count 1) = q then r i else 0 :=
          Finset.sum_congr rfl fun i hi => by
            have hlt := List.mem_range.mp hi
            rw [List.getElem?_append_left hlt, List.take_append_of_le_length (Nat.le_of_lt hlt)]
            simp [r', Nat.ne_of_lt hlt]
        rw [htail]
        simp only [List.getElem?_append_right (le_refl u.length), Nat.sub_self,
          List.getElem?_cons_zero, true_and, List.take_append_of_le_length (le_refl u.length),
          List.take_length, r', ↓reduceIte]
        by_cases heq : R (u.count 1) = q
        · simp [heq]
        · by_cases hle : R (u.count 1) ≤ q
          · have hne : q - R (u.count 1) ≠ 0 := by omega
            simp [heq, hle, hne]
          · simp [heq, hle]
      · intro q
        simp only [List.filter_append, List.map_append, slotCount_append, hS2 q, hz2_f,
          slotCount_replicate_zero, hcnt2_u, List.length_append, List.length_singleton,
          Finset.sum_range_succ]
        have htail : (∑ i ∈ Finset.range u.length,
            if (u ++ [0])[i]? = some 0 ∧ B (((u ++ [0]).take i).count 1) = q then b' i else 0) =
            ∑ i ∈ Finset.range u.length,
            if u[i]? = some 0 ∧ B ((u.take i).count 1) = q then b i else 0 :=
          Finset.sum_congr rfl fun i hi => by
            have hlt := List.mem_range.mp hi
            rw [List.getElem?_append_left hlt, List.take_append_of_le_length (Nat.le_of_lt hlt)]
            simp [b', Nat.ne_of_lt hlt]
        rw [htail]
        simp only [List.getElem?_append_right (le_refl u.length), Nat.sub_self,
          List.getElem?_cons_zero, true_and, List.take_append_of_le_length (le_refl u.length),
          List.take_length, b', ↓reduceIte]
        by_cases heq : B (u.count 1) = q
        · simp [heq]
        · by_cases hle : B (u.count 1) ≤ q
          · have hne : q - B (u.count 1) ≠ 0 := by omega
            simp [heq, hle, hne]
          · simp [heq, hle]
      · simp [List.filter_append, List.map_append, hz2_t, hRc, List.count_replicate]
      · simp [List.filter_append, List.map_append, hz2_f, hBc, List.count_replicate]
    · simp only [Fin.isValue, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at hz2
      cases z2 with
      | nil => simp at hz2
      | cons p ps =>
        cases ps with
        | cons _ _ => simp at hz2
        | nil =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hz2
          obtain ⟨x, side⟩ := p
          dsimp only at hz2; subst x
          let n1 := u.count 1
          let R' : ℕ → ℕ := fun j => if j ≤ n1 then R j else R n1 + (if side then 1 else 0) + (j - (n1 + 1))
          let B' : ℕ → ℕ := fun j => if j ≤ n1 then B j else B n1 + (if side then 0 else 1)
          have hRm' : Monotone R' := by
            intro i j hij; dsimp only [R']
            by_cases h1 : i ≤ n1 <;> by_cases h2 : j ≤ n1
            · rw [if_pos h1, if_pos h2]; exact hRm hij
            · rw [if_pos h1, if_neg h2]; have := hRm h1; cases side <;> simp <;> omega
            · omega
            · rw [if_neg h1, if_neg h2]; cases side <;> simp <;> omega
          have hBm' : Monotone B' := by
            intro i j hij; dsimp only [B']
            by_cases h1 : i ≤ n1 <;> by_cases h2 : j ≤ n1
            · rw [if_pos h1, if_pos h2]; exact hBm hij
            · rw [if_pos h1, if_neg h2]; have := hBm h1; cases side <;> simp <;> omega
            · omega
            · rw [if_neg h1, if_neg h2]
          have hRB' : ∀ j, R' j + B' j = j := by
            intro j; dsimp only [R', B']
            by_cases h : j ≤ n1
            · rw [if_pos h, if_pos h]; exact hRB j
            · rw [if_neg h, if_neg h]; have := hRB n1; cases side <;> simp <;> omega
          have htake_le : ∀ i < u.length, (u.take i).count 1 ≤ n1 := fun i hi => by
            dsimp only [n1]
            have hsub := congrArg (List.count (1 : Fin 2)) (List.take_append_drop i u)
            rw [List.count_append] at hsub; omega
          let r' := fun i => if i = u.length then 0 else r i
          let b' := fun i => if i = u.length then 0 else b i
          refine ⟨r', b', R', B', hRm', hBm', hRB', ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro i hi h0
            simp only [List.length_append, List.length_singleton] at hi
            by_cases he : i = u.length
            · subst he; simp at h0
            · have hlt : i < u.length := by omega
              rw [List.getElem?_append_left hlt] at h0
              simp [r', b', he, h0sum i hlt h0]
          · intro i hi h1
            simp only [List.length_append, List.length_singleton] at hi
            by_cases he : i = u.length
            · subst he; simp [r', b']
            · have hlt : i < u.length := by omega
              rw [List.getElem?_append_left hlt] at h1
              simp [r', b', he, h1zero i hlt h1]
          · intro q
            have hlast : slotCount (([(1, side)].filter Prod.snd).map Prod.fst) (q - ((z1.filter Prod.snd).map Prod.fst).count 1) = 0 := by
              cases side <;> simp [slotCount, slotCount_singleton_one]
            simp only [List.filter_append, List.map_append, slotCount_append, hlast, ite_self,
              add_zero, hS1 q, List.length_append, List.length_singleton, Finset.sum_range_succ]
            have hhead : (if (u ++ [1])[u.length]? = some 0 ∧ R' (((u ++ [1]).take u.length).count 1) = q then r' u.length else 0) = 0 := by
              simp [r']
            rw [hhead, add_zero]
            apply Finset.sum_congr rfl; intro i hi
            have hlt := List.mem_range.mp hi
            rw [List.getElem?_append_left hlt, List.take_append_of_le_length (Nat.le_of_lt hlt)]
            have hR_eq : R' ((u.take i).count 1) = R ((u.take i).count 1) := by
              dsimp only [R']; rw [if_pos (htake_le i hlt)]
            rw [hR_eq]; simp [r', Nat.ne_of_lt hlt]
          · intro q
            have hlast : slotCount (([(1, side)].filter (fun p => !p.2)).map Prod.fst) (q - ((z1.filter (fun p => !p.2)).map Prod.fst).count 1) = 0 := by
              cases side <;> simp [slotCount, slotCount_singleton_one]
            simp only [List.filter_append, List.map_append, slotCount_append, hlast, ite_self,
              add_zero, hS2 q, List.length_append, List.length_singleton, Finset.sum_range_succ]
            have hhead : (if (u ++ [1])[u.length]? = some 0 ∧ B' (((u ++ [1]).take u.length).count 1) = q then b' u.length else 0) = 0 := by
              simp [b']
            rw [hhead, add_zero]
            apply Finset.sum_congr rfl; intro i hi
            have hlt := List.mem_range.mp hi
            rw [List.getElem?_append_left hlt, List.take_append_of_le_length (Nat.le_of_lt hlt)]
            have hB_eq : B' ((u.take i).count 1) = B ((u.take i).count 1) := by
              dsimp only [B']; rw [if_pos (htake_le i hlt)]
            rw [hB_eq]; simp [b', Nat.ne_of_lt hlt]
          · dsimp only [R']
            rw [List.count_append, List.count_singleton_self, if_neg (by dsimp only [n1]; omega)]
            cases side <;> simp [List.filter_append, List.map_append, hRc, n1]
          · dsimp only [B']
            rw [List.count_append, List.count_singleton_self, if_neg (by dsimp only [n1]; omega)]
            cases side <;> simp [List.filter_append, List.map_append, hBc, n1]

-- Part 2 core: reconstruct a tagged list from (r, b, R, B) matching expandWord u d
private lemma build_tagged_expanded :
    ∀ (u : List (Fin 2)) (d r b : ℕ → ℕ) (R B : ℕ → ℕ),
      Monotone R → Monotone B →
      (∀ j, R j + B j = j) →
      (∀ i < u.length, u[i]? = some 0 → r i + b i = d i) →
      ∃ z : List (Fin 2 × Bool),
        z.map Prod.fst = expandWord u d ∧
        ((z.filter Prod.snd).map Prod.fst).count 1 = R (u.count 1) ∧
        ((z.filter (fun p => !p.2)).map Prod.fst).count 1 = B (u.count 1) ∧
        (∀ q, slotCount ((z.filter Prod.snd).map Prod.fst) q =
          ∑ i ∈ Finset.range u.length, if u[i]? = some 0 ∧ R ((u.take i).count 1) = q then r i else 0) ∧
        (∀ q, slotCount ((z.filter (fun p => !p.2)).map Prod.fst) q =
          ∑ i ∈ Finset.range u.length, if u[i]? = some 0 ∧ B ((u.take i).count 1) = q then b i else 0) := by
  intro u
  induction u using List.reverseRecOn with
  | nil =>
    intro d r b R B _ _ hRB _
    have h0 := hRB 0
    exact ⟨[], by simp [expandWord], by simp; omega, by simp; omega,
      by simp [slotCount], by simp [slotCount]⟩
  | append_singleton u c ih =>
    intro d r b R B hRm hBm hRB hsum
    have hsum' : ∀ i < u.length, u[i]? = some 0 → r i + b i = d i := by
      intro i hi h0
      apply hsum i (by simp; omega)
      rw [List.getElem?_append_left hi, h0]
    obtain ⟨z1, hz1, hRc, hBc, hS1, hS2⟩ := ih d r b R B hRm hBm hRB hsum'
    rw [expandWord_append_singleton]
    rcases (show c = 0 ∨ c = 1 by fin_cases c <;> decide) with rfl | rfl
    · -- c = 0: append r(u.length) true zeros and b(u.length) false zeros
      let z2 := List.replicate (r u.length) ((0 : Fin 2), true) ++
                List.replicate (b u.length) ((0 : Fin 2), false)
      have hrb0 : r u.length + b u.length = d u.length := by
        apply hsum u.length (by simp)
        simp
      have hz2_map : z2.map Prod.fst = List.replicate (d u.length) 0 := by
        simp [z2, hrb0]
      have hz2_t : (z2.filter Prod.snd).map Prod.fst = List.replicate (r u.length) 0 := by
        simp [z2, List.filter_append]
      have hz2_f : (z2.filter (fun p => !p.2)).map Prod.fst = List.replicate (b u.length) 0 := by
        simp [z2, List.filter_append]
      refine ⟨z1 ++ z2, by simp [hz1, hz2_map], ?_, ?_, ?_, ?_⟩
      · simp [List.filter_append, List.map_append, hz2_t, hRc, List.count_replicate]
      · simp [List.filter_append, List.map_append, hz2_f, hBc, List.count_replicate]
      · intro q
        simp only [List.filter_append, List.map_append, slotCount_append, hS1 q, hz2_t,
          slotCount_replicate_zero, hRc, List.length_append, List.length_singleton,
          Finset.sum_range_succ]
        have htail : (∑ i ∈ Finset.range u.length,
            if (u ++ [0])[i]? = some 0 ∧ R (((u ++ [0]).take i).count 1) = q then r i else 0) =
            ∑ i ∈ Finset.range u.length,
            if u[i]? = some 0 ∧ R ((u.take i).count 1) = q then r i else 0 :=
          Finset.sum_congr rfl fun i hi => by
            have hlt := Finset.mem_range.mp hi
            rw [List.getElem?_append_left hlt, List.take_append_of_le_length (Nat.le_of_lt hlt)]
        rw [htail]
        simp only [List.getElem?_append_right (le_refl u.length), Nat.sub_self,
          List.getElem?_cons_zero, true_and, List.take_append_of_le_length (le_refl u.length),
          List.take_length]
        by_cases heq : R (u.count 1) = q
        · simp [heq]
        · by_cases hle : R (u.count 1) ≤ q
          · have hne : q - R (u.count 1) ≠ 0 := by omega
            simp [heq, hle, hne]
          · simp [heq, hle]
      · intro q
        simp only [List.filter_append, List.map_append, slotCount_append, hS2 q, hz2_f,
          slotCount_replicate_zero, hBc, List.length_append, List.length_singleton,
          Finset.sum_range_succ]
        have htail : (∑ i ∈ Finset.range u.length,
            if (u ++ [0])[i]? = some 0 ∧ B (((u ++ [0]).take i).count 1) = q then b i else 0) =
            ∑ i ∈ Finset.range u.length,
            if u[i]? = some 0 ∧ B ((u.take i).count 1) = q then b i else 0 :=
          Finset.sum_congr rfl fun i hi => by
            have hlt := Finset.mem_range.mp hi
            rw [List.getElem?_append_left hlt, List.take_append_of_le_length (Nat.le_of_lt hlt)]
        rw [htail]
        simp only [List.getElem?_append_right (le_refl u.length), Nat.sub_self,
          List.getElem?_cons_zero, true_and, List.take_append_of_le_length (le_refl u.length),
          List.take_length]
        by_cases heq : B (u.count 1) = q
        · simp [heq]
        · by_cases hle : B (u.count 1) ≤ q
          · have hne : q - B (u.count 1) ≠ 0 := by omega
            simp [heq, hle, hne]
          · simp [heq, hle]
    · -- c = 1: append [(1, side)] where side = decide (R(n1+1) = R n1 + 1)
      let n1 := u.count 1
      let side : Bool := decide (R (n1 + 1) = R n1 + 1)
      have hstep : (side = true ∧ R (n1 + 1) = R n1 + 1 ∧ B (n1 + 1) = B n1) ∨
                   (side = false ∧ R (n1 + 1) = R n1 ∧ B (n1 + 1) = B n1 + 1) := by
        have h1 := hRB n1
        have h2 := hRB (n1 + 1)
        have h3 : R n1 ≤ R (n1 + 1) := hRm (Nat.le_succ n1)
        have h4 : B n1 ≤ B (n1 + 1) := hBm (Nat.le_succ n1)
        by_cases hs : R (n1 + 1) = R n1 + 1
        · left; refine ⟨by simp [side, hs], hs, by omega⟩
        · right; refine ⟨by simp [side, hs], by omega, by omega⟩
      refine ⟨z1 ++ [(1, side)], by simp [hz1], ?_, ?_, ?_, ?_⟩
      · rcases hstep with ⟨hs, hR1, _⟩ | ⟨hs, hR1, _⟩ <;>
          simp [List.filter_append, List.map_append, hs, hRc, hR1, n1]
      · rcases hstep with ⟨hs, _, hB1⟩ | ⟨hs, _, hB1⟩ <;>
          simp [List.filter_append, List.map_append, hs, hBc, hB1, n1]
      · intro q
        have hlast : slotCount (([(1, side)].filter Prod.snd).map Prod.fst) (q - ((z1.filter Prod.snd).map Prod.fst).count 1) = 0 := by
          cases side <;> simp [slotCount, slotCount_singleton_one]
        simp only [List.filter_append, List.map_append, slotCount_append, hlast, ite_self,
          add_zero, hS1 q, List.length_append, List.length_singleton, Finset.sum_range_succ]
        have hhead : (if (u ++ [1])[u.length]? = some 0 ∧ R (((u ++ [1]).take u.length).count 1) = q then r u.length else 0) = 0 := by
          simp
        rw [hhead, add_zero]
        exact Finset.sum_congr rfl fun i hi => by
          have hlt := Finset.mem_range.mp hi
          rw [List.getElem?_append_left hlt, List.take_append_of_le_length (Nat.le_of_lt hlt)]
      · intro q
        have hlast : slotCount (([(1, side)].filter (fun p => !p.2)).map Prod.fst) (q - ((z1.filter (fun p => !p.2)).map Prod.fst).count 1) = 0 := by
          cases side <;> simp [slotCount, slotCount_singleton_one]
        simp only [List.filter_append, List.map_append, slotCount_append, hlast, ite_self,
          add_zero, hS2 q, List.length_append, List.length_singleton, Finset.sum_range_succ]
        have hhead : (if (u ++ [1])[u.length]? = some 0 ∧ B (((u ++ [1]).take u.length).count 1) = q then b u.length else 0) = 0 := by
          simp
        rw [hhead, add_zero]
        exact Finset.sum_congr rfl fun i hi => by
          have hlt := Finset.mem_range.mp hi
          rw [List.getElem?_append_left hlt, List.take_append_of_le_length (Nat.le_of_lt hlt)]

-- Helper: prove the `put` direction for any live predicate subset of zeros
private lemma shuffle_of_put {v : List (Fin 2)}
    (R B : ℕ → ℕ)
    (hRm : Monotone R) (hBm : Monotone B)
    (hRB : ∀ j, R j + B j = j)
    (hbal_ones : R (v.count 1) = B (v.count 1))
    (live : Fin v.length → Prop)
    (hlive0 : ∀ i : Fin v.length, live i → v.get i = 0)
    (f : Fin v.length → Fin v.length)
    (hf_inj : Function.Injective f)
    (hf_edge : ∀ i : Fin v.length, live i → live (f i) ∧
      (R ((v.take i.val).count 1) = B ((v.take (f i).val).count 1) ∨
       R ((v.take (f i).val).count 1) = B ((v.take i.val).count 1))) :
    IsShuffleSquare (expandWord v (fun i => if h : i < v.length then (if live ⟨i, h⟩ then 2 else 0) else 0)) := by
  let I := Fin v.length
  let k : I → ℕ := fun i => (v.take i.val).count 1
  -- Image of S_live under injective f into S_live equals S_live!
  let S_live : Finset I := Finset.univ.filter live
  have hsub : S_live.image f ⊆ S_live := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hf_edge x (Finset.mem_filter.mp hx).2).1⟩
  have hcard : (S_live.image f).card = S_live.card :=
    Finset.card_image_of_injective S_live hf_inj
  have himg_eq : S_live.image f = S_live := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  -- Define r and b via the directed edges i -> f i for i in S_live!
  let r1 : I → ℕ := fun i => if live i ∧ R (k i) = B (k (f i)) then 1 else 0
  let b1 : I → ℕ := fun i => if live i ∧ ¬ (R (k i) = B (k (f i))) then 1 else 0
  let r2 : I → ℕ := fun j => if ∃ i, live i ∧ f i = j ∧ ¬ (R (k i) = B (k j)) then 1 else 0
  let b2 : I → ℕ := fun j => if ∃ i, live i ∧ f i = j ∧ R (k i) = B (k j) then 1 else 0
  let rI : I → ℕ := fun i => r1 i + r2 i
  let bI : I → ℕ := fun i => b1 i + b2 i
  let d : ℕ → ℕ := fun i => if h : i < v.length then (if live ⟨i, h⟩ then 2 else 0) else 0
  let r : ℕ → ℕ := fun i => if h : i < v.length then rI ⟨i, h⟩ else 0
  let b : ℕ → ℕ := fun i => if h : i < v.length then bI ⟨i, h⟩ else 0
  have hrb_sum : ∀ i : I, rI i + bI i = if live i then 2 else 0 := by
    intro i
    have h1 : r1 i + b1 i = if live i then 1 else 0 := by
      dsimp only [r1, b1]
      by_cases hl : live i <;> by_cases hrb : R (k i) = B (k (f i)) <;> simp [hl, hrb]
    have h2 : r2 i + b2 i = if live i then 1 else 0 := by
      dsimp only [r2, b2]
      by_cases hl : live i
      · have hmem : i ∈ S_live.image f := by
          rw [himg_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩
        obtain ⟨j, hj, hfj⟩ := Finset.mem_image.mp hmem
        have hjl : live j := (Finset.mem_filter.mp hj).2
        have huniq : ∀ j', f j' = i → j' = j := fun j' h => hf_inj (h.trans hfj.symm)
        by_cases hrb : R (k j) = B (k i)
        · have hr2 : ¬ ∃ j', live j' ∧ f j' = i ∧ ¬ (R (k j') = B (k i)) := by
            rintro ⟨j', _, hfj', hne⟩; rw [huniq j' hfj'] at hne; exact hne hrb
          have hb2 : ∃ j', live j' ∧ f j' = i ∧ R (k j') = B (k i) := ⟨j, hjl, hfj, hrb⟩
          simp [hl, hr2, hb2]
        · have hr2 : ∃ j', live j' ∧ f j' = i ∧ ¬ (R (k j') = B (k i)) := ⟨j, hjl, hfj, hrb⟩
          have hb2 : ¬ ∃ j', live j' ∧ f j' = i ∧ R (k j') = B (k i) := by
            rintro ⟨j', _, hfj', he⟩; rw [huniq j' hfj'] at he; exact hrb he
          simp [hl, hr2, hb2]
      · have hr2 : ¬ ∃ j, live j ∧ f j = i ∧ ¬ (R (k j) = B (k i)) := by
          rintro ⟨j, hjl, rfl, _⟩; exact hl (hf_edge j hjl).1
        have hb2 : ¬ ∃ j, live j ∧ f j = i ∧ R (k j) = B (k i) := by
          rintro ⟨j, hjl, rfl, _⟩; exact hl (hf_edge j hjl).1
        simp [hl, hr2, hb2]
    dsimp only [rI, bI]
    by_cases hl : live i <;> simp [hl] at h1 h2 ⊢ <;> omega
  have hsum_d : ∀ i < v.length, v[i]? = some 0 → r i + b i = d i := by
    intro i hi _
    dsimp only [r, b, d]
    rw [dif_pos hi, dif_pos hi, dif_pos hi]
    exact hrb_sum ⟨i, hi⟩
  -- Balance of r2 vs b1 and b2 vs r1 for every q
  have hbal_r1_b2 : ∀ q : ℕ, (∑ j : I, if R (k j) = q then r1 j else 0) =
      ∑ j : I, if B (k j) = q then b2 j else 0 := by
    intro q
    have hsub1 : (∑ j : I, if B (k j) = q then b2 j else 0) =
        ∑ j ∈ S_live, if B (k j) = q then b2 j else 0 :=
      (Finset.sum_subset (Finset.subset_univ S_live) (fun j _ hj => by
        have hl : ¬ live j := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hb2 : ¬ ∃ i, live i ∧ f i = j ∧ R (k i) = B (k j) := by
          rintro ⟨i, hi, rfl, _⟩; exact hl (hf_edge i hi).1
        simp [b2, hb2])).symm
    have hsub2 : (∑ i : I, if R (k i) = q then r1 i else 0) =
        ∑ i ∈ S_live, if R (k i) = q then r1 i else 0 :=
      (Finset.sum_subset (Finset.subset_univ S_live) (fun i _ hi => by
        have hl : ¬ live i := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [r1, hl])).symm
    rw [hsub1, hsub2]
    conv_rhs => rw [← himg_eq, Finset.sum_image (fun x _ y _ h => hf_inj h)]
    apply Finset.sum_congr rfl; intro i hi
    have hli : live i := (Finset.mem_filter.mp hi).2
    have huniq : (∃ i', live i' ∧ f i' = f i ∧ R (k i') = B (k (f i))) ↔ R (k i) = B (k (f i)) := by
      constructor
      · rintro ⟨i', _, hfi, he⟩; rwa [hf_inj hfi] at he
      · intro he; exact ⟨i, hli, rfl, he⟩
    by_cases hrb : R (k i) = B (k (f i))
    · have hr1_val : r1 i = 1 := by dsimp only [r1]; simp [hli, hrb]
      have hb2_val : b2 (f i) = 1 := by dsimp only [b2]; rw [if_pos (huniq.mpr hrb)]
      rw [hr1_val, hb2_val, hrb]
    · have hr1_val : r1 i = 0 := by dsimp only [r1]; simp [hli, hrb]
      have hb2_val : b2 (f i) = 0 := by dsimp only [b2]; rw [if_neg (mt huniq.mp hrb)]
      rw [hr1_val, hb2_val, ite_self, ite_self]
  have hbal_r2_b1 : ∀ q : ℕ, (∑ j : I, if R (k j) = q then r2 j else 0) =
      ∑ j : I, if B (k j) = q then b1 j else 0 := by
    intro q
    have hsub1 : (∑ j : I, if R (k j) = q then r2 j else 0) =
        ∑ j ∈ S_live, if R (k j) = q then r2 j else 0 :=
      (Finset.sum_subset (Finset.subset_univ S_live) (fun j _ hj => by
        have hl : ¬ live j := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hr2 : ¬ ∃ i, live i ∧ f i = j ∧ ¬ (R (k i) = B (k j)) := by
          rintro ⟨i, hi, rfl, _⟩; exact hl (hf_edge i hi).1
        simp [r2, hr2])).symm
    have hsub2 : (∑ i : I, if B (k i) = q then b1 i else 0) =
        ∑ i ∈ S_live, if B (k i) = q then b1 i else 0 :=
      (Finset.sum_subset (Finset.subset_univ S_live) (fun i _ hi => by
        have hl : ¬ live i := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [b1, hl])).symm
    rw [hsub1, hsub2]
    conv_lhs => rw [← himg_eq, Finset.sum_image (fun x _ y _ h => hf_inj h)]
    apply Finset.sum_congr rfl; intro i hi
    have hli : live i := (Finset.mem_filter.mp hi).2
    have huniq : (∃ i', live i' ∧ f i' = f i ∧ ¬ (R (k i') = B (k (f i)))) ↔ ¬ (R (k i) = B (k (f i))) := by
      constructor
      · rintro ⟨i', _, hfi, he⟩; rwa [hf_inj hfi] at he
      · intro he; exact ⟨i, hli, rfl, he⟩
    by_cases hrb : R (k i) = B (k (f i))
    · have hb1_val : b1 i = 0 := by dsimp only [b1]; simp [hli, hrb]
      have hr2_val : r2 (f i) = 0 := by dsimp only [r2]; rw [if_neg (mt huniq.mp (not_not.mpr hrb))]
      rw [hb1_val, hr2_val, ite_self, ite_self]
    · have hrev : R (k (f i)) = B (k i) := (hf_edge i hli).2.resolve_left hrb
      have hb1_val : b1 i = 1 := by dsimp only [b1]; simp [hli, hrb]
      have hr2_val : r2 (f i) = 1 := by dsimp only [r2]; rw [if_pos (huniq.mpr hrb)]
      rw [hb1_val, hr2_val, hrev]
  have hbal : ∀ q : ℕ, (∑ i : I, if R (k i) = q then rI i else 0) =
      ∑ i : I, if B (k i) = q then bI i else 0 := by
    intro q
    have split_r : (∑ i : I, if R (k i) = q then rI i else 0) =
        (∑ i : I, if R (k i) = q then r1 i else 0) + (∑ i : I, if R (k i) = q then r2 i else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by dsimp only [rI]; split_ifs <;> omega
    have split_b : (∑ i : I, if B (k i) = q then bI i else 0) =
        (∑ i : I, if B (k i) = q then b1 i else 0) + (∑ i : I, if B (k i) = q then b2 i else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by dsimp only [bI]; split_ifs <;> omega
    rw [split_r, split_b, hbal_r1_b2 q, hbal_r2_b1 q, add_comm]
  obtain ⟨z, hz_map, hz_Rc, hz_Bc, hz_S1, hz_S2⟩ := build_tagged_expanded v d r b R B hRm hBm hRB hsum_d
  rw [tagged_iff]
  refine ⟨z, hz_map, ?_⟩
  apply eq_of_count_one_and_slotCount
  · rw [hz_Rc, hz_Bc, hbal_ones]
  · intro q
    rw [hz_S1 q, hz_S2 q]
    have to_fin_r : (∑ i ∈ Finset.range v.length, if v[i]? = some 0 ∧ R ((v.take i).count 1) = q then r i else 0) =
        ∑ i : I, if R (k i) = q then rI i else 0 := by
      rw [Finset.sum_range]
      apply Finset.sum_congr rfl; intro i _
      dsimp only [r, k]
      rw [dif_pos i.isLt]
      by_cases h0 : v[i.val]? = some 0
      · have h0' : v[i.val] = 0 := by rw [List.getElem?_eq_getElem i.isLt] at h0; exact Option.some.inj h0
        simp [h0']
      · have hnl : ¬ live i := fun hl => by
          have hg := hlive0 i hl
          exact h0 (by rw [List.getElem?_eq_getElem i.isLt]; exact congrArg some hg)
        have hzero := hrb_sum i
        rw [if_neg hnl] at hzero
        have hr0 : rI i = 0 := by omega
        simp [hr0]
    have to_fin_b : (∑ i ∈ Finset.range v.length, if v[i]? = some 0 ∧ B ((v.take i).count 1) = q then b i else 0) =
        ∑ i : I, if B (k i) = q then bI i else 0 := by
      rw [Finset.sum_range]
      apply Finset.sum_congr rfl; intro i _
      dsimp only [b, k]
      rw [dif_pos i.isLt]
      by_cases h0 : v[i.val]? = some 0
      · have h0' : v[i.val] = 0 := by rw [List.getElem?_eq_getElem i.isLt] at h0; exact Option.some.inj h0
        simp [h0']
      · have hnl : ¬ live i := fun hl => by
          have hg := hlive0 i hl
          exact h0 (by rw [List.getElem?_eq_getElem i.isLt]; exact congrArg some hg)
        have hzero := hrb_sum i
        rw [if_neg hnl] at hzero
        have hb0 : bI i = 0 := by omega
        simp [hb0]
    rw [to_fin_r, to_fin_b, hbal q]

end ShuffleSquareR2LeafH1

theorem OMA.solution : OMA.R_shuffle_square_two_cuts_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro x y z
  dsimp only
  intro hss
  let E : List (Fin 2) → List (Fin 2) := fun w => w.flatMap fun a => if a = 0 then [0,0] else [1]
  let v : List (Fin 2) := x ++ [(0 : Fin 2)] ++ y ++ [(0 : Fin 2)] ++ z
  let I := Fin v.length
  let a : I := ⟨x.length, by simp [v]⟩
  let b : I := ⟨x.length + 1 + y.length, by simp [v]; omega⟩
  let g := fun i : I => if i ≠ a ∧ i ≠ b ∧ v.get i = (0 : Fin 2) then (1:ℕ) else 0
  let k := fun i : I => (v.take i.val).count 1
  constructor
  · -- Part 1: extract (R, B, M) from IsShuffleSquare (E (E x ++ [0] ++ E y ++ [0] ++ E z))
    let d : ℕ → ℕ := fun i =>
      if i ≠ x.length ∧ i ≠ x.length + 1 + y.length ∧ v[i]? = some 0 then 4
      else if i = x.length ∨ i = x.length + 1 + y.length then 2 else 0
    have hss_exp : OMA.S_shuffle_square_two_cuts.IsShuffleSquare (ShuffleSquareR2LeafH1.expandWord v d) := by
      have heq := ShuffleSquareR2LeafH1.expandWord_eq_E_double x y z
      exact heq.symm ▸ hss
    obtain ⟨z_tag, hz_map, hz_eq⟩ := (ShuffleSquareR2LeafH1.tagged_iff _).mp hss_exp
    obtain ⟨rv, bv, R, B, hRm, hBm, hRB, h0sum, h1zero, hS1, hS2, hRc, hBc⟩ :=
      ShuffleSquareR2LeafH1.decompose_expanded v d z_tag hz_map
    have hbal_ones : R (v.count 1) = B (v.count 1) := by
      rw [hRc, hBc, hz_eq]
    let rI : I → ℕ := fun i => if v[i.val]? = some 0 then rv i.val else 0
    let bI : I → ℕ := fun i => if v[i.val]? = some 0 then bv i.val else 0
    have hbal_I : ∀ q : ℕ, (∑ i : I, if R (k i) = q then rI i else 0) =
        ∑ i : I, if B (k i) = q then bI i else 0 := by
      intro q
      have hsq := congrArg (fun w => ShuffleSquareR2LeafH1.slotCount w q) hz_eq
      rw [hS1 q, hS2 q, Finset.sum_range, Finset.sum_range] at hsq
      convert hsq using 1
      · apply Finset.sum_congr rfl; intro i _
        dsimp only [rI, k]; by_cases h0 : v[i.val]? = some 0 <;> by_cases hR : R ((v.take i.val).count 1) = q <;> simp [hR]
      · apply Finset.sum_congr rfl; intro i _
        dsimp only [bI, k]; by_cases h0 : v[i.val]? = some 0 <;> by_cases hB : B ((v.take i.val).count 1) = q <;> simp [hB]
    obtain ⟨m, hmr, hmb, hmRB⟩ := ShuffleSquareR2LeafH1.exists_pair_matrix rI bI (fun i => R (k i)) (fun i => B (k i)) hbal_I
    let M : I → I → ℕ := fun i j => m i j + m j i
    refine ⟨R, B, ⟨hRm, hBm, hRB, hbal_ones⟩, M, ?_, ?_, ?_⟩
    · intro i j; dsimp only [M]; omega
    · intro i
      dsimp only [M]
      rw [Finset.sum_add_distrib, hmr i, hmb i]
      dsimp only [rI, bI]
      by_cases h0 : v[i.val]? = some 0
      · rw [if_pos h0, if_pos h0, h0sum i.val i.isLt h0]
        dsimp only [d, g]
        have ha_eq : i = a ↔ i.val = x.length := by simp [Fin.ext_iff, a]
        have hb_eq : i = b ↔ i.val = x.length + 1 + y.length := by simp [Fin.ext_iff, b]
        have hvg0 : v.get i = 0 := by
          rw [List.getElem?_eq_getElem i.isLt] at h0; exact Option.some.inj h0
        by_cases hia : i.val = x.length
        · have hne : x.length ≠ x.length + 1 + y.length := by omega
          have hia' : i = a := ha_eq.mpr hia
          have hnb' : i ≠ b := fun h => hne (hia ▸ hb_eq.mp h)
          rw [if_neg (by intro ⟨h, _⟩; exact h hia), if_pos (Or.inl hia), if_neg (by intro ⟨h, _⟩; exact h hia'),
              if_pos hia', if_neg hnb']
        · by_cases hib : i.val = x.length + 1 + y.length
          · have hna' : i ≠ a := fun h => hia (ha_eq.mp h)
            have hib' : i = b := hb_eq.mpr hib
            rw [if_neg (by intro ⟨_, h, _⟩; exact h hib), if_pos (Or.inr hib), if_neg (by intro ⟨_, h, _⟩; exact h hib'),
                if_neg hna', if_pos hib']
          · have hna' : i ≠ a := fun h => hia (ha_eq.mp h)
            have hnb' : i ≠ b := fun h => hib (hb_eq.mp h)
            rw [if_pos ⟨hia, hib, h0⟩, if_pos ⟨hna', hnb', hvg0⟩, if_neg hna', if_neg hnb']
      · rw [if_neg h0, if_neg h0, add_zero]
        have ha_ne : i ≠ a := by
          intro h; apply h0; rw [h]; exact ShuffleSquareR2LeafH1.v_getElem_a x y z
        have hb_ne : i ≠ b := by
          intro h; apply h0; rw [h]; exact ShuffleSquareR2LeafH1.v_getElem_b x y z
        have hv_ne : v.get i ≠ 0 := by
          intro h; apply h0; rw [List.getElem?_eq_getElem i.isLt]; exact congrArg some h
        rw [if_neg (by intro ⟨_, _, h⟩; exact hv_ne h), if_neg ha_ne, if_neg hb_ne]
    · intro i j hij
      dsimp only [M] at hij
      by_cases h1 : 0 < m i j
      · exact Or.inl (hmRB i j h1)
      · exact Or.inr (hmRB j i (by omega))
  · -- Part 2: put R B a and put R B b
    intro R B ⟨hRm, hBm, hRB, hbal_ones⟩
    constructor
    · rintro ⟨f, hf_inj, hf_edge⟩
      have hss_exp := ShuffleSquareR2LeafH1.shuffle_of_put R B hRm hBm hRB hbal_ones
        (fun i : I => g i = 1 ∨ i = a)
        (by
          intro i hi
          rcases hi with hg1 | rfl
          · by_contra hne
            dsimp only [g] at hg1
            rw [if_neg (by intro ⟨_, _, h⟩; exact hne h)] at hg1
            omega
          · have ha0 := ShuffleSquareR2LeafH1.v_getElem_a x y z
            rw [List.getElem?_eq_getElem a.isLt] at ha0
            exact Option.some.inj ha0)
        f hf_inj hf_edge
      have hcongr : ShuffleSquareR2LeafH1.expandWord v
          (fun i => if h : i < v.length then (if g ⟨i, h⟩ = 1 ∨ (⟨i, h⟩ : I) = a then 2 else 0) else 0) =
          ShuffleSquareR2LeafH1.expandWord v
          (fun i => if (i ≠ x.length ∧ i ≠ x.length + 1 + y.length ∧ v[i]? = some 0) ∨ i = x.length then 2 else 0) := by
        apply ShuffleSquareR2LeafH1.expandWord_congr_d
        intro i hi h0
        rw [dif_pos hi]
        have hvg : v.get ⟨i, hi⟩ = 0 := by
          rw [List.getElem?_eq_getElem hi] at h0; exact Option.some.inj h0
        have hiff : (g ⟨i, hi⟩ = 1 ∨ (⟨i, hi⟩ : I) = a) ↔
            ((i ≠ x.length ∧ i ≠ x.length + 1 + y.length ∧ v[i]? = some 0) ∨ i = x.length) := by
          have hne_a : ((⟨i, hi⟩ : I) = a) ↔ i = x.length := by simp only [a, Fin.ext_iff]
          have hne_b : ((⟨i, hi⟩ : I) = b) ↔ i = x.length + 1 + y.length := by simp only [b, Fin.ext_iff]
          rw [hne_a]
          constructor
          · rintro (hg1 | rfl)
            · left
              by_cases h1 : i = x.length
              · subst h1; dsimp only [g] at hg1; rw [if_neg (by intro ⟨h, _⟩; exact h (hne_a.mpr rfl))] at hg1; omega
              · by_cases h2 : i = x.length + 1 + y.length
                · subst h2; dsimp only [g] at hg1; rw [if_neg (by intro ⟨_, h, _⟩; exact h (hne_b.mpr rfl))] at hg1; omega
                · exact ⟨h1, h2, h0⟩
            · exact Or.inr rfl
          · rintro (⟨h1, h2, _⟩ | rfl)
            · left; dsimp only [g]; rw [if_pos ⟨mt hne_a.mp h1, mt hne_b.mp h2, hvg⟩]
            · exact Or.inr rfl
        by_cases hc : (i ≠ x.length ∧ i ≠ x.length + 1 + y.length ∧ v[i]? = some 0) ∨ i = x.length
        · rw [if_pos (hiff.mpr hc), if_pos hc]
        · rw [if_neg (mt hiff.mp hc), if_neg hc]
      have hss_eq : ShuffleSquareR2LeafH1.expandWord v
          (fun i => if h : i < v.length then (if g ⟨i, h⟩ = 1 ∨ (⟨i, h⟩ : I) = a then 2 else 0) else 0) =
          E (x ++ [0] ++ y ++ z) := by
        calc _ = ShuffleSquareR2LeafH1.expandWord v
              (fun i => if (i ≠ x.length ∧ i ≠ x.length + 1 + y.length ∧ v[i]? = some 0) ∨ i = x.length then 2 else 0) := hcongr
          _ = E (x ++ [0] ++ y ++ z) := ShuffleSquareR2LeafH1.expandWord_eq_E_drop_b x y z
      change OMA.S_shuffle_square_two_cuts.IsShuffleSquare (E (x ++ [0] ++ y ++ z))
      rw [← hss_eq]
      refine (congrArg OMA.S_shuffle_square_two_cuts.IsShuffleSquare ?_).mp hss_exp
      congr 1; funext i; by_cases h : i < v.length
      · rw [dif_pos h, dif_pos h]; congr 1
      · rw [dif_neg h, dif_neg h]
    · rintro ⟨f, hf_inj, hf_edge⟩
      have hss_exp := ShuffleSquareR2LeafH1.shuffle_of_put R B hRm hBm hRB hbal_ones
        (fun i : I => g i = 1 ∨ i = b)
        (by
          intro i hi
          rcases hi with hg1 | rfl
          · by_contra hne
            dsimp only [g] at hg1
            rw [if_neg (by intro ⟨_, _, h⟩; exact hne h)] at hg1
            omega
          · have hb0 := ShuffleSquareR2LeafH1.v_getElem_b x y z
            rw [List.getElem?_eq_getElem b.isLt] at hb0
            exact Option.some.inj hb0)
        f hf_inj hf_edge
      have hcongr : ShuffleSquareR2LeafH1.expandWord v
          (fun i => if h : i < v.length then (if g ⟨i, h⟩ = 1 ∨ (⟨i, h⟩ : I) = b then 2 else 0) else 0) =
          ShuffleSquareR2LeafH1.expandWord v
          (fun i => if (i ≠ x.length ∧ i ≠ x.length + 1 + y.length ∧ v[i]? = some 0) ∨ i = x.length + 1 + y.length then 2 else 0) := by
        apply ShuffleSquareR2LeafH1.expandWord_congr_d
        intro i hi h0
        rw [dif_pos hi]
        have hvg : v.get ⟨i, hi⟩ = 0 := by
          rw [List.getElem?_eq_getElem hi] at h0; exact Option.some.inj h0
        have hiff : (g ⟨i, hi⟩ = 1 ∨ (⟨i, hi⟩ : I) = b) ↔
            ((i ≠ x.length ∧ i ≠ x.length + 1 + y.length ∧ v[i]? = some 0) ∨ i = x.length + 1 + y.length) := by
          have hne_a : ((⟨i, hi⟩ : I) = a) ↔ i = x.length := by simp only [a, Fin.ext_iff]
          have hne_b : ((⟨i, hi⟩ : I) = b) ↔ i = x.length + 1 + y.length := by simp only [b, Fin.ext_iff]
          rw [hne_b]
          constructor
          · rintro (hg1 | rfl)
            · left
              by_cases h1 : i = x.length
              · subst h1; dsimp only [g] at hg1; rw [if_neg (by intro ⟨h, _⟩; exact h (hne_a.mpr rfl))] at hg1; omega
              · by_cases h2 : i = x.length + 1 + y.length
                · subst h2; dsimp only [g] at hg1; rw [if_neg (by intro ⟨_, h, _⟩; exact h (hne_b.mpr rfl))] at hg1; omega
                · exact ⟨h1, h2, h0⟩
            · exact Or.inr rfl
          · rintro (⟨h1, h2, _⟩ | rfl)
            · left; dsimp only [g]; rw [if_pos ⟨mt hne_a.mp h1, mt hne_b.mp h2, hvg⟩]
            · exact Or.inr rfl
        by_cases hc : (i ≠ x.length ∧ i ≠ x.length + 1 + y.length ∧ v[i]? = some 0) ∨ i = x.length + 1 + y.length
        · rw [if_pos (hiff.mpr hc), if_pos hc]
        · rw [if_neg (mt hiff.mp hc), if_neg hc]
      have hss_eq : ShuffleSquareR2LeafH1.expandWord v
          (fun i => if h : i < v.length then (if g ⟨i, h⟩ = 1 ∨ (⟨i, h⟩ : I) = b then 2 else 0) else 0) =
          E (x ++ y ++ [0] ++ z) := by
        calc _ = ShuffleSquareR2LeafH1.expandWord v
              (fun i => if (i ≠ x.length ∧ i ≠ x.length + 1 + y.length ∧ v[i]? = some 0) ∨ i = x.length + 1 + y.length then 2 else 0) := hcongr
          _ = E (x ++ y ++ [0] ++ z) := ShuffleSquareR2LeafH1.expandWord_eq_E_drop_a x y z
      change OMA.S_shuffle_square_two_cuts.IsShuffleSquare (E (x ++ y ++ [0] ++ z))
      rw [← hss_eq]
      refine (congrArg OMA.S_shuffle_square_two_cuts.IsShuffleSquare ?_).mp hss_exp
      congr 1; funext i; by_cases h : i < v.length
      · rw [dif_pos h, dif_pos h]; congr 1
      · rw [dif_neg h, dif_neg h]