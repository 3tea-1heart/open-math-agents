import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Leaf H1 of H2.R1.H2.R1 (Case B1b J1 v = 4: Bno1 = [w^a], Cp1 on {4, 2})
-- Credit: @pokemonlover1234
--
-- Proves H1 of H2.R1.H2.R1: Odd d, 4 <= w, v = 4 < u, Bno1 = [w^a], Cp1 on {4, 2} containing
-- both 4 and 2. Uses odd_anchor_find_crossing, explicit 2-edge gluing, and pack_24_into_v_buckets_B
-- / c2k_eq_list_24_stars_y (h2_B1b_J1_ncC_v4).

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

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

private lemma multiset_gcd_eq_one_of_mem_one {s : Multiset ℕ} (h1 : 1 ∈ s) : s.gcd = 1 :=
  Nat.eq_one_of_dvd_one (Multiset.gcd_dvd h1)

private lemma multiset_ne_zero_of_mem {s : Multiset ℕ} {a : ℕ} (h : a ∈ s) : s ≠ 0 := by
  rintro rfl; simp at h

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

/-- `minSum (M.sort (· ≤ ·)) k` is at most the sum of any `k`-element submultiset of `M`. -/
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

/-- Lower bound on `minSum L k` for lists with elements `≥ 2`. -/
private lemma minSum_ge_two_mul {L : List ℕ} (h2 : ∀ x ∈ L, 2 ≤ x) {k : ℕ} (hk : k ≤ L.length) :
    2 * k ≤ minSum L k := by
  have hlen : (L.take k).length = k := by rw [List.length_take, Nat.min_eq_left hk]
  have htake2 : ∀ x ∈ L.take k, 2 ≤ x := fun x hx => h2 x (List.mem_of_mem_take hx)
  have hsum : ∀ (A : List ℕ), (∀ x ∈ A, 2 ≤ x) → 2 * A.length ≤ A.sum := by
    intro A hA
    induction A with
    | nil => simp
    | cons a t ih =>
      simp only [List.length_cons, List.sum_cons]
      have := hA a (by simp)
      have := ih (fun x hx => hA x (by simp [hx]))
      omega
  have := hsum (L.take k) htake2
  rw [hlen] at this; exact this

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

private lemma exists_other_elem_of_fullCycleType {m : ℕ} (p : Perm (Fin m)) (u : Fin m)
    {k : ℕ} {rest : Multiset ℕ} (h : fullCycleType p = oL p u ::ₘ k ::ₘ rest) :
    ∃ v : Fin m, ¬ p.SameCycle u v ∧ oL p v = k := by
  classical
  by_cases hk1 : k = 1
  · subst hk1
    have hcnt : (fullCycleType p).count 1 = (Finset.univ.filter (fun x : Fin m => p x = x)).card := by
      have hno1 : p.cycleType.count 1 = 0 :=
        Multiset.count_eq_zero.mpr (fun h1 => by have := two_le_of_mem_cycleType h1; omega)
      have hfix_card : (Finset.univ.filter (fun x : Fin m => p x = x)).card = m - p.cycleType.sum := by
        rw [sum_cycleType]
        have hcompl : (Finset.univ.filter (fun x : Fin m => p x = x)) = p.supportᶜ := by
          ext x; simp [mem_support]
        rw [hcompl, Finset.card_compl, Fintype.card_fin]
      simp [fullCycleType, Multiset.count_add, hno1, hfix_card]
    by_cases hpu : p u = u
    · have hou : oL p u = 1 := (oL_eq_one_iff p u).mpr hpu
      have hge2 : 1 < (Finset.univ.filter (fun x : Fin m => p x = x)).card := by
        rw [← hcnt, h, hou]
        simp
      obtain ⟨v, hv_mem, hvu⟩ := Finset.exists_mem_ne hge2 u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv_mem
      refine ⟨v, fun hsc => hvu (hsc.eq_of_left hpu).symm, (oL_eq_one_iff p v).mpr hv_mem⟩
    · have hge1 : 0 < (Finset.univ.filter (fun x : Fin m => p x = x)).card := by
        rw [← hcnt, h]
        simp only [Multiset.count_cons]
        split_ifs <;> omega
      obtain ⟨v, hv_mem⟩ := Finset.card_pos.mp hge1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv_mem
      refine ⟨v, fun hsc => hpu (hsc.symm.eq_of_left hv_mem ▸ hv_mem), (oL_eq_one_iff p v).mpr hv_mem⟩
  · have hk_pos : 0 < k := by
      have hmem : k ∈ fullCycleType p := by rw [h]; simp
      simp only [fullCycleType, Multiset.mem_add, Multiset.mem_replicate] at hmem
      rcases hmem with hct | ⟨_, rfl⟩
      · have := two_le_of_mem_cycleType hct; omega
      · omega
    have hk2 : 2 ≤ k := by omega
    have hct_count : ∀ x, 2 ≤ x → (fullCycleType p).count x = p.cycleType.count x := by
      intro x hx
      have hrep : (Multiset.replicate (m - p.cycleType.sum) 1).count x = 0 :=
        Multiset.count_eq_zero.mpr (fun hm => by
          have := (Multiset.mem_replicate.mp hm).2; omega)
      simp [fullCycleType, Multiset.count_add, hrep]
    have hct_def : p.cycleType = p.cycleFactorsFinset.val.map (fun c => c.support.card) :=
      Equiv.Perm.cycleType_def p
    by_cases hkeq : oL p u = k
    · have hpu : p u ≠ u := fun h1 => by have := (oL_eq_one_iff p u).mpr h1; omega
      have hge2 : 2 ≤ p.cycleType.count k := by
        rw [← hct_count k hk2, h, hkeq]; simp
      rw [hct_def, Multiset.count_map] at hge2
      have hcard_f : 1 < (p.cycleFactorsFinset.filter (fun c => c.support.card = k)).card := by
        have hfeq : (p.cycleFactorsFinset.filter (fun c => c.support.card = k)).card =
            (Multiset.filter (fun a : Perm (Fin m) => k = a.support.card) p.cycleFactorsFinset.val).card := by
          change (Multiset.filter (fun c : Perm (Fin m) => c.support.card = k) p.cycleFactorsFinset.val).card = _
          congr 1; apply Multiset.filter_congr; intro c _; exact eq_comm
        omega
      obtain ⟨c, hc_mem, hne_c⟩ := Finset.exists_mem_ne hcard_f (p.cycleOf u)
      simp only [Finset.mem_filter] at hc_mem
      obtain ⟨v, hv_supp⟩ := Finset.card_pos.mp (by omega : 0 < c.support.card)
      have hcv : p.cycleOf v = c :=
        ((eq_cycleOf_of_mem_cycleFactorsFinset_iff p c hc_mem.1 v).mpr hv_supp).symm
      have hpv : p v ≠ v := by
        have h1 : c v ≠ v := mem_support.mp hv_supp
        rwa [(mem_cycleFactorsFinset_iff.mp hc_mem.1).2 v hv_supp] at h1
      refine ⟨v, ?_, ?_⟩
      · intro hsc
        exact hne_c (by rw [← hcv, hsc.cycleOf_eq])
      · rw [oL_eq_card_cycleOf hpv, hcv, hc_mem.2]
    · have hge1 : 1 ≤ p.cycleType.count k := by
        rw [← hct_count k hk2, h]
        simp only [Multiset.count_cons]
        split_ifs <;> omega
      have hk_mem : k ∈ p.cycleType := Multiset.count_pos.mp (by omega)
      rw [hct_def, Multiset.mem_map] at hk_mem
      rcases hk_mem with ⟨c, hc_mem, hc_card⟩
      have hc_cf : c ∈ p.cycleFactorsFinset := hc_mem
      obtain ⟨v, hv_supp⟩ := Finset.card_pos.mp (by omega : 0 < c.support.card)
      have hcv : p.cycleOf v = c :=
        ((eq_cycleOf_of_mem_cycleFactorsFinset_iff p c hc_cf v).mpr hv_supp).symm
      have hpv : p v ≠ v := by
        have h1 : c v ≠ v := mem_support.mp hv_supp
        rwa [(mem_cycleFactorsFinset_iff.mp hc_cf).2 v hv_supp] at h1
      have hov : oL p v = k := by rw [oL_eq_card_cycleOf hpv, hcv, hc_card]
      exact ⟨v, fun hsc => hkeq (by rw [oL_of_sameCycle hsc, hov]), hov⟩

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

private lemma oL_mem_fullCycleType {d : ℕ} (p : Perm (Fin d)) (u : Fin d) :
    oL p u ∈ fullCycleType p := by
  classical
  rw [← Multiset.count_pos]
  have h1 := mul_count_fullCycleType p (oL p u)
  have hmem : u ∈ Finset.univ.filter (fun v : Fin d => oL p v = oL p u) := by simp
  have hpos : 0 < (Finset.univ.filter (fun v : Fin d => oL p v = oL p u)).card :=
    Finset.card_pos.mpr ⟨u, hmem⟩
  rw [← h1] at hpos
  exact Nat.pos_of_mul_pos_left hpos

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

private lemma lift_opW {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z = 1)
    (htr : Transitive x y z) (u : Fin m) :
    let t := swap u.succ (0 : Fin (m + 1))
    let ty := swap (y u).succ (0 : Fin (m + 1))
    let x' := ext0 x * ty
    let y' := ext0 y * t
    let z' := ext0 z
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} ∧
    fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} ∧
    fullCycleType z' = fullCycleType z + {1} ∧
    oL y' 0 = oL y u + 1 ∧ oL z' 0 = 1 ∧ y'.SameCycle u.succ 0 ∧
    (∀ e : Fin m, ¬ y.SameCycle u e → oL y' e.succ = oL y e ∧ ¬ y'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, y.SameCycle u e → oL y' e.succ = oL y e + 1 ∧ y'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, oL z' e.succ = oL z e ∧ (∀ f : Fin m, z'.SameCycle e.succ f.succ ↔ z.SameCycle e f)) := by
  intro t ty x' y' z'
  have hty_conj : ext0 y * t = ty * ext0 y := by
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
    calc x' * y' * z' = ext0 x * ty * (ext0 y * t) * ext0 z := rfl
      _ = ext0 x * ty * (ty * ext0 y) * ext0 z := by rw [hty_conj]
      _ = ext0 x * (ty * ty) * ext0 y * ext0 z := by group
      _ = ext0 x * ext0 y * ext0 z := by simp [ty]
      _ = ext0 (x * y * z) := by rw [← ext0_mul, ← ext0_mul]
      _ = 1 := by rw [hxyz, ext0_one]
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hmul]
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (m + 1))))
    have hy' : y' ∈ G := Subgroup.subset_closure (by simp)
    have hz' : z' ∈ G := Subgroup.subset_closure (by simp)
    have h0y : y' 0 = (y u).succ := by simp [y', t, ext0_succ]
    have hstep : ∀ a : Fin m,
        (∃ g ∈ G, g a.succ = (y a).succ) ∧ (∃ g ∈ G, g a.succ = (z a).succ) := by
      intro a
      refine ⟨?_, ⟨z', hz', rfl⟩⟩
      by_cases hau : a = u
      · subst hau
        exact ⟨y' * y', G.mul_mem hy' hy', by simp [y', t, ext0_zero, ext0_succ]⟩
      · have hne : a.succ ≠ u.succ := fun h => hau (Fin.succ_injective _ h)
        exact ⟨y', hy', by simp [y', t, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a), ext0_succ]⟩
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
      rcases htr_yz (y u) i with ⟨g0, hg0, hgi⟩
      rcases hlift g0 hg0 (y u) with ⟨g, hg, hgg⟩
      exact ⟨g * y', G.mul_mem hg hy', by simp [h0y, hgg, hgi]⟩
    intro i j
    have h0i : ∃ g ∈ G, g 0 = i := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 i
    have h0j : ∃ g ∈ G, g 0 = j := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 j
    rcases h0i with ⟨gi, hgi, hi⟩
    rcases h0j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
  have hnx : ¬ (ext0 x).SameCycle (y u).succ 0 := ext0_not_sameCycle_zero x (y u)
  have hny : ¬ (ext0 y).SameCycle u.succ 0 := ext0_not_sameCycle_zero y u
  have hfx : fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} := by
    have h := fullCycleType_mul_swap (ext0 x) hnx
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL x (y u), 1} : Multiset ℕ) = {oL x (y u)} + {1} := rfl
    rw [hpair] at h
    simpa [x', ty, add_assoc, add_comm, add_left_comm] using h
  have hfy : fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} := by
    have h := fullCycleType_mul_swap (ext0 y) hny
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL y u, 1} : Multiset ℕ) = {oL y u} + {1} := rfl
    rw [hpair] at h
    simpa [y', t, add_assoc, add_comm, add_left_comm] using h
  have hfz : fullCycleType z' = fullCycleType z + {1} := ext0_fullCycleType z
  have hy_sc0 : y'.SameCycle u.succ 0 :=
    (sameCycle_mul_swap (ext0 y) hny 0).mpr (Or.inr (SameCycle.refl _ 0))
  have hoL_y0 : oL y' 0 = oL y u + 1 := by
    rw [← oL_of_sameCycle hy_sc0, oL_mul_swap_left (ext0 y) hny, ext0_oL_succ, ext0_oL_zero]
  have hoL_z0 : oL z' 0 = 1 := ext0_oL_zero z
  refine ⟨hmul, htr', hfx, hfy, hfz, hoL_y0, hoL_z0, hy_sc0, ?_, ?_, ?_⟩
  · intro e hne
    have h1 : ¬ (ext0 y).SameCycle u.succ e.succ := fun h =>
      hne ((ext0_sameCycle_succ y u e).mp h)
    have h2 : ¬ (ext0 y).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
      ext0_not_sameCycle_zero y e h.symm
    refine ⟨by rw [oL_mul_swap_other (ext0 y) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
    rcases (sameCycle_mul_swap (ext0 y) hny e.succ).mp hsc with ha | hb
    · exact h1 ha
    · exact h2 hb
  · intro e hse
    have h1 : (ext0 y).SameCycle u.succ e.succ := (ext0_sameCycle_succ y u e).mpr hse
    have hsc : y'.SameCycle u.succ e.succ :=
      (sameCycle_mul_swap (ext0 y) hny e.succ).mpr (Or.inl h1)
    refine ⟨?_, hsc⟩
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left (ext0 y) hny, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hse]
  · intro e
    exact ⟨ext0_oL_succ z e, fun f => ext0_sameCycle_succ z e f⟩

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

/-- Transitivity of 2-vertex edge gluing `(x₁ ⊕ x₂, (y₁ ⊕ y₂) τ, τ (z₁ ⊕ z₂))`. -/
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

/-- 2-vertex edge gluing of two multi-trees with marked edges `(w₁, v₁)` and `(w₂, v₂)`. -/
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

/-- Case 1 of `universal_multiTree_edgeAt`: `w = 1` and `2 ≤ v`. -/
private lemma edgeAt_of_w_eq_one {d v : ℕ} {b_rem c_rem : Multiset ℕ}
    (hv2 : 2 ≤ v) (hf3 : 3 ≤ b_rem.card + c_rem.card + 1)
    (hbr_pos : ∀ x ∈ b_rem, 0 < x) (hcr_pos : ∀ y ∈ c_rem, 0 < y)
    (hbsum : 1 + b_rem.sum = d) (hcsum : v + c_rem.sum = d)
    (hle : b_rem.card + c_rem.card + 1 ≤ d) (h1 : 1 ∈ b_rem ∨ 1 ∈ c_rem) :
    HasMultiTreeEdgeAt d (1 ::ₘ b_rem) (v ::ₘ c_rem) 1 v := by
  have hbr_ne : b_rem ≠ 0 := by
    intro h0; subst h0; simp at hbsum; omega
  have hd_pos : 1 ≤ d := by omega
  have hgcd : (b_rem + ((v - 1) ::ₘ c_rem)).gcd = 1 := by
    apply multiset_gcd_eq_one_of_mem_one
    rcases h1 with h1b | h1c
    · exact Multiset.mem_add.mpr (Or.inl h1b)
    · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h1c))
  have hcard_sub : b_rem.card + ((v - 1) ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card := by
    simp only [Multiset.card_cons]; omega
  have hmt : HasMultiTree (d - 1) b_rem ((v - 1) ::ₘ c_rem) := by
    apply universal_multiTree (b_rem.card + ((v - 1) ::ₘ c_rem).card) rfl hbr_ne
      (by simp) hbr_pos
    · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hyc
      · omega
      · exact hcr_pos y hyc
    · omega
    · simp only [Multiset.sum_cons]; omega
    · rw [hgcd, one_mul, hcard_sub]; omega
  rcases hmt with ⟨x₀, y₀, z₀, g, hxyz₀, htr₀, hgoL, hfx₀, hfy₀, hfz₀, _, hzf₀⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfz₀ ▸ Multiset.mem_cons_self (v - 1) c_rem) with ⟨u₀, hu₀⟩
  rcases hzf₀ u₀ with ⟨u₁, hzu₁, hxu₁⟩
  have hoL_z : oL z₀ u₁ = v - 1 := by rw [← oL_of_sameCycle hzu₁, hu₀]
  have hoL_x : oL x₀ (y₀ u₁) = b_rem.card + c_rem.card := by
    rw [← oL_of_sameCycle hxu₁, hgoL, hcard_sub]
  have hlift := lift_opB hxyz₀ htr₀ u₁
  rcases hlift with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hy0, hz0, _, _, _, _⟩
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
            {b_rem.card + c_rem.card} :=
          multiset_cons_add_singleton _ _ _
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

/-- Case 3a of `universal_multiTree_edgeAt`: `2 ≤ w`, `2 ≤ v`, and every element of `b_rem` is `1`. -/
private lemma edgeAt_of_all_ones_left {d w v : ℕ} {b_rem c_rem : Multiset ℕ}
    (hw2 : 2 ≤ w) (hv2 : 2 ≤ v)
    (hbr_pos : ∀ x ∈ b_rem, 0 < x) (hcr_pos : ∀ y ∈ c_rem, 0 < y)
    (hbsum : w + b_rem.sum = d) (hcsum : v + c_rem.sum = d)
    (hle : b_rem.card + c_rem.card + 1 ≤ d) (h1 : 1 ∈ b_rem ∨ 1 ∈ c_rem)
    (hall1 : ∀ x ∈ b_rem, x = 1) :
    HasMultiTreeEdgeAt d (w ::ₘ b_rem) (v ::ₘ c_rem) w v := by
  have hgcd : ((w ::ₘ b_rem) + (v ::ₘ c_rem)).gcd = 1 := by
    apply multiset_gcd_eq_one_of_mem_one
    rcases h1 with h1b | h1c
    · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h1b))
    · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h1c))
  have hcard_eq : (w ::ₘ b_rem).card + (v ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card + 1 := by
    simp only [Multiset.card_cons]; omega
  have hmt : HasMultiTree d (w ::ₘ b_rem) (v ::ₘ c_rem) := by
    apply universal_multiTree ((w ::ₘ b_rem).card + (v ::ₘ c_rem).card) rfl
      (by simp) (by simp)
    · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hxb
      · omega
      · exact hbr_pos x hxb
    · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hyc
      · omega
      · exact hcr_pos y hyc
    · simp only [Multiset.sum_cons]; exact hbsum
    · simp only [Multiset.sum_cons]; exact hcsum
    · rw [hgcd, one_mul, hcard_eq]; exact hle
  rcases hmt with ⟨x, y, z, _, hxyz, htr, _, hfx, hfy, hfz, _, _⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfz ▸ Multiset.mem_cons_self v c_rem) with ⟨u₀, hu₀⟩
  have hex : ∃ u : Fin d, z.SameCycle u₀ u ∧ oL y u = w := by
    by_contra hnone
    push Not at hnone
    have hy_fix : ∀ u : Fin d, z.SameCycle u₀ u → y u = u := by
      intro u hsc
      have hmem : oL y u ∈ w ::ₘ b_rem := hfy ▸ oL_mem_fullCycleType y u
      rcases Multiset.mem_cons.mp hmem with heq | hbr
      · exact absurd heq (hnone u hsc)
      · exact (oL_eq_one_iff y u).mp (hall1 _ hbr)
    -- The z-orbit of u₀ is closed under y and z, hence equals Fin d by transitivity
    let K : Subgroup (Perm (Fin d)) := {
      carrier := { g | ∀ u, z.SameCycle u₀ u ↔ z.SameCycle u₀ (g u) }
      mul_mem' := fun ha hb u => (hb u).trans (ha _)
      one_mem' := fun _ => Iff.rfl
      inv_mem' := fun {a} ha u => by have := (ha (a⁻¹ u)).symm; simpa using this
    }
    have hleK : Subgroup.closure ({y, z} : Set (Perm (Fin d))) ≤ K := by
      rw [Subgroup.closure_le]
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with hg | hg
      · rw [hg]; intro u
        constructor
        · intro hsc; rw [hy_fix u hsc]; exact hsc
        · intro hsc
          have hyu_fix := hy_fix (y u) hsc
          have : y u = u := y.injective hyu_fix
          rwa [this] at hsc
      · rw [hg]; intro u
        constructor
        · intro hsc; exact hsc.trans ⟨1, by simp⟩
        · intro hsc; exact hsc.trans ⟨-1, by simp⟩
    rcases exists_mem_oL_of_mem_fullCycleType (hfy ▸ Multiset.mem_cons_self w b_rem) with ⟨ew, hew⟩
    rcases ((transitive_iff_yz hxyz).mp htr) u₀ ew with ⟨g, hg, hge⟩
    have hsc_ew : z.SameCycle u₀ ew := hge ▸ (hleK hg u₀).mp (SameCycle.refl z u₀)
    have h1_ew : oL y ew = 1 := (oL_eq_one_iff y ew).mpr (hy_fix ew hsc_ew)
    omega
  rcases hex with ⟨u, hsc, hyu⟩
  exact ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, by rw [← oL_of_sameCycle hsc, hu₀]⟩

/-- Case 3c of `universal_multiTree_edgeAt`: `w = 2`, `v = 2`, `1 ∈ b_rem`, `c_rem ≠ 0`, `f ≥ 4`. -/
private lemma edgeAt_of_two_two {d : ℕ} {b_rem c_rem : Multiset ℕ}
    (hf4 : 4 ≤ b_rem.card + c_rem.card + 1)
    (hcr_ne : c_rem ≠ 0) (h1b : 1 ∈ b_rem)
    (hbr_pos : ∀ x ∈ b_rem, 0 < x) (hcr_pos : ∀ y ∈ c_rem, 0 < y)
    (hbsum : 2 + b_rem.sum = d) (hcsum : 2 + c_rem.sum = d)
    (hle : b_rem.card + c_rem.card + 1 ≤ d) :
    HasMultiTreeEdgeAt d (2 ::ₘ b_rem) (2 ::ₘ c_rem) 2 2 := by
  let b_sub := b_rem.erase 1
  have hb_eq : 1 ::ₘ b_sub = b_rem := Multiset.cons_erase h1b
  have hb_card : b_sub.card + 1 = b_rem.card := by
    have := congrArg Multiset.card hb_eq; simp only [Multiset.card_cons] at this; omega
  have hb_sum : 1 + b_sub.sum = b_rem.sum := by
    have := congrArg Multiset.sum hb_eq; simp only [Multiset.sum_cons] at this; omega
  have hgcd : ((1 ::ₘ b_sub) + c_rem).gcd = 1 :=
    multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self 1 b_sub)))
  have hcard0 : (1 ::ₘ b_sub).card + c_rem.card - 1 = b_rem.card + c_rem.card - 1 := by
    simp only [Multiset.card_cons]; omega
  have hmt : HasMultiTree (d - 2) (1 ::ₘ b_sub) c_rem := by
    apply universal_multiTree ((1 ::ₘ b_sub).card + c_rem.card) rfl
      (by simp) hcr_ne
    · intro x hx; exact hbr_pos x (hb_eq ▸ hx)
    · exact hcr_pos
    · rw [hb_eq]; omega
    · omega
    · rw [hgcd, one_mul, hcard0]; omega
  rcases hmt with ⟨x₀, y₀, z₀, g, hxyz₀, htr₀, hgoL, hfx₀, hfy₀, hfz₀, hyf₀, _⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfy₀ ▸ Multiset.mem_cons_self 1 b_sub) with ⟨u₀, hu₀⟩
  rcases hyf₀ u₀ with ⟨u₁, hyu₁, hxu₁⟩
  have hoL_y1 : oL y₀ u₁ = 1 := by rw [← oL_of_sameCycle hyu₁, hu₀]
  have hy1_fix : y₀ u₁ = u₁ := (oL_eq_one_iff y₀ u₁).mp hoL_y1
  have hoL_x1 : oL x₀ (y₀ u₁) = b_rem.card + c_rem.card - 1 := by
    rw [← oL_of_sameCycle hxu₁, hgoL, hcard0]
  -- Step 1: lift_opW at u₁ increases y-cycle 1 -> 2, adds black leaf 1 at dart 0
  have hW := lift_opW hxyz₀ htr₀ u₁
  rcases hW with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hy1_0, hz1_0, _, _, _, _⟩
  let x₁ := ext0 x₀ * swap (y₀ u₁).succ 0
  let y₁ := ext0 y₀ * swap u₁.succ 0
  let z₁ := ext0 z₀
  have hfx₁_eq : fullCycleType x₁ =
      (b_rem.card + c_rem.card) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
    change fullCycleType x₁ + {oL x₀ (y₀ u₁)} = fullCycleType x₀ + {oL x₀ (y₀ u₁) + 1} at hfx₁
    rw [hoL_x1, hfx₀, hcard0] at hfx₁
    have hrep : d - 2 - (b_rem.card + c_rem.card - 1) = d - (b_rem.card + c_rem.card + 1) := by omega
    have hinc : b_rem.card + c_rem.card - 1 + 1 = b_rem.card + c_rem.card := by omega
    rw [hrep, hinc] at hfx₁
    have hcancel : fullCycleType x₁ + {b_rem.card + c_rem.card - 1} =
        ((b_rem.card + c_rem.card) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
        {b_rem.card + c_rem.card - 1} := by
      calc fullCycleType x₁ + {b_rem.card + c_rem.card - 1}
          = ((b_rem.card + c_rem.card - 1) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card} := hfx₁
        _ = ((b_rem.card + c_rem.card) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card - 1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hfy₁_eq : fullCycleType y₁ = 2 ::ₘ b_sub := by
    change fullCycleType y₁ + {oL y₀ u₁} = fullCycleType y₀ + {oL y₀ u₁ + 1} at hfy₁
    rw [hoL_y1, hfy₀] at hfy₁
    have hcancel : fullCycleType y₁ + {1} = (2 ::ₘ b_sub) + {1} := by
      calc fullCycleType y₁ + {1} = (1 ::ₘ b_sub) + {2} := hfy₁
        _ = (2 ::ₘ b_sub) + {1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hfz₁_eq : fullCycleType z₁ = 1 ::ₘ c_rem := by
    change fullCycleType z₁ = fullCycleType z₀ + {1} at hfz₁
    rw [hfz₁, hfz₀, multiset_add_singleton]
  have hy1_apply0 : y₁ 0 = u₁.succ := by
    simp only [y₁, Perm.mul_apply, swap_apply_right, ext0_succ, hy1_fix]
  have hoL_x1_y10 : oL x₁ (y₁ 0) = b_rem.card + c_rem.card := by
    rw [hy1_apply0]
    have hx1_eq : x₁ = ext0 x₀ * swap u₁.succ 0 := by simp only [x₁, hy1_fix]
    rw [hx1_eq, oL_mul_swap_left (ext0 x₀) (ext0_not_sameCycle_zero x₀ u₁),
      ext0_oL_succ, ext0_oL_zero]
    rw [hy1_fix] at hoL_x1
    omega
  -- Step 2: lift_opB at dart 0 increases z-cycle 1 -> 2, adds white leaf 1, preserves y-cycle 2 at 0.succ
  have hB := lift_opB hxyz₁ htr₁ 0
  rcases hB with ⟨hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, _, _, _, _, hz2_same, hy2_pres⟩
  let x₂ := ext0 x₁ * swap (y₁ 0).succ 0
  let y₂ := ext0 y₁
  let z₂ := swap (0 : Fin (d - 2 + 1)).succ 0 * ext0 z₁
  have hfx₂_eq : fullCycleType x₂ =
      (b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
    change fullCycleType x₂ + {oL x₁ (y₁ 0)} = fullCycleType x₁ + {oL x₁ (y₁ 0) + 1} at hfx₂
    rw [hoL_x1_y10, hfx₁_eq] at hfx₂
    have hcancel : fullCycleType x₂ + {b_rem.card + c_rem.card} =
        ((b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
        {b_rem.card + c_rem.card} := by
      calc fullCycleType x₂ + {b_rem.card + c_rem.card}
          = ((b_rem.card + c_rem.card) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card + 1} := hfx₂
        _ = ((b_rem.card + c_rem.card + 1) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hfy₂_eq : fullCycleType y₂ = 2 ::ₘ b_rem := by
    change fullCycleType y₂ = fullCycleType y₁ + {1} at hfy₂
    rw [hfy₂, hfy₁_eq, ← hb_eq, multiset_add_singleton, Multiset.cons_swap]
  have hfz₂_eq : fullCycleType z₂ = 2 ::ₘ c_rem := by
    change fullCycleType z₂ + {oL z₁ 0} = fullCycleType z₁ + {oL z₁ 0 + 1} at hfz₂
    rw [hz1_0, hfz₁_eq] at hfz₂
    have hcancel : fullCycleType z₂ + {1} = (2 ::ₘ c_rem) + {1} := by
      calc fullCycleType z₂ + {1} = (1 ::ₘ c_rem) + {2} := hfz₂
        _ = (2 ::ₘ c_rem) + {1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hoL_y2 : oL y₂ (0 : Fin (d - 2 + 1)).succ = 2 := by
    have := (hy2_pres 0).1
    rw [this, hy1_0, hoL_y1]
  have hoL_z2 : oL z₂ (0 : Fin (d - 2 + 1)).succ = 2 := by
    have := (hz2_same 0 (SameCycle.refl z₁ 0)).1
    rw [this, hz1_0]
  have hdim : d - 2 + 1 + 1 = d := by omega
  apply edgeAt_cast hdim
  refine ⟨x₂, y₂, z₂, (0 : Fin (d - 2 + 1)).succ, hxyz₂, htr₂, ?_, hfy₂_eq, hfz₂_eq, hoL_y2, hoL_z2⟩
  have hcard_eq : (2 ::ₘ b_rem).card + (2 ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card + 1 := by
    simp only [Multiset.card_cons]; omega
  rw [hcard_eq, show d - 2 + 1 + 1 - (b_rem.card + c_rem.card + 1) = d - (b_rem.card + c_rem.card + 1) by omega]
  exact hfx₂_eq

/-- Universal Multi-Tree Marked-Edge Theorem: every genus-0 multi-tree profile `(w :: b_rem, v :: c_rem)`
    with `f = |b_rem| + |c_rem| + 1 ≥ 3`, `w + v ≥ 3`, and a reserved leaf `1 ∈ b_rem ∨ 1 ∈ c_rem`
    admits a transitive realization containing a dart of white degree `w` and black degree `v`. -/
private lemma universal_multiTree_edgeAt :
    ∀ (d : ℕ) {w v : ℕ} {b_rem c_rem : Multiset ℕ},
    3 ≤ b_rem.card + c_rem.card + 1 →
    1 ≤ w → 1 ≤ v → 3 ≤ w + v →
    (∀ x ∈ b_rem, 0 < x) → (∀ y ∈ c_rem, 0 < y) →
    w + b_rem.sum = d → v + c_rem.sum = d →
    b_rem.card + c_rem.card + 1 ≤ d →
    (1 ∈ b_rem ∨ 1 ∈ c_rem) →
    HasMultiTreeEdgeAt d (w ::ₘ b_rem) (v ::ₘ c_rem) w v := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro w v b_rem c_rem hf3 hw1 hv1 hwv3 hbr_pos hcr_pos hbsum hcsum hle h1
    by_cases hw_one : w = 1
    · subst hw_one
      exact edgeAt_of_w_eq_one (by omega) hf3 hbr_pos hcr_pos hbsum hcsum hle h1
    by_cases hv_one : v = 1
    · subst hv_one
      exact edgeAt_symm (edgeAt_of_w_eq_one (by omega) (by omega) hcr_pos hbr_pos hcsum hbsum
        (by omega) h1.symm)
    have hw2 : 2 ≤ w := by omega
    have hv2 : 2 ≤ v := by omega
    by_cases hall_b : ∀ x ∈ b_rem, x = 1
    · exact edgeAt_of_all_ones_left hw2 hv2 hbr_pos hcr_pos hbsum hcsum hle h1 hall_b
    by_cases hall_c : ∀ y ∈ c_rem, y = 1
    · exact edgeAt_symm (edgeAt_of_all_ones_left hv2 hw2 hcr_pos hbr_pos hcsum hbsum
        (by omega) h1.symm hall_c)
    push Not at hall_b hall_c
    rcases hall_b with ⟨x_big, hx_big_mem, hx_big_ne1⟩
    rcases hall_c with ⟨y_big, hy_big_mem, hy_big_ne1⟩
    have hx_big2 : 2 ≤ x_big := by have := hbr_pos x_big hx_big_mem; omega
    have hy_big2 : 2 ≤ y_big := by have := hcr_pos y_big hy_big_mem; omega
    have hbr_ne : b_rem ≠ 0 := multiset_ne_zero_of_mem hx_big_mem
    have hcr_ne : c_rem ≠ 0 := multiset_ne_zero_of_mem hy_big_mem
    -- Since both b_rem and c_rem contain an element ≥ 2, and one contains 1, f ≥ 4
    have hf4 : 4 ≤ b_rem.card + c_rem.card + 1 := by
      rcases h1 with h1b | h1c
      · have hne : x_big ≠ 1 := by omega
        have hmem2 : x_big ∈ b_rem.erase 1 := (Multiset.mem_erase_of_ne hne).mpr hx_big_mem
        have hcb : 2 ≤ b_rem.card := by
          have hce := congrArg Multiset.card (Multiset.cons_erase h1b)
          simp only [Multiset.card_cons] at hce
          have hcp := Multiset.card_pos.mpr (multiset_ne_zero_of_mem hmem2)
          omega
        have hcc : 1 ≤ c_rem.card := Multiset.card_pos.mpr hcr_ne
        omega
      · have hne : y_big ≠ 1 := by omega
        have hmem2 : y_big ∈ c_rem.erase 1 := (Multiset.mem_erase_of_ne hne).mpr hy_big_mem
        have hcc : 2 ≤ c_rem.card := by
          have hce := congrArg Multiset.card (Multiset.cons_erase h1c)
          simp only [Multiset.card_cons] at hce
          have hcp := Multiset.card_pos.mpr (multiset_ne_zero_of_mem hmem2)
          omega
        have hcb : 1 ≤ b_rem.card := Multiset.card_pos.mpr hbr_ne
        omega
    by_cases hs_pos : b_rem.card + c_rem.card + 1 < d
    · -- Case 3b / 3c: s ≥ 1
      by_cases hwv5 : 5 ≤ w + v
      · -- Case 3b: peel a parallel digon on the marked edge via lift_opA
        have hprev : HasMultiTreeEdgeAt (d - 1) ((w - 1) ::ₘ b_rem) ((v - 1) ::ₘ c_rem) (w - 1) (v - 1) :=
          ih (d - 1) (by omega) hf3 (by omega) (by omega) (by omega) hbr_pos hcr_pos
            (by omega) (by omega) (by omega) h1
        rcases hprev with ⟨x₀, y₀, z₀, u₀, hxyz₀, htr₀, hfx₀, hfy₀, hfz₀, hyu₀, hzu₀⟩
        have hA := lift_opA hxyz₀ htr₀ u₀
        rcases hA with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, _, hy1_same, _, hz1_same⟩
        have hcard0 : ((w - 1) ::ₘ b_rem).card + ((v - 1) ::ₘ c_rem).card - 1 =
            b_rem.card + c_rem.card + 1 := by simp only [Multiset.card_cons]; omega
        have hcard1 : (w ::ₘ b_rem).card + (v ::ₘ c_rem).card - 1 =
            b_rem.card + c_rem.card + 1 := by simp only [Multiset.card_cons]; omega
        have hfx_eq : fullCycleType (swap u₀.succ 0 * ext0 x₀ * swap u₀.succ 0) =
            (b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
          rw [hfx₁, hfx₀, hcard0]
          have hrep : d - (b_rem.card + c_rem.card + 1) = (d - 1 - (b_rem.card + c_rem.card + 1)) + 1 := by omega
          rw [hrep, Multiset.replicate_add, Multiset.replicate_one, Multiset.cons_add]
        have hfy_eq : fullCycleType (swap u₀.succ 0 * ext0 y₀) = w ::ₘ b_rem := by
          rw [hyu₀, hfy₀, show w - 1 + 1 = w by omega] at hfy₁
          have hcancel : fullCycleType (swap u₀.succ 0 * ext0 y₀) + {w - 1} = (w ::ₘ b_rem) + {w - 1} := by
            calc fullCycleType (swap u₀.succ 0 * ext0 y₀) + {w - 1}
                = ((w - 1) ::ₘ b_rem) + {w} := hfy₁
              _ = (w ::ₘ b_rem) + {w - 1} := multiset_cons_add_singleton _ _ _
          exact add_right_cancel hcancel
        have hfz_eq : fullCycleType (ext0 z₀ * swap u₀.succ 0) = v ::ₘ c_rem := by
          rw [hzu₀, hfz₀, show v - 1 + 1 = v by omega] at hfz₁
          have hcancel : fullCycleType (ext0 z₀ * swap u₀.succ 0) + {v - 1} = (v ::ₘ c_rem) + {v - 1} := by
            calc fullCycleType (ext0 z₀ * swap u₀.succ 0) + {v - 1}
                = ((v - 1) ::ₘ c_rem) + {v} := hfz₁
              _ = (v ::ₘ c_rem) + {v - 1} := multiset_cons_add_singleton _ _ _
          exact add_right_cancel hcancel
        have hdim : d - 1 + 1 = d := by omega
        apply edgeAt_cast hdim
        refine ⟨swap u₀.succ 0 * ext0 x₀ * swap u₀.succ 0, swap u₀.succ 0 * ext0 y₀,
          ext0 z₀ * swap u₀.succ 0, u₀.succ, hxyz₁, htr₁, ?_, hfy_eq, hfz_eq, ?_, ?_⟩
        · rw [hcard1, show d - 1 + 1 - (b_rem.card + c_rem.card + 1) = d - (b_rem.card + c_rem.card + 1) by omega]
          exact hfx_eq
        · have := (hy1_same u₀ (SameCycle.refl y₀ u₀)).1; rw [this, hyu₀]; omega
        · have := (hz1_same u₀ (SameCycle.refl z₀ u₀)).1; rw [this, hzu₀]; omega
      · -- Case 3c: w = 2 and v = 2
        have hw_eq2 : w = 2 := by omega
        have hv_eq2 : v = 2 := by omega
        subst hw_eq2; subst hv_eq2
        rcases h1 with h1b | h1c
        · exact edgeAt_of_two_two hf4 hcr_ne h1b hbr_pos hcr_pos hbsum hcsum hle
        · exact edgeAt_symm (edgeAt_of_two_two (by omega) hbr_ne h1c hcr_pos hbr_pos
            hcsum hbsum (by omega))
    · -- Case 3d: pure tree (s = 0, d = f ≥ 4), peel a leaf off an unmarked vertex ≥ 2
      have hdf : d = b_rem.card + c_rem.card + 1 := by omega
      -- Helper for peeling 1 ∈ b_rem off y_big ∈ c_rem (≥ 2) via lift_opB
      have hpeel_left : ∀ {w' v' : ℕ} {br cr : Multiset ℕ},
          2 ≤ w' → 2 ≤ v' → 4 ≤ br.card + cr.card + 1 →
          d = br.card + cr.card + 1 →
          (∀ x ∈ br, 0 < x) → (∀ y ∈ cr, 0 < y) →
          w' + br.sum = d → v' + cr.sum = d →
          1 ∈ br → (∃ y ∈ cr, 2 ≤ y) →
          HasMultiTreeEdgeAt d (w' ::ₘ br) (v' ::ₘ cr) w' v' := by
        intro w' v' br cr hw'2 hv'2 hf'4 hdf' hbr' hcr' hbs' hcs' h1br ⟨yb, hyb_mem, hyb2⟩
        let br_sub := br.erase 1
        let cr_sub := (yb - 1) ::ₘ (cr.erase yb)
        have hbr_eq : 1 ::ₘ br_sub = br := Multiset.cons_erase h1br
        have hcr_eq : yb ::ₘ (cr.erase yb) = cr := Multiset.cons_erase hyb_mem
        have hbr_card : br_sub.card + 1 = br.card := by
          have := congrArg Multiset.card hbr_eq; simp only [Multiset.card_cons] at this; omega
        have hcr_card : cr_sub.card = cr.card := by
          have := congrArg Multiset.card hcr_eq
          simp only [cr_sub, Multiset.card_cons] at this ⊢; omega
        have hbr_sum : 1 + br_sub.sum = br.sum := by
          have := congrArg Multiset.sum hbr_eq; simp only [Multiset.sum_cons] at this; omega
        have hcr_sum : cr_sub.sum + 1 = cr.sum := by
          have := congrArg Multiset.sum hcr_eq
          simp only [cr_sub, Multiset.sum_cons] at this ⊢; omega
        -- Every pure tree with w' ≥ 2, v' ≥ 2 contains a leaf in br_sub ∨ cr_sub
        have h1_sub : 1 ∈ br_sub ∨ 1 ∈ cr_sub := by
          by_contra hno1
          push Not at hno1
          have hge2_sum : ∀ {s : Multiset ℕ}, (∀ x ∈ s, 2 ≤ x) → 2 * s.card ≤ s.sum := by
            intro s hs
            induction s using Multiset.induction_on with
            | empty => simp
            | cons a t iht =>
              simp only [Multiset.card_cons, Multiset.sum_cons]
              have ha := hs a (Multiset.mem_cons_self _ _)
              have ht := iht (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
              omega
          have hsb2 : 2 * br_sub.card ≤ br_sub.sum := hge2_sum (fun x hx => by
            have hxp := hbr' x (Multiset.mem_of_mem_erase hx)
            have hx1 : x ≠ 1 := fun h => hno1.1 (h ▸ hx)
            omega)
          have hsc2 : 2 * cr_sub.card ≤ cr_sub.sum := hge2_sum (fun y hy => by
            have hyp : 0 < y := by
              rcases Multiset.mem_cons.mp hy with rfl | hy2
              · omega
              · exact hcr' y (Multiset.mem_of_mem_erase hy2)
            have hy1 : y ≠ 1 := fun h => hno1.2 (h ▸ hy)
            omega)
          omega
        have hprev : HasMultiTreeEdgeAt (d - 1) (w' ::ₘ br_sub) (v' ::ₘ cr_sub) w' v' := by
          apply ih (d - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
          · intro x hx; exact hbr' x (Multiset.mem_of_mem_erase hx)
          · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hy2
            · omega
            · exact hcr' y (Multiset.mem_of_mem_erase hy2)
          · omega
          · omega
          · omega
          · exact h1_sub
        rcases hprev with ⟨x₀, y₀, z₀, u_edge, hxyz₀, htr₀, hfx₀, hfy₀, hfz₀, hyu, hzu⟩
        have hcard0 : (w' ::ₘ br_sub).card + (v' ::ₘ cr_sub).card - 1 = d - 1 := by
          simp only [Multiset.card_cons]; omega
        have hfx0_sing : fullCycleType x₀ = {d - 1} := by
          rw [hfx₀, hcard0, Nat.sub_self, Multiset.replicate_zero]; rfl
        have hfz0_form : fullCycleType z₀ = oL z₀ u_edge ::ₘ (yb - 1) ::ₘ (cr.erase yb) := by
          rw [hzu, hfz₀]
        rcases exists_other_elem_of_fullCycleType z₀ u_edge hfz0_form with ⟨u₀, hnot_sc, hu₀⟩
        have hoL_x0 : oL x₀ (y₀ u₀) = d - 1 := oL_eq_of_fullCycleType_singleton hfx0_sing (y₀ u₀)
        have hB := lift_opB hxyz₀ htr₀ u₀
        rcases hB with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, _, _, _, hz1_other, _, hy1_pres⟩
        have hfx_eq : fullCycleType (ext0 x₀ * swap (y₀ u₀).succ 0) = {d} := by
          rw [hoL_x0, hfx0_sing] at hfx₁
          have hinc : d - 1 + 1 = d := by omega
          have hcancel : fullCycleType (ext0 x₀ * swap (y₀ u₀).succ 0) + {d - 1} = {d} + {d - 1} := by
            calc fullCycleType (ext0 x₀ * swap (y₀ u₀).succ 0) + {d - 1}
                = {d - 1} + {d - 1 + 1} := hfx₁
              _ = {d} + {d - 1} := by rw [hinc, add_comm]
          exact add_right_cancel hcancel
        have hfy_eq : fullCycleType (ext0 y₀) = w' ::ₘ br := by
          rw [hfy₁, hfy₀, ← hbr_eq, multiset_add_singleton, Multiset.cons_swap]
        have hfz_eq : fullCycleType (swap u₀.succ 0 * ext0 z₀) = v' ::ₘ cr := by
          rw [hu₀, hfz₀, show yb - 1 + 1 = yb by omega] at hfz₁
          have hcancel : fullCycleType (swap u₀.succ 0 * ext0 z₀) + {yb - 1} =
              (v' ::ₘ cr) + {yb - 1} := by
            calc fullCycleType (swap u₀.succ 0 * ext0 z₀) + {yb - 1}
                = (v' ::ₘ (yb - 1) ::ₘ cr.erase yb) + {yb} := hfz₁
              _ = v' ::ₘ (((yb - 1) ::ₘ cr.erase yb) + {yb}) := by rw [Multiset.cons_add]
              _ = v' ::ₘ ((yb ::ₘ cr.erase yb) + {yb - 1}) := by rw [multiset_cons_add_singleton]
              _ = (v' ::ₘ cr) + {yb - 1} := by rw [hcr_eq, Multiset.cons_add]
          exact add_right_cancel hcancel
        have hdim : d - 1 + 1 = d := by omega
        apply edgeAt_cast hdim
        refine ⟨ext0 x₀ * swap (y₀ u₀).succ 0, ext0 y₀, swap u₀.succ 0 * ext0 z₀, u_edge.succ,
          hxyz₁, htr₁, ?_, hfy_eq, hfz_eq, ?_, ?_⟩
        · have hcard1 : (w' ::ₘ br).card + (v' ::ₘ cr).card - 1 = d := by
            simp only [Multiset.card_cons]; omega
          rw [hcard1, show d - 1 + 1 - d = 0 by omega, Multiset.replicate_zero]; exact hfx_eq
        · rw [(hy1_pres u_edge).1, hyu]
        · rw [(hz1_other u_edge (fun h => hnot_sc h.symm)).1, hzu]
      rcases h1 with h1b | h1c
      · exact hpeel_left hw2 hv2 hf4 hdf hbr_pos hcr_pos hbsum hcsum h1b ⟨y_big, hy_big_mem, hy_big2⟩
      · exact edgeAt_symm (hpeel_left hv2 hw2 (by omega) (by omega) hcr_pos hbr_pos
          hcsum hbsum h1c ⟨x_big, hx_big_mem, hx_big2⟩)

/-- Lift a multi-tree on `d - 1` darts to a marked `(1, v)` edge on `d` darts via `lift_opB`. -/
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

/-- Symmetric lift of a multi-tree on `d - 1` darts to a marked `(w, 1)` edge on `d` darts. -/
private lemma multiTree_to_edge_w1 {d w : ℕ} {b_rem c_rem : Multiset ℕ}
    (hw2 : 2 ≤ w) (hd1 : 1 ≤ d) (hle : b_rem.card + c_rem.card + 1 ≤ d)
    (hmt : HasMultiTree (d - 1) ((w - 1) ::ₘ b_rem) c_rem) :
    HasMultiTreeEdgeAt d (w ::ₘ b_rem) (1 ::ₘ c_rem) w 1 :=
  edgeAt_symm (multiTree_to_edge_1v hw2 hd1 (by omega) (multiTree_symm hmt))

-- Write your proof section here (keep 'end <namespace>' at the bottom).

private lemma fullCycleType_sum {d : ℕ} (p : Perm (Fin d)) : (fullCycleType p).sum = d := by
  simp only [fullCycleType, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
  have := cycleType_sum_le p; omega

/-- Conjugation preserves `oL` and `SameCycle` under `lift_opA`. -/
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

/-- Unified 2-edge gluing finisher for general `(B_res, C_res)`. -/
private lemma glue_2edge_gen_finish {d f1 f2 s w v k : ℕ}
    {B_res C_res Bp Cp B1 B2_rem C1 C2_rem : Multiset ℕ} {d1 w1 v1 w2 v2 : ℕ}
    (hf1 : 3 ≤ f1) (hf2 : 3 ≤ f2) (hd_eq : f1 + f2 + s = d)
    (hBp_bd : ∀ x ∈ Bp, 2 ≤ x ∧ x ≤ w) (hCp_bd : ∀ y ∈ Cp, 2 ≤ y ∧ y ≤ v)
    (hBC : Bp.card + Cp.card + B_res.card + C_res.card = f1 + f2 - 3)
    (hBp_sp : Bp = B1 + B2_rem) (hCp_sp : Cp = C1 + C2_rem)
    (hB1c : B1.card = k) (hC1c : C1.card = f1 - 2 - k) (hk_f : k ≤ f1 - 2)
    (hw1 : 1 ≤ w1) (hv1 : 1 ≤ v1) (hwv1 : 3 ≤ w1 + v1) (hww : w1 + w2 = w) (hvv : v1 + v2 = v)
    (hB1s : w1 + 1 + B1.sum = d1) (hC1s : v1 + C1.sum = d1) (hd1_lo : f1 ≤ d1) (hd1_hi : d1 + f2 ≤ d)
    (hT2 : HasMultiTreeEdgeAt (d - d1) (w2 ::ₘ (B_res + B2_rem)) (v2 ::ₘ (C_res + C2_rem)) w2 v2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = 1 ::ₘ w ::ₘ (B_res + Bp) ∧
      fullCycleType z = v ::ₘ (C_res + Cp) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hB1_pos : ∀ x ∈ B1, 0 < x := fun x hx => by
    have := (hBp_bd x (hBp_sp ▸ Multiset.mem_add.mpr (Or.inl hx))).1; omega
  have hC1_pos : ∀ y ∈ C1, 0 < y := fun y hy => by
    have := (hCp_bd y (hCp_sp ▸ Multiset.mem_add.mpr (Or.inl hy))).1; omega
  have hB2c : B2_rem.card + k = Bp.card := by
    have := congrArg Multiset.card hBp_sp; simp only [Multiset.card_add, hB1c] at this; omega
  have hC2c : C2_rem.card + (f1 - 2 - k) = Cp.card := by
    have := congrArg Multiset.card hCp_sp; simp only [Multiset.card_add, hC1c] at this; omega
  have hT1 : HasMultiTreeEdgeAt d1 (w1 ::ₘ 1 ::ₘ B1) (v1 ::ₘ C1) w1 v1 := by
    apply universal_multiTree_edgeAt d1 (by simp only [Multiset.card_cons, hB1c, hC1c]; omega)
      hw1 hv1 hwv1
    · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hxb; exact Nat.one_pos; exact hB1_pos x hxb
    · exact hC1_pos
    · simp only [Multiset.sum_cons]; omega
    · omega
    · simp only [Multiset.card_cons, hB1c, hC1c]; omega
    · exact Or.inl (Multiset.mem_cons_self 1 B1)
  rcases glue_2edge_multiTree hT1 hT2 with ⟨x_p, y_p, z_p, hfx, hfy, hfz, hxyz, htr⟩
  apply realizable_cast (show d1 + (d - d1) = d by omega)
  refine ⟨x_p, y_p, z_p, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx]
    have h1 : (1 ::ₘ B1).card + C1.card + 1 = f1 := by simp only [Multiset.card_cons, hB1c, hC1c]; omega
    have h2 : (B_res + B2_rem).card + (C_res + C2_rem).card + 1 = f2 := by
      simp only [Multiset.card_add]; omega
    rw [h1, h2]
    have hs_eq : (d1 - f1) + (d - d1 - f2) = s := by omega
    rw [← hs_eq, Multiset.replicate_add]; simp only [← Multiset.singleton_add]; abel
  · rw [hfy, hww, hBp_sp]; simp only [← Multiset.singleton_add]; abel
  · rw [hfz, hvv, hCp_sp]; simp only [← Multiset.singleton_add]; abel

/-- Unified strict-`<` overlap handler (`w + sB < (v - 1) + maxSum Lc kc`, `w2 = 1, v2 ≥ 2`):
    only requires `hgcd_T2` (the gcd-cardinality bound for `T2` with `w2 = 1, v2 ≥ 2`)! -/
private lemma realizable_of_overlap_gen_lt {d f1 f2 s w v k : ℕ}
    {B_res C_res Bp Cp B1 B2_rem : Multiset ℕ}
    (hf1 : 3 ≤ f1) (hf2 : 3 ≤ f2) (hd_eq : f1 + f2 + s = d)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v)
    (hBres_ge2 : ∀ x ∈ B_res, 2 ≤ x) (hCres_ge2 : ∀ y ∈ C_res, 2 ≤ y)
    (hBp_bd : ∀ x ∈ Bp, 2 ≤ x ∧ x ≤ w) (hCp_bd : ∀ y ∈ Cp, 2 ≤ y ∧ y ≤ v)
    (hB_sum : 1 + w + B_res.sum + Bp.sum = d) (hC_sum : v + C_res.sum + Cp.sum = d)
    (hBC : Bp.card + Cp.card + B_res.card + C_res.card = f1 + f2 - 3)
    (hBp_sp : Bp = B1 + B2_rem) (hB1c : B1.card = k) (hk_f : k ≤ f1 - 2) (hkc_le : f1 - 2 - k ≤ Cp.card)
    (hB2_ne : B_res + B2_rem ≠ 0)
    (hd1_le : (w + B1.sum) + f2 + 1 ≤ d)
    (hov_lo1 : 1 + minSum (Cp.sort (· ≤ ·)) (f1 - 2 - k) ≤ w + B1.sum)
    (hov_f1 : f1 ≤ w + B1.sum)
    (hlt1 : w + B1.sum < (v - 1) + maxSum (Cp.sort (· ≤ ·)) (f1 - 2 - k))
    (hgcd_T2 : ∀ (C2_rem : Multiset ℕ) (v2 : ℕ),
      C2_rem ≤ Cp → 2 ≤ v2 → v2 + C_res.sum + C2_rem.sum = d - (w + B1.sum) →
      C2_rem.card = Cp.card - (f1 - 2 - k) →
      ((B_res + B2_rem) + ((v2 - 1) ::ₘ (C_res + C2_rem))).gcd * (f2 - 1) ≤ d - (w + B1.sum) - 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = 1 ::ₘ w ::ₘ (B_res + Bp) ∧
      fullCycleType z = v ::ₘ (C_res + Cp) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set Lc := Cp.sort (· ≤ ·)
  set kc := f1 - 2 - k
  have hsort_c : Lc.Pairwise (· ≤ ·) := Multiset.pairwise_sort Cp (· ≤ ·)
  have hLc_coe : (Lc : Multiset ℕ) = Cp := Multiset.sort_eq Cp (· ≤ ·)
  have hLc_len : Lc.length = Cp.card := Multiset.length_sort (· ≤ ·)
  have hgap_c : maxGapOk (v - 2) Lc := by
    intro i hi
    have hi' : i < Lc.length := by omega
    have h1 := hCp_bd Lc[i] ((Multiset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi'))
    have h2 := hCp_bd Lc[i + 1] ((Multiset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi))
    omega
  set d1 := w + B1.sum
  have hstep_c : d1 + 1 - (v - 1) ≤ minSum Lc kc ∨ maxSum Lc kc ≤ d1 - 1 ∨
      v - 2 ≤ (d1 - 1) - (d1 + 1 - (v - 1)) + 1 := by
    by_cases h0 : d1 + 1 - (v - 1) = 0
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inr (by omega))
  rcases discrete_ivt_sorted hsort_c hgap_c (by omega : kc ≤ Lc.length) (by omega) (by omega)
    (by omega) hstep_c with ⟨C1, C2_rem, hCp_sp, hC1c, hSC_lo, hSC_hi⟩
  rw [hLc_coe] at hCp_sp
  set v1 := d1 - C1.sum
  set v2 := v - v1
  have hB2_card : B2_rem.card = Bp.card - k := by
    have := congrArg Multiset.card hBp_sp; simp only [Multiset.card_add, hB1c] at this; omega
  have hC2_card : C2_rem.card = Cp.card - kc := by
    have := congrArg Multiset.card hCp_sp; simp only [Multiset.card_add, hC1c] at this; omega
  have hB2_sum : B1.sum + B2_rem.sum = Bp.sum := by
    have := congrArg Multiset.sum hBp_sp; simp only [Multiset.sum_add] at this; omega
  have hC2_sum : C1.sum + C2_rem.sum = Cp.sum := by
    have := congrArg Multiset.sum hCp_sp; simp only [Multiset.sum_add] at this; omega
  have hf2_eq : (B_res + B2_rem).card + ((v2 - 1) ::ₘ (C_res + C2_rem)).card - 1 = f2 - 1 := by
    simp only [Multiset.card_cons, Multiset.card_add, hB2_card, hC2_card]
    have hkb : k ≤ Bp.card := by
      have := congrArg Multiset.card hBp_sp; simp only [Multiset.card_add, hB1c] at this; omega
    clear * - hBC hkb hk_f hkc_le hf1 hf2 kc; omega
  have hT2_mt : HasMultiTree (d - d1 - 1) (B_res + B2_rem) ((v2 - 1) ::ₘ (C_res + C2_rem)) := by
    apply universal_multiTree f2
    · clear * - hf2_eq hf2; omega
    · exact hB2_ne
    · exact Multiset.cons_ne_zero
    · intro x hx; rcases Multiset.mem_add.mp hx with hr | hb
      · have := hBres_ge2 x hr; omega
      · have := (hBp_bd x (hBp_sp ▸ Multiset.mem_add.mpr (Or.inr hb))).1; omega
    · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hy1
      · clear * - hSC_lo hSC_hi hv3 v1 v2; omega
      · rcases Multiset.mem_add.mp hy1 with hr | hc
        · have := hCres_ge2 y hr; omega
        · have := (hCp_bd y (hCp_sp ▸ Multiset.mem_add.mpr (Or.inr hc))).1; omega
    · simp only [Multiset.sum_add]; clear * - hB_sum hB2_sum hd1_le d1; omega
    · simp only [Multiset.sum_cons, Multiset.sum_add]; clear * - hC_sum hC2_sum hSC_lo hSC_hi hv3 hd1_le v1 v2 d1; omega
    · rw [hf2_eq]
      exact hgcd_T2 C2_rem v2 (hCp_sp ▸ Multiset.le_add_left _ _)
        (by clear * - hSC_lo hSC_hi hv3 v1 v2; omega)
        (by clear * - hC_sum hC2_sum hSC_lo hSC_hi hv3 hd1_le v1 v2 d1; omega) hC2_card
  have hT2 : HasMultiTreeEdgeAt (d - d1) (1 ::ₘ (B_res + B2_rem)) (v2 ::ₘ (C_res + C2_rem)) 1 v2 :=
    multiTree_to_edge_1v (by clear * - hSC_lo hSC_hi hv3 v1 v2; omega)
      (by clear * - hd1_le hf2; omega)
      (by clear * - hf2_eq hd1_le hf2; simp only [Multiset.card_cons] at hf2_eq; omega) hT2_mt
  exact glue_2edge_gen_finish (w1 := w - 1) (v1 := v1) (w2 := 1) (v2 := v2)
    hf1 hf2 hd_eq hBp_bd hCp_bd hBC hBp_sp hCp_sp hB1c hC1c hk_f
    (by clear * - hw3; omega) (by clear * - hSC_hi hw3 v1 d1; omega)
    (by clear * - hw3 hSC_hi v1 d1; omega) (by clear * - hw3; omega)
    (by clear * - hSC_lo hSC_hi hw3 hv3 v1 v2 d1; omega) (by clear * - hw3 d1; omega)
    (by clear * - hSC_hi hw3 v1 d1; omega) hov_f1 (by clear * - hd1_le; omega) hT2

/-- Unified strict-`>` overlap handler (`(v - 1) + sC < w + maxSum Lb k`, `v2 = 1, w2 ≥ 2`). -/
private lemma realizable_of_overlap_gen_gt {d f1 f2 s w v k : ℕ}
    {B_res C_res Bp Cp C1 C2_rem : Multiset ℕ}
    (hf1 : 3 ≤ f1) (hf2 : 3 ≤ f2) (hd_eq : f1 + f2 + s = d)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v)
    (hBres_ge2 : ∀ x ∈ B_res, 2 ≤ x) (hCres_ge2 : ∀ y ∈ C_res, 2 ≤ y)
    (hBp_bd : ∀ x ∈ Bp, 2 ≤ x ∧ x ≤ w) (hCp_bd : ∀ y ∈ Cp, 2 ≤ y ∧ y ≤ v)
    (hB_sum : 1 + w + B_res.sum + Bp.sum = d) (hC_sum : v + C_res.sum + Cp.sum = d)
    (hBC : Bp.card + Cp.card + B_res.card + C_res.card = f1 + f2 - 3)
    (hCp_sp : Cp = C1 + C2_rem) (hk_le : k ≤ Bp.card) (hk_f : k ≤ f1 - 2) (hC1c : C1.card = f1 - 2 - k)
    (hC2_ne : C_res + C2_rem ≠ 0)
    (hd1_le : ((v - 1) + C1.sum) + f2 + 1 ≤ d)
    (hov_lo2 : 2 + minSum (Bp.sort (· ≤ ·)) k ≤ (v - 1) + C1.sum)
    (hov_f1 : f1 ≤ (v - 1) + C1.sum)
    (hlt2 : (v - 1) + C1.sum < w + maxSum (Bp.sort (· ≤ ·)) k)
    (hgcd_T2 : ∀ (B2_rem : Multiset ℕ) (w2 : ℕ),
      B2_rem ≤ Bp → 2 ≤ w2 → w2 ≤ w - 1 → w2 + B_res.sum + B2_rem.sum = d - ((v - 1) + C1.sum) →
      B2_rem.card = Bp.card - k →
      (((w2 - 1) ::ₘ (B_res + B2_rem)) + (C_res + C2_rem)).gcd * (f2 - 1) ≤ d - ((v - 1) + C1.sum) - 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = 1 ::ₘ w ::ₘ (B_res + Bp) ∧
      fullCycleType z = v ::ₘ (C_res + Cp) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set Lb := Bp.sort (· ≤ ·)
  set kc := f1 - 2 - k
  have hsort_b : Lb.Pairwise (· ≤ ·) := Multiset.pairwise_sort Bp (· ≤ ·)
  have hLb_coe : (Lb : Multiset ℕ) = Bp := Multiset.sort_eq Bp (· ≤ ·)
  have hLb_len : Lb.length = Bp.card := Multiset.length_sort (· ≤ ·)
  have hgap_b : maxGapOk (w - 2) Lb := by
    intro i hi
    have hi' : i < Lb.length := by omega
    have h1 := hBp_bd Lb[i] ((Multiset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi'))
    have h2 := hBp_bd Lb[i + 1] ((Multiset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi))
    omega
  set d1 := (v - 1) + C1.sum
  have hstep_b : d1 + 1 - w ≤ minSum Lb k ∨ maxSum Lb k ≤ d1 - 2 ∨
      w - 2 ≤ (d1 - 2) - (d1 + 1 - w) + 1 := by
    by_cases h0 : d1 + 1 - w = 0
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inr (by omega))
  rcases discrete_ivt_sorted hsort_b hgap_b (by omega : k ≤ Lb.length) (by omega) (by omega)
    (by omega) hstep_b with ⟨B1, B2_rem, hBp_sp, hB1c, hSB_lo, hSB_hi⟩
  rw [hLb_coe] at hBp_sp
  set w1 := d1 - 1 - B1.sum
  set w2 := w - w1
  have hB2_card : B2_rem.card = Bp.card - k := by
    have := congrArg Multiset.card hBp_sp; simp only [Multiset.card_add, hB1c] at this; omega
  have hC2_card : C2_rem.card = Cp.card - kc := by
    have := congrArg Multiset.card hCp_sp; simp only [Multiset.card_add, hC1c] at this; omega
  have hB2_sum : B1.sum + B2_rem.sum = Bp.sum := by
    have := congrArg Multiset.sum hBp_sp; simp only [Multiset.sum_add] at this; omega
  have hC2_sum : C1.sum + C2_rem.sum = Cp.sum := by
    have := congrArg Multiset.sum hCp_sp; simp only [Multiset.sum_add] at this; omega
  have hf2_eq : ((w2 - 1) ::ₘ (B_res + B2_rem)).card + (C_res + C2_rem).card - 1 = f2 - 1 := by
    simp only [Multiset.card_cons, Multiset.card_add, hB2_card, hC2_card]
    have hkc_le : kc ≤ Cp.card := by
      have := congrArg Multiset.card hCp_sp; simp only [Multiset.card_add, hC1c] at this; omega
    clear * - hBC hk_le hk_f hkc_le hf1 hf2 kc; omega
  have hT2_mt : HasMultiTree (d - d1 - 1) ((w2 - 1) ::ₘ (B_res + B2_rem)) (C_res + C2_rem) := by
    apply universal_multiTree f2
    · clear * - hf2_eq hf2; omega
    · exact Multiset.cons_ne_zero
    · exact hC2_ne
    · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hx1
      · clear * - hSB_lo hSB_hi hw3 w1 w2; omega
      · rcases Multiset.mem_add.mp hx1 with hr | hb
        · have := hBres_ge2 x hr; omega
        · have := (hBp_bd x (hBp_sp ▸ Multiset.mem_add.mpr (Or.inr hb))).1; omega
    · intro y hy; rcases Multiset.mem_add.mp hy with hr | hc
      · have := hCres_ge2 y hr; omega
      · have := (hCp_bd y (hCp_sp ▸ Multiset.mem_add.mpr (Or.inr hc))).1; omega
    · simp only [Multiset.sum_cons, Multiset.sum_add]; clear * - hB_sum hB2_sum hSB_lo hSB_hi hw3 hv3 hd1_le w1 w2 d1; omega
    · simp only [Multiset.sum_add]; clear * - hC_sum hC2_sum hv3 hd1_le d1; omega
    · rw [hf2_eq]
      exact hgcd_T2 B2_rem w2 (hBp_sp ▸ Multiset.le_add_left _ _)
        (by clear * - hSB_lo hSB_hi hw3 w1 w2; omega)
        (by clear * - hSB_lo hSB_hi hw3 hv3 w1 w2 d1; omega)
        (by clear * - hB_sum hB2_sum hSB_lo hSB_hi hw3 hv3 hd1_le w1 w2 d1; omega) hB2_card
  have hT2 : HasMultiTreeEdgeAt (d - d1) (w2 ::ₘ (B_res + B2_rem)) (1 ::ₘ (C_res + C2_rem)) w2 1 :=
    multiTree_to_edge_w1 (by clear * - hSB_lo hSB_hi hw3 w1 w2; omega)
      (by clear * - hd1_le hf2; omega)
      (by clear * - hf2_eq hd1_le hf2; simp only [Multiset.card_cons] at hf2_eq; omega) hT2_mt
  exact glue_2edge_gen_finish (w1 := w1) (v1 := v - 1) (w2 := w2) (v2 := 1)
    hf1 hf2 hd_eq hBp_bd hCp_bd hBC hBp_sp hCp_sp hB1c hC1c hk_f
    (by clear * - hSB_hi hv3 w1 d1; omega) (by clear * - hv3; omega)
    (by clear * - hSB_hi hv3 w1 d1; omega) (by clear * - hSB_lo hSB_hi hw3 hv3 w1 w2 d1; omega)
    (by clear * - hv3; omega) (by clear * - hSB_hi hv3 w1 d1; omega)
    (by clear * - hv3 d1; omega) hov_f1 (by clear * - hd1_le; omega) hT2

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

private lemma multiTree_edge_tt_of_split {dL dR t : ℕ} {brL crL brR crR : Multiset ℕ}
    (ht1 : 1 ≤ t) (hdL : 1 ≤ dL)
    (hL : HasMultiTree dL brL (t ::ₘ crL))
    (hR : HasMultiTree dR (t ::ₘ brR) crR) :
    HasMultiTreeEdgeAt (dL + 1 + dR) ((t + 1) ::ₘ (brL + brR)) ((t + 1) ::ₘ (crL + crR)) (t + 1) (t + 1) := by
  have hfL_le : brL.card + (t ::ₘ crL).card ≤ dL + 1 := by
    rcases hL with ⟨x, _, _, _, _, _, _, hfx, _, _, _, _⟩
    have hsum := fullCycleType_sum x
    rw [hfx, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
    have hne : 1 ≤ brL.card + (t ::ₘ crL).card := by simp only [Multiset.card_cons]; omega
    omega
  have hE1 : HasMultiTreeEdgeAt (dL + 1) (1 ::ₘ brL) ((t + 1) ::ₘ crL) 1 (t + 1) :=
    multiTree_to_edge_1v (by omega) (by omega) (by simp only [Multiset.card_cons] at hfL_le ⊢; omega)
      (by simpa using hL)
  rcases hE1 with ⟨x₁, y₁, z₁, u₁, hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hyu₁, hzu₁⟩
  rcases hR with ⟨x₂, y₂, z₂, g₂, hxyz₂, htr₂, hgoL₂, hfx₂, hfy₂, hfz₂, hyf₂, _⟩
  have hf1_eq : (1 ::ₘ brL).card + ((t + 1) ::ₘ crL).card - 1 = brL.card + crL.card + 1 := by simp; omega
  have hf2_eq : (t ::ₘ brR).card + crR.card - 1 = brR.card + crR.card := by simp
  rw [hf1_eq] at hfx₁
  -- Prove oL x₁ (y₁ u₁) = brL.card + crL.card + 1 (since y₁ u₁ = u₁ and z₁ u₁ ≠ u₁ -> x₁ u₁ ≠ u₁)!
  have hxyu₁ : oL x₁ (y₁ u₁) = brL.card + crL.card + 1 := by
    have hy1_fix : y₁ u₁ = u₁ := (oL_eq_one_iff y₁ u₁).mp hyu₁
    have hz1_ne : z₁ u₁ ≠ u₁ := fun h => by
      have := (oL_eq_one_iff z₁ u₁).mpr h; omega
    have hx1_ne : x₁ (y₁ u₁) ≠ y₁ u₁ := by
      intro h
      rw [hy1_fix] at h
      have ha : (x₁ * y₁ * z₁) u₁ = u₁ := by rw [hxyz₁]; rfl
      simp only [Perm.mul_apply] at ha
      have h2 : y₁ (z₁ u₁) = u₁ := x₁.injective (ha.trans h.symm)
      exact hz1_ne (y₁.injective (h2.trans hy1_fix.symm))
    have hne1 : oL x₁ (y₁ u₁) ≠ 1 := fun h => hx1_ne ((oL_eq_one_iff x₁ (y₁ u₁)).mp h)
    have hmem : oL x₁ (y₁ u₁) ∈ fullCycleType x₁ := oL_mem_fullCycleType x₁ (y₁ u₁)
    rw [hfx₁, Multiset.mem_cons] at hmem
    rcases hmem with h | h
    · exact h
    · rw [Multiset.mem_replicate] at h; exact absurd h.2 hne1
  have ht_mem : t ∈ fullCycleType y₂ := by rw [hfy₂]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType ht_mem with ⟨w₂0, hw₂0⟩
  rcases hyf₂ w₂0 with ⟨u₂, hysc₂, hxsc₂⟩
  have hyu₂ : oL y₂ u₂ = t := by rw [← oL_of_sameCycle hysc₂, hw₂0]
  have hxyu₂ : oL x₂ (y₂ u₂) = brR.card + crR.card := by rw [← oL_of_sameCycle hxsc₂, hgoL₂, hf2_eq]
  let i₁ : Fin (dL + 1 + dR) := finSumFinEquiv (Sum.inl u₁)
  let i₂ : Fin (dL + 1 + dR) := finSumFinEquiv (Sum.inr u₂)
  let j₁ : Fin (dL + 1 + dR) := finSumFinEquiv (Sum.inl (y₁ u₁))
  let j₂ : Fin (dL + 1 + dR) := finSumFinEquiv (Sum.inr (y₂ u₂))
  let X := permSum x₁ x₂ * swap j₁ j₂
  let Y := permSum y₁ y₂ * swap i₁ i₂
  let Z := permSum z₁ z₂
  have hXYZ : X * Y * Z = 1 := permSum_glue_alg hxyz₁ hxyz₂ u₁ u₂
  have htr : Transitive X Y Z := permSum_glue_transitive hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂
  have hnot_x : ¬ (permSum x₁ x₂).SameCycle j₁ j₂ := permSum_not_sameCycle_lr x₁ x₂ (y₁ u₁) (y₂ u₂)
  have hnot_y : ¬ (permSum y₁ y₂).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y₁ y₂ u₁ u₂
  have hfx : fullCycleType X = (((t + 1) ::ₘ (brL + brR)).card + ((t + 1) ::ₘ (crL + crR)).card - 1) ::ₘ
      Multiset.replicate ((dL + 1 + dR) - (((t + 1) ::ₘ (brL + brR)).card + ((t + 1) ::ₘ (crL + crR)).card - 1)) 1 := by
    have h := fullCycleType_mul_swap (permSum x₁ x₂) hnot_x
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfx₁, hfx₂, hf2_eq, hxyu₁, hxyu₂] at h
    have hcard_tot : ((t + 1) ::ₘ (brL + brR)).card + ((t + 1) ::ₘ (crL + crR)).card - 1 =
        (brL.card + crL.card + 1) + (brR.card + crR.card) := by
      simp only [Multiset.card_cons, Multiset.card_add]; omega
    have hrep_tot : (dL + 1 - (brL.card + crL.card + 1)) + (dR - (brR.card + crR.card)) =
        (dL + 1 + dR) - ((brL.card + crL.card + 1) + (brR.card + crR.card)) := by
      have h1 : brL.card + crL.card + 1 ≤ dL + 1 := by
        have hs := fullCycleType_sum x₁; rw [hfx₁, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs; omega
      have h2 : brR.card + crR.card ≤ dR := by
        have hs := fullCycleType_sum x₂; rw [hfx₂, hf2_eq, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs; omega
      omega
    rw [hcard_tot]
    have h2 : fullCycleType X + ({brL.card + crL.card + 1} + {brR.card + crR.card}) =
        (((brL.card + crL.card + 1) + (brR.card + crR.card)) ::ₘ
          Multiset.replicate ((dL + 1 + dR) - ((brL.card + crL.card + 1) + (brR.card + crR.card))) 1) +
        ({brL.card + crL.card + 1} + {brR.card + crR.card}) := by
      calc fullCycleType X + ({brL.card + crL.card + 1} + {brR.card + crR.card})
          = fullCycleType X + {brL.card + crL.card + 1, brR.card + crR.card} := rfl
        _ = ((brL.card + crL.card + 1) ::ₘ Multiset.replicate (dL + 1 - (brL.card + crL.card + 1)) 1) +
            ((brR.card + crR.card) ::ₘ Multiset.replicate (dR - (brR.card + crR.card)) 1) +
            {(brL.card + crL.card + 1) + (brR.card + crR.card)} := h
        _ = (((brL.card + crL.card + 1) + (brR.card + crR.card)) ::ₘ
              Multiset.replicate ((dL + 1 + dR) - ((brL.card + crL.card + 1) + (brR.card + crR.card))) 1) +
            ({brL.card + crL.card + 1} + {brR.card + crR.card}) := by
            rw [← hrep_tot, Multiset.replicate_add]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfy : fullCycleType Y = (t + 1) ::ₘ (brL + brR) := by
    have h := fullCycleType_mul_swap (permSum y₁ y₂) hnot_y
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfy₁, hfy₂, hyu₁, hyu₂] at h
    have h2 : fullCycleType Y + ({1} + {t}) = ((t + 1) ::ₘ (brL + brR)) + ({1} + {t}) := by
      calc fullCycleType Y + ({1} + {t}) = fullCycleType Y + {1, t} := rfl
        _ = (1 ::ₘ brL) + (t ::ₘ brR) + {1 + t} := h
        _ = ((t + 1) ::ₘ (brL + brR)) + ({1} + {t}) := by
            rw [show 1 + t = t + 1 by omega]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfz : fullCycleType Z = (t + 1) ::ₘ (crL + crR) := by
    rw [show Z = permSum z₁ z₂ from rfl, permSum_fullCycleType, hfz₁, hfz₂]
    simp only [← Multiset.singleton_add]; abel
  have hYu : oL Y i₁ = t + 1 := by
    rw [show Y = permSum y₁ y₂ * swap i₁ i₂ from rfl, oL_mul_swap_left (permSum y₁ y₂) hnot_y,
      permSum_oL_inl, permSum_oL_inr, hyu₁, hyu₂]; omega
  have hZu : oL Z i₁ = t + 1 := by
    rw [show Z = permSum z₁ z₂ from rfl, permSum_oL_inl, hzu₁]
  exact ⟨X, Y, Z, i₁, hXYZ, htr, hfx, hfy, hfz, hYu, hZu⟩

/-- Single `t`-cycle multi-tree `HasMultiTree t {t} {t}` (for any `1 ≤ t`). -/
private lemma hasMultiTree_single_cycle (t : ℕ) (ht : 1 ≤ t) : HasMultiTree t {t} {t} := by
  apply universal_multiTree 2
  · simp
  · exact Multiset.singleton_ne_zero _
  · exact Multiset.singleton_ne_zero _
  · intro x hx; rw [Multiset.mem_singleton.mp hx]; omega
  · intro y hy; rw [Multiset.mem_singleton.mp hy]; omega
  · simp
  · simp
  · simp only [Multiset.card_singleton]; have : ({t} + {t} : Multiset ℕ).gcd ≤ t :=
      dvd_le_of_pos ht (Multiset.gcd_dvd (by simp))
    omega

private lemma multiTree_edge_tt_star_right {d t : ℕ} {br cr : Multiset ℕ}
    (ht1 : 1 ≤ t) (hd1 : 1 ≤ d) (ht_mem : t ∈ cr)
    (hmt : HasMultiTree d br cr) :
    HasMultiTreeEdgeAt (d + t + 1) ((t + 1) ::ₘ br) ((t + 1) ::ₘ cr) (t + 1) (t + 1) := by
  have hce : t ::ₘ cr.erase t = cr := Multiset.cons_erase ht_mem
  rw [← hce] at hmt
  have h := multiTree_edge_tt_of_split ht1 hd1 hmt (hasMultiTree_single_cycle t ht1)
  have hcast : d + 1 + t = d + t + 1 := by omega
  have h1 := edgeAt_cast hcast h
  rw [add_zero] at h1
  have hcr : cr.erase t + {t} = cr := by rw [add_comm, Multiset.singleton_add, hce]
  rwa [hcr] at h1

/-- Symmetric star `(t + 1, t + 1)` marked-edge multi-tree for `t ∈ br`. -/
private lemma multiTree_edge_tt_star_left {d t : ℕ} {br cr : Multiset ℕ}
    (ht1 : 1 ≤ t) (hd1 : 1 ≤ d) (ht_mem : t ∈ br)
    (hmt : HasMultiTree d br cr) :
    HasMultiTreeEdgeAt (d + t + 1) ((t + 1) ::ₘ br) ((t + 1) ::ₘ cr) (t + 1) (t + 1) :=
  edgeAt_symm (multiTree_edge_tt_star_right ht1 hd1 ht_mem (multiTree_symm hmt))

-- ============================================================================
-- H2 Section 1: Core Tools (star_peel_v/w, glue_y, gcd_two_odds, overlap, J11, C_2k)
-- ============================================================================

/-- 1-vertex `y`-gluing derived cleanly from `glue_multiTree_at_z_track` via `(x, y, z) ↦ (x⁻¹, z⁻¹, y⁻¹)`. -/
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

/-- Two-odds gcd miracle: if a multiset `S = u ::ₘ a ::ₘ R` has two odd elements `u ≥ 3, a ≥ 1`
    and all elements of `R` are even `≥ 2` with `S.sum = 2 * D`, then `S.gcd * (R.card + 1) ≤ D`. -/
private lemma gcd_bound_of_two_odds {u a D : ℕ} {R : Multiset ℕ}
    (hu_odd : Odd u) (hu3 : 3 ≤ u) (ha_odd : Odd a) (ha1 : 1 ≤ a)
    (hR : ∀ x ∈ R, Even x ∧ 2 ≤ x)
    (hsum : (u ::ₘ a ::ₘ R).sum = 2 * D) :
    (u ::ₘ a ::ₘ R).gcd * (R.card + 1) ≤ D := by
  have _ := ha_odd
  set S := u ::ₘ a ::ₘ R
  set g := S.gcd
  have hg_dvd_u : g ∣ u := Multiset.gcd_dvd (Multiset.mem_cons_self _ _)
  have hg_dvd_a : g ∣ a := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
  have hg_odd : Odd g := Odd.of_dvd_nat hu_odd hg_dvd_u
  have hg_pos : 0 < g := by rcases hg_odd with ⟨k, hk⟩; omega
  by_cases hg1 : g = 1
  · rw [hg1, one_mul]
    have hR2 : R.card * 2 ≤ R.sum := multiset_sum_ge_mul_card (s := R) (m := 2) (fun x hx => (hR x hx).2)
    simp only [S, Multiset.sum_cons] at hsum; omega
  · have hg3 : 3 ≤ g := by rcases hg_odd with ⟨k, hk⟩; omega
    have hu_ge : g ≤ u := dvd_le_of_pos (by omega) hg_dvd_u
    have ha_ge : g ≤ a := dvd_le_of_pos (by omega) hg_dvd_a
    have hcop : Nat.Coprime 2 g := by
      rw [Nat.coprime_two_left]; exact hg_odd
    have hR_2g : ∀ x ∈ R, 2 * g ≤ x := fun x hx => by
      have h2x : 2 ∣ x := even_iff_two_dvd.mp (hR x hx).1
      have hgx : g ∣ x := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx))
      have h2gx : 2 * g ∣ x := hcop.mul_dvd_of_dvd_of_dvd h2x hgx
      exact dvd_le_of_pos (by have := (hR x hx).2; omega) h2gx
    have hR_sum : R.card * (2 * g) ≤ R.sum := multiset_sum_ge_mul_card (s := R) (m := 2 * g) hR_2g
    simp only [S, Multiset.sum_cons] at hsum
    have hmul : g * (R.card + 1) * 2 = g + g + R.card * (2 * g) := by ring
    omega

private lemma list_sum_ge_two_mul {L : List ℕ} (hL : ∀ x ∈ L, 2 ≤ x) :
    2 * L.length ≤ L.sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.sum_cons]
    have ha := hL a (by simp)
    have ht := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
    omega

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

/-- Unified overlap dispatcher for `H2` even-anchor single-odd-reservation 2-edge gluing:
    parity eliminates exact ties (`even ≠ odd`), and `gcd_bound_of_two_odds` discharges `T2` gcd
    unconditionally for both `B_res = {u}, C_res = 0` and `B_res = 0, C_res = {u}`. -/
private lemma even_anchor_overlap_realizable {d f1 f2 s w v u k : ℕ}
    {B_res C_res Bp Cp : Multiset ℕ}
    (hf1 : 3 ≤ f1) (hf2 : 3 ≤ f2) (hd_eq : f1 + f2 + s = d)
    (hw_ev : Even w) (hw4 : 4 ≤ w) (hv_ev : Even v) (hv4 : 4 ≤ v)
    (hu_odd : Odd u) (hu3 : 3 ≤ u)
    (hres_eq : (B_res = {u} ∧ C_res = 0) ∨ (B_res = 0 ∧ C_res = {u}))
    (hBp_ev : ∀ x ∈ Bp, Even x ∧ 2 ≤ x ∧ x ≤ w)
    (hCp_ev : ∀ y ∈ Cp, Even y ∧ 2 ≤ y ∧ y ≤ v)
    (hB_sum : 1 + w + B_res.sum + Bp.sum = d) (hC_sum : v + C_res.sum + Cp.sum = d)
    (hBC : Bp.card + Cp.card + B_res.card + C_res.card = f1 + f2 - 3)
    (hk_le_B : k ≤ Bp.card) (hk_f : k ≤ f1 - 2) (hkc_le_C : f1 - 2 - k ≤ Cp.card)
    (hov : max (max (2 + minSum (Bp.sort (· ≤ ·)) k) (1 + minSum (Cp.sort (· ≤ ·)) (f1 - 2 - k))) f1 ≤
      min (min (w + maxSum (Bp.sort (· ≤ ·)) k) ((v - 1) + maxSum (Cp.sort (· ≤ ·)) (f1 - 2 - k))) (d - f2)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = 1 ::ₘ w ::ₘ (B_res + Bp) ∧
      fullCycleType z = v ::ₘ (C_res + Cp) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hBres_ge2 : ∀ x ∈ B_res, 2 ≤ x := by
    intro x hx; rcases hres_eq with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · rw [Multiset.mem_singleton.mp hx]; omega
    · simp at hx
  have hCres_ge2 : ∀ y ∈ C_res, 2 ≤ y := by
    intro y hy; rcases hres_eq with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · simp at hy
    · rw [Multiset.mem_singleton.mp hy]; omega
  have hBp_bd : ∀ x ∈ Bp, 2 ≤ x ∧ x ≤ w := fun x hx => (hBp_ev x hx).2
  have hCp_bd : ∀ y ∈ Cp, 2 ≤ y ∧ y ≤ v := fun y hy => (hCp_ev y hy).2
  set Lb := Bp.sort (· ≤ ·); set Lc := Cp.sort (· ≤ ·)
  set kc := f1 - 2 - k
  have hkc_def : kc = f1 - 2 - k := rfl
  have hov' : max (max (2 + minSum Lb k) (1 + minSum Lc kc)) f1 ≤
      min (min (w + maxSum Lb k) ((v - 1) + maxSum Lc kc)) (d - f2) := hov
  have hsort_b : Lb.Pairwise (· ≤ ·) := Multiset.pairwise_sort Bp (· ≤ ·)
  have hsort_c : Lc.Pairwise (· ≤ ·) := Multiset.pairwise_sort Cp (· ≤ ·)
  have hLb_coe : (Lb : Multiset ℕ) = Bp := Multiset.sort_eq Bp (· ≤ ·)
  have hLc_coe : (Lc : Multiset ℕ) = Cp := Multiset.sort_eq Cp (· ≤ ·)
  have hLb_len : Lb.length = Bp.card := Multiset.length_sort (· ≤ ·)
  have hLc_len : Lc.length = Cp.card := Multiset.length_sort (· ≤ ·)
  have hres_card : B_res.card + C_res.card = 1 := by
    rcases hres_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hmult_even_sum : ∀ M : Multiset ℕ, (∀ x ∈ M, Even x) → Even M.sum := by
    intro M hM; induction M using Multiset.induction_on with
    | empty => exact ⟨0, rfl⟩
    | cons a t ih =>
      rw [Multiset.sum_cons]
      exact (hM a (Multiset.mem_cons_self _ _)).add (ih (fun x hx => hM x (Multiset.mem_cons_of_mem hx)))
  -- Parity forces strict inequality between `w + maxSum Lb k` (even) and `(v - 1) + maxSum Lc kc` (odd)
  have hmaxB_ev : Even (maxSum Lb k) := by
    rcases multiset_split_maxSum Bp k hk_le_B with ⟨B1, _, hsp, _, hB1s, _, _⟩
    rw [← hB1s]
    exact hmult_even_sum B1 (fun x hx => (hBp_ev x (hsp ▸ Multiset.mem_add.mpr (Or.inl hx))).1)
  have hmaxC_ev : Even (maxSum Lc kc) := by
    rcases multiset_split_maxSum Cp kc hkc_le_C with ⟨C1, _, hsp, _, hC1s, _, _⟩
    rw [← hC1s]
    exact hmult_even_sum C1 (fun y hy => (hCp_ev y (hsp ▸ Multiset.mem_add.mpr (Or.inl hy))).1)
  have hne_par : w + maxSum Lb k ≠ (v - 1) + maxSum Lc kc := by
    rcases hw_ev with ⟨rw_, hrw⟩; rcases hv_ev with ⟨rv_, hrv⟩
    rcases hmaxB_ev with ⟨rb, hrb⟩; rcases hmaxC_ev with ⟨rc, hrc⟩; omega
  have hres_sum : 2 * (B_res.card + C_res.card) + 1 ≤ B_res.sum + C_res.sum := by
    rcases hres_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (simp; omega)
  have hmin_le : min (w + maxSum Lb k) ((v - 1) + maxSum Lc kc) + f2 + 1 ≤ d := by
    have hcomp_b := minSum_add_maxSum_compl Lb (k := Lb.length - k) (by omega)
    rw [show Lb.length - (Lb.length - k) = k by omega] at hcomp_b
    have hcomp_c := minSum_add_maxSum_compl Lc (k := Lc.length - kc) (by omega)
    rw [show Lc.length - (Lc.length - kc) = kc by omega] at hcomp_c
    have h2b := minSum_ge_two_mul (L := Lb) (k := Lb.length - k)
      (fun x hx => (hBp_bd x ((Multiset.mem_sort (· ≤ ·)).mp hx)).1) (by omega)
    have h2c := minSum_ge_two_mul (L := Lc) (k := Lc.length - kc)
      (fun y hy => (hCp_bd y ((Multiset.mem_sort (· ≤ ·)).mp hy)).1) (by omega)
    have hLb_s : Lb.sum = Bp.sum := by rw [← Multiset.sum_coe, hLb_coe]
    have hLc_s : Lc.sum = Cp.sum := by rw [← Multiset.sum_coe, hLc_coe]
    clear * - hcomp_b hcomp_c h2b h2c hLb_s hLc_s hLb_len hLc_len hB_sum hC_sum hBC hres_card hres_sum hk_le_B hkc_le_C hk_f hkc_def hf1 hf2 hv4
    omega
  rcases lt_or_gt_of_ne hne_par with hlt | hgt
  · -- Branch `<`: `w + maxSum Lb k < (v - 1) + maxSum Lc kc`
    rcases multiset_split_maxSum Bp k hk_le_B with ⟨B1, B2, hBp_sp, hB1c, hB1s, _, _⟩
    have hB1s' : B1.sum = maxSum Lb k := hB1s
    have hB2_card : B2.card = Bp.card - k := by
      have := congrArg Multiset.card hBp_sp; simp only [Multiset.card_add, hB1c] at this; omega
    have hB2_sum : B1.sum + B2.sum = Bp.sum := by
      have := congrArg Multiset.sum hBp_sp; simp only [Multiset.sum_add] at this; omega
    have hd1_le : (w + B1.sum) + f2 + 1 ≤ d := by
      rw [hB1s']; clear * - hmin_le hlt; omega
    have hB2_ne : B_res + B2 ≠ 0 := by
      intro h0
      have hs0 := congrArg Multiset.sum h0; simp only [Multiset.sum_add, Multiset.sum_zero] at hs0
      clear * - hB_sum hB2_sum hs0 hd1_le hf2; omega
    exact realizable_of_overlap_gen_lt hf1 hf2 hd_eq (by omega) (by omega)
      hBres_ge2 hCres_ge2 hBp_bd hCp_bd hB_sum hC_sum hBC hBp_sp hB1c hk_f hkc_le_C hB2_ne hd1_le
      (by change 1 + minSum Lc kc ≤ w + B1.sum; rw [hB1s']; clear * - hov' hlt; omega)
      (by rw [hB1s']; clear * - hov' hlt; omega)
      (by change w + B1.sum < (v - 1) + maxSum Lc kc; rw [hB1s']; exact hlt)
      (fun C2_rem v2 hC2le hv2 hv2sum hC2c => by
        have hC2_ev : ∀ y ∈ C2_rem, Even y ∧ 2 ≤ y := fun y hy =>
          ⟨(hCp_ev y (Multiset.mem_of_le hC2le hy)).1, (hCp_ev y (Multiset.mem_of_le hC2le hy)).2.1⟩
        have hB2_ev : ∀ x ∈ B2, Even x ∧ 2 ≤ x := fun x hx =>
          ⟨(hBp_ev x (hBp_sp ▸ Multiset.mem_add.mpr (Or.inr hx))).1, (hBp_ev x (hBp_sp ▸ Multiset.mem_add.mpr (Or.inr hx))).2.1⟩
        have hB2s_ev := hmult_even_sum B2 (fun x hx => (hB2_ev x hx).1)
        have hC2s_ev := hmult_even_sum C2_rem (fun y hy => (hC2_ev y hy).1)
        have hv2_ev : Even v2 := by
          rcases hres_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp only [Multiset.sum_singleton, Multiset.sum_zero] at hB_sum hv2sum
            rcases hu_odd with ⟨ru, hru⟩; rcases hB2s_ev with ⟨rb, hrb⟩; rcases hC2s_ev with ⟨rc, hrc⟩
            refine ⟨ru + rb + 1 - rc, ?_⟩; clear * - hB_sum hB2_sum hv2sum hru hrb hrc hd1_le; omega
          · simp only [Multiset.sum_singleton, Multiset.sum_zero] at hB_sum hv2sum
            rcases hu_odd with ⟨ru, hru⟩; rcases hB2s_ev with ⟨rb, hrb⟩; rcases hC2s_ev with ⟨rc, hrc⟩
            refine ⟨rb - ru - rc, ?_⟩; clear * - hB_sum hB2_sum hv2sum hru hrb hrc hd1_le; omega
        have hv2m1_odd : Odd (v2 - 1) := by rcases hv2_ev with ⟨rv, hrv⟩; exact ⟨rv - 1, by omega⟩
        have hS_eq : (B_res + B2) + ((v2 - 1) ::ₘ (C_res + C2_rem)) = u ::ₘ (v2 - 1) ::ₘ (B2 + C2_rem) := by
          rcases hres_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (simp only [zero_add, ← Multiset.singleton_add]; abel)
        rw [hS_eq]
        have hcard_R : (B2 + C2_rem).card + 1 = f2 - 1 := by
          rw [Multiset.card_add, hB2_card, hC2c]; clear * - hBC hres_card hk_le_B hk_f hkc_le_C hkc_def hf1 hf2; omega
        rw [← hcard_R]
        apply gcd_bound_of_two_odds hu_odd hu3 hv2m1_odd (by omega)
        · intro x hx; rcases Multiset.mem_add.mp hx with hb | hc; exact hB2_ev x hb; exact hC2_ev x hc
        · have hsum_B2 : (B_res + B2).sum = d - (w + B1.sum) - 1 := by
            rw [Multiset.sum_add]; clear * - hB_sum hB2_sum hd1_le; omega
          have hsum_eq : (u ::ₘ (v2 - 1) ::ₘ (B2 + C2_rem)).sum =
              ((B_res + B2) + ((v2 - 1) ::ₘ (C_res + C2_rem))).sum := by rw [← hS_eq]
          rw [hsum_eq, Multiset.sum_add, hsum_B2, Multiset.sum_cons, Multiset.sum_add]
          clear * - hv2 hv2sum hd1_le; omega)
  · -- Branch `>`: `(v - 1) + maxSum Lc kc < w + maxSum Lb k`
    rcases multiset_split_maxSum Cp kc hkc_le_C with ⟨C1, C2, hCp_sp, hC1c, hC1s, _, _⟩
    have hC1s' : C1.sum = maxSum Lc kc := hC1s
    have hC2_card : C2.card = Cp.card - kc := by
      have := congrArg Multiset.card hCp_sp; simp only [Multiset.card_add, hC1c] at this; omega
    have hC2_sum : C1.sum + C2.sum = Cp.sum := by
      have := congrArg Multiset.sum hCp_sp; simp only [Multiset.sum_add] at this; omega
    have hd1_le : ((v - 1) + C1.sum) + f2 + 1 ≤ d := by
      rw [hC1s']; clear * - hmin_le hgt; omega
    have hC2_ne : C_res + C2 ≠ 0 := by
      intro h0
      have hs0 := congrArg Multiset.sum h0; simp only [Multiset.sum_add, Multiset.sum_zero] at hs0
      clear * - hC_sum hC2_sum hs0 hd1_le hf2; omega
    exact realizable_of_overlap_gen_gt hf1 hf2 hd_eq (by omega) (by omega)
      hBres_ge2 hCres_ge2 hBp_bd hCp_bd hB_sum hC_sum hBC hCp_sp hk_le_B hk_f hC1c hC2_ne hd1_le
      (by change 2 + minSum Lb k ≤ (v - 1) + C1.sum; rw [hC1s']; clear * - hov' hgt; omega)
      (by rw [hC1s']; clear * - hov' hgt; omega)
      (by change (v - 1) + C1.sum < w + maxSum Lb k; rw [hC1s']; exact hgt)
      (fun B2_rem w2 hB2le hw2 _hw2_le hw2sum hB2c => by
        have hB2_ev : ∀ x ∈ B2_rem, Even x ∧ 2 ≤ x := fun x hx =>
          ⟨(hBp_ev x (Multiset.mem_of_le hB2le hx)).1, (hBp_ev x (Multiset.mem_of_le hB2le hx)).2.1⟩
        have hC2_ev : ∀ y ∈ C2, Even y ∧ 2 ≤ y := fun y hy =>
          ⟨(hCp_ev y (hCp_sp ▸ Multiset.mem_add.mpr (Or.inr hy))).1, (hCp_ev y (hCp_sp ▸ Multiset.mem_add.mpr (Or.inr hy))).2.1⟩
        have hB2s_ev := hmult_even_sum B2_rem (fun x hx => (hB2_ev x hx).1)
        have hC2s_ev := hmult_even_sum C2 (fun y hy => (hC2_ev y hy).1)
        have hw2_ev : Even w2 := by
          rcases hres_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp only [Multiset.sum_singleton, Multiset.sum_zero] at hC_sum hw2sum
            rcases hu_odd with ⟨ru, hru⟩; rcases hB2s_ev with ⟨rb, hrb⟩; rcases hC2s_ev with ⟨rc, hrc⟩
            refine ⟨rc - ru - rb, ?_⟩; clear * - hC_sum hC2_sum hw2sum hru hrb hrc hd1_le hv4; omega
          · simp only [Multiset.sum_singleton, Multiset.sum_zero] at hC_sum hw2sum
            rcases hu_odd with ⟨ru, hru⟩; rcases hB2s_ev with ⟨rb, hrb⟩; rcases hC2s_ev with ⟨rc, hrc⟩
            refine ⟨ru + rc + 1 - rb, ?_⟩; clear * - hC_sum hC2_sum hw2sum hru hrb hrc hd1_le hv4; omega
        have hw2m1_odd : Odd (w2 - 1) := by rcases hw2_ev with ⟨rw_, hrw⟩; exact ⟨rw_ - 1, by omega⟩
        have hS_eq : ((w2 - 1) ::ₘ (B_res + B2_rem)) + (C_res + C2) = u ::ₘ (w2 - 1) ::ₘ (B2_rem + C2) := by
          rcases hres_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (simp only [zero_add, ← Multiset.singleton_add]; abel)
        rw [hS_eq]
        have hcard_R : (B2_rem + C2).card + 1 = f2 - 1 := by
          rw [Multiset.card_add, hB2c, hC2_card]; clear * - hBC hres_card hk_le_B hk_f hkc_le_C hkc_def hf1 hf2; omega
        rw [← hcard_R]
        apply gcd_bound_of_two_odds hu_odd hu3 hw2m1_odd (by omega)
        · intro x hx; rcases Multiset.mem_add.mp hx with hb | hc; exact hB2_ev x hb; exact hC2_ev x hc
        · have hsum_C2 : (C_res + C2).sum = d - ((v - 1) + C1.sum) - 1 := by
            rw [Multiset.sum_add]; clear * - hC_sum hC2_sum hd1_le hv4; omega
          have hsum_eq : (u ::ₘ (w2 - 1) ::ₘ (B2_rem + C2)).sum =
              (((w2 - 1) ::ₘ (B_res + B2_rem)) + (C_res + C2)).sum := by rw [← hS_eq]
          rw [hsum_eq, Multiset.sum_add, Multiset.sum_cons, Multiset.sum_add, hsum_C2]
          clear * - hw2 hw2sum hd1_le; omega)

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

/-- Iterated `lift_opA_2face_track` adding `t` parallel edges at dart `u` via `emb : Fin d → Fin (d + t)`. -/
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

/-- Pure star multi-tree `HasMultiTree L.sum L {L.sum}` for any nonempty multiset `L` of positives. -/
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

/-- `2k`-cycle for EQUAL degree lists `Y = Z = L` (`∀ x ∈ L, 2 ≤ x`): sets `eE i = L[i] - 1, eO i = 1`! -/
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


-- ============================================================================
-- H2 Section 2: Unconditional Proofs of B1a (u < v) and A1a (u < w)
-- ============================================================================

/-- Any `k`-element submultiset of `M` (including `k = 0`) has sum at least `minSum (M.sort (· ≤ ·)) k`. -/
private lemma minSum_le_submultiset_sum0 {M S : Multiset ℕ} {k : ℕ}
    (hle : S ≤ M) (hcard : S.card = k) :
    minSum (M.sort (· ≤ ·)) k ≤ S.sum := by
  by_cases hk0 : k = 0
  · subst hk0; simp [minSum]
  · exact minSum_le_submultiset_sum hle hcard (by omega)

/-- Any `k`-element submultiset of `M` has sum at most `maxSum (M.sort (· ≤ ·)) k`. -/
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

/-- Split any nonnegative vector `r : Fin k → ℕ` with total `T = ∑ r` into `r1 + r2 = r`
    with `∑ r1 = t1` and `∑ r2 = T - t1` (for any `t1 ≤ T`). -/
private lemma split_fin_vec {k : ℕ} (r : Fin k → ℕ) {t1 : ℕ} (ht1 : t1 ≤ ∑ i : Fin k, r i) :
    ∃ r1 r2 : Fin k → ℕ, (∀ i, r1 i + r2 i = r i) ∧
      (∑ i : Fin k, r1 i) = t1 ∧ (∑ i : Fin k, r2 i) = (∑ i : Fin k, r i) - t1 := by
  let pref : ℕ → ℕ := fun n => ∑ i : Fin k, if i.val < n then r i else 0
  let r1 : Fin k → ℕ := fun i => min (r i) (t1 - pref i.val)
  let r2 : Fin k → ℕ := fun i => r i - r1 i
  have hr12 : ∀ i, r1 i + r2 i = r i := fun i => by dsimp [r1, r2]; omega
  have hpref_succ : ∀ n (hn : n < k), pref (n + 1) = pref n + r ⟨n, hn⟩ := fun n hn => by
    dsimp [pref]
    have h1 := (Finset.add_sum_erase (s := Finset.univ) (f := fun i : Fin k => if i.val < n + 1 then r i else 0) (Finset.mem_univ ⟨n, hn⟩)).symm
    have h2 := (Finset.add_sum_erase (s := Finset.univ) (f := fun i : Fin k => if i.val < n then r i else 0) (Finset.mem_univ ⟨n, hn⟩)).symm
    have h3 : ∑ x ∈ Finset.univ.erase ⟨n, hn⟩, (if x.val < n + 1 then r x else 0) =
        ∑ x ∈ Finset.univ.erase ⟨n, hn⟩, (if x.val < n then r x else 0) := by
      apply Finset.sum_congr rfl; intro x hx
      have hne : x.val ≠ n := fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h)
      by_cases hlt : x.val < n
      · simp [hlt, Nat.lt_succ_of_lt hlt]
      · simp [hlt, show ¬ (x.val < n + 1) by omega]
    rw [h1, h2, h3]; simp; omega
  have hsum_r1_pref : ∀ n (hn : n ≤ k), (∑ i : Fin k, if i.val < n then r1 i else 0) = min t1 (pref n) := by
    intro n; induction n with
    | zero => intro _; simp [pref]
    | succ n ih =>
      intro hn
      have h1 := (Finset.add_sum_erase (s := Finset.univ) (f := fun i : Fin k => if i.val < n + 1 then r1 i else 0) (Finset.mem_univ ⟨n, hn⟩)).symm
      have h2 := (Finset.add_sum_erase (s := Finset.univ) (f := fun i : Fin k => if i.val < n then r1 i else 0) (Finset.mem_univ ⟨n, hn⟩)).symm
      have h3 : ∑ x ∈ Finset.univ.erase ⟨n, hn⟩, (if x.val < n + 1 then r1 x else 0) =
          ∑ x ∈ Finset.univ.erase ⟨n, hn⟩, (if x.val < n then r1 x else 0) := by
        apply Finset.sum_congr rfl; intro x hx
        have hne : x.val ≠ n := fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h)
        by_cases hlt : x.val < n
        · simp [hlt, Nat.lt_succ_of_lt hlt]
        · simp [hlt, show ¬ (x.val < n + 1) by omega]
      have hih := ih (by omega)
      rw [h1, h3, show ∑ x ∈ Finset.univ.erase ⟨n, hn⟩, (if x.val < n then r1 x else 0) = min t1 (pref n) by
        rw [h2] at hih; simp at hih; exact hih]
      rw [hpref_succ n hn]; simp only [Nat.lt_succ_self, ↓reduceIte, r1]; omega
  have hpref_k : pref k = ∑ i : Fin k, r i := Finset.sum_congr rfl (fun i _ => by simp [i.isLt])
  have hsum_r1 : (∑ i : Fin k, r1 i) = t1 := by
    have h1 := hsum_r1_pref k le_rfl
    have h2 : (∑ i : Fin k, if i.val < k then r1 i else 0) = ∑ i : Fin k, r1 i :=
      Finset.sum_congr rfl (fun i _ => by simp [i.isLt])
    rw [h2, hpref_k] at h1; omega
  have hsum_r2 : (∑ i : Fin k, r2 i) = (∑ i : Fin k, r i) - t1 := by
    have h1 : (∑ i : Fin k, r1 i) + (∑ i : Fin k, r2 i) = ∑ i : Fin k, r i := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun i _ => hr12 i)
    omega
  exact ⟨r1, r2, hr12, hsum_r1, hsum_r2⟩

/-- Explicit zero-IVT strict-`<` 2-edge gluing (`w2 = 1`, `v2 ≥ 2`, `B_res = 0, C_res = 0`)
    given explicit splits `Bp = B1 + B2` and `Cp = C1 + C2`. -/
private lemma glue_2edge_explicit_lt {d f1 f2 s w v : ℕ} {Bp Cp B1 B2 C1 C2 : Multiset ℕ}
    (hf1 : 3 ≤ f1) (hf2 : 3 ≤ f2) (hd_eq : f1 + f2 + s = d)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v)
    (hBp_bd : ∀ x ∈ Bp, 2 ≤ x ∧ x ≤ w) (hCp_bd : ∀ y ∈ Cp, 2 ≤ y ∧ y ≤ v)
    (hB_sum : 1 + w + Bp.sum = d) (hC_sum : v + Cp.sum = d)
    (hBC : Bp.card + Cp.card + 3 = f1 + f2)
    (hBp_sp : Bp = B1 + B2) (hCp_sp : Cp = C1 + C2)
    (h1_card : B1.card + C1.card = f1 - 2) (hB2_ne : B2 ≠ 0)
    (hd1_lo : f1 ≤ w + B1.sum) (hd1_hi : (w + B1.sum) + f2 + 1 ≤ d)
    (hv1_lo : 1 + C1.sum ≤ w + B1.sum) (hv1_hi : w + B1.sum ≤ (v - 2) + C1.sum)
    (hgcd : (B2 + ((v - (w + B1.sum - C1.sum) - 1) ::ₘ C2)).gcd * (f2 - 1) ≤ d - (w + B1.sum) - 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = 1 ::ₘ w ::ₘ Bp ∧
      fullCycleType z = v ::ₘ Cp ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set d1 := w + B1.sum
  set v1 := d1 - C1.sum
  set v2 := v - v1
  have hB2s : B1.sum + B2.sum = Bp.sum := by have := congrArg Multiset.sum hBp_sp; rw [Multiset.sum_add] at this; omega
  have hC2s : C1.sum + C2.sum = Cp.sum := by have := congrArg Multiset.sum hCp_sp; rw [Multiset.sum_add] at this; omega
  have hB2c : B1.card + B2.card = Bp.card := by have := congrArg Multiset.card hBp_sp; rw [Multiset.card_add] at this; omega
  have hC2c : C1.card + C2.card = Cp.card := by have := congrArg Multiset.card hCp_sp; rw [Multiset.card_add] at this; omega
  have hT2_mt : HasMultiTree (d - d1 - 1) B2 ((v2 - 1) ::ₘ C2) := by
    apply universal_multiTree f2
    · simp only [Multiset.card_cons]; omega
    · exact hB2_ne
    · exact Multiset.cons_ne_zero
    · intro x hx; have := (hBp_bd x (hBp_sp ▸ Multiset.mem_add.mpr (Or.inr hx))).1; omega
    · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hy'
      · omega
      · have := (hCp_bd y (hCp_sp ▸ Multiset.mem_add.mpr (Or.inr hy'))).1; omega
    · omega
    · simp only [Multiset.sum_cons]; omega
    · simp only [Multiset.card_cons]; rw [show B2.card + (C2.card + 1) - 1 = f2 - 1 by omega]; exact hgcd
  have hT2 : HasMultiTreeEdgeAt (d - d1) (1 ::ₘ (0 + B2)) (v2 ::ₘ (0 + C2)) 1 v2 := by
    rw [zero_add, zero_add]
    exact multiTree_to_edge_1v (by omega) (by omega) (by omega) hT2_mt
  simpa only [zero_add] using glue_2edge_gen_finish (B_res := 0) (C_res := 0)
    (k := B1.card) (d1 := d1) (w1 := w - 1) (v1 := v1) (w2 := 1) (v2 := v2)
    hf1 hf2 hd_eq hBp_bd hCp_bd (by simp; omega) hBp_sp hCp_sp rfl (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd1_lo (by omega) hT2

/-- Explicit zero-IVT strict-`>` 2-edge gluing (`v2 = 1`, `w2 ≥ 2`, `B_res = 0, C_res = 0`)
    given explicit splits `Bp = B1 + B2` and `Cp = C1 + C2`. -/
private lemma glue_2edge_explicit_gt {d f1 f2 s w v : ℕ} {Bp Cp B1 B2 C1 C2 : Multiset ℕ}
    (hf1 : 3 ≤ f1) (hf2 : 3 ≤ f2) (hd_eq : f1 + f2 + s = d)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v)
    (hBp_bd : ∀ x ∈ Bp, 2 ≤ x ∧ x ≤ w) (hCp_bd : ∀ y ∈ Cp, 2 ≤ y ∧ y ≤ v)
    (hB_sum : 1 + w + Bp.sum = d) (hC_sum : v + Cp.sum = d)
    (hBC : Bp.card + Cp.card + 3 = f1 + f2)
    (hBp_sp : Bp = B1 + B2) (hCp_sp : Cp = C1 + C2)
    (h1_card : B1.card + C1.card = f1 - 2) (hC2_ne : C2 ≠ 0)
    (hd1_lo : f1 ≤ (v - 1) + C1.sum) (hd1_hi : ((v - 1) + C1.sum) + f2 + 1 ≤ d)
    (hw1_lo : 2 + B1.sum ≤ (v - 1) + C1.sum) (hw1_hi : (v - 1) + C1.sum ≤ (w - 1) + B1.sum)
    (hgcd : (((w - ((v - 1) + C1.sum - 1 - B1.sum) - 1) ::ₘ B2) + C2).gcd * (f2 - 1) ≤ d - ((v - 1) + C1.sum) - 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = 1 ::ₘ w ::ₘ Bp ∧
      fullCycleType z = v ::ₘ Cp ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set d1 := (v - 1) + C1.sum
  set w1 := d1 - 1 - B1.sum
  set w2 := w - w1
  have hB2s : B1.sum + B2.sum = Bp.sum := by have := congrArg Multiset.sum hBp_sp; rw [Multiset.sum_add] at this; omega
  have hC2s : C1.sum + C2.sum = Cp.sum := by have := congrArg Multiset.sum hCp_sp; rw [Multiset.sum_add] at this; omega
  have hB2c : B1.card + B2.card = Bp.card := by have := congrArg Multiset.card hBp_sp; rw [Multiset.card_add] at this; omega
  have hC2c : C1.card + C2.card = Cp.card := by have := congrArg Multiset.card hCp_sp; rw [Multiset.card_add] at this; omega
  have hT2_mt : HasMultiTree (d - d1 - 1) ((w2 - 1) ::ₘ B2) C2 := by
    apply universal_multiTree f2
    · simp only [Multiset.card_cons]; omega
    · exact Multiset.cons_ne_zero
    · exact hC2_ne
    · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hx'
      · omega
      · have := (hBp_bd x (hBp_sp ▸ Multiset.mem_add.mpr (Or.inr hx'))).1; omega
    · intro y hy; have := (hCp_bd y (hCp_sp ▸ Multiset.mem_add.mpr (Or.inr hy))).1; omega
    · simp only [Multiset.sum_cons]; omega
    · omega
    · simp only [Multiset.card_cons]; rw [show B2.card + 1 + C2.card - 1 = f2 - 1 by omega]; exact hgcd
  have hT2 : HasMultiTreeEdgeAt (d - d1) (w2 ::ₘ (0 + B2)) (1 ::ₘ (0 + C2)) w2 1 := by
    rw [zero_add, zero_add]
    exact multiTree_to_edge_w1 (by omega) (by omega) (by omega) hT2_mt
  simpa only [zero_add] using glue_2edge_gen_finish (B_res := 0) (C_res := 0)
    (k := B1.card) (d1 := d1) (w1 := w1) (v1 := v - 1) (w2 := w2) (v2 := 1)
    hf1 hf2 hd_eq hBp_bd hCp_bd (by simp; omega) hBp_sp hCp_sp rfl (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd1_lo (by omega) hT2

/-- Explicit exact-tie `(t + 1, t + 1)` star 2-edge gluing (`B_res = 0, C_res = 0`) using
    `multiTree_edge_tt_star_left` / `multiTree_edge_tt_star_right`! -/
private lemma glue_2edge_explicit_star {d f1 f2 s w v t : ℕ} {Bp Cp B1 B2 C1 C2 : Multiset ℕ}
    (hf1 : 3 ≤ f1) (hf2 : 3 ≤ f2) (hd_eq : f1 + f2 + s = d)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (ht2 : 2 ≤ t) (htw : t + 2 ≤ w) (htv : t + 2 ≤ v)
    (hwv : 2 * t + 5 ≤ w + v)
    (hBp_bd : ∀ x ∈ Bp, 2 ≤ x ∧ x ≤ w) (hCp_bd : ∀ y ∈ Cp, 2 ≤ y ∧ y ≤ v)
    (hB_sum : 1 + w + Bp.sum = d) (hC_sum : v + Cp.sum = d)
    (hBC : Bp.card + Cp.card + 3 = f1 + f2)
    (hBp_sp : Bp = B1 + B2) (hCp_sp : Cp = C1 + C2)
    (h1_card : B1.card + C1.card = f1 - 2) (hB2_ne : B2 ≠ 0) (hC2_ne : C2 ≠ 0)
    (htie : w + B1.sum = (v - 1) + C1.sum)
    (ht_mem : t ∈ B2 ∨ t ∈ C2)
    (hd1_lo : f1 ≤ w + B1.sum - t) (hd1_hi : (w + B1.sum - t) + f2 ≤ d)
    (hgcd : (B2 + C2).gcd * (f2 - 2) ≤ d - (w + B1.sum - t) - (t + 1)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = 1 ::ₘ w ::ₘ Bp ∧
      fullCycleType z = v ::ₘ Cp ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have _ := hw3
  set d1 := w + B1.sum - t
  set w1 := w - (t + 1)
  set v1 := v - (t + 1)
  have hB2s : B1.sum + B2.sum = Bp.sum := by have := congrArg Multiset.sum hBp_sp; rw [Multiset.sum_add] at this; omega
  have hC2s : C1.sum + C2.sum = Cp.sum := by have := congrArg Multiset.sum hCp_sp; rw [Multiset.sum_add] at this; omega
  have hB2c : B1.card + B2.card = Bp.card := by have := congrArg Multiset.card hBp_sp; rw [Multiset.card_add] at this; omega
  have hC2c : C1.card + C2.card = Cp.card := by have := congrArg Multiset.card hCp_sp; rw [Multiset.card_add] at this; omega
  have hB2_sum2 : B2.sum = d - d1 - (t + 1) := by omega
  have hC2_sum2 : C2.sum = d - d1 - (t + 1) := by omega
  have hmt : HasMultiTree (d - d1 - (t + 1)) B2 C2 := by
    apply universal_multiTree (f2 - 1)
    · omega
    · exact hB2_ne
    · exact hC2_ne
    · intro x hx; have := (hBp_bd x (hBp_sp ▸ Multiset.mem_add.mpr (Or.inr hx))).1; omega
    · intro y hy; have := (hCp_bd y (hCp_sp ▸ Multiset.mem_add.mpr (Or.inr hy))).1; omega
    · exact hB2_sum2
    · exact hC2_sum2
    · rw [show B2.card + C2.card - 1 = f2 - 2 by omega]; exact hgcd
  have hT2_0 : HasMultiTreeEdgeAt ((d - d1 - (t + 1)) + t + 1) ((t + 1) ::ₘ B2) ((t + 1) ::ₘ C2) (t + 1) (t + 1) := by
    have hd_pos : 1 ≤ d - d1 - (t + 1) := by
      rcases Multiset.exists_mem_of_ne_zero hB2_ne with ⟨x, hx⟩
      have := (hBp_bd x (hBp_sp ▸ Multiset.mem_add.mpr (Or.inr hx))).1
      have hle := Multiset.le_sum_of_mem hx; omega
    rcases ht_mem with htb | htc
    · exact multiTree_edge_tt_star_left (by omega) hd_pos htb hmt
    · exact multiTree_edge_tt_star_right (by omega) hd_pos htc hmt
  have hT2 : HasMultiTreeEdgeAt (d - d1) ((t + 1) ::ₘ (0 + B2)) ((t + 1) ::ₘ (0 + C2)) (t + 1) (t + 1) := by
    rw [zero_add, zero_add]
    exact edgeAt_cast (by omega) hT2_0
  simpa only [zero_add] using glue_2edge_gen_finish (B_res := 0) (C_res := 0)
    (k := B1.card) (d1 := d1) (w1 := w1) (v1 := v1) (w2 := t + 1) (v2 := t + 1)
    hf1 hf2 hd_eq hBp_bd hCp_bd (by simp; omega) hBp_sp hCp_sp rfl (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd1_lo hd1_hi hT2

/-- Universal crossing-`k` lemma on any explicit ordered lists `Blist`, `Clist` of even elements
    (with one anchor odd, one anchor even): finds the exact crossing index `k` in `[lo_k, hi_k]`
    and returns either a valid `lt`, `gt`, or exact-tie `A = B` split! -/
private lemma odd_anchor_find_crossing {d f1 f2 w_anc v_anc : ℕ}
    (Blist Clist : List ℕ)
    (hf1 : 3 ≤ f1) (hf2 : 3 ≤ f2) (hw4 : 4 ≤ w_anc) (hv4 : 4 ≤ v_anc)
    (hpar : (Odd w_anc ∧ Even v_anc) ∨ (Even w_anc ∧ Odd v_anc))
    (hB_ev : ∀ x ∈ Blist, Even x ∧ 2 ≤ x ∧ x ≤ w_anc)
    (hC_ev : ∀ y ∈ Clist, Even y ∧ 2 ≤ y ∧ y ≤ v_anc)
    (hB_sum : 1 + w_anc + Blist.sum = d) (hC_sum : v_anc + Clist.sum = d)
    (hBC : Blist.length + Clist.length + 3 = f1 + f2) :
    ∃ (k : ℕ) (hk_lo : max 0 (f1 - 2 - Clist.length) ≤ k) (_hk_hi : k ≤ min Blist.length (f1 - 2)),
      let kc := f1 - 2 - k
      let B1 := Blist.take k; let B2 := Blist.drop k
      let C1 := Clist.take kc; let C2 := Clist.drop kc
      let A := w_anc + B1.sum; let B := (v_anc - 1) + C1.sum
      -- Case 1: valid `lt` (`1 ≤ v1 ≤ v_anc - 2`, `B2 ≠ []`, `f1 ≤ A`, `A + f2 + 1 ≤ d`)
      (A < B ∧ 1 + C1.sum ≤ A ∧ A ≤ (v_anc - 2) + C1.sum ∧ B2 ≠ [] ∧ f1 ≤ A ∧ A + f2 + 1 ≤ d) ∨
      -- Case 2: valid `gt` (`1 ≤ w1 ≤ w_anc - 2`, `C2 ≠ []`, `f1 ≤ B`, `B + f2 + 1 ≤ d`, plus provenance!)
      (B < A ∧ 2 + B1.sum ≤ B ∧ B ≤ (w_anc - 1) + B1.sum ∧ C2 ≠ [] ∧ f1 ≤ B ∧ B + f2 + 1 ≤ d ∧
        (k = max 0 (f1 - 2 - Clist.length) ∨ w_anc + (Blist.take (k - 1)).sum < 1 + (Clist.take (f1 - 2 - (k - 1))).sum)) ∨
      -- Case 3: exact tie `A = B` (`B2 ≠ []`, `C2 ≠ []`)
      (A = B ∧ B2 ≠ [] ∧ C2 ≠ []) ∨
      -- Case 4: exact max-step jump over window (only possible when `w_anc` odd, `Blist[k] = w_anc - 1`, `Clist[kc-1] = v_anc`, `A + v_anc = B`,
      --         OR `v_anc` odd, `Blist[k] = w_anc`, `Clist[kc-1] = v_anc - 1`, `A + (v_anc - 1) = B`)!
      (∃ (hk_lt : k < min Blist.length (f1 - 2)) (hkc_pos : 1 ≤ kc),
        (Odd w_anc ∧ Blist[k]'(lt_of_lt_of_le hk_lt (Nat.min_le_left _ _)) = w_anc - 1 ∧
          Clist[kc - 1]'(by omega) = v_anc ∧ A + v_anc = B) ∨
        (Odd v_anc ∧ Blist[k]'(lt_of_lt_of_le hk_lt (Nat.min_le_left _ _)) = w_anc ∧
          Clist[kc - 1]'(by omega) = v_anc - 1 ∧ A + (v_anc - 1) = B)) := by
  set lo := max 0 (f1 - 2 - Clist.length)
  set hi := min Blist.length (f1 - 2)
  have hlo_def : lo = max 0 (f1 - 2 - Clist.length) := rfl
  have hhi_def : hi = min Blist.length (f1 - 2) := rfl
  have hlo_le_hi : lo ≤ hi := by omega
  have hlist_ev_sum : ∀ L : List ℕ, (∀ x ∈ L, Even x) → Even L.sum := fun L => by
    induction L with
    | nil => intro _; exact ⟨0, rfl⟩
    | cons a t ih => intro h; rw [List.sum_cons]; exact (h a (by simp)).add (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))
  have h2_sum : ∀ L : List ℕ, (∀ x ∈ L, 2 ≤ x) → 2 * L.length ≤ L.sum := fun L => by
    induction L with
    | nil => intro _; simp
    | cons a t ih => intro h; simp only [List.length_cons, List.sum_cons]; have := h a (by simp); have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)); omega
  have hB2_all : ∀ x ∈ Blist, 2 ≤ x := fun x hx => (hB_ev x hx).2.1
  have hC2_all : ∀ y ∈ Clist, 2 ≤ y := fun y hy => (hC_ev y hy).2.1
  have hdiff_ev : ∀ k (hk1 : lo ≤ k) (hk2 : k ≤ hi),
      Even ((w_anc + (Blist.take k).sum : ℤ) - ((v_anc - 1) + (Clist.take (f1 - 2 - k)).sum : ℤ)) := fun k _ _ => by
    have hBe := hlist_ev_sum (Blist.take k) (fun x hx => (hB_ev x (List.mem_of_mem_take hx)).1)
    have hCe := hlist_ev_sum (Clist.take (f1 - 2 - k)) (fun y hy => (hC_ev y (List.mem_of_mem_take hy)).1)
    rcases hBe with ⟨rb, hrb⟩; rcases hCe with ⟨rc, hrc⟩
    rcases hpar with ⟨⟨rw_, hrw⟩, ⟨rv_, hrv⟩⟩ | ⟨⟨rw_, hrw⟩, ⟨rv_, hrv⟩⟩
    · refine ⟨(rw_ : ℤ) + rb - (rv_ - 1) - rc, ?_⟩; omega
    · refine ⟨(rw_ : ℤ) + rb - rv_ - rc, ?_⟩; omega
  have hsum_split_B : ∀ k, (Blist.take k).sum + (Blist.drop k).sum = Blist.sum := fun k => by
    rw [← List.sum_append, List.take_append_drop]
  have hsum_split_C : ∀ kc, (Clist.take kc).sum + (Clist.drop kc).sum = Clist.sum := fun kc => by
    rw [← List.sum_append, List.take_append_drop]
  -- Helper proving `f1 ≤ A ∧ A + f2 + 1 ≤ d` for `lt`, and `f1 ≤ B ∧ B + f2 + 1 ≤ d` for `gt`!
  have hlt_bounds : ∀ k (hk1 : lo ≤ k) (hk2 : k ≤ hi),
      let kc := f1 - 2 - k; let A := w_anc + (Blist.take k).sum; let B := (v_anc - 1) + (Clist.take kc).sum
      A < B → 1 + (Clist.take kc).sum ≤ A →
      Blist.drop k ≠ [] ∧ f1 ≤ A ∧ A + f2 + 1 ≤ d := by
    intro k hk1 hk2 kc A B hlt hv1_lo
    have htake_kc : (Clist.take (f1 - 2 - k)).sum = (Clist.take kc).sum := rfl
    have h2b1 := h2_sum (Blist.take k) (fun x hx => hB2_all x (List.mem_of_mem_take hx))
    have h2c1 := h2_sum (Clist.take kc) (fun y hy => hC2_all y (List.mem_of_mem_take hy))
    have h2b2 := h2_sum (Blist.drop k) (fun x hx => hB2_all x (List.mem_of_mem_drop hx))
    have h2c2 := h2_sum (Clist.drop kc) (fun y hy => hC2_all y (List.mem_of_mem_drop hy))
    simp only [List.length_take, List.length_drop] at h2b1 h2c1 h2b2 h2c2
    rw [Nat.min_eq_left (by omega)] at h2b1; rw [Nat.min_eq_left (by omega)] at h2c1
    have hspB := hsum_split_B k; have hspC := hsum_split_C kc
    have hB2_ne : Blist.drop k ≠ [] := by
      intro h0
      have hlen0 : (Blist.drop k).length = 0 := by simp [h0]
      simp only [List.length_drop] at hlen0
      have hk_all : k = Blist.length := by omega
      have hB1s : (Blist.take k).sum = Blist.sum := by rw [List.take_of_length_le (by omega)]
      have hC1s : (Clist.take kc).sum ≤ Clist.sum := by omega
      have hC2_pos : 2 ≤ (Clist.drop kc).sum := by omega
      omega
    have hf1_le : f1 ≤ A := by omega
    have hf2_le : A + f2 + 1 ≤ d := by
      -- `d - A - 1 = (Blist.drop k).sum = (v_anc - (A - C1.sum) - 1) + (Clist.drop kc).sum`!
      -- Notice `v_anc - (A - C1.sum) - 1 = B - A >= 2` (even)!
      have hdiff2 : 2 ≤ B - A := by
        have hev := hdiff_ev k hk1 hk2
        rcases hev with ⟨r, hr⟩; omega
      omega
    exact ⟨hB2_ne, hf1_le, hf2_le⟩
  have hgt_bounds : ∀ k (hk1 : lo ≤ k) (hk2 : k ≤ hi),
      let kc := f1 - 2 - k; let A := w_anc + (Blist.take k).sum; let B := (v_anc - 1) + (Clist.take kc).sum
      B < A → 2 + (Blist.take k).sum ≤ B →
      Clist.drop kc ≠ [] ∧ f1 ≤ B ∧ B + f2 + 1 ≤ d := by
    intro k hk1 hk2 kc A B hgt hw1_lo
    have htake_kc : (Clist.take (f1 - 2 - k)).sum = (Clist.take kc).sum := rfl
    have h2b1 := h2_sum (Blist.take k) (fun x hx => hB2_all x (List.mem_of_mem_take hx))
    have h2c1 := h2_sum (Clist.take kc) (fun y hy => hC2_all y (List.mem_of_mem_take hy))
    have h2b2 := h2_sum (Blist.drop k) (fun x hx => hB2_all x (List.mem_of_mem_drop hx))
    have h2c2 := h2_sum (Clist.drop kc) (fun y hy => hC2_all y (List.mem_of_mem_drop hy))
    simp only [List.length_take, List.length_drop] at h2b1 h2c1 h2b2 h2c2
    rw [Nat.min_eq_left (by omega)] at h2b1; rw [Nat.min_eq_left (by omega)] at h2c1
    have hspB := hsum_split_B k; have hspC := hsum_split_C kc
    have hC2_ne : Clist.drop kc ≠ [] := by
      intro h0
      have hlen0 : (Clist.drop kc).length = 0 := by simp [h0]
      simp only [List.length_drop] at hlen0
      have hkc_all : kc = Clist.length := by omega
      have hC1s : (Clist.take kc).sum = Clist.sum := by rw [List.take_of_length_le (by omega)]
      omega
    have hf1_le : f1 ≤ B := by omega
    have hf2_le : B + f2 + 1 ≤ d := by
      have hdiff2 : 2 ≤ A - B := by
        have hev := hdiff_ev k hk1 hk2
        rcases hev with ⟨r, hr⟩; omega
      omega
    exact ⟨hC2_ne, hf1_le, hf2_le⟩
  -- Check `lo`: if `B(lo) < A(lo)`, then `lo = 0` and `k = lo` is a valid `gt`!
  by_cases hlo_gt : (v_anc - 1) + (Clist.take (f1 - 2 - lo)).sum < w_anc + (Blist.take lo).sum
  · have hlo0 : lo = 0 := by
      by_contra hne
      have hkc_all : f1 - 2 - lo = Clist.length := by omega
      have hC1s : (Clist.take (f1 - 2 - lo)).sum = Clist.sum := by rw [List.take_of_length_le (by omega)]
      have hB1s : (Blist.take lo).sum ≤ Blist.sum := by have := hsum_split_B lo; omega
      omega
    have hB1_0 : (Blist.take lo).sum = 0 := by rw [hlo0]; simp
    have hw1_lo : 2 + (Blist.take lo).sum ≤ (v_anc - 1) + (Clist.take (f1 - 2 - lo)).sum := by
      rw [hB1_0]; omega
    have hgtb := hgt_bounds lo le_rfl hlo_le_hi hlo_gt hw1_lo
    have hdiff2 : 2 ≤ (w_anc + (Blist.take lo).sum) - ((v_anc - 1) + (Clist.take (f1 - 2 - lo)).sum) := by
      rcases hdiff_ev lo le_rfl hlo_le_hi with ⟨r, hr⟩; omega
    refine ⟨lo, le_rfl, hlo_le_hi, Or.inr (Or.inl ⟨hlo_gt, hw1_lo, by omega, hgtb.1, hgtb.2.1, hgtb.2.2, Or.inl rfl⟩)⟩
  -- Check `hi`: if `A(hi) ≤ B(hi)`, then `hi = f1 - 2 < Blist.length` and `k = hi` is a valid `lt` or exact tie!
  by_cases hhi_le : w_anc + (Blist.take hi).sum ≤ (v_anc - 1) + (Clist.take (f1 - 2 - hi)).sum
  · have hkc0 : f1 - 2 - hi = 0 := by
      by_contra hne
      have hhi_all : hi = Blist.length := by omega
      have hB1s : (Blist.take hi).sum = Blist.sum := by rw [List.take_of_length_le (by omega)]
      have h2c2 := h2_sum (Clist.drop (f1 - 2 - hi)) (fun y hy => hC2_all y (List.mem_of_mem_drop hy))
      simp only [List.length_drop] at h2c2
      have hspC := hsum_split_C (f1 - 2 - hi)
      omega
    have hC1_0 : (Clist.take (f1 - 2 - hi)).sum = 0 := by rw [hkc0]; simp
    rcases eq_or_lt_of_le hhi_le with heq | hlt
    · have hB2_ne : Blist.drop hi ≠ [] := by
        intro h0; have hlen0 : (Blist.drop hi).length = 0 := by simp [h0]
        simp only [List.length_drop] at hlen0
        have hB1s : (Blist.take hi).sum = Blist.sum := by rw [List.take_of_length_le (by omega)]
        have h2c2 := h2_sum (Clist.drop 0) (fun y hy => hC2_all y (List.mem_of_mem_drop hy))
        simp only [List.drop_zero] at h2c2; omega
      have hC2_ne : Clist.drop (f1 - 2 - hi) ≠ [] := by
        rw [hkc0, List.drop_zero]; intro h0
        have hCs0 : Clist.sum = 0 := by rw [h0]; rfl
        have hB2_2 := h2_sum (Blist.drop hi) (fun x hx => hB2_all x (List.mem_of_mem_drop hx))
        have hB2_pos : 1 ≤ (Blist.drop hi).length := List.length_pos_of_ne_nil hB2_ne
        have hspB := hsum_split_B hi
        omega
      exact ⟨hi, hlo_le_hi, le_rfl, Or.inr (Or.inr (Or.inl ⟨heq, hB2_ne, hC2_ne⟩))⟩
    · have hv1_lo : 1 + (Clist.take (f1 - 2 - hi)).sum ≤ w_anc + (Blist.take hi).sum := by rw [hC1_0]; omega
      have hltb := hlt_bounds hi hlo_le_hi le_rfl hlt hv1_lo
      have hdiff2 : 2 ≤ ((v_anc - 1) + (Clist.take (f1 - 2 - hi)).sum) - (w_anc + (Blist.take hi).sum) := by
        rcases hdiff_ev hi hlo_le_hi le_rfl with ⟨r, hr⟩; omega
      exact ⟨hi, hlo_le_hi, le_rfl, Or.inl ⟨hlt, hv1_lo, by omega, hltb⟩⟩
  -- Otherwise `A(lo) ≤ B(lo)` and `A(hi) > B(hi)`: discrete IVT finds `k ∈ [lo, hi - 1]` with `A(k) ≤ B(k)` and `A(k+1) > B(k+1)`!
  have hex_cross : ∃ k, lo ≤ k ∧ k < hi ∧
      w_anc + (Blist.take k).sum ≤ (v_anc - 1) + (Clist.take (f1 - 2 - k)).sum ∧
      (v_anc - 1) + (Clist.take (f1 - 2 - (k + 1))).sum < w_anc + (Blist.take (k + 1)).sum := by
    have hstep : ∀ n (hn : lo + n ≤ hi),
        (v_anc - 1) + (Clist.take (f1 - 2 - (lo + n))).sum < w_anc + (Blist.take (lo + n)).sum →
        ∃ k, lo ≤ k ∧ k < lo + n ∧
          w_anc + (Blist.take k).sum ≤ (v_anc - 1) + (Clist.take (f1 - 2 - k)).sum ∧
          (v_anc - 1) + (Clist.take (f1 - 2 - (k + 1))).sum < w_anc + (Blist.take (k + 1)).sum := by
      intro n; induction n with
      | zero => intro _ hgt; simp only [add_zero] at hgt; exact (hlo_gt hgt).elim
      | succ n ih =>
        intro hn hgt
        by_cases hprev : w_anc + (Blist.take (lo + n)).sum ≤ (v_anc - 1) + (Clist.take (f1 - 2 - (lo + n))).sum
        · exact ⟨lo + n, by omega, by omega, hprev, by simpa [Nat.add_assoc] using hgt⟩
        · rcases ih (by omega) (by omega) with ⟨k, hk1, hk2, hle, hgt'⟩
          exact ⟨k, hk1, by omega, hle, hgt'⟩
    rcases hstep (hi - lo) (by omega) (by simpa [show lo + (hi - lo) = hi by omega] using (show ¬ (w_anc + (Blist.take hi).sum ≤ (v_anc - 1) + (Clist.take (f1 - 2 - hi)).sum) from hhi_le)) with
      ⟨k, hk1, hk2, hle, hgt⟩
    exact ⟨k, hk1, by omega, hle, hgt⟩
  rcases hex_cross with ⟨k, hk_lo, hk_lt, hAk_le, hAk1_gt⟩
  set kc := f1 - 2 - k
  have hkc_def : kc = f1 - 2 - k := rfl
  have htake_kc : (Clist.take (f1 - 2 - k)).sum = (Clist.take kc).sum := rfl
  have hkc_pos : 1 ≤ kc := by omega
  have hB_succ : (Blist.take (k + 1)).sum = (Blist.take k).sum + Blist[k]'(by omega) := by
    rw [List.take_succ_eq_append_getElem (by omega), List.sum_append, List.sum_singleton]
  have hC_succ : (Clist.take kc).sum = (Clist.take (kc - 1)).sum + Clist[kc - 1]'(by omega) := by
    have h1 := List.take_succ_eq_append_getElem (i := kc - 1) (l := Clist) (by omega)
    rw [show kc - 1 + 1 = kc by omega] at h1
    rw [h1, List.sum_append, List.sum_singleton]
  have hkc1_eq : f1 - 2 - (k + 1) = kc - 1 := by omega
  rw [hkc1_eq] at hAk1_gt
  have hxk := hB_ev (Blist[k]'(by omega)) (List.getElem_mem (by omega))
  have hyc := hC_ev (Clist[kc - 1]'(by omega)) (List.getElem_mem (by omega))
  -- Check if `k` is an exact tie:
  by_cases htie : w_anc + (Blist.take k).sum = (v_anc - 1) + (Clist.take kc).sum
  · have hB2_ne : Blist.drop k ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
    have hC2_ne : Clist.drop kc ≠ [] := by
      intro h0; have hlen0 : (Clist.drop kc).length = 0 := by simp [h0]
      simp only [List.length_drop] at hlen0
      have hC1s : (Clist.take kc).sum = Clist.sum := by rw [List.take_of_length_le (by omega)]
      have h2b2 := h2_sum (Blist.drop k) (fun x hx => hB2_all x (List.mem_of_mem_drop hx))
      simp only [List.length_drop] at h2b2
      have hspB := hsum_split_B k; omega
    exact ⟨k, hk_lo, le_of_lt hk_lt, Or.inr (Or.inr (Or.inl ⟨htie, hB2_ne, hC2_ne⟩))⟩
  -- Otherwise `A(k) < B(k)`. Check if `k` lands in the `lt` window (`1 + C1.sum ≤ A(k)`):
  by_cases hlt_ok : 1 + (Clist.take kc).sum ≤ w_anc + (Blist.take k).sum
  · have hlt_strict : w_anc + (Blist.take k).sum < (v_anc - 1) + (Clist.take kc).sum := by omega
    have hltb := hlt_bounds k hk_lo (le_of_lt hk_lt) hlt_strict hlt_ok
    have hdiff2 : 2 ≤ ((v_anc - 1) + (Clist.take kc).sum) - (w_anc + (Blist.take k).sum) := by
      rcases hdiff_ev k hk_lo (le_of_lt hk_lt) with ⟨r, hr⟩; omega
    exact ⟨k, hk_lo, le_of_lt hk_lt, Or.inl ⟨hlt_strict, hlt_ok, by omega, hltb⟩⟩
  -- Otherwise `A(k) < 1 + C1.sum`. Check if `k + 1` lands in the `gt` window (`2 + B1(k+1).sum ≤ B(k+1)`):
  by_cases hgt_ok : 2 + (Blist.take (k + 1)).sum ≤ (v_anc - 1) + (Clist.take (kc - 1)).sum
  · have hgtb := hgt_bounds (k + 1) (by omega) hk_lt (by rw [hkc1_eq]; exact hAk1_gt) (by rw [hkc1_eq]; exact hgt_ok)
    have hdiff2 : 2 ≤ (w_anc + (Blist.take (k + 1)).sum) - ((v_anc - 1) + (Clist.take (kc - 1)).sum) := by
      rcases hdiff_ev (k + 1) (by omega) hk_lt with ⟨r, hr⟩; rw [hkc1_eq] at hr; omega
    refine ⟨k + 1, by omega, hk_lt, Or.inr (Or.inl ?_)⟩
    rw [hkc1_eq]; exact ⟨hAk1_gt, hgt_ok, by omega, hgtb.1, hgtb.2.1, hgtb.2.2, Or.inr (by simpa [Nat.add_sub_cancel] using (show ¬ (1 + (Clist.take kc).sum ≤ w_anc + (Blist.take k).sum) from hlt_ok))⟩
  -- Both failed -> Case 4 (exact max-step jump over the window)!
  have hCget_kc : Clist[f1 - 2 - k - 1]'(by omega) = Clist[kc - 1]'(by omega) := rfl
  refine ⟨k, hk_lo, le_of_lt hk_lt, Or.inr (Or.inr (Or.inr ⟨hk_lt, hkc_pos, ?_⟩))⟩
  rcases hdiff_ev k hk_lo (le_of_lt hk_lt) with ⟨r, hr⟩
  rcases hpar with ⟨hw_odd, hv_ev⟩ | ⟨hw_ev, hv_odd⟩
  · left
    have hxk_le : Blist[k]'(by omega) ≤ w_anc - 1 := by
      rcases hw_odd with ⟨rw_, hrw⟩; rcases hxk.1 with ⟨rx, hrx⟩; omega
    have hdif_le : (w_anc + (Blist.take k).sum : ℤ) + v_anc ≤ (v_anc - 1) + (Clist.take kc).sum := by
      rcases hv_ev with ⟨rv_, hrv⟩; omega
    refine ⟨hw_odd, by omega, by rw [hCget_kc]; omega, by omega⟩
  · right
    have hyc_le : Clist[kc - 1]'(by omega) ≤ v_anc - 1 := by
      rcases hv_odd with ⟨rv_, hrv⟩; rcases hyc.1 with ⟨ry, hry⟩; omega
    have hdif_le : (w_anc + (Blist.take k).sum : ℤ) + (v_anc - 1) ≤ (v_anc - 1) + (Clist.take kc).sum := by
      rcases hv_odd with ⟨rv_, hrv⟩; omega
    have hgt_ev : (v_anc - 1) + (Clist.take (kc - 1)).sum ≤ (Blist.take (k + 1)).sum := by
      have hBe := hlist_ev_sum (Blist.take (k + 1)) (fun x hx => (hB_ev x (List.mem_of_mem_take hx)).1)
      have hCe := hlist_ev_sum (Clist.take (kc - 1)) (fun y hy => (hC_ev y (List.mem_of_mem_take hy)).1)
      rcases hBe with ⟨rb, hrb⟩; rcases hCe with ⟨rc, hrc⟩; rcases hv_odd with ⟨rv_, hrv⟩
      omega
    refine ⟨hv_odd, by omega, by rw [hCget_kc]; omega, by omega⟩

/-- Symmetric `y`-side twin of `c2k_attach_24_stars_z`: attaches black `4`-stars (`r4_1, r4_2`)
    and black `2`-stars (`r2_1, r2_2`) onto `Y` of a tracked `2k`-cycle. -/
private lemma c2k_attach_24_stars_y {k D f1 f2 s : ℕ} (hk : 2 ≤ k)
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
    (r4_1 r4_2 r2_1 r2_2 : Fin k → ℕ) :
    let T4_1 := ∑ i : Fin k, r4_1 i; let T4_2 := ∑ i : Fin k, r4_2 i
    let T2_1 := ∑ i : Fin k, r2_1 i; let T2_2 := ∑ i : Fin k, r2_2 i
    let Y_new : Fin k → ℕ := fun i => Y_deg i + (r4_1 i + r4_2 i) * 4 + (r2_1 i + r2_2 i) * 2
    ∃ (x' y' z' : Perm (Fin (D + (T4_1 + T4_2) * 4 + (T2_1 + T2_2) * 2)))
      (uE' uO' : Fin k → Fin (D + (T4_1 + T4_2) * 4 + (T2_1 + T2_2) * 2)),
      x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
      fullCycleType x' = (f1 + T4_1 + T2_1) ::ₘ (f2 + T4_2 + T2_2) ::ₘ
        Multiset.replicate (s + (T4_1 + T4_2) * 3 + (T2_1 + T2_2)) 1 ∧
      fullCycleType y' = Multiset.ofList (List.ofFn Y_new) + B_extra ∧
      fullCycleType z' = Multiset.ofList (List.ofFn Z_deg) + C_extra +
        Multiset.replicate (T4_1 + T4_2) 4 + Multiset.replicate (T2_1 + T2_2) 2 ∧
      (∀ i : Fin k, oL y' (uE' i) = Y_new i ∧
        oL y' (uO' ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩) = Y_new i ∧
        y'.SameCycle (uE' i) (uO' ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩)) ∧
      (∀ i : Fin k, oL z' (uE' i) = Z_deg i ∧ oL z' (uO' i) = Z_deg i ∧ z'.SameCycle (uE' i) (uO' i)) ∧
      (∀ i : Fin k, oL x' (y' (uO' i)) = f1 + T4_1 + T2_1 ∧ oL x' (y' (uE' i)) = f2 + T4_2 + T2_2 ∧
        ¬ x'.SameCycle (y' (uO' i)) (y' (uE' i))) ∧
      (∀ i j : Fin k, i ≠ j → ¬ y'.SameCycle (uE' i) (uE' j)) ∧
      (∀ i j : Fin k, i ≠ j → ¬ z'.SameCycle (uE' i) (uE' j)) ∧
      (∀ i j : Fin k, x'.SameCycle (y' (uO' i)) (y' (uO' j)) ∧ x'.SameCycle (y' (uE' i)) (y' (uE' j))) := by
  rcases c2k_attach_m_stars_y hk (by omega : 1 ≤ 4) x y z uE uO hxyz htr hfx hfy hfz
    hy hz hx hyd hzd hxsc r4_1 r4_2 with
    ⟨x1, y1, z1, uE1, uO1, hxyz1, htr1, hfx1, hfy1, hfz1, hy1, hz1, hx1, hyd1, hzd1, hxsc1⟩
  rcases c2k_attach_m_stars_y hk (by omega : 1 ≤ 2) x1 y1 z1 uE1 uO1 hxyz1 htr1 hfx1 hfy1
    (by rw [hfz1, add_assoc])
    hy1 hz1 hx1 hyd1 hzd1 hxsc1 r2_1 r2_2 with
    ⟨x2, y2, z2, uE2, uO2, hxyz2, htr2, hfx2, hfy2, hfz2, hy2, hz2, hx2, hyd2, hzd2, hxsc2⟩
  exact ⟨x2, y2, z2, uE2, uO2, hxyz2, htr2,
    by rw [hfx2, show 4 - 1 = 3 from rfl, show 2 - 1 = 1 from rfl, mul_one],
    hfy2, by rw [hfz2]; abel, hy2, hz2, hx2, hyd2, hzd2, hxsc2⟩

/-- Attach a single white leaf `1` onto `z_0` of a tracked `2k`-cycle (on `F1` if `on_F1 = 1`, else on `F2`),
    returning the updated tracked `2k`-cycle with `Z_deg 0` incremented by `1` and `{1}` added to `B_extra`. -/
private lemma c2k_attach_leaf1_at_z0 {k D f1 f2 s : ℕ} (hk : 2 ≤ k)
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
    (on_F1 : ℕ) (hon : on_F1 ≤ 1) :
    let Z_new : Fin k → ℕ := fun i => if i.val = 0 then Z_deg i + 1 else Z_deg i
    ∃ (x' y' z' : Perm (Fin (D + 1))) (uE' uO' : Fin k → Fin (D + 1)),
      x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
      fullCycleType x' = (f1 + on_F1) ::ₘ (f2 + (1 - on_F1)) ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y' = Multiset.ofList (List.ofFn Y_deg) + (B_extra + {1}) ∧
      fullCycleType z' = Multiset.ofList (List.ofFn Z_new) + C_extra ∧
      (∀ i : Fin k, oL y' (uE' i) = Y_deg i ∧
        oL y' (uO' ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩) = Y_deg i ∧
        y'.SameCycle (uE' i) (uO' ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩)) ∧
      (∀ i : Fin k, oL z' (uE' i) = Z_new i ∧ oL z' (uO' i) = Z_new i ∧ z'.SameCycle (uE' i) (uO' i)) ∧
      (∀ i : Fin k, oL x' (y' (uO' i)) = f1 + on_F1 ∧ oL x' (y' (uE' i)) = f2 + (1 - on_F1) ∧
        ¬ x'.SameCycle (y' (uO' i)) (y' (uE' i))) ∧
      (∀ i j : Fin k, i ≠ j → ¬ y'.SameCycle (uE' i) (uE' j)) ∧
      (∀ i j : Fin k, i ≠ j → ¬ z'.SameCycle (uE' i) (uE' j)) ∧
      (∀ i j : Fin k, x'.SameCycle (y' (uO' i)) (y' (uO' j)) ∧ x'.SameCycle (y' (uE' i)) (y' (uE' j))) := by
  let i0 : Fin k := ⟨0, by omega⟩
  have hfz_split : ∃ Rz : Multiset ℕ,
      Multiset.ofList (List.ofFn Z_deg) = Z_deg i0 ::ₘ Rz ∧
      Multiset.ofList (List.ofFn fun i : Fin k => if i.val = 0 then Z_deg i + 1 else Z_deg i) = (Z_deg i0 + 1) ::ₘ Rz := by
    have hcoe : ∀ h : Fin k → ℕ, Multiset.ofList (List.ofFn h) = (Finset.univ : Finset (Fin k)).val.map h := fun h => by
      rw [List.ofFn_eq_map]; rfl
    rw [hcoe, hcoe]
    have huniv : (Finset.univ : Finset (Fin k)).val = i0 ::ₘ (Finset.univ.erase i0).val :=
      (Multiset.cons_erase (s := (Finset.univ : Finset (Fin k)).val) (Finset.mem_univ i0)).symm
    refine ⟨(Finset.univ.erase i0).val.map Z_deg, ?_, ?_⟩
    · rw [huniv, Multiset.map_cons]
    · rw [huniv, Multiset.map_cons]; simp only [i0, ↓reduceIte]; congr 1
      exact Multiset.map_congr rfl (fun j hj => by
        have : j.val ≠ 0 := fun h => (Finset.mem_erase.mp (show j ∈ Finset.univ.erase i0 from hj)).1 (Fin.ext h)
        simp [this])
  rcases hfz_split with ⟨Rz, hRz0, hRz1⟩
  set L1_one : Multiset ℕ := if on_F1 = 1 then {1} else 0
  set L2_one : Multiset ℕ := if on_F1 = 1 then 0 else {1}
  have hL12_sum : L1_one.sum + L2_one.sum = 1 := by dsimp [L1_one, L2_one]; split_ifs <;> simp
  have hL12_add : L1_one + L2_one = {1} := by dsimp [L1_one, L2_one]; split_ifs <;> simp
  have hL1c : L1_one.card = on_F1 := by
    dsimp [L1_one]; split_ifs with h <;> (simp only [Multiset.card_singleton, Multiset.card_zero]; omega)
  have hL2c : L2_one.card = 1 - on_F1 := by
    dsimp [L2_one]; split_ifs with h <;> (simp only [Multiset.card_singleton, Multiset.card_zero]; omega)
  have hL1sub : L1_one.sum - L1_one.card = 0 := by dsimp [L1_one]; split_ifs <;> simp
  have hL2sub : L2_one.sum - L2_one.card = 0 := by dsimp [L2_one]; split_ifs <;> simp
  have hfz' : fullCycleType z = Z_deg i0 ::ₘ (Rz + C_extra) := by rw [hfz, hRz0, Multiset.cons_add]
  rcases attach_white_stars_at_z (L1 := L1_one) (L2 := L2_one) x y z (uO i0) (uE i0) hxyz htr hfx hfy hfz'
    (hz i0).2.1 (hz i0).1 (hz i0).2.2.symm (hx i0).1 (hx i0).2.1 (hx i0).2.2
    (fun w hw => by (by_cases h : on_F1 = 1 <;> simp [L1_one, h] at hw); omega)
    (fun w hw => by (by_cases h : on_F1 = 1 <;> simp [L2_one, h] at hw); omega) with
    ⟨x1, y1, z1, emb, hxyz1, htr1, hfx1, hfy1, hfz1, hzsc1, hzdisj1, hzo_out1, hzo_in1, hyo1, hysc1, hx_in1, hx_in2, hxsc1, hnot_x1⟩
  have hD_eq : D + L1_one.sum + L2_one.sum = D + 1 := by rw [add_assoc, hL12_sum]
  have hcast : ∀ {D1 D2 : ℕ} (h : D1 = D2) (P : ℕ → Prop), P D1 → P D2 := fun h _ hp => h ▸ hp
  exact hcast hD_eq (fun Dn =>
    ∃ (x' y' z' : Perm (Fin Dn)) (uE' uO' : Fin k → Fin Dn),
      x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
      fullCycleType x' = (f1 + on_F1) ::ₘ (f2 + (1 - on_F1)) ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y' = Multiset.ofList (List.ofFn Y_deg) + (B_extra + {1}) ∧
      fullCycleType z' = Multiset.ofList (List.ofFn fun i : Fin k => if i.val = 0 then Z_deg i + 1 else Z_deg i) + C_extra ∧
      (∀ i : Fin k, oL y' (uE' i) = Y_deg i ∧
        oL y' (uO' ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩) = Y_deg i ∧
        y'.SameCycle (uE' i) (uO' ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩)) ∧
      (∀ i : Fin k, oL z' (uE' i) = (if i.val = 0 then Z_deg i + 1 else Z_deg i) ∧
        oL z' (uO' i) = (if i.val = 0 then Z_deg i + 1 else Z_deg i) ∧ z'.SameCycle (uE' i) (uO' i)) ∧
      (∀ i : Fin k, oL x' (y' (uO' i)) = f1 + on_F1 ∧ oL x' (y' (uE' i)) = f2 + (1 - on_F1) ∧
        ¬ x'.SameCycle (y' (uO' i)) (y' (uE' i))) ∧
      (∀ i j : Fin k, i ≠ j → ¬ y'.SameCycle (uE' i) (uE' j)) ∧
      (∀ i j : Fin k, i ≠ j → ¬ z'.SameCycle (uE' i) (uE' j)) ∧
      (∀ i j : Fin k, x'.SameCycle (y' (uO' i)) (y' (uO' j)) ∧ x'.SameCycle (y' (uE' i)) (y' (uE' j)))) (by
    refine ⟨x1, y1, z1, fun i => emb (uE i), fun i => emb (uO i), hxyz1, htr1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hfx1, hL1sub, hL2sub, hL1c, hL2c, add_zero, add_zero]
    · rw [hfy1, add_assoc, add_assoc, hL12_add]
    · rw [hfz1, add_assoc, hL12_sum, ← Multiset.cons_add, ← hRz1]
    · intro i; exact ⟨by rw [hyo1, (hy i).1], by rw [hyo1, (hy i).2.1], (hysc1 _ _).mpr (hy i).2.2⟩
    · intro i
      have hsc := hzsc1 _ _ (hz i).2.2
      have ho : oL z1 (emb (uE i)) = if i.val = 0 then Z_deg i + 1 else Z_deg i := by
        by_cases hi : i = i0
        · subst hi; rw [hzo_in1 _ (hz i0).2.2.symm]; simp only [i0, ↓reduceIte]; rw [add_assoc, hL12_sum]
        · have hnot0 : ¬ z.SameCycle (uO i0) (uE i) := fun h => hzd i0 i (Ne.symm hi) ((hz i0).2.2.trans h)
          rw [hzo_out1 _ hnot0, (hz i).1]
          have : i.val ≠ 0 := fun h => hi (Fin.ext h); simp [this]
      exact ⟨ho, by rw [← oL_of_sameCycle hsc, ho], hsc⟩
    · intro i
      have h1 := hx_in1 (uO i) (hxsc i0 i).1
      have h2 := hx_in2 (uE i) (hxsc i0 i).2
      exact ⟨by rw [h1.1, hL1c], by rw [h2.1, hL2c], fun h => hnot_x1 (h1.2.trans (h.trans h2.2.symm))⟩
    · intro i j hij; exact mt (hysc1 _ _).mp (hyd i j hij)
    · intro i j hij
      by_cases hi : i = i0
      · subst hi; have hnot_j : ¬ z.SameCycle (uO i0) (uE j) := fun h => hzd i0 j hij ((hz i0).2.2.trans h)
        exact fun h => hzdisj1 (uE j) (uE i0) hnot_j (fun h' => hzd i0 j hij h'.symm) h.symm
      · have hnot_i : ¬ z.SameCycle (uO i0) (uE i) := fun h => hzd i0 i (Ne.symm hi) ((hz i0).2.2.trans h)
        exact hzdisj1 (uE i) (uE j) hnot_i (hzd i j hij)
    · intro i j; exact ⟨hxsc1 _ _ (hxsc i j).1, hxsc1 _ _ (hxsc i j).2⟩)

/-- Unified `c2k_of_eq_list` + black `4`-stars & `2`-stars on `Y` + leaf `1` on `z_0` + white `w`-stars on `Z`:
    closes `B1b_J1_ncC (v = 4, packable, K + 1 ≤ p)`! -/
private lemma c2k_eq_list_24_stars_y_leaf1 {d p q s w : ℕ} (L : List ℕ)
    (hk2 : 2 ≤ L.length) (hkp : L.length ≤ p) (hpq : p ≤ q) (hd_eq : p + q + s = d)
    (hL2 : ∀ x ∈ L, 2 ≤ x) (hw2 : 2 ≤ w)
    (r4 r2 rb : Fin L.length → ℕ)
    (hsum_d : L.sum + 1 + (∑ i, r4 i) * 4 + (∑ i, r2 i) * 2 + (∑ i, rb i) * w = d)
    (hcnt : 2 * L.length + 1 + (∑ i, r4 i) + (∑ i, r2 i) + (∑ i, rb i) = p + q) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = 1 ::ₘ (Multiset.ofList (List.ofFn fun i : Fin L.length => L[i.val] + r4 i * 4 + r2 i * 2) +
        Multiset.replicate (∑ i, rb i) w) ∧
      fullCycleType z = Multiset.ofList (List.ofFn fun i : Fin L.length =>
        (if i.val = 0 then L[i.val] + 1 else L[i.val]) + rb i * w) +
        Multiset.replicate (∑ i, r4 i) 4 + Multiset.replicate (∑ i, r2 i) 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let k := L.length
  set T4 := ∑ i : Fin k, r4 i; set T2 := ∑ i : Fin k, r2 i; set Tb := ∑ i : Fin k, rb i
  have hT4_def : T4 = ∑ i : Fin L.length, r4 i := rfl
  have hT2_def : T2 = ∑ i : Fin L.length, r2 i := rfl
  have hTb_def : Tb = ∑ i : Fin L.length, rb i := rfl
  set t1_4 := min (p - k) T4
  set t1_2 := min (p - k - t1_4) T2
  set t1_b := min (p - k - t1_4 - t1_2) Tb
  have ht1_4_def : t1_4 = min (p - L.length) T4 := rfl
  have ht1_2_def : t1_2 = min (p - L.length - t1_4) T2 := rfl
  have ht1_b_def : t1_b = min (p - L.length - t1_4 - t1_2) Tb := rfl
  have hleaf1_le : p - k - t1_4 - t1_2 - t1_b ≤ 1 := by omega
  rcases split_fin_vec r4 (t1 := t1_4) (Nat.min_le_right _ _) with ⟨r4_1, r4_2, hr4, hsr4_1, hsr4_2⟩
  rcases split_fin_vec r2 (t1 := t1_2) (Nat.min_le_right _ _) with ⟨r2_1, r2_2, hr2, hsr2_1, hsr2_2⟩
  rcases split_fin_vec rb (t1 := t1_b) (Nat.min_le_right _ _) with ⟨rb1, rb2, hrb, hsrb1, hsrb2⟩
  rcases c2k_of_eq_list L hk2 hL2 with ⟨x0, y0, z0, uE0, uO0, hxyz0, htr0, hfx0, hfy0, hfz0, hy0, hz0, hx0, hyd0, hzd0, hxsc0⟩
  have hL_fn : Multiset.ofList (List.ofFn fun i : Fin k => L[i.val]) = (L : Multiset ℕ) := by
    congr 1; apply List.ext_getElem; simp [k]; intro i hi _; simp
  rcases c2k_attach_24_stars_y (B_extra := 0) (C_extra := 0) hk2 x0 y0 z0 uE0 uO0 hxyz0 htr0 hfx0
    (by rw [hfy0, ← hL_fn, add_zero]) (by rw [hfz0, ← hL_fn, add_zero]) hy0 hz0 hx0 hyd0 hzd0 hxsc0 r4_1 r4_2 r2_1 r2_2 with
    ⟨x2, y2, z2, uE2, uO2, hxyz2, htr2, hfx2, hfy2, hfz2, hy2, hz2, hx2, hyd2, hzd2, hxsc2⟩
  have hfz2' : fullCycleType z2 = Multiset.ofList (List.ofFn fun i : Fin k => L[i.val]) +
      (Multiset.replicate (∑ i, r4_1 i + ∑ i, r4_2 i) 4 + Multiset.replicate (∑ i, r2_1 i + ∑ i, r2_2 i) 2) := by
    rw [hfz2, add_zero, add_assoc]
  rcases c2k_attach_leaf1_at_z0 hk2 x2 y2 z2 uE2 uO2 hxyz2 htr2 hfx2 hfy2
    hfz2' hy2 hz2 hx2 hyd2 hzd2 hxsc2 (p - k - t1_4 - t1_2 - t1_b) hleaf1_le with
    ⟨x3, y3, z3, uE3, uO3, hxyz3, htr3, hfx3, hfy3, hfz3, hy3, hz3, hx3, hyd3, hzd3, hxsc3⟩
  rcases c2k_attach_m_stars_z hk2 (by omega : 1 ≤ w) x3 y3 z3 uE3 uO3
    hxyz3 htr3 hfx3 hfy3 hfz3 hy3 hz3 hx3 hyd3 hzd3 hxsc3 rb1 rb2 with
    ⟨x, y, z, _, _, hxyz, htr, hfx, hfy, hfz, _, _, _, _, _, _⟩
  have ht1_4_le : t1_4 ≤ T4 := Nat.min_le_right _ _
  have ht1_2_le : t1_2 ≤ T2 := Nat.min_le_right _ _
  have ht1_b_le : t1_b ≤ Tb := Nat.min_le_right _ _
  have hsr4_sum : ∑ i, r4_1 i + ∑ i, r4_2 i = T4 := by rw [hsr4_1, hsr4_2, ← hT4_def]; exact Nat.add_sub_of_le ht1_4_le
  have hsr2_sum : ∑ i, r2_1 i + ∑ i, r2_2 i = T2 := by rw [hsr2_1, hsr2_2, ← hT2_def]; exact Nat.add_sub_of_le ht1_2_le
  have hsrb_sum : ∑ i, rb1 i + ∑ i, rb2 i = Tb := by rw [hsrb1, hsrb2, ← hTb_def]; exact Nat.add_sub_of_le ht1_b_le
  have hdim : L.sum + (∑ i, r4_1 i + ∑ i, r4_2 i) * 4 + (∑ i, r2_1 i + ∑ i, r2_2 i) * 2 +
      1 + (∑ i, rb1 i + ∑ i, rb2 i) * w = d := by
    rw [hsr4_sum, hsr2_sum, hsrb_sum]; clear * - hsum_d hT4_def hT2_def hTb_def; omega
  apply realizable_cast hdim
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, hsr4_1, hsr4_2, hsr2_1, hsr2_2, hsrb1, hsrb2, ← hT4_def, ← hT2_def, ← hTb_def]
    have ht1_4_p : t1_4 ≤ p - k := Nat.min_le_left _ _
    have ht1_2_p : t1_2 ≤ p - k - t1_4 := Nat.min_le_left _ _
    have ht1_b_p : t1_b ≤ p - k - t1_4 - t1_2 := Nat.min_le_left _ _
    have h1 : k + t1_4 + t1_2 + (p - k - t1_4 - t1_2 - t1_b) + t1_b = p := by
      clear * - hkp ht1_4_p ht1_2_p ht1_b_p; omega
    have h2 : k + (T4 - t1_4) + (T2 - t1_2) + (1 - (p - k - t1_4 - t1_2 - t1_b)) + (Tb - t1_b) = q := by
      clear * - h1 hcnt hT4_def hT2_def hTb_def ht1_4_le ht1_2_le ht1_b_le hleaf1_le; omega
    have h3 : L.sum - 2 * k + (t1_4 + (T4 - t1_4)) * 3 + (t1_2 + (T2 - t1_2)) +
        (t1_b + (Tb - t1_b)) * (w - 1) = s := by
      rw [Nat.add_sub_of_le ht1_4_le, Nat.add_sub_of_le ht1_2_le,
        Nat.add_sub_of_le ht1_b_le, Nat.mul_sub_left_distrib, mul_one]
      have h2k : 2 * k ≤ L.sum := list_sum_ge_two_mul hL2
      have hTb : Tb ≤ Tb * w := Nat.le_mul_of_pos_right Tb (by omega)
      clear * - hd_eq hsum_d hcnt hT4_def hT2_def hTb_def h2k hTb; omega
    rw [h1, h2, h3]
  · rw [hfy, zero_add, hsrb_sum]
    have hfn : (fun i : Fin k => L[i.val] + (r4_1 i + r4_2 i) * 4 + (r2_1 i + r2_2 i) * 2) =
        fun i : Fin k => L[i.val] + r4 i * 4 + r2 i * 2 := by funext i; rw [hr4 i, hr2 i]
    rw [hfn]; simp only [← Multiset.singleton_add]; abel
  · rw [hfz, hsr4_sum, hsr2_sum]
    have hfn : (fun i : Fin k => (if i.val = 0 then L[i.val] + 1 else L[i.val]) + (rb1 i + rb2 i) * w) =
        fun i : Fin k => (if i.val = 0 then L[i.val] + 1 else L[i.val]) + rb i * w := by
      funext i; rw [hrb i]
    rw [hfn, ← add_assoc]

/-- Unified `c2k_of_eq_list` at `k = p` + `F2` black `4`-stars & `2`-stars on `Y` + `T_rem` (with white `1`
    and black `u - L[0]`) glued on `z_0` on `F2`: closes `B1b_J1_ncC (v = 4, packable, p ≤ K)`! -/
private lemma c2k_eq_list_24_stars_y_Trem_B {d p q s u : ℕ} (L : List ℕ) {B_rem C_rem : Multiset ℕ}
    (hp3 : 3 ≤ p) (hpq : p ≤ q) (hd_eq : p + q + s = d)
    (hLlen : L.length = p) (hL2 : ∀ x ∈ L, 2 ≤ x)
    (r4 r2 : Fin L.length → ℕ) (hL0_lt : L[0]'(by omega) < u)
    (hBrem_2 : ∀ x ∈ B_rem, 2 ≤ x) (hCrem_2 : ∀ y ∈ C_rem, 2 ≤ y)
    (hB_sum : 1 + L.sum + (∑ i, r4 i) * 4 + (∑ i, r2 i) * 2 + B_rem.sum = d)
    (hC_sum : (u - L[0]'(by omega)) + L.sum + (∑ i, r4 i) * 4 + (∑ i, r2 i) * 2 + C_rem.sum = d)
    (hBC : (p + 1 + B_rem.card) + (p + (∑ i, r4 i) + (∑ i, r2 i) + C_rem.card) = p + q) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = 1 ::ₘ (Multiset.ofList (List.ofFn fun i : Fin L.length => L[i.val] + r4 i * 4 + r2 i * 2) + B_rem) ∧
      fullCycleType z = u ::ₘ (Multiset.ofList (L.drop 1) + Multiset.replicate (∑ i, r4 i) 4 +
        Multiset.replicate (∑ i, r2 i) 2 + C_rem) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have _ := hpq
  rcases c2k_of_eq_list L (by omega) hL2 with ⟨x0, y0, z0, uE0, uO0, hxyz0, htr0, hfx0, hfy0, hfz0, hy0, hz0, hx0, hyd0, hzd0, hxsc0⟩
  have hL_fn : Multiset.ofList (List.ofFn fun i : Fin L.length => L[i.val]) = (L : Multiset ℕ) := by
    congr 1; apply List.ext_getElem; simp; intro i hi _; simp
  rcases c2k_attach_m_stars_y (B_extra := 0) (C_extra := 0) (by omega) (by omega : 1 ≤ 4) x0 y0 z0 uE0 uO0 hxyz0 htr0
    (by simpa [hLlen] using hfx0) (by rw [hfy0, ← hL_fn, add_zero]) (by rw [hfz0, ← hL_fn, add_zero])
    hy0 hz0 hx0 hyd0 hzd0 hxsc0 (fun _ => 0) r4 with
    ⟨x1, y1, z1, uE1, uO1, hxyz1, htr1, hfx1, hfy1, hfz1, hy1, hz1, hx1, hyd1, hzd1, hxsc1⟩
  rcases c2k_attach_m_stars_y (by omega) (by omega : 1 ≤ 2) x1 y1 z1 uE1 uO1 hxyz1 htr1 hfx1 hfy1
    (by rw [hfz1, add_assoc, zero_add])
    hy1 hz1 hx1 hyd1 hzd1 hxsc1 (fun _ => 0) r2 with
    ⟨x2, y2, z2, uE2, _, hxyz2, htr2, hfx2, hfy2, hfz2, _, hz2, hx2, _, _, _⟩
  let i0 : Fin L.length := ⟨0, by omega⟩
  have hL_cons : (L : Multiset ℕ) = L[0]'(by omega) ::ₘ Multiset.ofList (L.drop 1) := by
    have hsp : L = L[0]'(by omega) :: L.drop 1 := by
      cases L with | nil => simp at hLlen; omega | cons a t => simp
    conv_lhs => rw [hsp]; rw [← Multiset.cons_coe]
  have hfz2' : fullCycleType z2 = L[0]'(by omega) ::ₘ (Multiset.ofList (L.drop 1) +
      Multiset.replicate (∑ i, r4 i) 4 + Multiset.replicate (∑ i, r2 i) 2) := by
    rw [hfz2, hL_fn, hL_cons, Finset.sum_const_zero, zero_add, zero_add,
      Multiset.cons_add, Multiset.cons_add]
  have hBrem_sum : 1 + B_rem.sum = (u - L[0]'(by omega)) + C_rem.sum := by omega
  have hT_rem : HasMultiTree (1 + B_rem.sum) (1 ::ₘ B_rem) ((u - L[0]'(by omega)) ::ₘ C_rem) := by
    apply universal_multiTree ((1 + B_rem.card) + (1 + C_rem.card))
    · simp only [Multiset.card_cons]; omega
    · exact Multiset.cons_ne_zero
    · exact Multiset.cons_ne_zero
    · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hx'; omega; have := hBrem_2 x hx'; omega
    · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hy'; omega; have := hCrem_2 y hy'; omega
    · simp only [Multiset.sum_cons]
    · simp only [Multiset.sum_cons]; omega
    · have hg1 : ((1 ::ₘ B_rem) + ((u - L[0]'(by omega)) ::ₘ C_rem)).gcd = 1 :=
        multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
      rw [hg1, one_mul]
      have hB2 := multiset_sum_ge_mul_card (s := B_rem) (m := 2) hBrem_2
      have hC2 := multiset_sum_ge_mul_card (s := C_rem) (m := 2) hCrem_2
      simp only [Multiset.card_cons]; omega
  rcases glue_multiTree_at_z_track x2 y2 z2 (uE2 i0) hxyz2 htr2
    (by simpa [hLlen, Finset.sum_const_zero, add_zero, zero_add] using hfx2)
    (by simpa [add_zero, Finset.sum_const_zero, zero_add] using hfy2) hfz2' (hz2 i0).1
    (by simpa [hLlen, Finset.sum_const_zero, add_zero, zero_add] using (hx2 i0).2.1) hT_rem with
    ⟨x, y, z, hfx, hfy, hfz, hxyz, htr, _, _, _, _, _, _, _, _, _⟩
  have hdim : L.sum + (∑ _ : Fin L.length, (0 : ℕ) + ∑ i, r4 i) * 4 +
      (∑ _ : Fin L.length, (0 : ℕ) + ∑ i, r2 i) * 2 + (1 + B_rem.sum) = d := by
    simp only [Finset.sum_const_zero, zero_add]; omega
  apply realizable_cast hdim
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx]; simp only [Multiset.card_cons]
    have h1 : p + ∑ i, r4 i + ∑ i, r2 i + (B_rem.card + 1 + C_rem.card) = q := by omega
    have h2 : L.sum - 2 * p + (∑ i, r4 i) * 3 + (∑ i, r2 i) +
        (1 + B_rem.sum - (B_rem.card + 1 + C_rem.card)) = s := by
      have h2p : 2 * p ≤ L.sum := by have := list_sum_ge_two_mul hL2; omega
      have hB2 := multiset_sum_ge_mul_card (s := B_rem) (m := 2) hBrem_2
      have hC2 := multiset_sum_ge_mul_card (s := C_rem) (m := 2) hCrem_2
      omega
    rw [h1, h2]
  · rw [hfy]; simp only [← Multiset.singleton_add]; abel
  · rw [hfz, show L[0]'(by omega) + (u - L[0]'(by omega)) = u by omega]


-- ============================================================================
-- H2 Section 4C: Complete Proof of Branch B1b (d odd, 4 ≤ w, 4 ≤ v < u)
-- ============================================================================

/-- Greedy `{2, 4}`-bucket packer (local `_B` copy so Case B compiles standalone). -/
private lemma pack_24_into_v_buckets_B (v n1 n2 : ℕ) (hv_ev : Even v) (hv4 : 4 ≤ v)
    (hpack : 4 ∣ v ∨ n2 / (v / 4) ≤ n1) :
    ∃ (K : ℕ) (L_b : Fin K → ℕ) (r4_b r2_b : Fin K → ℕ) (rem4 rem2 : ℕ),
      K = (2 * n1 + 4 * n2) / v ∧
      (∀ i : Fin K, (L_b i = 2 ∨ L_b i = 4) ∧ L_b i + r4_b i * 4 + r2_b i * 2 = v) ∧
      (∑ i : Fin K, if L_b i = 4 then 1 else 0) + (∑ i : Fin K, r4_b i) + rem4 = n2 ∧
      (∑ i : Fin K, if L_b i = 2 then 1 else 0) + (∑ i : Fin K, r2_b i) + rem2 = n1 ∧
      4 * rem4 + 2 * rem2 = (2 * n1 + 4 * n2) % v := by
  suffices h : ∀ (K n1 n2 : ℕ), K = (2 * n1 + 4 * n2) / v → (4 ∣ v ∨ n2 / (v / 4) ≤ n1) →
      ∃ (L_b : Fin K → ℕ) (r4_b r2_b : Fin K → ℕ) (rem4 rem2 : ℕ),
        (∀ i : Fin K, (L_b i = 2 ∨ L_b i = 4) ∧ L_b i + r4_b i * 4 + r2_b i * 2 = v) ∧
        (∑ i : Fin K, if L_b i = 4 then 1 else 0) + (∑ i : Fin K, r4_b i) + rem4 = n2 ∧
        (∑ i : Fin K, if L_b i = 2 then 1 else 0) + (∑ i : Fin K, r2_b i) + rem2 = n1 ∧
        4 * rem4 + 2 * rem2 = (2 * n1 + 4 * n2) % v by
    rcases h ((2 * n1 + 4 * n2) / v) n1 n2 rfl hpack with ⟨L_b, r4_b, r2_b, rem4, rem2, h1, h2, h3, h4⟩
    exact ⟨_, L_b, r4_b, r2_b, rem4, rem2, rfl, h1, h2, h3, h4⟩
  intro K; induction K with
  | zero =>
    intro n1 n2 hK _
    have hlt : 2 * n1 + 4 * n2 < v := (Nat.div_eq_zero_iff.mp hK.symm).resolve_left (by omega)
    exact ⟨Fin.elim0, Fin.elim0, Fin.elim0, n2, n1, fun i => Fin.elim0 i, by simp, by simp, by rw [Nat.mod_eq_of_lt hlt]; omega⟩
  | succ K ih =>
    intro n1 n2 hK hpk
    have hsum_ge : v ≤ 2 * n1 + 4 * n2 := by
      by_contra hlt; have : (2 * n1 + 4 * n2) / v = 0 := Nat.div_eq_of_lt (by omega); omega
    set t := v / 4
    have ht1 : 1 ≤ t := by omega
    set c4 := min n2 t
    set c2 := (v - 4 * c4) / 2
    have h4c4_le : 4 * c4 ≤ v := by have : 4 * t ≤ v := (by omega); have : c4 ≤ t := Nat.min_le_right _ _; omega
    have hc42_sum : 4 * c4 + 2 * c2 = v := by
      rcases hv_ev with ⟨rv, hrv⟩; dsimp [c2]; omega
    have hc2_le : c2 ≤ n1 := by
      by_cases hle : t ≤ n2
      · have hc4_eq : c4 = t := Nat.min_eq_right hle
        rcases hpk with h4v | hdiv_le
        · have : 4 * t = v := by rcases h4v with ⟨r, hr⟩; dsimp [t]; omega
          have : c2 = 0 := by dsimp [c2]; omega
          omega
        · have h1 : 1 ≤ n2 / t := Nat.div_pos hle ht1
          have : v - 4 * t ≤ 2 := by dsimp [t]; rcases hv_ev with ⟨rv, hrv⟩; omega
          have : c2 ≤ 1 := by dsimp [c2]; omega
          omega
      · have hc4_eq : c4 = n2 := Nat.min_eq_left (by omega)
        omega
    have hc4_le : c4 ≤ n2 := Nat.min_le_left _ _
    have hpk' : 4 ∣ v ∨ (n2 - c4) / t ≤ n1 - c2 := by
      rcases hpk with h4v | hdiv_le
      · exact Or.inl h4v
      · right
        by_cases hle : t ≤ n2
        · have hc4_eq : c4 = t := Nat.min_eq_right hle
          have hdiv_sub : (n2 - t) / t + 1 = n2 / t := by
            have := Nat.div_eq_sub_div ht1 hle; omega
          have hc2_le1 : c2 ≤ 1 := by dsimp [c2]; rw [hc4_eq]; rcases hv_ev with ⟨rv, hrv⟩; dsimp [t]; omega
          rw [hc4_eq]; omega
        · have hc4_eq : c4 = n2 := Nat.min_eq_left (by omega)
          rw [hc4_eq, Nat.sub_self, Nat.zero_div]; exact Nat.zero_le _
    have hK' : K = (2 * (n1 - c2) + 4 * (n2 - c4)) / v := by
      have h1 : 2 * (n1 - c2) + 4 * (n2 - c4) + v = 2 * n1 + 4 * n2 := by omega
      have h2 : (2 * (n1 - c2) + 4 * (n2 - c4) + v) / v = (2 * (n1 - c2) + 4 * (n2 - c4)) / v + 1 :=
        Nat.add_div_right _ (by omega)
      rw [h1] at h2; omega
    rcases ih (n1 - c2) (n2 - c4) hK' hpk' with ⟨L', r4', r2', rem4, rem2, h1', h2', h3', h4'⟩
    have hmod_eq : (2 * (n1 - c2) + 4 * (n2 - c4)) % v = (2 * n1 + 4 * n2) % v := by
      have h1 : 2 * (n1 - c2) + 4 * (n2 - c4) + v = 2 * n1 + 4 * n2 := by omega
      rw [← h1, Nat.add_mod_right]
    let L0 : ℕ := if 1 ≤ c4 then 4 else 2
    let r40 : ℕ := if 1 ≤ c4 then c4 - 1 else 0
    let r20 : ℕ := if 1 ≤ c4 then c2 else c2 - 1
    let L_b : Fin (K + 1) → ℕ := Fin.cons L0 L'
    let r4_b : Fin (K + 1) → ℕ := Fin.cons r40 r4'
    let r2_b : Fin (K + 1) → ℕ := Fin.cons r20 r2'
    refine ⟨L_b, r4_b, r2_b, rem4, rem2, ?_, ?_, ?_, by rw [h4', hmod_eq]⟩
    · intro i; refine Fin.cases ?_ (fun j => h1' j) i
      simp only [Fin.cons_zero, L_b, r4_b, r2_b, L0, r40, r20]; split_ifs <;> refine ⟨by omega, by omega⟩
    · rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, L_b, r4_b, L0, r40]; split_ifs <;> omega
    · rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, L_b, r2_b, L0, r20]; split_ifs <;> omega

/-- `B1b` `J1_ncC` (`v = 4`, packable: `4 ∣ w ∨ m2 / (w / 4) ≤ m1`):
    packs `[4^m2, 2^m1]` into `K` buckets of sum `w` via `pack_24_into_v_buckets_B`,
    closing `K + 1 ≤ p` via `c2k_eq_list_24_stars_y_leaf1` and `p ≤ K` via
    `c2k_eq_list_24_stars_y_Trem_B`. -/
private lemma h2_B1b_v4_pack {d p q s w u a m1 m2 : ℕ}
    (hp3 : 3 ≤ p) (hpq : p ≤ q) (hd_eq : p + q + s = d)
    (hw_ev : Even w) (hw4 : 4 ≤ w) (hu_odd : Odd u) (hvu : 4 < u)
    (ha3 : 3 ≤ a) (hm1_pos : 1 ≤ m1) (hm2_pos : 1 ≤ m2) (hK_pos : w ≤ 2 * m1 + 4 * m2)
    (hpack : 4 ∣ w ∨ m2 / (w / 4) ≤ m1)
    (hB_sum : 1 + a * w = d) (hC_sum : u + 4 * m2 + 2 * m1 = d)
    (hBC : (a + 1) + (m1 + m2 + 1) = p + q) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = 1 ::ₘ Multiset.replicate a w ∧
      fullCycleType z = u ::ₘ (Multiset.replicate m2 4 + Multiset.replicate m1 2) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have _ := hu_odd; have _ := ha3; have _ := hm1_pos; have _ := hm2_pos
  rcases pack_24_into_v_buckets_B w m1 m2 hw_ev hw4 hpack with
    ⟨K, L_b, r4_b, r2_b, rem4, rem2, hK_eq, hL_b, h4_eq, h2_eq, hrem_eq⟩
  have hK1 : 1 ≤ K := by rw [hK_eq]; exact Nat.div_pos hK_pos (by omega)
  have hdiv_mod : K * w + (4 * rem4 + 2 * rem2) = 2 * m1 + 4 * m2 := by
    rw [hK_eq, hrem_eq, mul_comm]; exact Nat.div_add_mod (2 * m1 + 4 * m2) w
  have hrem_lt : 4 * rem4 + 2 * rem2 < w := by rw [hrem_eq]; exact Nat.mod_lt _ (by omega)
  have hrem_ev : Even (4 * rem4 + 2 * rem2) := ⟨2 * rem4 + rem2, by ring⟩
  set l0 := w - (4 * rem4 + 2 * rem2)
  have hl0_ge2 : 2 ≤ l0 := by rcases hw_ev with ⟨rw_, hrw⟩; rcases hrem_ev with ⟨rr, hrr⟩; dsimp [l0]; omega
  have hKa : K + 1 ≤ a := by
    have : K * w < a * w := by omega
    have hlt : K < a := by nlinarith only [this, hw4]
    omega
  have hC_rem_u : u = l0 + 1 + (a - K - 1) * w := by
    have : (a - K - 1) * w + w + K * w = a * w := by
      rw [show (a - K - 1) * w + w + K * w = (a - K - 1 + 1 + K) * w by ring, show a - K - 1 + 1 + K = a by omega]
    omega
  have hLb_sum : ∑ i : Fin K, L_b i + (∑ i : Fin K, r4_b i) * 4 + (∑ i : Fin K, r2_b i) * 2 = K * w := by
    have h1 : ∑ i : Fin K, (L_b i + r4_b i * 4 + r2_b i * 2) = K * w := by
      calc ∑ i : Fin K, (L_b i + r4_b i * 4 + r2_b i * 2) = ∑ _i : Fin K, w := Finset.sum_congr rfl (fun i _ => (hL_b i).2)
        _ = K * w := by simp
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul] at h1; exact h1
  have hLb_cnt : (∑ i : Fin K, if L_b i = 4 then 1 else 0) + (∑ i : Fin K, if L_b i = 2 then 1 else 0) = K := by
    rw [← Finset.sum_add_distrib]
    calc ∑ i : Fin K, ((if L_b i = 4 then 1 else 0) + (if L_b i = 2 then 1 else 0)) = ∑ _i : Fin K, 1 :=
          Finset.sum_congr rfl (fun i _ => by rcases (hL_b i).1 with h | h <;> simp [h])
      _ = K := by simp
  have hLb_ms : Multiset.ofList (List.ofFn L_b) =
      Multiset.replicate (∑ i : Fin K, if L_b i = 4 then 1 else 0) 4 +
      Multiset.replicate (∑ i : Fin K, if L_b i = 2 then 1 else 0) 2 := by
    have hcoe : Multiset.ofList (List.ofFn L_b) = (Finset.univ : Finset (Fin K)).val.map L_b := by
      rw [List.ofFn_eq_map]; rfl
    rw [hcoe]
    ext x
    rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate, Multiset.count_map]
    by_cases hx4 : x = 4
    · subst hx4
      simp only [↓reduceIte, show (2 : ℕ) ≠ 4 by omega, add_zero]
      change (Finset.univ.filter (fun i : Fin K => 4 = L_b i)).card = ∑ i : Fin K, if L_b i = 4 then 1 else 0
      rw [Finset.card_filter]; exact Finset.sum_congr rfl (fun i _ => by simp [eq_comm])
    · by_cases hx2 : x = 2
      · subst hx2
        simp only [↓reduceIte, show (4 : ℕ) ≠ 2 by omega, zero_add]
        change (Finset.univ.filter (fun i : Fin K => 2 = L_b i)).card = ∑ i : Fin K, if L_b i = 2 then 1 else 0
        rw [Finset.card_filter]; exact Finset.sum_congr rfl (fun i _ => by simp [eq_comm])
      · simp only [Ne.symm hx4, Ne.symm hx2, ↓reduceIte, add_zero]
        rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
        intro i _ h; rcases (hL_b i).1 with h2 | h4 <;> omega
  by_cases hKp : K + 1 ≤ p
  · set L : List ℕ := l0 :: List.ofFn L_b
    have hLlen : L.length = K + 1 := by simp [L]
    have hL2 : ∀ x ∈ L, 2 ≤ x := fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hl0_ge2
      · rcases List.mem_ofFn.mp hx' with ⟨i, rfl⟩; rcases (hL_b i).1 with h | h <;> omega
    let r4 : Fin L.length → ℕ := fun i => if h : i.val = 0 then rem4 else r4_b ⟨i.val - 1, by omega⟩
    let r2 : Fin L.length → ℕ := fun i => if h : i.val = 0 then rem2 else r2_b ⟨i.val - 1, by omega⟩
    let rb : Fin L.length → ℕ := fun i => if i.val = 0 then a - K - 1 else 0
    have hsr4 : ∑ i : Fin L.length, r4 i = rem4 + ∑ j : Fin K, r4_b j := by
      let e : Fin (K + 1) ≃ Fin L.length := finCongr hLlen.symm
      rw [← Equiv.sum_comp e, Fin.sum_univ_succ]; simp [e, r4]
    have hsr2 : ∑ i : Fin L.length, r2 i = rem2 + ∑ j : Fin K, r2_b j := by
      let e : Fin (K + 1) ≃ Fin L.length := finCongr hLlen.symm
      rw [← Equiv.sum_comp e, Fin.sum_univ_succ]; simp [e, r2]
    have hsrb : ∑ i : Fin L.length, rb i = a - K - 1 := by
      let e : Fin (K + 1) ≃ Fin L.length := finCongr hLlen.symm
      rw [← Equiv.sum_comp e, Fin.sum_univ_succ]; simp [e, rb]
    have hLsum : L.sum = l0 + ∑ j : Fin K, L_b j := by simp [L, List.sum_ofFn]
    rcases c2k_eq_list_24_stars_y_leaf1 (w := w) L (by omega) (by omega) hpq hd_eq hL2 (by omega) r4 r2 rb
      (by rw [hLsum, hsr4, hsr2, hsrb]
          have : (a - K - 1) * w + w + K * w = a * w := by
            rw [show (a - K - 1) * w + w + K * w = (a - K - 1 + 1 + K) * w by ring, show a - K - 1 + 1 + K = a by omega]
          omega)
      (by rw [hsr4, hsr2, hsrb, hLlen]; omega) with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
    · rw [hfy, hsrb]; congr 1
      have hfn : List.ofFn (fun i : Fin L.length => L[i.val] + r4 i * 4 + r2 i * 2) = List.replicate (K + 1) w := by
        apply List.ext_getElem; simp [hLlen]
        intro i hi _
        simp only [List.getElem_ofFn, List.getElem_replicate, r4, r2]
        cases i with
        | zero => simp [L, l0]; omega
        | succ j =>
          have hj : j < K := by simp [hLlen] at hi; omega
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, List.getElem_cons_succ, List.getElem_ofFn, L, Nat.add_sub_cancel]
          exact (hL_b ⟨j, hj⟩).2
      rw [hfn]; change Multiset.replicate (K + 1) w + Multiset.replicate (a - K - 1) w = Multiset.replicate a w
      rw [← Multiset.replicate_add]; congr 1; omega
    · rw [hfz, hsr4, hsr2]
      have hfn : List.ofFn (fun i : Fin L.length => (if i.val = 0 then L[i.val] + 1 else L[i.val]) + rb i * w) =
          u :: List.ofFn L_b := by
        apply List.ext_getElem; simp [hLlen]
        intro i hi _
        simp only [List.getElem_ofFn, rb]
        cases i with
        | zero => simp only [↓reduceIte, List.getElem_cons_zero, L]; omega
        | succ j => simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_mul, add_zero, List.getElem_cons_succ, List.getElem_ofFn, L]
      rw [hfn, ← Multiset.cons_coe, hLb_ms, Multiset.cons_add, Multiset.cons_add]; congr 1
      calc (Multiset.replicate (∑ i : Fin K, if L_b i = 4 then 1 else 0) 4 +
            Multiset.replicate (∑ i : Fin K, if L_b i = 2 then 1 else 0) 2) +
            Multiset.replicate (rem4 + ∑ j : Fin K, r4_b j) 4 +
            Multiset.replicate (rem2 + ∑ j : Fin K, r2_b j) 2
          = (Multiset.replicate (∑ i : Fin K, if L_b i = 4 then 1 else 0) 4 +
             Multiset.replicate (rem4 + ∑ j : Fin K, r4_b j) 4) +
            (Multiset.replicate (∑ i : Fin K, if L_b i = 2 then 1 else 0) 2 +
             Multiset.replicate (rem2 + ∑ j : Fin K, r2_b j) 2) := by abel
        _ = Multiset.replicate m2 4 + Multiset.replicate m1 2 := by
            rw [← Multiset.replicate_add, ← Multiset.replicate_add]; congr 2 <;> omega
  · have hpK : p ≤ K := by omega
    set L_p : List ℕ := l0 :: List.ofFn (fun j : Fin (p - 1) => L_b ⟨j.val, by omega⟩)
    have hLplen : L_p.length = p := by simp [L_p]; omega
    have hLp2 : ∀ x ∈ L_p, 2 ≤ x := fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hl0_ge2
      · rcases List.mem_ofFn.mp hx' with ⟨j, rfl⟩; rcases (hL_b ⟨j.val, by omega⟩).1 with h | h <;> omega
    let r4 : Fin L_p.length → ℕ := fun i => if h : i.val = 0 then rem4 else r4_b ⟨i.val - 1, by omega⟩
    let r2 : Fin L_p.length → ℕ := fun i => if h : i.val = 0 then rem2 else r2_b ⟨i.val - 1, by omega⟩
    have hsr4 : ∑ i : Fin L_p.length, r4 i = rem4 + ∑ j : Fin (p - 1), r4_b ⟨j.val, by omega⟩ := by
      let e : Fin ((p - 1) + 1) ≃ Fin L_p.length := finCongr (by omega)
      rw [← Equiv.sum_comp e, Fin.sum_univ_succ]; simp [e, r4]
    have hsr2 : ∑ i : Fin L_p.length, r2 i = rem2 + ∑ j : Fin (p - 1), r2_b ⟨j.val, by omega⟩ := by
      let e : Fin ((p - 1) + 1) ≃ Fin L_p.length := finCongr (by omega)
      rw [← Equiv.sum_comp e, Fin.sum_univ_succ]; simp [e, r2]
    set B_rem := Multiset.replicate (a - p) w
    set rem_c4 := (∑ j : Fin (K - (p - 1)), if L_b ⟨p - 1 + j.val, by omega⟩ = 4 then 1 else 0) +
      ∑ j : Fin (K - (p - 1)), r4_b ⟨p - 1 + j.val, by omega⟩
    set rem_c2 := (∑ j : Fin (K - (p - 1)), if L_b ⟨p - 1 + j.val, by omega⟩ = 2 then 1 else 0) +
      ∑ j : Fin (K - (p - 1)), r2_b ⟨p - 1 + j.val, by omega⟩
    set C_rem := Multiset.replicate rem_c4 4 + Multiset.replicate rem_c2 2
    have hsplit_sum : ∀ f : Fin K → ℕ,
        (∑ j : Fin (p - 1), f ⟨j.val, by omega⟩) + (∑ j : Fin (K - (p - 1)), f ⟨p - 1 + j.val, by omega⟩) =
        ∑ i : Fin K, f i := fun f => by
      let e : Fin ((p - 1) + (K - (p - 1))) ≃ Fin K := finCongr (by omega)
      rw [← Equiv.sum_comp e, Fin.sum_univ_add]; rfl
    have hpref_sum : L_p.sum + (∑ i, r4 i) * 4 + (∑ i, r2 i) * 2 = p * w := by
      have h1 : ∑ j : Fin (p - 1), (L_b ⟨j.val, by omega⟩ + r4_b ⟨j.val, by omega⟩ * 4 + r2_b ⟨j.val, by omega⟩ * 2) = (p - 1) * w := by
        calc _ = ∑ _j : Fin (p - 1), w := Finset.sum_congr rfl (fun j _ => (hL_b ⟨j.val, by omega⟩).2)
          _ = (p - 1) * w := by simp
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul] at h1
      have hLp_s : L_p.sum = l0 + ∑ j : Fin (p - 1), L_b ⟨j.val, by omega⟩ := by simp [L_p, List.sum_ofFn]
      rw [hLp_s, hsr4, hsr2]
      have : w + (p - 1) * w = p * w := by rw [show w + (p - 1) * w = (1 + (p - 1)) * w by ring, show 1 + (p - 1) = p by omega]
      omega
    have hCrem_sum : C_rem.sum = (K - (p - 1)) * w := by
      have h1 : ∑ j : Fin (K - (p - 1)), (L_b ⟨p - 1 + j.val, by omega⟩ + r4_b ⟨p - 1 + j.val, by omega⟩ * 4 + r2_b ⟨p - 1 + j.val, by omega⟩ * 2) =
          (K - (p - 1)) * w := by
        calc _ = ∑ _j : Fin (K - (p - 1)), w := Finset.sum_congr rfl (fun j _ => (hL_b ⟨p - 1 + j.val, by omega⟩).2)
          _ = (K - (p - 1)) * w := by simp
      have h2 : ∑ j : Fin (K - (p - 1)), L_b ⟨p - 1 + j.val, by omega⟩ =
          4 * (∑ j : Fin (K - (p - 1)), if L_b ⟨p - 1 + j.val, by omega⟩ = 4 then 1 else 0) +
          2 * (∑ j : Fin (K - (p - 1)), if L_b ⟨p - 1 + j.val, by omega⟩ = 2 then 1 else 0) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun j _ => by rcases (hL_b ⟨p - 1 + j.val, by omega⟩).1 with h | h <;> simp [h])
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul] at h1
      simp only [C_rem, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, rem_c4, rem_c2]; omega
    have hpref_ms : Multiset.ofList (L_p.drop 1) =
        Multiset.replicate (∑ j : Fin (p - 1), if L_b ⟨j.val, by omega⟩ = 4 then 1 else 0) 4 +
        Multiset.replicate (∑ j : Fin (p - 1), if L_b ⟨j.val, by omega⟩ = 2 then 1 else 0) 2 := by
      have hdrop : L_p.drop 1 = List.ofFn (fun j : Fin (p - 1) => L_b ⟨j.val, by omega⟩) := by simp [L_p]
      rw [hdrop, show Multiset.ofList (List.ofFn (fun j : Fin (p - 1) => L_b ⟨j.val, by omega⟩)) =
        (Finset.univ : Finset (Fin (p - 1))).val.map (fun j : Fin (p - 1) => L_b ⟨j.val, by omega⟩) from by rw [List.ofFn_eq_map]; rfl]
      ext x; rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate, Multiset.count_map]
      by_cases hx4 : x = 4
      · subst hx4; simp only [↓reduceIte, show (2 : ℕ) ≠ 4 by omega, add_zero]
        change (Finset.univ.filter (fun j : Fin (p - 1) => 4 = L_b ⟨j.val, by omega⟩)).card = _
        rw [Finset.card_filter]; exact Finset.sum_congr rfl (fun j _ => by simp [eq_comm])
      · by_cases hx2 : x = 2
        · subst hx2; simp only [↓reduceIte, show (4 : ℕ) ≠ 2 by omega, zero_add]
          change (Finset.univ.filter (fun j : Fin (p - 1) => 2 = L_b ⟨j.val, by omega⟩)).card = _
          rw [Finset.card_filter]; exact Finset.sum_congr rfl (fun j _ => by simp [eq_comm])
        · simp only [Ne.symm hx4, Ne.symm hx2, ↓reduceIte, add_zero]
          rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
          intro j _ h; rcases (hL_b ⟨j.val, by omega⟩).1 with h2 | h4 <;> omega
    have h4_sp := hsplit_sum (fun i => if L_b i = 4 then 1 else 0)
    have h2_sp := hsplit_sum (fun i => if L_b i = 2 then 1 else 0)
    have hr4_sp := hsplit_sum r4_b
    have hr2_sp := hsplit_sum r2_b
    have hpref_cnt : (∑ j : Fin (p - 1), if L_b ⟨j.val, by omega⟩ = 4 then 1 else 0) +
        (∑ j : Fin (p - 1), if L_b ⟨j.val, by omega⟩ = 2 then 1 else 0) = p - 1 := by
      rw [← Finset.sum_add_distrib]
      calc _ = ∑ _j : Fin (p - 1), 1 := Finset.sum_congr rfl (fun j _ => by rcases (hL_b ⟨j.val, by omega⟩).1 with h | h <;> simp [h])
        _ = p - 1 := by simp
    rcases c2k_eq_list_24_stars_y_Trem_B (u := u) (B_rem := B_rem) (C_rem := C_rem) L_p hp3 hpq hd_eq hLplen hLp2 r4 r2
      (by simp only [L_p, List.getElem_cons_zero]; omega)
      (fun x hx => by rw [(Multiset.mem_replicate.mp hx).2]; omega)
      (fun y hy => by rcases Multiset.mem_add.mp hy with h | h <;> (have := (Multiset.mem_replicate.mp h).2; omega))
      (by rw [show B_rem.sum = (a - p) * w by simp [B_rem]]
          have : p * w + (a - p) * w = a * w := by rw [← Nat.add_mul, show p + (a - p) = a by omega]
          omega)
      (by rw [show L_p[0]'(by omega) = l0 from rfl]
          have h1 : p * w + (K - (p - 1)) * w = (K + 1) * w := by rw [← Nat.add_mul, show p + (K - (p - 1)) = K + 1 by omega]
          have h2 : (K + 1) * w = w + K * w := by ring
          have hl0_eq : l0 + (4 * rem4 + 2 * rem2) = w := by dsimp only [l0]; omega
          clear * - hpref_sum hCrem_sum h1 h2 hdiv_mod hC_sum hC_rem_u hl0_eq; omega)
      (by simp only [B_rem, C_rem, Multiset.card_add, Multiset.card_replicate, hsr4, hsr2, rem_c4, rem_c2]; omega) with
      ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
    · rw [hfy]; congr 1
      have hfn : List.ofFn (fun i : Fin L_p.length => L_p[i.val] + r4 i * 4 + r2 i * 2) = List.replicate p w := by
        apply List.ext_getElem; simp [hLplen]
        intro i hi _
        simp only [List.getElem_ofFn, List.getElem_replicate, r4, r2]
        cases i with
        | zero => simp [L_p, l0]; omega
        | succ j =>
          have hj : j < K := by simp [hLplen] at hi; omega
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, List.getElem_cons_succ, List.getElem_ofFn, L_p, Nat.add_sub_cancel]
          exact (hL_b ⟨j, hj⟩).2
      rw [hfn]; change Multiset.replicate p w + Multiset.replicate (a - p) w = Multiset.replicate a w
      rw [← Multiset.replicate_add]; congr 1; omega
    · rw [hfz, hpref_ms, hsr4, hsr2]; congr 1
      calc (Multiset.replicate (∑ j : Fin (p - 1), if L_b ⟨j.val, by omega⟩ = 4 then 1 else 0) 4 +
            Multiset.replicate (∑ j : Fin (p - 1), if L_b ⟨j.val, by omega⟩ = 2 then 1 else 0) 2) +
            Multiset.replicate (rem4 + ∑ j : Fin (p - 1), r4_b ⟨j.val, by omega⟩) 4 +
            Multiset.replicate (rem2 + ∑ j : Fin (p - 1), r2_b ⟨j.val, by omega⟩) 2 +
            (Multiset.replicate rem_c4 4 + Multiset.replicate rem_c2 2)
          = (Multiset.replicate (∑ j : Fin (p - 1), if L_b ⟨j.val, by omega⟩ = 4 then 1 else 0) 4 +
             Multiset.replicate (rem4 + ∑ j : Fin (p - 1), r4_b ⟨j.val, by omega⟩) 4 +
             Multiset.replicate rem_c4 4) +
            (Multiset.replicate (∑ j : Fin (p - 1), if L_b ⟨j.val, by omega⟩ = 2 then 1 else 0) 2 +
             Multiset.replicate (rem2 + ∑ j : Fin (p - 1), r2_b ⟨j.val, by omega⟩) 2 +
             Multiset.replicate rem_c2 2) := by abel
        _ = Multiset.replicate m2 4 + Multiset.replicate m1 2 := by
            rw [← Multiset.replicate_add, ← Multiset.replicate_add, ← Multiset.replicate_add, ← Multiset.replicate_add]
            congr 2 <;> (dsimp [rem_c4, rem_c2]; omega)

-- `B1b` `J1_ncC` (`Bno1 = [w^a]`, `Ceven ⊆ {v, v - 2}` non-constant, `hac`-free):
-- splits on `v ∉ Cp1 ∧ w ∣ (v - 2)`, `v ∉ Cp1 ∧ (v - 2) ∣ w`, `v = 4`, and `6 ≤ v`.

/-- Helper for `h2_B1b_J1_ncC_v4`: Case 4 jump (`u = 5`, `v = 4`). -/
private lemma h2_B1b_J1_ncC_v4_jump {d p q s w u a m1 m2 k : ℕ} {Cp1 : Multiset ℕ}
    (hp3 : 3 ≤ p) (hpq : p ≤ q) (hd_eq : p + q + s = d)
    (hw_ev : Even w) (hw6 : 6 ≤ w) (hvu : 4 < u)
    (ha3 : 3 ≤ a) (hm1_pos : 1 ≤ m1) (hm2_ge2 : 2 ≤ m2)
    (hCev_rep : (4 ::ₘ Cp1) = Multiset.replicate m2 4 + Multiset.replicate m1 2)
    (hB_sum : 1 + a * w = d) (hC_sum : u + 4 + Cp1.sum = d)
    (hBC : (a + 1) + (Cp1.card + 2) = p + q)
    (hk_lo : max 0 (p - 2 - (List.replicate m1 2 ++ List.replicate m2 4).length) ≤ k)
    (_hk_hi : k ≤ min (List.replicate (a - 1) w).length (p - 2))
    (hjump : ∃ (hk_lt : k < min (List.replicate (a - 1) w).length (p - 2)) (hkc_pos : 1 ≤ p - 2 - k),
      (Odd w ∧ (List.replicate (a - 1) w)[k]'(lt_of_lt_of_le hk_lt (Nat.min_le_left _ _)) = w - 1 ∧
        (List.replicate m1 2 ++ List.replicate m2 4)[p - 2 - k - 1]'(by omega) = u ∧
        w + ((List.replicate (a - 1) w).take k).sum + u = (u - 1) + ((List.replicate m1 2 ++ List.replicate m2 4).take (p - 2 - k)).sum) ∨
      (Odd u ∧ (List.replicate (a - 1) w)[k]'(lt_of_lt_of_le hk_lt (Nat.min_le_left _ _)) = w ∧
        (List.replicate m1 2 ++ List.replicate m2 4)[p - 2 - k - 1]'(by omega) = u - 1 ∧
        w + ((List.replicate (a - 1) w).take k).sum + (u - 1) = (u - 1) + ((List.replicate m1 2 ++ List.replicate m2 4).take (p - 2 - k)).sum)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = 1 ::ₘ w ::ₘ Multiset.replicate (a - 1) w ∧
      fullCycleType z = u ::ₘ 4 ::ₘ Cp1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have _ := hm2_ge2
  set c := Cp1.card + 1; set Ceven := 4 ::ₘ Cp1
  have hm12_c : m1 + m2 = c := by have := congrArg Multiset.card hCev_rep; simp [Ceven] at this; omega
  have hCev_ev : ∀ y ∈ Ceven, Even y ∧ 2 ≤ y ∧ y ≤ 4 := fun y hy => by
    rw [hCev_rep] at hy; rcases Multiset.mem_add.mp hy with h | h <;> rw [(Multiset.mem_replicate.mp h).2]
    · exact ⟨by decide, by omega, le_rfl⟩
    · exact ⟨by decide, le_rfl, by omega⟩
  set Blist := List.replicate (a - 1) w
  set Clist := List.replicate m1 2 ++ List.replicate m2 4
  set kc := p - 2 - k
  have hCl_coe : (Clist : Multiset ℕ) = Ceven := by
    rw [show Ceven = Multiset.replicate m2 4 + Multiset.replicate m1 2 from hCev_rep]
    dsimp only [Clist]; rw [← Multiset.coe_add, add_comm]; rfl
  have hCl_len : Clist.length = c := by simp [Clist]; omega
  have hB_sum' : 1 + w + Blist.sum = d := by
    simp only [Blist, List.sum_replicate, smul_eq_mul]
    have : w + (a - 1) * w = a * w := by rw [show w + (a - 1) * w = (1 + (a - 1)) * w by ring, show 1 + (a - 1) = a by omega]
    omega
  have hBsp : Multiset.replicate (a - 1) w = ((Blist.take k : List ℕ) : Multiset ℕ) + ((Blist.drop k : List ℕ) : Multiset ℕ) := by
    rw [Multiset.coe_add, List.take_append_drop]; rfl
  have hCsp : Ceven = ((Clist.take kc : List ℕ) : Multiset ℕ) + ((Clist.drop kc : List ℕ) : Multiset ℕ) := by
    rw [← hCl_coe, Multiset.coe_add, List.take_append_drop]
  have hB2_rep : ((Blist.drop k : List ℕ) : Multiset ℕ) = Multiset.replicate (a - 1 - k) w := by simp [Blist]; rfl
  have hC2_desc : ((Clist.drop kc : List ℕ) : Multiset ℕ) =
      Multiset.replicate (m1 - kc) 2 + Multiset.replicate (m2 - (kc - m1)) 4 := by
    simp only [Clist, List.drop_append, List.length_replicate, List.drop_replicate, ← Multiset.coe_add]; rfl
  have hB12 : ((Blist.take k : List ℕ) : Multiset ℕ).sum + (a - 1 - k) * w = (a - 1) * w := by
    have := congrArg Multiset.sum hBsp; simp only [hB2_rep, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
  have hC12 : ((Clist.take kc : List ℕ) : Multiset ℕ).sum + ((Clist.drop kc : List ℕ) : Multiset ℕ).sum = Ceven.sum := by
    have := congrArg Multiset.sum hCsp; rw [Multiset.sum_add] at this; omega
  have ha_w : w + (a - 1) * w = a * w := by rw [show w + (a - 1) * w = (1 + (a - 1)) * w by ring, show 1 + (a - 1) = a by omega]
  rcases hjump with ⟨hk_lt, hkc_pos, ⟨hw_odd, _, _, _⟩ | ⟨_, hxk, hyc, hAvB⟩⟩
  · rcases hw_ev with ⟨rw_, hrw⟩; rcases hw_odd with ⟨rw', hrw'⟩; omega
  · have hk_lt_am1 : k < a - 1 ∧ k < p - 2 := by simp [Blist] at hk_lt; omega
    have hkc_le_c : kc ≤ c := by simp [Clist] at hk_lo; omega
    have hkc_pos' : 1 ≤ kc := hkc_pos
    have hyc' : Clist[kc - 1]'(by omega) = u - 1 := hyc
    have hAvB' : w + (Blist.take k).sum + (u - 1) = (u - 1) + (Clist.take kc).sum := hAvB
    have hu_eq : u = 5 := by
      have h1 : Clist[kc - 1]'(by omega) ≤ 4 := (hCev_ev _ (hCl_coe ▸ Multiset.mem_coe.mpr (List.getElem_mem _))).2.2
      omega
    have hm1_lt_kc : m1 < kc := by
      by_contra hle
      have h1 : Clist[kc - 1]'(by omega) = 2 := by
        simp only [Clist]; rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
      omega
    have h2_in_C1 : 2 ∈ ((Clist.take kc : List ℕ) : Multiset ℕ) := by
      have hget : (Clist.take kc)[0]'(by simp [hCl_len]; omega) = 2 := by
        rw [List.getElem_take]; simp only [Clist]; rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
      exact Multiset.mem_coe.mpr (hget ▸ List.getElem_mem _)
    have hC2_c1 : 1 ≤ ((Clist.drop kc : List ℕ) : Multiset ℕ).card := by
      have hB2_ge6 : 6 ≤ (a - 1 - k) * w := by have : w ≤ (a - 1 - k) * w := Nat.le_mul_of_pos_left w (by omega); omega
      have hC2_s : ((Clist.drop kc : List ℕ) : Multiset ℕ).sum + 4 = (a - 1 - k) * w := by
        simp only [Multiset.sum_coe, Ceven, Multiset.sum_cons] at hB12 hC12 ⊢
        clear * - hB12 hC12 ha_w hB_sum hC_sum hAvB' hu_eq; omega
      by_contra h0
      have hC2_nil : ((Clist.drop kc : List ℕ) : Multiset ℕ) = 0 := Multiset.card_eq_zero.mp (by omega)
      rw [hC2_nil] at hC2_s; simp at hC2_s; omega
    set B1' : Multiset ℕ := Multiset.replicate (k + 1) w
    set B2' : Multiset ℕ := Multiset.replicate (a - 2 - k) w
    set C1' : Multiset ℕ := ((Clist.take kc : List ℕ) : Multiset ℕ).erase 2
    set C2' : Multiset ℕ := 2 ::ₘ ((Clist.drop kc : List ℕ) : Multiset ℕ)
    have hBsp' : Multiset.replicate (a - 1) w = B1' + B2' := by
      change Multiset.replicate (a - 1) w = Multiset.replicate (k + 1) w + Multiset.replicate (a - 2 - k) w
      rw [← Multiset.replicate_add, show k + 1 + (a - 2 - k) = a - 1 by omega]
    have hCsp' : Ceven = C1' + C2' := by
      rw [hCsp]; have := Multiset.cons_erase h2_in_C1
      conv_lhs => rw [← this]
      simp only [C1', C2', ← Multiset.singleton_add]; abel
    have hk_le_am1 : k ≤ a - 1 := by omega
    have hB1_eq : ((Blist.take k : List ℕ) : Multiset ℕ).sum = k * w := by
      simp [Blist, Nat.min_eq_left hk_le_am1]
    have hC1'c : C1'.card = kc - 1 := by
      have h1 := Multiset.card_erase_add_one h2_in_C1
      simp only [Multiset.coe_card, List.length_take, hCl_len, Nat.min_eq_left hkc_le_c] at h1
      dsimp only [C1']; omega
    have hC1's : 2 + C1'.sum = ((Clist.take kc : List ℕ) : Multiset ℕ).sum := Multiset.sum_erase h2_in_C1
    have hC2's : C2'.sum = 4 * (c - kc) + 2 := by
      have h1 : ((Clist.drop kc : List ℕ) : Multiset ℕ) = Multiset.replicate (c - kc) 4 := by
        rw [hC2_desc, show m1 - kc = 0 by omega, Multiset.replicate_zero, zero_add]; congr 1; omega
      simp only [C2', Multiset.sum_cons, h1, Multiset.sum_replicate, smul_eq_mul]; omega
    have hB2'_sum : (a - 2 - k) * w + (w - 2) = C2'.sum := by
      have h1 : (a - 2 - k) * w + w = (a - 1 - k) * w := by
        rw [show (a - 2 - k) * w + w = (a - 2 - k + 1) * w by ring, show a - 2 - k + 1 = a - 1 - k by omega]
      simp only [C2', Multiset.sum_cons, Multiset.sum_coe, Ceven] at hB12 hC12 ⊢
      clear * - h1 hB12 hC12 ha_w hB_sum hC_sum hAvB' hu_eq hw6; omega
    refine glue_2edge_explicit_gt (w := w) (v := u) (B1 := B1') (B2 := B2') (C1 := C1') (C2 := C2')
      hp3 (by omega) hd_eq (by omega) (by omega)
      (fun x hx => by rw [(Multiset.mem_replicate.mp hx).2]; exact ⟨by omega, le_rfl⟩)
      (fun y hy => ⟨(hCev_ev y hy).2.1, le_trans (hCev_ev y hy).2.2 (le_of_lt hvu)⟩)
      (by simpa [Blist, smul_eq_mul] using hB_sum') (by simp only [Ceven, Multiset.sum_cons]; omega) (by simp [Ceven]; omega)
      hBsp' hCsp' (by simp only [B1', Multiset.card_replicate, hC1'c]; dsimp only [kc]; clear * - hk_lt_am1 hkc_pos'; omega) Multiset.cons_ne_zero
      (by have h2c1 := multiset_sum_ge_mul_card (s := C1') (m := 2) (fun y hy => (hCev_ev y (hCsp' ▸ Multiset.mem_add.mpr (Or.inl hy))).2.1)
          simp only [Multiset.sum_coe] at hB1_eq hC1's; rw [hB1_eq] at hAvB'
          have : 6 * k ≤ k * w := by nlinarith only [hw6]
          dsimp only [kc] at hC1'c; clear * - h2c1 hC1'c hC1's hAvB' this hu_eq hw6 hp3 hk_lt_am1 hkc_pos'; omega)
      (by have h6b : 6 * (a - 2 - k) ≤ (a - 2 - k) * w := by nlinarith only [hw6]
          have hC12' : C1'.sum + C2'.sum = Ceven.sum := by have := congrArg Multiset.sum hCsp'; rw [Multiset.sum_add] at this; omega
          simp only [Ceven, Multiset.sum_cons] at hC12'
          dsimp only [c, kc] at hC2's hBC; clear * - h6b hC12' hC2's hB2'_sum hC_sum hBC hk_lt_am1 hkc_le_c hu_eq hw6 ha3; omega)
      (by simp only [B1', Multiset.sum_replicate, smul_eq_mul]; simp only [Multiset.sum_coe] at hB1_eq hC1's; rw [hB1_eq] at hAvB'
          have hkw : (k + 1) * w = k * w + w := by ring
          clear * - hkw hAvB' hC1's hu_eq; omega)
      (by simp only [B1', Multiset.sum_replicate, smul_eq_mul]; simp only [Multiset.sum_coe] at hB1_eq hC1's; rw [hB1_eq] at hAvB'
          have hkw : (k + 1) * w = k * w + w := by ring
          clear * - hkw hAvB' hC1's hu_eq hw6; omega) ?_
    set res := w - ((u - 1) + C1'.sum - 1 - B1'.sum) - 1
    set g := ((res ::ₘ B2') + C2').gcd
    have hg2 : g ≤ 2 := Nat.le_of_dvd (by omega) (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _))))
    have h6b : 6 * (a - 2 - k) ≤ (a - 2 - k) * w := by nlinarith only [hw6]
    have hC12' : C1'.sum + C2'.sum = Ceven.sum := by have := congrArg Multiset.sum hCsp'; rw [Multiset.sum_add] at this; omega
    have hd2_eq : d - ((u - 1) + C1'.sum) - 1 = C2'.sum := by simp only [Ceven, Multiset.sum_cons] at hC12'; clear * - hC12' hC_sum hu_eq; omega
    have h2q : 2 * (q - 1) ≤ C2'.sum := by
      dsimp only [c, kc] at hC2's hkc_le_c; clear * - h6b hB2'_sum hC2's hBC hk_lt_am1 hkc_le_c ha3 hw6; omega
    rw [hd2_eq]; nlinarith only [hg2, h2q]

/-- Helper for `h2_B1b_J1_ncC`: Branch 3 (`v = 4`). -/
private lemma h2_B1b_J1_ncC_v4 {d p q s w u a kj : ℕ} {Cp1 : Multiset ℕ}
    (hp3 : 3 ≤ p) (hpq : p ≤ q) (hd_eq : p + q + s = d)
    (hw_ev : Even w) (hw4 : 4 ≤ w) (hu_odd : Odd u) (hvu : 4 < u)
    (ha3 : 3 ≤ a) (hc3 : 3 ≤ Cp1.card + 1)
    (hCp_sub : ∀ y ∈ Cp1, y = 4 ∨ y = 2) (hvm2_mem : 2 ∈ Cp1) (hv_in : 4 ∈ Cp1)
    (hB_sum : 1 + a * w = d) (hC_sum : u + 4 + Cp1.sum = d)
    (hBC : (a + 1) + (Cp1.card + 2) = p + q)
    (_hkj_lt : kj < a - 1) (hj_eq : (kj + 1) * w = minSum (Cp1.sort (· ≤ ·)) (p - 2 - kj)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = 1 ::ₘ Multiset.replicate a w ∧
      fullCycleType z = u ::ₘ 4 ::ₘ Cp1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set c := Cp1.card + 1; set v := 4; set m := 2; set Ceven := 4 ::ₘ Cp1
  have hv_ev : Even v := by decide
  have hv4 : 4 ≤ v := le_rfl
  have hv4_eq : v = 4 := rfl
  have hm_eq2 : m = 2 := rfl
  set Lc := Cp1.sort (· ≤ ·); set kcj := p - 2 - kj
  have hLc_coe : (Lc : Multiset ℕ) = Cp1 := Multiset.sort_eq Cp1 (· ≤ ·)
  have hrep_b : (Multiset.replicate (a - 1) w).sort (· ≤ ·) = List.replicate (a - 1) w := by
    apply List.eq_replicate_iff.mpr; refine ⟨by simp, fun x hx => (Multiset.mem_replicate.mp ((Multiset.mem_sort (· ≤ ·)).mp hx)).2⟩
  have hlist_ev_s : ∀ L : List ℕ, (∀ x ∈ L, Even x) → Even L.sum := fun L => by
    induction L with
    | nil => intro _; exact ⟨0, rfl⟩
    | cons a t ih => intro h; rw [List.sum_cons]; exact (h a (by simp)).add (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))
  have hCp_ev : ∀ y ∈ Cp1, Even y ∧ 2 ≤ y ∧ y ≤ 4 := fun y hy => by
    rcases hCp_sub y hy with rfl | rfl; exact ⟨by decide, by omega, le_rfl⟩; exact ⟨by decide, le_rfl, by omega⟩
  have hCev_ev : ∀ y ∈ Ceven, Even y ∧ 2 ≤ y ∧ y ≤ 4 := fun y hy => by
    rcases Multiset.mem_cons.mp hy with rfl | hy'; exact ⟨by decide, by omega, le_rfl⟩; exact hCp_ev y hy'
  have hCev_sub : ∀ y ∈ Ceven, y = 4 ∨ y = 2 := fun y hy => by
    rcases Multiset.mem_cons.mp hy with rfl | hy'; exact Or.inl rfl; exact hCp_sub y hy' 
  set m1 := Ceven.count 2; set m2 := Ceven.count 4
  have hm1_pos : 1 ≤ m1 := Multiset.count_pos.mpr (Multiset.mem_cons_of_mem (hm_eq2 ▸ hvm2_mem))
  have hm2_ge2 : 2 ≤ m2 := by
    have h1 : Ceven.count 4 = Cp1.count 4 + 1 := by simp [Ceven]
    have h2 : 1 ≤ Cp1.count 4 := Multiset.count_pos.mpr (hv4_eq ▸ hv_in)
    omega
  have hCev_rep : Ceven = Multiset.replicate m2 4 + Multiset.replicate m1 2 := by
    ext y; rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
    by_cases h4 : y = 4
    · subst h4; simp [m2]
    · by_cases h2 : y = 2
      · subst h2; simp [m1]
      · simp [Ne.symm h4, Ne.symm h2]
        exact fun hy => by rcases hCev_sub y hy with h | h <;> omega
  have hm12_c : m1 + m2 = c := by have := congrArg Multiset.card hCev_rep; simp [Ceven] at this; omega
  have hm12_s : 4 * m2 + 2 * m1 = v + Cp1.sum := by have := congrArg Multiset.sum hCev_rep; simp [Ceven] at this; omega
  have hK_pos : w ≤ 2 * m1 + 4 * m2 := by
    have h1 : w ≤ (kj + 1) * w := Nat.le_mul_of_pos_left w (by omega)
    have h2 : minSum Lc kcj ≤ Lc.sum := by
      unfold minSum; have := List.sum_append (l₁ := Lc.take kcj) (l₂ := Lc.drop kcj)
      rw [List.take_append_drop] at this; omega
    have h3 : Lc.sum = Cp1.sum := by rw [← Multiset.sum_coe, hLc_coe]
    omega
  by_cases hpack : 4 ∣ w ∨ m2 / (w / 4) ≤ m1
  · rw [hCev_rep]
    exact h2_B1b_v4_pack hp3 hpq hd_eq hw_ev hw4 hu_odd (by omega) ha3 hm1_pos (by omega) hK_pos hpack
      hB_sum (by omega) (by omega)
  · have hw_ndiv4 : ¬ (4 ∣ w) := fun h => hpack (Or.inl h)
    have hm1_lt_m2 : m1 < m2 := by
      have h1 : m1 < m2 / (w / 4) := by push Not at hpack; exact hpack.2
      have h2 : m2 / (w / 4) ≤ m2 := Nat.div_le_self _ _
      omega
    have hw6 : 6 ≤ w := by
      rcases hw_ev with ⟨rw_, hrw⟩; by_contra hlt
      have hw4' : w = 4 := by omega
      exact hw_ndiv4 (hw4' ▸ dvd_rfl)
    set Blist := List.replicate (a - 1) w
    set Clist := List.replicate m1 2 ++ List.replicate m2 4
    have hB_cons : Multiset.replicate a w = w ::ₘ Multiset.replicate (a - 1) w := by
      rw [← Multiset.replicate_succ, show a - 1 + 1 = a by omega]
    have hCl_coe : (Clist : Multiset ℕ) = Ceven := by
      rw [hCev_rep]; dsimp only [Clist]; rw [← Multiset.coe_add, add_comm]; rfl
    have hCl_len : Clist.length = c := by simp [Clist]; omega
    have hB_sum' : 1 + w + Blist.sum = d := by
      simp only [Blist, List.sum_replicate, smul_eq_mul]
      have : w + (a - 1) * w = a * w := by rw [show w + (a - 1) * w = (1 + (a - 1)) * w by ring, show 1 + (a - 1) = a by omega]
      omega
    have hC_sum' : u + Clist.sum = d := by rw [← Multiset.sum_coe, hCl_coe]; simp [Ceven]; omega
    rcases odd_anchor_find_crossing (d := d) (f1 := p) (f2 := q) (w_anc := w) (v_anc := u) Blist Clist
      hp3 (by omega) hw4 (by omega) (Or.inr ⟨hw_ev, hu_odd⟩)
      (fun x hx => by rw [(List.mem_replicate.mp hx).2]; exact ⟨hw_ev, by omega, le_rfl⟩)
      (fun y hy => ⟨(hCev_ev y (hCl_coe ▸ Multiset.mem_coe.mpr hy)).1, (hCev_ev y (hCl_coe ▸ Multiset.mem_coe.mpr hy)).2.1,
        le_trans (hCev_ev y (hCl_coe ▸ Multiset.mem_coe.mpr hy)).2.2 (le_of_lt hvu)⟩)
      hB_sum' hC_sum' (by simp [Blist, hCl_len, c]; omega) with ⟨k, hk_lo, hk_hi, hcase⟩
    dsimp only at hcase
    set kc := p - 2 - k
    have hk_le_am1 : k ≤ a - 1 ∧ k ≤ p - 2 := by simp [Blist] at hk_hi; omega
    have hkc_le_c : kc ≤ c := by simp [hCl_len] at hk_lo; dsimp only [kc]; omega
    have hBsp : Multiset.replicate (a - 1) w = ((Blist.take k : List ℕ) : Multiset ℕ) + ((Blist.drop k : List ℕ) : Multiset ℕ) := by
      rw [Multiset.coe_add, List.take_append_drop]; rfl
    have hCsp : Ceven = ((Clist.take kc : List ℕ) : Multiset ℕ) + ((Clist.drop kc : List ℕ) : Multiset ℕ) := by
      rw [← hCl_coe, Multiset.coe_add, List.take_append_drop]
    have hB2_rep : ((Blist.drop k : List ℕ) : Multiset ℕ) = Multiset.replicate (a - 1 - k) w := by simp [Blist]; rfl
    have hC2_desc : ((Clist.drop kc : List ℕ) : Multiset ℕ) =
        Multiset.replicate (m1 - kc) 2 + Multiset.replicate (m2 - (kc - m1)) 4 := by
      simp only [Clist, List.drop_append, List.length_replicate, List.drop_replicate, ← Multiset.coe_add]; rfl
    have hC2_3x : 3 * ((Clist.drop kc : List ℕ) : Multiset ℕ).card ≤ ((Clist.drop kc : List ℕ) : Multiset ℕ).sum := by
      rw [hC2_desc]; simp only [Multiset.card_add, Multiset.card_replicate, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
      clear * - hm1_lt_m2; omega
    have hgcd_v4 : ∀ (res d2m1 : ℕ), 2 ≤ res →
        (((a - 1 - k) * w = d2m1 ∧ res + ((Clist.drop kc : List ℕ) : Multiset ℕ).sum = d2m1) ∨
         (((Clist.drop kc : List ℕ) : Multiset ℕ).sum = d2m1 ∧ res + (a - 1 - k) * w = d2m1)) →
        ∀ g, g ∣ res → (∀ x ∈ Multiset.replicate (a - 1 - k) w, g ∣ x) →
        (∀ y ∈ ((Clist.drop kc : List ℕ) : Multiset ℕ), g ∣ y) →
        g * (q - 1) ≤ d2m1 := by
      intro res d2m1 hres2 hsum1 g _ hgB hgC
      set C2 : Multiset ℕ := ((Clist.drop kc : List ℕ) : Multiset ℕ)
      have hcard : (a - 1 - k) + C2.card = q - 1 := by
        simp only [C2, Multiset.coe_card, List.length_drop, hCl_len]
        dsimp only [c, kc] at hkc_le_c ⊢; clear * - hBC hk_le_am1 hkc_le_c ha3 hp3 hpq; omega
      have h6b : 6 * (a - 1 - k) ≤ (a - 1 - k) * w := by nlinarith only [hw6]
      have hle_b : (a - 1 - k) * w ≤ d2m1 := by
        rcases hsum1 with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact le_of_eq h1
        · clear * - h2; omega
      have hle_c : C2.sum ≤ d2m1 := by
        rcases hsum1 with ⟨_, h2⟩ | ⟨h1, _⟩
        · clear * - h2; omega
        · exact le_of_eq h1
      by_cases hC0 : C2.card = 0
      · have hB_pos : 1 ≤ a - 1 - k := by clear * - hcard hC0 hp3 hpq; omega
        have hgw : g ∣ w := hgB w (Multiset.mem_replicate.mpr ⟨by clear * - hB_pos; omega, rfl⟩)
        have hgle : g ≤ w := Nat.le_of_dvd (by clear * - hw6; omega) hgw
        rcases hsum1 with ⟨h1, _⟩ | ⟨h1, h2⟩
        · rw [show q - 1 = a - 1 - k by clear * - hcard hC0; omega, ← h1, mul_comm (a - 1 - k) w]
          exact Nat.mul_le_mul_right _ hgle
        · rw [Multiset.card_eq_zero.mp hC0] at h1; simp at h1; clear * - h1 h2 hres2; omega
      · by_cases hkc_lt : kc < m1
        · have h2in : 2 ∈ C2 := by rw [hC2_desc]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by clear * - hkc_lt; omega, rfl⟩))
          have hg2 : g ≤ 2 := Nat.le_of_dvd (by decide) (hgC 2 h2in)
          nlinarith only [hg2, h6b, hC2_3x, hle_b, hle_c, hcard]
        · have h4in : 4 ∈ C2 := by
            rw [hC2_desc]; apply Multiset.mem_add.mpr; right; apply Multiset.mem_replicate.mpr
            refine ⟨by simp only [C2, Multiset.coe_card, List.length_drop, hCl_len] at hC0; clear * - hC0 hm12_c hkc_lt; omega, rfl⟩
          have hg4 : g ∣ 4 := hgC 4 h4in
          by_cases hB0 : a - 1 - k = 0
          · have hC2_eq4 : C2.sum = 4 * C2.card := by
              rw [hC2_desc, show m1 - kc = 0 by clear * - hkc_lt; omega]; simp [mul_comm]
            have hgle : g ≤ 4 := Nat.le_of_dvd (by decide) hg4
            rw [show q - 1 = C2.card by clear * - hcard hB0; omega]; nlinarith only [hgle, hC2_eq4, hle_c]
          · have hgw : g ∣ w := hgB w (Multiset.mem_replicate.mpr ⟨by clear * - hB0; omega, rfl⟩)
            have hg2 : g ≤ 2 := by
              have hgle4 : g ≤ 4 := Nat.le_of_dvd (by decide) hg4
              have hne4 : g ≠ 4 := fun h => hw_ndiv4 (h ▸ hgw)
              have hne3 : g ≠ 3 := fun h => by rw [h] at hg4; omega
              clear * - hgle4 hne4 hne3; omega
            nlinarith only [hg2, h6b, hC2_3x, hle_b, hle_c, hcard]
    rw [hB_cons]
    have hB12 : ((Blist.take k : List ℕ) : Multiset ℕ).sum + (a - 1 - k) * w = (a - 1) * w := by
      have := congrArg Multiset.sum hBsp; simp only [hB2_rep, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this
      clear * - this; omega
    have hC12 : ((Clist.take kc : List ℕ) : Multiset ℕ).sum + ((Clist.drop kc : List ℕ) : Multiset ℕ).sum = Ceven.sum := by
      have := congrArg Multiset.sum hCsp; rw [Multiset.sum_add] at this; clear * - this; omega
    have ha_w : w + (a - 1) * w = a * w := by rw [show w + (a - 1) * w = (1 + (a - 1)) * w by ring, show 1 + (a - 1) = a by clear * - ha3; omega]
    rcases hcase with hlt | hgt | htie | hjump
    · rcases hlt with ⟨hAB, hv1_lo, hv1_hi, hB2_ne, hd1_lo, hd1_hi⟩
      refine glue_2edge_explicit_lt (w := w) (v := u) hp3 (by clear * - hp3 hpq; omega) hd_eq (by clear * - hw6; omega) (by clear * - hvu; omega)
        (fun x hx => by rw [(Multiset.mem_replicate.mp hx).2]; exact ⟨by clear * - hw6; omega, le_rfl⟩)
        (fun y hy => ⟨(hCev_ev y hy).2.1, le_trans (hCev_ev y hy).2.2 (le_of_lt hvu)⟩)
        (by simpa [Blist, smul_eq_mul] using hB_sum') (by simp only [Ceven, Multiset.sum_cons]; clear * - hC_sum; omega) (by simp only [Multiset.card_replicate, Ceven, Multiset.card_cons]; clear * - hBC ha3; omega)
        hBsp hCsp (by simp only [Multiset.coe_card, List.length_take, Blist, List.length_replicate, hCl_len, Nat.min_eq_left hk_le_am1.1, Nat.min_eq_left hkc_le_c]; dsimp only [kc]; clear * - hk_le_am1; omega)
        (by simpa using hB2_ne) hd1_lo hd1_hi hv1_lo hv1_hi ?_
      rw [hB2_rep]
      set res := u - (w + ((Blist.take k : List ℕ) : Multiset ℕ).sum - ((Clist.take kc : List ℕ) : Multiset ℕ).sum) - 1
      have hres_ev : Even res := by
        have hB2e : Even ((a - 1 - k) * w) := Even.mul_left hw_ev _
        have hC2e : Even ((Clist.drop kc : List ℕ) : Multiset ℕ).sum := by
          rw [Multiset.sum_coe]; exact hlist_ev_s _ (fun y hy => (hCev_ev y (hCl_coe ▸ Multiset.mem_coe.mpr (List.mem_of_mem_drop hy))).1)
        rcases hB2e with ⟨a1, ha1⟩; rcases hC2e with ⟨a2, ha2'⟩; refine ⟨a1 - a2, ?_⟩
        dsimp only [res]; simp only [Multiset.sum_coe, Ceven, Multiset.sum_cons] at hB12 hC12 ha2' ⊢
        dsimp only [kc] at hC12 ha2' ⊢
        clear * - hB12 hC12 ha_w hB_sum hC_sum hv1_lo hv1_hi ha1 ha2' hvu; omega
      have hres2 : 2 ≤ res := by
        rcases hres_ev with ⟨rr, hrr⟩; dsimp only [res] at hrr ⊢
        simp only [Multiset.sum_coe] at hrr ⊢; dsimp only [kc] at hrr ⊢
        clear * - hrr hv1_lo hv1_hi hAB hvu; omega
      exact hgcd_v4 res (d - (w + ((Blist.take k : List ℕ) : Multiset ℕ).sum) - 1) hres2
        (Or.inl ⟨by clear * - hB12 ha_w hB_sum; omega,
                 by dsimp only [res]; simp only [Multiset.sum_coe, Ceven, Multiset.sum_cons] at hB12 hC12 ⊢
                    dsimp only [kc] at hC12 ⊢
                    clear * - hB12 hC12 ha_w hB_sum hC_sum hv1_lo hv1_hi hvu; omega⟩) _
        (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _))))
        (fun x hx => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hx)))
        (fun y hy => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hy))))
    · rcases hgt with ⟨hBA, hw1_lo, hw1_hi, hC2_ne, hd1_lo, hd1_hi, _⟩
      refine glue_2edge_explicit_gt (w := w) (v := u) hp3 (by clear * - hp3 hpq; omega) hd_eq (by clear * - hw6; omega) (by clear * - hvu; omega)
        (fun x hx => by rw [(Multiset.mem_replicate.mp hx).2]; exact ⟨by clear * - hw6; omega, le_rfl⟩)
        (fun y hy => ⟨(hCev_ev y hy).2.1, le_trans (hCev_ev y hy).2.2 (le_of_lt hvu)⟩)
        (by simpa [Blist, smul_eq_mul] using hB_sum') (by simp only [Ceven, Multiset.sum_cons]; clear * - hC_sum; omega) (by simp only [Multiset.card_replicate, Ceven, Multiset.card_cons]; clear * - hBC ha3; omega)
        hBsp hCsp (by simp only [Multiset.coe_card, List.length_take, Blist, List.length_replicate, hCl_len, Nat.min_eq_left hk_le_am1.1, Nat.min_eq_left hkc_le_c]; dsimp only [kc]; clear * - hk_le_am1; omega)
        (by simpa using hC2_ne) hd1_lo hd1_hi hw1_lo hw1_hi ?_
      rw [hB2_rep]
      set res := w - ((u - 1) + ((Clist.take kc : List ℕ) : Multiset ℕ).sum - 1 - ((Blist.take k : List ℕ) : Multiset ℕ).sum) - 1
      have hres_ev : Even res := by
        have hB2e : Even ((a - 1 - k) * w) := Even.mul_left hw_ev _
        have hC2e : Even ((Clist.drop kc : List ℕ) : Multiset ℕ).sum := by
          rw [Multiset.sum_coe]; exact hlist_ev_s _ (fun y hy => (hCev_ev y (hCl_coe ▸ Multiset.mem_coe.mpr (List.mem_of_mem_drop hy))).1)
        rcases hB2e with ⟨a1, ha1⟩; rcases hC2e with ⟨a2, ha2'⟩; refine ⟨a2 - a1, ?_⟩
        dsimp only [res]; simp only [Multiset.sum_coe, Ceven, Multiset.sum_cons] at hB12 hC12 ha2' ⊢
        dsimp only [kc] at hC12 ha2' ⊢
        clear * - hB12 hC12 ha_w hB_sum hC_sum hw1_lo hw1_hi ha1 ha2' hvu hw6; omega
      have hres2 : 2 ≤ res := by
        rcases hres_ev with ⟨rr, hrr⟩; dsimp only [res] at hrr ⊢
        simp only [Multiset.sum_coe] at hrr ⊢; dsimp only [kc] at hrr ⊢
        clear * - hrr hw1_lo hw1_hi hBA hw6 hvu; omega
      exact hgcd_v4 res (d - ((u - 1) + ((Clist.take kc : List ℕ) : Multiset ℕ).sum) - 1) hres2
        (Or.inr ⟨by simp only [Multiset.sum_coe, Ceven, Multiset.sum_cons] at hC12 ⊢; clear * - hC12 hC_sum hvu; omega,
                 by dsimp only [res]; simp only [Multiset.sum_coe, Ceven, Multiset.sum_cons] at hB12 hC12 ⊢
                    dsimp only [kc] at hC12 ⊢
                    clear * - hB12 hC12 ha_w hB_sum hC_sum hw1_lo hw1_hi hvu hw6; omega⟩) _
        (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
        (fun x hx => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem hx))))
        (fun y hy => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hy)))
    · rcases htie with ⟨hAB, hB2_ne, hC2_ne⟩
      set C2 : Multiset ℕ := ((Clist.drop kc : List ℕ) : Multiset ℕ)
      have hB2_c1 : 1 ≤ a - 1 - k := by have : (Blist.drop k).length ≠ 0 := fun h => hB2_ne (List.eq_nil_of_length_eq_zero h); simp [Blist] at this; clear * - this; omega
      have hC2_c1 : 1 ≤ C2.card := by have : (Clist.drop kc).length ≠ 0 := fun h => hC2_ne (List.eq_nil_of_length_eq_zero h); simp only [C2, Multiset.coe_card]; clear * - this; omega
      have h4_in_C2 : 4 ∈ C2 := by
        rw [hC2_desc]; apply Multiset.mem_add.mpr; right; apply Multiset.mem_replicate.mpr
        refine ⟨by simp only [C2, Multiset.coe_card, List.length_drop, hCl_len] at hC2_c1; clear * - hC2_c1 hm12_c hm2_ge2; omega, rfl⟩
      have hB2_eq_C2 : (a - 1 - k) * w = C2.sum := by
        simp only [C2, Multiset.sum_coe, Ceven, Multiset.sum_cons] at hB12 hC12 ⊢
        dsimp only [kc] at hC12 ⊢
        clear * - hB12 hC12 ha_w hB_sum hC_sum hAB hvu; omega
      have hcard : (a - 1 - k) + C2.card = q - 1 := by
        simp only [C2, Multiset.coe_card, List.length_drop, hCl_len]
        dsimp only [c, kc] at hkc_le_c ⊢; clear * - hBC hk_le_am1 hkc_le_c ha3 hp3 hpq; omega
      have h6b : 6 * (a - 1 - k) ≤ (a - 1 - k) * w := by nlinarith only [hw6]
      by_cases hu7 : 6 ≤ u
      · refine glue_2edge_explicit_star (w := w) (v := u) (t := 4) hp3 (by clear * - hp3 hpq; omega) hd_eq (by clear * - hw6; omega) (by clear * - hvu; omega)
          (by decide) (by clear * - hw6; omega) hu7 (by rcases hu_odd with ⟨ru, hru⟩; clear * - hru hw6 hu7; omega)
          (fun x hx => by rw [(Multiset.mem_replicate.mp hx).2]; exact ⟨by clear * - hw6; omega, le_rfl⟩)
          (fun y hy => ⟨(hCev_ev y hy).2.1, le_trans (hCev_ev y hy).2.2 (le_of_lt hvu)⟩)
          (by simpa [Blist, smul_eq_mul] using hB_sum') (by simp only [Ceven, Multiset.sum_cons]; clear * - hC_sum; omega) (by simp only [Multiset.card_replicate, Ceven, Multiset.card_cons]; clear * - hBC ha3; omega)
          hBsp hCsp (by simp only [Multiset.coe_card, List.length_take, Blist, List.length_replicate, hCl_len, Nat.min_eq_left hk_le_am1.1, Nat.min_eq_left hkc_le_c]; dsimp only [kc]; clear * - hk_le_am1; omega)
          (by simpa using hB2_ne) (by simpa [C2] using hC2_ne)
          (by simpa using hAB) (Or.inr h4_in_C2)
          (by have h2b : 2 * k ≤ (Blist.take k).sum := by
                simp only [Blist, List.take_replicate, List.sum_replicate, smul_eq_mul, Nat.min_eq_left hk_le_am1.1]
                rw [mul_comm]; exact Nat.mul_le_mul_left k (by clear * - hw6; omega)
              have h2c := multiset_sum_ge_mul_card (s := ((Clist.take kc : List ℕ) : Multiset ℕ)) (m := 2)
                (fun y hy => (hCev_ev y (hCsp ▸ Multiset.mem_add.mpr (Or.inl hy))).2.1)
              simp only [Multiset.coe_card, List.length_take, hCl_len, Nat.min_eq_left hkc_le_c, Multiset.sum_coe] at h2c ⊢
              dsimp only [kc] at h2c hAB; clear * - h2b h2c hAB hw6 hu7 hp3 hk_le_am1; omega)
          (by simp only [Multiset.sum_coe] at hB12 ⊢
              have hq_le : 2 * (q - 1) ≤ (a - 1 - k) * w := by nlinarith only [h6b, hC2_3x, hB2_eq_C2, hcard]
              clear * - hB12 ha_w hB_sum hq_le hp3 hpq; omega)
          (by rw [hB2_rep]
              have hd_sub : d - (w + ((Blist.take k : List ℕ) : Multiset ℕ).sum - 4) - (4 + 1) = (a - 1 - k) * w := by
                clear * - hB12 ha_w hB_sum hw6; omega
              rw [hd_sub]
              set g := (Multiset.replicate (a - 1 - k) w + C2).gcd
              have hgw : g ∣ w := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by clear * - hB2_c1; omega, rfl⟩)))
              have hg4 : g ∣ 4 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr h4_in_C2))
              have hg2 : g ≤ 2 := by
                have hgle4 : g ≤ 4 := Nat.le_of_dvd (by decide) hg4
                have hne4 : g ≠ 4 := fun h => hw_ndiv4 (h ▸ hgw)
                have hne3 : g ≠ 3 := fun h => by rw [h] at hg4; omega
                clear * - hgle4 hne4 hne3; omega
              have hq21 : q - 2 ≤ q - 1 := by omega
              nlinarith only [hg2, h6b, hC2_3x, hB2_eq_C2, hcard, hq21])
      · have hu_eq : u = 5 := by rcases hu_odd with ⟨ru, hru⟩; clear * - hru hvu hu7; omega
        have hC1_le_Cp1 : ((Clist.take kc : List ℕ) : Multiset ℕ) ≤ Cp1 := by
          have h1 : C2 = 4 ::ₘ C2.erase 4 := (Multiset.cons_erase h4_in_C2).symm
          have h2 : v ::ₘ Cp1 = 4 ::ₘ (((Clist.take kc : List ℕ) : Multiset ℕ) + C2.erase 4) := by
            conv_lhs => rw [show v ::ₘ Cp1 = Ceven from rfl, hCsp, h1, Multiset.add_cons]
          rw [hv4_eq] at h2
          exact (Multiset.cons_inj_right 4).mp h2 ▸ Multiset.le_add_right _ _
        have hC1_lo : minSum Lc kc ≤ ((Clist.take kc : List ℕ) : Multiset ℕ).sum :=
          minSum_le_submultiset_sum0 hC1_le_Cp1 (by simp only [Multiset.coe_card, List.length_take, hCl_len, Nat.min_eq_left hkc_le_c])
        have hC1_hi : ((Clist.take kc : List ℕ) : Multiset ℕ).sum ≤ maxSum Lc kc :=
          submultiset_sum_le_maxSum hC1_le_Cp1 (by simp only [Multiset.coe_card, List.length_take, hCl_len, Nat.min_eq_left hkc_le_c])
        have hB1_eq : ((Blist.take k : List ℕ) : Multiset ℕ).sum = k * w := by simp only [Multiset.sum_coe, Blist, List.take_replicate, List.sum_replicate, smul_eq_mul, Nat.min_eq_left hk_le_am1.1]
        rw [Multiset.cons_swap u 4 Cp1]
        simpa using even_anchor_overlap_realizable (B_res := 0) (C_res := {u})
          (Bp := Multiset.replicate (a - 1) w) (Cp := Cp1) (k := k)
          hp3 (by clear * - hp3 hpq; omega) hd_eq hw_ev hw4 hv_ev hv4 hu_odd (by clear * - hvu; omega) (Or.inr ⟨rfl, rfl⟩)
          (fun x hx => by rw [(Multiset.mem_replicate.mp hx).2]; exact ⟨hw_ev, by clear * - hw6; omega, le_rfl⟩)
          hCp_ev (by simpa [Blist, smul_eq_mul] using hB_sum') (by simp only [Multiset.sum_singleton]; clear * - hC_sum hv4_eq; omega)
          (by simp only [Multiset.card_zero, Multiset.card_singleton, Multiset.card_replicate]; clear * - hBC ha3; omega)
          (by simp only [Multiset.card_replicate]; exact hk_le_am1.1) hk_le_am1.2
          (by simp only [C2, Multiset.coe_card, List.length_drop, hCl_len] at hC2_c1; dsimp only [c, kc] at hC2_c1; clear * - hC2_c1; omega)
          (by have hminB : minSum ((Multiset.replicate (a - 1) w).sort (· ≤ ·)) k = k * w := by
                rw [hrep_b]; simp only [minSum, Blist, List.take_replicate, List.sum_replicate, smul_eq_mul, Nat.min_eq_left hk_le_am1.1]
              have hmaxB : maxSum ((Multiset.replicate (a - 1) w).sort (· ≤ ·)) k = k * w := by
                rw [hrep_b]; simp only [maxSum, Blist, List.length_replicate, List.drop_replicate, List.sum_replicate, smul_eq_mul,
                  show a - 1 - (a - 1 - k) = k by clear * - hk_le_am1; omega]
              rw [hminB, hmaxB]
              have h2c1 := multiset_sum_ge_mul_card (s := ((Clist.take kc : List ℕ) : Multiset ℕ)) (m := 2)
                (fun y hy => (hCev_ev y (hCsp ▸ Multiset.mem_add.mpr (Or.inl hy))).2.1)
              simp only [Multiset.coe_card, List.length_take, hCl_len, Nat.min_eq_left hkc_le_c, Multiset.sum_coe] at h2c1 hC1_lo hC1_hi hB1_eq hB12 ⊢
              rw [hB1_eq] at hAB
              have h2q : 2 * (q - 1) ≤ (a - 1 - k) * w := by nlinarith only [h6b, hC2_3x, hB2_eq_C2, hcard]
              have h2b1 : 2 * k ≤ k * w := by rw [mul_comm]; exact Nat.mul_le_mul_left k (by clear * - hw6; omega)
              have hkc_eq : p - 2 - k = kc := rfl
              change max (max (2 + k * w) (1 + minSum Lc (p - 2 - k))) p ≤ min (min (w + k * w) (v - 1 + maxSum Lc (p - 2 - k))) (d - q)
              rw [hkc_eq] at hAB ⊢
              clear * - h2c1 hC1_lo hC1_hi hB1_eq hB12 ha_w hB_sum hAB h2q h2b1 hu_eq hv4_eq hw6 hp3 hpq hk_le_am1 hkc_eq; omega)
    · exact h2_B1b_J1_ncC_v4_jump hp3 hpq hd_eq hw_ev hw6 hvu ha3 hm1_pos hm2_ge2 hCev_rep hB_sum hC_sum hBC hk_lo hk_hi hjump

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1

open OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 :=
  fun _ _ _ _ _ _ _ _ _ => h2_B1b_J1_ncC_v4
