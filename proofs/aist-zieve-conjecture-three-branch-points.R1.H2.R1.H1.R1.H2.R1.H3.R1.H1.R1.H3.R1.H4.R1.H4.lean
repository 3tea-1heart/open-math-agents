import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1

-- Direct proof of H4.R1.H4 (TRIPLE, AAG Type I, and AAG Type II combined)
-- Credit: @pokemonlover1234
--
-- Combines TRIPLE, AAG Type I, and AAG Type II into a single direct proof of H4.R1.H4.

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

private def root_H1 : Prop :=
  ∀ (d p q s w v : ℕ) (B C : Multiset ℕ),
    4 ≤ v → v ≤ w → 4 ≤ p → p ≤ q → p + q + s = d →
    B.sum = d → C.sum = d → B.gcd = 1 → C.gcd = 1 →
    4 ≤ B.card → 4 ≤ C.card → B.card + C.card = p + q →
    (∀ x ∈ B, 3 ≤ x) → (∀ y ∈ C, 3 ≤ y) →
    w ∈ B → (∀ x ∈ B, x ≤ w) → v ∈ C → (∀ y ∈ C, y ≤ v) →
    (∃ x1 x2 x3 : ℕ, ∃ M_rem : Multiset ℕ,
      B.erase w + C.erase v = x1 ::ₘ x2 ::ₘ x3 ::ₘ M_rem ∧
      3 ≤ x1 ∧ x1 < x2 ∧ x2 < x3 ∧ ¬ x1 ∣ x2 ∧ ¬ x1 ∣ x3 ∧ ¬ x2 ∣ x3 ∧
      ∀ u ∈ M_rem, x1 ∣ u ∧ x2 ∣ u ∧ x3 ∣ u) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z

private def root_H2 : Prop :=
  ∀ (d p q s w v g x0 : ℕ) (B C : Multiset ℕ),
    4 ≤ v → v ≤ w → 4 ≤ p → p ≤ q → p + q + s = d →
    B.sum = d → C.sum = d → B.gcd = 1 → C.gcd = 1 →
    4 ≤ B.card → 4 ≤ C.card → B.card + C.card = p + q →
    (∀ x ∈ B, 3 ≤ x) → (∀ y ∈ C, 3 ≤ y) →
    w ∈ B → (∀ x ∈ B, x ≤ w) → v ∈ C → (∀ y ∈ C, y ≤ v) →
    ((B.erase w) + (C.erase v)).gcd = 1 →
    g ∈ B.erase w + C.erase v → x0 ∈ (B.erase w + C.erase v).erase g →
    ¬ g ∣ x0 → (∀ u ∈ (B.erase w + C.erase v).erase x0, g ∣ u) →
    (g ∣ w ∨ g ∣ v) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z

private def root_H3 : Prop :=
  ∀ (d p q s w v g x0 : ℕ) (B C : Multiset ℕ),
    4 ≤ v → v ≤ w → 4 ≤ p → p ≤ q → p + q + s = d →
    B.sum = d → C.sum = d → B.gcd = 1 → C.gcd = 1 →
    4 ≤ B.card → 4 ≤ C.card → B.card + C.card = p + q →
    (∀ x ∈ B, 3 ≤ x) → (∀ y ∈ C, 3 ≤ y) →
    w ∈ B → (∀ x ∈ B, x ≤ w) → v ∈ C → (∀ y ∈ C, y ≤ v) →
    ((B.erase w) + (C.erase v)).gcd = 1 →
    g ∈ B.erase w + C.erase v → x0 ∈ (B.erase w + C.erase v).erase g →
    ¬ g ∣ x0 → (∀ u ∈ (B.erase w + C.erase v).erase x0, g ∣ u) →
    ¬ g ∣ w → ¬ g ∣ v →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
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

private lemma multiset_coe_cons_eq {α : Type*} (a : α) (l : List α) :
    ((a :: l : List α) : Multiset α) = a ::ₘ (l : Multiset α) := rfl

private lemma multiset_eq_replicate_of_all_eq {m : Multiset ℕ} {k : ℕ}
    (h : ∀ x ∈ m, x = k) : m = Multiset.replicate m.card k :=
  Multiset.eq_replicate_card.mpr h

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

private lemma maxSum_mono (L : List ℕ) {j k : ℕ} (hjk : j ≤ k) : maxSum L j ≤ maxSum L k := by
  rw [maxSum, maxSum]
  have h : (L.drop (L.length - k)).drop (L.length - j - (L.length - k)) = L.drop (L.length - j) := by
    rw [List.drop_drop]; congr 1; omega
  rw [← h]
  have := congrArg List.sum (List.take_append_drop (L.length - j - (L.length - k)) (L.drop (L.length - k)))
  rw [List.sum_append] at this; omega

private lemma minSum_le_maxSum {L : List ℕ} (hsort : L.Pairwise (· ≤ ·)) {k : ℕ} (hk : k ≤ L.length) :
    minSum L k ≤ maxSum L k := by
  have h1 : minSum L k = ((List.finRange k).map (fun i : Fin k => L[i.val]'(by omega))).sum := by
    rw [minSum]
    have ht : L.take k = (List.finRange k).map (fun i : Fin k => L[i.val]'(by omega)) := by
      apply List.ext_getElem
      · simp [List.length_take, Nat.min_eq_left hk]
      · intro i h1 h2; simp
    rw [ht]
  have h2 : maxSum L k = ((List.finRange k).map (fun i : Fin k => L[L.length - k + i.val]'(by omega))).sum := by
    rw [maxSum]
    have hd : L.drop (L.length - k) = (List.finRange k).map (fun i : Fin k => L[L.length - k + i.val]'(by omega)) := by
      apply List.ext_getElem
      · simp [List.length_drop]; omega
      · intro i h1 h2; simp
    rw [hd]
  rw [h1, h2]
  have hsum_le : ∀ {α : Type} (l : List α) (f g : α → ℕ),
      (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum := by
    intro α l f g hfg
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      have ha := hfg a (by simp)
      have ht := ih (fun x hx => hfg x (by simp [hx]))
      omega
  exact hsum_le (List.finRange k) _ _ (fun i _ => by
    have hi := i.isLt
    exact list_getElem_mono_of_pairwise hsort (by omega) (by omega))

/-- 1D Helly theorem for 3 upward-closed predicates `P₁, P₂, P₃` and 3 downward-closed predicates
    `Q₁, Q₂, Q₃` on `[lo, hi]`. -/

private lemma helly_1d_3x3 {lo hi : ℕ} (hlohi : lo ≤ hi)
    (P₁ P₂ P₃ Q₁ Q₂ Q₃ : ℕ → Prop)
    (hP_hi : P₁ hi ∧ P₂ hi ∧ P₃ hi)
    (hQ_lo : Q₁ lo ∧ Q₂ lo ∧ Q₃ lo)
    (hnojump : ∀ k, lo ≤ k → k < hi →
      (¬ P₁ k → Q₁ (k + 1) ∧ Q₂ (k + 1) ∧ Q₃ (k + 1)) ∧
      (¬ P₂ k → Q₁ (k + 1) ∧ Q₂ (k + 1) ∧ Q₃ (k + 1)) ∧
      (¬ P₃ k → Q₁ (k + 1) ∧ Q₂ (k + 1) ∧ Q₃ (k + 1))) :
    ∃ k, lo ≤ k ∧ k ≤ hi ∧ P₁ k ∧ P₂ k ∧ P₃ k ∧ Q₁ k ∧ Q₂ k ∧ Q₃ k := by
  classical
  let P : ℕ → Prop := fun k => P₁ k ∧ P₂ k ∧ P₃ k
  have hex : ∃ n, n ≤ hi - lo ∧ P (lo + n) := ⟨hi - lo, le_rfl, by rwa [Nat.add_sub_of_le hlohi]⟩
  let n₀ := Nat.find hex
  have hn₀_spec : n₀ ≤ hi - lo ∧ P (lo + n₀) := Nat.find_spec hex
  have hk_hi : lo + n₀ ≤ hi := by omega
  by_cases hn0 : n₀ = 0
  · refine ⟨lo, le_rfl, hlohi, ?_, ?_, ?_, hQ_lo.1, hQ_lo.2.1, hQ_lo.2.2⟩
    · have := hn₀_spec.2.1; rwa [hn0, Nat.add_zero] at this
    · have := hn₀_spec.2.2.1; rwa [hn0, Nat.add_zero] at this
    · have := hn₀_spec.2.2.2; rwa [hn0, Nat.add_zero] at this
  · have hlt : n₀ - 1 < n₀ := by omega
    have hnot : ¬ (n₀ - 1 ≤ hi - lo ∧ P (lo + (n₀ - 1))) := Nat.find_min hex hlt
    have hnotP : ¬ P (lo + (n₀ - 1)) := fun h => hnot ⟨by omega, h⟩
    have hkm : lo + (n₀ - 1) + 1 = lo + n₀ := by omega
    have hnj := hnojump (lo + (n₀ - 1)) (by omega) (by omega)
    have hQ : Q₁ (lo + n₀) ∧ Q₂ (lo + n₀) ∧ Q₃ (lo + n₀) := by
      rw [← hkm]
      by_cases h1 : P₁ (lo + (n₀ - 1))
      · by_cases h2 : P₂ (lo + (n₀ - 1))
        · exact hnj.2.2 (fun h3 => hnotP ⟨h1, h2, h3⟩)
        · exact hnj.2.1 h2
      · exact hnj.1 h1
    exact ⟨lo + n₀, by omega, hk_hi, hn₀_spec.2.1, hn₀_spec.2.2.1, hn₀_spec.2.2.2,
      hQ.1, hQ.2.1, hQ.2.2⟩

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

private lemma list_split_take_drop (L : List ℕ) (k : ℕ) (hk : k ≤ L.length) :
    ((L.take k : List ℕ) : Multiset ℕ) + ((L.drop k : List ℕ) : Multiset ℕ) = (L : Multiset ℕ) ∧
    ((L.take k : List ℕ) : Multiset ℕ).card = k ∧
    ((L.take k : List ℕ) : Multiset ℕ).sum = minSum L k := by
  refine ⟨by rw [Multiset.coe_add, List.take_append_drop], ?_, ?_⟩
  · simp [List.length_take, Nat.min_eq_left hk]
  · simp [minSum]

private lemma list_sum_eq_mul_of_all_eq {L : List ℕ} {c : ℕ} (h : ∀ x ∈ L, x = c) :
    L.sum = L.length * c := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
    have ha := h a (List.mem_cons.mpr (Or.inl rfl))
    have ht := ih (fun x hx => h x (List.mem_cons.mpr (Or.inr hx)))
    omega

private lemma minSum_of_all_eq {L : List ℕ} {c k : ℕ} (h : ∀ x ∈ L, x = c) (hk : k ≤ L.length) :
    minSum L k = k * c := by
  rw [minSum, list_sum_eq_mul_of_all_eq (fun x hx => h x (List.mem_of_mem_take hx)),
    List.length_take_of_le hk]

private lemma maxSum_of_all_eq {L : List ℕ} {c k : ℕ} (h : ∀ x ∈ L, x = c) (hk : k ≤ L.length) :
    maxSum L k = k * c := by
  rw [maxSum, list_sum_eq_mul_of_all_eq (fun x hx => h x (List.mem_of_mem_drop hx)),
    List.length_drop, show L.length - (L.length - k) = k by omega]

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

private def HasFaceAtGen (d f₀ w₀ : ℕ) (a b c : Multiset ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (u : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
    oL y u = w₀ ∧ oL x (y u) = f₀

private lemma glue_faceAtGen_multiTree {d₁ d₂ f₀ w₀ w₂ k₂ : ℕ}
    {a₁_rem b₁_rem b₂_rem c₁ c₂ : Multiset ℕ}
    (hk₂ : b₂_rem.card + 1 + c₂.card - 1 = k₂)
    (h1 : HasFaceAtGen d₁ f₀ w₀ (f₀ ::ₘ a₁_rem) (w₀ ::ₘ b₁_rem) c₁)
    (h2 : HasMultiTree d₂ (w₂ ::ₘ b₂_rem) c₂) :
    ∃ x y z : Perm (Fin (d₁ + d₂)),
      fullCycleType x = (f₀ + k₂) ::ₘ (a₁_rem + Multiset.replicate (d₂ - k₂) 1) ∧
      fullCycleType y = (w₂ + w₀) ::ₘ (b₁_rem + b₂_rem) ∧
      fullCycleType z = c₁ + c₂ ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h1 with ⟨x₁, y₁, z₁, u₁, hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hyu₁, hxu₁⟩
  rcases h2 with ⟨x₂, y₂, z₂, g₂, hxyz₂, htr₂, hgoL₂, hfx₂, hfy₂, hfz₂, hyf₂, _⟩
  have hk2_eq : (w₂ ::ₘ b₂_rem).card + c₂.card - 1 = k₂ := by simpa using hk₂
  rw [hk2_eq] at hgoL₂ hfx₂
  have hw2_mem : w₂ ∈ fullCycleType y₂ := by rw [hfy₂]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hw2_mem with ⟨v₂0, hv₂0⟩
  rcases hyf₂ v₂0 with ⟨v₂, hyv₂_sc, hxv₂_sc⟩
  have hyv₂ : oL y₂ v₂ = w₂ := by rw [← oL_of_sameCycle hyv₂_sc, hv₂0]
  have hxv₂ : oL x₂ (y₂ v₂) = k₂ := by rw [← oL_of_sameCycle hxv₂_sc, hgoL₂]
  let i₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl u₁)
  let i₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr v₂)
  let j₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl (y₁ u₁))
  let j₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr (y₂ v₂))
  let x' := permSum x₁ x₂ * swap j₁ j₂
  let y' := permSum y₁ y₂ * swap i₁ i₂
  let z' := permSum z₁ z₂
  have hxyz' : x' * y' * z' = 1 := permSum_glue_alg hxyz₁ hxyz₂ u₁ v₂
  have htr' : Transitive x' y' z' := permSum_glue_transitive hxyz₁ hxyz₂ htr₁ htr₂ u₁ v₂
  have hnot_y : ¬ (permSum y₁ y₂).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y₁ y₂ u₁ v₂
  have hnot_x : ¬ (permSum x₁ x₂).SameCycle j₁ j₂ := permSum_not_sameCycle_lr x₁ x₂ (y₁ u₁) (y₂ v₂)
  have hfy' : fullCycleType y' = (w₂ + w₀) ::ₘ (b₁_rem + b₂_rem) := by
    have h := fullCycleType_mul_swap (permSum y₁ y₂) hnot_y
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfy₁, hfy₂, hyu₁, hyv₂] at h
    have h2 : fullCycleType y' + ({w₀} + {w₂}) =
        ((w₂ + w₀) ::ₘ (b₁_rem + b₂_rem)) + ({w₀} + {w₂}) := by
      calc fullCycleType y' + ({w₀} + {w₂})
          = fullCycleType y' + {w₀, w₂} := rfl
        _ = (w₀ ::ₘ b₁_rem) + (w₂ ::ₘ b₂_rem) + {w₀ + w₂} := h
        _ = ((w₂ + w₀) ::ₘ (b₁_rem + b₂_rem)) + ({w₀} + {w₂}) := by
          rw [show w₀ + w₂ = w₂ + w₀ by omega]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfz' : fullCycleType z' = c₁ + c₂ := by
    rw [show z' = permSum z₁ z₂ from rfl, permSum_fullCycleType, hfz₁, hfz₂]
  have hfx' : fullCycleType x' = (f₀ + k₂) ::ₘ (a₁_rem + Multiset.replicate (d₂ - k₂) 1) := by
    have h := fullCycleType_mul_swap (permSum x₁ x₂) hnot_x
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfx₁, hfx₂, hxu₁, hxv₂] at h
    have h2 : fullCycleType x' + ({f₀} + {k₂}) =
        ((f₀ + k₂) ::ₘ (a₁_rem + Multiset.replicate (d₂ - k₂) 1)) + ({f₀} + {k₂}) := by
      calc fullCycleType x' + ({f₀} + {k₂})
          = fullCycleType x' + {f₀, k₂} := rfl
        _ = (f₀ ::ₘ a₁_rem) + (k₂ ::ₘ Multiset.replicate (d₂ - k₂) 1) + {f₀ + k₂} := h
        _ = ((f₀ + k₂) ::ₘ (a₁_rem + Multiset.replicate (d₂ - k₂) 1)) + ({f₀} + {k₂}) := by
          simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  exact ⟨x', y', z', hfx', hfy', hfz', hxyz', htr'⟩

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

private def Realizable2 (d p q s : ℕ) (B C : Multiset ℕ) : Prop :=
  ∃ x y z : Perm (Fin d),
    fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
    fullCycleType y = B ∧ fullCycleType z = C ∧
    x * y * z = 1 ∧ Transitive x y z

private lemma realizable2_cast {d d' p q s : ℕ} (h : d = d') {B C : Multiset ℕ}
    (hr : Realizable2 d p q s B C) : Realizable2 d' p q s B C :=
  realizable_cast h hr

private lemma realizable2_swap_pq {d p q s : ℕ} {B C : Multiset ℕ}
    (hr : Realizable2 d q p s B C) : Realizable2 d p q s B C := by
  rcases hr with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  exact ⟨x, y, z, by rw [hx, Multiset.cons_swap], hy, hz, hxyz, htr⟩

private lemma realizable2_swap_bc {d p q s : ℕ} {B C : Multiset ℕ}
    (hr : Realizable2 d p q s C B) : Realizable2 d p q s B C :=
  realizable_swap_bc hr

private lemma singleton_star_edgeAt {d v1 : ℕ} {cr : Multiset ℕ}
    (hv1 : 1 ≤ v1) (hcr_pos : ∀ y ∈ cr, 0 < y) (hsum : v1 + cr.sum = d) :
    HasMultiTreeEdgeAt d {d} (v1 ::ₘ cr) d v1 := by
  have hL_ne : (v1 ::ₘ cr) ≠ 0 := Multiset.cons_ne_zero
  have hL_pos : ∀ y ∈ v1 ::ₘ cr, 0 < y := fun y hy => by
    rcases Multiset.mem_cons.mp hy with rfl | hmem
    · clear * - hv1; omega
    · exact hcr_pos y hmem
  have hmt0 : HasMultiTree (v1 ::ₘ cr).sum (v1 ::ₘ cr) {(v1 ::ₘ cr).sum} :=
    star_multiTree hL_ne hL_pos
  have hsum' : (v1 ::ₘ cr).sum = d := by rw [Multiset.sum_cons]; exact hsum
  have hmt : HasMultiTree d {d} (v1 ::ₘ cr) :=
    multiTree_symm (multiTree_cast hsum' (by simpa [hsum'] using hmt0))
  rcases hmt with ⟨x, y, z, _, hxyz, htr, _, hfx, hfy, hfz, _, _⟩
  have hv1_mem : v1 ∈ fullCycleType z := by rw [hfz]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hv1_mem with ⟨u, hzu⟩
  have hyu : oL y u = d := oL_eq_of_fullCycleType_singleton hfy u
  exact ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩

private lemma hasMultiTreeEdgeAt_of_gcd_not_mem {d w1 v1 : ℕ} {br cr : Multiset ℕ}
    (hw1 : 1 ≤ w1) (hv1 : 1 ≤ v1) (hne : w1 ≠ v1)
    (hbr_ne : br ≠ 0) (hcr_ne : cr ≠ 0)
    (hbr_pos : ∀ x ∈ br, 0 < x) (hcr_pos : ∀ y ∈ cr, 0 < y)
    (hbsum : w1 + br.sum = d) (hcsum : v1 + cr.sum = d)
    (hgn : ((Int.natAbs ((w1 : ℤ) - (v1 : ℤ))) ::ₘ (br + cr)).gcd ∉ br + cr) :
    HasMultiTreeEdgeAt d (w1 ::ₘ br) (v1 ::ₘ cr) w1 v1 := by
  apply hasMultiTreeEdgeAt_of_ne hw1 hv1 hne hbr_ne hcr_ne hbr_pos hcr_pos hbsum hcsum
  set g := ((Int.natAbs ((w1 : ℤ) - (v1 : ℤ))) ::ₘ (br + cr)).gcd
  have hge2g : ∀ x ∈ br + cr, 2 * g ≤ x := by
    intro x hx
    have hpos : 0 < x := by
      rcases Multiset.mem_add.mp hx with h | h
      · exact hbr_pos x h
      · exact hcr_pos x h
    have hdvd : g ∣ x := Multiset.gcd_dvd (Multiset.mem_cons_of_mem hx)
    have hxne : x ≠ g := fun heq => hgn (heq ▸ hx)
    rcases hdvd with ⟨k, rfl⟩
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk01 : k = 0 ∨ k = 1 := by clear * - hlt; omega
      rcases hk01 with rfl | rfl
      · simp at hpos
      · simp at hxne
    exact le_trans (by rw [mul_comm]) (Nat.mul_le_mul_left g hk2)
  have hsb : 2 * g * br.card ≤ br.sum :=
    multiset_sum_ge_mul_card_comm (fun x hx => hge2g x (Multiset.mem_add.mpr (Or.inl hx)))
  have hsc : 2 * g * cr.card ≤ cr.sum :=
    multiset_sum_ge_mul_card_comm (fun y hy => hge2g y (Multiset.mem_add.mpr (Or.inr hy)))
  have htot : 2 * (g * (br.card + cr.card)) ≤ br.sum + cr.sum := by
    have : 2 * (g * (br.card + cr.card)) = 2 * g * br.card + 2 * g * cr.card := by ring
    clear * - this hsb hsc; omega
  have hbd : br.sum + cr.sum + 1 ≤ 2 * (d - min w1 v1) := by
    clear * - hne hbsum hcsum; omega
  clear * - htot hbd; omega

private lemma hasMultiTree_of_extra_lt_min {d w1 : ℕ} {br cr : Multiset ℕ}
    (hw1 : 1 ≤ w1) (hcr_ne : cr ≠ 0)
    (hlt : ∀ x ∈ br + cr, w1 < x)
    (hbsum : w1 + br.sum = d) (hcsum : cr.sum = d) :
    HasMultiTree d (w1 ::ₘ br) cr := by
  have hbr_pos : ∀ x ∈ w1 ::ₘ br, 0 < x := fun x hx => by
    rcases Multiset.mem_cons.mp hx with rfl | h
    · clear * - hw1; omega
    · have := hlt x (Multiset.mem_add.mpr (Or.inl h)); clear * - this hw1; omega
  have hcr_pos : ∀ y ∈ cr, 0 < y := fun y hy => by
    have := hlt y (Multiset.mem_add.mpr (Or.inr hy)); clear * - this hw1; omega
  apply universal_multiTree ((w1 ::ₘ br).card + cr.card) rfl Multiset.cons_ne_zero
    hcr_ne hbr_pos hcr_pos (by rw [Multiset.sum_cons]; exact hbsum) hcsum
  set g := ((w1 ::ₘ br) + cr).gcd
  have hgw1 : g ≤ w1 := dvd_le_of_pos (by clear * - hw1; omega)
    (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
  have hge2g : ∀ x ∈ br + cr, 2 * g ≤ x := by
    intro x hx
    have hgt : w1 < x := hlt x hx
    have hdvd : g ∣ x := by
      apply Multiset.gcd_dvd
      rcases Multiset.mem_add.mp hx with h | h
      · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h))
      · exact Multiset.mem_add.mpr (Or.inr h)
    rcases hdvd with ⟨k, rfl⟩
    have hk2 : 2 ≤ k := by
      by_contra hlt2
      have hk01 : k = 0 ∨ k = 1 := by clear * - hlt2; omega
      rcases hk01 with rfl | rfl
      · clear * - hgt hw1; omega
      · simp at hgt; clear * - hgt hgw1; omega
    exact le_trans (by rw [mul_comm]) (Nat.mul_le_mul_left g hk2)
  have hsb : 2 * g * br.card ≤ br.sum :=
    multiset_sum_ge_mul_card_comm (fun x hx => hge2g x (Multiset.mem_add.mpr (Or.inl hx)))
  have hsc : 2 * g * cr.card ≤ cr.sum :=
    multiset_sum_ge_mul_card_comm (fun y hy => hge2g y (Multiset.mem_add.mpr (Or.inr hy)))
  have hcard : (w1 ::ₘ br).card + cr.card - 1 = br.card + cr.card := by
    rw [Multiset.card_cons]; omega
  rw [hcard]
  have htot : 2 * (g * (br.card + cr.card)) ≤ br.sum + cr.sum := by
    have : 2 * (g * (br.card + cr.card)) = 2 * g * br.card + 2 * g * cr.card := by ring
    clear * - this hsb hsc; omega
  clear * - htot hbsum hcsum hw1; omega

private lemma c4_base {y1 y2 z1 z2 : ℕ}
    (hy1 : 2 ≤ y1) (hy2 : 2 ≤ y2) (hz1 : 2 ≤ z1) (hz2 : 2 ≤ z2)
    (hsum : y1 + y2 = z1 + z2) :
    ∃ (x y z : Perm (Fin (y1 + y2))) (u1 u2 : Fin (y1 + y2)),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = 2 ::ₘ 2 ::ₘ Multiset.replicate (y1 + y2 - 4) 1 ∧
      fullCycleType y = y1 ::ₘ {y2} ∧
      fullCycleType z = z1 ::ₘ {z2} ∧
      oL y u1 = y1 ∧ oL y u2 = y2 ∧ ¬ y.SameCycle u1 u2 ∧
      oL z u2 = z2 ∧
      oL x (y u1) = 2 ∧ oL x (y u2) = 2 ∧ ¬ x.SameCycle (y u1) (y u2) := by
  let Y : List ℕ := [y1, y2]
  let Z : List ℕ := [z1, z2]
  let r0 : ℤ := max 0 ((y1 : ℤ) - (z1 : ℤ))
  have hr0 : 0 ≤ r0 := le_max_left _ _
  have hY2 : ∀ a ∈ Y, 2 ≤ a := by
    intro a ha; simp [Y] at ha; rcases ha with rfl | rfl <;> assumption
  have hZ2 : ∀ a ∈ Z, 2 ≤ a := by
    intro a ha; simp [Z] at ha; rcases ha with rfl | rfl <;> assumption
  have hYsum : Y.sum = y1 + y2 := by simp [Y]
  have hZsum : Z.sum = z1 + z2 := by simp [Z]
  have hpref : ∀ i : Fin Y.length,
      let Qprev : ℤ := ∑ j : Fin Y.length,
        if j.val < i.val then (Z[j.val]'(by have := j.isLt; simp [Y, Z] at this ⊢; omega) : ℤ) - (Y[j.val] : ℤ) else 0
      let Qcur : ℤ := Qprev + ((Z[i.val]'(by have := i.isLt; simp [Y, Z] at this ⊢; omega) : ℤ) - (Y[i.val] : ℤ))
      0 ≤ r0 + Qcur ∧ r0 + Qprev ≤ (Y[i.val] : ℤ) - 2 := by
    intro ⟨iv, hiv⟩
    have hYlen : Y.length = 2 := rfl
    have hiv2 : iv = 0 ∨ iv = 1 := by clear * - hiv hYlen; omega
    rcases hiv2 with rfl | rfl
    · have hQp : (∑ j : Fin Y.length, if j.val < 0 then
          (Z[j.val]'(by have := j.isLt; simp [Y, Z] at this ⊢; omega) : ℤ) - (Y[j.val] : ℤ) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro j _; simp
      dsimp only
      rw [hQp, zero_add, add_zero]
      have hY0 : Y[0] = y1 := rfl
      have hZ0 : Z[0] = z1 := rfl
      rw [hY0, hZ0]
      dsimp only [r0]
      clear * - hy1 hy2 hz1 hz2 hsum; omega
    · have hQp : (∑ j : Fin Y.length, if j.val < 1 then
          (Z[j.val]'(by have := j.isLt; simp [Y, Z] at this ⊢; omega) : ℤ) - (Y[j.val] : ℤ) else 0) =
          (z1 : ℤ) - (y1 : ℤ) := by
        rw [Finset.sum_eq_single (⟨0, by simp [Y]⟩ : Fin Y.length)]
        · simp [Y, Z]
        · intro j _ hj
          have hne0 : j.val ≠ 0 := fun h0 => hj (Fin.ext h0)
          simp [show ¬ j.val < 1 by clear * - hne0; omega]
        · simp
      dsimp only
      rw [hQp]
      have hY1 : Y[1] = y2 := rfl
      have hZ1 : Z[1] = z2 := rfl
      rw [hY1, hZ1]
      dsimp only [r0]
      clear * - hy1 hy2 hz1 hz2 hsum; omega
  rcases cycle_2k_of_prefix Y Z (by simp [Y]) rfl hY2 hZ2 (by rw [hYsum, hZsum, hsum]) r0 hr0 hpref with
    ⟨x, y, z, uE, uO, hxyz, htr, hfx, hfy, hfz, hy_tr, hz_tr, hx_tr, hyd, _, _⟩
  have hcast_eq : Y.sum = y1 + y2 := hYsum
  let i0 : Fin Y.length := ⟨0, by simp [Y]⟩
  let i1 : Fin Y.length := ⟨1, by simp [Y]⟩
  have h01 : (⟨(i0.val + Y.length - 1) % Y.length, Nat.mod_lt _ (by simp [Y])⟩ : Fin Y.length) = i1 := by
    ext; rfl
  have hy0 := hy_tr i0
  rw [h01] at hy0
  have hy1_tr := hy_tr i1
  have hz1_tr := hz_tr i1
  have hx1_tr := hx_tr i1
  have hne01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  have hyd01 := hyd i0 i1 hne01
  have hny : ¬ y.SameCycle (uO i1) (uE i1) := fun h => hyd01 (hy0.2.2.trans h)
  have hres : ∀ {D : ℕ} (hD : Y.sum = D),
      ∃ (x0 y0 z0 : Perm (Fin D)) (u1 u2 : Fin D),
        x0 * y0 * z0 = 1 ∧ Transitive x0 y0 z0 ∧
        fullCycleType x0 = 2 ::ₘ 2 ::ₘ Multiset.replicate (D - 4) 1 ∧
        fullCycleType y0 = y1 ::ₘ {y2} ∧
        fullCycleType z0 = z1 ::ₘ {z2} ∧
        oL y0 u1 = y1 ∧ oL y0 u2 = y2 ∧ ¬ y0.SameCycle u1 u2 ∧
        oL z0 u2 = z2 ∧
        oL x0 (y0 u1) = 2 ∧ oL x0 (y0 u2) = 2 ∧ ¬ x0.SameCycle (y0 u1) (y0 u2) := by
    intro D hD; subst hD
    refine ⟨x, y, z, uO i1, uE i1, hxyz, htr, ?_, ?_, ?_,
      hy0.2.1, hy1_tr.1, hny, hz1_tr.1, hx1_tr.1, hx1_tr.2.1, hx1_tr.2.2⟩
    · simpa [Y] using hfx
    · rw [hfy]; simp [Y, multiset_coe_cons_eq]
    · rw [hfz]; simp [Z, multiset_coe_cons_eq]
  exact hres hcast_eq

private lemma glue_c4_yy {d p q s y1 y2 z1 z2 d1 d2 w1 w2 : ℕ}
    {B C B1 B2 C1 C2 : Multiset ℕ}
    (hy1 : 2 ≤ y1) (hy2 : 2 ≤ y2) (hz1 : 2 ≤ z1) (hz2 : 2 ≤ z2)
    (hsum0 : y1 + y2 = z1 + z2)
    (hB_eq : B = (y1 + w1) ::ₘ (y2 + w2) ::ₘ (B1 + B2))
    (hC_eq : C = z1 ::ₘ z2 ::ₘ (C1 + C2))
    (hd_eq : y1 + y2 + d1 + d2 = d)
    (hpq_s : p + q + s = d)
    (hcard1 : B1.card + C1.card + 2 = p) (hcard2 : B2.card + C2.card + 2 = q)
    (hd1_ge : B1.card + C1.card ≤ d1) (hd2_ge : B2.card + C2.card ≤ d2)
    (ht1 : HasMultiTree d1 (w1 ::ₘ B1) C1)
    (ht2 : HasMultiTree d2 (w2 ::ₘ B2) C2) :
    Realizable2 d p q s B C := by
  rcases c4_base hy1 hy2 hz1 hz2 hsum0 with
    ⟨x0, y0, z0, u1, u2, hxyz0, htr0, hfx0, hfy0, hfz0, hyu1, hyu2, hny12, _, hxu1, hxu2, hnx12⟩
  rcases glue_multiTree_at_y_track x0 y0 z0 u1 hxyz0 htr0 hfx0 hfy0 hfz0 hyu1 hxu1 ht1 with
    ⟨x1, y1', z1', hfx1, hfy1, hfz1, hxyz1, htr1, _, _, hy_not, _, hx_not, _, _, _, _⟩
  let u2' : Fin (y1 + y2 + d1) := finSumFinEquiv (Sum.inl u2)
  have hyu2' : oL y1' u2' = y2 := by rw [hy_not u2 hny12, hyu2]
  have hxu2' : oL x1 (y1' u2') = 2 := by rw [(hx_not u2 hnx12).1, hxu2]
  have hfx1' : fullCycleType x1 = (2 + (B1.card + C1.card)) ::ₘ 2 ::ₘ
      Multiset.replicate (y1 + y2 - 4 + (d1 - (B1.card + C1.card))) 1 := by
    rw [hfx1, Multiset.cons_swap]
  have hfy1' : fullCycleType y1' = y2 ::ₘ ((y1 + w1) ::ₘ B1) := by
    rw [hfy1]
    simp only [← Multiset.singleton_add]; abel
  rcases glue_multiTree_at_y_track x1 y1' z1' u2' hxyz1 htr1 hfx1' hfy1' hfz1 hyu2' hxu2' ht2 with
    ⟨x2, y2', z2', hfx2, hfy2, hfz2, hxyz2, htr2, _, _, _, _, _, _, _, _, _⟩
  apply realizable2_cast hd_eq
  refine ⟨x2, y2', z2', ?_, ?_, ?_, hxyz2, htr2⟩
  · rw [hfx2]
    have h1 : 2 + (B1.card + C1.card) = p := by clear * - hcard1; omega
    have h2 : 2 + (B2.card + C2.card) = q := by clear * - hcard2; omega
    have hs : y1 + y2 - 4 + (d1 - (B1.card + C1.card)) + (d2 - (B2.card + C2.card)) = s := by
      clear * - hy1 hy2 hd_eq hpq_s hcard1 hcard2 hd1_ge hd2_ge; omega
    rw [h1, h2, hs]
  · rw [hfy2, hB_eq]; simp only [← Multiset.singleton_add]; abel
  · rw [hfz2, hC_eq]; simp only [← Multiset.singleton_add]; abel

private lemma glue_c4_yz {d p q s y1 y2 z1 z2 d1 d2 w1 v2 : ℕ}
    {B C B1 B2 C1 C2 : Multiset ℕ}
    (hy1 : 2 ≤ y1) (hy2 : 2 ≤ y2) (hz1 : 2 ≤ z1) (hz2 : 2 ≤ z2)
    (hsum0 : y1 + y2 = z1 + z2)
    (hB_eq : B = (y1 + w1) ::ₘ y2 ::ₘ (B1 + B2))
    (hC_eq : C = z1 ::ₘ (z2 + v2) ::ₘ (C1 + C2))
    (hd_eq : y1 + y2 + d1 + d2 = d)
    (hpq_s : p + q + s = d)
    (hcard1 : B1.card + C1.card + 2 = p) (hcard2 : B2.card + C2.card + 2 = q)
    (hd1_ge : B1.card + C1.card ≤ d1) (hd2_ge : B2.card + C2.card ≤ d2)
    (ht1 : HasMultiTree d1 (w1 ::ₘ B1) C1)
    (ht2 : HasMultiTree d2 B2 (v2 ::ₘ C2)) :
    Realizable2 d p q s B C := by
  rcases c4_base hy1 hy2 hz1 hz2 hsum0 with
    ⟨x0, y0, z0, u1, u2, hxyz0, htr0, hfx0, hfy0, hfz0, hyu1, _, _, hzu2, hxu1, hxu2, hnx12⟩
  rcases glue_multiTree_at_y_track x0 y0 z0 u1 hxyz0 htr0 hfx0 hfy0 hfz0 hyu1 hxu1 ht1 with
    ⟨x1, y1', z1', hfx1, hfy1, hfz1, hxyz1, htr1, _, _, _, _, hx_not, _, _, hz_pres, _⟩
  let u2' : Fin (y1 + y2 + d1) := finSumFinEquiv (Sum.inl u2)
  have hzu2' : oL z1' u2' = z2 := by rw [hz_pres u2, hzu2]
  have hxu2' : oL x1 (y1' u2') = 2 := by rw [(hx_not u2 hnx12).1, hxu2]
  have hfx1' : fullCycleType x1 = (2 + (B1.card + C1.card)) ::ₘ 2 ::ₘ
      Multiset.replicate (y1 + y2 - 4 + (d1 - (B1.card + C1.card))) 1 := by
    rw [hfx1, Multiset.cons_swap]
  have hfz1' : fullCycleType z1' = z2 ::ₘ (z1 ::ₘ C1) := by
    rw [hfz1]; simp only [← Multiset.singleton_add]; abel
  rcases glue_multiTree_at_z_track x1 y1' z1' u2' hxyz1 htr1 hfx1' hfy1 hfz1' hzu2' hxu2' ht2 with
    ⟨x2, y2', z2', hfx2, hfy2, hfz2, hxyz2, htr2, _, _, _, _, _, _, _, _, _⟩
  apply realizable2_cast hd_eq
  refine ⟨x2, y2', z2', ?_, ?_, ?_, hxyz2, htr2⟩
  · rw [hfx2]
    have h1 : 2 + (B1.card + C1.card) = p := by clear * - hcard1; omega
    have h2 : 2 + (B2.card + C2.card) = q := by clear * - hcard2; omega
    have hs : y1 + y2 - 4 + (d1 - (B1.card + C1.card)) + (d2 - (B2.card + C2.card)) = s := by
      clear * - hy1 hy2 hd_eq hpq_s hcard1 hcard2 hd1_ge hd2_ge; omega
    rw [h1, h2, hs]
  · rw [hfy2, hB_eq]; simp only [← Multiset.singleton_add]; abel
  · rw [hfz2, hC_eq]; simp only [← Multiset.singleton_add]; abel

private lemma solve_2edge_of_edgeAt {d p q s d1 d2 w1 w2 v1 v2 : ℕ}
    {B C B1 B2 C1 C2 : Multiset ℕ}
    (hB_eq : B = (w1 + w2) ::ₘ (B1 + B2))
    (hC_eq : C = (v1 + v2) ::ₘ (C1 + C2))
    (hd_eq : d1 + d2 = d) (hpq_s : p + q + s = d)
    (hcards : (B1.card + C1.card + 1 = p ∧ B2.card + C2.card + 1 = q) ∨
      (B1.card + C1.card + 1 = q ∧ B2.card + C2.card + 1 = p))
    (hd1_ge : B1.card + C1.card + 1 ≤ d1) (hd2_ge : B2.card + C2.card + 1 ≤ d2)
    (ht1 : HasMultiTreeEdgeAt d1 (w1 ::ₘ B1) (v1 ::ₘ C1) w1 v1)
    (ht2 : HasMultiTreeEdgeAt d2 (w2 ::ₘ B2) (v2 ::ₘ C2) w2 v2) :
    Realizable2 d p q s B C := by
  rcases glue_2edge_multiTree ht1 ht2 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  apply realizable2_cast hd_eq
  refine ⟨x, y, z, ?_, by rw [hfy, hB_eq], by rw [hfz, hC_eq], hxyz, htr⟩
  rw [hfx]
  set f1 := B1.card + C1.card + 1
  set f2 := B2.card + C2.card + 1
  have hrep : Multiset.replicate (d1 - f1) 1 + Multiset.replicate (d2 - f2) 1 =
      Multiset.replicate s 1 := by
    rw [← Multiset.replicate_add]
    have hsum_s : (d1 - f1) + (d2 - f2) = s := by
      rcases hcards with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (clear * - hd_eq hpq_s h1 h2 hd1_ge hd2_ge; omega)
    rw [hsum_s]
  have hsimp : (f1 ::ₘ Multiset.replicate (d1 - f1) 1) + (f2 ::ₘ Multiset.replicate (d2 - f2) 1) =
      f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 := by
    rw [← hrep]
    simp only [← Multiset.singleton_add]; abel
  rw [hsimp]
  rcases hcards with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, Multiset.cons_swap]

private lemma face_le_d_of_ge2 {d1 w1 v1 : ℕ} {B1 C1 : Multiset ℕ}
    (hw1 : 1 ≤ w1) (hv1 : 1 ≤ v1)
    (hB2 : ∀ x ∈ B1, 2 ≤ x) (hC2 : ∀ y ∈ C1, 2 ≤ y)
    (hbsum : w1 + B1.sum = d1) (hcsum : v1 + C1.sum = d1) :
    B1.card + C1.card + 1 ≤ d1 := by
  have hsb : 2 * B1.card ≤ B1.sum := multiset_sum_ge_mul_card_comm hB2
  have hsc : 2 * C1.card ≤ C1.sum := multiset_sum_ge_mul_card_comm hC2
  clear * - hw1 hv1 hsb hsc hbsum hcsum; omega

private lemma helly_1d_2x2 {lo hi : ℕ} (hlohi : lo ≤ hi) (P Q : ℕ → Prop)
    (hP_hi : P hi) (hQ_lo : Q lo)
    (hnojump : ∀ k, lo ≤ k → k < hi → ¬ P k → Q (k + 1)) :
    ∃ k, lo ≤ k ∧ k ≤ hi ∧ P k ∧ Q k := by
  rcases helly_1d_3x3 hlohi P P P Q Q Q ⟨hP_hi, hP_hi, hP_hi⟩ ⟨hQ_lo, hQ_lo, hQ_lo⟩
    (fun k hlo hlt => ⟨fun h => ⟨hnojump k hlo hlt h, hnojump k hlo hlt h, hnojump k hlo hlt h⟩,
      fun h => ⟨hnojump k hlo hlt h, hnojump k hlo hlt h, hnojump k hlo hlt h⟩,
      fun h => ⟨hnojump k hlo hlt h, hnojump k hlo hlt h, hnojump k hlo hlt h⟩⟩) with
    ⟨k, h1, h2, hP, _, _, hQ, _, _⟩
  exact ⟨k, h1, h2, hP, hQ⟩

private lemma maxGapOk_of_bounds {L : List ℕ} {lo hi : ℕ}
    (hsort : L.Pairwise (· ≤ ·)) (hbd : ∀ x ∈ L, lo ≤ x ∧ x ≤ hi) :
    maxGapOk (hi - lo) L := by
  intro i hi_lt
  have h1 := hbd L[i] (List.getElem_mem _)
  have h2 := hbd L[i + 1] (List.getElem_mem _)
  have hle := list_getElem_mono_of_pairwise hsort (Nat.le_succ i) hi_lt
  clear * - h1 h2 hle; omega

private lemma one_adj_step_up {L : List ℕ} {G k : ℕ}
    (hsort : L.Pairwise (· ≤ ·)) (hgap : maxGapOk G L) (hk : k ≤ L.length)
    (hlt : minSum L k < maxSum L k) :
    ∃ s1 s2 : Multiset ℕ, (L : Multiset ℕ) = s1 + s2 ∧ s1.card = k ∧
      minSum L k + 1 ≤ s1.sum ∧ s1.sum ≤ minSum L k + G := by
  have hG1 : 1 ≤ G := by
    by_contra h0
    have hG0 : G = 0 := by clear * - h0; omega
    have hconst : ∀ i (hi : i < L.length), L[i] = L[0]'(by clear * - hi; omega) := by
      intro i hi
      induction i with
      | zero => rfl
      | succ j ih =>
        have h1 := hgap j hi
        have h2 := list_getElem_mono_of_pairwise hsort (Nat.le_succ j) hi
        simp only [Nat.succ_eq_add_one] at h2 ⊢
        have h3 := ih (by clear * - hi; omega)
        clear * - h1 h2 h3 hG0; omega
    have hall : ∀ x ∈ L, x = L[0]'(by
        have hpos : 0 < L.length := by
          by_contra hlen0
          have hk0 : k = 0 := by clear * - hk hlen0; omega
          subst hk0; simp [minSum, maxSum] at hlt
        exact hpos) := by
      intro x hx
      rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
      exact hconst i hi
    have h1 := minSum_of_all_eq hall hk
    have h2 := maxSum_of_all_eq hall hk
    clear * - h1 h2 hlt; omega
  exact discrete_ivt_sorted hsort hgap hk (by clear * - hG1; omega)
    (by clear * - hG1; omega) (by clear * - hlt; omega) (Or.inr (Or.inr (by clear * - hG1; omega)))

private lemma one_adj_step_down {L : List ℕ} {G k : ℕ}
    (hsort : L.Pairwise (· ≤ ·)) (hgap : maxGapOk G L) (hk : k ≤ L.length)
    (hlt : minSum L k < maxSum L k) :
    ∃ s1 s2 : Multiset ℕ, (L : Multiset ℕ) = s1 + s2 ∧ s1.card = k ∧
      maxSum L k - G ≤ s1.sum ∧ s1.sum + 1 ≤ maxSum L k := by
  have hG1 : 1 ≤ G := by
    by_contra h0
    have hG0 : G = 0 := by clear * - h0; omega
    have hconst : ∀ i (hi : i < L.length), L[i] = L[0]'(by clear * - hi; omega) := by
      intro i hi
      induction i with
      | zero => rfl
      | succ j ih =>
        have h1 := hgap j hi
        have h2 := list_getElem_mono_of_pairwise hsort (Nat.le_succ j) hi
        simp only [Nat.succ_eq_add_one] at h2 ⊢
        have h3 := ih (by clear * - hi; omega)
        clear * - h1 h2 h3 hG0; omega
    have hall : ∀ x ∈ L, x = L[0]'(by
        have hpos : 0 < L.length := by
          by_contra hlen0
          have hk0 : k = 0 := by clear * - hk hlen0; omega
          subst hk0; simp [minSum, maxSum] at hlt
        exact hpos) := by
      intro x hx
      rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
      exact hconst i hi
    have h1 := minSum_of_all_eq hall hk
    have h2 := maxSum_of_all_eq hall hk
    clear * - h1 h2 hlt; omega
  have hstep : maxSum L k - G ≤ minSum L k ∨ maxSum L k ≤ maxSum L k - 1 ∨
      G ≤ (maxSum L k - 1) - (maxSum L k - G) + 1 := by
    by_cases hG : G ≤ maxSum L k
    · exact Or.inr (Or.inr (by clear * - hG hG1; omega))
    · exact Or.inl (by clear * - hG; omega)
  rcases discrete_ivt_sorted hsort hgap hk (by clear * - hG1 hlt; omega)
    (by clear * - hlt; omega) (by clear * - hG1 hlt; omega) hstep with
    ⟨s1, s2, hsp, hc, hlo, hhi⟩
  exact ⟨s1, s2, hsp, hc, hlo, by clear * - hhi hlt; omega⟩

private def ValidDelta (gw gv : ℕ) (Δ : ℤ) : Prop :=
  -((gv : ℤ) - 2) ≤ Δ ∧ Δ ≤ (gw : ℤ) - 2 ∧ Δ ≠ 0 ∧ Δ ≠ (gw : ℤ) - (gv : ℤ)

private lemma list_split_minSum {L : List ℕ} {k : ℕ} (hk : k ≤ L.length) :
    ∃ s1 s2 : Multiset ℕ, (L : Multiset ℕ) = s1 + s2 ∧ s1.card = k ∧ s1.sum = minSum L k := by
  have h := list_split_take_drop L k hk
  exact ⟨(L.take k : List ℕ), (L.drop k : List ℕ), h.1.symm, h.2.1, h.2.2⟩

private lemma list_split_maxSum {L : List ℕ} {k : ℕ} (hk : k ≤ L.length) :
    ∃ s1 s2 : Multiset ℕ, (L : Multiset ℕ) = s1 + s2 ∧ s1.card = k ∧ s1.sum = maxSum L k := by
  have h := list_split_take_drop L (L.length - k) (Nat.sub_le _ _)
  refine ⟨(L.drop (L.length - k) : List ℕ), (L.take (L.length - k) : List ℕ),
    by rw [add_comm, h.1], ?_, rfl⟩
  have hlen : (L.drop (L.length - k)).length = k := by simp; clear * - hk; omega
  simpa using hlen

/-- Exact 2D-IVT theorem on sorted `(Lb, Lc)` with `∀ x ∈ Lb, 3 ≤ x ≤ gw`, `∀ y ∈ Lc, 3 ≤ y ≤ gv`.
    Whenever `[L(k), U(k)]` overlaps `[-(gv - 2), gw - 2]`, either an explicit split achieves
    `ValidDelta gw gv Δ`, OR a rigid tie/zero state holds with `Lc` (or `Lb`) constant at `(k, r)`. -/

private lemma two_dim_ivt_or_rigid {gw gv k r sb0 sc0 : ℕ} {Lb Lc : List ℕ}
    (hgv4 : 4 ≤ gv) (hgvw : gv ≤ gw)
    (hLb_s : Lb.Pairwise (· ≤ ·)) (hLc_s : Lc.Pairwise (· ≤ ·))
    (hLb_bd : ∀ x ∈ Lb, 3 ≤ x ∧ x ≤ gw) (hLc_bd : ∀ y ∈ Lc, 3 ≤ y ∧ y ≤ gv)
    (hk : k ≤ Lb.length) (hr : r ≤ Lc.length)
    (hL_le : (sc0 + minSum Lc r : ℤ) - (sb0 + maxSum Lb k : ℤ) ≤ (gw : ℤ) - 2)
    (hU_ge : -((gv : ℤ) - 2) ≤ (sc0 + maxSum Lc r : ℤ) - (sb0 + minSum Lb k : ℤ)) :
    (∃ B1 B2 C1 C2 : Multiset ℕ,
      (Lb : Multiset ℕ) = B1 + B2 ∧ (Lc : Multiset ℕ) = C1 + C2 ∧
      B1.card = k ∧ C1.card = r ∧
      ValidDelta gw gv ((sc0 + C1.sum : ℤ) - (sb0 + B1.sum : ℤ))) ∨
    (gv < gw ∧ (minSum Lc r = maxSum Lc r ∨ minSum Lb k = maxSum Lb k) ∧
      ∃ B1 B2 C1 C2 : Multiset ℕ,
        (Lb : Multiset ℕ) = B1 + B2 ∧ (Lc : Multiset ℕ) = C1 + C2 ∧
        B1.card = k ∧ C1.card = r ∧
        (sc0 + C1.sum : ℤ) - (sb0 + B1.sum : ℤ) = (gw : ℤ) - (gv : ℤ)) ∨
    (minSum Lc r = maxSum Lc r ∧
      (sc0 + maxSum Lc r : ℤ) - (sb0 + minSum Lb k : ℤ) = 0 ∧
      (minSum Lb k = maxSum Lb k ∨
        (sc0 + minSum Lc r : ℤ) - (sb0 + maxSum Lb k : ℤ) ≤ -((gv : ℤ) - 1))) := by
  set b_lo := minSum Lb k
  set b_hi := maxSum Lb k
  set c_lo := minSum Lc r
  set c_hi := maxSum Lc r
  have hb_le : b_lo ≤ b_hi := minSum_le_maxSum hLb_s hk
  have hc_le : c_lo ≤ c_hi := minSum_le_maxSum hLc_s hr
  have hgapB : maxGapOk (gw - 3) Lb := maxGapOk_of_bounds hLb_s hLb_bd
  have hgapC : maxGapOk (gv - 3) Lc := maxGapOk_of_bounds hLc_s hLc_bd
  -- Helper: check the 4 corners immediately
  rcases list_split_minSum hk with ⟨Bmin, BminR, hBmin_sp, hBmin_c, hBmin_s⟩
  rcases list_split_maxSum hk with ⟨Bmax, BmaxR, hBmax_sp, hBmax_c, hBmax_s⟩
  rcases list_split_minSum hr with ⟨Cmin, CminR, hCmin_sp, hCmin_c, hCmin_s⟩
  rcases list_split_maxSum hr with ⟨Cmax, CmaxR, hCmax_sp, hCmax_c, hCmax_s⟩
  by_cases hL_ok : ValidDelta gw gv ((sc0 + c_lo : ℤ) - (sb0 + b_hi : ℤ))
  · exact Or.inl ⟨Bmax, BmaxR, Cmin, CminR, hBmax_sp, hCmin_sp, hBmax_c, hCmin_c,
      by rwa [hBmax_s, hCmin_s]⟩
  by_cases hU_ok : ValidDelta gw gv ((sc0 + c_hi : ℤ) - (sb0 + b_lo : ℤ))
  · exact Or.inl ⟨Bmin, BminR, Cmax, CmaxR, hBmin_sp, hCmax_sp, hBmin_c, hCmax_c,
      by rwa [hBmin_s, hCmax_s]⟩
  by_cases hMm_ok : ValidDelta gw gv ((sc0 + c_lo : ℤ) - (sb0 + b_lo : ℤ))
  · exact Or.inl ⟨Bmin, BminR, Cmin, CminR, hBmin_sp, hCmin_sp, hBmin_c, hCmin_c,
      by rwa [hBmin_s, hCmin_s]⟩
  by_cases hMx_ok : ValidDelta gw gv ((sc0 + c_hi : ℤ) - (sb0 + b_hi : ℤ))
  · exact Or.inl ⟨Bmax, BmaxR, Cmax, CmaxR, hBmax_sp, hCmax_sp, hBmax_c, hCmax_c,
      by rwa [hBmax_s, hCmax_s]⟩
  -- Helper: C-sweep into W- = [-(gv - 2), -1] when fixing sB
  have hCsweep_neg : ∀ (sB : ℕ) (B1 B2 : Multiset ℕ),
      (Lb : Multiset ℕ) = B1 + B2 → B1.card = k → B1.sum = sB →
      (sc0 + c_lo : ℤ) - (sb0 + sB : ℤ) ≤ -1 →
      -((gv : ℤ) - 2) ≤ (sc0 + c_hi : ℤ) - (sb0 + sB : ℤ) →
      ∃ B1' B2' C1 C2 : Multiset ℕ,
        (Lb : Multiset ℕ) = B1' + B2' ∧ (Lc : Multiset ℕ) = C1 + C2 ∧
        B1'.card = k ∧ C1.card = r ∧
        ValidDelta gw gv ((sc0 + C1.sum : ℤ) - (sb0 + B1'.sum : ℤ)) := by
    intro sB B1 B2 hsp hc hs hlo_neg hhi_neg
    have hge1 : sc0 + 1 ≤ sb0 + sB := by clear * - hlo_neg; omega
    let Bw : ℕ := sb0 + sB - sc0 - 1
    let Aw : ℕ := sb0 + sB - sc0 - (gv - 2)
    have hAB : Aw ≤ Bw := by clear * - hgv4; omega
    have hmin_le : c_lo ≤ Bw := by clear * - hlo_neg; omega
    have hmax_ge : Aw ≤ c_hi := by clear * - hhi_neg hgv4; omega
    have hstep : Aw ≤ c_lo ∨ c_hi ≤ Bw ∨ gv - 3 ≤ Bw - Aw + 1 := by
      by_cases hbig : gv - 2 ≤ sb0 + sB - sc0
      · exact Or.inr (Or.inr (by clear * - hbig hgv4 hge1; omega))
      · exact Or.inl (by clear * - hbig; omega)
    rcases discrete_ivt_sorted hLc_s hgapC hr hAB hmin_le hmax_ge hstep with
      ⟨C1, C2, hCsp, hCc, hClo, hChi⟩
    refine ⟨B1, B2, C1, C2, hsp, hCsp, hc, hCc, ?_⟩
    rw [hs]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (clear * - hClo hChi hgv4 hgvw hge1; omega)
  -- Check both C-sweeps into W-:
  by_cases hMmin_neg : (sc0 + c_lo : ℤ) - (sb0 + b_lo : ℤ) ≤ -1
  · exact Or.inl (hCsweep_neg b_lo Bmin BminR hBmin_sp hBmin_c hBmin_s hMmin_neg hU_ge)
  have hMmin_nn : 0 ≤ (sc0 + c_lo : ℤ) - (sb0 + b_lo : ℤ) := by clear * - hMmin_neg; omega
  -- Split on L <= -1 vs 0 <= L
  by_cases hL_neg : (sc0 + c_lo : ℤ) - (sb0 + b_hi : ℤ) ≤ -1
  · by_cases hMmax_ge : -((gv : ℤ) - 2) ≤ (sc0 + c_hi : ℤ) - (sb0 + b_hi : ℤ)
    · exact Or.inl (hCsweep_neg b_hi Bmax BmaxR hBmax_sp hBmax_c hBmax_s hL_neg hMmax_ge)
    have hMmax_lt : (sc0 + c_hi : ℤ) - (sb0 + b_hi : ℤ) ≤ -((gv : ℤ) - 1) := by
      clear * - hMmax_ge; omega
    have hb_lt : b_lo < b_hi := by clear * - hMmin_nn hL_neg; omega
    -- Subcase: c_lo < c_hi -> always solved!
    by_cases hc_lt : c_lo < c_hi
    · -- Since M_min >= 0 and not ValidDelta: M_min = 0, or M_min = gw - gv > 0, or M_min >= gw - 1.
      have hMmin_cases : (sc0 + c_lo : ℤ) - (sb0 + b_lo : ℤ) = 0 ∨
          (gv < gw ∧ (sc0 + c_lo : ℤ) - (sb0 + b_lo : ℤ) = (gw : ℤ) - (gv : ℤ)) ∨
          (gw : ℤ) - 1 ≤ (sc0 + c_lo : ℤ) - (sb0 + b_lo : ℤ) := by
        unfold ValidDelta at hMm_ok
        clear * - hMm_ok hMmin_nn hgv4 hgvw; omega
      rcases hMmin_cases with hMm0 | ⟨hgv_lt, hMmdiff⟩ | hMmbig
      · -- M_min = 0, c_lo < c_hi, b_lo < b_hi: 1-step in Lc and 1-step in Lb!
        rcases one_adj_step_up hLc_s hgapC hr hc_lt with ⟨C1, C2, hCsp, hCc, hClo, hChi⟩
        by_cases hC1_ne : (sc0 + C1.sum : ℤ) - (sb0 + b_lo : ℤ) ≠ (gw : ℤ) - (gv : ℤ)
        · refine Or.inl ⟨Bmin, BminR, C1, C2, hBmin_sp, hCsp, hBmin_c, hCc, ?_⟩
          rw [hBmin_s]
          refine ⟨?_, ?_, ?_, hC1_ne⟩ <;> (clear * - hMm0 hClo hChi hgv4 hgvw; omega)
        have hC1_eq : (sc0 + C1.sum : ℤ) - (sb0 + b_lo : ℤ) = (gw : ℤ) - (gv : ℤ) := by
          clear * - hC1_ne; omega
        rcases one_adj_step_up hLb_s hgapB hk hb_lt with ⟨B1, B2, hBsp, hBc, hBlo, hBhi⟩
        by_cases hB1_ok : B1.sum ≤ b_lo + (gv - 2)
        · refine Or.inl ⟨B1, B2, Cmin, CminR, hBsp, hCmin_sp, hBc, hCmin_c, ?_⟩
          rw [hCmin_s]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> (clear * - hMm0 hBlo hB1_ok hgv4 hgvw; omega)
        · -- Both steps together land in [-(gv - 3), -2] ⊆ W-!
          refine Or.inl ⟨B1, B2, C1, C2, hBsp, hCsp, hBc, hCc, ?_⟩
          refine ⟨?_, ?_, ?_, ?_⟩ <;> (clear * - hMm0 hC1_eq hClo hChi hBlo hBhi hB1_ok hgv4 hgvw; omega)
      · -- M_min = gw - gv > 0, c_lo < c_hi: 1-step up in Lc lands in [gw - gv + 1, gw - 3]!
        rcases one_adj_step_up hLc_s hgapC hr hc_lt with ⟨C1, C2, hCsp, hCc, hClo, hChi⟩
        refine Or.inl ⟨Bmin, BminR, C1, C2, hBmin_sp, hCsp, hBmin_c, hCc, ?_⟩
        rw [hBmin_s]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> (clear * - hgv_lt hMmdiff hClo hChi hgv4 hgvw; omega)
      · -- M_min >= gw - 1, L <= -1, c_lo < c_hi: B-sweep into [1, gw - 2], then 1-step in Lc if tie!
        have hge_w : sb0 + (gw - 2) ≤ sc0 + c_lo := by clear * - hMmbig hgv4 hgvw; omega
        let Aw : ℕ := sc0 + c_lo - sb0 - (gw - 2)
        let Bw : ℕ := sc0 + c_lo - sb0 - 1
        have hAB : Aw ≤ Bw := by clear * - hgv4 hgvw; omega
        have hmin_le : b_lo ≤ Bw := by clear * - hMmbig hgv4 hgvw; omega
        have hmax_ge : Aw ≤ b_hi := by clear * - hL_neg hgv4 hgvw; omega
        have hstep : Aw ≤ b_lo ∨ b_hi ≤ Bw ∨ gw - 3 ≤ Bw - Aw + 1 := by
          by_cases hbig : gw - 2 ≤ sc0 + c_lo - sb0
          · exact Or.inr (Or.inr (by clear * - hbig hgv4 hgvw; omega))
          · exact Or.inl (by clear * - hbig; omega)
        rcases discrete_ivt_sorted hLb_s hgapB hk hAB hmin_le hmax_ge hstep with
          ⟨B1, B2, hBsp, hBc, hBlo, hBhi⟩
        by_cases hne_diff : (sc0 + c_lo : ℤ) - (sb0 + B1.sum : ℤ) ≠ (gw : ℤ) - (gv : ℤ)
        · refine Or.inl ⟨B1, B2, Cmin, CminR, hBsp, hCmin_sp, hBc, hCmin_c, ?_⟩
          rw [hCmin_s]
          refine ⟨?_, ?_, ?_, hne_diff⟩ <;> (clear * - hBlo hBhi hgv4 hgvw hge_w; omega)
        · have heq_diff : (sc0 + c_lo : ℤ) - (sb0 + B1.sum : ℤ) = (gw : ℤ) - (gv : ℤ) := by
            clear * - hne_diff; omega
          rcases one_adj_step_up hLc_s hgapC hr hc_lt with ⟨C1, C2, hCsp, hCc, hClo, hChi⟩
          refine Or.inl ⟨B1, B2, C1, C2, hBsp, hCsp, hBc, hCc, ?_⟩
          refine ⟨?_, ?_, ?_, ?_⟩ <;> (clear * - heq_diff hClo hChi hgv4 hgvw; omega)
    · -- c_lo = c_hi!
      have hc_eq : c_lo = c_hi := by clear * - hc_le hc_lt; omega
      have hU_cases : (sc0 + c_hi : ℤ) - (sb0 + b_lo : ℤ) = 0 ∨
          (gv < gw ∧ (sc0 + c_hi : ℤ) - (sb0 + b_lo : ℤ) = (gw : ℤ) - (gv : ℤ)) ∨
          (gw : ℤ) - 1 ≤ (sc0 + c_hi : ℤ) - (sb0 + b_lo : ℤ) := by
        unfold ValidDelta at hU_ok
        clear * - hU_ok hMmin_nn hc_eq hgv4 hgvw; omega
      rcases hU_cases with hU0 | ⟨hgv_lt, hUdiff⟩ | hUbig
      · exact Or.inr (Or.inr ⟨hc_eq, hU0, Or.inr (by clear * - hMmax_lt hc_eq; omega)⟩)
      · exact Or.inr (Or.inl ⟨hgv_lt, Or.inl hc_eq, Bmin, BminR, Cmax, CmaxR,
          hBmin_sp, hCmax_sp, hBmin_c, hCmax_c, by rw [hBmin_s, hCmax_s]; exact hUdiff⟩)
      · -- B-sweep from U >= gw - 1 down to L <= -1 into [1, gw - 2]: either ValidDelta or tie!
        have hge_w : sb0 + (gw - 2) ≤ sc0 + c_lo := by clear * - hUbig hc_eq hgv4 hgvw; omega
        let Aw : ℕ := sc0 + c_lo - sb0 - (gw - 2)
        let Bw : ℕ := sc0 + c_lo - sb0 - 1
        have hAB : Aw ≤ Bw := by clear * - hgv4 hgvw; omega
        have hmin_le : b_lo ≤ Bw := by clear * - hUbig hc_eq hgv4 hgvw; omega
        have hmax_ge : Aw ≤ b_hi := by clear * - hL_neg hgv4 hgvw; omega
        have hstep : Aw ≤ b_lo ∨ b_hi ≤ Bw ∨ gw - 3 ≤ Bw - Aw + 1 := by
          by_cases hbig : gw - 2 ≤ sc0 + c_lo - sb0
          · exact Or.inr (Or.inr (by clear * - hbig hgv4 hgvw; omega))
          · exact Or.inl (by clear * - hbig; omega)
        rcases discrete_ivt_sorted hLb_s hgapB hk hAB hmin_le hmax_ge hstep with
          ⟨B1, B2, hBsp, hBc, hBlo, hBhi⟩
        by_cases hne_diff : (sc0 + c_lo : ℤ) - (sb0 + B1.sum : ℤ) ≠ (gw : ℤ) - (gv : ℤ)
        · refine Or.inl ⟨B1, B2, Cmin, CminR, hBsp, hCmin_sp, hBc, hCmin_c, ?_⟩
          rw [hCmin_s]
          refine ⟨?_, ?_, ?_, hne_diff⟩ <;> (clear * - hBlo hBhi hgv4 hgvw hge_w; omega)
        · have heq_diff : (sc0 + c_lo : ℤ) - (sb0 + B1.sum : ℤ) = (gw : ℤ) - (gv : ℤ) := by
            clear * - hne_diff; omega
          have hgv_lt : gv < gw := by clear * - heq_diff hBhi hge_w hgv4 hgvw; omega
          exact Or.inr (Or.inl ⟨hgv_lt, Or.inl hc_eq, B1, B2, Cmin, CminR,
            hBsp, hCmin_sp, hBc, hCmin_c, by rw [hCmin_s]; exact heq_diff⟩)
  · -- Case 4b: 0 <= L <= gw - 2 and not ValidDelta -> L = 0 or L = gw - gv > 0!
    have hL_cases : (sc0 + c_lo : ℤ) - (sb0 + b_hi : ℤ) = 0 ∨
        (gv < gw ∧ (sc0 + c_lo : ℤ) - (sb0 + b_hi : ℤ) = (gw : ℤ) - (gv : ℤ)) := by
      unfold ValidDelta at hL_ok
      clear * - hL_ok hL_neg hL_le hgv4 hgvw; omega
    rcases hL_cases with hL0 | ⟨hgv_lt, hLdiff⟩
    · by_cases hc_lt : c_lo < c_hi
      · rcases one_adj_step_up hLc_s hgapC hr hc_lt with ⟨C1, C2, hCsp, hCc, hClo, hChi⟩
        by_cases hC1_ne : (sc0 + C1.sum : ℤ) - (sb0 + b_hi : ℤ) ≠ (gw : ℤ) - (gv : ℤ)
        · refine Or.inl ⟨Bmax, BmaxR, C1, C2, hBmax_sp, hCsp, hBmax_c, hCc, ?_⟩
          rw [hBmax_s]
          refine ⟨?_, ?_, ?_, hC1_ne⟩ <;> (clear * - hL0 hClo hChi hgv4 hgvw; omega)
        have hC1_eq : (sc0 + C1.sum : ℤ) - (sb0 + b_hi : ℤ) = (gw : ℤ) - (gv : ℤ) := by
          clear * - hC1_ne; omega
        by_cases hb_lt : b_lo < b_hi
        · rcases one_adj_step_down hLb_s hgapB hk hb_lt with ⟨B1, B2, hBsp, hBc, hBlo, hBhi⟩
          by_cases hB1_ne : (sc0 + c_lo : ℤ) - (sb0 + B1.sum : ℤ) ≠ (gw : ℤ) - (gv : ℤ)
          · refine Or.inl ⟨B1, B2, Cmin, CminR, hBsp, hCmin_sp, hBc, hCmin_c, ?_⟩
            rw [hCmin_s]
            refine ⟨?_, ?_, ?_, hB1_ne⟩ <;> (clear * - hL0 hBlo hBhi hgv4 hgvw; omega)
          have hB1_eq : (sc0 + c_lo : ℤ) - (sb0 + B1.sum : ℤ) = (gw : ℤ) - (gv : ℤ) := by
            clear * - hB1_ne; omega
          -- Both steps together give 2*(gw - gv) <= gw - 3!
          refine Or.inl ⟨B1, B2, C1, C2, hBsp, hCsp, hBc, hCc, ?_⟩
          refine ⟨?_, ?_, ?_, ?_⟩ <;>
            (clear * - hL0 hC1_eq hB1_eq hClo hChi hBlo hBhi hgv4 hgvw; omega)
        · have hb_eq : b_lo = b_hi := by clear * - hb_le hb_lt; omega
          have hgv_lt : gv < gw := by clear * - hL0 hC1_eq hClo; omega
          exact Or.inr (Or.inl ⟨hgv_lt, Or.inr hb_eq, Bmax, BmaxR, C1, C2,
            hBmax_sp, hCsp, hBmax_c, hCc, by rw [hBmax_s]; exact hC1_eq⟩)
      · have hc_eq : c_lo = c_hi := by clear * - hc_le hc_lt; omega
        by_cases hb_lt : b_lo < b_hi
        · rcases one_adj_step_down hLb_s hgapB hk hb_lt with ⟨B1, B2, hBsp, hBc, hBlo, hBhi⟩
          by_cases hB1_ne : (sc0 + c_lo : ℤ) - (sb0 + B1.sum : ℤ) ≠ (gw : ℤ) - (gv : ℤ)
          · refine Or.inl ⟨B1, B2, Cmin, CminR, hBsp, hCmin_sp, hBc, hCmin_c, ?_⟩
            rw [hCmin_s]
            refine ⟨?_, ?_, ?_, hB1_ne⟩ <;> (clear * - hL0 hBlo hBhi hgv4 hgvw; omega)
          have hB1_eq : (sc0 + c_lo : ℤ) - (sb0 + B1.sum : ℤ) = (gw : ℤ) - (gv : ℤ) := by
            clear * - hB1_ne; omega
          have hgv_lt : gv < gw := by clear * - hL0 hB1_eq hBhi; omega
          exact Or.inr (Or.inl ⟨hgv_lt, Or.inl hc_eq, B1, B2, Cmin, CminR,
            hBsp, hCmin_sp, hBc, hCmin_c, by rw [hCmin_s]; exact hB1_eq⟩)
        · have hb_eq : b_lo = b_hi := by clear * - hb_le hb_lt; omega
          exact Or.inr (Or.inr ⟨hc_eq, by clear * - hL0 hc_eq hb_eq; omega, Or.inl hb_eq⟩)
    · -- L = gw - gv > 0: if c_lo < c_hi, 1-step up in Lc hits [gw - gv + 1, gw - 3]!
      by_cases hc_lt : c_lo < c_hi
      · rcases one_adj_step_up hLc_s hgapC hr hc_lt with ⟨C1, C2, hCsp, hCc, hClo, hChi⟩
        refine Or.inl ⟨Bmax, BmaxR, C1, C2, hBmax_sp, hCsp, hBmax_c, hCc, ?_⟩
        rw [hBmax_s]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> (clear * - hgv_lt hLdiff hClo hChi hgv4 hgvw; omega)
      · have hc_eq : c_lo = c_hi := by clear * - hc_le hc_lt; omega
        exact Or.inr (Or.inl ⟨hgv_lt, Or.inl hc_eq, Bmax, BmaxR, Cmin, CminR,
          hBmax_sp, hCmin_sp, hBmax_c, hCmin_c, by rw [hBmax_s, hCmin_s]; exact hLdiff⟩)

private lemma hasMultiTree_of_extra_gcd_not_mem {d w1 : ℕ} {br cr : Multiset ℕ}
    (hw1 : 1 ≤ w1) (hcr_ne : cr ≠ 0)
    (hbr_pos : ∀ x ∈ br, 0 < x) (hcr_pos : ∀ y ∈ cr, 0 < y)
    (hbsum : w1 + br.sum = d) (hcsum : cr.sum = d)
    (hgn : ((w1 ::ₘ br) + cr).gcd ∉ br + cr) :
    HasMultiTree d (w1 ::ₘ br) cr := by
  have hbr_pos' : ∀ x ∈ w1 ::ₘ br, 0 < x := fun x hx => by
    rcases Multiset.mem_cons.mp hx with rfl | h
    · clear * - hw1; omega
    · exact hbr_pos x h
  apply universal_multiTree ((w1 ::ₘ br).card + cr.card) rfl Multiset.cons_ne_zero
    hcr_ne hbr_pos' hcr_pos (by rw [Multiset.sum_cons]; exact hbsum) hcsum
  set g := ((w1 ::ₘ br) + cr).gcd
  have hge2g : ∀ x ∈ br + cr, 2 * g ≤ x := by
    intro x hx
    have hpos : 0 < x := by
      rcases Multiset.mem_add.mp hx with h | h
      · exact hbr_pos x h
      · exact hcr_pos x h
    have hdvd : g ∣ x := by
      apply Multiset.gcd_dvd
      rcases Multiset.mem_add.mp hx with h | h
      · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h))
      · exact Multiset.mem_add.mpr (Or.inr h)
    have hxne : x ≠ g := fun heq => hgn (heq ▸ hx)
    rcases hdvd with ⟨k, rfl⟩
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk01 : k = 0 ∨ k = 1 := by clear * - hlt; omega
      rcases hk01 with rfl | rfl
      · simp at hpos
      · simp at hxne
    exact le_trans (by rw [mul_comm]) (Nat.mul_le_mul_left g hk2)
  have hsb : 2 * g * br.card ≤ br.sum :=
    multiset_sum_ge_mul_card_comm (fun x hx => hge2g x (Multiset.mem_add.mpr (Or.inl hx)))
  have hsc : 2 * g * cr.card ≤ cr.sum :=
    multiset_sum_ge_mul_card_comm (fun y hy => hge2g y (Multiset.mem_add.mpr (Or.inr hy)))
  have hcard : (w1 ::ₘ br).card + cr.card - 1 = br.card + cr.card := by
    rw [Multiset.card_cons]; omega
  rw [hcard]
  have htot : 2 * (g * (br.card + cr.card)) ≤ br.sum + cr.sum := by
    have : 2 * (g * (br.card + cr.card)) = 2 * g * br.card + 2 * g * cr.card := by ring
    clear * - this hsb hsc; omega
  clear * - htot hbsum hcsum hw1; omega

private lemma hasMultiTree_cons_of_gcd_not_mem {d w1 : ℕ} {br cr : Multiset ℕ}
    (hw1 : 1 ≤ w1) (hcr_ne : cr ≠ 0)
    (hbr_pos : ∀ x ∈ br, 0 < x) (hcr_pos : ∀ y ∈ cr, 0 < y)
    (hbsum : w1 + br.sum = d) (hcsum : cr.sum = d)
    (hgn : (w1 ::ₘ (br + cr)).gcd ∉ br + cr) :
    HasMultiTree d (w1 ::ₘ br) cr := by
  have hw_pos : ∀ x ∈ w1 ::ₘ br, 0 < x := fun x hx => by
    rcases Multiset.mem_cons.mp hx with rfl | h
    · clear * - hw1; omega
    · exact hbr_pos x h
  apply universal_multiTree ((w1 ::ₘ br).card + cr.card) rfl Multiset.cons_ne_zero
    hcr_ne hw_pos hcr_pos (by rw [Multiset.sum_cons]; exact hbsum) hcsum
  rw [Multiset.cons_add]
  set g := (w1 ::ₘ (br + cr)).gcd
  have hge2g : ∀ x ∈ br + cr, 2 * g ≤ x := by
    intro x hx
    have hpos : 0 < x := by
      rcases Multiset.mem_add.mp hx with h | h
      · exact hbr_pos x h
      · exact hcr_pos x h
    have hdvd : g ∣ x := Multiset.gcd_dvd (Multiset.mem_cons_of_mem hx)
    have hxne : x ≠ g := fun heq => hgn (heq ▸ hx)
    rcases hdvd with ⟨k, rfl⟩
    have hk2 : 2 ≤ k := by
      by_contra hlt; have hk01 : k = 0 ∨ k = 1 := by clear * - hlt; omega
      rcases hk01 with rfl | rfl
      · simp at hpos
      · simp at hxne
    exact le_trans (by rw [mul_comm]) (Nat.mul_le_mul_left g hk2)
  have hsb : 2 * g * br.card ≤ br.sum :=
    multiset_sum_ge_mul_card_comm (fun x hx => hge2g x (Multiset.mem_add.mpr (Or.inl hx)))
  have hsc : 2 * g * cr.card ≤ cr.sum :=
    multiset_sum_ge_mul_card_comm (fun y hy => hge2g y (Multiset.mem_add.mpr (Or.inr hy)))
  have hcard : (w1 ::ₘ br).card + cr.card - 1 = br.card + cr.card := by
    rw [Multiset.card_cons]; clear * -; omega
  rw [hcard]
  have htot : 2 * (g * (br.card + cr.card)) ≤ br.sum + cr.sum := by
    have : 2 * (g * (br.card + cr.card)) = 2 * g * br.card + 2 * g * cr.card := by ring
    clear * - this hsb hsc; omega
  clear * - htot hbsum hcsum hw1; omega

private def NoDivIn (M : Multiset ℕ) (a b : ℕ) : Prop :=
  ∀ g ∈ M, ¬ (g ∣ a ∧ g ∣ b)

private lemma nodiv_to_gcd_not_mem {M S : Multiset ℕ} {a b : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hle : S ≤ M) (hnd : NoDivIn M a b) (k : ℕ) :
    (k ::ₘ S).gcd ∉ S := by
  intro hmem
  have hgM : (k ::ₘ S).gcd ∈ M := Multiset.mem_of_le hle hmem
  have hga : (k ::ₘ S).gcd ∣ a := Multiset.gcd_dvd (Multiset.mem_cons_of_mem ha)
  have hgb : (k ::ₘ S).gcd ∣ b := Multiset.gcd_dvd (Multiset.mem_cons_of_mem hb)
  exact hnd _ hgM ⟨hga, hgb⟩

private lemma nodiv_to_hasMultiTree {d w1 a b : ℕ} {M br cr : Multiset ℕ}
    (hw1 : 1 ≤ w1) (hcr_ne : cr ≠ 0)
    (hbr_pos : ∀ x ∈ br, 0 < x) (hcr_pos : ∀ y ∈ cr, 0 < y)
    (hbsum : w1 + br.sum = d) (hcsum : cr.sum = d)
    (ha : a ∈ br + cr) (hb : b ∈ br + cr) (hle : br + cr ≤ M) (hnd : NoDivIn M a b) :
    HasMultiTree d (w1 ::ₘ br) cr :=
  hasMultiTree_cons_of_gcd_not_mem hw1 hcr_ne hbr_pos hcr_pos hbsum hcsum
    (nodiv_to_gcd_not_mem ha hb hle hnd w1)

private lemma solve_2edge_of_validDelta_gv3 {d p q s gw gv : ℕ} {B C B1 B2 C1 C2 : Multiset ℕ}
    (hgv3 : 3 ≤ gv) (hgvw : gv ≤ gw)
    (hB_eq : B = gw ::ₘ (B1 + B2)) (hC_eq : C = gv ::ₘ (C1 + C2))
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hpq_s : p + q + s = d)
    (hcards : (B1.card + C1.card + 1 = p ∧ B2.card + C2.card + 1 = q) ∨
      (B1.card + C1.card + 1 = q ∧ B2.card + C2.card + 1 = p))
    (hB_ge2 : ∀ x ∈ B, 2 ≤ x) (hC_ge2 : ∀ y ∈ C, 2 ≤ y)
    (hDelta : ValidDelta gw gv ((C1.sum : ℤ) - (B1.sum : ℤ)))
    (hT1_ok : B1 = 0 ∨ C1 = 0 ∨
      ((Int.natAbs ((C1.sum : ℤ) - (B1.sum : ℤ))) ::ₘ (B1 + C1)).gcd ∉ B1 + C1)
    (hT2_ok : B2 = 0 ∨ C2 = 0 ∨
      ((Int.natAbs (((gw : ℤ) - (gv : ℤ)) - ((C1.sum : ℤ) - (B1.sum : ℤ)))) ::ₘ (B2 + C2)).gcd ∉
        B2 + C2) :
    Realizable2 d p q s B C := by
  have hB1_2 : ∀ x ∈ B1, 2 ≤ x := fun x hx =>
    hB_ge2 x (by rw [hB_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hx)))
  have hB2_2 : ∀ x ∈ B2, 2 ≤ x := fun x hx =>
    hB_ge2 x (by rw [hB_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hx)))
  have hC1_2 : ∀ y ∈ C1, 2 ≤ y := fun y hy =>
    hC_ge2 y (by rw [hC_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hy)))
  have hC2_2 : ∀ y ∈ C2, 2 ≤ y := fun y hy =>
    hC_ge2 y (by rw [hC_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hy)))
  have hB1_pos : ∀ x ∈ B1, 0 < x := fun x hx => by have := hB1_2 x hx; clear * - this; omega
  have hB2_pos : ∀ x ∈ B2, 0 < x := fun x hx => by have := hB2_2 x hx; clear * - this; omega
  have hC1_pos : ∀ y ∈ C1, 0 < y := fun y hy => by have := hC1_2 y hy; clear * - this; omega
  have hC2_pos : ∀ y ∈ C2, 0 < y := fun y hy => by have := hC2_2 y hy; clear * - this; omega
  have hBs : gw + B1.sum + B2.sum = d := by
    have := congrArg Multiset.sum hB_eq
    rw [hB_sum, Multiset.sum_cons, Multiset.sum_add] at this
    clear * - this; omega
  have hCs : gv + C1.sum + C2.sum = d := by
    have := congrArg Multiset.sum hC_eq
    rw [hC_sum, Multiset.sum_cons, Multiset.sum_add] at this
    clear * - this; omega
  rcases hDelta with ⟨hDlo, hDhi, hD0, hDdiff⟩
  let w1 : ℕ := if B1.sum < C1.sum then 1 + (C1.sum - B1.sum) else 1
  let v1 : ℕ := if B1.sum < C1.sum then 1 else 1 + (B1.sum - C1.sum)
  let w2 : ℕ := gw - w1
  let v2 : ℕ := gv - v1
  have hw1_ge : 1 ≤ w1 := by dsimp [w1]; split_ifs <;> omega
  have hv1_ge : 1 ≤ v1 := by dsimp [v1]; split_ifs <;> omega
  have hw1_lt : w1 < gw := by dsimp [w1]; split_ifs with hlt <;> (clear * - hDhi hgv3 hgvw hlt; omega)
  have hv1_lt : v1 < gv := by dsimp [v1]; split_ifs with hlt <;> (clear * - hDlo hgv3 hgvw hlt; omega)
  have hw2_ge : 1 ≤ w2 := by clear * - hw1_lt; omega
  have hv2_ge : 1 ≤ v2 := by clear * - hv1_lt; omega
  have hgw_eq : w1 + w2 = gw := by clear * - hw1_lt; dsimp [w2]; omega
  have hgv_eq : v1 + v2 = gv := by clear * - hv1_lt; dsimp [v2]; omega
  have hbal1 : w1 + B1.sum = v1 + C1.sum := by dsimp [w1, v1]; split_ifs <;> omega
  have hbal2 : w2 + B2.sum = v2 + C2.sum := by clear * - hbal1 hBs hCs hgw_eq hgv_eq; omega
  have hne1 : w1 ≠ v1 := by dsimp [w1, v1]; split_ifs with hlt <;> (clear * - hD0 hlt; omega)
  have hne2 : w2 ≠ v2 := by
    have : (w2 : ℤ) - (v2 : ℤ) = ((gw : ℤ) - (gv : ℤ)) - ((C1.sum : ℤ) - (B1.sum : ℤ)) := by
      clear * - hbal1 hgw_eq hgv_eq; omega
    clear * - this hDdiff; omega
  have habs1 : Int.natAbs ((w1 : ℤ) - (v1 : ℤ)) = Int.natAbs ((C1.sum : ℤ) - (B1.sum : ℤ)) := by
    have : (w1 : ℤ) - (v1 : ℤ) = (C1.sum : ℤ) - (B1.sum : ℤ) := by clear * - hbal1; omega
    rw [this]
  have habs2 : Int.natAbs ((w2 : ℤ) - (v2 : ℤ)) =
      Int.natAbs (((gw : ℤ) - (gv : ℤ)) - ((C1.sum : ℤ) - (B1.sum : ℤ))) := by
    have : (w2 : ℤ) - (v2 : ℤ) = ((gw : ℤ) - (gv : ℤ)) - ((C1.sum : ℤ) - (B1.sum : ℤ)) := by
      clear * - hbal1 hgw_eq hgv_eq; omega
    rw [this]
  have ht1 : HasMultiTreeEdgeAt (w1 + B1.sum) (w1 ::ₘ B1) (v1 ::ₘ C1) w1 v1 := by
    by_cases hB1_0 : B1 = 0
    · subst hB1_0; simp only [Multiset.sum_zero, add_zero] at hbal1 ⊢
      exact singleton_star_edgeAt hv1_ge hC1_pos hbal1.symm
    · by_cases hC1_0 : C1 = 0
      · subst hC1_0; simp only [Multiset.sum_zero, add_zero] at hbal1 ⊢
        exact edgeAt_cast hbal1.symm (edgeAt_symm (singleton_star_edgeAt hw1_ge hB1_pos hbal1))
      · rcases hT1_ok with h0 | h0 | hgn1
        · exact absurd h0 hB1_0
        · exact absurd h0 hC1_0
        · exact hasMultiTreeEdgeAt_of_gcd_not_mem hw1_ge hv1_ge hne1 hB1_0 hC1_0 hB1_pos hC1_pos
            rfl hbal1.symm (by rwa [habs1])
  have ht2 : HasMultiTreeEdgeAt (w2 + B2.sum) (w2 ::ₘ B2) (v2 ::ₘ C2) w2 v2 := by
    by_cases hB2_0 : B2 = 0
    · subst hB2_0; simp only [Multiset.sum_zero, add_zero] at hbal2 ⊢
      exact singleton_star_edgeAt hv2_ge hC2_pos hbal2.symm
    · by_cases hC2_0 : C2 = 0
      · subst hC2_0; simp only [Multiset.sum_zero, add_zero] at hbal2 ⊢
        exact edgeAt_cast hbal2.symm (edgeAt_symm (singleton_star_edgeAt hw2_ge hB2_pos hbal2))
      · rcases hT2_ok with h0 | h0 | hgn2
        · exact absurd h0 hB2_0
        · exact absurd h0 hC2_0
        · exact hasMultiTreeEdgeAt_of_gcd_not_mem hw2_ge hv2_ge hne2 hB2_0 hC2_0 hB2_pos hC2_pos
            rfl hbal2.symm (by rwa [habs2])
  exact solve_2edge_of_edgeAt (by rw [hgw_eq]; exact hB_eq) (by rw [hgv_eq]; exact hC_eq)
    (by clear * - hBs hgw_eq; omega) hpq_s hcards
    (face_le_d_of_ge2 hw1_ge hv1_ge hB1_2 hC1_2 rfl hbal1.symm)
    (face_le_d_of_ge2 hw2_ge hv2_ge hB2_2 hC2_2 rfl hbal2.symm) ht1 ht2

/-- Generalized `two_dim_ivt_or_rigid` working for `3 ≤ gv ≤ gw`
    (delegates `4 ≤ gv` to `two_dim_ivt_or_rigid`; when `gv = 3`, `Lc` is all `3`s). -/

private lemma two_dim_ivt_or_rigid_gv3 {gw gv k r sb0 sc0 : ℕ} {Lb Lc : List ℕ}
    (hgv3 : 3 ≤ gv) (hgvw : gv ≤ gw)
    (hLb_s : Lb.Pairwise (· ≤ ·)) (hLc_s : Lc.Pairwise (· ≤ ·))
    (hLb_bd : ∀ x ∈ Lb, 3 ≤ x ∧ x ≤ gw) (hLc_bd : ∀ y ∈ Lc, 3 ≤ y ∧ y ≤ gv)
    (hk : k ≤ Lb.length) (hr : r ≤ Lc.length)
    (hL_le : (sc0 + minSum Lc r : ℤ) - (sb0 + maxSum Lb k : ℤ) ≤ (gw : ℤ) - 2)
    (hU_ge : -((gv : ℤ) - 2) ≤ (sc0 + maxSum Lc r : ℤ) - (sb0 + minSum Lb k : ℤ)) :
    (∃ B1 B2 C1 C2 : Multiset ℕ,
      (Lb : Multiset ℕ) = B1 + B2 ∧ (Lc : Multiset ℕ) = C1 + C2 ∧
      B1.card = k ∧ C1.card = r ∧
      ValidDelta gw gv ((sc0 + C1.sum : ℤ) - (sb0 + B1.sum : ℤ))) ∨
    (gv < gw ∧ (minSum Lc r = maxSum Lc r ∨ minSum Lb k = maxSum Lb k) ∧
      ∃ B1 B2 C1 C2 : Multiset ℕ,
        (Lb : Multiset ℕ) = B1 + B2 ∧ (Lc : Multiset ℕ) = C1 + C2 ∧
        B1.card = k ∧ C1.card = r ∧
        (sc0 + C1.sum : ℤ) - (sb0 + B1.sum : ℤ) = (gw : ℤ) - (gv : ℤ)) ∨
    (minSum Lc r = maxSum Lc r ∧
      (sc0 + maxSum Lc r : ℤ) - (sb0 + minSum Lb k : ℤ) = 0 ∧
      (minSum Lb k = maxSum Lb k ∨
        (sc0 + minSum Lc r : ℤ) - (sb0 + maxSum Lb k : ℤ) ≤ -((gv : ℤ) - 1))) := by
  by_cases hgv4 : 4 ≤ gv
  · exact two_dim_ivt_or_rigid hgv4 hgvw hLb_s hLc_s hLb_bd hLc_bd hk hr hL_le hU_ge
  have hgv_eq3 : gv = 3 := by clear * - hgv3 hgv4; omega
  have hall3 : ∀ y ∈ Lc, y = 3 := fun y hy => by have := hLc_bd y hy; clear * - this hgv_eq3; omega
  have hc_eq : minSum Lc r = maxSum Lc r := by
    rw [minSum_of_all_eq hall3 hr, maxSum_of_all_eq hall3 hr]
  set b_lo := minSum Lb k; set b_hi := maxSum Lb k
  set c_lo := minSum Lc r
  have hb_le : b_lo ≤ b_hi := minSum_le_maxSum hLb_s hk
  have hgapB : maxGapOk (gw - 3) Lb := maxGapOk_of_bounds hLb_s hLb_bd
  rcases list_split_minSum hk with ⟨Bmin, BminR, hBmin_sp, hBmin_c, hBmin_s⟩
  rcases list_split_maxSum hk with ⟨Bmax, BmaxR, hBmax_sp, hBmax_c, hBmax_s⟩
  rcases list_split_minSum hr with ⟨Cmin, CminR, hCmin_sp, hCmin_c, hCmin_s⟩
  by_cases hL_ok : ValidDelta gw gv ((sc0 + c_lo : ℤ) - (sb0 + b_hi : ℤ))
  · exact Or.inl ⟨Bmax, BmaxR, Cmin, CminR, hBmax_sp, hCmin_sp, hBmax_c, hCmin_c, by rwa [hBmax_s, hCmin_s]⟩
  by_cases hU_ok : ValidDelta gw gv ((sc0 + c_lo : ℤ) - (sb0 + b_lo : ℤ))
  · exact Or.inl ⟨Bmin, BminR, Cmin, CminR, hBmin_sp, hCmin_sp, hBmin_c, hCmin_c, by rwa [hBmin_s, hCmin_s]⟩
  have hU_ge' : -((gv : ℤ) - 2) ≤ (sc0 + c_lo : ℤ) - (sb0 + b_lo : ℤ) := by
    rw [show c_lo = maxSum Lc r from hc_eq]; exact hU_ge
  have hU_cases : (sc0 + c_lo : ℤ) - (sb0 + b_lo : ℤ) = 0 ∨
      (gv < gw ∧ (sc0 + c_lo : ℤ) - (sb0 + b_lo : ℤ) = (gw : ℤ) - (gv : ℤ)) ∨
      (gw : ℤ) - 1 ≤ (sc0 + c_lo : ℤ) - (sb0 + b_lo : ℤ) := by
    unfold ValidDelta at hU_ok; clear * - hU_ok hU_ge' hgv3 hgvw; omega
  rcases hU_cases with hU0 | ⟨hgv_lt, hUdiff⟩ | hUbig
  · have hL_or : b_lo = b_hi ∨ (sc0 + c_lo : ℤ) - (sb0 + b_hi : ℤ) ≤ -((gv : ℤ) - 1) := by
      by_cases heq : b_lo = b_hi
      · exact Or.inl heq
      · right; unfold ValidDelta at hL_ok; clear * - hL_ok hU0 hb_le heq hgv_eq3 hgvw; omega
    exact Or.inr (Or.inr ⟨hc_eq, by rw [← hc_eq]; exact hU0, hL_or⟩)
  · exact Or.inr (Or.inl ⟨hgv_lt, Or.inl hc_eq, Bmin, BminR, Cmin, CminR,
      hBmin_sp, hCmin_sp, hBmin_c, hCmin_c, by rw [hBmin_s, hCmin_s]; exact hUdiff⟩)
  · by_cases hL_neg : (sc0 + c_lo : ℤ) - (sb0 + b_hi : ℤ) ≤ -1
    · have hge_w : sb0 + (gw - 2) ≤ sc0 + c_lo := by clear * - hUbig hgv3 hgvw; omega
      let Aw : ℕ := sc0 + c_lo - sb0 - (gw - 2)
      let Bw : ℕ := sc0 + c_lo - sb0 - 1
      have hAB : Aw ≤ Bw := by clear * - hgv3 hgvw; omega
      have hmin_le : b_lo ≤ Bw := by clear * - hUbig hgv3 hgvw; omega
      have hmax_ge : Aw ≤ b_hi := by clear * - hL_neg hgv3 hgvw; omega
      have hstep : Aw ≤ b_lo ∨ b_hi ≤ Bw ∨ gw - 3 ≤ Bw - Aw + 1 := by
        by_cases hbig : gw - 2 ≤ sc0 + c_lo - sb0
        · exact Or.inr (Or.inr (by clear * - hbig hgv3 hgvw; omega))
        · exact Or.inl (by clear * - hbig; omega)
      rcases discrete_ivt_sorted hLb_s hgapB hk hAB hmin_le hmax_ge hstep with
        ⟨B1, B2, hBsp, hBc, hBlo, hBhi⟩
      by_cases hne_diff : (sc0 + c_lo : ℤ) - (sb0 + B1.sum : ℤ) ≠ (gw : ℤ) - (gv : ℤ)
      · refine Or.inl ⟨B1, B2, Cmin, CminR, hBsp, hCmin_sp, hBc, hCmin_c, ?_⟩
        rw [hCmin_s]; refine ⟨?_, ?_, ?_, hne_diff⟩ <;> (clear * - hBlo hBhi hgv3 hgvw hge_w; omega)
      · have heq_diff : (sc0 + c_lo : ℤ) - (sb0 + B1.sum : ℤ) = (gw : ℤ) - (gv : ℤ) := by
          clear * - hne_diff; omega
        have hgv_lt : gv < gw := by clear * - heq_diff hBhi hge_w hgv3 hgvw; omega
        exact Or.inr (Or.inl ⟨hgv_lt, Or.inl hc_eq, B1, B2, Cmin, CminR,
          hBsp, hCmin_sp, hBc, hCmin_c, by rw [hCmin_s]; exact heq_diff⟩)
    · have hL_cases : (sc0 + c_lo : ℤ) - (sb0 + b_hi : ℤ) = 0 ∨
          (gv < gw ∧ (sc0 + c_lo : ℤ) - (sb0 + b_hi : ℤ) = (gw : ℤ) - (gv : ℤ)) := by
        unfold ValidDelta at hL_ok; clear * - hL_ok hL_neg hL_le hgv3 hgvw; omega
      rcases hL_cases with hL0 | ⟨hgv_lt, hLdiff⟩
      · have hb_lt : b_lo < b_hi := by clear * - hUbig hL0 hgv3 hgvw; omega
        rcases one_adj_step_down hLb_s hgapB hk hb_lt with ⟨B1, B2, hBsp, hBc, hBlo, hBhi⟩
        by_cases hne_diff : (sc0 + c_lo : ℤ) - (sb0 + B1.sum : ℤ) ≠ (gw : ℤ) - (gv : ℤ)
        · refine Or.inl ⟨B1, B2, Cmin, CminR, hBsp, hCmin_sp, hBc, hCmin_c, ?_⟩
          rw [hCmin_s]; refine ⟨?_, ?_, ?_, hne_diff⟩ <;> (clear * - hL0 hBlo hBhi hgv3 hgvw; omega)
        · have heq_diff : (sc0 + c_lo : ℤ) - (sb0 + B1.sum : ℤ) = (gw : ℤ) - (gv : ℤ) := by
            clear * - hne_diff; omega
          have hgv_lt : gv < gw := by clear * - hL0 heq_diff hBhi; omega
          exact Or.inr (Or.inl ⟨hgv_lt, Or.inl hc_eq, B1, B2, Cmin, CminR,
            hBsp, hCmin_sp, hBc, hCmin_c, by rw [hCmin_s]; exact heq_diff⟩)
      · exact Or.inr (Or.inl ⟨hgv_lt, Or.inl hc_eq, Bmax, BmaxR, Cmin, CminR,
          hBmax_sp, hCmin_sp, hBmax_c, hCmin_c, by rw [hBmax_s, hCmin_s]; exact hLdiff⟩)

private lemma hasMultiTree_singleton_star {S : Multiset ℕ}
    (hS_ne : S ≠ 0) (hS_pos : ∀ y ∈ S, 0 < y) :
    HasMultiTree S.sum {S.sum} S := by
  have hsum_pos : 0 < S.sum := by
    rcases Multiset.exists_mem_of_ne_zero hS_ne with ⟨y, hy⟩
    have h1 := hS_pos y hy
    have h2 := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) y hy
    clear * - h1 h2; omega
  have h1_pos : ∀ x ∈ ({S.sum} : Multiset ℕ), 0 < x := fun x hx => by
    rw [Multiset.mem_singleton] at hx; rwa [hx]
  apply universal_multiTree (({S.sum} : Multiset ℕ).card + S.card) rfl
    (Multiset.singleton_ne_zero _) hS_ne h1_pos hS_pos (Multiset.sum_singleton _) rfl
  set g := (({S.sum} : Multiset ℕ) + S).gcd
  have hg_le : ∀ y ∈ S, g ≤ y := fun y hy =>
    Nat.le_of_dvd (hS_pos y hy) (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hy)))
  have hmul : g * S.card ≤ S.sum := multiset_sum_ge_mul_card_comm hg_le
  have hcard : ({S.sum} : Multiset ℕ).card + S.card - 1 = S.card := by simp
  rw [hcard]; exact hmul

private lemma minSum_add_maxSum_eq_sum {M : Multiset ℕ} {a : ℕ} (ha : a ≤ M.card) :
    minSum (M.sort (· ≤ ·)) a + maxSum (M.sort (· ≤ ·)) (M.card - a) = M.sum := by
  rcases multiset_split_minSum M a ha with ⟨M1, M2, hsp, _, hs1, hs2, _⟩
  have h := congrArg Multiset.sum hsp
  rw [Multiset.sum_add, hs1, hs2] at h; exact h.symm

private lemma helly_1d_or_jump {lo hi : ℕ} (hlohi : lo ≤ hi) (P Q : ℕ → Prop)
    (hP_hi : P hi) (hQ_lo : Q lo) :
    (∃ k, lo ≤ k ∧ k ≤ hi ∧ P k ∧ Q k) ∨ (∃ k, lo ≤ k ∧ k < hi ∧ ¬ P k ∧ ¬ Q (k + 1)) := by
  by_cases h : ∃ k, lo ≤ k ∧ k ≤ hi ∧ P k ∧ Q k
  · exact Or.inl h
  · right; by_contra hnj; push Not at hnj
    exact h (helly_1d_2x2 hlohi P Q hP_hi hQ_lo (fun k h1 h2 hnp => hnj k h1 h2 hnp))

private lemma head_mem_take_coe {L : List ℕ} {m : ℕ} (hm : 0 < m) (hpos : 0 < L.length) :
    L[0]'hpos ∈ ((L.take m : List ℕ) : Multiset ℕ) :=
  Multiset.mem_coe.mpr (List.mem_iff_getElem.mpr
    ⟨0, by rw [List.length_take]; omega, by simp [List.getElem_take]⟩)

/-- Universal averaging identity for `L_p(k_hi)` when `LbM.card < p - 3`:
    `2 * L_p(LbM.card) ≤ (gw - gv) + p1C.sum + p2B.sum - p1B.sum - p2C.sum - LbM.sum`. -/

private lemma gen_2pair_avg_L_hi {d p q gw gv : ℕ} {p1B p1C p2B p2C LbM LcM : Multiset ℕ}
    (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hBs : gw + p1B.sum + p2B.sum + LbM.sum = d)
    (hCs : gv + p1C.sum + p2C.sum + LcM.sum = d)
    (hcard_tot : LbM.card + LcM.card + 6 = p + q)
    (_hLb_lt : LbM.card < p - 3) :
    2 * ((p1C.sum + minSum (LcM.sort (· ≤ ·)) (p - 3 - LbM.card) : ℤ) -
      (p1B.sum + maxSum (LbM.sort (· ≤ ·)) LbM.card : ℤ)) ≤
      (gw : ℤ) - (gv : ℤ) + (p1C.sum : ℤ) + (p2B.sum : ℤ) -
      (p1B.sum : ℤ) - (p2C.sum : ℤ) - (LbM.sum : ℤ) := by
  set Lc := LcM.sort (· ≤ ·)
  have hLc_len : Lc.length = LcM.card := Multiset.length_sort (· ≤ ·)
  have hLc_s : Lc.Pairwise (· ≤ ·) := Multiset.pairwise_sort LcM (· ≤ ·)
  have hLb_all : maxSum (LbM.sort (· ≤ ·)) LbM.card = LbM.sum := by
    unfold maxSum; rw [Multiset.length_sort, Nat.sub_self, List.drop_zero, ← Multiset.sum_coe, Multiset.sort_eq]
  set r := p - 3 - LbM.card
  have hr_le : r ≤ LcM.card := by clear * - hcard_tot hp4 hpq; omega
  have hsum_Lc := minSum_add_maxSum_eq_sum (M := LcM) hr_le
  have hcomp : minSum Lc r ≤ maxSum Lc (LcM.card - r) := by
    have hle1 : minSum Lc r ≤ maxSum Lc r := minSum_le_maxSum hLc_s (by rw [hLc_len]; exact hr_le)
    have hr_le_rem : r ≤ LcM.card - r := by dsimp [r]; clear * - hcard_tot hp4 hpq; omega
    have hle2 : maxSum Lc r ≤ maxSum Lc (LcM.card - r) := maxSum_mono Lc hr_le_rem
    exact le_trans hle1 hle2
  have hsum_Lc' : minSum (LcM.sort (· ≤ ·)) (p - 3 - LbM.card) +
      maxSum (LcM.sort (· ≤ ·)) (LcM.card - (p - 3 - LbM.card)) = LcM.sum := hsum_Lc
  have hcomp' : minSum (LcM.sort (· ≤ ·)) (p - 3 - LbM.card) ≤
      maxSum (LcM.sort (· ≤ ·)) (LcM.card - (p - 3 - LbM.card)) := hcomp
  dsimp only [Lc, r]; rw [hLb_all]; clear * - hBs hCs hsum_Lc' hcomp'; omega

/-- Universal averaging identity for `U_p(k_lo)` when `LcM.card < p - 3`:
    `(gw - gv) + p1C.sum + p2B.sum - p1B.sum - p2C.sum + LcM.sum ≤ 2 * U_p(p - 3 - LcM.card)`. -/

private lemma gen_2pair_avg_U_lo {d p q gw gv : ℕ} {p1B p1C p2B p2C LbM LcM : Multiset ℕ}
    (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hBs : gw + p1B.sum + p2B.sum + LbM.sum = d)
    (hCs : gv + p1C.sum + p2C.sum + LcM.sum = d)
    (hcard_tot : LbM.card + LcM.card + 6 = p + q)
    (_hLc_lt : LcM.card < p - 3) :
    (gw : ℤ) - (gv : ℤ) + (p1C.sum : ℤ) + (p2B.sum : ℤ) -
      (p1B.sum : ℤ) - (p2C.sum : ℤ) + (LcM.sum : ℤ) ≤
      2 * ((p1C.sum + maxSum (LcM.sort (· ≤ ·)) LcM.card : ℤ) -
        (p1B.sum + minSum (LbM.sort (· ≤ ·)) (p - 3 - LcM.card) : ℤ)) := by
  set Lb := LbM.sort (· ≤ ·)
  have hLb_len : Lb.length = LbM.card := Multiset.length_sort (· ≤ ·)
  have hLb_s : Lb.Pairwise (· ≤ ·) := Multiset.pairwise_sort LbM (· ≤ ·)
  have hLc_all : maxSum (LcM.sort (· ≤ ·)) LcM.card = LcM.sum := by
    unfold maxSum; rw [Multiset.length_sort, Nat.sub_self, List.drop_zero, ← Multiset.sum_coe, Multiset.sort_eq]
  set k := p - 3 - LcM.card
  have hk_le : k ≤ LbM.card := by clear * - hcard_tot hp4 hpq; omega
  have hsum_Lb := minSum_add_maxSum_eq_sum (M := LbM) hk_le
  have hcomp : minSum Lb k ≤ maxSum Lb (LbM.card - k) := by
    have hle1 : minSum Lb k ≤ maxSum Lb k := minSum_le_maxSum hLb_s (by rw [hLb_len]; exact hk_le)
    have hk_le_rem : k ≤ LbM.card - k := by dsimp [k]; clear * - hcard_tot hp4 hpq; omega
    have hle2 : maxSum Lb k ≤ maxSum Lb (LbM.card - k) := maxSum_mono Lb hk_le_rem
    exact le_trans hle1 hle2
  have hsum_Lb' : minSum (LbM.sort (· ≤ ·)) (p - 3 - LcM.card) +
      maxSum (LbM.sort (· ≤ ·)) (LbM.card - (p - 3 - LcM.card)) = LbM.sum := hsum_Lb
  have hcomp' : minSum (LbM.sort (· ≤ ·)) (p - 3 - LcM.card) ≤
      maxSum (LbM.sort (· ≤ ·)) (LbM.card - (p - 3 - LcM.card)) := hcomp
  dsimp only [Lb, k]; rw [hLc_all]; clear * - hBs hCs hsum_Lb' hcomp'; omega

private lemma minSum_one_eq_head {L : List ℕ} (hpos : 0 < L.length) : minSum L 1 = L[0]'hpos := by
  unfold minSum
  rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hpos) with ⟨hd, tl, hL⟩
  simp [hL]

private lemma le_maxSum_one_of_mem {M : Multiset ℕ} {x : ℕ} (hx : x ∈ M) :
    x ≤ maxSum (M.sort (· ≤ ·)) 1 := by
  set L := M.sort (· ≤ ·)
  have hpos : 0 < L.length := by rw [Multiset.length_sort]; exact Multiset.card_pos.mpr (multiset_ne_zero_of_mem hx)
  have hLs : L.Pairwise (· ≤ ·) := Multiset.pairwise_sort M (· ≤ ·)
  have hxL : x ∈ L := (Multiset.mem_sort (· ≤ ·)).mpr hx
  rcases List.mem_iff_getElem.mp hxL with ⟨i, hi, rfl⟩
  have hle : L[i]'hi ≤ L[L.length - 1]'(by omega) :=
    list_getElem_mono_of_pairwise hLs (by omega) (by omega)
  have hmx : maxSum L 1 = L[L.length - 1]'(by omega) := by
    unfold maxSum
    rw [List.drop_eq_getElem_cons (show L.length - 1 < L.length by omega)]
    have hdrop : L.drop (L.length - 1 + 1) = [] := List.drop_eq_nil_iff.mpr (by omega)
    rw [hdrop, List.sum_cons, List.sum_nil, add_zero]
  omega

/-- Self-pool `NoDivIn`: if `¬ g ∣ x`, `¬ x ∣ u`, and every `t ∈ S` is either `x` or divisible by `g`,
    then `NoDivIn S x u`. -/

private lemma aag_nodiv_self {S : Multiset ℕ} {g x u : ℕ}
    (hng : ¬ g ∣ x) (hnxu : ¬ x ∣ u) (hS : ∀ t ∈ S, t = x ∨ g ∣ t) :
    NoDivIn S x u := fun t ht ⟨htx, htu⟩ => by
  rcases hS t ht with rfl | hgt
  · exact hnxu htu
  · exact hng (dvd_trans hgt htx)

private lemma c2k_replicate_hasFaceAtGen {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) :
    HasFaceAtGen (k * m) k m
      (k ::ₘ k ::ₘ Multiset.replicate (k * m - 2 * k) 1)
      (m ::ₘ Multiset.replicate (k - 1) m)
      (Multiset.replicate k m) := by
  set L := List.replicate k m
  have hlen : L.length = k := List.length_replicate
  have hsum : L.sum = k * m := by dsimp [L]; rw [List.sum_replicate, smul_eq_mul]
  have hL2 : ∀ x ∈ L, 2 ≤ x := fun x hx => by rw [(List.mem_replicate.mp hx).2]; exact hm
  suffices h : HasFaceAtGen L.sum k m
      (k ::ₘ k ::ₘ Multiset.replicate (L.sum - 2 * k) 1)
      (m ::ₘ Multiset.replicate (k - 1) m)
      (Multiset.replicate k m) by
    rwa [hsum] at h
  rcases c2k_of_eq_list L (by rw [hlen]; exact hk) hL2 with
    ⟨x, y, z, uE, _, hxyz, htr, hx, hy, hz, hy_oL, _, hx_oL, _, _, _⟩
  have h0 : 0 < L.length := by rw [hlen]; clear * - hk; omega
  let i0 : Fin L.length := ⟨0, h0⟩
  have huE_y : oL y (uE i0) = m := by
    have h1 := (hy_oL i0).1
    have h2 : L[0]'h0 = m := by dsimp [L]; simp
    rwa [h2] at h1
  have huE_x : oL x (y (uE i0)) = k := by
    have h1 := (hx_oL i0).2.1
    rwa [hlen] at h1
  have hfx : fullCycleType x = k ::ₘ k ::ₘ Multiset.replicate (L.sum - 2 * k) 1 := by
    rw [hx, hlen]
  have hfy : fullCycleType y = m ::ₘ Multiset.replicate (k - 1) m := by
    rw [hy]; dsimp [L]; rw [Multiset.coe_replicate]
    have h1 : k = (k - 1) + 1 := by clear * - hk; omega
    conv_lhs => rw [h1, Multiset.replicate_succ]
  have hfz : fullCycleType z = Multiset.replicate k m := by
    rw [hz]; dsimp [L]; exact Multiset.coe_replicate k m
  exact ⟨x, y, z, uE i0, hxyz, htr, hfx, hfy, hfz, huE_y, huE_x⟩

/-- Self-pool 2-pair overlap closer when `¬ g ∣ delta` and `¬ g ∣ (delta - (gw - gv))`
    (zero ties possible mod `g`, with `NoDivIn` checked on each tree's own pool!). -/

private lemma solve_2pair_self_mod_g {d p q s gw gv f1 k g a1 b1 a2 b2 : ℕ}
    {B C Bp Cp p1B p1C p2B p2C LbM LcM : Multiset ℕ}
    (hgv3 : 3 ≤ gv) (hgvw : gv ≤ gw) (hp4 : 4 ≤ p) (hpq : p ≤ q) (hf1 : f1 = p ∨ f1 = q)
    (hB_eq : B = gw ::ₘ Bp) (hC_eq : C = gv ::ₘ Cp)
    (hBp_eq : Bp = p1B + p2B + LbM) (hCp_eq : Cp = p1C + p2C + LcM)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hpq_s : p + q + s = d)
    (hBC_pq : B.card + C.card = p + q)
    (hB_ge3 : ∀ x ∈ Bp, 3 ≤ x) (hC_ge3 : ∀ y ∈ Cp, 3 ≤ y)
    (hLb_g : ∀ x ∈ LbM, g ∣ x ∧ x ≤ gw) (hLc_g : ∀ y ∈ LcM, g ∣ y ∧ y ≤ gv)
    (hp1_card : p1B.card + p1C.card = 2) (_hp2_card : p2B.card + p2C.card = 2)
    (hp1_le : a1 ::ₘ b1 ::ₘ 0 ≤ p1B + p1C) (hnd1 : NoDivIn (p1B + p1C + LbM + LcM) a1 b1)
    (hp2_le : a2 ::ₘ b2 ::ₘ 0 ≤ p2B + p2C) (hnd2 : NoDivIn (p2B + p2C + LbM + LcM) a2 b2)
    (hnd_0 : ¬ ((g : ℤ) ∣ ((p1C.sum : ℤ) - (p1B.sum : ℤ))))
    (hnd_wv : ¬ ((g : ℤ) ∣ (((p1C.sum : ℤ) - (p1B.sum : ℤ)) - ((gw : ℤ) - (gv : ℤ)))))
    (hk_le : k ≤ LbM.card) (hr_le : f1 - 3 - k ≤ LcM.card) (hk_f1 : k ≤ f1 - 3)
    (hL_le : (p1C.sum + minSum (LcM.sort (· ≤ ·)) (f1 - 3 - k) : ℤ) -
      (p1B.sum + maxSum (LbM.sort (· ≤ ·)) k : ℤ) ≤ (gw : ℤ) - 2)
    (hU_ge : -((gv : ℤ) - 2) ≤ (p1C.sum + maxSum (LcM.sort (· ≤ ·)) (f1 - 3 - k) : ℤ) -
      (p1B.sum + minSum (LbM.sort (· ≤ ·)) k : ℤ)) :
    Realizable2 d p q s B C := by
  set Lb := LbM.sort (· ≤ ·); set Lc := LcM.sort (· ≤ ·)
  have hLb_coe : (Lb : Multiset ℕ) = LbM := Multiset.sort_eq LbM (· ≤ ·)
  have hLc_coe : (Lc : Multiset ℕ) = LcM := Multiset.sort_eq LcM (· ≤ ·)
  have hLb_len : Lb.length = LbM.card := Multiset.length_sort (· ≤ ·)
  have hLc_len : Lc.length = LcM.card := Multiset.length_sort (· ≤ ·)
  have hLb_s : Lb.Pairwise (· ≤ ·) := Multiset.pairwise_sort LbM (· ≤ ·)
  have hLc_s : Lc.Pairwise (· ≤ ·) := Multiset.pairwise_sort LcM (· ≤ ·)
  have hLb_bd' : ∀ x ∈ Lb, 3 ≤ x ∧ x ≤ gw := fun x hx =>
    ⟨hB_ge3 x (by rw [hBp_eq]; exact Multiset.mem_add.mpr (Or.inr (by rw [← hLb_coe]; exact Multiset.mem_coe.mpr hx))),
     (hLb_g x (by rw [← hLb_coe]; exact Multiset.mem_coe.mpr hx)).2⟩
  have hLc_bd' : ∀ y ∈ Lc, 3 ≤ y ∧ y ≤ gv := fun y hy =>
    ⟨hC_ge3 y (by rw [hCp_eq]; exact Multiset.mem_add.mpr (Or.inr (by rw [← hLc_coe]; exact Multiset.mem_coe.mpr hy))),
     (hLc_g y (by rw [← hLc_coe]; exact Multiset.mem_coe.mpr hy)).2⟩
  have hB_ge2 : ∀ x ∈ B, 2 ≤ x := fun x hx => by
    rw [hB_eq] at hx; rcases Multiset.mem_cons.mp hx with rfl | hx
    · clear * - hgv3 hgvw; omega
    · have := hB_ge3 x hx; clear * - this; omega
  have hC_ge2 : ∀ y ∈ C, 2 ≤ y := fun y hy => by
    rw [hC_eq] at hy; rcases Multiset.mem_cons.mp hy with rfl | hy
    · clear * - hgv3; omega
    · have := hC_ge3 y hy; clear * - this; omega
  set r := f1 - 3 - k
  have hf1_ge4 : 4 ≤ f1 := by rcases hf1 with rfl | rfl <;> (clear * - hp4 hpq; omega)
  rcases two_dim_ivt_or_rigid_gv3 hgv3 hgvw hLb_s hLc_s hLb_bd' hLc_bd'
    (by rw [hLb_len]; exact hk_le) (by rw [hLc_len]; exact hr_le) hL_le hU_ge with
    ⟨B1f, B2f, C1f, C2f, hBsp, hCsp, hB1c, hC1c, hvd⟩ |
    ⟨_, _, B1f, B2f, C1f, C2f, hBsp, hCsp, _, _, hdiff⟩ |
    ⟨_, hU0, _⟩
  · have hLb_sp : LbM = B1f + B2f := by rw [← hLb_coe, hBsp]
    have hLc_sp : LcM = C1f + C2f := by rw [← hLc_coe, hCsp]
    set B1 := p1B + B1f; set B2 := p2B + B2f; set C1 := p1C + C1f; set C2 := p2C + C2f
    have hBp_sp : Bp = B1 + B2 := by rw [hBp_eq, hLb_sp]; dsimp [B1, B2]; abel
    have hCp_sp : Cp = C1 + C2 := by rw [hCp_eq, hLc_sp]; dsimp [C1, C2]; abel
    have hcards : (B1.card + C1.card + 1 = p ∧ B2.card + C2.card + 1 = q) ∨
        (B1.card + C1.card + 1 = q ∧ B2.card + C2.card + 1 = p) := by
      have h1 : B1.card + C1.card + 1 = f1 := by
        simp only [B1, C1, Multiset.card_add, hB1c, hC1c, r]
        clear * - hp1_card hk_f1 hf1_ge4; omega
      have htot : B1.card + C1.card + 1 + (B2.card + C2.card + 1) = p + q := by
        have hBc := congrArg Multiset.card (show B = gw ::ₘ (B1 + B2) by rw [hB_eq, hBp_sp])
        have hCc := congrArg Multiset.card (show C = gv ::ₘ (C1 + C2) by rw [hC_eq, hCp_sp])
        simp only [Multiset.card_cons, Multiset.card_add] at hBc hCc
        clear * - hBC_pq hBc hCc; omega
      rcases hf1 with rfl | rfl
      · exact Or.inl ⟨h1, by clear * - h1 htot; omega⟩
      · exact Or.inr ⟨h1, by clear * - h1 htot; omega⟩
    have hT1_le : B1 + C1 ≤ p1B + p1C + LbM + LcM := by
      dsimp [B1, C1]; rw [show p1B + B1f + (p1C + C1f) = (p1B + p1C) + B1f + C1f by abel]
      exact add_le_add (add_le_add le_rfl (by rw [hLb_sp]; exact Multiset.le_add_right _ _)) (by rw [hLc_sp]; exact Multiset.le_add_right _ _)
    have hT2_le : B2 + C2 ≤ p2B + p2C + LbM + LcM := by
      dsimp [B2, C2]; rw [show p2B + B2f + (p2C + C2f) = (p2B + p2C) + B2f + C2f by abel]
      exact add_le_add (add_le_add le_rfl (by rw [hLb_sp]; exact Multiset.le_add_left _ _)) (by rw [hLc_sp]; exact Multiset.le_add_left _ _)
    have hp1_in : p1B + p1C ≤ B1 + C1 := by
      dsimp [B1, C1]; rw [show p1B + B1f + (p1C + C1f) = (p1B + p1C) + (B1f + C1f) by abel]
      exact Multiset.le_add_right _ _
    have hp2_in : p2B + p2C ≤ B2 + C2 := by
      dsimp [B2, C2]; rw [show p2B + B2f + (p2C + C2f) = (p2B + p2C) + (B2f + C2f) by abel]
      exact Multiset.le_add_right _ _
    have hvd' : ValidDelta gw gv ((C1.sum : ℤ) - (B1.sum : ℤ)) := by
      simpa [B1, C1, Multiset.sum_add] using hvd
    exact solve_2edge_of_validDelta_gv3 hgv3 hgvw (by rw [hB_eq, hBp_sp]) (by rw [hC_eq, hCp_sp])
      hB_sum hC_sum hpq_s hcards hB_ge2 hC_ge2 hvd'
      (Or.inr (Or.inr (nodiv_to_gcd_not_mem (Multiset.mem_of_le (le_trans hp1_le hp1_in) (Multiset.mem_cons_self _ _))
        (Multiset.mem_of_le (le_trans hp1_le hp1_in) (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))) hT1_le hnd1 _)))
      (Or.inr (Or.inr (nodiv_to_gcd_not_mem (Multiset.mem_of_le (le_trans hp2_le hp2_in) (Multiset.mem_cons_self _ _))
        (Multiset.mem_of_le (le_trans hp2_le hp2_in) (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))) hT2_le hnd2 _)))
  · -- Tie at gw - gv impossible mod g!
    exfalso
    have hB1g : (g : ℤ) ∣ (B1f.sum : ℤ) := Int.ofNat_dvd.mpr (Multiset.dvd_sum (fun x hx =>
      (hLb_g x (by rw [← hLb_coe, hBsp]; exact Multiset.mem_add.mpr (Or.inl hx))).1))
    have hC1g : (g : ℤ) ∣ (C1f.sum : ℤ) := Int.ofNat_dvd.mpr (Multiset.dvd_sum (fun y hy =>
      (hLc_g y (by rw [← hLc_coe, hCsp]; exact Multiset.mem_add.mpr (Or.inl hy))).1))
    apply hnd_wv
    have heq : ((p1C.sum : ℤ) - (p1B.sum : ℤ)) - ((gw : ℤ) - (gv : ℤ)) = (B1f.sum : ℤ) - (C1f.sum : ℤ) := by
      clear * - hdiff; omega
    rw [heq]; exact dvd_sub hB1g hC1g
  · -- Tie at 0 impossible mod g!
    exfalso
    rcases list_split_minSum (L := Lb) (k := k) (by rw [hLb_len]; exact hk_le) with ⟨B1f, B2f, hBsp, _, hB1s⟩
    rcases list_split_maxSum (L := Lc) (k := r) (by rw [hLc_len]; exact hr_le) with ⟨C1f, C2f, hCsp, _, hC1s⟩
    have hB1g : (g : ℤ) ∣ (B1f.sum : ℤ) := Int.ofNat_dvd.mpr (Multiset.dvd_sum (fun x hx =>
      (hLb_g x (by rw [← hLb_coe, hBsp]; exact Multiset.mem_add.mpr (Or.inl hx))).1))
    have hC1g : (g : ℤ) ∣ (C1f.sum : ℤ) := Int.ofNat_dvd.mpr (Multiset.dvd_sum (fun y hy =>
      (hLc_g y (by rw [← hLc_coe, hCsp]; exact Multiset.mem_add.mpr (Or.inl hy))).1))
    apply hnd_0
    have heq : (p1C.sum : ℤ) - (p1B.sum : ℤ) = (B1f.sum : ℤ) - (C1f.sum : ℤ) := by
      rw [hB1s, hC1s]; clear * - hU0; omega
    rw [heq]; exact dvd_sub hB1g hC1g

/-- 4-way self-pool `C_4` jump/boundary closer (`gw ≥ 3, gv ≥ 3, -1 ≤ s ≤ 1`, NOT requiring `gv ≤ gw`!):
    Handles BOTH `z1 < gw + s` and `ct > gw + s` on Tree 1, AND BOTH `y2 < gv + s` and `bt > gv + s` on Tree 2,
    using self-pool `NoDivIn` directly on each tree! -/

private lemma solve_c4_4way_self {d p q s_rem gw gv : ℕ} {s : ℤ}
    {B C Bp Cp B1 B2 C1 C2 : Multiset ℕ}
    (hgw3 : 3 ≤ gw) (hgv3 : 3 ≤ gv) (hs_lo : -1 ≤ s) (hs_hi : s ≤ 1)
    (hB_eq : B = gw ::ₘ Bp) (hC_eq : C = gv ::ₘ Cp)
    (hBp_sp : Bp = B1 + B2) (hCp_sp : Cp = C1 + C2)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hpq_s : p + q + s_rem = d)
    (hcards : (B1.card + C1.card + 1 = p ∧ B2.card + C2.card + 1 = q) ∨
      (B1.card + C1.card + 1 = q ∧ B2.card + C2.card + 1 = p))
    (hB_ge3 : ∀ x ∈ Bp, 3 ≤ x) (hC_ge3 : ∀ y ∈ Cp, 3 ≤ y)
    (hdiff : (C1.sum : ℤ) - (B1.sum : ℤ) = (gw : ℤ) + s)
    (hT1 : (∃ z1 ∈ C1, (z1 : ℤ) ≤ (gw : ℤ) + s - 1 ∧ C1.erase z1 ≠ 0 ∧
        ((B1 = 0 ∨ (C1.erase z1).card = 1) ∨ (gw : ℤ) + s - (z1 : ℤ) ≤ 2 ∨
          ∃ u1 v1, u1 ∈ B1 + C1.erase z1 ∧ v1 ∈ B1 + C1.erase z1 ∧ NoDivIn (B1 + C1.erase z1) u1 v1)) ∨
      (∃ ct ∈ C1, (gw : ℤ) + s + 1 ≤ (ct : ℤ) ∧ B1 ≠ 0 ∧
        ((C1.erase ct = 0 ∨ B1.card = 1) ∨ (ct : ℤ) - ((gw : ℤ) + s) ≤ 2 ∨
          ∃ u1 v1, u1 ∈ B1 + C1.erase ct ∧ v1 ∈ B1 + C1.erase ct ∧ NoDivIn (B1 + C1.erase ct) u1 v1)))
    (hT2 : (∃ y2 ∈ B2, (y2 : ℤ) ≤ (gv : ℤ) + s - 1 ∧ B2.erase y2 ≠ 0 ∧
        ((C2 = 0 ∨ (B2.erase y2).card = 1) ∨ (gv : ℤ) + s - (y2 : ℤ) ≤ 2 ∨
          ∃ u2 v2, u2 ∈ B2.erase y2 + C2 ∧ v2 ∈ B2.erase y2 + C2 ∧ NoDivIn (B2.erase y2 + C2) u2 v2)) ∨
      (∃ bt ∈ B2, (gv : ℤ) + s + 1 ≤ (bt : ℤ) ∧ C2 ≠ 0 ∧
        ((B2.erase bt = 0 ∨ C2.card = 1) ∨ (bt : ℤ) - ((gv : ℤ) + s) ≤ 2 ∨
          ∃ u2 v2, u2 ∈ B2.erase bt + C2 ∧ v2 ∈ B2.erase bt + C2 ∧ NoDivIn (B2.erase bt + C2) u2 v2))) :
    Realizable2 d p q s_rem B C := by
  have hB1_3 : ∀ x ∈ B1, 3 ≤ x := fun x hx => hB_ge3 x (by rw [hBp_sp]; exact Multiset.mem_add.mpr (Or.inl hx))
  have hB2_3 : ∀ x ∈ B2, 3 ≤ x := fun x hx => hB_ge3 x (by rw [hBp_sp]; exact Multiset.mem_add.mpr (Or.inr hx))
  have hC1_3 : ∀ y ∈ C1, 3 ≤ y := fun y hy => hC_ge3 y (by rw [hCp_sp]; exact Multiset.mem_add.mpr (Or.inl hy))
  have hC2_3 : ∀ y ∈ C2, 3 ≤ y := fun y hy => hC_ge3 y (by rw [hCp_sp]; exact Multiset.mem_add.mpr (Or.inr hy))
  have hB2C2 : (B2.sum : ℤ) - (C2.sum : ℤ) = (gv : ℤ) + s := by
    have hb := congrArg Multiset.sum (show B = gw ::ₘ (B1 + B2) by rw [hB_eq, hBp_sp])
    have hc := congrArg Multiset.sum (show C = gv ::ₘ (C1 + C2) by rw [hC_eq, hCp_sp])
    rw [hB_sum, Multiset.sum_cons, Multiset.sum_add] at hb
    rw [hC_sum, Multiset.sum_cons, Multiset.sum_add] at hc
    clear * - hb hc hdiff; omega
  have hmk_mt : ∀ (d0 ex : ℕ) (X Y : Multiset ℕ), 1 ≤ ex → Y ≠ 0 →
      (∀ x ∈ X, 3 ≤ x) → (∀ y ∈ Y, 3 ≤ y) → ex + X.sum = d0 → Y.sum = d0 →
      ((X = 0 ∨ Y.card = 1) ∨ ex ≤ 2 ∨ ∃ u v, u ∈ X + Y ∧ v ∈ X + Y ∧ NoDivIn (X + Y) u v) →
      HasMultiTree d0 (ex ::ₘ X) Y := by
    intro d0 ex X Y hex hY_ne hX3 hY3 hXs hYs hok
    have hX_pos : ∀ x ∈ X, 0 < x := fun x hx => by have := hX3 x hx; clear * - this; omega
    have hY_pos : ∀ y ∈ Y, 0 < y := fun y hy => by have := hY3 y hy; clear * - this; omega
    rcases hok with (rfl | hY1) | hex2 | ⟨u, v, hu, hv, hnd⟩
    · simp only [Multiset.sum_zero, add_zero] at hXs
      subst hXs; rw [← hYs]; exact hasMultiTree_singleton_star hY_ne hY_pos
    · rcases Multiset.card_eq_one.mp hY1 with ⟨y0, rfl⟩
      rw [Multiset.sum_singleton] at hYs; subst hYs
      have hpos : ∀ w ∈ ex ::ₘ X, 0 < w := fun w hw => by
        rcases Multiset.mem_cons.mp hw with rfl | hw; omega; exact hX_pos w hw
      have hmt := star_multiTree (L := ex ::ₘ X) Multiset.cons_ne_zero hpos
      have hs : (ex ::ₘ X).sum = y0 := by rw [Multiset.sum_cons]; exact hXs
      exact multiTree_cast hs (by simpa [hs] using hmt)
    · refine hasMultiTree_of_extra_lt_min hex hY_ne (fun w hw => ?_) hXs hYs
      rcases Multiset.mem_add.mp hw with h | h
      · have := hX3 w h; clear * - this hex2; omega
      · have := hY3 w h; clear * - this hex2; omega
    · exact nodiv_to_hasMultiTree hex hY_ne hX_pos hY_pos hXs hYs hu hv le_rfl hnd
  rcases hT1 with ⟨z1, hz1_mem, hz1_le, hC1'_ne, hT1_ok⟩ | ⟨ct, hct_mem, hct_ge, hB1_ne, hT1_ok⟩
  · -- Case 1: z1 ∈ C1, z1 ≤ gw + s - 1!
    set C1' := C1.erase z1
    have hz1_3 : 3 ≤ z1 := hC1_3 z1 hz1_mem
    have hC1_cons : C1 = z1 ::ₘ C1' := (Multiset.cons_erase hz1_mem).symm
    have hC1'_s : C1'.sum + z1 = C1.sum := by
      have := congrArg Multiset.sum hC1_cons; rw [Multiset.sum_cons] at this; clear * - this; omega
    have hC1'_c : C1'.card + 1 = C1.card := by
      have := congrArg Multiset.card hC1_cons; rw [Multiset.card_cons] at this; clear * - this; omega
    set w1 : ℕ := ((gw : ℤ) + s - (z1 : ℤ)).toNat
    set y1 : ℕ := ((z1 : ℤ) - s).toNat
    have hw1_eq : (w1 : ℤ) = (gw : ℤ) + s - (z1 : ℤ) := by dsimp [w1]; clear * - hz1_le; omega
    have hy1_eq : (y1 : ℤ) = (z1 : ℤ) - s := by dsimp [y1]; clear * - hz1_3 hs_hi; omega
    have hw1_ge1 : 1 ≤ w1 := by clear * - hw1_eq hz1_le; omega
    have hy1_ge2 : 2 ≤ y1 := by clear * - hy1_eq hz1_3 hs_hi; omega
    have hy1w1 : y1 + w1 = gw := by clear * - hw1_eq hy1_eq; omega
    have hT1_sum : w1 + B1.sum = C1'.sum := by clear * - hw1_eq hC1'_s hdiff; omega
    have hC1'_3 : ∀ y ∈ C1', 3 ≤ y := fun y hy => hC1_3 y (Multiset.mem_of_mem_erase hy)
    have ht1 : HasMultiTree C1'.sum (w1 ::ₘ B1) C1' := by
      refine hmk_mt C1'.sum w1 B1 C1' hw1_ge1 hC1'_ne hB1_3 hC1'_3 hT1_sum rfl ?_
      rcases hT1_ok with h0 | hw2 | ⟨u, v, hu, hv, hnd⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl (by clear * - hw1_eq hw2; omega))
      · exact Or.inr (Or.inr ⟨u, v, hu, hv, hnd⟩)
    have hd1_ge : B1.card + C1'.card ≤ C1'.sum := by
      have hgb := multiset_sum_ge_mul_card_comm hB1_3
      have hgc := multiset_sum_ge_mul_card_comm hC1'_3
      clear * - hgb hgc hT1_sum; omega
    rcases hT2 with ⟨y2, hy2_mem, hy2_le, hB2'_ne, hT2_ok⟩ | ⟨bt, hbt_mem, hbt_ge, hC2_ne, hT2_ok⟩
    · -- Subcase 1a: glue_c4_yz
      set B2' := B2.erase y2
      have hy2_3 : 3 ≤ y2 := hB2_3 y2 hy2_mem
      have hB2_cons : B2 = y2 ::ₘ B2' := (Multiset.cons_erase hy2_mem).symm
      have hB2'_s : B2'.sum + y2 = B2.sum := by
        have := congrArg Multiset.sum hB2_cons; rw [Multiset.sum_cons] at this; clear * - this; omega
      have hB2'_c : B2'.card + 1 = B2.card := by
        have := congrArg Multiset.card hB2_cons; rw [Multiset.card_cons] at this; clear * - this; omega
      set v2 : ℕ := ((gv : ℤ) + s - (y2 : ℤ)).toNat
      set z2 : ℕ := ((y2 : ℤ) - s).toNat
      have hv2_eq : (v2 : ℤ) = (gv : ℤ) + s - (y2 : ℤ) := by dsimp [v2]; clear * - hy2_le; omega
      have hz2_eq : (z2 : ℤ) = (y2 : ℤ) - s := by dsimp [z2]; clear * - hy2_3 hs_hi; omega
      have hv2_ge1 : 1 ≤ v2 := by clear * - hv2_eq hy2_le; omega
      have hz2_ge2 : 2 ≤ z2 := by clear * - hz2_eq hy2_3 hs_hi; omega
      have hz2v2 : z2 + v2 = gv := by clear * - hv2_eq hz2_eq; omega
      have hsum0 : y1 + y2 = z1 + z2 := by clear * - hy1_eq hz2_eq; omega
      have hT2_sum : v2 + C2.sum = B2'.sum := by clear * - hv2_eq hB2'_s hB2C2; omega
      have hB2'_3 : ∀ x ∈ B2', 3 ≤ x := fun x hx => hB2_3 x (Multiset.mem_of_mem_erase hx)
      have ht2 : HasMultiTree B2'.sum B2' (v2 ::ₘ C2) := by
        apply multiTree_symm
        refine hmk_mt B2'.sum v2 C2 B2' hv2_ge1 hB2'_ne hC2_3 hB2'_3 hT2_sum rfl ?_
        rcases hT2_ok with h0 | hv2' | ⟨u, v, hu, hv, hnd⟩
        · exact Or.inl h0
        · exact Or.inr (Or.inl (by clear * - hv2_eq hv2'; omega))
        · exact Or.inr (Or.inr ⟨u, v, by rwa [add_comm C2 B2'], by rwa [add_comm C2 B2'],
            fun t ht => hnd t (by rwa [add_comm B2' C2])⟩)
      have hB_eq' : B = (y1 + w1) ::ₘ y2 ::ₘ (B1 + B2') := by
        rw [hy1w1, hB_eq, hBp_sp, hB2_cons]; simp only [← Multiset.singleton_add]; abel
      have hC_eq' : C = z1 ::ₘ (z2 + v2) ::ₘ (C1' + C2) := by
        rw [hz2v2, hC_eq, hCp_sp, hC1_cons]; simp only [← Multiset.singleton_add]; abel
      have hd_eq : y1 + y2 + C1'.sum + B2'.sum = d := by
        have hb := congrArg Multiset.sum hB_eq'
        rw [hB_sum, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_add] at hb
        clear * - hb hT1_sum; omega
      have hd2_ge : B2'.card + C2.card ≤ B2'.sum := by
        have hgb := multiset_sum_ge_mul_card_comm hB2'_3
        have hgc := multiset_sum_ge_mul_card_comm hC2_3
        clear * - hgb hgc hT2_sum; omega
      rcases hcards with ⟨hcp, hcq⟩ | ⟨hcq, hcp⟩
      · exact glue_c4_yz hy1_ge2 (by clear * - hy2_3; omega) (by clear * - hz1_3; omega) hz2_ge2
          hsum0 hB_eq' hC_eq' hd_eq hpq_s (by clear * - hC1'_c hcp; omega) (by clear * - hB2'_c hcq; omega)
          hd1_ge hd2_ge ht1 ht2
      · exact realizable2_swap_pq (glue_c4_yz hy1_ge2 (by clear * - hy2_3; omega) (by clear * - hz1_3; omega) hz2_ge2
          hsum0 hB_eq' hC_eq' hd_eq (by clear * - hpq_s; omega) (by clear * - hC1'_c hcq; omega) (by clear * - hB2'_c hcp; omega)
          hd1_ge hd2_ge ht1 ht2)
    · -- Subcase 1b: glue_c4_yy
      set B2' := B2.erase bt
      have hB2_cons : B2 = bt ::ₘ B2' := (Multiset.cons_erase hbt_mem).symm
      have hB2'_s : B2'.sum + bt = B2.sum := by
        have := congrArg Multiset.sum hB2_cons; rw [Multiset.sum_cons] at this; clear * - this; omega
      have hB2'_c : B2'.card + 1 = B2.card := by
        have := congrArg Multiset.card hB2_cons; rw [Multiset.card_cons] at this; clear * - this; omega
      set y2 : ℕ := ((gv : ℤ) + s).toNat
      set w2 : ℕ := ((bt : ℤ) - ((gv : ℤ) + s)).toNat
      have hy2_eq : (y2 : ℤ) = (gv : ℤ) + s := by dsimp [y2]; clear * - hgv3 hs_lo; omega
      have hw2_eq : (w2 : ℤ) = (bt : ℤ) - ((gv : ℤ) + s) := by dsimp [w2]; clear * - hbt_ge; omega
      have hy2_ge2 : 2 ≤ y2 := by clear * - hy2_eq hgv3 hs_lo; omega
      have hw2_ge1 : 1 ≤ w2 := by clear * - hw2_eq hbt_ge; omega
      have hy2w2 : y2 + w2 = bt := by clear * - hy2_eq hw2_eq; omega
      have hsum0 : y1 + y2 = z1 + gv := by clear * - hy1_eq hy2_eq; omega
      have hT2_sum : w2 + B2'.sum = C2.sum := by clear * - hw2_eq hB2'_s hB2C2; omega
      have hB2'_3 : ∀ x ∈ B2', 3 ≤ x := fun x hx => hB2_3 x (Multiset.mem_of_mem_erase hx)
      have ht2 : HasMultiTree C2.sum (w2 ::ₘ B2') C2 := by
        refine hmk_mt C2.sum w2 B2' C2 hw2_ge1 hC2_ne hB2'_3 hC2_3 hT2_sum rfl ?_
        rcases hT2_ok with h0 | hw2' | ⟨u, v, hu, hv, hnd⟩
        · exact Or.inl h0
        · exact Or.inr (Or.inl (by clear * - hw2_eq hw2'; omega))
        · exact Or.inr (Or.inr ⟨u, v, hu, hv, hnd⟩)
      have hB_eq' : B = (y1 + w1) ::ₘ (y2 + w2) ::ₘ (B1 + B2') := by
        rw [hy1w1, hy2w2, hB_eq, hBp_sp, hB2_cons]; simp only [← Multiset.singleton_add]; abel
      have hC_eq' : C = z1 ::ₘ gv ::ₘ (C1' + C2) := by
        rw [hC_eq, hCp_sp, hC1_cons]; simp only [← Multiset.singleton_add]; abel
      have hd_eq : y1 + y2 + C1'.sum + C2.sum = d := by
        have hb := congrArg Multiset.sum hB_eq'
        rw [hB_sum, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_add] at hb
        clear * - hb hT1_sum hT2_sum; omega
      have hd2_ge : B2'.card + C2.card ≤ C2.sum := by
        have hgb := multiset_sum_ge_mul_card_comm hB2'_3
        have hgc := multiset_sum_ge_mul_card_comm hC2_3
        clear * - hgb hgc hT2_sum; omega
      rcases hcards with ⟨hcp, hcq⟩ | ⟨hcq, hcp⟩
      · exact glue_c4_yy hy1_ge2 hy2_ge2 (by clear * - hz1_3; omega) (by clear * - hgv3; omega)
          hsum0 hB_eq' hC_eq' hd_eq hpq_s (by clear * - hC1'_c hcp; omega) (by clear * - hB2'_c hcq; omega)
          hd1_ge hd2_ge ht1 ht2
      · exact realizable2_swap_pq (glue_c4_yy hy1_ge2 hy2_ge2 (by clear * - hz1_3; omega) (by clear * - hgv3; omega)
          hsum0 hB_eq' hC_eq' hd_eq (by clear * - hpq_s; omega) (by clear * - hC1'_c hcq; omega) (by clear * - hB2'_c hcp; omega)
          hd1_ge hd2_ge ht1 ht2)
  · -- Case 2: ct ∈ C1, ct ≥ gw + s + 1!
    set C1' := C1.erase ct
    have hC1_cons : C1 = ct ::ₘ C1' := (Multiset.cons_erase hct_mem).symm
    have hC1'_s : C1'.sum + ct = C1.sum := by
      have := congrArg Multiset.sum hC1_cons; rw [Multiset.sum_cons] at this; clear * - this; omega
    have hC1'_c : C1'.card + 1 = C1.card := by
      have := congrArg Multiset.card hC1_cons; rw [Multiset.card_cons] at this; clear * - this; omega
    set z2 : ℕ := ((gw : ℤ) + s).toNat
    set v2 : ℕ := ((ct : ℤ) - ((gw : ℤ) + s)).toNat
    have hz2_eq : (z2 : ℤ) = (gw : ℤ) + s := by dsimp [z2]; clear * - hgw3 hs_lo; omega
    have hv2_eq : (v2 : ℤ) = (ct : ℤ) - ((gw : ℤ) + s) := by dsimp [v2]; clear * - hct_ge; omega
    have hz2_ge2 : 2 ≤ z2 := by clear * - hz2_eq hgw3 hs_lo; omega
    have hv2_ge1 : 1 ≤ v2 := by clear * - hv2_eq hct_ge; omega
    have hz2v2 : z2 + v2 = ct := by clear * - hz2_eq hv2_eq; omega
    have hT1_sum : v2 + C1'.sum = B1.sum := by clear * - hv2_eq hC1'_s hdiff; omega
    have hC1'_3 : ∀ y ∈ C1', 3 ≤ y := fun y hy => hC1_3 y (Multiset.mem_of_mem_erase hy)
    have ht1 : HasMultiTree B1.sum B1 (v2 ::ₘ C1') := by
      apply multiTree_symm
      refine hmk_mt B1.sum v2 C1' B1 hv2_ge1 hB1_ne hC1'_3 hB1_3 hT1_sum rfl ?_
      rcases hT1_ok with h0 | hv2' | ⟨u, v, hu, hv, hnd⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl (by clear * - hv2_eq hv2'; omega))
      · exact Or.inr (Or.inr ⟨u, v, by rwa [add_comm C1' B1], by rwa [add_comm C1' B1],
          fun t ht => hnd t (by rwa [add_comm B1 C1'])⟩)
    have hd1_ge : B1.card + C1'.card ≤ B1.sum := by
      have hgb := multiset_sum_ge_mul_card_comm hB1_3
      have hgc := multiset_sum_ge_mul_card_comm hC1'_3
      clear * - hgb hgc hT1_sum; omega
    rcases hT2 with ⟨y2, hy2_mem, hy2_le, hB2'_ne, hT2_ok⟩ | ⟨bt, hbt_mem, hbt_ge, hC2_ne, hT2_ok⟩
    · -- Subcase 2a: swap B ↔ C and apply glue_c4_yy!
      apply realizable2_swap_bc
      set B2' := B2.erase y2
      have hy2_3 : 3 ≤ y2 := hB2_3 y2 hy2_mem
      have hB2_cons : B2 = y2 ::ₘ B2' := (Multiset.cons_erase hy2_mem).symm
      have hB2'_s : B2'.sum + y2 = B2.sum := by
        have := congrArg Multiset.sum hB2_cons; rw [Multiset.sum_cons] at this; clear * - this; omega
      have hB2'_c : B2'.card + 1 = B2.card := by
        have := congrArg Multiset.card hB2_cons; rw [Multiset.card_cons] at this; clear * - this; omega
      set w1 : ℕ := ((gv : ℤ) + s - (y2 : ℤ)).toNat
      set y1 : ℕ := ((y2 : ℤ) - s).toNat
      have hw1_eq : (w1 : ℤ) = (gv : ℤ) + s - (y2 : ℤ) := by dsimp [w1]; clear * - hy2_le; omega
      have hy1_eq : (y1 : ℤ) = (y2 : ℤ) - s := by dsimp [y1]; clear * - hy2_3 hs_hi; omega
      have hw1_ge1 : 1 ≤ w1 := by clear * - hw1_eq hy2_le; omega
      have hy1_ge2 : 2 ≤ y1 := by clear * - hy1_eq hy2_3 hs_hi; omega
      have hy1w1 : y1 + w1 = gv := by clear * - hw1_eq hy1_eq; omega
      have hsum0 : y1 + z2 = y2 + gw := by clear * - hy1_eq hz2_eq; omega
      have hT2_sum : w1 + C2.sum = B2'.sum := by clear * - hw1_eq hB2'_s hB2C2; omega
      have hB2'_3 : ∀ x ∈ B2', 3 ≤ x := fun x hx => hB2_3 x (Multiset.mem_of_mem_erase hx)
      have ht2 : HasMultiTree B2'.sum (w1 ::ₘ C2) B2' := by
        refine hmk_mt B2'.sum w1 C2 B2' hw1_ge1 hB2'_ne hC2_3 hB2'_3 hT2_sum rfl ?_
        rcases hT2_ok with h0 | hw1' | ⟨u, v, hu, hv, hnd⟩
        · exact Or.inl h0
        · exact Or.inr (Or.inl (by clear * - hw1_eq hw1'; omega))
        · exact Or.inr (Or.inr ⟨u, v, by rwa [add_comm C2 B2'], by rwa [add_comm C2 B2'],
            fun t ht => hnd t (by rwa [add_comm B2' C2])⟩)
      have hC_eq' : C = (y1 + w1) ::ₘ (z2 + v2) ::ₘ (C2 + C1') := by
        rw [hy1w1, hz2v2, hC_eq, hCp_sp, hC1_cons]; simp only [← Multiset.singleton_add]; abel
      have hB_eq' : B = y2 ::ₘ gw ::ₘ (B2' + B1) := by
        rw [hB_eq, hBp_sp, hB2_cons]; simp only [← Multiset.singleton_add]; abel
      have hd_eq : y1 + z2 + B2'.sum + B1.sum = d := by
        have hc := congrArg Multiset.sum hC_eq'
        rw [hC_sum, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_add] at hc
        clear * - hc hT2_sum hT1_sum; omega
      have hd2_ge : C2.card + B2'.card ≤ B2'.sum := by
        have hgb := multiset_sum_ge_mul_card_comm hB2'_3
        have hgc := multiset_sum_ge_mul_card_comm hC2_3
        clear * - hgb hgc hT2_sum; omega
      have ht1' : HasMultiTree B1.sum (v2 ::ₘ C1') B1 := multiTree_symm ht1
      rcases hcards with ⟨hcp, hcq⟩ | ⟨hcq, hcp⟩
      · exact realizable2_swap_pq (glue_c4_yy hy1_ge2 hz2_ge2 (by clear * - hy2_3; omega) (by clear * - hgw3; omega)
          hsum0 hC_eq' hB_eq' hd_eq (by clear * - hpq_s; omega) (by clear * - hB2'_c hcq; omega) (by clear * - hC1'_c hcp; omega)
          hd2_ge (by clear * - hd1_ge; omega) ht2 ht1')
      · exact glue_c4_yy hy1_ge2 hz2_ge2 (by clear * - hy2_3; omega) (by clear * - hgw3; omega)
          hsum0 hC_eq' hB_eq' hd_eq hpq_s (by clear * - hB2'_c hcp; omega) (by clear * - hC1'_c hcq; omega)
          hd2_ge (by clear * - hd1_ge; omega) ht2 ht1'
    · -- Subcase 2b: glue_c4_yz with y1+w1 = bt, y2 = gw, z1 = gv, z2+v2 = ct!
      set B2' := B2.erase bt
      have hB2_cons : B2 = bt ::ₘ B2' := (Multiset.cons_erase hbt_mem).symm
      have hB2'_s : B2'.sum + bt = B2.sum := by
        have := congrArg Multiset.sum hB2_cons; rw [Multiset.sum_cons] at this; clear * - this; omega
      have hB2'_c : B2'.card + 1 = B2.card := by
        have := congrArg Multiset.card hB2_cons; rw [Multiset.card_cons] at this; clear * - this; omega
      set y1 : ℕ := ((gv : ℤ) + s).toNat
      set w1 : ℕ := ((bt : ℤ) - ((gv : ℤ) + s)).toNat
      have hy1_eq : (y1 : ℤ) = (gv : ℤ) + s := by dsimp [y1]; clear * - hgv3 hs_lo; omega
      have hw1_eq : (w1 : ℤ) = (bt : ℤ) - ((gv : ℤ) + s) := by dsimp [w1]; clear * - hbt_ge; omega
      have hy1_ge2 : 2 ≤ y1 := by clear * - hy1_eq hgv3 hs_lo; omega
      have hw1_ge1 : 1 ≤ w1 := by clear * - hw1_eq hbt_ge; omega
      have hy1w1 : y1 + w1 = bt := by clear * - hy1_eq hw1_eq; omega
      have hsum0 : y1 + gw = gv + z2 := by clear * - hy1_eq hz2_eq; omega
      have hT2_sum : w1 + B2'.sum = C2.sum := by clear * - hw1_eq hB2'_s hB2C2; omega
      have hB2'_3 : ∀ x ∈ B2', 3 ≤ x := fun x hx => hB2_3 x (Multiset.mem_of_mem_erase hx)
      have ht2 : HasMultiTree C2.sum (w1 ::ₘ B2') C2 := by
        refine hmk_mt C2.sum w1 B2' C2 hw1_ge1 hC2_ne hB2'_3 hC2_3 hT2_sum rfl ?_
        rcases hT2_ok with h0 | hw1' | ⟨u, v, hu, hv, hnd⟩
        · exact Or.inl h0
        · exact Or.inr (Or.inl (by clear * - hw1_eq hw1'; omega))
        · exact Or.inr (Or.inr ⟨u, v, hu, hv, hnd⟩)
      have hB_eq' : B = (y1 + w1) ::ₘ gw ::ₘ (B2' + B1) := by
        rw [hy1w1, hB_eq, hBp_sp, hB2_cons]; simp only [← Multiset.singleton_add]; abel
      have hC_eq' : C = gv ::ₘ (z2 + v2) ::ₘ (C2 + C1') := by
        rw [hz2v2, hC_eq, hCp_sp, hC1_cons]; simp only [← Multiset.singleton_add]; abel
      have hd_eq : y1 + gw + C2.sum + B1.sum = d := by
        have hb := congrArg Multiset.sum hB_eq'
        rw [hB_sum, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_add] at hb
        clear * - hb hT2_sum; omega
      have hd2_ge : B2'.card + C2.card ≤ C2.sum := by
        have hgb := multiset_sum_ge_mul_card_comm hB2'_3
        have hgc := multiset_sum_ge_mul_card_comm hC2_3
        clear * - hgb hgc hT2_sum; omega
      rcases hcards with ⟨hcp, hcq⟩ | ⟨hcq, hcp⟩
      · exact realizable2_swap_pq (glue_c4_yz hy1_ge2 (by clear * - hgw3; omega) (by clear * - hgv3; omega) hz2_ge2
          hsum0 hB_eq' hC_eq' hd_eq (by clear * - hpq_s; omega) (by clear * - hB2'_c hcq; omega) (by clear * - hC1'_c hcp; omega)
          hd2_ge hd1_ge ht2 ht1)
      · exact glue_c4_yz hy1_ge2 (by clear * - hgw3; omega) (by clear * - hgv3; omega) hz2_ge2
          hsum0 hB_eq' hC_eq' hd_eq hpq_s (by clear * - hB2'_c hcp; omega) (by clear * - hC1'_c hcq; omega)
          hd2_ge hd1_ge ht2 ht1

/-- Universal mod-`g` 2-pair Helly + overlap + 4-way jump driver.
    Closes EVERY overlap unconditionally (zero ties mod `g`), and closes EVERY jump via `solve_c4_4way_self`
    provided either `L(k)` has `c0 ≠ gw + sL ∧ b0 ≠ gv + sL` OR `U(k + 1)` has `c0 ≠ gw + sU ∧ b0 ≠ gv + sU`. -/

private lemma aag_mod_g_2pair_run {d p q s gw gv f1 g a1 b1 a2 b2 : ℕ}
    {B C Bp Cp p1B p1C p2B p2C LbM LcM : Multiset ℕ}
    (_hg3 : 3 ≤ g) (hgv3 : 3 ≤ gv) (hgvw : gv ≤ gw) (hp4 : 4 ≤ p) (hpq : p ≤ q) (hf1 : f1 = p ∨ f1 = q)
    (hB_eq : B = gw ::ₘ Bp) (hC_eq : C = gv ::ₘ Cp)
    (hBp_eq : Bp = p1B + p2B + LbM) (hCp_eq : Cp = p1C + p2C + LcM)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hpq_s : p + q + s = d)
    (hBC_pq : B.card + C.card = p + q)
    (hB_ge3 : ∀ x ∈ Bp, 3 ≤ x) (hC_ge3 : ∀ y ∈ Cp, 3 ≤ y)
    (hLb_g : ∀ x ∈ LbM, g ∣ x ∧ x ≤ gw) (hLc_g : ∀ y ∈ LcM, g ∣ y ∧ y ≤ gv)
    (hp1_card : p1B.card + p1C.card = 2) (hp2_card : p2B.card + p2C.card = 2)
    (hp1_le : a1 ::ₘ b1 ::ₘ 0 ≤ p1B + p1C) (hnd1 : NoDivIn (p1B + p1C + LbM + LcM) a1 b1)
    (hp2_le : a2 ::ₘ b2 ::ₘ 0 ≤ p2B + p2C) (hnd2 : NoDivIn (p2B + p2C + LbM + LcM) a2 b2)
    (hnd_0 : ¬ ((g : ℤ) ∣ ((p1C.sum : ℤ) - (p1B.sum : ℤ))))
    (hnd_wv : ¬ ((g : ℤ) ∣ (((p1C.sum : ℤ) - (p1B.sum : ℤ)) - ((gw : ℤ) - (gv : ℤ)))))
    (hL_hi : (p1C.sum + minSum (LcM.sort (· ≤ ·)) (f1 - 3 - min (f1 - 3) LbM.card) : ℤ) -
      (p1B.sum + maxSum (LbM.sort (· ≤ ·)) (min (f1 - 3) LbM.card) : ℤ) ≤ (gw : ℤ) - 2)
    (hU_lo : -((gv : ℤ) - 2) ≤ (p1C.sum + maxSum (LcM.sort (· ≤ ·)) (f1 - 3 - (f1 - 3 - min (f1 - 3) LcM.card)) : ℤ) -
      (p1B.sum + minSum (LbM.sort (· ≤ ·)) (f1 - 3 - min (f1 - 3) LcM.card) : ℤ))
    (hjump_ok : ∀ (b0 c0 : ℕ) (sL sU : ℤ),
      b0 ∈ LbM → c0 ∈ LcM → -1 ≤ sL → -1 ≤ sU → sL + sU ≤ ((b0 : ℤ) - (gw : ℤ)) + ((c0 : ℤ) - (gv : ℤ)) →
      ((g : ℤ) ∣ (((gw : ℤ) + sL) - ((p1C.sum : ℤ) - (p1B.sum : ℤ)))) →
      ((g : ℤ) ∣ (-((gv : ℤ) + sU) - ((p1C.sum : ℤ) - (p1B.sum : ℤ)))) →
      ((c0 : ℤ) ≠ (gw : ℤ) + sL ∧ (b0 : ℤ) ≠ (gv : ℤ) + sL) ∨
      ((c0 : ℤ) ≠ (gw : ℤ) + sU ∧ (b0 : ℤ) ≠ (gv : ℤ) + sU)) :
    Realizable2 d p q s B C := by
  have hcard_tot : LbM.card + LcM.card + 6 = p + q := by
    have hb := congrArg Multiset.card (show B = gw ::ₘ (p1B + p2B + LbM) by rw [hB_eq, hBp_eq])
    have hc := congrArg Multiset.card (show C = gv ::ₘ (p1C + p2C + LcM) by rw [hC_eq, hCp_eq])
    simp only [Multiset.card_cons, Multiset.card_add] at hb hc
    clear * - hb hc hBC_pq hp1_card hp2_card; omega
  set k_lo := f1 - 3 - min (f1 - 3) LcM.card
  set k_hi := min (f1 - 3) LbM.card
  have hk_lohi : k_lo ≤ k_hi := by
    dsimp [k_lo, k_hi]; rcases hf1 with rfl | rfl <;> (clear * - hcard_tot hp4 hpq; omega)
  rcases helly_1d_or_jump hk_lohi
    (fun k => (p1C.sum + minSum (LcM.sort (· ≤ ·)) (f1 - 3 - k) : ℤ) -
      (p1B.sum + maxSum (LbM.sort (· ≤ ·)) k : ℤ) ≤ (gw : ℤ) - 2)
    (fun k => -((gv : ℤ) - 2) ≤ (p1C.sum + maxSum (LcM.sort (· ≤ ·)) (f1 - 3 - k) : ℤ) -
      (p1B.sum + minSum (LbM.sort (· ≤ ·)) k : ℤ)) hL_hi hU_lo with
    ⟨k, hk1, hk2, hLk, hUk⟩ | ⟨k, hk1, hk2, hL_gt, hU_lt⟩
  · exact solve_2pair_self_mod_g hgv3 hgvw hp4 hpq hf1 hB_eq hC_eq hBp_eq hCp_eq
      hB_sum hC_sum hpq_s hBC_pq hB_ge3 hC_ge3 hLb_g hLc_g hp1_card hp2_card hp1_le hnd1 hp2_le hnd2
      hnd_0 hnd_wv (le_trans hk2 (Nat.min_le_right _ _)) (by dsimp [k_lo] at hk1; clear * - hk1; omega)
      (le_trans hk2 (Nat.min_le_left _ _)) hLk hUk
  · -- Jump at k: L(k) ≥ gw - 1, U(k + 1) ≤ -(gv - 1)!
    set Lb := LbM.sort (· ≤ ·); set Lc := LcM.sort (· ≤ ·)
    have hLb_len : Lb.length = LbM.card := Multiset.length_sort (· ≤ ·)
    have hLc_len : Lc.length = LcM.card := Multiset.length_sort (· ≤ ·)
    have hLb_s : Lb.Pairwise (· ≤ ·) := Multiset.pairwise_sort LbM (· ≤ ·)
    have hLc_s : Lc.Pairwise (· ≤ ·) := Multiset.pairwise_sort LcM (· ≤ ·)
    have hLb_coe : (Lb : Multiset ℕ) = LbM := Multiset.sort_eq LbM (· ≤ ·)
    have hLc_coe : (Lc : Multiset ℕ) = LcM := Multiset.sort_eq LcM (· ≤ ·)
    set r := f1 - 3 - k
    have hk_lt_Lb : k < Lb.length := by rw [hLb_len]; exact lt_of_lt_of_le hk2 (Nat.min_le_right _ _)
    have hk_lt_m1 : k < f1 - 3 := lt_of_lt_of_le hk2 (Nat.min_le_left _ _)
    have hr_ge1 : 1 ≤ r := by dsimp [r]; clear * - hk_lt_m1; omega
    have hr_le_Lc : r ≤ Lc.length := by rw [hLc_len]; dsimp [r, k_lo] at hk1 ⊢; clear * - hk1; omega
    have hr_sub : f1 - 3 - (k + 1) = r - 1 := by dsimp [r]; clear * - hk_lt_m1; omega
    have hLb_pos : 0 < Lb.length := by clear * - hk_lt_Lb; omega
    have hLc_pos : 0 < Lc.length := by clear * - hr_ge1 hr_le_Lc; omega
    set b0 := Lb[0]'hLb_pos; set c0 := Lc[0]'hLc_pos
    have hb0_in : b0 ∈ LbM := (Multiset.mem_sort (· ≤ ·)).mp (List.getElem_mem hLb_pos)
    have hc0_in : c0 ∈ LcM := (Multiset.mem_sort (· ≤ ·)).mp (List.getElem_mem hLc_pos)
    have hstepB : minSum Lb (k + 1) ≤ b0 + maxSum Lb k := by
      have := minSum_succ_le_head_add_maxSum hLb_s hk_lt_Lb; clear * - this; omega
    have hstepC : minSum Lc r ≤ c0 + maxSum Lc (r - 1) := by
      have h1 := minSum_succ_le_head_add_maxSum hLc_s (show r - 1 < Lc.length by clear * - hr_ge1 hr_le_Lc; omega)
      rw [show r - 1 + 1 = r by clear * - hr_ge1; omega] at h1; clear * - h1; omega
    set sL : ℤ := (p1C.sum + minSum Lc r : ℤ) - (p1B.sum + maxSum Lb k : ℤ) - (gw : ℤ)
    set sU : ℤ := -((p1C.sum + maxSum Lc (r - 1) : ℤ) - (p1B.sum + minSum Lb (k + 1) : ℤ)) - (gv : ℤ)
    have hsL_lo : -1 ≤ sL := by dsimp [sL]; clear * - hL_gt; omega
    have hsU_lo : -1 ≤ sU := by dsimp [sU]; rw [← hr_sub]; clear * - hU_lt; omega
    have hsum_s : sL + sU ≤ ((b0 : ℤ) - (gw : ℤ)) + ((c0 : ℤ) - (gv : ℤ)) := by
      dsimp [sL, sU]; clear * - hstepB hstepC; omega
    have hsL_hi : sL ≤ 1 := by
      have h1 := (hLb_g b0 hb0_in).2; have h2 := (hLc_g c0 hc0_in).2
      clear * - hsum_s hsU_lo h1 h2; omega
    have hsU_hi : sU ≤ 1 := by
      have h1 := (hLb_g b0 hb0_in).2; have h2 := (hLc_g c0 hc0_in).2
      clear * - hsum_s hsL_lo h1 h2; omega
    have hg_div_minB : ∀ m, g ∣ minSum Lb m := fun m => by
      unfold minSum; exact List.dvd_sum (fun x hx => (hLb_g x ((Multiset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hx))).1)
    have hg_div_maxB : ∀ m, g ∣ maxSum Lb m := fun m => by
      unfold maxSum; exact List.dvd_sum (fun x hx => (hLb_g x ((Multiset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_drop hx))).1)
    have hg_div_minC : ∀ m, g ∣ minSum Lc m := fun m => by
      unfold minSum; exact List.dvd_sum (fun y hy => (hLc_g y ((Multiset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hy))).1)
    have hg_div_maxC : ∀ m, g ∣ maxSum Lc m := fun m => by
      unfold maxSum; exact List.dvd_sum (fun y hy => (hLc_g y ((Multiset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_drop hy))).1)
    have hmodL : (g : ℤ) ∣ (((gw : ℤ) + sL) - ((p1C.sum : ℤ) - (p1B.sum : ℤ))) := by
      have heq : ((gw : ℤ) + sL) - ((p1C.sum : ℤ) - (p1B.sum : ℤ)) = (minSum Lc r : ℤ) - (maxSum Lb k : ℤ) := by
        dsimp [sL]; ring
      rw [heq]; exact dvd_sub (Int.ofNat_dvd.mpr (hg_div_minC r)) (Int.ofNat_dvd.mpr (hg_div_maxB k))
    have hmodU : (g : ℤ) ∣ (-((gv : ℤ) + sU) - ((p1C.sum : ℤ) - (p1B.sum : ℤ))) := by
      have heq : -((gv : ℤ) + sU) - ((p1C.sum : ℤ) - (p1B.sum : ℤ)) = (maxSum Lc (r - 1) : ℤ) - (minSum Lb (k + 1) : ℤ) := by
        dsimp [sU]; ring
      rw [heq]; exact dvd_sub (Int.ofNat_dvd.mpr (hg_div_maxC (r - 1))) (Int.ofNat_dvd.mpr (hg_div_minB (k + 1)))
    rcases hjump_ok b0 c0 sL sU hb0_in hc0_in hsL_lo hsU_lo hsum_s hmodL hmodU with ⟨hc0_ne, hb0_ne⟩ | ⟨hc0_ne, hb0_ne⟩
    · -- Close on L(k) via solve_c4_4way_self!
      set B1Lf : Multiset ℕ := (Lb.drop (Lb.length - k) : Multiset ℕ)
      set B2Lf : Multiset ℕ := (Lb.take (Lb.length - k) : Multiset ℕ)
      set C1Lf : Multiset ℕ := (Lc.take r : Multiset ℕ)
      set C2Lf : Multiset ℕ := (Lc.drop r : Multiset ℕ)
      have hB_sp : LbM = B1Lf + B2Lf := by rw [add_comm]; dsimp [B1Lf, B2Lf]; rw [List.take_append_drop, hLb_coe]
      have hC_sp : LcM = C1Lf + C2Lf := by dsimp [C1Lf, C2Lf]; rw [List.take_append_drop, hLc_coe]
      set B1L := p1B + B1Lf; set B2L := p2B + B2Lf; set C1L := p1C + C1Lf; set C2L := p2C + C2Lf
      have hBp_L : Bp = B1L + B2L := by rw [hBp_eq, hB_sp]; dsimp [B1L, B2L]; abel
      have hCp_L : Cp = C1L + C2L := by rw [hCp_eq, hC_sp]; dsimp [C1L, C2L]; abel
      have hdiff_L : (C1L.sum : ℤ) - (B1L.sum : ℤ) = (gw : ℤ) + sL := by
        have h1 : B1Lf.sum = maxSum Lb k := rfl
        have h2 : C1Lf.sum = minSum Lc r := rfl
        simp only [B1L, C1L, Multiset.sum_add, h1, h2]; dsimp [sL]; omega
      have hB2C2 : (B2L.sum : ℤ) - (C2L.sum : ℤ) = (gv : ℤ) + sL := by
        have hb := congrArg Multiset.sum (show B = gw ::ₘ (B1L + B2L) by rw [hB_eq, hBp_L])
        have hc := congrArg Multiset.sum (show C = gv ::ₘ (C1L + C2L) by rw [hC_eq, hCp_L])
        rw [hB_sum, Multiset.sum_cons, Multiset.sum_add] at hb
        rw [hC_sum, Multiset.sum_cons, Multiset.sum_add] at hc
        clear * - hb hc hdiff_L; omega
      have hcards_L : (B1L.card + C1L.card + 1 = p ∧ B2L.card + C2L.card + 1 = q) ∨
          (B1L.card + C1L.card + 1 = q ∧ B2L.card + C2L.card + 1 = p) := by
        have h1 : B1L.card + C1L.card + 1 = f1 := by
          have hcB : B1Lf.card = k := by dsimp [B1Lf]; rw [List.length_drop]; clear * - hk_lt_Lb; omega
          have hcC : C1Lf.card = r := by dsimp [C1Lf]; rw [List.length_take]; clear * - hr_le_Lc; omega
          simp only [B1L, C1L, Multiset.card_add, hcB, hcC]; dsimp [r]; clear * - hp1_card hk_lt_m1 hp4 hpq hf1; omega
        have htot : B1L.card + C1L.card + 1 + (B2L.card + C2L.card + 1) = p + q := by
          have hb := congrArg Multiset.card (show B = gw ::ₘ (B1L + B2L) by rw [hB_eq, hBp_L])
          have hc := congrArg Multiset.card (show C = gv ::ₘ (C1L + C2L) by rw [hC_eq, hCp_L])
          simp only [Multiset.card_cons, Multiset.card_add] at hb hc; clear * - hb hc hBC_pq; omega
        rcases hf1 with rfl | rfl
        · exact Or.inl ⟨h1, by clear * - h1 htot; omega⟩
        · exact Or.inr ⟨h1, by clear * - h1 htot; omega⟩
      have hc0_C1Lf : c0 ∈ C1Lf := head_mem_take_coe (by clear * - hr_ge1; omega) hLc_pos
      have hb0_B2Lf : b0 ∈ B2Lf := head_mem_take_coe (by clear * - hk_lt_Lb; omega) hLb_pos
      have hp1_in_C1' : a1 ∈ B1L + C1L.erase c0 ∧ b1 ∈ B1L + C1L.erase c0 ∧
          NoDivIn (B1L + C1L.erase c0) a1 b1 := by
        have h1 : B1L + C1L.erase c0 = (p1B + p1C) + (B1Lf + C1Lf.erase c0) := by
          dsimp [B1L, C1L]; rw [Multiset.erase_add_right_pos p1C hc0_C1Lf]; abel
        have hle : B1L + C1L.erase c0 ≤ p1B + p1C + LbM + LcM := by
          rw [h1, show p1B + p1C + LbM + LcM = (p1B + p1C) + (LbM + LcM) by abel]
          exact add_le_add le_rfl (add_le_add (by rw [hB_sp]; exact Multiset.le_add_right _ _)
            (le_trans (Multiset.erase_le c0 C1Lf) (by rw [hC_sp]; exact Multiset.le_add_right _ _)))
        refine ⟨by rw [h1]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_of_le hp1_le (Multiset.mem_cons_self _ _))),
          by rw [h1]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_of_le hp1_le (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))),
          fun t ht => hnd1 t (Multiset.mem_of_le hle ht)⟩
      have hp2_in_B2' : a2 ∈ B2L.erase b0 + C2L ∧ b2 ∈ B2L.erase b0 + C2L ∧
          NoDivIn (B2L.erase b0 + C2L) a2 b2 := by
        have h1 : B2L.erase b0 + C2L = (p2B + p2C) + (B2Lf.erase b0 + C2Lf) := by
          dsimp [B2L, C2L]; rw [Multiset.erase_add_right_pos p2B hb0_B2Lf]; abel
        have hle : B2L.erase b0 + C2L ≤ p2B + p2C + LbM + LcM := by
          rw [h1, show p2B + p2C + LbM + LcM = (p2B + p2C) + (LbM + LcM) by abel]
          exact add_le_add le_rfl (add_le_add (le_trans (Multiset.erase_le b0 B2Lf) (by rw [hB_sp]; exact Multiset.le_add_left _ _))
            (by rw [hC_sp]; exact Multiset.le_add_left _ _))
        refine ⟨by rw [h1]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_of_le hp2_le (Multiset.mem_cons_self _ _))),
          by rw [h1]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_of_le hp2_le (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))),
          fun t ht => hnd2 t (Multiset.mem_of_le hle ht)⟩
      refine solve_c4_4way_self (by clear * - hgv3 hgvw; omega) hgv3 hsL_lo hsL_hi
        hB_eq hC_eq hBp_L hCp_L hB_sum hC_sum hpq_s hcards_L hB_ge3 hC_ge3 hdiff_L ?_ ?_
      · by_cases hlt : (c0 : ℤ) ≤ (gw : ℤ) + sL - 1
        · left; refine ⟨c0, Multiset.mem_add.mpr (Or.inr hc0_C1Lf), hlt, ?_, Or.inr (Or.inr ⟨a1, b1, hp1_in_C1'⟩)⟩
          intro h0; have hC1s : C1L.sum = c0 := by
            have := congrArg Multiset.sum (Multiset.cons_erase (show c0 ∈ C1L from Multiset.mem_add.mpr (Or.inr hc0_C1Lf))).symm
            rw [h0, Multiset.sum_cons, Multiset.sum_zero, add_zero] at this; exact this
          clear * - hdiff_L hC1s hlt; omega
        · right; refine ⟨c0, Multiset.mem_add.mpr (Or.inr hc0_C1Lf), by clear * - hlt hc0_ne; omega, ?_, Or.inr (Or.inr ⟨a1, b1, hp1_in_C1'⟩)⟩
          intro h0; rw [h0, Multiset.sum_zero] at hdiff_L
          have h1 : c0 ≤ C1L.sum := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) c0 (Multiset.mem_add.mpr (Or.inr hc0_C1Lf))
          clear * - h1 hdiff_L hlt hc0_ne; omega
      · by_cases hlt : (b0 : ℤ) ≤ (gv : ℤ) + sL - 1
        · left; refine ⟨b0, Multiset.mem_add.mpr (Or.inr hb0_B2Lf), hlt, ?_, Or.inr (Or.inr ⟨a2, b2, hp2_in_B2'⟩)⟩
          intro h0; have hB2s : B2L.sum = b0 := by
            have := congrArg Multiset.sum (Multiset.cons_erase (show b0 ∈ B2L from Multiset.mem_add.mpr (Or.inr hb0_B2Lf))).symm
            rw [h0, Multiset.sum_cons, Multiset.sum_zero, add_zero] at this; exact this
          clear * - hB2C2 hB2s hlt; omega
        · right; refine ⟨b0, Multiset.mem_add.mpr (Or.inr hb0_B2Lf), by clear * - hlt hb0_ne; omega, ?_, Or.inr (Or.inr ⟨a2, b2, hp2_in_B2'⟩)⟩
          intro h0; rw [h0, Multiset.sum_zero] at hB2C2
          have h1 : b0 ≤ B2L.sum := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) b0 (Multiset.mem_add.mpr (Or.inr hb0_B2Lf))
          clear * - h1 hB2C2 hlt hb0_ne; omega
    · -- Close on U(k + 1) via solve_c4_4way_self (swapping T1 <-> T2)!
      set B1Uf : Multiset ℕ := (Lb.take (k + 1) : Multiset ℕ)
      set B2Uf : Multiset ℕ := (Lb.drop (k + 1) : Multiset ℕ)
      set C1Uf : Multiset ℕ := (Lc.drop (Lc.length - (r - 1)) : Multiset ℕ)
      set C2Uf : Multiset ℕ := (Lc.take (Lc.length - (r - 1)) : Multiset ℕ)
      have hB_sp : LbM = B1Uf + B2Uf := by dsimp [B1Uf, B2Uf]; rw [List.take_append_drop, hLb_coe]
      have hC_sp : LcM = C1Uf + C2Uf := by rw [add_comm]; dsimp [C1Uf, C2Uf]; rw [List.take_append_drop, hLc_coe]
      set B1U := p1B + B1Uf; set B2U := p2B + B2Uf; set C1U := p1C + C1Uf; set C2U := p2C + C2Uf
      have hBp_U : Bp = B2U + B1U := by rw [hBp_eq, hB_sp]; dsimp [B1U, B2U]; abel
      have hCp_U : Cp = C2U + C1U := by rw [hCp_eq, hC_sp]; dsimp [C1U, C2U]; abel
      have hB1C1_U : (C1U.sum : ℤ) - (B1U.sum : ℤ) = -((gv : ℤ) + sU) := by
        have h1 : B1Uf.sum = minSum Lb (k + 1) := rfl
        have h2 : C1Uf.sum = maxSum Lc (r - 1) := rfl
        simp only [B1U, C1U, Multiset.sum_add, h1, h2]; dsimp [sU]; omega
      have hdiff_U : (C2U.sum : ℤ) - (B2U.sum : ℤ) = (gw : ℤ) + sU := by
        have hb := congrArg Multiset.sum (show B = gw ::ₘ (B2U + B1U) by rw [hB_eq, hBp_U])
        have hc := congrArg Multiset.sum (show C = gv ::ₘ (C2U + C1U) by rw [hC_eq, hCp_U])
        rw [hB_sum, Multiset.sum_cons, Multiset.sum_add] at hb
        rw [hC_sum, Multiset.sum_cons, Multiset.sum_add] at hc
        clear * - hb hc hB1C1_U; omega
      have hcards_U : (B2U.card + C2U.card + 1 = p ∧ B1U.card + C1U.card + 1 = q) ∨
          (B2U.card + C2U.card + 1 = q ∧ B1U.card + C1U.card + 1 = p) := by
        have h1 : B1U.card + C1U.card + 1 = f1 := by
          have hcB : B1Uf.card = k + 1 := by dsimp [B1Uf]; rw [List.length_take]; clear * - hk_lt_Lb; omega
          have hcC : C1Uf.card = r - 1 := by dsimp [C1Uf]; rw [List.length_drop]; clear * - hr_ge1 hr_le_Lc; omega
          simp only [B1U, C1U, Multiset.card_add, hcB, hcC]; dsimp [r]; clear * - hp1_card hk_lt_m1 hp4 hpq hf1; omega
        have htot : B2U.card + C2U.card + 1 + (B1U.card + C1U.card + 1) = p + q := by
          have hb := congrArg Multiset.card (show B = gw ::ₘ (B2U + B1U) by rw [hB_eq, hBp_U])
          have hc := congrArg Multiset.card (show C = gv ::ₘ (C2U + C1U) by rw [hC_eq, hCp_U])
          simp only [Multiset.card_cons, Multiset.card_add] at hb hc; clear * - hb hc hBC_pq; omega
        rcases hf1 with rfl | rfl
        · exact Or.inr ⟨by clear * - h1 htot; omega, h1⟩
        · exact Or.inl ⟨by clear * - h1 htot; omega, h1⟩
      have hc0_C2Uf : c0 ∈ C2Uf := head_mem_take_coe (by clear * - hr_ge1 hr_le_Lc; omega) hLc_pos
      have hb0_B1Uf : b0 ∈ B1Uf := head_mem_take_coe (by omega) hLb_pos
      have hp2_in_C2' : a2 ∈ B2U + C2U.erase c0 ∧ b2 ∈ B2U + C2U.erase c0 ∧
          NoDivIn (B2U + C2U.erase c0) a2 b2 := by
        have h1 : B2U + C2U.erase c0 = (p2B + p2C) + (B2Uf + C2Uf.erase c0) := by
          dsimp [B2U, C2U]; rw [Multiset.erase_add_right_pos p2C hc0_C2Uf]; abel
        have hle : B2U + C2U.erase c0 ≤ p2B + p2C + LbM + LcM := by
          rw [h1, show p2B + p2C + LbM + LcM = (p2B + p2C) + (LbM + LcM) by abel]
          exact add_le_add le_rfl (add_le_add (by rw [hB_sp]; exact Multiset.le_add_left _ _)
            (le_trans (Multiset.erase_le c0 C2Uf) (by rw [hC_sp]; exact Multiset.le_add_left _ _)))
        refine ⟨by rw [h1]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_of_le hp2_le (Multiset.mem_cons_self _ _))),
          by rw [h1]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_of_le hp2_le (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))),
          fun t ht => hnd2 t (Multiset.mem_of_le hle ht)⟩
      have hp1_in_B1' : a1 ∈ B1U.erase b0 + C1U ∧ b1 ∈ B1U.erase b0 + C1U ∧
          NoDivIn (B1U.erase b0 + C1U) a1 b1 := by
        have h1 : B1U.erase b0 + C1U = (p1B + p1C) + (B1Uf.erase b0 + C1Uf) := by
          dsimp [B1U, C1U]; rw [Multiset.erase_add_right_pos p1B hb0_B1Uf]; abel
        have hle : B1U.erase b0 + C1U ≤ p1B + p1C + LbM + LcM := by
          rw [h1, show p1B + p1C + LbM + LcM = (p1B + p1C) + (LbM + LcM) by abel]
          exact add_le_add le_rfl (add_le_add (le_trans (Multiset.erase_le b0 B1Uf) (by rw [hB_sp]; exact Multiset.le_add_right _ _))
            (by rw [hC_sp]; exact Multiset.le_add_right _ _))
        refine ⟨by rw [h1]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_of_le hp1_le (Multiset.mem_cons_self _ _))),
          by rw [h1]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_of_le hp1_le (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))),
          fun t ht => hnd1 t (Multiset.mem_of_le hle ht)⟩
      refine solve_c4_4way_self (by clear * - hgv3 hgvw; omega) hgv3 hsU_lo hsU_hi
        hB_eq hC_eq hBp_U hCp_U hB_sum hC_sum hpq_s hcards_U hB_ge3 hC_ge3 hdiff_U ?_ ?_
      · by_cases hlt : (c0 : ℤ) ≤ (gw : ℤ) + sU - 1
        · left; refine ⟨c0, Multiset.mem_add.mpr (Or.inr hc0_C2Uf), hlt, ?_, Or.inr (Or.inr ⟨a2, b2, hp2_in_C2'⟩)⟩
          intro h0; have hC2s : C2U.sum = c0 := by
            have := congrArg Multiset.sum (Multiset.cons_erase (show c0 ∈ C2U from Multiset.mem_add.mpr (Or.inr hc0_C2Uf))).symm
            rw [h0, Multiset.sum_cons, Multiset.sum_zero, add_zero] at this; exact this
          clear * - hdiff_U hC2s hlt; omega
        · right; refine ⟨c0, Multiset.mem_add.mpr (Or.inr hc0_C2Uf), by clear * - hlt hc0_ne; omega, ?_, Or.inr (Or.inr ⟨a2, b2, hp2_in_C2'⟩)⟩
          intro h0; rw [h0, Multiset.sum_zero] at hdiff_U
          have h1 : c0 ≤ C2U.sum := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) c0 (Multiset.mem_add.mpr (Or.inr hc0_C2Uf))
          clear * - h1 hdiff_U hlt hc0_ne; omega
      · by_cases hlt : (b0 : ℤ) ≤ (gv : ℤ) + sU - 1
        · left; refine ⟨b0, Multiset.mem_add.mpr (Or.inr hb0_B1Uf), hlt, ?_, Or.inr (Or.inr ⟨a1, b1, hp1_in_B1'⟩)⟩
          intro h0; have hB1s : B1U.sum = b0 := by
            have := congrArg Multiset.sum (Multiset.cons_erase (show b0 ∈ B1U from Multiset.mem_add.mpr (Or.inr hb0_B1Uf))).symm
            rw [h0, Multiset.sum_cons, Multiset.sum_zero, add_zero] at this; exact this
          clear * - hB1C1_U hB1s hlt; omega
        · right; refine ⟨b0, Multiset.mem_add.mpr (Or.inr hb0_B1Uf), by clear * - hlt hb0_ne; omega, ?_, Or.inr (Or.inr ⟨a1, b1, hp1_in_B1'⟩)⟩
          intro h0; rw [h0, Multiset.sum_zero] at hB1C1_U
          have h1 : b0 ≤ B1U.sum := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) b0 (Multiset.mem_add.mpr (Or.inr hb0_B1Uf))
          clear * - h1 hB1C1_U hlt hb0_ne; omega

/-- Self-pool singleton star on `C`-side (`B1 = 0`, `C1 ⊆ C_free` of size `f1 - 1`, `gw ≥ 3, gv ≥ 3` —
    NOT requiring `gv ≤ gw`!): closes whenever `minSum(C_free, f1 - 1) ≤ gw - 2`, `minSum ≠ gw - gv`,
    and Tree 2 either has `C2 = 0` (double singleton star!) or a self-pool `NoDivIn` pair. -/

private lemma aag_star_c_self {d p q s gw gv f1 : ℕ} {B C Bp Cp C_res C_free : Multiset ℕ}
    (hgw3 : 3 ≤ gw) (hgv3 : 3 ≤ gv) (hp4 : 4 ≤ p) (hpq : p ≤ q) (hf1 : f1 = p ∨ f1 = q)
    (hB_eq : B = gw ::ₘ Bp) (hC_eq : C = gv ::ₘ Cp) (hCp_sp : Cp = C_res + C_free)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hpq_s : p + q + s = d)
    (hBC_pq : B.card + C.card = p + q)
    (hB_ge3 : ∀ x ∈ Bp, 3 ≤ x) (hC_ge3 : ∀ y ∈ Cp, 3 ≤ y)
    (hcard_le : f1 - 1 ≤ C_free.card)
    (hms_le : minSum (C_free.sort (· ≤ ·)) (f1 - 1) ≤ gw - 2)
    (hms_ne : (minSum (C_free.sort (· ≤ ·)) (f1 - 1) : ℤ) ≠ (gw : ℤ) - (gv : ℤ))
    (hT2_ok : (C_res = 0 ∧ C_free.card = f1 - 1) ∨
      ∃ a2 b2, a2 ∈ Bp + C_res ∧ b2 ∈ Bp + C_res ∧ NoDivIn (Bp + Cp) a2 b2) :
    Realizable2 d p q s B C := by
  have hf1_ge4 : 4 ≤ f1 := by rcases hf1 with rfl | rfl <;> (clear * - hp4 hpq; omega)
  rcases list_split_minSum (L := C_free.sort (· ≤ ·)) (k := f1 - 1) (by rw [Multiset.length_sort]; exact hcard_le) with
    ⟨C1, C2f, hC_sp, hC1_c, hC1_s⟩
  have hCfree_eq : C_free = C1 + C2f := by rw [← Multiset.sort_eq C_free (· ≤ ·), hC_sp]
  set C2 := C_res + C2f
  have hCp_sp2 : Cp = C1 + C2 := by rw [hCp_sp, hCfree_eq]; dsimp [C2]; abel
  have hC1_pos_sum : 3 ≤ C1.sum := by
    have h1 := multiset_sum_ge_mul_card_comm (fun y hy => hC_ge3 y (by rw [hCp_sp2]; exact Multiset.mem_add.mpr (Or.inl hy)))
    clear * - h1 hC1_c hf1_ge4; omega
  set v1 : ℕ := 1
  set w1 : ℕ := 1 + C1.sum
  set w2 : ℕ := gw - w1
  set v2 : ℕ := gv - 1
  have hw1_ge : 1 ≤ w1 := by dsimp [w1]; omega
  have hw2_ge : 1 ≤ w2 := by dsimp [w2, w1]; rw [hC1_s]; clear * - hms_le hgw3; omega
  have hv2_ge : 1 ≤ v2 := by dsimp [v2]; clear * - hgv3; omega
  have hgw_eq : w1 + w2 = gw := by dsimp [w2, w1]; rw [hC1_s]; clear * - hms_le hgw3; omega
  have hgv_eq : v1 + v2 = gv := by dsimp [v1, v2]; clear * - hgv3; omega
  have hne2 : w2 ≠ v2 := by dsimp [w2, v2, w1]; rw [hC1_s]; clear * - hms_ne hms_le hgw3 hgv3; omega
  have hbal1 : w1 = v1 + C1.sum := rfl
  have hbal2 : w2 + Bp.sum = v2 + C2.sum := by
    have hb := congrArg Multiset.sum (show B = gw ::ₘ Bp from hB_eq)
    have hc := congrArg Multiset.sum (show C = gv ::ₘ (C1 + C2) by rw [hC_eq, hCp_sp2])
    rw [hB_sum, Multiset.sum_cons] at hb
    rw [hC_sum, Multiset.sum_cons, Multiset.sum_add] at hc
    clear * - hb hc hgw_eq hgv_eq hbal1; omega
  have hBp_pos : ∀ x ∈ Bp, 0 < x := fun x hx => by have := hB_ge3 x hx; omega
  have hC1_pos : ∀ y ∈ C1, 0 < y := fun y hy => by have := hC_ge3 y (by rw [hCp_sp2]; exact Multiset.mem_add.mpr (Or.inl hy)); omega
  have hC2_pos : ∀ y ∈ C2, 0 < y := fun y hy => by have := hC_ge3 y (by rw [hCp_sp2]; exact Multiset.mem_add.mpr (Or.inr hy)); omega
  have hBp_2 : ∀ x ∈ Bp, 2 ≤ x := fun x hx => by have := hB_ge3 x hx; omega
  have hC1_2 : ∀ y ∈ C1, 2 ≤ y := fun y hy => by have := hC_ge3 y (by rw [hCp_sp2]; exact Multiset.mem_add.mpr (Or.inl hy)); omega
  have hC2_2 : ∀ y ∈ C2, 2 ≤ y := fun y hy => by have := hC_ge3 y (by rw [hCp_sp2]; exact Multiset.mem_add.mpr (Or.inr hy)); omega
  have ht1 : HasMultiTreeEdgeAt (w1 + (0 : Multiset ℕ).sum) (w1 ::ₘ 0) (v1 ::ₘ C1) w1 v1 := by
    simp only [Multiset.sum_zero, add_zero]
    exact singleton_star_edgeAt (by dsimp [v1]; omega) hC1_pos hbal1.symm
  have ht2 : HasMultiTreeEdgeAt (w2 + Bp.sum) (w2 ::ₘ Bp) (v2 ::ₘ C2) w2 v2 := by
    by_cases hBp0 : Bp = 0
    · rw [hBp0] at hbal2 ⊢; simp only [Multiset.sum_zero, add_zero] at hbal2 ⊢
      exact singleton_star_edgeAt hv2_ge hC2_pos hbal2.symm
    · by_cases hC2_0 : C2 = 0
      · rw [hC2_0] at hbal2 ⊢; simp only [Multiset.sum_zero, add_zero] at hbal2 ⊢
        exact edgeAt_cast hbal2.symm (edgeAt_symm (singleton_star_edgeAt hw2_ge hBp_pos hbal2))
      · rcases hT2_ok with ⟨hCres0, hCf_c⟩ | ⟨a2, b2, ha2, hb2, hnd2⟩
        · exfalso
          have hC2f_0 : C2f = 0 := Multiset.card_eq_zero.mp (by
            have := congrArg Multiset.card hCfree_eq; rw [Multiset.card_add, hC1_c, hCf_c] at this; clear * - this; omega)
          exact hC2_0 (by dsimp [C2]; rw [hCres0, hC2f_0, add_zero])
        · have hle_T2 : Bp + C2 ≤ Bp + Cp := add_le_add le_rfl (by rw [hCp_sp2]; exact Multiset.le_add_left _ _)
          have hle_res : Bp + C_res ≤ Bp + C2 := add_le_add le_rfl (by dsimp [C2]; exact Multiset.le_add_right _ _)
          exact hasMultiTreeEdgeAt_of_gcd_not_mem hw2_ge hv2_ge hne2 hBp0 hC2_0 hBp_pos hC2_pos rfl hbal2.symm
            (nodiv_to_gcd_not_mem (Multiset.mem_of_le hle_res ha2) (Multiset.mem_of_le hle_res hb2) hle_T2 hnd2 _)
  have hd_eq : (w1 + (0 : Multiset ℕ).sum) + (w2 + Bp.sum) = d := by
    have hb := congrArg Multiset.sum hB_eq; rw [hB_sum, Multiset.sum_cons] at hb
    simp only [Multiset.sum_zero, add_zero]; clear * - hb hgw_eq; omega
  have hcards : ((0 : Multiset ℕ).card + C1.card + 1 = p ∧ Bp.card + C2.card + 1 = q) ∨
      ((0 : Multiset ℕ).card + C1.card + 1 = q ∧ Bp.card + C2.card + 1 = p) := by
    have h1 : (0 : Multiset ℕ).card + C1.card + 1 = f1 := by simp [hC1_c]; clear * - hf1_ge4; omega
    have htot : (0 : Multiset ℕ).card + C1.card + 1 + (Bp.card + C2.card + 1) = p + q := by
      have hb := congrArg Multiset.card hB_eq
      have hc := congrArg Multiset.card (show C = gv ::ₘ (C1 + C2) by rw [hC_eq, hCp_sp2])
      simp only [Multiset.card_cons, Multiset.card_add, Multiset.card_zero] at hb hc ⊢; clear * - hb hc hBC_pq; omega
    rcases hf1 with rfl | rfl
    · exact Or.inl ⟨h1, by clear * - h1 htot; omega⟩
    · exact Or.inr ⟨h1, by clear * - h1 htot; omega⟩
  exact solve_2edge_of_edgeAt (by rw [hgw_eq, hB_eq, zero_add]) (by rw [hgv_eq, hC_eq, hCp_sp2])
    hd_eq hpq_s hcards
    (face_le_d_of_ge2 (v1 := v1) hw1_ge (by omega) (fun _ h => absurd h (Multiset.notMem_zero _)) hC1_2 rfl
      (by simp only [Multiset.sum_zero, add_zero]; exact hbal1.symm))
    (face_le_d_of_ge2 hw2_ge hv2_ge hBp_2 hC2_2 rfl hbal2.symm) ht1 ht2

/-- Symmetric self-pool singleton star on `B`-side (`C1 = 0`, `B1 ⊆ B_free` of size `f1 - 1`):
    just calls `aag_star_c_self` via `realizable2_swap_bc`! -/

private lemma aag_star_b_self {d p q s gw gv f1 : ℕ} {B C Bp Cp B_res B_free : Multiset ℕ}
    (hgw3 : 3 ≤ gw) (hgv3 : 3 ≤ gv) (hp4 : 4 ≤ p) (hpq : p ≤ q) (hf1 : f1 = p ∨ f1 = q)
    (hB_eq : B = gw ::ₘ Bp) (hC_eq : C = gv ::ₘ Cp) (hBp_sp : Bp = B_res + B_free)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hpq_s : p + q + s = d)
    (hBC_pq : B.card + C.card = p + q)
    (hB_ge3 : ∀ x ∈ Bp, 3 ≤ x) (hC_ge3 : ∀ y ∈ Cp, 3 ≤ y)
    (hcard_le : f1 - 1 ≤ B_free.card)
    (hms_le : minSum (B_free.sort (· ≤ ·)) (f1 - 1) ≤ gv - 2)
    (hms_ne : (minSum (B_free.sort (· ≤ ·)) (f1 - 1) : ℤ) ≠ (gv : ℤ) - (gw : ℤ))
    (hT2_ok : (B_res = 0 ∧ B_free.card = f1 - 1) ∨
      ∃ a2 b2, a2 ∈ B_res + Cp ∧ b2 ∈ B_res + Cp ∧ NoDivIn (Bp + Cp) a2 b2) :
    Realizable2 d p q s B C := by
  apply realizable2_swap_bc
  refine aag_star_c_self hgv3 hgw3 hp4 hpq hf1 hC_eq hB_eq hBp_sp hC_sum hB_sum hpq_s
    (by clear * - hBC_pq; omega) hC_ge3 hB_ge3 hcard_le hms_le hms_ne ?_
  rcases hT2_ok with h0 | ⟨a2, b2, ha2, hb2, hnd2⟩
  · exact Or.inl h0
  · exact Or.inr ⟨a2, b2, by rwa [add_comm Cp B_res], by rwa [add_comm Cp B_res],
      fun t ht => hnd2 t (by rwa [add_comm Bp Cp])⟩

private lemma solve_aag_type1_const {d p q s g a c nb nc : ℕ} {B C : Multiset ℕ}
    (hg3 : 3 ≤ g) (ha3 : 3 ≤ a) (ha_lt : a < g) (hg_lt : g < c)
    (hnc3 : 3 ≤ nc) (hnc_lt : nc < nb)
    (hng_a : ¬ g ∣ a) (_hng_c : ¬ g ∣ c) (hna_g : ¬ a ∣ g)
    (hp4 : 4 ≤ p) (hpq : p ≤ q) (hpq_s : p + q + s = d)
    (hB_eq : B = a ::ₘ Multiset.replicate nb g) (hC_eq : C = c ::ₘ Multiset.replicate nc g)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hBC_pq : B.card + C.card = p + q) :
    Realizable2 d p q s B C := by
  have hc_val : c = a + (nb - nc) * g := by
    have hb := congrArg Multiset.sum hB_eq; rw [hB_sum, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul] at hb
    have hc := congrArg Multiset.sum hC_eq; rw [hC_sum, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul] at hc
    have hmul : (nb - nc) * g + nc * g = nb * g := by rw [← add_mul, Nat.sub_add_cancel (le_of_lt hnc_lt)]
    clear * - hb hc hmul; omega
  have hnbnc_pq : nb + nc + 2 = p + q := by
    have hb := congrArg Multiset.card hB_eq; rw [Multiset.card_cons, Multiset.card_replicate] at hb
    have hc := congrArg Multiset.card hC_eq; rw [Multiset.card_cons, Multiset.card_replicate] at hc
    clear * - hb hc hBC_pq; omega
  -- Swap B ↔ C so C has more g's (`c ::ₘ replicate nc g` vs `a ::ₘ replicate nb g`)!
  apply realizable2_swap_bc
  by_cases hle : nc + 1 ≤ p
  · -- Case 1: `nc + 1 ≤ p`: c2k_leaf_free_stars_y on `L = a :: List.replicate nc g`, `m = g`!
    set L := a :: List.replicate nc g
    have hL_len : L.length = nc + 1 := by simp [L]
    have hL_sum : L.sum = a + nc * g := by simp [L, smul_eq_mul]
    have hL2 : ∀ x ∈ L, 2 ≤ x := fun x hx => by
      dsimp [L] at hx; rcases List.mem_cons.mp hx with rfl | hx
      · clear * - ha3; omega
      · rw [(List.mem_replicate.mp hx).2]; clear * - hg3; omega
    let r1 : Fin L.length → ℕ := fun i => if i.val = 0 then p - (nc + 1) else 0
    let r2 : Fin L.length → ℕ := fun i => if i.val = 0 then q - (nc + 1) else 0
    have h0 : 0 < L.length := by rw [hL_len]; omega
    let i0 : Fin L.length := ⟨0, h0⟩
    have hT1 : ∑ i : Fin L.length, r1 i = p - (nc + 1) := by
      rw [Finset.sum_eq_single i0]
      · simp [r1, i0]
      · intro j _ hne; simp only [r1]; rw [if_neg (fun h => hne (Fin.ext h))]
      · intro h; exact absurd (Finset.mem_univ i0) h
    have hT2 : ∑ i : Fin L.length, r2 i = q - (nc + 1) := by
      rw [Finset.sum_eq_single i0]
      · simp [r2, i0]
      · intro j _ hne; simp only [r2]; rw [if_neg (fun h => hne (Fin.ext h))]
      · intro h; exact absurd (Finset.mem_univ i0) h
    have hTsum : (p - (nc + 1)) + (q - (nc + 1)) = nb - nc := by clear * - hle hpq hnbnc_pq; omega
    rcases c2k_leaf_free_stars_y L (by rw [hL_len]; clear * - hnc3; omega) hL2 (m := g) (by clear * - hg3; omega) r1 r2 with
      ⟨x, y, z, _, _, hxyz, htr, hx, hy, hz, _, _, _, _, _, _⟩
    have hd_eq : L.sum + (∑ i : Fin L.length, r1 i + ∑ i : Fin L.length, r2 i) * g = d := by
      rw [hL_sum, hT1, hT2, hTsum]
      have hb := congrArg Multiset.sum hB_eq; rw [hB_sum, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul] at hb
      have hmul : nc * g + (nb - nc) * g = nb * g := by rw [← add_mul, Nat.add_sub_of_le (le_of_lt hnc_lt)]
      clear * - hb hmul; omega
    have hx_eq : fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 := by
      rw [hx, hT1, hT2, hL_len, hTsum, hL_sum]
      have h1 : nc + 1 + (p - (nc + 1)) = p := by clear * - hle; omega
      have h2 : nc + 1 + (q - (nc + 1)) = q := by clear * - hle hpq; omega
      have hs_eq : a + nc * g - 2 * (nc + 1) + (nb - nc) * (g - 1) = s := by
        have hb := congrArg Multiset.sum hB_eq; rw [hB_sum, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul] at hb
        have hmul1 : (nb - nc) * (g - 1) + (nb - nc) = (nb - nc) * g := by
          have hg1 : g = (g - 1) + 1 := by clear * - hg3; omega
          conv_rhs => rw [hg1, mul_add, mul_one]
        have hmul2 : nc * g + (nb - nc) * g = nb * g := by rw [← add_mul, Nat.add_sub_of_le (le_of_lt hnc_lt)]
        have hge2 : 2 * (nc + 1) ≤ a + nc * g := by
          have : nc * 3 ≤ nc * g := Nat.mul_le_mul_left nc hg3
          clear * - this ha3; omega
        clear * - hb hmul1 hmul2 hge2 hnbnc_pq hpq_s hnc_lt; omega
      rw [h1, h2, hs_eq]
    have hy_eq : fullCycleType y = C := by
      rw [hy, hC_eq]
      have hlist : List.ofFn (fun i : Fin L.length => L[i.val] + (r1 i + r2 i) * g) = c :: List.replicate nc g := by
        refine List.ext_getElem (by rw [List.length_ofFn, hL_len]; simp) (fun j hj1 hj2 => ?_)
        rw [List.getElem_ofFn]
        cases j with
        | zero =>
          simp only [List.getElem_cons_zero, r1, r2, ↓reduceIte, hTsum]
          have hL0 : L[0]'h0 = a := rfl
          rw [hL0, hc_val]
        | succ j' =>
          simp only [List.getElem_cons_succ, List.getElem_replicate, r1, r2, Nat.succ_ne_zero, ↓reduceIte, add_zero, zero_mul]
          have hLj : L[j' + 1]'(by rw [List.length_ofFn] at hj1; exact hj1) = g := by
            dsimp [L]; simp [List.getElem_replicate]
          exact hLj
      rw [hlist, multiset_coe_cons_eq, Multiset.coe_replicate]
    have hz_eq : fullCycleType z = B := by
      rw [hz, hB_eq, hT1, hT2, hTsum]
      dsimp [L]; rw [show ((a :: List.replicate nc g : List ℕ) : Multiset ℕ) = a ::ₘ Multiset.replicate nc g by rw [multiset_coe_cons_eq, Multiset.coe_replicate]]
      rw [Multiset.cons_add, ← Multiset.replicate_add, Nat.add_sub_of_le (le_of_lt hnc_lt)]
    exact realizable_cast hd_eq ⟨x, y, z, hx_eq, hy_eq, hz_eq, hxyz, htr⟩
  · -- Case 2: `p ≤ nc < nb`: c2k_of_eq_list (replicate p g) + glue_faceAtGen_multiTree!
    have hp_le_nc : p ≤ nc := by clear * - hle; omega
    have hface := c2k_replicate_hasFaceAtGen (k := p) (m := g) (by clear * - hp4; omega) (by clear * - hg3; omega)
    set w2 := c - g
    set b2_rem := Multiset.replicate (nc + 1 - p) g
    set c2 := a ::ₘ Multiset.replicate (nb - p) g
    set d2 := a + (nb - p) * g
    have hw2_ge1 : 1 ≤ w2 := by dsimp [w2]; clear * - hg_lt; omega
    have hb2_sum : w2 + b2_rem.sum = d2 := by
      dsimp [w2, b2_rem, d2]; rw [Multiset.sum_replicate, smul_eq_mul]
      have h1 : (nc + 1 - p) * g = (nc - p) * g + g := by
        have : nc + 1 - p = (nc - p) + 1 := by clear * - hp_le_nc; omega
        rw [this, add_mul, one_mul]
      have h2 : (nb - nc) * g + (nc - p) * g = (nb - p) * g := by
        rw [← add_mul, show (nb - nc) + (nc - p) = nb - p by clear * - hp_le_nc hnc_lt; omega]
      clear * - hc_val h1 h2 hg_lt; omega
    have hc2_sum : c2.sum = d2 := by dsimp [c2, d2]; rw [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
    have hmt2 : HasMultiTree d2 (w2 ::ₘ b2_rem) c2 := by
      refine hasMultiTree_of_extra_gcd_not_mem hw2_ge1 Multiset.cons_ne_zero
        (fun x hx => by rw [(Multiset.mem_replicate.mp hx).2]; clear * - hg3; omega)
        (fun y hy => by rcases Multiset.mem_cons.mp hy with rfl | hy; (clear * - ha3; omega); rw [(Multiset.mem_replicate.mp hy).2]; clear * - hg3; omega)
        hb2_sum hc2_sum ?_
      intro hmem
      set G := ((w2 ::ₘ b2_rem) + c2).gcd
      have hGa : G ∣ a := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
      have hGg : G ∣ g := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem
        (Multiset.mem_replicate.mpr ⟨by clear * - hp_le_nc; omega, rfl⟩))))
      rcases Multiset.mem_add.mp hmem with h | h
      · rw [(Multiset.mem_replicate.mp h).2] at hGa; exact hng_a hGa
      · rcases Multiset.mem_cons.mp h with h1 | h2
        · rw [h1] at hGg; exact hna_g hGg
        · rw [(Multiset.mem_replicate.mp h2).2] at hGa; exact hng_a hGa
    have hk2 : b2_rem.card + 1 + c2.card - 1 = q - p := by
      dsimp [b2_rem, c2]; rw [Multiset.card_cons, Multiset.card_replicate, Multiset.card_replicate]
      clear * - hnbnc_pq hp_le_nc hnc_lt hpq; omega
    rcases glue_faceAtGen_multiTree hk2 hface hmt2 with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
    have hd_eq : p * g + d2 = d := by
      dsimp [d2]
      have hb := congrArg Multiset.sum hB_eq; rw [hB_sum, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul] at hb
      have hmul : p * g + (nb - p) * g = nb * g := by rw [← add_mul, Nat.add_sub_of_le (le_of_lt (lt_of_le_of_lt hp_le_nc hnc_lt))]
      clear * - hb hmul; omega
    have hx_eq : fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 := by
      rw [hx, show p + (q - p) = q by clear * - hpq; omega, Multiset.cons_add, Multiset.cons_swap, ← Multiset.replicate_add]
      have hs_eq : p * g - 2 * p + (d2 - (q - p)) = s := by
        have h1 : 2 * p ≤ p * g := by have : p * 2 ≤ p * g := Nat.mul_le_mul_left p (by clear * - hg3; omega); clear * - this; omega
        have h2 : q - p ≤ d2 := by
          dsimp [d2]
          have hnb_q : q - p ≤ nb - p + (nc - p) + 2 := by clear * - hnbnc_pq hp_le_nc hnc_lt hpq; omega
          have h3 : (nb - p) * 3 ≤ (nb - p) * g := Nat.mul_le_mul_left (nb - p) hg3
          clear * - hnb_q h3 ha3 hnbnc_pq hp_le_nc hnc_lt; omega
        clear * - hd_eq hpq_s h1 h2 hpq; omega
      rw [hs_eq]
    have hy_eq : fullCycleType y = C := by
      rw [hy, hC_eq, show w2 + g = c by dsimp [w2]; clear * - hg_lt; omega]
      dsimp [b2_rem]; rw [← Multiset.replicate_add, show (p - 1) + (nc + 1 - p) = nc by clear * - hp4 hp_le_nc; omega]
    have hz_eq : fullCycleType z = B := by
      rw [hz, hB_eq]; dsimp [c2]
      rw [Multiset.add_cons, ← Multiset.replicate_add, show p + (nb - p) = nb by clear * - hp_le_nc hnc_lt; omega]
    exact realizable_cast hd_eq ⟨x, y, z, hx_eq, hy_eq, hz_eq, hxyz, htr⟩

private lemma minSum_le_submultiset_sum_of_le {M A : Multiset ℕ} {k : ℕ}
    (hA_le : A ≤ M) (hk : k ≤ A.card) : minSum (M.sort (· ≤ ·)) k ≤ A.sum := by
  rcases list_split_minSum (L := A.sort (· ≤ ·)) (k := k) (by rw [Multiset.length_sort]; exact hk) with
    ⟨A1, A2, hsp, hA1c, _⟩
  have hA_eq : A = A1 + A2 := by rw [← Multiset.sort_eq A (· ≤ ·), hsp]
  have hA1_le_M : A1 ≤ M := le_trans (by rw [hA_eq]; exact Multiset.le_add_right _ _) hA_le
  have h1 := minSum_le_submultiset_sum0 hA1_le_M hA1c
  have h2 : A1.sum ≤ A.sum := by rw [hA_eq, Multiset.sum_add]; omega
  clear * - h1 h2; omega

private lemma aag_mod_g_2pair_run_div {d p q s gw gv f1 g a1 b1 a2 b2 : ℕ}
    {B C Bp Cp p1B p1C p2B p2C LbM LcM : Multiset ℕ}
    (hg3 : 3 ≤ g) (hgv3 : 3 ≤ gv) (hgvw : gv ≤ gw) (hp4 : 4 ≤ p) (hpq : p ≤ q) (hf1 : f1 = p ∨ f1 = q)
    (hg_gw : g ∣ gw) (hg_gv : g ∣ gv)
    (hB_eq : B = gw ::ₘ Bp) (hC_eq : C = gv ::ₘ Cp)
    (hBp_eq : Bp = p1B + p2B + LbM) (hCp_eq : Cp = p1C + p2C + LcM)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hpq_s : p + q + s = d)
    (hBC_pq : B.card + C.card = p + q)
    (hB_ge3 : ∀ x ∈ Bp, 3 ≤ x) (hC_ge3 : ∀ y ∈ Cp, 3 ≤ y)
    (hLb_g : ∀ x ∈ LbM, g ∣ x ∧ x ≤ gw) (hLc_g : ∀ y ∈ LcM, g ∣ y ∧ y ≤ gv)
    (hp1_card : p1B.card + p1C.card = 2) (hp2_card : p2B.card + p2C.card = 2)
    (hp1_le : a1 ::ₘ b1 ::ₘ 0 ≤ p1B + p1C) (hnd1 : NoDivIn (p1B + p1C + LbM + LcM) a1 b1)
    (hp2_le : a2 ::ₘ b2 ::ₘ 0 ≤ p2B + p2C) (hnd2 : NoDivIn (p2B + p2C + LbM + LcM) a2 b2)
    (hnd_0 : ¬ ((g : ℤ) ∣ ((p1C.sum : ℤ) - (p1B.sum : ℤ))))
    (hL_hi : (p1C.sum + minSum (LcM.sort (· ≤ ·)) (f1 - 3 - min (f1 - 3) LbM.card) : ℤ) -
      (p1B.sum + maxSum (LbM.sort (· ≤ ·)) (min (f1 - 3) LbM.card) : ℤ) ≤ (gw : ℤ) - 2)
    (hU_lo : -((gv : ℤ) - 2) ≤ (p1C.sum + maxSum (LcM.sort (· ≤ ·)) (f1 - 3 - (f1 - 3 - min (f1 - 3) LcM.card)) : ℤ) -
      (p1B.sum + minSum (LbM.sort (· ≤ ·)) (f1 - 3 - min (f1 - 3) LcM.card) : ℤ)) :
    Realizable2 d p q s B C := by
  have hnd_wv : ¬ ((g : ℤ) ∣ (((p1C.sum : ℤ) - (p1B.sum : ℤ)) - ((gw : ℤ) - (gv : ℤ)))) := fun hd => by
    have h1 : (g : ℤ) ∣ ((gw : ℤ) - (gv : ℤ)) := dvd_sub (Int.ofNat_dvd.mpr hg_gw) (Int.ofNat_dvd.mpr hg_gv)
    have h2 := dvd_add hd h1; rw [sub_add_cancel] at h2; exact hnd_0 h2
  refine aag_mod_g_2pair_run hg3 hgv3 hgvw hp4 hpq hf1 hB_eq hC_eq hBp_eq hCp_eq hB_sum hC_sum hpq_s
    hBC_pq hB_ge3 hC_ge3 hLb_g hLc_g hp1_card hp2_card hp1_le hnd1 hp2_le hnd2 hnd_0 hnd_wv hL_hi hU_lo ?_
  intro b0 c0 sL sU hb0 hc0 hsL_lo hsU_lo hsum_s hmodL _
  have hsL_hi : sL ≤ 1 := by
    have h1 := (hLb_g b0 hb0).2; have h2 := (hLc_g c0 hc0).2; clear * - hsum_s hsU_lo h1 h2; omega
  have hsL_ne0 : sL ≠ 0 := fun h0 => by
    rw [h0, add_zero] at hmodL
    have h1 := dvd_sub (Int.ofNat_dvd.mpr hg_gw) hmodL
    rw [show (gw : ℤ) - ((gw : ℤ) - ((p1C.sum : ℤ) - (p1B.sum : ℤ))) = (p1C.sum : ℤ) - (p1B.sum : ℤ) by ring] at h1
    exact hnd_0 h1
  have hnot_div_sL : ¬ ((g : ℤ) ∣ sL) := fun hd => by
    have h1 : g ∣ Int.natAbs sL := Int.natCast_dvd.mp hd
    have habs : Int.natAbs sL = 1 := by clear * - hsL_lo hsL_hi hsL_ne0; omega
    rw [habs] at h1; have := Nat.le_of_dvd Nat.one_pos h1; clear * - this hg3; omega
  left; refine ⟨fun hc => hnot_div_sL ?_, fun hb => hnot_div_sL ?_⟩
  · have : sL = (c0 : ℤ) - (gw : ℤ) := by clear * - hc; omega
    rw [this]; exact dvd_sub (Int.ofNat_dvd.mpr (hLc_g c0 hc0).1) (Int.ofNat_dvd.mpr hg_gw)
  · have : sL = (b0 : ℤ) - (gv : ℤ) := by clear * - hb; omega
    rw [this]; exact dvd_sub (Int.ofNat_dvd.mpr (hLb_g b0 hb0).1) (Int.ofNat_dvd.mpr hg_gv)

private lemma solve_aag_type1_nonconst_gB {d p q s g a c zB zC : ℕ} {B C Bgr Cgr : Multiset ℕ}
    (hg3 : 3 ≤ g) (ha3 : 3 ≤ a) (ha_lt : a < zB) (hzC_lt : zC < c) (hzCB : zC ≤ zB) (hzB_2g : 2 * g ≤ zB)
    (hng_a : ¬ g ∣ a) (hng_c : ¬ g ∣ c) (hna_g : ¬ a ∣ g)
    (hg_zB : g ∣ zB) (hg_zC : g ∣ zC) (hzC_ge : g ≤ zC)
    (hBgr2 : 2 ≤ Bgr.card) (hCgr2 : 2 ≤ Cgr.card)
    (hg_Bgr : g ∈ Bgr)
    (hBgr_g : ∀ x ∈ Bgr, g ∣ x ∧ 3 ≤ x ∧ x ≤ zB)
    (hCgr_g : ∀ y ∈ Cgr, g ∣ y ∧ 3 ≤ y ∧ y ≤ zC)
    (hp4 : 4 ≤ p) (hpq : p ≤ q) (hpq_s : p + q + s = d)
    (hB_eq : B = a ::ₘ zB ::ₘ Bgr) (hC_eq : C = c ::ₘ zC ::ₘ Cgr)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hBC_pq : B.card + C.card = p + q) :
    Realizable2 d p q s B C := by
  have hzB3 : 3 ≤ zB := by clear * - hzB_2g hg3; omega
  have hzC3 : 3 ≤ zC := by clear * - hzC_ge hg3; omega
  have hc3 : 3 ≤ c := by clear * - hzC_lt hzC3; omega
  have hB_eq_zB : B = zB ::ₘ (a ::ₘ Bgr) := by rw [hB_eq, Multiset.cons_swap]
  have hC_eq_zC : C = zC ::ₘ (c ::ₘ Cgr) := by rw [hC_eq, Multiset.cons_swap]
  have hBp_3 : ∀ x ∈ a ::ₘ Bgr, 3 ≤ x := fun x hx => by
    rcases Multiset.mem_cons.mp hx with rfl | hx; exact ha3; exact (hBgr_g x hx).2.1
  have hCp_3 : ∀ y ∈ c ::ₘ Cgr, 3 ≤ y := fun y hy => by
    rcases Multiset.mem_cons.mp hy with rfl | hy; exact hc3; exact (hCgr_g y hy).2.1
  have hsum_eq : a + zB + Bgr.sum = c + zC + Cgr.sum := by
    have hb := congrArg Multiset.sum hB_eq; rw [hB_sum, Multiset.sum_cons, Multiset.sum_cons] at hb
    have hc := congrArg Multiset.sum hC_eq; rw [hC_sum, Multiset.sum_cons, Multiset.sum_cons] at hc
    clear * - hb hc; omega
  have hcard_gr : Bgr.card + Cgr.card + 4 = p + q := by
    have hb := congrArg Multiset.card hB_eq; rw [Multiset.card_cons, Multiset.card_cons] at hb
    have hc := congrArg Multiset.card hC_eq; rw [Multiset.card_cons, Multiset.card_cons] at hc
    clear * - hb hc hBC_pq; omega
  set Bgr1 := Bgr.erase g
  have hBgr_eq : Bgr = g ::ₘ Bgr1 := (Multiset.cons_erase hg_Bgr).symm
  have hBgr1_c : 1 ≤ Bgr1.card := by
    have := congrArg Multiset.card hBgr_eq; rw [Multiset.card_cons] at this; clear * - this hBgr2; omega
  have hCgr_ne : Cgr ≠ 0 := Multiset.card_pos.mp (by clear * - hCgr2; omega)
  rcases multiset_min_exists hCgr_ne with ⟨uC, huC_Cgr, huC_min⟩
  set Cgr1 := Cgr.erase uC
  have hCgr_eq : Cgr = uC ::ₘ Cgr1 := (Multiset.cons_erase huC_Cgr).symm
  have hCgr1_c : 1 ≤ Cgr1.card := by
    have := congrArg Multiset.card hCgr_eq; rw [Multiset.card_cons] at this; clear * - this hCgr2; omega
  have huC_g : g ∣ uC ∧ 3 ≤ uC ∧ uC ≤ zC := hCgr_g uC huC_Cgr
  have huC_ge_g : g ≤ uC := Nat.le_of_dvd (by clear * - huC_g; omega) huC_g.1
  have hBgr1_g : ∀ x ∈ Bgr1, g ∣ x ∧ x ≤ zB := fun x hx =>
    ⟨(hBgr_g x (Multiset.mem_of_mem_erase hx)).1, (hBgr_g x (Multiset.mem_of_mem_erase hx)).2.2⟩
  have hCgr1_g : ∀ y ∈ Cgr1, g ∣ y ∧ y ≤ zC := fun y hy =>
    ⟨(hCgr_g y (Multiset.mem_of_mem_erase hy)).1, (hCgr_g y (Multiset.mem_of_mem_erase hy)).2.2⟩
  have hnc_uC : ¬ c ∣ uC := fun hd => by have := Nat.le_of_dvd (by clear * - huC_g; omega) hd; clear * - this huC_g hzC_lt; omega
  have hnc_g : ¬ c ∣ g := fun hd => by have := Nat.le_of_dvd (by clear * - hg3; omega) hd; clear * - this hzC_ge hzC_lt; omega
  -- Helper: STAR_C_zBc (`B1 = 0, C1 ⊆ Cg` of size `p - 1` at `(zB, c)`! Since `g ∈ Bgr ⊆ B2`, `(a, g)` is ALWAYS in `B2`!)
  have hstar_C : p - 1 ≤ (zC ::ₘ Cgr).card → minSum ((zC ::ₘ Cgr).sort (· ≤ ·)) (p - 1) ≤ zB - 2 →
      Realizable2 d p q s B C := fun hcl hml => by
    have hms_g : g ∣ minSum ((zC ::ₘ Cgr).sort (· ≤ ·)) (p - 1) := by
      unfold minSum; refine List.dvd_sum (fun y hy => ?_)
      have hy' := (Multiset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hy)
      rcases Multiset.mem_cons.mp hy' with rfl | hy'; exact hg_zC; exact (hCgr_g y hy').1
    have hms_ne : (minSum ((zC ::ₘ Cgr).sort (· ≤ ·)) (p - 1) : ℤ) ≠ (zB : ℤ) - (c : ℤ) := fun heq => by
      apply hng_c
      have h1 : (g : ℤ) ∣ ((zB : ℤ) - (c : ℤ)) := heq ▸ Int.ofNat_dvd.mpr hms_g
      have h2 := dvd_sub (Int.ofNat_dvd.mpr hg_zB) h1
      rw [show (zB : ℤ) - ((zB : ℤ) - (c : ℤ)) = (c : ℤ) by ring] at h2
      exact Int.ofNat_dvd.mp h2
    refine aag_star_c_self hzB3 hc3 hp4 hpq (Or.inl rfl) hB_eq_zB hC_eq (zero_add _).symm
      hB_sum hC_sum hpq_s hBC_pq hBp_3
      (fun y hy => by rcases Multiset.mem_cons.mp hy with rfl | hy; exact hzC3; exact (hCgr_g y hy).2.1)
      hcl hml hms_ne (Or.inr ⟨a, g, Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)),
        Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem hg_Bgr)),
        aag_nodiv_self hng_a hna_g (fun t ht => by
          rcases Multiset.mem_add.mp ht with h | h
          · rcases Multiset.mem_cons.mp h with rfl | h; exact Or.inl rfl; exact Or.inr (hBgr_g t h).1
          · rcases Multiset.mem_cons.mp h with rfl | h; exact Or.inr hg_zC; exact Or.inr (hCgr_g t h).1)⟩)
  -- Candidate 1: p1 = ([], [c, uC]), p2 = ([a, g], []), LbM = Bgr1, LcM = Cgr1!
  have hBp_c1 : a ::ₘ Bgr = 0 + (a ::ₘ g ::ₘ 0) + Bgr1 := by rw [hBgr_eq]; simp only [← Multiset.singleton_add]; abel
  have hCp_c1 : c ::ₘ Cgr = (c ::ₘ uC ::ₘ 0) + 0 + Cgr1 := by rw [hCgr_eq]; simp only [← Multiset.singleton_add]; abel
  have hcard_c1 : Bgr1.card + Cgr1.card + 6 = p + q := by
    have hb := congrArg Multiset.card hBgr_eq; rw [Multiset.card_cons] at hb
    have hc := congrArg Multiset.card hCgr_eq; rw [Multiset.card_cons] at hc
    clear * - hb hc hcard_gr; omega
  have hBs_c1 : zB + (0 : Multiset ℕ).sum + (a ::ₘ g ::ₘ 0 : Multiset ℕ).sum + Bgr1.sum = d := by
    have := congrArg Multiset.sum (show B = zB ::ₘ (0 + (a ::ₘ g ::ₘ 0) + Bgr1) by rw [hB_eq_zB, hBp_c1])
    rw [hB_sum, Multiset.sum_cons, Multiset.sum_add, Multiset.sum_add] at this; clear * - this; omega
  have hCs_c1 : zC + (c ::ₘ uC ::ₘ 0 : Multiset ℕ).sum + (0 : Multiset ℕ).sum + Cgr1.sum = d := by
    have := congrArg Multiset.sum (show C = zC ::ₘ ((c ::ₘ uC ::ₘ 0) + 0 + Cgr1) by rw [hC_eq_zC, hCp_c1])
    rw [hC_sum, Multiset.sum_cons, Multiset.sum_add, Multiset.sum_add] at this; clear * - this; omega
  have hnd1_c1 : NoDivIn (0 + (c ::ₘ uC ::ₘ 0) + Bgr1 + Cgr1) c uC :=
    aag_nodiv_self hng_c hnc_uC (fun t ht => by
      rcases Multiset.mem_add.mp ht with h1 | h2
      · rcases Multiset.mem_add.mp h1 with h11 | h12
        · rw [zero_add] at h11; rcases Multiset.mem_cons.mp h11 with rfl | h11'
          · exact Or.inl rfl
          · rw [Multiset.mem_singleton.mp h11']; exact Or.inr huC_g.1
        · exact Or.inr (hBgr1_g t h12).1
      · exact Or.inr (hCgr1_g t h2).1)
  have hnd2_c1 : NoDivIn ((a ::ₘ g ::ₘ 0) + 0 + Bgr1 + Cgr1) a g :=
    aag_nodiv_self hng_a hna_g (fun t ht => by
      rcases Multiset.mem_add.mp ht with h1 | h2
      · rcases Multiset.mem_add.mp h1 with h11 | h12
        · rw [add_zero] at h11; rcases Multiset.mem_cons.mp h11 with rfl | h11'
          · exact Or.inl rfl
          · rw [Multiset.mem_singleton.mp h11']; exact Or.inr (dvd_refl g)
        · exact Or.inr (hBgr1_g t h12).1
      · exact Or.inr (hCgr1_g t h2).1)
  have hnd0_c1 : ¬ ((g : ℤ) ∣ (((c ::ₘ uC ::ₘ 0 : Multiset ℕ).sum : ℤ) - ((0 : Multiset ℕ).sum : ℤ))) := by
    simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero, Nat.cast_zero, sub_zero, Nat.cast_add]
    intro hd; exact hng_c (Int.ofNat_dvd.mp ((dvd_add_left (Int.ofNat_dvd.mpr huC_g.1)).mp hd))
  have hU_c1 : -((zC : ℤ) - 2) ≤ ((c ::ₘ uC ::ₘ 0 : Multiset ℕ).sum + maxSum (Cgr1.sort (· ≤ ·)) (p - 3 - (p - 3 - min (p - 3) Cgr1.card)) : ℤ) -
      ((0 : Multiset ℕ).sum + minSum (Bgr1.sort (· ≤ ·)) (p - 3 - min (p - 3) Cgr1.card) : ℤ) := by
    by_cases hge : p - 3 ≤ Cgr1.card
    · rw [Nat.min_eq_left hge, Nat.sub_self]; simp only [minSum, List.take_zero, List.sum_nil, Multiset.sum_zero]
      clear * - hzC3; omega
    · have hlt : Cgr1.card < p - 3 := by omega
      rw [Nat.min_eq_right (le_of_lt hlt), show p - 3 - (p - 3 - Cgr1.card) = Cgr1.card by omega]
      have havg := gen_2pair_avg_U_lo hp4 hpq hBs_c1 hCs_c1 hcard_c1 hlt
      simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at havg ⊢
      clear * - havg hzCB ha3 hc3 hg3 hzC3; omega
  by_cases hL_c1 : ((c ::ₘ uC ::ₘ 0 : Multiset ℕ).sum + minSum (Cgr1.sort (· ≤ ·)) (p - 3 - min (p - 3) Bgr1.card) : ℤ) -
      ((0 : Multiset ℕ).sum + maxSum (Bgr1.sort (· ≤ ·)) (min (p - 3) Bgr1.card) : ℤ) ≤ (zB : ℤ) - 2
  · exact aag_mod_g_2pair_run_div hg3 hzC3 hzCB hp4 hpq (Or.inl rfl) hg_zB hg_zC hB_eq_zB hC_eq_zC
      hBp_c1 hCp_c1 hB_sum hC_sum hpq_s hBC_pq hBp_3 hCp_3 hBgr1_g hCgr1_g (by simp) (by simp)
      le_rfl (by simpa using hnd1_c1) le_rfl (by simpa using hnd2_c1) hnd0_c1 hL_c1 hU_c1
  · -- Candidate 1 failed L_hi! Split on Bgr1.card < p - 3, = p - 3, or ≥ p - 2!
    by_cases hB_lt : Bgr1.card < p - 3
    · -- Subcase 1: Bgr1.card < p - 3 (so 5 ≤ p ≤ q, q - 3 ≥ 2, and ¬ a ∣ uC)!
      have hp5 : 5 ≤ p := by clear * - hB_lt hBgr1_c; omega
      have hna_uC : ¬ a ∣ uC := fun hd => by
        have huC_2a : 2 * a ≤ uC := by
          rcases hd with ⟨k, hk⟩
          have hk2 : 2 ≤ k := by
            by_contra hlt; have : k = 0 ∨ k = 1 := by omega
            rcases this with rfl | rfl
            · rw [mul_zero] at hk; clear * - hk huC_g; omega
            · rw [mul_one] at hk; rw [hk] at huC_g; exact hng_a huC_g.1
          calc 2 * a = a * 2 := mul_comm _ _
            _ ≤ a * k := Nat.mul_le_mul_left a hk2
            _ = uC := hk.symm
        have hr_le : p - 3 - Bgr1.card ≤ Cgr1.card := by clear * - hcard_c1 hpq; omega
        have hsp := minSum_add_maxSum_eq_sum (M := Cgr1) (a := p - 3 - Bgr1.card) hr_le
        have hrem_eq : Cgr1.card - (p - 3 - Bgr1.card) = q - 3 := by clear * - hcard_c1 hB_lt; omega
        rw [hrem_eq] at hsp
        have hmx_ge : (q - 3) * uC ≤ maxSum (Cgr1.sort (· ≤ ·)) (q - 3) := by
          have h1 : (q - 3) * uC ≤ minSum (Cgr1.sort (· ≤ ·)) (q - 3) := by
            have hlen : ((Cgr1.sort (· ≤ ·)).take (q - 3)).length = q - 3 := List.length_take_of_le (by rw [Multiset.length_sort]; clear * - hcard_c1 hB_lt; omega)
            have hsum := Multiset.card_nsmul_le_sum (s := (((Cgr1.sort (· ≤ ·)).take (q - 3) : List ℕ) : Multiset ℕ)) (a := uC)
              (fun y hy => huC_min y (Multiset.mem_of_mem_erase ((Multiset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take (Multiset.mem_coe.mp hy)))))
            rw [show (((Cgr1.sort (· ≤ ·)).take (q - 3) : List ℕ) : Multiset ℕ).card = q - 3 from hlen, smul_eq_mul, Multiset.sum_coe] at hsum
            exact hsum
          exact le_trans h1 (minSum_le_maxSum (Multiset.pairwise_sort Cgr1 (· ≤ ·)) (by rw [Multiset.length_sort]; clear * - hcard_c1 hB_lt; omega))
        have h2u : 2 * uC ≤ (q - 3) * uC := Nat.mul_le_mul_right uC (by clear * - hp5 hpq; omega)
        rw [Nat.min_eq_right (le_of_lt hB_lt)] at hL_c1
        have hmxB : maxSum (Bgr1.sort (· ≤ ·)) Bgr1.card = Bgr1.sum := by
          have := minSum_add_maxSum_eq_sum (M := Bgr1) (a := 0) (Nat.zero_le _); simpa [minSum] using this
        rw [hmxB] at hL_c1; simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at hL_c1 hBs_c1 hCs_c1
        clear * - hL_c1 hBs_c1 hCs_c1 hsp hmx_ge h2u huC_2a huC_ge_g huC_g ha3; omega
      -- Now switch to cross Candidate 2: p1 = ([g], [c]), p2 = ([a], [uC]), LbM = Bgr1, LcM = Cgr1!
      have hBp_c2 : a ::ₘ Bgr = (g ::ₘ 0) + (a ::ₘ 0) + Bgr1 := by rw [hBgr_eq]; simp only [← Multiset.singleton_add]; abel
      have hCp_c2 : c ::ₘ Cgr = (c ::ₘ 0) + (uC ::ₘ 0) + Cgr1 := by rw [hCgr_eq]; simp only [← Multiset.singleton_add]; abel
      have hBs_c2 : zB + (g ::ₘ 0 : Multiset ℕ).sum + (a ::ₘ 0 : Multiset ℕ).sum + Bgr1.sum = d := by
        simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at hBs_c1 ⊢; clear * - hBs_c1; omega
      have hCs_c2 : zC + (c ::ₘ 0 : Multiset ℕ).sum + (uC ::ₘ 0 : Multiset ℕ).sum + Cgr1.sum = d := by
        simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at hCs_c1 ⊢; clear * - hCs_c1; omega
      have hnd1_c2 : NoDivIn ((g ::ₘ 0) + (c ::ₘ 0) + Bgr1 + Cgr1) c g :=
        aag_nodiv_self hng_c hnc_g (fun t ht => by
          rcases Multiset.mem_add.mp ht with h1 | h2
          · rcases Multiset.mem_add.mp h1 with h11 | h12
            · rcases Multiset.mem_add.mp h11 with h11a | h11b
              · rw [Multiset.mem_singleton.mp h11a]; exact Or.inr (dvd_refl g)
              · rw [Multiset.mem_singleton.mp h11b]; exact Or.inl rfl
            · exact Or.inr (hBgr1_g t h12).1
          · exact Or.inr (hCgr1_g t h2).1)
      have hnd2_c2 : NoDivIn ((a ::ₘ 0) + (uC ::ₘ 0) + Bgr1 + Cgr1) a uC :=
        aag_nodiv_self hng_a hna_uC (fun t ht => by
          rcases Multiset.mem_add.mp ht with h1 | h2
          · rcases Multiset.mem_add.mp h1 with h11 | h12
            · rcases Multiset.mem_add.mp h11 with h11a | h11b
              · rw [Multiset.mem_singleton.mp h11a]; exact Or.inl rfl
              · rw [Multiset.mem_singleton.mp h11b]; exact Or.inr huC_g.1
            · exact Or.inr (hBgr1_g t h12).1
          · exact Or.inr (hCgr1_g t h2).1)
      have hnd0_c2 : ¬ ((g : ℤ) ∣ (((c ::ₘ 0 : Multiset ℕ).sum : ℤ) - ((g ::ₘ 0 : Multiset ℕ).sum : ℤ))) := by
        simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero]
        intro hd; have h1 := dvd_add hd (dvd_refl (g : ℤ)); rw [sub_add_cancel] at h1; exact hng_c (Int.ofNat_dvd.mp h1)
      have hU_c2 : -((zC : ℤ) - 2) ≤ ((c ::ₘ 0 : Multiset ℕ).sum + maxSum (Cgr1.sort (· ≤ ·)) (p - 3 - (p - 3 - min (p - 3) Cgr1.card)) : ℤ) -
          ((g ::ₘ 0 : Multiset ℕ).sum + minSum (Bgr1.sort (· ≤ ·)) (p - 3 - min (p - 3) Cgr1.card) : ℤ) := by
        have hC_ge : p - 3 ≤ Cgr1.card := by clear * - hcard_c1 hB_lt hpq; omega
        rw [Nat.min_eq_left hC_ge, Nat.sub_self]; simp only [minSum, List.take_zero, List.sum_nil, Multiset.sum_cons, Multiset.sum_zero, add_zero]
        clear * - hzC_lt hzC_ge hzC3; omega
      by_cases hL_c2 : ((c ::ₘ 0 : Multiset ℕ).sum + minSum (Cgr1.sort (· ≤ ·)) (p - 3 - min (p - 3) Bgr1.card) : ℤ) -
          ((g ::ₘ 0 : Multiset ℕ).sum + maxSum (Bgr1.sort (· ≤ ·)) (min (p - 3) Bgr1.card) : ℤ) ≤ (zB : ℤ) - 2
      · exact aag_mod_g_2pair_run_div hg3 hzC3 hzCB hp4 hpq (Or.inl rfl) hg_zB hg_zC hB_eq_zB hC_eq_zC
          hBp_c2 hCp_c2 hB_sum hC_sum hpq_s hBC_pq hBp_3 hCp_3 hBgr1_g hCgr1_g (by simp) (by simp)
          (by rw [Multiset.cons_swap]; exact le_rfl) hnd1_c2 le_rfl hnd2_c2 hnd0_c2 hL_c2 hU_c2
      · -- L_c2 ≥ zB - 1 -> zC + uC + maxSum(Cgr1, q - 3) ≤ a + 1 ≤ zB!
        rw [Nat.min_eq_right (le_of_lt hB_lt)] at hL_c2
        have hmxB : maxSum (Bgr1.sort (· ≤ ·)) Bgr1.card = Bgr1.sum := by
          have := minSum_add_maxSum_eq_sum (M := Bgr1) (a := 0) (Nat.zero_le _); simpa [minSum] using this
        rw [hmxB] at hL_c2; simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at hL_c2 hBs_c2 hCs_c2
        have hr_le : p - 3 - Bgr1.card ≤ Cgr1.card := by clear * - hcard_c1 hpq; omega
        have hsp := minSum_add_maxSum_eq_sum (M := Cgr1) (a := p - 3 - Bgr1.card) hr_le
        have hrem_eq : Cgr1.card - (p - 3 - Bgr1.card) = q - 3 := by clear * - hcard_c1 hB_lt; omega
        rw [hrem_eq] at hsp
        have hbd_sum : zC + uC + maxSum (Cgr1.sort (· ≤ ·)) (q - 3) ≤ a + 1 := by
          clear * - hL_c2 hBs_c2 hCs_c2 hsp; omega
        have hg_tot : g ∣ (zC + uC + maxSum (Cgr1.sort (· ≤ ·)) (q - 3)) := by
          refine dvd_add (dvd_add hg_zC huC_g.1) ?_
          unfold maxSum; exact List.dvd_sum (fun y hy => (hCgr1_g y ((Multiset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_drop hy))).1)
        by_cases heq_zB : zC + uC + maxSum (Cgr1.sort (· ≤ ·)) (q - 3) = zB
        · -- EXACT BDY_C4 at k_hi = Bgr1.card (`s = -1`, `B2 = {a}` singleton star, `z1 = min Cgr1 ∈ C1`)!
          have ha_eq : a = zB - 1 := by clear * - heq_zB hbd_sum ha_lt; omega
          rcases list_split_minSum (L := Cgr1.sort (· ≤ ·)) (k := p - 3 - Bgr1.card) (by rw [Multiset.length_sort]; exact hr_le) with
            ⟨C1f, C2f, hC_sp, hC1f_c, hC1f_s⟩
          have hCgr1_sp : Cgr1 = C1f + C2f := by rw [← Multiset.sort_eq Cgr1 (· ≤ ·), hC_sp]
          set B1 := g ::ₘ Bgr1; set B2 : Multiset ℕ := a ::ₘ 0
          set C1 := c ::ₘ C1f; set C2 := uC ::ₘ C2f
          have hBp_sp : a ::ₘ Bgr = B1 + B2 := by rw [hBgr_eq]; dsimp [B1, B2]; simp only [← Multiset.singleton_add]; abel
          have hCp_sp : c ::ₘ Cgr = C1 + C2 := by rw [hCgr_eq, hCgr1_sp]; dsimp [C1, C2]; simp only [← Multiset.singleton_add]; abel
          have hdiff : (C1.sum : ℤ) - (B1.sum : ℤ) = (zB : ℤ) + (-1) := by
            dsimp [B1, C1]; rw [Multiset.sum_cons, Multiset.sum_cons, hC1f_s]
            clear * - hBs_c2 hCs_c2 hsp heq_zB ha_eq hzB3; omega
          have hcards : (B1.card + C1.card + 1 = p ∧ B2.card + C2.card + 1 = q) ∨
              (B1.card + C1.card + 1 = q ∧ B2.card + C2.card + 1 = p) := by
            left; refine ⟨?_, ?_⟩
            · dsimp [B1, C1]; rw [Multiset.card_cons, Multiset.card_cons, hC1f_c]; clear * - hB_lt hp4; omega
            · have hc2f : C2f.card = q - 3 := by
                have := congrArg Multiset.card hCgr1_sp; rw [Multiset.card_add, hC1f_c] at this; clear * - this hcard_c1 hB_lt; omega
              dsimp [B2, C2]; simp only [Multiset.card_cons, Multiset.card_singleton, hc2f]; clear * - hp4 hpq; omega
          have hC1f_ne : C1f ≠ 0 := Multiset.card_pos.mp (by rw [hC1f_c]; clear * - hB_lt; omega)
          rcases Multiset.exists_mem_of_ne_zero hC1f_ne with ⟨z1, hz1_C1f⟩
          have hz1_le : z1 ≤ zC := (hCgr1_g z1 (by rw [hCgr1_sp]; exact Multiset.mem_add.mpr (Or.inl hz1_C1f))).2
          have hzC_lt_zB1 : zC + 2 ≤ zB := by
            have hmx_pos : g ≤ maxSum (Cgr1.sort (· ≤ ·)) (q - 3) := by
              rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hCgr1_c) with ⟨y0, hy0⟩
              have h1 : y0 ≤ maxSum (Cgr1.sort (· ≤ ·)) (q - 3) := le_trans (le_maxSum_one_of_mem hy0) (maxSum_mono _ (by clear * - hp5 hpq; omega))
              have hy0_g := hCgr_g y0 (Multiset.mem_of_mem_erase hy0)
              have hge := Nat.le_of_dvd (by clear * - hy0_g; omega) hy0_g.1
              clear * - h1 hge; omega
            clear * - heq_zB huC_ge_g hmx_pos hg3; omega
          have hC1'_eq : C1.erase z1 = c ::ₘ C1f.erase z1 := by
            dsimp [C1]; rw [show c ::ₘ C1f = (c ::ₘ 0) + C1f by simp, Multiset.erase_add_right_pos _ hz1_C1f]; simp
          refine solve_c4_4way_self hzB3 hzC3 le_rfl (by omega) hB_eq_zB hC_eq_zC hBp_sp hCp_sp
            hB_sum hC_sum hpq_s hcards hBp_3 hCp_3 hdiff ?_ ?_
          · left; refine ⟨z1, Multiset.mem_cons_of_mem hz1_C1f, by clear * - hz1_le hzC_lt_zB1; omega,
              by rw [hC1'_eq]; exact Multiset.cons_ne_zero, Or.inr (Or.inr ⟨c, g,
                Multiset.mem_add.mpr (Or.inr (by rw [hC1'_eq]; exact Multiset.mem_cons_self _ _)),
                Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)),
                aag_nodiv_self hng_c hnc_g (fun t ht => by
                  rcases Multiset.mem_add.mp ht with h | h
                  · rcases Multiset.mem_cons.mp h with rfl | h; exact Or.inr (dvd_refl t); exact Or.inr (hBgr1_g t h).1
                  · rw [hC1'_eq] at h; rcases Multiset.mem_cons.mp h with rfl | h
                    · exact Or.inl rfl
                    · exact Or.inr (hCgr1_g t (by rw [hCgr1_sp]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_of_mem_erase h)))).1)⟩)⟩
          · right; refine ⟨a, Multiset.mem_cons_self _ _, by clear * - ha_eq hzC_lt_zB1; omega,
              Multiset.cons_ne_zero, Or.inl (Or.inl (by dsimp [B2]; exact Multiset.erase_cons_head a 0))⟩
        · -- zC + uC + maxSum(Cgr1, q - 3) ≤ zB - g ≤ zB - 3 -> STAR_C_zBc closes!
          have hle_zB3 : zC + uC + maxSum (Cgr1.sort (· ≤ ·)) (q - 3) ≤ zB - 2 := by
            have hlt_zB : zC + uC + maxSum (Cgr1.sort (· ≤ ·)) (q - 3) < zB := by clear * - hbd_sum ha_lt heq_zB; omega
            have hd_sub : g ∣ (zB - (zC + uC + maxSum (Cgr1.sort (· ≤ ·)) (q - 3))) := Nat.dvd_sub hg_zB hg_tot
            have hge_g := Nat.le_of_dvd (by clear * - hlt_zB; omega) hd_sub
            clear * - hge_g hlt_zB hg3; omega
          rcases list_split_maxSum (L := Cgr1.sort (· ≤ ·)) (k := q - 3) (by rw [Multiset.length_sort]; clear * - hcard_c1 hB_lt; omega) with
            ⟨C_top, C_bot, hCtop_sp, hCtop_c, hCtop_s⟩
          have hsub_le : zC ::ₘ uC ::ₘ C_top ≤ zC ::ₘ Cgr := by
            rw [hCgr_eq, ← Multiset.sort_eq Cgr1 (· ≤ ·), hCtop_sp]
            exact Multiset.cons_le_cons zC (Multiset.cons_le_cons uC (Multiset.le_add_right _ _))
          have hsub_c : p - 1 ≤ (zC ::ₘ uC ::ₘ C_top).card := by
            rw [Multiset.card_cons, Multiset.card_cons, hCtop_c]; clear * - hp4 hpq; omega
          have hms_le : minSum ((zC ::ₘ Cgr).sort (· ≤ ·)) (p - 1) ≤ zB - 2 := by
            have h1 := minSum_le_submultiset_sum_of_le hsub_le hsub_c
            rw [Multiset.sum_cons, Multiset.sum_cons, hCtop_s] at h1
            clear * - h1 hle_zB3; omega
          exact hstar_C (le_trans hsub_c (Multiset.card_le_card hsub_le)) hms_le
    · -- Subcase 2: p - 3 ≤ Bgr1.card (`r_lo = 0` in Candidate 1)!
      have hB_ge : p - 3 ≤ Bgr1.card := by omega
      rw [Nat.min_eq_left hB_ge, Nat.sub_self] at hL_c1
      simp only [minSum, List.take_zero, List.sum_nil, Multiset.sum_cons, Multiset.sum_zero, add_zero] at hL_c1
      -- First prove ¬ c ∣ u for ALL u ∈ Bgr!
      have hnc_Bgr : ∀ u ∈ Bgr, ¬ c ∣ u := fun u hu hd => by
        have h2c : 2 * c ≤ u := by
          rcases hd with ⟨k, hk⟩
          have hk2 : 2 ≤ k := by
            by_contra hlt; have : k = 0 ∨ k = 1 := by omega
            rcases this with rfl | rfl
            · rw [mul_zero] at hk; have := (hBgr_g u hu).2.1; clear * - hk this; omega
            · rw [mul_one] at hk; rw [hk] at hu; exact hng_c (hBgr_g c hu).1
          calc 2 * c = c * 2 := mul_comm _ _
            _ ≤ c * k := Nat.mul_le_mul_left c hk2
            _ = u := hk.symm
        have hmx_ge3 : 3 ≤ maxSum (Bgr1.sort (· ≤ ·)) (p - 3) := by
          rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hBgr1_c) with ⟨x0, hx0⟩
          have h1 : x0 ≤ maxSum (Bgr1.sort (· ≤ ·)) (p - 3) := le_trans (le_maxSum_one_of_mem hx0) (maxSum_mono _ (by clear * - hp4; omega))
          have h2 := (hBgr_g x0 (Multiset.mem_of_mem_erase hx0)).2.1
          clear * - h1 h2; omega
        have hu_le : u ≤ zB := (hBgr_g u hu).2.2
        clear * - hL_c1 h2c hu_le huC_g hzC_lt hmx_ge3; omega
      by_cases hB_eq_p3 : Bgr1.card = p - 3
      · -- Subcase 2a: Bgr1.card = p - 3!
        have hmxB : maxSum (Bgr1.sort (· ≤ ·)) (p - 3) = Bgr1.sum := by
          rw [← hB_eq_p3]; have := minSum_add_maxSum_eq_sum (M := Bgr1) (a := 0) (Nat.zero_le _); simpa [minSum] using this
        rw [hmxB] at hL_c1
        -- Show ¬ a ∣ uC (else 2*a ≤ uC implies zC + Cgr1.sum ≥ 2*uC ≥ a + g + 3, contradicting hL_c1!)
        have hna_uC : ¬ a ∣ uC := fun hd => by
          have huC_2a : 2 * a ≤ uC := by
            rcases hd with ⟨k, hk⟩
            have hk2 : 2 ≤ k := by
              by_contra hlt; have : k = 0 ∨ k = 1 := by omega
              rcases this with rfl | rfl
              · rw [mul_zero] at hk; clear * - hk huC_g; omega
              · rw [mul_one] at hk; rw [hk] at huC_g; exact hng_a huC_g.1
            calc 2 * a = a * 2 := mul_comm _ _
              _ ≤ a * k := Nat.mul_le_mul_left a hk2
              _ = uC := hk.symm
          rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hCgr1_c) with ⟨y0, hy0⟩
          have hCgr1_ge : uC ≤ Cgr1.sum := le_trans (huC_min y0 (Multiset.mem_of_mem_erase hy0))
            (Multiset.single_le_sum (fun _ _ => Nat.zero_le _) y0 hy0)
          simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at hBs_c1 hCs_c1
          clear * - hL_c1 hBs_c1 hCs_c1 hCgr1_ge huC_2a huC_ge_g huC_g ha3; omega
        -- Switch to cross Candidate 2: p1 = ([g], [c]), p2 = ([a], [uC]), LbM = Bgr1, LcM = Cgr1!
        have hBp_c2 : a ::ₘ Bgr = (g ::ₘ 0) + (a ::ₘ 0) + Bgr1 := by rw [hBgr_eq]; simp only [← Multiset.singleton_add]; abel
        have hCp_c2 : c ::ₘ Cgr = (c ::ₘ 0) + (uC ::ₘ 0) + Cgr1 := by rw [hCgr_eq]; simp only [← Multiset.singleton_add]; abel
        have hnd1_c2 : NoDivIn ((g ::ₘ 0) + (c ::ₘ 0) + Bgr1 + Cgr1) c g :=
          aag_nodiv_self hng_c hnc_g (fun t ht => by
            rcases Multiset.mem_add.mp ht with h1 | h2
            · rcases Multiset.mem_add.mp h1 with h11 | h12
              · rcases Multiset.mem_add.mp h11 with h11a | h11b
                · rw [Multiset.mem_singleton.mp h11a]; exact Or.inr (dvd_refl g)
                · rw [Multiset.mem_singleton.mp h11b]; exact Or.inl rfl
              · exact Or.inr (hBgr1_g t h12).1
            · exact Or.inr (hCgr1_g t h2).1)
        have hnd2_c2 : NoDivIn ((a ::ₘ 0) + (uC ::ₘ 0) + Bgr1 + Cgr1) a uC :=
          aag_nodiv_self hng_a hna_uC (fun t ht => by
            rcases Multiset.mem_add.mp ht with h1 | h2
            · rcases Multiset.mem_add.mp h1 with h11 | h12
              · rcases Multiset.mem_add.mp h11 with h11a | h11b
                · rw [Multiset.mem_singleton.mp h11a]; exact Or.inl rfl
                · rw [Multiset.mem_singleton.mp h11b]; exact Or.inr huC_g.1
              · exact Or.inr (hBgr1_g t h12).1
            · exact Or.inr (hCgr1_g t h2).1)
        have hnd0_c2 : ¬ ((g : ℤ) ∣ (((c ::ₘ 0 : Multiset ℕ).sum : ℤ) - ((g ::ₘ 0 : Multiset ℕ).sum : ℤ))) := by
          simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero]
          intro hd; have h1 := dvd_add hd (dvd_refl (g : ℤ)); rw [sub_add_cancel] at h1; exact hng_c (Int.ofNat_dvd.mp h1)
        have hC_ge : p - 3 ≤ Cgr1.card := by clear * - hcard_c1 hB_eq_p3 hpq; omega
        have hU_c2 : -((zC : ℤ) - 2) ≤ ((c ::ₘ 0 : Multiset ℕ).sum + maxSum (Cgr1.sort (· ≤ ·)) (p - 3 - (p - 3 - min (p - 3) Cgr1.card)) : ℤ) -
            ((g ::ₘ 0 : Multiset ℕ).sum + minSum (Bgr1.sort (· ≤ ·)) (p - 3 - min (p - 3) Cgr1.card) : ℤ) := by
          rw [Nat.min_eq_left hC_ge, Nat.sub_self]; simp only [minSum, List.take_zero, List.sum_nil, Multiset.sum_cons, Multiset.sum_zero, add_zero]
          clear * - hzC_lt hzC_ge hzC3; omega
        by_cases hL_c2 : ((c ::ₘ 0 : Multiset ℕ).sum + minSum (Cgr1.sort (· ≤ ·)) (p - 3 - min (p - 3) Bgr1.card) : ℤ) -
            ((g ::ₘ 0 : Multiset ℕ).sum + maxSum (Bgr1.sort (· ≤ ·)) (min (p - 3) Bgr1.card) : ℤ) ≤ (zB : ℤ) - 2
        · exact aag_mod_g_2pair_run_div hg3 hzC3 hzCB hp4 hpq (Or.inl rfl) hg_zB hg_zC hB_eq_zB hC_eq_zC
            hBp_c2 hCp_c2 hB_sum hC_sum hpq_s hBC_pq hBp_3 hCp_3 hBgr1_g hCgr1_g (by simp) (by simp)
            (by rw [Multiset.cons_swap]; exact le_rfl) hnd1_c2 le_rfl hnd2_c2 hnd0_c2 hL_c2 hU_c2
        · -- c - (g + Bgr1.sum) = zB + a - Cg.sum ≥ zB - 1 -> Cg.sum ≤ a + 1 ≤ zB!
          rw [hB_eq_p3, min_self, Nat.sub_self, hmxB] at hL_c2
          simp only [minSum, List.take_zero, List.sum_nil, Multiset.sum_cons, Multiset.sum_zero, add_zero] at hL_c2 hBs_c1 hCs_c1
          have hCg_bd : (zC ::ₘ Cgr).sum ≤ a + 1 := by
            rw [Multiset.sum_cons, hCgr_eq, Multiset.sum_cons]; clear * - hL_c2 hBs_c1 hCs_c1; omega
          have hg_Cg : g ∣ (zC ::ₘ Cgr).sum := Multiset.dvd_sum (fun y hy => by
            rcases Multiset.mem_cons.mp hy with rfl | hy; exact hg_zC; exact (hCgr_g y hy).1)
          by_cases heq_Cg : (zC ::ₘ Cgr).sum = zB
          · -- EXACT BDY_C4 with BOTH trees singleton stars (C1 = {c}, B2 = {a}, s = -1)!
            have ha_eq : a = zB - 1 := by clear * - heq_Cg hCg_bd ha_lt; omega
            set B1 := g ::ₘ Bgr1; set B2 : Multiset ℕ := a ::ₘ 0
            set C1 : Multiset ℕ := c ::ₘ 0; set C2 := Cgr
            have hBp_sp : a ::ₘ Bgr = B1 + B2 := by rw [hBgr_eq]; dsimp [B1, B2]; simp only [← Multiset.singleton_add]; abel
            have hCp_sp : c ::ₘ Cgr = C1 + C2 := rfl
            have hdiff : (C1.sum : ℤ) - (B1.sum : ℤ) = (zB : ℤ) + (-1) := by
              dsimp [B1, C1]; simp only [Multiset.sum_cons, Multiset.sum_singleton]
              rw [Multiset.sum_cons, hCgr_eq, Multiset.sum_cons] at heq_Cg
              clear * - hBs_c1 hCs_c1 heq_Cg ha_eq hzB3; omega
            have hcards : (B1.card + C1.card + 1 = p ∧ B2.card + C2.card + 1 = q) ∨
                (B1.card + C1.card + 1 = q ∧ B2.card + C2.card + 1 = p) := by
              left; dsimp [B1, C1, B2, C2]; simp only [Multiset.card_cons, Multiset.card_singleton, hB_eq_p3]
              have hcgr : Cgr.card = q - 2 := by
                have := congrArg Multiset.card hCgr_eq; dsimp [C2] at this; rw [Multiset.card_cons] at this
                clear * - this hcard_c1 hB_eq_p3 hp4; omega
              rw [hcgr]; clear * - hp4 hpq; omega
            have hzC_lt_zB1 : zC + 2 ≤ zB := by
              have hCgr_sum_ge : 6 ≤ C2.sum := by
                have h1 := multiset_sum_ge_mul_card_comm (m := C2) (fun y hy => (hCgr_g y hy).2.1)
                clear * - h1 hCgr2; omega
              rw [Multiset.sum_cons] at heq_Cg; clear * - heq_Cg hCgr_sum_ge; omega
            refine solve_c4_4way_self hzB3 hzC3 le_rfl (by omega) hB_eq_zB hC_eq_zC hBp_sp hCp_sp
              hB_sum hC_sum hpq_s hcards hBp_3 hCp_3 hdiff ?_ ?_
            · right; refine ⟨c, Multiset.mem_cons_self _ _, ?_, Multiset.cons_ne_zero,
                Or.inl (Or.inl (by dsimp [C1]; exact Multiset.erase_cons_head c 0))⟩
              have : 3 ≤ B1.sum := by dsimp [B1]; rw [Multiset.sum_cons]; clear * - hg3; omega
              dsimp [C1] at hdiff; simp only [Multiset.sum_singleton] at hdiff
              clear * - hdiff this; omega
            · right; refine ⟨a, Multiset.mem_cons_self _ _, by clear * - ha_eq hzC_lt_zB1; omega,
                hCgr_ne, Or.inl (Or.inl (by dsimp [B2]; exact Multiset.erase_cons_head a 0))⟩
          · -- Cg.sum ≤ zB - g ≤ zB - 3 -> STAR_C_zBc closes!
            have hle_zB3 : (zC ::ₘ Cgr).sum ≤ zB - 2 := by
              have hlt : (zC ::ₘ Cgr).sum < zB := by clear * - hCg_bd ha_lt heq_Cg; omega
              have hge := Nat.le_of_dvd (by clear * - hlt; omega) (Nat.dvd_sub hg_zB hg_Cg)
              clear * - hge hlt hg3; omega
            have hCg_c : p - 1 ≤ (zC ::ₘ Cgr).card := by
              rw [Multiset.card_cons, hCgr_eq, Multiset.card_cons]; clear * - hC_ge hp4; omega
            exact hstar_C hCg_c (le_trans (minSum_le_submultiset_sum_of_le le_rfl hCg_c) hle_zB3)
      · -- Subcase 2b: p - 2 ≤ Bgr1.card (so Bgr.card ≥ p - 1)!
        have hB_ge_p2 : p - 2 ≤ Bgr1.card := by clear * - hB_ge hB_eq_p3; omega
        have hBgr1_ne : Bgr1 ≠ 0 := Multiset.card_pos.mp hBgr1_c
        rcases multiset_max_exists hBgr1_ne with ⟨uB, huB_Bgr1, huB_max⟩
        set Bgr2 := Bgr1.erase uB
        have hBgr1_eq : Bgr1 = uB ::ₘ Bgr2 := (Multiset.cons_erase huB_Bgr1).symm
        have hBgr2_ge : p - 3 ≤ Bgr2.card := by
          have := congrArg Multiset.card hBgr1_eq; rw [Multiset.card_cons] at this; clear * - this hB_ge_p2 hp4; omega
        have huB_Bgr : uB ∈ Bgr := Multiset.mem_of_mem_erase huB_Bgr1
        have hnc_uB : ¬ c ∣ uB := hnc_Bgr uB huB_Bgr
        have huB_g : g ∣ uB ∧ uB ≤ zB := hBgr1_g uB huB_Bgr1
        have hBgr2_g : ∀ x ∈ Bgr2, g ∣ x ∧ x ≤ zB := fun x hx => hBgr1_g x (Multiset.mem_of_mem_erase hx)
        have hCgr_g' : ∀ y ∈ Cgr, g ∣ y ∧ y ≤ zC := fun y hy => ⟨(hCgr_g y hy).1, (hCgr_g y hy).2.2⟩
        -- Candidate 3: p1 = ([uB], [c]), p2 = ([a, g], []), LbM = Bgr2, LcM = Cgr!
        have hBp_c3 : a ::ₘ Bgr = (uB ::ₘ 0) + (a ::ₘ g ::ₘ 0) + Bgr2 := by
          rw [hBgr_eq, hBgr1_eq]; simp only [← Multiset.singleton_add]; abel
        have hCp_c3 : c ::ₘ Cgr = (c ::ₘ 0) + 0 + Cgr := by simp
        have hcard_c3 : Bgr2.card + Cgr.card + 6 = p + q := by
          have hb := congrArg Multiset.card hBgr1_eq; rw [Multiset.card_cons] at hb
          have hb0 := congrArg Multiset.card hBgr_eq; rw [Multiset.card_cons] at hb0
          clear * - hb hb0 hcard_gr; omega
        have hBs_c3 : zB + (uB ::ₘ 0 : Multiset ℕ).sum + (a ::ₘ g ::ₘ 0 : Multiset ℕ).sum + Bgr2.sum = d := by
          have := congrArg Multiset.sum (show B = zB ::ₘ ((uB ::ₘ 0) + (a ::ₘ g ::ₘ 0) + Bgr2) by rw [hB_eq_zB, hBp_c3])
          rw [hB_sum, Multiset.sum_cons, Multiset.sum_add, Multiset.sum_add] at this; clear * - this; omega
        have hCs_c3 : zC + (c ::ₘ 0 : Multiset ℕ).sum + (0 : Multiset ℕ).sum + Cgr.sum = d := by
          have := congrArg Multiset.sum (show C = zC ::ₘ ((c ::ₘ 0) + 0 + Cgr) by rw [hC_eq_zC, hCp_c3])
          rw [hC_sum, Multiset.sum_cons, Multiset.sum_add, Multiset.sum_add] at this; clear * - this; omega
        have hnd1_c3 : NoDivIn ((uB ::ₘ 0) + (c ::ₘ 0) + Bgr2 + Cgr) c uB :=
          aag_nodiv_self hng_c hnc_uB (fun t ht => by
            rcases Multiset.mem_add.mp ht with h1 | h2
            · rcases Multiset.mem_add.mp h1 with h11 | h12
              · rcases Multiset.mem_add.mp h11 with h11a | h11b
                · rw [Multiset.mem_singleton.mp h11a]; exact Or.inr huB_g.1
                · rw [Multiset.mem_singleton.mp h11b]; exact Or.inl rfl
              · exact Or.inr (hBgr2_g t h12).1
            · exact Or.inr (hCgr_g' t h2).1)
        have hnd2_c3 : NoDivIn ((a ::ₘ g ::ₘ 0) + 0 + Bgr2 + Cgr) a g :=
          aag_nodiv_self hng_a hna_g (fun t ht => by
            rcases Multiset.mem_add.mp ht with h1 | h2
            · rcases Multiset.mem_add.mp h1 with h11 | h12
              · rw [add_zero] at h11; rcases Multiset.mem_cons.mp h11 with rfl | h11'
                · exact Or.inl rfl
                · rw [Multiset.mem_singleton.mp h11']; exact Or.inr (dvd_refl g)
              · exact Or.inr (hBgr2_g t h12).1
            · exact Or.inr (hCgr_g' t h2).1)
        have hnd0_c3 : ¬ ((g : ℤ) ∣ (((c ::ₘ 0 : Multiset ℕ).sum : ℤ) - ((uB ::ₘ 0 : Multiset ℕ).sum : ℤ))) := by
          simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero]
          intro hd; have h1 := dvd_add hd (Int.ofNat_dvd.mpr huB_g.1); rw [sub_add_cancel] at h1; exact hng_c (Int.ofNat_dvd.mp h1)
        -- Key bound from hL_c1: c + uC ≥ zB - 1 + uB!
        have huB_le_mx : uB ≤ maxSum (Bgr1.sort (· ≤ ·)) (p - 3) :=
          le_trans (le_maxSum_one_of_mem huB_Bgr1) (maxSum_mono _ (by clear * - hp4; omega))
        have hU_c3 : -((zC : ℤ) - 2) ≤ ((c ::ₘ 0 : Multiset ℕ).sum + maxSum (Cgr.sort (· ≤ ·)) (p - 3 - (p - 3 - min (p - 3) Cgr.card)) : ℤ) -
            ((uB ::ₘ 0 : Multiset ℕ).sum + minSum (Bgr2.sort (· ≤ ·)) (p - 3 - min (p - 3) Cgr.card) : ℤ) := by
          by_cases hge : p - 3 ≤ Cgr.card
          · rw [Nat.min_eq_left hge, Nat.sub_self, Nat.sub_zero]
            simp only [minSum, List.take_zero, List.sum_nil, Multiset.sum_cons, Multiset.sum_zero, add_zero]
            have hmxC_ge : uC ≤ maxSum (Cgr.sort (· ≤ ·)) (p - 3) :=
              le_trans (le_maxSum_one_of_mem huC_Cgr) (maxSum_mono _ (by clear * - hp4; omega))
            clear * - hL_c1 huB_le_mx hmxC_ge hzB3 hzC3; omega
          · have hlt : Cgr.card < p - 3 := by omega
            rw [Nat.min_eq_right (le_of_lt hlt), show p - 3 - (p - 3 - Cgr.card) = Cgr.card by omega]
            have havg := gen_2pair_avg_U_lo hp4 hpq hBs_c3 hCs_c3 hcard_c3 hlt
            have hCgr_ge_uC : uC ≤ Cgr.sum := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) uC huC_Cgr
            simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at havg ⊢
            clear * - havg hL_c1 huB_le_mx hCgr_ge_uC hzCB ha3 hg3 hzB3 hzC3; omega
        by_cases hL_c3 : ((c ::ₘ 0 : Multiset ℕ).sum + minSum (Cgr.sort (· ≤ ·)) (p - 3 - min (p - 3) Bgr2.card) : ℤ) -
            ((uB ::ₘ 0 : Multiset ℕ).sum + maxSum (Bgr2.sort (· ≤ ·)) (min (p - 3) Bgr2.card) : ℤ) ≤ (zB : ℤ) - 2
        · exact aag_mod_g_2pair_run_div hg3 hzC3 hzCB hp4 hpq (Or.inl rfl) hg_zB hg_zC hB_eq_zB hC_eq_zC
            hBp_c3 hCp_c3 hB_sum hC_sum hpq_s hBC_pq hBp_3 hCp_3 hBgr2_g hCgr_g' (by simp) (by simp)
            (by rw [Multiset.cons_swap]; exact le_rfl) hnd1_c3 le_rfl hnd2_c3 hnd0_c3 hL_c3 hU_c3
        · -- Candidate 3 failed L_hi: c ≥ zB - 1 + uB + maxSum(Bgr2, p - 3)!
          rw [Nat.min_eq_left hBgr2_ge, Nat.sub_self] at hL_c3
          simp only [minSum, List.take_zero, List.sum_nil, Multiset.sum_cons, Multiset.sum_zero, add_zero] at hL_c3
          set M_b := uB + maxSum (Bgr2.sort (· ≤ ·)) (p - 3)
          have hM_le_c : zB - 1 + M_b ≤ c := by dsimp [M_b]; clear * - hL_c3 hzB3; omega
          have hM_ge_min : minSum (Bgr1.sort (· ≤ ·)) (p - 2) ≤ M_b := by
            rcases list_split_maxSum (L := Bgr2.sort (· ≤ ·)) (k := p - 3) (by rw [Multiset.length_sort]; exact hBgr2_ge) with
              ⟨B_top, B_bot, hBt_sp, hBt_c, hBt_s⟩
            have hle : uB ::ₘ B_top ≤ Bgr1 := by
              rw [hBgr1_eq, ← Multiset.sort_eq Bgr2 (· ≤ ·), hBt_sp]
              exact Multiset.cons_le_cons uB (Multiset.le_add_right _ _)
            have hc_eq : (uB ::ₘ B_top).card = p - 2 := by rw [Multiset.card_cons, hBt_c]; clear * - hp4; omega
            have h1 := minSum_le_submultiset_sum0 hle hc_eq
            rw [Multiset.sum_cons, hBt_s] at h1; exact h1
          -- Case (i): ∃ u ∈ Cg, ¬ a ∣ u -> STAR_B_zBc with B_free = Bgr (`minSum(Bgr, p - 1) ≤ g + M_b ≤ c - 2`)!
          by_cases hex_C : ∃ u ∈ zC ::ₘ Cgr, ¬ a ∣ u
          · rcases hex_C with ⟨u0, hu0_Cg, hna_u0⟩
            have hBgr_ge_p1 : p - 1 ≤ Bgr.card := by
              have := congrArg Multiset.card hBgr_eq; rw [Multiset.card_cons] at this; clear * - this hB_ge_p2 hp4; omega
            have hms_Bgr : minSum (Bgr.sort (· ≤ ·)) (p - 1) ≤ c - 2 := by
              rcases list_split_minSum (L := Bgr1.sort (· ≤ ·)) (k := p - 2) (by rw [Multiset.length_sort]; exact hB_ge_p2) with
                ⟨S1, S2, hS_sp, hS1_c, hS1_s⟩
              have hle : g ::ₘ S1 ≤ Bgr := by
                rw [hBgr_eq, ← Multiset.sort_eq Bgr1 (· ≤ ·), hS_sp]
                exact Multiset.cons_le_cons g (Multiset.le_add_right _ _)
              have h1 := minSum_le_submultiset_sum0 (k := p - 1) hle (by rw [Multiset.card_cons, hS1_c]; clear * - hp4; omega)
              rw [Multiset.sum_cons, hS1_s] at h1
              clear * - h1 hM_ge_min hM_le_c hzB_2g hg3; omega
            have hms_g : g ∣ minSum (Bgr.sort (· ≤ ·)) (p - 1) := by
              unfold minSum; exact List.dvd_sum (fun x hx => (hBgr_g x ((Multiset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hx))).1)
            have hms_ne : (minSum (Bgr.sort (· ≤ ·)) (p - 1) : ℤ) ≠ (c : ℤ) - (zB : ℤ) := fun heq => by
              apply hng_c
              have h1 : (g : ℤ) ∣ ((c : ℤ) - (zB : ℤ)) := heq ▸ Int.ofNat_dvd.mpr hms_g
              have h2 := dvd_add h1 (Int.ofNat_dvd.mpr hg_zB); rw [sub_add_cancel] at h2
              exact Int.ofNat_dvd.mp h2
            exact aag_star_b_self hzB3 hc3 hp4 hpq (Or.inl rfl) hB_eq_zB hC_eq (by simp)
              hB_sum hC_sum hpq_s hBC_pq hBp_3
              (fun y hy => by rcases Multiset.mem_cons.mp hy with rfl | hy; exact hzC3; exact (hCgr_g y hy).2.1)
              hBgr_ge_p1 hms_Bgr hms_ne (Or.inr ⟨a, u0,
                Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self a)),
                Multiset.mem_add.mpr (Or.inr hu0_Cg),
                aag_nodiv_self hng_a hna_u0 (fun t ht => by
                  rcases Multiset.mem_add.mp ht with h | h
                  · rcases Multiset.mem_cons.mp h with rfl | h; exact Or.inl rfl; exact Or.inr (hBgr_g t h).1
                  · rcases Multiset.mem_cons.mp h with rfl | h; exact Or.inr hg_zC; exact Or.inr (hCgr_g t h).1)⟩)
          · -- Case (ii): ∀ u ∈ Cg, a ∣ u -> 2 * a ≤ u for all u ∈ Cg -> Bgr1.card ≥ p - 1!
            push Not at hex_C
            have hCg_2a : ∀ u ∈ zC ::ₘ Cgr, 2 * a ≤ u := fun u hu => by
              rcases hex_C u hu with ⟨k, hk⟩
              have hu_g : g ∣ u := by rcases Multiset.mem_cons.mp hu with rfl | hu; exact hg_zC; exact (hCgr_g u hu).1
              have hu_3 : 3 ≤ u := by rcases Multiset.mem_cons.mp hu with rfl | hu; exact hzC3; exact (hCgr_g u hu).2.1
              have hk2 : 2 ≤ k := by
                by_contra hlt; have : k = 0 ∨ k = 1 := by omega
                rcases this with rfl | rfl
                · rw [mul_zero] at hk; clear * - hk hu_3; omega
                · rw [mul_one] at hk; rw [hk] at hu_g; exact hng_a hu_g
              calc 2 * a = a * 2 := mul_comm _ _
                _ ≤ a * k := Nat.mul_le_mul_left a hk2
                _ = u := hk.symm
            have hBgr1_ge_p1 : p - 1 ≤ Bgr1.card := by
              by_contra hlt
              have heq_p2 : Bgr1.card = p - 2 := by clear * - hlt hB_ge_p2; omega
              have hBgr2_c : Bgr2.card = p - 3 := by
                have := congrArg Multiset.card hBgr1_eq; rw [Multiset.card_cons] at this; clear * - this heq_p2 hp4; omega
              have hM_eq : M_b = Bgr1.sum := by
                dsimp [M_b]; rw [← hBgr2_c, hBgr1_eq, Multiset.sum_cons]
                have := minSum_add_maxSum_eq_sum (M := Bgr2) (a := 0) (Nat.zero_le _); simpa [minSum] using this
              have hCg_ge : 3 * (2 * a) ≤ (zC ::ₘ Cgr).sum := by
                have h1 := multiset_sum_ge_mul_card_comm hCg_2a
                have h2 : 3 ≤ (zC ::ₘ Cgr).card := by rw [Multiset.card_cons]; clear * - hCgr2; omega
                have h3 : (2 * a) * 3 ≤ (2 * a) * (zC ::ₘ Cgr).card := Nat.mul_le_mul_left (2 * a) h2
                clear * - h1 h3; omega
              have hCg_ge_3g : 3 * g ≤ (zC ::ₘ Cgr).sum := by
                have h1 := multiset_sum_ge_mul_card_comm (fun u hu => Nat.le_of_dvd (by rcases Multiset.mem_cons.mp hu with rfl | hu; exact Nat.lt_of_lt_of_le (by omega) hzC3; have := (hCgr_g u hu).2.1; omega) (by rcases Multiset.mem_cons.mp hu with rfl | hu; exact hg_zC; exact (hCgr_g u hu).1))
                have h2 : 3 ≤ (zC ::ₘ Cgr).card := by rw [Multiset.card_cons]; clear * - hCgr2; omega
                have h3 : g * 3 ≤ g * (zC ::ₘ Cgr).card := Nat.mul_le_mul_left g h2
                clear * - h1 h3; omega
              rw [hBgr_eq, Multiset.sum_cons] at hsum_eq
              rw [Multiset.sum_cons] at hCg_ge hCg_ge_3g
              clear * - hM_le_c hM_eq hsum_eq hCg_ge hCg_ge_3g ha3 hg3 hzB3; omega
            -- Now Bgr1.card ≥ p - 1 -> reserve (a, g) in T2, check STAR_B_zBc with B_free = Bgr1!
            by_cases hst : minSum (Bgr1.sort (· ≤ ·)) (p - 1) ≤ c - 2
            · have hms_g : g ∣ minSum (Bgr1.sort (· ≤ ·)) (p - 1) := by
                unfold minSum; exact List.dvd_sum (fun x hx => (hBgr1_g x ((Multiset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hx))).1)
              have hms_ne : (minSum (Bgr1.sort (· ≤ ·)) (p - 1) : ℤ) ≠ (c : ℤ) - (zB : ℤ) := fun heq => by
                apply hng_c
                have h1 : (g : ℤ) ∣ ((c : ℤ) - (zB : ℤ)) := heq ▸ Int.ofNat_dvd.mpr hms_g
                have h2 := dvd_add h1 (Int.ofNat_dvd.mpr hg_zB); rw [sub_add_cancel] at h2
                exact Int.ofNat_dvd.mp h2
              exact aag_star_b_self hzB3 hc3 hp4 hpq (Or.inl rfl) hB_eq_zB hC_eq
                (by rw [hBgr_eq]; simp only [← Multiset.singleton_add]; abel)
                hB_sum hC_sum hpq_s hBC_pq hBp_3
                (fun y hy => by rcases Multiset.mem_cons.mp hy with rfl | hy; exact hzC3; exact (hCgr_g y hy).2.1)
                hBgr1_ge_p1 hst hms_ne (Or.inr ⟨a, g,
                  Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)),
                  Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self g))),
                  aag_nodiv_self hng_a hna_g (fun t ht => by
                    rcases Multiset.mem_add.mp ht with h | h
                    · rcases Multiset.mem_cons.mp h with rfl | h; exact Or.inl rfl; exact Or.inr (hBgr_g t h).1
                    · rcases Multiset.mem_cons.mp h with rfl | h; exact Or.inr hg_zC; exact Or.inr (hCgr_g t h).1)⟩)
            · -- minSum(Bgr1, p - 1) ≥ c - 1 while minSum(Bgr1, p - 1) ≤ M_b + zB -> c - M_b ∈ {zB - 1, zB + 1}!
              rcases list_split_maxSum (L := Bgr2.sort (· ≤ ·)) (k := p - 3) (by rw [Multiset.length_sort]; exact hBgr2_ge) with
                ⟨B_top, B_bot, hBt_sp, hBt_c, hBt_s⟩
              have hBgr2_sp : Bgr2 = B_top + B_bot := by rw [← Multiset.sort_eq Bgr2 (· ≤ ·), hBt_sp]
              have hBbot_ne : B_bot ≠ 0 := Multiset.card_pos.mp (by
                have h1 := congrArg Multiset.card hBgr1_eq; rw [Multiset.card_cons] at h1
                have h2 := congrArg Multiset.card hBgr2_sp; rw [Multiset.card_add, hBt_c] at h2
                clear * - h1 h2 hBgr1_ge_p1 hp4; omega)
              rcases Multiset.exists_mem_of_ne_zero hBbot_ne with ⟨y2, hy2_bot⟩
              have hy2_g : g ∣ y2 ∧ y2 ≤ zB := hBgr2_g y2 (by rw [hBgr2_sp]; exact Multiset.mem_add.mpr (Or.inr hy2_bot))
              have hms_le_Mz : minSum (Bgr1.sort (· ≤ ·)) (p - 1) ≤ M_b + zB := by
                have hle : uB ::ₘ y2 ::ₘ B_top ≤ Bgr1 := by
                  rw [hBgr1_eq, hBgr2_sp]
                  refine Multiset.cons_le_cons uB ?_
                  rw [← Multiset.cons_erase hy2_bot, Multiset.add_cons]
                  exact Multiset.cons_le_cons y2 (Multiset.le_add_right _ _)
                have hc_eq : (uB ::ₘ y2 ::ₘ B_top).card = p - 1 := by
                  rw [Multiset.card_cons, Multiset.card_cons, hBt_c]; clear * - hp4; omega
                have h1 := minSum_le_submultiset_sum0 hle hc_eq
                rw [Multiset.sum_cons, Multiset.sum_cons, hBt_s] at h1
                dsimp [M_b]; clear * - h1 hy2_g; omega
              set sL : ℤ := (c : ℤ) - (M_b : ℤ) - (zB : ℤ)
              have hsL_lo : -1 ≤ sL := by dsimp [sL]; clear * - hM_le_c hzB3; omega
              have hsL_hi : sL ≤ 1 := by dsimp [sL]; clear * - hst hms_le_Mz; omega
              have hsL_ne0 : sL ≠ 0 := fun h0 => by
                apply hng_c
                have hg_Mb : g ∣ M_b := by
                  dsimp [M_b]; refine dvd_add huB_g.1 ?_
                  unfold maxSum; exact List.dvd_sum (fun x hx => (hBgr2_g x ((Multiset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_drop hx))).1)
                have hceq : c = M_b + zB := by dsimp [sL] at h0; clear * - h0; omega
                rw [hceq]; exact dvd_add hg_Mb hg_zB
              have hy2_ne : (y2 : ℤ) ≠ (zC : ℤ) + sL := fun heq => by
                have h1 : (g : ℤ) ∣ sL := by
                  have : sL = (y2 : ℤ) - (zC : ℤ) := by clear * - heq; omega
                  rw [this]; exact dvd_sub (Int.ofNat_dvd.mpr hy2_g.1) (Int.ofNat_dvd.mpr hg_zC)
                have h2 : g ∣ Int.natAbs sL := Int.natCast_dvd.mp h1
                have habs : Int.natAbs sL = 1 := by clear * - hsL_lo hsL_hi hsL_ne0; omega
                rw [habs] at h2; have := Nat.le_of_dvd Nat.one_pos h2; clear * - this hg3; omega
              set B1 := uB ::ₘ B_top; set B2 := a ::ₘ g ::ₘ B_bot
              set C1 : Multiset ℕ := c ::ₘ 0; set C2 := Cgr
              have hBp_sp : a ::ₘ Bgr = B1 + B2 := by
                rw [hBgr_eq, hBgr1_eq, hBgr2_sp]; dsimp [B1, B2]; simp only [← Multiset.singleton_add]; abel
              have hCp_sp : c ::ₘ Cgr = C1 + C2 := rfl
              have hdiff : (C1.sum : ℤ) - (B1.sum : ℤ) = (zB : ℤ) + sL := by
                dsimp [B1, C1, sL, M_b]; simp only [Multiset.sum_cons, Multiset.sum_singleton, hBt_s]; omega
              have hB2C2 : (B2.sum : ℤ) - (C2.sum : ℤ) = (zC : ℤ) + sL := by
                have hb := congrArg Multiset.sum (show B = zB ::ₘ (B1 + B2) by rw [hB_eq_zB, hBp_sp])
                have hc := congrArg Multiset.sum (show C = zC ::ₘ (C1 + C2) by rw [hC_eq_zC, hCp_sp])
                rw [hB_sum, Multiset.sum_cons, Multiset.sum_add] at hb
                rw [hC_sum, Multiset.sum_cons, Multiset.sum_add] at hc
                clear * - hb hc hdiff; omega
              have hcards : (B1.card + C1.card + 1 = p ∧ B2.card + C2.card + 1 = q) ∨
                  (B1.card + C1.card + 1 = q ∧ B2.card + C2.card + 1 = p) := by
                left
                have h1 : B1.card + C1.card + 1 = p := by
                  dsimp [B1, C1]; simp only [Multiset.card_cons, Multiset.card_singleton, hBt_c]; clear * - hp4; omega
                have htot : B1.card + C1.card + 1 + (B2.card + C2.card + 1) = p + q := by
                  have hb := congrArg Multiset.card (show B = zB ::ₘ (B1 + B2) by rw [hB_eq_zB, hBp_sp])
                  have hc := congrArg Multiset.card (show C = zC ::ₘ (C1 + C2) by rw [hC_eq_zC, hCp_sp])
                  simp only [Multiset.card_cons, Multiset.card_add] at hb hc; clear * - hb hc hBC_pq; omega
                exact ⟨h1, by clear * - h1 htot; omega⟩
              have hB2'_eq : B2.erase y2 = a ::ₘ g ::ₘ B_bot.erase y2 := by
                dsimp [B2]; rw [show a ::ₘ g ::ₘ B_bot = (a ::ₘ g ::ₘ 0) + B_bot by simp only [← Multiset.singleton_add]; abel,
                  Multiset.erase_add_right_pos _ hy2_bot]; simp only [← Multiset.singleton_add]; abel
              have hnd_T2 : NoDivIn (B2.erase y2 + C2) a g := aag_nodiv_self hng_a hna_g (fun t ht => by
                rcases Multiset.mem_add.mp ht with h | h
                · rw [hB2'_eq] at h; rcases Multiset.mem_cons.mp h with rfl | h
                  · exact Or.inl rfl
                  · rcases Multiset.mem_cons.mp h with rfl | h
                    · exact Or.inr (dvd_refl t)
                    · exact Or.inr (hBgr2_g t (by rw [hBgr2_sp]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_of_mem_erase h)))).1
                · exact Or.inr (hCgr_g' t h).1)
              refine solve_c4_4way_self hzB3 hzC3 hsL_lo hsL_hi hB_eq_zB hC_eq_zC hBp_sp hCp_sp
                hB_sum hC_sum hpq_s hcards hBp_3 hCp_3 hdiff ?_ ?_
              · right; refine ⟨c, Multiset.mem_cons_self _ _, ?_, Multiset.cons_ne_zero,
                  Or.inl (Or.inl (by dsimp [C1]; exact Multiset.erase_cons_head c 0))⟩
                have hB1s : 3 ≤ B1.sum := by dsimp [B1]; rw [Multiset.sum_cons]; have := (hBgr_g uB huB_Bgr).2.1; omega
                dsimp [C1] at hdiff; simp only [Multiset.sum_singleton] at hdiff
                clear * - hdiff hB1s; omega
              · by_cases hlt : (y2 : ℤ) ≤ (zC : ℤ) + sL - 1
                · left; refine ⟨y2, Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hy2_bot), hlt,
                    by rw [hB2'_eq]; exact Multiset.cons_ne_zero, Or.inr (Or.inr ⟨a, g,
                      Multiset.mem_add.mpr (Or.inl (by rw [hB2'_eq]; exact Multiset.mem_cons_self _ _)),
                      Multiset.mem_add.mpr (Or.inl (by rw [hB2'_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))),
                      hnd_T2⟩)⟩
                · right; refine ⟨y2, Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hy2_bot),
                    by clear * - hlt hy2_ne; omega, hCgr_ne, Or.inr (Or.inr ⟨a, g,
                      Multiset.mem_add.mpr (Or.inl (by rw [hB2'_eq]; exact Multiset.mem_cons_self _ _)),
                      Multiset.mem_add.mpr (Or.inl (by rw [hB2'_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))),
                      hnd_T2⟩)⟩

private lemma solve_aag_type1_nonconst_gC {d p q s g a c zB zC : ℕ} {B C Bgr Cgr : Multiset ℕ}
    (hg3 : 3 ≤ g) (ha3 : 3 ≤ a) (ha_lt : a < zB) (hzC_lt : zC < c) (hzCB : zC ≤ zB) (hzB_2g : 2 * g ≤ zB)
    (hng_a : ¬ g ∣ a) (hng_c : ¬ g ∣ c) (hna_g : ¬ a ∣ g)
    (hg_zB : g ∣ zB) (hg_zC : g ∣ zC) (hzC_ge : g ≤ zC)
    (hBgr2 : 2 ≤ Bgr.card) (hCgr2 : 2 ≤ Cgr.card)
    (hg_Cgr : g ∈ Cgr)
    (hBgr_g : ∀ x ∈ Bgr, g ∣ x ∧ 3 ≤ x ∧ x ≤ zB)
    (hCgr_g : ∀ y ∈ Cgr, g ∣ y ∧ 3 ≤ y ∧ y ≤ zC)
    (hp4 : 4 ≤ p) (hpq : p ≤ q) (hpq_s : p + q + s = d)
    (hB_eq : B = a ::ₘ zB ::ₘ Bgr) (hC_eq : C = c ::ₘ zC ::ₘ Cgr)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hBC_pq : B.card + C.card = p + q) :
    Realizable2 d p q s B C := by
  have hzB3 : 3 ≤ zB := by clear * - hzB_2g hg3; omega
  have hzC3 : 3 ≤ zC := by clear * - hzC_ge hg3; omega
  have hc3 : 3 ≤ c := by clear * - hzC_lt hzC3; omega
  have hB_eq_zB : B = zB ::ₘ (a ::ₘ Bgr) := by rw [hB_eq, Multiset.cons_swap]
  have hC_eq_zC : C = zC ::ₘ (c ::ₘ Cgr) := by rw [hC_eq, Multiset.cons_swap]
  have hBp_3 : ∀ x ∈ a ::ₘ Bgr, 3 ≤ x := fun x hx => by
    rcases Multiset.mem_cons.mp hx with rfl | hx; exact ha3; exact (hBgr_g x hx).2.1
  have hCp_3 : ∀ y ∈ c ::ₘ Cgr, 3 ≤ y := fun y hy => by
    rcases Multiset.mem_cons.mp hy with rfl | hy; exact hc3; exact (hCgr_g y hy).2.1
  have hCg_3 : ∀ y ∈ zC ::ₘ Cgr, 3 ≤ y := fun y hy => by
    rcases Multiset.mem_cons.mp hy with rfl | hy; exact hzC3; exact (hCgr_g y hy).2.1
  have hcard_gr : Bgr.card + Cgr.card + 4 = p + q := by
    have hb := congrArg Multiset.card hB_eq; rw [Multiset.card_cons, Multiset.card_cons] at hb
    have hc := congrArg Multiset.card hC_eq; rw [Multiset.card_cons, Multiset.card_cons] at hc
    clear * - hb hc hBC_pq; omega
  set Cgr1 := Cgr.erase g
  have hCgr_eq1 : Cgr = g ::ₘ Cgr1 := (Multiset.cons_erase hg_Cgr).symm
  have hCgr1_c : 1 ≤ Cgr1.card := by
    have := congrArg Multiset.card hCgr_eq1; rw [Multiset.card_cons] at this; clear * - this hCgr2; omega
  rcases multiset_min_exists (Multiset.card_pos.mp hCgr1_c) with ⟨uC, huC_Cgr1, huC_min⟩
  set Cgr2 := Cgr1.erase uC
  have hCgr1_eq : Cgr1 = uC ::ₘ Cgr2 := (Multiset.cons_erase huC_Cgr1).symm
  have huC_Cgr : uC ∈ Cgr := Multiset.mem_of_mem_erase huC_Cgr1
  have huC_g : g ∣ uC ∧ 3 ≤ uC ∧ uC ≤ zC := hCgr_g uC huC_Cgr
  have hBgr_g' : ∀ x ∈ Bgr, g ∣ x ∧ x ≤ zB := fun x hx => ⟨(hBgr_g x hx).1, (hBgr_g x hx).2.2⟩
  have hCgr1_g' : ∀ y ∈ Cgr1, g ∣ y ∧ y ≤ zC := fun y hy =>
    ⟨(hCgr_g y (Multiset.mem_of_mem_erase hy)).1, (hCgr_g y (Multiset.mem_of_mem_erase hy)).2.2⟩
  have hCgr2_g' : ∀ y ∈ Cgr2, g ∣ y ∧ y ≤ zC := fun y hy =>
    hCgr1_g' y (Multiset.mem_of_mem_erase hy)
  have hnc_uC : ¬ c ∣ uC := fun hd => by have := Nat.le_of_dvd (by clear * - huC_g; omega) hd; clear * - this huC_g hzC_lt; omega
  -- Helper: STAR_C_zBc with C_res = 0 (when ∃ u ∈ Bgr, ¬ a ∣ u OR Cg.card = p - 1) OR C_res = {g}!
  have hstar_C_free : p - 1 ≤ (zC ::ₘ Cgr).card → minSum ((zC ::ₘ Cgr).sort (· ≤ ·)) (p - 1) ≤ zB - 2 →
      ((zC ::ₘ Cgr).card = p - 1 ∨ ∃ u ∈ Bgr, ¬ a ∣ u) → Realizable2 d p q s B C := fun hcl hml hok => by
    have hms_g : g ∣ minSum ((zC ::ₘ Cgr).sort (· ≤ ·)) (p - 1) := by
      unfold minSum; refine List.dvd_sum (fun y hy => ?_)
      have hy' := (Multiset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hy)
      rcases Multiset.mem_cons.mp hy' with rfl | hy'; exact hg_zC; exact (hCgr_g y hy').1
    have hms_ne : (minSum ((zC ::ₘ Cgr).sort (· ≤ ·)) (p - 1) : ℤ) ≠ (zB : ℤ) - (c : ℤ) := fun heq => by
      apply hng_c
      have h1 : (g : ℤ) ∣ ((zB : ℤ) - (c : ℤ)) := heq ▸ Int.ofNat_dvd.mpr hms_g
      have h2 := dvd_sub (Int.ofNat_dvd.mpr hg_zB) h1
      rw [show (zB : ℤ) - ((zB : ℤ) - (c : ℤ)) = (c : ℤ) by ring] at h2; exact Int.ofNat_dvd.mp h2
    refine aag_star_c_self hzB3 hc3 hp4 hpq (Or.inl rfl) hB_eq_zB hC_eq (zero_add _).symm
      hB_sum hC_sum hpq_s hBC_pq hBp_3 hCg_3 hcl hml hms_ne ?_
    rcases hok with hceq | ⟨u, hu_Bgr, hna_u⟩
    · left; exact ⟨rfl, hceq⟩
    · right; refine ⟨a, u, Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)),
        Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem hu_Bgr)),
        aag_nodiv_self hng_a hna_u (fun t ht => by
          rcases Multiset.mem_add.mp ht with h | h
          · rcases Multiset.mem_cons.mp h with rfl | h; exact Or.inl rfl; exact Or.inr (hBgr_g t h).1
          · rcases Multiset.mem_cons.mp h with rfl | h; exact Or.inr hg_zC; exact Or.inr (hCgr_g t h).1)⟩
  have hstar_C_resg : p - 1 ≤ (zC ::ₘ Cgr1).card → minSum ((zC ::ₘ Cgr1).sort (· ≤ ·)) (p - 1) ≤ zB - 2 →
      Realizable2 d p q s B C := fun hcl hml => by
    have hms_g : g ∣ minSum ((zC ::ₘ Cgr1).sort (· ≤ ·)) (p - 1) := by
      unfold minSum; refine List.dvd_sum (fun y hy => ?_)
      have hy' := (Multiset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hy)
      rcases Multiset.mem_cons.mp hy' with rfl | hy'; exact hg_zC; exact (hCgr1_g' y hy').1
    have hms_ne : (minSum ((zC ::ₘ Cgr1).sort (· ≤ ·)) (p - 1) : ℤ) ≠ (zB : ℤ) - (c : ℤ) := fun heq => by
      apply hng_c
      have h1 : (g : ℤ) ∣ ((zB : ℤ) - (c : ℤ)) := heq ▸ Int.ofNat_dvd.mpr hms_g
      have h2 := dvd_sub (Int.ofNat_dvd.mpr hg_zB) h1
      rw [show (zB : ℤ) - ((zB : ℤ) - (c : ℤ)) = (c : ℤ) by ring] at h2; exact Int.ofNat_dvd.mp h2
    have hCp_sp : zC ::ₘ Cgr = (g ::ₘ 0) + (zC ::ₘ Cgr1) := by
      rw [hCgr_eq1]; simp only [← Multiset.singleton_add]; abel
    refine aag_star_c_self hzB3 hc3 hp4 hpq (Or.inl rfl) hB_eq_zB hC_eq hCp_sp
      hB_sum hC_sum hpq_s hBC_pq hBp_3 hCg_3 hcl hml hms_ne (Or.inr ⟨a, g,
        Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)),
        Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)),
        aag_nodiv_self hng_a hna_g (fun t ht => by
          rcases Multiset.mem_add.mp ht with h | h
          · rcases Multiset.mem_cons.mp h with rfl | h; exact Or.inl rfl; exact Or.inr (hBgr_g t h).1
          · rcases Multiset.mem_cons.mp h with rfl | h; exact Or.inr hg_zC; exact Or.inr (hCgr_g t h).1)⟩)
  -- Helper: if ∀ u ∈ Bgr, a ∣ u, then 2 * a ≤ zB!
  have hall_dvd_2a : (∀ u ∈ Bgr, a ∣ u) → 2 * a ≤ zB := fun hall => by
    rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by clear * - hBgr2; omega : 0 < Bgr.card)) with ⟨u0, hu0⟩
    have hu0_g := hBgr_g u0 hu0
    rcases hall u0 hu0 with ⟨k, hk⟩
    have hk2 : 2 ≤ k := by
      by_contra hlt; have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl
      · rw [mul_zero] at hk; clear * - hk hu0_g; omega
      · rw [mul_one] at hk; rw [hk] at hu0_g; exact hng_a hu0_g.1
    have h1 : 2 * a ≤ u0 :=
      calc 2 * a = a * 2 := mul_comm _ _
        _ ≤ a * k := Nat.mul_le_mul_left a hk2
        _ = u0 := hk.symm
    clear * - h1 hu0_g; omega
  -- Candidate 1: p1 = ([], [c, uC]), p2 = ([a], [g]), LbM = Bgr, LcM = Cgr2!
  have hBp_c1 : a ::ₘ Bgr = 0 + (a ::ₘ 0) + Bgr := by simp only [zero_add, Multiset.cons_add]
  have hCp_c1 : c ::ₘ Cgr = (c ::ₘ uC ::ₘ 0) + (g ::ₘ 0) + Cgr2 := by
    rw [hCgr_eq1, hCgr1_eq]; simp only [← Multiset.singleton_add]; abel
  have hcard_c1 : Bgr.card + Cgr2.card + 6 = p + q := by
    have h1 := congrArg Multiset.card hCgr_eq1; have h2 := congrArg Multiset.card hCgr1_eq
    rw [Multiset.card_cons] at h1 h2; clear * - h1 h2 hcard_gr; omega
  have hBs_c1 : zB + (0 : Multiset ℕ).sum + (a ::ₘ 0 : Multiset ℕ).sum + Bgr.sum = d := by
    have := congrArg Multiset.sum (show B = zB ::ₘ (0 + (a ::ₘ 0) + Bgr) by rw [hB_eq_zB, hBp_c1])
    rw [hB_sum, Multiset.sum_cons, Multiset.sum_add, Multiset.sum_add] at this; clear * - this; omega
  have hCs_c1 : zC + (c ::ₘ uC ::ₘ 0 : Multiset ℕ).sum + (g ::ₘ 0 : Multiset ℕ).sum + Cgr2.sum = d := by
    have := congrArg Multiset.sum (show C = zC ::ₘ ((c ::ₘ uC ::ₘ 0) + (g ::ₘ 0) + Cgr2) by rw [hC_eq_zC, hCp_c1])
    rw [hC_sum, Multiset.sum_cons, Multiset.sum_add, Multiset.sum_add] at this; clear * - this; omega
  have hnd1_c1 : NoDivIn (0 + (c ::ₘ uC ::ₘ 0) + Bgr + Cgr2) c uC :=
    aag_nodiv_self hng_c hnc_uC (fun t ht => by
      rcases Multiset.mem_add.mp ht with h1 | h2
      · rcases Multiset.mem_add.mp h1 with h11 | h12
        · rw [zero_add] at h11; rcases Multiset.mem_cons.mp h11 with rfl | h11'
          · exact Or.inl rfl
          · rw [Multiset.mem_singleton.mp h11']; exact Or.inr huC_g.1
        · exact Or.inr (hBgr_g t h12).1
      · exact Or.inr (hCgr2_g' t h2).1)
  have hnd2_c1 : NoDivIn ((a ::ₘ 0) + (g ::ₘ 0) + Bgr + Cgr2) a g :=
    aag_nodiv_self hng_a hna_g (fun t ht => by
      rcases Multiset.mem_add.mp ht with h1 | h2
      · rcases Multiset.mem_add.mp h1 with h11 | h12
        · rcases Multiset.mem_add.mp h11 with h11a | h11b
          · rw [Multiset.mem_singleton.mp h11a]; exact Or.inl rfl
          · rw [Multiset.mem_singleton.mp h11b]; exact Or.inr (dvd_refl g)
        · exact Or.inr (hBgr_g t h12).1
      · exact Or.inr (hCgr2_g' t h2).1)
  have hnd0_c1 : ¬ ((g : ℤ) ∣ (((c ::ₘ uC ::ₘ 0 : Multiset ℕ).sum : ℤ) - ((0 : Multiset ℕ).sum : ℤ))) := by
    simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero, Nat.cast_zero, sub_zero, Nat.cast_add]
    intro hd; exact hng_c (Int.ofNat_dvd.mp ((dvd_add_left (Int.ofNat_dvd.mpr huC_g.1)).mp hd))
  have hU_c1 : -((zC : ℤ) - 2) ≤ ((c ::ₘ uC ::ₘ 0 : Multiset ℕ).sum + maxSum (Cgr2.sort (· ≤ ·)) (p - 3 - (p - 3 - min (p - 3) Cgr2.card)) : ℤ) -
      ((0 : Multiset ℕ).sum + minSum (Bgr.sort (· ≤ ·)) (p - 3 - min (p - 3) Cgr2.card) : ℤ) := by
    by_cases hge : p - 3 ≤ Cgr2.card
    · rw [Nat.min_eq_left hge, Nat.sub_self]; simp only [minSum, List.take_zero, List.sum_nil, Multiset.sum_zero]
      clear * - hzC3; omega
    · have hlt : Cgr2.card < p - 3 := by omega
      rw [Nat.min_eq_right (le_of_lt hlt), show p - 3 - (p - 3 - Cgr2.card) = Cgr2.card by omega]
      have havg := gen_2pair_avg_U_lo hp4 hpq hBs_c1 hCs_c1 hcard_c1 hlt
      simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at havg ⊢
      clear * - havg hzCB ha3 hc3 hg3 hzC3 huC_g hzC_ge; omega
  by_cases hL_c1 : ((c ::ₘ uC ::ₘ 0 : Multiset ℕ).sum + minSum (Cgr2.sort (· ≤ ·)) (p - 3 - min (p - 3) Bgr.card) : ℤ) -
      ((0 : Multiset ℕ).sum + maxSum (Bgr.sort (· ≤ ·)) (min (p - 3) Bgr.card) : ℤ) ≤ (zB : ℤ) - 2
  · exact aag_mod_g_2pair_run_div hg3 hzC3 hzCB hp4 hpq (Or.inl rfl) hg_zB hg_zC hB_eq_zB hC_eq_zC
      hBp_c1 hCp_c1 hB_sum hC_sum hpq_s hBC_pq hBp_3 hCp_3 hBgr_g' hCgr2_g' (by simp) (by simp)
      le_rfl (by simpa using hnd1_c1) le_rfl hnd2_c1 hnd0_c1 hL_c1 hU_c1
  · -- Candidate 1 failed L_hi! Split on Bgr.card < p - 3 vs p - 3 ≤ Bgr.card!
    by_cases hB_lt : Bgr.card < p - 3
    · -- Subcase 1: Bgr.card < p - 3 (so 6 ≤ p ≤ q, r = p - 3 - Bgr.card ≥ 1)!
      have hp6 : 6 ≤ p := by clear * - hB_lt hBgr2; omega
      rw [Nat.min_eq_right (le_of_lt hB_lt)] at hL_c1
      have hmxB : maxSum (Bgr.sort (· ≤ ·)) Bgr.card = Bgr.sum := by
        have := minSum_add_maxSum_eq_sum (M := Bgr) (a := 0) (Nat.zero_le _); simpa [minSum] using this
      rw [hmxB] at hL_c1; simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at hL_c1 hBs_c1 hCs_c1
      have hr_le : p - 3 - Bgr.card ≤ Cgr2.card := by clear * - hcard_c1 hpq; omega
      have hsp := minSum_add_maxSum_eq_sum (M := Cgr2) (a := p - 3 - Bgr.card) hr_le
      have hrem_eq : Cgr2.card - (p - 3 - Bgr.card) = q - 3 := by clear * - hcard_c1 hB_lt; omega
      rw [hrem_eq] at hsp
      have hbd_sum : zC + g + maxSum (Cgr2.sort (· ≤ ·)) (q - 3) ≤ a + 1 := by
        clear * - hL_c1 hBs_c1 hCs_c1 hsp; omega
      have hg_tot : g ∣ (zC + g + maxSum (Cgr2.sort (· ≤ ·)) (q - 3)) := by
        refine dvd_add (dvd_add hg_zC (dvd_refl g)) ?_
        unfold maxSum; exact List.dvd_sum (fun y hy => (hCgr2_g' y ((Multiset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_drop hy))).1)
      by_cases heq_zB : zC + g + maxSum (Cgr2.sort (· ≤ ·)) (q - 3) = zB
      · -- EXACT BDY_C4 at k_hi = Bgr.card (`s = -1`, `B2 = {a}` singleton star, `z1 = uC ∈ C1`, `w0 ∈ C1f` keeps `(c, w0)`!)
        have ha_eq : a = zB - 1 := by clear * - heq_zB hbd_sum ha_lt; omega
        rcases list_split_minSum (L := Cgr2.sort (· ≤ ·)) (k := p - 3 - Bgr.card) (by rw [Multiset.length_sort]; exact hr_le) with
          ⟨C1f, C2f, hC_sp, hC1f_c, hC1f_s⟩
        have hCgr2_sp : Cgr2 = C1f + C2f := by rw [← Multiset.sort_eq Cgr2 (· ≤ ·), hC_sp]
        set B1 := Bgr; set B2 : Multiset ℕ := a ::ₘ 0
        set C1 := c ::ₘ uC ::ₘ C1f; set C2 := g ::ₘ C2f
        have hBp_sp : a ::ₘ Bgr = B1 + B2 := by dsimp [B1, B2]; simp only [← Multiset.singleton_add]; abel
        have hCp_sp : c ::ₘ Cgr = C1 + C2 := by rw [hCgr_eq1, hCgr1_eq, hCgr2_sp]; dsimp [C1, C2]; simp only [← Multiset.singleton_add]; abel
        have hdiff : (C1.sum : ℤ) - (B1.sum : ℤ) = (zB : ℤ) + (-1) := by
          dsimp [C1]; rw [Multiset.sum_cons, Multiset.sum_cons, hC1f_s]
          clear * - hBs_c1 hCs_c1 hsp heq_zB ha_eq hzB3; omega
        have hcards : (B1.card + C1.card + 1 = p ∧ B2.card + C2.card + 1 = q) ∨
            (B1.card + C1.card + 1 = q ∧ B2.card + C2.card + 1 = p) := by
          left; refine ⟨?_, ?_⟩
          · dsimp [C1]; rw [Multiset.card_cons, Multiset.card_cons, hC1f_c]; clear * - hB_lt hp4; omega
          · have hc2f : C2f.card = q - 3 := by
              have := congrArg Multiset.card hCgr2_sp; rw [Multiset.card_add, hC1f_c] at this; clear * - this hcard_c1 hB_lt; omega
            dsimp [B2, C2]; simp only [Multiset.card_cons, Multiset.card_singleton, hc2f]; clear * - hp4 hpq; omega
        have hC1f_ne : C1f ≠ 0 := Multiset.card_pos.mp (by rw [hC1f_c]; clear * - hB_lt; omega)
        rcases Multiset.exists_mem_of_ne_zero hC1f_ne with ⟨w0, hw0_C1f⟩
        have hw0_Cgr2 : w0 ∈ Cgr2 := by rw [hCgr2_sp]; exact Multiset.mem_add.mpr (Or.inl hw0_C1f)
        have hw0_g : g ∣ w0 ∧ w0 ≤ zC := hCgr2_g' w0 hw0_Cgr2
        have hnc_w0 : ¬ c ∣ w0 := fun hd => by
          have hw0_3 : 3 ≤ w0 := (hCgr_g w0 (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hw0_Cgr2))).2.1
          have := Nat.le_of_dvd (by omega) hd; clear * - this hw0_g hzC_lt; omega
        have hzC_lt_zB1 : zC + 2 ≤ zB := by clear * - heq_zB hg3; omega
        have hC1'_eq : C1.erase uC = c ::ₘ C1f := by
          dsimp [C1]; rw [Multiset.cons_swap, Multiset.erase_cons_head]
        refine solve_c4_4way_self hzB3 hzC3 le_rfl (by omega) hB_eq_zB hC_eq_zC hBp_sp hCp_sp
          hB_sum hC_sum hpq_s hcards hBp_3 hCp_3 hdiff ?_ ?_
        · left; refine ⟨uC, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _), by clear * - huC_g hzC_lt_zB1; omega,
            by rw [hC1'_eq]; exact Multiset.cons_ne_zero, Or.inr (Or.inr ⟨c, w0,
              Multiset.mem_add.mpr (Or.inr (by rw [hC1'_eq]; exact Multiset.mem_cons_self _ _)),
              Multiset.mem_add.mpr (Or.inr (by rw [hC1'_eq]; exact Multiset.mem_cons_of_mem hw0_C1f)),
              aag_nodiv_self hng_c hnc_w0 (fun t ht => by
                rcases Multiset.mem_add.mp ht with h | h
                · exact Or.inr (hBgr_g t h).1
                · rw [hC1'_eq] at h; rcases Multiset.mem_cons.mp h with rfl | h
                  · exact Or.inl rfl
                  · exact Or.inr (hCgr2_g' t (by rw [hCgr2_sp]; exact Multiset.mem_add.mpr (Or.inl h))).1)⟩)⟩
        · right; refine ⟨a, Multiset.mem_cons_self _ _, by clear * - ha_eq hzC_lt_zB1; omega,
            Multiset.cons_ne_zero, Or.inl (Or.inl (by dsimp [B2]; exact Multiset.erase_cons_head a 0))⟩
      · -- zC + g + maxSum(Cgr2, q - 3) ≤ zB - g ≤ zB - 3 -> STAR_C_zBc closes!
        have hle_zB3 : zC + g + maxSum (Cgr2.sort (· ≤ ·)) (q - 3) ≤ zB - 2 := by
          have hlt : zC + g + maxSum (Cgr2.sort (· ≤ ·)) (q - 3) < zB := by clear * - hbd_sum ha_lt heq_zB; omega
          have hge := Nat.le_of_dvd (by clear * - hlt; omega) (Nat.dvd_sub hg_zB hg_tot)
          clear * - hge hlt hg3; omega
        rcases list_split_maxSum (L := Cgr2.sort (· ≤ ·)) (k := q - 3) (by rw [Multiset.length_sort]; clear * - hcard_c1 hB_lt; omega) with
          ⟨C_top, C_bot, hCtop_sp, hCtop_c, hCtop_s⟩
        by_cases hex : ∃ u ∈ Bgr, ¬ a ∣ u
        · have hsub_le : zC ::ₘ g ::ₘ C_top ≤ zC ::ₘ Cgr := by
            rw [hCgr_eq1, hCgr1_eq, ← Multiset.sort_eq Cgr2 (· ≤ ·), hCtop_sp]
            exact Multiset.cons_le_cons zC (Multiset.cons_le_cons g (le_trans (Multiset.le_add_right _ _) (Multiset.le_cons_self _ _)))
          have hsub_c : p - 1 ≤ (zC ::ₘ g ::ₘ C_top).card := by
            rw [Multiset.card_cons, Multiset.card_cons, hCtop_c]; clear * - hp4 hpq; omega
          have hms_le : minSum ((zC ::ₘ Cgr).sort (· ≤ ·)) (p - 1) ≤ zB - 2 := by
            have h1 := minSum_le_submultiset_sum_of_le hsub_le hsub_c
            rw [Multiset.sum_cons, Multiset.sum_cons, hCtop_s] at h1; clear * - h1 hle_zB3; omega
          exact hstar_C_free (le_trans hsub_c (Multiset.card_le_card hsub_le)) hms_le (Or.inr hex)
        · push Not at hex
          have h2a := hall_dvd_2a hex
          have hsub_le : zC ::ₘ uC ::ₘ C_top ≤ zC ::ₘ Cgr1 := by
            rw [hCgr1_eq, ← Multiset.sort_eq Cgr2 (· ≤ ·), hCtop_sp]
            exact Multiset.cons_le_cons zC (Multiset.cons_le_cons uC (Multiset.le_add_right _ _))
          have hsub_c : p - 1 ≤ (zC ::ₘ uC ::ₘ C_top).card := by
            rw [Multiset.card_cons, Multiset.card_cons, hCtop_c]; clear * - hp4 hpq; omega
          have hms_le : minSum ((zC ::ₘ Cgr1).sort (· ≤ ·)) (p - 1) ≤ zB - 2 := by
            have h1 := minSum_le_submultiset_sum_of_le hsub_le hsub_c
            rw [Multiset.sum_cons, Multiset.sum_cons, hCtop_s] at h1
            clear * - h1 hbd_sum huC_g h2a hg3; omega
          exact hstar_C_resg (le_trans hsub_c (Multiset.card_le_card hsub_le)) hms_le
    · -- Subcase 2: p - 3 ≤ Bgr.card! Prove ¬ c ∣ u for ALL u ∈ Bgr and switch to Candidate 2!
      have hB_ge : p - 3 ≤ Bgr.card := by omega
      rw [Nat.min_eq_left hB_ge, Nat.sub_self] at hL_c1
      simp only [minSum, List.take_zero, List.sum_nil, Multiset.sum_cons, Multiset.sum_zero, add_zero] at hL_c1
      have hnc_Bgr : ∀ u ∈ Bgr, ¬ c ∣ u := fun u hu hd => by
        have h2c : 2 * c ≤ u := by
          rcases hd with ⟨k, hk⟩
          have hk2 : 2 ≤ k := by
            by_contra hlt; have : k = 0 ∨ k = 1 := by omega
            rcases this with rfl | rfl
            · rw [mul_zero] at hk; have := (hBgr_g u hu).2.1; clear * - hk this; omega
            · rw [mul_one] at hk; rw [hk] at hu; exact hng_c (hBgr_g c hu).1
          calc 2 * c = c * 2 := mul_comm _ _
            _ ≤ c * k := Nat.mul_le_mul_left c hk2
            _ = u := hk.symm
        have hmx_ge3 : 3 ≤ maxSum (Bgr.sort (· ≤ ·)) (p - 3) := by
          rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by clear * - hBgr2; omega : 0 < Bgr.card)) with ⟨x0, hx0⟩
          have h1 : x0 ≤ maxSum (Bgr.sort (· ≤ ·)) (p - 3) := le_trans (le_maxSum_one_of_mem hx0) (maxSum_mono _ (by clear * - hp4; omega))
          have h2 := (hBgr_g x0 hx0).2.1; clear * - h1 h2; omega
        have hu_le : u ≤ zB := (hBgr_g u hu).2.2
        clear * - hL_c1 h2c hu_le huC_g hzC_lt hmx_ge3; omega
      rcases multiset_max_exists (Multiset.card_pos.mp (by clear * - hBgr2; omega : 0 < Bgr.card)) with ⟨uB, huB_Bgr, huB_max⟩
      set Bgr1 := Bgr.erase uB
      have hBgr_eq : Bgr = uB ::ₘ Bgr1 := (Multiset.cons_erase huB_Bgr).symm
      have huB_g := hBgr_g uB huB_Bgr
      have hnc_uB : ¬ c ∣ uB := hnc_Bgr uB huB_Bgr
      have huB_le_c : uB ≤ c + uC - zB + 1 := by
        have h1 : uB ≤ maxSum (Bgr.sort (· ≤ ·)) (p - 3) :=
          le_trans (le_maxSum_one_of_mem huB_Bgr) (maxSum_mono _ (by clear * - hp4; omega))
        clear * - h1 hL_c1; omega
      have hBgr1_g' : ∀ x ∈ Bgr1, g ∣ x ∧ x ≤ zB := fun x hx =>
        ⟨(hBgr_g x (Multiset.mem_of_mem_erase hx)).1, (hBgr_g x (Multiset.mem_of_mem_erase hx)).2.2⟩
      -- Candidate 2: p1' = ([uB], [c]), p2' = ([a], [g]), LbM' = Bgr1, LcM' = Cgr1!
      have hBp_c2 : a ::ₘ Bgr = (uB ::ₘ 0) + (a ::ₘ 0) + Bgr1 := by rw [hBgr_eq]; simp only [← Multiset.singleton_add]; abel
      have hCp_c2 : c ::ₘ Cgr = (c ::ₘ 0) + (g ::ₘ 0) + Cgr1 := by rw [hCgr_eq1]; simp only [← Multiset.singleton_add]; abel
      have hcard_c2 : Bgr1.card + Cgr1.card + 6 = p + q := by
        have h1 := congrArg Multiset.card hBgr_eq; have h2 := congrArg Multiset.card hCgr_eq1
        rw [Multiset.card_cons] at h1 h2; clear * - h1 h2 hcard_gr; omega
      have hBs_c2 : zB + (uB ::ₘ 0 : Multiset ℕ).sum + (a ::ₘ 0 : Multiset ℕ).sum + Bgr1.sum = d := by
        have := congrArg Multiset.sum (show B = zB ::ₘ ((uB ::ₘ 0) + (a ::ₘ 0) + Bgr1) by rw [hB_eq_zB, hBp_c2])
        rw [hB_sum, Multiset.sum_cons, Multiset.sum_add, Multiset.sum_add] at this; clear * - this; omega
      have hCs_c2 : zC + (c ::ₘ 0 : Multiset ℕ).sum + (g ::ₘ 0 : Multiset ℕ).sum + Cgr1.sum = d := by
        have := congrArg Multiset.sum (show C = zC ::ₘ ((c ::ₘ 0) + (g ::ₘ 0) + Cgr1) by rw [hC_eq_zC, hCp_c2])
        rw [hC_sum, Multiset.sum_cons, Multiset.sum_add, Multiset.sum_add] at this; clear * - this; omega
      have hnd1_c2 : NoDivIn ((uB ::ₘ 0) + (c ::ₘ 0) + Bgr1 + Cgr1) c uB :=
        aag_nodiv_self hng_c hnc_uB (fun t ht => by
          rcases Multiset.mem_add.mp ht with h1 | h2
          · rcases Multiset.mem_add.mp h1 with h11 | h12
            · rcases Multiset.mem_add.mp h11 with h11a | h11b
              · rw [Multiset.mem_singleton.mp h11a]; exact Or.inr huB_g.1
              · rw [Multiset.mem_singleton.mp h11b]; exact Or.inl rfl
            · exact Or.inr (hBgr1_g' t h12).1
          · exact Or.inr (hCgr1_g' t h2).1)
      have hnd2_c2 : NoDivIn ((a ::ₘ 0) + (g ::ₘ 0) + Bgr1 + Cgr1) a g :=
        aag_nodiv_self hng_a hna_g (fun t ht => by
          rcases Multiset.mem_add.mp ht with h1 | h2
          · rcases Multiset.mem_add.mp h1 with h11 | h12
            · rcases Multiset.mem_add.mp h11 with h11a | h11b
              · rw [Multiset.mem_singleton.mp h11a]; exact Or.inl rfl
              · rw [Multiset.mem_singleton.mp h11b]; exact Or.inr (dvd_refl g)
            · exact Or.inr (hBgr1_g' t h12).1
          · exact Or.inr (hCgr1_g' t h2).1)
      have hnd0_c2 : ¬ ((g : ℤ) ∣ (((c ::ₘ 0 : Multiset ℕ).sum : ℤ) - ((uB ::ₘ 0 : Multiset ℕ).sum : ℤ))) := by
        simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero]
        intro hd; have h1 := dvd_add hd (Int.ofNat_dvd.mpr huB_g.1); rw [sub_add_cancel] at h1; exact hng_c (Int.ofNat_dvd.mp h1)
      have hU_c2 : -((zC : ℤ) - 2) ≤ ((c ::ₘ 0 : Multiset ℕ).sum + maxSum (Cgr1.sort (· ≤ ·)) (p - 3 - (p - 3 - min (p - 3) Cgr1.card)) : ℤ) -
          ((uB ::ₘ 0 : Multiset ℕ).sum + minSum (Bgr1.sort (· ≤ ·)) (p - 3 - min (p - 3) Cgr1.card) : ℤ) := by
        by_cases hge : p - 3 ≤ Cgr1.card
        · rw [Nat.min_eq_left hge, Nat.sub_self, Nat.sub_zero]
          simp only [minSum, List.take_zero, List.sum_nil, Multiset.sum_cons, Multiset.sum_zero, add_zero]
          have hmx_uC : uC ≤ maxSum (Cgr1.sort (· ≤ ·)) (p - 3) :=
            le_trans (le_maxSum_one_of_mem huC_Cgr1) (maxSum_mono _ (by clear * - hp4; omega))
          clear * - hmx_uC huB_le_c hL_c1 hzB3 hzC3; omega
        · have hlt : Cgr1.card < p - 3 := by omega
          rw [Nat.min_eq_right (le_of_lt hlt), show p - 3 - (p - 3 - Cgr1.card) = Cgr1.card by omega]
          have havg := gen_2pair_avg_U_lo hp4 hpq hBs_c2 hCs_c2 hcard_c2 hlt
          have hCgr1_uC : uC ≤ Cgr1.sum := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) uC huC_Cgr1
          simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at havg ⊢
          clear * - havg hCgr1_uC huB_le_c hL_c1 hzCB hzB_2g ha3 hg3 hzC3; omega
      by_cases hL_c2 : ((c ::ₘ 0 : Multiset ℕ).sum + minSum (Cgr1.sort (· ≤ ·)) (p - 3 - min (p - 3) Bgr1.card) : ℤ) -
          ((uB ::ₘ 0 : Multiset ℕ).sum + maxSum (Bgr1.sort (· ≤ ·)) (min (p - 3) Bgr1.card) : ℤ) ≤ (zB : ℤ) - 2
      · exact aag_mod_g_2pair_run_div hg3 hzC3 hzCB hp4 hpq (Or.inl rfl) hg_zB hg_zC hB_eq_zB hC_eq_zC
          hBp_c2 hCp_c2 hB_sum hC_sum hpq_s hBC_pq hBp_3 hCp_3 hBgr1_g' hCgr1_g' (by simp) (by simp)
          (by rw [Multiset.cons_swap]; exact le_rfl) hnd1_c2 le_rfl hnd2_c2 hnd0_c2 hL_c2 hU_c2
      · -- Candidate 2 failed L_hi! Split on Bgr1.card = p - 4, Bgr1.card = p - 3, or Bgr1.card ≥ p - 2!
        have hB1_c : Bgr1.card + 1 = Bgr.card := by
          have := congrArg Multiset.card hBgr_eq; rw [Multiset.card_cons] at this; clear * - this; omega
        by_cases hB1_p4 : Bgr1.card = p - 4
        · -- Bgr.card = p - 3 (so p ≥ 5, r = 1 in Candidate 2)!
          have hp5 : 5 ≤ p := by clear * - hB_ge hBgr2 hB1_c hB1_p4; omega
          have hB1_lt : Bgr1.card < p - 3 := by clear * - hB1_p4 hp5; omega
          rw [Nat.min_eq_right (le_of_lt hB1_lt), show p - 3 - Bgr1.card = 1 by clear * - hB1_p4 hp5; omega] at hL_c2
          have hmxB : maxSum (Bgr1.sort (· ≤ ·)) Bgr1.card = Bgr1.sum := by
            have := minSum_add_maxSum_eq_sum (M := Bgr1) (a := 0) (Nat.zero_le _); simpa [minSum] using this
          rw [hmxB] at hL_c2; simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at hL_c2 hBs_c2 hCs_c2
          have hsp := minSum_add_maxSum_eq_sum (M := Cgr1) (a := 1) hCgr1_c
          have hrem_eq : Cgr1.card - 1 = q - 3 := by clear * - hcard_c2 hB1_p4 hp5; omega
          rw [hrem_eq] at hsp
          have hbd_sum : zC + g + maxSum (Cgr1.sort (· ≤ ·)) (q - 3) ≤ a + 1 := by
            clear * - hL_c2 hBs_c2 hCs_c2 hsp; omega
          have hg_tot : g ∣ (zC + g + maxSum (Cgr1.sort (· ≤ ·)) (q - 3)) := by
            refine dvd_add (dvd_add hg_zC (dvd_refl g)) ?_
            unfold maxSum; exact List.dvd_sum (fun y hy => (hCgr1_g' y ((Multiset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_drop hy))).1)
          by_cases heq_zB : zC + g + maxSum (Cgr1.sort (· ≤ ·)) (q - 3) = zB
          · -- EXACT BDY_C4 (`s = -1`, `B1 = Bgr`, `B2 = {a}`, `C1 = c ::ₘ {uC}`, `C2 = g ::ₘ Cgr2`, `z1 = uC`)!
            have ha_eq : a = zB - 1 := by clear * - heq_zB hbd_sum ha_lt; omega
            have hms1_eq : minSum (Cgr1.sort (· ≤ ·)) 1 = uC := by
              have hpos : 0 < (Cgr1.sort (· ≤ ·)).length := by rw [Multiset.length_sort]; exact hCgr1_c
              rw [minSum_one_eq_head hpos]
              have hmem : (Cgr1.sort (· ≤ ·))[0]'hpos ∈ Cgr1 := (Multiset.mem_sort (· ≤ ·)).mp (List.getElem_mem hpos)
              have h1 := huC_min _ hmem
              rcases List.mem_iff_getElem.mp ((Multiset.mem_sort (· ≤ ·)).mpr huC_Cgr1) with ⟨i, hi, hi_eq⟩
              have h2 := list_getElem_mono_of_pairwise (Multiset.pairwise_sort Cgr1 (· ≤ ·)) (Nat.zero_le i) hi
              rw [hi_eq] at h2; clear * - h1 h2; omega
            set B1 := Bgr; set B2 : Multiset ℕ := a ::ₘ 0
            set C1 : Multiset ℕ := c ::ₘ uC ::ₘ 0; set C2 := g ::ₘ Cgr2
            have hBp_sp : a ::ₘ Bgr = B1 + B2 := by dsimp [B1, B2]; simp only [← Multiset.singleton_add]; abel
            have hCp_sp : c ::ₘ Cgr = C1 + C2 := by rw [hCgr_eq1, hCgr1_eq]; dsimp [C1, C2]; simp only [← Multiset.singleton_add]; abel
            have hdiff : (C1.sum : ℤ) - (B1.sum : ℤ) = (zB : ℤ) + (-1) := by
              have hBs : B1.sum = uB + Bgr1.sum := by rw [hBgr_eq, Multiset.sum_cons]
              rw [hBs]; dsimp [C1]; simp only [Multiset.sum_cons, Multiset.sum_singleton]
              clear * - hBs_c2 hCs_c2 hsp hms1_eq heq_zB ha_eq hzB3; omega
            have hcards : (B1.card + C1.card + 1 = p ∧ B2.card + C2.card + 1 = q) ∨
                (B1.card + C1.card + 1 = q ∧ B2.card + C2.card + 1 = p) := by
              left; dsimp [B1, C1, B2, C2]
              have hc2 : Cgr2.card = q - 3 := by
                have := congrArg Multiset.card hCgr1_eq; rw [Multiset.card_cons] at this; clear * - this hrem_eq hCgr1_c; omega
              simp only [Multiset.card_cons, Multiset.card_singleton, hc2]
              dsimp [B1] at hB1_c; clear * - hB1_c hB1_p4 hp5 hpq; omega
            have hzC_lt_zB1 : zC + 2 ≤ zB := by clear * - heq_zB hg3; omega
            have hC1'_eq : C1.erase uC = c ::ₘ 0 := by
              dsimp [C1]; rw [show c ::ₘ ({uC} : Multiset ℕ) = c ::ₘ uC ::ₘ 0 from rfl, Multiset.cons_swap, Multiset.erase_cons_head]; rfl
            refine solve_c4_4way_self hzB3 hzC3 le_rfl (by omega) hB_eq_zB hC_eq_zC hBp_sp hCp_sp
              hB_sum hC_sum hpq_s hcards hBp_3 hCp_3 hdiff ?_ ?_
            · left; refine ⟨uC, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _), by clear * - huC_g hzC_lt_zB1; omega,
                by rw [hC1'_eq]; exact Multiset.cons_ne_zero, Or.inl (Or.inr (by rw [hC1'_eq]; simp))⟩
            · right; refine ⟨a, Multiset.mem_cons_self _ _, by clear * - ha_eq hzC_lt_zB1; omega,
                Multiset.cons_ne_zero, Or.inl (Or.inl (by dsimp [B2]; exact Multiset.erase_cons_head a 0))⟩
          · -- STAR_C_zBc closes!
            have hle_zB3 : zC + g + maxSum (Cgr1.sort (· ≤ ·)) (q - 3) ≤ zB - 2 := by
              have hlt : zC + g + maxSum (Cgr1.sort (· ≤ ·)) (q - 3) < zB := by clear * - hbd_sum ha_lt heq_zB; omega
              have hge := Nat.le_of_dvd (by clear * - hlt; omega) (Nat.dvd_sub hg_zB hg_tot)
              clear * - hge hlt hg3; omega
            rcases list_split_maxSum (L := Cgr1.sort (· ≤ ·)) (k := q - 3) (by rw [Multiset.length_sort]; clear * - hrem_eq hCgr1_c; omega) with
              ⟨C_top, C_bot, hCtop_sp, hCtop_c, hCtop_s⟩
            by_cases hex : ∃ u ∈ Bgr, ¬ a ∣ u
            · have hsub_le : zC ::ₘ g ::ₘ C_top ≤ zC ::ₘ Cgr := by
                rw [hCgr_eq1, ← Multiset.sort_eq Cgr1 (· ≤ ·), hCtop_sp]
                exact Multiset.cons_le_cons zC (Multiset.cons_le_cons g (Multiset.le_add_right _ _))
              have hsub_c : p - 1 ≤ (zC ::ₘ g ::ₘ C_top).card := by
                rw [Multiset.card_cons, Multiset.card_cons, hCtop_c]; clear * - hp4 hpq; omega
              have hms_le : minSum ((zC ::ₘ Cgr).sort (· ≤ ·)) (p - 1) ≤ zB - 2 := by
                have h1 := minSum_le_submultiset_sum_of_le hsub_le hsub_c
                rw [Multiset.sum_cons, Multiset.sum_cons, hCtop_s] at h1; clear * - h1 hle_zB3; omega
              exact hstar_C_free (le_trans hsub_c (Multiset.card_le_card hsub_le)) hms_le (Or.inr hex)
            · push Not at hex
              have h2a := hall_dvd_2a hex
              have hCgr1_sum_le : zC + Cgr1.sum ≤ zB - 2 := by
                have hms1_le : minSum (Cgr1.sort (· ≤ ·)) 1 ≤ zC := by
                  have hpos : 0 < (Cgr1.sort (· ≤ ·)).length := by rw [Multiset.length_sort]; exact hCgr1_c
                  rw [minSum_one_eq_head hpos]; exact (hCgr1_g' _ ((Multiset.mem_sort (· ≤ ·)).mp (List.getElem_mem hpos))).2
                clear * - hsp hms1_le hbd_sum h2a hg3; omega
              have hsub_c : p - 1 ≤ (zC ::ₘ Cgr1).card := by
                rw [Multiset.card_cons]; clear * - hrem_eq hCgr1_c hp4 hpq; omega
              exact hstar_C_resg hsub_c (le_trans (minSum_le_submultiset_sum_of_le le_rfl hsub_c) (by rw [Multiset.sum_cons]; exact hCgr1_sum_le))
        · by_cases hB1_p3 : Bgr1.card = p - 3
          · -- Bgr.card = p - 2: L_c2 = c - Bgr.sum = zB + a - Cg.sum ≥ zB - 1 -> Cg.sum ≤ a + 1 ≤ zB!
            rw [hB1_p3, min_self, Nat.sub_self, ← hB1_p3] at hL_c2
            have hmxB : maxSum (Bgr1.sort (· ≤ ·)) Bgr1.card = Bgr1.sum := by
              have := minSum_add_maxSum_eq_sum (M := Bgr1) (a := 0) (Nat.zero_le _); simpa [minSum] using this
            rw [hmxB] at hL_c2
            simp only [minSum, List.take_zero, List.sum_nil, Multiset.sum_cons, Multiset.sum_zero, add_zero] at hL_c2 hBs_c2 hCs_c2
            have hCg_bd : (zC ::ₘ Cgr).sum ≤ a + 1 := by
              rw [Multiset.sum_cons, hCgr_eq1, Multiset.sum_cons]; clear * - hL_c2 hBs_c2 hCs_c2; omega
            have hg_Cg : g ∣ (zC ::ₘ Cgr).sum := Multiset.dvd_sum (fun y hy => by
              rcases Multiset.mem_cons.mp hy with rfl | hy; exact hg_zC; exact (hCgr_g y hy).1)
            by_cases heq_Cg : (zC ::ₘ Cgr).sum = zB
            · -- EXACT double-singleton-star BDY_C4 (`C1 = {c}, B2 = {a}, s = -1`)!
              have ha_eq : a = zB - 1 := by clear * - heq_Cg hCg_bd ha_lt; omega
              set B1 := Bgr; set B2 : Multiset ℕ := a ::ₘ 0
              set C1 : Multiset ℕ := c ::ₘ 0; set C2 := Cgr
              have hBp_sp : a ::ₘ Bgr = B1 + B2 := by dsimp [B1, B2]; simp only [← Multiset.singleton_add]; abel
              have hCp_sp : c ::ₘ Cgr = C1 + C2 := rfl
              have hdiff : (C1.sum : ℤ) - (B1.sum : ℤ) = (zB : ℤ) + (-1) := by
                have hBs : B1.sum = uB + Bgr1.sum := by rw [hBgr_eq, Multiset.sum_cons]
                rw [Multiset.sum_cons, hCgr_eq1, Multiset.sum_cons] at heq_Cg
                rw [hBs]; dsimp [C1]; simp only [Multiset.sum_singleton]
                clear * - hBs_c2 hCs_c2 heq_Cg ha_eq hzB3; omega
              have hcards : (B1.card + C1.card + 1 = p ∧ B2.card + C2.card + 1 = q) ∨
                  (B1.card + C1.card + 1 = q ∧ B2.card + C2.card + 1 = p) := by
                left; dsimp [B1, C1, B2, C2]
                have hcgr : Cgr.card = q - 2 := by
                  have := congrArg Multiset.card hCgr_eq1; dsimp [C2] at this; rw [Multiset.card_cons] at this
                  clear * - this hcard_c2 hB1_p3 hp4; omega
                simp only [Multiset.card_singleton, hcgr]
                dsimp [B1] at hB1_c; clear * - hB1_c hB1_p3 hp4 hpq; omega
              have hzC_lt_zB1 : zC + 2 ≤ zB := by
                have h1 := multiset_sum_ge_mul_card_comm (m := C2) (fun y hy => (hCgr_g y hy).2.1)
                rw [Multiset.sum_cons] at heq_Cg; clear * - heq_Cg h1 hCgr2; omega
              refine solve_c4_4way_self hzB3 hzC3 le_rfl (by omega) hB_eq_zB hC_eq_zC hBp_sp hCp_sp
                hB_sum hC_sum hpq_s hcards hBp_3 hCp_3 hdiff ?_ ?_
              · right; refine ⟨c, Multiset.mem_cons_self _ _, ?_, Multiset.card_pos.mp (by clear * - hBgr2; omega : 0 < B1.card),
                  Or.inl (Or.inl (by dsimp [C1]; exact Multiset.erase_cons_head c 0))⟩
                have h1 := multiset_sum_ge_mul_card_comm (m := B1) (fun x hx => (hBgr_g x hx).2.1)
                dsimp [C1] at hdiff; simp only [Multiset.sum_singleton] at hdiff
                clear * - hdiff h1 hBgr2; omega
              · right; refine ⟨a, Multiset.mem_cons_self _ _, by clear * - ha_eq hzC_lt_zB1; omega,
                  Multiset.card_pos.mp (by clear * - hCgr2; omega), Or.inl (Or.inl (by dsimp [B2]; exact Multiset.erase_cons_head a 0))⟩
            · -- Cg.sum ≤ zB - g ≤ zB - 3 -> STAR_C_zBc closes (double singleton star if p = q, else erase g)!
              have hle_zB3 : (zC ::ₘ Cgr).sum ≤ zB - 2 := by
                have hlt : (zC ::ₘ Cgr).sum < zB := by clear * - hCg_bd ha_lt heq_Cg; omega
                have hge := Nat.le_of_dvd (by clear * - hlt; omega) (Nat.dvd_sub hg_zB hg_Cg)
                clear * - hge hlt hg3; omega
              have hCg_c : (zC ::ₘ Cgr).card = q - 1 := by
                rw [Multiset.card_cons]; clear * - hcard_gr hB1_c hB1_p3 hp4 hpq; omega
              by_cases hp_eq_q : p = q
              · exact hstar_C_free (by rw [hCg_c, hp_eq_q]) (le_trans (minSum_le_submultiset_sum_of_le le_rfl (by rw [hCg_c, hp_eq_q])) hle_zB3)
                  (Or.inl (by rw [hCg_c, hp_eq_q]))
              · have hp_lt_q : p < q := lt_of_le_of_ne hpq hp_eq_q
                have hCg1_c : p - 1 ≤ (zC ::ₘ Cgr1).card := by
                  have h1 := congrArg Multiset.card hCgr_eq1; rw [Multiset.card_cons] at h1
                  rw [Multiset.card_cons] at hCg_c ⊢; clear * - h1 hCg_c hp_lt_q; omega
                have hCg1_s : (zC ::ₘ Cgr1).sum ≤ zB - 2 := by
                  rw [Multiset.sum_cons, hCgr_eq1, Multiset.sum_cons] at hle_zB3
                  rw [Multiset.sum_cons]; clear * - hle_zB3; omega
                exact hstar_C_resg hCg1_c (le_trans (minSum_le_submultiset_sum_of_le le_rfl hCg1_c) hCg1_s)
          · -- Bgr1.card ≥ p - 2 (so Bgr.card ≥ p - 1): STAR_B_zBc (ZERO removal since g ∈ Cgr!) or BDY_C4!
            have hB1_ge_p2 : p - 2 ≤ Bgr1.card := by clear * - hB_ge hB1_c hB1_p4 hB1_p3 hp4; omega
            rw [Nat.min_eq_left (by clear * - hB1_ge_p2; omega), Nat.sub_self] at hL_c2
            simp only [minSum, List.take_zero, List.sum_nil, Multiset.sum_cons, Multiset.sum_zero, add_zero] at hL_c2
            set M_b := uB + maxSum (Bgr1.sort (· ≤ ·)) (p - 3)
            have hM_le_c : M_b + zB - 1 ≤ c := by dsimp [M_b]; clear * - hL_c2 hzB3; omega
            by_cases hst : minSum (Bgr.sort (· ≤ ·)) (p - 1) ≤ c - 2
            · -- STAR_B_zBc with B_res = {a}, B_free = Bgr (g ∈ Cgr gives (a, g) in T2!)
              have hms_g : g ∣ minSum (Bgr.sort (· ≤ ·)) (p - 1) := by
                unfold minSum; exact List.dvd_sum (fun x hx => (hBgr_g x ((Multiset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hx))).1)
              have hms_ne : (minSum (Bgr.sort (· ≤ ·)) (p - 1) : ℤ) ≠ (c : ℤ) - (zB : ℤ) := fun heq => by
                apply hng_c
                have h1 : (g : ℤ) ∣ ((c : ℤ) - (zB : ℤ)) := heq ▸ Int.ofNat_dvd.mpr hms_g
                have h2 := dvd_add h1 (Int.ofNat_dvd.mpr hg_zB); rw [sub_add_cancel] at h2; exact Int.ofNat_dvd.mp h2
              exact aag_star_b_self hzB3 hc3 hp4 hpq (Or.inl rfl) hB_eq_zB hC_eq
                (B_res := a ::ₘ 0) (B_free := Bgr) (by rw [Multiset.cons_add, zero_add])
                hB_sum hC_sum hpq_s hBC_pq hBp_3 hCg_3 (by clear * - hB1_c hB1_ge_p2 hp4; omega) hst hms_ne
                (Or.inr ⟨a, g, Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)),
                  Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hg_Cgr)),
                  aag_nodiv_self hng_a hna_g (fun t ht => by
                    rcases Multiset.mem_add.mp ht with h | h
                    · rcases Multiset.mem_cons.mp h with rfl | h; exact Or.inl rfl; exact Or.inr (hBgr_g t h).1
                    · rcases Multiset.mem_cons.mp h with rfl | h; exact Or.inr hg_zC; exact Or.inr (hCgr_g t h).1)⟩)
            · -- c - M_b = zB + sL with sL ∈ {-1, +1} -> BDY_C4 via solve_c4_4way_self!
              rcases list_split_maxSum (L := Bgr1.sort (· ≤ ·)) (k := p - 3) (by rw [Multiset.length_sort]; clear * - hB1_ge_p2; omega) with
                ⟨B_top, B_bot, hB_sp, hBt_c, hBt_s⟩
              have hBgr1_sp : Bgr1 = B_top + B_bot := by rw [← Multiset.sort_eq Bgr1 (· ≤ ·), hB_sp]
              have hBbot_ne : B_bot ≠ 0 := by
                intro h0; have := congrArg Multiset.card hBgr1_sp
                rw [h0, add_zero, hBt_c] at this; clear * - this hB1_ge_p2 hp4; omega
              rcases Multiset.exists_mem_of_ne_zero hBbot_ne with ⟨y2, hy2_bot⟩
              have hy2_g : g ∣ y2 ∧ y2 ≤ zB := hBgr1_g' y2 (by rw [hBgr1_sp]; exact Multiset.mem_add.mpr (Or.inr hy2_bot))
              have hms_le_Mz : minSum (Bgr.sort (· ≤ ·)) (p - 1) ≤ M_b + zB := by
                have hle : uB ::ₘ y2 ::ₘ B_top ≤ Bgr := by
                  rw [hBgr_eq, hBgr1_sp]; refine Multiset.cons_le_cons uB ?_
                  rw [← Multiset.cons_erase hy2_bot, Multiset.add_cons]
                  exact Multiset.cons_le_cons y2 (Multiset.le_add_right _ _)
                have hc_eq : (uB ::ₘ y2 ::ₘ B_top).card = p - 1 := by
                  rw [Multiset.card_cons, Multiset.card_cons, hBt_c]; clear * - hp4; omega
                have h1 := minSum_le_submultiset_sum0 hle hc_eq
                rw [Multiset.sum_cons, Multiset.sum_cons, hBt_s] at h1
                dsimp [M_b]; clear * - h1 hy2_g; omega
              set sL : ℤ := (c : ℤ) - (M_b : ℤ) - (zB : ℤ)
              have hsL_lo : -1 ≤ sL := by dsimp [sL]; clear * - hM_le_c hzB3; omega
              have hsL_hi : sL ≤ 1 := by dsimp [sL]; clear * - hst hms_le_Mz; omega
              have hsL_ne0 : sL ≠ 0 := fun h0 => by
                apply hng_c
                have hg_Mb : g ∣ M_b := by
                  dsimp [M_b]; refine dvd_add huB_g.1 ?_
                  unfold maxSum; exact List.dvd_sum (fun x hx => (hBgr1_g' x ((Multiset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_drop hx))).1)
                have hceq : c = M_b + zB := by dsimp [sL] at h0; clear * - h0; omega
                rw [hceq]; exact dvd_add hg_Mb hg_zB
              have hy2_ne : (y2 : ℤ) ≠ (zC : ℤ) + sL := fun heq => by
                have h1 : (g : ℤ) ∣ sL := by
                  have : sL = (y2 : ℤ) - (zC : ℤ) := by clear * - heq; omega
                  rw [this]; exact dvd_sub (Int.ofNat_dvd.mpr hy2_g.1) (Int.ofNat_dvd.mpr hg_zC)
                have h2 : g ∣ Int.natAbs sL := Int.natCast_dvd.mp h1
                have habs : Int.natAbs sL = 1 := by clear * - hsL_lo hsL_hi hsL_ne0; omega
                rw [habs] at h2; have := Nat.le_of_dvd Nat.one_pos h2; clear * - this hg3; omega
              set B1 := uB ::ₘ B_top; set B2 := a ::ₘ B_bot
              set C1 : Multiset ℕ := c ::ₘ 0; set C2 := Cgr
              have hBp_sp : a ::ₘ Bgr = B1 + B2 := by
                rw [hBgr_eq, hBgr1_sp]; dsimp [B1, B2]; simp only [← Multiset.singleton_add]; abel
              have hCp_sp : c ::ₘ Cgr = C1 + C2 := rfl
              have hdiff : (C1.sum : ℤ) - (B1.sum : ℤ) = (zB : ℤ) + sL := by
                dsimp [B1, C1, sL, M_b]; simp only [Multiset.sum_cons, Multiset.sum_singleton, hBt_s]; omega
              have hcards : (B1.card + C1.card + 1 = p ∧ B2.card + C2.card + 1 = q) ∨
                  (B1.card + C1.card + 1 = q ∧ B2.card + C2.card + 1 = p) := by
                left
                have h1 : B1.card + C1.card + 1 = p := by
                  dsimp [B1, C1]; simp only [Multiset.card_cons, Multiset.card_singleton, hBt_c]; clear * - hp4; omega
                have htot : B1.card + C1.card + 1 + (B2.card + C2.card + 1) = p + q := by
                  have hb := congrArg Multiset.card (show B = zB ::ₘ (B1 + B2) by rw [hB_eq_zB, hBp_sp])
                  have hc := congrArg Multiset.card (show C = zC ::ₘ (C1 + C2) by rw [hC_eq_zC, hCp_sp])
                  simp only [Multiset.card_cons, Multiset.card_add] at hb hc ⊢; clear * - hb hc hBC_pq; omega
                exact ⟨h1, by clear * - h1 htot; omega⟩
              have hB2'_eq : B2.erase y2 = a ::ₘ B_bot.erase y2 := by
                dsimp [B2]; rw [show a ::ₘ B_bot = (a ::ₘ 0) + B_bot by simp, Multiset.erase_add_right_pos _ hy2_bot]; simp
              have hnd_T2 : NoDivIn (B2.erase y2 + C2) a g := aag_nodiv_self hng_a hna_g (fun t ht => by
                rcases Multiset.mem_add.mp ht with h | h
                · rw [hB2'_eq] at h; rcases Multiset.mem_cons.mp h with rfl | h
                  · exact Or.inl rfl
                  · exact Or.inr (hBgr1_g' t (by rw [hBgr1_sp]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_of_mem_erase h)))).1
                · exact Or.inr (hCgr_g t h).1)
              refine solve_c4_4way_self hzB3 hzC3 hsL_lo hsL_hi hB_eq_zB hC_eq_zC hBp_sp hCp_sp
                hB_sum hC_sum hpq_s hcards hBp_3 hCp_3 hdiff ?_ ?_
              · right; refine ⟨c, Multiset.mem_cons_self _ _, ?_, Multiset.cons_ne_zero,
                  Or.inl (Or.inl (by dsimp [C1]; exact Multiset.erase_cons_head c 0))⟩
                have hB1s : 3 ≤ B1.sum := by dsimp [B1]; rw [Multiset.sum_cons]; clear * - huB_g; omega
                dsimp [C1] at hdiff; simp only [Multiset.sum_singleton] at hdiff
                clear * - hdiff hB1s; omega
              · by_cases hlt : (y2 : ℤ) ≤ (zC : ℤ) + sL - 1
                · left; refine ⟨y2, Multiset.mem_cons_of_mem hy2_bot, hlt,
                    by rw [hB2'_eq]; exact Multiset.cons_ne_zero, Or.inr (Or.inr ⟨a, g,
                      Multiset.mem_add.mpr (Or.inl (by rw [hB2'_eq]; exact Multiset.mem_cons_self _ _)),
                      Multiset.mem_add.mpr (Or.inr hg_Cgr), hnd_T2⟩)⟩
                · right; refine ⟨y2, Multiset.mem_cons_of_mem hy2_bot,
                    by clear * - hlt hy2_ne; omega, Multiset.card_pos.mp (by clear * - hCgr2; omega),
                    Or.inr (Or.inr ⟨a, g,
                      Multiset.mem_add.mpr (Or.inl (by rw [hB2'_eq]; exact Multiset.mem_cons_self _ _)),
                      Multiset.mem_add.mpr (Or.inr hg_Cgr), hnd_T2⟩)⟩

private lemma solve_aag_type1_nonconst_gt {d p q s g a c zB zC : ℕ} {B C Bgr Cgr : Multiset ℕ}
    (hg3 : 3 ≤ g) (ha3 : 3 ≤ a) (ha_lt : a < zB) (hzBC : zB < zC) (hzC_lt : zC < c)
    (hng_a : ¬ g ∣ a) (hng_c : ¬ g ∣ c) (hna_g : ¬ a ∣ g)
    (hg_zB : g ∣ zB) (hg_zC : g ∣ zC) (hzB_ge : g ≤ zB)
    (hBgr2 : 2 ≤ Bgr.card) (hCgr2 : 2 ≤ Cgr.card)
    (hg_in : g ∈ Bgr ∨ g ∈ Cgr)
    (hBgr_g : ∀ x ∈ Bgr, g ∣ x ∧ 3 ≤ x ∧ x ≤ zB)
    (hCgr_g : ∀ y ∈ Cgr, g ∣ y ∧ 3 ≤ y ∧ y ≤ zC)
    (hp4 : 4 ≤ p) (hpq : p ≤ q) (hpq_s : p + q + s = d)
    (hB_eq : B = a ::ₘ zB ::ₘ Bgr) (hC_eq : C = c ::ₘ zC ::ₘ Cgr)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hBC_pq : B.card + C.card = p + q) :
    Realizable2 d p q s B C := by
  have hzB3 : 3 ≤ zB := by clear * - hzB_ge hg3; omega
  have hzC3 : 3 ≤ zC := by clear * - hzBC hzB3; omega
  have hc3 : 3 ≤ c := by clear * - hzC_lt hzC3; omega
  have hzC_2g : 2 * g ≤ zC := by
    have h1 := Nat.le_of_dvd (by clear * - hzBC; omega) (Nat.dvd_sub hg_zC hg_zB)
    clear * - h1 hzB_ge hzBC; omega
  have hB_eq_zB : B = zB ::ₘ (a ::ₘ Bgr) := by rw [hB_eq, Multiset.cons_swap]
  have hC_eq_zC : C = zC ::ₘ (c ::ₘ Cgr) := by rw [hC_eq, Multiset.cons_swap]
  have hBp_3 : ∀ x ∈ a ::ₘ Bgr, 3 ≤ x := fun x hx => by
    rcases Multiset.mem_cons.mp hx with rfl | hx; exact ha3; exact (hBgr_g x hx).2.1
  have hCp_3 : ∀ y ∈ c ::ₘ Cgr, 3 ≤ y := fun y hy => by
    rcases Multiset.mem_cons.mp hy with rfl | hy; exact hc3; exact (hCgr_g y hy).2.1
  have hCg_3 : ∀ y ∈ zC ::ₘ Cgr, 3 ≤ y := fun y hy => by
    rcases Multiset.mem_cons.mp hy with rfl | hy; exact hzC3; exact (hCgr_g y hy).2.1
  have hcard_gr : Bgr.card + Cgr.card + 4 = p + q := by
    have hb := congrArg Multiset.card hB_eq; rw [Multiset.card_cons, Multiset.card_cons] at hb
    have hc := congrArg Multiset.card hC_eq; rw [Multiset.card_cons, Multiset.card_cons] at hc
    clear * - hb hc hBC_pq; omega
  have hBgr_g' : ∀ x ∈ Bgr, g ∣ x ∧ x ≤ zB := fun x hx => ⟨(hBgr_g x hx).1, (hBgr_g x hx).2.2⟩
  have hCgr_g' : ∀ y ∈ Cgr, g ∣ y ∧ y ≤ zC := fun y hy => ⟨(hCgr_g y hy).1, (hCgr_g y hy).2.2⟩
  have hnc_Bgr : ∀ x ∈ Bgr, ¬ c ∣ x := fun x hx hd => by
    have h := hBgr_g x hx; have := Nat.le_of_dvd (by clear * - h; omega) hd; clear * - this h hzBC hzC_lt; omega
  have hnc_Cgr : ∀ y ∈ Cgr, ¬ c ∣ y := fun y hy hd => by
    have h := hCgr_g y hy; have := Nat.le_of_dvd (by clear * - h; omega) hd; clear * - this h hzC_lt; omega
  -- Helper: given B_res + B_free = a ::ₘ Bgr with a ∈ B_res, g ∈ B_res + Cgr, uB ∈ B_free,
  -- B_free = uB ::ₘ B_rest, p - 2 ≤ B_rest.card, and c - (uB + maxSum B_rest (p - 3)) ≥ zB - 1,
  -- close via STAR_B_zBc OR BDY_C4 on (B, C) at (zB, zC)!
  have hclose_starB_or_bdy : ∀ (B_res B_free B_rest : Multiset ℕ) (uB : ℕ),
      a ::ₘ Bgr = B_res + B_free → B_free = uB ::ₘ B_rest →
      a ∈ B_res → (g ∈ B_res ∨ g ∈ Cgr) →
      (∀ x ∈ B_free, g ∣ x ∧ x ≤ zB) → p - 2 ≤ B_rest.card →
      (zB : ℤ) - 1 ≤ (c : ℤ) - (uB + maxSum (B_rest.sort (· ≤ ·)) (p - 3) : ℤ) →
      Realizable2 d p q s B C := by
    intro B_res B_free B_rest uB hBp_rf hBf_eq ha_res hg_res hBf_g hBr_ge hM_le
    have huB_g : g ∣ uB ∧ uB ≤ zB := hBf_g uB (by rw [hBf_eq]; exact Multiset.mem_cons_self _ _)
    have hBr_g : ∀ x ∈ B_rest, g ∣ x ∧ x ≤ zB := fun x hx => hBf_g x (by rw [hBf_eq]; exact Multiset.mem_cons_of_mem hx)
    set M_b := uB + maxSum (B_rest.sort (· ≤ ·)) (p - 3)
    by_cases hst : minSum (B_free.sort (· ≤ ·)) (p - 1) ≤ c - 2
    · have hms_g : g ∣ minSum (B_free.sort (· ≤ ·)) (p - 1) := by
        unfold minSum; exact List.dvd_sum (fun x hx => (hBf_g x ((Multiset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hx))).1)
      have hms_ne : (minSum (B_free.sort (· ≤ ·)) (p - 1) : ℤ) ≠ (c : ℤ) - (zB : ℤ) := fun heq => by
        apply hng_c
        have h1 : (g : ℤ) ∣ ((c : ℤ) - (zB : ℤ)) := heq ▸ Int.ofNat_dvd.mpr hms_g
        have h2 := dvd_add h1 (Int.ofNat_dvd.mpr hg_zB); rw [sub_add_cancel] at h2; exact Int.ofNat_dvd.mp h2
      have hBf_c : p - 1 ≤ B_free.card := by rw [hBf_eq, Multiset.card_cons]; clear * - hBr_ge hp4; omega
      exact aag_star_b_self hzB3 hc3 hp4 hpq (Or.inl rfl) hB_eq_zB hC_eq hBp_rf
        hB_sum hC_sum hpq_s hBC_pq hBp_3 hCg_3 hBf_c hst hms_ne
        (Or.inr ⟨a, g, Multiset.mem_add.mpr (Or.inl ha_res),
          by rcases hg_res with h | h; exact Multiset.mem_add.mpr (Or.inl h); exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h)),
          aag_nodiv_self hng_a hna_g (fun t ht => by
            rcases Multiset.mem_add.mp ht with h | h
            · rcases Multiset.mem_cons.mp h with rfl | h; exact Or.inl rfl; exact Or.inr (hBgr_g t h).1
            · rcases Multiset.mem_cons.mp h with rfl | h; exact Or.inr hg_zC; exact Or.inr (hCgr_g t h).1)⟩)
    · rcases list_split_maxSum (L := B_rest.sort (· ≤ ·)) (k := p - 3) (by rw [Multiset.length_sort]; clear * - hBr_ge; omega) with
        ⟨B_top, B_bot, hB_sp, hBt_c, hBt_s⟩
      have hBr_sp : B_rest = B_top + B_bot := by rw [← Multiset.sort_eq B_rest (· ≤ ·), hB_sp]
      have hBbot_ne : B_bot ≠ 0 := by
        intro h0; have := congrArg Multiset.card hBr_sp; rw [h0, add_zero, hBt_c] at this; clear * - this hBr_ge hp4; omega
      rcases Multiset.exists_mem_of_ne_zero hBbot_ne with ⟨y2, hy2_bot⟩
      have hy2_g : g ∣ y2 ∧ y2 ≤ zB := hBr_g y2 (by rw [hBr_sp]; exact Multiset.mem_add.mpr (Or.inr hy2_bot))
      have hms_le_Mz : minSum (B_free.sort (· ≤ ·)) (p - 1) ≤ M_b + zB := by
        have hle : uB ::ₘ y2 ::ₘ B_top ≤ B_free := by
          rw [hBf_eq, hBr_sp]; refine Multiset.cons_le_cons uB ?_
          rw [← Multiset.cons_erase hy2_bot, Multiset.add_cons]
          exact Multiset.cons_le_cons y2 (Multiset.le_add_right _ _)
        have hc_eq : (uB ::ₘ y2 ::ₘ B_top).card = p - 1 := by
          rw [Multiset.card_cons, Multiset.card_cons, hBt_c]; clear * - hp4; omega
        have h1 := minSum_le_submultiset_sum0 hle hc_eq
        rw [Multiset.sum_cons, Multiset.sum_cons, hBt_s] at h1
        dsimp [M_b]; clear * - h1 hy2_g; omega
      set sL : ℤ := (c : ℤ) - (M_b : ℤ) - (zB : ℤ)
      have hsL_lo : -1 ≤ sL := by dsimp [sL, M_b]; clear * - hM_le; omega
      have hsL_hi : sL ≤ 1 := by dsimp [sL]; clear * - hst hms_le_Mz; omega
      have hsL_ne0 : sL ≠ 0 := fun h0 => by
        apply hng_c
        have hg_Mb : g ∣ M_b := by
          dsimp [M_b]; refine dvd_add huB_g.1 ?_
          unfold maxSum; exact List.dvd_sum (fun x hx => (hBr_g x ((Multiset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_drop hx))).1)
        have hceq : c = M_b + zB := by dsimp [sL] at h0; clear * - h0; omega
        rw [hceq]; exact dvd_add hg_Mb hg_zB
      have hy2_ne : (y2 : ℤ) ≠ (zC : ℤ) + sL := fun heq => by
        have h1 : (g : ℤ) ∣ sL := by
          have : sL = (y2 : ℤ) - (zC : ℤ) := by clear * - heq; omega
          rw [this]; exact dvd_sub (Int.ofNat_dvd.mpr hy2_g.1) (Int.ofNat_dvd.mpr hg_zC)
        have h2 : g ∣ Int.natAbs sL := Int.natCast_dvd.mp h1
        have habs : Int.natAbs sL = 1 := by clear * - hsL_lo hsL_hi hsL_ne0; omega
        rw [habs] at h2; have := Nat.le_of_dvd Nat.one_pos h2; clear * - this hg3; omega
      set B1 := uB ::ₘ B_top; set B2 := B_res + B_bot
      set C1 : Multiset ℕ := c ::ₘ 0; set C2 := Cgr
      have hBp_sp : a ::ₘ Bgr = B1 + B2 := by
        rw [hBp_rf, hBf_eq, hBr_sp]; dsimp [B1, B2]; simp only [← Multiset.singleton_add]; abel
      have hCp_sp : c ::ₘ Cgr = C1 + C2 := rfl
      have hdiff : (C1.sum : ℤ) - (B1.sum : ℤ) = (zB : ℤ) + sL := by
        dsimp [B1, C1, sL, M_b]; simp only [Multiset.sum_cons, Multiset.sum_singleton, hBt_s]; omega
      have hcards : (B1.card + C1.card + 1 = p ∧ B2.card + C2.card + 1 = q) ∨
          (B1.card + C1.card + 1 = q ∧ B2.card + C2.card + 1 = p) := by
        left
        have h1 : B1.card + C1.card + 1 = p := by
          dsimp [B1, C1]; simp only [Multiset.card_cons, Multiset.card_singleton, hBt_c]; clear * - hp4; omega
        have htot : B1.card + C1.card + 1 + (B2.card + C2.card + 1) = p + q := by
          have hb := congrArg Multiset.card (show B = zB ::ₘ (B1 + B2) by rw [hB_eq_zB, hBp_sp])
          have hc := congrArg Multiset.card (show C = zC ::ₘ (C1 + C2) by rw [hC_eq_zC, hCp_sp])
          simp only [Multiset.card_cons, Multiset.card_add] at hb hc ⊢; clear * - hb hc hBC_pq; omega
        exact ⟨h1, by clear * - h1 htot; omega⟩
      have hB2'_eq : B2.erase y2 = B_res + B_bot.erase y2 := by
        dsimp [B2]; exact Multiset.erase_add_right_pos B_res hy2_bot
      have hnd_T2 : NoDivIn (B2.erase y2 + C2) a g := aag_nodiv_self hng_a hna_g (fun t ht => by
        rcases Multiset.mem_add.mp ht with h | h
        · have ht_Bp : t ∈ a ::ₘ Bgr := by rw [hBp_sp]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_of_mem_erase h))
          rcases Multiset.mem_cons.mp ht_Bp with rfl | h'; exact Or.inl rfl; exact Or.inr (hBgr_g t h').1
        · exact Or.inr (hCgr_g t h).1)
      have ha_B2' : a ∈ B2.erase y2 := by rw [hB2'_eq]; exact Multiset.mem_add.mpr (Or.inl ha_res)
      have hg_T2 : g ∈ B2.erase y2 + C2 := by
        rcases hg_res with h | h
        · exact Multiset.mem_add.mpr (Or.inl (by rw [hB2'_eq]; exact Multiset.mem_add.mpr (Or.inl h)))
        · exact Multiset.mem_add.mpr (Or.inr h)
      refine solve_c4_4way_self hzB3 hzC3 hsL_lo hsL_hi hB_eq_zB hC_eq_zC hBp_sp hCp_sp
        hB_sum hC_sum hpq_s hcards hBp_3 hCp_3 hdiff ?_ ?_
      · right; refine ⟨c, Multiset.mem_cons_self _ _, ?_, Multiset.cons_ne_zero,
          Or.inl (Or.inl (by dsimp [C1]; exact Multiset.erase_cons_head c 0))⟩
        have hB1s : 3 ≤ B1.sum := by
          dsimp [B1]; rw [Multiset.sum_cons]
          have := hBp_3 uB (by rw [hBp_rf, hBf_eq]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
          omega
        dsimp [C1] at hdiff; simp only [Multiset.sum_singleton] at hdiff
        clear * - hdiff hB1s; omega
      · by_cases hlt : (y2 : ℤ) ≤ (zC : ℤ) + sL - 1
        · left; refine ⟨y2, Multiset.mem_add.mpr (Or.inr hy2_bot), hlt,
            multiset_ne_zero_of_mem ha_B2', Or.inr (Or.inr ⟨a, g, Multiset.mem_add.mpr (Or.inl ha_B2'), hg_T2, hnd_T2⟩)⟩
        · right; refine ⟨y2, Multiset.mem_add.mpr (Or.inr hy2_bot), by clear * - hlt hy2_ne; omega,
            Multiset.card_pos.mp (by clear * - hCgr2; omega),
            Or.inr (Or.inr ⟨a, g, Multiset.mem_add.mpr (Or.inl ha_B2'), hg_T2, hnd_T2⟩)⟩
  -- Now split on g ∈ Cgr vs g ∈ Bgr and run mod-g 2-pair Helly on SWAPPED (C, B) at (zC, zB)!
  rcases hg_in with hg_Bgr | hg_Cgr
  · -- Subcase A: g ∈ Bgr!
    set Bgr1 := Bgr.erase g
    have hBgr_eq1 : Bgr = g ::ₘ Bgr1 := (Multiset.cons_erase hg_Bgr).symm
    have hBgr1_c : 1 ≤ Bgr1.card := by
      have := congrArg Multiset.card hBgr_eq1; rw [Multiset.card_cons] at this; clear * - this hBgr2; omega
    have hBgr1_g' : ∀ x ∈ Bgr1, g ∣ x ∧ x ≤ zB := fun x hx =>
      ⟨(hBgr_g x (Multiset.mem_of_mem_erase hx)).1, (hBgr_g x (Multiset.mem_of_mem_erase hx)).2.2⟩
    rcases multiset_min_exists (Multiset.card_pos.mp (by clear * - hCgr2; omega : 0 < Cgr.card)) with ⟨uC, huC_Cgr, _⟩
    set Cgr1 := Cgr.erase uC
    have hCgr_eq1 : Cgr = uC ::ₘ Cgr1 := (Multiset.cons_erase huC_Cgr).symm
    have huC_g := hCgr_g uC huC_Cgr
    have hCgr1_g' : ∀ y ∈ Cgr1, g ∣ y ∧ y ≤ zC := fun y hy =>
      ⟨(hCgr_g y (Multiset.mem_of_mem_erase hy)).1, (hCgr_g y (Multiset.mem_of_mem_erase hy)).2.2⟩
    -- Candidate 1 (swapped): B_sw = zC ::ₘ (c ::ₘ Cgr), C_sw = zB ::ₘ (a ::ₘ Bgr),
    -- p1B_sw = {c, uC}, p1C_sw = 0, p2B_sw = 0, p2C_sw = {a, g}, LbM_sw = Cgr1, LcM_sw = Bgr1!
    have hBp_sw1 : c ::ₘ Cgr = (c ::ₘ uC ::ₘ 0) + 0 + Cgr1 := by rw [hCgr_eq1]; simp only [← Multiset.singleton_add]; abel
    have hCp_sw1 : a ::ₘ Bgr = 0 + (a ::ₘ g ::ₘ 0) + Bgr1 := by rw [hBgr_eq1]; simp only [← Multiset.singleton_add]; abel
    have hcard_sw1 : Cgr1.card + Bgr1.card + 6 = p + q := by
      have h1 := congrArg Multiset.card hCgr_eq1; have h2 := congrArg Multiset.card hBgr_eq1
      rw [Multiset.card_cons] at h1 h2; clear * - h1 h2 hcard_gr; omega
    have hBs_sw1 : zC + (c ::ₘ uC ::ₘ 0 : Multiset ℕ).sum + (0 : Multiset ℕ).sum + Cgr1.sum = d := by
      have := congrArg Multiset.sum (show C = zC ::ₘ ((c ::ₘ uC ::ₘ 0) + 0 + Cgr1) by rw [hC_eq_zC, hBp_sw1])
      rw [hC_sum, Multiset.sum_cons, Multiset.sum_add, Multiset.sum_add] at this; clear * - this; omega
    have hCs_sw1 : zB + (0 : Multiset ℕ).sum + (a ::ₘ g ::ₘ 0 : Multiset ℕ).sum + Bgr1.sum = d := by
      have := congrArg Multiset.sum (show B = zB ::ₘ (0 + (a ::ₘ g ::ₘ 0) + Bgr1) by rw [hB_eq_zB, hCp_sw1])
      rw [hB_sum, Multiset.sum_cons, Multiset.sum_add, Multiset.sum_add] at this; clear * - this; omega
    have hL_sw1 : ((0 : Multiset ℕ).sum + minSum (Bgr1.sort (· ≤ ·)) (p - 3 - min (p - 3) Cgr1.card) : ℤ) -
        ((c ::ₘ uC ::ₘ 0 : Multiset ℕ).sum + maxSum (Cgr1.sort (· ≤ ·)) (min (p - 3) Cgr1.card) : ℤ) ≤ (zC : ℤ) - 2 := by
      by_cases hge : p - 3 ≤ Cgr1.card
      · rw [Nat.min_eq_left hge, Nat.sub_self]; simp only [minSum, List.take_zero, List.sum_nil, Multiset.sum_zero]
        clear * - hzC3; omega
      · have hlt : Cgr1.card < p - 3 := by omega
        rw [Nat.min_eq_right (le_of_lt hlt)]
        have havg := gen_2pair_avg_L_hi hp4 hpq hBs_sw1 hCs_sw1 hcard_sw1 hlt
        simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at havg ⊢
        clear * - havg hzBC hzC_lt ha3 hg3 huC_g hzC3; omega
    by_cases hB1_le : Bgr1.card ≤ p - 3
    · -- Bgr1.card ≤ p - 3 -> U_sw1 holds ALWAYS!
      have hU_sw1 : -((zB : ℤ) - 2) ≤ ((0 : Multiset ℕ).sum + maxSum (Bgr1.sort (· ≤ ·)) (p - 3 - (p - 3 - min (p - 3) Bgr1.card)) : ℤ) -
          ((c ::ₘ uC ::ₘ 0 : Multiset ℕ).sum + minSum (Cgr1.sort (· ≤ ·)) (p - 3 - min (p - 3) Bgr1.card) : ℤ) := by
        by_cases hlt : Bgr1.card < p - 3
        · rw [Nat.min_eq_right (le_of_lt hlt), show p - 3 - (p - 3 - Bgr1.card) = Bgr1.card by omega]
          have havg := gen_2pair_avg_U_lo hp4 hpq hBs_sw1 hCs_sw1 hcard_sw1 hlt
          have h1 : Bgr1.sum ≥ g := by
            rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hBgr1_c) with ⟨x0, hx0⟩
            have hx0_g := hBgr1_g' x0 hx0
            have hge := Nat.le_of_dvd (by have := (hBgr_g x0 (Multiset.mem_of_mem_erase hx0)).2.1; omega) hx0_g.1
            exact le_trans hge (Multiset.single_le_sum (fun _ _ => Nat.zero_le _) x0 hx0)
          simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at havg ⊢
          -- Use direct sum conservation Cgr1.sum + c + uC + zC = Bgr1.sum + a + g + zB.
          -- Split Cgr1.sum = minSum(Cgr1, k_lo) + maxSum(Cgr1, q - 3).
          -- So Bgr1.sum - (c + uC + minSum(Cgr1, k_lo)) = zC - zB + maxSum(Cgr1, q - 3) - a - g!
          have hsp := minSum_add_maxSum_eq_sum (M := Cgr1) (a := p - 3 - Bgr1.card) (by clear * - hcard_sw1 hpq; omega)
          have hrem : Cgr1.card - (p - 3 - Bgr1.card) = q - 3 := by clear * - hcard_sw1 hlt; omega
          rw [hrem] at hsp
          have hmx_B : maxSum (Bgr1.sort (· ≤ ·)) Bgr1.card = Bgr1.sum := by
            have := minSum_add_maxSum_eq_sum (M := Bgr1) (a := 0) (Nat.zero_le _); simpa [minSum] using this
          have hmx_C : g ≤ maxSum (Cgr1.sort (· ≤ ·)) (q - 3) := by
            have hCgr1_c : 1 ≤ Cgr1.card := by clear * - hcard_sw1 hlt hp4 hpq; omega
            rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hCgr1_c) with ⟨y0, hy0⟩
            have hle : y0 ≤ maxSum (Cgr1.sort (· ≤ ·)) (q - 3) := le_trans (le_maxSum_one_of_mem hy0) (maxSum_mono _ (by clear * - hp4 hpq; omega))
            have hge := Nat.le_of_dvd (by have := (hCgr_g y0 (Multiset.mem_of_mem_erase hy0)).2.1; omega) (hCgr1_g' y0 hy0).1
            exact le_trans hge hle
          simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at hBs_sw1 hCs_sw1
          rw [hmx_B]; clear * - hBs_sw1 hCs_sw1 hsp hmx_C hzBC ha_lt hg3 hzB3; omega
        · have heq : Bgr1.card = p - 3 := by clear * - hB1_le hlt; omega
          rw [heq, min_self, Nat.sub_self, Nat.sub_zero, ← heq]
          have hmx_B : maxSum (Bgr1.sort (· ≤ ·)) Bgr1.card = Bgr1.sum := by
            have := minSum_add_maxSum_eq_sum (M := Bgr1) (a := 0) (Nat.zero_le _); simpa [minSum] using this
          rw [hmx_B]; simp only [minSum, List.take_zero, List.sum_nil, Multiset.sum_cons, Multiset.sum_zero, add_zero] at hBs_sw1 hCs_sw1 ⊢
          have hCgr1_gsum : g ≤ Cgr1.sum := by
            have hCgr1_c : 1 ≤ Cgr1.card := by
              have := congrArg Multiset.card hCgr_eq1; rw [Multiset.card_cons] at this; clear * - this hCgr2; omega
            rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hCgr1_c) with ⟨y0, hy0⟩
            have hge := Nat.le_of_dvd (by have := (hCgr_g y0 (Multiset.mem_of_mem_erase hy0)).2.1; omega) (hCgr1_g' y0 hy0).1
            exact le_trans hge (Multiset.single_le_sum (fun _ _ => Nat.zero_le _) y0 hy0)
          clear * - hBs_sw1 hCs_sw1 hCgr1_gsum hzBC ha_lt hg3 hzB3; omega
      have hnd1 : NoDivIn ((c ::ₘ uC ::ₘ 0) + 0 + Cgr1 + Bgr1) c uC :=
        aag_nodiv_self hng_c (hnc_Cgr uC huC_Cgr) (fun t ht => by
          rcases Multiset.mem_add.mp ht with h1 | h2
          · rcases Multiset.mem_add.mp h1 with h11 | h12
            · rw [add_zero] at h11; rcases Multiset.mem_cons.mp h11 with rfl | h11'
              · exact Or.inl rfl
              · rw [Multiset.mem_singleton.mp h11']; exact Or.inr huC_g.1
            · exact Or.inr (hCgr1_g' t h12).1
          · exact Or.inr (hBgr1_g' t h2).1)
      have hnd2 : NoDivIn (0 + (a ::ₘ g ::ₘ 0) + Cgr1 + Bgr1) a g :=
        aag_nodiv_self hng_a hna_g (fun t ht => by
          rcases Multiset.mem_add.mp ht with h1 | h2
          · rcases Multiset.mem_add.mp h1 with h11 | h12
            · rw [zero_add] at h11; rcases Multiset.mem_cons.mp h11 with rfl | h11'
              · exact Or.inl rfl
              · rw [Multiset.mem_singleton.mp h11']; exact Or.inr (dvd_refl g)
            · exact Or.inr (hCgr1_g' t h12).1
          · exact Or.inr (hBgr1_g' t h2).1)
      have hnd0 : ¬ ((g : ℤ) ∣ (((0 : Multiset ℕ).sum : ℤ) - ((c ::ₘ uC ::ₘ 0 : Multiset ℕ).sum : ℤ))) := by
        simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero, Nat.cast_zero, zero_sub, dvd_neg, Nat.cast_add]
        intro hd; exact hng_c (Int.ofNat_dvd.mp ((dvd_add_left (Int.ofNat_dvd.mpr huC_g.1)).mp hd))
      exact realizable2_swap_bc (aag_mod_g_2pair_run_div hg3 hzB3 (le_of_lt hzBC) hp4 hpq (Or.inl rfl) hg_zC hg_zB
        hC_eq_zC hB_eq_zB hBp_sw1 hCp_sw1 hC_sum hB_sum hpq_s (by clear * - hBC_pq; omega)
        hCp_3 hBp_3 hCgr1_g' hBgr1_g' (by simp) (by simp) le_rfl (by simpa using hnd1) le_rfl (by simpa using hnd2) hnd0 hL_sw1 hU_sw1)
    · -- Bgr1.card ≥ p - 2: switch to Candidate 2 (swapped): p1B_sw = {c}, p1C_sw = {uB}, p2B_sw = 0, p2C_sw = {a, g}, LbM_sw = Cgr, LcM_sw = Bgr2!
      have hB1_ge : p - 2 ≤ Bgr1.card := by omega
      rcases multiset_max_exists (Multiset.card_pos.mp hBgr1_c) with ⟨uB, huB_Bgr1, _⟩
      set Bgr2 := Bgr1.erase uB
      have hBgr1_eq : Bgr1 = uB ::ₘ Bgr2 := (Multiset.cons_erase huB_Bgr1).symm
      have hBgr2_ge : p - 3 ≤ Bgr2.card := by
        have := congrArg Multiset.card hBgr1_eq; rw [Multiset.card_cons] at this; clear * - this hB1_ge hp4; omega
      have huB_Bgr : uB ∈ Bgr := Multiset.mem_of_mem_erase huB_Bgr1
      have huB_g := hBgr_g uB huB_Bgr
      have hBgr2_g' : ∀ x ∈ Bgr2, g ∣ x ∧ x ≤ zB := fun x hx => hBgr1_g' x (Multiset.mem_of_mem_erase hx)
      have hBp_sw2 : c ::ₘ Cgr = (c ::ₘ 0) + 0 + Cgr := by simp only [add_zero, Multiset.cons_add, zero_add]
      have hCp_sw2 : a ::ₘ Bgr = (uB ::ₘ 0) + (a ::ₘ g ::ₘ 0) + Bgr2 := by
        rw [hBgr_eq1, hBgr1_eq]; simp only [← Multiset.singleton_add]; abel
      have hcard_sw2 : Cgr.card + Bgr2.card + 6 = p + q := by
        have h1 := congrArg Multiset.card hBgr_eq1; have h2 := congrArg Multiset.card hBgr1_eq
        rw [Multiset.card_cons] at h1 h2; clear * - h1 h2 hcard_gr; omega
      have hBs_sw2 : zC + (c ::ₘ 0 : Multiset ℕ).sum + (0 : Multiset ℕ).sum + Cgr.sum = d := by
        have := congrArg Multiset.sum (show C = zC ::ₘ ((c ::ₘ 0) + 0 + Cgr) by rw [hC_eq_zC, hBp_sw2])
        rw [hC_sum, Multiset.sum_cons, Multiset.sum_add, Multiset.sum_add] at this; clear * - this; omega
      have hCs_sw2 : zB + (uB ::ₘ 0 : Multiset ℕ).sum + (a ::ₘ g ::ₘ 0 : Multiset ℕ).sum + Bgr2.sum = d := by
        have := congrArg Multiset.sum (show B = zB ::ₘ ((uB ::ₘ 0) + (a ::ₘ g ::ₘ 0) + Bgr2) by rw [hB_eq_zB, hCp_sw2])
        rw [hB_sum, Multiset.sum_cons, Multiset.sum_add, Multiset.sum_add] at this; clear * - this; omega
      have hL_sw2 : ((uB ::ₘ 0 : Multiset ℕ).sum + minSum (Bgr2.sort (· ≤ ·)) (p - 3 - min (p - 3) Cgr.card) : ℤ) -
          ((c ::ₘ 0 : Multiset ℕ).sum + maxSum (Cgr.sort (· ≤ ·)) (min (p - 3) Cgr.card) : ℤ) ≤ (zC : ℤ) - 2 := by
        by_cases hge : p - 3 ≤ Cgr.card
        · rw [Nat.min_eq_left hge, Nat.sub_self]; simp only [minSum, List.take_zero, List.sum_nil, Multiset.sum_cons, Multiset.sum_zero, add_zero]
          clear * - huB_g hzBC hzC_lt hzC3; omega
        · have hlt : Cgr.card < p - 3 := by omega
          rw [Nat.min_eq_right (le_of_lt hlt)]
          have havg := gen_2pair_avg_L_hi hp4 hpq hBs_sw2 hCs_sw2 hcard_sw2 hlt
          simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at havg ⊢
          clear * - havg huB_g hzBC hzC_lt ha3 hg3 hzC3; omega
      by_cases hU_sw2 : -((zB : ℤ) - 2) ≤ ((uB ::ₘ 0 : Multiset ℕ).sum + maxSum (Bgr2.sort (· ≤ ·)) (p - 3 - (p - 3 - min (p - 3) Bgr2.card)) : ℤ) -
          ((c ::ₘ 0 : Multiset ℕ).sum + minSum (Cgr.sort (· ≤ ·)) (p - 3 - min (p - 3) Bgr2.card) : ℤ)
      · have hnd1 : NoDivIn ((c ::ₘ 0) + (uB ::ₘ 0) + Cgr + Bgr2) c uB :=
          aag_nodiv_self hng_c (hnc_Bgr uB huB_Bgr) (fun t ht => by
            rcases Multiset.mem_add.mp ht with h1 | h2
            · rcases Multiset.mem_add.mp h1 with h11 | h12
              · rcases Multiset.mem_add.mp h11 with h11a | h11b
                · rw [Multiset.mem_singleton.mp h11a]; exact Or.inl rfl
                · rw [Multiset.mem_singleton.mp h11b]; exact Or.inr huB_g.1
              · exact Or.inr (hCgr_g t h12).1
            · exact Or.inr (hBgr2_g' t h2).1)
        have hnd2 : NoDivIn (0 + (a ::ₘ g ::ₘ 0) + Cgr + Bgr2) a g :=
          aag_nodiv_self hng_a hna_g (fun t ht => by
            rcases Multiset.mem_add.mp ht with h1 | h2
            · rcases Multiset.mem_add.mp h1 with h11 | h12
              · rw [zero_add] at h11; rcases Multiset.mem_cons.mp h11 with rfl | h11'
                · exact Or.inl rfl
                · rw [Multiset.mem_singleton.mp h11']; exact Or.inr (dvd_refl g)
              · exact Or.inr (hCgr_g t h12).1
            · exact Or.inr (hBgr2_g' t h2).1)
        have hnd0 : ¬ ((g : ℤ) ∣ (((uB ::ₘ 0 : Multiset ℕ).sum : ℤ) - ((c ::ₘ 0 : Multiset ℕ).sum : ℤ))) := by
          simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero]
          intro hd; have h1 := dvd_sub (Int.ofNat_dvd.mpr huB_g.1) hd; rw [sub_sub_cancel] at h1; exact hng_c (Int.ofNat_dvd.mp h1)
        exact realizable2_swap_bc (aag_mod_g_2pair_run_div hg3 hzB3 (le_of_lt hzBC) hp4 hpq (Or.inl rfl) hg_zC hg_zB
          hC_eq_zC hB_eq_zB hBp_sw2 hCp_sw2 hC_sum hB_sum hpq_s (by clear * - hBC_pq; omega)
          hCp_3 hBp_3 hCgr_g' hBgr2_g' (by simp) (by simp) le_rfl hnd1 le_rfl (by simpa using hnd2) hnd0 hL_sw2 hU_sw2)
      · -- U_sw2(0) ≤ -(zB - 1) -> Bgr2.card ≥ p - 2 (cannot be p - 3 by sum comparison!) -> hclose_starB_or_bdy!
        rw [Nat.min_eq_left hBgr2_ge, Nat.sub_self, Nat.sub_zero] at hU_sw2
        simp only [minSum, List.take_zero, List.sum_nil, Multiset.sum_cons, Multiset.sum_zero, add_zero] at hU_sw2 hBs_sw2 hCs_sw2
        have hBgr2_ge_p2 : p - 2 ≤ Bgr2.card := by
          by_contra hlt; have heq : Bgr2.card = p - 3 := by clear * - hBgr2_ge hlt; omega
          have hmx : maxSum (Bgr2.sort (· ≤ ·)) (p - 3) = Bgr2.sum := by
            rw [← heq]; have := minSum_add_maxSum_eq_sum (M := Bgr2) (a := 0) (Nat.zero_le _); simpa [minSum] using this
          rw [hmx] at hU_sw2
          have hCgr_s : 2 * g ≤ Cgr.sum := by
            have h1 := Multiset.card_nsmul_le_sum (s := Cgr) (a := g) (fun y hy =>
              Nat.le_of_dvd (by have := (hCgr_g y hy).2.1; omega) (hCgr_g y hy).1)
            rw [smul_eq_mul] at h1; exact le_trans (Nat.mul_le_mul_right g hCgr2) h1
          clear * - hU_sw2 hBs_sw2 hCs_sw2 hCgr_s hzC_2g ha_lt hzBC; omega
        exact hclose_starB_or_bdy (a ::ₘ g ::ₘ 0) Bgr1 Bgr2 uB
          (by rw [hBgr_eq1]; simp only [← Multiset.singleton_add]; abel) hBgr1_eq
          (Multiset.mem_cons_self _ _) (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
          hBgr1_g' hBgr2_ge_p2 (by clear * - hU_sw2; omega)
  · -- Subcase B: g ∈ Cgr!
    set Cgr1 := Cgr.erase g
    have hCgr_eq1 : Cgr = g ::ₘ Cgr1 := (Multiset.cons_erase hg_Cgr).symm
    have hCgr1_g' : ∀ y ∈ Cgr1, g ∣ y ∧ y ≤ zC := fun y hy =>
      ⟨(hCgr_g y (Multiset.mem_of_mem_erase hy)).1, (hCgr_g y (Multiset.mem_of_mem_erase hy)).2.2⟩
    rcases multiset_max_exists (Multiset.card_pos.mp (by clear * - hBgr2; omega : 0 < Bgr.card)) with ⟨uB, huB_Bgr, _⟩
    set Bgr1 := Bgr.erase uB
    have hBgr_eq1 : Bgr = uB ::ₘ Bgr1 := (Multiset.cons_erase huB_Bgr).symm
    have huB_g := hBgr_g uB huB_Bgr
    have hBgr1_g' : ∀ x ∈ Bgr1, g ∣ x ∧ x ≤ zB := fun x hx =>
      ⟨(hBgr_g x (Multiset.mem_of_mem_erase hx)).1, (hBgr_g x (Multiset.mem_of_mem_erase hx)).2.2⟩
    -- Candidate (swapped): p1B_sw = {c}, p1C_sw = {uB}, p2B_sw = {g}, p2C_sw = {a}, LbM_sw = Cgr1, LcM_sw = Bgr1!
    have hBp_sw : c ::ₘ Cgr = (c ::ₘ 0) + (g ::ₘ 0) + Cgr1 := by rw [hCgr_eq1]; simp only [← Multiset.singleton_add]; abel
    have hCp_sw : a ::ₘ Bgr = (uB ::ₘ 0) + (a ::ₘ 0) + Bgr1 := by rw [hBgr_eq1]; simp only [← Multiset.singleton_add]; abel
    have hcard_sw : Cgr1.card + Bgr1.card + 6 = p + q := by
      have h1 := congrArg Multiset.card hCgr_eq1; have h2 := congrArg Multiset.card hBgr_eq1
      rw [Multiset.card_cons] at h1 h2; clear * - h1 h2 hcard_gr; omega
    have hBs_sw : zC + (c ::ₘ 0 : Multiset ℕ).sum + (g ::ₘ 0 : Multiset ℕ).sum + Cgr1.sum = d := by
      have := congrArg Multiset.sum (show C = zC ::ₘ ((c ::ₘ 0) + (g ::ₘ 0) + Cgr1) by rw [hC_eq_zC, hBp_sw])
      rw [hC_sum, Multiset.sum_cons, Multiset.sum_add, Multiset.sum_add] at this; clear * - this; omega
    have hCs_sw : zB + (uB ::ₘ 0 : Multiset ℕ).sum + (a ::ₘ 0 : Multiset ℕ).sum + Bgr1.sum = d := by
      have := congrArg Multiset.sum (show B = zB ::ₘ ((uB ::ₘ 0) + (a ::ₘ 0) + Bgr1) by rw [hB_eq_zB, hCp_sw])
      rw [hB_sum, Multiset.sum_cons, Multiset.sum_add, Multiset.sum_add] at this; clear * - this; omega
    have hL_sw : ((uB ::ₘ 0 : Multiset ℕ).sum + minSum (Bgr1.sort (· ≤ ·)) (p - 3 - min (p - 3) Cgr1.card) : ℤ) -
        ((c ::ₘ 0 : Multiset ℕ).sum + maxSum (Cgr1.sort (· ≤ ·)) (min (p - 3) Cgr1.card) : ℤ) ≤ (zC : ℤ) - 2 := by
      by_cases hge : p - 3 ≤ Cgr1.card
      · rw [Nat.min_eq_left hge, Nat.sub_self]; simp only [minSum, List.take_zero, List.sum_nil, Multiset.sum_cons, Multiset.sum_zero, add_zero]
        clear * - huB_g hzBC hzC_lt hzC3; omega
      · have hlt : Cgr1.card < p - 3 := by omega
        rw [Nat.min_eq_right (le_of_lt hlt)]
        have havg := gen_2pair_avg_L_hi hp4 hpq hBs_sw hCs_sw hcard_sw hlt
        simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at havg ⊢
        clear * - havg huB_g hzBC hzC_lt hzC_2g ha3 hg3 hzC3; omega
    by_cases hU_sw : -((zB : ℤ) - 2) ≤ ((uB ::ₘ 0 : Multiset ℕ).sum + maxSum (Bgr1.sort (· ≤ ·)) (p - 3 - (p - 3 - min (p - 3) Bgr1.card)) : ℤ) -
        ((c ::ₘ 0 : Multiset ℕ).sum + minSum (Cgr1.sort (· ≤ ·)) (p - 3 - min (p - 3) Bgr1.card) : ℤ)
    · have hnd1 : NoDivIn ((c ::ₘ 0) + (uB ::ₘ 0) + Cgr1 + Bgr1) c uB :=
        aag_nodiv_self hng_c (hnc_Bgr uB huB_Bgr) (fun t ht => by
          rcases Multiset.mem_add.mp ht with h1 | h2
          · rcases Multiset.mem_add.mp h1 with h11 | h12
            · rcases Multiset.mem_add.mp h11 with h11a | h11b
              · rw [Multiset.mem_singleton.mp h11a]; exact Or.inl rfl
              · rw [Multiset.mem_singleton.mp h11b]; exact Or.inr huB_g.1
            · exact Or.inr (hCgr1_g' t h12).1
          · exact Or.inr (hBgr1_g' t h2).1)
      have hnd2 : NoDivIn ((g ::ₘ 0) + (a ::ₘ 0) + Cgr1 + Bgr1) a g :=
        aag_nodiv_self hng_a hna_g (fun t ht => by
          rcases Multiset.mem_add.mp ht with h1 | h2
          · rcases Multiset.mem_add.mp h1 with h11 | h12
            · rcases Multiset.mem_add.mp h11 with h11a | h11b
              · rw [Multiset.mem_singleton.mp h11a]; exact Or.inr (dvd_refl g)
              · rw [Multiset.mem_singleton.mp h11b]; exact Or.inl rfl
            · exact Or.inr (hCgr1_g' t h12).1
          · exact Or.inr (hBgr1_g' t h2).1)
      have hnd0 : ¬ ((g : ℤ) ∣ (((uB ::ₘ 0 : Multiset ℕ).sum : ℤ) - ((c ::ₘ 0 : Multiset ℕ).sum : ℤ))) := by
        simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero]
        intro hd; have h1 := dvd_sub (Int.ofNat_dvd.mpr huB_g.1) hd; rw [sub_sub_cancel] at h1; exact hng_c (Int.ofNat_dvd.mp h1)
      exact realizable2_swap_bc (aag_mod_g_2pair_run_div hg3 hzB3 (le_of_lt hzBC) hp4 hpq (Or.inl rfl) hg_zC hg_zB
        hC_eq_zC hB_eq_zB hBp_sw hCp_sw hC_sum hB_sum hpq_s (by clear * - hBC_pq; omega)
        hCp_3 hBp_3 hCgr1_g' hBgr1_g' (by simp) (by simp) le_rfl hnd1 (by rw [Multiset.cons_swap]; exact le_rfl) hnd2 hnd0 hL_sw hU_sw)
    · -- U_sw failed! Prove p - 2 ≤ Bgr1.card (both < p - 3 and = p - 3 contradict!) -> hclose_starB_or_bdy!
      have hB1_ge : p - 3 ≤ Bgr1.card := by
        by_contra hlt; have hlt' : Bgr1.card < p - 3 := by omega
        rw [Nat.min_eq_right (le_of_lt hlt'), show p - 3 - (p - 3 - Bgr1.card) = Bgr1.card by omega] at hU_sw
        have hsp := minSum_add_maxSum_eq_sum (M := Cgr1) (a := p - 3 - Bgr1.card) (by clear * - hcard_sw hpq; omega)
        have hrem : Cgr1.card - (p - 3 - Bgr1.card) = q - 3 := by clear * - hcard_sw hlt'; omega
        rw [hrem] at hsp
        have hmxB : maxSum (Bgr1.sort (· ≤ ·)) Bgr1.card = Bgr1.sum := by
          have := minSum_add_maxSum_eq_sum (M := Bgr1) (a := 0) (Nat.zero_le _); simpa [minSum] using this
        have hmxC : g ≤ maxSum (Cgr1.sort (· ≤ ·)) (q - 3) := by
          have hC1_c : 1 ≤ Cgr1.card := by clear * - hcard_sw hlt' hp4 hpq; omega
          rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hC1_c) with ⟨y0, hy0⟩
          have hle : y0 ≤ maxSum (Cgr1.sort (· ≤ ·)) (q - 3) := le_trans (le_maxSum_one_of_mem hy0) (maxSum_mono _ (by clear * - hp4 hpq; omega))
          have hge := Nat.le_of_dvd (by have := (hCgr_g y0 (Multiset.mem_of_mem_erase hy0)).2.1; omega) (hCgr1_g' y0 hy0).1
          exact le_trans hge hle
        rw [hmxB] at hU_sw; simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at hU_sw hBs_sw hCs_sw
        exact hU_sw (by clear * - hBs_sw hCs_sw hsp hmxC hzBC ha_lt hg3 hzB3; omega)
      rw [Nat.min_eq_left hB1_ge, Nat.sub_self, Nat.sub_zero] at hU_sw
      simp only [minSum, List.take_zero, List.sum_nil, Multiset.sum_cons, Multiset.sum_zero, add_zero] at hU_sw hBs_sw hCs_sw
      have hB1_ge_p2 : p - 2 ≤ Bgr1.card := by
        by_contra hlt; have heq : Bgr1.card = p - 3 := by clear * - hB1_ge hlt; omega
        have hmx : maxSum (Bgr1.sort (· ≤ ·)) (p - 3) = Bgr1.sum := by
          rw [← heq]; have := minSum_add_maxSum_eq_sum (M := Bgr1) (a := 0) (Nat.zero_le _); simpa [minSum] using this
        rw [hmx] at hU_sw
        have hC1_s : g ≤ Cgr1.sum := by
          have hC1_c : 1 ≤ Cgr1.card := by
            have := congrArg Multiset.card hCgr_eq1; rw [Multiset.card_cons] at this; clear * - this hCgr2; omega
          rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hC1_c) with ⟨y0, hy0⟩
          have hge := Nat.le_of_dvd (by have := (hCgr_g y0 (Multiset.mem_of_mem_erase hy0)).2.1; omega) (hCgr1_g' y0 hy0).1
          exact le_trans hge (Multiset.single_le_sum (fun _ _ => Nat.zero_le _) y0 hy0)
        clear * - hU_sw hBs_sw hCs_sw hC1_s hzBC ha_lt hg3 hzB3; omega
      exact hclose_starB_or_bdy (a ::ₘ 0) Bgr Bgr1 uB (by simp) hBgr_eq1
        (Multiset.mem_cons_self _ _) (Or.inr hg_Cgr) hBgr_g' hB1_ge_p2 (by clear * - hU_sw; omega)

private lemma solve_aag_type1 {d p q s g a c : ℕ} {B C Bg Cg : Multiset ℕ}
    (hg3 : 3 ≤ g) (ha3 : 3 ≤ a) (_hc3 : 3 ≤ c)
    (hng_a : ¬ g ∣ a) (hng_c : ¬ g ∣ c) (hna_g : ¬ a ∣ g)
    (hBg3 : 3 ≤ Bg.card) (hCg3 : 3 ≤ Cg.card)
    (hg_in : g ∈ Bg + Cg)
    (hBg_g : ∀ x ∈ Bg, g ∣ x ∧ 3 ≤ x) (hCg_g : ∀ y ∈ Cg, g ∣ y ∧ 3 ≤ y)
    (ha_lt_Bg : ∃ x ∈ Bg, a < x) (hCg_lt_c : ∀ y ∈ Cg, y < c)
    (hp4 : 4 ≤ p) (hpq : p ≤ q) (hpq_s : p + q + s = d)
    (hB_eq : B = a ::ₘ Bg) (hC_eq : C = c ::ₘ Cg)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hBC_pq : B.card + C.card = p + q) :
    Realizable2 d p q s B C := by
  rcases multiset_max_exists (Multiset.card_pos.mp (by clear * - hBg3; omega : 0 < Bg.card)) with ⟨zB, hzB_Bg, hzB_max⟩
  rcases multiset_max_exists (Multiset.card_pos.mp (by clear * - hCg3; omega : 0 < Cg.card)) with ⟨zC, hzC_Cg, hzC_max⟩
  have hzB_g := hBg_g zB hzB_Bg; have hzC_g := hCg_g zC hzC_Cg
  have hzB_ge : g ≤ zB := Nat.le_of_dvd (by clear * - hzB_g; omega) hzB_g.1
  have hzC_ge : g ≤ zC := Nat.le_of_dvd (by clear * - hzC_g; omega) hzC_g.1
  have ha_lt_zB : a < zB := by rcases ha_lt_Bg with ⟨x, hx, hax⟩; exact lt_of_lt_of_le hax (hzB_max x hx)
  have hzC_lt_c : zC < c := hCg_lt_c zC hzC_Cg
  by_cases hconst : zB = g ∧ zC = g
  · rcases hconst with ⟨hzB_eq, hzC_eq⟩
    rw [hzB_eq] at hzB_max ha_lt_zB
    rw [hzC_eq] at hzC_max hzC_lt_c
    have hBg_all : ∀ x ∈ Bg, x = g := fun x hx =>
      le_antisymm (hzB_max x hx) (Nat.le_of_dvd (by have := (hBg_g x hx).2; omega) (hBg_g x hx).1)
    have hCg_all : ∀ y ∈ Cg, y = g := fun y hy =>
      le_antisymm (hzC_max y hy) (Nat.le_of_dvd (by have := (hCg_g y hy).2; omega) (hCg_g y hy).1)
    have hBg_rep := multiset_eq_replicate_of_all_eq hBg_all
    have hCg_rep := multiset_eq_replicate_of_all_eq hCg_all
    have hnc_lt_nb : Cg.card < Bg.card := by
      have hb := congrArg Multiset.sum (show B = a ::ₘ Multiset.replicate Bg.card g by rw [hB_eq, ← hBg_rep])
      have hc := congrArg Multiset.sum (show C = c ::ₘ Multiset.replicate Cg.card g by rw [hC_eq, ← hCg_rep])
      rw [hB_sum, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul] at hb
      rw [hC_sum, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul] at hc
      by_contra hle; have h1 : Bg.card * g ≤ Cg.card * g := Nat.mul_le_mul_right g (by omega)
      clear * - hb hc h1 ha_lt_zB hzC_lt_c; omega
    exact solve_aag_type1_const hg3 ha3 ha_lt_zB hzC_lt_c hCg3 hnc_lt_nb hng_a hng_c hna_g
      hp4 hpq hpq_s (by rw [hB_eq, ← hBg_rep]) (by rw [hC_eq, ← hCg_rep]) hB_sum hC_sum hBC_pq
  · set Bgr := Bg.erase zB; set Cgr := Cg.erase zC
    have hBg_eq : Bg = zB ::ₘ Bgr := (Multiset.cons_erase hzB_Bg).symm
    have hCg_eq : Cg = zC ::ₘ Cgr := (Multiset.cons_erase hzC_Cg).symm
    have hBgr2 : 2 ≤ Bgr.card := by
      have := congrArg Multiset.card hBg_eq; rw [Multiset.card_cons] at this; clear * - this hBg3; omega
    have hCgr2 : 2 ≤ Cgr.card := by
      have := congrArg Multiset.card hCg_eq; rw [Multiset.card_cons] at this; clear * - this hCg3; omega
    have hBgr_g : ∀ x ∈ Bgr, g ∣ x ∧ 3 ≤ x ∧ x ≤ zB := fun x hx =>
      ⟨(hBg_g x (Multiset.mem_of_mem_erase hx)).1, (hBg_g x (Multiset.mem_of_mem_erase hx)).2, hzB_max x (Multiset.mem_of_mem_erase hx)⟩
    have hCgr_g : ∀ y ∈ Cgr, g ∣ y ∧ 3 ≤ y ∧ y ≤ zC := fun y hy =>
      ⟨(hCg_g y (Multiset.mem_of_mem_erase hy)).1, (hCg_g y (Multiset.mem_of_mem_erase hy)).2, hzC_max y (Multiset.mem_of_mem_erase hy)⟩
    have hg_in_gr : g ∈ Bgr ∨ g ∈ Cgr := by
      rcases Multiset.mem_add.mp hg_in with hB | hC
      · by_cases heq : zB = g
        · left; rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by clear * - hBgr2; omega : 0 < Bgr.card)) with ⟨x0, hx0⟩
          have hx0_g := hBgr_g x0 hx0
          have hx0_eq : x0 = g := le_antisymm (heq ▸ hx0_g.2.2) (Nat.le_of_dvd (by clear * - hx0_g; omega) hx0_g.1)
          rwa [← hx0_eq]
        · left; exact (Multiset.mem_erase_of_ne (Ne.symm heq)).mpr hB
      · by_cases heq : zC = g
        · right; rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by clear * - hCgr2; omega : 0 < Cgr.card)) with ⟨y0, hy0⟩
          have hy0_g := hCgr_g y0 hy0
          have hy0_eq : y0 = g := le_antisymm (heq ▸ hy0_g.2.2) (Nat.le_of_dvd (by clear * - hy0_g; omega) hy0_g.1)
          rwa [← hy0_eq]
        · right; exact (Multiset.mem_erase_of_ne (Ne.symm heq)).mpr hC
    by_cases hzCB : zC ≤ zB
    · have hzB_2g : 2 * g ≤ zB := by
        have hne : zB ≠ g := fun h => hconst ⟨h, by clear * - hzCB hzC_ge h; omega⟩
        have h1 := Nat.le_of_dvd (by clear * - hzB_ge hne; omega) (Nat.dvd_sub hzB_g.1 (dvd_refl g))
        clear * - h1 hzB_ge hne; omega
      rcases hg_in_gr with hg_Bgr | hg_Cgr
      · exact solve_aag_type1_nonconst_gB hg3 ha3 ha_lt_zB hzC_lt_c hzCB hzB_2g hng_a hng_c hna_g
          hzB_g.1 hzC_g.1 hzC_ge hBgr2 hCgr2 hg_Bgr hBgr_g hCgr_g hp4 hpq hpq_s
          (by rw [hB_eq, hBg_eq]) (by rw [hC_eq, hCg_eq]) hB_sum hC_sum hBC_pq
      · exact solve_aag_type1_nonconst_gC hg3 ha3 ha_lt_zB hzC_lt_c hzCB hzB_2g hng_a hng_c hna_g
          hzB_g.1 hzC_g.1 hzC_ge hBgr2 hCgr2 hg_Cgr hBgr_g hCgr_g hp4 hpq hpq_s
          (by rw [hB_eq, hBg_eq]) (by rw [hC_eq, hCg_eq]) hB_sum hC_sum hBC_pq
    · exact solve_aag_type1_nonconst_gt hg3 ha3 ha_lt_zB (by omega) hzC_lt_c hng_a hng_c hna_g
        hzB_g.1 hzC_g.1 hzB_ge hBgr2 hCgr2 hg_in_gr hBgr_g hCgr_g hp4 hpq hpq_s
        (by rw [hB_eq, hBg_eq]) (by rw [hC_eq, hCg_eq]) hB_sum hC_sum hBC_pq

private lemma proof_H2 :
    root_H2 := by
  intro d p q s w v g x0 B C hv4 hvw hp4 hpq hpq_s hB_sum hC_sum hB_gcd hC_gcd
    hB4 hC4 hBC_pq hB3 hC3 hwB hwmax hvC hvmax hm1 hg_M hx0_er hng_x0 hall_g hgwv
  set Bp := B.erase w; set Cp := C.erase v
  have hB_eq : B = w ::ₘ Bp := (Multiset.cons_erase hwB).symm
  have hC_eq : C = v ::ₘ Cp := (Multiset.cons_erase hvC).symm
  have hBp3 : 3 ≤ Bp.card := by
    have := congrArg Multiset.card hB_eq; rw [Multiset.card_cons] at this; clear * - this hB4; omega
  have hCp3 : 3 ≤ Cp.card := by
    have := congrArg Multiset.card hC_eq; rw [Multiset.card_cons] at this; clear * - this hC4; omega
  have hB_bd : ∀ x ∈ Bp, 3 ≤ x ∧ x ≤ w := fun x hx => ⟨hB3 x (Multiset.mem_of_mem_erase hx), hwmax x (Multiset.mem_of_mem_erase hx)⟩
  have hC_bd : ∀ y ∈ Cp, 3 ≤ y ∧ y ≤ v := fun y hy => ⟨hC3 y (Multiset.mem_of_mem_erase hy), hvmax y (Multiset.mem_of_mem_erase hy)⟩
  have hg3 : 3 ≤ g := by rcases Multiset.mem_add.mp hg_M with h | h; exact (hB_bd g h).1; exact (hC_bd g h).1
  have hx0_M : x0 ∈ Bp + Cp := Multiset.mem_of_mem_erase hx0_er
  have hx0_3 : 3 ≤ x0 := by rcases Multiset.mem_add.mp hx0_M with h | h; exact (hB_bd x0 h).1; exact (hC_bd x0 h).1
  have hnx0_g : ¬ x0 ∣ g := fun hd => by
    have h1 : x0 ∣ (Bp + Cp).gcd := Multiset.dvd_gcd.mpr (fun u hu => by
      by_cases hu_eq : u = x0
      · rw [hu_eq]
      · exact dvd_trans hd (hall_g u ((Multiset.mem_erase_of_ne hu_eq).mpr hu)))
    rw [hm1] at h1; have := Nat.le_of_dvd Nat.one_pos h1; clear * - this hx0_3; omega
  have hg_ne_x0 : g ≠ x0 := fun h => hng_x0 (h ▸ dvd_refl g)
  have hg_er_x0 : g ∈ (Bp + Cp).erase x0 := (Multiset.mem_erase_of_ne hg_ne_x0).mpr hg_M
  change Realizable2 d p q s B C
  by_cases hgw : g ∣ w
  · have hng_v : ¬ g ∣ v := fun hgv => by
      rcases Multiset.mem_add.mp hx0_M with hx0_B | hx0_C
      · have h1 : g ∣ C.gcd := Multiset.dvd_gcd.mpr (fun y hy => by
          rw [hC_eq] at hy; rcases Multiset.mem_cons.mp hy with rfl | hy
          · exact hgv
          · exact hall_g y (by rw [Multiset.erase_add_left_pos Cp hx0_B]; exact Multiset.mem_add.mpr (Or.inr hy)))
        rw [hC_gcd] at h1; have := Nat.le_of_dvd Nat.one_pos h1; clear * - this hg3; omega
      · have h1 : g ∣ B.gcd := Multiset.dvd_gcd.mpr (fun x hx => by
          rw [hB_eq] at hx; rcases Multiset.mem_cons.mp hx with rfl | hx
          · exact hgw
          · exact hall_g x (by rw [Multiset.erase_add_right_pos Bp hx0_C]; exact Multiset.mem_add.mpr (Or.inl hx)))
        rw [hB_gcd] at h1; have := Nat.le_of_dvd Nat.one_pos h1; clear * - this hg3; omega
    have hx0_Bp : x0 ∈ Bp := by
      by_contra hnot
      have hx0_Cp : x0 ∈ Cp := (Multiset.mem_add.mp hx0_M).resolve_left hnot
      have h1 : g ∣ B.gcd := Multiset.dvd_gcd.mpr (fun x hx => by
        rw [hB_eq] at hx; rcases Multiset.mem_cons.mp hx with rfl | hx
        · exact hgw
        · exact hall_g x (by rw [Multiset.erase_add_right_pos Bp hx0_Cp]; exact Multiset.mem_add.mpr (Or.inl hx)))
      rw [hB_gcd] at h1; have := Nat.le_of_dvd Nat.one_pos h1; clear * - this hg3; omega
    set Bg := w ::ₘ Bp.erase x0
    have hB_t1 : B = x0 ::ₘ Bg := by dsimp [Bg]; rw [hB_eq, Multiset.cons_swap, Multiset.cons_erase hx0_Bp]
    have hBg3 : 3 ≤ Bg.card := by
      dsimp [Bg]; rw [Multiset.card_cons, Multiset.card_erase_of_mem hx0_Bp, Nat.pred_eq_sub_one]; clear * - hBp3; omega
    have hg_in_t1 : g ∈ Bg + Cp := by
      rw [Multiset.erase_add_left_pos Cp hx0_Bp] at hg_er_x0
      rcases Multiset.mem_add.mp hg_er_x0 with h | h
      · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h))
      · exact Multiset.mem_add.mpr (Or.inr h)
    have hBg_g : ∀ x ∈ Bg, g ∣ x ∧ 3 ≤ x := fun x hx => by
      dsimp [Bg] at hx; rcases Multiset.mem_cons.mp hx with rfl | hx
      · exact ⟨hgw, by clear * - hv4 hvw; omega⟩
      · exact ⟨hall_g x (by rw [Multiset.erase_add_left_pos Cp hx0_Bp]; exact Multiset.mem_add.mpr (Or.inl hx)),
          (hB_bd x (Multiset.mem_of_mem_erase hx)).1⟩
    have hCp_g : ∀ y ∈ Cp, g ∣ y ∧ 3 ≤ y := fun y hy =>
      ⟨hall_g y (by rw [Multiset.erase_add_left_pos Cp hx0_Bp]; exact Multiset.mem_add.mpr (Or.inr hy)), (hC_bd y hy).1⟩
    have hx0_lt_w : x0 < w := lt_of_le_of_ne (hB_bd x0 hx0_Bp).2 (fun h => hng_x0 (h ▸ hgw))
    have hCp_lt_v : ∀ y ∈ Cp, y < v := fun y hy =>
      lt_of_le_of_ne (hC_bd y hy).2 (fun h => hng_v (h ▸ (hCp_g y hy).1))
    exact solve_aag_type1 hg3 hx0_3 (by clear * - hv4; omega) hng_x0 hng_v hnx0_g hBg3 hCp3 hg_in_t1
      hBg_g hCp_g ⟨w, Multiset.mem_cons_self _ _, hx0_lt_w⟩ hCp_lt_v hp4 hpq hpq_s hB_t1 hC_eq hB_sum hC_sum hBC_pq
  · have hgv : g ∣ v := hgwv.resolve_left hgw
    have hx0_Cp : x0 ∈ Cp := by
      by_contra hnot
      have hx0_Bp : x0 ∈ Bp := (Multiset.mem_add.mp hx0_M).resolve_right hnot
      have h1 : g ∣ C.gcd := Multiset.dvd_gcd.mpr (fun y hy => by
        rw [hC_eq] at hy; rcases Multiset.mem_cons.mp hy with rfl | hy
        · exact hgv
        · exact hall_g y (by rw [Multiset.erase_add_left_pos Cp hx0_Bp]; exact Multiset.mem_add.mpr (Or.inr hy)))
      rw [hC_gcd] at h1; have := Nat.le_of_dvd Nat.one_pos h1; clear * - this hg3; omega
    set Cg := v ::ₘ Cp.erase x0
    have hC_t1 : C = x0 ::ₘ Cg := by dsimp [Cg]; rw [hC_eq, Multiset.cons_swap, Multiset.cons_erase hx0_Cp]
    have hCg3 : 3 ≤ Cg.card := by
      dsimp [Cg]; rw [Multiset.card_cons, Multiset.card_erase_of_mem hx0_Cp, Nat.pred_eq_sub_one]; clear * - hCp3; omega
    have hg_in_t1 : g ∈ Cg + Bp := by
      rw [Multiset.erase_add_right_pos Bp hx0_Cp] at hg_er_x0
      rcases Multiset.mem_add.mp hg_er_x0 with h | h
      · exact Multiset.mem_add.mpr (Or.inr h)
      · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h))
    have hCg_g : ∀ y ∈ Cg, g ∣ y ∧ 3 ≤ y := fun y hy => by
      dsimp [Cg] at hy; rcases Multiset.mem_cons.mp hy with rfl | hy
      · exact ⟨hgv, by clear * - hv4; omega⟩
      · exact ⟨hall_g y (by rw [Multiset.erase_add_right_pos Bp hx0_Cp]; exact Multiset.mem_add.mpr (Or.inr hy)),
          (hC_bd y (Multiset.mem_of_mem_erase hy)).1⟩
    have hBp_g : ∀ x ∈ Bp, g ∣ x ∧ 3 ≤ x := fun x hx =>
      ⟨hall_g x (by rw [Multiset.erase_add_right_pos Bp hx0_Cp]; exact Multiset.mem_add.mpr (Or.inl hx)), (hB_bd x hx).1⟩
    have hx0_lt_v : x0 < v := lt_of_le_of_ne (hC_bd x0 hx0_Cp).2 (fun h => hng_x0 (h ▸ hgv))
    have hBp_lt_w : ∀ x ∈ Bp, x < w := fun x hx =>
      lt_of_le_of_ne (hB_bd x hx).2 (fun h => hgw (h ▸ (hBp_g x hx).1))
    exact realizable2_swap_bc (solve_aag_type1 hg3 hx0_3 (by clear * - hv4 hvw; omega) hng_x0 hgw hnx0_g hCg3 hBp3
      hg_in_t1 hCg_g hBp_g ⟨v, Multiset.mem_cons_self _ _, hx0_lt_v⟩ hBp_lt_w hp4 hpq hpq_s
      hC_t1 hB_eq hC_sum hB_sum (by clear * - hBC_pq; omega))

private lemma minSum_mono (L : List ℕ) {j k : ℕ} (hjk : j ≤ k) : minSum L j ≤ minSum L k := by
  rw [minSum, minSum]
  have h : (L.take k).take j = L.take j := by rw [List.take_take, Nat.min_eq_left hjk]
  rw [← h]
  have := congrArg List.sum (List.take_append_drop j (L.take k))
  rw [List.sum_append] at this; omega

private lemma aag_jump_wzC {g w zC : ℕ} {p1B p1C LbM LcM : Multiset ℕ}
    (hg3 : 3 ≤ g) (hzC_w2 : zC + 2 ≤ w) (hg_zC : g ∣ zC)
    (hLb_g : ∀ x ∈ LbM, g ∣ x ∧ x ≤ w) (hLc_g : ∀ y ∈ LcM, g ∣ y ∧ y ≤ zC) :
    ∀ (b0 c0 : ℕ) (sL sU : ℤ),
      b0 ∈ LbM → c0 ∈ LcM → -1 ≤ sL → -1 ≤ sU → sL + sU ≤ ((b0 : ℤ) - (w : ℤ)) + ((c0 : ℤ) - (zC : ℤ)) →
      ((g : ℤ) ∣ (((w : ℤ) + sL) - ((p1C.sum : ℤ) - (p1B.sum : ℤ)))) →
      ((g : ℤ) ∣ (-((zC : ℤ) + sU) - ((p1C.sum : ℤ) - (p1B.sum : ℤ)))) →
      ((c0 : ℤ) ≠ (w : ℤ) + sL ∧ (b0 : ℤ) ≠ (zC : ℤ) + sL) ∨
      ((c0 : ℤ) ≠ (w : ℤ) + sU ∧ (b0 : ℤ) ≠ (zC : ℤ) + sU) := by
  intro b0 c0 sL sU hb0 hc0 hsL_lo hsU_lo hsum_s _ _
  have hb0_g := hLb_g b0 hb0; have hc0_g := hLc_g c0 hc0
  have hsL_hi : sL ≤ 1 := by clear * - hsum_s hsU_lo hb0_g hc0_g; omega
  left; refine ⟨by clear * - hc0_g hzC_w2 hsL_lo; omega, fun hb_eq => ?_⟩
  by_cases hs0 : sL = 0
  · rw [hs0] at hb_eq hsum_s; clear * - hb_eq hsum_s hsU_lo hzC_w2 hc0_g; omega
  · have h1 : (g : ℤ) ∣ sL := by
      have : sL = (b0 : ℤ) - (zC : ℤ) := by clear * - hb_eq; omega
      rw [this]; exact dvd_sub (Int.ofNat_dvd.mpr hb0_g.1) (Int.ofNat_dvd.mpr hg_zC)
    have h2 : g ∣ Int.natAbs sL := Int.natCast_dvd.mp h1
    have habs : Int.natAbs sL = 1 := by clear * - hsL_lo hsL_hi hs0; omega
    rw [habs] at h2; have := Nat.le_of_dvd Nat.one_pos h2; clear * - this hg3; omega

private lemma solve_aag_type2_x0B {d p q s g w v x0 : ℕ} {B C Bg Cg : Multiset ℕ}
    (hg3 : 3 ≤ g) (hv4 : 4 ≤ v) (hvw : v ≤ w) (hx0_3 : 3 ≤ x0) (hx0_w : x0 ≤ w)
    (_hng_w : ¬ g ∣ w) (hng_v : ¬ g ∣ v) (hng_x0 : ¬ g ∣ x0) (hnx0_g : ¬ x0 ∣ g)
    (hBg2 : 2 ≤ Bg.card) (hCg3 : 3 ≤ Cg.card) (hg_in : g ∈ Bg + Cg)
    (hBg_g : ∀ x ∈ Bg, g ∣ x ∧ 3 ≤ x ∧ x ≤ w) (hCg_g : ∀ y ∈ Cg, g ∣ y ∧ 3 ≤ y ∧ y ≤ v)
    (hp4 : 4 ≤ p) (hpq : p ≤ q) (hpq_s : p + q + s = d)
    (hB_eq : B = w ::ₘ x0 ::ₘ Bg) (hC_eq : C = v ::ₘ Cg)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hBC_pq : B.card + C.card = p + q) :
    Realizable2 d p q s B C := by
  have hw3 : 3 ≤ w := by clear * - hv4 hvw; omega
  have hv3 : 3 ≤ v := by clear * - hv4; omega
  rcases multiset_max_exists (Multiset.card_pos.mp (by clear * - hCg3; omega : 0 < Cg.card)) with ⟨zC, hzC_Cg, hzC_max⟩
  set Cgr := Cg.erase zC
  have hCg_eq : Cg = zC ::ₘ Cgr := (Multiset.cons_erase hzC_Cg).symm
  have hCgr2 : 2 ≤ Cgr.card := by
    have := congrArg Multiset.card hCg_eq; rw [Multiset.card_cons] at this; clear * - this hCg3; omega
  have hzC_g := hCg_g zC hzC_Cg
  have hzC_ge : g ≤ zC := Nat.le_of_dvd (by clear * - hzC_g; omega) hzC_g.1
  have hzC_lt_v : zC < v := lt_of_le_of_ne hzC_g.2.2 (fun h => hng_v (h ▸ hzC_g.1))
  have hB_sum_eq : w + x0 + Bg.sum = v + zC + Cgr.sum := by
    have hb := congrArg Multiset.sum hB_eq; rw [hB_sum, Multiset.sum_cons, Multiset.sum_cons] at hb
    have hc := congrArg Multiset.sum (show C = v ::ₘ zC ::ₘ Cgr by rw [hC_eq, hCg_eq])
    rw [hC_sum, Multiset.sum_cons, Multiset.sum_cons] at hc; clear * - hb hc; omega
  have hmod_wxv : (g : ℤ) ∣ (((w : ℤ) + (x0 : ℤ)) - (v : ℤ)) := by
    have hBg_d : g ∣ Bg.sum := Multiset.dvd_sum (fun x hx => (hBg_g x hx).1)
    have hCg_d : g ∣ (zC + Cgr.sum) := dvd_add hzC_g.1 (Multiset.dvd_sum (fun y hy => (hCg_g y (Multiset.mem_of_mem_erase hy)).1))
    have heq : ((w : ℤ) + (x0 : ℤ)) - (v : ℤ) = ((zC + Cgr.sum : ℕ) : ℤ) - (Bg.sum : ℤ) := by
      have h1 : ((w + x0 + Bg.sum : ℕ) : ℤ) = ((v + zC + Cgr.sum : ℕ) : ℤ) := congrArg Nat.cast hB_sum_eq
      push_cast at h1 ⊢; linarith
    rw [heq]; exact dvd_sub (Int.ofNat_dvd.mpr hCg_d) (Int.ofNat_dvd.mpr hBg_d)
  have hng_wx0 : ¬ g ∣ (w + x0) := fun hd => by
    have h1 := dvd_sub (Int.ofNat_dvd.mpr hd) hmod_wxv
    rw [show ((w + x0 : ℕ) : ℤ) - (((w : ℤ) + (x0 : ℤ)) - (v : ℤ)) = (v : ℤ) by push_cast; ring] at h1
    exact hng_v (Int.ofNat_dvd.mp h1)
  have hzC_w2 : zC + 2 ≤ w := by
    by_contra hlt
    have hv_eq_w : v = w := by clear * - hlt hzC_lt_v hvw; omega
    have h1 : x0 + Bg.sum = zC + Cgr.sum := by clear * - hB_sum_eq hv_eq_w; omega
    have hBg_d : g ∣ Bg.sum := Multiset.dvd_sum (fun x hx => (hBg_g x hx).1)
    have hCg_d : g ∣ (zC + Cgr.sum) := dvd_add hzC_g.1 (Multiset.dvd_sum (fun y hy => (hCg_g y (Multiset.mem_of_mem_erase hy)).1))
    exact hng_x0 ((Nat.dvd_add_left hBg_d).mp (h1 ▸ hCg_d))
  have hC_eq_zC : C = zC ::ₘ (v ::ₘ Cgr) := by rw [hC_eq, hCg_eq, Multiset.cons_swap]
  have hBp_3 : ∀ x ∈ x0 ::ₘ Bg, 3 ≤ x := fun x hx => by
    rcases Multiset.mem_cons.mp hx with rfl | hx; exact hx0_3; exact (hBg_g x hx).2.1
  have hCp_3 : ∀ y ∈ v ::ₘ Cgr, 3 ≤ y := fun y hy => by
    rcases Multiset.mem_cons.mp hy with rfl | hy; exact hv3; exact (hCg_g y (Multiset.mem_of_mem_erase hy)).2.1
  have hCg_3 : ∀ y ∈ Cg, 3 ≤ y := fun y hy => (hCg_g y hy).2.1
  have hBg_g' : ∀ x ∈ Bg, g ∣ x ∧ x ≤ w := fun x hx => ⟨(hBg_g x hx).1, (hBg_g x hx).2.2⟩
  have hCgr_g' : ∀ y ∈ Cgr, g ∣ y ∧ y ≤ zC := fun y hy =>
    ⟨(hCg_g y (Multiset.mem_of_mem_erase hy)).1, hzC_max y (Multiset.mem_of_mem_erase hy)⟩
  have hcard_gr : Bg.card + Cgr.card + 4 = p + q := by
    have hb := congrArg Multiset.card hB_eq; rw [Multiset.card_cons, Multiset.card_cons] at hb
    have hc := congrArg Multiset.card hC_eq_zC; rw [Multiset.card_cons, Multiset.card_cons] at hc
    clear * - hb hc hBC_pq; omega
  have hnv_g : ¬ v ∣ g := fun hd => by have := Nat.le_of_dvd (by clear * - hg3; omega) hd; clear * - this hzC_ge hzC_lt_v; omega
  have hnv_Cgr : ∀ y ∈ Cgr, ¬ v ∣ y := fun y hy hd => by
    have h1 := hCg_g y (Multiset.mem_of_mem_erase hy); have := Nat.le_of_dvd (by clear * - h1; omega) hd
    have h2 := hzC_max y (Multiset.mem_of_mem_erase hy); clear * - this h2 hzC_lt_v; omega
  have hnd_wv_x0 : ¬ ((g : ℤ) ∣ (-(x0 : ℤ) - ((w : ℤ) - (zC : ℤ)))) := fun hd => by
    apply hng_wx0
    have h1 := dvd_sub (Int.ofNat_dvd.mpr hzC_g.1) hd
    rw [show (zC : ℤ) - (-(x0 : ℤ) - ((w : ℤ) - (zC : ℤ))) = ((w + x0 : ℕ) : ℤ) by push_cast; ring] at h1
    exact Int.ofNat_dvd.mp h1
  -- Helper: STAR_C_wv at (w, v) with C_res = 0 (when Cg.card = p - 1 or ∃ u ∈ Bg, ¬ x0 ∣ u) or C_res = {g}!
  have hstar_C_free : p - 1 ≤ Cg.card → minSum (Cg.sort (· ≤ ·)) (p - 1) ≤ w - 2 →
      (Cg.card = p - 1 ∨ ∃ u ∈ Bg, ¬ x0 ∣ u) → Realizable2 d p q s B C := fun hcl hml hok => by
    have hms_g : g ∣ minSum (Cg.sort (· ≤ ·)) (p - 1) := by
      unfold minSum; exact List.dvd_sum (fun y hy => (hCg_g y ((Multiset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hy))).1)
    have hms_ne : (minSum (Cg.sort (· ≤ ·)) (p - 1) : ℤ) ≠ (w : ℤ) - (v : ℤ) := fun heq => by
      apply hng_x0
      have h1 : (g : ℤ) ∣ ((w : ℤ) - (v : ℤ)) := heq ▸ Int.ofNat_dvd.mpr hms_g
      have h2 := dvd_sub hmod_wxv h1
      rw [show ((w : ℤ) + (x0 : ℤ)) - (v : ℤ) - ((w : ℤ) - (v : ℤ)) = (x0 : ℤ) by ring] at h2
      exact Int.ofNat_dvd.mp h2
    refine aag_star_c_self hw3 hv3 hp4 hpq (Or.inl rfl) hB_eq hC_eq (zero_add _).symm
      hB_sum hC_sum hpq_s hBC_pq hBp_3 hCg_3 hcl hml hms_ne ?_
    rcases hok with hceq | ⟨u, hu_Bg, hnx0_u⟩
    · left; exact ⟨rfl, hceq⟩
    · right; refine ⟨x0, u, Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)),
        Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem hu_Bg)),
        aag_nodiv_self hng_x0 hnx0_u (fun t ht => by
          rcases Multiset.mem_add.mp ht with h | h
          · rcases Multiset.mem_cons.mp h with rfl | h; exact Or.inl rfl; exact Or.inr (hBg_g t h).1
          · exact Or.inr (hCg_g t h).1)⟩
  -- Helper: when p - 3 ≤ Lc.card and U_p(0) ≤ -(zC - 1) for p1 = ([x0], [c_p1]), p2 = (p2B, v ::ₘ p2C_rem), LbM, Lc:
  -- closes via STAR_C_wv OR BDY_C4 on swapped (C, B) at (zC, w)!
  have hclose_klo0 : ∀ (c_p1 : ℕ) (p2B p2C_rem LbM Lc : Multiset ℕ),
      Bg = p2B + LbM → Cgr = c_p1 ::ₘ (p2C_rem + Lc) →
      (c_p1 = g ∨ g ∈ Bg) → p2B.card + p2C_rem.card = 1 →
      (∀ x ∈ p2B, ¬ v ∣ x) → (∀ y ∈ p2C_rem, ¬ v ∣ y) →
      p - 3 ≤ Lc.card →
      (c_p1 + maxSum (Lc.sort (· ≤ ·)) (p - 3) : ℤ) - (x0 : ℤ) ≤ -((zC : ℤ) - 1) →
      Realizable2 d p q s B C := by
    intro c_p1 p2B p2C_rem LbM Lc hBg_sp hCgr_sp hg_loc hp2c hnv_p2B hnv_p2C hLc_ge hU0
    have hc_p1_g : g ∣ c_p1 ∧ c_p1 ≤ zC := hCgr_g' c_p1 (by rw [hCgr_sp]; exact Multiset.mem_cons_self _ _)
    have hLc_g : ∀ y ∈ Lc, g ∣ y ∧ y ≤ zC := fun y hy =>
      hCgr_g' y (by rw [hCgr_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hy)))
    set M_c := c_p1 + maxSum (Lc.sort (· ≤ ·)) (p - 3)
    have hg_Mc : g ∣ M_c := dvd_add hc_p1_g.1 (by
      unfold maxSum; exact List.dvd_sum (fun y hy => (hLc_g y ((Multiset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_drop hy))).1))
    have hM_bd : zC + M_c ≤ x0 + 1 := by dsimp [M_c]; clear * - hU0; omega
    have hCg_c : p - 1 ≤ Cg.card := by
      rw [hCg_eq, hCgr_sp, Multiset.card_cons, Multiset.card_cons, Multiset.card_add]
      clear * - hLc_ge hp4; omega
    rcases list_split_maxSum (L := Lc.sort (· ≤ ·)) (k := p - 3) (by rw [Multiset.length_sort]; exact hLc_ge) with
      ⟨C_top, C_bot, hC_sp, hCt_c, hCt_s⟩
    have hLc_sp : Lc = C_top + C_bot := by rw [← Multiset.sort_eq Lc (· ≤ ·), hC_sp]
    have hsub_le : zC ::ₘ c_p1 ::ₘ C_top ≤ Cg := by
      rw [hCg_eq, hCgr_sp, hLc_sp]; refine Multiset.cons_le_cons zC (Multiset.cons_le_cons c_p1 ?_)
      rw [show p2C_rem + (C_top + C_bot) = C_top + (p2C_rem + C_bot) by abel]; exact Multiset.le_add_right _ _
    have hsub_c : (zC ::ₘ c_p1 ::ₘ C_top).card = p - 1 := by
      rw [Multiset.card_cons, Multiset.card_cons, hCt_c]; clear * - hp4; omega
    have hms_Cg_le : minSum (Cg.sort (· ≤ ·)) (p - 1) ≤ zC + M_c := by
      have h1 := minSum_le_submultiset_sum0 hsub_le hsub_c
      rw [Multiset.sum_cons, Multiset.sum_cons, hCt_s] at h1; dsimp [M_c]; exact h1
    by_cases hle_w2 : zC + M_c ≤ w - 2
    · -- Try STAR_C_wv!
      by_cases hok : Cg.card = p - 1 ∨ ∃ u ∈ Bg, ¬ x0 ∣ u
      · exact hstar_C_free hCg_c (le_trans hms_Cg_le hle_w2) hok
      · push Not at hok
        have hCg_ge_p : p ≤ Cg.card := by clear * - hCg_c hok; omega
        rcases hg_loc with hcp1_g | hg_Bg
        · -- c_p1 = g, ∀ u ∈ Bg, x0 ∣ u -> 2 * x0 ≤ w! Erase g from Cg (leaving (x0, g) in T2)!
          have h2x0 : 2 * x0 ≤ w := by
            rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by clear * - hBg2; omega : 0 < Bg.card)) with ⟨u0, hu0⟩
            have hu0_g := hBg_g u0 hu0
            rcases hok.2 u0 hu0 with ⟨k, hk⟩
            have hk2 : 2 ≤ k := by
              by_contra hlt; have : k = 0 ∨ k = 1 := by omega
              rcases this with rfl | rfl
              · rw [mul_zero] at hk; clear * - hk hu0_g; omega
              · rw [mul_one] at hk; rw [hk] at hu0_g; exact hng_x0 hu0_g.1
            have h1 : 2 * x0 ≤ u0 :=
              calc 2 * x0 = x0 * 2 := mul_comm _ _
                _ ≤ x0 * k := Nat.mul_le_mul_left x0 hk2
                _ = u0 := hk.symm
            clear * - h1 hu0_g; omega
          set Cg1 := zC ::ₘ (p2C_rem + Lc)
          have hCg_sp1 : Cg = (g ::ₘ 0) + Cg1 := by
            rw [hCg_eq, hCgr_sp, hcp1_g]; dsimp [Cg1]; simp only [← Multiset.singleton_add]; abel
          have hCg1_c : p - 1 ≤ Cg1.card := by
            have := congrArg Multiset.card hCg_sp1; rw [Multiset.card_add, Multiset.card_cons, Multiset.card_zero] at this
            clear * - this hCg_ge_p; omega
          have hrem_ne : p2C_rem + C_bot ≠ 0 := by
            intro h0; have := congrArg Multiset.card (show Cg1 = zC ::ₘ (C_top + (p2C_rem + C_bot)) by dsimp [Cg1]; rw [hLc_sp]; simp only [← Multiset.singleton_add]; abel)
            conv_rhs at this => rw [h0, add_zero, Multiset.card_cons, hCt_c]
            clear * - this hCg1_c hp4; omega
          rcases Multiset.exists_mem_of_ne_zero hrem_ne with ⟨y0, hy0⟩
          have hy0_le : y0 ≤ zC := (hCgr_g' y0 (by rw [hCgr_sp, hLc_sp]; exact Multiset.mem_cons_of_mem (by
            rcases Multiset.mem_add.mp hy0 with h | h; exact Multiset.mem_add.mpr (Or.inl h); exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inr h)))))).2
          have hsub1_le : zC ::ₘ y0 ::ₘ C_top ≤ Cg1 := by
            dsimp [Cg1]; rw [hLc_sp]; refine Multiset.cons_le_cons zC ?_
            rw [show p2C_rem + (C_top + C_bot) = C_top + (p2C_rem + C_bot) by abel, ← Multiset.cons_erase hy0, Multiset.add_cons]
            exact Multiset.cons_le_cons y0 (Multiset.le_add_right _ _)
          have hsub1_c : (zC ::ₘ y0 ::ₘ C_top).card = p - 1 := by
            rw [Multiset.card_cons, Multiset.card_cons, hCt_c]; clear * - hp4; omega
          have hms1_le : minSum (Cg1.sort (· ≤ ·)) (p - 1) ≤ w - 2 := by
            have h1 := minSum_le_submultiset_sum0 hsub1_le hsub1_c
            rw [Multiset.sum_cons, Multiset.sum_cons, hCt_s] at h1
            dsimp [M_c] at hM_bd; rw [hcp1_g] at hM_bd; clear * - h1 hM_bd hy0_le h2x0 hg3; omega
          have hms1_g : g ∣ minSum (Cg1.sort (· ≤ ·)) (p - 1) := by
            unfold minSum; exact List.dvd_sum (fun y hy => (hCg_g y (by rw [hCg_sp1]; exact Multiset.mem_add.mpr (Or.inr ((Multiset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hy))))).1)
          have hms1_ne : (minSum (Cg1.sort (· ≤ ·)) (p - 1) : ℤ) ≠ (w : ℤ) - (v : ℤ) := fun heq => by
            apply hng_x0
            have h1 : (g : ℤ) ∣ ((w : ℤ) - (v : ℤ)) := heq ▸ Int.ofNat_dvd.mpr hms1_g
            have h2 := dvd_sub hmod_wxv h1
            rw [show ((w : ℤ) + (x0 : ℤ)) - (v : ℤ) - ((w : ℤ) - (v : ℤ)) = (x0 : ℤ) by ring] at h2
            exact Int.ofNat_dvd.mp h2
          exact aag_star_c_self hw3 hv3 hp4 hpq (Or.inl rfl) hB_eq hC_eq hCg_sp1
            hB_sum hC_sum hpq_s hBC_pq hBp_3 hCg_3 hCg1_c hms1_le hms1_ne (Or.inr ⟨x0, g,
              Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)),
              Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)),
              aag_nodiv_self hng_x0 hnx0_g (fun t ht => by
                rcases Multiset.mem_add.mp ht with h | h
                · rcases Multiset.mem_cons.mp h with rfl | h; exact Or.inl rfl; exact Or.inr (hBg_g t h).1
                · exact Or.inr (hCg_g t h).1)⟩)
        · exact absurd (hok.2 g hg_Bg) hnx0_g
    · -- zC + M_c ≥ w - 1 -> x0 - M_c = zC + sU with sU ∈ {-1, +1} -> BDY_C4 on swapped (C, B) at (zC, w)!
      set sU : ℤ := (x0 : ℤ) - (M_c : ℤ) - (zC : ℤ)
      have hsU_lo : -1 ≤ sU := by dsimp [sU]; clear * - hM_bd; omega
      have hsU_hi : sU ≤ 1 := by dsimp [sU]; clear * - hle_w2 hx0_w; omega
      have hsU_ne0 : sU ≠ 0 := fun h0 => by
        apply hng_x0
        have hx0_eq : x0 = M_c + zC := by dsimp [sU] at h0; clear * - h0; omega
        rw [hx0_eq]; exact dvd_add hg_Mc hzC_g.1
      have hC2_rem_ne : p2C_rem + C_bot ≠ 0 := by
        intro h0
        have hCs_eq : C.sum = v + zC + M_c := by
          have := congrArg Multiset.sum (show C = v ::ₘ zC ::ₘ (c_p1 ::ₘ (C_top + (p2C_rem + C_bot))) by
            rw [hC_eq, hCg_eq, hCgr_sp, hLc_sp]; simp only [← Multiset.singleton_add]; abel)
          rw [h0, add_zero, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_cons, hCt_s] at this
          dsimp [M_c]; clear * - this; omega
        have hBs_ge : w + x0 + 6 ≤ B.sum := by
          have := congrArg Multiset.sum hB_eq; rw [Multiset.sum_cons, Multiset.sum_cons] at this
          have h1 := multiset_sum_ge_mul_card_comm (fun x hx => (hBg_g x hx).2.1)
          clear * - this h1 hBg2; omega
        rw [hB_sum] at hBs_ge; rw [hC_sum] at hCs_eq
        clear * - hBs_ge hCs_eq hM_bd hvw; omega
      rcases Multiset.exists_mem_of_ne_zero hC2_rem_ne with ⟨y2, hy2_rem⟩
      have hy2_g : g ∣ y2 ∧ y2 ≤ zC := hCgr_g' y2 (by
        rw [hCgr_sp, hLc_sp]; exact Multiset.mem_cons_of_mem (by
          rcases Multiset.mem_add.mp hy2_rem with h | h
          · exact Multiset.mem_add.mpr (Or.inl h)
          · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inr h)))))
      apply realizable2_swap_bc
      set B1 := c_p1 ::ₘ C_top; set B2 := v ::ₘ (p2C_rem + C_bot)
      set C1 : Multiset ℕ := x0 ::ₘ 0; set C2 := Bg
      have hCp_sw : v ::ₘ Cgr = B1 + B2 := by
        rw [hCgr_sp, hLc_sp]; dsimp [B1, B2]; simp only [← Multiset.singleton_add]; abel
      have hBp_sw : x0 ::ₘ Bg = C1 + C2 := rfl
      have hdiff : (C1.sum : ℤ) - (B1.sum : ℤ) = (zC : ℤ) + sU := by
        dsimp [B1, C1, sU, M_c]; simp only [Multiset.sum_cons, Multiset.sum_singleton, hCt_s]; omega
      have hcards : (B1.card + C1.card + 1 = p ∧ B2.card + C2.card + 1 = q) ∨
          (B1.card + C1.card + 1 = q ∧ B2.card + C2.card + 1 = p) := by
        left
        have h1 : B1.card + C1.card + 1 = p := by
          dsimp [B1, C1]; simp only [Multiset.card_cons, Multiset.card_singleton, hCt_c]; clear * - hp4; omega
        have htot : B1.card + C1.card + 1 + (B2.card + C2.card + 1) = p + q := by
          have hb := congrArg Multiset.card (show C = zC ::ₘ (B1 + B2) by rw [hC_eq_zC, hCp_sw])
          have hc := congrArg Multiset.card (show B = w ::ₘ (C1 + C2) by rw [hB_eq, hBp_sw])
          simp only [Multiset.card_cons, Multiset.card_add] at hb hc ⊢; clear * - hb hc hBC_pq; omega
        exact ⟨h1, by clear * - h1 htot; omega⟩
      have hB2'_eq : B2.erase y2 = v ::ₘ (p2C_rem + C_bot).erase y2 := by
        dsimp [B2]; rw [show v ::ₘ (p2C_rem + C_bot) = (v ::ₘ 0) + (p2C_rem + C_bot) by simp, Multiset.erase_add_right_pos _ hy2_rem]; simp
      refine solve_c4_4way_self hzC_g.2.1 hw3 hsU_lo hsU_hi hC_eq_zC hB_eq hCp_sw hBp_sw
        hC_sum hB_sum hpq_s hcards hCp_3 hBp_3 hdiff ?_ ?_
      · right; refine ⟨x0, Multiset.mem_cons_self _ _, ?_, Multiset.cons_ne_zero,
          Or.inl (Or.inl (by dsimp [C1]; exact Multiset.erase_cons_head x0 0))⟩
        have hB1s : 3 ≤ B1.sum := by
          have hcp1_Cgr : c_p1 ∈ Cgr := by rw [hCgr_sp]; exact Multiset.mem_cons_self _ _
          dsimp [B1]; rw [Multiset.sum_cons]; have := (hCg_g c_p1 (Multiset.mem_of_mem_erase (show c_p1 ∈ Cg.erase zC from hcp1_Cgr))).2.1; omega
        dsimp [C1] at hdiff; simp only [Multiset.sum_singleton] at hdiff
        clear * - hdiff hB1s; omega
      · left; refine ⟨y2, Multiset.mem_cons_of_mem hy2_rem, by clear * - hy2_g hzC_w2 hsU_lo; omega,
          by rw [hB2'_eq]; exact Multiset.cons_ne_zero, ?_⟩
        by_cases hrem1 : (p2C_rem + C_bot).erase y2 = 0
        · exact Or.inl (Or.inr (by rw [hB2'_eq, hrem1]; simp))
        · rcases Multiset.exists_mem_of_ne_zero hrem1 with ⟨y3, hy3⟩
          have hy3_Cgr : y3 ∈ Cgr := by
            rw [hCgr_sp, hLc_sp]; exact Multiset.mem_cons_of_mem (by
              rcases Multiset.mem_add.mp (Multiset.mem_of_mem_erase hy3) with h | h
              · exact Multiset.mem_add.mpr (Or.inl h)
              · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inr h))))
          exact Or.inr (Or.inr ⟨v, y3, Multiset.mem_add.mpr (Or.inl (by rw [hB2'_eq]; exact Multiset.mem_cons_self _ _)),
            Multiset.mem_add.mpr (Or.inl (by rw [hB2'_eq]; exact Multiset.mem_cons_of_mem hy3)),
            aag_nodiv_self hng_v (hnv_Cgr y3 hy3_Cgr) (fun t ht => by
              rcases Multiset.mem_add.mp ht with h | h
              · rw [hB2'_eq] at h; rcases Multiset.mem_cons.mp h with rfl | h
                · exact Or.inl rfl
                · exact Or.inr (hCgr_g' t (by
                    rw [hCgr_sp, hLc_sp]; exact Multiset.mem_cons_of_mem (by
                      rcases Multiset.mem_add.mp (Multiset.mem_of_mem_erase h) with h' | h'
                      · exact Multiset.mem_add.mpr (Or.inl h')
                      · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inr h')))))).1
              · exact Or.inr (hBg_g t h).1)⟩)
  -- Split on g ∈ Cgr vs g ∈ Bg!
  have hg_split : g ∈ Cgr ∨ g ∈ Bg := by
    rcases Multiset.mem_add.mp hg_in with hB | hC
    · exact Or.inr hB
    · left; by_cases heq : zC = g
      · rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by clear * - hCgr2; omega : 0 < Cgr.card)) with ⟨y0, hy0⟩
        have hy0_g := hCgr_g' y0 hy0
        have hy0_eq : y0 = g := le_antisymm (heq ▸ hy0_g.2) (Nat.le_of_dvd (by have := (hCg_g y0 (Multiset.mem_of_mem_erase (show y0 ∈ Cg.erase zC from hy0))).2.1; omega) hy0_g.1)
        rwa [← hy0_eq]
      · exact (Multiset.mem_erase_of_ne (Ne.symm heq)).mpr hC
  rcases hg_split with hg_Cgr | hg_Bg
  · -- Subcase A: g ∈ Cgr!
    set Cgr1 := Cgr.erase g
    have hCgr_eq1 : Cgr = g ::ₘ Cgr1 := (Multiset.cons_erase hg_Cgr).symm
    have hCgr1_c : 1 ≤ Cgr1.card := by
      have := congrArg Multiset.card hCgr_eq1; rw [Multiset.card_cons] at this; clear * - this hCgr2; omega
    rcases multiset_min_exists (Multiset.card_pos.mp hCgr1_c) with ⟨uC, huC_Cgr1, _⟩
    set Cgr2 := Cgr1.erase uC
    have hCgr1_eq : Cgr1 = uC ::ₘ Cgr2 := (Multiset.cons_erase huC_Cgr1).symm
    have huC_Cgr : uC ∈ Cgr := Multiset.mem_of_mem_erase huC_Cgr1
    have huC_g : g ∣ uC ∧ uC ≤ zC := hCgr_g' uC huC_Cgr
    have hCgr1_g' : ∀ y ∈ Cgr1, g ∣ y ∧ y ≤ zC := fun y hy => hCgr_g' y (Multiset.mem_of_mem_erase hy)
    have hCgr2_g' : ∀ y ∈ Cgr2, g ∣ y ∧ y ≤ zC := fun y hy => hCgr1_g' y (Multiset.mem_of_mem_erase hy)
    -- Candidate 1: p1 = ([x0], [g]), p2 = ([], [v, uC]), LbM = Bg, LcM = Cgr2!
    have hBp_c1 : x0 ::ₘ Bg = (x0 ::ₘ 0) + 0 + Bg := by simp only [add_zero, Multiset.cons_add, zero_add]
    have hCp_c1 : v ::ₘ Cgr = (g ::ₘ 0) + (v ::ₘ uC ::ₘ 0) + Cgr2 := by
      rw [hCgr_eq1, hCgr1_eq]; simp only [← Multiset.singleton_add]; abel
    have hcard_c1 : Bg.card + Cgr2.card + 6 = p + q := by
      have h1 := congrArg Multiset.card hCgr_eq1; have h2 := congrArg Multiset.card hCgr1_eq
      rw [Multiset.card_cons] at h1 h2; clear * - h1 h2 hcard_gr; omega
    have hBs_c1 : w + (x0 ::ₘ 0 : Multiset ℕ).sum + (0 : Multiset ℕ).sum + Bg.sum = d := by
      have := congrArg Multiset.sum (show B = w ::ₘ ((x0 ::ₘ 0) + 0 + Bg) by rw [hB_eq, hBp_c1])
      rw [hB_sum, Multiset.sum_cons, Multiset.sum_add, Multiset.sum_add] at this; clear * - this; omega
    have hCs_c1 : zC + (g ::ₘ 0 : Multiset ℕ).sum + (v ::ₘ uC ::ₘ 0 : Multiset ℕ).sum + Cgr2.sum = d := by
      have := congrArg Multiset.sum (show C = zC ::ₘ ((g ::ₘ 0) + (v ::ₘ uC ::ₘ 0) + Cgr2) by rw [hC_eq_zC, hCp_c1])
      rw [hC_sum, Multiset.sum_cons, Multiset.sum_add, Multiset.sum_add] at this; clear * - this; omega
    have hL_c1 : ((g ::ₘ 0 : Multiset ℕ).sum + minSum (Cgr2.sort (· ≤ ·)) (p - 3 - min (p - 3) Bg.card) : ℤ) -
        ((x0 ::ₘ 0 : Multiset ℕ).sum + maxSum (Bg.sort (· ≤ ·)) (min (p - 3) Bg.card) : ℤ) ≤ (w : ℤ) - 2 := by
      by_cases hge : p - 3 ≤ Bg.card
      · rw [Nat.min_eq_left hge, Nat.sub_self]; simp only [minSum, List.take_zero, List.sum_nil, Multiset.sum_cons, Multiset.sum_zero, add_zero]
        clear * - hzC_ge hzC_w2 hx0_3; omega
      · have hlt : Bg.card < p - 3 := by omega
        rw [Nat.min_eq_right (le_of_lt hlt)]
        have havg := gen_2pair_avg_L_hi hp4 hpq hBs_c1 hCs_c1 hcard_c1 hlt
        simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at havg ⊢
        clear * - havg hzC_ge hzC_w2 hx0_3 hv4 huC_g hzC_g; omega
    have hnd0_c1 : ¬ ((g : ℤ) ∣ (((g ::ₘ 0 : Multiset ℕ).sum : ℤ) - ((x0 ::ₘ 0 : Multiset ℕ).sum : ℤ))) := by
      simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero]
      intro hd; have h1 := dvd_sub (dvd_refl (g : ℤ)) hd; rw [sub_sub_cancel] at h1; exact hng_x0 (Int.ofNat_dvd.mp h1)
    have hndwv_c1 : ¬ ((g : ℤ) ∣ ((((g ::ₘ 0 : Multiset ℕ).sum : ℤ) - ((x0 ::ₘ 0 : Multiset ℕ).sum : ℤ)) - ((w : ℤ) - (zC : ℤ)))) := by
      simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero]
      intro hd; apply hnd_wv_x0
      have h1 := dvd_sub hd (dvd_refl (g : ℤ))
      rwa [show ((g : ℤ) - (x0 : ℤ)) - ((w : ℤ) - (zC : ℤ)) - (g : ℤ) = -(x0 : ℤ) - ((w : ℤ) - (zC : ℤ)) by ring] at h1
    by_cases hU_c1 : -((zC : ℤ) - 2) ≤ ((g ::ₘ 0 : Multiset ℕ).sum + maxSum (Cgr2.sort (· ≤ ·)) (p - 3 - (p - 3 - min (p - 3) Cgr2.card)) : ℤ) -
        ((x0 ::ₘ 0 : Multiset ℕ).sum + minSum (Bg.sort (· ≤ ·)) (p - 3 - min (p - 3) Cgr2.card) : ℤ)
    · have hnd1 : NoDivIn ((x0 ::ₘ 0) + (g ::ₘ 0) + Bg + Cgr2) x0 g :=
        aag_nodiv_self hng_x0 hnx0_g (fun t ht => by
          rcases Multiset.mem_add.mp ht with h1 | h2
          · rcases Multiset.mem_add.mp h1 with h11 | h12
            · rcases Multiset.mem_add.mp h11 with h11a | h11b
              · rw [Multiset.mem_singleton.mp h11a]; exact Or.inl rfl
              · rw [Multiset.mem_singleton.mp h11b]; exact Or.inr (dvd_refl g)
            · exact Or.inr (hBg_g t h12).1
          · exact Or.inr (hCgr2_g' t h2).1)
      have hnd2 : NoDivIn (0 + (v ::ₘ uC ::ₘ 0) + Bg + Cgr2) v uC :=
        aag_nodiv_self hng_v (hnv_Cgr uC huC_Cgr) (fun t ht => by
          rcases Multiset.mem_add.mp ht with h1 | h2
          · rcases Multiset.mem_add.mp h1 with h11 | h12
            · rw [zero_add] at h11; rcases Multiset.mem_cons.mp h11 with rfl | h11'
              · exact Or.inl rfl
              · rw [Multiset.mem_singleton.mp h11']; exact Or.inr huC_g.1
            · exact Or.inr (hBg_g t h12).1
          · exact Or.inr (hCgr2_g' t h2).1)
      exact aag_mod_g_2pair_run hg3 hzC_g.2.1 (by clear * - hzC_w2; omega) hp4 hpq (Or.inl rfl) hB_eq hC_eq_zC
        hBp_c1 hCp_c1 hB_sum hC_sum hpq_s hBC_pq hBp_3 hCp_3 hBg_g' hCgr2_g' (by simp) (by simp)
        le_rfl hnd1 le_rfl (by simpa using hnd2) hnd0_c1 hndwv_c1 hL_c1 hU_c1
        (aag_jump_wzC hg3 hzC_w2 hzC_g.1 hBg_g' hCgr2_g')
    · by_cases hC2_ge : p - 3 ≤ Cgr2.card
      · rw [Nat.min_eq_left hC2_ge, Nat.sub_self, Nat.sub_zero] at hU_c1
        simp only [minSum, List.take_zero, List.sum_nil, Multiset.sum_cons, Multiset.sum_zero, add_zero] at hU_c1
        exact hclose_klo0 g 0 (uC ::ₘ 0) Bg Cgr2 (zero_add _).symm
          (by rw [hCgr_eq1, hCgr1_eq]; simp only [← Multiset.singleton_add]; abel) (Or.inl rfl) (by simp)
          (fun _ h => absurd h (Multiset.notMem_zero _)) (fun y hy => by rw [Multiset.mem_singleton.mp hy]; exact hnv_Cgr uC huC_Cgr)
          hC2_ge (by clear * - hU_c1; omega)
      · -- Cgr2.card < p - 3 -> u2 := min Bg < v (so ¬ v ∣ u2!), switch to Candidate 2: p1 = ([x0], [g]), p2 = ([u2], [v])!
        have hC2_lt : Cgr2.card < p - 3 := by omega
        rw [Nat.min_eq_right (le_of_lt hC2_lt), show p - 3 - (p - 3 - Cgr2.card) = Cgr2.card by omega] at hU_c1
        have havg := gen_2pair_avg_U_lo hp4 hpq hBs_c1 hCs_c1 hcard_c1 hC2_lt
        simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at hU_c1 havg
        rcases multiset_min_exists (Multiset.card_pos.mp (by clear * - hBg2; omega : 0 < Bg.card)) with ⟨u2, hu2_Bg, hu2_min⟩
        set Bg1 := Bg.erase u2
        have hBg_eq1 : Bg = u2 ::ₘ Bg1 := (Multiset.cons_erase hu2_Bg).symm
        have hu2_g := hBg_g u2 hu2_Bg
        have hBg1_g' : ∀ x ∈ Bg1, g ∣ x ∧ x ≤ w := fun x hx => hBg_g' x (Multiset.mem_of_mem_erase hx)
        have hu2_lt_v : u2 < v := by
          -- From hU_c1: minSum Bg (p - 3 - Cgr2.card) ≥ g + Cgr2.sum - x0 + zC - 1.
          -- Use sum conservation Bg.sum = minSum Bg k_lo + maxSum Bg (q - 3).
          -- Even simpler: Cgr2.sum + zC + g + v + uC = w + x0 + Bg.sum, and minSum Bg k_lo = Bg.sum - maxSum Bg (q - 3)!
          have hsp := minSum_add_maxSum_eq_sum (M := Bg) (a := p - 3 - Cgr2.card) (by clear * - hcard_c1 hpq; omega)
          have hrem : Bg.card - (p - 3 - Cgr2.card) = q - 3 := by clear * - hcard_c1 hC2_lt; omega
          rw [hrem] at hsp
          have hmx_ge : u2 ≤ maxSum (Bg.sort (· ≤ ·)) (q - 3) := by
            have h1 := le_maxSum_one_of_mem hu2_Bg
            exact le_trans h1 (maxSum_mono _ (by clear * - hp4 hpq; omega))
          have hmx_2u : (q - 3) * u2 ≤ maxSum (Bg.sort (· ≤ ·)) (q - 3) := by
            have h1 : (q - 3) * u2 ≤ minSum (Bg.sort (· ≤ ·)) (q - 3) := by
              have hlen : ((Bg.sort (· ≤ ·)).take (q - 3)).length = q - 3 := List.length_take_of_le (by rw [Multiset.length_sort]; clear * - hcard_c1 hC2_lt; omega)
              have hsum := Multiset.card_nsmul_le_sum (s := (((Bg.sort (· ≤ ·)).take (q - 3) : List ℕ) : Multiset ℕ)) (a := u2)
                (fun x hx => hu2_min x ((Multiset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take (Multiset.mem_coe.mp hx))))
              rw [show (((Bg.sort (· ≤ ·)).take (q - 3) : List ℕ) : Multiset ℕ).card = q - 3 from hlen, smul_eq_mul, Multiset.sum_coe] at hsum
              exact hsum
            exact le_trans h1 (minSum_le_maxSum (Multiset.pairwise_sort Bg (· ≤ ·)) (by rw [Multiset.length_sort]; clear * - hcard_c1 hC2_lt; omega))
          have hmxB_all : maxSum (Cgr2.sort (· ≤ ·)) Cgr2.card = Cgr2.sum := by
            have := minSum_add_maxSum_eq_sum (M := Cgr2) (a := 0) (Nat.zero_le _); simpa [minSum] using this
          rw [hmxB_all] at hU_c1
          simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at hBs_c1 hCs_c1
          have hq3_ge1 : 1 ≤ q - 3 := by clear * - hp4 hpq; omega
          clear * - hU_c1 hBs_c1 hCs_c1 hsp hmx_ge huC_g hzC_w2 hvw; omega
        have hnv_u2 : ¬ v ∣ u2 := fun hd => by have := Nat.le_of_dvd (by clear * - hu2_g; omega) hd; clear * - this hu2_lt_v; omega
        -- Candidate 2: p1 = ([x0], [g]), p2 = ([u2], [v]), LbM = Bg1, LcM = Cgr1!
        have hBp_c2 : x0 ::ₘ Bg = (x0 ::ₘ 0) + (u2 ::ₘ 0) + Bg1 := by rw [hBg_eq1]; simp only [← Multiset.singleton_add]; abel
        have hCp_c2 : v ::ₘ Cgr = (g ::ₘ 0) + (v ::ₘ 0) + Cgr1 := by rw [hCgr_eq1]; simp only [← Multiset.singleton_add]; abel
        have hcard_c2 : Bg1.card + Cgr1.card + 6 = p + q := by
          have h1 := congrArg Multiset.card hBg_eq1; have h2 := congrArg Multiset.card hCgr_eq1
          rw [Multiset.card_cons] at h1 h2; clear * - h1 h2 hcard_gr; omega
        have hBs_c2 : w + (x0 ::ₘ 0 : Multiset ℕ).sum + (u2 ::ₘ 0 : Multiset ℕ).sum + Bg1.sum = d := by
          have := congrArg Multiset.sum (show B = w ::ₘ ((x0 ::ₘ 0) + (u2 ::ₘ 0) + Bg1) by rw [hB_eq, hBp_c2])
          rw [hB_sum, Multiset.sum_cons, Multiset.sum_add, Multiset.sum_add] at this; clear * - this; omega
        have hCs_c2 : zC + (g ::ₘ 0 : Multiset ℕ).sum + (v ::ₘ 0 : Multiset ℕ).sum + Cgr1.sum = d := by
          have := congrArg Multiset.sum (show C = zC ::ₘ ((g ::ₘ 0) + (v ::ₘ 0) + Cgr1) by rw [hC_eq_zC, hCp_c2])
          rw [hC_sum, Multiset.sum_cons, Multiset.sum_add, Multiset.sum_add] at this; clear * - this; omega
        have hL_c2 : ((g ::ₘ 0 : Multiset ℕ).sum + minSum (Cgr1.sort (· ≤ ·)) (p - 3 - min (p - 3) Bg1.card) : ℤ) -
            ((x0 ::ₘ 0 : Multiset ℕ).sum + maxSum (Bg1.sort (· ≤ ·)) (min (p - 3) Bg1.card) : ℤ) ≤ (w : ℤ) - 2 := by
          by_cases hge : p - 3 ≤ Bg1.card
          · rw [Nat.min_eq_left hge, Nat.sub_self]; simp only [minSum, List.take_zero, List.sum_nil, Multiset.sum_cons, Multiset.sum_zero, add_zero]
            clear * - hzC_ge hzC_w2 hx0_3; omega
          · have hlt : Bg1.card < p - 3 := by omega
            rw [Nat.min_eq_right (le_of_lt hlt)]
            have havg2 := gen_2pair_avg_L_hi hp4 hpq hBs_c2 hCs_c2 hcard_c2 hlt
            simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at havg2 ⊢
            clear * - havg2 hzC_ge hzC_w2 hx0_3 hu2_lt_v; omega
        by_cases hU_c2 : -((zC : ℤ) - 2) ≤ ((g ::ₘ 0 : Multiset ℕ).sum + maxSum (Cgr1.sort (· ≤ ·)) (p - 3 - (p - 3 - min (p - 3) Cgr1.card)) : ℤ) -
            ((x0 ::ₘ 0 : Multiset ℕ).sum + minSum (Bg1.sort (· ≤ ·)) (p - 3 - min (p - 3) Cgr1.card) : ℤ)
        · have hnd1 : NoDivIn ((x0 ::ₘ 0) + (g ::ₘ 0) + Bg1 + Cgr1) x0 g :=
            aag_nodiv_self hng_x0 hnx0_g (fun t ht => by
              rcases Multiset.mem_add.mp ht with h1 | h2
              · rcases Multiset.mem_add.mp h1 with h11 | h12
                · rcases Multiset.mem_add.mp h11 with h11a | h11b
                  · rw [Multiset.mem_singleton.mp h11a]; exact Or.inl rfl
                  · rw [Multiset.mem_singleton.mp h11b]; exact Or.inr (dvd_refl g)
                · exact Or.inr (hBg1_g' t h12).1
              · exact Or.inr (hCgr1_g' t h2).1)
          have hnd2 : NoDivIn ((u2 ::ₘ 0) + (v ::ₘ 0) + Bg1 + Cgr1) v u2 :=
            aag_nodiv_self hng_v hnv_u2 (fun t ht => by
              rcases Multiset.mem_add.mp ht with h1 | h2
              · rcases Multiset.mem_add.mp h1 with h11 | h12
                · rcases Multiset.mem_add.mp h11 with h11a | h11b
                  · rw [Multiset.mem_singleton.mp h11a]; exact Or.inr hu2_g.1
                  · rw [Multiset.mem_singleton.mp h11b]; exact Or.inl rfl
                · exact Or.inr (hBg1_g' t h12).1
              · exact Or.inr (hCgr1_g' t h2).1)
          exact aag_mod_g_2pair_run hg3 hzC_g.2.1 (by clear * - hzC_w2; omega) hp4 hpq (Or.inl rfl) hB_eq hC_eq_zC
            hBp_c2 hCp_c2 hB_sum hC_sum hpq_s hBC_pq hBp_3 hCp_3 hBg1_g' hCgr1_g' (by simp) (by simp)
            le_rfl hnd1 (by rw [Multiset.cons_swap]; exact le_rfl) hnd2 hnd0_c1 hndwv_c1 hL_c2 hU_c2
            (aag_jump_wzC hg3 hzC_w2 hzC_g.1 hBg1_g' hCgr1_g')
        · -- U_c2 failed -> MUST have p - 3 ≤ Cgr1.card (else avg contradicts!) -> hclose_klo0!
          have hC1_ge : p - 3 ≤ Cgr1.card := by
            by_contra hlt; have hlt' : Cgr1.card < p - 3 := by omega
            rw [Nat.min_eq_right (le_of_lt hlt'), show p - 3 - (p - 3 - Cgr1.card) = Cgr1.card by omega] at hU_c2
            have hsp := minSum_add_maxSum_eq_sum (M := Bg1) (a := p - 3 - Cgr1.card) (by clear * - hcard_c2 hpq; omega)
            have hmxC : maxSum (Cgr1.sort (· ≤ ·)) Cgr1.card = Cgr1.sum := by
              have := minSum_add_maxSum_eq_sum (M := Cgr1) (a := 0) (Nat.zero_le _); simpa [minSum] using this
            rw [hmxC] at hU_c2
            simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at hU_c2 hBs_c2 hCs_c2
            exact hU_c2 (by clear * - hBs_c2 hCs_c2 hsp hu2_g hvw; omega)
          rw [Nat.min_eq_left hC1_ge, Nat.sub_self, Nat.sub_zero] at hU_c2
          simp only [minSum, List.take_zero, List.sum_nil, Multiset.sum_cons, Multiset.sum_zero, add_zero] at hU_c2
          exact hclose_klo0 g (u2 ::ₘ 0) 0 Bg1 Cgr1 (by rw [hBg_eq1]; simp)
            (by rw [hCgr_eq1, zero_add]) (Or.inl rfl) (by simp)
            (fun x hx => by rw [Multiset.mem_singleton.mp hx]; exact hnv_u2)
            (fun _ h => absurd h (Multiset.notMem_zero _)) hC1_ge (by clear * - hU_c2; omega)
  · -- Subcase B: g ∈ Bg!
    set Bg1 := Bg.erase g
    have hBg_eq1 : Bg = g ::ₘ Bg1 := (Multiset.cons_erase hg_Bg).symm
    have hBg1_c : 1 ≤ Bg1.card := by
      have := congrArg Multiset.card hBg_eq1; rw [Multiset.card_cons] at this; clear * - this hBg2; omega
    have hBg1_g' : ∀ x ∈ Bg1, g ∣ x ∧ x ≤ w := fun x hx => hBg_g' x (Multiset.mem_of_mem_erase hx)
    rcases multiset_min_exists (Multiset.card_pos.mp (by clear * - hCgr2; omega : 0 < Cgr.card)) with ⟨uC, huC_Cgr, huC_min⟩
    set Cgr1 := Cgr.erase uC
    have hCgr_eq1 : Cgr = uC ::ₘ Cgr1 := (Multiset.cons_erase huC_Cgr).symm
    have huC_g : g ∣ uC ∧ uC ≤ zC := hCgr_g' uC huC_Cgr
    have huC_3 : 3 ≤ uC := (hCg_g uC (Multiset.mem_of_mem_erase (show uC ∈ Cg.erase zC from huC_Cgr))).2.1
    have huC_ge_g : g ≤ uC := Nat.le_of_dvd (by clear * - huC_3; omega) huC_g.1
    have hCgr1_g' : ∀ y ∈ Cgr1, g ∣ y ∧ y ≤ zC := fun y hy => hCgr_g' y (Multiset.mem_of_mem_erase hy)
    -- Candidate 1: p1 = ([x0, g], []), p2 = ([], [v, uC]), LbM = Bg1, LcM = Cgr1!
    have hBp_c1 : x0 ::ₘ Bg = (x0 ::ₘ g ::ₘ 0) + 0 + Bg1 := by rw [hBg_eq1]; simp only [← Multiset.singleton_add]; abel
    have hCp_c1 : v ::ₘ Cgr = 0 + (v ::ₘ uC ::ₘ 0) + Cgr1 := by rw [hCgr_eq1]; simp only [← Multiset.singleton_add]; abel
    have hcard_c1 : Bg1.card + Cgr1.card + 6 = p + q := by
      have h1 := congrArg Multiset.card hBg_eq1; have h2 := congrArg Multiset.card hCgr_eq1
      rw [Multiset.card_cons] at h1 h2; clear * - h1 h2 hcard_gr; omega
    have hBs_c1 : w + (x0 ::ₘ g ::ₘ 0 : Multiset ℕ).sum + (0 : Multiset ℕ).sum + Bg1.sum = d := by
      have := congrArg Multiset.sum (show B = w ::ₘ ((x0 ::ₘ g ::ₘ 0) + 0 + Bg1) by rw [hB_eq, hBp_c1])
      rw [hB_sum, Multiset.sum_cons, Multiset.sum_add, Multiset.sum_add] at this; clear * - this; omega
    have hCs_c1 : zC + (0 : Multiset ℕ).sum + (v ::ₘ uC ::ₘ 0 : Multiset ℕ).sum + Cgr1.sum = d := by
      have := congrArg Multiset.sum (show C = zC ::ₘ (0 + (v ::ₘ uC ::ₘ 0) + Cgr1) by rw [hC_eq_zC, hCp_c1])
      rw [hC_sum, Multiset.sum_cons, Multiset.sum_add, Multiset.sum_add] at this; clear * - this; omega
    have hL_c1 : ((0 : Multiset ℕ).sum + minSum (Cgr1.sort (· ≤ ·)) (p - 3 - min (p - 3) Bg1.card) : ℤ) -
        ((x0 ::ₘ g ::ₘ 0 : Multiset ℕ).sum + maxSum (Bg1.sort (· ≤ ·)) (min (p - 3) Bg1.card) : ℤ) ≤ (w : ℤ) - 2 := by
      by_cases hge : p - 3 ≤ Bg1.card
      · rw [Nat.min_eq_left hge, Nat.sub_self]; simp only [minSum, List.take_zero, List.sum_nil, Multiset.sum_zero]
        clear * - hw3; omega
      · have hlt : Bg1.card < p - 3 := by omega
        rw [Nat.min_eq_right (le_of_lt hlt)]
        have havg := gen_2pair_avg_L_hi hp4 hpq hBs_c1 hCs_c1 hcard_c1 hlt
        simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at havg ⊢
        clear * - havg hzC_w2 hx0_3 hg3 hv4 huC_g hzC_g; omega
    by_cases hU_c1 : -((zC : ℤ) - 2) ≤ ((0 : Multiset ℕ).sum + maxSum (Cgr1.sort (· ≤ ·)) (p - 3 - (p - 3 - min (p - 3) Cgr1.card)) : ℤ) -
        ((x0 ::ₘ g ::ₘ 0 : Multiset ℕ).sum + minSum (Bg1.sort (· ≤ ·)) (p - 3 - min (p - 3) Cgr1.card) : ℤ)
    · have hnd1 : NoDivIn ((x0 ::ₘ g ::ₘ 0) + 0 + Bg1 + Cgr1) x0 g :=
        aag_nodiv_self hng_x0 hnx0_g (fun t ht => by
          rcases Multiset.mem_add.mp ht with h1 | h2
          · rcases Multiset.mem_add.mp h1 with h11 | h12
            · rw [add_zero] at h11; rcases Multiset.mem_cons.mp h11 with rfl | h11'
              · exact Or.inl rfl
              · rw [Multiset.mem_singleton.mp h11']; exact Or.inr (dvd_refl g)
            · exact Or.inr (hBg1_g' t h12).1
          · exact Or.inr (hCgr1_g' t h2).1)
      have hnd2 : NoDivIn (0 + (v ::ₘ uC ::ₘ 0) + Bg1 + Cgr1) v uC :=
        aag_nodiv_self hng_v (hnv_Cgr uC huC_Cgr) (fun t ht => by
          rcases Multiset.mem_add.mp ht with h1 | h2
          · rcases Multiset.mem_add.mp h1 with h11 | h12
            · rw [zero_add] at h11; rcases Multiset.mem_cons.mp h11 with rfl | h11'
              · exact Or.inl rfl
              · rw [Multiset.mem_singleton.mp h11']; exact Or.inr huC_g.1
            · exact Or.inr (hBg1_g' t h12).1
          · exact Or.inr (hCgr1_g' t h2).1)
      have hnd0 : ¬ ((g : ℤ) ∣ (((0 : Multiset ℕ).sum : ℤ) - ((x0 ::ₘ g ::ₘ 0 : Multiset ℕ).sum : ℤ))) := by
        simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero, Nat.cast_zero, zero_sub, dvd_neg, Nat.cast_add]
        intro hd; exact hng_x0 (Int.ofNat_dvd.mp ((dvd_add_left (dvd_refl (g : ℤ))).mp hd))
      have hndwv : ¬ ((g : ℤ) ∣ ((((0 : Multiset ℕ).sum : ℤ) - ((x0 ::ₘ g ::ₘ 0 : Multiset ℕ).sum : ℤ)) - ((w : ℤ) - (zC : ℤ)))) := by
        simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero, Nat.cast_zero, zero_sub, Nat.cast_add]
        intro hd; apply hnd_wv_x0
        have h1 := dvd_add hd (dvd_refl (g : ℤ))
        rwa [show -((x0 : ℤ) + (g : ℤ)) - ((w : ℤ) - (zC : ℤ)) + (g : ℤ) = -(x0 : ℤ) - ((w : ℤ) - (zC : ℤ)) by ring] at h1
      exact aag_mod_g_2pair_run hg3 hzC_g.2.1 (by clear * - hzC_w2; omega) hp4 hpq (Or.inl rfl) hB_eq hC_eq_zC
        hBp_c1 hCp_c1 hB_sum hC_sum hpq_s hBC_pq hBp_3 hCp_3 hBg1_g' hCgr1_g' (by simp) (by simp)
        le_rfl (by simpa using hnd1) le_rfl (by simpa using hnd2) hnd0 hndwv hL_c1 hU_c1
        (aag_jump_wzC hg3 hzC_w2 hzC_g.1 hBg1_g' hCgr1_g')
    · -- Candidate 1 failed U_lo -> prove ¬ x0 ∣ uC and switch to Candidate 2: p1' = ([x0], [uC]), p2' = ([g], [v])!
      have hnx0_uC : ¬ x0 ∣ uC := fun hd => by
        have h2x0 : 2 * x0 ≤ uC := by
          rcases hd with ⟨k, hk⟩
          have hk2 : 2 ≤ k := by
            by_contra hlt; have : k = 0 ∨ k = 1 := by omega
            rcases this with rfl | rfl
            · rw [mul_zero] at hk; clear * - hk huC_3; omega
            · rw [mul_one] at hk; exact hng_x0 (hk ▸ huC_g.1)
          calc 2 * x0 = x0 * 2 := mul_comm _ _
            _ ≤ x0 * k := Nat.mul_le_mul_left x0 hk2
            _ = uC := hk.symm
        have hCgr1_c : 1 ≤ Cgr1.card := by
          have := congrArg Multiset.card hCgr_eq1; rw [Multiset.card_cons] at this; clear * - this hCgr2; omega
        rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hCgr1_c) with ⟨y0, hy0⟩
        have hy0_ge : uC ≤ y0 := huC_min y0 (Multiset.mem_of_mem_erase hy0)
        by_cases hge : p - 3 ≤ Cgr1.card
        · rw [Nat.min_eq_left hge, Nat.sub_self, Nat.sub_zero] at hU_c1
          simp only [minSum, List.take_zero, List.sum_nil, Multiset.sum_cons, Multiset.sum_zero, add_zero] at hU_c1
          have hmx_ge : uC ≤ maxSum (Cgr1.sort (· ≤ ·)) (p - 3) :=
            le_trans hy0_ge (le_trans (le_maxSum_one_of_mem hy0) (maxSum_mono _ (by clear * - hp4; omega)))
          clear * - hU_c1 hmx_ge h2x0 hx0_3 hzC_ge; omega
        · have hlt : Cgr1.card < p - 3 := by omega
          rw [Nat.min_eq_right (le_of_lt hlt), show p - 3 - (p - 3 - Cgr1.card) = Cgr1.card by omega] at hU_c1
          set a_c := p - 3 - Cgr1.card
          have hsp := minSum_add_maxSum_eq_sum (M := Bg1) (a := a_c) (by dsimp [a_c]; clear * - hcard_c1 hpq; omega)
          have hrem_q : Bg1.card - a_c = q - 3 := by dsimp [a_c]; clear * - hcard_c1 hlt; omega
          rw [hrem_q] at hsp
          have hmxC : maxSum (Cgr1.sort (· ≤ ·)) Cgr1.card = Cgr1.sum := by
            have := minSum_add_maxSum_eq_sum (M := Cgr1) (a := 0) (Nat.zero_le _); simpa [minSum] using this
          rw [hmxC] at hU_c1
          have hstep : minSum (Bg1.sort (· ≤ ·)) a_c + g ≤ maxSum (Bg1.sort (· ≤ ·)) (q - 3) := by
            have ha_lt : a_c < (Bg1.sort (· ≤ ·)).length := by
              rw [Multiset.length_sort]; dsimp [a_c]; clear * - hcard_c1 hlt hp4 hpq; omega
            have h1 : minSum (Bg1.sort (· ≤ ·)) (a_c + 1) = minSum (Bg1.sort (· ≤ ·)) a_c + (Bg1.sort (· ≤ ·))[a_c]'ha_lt := by
              unfold minSum; rw [List.take_succ_eq_append_getElem ha_lt, List.sum_append, List.sum_singleton]
            have hx_mem : (Bg1.sort (· ≤ ·))[a_c]'ha_lt ∈ Bg1 := (Multiset.mem_sort (· ≤ ·)).mp (List.getElem_mem ha_lt)
            have hx_g := hBg1_g' _ hx_mem
            have hx_3 : 3 ≤ (Bg1.sort (· ≤ ·))[a_c]'ha_lt := (hBg_g _ (Multiset.mem_of_mem_erase (show _ ∈ Bg.erase g from hx_mem))).2.1
            have hx_ge : g ≤ (Bg1.sort (· ≤ ·))[a_c]'ha_lt := Nat.le_of_dvd (by clear * - hx_3; omega) hx_g.1
            have h2 : minSum (Bg1.sort (· ≤ ·)) (a_c + 1) ≤ minSum (Bg1.sort (· ≤ ·)) (q - 3) :=
              minSum_mono _ (by dsimp [a_c]; clear * - hCgr1_c hlt hpq; omega)
            have h3 : minSum (Bg1.sort (· ≤ ·)) (q - 3) ≤ maxSum (Bg1.sort (· ≤ ·)) (q - 3) :=
              minSum_le_maxSum (Multiset.pairwise_sort Bg1 (· ≤ ·)) (by rw [Multiset.length_sort]; dsimp [a_c] at ha_lt; clear * - hcard_c1 hlt; omega)
            clear * - h1 hx_ge h2 h3; omega
          have hCgr1_s : uC ≤ Cgr1.sum := le_trans hy0_ge (Multiset.single_le_sum (fun _ _ => Nat.zero_le _) y0 hy0)
          simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at hU_c1 hBs_c1 hCs_c1
          clear * - hU_c1 hBs_c1 hCs_c1 hsp hstep hCgr1_s h2x0 hx0_3 hvw huC_g; omega
      -- Candidate 2: p1' = ([x0], [uC]), p2' = ([g], [v]), LbM' = Bg1, LcM' = Cgr1!
      have hBp_c2 : x0 ::ₘ Bg = (x0 ::ₘ 0) + (g ::ₘ 0) + Bg1 := by rw [hBg_eq1]; simp only [← Multiset.singleton_add]; abel
      have hCp_c2 : v ::ₘ Cgr = (uC ::ₘ 0) + (v ::ₘ 0) + Cgr1 := by rw [hCgr_eq1]; simp only [← Multiset.singleton_add]; abel
      have hBs_c2 : w + (x0 ::ₘ 0 : Multiset ℕ).sum + (g ::ₘ 0 : Multiset ℕ).sum + Bg1.sum = d := by
        simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at hBs_c1 ⊢; clear * - hBs_c1; omega
      have hCs_c2 : zC + (uC ::ₘ 0 : Multiset ℕ).sum + (v ::ₘ 0 : Multiset ℕ).sum + Cgr1.sum = d := by
        simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at hCs_c1 ⊢; clear * - hCs_c1; omega
      have hL_c2 : ((uC ::ₘ 0 : Multiset ℕ).sum + minSum (Cgr1.sort (· ≤ ·)) (p - 3 - min (p - 3) Bg1.card) : ℤ) -
          ((x0 ::ₘ 0 : Multiset ℕ).sum + maxSum (Bg1.sort (· ≤ ·)) (min (p - 3) Bg1.card) : ℤ) ≤ (w : ℤ) - 2 := by
        by_cases hge : p - 3 ≤ Bg1.card
        · rw [Nat.min_eq_left hge, Nat.sub_self]; simp only [minSum, List.take_zero, List.sum_nil, Multiset.sum_cons, Multiset.sum_zero, add_zero]
          clear * - huC_g hzC_w2 hx0_3; omega
        · have hlt : Bg1.card < p - 3 := by omega
          rw [Nat.min_eq_right (le_of_lt hlt)]
          have havg2 := gen_2pair_avg_L_hi hp4 hpq hBs_c2 hCs_c2 hcard_c1 hlt
          simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at havg2 ⊢
          clear * - havg2 huC_g hzC_w2 hx0_3 hzC_ge hzC_lt_v; omega
      by_cases hU_c2 : -((zC : ℤ) - 2) ≤ ((uC ::ₘ 0 : Multiset ℕ).sum + maxSum (Cgr1.sort (· ≤ ·)) (p - 3 - (p - 3 - min (p - 3) Cgr1.card)) : ℤ) -
          ((x0 ::ₘ 0 : Multiset ℕ).sum + minSum (Bg1.sort (· ≤ ·)) (p - 3 - min (p - 3) Cgr1.card) : ℤ)
      · have hnd1 : NoDivIn ((x0 ::ₘ 0) + (uC ::ₘ 0) + Bg1 + Cgr1) x0 uC :=
          aag_nodiv_self hng_x0 hnx0_uC (fun t ht => by
            rcases Multiset.mem_add.mp ht with h1 | h2
            · rcases Multiset.mem_add.mp h1 with h11 | h12
              · rcases Multiset.mem_add.mp h11 with h11a | h11b
                · rw [Multiset.mem_singleton.mp h11a]; exact Or.inl rfl
                · rw [Multiset.mem_singleton.mp h11b]; exact Or.inr huC_g.1
              · exact Or.inr (hBg1_g' t h12).1
            · exact Or.inr (hCgr1_g' t h2).1)
        have hnd2 : NoDivIn ((g ::ₘ 0) + (v ::ₘ 0) + Bg1 + Cgr1) v g :=
          aag_nodiv_self hng_v hnv_g (fun t ht => by
            rcases Multiset.mem_add.mp ht with h1 | h2
            · rcases Multiset.mem_add.mp h1 with h11 | h12
              · rcases Multiset.mem_add.mp h11 with h11a | h11b
                · rw [Multiset.mem_singleton.mp h11a]; exact Or.inr (dvd_refl g)
                · rw [Multiset.mem_singleton.mp h11b]; exact Or.inl rfl
              · exact Or.inr (hBg1_g' t h12).1
            · exact Or.inr (hCgr1_g' t h2).1)
        have hnd0 : ¬ ((g : ℤ) ∣ (((uC ::ₘ 0 : Multiset ℕ).sum : ℤ) - ((x0 ::ₘ 0 : Multiset ℕ).sum : ℤ))) := by
          simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero]
          intro hd; have h1 := dvd_sub (Int.ofNat_dvd.mpr huC_g.1) hd; rw [sub_sub_cancel] at h1; exact hng_x0 (Int.ofNat_dvd.mp h1)
        have hndwv : ¬ ((g : ℤ) ∣ ((((uC ::ₘ 0 : Multiset ℕ).sum : ℤ) - ((x0 ::ₘ 0 : Multiset ℕ).sum : ℤ)) - ((w : ℤ) - (zC : ℤ)))) := by
          simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero]
          intro hd; apply hnd_wv_x0
          have h1 := dvd_sub hd (Int.ofNat_dvd.mpr huC_g.1)
          rwa [show ((uC : ℤ) - (x0 : ℤ)) - ((w : ℤ) - (zC : ℤ)) - (uC : ℤ) = -(x0 : ℤ) - ((w : ℤ) - (zC : ℤ)) by ring] at h1
        exact aag_mod_g_2pair_run hg3 hzC_g.2.1 (by clear * - hzC_w2; omega) hp4 hpq (Or.inl rfl) hB_eq hC_eq_zC
          hBp_c2 hCp_c2 hB_sum hC_sum hpq_s hBC_pq hBp_3 hCp_3 hBg1_g' hCgr1_g' (by simp) (by simp)
          le_rfl hnd1 (by rw [Multiset.cons_swap]; exact le_rfl) hnd2 hnd0 hndwv hL_c2 hU_c2
          (aag_jump_wzC hg3 hzC_w2 hzC_g.1 hBg1_g' hCgr1_g')
      · -- U_c2 failed -> MUST have p - 3 ≤ Cgr1.card (else avg contradicts!) -> hclose_klo0!
        have hC1_ge : p - 3 ≤ Cgr1.card := by
          by_contra hlt; have hlt' : Cgr1.card < p - 3 := by omega
          rw [Nat.min_eq_right (le_of_lt hlt'), show p - 3 - (p - 3 - Cgr1.card) = Cgr1.card by omega] at hU_c2
          have hsp := minSum_add_maxSum_eq_sum (M := Bg1) (a := p - 3 - Cgr1.card) (by clear * - hcard_c1 hpq; omega)
          have hmxC : maxSum (Cgr1.sort (· ≤ ·)) Cgr1.card = Cgr1.sum := by
            have := minSum_add_maxSum_eq_sum (M := Cgr1) (a := 0) (Nat.zero_le _); simpa [minSum] using this
          rw [hmxC] at hU_c2
          simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at hU_c2 hBs_c2 hCs_c2
          exact hU_c2 (by clear * - hBs_c2 hCs_c2 hsp hg3 hvw; omega)
        rw [Nat.min_eq_left hC1_ge, Nat.sub_self, Nat.sub_zero] at hU_c2
        simp only [minSum, List.take_zero, List.sum_nil, Multiset.sum_cons, Multiset.sum_zero, add_zero] at hU_c2
        exact hclose_klo0 uC (g ::ₘ 0) 0 Bg1 Cgr1 (by rw [hBg_eq1]; simp)
          (by rw [hCgr_eq1, zero_add]) (Or.inr hg_Bg) (by simp)
          (fun x hx => by rw [Multiset.mem_singleton.mp hx]; exact hnv_g)
          (fun _ h => absurd h (Multiset.notMem_zero _)) hC1_ge (by clear * - hU_c2; omega)

private lemma solve_aag_type2_x0C {d p q s g w v x0 : ℕ} {B C Bg Cg : Multiset ℕ}
    (hg3 : 3 ≤ g) (hv4 : 4 ≤ v) (hvw : v ≤ w) (hx0_3 : 3 ≤ x0) (hx0_v : x0 ≤ v)
    (hng_w : ¬ g ∣ w) (hng_v : ¬ g ∣ v) (hng_x0 : ¬ g ∣ x0) (hnx0_g : ¬ x0 ∣ g)
    (hBg3 : 3 ≤ Bg.card) (hCg2 : 2 ≤ Cg.card) (hg_in : g ∈ Bg + Cg)
    (hBg_g : ∀ x ∈ Bg, g ∣ x ∧ 3 ≤ x ∧ x ≤ w) (hCg_g : ∀ y ∈ Cg, g ∣ y ∧ 3 ≤ y ∧ y ≤ v)
    (hp4 : 4 ≤ p) (hpq : p ≤ q) (hpq_s : p + q + s = d)
    (hB_eq : B = w ::ₘ Bg) (hC_eq : C = v ::ₘ x0 ::ₘ Cg)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hBC_pq : B.card + C.card = p + q) :
    Realizable2 d p q s B C := by
  have hw3 : 3 ≤ w := by clear * - hv4 hvw; omega
  have hv3 : 3 ≤ v := by clear * - hv4; omega
  rcases multiset_max_exists (Multiset.card_pos.mp (by clear * - hBg3; omega : 0 < Bg.card)) with ⟨zB, hzB_Bg, hzB_max⟩
  rcases multiset_max_exists (Multiset.card_pos.mp (by clear * - hCg2; omega : 0 < Cg.card)) with ⟨zC, hzC_Cg, hzC_max⟩
  set Bgr := Bg.erase zB; set Cgr := Cg.erase zC
  have hBg_eq : Bg = zB ::ₘ Bgr := (Multiset.cons_erase hzB_Bg).symm
  have hCg_eq : Cg = zC ::ₘ Cgr := (Multiset.cons_erase hzC_Cg).symm
  have hBgr2 : 2 ≤ Bgr.card := by
    have := congrArg Multiset.card hBg_eq; rw [Multiset.card_cons] at this; clear * - this hBg3; omega
  have hzB_g := hBg_g zB hzB_Bg; have hzC_g := hCg_g zC hzC_Cg
  have hzB_ge : g ≤ zB := Nat.le_of_dvd (by clear * - hzB_g; omega) hzB_g.1
  have hzC_ge : g ≤ zC := Nat.le_of_dvd (by clear * - hzC_g; omega) hzC_g.1
  have hzB_lt_w : zB < w := lt_of_le_of_ne hzB_g.2.2 (fun h => hng_w (h ▸ hzB_g.1))
  have hzC_lt_v : zC < v := lt_of_le_of_ne hzC_g.2.2 (fun h => hng_v (h ▸ hzC_g.1))
  have hB_sum_eq : w + Bg.sum = v + x0 + Cg.sum := by
    have hb := congrArg Multiset.sum hB_eq; rw [hB_sum, Multiset.sum_cons] at hb
    have hc := congrArg Multiset.sum hC_eq; rw [hC_sum, Multiset.sum_cons, Multiset.sum_cons] at hc
    clear * - hb hc; omega
  have hmod_vxw : (g : ℤ) ∣ (((v : ℤ) + (x0 : ℤ)) - (w : ℤ)) := by
    have hBg_d : g ∣ Bg.sum := Multiset.dvd_sum (fun x hx => (hBg_g x hx).1)
    have hCg_d : g ∣ Cg.sum := Multiset.dvd_sum (fun y hy => (hCg_g y hy).1)
    have heq : ((v : ℤ) + (x0 : ℤ)) - (w : ℤ) = (Bg.sum : ℤ) - (Cg.sum : ℤ) := by clear * - hB_sum_eq; omega
    rw [heq]; exact dvd_sub (Int.ofNat_dvd.mpr hBg_d) (Int.ofNat_dvd.mpr hCg_d)
  have hng_vx0 : ¬ g ∣ (v + x0) := fun hd => by
    have h1 := dvd_sub (Int.ofNat_dvd.mpr hd) hmod_vxw
    rw [show ((v + x0 : ℕ) : ℤ) - (((v : ℤ) + (x0 : ℤ)) - (w : ℤ)) = (w : ℤ) by push_cast; ring] at h1
    exact hng_w (Int.ofNat_dvd.mp h1)
  have hzC_w2 : zC + 2 ≤ w := by
    by_contra hlt
    have hv_eq_w : v = w := by clear * - hlt hzC_lt_v hvw; omega
    have h1 : x0 + Cg.sum = Bg.sum := by clear * - hB_sum_eq hv_eq_w; omega
    have hBg_d : g ∣ Bg.sum := Multiset.dvd_sum (fun x hx => (hBg_g x hx).1)
    have hCg_d : g ∣ Cg.sum := Multiset.dvd_sum (fun y hy => (hCg_g y hy).1)
    exact hng_x0 ((Nat.dvd_add_left hCg_d).mp (h1 ▸ hBg_d))
  have hB_eq_zB : B = zB ::ₘ (w ::ₘ Bgr) := by rw [hB_eq, hBg_eq, Multiset.cons_swap]
  have hC_eq_zC : C = zC ::ₘ (v ::ₘ x0 ::ₘ Cgr) := by
    rw [hC_eq, hCg_eq]; simp only [← Multiset.singleton_add]; abel
  have hBg_3 : ∀ x ∈ Bg, 3 ≤ x := fun x hx => (hBg_g x hx).2.1
  have hBp_3 : ∀ x ∈ w ::ₘ Bgr, 3 ≤ x := fun x hx => by
    rcases Multiset.mem_cons.mp hx with rfl | hx; exact hw3; exact (hBg_g x (Multiset.mem_of_mem_erase hx)).2.1
  have hCp_3 : ∀ y ∈ x0 ::ₘ Cg, 3 ≤ y := fun y hy => by
    rcases Multiset.mem_cons.mp hy with rfl | hy; exact hx0_3; exact (hCg_g y hy).2.1
  have hCp_zC_3 : ∀ y ∈ v ::ₘ x0 ::ₘ Cgr, 3 ≤ y := fun y hy => by
    rcases Multiset.mem_cons.mp hy with rfl | hy; exact hv3
    rcases Multiset.mem_cons.mp hy with rfl | hy; exact hx0_3
    exact (hCg_g y (Multiset.mem_of_mem_erase hy)).2.1
  have hBg_g' : ∀ x ∈ Bg, g ∣ x ∧ x ≤ w := fun x hx => ⟨(hBg_g x hx).1, (hBg_g x hx).2.2⟩
  have hBgr_g' : ∀ x ∈ Bgr, g ∣ x ∧ x ≤ zB := fun x hx =>
    ⟨(hBg_g x (Multiset.mem_of_mem_erase hx)).1, hzB_max x (Multiset.mem_of_mem_erase hx)⟩
  have hCg_g' : ∀ y ∈ Cg, g ∣ y ∧ y ≤ v := fun y hy => ⟨(hCg_g y hy).1, (hCg_g y hy).2.2⟩
  have hCgr_g' : ∀ y ∈ Cgr, g ∣ y ∧ y ≤ zC := fun y hy =>
    ⟨(hCg_g y (Multiset.mem_of_mem_erase hy)).1, hzC_max y (Multiset.mem_of_mem_erase hy)⟩
  have hcard_gr : Bgr.card + Cg.card + 4 = p + q := by
    have hb := congrArg Multiset.card hB_eq_zB; rw [Multiset.card_cons, Multiset.card_cons] at hb
    have hc := congrArg Multiset.card hC_eq; rw [Multiset.card_cons, Multiset.card_cons] at hc
    clear * - hb hc hBC_pq; omega
  have hnw_Bgr : ∀ x ∈ Bgr, ¬ w ∣ x := fun x hx hd => by
    have h1 := hBg_g x (Multiset.mem_of_mem_erase hx); have := Nat.le_of_dvd (by clear * - h1; omega) hd
    have h2 := hzB_max x (Multiset.mem_of_mem_erase hx); clear * - this h2 hzB_lt_w; omega
  have hnw_Cg : ∀ y ∈ Cg, ¬ w ∣ y := fun y hy hd => by
    have h1 := hCg_g y hy; have := Nat.le_of_dvd (by clear * - h1; omega) hd
    have h2 := hzC_max y hy; clear * - this h2 hzC_lt_v hvw; omega
  have hnv_Cg : ∀ y ∈ Cg, ¬ v ∣ y := fun y hy hd => by
    have h1 := hCg_g y hy; have := Nat.le_of_dvd (by clear * - h1; omega) hd
    have h2 := hzC_max y hy; clear * - this h2 hzC_lt_v; omega
  have hnd_wv_x0 : ¬ ((g : ℤ) ∣ ((x0 : ℤ) - ((zB : ℤ) - (v : ℤ)))) := fun hd => by
    apply hng_vx0
    have h1 := dvd_add hd (Int.ofNat_dvd.mpr hzB_g.1)
    rw [show (x0 : ℤ) - ((zB : ℤ) - (v : ℤ)) + (zB : ℤ) = ((v + x0 : ℕ) : ℤ) by push_cast; ring] at h1
    exact Int.ofNat_dvd.mp h1
  -- Jump helpers for (zB, v) when v < zB AND swapped (v, zB) when zB < v!
  have hjump_zBv : ∀ (hvt : v < zB) (p1B p1C LbM LcM : Multiset ℕ),
      (∀ x ∈ LbM, g ∣ x ∧ x ≤ zB) → (∀ y ∈ LcM, g ∣ y ∧ y ≤ zC) →
      ∀ (b0 c0 : ℕ) (sL sU : ℤ),
        b0 ∈ LbM → c0 ∈ LcM → -1 ≤ sL → -1 ≤ sU → sL + sU ≤ ((b0 : ℤ) - (zB : ℤ)) + ((c0 : ℤ) - (v : ℤ)) →
        ((g : ℤ) ∣ (((zB : ℤ) + sL) - ((p1C.sum : ℤ) - (p1B.sum : ℤ)))) →
        ((g : ℤ) ∣ (-((v : ℤ) + sU) - ((p1C.sum : ℤ) - (p1B.sum : ℤ)))) →
        ((c0 : ℤ) ≠ (zB : ℤ) + sL ∧ (b0 : ℤ) ≠ (v : ℤ) + sL) ∨
        ((c0 : ℤ) ≠ (zB : ℤ) + sU ∧ (b0 : ℤ) ≠ (v : ℤ) + sU) := by
    intro hvt p1B p1C LbM LcM hLb hLc b0 c0 sL sU hb0 hc0 hsL_lo hsU_lo hsum_s _ _
    have hb0_g := hLb b0 hb0; have hc0_g := hLc c0 hc0
    have hsL_le0 : sL ≤ 0 := by clear * - hsum_s hsU_lo hb0_g hc0_g hzC_lt_v; omega
    left; by_cases hs0 : sL = 0
    · rw [hs0, add_zero]; refine ⟨by clear * - hc0_g hzC_lt_v hvt; omega, fun hb => hng_v ?_⟩
      have : b0 = v := by clear * - hb; omega
      rw [← this]; exact hb0_g.1
    · have hsL_m1 : sL = -1 := by clear * - hsL_lo hsL_le0 hs0; omega
      rw [hsL_m1]; refine ⟨fun hc => ?_, fun hb => ?_⟩
      · have h1 : (g : ℤ) ∣ (1 : ℤ) := by
          have : (1 : ℤ) = (zB : ℤ) - (c0 : ℤ) := by clear * - hc; omega
          rw [this]; exact dvd_sub (Int.ofNat_dvd.mpr hzB_g.1) (Int.ofNat_dvd.mpr hc0_g.1)
        have := Nat.le_of_dvd Nat.one_pos (Int.ofNat_dvd.mp h1); clear * - this hg3; omega
      · clear * - hb hsL_m1 hsum_s hsU_lo hvt hc0_g hzC_lt_v; omega
  have hjump_vzB : ∀ (hzt : zB < v) (p1B p1C LbM LcM : Multiset ℕ),
      (∀ x ∈ LbM, g ∣ x ∧ x ≤ zC) → (∀ y ∈ LcM, g ∣ y ∧ y ≤ zB) →
      ¬ ((g : ℤ) ∣ ((p1C.sum : ℤ) - (p1B.sum : ℤ))) →
      ¬ ((g : ℤ) ∣ (((p1C.sum : ℤ) - (p1B.sum : ℤ)) - ((v : ℤ) - (zB : ℤ)))) →
      ∀ (b0 c0 : ℕ) (sL sU : ℤ),
        b0 ∈ LbM → c0 ∈ LcM → -1 ≤ sL → -1 ≤ sU → sL + sU ≤ ((b0 : ℤ) - (v : ℤ)) + ((c0 : ℤ) - (zB : ℤ)) →
        ((g : ℤ) ∣ (((v : ℤ) + sL) - ((p1C.sum : ℤ) - (p1B.sum : ℤ)))) →
        ((g : ℤ) ∣ (-((zB : ℤ) + sU) - ((p1C.sum : ℤ) - (p1B.sum : ℤ)))) →
        ((c0 : ℤ) ≠ (v : ℤ) + sL ∧ (b0 : ℤ) ≠ (zB : ℤ) + sL) ∨
        ((c0 : ℤ) ≠ (v : ℤ) + sU ∧ (b0 : ℤ) ≠ (zB : ℤ) + sU) := by
    intro hzt p1B p1C LbM LcM hLb hLc hnd0 hndwv b0 c0 sL sU hb0 hc0 hsL_lo hsU_lo hsum_s hmodL _
    have hb0_g := hLb b0 hb0; have hc0_g := hLc c0 hc0
    have hsL_le0 : sL ≤ 0 := by clear * - hsum_s hsU_lo hb0_g hc0_g hzC_lt_v; omega
    have hsL_ne0 : sL ≠ 0 := fun h0 => by
      rw [h0, add_zero] at hmodL; apply hndwv
      have h1 := dvd_add (dvd_neg.mpr hmodL) (Int.ofNat_dvd.mpr hzB_g.1)
      rwa [show -((v : ℤ) - ((p1C.sum : ℤ) - (p1B.sum : ℤ))) + (zB : ℤ) =
        ((p1C.sum : ℤ) - (p1B.sum : ℤ)) - ((v : ℤ) - (zB : ℤ)) by ring] at h1
    have hsL_m1 : sL = -1 := by clear * - hsL_lo hsL_le0 hsL_ne0; omega
    left; refine ⟨fun hc => hnd0 ?_, fun hb => ?_⟩
    · have h1 := dvd_sub (Int.ofNat_dvd.mpr hc0_g.1) (hc ▸ hmodL)
      rwa [show (c0 : ℤ) - ((c0 : ℤ) - ((p1C.sum : ℤ) - (p1B.sum : ℤ))) = (p1C.sum : ℤ) - (p1B.sum : ℤ) by ring] at h1
    · rw [hsL_m1] at hb
      have h1 : (g : ℤ) ∣ (1 : ℤ) := by
        have : (1 : ℤ) = (zB : ℤ) - (b0 : ℤ) := by clear * - hb; omega
        rw [this]; exact dvd_sub (Int.ofNat_dvd.mpr hzB_g.1) (Int.ofNat_dvd.mpr hb0_g.1)
      have := Nat.le_of_dvd Nat.one_pos (Int.ofNat_dvd.mp h1); clear * - this hg3; omega
  -- Helper: STAR_B_wv (at (w, v), B_res = 0 or B_res = {g}) and STAR_C_wv (at (w, v), C_res = {x0})!
  have hstar_C_x0 : p - 1 ≤ Cg.card → minSum (Cg.sort (· ≤ ·)) (p - 1) ≤ w - 2 →
      (∃ u ∈ Bg, ¬ x0 ∣ u) → Realizable2 d p q s B C := fun hcl hml ⟨u, hu_Bg, hnx0_u⟩ => by
    have hms_g : g ∣ minSum (Cg.sort (· ≤ ·)) (p - 1) := by
      unfold minSum; exact List.dvd_sum (fun y hy => (hCg_g y ((Multiset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hy))).1)
    have hms_ne : (minSum (Cg.sort (· ≤ ·)) (p - 1) : ℤ) ≠ (w : ℤ) - (v : ℤ) := fun heq => by
      apply hng_x0
      have h1 : (g : ℤ) ∣ ((w : ℤ) - (v : ℤ)) := heq ▸ Int.ofNat_dvd.mpr hms_g
      have h2 := dvd_add hmod_vxw h1
      rw [show ((v : ℤ) + (x0 : ℤ)) - (w : ℤ) + ((w : ℤ) - (v : ℤ)) = (x0 : ℤ) by ring] at h2
      exact Int.ofNat_dvd.mp h2
    exact aag_star_c_self hw3 hv3 hp4 hpq (Or.inl rfl) hB_eq hC_eq
      (C_res := x0 ::ₘ 0) (C_free := Cg) (by rw [Multiset.cons_add, zero_add])
      hB_sum hC_sum hpq_s hBC_pq hBg_3 hCp_3 hcl hml hms_ne (Or.inr ⟨x0, u,
        Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)),
        Multiset.mem_add.mpr (Or.inl hu_Bg),
        aag_nodiv_self hng_x0 hnx0_u (fun t ht => by
          rcases Multiset.mem_add.mp ht with h | h
          · exact Or.inr (hBg_g t h).1
          · rcases Multiset.mem_cons.mp h with rfl | h; exact Or.inl rfl; exact Or.inr (hCg_g t h).1)⟩)
  have hstar_B_free : p - 1 ≤ Bg.card → minSum (Bg.sort (· ≤ ·)) (p - 1) ≤ v - 2 →
      (Bg.card = p - 1 ∨ ∃ y ∈ Cg, ¬ x0 ∣ y) → Realizable2 d p q s B C := fun hcl hml hok => by
    have hms_g : g ∣ minSum (Bg.sort (· ≤ ·)) (p - 1) := by
      unfold minSum; exact List.dvd_sum (fun x hx => (hBg_g x ((Multiset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hx))).1)
    have hms_ne : (minSum (Bg.sort (· ≤ ·)) (p - 1) : ℤ) ≠ (v : ℤ) - (w : ℤ) := fun heq => by
      apply hng_x0
      have h1 : (g : ℤ) ∣ ((v : ℤ) - (w : ℤ)) := heq ▸ Int.ofNat_dvd.mpr hms_g
      have h2 := dvd_sub hmod_vxw h1
      rw [show ((v : ℤ) + (x0 : ℤ)) - (w : ℤ) - ((v : ℤ) - (w : ℤ)) = (x0 : ℤ) by ring] at h2
      exact Int.ofNat_dvd.mp h2
    refine aag_star_b_self hw3 hv3 hp4 hpq (Or.inl rfl) hB_eq hC_eq (zero_add _).symm
      hB_sum hC_sum hpq_s hBC_pq hBg_3 hCp_3 hcl hml hms_ne ?_
    rcases hok with hceq | ⟨y, hy_Cg, hnx0_y⟩
    · left; exact ⟨rfl, hceq⟩
    · right; refine ⟨x0, y, Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)),
        Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hy_Cg)),
        aag_nodiv_self hng_x0 hnx0_y (fun t ht => by
          rcases Multiset.mem_add.mp ht with h | h
          · exact Or.inr (hBg_g t h).1
          · rcases Multiset.mem_cons.mp h with rfl | h; exact Or.inl rfl; exact Or.inr (hCg_g t h).1)⟩
  -- Unified cross-pair closer for `p1 = ([b_p1], [x0]), p2 = ([w], [c_p2]), LbM = Bgr.erase b_p1, LcM = Cg.erase c_p2`!
  have hrun_cross : ∀ (b_p1 c_p2 : ℕ) (LbM LcM : Multiset ℕ),
      Bgr = b_p1 ::ₘ LbM → Cg = c_p2 ::ₘ LcM →
      ¬ x0 ∣ b_p1 → (b_p1 = g ∨ c_p2 = g) →
      (b_p1 = g ∨ zB < v) →
      Realizable2 d p q s B C := by
    intro b_p1 c_p2 LbM LcM hBgr_sp hCg_sp hnx0_bp1 hg_loc hguard
    have hbp1_Bgr : b_p1 ∈ Bgr := by rw [hBgr_sp]; exact Multiset.mem_cons_self _ _
    have hcp2_Cg : c_p2 ∈ Cg := by rw [hCg_sp]; exact Multiset.mem_cons_self _ _
    have hbp1_g := hBgr_g' b_p1 hbp1_Bgr
    have hcp2_g := hCg_g c_p2 hcp2_Cg
    have hcp2_le : c_p2 ≤ zC := hzC_max c_p2 hcp2_Cg
    have hLb_g : ∀ x ∈ LbM, g ∣ x ∧ x ≤ zB := fun x hx => hBgr_g' x (by rw [hBgr_sp]; exact Multiset.mem_cons_of_mem hx)
    have hLc_g : ∀ y ∈ LcM, g ∣ y ∧ y ≤ zC := fun y hy =>
      ⟨(hCg_g y (by rw [hCg_sp]; exact Multiset.mem_cons_of_mem hy)).1, hzC_max y (by rw [hCg_sp]; exact Multiset.mem_cons_of_mem hy)⟩
    have hBp_eq : w ::ₘ Bgr = (b_p1 ::ₘ 0) + (w ::ₘ 0) + LbM := by rw [hBgr_sp]; simp only [← Multiset.singleton_add]; abel
    have hCp_eq : x0 ::ₘ Cg = (x0 ::ₘ 0) + (c_p2 ::ₘ 0) + LcM := by rw [hCg_sp]; simp only [← Multiset.singleton_add]; abel
    have hcard_tot : LbM.card + LcM.card + 6 = p + q := by
      have h1 := congrArg Multiset.card hBgr_sp; have h2 := congrArg Multiset.card hCg_sp
      rw [Multiset.card_cons] at h1 h2; clear * - h1 h2 hcard_gr; omega
    have hBs : zB + (b_p1 ::ₘ 0 : Multiset ℕ).sum + (w ::ₘ 0 : Multiset ℕ).sum + LbM.sum = d := by
      have := congrArg Multiset.sum (show B = zB ::ₘ ((b_p1 ::ₘ 0) + (w ::ₘ 0) + LbM) by rw [hB_eq_zB, hBp_eq])
      rw [hB_sum, Multiset.sum_cons, Multiset.sum_add, Multiset.sum_add] at this; clear * - this; omega
    have hCs : v + (x0 ::ₘ 0 : Multiset ℕ).sum + (c_p2 ::ₘ 0 : Multiset ℕ).sum + LcM.sum = d := by
      have := congrArg Multiset.sum (show C = v ::ₘ ((x0 ::ₘ 0) + (c_p2 ::ₘ 0) + LcM) by rw [hC_eq, hCp_eq])
      rw [hC_sum, Multiset.sum_cons, Multiset.sum_add, Multiset.sum_add] at this; clear * - this; omega
    have hnd1 : NoDivIn ((b_p1 ::ₘ 0) + (x0 ::ₘ 0) + LbM + LcM) x0 b_p1 :=
      aag_nodiv_self hng_x0 hnx0_bp1 (fun t ht => by
        rcases Multiset.mem_add.mp ht with h1 | h2
        · rcases Multiset.mem_add.mp h1 with h11 | h12
          · rcases Multiset.mem_add.mp h11 with h11a | h11b
            · rw [Multiset.mem_singleton.mp h11a]; exact Or.inr hbp1_g.1
            · rw [Multiset.mem_singleton.mp h11b]; exact Or.inl rfl
          · exact Or.inr (hLb_g t h12).1
        · exact Or.inr (hLc_g t h2).1)
    have hnd2 : NoDivIn ((w ::ₘ 0) + (c_p2 ::ₘ 0) + LbM + LcM) w c_p2 :=
      aag_nodiv_self hng_w (hnw_Cg c_p2 hcp2_Cg) (fun t ht => by
        rcases Multiset.mem_add.mp ht with h1 | h2
        · rcases Multiset.mem_add.mp h1 with h11 | h12
          · rcases Multiset.mem_add.mp h11 with h11a | h11b
            · rw [Multiset.mem_singleton.mp h11a]; exact Or.inl rfl
            · rw [Multiset.mem_singleton.mp h11b]; exact Or.inr hcp2_g.1
          · exact Or.inr (hLb_g t h12).1
        · exact Or.inr (hLc_g t h2).1)
    have hnd0 : ¬ ((g : ℤ) ∣ (((x0 ::ₘ 0 : Multiset ℕ).sum : ℤ) - ((b_p1 ::ₘ 0 : Multiset ℕ).sum : ℤ))) := by
      simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero]
      intro hd; have h1 := dvd_add hd (Int.ofNat_dvd.mpr hbp1_g.1); rw [sub_add_cancel] at h1; exact hng_x0 (Int.ofNat_dvd.mp h1)
    have hndwv : ¬ ((g : ℤ) ∣ ((((x0 ::ₘ 0 : Multiset ℕ).sum : ℤ) - ((b_p1 ::ₘ 0 : Multiset ℕ).sum : ℤ)) - ((zB : ℤ) - (v : ℤ)))) := by
      simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero]
      intro hd; apply hnd_wv_x0
      have h1 := dvd_add hd (Int.ofNat_dvd.mpr hbp1_g.1)
      rwa [show ((x0 : ℤ) - (b_p1 : ℤ)) - ((zB : ℤ) - (v : ℤ)) + (b_p1 : ℤ) = (x0 : ℤ) - ((zB : ℤ) - (v : ℤ)) by ring] at h1
    -- Helper: close when LbM.card < p - 3 and L_p(LbM.card) ≥ zB - 1 (works for BOTH v < zB and zB < v)!
    have hclose_Lhi_lt : LbM.card < p - 3 →
        (zB : ℤ) - 1 ≤ (x0 + minSum (LcM.sort (· ≤ ·)) (p - 3 - LbM.card) : ℤ) - (b_p1 + LbM.sum : ℤ) →
        Realizable2 d p q s B C := fun hLb_lt hLf => by
      have hr_le : p - 3 - LbM.card ≤ LcM.card := by clear * - hcard_tot hpq; omega
      have hsp := minSum_add_maxSum_eq_sum (M := LcM) (a := p - 3 - LbM.card) hr_le
      have hrem : LcM.card - (p - 3 - LbM.card) = q - 3 := by clear * - hcard_tot hLb_lt; omega
      rw [hrem] at hsp
      simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at hBs hCs
      have hbd : v + c_p2 + maxSum (LcM.sort (· ≤ ·)) (q - 3) ≤ w + 1 := by
        clear * - hLf hBs hCs hsp; omega
      have hCg_c : p - 1 ≤ Cg.card := by
        rw [hCg_sp, Multiset.card_cons]; clear * - hcard_tot hLb_lt hp4 hpq; omega
      rcases list_split_minSum (L := LcM.sort (· ≤ ·)) (k := p - 3 - LbM.card) (by rw [Multiset.length_sort]; exact hr_le) with
        ⟨C1f, C2f, hC_sp, hC1f_c, hC1f_s⟩
      have hLcM_sp : LcM = C1f + C2f := by rw [← Multiset.sort_eq LcM (· ≤ ·), hC_sp]
      have hC1f_ne : C1f ≠ 0 := Multiset.card_pos.mp (by clear * - hC1f_c hLb_lt; omega)
      rcases Multiset.exists_mem_of_ne_zero hC1f_ne with ⟨z1, hz1_C1f⟩
      have hz1_g : g ∣ z1 ∧ z1 ≤ zC := hLc_g z1 (by rw [hLcM_sp]; exact Multiset.mem_add.mpr (Or.inl hz1_C1f))
      have hC2f_s : C2f.sum = maxSum (LcM.sort (· ≤ ·)) (q - 3) := by
        have := congrArg Multiset.sum hLcM_sp; rw [Multiset.sum_add, hC1f_s] at this; clear * - this hsp; omega
      have hC2f_c : C2f.card = q - 3 := by
        have := congrArg Multiset.card hLcM_sp; rw [Multiset.card_add, hC1f_c] at this; clear * - this hcard_tot hLb_lt; omega
      have hsub_le : c_p2 ::ₘ z1 ::ₘ C2f ≤ Cg := by
        rw [hCg_sp, hLcM_sp]; refine Multiset.cons_le_cons c_p2 ?_
        rw [← Multiset.cons_erase hz1_C1f, Multiset.cons_add]
        exact Multiset.cons_le_cons z1 (Multiset.le_add_left _ _)
      have hsub_c : p - 1 ≤ (c_p2 ::ₘ z1 ::ₘ C2f).card := by
        rw [Multiset.card_cons, Multiset.card_cons, hC2f_c]; clear * - hp4 hpq; omega
      have hms_le : minSum (Cg.sort (· ≤ ·)) (p - 1) ≤ c_p2 + z1 + maxSum (LcM.sort (· ≤ ·)) (q - 3) := by
        have h1 := minSum_le_submultiset_sum_of_le hsub_le hsub_c
        rw [Multiset.sum_cons, Multiset.sum_cons, hC2f_s] at h1; clear * - h1; omega
      by_cases hst : minSum (Cg.sort (· ≤ ·)) (p - 1) ≤ w - 2
      · exact hstar_C_x0 hCg_c hst ⟨b_p1, by rw [hBg_eq]; exact Multiset.mem_cons_of_mem hbp1_Bgr, hnx0_bp1⟩
      · -- BDY_C4 at k_hi = LbM.card (`B2 = {w}` singleton star, `z1 ∈ C1f`, `sL ∈ {-1, +1}`)!
        set sL : ℤ := (x0 + minSum (LcM.sort (· ≤ ·)) (p - 3 - LbM.card) : ℤ) - (b_p1 + LbM.sum : ℤ) - (zB : ℤ)
        have hsL_lo : -1 ≤ sL := by dsimp [sL]; clear * - hLf; omega
        have hsL_hi : sL ≤ 1 := by dsimp [sL]; clear * - hst hms_le hBs hCs hsp hz1_g hzC_lt_v; omega
        have hsL_ne0 : sL ≠ 0 := fun h0 => by
          apply hng_x0
          have hg_ms : g ∣ minSum (LcM.sort (· ≤ ·)) (p - 3 - LbM.card) := by
            unfold minSum; exact List.dvd_sum (fun y hy => (hLc_g y ((Multiset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hy))).1)
          have hg_Lb : g ∣ LbM.sum := Multiset.dvd_sum (fun x hx => (hLb_g x hx).1)
          have heq : (x0 : ℤ) = ((zB + b_p1 + LbM.sum : ℕ) : ℤ) - (minSum (LcM.sort (· ≤ ·)) (p - 3 - LbM.card) : ℤ) := by
            dsimp [sL] at h0; push_cast at h0 ⊢; linarith
          exact Int.ofNat_dvd.mp (heq ▸ dvd_sub (Int.ofNat_dvd.mpr (dvd_add (dvd_add hzB_g.1 hbp1_g.1) hg_Lb)) (Int.ofNat_dvd.mpr hg_ms))
        have hz1_ne : (z1 : ℤ) ≠ (zB : ℤ) + sL := fun heq => by
          have h1 : (g : ℤ) ∣ sL := by
            have : sL = (z1 : ℤ) - (zB : ℤ) := by clear * - heq; omega
            rw [this]; exact dvd_sub (Int.ofNat_dvd.mpr hz1_g.1) (Int.ofNat_dvd.mpr hzB_g.1)
          have h2 : g ∣ Int.natAbs sL := Int.natCast_dvd.mp h1
          have habs : Int.natAbs sL = 1 := by clear * - hsL_lo hsL_hi hsL_ne0; omega
          rw [habs] at h2; have := Nat.le_of_dvd Nat.one_pos h2; clear * - this hg3; omega
        have hw_gt : (v : ℤ) + sL + 1 ≤ (w : ℤ) := by
          have hmx_pos : 3 ≤ maxSum (LcM.sort (· ≤ ·)) (q - 3) := by
            have hC2_ne : C2f ≠ 0 := Multiset.card_pos.mp (by clear * - hC2f_c hp4 hpq; omega)
            rcases Multiset.exists_mem_of_ne_zero hC2_ne with ⟨y0, hy0⟩
            have h1 := (hCg_g y0 (by rw [hCg_sp, hLcM_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hy0)))).2.1
            have h2 := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) y0 hy0
            rw [hC2f_s] at h2; clear * - h1 h2; omega
          dsimp [sL] at *; clear * - hBs hCs hsp hmx_pos hcp2_g hsL_hi; omega
        set B1 := b_p1 ::ₘ LbM; set B2 : Multiset ℕ := w ::ₘ 0
        set C1 := x0 ::ₘ C1f; set C2 := c_p2 ::ₘ C2f
        have hBp_sp : w ::ₘ Bgr = B1 + B2 := by rw [hBgr_sp]; dsimp [B1, B2]; simp only [← Multiset.singleton_add]; abel
        have hCp_sp : x0 ::ₘ Cg = C1 + C2 := by rw [hCg_sp, hLcM_sp]; dsimp [C1, C2]; simp only [← Multiset.singleton_add]; abel
        have hdiff : (C1.sum : ℤ) - (B1.sum : ℤ) = (zB : ℤ) + sL := by
          dsimp [B1, C1, sL]; rw [Multiset.sum_cons, Multiset.sum_cons, hC1f_s]; omega
        have hcards : (B1.card + C1.card + 1 = p ∧ B2.card + C2.card + 1 = q) ∨
            (B1.card + C1.card + 1 = q ∧ B2.card + C2.card + 1 = p) := by
          left; dsimp [B1, C1, B2, C2]; simp only [Multiset.card_cons, Multiset.card_singleton, hC1f_c, hC2f_c]
          clear * - hLb_lt hp4 hpq; omega
        have hC1'_eq : C1.erase z1 = x0 ::ₘ C1f.erase z1 := by
          dsimp [C1]; rw [show x0 ::ₘ C1f = (x0 ::ₘ 0) + C1f by simp, Multiset.erase_add_right_pos _ hz1_C1f]; simp
        have hnd_T1 : NoDivIn (B1 + C1.erase z1) x0 b_p1 := aag_nodiv_self hng_x0 hnx0_bp1 (fun t ht => by
          rcases Multiset.mem_add.mp ht with h | h
          · rcases Multiset.mem_cons.mp h with rfl | h; exact Or.inr hbp1_g.1; exact Or.inr (hLb_g t h).1
          · rw [hC1'_eq] at h; rcases Multiset.mem_cons.mp h with rfl | h
            · exact Or.inl rfl
            · exact Or.inr (hLc_g t (by rw [hLcM_sp]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_of_mem_erase h)))).1)
        refine solve_c4_4way_self hzB_g.2.1 hv3 hsL_lo hsL_hi hB_eq_zB hC_eq hBp_sp hCp_sp
          hB_sum hC_sum hpq_s hcards hBp_3 hCp_3 hdiff ?_ ?_
        · by_cases hlt : (z1 : ℤ) ≤ (zB : ℤ) + sL - 1
          · left; refine ⟨z1, Multiset.mem_cons_of_mem hz1_C1f, hlt, by rw [hC1'_eq]; exact Multiset.cons_ne_zero,
              Or.inr (Or.inr ⟨x0, b_p1, Multiset.mem_add.mpr (Or.inr (by rw [hC1'_eq]; exact Multiset.mem_cons_self _ _)),
                Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)), hnd_T1⟩)⟩
          · right; refine ⟨z1, Multiset.mem_cons_of_mem hz1_C1f, by clear * - hlt hz1_ne; omega, Multiset.cons_ne_zero,
              Or.inr (Or.inr ⟨x0, b_p1, Multiset.mem_add.mpr (Or.inr (by rw [hC1'_eq]; exact Multiset.mem_cons_self _ _)),
                Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)), hnd_T1⟩)⟩
        · right; refine ⟨w, Multiset.mem_cons_self _ _, hw_gt, Multiset.cons_ne_zero,
            Or.inl (Or.inl (by dsimp [B2]; exact Multiset.erase_cons_head w 0))⟩
    -- Now branch on v < zB vs zB < v!
    have hne_zv : zB ≠ v := fun h => hng_v (h ▸ hzB_g.1)
    rcases lt_or_gt_of_ne hne_zv with hzt | hvt
    · -- zB < v: run SWAPPED (C, B) at (v, zB)!
      have hL_sw : ((b_p1 ::ₘ 0 : Multiset ℕ).sum + minSum (LbM.sort (· ≤ ·)) (p - 3 - min (p - 3) LcM.card) : ℤ) -
          ((x0 ::ₘ 0 : Multiset ℕ).sum + maxSum (LcM.sort (· ≤ ·)) (min (p - 3) LcM.card) : ℤ) ≤ (v : ℤ) - 2 := by
        by_cases hge : p - 3 ≤ LcM.card
        · rw [Nat.min_eq_left hge, Nat.sub_self]; simp only [minSum, List.take_zero, List.sum_nil, Multiset.sum_cons, Multiset.sum_zero, add_zero]
          clear * - hbp1_g hzt hx0_3; omega
        · have hlt : LcM.card < p - 3 := by omega
          rw [Nat.min_eq_right (le_of_lt hlt)]
          have havg := gen_2pair_avg_L_hi hp4 hpq hCs hBs (by clear * - hcard_tot; omega) hlt
          simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at havg ⊢
          clear * - havg hbp1_g hcp2_le hzC_lt_v hvw hzt hx0_3; omega
      by_cases hU_sw : -((zB : ℤ) - 2) ≤ ((b_p1 ::ₘ 0 : Multiset ℕ).sum + maxSum (LbM.sort (· ≤ ·)) (p - 3 - (p - 3 - min (p - 3) LbM.card)) : ℤ) -
          ((x0 ::ₘ 0 : Multiset ℕ).sum + minSum (LcM.sort (· ≤ ·)) (p - 3 - min (p - 3) LbM.card) : ℤ)
      · have hnd0_sw : ¬ ((g : ℤ) ∣ (((b_p1 ::ₘ 0 : Multiset ℕ).sum : ℤ) - ((x0 ::ₘ 0 : Multiset ℕ).sum : ℤ))) := fun hd =>
          hnd0 (by have := dvd_neg.mpr hd; rwa [neg_sub] at this)
        have hndwv_sw : ¬ ((g : ℤ) ∣ ((((b_p1 ::ₘ 0 : Multiset ℕ).sum : ℤ) - ((x0 ::ₘ 0 : Multiset ℕ).sum : ℤ)) - ((v : ℤ) - (zB : ℤ)))) := fun hd =>
          hndwv (by have := dvd_neg.mpr hd; rwa [show -((((b_p1 ::ₘ 0 : Multiset ℕ).sum : ℤ) - ((x0 ::ₘ 0 : Multiset ℕ).sum : ℤ)) - ((v : ℤ) - (zB : ℤ))) =
            (((x0 ::ₘ 0 : Multiset ℕ).sum : ℤ) - ((b_p1 ::ₘ 0 : Multiset ℕ).sum : ℤ)) - ((zB : ℤ) - (v : ℤ)) by ring] at this)
        exact realizable2_swap_bc (aag_mod_g_2pair_run hg3 hzB_g.2.1 (le_of_lt hzt) hp4 hpq (Or.inl rfl)
          hC_eq hB_eq_zB hCp_eq hBp_eq hC_sum hB_sum hpq_s (by clear * - hBC_pq; omega)
          hCp_3 hBp_3 (fun y hy => ⟨(hLc_g y hy).1, le_trans (hLc_g y hy).2 (le_of_lt hzC_lt_v)⟩) hLb_g
          (by simp) (by simp) le_rfl
          (by have hp : ((b_p1 ::ₘ 0) + (x0 ::ₘ 0) + LbM + LcM : Multiset ℕ) = (x0 ::ₘ 0) + (b_p1 ::ₘ 0) + LcM + LbM := by abel
              exact hp ▸ hnd1)
          (by rw [Multiset.cons_swap]; exact le_rfl)
          (by have hp : ((w ::ₘ 0) + (c_p2 ::ₘ 0) + LbM + LcM : Multiset ℕ) = (c_p2 ::ₘ 0) + (w ::ₘ 0) + LcM + LbM := by abel
              exact hp ▸ hnd2)
          hnd0_sw hndwv_sw hL_sw hU_sw (hjump_vzB hzt (x0 ::ₘ 0) (b_p1 ::ₘ 0) LcM LbM hLc_g hLb_g hnd0_sw hndwv_sw))
      · -- U_sw failed! Split on LbM.card < p - 3 vs p - 3 ≤ LbM.card!
        by_cases hLb_lt : LbM.card < p - 3
        · rw [Nat.min_eq_right (le_of_lt hLb_lt), show p - 3 - (p - 3 - LbM.card) = LbM.card by omega] at hU_sw
          have hmxB : maxSum (LbM.sort (· ≤ ·)) LbM.card = LbM.sum := by
            have := minSum_add_maxSum_eq_sum (M := LbM) (a := 0) (Nat.zero_le _); simpa [minSum] using this
          rw [hmxB] at hU_sw; simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at hU_sw
          exact hclose_Lhi_lt hLb_lt (by clear * - hU_sw; omega)
        · -- p - 3 ≤ LbM.card -> U_sw(0) ≤ -(zB - 1) -> STAR_B_wv or BDY_C4 at (zB, v)!
          have hLb_ge : p - 3 ≤ LbM.card := by omega
          rw [Nat.min_eq_left hLb_ge, Nat.sub_self, Nat.sub_zero] at hU_sw
          simp only [minSum, List.take_zero, List.sum_nil, Multiset.sum_cons, Multiset.sum_zero, add_zero] at hU_sw
          set M_b := b_p1 + maxSum (LbM.sort (· ≤ ·)) (p - 3)
          have hg_Mb : g ∣ M_b := dvd_add hbp1_g.1 (by
            unfold maxSum; exact List.dvd_sum (fun x hx => (hLb_g x ((Multiset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_drop hx))).1))
          have hM_bd : zB + M_b ≤ x0 + 1 := by dsimp [M_b]; clear * - hU_sw; omega
          have hBg_c : p - 1 ≤ Bg.card := by
            rw [hBg_eq, hBgr_sp, Multiset.card_cons, Multiset.card_cons]; clear * - hLb_ge hp4; omega
          rcases list_split_maxSum (L := LbM.sort (· ≤ ·)) (k := p - 3) (by rw [Multiset.length_sort]; exact hLb_ge) with
            ⟨B_top, B_bot, hB_sp, hBt_c, hBt_s⟩
          have hLb_sp : LbM = B_top + B_bot := by rw [← Multiset.sort_eq LbM (· ≤ ·), hB_sp]
          have hsub_le : zB ::ₘ b_p1 ::ₘ B_top ≤ Bg := by
            rw [hBg_eq, hBgr_sp, hLb_sp]
            exact Multiset.cons_le_cons zB (Multiset.cons_le_cons b_p1 (Multiset.le_add_right _ _))
          have hsub_c : (zB ::ₘ b_p1 ::ₘ B_top).card = p - 1 := by
            rw [Multiset.card_cons, Multiset.card_cons, hBt_c]; clear * - hp4; omega
          have hms_Bg_le : minSum (Bg.sort (· ≤ ·)) (p - 1) ≤ zB + M_b := by
            have h1 := minSum_le_submultiset_sum0 hsub_le hsub_c
            rw [Multiset.sum_cons, Multiset.sum_cons, hBt_s] at h1; dsimp [M_b]; exact h1
          by_cases hle_v2 : zB + M_b ≤ v - 2
          · by_cases hok : Bg.card = p - 1 ∨ ∃ y ∈ Cg, ¬ x0 ∣ y
            · exact hstar_B_free hBg_c (le_trans hms_Bg_le hle_v2) hok
            · push Not at hok
              have hBg_ge_p : p ≤ Bg.card := by clear * - hBg_c hok; omega
              rcases hg_loc with hbp1_g | hcp2_g
              · -- b_p1 = g, ∀ y ∈ Cg, x0 ∣ y -> 2 * x0 < v! Erase g from Bg (leaving (x0, g) in T2)!
                have h2x0 : 2 * x0 < v := by
                  rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by clear * - hCg2; omega : 0 < Cg.card)) with ⟨y0, hy0⟩
                  have hy0_g := hCg_g y0 hy0
                  rcases hok.2 y0 hy0 with ⟨k, hk⟩
                  have hk2 : 2 ≤ k := by
                    by_contra hlt; have : k = 0 ∨ k = 1 := by omega
                    rcases this with rfl | rfl
                    · rw [mul_zero] at hk; clear * - hk hy0_g; omega
                    · rw [mul_one] at hk; exact hng_x0 (hk ▸ hy0_g.1)
                  have h1 : 2 * x0 ≤ y0 :=
                    calc 2 * x0 = x0 * 2 := mul_comm _ _
                      _ ≤ x0 * k := Nat.mul_le_mul_left x0 hk2
                      _ = y0 := hk.symm
                  have h2 := hzC_max y0 hy0; clear * - h1 h2 hzC_lt_v; omega
                set Bg1 := zB ::ₘ LbM
                have hBg_sp1 : Bg = (g ::ₘ 0) + Bg1 := by rw [hBg_eq, hBgr_sp, hbp1_g]; dsimp [Bg1]; simp only [← Multiset.singleton_add]; abel
                have hBg1_c : p - 1 ≤ Bg1.card := by
                  have := congrArg Multiset.card hBg_sp1; rw [Multiset.card_add, Multiset.card_cons, Multiset.card_zero] at this
                  clear * - this hBg_ge_p; omega
                have hBbot_ne : B_bot ≠ 0 := by
                  intro h0; have := congrArg Multiset.card (show Bg1 = zB ::ₘ (B_top + B_bot) by dsimp [Bg1]; rw [hLb_sp])
                  conv_rhs at this => rw [h0, add_zero, Multiset.card_cons, hBt_c]
                  clear * - this hBg1_c hp4; omega
                rcases Multiset.exists_mem_of_ne_zero hBbot_ne with ⟨x1, hx1_bot⟩
                have hx1_le : x1 ≤ zB := (hLb_g x1 (by rw [hLb_sp]; exact Multiset.mem_add.mpr (Or.inr hx1_bot))).2
                have hsub1_le : zB ::ₘ x1 ::ₘ B_top ≤ Bg1 := by
                  dsimp [Bg1]; rw [hLb_sp]; refine Multiset.cons_le_cons zB ?_
                  rw [← Multiset.cons_erase hx1_bot, Multiset.add_cons]
                  exact Multiset.cons_le_cons x1 (Multiset.le_add_right _ _)
                have hsub1_c : (zB ::ₘ x1 ::ₘ B_top).card = p - 1 := by
                  rw [Multiset.card_cons, Multiset.card_cons, hBt_c]; clear * - hp4; omega
                have hms1_le : minSum (Bg1.sort (· ≤ ·)) (p - 1) ≤ v - 2 := by
                  have h1 := minSum_le_submultiset_sum0 hsub1_le hsub1_c
                  rw [Multiset.sum_cons, Multiset.sum_cons, hBt_s] at h1
                  dsimp [M_b] at hM_bd; rw [hbp1_g] at hM_bd; clear * - h1 hM_bd hx1_le h2x0 hg3; omega
                have hms1_g : g ∣ minSum (Bg1.sort (· ≤ ·)) (p - 1) := by
                  unfold minSum; exact List.dvd_sum (fun x hx => (hBg_g x (by rw [hBg_sp1]; exact Multiset.mem_add.mpr (Or.inr ((Multiset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hx))))).1)
                have hms1_ne : (minSum (Bg1.sort (· ≤ ·)) (p - 1) : ℤ) ≠ (v : ℤ) - (w : ℤ) := fun heq => by
                  apply hng_x0
                  have h1 : (g : ℤ) ∣ ((v : ℤ) - (w : ℤ)) := heq ▸ Int.ofNat_dvd.mpr hms1_g
                  have h2 := dvd_sub hmod_vxw h1
                  rw [show ((v : ℤ) + (x0 : ℤ)) - (w : ℤ) - ((v : ℤ) - (w : ℤ)) = (x0 : ℤ) by ring] at h2
                  exact Int.ofNat_dvd.mp h2
                exact aag_star_b_self hw3 hv3 hp4 hpq (Or.inl rfl) hB_eq hC_eq hBg_sp1
                  hB_sum hC_sum hpq_s hBC_pq hBg_3 hCp_3 hBg1_c hms1_le hms1_ne (Or.inr ⟨x0, g,
                    Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)),
                    Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)),
                    aag_nodiv_self hng_x0 hnx0_g (fun t ht => by
                      rcases Multiset.mem_add.mp ht with h | h
                      · exact Or.inr (hBg_g t h).1
                      · rcases Multiset.mem_cons.mp h with rfl | h; exact Or.inl rfl; exact Or.inr (hCg_g t h).1)⟩)
              · rw [hcp2_g] at hcp2_Cg; exact absurd (hok.2 g hcp2_Cg) hnx0_g
          · -- zB + M_b ≥ v - 1 -> x0 - M_b = zB + sL with sL ∈ {-1, +1} -> BDY_C4 at (zB, v)!
            set sL : ℤ := (x0 : ℤ) - (M_b : ℤ) - (zB : ℤ)
            have hsL_lo : -1 ≤ sL := by dsimp [sL]; clear * - hM_bd; omega
            have hsL_hi : sL ≤ 1 := by dsimp [sL]; clear * - hle_v2 hx0_v; omega
            have hsL_ne0 : sL ≠ 0 := fun h0 => by
              apply hng_x0
              have hx0_eq : x0 = M_b + zB := by dsimp [sL] at h0; clear * - h0; omega
              rw [hx0_eq]; exact dvd_add hg_Mb hzB_g.1
            set B1 := b_p1 ::ₘ B_top; set B2 := w ::ₘ B_bot
            set C1 : Multiset ℕ := x0 ::ₘ 0; set C2 := Cg
            have hBp_sp : w ::ₘ Bgr = B1 + B2 := by rw [hBgr_sp, hLb_sp]; dsimp [B1, B2]; simp only [← Multiset.singleton_add]; abel
            have hCp_sp : x0 ::ₘ Cg = C1 + C2 := rfl
            have hdiff : (C1.sum : ℤ) - (B1.sum : ℤ) = (zB : ℤ) + sL := by
              dsimp [B1, C1, sL, M_b]; simp only [Multiset.sum_cons, Multiset.sum_singleton, hBt_s]; omega
            have hcards : (B1.card + C1.card + 1 = p ∧ B2.card + C2.card + 1 = q) ∨
                (B1.card + C1.card + 1 = q ∧ B2.card + C2.card + 1 = p) := by
              left
              have h1 : B1.card + C1.card + 1 = p := by
                dsimp [B1, C1]; simp only [Multiset.card_cons, Multiset.card_singleton, hBt_c]; clear * - hp4; omega
              have htot : B1.card + C1.card + 1 + (B2.card + C2.card + 1) = p + q := by
                have hb := congrArg Multiset.card (show B = zB ::ₘ (B1 + B2) by rw [hB_eq_zB, hBp_sp])
                have hc := congrArg Multiset.card (show C = v ::ₘ (C1 + C2) by rw [hC_eq, hCp_sp])
                simp only [Multiset.card_cons, Multiset.card_add] at hb hc ⊢; clear * - hb hc hBC_pq; omega
              exact ⟨h1, by clear * - h1 htot; omega⟩
            refine solve_c4_4way_self hzB_g.2.1 hv3 hsL_lo hsL_hi hB_eq_zB hC_eq hBp_sp hCp_sp
              hB_sum hC_sum hpq_s hcards hBp_3 hCp_3 hdiff ?_ ?_
            · right; refine ⟨x0, Multiset.mem_cons_self _ _, ?_, Multiset.cons_ne_zero,
                Or.inl (Or.inl (by dsimp [C1]; exact Multiset.erase_cons_head x0 0))⟩
              have hB1s : 3 ≤ B1.sum := by dsimp [B1]; rw [Multiset.sum_cons]; have := (hBg_g b_p1 (Multiset.mem_of_mem_erase (show b_p1 ∈ Bg.erase zB from hbp1_Bgr))).2.1; omega
              dsimp [C1] at hdiff; simp only [Multiset.sum_singleton] at hdiff
              clear * - hdiff hB1s; omega
            · by_cases hbot0 : B_bot = 0
              · -- B2 = {w} singleton star! Show w ≥ v + sL + 1!
                have hCg_ge6 : 6 ≤ C2.sum := by
                  have h1 := multiset_sum_ge_mul_card_comm (m := C2) (fun y hy => (hCg_g y hy).2.1)
                  clear * - h1 hCg2; omega
                have hBg_eq_sum : Bg.sum = zB + M_b := by
                  have := congrArg Multiset.sum (show Bg = zB ::ₘ b_p1 ::ₘ (B_top + B_bot) by rw [hBg_eq, hBgr_sp, hLb_sp])
                  rw [hbot0, add_zero, Multiset.sum_cons, Multiset.sum_cons, hBt_s] at this
                  dsimp [M_b]; clear * - this; omega
                right; refine ⟨w, Multiset.mem_cons_self _ _, ?_, Multiset.card_pos.mp (by clear * - hCg2; omega : 0 < C2.card),
                  Or.inl (Or.inl (by dsimp [B2]; rw [hbot0]; exact Multiset.erase_cons_head w 0))⟩
                clear * - hB_sum_eq hBg_eq_sum hCg_ge6 hM_bd hsL_hi; omega
              · -- B_bot ≠ 0: pick y2 ∈ B_bot! Since M_b ≥ 6, y2 ≤ v + sL - 1 ALWAYS!
                rcases Multiset.exists_mem_of_ne_zero hbot0 with ⟨y2, hy2_bot⟩
                have hy2_le : y2 ≤ zB := (hLb_g y2 (by rw [hLb_sp]; exact Multiset.mem_add.mpr (Or.inr hy2_bot))).2
                have hMb_ge6 : 6 ≤ M_b := by
                  have h1 := (hBg_g b_p1 (Multiset.mem_of_mem_erase (show b_p1 ∈ Bg.erase zB from hbp1_Bgr))).2.1
                  have hBt_ne : B_top ≠ 0 := Multiset.card_pos.mp (by clear * - hBt_c hp4; omega)
                  rcases Multiset.exists_mem_of_ne_zero hBt_ne with ⟨x_t, hx_t⟩
                  have hxt_Bgr : x_t ∈ Bgr := by rw [hBgr_sp, hLb_sp]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hx_t))
                  have h2 := (hBg_g x_t (Multiset.mem_of_mem_erase (show x_t ∈ Bg.erase zB from hxt_Bgr))).2.1
                  have h3 := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) x_t hx_t
                  rw [hBt_s] at h3; dsimp [M_b]; clear * - h1 h2 h3; omega
                have hB2'_eq : B2.erase y2 = w ::ₘ B_bot.erase y2 := by
                  dsimp [B2]; rw [show w ::ₘ B_bot = (w ::ₘ 0) + B_bot by simp, Multiset.erase_add_right_pos _ hy2_bot]; simp
                left; refine ⟨y2, Multiset.mem_cons_of_mem hy2_bot, by dsimp [sL] at *; clear * - hy2_le hzt hM_bd hMb_ge6 hx0_v hsL_lo; omega,
                  by rw [hB2'_eq]; exact Multiset.cons_ne_zero, Or.inr (Or.inr ⟨w, c_p2,
                    Multiset.mem_add.mpr (Or.inl (by rw [hB2'_eq]; exact Multiset.mem_cons_self _ _)),
                    Multiset.mem_add.mpr (Or.inr hcp2_Cg),
                    aag_nodiv_self hng_w (hnw_Cg c_p2 hcp2_Cg) (fun t ht => by
                      rcases Multiset.mem_add.mp ht with h | h
                      · rw [hB2'_eq] at h; rcases Multiset.mem_cons.mp h with rfl | h
                        · exact Or.inl rfl
                        · exact Or.inr (hLb_g t (by rw [hLb_sp]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_of_mem_erase h)))).1
                      · exact Or.inr (hCg_g t h).1)⟩)⟩
    · -- v < zB: hguard forces b_p1 = g! Run UNSWAPPED (B, C) at (zB, v)!
      have hbp1_eq_g : b_p1 = g := hguard.resolve_right (by omega)
      have hU_lo : -((v : ℤ) - 2) ≤ ((x0 ::ₘ 0 : Multiset ℕ).sum + maxSum (LcM.sort (· ≤ ·)) (p - 3 - (p - 3 - min (p - 3) LcM.card)) : ℤ) -
          ((b_p1 ::ₘ 0 : Multiset ℕ).sum + minSum (LbM.sort (· ≤ ·)) (p - 3 - min (p - 3) LcM.card) : ℤ) := by
        have hLcM_c : 1 ≤ LcM.card := by
          have := congrArg Multiset.card hCg_sp; rw [Multiset.card_cons] at this; clear * - this hCg2; omega
        rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hLcM_c) with ⟨y0, hy0⟩
        have hy0_ge_g : g ≤ y0 := Nat.le_of_dvd (by have := (hCg_g y0 (by rw [hCg_sp]; exact Multiset.mem_cons_of_mem hy0)).2.1; omega) (hLc_g y0 hy0).1
        by_cases hge : p - 3 ≤ LcM.card
        · rw [Nat.min_eq_left hge, Nat.sub_self, Nat.sub_zero]
          simp only [minSum, List.take_zero, List.sum_nil, Multiset.sum_cons, Multiset.sum_zero, add_zero]
          have hmx_ge : g ≤ maxSum (LcM.sort (· ≤ ·)) (p - 3) :=
            le_trans hy0_ge_g (le_trans (le_maxSum_one_of_mem hy0) (maxSum_mono _ (by clear * - hp4; omega)))
          rw [hbp1_eq_g]; clear * - hmx_ge hx0_3 hv4; omega
        · have hlt : LcM.card < p - 3 := by omega
          rw [Nat.min_eq_right (le_of_lt hlt), show p - 3 - (p - 3 - LcM.card) = LcM.card by omega]
          have havg := gen_2pair_avg_U_lo hp4 hpq hBs hCs hcard_tot hlt
          have hLc_s : g ≤ LcM.sum := le_trans hy0_ge_g (Multiset.single_le_sum (fun _ _ => Nat.zero_le _) y0 hy0)
          simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at havg ⊢
          rw [hbp1_eq_g] at havg ⊢; clear * - havg hLc_s hvt hx0_3 hvw hcp2_le hzC_lt_v hv4; omega
      by_cases hL_hi : ((x0 ::ₘ 0 : Multiset ℕ).sum + minSum (LcM.sort (· ≤ ·)) (p - 3 - min (p - 3) LbM.card) : ℤ) -
          ((b_p1 ::ₘ 0 : Multiset ℕ).sum + maxSum (LbM.sort (· ≤ ·)) (min (p - 3) LbM.card) : ℤ) ≤ (zB : ℤ) - 2
      · exact aag_mod_g_2pair_run hg3 hv3 (le_of_lt hvt) hp4 hpq (Or.inl rfl) hB_eq_zB hC_eq
          hBp_eq hCp_eq hB_sum hC_sum hpq_s hBC_pq hBp_3 hCp_3 hLb_g
          (fun y hy => ⟨(hLc_g y hy).1, le_trans (hLc_g y hy).2 (le_of_lt hzC_lt_v)⟩)
          (by simp) (by simp) (by rw [Multiset.cons_swap]; exact le_rfl) hnd1 le_rfl hnd2 hnd0 hndwv hL_hi hU_lo
          (hjump_zBv hvt (b_p1 ::ₘ 0) (x0 ::ₘ 0) LbM LcM hLb_g hLc_g)
      · have hLb_lt : LbM.card < p - 3 := by
          by_contra hge; rw [Nat.min_eq_left (by omega), Nat.sub_self] at hL_hi
          simp only [minSum, List.take_zero, List.sum_nil, Multiset.sum_cons, Multiset.sum_zero, add_zero] at hL_hi
          exact hL_hi (by clear * - hx0_v hvt hg3 hbp1_eq_g; omega)
        rw [Nat.min_eq_right (le_of_lt hLb_lt)] at hL_hi
        have hmxB : maxSum (LbM.sort (· ≤ ·)) LbM.card = LbM.sum := by
          have := minSum_add_maxSum_eq_sum (M := LbM) (a := 0) (Nat.zero_le _); simpa [minSum] using this
        rw [hmxB] at hL_hi; simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at hL_hi
        exact hclose_Lhi_lt hLb_lt (by clear * - hL_hi; omega)
  -- Dispatch on g ∈ Bgr vs (g ∈ Cg, g ∉ Bgr)!
  by_cases hg_Bgr : g ∈ Bgr
  · rcases multiset_min_exists (Multiset.card_pos.mp (by clear * - hCg2; omega : 0 < Cg.card)) with ⟨uC, huC_Cg, _⟩
    exact hrun_cross g uC (Bgr.erase g) (Cg.erase uC) (Multiset.cons_erase hg_Bgr).symm
      (Multiset.cons_erase huC_Cg).symm hnx0_g (Or.inl rfl) (Or.inl rfl)
  · -- g ∉ Bgr -> g ∈ Cg AND every x ∈ Bg is ≥ 2 * g (in particular zB ≥ 2 * g)!
    have hg_not_Bg : g ∉ Bg := fun hB => by
      by_cases heq : zB = g
      · rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by clear * - hBgr2; omega : 0 < Bgr.card)) with ⟨x0', hx0'⟩
        have hx0'_g := hBgr_g' x0' hx0'
        have hx0'_3 : 3 ≤ x0' := (hBg_g x0' (Multiset.mem_of_mem_erase (show x0' ∈ Bg.erase zB from hx0'))).2.1
        have h1 : x0' = g := le_antisymm (heq ▸ hx0'_g.2) (Nat.le_of_dvd (by clear * - hx0'_3; omega) hx0'_g.1)
        exact hg_Bgr (h1 ▸ hx0')
      · exact hg_Bgr ((Multiset.mem_erase_of_ne (Ne.symm heq)).mpr hB)
    have hg_Cg : g ∈ Cg := (Multiset.mem_add.mp hg_in).resolve_left hg_not_Bg
    have hBg_2g : ∀ x ∈ Bg, 2 * g ≤ x := fun x hx => by
      have hx_g := hBg_g x hx
      have hne : x ≠ g := fun h => hg_not_Bg (h ▸ hx)
      have hge := Nat.le_of_dvd (by clear * - hx_g; omega) hx_g.1
      have h1 := Nat.le_of_dvd (by clear * - hge hne; omega) (Nat.dvd_sub hx_g.1 (dvd_refl g))
      clear * - h1 hge hne; omega
    have hzB_2g : 2 * g ≤ zB := hBg_2g zB hzB_Bg
    by_cases hCg3 : 3 ≤ Cg.card
    · -- Cg.card ≥ 3: ONE-SHOT (w, zC) with p1 = ([], [x0, g]), p2 = ([], [v, uC]), LbM = Bg, LcM = (Cgr.erase g).erase uC!
      have hg_Cgr : g ∈ Cgr := by
        by_cases heq : zC = g
        · have hCgr_ne : Cgr ≠ 0 := Multiset.card_pos.mp (by have := congrArg Multiset.card hCg_eq; rw [Multiset.card_cons] at this; clear * - this hCg3; omega)
          rcases Multiset.exists_mem_of_ne_zero hCgr_ne with ⟨y0, hy0⟩
          have hy0_g := hCgr_g' y0 hy0
          have h1 : y0 = g := le_antisymm (heq ▸ hy0_g.2) (Nat.le_of_dvd (by have := (hCg_g y0 (Multiset.mem_of_mem_erase (show y0 ∈ Cg.erase zC from hy0))).2.1; omega) hy0_g.1)
          rwa [← h1]
        · exact (Multiset.mem_erase_of_ne (Ne.symm heq)).mpr hg_Cg
      set Cgr1 := Cgr.erase g
      have hCgr_eq1 : Cgr = g ::ₘ Cgr1 := (Multiset.cons_erase hg_Cgr).symm
      have hCgr1_c : 1 ≤ Cgr1.card := by
        have h1 := congrArg Multiset.card hCg_eq; have h2 := congrArg Multiset.card hCgr_eq1
        rw [Multiset.card_cons] at h1 h2; clear * - h1 h2 hCg3; omega
      rcases multiset_min_exists (Multiset.card_pos.mp hCgr1_c) with ⟨uC, huC_Cgr1, _⟩
      set Cgr2 := Cgr1.erase uC
      have hCgr1_eq : Cgr1 = uC ::ₘ Cgr2 := (Multiset.cons_erase huC_Cgr1).symm
      have huC_Cg : uC ∈ Cg := Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase huC_Cgr1)
      have huC_g : g ∣ uC ∧ uC ≤ zC := hCgr_g' uC (Multiset.mem_of_mem_erase huC_Cgr1)
      have huC_ge_g : g ≤ uC := Nat.le_of_dvd (by have := (hCg_g uC huC_Cg).2.1; omega) huC_g.1
      have hCgr2_g' : ∀ y ∈ Cgr2, g ∣ y ∧ y ≤ zC := fun y hy => hCgr_g' y (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hy))
      have hBp_w : Bg = 0 + 0 + Bg := by simp
      have hCp_w : v ::ₘ x0 ::ₘ Cgr = (x0 ::ₘ g ::ₘ 0) + (v ::ₘ uC ::ₘ 0) + Cgr2 := by
        rw [hCgr_eq1, hCgr1_eq]; simp only [← Multiset.singleton_add]; abel
      have hcard_w : Bg.card + Cgr2.card + 6 = p + q := by
        have hb := congrArg Multiset.card hB_eq; have hc := congrArg Multiset.card (show C = zC ::ₘ ((x0 ::ₘ g ::ₘ 0) + (v ::ₘ uC ::ₘ 0) + Cgr2) by rw [hC_eq_zC, hCp_w])
        simp only [Multiset.card_cons, Multiset.card_add, Multiset.card_zero] at hb hc; clear * - hb hc hBC_pq; omega
      have hBs_w : w + (0 : Multiset ℕ).sum + (0 : Multiset ℕ).sum + Bg.sum = d := by
        have := congrArg Multiset.sum hB_eq; rw [hB_sum, Multiset.sum_cons] at this; simp only [Multiset.sum_zero, add_zero]; exact this.symm
      have hCs_w : zC + (x0 ::ₘ g ::ₘ 0 : Multiset ℕ).sum + (v ::ₘ uC ::ₘ 0 : Multiset ℕ).sum + Cgr2.sum = d := by
        have := congrArg Multiset.sum (show C = zC ::ₘ ((x0 ::ₘ g ::ₘ 0) + (v ::ₘ uC ::ₘ 0) + Cgr2) by rw [hC_eq_zC, hCp_w])
        rw [hC_sum, Multiset.sum_cons, Multiset.sum_add, Multiset.sum_add] at this; clear * - this; omega
      have hL_w : ((x0 ::ₘ g ::ₘ 0 : Multiset ℕ).sum + minSum (Cgr2.sort (· ≤ ·)) (p - 3 - min (p - 3) Bg.card) : ℤ) -
          ((0 : Multiset ℕ).sum + maxSum (Bg.sort (· ≤ ·)) (min (p - 3) Bg.card) : ℤ) ≤ (w : ℤ) - 2 := by
        by_cases hge : p - 3 ≤ Bg.card
        · rw [Nat.min_eq_left hge, Nat.sub_self]; simp only [minSum, List.take_zero, List.sum_nil, Multiset.sum_cons, Multiset.sum_zero, add_zero]
          have hmx_zB : zB ≤ maxSum (Bg.sort (· ≤ ·)) (p - 3) :=
            le_trans (le_maxSum_one_of_mem hzB_Bg) (maxSum_mono _ (by clear * - hp4; omega))
          clear * - hmx_zB hzB_2g hx0_v hvw hg3; omega
        · have hlt : Bg.card < p - 3 := by omega
          rw [Nat.min_eq_right (le_of_lt hlt)]
          have havg := gen_2pair_avg_L_hi hp4 hpq hBs_w hCs_w hcard_w hlt
          have hBg_s : 9 ≤ Bg.sum := by
            have h1 := multiset_sum_ge_mul_card_comm (fun x hx => (hBg_g x hx).2.1); clear * - h1 hBg3; omega
          simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at havg ⊢
          clear * - havg hBg_s hx0_v huC_ge_g hzC_g; omega
      have hU_w : -((zC : ℤ) - 2) ≤ ((x0 ::ₘ g ::ₘ 0 : Multiset ℕ).sum + maxSum (Cgr2.sort (· ≤ ·)) (p - 3 - (p - 3 - min (p - 3) Cgr2.card)) : ℤ) -
          ((0 : Multiset ℕ).sum + minSum (Bg.sort (· ≤ ·)) (p - 3 - min (p - 3) Cgr2.card) : ℤ) := by
        by_cases hge : p - 3 ≤ Cgr2.card
        · rw [Nat.min_eq_left hge, Nat.sub_self, Nat.sub_zero]
          simp only [minSum, List.take_zero, List.sum_nil, Multiset.sum_cons, Multiset.sum_zero, add_zero]
          clear * - hx0_3 hg3 hzC_g; omega
        · have hlt : Cgr2.card < p - 3 := by omega
          rw [Nat.min_eq_right (le_of_lt hlt), show p - 3 - (p - 3 - Cgr2.card) = Cgr2.card by omega]
          have havg := gen_2pair_avg_U_lo hp4 hpq hBs_w hCs_w hcard_w hlt
          simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at havg ⊢
          clear * - havg hvw hx0_3 hg3 huC_g hzC_g; omega
      have hnd1_w : NoDivIn (0 + (x0 ::ₘ g ::ₘ 0) + Bg + Cgr2) x0 g :=
        aag_nodiv_self hng_x0 hnx0_g (fun t ht => by
          rcases Multiset.mem_add.mp ht with h1 | h2
          · rcases Multiset.mem_add.mp h1 with h11 | h12
            · rw [zero_add] at h11; rcases Multiset.mem_cons.mp h11 with rfl | h11'
              · exact Or.inl rfl
              · rw [Multiset.mem_singleton.mp h11']; exact Or.inr (dvd_refl g)
            · exact Or.inr (hBg_g t h12).1
          · exact Or.inr (hCgr2_g' t h2).1)
      have hnd2_w : NoDivIn (0 + (v ::ₘ uC ::ₘ 0) + Bg + Cgr2) v uC :=
        aag_nodiv_self hng_v (hnv_Cg uC huC_Cg) (fun t ht => by
          rcases Multiset.mem_add.mp ht with h1 | h2
          · rcases Multiset.mem_add.mp h1 with h11 | h12
            · rw [zero_add] at h11; rcases Multiset.mem_cons.mp h11 with rfl | h11'
              · exact Or.inl rfl
              · rw [Multiset.mem_singleton.mp h11']; exact Or.inr huC_g.1
            · exact Or.inr (hBg_g t h12).1
          · exact Or.inr (hCgr2_g' t h2).1)
      have hnd0_w : ¬ ((g : ℤ) ∣ (((x0 ::ₘ g ::ₘ 0 : Multiset ℕ).sum : ℤ) - ((0 : Multiset ℕ).sum : ℤ))) := by
        simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero, Nat.cast_zero, sub_zero, Nat.cast_add]
        intro hd; exact hng_x0 (Int.ofNat_dvd.mp ((dvd_add_left (dvd_refl (g : ℤ))).mp hd))
      have hndwv_w : ¬ ((g : ℤ) ∣ ((((x0 ::ₘ g ::ₘ 0 : Multiset ℕ).sum : ℤ) - ((0 : Multiset ℕ).sum : ℤ)) - ((w : ℤ) - (zC : ℤ)))) := by
        simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero, Nat.cast_zero, sub_zero, Nat.cast_add]
        intro hd; apply hng_v
        have h2 : ((v : ℤ) + (x0 : ℤ)) - (w : ℤ) - (((x0 : ℤ) + (g : ℤ)) - ((w : ℤ) - (zC : ℤ)) - ((g : ℤ) + (zC : ℤ))) = (v : ℤ) := by ring
        have h3 := dvd_sub hmod_vxw (dvd_sub hd (dvd_add (dvd_refl (g : ℤ)) (Int.ofNat_dvd.mpr hzC_g.1)))
        rw [h2] at h3; exact Int.ofNat_dvd.mp h3
      exact aag_mod_g_2pair_run hg3 hzC_g.2.1 (by clear * - hzC_w2; omega) hp4 hpq (Or.inl rfl) hB_eq hC_eq_zC
        hBp_w hCp_w hB_sum hC_sum hpq_s hBC_pq hBg_3 hCp_zC_3 hBg_g' hCgr2_g' (by simp) (by simp)
        le_rfl (by simpa using hnd1_w) le_rfl (by simpa using hnd2_w) hnd0_w hndwv_w hL_w hU_w
        (aag_jump_wzC hg3 hzC_w2 hzC_g.1 hBg_g' hCgr2_g')
    · -- Cg.card = 2! So Cg = g ::ₘ Cg1 (Cg1.card = 1), Bgr.card ≥ p - 2, LbM = Bgr.erase uB has card ≥ p - 3!
      have hCg_eq2 : Cg.card = 2 := by clear * - hCg2 hCg3; omega
      set Cg1 := Cg.erase g
      have hCg_eq1 : Cg = g ::ₘ Cg1 := (Multiset.cons_erase hg_Cg).symm
      have hCg1_c : Cg1.card = 1 := by
        have := congrArg Multiset.card hCg_eq1; rw [Multiset.card_cons, hCg_eq2] at this; clear * - this; omega
      rcases multiset_min_exists (Multiset.card_pos.mp (by clear * - hBgr2; omega : 0 < Bgr.card)) with ⟨uB, huB_Bgr, huB_min⟩
      set Bgr1 := Bgr.erase uB
      have hBgr_eq1 : Bgr = uB ::ₘ Bgr1 := (Multiset.cons_erase huB_Bgr).symm
      have huB_g := hBgr_g' uB huB_Bgr
      have hBgr1_g' : ∀ x ∈ Bgr1, g ∣ x ∧ x ≤ zB := fun x hx => hBgr_g' x (Multiset.mem_of_mem_erase hx)
      have hCg1_g' : ∀ y ∈ Cg1, g ∣ y ∧ y ≤ zC := fun y hy =>
        ⟨(hCg_g y (Multiset.mem_of_mem_erase hy)).1, hzC_max y (Multiset.mem_of_mem_erase hy)⟩
      have hBgr1_ge : p - 3 ≤ Bgr1.card := by
        have h1 := congrArg Multiset.card hBgr_eq1; rw [Multiset.card_cons] at h1
        clear * - h1 hcard_gr hCg_eq2 hp4 hpq; omega
      -- Candidate 1: p1 = ([], [x0, g]), p2 = ([w, uB], []), LbM = Bgr1, LcM = Cg1!
      have hBp_c1 : w ::ₘ Bgr = 0 + (w ::ₘ uB ::ₘ 0) + Bgr1 := by rw [hBgr_eq1]; simp only [← Multiset.singleton_add]; abel
      have hCp_c1 : x0 ::ₘ Cg = (x0 ::ₘ g ::ₘ 0) + 0 + Cg1 := by rw [hCg_eq1]; simp only [← Multiset.singleton_add]; abel
      have hcard_c1 : Bgr1.card + Cg1.card + 6 = p + q := by
        have h1 := congrArg Multiset.card hBgr_eq1; rw [Multiset.card_cons] at h1; clear * - h1 hCg1_c hCg_eq2 hcard_gr; omega
      have hBs_c1 : zB + (0 : Multiset ℕ).sum + (w ::ₘ uB ::ₘ 0 : Multiset ℕ).sum + Bgr1.sum = d := by
        have := congrArg Multiset.sum (show B = zB ::ₘ (0 + (w ::ₘ uB ::ₘ 0) + Bgr1) by rw [hB_eq_zB, hBp_c1])
        rw [hB_sum, Multiset.sum_cons, Multiset.sum_add, Multiset.sum_add] at this; clear * - this; omega
      have hCs_c1 : v + (x0 ::ₘ g ::ₘ 0 : Multiset ℕ).sum + (0 : Multiset ℕ).sum + Cg1.sum = d := by
        have := congrArg Multiset.sum (show C = v ::ₘ ((x0 ::ₘ g ::ₘ 0) + 0 + Cg1) by rw [hC_eq, hCp_c1])
        rw [hC_sum, Multiset.sum_cons, Multiset.sum_add, Multiset.sum_add] at this; clear * - this; omega
      have hnd1_c1 : NoDivIn (0 + (x0 ::ₘ g ::ₘ 0) + Bgr1 + Cg1) x0 g :=
        aag_nodiv_self hng_x0 hnx0_g (fun t ht => by
          rcases Multiset.mem_add.mp ht with h1 | h2
          · rcases Multiset.mem_add.mp h1 with h11 | h12
            · rw [zero_add] at h11; rcases Multiset.mem_cons.mp h11 with rfl | h11'
              · exact Or.inl rfl
              · rw [Multiset.mem_singleton.mp h11']; exact Or.inr (dvd_refl g)
            · exact Or.inr (hBgr1_g' t h12).1
          · exact Or.inr (hCg1_g' t h2).1)
      have hnd2_c1 : NoDivIn ((w ::ₘ uB ::ₘ 0) + 0 + Bgr1 + Cg1) w uB :=
        aag_nodiv_self hng_w (hnw_Bgr uB huB_Bgr) (fun t ht => by
          rcases Multiset.mem_add.mp ht with h1 | h2
          · rcases Multiset.mem_add.mp h1 with h11 | h12
            · rw [add_zero] at h11; rcases Multiset.mem_cons.mp h11 with rfl | h11'
              · exact Or.inl rfl
              · rw [Multiset.mem_singleton.mp h11']; exact Or.inr huB_g.1
            · exact Or.inr (hBgr1_g' t h12).1
          · exact Or.inr (hCg1_g' t h2).1)
      have hnd0_c1 : ¬ ((g : ℤ) ∣ (((x0 ::ₘ g ::ₘ 0 : Multiset ℕ).sum : ℤ) - ((0 : Multiset ℕ).sum : ℤ))) := by
        simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero, Nat.cast_zero, sub_zero, Nat.cast_add]
        intro hd; exact hng_x0 (Int.ofNat_dvd.mp ((dvd_add_left (dvd_refl (g : ℤ))).mp hd))
      have hndwv_c1 : ¬ ((g : ℤ) ∣ ((((x0 ::ₘ g ::ₘ 0 : Multiset ℕ).sum : ℤ) - ((0 : Multiset ℕ).sum : ℤ)) - ((zB : ℤ) - (v : ℤ)))) := by
        simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero, Nat.cast_zero, sub_zero, Nat.cast_add]
        intro hd; apply hnd_wv_x0
        have h1 := dvd_sub hd (dvd_refl (g : ℤ))
        rwa [show ((x0 : ℤ) + (g : ℤ)) - ((zB : ℤ) - (v : ℤ)) - (g : ℤ) = (x0 : ℤ) - ((zB : ℤ) - (v : ℤ)) by ring] at h1
      have hne_zv : zB ≠ v := fun h => hng_v (h ▸ hzB_g.1)
      rcases lt_or_gt_of_ne hne_zv with hzt | hvt
      · -- zB < v: try Candidate 1 on SWAPPED (C, B) at (v, zB)!
        have hL_sw1 : ((0 : Multiset ℕ).sum + minSum (Bgr1.sort (· ≤ ·)) (p - 3 - min (p - 3) Cg1.card) : ℤ) -
            ((x0 ::ₘ g ::ₘ 0 : Multiset ℕ).sum + maxSum (Cg1.sort (· ≤ ·)) (min (p - 3) Cg1.card) : ℤ) ≤ (v : ℤ) - 2 := by
          by_cases hge : p - 3 ≤ Cg1.card
          · rw [Nat.min_eq_left hge, Nat.sub_self]; simp only [minSum, List.take_zero, List.sum_nil, Multiset.sum_zero]
            clear * - hv4; omega
          · have hlt : Cg1.card < p - 3 := by omega
            rw [Nat.min_eq_right (le_of_lt hlt)]
            have havg := gen_2pair_avg_L_hi hp4 hpq hCs_c1 hBs_c1 (by clear * - hcard_c1; omega) hlt
            simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at havg ⊢
            clear * - havg hvw hzt hx0_3 hg3 hv4; omega
        by_cases hU_sw1 : -((zB : ℤ) - 2) ≤ ((0 : Multiset ℕ).sum + maxSum (Bgr1.sort (· ≤ ·)) (p - 3 - (p - 3 - min (p - 3) Bgr1.card)) : ℤ) -
            ((x0 ::ₘ g ::ₘ 0 : Multiset ℕ).sum + minSum (Cg1.sort (· ≤ ·)) (p - 3 - min (p - 3) Bgr1.card) : ℤ)
        · have hnd0_sw : ¬ ((g : ℤ) ∣ (((0 : Multiset ℕ).sum : ℤ) - ((x0 ::ₘ g ::ₘ 0 : Multiset ℕ).sum : ℤ))) := fun hd =>
            hnd0_c1 (by have := dvd_neg.mpr hd; rwa [neg_sub] at this)
          have hndwv_sw : ¬ ((g : ℤ) ∣ ((((0 : Multiset ℕ).sum : ℤ) - ((x0 ::ₘ g ::ₘ 0 : Multiset ℕ).sum : ℤ)) - ((v : ℤ) - (zB : ℤ)))) := fun hd =>
            hndwv_c1 (by have := dvd_neg.mpr hd; rwa [show -((((0 : Multiset ℕ).sum : ℤ) - ((x0 ::ₘ g ::ₘ 0 : Multiset ℕ).sum : ℤ)) - ((v : ℤ) - (zB : ℤ))) =
              (((x0 ::ₘ g ::ₘ 0 : Multiset ℕ).sum : ℤ) - ((0 : Multiset ℕ).sum : ℤ)) - ((zB : ℤ) - (v : ℤ)) by ring] at this)
          exact realizable2_swap_bc (aag_mod_g_2pair_run hg3 hzB_g.2.1 (le_of_lt hzt) hp4 hpq (Or.inl rfl)
            hC_eq hB_eq_zB hCp_c1 hBp_c1 hC_sum hB_sum hpq_s (by clear * - hBC_pq; omega)
            hCp_3 hBp_3 (fun y hy => ⟨(hCg1_g' y hy).1, le_trans (hCg1_g' y hy).2 (le_of_lt hzC_lt_v)⟩) hBgr1_g'
            (by simp) (by simp) le_rfl
            (by have hp : ((0 : Multiset ℕ) + (x0 ::ₘ g ::ₘ 0) + Bgr1 + Cg1) = (x0 ::ₘ g ::ₘ 0) + 0 + Cg1 + Bgr1 := by abel
                exact hp ▸ hnd1_c1)
            le_rfl
            (by have hp : ((w ::ₘ uB ::ₘ 0) + (0 : Multiset ℕ) + Bgr1 + Cg1) = 0 + (w ::ₘ uB ::ₘ 0) + Cg1 + Bgr1 := by abel
                exact hp ▸ hnd2_c1)
            hnd0_sw hndwv_sw hL_sw1 hU_sw1 (hjump_vzB hzt (x0 ::ₘ g ::ₘ 0) 0 Cg1 Bgr1 hCg1_g' hBgr1_g' hnd0_sw hndwv_sw))
        · -- U_sw1(0) ≤ -(zB - 1) -> ¬ x0 ∣ uB -> hrun_cross uB g Bgr1 Cg1!
          rw [Nat.min_eq_left hBgr1_ge, Nat.sub_self, Nat.sub_zero] at hU_sw1
          simp only [minSum, List.take_zero, List.sum_nil, Multiset.sum_cons, Multiset.sum_zero, add_zero] at hU_sw1
          have hnx0_uB : ¬ x0 ∣ uB := fun hd => by
            have h2x0 : 2 * x0 ≤ uB := by
              rcases hd with ⟨k, hk⟩
              have hk2 : 2 ≤ k := by
                by_contra hlt; have : k = 0 ∨ k = 1 := by omega
                rcases this with rfl | rfl
                · rw [mul_zero] at hk; have := (hBg_g uB (Multiset.mem_of_mem_erase (show uB ∈ Bg.erase zB from huB_Bgr))).2.1; omega
                · rw [mul_one] at hk; exact hng_x0 (hk ▸ huB_g.1)
              calc 2 * x0 = x0 * 2 := mul_comm _ _
                _ ≤ x0 * k := Nat.mul_le_mul_left x0 hk2
                _ = uB := hk.symm
            have hmx_uB : uB ≤ maxSum (Bgr1.sort (· ≤ ·)) (p - 3) := by
              rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by clear * - hBgr1_ge hp4; omega : 0 < Bgr1.card)) with ⟨x1, hx1⟩
              exact le_trans (huB_min x1 (Multiset.mem_of_mem_erase (show x1 ∈ Bgr.erase uB from hx1)))
                (le_trans (le_maxSum_one_of_mem hx1) (maxSum_mono _ (by clear * - hp4; omega)))
            clear * - hU_sw1 hmx_uB h2x0 hx0_3 hzB_ge; omega
          exact hrun_cross uB g Bgr1 Cg1 hBgr_eq1 hCg_eq1 hnx0_uB (Or.inr rfl) (Or.inr hzt)
      · -- v < zB: Candidate 1 closes UNCONDITIONALLY on UNSWAPPED (B, C) at (zB, v)!
        have hL_c1 : ((x0 ::ₘ g ::ₘ 0 : Multiset ℕ).sum + minSum (Cg1.sort (· ≤ ·)) (p - 3 - min (p - 3) Bgr1.card) : ℤ) -
            ((0 : Multiset ℕ).sum + maxSum (Bgr1.sort (· ≤ ·)) (min (p - 3) Bgr1.card) : ℤ) ≤ (zB : ℤ) - 2 := by
          rw [Nat.min_eq_left hBgr1_ge, Nat.sub_self]
          simp only [minSum, List.take_zero, List.sum_nil, Multiset.sum_cons, Multiset.sum_zero, add_zero]
          have hmx_2g : 2 * g ≤ maxSum (Bgr1.sort (· ≤ ·)) (p - 3) := by
            rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by clear * - hBgr1_ge hp4; omega : 0 < Bgr1.card)) with ⟨x1, hx1⟩
            have h1 := hBg_2g x1 (Multiset.mem_of_mem_erase (show x1 ∈ Bg.erase zB from Multiset.mem_of_mem_erase (show x1 ∈ Bgr.erase uB from hx1)))
            exact le_trans h1 (le_trans (le_maxSum_one_of_mem hx1) (maxSum_mono _ (by clear * - hp4; omega)))
          clear * - hmx_2g hx0_v hvt hg3; omega
        have hU_c1 : -((v : ℤ) - 2) ≤ ((x0 ::ₘ g ::ₘ 0 : Multiset ℕ).sum + maxSum (Cg1.sort (· ≤ ·)) (p - 3 - (p - 3 - min (p - 3) Cg1.card)) : ℤ) -
            ((0 : Multiset ℕ).sum + minSum (Bgr1.sort (· ≤ ·)) (p - 3 - min (p - 3) Cg1.card) : ℤ) := by
          by_cases hge : p - 3 ≤ Cg1.card
          · rw [Nat.min_eq_left hge, Nat.sub_self, Nat.sub_zero]
            simp only [minSum, List.take_zero, List.sum_nil, Multiset.sum_cons, Multiset.sum_zero, add_zero]
            clear * - hx0_3 hg3 hv4; omega
          · have hlt : Cg1.card < p - 3 := by omega
            rw [Nat.min_eq_right (le_of_lt hlt), show p - 3 - (p - 3 - Cg1.card) = Cg1.card by omega]
            have havg := gen_2pair_avg_U_lo hp4 hpq hBs_c1 hCs_c1 hcard_c1 hlt
            simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at havg ⊢
            clear * - havg hvt hx0_3 hg3 hw3 hv4; omega
        exact aag_mod_g_2pair_run hg3 hv3 (le_of_lt hvt) hp4 hpq (Or.inl rfl) hB_eq_zB hC_eq
          hBp_c1 hCp_c1 hB_sum hC_sum hpq_s hBC_pq hBp_3 hCp_3 hBgr1_g'
          (fun y hy => ⟨(hCg1_g' y hy).1, le_trans (hCg1_g' y hy).2 (le_of_lt hzC_lt_v)⟩)
          (by simp) (by simp) le_rfl (by simpa using hnd1_c1) le_rfl (by simpa using hnd2_c1) hnd0_c1 hndwv_c1 hL_c1 hU_c1
          (hjump_zBv hvt 0 (x0 ::ₘ g ::ₘ 0) Bgr1 Cg1 hBgr1_g' hCg1_g')

private lemma proof_H3 :
    root_H3 := by
  intro d p q s w v g x0 B C hv4 hvw hp4 hpq hpq_s hB_sum hC_sum _hB_gcd _hC_gcd
    hB4 hC4 hBC_pq hB3 hC3 hwB hwmax hvC hvmax hm1 hg_M hx0_er hng_x0 hall_g hgw hgv
  set Bp := B.erase w; set Cp := C.erase v
  have hB_eq : B = w ::ₘ Bp := (Multiset.cons_erase hwB).symm
  have hC_eq : C = v ::ₘ Cp := (Multiset.cons_erase hvC).symm
  have hBp3 : 3 ≤ Bp.card := by
    have := congrArg Multiset.card hB_eq; rw [Multiset.card_cons] at this; clear * - this hB4; omega
  have hCp3 : 3 ≤ Cp.card := by
    have := congrArg Multiset.card hC_eq; rw [Multiset.card_cons] at this; clear * - this hC4; omega
  have hB_bd : ∀ x ∈ Bp, 3 ≤ x ∧ x ≤ w := fun x hx => ⟨hB3 x (Multiset.mem_of_mem_erase hx), hwmax x (Multiset.mem_of_mem_erase hx)⟩
  have hC_bd : ∀ y ∈ Cp, 3 ≤ y ∧ y ≤ v := fun y hy => ⟨hC3 y (Multiset.mem_of_mem_erase hy), hvmax y (Multiset.mem_of_mem_erase hy)⟩
  have hg3 : 3 ≤ g := by rcases Multiset.mem_add.mp hg_M with h | h; exact (hB_bd g h).1; exact (hC_bd g h).1
  have hx0_M : x0 ∈ Bp + Cp := Multiset.mem_of_mem_erase hx0_er
  have hx0_3 : 3 ≤ x0 := by rcases Multiset.mem_add.mp hx0_M with h | h; exact (hB_bd x0 h).1; exact (hC_bd x0 h).1
  have hnx0_g : ¬ x0 ∣ g := fun hd => by
    have h1 : x0 ∣ (Bp + Cp).gcd := Multiset.dvd_gcd.mpr (fun u hu => by
      by_cases hu_eq : u = x0
      · rw [hu_eq]
      · exact dvd_trans hd (hall_g u ((Multiset.mem_erase_of_ne hu_eq).mpr hu)))
    rw [hm1] at h1; have := Nat.le_of_dvd Nat.one_pos h1; clear * - this hx0_3; omega
  have hg_ne_x0 : g ≠ x0 := fun h => hng_x0 (h ▸ dvd_refl g)
  have hg_er_x0 : g ∈ (Bp + Cp).erase x0 := (Multiset.mem_erase_of_ne hg_ne_x0).mpr hg_M
  change Realizable2 d p q s B C
  rcases Multiset.mem_add.mp hx0_M with hx0_Bp | hx0_Cp
  · set Bg := Bp.erase x0
    have hBp_eq : Bp = x0 ::ₘ Bg := (Multiset.cons_erase hx0_Bp).symm
    have hBg2 : 2 ≤ Bg.card := by
      have := congrArg Multiset.card hBp_eq; rw [Multiset.card_cons] at this; clear * - this hBp3; omega
    have hg_in_2 : g ∈ Bg + Cp := by rwa [Multiset.erase_add_left_pos Cp hx0_Bp] at hg_er_x0
    have hBg_g : ∀ x ∈ Bg, g ∣ x ∧ 3 ≤ x ∧ x ≤ w := fun x hx =>
      ⟨hall_g x (by rw [Multiset.erase_add_left_pos Cp hx0_Bp]; exact Multiset.mem_add.mpr (Or.inl hx)),
       hB_bd x (Multiset.mem_of_mem_erase hx)⟩
    have hCp_g : ∀ y ∈ Cp, g ∣ y ∧ 3 ≤ y ∧ y ≤ v := fun y hy =>
      ⟨hall_g y (by rw [Multiset.erase_add_left_pos Cp hx0_Bp]; exact Multiset.mem_add.mpr (Or.inr hy)), hC_bd y hy⟩
    exact solve_aag_type2_x0B hg3 hv4 hvw hx0_3 (hB_bd x0 hx0_Bp).2 hgw hgv hng_x0 hnx0_g
      hBg2 hCp3 hg_in_2 hBg_g hCp_g hp4 hpq hpq_s (by rw [hB_eq, hBp_eq]) hC_eq hB_sum hC_sum hBC_pq
  · set Cg := Cp.erase x0
    have hCp_eq : Cp = x0 ::ₘ Cg := (Multiset.cons_erase hx0_Cp).symm
    have hCg2 : 2 ≤ Cg.card := by
      have := congrArg Multiset.card hCp_eq; rw [Multiset.card_cons] at this; clear * - this hCp3; omega
    have hg_in_2 : g ∈ Bp + Cg := by rwa [Multiset.erase_add_right_pos Bp hx0_Cp] at hg_er_x0
    have hBp_g : ∀ x ∈ Bp, g ∣ x ∧ 3 ≤ x ∧ x ≤ w := fun x hx =>
      ⟨hall_g x (by rw [Multiset.erase_add_right_pos Bp hx0_Cp]; exact Multiset.mem_add.mpr (Or.inl hx)), hB_bd x hx⟩
    have hCg_g : ∀ y ∈ Cg, g ∣ y ∧ 3 ≤ y ∧ y ≤ v := fun y hy =>
      ⟨hall_g y (by rw [Multiset.erase_add_right_pos Bp hx0_Cp]; exact Multiset.mem_add.mpr (Or.inr hy)),
       hC_bd y (Multiset.mem_of_mem_erase hy)⟩
    exact solve_aag_type2_x0C hg3 hv4 hvw hx0_3 (hC_bd x0 hx0_Cp).2 hgw hgv hng_x0 hnx0_g
      hBp3 hCg2 hg_in_2 hBp_g hCg_g hp4 hpq hpq_s hB_eq (by rw [hC_eq, hCp_eq]) hB_sum hC_sum hBC_pq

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

/-- General `(t + 1, t + 1)` marked-edge multi-tree from two multi-trees sharing degree `t ≥ 1`:
    glues `hL : HasMultiTree dL brL (t ::ₘ crL)` (lifted via `multiTree_to_edge_1v`) to
    `hR : HasMultiTree dR (t ::ₘ brR) crR` at the new white `1`-leaf via `permSum_glue`! -/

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

/-- Star `(t + 1, t + 1)` marked-edge multi-tree: whenever `t ∈ cr` (with `1 ≤ t`) and
    `HasMultiTree d br cr` exists, `HasMultiTreeEdgeAt (d + t + 1) ((t + 1) ::ₘ br) ((t + 1) ::ₘ cr) (t + 1) (t + 1)`! -/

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

private lemma multiTree_edge_tt_star_left {d t : ℕ} {br cr : Multiset ℕ}
    (ht1 : 1 ≤ t) (hd1 : 1 ≤ d) (ht_mem : t ∈ br)
    (hmt : HasMultiTree d br cr) :
    HasMultiTreeEdgeAt (d + t + 1) ((t + 1) ::ₘ br) ((t + 1) ::ₘ cr) (t + 1) (t + 1) :=
  edgeAt_symm (multiTree_edge_tt_star_right ht1 hd1 ht_mem (multiTree_symm hmt))

private lemma hasMultiTree_of_gcd_not_mem {d : ℕ} {br cr : Multiset ℕ}
    (hbr_ne : br ≠ 0) (hcr_ne : cr ≠ 0)
    (hbr_pos : ∀ x ∈ br, 0 < x) (hcr_pos : ∀ y ∈ cr, 0 < y)
    (hbsum : br.sum = d) (hcsum : cr.sum = d)
    (hgn : (br + cr).gcd ∉ br + cr) :
    HasMultiTree d br cr := by
  apply universal_multiTree (br.card + cr.card) rfl hbr_ne hcr_ne hbr_pos hcr_pos hbsum hcsum
  set g := (br + cr).gcd
  have hge2g : ∀ x ∈ br + cr, 2 * g ≤ x := by
    intro x hx
    have hpos : 0 < x := by
      rcases Multiset.mem_add.mp hx with h | h
      · exact hbr_pos x h
      · exact hcr_pos x h
    have hdvd : g ∣ x := Multiset.gcd_dvd hx
    have hxne : x ≠ g := fun heq => hgn (heq ▸ hx)
    rcases hdvd with ⟨k, rfl⟩
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk01 : k = 0 ∨ k = 1 := by clear * - hlt; omega
      rcases hk01 with rfl | rfl
      · simp at hpos
      · simp at hxne
    exact le_trans (by rw [mul_comm]) (Nat.mul_le_mul_left g hk2)
  have hsb : 2 * g * br.card ≤ br.sum :=
    multiset_sum_ge_mul_card_comm (fun x hx => hge2g x (Multiset.mem_add.mpr (Or.inl hx)))
  have hsc : 2 * g * cr.card ≤ cr.sum :=
    multiset_sum_ge_mul_card_comm (fun y hy => hge2g y (Multiset.mem_add.mpr (Or.inr hy)))
  have htot : 2 * (g * (br.card + cr.card)) ≤ 2 * d := by
    have : 2 * (g * (br.card + cr.card)) = 2 * g * br.card + 2 * g * cr.card := by ring
    clear * - this hsb hsc hbsum hcsum; omega
  have hle : g * (br.card + cr.card - 1) ≤ g * (br.card + cr.card) :=
    Nat.mul_le_mul_left g (Nat.sub_le _ 1)
  clear * - htot hle; omega

private lemma solve_singleton_star_c {d p q s gw gv f1 a2 b2 : ℕ}
    {B C Bp Cp p2B p2C C_free : Multiset ℕ}
    (hgv3 : 3 ≤ gv) (hgvw : gv ≤ gw)
    (hB_eq : B = gw ::ₘ Bp) (hC_eq : C = gv ::ₘ Cp)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hpq_s : p + q + s = d)
    (hBC_pq : B.card + C.card = p + q)
    (hB_ge3 : ∀ x ∈ B, 3 ≤ x) (hC_ge3 : ∀ y ∈ C, 3 ≤ y)
    (hC_bd : ∀ y ∈ C_free, 3 ≤ y ∧ y ≤ gv)
    (hf1 : f1 = p ∨ f1 = q) (hf1_ge : 4 ≤ f1)
    (hp2B_le : p2B ≤ Bp) (hC_sp : Cp = p2C + C_free)
    (ha2 : a2 ∈ p2B + p2C) (hb2 : b2 ∈ p2B + p2C) (hnd2 : NoDivIn (Bp + Cp) a2 b2)
    (hf1_le : f1 - 1 ≤ C_free.card)
    (hok : ValidDelta gw gv (minSum (C_free.sort (· ≤ ·)) (f1 - 1)) ∨
      ValidDelta gw gv (maxSum (C_free.sort (· ≤ ·)) (f1 - 1)) ∨
      (minSum (C_free.sort (· ≤ ·)) (f1 - 1) = gw - gv ∧
        minSum (C_free.sort (· ≤ ·)) (f1 - 1) < maxSum (C_free.sort (· ≤ ·)) (f1 - 1))) :
    Realizable2 d p q s B C := by
  set Lc := C_free.sort (· ≤ ·)
  have hLc_coe : (Lc : Multiset ℕ) = C_free := Multiset.sort_eq C_free (· ≤ ·)
  have hLc_len : Lc.length = C_free.card := Multiset.length_sort (· ≤ ·)
  have hLc_s : Lc.Pairwise (· ≤ ·) := Multiset.pairwise_sort C_free (· ≤ ·)
  have hLc_bd : ∀ y ∈ Lc, 3 ≤ y ∧ y ≤ gv := fun y hy =>
    hC_bd y (by rw [← hLc_coe]; exact Multiset.mem_coe.mpr hy)
  have hB_ge2 : ∀ x ∈ B, 2 ≤ x := fun x hx => by have := hB_ge3 x hx; clear * - this; omega
  have hC_ge2 : ∀ y ∈ C, 2 ≤ y := fun y hy => by have := hC_ge3 y hy; clear * - this; omega
  have hsplit : ∃ C1 C2_f : Multiset ℕ, C_free = C1 + C2_f ∧ C1.card = f1 - 1 ∧
      ValidDelta gw gv (C1.sum : ℤ) := by
    rcases hok with h1 | h2 | ⟨heq, hlt⟩
    · rcases list_split_minSum (L := Lc) (k := f1 - 1) (by rw [hLc_len]; exact hf1_le) with
        ⟨C1, C2_f, hsp, hc, hs⟩
      exact ⟨C1, C2_f, by rw [← hLc_coe, hsp], hc, by rw [hs]; exact h1⟩
    · rcases list_split_maxSum (L := Lc) (k := f1 - 1) (by rw [hLc_len]; exact hf1_le) with
        ⟨C1, C2_f, hsp, hc, hs⟩
      exact ⟨C1, C2_f, by rw [← hLc_coe, hsp], hc, by rw [hs]; exact h2⟩
    · have hgapC : maxGapOk (gv - 3) Lc := maxGapOk_of_bounds hLc_s hLc_bd
      rcases one_adj_step_up hLc_s hgapC (by rw [hLc_len]; exact hf1_le) hlt with
        ⟨C1, C2_f, hsp, hc, hlo, hhi⟩
      refine ⟨C1, C2_f, by rw [← hLc_coe, hsp], hc, ?_⟩
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (clear * - heq hlo hhi hgv3 hgvw; omega)
  rcases hsplit with ⟨C1, C2_f, hCf_sp, hC1_c, hvd⟩
  set C2 := p2C + C2_f
  have hB_sp : B = gw ::ₘ (0 + Bp) := by rw [zero_add]; exact hB_eq
  have hC_sp' : C = gv ::ₘ (C1 + C2) := by
    rw [hC_eq, hC_sp, hCf_sp]; dsimp [C2]; abel
  have hcards : ((0 : Multiset ℕ).card + C1.card + 1 = p ∧ Bp.card + C2.card + 1 = q) ∨
      ((0 : Multiset ℕ).card + C1.card + 1 = q ∧ Bp.card + C2.card + 1 = p) := by
    have hBc : B.card = Bp.card + 1 := by rw [hB_eq, Multiset.card_cons]
    have hCc : C.card = C1.card + C2.card + 1 := by rw [hC_sp', Multiset.card_cons, Multiset.card_add]
    rcases hf1 with rfl | rfl
    · left; exact ⟨by simp [hC1_c]; clear * - hf1_ge; omega,
        by clear * - hBC_pq hBc hCc hC1_c hf1_ge; omega⟩
    · right; exact ⟨by simp [hC1_c]; clear * - hf1_ge; omega,
        by clear * - hBC_pq hBc hCc hC1_c hf1_ge; omega⟩
  have hp2_le : p2B + p2C ≤ Bp + C2 := add_le_add hp2B_le (Multiset.le_add_right p2C C2_f)
  have hBC2_le : Bp + C2 ≤ Bp + Cp := by
    rw [hC_sp, hCf_sp]; dsimp [C2]
    have hleC : p2C + C2_f ≤ p2C + (C1 + C2_f) := by
      rw [show p2C + (C1 + C2_f) = (p2C + C2_f) + C1 by abel]; exact Multiset.le_add_right _ _
    exact add_le_add le_rfl hleC
  refine solve_2edge_of_validDelta_gv3 hgv3 hgvw hB_sp hC_sp' hB_sum hC_sum hpq_s hcards
    hB_ge2 hC_ge2 (by simpa using hvd) (Or.inl rfl) (Or.inr (Or.inr ?_))
  exact nodiv_to_gcd_not_mem (Multiset.mem_of_le hp2_le ha2) (Multiset.mem_of_le hp2_le hb2) hBC2_le hnd2 _

private lemma triple_lcm_bound {x1 x2 x3 u : ℕ}
    (hx1 : 3 ≤ x1) (h12 : x1 < x2) (h23 : x2 < x3)
    (hn12 : ¬ x1 ∣ x2) (hn13 : ¬ x1 ∣ x3) (hn23 : ¬ x2 ∣ x3)
    (hu0 : 0 < u) (h1u : x1 ∣ u) (h2u : x2 ∣ u) (h3u : x3 ∣ u) :
    x2 + x3 + 4 ≤ u := by
  rcases h3u with ⟨q, hq⟩
  have hq2 : 2 ≤ q := by
    by_contra hlt
    have : q = 0 ∨ q = 1 := by clear * - hlt; omega
    rcases this with rfl | rfl
    · rw [mul_zero] at hq; clear * - hq hu0; omega
    · rw [mul_one] at hq; rw [hq] at h2u; exact hn23 h2u
  by_cases hq3 : 3 ≤ q
  · have : 3 * x3 ≤ x3 * q := calc 3 * x3 ≤ q * x3 := Nat.mul_le_mul_right x3 hq3
      _ = x3 * q := mul_comm q x3
    clear * - this hq hx1 h12 h23; omega
  · have hq_eq : q = 2 := by clear * - hq2 hq3; omega
    rw [hq_eq] at hq
    rcases h2u with ⟨r, hr⟩
    have hr3 : 3 ≤ r := by
      by_contra hlt
      have : r = 0 ∨ r = 1 ∨ r = 2 := by clear * - hlt; omega
      rcases this with rfl | rfl | rfl
      · rw [mul_zero] at hr; clear * - hr hu0; omega
      · rw [mul_one] at hr; clear * - hr hq h23; omega
      · rw [hq] at hr; clear * - hr h23; omega
    have h3x2 : 3 * x2 ≤ 2 * x3 := by
      have : 3 * x2 ≤ x2 * r := calc 3 * x2 ≤ r * x2 := Nat.mul_le_mul_right x2 hr3
        _ = x2 * r := mul_comm r x2
      clear * - this hr hq; omega
    by_cases hx3_12 : 12 ≤ x3
    · clear * - h3x2 hq hx3_12; omega
    · -- Check x3 ≤ 11 with 3 ≤ x1 < x2 < x3, x1, x2 ∣ 2*x3, pairwise non-dividing: impossible!
      exfalso
      have h1_23 : x1 ∣ 2 * x3 := by rw [mul_comm, ← hq]; exact h1u
      have h2_23 : x2 ∣ 2 * x3 := by rw [mul_comm, ← hq]; exact ⟨r, hr⟩
      have hx3_bd : x3 ≤ 11 := by clear * - hx3_12; omega
      interval_cases x3 <;> interval_cases x2 <;> interval_cases x1 <;> omega

/-- General 2-pair overlap closer for arbitrary `p1 = (p1B, p1C)`, `p2 = (p2B, p2C)` (`3 ≤ gv ≤ gw`,
    allowing elements of `p1, p2` to exceed `gw`/`gv` for alt-glue!).
    Closes `ValidDelta` unconditionally, and closes ties via `solve_tie_side_tt` whenever a tie
    side has an element `≤ gv - 2` (or constant), or via caller-provided tie closers. -/

private lemma solve_2pair_gen_overlap {d p q s gw gv f1 k a1 b1 a2 b2 : ℕ}
    {B C Bp Cp p1B p1C p2B p2C LbM LcM : Multiset ℕ}
    (hgv3 : 3 ≤ gv) (hgvw : gv ≤ gw) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hf1 : f1 = p ∨ f1 = q)
    (hB_eq : B = gw ::ₘ Bp) (hC_eq : C = gv ::ₘ Cp)
    (hBp_eq : Bp = p1B + p2B + LbM) (hCp_eq : Cp = p1C + p2C + LcM)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hpq_s : p + q + s = d)
    (hBC_pq : B.card + C.card = p + q)
    (hB_ge3 : ∀ x ∈ Bp, 3 ≤ x) (hC_ge3 : ∀ y ∈ Cp, 3 ≤ y)
    (hLb_bd : ∀ x ∈ LbM, 3 ≤ x ∧ x ≤ gw) (hLc_bd : ∀ y ∈ LcM, 3 ≤ y ∧ y ≤ gv)
    (hp1_card : p1B.card + p1C.card = 2) (_hp2_card : p2B.card + p2C.card = 2)
    (hp1_le : a1 ::ₘ b1 ::ₘ 0 ≤ p1B + p1C) (hnd1 : NoDivIn (Bp + Cp) a1 b1)
    (hp2_le : a2 ::ₘ b2 ::ₘ 0 ≤ p2B + p2C) (hnd2 : NoDivIn (Bp + Cp) a2 b2)
    (hk_le : k ≤ LbM.card) (hr_le : f1 - 3 - k ≤ LcM.card) (hk_f1 : k ≤ f1 - 3)
    (hL_le : (p1C.sum + minSum (LcM.sort (· ≤ ·)) (f1 - 3 - k) : ℤ) -
      (p1B.sum + maxSum (LbM.sort (· ≤ ·)) k : ℤ) ≤ (gw : ℤ) - 2)
    (hU_ge : -((gv : ℤ) - 2) ≤ (p1C.sum + maxSum (LcM.sort (· ≤ ·)) (f1 - 3 - k) : ℤ) -
      (p1B.sum + minSum (LbM.sort (· ≤ ·)) k : ℤ))
    (htie_wv : ∀ B1f B2f C1f C2f : Multiset ℕ,
      LbM = B1f + B2f → LcM = C1f + C2f → B1f.card = k → C1f.card = f1 - 3 - k →
      gv < gw → ((p1C + C1f).sum : ℤ) - ((p1B + B1f).sum : ℤ) = (gw : ℤ) - (gv : ℤ) →
      Realizable2 d p q s B C)
    (htie0 : ∀ B1f B2f C1f C2f : Multiset ℕ,
      LbM = B1f + B2f → LcM = C1f + C2f → B1f.card = k → C1f.card = f1 - 3 - k →
      (p1C + C1f).sum = (p1B + B1f).sum →
      Realizable2 d p q s B C) :
    Realizable2 d p q s B C := by
  set Lb := LbM.sort (· ≤ ·); set Lc := LcM.sort (· ≤ ·)
  have hLb_coe : (Lb : Multiset ℕ) = LbM := Multiset.sort_eq LbM (· ≤ ·)
  have hLc_coe : (Lc : Multiset ℕ) = LcM := Multiset.sort_eq LcM (· ≤ ·)
  have hLb_len : Lb.length = LbM.card := Multiset.length_sort (· ≤ ·)
  have hLc_len : Lc.length = LcM.card := Multiset.length_sort (· ≤ ·)
  have hLb_s : Lb.Pairwise (· ≤ ·) := Multiset.pairwise_sort LbM (· ≤ ·)
  have hLc_s : Lc.Pairwise (· ≤ ·) := Multiset.pairwise_sort LcM (· ≤ ·)
  have hLb_bd' : ∀ x ∈ Lb, 3 ≤ x ∧ x ≤ gw := fun x hx =>
    hLb_bd x (by rw [← hLb_coe]; exact Multiset.mem_coe.mpr hx)
  have hLc_bd' : ∀ y ∈ Lc, 3 ≤ y ∧ y ≤ gv := fun y hy =>
    hLc_bd y (by rw [← hLc_coe]; exact Multiset.mem_coe.mpr hy)
  have hB_ge2 : ∀ x ∈ B, 2 ≤ x := fun x hx => by
    rw [hB_eq] at hx; rcases Multiset.mem_cons.mp hx with rfl | hx
    · clear * - hgv3 hgvw; omega
    · have := hB_ge3 x hx; clear * - this; omega
  have hC_ge2 : ∀ y ∈ C, 2 ≤ y := fun y hy => by
    rw [hC_eq] at hy; rcases Multiset.mem_cons.mp hy with rfl | hy
    · clear * - hgv3; omega
    · have := hC_ge3 y hy; clear * - this; omega
  set r := f1 - 3 - k
  have hf1_ge4 : 4 ≤ f1 := by rcases hf1 with rfl | rfl <;> (clear * - hp4 hpq; omega)
  rcases two_dim_ivt_or_rigid_gv3 hgv3 hgvw hLb_s hLc_s hLb_bd' hLc_bd'
    (by rw [hLb_len]; exact hk_le) (by rw [hLc_len]; exact hr_le) hL_le hU_ge with
    ⟨B1f, B2f, C1f, C2f, hBsp, hCsp, hB1c, hC1c, hvd⟩ |
    ⟨hgv_lt, _, B1f, B2f, C1f, C2f, hBsp, hCsp, hB1c, hC1c, hdiff⟩ |
    ⟨hc_eq, hU0, _⟩
  · -- ValidDelta -> solve_2edge_of_validDelta_gv3!
    have hLb_sp : LbM = B1f + B2f := by rw [← hLb_coe, hBsp]
    have hLc_sp : LcM = C1f + C2f := by rw [← hLc_coe, hCsp]
    set B1 := p1B + B1f; set B2 := p2B + B2f; set C1 := p1C + C1f; set C2 := p2C + C2f
    have hBp_sp : Bp = B1 + B2 := by rw [hBp_eq, hLb_sp]; dsimp [B1, B2]; abel
    have hCp_sp : Cp = C1 + C2 := by rw [hCp_eq, hLc_sp]; dsimp [C1, C2]; abel
    have hcards : (B1.card + C1.card + 1 = p ∧ B2.card + C2.card + 1 = q) ∨
        (B1.card + C1.card + 1 = q ∧ B2.card + C2.card + 1 = p) := by
      have h1 : B1.card + C1.card + 1 = f1 := by
        simp only [B1, C1, Multiset.card_add, hB1c, hC1c, r]
        clear * - hp1_card hk_f1 hf1_ge4; omega
      have htot : B1.card + C1.card + 1 + (B2.card + C2.card + 1) = p + q := by
        have hBc := congrArg Multiset.card (show B = gw ::ₘ (B1 + B2) by rw [hB_eq, hBp_sp])
        have hCc := congrArg Multiset.card (show C = gv ::ₘ (C1 + C2) by rw [hC_eq, hCp_sp])
        simp only [Multiset.card_cons, Multiset.card_add] at hBc hCc
        clear * - hBC_pq hBc hCc; omega
      rcases hf1 with rfl | rfl
      · exact Or.inl ⟨h1, by clear * - h1 htot; omega⟩
      · exact Or.inr ⟨h1, by clear * - h1 htot; omega⟩
    have hT1_le : B1 + C1 ≤ Bp + Cp := by
      rw [hBp_sp, hCp_sp]; exact add_le_add (Multiset.le_add_right _ _) (Multiset.le_add_right _ _)
    have hT2_le : B2 + C2 ≤ Bp + Cp := by
      rw [hBp_sp, hCp_sp]; exact add_le_add (Multiset.le_add_left _ _) (Multiset.le_add_left _ _)
    have hp1_in : p1B + p1C ≤ B1 + C1 := by
      dsimp [B1, C1]; rw [show p1B + B1f + (p1C + C1f) = (p1B + p1C) + (B1f + C1f) by abel]
      exact Multiset.le_add_right _ _
    have hp2_in : p2B + p2C ≤ B2 + C2 := by
      dsimp [B2, C2]; rw [show p2B + B2f + (p2C + C2f) = (p2B + p2C) + (B2f + C2f) by abel]
      exact Multiset.le_add_right _ _
    have hvd' : ValidDelta gw gv ((C1.sum : ℤ) - (B1.sum : ℤ)) := by
      simpa [B1, C1, Multiset.sum_add] using hvd
    exact solve_2edge_of_validDelta_gv3 hgv3 hgvw (by rw [hB_eq, hBp_sp]) (by rw [hC_eq, hCp_sp])
      hB_sum hC_sum hpq_s hcards hB_ge2 hC_ge2 hvd'
      (Or.inr (Or.inr (nodiv_to_gcd_not_mem (Multiset.mem_of_le (le_trans hp1_le hp1_in) (Multiset.mem_cons_self _ _))
        (Multiset.mem_of_le (le_trans hp1_le hp1_in) (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))) hT1_le hnd1 _)))
      (Or.inr (Or.inr (nodiv_to_gcd_not_mem (Multiset.mem_of_le (le_trans hp2_le hp2_in) (Multiset.mem_cons_self _ _))
        (Multiset.mem_of_le (le_trans hp2_le hp2_in) (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))) hT2_le hnd2 _)))
  · -- Tie at gw - gv
    exact htie_wv B1f B2f C1f C2f (by rw [← hLb_coe, hBsp]) (by rw [← hLc_coe, hCsp])
      hB1c hC1c hgv_lt (by simpa [Multiset.sum_add] using hdiff)
  · -- Tie at 0
    rcases list_split_minSum (L := Lb) (k := k) (by rw [hLb_len]; exact hk_le) with ⟨B1f, B2f, hBsp, hB1c, hB1s⟩
    rcases list_split_maxSum (L := Lc) (k := r) (by rw [hLc_len]; exact hr_le) with ⟨C1f, C2f, hCsp, hC1c, hC1s⟩
    exact htie0 B1f B2f C1f C2f (by rw [← hLb_coe, hBsp]) (by rw [← hLc_coe, hCsp]) hB1c hC1c
      (by simp only [Multiset.sum_add, hB1s, hC1s]; clear * - hU0; omega)

/-- General `C_4` jump closer allowing arbitrary `p1 ⊆ B1 + C1, p2 ⊆ B2 + C2` (same-side or cross-side)
    and `3 ≤ gv` whenever `2 ≤ gv + s` (e.g. `4 ≤ gv`, or `3 ≤ gv ∧ 0 ≤ s`). -/

private lemma solve_c4_of_jump_split_gen {d p q s_rem gw gv : ℕ} {s : ℤ}
    {B C Bp Cp B1 B2 C1 C2 : Multiset ℕ}
    (hgv3 : 3 ≤ gv) (_hs_lo : -1 ≤ s) (hs_hi : s ≤ 1)
    (hB_eq : B = gw ::ₘ Bp) (hC_eq : C = gv ::ₘ Cp)
    (hBp_sp : Bp = B1 + B2) (hCp_sp : Cp = C1 + C2)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hpq_s : p + q + s_rem = d)
    (hcards : (B1.card + C1.card + 1 = p ∧ B2.card + C2.card + 1 = q) ∨
      (B1.card + C1.card + 1 = q ∧ B2.card + C2.card + 1 = p))
    (hB_ge3 : ∀ x ∈ Bp, 3 ≤ x) (hC_ge3 : ∀ y ∈ Cp, 3 ≤ y)
    (hdiff : (C1.sum : ℤ) - (B1.sum : ℤ) = (gw : ℤ) + s)
    (hT1 : ∃ z1 ∈ C1, (z1 : ℤ) ≤ (gw : ℤ) + s - 1 ∧ C1.erase z1 ≠ 0 ∧
      (B1 = 0 ∨ (gw : ℤ) + s - (z1 : ℤ) ≤ 2 ∨
        ∃ u1 v1, u1 ∈ B1 + C1.erase z1 ∧ v1 ∈ B1 + C1.erase z1 ∧ NoDivIn (Bp + Cp) u1 v1))
    (hT2 : (∃ y2 ∈ B2, (y2 : ℤ) ≤ (gv : ℤ) + s - 1 ∧ B2.erase y2 ≠ 0 ∧
        (C2 = 0 ∨ (gv : ℤ) + s - (y2 : ℤ) ≤ 2 ∨
          ∃ u2 v2, u2 ∈ B2.erase y2 + C2 ∧ v2 ∈ B2.erase y2 + C2 ∧ NoDivIn (Bp + Cp) u2 v2)) ∨
      (2 ≤ (gv : ℤ) + s ∧ ∃ bt ∈ B2, (gv : ℤ) + s + 1 ≤ (bt : ℤ) ∧ C2 ≠ 0 ∧
        (B2.erase bt = 0 ∨ (bt : ℤ) - ((gv : ℤ) + s) ≤ 2 ∨
          ∃ u2 v2, u2 ∈ B2.erase bt + C2 ∧ v2 ∈ B2.erase bt + C2 ∧ NoDivIn (Bp + Cp) u2 v2))) :
    Realizable2 d p q s_rem B C := by
  have hB1_3 : ∀ x ∈ B1, 3 ≤ x := fun x hx => hB_ge3 x (by rw [hBp_sp]; exact Multiset.mem_add.mpr (Or.inl hx))
  have hB2_3 : ∀ x ∈ B2, 3 ≤ x := fun x hx => hB_ge3 x (by rw [hBp_sp]; exact Multiset.mem_add.mpr (Or.inr hx))
  have hC1_3 : ∀ y ∈ C1, 3 ≤ y := fun y hy => hC_ge3 y (by rw [hCp_sp]; exact Multiset.mem_add.mpr (Or.inl hy))
  have hC2_3 : ∀ y ∈ C2, 3 ≤ y := fun y hy => hC_ge3 y (by rw [hCp_sp]; exact Multiset.mem_add.mpr (Or.inr hy))
  have hB2C2 : (B2.sum : ℤ) - (C2.sum : ℤ) = (gv : ℤ) + s := by
    have hb := congrArg Multiset.sum (show B = gw ::ₘ (B1 + B2) by rw [hB_eq, hBp_sp])
    have hc := congrArg Multiset.sum (show C = gv ::ₘ (C1 + C2) by rw [hC_eq, hCp_sp])
    rw [hB_sum, Multiset.sum_cons, Multiset.sum_add] at hb
    rw [hC_sum, Multiset.sum_cons, Multiset.sum_add] at hc
    clear * - hb hc hdiff; omega
  have hmk_mt : ∀ (d0 ex : ℕ) (X Y : Multiset ℕ), 1 ≤ ex → Y ≠ 0 →
      (∀ x ∈ X, 3 ≤ x) → (∀ y ∈ Y, 3 ≤ y) → ex + X.sum = d0 → Y.sum = d0 →
      X + Y ≤ Bp + Cp →
      (X = 0 ∨ ex ≤ 2 ∨ ∃ u v, u ∈ X + Y ∧ v ∈ X + Y ∧ NoDivIn (Bp + Cp) u v) →
      HasMultiTree d0 (ex ::ₘ X) Y := by
    intro d0 ex X Y hex hY_ne hX3 hY3 hXs hYs hle hok
    have hX_pos : ∀ x ∈ X, 0 < x := fun x hx => by have := hX3 x hx; clear * - this; omega
    have hY_pos : ∀ y ∈ Y, 0 < y := fun y hy => by have := hY3 y hy; clear * - this; omega
    rcases hok with rfl | hex2 | ⟨u, v, hu, hv, hnd⟩
    · simp only [Multiset.sum_zero, add_zero] at hXs
      subst hXs; rw [← hYs]; exact hasMultiTree_singleton_star hY_ne hY_pos
    · refine hasMultiTree_of_extra_lt_min hex hY_ne (fun w hw => ?_) hXs hYs
      rcases Multiset.mem_add.mp hw with h | h
      · have := hX3 w h; clear * - this hex2; omega
      · have := hY3 w h; clear * - this hex2; omega
    · exact nodiv_to_hasMultiTree hex hY_ne hX_pos hY_pos hXs hYs hu hv hle hnd
  rcases hT1 with ⟨z1, hz1_mem, hz1_le, hC1'_ne, hT1_ok⟩
  set C1' := C1.erase z1
  have hz1_3 : 3 ≤ z1 := hC1_3 z1 hz1_mem
  have hC1_cons : C1 = z1 ::ₘ C1' := (Multiset.cons_erase hz1_mem).symm
  have hC1'_s : C1'.sum + z1 = C1.sum := by
    have := congrArg Multiset.sum hC1_cons; rw [Multiset.sum_cons] at this; clear * - this; omega
  have hC1'_c : C1'.card + 1 = C1.card := by
    have := congrArg Multiset.card hC1_cons; rw [Multiset.card_cons] at this; clear * - this; omega
  set w1 : ℕ := ((gw : ℤ) + s - (z1 : ℤ)).toNat
  set y1 : ℕ := ((z1 : ℤ) - s).toNat
  have hw1_eq : (w1 : ℤ) = (gw : ℤ) + s - (z1 : ℤ) := by dsimp [w1]; clear * - hz1_le; omega
  have hy1_eq : (y1 : ℤ) = (z1 : ℤ) - s := by dsimp [y1]; clear * - hz1_3 hs_hi; omega
  have hw1_ge1 : 1 ≤ w1 := by clear * - hw1_eq hz1_le; omega
  have hy1_ge2 : 2 ≤ y1 := by clear * - hy1_eq hz1_3 hs_hi; omega
  have hy1w1 : y1 + w1 = gw := by clear * - hw1_eq hy1_eq; omega
  have hT1_sum : w1 + B1.sum = C1'.sum := by clear * - hw1_eq hC1'_s hdiff; omega
  have hC1'_3 : ∀ y ∈ C1', 3 ≤ y := fun y hy => hC1_3 y (Multiset.mem_of_mem_erase hy)
  have hT1_le : B1 + C1' ≤ Bp + Cp := by
    rw [hBp_sp, hCp_sp]
    exact add_le_add (Multiset.le_add_right _ _) (le_trans (Multiset.erase_le z1 C1) (Multiset.le_add_right _ _))
  have ht1 : HasMultiTree C1'.sum (w1 ::ₘ B1) C1' := by
    refine hmk_mt C1'.sum w1 B1 C1' hw1_ge1 hC1'_ne hB1_3 hC1'_3 hT1_sum rfl hT1_le ?_
    rcases hT1_ok with h0 | hw2 | ⟨u, v, hu, hv, hnd⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl (by clear * - hw1_eq hw2; omega))
    · exact Or.inr (Or.inr ⟨u, v, hu, hv, hnd⟩)
  have hd1_ge : B1.card + C1'.card ≤ C1'.sum := by
    have hgb := multiset_sum_ge_mul_card_comm hB1_3
    have hgc := multiset_sum_ge_mul_card_comm hC1'_3
    clear * - hgb hgc hT1_sum; omega
  rcases hT2 with ⟨y2, hy2_mem, hy2_le, hB2'_ne, hT2_ok⟩ | ⟨hgvs2, bt, hbt_mem, hbt_ge, hC2_ne, hT2_ok⟩
  · -- glue_c4_yz
    set B2' := B2.erase y2
    have hy2_3 : 3 ≤ y2 := hB2_3 y2 hy2_mem
    have hB2_cons : B2 = y2 ::ₘ B2' := (Multiset.cons_erase hy2_mem).symm
    have hB2'_s : B2'.sum + y2 = B2.sum := by
      have := congrArg Multiset.sum hB2_cons; rw [Multiset.sum_cons] at this; clear * - this; omega
    have hB2'_c : B2'.card + 1 = B2.card := by
      have := congrArg Multiset.card hB2_cons; rw [Multiset.card_cons] at this; clear * - this; omega
    set v2 : ℕ := ((gv : ℤ) + s - (y2 : ℤ)).toNat
    set z2 : ℕ := ((y2 : ℤ) - s).toNat
    have hv2_eq : (v2 : ℤ) = (gv : ℤ) + s - (y2 : ℤ) := by dsimp [v2]; clear * - hy2_le; omega
    have hz2_eq : (z2 : ℤ) = (y2 : ℤ) - s := by dsimp [z2]; clear * - hy2_3 hs_hi; omega
    have hv2_ge1 : 1 ≤ v2 := by clear * - hv2_eq hy2_le; omega
    have hz2_ge2 : 2 ≤ z2 := by clear * - hz2_eq hy2_3 hs_hi; omega
    have hz2v2 : z2 + v2 = gv := by clear * - hv2_eq hz2_eq; omega
    have hsum0 : y1 + y2 = z1 + z2 := by clear * - hy1_eq hz2_eq; omega
    have hT2_sum : v2 + C2.sum = B2'.sum := by clear * - hv2_eq hB2'_s hB2C2; omega
    have hB2'_3 : ∀ x ∈ B2', 3 ≤ x := fun x hx => hB2_3 x (Multiset.mem_of_mem_erase hx)
    have hT2_le : C2 + B2' ≤ Bp + Cp := by
      rw [hBp_sp, hCp_sp, add_comm C2 B2']
      exact add_le_add (le_trans (Multiset.erase_le y2 B2) (Multiset.le_add_left _ _)) (Multiset.le_add_left _ _)
    have ht2 : HasMultiTree B2'.sum B2' (v2 ::ₘ C2) := by
      apply multiTree_symm
      refine hmk_mt B2'.sum v2 C2 B2' hv2_ge1 hB2'_ne hC2_3 hB2'_3 hT2_sum rfl hT2_le ?_
      rcases hT2_ok with h0 | hv2' | ⟨u, v, hu, hv, hnd⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl (by clear * - hv2_eq hv2'; omega))
      · exact Or.inr (Or.inr ⟨u, v, by rwa [add_comm C2 B2'], by rwa [add_comm C2 B2'], hnd⟩)
    have hB_eq' : B = (y1 + w1) ::ₘ y2 ::ₘ (B1 + B2') := by
      rw [hy1w1, hB_eq, hBp_sp, hB2_cons]; simp only [← Multiset.singleton_add]; abel
    have hC_eq' : C = z1 ::ₘ (z2 + v2) ::ₘ (C1' + C2) := by
      rw [hz2v2, hC_eq, hCp_sp, hC1_cons]; simp only [← Multiset.singleton_add]; abel
    have hd_eq : y1 + y2 + C1'.sum + B2'.sum = d := by
      have hb := congrArg Multiset.sum hB_eq'
      rw [hB_sum, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_add] at hb
      clear * - hb hT1_sum; omega
    have hd2_ge : B2'.card + C2.card ≤ B2'.sum := by
      have hgb := multiset_sum_ge_mul_card_comm hB2'_3
      have hgc := multiset_sum_ge_mul_card_comm hC2_3
      clear * - hgb hgc hT2_sum; omega
    rcases hcards with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact glue_c4_yz hy1_ge2 (by clear * - hy2_3; omega) (by clear * - hz1_3; omega) hz2_ge2
        hsum0 hB_eq' hC_eq' hd_eq hpq_s (by clear * - h1 hC1'_c; omega) (by clear * - h2 hB2'_c; omega)
        hd1_ge hd2_ge ht1 ht2
    · exact realizable2_swap_pq (glue_c4_yz hy1_ge2 (by clear * - hy2_3; omega) (by clear * - hz1_3; omega) hz2_ge2
        hsum0 hB_eq' hC_eq' hd_eq (by clear * - hpq_s; omega)
        (by clear * - h1 hC1'_c; omega) (by clear * - h2 hB2'_c; omega) hd1_ge hd2_ge ht1 ht2)
  · -- glue_c4_yy
    set B2' := B2.erase bt
    have hB2_cons : B2 = bt ::ₘ B2' := (Multiset.cons_erase hbt_mem).symm
    have hB2'_s : B2'.sum + bt = B2.sum := by
      have := congrArg Multiset.sum hB2_cons; rw [Multiset.sum_cons] at this; clear * - this; omega
    have hB2'_c : B2'.card + 1 = B2.card := by
      have := congrArg Multiset.card hB2_cons; rw [Multiset.card_cons] at this; clear * - this; omega
    set y2 : ℕ := ((gv : ℤ) + s).toNat
    set w2 : ℕ := ((bt : ℤ) - ((gv : ℤ) + s)).toNat
    have hy2_eq : (y2 : ℤ) = (gv : ℤ) + s := by dsimp [y2]; clear * - hgvs2; omega
    have hw2_eq : (w2 : ℤ) = (bt : ℤ) - ((gv : ℤ) + s) := by dsimp [w2]; clear * - hbt_ge; omega
    have hy2_ge2 : 2 ≤ y2 := by clear * - hy2_eq hgvs2; omega
    have hw2_ge1 : 1 ≤ w2 := by clear * - hw2_eq hbt_ge; omega
    have hy2w2 : y2 + w2 = bt := by clear * - hy2_eq hw2_eq; omega
    have hsum0 : y1 + y2 = z1 + gv := by clear * - hy1_eq hy2_eq; omega
    have hT2_sum : w2 + B2'.sum = C2.sum := by clear * - hw2_eq hB2'_s hB2C2; omega
    have hB2'_3 : ∀ x ∈ B2', 3 ≤ x := fun x hx => hB2_3 x (Multiset.mem_of_mem_erase hx)
    have hT2_le : B2' + C2 ≤ Bp + Cp := by
      rw [hBp_sp, hCp_sp]
      exact add_le_add (le_trans (Multiset.erase_le bt B2) (Multiset.le_add_left _ _)) (Multiset.le_add_left _ _)
    have ht2 : HasMultiTree C2.sum (w2 ::ₘ B2') C2 := by
      refine hmk_mt C2.sum w2 B2' C2 hw2_ge1 hC2_ne hB2'_3 hC2_3 hT2_sum rfl hT2_le ?_
      rcases hT2_ok with h0 | hw2' | ⟨u, v, hu, hv, hnd⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl (by clear * - hw2_eq hw2'; omega))
      · exact Or.inr (Or.inr ⟨u, v, hu, hv, hnd⟩)
    have hB_eq' : B = (y1 + w1) ::ₘ (y2 + w2) ::ₘ (B1 + B2') := by
      rw [hy1w1, hy2w2, hB_eq, hBp_sp, hB2_cons]; simp only [← Multiset.singleton_add]; abel
    have hC_eq' : C = z1 ::ₘ gv ::ₘ (C1' + C2) := by
      rw [hC_eq, hCp_sp, hC1_cons]; simp only [← Multiset.singleton_add]; abel
    have hd_eq : y1 + y2 + C1'.sum + C2.sum = d := by
      have hc := congrArg Multiset.sum hC_eq'
      rw [hC_sum, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_add] at hc
      clear * - hc hsum0; omega
    have hd2_ge : B2'.card + C2.card ≤ C2.sum := by
      have hgb := multiset_sum_ge_mul_card_comm hB2'_3
      have hgc := multiset_sum_ge_mul_card_comm hC2_3
      clear * - hgb hgc hT2_sum; omega
    rcases hcards with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact glue_c4_yy hy1_ge2 hy2_ge2 (by clear * - hz1_3; omega) (by clear * - hgv3; omega)
        hsum0 hB_eq' hC_eq' hd_eq hpq_s (by clear * - h1 hC1'_c; omega) (by clear * - h2 hB2'_c; omega)
        hd1_ge hd2_ge ht1 ht2
    · exact realizable2_swap_pq (glue_c4_yy hy1_ge2 hy2_ge2 (by clear * - hz1_3; omega) (by clear * - hgv3; omega)
        hsum0 hB_eq' hC_eq' hd_eq (by clear * - hpq_s; omega)
        (by clear * - h1 hC1'_c; omega) (by clear * - h2 hB2'_c; omega) hd1_ge hd2_ge ht1 ht2)

/-- Helper: modular jump contradiction / closure when `L ∣ u` for all `u ∈ LbM + LcM`,
    `L ∣ gv'`, `|p1C.sum - p1B.sum| ≤ L - 4`, `p1C.sum ≠ p1B.sum`, and a jump occurs at `k`.
    Handles BOTH Case T1 (`gw' = gw, gv' = zC`, `¬ L ∣ gw'` allowed) and Case T2 (`L ∣ gw'`, `L ∣ gv'`). -/

private lemma triple_modL_jump_close {d p q s_rem gw' gv' L f1 k a1 b1 a2 b2 : ℕ}
    {B C Bp' Cp' p1B p1C p2B p2C LbM LcM : Multiset ℕ}
    (hgv3 : 4 ≤ gv') (hgvw : gv' ≤ gw') (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hf1 : f1 = p ∨ f1 = q)
    (hB_eq : B = gw' ::ₘ Bp') (hC_eq : C = gv' ::ₘ Cp')
    (hBp_eq : Bp' = p1B + p2B + LbM) (hCp_eq : Cp' = p1C + p2C + LcM)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hpq_s : p + q + s_rem = d)
    (hBC_pq : B.card + C.card = p + q)
    (hB_ge3 : ∀ x ∈ Bp', 3 ≤ x) (hC_ge3 : ∀ y ∈ Cp', 3 ≤ y)
    (hLb_bd : ∀ x ∈ LbM, 3 ≤ x ∧ x ≤ gw') (hLc_bd : ∀ y ∈ LcM, 3 ≤ y ∧ y ≤ gv')
    (hp1_card : p1B.card + p1C.card = 2) (_hp2_card : p2B.card + p2C.card = 2)
    (hp1_le : a1 ::ₘ b1 ::ₘ 0 ≤ p1B + p1C) (hnd1 : NoDivIn (Bp' + Cp') a1 b1)
    (hp2_le : a2 ::ₘ b2 ::ₘ 0 ≤ p2B + p2C) (hnd2 : NoDivIn (Bp' + Cp') a2 b2)
    (hL12 : 12 ≤ L) (hL_gv : L ∣ gv') (hL_Lb : ∀ x ∈ LbM, L ∣ x) (hL_Lc : ∀ y ∈ LcM, L ∣ y)
    (hc_ne : p1C.sum ≠ p1B.sum)
    (hc_bd : ((p1C.sum : ℤ) - (p1B.sum : ℤ) ≤ (L : ℤ) - 4) ∧ (-((L : ℤ) - 4) ≤ (p1C.sum : ℤ) - (p1B.sum : ℤ)))
    (hk_lo : f1 - 3 - min (f1 - 3) LcM.card ≤ k) (hk_lt : k < min (f1 - 3) LbM.card)
    (hL_ge : (gw' : ℤ) - 1 ≤ (p1C.sum + minSum (LcM.sort (· ≤ ·)) (f1 - 3 - k) : ℤ) -
      (p1B.sum + maxSum (LbM.sort (· ≤ ·)) k : ℤ))
    (hU_le : (p1C.sum + maxSum (LcM.sort (· ≤ ·)) (f1 - 3 - (k + 1)) : ℤ) -
      (p1B.sum + minSum (LbM.sort (· ≤ ·)) (k + 1) : ℤ) ≤ -((gv' : ℤ) - 1))
    (hno_eq_c1 : ¬ (gw' = gv' + 1 ∧ (p1C.sum : ℤ) - (p1B.sum : ℤ) = 1 ∧
      (p1C.sum + minSum (LcM.sort (· ≤ ·)) (f1 - 3 - k) : ℤ) -
        (p1B.sum + maxSum (LbM.sort (· ≤ ·)) k : ℤ) = (gw' : ℤ))) :
    Realizable2 d p q s_rem B C := by
  set Lb := LbM.sort (· ≤ ·); set Lc := LcM.sort (· ≤ ·)
  have hLb_len : Lb.length = LbM.card := Multiset.length_sort (· ≤ ·)
  have hLc_len : Lc.length = LcM.card := Multiset.length_sort (· ≤ ·)
  have hLb_s : Lb.Pairwise (· ≤ ·) := Multiset.pairwise_sort LbM (· ≤ ·)
  have hLc_s : Lc.Pairwise (· ≤ ·) := Multiset.pairwise_sort LcM (· ≤ ·)
  have hLb_coe : (Lb : Multiset ℕ) = LbM := Multiset.sort_eq LbM (· ≤ ·)
  have hLc_coe : (Lc : Multiset ℕ) = LcM := Multiset.sort_eq LcM (· ≤ ·)
  set r := f1 - 3 - k
  have hk_lt_Lb : k < Lb.length := by rw [hLb_len]; exact lt_of_lt_of_le hk_lt (Nat.min_le_right _ _)
  have hk_lt_m1 : k < f1 - 3 := lt_of_lt_of_le hk_lt (Nat.min_le_left _ _)
  have hr_ge1 : 1 ≤ r := by dsimp [r]; clear * - hk_lt_m1; omega
  have hr_le_Lc : r ≤ Lc.length := by rw [hLc_len]; dsimp [r]; clear * - hk_lo; omega
  have hr_sub : f1 - 3 - (k + 1) = r - 1 := by dsimp [r]; clear * - hk_lt_m1; omega
  have hLb_pos : 0 < Lb.length := by clear * - hk_lt_Lb; omega
  have hLc_pos : 0 < Lc.length := by clear * - hr_ge1 hr_le_Lc; omega
  set b0 := Lb[0]'hLb_pos; set c0 := Lc[0]'hLc_pos
  have hb0_in : b0 ∈ LbM := by rw [← hLb_coe]; exact Multiset.mem_coe.mpr (List.getElem_mem hLb_pos)
  have hc0_in : c0 ∈ LcM := by rw [← hLc_coe]; exact Multiset.mem_coe.mpr (List.getElem_mem hLc_pos)
  have hb0_bd := hLb_bd b0 hb0_in
  have hc0_bd := hLc_bd c0 hc0_in
  have hLb_L : ∀ x ∈ Lb, L ∣ x := fun x hx => hL_Lb x (by rw [← hLb_coe]; exact Multiset.mem_coe.mpr hx)
  have hLc_L : ∀ y ∈ Lc, L ∣ y := fun y hy => hL_Lc y (by rw [← hLc_coe]; exact Multiset.mem_coe.mpr hy)
  have hL_dvd_list : ∀ (M : List ℕ), (∀ u ∈ M, L ∣ u) → L ∣ M.sum := fun M hM => by
    induction M with
    | nil => simp
    | cons a t ih => simp only [List.sum_cons]; exact Nat.dvd_add (hM a (by simp)) (ih (fun u hu => hM u (by simp [hu])))
  have hL_minC : L ∣ minSum Lc r := hL_dvd_list (Lc.take r) (fun u hu => hLc_L u (List.mem_of_mem_take hu))
  have hL_maxB : L ∣ maxSum Lb k := hL_dvd_list (Lb.drop (Lb.length - k)) (fun u hu => hLb_L u (List.mem_of_mem_drop hu))
  have hL_maxC : L ∣ maxSum Lc (r - 1) := hL_dvd_list (Lc.drop (Lc.length - (r - 1))) (fun u hu => hLc_L u (List.mem_of_mem_drop hu))
  have hL_minB : L ∣ minSum Lb (k + 1) := hL_dvd_list (Lb.take (k + 1)) (fun u hu => hLb_L u (List.mem_of_mem_take hu))
  have hstepB : minSum Lb (k + 1) ≤ b0 + maxSum Lb k := by
    have := minSum_succ_le_head_add_maxSum hLb_s hk_lt_Lb; clear * - this; omega
  have hstepC : minSum Lc r ≤ c0 + maxSum Lc (r - 1) := by
    have h1 := minSum_succ_le_head_add_maxSum hLc_s (show r - 1 < Lc.length by clear * - hr_ge1 hr_le_Lc; omega)
    rw [show r - 1 + 1 = r by clear * - hr_ge1; omega] at h1; clear * - h1; omega
  set D : ℤ := (minSum Lc r : ℤ) - (maxSum Lb k : ℤ)
  set D' : ℤ := (maxSum Lc (r - 1) : ℤ) - (minSum Lb (k + 1) : ℤ)
  set c_off : ℤ := (p1C.sum : ℤ) - (p1B.sum : ℤ)
  have hL_D : (L : ℤ) ∣ D := by
    rcases hL_minC with ⟨a, ha⟩; rcases hL_maxB with ⟨b, hb⟩
    refine ⟨(a : ℤ) - (b : ℤ), ?_⟩; dsimp [D]; rw [ha, hb]; push_cast; ring
  have hL_D' : (L : ℤ) ∣ D' := by
    rcases hL_maxC with ⟨a, ha⟩; rcases hL_minB with ⟨b, hb⟩
    refine ⟨(a : ℤ) - (b : ℤ), ?_⟩; dsimp [D']; rw [ha, hb]; push_cast; ring
  have hL_b0 : (L : ℤ) ∣ (b0 : ℤ) := Int.ofNat_dvd.mpr (hL_Lb b0 hb0_in)
  have hL_c0 : (L : ℤ) ∣ (c0 : ℤ) := Int.ofNat_dvd.mpr (hL_Lc c0 hc0_in)
  have hL_gvZ : (L : ℤ) ∣ (gv' : ℤ) := Int.ofNat_dvd.mpr hL_gv
  have hL_ge' : (gw' : ℤ) - 1 ≤ D + c_off := by dsimp [D, c_off]; clear * - hL_ge; omega
  have hU_le' : D' + c_off ≤ -((gv' : ℤ) - 1) := by rw [hr_sub] at hU_le; dsimp [D', c_off]; clear * - hU_le; omega
  have hDD'_le : D - D' ≤ (b0 : ℤ) + (c0 : ℤ) := by dsimp [D, D']; clear * - hstepB hstepC; omega
  -- Helper: integer multiple of L bounded strictly between (m-1)*L and (m+1)*L equals m*L.
  have hD_ge_b0 : (b0 : ℤ) ≤ D := by
    rcases hL_D with ⟨qD, hqD⟩; rcases hL_b0 with ⟨qb, hqb⟩
    by_contra hlt
    have hq_le : qD ≤ qb - 1 := by
      have : (L : ℤ) * qD < (L : ℤ) * qb := by rw [← hqD, ← hqb]; clear * - hlt; omega
      nlinarith only [this, hL12]
    have hD_le : D ≤ (b0 : ℤ) - (L : ℤ) := by rw [hqD, hqb]; nlinarith only [hq_le, hL12]
    -- Also D >= gw' - 1 - (L - 4) >= b0 - L + 3 > b0 - L!
    clear * - hD_le hL_ge' hc_bd hb0_bd hL12; omega
  have hD'_le_neg : D' ≤ -(gv' : ℤ) := by
    rcases hL_D' with ⟨qD', hqD'⟩; rcases hL_gvZ with ⟨qg, hqg⟩
    by_contra hgt
    have hq_ge : -qg + 1 ≤ qD' := by
      have : (L : ℤ) * (-qg) < (L : ℤ) * qD' := by rw [← hqD']; rw [hqg] at hgt; clear * - hgt; nlinarith only [hgt]
      nlinarith only [this, hL12]
    have hD'_ge : -(gv' : ℤ) + (L : ℤ) ≤ D' := by rw [hqD', hqg]; nlinarith only [hq_ge, hL12]
    clear * - hD'_ge hU_le' hc_bd hL12; omega
  -- From b0 ≤ D, D' ≤ -gv', D - D' ≤ b0 + c0 ≤ b0 + gv' -> D = b0, D' = -gv', c0 = gv'!
  have hD_eq : D = (b0 : ℤ) := by clear * - hD_ge_b0 hD'_le_neg hDD'_le hc0_bd; omega
  have hD'_eq : D' = -(gv' : ℤ) := by clear * - hD_ge_b0 hD'_le_neg hDD'_le hc0_bd; omega
  have hc0_eq : c0 = gv' := by clear * - hD_ge_b0 hD'_le_neg hDD'_le hc0_bd; omega
  -- Now c_off must be 1 or -1!
  have hc_abs1 : c_off = 1 ∨ c_off = -1 := by
    by_cases hpos : 0 < c_off
    · left
      have hle1 : c_off ≤ 1 := by clear * - hU_le' hD'_eq; omega
      clear * - hpos hle1; omega
    · right
      have hneg : c_off ≤ -1 := by dsimp [c_off] at hpos ⊢; clear * - hpos hc_ne; omega
      have hge1 : -1 ≤ c_off := by clear * - hL_ge' hD_eq hb0_bd; omega
      clear * - hneg hge1; omega
  have hb0_ge_gv : gv' ≤ b0 := by
    rcases hL_b0 with ⟨qb, hqb⟩; rcases hL_gvZ with ⟨qg, hqg⟩
    by_contra hlt
    have hle : qb ≤ qg - 1 := by
      have : (L : ℤ) * qb < (L : ℤ) * qg := by rw [← hqb, ← hqg]; clear * - hlt; omega
      nlinarith only [this, hL12]
    have : (b0 : ℤ) ≤ (gv' : ℤ) - (L : ℤ) := by rw [hqb, hqg]; nlinarith only [hle, hL12]
    clear * - this hL_ge' hD_eq hc_abs1 hgvw hL12; omega
  -- Build L-split and U-split multisets
  rcases multiset_split_maxSum LbM k (by rw [← hLb_len]; clear * - hk_lt_Lb; omega) with
    ⟨B1Lf, B2Lf, hLb_spL, hB1Lf_c, hB1Lf_s, _, hB2Lf_eq⟩
  rcases multiset_split_minSum LcM r (by rw [← hLc_len]; exact hr_le_Lc) with
    ⟨C1Lf, C2Lf, hLc_spL, hC1Lf_c, hC1Lf_s, _, hC1Lf_eq⟩
  rcases multiset_split_minSum LbM (k + 1) (by rw [← hLb_len]; exact hk_lt_Lb) with
    ⟨B1Uf, B2Uf, hLb_spU, hB1Uf_c, hB1Uf_s, _, hB1Uf_eq⟩
  rcases multiset_split_maxSum LcM (r - 1) (by rw [← hLc_len]; clear * - hr_ge1 hr_le_Lc; omega) with
    ⟨C1Uf, C2Uf, hLc_spU, hC1Uf_c, hC1Uf_s, _, hC2Uf_eq⟩
  have hb0_B2L : b0 ∈ B2Lf := by rw [hB2Lf_eq]; exact head_mem_take_coe (by clear * - hLb_len hk_lt_Lb; omega) hLb_pos
  have hc0_C1L : c0 ∈ C1Lf := by rw [hC1Lf_eq]; exact head_mem_take_coe (by clear * - hr_ge1; omega) hLc_pos
  have hb0_B1U : b0 ∈ B1Uf := by rw [hB1Uf_eq]; exact head_mem_take_coe (by omega) hLb_pos
  have hc0_C2U : c0 ∈ C2Uf := by rw [hC2Uf_eq]; exact head_mem_take_coe (by clear * - hLc_len hr_ge1 hr_le_Lc; omega) hLc_pos
  set B1L := p1B + B1Lf; set B2L := p2B + B2Lf; set C1L := p1C + C1Lf; set C2L := p2C + C2Lf
  set B1U := p1B + B1Uf; set B2U := p2B + B2Uf; set C1U := p1C + C1Uf; set C2U := p2C + C2Uf
  have hBp_L : Bp' = B1L + B2L := by rw [hBp_eq, hLb_spL]; dsimp [B1L, B2L]; abel
  have hCp_L : Cp' = C1L + C2L := by rw [hCp_eq, hLc_spL]; dsimp [C1L, C2L]; abel
  have hBp_U : Bp' = B2U + B1U := by rw [hBp_eq, hLb_spU]; dsimp [B1U, B2U]; abel
  have hCp_U : Cp' = C2U + C1U := by rw [hCp_eq, hLc_spU]; dsimp [C1U, C2U]; abel
  have hf1_ge4 : 4 ≤ f1 := by rcases hf1 with rfl | rfl <;> (clear * - hp4 hpq; omega)
  have hcards_L : (B1L.card + C1L.card + 1 = p ∧ B2L.card + C2L.card + 1 = q) ∨
      (B1L.card + C1L.card + 1 = q ∧ B2L.card + C2L.card + 1 = p) := by
    have h1 : B1L.card + C1L.card + 1 = f1 := by
      simp only [B1L, C1L, Multiset.card_add, hB1Lf_c, hC1Lf_c, r]
      clear * - hp1_card hk_lt_m1 hf1_ge4; omega
    have htot : B1L.card + C1L.card + 1 + (B2L.card + C2L.card + 1) = p + q := by
      have hBc := congrArg Multiset.card (show B = gw' ::ₘ (B1L + B2L) by rw [hB_eq, hBp_L])
      have hCc := congrArg Multiset.card (show C = gv' ::ₘ (C1L + C2L) by rw [hC_eq, hCp_L])
      simp only [Multiset.card_cons, Multiset.card_add] at hBc hCc; clear * - hBC_pq hBc hCc; omega
    rcases hf1 with rfl | rfl; exact Or.inl ⟨h1, by omega⟩; exact Or.inr ⟨h1, by omega⟩
  have hcards_U : (B2U.card + C2U.card + 1 = p ∧ B1U.card + C1U.card + 1 = q) ∨
      (B2U.card + C2U.card + 1 = q ∧ B1U.card + C1U.card + 1 = p) := by
    have h1 : B1U.card + C1U.card + 1 = f1 := by
      simp only [B1U, C1U, Multiset.card_add, hB1Uf_c, hC1Uf_c, r]
      clear * - hp1_card hk_lt_m1 hf1_ge4; omega
    have htot : B2U.card + C2U.card + 1 + (B1U.card + C1U.card + 1) = p + q := by
      have hBc := congrArg Multiset.card (show B = gw' ::ₘ (B2U + B1U) by rw [hB_eq, hBp_U])
      have hCc := congrArg Multiset.card (show C = gv' ::ₘ (C2U + C1U) by rw [hC_eq, hCp_U])
      simp only [Multiset.card_cons, Multiset.card_add] at hBc hCc; clear * - hBC_pq hBc hCc; omega
    rcases hf1 with rfl | rfl; exact Or.inr ⟨by omega, h1⟩; exact Or.inl ⟨by omega, h1⟩
  have hL_sum_eq : (C1L.sum : ℤ) - (B1L.sum : ℤ) = (b0 : ℤ) + c_off := by
    simp only [B1L, C1L, Multiset.sum_add, hB1Lf_s, hC1Lf_s]
    change (p1C.sum + minSum Lc r : ℤ) - (p1B.sum + maxSum Lb k : ℤ) = (b0 : ℤ) + c_off
    rw [← hD_eq]; dsimp [D, c_off]; omega
  have hU_sum_eq : (C2U.sum : ℤ) - (B2U.sum : ℤ) = (gw' : ℤ) - c_off := by
    have hb := congrArg Multiset.sum (show B = gw' ::ₘ (B2U + B1U) by rw [hB_eq, hBp_U])
    have hc := congrArg Multiset.sum (show C = gv' ::ₘ (C2U + C1U) by rw [hC_eq, hCp_U])
    rw [hB_sum, Multiset.sum_cons, Multiset.sum_add] at hb
    rw [hC_sum, Multiset.sum_cons, Multiset.sum_add] at hc
    have h1 : (C1U.sum : ℤ) - (B1U.sum : ℤ) = -(gv' : ℤ) + c_off := by
      simp only [B1U, C1U, Multiset.sum_add, hB1Uf_s, hC1Uf_s]
      change (p1C.sum + maxSum Lc (r - 1) : ℤ) - (p1B.sum + minSum Lb (k + 1) : ℤ) = -(gv' : ℤ) + c_off
      rw [← hD'_eq]; dsimp [D', c_off]; omega
    clear * - hb hc h1; omega
  -- Since c_off ∈ {1, -1}, p1 has 1 element in p1B and 1 in p1C (both ≥ 3, sum diffs by 1)!
  have hp1C_ne : p1C ≠ 0 := by
    intro h0
    have h1 : p1C.sum = 0 := by rw [h0, Multiset.sum_zero]
    have hp1B_c : p1B.card = 2 := by rw [h0, Multiset.card_zero, add_zero] at hp1_card; exact hp1_card
    have hge : 3 * p1B.card ≤ p1B.sum := multiset_sum_ge_mul_card_comm (fun x hx =>
      hB_ge3 x (by rw [hBp_eq]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl hx)))))
    dsimp [c_off] at hc_abs1; rw [h1, Nat.cast_zero] at hc_abs1
    clear * - hc_abs1 hp1B_c hge; omega
  have hp1_in_C1L' : a1 ∈ B1L + C1L.erase c0 ∧ b1 ∈ B1L + C1L.erase c0 := by
    have h1 : B1L + C1L.erase c0 = (p1B + p1C) + (B1Lf + C1Lf.erase c0) := by
      dsimp [B1L, C1L]; rw [Multiset.erase_add_right_pos p1C hc0_C1L]; abel
    rw [h1]
    exact ⟨Multiset.mem_add.mpr (Or.inl (Multiset.mem_of_le hp1_le (Multiset.mem_cons_self _ _))),
      Multiset.mem_add.mpr (Or.inl (Multiset.mem_of_le hp1_le (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))))⟩
  have hp2_in_B2L' : a2 ∈ B2L.erase b0 + C2L ∧ b2 ∈ B2L.erase b0 + C2L := by
    have h1 : B2L.erase b0 + C2L = (p2B + p2C) + (B2Lf.erase b0 + C2Lf) := by
      dsimp [B2L, C2L]; rw [Multiset.erase_add_right_pos p2B hb0_B2L]; abel
    rw [h1]
    exact ⟨Multiset.mem_add.mpr (Or.inl (Multiset.mem_of_le hp2_le (Multiset.mem_cons_self _ _))),
      Multiset.mem_add.mpr (Or.inl (Multiset.mem_of_le hp2_le (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))))⟩
  have hC1L'_ne : C1L.erase c0 ≠ 0 := by
    dsimp [C1L]; rw [Multiset.erase_add_right_pos p1C hc0_C1L]
    intro h0; exact hp1C_ne (add_eq_zero.mp h0).1
  rcases hc_abs1 with hc_p1 | hc_m1
  · -- c_off = 1: L(k) = b0 + 1 ∈ {gw' - 1, gw', gw' + 1}!
    set s : ℤ := (b0 : ℤ) + 1 - (gw' : ℤ)
    have hs_lo : -1 ≤ s := by dsimp [s]; clear * - hL_ge' hD_eq hc_p1; omega
    have hs_hi : s ≤ 1 := by dsimp [s]; clear * - hb0_bd; omega
    have hdiff_L : (C1L.sum : ℤ) - (B1L.sum : ℤ) = (gw' : ℤ) + s := by
      rw [hL_sum_eq, hc_p1]; dsimp [s]; omega
    have hc0_le : (c0 : ℤ) ≤ (gw' : ℤ) + s - 1 := by
      rw [hc0_eq]; dsimp [s]; clear * - hb0_ge_gv; omega
    have hT1 : ∃ z1 ∈ C1L, (z1 : ℤ) ≤ (gw' : ℤ) + s - 1 ∧ C1L.erase z1 ≠ 0 ∧
        (B1L = 0 ∨ (gw' : ℤ) + s - (z1 : ℤ) ≤ 2 ∨
          ∃ u1 v1, u1 ∈ B1L + C1L.erase z1 ∧ v1 ∈ B1L + C1L.erase z1 ∧ NoDivIn (Bp' + Cp') u1 v1) :=
      ⟨c0, Multiset.mem_add.mpr (Or.inr hc0_C1L), hc0_le, hC1L'_ne,
        Or.inr (Or.inr ⟨a1, b1, hp1_in_C1L'.1, hp1_in_C1L'.2, hnd1⟩)⟩
    by_cases hgt : (gv' : ℤ) + s + 1 ≤ (b0 : ℤ)
    · have hC2L_ne : C2L ≠ 0 := by
        intro h0
        have hb := congrArg Multiset.sum (show B = gw' ::ₘ (B1L + B2L) by rw [hB_eq, hBp_L])
        have hc := congrArg Multiset.sum (show C = gv' ::ₘ (C1L + C2L) by rw [hC_eq, hCp_L])
        rw [hB_sum, Multiset.sum_cons, Multiset.sum_add] at hb
        rw [hC_sum, Multiset.sum_cons, Multiset.sum_add, h0, Multiset.sum_zero, add_zero] at hc
        have hB2_ge : b0 ≤ B2L.sum := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) b0 (Multiset.mem_add.mpr (Or.inr hb0_B2L))
        have hB2_eq : (B2L.sum : ℤ) = (gv' : ℤ) + s := by clear * - hb hc hdiff_L; omega
        clear * - hB2_ge hB2_eq hgt; omega
      exact solve_c4_of_jump_split_gen (s := s) (by clear * - hgv3; omega) hs_lo hs_hi
        hB_eq hC_eq hBp_L hCp_L hB_sum hC_sum hpq_s hcards_L hB_ge3 hC_ge3 hdiff_L hT1
        (Or.inr ⟨by clear * - hgv3 hs_lo; omega, b0, Multiset.mem_add.mpr (Or.inr hb0_B2L), hgt, hC2L_ne,
          Or.inr (Or.inr ⟨a2, b2, hp2_in_B2L'.1, hp2_in_B2L'.2, hnd2⟩)⟩)
    · -- b0 ≤ gv' + s! Since gv' ≤ b0 and s ≤ 1, either (b0 = gv', s = 1 -> gw' = gv' -> glue_c4_yz!)
      -- OR (b0 = gv', s = 0 -> gw' = gv' + 1, contradicted by hno_eq_c1!)
      by_cases hle : (b0 : ℤ) ≤ (gv' : ℤ) + s - 1
      · -- Since gv' ≤ b0 and s ≤ 1, this forces b0 = gv', s = 1, gw' = gv' -> glue_c4_yz at L(k)!
        have hb0_eq_gv : b0 = gv' := by clear * - hle hb0_ge_gv hs_hi; omega
        have hs1 : s = 1 := by clear * - hle hb0_ge_gv hs_hi; omega
        have hgw0 : gw' = gv' := by dsimp [s] at hs1; clear * - hs1 hb0_eq_gv; omega
        have hB2L'_ne : B2L.erase b0 ≠ 0 := by
          intro h0
          have hb := congrArg Multiset.sum (show B = gw' ::ₘ (B1L + B2L) by rw [hB_eq, hBp_L])
          have hc := congrArg Multiset.sum (show C = gv' ::ₘ (C1L + C2L) by rw [hC_eq, hCp_L])
          rw [hB_sum, Multiset.sum_cons, Multiset.sum_add] at hb
          rw [hC_sum, Multiset.sum_cons, Multiset.sum_add] at hc
          have hB2s : B2L.sum = b0 := by
            have hb0_in : b0 ∈ B2L := Multiset.mem_add.mpr (Or.inr hb0_B2L)
            have := congrArg Multiset.sum (Multiset.cons_erase hb0_in).symm
            rw [h0, Multiset.sum_cons, Multiset.sum_zero, add_zero] at this; exact this
          clear * - hb hc hdiff_L hB2s hb0_eq_gv hs1 hgw0; omega
        rw [hs1] at hdiff_L hT1
        exact solve_c4_of_jump_split_gen (s := 1) (by clear * - hgv3; omega) (by omega) le_rfl
          hB_eq hC_eq hBp_L hCp_L hB_sum hC_sum hpq_s hcards_L hB_ge3 hC_ge3 hdiff_L hT1
          (Or.inl ⟨b0, Multiset.mem_add.mpr (Or.inr hb0_B2L), by clear * - hb0_eq_gv; omega, hB2L'_ne,
            Or.inr (Or.inr ⟨a2, b2, hp2_in_B2L'.1, hp2_in_B2L'.2, hnd2⟩)⟩)
      · have hbe : (b0 : ℤ) = (gv' : ℤ) + s := by clear * - hgt hle; omega
        have hb0_eq_gv : b0 = gv' := by
          rcases hL_b0 with ⟨qb, hqb⟩; rcases hL_gvZ with ⟨qg, hqg⟩
          by_contra hne
          have hq : qg + 1 ≤ qb := by
            have : (L : ℤ) * qg < (L : ℤ) * qb := by rw [← hqb, ← hqg]; clear * - hb0_ge_gv hne; omega
            nlinarith only [this, hL12]
          have : (gv' : ℤ) + (L : ℤ) ≤ (b0 : ℤ) := by rw [hqb, hqg]; nlinarith only [hq, hL12]
          clear * - this hbe hs_hi hL12; omega
        have hs0 : s = 0 := by clear * - hbe hb0_eq_gv; omega
        have hgw1 : gw' = gv' + 1 := by dsimp [s] at hs0; clear * - hs0 hb0_eq_gv; omega
        exfalso; refine hno_eq_c1 ⟨hgw1, hc_p1, ?_⟩
        have : (p1C.sum + minSum Lc r : ℤ) - (p1B.sum + maxSum Lb k : ℤ) = (b0 : ℤ) + c_off := by
          rw [← hD_eq]; dsimp [D, c_off]; omega
        change (p1C.sum + minSum Lc r : ℤ) - (p1B.sum + maxSum Lb k : ℤ) = (gw' : ℤ)
        clear * - this hb0_eq_gv hc_p1 hgw1; omega
  · -- c_off = -1: U-split has C2U.sum - B2U.sum = gw' + 1 (s_U = 1)!
    have hdiff_U : (C2U.sum : ℤ) - (B2U.sum : ℤ) = (gw' : ℤ) + 1 := by rw [hU_sum_eq, hc_m1]; omega
    have hC2U'_ne : C2U.erase c0 ≠ 0 := by
      intro h0
      have hC2s : C2U.sum = c0 := by
        have hc0_in : c0 ∈ C2U := Multiset.mem_add.mpr (Or.inr hc0_C2U)
        have := congrArg Multiset.sum (Multiset.cons_erase hc0_in).symm
        rw [h0, Multiset.sum_cons, Multiset.sum_zero, add_zero] at this; exact this
      clear * - hdiff_U hC2s hc0_eq hgvw; omega
    have hp2_in_C2U' : a2 ∈ B2U + C2U.erase c0 ∧ b2 ∈ B2U + C2U.erase c0 := by
      have h1 : B2U + C2U.erase c0 = (p2B + p2C) + (B2Uf + C2Uf.erase c0) := by
        dsimp [B2U, C2U]; rw [Multiset.erase_add_right_pos p2C hc0_C2U]; abel
      rw [h1]
      exact ⟨Multiset.mem_add.mpr (Or.inl (Multiset.mem_of_le hp2_le (Multiset.mem_cons_self _ _))),
        Multiset.mem_add.mpr (Or.inl (Multiset.mem_of_le hp2_le (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))))⟩
    have hp1_in_B1U' : a1 ∈ B1U.erase b0 + C1U ∧ b1 ∈ B1U.erase b0 + C1U := by
      have h1 : B1U.erase b0 + C1U = (p1B + p1C) + (B1Uf.erase b0 + C1Uf) := by
        dsimp [B1U, C1U]; rw [Multiset.erase_add_right_pos p1B hb0_B1U]; abel
      rw [h1]
      exact ⟨Multiset.mem_add.mpr (Or.inl (Multiset.mem_of_le hp1_le (Multiset.mem_cons_self _ _))),
        Multiset.mem_add.mpr (Or.inl (Multiset.mem_of_le hp1_le (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))))⟩
    have hT1U : ∃ z1 ∈ C2U, (z1 : ℤ) ≤ (gw' : ℤ) + 1 - 1 ∧ C2U.erase z1 ≠ 0 ∧
        (B2U = 0 ∨ (gw' : ℤ) + 1 - (z1 : ℤ) ≤ 2 ∨
          ∃ u1 v1, u1 ∈ B2U + C2U.erase z1 ∧ v1 ∈ B2U + C2U.erase z1 ∧ NoDivIn (Bp' + Cp') u1 v1) :=
      ⟨c0, Multiset.mem_add.mpr (Or.inr hc0_C2U), by clear * - hc0_eq hgvw; omega, hC2U'_ne,
        Or.inr (Or.inr ⟨a2, b2, hp2_in_C2U'.1, hp2_in_C2U'.2, hnd2⟩)⟩
    have hC1U_ne : C1U ≠ 0 := by
      dsimp [C1U]; intro h0; exact hp1C_ne (add_eq_zero.mp h0).1
    by_cases hgt : (gv' : ℤ) + 1 + 1 ≤ (b0 : ℤ)
    · exact solve_c4_of_jump_split_gen (s := 1) (by clear * - hgv3; omega) (by omega) le_rfl
        hB_eq hC_eq hBp_U hCp_U hB_sum hC_sum hpq_s hcards_U hB_ge3 hC_ge3 hdiff_U hT1U
        (Or.inr ⟨by clear * - hgv3; omega, b0, Multiset.mem_add.mpr (Or.inr hb0_B1U), hgt, hC1U_ne,
          Or.inr (Or.inr ⟨a1, b1, hp1_in_B1U'.1, hp1_in_B1U'.2, hnd1⟩)⟩)
    · -- b0 ≤ gv' + 1, and L ∣ b0, L ∣ gv', gv' ≤ b0 -> b0 = gv'!
      have hb0_eq_gv : b0 = gv' := by
        rcases hL_b0 with ⟨qb, hqb⟩; rcases hL_gvZ with ⟨qg, hqg⟩
        by_contra hne
        have hq : qg + 1 ≤ qb := by
          have : (L : ℤ) * qg < (L : ℤ) * qb := by rw [← hqb, ← hqg]; clear * - hb0_ge_gv hne; omega
          nlinarith only [this, hL12]
        have : (gv' : ℤ) + (L : ℤ) ≤ (b0 : ℤ) := by rw [hqb, hqg]; nlinarith only [hq, hL12]
        clear * - this hgt hL12; omega
      have hB1U'_ne : B1U.erase b0 ≠ 0 := by
        intro h0
        have hb := congrArg Multiset.sum (show B = gw' ::ₘ (B2U + B1U) by rw [hB_eq, hBp_U])
        have hc := congrArg Multiset.sum (show C = gv' ::ₘ (C2U + C1U) by rw [hC_eq, hCp_U])
        rw [hB_sum, Multiset.sum_cons, Multiset.sum_add] at hb
        rw [hC_sum, Multiset.sum_cons, Multiset.sum_add] at hc
        have hB1s : B1U.sum = b0 := by
          have hb0_in : b0 ∈ B1U := Multiset.mem_add.mpr (Or.inr hb0_B1U)
          have := congrArg Multiset.sum (Multiset.cons_erase hb0_in).symm
          rw [h0, Multiset.sum_cons, Multiset.sum_zero, add_zero] at this; exact this
        clear * - hb hc hdiff_U hB1s hb0_eq_gv; omega
      exact solve_c4_of_jump_split_gen (s := 1) (by clear * - hgv3; omega) (by omega) le_rfl
        hB_eq hC_eq hBp_U hCp_U hB_sum hC_sum hpq_s hcards_U hB_ge3 hC_ge3 hdiff_U hT1U
        (Or.inl ⟨b0, Multiset.mem_add.mpr (Or.inr hb0_B1U), by clear * - hb0_eq_gv; omega, hB1U'_ne,
          Or.inr (Or.inr ⟨a1, b1, hp1_in_B1U'.1, hp1_in_B1U'.2, hnd1⟩)⟩)

/-- Helper for `solve_triple` Case T2 (`L ∣ gv`): closes the exact rigid corner where `p = q`,
    `L_rem` on `C` is all `gv`, `r * gv = zB + Lb.sum`, and `x_b ∈ Bp, x_a, x_small ∈ Cp` with `x_a < x_b`,
    via `glue_c4_yz` (`zB ≤ gv`) or `glue_c4_yy` (`gv < zB`). -/

private lemma triple_t2_rigid_c4 {d p s_rem gw gv zB x_b x_a x_small L r : ℕ}
    {B C LbM : Multiset ℕ}
    (hp4 : 4 ≤ p) (hL12 : 12 ≤ L)
    (hx_b3 : 3 ≤ x_b) (hx_a3 : 3 ≤ x_a) (hx_s3 : 3 ≤ x_small)
    (hxb_lt : x_b + 4 ≤ L) (hxa_le : x_a ≤ x_b + 1) (hne_ba : x_a ≠ x_b)
    (hL_gv : L ∣ gv) (hL_zB : L ∣ zB) (hzB_pos : 0 < zB) (hgv_pos : 0 < gv)
    (hB_eq : B = gw ::ₘ zB ::ₘ x_b ::ₘ LbM)
    (hC_eq : C = x_a ::ₘ x_small ::ₘ Multiset.replicate (p - 2 + r) gv)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hpq_s : p + p + s_rem = d)
    (hLb_3 : ∀ x ∈ LbM, 3 ≤ x) (hLb_c : LbM.card + r = p - 3)
    (hsum_zB : zB + LbM.sum = r * gv)
    (hnd_ba : NoDivIn ((zB ::ₘ x_b ::ₘ LbM) + (x_a ::ₘ x_small ::ₘ Multiset.replicate (p - 3 + r) gv)) x_b x_a) :
    Realizable2 d p p s_rem B C := by
  have hgv_geL : L ≤ gv := Nat.le_of_dvd hgv_pos hL_gv
  have hzB_geL : L ≤ zB := Nat.le_of_dvd hzB_pos hL_zB
  have hr1 : 1 ≤ r := by
    by_contra h0; have hr0 : r = 0 := by omega
    rw [hr0, zero_mul] at hsum_zB; clear * - hsum_zB hzB_pos; omega
  have hgw_eq : gw = (p - 2) * gv + x_a + x_small - x_b := by
    have hb := congrArg Multiset.sum hB_eq
    have hc := congrArg Multiset.sum hC_eq
    rw [hB_sum] at hb; rw [hC_sum] at hc
    simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul] at hb hc
    have hmul : (p - 2 + r) * gv = (p - 2) * gv + r * gv := by ring
    clear * - hb hc hmul hsum_zB hgv_geL hxb_lt; omega
  set C1 := x_small ::ₘ Multiset.replicate (p - 3) gv
  set w1 := x_small + (p - 3) * gv
  set y1 := gv + x_a - x_b
  have hy1_ge2 : 2 ≤ y1 := by dsimp [y1]; clear * - hgv_geL hxb_lt; omega
  have hy1w1 : y1 + w1 = gw := by
    dsimp [y1, w1]
    have h1 : (p - 3) * gv + gv = (p - 2) * gv := by
      have : (p - 3) + 1 = p - 2 := by clear * - hp4; omega
      calc (p - 3) * gv + gv = ((p - 3) + 1) * gv := by ring
        _ = (p - 2) * gv := by rw [this]
    clear * - hgw_eq h1 hgv_geL hxb_lt; omega
  have hC1_sum : C1.sum = w1 := by simp [C1, w1]
  have hC1_pos : ∀ y ∈ C1, 0 < y := fun y hy => by
    rcases Multiset.mem_cons.mp hy with rfl | hy
    · clear * - hx_s3; omega
    · rw [(Multiset.mem_replicate.mp hy).2]; exact hgv_pos
  have hC1_3 : ∀ y ∈ C1, 3 ≤ y := fun y hy => by
    rcases Multiset.mem_cons.mp hy with rfl | hy
    · exact hx_s3
    · rw [(Multiset.mem_replicate.mp hy).2]; clear * - hgv_geL hL12; omega
  have ht1 : HasMultiTree w1 (w1 ::ₘ 0) C1 := by
    rw [← hC1_sum]; exact hasMultiTree_singleton_star Multiset.cons_ne_zero hC1_pos
  have hd1_ge : (0 : Multiset ℕ).card + C1.card ≤ w1 := by
    have h1 := multiset_sum_ge_mul_card_comm hC1_3
    rw [hC1_sum] at h1; simp only [Multiset.card_zero, zero_add]; clear * - h1; omega
  set B2 := x_b ::ₘ LbM
  set C2 := x_a ::ₘ Multiset.replicate (r - 1) gv
  have hB2_3 : ∀ x ∈ B2, 3 ≤ x := fun x hx => by
    rcases Multiset.mem_cons.mp hx with rfl | hx; exact hx_b3; exact hLb_3 x hx
  have hC2_3 : ∀ y ∈ C2, 3 ≤ y := fun y hy => by
    rcases Multiset.mem_cons.mp hy with rfl | hy; exact hx_a3
    rw [(Multiset.mem_replicate.mp hy).2]; clear * - hgv_geL hL12; omega
  have hB2_pos : ∀ x ∈ B2, 0 < x := fun x hx => by have := hB2_3 x hx; clear * - this; omega
  have hC2_pos : ∀ y ∈ C2, 0 < y := fun y hy => by have := hC2_3 y hy; clear * - this; omega
  have hC_split : Multiset.replicate (p - 2 + r) gv =
      gv ::ₘ gv ::ₘ (Multiset.replicate (p - 3) gv + Multiset.replicate (r - 1) gv) := by
    rw [← Multiset.replicate_add]
    have h1 : p - 2 + r = ((p - 3 + (r - 1)) + 1) + 1 := by clear * - hp4 hr1; omega
    rw [h1, Multiset.replicate_succ, Multiset.replicate_succ]
  have hT2_le : B2 + C2 ≤ (zB ::ₘ x_b ::ₘ LbM) + (x_a ::ₘ x_small ::ₘ Multiset.replicate (p - 3 + r) gv) := by
    have h1 : B2 ≤ zB ::ₘ x_b ::ₘ LbM := Multiset.le_cons_self _ _
    have h2 : C2 ≤ x_a ::ₘ x_small ::ₘ Multiset.replicate (p - 3 + r) gv := by
      dsimp [C2]
      have hrep : Multiset.replicate (r - 1) gv ≤ Multiset.replicate (p - 3 + r) gv :=
        (Multiset.replicate_le_replicate gv).mpr (by clear * - hp4 hr1; omega)
      exact Multiset.cons_le_cons x_a (le_trans hrep (Multiset.le_cons_self _ _))
    exact add_le_add h1 h2
  have hC1_c : (0 : Multiset ℕ).card + C1.card + 2 = p := by simp [C1]; clear * - hp4; omega
  have hT2_c : B2.card + C2.card + 2 = p := by simp [B2, C2]; clear * - hLb_c hr1 hp4; omega
  by_cases hcond : zB + x_a < gv + x_b
  · -- glue_c4_yz: y2 = zB, z1 = gv, z2 = zB + x_a - x_b, v2 = gv + x_b - x_a - zB!
    set z2 := zB + x_a - x_b
    set v2 := gv + x_b - x_a - zB
    have hz2_ge2 : 2 ≤ z2 := by dsimp [z2]; clear * - hzB_geL hxb_lt; omega
    have hv2_ge1 : 1 ≤ v2 := by dsimp [v2]; clear * - hcond; omega
    have hz2v2 : z2 + v2 = gv := by dsimp [z2, v2]; clear * - hzB_geL hxb_lt hcond; omega
    have hsum0 : y1 + zB = gv + z2 := by dsimp [y1, z2]; clear * - hgv_geL hzB_geL hxb_lt; omega
    have hT2_sum : v2 + C2.sum = B2.sum := by
      simp only [B2, C2, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
      have h1 : (r - 1) * gv + gv = r * gv := by
        have : (r - 1) + 1 = r := by clear * - hr1; omega
        calc (r - 1) * gv + gv = ((r - 1) + 1) * gv := by ring
          _ = r * gv := by rw [this]
      dsimp [v2]; clear * - hsum_zB h1 hcond hzB_geL hxb_lt; omega
    have ht2 : HasMultiTree B2.sum B2 (v2 ::ₘ C2) := by
      apply multiTree_symm
      exact nodiv_to_hasMultiTree hv2_ge1 Multiset.cons_ne_zero hC2_pos hB2_pos hT2_sum rfl
        (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self x_b _)))
        (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self x_a _)))
        (by rwa [add_comm C2 B2]) hnd_ba
    have hB_c4 : B = (y1 + w1) ::ₘ zB ::ₘ (0 + B2) := by rw [hy1w1, zero_add]; exact hB_eq
    have hC_c4 : C = gv ::ₘ (z2 + v2) ::ₘ (C1 + C2) := by
      rw [hz2v2, hC_eq, hC_split]; dsimp [C1, C2]; simp only [← Multiset.singleton_add]; abel
    have hd_eq : y1 + zB + w1 + B2.sum = d := by
      have hb := congrArg Multiset.sum hB_c4
      rw [hB_sum, Multiset.sum_cons, Multiset.sum_cons, zero_add] at hb; clear * - hb; omega
    have hd2_ge : B2.card + C2.card ≤ B2.sum := by
      have h1 := multiset_sum_ge_mul_card_comm hB2_3
      have h2 := multiset_sum_ge_mul_card_comm hC2_3
      clear * - h1 h2 hT2_sum; omega
    exact glue_c4_yz hy1_ge2 (by clear * - hzB_geL hL12; omega) (by clear * - hgv_geL hL12; omega)
      hz2_ge2 hsum0 hB_c4 hC_c4 hd_eq hpq_s hC1_c hT2_c hd1_ge hd2_ge ht1 ht2
  · -- gv + x_b ≤ zB + x_a! Since L ∣ zB, L ∣ gv, x_a ≤ x_b + 1, x_a ≠ x_b:
    -- Either gv = zB ∧ x_a = x_b + 1 (so y2 = gv - 1, w2 = 1), OR gv + L ≤ zB (so y2 < zB, w2 ≥ 1)!
    have hlt_y2 : gv + x_b - x_a < zB := by
      by_cases hle_zg : zB < gv
      · exfalso
        rcases hL_zB with ⟨qz, hqz⟩; rcases hL_gv with ⟨qg, hqg⟩
        have hq : qz + 1 ≤ qg := by
          by_contra hlt
          have : L * qg ≤ L * qz := Nat.mul_le_mul_left L (by omega)
          clear * - this hqz hqg hle_zg; omega
        have hgap : zB + L ≤ gv := by
          have := Nat.mul_le_mul_left L hq; rw [mul_add, mul_one, ← hqz, ← hqg] at this; exact this
        clear * - hgap hcond hxb_lt hxa_le; omega
      · by_cases heq_zg : zB = gv
        · clear * - heq_zg hcond hxa_le hne_ba hgv_geL hL12; omega
        · have hzB_gt : gv + L ≤ zB := by
            rcases hL_zB with ⟨qz, hqz⟩; rcases hL_gv with ⟨qg, hqg⟩
            have hq : qg + 1 ≤ qz := by
              by_contra hlt
              have : L * qz ≤ L * qg := Nat.mul_le_mul_left L (by omega)
              clear * - this hqz hqg hle_zg heq_zg; omega
            have := Nat.mul_le_mul_left L hq; rw [mul_add, mul_one, ← hqg, ← hqz] at this; exact this
          clear * - hzB_gt hxb_lt hxa_le; omega
    set y2 := gv + x_b - x_a
    set w2 := zB - y2
    have hy2_ge2 : 2 ≤ y2 := by dsimp [y2]; clear * - hgv_geL hxa_le hxb_lt hL12; omega
    have hw2_ge1 : 1 ≤ w2 := by dsimp [w2, y2]; clear * - hlt_y2; omega
    have hy2w2 : y2 + w2 = zB := by dsimp [w2, y2]; clear * - hlt_y2; omega
    have hsum0 : y1 + y2 = gv + gv := by dsimp [y1, y2]; clear * - hgv_geL hxb_lt hxa_le hL12; omega
    have hT2_sum : w2 + B2.sum = C2.sum := by
      simp only [B2, C2, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
      have h1 : (r - 1) * gv + gv = r * gv := by
        have : (r - 1) + 1 = r := by clear * - hr1; omega
        calc (r - 1) * gv + gv = ((r - 1) + 1) * gv := by ring
          _ = r * gv := by rw [this]
      dsimp [w2, y2]; clear * - hsum_zB h1 hlt_y2 hxb_lt hxa_le hgv_geL hL12; omega
    have ht2 : HasMultiTree C2.sum (w2 ::ₘ B2) C2 :=
      nodiv_to_hasMultiTree hw2_ge1 Multiset.cons_ne_zero hB2_pos hC2_pos hT2_sum rfl
        (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self x_b _)))
        (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self x_a _))) hT2_le hnd_ba
    have hB_c4 : B = (y1 + w1) ::ₘ (y2 + w2) ::ₘ (0 + B2) := by rw [hy1w1, hy2w2, zero_add]; exact hB_eq
    have hC_c4 : C = gv ::ₘ gv ::ₘ (C1 + C2) := by
      rw [hC_eq, hC_split]; dsimp [C1, C2]; simp only [← Multiset.singleton_add]; abel
    have hd_eq : y1 + y2 + w1 + C2.sum = d := by
      have hc := congrArg Multiset.sum hC_c4
      rw [hC_sum, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_add, hC1_sum] at hc
      clear * - hc hsum0; omega
    have hd2_ge : B2.card + C2.card ≤ C2.sum := by
      have h1 := multiset_sum_ge_mul_card_comm hB2_3
      have h2 := multiset_sum_ge_mul_card_comm hC2_3
      clear * - h1 h2 hT2_sum; omega
    exact glue_c4_yy hy1_ge2 hy2_ge2 (by clear * - hgv_geL hL12; omega) (by clear * - hgv_geL hL12; omega)
      hsum0 hB_c4 hC_c4 hd_eq hpq_s hC1_c hT2_c hd1_ge hd2_ge ht1 ht2

/-- Helper: split `Bp + Cp = xi ::ₘ xj ::ₘ xk ::ₘ M_rem` into `(p1B, p1C)` for `{xj, xk}`,
    `(p2B_x, p2C_x)` for `{xi}`, and `(B_L, C_L)` for `M_rem`. -/

private lemma triple_split_sides {xi xj xk : ℕ} {Bp Cp M_rem : Multiset ℕ}
    (hM : Bp + Cp = xi ::ₘ xj ::ₘ xk ::ₘ M_rem) :
    ∃ p1B p1C p2B_x p2C_x B_L C_L : Multiset ℕ,
      Bp = p1B + p2B_x + B_L ∧ Cp = p1C + p2C_x + C_L ∧
      p1B + p1C = xj ::ₘ xk ::ₘ 0 ∧ p2B_x + p2C_x = xi ::ₘ 0 ∧
      B_L + C_L = M_rem := by
  have hmem : ∀ (u : ℕ) (S1 S2 R : Multiset ℕ), S1 + S2 = u ::ₘ R →
      ∃ uB uC S1' S2' : Multiset ℕ,
        S1 = uB + S1' ∧ S2 = uC + S2' ∧ uB + uC = u ::ₘ 0 ∧ S1' + S2' = R := by
    intro u S1 S2 R hEq
    have hu : u ∈ S1 + S2 := by rw [hEq]; exact Multiset.mem_cons_self u R
    rcases Multiset.mem_add.mp hu with h1 | h2
    · refine ⟨u ::ₘ 0, 0, S1.erase u, S2, by rw [Multiset.cons_add, zero_add, Multiset.cons_erase h1],
        (zero_add S2).symm, add_zero _, ?_⟩
      have : u ::ₘ (S1.erase u + S2) = u ::ₘ R := by rw [← hEq, ← Multiset.cons_add, Multiset.cons_erase h1]
      exact (Multiset.cons_inj_right u).mp this
    · refine ⟨0, u ::ₘ 0, S1, S2.erase u, (zero_add S1).symm,
        by rw [Multiset.cons_add, zero_add, Multiset.cons_erase h2], zero_add _, ?_⟩
      have : u ::ₘ (S1 + S2.erase u) = u ::ₘ R := by rw [← hEq, ← Multiset.add_cons, Multiset.cons_erase h2]
      exact (Multiset.cons_inj_right u).mp this
  rcases hmem xi Bp Cp (xj ::ₘ xk ::ₘ M_rem) hM with ⟨iB, iC, Bp1, Cp1, hB1, hC1, hi, h1⟩
  rcases hmem xj Bp1 Cp1 (xk ::ₘ M_rem) h1 with ⟨jB, jC, Bp2, Cp2, hB2, hC2, hj, h2⟩
  rcases hmem xk Bp2 Cp2 M_rem h2 with ⟨kB, kC, B_L, C_L, hB3, hC3, hk, h3⟩
  refine ⟨jB + kB, jC + kC, iB, iC, B_L, C_L, ?_, ?_, ?_, hi, h3⟩
  · rw [hB1, hB2, hB3]; abel
  · rw [hC1, hC2, hC3]; abel
  · rw [show jB + kB + (jC + kC) = (jB + jC) + (kB + kC) by abel, hj, hk]; simp

/-- Helper: `TRIPLE` Case T1 (`¬ L ∣ gv`, i.e., `∃ xi ∈ {x1, x2, x3}, ¬ xi ∣ gv`) closes unconditionally
    via alt-glue at `(gw, zC)` (`zC = max(C_L)`). -/

private lemma solve_triple_t1 {d p q s gw gv x1 x2 x3 xi xj xk L : ℕ}
    {B C Bp Cp M_rem : Multiset ℕ}
    (hgv4 : 4 ≤ gv) (hgvw : gv ≤ gw) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hB_eq : B = gw ::ₘ Bp) (hC_eq : C = gv ::ₘ Cp)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hpq_s : p + q + s = d)
    (hBC_pq : B.card + C.card = p + q)
    (hBp3 : 3 ≤ Bp.card) (hCp3 : 3 ≤ Cp.card)
    (hB_bd : ∀ x ∈ Bp, 3 ≤ x ∧ x ≤ gw) (hC_bd : ∀ y ∈ Cp, 3 ≤ y ∧ y ≤ gv)
    (hM_eq : Bp + Cp = x1 ::ₘ x2 ::ₘ x3 ::ₘ M_rem)
    (hx1_3 : 3 ≤ x1) (h12 : x1 < x2) (h23 : x2 < x3)
    (hn12 : ¬ x1 ∣ x2) (hn13 : ¬ x1 ∣ x3) (hn23 : ¬ x2 ∣ x3)
    (hL_def : L = Nat.lcm x1 (Nat.lcm x2 x3)) (hL_bd : x2 + x3 + 4 ≤ L)
    (hM_rem_L : ∀ u ∈ M_rem, L ∣ u) (hM_rem_geL : ∀ u ∈ M_rem, L ≤ u)
    (hperm : (xi ::ₘ xj ::ₘ xk ::ₘ 0 : Multiset ℕ) = x1 ::ₘ x2 ::ₘ x3 ::ₘ 0)
    (hxi_nd_gv : ¬ xi ∣ gv) :
    Realizable2 d p q s B C := by
  have hL12 : 12 ≤ L := by clear * - hL_bd hx1_3 h12 h23; omega
  have h1L : x1 ∣ L := by rw [hL_def]; exact Nat.dvd_lcm_left _ _
  have h2L : x2 ∣ L := by rw [hL_def]; exact dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)
  have h3L : x3 ∣ L := by rw [hL_def]; exact dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _)
  have hx_mem3 : ∀ u, u ∈ x1 ::ₘ x2 ::ₘ x3 ::ₘ 0 → (u = x1 ∨ u = x2 ∨ u = x3) := fun u hu => by
    rcases Multiset.mem_cons.mp hu with rfl | h
    · exact Or.inl rfl
    · rcases Multiset.mem_cons.mp h with rfl | h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Multiset.mem_singleton.mp h))
  have hxi_3 := hx_mem3 xi (by rw [← hperm]; exact Multiset.mem_cons_self _ _)
  have hxj_3 := hx_mem3 xj (by rw [← hperm]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
  have hxk_3 := hx_mem3 xk (by rw [← hperm]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
  have hxi_le : xi ≤ x3 := by rcases hxi_3 with rfl | rfl | rfl <;> (clear * - h12 h23; omega)
  have hxj_le : xj ≤ x3 := by rcases hxj_3 with rfl | rfl | rfl <;> (clear * - h12 h23; omega)
  have hxk_le : xk ≤ x3 := by rcases hxk_3 with rfl | rfl | rfl <;> (clear * - h12 h23; omega)
  have hxi_ge3 : 3 ≤ xi := by rcases hxi_3 with rfl | rfl | rfl <;> (clear * - hx1_3 h12 h23; omega)
  have hxj_ge3 : 3 ≤ xj := by rcases hxj_3 with rfl | rfl | rfl <;> (clear * - hx1_3 h12 h23; omega)
  have hxk_ge3 : 3 ≤ xk := by rcases hxk_3 with rfl | rfl | rfl <;> (clear * - hx1_3 h12 h23; omega)
  have hnodup3 : (xi ::ₘ xj ::ₘ xk ::ₘ 0).Nodup := by
    rw [hperm]; simp only [Multiset.nodup_cons, Multiset.mem_cons, Multiset.notMem_zero, or_false]
    exact ⟨by clear * - h12 h23; omega, by clear * - h23; omega, by simp⟩
  have hne_ij : xi ≠ xj := fun h => (Multiset.nodup_cons.mp hnodup3).1 (h ▸ Multiset.mem_cons_self _ _)
  have hne_ik : xi ≠ xk := fun h => (Multiset.nodup_cons.mp hnodup3).1 (h ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
  have hne_jk : xj ≠ xk := fun h => (Multiset.nodup_cons.mp (Multiset.nodup_cons.mp hnodup3).2).1 (h ▸ Multiset.mem_cons_self _ _)
  have hnd_pair : ∀ a b, (a = x1 ∨ a = x2 ∨ a = x3) → (b = x1 ∨ b = x2 ∨ b = x3) → a ≠ b → ¬ a ∣ b := by
    intro a b ha hb hne hd
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact hne rfl
    · exact hn12 hd
    · exact hn13 hd
    · have := Nat.le_of_dvd (by clear * - hx1_3; omega) hd; clear * - this h12; omega
    · exact hne rfl
    · exact hn23 hd
    · have := Nat.le_of_dvd (by clear * - hx1_3; omega) hd; clear * - this h12 h23; omega
    · have := Nat.le_of_dvd (by clear * - hx1_3 h12; omega) hd; clear * - this h23; omega
    · exact hne rfl
  have hjk_sum_bd : xj + xk + 4 ≤ L := by
    rcases hxj_3 with rfl | rfl | rfl <;> rcases hxk_3 with rfl | rfl | rfl <;> (first | exact absurd rfl hne_jk | (clear * - hL_bd h12 h23; omega))
  have hM_perm : Bp + Cp = xi ::ₘ xj ::ₘ xk ::ₘ M_rem := by
    have h1 : x1 ::ₘ x2 ::ₘ x3 ::ₘ M_rem = (x1 ::ₘ x2 ::ₘ x3 ::ₘ 0) + M_rem := by simp only [← Multiset.singleton_add]; abel
    have h2 : xi ::ₘ xj ::ₘ xk ::ₘ M_rem = (xi ::ₘ xj ::ₘ xk ::ₘ 0) + M_rem := by simp only [← Multiset.singleton_add]; abel
    rw [hM_eq, h1, ← hperm, ← h2]
  rcases triple_split_sides hM_perm with ⟨p1B, p1C, p2B_x, p2C_x, B_L, C_L, hBp_s, hCp_s, hp1_eq, hp2x_eq, hML⟩
  have hB_L_L : ∀ u ∈ B_L, L ∣ u := fun u hu => hM_rem_L u (by rw [← hML]; exact Multiset.mem_add.mpr (Or.inl hu))
  have hC_L_L : ∀ u ∈ C_L, L ∣ u := fun u hu => hM_rem_L u (by rw [← hML]; exact Multiset.mem_add.mpr (Or.inr hu))
  have hB_L_geL : ∀ u ∈ B_L, L ≤ u := fun u hu => hM_rem_geL u (by rw [← hML]; exact Multiset.mem_add.mpr (Or.inl hu))
  have hC_L_geL : ∀ u ∈ C_L, L ≤ u := fun u hu => hM_rem_geL u (by rw [← hML]; exact Multiset.mem_add.mpr (Or.inr hu))
  -- C_L ≠ 0 (else Cp.sum ≤ x1 + x2 + x3 < 3*L ≤ Bp.sum, contradicting Bp.sum ≤ Cp.sum!)
  have hC_L_ne : C_L ≠ 0 := by
    intro h0
    have hCp_le : Cp.sum ≤ x1 + x2 + x3 := by
      have hsub : p1C + p2C_x ≤ x1 ::ₘ x2 ::ₘ x3 ::ₘ 0 := by
        rw [← hperm]
        have : xi ::ₘ xj ::ₘ xk ::ₘ 0 = (p1B + p2B_x) + (p1C + p2C_x) := by
          rw [show (p1B + p2B_x) + (p1C + p2C_x) = (p1B + p1C) + (p2B_x + p2C_x) by abel, hp1_eq, hp2x_eq]
          simp only [← Multiset.singleton_add]; abel
        rw [this]; exact Multiset.le_add_left _ _
      rcases Multiset.le_iff_exists_add.mp hsub with ⟨Rsub, hRsub⟩
      have hle_sum : (p1C + p2C_x).sum ≤ (x1 ::ₘ x2 ::ₘ x3 ::ₘ 0).sum := calc
        (p1C + p2C_x).sum ≤ (p1C + p2C_x).sum + Rsub.sum := Nat.le_add_right _ _
        _ = (p1C + p2C_x + Rsub).sum := (Multiset.sum_add _ _).symm
        _ = (x1 ::ₘ x2 ::ₘ x3 ::ₘ 0).sum := by rw [← hRsub]
      simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at hle_sum
      rw [hCp_s, h0, add_zero]; clear * - hle_sum; omega
    have hBp_c : 3 ≤ B_L.card := by
      have hCp_x3 : (p1C + p2C_x).card = Cp.card := by
        have := congrArg Multiset.card hCp_s; rw [h0, Multiset.card_add, Multiset.card_zero, add_zero] at this; exact this.symm
      have htot_x : (p1B + p2B_x).card + (p1C + p2C_x).card = 3 := by
        have := congrArg Multiset.card (show (p1B + p2B_x) + (p1C + p2C_x) = x1 ::ₘ x2 ::ₘ x3 ::ₘ 0 by
          rw [show (p1B + p2B_x) + (p1C + p2C_x) = (p1B + p1C) + (p2B_x + p2C_x) by abel, hp1_eq, hp2x_eq, ← hperm]
          simp only [← Multiset.singleton_add]; abel)
        simpa using this
      have hBp_x0 : (p1B + p2B_x).card = 0 := by clear * - hCp_x3 hCp3 htot_x; omega
      have h1 := congrArg Multiset.card hBp_s; rw [Multiset.card_add, hBp_x0, zero_add] at h1
      clear * - h1 hBp3; omega
    have hBp_ge : 3 * L ≤ Bp.sum := by
      have h1 := multiset_sum_ge_mul_card_comm hB_L_geL
      have h2 : 3 * L ≤ L * B_L.card := calc 3 * L ≤ B_L.card * L := Nat.mul_le_mul_right L hBp_c
        _ = L * B_L.card := mul_comm B_L.card L
      have h3 : B_L.sum ≤ Bp.sum := by rw [hBp_s, Multiset.sum_add]; omega
      clear * - h1 h2 h3; omega
    have hBp_le_Cp : Bp.sum ≤ Cp.sum := by
      have hb := congrArg Multiset.sum hB_eq; have hc := congrArg Multiset.sum hC_eq
      rw [hB_sum, Multiset.sum_cons] at hb; rw [hC_sum, Multiset.sum_cons] at hc
      clear * - hb hc hgvw; omega
    clear * - hBp_ge hBp_le_Cp hCp_le hL_bd hx1_3 h12 h23; omega
  -- Pick zC = max(C_L)!
  set C_Ls := C_L.sort (· ≤ ·)
  have hCLs_pos : 0 < C_Ls.length := by rw [Multiset.length_sort]; exact Multiset.card_pos.mpr hC_L_ne
  set zC := C_Ls[C_Ls.length - 1]'(by clear * - hCLs_pos; omega)
  have hzC_mem : zC ∈ C_L := (Multiset.mem_sort (· ≤ ·)).mp (List.getElem_mem (l := C_Ls) (n := C_Ls.length - 1) (by clear * - hCLs_pos; omega))
  have hzC_max : ∀ u ∈ C_L, u ≤ zC := fun u hu => by
    have hu' : u ∈ C_Ls := (Multiset.mem_sort (· ≤ ·)).mpr hu
    rcases List.mem_iff_getElem.mp hu' with ⟨i, hi, rfl⟩
    have hsortC : C_Ls.Pairwise (· ≤ ·) := Multiset.pairwise_sort C_L (· ≤ ·)
    exact list_getElem_mono_of_pairwise hsortC (by clear * - hi; omega) (by clear * - hCLs_pos; omega)
  have hzC_L : L ∣ zC := hC_L_L zC hzC_mem
  have hzC_geL : L ≤ zC := hC_L_geL zC hzC_mem
  have hzC_lt_gv : zC < gv := by
    have hle : zC ≤ gv := (hC_bd zC (by rw [hCp_s]; exact Multiset.mem_add.mpr (Or.inr hzC_mem))).2
    have hne : zC ≠ gv := fun h => hxi_nd_gv (h ▸ dvd_trans (by rcases hxi_3 with rfl | rfl | rfl; exact h1L; exact h2L; exact h3L) hzC_L)
    clear * - hle hne; omega
  -- Alt-glue at (gw, zC): Cp' = gv ::ₘ Cp.erase zC = p1C + (gv ::ₘ p2C_x) + C_L.erase zC!
  set C_L' := C_L.erase zC
  set Cp' := gv ::ₘ Cp.erase zC
  have hCp_zC : Cp = zC ::ₘ (p1C + p2C_x + C_L') := by
    rw [hCp_s, ← Multiset.cons_erase hzC_mem]; simp only [← Multiset.singleton_add]; abel
  have hCp'_eq : Cp' = p1C + (gv ::ₘ p2C_x) + C_L' := by
    dsimp [Cp']; rw [hCp_zC, Multiset.erase_cons_head]; simp only [← Multiset.singleton_add]; abel
  have hC_alt : C = zC ::ₘ Cp' := by
    rw [hC_eq, hCp_zC, Multiset.cons_swap]; dsimp [Cp']; rw [hCp_zC, Multiset.erase_cons_head]
  have hM'_eq : Bp + Cp' = gv ::ₘ xi ::ₘ xj ::ₘ xk ::ₘ (B_L + C_L') := by
    rw [hBp_s, hCp'_eq]
    have h1 : p1B + p2B_x + B_L + (p1C + (gv ::ₘ p2C_x) + C_L') =
        gv ::ₘ ((p2B_x + p2C_x) + (p1B + p1C) + (B_L + C_L')) := by simp only [← Multiset.singleton_add]; abel
    rw [h1, hp1_eq, hp2x_eq]; simp only [← Multiset.singleton_add]; abel
  have hBC'_geL : ∀ u ∈ B_L + C_L', L ≤ u := fun u hu => by
    rcases Multiset.mem_add.mp hu with h | h; exact hB_L_geL u h; exact hC_L_geL u (Multiset.mem_of_mem_erase h)
  have hnd_jk' : NoDivIn (Bp + Cp') xj xk := fun g hg ⟨hgj, hgk⟩ => by
    rw [hM'_eq] at hg
    rcases Multiset.mem_cons.mp hg with rfl | hg
    · have := Nat.le_of_dvd (by clear * - hxj_ge3; omega) hgj
      clear * - this hxj_le hL_bd hzC_geL hzC_lt_gv hx1_3 h12; omega
    · rcases Multiset.mem_cons.mp hg with rfl | hg
      · exact hnd_pair g xj hxi_3 hxj_3 hne_ij hgj
      · rcases Multiset.mem_cons.mp hg with rfl | hg
        · exact hnd_pair g xk hxj_3 hxk_3 hne_jk hgk
        · rcases Multiset.mem_cons.mp hg with rfl | hg
          · exact hnd_pair g xj hxk_3 hxj_3 (Ne.symm hne_jk) hgj
          · have hgle := Nat.le_of_dvd (by clear * - hxj_ge3; omega) hgj
            have hgL := hBC'_geL g hg; clear * - hgL hgle hxj_le hL_bd hx1_3 h12; omega
  have hnd_iv' : NoDivIn (Bp + Cp') xi gv := fun g hg ⟨hgi, hgv⟩ => by
    rw [hM'_eq] at hg
    rcases Multiset.mem_cons.mp hg with rfl | hg
    · have := Nat.le_of_dvd (by clear * - hxi_ge3; omega) hgi
      clear * - this hxi_le hL_bd hzC_geL hzC_lt_gv hx1_3 h12; omega
    · rcases Multiset.mem_cons.mp hg with rfl | hg
      · exact hxi_nd_gv hgv
      · rcases Multiset.mem_cons.mp hg with rfl | hg
        · exact hnd_pair g xi hxj_3 hxi_3 (Ne.symm hne_ij) hgi
        · rcases Multiset.mem_cons.mp hg with rfl | hg
          · exact hnd_pair g xi hxk_3 hxi_3 (Ne.symm hne_ik) hgi
          · have hgle := Nat.le_of_dvd (by clear * - hxi_ge3; omega) hgi
            have hgL := hBC'_geL g hg; clear * - hgL hgle hxi_le hL_bd hx1_3 h12; omega
  have hBL_bd : ∀ x ∈ B_L, 3 ≤ x ∧ x ≤ gw := fun x hx => hB_bd x (by rw [hBp_s]; exact Multiset.mem_add.mpr (Or.inr hx))
  have hCL'_bd : ∀ y ∈ C_L', 3 ≤ y ∧ y ≤ zC := fun y hy =>
    ⟨by have := hC_L_geL y (Multiset.mem_of_mem_erase hy); clear * - this hL12; omega,
     hzC_max y (Multiset.mem_of_mem_erase hy)⟩
  have hB'_ge3 : ∀ x ∈ Bp, 3 ≤ x := fun x hx => (hB_bd x hx).1
  have hC'_ge3 : ∀ y ∈ Cp', 3 ≤ y := fun y hy => by
    rcases Multiset.mem_cons.mp hy with rfl | hy
    · clear * - hgv4; omega
    · exact (hC_bd y (Multiset.mem_of_mem_erase hy)).1
  have hp1_card : p1B.card + p1C.card = 2 := by have := congrArg Multiset.card hp1_eq; simpa using this
  have hp2_card : p2B_x.card + (gv ::ₘ p2C_x).card = 2 := by
    have := congrArg Multiset.card hp2x_eq; simp only [Multiset.card_cons, Multiset.card_add, Multiset.card_zero] at this ⊢; omega
  have hcard_tot : B_L.card + C_L'.card + 6 = p + q := by
    have h1 := congrArg Multiset.card (show B = gw ::ₘ (p1B + p2B_x + B_L) by rw [hB_eq, hBp_s])
    have h2 := congrArg Multiset.card (show C = zC ::ₘ (p1C + (gv ::ₘ p2C_x) + C_L') by rw [hC_alt, hCp'_eq])
    have h3 : p2B_x.card + p2C_x.card = 1 := by have := congrArg Multiset.card hp2x_eq; simpa using this
    simp only [Multiset.card_cons, Multiset.card_add] at h1 h2
    clear * - h1 h2 hp1_card h3 hBC_pq; omega
  have hBs : gw + p1B.sum + p2B_x.sum + B_L.sum = d := by
    have hb := congrArg Multiset.sum (show B = gw ::ₘ (p1B + p2B_x + B_L) by rw [hB_eq, hBp_s])
    rw [hB_sum] at hb; simp only [Multiset.sum_cons, Multiset.sum_add] at hb; clear * - hb; omega
  have hCs : zC + p1C.sum + (gv + p2C_x.sum) + C_L'.sum = d := by
    have hc := congrArg Multiset.sum (show C = zC ::ₘ (p1C + (gv ::ₘ p2C_x) + C_L') by rw [hC_alt, hCp'_eq])
    rw [hC_sum] at hc; simp only [Multiset.sum_cons, Multiset.sum_add] at hc; clear * - hc; omega
  have hp1_sum : p1B.sum + p1C.sum = xj + xk := by
    have := congrArg Multiset.sum hp1_eq; simpa using this
  have hp2_sum : p2B_x.sum + p2C_x.sum = xi := by
    have := congrArg Multiset.sum hp2x_eq; simpa using this
  set Lb := B_L.sort (· ≤ ·); set Lc := C_L'.sort (· ≤ ·)
  have hLb_len : Lb.length = B_L.card := Multiset.length_sort (· ≤ ·)
  have hLc_len : Lc.length = C_L'.card := Multiset.length_sort (· ≤ ·)
  set k_lo := p - 3 - min (p - 3) C_L'.card
  set k_hi := min (p - 3) B_L.card
  have hk_lohi : k_lo ≤ k_hi := by dsimp [k_lo, k_hi]; clear * - hcard_tot hp4 hpq; omega
  -- 1) L_p(k_hi) ≤ gw - 2 unconditionally!
  have hP_hi : (p1C.sum + minSum Lc (p - 3 - k_hi) : ℤ) - (p1B.sum + maxSum Lb k_hi : ℤ) ≤ (gw : ℤ) - 2 := by
    by_cases hle : p - 3 ≤ B_L.card
    · have hkh : k_hi = p - 3 := Nat.min_eq_left hle
      rw [hkh, Nat.sub_self]; simp only [minSum, List.take_zero, List.sum_nil]
      clear * - hp1_sum hjk_sum_bd hzC_geL hzC_lt_gv hgvw; omega
    · have hlt : B_L.card < p - 3 := by clear * - hle; omega
      have hkh : k_hi = B_L.card := Nat.min_eq_right (by clear * - hlt; omega)
      rw [hkh]
      have hLb_all : maxSum Lb B_L.card = B_L.sum := by
        unfold maxSum; rw [hLb_len, Nat.sub_self, List.drop_zero, ← Multiset.sum_coe, Multiset.sort_eq]
      rw [hLb_all]
      have hr_le : p - 3 - B_L.card ≤ C_L'.card := by clear * - hcard_tot hlt hp4 hpq; omega
      have hsum_Lc : minSum Lc (p - 3 - B_L.card) + maxSum Lc (C_L'.card - (p - 3 - B_L.card)) = C_L'.sum :=
        minSum_add_maxSum_eq_sum (M := C_L') hr_le
      clear * - hBs hCs hsum_Lc hp1_sum hp2_sum hxi_le hzC_geL hL_bd hx1_3 h12 hgv4; omega
  -- 2) U_p(k_lo) ≥ -(zC - 2) unconditionally!
  have hQ_lo : -((zC : ℤ) - 2) ≤ (p1C.sum + maxSum Lc (p - 3 - k_lo) : ℤ) - (p1B.sum + minSum Lb k_lo : ℤ) := by
    by_cases hle : p - 3 ≤ C_L'.card
    · have hkl : k_lo = 0 := by dsimp [k_lo]; rw [Nat.min_eq_left hle, Nat.sub_self]
      rw [hkl, Nat.sub_zero]; simp only [minSum, List.take_zero, List.sum_nil]
      clear * - hp1_sum hjk_sum_bd hzC_geL; omega
    · have hlt : C_L'.card < p - 3 := by clear * - hle; omega
      have hkl : k_lo = p - 3 - C_L'.card := by dsimp [k_lo]; rw [Nat.min_eq_right (by clear * - hlt; omega)]
      have hr_eq : p - 3 - k_lo = C_L'.card := by rw [hkl]; clear * - hlt; omega
      rw [hr_eq]
      have hLc_all : maxSum Lc C_L'.card = C_L'.sum := by
        unfold maxSum; rw [hLc_len, Nat.sub_self, List.drop_zero, ← Multiset.sum_coe, Multiset.sort_eq]
      rw [hLc_all]
      have hk_le : k_lo ≤ B_L.card := by rw [hkl]; clear * - hcard_tot hlt hp4 hpq; omega
      have hsum_Lb : minSum Lb k_lo + maxSum Lb (B_L.card - k_lo) = B_L.sum :=
        minSum_add_maxSum_eq_sum (M := B_L) hk_le
      have hrem_pos : 1 ≤ B_L.card - k_lo := by rw [hkl]; clear * - hcard_tot hlt hp4 hpq; omega
      have hmax_geL : L ≤ maxSum Lb (B_L.card - k_lo) := by
        unfold maxSum
        have hdrop_ne : 0 < (Lb.drop (Lb.length - (B_L.card - k_lo))).length := by
          rw [List.length_drop, hLb_len]; clear * - hk_le hrem_pos; omega
        have hmem := List.getElem_mem (l := Lb.drop (Lb.length - (B_L.card - k_lo))) (n := 0) hdrop_ne
        have hL_le := hB_L_geL _ ((Multiset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_drop hmem))
        exact le_trans hL_le (List.le_sum_of_mem hmem)
      clear * - hBs hCs hsum_Lb hmax_geL hp1_sum hp2_sum hxi_le hL_bd hx1_3 h12 hgvw; omega
  -- 3) Run 1D Helly -> overlap or jump!
  rcases helly_1d_or_jump hk_lohi
      (fun k => (p1C.sum + minSum Lc (p - 3 - k) : ℤ) - (p1B.sum + maxSum Lb k : ℤ) ≤ (gw : ℤ) - 2)
      (fun k => -((zC : ℤ) - 2) ≤ (p1C.sum + maxSum Lc (p - 3 - k) : ℤ) - (p1B.sum + minSum Lb k : ℤ))
      hP_hi hQ_lo with ⟨k, hk_lo', hk_hi', hLk, hUk⟩ | ⟨k, hk_lo', hk_lt', hnotP, hnotQ⟩
  · -- Overlap at k! Both ties close via close_tie_wv_via_tt / close_tie0_via_tt since zC < gv ≤ gw and xi, xj ≤ zC - 4!
    have hp1_le : xj ::ₘ xk ::ₘ 0 ≤ p1B + p1C := by rw [hp1_eq]
    have hp2_le : xi ::ₘ gv ::ₘ 0 ≤ p2B_x + (gv ::ₘ p2C_x) := by
      rw [Multiset.add_cons, hp2x_eq, Multiset.cons_swap]
    have hgv_lt : zC < gw := lt_of_lt_of_le hzC_lt_gv hgvw
    have hxj_lt : xj ≤ zC - 2 := by clear * - hxj_le hL_bd hzC_geL hx1_3 h12; omega
    have hxi_lt : xi ≤ zC - 2 := by clear * - hxi_le hL_bd hzC_geL hx1_3 h12; omega
    have hcards_mk : ∀ (B1f B2f C1f C2f : Multiset ℕ), B_L = B1f + B2f → C_L' = C1f + C2f →
        B1f.card = k → C1f.card = p - 3 - k →
        ((p1B + B1f).card + (p1C + C1f).card + 1 = p ∧
          (p2B_x + B2f).card + ((gv ::ₘ p2C_x) + C2f).card + 1 = q) ∨
        ((p1B + B1f).card + (p1C + C1f).card + 1 = q ∧
          (p2B_x + B2f).card + ((gv ::ₘ p2C_x) + C2f).card + 1 = p) := by
      intro B1f B2f C1f C2f hBsp hCsp hB1c hC1c
      have h1 : (p1B + B1f).card + (p1C + C1f).card + 1 = p := by
        simp only [Multiset.card_add, hB1c, hC1c]
        have := le_trans hk_hi' (Nat.min_le_left _ _); clear * - hp1_card this hp4; omega
      have htot : (p1B + B1f).card + (p1C + C1f).card + 1 + ((p2B_x + B2f).card + ((gv ::ₘ p2C_x) + C2f).card + 1) = p + q := by
        have hB2c := congrArg Multiset.card hBsp; have hC2c := congrArg Multiset.card hCsp
        have hp2c' : p2B_x.card + p2C_x.card = 1 := by have := congrArg Multiset.card hp2x_eq; simpa using this
        simp only [Multiset.card_add, Multiset.card_cons] at hB2c hC2c ⊢
        clear * - hB2c hC2c hcard_tot hp1_card hp2c'; omega
      exact Or.inl ⟨h1, by clear * - h1 htot; omega⟩
    exact solve_2pair_gen_overlap (by clear * - hzC_geL hL12; omega) (le_of_lt hgv_lt) hp4 hpq (Or.inl rfl)
      hB_eq hC_alt hBp_s hCp'_eq hB_sum hC_sum hpq_s hBC_pq hB'_ge3 hC'_ge3 hBL_bd hCL'_bd
      hp1_card hp2_card hp1_le hnd_jk' hp2_le hnd_iv'
      (le_trans hk_hi' (Nat.min_le_right _ _))
      (by dsimp [k_lo] at hk_lo'; clear * - hk_lo'; omega)
      (le_trans hk_hi' (Nat.min_le_left _ _)) hLk hUk
      (fun B1f B2f C1f C2f hBsp hCsp hB1c hC1c _ hdiff => by
        -- Direct `multiTree_edge_tt_star_left`/`right` with `t = xi ≤ zC - 2` since `gv > zC` is in `C2`.
        set B1 := p1B + B1f; set B2 := p2B_x + B2f; set C1 := p1C + C1f; set C2 := (gv ::ₘ p2C_x) + C2f
        have hBp_sp : Bp = B1 + B2 := by rw [hBp_s, hBsp]; dsimp [B1, B2]; abel
        have hCp_sp : Cp' = C1 + C2 := by rw [hCp'_eq, hCsp]; dsimp [C1, C2]; abel
        have hB2_sum_eq : B2.sum = C2.sum := by
          have hb := congrArg Multiset.sum (show B = gw ::ₘ (B1 + B2) by rw [hB_eq, hBp_sp])
          have hc := congrArg Multiset.sum (show C = zC ::ₘ (C1 + C2) by rw [hC_alt, hCp_sp])
          rw [hB_sum, Multiset.sum_cons, Multiset.sum_add] at hb
          rw [hC_sum, Multiset.sum_cons, Multiset.sum_add] at hc
          clear * - hb hc hdiff; omega
        have hB2_pos : ∀ x ∈ B2, 0 < x := fun x hx => by have := hB'_ge3 x (by rw [hBp_sp]; exact Multiset.mem_add.mpr (Or.inr hx)); omega
        have hC2_pos : ∀ y ∈ C2, 0 < y := fun y hy => by have := hC'_ge3 y (by rw [hCp_sp]; exact Multiset.mem_add.mpr (Or.inr hy)); omega
        have hC2_ne : C2 ≠ 0 := by dsimp [C2]; rw [Multiset.cons_add]; exact Multiset.cons_ne_zero
        have hB2_ne : B2 ≠ 0 := by
          intro h0; have hC2s : C2.sum = 0 := by rw [← hB2_sum_eq, h0, Multiset.sum_zero]
          have : gv ≤ C2.sum := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) gv (by dsimp [C2]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
          clear * - hC2s this hgv4; omega
        have hT2_le : B2 + C2 ≤ Bp + Cp' := by rw [hBp_sp, hCp_sp]; exact add_le_add (Multiset.le_add_left _ _) (Multiset.le_add_left _ _)
        have hxi_in : xi ∈ B2 + C2 := by
          dsimp [B2, C2]; rw [show p2B_x + B2f + ((gv ::ₘ p2C_x) + C2f) = (p2B_x + (gv ::ₘ p2C_x)) + (B2f + C2f) by abel]
          exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_of_le hp2_le (Multiset.mem_cons_self _ _)))
        have hgv_in : gv ∈ B2 + C2 := by
          dsimp [B2, C2]; rw [show p2B_x + B2f + ((gv ::ₘ p2C_x) + C2f) = (p2B_x + (gv ::ₘ p2C_x)) + (B2f + C2f) by abel]
          exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_of_le hp2_le (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))))
        have hmt2 : HasMultiTree B2.sum B2 C2 :=
          hasMultiTree_of_gcd_not_mem hB2_ne hC2_ne hB2_pos hC2_pos rfl hB2_sum_eq.symm
            (fun hg => hnd_iv' _ (Multiset.mem_of_le hT2_le hg) ⟨Multiset.gcd_dvd hxi_in, Multiset.gcd_dvd hgv_in⟩)
        have hsum_pos : 1 ≤ B2.sum := by
          rw [hB2_sum_eq]
          have hgv_C2 : gv ∈ C2 := Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))
          have := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) gv hgv_C2
          clear * - this hgv4; omega
        have ht2 : HasMultiTreeEdgeAt (B2.sum + xi + 1) ((xi + 1) ::ₘ B2) ((xi + 1) ::ₘ C2) (xi + 1) (xi + 1) := by
          rcases Multiset.mem_add.mp hxi_in with hB | hC
          · exact multiTree_edge_tt_star_left (by clear * - hxi_ge3; omega) hsum_pos hB hmt2
          · exact multiTree_edge_tt_star_right (by clear * - hxi_ge3; omega) hsum_pos hC hmt2
        set w2 := xi + 1; set v2 := xi + 1; set w1 := gw - w2; set v1 := zC - v2
        have hw1_ge : 1 ≤ w1 := by dsimp [w1, w2]; clear * - hxi_lt hgv_lt hzC_geL hL12; omega
        have hv1_ge : 1 ≤ v1 := by dsimp [v1, v2]; clear * - hxi_lt hzC_geL hL12; omega
        have hgw_eq : w1 + w2 = gw := by dsimp [w1, w2]; clear * - hxi_lt hgv_lt hzC_geL hL12; omega
        have hgv_eq : v1 + v2 = zC := by dsimp [v1, v2]; clear * - hxi_lt hzC_geL hL12; omega
        have hbal1 : w1 + B1.sum = v1 + C1.sum := by clear * - hgw_eq hgv_eq hdiff; omega
        have hB1_pos : ∀ x ∈ B1, 0 < x := fun x hx => by have := hB'_ge3 x (by rw [hBp_sp]; exact Multiset.mem_add.mpr (Or.inl hx)); omega
        have hC1_pos : ∀ y ∈ C1, 0 < y := fun y hy => by have := hC'_ge3 y (by rw [hCp_sp]; exact Multiset.mem_add.mpr (Or.inl hy)); omega
        have hB1_2 : ∀ x ∈ B1, 2 ≤ x := fun x hx => by have := hB'_ge3 x (by rw [hBp_sp]; exact Multiset.mem_add.mpr (Or.inl hx)); omega
        have hC1_2 : ∀ y ∈ C1, 2 ≤ y := fun y hy => by have := hC'_ge3 y (by rw [hCp_sp]; exact Multiset.mem_add.mpr (Or.inl hy)); omega
        have hB2_2 : ∀ x ∈ B2, 2 ≤ x := fun x hx => by have := hB'_ge3 x (by rw [hBp_sp]; exact Multiset.mem_add.mpr (Or.inr hx)); omega
        have hC2_2 : ∀ y ∈ C2, 2 ≤ y := fun y hy => by have := hC'_ge3 y (by rw [hCp_sp]; exact Multiset.mem_add.mpr (Or.inr hy)); omega
        have hT1_le : B1 + C1 ≤ Bp + Cp' := by rw [hBp_sp, hCp_sp]; exact add_le_add (Multiset.le_add_right _ _) (Multiset.le_add_right _ _)
        have hp1_in : xj ∈ B1 + C1 ∧ xk ∈ B1 + C1 := by
          dsimp [B1, C1]; rw [show p1B + B1f + (p1C + C1f) = (p1B + p1C) + (B1f + C1f) by abel]
          exact ⟨Multiset.mem_add.mpr (Or.inl (Multiset.mem_of_le hp1_le (Multiset.mem_cons_self _ _))),
            Multiset.mem_add.mpr (Or.inl (Multiset.mem_of_le hp1_le (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))))⟩
        have ht1 : HasMultiTreeEdgeAt (w1 + B1.sum) (w1 ::ₘ B1) (v1 ::ₘ C1) w1 v1 := by
          by_cases hB1_0 : B1 = 0
          · rw [hB1_0] at hbal1 ⊢; simp only [Multiset.sum_zero, add_zero] at hbal1 ⊢
            exact singleton_star_edgeAt hv1_ge hC1_pos hbal1.symm
          · by_cases hC1_0 : C1 = 0
            · rw [hC1_0] at hbal1 ⊢; simp only [Multiset.sum_zero, add_zero] at hbal1 ⊢
              exact edgeAt_cast hbal1.symm (edgeAt_symm (singleton_star_edgeAt hw1_ge hB1_pos hbal1))
            · exact hasMultiTreeEdgeAt_of_gcd_not_mem hw1_ge hv1_ge (by clear * - hgw_eq hgv_eq hgv_lt; omega)
                hB1_0 hC1_0 hB1_pos hC1_pos rfl hbal1.symm (nodiv_to_gcd_not_mem hp1_in.1 hp1_in.2 hT1_le hnd_jk' _)
        have hd_eq : (w1 + B1.sum) + (B2.sum + xi + 1) = d := by
          have hb := congrArg Multiset.sum (show B = gw ::ₘ (B1 + B2) by rw [hB_eq, hBp_sp])
          rw [hB_sum, Multiset.sum_cons, Multiset.sum_add] at hb; clear * - hb hgw_eq; omega
        exact solve_2edge_of_edgeAt (by rw [hgw_eq, hB_eq, hBp_sp]) (by rw [hgv_eq, hC_alt, hCp_sp])
          hd_eq hpq_s (hcards_mk B1f B2f C1f C2f hBsp hCsp hB1c hC1c)
          (face_le_d_of_ge2 hw1_ge hv1_ge hB1_2 hC1_2 rfl hbal1.symm)
          (face_le_d_of_ge2 (show 1 ≤ xi + 1 by omega) (show 1 ≤ xi + 1 by omega) hB2_2 hC2_2
            (by dsimp only [B2]; omega) (by dsimp only [B2, C2] at hB2_sum_eq ⊢; clear * - hB2_sum_eq; omega)) ht1 ht2)
      (fun B1f B2f C1f C2f hBsp hCsp hB1c hC1c hbal => by
        -- B1.sum = C1.sum is IMPOSSIBLE mod L (xj ≠ xk, |sc0 - sb0| ≤ xj + xk ≤ L - 4)!
        exfalso
        have hL_B1f : L ∣ B1f.sum := Multiset.dvd_sum (fun x hx => hB_L_L x (by rw [hBsp]; exact Multiset.mem_add.mpr (Or.inl hx)))
        have hL_C1f : L ∣ C1f.sum := Multiset.dvd_sum (fun y hy => hC_L_L y (Multiset.mem_of_mem_erase
          (show y ∈ C_L.erase zC from by change y ∈ C_L'; rw [hCsp]; exact Multiset.mem_add.mpr (Or.inl hy))))
        rw [Multiset.sum_add, Multiset.sum_add] at hbal
        have hne_p1 : p1C.sum ≠ p1B.sum := by
          intro heq
          have h1 : p1B + p1C = xj ::ₘ xk ::ₘ 0 := hp1_eq
          have hcard : p1B.card + p1C.card = 2 := hp1_card
          by_cases hB0 : p1B.card = 0
          · have h0 := Multiset.card_eq_zero.mp hB0; rw [h0, Multiset.sum_zero] at heq; rw [h0, zero_add] at h1
            have := congrArg Multiset.sum h1; simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at this
            clear * - heq this hxj_ge3 hxk_ge3; omega
          · by_cases hC0 : p1C.card = 0
            · have h0 := Multiset.card_eq_zero.mp hC0; rw [h0, Multiset.sum_zero] at heq; rw [h0, add_zero] at h1
              have := congrArg Multiset.sum h1; simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at this
              clear * - heq this hxj_ge3 hxk_ge3; omega
            · have hB1 : p1B.card = 1 := by clear * - hcard hB0 hC0; omega
              have hC1 : p1C.card = 1 := by clear * - hcard hB0 hC0; omega
              rcases Multiset.card_eq_one.mp hB1 with ⟨u, hu⟩; rcases Multiset.card_eq_one.mp hC1 with ⟨v, hv⟩
              rw [hu, hv, Multiset.sum_singleton, Multiset.sum_singleton] at heq
              rw [hu, hv, heq, Multiset.singleton_add] at h1
              have hnd2 : (xj ::ₘ xk ::ₘ 0).Nodup := (Multiset.nodup_cons.mp hnodup3).2
              rw [← h1] at hnd2; simp at hnd2
        by_cases hle : p1B.sum ≤ p1C.sum
        · have hd : L ∣ (p1C.sum - p1B.sum) := by
            have := Nat.dvd_sub hL_B1f hL_C1f
            rwa [show B1f.sum - C1f.sum = p1C.sum - p1B.sum by clear * - hbal hle; omega] at this
          have := Nat.le_of_dvd (by clear * - hne_p1 hle; omega) hd
          clear * - this hp1_sum hjk_sum_bd; omega
        · have hd : L ∣ (p1B.sum - p1C.sum) := by
            have := Nat.dvd_sub hL_C1f hL_B1f
            rwa [show C1f.sum - B1f.sum = p1B.sum - p1C.sum by clear * - hbal hle; omega] at this
          have := Nat.le_of_dvd (by clear * - hne_p1 hle; omega) hd
          clear * - this hp1_sum hjk_sum_bd; omega)
  · -- Jump at k! Close via triple_modL_jump_close!
    have hp1_le : xj ::ₘ xk ::ₘ 0 ≤ p1B + p1C := by rw [hp1_eq]
    have hp2_le : xi ::ₘ gv ::ₘ 0 ≤ p2B_x + (gv ::ₘ p2C_x) := by
      rw [Multiset.add_cons, hp2x_eq, Multiset.cons_swap]
    have hne_p1 : p1C.sum ≠ p1B.sum := by
      intro heq
      by_cases hB0 : p1B.card = 0
      · have h0s : p1B.sum = 0 := by rw [Multiset.card_eq_zero.mp hB0, Multiset.sum_zero]
        clear * - heq h0s hp1_sum hxj_ge3 hxk_ge3; omega
      · by_cases hC0 : p1C.card = 0
        · have h0s : p1C.sum = 0 := by rw [Multiset.card_eq_zero.mp hC0, Multiset.sum_zero]
          clear * - heq h0s hp1_sum hxj_ge3 hxk_ge3; omega
        · have hB1 : p1B.card = 1 := by clear * - hp1_card hB0 hC0; omega
          have hC1 : p1C.card = 1 := by clear * - hp1_card hB0 hC0; omega
          rcases Multiset.card_eq_one.mp hB1 with ⟨u, hu⟩; rcases Multiset.card_eq_one.mp hC1 with ⟨v, hv⟩
          rw [hu, hv, Multiset.sum_singleton, Multiset.sum_singleton] at heq
          have h1 := hp1_eq; rw [hu, hv, heq, Multiset.singleton_add] at h1
          have hnd2 : (xj ::ₘ xk ::ₘ 0).Nodup := (Multiset.nodup_cons.mp hnodup3).2
          rw [← h1] at hnd2; simp at hnd2
    dsimp [Lb, Lc] at hnotP hnotQ
    exact triple_modL_jump_close (L := L) (by clear * - hzC_geL hL12; omega) (le_of_lt (lt_of_lt_of_le hzC_lt_gv hgvw))
      hp4 hpq (Or.inl rfl) hB_eq hC_alt hBp_s hCp'_eq hB_sum hC_sum hpq_s hBC_pq hB'_ge3 hC'_ge3
      hBL_bd hCL'_bd hp1_card hp2_card hp1_le hnd_jk' hp2_le hnd_iv' hL12 hzC_L hB_L_L
      (fun y hy => hC_L_L y (Multiset.mem_of_mem_erase hy)) hne_p1
      ⟨by clear * - hp1_sum hjk_sum_bd; omega, by clear * - hp1_sum hjk_sum_bd; omega⟩
      hk_lo' hk_lt' (by clear * - hnotP; omega) (by clear * - hnotQ; omega) (by
        rintro ⟨hgw1, hc1, _⟩
        -- gw = zC + 1 and zC < gv ≤ gw -> gw = gv = zC + 1 -> Bp.sum = Cp.sum -> L ∣ (1 ± xi), impossible!
        have hgv_eq_gw : gv = gw := by clear * - hzC_lt_gv hgvw hgw1; omega
        have hBpCp : Bp.sum = Cp.sum := by
          have hb := congrArg Multiset.sum hB_eq; have hc := congrArg Multiset.sum hC_eq
          rw [hB_sum, Multiset.sum_cons] at hb; rw [hC_sum, Multiset.sum_cons, hgv_eq_gw] at hc
          clear * - hb hc; omega
        have hL_BL : L ∣ B_L.sum := Multiset.dvd_sum hB_L_L
        have hL_CL : L ∣ C_L.sum := Multiset.dvd_sum hC_L_L
        have hBp_s' := congrArg Multiset.sum hBp_s; have hCp_s' := congrArg Multiset.sum hCp_s
        simp only [Multiset.sum_add] at hBp_s' hCp_s'
        -- Either p2B_x = {xi}, p2C_x = 0 -> C_L.sum - B_L.sum = xi - 1 (≥ 2, < L)
        -- Or p2B_x = 0, p2C_x = {xi} -> B_L.sum - C_L.sum = xi + 1 (≥ 4, < L)
        by_cases h2B0 : p2B_x.sum = 0
        · have h2C : p2C_x.sum = xi := by clear * - hp2_sum h2B0; omega
          have hd : L ∣ (xi + 1) := by
            have := Nat.dvd_sub hL_BL hL_CL
            rwa [show B_L.sum - C_L.sum = xi + 1 by clear * - hBpCp hBp_s' hCp_s' hc1 h2B0 h2C; omega] at this
          have := Nat.le_of_dvd (by omega) hd; clear * - this hxi_le hL_bd hx1_3 h12; omega
        · have h2B_c : p2B_x.card = 1 := by
            have hne : p2B_x ≠ 0 := fun h0 => h2B0 (by rw [h0, Multiset.sum_zero])
            have htot : p2B_x.card + p2C_x.card = 1 := by have := congrArg Multiset.card hp2x_eq; simpa using this
            have := Multiset.card_pos.mpr hne; clear * - this htot; omega
          have h2C_c : p2C_x.card = 0 := by
            have htot : p2B_x.card + p2C_x.card = 1 := by have := congrArg Multiset.card hp2x_eq; simpa using this
            clear * - h2B_c htot; omega
          have h2C0 : p2C_x.sum = 0 := by rw [Multiset.card_eq_zero.mp h2C_c, Multiset.sum_zero]
          have h2B : p2B_x.sum = xi := by clear * - hp2_sum h2C0; omega
          have hd : L ∣ (xi - 1) := by
            have := Nat.dvd_sub hL_CL hL_BL
            rwa [show C_L.sum - B_L.sum = xi - 1 by clear * - hBpCp hBp_s' hCp_s' hc1 h2B h2C0 hxi_ge3; omega] at this
          have := Nat.le_of_dvd (by clear * - hxi_ge3; omega) hd; clear * - this hxi_le hL_bd hx1_3 h12; omega)

/-- Helper: `TRIPLE` Case T2 (`L ∣ gv`): runs alt-glue at `(max(zB, gv), min(zB, gv))` together with
    singleton star on `B` at `(gw, gv)` and `triple_t2_rigid_c4`. -/

private lemma solve_triple_t2 {d p q s gw gv x1 x2 x3 : ℕ}
    {B C Bp Cp M_rem : Multiset ℕ}
    (hgv4 : 4 ≤ gv) (hgvw : gv ≤ gw) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hB_eq : B = gw ::ₘ Bp) (hC_eq : C = gv ::ₘ Cp)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hpq_s : p + q + s = d)
    (hBC_pq : B.card + C.card = p + q)
    (hBp3 : 3 ≤ Bp.card)
    (hB_bd : ∀ x ∈ Bp, 3 ≤ x ∧ x ≤ gw) (hC_bd : ∀ y ∈ Cp, 3 ≤ y ∧ y ≤ gv)
    (hB_gcd : B.gcd = 1) (hC_gcd : C.gcd = 1)
    (hM_eq : Bp + Cp = x1 ::ₘ x2 ::ₘ x3 ::ₘ M_rem)
    (hx1_3 : 3 ≤ x1) (h12 : x1 < x2) (h23 : x2 < x3)
    (hn12 : ¬ x1 ∣ x2) (hn13 : ¬ x1 ∣ x3) (hn23 : ¬ x2 ∣ x3)
    (hL_gv : Nat.lcm x1 (Nat.lcm x2 x3) ∣ gv)
    (hM_rem_L : ∀ u ∈ M_rem, Nat.lcm x1 (Nat.lcm x2 x3) ∣ u)
    (hM_rem_geL : ∀ u ∈ M_rem, Nat.lcm x1 (Nat.lcm x2 x3) ≤ u) :
    Realizable2 d p q s B C := by
  set L := Nat.lcm x1 (Nat.lcm x2 x3)
  have h1L : x1 ∣ L := Nat.dvd_lcm_left _ _
  have h2L : x2 ∣ L := dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)
  have h3L : x3 ∣ L := dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _)
  have hL_pos : 0 < L := Nat.lcm_pos (by clear * - hx1_3; omega) (Nat.lcm_pos (by clear * - hx1_3 h12; omega) (by clear * - hx1_3 h12 h23; omega))
  have hL_bd : x2 + x3 + 4 ≤ L := triple_lcm_bound hx1_3 h12 h23 hn12 hn13 hn23 hL_pos h1L h2L h3L
  have hL12 : 12 ≤ L := by clear * - hL_bd hx1_3 h12 h23; omega
  have hgv_geL : L ≤ gv := Nat.le_of_dvd (by clear * - hgv4; omega) hL_gv
  have hB_ge3 : ∀ x ∈ B, 3 ≤ x := fun x hx => by
    rw [hB_eq] at hx; rcases Multiset.mem_cons.mp hx with rfl | hx; clear * - hgv4 hgvw; omega; exact (hB_bd x hx).1
  have hC_ge3 : ∀ y ∈ C, 3 ≤ y := fun y hy => by
    rw [hC_eq] at hy; rcases Multiset.mem_cons.mp hy with rfl | hy; clear * - hgv4; omega; exact (hC_bd y hy).1
  have hx_mem3 : ∀ u, u ∈ x1 ::ₘ x2 ::ₘ x3 ::ₘ 0 → (u = x1 ∨ u = x2 ∨ u = x3) := fun u hu => by
    rcases Multiset.mem_cons.mp hu with rfl | h
    · exact Or.inl rfl
    · rcases Multiset.mem_cons.mp h with rfl | h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Multiset.mem_singleton.mp h))
  have hnd_pair : ∀ a b, (a = x1 ∨ a = x2 ∨ a = x3) → (b = x1 ∨ b = x2 ∨ b = x3) → a ≠ b → ¬ a ∣ b := by
    intro a b ha hb hne hd
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact hne rfl
    · exact hn12 hd
    · exact hn13 hd
    · have := Nat.le_of_dvd (by clear * - hx1_3; omega) hd; clear * - this h12; omega
    · exact hne rfl
    · exact hn23 hd
    · have := Nat.le_of_dvd (by clear * - hx1_3; omega) hd; clear * - this h12 h23; omega
    · have := Nat.le_of_dvd (by clear * - hx1_3 h12; omega) hd; clear * - this h23; omega
    · exact hne rfl
  -- Split Bp, Cp into X-part and M_rem-part via triple_split_sides on (x1, x2, x3):
  rcases triple_split_sides hM_eq with ⟨p1B0, p1C0, p2B0, p2C0, B_L, C_L, hBp0, hCp0, hp10, hp20, hML⟩
  set B_x := p1B0 + p2B0; set C_x := p1C0 + p2C0
  have hBxCx : B_x + C_x = x1 ::ₘ x2 ::ₘ x3 ::ₘ 0 := by
    dsimp [B_x, C_x]; rw [show p1B0 + p2B0 + (p1C0 + p2C0) = (p1B0 + p1C0) + (p2B0 + p2C0) by abel, hp10, hp20]
    simp only [← Multiset.singleton_add]; abel
  have hB_L_L : ∀ u ∈ B_L, L ∣ u := fun u hu => hM_rem_L u (by rw [← hML]; exact Multiset.mem_add.mpr (Or.inl hu))
  have hC_L_L : ∀ u ∈ C_L, L ∣ u := fun u hu => hM_rem_L u (by rw [← hML]; exact Multiset.mem_add.mpr (Or.inr hu))
  have hB_L_geL : ∀ u ∈ B_L, L ≤ u := fun u hu => hM_rem_geL u (by rw [← hML]; exact Multiset.mem_add.mpr (Or.inl hu))
  have hC_L_geL : ∀ u ∈ C_L, L ≤ u := fun u hu => hM_rem_geL u (by rw [← hML]; exact Multiset.mem_add.mpr (Or.inr hu))
  -- C_x.card ≥ 2 (else C.gcd ≠ 1), hence B_x.card ≤ 1!
  have hCx_le3 : C_x ≤ x1 ::ₘ x2 ::ₘ x3 ::ₘ 0 := by rw [← hBxCx]; exact Multiset.le_add_left _ _
  have hBx_le3 : B_x ≤ x1 ::ₘ x2 ::ₘ x3 ::ₘ 0 := by rw [← hBxCx]; exact Multiset.le_add_right _ _
  have hCx_ge2 : 2 ≤ C_x.card := by
    by_contra hlt
    have hc01 : C_x.card = 0 ∨ C_x.card = 1 := by clear * - hlt; omega
    rcases hc01 with h0 | h1
    · have hC0 : C_x = 0 := Multiset.card_eq_zero.mp h0
      have hd : L ∣ C.gcd := Multiset.dvd_gcd.mpr (fun y hy => by
        rw [hC_eq, hCp0, hC0, zero_add] at hy
        rcases Multiset.mem_cons.mp hy with rfl | hy; exact hL_gv; exact hC_L_L y hy)
      rw [hC_gcd] at hd; have := Nat.le_of_dvd Nat.one_pos hd; clear * - this hL12; omega
    · rcases Multiset.card_eq_one.mp h1 with ⟨a, ha⟩
      have ha_3 := hx_mem3 a (Multiset.mem_of_le hCx_le3 (by rw [ha]; exact Multiset.mem_singleton_self a))
      have ha_L : a ∣ L := by rcases ha_3 with rfl | rfl | rfl; exact h1L; exact h2L; exact h3L
      have ha_ge3 : 3 ≤ a := by rcases ha_3 with rfl | rfl | rfl <;> (clear * - hx1_3 h12 h23; omega)
      have hd : a ∣ C.gcd := Multiset.dvd_gcd.mpr (fun y hy => by
        rw [hC_eq, hCp0, ha, Multiset.singleton_add] at hy
        rcases Multiset.mem_cons.mp hy with rfl | hy
        · exact dvd_trans ha_L hL_gv
        · rcases Multiset.mem_cons.mp hy with rfl | hy; exact dvd_refl _; exact dvd_trans ha_L (hC_L_L y hy))
      rw [hC_gcd] at hd; have := Nat.le_of_dvd Nat.one_pos hd; clear * - this ha_ge3; omega
  have hBx_le1 : B_x.card ≤ 1 := by
    have := congrArg Multiset.card hBxCx; simp only [Multiset.card_add, Multiset.card_cons, Multiset.card_zero] at this
    clear * - this hCx_ge2; omega
  -- Hence ¬ L ∣ gw (else B.gcd is divisible by L or the unique element of B_x)!
  have hL_nd_gw : ¬ L ∣ gw := by
    intro hLw
    have hc01 : B_x.card = 0 ∨ B_x.card = 1 := by clear * - hBx_le1; omega
    rcases hc01 with h0 | h1
    · have hB0 : B_x = 0 := Multiset.card_eq_zero.mp h0
      have hd : L ∣ B.gcd := Multiset.dvd_gcd.mpr (fun x hx => by
        rw [hB_eq, hBp0, hB0, zero_add] at hx
        rcases Multiset.mem_cons.mp hx with rfl | hx; exact hLw; exact hB_L_L x hx)
      rw [hB_gcd] at hd; have := Nat.le_of_dvd Nat.one_pos hd; clear * - this hL12; omega
    · rcases Multiset.card_eq_one.mp h1 with ⟨a, ha⟩
      have ha_3 := hx_mem3 a (Multiset.mem_of_le hBx_le3 (by rw [ha]; exact Multiset.mem_singleton_self a))
      have ha_L : a ∣ L := by rcases ha_3 with rfl | rfl | rfl; exact h1L; exact h2L; exact h3L
      have ha_ge3 : 3 ≤ a := by rcases ha_3 with rfl | rfl | rfl <;> (clear * - hx1_3 h12 h23; omega)
      have hd : a ∣ B.gcd := Multiset.dvd_gcd.mpr (fun x hx => by
        rw [hB_eq, hBp0, ha, Multiset.singleton_add] at hx
        rcases Multiset.mem_cons.mp hx with rfl | hx
        · exact dvd_trans ha_L hLw
        · rcases Multiset.mem_cons.mp hx with rfl | hx; exact dvd_refl _; exact dvd_trans ha_L (hB_L_L x hx))
      rw [hB_gcd] at hd; have := Nat.le_of_dvd Nat.one_pos hd; clear * - this ha_ge3; omega
  have hex_xi : ∃ xi xj xk : ℕ, (xi ::ₘ xj ::ₘ xk ::ₘ 0 : Multiset ℕ) = x1 ::ₘ x2 ::ₘ x3 ::ₘ 0 ∧ ¬ xi ∣ gw := by
    by_cases h1 : ¬ x1 ∣ gw; · exact ⟨x1, x2, x3, rfl, h1⟩
    by_cases h2 : ¬ x2 ∣ gw; · exact ⟨x2, x1, x3, by rw [Multiset.cons_swap], h2⟩
    by_cases h3 : ¬ x3 ∣ gw; · exact ⟨x3, x1, x2, by simp only [← Multiset.singleton_add]; abel, h3⟩
    push Not at h1 h2 h3; exact absurd (Nat.lcm_dvd h1 (Nat.lcm_dvd h2 h3)) hL_nd_gw
  rcases hex_xi with ⟨xi, xj, xk, hperm, hxi_nd_gw⟩
  have hM_perm : Bp + Cp = xi ::ₘ xj ::ₘ xk ::ₘ M_rem := by
    have h1 : x1 ::ₘ x2 ::ₘ x3 ::ₘ M_rem = (x1 ::ₘ x2 ::ₘ x3 ::ₘ 0) + M_rem := by simp only [← Multiset.singleton_add]; abel
    have h2 : xi ::ₘ xj ::ₘ xk ::ₘ M_rem = (xi ::ₘ xj ::ₘ xk ::ₘ 0) + M_rem := by simp only [← Multiset.singleton_add]; abel
    rw [hM_eq, h1, ← hperm, ← h2]
  rcases triple_split_sides hM_perm with ⟨p1B, p1C, p2B_x, p2C_x, B_L1, C_L1, hBp_s, hCp_s, hp1_eq, hp2x_eq, hML1⟩
  -- Note: B_L1 = B_L and C_L1 = C_L (every element of B_L1/C_L1 is ≥ L > x3, while B_x/C_x are ≤ x3)!
  have hB_L1_eq : B_L1 = B_L := by
    ext u; by_cases hu : L ≤ u
    · have h1 : B_x.count u = 0 := Multiset.count_eq_zero.mpr (fun h => by
        have h3 := hx_mem3 u (Multiset.mem_of_le hBx_le3 h)
        rcases h3 with rfl | rfl | rfl <;> (clear * - hu hL_bd hx1_3 h12 h23; omega))
      have h2 : (p1B + p2B_x).count u = 0 := Multiset.count_eq_zero.mpr (fun h => by
        have hsub : p1B + p2B_x ≤ x1 ::ₘ x2 ::ₘ x3 ::ₘ 0 := by
          rw [← hperm]
          have : xi ::ₘ xj ::ₘ xk ::ₘ 0 = (p1B + p2B_x) + (p1C + p2C_x) := by
            rw [show (p1B + p2B_x) + (p1C + p2C_x) = (p1B + p1C) + (p2B_x + p2C_x) by abel, hp1_eq, hp2x_eq]
            simp only [← Multiset.singleton_add]; abel
          rw [this]; exact Multiset.le_add_right _ _
        rcases hx_mem3 u (Multiset.mem_of_le hsub h) with rfl | rfl | rfl <;> (clear * - hu hL_bd hx1_3 h12 h23; omega))
      have hc1 := congrArg (Multiset.count u) hBp0; have hc2 := congrArg (Multiset.count u) hBp_s
      rw [Multiset.count_add, h1, zero_add] at hc1
      rw [Multiset.count_add, h2, zero_add] at hc2; exact hc2.symm.trans hc1
    · have h1 : B_L.count u = 0 := Multiset.count_eq_zero.mpr (fun h => hu (hB_L_geL u h))
      have h2 : B_L1.count u = 0 := Multiset.count_eq_zero.mpr (fun h => hu (hM_rem_geL u (by rw [← hML1]; exact Multiset.mem_add.mpr (Or.inl h))))
      rw [h1, h2]
  have hC_L1_eq : C_L1 = C_L := by
    have : B_L + C_L1 = B_L + C_L := calc
      B_L + C_L1 = B_L1 + C_L1 := by rw [hB_L1_eq]
      _ = M_rem := hML1
      _ = B_L + C_L := hML.symm
    exact add_left_cancel this
  rw [hB_L1_eq] at hBp_s; rw [hC_L1_eq] at hCp_s
  have hB_x_eq : p1B + p2B_x = B_x := by
    have : (p1B + p2B_x) + B_L = B_x + B_L := hBp_s.symm.trans hBp0
    exact add_right_cancel this
  have hC_x_eq : p1C + p2C_x = C_x := by
    have : (p1C + p2C_x) + C_L = C_x + C_L := hCp_s.symm.trans hCp0
    exact add_right_cancel this
  -- Pick zB = max(B_L) (B_L.card ≥ 2 since Bp.card ≥ 3 and B_x.card ≤ 1)!
  have hB_L_card2 : 2 ≤ B_L.card := by
    have := congrArg Multiset.card hBp_s; rw [Multiset.card_add, hB_x_eq] at this
    clear * - this hBp3 hBx_le1; omega
  set B_Ls := B_L.sort (· ≤ ·)
  have hBLs_pos : 0 < B_Ls.length := by rw [Multiset.length_sort]; clear * - hB_L_card2; omega
  set zB := B_Ls[B_Ls.length - 1]'(by clear * - hBLs_pos; omega)
  have hzB_mem : zB ∈ B_L := (Multiset.mem_sort (· ≤ ·)).mp (List.getElem_mem (l := B_Ls) (n := B_Ls.length - 1) (by clear * - hBLs_pos; omega))
  have hzB_max : ∀ u ∈ B_L, u ≤ zB := fun u hu => by
    have hu' : u ∈ B_Ls := (Multiset.mem_sort (· ≤ ·)).mpr hu
    rcases List.mem_iff_getElem.mp hu' with ⟨i, hi, rfl⟩
    have hsortB : B_Ls.Pairwise (· ≤ ·) := Multiset.pairwise_sort B_L (· ≤ ·)
    exact list_getElem_mono_of_pairwise hsortB (by clear * - hi; omega) (by clear * - hBLs_pos; omega)
  have hzB_L : L ∣ zB := hB_L_L zB hzB_mem
  have hzB_geL : L ≤ zB := hB_L_geL zB hzB_mem
  have hxi_3 := hx_mem3 xi (by rw [← hperm]; exact Multiset.mem_cons_self _ _)
  have hxj_3 := hx_mem3 xj (by rw [← hperm]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
  have hxk_3 := hx_mem3 xk (by rw [← hperm]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
  have hxi_le : xi ≤ x3 := by rcases hxi_3 with rfl | rfl | rfl <;> (clear * - h12 h23; omega)
  have hxj_le : xj ≤ x3 := by rcases hxj_3 with rfl | rfl | rfl <;> (clear * - h12 h23; omega)
  have hxk_le : xk ≤ x3 := by rcases hxk_3 with rfl | rfl | rfl <;> (clear * - h12 h23; omega)
  have hxi_ge3 : 3 ≤ xi := by rcases hxi_3 with rfl | rfl | rfl <;> (clear * - hx1_3 h12 h23; omega)
  have hxj_ge3 : 3 ≤ xj := by rcases hxj_3 with rfl | rfl | rfl <;> (clear * - hx1_3 h12 h23; omega)
  have hxk_ge3 : 3 ≤ xk := by rcases hxk_3 with rfl | rfl | rfl <;> (clear * - hx1_3 h12 h23; omega)
  have hnodup3 : (xi ::ₘ xj ::ₘ xk ::ₘ 0).Nodup := by
    rw [hperm]; simp only [Multiset.nodup_cons, Multiset.mem_cons, Multiset.notMem_zero, or_false]
    exact ⟨by clear * - h12 h23; omega, by clear * - h23; omega, by simp⟩
  have hne_ij : xi ≠ xj := fun h => (Multiset.nodup_cons.mp hnodup3).1 (h ▸ Multiset.mem_cons_self _ _)
  have hne_ik : xi ≠ xk := fun h => (Multiset.nodup_cons.mp hnodup3).1 (h ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
  have hne_jk : xj ≠ xk := fun h => (Multiset.nodup_cons.mp (Multiset.nodup_cons.mp hnodup3).2).1 (h ▸ Multiset.mem_cons_self _ _)
  have hjk_sum_bd : xj + xk + 4 ≤ L := by
    rcases hxj_3 with rfl | rfl | rfl <;> rcases hxk_3 with rfl | rfl | rfl <;> (first | exact absurd rfl hne_jk | (clear * - hL_bd h12 h23; omega))
  set B_L' := B_L.erase zB
  have hBL'_L : ∀ u ∈ B_L', L ∣ u := fun u hu => hB_L_L u (Multiset.mem_of_mem_erase hu)
  have hBL'_geL : ∀ u ∈ B_L', L ≤ u := fun u hu => hB_L_geL u (Multiset.mem_of_mem_erase hu)
  have hBL'_sum : zB + B_L'.sum = B_L.sum := by
    have := congrArg Multiset.sum (Multiset.cons_erase hzB_mem).symm; rw [Multiset.sum_cons] at this; exact this.symm
  have hp1_card : p1B.card + p1C.card = 2 := by have := congrArg Multiset.card hp1_eq; simpa using this
  have hp2_card : (gw ::ₘ p2B_x).card + p2C_x.card = 2 := by
    have := congrArg Multiset.card hp2x_eq; simp only [Multiset.card_cons, Multiset.card_add, Multiset.card_zero] at this ⊢; omega
  have hcard_tot : B_L'.card + C_L.card + 6 = p + q := by
    have h1 := congrArg Multiset.card (show B = gw ::ₘ (p1B + p2B_x + (zB ::ₘ B_L')) by rw [hB_eq, hBp_s, Multiset.cons_erase hzB_mem])
    have h2 := congrArg Multiset.card (show C = gv ::ₘ (p1C + p2C_x + C_L) by rw [hC_eq, hCp_s])
    have h3 : p2B_x.card + p2C_x.card = 1 := by have := congrArg Multiset.card hp2x_eq; simpa using this
    simp only [Multiset.card_cons, Multiset.card_add] at h1 h2
    clear * - h1 h2 hp1_card h3 hBC_pq; omega
  have hBs : gw + B_x.sum + zB + B_L'.sum = d := by
    have hb := congrArg Multiset.sum (show B = gw ::ₘ (B_x + B_L) by rw [hB_eq, hBp_s, hB_x_eq])
    rw [hB_sum, Multiset.sum_cons, Multiset.sum_add, ← hBL'_sum] at hb; clear * - hb; omega
  have hCs : gv + C_x.sum + C_L.sum = d := by
    have hc := congrArg Multiset.sum (show C = gv ::ₘ (C_x + C_L) by rw [hC_eq, hCp_s, hC_x_eq])
    rw [hC_sum, Multiset.sum_cons, Multiset.sum_add] at hc; clear * - hc; omega
  have hp1_sum : p1B.sum + p1C.sum = xj + xk := by have := congrArg Multiset.sum hp1_eq; simpa using this
  have hp2_sum : p2B_x.sum + p2C_x.sum = xi := by have := congrArg Multiset.sum hp2x_eq; simpa using this
  have hnd_M : ∀ a b, (a = x1 ∨ a = x2 ∨ a = x3) → (b = x1 ∨ b = x2 ∨ b = x3) → a ≠ b → NoDivIn (Bp + Cp) a b := by
    intro a b ha hb hne g hg ⟨hga, hgb⟩
    rw [hM_eq] at hg
    rcases Multiset.mem_cons.mp hg with rfl | hg
    · by_cases h : g = a; · rw [h] at hgb; exact hnd_pair a b ha hb hne hgb
      · exact hnd_pair g a (Or.inl rfl) ha h hga
    · rcases Multiset.mem_cons.mp hg with rfl | hg
      · by_cases h : g = a; · rw [h] at hgb; exact hnd_pair a b ha hb hne hgb
        · exact hnd_pair g a (Or.inr (Or.inl rfl)) ha h hga
      · rcases Multiset.mem_cons.mp hg with rfl | hg
        · by_cases h : g = a; · rw [h] at hgb; exact hnd_pair a b ha hb hne hgb
          · exact hnd_pair g a (Or.inr (Or.inr rfl)) ha h hga
        · have hgle := Nat.le_of_dvd (by rcases ha with rfl | rfl | rfl <;> (clear * - hx1_3 h12 h23; omega)) hga
          have ha_le : a ≤ x3 := by rcases ha with rfl | rfl | rfl <;> (clear * - h12 h23; omega)
          have hgL := hM_rem_geL g hg; clear * - hgL hgle ha_le hL_bd hx1_3 h12; omega
  -- Helper: when B_L'.card < p - 3 and minSum(C_L, p - 3 - B_L'.card) ≥ zB + B_L'.sum, closes via
  -- singleton star on B at (gw, gv) OR triple_t2_rigid_c4!
  have hclose_star_or_c4 : B_L'.card < p - 3 →
      zB + B_L'.sum ≤ minSum (C_L.sort (· ≤ ·)) (p - 3 - B_L'.card) →
      Realizable2 d p q s B C := by
    intro hBL_lt hms_r_ge
    set r := p - 3 - B_L'.card
    have hr_ge1 : 1 ≤ r := by dsimp [r]; clear * - hBL_lt; omega
    have hCL_ge : p - 2 ≤ C_L.card := by clear * - hcard_tot hBL_lt hp4 hpq; omega
    have hCL_split := minSum_add_maxSum_eq_sum (M := C_L) (a := p - 2) hCL_ge
    have hrem_c : C_L.card - (p - 2) = q - 4 - B_L'.card := by clear * - hcard_tot hBL_lt hp4 hpq; omega
    have hL_list : ∀ (M : List ℕ), (∀ w ∈ M, L ∣ w) → L ∣ M.sum := fun M hM => by
      induction M with
      | nil => simp
      | cons a t ih => simp only [List.sum_cons]; exact Nat.dvd_add (hM a (by simp)) (ih (fun w hw => hM w (by simp [hw])))
    have hL_ms : L ∣ minSum (C_L.sort (· ≤ ·)) (p - 2) :=
      hL_list _ (fun w hw => hC_L_L w ((Multiset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hw)))
    have hms_cons : ∀ x_s, x_s ≤ x3 →
        minSum ((x_s ::ₘ C_L).sort (· ≤ ·)) (p - 1) = x_s + minSum (C_L.sort (· ≤ ·)) (p - 2) := by
      intro x_s hxs_le
      have hsort : (x_s ::ₘ C_L).sort (· ≤ ·) = x_s :: (C_L.sort (· ≤ ·)) := by
        have h1 : ((x_s :: C_L.sort (· ≤ ·) : List ℕ) : Multiset ℕ) = x_s ::ₘ C_L := by
          rw [multiset_coe_cons_eq, Multiset.sort_eq]
        have h2 : (x_s :: C_L.sort (· ≤ ·)).Pairwise (· ≤ ·) := by
          rw [List.pairwise_cons]; refine ⟨fun y hy => ?_, Multiset.pairwise_sort C_L (· ≤ ·)⟩
          have := hC_L_geL y ((Multiset.mem_sort (· ≤ ·)).mp hy); clear * - this hxs_le hL_bd hx1_3 h12; omega
        have hperm' := Multiset.coe_eq_coe.mp ((Multiset.sort_eq (x_s ::ₘ C_L) (· ≤ ·)).trans h1.symm)
        exact List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h1 h2) (Multiset.pairwise_sort _ _) h2 hperm'
      rw [hsort]; unfold minSum
      rw [show p - 1 = (p - 2) + 1 by clear * - hp4; omega, List.take_succ_cons, List.sum_cons]
    have htry_star : ∀ (x_s : ℕ) (p2B_s p2C_s : Multiset ℕ),
        p2B_s ≤ Bp → Cp = p2C_s + (x_s ::ₘ C_L) → 3 ≤ x_s → x_s ≤ x3 →
        (∃ u v, u ∈ p2B_s + p2C_s ∧ v ∈ p2B_s + p2C_s ∧ NoDivIn (Bp + Cp) u v) →
        x_s + minSum (C_L.sort (· ≤ ·)) (p - 2) ≤ gw - 2 →
        x_s + minSum (C_L.sort (· ≤ ·)) (p - 2) ≠ gw - gv →
        Realizable2 d p q s B C := by
      intro x_s p2B_s p2C_s hp2B_le hCp_sp hxs3 hxs_le ⟨u, v, hu, hv, hnd_uv⟩ hle hne
      have hms_eq := hms_cons x_s hxs_le
      exact solve_singleton_star_c (by clear * - hgv4; omega) hgvw hB_eq hC_eq hB_sum hC_sum hpq_s
        hBC_pq hB_ge3 hC_ge3 (fun y hy => hC_bd y (by rw [hCp_sp]; exact Multiset.mem_add.mpr (Or.inr hy)))
        (Or.inl rfl) hp4 hp2B_le hCp_sp hu hv hnd_uv (by rw [Multiset.card_cons]; clear * - hCL_ge; omega)
        (Or.inl ⟨by rw [hms_eq]; clear * - hxs3 hgv4; omega, by rw [hms_eq]; clear * - hle hgv4 hgvw; omega,
          by rw [hms_eq]; clear * - hxs3; omega, by rw [hms_eq]; clear * - hne hgvw; omega⟩)
    -- Split directly on B_x.card = 0 vs B_x.card = 1!
    by_cases hBx0 : B_x.card = 0
    · have hB0 : B_x = 0 := Multiset.card_eq_zero.mp hBx0
      have hCx_all : C_x = x1 ::ₘ x2 ::ₘ x3 ::ₘ 0 := by rw [← hBxCx, hB0, zero_add]
      have hCp_sp : Cp = (x1 ::ₘ x2 ::ₘ 0) + (x3 ::ₘ C_L) := by
        rw [hCp_s, hC_x_eq, hCx_all]; simp only [← Multiset.singleton_add]; abel
      have hms_le : x3 + minSum (C_L.sort (· ≤ ·)) (p - 2) ≤ gw - 2 := by
        have hCx_s : C_x.sum = x1 + x2 + x3 := by rw [hCx_all]; simp; omega
        have hBx_s : B_x.sum = 0 := by rw [hB0, Multiset.sum_zero]
        by_cases hqp : p < q
        · have hle_rem : r ≤ C_L.card - (p - 2) := by dsimp [r]; rw [hrem_c]; clear * - hqp hBL_lt hp4; omega
          have hmax_ge : minSum (C_L.sort (· ≤ ·)) r ≤ maxSum (C_L.sort (· ≤ ·)) (C_L.card - (p - 2)) :=
            le_trans (minSum_le_maxSum (Multiset.pairwise_sort C_L (· ≤ ·)) (by rw [Multiset.length_sort]; clear * - hCL_ge hle_rem; omega))
              (maxSum_mono _ hle_rem)
          clear * - hBs hCs hBx_s hCx_s hCL_split hmax_ge hms_r_ge hgv_geL hL_bd hx1_3 h12; omega
        · have hq_eq : q = p := by clear * - hpq hqp; omega
          have hrem_eq : C_L.card - (p - 2) = r - 1 := by rw [hrem_c, hq_eq]; dsimp [r]; clear * - hBL_lt hp4; omega
          have hmax_add_gv : minSum (C_L.sort (· ≤ ·)) r ≤ maxSum (C_L.sort (· ≤ ·)) (r - 1) + gv := by
            have h1 := minSum_succ_le_head_add_maxSum (Multiset.pairwise_sort C_L (· ≤ ·))
              (show r - 1 < (C_L.sort (· ≤ ·)).length by rw [Multiset.length_sort]; clear * - hCL_ge hr_ge1 hBL_lt hp4; omega)
            rw [show r - 1 + 1 = r by clear * - hr_ge1; omega] at h1
            have h0_le : (C_L.sort (· ≤ ·))[0]'(by rw [Multiset.length_sort]; clear * - hCL_ge hp4; omega) ≤ gv :=
              (hC_bd _ (by rw [hCp_s]; exact Multiset.mem_add.mpr (Or.inr ((Multiset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))))).2
            clear * - h1 h0_le; omega
          rw [hrem_eq] at hCL_split
          clear * - hBs hCs hBx_s hCx_s hCL_split hmax_add_gv hms_r_ge hx1_3 h12; omega
      have hms_ne : x3 + minSum (C_L.sort (· ≤ ·)) (p - 2) ≠ gw - gv := by
        intro heq
        have hL_BL : L ∣ (zB + B_L'.sum) := Nat.dvd_add hzB_L (Multiset.dvd_sum hBL'_L)
        have hL_CL : L ∣ C_L.sum := Multiset.dvd_sum hC_L_L
        have hCx_s : C_x.sum = x1 + x2 + x3 := by rw [hCx_all]; simp; omega
        have hBx_s : B_x.sum = 0 := by rw [hB0, Multiset.sum_zero]
        have hd : L ∣ (x1 + x2) := by
          have := Nat.dvd_sub (Nat.dvd_add hL_ms hL_BL) hL_CL
          rwa [show minSum (C_L.sort (· ≤ ·)) (p - 2) + (zB + B_L'.sum) - C_L.sum = x1 + x2 by
            clear * - heq hBs hCs hBx_s hCx_s hgvw; omega] at this
        have := Nat.le_of_dvd (by clear * - hx1_3 h12; omega) hd
        clear * - this hL_bd h12 h23; omega
      exact htry_star x3 0 (x1 ::ₘ x2 ::ₘ 0) (Multiset.zero_le _) hCp_sp (by clear * - hx1_3 h12 h23; omega) le_rfl
        ⟨x1, x2, by simp, by simp, hnd_M x1 x2 (Or.inl rfl) (Or.inr (Or.inl rfl)) (by clear * - h12; omega)⟩ hms_le hms_ne
    · have hBx1 : B_x.card = 1 := by clear * - hBx_le1 hBx0; omega
      rcases Multiset.card_eq_one.mp hBx1 with ⟨x_b, hxb_eq⟩
      have hCx2 : C_x.card = 2 := by
        have := congrArg Multiset.card hBxCx; simp only [Multiset.card_add, Multiset.card_cons, Multiset.card_zero] at this
        clear * - this hBx1; omega
      rcases Multiset.card_eq_two.mp hCx2 with ⟨u, v, huv_eq⟩
      have huv_cons : C_x = u ::ₘ v ::ₘ 0 := huv_eq
      have htot3 : x_b ::ₘ u ::ₘ v ::ₘ 0 = x1 ::ₘ x2 ::ₘ x3 ::ₘ 0 := by
        have h1 := hBxCx; rw [hxb_eq, huv_cons, Multiset.singleton_add] at h1; exact h1
      have hnd3 : (x_b ::ₘ u ::ₘ v ::ₘ 0).Nodup := by
        rw [htot3]; simp only [Multiset.nodup_cons, Multiset.mem_cons, Multiset.notMem_zero, or_false]
        exact ⟨by clear * - h12 h23; omega, by clear * - h23; omega, by simp⟩
      have hxb_3 := hx_mem3 x_b (by rw [← htot3]; exact Multiset.mem_cons_self _ _)
      have hu_3 := hx_mem3 u (by rw [← htot3]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
      have hv_3 := hx_mem3 v (by rw [← htot3]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
      have hne_bu : x_b ≠ u := fun h => (Multiset.nodup_cons.mp hnd3).1 (h ▸ Multiset.mem_cons_self _ _)
      have hne_bv : x_b ≠ v := fun h => (Multiset.nodup_cons.mp hnd3).1 (h ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
      have hne_uv : u ≠ v := fun h => (Multiset.nodup_cons.mp (Multiset.nodup_cons.mp hnd3).2).1 (h ▸ Multiset.mem_cons_self _ _)
      let x_a := max u v; let x_s := min u v
      have hxa_3 : x_a = x1 ∨ x_a = x2 ∨ x_a = x3 := by
        dsimp [x_a]; by_cases h : u ≤ v
        · rw [max_eq_right h]; exact hv_3
        · rw [max_eq_left (by omega)]; exact hu_3
      have hxs_3 : x_s = x1 ∨ x_s = x2 ∨ x_s = x3 := by
        dsimp [x_s]; by_cases h : u ≤ v
        · rw [min_eq_left h]; exact hu_3
        · rw [min_eq_right (by omega)]; exact hv_3
      have hxs_lt_xa : x_s < x_a := by dsimp [x_a, x_s]; clear * - hne_uv; omega
      have hne_ba : x_b ≠ x_a := by
        dsimp [x_a]; by_cases h : u ≤ v
        · rw [max_eq_right h]; exact hne_bv
        · rw [max_eq_left (by omega)]; exact hne_bu
      have hxb_ge3 : 3 ≤ x_b := by rcases hxb_3 with rfl | rfl | rfl <;> (clear * - hx1_3 h12 h23; omega)
      have hxa_ge3 : 3 ≤ x_a := by rcases hxa_3 with rfl | rfl | rfl <;> (clear * - hx1_3 h12 h23; omega)
      have hxs_ge3 : 3 ≤ x_s := by rcases hxs_3 with rfl | rfl | rfl <;> (clear * - hx1_3 h12 h23; omega)
      have hxb_le : x_b ≤ x3 := by rcases hxb_3 with rfl | rfl | rfl <;> (clear * - h12 h23; omega)
      have hxa_le : x_a ≤ x3 := by rcases hxa_3 with rfl | rfl | rfl <;> (clear * - h12 h23; omega)
      have hxs_le : x_s ≤ x3 := by rcases hxs_3 with rfl | rfl | rfl <;> (clear * - h12 h23; omega)
      have hpair : (u ::ₘ v ::ₘ 0 : Multiset ℕ) = x_a ::ₘ x_s ::ₘ 0 := by
        dsimp [x_a, x_s]; by_cases h : u ≤ v
        · rw [max_eq_right h, min_eq_left h]; exact (Multiset.cons_swap v u 0).symm
        · rw [max_eq_left (by omega), min_eq_right (by omega)]
      have hBp_xb : Bp = x_b ::ₘ B_L := by rw [hBp_s, hB_x_eq, hxb_eq, Multiset.singleton_add]
      have hCp_as : Cp = x_a ::ₘ x_s ::ₘ C_L := by
        rw [hCp_s, hC_x_eq, huv_cons, hpair]; simp only [← Multiset.singleton_add]; abel
      have hBx_s : B_x.sum = x_b := by rw [hxb_eq, Multiset.sum_singleton]
      have hCx_s : C_x.sum = x_a + x_s := by rw [huv_cons, hpair]; simp
      have hms_ne : x_s + minSum (C_L.sort (· ≤ ·)) (p - 2) ≠ gw - gv := by
        intro heq
        have hL_BL : L ∣ (zB + B_L'.sum) := Nat.dvd_add hzB_L (Multiset.dvd_sum hBL'_L)
        have hL_CL : L ∣ C_L.sum := Multiset.dvd_sum hC_L_L
        by_cases hlt : x_a ≤ x_b
        · have hd : L ∣ (x_b - x_a) := by
            have := Nat.dvd_sub hL_CL (Nat.dvd_add hL_ms hL_BL)
            rwa [show C_L.sum - (minSum (C_L.sort (· ≤ ·)) (p - 2) + (zB + B_L'.sum)) = x_b - x_a by
              clear * - heq hBs hCs hBx_s hCx_s hgvw hlt; omega] at this
          have := Nat.le_of_dvd (by clear * - hne_ba hlt; omega) hd
          clear * - this hxb_le hL_bd hx1_3 h12; omega
        · have hd : L ∣ (x_a - x_b) := by
            have := Nat.dvd_sub (Nat.dvd_add hL_ms hL_BL) hL_CL
            rwa [show minSum (C_L.sort (· ≤ ·)) (p - 2) + (zB + B_L'.sum) - C_L.sum = x_a - x_b by
              clear * - heq hBs hCs hBx_s hCx_s hgvw hlt; omega] at this
          have := Nat.le_of_dvd (by clear * - hlt; omega) hd
          clear * - this hxa_le hL_bd hx1_3 h12; omega
      by_cases hms_le : x_s + minSum (C_L.sort (· ≤ ·)) (p - 2) ≤ gw - 2
      · exact htry_star x_s (x_b ::ₘ 0) (x_a ::ₘ 0) (by rw [hBp_xb]; simp)
          (by rw [hCp_as]; simp only [← Multiset.singleton_add]; abel) hxs_ge3 hxs_le
          ⟨x_b, x_a, by simp, by simp, hnd_M x_b x_a hxb_3 hxa_3 hne_ba⟩ hms_le hms_ne
      · -- Star failed -> MUST have q = p, C_L all gv, r*gv = zB + B_L'.sum, x_a < x_b -> triple_t2_rigid_c4!
        have hq_eq : q = p := by
          by_contra hne
          have hqp : p < q := by clear * - hpq hne; omega
          have hle_rem : r ≤ C_L.card - (p - 2) := by dsimp [r]; rw [hrem_c]; clear * - hqp hBL_lt hp4; omega
          have hmax_ge : minSum (C_L.sort (· ≤ ·)) r ≤ maxSum (C_L.sort (· ≤ ·)) (C_L.card - (p - 2)) :=
            le_trans (minSum_le_maxSum (Multiset.pairwise_sort C_L (· ≤ ·)) (by rw [Multiset.length_sort]; clear * - hCL_ge hle_rem; omega))
              (maxSum_mono _ hle_rem)
          clear * - hBs hCs hBx_s hCx_s hCL_split hmax_ge hms_r_ge hms_le hgv_geL hxb_le hL_bd hx1_3 h12; omega
        have hrem_eq : C_L.card - (p - 2) = r - 1 := by rw [hrem_c, hq_eq]; dsimp [r]; clear * - hBL_lt hp4; omega
        rw [hrem_eq] at hCL_split
        -- First: minSum(C_L, r) ≤ maxSum(C_L, r - 1) + min(C_L)!
        have hCL_pos : 0 < (C_L.sort (· ≤ ·)).length := by rw [Multiset.length_sort]; clear * - hCL_ge hp4; omega
        have hstep_CL : minSum (C_L.sort (· ≤ ·)) r ≤ maxSum (C_L.sort (· ≤ ·)) (r - 1) + (C_L.sort (· ≤ ·))[0]'hCL_pos := by
          have h1 := minSum_succ_le_head_add_maxSum (Multiset.pairwise_sort C_L (· ≤ ·))
            (show r - 1 < (C_L.sort (· ≤ ·)).length by rw [Multiset.length_sort]; clear * - hCL_ge hr_ge1 hBL_lt hp4; omega)
          rw [show r - 1 + 1 = r by clear * - hr_ge1; omega] at h1; clear * - h1; omega
        have hmin_CL_eq : (C_L.sort (· ≤ ·))[0]'hCL_pos = gv := by
          have h0_mem : (C_L.sort (· ≤ ·))[0]'hCL_pos ∈ C_L := (Multiset.mem_sort (· ≤ ·)).mp (List.getElem_mem hCL_pos)
          have h0_L := hC_L_L _ h0_mem
          have h0_le : (C_L.sort (· ≤ ·))[0]'hCL_pos ≤ gv := (hC_bd _ (by rw [hCp_as]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h0_mem))).2
          by_contra hne
          rcases h0_L with ⟨q0, hq0⟩; rcases hL_gv with ⟨qg, hqg⟩
          have hq : q0 + 1 ≤ qg := by
            by_contra hge
            have : L * qg ≤ L * q0 := Nat.mul_le_mul_left L (by omega)
            clear * - this hq0 hqg h0_le hne; omega
          have hgap : (C_L.sort (· ≤ ·))[0]'hCL_pos + L ≤ gv := by
            have := Nat.mul_le_mul_left L hq; rw [mul_add, mul_one, ← hq0, ← hqg] at this; exact this
          clear * - hBs hCs hBx_s hCx_s hCL_split hstep_CL hms_r_ge hms_le hgap hxb_le hL_bd hx1_3 h12; omega
        have hCL_all_gv : ∀ y ∈ C_L, y = gv := fun y hy => by
          have h1 : (C_L.sort (· ≤ ·))[0]'hCL_pos ≤ y := by
            have hy' : y ∈ C_L.sort (· ≤ ·) := (Multiset.mem_sort (· ≤ ·)).mpr hy
            rcases List.mem_iff_getElem.mp hy' with ⟨i, hi, rfl⟩
            exact list_getElem_mono_of_pairwise (Multiset.pairwise_sort C_L (· ≤ ·)) (Nat.zero_le i) hi
          have h2 : y ≤ gv := (hC_bd y (by rw [hCp_as]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hy))).2
          clear * - h1 h2 hmin_CL_eq; omega
        have hCL_rep : C_L = Multiset.replicate C_L.card gv := multiset_eq_replicate_of_all_eq hCL_all_gv
        have hCL_card_eq : C_L.card = p - 3 + r := by dsimp [r]; clear * - hcard_tot hq_eq hBL_lt hp4; omega
        have hms_r_eq : minSum (C_L.sort (· ≤ ·)) r = r * gv :=
          minSum_of_all_eq (fun y hy => hCL_all_gv y ((Multiset.mem_sort (· ≤ ·)).mp hy))
            (by rw [Multiset.length_sort, hCL_card_eq]; clear * - hp4; omega)
        have hsum_zB_eq : zB + B_L'.sum = r * gv := by
          have hL_BL : L ∣ (zB + B_L'.sum) := Nat.dvd_add hzB_L (Multiset.dvd_sum hBL'_L)
          have hL_rgv : L ∣ (r * gv) := dvd_mul_of_dvd_right hL_gv r
          rw [hms_r_eq] at hms_r_ge
          by_contra hne
          rcases hL_BL with ⟨qb, hqb⟩; rcases hL_rgv with ⟨qr, hqr⟩
          have hq : qb + 1 ≤ qr := by
            by_contra hge
            have : L * qr ≤ L * qb := Nat.mul_le_mul_left L (by omega)
            clear * - this hqb hqr hms_r_ge hne; omega
          have hgap : zB + B_L'.sum + L ≤ r * gv := by
            have := Nat.mul_le_mul_left L hq; rw [mul_add, mul_one, ← hqb, ← hqr] at this; exact this
          rw [← hms_r_eq] at hgap
          clear * - hBs hCs hBx_s hCx_s hCL_split hstep_CL hmin_CL_eq hgap hms_le hxb_le hL_bd hx1_3 h12; omega
        have hxa_le_xb1 : x_a ≤ x_b + 1 := by
          have hms_p2 : minSum (C_L.sort (· ≤ ·)) (p - 2) = (p - 2) * gv :=
            minSum_of_all_eq (fun y hy => hCL_all_gv y ((Multiset.mem_sort (· ≤ ·)).mp hy))
              (by rw [Multiset.length_sort, hCL_card_eq]; clear * - hp4 hr_ge1; omega)
          have hCL_s : C_L.sum = (p - 3 + r) * gv := by
            rw [hCL_rep, hCL_card_eq, Multiset.sum_replicate, smul_eq_mul]
          have hlin : (p - 3 + r) * gv + gv = (p - 2) * gv + r * gv := by
            have h1 : p - 3 + r + 1 = (p - 2) + r := by clear * - hp4; omega
            calc (p - 3 + r) * gv + gv = (p - 3 + r + 1) * gv := by ring
              _ = ((p - 2) + r) * gv := by rw [h1]
              _ = (p - 2) * gv + r * gv := by ring
          clear * - hBs hCs hBx_s hCx_s hCL_s hms_p2 hsum_zB_eq hlin hms_le hgv4 hgvw; omega
        have hB_eq_c4 : B = gw ::ₘ zB ::ₘ x_b ::ₘ B_L' := by
          rw [hB_eq, hBp_xb, ← Multiset.cons_erase hzB_mem]; simp only [← Multiset.singleton_add]; abel
        have hC_eq_c4 : C = x_a ::ₘ x_s ::ₘ Multiset.replicate (p - 2 + r) gv := by
          rw [hC_eq, hCp_as, hCL_rep, hCL_card_eq]
          have h1 : p - 2 + r = (p - 3 + r) + 1 := by clear * - hp4; omega
          rw [h1, Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel
        have hnd_ba_c4 : NoDivIn ((zB ::ₘ x_b ::ₘ B_L') + (x_a ::ₘ x_s ::ₘ Multiset.replicate (p - 3 + r) gv)) x_b x_a := by
          have hBp_eq' : zB ::ₘ x_b ::ₘ B_L' = Bp := by rw [hBp_xb, ← Multiset.cons_erase hzB_mem, Multiset.cons_swap]
          have hCp_eq' : x_a ::ₘ x_s ::ₘ Multiset.replicate (p - 3 + r) gv = Cp := by rw [hCp_as, hCL_rep, hCL_card_eq]
          rw [hBp_eq', hCp_eq']; exact hnd_M x_b x_a hxb_3 hxa_3 hne_ba
        rw [hq_eq] at hpq_s ⊢
        exact triple_t2_rigid_c4 (L := L) (r := r) hp4 hL12 hxb_ge3 hxa_ge3 hxs_ge3
          (by clear * - hxb_le hL_bd hx1_3 h12; omega) hxa_le_xb1 (Ne.symm hne_ba) hL_gv hzB_L
          (by clear * - hzB_geL hL12; omega) (by clear * - hgv4; omega) hB_eq_c4 hC_eq_c4
          hB_sum hC_sum hpq_s (fun x hx => by have := hBL'_geL x hx; clear * - this hL12; omega)
          (by dsimp [r]; clear * - hBL_lt; omega) hsum_zB_eq hnd_ba_c4
  -- Now run alt-glue at (max(zB, gv), min(zB, gv)) with p1 = (xj, xk), p2 = (xi, gw)!
  set Bp' := gw ::ₘ Bp.erase zB
  have hBp_zB : Bp = zB ::ₘ (p1B + p2B_x + B_L') := by
    rw [hBp_s, ← Multiset.cons_erase hzB_mem]; simp only [← Multiset.singleton_add]; abel
  have hBp'_eq : Bp' = p1B + (gw ::ₘ p2B_x) + B_L' := by
    dsimp [Bp']; rw [hBp_zB, Multiset.erase_cons_head]; simp only [← Multiset.singleton_add]; abel
  have hB_alt : B = zB ::ₘ Bp' := by
    rw [hB_eq, hBp_zB, Multiset.cons_swap]; dsimp [Bp']; rw [hBp_zB, Multiset.erase_cons_head]
  have hM'_eq : Bp' + Cp = gw ::ₘ xi ::ₘ xj ::ₘ xk ::ₘ (B_L' + C_L) := by
    rw [hBp'_eq, hCp_s]
    have h1 : p1B + (gw ::ₘ p2B_x) + B_L' + (p1C + p2C_x + C_L) =
        gw ::ₘ ((p2B_x + p2C_x) + (p1B + p1C) + (B_L' + C_L)) := by simp only [← Multiset.singleton_add]; abel
    rw [h1, hp1_eq, hp2x_eq]; simp only [← Multiset.singleton_add]; abel
  have hBC'_geL : ∀ u ∈ B_L' + C_L, L ≤ u := fun u hu => by
    rcases Multiset.mem_add.mp hu with h | h; exact hBL'_geL u h; exact hC_L_geL u h
  have hnd_jk' : NoDivIn (Bp' + Cp) xj xk := fun g hg ⟨hgj, hgk⟩ => by
    rw [hM'_eq] at hg
    rcases Multiset.mem_cons.mp hg with rfl | hg
    · have := Nat.le_of_dvd (by clear * - hxj_ge3; omega) hgj
      clear * - this hxj_le hL_bd hgv_geL hgvw hx1_3 h12; omega
    · rcases Multiset.mem_cons.mp hg with rfl | hg
      · exact hnd_pair g xj hxi_3 hxj_3 hne_ij hgj
      · rcases Multiset.mem_cons.mp hg with rfl | hg
        · exact hnd_pair g xk hxj_3 hxk_3 hne_jk hgk
        · rcases Multiset.mem_cons.mp hg with rfl | hg
          · exact hnd_pair g xj hxk_3 hxj_3 (Ne.symm hne_jk) hgj
          · have hgle := Nat.le_of_dvd (by clear * - hxj_ge3; omega) hgj
            have hgL := hBC'_geL g hg; clear * - hgL hgle hxj_le hL_bd hx1_3 h12; omega
  have hnd_iw' : NoDivIn (Bp' + Cp) xi gw := fun g hg ⟨hgi, hgw⟩ => by
    rw [hM'_eq] at hg
    rcases Multiset.mem_cons.mp hg with rfl | hg
    · have := Nat.le_of_dvd (by clear * - hxi_ge3; omega) hgi
      clear * - this hxi_le hL_bd hgv_geL hgvw hx1_3 h12; omega
    · rcases Multiset.mem_cons.mp hg with rfl | hg
      · exact hxi_nd_gw hgw
      · rcases Multiset.mem_cons.mp hg with rfl | hg
        · exact hnd_pair g xi hxj_3 hxi_3 (Ne.symm hne_ij) hgi
        · rcases Multiset.mem_cons.mp hg with rfl | hg
          · exact hnd_pair g xi hxk_3 hxi_3 (Ne.symm hne_ik) hgi
          · have hgle := Nat.le_of_dvd (by clear * - hxi_ge3; omega) hgi
            have hgL := hBC'_geL g hg; clear * - hgL hgle hxi_le hL_bd hx1_3 h12; omega
  have hne_p1 : p1C.sum ≠ p1B.sum := by
    intro heq
    by_cases hB0 : p1B.card = 0
    · have h0s : p1B.sum = 0 := by rw [Multiset.card_eq_zero.mp hB0, Multiset.sum_zero]
      clear * - heq h0s hp1_sum hxj_ge3 hxk_ge3; omega
    · by_cases hC0 : p1C.card = 0
      · have h0s : p1C.sum = 0 := by rw [Multiset.card_eq_zero.mp hC0, Multiset.sum_zero]
        clear * - heq h0s hp1_sum hxj_ge3 hxk_ge3; omega
      · have hB1 : p1B.card = 1 := by clear * - hp1_card hB0 hC0; omega
        have hC1 : p1C.card = 1 := by clear * - hp1_card hB0 hC0; omega
        rcases Multiset.card_eq_one.mp hB1 with ⟨u, hu⟩; rcases Multiset.card_eq_one.mp hC1 with ⟨v, hv⟩
        rw [hu, hv, Multiset.sum_singleton, Multiset.sum_singleton] at heq
        have h1 := hp1_eq; rw [hu, hv, heq, Multiset.singleton_add] at h1
        have hnd2 : (xj ::ₘ xk ::ₘ 0).Nodup := (Multiset.nodup_cons.mp hnodup3).2
        rw [← h1] at hnd2; simp at hnd2
  -- Helper: any split (B1f, C1f) of (B_L', C_L) cannot have (p1C + C1f).sum = (p1B + B1f).sum (mod L)!
  have hno_tie0 : ∀ (B1f C1f : Multiset ℕ), B1f ≤ B_L' → C1f ≤ C_L → (p1C + C1f).sum ≠ (p1B + B1f).sum := by
    intro B1f C1f hB1le hC1le hbal
    have hL_B1 : L ∣ B1f.sum := Multiset.dvd_sum (fun x hx => hBL'_L x (Multiset.mem_of_le hB1le hx))
    have hL_C1 : L ∣ C1f.sum := Multiset.dvd_sum (fun y hy => hC_L_L y (Multiset.mem_of_le hC1le hy))
    rw [Multiset.sum_add, Multiset.sum_add] at hbal
    by_cases hle : p1B.sum ≤ p1C.sum
    · have hd : L ∣ (p1C.sum - p1B.sum) := by
        have := Nat.dvd_sub hL_B1 hL_C1
        rwa [show B1f.sum - C1f.sum = p1C.sum - p1B.sum by clear * - hbal hle; omega] at this
      have := Nat.le_of_dvd (by clear * - hne_p1 hle; omega) hd; clear * - this hp1_sum hjk_sum_bd; omega
    · have hd : L ∣ (p1B.sum - p1C.sum) := by
        have := Nat.dvd_sub hL_C1 hL_B1
        rwa [show C1f.sum - B1f.sum = p1B.sum - p1C.sum by clear * - hbal hle; omega] at this
      have := Nat.le_of_dvd (by clear * - hne_p1 hle; omega) hd; clear * - this hp1_sum hjk_sum_bd; omega
  -- Helper: any split (B1f, C1f) of (B_L', C_L) cannot have (p1C + C1f).sum - (p1B + B1f).sum = zB - gv (or gv - zB) mod L!
  have hno_tiewv : ∀ (B1f C1f : Multiset ℕ), B1f ≤ B_L' → C1f ≤ C_L →
      ((p1C + C1f).sum : ℤ) - ((p1B + B1f).sum : ℤ) ≠ (zB : ℤ) - (gv : ℤ) := by
    intro B1f C1f hB1le hC1le hdiff
    have hL_B1 : L ∣ B1f.sum := Multiset.dvd_sum (fun x hx => hBL'_L x (Multiset.mem_of_le hB1le hx))
    have hL_C1 : L ∣ C1f.sum := Multiset.dvd_sum (fun y hy => hC_L_L y (Multiset.mem_of_le hC1le hy))
    simp only [Multiset.sum_add, Nat.cast_add] at hdiff
    have hL_diff : (L : ℤ) ∣ ((p1C.sum : ℤ) - (p1B.sum : ℤ)) := by
      have h1 : (L : ℤ) ∣ ((zB : ℤ) - (gv : ℤ) + (B1f.sum : ℤ) - (C1f.sum : ℤ)) :=
        dvd_sub (dvd_add (dvd_sub (Int.ofNat_dvd.mpr hzB_L) (Int.ofNat_dvd.mpr hL_gv))
          (Int.ofNat_dvd.mpr hL_B1)) (Int.ofNat_dvd.mpr hL_C1)
      rwa [show (zB : ℤ) - (gv : ℤ) + (B1f.sum : ℤ) - (C1f.sum : ℤ) = (p1C.sum : ℤ) - (p1B.sum : ℤ) by clear * - hdiff; omega] at h1
    have hd : L ∣ Int.natAbs ((p1C.sum : ℤ) - (p1B.sum : ℤ)) := Int.ofNat_dvd_left.mp hL_diff
    have := Nat.le_of_dvd (by clear * - hne_p1; omega) hd
    clear * - this hp1_sum hjk_sum_bd; omega
  have hB'_ge3 : ∀ x ∈ Bp', 3 ≤ x := fun x hx => by
    rcases Multiset.mem_cons.mp hx with rfl | hx; clear * - hgv4 hgvw; omega; exact (hB_bd x (Multiset.mem_of_mem_erase hx)).1
  have hC'_ge3 : ∀ y ∈ Cp, 3 ≤ y := fun y hy => (hC_bd y hy).1
  have hBL'_bd : ∀ x ∈ B_L', 3 ≤ x ∧ x ≤ zB := fun x hx =>
    ⟨by have := hBL'_geL x hx; clear * - this hL12; omega, hzB_max x (Multiset.mem_of_mem_erase hx)⟩
  have hCL_bd : ∀ y ∈ C_L, 3 ≤ y ∧ y ≤ gv := fun y hy => hC_bd y (by rw [hCp_s]; exact Multiset.mem_add.mpr (Or.inr hy))
  have hp1_le : xj ::ₘ xk ::ₘ 0 ≤ p1B + p1C := by rw [hp1_eq]
  have hp2_le : xi ::ₘ gw ::ₘ 0 ≤ (gw ::ₘ p2B_x) + p2C_x := by
    rw [Multiset.cons_add, hp2x_eq, Multiset.cons_swap]
  have hBs_alt : zB + p1B.sum + (gw + p2B_x.sum) + B_L'.sum = d := by
    have : B_x.sum = p1B.sum + p2B_x.sum := by rw [← hB_x_eq, Multiset.sum_add]
    clear * - hBs this; omega
  have hCs_alt : gv + p1C.sum + p2C_x.sum + C_L.sum = d := by
    have : C_x.sum = p1C.sum + p2C_x.sum := by rw [← hC_x_eq, Multiset.sum_add]
    clear * - hCs this; omega
  set Lb := B_L'.sort (· ≤ ·); set Lc := C_L.sort (· ≤ ·)
  have hLb_len : Lb.length = B_L'.card := Multiset.length_sort (· ≤ ·)
  have hLc_len : Lc.length = C_L.card := Multiset.length_sort (· ≤ ·)
  by_cases hgv_le_zB : gv ≤ zB
  · -- Subcase gv ≤ zB: glue at (zB, gv)!
    set k_lo := p - 3 - min (p - 3) C_L.card
    set k_hi := min (p - 3) B_L'.card
    have hk_lohi : k_lo ≤ k_hi := by dsimp [k_lo, k_hi]; clear * - hcard_tot hp4 hpq; omega
    -- U_p(k_lo) ≥ -(gv - 2) unconditionally!
    have hQ_lo : -((gv : ℤ) - 2) ≤ (p1C.sum + maxSum Lc (p - 3 - k_lo) : ℤ) - (p1B.sum + minSum Lb k_lo : ℤ) := by
      by_cases hle : p - 3 ≤ C_L.card
      · have hkl : k_lo = 0 := by dsimp [k_lo]; rw [Nat.min_eq_left hle, Nat.sub_self]
        rw [hkl, Nat.sub_zero]; simp only [minSum, List.take_zero, List.sum_nil]
        clear * - hp1_sum hjk_sum_bd hgv_geL; omega
      · have hlt : C_L.card < p - 3 := by clear * - hle; omega
        have hkl : k_lo = p - 3 - C_L.card := by dsimp [k_lo]; rw [Nat.min_eq_right (by clear * - hlt; omega)]
        have hr_eq : p - 3 - k_lo = C_L.card := by rw [hkl]; clear * - hlt; omega
        rw [hr_eq]
        have hLc_all : maxSum Lc C_L.card = C_L.sum := by
          unfold maxSum; rw [hLc_len, Nat.sub_self, List.drop_zero, ← Multiset.sum_coe, Multiset.sort_eq]
        rw [hLc_all]
        have hk_le : k_lo ≤ B_L'.card := by rw [hkl]; clear * - hcard_tot hlt hp4 hpq; omega
        have hsum_Lb : minSum Lb k_lo + maxSum Lb (B_L'.card - k_lo) = B_L'.sum :=
          minSum_add_maxSum_eq_sum (M := B_L') hk_le
        clear * - hBs_alt hCs_alt hsum_Lb hp1_sum hp2_sum hxi_le hzB_geL hL_bd hx1_3 h12 hgvw; omega
    by_cases hP_hi : (p1C.sum + minSum Lc (p - 3 - k_hi) : ℤ) - (p1B.sum + maxSum Lb k_hi : ℤ) ≤ (zB : ℤ) - 2
    · rcases helly_1d_or_jump hk_lohi
          (fun k => (p1C.sum + minSum Lc (p - 3 - k) : ℤ) - (p1B.sum + maxSum Lb k : ℤ) ≤ (zB : ℤ) - 2)
          (fun k => -((gv : ℤ) - 2) ≤ (p1C.sum + maxSum Lc (p - 3 - k) : ℤ) - (p1B.sum + minSum Lb k : ℤ))
          hP_hi hQ_lo with ⟨k, hk_lo', hk_hi', hLk, hUk⟩ | ⟨k, hk_lo', hk_lt', hnotP, hnotQ⟩
      · exact solve_2pair_gen_overlap (by clear * - hgv4; omega) hgv_le_zB hp4 hpq (Or.inl rfl)
          hB_alt hC_eq hBp'_eq hCp_s hB_sum hC_sum hpq_s hBC_pq hB'_ge3 hC'_ge3 hBL'_bd hCL_bd
          hp1_card hp2_card hp1_le hnd_jk' hp2_le hnd_iw'
          (le_trans hk_hi' (Nat.min_le_right _ _)) (by dsimp [k_lo] at hk_lo'; clear * - hk_lo'; omega)
          (le_trans hk_hi' (Nat.min_le_left _ _)) hLk hUk
          (fun B1f _ C1f _ hBsp hCsp _ _ _ hdiff => absurd hdiff (hno_tiewv B1f C1f
            (by rw [hBsp]; exact Multiset.le_add_right _ _) (by rw [hCsp]; exact Multiset.le_add_right _ _)))
          (fun B1f _ C1f _ hBsp hCsp _ _ hbal => absurd hbal (hno_tie0 B1f C1f
            (by rw [hBsp]; exact Multiset.le_add_right _ _) (by rw [hCsp]; exact Multiset.le_add_right _ _)))
      · dsimp [Lb, Lc] at hnotP hnotQ
        exact triple_modL_jump_close (L := L) hgv4 hgv_le_zB hp4 hpq (Or.inl rfl)
          hB_alt hC_eq hBp'_eq hCp_s hB_sum hC_sum hpq_s hBC_pq hB'_ge3 hC'_ge3 hBL'_bd hCL_bd
          hp1_card hp2_card hp1_le hnd_jk' hp2_le hnd_iw' hL12 hL_gv hBL'_L hC_L_L hne_p1
          ⟨by clear * - hp1_sum hjk_sum_bd; omega, by clear * - hp1_sum hjk_sum_bd; omega⟩
          hk_lo' hk_lt' (by clear * - hnotP; omega) (by clear * - hnotQ; omega) (by
            rintro ⟨hgw1, _, _⟩
            have hd : L ∣ 1 := by
              have := Nat.dvd_sub hzB_L hL_gv; rwa [show zB - gv = 1 by clear * - hgw1; omega] at this
            have := Nat.le_of_dvd Nat.one_pos hd; clear * - this hL12; omega)
    · -- L_p(k_hi) > zB - 2 -> B_L'.card < p - 3 and minSum(C_L, p - 3 - B_L'.card) ≥ zB + B_L'.sum -> hclose_star_or_c4!
      have hBL_lt : B_L'.card < p - 3 := by
        by_contra hge
        have hkh : k_hi = p - 3 := Nat.min_eq_left (by clear * - hge; omega)
        rw [hkh, Nat.sub_self] at hP_hi; simp only [minSum, List.take_zero, List.sum_nil] at hP_hi
        exact hP_hi (by clear * - hp1_sum hjk_sum_bd hzB_geL; omega)
      have hkh : k_hi = B_L'.card := Nat.min_eq_right (by clear * - hBL_lt; omega)
      rw [hkh] at hP_hi
      have hLb_all : maxSum Lb B_L'.card = B_L'.sum := by
        unfold maxSum; rw [hLb_len, Nat.sub_self, List.drop_zero, ← Multiset.sum_coe, Multiset.sort_eq]
      rw [hLb_all] at hP_hi
      have hL_list : ∀ (M : List ℕ), (∀ w ∈ M, L ∣ w) → L ∣ M.sum := fun M hM => by
        induction M with
        | nil => simp
        | cons a t ih => simp only [List.sum_cons]; exact Nat.dvd_add (hM a (by simp)) (ih (fun w hw => hM w (by simp [hw])))
      have hL_ms : L ∣ minSum Lc (p - 3 - B_L'.card) :=
        hL_list _ (fun w hw => hC_L_L w ((Multiset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hw)))
      have hL_zB_BL : L ∣ (zB + B_L'.sum) := Nat.dvd_add hzB_L (Multiset.dvd_sum hBL'_L)
      have hms_ge : zB + B_L'.sum ≤ minSum Lc (p - 3 - B_L'.card) := by
        rcases hL_ms with ⟨qm, hqm⟩; rcases hL_zB_BL with ⟨qz, hqz⟩
        by_contra hlt
        have hq : qm + 1 ≤ qz := by
          by_contra hge; have : L * qz ≤ L * qm := Nat.mul_le_mul_left L (by omega)
          clear * - this hqm hqz hlt; omega
        have hgap : minSum Lc (p - 3 - B_L'.card) + L ≤ zB + B_L'.sum := by
          have := Nat.mul_le_mul_left L hq; rw [mul_add, mul_one, ← hqm, ← hqz] at this; exact this
        clear * - hP_hi hgap hp1_sum hjk_sum_bd; omega
      exact hclose_star_or_c4 hBL_lt hms_ge
  · -- Subcase zB < gv: swap B and C to glue at (gv, zB)!
    have hzB_le_gv : zB ≤ gv := by clear * - hgv_le_zB; omega
    set k_lo := p - 3 - min (p - 3) B_L'.card
    set k_hi := min (p - 3) C_L.card
    have hk_lohi : k_lo ≤ k_hi := by dsimp [k_lo, k_hi]; clear * - hcard_tot hp4 hpq; omega
    -- L_p_sw(k_hi) ≤ gv - 2 unconditionally!
    have hP_hi : (p1B.sum + minSum Lb (p - 3 - k_hi) : ℤ) - (p1C.sum + maxSum Lc k_hi : ℤ) ≤ (gv : ℤ) - 2 := by
      by_cases hle : p - 3 ≤ C_L.card
      · have hkh : k_hi = p - 3 := Nat.min_eq_left hle
        rw [hkh, Nat.sub_self]; simp only [minSum, List.take_zero, List.sum_nil]
        clear * - hp1_sum hjk_sum_bd hgv_geL; omega
      · have hlt : C_L.card < p - 3 := by clear * - hle; omega
        have hkh : k_hi = C_L.card := Nat.min_eq_right (by clear * - hlt; omega)
        rw [hkh]
        have hLc_all : maxSum Lc C_L.card = C_L.sum := by
          unfold maxSum; rw [hLc_len, Nat.sub_self, List.drop_zero, ← Multiset.sum_coe, Multiset.sort_eq]
        rw [hLc_all]
        have hr_le : p - 3 - C_L.card ≤ B_L'.card := by clear * - hcard_tot hlt hp4 hpq; omega
        have hsum_Lb : minSum Lb (p - 3 - C_L.card) + maxSum Lb (B_L'.card - (p - 3 - C_L.card)) = B_L'.sum :=
          minSum_add_maxSum_eq_sum (M := B_L') hr_le
        clear * - hBs_alt hCs_alt hsum_Lb hp1_sum hp2_sum hxi_le hzB_geL hL_bd hx1_3 h12 hgvw; omega
    by_cases hQ_lo : -((zB : ℤ) - 2) ≤ (p1B.sum + maxSum Lb (p - 3 - k_lo) : ℤ) - (p1C.sum + minSum Lc k_lo : ℤ)
    · apply realizable2_swap_bc
      have hBC_pq' : C.card + B.card = p + q := by clear * - hBC_pq; omega
      have hp1_card' : p1C.card + p1B.card = 2 := by clear * - hp1_card; omega
      have hp2_card' : p2C_x.card + (gw ::ₘ p2B_x).card = 2 := by clear * - hp2_card; omega
      have hp1_le' : xj ::ₘ xk ::ₘ 0 ≤ p1C + p1B := by rw [add_comm, hp1_eq]
      have hp2_le' : xi ::ₘ gw ::ₘ 0 ≤ p2C_x + (gw ::ₘ p2B_x) := by rw [add_comm]; exact hp2_le
      have hnd_jk_sw : NoDivIn (Cp + Bp') xj xk := fun g hg h => hnd_jk' g (by rwa [add_comm]) h
      have hnd_iw_sw : NoDivIn (Cp + Bp') xi gw := fun g hg h => hnd_iw' g (by rwa [add_comm]) h
      rcases helly_1d_or_jump hk_lohi
          (fun k => (p1B.sum + minSum Lb (p - 3 - k) : ℤ) - (p1C.sum + maxSum Lc k : ℤ) ≤ (gv : ℤ) - 2)
          (fun k => -((zB : ℤ) - 2) ≤ (p1B.sum + maxSum Lb (p - 3 - k) : ℤ) - (p1C.sum + minSum Lc k : ℤ))
          hP_hi hQ_lo with ⟨k, hk_lo', hk_hi', hLk, hUk⟩ | ⟨k, hk_lo', hk_lt', hnotP, hnotQ⟩
      · exact solve_2pair_gen_overlap (by clear * - hzB_geL hL12; omega) hzB_le_gv hp4 hpq (Or.inl rfl)
          hC_eq hB_alt hCp_s hBp'_eq hC_sum hB_sum hpq_s hBC_pq' hC'_ge3 hB'_ge3 hCL_bd hBL'_bd
          hp1_card' hp2_card' hp1_le' hnd_jk_sw hp2_le' hnd_iw_sw
          (le_trans hk_hi' (Nat.min_le_right _ _)) (by dsimp [k_lo] at hk_lo'; clear * - hk_lo'; omega)
          (le_trans hk_hi' (Nat.min_le_left _ _)) hLk hUk
          (fun C1f _ B1f _ hCsp hBsp _ _ _ hdiff => absurd (by clear * - hdiff; omega) (hno_tiewv B1f C1f
            (by rw [hBsp]; exact Multiset.le_add_right _ _) (by rw [hCsp]; exact Multiset.le_add_right _ _)))
          (fun C1f _ B1f _ hCsp hBsp _ _ hbal => absurd hbal.symm (hno_tie0 B1f C1f
            (by rw [hBsp]; exact Multiset.le_add_right _ _) (by rw [hCsp]; exact Multiset.le_add_right _ _)))
      · dsimp [Lb, Lc] at hnotP hnotQ
        exact triple_modL_jump_close (L := L) (by clear * - hzB_geL hL12; omega) hzB_le_gv hp4 hpq (Or.inl rfl)
          hC_eq hB_alt hCp_s hBp'_eq hC_sum hB_sum hpq_s hBC_pq' hC'_ge3 hB'_ge3 hCL_bd hBL'_bd
          hp1_card' hp2_card' hp1_le' hnd_jk_sw hp2_le' hnd_iw_sw hL12 hzB_L hC_L_L hBL'_L hne_p1.symm
          ⟨by clear * - hp1_sum hjk_sum_bd; omega, by clear * - hp1_sum hjk_sum_bd; omega⟩
          hk_lo' hk_lt' (by clear * - hnotP; omega) (by clear * - hnotQ; omega) (by
            rintro ⟨hgw1, _, _⟩
            have hd : L ∣ 1 := by
              have := Nat.dvd_sub hL_gv hzB_L; rwa [show gv - zB = 1 by clear * - hgw1; omega] at this
            have := Nat.le_of_dvd Nat.one_pos hd; clear * - this hL12; omega)
    · -- U_p_sw(k_lo) < -(zB - 2) -> B_L'.card < p - 3 and minSum(C_L, p - 3 - B_L'.card) ≥ zB + B_L'.sum -> hclose_star_or_c4!
      have hBL_lt : B_L'.card < p - 3 := by
        by_contra hge
        have hkl : k_lo = 0 := by dsimp [k_lo]; rw [Nat.min_eq_left (by clear * - hge; omega), Nat.sub_self]
        rw [hkl, Nat.sub_zero] at hQ_lo; simp only [minSum, List.take_zero, List.sum_nil] at hQ_lo
        exact hQ_lo (by clear * - hp1_sum hjk_sum_bd hzB_geL; omega)
      have hkl : k_lo = p - 3 - B_L'.card := by dsimp [k_lo]; rw [Nat.min_eq_right (by clear * - hBL_lt; omega)]
      have hr_eq : p - 3 - k_lo = B_L'.card := by rw [hkl]; clear * - hBL_lt; omega
      rw [hr_eq, hkl] at hQ_lo
      have hLb_all : maxSum Lb B_L'.card = B_L'.sum := by
        unfold maxSum; rw [hLb_len, Nat.sub_self, List.drop_zero, ← Multiset.sum_coe, Multiset.sort_eq]
      rw [hLb_all] at hQ_lo
      have hL_list : ∀ (M : List ℕ), (∀ w ∈ M, L ∣ w) → L ∣ M.sum := fun M hM => by
        induction M with
        | nil => simp
        | cons a t ih => simp only [List.sum_cons]; exact Nat.dvd_add (hM a (by simp)) (ih (fun w hw => hM w (by simp [hw])))
      have hL_ms : L ∣ minSum Lc (p - 3 - B_L'.card) :=
        hL_list _ (fun w hw => hC_L_L w ((Multiset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hw)))
      have hL_zB_BL : L ∣ (zB + B_L'.sum) := Nat.dvd_add hzB_L (Multiset.dvd_sum hBL'_L)
      have hms_ge : zB + B_L'.sum ≤ minSum Lc (p - 3 - B_L'.card) := by
        rcases hL_ms with ⟨qm, hqm⟩; rcases hL_zB_BL with ⟨qz, hqz⟩
        by_contra hlt
        have hq : qm + 1 ≤ qz := by
          by_contra hge; have : L * qz ≤ L * qm := Nat.mul_le_mul_left L (by omega)
          clear * - this hqm hqz hlt; omega
        have hgap : minSum Lc (p - 3 - B_L'.card) + L ≤ zB + B_L'.sum := by
          have := Nat.mul_le_mul_left L hq; rw [mul_add, mul_one, ← hqm, ← hqz] at this; exact this
        clear * - hQ_lo hgap hp1_sum hjk_sum_bd; omega
      exact hclose_star_or_c4 hBL_lt hms_ge

private lemma solve_triple {d p q s gw gv x1 x2 x3 : ℕ} {B C Bp Cp M_rem : Multiset ℕ}
    (hgv4 : 4 ≤ gv) (hgvw : gv ≤ gw) (hp4 : 4 ≤ p) (hpq : p ≤ q)
    (hB_eq : B = gw ::ₘ Bp) (hC_eq : C = gv ::ₘ Cp)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d) (hpq_s : p + q + s = d)
    (hBC_pq : B.card + C.card = p + q)
    (hBp3 : 3 ≤ Bp.card) (hCp3 : 3 ≤ Cp.card)
    (hB_bd : ∀ x ∈ Bp, 3 ≤ x ∧ x ≤ gw) (hC_bd : ∀ y ∈ Cp, 3 ≤ y ∧ y ≤ gv)
    (hB_gcd : B.gcd = 1) (hC_gcd : C.gcd = 1)
    (hM_eq : Bp + Cp = x1 ::ₘ x2 ::ₘ x3 ::ₘ M_rem)
    (hx1_3 : 3 ≤ x1) (h12 : x1 < x2) (h23 : x2 < x3)
    (hn12 : ¬ x1 ∣ x2) (hn13 : ¬ x1 ∣ x3) (hn23 : ¬ x2 ∣ x3)
    (hM_rem_dvd : ∀ u ∈ M_rem, x1 ∣ u ∧ x2 ∣ u ∧ x3 ∣ u) :
    Realizable2 d p q s B C := by
  set L := Nat.lcm x1 (Nat.lcm x2 x3)
  have h1L : x1 ∣ L := Nat.dvd_lcm_left _ _
  have h2L : x2 ∣ L := dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)
  have h3L : x3 ∣ L := dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _)
  have hL_pos : 0 < L := Nat.lcm_pos (by clear * - hx1_3; omega) (Nat.lcm_pos (by clear * - hx1_3 h12; omega) (by clear * - hx1_3 h12 h23; omega))
  have hL_bd : x2 + x3 + 4 ≤ L := triple_lcm_bound hx1_3 h12 h23 hn12 hn13 hn23 hL_pos h1L h2L h3L
  have hM_rem_L : ∀ u ∈ M_rem, L ∣ u := fun u hu => by
    rcases hM_rem_dvd u hu with ⟨h1, h2, h3⟩; exact Nat.lcm_dvd h1 (Nat.lcm_dvd h2 h3)
  have hM_rem_geL : ∀ u ∈ M_rem, L ≤ u := fun u hu => by
    have hu3 : 3 ≤ u := by
      have huM : u ∈ Bp + Cp := by rw [hM_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hu))
      rcases Multiset.mem_add.mp huM with h | h; exact (hB_bd u h).1; exact (hC_bd u h).1
    exact Nat.le_of_dvd (by clear * - hu3; omega) (hM_rem_L u hu)
  by_cases h1 : ¬ x1 ∣ gv
  · exact solve_triple_t1 hgv4 hgvw hp4 hpq hB_eq hC_eq hB_sum hC_sum hpq_s hBC_pq hBp3 hCp3
      hB_bd hC_bd hM_eq hx1_3 h12 h23 hn12 hn13 hn23 rfl hL_bd hM_rem_L hM_rem_geL rfl h1
  · by_cases h2 : ¬ x2 ∣ gv
    · exact solve_triple_t1 hgv4 hgvw hp4 hpq hB_eq hC_eq hB_sum hC_sum hpq_s hBC_pq hBp3 hCp3
        hB_bd hC_bd hM_eq hx1_3 h12 h23 hn12 hn13 hn23 rfl hL_bd hM_rem_L hM_rem_geL
        (by rw [Multiset.cons_swap]) h2
    · by_cases h3 : ¬ x3 ∣ gv
      · exact solve_triple_t1 (xj := x1) (xk := x2) hgv4 hgvw hp4 hpq hB_eq hC_eq hB_sum hC_sum hpq_s hBC_pq hBp3 hCp3
          hB_bd hC_bd hM_eq hx1_3 h12 h23 hn12 hn13 hn23 rfl hL_bd hM_rem_L hM_rem_geL
          (by simp only [← Multiset.singleton_add]; abel) h3
      · push Not at h1 h2 h3
        exact solve_triple_t2 hgv4 hgvw hp4 hpq hB_eq hC_eq hB_sum hC_sum hpq_s hBC_pq hBp3
          hB_bd hC_bd hB_gcd hC_gcd hM_eq hx1_3 h12 h23 hn12 hn13 hn23
          (Nat.lcm_dvd h1 (Nat.lcm_dvd h2 h3)) hM_rem_L hM_rem_geL

private lemma proof_H1 :
    root_H1 := by
  intro d p q s w v B C hv4 hvw hp4 hpq hpq_s hB_sum hC_sum hB_gcd hC_gcd
    hB4 hC4 hBC_pq hB3 hC3 hwB hwmax hvC hvmax htri
  set Bp := B.erase w; set Cp := C.erase v
  have hB_eq : B = w ::ₘ Bp := (Multiset.cons_erase hwB).symm
  have hC_eq : C = v ::ₘ Cp := (Multiset.cons_erase hvC).symm
  have hBp3 : 3 ≤ Bp.card := by
    have := congrArg Multiset.card hB_eq; rw [Multiset.card_cons] at this; clear * - this hB4; omega
  have hCp3 : 3 ≤ Cp.card := by
    have := congrArg Multiset.card hC_eq; rw [Multiset.card_cons] at this; clear * - this hC4; omega
  have hB_bd : ∀ x ∈ Bp, 3 ≤ x ∧ x ≤ w := fun x hx => ⟨hB3 x (Multiset.mem_of_mem_erase hx), hwmax x (Multiset.mem_of_mem_erase hx)⟩
  have hC_bd : ∀ y ∈ Cp, 3 ≤ y ∧ y ≤ v := fun y hy => ⟨hC3 y (Multiset.mem_of_mem_erase hy), hvmax y (Multiset.mem_of_mem_erase hy)⟩
  rcases htri with ⟨x1, x2, x3, M_rem, hM_eq, hx1_3, h12, h23, hn12, hn13, hn23, hM_rem_dvd⟩
  change Realizable2 d p q s B C
  exact solve_triple hv4 hvw hp4 hpq hB_eq hC_eq hB_sum hC_sum hpq_s hBC_pq
    hBp3 hCp3 hB_bd hC_bd hB_gcd hC_gcd hM_eq hx1_3 h12 h23 hn12 hn13 hn23 hM_rem_dvd

private lemma root_main :
    root_H1 → root_H2 → root_H3 →
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1.H4 := by
  intro h1 h2 h3 d p q s w v B C hv4 hvw hp4 hpq hpq_s hB_sum hC_sum hB_gcd hC_gcd
    hB4 hC4 hBC_pq hB3 hC3 hwB hwmax hvC hvmax hm1 hcase
  rcases hcase with ⟨g, hg_M, x0, hx0_er, hng_x0, hall_g⟩ | htri
  · by_cases hgwv : g ∣ w ∨ g ∣ v
    · exact h2 d p q s w v g x0 B C hv4 hvw hp4 hpq hpq_s hB_sum hC_sum hB_gcd hC_gcd
        hB4 hC4 hBC_pq hB3 hC3 hwB hwmax hvC hvmax hm1 hg_M hx0_er hng_x0 hall_g hgwv
    · push Not at hgwv
      exact h3 d p q s w v g x0 B C hv4 hvw hp4 hpq hpq_s hB_sum hC_sum hB_gcd hC_gcd
        hB4 hC4 hBC_pq hB3 hC3 hwB hwmax hvC hvmax hm1 hg_M hx0_er hng_x0 hall_g hgwv.1 hgwv.2
  · exact h1 d p q s w v B C hv4 hvw hp4 hpq hpq_s hB_sum hC_sum hB_gcd hC_gcd
      hB4 hC4 hBC_pq hB3 hC3 hwB hwmax hvC hvmax htri

private lemma solution_impl : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1.H4 :=
  root_main proof_H1 proof_H2 proof_H3

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4

theorem OMA.solution : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1.H4 :=
  OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4.solution_impl
