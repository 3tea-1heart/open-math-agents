import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1

-- Proof of aist-zieve-conjecture-three-branch-points.R1.H2.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2
-- Credit: @pokemonlover1234
--
-- Proves the H2 leaf of H2.R1.H2.R1: non-K1 triples that are either non-const+1
-- spread-1, or const+1 hitting K2 (q = 3, w = 3) or both sides max <= 3 (w = v = 3).
-- Combines sorted-tail IVT + jump duality (Spread-1), the d2 = 3 cap (K2), and the
-- even/odd p, float, and opWB constructions (w = v = 3) plus k3_d13_33331_33331.

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2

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

private lemma multiset_sub_replicate {m : Multiset ℕ} {v k : ℕ} (hk : k ≤ m.count v) :
    ∃ r : Multiset ℕ, m = Multiset.replicate k v + r := by
  induction k generalizing m with
  | zero => exact ⟨m, by simp⟩
  | succ k ih =>
    have hvm : v ∈ m := Multiset.count_pos.mp (by omega)
    have hk' : k ≤ (m.erase v).count v := by
      rw [Multiset.count_erase_self]; omega
    rcases ih hk' with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    rw [Multiset.replicate_succ, Multiset.cons_add, ← hr, Multiset.cons_erase hvm]

private lemma multiset_gcd_eq_one_of_mem_two_odd {m : Multiset ℕ}
    (h2 : 2 ∈ m) {u : ℕ} (hu : u ∈ m) (hodd : Odd u) : m.gcd = 1 := by
  have hd2 : m.gcd ∣ 2 := Multiset.gcd_dvd h2
  have hdu : m.gcd ∣ u := Multiset.gcd_dvd hu
  have hle2 : m.gcd ≤ 2 := Nat.le_of_dvd (by decide) hd2
  have hne0 : m.gcd ≠ 0 := by
    intro h0; rw [h0] at hd2; exact absurd (zero_dvd_iff.mp hd2) (by decide)
  have hne2 : m.gcd ≠ 2 := by
    intro h2eq; rw [h2eq] at hdu
    rcases hodd with ⟨t, rfl⟩
    rcases hdu with ⟨r, hr⟩
    omega
  omega

/-- If every element of `m` equals `k`, then `m = Multiset.replicate m.card k`. -/
private lemma multiset_eq_replicate_of_all_eq {m : Multiset ℕ} {k : ℕ}
    (h : ∀ x ∈ m, x = k) : m = Multiset.replicate m.card k :=
  Multiset.eq_replicate_card.mpr h

/-- Cardinality and sum decomposition for a multiset supported on `{1, 2, 3}`. -/
private lemma multiset_card_sum_123 {m : Multiset ℕ}
    (hpos : ∀ x ∈ m, 0 < x) (hle3 : ∀ x ∈ m, x ≤ 3) :
    m.card = m.count 1 + m.count 2 + m.count 3 ∧
    m.sum = m.count 1 + 2 * m.count 2 + 3 * m.count 3 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hxpos : 0 < x := hpos x (Multiset.mem_cons_self _ _)
    have hxle : x ≤ 3 := hle3 x (Multiset.mem_cons_self _ _)
    have ⟨hcard, hsum⟩ := ih (fun y hy => hpos y (Multiset.mem_cons_of_mem hy))
      (fun y hy => hle3 y (Multiset.mem_cons_of_mem hy))
    have hx123 : x = 1 ∨ x = 2 ∨ x = 3 := by omega
    rcases hx123 with rfl | rfl | rfl <;>
      simp <;> omega

/-- Cardinality and sum decomposition for a multiset supported on `{1, 2}`. -/
private lemma multiset_card_sum_12 {m : Multiset ℕ}
    (hpos : ∀ x ∈ m, 0 < x) (hle2 : ∀ x ∈ m, x ≤ 2) :
    m.card = m.count 1 + m.count 2 ∧
    m.sum = m.count 1 + 2 * m.count 2 := by
  have ⟨hc, hs⟩ := multiset_card_sum_123 hpos (fun x hx => le_trans (hle2 x hx) (by omega))
  have hc3 : m.count 3 = 0 := Multiset.count_eq_zero.mpr (fun h => by have := hle2 3 h; omega)
  omega

/-- Cardinality and sum decomposition for a multiset supported on `{2, 3, 4}`. -/
private lemma multiset_card_sum_234 {m : Multiset ℕ}
    (hge2 : ∀ x ∈ m, 2 ≤ x) (hle4 : ∀ x ∈ m, x ≤ 4) :
    m.card = m.count 2 + m.count 3 + m.count 4 ∧
    m.sum = 2 * m.count 2 + 3 * m.count 3 + 4 * m.count 4 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hxge : 2 ≤ x := hge2 x (Multiset.mem_cons_self _ _)
    have hxle : x ≤ 4 := hle4 x (Multiset.mem_cons_self _ _)
    have ⟨hcard, hsum⟩ := ih (fun y hy => hge2 y (Multiset.mem_cons_of_mem hy))
      (fun y hy => hle4 y (Multiset.mem_cons_of_mem hy))
    have hx234 : x = 2 ∨ x = 3 ∨ x = 4 := by omega
    rcases hx234 with rfl | rfl | rfl <;>
      simp <;> omega

/-- Decompose a multiset supported on `{1, 2, 3}` into replicates. -/
private lemma multiset_eq_123 {m : Multiset ℕ}
    (hpos : ∀ x ∈ m, 0 < x) (hle3 : ∀ x ∈ m, x ≤ 3) :
    m = Multiset.replicate (m.count 1) 1 + Multiset.replicate (m.count 2) 2 +
      Multiset.replicate (m.count 3) 3 := by
  ext x
  simp only [Multiset.count_add, Multiset.count_replicate]
  by_cases h1 : x = 1
  · subst h1; simp
  · by_cases h2 : x = 2
    · subst h2; simp
    · by_cases h3 : x = 3
      · subst h3; simp
      · simp only [Ne.symm h1, Ne.symm h2, Ne.symm h3, ↓reduceIte, add_zero]
        rw [Multiset.count_eq_zero]
        intro hmem
        have := hpos x hmem; have := hle3 x hmem; omega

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

private lemma minSum_mono (L : List ℕ) {j k : ℕ} (hjk : j ≤ k) : minSum L j ≤ minSum L k := by
  rw [minSum, minSum]
  have h : (L.take k).take j = L.take j := by rw [List.take_take, Nat.min_eq_left hjk]
  rw [← h]
  have := congrArg List.sum (List.take_append_drop j (L.take k))
  rw [List.sum_append] at this; omega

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

/-- Strict unit increase of `maxSum` for positive lists when `k < L.length`. -/
private lemma maxSum_succ_ge_add_one {L : List ℕ} (hpos : ∀ x ∈ L, 1 ≤ x)
    {k : ℕ} (hk : k < L.length) :
    maxSum L k + 1 ≤ maxSum L (k + 1) := by
  have hi : L.length - (k + 1) < L.length := by omega
  have hdrop : L.drop (L.length - (k + 1)) =
      L[L.length - (k + 1)]'hi :: L.drop (L.length - (k + 1) + 1) :=
    List.drop_eq_getElem_cons hi
  have hidx : L.length - (k + 1) + 1 = L.length - k := by omega
  simp only [maxSum]
  rw [hdrop, hidx, List.sum_cons]
  have h1 : 1 ≤ L[L.length - (k + 1)]'hi := hpos _ (List.getElem_mem hi)
  omega

/-- Pointwise comparison of equal-length lists implies sum comparison. -/
private lemma list_sum_le_of_getElem_le {A B : List ℕ} (hAB : A.length = B.length)
    (hle : ∀ i (hi : i < A.length), A[i]'hi ≤ B[i]'(hAB ▸ hi)) : A.sum ≤ B.sum := by
  induction A generalizing B with
  | nil => cases B <;> simp_all
  | cons a as ih =>
    cases B with
    | nil => simp at hAB
    | cons b bs =>
      simp only [List.sum_cons]
      have h0 : a ≤ b := hle 0 (Nat.zero_lt_succ _)
      have htl : as.sum ≤ bs.sum := ih (Nat.succ.inj hAB) (fun i hi => hle (i + 1) (Nat.succ_lt_succ hi))
      omega

/-- Head Golden Crossing for sorted lists: `minSum L (k + 1) ≤ maxSum L k + L[0]`. -/
private lemma head_golden_crossing {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    {k : ℕ} (hk : k < L.length) :
    minSum L (k + 1) ≤ maxSum L k + L[0]'(by omega) := by
  have htake : L.take (k + 1) = L[0]'(by omega) :: (L.tail).take k := by
    cases L with
    | nil => simp at hk
    | cons a t => simp
  rw [minSum, htake, List.sum_cons, maxSum]
  suffices h : ((L.tail).take k).sum ≤ (L.drop (L.length - k)).sum by omega
  have hlen1 : ((L.tail).take k).length = k := by
    rw [List.length_take, List.length_tail]; omega
  have hlen2 : (L.drop (L.length - k)).length = k := by
    rw [List.length_drop]; omega
  apply list_sum_le_of_getElem_le (by omega)
  intro i hi
  rw [hlen1] at hi
  rw [List.getElem_take, List.getElem_tail, List.getElem_drop]
  exact list_getElem_mono_of_pairwise hsort (by omega) (by omega)

/-- Either `L` has consecutive gap `≤ w - 2`, or every element of `L` is `1` or `w`. -/
private lemma maxGapOk_w_sub2_or_1w {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    {w : ℕ} (hw3 : 3 ≤ w) (hlo : ∀ x ∈ L, 1 ≤ x) (hhi : ∀ x ∈ L, x ≤ w) :
    maxGapOk (w - 2) L ∨ (∀ x ∈ L, x = 1 ∨ x = w) := by
  by_cases hgap : maxGapOk (w - 2) L
  · exact Or.inl hgap
  · right
    unfold maxGapOk at hgap
    push Not at hgap
    rcases hgap with ⟨i, hi, hlt⟩
    have hi_len : i < L.length := by omega
    have hLi1 : L[i]'hi_len = 1 := by
      have h1 := hlo L[i] (List.getElem_mem hi_len)
      have h2 := hhi L[i + 1] (List.getElem_mem hi)
      omega
    have hLi2 : L[i + 1]'hi = w := by
      have h1 := hlo L[i] (List.getElem_mem hi_len)
      have h2 := hhi L[i + 1] (List.getElem_mem hi)
      omega
    intro x hx
    rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
    by_cases hji : j ≤ i
    · left
      have h1 := hlo L[j] (List.getElem_mem hj)
      have h2 := list_getElem_mono_of_pairwise hsort hji hi_len
      omega
    · right
      have h1 := list_getElem_mono_of_pairwise hsort (by omega : i + 1 ≤ j) hj
      have h2 := hhi L[j] (List.getElem_mem hj)
      omega

private lemma stt_list_sum_le_mul {L : List ℕ} {M : ℕ} (hle : ∀ x ∈ L, x ≤ M) :
    L.sum ≤ M * L.length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have ha := hle a (by simp)
    have ht := ih (fun x hx => hle x (by simp [hx]))
    simp only [List.sum_cons, List.length_cons]
    have : M * (t.length + 1) = M * t.length + M := by ring
    omega

private lemma stt_list_sum_ge_mul {L : List ℕ} {M : ℕ} (hge : ∀ x ∈ L, M ≤ x) :
    M * L.length ≤ L.sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have ha := hge a (by simp)
    have ht := ih (fun x hx => hge x (by simp [hx]))
    simp only [List.sum_cons, List.length_cons]
    have : M * (t.length + 1) = M * t.length + M := by ring
    omega

private lemma stt_list_sum_le2_count1 {L : List ℕ}
    (hpos : ∀ x ∈ L, 1 ≤ x) (hle2 : ∀ x ∈ L, x ≤ 2) :
    L.sum + L.count 1 = 2 * L.length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have ha1 := hpos a (by simp)
    have ha2 := hle2 a (by simp)
    have ht := ih (fun x hx => hpos x (by simp [hx])) (fun x hx => hle2 x (by simp [hx]))
    simp only [List.sum_cons, List.length_cons, List.count_cons]
    by_cases h1 : a = 1
    · subst h1; simp only [beq_self_eq_true, ↓reduceIte]; omega
    · rw [beq_false_of_ne h1]; simp only [Bool.false_eq_true, ↓reduceIte]; omega

private lemma stt_list_sum_le3_counts {L : List ℕ}
    (hpos : ∀ x ∈ L, 1 ≤ x) (hle3 : ∀ x ∈ L, x ≤ 3) :
    L.sum + 2 * L.count 1 + L.count 2 = 3 * L.length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have ha1 := hpos a (by simp)
    have ha3 := hle3 a (by simp)
    have ht := ih (fun x hx => hpos x (by simp [hx])) (fun x hx => hle3 x (by simp [hx]))
    simp only [List.sum_cons, List.length_cons, List.count_cons]
    by_cases h1 : a = 1
    · subst h1; simp only [beq_self_eq_true, ↓reduceIte]
      have h12 : ((1 : ℕ) == 2) = false := by decide
      rw [h12]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · by_cases h2 : a = 2
      · subst h2; simp only [beq_self_eq_true, ↓reduceIte]
        have h21 : ((2 : ℕ) == 1) = false := by decide
        rw [h21]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · rw [beq_false_of_ne h1, beq_false_of_ne h2]
        simp only [Bool.false_eq_true, ↓reduceIte]; omega

private lemma stt_all_eq_of_ge_sum_eq {L : List ℕ} {M : ℕ}
    (hge : ∀ x ∈ L, M ≤ x) (hsum : L.sum = M * L.length) :
    ∀ x ∈ L, x = M := by
  induction L with
  | nil => intro x hx; cases hx
  | cons a t ih =>
    intro x hx
    have ha := hge a (by simp)
    have ht_ge := stt_list_sum_ge_mul (L := t) (fun y hy => hge y (List.mem_cons_of_mem a hy))
    simp only [List.sum_cons, List.length_cons] at hsum
    have hmul : M * (t.length + 1) = M * t.length + M := by ring
    have ha_eq : a = M := by omega
    have ht_eq : t.sum = M * t.length := by omega
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact ha_eq
    · exact ih (fun y hy => hge y (by simp [hy])) ht_eq x hxt

private lemma stt_all_le_maxSum1 {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    (hne : 1 ≤ L.length) :
    ∀ x ∈ L, x ≤ maxSum L 1 := by
  have hms1 : maxSum L 1 = L[L.length - 1]'(by omega) := by
    unfold maxSum
    have hdrop : L.drop (L.length - 1) = [L[L.length - 1]'(by omega)] := by
      apply List.ext_getElem
      · simp; omega
      · intro i hi1 hi2
        have hi0 : i = 0 := by simp at hi2; omega
        subst hi0; simp
    rw [hdrop, List.sum_singleton]
  intro x hx
  rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
  rw [hms1]
  exact list_getElem_mono_of_pairwise hsort (by omega) (by omega)

private lemma stt_sum_lt_of_pointwise {A B : List ℕ} (hlen : A.length = B.length)
    (hle : ∀ i (hi : i < A.length), A[i] ≤ B[i]'(hlen ▸ hi))
    (hlt : ∃ i, ∃ (hi : i < A.length), A[i] < B[i]'(hlen ▸ hi)) :
    A.sum < B.sum := by
  induction A generalizing B with
  | nil =>
    rcases hlt with ⟨i, hi, _⟩; simp at hi
  | cons a t ih =>
    cases B with
    | nil => simp at hlen
    | cons b u =>
      simp only [List.length_cons] at hlen
      have hlen' : t.length = u.length := by omega
      have h0 : a ≤ b := hle 0 (by simp)
      have htail_le : ∀ i (hi : i < t.length), t[i] ≤ u[i]'(hlen' ▸ hi) := fun i hi =>
        hle (i + 1) (by simp; omega)
      have htail_sum : t.sum ≤ u.sum := list_sum_le_of_getElem_le hlen' htail_le
      rcases hlt with ⟨i, hi, hlti⟩
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero] at hlti
        simp only [List.sum_cons]; omega
      | succ j =>
        simp only [List.getElem_cons_succ] at hlti
        have hts := ih hlen' htail_le ⟨j, by simp at hi; omega, hlti⟩
        simp only [List.sum_cons]; omega

private lemma stt_all_eq_of_minSum_eq_maxSum {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    {k : ℕ} (hk0 : 0 < k) (hk_lt : k < L.length)
    (heq : minSum L k = maxSum L k) :
    ∀ x ∈ L, x = L[0]'(by omega) := by
  set step := L.length - k
  have hstep1 : 1 ≤ step := by omega
  have htake_len : (L.take k).length = k := by simp; omega
  have hdrop_len : (L.drop step).length = k := by simp [step]; omega
  have hlen_eq : (L.take k).length = (L.drop step).length := by omega
  have hle_pt : ∀ i (hi : i < (L.take k).length),
      (L.take k)[i] ≤ (L.drop step)[i]'(hlen_eq ▸ hi) := fun i hi => by
    simp only [List.getElem_take, List.getElem_drop]
    exact list_getElem_mono_of_pairwise hsort (by omega) (by omega)
  have heq_pt : ∀ i (hi : i < k), L[i]'(by omega) = L[step + i]'(by omega) := by
    intro i hi
    by_contra hne
    have hle_i : L[i]'(by omega) ≤ L[step + i]'(by omega) :=
      list_getElem_mono_of_pairwise hsort (by omega) (by omega)
    have hlt_s := stt_sum_lt_of_pointwise hlen_eq hle_pt
      ⟨i, by omega, by simp only [List.getElem_take, List.getElem_drop]; omega⟩
    exact absurd heq (ne_of_lt hlt_s)
  have hall_idx : ∀ j, (hj : j < L.length) → L[j] = L[0]'(by omega) := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro hj
      by_cases hlt : j < step
      · have h1 := list_getElem_mono_of_pairwise hsort (Nat.zero_le j) hj
        have h2 := list_getElem_mono_of_pairwise hsort (by omega : j ≤ step) (by omega)
        have h3 := heq_pt 0 hk0
        simp only [Nat.add_zero] at h3
        omega
      · have hi_lt : j - step < k := by omega
        have hprev := ih (j - step) (by omega) (by omega)
        have hstep_eq := heq_pt (j - step) hi_lt
        have hidx : step + (j - step) = j := by omega
        rw [← hprev, hstep_eq]; congr 1; exact hidx.symm
  intro x hx
  rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
  exact hall_idx j hj

/-- 3-way sorted-tail trichotomy on `maxSum L k`. -/
private lemma stt_maxSum_trichotomy {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    (hpos : ∀ x ∈ L, 1 ≤ x) {k : ℕ} (hk : k ≤ L.length) :
    (L.sum + k ≤ L.length + maxSum L k) ∨
    (2 * k ≤ maxSum L k ∧ L.sum + L.count 1 + 2 * k ≤ 2 * L.length + maxSum L k ∧
      (1 ≤ k → maxSum L k = 2 * k → ∀ x ∈ L, x ≤ 2)) ∨
    (3 * k ≤ maxSum L k) := by
  set r := L.length - k
  set bot := L.take r
  set top := L.drop r
  have hsplit : bot ++ top = L := List.take_append_drop r L
  have hbot_len : bot.length = r := by simp [bot, r]
  have htop_len : top.length = k := by simp [top, r]; omega
  have hsum_split : bot.sum + top.sum = L.sum := by
    rw [← List.sum_append, hsplit]
  have htop_eq : top.sum = maxSum L k := rfl
  have hpw := List.pairwise_append.mp (hsplit ▸ hsort)
  by_cases h1 : ∃ y ∈ top, y = 1
  · left
    rcases h1 with ⟨y, hy, rfl⟩
    have hbot_le1 : ∀ a ∈ bot, a ≤ 1 := fun a ha => hpw.2.2 a ha 1 hy
    have hbot_sum : bot.sum ≤ r := by
      have := stt_list_sum_le_mul hbot_le1
      rw [hbot_len, one_mul] at this; exact this
    omega
  · push Not at h1
    have htop_ge2 : ∀ y ∈ top, 2 ≤ y := fun y hy => by
      have hp := hpos y (hsplit ▸ List.mem_append_right bot hy)
      have hne := h1 y hy
      omega
    have htop_2k : 2 * k ≤ top.sum := by
      have := stt_list_sum_ge_mul htop_ge2
      rwa [htop_len] at this
    by_cases h3 : ∃ a ∈ bot, 3 ≤ a
    · right; right
      rcases h3 with ⟨a, ha, ha3⟩
      have htop_ge3 : ∀ y ∈ top, 3 ≤ y := fun y hy => le_trans ha3 (hpw.2.2 a ha y hy)
      have := stt_list_sum_ge_mul htop_ge3
      rw [htop_len, htop_eq] at this; exact this
    · right; left
      push Not at h3
      have hbot_le2 : ∀ a ∈ bot, a ≤ 2 := fun a ha => by have := h3 a ha; omega
      have hbot_pos : ∀ a ∈ bot, 1 ≤ a := fun a ha =>
        hpos a (hsplit ▸ List.mem_append_left top ha)
      have hbot_id := stt_list_sum_le2_count1 hbot_pos hbot_le2
      have htop_c1 : top.count 1 = 0 := List.count_eq_zero.mpr (fun h => h1 1 h rfl)
      have hcnt1 : bot.count 1 = L.count 1 := by
        have := congrArg (List.count 1) hsplit
        rw [List.count_append, htop_c1, add_zero] at this
        exact this
      refine ⟨by omega, by rw [hbot_len, hcnt1] at hbot_id; omega, ?_⟩
      intro _ heq x hx
      rw [← hsplit] at hx
      rcases List.mem_append.mp hx with hxb | hxt
      · exact hbot_le2 x hxb
      · have hall2 := stt_all_eq_of_ge_sum_eq htop_ge2 (by rw [htop_len, htop_eq]; exact heq)
        have := hall2 x hxt; omega

private def formPermProd {d : ℕ} : List (List (Fin d)) → Perm (Fin d)
  | [] => 1
  | l :: ls => l.formPerm * formPermProd ls

private lemma formPermProd_apply_ne {d : ℕ} (L : List (List (Fin d))) (x : Fin d)
    (hne : formPermProd L x ≠ x) : ∃ l ∈ L, x ∈ l := by
  induction L with
  | nil => simp [formPermProd] at hne
  | cons l ls ih =>
    by_cases hls : formPermProd ls x = x
    · refine ⟨l, by simp, ?_⟩
      by_contra hnot
      have hl : l.formPerm x ≠ x := by
        simpa [formPermProd, Perm.mul_apply, hls] using hne
      exact hl (List.formPerm_apply_of_notMem hnot)
    · rcases ih hls with ⟨l', hl', hxl'⟩
      exact ⟨l', List.mem_cons_of_mem _ hl', hxl'⟩

private lemma cycleType_formPermProd {d : ℕ} (L : List (List (Fin d)))
    (hnodup : ∀ l ∈ L, l.Nodup) (hlen : ∀ l ∈ L, 2 ≤ l.length)
    (hdisj : L.Pairwise (fun l1 l2 => ∀ x ∈ l1, x ∉ l2)) :
    (formPermProd L).cycleType = (L.map List.length : Multiset ℕ) := by
  induction L with
  | nil => simp [formPermProd]
  | cons l ls ih =>
    rw [List.pairwise_cons] at hdisj
    have hl_nd : l.Nodup := hnodup l (by simp)
    have hl_len : 2 ≤ l.length := hlen l (by simp)
    have hdisj_perm : Equiv.Perm.Disjoint l.formPerm (formPermProd ls) := by
      intro x
      by_cases hx : x ∈ l
      · right; by_contra hne
        rcases formPermProd_apply_ne ls x hne with ⟨l', hl', hxl'⟩
        exact hdisj.1 l' hl' x hx hxl'
      · left; exact List.formPerm_apply_of_notMem hx
    have hcyc : l.formPerm.cycleType = {l.length} := by
      have hc := (List.isCycle_formPerm hl_nd hl_len).cycleType
      have hcard : l.formPerm.support.card = l.length := by
        rw [List.support_formPerm_of_nodup l hl_nd
          (by intro x hx; have := congrArg List.length hx; simp at this; omega)]
        exact List.toFinset_card_of_nodup hl_nd
      rw [hc, hcard]
    have hih := ih (fun l' hl' => hnodup l' (List.mem_cons_of_mem _ hl'))
      (fun l' hl' => hlen l' (List.mem_cons_of_mem _ hl')) hdisj.2
    simp only [formPermProd, hdisj_perm.cycleType_mul, hcyc, hih, List.map_cons,
      Multiset.singleton_add]
    rfl

private def applyPath {d : ℕ} (y z : Perm (Fin d)) : List Bool → Perm (Fin d)
  | [] => 1
  | false :: ps => y * applyPath y z ps
  | true :: ps => z * applyPath y z ps

private def evalPath {d : ℕ} (y z : Perm (Fin d)) : List Bool → Fin d → Fin d
  | [], v => v
  | false :: ps, v => y (evalPath y z ps v)
  | true :: ps, v => z (evalPath y z ps v)

private lemma applyPath_eq_evalPath {d : ℕ} (y z : Perm (Fin d)) (ps : List Bool) (v : Fin d) :
    applyPath y z ps v = evalPath y z ps v := by
  induction ps with
  | nil => rfl
  | cons b ps ih => cases b <;> simp [applyPath, evalPath, ih]

private lemma applyPath_mem {d : ℕ} (y z : Perm (Fin d)) (ps : List Bool) :
    applyPath y z ps ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))) := by
  induction ps with
  | nil => exact Subgroup.one_mem _
  | cons b ps ih =>
    cases b
    · exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) ih
    · exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) ih

private def evalPathFun {d : ℕ} (fy fz : Fin d → Fin d) : List Bool → Fin d → Fin d
  | [], v => v
  | false :: ps, v => fy (evalPathFun fy fz ps v)
  | true :: ps, v => fz (evalPathFun fy fz ps v)

private lemma evalPath_eq_evalPathFun {d : ℕ} (y z : Perm (Fin d)) (fy fz : Fin d → Fin d)
    (hy : ∀ v, y v = fy v) (hz : ∀ v, z v = fz v) (ps : List Bool) (v : Fin d) :
    evalPath y z ps v = evalPathFun fy fz ps v := by
  induction ps with
  | nil => rfl
  | cons b ps ih => cases b <;> simp [evalPath, evalPathFun, hy, hz, ih]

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

private lemma ext0_inv {m : ℕ} (p : Perm (Fin m)) : (ext0 p)⁻¹ = ext0 p⁻¹ := rfl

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

private lemma fullCycleType_of_formPermProd {d : ℕ} (p : Perm (Fin d))
    (L : List (List (Fin d))) (hp : p = formPermProd L)
    (hnodup : ∀ l ∈ L, l.Nodup) (hlen : ∀ l ∈ L, 2 ≤ l.length)
    (hdisj : L.Pairwise (fun l1 l2 => ∀ x ∈ l1, x ∉ l2)) :
    fullCycleType p = (L.map List.length : Multiset ℕ) +
      Multiset.replicate (d - (L.map List.length).sum) 1 := by
  subst hp
  simp only [fullCycleType, cycleType_formPermProd L hnodup hlen hdisj, Multiset.sum_coe]

private lemma mkBaseTrans {d : ℕ} (hd : 0 < d) (x y z : Perm (Fin d))
    (fy fz fx : Fin d → Fin d) (paths : Fin d → List Bool)
    (hfy_val : ∀ v : Fin d, y v = fy v)
    (hfz_val : ∀ v : Fin d, z v = fz v)
    (hfx_val : ∀ v : Fin d, x v = fx v)
    (hx_eq : ∀ v : Fin d, fy (fz (fx v)) = v)
    (hpaths : ∀ v : Fin d, evalPathFun fy fz (paths v) ⟨0, hd⟩ = v) :
    x * y * z = 1 ∧ Transitive x y z := by
  have hmul_yzx : (y * z) * x = 1 := Equiv.ext fun v => by
    change y (z (x v)) = v
    rw [hfx_val, hfz_val, hfy_val]; exact hx_eq v
  have hxyz : x * y * z = 1 := by
    have hx_inv : x = (y * z)⁻¹ := eq_inv_of_mul_eq_one_right hmul_yzx; rw [hx_inv, mul_assoc, inv_mul_cancel]
  refine ⟨hxyz, ?_⟩; rw [transitive_iff_yz hxyz]
  let u₀ : Fin d := ⟨0, hd⟩
  intro i j
  have hgi : applyPath y z (paths i) u₀ = i := by
    rw [applyPath_eq_evalPath, evalPath_eq_evalPathFun y z fy fz hfy_val hfz_val]; exact hpaths i
  have hgj : applyPath y z (paths j) u₀ = j := by
    rw [applyPath_eq_evalPath, evalPath_eq_evalPathFun y z fy fz hfy_val hfz_val]; exact hpaths j
  refine ⟨applyPath y z (paths j) * (applyPath y z (paths i))⁻¹,
    Subgroup.mul_mem _ (applyPath_mem y z (paths j))
      (Subgroup.inv_mem _ (applyPath_mem y z (paths i))), ?_⟩
  change applyPath y z (paths j) ((applyPath y z (paths i))⁻¹ i) = j
  have hinv : (applyPath y z (paths i))⁻¹ i = u₀ :=
    ((applyPath y z (paths i)).symm_apply_eq).mpr hgi.symm
  rw [hinv, hgj]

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

/-- Merge two distinct `y`-cycles and two distinct `z`-cycles via a single swap at fixed `d`,
preserving `x`, `x * y * z = 1`, and `Transitive` unconditionally while raising genus by 1. -/
private lemma raise_genus_merge_yz {d : ℕ} {x y z : Perm (Fin d)}
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    {u v : Fin d} (hny : ¬ y.SameCycle u v) (hnz : ¬ z.SameCycle u v) :
    let t := swap u v
    let y' := y * t
    let z' := t * z
    x * y' * z' = 1 ∧ Transitive x y' z' ∧
    fullCycleType y' + {oL y u, oL y v} = fullCycleType y + {oL y u + oL y v} ∧
    fullCycleType z' + {oL z u, oL z v} = fullCycleType z + {oL z u + oL z v} := by
  intro t y' z'
  have hxyz' : x * y' * z' = 1 := by
    calc x * (y * t) * (t * z) = x * y * (t * t) * z := by group
      _ = x * y * z := by simp [t]
      _ = 1 := hxyz
  have htr' : Transitive x y' z' := by
    rw [transitive_iff_yz hxyz']
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G' := Subgroup.closure ({y', z'} : Set (Perm (Fin d)))
    have hy' : y' ∈ G' := Subgroup.subset_closure (by simp)
    have hz' : z' ∈ G' := Subgroup.subset_closure (by simp)
    have hstep_y : ∀ a b : Fin d, y.SameCycle a b → ∃ g ∈ G', g a = b := by
      intro a b hab
      have hsc : y'.SameCycle a b := by
        by_cases ha1 : y.SameCycle u a
        · have hb1 : y.SameCycle u b := ha1.trans hab
          have h1 := (sameCycle_mul_swap y hny a).mpr (Or.inl ha1)
          have h2 := (sameCycle_mul_swap y hny b).mpr (Or.inl hb1)
          exact h1.symm.trans h2
        · by_cases ha2 : y.SameCycle v a
          · have hb2 : y.SameCycle v b := ha2.trans hab
            have h1 := (sameCycle_mul_swap y hny a).mpr (Or.inr ha2)
            have h2 := (sameCycle_mul_swap y hny b).mpr (Or.inr hb2)
            exact h1.symm.trans h2
          · exact (sameCycle_mul_swap_other y ha1 ha2).mpr hab
      rcases hsc with ⟨k, hk⟩
      exact ⟨y' ^ k, Subgroup.zpow_mem G' hy' k, hk⟩
    have hstep_z : ∀ a b : Fin d, z.SameCycle a b → ∃ g ∈ G', g a = b := by
      intro a b hab
      have hsc : z'.SameCycle a b := by
        by_cases ha1 : z.SameCycle u a
        · have hb1 : z.SameCycle u b := ha1.trans hab
          have h1 := (sameCycle_swap_mul z hnz a).mpr (Or.inl ha1)
          have h2 := (sameCycle_swap_mul z hnz b).mpr (Or.inl hb1)
          exact h1.symm.trans h2
        · by_cases ha2 : z.SameCycle v a
          · have hb2 : z.SameCycle v b := ha2.trans hab
            have h1 := (sameCycle_swap_mul z hnz a).mpr (Or.inr ha2)
            have h2 := (sameCycle_swap_mul z hnz b).mpr (Or.inr hb2)
            exact h1.symm.trans h2
          · exact (sameCycle_swap_mul_other z ha1 ha2).mpr hab
      rcases hsc with ⟨k, hk⟩
      exact ⟨z' ^ k, Subgroup.zpow_mem G' hz' k, hk⟩
    intro i j
    rcases htr_yz i j with ⟨g0, hg0, rfl⟩
    induction hg0 using Subgroup.closure_induction generalizing i with
    | mem s hs =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl
      · exact hstep_y i (s i) ⟨1, by simp⟩
      · exact hstep_z i (s i) ⟨1, by simp⟩
    | one => exact ⟨1, G'.one_mem, rfl⟩
    | mul f1 f2 _ _ ih1 ih2 =>
      rcases ih2 i with ⟨g2, hg2, heq2⟩
      rcases ih1 (f2 i) with ⟨g1, hg1, heq1⟩
      exact ⟨g1 * g2, G'.mul_mem hg1 hg2, by rw [Perm.mul_apply, heq2, heq1]; rfl⟩
    | inv f _ ih =>
      rcases ih (f⁻¹ i) with ⟨g, hg, heq⟩
      rw [perm_apply_inv] at heq
      exact ⟨g⁻¹, G'.inv_mem hg, (Perm.inv_eq_iff_eq).mpr heq.symm⟩
  exact ⟨hxyz', htr', fullCycleType_mul_swap y hny, fullCycleType_swap_mul z hnz⟩

/-- A transitive single-non-digon constellation of arbitrary genus (`x` has cycle type `{f, 1^(d-f)}`). -/
private def HasR1 (d f : ℕ) (b c : Multiset ℕ) : Prop :=
  ∃ x y z : Perm (Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = f ::ₘ Multiset.replicate (d - f) 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c

private lemma hasR1_cast {d d' f f' : ℕ} {b c : Multiset ℕ}
    (hd : d = d') (hf : f = f') (hr : HasR1 d f b c) : HasR1 d' f' b c := by
  subst hd; subst hf; exact hr

private lemma hasR1_symm {d f : ℕ} {b c : Multiset ℕ} (hr : HasR1 d f b c) : HasR1 d f c b := by
  rcases hr with ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
  rcases realizable_swap_bc ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩ with
    ⟨x', y', z', hfx', hfy', hfz', hxyz', htr'⟩
  exact ⟨x', y', z', hxyz', htr', hfx', hfy', hfz'⟩

private lemma hasR1_of_multiTree {d : ℕ} {b c : Multiset ℕ}
    (ht : HasMultiTree d b c) : HasR1 d (b.card + c.card - 1) b c := by
  rcases ht with ⟨x, y, z, _, hxyz, htr, _, hfx, hfy, hfz, _, _⟩
  exact ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩

/-- In a single-non-digon permutation `fullCycleType x = f ::ₘ replicate (d - f) 1` (`2 ≤ f`),
every element outside the unique `f`-cycle is a fixed point of `x`. -/
private lemma x_fix_of_not_sameCycle_r1 {d f : ℕ} {x : Perm (Fin d)} {g : Fin d}
    (hf2 : 2 ≤ f)
    (hfx : fullCycleType x = f ::ₘ Multiset.replicate (d - f) 1)
    (hg : oL x g = f) (w : Fin d) (hn : ¬ x.SameCycle g w) : x w = w := by
  have hct_eq : x.cycleType = {f} := by
    have h1 := congrArg (Multiset.filter (2 ≤ ·)) hfx
    have hlhs : (fullCycleType x).filter (2 ≤ ·) = x.cycleType := by
      simp only [fullCycleType, Multiset.filter_add]
      have hf1 : x.cycleType.filter (2 ≤ ·) = x.cycleType :=
        Multiset.filter_eq_self.mpr (fun m hm => two_le_of_mem_cycleType hm)
      have hf2' : (Multiset.replicate (d - x.cycleType.sum) 1).filter (2 ≤ ·) = 0 := by
        ext m; simp only [Multiset.count_filter, Multiset.count_replicate, Multiset.count_zero]
        split_ifs <;> omega
      rw [hf1, hf2', add_zero]
    have hrhs : (f ::ₘ Multiset.replicate (d - f) 1).filter (2 ≤ ·) = {f} := by
      rw [Multiset.filter_cons_of_pos _ hf2]
      have hf2' : (Multiset.replicate (d - f) 1).filter (2 ≤ ·) = 0 := by
        ext m; simp only [Multiset.count_filter, Multiset.count_replicate, Multiset.count_zero]
        split_ifs <;> omega
      rw [hf2']; rfl
    rw [hlhs, hrhs] at h1
    exact h1
  have hsupp_card : x.support.card = f := by
    rw [← Perm.sum_cycleType, hct_eq]; simp
  have hsub : orbSet x g ⊆ x.support := by
    intro v hv
    rw [Perm.mem_support]
    intro hvfix
    have hsc : x.SameCycle g v := mem_orbSet.mp hv
    have hov : oL x v = 1 := (oL_eq_one_iff x v).mpr hvfix
    have := oL_of_sameCycle hsc
    omega
  have horb_eq : orbSet x g = x.support :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hsupp_card]; exact le_of_eq hg.symm)
  by_contra hne
  have hw_supp : w ∈ x.support := Perm.mem_support.mpr hne
  rw [← horb_eq, mem_orbSet] at hw_supp
  exact hn hw_supp

private lemma fullCycleType_sum_eq {d : ℕ} (p : Perm (Fin d)) : (fullCycleType p).sum = d := by
  have hle := cycleType_sum_le p
  simp only [fullCycleType, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
  omega

private lemma fullCycleType_pos {d : ℕ} (p : Perm (Fin d)) : ∀ m ∈ fullCycleType p, 0 < m := by
  intro m hm
  simp only [fullCycleType, Multiset.mem_add, Multiset.mem_replicate] at hm
  rcases hm with h | ⟨_, rfl⟩
  · have := two_le_of_mem_cycleType h; omega
  · omega

/-- If `x` has a single non-digon cycle `f >= 2` and `|fullCycleType y| >= 2`, then every
`y`-cycle touches the unique `f`-cycle of `x`. -/
private lemma exists_face_dart_y {d f : ℕ} {x y z : Perm (Fin d)} {g : Fin d}
    (hxyz : x * y * z = 1) (htr : Transitive x y z) (hf2 : 2 ≤ f)
    (hfx : fullCycleType x = f ::ₘ Multiset.replicate (d - f) 1)
    (hg : oL x g = f) (hy2 : 2 ≤ (fullCycleType y).card) (u : Fin d) :
    ∃ e : Fin d, y.SameCycle u e ∧ x.SameCycle g (y e) := by
  by_contra hnone
  push Not at hnone
  have hzinv : z⁻¹ = x * y := by
    calc z⁻¹ = (x * y * z) * z⁻¹ := by rw [hxyz, one_mul]
      _ = x * y := by group
  have hzy : ∀ e : Fin d, y.SameCycle u e → z⁻¹ e = y e := by
    intro e he
    have hfix : x (y e) = y e := x_fix_of_not_sameCycle_r1 hf2 hfx hg (y e) (hnone e he)
    rw [hzinv, Perm.mul_apply, hfix]
  have hy_inv : ∀ a : Fin d, a ∈ orbSet y u ↔ y a ∈ orbSet y u := by
    intro a
    simp only [mem_orbSet]
    exact ⟨fun h => h.trans ⟨1, rfl⟩, fun h => h.trans ⟨-1, by simp⟩⟩
  have hzin_sub : (orbSet y u).image (⇑z⁻¹) ⊆ orbSet y u := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
    rw [hzy a (mem_orbSet.mp ha)]
    exact (hy_inv a).mp ha
  have hzin_eq : (orbSet y u).image (⇑z⁻¹) = orbSet y u :=
    Finset.eq_of_subset_of_card_le hzin_sub (by rw [Finset.card_image_of_injective _ z⁻¹.injective])
  have hz_inv : ∀ a : Fin d, a ∈ orbSet y u ↔ z a ∈ orbSet y u := by
    intro a
    constructor
    · intro ha
      have ha' : a ∈ (orbSet y u).image (⇑z⁻¹) := hzin_eq.symm ▸ ha
      rcases Finset.mem_image.mp ha' with ⟨b, hb, hba⟩
      have hzb : z a = b := by rw [← hba, perm_apply_inv z]
      rw [hzb]; exact hb
    · intro hza
      have h1 : z⁻¹ (z a) ∈ (orbSet y u).image (⇑z⁻¹) := Finset.mem_image_of_mem (⇑z⁻¹) hza
      rw [perm_inv_apply z, hzin_eq] at h1
      exact h1
  have hall : ∀ v : Fin d, v ∈ orbSet y u := by
    intro v
    rcases (transitive_iff_yz hxyz).mp htr u v with ⟨p, hp, rfl⟩
    have hpres : ∀ a : Fin d, a ∈ orbSet y u → p a ∈ orbSet y u := by
      induction hp using Subgroup.closure_induction with
      | mem s hs =>
        intro a ha
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
        rcases hs with rfl | rfl
        · exact (hy_inv a).mp ha
        · exact (hz_inv a).mp ha
      | one => intro a ha; exact ha
      | mul f1 f2 _ _ ih1 ih2 =>
        intro a ha
        rw [Perm.mul_apply]
        exact ih1 (f2 a) (ih2 a ha)
      | inv f _ ih =>
        intro a ha
        have himg : (orbSet y u).image (⇑f) = orbSet y u :=
          Finset.eq_of_subset_of_card_le
            (fun b hb => by rcases Finset.mem_image.mp hb with ⟨c, hc, rfl⟩; exact ih c hc)
            (by rw [Finset.card_image_of_injective _ f.injective])
        have ha' : a ∈ (orbSet y u).image (⇑f) := himg.symm ▸ ha
        rcases Finset.mem_image.mp ha' with ⟨c, hc, hca⟩
        have hfc : f⁻¹ a = c := by rw [← hca, perm_inv_apply f]
        rw [hfc]; exact hc
    exact hpres u (self_mem_orbSet y u)
  have hoL_d : oL y u = d := by
    have huniv : orbSet y u = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    simp [oL, huniv]
  have hd_mem : d ∈ fullCycleType y := by
    have hmem := oL_mem_fullCycleType y u
    rw [hoL_d] at hmem
    exact hmem
  obtain ⟨rest, hrest⟩ := Multiset.exists_cons_of_mem hd_mem
  have hsum : (d ::ₘ rest).sum = d := hrest ▸ fullCycleType_sum_eq y
  rw [Multiset.sum_cons] at hsum
  have hrest0 : rest = 0 := by
    by_contra hne
    rcases Multiset.exists_mem_of_ne_zero hne with ⟨m, hm⟩
    have hm_pos : 0 < m := fullCycleType_pos y m (by rw [hrest]; exact Multiset.mem_cons_of_mem hm)
    have hm_le : m ≤ rest.sum := Multiset.le_sum_of_mem hm
    omega
  have hcard1 : (fullCycleType y).card = 1 := by rw [hrest, hrest0]; simp
  omega

private lemma transitive_of_single_cycle_pow {d : ℕ} [NeZero d] {x y z : Perm (Fin d)}
    (hpow : ∀ k : Fin d, (x ^ k.val) 0 = k) : Transitive x y z := by
  let G := Subgroup.closure ({x, y, z} : Set (Perm (Fin d)))
  have hx : x ∈ G := Subgroup.subset_closure (by simp)
  intro i j
  refine ⟨x ^ j.val * (x ^ i.val)⁻¹, G.mul_mem (G.pow_mem hx j.val) (G.inv_mem (G.pow_mem hx i.val)), ?_⟩
  rw [Perm.mul_apply]
  have hinv : (x ^ i.val)⁻¹ i = 0 := by
    calc (x ^ i.val)⁻¹ i = (x ^ i.val)⁻¹ ((x ^ i.val) 0) := by rw [hpow i]
      _ = 0 := perm_inv_apply (x ^ i.val) 0
  rw [hinv, hpow j]

private lemma oL_eq_two_of_involution {d : ℕ} {p : Perm (Fin d)} {u : Fin d}
    (hne : p u ≠ u) (h2 : p (p u) = u) : oL p u = 2 := by
  have horb : orbSet p u = {u, p u} := by
    ext v
    simp only [mem_orbSet, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨k, rfl⟩
      have haux : ∀ m : ℤ, (p ^ m) u = u ∨ (p ^ m) u = p u := by
        intro m
        have hpi : p⁻¹ u = p u := (Perm.inv_eq_iff_eq).mpr h2.symm
        induction m using Int.induction_on with
        | zero => exact Or.inl rfl
        | succ n ih =>
          rw [add_comm, zpow_add, zpow_one, Perm.mul_apply]
          rcases ih with h | h <;> rw [h]
          · exact Or.inr rfl
          · exact Or.inl h2
        | pred n ih =>
          rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Perm.mul_apply]
          rcases ih with h | h <;> rw [h]
          · exact Or.inr hpi
          · exact Or.inl (perm_inv_apply p u)
      exact haux k
    · rintro (hv | hv)
      · rw [hv]
      · rw [hv]; exact ⟨1, by simp⟩
  simp only [oL, horb, Finset.card_pair hne.symm]

/-- A transitive single-non-digon constellation of arbitrary genus possessing a marked dart
    incident to a white `w`-cycle and a black `v`-cycle. -/
private def HasR1Edge (d f : ℕ) (b c : Multiset ℕ) (w v : ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (u : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = f ::ₘ Multiset.replicate (d - f) 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    oL y u = w ∧ oL z u = v

private lemma hasR1Edge_cast {d d' f f' : ℕ} {b c : Multiset ℕ} {w v : ℕ}
    (hd : d = d') (hf : f = f') (hr : HasR1Edge d f b c w v) : HasR1Edge d' f' b c w v := by
  subst hd; subst hf; exact hr

private lemma hasR1Edge_symm {d f : ℕ} {b c : Multiset ℕ} {w v : ℕ}
    (hr : HasR1Edge d f b c w v) : HasR1Edge d f c b v w := by
  rcases hr with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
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
      rcases hs with rfl | rfl | rfl
      · exact inv_inv s ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · exact inv_inv s ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · exact inv_inv s ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
    intro i j
    rcases htr i j with ⟨p, hp, hij⟩
    exact ⟨p, hsub hp, hij⟩
  exact ⟨x⁻¹, z⁻¹, y⁻¹, u, hxyz', htr', by rw [fullCycleType_inv, hfx],
    by rw [fullCycleType_inv, hfz], by rw [fullCycleType_inv, hfy],
    by rw [oL_inv, hzu], by rw [oL_inv, hyu]⟩

private lemma hasR1Edge_of_multiTreeEdgeAt {d : ℕ} {b c : Multiset ℕ} {w v : ℕ}
    (ht : HasMultiTreeEdgeAt d b c w v) : HasR1Edge d (b.card + c.card - 1) b c w v := by
  rcases ht with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
  exact ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩

private lemma hasR1Edge_of_star_left {d f v : ℕ} {cr : Multiset ℕ}
    (hr : HasR1 d f {d} (v ::ₘ cr)) : HasR1Edge d f {d} (v ::ₘ cr) d v := by
  rcases hr with ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfz ▸ Multiset.mem_cons_self v cr) with ⟨u, hu⟩
  exact ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, oL_eq_of_fullCycleType_singleton hfy u, hu⟩

/-- Generalized face-dart existence for `y`, allowing `f = 1` or `|y| = 1`. -/
private lemma exists_face_dart_y_gen {d f : ℕ} {x y z : Perm (Fin d)} {g : Fin d}
    (hxyz : x * y * z = 1) (htr : Transitive x y z) (hf1 : 1 ≤ f)
    (hfx : fullCycleType x = f ::ₘ Multiset.replicate (d - f) 1)
    (hg : oL x g = f) (u : Fin d) :
    ∃ e : Fin d, y.SameCycle u e ∧ x.SameCycle g (y e) := by
  by_cases hy2 : 2 ≤ (fullCycleType y).card
  · have hf2 : 2 ≤ f := by
      by_contra hlt
      have hf_eq1 : f = 1 := by omega
      have hx1 : x = 1 := Equiv.ext fun v => by
        have hv_mem := oL_mem_fullCycleType x v
        rw [hfx, hf_eq1] at hv_mem
        have hv1 : oL x v = 1 := by
          rcases Multiset.mem_cons.mp hv_mem with h | h
          · exact h
          · exact (Multiset.mem_replicate.mp h).2
        exact (oL_eq_one_iff x v).mp hv1
      have hzy : z = y⁻¹ := by
        rw [hx1, one_mul] at hxyz
        exact eq_inv_of_mul_eq_one_right hxyz
      have htr_y : ∀ a b : Fin d, y.SameCycle a b := by
        intro a b
        rcases (transitive_iff_yz hxyz).mp htr a b with ⟨p, hp, rfl⟩
        induction hp using Subgroup.closure_induction generalizing a with
        | mem s hs =>
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
          rcases hs with rfl | rfl
          · exact ⟨1, by simp⟩
          · rw [hzy]; exact ⟨-1, by simp⟩
        | one => exact SameCycle.refl _ _
        | mul f1 f2 _ _ ih1 ih2 => exact (ih2 a).trans (ih1 (f2 a))
        | inv f _ ih =>
          have h := (ih (f⁻¹ a)).symm
          rw [perm_apply_inv] at h
          exact h
      have hoLd : oL y u = d := by
        have hu : orbSet y u = Finset.univ := Finset.eq_univ_iff_forall.mpr (fun v => mem_orbSet.mpr (htr_y u v))
        simp [oL, hu]
      have hd_mem : d ∈ fullCycleType y := by
        have h := oL_mem_fullCycleType y u
        rw [hoLd] at h
        exact h
      obtain ⟨rest, hrest⟩ := Multiset.exists_cons_of_mem hd_mem
      have hsum : (d ::ₘ rest).sum = d := hrest ▸ fullCycleType_sum_eq y
      rw [Multiset.sum_cons] at hsum
      have hrest0 : rest = 0 := by
        by_contra hne
        rcases Multiset.exists_mem_of_ne_zero hne with ⟨m, hm⟩
        have hm_pos := fullCycleType_pos y m (hrest ▸ Multiset.mem_cons_of_mem hm)
        have hm_le := Multiset.le_sum_of_mem hm
        omega
      have hcard1 : (fullCycleType y).card = 1 := by rw [hrest, hrest0]; simp
      omega
    exact exists_face_dart_y hxyz htr hf2 hfx hg hy2 u
  · have hy_pos : 1 ≤ (fullCycleType y).card :=
      Multiset.card_pos.mpr (multiset_ne_zero_of_mem (oL_mem_fullCycleType y u))
    have hy1 : (fullCycleType y).card = 1 := by omega
    rcases Multiset.card_eq_one.mp hy1 with ⟨m, hm⟩
    have hsum : m = d := by
      have := fullCycleType_sum_eq y; rw [hm, Multiset.sum_singleton] at this; exact this
    have hoLd : oL y u = d := by
      rw [hsum] at hm
      exact oL_eq_of_fullCycleType_singleton hm u
    have horb_univ : orbSet y u = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hoLd)
    refine ⟨y⁻¹ g, mem_orbSet.mp (horb_univ ▸ Finset.mem_univ _), ?_⟩
    rw [perm_apply_inv]

/-- Symmetric `z`-cycle version of `exists_face_dart_y_gen`. -/
private lemma exists_face_dart_z_gen {d f : ℕ} {x y z : Perm (Fin d)} {g : Fin d}
    (hxyz : x * y * z = 1) (htr : Transitive x y z) (hf1 : 1 ≤ f)
    (hfx : fullCycleType x = f ::ₘ Multiset.replicate (d - f) 1)
    (hg : oL x g = f) (u : Fin d) :
    ∃ e : Fin d, z.SameCycle u e ∧ x.SameCycle g (y e) := by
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
      rcases hs with rfl | rfl | rfl
      · exact inv_inv s ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · exact inv_inv s ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · exact inv_inv s ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
    intro i j
    rcases htr i j with ⟨p, hp, hij⟩
    exact ⟨p, hsub hp, hij⟩
  have hfx' : fullCycleType x⁻¹ = f ::ₘ Multiset.replicate (d - f) 1 := by
    rw [fullCycleType_inv]; exact hfx
  rcases exists_face_dart_y_gen hxyz' htr' hf1 hfx' (by rw [oL_inv]; exact hg) u with ⟨e, hez, hex⟩
  have hzi : z⁻¹ = x * y := by
    calc z⁻¹ = (x * y * z) * z⁻¹ := by rw [hxyz, one_mul]
      _ = x * y := by group
  have hex' : x.SameCycle g (y e) := by
    rw [sameCycle_inv_iff, hzi, Perm.mul_apply] at hex
    exact hex.trans ⟨-1, by simp⟩
  exact ⟨e, (sameCycle_inv_iff z u e).mp hez, hex'⟩

/-- Subdivision of a `2`-cycle `(a, b)` of `z`: adds a `2`-cycle to `y` and a `2`-cycle to `z`,
    creates a marked `(2, 2)` edge at `0`, preserves all other cycles of `y` and `z`, and
    extends `x` by `+2` on `a`'s cycle (if `x.SameCycle a b`) or `(+1, +1)` on `a`'s and `b`'s cycles. -/
private lemma subdiv_z2_add_y2 {d : ℕ} {x y z : Perm (Fin d)}
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    {a b : Fin d} (hab : a ≠ b) (hza : z a = b) (hzb : z b = a) :
    let p0 : Fin (d + 2) := 0
    let p1 : Fin (d + 2) := (0 : Fin (d + 1)).succ
    let a' : Fin (d + 2) := a.succ.succ
    let b' : Fin (d + 2) := b.succ.succ
    let x0 := ext0 (ext0 x)
    let y0 := ext0 (ext0 y)
    let z0 := ext0 (ext0 z)
    let x' := swap b' p0 * swap a' p1 * x0
    let y' := y0 * swap p0 p1
    let z' := (swap b' p0 * z0 * swap b' p0) * swap b' p1
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType y' = 2 ::ₘ fullCycleType y ∧
    fullCycleType z' = 2 ::ₘ fullCycleType z ∧
    oL y' p0 = 2 ∧ oL z' p0 = 2 ∧
    (∀ u : Fin d, oL y' u.succ.succ = oL y u) ∧
    (∀ u : Fin d, u ≠ a → u ≠ b → oL z' u.succ.succ = oL z u) ∧
    (x.SameCycle a b → fullCycleType x' + {oL x a} = fullCycleType x + {oL x a + 2}) ∧
    (¬ x.SameCycle a b →
      fullCycleType x' + {oL x a, oL x b} = fullCycleType x + {oL x a + 1, oL x b + 1}) := by
  intro p0 p1 a' b' x0 y0 z0 x' y' z'
  have hp01 : p0 ≠ p1 := (Fin.succ_ne_zero _).symm
  have ha'0 : a' ≠ p0 := Fin.succ_ne_zero _
  have hb'0 : b' ≠ p0 := Fin.succ_ne_zero _
  have ha'1 : a' ≠ p1 := fun h => Fin.succ_ne_zero a (Fin.succ_injective _ h)
  have hb'1 : b' ≠ p1 := fun h => Fin.succ_ne_zero b (Fin.succ_injective _ h)
  have ha'b' : a' ≠ b' := fun h => hab (Fin.succ_injective _ (Fin.succ_injective _ h))
  have hxinv : x⁻¹ = y * z := by
    calc x⁻¹ = x⁻¹ * (x * y * z) := by rw [hxyz, mul_one]
      _ = y * z := by group
  have hyz_eq : y' * z' = x0⁻¹ * swap a' p1 * swap b' p0 := by
    apply Equiv.ext; intro v
    have h0 : x0⁻¹ = y0 * z0 := by
      simp only [x0, y0, z0, ext0_inv, ← ext0_mul, hxinv]
    refine Fin.cases ?_ (fun v1 => Fin.cases ?_ (fun u => ?_) v1) v
    · show (y' * z') p0 = (x0⁻¹ * swap a' p1 * swap b' p0) p0
      simp only [Perm.mul_apply, y', z', h0,
        swap_apply_of_ne_of_ne hb'0.symm hp01, swap_apply_right,
        swap_apply_of_ne_of_ne ha'b'.symm hb'1]
      have hz0b : z0 b' = a' := by simp only [z0, b', a', ext0_succ, hzb]
      rw [hz0b, swap_apply_of_ne_of_ne ha'b' ha'0, swap_apply_of_ne_of_ne ha'0 ha'1]
    · show (y' * z') p1 = (x0⁻¹ * swap a' p1 * swap b' p0) p1
      simp only [Perm.mul_apply, y', z', h0,
        swap_apply_right, swap_apply_left, swap_apply_of_ne_of_ne hb'1.symm hp01.symm]
      have hz0p0 : z0 p0 = p0 := ext0_zero _
      have hz0a : z0 a' = b' := by simp only [z0, a', b', ext0_succ, hza]
      rw [hz0p0, swap_apply_right, swap_apply_of_ne_of_ne hb'0 hb'1, hz0a]
    · by_cases hua : u = a
      · subst hua
        show (y' * z') a' = (x0⁻¹ * swap a' p1 * swap b' p0) a'
        simp only [Perm.mul_apply, y', z', h0,
          swap_apply_of_ne_of_ne ha'b' ha'1, swap_apply_of_ne_of_ne ha'b' ha'0, swap_apply_left]
        have hz0a : z0 a' = b' := by simp only [z0, a', b', ext0_succ, hza]
        have hz0p1 : z0 p1 = p1 := by simp only [z0, p1, ext0_succ, ext0_zero]
        rw [hz0a, swap_apply_left, swap_apply_left, hz0p1]
      · by_cases hub : u = b
        · subst hub
          show (y' * z') b' = (x0⁻¹ * swap a' p1 * swap b' p0) b'
          simp only [Perm.mul_apply, y', z', h0,
            swap_apply_left, swap_apply_of_ne_of_ne hb'1.symm hp01.symm,
            swap_apply_of_ne_of_ne ha'0.symm hp01]
          have hz0p1 : z0 p1 = p1 := by simp only [z0, p1, ext0_succ, ext0_zero]
          have hz0p0 : z0 p0 = p0 := ext0_zero _
          rw [hz0p1, swap_apply_of_ne_of_ne hb'1.symm hp01.symm, swap_apply_right, hz0p0]
        · have hu'a : u.succ.succ ≠ a' := fun h => hua (Fin.succ_injective _ (Fin.succ_injective _ h))
          have hu'b : u.succ.succ ≠ b' := fun h => hub (Fin.succ_injective _ (Fin.succ_injective _ h))
          have hu'0 : u.succ.succ ≠ p0 := Fin.succ_ne_zero _
          have hu'1 : u.succ.succ ≠ p1 := fun h => Fin.succ_ne_zero u (Fin.succ_injective _ h)
          have hzub : (z u).succ.succ ≠ b' := fun h => by
            have := Fin.succ_injective _ (Fin.succ_injective _ h)
            exact hua (z.injective (this.trans hza.symm))
          have hzu0 : (z u).succ.succ ≠ p0 := Fin.succ_ne_zero _
          have hzu1 : (z u).succ.succ ≠ p1 := fun h => Fin.succ_ne_zero (z u) (Fin.succ_injective _ h)
          simp only [Perm.mul_apply, z0, y', z', h0,
            swap_apply_of_ne_of_ne hu'b hu'1, swap_apply_of_ne_of_ne hu'b hu'0,
            swap_apply_of_ne_of_ne hu'a hu'1, swap_apply_of_ne_of_ne hzub hzu0,
            swap_apply_of_ne_of_ne hzu0 hzu1, ext0_succ]
  have hxyz' : x' * y' * z' = 1 := by
    rw [mul_assoc, hyz_eq]
    calc (swap b' p0 * swap a' p1 * x0) * (x0⁻¹ * swap a' p1 * swap b' p0)
        = swap b' p0 * swap a' p1 * (x0 * x0⁻¹) * swap a' p1 * swap b' p0 := by group
      _ = swap b' p0 * (swap a' p1 * swap a' p1) * swap b' p0 := by simp [mul_assoc]
      _ = 1 := by simp
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hxyz']
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (d + 2))))
    have hy' : y' ∈ G := Subgroup.subset_closure (by simp)
    have hz' : z' ∈ G := Subgroup.subset_closure (by simp)
    have hz'p0 : z' p0 = a' := by
      simp only [z', z0, p0, p1, a', b', Perm.mul_apply,
        swap_apply_of_ne_of_ne hb'0.symm hp01, swap_apply_right, ext0_succ, hzb, swap_apply_of_ne_of_ne ha'b' ha'0]
    have hy'p0 : y' p0 = p1 := by
      simp only [y', y0, Perm.mul_apply, swap_apply_left, p1, ext0_succ, ext0_zero]
    have hz'p1 : z' p1 = b' := by
      simp only [z', z0, p0, p1, b', Perm.mul_apply, swap_apply_right, swap_apply_left, ext0_zero]
    have hz'a' : z' a' = p0 := by
      simp only [z', z0, p0, p1, a', b', Perm.mul_apply,
        swap_apply_of_ne_of_ne ha'b' ha'1, swap_apply_of_ne_of_ne ha'b' ha'0,
        ext0_succ, hza, swap_apply_left]
    have hz'b' : z' b' = p1 := by
      simp only [z', z0, p0, p1, b', Perm.mul_apply, swap_apply_left,
        swap_apply_of_ne_of_ne hb'1.symm hp01.symm, ext0_zero, ext0_succ]
    have hstep : ∀ u : Fin d,
        (∃ g ∈ G, g u.succ.succ = (y u).succ.succ) ∧
        (∃ g ∈ G, g u.succ.succ = (z u).succ.succ) := by
      intro u
      have hu0 : u.succ.succ ≠ p0 := Fin.succ_ne_zero _
      have hu1 : u.succ.succ ≠ p1 := fun h => Fin.succ_ne_zero u (Fin.succ_injective _ h)
      refine ⟨⟨y', hy', by simp only [y', y0, Perm.mul_apply, swap_apply_of_ne_of_ne hu0 hu1, ext0_succ]⟩, ?_⟩
      by_cases hua : u = a
      · subst hua
        refine ⟨z' * y' * z', G.mul_mem (G.mul_mem hz' hy') hz', ?_⟩
        simp only [Perm.mul_apply, hza]
        change z' (y' (z' a')) = b'
        rw [hz'a', hy'p0, hz'p1]
      · by_cases hub : u = b
        · subst hub
          have hy'p1 : y' p1 = p0 := by
            simp only [y', y0, Perm.mul_apply, swap_apply_right, p0, ext0_zero]
          refine ⟨z' * y' * z', G.mul_mem (G.mul_mem hz' hy') hz', ?_⟩
          simp only [Perm.mul_apply, hzb]
          change z' (y' (z' b')) = a'
          rw [hz'b', hy'p1, hz'p0]
        · have hu'b : u.succ.succ ≠ b' := fun h => hub (Fin.succ_injective _ (Fin.succ_injective _ h))
          have hzub : (z u).succ.succ ≠ b' := fun h =>
            hua (z.injective ((Fin.succ_injective _ (Fin.succ_injective _ h)).trans hza.symm))
          have hzu0 : (z u).succ.succ ≠ p0 := Fin.succ_ne_zero _
          refine ⟨z', hz', ?_⟩
          simp only [z', z0, p0, p1, b', Perm.mul_apply, swap_apply_of_ne_of_ne hu'b hu1,
            swap_apply_of_ne_of_ne hu'b hu0, ext0_succ, swap_apply_of_ne_of_ne hzub hzu0]
    have hlift : ∀ g0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))),
        ∀ u : Fin d, ∃ g ∈ G, g u.succ.succ = (g0 u).succ.succ := by
      intro g0 hg0
      induction hg0 using Subgroup.closure_induction with
      | mem s hs =>
        intro u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
        rcases hs with rfl | rfl
        · exact (hstep u).1
        · exact (hstep u).2
      | one => intro u; exact ⟨1, G.one_mem, rfl⟩
      | mul f1 f2 _ _ ih1 ih2 =>
        intro u
        rcases ih2 u with ⟨g2, hg2, h2⟩
        rcases ih1 (f2 u) with ⟨g1, hg1, h1⟩
        exact ⟨g1 * g2, G.mul_mem hg1 hg2, by rw [Perm.mul_apply, h2, h1, Perm.mul_apply]⟩
      | inv f _ ih =>
        intro u
        rcases ih (f⁻¹ u) with ⟨g, hg, h⟩
        refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
        rw [perm_apply_inv] at h
        exact (Perm.inv_eq_iff_eq).mpr h.symm
    have hreach0 : ∀ v : Fin (d + 2), ∃ g ∈ G, g p0 = v := by
      intro v
      refine Fin.cases ⟨1, G.one_mem, rfl⟩ (fun v1 => Fin.cases ⟨y', hy', hy'p0⟩ (fun u => ?_) v1) v
      rcases htr_yz a u with ⟨g0, hg0, hga⟩
      rcases hlift g0 hg0 a with ⟨g, hg, hgg⟩
      exact ⟨g * z', G.mul_mem hg hz', by rw [Perm.mul_apply, hz'p0, hgg, hga]⟩
    intro i j
    rcases hreach0 i with ⟨gi, hgi, hi⟩
    rcases hreach0 j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by rw [Perm.mul_apply, ← hi, perm_inv_apply, hj]⟩
  -- fullCycleType y'
  have hny0 : ¬ y0.SameCycle p0 p1 := fun h => ext0_not_sameCycle_zero (ext0 y) 0 h.symm
  have hoy0 : oL y0 p0 = 1 := ext0_oL_zero (ext0 y)
  have hoy1 : oL y0 p1 = 1 := by rw [show oL y0 p1 = oL (ext0 y) 0 from ext0_oL_succ (ext0 y) 0, ext0_oL_zero]
  have hfy' : fullCycleType y' = 2 ::ₘ fullCycleType y := by
    have h := fullCycleType_mul_swap y0 hny0
    rw [hoy0, hoy1, ext0_fullCycleType, ext0_fullCycleType] at h
    have hpair : ({1, 1} : Multiset ℕ) = {1} + {1} := rfl
    rw [hpair] at h
    have h1 : fullCycleType y' + ({1} + {1}) = (2 ::ₘ fullCycleType y) + ({1} + {1}) := by
      rw [h]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h1
  have hoLy'0 : oL y' p0 = 2 := by rw [oL_mul_swap_left y0 hny0, hoy0, hoy1]
  have hoLy'_succ : ∀ u : Fin d, oL y' u.succ.succ = oL y u := by
    intro u
    have h1 : ¬ y0.SameCycle p0 u.succ.succ := fun h => ext0_not_sameCycle_zero (ext0 y) u.succ h.symm
    have h2 : ¬ y0.SameCycle p1 u.succ.succ := fun h =>
      ext0_not_sameCycle_zero y u ((ext0_sameCycle_succ (ext0 y) 0 u.succ).mp h).symm
    rw [oL_mul_swap_other y0 h1 h2, ext0_oL_succ, ext0_oL_succ]
  -- fullCycleType z'
  set z1 := swap b' p0 * z0 * swap b' p0
  have hz1_b' : z1 b' = b' := by simp [z1, z0, p0, b', ext0_zero]
  have hz1_p1 : z1 p1 = p1 := by
    simp only [z1, z0, Perm.mul_apply, swap_apply_of_ne_of_ne hb'1.symm hp01.symm]
    have hz0p1 : ext0 (ext0 z) p1 = p1 := by simp only [p1, ext0_succ, ext0_zero]
    rw [hz0p1, swap_apply_of_ne_of_ne hb'1.symm hp01.symm]
  have hnz1 : ¬ z1.SameCycle b' p1 := by
    intro hsc
    have := orbSet_eq_singleton hz1_b'
    have hmem : p1 ∈ orbSet z1 b' := mem_orbSet.mpr hsc
    rw [this, Finset.mem_singleton] at hmem
    exact hb'1 hmem.symm
  have hoz1_b' : oL z1 b' = 1 := (oL_eq_one_iff z1 b').mpr hz1_b'
  have hoz1_p1 : oL z1 p1 = 1 := (oL_eq_one_iff z1 p1).mpr hz1_p1
  have hfz1 : fullCycleType z1 = fullCycleType z + {1} + {1} := by
    have hinv : swap b' p0 = (swap b' p0)⁻¹ := by simp
    rw [show z1 = swap b' p0 * z0 * (swap b' p0)⁻¹ by rw [← hinv], fullCycleType_conj,
      ext0_fullCycleType, ext0_fullCycleType]
  have hfz' : fullCycleType z' = 2 ::ₘ fullCycleType z := by
    have h := fullCycleType_mul_swap z1 hnz1
    rw [hoz1_b', hoz1_p1, hfz1] at h
    have hpair : ({1, 1} : Multiset ℕ) = {1} + {1} := rfl
    rw [hpair] at h
    have h1 : fullCycleType z' + ({1} + {1}) = (2 ::ₘ fullCycleType z) + ({1} + {1}) := by
      rw [h]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h1
  have hz'p0 : z' p0 = a' := by
    simp only [z', z0, p0, p1, a', b', Perm.mul_apply,
      swap_apply_of_ne_of_ne hb'0.symm hp01, swap_apply_right, ext0_succ, hzb, swap_apply_of_ne_of_ne ha'b' ha'0]
  have hz'a' : z' a' = p0 := by
    simp only [z', z0, p0, p1, a', b', Perm.mul_apply,
      swap_apply_of_ne_of_ne ha'b' ha'1, swap_apply_of_ne_of_ne ha'b' ha'0,
      ext0_succ, hza, swap_apply_left]
  have hoLz'0 : oL z' p0 = 2 := oL_eq_two_of_involution (by rw [hz'p0]; exact ha'0) (by rw [hz'p0, hz'a'])
  have hoLz'_succ : ∀ u : Fin d, u ≠ a → u ≠ b → oL z' u.succ.succ = oL z u := by
    intro u hua hub
    have hu'b : u.succ.succ ≠ b' := fun h => hub (Fin.succ_injective _ (Fin.succ_injective _ h))
    have hu'1 : u.succ.succ ≠ p1 := fun h => Fin.succ_ne_zero u (Fin.succ_injective _ h)
    have h1 : ¬ z1.SameCycle b' u.succ.succ := by
      intro hsc; have hmem : u.succ.succ ∈ orbSet z1 b' := mem_orbSet.mpr hsc
      rw [orbSet_eq_singleton hz1_b', Finset.mem_singleton] at hmem; exact hu'b hmem
    have h2 : ¬ z1.SameCycle p1 u.succ.succ := by
      intro hsc; have hmem : u.succ.succ ∈ orbSet z1 p1 := mem_orbSet.mpr hsc
      rw [orbSet_eq_singleton hz1_p1, Finset.mem_singleton] at hmem; exact hu'1 hmem
    rw [oL_mul_swap_other z1 h1 h2]
    have hu'0 : u.succ.succ ≠ p0 := Fin.succ_ne_zero _
    have hfix : swap b' p0 u.succ.succ = u.succ.succ := swap_apply_of_ne_of_ne hu'b hu'0
    have hinv : swap b' p0 = (swap b' p0)⁻¹ := by simp
    have hcard : (orbSet z1 u.succ.succ).card = (orbSet z0 u.succ.succ).card := by
      refine Finset.card_bij (fun w _ => swap b' p0 w) ?_ (fun _ _ _ _ h => (swap b' p0).injective h) ?_
      · intro w hw
        rcases mem_orbSet.mp hw with ⟨k, hk⟩
        rw [mem_orbSet]; refine ⟨k, ?_⟩
        rw [show z1 = swap b' p0 * z0 * (swap b' p0)⁻¹ by rw [← hinv], conj_zpow,
          Perm.mul_apply, Perm.mul_apply, ← hinv, hfix] at hk
        have := congrArg (swap b' p0) hk
        simpa using this
      · intro w hw
        rcases mem_orbSet.mp hw with ⟨k, hk⟩
        refine ⟨swap b' p0 w, mem_orbSet.mpr ⟨k, ?_⟩, by simp⟩
        rw [show z1 = swap b' p0 * z0 * (swap b' p0)⁻¹ by rw [← hinv], conj_zpow,
          Perm.mul_apply, Perm.mul_apply, ← hinv, hfix, hk]
    change (orbSet z1 u.succ.succ).card = oL z u
    rw [hcard, show (orbSet z0 u.succ.succ).card = oL z0 u.succ.succ from rfl,
      ext0_oL_succ, ext0_oL_succ]
  -- fullCycleType x' via x1 = swap a' p1 * x0 and x' = swap b' p0 * x1
  set x1 := swap a' p1 * x0
  have hnx0 : ¬ x0.SameCycle a' p1 := fun h =>
    ext0_not_sameCycle_zero x a ((ext0_sameCycle_succ (ext0 x) a.succ 0).mp h)
  have hox0_a : oL x0 a' = oL x a := by rw [ext0_oL_succ, ext0_oL_succ]
  have hox0_b : oL x0 b' = oL x b := by rw [ext0_oL_succ, ext0_oL_succ]
  have hox0_p1 : oL x0 p1 = 1 := by rw [ext0_oL_succ, ext0_oL_zero]
  have hfx1 : fullCycleType x1 + {oL x a} = fullCycleType x + {oL x a + 1} + {1} := by
    have h := fullCycleType_swap_mul x0 hnx0
    rw [hox0_a, hox0_p1, ext0_fullCycleType, ext0_fullCycleType] at h
    have hpair : ({oL x a, 1} : Multiset ℕ) = {oL x a} + {1} := rfl
    rw [hpair] at h
    have h1 : (fullCycleType x1 + {oL x a}) + {1} = (fullCycleType x + {oL x a + 1} + {1}) + {1} := by
      rw [add_assoc, h]; abel
    exact add_right_cancel h1
  have hx1_p0 : x1 p0 = p0 := by
    simp only [x1, x0, Perm.mul_apply]
    have hx0p0 : ext0 (ext0 x) p0 = p0 := ext0_zero _
    rw [hx0p0, swap_apply_of_ne_of_ne ha'0.symm hp01]
  have hnx1 : ¬ x1.SameCycle b' p0 := by
    intro hsc; have hmem : b' ∈ orbSet x1 p0 := mem_orbSet.mpr hsc.symm
    rw [orbSet_eq_singleton hx1_p0, Finset.mem_singleton] at hmem; exact hb'0 hmem
  have hox1_p0 : oL x1 p0 = 1 := (oL_eq_one_iff x1 p0).mpr hx1_p0
  have hx'_eq : x' = swap b' p0 * x1 := mul_assoc _ _ _
  have hfx'_step := fullCycleType_swap_mul x1 hnx1
  rw [← hx'_eq, hox1_p0] at hfx'_step
  refine ⟨hxyz', htr', hfy', hfz', hoLy'0, hoLz'0, hoLy'_succ, hoLz'_succ, ?_, ?_⟩
  · intro hsc
    have hsc0 : x0.SameCycle a' b' :=
      (ext0_sameCycle_succ (ext0 x) a.succ b.succ).mpr ((ext0_sameCycle_succ x a b).mpr hsc)
    have hsc1 : x1.SameCycle a' b' := (sameCycle_swap_mul x0 hnx0 b').mpr (Or.inl hsc0)
    have hox1_b : oL x1 b' = oL x a + 1 := by
      rw [← oL_of_sameCycle hsc1, oL_swap_mul_left x0 hnx0, hox0_a, hox0_p1]
    rw [hox1_b] at hfx'_step
    have hpair : ({oL x a + 1, 1} : Multiset ℕ) = {oL x a + 1} + {1} := rfl
    rw [hpair] at hfx'_step
    have h1 : (fullCycleType x' + {oL x a}) + ({oL x a + 1} + {1}) =
        (fullCycleType x + {oL x a + 2}) + ({oL x a + 1} + {1}) := by
      calc (fullCycleType x' + {oL x a}) + ({oL x a + 1} + {1})
          = (fullCycleType x' + ({oL x a + 1} + {1})) + {oL x a} := by abel
        _ = (fullCycleType x1 + {oL x a}) + {oL x a + 1 + 1} := by rw [hfx'_step]; abel
        _ = (fullCycleType x + {oL x a + 2}) + ({oL x a + 1} + {1}) := by
            rw [hfx1, show oL x a + 1 + 1 = oL x a + 2 by omega]; abel
    exact add_right_cancel h1
  · intro hnsc
    have hna : ¬ x0.SameCycle a' b' := fun h =>
      hnsc ((ext0_sameCycle_succ x a b).mp ((ext0_sameCycle_succ (ext0 x) a.succ b.succ).mp h))
    have hnp1 : ¬ x0.SameCycle p1 b' := fun h =>
      ext0_not_sameCycle_zero x b ((ext0_sameCycle_succ (ext0 x) 0 b.succ).mp h).symm
    have hox1_b : oL x1 b' = oL x b := by rw [oL_swap_mul_other x0 hna hnp1, hox0_b]
    rw [hox1_b] at hfx'_step
    have hpair1 : ({oL x b, 1} : Multiset ℕ) = {oL x b} + {1} := rfl
    have hpair2 : ({oL x a, oL x b} : Multiset ℕ) = {oL x a} + {oL x b} := rfl
    have hpair3 : ({oL x a + 1, oL x b + 1} : Multiset ℕ) = {oL x a + 1} + {oL x b + 1} := rfl
    rw [hpair1] at hfx'_step; rw [hpair2, hpair3]
    have h1 : (fullCycleType x' + ({oL x a} + {oL x b})) + {1} =
        (fullCycleType x + ({oL x a + 1} + {oL x b + 1})) + {1} := by
      calc (fullCycleType x' + ({oL x a} + {oL x b})) + {1}
          = (fullCycleType x' + ({oL x b} + {1})) + {oL x a} := by abel
        _ = (fullCycleType x1 + {oL x a}) + {oL x b + 1} := by rw [hfx'_step]; abel
        _ = (fullCycleType x + ({oL x a + 1} + {oL x b + 1})) + {1} := by rw [hfx1]; abel
    exact add_right_cancel h1

/-- Applying `subdiv_z2_add_y2` to a single-cycle `HasR1 d d b (2 ::ₘ cr)` creates a `(2, 2)` edge
    and adds `2` to `b` and `c`. -/
private lemma hasR1Edge_subdiv_z2_create22 {d : ℕ} {b cr : Multiset ℕ}
    (hr : HasR1 d d b (2 ::ₘ cr)) :
    HasR1Edge (d + 2) (d + 2) (2 ::ₘ b) (2 ::ₘ 2 ::ₘ cr) 2 2 := by
  rcases hr with ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
  have hfx_sing : fullCycleType x = {d} := by simpa using hfx
  rcases exists_mem_oL_of_mem_fullCycleType (hfz ▸ Multiset.mem_cons_self 2 cr) with ⟨a, ha⟩
  set b0 := z a
  have hab : a ≠ b0 := by
    intro heq
    have := (oL_eq_one_iff z a).mpr heq.symm; omega
  have hzb : z b0 = a := by
    have hsub : ({a, b0} : Finset (Fin d)) ⊆ orbSet z a := by
      intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with hv | hv
      · rw [hv]; exact self_mem_orbSet z a
      · rw [hv]; exact mem_orbSet.mpr ⟨1, by simp [b0]⟩
    have heq : ({a, b0} : Finset (Fin d)) = orbSet z a :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab]; exact le_of_eq ha)
    have hzb_mem : z b0 ∈ ({a, b0} : Finset (Fin d)) := by
      rw [heq]; exact mem_orbSet.mpr ⟨2, by simp [b0, pow_two]⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzb_mem
    rcases hzb_mem with h | h
    · exact h
    · exact absurd (z.injective h) hab.symm
  rcases subdiv_z2_add_y2 hxyz htr hab rfl hzb with
    ⟨hxyz', htr', hfy', hfz', hoLy0, hoLz0, _, _, hfx_same, _⟩
  have hsc_x : x.SameCycle a b0 := by
    have hoLa : oL x a = d := oL_eq_of_fullCycleType_singleton hfx_sing a
    have huniv : orbSet x a = Finset.univ := Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hoLa)
    exact mem_orbSet.mp (huniv ▸ Finset.mem_univ b0)
  have hfx_s := hfx_same hsc_x
  rw [oL_eq_of_fullCycleType_singleton hfx_sing a, hfx_sing] at hfx_s
  have hfx' : fullCycleType (swap b0.succ.succ 0 * swap a.succ.succ (0 : Fin (d + 1)).succ * ext0 (ext0 x)) =
      (d + 2) ::ₘ Multiset.replicate (d + 2 - (d + 2)) 1 := by
    have h1 : fullCycleType (swap b0.succ.succ 0 * swap a.succ.succ (0 : Fin (d + 1)).succ * ext0 (ext0 x)) + {d} =
        ({d + 2} : Multiset ℕ) + {d} := by rw [hfx_s, add_comm]
    have h2 := add_right_cancel h1
    simpa using h2
  exact ⟨_, _, _, 0, hxyz', htr', hfx', by rw [hfy', hfy], by rw [hfz', hfz], hoLy0, hoLz0⟩

/-- Applying `subdiv_z2_add_y2` to `HasR1Edge d d (w ::ₘ br) (v ::ₘ 2 ::ₘ cr) w v`
    preserves the marked edge `(w, v)` and adds `2` to both `b` and `c`. -/
private lemma hasR1Edge_subdiv_z2_preserve {d w v : ℕ} {br cr : Multiset ℕ}
    (hr : HasR1Edge d d (w ::ₘ br) (v ::ₘ 2 ::ₘ cr) w v) :
    HasR1Edge (d + 2) (d + 2) (w ::ₘ 2 ::ₘ br) (v ::ₘ 2 ::ₘ 2 ::ₘ cr) w v := by
  rcases hr with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
  have hfx_sing : fullCycleType x = {d} := by simpa using hfx
  rcases exists_other_elem_of_fullCycleType z u (by rw [hzu, hfz]) with ⟨a, hnz_u, ha⟩
  set b0 := z a
  have hab : a ≠ b0 := fun heq => by have := (oL_eq_one_iff z a).mpr heq.symm; omega
  have hzb : z b0 = a := by
    have hsub : ({a, b0} : Finset (Fin d)) ⊆ orbSet z a := by
      intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with hq | hq
      · rw [hq]; exact self_mem_orbSet z a
      · rw [hq]; exact mem_orbSet.mpr ⟨1, by simp [b0]⟩
    have heq : ({a, b0} : Finset (Fin d)) = orbSet z a :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab]; exact le_of_eq ha)
    have hzb_mem : z b0 ∈ ({a, b0} : Finset (Fin d)) := by
      rw [heq]; exact mem_orbSet.mpr ⟨2, by simp [b0, pow_two]⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzb_mem
    rcases hzb_mem with h | h
    · exact h
    · exact absurd (z.injective h) hab.symm
  have hua : u ≠ a := fun h => hnz_u (h ▸ SameCycle.refl z u)
  have hub : u ≠ b0 := fun h => hnz_u (h ▸ ⟨1, by simpa using hzb⟩)
  rcases subdiv_z2_add_y2 hxyz htr hab rfl hzb with
    ⟨hxyz', htr', hfy', hfz', _, _, hoLy_s, hoLz_s, hfx_same, _⟩
  have hsc_x : x.SameCycle a b0 := by
    have hoLa : oL x a = d := oL_eq_of_fullCycleType_singleton hfx_sing a
    have huniv : orbSet x a = Finset.univ := Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hoLa)
    exact mem_orbSet.mp (huniv ▸ Finset.mem_univ b0)
  have hfx_s := hfx_same hsc_x
  rw [oL_eq_of_fullCycleType_singleton hfx_sing a, hfx_sing] at hfx_s
  have hfx' : fullCycleType (swap b0.succ.succ 0 * swap a.succ.succ (0 : Fin (d + 1)).succ * ext0 (ext0 x)) =
      (d + 2) ::ₘ Multiset.replicate (d + 2 - (d + 2)) 1 := by
    have h1 : fullCycleType (swap b0.succ.succ 0 * swap a.succ.succ (0 : Fin (d + 1)).succ * ext0 (ext0 x)) + {d} =
        ({d + 2} : Multiset ℕ) + {d} := by rw [hfx_s, add_comm]
    simpa using add_right_cancel h1
  refine ⟨_, _, _, u.succ.succ, hxyz', htr', hfx', ?_, ?_, (hoLy_s u).trans hyu, (hoLz_s u hua hub).trans hzu⟩
  · rw [hfy', hfy, Multiset.cons_swap]
  · rw [hfz', hfz, Multiset.cons_swap]

/-- Generalized genus-raising handle lift: works for any `1 ≤ f ≤ d` and arbitrary `b_rem, c_rem`
    (possibly empty), returning a marked edge `(w + 2, v + 2)` at dart `0`. -/
private lemma hasR1_lift_handle_2_gen {d f w v : ℕ} {b_rem c_rem : Multiset ℕ}
    (hf1 : 1 ≤ f) (hfd : f ≤ d)
    (hr : HasR1 d f (w ::ₘ b_rem) (v ::ₘ c_rem)) :
    HasR1Edge (d + 2) (f + 2) ((w + 2) ::ₘ b_rem) ((v + 2) ::ₘ c_rem) (w + 2) (v + 2) := by
  rcases hr with ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfx ▸ Multiset.mem_cons_self f _) with ⟨g, hg⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfy ▸ Multiset.mem_cons_self w b_rem) with ⟨u₁, hu₁⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfz ▸ Multiset.mem_cons_self v c_rem) with ⟨u₂, hu₂⟩
  rcases exists_face_dart_y_gen hxyz htr hf1 hfx hg u₁ with ⟨e₁, he₁_y, he₁_x⟩
  rcases exists_face_dart_z_gen hxyz htr hf1 hfx hg u₂ with ⟨e₂, he₂_z, he₂_x⟩
  have hoe₁_y : oL y e₁ = w := (oL_of_sameCycle he₁_y).symm.trans hu₁
  have hoe₂_z : oL z e₂ = v := (oL_of_sameCycle he₂_z).symm.trans hu₂
  have hoe₁_x : oL x (y e₁) = f := (oL_of_sameCycle he₁_x).symm.trans hg
  rcases lift_opW hxyz htr e₁ with
    ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hoLy₁_0, hoLz₁_0, _, _, _, hoLz₁_succ⟩
  set t₁ := swap e₁.succ (0 : Fin (d + 1))
  set ty₁ := swap (y e₁).succ (0 : Fin (d + 1))
  set x₁ := ext0 x * ty₁
  set y₁ := ext0 y * t₁
  set z₁ := ext0 z
  have hfx₁_eq : fullCycleType x₁ = (f + 1) ::ₘ Multiset.replicate (d - f) 1 := by
    rw [hoe₁_x, hfx] at hfx₁
    exact add_right_cancel (by rw [hfx₁]; simp only [← Multiset.singleton_add]; abel)
  have hfy₁_eq : fullCycleType y₁ = (w + 1) ::ₘ b_rem := by
    rw [hoe₁_y, hfy] at hfy₁
    exact add_right_cancel (by rw [hfy₁]; simp only [← Multiset.singleton_add]; abel)
  have hfz₁_eq : fullCycleType z₁ = 1 ::ₘ v ::ₘ c_rem := by rw [hfz₁, hfz, multiset_add_singleton]
  have hnx₁ : ¬ (ext0 x).SameCycle (y e₁).succ 0 := ext0_not_sameCycle_zero x (y e₁)
  have hoLx₁_ye₂ : oL x₁ (y₁ e₂.succ) = f + 1 := by
    have hleft : oL x₁ (y e₁).succ = f + 1 := by
      rw [oL_mul_swap_left (ext0 x) hnx₁, ext0_oL_succ, ext0_oL_zero, hoe₁_x]
    by_cases heq : e₂ = e₁
    · subst heq
      have hy1_val : y₁ e₂.succ = 0 := by
        show ext0 y (swap e₂.succ 0 e₂.succ) = 0; rw [swap_apply_left, ext0_zero]
      rw [hy1_val]
      have hsc0 : x₁.SameCycle (y e₂).succ 0 :=
        (sameCycle_mul_swap (ext0 x) hnx₁ 0).mpr (Or.inr (SameCycle.refl _ 0))
      rw [← oL_of_sameCycle hsc0, hleft]
    · have hne : e₂.succ ≠ e₁.succ := fun h => heq (Fin.succ_injective _ h)
      have hy1_val : y₁ e₂.succ = (y e₂).succ := by
        show ext0 y (swap e₁.succ 0 e₂.succ) = (y e₂).succ
        rw [swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero e₂), ext0_succ]
      rw [hy1_val]
      have hsc_e : (ext0 x).SameCycle (y e₁).succ (y e₂).succ :=
        (ext0_sameCycle_succ x (y e₁) (y e₂)).mpr (he₁_x.symm.trans he₂_x)
      have hsc1 : x₁.SameCycle (y e₁).succ (y e₂).succ :=
        (sameCycle_mul_swap (ext0 x) hnx₁ (y e₂).succ).mpr (Or.inl hsc_e)
      rw [← oL_of_sameCycle hsc1, hleft]
  have hoLz₁_e₂ : oL z₁ e₂.succ = v := (hoLz₁_succ e₂).1.trans hoe₂_z
  rcases lift_opB hxyz₁ htr₁ e₂.succ with
    ⟨hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hoLy₂_0, hoLz₂_0, hz₂_sc0, hz₂_other, _, hy₂_succ⟩
  set t₂ := swap e₂.succ.succ (0 : Fin (d + 2))
  set ty₂ := swap (y₁ e₂.succ).succ (0 : Fin (d + 2))
  set x₂ := ext0 x₁ * ty₂
  set y₂ := ext0 y₁
  set z₂ := t₂ * ext0 z₁
  have hfx₂_eq : fullCycleType x₂ = (f + 2) ::ₘ Multiset.replicate (d + 2 - (f + 2)) 1 := by
    rw [hoLx₁_ye₂, hfx₁_eq] at hfx₂
    have hsub : d + 2 - (f + 2) = d - f := by omega
    rw [hsub]
    exact add_right_cancel (by rw [hfx₂]; simp only [← Multiset.singleton_add]; abel)
  have hfy₂_eq : fullCycleType y₂ = 1 ::ₘ (w + 1) ::ₘ b_rem := by rw [hfy₂, hfy₁_eq, multiset_add_singleton]
  have hfz₂_eq : fullCycleType z₂ = 1 ::ₘ (v + 1) ::ₘ c_rem := by
    rw [hoLz₁_e₂, hfz₁_eq] at hfz₂
    exact add_right_cancel (by rw [hfz₂]; simp only [← Multiset.singleton_add]; abel)
  set p₁ : Fin (d + 2) := (0 : Fin (d + 1)).succ
  set p₂ : Fin (d + 2) := 0
  have hny₂ : ¬ y₂.SameCycle p₁ p₂ := ext0_not_sameCycle_zero y₁ 0
  have hnz₁ : ¬ z₁.SameCycle e₂.succ 0 := ext0_not_sameCycle_zero z e₂
  have hz₂_p₁ := hz₂_other (0 : Fin (d + 1)) hnz₁
  have hnz₂ : ¬ z₂.SameCycle p₁ p₂ := fun hsc => hz₂_p₁.2 (hz₂_sc0.trans hsc.symm)
  have hoLy₂_p₁ : oL y₂ p₁ = w + 1 := by rw [(hy₂_succ 0).1, hoLy₁_0, hoe₁_y]
  have hoLz₂_p₁ : oL z₂ p₁ = 1 := by rw [hz₂_p₁.1, hoLz₁_0]
  have hoLz₂_p₂ : oL z₂ p₂ = v + 1 := by rw [hoLz₂_0, hoLz₁_e₂]
  rcases raise_genus_merge_yz hxyz₂ htr₂ hny₂ hnz₂ with ⟨hxyz₃, htr₃, hfy₃, hfz₃⟩
  have hfy₃_eq : fullCycleType (y₂ * swap p₁ p₂) = (w + 2) ::ₘ b_rem := by
    rw [hoLy₂_p₁, hoLy₂_0, hfy₂_eq] at hfy₃
    have hpair : ({w + 1, 1} : Multiset ℕ) = {w + 1} + {1} := rfl
    rw [hpair] at hfy₃
    exact add_right_cancel (by rw [hfy₃]; simp only [← Multiset.singleton_add]; abel)
  have hfz₃_eq : fullCycleType (swap p₁ p₂ * z₂) = (v + 2) ::ₘ c_rem := by
    rw [hoLz₂_p₁, hoLz₂_p₂, hfz₂_eq] at hfz₃
    have hpair : ({1, v + 1} : Multiset ℕ) = {1} + {v + 1} := rfl
    rw [hpair] at hfz₃
    exact add_right_cancel (by rw [hfz₃, show 1 + (v + 1) = v + 2 by omega]; simp only [← Multiset.singleton_add]; abel)
  have hoLy₃_p₂ : oL (y₂ * swap p₁ p₂) p₂ = w + 2 := by
    have hsc := (sameCycle_mul_swap y₂ hny₂ p₂).mpr (Or.inr (SameCycle.refl _ p₂))
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left y₂ hny₂, hoLy₂_p₁, hoLy₂_0]
  have hoLz₃_p₂ : oL (swap p₁ p₂ * z₂) p₂ = v + 2 := by
    have hsc := (sameCycle_swap_mul z₂ hnz₂ p₂).mpr (Or.inr (SameCycle.refl _ p₂))
    rw [← oL_of_sameCycle hsc, oL_swap_mul_left z₂ hnz₂, hoLz₂_p₁, hoLz₂_p₂]; omega
  exact ⟨x₂, y₂ * swap p₁ p₂, swap p₁ p₂ * z₂, p₂, hxyz₃, htr₃, hfx₂_eq, hfy₃_eq, hfz₃_eq,
    hoLy₃_p₂, hoLz₃_p₂⟩

/-- Iterate `lift_opA` `t` times on a marked edge `(w, v)` of `HasR1Edge` (preserving `f`, adding `t`
    to `d`, `w`, `v`). -/
private lemma hasR1Edge_lift_opA_iter (t : ℕ) :
    ∀ {d f w v : ℕ} {br cr : Multiset ℕ}, f ≤ d →
    HasR1Edge d f (w ::ₘ br) (v ::ₘ cr) w v →
    HasR1Edge (d + t) f ((w + t) ::ₘ br) ((v + t) ::ₘ cr) (w + t) (v + t) := by
  induction t with
  | zero => intro d f w v br cr _ hr; simpa using hr
  | succ t ih =>
    intro d f w v br cr hfd hr
    rcases ih hfd hr with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
    rcases lift_opA hxyz htr u with ⟨hxyz', htr', hfx', hfy', hfz', _, hy_same, _, hz_same⟩
    have hfx_eq : fullCycleType (swap u.succ 0 * ext0 x * swap u.succ 0) =
        f ::ₘ Multiset.replicate (d + t + 1 - f) 1 := by
      rw [hfx', hfx, Multiset.cons_add]
      have hrep : Multiset.replicate (d + t - f) 1 + {1} = Multiset.replicate (d + t + 1 - f) 1 := by
        rw [add_comm, Multiset.singleton_add, ← Multiset.replicate_succ]; congr 1; omega
      rw [hrep]
    have hfy_eq : fullCycleType (swap u.succ 0 * ext0 y) = (w + t + 1) ::ₘ br := by
      rw [hyu, hfy] at hfy'
      exact add_right_cancel (by rw [hfy']; simp only [← Multiset.singleton_add]; abel)
    have hfz_eq : fullCycleType (ext0 z * swap u.succ 0) = (v + t + 1) ::ₘ cr := by
      rw [hzu, hfz] at hfz'
      exact add_right_cancel (by rw [hfz']; simp only [← Multiset.singleton_add]; abel)
    exact hasR1Edge_cast (by omega) rfl ⟨_, _, _, u.succ, hxyz', htr', hfx_eq, hfy_eq, hfz_eq,
      by rw [(hy_same u (SameCycle.refl _ _)).1, hyu]; omega,
      by rw [(hz_same u (SameCycle.refl _ _)).1, hzu]; omega⟩

/-- Lift a disjoint cycle pair `(w', v')` by a handle lift (`+2` to `d, f, w', v'`) followed by `t`
    applications of `lift_opA` (`+t` to `d, w', v'`), while preserving a marked edge `(w, v)`. -/
private lemma hasR1Edge_lift_handle_2_opA_preserve (t : ℕ) {d f w v w' v' : ℕ}
    {br cr : Multiset ℕ} (hf1 : 1 ≤ f) (hfd : f ≤ d)
    (hr : HasR1Edge d f (w ::ₘ w' ::ₘ br) (v ::ₘ v' ::ₘ cr) w v) :
    HasR1Edge (d + 2 + t) (f + 2) (w ::ₘ (w' + 2 + t) ::ₘ br) (v ::ₘ (v' + 2 + t) ::ₘ cr) w v := by
  have hstep0 : ∃ (x y z : Perm (Fin (d + 2))) (u e : Fin (d + 2)),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = (f + 2) ::ₘ Multiset.replicate (d + 2 - (f + 2)) 1 ∧
      fullCycleType y = w ::ₘ (w' + 2) ::ₘ br ∧
      fullCycleType z = v ::ₘ (v' + 2) ::ₘ cr ∧
      oL y u = w ∧ oL z u = v ∧ oL y e = w' + 2 ∧ oL z e = v' + 2 ∧
      ¬ y.SameCycle e u ∧ ¬ z.SameCycle e u := by
    rcases hr with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
    rcases exists_mem_oL_of_mem_fullCycleType (hfx ▸ Multiset.mem_cons_self f _) with ⟨g, hg⟩
    rcases exists_other_elem_of_fullCycleType y u (by rw [hyu, hfy]) with ⟨u₁, hny_u, hu₁⟩
    rcases exists_other_elem_of_fullCycleType z u (by rw [hzu, hfz]) with ⟨u₂, hnz_u, hu₂⟩
    rcases exists_face_dart_y_gen hxyz htr hf1 hfx hg u₁ with ⟨e₁, he₁_y, he₁_x⟩
    rcases exists_face_dart_z_gen hxyz htr hf1 hfx hg u₂ with ⟨e₂, he₂_z, he₂_x⟩
    have hoe₁_y : oL y e₁ = w' := (oL_of_sameCycle he₁_y).symm.trans hu₁
    have hoe₂_z : oL z e₂ = v' := (oL_of_sameCycle he₂_z).symm.trans hu₂
    have hoe₁_x : oL x (y e₁) = f := (oL_of_sameCycle he₁_x).symm.trans hg
    have hny_e1u : ¬ y.SameCycle e₁ u := fun h => hny_u (he₁_y.trans h).symm
    have hnz_e2u : ¬ z.SameCycle e₂ u := fun h => hnz_u (he₂_z.trans h).symm
    rcases lift_opW hxyz htr e₁ with
      ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hoLy₁_0, hoLz₁_0, hy1_sc0, hy1_other, _, hoLz₁_succ⟩
    set x₁ := ext0 x * swap (y e₁).succ (0 : Fin (d + 1))
    set y₁ := ext0 y * swap e₁.succ (0 : Fin (d + 1))
    set z₁ := ext0 z
    have hfx₁_eq : fullCycleType x₁ = (f + 1) ::ₘ Multiset.replicate (d - f) 1 := by
      rw [hoe₁_x, hfx] at hfx₁
      exact add_right_cancel (by rw [hfx₁]; simp only [← Multiset.singleton_add]; abel)
    have hfy₁_eq : fullCycleType y₁ = w ::ₘ (w' + 1) ::ₘ br := by
      rw [hoe₁_y, hfy] at hfy₁
      exact add_right_cancel (by rw [hfy₁]; simp only [← Multiset.singleton_add]; abel)
    have hfz₁_eq : fullCycleType z₁ = 1 ::ₘ v ::ₘ v' ::ₘ cr := by rw [hfz₁, hfz, multiset_add_singleton]
    have hnx₁ : ¬ (ext0 x).SameCycle (y e₁).succ 0 := ext0_not_sameCycle_zero x (y e₁)
    have hoLx₁_ye₂ : oL x₁ (y₁ e₂.succ) = f + 1 := by
      have hleft : oL x₁ (y e₁).succ = f + 1 := by
        rw [oL_mul_swap_left (ext0 x) hnx₁, ext0_oL_succ, ext0_oL_zero, hoe₁_x]
      by_cases heq : e₂ = e₁
      · subst heq
        have hy1_val : y₁ e₂.succ = 0 := by
          show ext0 y (swap e₂.succ 0 e₂.succ) = 0; rw [swap_apply_left, ext0_zero]
        rw [hy1_val]
        have hsc0 : x₁.SameCycle (y e₂).succ 0 :=
          (sameCycle_mul_swap (ext0 x) hnx₁ 0).mpr (Or.inr (SameCycle.refl _ 0))
        rw [← oL_of_sameCycle hsc0, hleft]
      · have hne : e₂.succ ≠ e₁.succ := fun h => heq (Fin.succ_injective _ h)
        have hy1_val : y₁ e₂.succ = (y e₂).succ := by
          show ext0 y (swap e₁.succ 0 e₂.succ) = (y e₂).succ
          rw [swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero e₂), ext0_succ]
        rw [hy1_val]
        have hsc_e : (ext0 x).SameCycle (y e₁).succ (y e₂).succ :=
          (ext0_sameCycle_succ x (y e₁) (y e₂)).mpr (he₁_x.symm.trans he₂_x)
        have hsc1 : x₁.SameCycle (y e₁).succ (y e₂).succ :=
          (sameCycle_mul_swap (ext0 x) hnx₁ (y e₂).succ).mpr (Or.inl hsc_e)
        rw [← oL_of_sameCycle hsc1, hleft]
    have hoLz₁_e₂ : oL z₁ e₂.succ = v' := (hoLz₁_succ e₂).1.trans hoe₂_z
    rcases lift_opB hxyz₁ htr₁ e₂.succ with
      ⟨hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hoLy₂_0, hoLz₂_0, hz₂_sc0, hz₂_other, _, hy₂_succ⟩
    set x₂ := ext0 x₁ * swap (y₁ e₂.succ).succ (0 : Fin (d + 2))
    set y₂ := ext0 y₁
    set z₂ := swap e₂.succ.succ (0 : Fin (d + 2)) * ext0 z₁
    have hfx₂_eq : fullCycleType x₂ = (f + 2) ::ₘ Multiset.replicate (d + 2 - (f + 2)) 1 := by
      rw [hoLx₁_ye₂, hfx₁_eq] at hfx₂
      rw [show d + 2 - (f + 2) = d - f by omega]
      exact add_right_cancel (by rw [hfx₂]; simp only [← Multiset.singleton_add]; abel)
    have hfy₂_eq : fullCycleType y₂ = 1 ::ₘ w ::ₘ (w' + 1) ::ₘ br := by
      rw [hfy₂, hfy₁_eq, multiset_add_singleton]
    have hfz₂_eq : fullCycleType z₂ = 1 ::ₘ v ::ₘ (v' + 1) ::ₘ cr := by
      rw [hoLz₁_e₂, hfz₁_eq] at hfz₂
      exact add_right_cancel (by rw [hfz₂]; simp only [← Multiset.singleton_add]; abel)
    set p₁ : Fin (d + 2) := (0 : Fin (d + 1)).succ
    set p₂ : Fin (d + 2) := 0
    have hny₂ : ¬ y₂.SameCycle p₁ p₂ := ext0_not_sameCycle_zero y₁ 0
    have hnz₁ : ¬ z₁.SameCycle e₂.succ 0 := ext0_not_sameCycle_zero z e₂
    have hz₂_p₁ := hz₂_other (0 : Fin (d + 1)) hnz₁
    have hnz₂ : ¬ z₂.SameCycle p₁ p₂ := fun hsc => hz₂_p₁.2 (hz₂_sc0.trans hsc.symm)
    have hoLy₂_p₁ : oL y₂ p₁ = w' + 1 := by rw [(hy₂_succ 0).1, hoLy₁_0, hoe₁_y]
    have hoLz₂_p₁ : oL z₂ p₁ = 1 := by rw [hz₂_p₁.1, hoLz₁_0]
    have hoLz₂_p₂ : oL z₂ p₂ = v' + 1 := by rw [hoLz₂_0, hoLz₁_e₂]
    rcases raise_genus_merge_yz hxyz₂ htr₂ hny₂ hnz₂ with ⟨hxyz₃, htr₃, hfy₃, hfz₃⟩
    have hfy₃_eq : fullCycleType (y₂ * swap p₁ p₂) = w ::ₘ (w' + 2) ::ₘ br := by
      rw [hoLy₂_p₁, hoLy₂_0, hfy₂_eq] at hfy₃
      have hpair : ({w' + 1, 1} : Multiset ℕ) = {w' + 1} + {1} := rfl
      rw [hpair] at hfy₃
      exact add_right_cancel (by rw [hfy₃]; simp only [← Multiset.singleton_add]; abel)
    have hfz₃_eq : fullCycleType (swap p₁ p₂ * z₂) = v ::ₘ (v' + 2) ::ₘ cr := by
      rw [hoLz₂_p₁, hoLz₂_p₂, hfz₂_eq] at hfz₃
      have hpair : ({1, v' + 1} : Multiset ℕ) = {1} + {v' + 1} := rfl
      rw [hpair] at hfz₃
      exact add_right_cancel (by rw [hfz₃, show 1 + (v' + 1) = v' + 2 by omega]; simp only [← Multiset.singleton_add]; abel)
    have hny₂_p1u : ¬ y₂.SameCycle p₁ u.succ.succ := by
      intro hsc
      have h1 : y₁.SameCycle 0 u.succ := ((hy₂_succ 0).2 u.succ).mp hsc
      exact (hy1_other u hny_e1u).2 (hy1_sc0.trans h1)
    have hny₂_p2u : ¬ y₂.SameCycle p₂ u.succ.succ := fun h => ext0_not_sameCycle_zero y₁ u.succ h.symm
    have hnz1_e2u : ¬ z₁.SameCycle e₂.succ u.succ := fun h => hnz_e2u ((hoLz₁_succ e₂).2 u |>.mp h)
    have hnz₂_u := hz₂_other u.succ hnz1_e2u
    have hnz₂_p1u : ¬ z₂.SameCycle p₁ u.succ.succ := by
      intro hsc
      have h1 := (sameCycle_swap_zero_mul_iff z₁ e₂.succ 0 u.succ).mp hsc
      exact ext0_not_sameCycle_zero z u h1.symm
    have hnz₂_p2u : ¬ z₂.SameCycle p₂ u.succ.succ := fun h => hnz₂_u.2 (hz₂_sc0.trans h)
    have hoLy₃_u : oL (y₂ * swap p₁ p₂) u.succ.succ = w := by
      rw [oL_mul_swap_other y₂ hny₂_p1u hny₂_p2u, (hy₂_succ u.succ).1, (hy1_other u hny_e1u).1, hyu]
    have hoLz₃_u : oL (swap p₁ p₂ * z₂) u.succ.succ = v := by
      rw [oL_swap_mul_other z₂ hnz₂_p1u hnz₂_p2u, hnz₂_u.1, (hoLz₁_succ u).1, hzu]
    have hoLy₃_p2 : oL (y₂ * swap p₁ p₂) p₂ = w' + 2 := by
      have hsc := (sameCycle_mul_swap y₂ hny₂ p₂).mpr (Or.inr (SameCycle.refl _ p₂))
      rw [← oL_of_sameCycle hsc, oL_mul_swap_left y₂ hny₂, hoLy₂_p₁, hoLy₂_0]
    have hoLz₃_p2 : oL (swap p₁ p₂ * z₂) p₂ = v' + 2 := by
      have hsc := (sameCycle_swap_mul z₂ hnz₂ p₂).mpr (Or.inr (SameCycle.refl _ p₂))
      rw [← oL_of_sameCycle hsc, oL_swap_mul_left z₂ hnz₂, hoLz₂_p₁, hoLz₂_p₂]; omega
    have hny₃_p2u : ¬ (y₂ * swap p₁ p₂).SameCycle p₂ u.succ.succ := by
      intro hsc
      have h1 := (sameCycle_mul_swap y₂ hny₂ p₂).mpr (Or.inr (SameCycle.refl _ p₂))
      rcases (sameCycle_mul_swap y₂ hny₂ u.succ.succ).mp (h1.trans hsc) with ha | hb
      · exact hny₂_p1u ha
      · exact hny₂_p2u hb
    have hnz₃_p2u : ¬ (swap p₁ p₂ * z₂).SameCycle p₂ u.succ.succ := by
      intro hsc
      have h1 := (sameCycle_swap_mul z₂ hnz₂ p₂).mpr (Or.inr (SameCycle.refl _ p₂))
      rcases (sameCycle_swap_mul z₂ hnz₂ u.succ.succ).mp (h1.trans hsc) with ha | hb
      · exact hnz₂_p1u ha
      · exact hnz₂_p2u hb
    exact ⟨x₂, y₂ * swap p₁ p₂, swap p₁ p₂ * z₂, u.succ.succ, p₂, hxyz₃, htr₃, hfx₂_eq, hfy₃_eq, hfz₃_eq,
      hoLy₃_u, hoLz₃_u, hoLy₃_p2, hoLz₃_p2, hny₃_p2u, hnz₃_p2u⟩
  have hiter : ∀ k : ℕ, ∃ (x y z : Perm (Fin (d + 2 + k))) (u e : Fin (d + 2 + k)),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = (f + 2) ::ₘ Multiset.replicate (d + 2 + k - (f + 2)) 1 ∧
      fullCycleType y = w ::ₘ (w' + 2 + k) ::ₘ br ∧
      fullCycleType z = v ::ₘ (v' + 2 + k) ::ₘ cr ∧
      oL y u = w ∧ oL z u = v ∧ oL y e = w' + 2 + k ∧ oL z e = v' + 2 + k ∧
      ¬ y.SameCycle e u ∧ ¬ z.SameCycle e u := by
    intro k
    induction k with
    | zero => simpa using hstep0
    | succ k ih =>
      rcases ih with ⟨x, y, z, u, e, hxyz, htr, hfx, hfy, hfz, hyu, hzu, hye, hze, hny, hnz⟩
      rcases lift_opA hxyz htr e with
        ⟨hxyz', htr', hfx', hfy', hfz', hy_other, hy_same, hz_other, hz_same⟩
      have hfx_eq : fullCycleType (swap e.succ 0 * ext0 x * swap e.succ 0) =
          (f + 2) ::ₘ Multiset.replicate (d + 2 + k + 1 - (f + 2)) 1 := by
        rw [hfx', hfx, Multiset.cons_add]
        have hrep : Multiset.replicate (d + 2 + k - (f + 2)) 1 + {1} =
            Multiset.replicate (d + 2 + k + 1 - (f + 2)) 1 := by
          rw [add_comm, Multiset.singleton_add, ← Multiset.replicate_succ]; congr 1; omega
        rw [hrep]
      have hfy_eq : fullCycleType (swap e.succ 0 * ext0 y) = w ::ₘ (w' + 2 + (k + 1)) ::ₘ br := by
        rw [hye, hfy] at hfy'
        exact add_right_cancel (by rw [hfy', show w' + 2 + (k + 1) = w' + 2 + k + 1 by omega]; simp only [← Multiset.singleton_add]; abel)
      have hfz_eq : fullCycleType (ext0 z * swap e.succ 0) = v ::ₘ (v' + 2 + (k + 1)) ::ₘ cr := by
        rw [hze, hfz] at hfz'
        exact add_right_cancel (by rw [hfz', show v' + 2 + (k + 1) = v' + 2 + k + 1 by omega]; simp only [← Multiset.singleton_add]; abel)
      refine ⟨_, _, _, u.succ, e.succ, hxyz', htr', hfx_eq, hfy_eq, hfz_eq,
        (hy_other u hny).1.trans hyu, (hz_other u hnz).1.trans hzu,
        by rw [(hy_same e (SameCycle.refl _ _)).1, hye]; omega,
        by rw [(hz_same e (SameCycle.refl _ _)).1, hze]; omega,
        (hy_other u hny).2, (hz_other u hnz).2⟩
  rcases hiter t with ⟨x, y, z, u, _, hxyz, htr, hfx, hfy, hfz, hyu, hzu, _, _, _, _⟩
  exact ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩

/-- Generalized single-cycle torus gluing onto `HasR1`, allowing `f = 1` and `b_rem = 0`. -/
private lemma hasR1_glue_torus_gen {d d₂ f w w₂ : ℕ} {b_rem c b₂_rem c₂ : Multiset ℕ}
    (hf1 : 1 ≤ f) (hfd : f ≤ d)
    (hr : HasR1 d f (w ::ₘ b_rem) c)
    {x₂ y₂ z₂ : Perm (Fin d₂)} (u₂ : Fin d₂)
    (hxyz₂ : x₂ * y₂ * z₂ = 1) (htr₂ : Transitive x₂ y₂ z₂)
    (hfx₂ : fullCycleType x₂ = {d₂})
    (hfy₂ : fullCycleType y₂ = w₂ ::ₘ b₂_rem)
    (hfz₂ : fullCycleType z₂ = c₂)
    (hou₂ : oL y₂ u₂ = w₂) :
    HasR1 (d + d₂) (f + d₂) ((w + w₂) ::ₘ (b_rem + b₂_rem)) (c + c₂) := by
  rcases hr with ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfx ▸ Multiset.mem_cons_self f _) with ⟨g, hg⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfy ▸ Multiset.mem_cons_self w b_rem) with ⟨u₁, hu₁⟩
  rcases exists_face_dart_y_gen hxyz htr hf1 hfx hg u₁ with ⟨e₁, he₁_y, he₁_x⟩
  have hoe₁_y : oL y e₁ = w := (oL_of_sameCycle he₁_y).symm.trans hu₁
  have hoe₁_x : oL x (y e₁) = f := (oL_of_sameCycle he₁_x).symm.trans hg
  have hox₂ : oL x₂ (y₂ u₂) = d₂ := oL_eq_of_fullCycleType_singleton hfx₂ (y₂ u₂)
  set i₁ := finSumFinEquiv (Sum.inl e₁)
  set i₂ := finSumFinEquiv (Sum.inr u₂)
  set j₁ := finSumFinEquiv (Sum.inl (y e₁))
  set j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
  have hnx : ¬ (permSum x x₂).SameCycle j₁ j₂ := permSum_not_sameCycle_lr x x₂ (y e₁) (y₂ u₂)
  have hny : ¬ (permSum y y₂).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y y₂ e₁ u₂
  have hfx' : fullCycleType (permSum x x₂ * swap j₁ j₂) =
      (f + d₂) ::ₘ Multiset.replicate (d + d₂ - (f + d₂)) 1 := by
    have h := fullCycleType_mul_swap (permSum x x₂) hnx
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hoe₁_x, hox₂, hfx, hfx₂] at h
    have hpair : ({f, d₂} : Multiset ℕ) = {f} + {d₂} := rfl
    rw [hpair] at h; rw [show d + d₂ - (f + d₂) = d - f by omega]
    exact add_right_cancel (by rw [h]; simp only [← Multiset.singleton_add]; abel)
  have hfy' : fullCycleType (permSum y y₂ * swap i₁ i₂) = (w + w₂) ::ₘ (b_rem + b₂_rem) := by
    have h := fullCycleType_mul_swap (permSum y y₂) hny
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hoe₁_y, hou₂, hfy, hfy₂] at h
    have hpair : ({w, w₂} : Multiset ℕ) = {w} + {w₂} := rfl
    rw [hpair] at h
    exact add_right_cancel (by rw [h]; simp only [← Multiset.singleton_add]; abel)
  exact ⟨permSum x x₂ * swap j₁ j₂, permSum y y₂ * swap i₁ i₂, permSum z z₂,
    permSum_glue_alg hxyz hxyz₂ e₁ u₂, permSum_glue_transitive hxyz hxyz₂ htr htr₂ e₁ u₂,
    hfx', hfy', by rw [permSum_fullCycleType, hfz, hfz₂]⟩

/-- Single-cycle torus gluing preserving a disjoint marked edge `(w, v)`. -/
private lemma hasR1Edge_glue_torus_preserve {d d₂ f w v w' w₂ : ℕ}
    {br c b₂_rem c₂ : Multiset ℕ} (hf1 : 1 ≤ f) (hfd : f ≤ d)
    (hr : HasR1Edge d f (w ::ₘ w' ::ₘ br) c w v)
    {x₂ y₂ z₂ : Perm (Fin d₂)} (u₂ : Fin d₂)
    (hxyz₂ : x₂ * y₂ * z₂ = 1) (htr₂ : Transitive x₂ y₂ z₂)
    (hfx₂ : fullCycleType x₂ = {d₂}) (hfy₂ : fullCycleType y₂ = w₂ ::ₘ b₂_rem)
    (hfz₂ : fullCycleType z₂ = c₂) (hou₂ : oL y₂ u₂ = w₂) :
    HasR1Edge (d + d₂) (f + d₂) (w ::ₘ (w' + w₂) ::ₘ (br + b₂_rem)) (c + c₂) w v := by
  rcases hr with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfx ▸ Multiset.mem_cons_self f _) with ⟨g, hg⟩
  rcases exists_other_elem_of_fullCycleType y u (by rw [hyu, hfy]) with ⟨u₁, hny_u, hu₁⟩
  rcases exists_face_dart_y_gen hxyz htr hf1 hfx hg u₁ with ⟨e₁, he₁_y, he₁_x⟩
  have hoe₁_y : oL y e₁ = w' := (oL_of_sameCycle he₁_y).symm.trans hu₁
  have hoe₁_x : oL x (y e₁) = f := (oL_of_sameCycle he₁_x).symm.trans hg
  have hox₂ : oL x₂ (y₂ u₂) = d₂ := oL_eq_of_fullCycleType_singleton hfx₂ (y₂ u₂)
  set i₁ := finSumFinEquiv (Sum.inl e₁)
  set i₂ := finSumFinEquiv (Sum.inr u₂)
  set j₁ := finSumFinEquiv (Sum.inl (y e₁))
  set j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
  set u' := finSumFinEquiv (Sum.inl u : Fin d ⊕ Fin d₂)
  have hnx : ¬ (permSum x x₂).SameCycle j₁ j₂ := permSum_not_sameCycle_lr x x₂ (y e₁) (y₂ u₂)
  have hny : ¬ (permSum y y₂).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y y₂ e₁ u₂
  have hfx' : fullCycleType (permSum x x₂ * swap j₁ j₂) =
      (f + d₂) ::ₘ Multiset.replicate (d + d₂ - (f + d₂)) 1 := by
    have h := fullCycleType_mul_swap (permSum x x₂) hnx
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hoe₁_x, hox₂, hfx, hfx₂] at h
    have hpair : ({f, d₂} : Multiset ℕ) = {f} + {d₂} := rfl
    rw [hpair] at h; rw [show d + d₂ - (f + d₂) = d - f by omega]
    exact add_right_cancel (by rw [h]; simp only [← Multiset.singleton_add]; abel)
  have hfy' : fullCycleType (permSum y y₂ * swap i₁ i₂) = w ::ₘ (w' + w₂) ::ₘ (br + b₂_rem) := by
    have h := fullCycleType_mul_swap (permSum y y₂) hny
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hoe₁_y, hou₂, hfy, hfy₂] at h
    have hpair : ({w', w₂} : Multiset ℕ) = {w'} + {w₂} := rfl
    rw [hpair] at h
    exact add_right_cancel (by rw [h]; simp only [← Multiset.singleton_add]; abel)
  have hny_u1 : ¬ (permSum y y₂).SameCycle i₁ u' := fun h =>
    hny_u (he₁_y.trans ((permSum_sameCycle_inl y y₂ e₁ u).mp h)).symm
  have hny_u2 : ¬ (permSum y y₂).SameCycle i₂ u' := fun h =>
    permSum_not_sameCycle_lr y y₂ u u₂ h.symm
  exact ⟨permSum x x₂ * swap j₁ j₂, permSum y y₂ * swap i₁ i₂, permSum z z₂, u',
    permSum_glue_alg hxyz hxyz₂ e₁ u₂, permSum_glue_transitive hxyz hxyz₂ htr htr₂ e₁ u₂,
    hfx', hfy', by rw [permSum_fullCycleType, hfz, hfz₂],
    by rw [oL_mul_swap_other (permSum y y₂) hny_u1 hny_u2, permSum_oL_inl, hyu],
    by rw [permSum_oL_inl, hzu]⟩

/-- Concrete genus-1 torus `T4 = ({4}, {4}, {2, 2})`. -/
private lemma torus_T4_data :
    ∃ (x y z : Perm (Fin 4)) (u : Fin 4),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = {4} ∧ fullCycleType y = 4 ::ₘ 0 ∧ fullCycleType z = {2, 2} ∧ oL y u = 4 := by
  let x : Perm (Fin 4) := formPermProd [[0, 1, 2, 3]]
  let y : Perm (Fin 4) := formPermProd [[0, 1, 2, 3]]
  let z : Perm (Fin 4) := formPermProd [[0, 2], [1, 3]]
  have hfx : fullCycleType x = {4} := by
    have hc := cycleType_formPermProd ([[0, 1, 2, 3]] : List (List (Fin 4))) (by decide) (by decide) (by decide)
    simp only [fullCycleType, x, hc]; decide
  refine ⟨x, y, z, 0, Equiv.ext (fun v => by fin_cases v <;> decide),
    transitive_of_single_cycle_pow (fun k => by fin_cases k <;> decide),
    hfx, hfx, ?_, oL_eq_of_fullCycleType_singleton hfx 0⟩
  have hc := cycleType_formPermProd ([[0, 2], [1, 3]] : List (List (Fin 4))) (by decide) (by decide) (by decide)
  simp only [fullCycleType, z, hc]; decide

/-- Concrete genus-1 torus `T6 = ({6}, {4, 2}, {2, 2, 2})`. -/
private lemma torus_T6_data :
    ∃ (x y z : Perm (Fin 6)) (u : Fin 6),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = {6} ∧ fullCycleType y = 2 ::ₘ {4} ∧ fullCycleType z = {2, 2, 2} ∧ oL y u = 2 := by
  let x : Perm (Fin 6) := formPermProd [[0, 1, 2, 3, 4, 5]]
  let y : Perm (Fin 6) := formPermProd [[0, 3], [1, 2, 4, 5]]
  let z : Perm (Fin 6) := formPermProd [[0, 4], [1, 3], [2, 5]]
  refine ⟨x, y, z, 0, Equiv.ext (fun v => by fin_cases v <;> decide),
    transitive_of_single_cycle_pow (fun k => by fin_cases k <;> decide),
    ?_, ?_, ?_, oL_eq_two_of_involution (by decide) (by decide)⟩
  · have hc := cycleType_formPermProd ([[0, 1, 2, 3, 4, 5]] : List (List (Fin 6))) (by decide) (by decide) (by decide)
    simp only [fullCycleType, x, hc]; decide
  · have hc := cycleType_formPermProd ([[0, 3], [1, 2, 4, 5]] : List (List (Fin 6))) (by decide) (by decide) (by decide)
    simp only [fullCycleType, y, hc]; decide
  · have hc := cycleType_formPermProd ([[0, 4], [1, 3], [2, 5]] : List (List (Fin 6))) (by decide) (by decide) (by decide)
    simp only [fullCycleType, z, hc]; decide

/-- Concrete genus-1 torus `T8 = ({8}, {3, 3, 2}, {2, 2, 2, 2})`. -/
private lemma torus_T8_data :
    ∃ (x y z : Perm (Fin 8)) (u : Fin 8),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = {8} ∧ fullCycleType y = 2 ::ₘ {3, 3} ∧ fullCycleType z = {2, 2, 2, 2} ∧ oL y u = 2 := by
  let x : Perm (Fin 8) := formPermProd [[0, 1, 2, 3, 4, 5, 6, 7]]
  let y : Perm (Fin 8) := formPermProd [[0, 3, 5], [1, 4, 7], [2, 6]]
  let z : Perm (Fin 8) := formPermProd [[0, 4], [1, 5], [2, 7], [3, 6]]
  refine ⟨x, y, z, 2, Equiv.ext (fun v => by fin_cases v <;> decide),
    transitive_of_single_cycle_pow (fun k => by fin_cases k <;> decide),
    ?_, ?_, ?_, oL_eq_two_of_involution (by decide) (by decide)⟩
  · have hc := cycleType_formPermProd ([[0, 1, 2, 3, 4, 5, 6, 7]] : List (List (Fin 8))) (by decide) (by decide) (by decide)
    simp only [fullCycleType, x, hc]; decide
  · have hc := cycleType_formPermProd ([[0, 3, 5], [1, 4, 7], [2, 6]] : List (List (Fin 8))) (by decide) (by decide) (by decide)
    simp only [fullCycleType, y, hc]; decide
  · have hc := cycleType_formPermProd ([[0, 4], [1, 5], [2, 7], [3, 6]] : List (List (Fin 8))) (by decide) (by decide) (by decide)
    simp only [fullCycleType, z, hc]; decide

/-- Explicit genus-1 base map `T5 = ({5}, {2, 3}, {3, 2})` with marked edge `(2, 3)`. -/
private lemma hasR1Edge_T5_23 : HasR1Edge 5 5 {2, 3} {3, 2} 2 3 := by
  let x : Perm (Fin 5) := formPermProd [[0, 1, 2, 3, 4]]
  let y : Perm (Fin 5) := formPermProd [[0, 2], [1, 3, 4]]
  let z : Perm (Fin 5) := formPermProd [[0, 3], [1, 2, 4]]
  have hxyz : x * y * z = 1 := Equiv.ext (fun v => by fin_cases v <;> decide)
  have htr : Transitive x y z := transitive_of_single_cycle_pow (fun k => by fin_cases k <;> decide)
  have hfx : fullCycleType x = 5 ::ₘ Multiset.replicate (5 - 5) 1 := by
    have hc := cycleType_formPermProd ([[0, 1, 2, 3, 4]] : List (List (Fin 5))) (by decide) (by decide) (by decide)
    simp only [fullCycleType, x, hc]; decide
  have hfy : fullCycleType y = {2, 3} := by
    have hc := cycleType_formPermProd ([[0, 2], [1, 3, 4]] : List (List (Fin 5))) (by decide) (by decide) (by decide)
    simp only [fullCycleType, y, hc]; decide
  have hfz : fullCycleType z = {3, 2} := by
    have hc := cycleType_formPermProd ([[0, 3], [1, 2, 4]] : List (List (Fin 5))) (by decide) (by decide) (by decide)
    simp only [fullCycleType, z, hc]; decide
  have hy2 : oL y 2 = 2 := oL_eq_two_of_involution (by decide) (by decide)
  have hz2 : oL z 2 = 3 := by
    have hmem : oL z 2 ∈ ({3, 2} : Multiset ℕ) := hfz ▸ oL_mem_fullCycleType z 2
    have hne2 : oL z 2 ≠ 2 := by
      intro h2
      have hsub : ({2, z 2} : Finset (Fin 5)) ⊆ orbSet z 2 := by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with hv | hv
        · rw [hv]; exact self_mem_orbSet z 2
        · rw [hv]; exact mem_orbSet.mpr ⟨1, by simp⟩
      have hne : (2 : Fin 5) ≠ z 2 := by decide
      have heq : ({2, z 2} : Finset (Fin 5)) = orbSet z 2 :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne]; exact le_of_eq h2)
      have hz22 : z (z 2) ∈ ({2, z 2} : Finset (Fin 5)) := by
        rw [heq]; exact mem_orbSet.mpr ⟨2, by simp [pow_two]⟩
      have hne_a : z (z 2) ≠ 2 := by decide
      have hne_b : z (z 2) ≠ z 2 := by decide
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz22
      exact hz22.elim hne_a hne_b
    simp at hmem; omega
  exact ⟨x, y, z, 2, hxyz, htr, hfx, hfy, hfz, hy2, hz2⟩

/-- Explicit genus-1 base map `T6_33 = ({6}, {2, 2, 2}, {3, 3})` with marked edge `(2, 3)`. -/
private lemma hasR1Edge_T6_33 : HasR1Edge 6 6 {2, 2, 2} {3, 3} 2 3 := by
  let x : Perm (Fin 6) := formPermProd [[0, 1, 2, 3, 4, 5]]
  let y : Perm (Fin 6) := formPermProd [[0, 3], [1, 4], [2, 5]]
  let z : Perm (Fin 6) := formPermProd [[0, 2, 4], [1, 3, 5]]
  have hxyz : x * y * z = 1 := Equiv.ext (fun v => by fin_cases v <;> decide)
  have htr : Transitive x y z := transitive_of_single_cycle_pow (fun k => by fin_cases k <;> decide)
  have hfx : fullCycleType x = 6 ::ₘ Multiset.replicate (6 - 6) 1 := by
    have hc := cycleType_formPermProd ([[0, 1, 2, 3, 4, 5]] : List (List (Fin 6))) (by decide) (by decide) (by decide)
    simp only [fullCycleType, x, hc]; decide
  have hfy : fullCycleType y = {2, 2, 2} := by
    have hc := cycleType_formPermProd ([[0, 3], [1, 4], [2, 5]] : List (List (Fin 6))) (by decide) (by decide) (by decide)
    simp only [fullCycleType, y, hc]; decide
  have hfz : fullCycleType z = {3, 3} := by
    have hc := cycleType_formPermProd ([[0, 2, 4], [1, 3, 5]] : List (List (Fin 6))) (by decide) (by decide) (by decide)
    simp only [fullCycleType, z, hc]; decide
  have hy0 : oL y 0 = 2 := oL_eq_two_of_involution (by decide) (by decide)
  have hz0 : oL z 0 = 3 := by
    have hmem : oL z 0 ∈ ({3, 3} : Multiset ℕ) := hfz ▸ oL_mem_fullCycleType z 0
    simp at hmem; omega
  exact ⟨x, y, z, 0, hxyz, htr, hfx, hfy, hfz, hy0, hz0⟩

/-- `lift_opB` on `HasR1`, creating a marked `(1, v + 1)` edge at dart `0`. -/
private lemma hasR1_lift_opB {d f v : ℕ} {b cr : Multiset ℕ}
    (hf1 : 1 ≤ f) (hfd : f ≤ d) (hr : HasR1 d f b (v ::ₘ cr)) :
    HasR1Edge (d + 1) (f + 1) (1 ::ₘ b) ((v + 1) ::ₘ cr) 1 (v + 1) := by
  rcases hr with ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfx ▸ Multiset.mem_cons_self f _) with ⟨g, hg⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfz ▸ Multiset.mem_cons_self v cr) with ⟨u₀, hu₀⟩
  rcases exists_face_dart_z_gen hxyz htr hf1 hfx hg u₀ with ⟨e, hez, hex⟩
  have hoe_z : oL z e = v := (oL_of_sameCycle hez).symm.trans hu₀
  have hoe_x : oL x (y e) = f := (oL_of_sameCycle hex).symm.trans hg
  rcases lift_opB hxyz htr e with ⟨hxyz', htr', hfx', hfy', hfz', hoLy0, hoLz0, _, _, _, _⟩
  have hfx_eq : fullCycleType (ext0 x * swap (y e).succ 0) =
      (f + 1) ::ₘ Multiset.replicate (d + 1 - (f + 1)) 1 := by
    rw [hoe_x, hfx] at hfx'; rw [show d + 1 - (f + 1) = d - f by omega]
    exact add_right_cancel (by rw [hfx']; simp only [← Multiset.singleton_add]; abel)
  have hfy_eq : fullCycleType (ext0 y) = 1 ::ₘ b := by rw [hfy', hfy, multiset_add_singleton]
  have hfz_eq : fullCycleType (swap e.succ 0 * ext0 z) = (v + 1) ::ₘ cr := by
    rw [hoe_z, hfz] at hfz'
    exact add_right_cancel (by rw [hfz']; simp only [← Multiset.singleton_add]; abel)
  exact ⟨_, _, _, 0, hxyz', htr', hfx_eq, hfy_eq, hfz_eq, hoLy0, by rw [hoLz0, hoe_z]⟩

/-- `lift_opB` on `HasR1Edge`, adding `1` to `b` and `+1` to a disjoint `v' ∈ cr`, preserving `(w, v)`. -/
private lemma hasR1Edge_lift_opB_preserve {d f w v v' : ℕ} {br cr : Multiset ℕ}
    (hf1 : 1 ≤ f) (hfd : f ≤ d) (hr : HasR1Edge d f (w ::ₘ br) (v ::ₘ v' ::ₘ cr) w v) :
    HasR1Edge (d + 1) (f + 1) (w ::ₘ 1 ::ₘ br) (v ::ₘ (v' + 1) ::ₘ cr) w v := by
  rcases hr with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfx ▸ Multiset.mem_cons_self f _) with ⟨g, hg⟩
  rcases exists_other_elem_of_fullCycleType z u (by rw [hzu, hfz]) with ⟨u₀, hnz_u, hu₀⟩
  rcases exists_face_dart_z_gen hxyz htr hf1 hfx hg u₀ with ⟨e, hez, hex⟩
  have hoe_z : oL z e = v' := (oL_of_sameCycle hez).symm.trans hu₀
  have hoe_x : oL x (y e) = f := (oL_of_sameCycle hex).symm.trans hg
  have hnz_eu : ¬ z.SameCycle e u := fun h => hnz_u (hez.trans h).symm
  rcases lift_opB hxyz htr e with ⟨hxyz', htr', hfx', hfy', hfz', _, _, _, hz_other, _, hy_succ⟩
  have hfx_eq : fullCycleType (ext0 x * swap (y e).succ 0) =
      (f + 1) ::ₘ Multiset.replicate (d + 1 - (f + 1)) 1 := by
    rw [hoe_x, hfx] at hfx'; rw [show d + 1 - (f + 1) = d - f by omega]
    exact add_right_cancel (by rw [hfx']; simp only [← Multiset.singleton_add]; abel)
  have hfy_eq : fullCycleType (ext0 y) = w ::ₘ 1 ::ₘ br := by
    rw [hfy', hfy, multiset_add_singleton, Multiset.cons_swap]
  have hfz_eq : fullCycleType (swap e.succ 0 * ext0 z) = v ::ₘ (v' + 1) ::ₘ cr := by
    rw [hoe_z, hfz] at hfz'
    exact add_right_cancel (by rw [hfz']; simp only [← Multiset.singleton_add]; abel)
  exact ⟨_, _, _, u.succ, hxyz', htr', hfx_eq, hfy_eq, hfz_eq,
    (hy_succ u).1.trans hyu, (hz_other u hnz_eu).1.trans hzu⟩

/-- Composite `lift_opA ∘ lift_opW` on `HasR1`: adds `+2` to `d` and `w`, `+1` to `f`, and `2` to `c`. -/
private lemma hasR1_lift_opWA {d f w : ℕ} {br c : Multiset ℕ}
    (hf1 : 1 ≤ f) (hfd : f ≤ d) (hr : HasR1 d f (w ::ₘ br) c) :
    HasR1 (d + 2) (f + 1) ((w + 2) ::ₘ br) (2 ::ₘ c) := by
  have h1 := hasR1Edge_symm (hasR1_lift_opB hf1 hfd (hasR1_symm hr))
  have h2 := hasR1Edge_lift_opA_iter 1 (by omega) h1
  rcases h2 with ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
  exact ⟨x, y, z, hxyz, htr, hfx, by simpa [add_assoc] using hfy, by simpa using hfz⟩

/-- Composite `lift_opA ∘ lift_opW` preserving a disjoint marked edge `(w, v)`. -/
private lemma hasR1Edge_lift_opWA_preserve {d f w v w' : ℕ} {br cr : Multiset ℕ}
    (hf1 : 1 ≤ f) (hfd : f ≤ d) (hr : HasR1Edge d f (w ::ₘ w' ::ₘ br) (v ::ₘ cr) w v) :
    HasR1Edge (d + 2) (f + 1) (w ::ₘ (w' + 2) ::ₘ br) (v ::ₘ 2 ::ₘ cr) w v := by
  rcases hr with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfx ▸ Multiset.mem_cons_self f _) with ⟨g, hg⟩
  rcases exists_other_elem_of_fullCycleType y u (by rw [hyu, hfy]) with ⟨u₀, hny_u, hu₀⟩
  rcases exists_face_dart_y_gen hxyz htr hf1 hfx hg u₀ with ⟨e, hey, hex⟩
  have hoe_y : oL y e = w' := (oL_of_sameCycle hey).symm.trans hu₀
  have hoe_x : oL x (y e) = f := (oL_of_sameCycle hex).symm.trans hg
  have hny_eu : ¬ y.SameCycle e u := fun h => hny_u (hey.trans h).symm
  rcases lift_opW hxyz htr e with
    ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hy1_0, hz1_0, hy1_sc0, hy1_other, _, hz1_succ⟩
  set x₁ := ext0 x * swap (y e).succ (0 : Fin (d + 1))
  set y₁ := ext0 y * swap e.succ (0 : Fin (d + 1))
  set z₁ := ext0 z
  have hfx₁_eq : fullCycleType x₁ = (f + 1) ::ₘ Multiset.replicate (d + 1 - (f + 1)) 1 := by
    rw [hoe_x, hfx] at hfx₁; rw [show d + 1 - (f + 1) = d - f by omega]
    exact add_right_cancel (by rw [hfx₁]; simp only [← Multiset.singleton_add]; abel)
  have hfy₁_eq : fullCycleType y₁ = w ::ₘ (w' + 1) ::ₘ br := by
    rw [hoe_y, hfy] at hfy₁
    exact add_right_cancel (by rw [hfy₁]; simp only [← Multiset.singleton_add]; abel)
  have hfz₁_eq : fullCycleType z₁ = 1 ::ₘ v ::ₘ cr := by rw [hfz₁, hfz, multiset_add_singleton]
  have hny1 : ¬ y₁.SameCycle 0 u.succ := fun h => (hy1_other u hny_eu).2 (hy1_sc0.trans h)
  have hnz1 : ¬ z₁.SameCycle 0 u.succ := fun h => ext0_not_sameCycle_zero z u h.symm
  rcases lift_opA hxyz₁ htr₁ 0 with
    ⟨hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hy2_other, _, hz2_other, _⟩
  have hfx₂_eq : fullCycleType (swap (0 : Fin (d + 1)).succ 0 * ext0 x₁ * swap (0 : Fin (d + 1)).succ 0) =
      (f + 1) ::ₘ Multiset.replicate (d + 2 - (f + 1)) 1 := by
    rw [hfx₂, hfx₁_eq, Multiset.cons_add]
    have hrep : Multiset.replicate (d + 1 - (f + 1)) 1 + {1} = Multiset.replicate (d + 2 - (f + 1)) 1 := by
      rw [add_comm, Multiset.singleton_add, ← Multiset.replicate_succ]; congr 1; omega
    rw [hrep]
  have hfy₂_eq : fullCycleType (swap (0 : Fin (d + 1)).succ 0 * ext0 y₁) = w ::ₘ (w' + 2) ::ₘ br := by
    rw [hy1_0, hoe_y, hfy₁_eq] at hfy₂
    exact add_right_cancel (by rw [hfy₂, show w' + 1 + 1 = w' + 2 by omega]; simp only [← Multiset.singleton_add]; abel)
  have hfz₂_eq : fullCycleType (ext0 z₁ * swap (0 : Fin (d + 1)).succ 0) = v ::ₘ 2 ::ₘ cr := by
    rw [hz1_0, hfz₁_eq] at hfz₂
    exact add_right_cancel (by rw [hfz₂]; simp only [← Multiset.singleton_add]; abel)
  exact ⟨_, _, _, u.succ.succ, hxyz₂, htr₂, hfx₂_eq, hfy₂_eq, hfz₂_eq,
    (hy2_other u.succ hny1).1.trans ((hy1_other u hny_eu).1.trans hyu),
    (hz2_other u.succ hnz1).1.trans ((hz1_succ u).1.trans hzu)⟩

/-- Construct a marked `(2, v)` edge for `v ≥ 4` from `HasR1 d f br (1 ::ₘ (v - 3) ::ₘ cr)` via
    two `lift_opB` steps and `raise_genus_merge_yz`. -/
private lemma hasR1Edge_w2_ge4 {d f v : ℕ} {br cr : Multiset ℕ}
    (hf1 : 1 ≤ f) (hfd : f ≤ d) (hv4 : 4 ≤ v)
    (hr : HasR1 d f br (1 ::ₘ (v - 3) ::ₘ cr)) :
    HasR1Edge (d + 2) (f + 2) (2 ::ₘ br) (v ::ₘ cr) 2 v := by
  rcases hr with ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfx ▸ Multiset.mem_cons_self f _) with ⟨g, hg⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfz ▸ Multiset.mem_cons_self 1 _) with ⟨u₁, hu₁⟩
  rcases exists_face_dart_z_gen hxyz htr hf1 hfx hg u₁ with ⟨e₁, he₁_z, he₁_x⟩
  have hoe₁_z : oL z e₁ = 1 := (oL_of_sameCycle he₁_z).symm.trans hu₁
  have hoe₁_x : oL x (y e₁) = f := (oL_of_sameCycle he₁_x).symm.trans hg
  rcases lift_opB hxyz htr e₁ with
    ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hy1_0, hz1_0, _, _, _, _⟩
  set x₁ := ext0 x * swap (y e₁).succ (0 : Fin (d + 1))
  set y₁ := ext0 y
  set z₁ := swap e₁.succ (0 : Fin (d + 1)) * ext0 z
  have hfx₁_eq : fullCycleType x₁ = (f + 1) ::ₘ Multiset.replicate (d + 1 - (f + 1)) 1 := by
    rw [hoe₁_x, hfx] at hfx₁; rw [show d + 1 - (f + 1) = d - f by omega]
    exact add_right_cancel (by rw [hfx₁]; simp only [← Multiset.singleton_add]; abel)
  have hfy₁_eq : fullCycleType y₁ = 1 ::ₘ br := by rw [hfy₁, hfy, multiset_add_singleton]
  have hfz₁_eq : fullCycleType z₁ = 2 ::ₘ (v - 3) ::ₘ cr := by
    rw [hoe₁_z, hfz] at hfz₁
    exact add_right_cancel (by rw [hfz₁]; simp only [← Multiset.singleton_add]; abel)
  have hz1_0_eq : oL z₁ 0 = 2 := by rw [hz1_0, hoe₁_z]
  rcases exists_mem_oL_of_mem_fullCycleType (hfx₁_eq ▸ Multiset.mem_cons_self (f + 1) _) with ⟨g₁, hg₁⟩
  rcases exists_other_elem_of_fullCycleType z₁ 0 (by rw [hz1_0_eq, hfz₁_eq]) with ⟨u₂, hnz₁_0, hu₂⟩
  rcases exists_face_dart_z_gen hxyz₁ htr₁ (by omega) hfx₁_eq hg₁ u₂ with ⟨e₂, he₂_z, he₂_x⟩
  have hoe₂_z : oL z₁ e₂ = v - 3 := (oL_of_sameCycle he₂_z).symm.trans hu₂
  have hoe₂_x : oL x₁ (y₁ e₂) = f + 1 := (oL_of_sameCycle he₂_x).symm.trans hg₁
  have hnz₁_e20 : ¬ z₁.SameCycle e₂ 0 := fun h => hnz₁_0 (he₂_z.trans h).symm
  rcases lift_opB hxyz₁ htr₁ e₂ with
    ⟨hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hy2_0, hz2_0, hz2_sc0, hz2_other, _, hy2_succ⟩
  set x₂ := ext0 x₁ * swap (y₁ e₂).succ (0 : Fin (d + 2))
  set y₂ := ext0 y₁
  set z₂ := swap e₂.succ (0 : Fin (d + 2)) * ext0 z₁
  have hfx₂_eq : fullCycleType x₂ = (f + 2) ::ₘ Multiset.replicate (d + 2 - (f + 2)) 1 := by
    rw [hoe₂_x, hfx₁_eq] at hfx₂; rw [show d + 2 - (f + 2) = d + 1 - (f + 1) by omega]
    exact add_right_cancel (by rw [hfx₂]; simp only [← Multiset.singleton_add]; abel)
  have hfy₂_eq : fullCycleType y₂ = 1 ::ₘ 1 ::ₘ br := by rw [hfy₂, hfy₁_eq, multiset_add_singleton]
  have hfz₂_eq : fullCycleType z₂ = 2 ::ₘ (v - 2) ::ₘ cr := by
    rw [hoe₂_z, hfz₁_eq] at hfz₂
    exact add_right_cancel (by rw [hfz₂, show v - 3 + 1 = v - 2 by omega]; simp only [← Multiset.singleton_add]; abel)
  set p₁ : Fin (d + 2) := (0 : Fin (d + 1)).succ
  set p₂ : Fin (d + 2) := 0
  have hny₂ : ¬ y₂.SameCycle p₁ p₂ := ext0_not_sameCycle_zero y₁ 0
  have hz₂_p₁ := hz2_other 0 hnz₁_e20
  have hnz₂ : ¬ z₂.SameCycle p₁ p₂ := fun hsc => hz₂_p₁.2 (hz2_sc0.trans hsc.symm)
  have hoLy₂_p₁ : oL y₂ p₁ = 1 := by rw [(hy2_succ 0).1, hy1_0]
  have hoLz₂_p₁ : oL z₂ p₁ = 2 := by rw [hz₂_p₁.1, hz1_0_eq]
  have hoLz₂_p₂ : oL z₂ p₂ = v - 2 := by rw [hz2_0, hoe₂_z]; omega
  rcases raise_genus_merge_yz hxyz₂ htr₂ hny₂ hnz₂ with ⟨hxyz₃, htr₃, hfy₃, hfz₃⟩
  have hfy₃_eq : fullCycleType (y₂ * swap p₁ p₂) = 2 ::ₘ br := by
    rw [hoLy₂_p₁, hy2_0, hfy₂_eq] at hfy₃
    have hpair : ({1, 1} : Multiset ℕ) = {1} + {1} := rfl
    rw [hpair] at hfy₃
    exact add_right_cancel (by rw [hfy₃]; simp only [← Multiset.singleton_add]; abel)
  have hfz₃_eq : fullCycleType (swap p₁ p₂ * z₂) = v ::ₘ cr := by
    rw [hoLz₂_p₁, hoLz₂_p₂, hfz₂_eq] at hfz₃
    have hpair : ({2, v - 2} : Multiset ℕ) = {2} + {v - 2} := rfl
    rw [hpair] at hfz₃
    exact add_right_cancel (by rw [hfz₃, show 2 + (v - 2) = v by omega]; simp only [← Multiset.singleton_add]; abel)
  have hoLy₃_0 : oL (y₂ * swap p₁ p₂) p₂ = 2 := by
    have hsc := (sameCycle_mul_swap y₂ hny₂ p₂).mpr (Or.inr (SameCycle.refl _ p₂))
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left y₂ hny₂, hoLy₂_p₁, hy2_0]
  have hoLz₃_0 : oL (swap p₁ p₂ * z₂) p₂ = v := by
    have hsc := (sameCycle_swap_mul z₂ hnz₂ p₂).mpr (Or.inr (SameCycle.refl _ p₂))
    rw [← oL_of_sameCycle hsc, oL_swap_mul_left z₂ hnz₂, hoLz₂_p₁, hoLz₂_p₂]; omega
  exact ⟨x₂, y₂ * swap p₁ p₂, swap p₁ p₂ * z₂, p₂, hxyz₃, htr₃, hfx₂_eq, hfy₃_eq, hfz₃_eq,
    hoLy₃_0, hoLz₃_0⟩

/-- Cardinality and sum decomposition for a multiset supported on `{1, 2, 3, 4}`. -/
private lemma multiset_card_sum_1234_u {b : Multiset ℕ}
    (hbpos : ∀ x ∈ b, 1 ≤ x) (hb_le4 : ∀ x ∈ b, x ≤ 4) :
    b.card = b.count 1 + b.count 2 + b.count 3 + b.count 4 ∧
    b.sum = b.count 1 + 2 * b.count 2 + 3 * b.count 3 + 4 * b.count 4 := by
  have hpart := (Multiset.filter_add_not (2 ≤ ·) b).symm
  have hlt : b.filter (fun x => ¬ 2 ≤ x) = Multiset.replicate (b.count 1) 1 := by
    ext x; rw [Multiset.count_filter, Multiset.count_replicate]
    by_cases hx1 : x = 1
    · subst hx1; simp
    · simp only [if_neg (Ne.symm hx1)]
      split_ifs with hx2
      · rfl
      · exact Multiset.count_eq_zero.mpr (fun hm => by have := hbpos x hm; omega)
  rcases multiset_card_sum_234
      (fun x hx => (Multiset.mem_filter.mp hx).2)
      (fun x hx => hb_le4 x (Multiset.mem_filter.mp hx).1) with ⟨hge_c, hge_s⟩
  have hcnt_f : ∀ v, 2 ≤ v → (b.filter (2 ≤ ·)).count v = b.count v := fun v hv => by
    rw [Multiset.count_filter]; simp [hv]
  rw [hcnt_f 2 (by decide), hcnt_f 3 (by decide), hcnt_f 4 (by decide)] at hge_c hge_s
  have hc_eq := congrArg Multiset.card hpart
  have hs_eq := congrArg Multiset.sum hpart
  rw [hlt] at hc_eq hs_eq
  simp only [Multiset.card_add, Multiset.card_replicate, Multiset.sum_add,
    Multiset.sum_replicate, smul_eq_mul, mul_one] at hc_eq hs_eq
  rw [hge_c] at hc_eq; rw [hge_s] at hs_eq
  exact ⟨by omega, by omega⟩

/-- Star case (`|b| = 1`) of universal `HasR1` for all `h ≥ 0`, `1 ≤ f ≤ d`. -/
private lemma hasR1_star_left (h : ℕ) :
    ∀ {d f : ℕ} {c : Multiset ℕ},
    1 ≤ f → f ≤ d → c ≠ 0 → (∀ y ∈ c, 1 ≤ y) → c.sum = d →
    1 + c.card + 2 * h = f + 1 → HasR1 d f {d} c := by
  induction h with
  | zero =>
    intro d f c hf1 hfd hc0 hcpos hcsum hrh
    have hg_le : ({d} + c).gcd * c.card ≤ d := by
      have hge : ∀ y ∈ c, ({d} + c).gcd ≤ y := fun y hy =>
        dvd_le_of_pos (hcpos y hy) (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hy)))
      have := multiset_sum_ge_mul_card hge
      rw [hcsum, mul_comm] at this; exact this
    have hmt := universal_multiTree (({d} : Multiset ℕ).card + c.card) rfl (by simp) hc0
      (by intro x hx; rw [Multiset.mem_singleton.mp hx]; omega) hcpos (by simp) hcsum
      (by simp only [Multiset.card_singleton]; simpa [show 1 + c.card - 1 = c.card by omega] using hg_le)
    exact hasR1_cast rfl (by simp only [Multiset.card_singleton]; omega) (hasR1_of_multiTree hmt)
  | succ h ih =>
    intro d f c hf1 hfd hc0 hcpos hcsum hrh
    by_cases hge3 : ∃ v ∈ c, 3 ≤ v
    · rcases hge3 with ⟨v, hv_mem, hv3⟩
      obtain ⟨cr, rfl⟩ := Multiset.exists_cons_of_mem hv_mem
      have hc'pos : ∀ y ∈ (v - 2) ::ₘ cr, 1 ≤ y := fun y hy => by
        rcases Multiset.mem_cons.mp hy with rfl | hy'; · omega
        · exact hcpos y (Multiset.mem_cons_of_mem hy')
      have hc'sum : ((v - 2) ::ₘ cr).sum = d - 2 := by
        rw [Multiset.sum_cons] at hcsum ⊢; omega
      have hprev := ih (d := d - 2) (f := f - 2) (c := (v - 2) ::ₘ cr)
        (by rw [Multiset.card_cons] at hrh; omega) (by omega) (by simp) hc'pos hc'sum
        (by rw [Multiset.card_cons] at hrh ⊢; omega)
      have hl := hasR1_lift_handle_2_gen (d := d - 2) (f := f - 2) (w := d - 2) (v := v - 2) (b_rem := 0) (c_rem := cr)
        (by rw [Multiset.card_cons] at hrh; omega) (by omega) hprev
      rcases hl with ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
      have hd2 : d - 2 + 2 = d := by rw [Multiset.sum_cons] at hcsum; omega
      have hf2 : f - 2 + 2 = f := by rw [Multiset.card_cons] at hrh; omega
      have hv2 : v - 2 + 2 = v := by omega
      exact hasR1_cast hd2 hf2 ⟨x, y, z, hxyz, htr, hfx, by simpa [hd2] using hfy, by simpa [hv2] using hfz⟩
    · push Not at hge3
      have hcle2 : ∀ y ∈ c, y ≤ 2 := fun y hy => by have := hge3 y hy; omega
      have hcs := multiset_card_sum_12 hcpos hcle2
      have hk2 : 2 ≤ c.count 2 := by clear * - hcs hcsum hfd hrh; omega
      rcases multiset_sub_replicate (m := c) (v := 2) (k := 2) hk2 with ⟨c', hc'_eq⟩
      have hc'_card : c'.card + 2 = c.card := by
        have := congrArg Multiset.card hc'_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
      have hc'_sum : c'.sum + 4 = d := by
        have := congrArg Multiset.sum hc'_eq; rw [hcsum] at this
        simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
      by_cases hc'0 : c' = 0
      · subst hc'0
        have hd4 : d = 4 := by simpa using hc'_sum.symm
        have hf4 : f = 4 := by
          have : c.card = 2 := by simpa using hc'_card.symm
          clear * - hfd hrh hd4 this; omega
        rcases torus_T4_data with ⟨x₂, y₂, z₂, _, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, _⟩
        have hrep : c = {2, 2} := by simpa using hc'_eq
        exact hasR1_cast hd4.symm hf4.symm ⟨x₂, y₂, z₂, hxyz₂, htr₂, by simpa using hfx₂,
          by simpa [hd4] using hfy₂, hrep ▸ hfz₂⟩
      · have hc'pos : ∀ y ∈ c', 1 ≤ y := fun y hy => hcpos y (hc'_eq ▸ Multiset.mem_add.mpr (Or.inr hy))
        have hc'c1 : 1 ≤ c'.card := Multiset.card_pos.mpr hc'0
        have hprev := ih (d := d - 4) (f := f - 4) (c := c')
          (by clear * - hrh hc'_card hc'c1; omega) (by clear * - hfd hrh hc'_card hc'c1 hc'_sum; omega)
          hc'0 hc'pos (by omega) (by clear * - hrh hc'_card; omega)
        rcases torus_T4_data with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hou₂⟩
        have hgl := hasR1_glue_torus_gen (d := d - 4) (f := f - 4) (w := d - 4) (b_rem := 0)
          (by clear * - hrh hc'_card hc'c1; omega)
          (by clear * - hfd hrh hc'_card hc'c1 hc'_sum; omega) hprev
          u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
        have hd4 : d - 4 + 4 = d := by omega
        have hf4 : f - 4 + 4 = f := by clear * - hrh hc'_card hc'c1; omega
        have hrep2 : Multiset.replicate 2 2 = ({2, 2} : Multiset ℕ) := rfl
        have hres := hasR1_cast hd4 hf4 hgl
        rw [hd4, add_zero, add_comm c', ← hrep2, ← hc'_eq] at hres
        exact hres

/-- Helper: genus-1 `HasR1` when `c ⊆ {1, 2}` and `d` is arbitrary (`s ≥ 0`, any `gcd`). -/
private lemma hasR1_h1_c_le2 :
    ∀ (d : ℕ) {f : ℕ} {b c : Multiset ℕ},
    2 ≤ f → f ≤ d → 1 ≤ b.card → 1 ≤ c.card →
    (∀ x ∈ b, 1 ≤ x) → (∀ y ∈ c, 1 ≤ y ∧ y ≤ 2) →
    b.sum = d → c.sum = d →
    b.card + c.card + 2 = f + 1 → HasR1 d f b c := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro f b c hf2 hfd hb1 hc1 hbpos hc12 hbsum hcsum hrh
    by_cases hbc1 : b.card = 1 ∨ c.card = 1
    · rcases hbc1 with hb_eq1 | hc_eq1
      · rcases Multiset.card_eq_one.mp hb_eq1 with ⟨w, rfl⟩
        have hwd : w = d := by simpa using hbsum
        subst hwd
        exact hasR1_star_left 1 (by omega) hfd (Multiset.card_pos.mp (by omega))
          (fun y hy => (hc12 y hy).1) hcsum (by simpa using hrh)
      · rcases Multiset.card_eq_one.mp hc_eq1 with ⟨v, rfl⟩
        have hvd : v = d := by simpa using hcsum
        subst hvd
        exact hasR1_symm (hasR1_star_left 1 (by omega) hfd (Multiset.card_pos.mp (by omega))
          hbpos hbsum (by simpa [add_comm] using hrh))
    · have hb2 : 2 ≤ b.card := by omega
      have hc2 : 2 ≤ c.card := by omega
      have hcs := multiset_card_sum_12 (fun y hy => (hc12 y hy).1) (fun y hy => (hc12 y hy).2)
      have hk_eq : c.count 2 = b.card + (d - f) + 1 := by clear * - hcs hcsum hfd hrh; omega
      -- Check if there is an odd element in b + c
      by_cases hodd : ∃ u ∈ b + c, Odd u
      · -- Case 1: max(b) >= 5 -> T4
        by_cases h5 : ∃ w ∈ b, 5 ≤ w
        · rcases h5 with ⟨w, hw_mem, hw5⟩
          obtain ⟨br, rfl⟩ := Multiset.exists_cons_of_mem hw_mem
          have hk3 : 3 ≤ c.count 2 := by clear * - hk_eq hb2; omega
          rcases multiset_sub_replicate (m := c) (v := 2) (k := 2) (by omega) with ⟨c', hc'_eq⟩
          have h2c' : 2 ∈ c' := Multiset.count_pos.mp (by
            have := congrArg (Multiset.count 2) hc'_eq
            simp only [Multiset.count_add, Multiset.count_replicate_self] at this; omega)
          have hodd' : ∃ u ∈ ((w - 4) ::ₘ br) + c', Odd u := by
            rcases hodd with ⟨u, hu_mem, hu_odd⟩
            rcases Multiset.mem_add.mp hu_mem with hub | huc
            · rcases Multiset.mem_cons.mp hub with huw | hub'
              · rw [huw] at hu_odd
                exact ⟨w - 4, Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)),
                  by rcases hu_odd with ⟨m, hm⟩; exact ⟨m - 2, by omega⟩⟩
              · exact ⟨u, Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem hub')), hu_odd⟩
            · rw [hc'_eq] at huc
              rcases Multiset.mem_add.mp huc with h2 | huc'
              · have := (Multiset.mem_replicate.mp h2).2; rcases hu_odd with ⟨m, hm⟩; omega
              · exact ⟨u, Multiset.mem_add.mpr (Or.inr huc'), hu_odd⟩
          have hgcd1 : (((w - 4) ::ₘ br) + c').gcd = 1 := by
            rcases hodd' with ⟨u, hu_m, hu_o⟩
            exact multiset_gcd_eq_one_of_mem_two_odd (Multiset.mem_add.mpr (Or.inr h2c')) hu_m hu_o
          have hc'_card : c'.card + 2 = c.card := by
            have := congrArg Multiset.card hc'_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
          have hc'_sum : c'.sum + 4 = d := by
            have := congrArg Multiset.sum hc'_eq; rw [hcsum] at this
            simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
          have hmt := universal_multiTree (((w - 4) ::ₘ br).card + c'.card) (d := d - 4) rfl
            (by simp) (multiset_ne_zero_of_mem h2c')
            (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbpos x (Multiset.mem_cons_of_mem hx')))
            (fun y hy => (hc12 y (hc'_eq ▸ Multiset.mem_add.mpr (Or.inr hy))).1)
            (by rw [Multiset.sum_cons] at hbsum ⊢; omega) (by omega)
            (by rw [hgcd1, one_mul, Multiset.card_cons] at *; clear * - hrh hc'_card hfd hc'_sum; omega)
          rcases torus_T4_data with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hou₂⟩
          have hr0 : HasR1 (d - 4) (f - 4) ((w - 4) ::ₘ br) c' :=
            hasR1_cast rfl (by rw [Multiset.card_cons] at hrh ⊢; clear * - hrh hc'_card; omega)
              (hasR1_of_multiTree hmt)
          have hgl := hasR1_glue_torus_gen (d := d - 4) (f := f - 4)
            (by clear * - hrh hb2 hcs hk_eq; omega)
            (by clear * - hfd hrh hb2 hcs hk_eq; omega) hr0 u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
          have hres := hasR1_cast (d' := d) (f' := f) (by omega) (by clear * - hrh hb2 hcs hk_eq; omega) hgl
          have hrep2 : Multiset.replicate 2 2 = ({2, 2} : Multiset ℕ) := rfl
          rw [show w - 4 + 4 = w by omega, add_zero, add_comm c', ← hrep2, ← hc'_eq] at hres
          exact hres
        · push Not at h5
          have hble4 : ∀ x ∈ b, x ≤ 4 := fun x hx => by have := h5 x hx; omega
          have hb_cs := multiset_card_sum_1234_u hbpos hble4
          have hbal : 2 * b.count 4 + b.count 3 = b.count 1 + 2 * (d - f) + 2 + c.count 1 := by
            clear * - hb_cs hbsum hcs hcsum hk_eq; omega
          -- Case 2: b.count 3 >= 3 -> T8
          by_cases hb3 : 3 ≤ b.count 3
          · rcases multiset_sub_replicate (m := b) (v := 3) (k := 3) hb3 with ⟨br, hbr_eq⟩
            have hk4 : 4 ≤ c.count 2 := by
              have : 3 ≤ b.card := by clear * - hb_cs hb3; omega
              clear * - hk_eq this; omega
            rcases multiset_sub_replicate (m := c) (v := 2) (k := 4) hk4 with ⟨c', hc'_eq⟩
            have hbr_card : br.card + 3 = b.card := by
              have := congrArg Multiset.card hbr_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
            have hbr_sum : br.sum + 9 = d := by
              have := congrArg Multiset.sum hbr_eq; rw [hbsum] at this
              simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
            have hc'_card : c'.card + 4 = c.card := by
              have := congrArg Multiset.card hc'_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
            have hc'_sum : c'.sum + 8 = d := by
              have := congrArg Multiset.sum hc'_eq; rw [hcsum] at this
              simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
            have hc'_ne : c' ≠ 0 := by intro h0; subst h0; simp at hc'_sum; omega
            have hc'_c1 : 1 ≤ c'.card := Multiset.card_pos.mpr hc'_ne
            have hgcd1 : ((1 ::ₘ br) + c').gcd = 1 :=
              multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self 1 br)))
            have hmt := universal_multiTree ((1 ::ₘ br).card + c'.card) (d := d - 8) rfl
              (by simp) hc'_ne
              (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbpos x (hbr_eq ▸ Multiset.mem_add.mpr (Or.inr hx'))))
              (fun y hy => (hc12 y (hc'_eq ▸ Multiset.mem_add.mpr (Or.inr hy))).1)
              (by rw [Multiset.sum_cons]; omega) (by omega)
              (by rw [hgcd1, one_mul, Multiset.card_cons]; clear * - hrh hbr_card hc'_card hfd hbr_sum; omega)
            rcases torus_T8_data with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hou₂⟩
            have hr0 : HasR1 (d - 8) (f - 8) (1 ::ₘ br) c' :=
              hasR1_cast rfl (by rw [Multiset.card_cons]; clear * - hrh hbr_card hc'_card; omega)
                (hasR1_of_multiTree hmt)
            have hgl := hasR1_glue_torus_gen (d := d - 8) (f := f - 8)
              (by clear * - hrh hbr_card hc'_card hc'_c1; omega)
              (by clear * - hfd hrh hbr_card hc'_card hbr_sum; omega) hr0 u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
            have hres := hasR1_cast (d' := d) (f' := f) (by omega)
              (by clear * - hrh hbr_card hc'_card hc'_c1; omega) hgl
            have hrep3 : Multiset.replicate 3 3 = (3 ::ₘ ({3, 3} : Multiset ℕ)) := rfl
            have hrep4 : Multiset.replicate 4 2 = ({2, 2, 2, 2} : Multiset ℕ) := rfl
            rw [show (1 + 2) ::ₘ (br + {3, 3}) = b by rw [hbr_eq, hrep3]; simp only [← Multiset.singleton_add]; abel,
              show c' + {2, 2, 2, 2} = c by rw [add_comm, ← hrep4, ← hc'_eq]] at hres
            exact hres
          -- Case 3: b.count 4 >= 2 -> T6
          · by_cases hb4 : 2 ≤ b.count 4
            · rcases multiset_sub_replicate (m := b) (v := 4) (k := 2) hb4 with ⟨br, hbr_eq⟩
              have hk3 : 3 ≤ c.count 2 := by clear * - hk_eq hb2; omega
              rcases multiset_sub_replicate (m := c) (v := 2) (k := 3) hk3 with ⟨c', hc'_eq⟩
              have hbr_card : br.card + 2 = b.card := by
                have := congrArg Multiset.card hbr_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
              have hbr_sum : br.sum + 8 = d := by
                have := congrArg Multiset.sum hbr_eq; rw [hbsum] at this
                simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
              have hc'_card : c'.card + 3 = c.card := by
                have := congrArg Multiset.card hc'_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
              have hc'_sum : c'.sum + 6 = d := by
                have := congrArg Multiset.sum hc'_eq; rw [hcsum] at this
                simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
              have hodd' : ∃ u ∈ (2 ::ₘ br) + c', Odd u := by
                rcases hodd with ⟨u, hu_mem, hu_odd⟩
                rcases Multiset.mem_add.mp hu_mem with hub | huc
                · rw [hbr_eq] at hub
                  rcases Multiset.mem_add.mp hub with h4 | hub'
                  · have := (Multiset.mem_replicate.mp h4).2; rcases hu_odd with ⟨m, hm⟩; omega
                  · exact ⟨u, Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem hub')), hu_odd⟩
                · rw [hc'_eq] at huc
                  rcases Multiset.mem_add.mp huc with h2 | huc'
                  · have := (Multiset.mem_replicate.mp h2).2; rcases hu_odd with ⟨m, hm⟩; omega
                  · exact ⟨u, Multiset.mem_add.mpr (Or.inr huc'), hu_odd⟩
              have hgcd1 : ((2 ::ₘ br) + c').gcd = 1 := by
                rcases hodd' with ⟨u, hu_m, hu_o⟩
                exact multiset_gcd_eq_one_of_mem_two_odd
                  (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self 2 br))) hu_m hu_o
              have hc'_ne : c' ≠ 0 := by intro h0; subst h0; simp at hc'_sum; omega
              have hc'_c1 : 1 ≤ c'.card := Multiset.card_pos.mpr hc'_ne
              have hmt := universal_multiTree ((2 ::ₘ br).card + c'.card) (d := d - 6) rfl
                (by simp) hc'_ne
                (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbpos x (hbr_eq ▸ Multiset.mem_add.mpr (Or.inr hx'))))
                (fun y hy => (hc12 y (hc'_eq ▸ Multiset.mem_add.mpr (Or.inr hy))).1)
                (by rw [Multiset.sum_cons]; omega) (by omega)
                (by rw [hgcd1, one_mul, Multiset.card_cons]; clear * - hrh hbr_card hc'_card hfd hbr_sum; omega)
              rcases torus_T6_data with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hou₂⟩
              have hr0 : HasR1 (d - 6) (f - 6) (2 ::ₘ br) c' :=
                hasR1_cast rfl (by rw [Multiset.card_cons]; clear * - hrh hbr_card hc'_card; omega)
                  (hasR1_of_multiTree hmt)
              have hgl := hasR1_glue_torus_gen (d := d - 6) (f := f - 6)
                (by clear * - hrh hbr_card hc'_card hc'_c1; omega)
                (by clear * - hfd hrh hbr_card hc'_card hbr_sum; omega) hr0 u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
              have hres := hasR1_cast (d' := d) (f' := f) (by omega)
                (by clear * - hrh hbr_card hc'_card hc'_c1; omega) hgl
              have hrep2_4 : Multiset.replicate 2 4 = (4 ::ₘ ({4} : Multiset ℕ)) := rfl
              have hrep3_2 : Multiset.replicate 3 2 = ({2, 2, 2} : Multiset ℕ) := rfl
              rw [show (2 + 2) ::ₘ (br + {4}) = b by rw [hbr_eq, hrep2_4]; simp only [← Multiset.singleton_add]; abel,
                show c' + {2, 2, 2} = c by rw [add_comm, ← hrep3_2, ← hc'_eq]] at hres
              exact hres
            -- Case 4: b4 <= 1, b3 <= 2 => 2*b4 + b3 <= 4
            · by_cases hs : f < d
              · have hs1 : d - f = 1 := by clear * - hbal hb3 hb4 hs; omega
                have hb4_1 : b.count 4 = 1 := by clear * - hbal hb3 hb4 hs; omega
                have h4b : 4 ∈ b := Multiset.count_pos.mp (by omega)
                have h2c : 2 ∈ c := Multiset.count_pos.mp (by clear * - hk_eq hb2; omega)
                obtain ⟨br, rfl⟩ := Multiset.exists_cons_of_mem h4b
                obtain ⟨cr, rfl⟩ := Multiset.exists_cons_of_mem h2c
                have hprev := ih (d - 2) (by rw [Multiset.sum_cons] at hbsum; omega)
                  (f := f - 1) (b := 2 ::ₘ br) (c := cr)
                  (by clear * - hrh hb2 hc2; omega) (by omega) (by simp)
                  (by rw [Multiset.card_cons] at hc2; omega)
                  (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbpos x (Multiset.mem_cons_of_mem hx')))
                  (fun y hy => hc12 y (Multiset.mem_cons_of_mem hy))
                  (by rw [Multiset.sum_cons] at hbsum ⊢; omega)
                  (by rw [Multiset.sum_cons] at hcsum; omega)
                  (by simp only [Multiset.card_cons] at hrh ⊢; omega)
                have hres := hasR1_lift_opWA (d := d - 2) (f := f - 1) (by clear * - hrh hb2 hc2; omega) (by omega) hprev
                exact hasR1_cast (by rw [Multiset.sum_cons] at hbsum; omega) (by clear * - hrh hb2 hc2; omega) hres
              · have hfd_eq : f = d := by omega
                subst f
                -- Peel 2 in b via subdiv_z2_add_y2
                by_cases h2b : 2 ∈ b
                · have h2c : 2 ∈ c := Multiset.count_pos.mp (by clear * - hk_eq hb2; omega)
                  obtain ⟨br, rfl⟩ := Multiset.exists_cons_of_mem h2b
                  obtain ⟨cr, rfl⟩ := Multiset.exists_cons_of_mem h2c
                  have hprev := ih (d - 2) (by rw [Multiset.sum_cons] at hbsum; omega)
                    (f := d - 2) (b := br) (c := cr)
                    (by clear * - hrh hb2 hc2; omega) le_rfl
                    (by rw [Multiset.card_cons] at hb2; omega) (by rw [Multiset.card_cons] at hc2; omega)
                    (fun x hx => hbpos x (Multiset.mem_cons_of_mem hx))
                    (fun y hy => hc12 y (Multiset.mem_cons_of_mem hy))
                    (by rw [Multiset.sum_cons] at hbsum; omega)
                    (by rw [Multiset.sum_cons] at hcsum; omega)
                    (by rw [Multiset.card_cons, Multiset.card_cons] at hrh; omega)
                  have h2c' : 2 ∈ cr := Multiset.count_pos.mp (by
                    have := Multiset.count_cons_self 2 cr
                    clear * - hk_eq hb2 this; omega)
                  obtain ⟨cr', rfl⟩ := Multiset.exists_cons_of_mem h2c'
                  rcases hasR1Edge_subdiv_z2_create22 hprev with ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
                  exact hasR1_cast (by rw [Multiset.sum_cons] at hbsum; omega)
                    (by rw [Multiset.sum_cons] at hbsum; omega) ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
                -- Peel 1 in b via lift_opB (2 -> 1 in c)
                · by_cases h1b : 1 ∈ b
                  · have h2c : 2 ∈ c := Multiset.count_pos.mp (by clear * - hk_eq hb2; omega)
                    obtain ⟨br, rfl⟩ := Multiset.exists_cons_of_mem h1b
                    obtain ⟨cr, rfl⟩ := Multiset.exists_cons_of_mem h2c
                    have hprev := ih (d - 1) (by rw [Multiset.sum_cons] at hbsum; omega)
                      (f := d - 1) (b := br) (c := 1 ::ₘ cr)
                      (by clear * - hrh hb2 hc2; omega) le_rfl
                      (by rw [Multiset.card_cons] at hb2; omega) (by simp)
                      (fun x hx => hbpos x (Multiset.mem_cons_of_mem hx))
                      (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hc12 y (Multiset.mem_cons_of_mem hy')))
                      (by rw [Multiset.sum_cons] at hbsum; omega)
                      (by rw [Multiset.sum_cons] at hcsum ⊢; omega)
                      (by simp only [Multiset.card_cons] at hrh ⊢; omega)
                    rcases hasR1_lift_opB (d := d - 1) (f := d - 1) (by clear * - hrh hb2 hc2; omega) le_rfl hprev with
                      ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
                    exact hasR1_cast (by rw [Multiset.sum_cons] at hbsum; omega)
                      (by rw [Multiset.sum_cons] at hbsum; omega) ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
                  -- Peel 1 in c via lift_opW (4 -> 3 in b, or if b4=0 then b=(3,3), c=(2,2,2))
                  · by_cases h1c : 1 ∈ c
                    · have hb4_1 : b.count 4 = 1 := by
                        have h1z : b.count 1 = 0 := Multiset.count_eq_zero.mpr h1b
                        have hc1_pos : 1 ≤ c.count 1 := Multiset.count_pos.mpr h1c
                        clear * - hbal hb3 hb4 h1z hc1_pos; omega
                      have h4b : 4 ∈ b := Multiset.count_pos.mp (by omega)
                      obtain ⟨br, rfl⟩ := Multiset.exists_cons_of_mem h4b
                      obtain ⟨cr, rfl⟩ := Multiset.exists_cons_of_mem h1c
                      have hprev := ih (d - 1) (by rw [Multiset.sum_cons] at hbsum; omega)
                        (f := d - 1) (b := 3 ::ₘ br) (c := cr)
                        (by clear * - hrh hb2 hc2; omega) le_rfl
                        (by simp) (by rw [Multiset.card_cons] at hc2; omega)
                        (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbpos x (Multiset.mem_cons_of_mem hx')))
                        (fun y hy => hc12 y (Multiset.mem_cons_of_mem hy))
                        (by rw [Multiset.sum_cons] at hbsum ⊢; omega)
                        (by rw [Multiset.sum_cons] at hcsum; omega)
                        (by simp only [Multiset.card_cons] at hrh ⊢; omega)
                      rcases hasR1Edge_symm (hasR1_lift_opB (d := d - 1) (f := d - 1) (by clear * - hrh hb2 hc2; omega) le_rfl (hasR1_symm hprev)) with
                        ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
                      exact hasR1_cast (by rw [Multiset.sum_cons] at hbsum; omega)
                        (by rw [Multiset.sum_cons] at hbsum; omega) ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
                    -- Remaining: b1=0, b2=0, c1=0, b4<=1, b3<=2, 2*b4+b3=2 => b={3,3}, c={2,2,2}!
                    · have h1z : b.count 1 = 0 := Multiset.count_eq_zero.mpr h1b
                      have h2z : b.count 2 = 0 := Multiset.count_eq_zero.mpr h2b
                      have hc1z : c.count 1 = 0 := Multiset.count_eq_zero.mpr h1c
                      have hb3_2 : b.count 3 = 2 := by clear * - hbal hb_cs hb2 h1z h2z hc1z hb3 hb4; omega
                      have hb4_0 : b.count 4 = 0 := by clear * - hbal h1z hc1z hb3_2; omega
                      have hd6 : d = 6 := by clear * - hb_cs hbsum h1z h2z hb3_2 hb4_0; omega
                      have hb_eq : b = {3, 3} := by
                        have hall : ∀ x ∈ b, x = 3 := fun x hx => by
                          have h1 := hbpos x hx; have h4 := hble4 x hx
                          have hn1 : x ≠ 1 := fun h => h1b (h ▸ hx)
                          have hn2 : x ≠ 2 := fun h => h2b (h ▸ hx)
                          have hn4 : x ≠ 4 := fun h => by
                            have := Multiset.count_pos.mpr (h ▸ hx); omega
                          omega
                        rw [multiset_eq_replicate_of_all_eq hall, show b.card = 2 by clear * - hb_cs h1z h2z hb3_2 hb4_0; omega]; rfl
                      have hc_eq : c = {2, 2, 2} := by
                        have hall : ∀ y ∈ c, y = 2 := fun y hy => by
                          have := hc12 y hy
                          have hn1 : y ≠ 1 := fun h => h1c (h ▸ hy); omega
                        rw [multiset_eq_replicate_of_all_eq hall, show c.card = 3 by clear * - hcs hcsum hc1z hd6; omega]; rfl
                      rcases hasR1Edge_symm hasR1Edge_T6_33 with ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
                      exact hasR1_cast hd6.symm hd6.symm ⟨x, y, z, hxyz, htr, hfx, hb_eq.symm ▸ hfy, hc_eq.symm ▸ hfz⟩
      -- Case B: ALL elements of b + c are EVEN (c = 2^k)!
      · push Not at hodd
        have hb_even : ∀ x ∈ b, Even x := fun x hx =>
          Nat.not_odd_iff_even.mp (hodd x (Multiset.mem_add.mpr (Or.inl hx)))
        have hc_eq2 : ∀ y ∈ c, y = 2 := fun y hy => by
          have hev := Nat.not_odd_iff_even.mp (hodd y (Multiset.mem_add.mpr (Or.inr hy)))
          have := hc12 y hy; rcases hev with ⟨m, hm⟩; omega
        have hb_ge2 : ∀ x ∈ b, 2 ≤ x := fun x hx => by
          have := hbpos x hx; rcases hb_even x hx with ⟨m, hm⟩; omega
        have h4b : ∃ w ∈ b, 4 ≤ w := by
          by_contra hno; push Not at hno
          have h2b : ∀ x ∈ b, x = 2 := fun x hx => by
            have := hb_ge2 x hx; have := hno x hx; rcases hb_even x hx with ⟨m, hm⟩; omega
          have hbs : b.sum = 2 * b.card := by
            rw [multiset_eq_replicate_of_all_eq h2b]; simp [mul_comm]
          have hcs2 : c.sum = 2 * c.card := by
            rw [multiset_eq_replicate_of_all_eq hc_eq2]; simp [mul_comm]
          clear * - hbs hcs2 hbsum hcsum hfd hrh; omega
        rcases h4b with ⟨w, hw_mem, hw4⟩
        obtain ⟨br, rfl⟩ := Multiset.exists_cons_of_mem hw_mem
        have h2c : 2 ∈ c := by
          have hc_ne : c ≠ 0 := Multiset.card_pos.mp (by omega)
          rcases Multiset.exists_mem_of_ne_zero hc_ne with ⟨y, hy⟩
          exact hc_eq2 y hy ▸ hy
        obtain ⟨cr, rfl⟩ := Multiset.exists_cons_of_mem h2c
        by_cases hs : f < d
        · have hprev := ih (d - 2) (by rw [Multiset.sum_cons] at hbsum; omega)
            (f := f - 1) (b := (w - 2) ::ₘ br) (c := cr)
            (by clear * - hrh hb2 hc2; omega) (by omega) (by simp) (by rw [Multiset.card_cons] at hc2; omega)
            (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbpos x (Multiset.mem_cons_of_mem hx')))
            (fun y hy => hc12 y (Multiset.mem_cons_of_mem hy))
            (by rw [Multiset.sum_cons] at hbsum ⊢; omega)
            (by rw [Multiset.sum_cons] at hcsum; omega)
            (by simp only [Multiset.card_cons] at hrh ⊢; omega)
          have hres := hasR1_lift_opWA (d := d - 2) (f := f - 1) (by clear * - hrh hb2 hc2; omega) (by omega) hprev
          have hres' : HasR1 d f ((w - 2 + 2) ::ₘ br) (2 ::ₘ cr) :=
            hasR1_cast (by rw [Multiset.sum_cons] at hbsum; omega) (by clear * - hrh hb2 hc2; omega) hres
          rwa [show w - 2 + 2 = w by omega] at hres'
        · have hfd_eq : f = d := by omega
          subst f
          -- s = 0, all even, c = 2^k => w = 4 and br = 2^r -> T6 + subdiv_z2_add_y2!
          have h2br : 2 ∈ br := by
            by_contra hn2
            have hge4 : ∀ x ∈ br, 4 ≤ x := fun x hx => by
              have := hb_ge2 x (Multiset.mem_cons_of_mem hx)
              have hev := hb_even x (Multiset.mem_cons_of_mem hx)
              have hne : x ≠ 2 := fun h => hn2 (h ▸ hx)
              rcases hev with ⟨m, hm⟩; omega
            have hbrs := multiset_sum_ge_mul_card hge4
            have hcs2 : (2 ::ₘ cr).sum = 2 * (2 ::ₘ cr).card := by
              rw [multiset_eq_replicate_of_all_eq hc_eq2]; simp; omega
            rw [Multiset.sum_cons] at hbsum
            rw [Multiset.card_cons] at hrh hb2
            clear * - hbrs hbsum hcs2 hcsum hrh hb2 hw4; omega
          obtain ⟨br', rfl⟩ := Multiset.exists_cons_of_mem h2br
          have h2cr : 2 ∈ cr := by
            have hcr_ne : cr ≠ 0 := Multiset.card_pos.mp (by rw [Multiset.card_cons] at hc2; omega)
            rcases Multiset.exists_mem_of_ne_zero hcr_ne with ⟨y, hy⟩
            exact hc_eq2 y (Multiset.mem_cons_of_mem hy) ▸ hy
          obtain ⟨cr', rfl⟩ := Multiset.exists_cons_of_mem h2cr
          have hprev := ih (d - 2) (by rw [Multiset.sum_cons, Multiset.sum_cons] at hbsum; omega)
            (f := d - 2) (b := w ::ₘ br') (c := 2 ::ₘ cr')
            (by clear * - hrh hb2 hc2; omega) le_rfl (by simp) (by simp)
            (fun x hx => by
              rcases Multiset.mem_cons.mp hx with rfl | hx'
              · omega
              · exact hbpos x (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx')))
            (fun y hy => hc12 y (Multiset.mem_cons_of_mem hy))
            (by simp only [Multiset.sum_cons] at hbsum ⊢; omega)
            (by simp only [Multiset.sum_cons] at hcsum ⊢; omega)
            (by simp only [Multiset.card_cons] at hrh ⊢; omega)
          rcases hasR1Edge_subdiv_z2_create22 hprev with ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
          exact hasR1_cast (by rw [Multiset.sum_cons, Multiset.sum_cons] at hbsum; omega)
            (by rw [Multiset.sum_cons, Multiset.sum_cons] at hbsum; omega)
            ⟨x, y, z, hxyz, htr, hfx, by rw [hfy, Multiset.cons_swap], hfz⟩

/-- Universal Plain `HasR1` Theorem: every higher-genus (`h ≥ 1`) single-non-digon profile
    `(d, f, b, c)` with `2 ≤ f ≤ d`, `b ≠ 0`, `c ≠ 0`, `|b| + |c| + 2h = f + 1` is realizable
    (unconditionally for ALL `s ≥ 0` and ALL `gcd ≥ 1`). -/
private lemma hasR1_universal (h : ℕ) :
    ∀ {d f : ℕ} {b c : Multiset ℕ},
    1 ≤ h → 2 ≤ f → f ≤ d → b ≠ 0 → c ≠ 0 →
    (∀ x ∈ b, 1 ≤ x) → (∀ y ∈ c, 1 ≤ y) →
    b.sum = d → c.sum = d →
    b.card + c.card + 2 * h = f + 1 → HasR1 d f b c := by
  induction h with
  | zero => intro _ _ _ _ hh; omega
  | succ h ih =>
    intro d f b c _ hf2 hfd hb0 hc0 hbpos hcpos hbsum hcsum hrh
    by_cases hstar : b.card = 1 ∨ c.card = 1
    · rcases hstar with hb1 | hc1
      · rcases Multiset.card_eq_one.mp hb1 with ⟨w, rfl⟩
        have hwd : w = d := by simpa using hbsum
        subst hwd
        exact hasR1_star_left (h + 1) (by omega) hfd hc0 hcpos hcsum (by simpa using hrh)
      · rcases Multiset.card_eq_one.mp hc1 with ⟨v, rfl⟩
        have hvd : v = d := by simpa using hcsum
        subst hvd
        exact hasR1_symm (hasR1_star_left (h + 1) (by omega) hfd hb0 hbpos hbsum (by simpa [add_comm] using hrh))
    · have hb2 : 2 ≤ b.card := by have := Multiset.card_pos.mpr hb0; omega
      have hc2 : 2 ≤ c.card := by have := Multiset.card_pos.mpr hc0; omega
      by_cases hh0 : h = 0
      · subst hh0
        by_cases hge3 : (∃ w ∈ b, 3 ≤ w) ∧ (∃ v ∈ c, 3 ≤ v)
        · -- h = 1, max(b) >= 3 and max(c) >= 3
          by_cases heven : 2 ∣ (b + c).gcd
          · rcases hge3 with ⟨⟨w, hw_m, hw3⟩, ⟨v, hv_m, hv3⟩⟩
            obtain ⟨br, rfl⟩ := Multiset.exists_cons_of_mem hw_m
            obtain ⟨cr, rfl⟩ := Multiset.exists_cons_of_mem hv_m
            have h2dvd : ∀ x ∈ (w ::ₘ br) + (v ::ₘ cr), 2 ∣ x := fun x hx =>
              heven.trans (Multiset.gcd_dvd hx)
            have hw4 : 4 ≤ w := by
              rcases h2dvd w (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))) with ⟨m, hm⟩; omega
            have hv4 : 4 ≤ v := by
              rcases h2dvd v (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _))) with ⟨m, hm⟩; omega
            have hs1 : f < d := by
              have hge2 : ∀ x ∈ br + cr, 2 ≤ x := fun x hx => by
                have hx' : x ∈ (w ::ₘ br) + (v ::ₘ cr) := by
                  rcases Multiset.mem_add.mp hx with h | h
                  · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h))
                  · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h))
                rcases h2dvd x hx' with ⟨m, hm⟩
                have hpos : 1 ≤ x := by
                  rcases Multiset.mem_add.mp hx' with h | h
                  · exact hbpos x h
                  · exact hcpos x h
                omega
              have htot := multiset_sum_ge_mul_card hge2
              rw [Multiset.sum_add, Multiset.card_add] at htot
              rw [Multiset.sum_cons] at hbsum hcsum
              rw [Multiset.card_cons, Multiset.card_cons] at hrh
              omega
            set B0 := (w - 3) ::ₘ br
            set C0 := (v - 3) ::ₘ cr
            set g0 := (B0 + C0).gcd
            have hg0_odd : Odd g0 := by
              have hdvd : g0 ∣ w - 3 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
              have hw_odd : Odd (w - 3) := by
                rcases h2dvd w (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))) with ⟨m, hm⟩
                exact ⟨m - 2, by omega⟩
              exact Odd.of_dvd_nat hw_odd hdvd
            have hg0_le : g0 * (B0.card + C0.card - 1) ≤ d - 3 := by
              have hcop2 : Nat.Coprime 2 g0 := by
                rcases hg0_odd with ⟨m, hm⟩; rw [hm, Nat.coprime_two_left]; exact ⟨m, rfl⟩
              have hrest_ge : ∀ x ∈ br + cr, 2 * g0 ≤ x := fun x hx => by
                have h2x : 2 ∣ x := h2dvd x (by
                  rcases Multiset.mem_add.mp hx with h | h
                  · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h))
                  · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h)))
                have hgx : g0 ∣ x := Multiset.gcd_dvd (by
                  rcases Multiset.mem_add.mp hx with h | h
                  · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h))
                  · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h)))
                have hxpos : 0 < x := by
                  rcases Multiset.mem_add.mp hx with h | h
                  · exact hbpos x (Multiset.mem_cons_of_mem h)
                  · exact hcpos x (Multiset.mem_cons_of_mem h)
                exact dvd_le_of_pos hxpos (hcop2.mul_dvd_of_dvd_of_dvd h2x hgx)
              have hsum_rc := multiset_sum_ge_mul_card hrest_ge
              have hw_ge : g0 ≤ w - 3 := dvd_le_of_pos (by omega)
                (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
              have hv_ge : g0 ≤ v - 3 := dvd_le_of_pos (by omega)
                (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _))))
              have hw_ge' : g0 + 3 ≤ w := by omega
              have hv_ge' : g0 + 3 ≤ v := by omega
              rw [Multiset.sum_add] at hsum_rc
              rw [Multiset.sum_cons] at hbsum hcsum
              simp only [B0, C0, Multiset.card_cons, Multiset.card_add] at hsum_rc ⊢
              have hle2 : 2 * (g0 * (br.card + cr.card + 1) + 3) ≤ 2 * d := by
                nlinarith only [hsum_rc, hw_ge', hv_ge', hbsum, hcsum]
              rw [show br.card + 1 + (cr.card + 1) - 1 = br.card + cr.card + 1 by omega]
              omega
            have hmt := universal_multiTree (B0.card + C0.card) (d := d - 3) rfl
              (by simp [B0]) (by simp [C0])
              (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbpos x (Multiset.mem_cons_of_mem hx')))
              (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcpos y (Multiset.mem_cons_of_mem hy')))
              (by simp [B0]; rw [Multiset.sum_cons] at hbsum; omega)
              (by simp [C0]; rw [Multiset.sum_cons] at hcsum; omega) hg0_le
            have hr0 : HasR1 (d - 3) (f - 2) B0 C0 :=
              hasR1_cast rfl (by simp only [B0, C0, Multiset.card_cons] at *; omega) (hasR1_of_multiTree hmt)
            have h1 := hasR1_lift_handle_2_gen (d := d - 3) (f := f - 2) (by omega) (by omega) hr0
            have h2 := hasR1Edge_lift_opA_iter 1 (d := d - 3 + 2) (f := f - 2 + 2) (by omega) h1
            rcases h2 with ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
            exact hasR1_cast (by omega) (by omega)
              ⟨x, y, z, hxyz, htr, hfx, by rwa [show w - 3 + 2 + 1 = w by omega] at hfy,
                by rwa [show v - 3 + 2 + 1 = v by omega] at hfz⟩
          · -- Not all even: WLOG b has an odd element!
            have hodd_ex : (∃ u ∈ b, Odd u) ∨ (∃ u ∈ c, Odd u) := by
              by_contra hno; push Not at hno
              apply heven
              rw [Multiset.dvd_gcd]
              intro x hx
              rcases Multiset.mem_add.mp hx with h | h
              · rcases Nat.not_odd_iff_even.mp (hno.1 x h) with ⟨m, rfl⟩; exact ⟨m, by omega⟩
              · rcases Nat.not_odd_iff_even.mp (hno.2 x h) with ⟨m, rfl⟩; exact ⟨m, by omega⟩
            have hside : ∀ (X Y : Multiset ℕ), 2 ≤ X.card → 2 ≤ Y.card →
                (∀ x ∈ X, 1 ≤ x) → (∀ y ∈ Y, 1 ≤ y) → X.sum = d → Y.sum = d →
                X.card + Y.card + 2 = f + 1 →
                (∃ w ∈ X, 3 ≤ w) → (∃ v ∈ Y, 3 ≤ v) → (∃ u ∈ X, Odd u) →
                HasR1 d f X Y := by
              intro X Y hX2 hY2 hXp hYp hXs hYs hrhXY ⟨wX, hwX_m, hwX3⟩ ⟨vY, hvY_m, hvY3⟩ ⟨u, hu_m, hu_odd⟩
              obtain ⟨Yr, rfl⟩ := Multiset.exists_cons_of_mem hvY_m
              set Y0 := (vY - 2) ::ₘ Yr
              have hlift_from : ∀ (w0 : ℕ) (Xr : Multiset ℕ), X = w0 ::ₘ Xr → 3 ≤ w0 →
                  (((w0 - 2) ::ₘ Xr) + Y0).gcd * (X.card + (vY ::ₘ Yr).card - 1) ≤ d - 2 →
                  HasR1 d f X (vY ::ₘ Yr) := by
                intro w0 Xr hXeq hw03 hgd
                have hmt := universal_multiTree (((w0 - 2) ::ₘ Xr).card + Y0.card) (d := d - 2) rfl
                  (by simp) (by simp [Y0])
                  (fun x hx => by
                    rcases Multiset.mem_cons.mp hx with rfl | hx'; · omega
                    · exact hXp x (hXeq ▸ Multiset.mem_cons_of_mem hx'))
                  (fun y hy => by
                    rcases Multiset.mem_cons.mp hy with rfl | hy'; · omega
                    · exact hYp y (Multiset.mem_cons_of_mem hy'))
                  (by rw [hXeq, Multiset.sum_cons] at hXs; simp; omega)
                  (by rw [Multiset.sum_cons] at hYs; simp [Y0]; omega)
                  (by simpa [hXeq, Y0] using hgd)
                have hr0 : HasR1 (d - 2) (f - 2) ((w0 - 2) ::ₘ Xr) Y0 :=
                  hasR1_cast rfl (by simp only [Y0, Multiset.card_cons] at *; rw [hXeq, Multiset.card_cons] at hrhXY; omega)
                    (hasR1_of_multiTree hmt)
                rcases hasR1_lift_handle_2_gen (d := d - 2) (f := f - 2) (by omega) (by omega) hr0 with
                  ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
                have hd2 : d - 2 + 2 = d := by rw [Multiset.sum_cons] at hYs; omega
                have hf2' : f - 2 + 2 = f := by omega
                rw [show w0 - 2 + 2 = w0 by omega, ← hXeq] at hfy
                rw [show vY - 2 + 2 = vY by omega] at hfz
                exact hasR1_cast hd2 hf2' ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
              by_cases h1X : 1 ∈ X
              · obtain ⟨Xr, hXeq⟩ := Multiset.exists_cons_of_mem hwX_m
                have h1Xr : 1 ∈ Xr := by
                  rw [hXeq] at h1X
                  exact (Multiset.mem_cons.mp h1X).elim (fun h => by omega) (fun h => h)
                have hg1 : (((wX - 2) ::ₘ Xr) + Y0).gcd = 1 :=
                  multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h1Xr)))
                exact hlift_from wX Xr hXeq hwX3 (by rw [hg1, one_mul]; omega)
              · by_cases h2X : 2 ∈ X
                · obtain ⟨Xr, hXeq⟩ := Multiset.exists_cons_of_mem hwX_m
                  have h2Xr : 2 ∈ Xr := by
                    rw [hXeq] at h2X
                    exact (Multiset.mem_cons.mp h2X).elim (fun h => by omega) (fun h => h)
                  have hodd_X0 : ∃ z ∈ (wX - 2) ::ₘ Xr, Odd z := by
                    rw [hXeq] at hu_m
                    rcases Multiset.mem_cons.mp hu_m with huw | hu'
                    · rw [huw] at hu_odd
                      exact ⟨wX - 2, Multiset.mem_cons_self _ _, by rcases hu_odd with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩⟩
                    · exact ⟨u, Multiset.mem_cons_of_mem hu', hu_odd⟩
                  rcases hodd_X0 with ⟨z0, hz0_m, hz0_o⟩
                  have hg1 : (((wX - 2) ::ₘ Xr) + Y0).gcd = 1 :=
                    multiset_gcd_eq_one_of_mem_two_odd
                      (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h2Xr)))
                      (Multiset.mem_add.mpr (Or.inl hz0_m)) hz0_o
                  exact hlift_from wX Xr hXeq hwX3 (by rw [hg1, one_mul]; omega)
                · have hX3 : ∀ x ∈ X, 3 ≤ x := fun x hx => by
                    have := hXp x hx; have hn1 : x ≠ 1 := fun h => h1X (h ▸ hx)
                    have hn2 : x ≠ 2 := fun h => h2X (h ▸ hx); omega
                  obtain ⟨Xr, hXeq⟩ := Multiset.exists_cons_of_mem hu_m
                  have hu3 : 3 ≤ u := hX3 u hu_m
                  by_cases hu_eq3 : u = 3
                  · have hg1 : (((u - 2) ::ₘ Xr) + Y0).gcd = 1 :=
                      multiset_gcd_eq_one_of_mem_one (by rw [hu_eq3]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self 1 Xr)))
                    exact hlift_from u Xr hXeq hu3 (by rw [hg1, one_mul]; omega)
                  · have hXr_ne : Xr ≠ 0 := Multiset.card_pos.mp (by rw [hXeq, Multiset.card_cons] at hX2; omega)
                    rcases Multiset.exists_mem_of_ne_zero hXr_ne with ⟨w2, hw2_m⟩
                    have hw2_3 : 3 ≤ w2 := hX3 w2 (hXeq ▸ Multiset.mem_cons_of_mem hw2_m)
                    obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hw2_m
                    set g1 := (((u - 2) ::ₘ w2 ::ₘ R) + Y0).gcd
                    set g2 := (((w2 - 2) ::ₘ u ::ₘ R) + Y0).gcd
                    have hcop : Nat.Coprime g1 g2 := by
                      rw [Nat.coprime_iff_gcd_eq_one]
                      set k := Nat.gcd g1 g2
                      have hk1 : k ∣ g1 := Nat.gcd_dvd_left g1 g2
                      have hk2 : k ∣ g2 := Nat.gcd_dvd_right g1 g2
                      have hku1 : k ∣ u - 2 := hk1.trans (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
                      have hku2 : k ∣ u := hk2.trans (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))))
                      have hk2_dvd : k ∣ 2 := by rw [show 2 = u - (u - 2) by omega]; exact Nat.dvd_sub hku2 hku1
                      have hk_odd : Odd k := Odd.of_dvd_nat hu_odd hku2
                      have hk_le : k ≤ 2 := Nat.le_of_dvd (by decide) hk2_dvd
                      rcases hk_odd with ⟨m, hm⟩; omega
                    by_cases hg1_1 : g1 = 1
                    · exact hlift_from u (w2 ::ₘ R) hXeq hu3 (by change g1 * _ ≤ _; rw [hg1_1, one_mul]; omega)
                    · by_cases hg2_1 : g2 = 1
                      · exact hlift_from w2 (u ::ₘ R) (by rw [hXeq, Multiset.cons_swap]) hw2_3
                          (by change g2 * _ ≤ _; rw [hg2_1, one_mul]; omega)
                      · have hg1_odd : Odd g1 := Odd.of_dvd_nat (by rcases hu_odd with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩)
                          (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
                        have hg2_odd : Odd g2 := Odd.of_dvd_nat hu_odd
                          (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))))
                        have hg1_3 : 3 ≤ g1 := by rcases hg1_odd with ⟨m, hm⟩; omega
                        have hg2_3 : 3 ≤ g2 := by rcases hg2_odd with ⟨m, hm⟩; omega
                        have hRY_ge : ∀ x ∈ R + Y0, g1 * g2 ≤ x := fun x hx => by
                          have h1 : g1 ∣ x := Multiset.gcd_dvd (by
                            rcases Multiset.mem_add.mp hx with h | h
                            · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h)))
                            · exact Multiset.mem_add.mpr (Or.inr h))
                          have h2 : g2 ∣ x := Multiset.gcd_dvd (by
                            rcases Multiset.mem_add.mp hx with h | h
                            · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h)))
                            · exact Multiset.mem_add.mpr (Or.inr h))
                          have hpos : 0 < x := by
                            rcases Multiset.mem_add.mp hx with h | h
                            · exact hXp x (hXeq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h))
                            · rcases Multiset.mem_cons.mp h with rfl | hy'; · omega
                              · exact hYp x (Multiset.mem_cons_of_mem hy')
                          exact dvd_le_of_pos hpos (hcop.mul_dvd_of_dvd_of_dvd h1 h2)
                        have hsum_RY := multiset_sum_ge_mul_card hRY_ge
                        have hu1_ge : g1 ≤ u - 2 := dvd_le_of_pos (by omega)
                          (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
                        have hw2_ge : g1 ≤ w2 := dvd_le_of_pos (by omega)
                          (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))))
                        rw [Multiset.sum_add, Multiset.card_add] at hsum_RY
                        rw [hXeq, Multiset.sum_cons, Multiset.sum_cons] at hXs
                        rw [Multiset.sum_cons] at hYs
                        have hY0s : Y0.sum + 2 = d := by simp [Y0]; omega
                        have hY0c : Y0.card = (vY ::ₘ Yr).card := by simp [Y0]
                        have hu1_ge' : g1 + 2 ≤ u := by omega
                        rw [hXeq, Multiset.card_cons, Multiset.card_cons] at hX2
                        have h3g : 3 * g1 ≤ g1 * g2 := by
                          rw [mul_comm 3 g1]; exact Nat.mul_le_mul_left g1 hg2_3
                        have hsum3 : (R.card + Y0.card) * (3 * g1) ≤ R.sum + Y0.sum :=
                          le_trans (Nat.mul_le_mul_left _ h3g) hsum_RY
                        have hle2 : 2 * (g1 * (R.card + Y0.card + 1) + 2) ≤ 2 * d := by
                          nlinarith only [hsum3, hu1_ge', hw2_ge, hXs, hY0s]
                        have hgd1 : g1 * (R.card + 1 + 1 + (vY ::ₘ Yr).card - 1) ≤ d - 2 := by
                          rw [← hY0c, show R.card + 1 + 1 + Y0.card - 1 = R.card + Y0.card + 1 by omega]
                          omega
                        exact hlift_from u (w2 ::ₘ R) hXeq hu3 (by
                          change g1 * (X.card + (vY ::ₘ Yr).card - 1) ≤ d - 2
                          rw [hXeq, Multiset.card_cons, Multiset.card_cons]; exact hgd1)
            rcases hodd_ex with hodd_b | hodd_c
            · exact hside b c hb2 hc2 hbpos hcpos hbsum hcsum hrh hge3.1 hge3.2 hodd_b
            · exact hasR1_symm (hside c b hc2 hb2 hcpos hbpos hcsum hbsum (by omega) hge3.2 hge3.1 hodd_c)
        · -- One of b, c is ⊆ {1, 2}
          by_cases hc_le2 : ∀ y ∈ c, y ≤ 2
          · exact hasR1_h1_c_le2 d hf2 hfd (by omega) (by omega) hbpos
              (fun y hy => ⟨hcpos y hy, hc_le2 y hy⟩) hbsum hcsum hrh
          · have hb_le2 : ∀ x ∈ b, x ≤ 2 := by
              intro x hx; by_contra hgt
              apply hc_le2; intro y hy; by_contra hgt2
              exact hge3 ⟨⟨x, hx, by omega⟩, ⟨y, hy, by omega⟩⟩
            exact hasR1_symm (hasR1_h1_c_le2 d hf2 hfd (by omega) (by omega) hcpos
              (fun x hx => ⟨hbpos x hx, hb_le2 x hx⟩) hcsum hbsum (by omega))
      · -- h + 1 >= 2 (i.e. h >= 1)
        have hh1 : 1 ≤ h := by omega
        by_cases hge3 : (∃ w ∈ b, 3 ≤ w) ∧ (∃ v ∈ c, 3 ≤ v)
        · rcases hge3 with ⟨⟨w, hw_m, hw3⟩, ⟨v, hv_m, hv3⟩⟩
          obtain ⟨br, rfl⟩ := Multiset.exists_cons_of_mem hw_m
          obtain ⟨cr, rfl⟩ := Multiset.exists_cons_of_mem hv_m
          have hprev := ih (d := d - 2) (f := f - 2) (b := (w - 2) ::ₘ br) (c := (v - 2) ::ₘ cr)
            hh1 (by rw [Multiset.card_cons, Multiset.card_cons] at hrh; omega)
            (by omega) (by simp) (by simp)
            (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbpos x (Multiset.mem_cons_of_mem hx')))
            (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcpos y (Multiset.mem_cons_of_mem hy')))
            (by rw [Multiset.sum_cons] at hbsum ⊢; omega)
            (by rw [Multiset.sum_cons] at hcsum ⊢; omega)
            (by rw [Multiset.card_cons, Multiset.card_cons] at hrh ⊢; omega)
          rcases hasR1_lift_handle_2_gen (d := d - 2) (f := f - 2) (by rw [Multiset.card_cons, Multiset.card_cons] at hrh; omega) (by omega) hprev with
            ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
          have hd2 : d - 2 + 2 = d := by rw [Multiset.sum_cons] at hbsum; omega
          have hf2' : f - 2 + 2 = f := by rw [Multiset.card_cons, Multiset.card_cons] at hrh; omega
          rw [show w - 2 + 2 = w by omega] at hfy
          rw [show v - 2 + 2 = v by omega] at hfz
          exact hasR1_cast hd2 hf2' ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
        · -- h >= 1, one of b, c is ⊆ {1, 2} -> T4, T8, or T6 drops h+1 -> h!
          have hdrop : ∀ (X Y : Multiset ℕ), 2 ≤ X.card → 2 ≤ Y.card →
              (∀ x ∈ X, 1 ≤ x) → (∀ y ∈ Y, 1 ≤ y ∧ y ≤ 2) → X.sum = d → Y.sum = d →
              X.card + Y.card + 2 * (h + 1) = f + 1 → HasR1 d f X Y := by
            intro X Y hX2 hY2 hXp hY12 hXs hYs hrhXY
            have hYcs := multiset_card_sum_12 (fun y hy => (hY12 y hy).1) (fun y hy => (hY12 y hy).2)
            have hk_eq : Y.count 2 = X.card + (d - f) + 2 * h + 1 := by
              clear * - hYcs hYs hfd hrhXY; omega
            by_cases h5 : ∃ w ∈ X, 5 ≤ w
            · rcases h5 with ⟨w, hw_m, hw5⟩
              obtain ⟨Xr, rfl⟩ := Multiset.exists_cons_of_mem hw_m
              have hk2 : 2 ≤ Y.count 2 := by clear * - hk_eq hX2 hh1; omega
              rcases multiset_sub_replicate (m := Y) (v := 2) (k := 2) hk2 with ⟨Y', hY'_eq⟩
              have hY'_card : Y'.card + 2 = Y.card := by
                have := congrArg Multiset.card hY'_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
              have hY'_sum : Y'.sum + 4 = d := by
                have := congrArg Multiset.sum hY'_eq; rw [hYs] at this
                simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
              have hprev := ih (d := d - 4) (f := f - 4) (b := (w - 4) ::ₘ Xr) (c := Y')
                hh1 (by clear * - hrhXY hX2 hY'_card hk_eq hYcs hh1; omega)
                (by clear * - hfd hrhXY hX2 hY'_card hk_eq hYcs hh1; omega)
                (by simp) (Multiset.card_pos.mp (by clear * - hY'_card hk_eq hYcs hX2 hh1; omega))
                (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hXp x (Multiset.mem_cons_of_mem hx')))
                (fun y hy => (hY12 y (hY'_eq ▸ Multiset.mem_add.mpr (Or.inr hy))).1)
                (by rw [Multiset.sum_cons] at hXs ⊢; omega) (by omega)
                (by rw [Multiset.card_cons] at hrhXY ⊢; clear * - hrhXY hY'_card; omega)
              rcases torus_T4_data with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hou₂⟩
              have hgl := hasR1_glue_torus_gen (d := d - 4) (f := f - 4)
                (by clear * - hrhXY hX2 hY'_card hk_eq hYcs hh1; omega)
                (by clear * - hfd hrhXY hX2 hY'_card hk_eq hYcs hh1; omega) hprev u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
              have hres := hasR1_cast (d' := d) (f' := f) (by omega) (by clear * - hrhXY hX2 hY'_card hk_eq hYcs hh1; omega) hgl
              have hrep2 : Multiset.replicate 2 2 = ({2, 2} : Multiset ℕ) := rfl
              rw [show w - 4 + 4 = w by omega, add_zero, add_comm Y', ← hrep2, ← hY'_eq] at hres
              exact hres
            · push Not at h5
              have hXle4 : ∀ x ∈ X, x ≤ 4 := fun x hx => by have := h5 x hx; omega
              have hXcs := multiset_card_sum_1234_u hXp hXle4
              have hbal : 2 * X.count 4 + X.count 3 = X.count 1 + 2 * (d - f) + 4 * h + 2 + Y.count 1 := by
                clear * - hXcs hXs hYcs hYs hk_eq; omega
              by_cases hX3 : 3 ≤ X.count 3
              · rcases multiset_sub_replicate (m := X) (v := 3) (k := 3) hX3 with ⟨Xr, hXr_eq⟩
                have hk4 : 4 ≤ Y.count 2 := by clear * - hk_eq hX2 hh1; omega
                rcases multiset_sub_replicate (m := Y) (v := 2) (k := 4) hk4 with ⟨Y', hY'_eq⟩
                have hXr_card : Xr.card + 3 = X.card := by
                  have := congrArg Multiset.card hXr_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
                have hXr_sum : Xr.sum + 9 = d := by
                  have := congrArg Multiset.sum hXr_eq; rw [hXs] at this
                  simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
                have hY'_card : Y'.card + 4 = Y.card := by
                  have := congrArg Multiset.card hY'_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
                have hY'_sum : Y'.sum + 8 = d := by
                  have := congrArg Multiset.sum hY'_eq; rw [hYs] at this
                  simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
                have hprev := ih (d := d - 8) (f := f - 8) (b := 1 ::ₘ Xr) (c := Y')
                  hh1 (by clear * - hrhXY hXcs hX3 hYcs hk_eq hh1; omega)
                  (by clear * - hfd hrhXY hXcs hX3 hYcs hk_eq hh1; omega)
                  (by simp) (Multiset.card_pos.mp (by clear * - hY'_card hk_eq hYcs hXcs hX3 hh1; omega))
                  (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hXp x (hXr_eq ▸ Multiset.mem_add.mpr (Or.inr hx'))))
                  (fun y hy => (hY12 y (hY'_eq ▸ Multiset.mem_add.mpr (Or.inr hy))).1)
                  (by rw [Multiset.sum_cons]; omega) (by omega)
                  (by rw [Multiset.card_cons]; clear * - hrhXY hXr_card hY'_card; omega)
                rcases torus_T8_data with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hou₂⟩
                have hgl := hasR1_glue_torus_gen (d := d - 8) (f := f - 8)
                  (by clear * - hrhXY hXcs hX3 hYcs hk_eq hh1; omega)
                  (by clear * - hfd hrhXY hXcs hX3 hYcs hk_eq hh1; omega) hprev u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
                have hres := hasR1_cast (d' := d) (f' := f) (by omega) (by clear * - hrhXY hXcs hX3 hYcs hk_eq hh1; omega) hgl
                have hrep3 : Multiset.replicate 3 3 = (3 ::ₘ ({3, 3} : Multiset ℕ)) := rfl
                have hrep4 : Multiset.replicate 4 2 = ({2, 2, 2, 2} : Multiset ℕ) := rfl
                rw [show (1 + 2) ::ₘ (Xr + {3, 3}) = X by rw [hXr_eq, hrep3]; simp only [← Multiset.singleton_add]; abel,
                  show Y' + {2, 2, 2, 2} = Y by rw [add_comm, ← hrep4, ← hY'_eq]] at hres
                exact hres
              · have hX4 : 2 ≤ X.count 4 := by clear * - hbal hX3 hh1; omega
                rcases multiset_sub_replicate (m := X) (v := 4) (k := 2) hX4 with ⟨Xr, hXr_eq⟩
                have hk3 : 3 ≤ Y.count 2 := by clear * - hk_eq hX2 hh1; omega
                rcases multiset_sub_replicate (m := Y) (v := 2) (k := 3) hk3 with ⟨Y', hY'_eq⟩
                have hXr_card : Xr.card + 2 = X.card := by
                  have := congrArg Multiset.card hXr_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
                have hXr_sum : Xr.sum + 8 = d := by
                  have := congrArg Multiset.sum hXr_eq; rw [hXs] at this
                  simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
                have hY'_card : Y'.card + 3 = Y.card := by
                  have := congrArg Multiset.card hY'_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
                have hY'_sum : Y'.sum + 6 = d := by
                  have := congrArg Multiset.sum hY'_eq; rw [hYs] at this
                  simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
                have hprev := ih (d := d - 6) (f := f - 6) (b := 2 ::ₘ Xr) (c := Y')
                  hh1 (by clear * - hrhXY hX2 hYcs hk_eq hh1; omega)
                  (by clear * - hfd hrhXY hX2 hYcs hk_eq hh1; omega)
                  (by simp) (Multiset.card_pos.mp (by clear * - hY'_card hk_eq hYcs hX2 hh1; omega))
                  (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hXp x (hXr_eq ▸ Multiset.mem_add.mpr (Or.inr hx'))))
                  (fun y hy => (hY12 y (hY'_eq ▸ Multiset.mem_add.mpr (Or.inr hy))).1)
                  (by rw [Multiset.sum_cons]; omega) (by omega)
                  (by rw [Multiset.card_cons]; clear * - hrhXY hXr_card hY'_card; omega)
                rcases torus_T6_data with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hou₂⟩
                have hgl := hasR1_glue_torus_gen (d := d - 6) (f := f - 6)
                  (by clear * - hrhXY hX2 hYcs hk_eq hh1; omega)
                  (by clear * - hfd hrhXY hX2 hYcs hk_eq hh1; omega) hprev u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
                have hres := hasR1_cast (d' := d) (f' := f) (by omega) (by clear * - hrhXY hX2 hYcs hk_eq hh1; omega) hgl
                have hrep2_4 : Multiset.replicate 2 4 = (4 ::ₘ ({4} : Multiset ℕ)) := rfl
                have hrep3_2 : Multiset.replicate 3 2 = ({2, 2, 2} : Multiset ℕ) := rfl
                rw [show (2 + 2) ::ₘ (Xr + {4}) = X by rw [hXr_eq, hrep2_4]; simp only [← Multiset.singleton_add]; abel,
                  show Y' + {2, 2, 2} = Y by rw [add_comm, ← hrep3_2, ← hY'_eq]] at hres
                exact hres
          by_cases hc_le2 : ∀ y ∈ c, y ≤ 2
          · exact hdrop b c hb2 hc2 hbpos (fun y hy => ⟨hcpos y hy, hc_le2 y hy⟩) hbsum hcsum hrh
          · have hb_le2 : ∀ x ∈ b, x ≤ 2 := by
              intro x hx; by_contra hgt
              apply hc_le2; intro y hy; by_contra hgt2
              exact hge3 ⟨⟨x, hx, by omega⟩, ⟨y, hy, by omega⟩⟩
            exact hasR1_symm (hdrop c b hc2 hb2 hcpos (fun x hx => ⟨hbpos x hx, hb_le2 x hx⟩) hcsum hbsum (by omega))

/-- Torus drop helper for `hasR1Edge_23_s0` when `h ≥ 2`, `X ≥ 3`, and `Y` is all `2`s. -/
private lemma hasR1Edge_23_s0_torus_drop {d h w0 v0 : ℕ} {X Y : Multiset ℕ}
    (hh2 : 2 ≤ h) (hw2 : 2 ≤ w0) (hwv : w0 + v0 = 5)
    (hX3 : ∀ x ∈ X, 3 ≤ x) (hY2 : ∀ y ∈ Y, y = 2)
    (hXs : w0 + X.sum = d) (hYs : v0 + Y.sum = d)
    (hrhXY : X.card + Y.card + 2 * h + 1 = d)
    (ihXY : ∀ {d' h' : ℕ} {X' Y' : Multiset ℕ}, d' < d → 1 ≤ h' →
      (∀ x ∈ X', 1 ≤ x) → (∀ y ∈ Y', 1 ≤ y) →
      w0 + X'.sum = d' → v0 + Y'.sum = d' →
      (w0 ::ₘ X').card + (v0 ::ₘ Y').card + 2 * h' = d' + 1 →
      HasR1Edge d' d' (w0 ::ₘ X') (v0 ::ₘ Y') w0 v0) :
    HasR1Edge d d (w0 ::ₘ X) (v0 ::ₘ Y) w0 v0 := by
  have hYs_eq : Y.sum = 2 * Y.card := by
    rw [multiset_eq_replicate_of_all_eq hY2]; simp [mul_comm]
  have hYc_eq : Y.card = X.card + 2 * h + 1 - v0 := by clear * - hYs hYs_eq hrhXY; omega
  have hYcnt2 : Y.count 2 = Y.card := by
    conv_lhs => rw [multiset_eq_replicate_of_all_eq hY2]
    exact Multiset.count_replicate_self 2 Y.card
  by_cases h5 : ∃ w' ∈ X, 5 ≤ w'
  · rcases h5 with ⟨w', hw'_m, hw'5⟩
    obtain ⟨Xr, rfl⟩ := Multiset.exists_cons_of_mem hw'_m
    have hk2 : 2 ≤ Y.count 2 := by
      rw [Multiset.card_cons] at hYc_eq; clear * - hYc_eq hYcnt2 hh2 hw2 hwv; omega
    rcases multiset_sub_replicate (m := Y) (v := 2) (k := 2) hk2 with ⟨Y', hY'_eq⟩
    have hY'_card : Y'.card + 2 = Y.card := by
      have := congrArg Multiset.card hY'_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
    have hY'_sum : Y'.sum + 4 = Y.sum := by
      have := congrArg Multiset.sum hY'_eq; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
    have hprev := ihXY (d' := d - 4) (h' := h - 1) (X' := (w' - 4) ::ₘ Xr) (Y' := Y')
      (by rw [Multiset.sum_cons] at hXs; clear * - hXs hw'5; omega) (by clear * - hh2; omega)
      (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => by have := hX3 x (Multiset.mem_cons_of_mem hx'); omega))
      (fun y hy => by have := hY2 y (hY'_eq ▸ Multiset.mem_add.mpr (Or.inr hy)); omega)
      (by rw [Multiset.sum_cons] at hXs ⊢; clear * - hXs hw'5; omega) (by clear * - hYs hY'_sum; omega)
      (by simp only [Multiset.card_cons] at hrhXY ⊢; clear * - hrhXY hY'_card hh2; omega)
    rcases torus_T4_data with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hou₂⟩
    have hgl := hasR1Edge_glue_torus_preserve (d := d - 4) (f := d - 4)
      (by rw [Multiset.sum_cons] at hXs; clear * - hXs hw'5 hw2; omega) le_rfl
      hprev u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
    have hres := hasR1Edge_cast (d' := d) (f' := d)
      (by rw [Multiset.sum_cons] at hXs; clear * - hXs hw'5; omega)
      (by rw [Multiset.sum_cons] at hXs; clear * - hXs hw'5; omega) hgl
    have hrep2 : Multiset.replicate 2 2 = ({2, 2} : Multiset ℕ) := rfl
    rw [show w' - 4 + 4 = w' by omega, add_zero,
      show (v0 ::ₘ Y') + {2, 2} = v0 ::ₘ Y by rw [Multiset.cons_add, add_comm Y', ← hrep2, ← hY'_eq]] at hres
    exact hres
  · push Not at h5
    have hXle4 : ∀ x ∈ X, x ≤ 4 := fun x hx => by have := h5 x hx; omega
    have hXcs := multiset_card_sum_234 (fun x hx => by have := hX3 x hx; omega) hXle4
    have hX2z : X.count 2 = 0 := Multiset.count_eq_zero.mpr (fun hm => by have := hX3 2 hm; omega)
    have hbal : 2 * X.count 4 + X.count 3 = 4 * h - 3 := by
      clear * - hXcs hX2z hXs hYs hYs_eq hrhXY hwv hh2; omega
    by_cases hX3_ge : 3 ≤ X.count 3
    · rcases multiset_sub_replicate (m := X) (v := 3) (k := 3) hX3_ge with ⟨Xr, hXr_eq⟩
      have hXc3 : 3 ≤ X.card := by clear * - hXcs hX3_ge; omega
      have hk4 : 4 ≤ Y.count 2 := by clear * - hYc_eq hYcnt2 hXc3 hh2 hw2 hwv; omega
      rcases multiset_sub_replicate (m := Y) (v := 2) (k := 4) hk4 with ⟨Y', hY'_eq⟩
      have hXr_card : Xr.card + 3 = X.card := by
        have := congrArg Multiset.card hXr_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
      have hXr_sum : Xr.sum + 9 = X.sum := by
        have := congrArg Multiset.sum hXr_eq; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
      have hY'_card : Y'.card + 4 = Y.card := by
        have := congrArg Multiset.card hY'_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
      have hY'_sum : Y'.sum + 8 = Y.sum := by
        have := congrArg Multiset.sum hY'_eq; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
      have hprev := ihXY (d' := d - 8) (h' := h - 1) (X' := 1 ::ₘ Xr) (Y' := Y')
        (by clear * - hXs hXr_sum; omega) (by clear * - hh2; omega)
        (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => by have := hX3 x (hXr_eq ▸ Multiset.mem_add.mpr (Or.inr hx')); omega))
        (fun y hy => by have := hY2 y (hY'_eq ▸ Multiset.mem_add.mpr (Or.inr hy)); omega)
        (by rw [Multiset.sum_cons]; clear * - hXs hXr_sum; omega) (by clear * - hYs hY'_sum; omega)
        (by simp only [Multiset.card_cons]; clear * - hrhXY hXr_card hY'_card hh2; omega)
      rcases torus_T8_data with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hou₂⟩
      have hgl := hasR1Edge_glue_torus_preserve (d := d - 8) (f := d - 8)
        (by clear * - hXs hXr_sum; omega) le_rfl hprev u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
      have hres := hasR1Edge_cast (d' := d) (f' := d)
        (by clear * - hXs hXr_sum; omega) (by clear * - hXs hXr_sum; omega) hgl
      have hrep3 : Multiset.replicate 3 3 = (3 ::ₘ ({3, 3} : Multiset ℕ)) := rfl
      have hrep4 : Multiset.replicate 4 2 = ({2, 2, 2, 2} : Multiset ℕ) := rfl
      rw [show (1 + 2) ::ₘ (Xr + {3, 3}) = X by rw [hXr_eq, hrep3]; simp only [← Multiset.singleton_add]; abel,
        show (v0 ::ₘ Y') + {2, 2, 2, 2} = v0 ::ₘ Y by rw [Multiset.cons_add, add_comm Y', ← hrep4, ← hY'_eq]] at hres
      exact hres
    · have hX4_ge : 2 ≤ X.count 4 := by clear * - hbal hX3_ge hh2; omega
      rcases multiset_sub_replicate (m := X) (v := 4) (k := 2) hX4_ge with ⟨Xr, hXr_eq⟩
      have hXc2 : 2 ≤ X.card := by clear * - hXcs hX4_ge; omega
      have hk3 : 3 ≤ Y.count 2 := by clear * - hYc_eq hYcnt2 hXc2 hh2 hw2 hwv; omega
      rcases multiset_sub_replicate (m := Y) (v := 2) (k := 3) hk3 with ⟨Y', hY'_eq⟩
      have hXr_card : Xr.card + 2 = X.card := by
        have := congrArg Multiset.card hXr_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
      have hXr_sum : Xr.sum + 8 = X.sum := by
        have := congrArg Multiset.sum hXr_eq; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
      have hY'_card : Y'.card + 3 = Y.card := by
        have := congrArg Multiset.card hY'_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
      have hY'_sum : Y'.sum + 6 = Y.sum := by
        have := congrArg Multiset.sum hY'_eq; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
      have hprev := ihXY (d' := d - 6) (h' := h - 1) (X' := 2 ::ₘ Xr) (Y' := Y')
        (by clear * - hXs hXr_sum; omega) (by clear * - hh2; omega)
        (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => by have := hX3 x (hXr_eq ▸ Multiset.mem_add.mpr (Or.inr hx')); omega))
        (fun y hy => by have := hY2 y (hY'_eq ▸ Multiset.mem_add.mpr (Or.inr hy)); omega)
        (by rw [Multiset.sum_cons]; clear * - hXs hXr_sum; omega) (by clear * - hYs hY'_sum; omega)
        (by simp only [Multiset.card_cons]; clear * - hrhXY hXr_card hY'_card hh2; omega)
      rcases torus_T6_data with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hou₂⟩
      have hgl := hasR1Edge_glue_torus_preserve (d := d - 6) (f := d - 6)
        (by clear * - hXs hXr_sum; omega) le_rfl hprev u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
      have hres := hasR1Edge_cast (d' := d) (f' := d)
        (by clear * - hXs hXr_sum; omega) (by clear * - hXs hXr_sum; omega) hgl
      have hrep2_4 : Multiset.replicate 2 4 = (4 ::ₘ ({4} : Multiset ℕ)) := rfl
      have hrep3_2 : Multiset.replicate 3 2 = ({2, 2, 2} : Multiset ℕ) := rfl
      rw [show (2 + 2) ::ₘ (Xr + {4}) = X by rw [hXr_eq, hrep2_4]; simp only [← Multiset.singleton_add]; abel,
        show (v0 ::ₘ Y') + {2, 2, 2} = v0 ::ₘ Y by rw [Multiset.cons_add, add_comm Y', ← hrep3_2, ← hY'_eq]] at hres
      exact hres

/-- Marked `(2, 3)` edge for `s = 0`, `h ≥ 1`, all `d`. -/
private lemma hasR1Edge_23_s0 :
    ∀ (d : ℕ) {h : ℕ} {br cr : Multiset ℕ},
    1 ≤ h → (∀ x ∈ br, 1 ≤ x) → (∀ y ∈ cr, 1 ≤ y) →
    2 + br.sum = d → 3 + cr.sum = d →
    (2 ::ₘ br).card + (3 ::ₘ cr).card + 2 * h = d + 1 →
    HasR1Edge d d (2 ::ₘ br) (3 ::ₘ cr) 2 3 := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro h br cr hh hbrp hcrp hbs hcs hrh
    have hrh' : br.card + cr.card + 2 * h + 1 = d := by
      rw [Multiset.card_cons, Multiset.card_cons] at hrh; omega
    by_cases hstar : br = 0 ∨ cr = 0
    · rcases hstar with rfl | rfl
      · simp only [Multiset.sum_zero, add_zero] at hbs
        simp only [Multiset.card_zero] at hrh'
        omega
      · simp only [Multiset.sum_zero, add_zero] at hcs
        have hbr_ne : br ≠ 0 := by intro h0; subst h0; simp at hbs; omega
        have hbr1 : 1 ≤ br.card := Multiset.card_pos.mpr hbr_ne
        simp only [Multiset.card_zero] at hrh'
        omega
    · have hbr1 : 1 ≤ br.card := Multiset.card_pos.mpr (fun h0 => hstar (Or.inl h0))
      have hcr1 : 1 ≤ cr.card := Multiset.card_pos.mpr (fun h0 => hstar (Or.inr h0))
      -- Case 1: max(br) >= 3 and max(cr) >= 3 -> handle lift preserve
      by_cases h33 : (∃ w' ∈ br, 3 ≤ w') ∧ (∃ v' ∈ cr, 3 ≤ v')
      · rcases h33 with ⟨⟨w', hw'_m, hw'3⟩, ⟨v', hv'_m, hv'3⟩⟩
        obtain ⟨br', rfl⟩ := Multiset.exists_cons_of_mem hw'_m
        obtain ⟨cr', rfl⟩ := Multiset.exists_cons_of_mem hv'_m
        have hprev : HasR1Edge (d - 2) (d - 2) (2 ::ₘ (w' - 2) ::ₘ br') (3 ::ₘ (v' - 2) ::ₘ cr') 2 3 := by
          by_cases hh1 : h = 1
          · subst hh1
            have h1in : 1 ∈ (w' - 2) ::ₘ br' ∨ 1 ∈ (v' - 2) ::ₘ cr' := by
              by_contra hno; push Not at hno
              have hb2 : ∀ x ∈ (w' - 2) ::ₘ br', 2 ≤ x := fun x hx => by
                have hpos : 1 ≤ x :=
                  (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbrp x (Multiset.mem_cons_of_mem hx'))
                have hne : x ≠ 1 := fun heq => hno.1 (heq ▸ hx); omega
              have hc2 : ∀ y ∈ (v' - 2) ::ₘ cr', 2 ≤ y := fun y hy => by
                have hpos : 1 ≤ y :=
                  (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcrp y (Multiset.mem_cons_of_mem hy'))
                have hne : y ≠ 1 := fun heq => hno.2 (heq ▸ hy); omega
              have hs1 := multiset_sum_ge_mul_card hb2
              have hs2 := multiset_sum_ge_mul_card hc2
              rw [Multiset.sum_cons] at hbs hcs hs1 hs2
              simp only [Multiset.card_cons] at hrh' hs1 hs2
              omega
            have hmt := universal_multiTree_edgeAt (d - 2) (w := 2) (v := 3)
              (b_rem := (w' - 2) ::ₘ br') (c_rem := (v' - 2) ::ₘ cr')
              (by simp only [Multiset.card_cons] at hrh' ⊢; omega) (by omega) (by omega) (by omega)
              (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbrp x (Multiset.mem_cons_of_mem hx')))
              (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcrp y (Multiset.mem_cons_of_mem hy')))
              (by rw [Multiset.sum_cons] at hbs ⊢; omega)
              (by rw [Multiset.sum_cons] at hcs ⊢; omega)
              (by simp only [Multiset.card_cons] at hrh' ⊢; omega) h1in
            exact hasR1Edge_cast rfl (by simp only [Multiset.card_cons] at hrh' ⊢; omega)
              (hasR1Edge_of_multiTreeEdgeAt hmt)
          · exact ih (d - 2) (by omega) (h := h - 1) (br := (w' - 2) ::ₘ br') (cr := (v' - 2) ::ₘ cr')
              (by omega)
              (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbrp x (Multiset.mem_cons_of_mem hx')))
              (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcrp y (Multiset.mem_cons_of_mem hy')))
              (by rw [Multiset.sum_cons] at hbs ⊢; omega)
              (by rw [Multiset.sum_cons] at hcs ⊢; omega)
              (by simp only [Multiset.card_cons] at hrh' ⊢; omega)
        have hl := hasR1Edge_lift_handle_2_opA_preserve 0 (d := d - 2) (f := d - 2) (by omega) le_rfl hprev
        have hl' := hasR1Edge_cast (d' := d) (f' := d) (by omega) (by omega) hl
        rwa [show w' - 2 + 2 + 0 = w' by omega, show v' - 2 + 2 + 0 = v' by omega] at hl'
      -- Case 2: 1 in br -> lift_opB_preserve
      · by_cases h1b : 1 ∈ br
        · obtain ⟨br', rfl⟩ := Multiset.exists_cons_of_mem h1b
          have hv2 : ∃ v' ∈ cr, 2 ≤ v' := by
            by_contra hno; push Not at hno
            have h1c : ∀ y ∈ cr, y = 1 := fun y hy => by have := hcrp y hy; have := hno y hy; omega
            have hcs1 : cr.sum = cr.card := by rw [multiset_eq_replicate_of_all_eq h1c]; simp
            rw [Multiset.card_cons] at hrh'; omega
          rcases hv2 with ⟨v', hv'_m, hv'2⟩
          obtain ⟨cr', rfl⟩ := Multiset.exists_cons_of_mem hv'_m
          have hprev := ih (d - 1) (by omega) (h := h) (br := br') (cr := (v' - 1) ::ₘ cr') hh
            (fun x hx => hbrp x (Multiset.mem_cons_of_mem hx))
            (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcrp y (Multiset.mem_cons_of_mem hy')))
            (by rw [Multiset.sum_cons] at hbs; omega)
            (by rw [Multiset.sum_cons] at hcs ⊢; omega)
            (by simp only [Multiset.card_cons] at hrh' ⊢; omega)
          have hl := hasR1Edge_lift_opB_preserve (d := d - 1) (f := d - 1) (by omega) le_rfl hprev
          have hl' := hasR1Edge_cast (d' := d) (f' := d) (by omega) (by omega) hl
          rwa [show v' - 1 + 1 = v' by omega] at hl'
        -- Case 3: 1 in cr -> lift_opW_preserve (via symm + lift_opB_preserve)
        · by_cases h1c : 1 ∈ cr
          · obtain ⟨cr', rfl⟩ := Multiset.exists_cons_of_mem h1c
            have hw2 : ∃ w' ∈ br, 2 ≤ w' := by
              by_contra hno; push Not at hno
              have h1b' : ∀ x ∈ br, x = 1 := fun x hx => by have := hbrp x hx; have := hno x hx; omega
              have hbs1 : br.sum = br.card := by rw [multiset_eq_replicate_of_all_eq h1b']; simp
              rw [Multiset.card_cons] at hrh'; omega
            rcases hw2 with ⟨w', hw'_m, hw'2⟩
            obtain ⟨br', rfl⟩ := Multiset.exists_cons_of_mem hw'_m
            have hprev := ih (d - 1) (by omega) (h := h) (br := (w' - 1) ::ₘ br') (cr := cr') hh
              (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbrp x (Multiset.mem_cons_of_mem hx')))
              (fun y hy => hcrp y (Multiset.mem_cons_of_mem hy))
              (by rw [Multiset.sum_cons] at hbs ⊢; omega)
              (by rw [Multiset.sum_cons] at hcs; omega)
              (by simp only [Multiset.card_cons] at hrh' ⊢; omega)
            have hl := hasR1Edge_symm (hasR1Edge_lift_opB_preserve (d := d - 1) (f := d - 1) (by omega) le_rfl (hasR1Edge_symm hprev))
            have hl' := hasR1Edge_cast (d' := d) (f' := d) (by omega) (by omega) hl
            rwa [show w' - 1 + 1 = w' by omega] at hl'
          -- Now br >= 2, cr >= 2, and one of br, cr is supported on {2}
          · have hbr2 : ∀ x ∈ br, 2 ≤ x := fun x hx => by
              have := hbrp x hx; have hn : x ≠ 1 := fun heq => h1b (heq ▸ hx); omega
            have hcr2 : ∀ y ∈ cr, 2 ≤ y := fun y hy => by
              have := hcrp y hy; have hn : y ≠ 1 := fun heq => h1c (heq ▸ hy); omega
            by_cases hcr_all2 : ∀ y ∈ cr, y = 2
            · by_cases h2b : 2 ∈ br
              · obtain ⟨br', rfl⟩ := Multiset.exists_cons_of_mem h2b
                have hcr_ge2 : 2 ≤ cr.card := by
                  by_contra hlt
                  have hcr1' : cr.card = 1 := by omega
                  have hcs_eq : cr.sum = 2 := by
                    rw [multiset_eq_replicate_of_all_eq hcr_all2, hcr1']; rfl
                  have hd5 : d = 5 := by omega
                  rw [Multiset.sum_cons] at hbs
                  have hbr'_ne : br' ≠ 0 := by intro h0; subst h0; simp at hbs; omega
                  rcases Multiset.exists_mem_of_ne_zero hbr'_ne with ⟨x, hx⟩
                  have hx2 := hbr2 x (Multiset.mem_cons_of_mem hx)
                  have hxle := Multiset.le_sum_of_mem hx
                  omega
                have hcr_cnt : 2 ≤ cr.count 2 := by
                  rw [multiset_eq_replicate_of_all_eq hcr_all2, Multiset.count_replicate_self]; exact hcr_ge2
                rcases multiset_sub_replicate (m := cr) (v := 2) (k := 2) hcr_cnt with ⟨cr'', hcr_eq⟩
                have hrep2 : Multiset.replicate 2 2 = (2 ::ₘ 2 ::ₘ (0 : Multiset ℕ)) := rfl
                rw [hrep2, Multiset.cons_add, Multiset.cons_add, zero_add] at hcr_eq
                subst hcr_eq
                have hprev := ih (d - 2) (by omega) (h := h) (br := br') (cr := 2 ::ₘ cr'') hh
                  (fun x hx => hbrp x (Multiset.mem_cons_of_mem hx))
                  (fun y hy => hcrp y (Multiset.mem_cons_of_mem hy))
                  (by rw [Multiset.sum_cons] at hbs; omega)
                  (by rw [Multiset.sum_cons] at hcs; omega)
                  (by simp only [Multiset.card_cons] at hrh' ⊢; omega)
                exact hasR1Edge_cast (by omega) (by omega) (hasR1Edge_subdiv_z2_preserve hprev)
              · have hbr3 : ∀ x ∈ br, 3 ≤ x := fun x hx => by
                  have := hbr2 x hx; have hn : x ≠ 2 := fun heq => h2b (heq ▸ hx); omega
                by_cases hh1 : h = 1
                · subst hh1
                  have hcs_eq : cr.sum = 2 * cr.card := by
                    rw [multiset_eq_replicate_of_all_eq hcr_all2]; simp [mul_comm]
                  have hbr_ge := multiset_sum_ge_mul_card hbr3
                  have hbr_c1 : br.card = 1 := by clear * - hbr_ge hbs hcs hcs_eq hrh' hbr1; omega
                  have hcr_c1 : cr.card = 1 := by clear * - hbr_ge hbs hcs hcs_eq hrh' hbr_c1; omega
                  have hd5 : d = 5 := by clear * - hcs hcs_eq hcr_c1; omega
                  rcases Multiset.card_eq_one.mp hbr_c1 with ⟨x, rfl⟩
                  rcases Multiset.card_eq_one.mp hcr_c1 with ⟨y, rfl⟩
                  have hx3 : x = 3 := by simp [hd5] at hbs; omega
                  have hy2 : y = 2 := by simp [hd5] at hcs; omega
                  subst hx3; subst hy2
                  exact hasR1Edge_cast hd5.symm hd5.symm hasR1Edge_T5_23
                · exact hasR1Edge_23_s0_torus_drop (w0 := 2) (v0 := 3) (by omega) (by omega) (by omega) hbr3 hcr_all2 hbs hcs hrh'
                    (fun hlt hh' hXp hYp hXs' hYs' hrh' => ih _ hlt hh' hXp hYp hXs' hYs' hrh')
            · -- br must be supported on {2}
              have hbr_all2 : ∀ x ∈ br, x = 2 := by
                intro x hx; by_contra hne
                have hx3 : 3 ≤ x := by have := hbr2 x hx; omega
                apply hcr_all2; intro y hy; by_contra hne2
                have hy3 : 3 ≤ y := by have := hcr2 y hy; omega
                exact h33 ⟨⟨x, hx, hx3⟩, ⟨y, hy, hy3⟩⟩
              by_cases h2c : 2 ∈ cr
              · obtain ⟨cr', rfl⟩ := Multiset.exists_cons_of_mem h2c
                have hbr_ge2 : 2 ≤ br.card := by
                  by_contra hlt
                  have hbr1' : br.card = 1 := by omega
                  have hbs_eq : br.sum = 2 := by
                    rw [multiset_eq_replicate_of_all_eq hbr_all2, hbr1']; rfl
                  have hd4 : d = 4 := by omega
                  rw [Multiset.sum_cons] at hcs; omega
                have hbr_cnt : 2 ≤ br.count 2 := by
                  rw [multiset_eq_replicate_of_all_eq hbr_all2, Multiset.count_replicate_self]; exact hbr_ge2
                rcases multiset_sub_replicate (m := br) (v := 2) (k := 2) hbr_cnt with ⟨br'', hbr_eq⟩
                have hrep2 : Multiset.replicate 2 2 = (2 ::ₘ 2 ::ₘ (0 : Multiset ℕ)) := rfl
                rw [hrep2, Multiset.cons_add, Multiset.cons_add, zero_add] at hbr_eq
                subst hbr_eq
                have hprev := ih (d - 2) (by omega) (h := h) (br := 2 ::ₘ br'') (cr := cr') hh
                  (fun x hx => hbrp x (Multiset.mem_cons_of_mem hx))
                  (fun y hy => hcrp y (Multiset.mem_cons_of_mem hy))
                  (by rw [Multiset.sum_cons] at hbs; omega)
                  (by rw [Multiset.sum_cons] at hcs; omega)
                  (by simp only [Multiset.card_cons] at hrh' ⊢; omega)
                exact hasR1Edge_cast (by omega) (by omega)
                  (hasR1Edge_symm (hasR1Edge_subdiv_z2_preserve (hasR1Edge_symm hprev)))
              · have hcr3 : ∀ y ∈ cr, 3 ≤ y := fun y hy => by
                  have := hcr2 y hy; have hn : y ≠ 2 := fun heq => h2c (heq ▸ hy); omega
                by_cases hh1 : h = 1
                · subst hh1
                  have hbs_eq : br.sum = 2 * br.card := by
                    rw [multiset_eq_replicate_of_all_eq hbr_all2]; simp [mul_comm]
                  have hcr_ge := multiset_sum_ge_mul_card hcr3
                  have hcr_c1 : cr.card = 1 := by clear * - hcr_ge hbs hcs hbs_eq hrh' hcr1; omega
                  have hbr_c2 : br.card = 2 := by clear * - hcr_ge hbs hcs hbs_eq hrh' hcr_c1; omega
                  have hd6 : d = 6 := by clear * - hbs hbs_eq hbr_c2; omega
                  rcases Multiset.card_eq_one.mp hcr_c1 with ⟨y, rfl⟩
                  have hy3 : y = 3 := by simp [hd6] at hcs; omega
                  subst hy3
                  have hbr_eq : br = {2, 2} := by
                    rw [multiset_eq_replicate_of_all_eq hbr_all2, hbr_c2]; rfl
                  subst hbr_eq
                  exact hasR1Edge_cast hd6.symm hd6.symm hasR1Edge_T6_33
                · exact hasR1Edge_symm (hasR1Edge_23_s0_torus_drop (d := d) (h := h) (w0 := 3) (v0 := 2) (by omega) (by omega) (by omega) hcr3 hbr_all2 hcs hbs
                    (by omega) (fun hlt hh' hXp hYp hXs' hYs' hrh' =>
                      hasR1Edge_symm (ih _ hlt hh' hYp hXp hYs' hXs' (by omega))))

/-- Marked `(2, 2)` edge for `h ≥ 1`, all `2 ≤ f ≤ d`. -/
private lemma hasR1Edge_22 :
    ∀ (d : ℕ) {h f : ℕ} {br cr : Multiset ℕ},
    1 ≤ h → 2 ≤ f → f ≤ d →
    (∀ x ∈ br, 1 ≤ x) → (∀ y ∈ cr, 1 ≤ y) →
    2 + br.sum = d → 2 + cr.sum = d →
    (2 ::ₘ br).card + (2 ::ₘ cr).card + 2 * h = f + 1 →
    HasR1Edge d f (2 ::ₘ br) (2 ::ₘ cr) 2 2 := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro h f br cr hh hf2 hfd hbrp hcrp hbs hcs hrh
    have hrh' : br.card + cr.card + 2 * h + 1 = f := by
      rw [Multiset.card_cons, Multiset.card_cons] at hrh; omega
    by_cases hstar : br = 0 ∨ cr = 0
    · rcases hstar with rfl | rfl
      · simp at hbs; omega
      · simp at hcs; omega
    · have hbr1 : 1 ≤ br.card := Multiset.card_pos.mpr (fun h0 => hstar (Or.inl h0))
      have hcr1 : 1 ≤ cr.card := Multiset.card_pos.mpr (fun h0 => hstar (Or.inr h0))
      -- Case 1: s = 0 and (2 in br or 2 in cr) -> subdiv_z2_add_y2 creates (2, 2)!
      by_cases hs2 : f = d ∧ (2 ∈ cr ∨ 2 ∈ br)
      · rcases hs2 with ⟨hfd_eq, h2c | h2b⟩
        · obtain ⟨cr', rfl⟩ := Multiset.exists_cons_of_mem h2c
          have hplain := hasR1_universal h (d := d - 2) (f := d - 2) (b := br) (c := 2 ::ₘ cr')
            hh (by omega) le_rfl (fun h0 => hstar (Or.inl h0)) (by simp)
            hbrp hcrp (by omega) (by omega) (by omega)
          exact hasR1Edge_cast (by omega) (by omega) (hasR1Edge_subdiv_z2_create22 hplain)
        · obtain ⟨br', rfl⟩ := Multiset.exists_cons_of_mem h2b
          have hplain := hasR1_universal h (d := d - 2) (f := d - 2) (b := cr) (c := 2 ::ₘ br')
            hh (by omega) le_rfl (fun h0 => hstar (Or.inr h0)) (by simp)
            hcrp hbrp (by omega) (by omega) (by omega)
          exact hasR1Edge_cast (by omega) (by omega) (hasR1Edge_symm (hasR1Edge_subdiv_z2_create22 hplain))
      -- Case 2: 1 in br -> lift_opB_preserve
      · by_cases h1b : 1 ∈ br
        · obtain ⟨br', rfl⟩ := Multiset.exists_cons_of_mem h1b
          have hv2 : ∃ v' ∈ cr, 2 ≤ v' := by
            by_contra hno; push Not at hno
            have h1c : ∀ y ∈ cr, y = 1 := fun y hy => by have := hcrp y hy; have := hno y hy; omega
            have hcs1 : cr.sum = cr.card := by rw [multiset_eq_replicate_of_all_eq h1c]; simp
            rw [Multiset.card_cons] at hrh'; omega
          rcases hv2 with ⟨v', hv'_m, hv'2⟩
          obtain ⟨cr', rfl⟩ := Multiset.exists_cons_of_mem hv'_m
          have hprev := ih (d - 1) (by omega) (h := h) (f := f - 1) (br := br') (cr := (v' - 1) ::ₘ cr')
            hh (by rw [Multiset.card_cons, Multiset.card_cons] at hrh'; omega) (by omega)
            (fun x hx => hbrp x (Multiset.mem_cons_of_mem hx))
            (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcrp y (Multiset.mem_cons_of_mem hy')))
            (by rw [Multiset.sum_cons] at hbs; omega)
            (by rw [Multiset.sum_cons] at hcs ⊢; omega)
            (by simp only [Multiset.card_cons] at hrh' ⊢; omega)
          have hl := hasR1Edge_lift_opB_preserve (d := d - 1) (f := f - 1)
            (by rw [Multiset.card_cons, Multiset.card_cons] at hrh'; omega) (by omega) hprev
          have hl' := hasR1Edge_cast (d' := d) (f' := f) (by omega) (by omega) hl
          rwa [show v' - 1 + 1 = v' by omega] at hl'
        -- Case 3: 1 in cr -> lift_opW_preserve
        · by_cases h1c : 1 ∈ cr
          · obtain ⟨cr', rfl⟩ := Multiset.exists_cons_of_mem h1c
            have hw2 : ∃ w' ∈ br, 2 ≤ w' := by
              by_contra hno; push Not at hno
              have h1b' : ∀ x ∈ br, x = 1 := fun x hx => by have := hbrp x hx; have := hno x hx; omega
              have hbs1 : br.sum = br.card := by rw [multiset_eq_replicate_of_all_eq h1b']; simp
              rw [Multiset.card_cons] at hrh'; omega
            rcases hw2 with ⟨w', hw'_m, hw'2⟩
            obtain ⟨br', rfl⟩ := Multiset.exists_cons_of_mem hw'_m
            have hprev := ih (d - 1) (by omega) (h := h) (f := f - 1) (br := (w' - 1) ::ₘ br') (cr := cr')
              hh (by rw [Multiset.card_cons, Multiset.card_cons] at hrh'; omega) (by omega)
              (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbrp x (Multiset.mem_cons_of_mem hx')))
              (fun y hy => hcrp y (Multiset.mem_cons_of_mem hy))
              (by rw [Multiset.sum_cons] at hbs ⊢; omega)
              (by rw [Multiset.sum_cons] at hcs; omega)
              (by simp only [Multiset.card_cons] at hrh' ⊢; omega)
            have hl := hasR1Edge_symm (hasR1Edge_lift_opB_preserve (d := d - 1) (f := f - 1)
              (by rw [Multiset.card_cons, Multiset.card_cons] at hrh'; omega) (by omega) (hasR1Edge_symm hprev))
            have hl' := hasR1Edge_cast (d' := d) (f' := f) (by omega) (by omega) hl
            rwa [show w' - 1 + 1 = w' by omega] at hl'
          -- Now br >= 2, cr >= 2
          · have hbr2 : ∀ x ∈ br, 2 ≤ x := fun x hx => by
              have := hbrp x hx; have hn : x ≠ 1 := fun heq => h1b (heq ▸ hx); omega
            have hcr2 : ∀ y ∈ cr, 2 ≤ y := fun y hy => by
              have := hcrp y hy; have hn : y ≠ 1 := fun heq => h1c (heq ▸ hy); omega
            -- Case 4: 2 in cr or 2 in br (so s >= 1, and other side has >= 3!) -> lift_opWA_preserve
            by_cases h2in : 2 ∈ cr ∨ 2 ∈ br
            · have hs1 : f < d := by
                by_contra hge; exact hs2 ⟨by omega, h2in⟩
              have hwa_step : ∀ (X Y : Multiset ℕ), 1 ≤ X.card → 1 ≤ Y.card →
                  (∀ x ∈ X, 2 ≤ x) → (∀ y ∈ Y, 2 ≤ y) →
                  2 + X.sum = d → 2 + Y.sum = d →
                  X.card + Y.card + 2 * h + 1 = f → (∃ w' ∈ X, 3 ≤ w') → 2 ∈ Y →
                  HasR1Edge d f (2 ::ₘ X) (2 ::ₘ Y) 2 2 := by
                intro X Y hX1 hY1 hX2 hY2 hXs hYs hrhXY hX3 h2Y
                rcases hX3 with ⟨w', hw'_m, hw'3⟩
                obtain ⟨Xr, rfl⟩ := Multiset.exists_cons_of_mem hw'_m
                obtain ⟨Yr, rfl⟩ := Multiset.exists_cons_of_mem h2Y
                have hprev : HasR1Edge (d - 2) (f - 1) (2 ::ₘ (w' - 2) ::ₘ Xr) (2 ::ₘ Yr) 2 2 := by
                  by_cases hYr0 : Yr = 0
                  · subst hYr0; simp at hYs; omega
                  · exact ih (d - 2) (by omega) (h := h) (f := f - 1) (br := (w' - 2) ::ₘ Xr) (cr := Yr)
                      hh (by rw [Multiset.card_cons, Multiset.card_cons] at hrhXY; omega) (by omega)
                      (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => by have := hX2 x (Multiset.mem_cons_of_mem hx'); omega))
                      (fun y hy => by have := hY2 y (Multiset.mem_cons_of_mem hy); omega)
                      (by rw [Multiset.sum_cons] at hXs ⊢; omega)
                      (by rw [Multiset.sum_cons] at hYs; omega)
                      (by simp only [Multiset.card_cons] at hrhXY ⊢; omega)
                have hl := hasR1Edge_lift_opWA_preserve (d := d - 2) (f := f - 1)
                  (by rw [Multiset.card_cons, Multiset.card_cons] at hrhXY; omega) (by omega) hprev
                have hl' := hasR1Edge_cast (d' := d) (f' := f) (by omega) (by omega) hl
                rwa [show w' - 2 + 2 = w' by omega] at hl'
              have hpair : ((∃ w' ∈ br, 3 ≤ w') ∧ 2 ∈ cr) ∨ ((∃ v' ∈ cr, 3 ≤ v') ∧ 2 ∈ br) := by
                have hnot_both2 : ¬ ((∀ x ∈ br, x = 2) ∧ (∀ y ∈ cr, y = 2)) := by
                  rintro ⟨h1, h2⟩
                  have hbs2 : br.sum = 2 * br.card := by rw [multiset_eq_replicate_of_all_eq h1]; simp [mul_comm]
                  have hcs2 : cr.sum = 2 * cr.card := by rw [multiset_eq_replicate_of_all_eq h2]; simp [mul_comm]
                  omega
                rcases h2in with h2c | h2b
                · by_cases h3b : ∃ w' ∈ br, 3 ≤ w'
                  · exact Or.inl ⟨h3b, h2c⟩
                  · push Not at h3b
                    have hbr_all2 : ∀ x ∈ br, x = 2 := fun x hx => by have := hbr2 x hx; have := h3b x hx; omega
                    have h2b : 2 ∈ br := by
                      rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hbr1) with ⟨x, hx⟩
                      exact hbr_all2 x hx ▸ hx
                    have h3c : ∃ v' ∈ cr, 3 ≤ v' := by
                      by_contra hno; push Not at hno
                      exact hnot_both2 ⟨hbr_all2, fun y hy => by have := hcr2 y hy; have := hno y hy; omega⟩
                    exact Or.inr ⟨h3c, h2b⟩
                · by_cases h3c : ∃ v' ∈ cr, 3 ≤ v'
                  · exact Or.inr ⟨h3c, h2b⟩
                  · push Not at h3c
                    have hcr_all2 : ∀ y ∈ cr, y = 2 := fun y hy => by have := hcr2 y hy; have := h3c y hy; omega
                    have h2c : 2 ∈ cr := by
                      rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hcr1) with ⟨y, hy⟩
                      exact hcr_all2 y hy ▸ hy
                    have h3b : ∃ w' ∈ br, 3 ≤ w' := by
                      by_contra hno; push Not at hno
                      exact hnot_both2 ⟨fun x hx => by have := hbr2 x hx; have := hno x hx; omega, hcr_all2⟩
                    exact Or.inl ⟨h3b, h2c⟩
              rcases hpair with ⟨h3b, h2c⟩ | ⟨h3c, h2b⟩
              · exact hwa_step br cr hbr1 hcr1 hbr2 hcr2 hbs hcs hrh' h3b h2c
              · exact hasR1Edge_symm (hwa_step cr br hcr1 hbr1 hcr2 hbr2 hcs hbs (by omega) h3c h2b)
            -- Case 5: ALL of br >= 3 and ALL of cr >= 3!
            · push Not at h2in
              have hbr3 : ∀ x ∈ br, 3 ≤ x := fun x hx => by
                have := hbr2 x hx; have hn : x ≠ 2 := fun heq => h2in.2 (heq ▸ hx); omega
              have hcr3 : ∀ y ∈ cr, 3 ≤ y := fun y hy => by
                have := hcr2 y hy; have hn : y ≠ 2 := fun heq => h2in.1 (heq ▸ hy); omega
              rcases multiset_min_exists (Multiset.card_pos.mp hbr1) with ⟨mb, hmb_m, hmb_min⟩
              rcases multiset_min_exists (Multiset.card_pos.mp hcr1) with ⟨mc, hmc_m, hmc_min⟩
              have hmb3 : 3 ≤ mb := hbr3 mb hmb_m
              have hmc3 : 3 ≤ mc := hcr3 mc hmc_m
              by_cases hh2 : 2 ≤ h
              · obtain ⟨br', rfl⟩ := Multiset.exists_cons_of_mem hmb_m
                obtain ⟨cr', rfl⟩ := Multiset.exists_cons_of_mem hmc_m
                have hprev := ih (d - 2) (by omega) (h := h - 1) (f := f - 2)
                  (br := (mb - 2) ::ₘ br') (cr := (mc - 2) ::ₘ cr')
                  (by omega) (by rw [Multiset.card_cons, Multiset.card_cons] at hrh'; omega) (by omega)
                  (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => by have := hbr3 x (Multiset.mem_cons_of_mem hx'); omega))
                  (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => by have := hcr3 y (Multiset.mem_cons_of_mem hy'); omega))
                  (by rw [Multiset.sum_cons] at hbs ⊢; omega)
                  (by rw [Multiset.sum_cons] at hcs ⊢; omega)
                  (by simp only [Multiset.card_cons] at hrh' ⊢; omega)
                have hl := hasR1Edge_lift_handle_2_opA_preserve 0 (d := d - 2) (f := f - 2)
                  (by rw [Multiset.card_cons, Multiset.card_cons] at hrh'; omega) (by omega) hprev
                have hl' := hasR1Edge_cast (d' := d) (f' := f) (by omega) (by omega) hl
                rwa [show mb - 2 + 2 + 0 = mb by omega, show mc - 2 + 2 + 0 = mc by omega] at hl'
              · -- h = 1: WLOG mb <= mc; then t = mb - 3 <= d - f unconditionally!
                have hh1 : h = 1 := by omega
                subst hh1
                have hsolve : ∀ (X Y : Multiset ℕ) (m1 m2 : ℕ),
                    1 ≤ X.card → 1 ≤ Y.card → m1 ∈ X → m2 ∈ Y →
                    (∀ x ∈ X, m1 ≤ x) → (∀ y ∈ Y, m2 ≤ y) →
                    3 ≤ m1 → m1 ≤ m2 → 2 + X.sum = d → 2 + Y.sum = d →
                    X.card + Y.card + 3 = f → HasR1Edge d f (2 ::ₘ X) (2 ::ₘ Y) 2 2 := by
                  intro X Y m1 m2 hX1 hY1 hm1_m hm2_m hm1_min hm2_min hm1_3 hm12 hXs hYs hrhXY
                  obtain ⟨Xr, rfl⟩ := Multiset.exists_cons_of_mem hm1_m
                  obtain ⟨Yr, rfl⟩ := Multiset.exists_cons_of_mem hm2_m
                  set t := m1 - 3
                  have hXge := multiset_sum_ge_mul_card hm1_min
                  have hYge := multiset_sum_ge_mul_card (fun y hy => hm12.trans (hm2_min y hy))
                  have ht_le : t ≤ d - f := by
                    have hK2 : 2 ≤ (m1 ::ₘ Xr).card + (m2 ::ₘ Yr).card := by omega
                    have hm1_eq : m1 = t + 3 := by omega
                    have hle2 : 2 * (t + f) ≤ 2 * d := by
                      nlinarith only [hXge, hYge, hXs, hYs, hrhXY, hK2, hm1_eq]
                    omega
                  have hmt := universal_multiTree_edgeAt (d - 2 - t) (w := 2) (v := 2)
                    (b_rem := 1 ::ₘ Xr) (c_rem := (m2 - m1 + 1) ::ₘ Yr)
                    (by simp only [Multiset.card_cons] at hrhXY ⊢; omega) (by omega) (by omega) (by omega)
                    (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => by have := hm1_min x (Multiset.mem_cons_of_mem hx'); omega))
                    (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => by have := hm2_min y (Multiset.mem_cons_of_mem hy'); omega))
                    (by rw [Multiset.sum_cons] at hXs ⊢; omega)
                    (by rw [Multiset.sum_cons] at hYs ⊢; omega)
                    (by simp only [Multiset.card_cons] at hrhXY ⊢; omega)
                    (Or.inl (Multiset.mem_cons_self 1 Xr))
                  have hr0 : HasR1Edge (d - 2 - t) (f - 2) (2 ::ₘ 1 ::ₘ Xr) (2 ::ₘ (m2 - m1 + 1) ::ₘ Yr) 2 2 :=
                    hasR1Edge_cast rfl (by simp only [Multiset.card_cons] at hrhXY ⊢; omega)
                      (hasR1Edge_of_multiTreeEdgeAt hmt)
                  have hl := hasR1Edge_lift_handle_2_opA_preserve t (d := d - 2 - t) (f := f - 2)
                    (by simp only [Multiset.card_cons] at hrhXY; omega) (by omega) hr0
                  have hl' := hasR1Edge_cast (d' := d) (f' := f) (by omega) (by omega) hl
                  rwa [show 1 + 2 + t = m1 by omega, show m2 - m1 + 1 + 2 + t = m2 by omega] at hl'
                by_cases hle_m : mb ≤ mc
                · exact hsolve br cr mb mc hbr1 hcr1 hmb_m hmc_m hmb_min hmc_min hmb3 hle_m hbs hcs hrh'
                · exact hasR1Edge_symm (hsolve cr br mc mb hcr1 hbr1 hmc_m hmb_m hmc_min hmb_min hmc3
                    (by omega) hcs hbs (by omega))

/-- Universal Higher-Genus Marked-Edge Theorem: every higher-genus (`h ≥ 1`) single-non-digon
    profile `(d, f, w ::ₘ br, v ::ₘ cr)` with `2 ≤ f ≤ d`, `w, v ≥ 1`, `(w, v) ≠ (1, 1)` admits a
    transitive realization with a marked `(w, v)` edge (unconditionally for ALL `s ≥ 0`, ALL `gcd`). -/
private lemma hasR1Edge_universal {d h f w v : ℕ} {br cr : Multiset ℕ}
    (hh : 1 ≤ h) (hf2 : 2 ≤ f) (hfd : f ≤ d)
    (hw1 : 1 ≤ w) (hv1 : 1 ≤ v) (hwv3 : 3 ≤ w + v)
    (hbrp : ∀ x ∈ br, 1 ≤ x) (hcrp : ∀ y ∈ cr, 1 ≤ y)
    (hbs : w + br.sum = d) (hcs : v + cr.sum = d)
    (hrh : (w ::ₘ br).card + (v ::ₘ cr).card + 2 * h = f + 1) :
    HasR1Edge d f (w ::ₘ br) (v ::ₘ cr) w v := by
  have hrh' : br.card + cr.card + 2 * h + 1 = f := by
    rw [Multiset.card_cons, Multiset.card_cons] at hrh; omega
  -- Case 0: star (br = 0 or cr = 0)
  by_cases hstar : br = 0 ∨ cr = 0
  · rcases hstar with rfl | rfl
    · have hwd : w = d := by simpa using hbs
      subst hwd
      exact hasR1Edge_of_star_left (hasR1_universal h hh hf2 hfd (by simp) (by simp)
        (fun x hx => by rw [Multiset.mem_singleton.mp hx]; exact hw1)
        (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h' => by omega) (fun hy' => hcrp y hy'))
        (by simp) (by simpa using hcs) (by exact hrh))
    · have hvd : v = d := by simpa using hcs
      subst hvd
      exact hasR1Edge_symm (hasR1Edge_of_star_left (hasR1_universal h hh hf2 hfd (by simp) (by simp)
        (fun y hy => by rw [Multiset.mem_singleton.mp hy]; exact hv1)
        (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h' => by omega) (fun hx' => hbrp x hx'))
        (by simp) (by simpa using hbs) (by rw [add_comm ({v} : Multiset ℕ).card]; exact hrh)))
  · have hbr_ne : br ≠ 0 := fun h0 => hstar (Or.inl h0)
    have hcr_ne : cr ≠ 0 := fun h0 => hstar (Or.inr h0)
    have hbr1 : 1 ≤ br.card := Multiset.card_pos.mpr hbr_ne
    have hcr1 : 1 ≤ cr.card := Multiset.card_pos.mpr hcr_ne
    -- Case 1: w = 1 or v = 1
    by_cases hw_eq1 : w = 1
    · subst hw_eq1
      have hplain := hasR1_universal h (d := d - 1) (f := f - 1) (b := br) (c := (v - 1) ::ₘ cr)
        hh (by omega) (by omega) hbr_ne (by simp) hbrp
        (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcrp y hy'))
        (by omega) (by rw [Multiset.sum_cons]; omega)
        (by rw [Multiset.card_cons]; omega)
      have hl := hasR1_lift_opB (d := d - 1) (f := f - 1) (by omega) (by omega) hplain
      have hl' := hasR1Edge_cast (d' := d) (f' := f) (by omega) (by omega) hl
      rwa [show v - 1 + 1 = v by omega] at hl'
    · by_cases hv_eq1 : v = 1
      · subst hv_eq1
        have hplain := hasR1_universal h (d := d - 1) (f := f - 1) (b := cr) (c := (w - 1) ::ₘ br)
          hh (by omega) (by omega) hcr_ne (by simp) hcrp
          (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbrp x hx'))
          (by omega) (by rw [Multiset.sum_cons]; omega)
          (by rw [Multiset.card_cons]; omega)
        have hl := hasR1Edge_symm (hasR1_lift_opB (d := d - 1) (f := f - 1) (by omega) (by omega) hplain)
        have hl' := hasR1Edge_cast (d' := d) (f' := f) (by omega) (by omega) hl
        rwa [show w - 1 + 1 = w by omega] at hl'
      -- Now w >= 2 and v >= 2
      · by_cases h33 : 3 ≤ w ∧ 3 ≤ v
        · rcases h33 with ⟨hw3, hv3⟩
          by_cases hh2 : 2 ≤ h
          · have hplain := hasR1_universal (h - 1) (d := d - 2) (f := f - 2)
              (b := (w - 2) ::ₘ br) (c := (v - 2) ::ₘ cr)
              (by omega) (by omega) (by omega) (by simp) (by simp)
              (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbrp x hx'))
              (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcrp y hy'))
              (by rw [Multiset.sum_cons]; omega) (by rw [Multiset.sum_cons]; omega)
              (by simp only [Multiset.card_cons]; omega)
            have hl := hasR1_lift_handle_2_gen (d := d - 2) (f := f - 2) (by omega) (by omega) hplain
            have hl' := hasR1Edge_cast (d' := d) (f' := f) (by omega) (by omega) hl
            rwa [show w - 2 + 2 = w by omega, show v - 2 + 2 = v by omega] at hl'
          · -- h = 1, w >= 3, v >= 3: coprime dichotomy between (w-2, v-2) and (w-3, v-3)!
            have hh1 : h = 1 := by omega
            subst hh1
            set B1 := (w - 2) ::ₘ br
            set C1 := (v - 2) ::ₘ cr
            set g1 := (B1 + C1).gcd
            set K := br.card + cr.card + 1
            have hR4a : g1 * K ≤ d - 2 → HasR1Edge d f (w ::ₘ br) (v ::ₘ cr) w v := fun hgd => by
              have hmt := universal_multiTree (B1.card + C1.card) (d := d - 2) rfl
                (by simp [B1]) (by simp [C1])
                (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbrp x hx'))
                (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcrp y hy'))
                (by simp [B1]; omega) (by simp [C1]; omega)
                (by rw [show B1.card + C1.card - 1 = K by simp only [B1, C1, K, Multiset.card_cons]; omega]; exact hgd)
              have hr0 : HasR1 (d - 2) (f - 2) B1 C1 :=
                hasR1_cast rfl (by simp only [B1, C1, Multiset.card_cons]; omega) (hasR1_of_multiTree hmt)
              have hl := hasR1_lift_handle_2_gen (d := d - 2) (f := f - 2) (by omega) (by omega) hr0
              have hl' := hasR1Edge_cast (d' := d) (f' := f) (by omega) (by omega) hl
              rwa [show w - 2 + 2 = w by omega, show v - 2 + 2 = v by omega] at hl'
            by_cases hg1_le : g1 * K ≤ d - 2
            · exact hR4a hg1_le
            · have hg1_ge2 : 2 ≤ g1 := by
                by_contra hlt
                have hg1_pos : 0 < g1 := multiset_gcd_pos (by simp [B1]) (fun x hx => by
                  rcases Multiset.mem_add.mp hx with h | h
                  · exact (Multiset.mem_cons.mp h).elim (fun h' => by omega) (fun hx' => hbrp x hx')
                  · exact (Multiset.mem_cons.mp h).elim (fun h' => by omega) (fun hy' => hcrp x hy'))
                have : g1 = 1 := by omega
                rw [this, one_mul] at hg1_le; omega
              have hw4 : 4 ≤ w := by
                have : g1 ≤ w - 2 := dvd_le_of_pos (by omega) (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self (w - 2) br))))
                omega
              have hv4 : 4 ≤ v := by
                have : g1 ≤ v - 2 := dvd_le_of_pos (by omega) (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self (v - 2) cr))))
                omega
              have hs1 : f + 1 ≤ d := by
                have hge := multiset_sum_ge_mul_card (s := B1 + C1) (m := 2) (fun x hx => by
                  have hpos : 0 < x := by
                    rcases Multiset.mem_add.mp hx with h | h
                    · exact (Multiset.mem_cons.mp h).elim (fun h' => by omega) (fun hx' => hbrp x hx')
                    · exact (Multiset.mem_cons.mp h).elim (fun h' => by omega) (fun hy' => hcrp x hy')
                  exact le_trans hg1_ge2 (dvd_le_of_pos hpos (Multiset.gcd_dvd hx)))
                simp only [B1, C1, Multiset.sum_add, Multiset.sum_cons, Multiset.card_add, Multiset.card_cons] at hge
                omega
              set B2 := (w - 3) ::ₘ br
              set C2 := (v - 3) ::ₘ cr
              set g2 := (B2 + C2).gcd
              have hcop : Nat.Coprime g1 g2 := by
                rw [Nat.coprime_iff_gcd_eq_one]
                set k := Nat.gcd g1 g2
                have hk1 : k ∣ w - 2 := (Nat.gcd_dvd_left g1 g2).trans
                  (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
                have hk2 : k ∣ w - 3 := (Nat.gcd_dvd_right g1 g2).trans
                  (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
                have hk_dvd1 : k ∣ 1 := by rw [show 1 = (w - 2) - (w - 3) by omega]; exact Nat.dvd_sub hk1 hk2
                exact Nat.eq_one_of_dvd_one hk_dvd1
              have hR4b : g2 * K ≤ d - 3 → HasR1Edge d f (w ::ₘ br) (v ::ₘ cr) w v := fun hgd => by
                have hmt := universal_multiTree (B2.card + C2.card) (d := d - 3) rfl
                  (by simp [B2]) (by simp [C2])
                  (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbrp x hx'))
                  (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcrp y hy'))
                  (by simp [B2]; omega) (by simp [C2]; omega)
                  (by rw [show B2.card + C2.card - 1 = K by simp only [B2, C2, K, Multiset.card_cons]; omega]; exact hgd)
                have hr0 : HasR1 (d - 3) (f - 2) B2 C2 :=
                  hasR1_cast rfl (by simp only [B2, C2, Multiset.card_cons]; omega) (hasR1_of_multiTree hmt)
                have h1 := hasR1_lift_handle_2_gen (d := d - 3) (f := f - 2) (by omega) (by omega) hr0
                have h2 := hasR1Edge_lift_opA_iter 1 (d := d - 3 + 2) (f := f - 2 + 2) (by omega) h1
                have h2' := hasR1Edge_cast (d' := d) (f' := f) (by omega) (by omega) h2
                rwa [show w - 3 + 2 + 1 = w by omega, show v - 3 + 2 + 1 = v by omega] at h2'
              by_cases hg2_le : g2 * K ≤ d - 3
              · exact hR4b hg2_le
              · exfalso
                have hg2_ge2 : 2 ≤ g2 := by
                  by_contra hlt
                  have hg2_pos : 0 < g2 := multiset_gcd_pos (by simp [B2]) (fun x hx => by
                    rcases Multiset.mem_add.mp hx with h | h
                    · exact (Multiset.mem_cons.mp h).elim (fun h' => by omega) (fun hx' => hbrp x hx')
                    · exact (Multiset.mem_cons.mp h).elim (fun h' => by omega) (fun hy' => hcrp x hy'))
                  have : g2 = 1 := by omega
                  rw [this, one_mul] at hg2_le; omega
                have hrest_ge : ∀ x ∈ br + cr, g1 * g2 ≤ x := fun x hx => by
                  have h1 : g1 ∣ x := Multiset.gcd_dvd (by
                    rcases Multiset.mem_add.mp hx with h | h
                    · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h))
                    · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h)))
                  have h2 : g2 ∣ x := Multiset.gcd_dvd (by
                    rcases Multiset.mem_add.mp hx with h | h
                    · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h))
                    · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h)))
                  have hxpos : 0 < x := by
                    rcases Multiset.mem_add.mp hx with h | h; exact hbrp x h; exact hcrp x h
                  exact dvd_le_of_pos hxpos (hcop.mul_dvd_of_dvd_of_dvd h1 h2)
                have hsum_rc := multiset_sum_ge_mul_card hrest_ge
                rw [Multiset.sum_add, Multiset.card_add] at hsum_rc
                have hw1_ge : g1 ≤ w - 2 := dvd_le_of_pos (by omega) (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
                have hv1_ge : g1 ≤ v - 2 := dvd_le_of_pos (by omega) (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _))))
                have hw2_ge : g2 ≤ w - 3 := dvd_le_of_pos (by omega) (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
                have hv2_ge : g2 ≤ v - 3 := dvd_le_of_pos (by omega) (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _))))
                have hmax3 : 3 ≤ g1 ∨ 3 ≤ g2 := by
                  by_contra hno; push Not at hno
                  have h1 : g1 = 2 := by omega
                  have h2 : g2 = 2 := by omega
                  rw [h1, h2] at hcop; exact absurd hcop (by decide)
                rcases hmax3 with hg1_3 | hg2_3
                · have hw2_ge' : g2 + 3 ≤ w := by omega
                  have hv2_ge' : g2 + 3 ≤ v := by omega
                  have h3g : 3 * g2 ≤ g1 * g2 := Nat.mul_le_mul_right g2 hg1_3
                  have hsum3 : (br.card + cr.card) * (3 * g2) ≤ br.sum + cr.sum :=
                    le_trans (Nat.mul_le_mul_left _ h3g) hsum_rc
                  have hle2 : 2 * (g2 * K + 3) ≤ 2 * d := by
                    dsimp only [K]; nlinarith only [hsum3, hw2_ge', hv2_ge', hbs, hcs]
                  exact hg2_le (by omega)
                · have hw1_ge' : g1 + 2 ≤ w := by omega
                  have hv1_ge' : g1 + 2 ≤ v := by omega
                  have h3g : 3 * g1 ≤ g1 * g2 := by rw [mul_comm 3 g1]; exact Nat.mul_le_mul_left g1 hg2_3
                  have hsum3 : (br.card + cr.card) * (3 * g1) ≤ br.sum + cr.sum :=
                    le_trans (Nat.mul_le_mul_left _ h3g) hsum_rc
                  have hle2 : 2 * (g1 * K + 2) ≤ 2 * d := by
                    dsimp only [K]; nlinarith only [hsum3, hw1_ge', hv1_ge', hbs, hcs]
                  exact hg1_le (by omega)
        -- Now min(w, v) = 2!
        · have hw2_or_v2 : w = 2 ∨ v = 2 := by omega
          have hcase_w2 : ∀ {v0 : ℕ} {X Y : Multiset ℕ}, 2 ≤ v0 →
              1 ≤ X.card → 1 ≤ Y.card → (∀ x ∈ X, 1 ≤ x) → (∀ y ∈ Y, 1 ≤ y) →
              2 + X.sum = d → v0 + Y.sum = d → X.card + Y.card + 2 * h + 1 = f →
              HasR1Edge d f (2 ::ₘ X) (v0 ::ₘ Y) 2 v0 := by
            intro v0 X Y hv02 hX1 hY1 hXp hYp hXs hYs hrhXY
            by_cases hv4 : 4 ≤ v0
            · have hr0 : HasR1 (d - 2) (f - 2) X (1 ::ₘ (v0 - 3) ::ₘ Y) := by
                by_cases hh1 : h = 1
                · subst hh1
                  have hg1 : (X + (1 ::ₘ (v0 - 3) ::ₘ Y)).gcd = 1 :=
                    multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self 1 _)))
                  have hmt := universal_multiTree (X.card + (1 ::ₘ (v0 - 3) ::ₘ Y).card) (d := d - 2) rfl
                    (Multiset.card_pos.mp hX1) (by simp) hXp
                    (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega)
                      (fun hy1 => (Multiset.mem_cons.mp hy1).elim (fun h => by omega) (fun hy2 => hYp y hy2)))
                    (by omega) (by rw [Multiset.sum_cons, Multiset.sum_cons]; omega)
                    (by rw [hg1, one_mul, Multiset.card_cons, Multiset.card_cons]; omega)
                  exact hasR1_cast rfl (by simp only [Multiset.card_cons]; omega) (hasR1_of_multiTree hmt)
                · exact hasR1_universal (h - 1) (d := d - 2) (f := f - 2)
                    (by omega) (by omega) (by omega) (Multiset.card_pos.mp hX1) (by simp) hXp
                    (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega)
                      (fun hy1 => (Multiset.mem_cons.mp hy1).elim (fun h => by omega) (fun hy2 => hYp y hy2)))
                    (by omega) (by rw [Multiset.sum_cons, Multiset.sum_cons]; omega)
                    (by simp only [Multiset.card_cons]; omega)
              exact hasR1Edge_cast (by omega) (by omega) (hasR1Edge_w2_ge4 (d := d - 2) (f := f - 2) (by omega) (by omega) hv4 hr0)
            · by_cases hv3 : v0 = 3
              · subst hv3
                by_cases hs1 : f < d
                · have hplain := hasR1_universal h (d := d - 2) (f := f - 1) (b := X) (c := 1 ::ₘ Y)
                    hh (by omega) (by omega) (Multiset.card_pos.mp hX1) (by simp) hXp
                    (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hYp y hy'))
                    (by omega) (by rw [Multiset.sum_cons]; omega) (by rw [Multiset.card_cons]; omega)
                  have h1 := hasR1_lift_opB (d := d - 2) (f := f - 1) (by omega) (by omega) hplain
                  have h2 := hasR1Edge_lift_opA_iter 1 (d := d - 2 + 1) (f := f - 1 + 1) (by omega) h1
                  exact hasR1Edge_cast (by omega) (by omega) h2
                · exact hasR1Edge_cast rfl (by omega)
                    (hasR1Edge_23_s0 d hh hXp hYp hXs hYs (by simp only [Multiset.card_cons]; omega))
              · have hv_eq2 : v0 = 2 := by omega
                subst hv_eq2
                exact hasR1Edge_22 d hh hf2 hfd hXp hYp hXs hYs (by simp only [Multiset.card_cons]; omega)
          rcases hw2_or_v2 with rfl | rfl
          · exact hcase_w2 (by omega) hbr1 hcr1 hbrp hcrp hbs hcs hrh'
          · exact hasR1Edge_symm (hcase_w2 (by omega) hcr1 hbr1 hcrp hbrp hcs hbs (by omega))

/-- 2-vertex edge gluing of two `HasR1Edge` constellations into a two-non-digon constellation
    `{p, q, 1^(d1 - p + (d2 - q))}` with merged `y`-cycle `w1 + w2` and merged `z`-cycle `v1 + v2`. -/
private lemma glue_2edge_r1 {d₁ d₂ p q w₁ w₂ v₁ v₂ : ℕ}
    {b₁' b₂' c₁' c₂' : Multiset ℕ}
    (ht₁ : HasR1Edge d₁ p (w₁ ::ₘ b₁') (v₁ ::ₘ c₁') w₁ v₁)
    (ht₂ : HasR1Edge d₂ q (w₂ ::ₘ b₂') (v₂ ::ₘ c₂') w₂ v₂) :
    ∃ x y z : Perm (Fin (d₁ + d₂)),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate ((d₁ - p) + (d₂ - q)) 1 ∧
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
  have htr' : Transitive x' y' z' := glue_2edge_transitive hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂
  have hfx' : fullCycleType x' = p ::ₘ q ::ₘ Multiset.replicate ((d₁ - p) + (d₂ - q)) 1 := by
    rw [permSum_fullCycleType, hfx₁, hfx₂, Multiset.cons_add, Multiset.add_cons, Multiset.replicate_add]
  have hfy' : fullCycleType y' = (w₁ + w₂) ::ₘ (b₁' + b₂') := by
    have hmerge := fullCycleType_mul_swap (permSum y₁ y₂) (permSum_not_sameCycle_lr y₁ y₂ u₁ u₂)
    rw [permSum_oL_inl, permSum_oL_inr, hyu₁, hyu₂, permSum_fullCycleType, hfy₁, hfy₂] at hmerge
    have hpair : ({w₁, w₂} : Multiset ℕ) = {w₁} + {w₂} := rfl
    rw [hpair] at hmerge
    exact add_right_cancel (by rw [hmerge]; simp only [← Multiset.singleton_add]; abel)
  have hfz' : fullCycleType z' = (v₁ + v₂) ::ₘ (c₁' + c₂') := by
    have hmerge := fullCycleType_swap_mul (permSum z₁ z₂) (permSum_not_sameCycle_lr z₁ z₂ u₁ u₂)
    rw [permSum_oL_inl, permSum_oL_inr, hzu₁, hzu₂, permSum_fullCycleType, hfz₁, hfz₂] at hmerge
    have hpair : ({v₁, v₂} : Multiset ℕ) = {v₁} + {v₂} := rfl
    rw [hpair] at hmerge
    exact add_right_cancel (by rw [hmerge]; simp only [← Multiset.singleton_add]; abel)
  exact ⟨x', y', z', hfx', hfy', hfz', hxyz', htr'⟩

private lemma transitive_of_reach0_xy {d : ℕ} [NeZero d] {x y z : Perm (Fin d)}
    (hxyz : x * y * z = 1)
    (hreach : ∀ v : Fin d, ∃ ps : List Bool, evalPath x y ps 0 = v) :
    Transitive x y z := by
  rw [transitive_iff_xy hxyz]
  intro i j
  rcases hreach i with ⟨pi, hpi⟩
  rcases hreach j with ⟨pj, hpj⟩
  refine ⟨applyPath x y pj * (applyPath x y pi)⁻¹,
    Subgroup.mul_mem _ (applyPath_mem x y pj) (Subgroup.inv_mem _ (applyPath_mem x y pi)), ?_⟩
  rw [Perm.mul_apply]
  have hi : (applyPath x y pi)⁻¹ i = 0 := by
    rw [← hpi, ← applyPath_eq_evalPath, perm_inv_apply]
  rw [hi, applyPath_eq_evalPath, hpj]

/-- Genus-0 `HasR1Edge` when `w < v` via `universal_multiTree`, `multiTree_to_edge_1v`,
    and `w - 1` iterations of `hasR1Edge_lift_opA_iter`. -/
private lemma hasR1Edge_h0_of_lt {d w v : ℕ} {br cr : Multiset ℕ}
    (hw1 : 1 ≤ w) (hwv : w < v) (hbr_ne : br ≠ 0)
    (hbrp : ∀ x ∈ br, 0 < x) (hcrp : ∀ y ∈ cr, 0 < y)
    (hbs : w + br.sum = d) (hcs : v + cr.sum = d)
    (hgcd : (br + ((v - w) ::ₘ cr)).gcd * (br.card + cr.card) ≤ d - w) :
    HasR1Edge d (br.card + cr.card + 1) (w ::ₘ br) (v ::ₘ cr) w v := by
  have hcr_pos : ∀ y ∈ (v - w) ::ₘ cr, 0 < y := fun y hy => by
    rcases Multiset.mem_cons.mp hy with rfl | hy'
    · clear * - hwv; omega
    · exact hcrp y hy'
  have hgcd_pos : 0 < (br + ((v - w) ::ₘ cr)).gcd :=
    multiset_gcd_pos (by simp) (fun x hx => by
      rcases Multiset.mem_add.mp hx with h | h; exact hbrp x h; exact hcr_pos x h)
  have hle_mt : br.card + cr.card ≤ d - w := by
    have : 1 * (br.card + cr.card) ≤ (br + ((v - w) ::ₘ cr)).gcd * (br.card + cr.card) :=
      Nat.mul_le_mul_right _ hgcd_pos
    clear * - this hgcd; omega
  have hmt : HasMultiTree (d - w) br ((v - w) ::ₘ cr) :=
    universal_multiTree (br.card + ((v - w) ::ₘ cr).card) rfl hbr_ne (by simp) hbrp hcr_pos
      (by clear * - hbs; omega) (by rw [Multiset.sum_cons]; clear * - hcs hwv; omega)
      (by rw [Multiset.card_cons]; clear * - hgcd; simpa [Nat.add_sub_cancel] using hgcd)
  have hedge1 : HasMultiTreeEdgeAt (d - w + 1) (1 ::ₘ br) ((v - w + 1) ::ₘ cr) 1 (v - w + 1) :=
    multiTree_to_edge_1v (by clear * - hwv; omega) (by clear * - hcs hwv; omega)
      (by clear * - hle_mt; omega) (by simpa [Nat.add_sub_cancel] using hmt)
  have hr1 : HasR1Edge (d - w + 1) (br.card + cr.card + 1) (1 ::ₘ br) ((v - w + 1) ::ₘ cr) 1 (v - w + 1) :=
    hasR1Edge_cast rfl (by simp only [Multiset.card_cons]; omega) (hasR1Edge_of_multiTreeEdgeAt hedge1)
  have hr2 := hasR1Edge_lift_opA_iter (w - 1) (by clear * - hle_mt; omega) hr1
  have hr3 := hasR1Edge_cast (d' := d) (by clear * - hbs hw1; omega) rfl hr2
  rwa [show 1 + (w - 1) = w by clear * - hw1; omega,
    show v - w + 1 + (w - 1) = v by clear * - hw1 hwv; omega] at hr3

/-- Symmetric genus-0 `HasR1Edge` when `v < w`. -/
private lemma hasR1Edge_h0_of_gt {d w v : ℕ} {br cr : Multiset ℕ}
    (hv1 : 1 ≤ v) (hvw : v < w) (hcr_ne : cr ≠ 0)
    (hbrp : ∀ x ∈ br, 0 < x) (hcrp : ∀ y ∈ cr, 0 < y)
    (hbs : w + br.sum = d) (hcs : v + cr.sum = d)
    (hgcd : (((w - v) ::ₘ br) + cr).gcd * (br.card + cr.card) ≤ d - v) :
    HasR1Edge d (br.card + cr.card + 1) (w ::ₘ br) (v ::ₘ cr) w v := by
  have h1 := hasR1Edge_h0_of_lt hv1 hvw hcr_ne hcrp hbrp hcs hbs
    (by rw [add_comm cr ((w - v) ::ₘ br), add_comm cr.card br.card]; exact hgcd)
  exact hasR1Edge_cast rfl (by rw [add_comm cr.card br.card]) (hasR1Edge_symm h1)

/-- A transitive two-non-digon constellation (`x = {p, q, 1^(d - p - q)}`) with a white `w`-cycle
    touching the `p`-face and a black `v`-cycle touching the `q`-face (distinct `x`-cycles). -/
private def HasR2Cross (d p q : ℕ) (b c : Multiset ℕ) (w v : ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (g₁ g₂ e₁ e₂ : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate (d - p - q) 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    oL x g₁ = p ∧ oL x g₂ = q ∧ ¬ x.SameCycle g₁ g₂ ∧
    oL y e₁ = w ∧ x.SameCycle g₁ (y e₁) ∧
    oL z e₂ = v ∧ x.SameCycle g₂ (y e₂)

private lemma hasR2Cross_cast {d d' p p' q q' : ℕ} {b c : Multiset ℕ} {w v : ℕ}
    (hd : d = d') (hp : p = p') (hq : q = q')
    (hr : HasR2Cross d p q b c w v) : HasR2Cross d' p' q' b c w v := by
  subst hd; subst hp; subst hq; exact hr

private lemma hasR2Cross_to_realizable {d p q : ℕ} {b c : Multiset ℕ} {w v : ℕ}
    (hr : HasR2Cross d p q b c w v) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate (d - p - q) 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases hr with ⟨x, y, z, _, _, _, _, hxyz, htr, hfx, hfy, hfz, _⟩
  exact ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩

/-- 2-vertex edge gluing of two `HasR1Edge` constellations returning a `HasR2Cross` witness on
    the merged `(w₁ + w₂, v₁ + v₂)` cycle pair. -/
private lemma glue_2edge_r1_cross {d₁ d₂ p q w₁ w₂ v₁ v₂ : ℕ}
    {b₁' b₂' c₁' c₂' : Multiset ℕ}
    (hp1 : 1 ≤ p) (hpd : p ≤ d₁) (hq1 : 1 ≤ q) (hqd : q ≤ d₂)
    (ht₁ : HasR1Edge d₁ p (w₁ ::ₘ b₁') (v₁ ::ₘ c₁') w₁ v₁)
    (ht₂ : HasR1Edge d₂ q (w₂ ::ₘ b₂') (v₂ ::ₘ c₂') w₂ v₂) :
    HasR2Cross (d₁ + d₂) p q ((w₁ + w₂) ::ₘ (b₁' + b₂')) ((v₁ + v₂) ::ₘ (c₁' + c₂'))
      (w₁ + w₂) (v₁ + v₂) := by
  rcases ht₁ with ⟨x₁, y₁, z₁, u₁, hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hyu₁, hzu₁⟩
  rcases ht₂ with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hyu₂, hzu₂⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfx₁ ▸ Multiset.mem_cons_self p _) with ⟨g₁, hg₁⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfx₂ ▸ Multiset.mem_cons_self q _) with ⟨g₂, hg₂⟩
  rcases exists_face_dart_y_gen hxyz₁ htr₁ hp1 hfx₁ hg₁ u₁ with ⟨ea, hea_y, hea_x⟩
  rcases exists_face_dart_z_gen hxyz₂ htr₂ hq1 hfx₂ hg₂ u₂ with ⟨eb, heb_z, heb_x⟩
  let e₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl u₁)
  let e₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr u₂)
  let τ := swap e₁ e₂
  let x' := permSum x₁ x₂
  let y' := permSum y₁ y₂ * τ
  let z' := τ * permSum z₁ z₂
  have hny : ¬ (permSum y₁ y₂).SameCycle e₁ e₂ := permSum_not_sameCycle_lr y₁ y₂ u₁ u₂
  have hnz : ¬ (permSum z₁ z₂).SameCycle e₁ e₂ := permSum_not_sameCycle_lr z₁ z₂ u₁ u₂
  have hxyz' : x' * y' * z' = 1 := by
    calc x' * y' * z' = permSum x₁ x₂ * permSum y₁ y₂ * (τ * τ) * permSum z₁ z₂ := by
          simp only [x', y', z', mul_assoc]
      _ = permSum (x₁ * y₁ * z₁) (x₂ * y₂ * z₂) := by
          simp only [τ, swap_mul_self, mul_one, ← permSum_mul]
      _ = 1 := by rw [hxyz₁, hxyz₂, permSum_one]
  have htr' : Transitive x' y' z' := glue_2edge_transitive hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂
  have hfx' : fullCycleType x' = p ::ₘ q ::ₘ Multiset.replicate (d₁ + d₂ - p - q) 1 := by
    rw [permSum_fullCycleType, hfx₁, hfx₂, Multiset.cons_add, Multiset.add_cons,
      ← Multiset.replicate_add, show (d₁ - p) + (d₂ - q) = d₁ + d₂ - p - q by clear * - hpd hqd; omega]
  have hfy' : fullCycleType y' = (w₁ + w₂) ::ₘ (b₁' + b₂') := by
    have hm := fullCycleType_mul_swap (permSum y₁ y₂) hny
    rw [permSum_oL_inl, permSum_oL_inr, hyu₁, hyu₂, permSum_fullCycleType, hfy₁, hfy₂] at hm
    have hpair : ({w₁, w₂} : Multiset ℕ) = {w₁} + {w₂} := rfl
    rw [hpair] at hm
    exact add_right_cancel (by rw [hm]; simp only [← Multiset.singleton_add]; abel)
  have hfz' : fullCycleType z' = (v₁ + v₂) ::ₘ (c₁' + c₂') := by
    have hm := fullCycleType_swap_mul (permSum z₁ z₂) hnz
    rw [permSum_oL_inl, permSum_oL_inr, hzu₁, hzu₂, permSum_fullCycleType, hfz₁, hfz₂] at hm
    have hpair : ({v₁, v₂} : Multiset ℕ) = {v₁} + {v₂} := rfl
    rw [hpair] at hm
    exact add_right_cancel (by rw [hm]; simp only [← Multiset.singleton_add]; abel)
  have hoy'_e1 : oL y' e₁ = w₁ + w₂ := by
    rw [oL_mul_swap_left (permSum y₁ y₂) hny, permSum_oL_inl, permSum_oL_inr, hyu₁, hyu₂]
  have hoz'_e1 : oL z' e₁ = v₁ + v₂ := by
    rw [oL_swap_mul_left (permSum z₁ z₂) hnz, permSum_oL_inl, permSum_oL_inr, hzu₁, hzu₂]
  let g₁' : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl g₁)
  let g₂' : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr g₂)
  have hd_w : ∃ d_w : Fin (d₁ + d₂), oL y' d_w = w₁ + w₂ ∧ x'.SameCycle g₁' (y' d_w) := by
    by_cases h1 : ea = u₁
    · subst h1
      refine ⟨e₂, ?_, ?_⟩
      · have hsc := (sameCycle_mul_swap (permSum y₁ y₂) hny e₂).mpr (Or.inr (SameCycle.refl _ e₂))
        rw [← oL_of_sameCycle hsc, hoy'_e1]
      · have hy'e2 : y' e₂ = finSumFinEquiv (Sum.inl (y₁ ea)) := by
          simp only [y', τ, Perm.mul_apply, swap_apply_right, e₁, permSum_inl]
        rw [hy'e2]; exact (permSum_sameCycle_inl x₁ x₂ g₁ (y₁ ea)).mpr hea_x
    · let dw : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl ea)
      have hne1 : dw ≠ e₁ := fun h => h1 (Sum.inl.inj (finSumFinEquiv.injective h))
      have hne2 : dw ≠ e₂ := fun h => by cases finSumFinEquiv.injective h
      refine ⟨dw, ?_, ?_⟩
      · have hsc := (sameCycle_mul_swap (permSum y₁ y₂) hny dw).mpr
          (Or.inl ((permSum_sameCycle_inl y₁ y₂ u₁ ea).mpr hea_y))
        rw [← oL_of_sameCycle hsc, hoy'_e1]
      · have hy'dw : y' dw = finSumFinEquiv (Sum.inl (y₁ ea)) := by
          simp only [y', τ, Perm.mul_apply, swap_apply_of_ne_of_ne hne1 hne2, dw, permSum_inl]
        rw [hy'dw]; exact (permSum_sameCycle_inl x₁ x₂ g₁ (y₁ ea)).mpr hea_x
  have hd_v : ∃ d_v : Fin (d₁ + d₂), oL z' d_v = v₁ + v₂ ∧ x'.SameCycle g₂' (y' d_v) := by
    by_cases h2 : eb = u₂
    · subst h2
      refine ⟨e₁, hoz'_e1, ?_⟩
      have hy'e1 : y' e₁ = finSumFinEquiv (Sum.inr (y₂ eb)) := by
        simp only [y', τ, Perm.mul_apply, swap_apply_left, e₂, permSum_inr]
      rw [hy'e1]; exact (permSum_sameCycle_inr x₁ x₂ g₂ (y₂ eb)).mpr heb_x
    · let dv : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr eb)
      have hne1 : dv ≠ e₁ := fun h => by cases finSumFinEquiv.injective h
      have hne2 : dv ≠ e₂ := fun h => h2 (Sum.inr.inj (finSumFinEquiv.injective h))
      refine ⟨dv, ?_, ?_⟩
      · have hsc := (sameCycle_swap_mul (permSum z₁ z₂) hnz dv).mpr
          (Or.inr ((permSum_sameCycle_inr z₁ z₂ u₂ eb).mpr heb_z))
        rw [← oL_of_sameCycle hsc, hoz'_e1]
      · have hy'dv : y' dv = finSumFinEquiv (Sum.inr (y₂ eb)) := by
          simp only [y', τ, Perm.mul_apply, swap_apply_of_ne_of_ne hne1 hne2, dv, permSum_inr]
        rw [hy'dv]; exact (permSum_sameCycle_inr x₁ x₂ g₂ (y₂ eb)).mpr heb_x
  rcases hd_w with ⟨d_w, hdw_oL, hdw_x⟩
  rcases hd_v with ⟨d_v, hdv_oL, hdv_x⟩
  exact ⟨x', y', z', g₁', g₂', d_w, d_v, hxyz', htr', hfx', hfy', hfz',
    by rw [permSum_oL_inl]; exact hg₁, by rw [permSum_oL_inr]; exact hg₂,
    permSum_not_sameCycle_lr x₁ x₂ g₁ g₂, hdw_oL, hdw_x, hdv_oL, hdv_x⟩

/-- Generic `E2_WB` lift (`lift_opW` on `wa ∈ M₁` and `lift_opB` on `vb ∈ M₂`, glued at
    `(w₁, v₁) + (w₂, v₂)` and genus-raised via `raise_genus_merge_yz`), raising
    `(p₀, q₀) → (p₀ + 1, q₀ + 1)`, `(wa, vb) → (wa + 2, vb + 2)`, and `h₁ + h₂ → h₁ + h₂ + 1`. -/
private lemma r2_lift_opWB {d₁ d₂ p₀ q₀ w₁ w₂ v₁ v₂ wa vb : ℕ}
    {b₁' b₂' c₁' c₂' : Multiset ℕ}
    (hp1 : 1 ≤ p₀) (_hpd : p₀ ≤ d₁) (hq1 : 1 ≤ q₀) (_hqd : q₀ ≤ d₂)
    (ht₁ : HasR1Edge d₁ p₀ (w₁ ::ₘ wa ::ₘ b₁') (v₁ ::ₘ c₁') w₁ v₁)
    (ht₂ : HasR1Edge d₂ q₀ (w₂ ::ₘ b₂') (v₂ ::ₘ vb ::ₘ c₂') w₂ v₂) :
    ∃ x y z : Perm (Fin (d₁ + d₂ + 2)),
      fullCycleType x = (p₀ + 1) ::ₘ (q₀ + 1) ::ₘ Multiset.replicate ((d₁ - p₀) + (d₂ - q₀)) 1 ∧
      fullCycleType y = (w₁ + w₂) ::ₘ (wa + 2) ::ₘ (b₁' + b₂') ∧
      fullCycleType z = (v₁ + v₂) ::ₘ (vb + 2) ::ₘ (c₁' + c₂') ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases ht₁ with ⟨x₁, y₁, z₁, u₁, hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hyu₁, hzu₁⟩
  rcases ht₂ with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hyu₂, hzu₂⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfx₁ ▸ Multiset.mem_cons_self p₀ _) with ⟨g₁, hg₁⟩
  rcases exists_other_elem_of_fullCycleType y₁ u₁ (by rw [hyu₁, hfy₁]) with ⟨ua, hny_ua, hua⟩
  rcases exists_face_dart_y_gen hxyz₁ htr₁ hp1 hfx₁ hg₁ ua with ⟨ea, hea_y, hea_x⟩
  have hoea_y : oL y₁ ea = wa := (oL_of_sameCycle hea_y).symm.trans hua
  have hoea_x : oL x₁ (y₁ ea) = p₀ := (oL_of_sameCycle hea_x).symm.trans hg₁
  have hny_eau : ¬ y₁.SameCycle ea u₁ := fun h => hny_ua (hea_y.trans h).symm
  rcases lift_opW hxyz₁ htr₁ ea with
    ⟨hxyz₁', htr₁', hfx₁', hfy₁', hfz₁', hy1'_0, hz1'_0, hy1'_sc0, hy1'_other, _, hz1'_succ⟩
  set x₁' := ext0 x₁ * swap (y₁ ea).succ (0 : Fin (d₁ + 1))
  set y₁' := ext0 y₁ * swap ea.succ (0 : Fin (d₁ + 1))
  set z₁' := ext0 z₁
  have hfx₁'_eq : fullCycleType x₁' = (p₀ + 1) ::ₘ Multiset.replicate (d₁ - p₀) 1 := by
    rw [hoea_x, hfx₁] at hfx₁'
    exact add_right_cancel (by rw [hfx₁']; simp only [← Multiset.singleton_add]; abel)
  have hfy₁'_eq : fullCycleType y₁' = w₁ ::ₘ (wa + 1) ::ₘ b₁' := by
    rw [hoea_y, hfy₁] at hfy₁'
    exact add_right_cancel (by rw [hfy₁']; simp only [← Multiset.singleton_add]; abel)
  have hfz₁'_eq : fullCycleType z₁' = 1 ::ₘ v₁ ::ₘ c₁' := by
    rw [hfz₁', hfz₁, multiset_add_singleton]
  have hy1'_u1 : oL y₁' u₁.succ = w₁ := (hy1'_other u₁ hny_eau).1.trans hyu₁
  have hny1'_0u1 : ¬ y₁'.SameCycle 0 u₁.succ := fun h =>
    (hy1'_other u₁ hny_eau).2 (hy1'_sc0.trans h)
  have hz1'_u1 : oL z₁' u₁.succ = v₁ := (hz1'_succ u₁).1.trans hzu₁
  have hnz1'_u10 : ¬ z₁'.SameCycle u₁.succ 0 := ext0_not_sameCycle_zero z₁ u₁
  rcases exists_mem_oL_of_mem_fullCycleType (hfx₂ ▸ Multiset.mem_cons_self q₀ _) with ⟨g₂, hg₂⟩
  rcases exists_other_elem_of_fullCycleType z₂ u₂ (by rw [hzu₂, hfz₂]) with ⟨ub, hnz_ub, hub⟩
  rcases exists_face_dart_z_gen hxyz₂ htr₂ hq1 hfx₂ hg₂ ub with ⟨eb, heb_z, heb_x⟩
  have hoeb_z : oL z₂ eb = vb := (oL_of_sameCycle heb_z).symm.trans hub
  have hoeb_x : oL x₂ (y₂ eb) = q₀ := (oL_of_sameCycle heb_x).symm.trans hg₂
  have hnz_ebu : ¬ z₂.SameCycle eb u₂ := fun h => hnz_ub (heb_z.trans h).symm
  rcases lift_opB hxyz₂ htr₂ eb with
    ⟨hxyz₂', htr₂', hfx₂', hfy₂', hfz₂', hy2'_0, hz2'_0, hz2'_sc0, hz2'_other, _, hy2'_succ⟩
  set x₂' := ext0 x₂ * swap (y₂ eb).succ (0 : Fin (d₂ + 1))
  set y₂' := ext0 y₂
  set z₂' := swap eb.succ (0 : Fin (d₂ + 1)) * ext0 z₂
  have hfx₂'_eq : fullCycleType x₂' = (q₀ + 1) ::ₘ Multiset.replicate (d₂ - q₀) 1 := by
    rw [hoeb_x, hfx₂] at hfx₂'
    exact add_right_cancel (by rw [hfx₂']; simp only [← Multiset.singleton_add]; abel)
  have hfy₂'_eq : fullCycleType y₂' = 1 ::ₘ w₂ ::ₘ b₂' := by
    rw [hfy₂', hfy₂, multiset_add_singleton]
  have hfz₂'_eq : fullCycleType z₂' = v₂ ::ₘ (vb + 1) ::ₘ c₂' := by
    rw [hoeb_z, hfz₂] at hfz₂'
    exact add_right_cancel (by rw [hfz₂']; simp only [← Multiset.singleton_add]; abel)
  have hy2'_u2 : oL y₂' u₂.succ = w₂ := (hy2'_succ u₂).1.trans hyu₂
  have hny2'_u20 : ¬ y₂'.SameCycle u₂.succ 0 := ext0_not_sameCycle_zero y₂ u₂
  have hz2'_u2 : oL z₂' u₂.succ = v₂ := (hz2'_other u₂ hnz_ebu).1.trans hzu₂
  have hnz2'_0u2 : ¬ z₂'.SameCycle 0 u₂.succ := fun h =>
    (hz2'_other u₂ hnz_ebu).2 (hz2'_sc0.trans h)
  let e₁ : Fin ((d₁ + 1) + (d₂ + 1)) := finSumFinEquiv (Sum.inl u₁.succ)
  let e₂ : Fin ((d₁ + 1) + (d₂ + 1)) := finSumFinEquiv (Sum.inr u₂.succ)
  let τ := swap e₁ e₂
  let x₃ := permSum x₁' x₂'
  let y₃ := permSum y₁' y₂' * τ
  let z₃ := τ * permSum z₁' z₂'
  have hxyz₃ : x₃ * y₃ * z₃ = 1 := by
    calc x₃ * y₃ * z₃ = permSum x₁' x₂' * permSum y₁' y₂' * (τ * τ) * permSum z₁' z₂' := by
          simp only [x₃, y₃, z₃, mul_assoc]
      _ = permSum (x₁' * y₁' * z₁') (x₂' * y₂' * z₂') := by
          simp only [τ, swap_mul_self, mul_one, ← permSum_mul]
      _ = 1 := by rw [hxyz₁', hxyz₂', permSum_one]
  have htr₃ : Transitive x₃ y₃ z₃ := glue_2edge_transitive hxyz₁' hxyz₂' htr₁' htr₂' u₁.succ u₂.succ
  have hfx₃ : fullCycleType x₃ =
      (p₀ + 1) ::ₘ (q₀ + 1) ::ₘ Multiset.replicate ((d₁ - p₀) + (d₂ - q₀)) 1 := by
    rw [permSum_fullCycleType, hfx₁'_eq, hfx₂'_eq, Multiset.cons_add, Multiset.add_cons, Multiset.replicate_add]
  have hfy₃ : fullCycleType y₃ = (w₁ + w₂) ::ₘ (wa + 1) ::ₘ 1 ::ₘ (b₁' + b₂') := by
    have hm := fullCycleType_mul_swap (permSum y₁' y₂') (permSum_not_sameCycle_lr y₁' y₂' u₁.succ u₂.succ)
    rw [permSum_oL_inl, permSum_oL_inr, hy1'_u1, hy2'_u2, permSum_fullCycleType, hfy₁'_eq, hfy₂'_eq] at hm
    have hpair : ({w₁, w₂} : Multiset ℕ) = {w₁} + {w₂} := rfl
    rw [hpair] at hm
    exact add_right_cancel (by rw [hm]; simp only [← Multiset.singleton_add]; abel)
  have hfz₃ : fullCycleType z₃ = (v₁ + v₂) ::ₘ 1 ::ₘ (vb + 1) ::ₘ (c₁' + c₂') := by
    have hm := fullCycleType_swap_mul (permSum z₁' z₂') (permSum_not_sameCycle_lr z₁' z₂' u₁.succ u₂.succ)
    rw [permSum_oL_inl, permSum_oL_inr, hz1'_u1, hz2'_u2, permSum_fullCycleType, hfz₁'_eq, hfz₂'_eq] at hm
    have hpair : ({v₁, v₂} : Multiset ℕ) = {v₁} + {v₂} := rfl
    rw [hpair] at hm
    exact add_right_cancel (by rw [hm]; simp only [← Multiset.singleton_add]; abel)
  let p_a : Fin ((d₁ + 1) + (d₂ + 1)) := finSumFinEquiv (Sum.inl (0 : Fin (d₁ + 1)))
  let p_b : Fin ((d₁ + 1) + (d₂ + 1)) := finSumFinEquiv (Sum.inr (0 : Fin (d₂ + 1)))
  have hny_e1a : ¬ (permSum y₁' y₂').SameCycle e₁ p_a := fun h =>
    hny1'_0u1 ((permSum_sameCycle_inl y₁' y₂' u₁.succ 0).mp h).symm
  have hny_e2a : ¬ (permSum y₁' y₂').SameCycle e₂ p_a := fun h =>
    permSum_not_sameCycle_lr y₁' y₂' 0 u₂.succ h.symm
  have hny_e1b : ¬ (permSum y₁' y₂').SameCycle e₁ p_b := permSum_not_sameCycle_lr y₁' y₂' u₁.succ 0
  have hny_e2b : ¬ (permSum y₁' y₂').SameCycle e₂ p_b := fun h =>
    hny2'_u20 ((permSum_sameCycle_inr y₁' y₂' u₂.succ 0).mp h)
  have hnz_e1a : ¬ (permSum z₁' z₂').SameCycle e₁ p_a := fun h =>
    hnz1'_u10 ((permSum_sameCycle_inl z₁' z₂' u₁.succ 0).mp h)
  have hnz_e2a : ¬ (permSum z₁' z₂').SameCycle e₂ p_a := fun h =>
    permSum_not_sameCycle_lr z₁' z₂' 0 u₂.succ h.symm
  have hnz_e1b : ¬ (permSum z₁' z₂').SameCycle e₁ p_b := permSum_not_sameCycle_lr z₁' z₂' u₁.succ 0
  have hnz_e2b : ¬ (permSum z₁' z₂').SameCycle e₂ p_b := fun h =>
    hnz2'_0u2 ((permSum_sameCycle_inr z₁' z₂' u₂.succ 0).mp h).symm
  have hny₃ : ¬ y₃.SameCycle p_a p_b := by
    rw [sameCycle_mul_swap_other (permSum y₁' y₂') hny_e1a hny_e2a]
    exact permSum_not_sameCycle_lr y₁' y₂' 0 0
  have hnz₃ : ¬ z₃.SameCycle p_a p_b := by
    rw [sameCycle_swap_mul_other (permSum z₁' z₂') hnz_e1a hnz_e2a]
    exact permSum_not_sameCycle_lr z₁' z₂' 0 0
  have hoy3_a : oL y₃ p_a = wa + 1 := by
    rw [oL_mul_swap_other (permSum y₁' y₂') hny_e1a hny_e2a, permSum_oL_inl, hy1'_0, hoea_y]
  have hoy3_b : oL y₃ p_b = 1 := by
    rw [oL_mul_swap_other (permSum y₁' y₂') hny_e1b hny_e2b, permSum_oL_inr, hy2'_0]
  have hoz3_a : oL z₃ p_a = 1 := by
    rw [oL_swap_mul_other (permSum z₁' z₂') hnz_e1a hnz_e2a, permSum_oL_inl, hz1'_0]
  have hoz3_b : oL z₃ p_b = vb + 1 := by
    rw [oL_swap_mul_other (permSum z₁' z₂') hnz_e1b hnz_e2b, permSum_oL_inr, hz2'_0, hoeb_z]
  rcases raise_genus_merge_yz hxyz₃ htr₃ hny₃ hnz₃ with ⟨hxyz₄, htr₄, hfy₄, hfz₄⟩
  have hfy₄_eq : fullCycleType (y₃ * swap p_a p_b) = (w₁ + w₂) ::ₘ (wa + 2) ::ₘ (b₁' + b₂') := by
    rw [hoy3_a, hoy3_b, hfy₃] at hfy₄
    have hpair : ({wa + 1, 1} : Multiset ℕ) = {wa + 1} + {1} := rfl
    rw [hpair, show wa + 1 + 1 = wa + 2 by omega] at hfy₄
    exact add_right_cancel (by rw [hfy₄]; simp only [← Multiset.singleton_add]; abel)
  have hfz₄_eq : fullCycleType (swap p_a p_b * z₃) = (v₁ + v₂) ::ₘ (vb + 2) ::ₘ (c₁' + c₂') := by
    rw [hoz3_a, hoz3_b, hfz₃] at hfz₄
    have hpair : ({1, vb + 1} : Multiset ℕ) = {1} + {vb + 1} := rfl
    rw [hpair, show 1 + (vb + 1) = vb + 2 by omega] at hfz₄
    exact add_right_cancel (by rw [hfz₄]; simp only [← Multiset.singleton_add]; abel)
  exact realizable_cast (by omega)
    ⟨x₃, y₃ * swap p_a p_b, swap p_a p_b * z₃, hfx₃, hfy₄_eq, hfz₄_eq, hxyz₄, htr₄⟩

/-- Smallest `k ≤ L.length` with `t ≤ maxSum L k + (w - 1)` (or `L.length + 1` if none). -/
private noncomputable def gcMinK (L : List ℕ) (w t : ℕ) : ℕ := by
  classical
  exact if h : ∃ k ≤ L.length, t ≤ maxSum L k + (w - 1) then Nat.find h else L.length + 1

/-- Largest `k ≤ L.length` with `minSum L k + 1 ≤ t`, dual to `gcMinK`. -/
private noncomputable def gcMaxK (L : List ℕ) (w t : ℕ) : ℕ :=
  L.length - gcMinK L w (L.sum + w - t)

private lemma gcMinK_spec {L : List ℕ} {w t : ℕ} (ht : t ≤ L.sum + (w - 1)) :
    gcMinK L w t ≤ L.length ∧ t ≤ maxSum L (gcMinK L w t) + (w - 1) ∧
    ∀ k < gcMinK L w t, maxSum L k + (w - 1) < t := by
  classical
  have hex : ∃ k ≤ L.length, t ≤ maxSum L k + (w - 1) :=
    ⟨L.length, le_rfl, by simpa [maxSum] using ht⟩
  have hdef : gcMinK L w t = Nat.find hex := dif_pos hex
  rw [hdef]
  have h1 := Nat.find_spec hex
  refine ⟨h1.1, h1.2, fun k hk => ?_⟩
  by_contra hge
  exact Nat.find_min hex hk ⟨le_trans (le_of_lt hk) h1.1, not_lt.mp hge⟩

private lemma gcMaxK_spec {L : List ℕ} {w t : ℕ} (hw1 : 1 ≤ w) (ht1 : 1 ≤ t) (ht : t ≤ L.sum + w) :
    gcMaxK L w t ≤ L.length ∧ minSum L (gcMaxK L w t) + 1 ≤ t ∧
    ∀ k ≤ L.length, gcMaxK L w t < k → t < minSum L k + 1 := by
  have ht' : L.sum + w - t ≤ L.sum + (w - 1) := by omega
  rcases gcMinK_spec (L := L) (w := w) ht' with ⟨hk_le, hk_ge, hk_min⟩
  set m := gcMinK L w (L.sum + w - t)
  have hmax : gcMaxK L w t = L.length - m := rfl
  rw [hmax]
  refine ⟨Nat.sub_le _ _, ?_, ?_⟩
  · have hcomp := minSum_add_maxSum_compl L (Nat.sub_le L.length m)
    rw [show L.length - (L.length - m) = m by omega] at hcomp
    omega
  · intro k hkl hgt
    have hlt : L.length - k < m := by omega
    have hstrict := hk_min (L.length - k) hlt
    have hcomp := minSum_add_maxSum_compl L hkl
    omega

private lemma gcMinK_mono {L : List ℕ} {w t₁ t₂ : ℕ}
    (ht12 : t₁ ≤ t₂) (ht2 : t₂ ≤ L.sum + (w - 1)) :
    gcMinK L w t₁ ≤ gcMinK L w t₂ := by
  rcases gcMinK_spec (L := L) (w := w) (le_trans ht12 ht2) with ⟨_, _, hmin₁⟩
  rcases gcMinK_spec (L := L) (w := w) ht2 with ⟨_, hge₂, _⟩
  by_contra hlt
  have := hmin₁ (gcMinK L w t₂) (not_le.mp hlt)
  omega

private lemma gcMaxK_mono {L : List ℕ} {w t₁ t₂ : ℕ} (hw1 : 1 ≤ w)
    (ht1 : 1 ≤ t₁) (ht12 : t₁ ≤ t₂) (ht2 : t₂ ≤ L.sum + w) :
    gcMaxK L w t₁ ≤ gcMaxK L w t₂ := by
  have hm := gcMinK_mono (L := L) (w := w) (t₁ := L.sum + w - t₂) (t₂ := L.sum + w - t₁)
    (by omega) (by omega)
  simp only [gcMaxK]; omega

private lemma gcMinK_step_le {L : List ℕ} {w t : ℕ}
    (hpos : ∀ x ∈ L, 1 ≤ x) (ht : t + 1 ≤ L.sum + (w - 1)) :
    gcMinK L w (t + 1) ≤ gcMinK L w t + 1 := by
  rcases gcMinK_spec (L := L) (w := w) (by omega : t ≤ L.sum + (w - 1)) with ⟨hle, hge, _⟩
  rcases gcMinK_spec (L := L) (w := w) ht with ⟨hle', _, hmin'⟩
  by_cases hfull : gcMinK L w t = L.length
  · omega
  · have hlt : gcMinK L w t < L.length := by omega
    have hstep := maxSum_succ_ge_add_one hpos hlt
    by_contra hgt
    have := hmin' (gcMinK L w t + 1) (by omega)
    omega

/-- Non-emptiness of `[gcMinK, gcMaxK]` whenever `L` is not constantly equal to `w`. -/
private lemma gcMinK_le_gcMaxK {L : List ℕ} {w t : ℕ}
    (hsort : L.Pairwise (· ≤ ·)) (hpos : ∀ x ∈ L, 1 ≤ x) (hle : ∀ x ∈ L, x ≤ w)
    (hw2 : 2 ≤ w) (ht1 : 1 ≤ t) (ht : t ≤ L.sum + (w - 1))
    (hnot_all : L = [] ∨ ∃ x ∈ L, x < w) :
    gcMinK L w t ≤ gcMaxK L w t := by
  rcases gcMinK_spec (L := L) (w := w) ht with ⟨_, _, hmin⟩
  rcases gcMaxK_spec (L := L) (w := w) (by omega) ht1 (by omega) with ⟨hk_le, _, hk_max⟩
  set k := gcMaxK L w t
  by_contra hgt
  have hstrict := hmin k (not_le.mp hgt)
  by_cases hfull : k = L.length
  · rw [hfull] at hstrict; simp only [maxSum, Nat.sub_self, List.drop_zero] at hstrict; omega
  · have hkl : k < L.length := by omega
    have hsucc := hk_max (k + 1) (by omega) (by omega)
    have hne : L ≠ [] := by intro h; subst h; simp at hkl
    have h0_lt : L[0]'(by omega) < w := by
      rcases hnot_all with rfl | ⟨x, hx, hxw⟩
      · exact absurd rfl hne
      · rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
        exact lt_of_le_of_lt (list_getElem_mono_of_pairwise hsort (Nat.zero_le i) hi) hxw
    have hgc := head_golden_crossing hsort hkl
    omega

/-- Single-list interval hit condition for `discrete_ivt_sorted`. -/
private def gcCanHit (L : List ℕ) (G k A B : ℕ) : Prop :=
  A ≤ B ∧ minSum L k ≤ B ∧ A ≤ maxSum L k ∧ (A ≤ minSum L k ∨ maxSum L k ≤ B ∨ G ≤ B - A + 1)

private lemma gcCanHit_split {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    {G k A B : ℕ} (hgap : maxGapOk G L) (hk : k ≤ L.length) (hhit : gcCanHit L G k A B) :
    ∃ s₁ s₂ : Multiset ℕ, (L : Multiset ℕ) = s₁ + s₂ ∧ s₁.card = k ∧ A ≤ s₁.sum ∧ s₁.sum ≤ B :=
  discrete_ivt_sorted hsort hgap hk hhit.1 hhit.2.1 hhit.2.2.1 hhit.2.2.2

/-- Four-option `avoid11` check returning `(b1, b2, w1, w2, c1, c2, v1, v2)` with `w1 + w2 = w`,
    `v1 + v2 = v`, `3 ≤ w1 + v1`, and `3 ≤ w2 + v2`. -/
private lemma gc_avoid11_split {Lb Lc : List ℕ} {Gb Gc w v kb kc tb tc : ℕ}
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hgb : maxGapOk Gb Lb) (hgc : maxGapOk Gc Lc)
    (hkb : kb ≤ Lb.length) (hkc : kc ≤ Lc.length)
    (hw2 : 2 ≤ w) (hv2 : 2 ≤ v) (htb : 1 ≤ tb) (htc : 1 ≤ tc)
    (hopt :
      (gcCanHit Lb Gb kb (tb - (w - 2)) (tb - 2) ∧ gcCanHit Lc Gc kc (tc - (v - 1)) (tc - 1) ∧ 2 ≤ tb) ∨
      (gcCanHit Lc Gc kc (tc - (v - 2)) (tc - 2) ∧ gcCanHit Lb Gb kb (tb - (w - 1)) (tb - 1) ∧ 2 ≤ tc) ∨
      (gcCanHit Lb Gb kb (tb - (w - 1)) (tb - 2) ∧ gcCanHit Lc Gc kc (tc - (v - 2)) (tc - 1) ∧ 2 ≤ tb) ∨
      (gcCanHit Lb Gb kb (tb - (w - 2)) (tb - 1) ∧ gcCanHit Lc Gc kc (tc - (v - 1)) (tc - 2) ∧ 2 ≤ tc)) :
    ∃ (b₁ b₂ c₁ c₂ : Multiset ℕ) (w₁ w₂ v₁ v₂ : ℕ),
      (Lb : Multiset ℕ) = b₁ + b₂ ∧ (Lc : Multiset ℕ) = c₁ + c₂ ∧
      b₁.card = kb ∧ c₁.card = kc ∧
      w₁ + b₁.sum = tb ∧ v₁ + c₁.sum = tc ∧
      w₁ + w₂ = w ∧ v₁ + v₂ = v ∧
      1 ≤ w₁ ∧ 1 ≤ w₂ ∧ 1 ≤ v₁ ∧ 1 ≤ v₂ ∧
      3 ≤ w₁ + v₁ ∧ 3 ≤ w₂ + v₂ := by
  rcases hopt with ⟨hb, hc, htb2⟩ | ⟨hc, hb, htc2⟩ | ⟨hb, hc, htb2⟩ | ⟨hb, hc, htc2⟩
  · rcases gcCanHit_split hsb hgb hkb hb with ⟨b₁, b₂, hbe, hbc, hbl, hbu⟩
    rcases gcCanHit_split hsc hgc hkc hc with ⟨c₁, c₂, hce, hcc, hcl, hcu⟩
    refine ⟨b₁, b₂, c₁, c₂, tb - b₁.sum, w - (tb - b₁.sum), tc - c₁.sum, v - (tc - c₁.sum),
      hbe, hce, hbc, hcc, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega⟩
  · rcases gcCanHit_split hsb hgb hkb hb with ⟨b₁, b₂, hbe, hbc, hbl, hbu⟩
    rcases gcCanHit_split hsc hgc hkc hc with ⟨c₁, c₂, hce, hcc, hcl, hcu⟩
    refine ⟨b₁, b₂, c₁, c₂, tb - b₁.sum, w - (tb - b₁.sum), tc - c₁.sum, v - (tc - c₁.sum),
      hbe, hce, hbc, hcc, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega⟩
  · rcases gcCanHit_split hsb hgb hkb hb with ⟨b₁, b₂, hbe, hbc, hbl, hbu⟩
    rcases gcCanHit_split hsc hgc hkc hc with ⟨c₁, c₂, hce, hcc, hcl, hcu⟩
    refine ⟨b₁, b₂, c₁, c₂, tb - b₁.sum, w - (tb - b₁.sum), tc - c₁.sum, v - (tc - c₁.sum),
      hbe, hce, hbc, hcc, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega⟩
  · rcases gcCanHit_split hsb hgb hkb hb with ⟨b₁, b₂, hbe, hbc, hbl, hbu⟩
    rcases gcCanHit_split hsc hgc hkc hc with ⟨c₁, c₂, hce, hcc, hcl, hcu⟩
    refine ⟨b₁, b₂, c₁, c₂, tb - b₁.sum, w - (tb - b₁.sum), tc - c₁.sum, v - (tc - c₁.sum),
      hbe, hce, hbc, hcc, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Glue a valid `avoid11` split where Side 1 has genus `h ≥ 1` and Side 2 has genus `0`
    with a reserved leaf `1 ∈ b₂ ∨ 1 ∈ c₂`, returning a `HasR2Cross` witness. -/
private lemma gc_glue_leaf_side2 {d d₁ p q h w v : ℕ}
    {b₁ b₂ c₁ c₂ : Multiset ℕ} {w₁ w₂ v₁ v₂ : ℕ}
    (hh : 1 ≤ h) (hp2 : 2 ≤ p) (hq3 : 3 ≤ q)
    (hd1 : p ≤ d₁) (hd2 : q ≤ d - d₁) (hd1_le : d₁ ≤ d)
    (hw1 : 1 ≤ w₁) (hw2 : 1 ≤ w₂) (hv1 : 1 ≤ v₁) (hv2 : 1 ≤ v₂)
    (hwv1 : 3 ≤ w₁ + v₁) (hwv2 : 3 ≤ w₂ + v₂)
    (hb1p : ∀ x ∈ b₁, 1 ≤ x) (hb2p : ∀ x ∈ b₂, 1 ≤ x)
    (hc1p : ∀ y ∈ c₁, 1 ≤ y) (hc2p : ∀ y ∈ c₂, 1 ≤ y)
    (hb1s : w₁ + b₁.sum = d₁) (hc1s : v₁ + c₁.sum = d₁)
    (hb2s : w₂ + b₂.sum = d - d₁) (hc2s : v₂ + c₂.sum = d - d₁)
    (hw : w₁ + w₂ = w) (hv : v₁ + v₂ = v)
    (hrh1 : (w₁ ::ₘ b₁).card + (v₁ ::ₘ c₁).card + 2 * h = p + 1)
    (hrh2 : b₂.card + c₂.card + 1 = q)
    (h1_2 : 1 ∈ b₂ ∨ 1 ∈ c₂) :
    HasR2Cross d p q (w ::ₘ (b₁ + b₂)) (v ::ₘ (c₁ + c₂)) w v := by
  have ht₁ := hasR1Edge_universal hh hp2 hd1 hw1 hv1 hwv1 hb1p hc1p hb1s hc1s hrh1
  have hmt₂ := universal_multiTree_edgeAt (d - d₁) (by omega) hw2 hv2 hwv2
    (fun x hx => hb2p x hx) (fun y hy => hc2p y hy) hb2s hc2s (by omega) h1_2
  have ht₂ : HasR1Edge (d - d₁) q (w₂ ::ₘ b₂) (v₂ ::ₘ c₂) w₂ v₂ :=
    hasR1Edge_cast rfl (by simp only [Multiset.card_cons]; omega) (hasR1Edge_of_multiTreeEdgeAt hmt₂)
  have hcr := glue_2edge_r1_cross (by omega) hd1 (by omega) hd2 ht₁ ht₂
  rw [hw, hv] at hcr
  exact hasR2Cross_cast (by omega) rfl rfl hcr

private lemma arc_fullCycleType_eq_image {d : ℕ} (p : Perm (Fin d)) :
    fullCycleType p = (Finset.univ.image (orbSet p)).val.map Finset.card := by
  ext k
  by_cases hk : k = 0
  · subst hk
    have h1 : (fullCycleType p).count 0 = 0 :=
      Multiset.count_eq_zero.mpr (fun h => Nat.ne_of_gt (fullCycleType_pos p 0 h) rfl)
    have h2 : ((Finset.univ.image (orbSet p)).val.map Finset.card).count 0 = 0 := by
      rw [Multiset.count_eq_zero, Multiset.mem_map]
      rintro ⟨S, hS, hcard⟩
      rw [Finset.mem_val, Finset.mem_image] at hS
      rcases hS with ⟨a, _, rfl⟩
      exact Nat.ne_of_gt (oL_pos p a) hcard
    rw [h1, h2]
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    apply Nat.eq_of_mul_eq_mul_left hkpos
    rw [mul_count_fullCycleType p k, multiset_count_map_eq_card_filter]
    set O := (Finset.univ.image (orbSet p)).filter (fun S => S.card = k)
    have hcard_eq :
        (Multiset.filter (fun a => a.card = k) (Finset.univ.image (orbSet p)).val).card = O.card :=
      congrArg Multiset.card (Finset.filter_val (fun S : Finset (Fin d) => S.card = k) _).symm
    rw [hcard_eq]
    have hbi : Finset.univ.filter (fun u : Fin d => oL p u = k) = O.biUnion id := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, id_eq, O,
        Finset.mem_image]
      constructor
      · intro hu
        exact ⟨orbSet p u, ⟨⟨u, rfl⟩, hu⟩, self_mem_orbSet p u⟩
      · rintro ⟨S, ⟨⟨a, rfl⟩, hS⟩, hu⟩
        rw [← hS]
        exact (oL_of_sameCycle (mem_orbSet.mp hu)).symm
    have hdisj : (O : Set (Finset (Fin d))).PairwiseDisjoint id := by
      intro S1 hS1 S2 hS2 hne
      simp only [Finset.mem_coe, O, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
        true_and] at hS1 hS2
      rcases hS1 with ⟨⟨a, rfl⟩, _⟩
      rcases hS2 with ⟨⟨b, rfl⟩, _⟩
      exact orbSet_disjoint (fun hsc => hne (orbSet_eq_of_sameCycle hsc))
    rw [hbi, Finset.card_biUnion hdisj]
    have hsum : ∑ S ∈ O, (id S).card = ∑ _S ∈ O, k := by
      refine Finset.sum_congr rfl fun S hS => ?_
      simp only [O, Finset.mem_filter] at hS
      exact hS.2
    rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Helper: compute `fullCycleType p` on `Fin d` from `p ^ m = 1` by `decide`. -/
private lemma arc_fullCycleType_of_pow_one {d m : ℕ} (p : Perm (Fin d)) (hm : 0 < m)
    (hpm : p ^ m = 1) (t : Multiset ℕ)
    (hdec : (Finset.univ.image (fun a : Fin d => Finset.univ.filter
      (fun b : Fin d => ∃ k : Fin m, (p ^ (k : ℕ)) a = b))).val.map Finset.card = t) :
    fullCycleType p = t := by
  rw [arc_fullCycleType_eq_image, ← hdec]
  congr 2
  refine Finset.ext fun S => ?_
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  have heq_orb : ∀ a : Fin d, orbSet p a = Finset.univ.filter
      (fun b : Fin d => ∃ k : Fin m, (p ^ (k : ℕ)) a = b) := fun a => by
    refine Finset.ext fun b => ?_
    simp only [mem_orbSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hsc; rcases hsc.exists_nat_pow_eq with ⟨k, hk⟩
      refine ⟨⟨k % m, Nat.mod_lt _ hm⟩, ?_⟩
      have : p ^ k = p ^ (k % m) := by
        conv_lhs => rw [← Nat.div_add_mod k m, pow_add, pow_mul, hpm, one_pow, one_mul]
      simpa [this] using hk
    · rintro ⟨k, hk⟩; exact ⟨(k : ℕ), by simpa using hk⟩
  constructor <;> rintro ⟨a, rfl⟩ <;> exact ⟨a, by rw [heq_orb]⟩

/-- Helper: compute `oL p a` on `Fin d` from `p ^ m = 1` by `decide`. -/
private lemma arc_oL_of_pow_one {d m : ℕ} (p : Perm (Fin d)) (hm : 0 < m)
    (hpm : p ^ m = 1) (a : Fin d) (k : ℕ)
    (hdec : (Finset.univ.filter (fun b : Fin d => ∃ j : Fin m, (p ^ (j : ℕ)) a = b)).card = k) :
    oL p a = k := by
  rw [← hdec]
  unfold oL
  congr 1
  refine Finset.ext fun b => ?_
  simp only [mem_orbSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hsc; rcases hsc.exists_nat_pow_eq with ⟨j, hj⟩
    refine ⟨⟨j % m, Nat.mod_lt _ hm⟩, ?_⟩
    have : p ^ j = p ^ (j % m) := by
      conv_lhs => rw [← Nat.div_add_mod j m, pow_add, pow_mul, hpm, one_pow, one_mul]
    simpa [this] using hj
  · rintro ⟨j, hj⟩; exact ⟨(j : ℕ), by simpa using hj⟩

/-- `H3` `h₂ = 0` magic theorem: when all elements of `br + cr` are `≥ 2`, `w ≠ v`, and
    `gcd(br + cr) * (br.card + cr.card) ≤ max br.sum cr.sum` (automatic when `gcd = 1`!),
    `HasR1Edge d (br.card + cr.card + 1) (w ::ₘ br) (v ::ₘ cr) w v` holds unconditionally. -/
private lemma hasR1Edge_h0_of_h3_ne {d w v : ℕ} {br cr : Multiset ℕ}
    (hw1 : 1 ≤ w) (hv1 : 1 ≤ v) (hwv : w ≠ v)
    (hbr2 : ∀ x ∈ br, 2 ≤ x) (hcr2 : ∀ y ∈ cr, 2 ≤ y)
    (hbs : w + br.sum = d) (hcs : v + cr.sum = d)
    (hgcd : (br + cr).gcd * (br.card + cr.card) ≤ max br.sum cr.sum) :
    HasR1Edge d (br.card + cr.card + 1) (w ::ₘ br) (v ::ₘ cr) w v := by
  by_cases hlt : w < v
  · have hbr_ne : br ≠ 0 := by
      intro h0; subst h0; simp at hbs; omega
    apply hasR1Edge_h0_of_lt hw1 hlt hbr_ne
      (fun x hx => by have := hbr2 x hx; omega) (fun y hy => by have := hcr2 y hy; omega) hbs hcs
    have hdiff : v - w + cr.sum = br.sum := by omega
    have hg_eq : (br + ((v - w) ::ₘ cr)).gcd = (br + cr).gcd := by
      apply Nat.dvd_antisymm
      · refine Multiset.dvd_gcd.mpr fun x hx => Multiset.gcd_dvd ?_
        simp only [Multiset.mem_add, Multiset.mem_cons] at hx ⊢
        rcases hx with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · refine Multiset.dvd_gcd.mpr fun x hx => ?_
        simp only [Multiset.mem_add, Multiset.mem_cons] at hx
        rcases hx with h | rfl | h
        · exact Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl h))
        · have hd_br : (br + cr).gcd ∣ br.sum :=
            Multiset.dvd_sum fun y hy => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hy))
          have hd_cr : (br + cr).gcd ∣ cr.sum :=
            Multiset.dvd_sum fun y hy => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hy))
          exact (Nat.dvd_add_left hd_cr).mp (hdiff.symm ▸ hd_br)
        · exact Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr h))
    rw [hg_eq]
    have hmax : max br.sum cr.sum = br.sum := max_eq_left (by omega)
    rw [hmax] at hgcd; omega
  · have hgt : v < w := by omega
    have hcr_ne : cr ≠ 0 := by
      intro h0; subst h0; simp at hcs; omega
    apply hasR1Edge_h0_of_gt hv1 hgt hcr_ne
      (fun x hx => by have := hbr2 x hx; omega) (fun y hy => by have := hcr2 y hy; omega) hbs hcs
    have hdiff : w - v + br.sum = cr.sum := by omega
    have hg_eq : (((w - v) ::ₘ br) + cr).gcd = (br + cr).gcd := by
      apply Nat.dvd_antisymm
      · refine Multiset.dvd_gcd.mpr fun x hx => Multiset.gcd_dvd ?_
        simp only [Multiset.mem_add, Multiset.mem_cons] at hx ⊢
        rcases hx with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · refine Multiset.dvd_gcd.mpr fun x hx => ?_
        simp only [Multiset.mem_add, Multiset.mem_cons] at hx
        rcases hx with (rfl | h) | h
        · have hd_br : (br + cr).gcd ∣ br.sum :=
            Multiset.dvd_sum fun y hy => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hy))
          have hd_cr : (br + cr).gcd ∣ cr.sum :=
            Multiset.dvd_sum fun y hy => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hy))
          exact (Nat.dvd_add_left hd_br).mp (hdiff.symm ▸ hd_cr)
        · exact Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl h))
        · exact Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr h))
    rw [hg_eq]
    have hmax : max br.sum cr.sum = cr.sum := max_eq_right (by omega)
    rw [hmax] at hgcd; omega

private lemma minSum_succ_ge_add_one {L : List ℕ} (hpos : ∀ x ∈ L, 1 ≤ x)
    {k : ℕ} (hk : k < L.length) :
    minSum L k + 1 ≤ minSum L (k + 1) := by
  unfold minSum
  rw [List.take_succ_eq_append_getElem hk, List.sum_append, List.sum_singleton]
  have := hpos L[k] (List.getElem_mem hk)
  omega

/-- Generalized Head Golden Crossing (`head_super_crossing`): if `L` is sorted ascending with
    `L[0] + Δ + 1 ≤ w`, then `gcMinK L w (t + Δ) ≤ gcMaxK L w t` for all `t` in range. -/
private lemma head_super_crossing {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    (hne : L ≠ []) {w Δ t : ℕ} (hw1 : 1 ≤ w) (hle : ∀ x ∈ L, x ≤ w)
    (hhead : L[0]'(List.length_pos_of_ne_nil hne) + Δ + 1 ≤ w)
    (ht1 : 1 ≤ t) (ht : t + Δ ≤ L.sum + (w - 1)) :
    gcMinK L w (t + Δ) ≤ gcMaxK L w t := by
  have _ := hle
  have hlen_pos : 0 < L.length := List.length_pos_of_ne_nil hne
  have hmax := gcMaxK_spec hw1 ht1 (by omega : t ≤ L.sum + w)
  have hmin := gcMinK_spec (L := L) (w := w) (t := t + Δ) ht
  by_contra hgt
  push Not at hgt
  set k := gcMaxK L w t
  have hk_lt : k < L.length := by omega
  have h1 : maxSum L k + (w - 1) < t + Δ := hmin.2.2 k hgt
  have h2 : t < minSum L (k + 1) + 1 := hmax.2.2 (k + 1) (by omega) (by omega)
  have h3 := head_golden_crossing hsort hk_lt
  omega

/-- Pointwise `avoid11` helper: if `kb, kc` lie in `[gcMinK, gcMaxK]` at `d1` (`2 ≤ d1`),
    `3 ≤ w`, `3 ≤ v`, `maxGapOk (w - 2) Lb`, `maxGapOk (v - 2) Lc`, and `(kb, kc)` is neither
    simultaneously left-tight nor simultaneously right-tight, then one of Options 3–4 of
    `gc_avoid11_split` holds. -/
private lemma gc_avoid11_of_strict {Lb Lc : List ℕ} {w v kb kc d1 : ℕ}
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hgb : maxGapOk (w - 2) Lb) (hgc : maxGapOk (v - 2) Lc)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hd1 : 2 ≤ d1)
    (hkb_le : kb ≤ Lb.length) (hkc_le : kc ≤ Lc.length)
    (hkb_lo : d1 ≤ maxSum Lb kb + (w - 1)) (hkb_hi : minSum Lb kb + 1 ≤ d1)
    (hkc_lo : d1 ≤ maxSum Lc kc + (v - 1)) (hkc_hi : minSum Lc kc + 1 ≤ d1)
    (hnot_lt : d1 < maxSum Lb kb + (w - 1) ∨ d1 < maxSum Lc kc + (v - 1))
    (hnot_rt : minSum Lb kb + 1 < d1 ∨ minSum Lc kc + 1 < d1) :
    (gcCanHit Lb (w - 2) kb (d1 - (w - 2)) (d1 - 2) ∧ gcCanHit Lc (v - 2) kc (d1 - (v - 1)) (d1 - 1) ∧ 2 ≤ d1) ∨
    (gcCanHit Lc (v - 2) kc (d1 - (v - 2)) (d1 - 2) ∧ gcCanHit Lb (w - 2) kb (d1 - (w - 1)) (d1 - 1) ∧ 2 ≤ d1) ∨
    (gcCanHit Lb (w - 2) kb (d1 - (w - 1)) (d1 - 2) ∧ gcCanHit Lc (v - 2) kc (d1 - (v - 2)) (d1 - 1) ∧ 2 ≤ d1) ∨
    (gcCanHit Lb (w - 2) kb (d1 - (w - 2)) (d1 - 1) ∧ gcCanHit Lc (v - 2) kc (d1 - (v - 1)) (d1 - 2) ∧ 2 ≤ d1) := by
  have _ := hgb
  have _ := hgc
  have hmb : minSum Lb kb ≤ maxSum Lb kb := minSum_le_maxSum hsb hkb_le
  have hmc : minSum Lc kc ≤ maxSum Lc kc := minSum_le_maxSum hsc hkc_le
  by_cases hcr : minSum Lc kc + 1 < d1
  · by_cases hbl : d1 < maxSum Lb kb + (w - 1)
    · right; right; right
      refine ⟨⟨by omega, by omega, by omega, ?_⟩, ⟨by omega, by omega, by omega, ?_⟩, hd1⟩
      · by_cases h1 : d1 - (w - 2) ≤ minSum Lb kb
        · left; exact h1
        · right; right; omega
      · by_cases h1 : d1 - (v - 1) ≤ minSum Lc kc
        · left; exact h1
        · right; right; omega
    · have hcl : d1 < maxSum Lc kc + (v - 1) := by omega
      have hbr : minSum Lb kb + 1 < d1 := by omega
      right; right; left
      refine ⟨⟨by omega, by omega, by omega, ?_⟩, ⟨by omega, by omega, by omega, ?_⟩, hd1⟩
      · by_cases h1 : d1 - (w - 1) ≤ minSum Lb kb
        · left; exact h1
        · right; right; omega
      · by_cases h1 : d1 - (v - 2) ≤ minSum Lc kc
        · left; exact h1
        · right; right; omega
  · have hcl : d1 < maxSum Lc kc + (v - 1) := by omega
    have hbr : minSum Lb kb + 1 < d1 := by omega
    right; right; left
    refine ⟨⟨by omega, by omega, by omega, ?_⟩, ⟨by omega, by omega, by omega, ?_⟩, hd1⟩
    · by_cases h1 : d1 - (w - 1) ≤ minSum Lb kb
      · left; exact h1
      · right; right; omega
    · by_cases h1 : d1 - (v - 2) ≤ minSum Lc kc
      · left; exact h1
      · right; right; omega

private lemma gc_master_avoid11_finish {Lb Lc : List ℕ} {w v p_ s target d1 : ℕ}
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hbp : ∀ x ∈ Lb, 1 ≤ x) (hcp : ∀ y ∈ Lc, 1 ≤ y)
    (hgb : maxGapOk (w - 2) Lb) (hgc : maxGapOk (v - 2) Lc)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hp2 : 2 ≤ p_)
    (hhi_b : p_ + s ≤ Lb.sum + (w - 1)) (hhi_c : p_ + s ≤ Lc.sum + (v - 1))
    (hd1_lo : p_ ≤ d1) (hd1_hi : d1 ≤ p_ + s)
    (hkb_le_max : gcMinK Lb w d1 ≤ gcMaxK Lb w d1)
    (hkc_le_max : gcMinK Lc v d1 ≤ gcMaxK Lc v d1)
    (hfl : gcMinK Lb w d1 + gcMinK Lc v d1 ≤ target)
    (hfu : target ≤ gcMaxK Lb w d1 + gcMaxK Lc v d1)
    (hnt_l : gcMinK Lb w d1 + gcMinK Lc v d1 = target →
      d1 < maxSum Lb (gcMinK Lb w d1) + (w - 1) ∨
      d1 < maxSum Lc (gcMinK Lc v d1) + (v - 1))
    (hnt_r : gcMaxK Lb w d1 + gcMaxK Lc v d1 = target →
      minSum Lb (gcMaxK Lb w d1) + 1 < d1 ∨
      minSum Lc (gcMaxK Lc v d1) + 1 < d1) :
    ∃ (d1' : ℕ) (b₁ b₂ c₁ c₂ : Multiset ℕ) (w₁ w₂ v₁ v₂ : ℕ),
      p_ ≤ d1' ∧ d1' ≤ p_ + s ∧
      (Lb : Multiset ℕ) = b₁ + b₂ ∧ (Lc : Multiset ℕ) = c₁ + c₂ ∧
      b₁.card + c₁.card = target ∧
      w₁ + b₁.sum = d1' ∧ v₁ + c₁.sum = d1' ∧
      w₁ + w₂ = w ∧ v₁ + v₂ = v ∧
      1 ≤ w₁ ∧ 1 ≤ w₂ ∧ 1 ≤ v₁ ∧ 1 ≤ v₂ ∧
      3 ≤ w₁ + v₁ ∧ 3 ≤ w₂ + v₂ := by
  have hbmin := gcMinK_spec (L := Lb) (w := w) (t := d1) (by omega)
  have hcmin := gcMinK_spec (L := Lc) (w := v) (t := d1) (by omega)
  have hbmax := gcMaxK_spec (L := Lb) (w := w) (t := d1) (by omega) (by omega) (by omega)
  have hcmax := gcMaxK_spec (L := Lc) (w := v) (t := d1) (by omega) (by omega) (by omega)
  set kb := min (gcMaxK Lb w d1) (target - gcMinK Lc v d1)
  set kc := target - kb
  have hkb_ge : gcMinK Lb w d1 ≤ kb := by dsimp only [kb]; omega
  have hkb_ub : kb ≤ gcMaxK Lb w d1 := Nat.min_le_left _ _
  have hkc_ge : gcMinK Lc v d1 ≤ kc := by dsimp only [kb, kc]; omega
  have hkc_ub : kc ≤ gcMaxK Lc v d1 := by dsimp only [kb, kc]; omega
  have hsum_k : kb + kc = target := by dsimp only [kb, kc]; omega
  have hkb_len : kb ≤ Lb.length := le_trans hkb_ub hbmax.1
  have hkc_len : kc ≤ Lc.length := le_trans hkc_ub hcmax.1
  have hkb_lo' : d1 ≤ maxSum Lb kb + (w - 1) := by
    have hm := maxSum_mono Lb hkb_ge; omega
  have hkc_lo' : d1 ≤ maxSum Lc kc + (v - 1) := by
    have hm := maxSum_mono Lc hkc_ge; omega
  have hkb_hi' : minSum Lb kb + 1 ≤ d1 := by
    have hm := minSum_mono Lb hkb_ub; omega
  have hkc_hi' : minSum Lc kc + 1 ≤ d1 := by
    have hm := minSum_mono Lc hkc_ub; omega
  have hnot_lt' : d1 < maxSum Lb kb + (w - 1) ∨ d1 < maxSum Lc kc + (v - 1) := by
    by_cases heq : gcMinK Lb w d1 + gcMinK Lc v d1 = target
    · have hkb_eq : kb = gcMinK Lb w d1 := by omega
      have hkc_eq : kc = gcMinK Lc v d1 := by omega
      rw [hkb_eq, hkc_eq]; exact hnt_l heq
    · by_cases hbg : gcMinK Lb w d1 < kb
      · left
        have hs1' := maxSum_succ_ge_add_one hbp (by omega : gcMinK Lb w d1 < Lb.length)
        have hm := maxSum_mono Lb (show gcMinK Lb w d1 + 1 ≤ kb by omega)
        omega
      · right
        have hcg : gcMinK Lc v d1 < kc := by omega
        have hs1' := maxSum_succ_ge_add_one hcp (by omega : gcMinK Lc v d1 < Lc.length)
        have hm := maxSum_mono Lc (show gcMinK Lc v d1 + 1 ≤ kc by omega)
        omega
  have hnot_rt' : minSum Lb kb + 1 < d1 ∨ minSum Lc kc + 1 < d1 := by
    by_cases heq : gcMaxK Lb w d1 + gcMaxK Lc v d1 = target
    · have hkb_eq : kb = gcMaxK Lb w d1 := by omega
      have hkc_eq : kc = gcMaxK Lc v d1 := by omega
      rw [hkb_eq, hkc_eq]; exact hnt_r heq
    · by_cases hbl : kb < gcMaxK Lb w d1
      · left
        have hstep1 := minSum_succ_ge_add_one hbp (by omega : kb < Lb.length)
        have hm := minSum_mono Lb (show kb + 1 ≤ gcMaxK Lb w d1 by omega)
        omega
      · right
        have hcl : kc < gcMaxK Lc v d1 := by omega
        have hstep1 := minSum_succ_ge_add_one hcp (by omega : kc < Lc.length)
        have hm := minSum_mono Lc (show kc + 1 ≤ gcMaxK Lc v d1 by omega)
        omega
  have hopt := gc_avoid11_of_strict hsb hsc hgb hgc hw3 hv3 (by omega) hkb_len hkc_len
    hkb_lo' hkb_hi' hkc_lo' hkc_hi' hnot_lt' hnot_rt'
  rcases gc_avoid11_split hsb hsc hgb hgc hkb_len hkc_len (by omega) (by omega) (by omega)
    (by omega) hopt with ⟨b₁, b₂, c₁, c₂, w₁, w₂, v₁, v₂, hLb, hLc, hcb1, hcc1, hsb1, hsc1,
      hw12, hv12, hw1, hw2, hv1, hv2, hwv1, hwv2⟩
  exact ⟨d1, b₁, b₂, c₁, c₂, w₁, w₂, v₁, v₂, hd1_lo, hd1_hi, hLb, hLc, by omega, hsb1, hsc1,
    hw12, hv12, hw1, hw2, hv1, hv2, hwv1, hwv2⟩

private lemma gc_master_avoid11_right_tight {Lb Lc : List ℕ} {w v p_ s target : ℕ}
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hbp : ∀ x ∈ Lb, 1 ≤ x) (hcp : ∀ y ∈ Lc, 1 ≤ y)
    (hble : ∀ x ∈ Lb, x ≤ w) (hcle : ∀ y ∈ Lc, y ≤ v)
    (hnot_all_b : Lb = [] ∨ ∃ x ∈ Lb, x < w) (hnot_all_c : Lc = [] ∨ ∃ y ∈ Lc, y < v)
    (hgb : maxGapOk (w - 2) Lb) (hgc : maxGapOk (v - 2) Lc)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hp2 : 2 ≤ p_) (hs1 : 1 ≤ s)
    (hhi_b : p_ + s ≤ Lb.sum + (w - 1)) (hhi_c : p_ + s ≤ Lc.sum + (v - 1))
    (hfl : gcMinK Lb w (p_ + s) + gcMinK Lc v (p_ + s) ≤ target)
    (hf_eq : gcMaxK Lb w (p_ + s) + gcMaxK Lc v (p_ + s) = target)
    (hrb : minSum Lb (gcMaxK Lb w (p_ + s)) + 1 = p_ + s)
    (hrc : minSum Lc (gcMaxK Lc v (p_ + s)) + 1 = p_ + s)
    (hright_ok : gcMaxK Lb w (p_ + s) + gcMaxK Lc v (p_ + s) = target →
      minSum Lb (gcMaxK Lb w (p_ + s)) + 1 < p_ + s ∨
      minSum Lc (gcMaxK Lc v (p_ + s)) + 1 < p_ + s ∨
      target ≤ gcMaxK Lb w (p_ + s - 1) + gcMaxK Lc v (p_ + s - 1)) :
    ∃ (d1 : ℕ) (b₁ b₂ c₁ c₂ : Multiset ℕ) (w₁ w₂ v₁ v₂ : ℕ),
      p_ ≤ d1 ∧ d1 ≤ p_ + s ∧
      (Lb : Multiset ℕ) = b₁ + b₂ ∧ (Lc : Multiset ℕ) = c₁ + c₂ ∧
      b₁.card + c₁.card = target ∧
      w₁ + b₁.sum = d1 ∧ v₁ + c₁.sum = d1 ∧
      w₁ + w₂ = w ∧ v₁ + v₂ = v ∧
      1 ≤ w₁ ∧ 1 ≤ w₂ ∧ 1 ≤ v₁ ∧ 1 ≤ v₂ ∧
      3 ≤ w₁ + v₁ ∧ 3 ≤ w₂ + v₂ := by
  have hprev_fu : target ≤ gcMaxK Lb w (p_ + s - 1) + gcMaxK Lc v (p_ + s - 1) := by
    rcases hright_ok hf_eq with h1 | h2 | h3
    · omega
    · omega
    · exact h3
  have hprev_fl : gcMinK Lb w (p_ + s - 1) + gcMinK Lc v (p_ + s - 1) ≤ target := by
    have hm1 := gcMinK_mono (L := Lb) (w := w) (by omega : p_ + s - 1 ≤ p_ + s) hhi_b
    have hm2 := gcMinK_mono (L := Lc) (w := v) (by omega : p_ + s - 1 ≤ p_ + s) hhi_c
    omega
  have hkb_le : gcMinK Lb w (p_ + s - 1) ≤ gcMaxK Lb w (p_ + s - 1) :=
    gcMinK_le_gcMaxK hsb hbp hble (by omega) (by omega) (by omega) hnot_all_b
  have hkc_le : gcMinK Lc v (p_ + s - 1) ≤ gcMaxK Lc v (p_ + s - 1) :=
    gcMinK_le_gcMaxK hsc hcp hcle (by omega) (by omega) (by omega) hnot_all_c
  refine gc_master_avoid11_finish hsb hsc hbp hcp hgb hgc hw3 hv3 hp2 hhi_b hhi_c
    (by omega) (by omega) hkb_le hkc_le hprev_fl hprev_fu ?_ ?_
  · intro hleq
    by_contra hlt_both; push Not at hlt_both
    have hbmin_p := gcMinK_spec (L := Lb) (w := w) (t := p_ + s - 1) (by omega)
    have hcmin_p := gcMinK_spec (L := Lc) (w := v) (t := p_ + s - 1) (by omega)
    have hbmin_s := gcMinK_spec (L := Lb) (w := w) (t := p_ + s) hhi_b
    have hcmin_s := gcMinK_spec (L := Lc) (w := v) (t := p_ + s) hhi_c
    have h1 : gcMinK Lb w (p_ + s - 1) < gcMinK Lb w (p_ + s) := by
      by_contra hle; push Not at hle
      have hm := maxSum_mono Lb hle; omega
    have h2 : gcMinK Lc v (p_ + s - 1) < gcMinK Lc v (p_ + s) := by
      by_contra hle; push Not at hle
      have hm := maxSum_mono Lc hle; omega
    omega
  · intro hreq
    by_contra hrt_both; push Not at hrt_both
    have hbmax_p := gcMaxK_spec (L := Lb) (w := w) (t := p_ + s - 1) (by omega) (by omega) (by omega)
    have hm1 := gcMaxK_mono (L := Lb) (w := w) (by omega) (by omega) (by omega : p_ + s - 1 ≤ p_ + s) (by omega)
    have hm2 := gcMaxK_mono (L := Lc) (w := v) (by omega) (by omega) (by omega : p_ + s - 1 ≤ p_ + s) (by omega)
    have heq1 : gcMaxK Lb w (p_ + s - 1) = gcMaxK Lb w (p_ + s) := by omega
    rw [heq1] at hbmax_p; omega

private lemma gc_master_avoid11_left_tight {Lb Lc : List ℕ} {w v p_ s target d1 : ℕ}
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hbp : ∀ x ∈ Lb, 1 ≤ x) (hcp : ∀ y ∈ Lc, 1 ≤ y)
    (hble : ∀ x ∈ Lb, x ≤ w) (hcle : ∀ y ∈ Lc, y ≤ v)
    (hnot_all_b : Lb = [] ∨ ∃ x ∈ Lb, x < w) (hnot_all_c : Lc = [] ∨ ∃ y ∈ Lc, y < v)
    (hgb : maxGapOk (w - 2) Lb) (hgc : maxGapOk (v - 2) Lc)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hp2 : 2 ≤ p_)
    (hhi_b : p_ + s ≤ Lb.sum + (w - 1)) (hhi_c : p_ + s ≤ Lc.sum + (v - 1))
    (hd1_gt : p_ < d1) (hd1_hi : d1 ≤ p_ + s)
    (hf_eq : gcMinK Lb w d1 + gcMinK Lc v d1 = target)
    (hlb : maxSum Lb (gcMinK Lb w d1) + (w - 1) = d1)
    (hlc : maxSum Lc (gcMinK Lc v d1) + (v - 1) = d1)
    (hmid_ok : w = 3 → v = 3 → ∀ t, p_ ≤ t → t < p_ + s →
      gcMaxK Lb w t + gcMaxK Lc v t = target →
      gcMinK Lb w (t + 1) + gcMinK Lc v (t + 1) = target →
      minSum Lb (gcMaxK Lb w t) + 1 = t →
      minSum Lc (gcMaxK Lc v t) + 1 = t →
      maxSum Lb (gcMinK Lb w (t + 1)) + (w - 1) = t + 1 →
      maxSum Lc (gcMinK Lc v (t + 1)) + (v - 1) = t + 1 → False) :
    ∃ (d1' : ℕ) (b₁ b₂ c₁ c₂ : Multiset ℕ) (w₁ w₂ v₁ v₂ : ℕ),
      p_ ≤ d1' ∧ d1' ≤ p_ + s ∧
      (Lb : Multiset ℕ) = b₁ + b₂ ∧ (Lc : Multiset ℕ) = c₁ + c₂ ∧
      b₁.card + c₁.card = target ∧
      w₁ + b₁.sum = d1' ∧ v₁ + c₁.sum = d1' ∧
      w₁ + w₂ = w ∧ v₁ + v₂ = v ∧
      1 ≤ w₁ ∧ 1 ≤ w₂ ∧ 1 ≤ v₁ ∧ 1 ≤ v₂ ∧
      3 ≤ w₁ + v₁ ∧ 3 ≤ w₂ + v₂ := by
  have hbmin := gcMinK_spec (L := Lb) (w := w) (t := d1) (by omega)
  have hcmin := gcMinK_spec (L := Lc) (w := v) (t := d1) (by omega)
  have hmb := minSum_le_maxSum hsb hbmin.1
  have hmc := minSum_le_maxSum hsc hcmin.1
  have hbmax_p := gcMaxK_spec (L := Lb) (w := w) (t := d1 - 1) (by omega) (by omega) (by omega)
  have hcmax_p := gcMaxK_spec (L := Lc) (w := v) (t := d1 - 1) (by omega) (by omega) (by omega)
  have h1 : gcMinK Lb w d1 ≤ gcMaxK Lb w (d1 - 1) := by
    by_contra hc; push Not at hc; have := hbmax_p.2.2 _ hbmin.1 hc; omega
  have h2 : gcMinK Lc v d1 ≤ gcMaxK Lc v (d1 - 1) := by
    by_contra hc; push Not at hc; have := hcmax_p.2.2 _ hcmin.1 hc; omega
  have hprev_fl : gcMinK Lb w (d1 - 1) + gcMinK Lc v (d1 - 1) ≤ target := by
    have hm1 := gcMinK_mono (L := Lb) (w := w) (by omega : d1 - 1 ≤ d1) (by omega)
    have hm2 := gcMinK_mono (L := Lc) (w := v) (by omega : d1 - 1 ≤ d1) (by omega)
    omega
  have hkb_le : gcMinK Lb w (d1 - 1) ≤ gcMaxK Lb w (d1 - 1) :=
    gcMinK_le_gcMaxK hsb hbp hble (by omega) (by omega) (by omega) hnot_all_b
  have hkc_le : gcMinK Lc v (d1 - 1) ≤ gcMaxK Lc v (d1 - 1) :=
    gcMinK_le_gcMaxK hsc hcp hcle (by omega) (by omega) (by omega) hnot_all_c
  refine gc_master_avoid11_finish hsb hsc hbp hcp hgb hgc hw3 hv3 hp2 hhi_b hhi_c
    (by omega) (by omega) hkb_le hkc_le hprev_fl (by omega) ?_ ?_
  · intro hleq
    by_contra hlt_both; push Not at hlt_both
    have hbmin_p := gcMinK_spec (L := Lb) (w := w) (t := d1 - 1) (by omega)
    have hcmin_p := gcMinK_spec (L := Lc) (w := v) (t := d1 - 1) (by omega)
    have hlt1 : gcMinK Lb w (d1 - 1) < gcMinK Lb w d1 := by
      by_contra hle; push Not at hle; have hm := maxSum_mono Lb hle; omega
    have hlt2 : gcMinK Lc v (d1 - 1) < gcMinK Lc v d1 := by
      by_contra hle; push Not at hle; have hm := maxSum_mono Lc hle; omega
    omega
  · intro hreq
    by_contra hrt_both; push Not at hrt_both
    have heq1 : gcMinK Lb w d1 = gcMaxK Lb w (d1 - 1) := by omega
    have heq2 : gcMinK Lc v d1 = gcMaxK Lc v (d1 - 1) := by omega
    have hw_eq : w = 3 := by rw [← heq1] at hrt_both; omega
    have hv_eq : v = 3 := by rw [← heq2] at hrt_both; omega
    have hd1_succ : d1 - 1 + 1 = d1 := by omega
    exact hmid_ok hw_eq hv_eq (d1 - 1) (by omega) (by omega) hreq
      (by rw [hd1_succ]; exact hf_eq)
      (by omega) (by omega) (by rw [hd1_succ]; exact hlb) (by rw [hd1_succ]; exact hlc)

private lemma gc_master_avoid11_neither_tight {Lb Lc : List ℕ} {w v p_ s target d1 : ℕ}
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hbp : ∀ x ∈ Lb, 1 ≤ x) (hcp : ∀ y ∈ Lc, 1 ≤ y)
    (hble : ∀ x ∈ Lb, x ≤ w) (hcle : ∀ y ∈ Lc, y ≤ v)
    (hnot_all_b : Lb = [] ∨ ∃ x ∈ Lb, x < w) (hnot_all_c : Lc = [] ∨ ∃ y ∈ Lc, y < v)
    (hgb : maxGapOk (w - 2) Lb) (hgc : maxGapOk (v - 2) Lc)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hp2 : 2 ≤ p_)
    (hhi_b : p_ + s ≤ Lb.sum + (w - 1)) (hhi_c : p_ + s ≤ Lc.sum + (v - 1))
    (hd1_lo : p_ ≤ d1) (hd1_hi : d1 ≤ p_ + s)
    (hfl : gcMinK Lb w d1 + gcMinK Lc v d1 ≤ target)
    (hfu : target ≤ gcMaxK Lb w d1 + gcMaxK Lc v d1)
    (hrt : ¬ (gcMaxK Lb w d1 + gcMaxK Lc v d1 = target ∧
      minSum Lb (gcMaxK Lb w d1) + 1 = d1 ∧ minSum Lc (gcMaxK Lc v d1) + 1 = d1))
    (hlt : ¬ (gcMinK Lb w d1 + gcMinK Lc v d1 = target ∧
      maxSum Lb (gcMinK Lb w d1) + (w - 1) = d1 ∧ maxSum Lc (gcMinK Lc v d1) + (v - 1) = d1)) :
    ∃ (d1' : ℕ) (b₁ b₂ c₁ c₂ : Multiset ℕ) (w₁ w₂ v₁ v₂ : ℕ),
      p_ ≤ d1' ∧ d1' ≤ p_ + s ∧
      (Lb : Multiset ℕ) = b₁ + b₂ ∧ (Lc : Multiset ℕ) = c₁ + c₂ ∧
      b₁.card + c₁.card = target ∧
      w₁ + b₁.sum = d1' ∧ v₁ + c₁.sum = d1' ∧
      w₁ + w₂ = w ∧ v₁ + v₂ = v ∧
      1 ≤ w₁ ∧ 1 ≤ w₂ ∧ 1 ≤ v₁ ∧ 1 ≤ v₂ ∧
      3 ≤ w₁ + v₁ ∧ 3 ≤ w₂ + v₂ := by
  have hd1_pos : 1 ≤ d1 := by omega
  have hd1_b : d1 ≤ Lb.sum + (w - 1) := by omega
  have hd1_c : d1 ≤ Lc.sum + (v - 1) := by omega
  have hd1_bw : d1 ≤ Lb.sum + w := by omega
  have hd1_cv : d1 ≤ Lc.sum + v := by omega
  have hw2 : 2 ≤ w := by omega
  have hv2 : 2 ≤ v := by omega
  have hw1 : 1 ≤ w := by omega
  have hv1 : 1 ≤ v := by omega
  have hkb_le : gcMinK Lb w d1 ≤ gcMaxK Lb w d1 :=
    gcMinK_le_gcMaxK hsb hbp hble hw2 hd1_pos hd1_b hnot_all_b
  have hkc_le : gcMinK Lc v d1 ≤ gcMaxK Lc v d1 :=
    gcMinK_le_gcMaxK hsc hcp hcle hv2 hd1_pos hd1_c hnot_all_c
  refine gc_master_avoid11_finish hsb hsc hbp hcp hgb hgc hw3 hv3 hp2 hhi_b hhi_c
    hd1_lo hd1_hi hkb_le hkc_le hfl hfu ?_ ?_
  · intro hfeq
    have hbmin := (gcMinK_spec (L := Lb) (w := w) (t := d1) hd1_b).2.1
    have hcmin := (gcMinK_spec (L := Lc) (w := v) (t := d1) hd1_c).2.1
    by_contra hno; push Not at hno
    exact hlt ⟨hfeq, by omega, by omega⟩
  · intro hfeq
    have hbmax := (gcMaxK_spec (L := Lb) (w := w) (t := d1) hw1 hd1_pos hd1_bw).2.1
    have hcmax := (gcMaxK_spec (L := Lc) (w := v) (t := d1) hv1 hd1_pos hd1_cv).2.1
    by_contra hno; push Not at hno
    exact hrt ⟨hfeq, by omega, by omega⟩

/-- Universal Golden Crossing `avoid11` Master Theorem (`gc_master_avoid11`):
    produces a valid `(d1, b1, b2, c1, c2, w1, w2, v1, v2)` split with `p_ ≤ d1 ≤ p_ + s`,
    `b1.card + c1.card = target`, `3 ≤ w1 + v1`, and `3 ≤ w2 + v2`. -/
private lemma gc_master_avoid11 {Lb Lc : List ℕ} {w v p_ s target : ℕ}
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hbp : ∀ x ∈ Lb, 1 ≤ x) (hcp : ∀ y ∈ Lc, 1 ≤ y)
    (hble : ∀ x ∈ Lb, x ≤ w) (hcle : ∀ y ∈ Lc, y ≤ v)
    (hnot_all_b : Lb = [] ∨ ∃ x ∈ Lb, x < w) (hnot_all_c : Lc = [] ∨ ∃ y ∈ Lc, y < v)
    (hgb : maxGapOk (w - 2) Lb) (hgc : maxGapOk (v - 2) Lc)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hp2 : 2 ≤ p_) (hs1 : 1 ≤ s)
    (hhi_b : p_ + s ≤ Lb.sum + (w - 1)) (hhi_c : p_ + s ≤ Lc.sum + (v - 1))
    (hstep : ∀ d1, p_ ≤ d1 → d1 < p_ + s →
      gcMinK Lb w (d1 + 1) + gcMinK Lc v (d1 + 1) ≤ gcMaxK Lb w d1 + gcMaxK Lc v d1 + 1)
    (hlo : gcMinK Lb w p_ + gcMinK Lc v p_ ≤ target)
    (hhi : target ≤ gcMaxK Lb w (p_ + s) + gcMaxK Lc v (p_ + s))
    (hleft_ok : gcMinK Lb w p_ + gcMinK Lc v p_ = target →
      p_ < maxSum Lb (gcMinK Lb w p_) + (w - 1) ∨
      p_ < maxSum Lc (gcMinK Lc v p_) + (v - 1) ∨
      gcMinK Lb w (p_ + 1) + gcMinK Lc v (p_ + 1) ≤ target)
    (hright_ok : gcMaxK Lb w (p_ + s) + gcMaxK Lc v (p_ + s) = target →
      minSum Lb (gcMaxK Lb w (p_ + s)) + 1 < p_ + s ∨
      minSum Lc (gcMaxK Lc v (p_ + s)) + 1 < p_ + s ∨
      target ≤ gcMaxK Lb w (p_ + s - 1) + gcMaxK Lc v (p_ + s - 1))
    (hmid_ok : w = 3 → v = 3 → ∀ d1, p_ ≤ d1 → d1 < p_ + s →
      gcMaxK Lb w d1 + gcMaxK Lc v d1 = target →
      gcMinK Lb w (d1 + 1) + gcMinK Lc v (d1 + 1) = target →
      minSum Lb (gcMaxK Lb w d1) + 1 = d1 →
      minSum Lc (gcMaxK Lc v d1) + 1 = d1 →
      maxSum Lb (gcMinK Lb w (d1 + 1)) + (w - 1) = d1 + 1 →
      maxSum Lc (gcMinK Lc v (d1 + 1)) + (v - 1) = d1 + 1 → False) :
    ∃ (d1 : ℕ) (b₁ b₂ c₁ c₂ : Multiset ℕ) (w₁ w₂ v₁ v₂ : ℕ),
      p_ ≤ d1 ∧ d1 ≤ p_ + s ∧
      (Lb : Multiset ℕ) = b₁ + b₂ ∧ (Lc : Multiset ℕ) = c₁ + c₂ ∧
      b₁.card + c₁.card = target ∧
      w₁ + b₁.sum = d1 ∧ v₁ + c₁.sum = d1 ∧
      w₁ + w₂ = w ∧ v₁ + v₂ = v ∧
      1 ≤ w₁ ∧ 1 ≤ w₂ ∧ 1 ≤ v₁ ∧ 1 ≤ v₂ ∧
      3 ≤ w₁ + v₁ ∧ 3 ≤ w₂ + v₂ := by
  classical
  rcases exists_max_below (P := fun t => gcMinK Lb w t + gcMinK Lc v t ≤ target)
    (by omega : p_ ≤ p_ + s) hlo with ⟨d1, hd1_lo, hd1_hi, hfl, hmax_d1⟩
  have hfu : target ≤ gcMaxK Lb w d1 + gcMaxK Lc v d1 := by
    by_cases htop : d1 = p_ + s
    · rw [htop]; exact hhi
    · have hgt : target < gcMinK Lb w (d1 + 1) + gcMinK Lc v (d1 + 1) := by
        have := hmax_d1 (by omega); omega
      have hst := hstep d1 hd1_lo (by omega)
      omega
  by_cases hrt : gcMaxK Lb w d1 + gcMaxK Lc v d1 = target ∧
      minSum Lb (gcMaxK Lb w d1) + 1 = d1 ∧ minSum Lc (gcMaxK Lc v d1) + 1 = d1
  · rcases hrt with ⟨hf_eq, hrb, hrc⟩
    have hd1_top : d1 = p_ + s := by
      by_contra hne
      have hlt : d1 < p_ + s := by omega
      have hbmax := gcMaxK_spec (L := Lb) (w := w) (t := d1) (by omega) (by omega) (by omega)
      have hcmax := gcMaxK_spec (L := Lc) (w := v) (t := d1) (by omega) (by omega) (by omega)
      have hmb := minSum_le_maxSum hsb hbmax.1
      have hmc := minSum_le_maxSum hsc hcmax.1
      have hbmin_next := gcMinK_spec (L := Lb) (w := w) (t := d1 + 1) (by omega)
      have hcmin_next := gcMinK_spec (L := Lc) (w := v) (t := d1 + 1) (by omega)
      have h1 : gcMinK Lb w (d1 + 1) ≤ gcMaxK Lb w d1 := by
        by_contra hc; push Not at hc; have := hbmin_next.2.2 _ hc; omega
      have h2 : gcMinK Lc v (d1 + 1) ≤ gcMaxK Lc v d1 := by
        by_contra hc; push Not at hc; have := hcmin_next.2.2 _ hc; omega
      exact hmax_d1 hlt (by omega)
    subst hd1_top
    exact gc_master_avoid11_right_tight hsb hsc hbp hcp hble hcle hnot_all_b hnot_all_c
      hgb hgc hw3 hv3 hp2 hs1 hhi_b hhi_c hfl hf_eq hrb hrc hright_ok
  · by_cases hlt : gcMinK Lb w d1 + gcMinK Lc v d1 = target ∧
        maxSum Lb (gcMinK Lb w d1) + (w - 1) = d1 ∧ maxSum Lc (gcMinK Lc v d1) + (v - 1) = d1
    · rcases hlt with ⟨hf_eq, hlb, hlc⟩
      have hd1_gt : p_ < d1 := by
        by_contra hle
        have hd1_eq : d1 = p_ := by omega
        subst hd1_eq
        rcases hleft_ok hf_eq with h1 | h2 | h3
        · omega
        · omega
        · exact hmax_d1 (by omega) h3
      exact gc_master_avoid11_left_tight hsb hsc hbp hcp hble hcle hnot_all_b hnot_all_c
        hgb hgc hw3 hv3 hp2 hhi_b hhi_c hd1_gt hd1_hi hf_eq hlb hlc hmid_ok
    · exact gc_master_avoid11_neither_tight hsb hsc hbp hcp hble hcle hnot_all_b hnot_all_c
        hgb hgc hw3 hv3 hp2 hhi_b hhi_c hd1_lo hd1_hi hfl hfu hrt hlt

/-- `m4_q3_realizable`: solves any `q = 3, h ≥ 1` triple with `2 ∈ b`, `3 ∈ c`, and remaining
    elements `w ∈ b.erase 2`, `v ∈ c.erase 3` satisfying `3 ≤ w`, `2 ≤ v`, `6 ≤ w + v`, by gluing
    `hasR1Edge_universal (d - 4) h p` with the minimal `Fin 4` base `((3, 1), (2, 2), (3, 1))`. -/
private lemma m4_q3_realizable {d h p w v : ℕ} {b' c' : Multiset ℕ}
    (hh : 1 ≤ h) (hp2 : 2 ≤ p) (hpd : p + 4 ≤ d)
    (hw3 : 3 ≤ w) (hv2 : 2 ≤ v) (hwv6 : 6 ≤ w + v)
    (hbp : ∀ x ∈ b', 1 ≤ x) (hcp : ∀ y ∈ c', 1 ≤ y)
    (hbs : w + 2 + b'.sum = d) (hcs : v + 3 + c'.sum = d)
    (hrh : (w ::ₘ 2 ::ₘ b').card + (v ::ₘ 3 ::ₘ c').card + 2 * h = p + 3) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ 3 ::ₘ Multiset.replicate (d - p - 3) 1 ∧
      fullCycleType y = w ::ₘ 2 ::ₘ b' ∧
      fullCycleType z = v ::ₘ 3 ::ₘ c' ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hbase4 : HasR1Edge 4 3 {2, 2} {1, 3} 2 1 := by
    let x4 : Perm (Fin 4) := ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩
    let y4 : Perm (Fin 4) := ⟨![3, 2, 1, 0], ![3, 2, 1, 0], by decide, by decide⟩
    let z4 : Perm (Fin 4) := ⟨![1, 3, 2, 0], ![3, 0, 2, 1], by decide, by decide⟩
    refine ⟨x4, y4, z4, (2 : Fin 4), by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine transitive_of_reach0_xy (by decide) fun u => by
        fin_cases u
        · exact ⟨[], rfl⟩
        · exact ⟨[false], rfl⟩
        · exact ⟨[false, false], rfl⟩
        · exact ⟨[true], rfl⟩
    · exact arc_fullCycleType_of_pow_one x4 (by decide : 0 < 3) (by decide)
        (3 ::ₘ Multiset.replicate (4 - 3) 1) (by decide)
    · exact arc_fullCycleType_of_pow_one y4 (by decide : 0 < 2) (by decide) {2, 2} (by decide)
    · exact arc_fullCycleType_of_pow_one z4 (by decide : 0 < 3) (by decide) {1, 3} (by decide)
    · exact arc_oL_of_pow_one y4 (by decide : 0 < 2) (by decide) 2 2 (by decide)
    · exact arc_oL_of_pow_one z4 (by decide : 0 < 3) (by decide) 2 1 (by decide)
  have h1 : HasR1Edge (d - 4) p ((w - 2) ::ₘ b') ((v - 1) ::ₘ c') (w - 2) (v - 1) := by
    apply hasR1Edge_universal hh hp2 (by omega) (by omega) (by omega) (by omega) hbp hcp
      (by omega) (by omega)
    simp only [Multiset.card_cons] at hrh ⊢; omega
  rcases glue_2edge_r1 h1 hbase4 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine realizable_cast (show (d - 4) + 4 = d by omega) ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, show (d - 4 - p) + (4 - 3) = d - p - 3 by omega]
  · rw [hfy, show w - 2 + 2 = w by omega]; simp only [← Multiset.singleton_add]; ac_rfl
  · rw [hfz, show v - 1 + 1 = v by omega]; simp only [← Multiset.singleton_add]; ac_rfl

private lemma h2_real_cast {d d' : ℕ} {a a' b b' c c' : Multiset ℕ}
    (hd : d = d') (ha : a = a') (hb : b = b') (hc : c = c')
    (h : ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z) :
    ∃ x y z : Perm (Fin d'),
      fullCycleType x = a' ∧ fullCycleType y = b' ∧ fullCycleType z = c' ∧
      x * y * z = 1 ∧ Transitive x y z := by
  subst hd ha hb hc; exact h

private lemma h2_swap_bc {d : ℕ} {a b c : Multiset ℕ}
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

private lemma h2_ms_ge_sum {m : Multiset ℕ} {k : ℕ} (hk : ∀ x ∈ m, k ≤ x) :
    k * m.card ≤ m.sum := by
  induction m using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    have ha := hk a (Multiset.mem_cons_self a s)
    have hs := ih (fun x hx => hk x (Multiset.mem_cons_of_mem hx))
    simp only [Multiset.card_cons, Multiset.sum_cons]
    have : k * (s.card + 1) = k * s.card + k := by ring
    omega

private lemma h2_hasR1Edge_h0_of_one {d w v : ℕ} {br cr : Multiset ℕ}
    (hf3 : 3 ≤ br.card + cr.card + 1) (hw1 : 1 ≤ w) (hv1 : 1 ≤ v) (hwv3 : 3 ≤ w + v)
    (hbrp : ∀ x ∈ br, 0 < x) (hcrp : ∀ y ∈ cr, 0 < y)
    (hbs : w + br.sum = d) (hcs : v + cr.sum = d)
    (hfd : br.card + cr.card + 1 ≤ d) (h1 : 1 ∈ br ∨ 1 ∈ cr) :
    HasR1Edge d (br.card + cr.card + 1) (w ::ₘ br) (v ::ₘ cr) w v := by
  have hmt := universal_multiTree_edgeAt d hf3 hw1 hv1 hwv3 hbrp hcrp hbs hcs hfd h1
  have hr := hasR1Edge_of_multiTreeEdgeAt hmt
  have hcard : (w ::ₘ br).card + (v ::ₘ cr).card - 1 = br.card + cr.card + 1 := by
    simp only [Multiset.card_cons]; omega
  rwa [hcard] at hr

/-- Universal `2 * g ≤ M` genus-0 marked-edge lemma: whenever every element of `br` and `cr`
    is `≥ M ≥ 2` and `2 * (br + cr).gcd ≤ M`, `HasR1Edge` holds for any `w ≠ v`. -/
private lemma h2_hasR1Edge_h0_of_2g_le_M {d w v M : ℕ} {br cr : Multiset ℕ}
    (hw1 : 1 ≤ w) (hv1 : 1 ≤ v) (hwv : w ≠ v) (hM2 : 2 ≤ M)
    (hbrM : ∀ x ∈ br, M ≤ x) (hcrM : ∀ y ∈ cr, M ≤ y)
    (hbs : w + br.sum = d) (hcs : v + cr.sum = d)
    (h2g : 2 * (br + cr).gcd ≤ M) :
    HasR1Edge d (br.card + cr.card + 1) (w ::ₘ br) (v ::ₘ cr) w v := by
  have hbM : M * br.card ≤ br.sum := h2_ms_ge_sum hbrM
  have hcM : M * cr.card ≤ cr.sum := h2_ms_ge_sum hcrM
  have hmul : 2 * ((br + cr).gcd * (br.card + cr.card)) ≤ M * (br.card + cr.card) := by
    calc 2 * ((br + cr).gcd * (br.card + cr.card))
        = (2 * (br + cr).gcd) * (br.card + cr.card) := by ring
      _ ≤ M * (br.card + cr.card) := Nat.mul_le_mul_right _ h2g
  have hsum : M * (br.card + cr.card) ≤ br.sum + cr.sum := by
    rw [Nat.mul_add]; omega
  exact hasR1Edge_h0_of_h3_ne hw1 hv1 hwv
    (fun x hx => le_trans hM2 (hbrM x hx)) (fun y hy => le_trans hM2 (hcrM y hy))
    hbs hcs (by omega)

/-- Whenever `|b2.sum - c2.sum| = 1`, `(b2 + c2).gcd = 1` automatically (no `{M, y}` needed). -/
private lemma h2_hasR1Edge_h0_of_diff_one {d2 w2 v2 : ℕ} {b2 c2 : Multiset ℕ}
    (hw1 : 1 ≤ w2) (hv1 : 1 ≤ v2)
    (hb2 : ∀ x ∈ b2, 2 ≤ x) (hc2 : ∀ y ∈ c2, 2 ≤ y)
    (hbs : w2 + b2.sum = d2) (hcs : v2 + c2.sum = d2)
    (hdiff : b2.sum + 1 = c2.sum ∨ c2.sum + 1 = b2.sum) :
    HasR1Edge d2 (b2.card + c2.card + 1) (w2 ::ₘ b2) (v2 ::ₘ c2) w2 v2 := by
  have hwv : w2 ≠ v2 := by omega
  have hg1 : (b2 + c2).gcd = 1 := by
    have hgb : (b2 + c2).gcd ∣ b2.sum :=
      Multiset.dvd_sum (fun x hx => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hx)))
    have hgc : (b2 + c2).gcd ∣ c2.sum :=
      Multiset.dvd_sum (fun y hy => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hy)))
    rcases hdiff with h | h
    · rw [← h] at hgc; exact Nat.dvd_one.mp ((Nat.dvd_add_right hgb).mp hgc)
    · rw [← h] at hgb; exact Nat.dvd_one.mp ((Nat.dvd_add_right hgc).mp hgb)
  exact h2_hasR1Edge_h0_of_2g_le_M hw1 hv1 hwv le_rfl hb2 hc2 hbs hcs (by rw [hg1])

private lemma h2_avoid11_of_strict {Lb Lc : List ℕ} {w v kb kc tb tc : ℕ}
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (htb1 : 1 ≤ tb) (htc1 : 1 ≤ tc)
    (hkb_le : kb ≤ Lb.length) (hkc_le : kc ≤ Lc.length)
    (hkb_lo : tb ≤ maxSum Lb kb + (w - 1)) (hkb_hi : minSum Lb kb + 1 ≤ tb)
    (hkc_lo : tc ≤ maxSum Lc kc + (v - 1)) (hkc_hi : minSum Lc kc + 1 ≤ tc)
    (hnot_lt : tb < maxSum Lb kb + (w - 1) ∨ tc < maxSum Lc kc + (v - 1))
    (hnot_rt : minSum Lb kb + 1 < tb ∨ minSum Lc kc + 1 < tc) :
    (gcCanHit Lb (w - 2) kb (tb - (w - 2)) (tb - 2) ∧ gcCanHit Lc (v - 2) kc (tc - (v - 1)) (tc - 1) ∧ 2 ≤ tb) ∨
    (gcCanHit Lc (v - 2) kc (tc - (v - 2)) (tc - 2) ∧ gcCanHit Lb (w - 2) kb (tb - (w - 1)) (tb - 1) ∧ 2 ≤ tc) ∨
    (gcCanHit Lb (w - 2) kb (tb - (w - 1)) (tb - 2) ∧ gcCanHit Lc (v - 2) kc (tc - (v - 2)) (tc - 1) ∧ 2 ≤ tb) ∨
    (gcCanHit Lb (w - 2) kb (tb - (w - 2)) (tb - 1) ∧ gcCanHit Lc (v - 2) kc (tc - (v - 1)) (tc - 2) ∧ 2 ≤ tc) := by
  have hmb : minSum Lb kb ≤ maxSum Lb kb := minSum_le_maxSum hsb hkb_le
  have hmc : minSum Lc kc ≤ maxSum Lc kc := minSum_le_maxSum hsc hkc_le
  by_cases hcr : minSum Lc kc + 1 < tc
  · by_cases hbl : tb < maxSum Lb kb + (w - 1)
    · right; right; right
      refine ⟨⟨by omega, by omega, by omega, ?_⟩, ⟨by omega, by omega, by omega, ?_⟩, by omega⟩
      · by_cases h1 : tb - (w - 2) ≤ minSum Lb kb
        · left; exact h1
        · right; right; omega
      · by_cases h1 : tc - (v - 1) ≤ minSum Lc kc
        · left; exact h1
        · right; right; omega
    · have hcl : tc < maxSum Lc kc + (v - 1) := by omega
      have hbr : minSum Lb kb + 1 < tb := by omega
      right; right; left
      refine ⟨⟨by omega, by omega, by omega, ?_⟩, ⟨by omega, by omega, by omega, ?_⟩, by omega⟩
      · by_cases h1 : tb - (w - 1) ≤ minSum Lb kb
        · left; exact h1
        · right; right; omega
      · by_cases h1 : tc - (v - 2) ≤ minSum Lc kc
        · left; exact h1
        · right; right; omega
  · have hcl : tc < maxSum Lc kc + (v - 1) := by omega
    have hbr : minSum Lb kb + 1 < tb := by omega
    right; right; left
    refine ⟨⟨by omega, by omega, by omega, ?_⟩, ⟨by omega, by omega, by omega, ?_⟩, by omega⟩
    · by_cases h1 : tb - (w - 1) ≤ minSum Lb kb
      · left; exact h1
      · right; right; omega
    · by_cases h1 : tc - (v - 2) ≤ minSum Lc kc
      · left; exact h1
      · right; right; omega

private lemma h2_gc_shift_point {Lb Lc : List ℕ} {w v sb sc d2 target : ℕ}
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hbp : ∀ x ∈ Lb, 1 ≤ x) (hcp : ∀ y ∈ Lc, 1 ≤ y)
    (hble : ∀ x ∈ Lb, x ≤ w) (hcle : ∀ y ∈ Lc, y ≤ v)
    (hnot_all_b : Lb = [] ∨ ∃ x ∈ Lb, x < w) (hnot_all_c : Lc = [] ∨ ∃ y ∈ Lc, y < v)
    (hgb : maxGapOk (w - 2) Lb) (hgc : maxGapOk (v - 2) Lc)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v)
    (htb1 : 1 ≤ d2 - sb) (htc1 : 1 ≤ d2 - sc)
    (htb_hi : d2 - sb ≤ Lb.sum + (w - 1)) (htc_hi : d2 - sc ≤ Lc.sum + (v - 1))
    (hlo : gcMinK Lb w (d2 - sb) + gcMinK Lc v (d2 - sc) ≤ target)
    (hhi : target ≤ gcMaxK Lb w (d2 - sb) + gcMaxK Lc v (d2 - sc))
    (hnot_lt : gcMinK Lb w (d2 - sb) + gcMinK Lc v (d2 - sc) = target →
      d2 - sb < maxSum Lb (gcMinK Lb w (d2 - sb)) + (w - 1) ∨
      d2 - sc < maxSum Lc (gcMinK Lc v (d2 - sc)) + (v - 1))
    (hnot_rt : gcMaxK Lb w (d2 - sb) + gcMaxK Lc v (d2 - sc) = target →
      minSum Lb (gcMaxK Lb w (d2 - sb)) + 1 < d2 - sb ∨
      minSum Lc (gcMaxK Lc v (d2 - sc)) + 1 < d2 - sc) :
    ∃ (b1 b2 c1 c2 : Multiset ℕ) (w1 w2 v1 v2 : ℕ),
      (Lb : Multiset ℕ) = b1 + b2 ∧ (Lc : Multiset ℕ) = c1 + c2 ∧
      b2.card + c2.card = target ∧
      w2 + b2.sum = d2 - sb ∧ v2 + c2.sum = d2 - sc ∧
      w1 + w2 = w ∧ v1 + v2 = v ∧
      1 ≤ w1 ∧ 1 ≤ w2 ∧ 1 ≤ v1 ∧ 1 ≤ v2 ∧
      3 ≤ w1 + v1 ∧ 3 ≤ w2 + v2 := by
  set tb := d2 - sb
  set tc := d2 - sc
  set kbm := gcMinK Lb w tb
  set kbM := gcMaxK Lb w tb
  set kcm := gcMinK Lc v tc
  set kcM := gcMaxK Lc v tc
  have hbm_le : kbm ≤ kbM := gcMinK_le_gcMaxK hsb hbp hble (by omega) htb1 htb_hi hnot_all_b
  have hcm_le : kcm ≤ kcM := gcMinK_le_gcMaxK hsc hcp hcle (by omega) htc1 htc_hi hnot_all_c
  have hbm_sp : kbm ≤ Lb.length ∧ tb ≤ maxSum Lb kbm + (w - 1) ∧
      ∀ k < kbm, maxSum Lb k + (w - 1) < tb := gcMinK_spec (L := Lb) (w := w) (t := tb) htb_hi
  have hbM_sp : kbM ≤ Lb.length ∧ minSum Lb kbM + 1 ≤ tb ∧
      ∀ k ≤ Lb.length, kbM < k → tb < minSum Lb k + 1 :=
    gcMaxK_spec (L := Lb) (w := w) (t := tb) (by omega) htb1 (by omega)
  have hcm_sp : kcm ≤ Lc.length ∧ tc ≤ maxSum Lc kcm + (v - 1) ∧
      ∀ k < kcm, maxSum Lc k + (v - 1) < tc := gcMinK_spec (L := Lc) (w := v) (t := tc) htc_hi
  have hcM_sp : kcM ≤ Lc.length ∧ minSum Lc kcM + 1 ≤ tc ∧
      ∀ k ≤ Lc.length, kcM < k → tc < minSum Lc k + 1 :=
    gcMaxK_spec (L := Lc) (w := v) (t := tc) (by omega) htc1 (by omega)
  set kb := max kbm (target - kcM)
  set kc := target - kb
  have hkb_ge : kbm ≤ kb := le_max_left _ _
  have hkb_le : kb ≤ kbM := max_le hbm_le (by omega)
  have hkc_ge : kcm ≤ kc := by omega
  have hkc_le : kc ≤ kcM := by omega
  have hkb_lo : tb ≤ maxSum Lb kb + (w - 1) :=
    le_trans hbm_sp.2.1 (by have := maxSum_mono Lb hkb_ge; omega)
  have hkb_hi : minSum Lb kb + 1 ≤ tb :=
    le_trans (by have := minSum_mono Lb hkb_le; omega) hbM_sp.2.1
  have hkc_lo : tc ≤ maxSum Lc kc + (v - 1) :=
    le_trans hcm_sp.2.1 (by have := maxSum_mono Lc hkc_ge; omega)
  have hkc_hi : minSum Lc kc + 1 ≤ tc :=
    le_trans (by have := minSum_mono Lc hkc_le; omega) hcM_sp.2.1
  have hnlt : tb < maxSum Lb kb + (w - 1) ∨ tc < maxSum Lc kc + (v - 1) := by
    by_cases heq : kbm + kcm = target
    · have hkb_e : kb = kbm := by omega
      have hkc_e : kc = kcm := by omega
      rw [hkb_e, hkc_e]; exact hnot_lt heq
    · by_cases hb_gt : kbm < kb
      · left
        have h1 : maxSum Lb kbm + 1 ≤ maxSum Lb kb := by
          have hs1 := maxSum_succ_ge_add_one hbp (k := kbm) (by omega)
          have hs2 := maxSum_mono Lb (by omega : kbm + 1 ≤ kb)
          omega
        omega
      · right
        have hc_gt : kcm < kc := by omega
        have h1 : maxSum Lc kcm + 1 ≤ maxSum Lc kc := by
          have hs1 := maxSum_succ_ge_add_one hcp (k := kcm) (by omega)
          have hs2 := maxSum_mono Lc (by omega : kcm + 1 ≤ kc)
          omega
        omega
  have hnrt : minSum Lb kb + 1 < tb ∨ minSum Lc kc + 1 < tc := by
    by_cases heq : kbM + kcM = target
    · have hkb_e : kb = kbM := by omega
      have hkc_e : kc = kcM := by omega
      rw [hkb_e, hkc_e]; exact hnot_rt heq
    · by_cases hb_lt : kb < kbM
      · left
        have h1 : minSum Lb kb + 1 ≤ minSum Lb kbM := by
          have hs1 := minSum_succ_ge_add_one hbp (k := kb) (by omega)
          have hs2 := minSum_mono Lb (by omega : kb + 1 ≤ kbM)
          omega
        omega
      · right
        have hc_lt : kc < kcM := by omega
        have h1 : minSum Lc kc + 1 ≤ minSum Lc kcM := by
          have hs1 := minSum_succ_ge_add_one hcp (k := kc) (by omega)
          have hs2 := minSum_mono Lc (by omega : kc + 1 ≤ kcM)
          omega
        omega
  have hopt := h2_avoid11_of_strict hsb hsc hw3 hv3 htb1 htc1
    (le_trans hkb_le hbM_sp.1) (le_trans hkc_le hcM_sp.1) hkb_lo hkb_hi hkc_lo hkc_hi hnlt hnrt
  rcases gc_avoid11_split hsb hsc hgb hgc (le_trans hkb_le hbM_sp.1) (le_trans hkc_le hcM_sp.1)
      (by omega) (by omega) htb1 htc1 hopt with
    ⟨b2, b1, c2, c1, w2, w1, v2, v1, hspb, hspc, hcb, hcc, hwb, hvc, hww, hvv,
      hw21, hw11, hv21, hv11, hwv2, hwv1⟩
  exact ⟨b1, b2, c1, c2, w1, w2, v1, v2, by rw [hspb, add_comm], by rw [hspc, add_comm],
    by omega, hwb, hvc, by omega, by omega, hw11, hw21, hv11, hv21, hwv1, hwv2⟩

/-- Decompose a degree-`d` branch `a` with `r(a) = 2`, `2 ∉ a`, `3 ≤ a.card` as `{p, q, 1^s}`. -/
private lemma h2_r1_decomp_a {d : ℕ} {a : Multiset ℕ}
    (ha : Branch d a) (ha3 : 3 ≤ a.card)
    (hra2 : (a.filter (2 ≤ ·)).card = 2) (h2a : 2 ∉ a) :
    ∃ p q s : ℕ, 3 ≤ q ∧ q ≤ p ∧ 1 ≤ s ∧ p + q + s = d ∧
      a = p ::ₘ q ::ₘ Multiset.replicate s 1 := by
  have ha_pos : ∀ x ∈ a, 1 ≤ x := fun x hx => ha.1 x hx
  have hsplit : a = a.filter (2 ≤ ·) + a.filter (fun x => ¬ 2 ≤ x) :=
    (Multiset.filter_add_not (2 ≤ ·) a).symm
  rcases Multiset.card_eq_two.mp hra2 with ⟨u, v, huv⟩
  have hu_mem : u ∈ a.filter (2 ≤ ·) := by rw [huv]; exact Multiset.mem_cons_self _ _
  have hv_mem : v ∈ a.filter (2 ≤ ·) := by
    rw [huv]; exact Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _)
  have hu_ge3 : 3 ≤ u := by
    have h1 := (Multiset.mem_filter.mp hu_mem).2
    have h2 : u ≠ 2 := fun h => h2a (h ▸ (Multiset.mem_filter.mp hu_mem).1)
    omega
  have hv_ge3 : 3 ≤ v := by
    have h1 := (Multiset.mem_filter.mp hv_mem).2
    have h2 : v ≠ 2 := fun h => h2a (h ▸ (Multiset.mem_filter.mp hv_mem).1)
    omega
  set s := (a.filter (fun x => ¬ 2 ≤ x)).card
  have hones : a.filter (fun x => ¬ 2 ≤ x) = Multiset.replicate s 1 := by
    rw [Multiset.eq_replicate]
    refine ⟨rfl, fun x hx => ?_⟩
    have h1 := ha_pos x (Multiset.mem_filter.mp hx).1
    have h2 := (Multiset.mem_filter.mp hx).2
    omega
  have ha_eq : a = u ::ₘ v ::ₘ Multiset.replicate s 1 := by
    rw [hsplit, huv, hones]
    simp only [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
  have hs1 : 1 ≤ s := by
    have hc := congrArg Multiset.card ha_eq
    simp only [Multiset.card_cons, Multiset.card_replicate] at hc; omega
  have hsum : u + v + s = d := by
    have hs := congrArg Multiset.sum ha_eq
    simp only [ha.2.1, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs; omega
  by_cases huv_le : v ≤ u
  · exact ⟨u, v, s, hv_ge3, huv_le, hs1, hsum, ha_eq⟩
  · refine ⟨v, u, s, hu_ge3, by omega, hs1, by omega, ?_⟩
    rw [ha_eq, Multiset.cons_swap]

/-- Append a `z`-lifting step (`x2 = t2 * ext0 x1`, `y2 = ext0 y1`, `z2 = ext0 z1 * t2` at a
    `z1`-fixed point `z0` lying on `g1`'s `x1`-cycle): adds `1` to `p`, `{1}` to `y`, and turns
    the `1`-cycle at `z0` into a `2`-cycle in `z`, preserving all `y`-corners and `uP`/`uQ`. -/

-- =========================================================================
-- Shared Core Helpers for H2.R1.H2
-- =========================================================================

private lemma sh_decomp_const1 {d : ℕ} {b : Multiset ℕ}
    (hb : Branch d b) (_hb3 : 3 ≤ b.card) (hrb2 : 2 ≤ (b.filter (2 ≤ ·)).card)
    (hcb : ∃ w, 3 ≤ w ∧ ∀ x ∈ b, x = w ∨ x = 1) :
    ∃ w k m : ℕ, 3 ≤ w ∧ 2 ≤ k ∧ 1 ≤ m ∧ w * k + m = d ∧ k + m = b.card ∧
      b = Multiset.replicate k w + Multiset.replicate m 1 := by
  rcases hcb with ⟨w, hw3, hbw⟩
  have h1b : 1 ∈ b := by
    by_contra h1
    have hallw : ∀ x ∈ b, x = w := fun x hx => by
      rcases hbw x hx with rfl | rfl
      · rfl
      · exact False.elim (h1 hx)
    have hdvd : w ∣ b.gcd := Multiset.dvd_gcd.mpr (fun x hx => by rw [hallw x hx])
    rw [hb.2.2.2] at hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  set k := b.count w
  set m := b.count 1
  have hbm : b = Multiset.replicate k w + Multiset.replicate m 1 := by
    ext x
    rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
    by_cases hxw : x = w
    · rw [hxw, if_pos rfl, if_neg (by omega : (1 : ℕ) ≠ w), add_zero]
    · by_cases hx1 : x = 1
      · rw [hx1, if_neg (by omega : w ≠ 1), if_pos rfl, zero_add]
      · simp only [show w ≠ x from Ne.symm hxw, show (1 : ℕ) ≠ x from Ne.symm hx1, ↓reduceIte, add_zero]
        exact Multiset.count_eq_zero.mpr (fun hxm => by
          rcases hbw x hxm with h | h <;> contradiction)
  have hm1 : 1 ≤ m := Multiset.count_pos.mpr h1b
  have hcard : k + m = b.card := by
    have := congrArg Multiset.card hbm
    simp only [Multiset.card_add, Multiset.card_replicate] at this
    omega
  have hsum : w * k + m = d := by
    have := congrArg Multiset.sum hbm
    simp only [hb.2.1, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at this
    rw [mul_comm w k]; omega
  have hk2 : 2 ≤ k := by
    have hfilt : b.filter (2 ≤ ·) = Multiset.replicate k w := by
      rw [hbm, Multiset.filter_add]
      have h1 : (Multiset.replicate k w).filter (2 ≤ ·) = Multiset.replicate k w :=
        Multiset.filter_eq_self.mpr (fun x hx => by
          rw [Multiset.mem_replicate.mp hx |>.2]; omega)
      have h2 : (Multiset.replicate m 1).filter (2 ≤ ·) = 0 :=
        Multiset.filter_eq_nil.mpr (fun x hx => by
          rw [Multiset.mem_replicate.mp hx |>.2]; omega)
      rw [h1, h2, add_zero]
    rw [hfilt, Multiset.card_replicate] at hrb2
    exact hrb2
  exact ⟨w, k, m, hw3, hk2, hm1, hsum, hcard, hbm⟩

private lemma sh_decomp_max {d : ℕ} {c : Multiset ℕ}
    (hc : Branch d c) (hc3 : 3 ≤ c.card) (hr3c : 1 ≤ (c.filter (3 ≤ ·)).card) :
    ∃ (Lc : List ℕ) (v : ℕ), Lc.Pairwise (· ≤ ·) ∧ 3 ≤ v ∧
      c = v ::ₘ (Lc : Multiset ℕ) ∧
      (∀ y ∈ Lc, 1 ≤ y) ∧ (∀ y ∈ Lc, y ≤ v) ∧
      (¬ (∃ v0, 3 ≤ v0 ∧ ∀ y ∈ c, y = v0 ∨ y = 1) →
        (∃ y ∈ Lc, 2 ≤ y ∧ y < v) ∧ maxGapOk (v - 2) Lc) := by
  have hc_ne : c ≠ 0 := by intro h; rw [h] at hc3; simp at hc3
  rcases multiset_max_exists hc_ne with ⟨v, hv_mem, hv_max⟩
  have hv3 : 3 ≤ v := by
    have hne : c.filter (3 ≤ ·) ≠ 0 := by intro h; rw [h] at hr3c; simp at hr3c
    rcases Multiset.exists_mem_of_ne_zero hne with ⟨y, hy⟩
    have hy3 := (Multiset.mem_filter.mp hy).2
    have hyv := hv_max y (Multiset.mem_filter.mp hy).1
    omega
  set cr := c.erase v
  set Lc := cr.sort (· ≤ ·)
  have hsc : Lc.Pairwise (· ≤ ·) := Multiset.pairwise_sort cr (· ≤ ·)
  have hLc_coe : (Lc : Multiset ℕ) = cr := Multiset.sort_eq cr (· ≤ ·)
  have hc_eq : c = v ::ₘ (Lc : Multiset ℕ) := by
    rw [hLc_coe]; exact (Multiset.cons_erase hv_mem).symm
  have hLc_pos : ∀ y ∈ Lc, 1 ≤ y := fun y hy =>
    hc.1 y (Multiset.mem_of_mem_erase (hLc_coe ▸ Multiset.mem_coe.mpr hy))
  have hLc_le : ∀ y ∈ Lc, y ≤ v := fun y hy =>
    hv_max y (Multiset.mem_of_mem_erase (hLc_coe ▸ Multiset.mem_coe.mpr hy))
  refine ⟨Lc, v, hsc, hv3, hc_eq, hLc_pos, hLc_le, ?_⟩
  intro hnc
  have hmid : ∃ y ∈ Lc, 2 ≤ y ∧ y < v := by
    by_contra hno; push Not at hno
    apply hnc; refine ⟨v, hv3, fun y hy => ?_⟩
    rw [hc_eq] at hy
    rcases Multiset.mem_cons.mp hy with rfl | hyL
    · left; rfl
    · have hyL' : y ∈ Lc := Multiset.mem_coe.mp hyL
      have hp := hLc_pos y hyL'
      have hl := hLc_le y hyL'
      by_cases h2 : 2 ≤ y
      · left; have := hno y hyL' h2; omega
      · right; omega
  have hgc : maxGapOk (v - 2) Lc := by
    rcases maxGapOk_w_sub2_or_1w hsc hv3 hLc_pos hLc_le with h | h1v
    · exact h
    · exfalso; rcases hmid with ⟨y, hy, h2, hlt⟩
      rcases h1v y hy with rfl | rfl <;> omega
  exact ⟨hmid, hgc⟩

private lemma sh_maxGapOk_full {L : List ℕ} {w : ℕ}
    (hw2 : 2 ≤ w) (hlo : ∀ x ∈ L, 1 ≤ x) (hhi : ∀ x ∈ L, x ≤ w) :
    maxGapOk (w - 1) L := by
  intro i hi
  have h1 := hlo L[i] (List.getElem_mem (by omega))
  have h2 := hhi L[i + 1] (List.getElem_mem hi)
  omega

private lemma sh_const1_sub_mod {s : Multiset ℕ} {w : ℕ} (hw2 : 2 ≤ w)
    (hs : ∀ x ∈ s, x = 1 ∨ x = w) :
    s.sum % (w - 1) = s.card % (w - 1) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha := hs a (Multiset.mem_cons_self a t)
    have ht := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
    simp only [Multiset.sum_cons, Multiset.card_cons]
    rcases ha with rfl | haw
    · rw [Nat.add_mod, ht, ← Nat.add_mod, add_comm]
    · rw [haw]
      have hw_eq : w + t.sum = (w - 1) + (1 + t.sum) := by omega
      rw [hw_eq, Nat.add_mod_left, Nat.add_mod, ht, ← Nat.add_mod, add_comm]

private lemma sh_const1_list_pairwise (a b w : ℕ) (hw1 : 1 ≤ w) :
    (List.replicate a 1 ++ List.replicate b w).Pairwise (· ≤ ·) := by
  rw [List.pairwise_append]
  refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),
    List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
  intro x hx y hy
  rw [(List.mem_replicate.mp hx).2, (List.mem_replicate.mp hy).2]
  exact hw1

private lemma sh_const1_list_mem {a b w x : ℕ}
    (hx : x ∈ List.replicate a 1 ++ List.replicate b w) : x = 1 ∨ x = w := by
  rcases List.mem_append.mp hx with h1 | h2
  · left; exact (List.mem_replicate.mp h1).2
  · right; exact (List.mem_replicate.mp h2).2

private lemma sh_const1_list_minSum (a b w k : ℕ) (hk : k ≤ a + b) :
    minSum (List.replicate a 1 ++ List.replicate b w) k =
      if k ≤ a then k else a + w * (k - a) := by
  unfold minSum
  rw [List.take_append, List.take_replicate, List.take_replicate,
    List.sum_append, List.sum_replicate, List.sum_replicate, smul_eq_mul, smul_eq_mul]
  simp only [List.length_replicate]
  split_ifs with hka
  · have h1 : min k a = k := Nat.min_eq_left hka
    have h2 : k - a = 0 := by omega
    rw [h1, h2]; simp
  · have h1 : min k a = a := Nat.min_eq_right (by omega)
    have h2 : min (k - a) b = k - a := Nat.min_eq_left (by omega)
    rw [h1, h2]; ring

private lemma sh_const1_list_maxSum (a b w k : ℕ) (hk : k ≤ a + b) :
    maxSum (List.replicate a 1 ++ List.replicate b w) k =
      if k ≤ b then w * k else w * b + (k - b) := by
  have hcomp := minSum_add_maxSum_compl (List.replicate a 1 ++ List.replicate b w)
    (k := a + b - k) (by simp)
  have hlen : (List.replicate a 1 ++ List.replicate b w).length = a + b := by simp
  have hsum : (List.replicate a 1 ++ List.replicate b w).sum = a + w * b := by
    simp [List.sum_replicate, smul_eq_mul]; ring
  rw [hlen, hsum, show a + b - (a + b - k) = k by omega] at hcomp
  have hm := sh_const1_list_minSum a b w (a + b - k) (by omega)
  rw [hm] at hcomp
  by_cases hkb : k ≤ b
  · rw [if_pos hkb]
    by_cases hka : a + b - k ≤ a
    · rw [if_pos hka] at hcomp
      have : k = b := by omega
      subst this; omega
    · rw [if_neg hka] at hcomp
      have hmul : w * (a + b - k - a) + w * k = w * b := by
        rw [← Nat.mul_add, show a + b - k - a + k = b by omega]
      omega
  · rw [if_neg hkb]
    rw [if_pos (by omega : a + b - k ≤ a)] at hcomp
    omega

private lemma sh_glue_leaf2 {d d1 f1 f2 s w v w1 w2 v1 v2 : ℕ}
    {b1 b2 c1 c2 : Multiset ℕ}
    (hf1 : 3 ≤ f1) (hf2 : 3 ≤ f2) (hf12s : f1 + f2 + s = d)
    (hd1_lo : f1 ≤ d1) (hd1_hi : d1 ≤ f1 + s)
    (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (hv1 : 1 ≤ v1) (hv2 : 1 ≤ v2)
    (hwv1 : 3 ≤ w1 + v1) (hwv2 : 3 ≤ w2 + v2)
    (hb1p : ∀ x ∈ b1, 1 ≤ x) (hb2p : ∀ x ∈ b2, 1 ≤ x)
    (hc1p : ∀ y ∈ c1, 1 ≤ y) (hc2p : ∀ y ∈ c2, 1 ≤ y)
    (hb1s : w1 + b1.sum = d1) (hc1s : v1 + c1.sum = d1)
    (hb2s : w2 + b2.sum = d - d1) (hc2s : v2 + c2.sum = d - d1)
    (hww : w1 + w2 = w) (hvv : v1 + v2 = v)
    (hcard1 : b1.card + c1.card = f1 - 3)
    (hcard2 : b2.card + c2.card = f2 - 1)
    (h1_2 : 1 ∈ b2 ∨ 1 ∈ c2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = w ::ₘ (b1 + b2) ∧
      fullCycleType z = v ::ₘ (c1 + c2) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hcr := gc_glue_leaf_side2 (d := d) (d₁ := d1) (p := f1) (q := f2) (h := 1)
    (w := w) (v := v) (b₁ := b1) (b₂ := b2) (c₁ := c1) (c₂ := c2)
    (w₁ := w1) (w₂ := w2) (v₁ := v1) (v₂ := v2)
    le_rfl (by omega) hf2 hd1_lo (by omega) (by omega)
    hw1 hw2 hv1 hv2 hwv1 hwv2 hb1p hb2p hc1p hc2p
    hb1s hc1s hb2s hc2s hww hvv
    (by simp only [Multiset.card_cons]; omega)
    (by omega) h1_2
  rcases hasR2Cross_to_realizable hcr with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, hfy, hfz, hxyz, htr⟩
  rw [hfx, show d - f1 - f2 = s by omega]

private lemma sh_glue_float {d d1 f1 f2 s w v w1 w2 v1 v2 : ℕ}
    {b1 b2 c1 c2 : Multiset ℕ}
    (hf1 : 3 ≤ f1) (hf2 : 3 ≤ f2) (hf12s : f1 + f2 + s = d)
    (hd1_lo : f1 ≤ d1) (hd1_hi : d1 ≤ f1 + s)
    (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (hv1 : 1 ≤ v1) (hv2 : 1 ≤ v2)
    (hwv1 : 3 ≤ w1 + v1) (hwv2 : 3 ≤ w2 + v2)
    (hb1p : ∀ x ∈ b1, 1 ≤ x) (hb2p : ∀ x ∈ b2, 1 ≤ x)
    (hc1p : ∀ y ∈ c1, 1 ≤ y) (hc2p : ∀ y ∈ c2, 1 ≤ y)
    (hb1s : w1 + b1.sum = d1) (hc1s : v1 + c1.sum = d1)
    (hb2s : w2 + b2.sum = d - d1) (hc2s : v2 + c2.sum = d - d1)
    (hww : w1 + w2 = w) (hvv : v1 + v2 = v)
    (hcard1 : b1.card + c1.card = f1 - 3)
    (hcard2 : b2.card + c2.card = f2 - 1)
    (hside2 : (1 ∈ b2 ∨ 1 ∈ c2) ∨ (w2 + 1 = v2 ∨ v2 + 1 = w2)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = w ::ₘ (b1 + b2) ∧
      fullCycleType z = v ::ₘ (c1 + c2) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases h1 : 1 ∈ b2 ∨ 1 ∈ c2
  · exact sh_glue_leaf2 hf1 hf2 hf12s hd1_lo hd1_hi hw1 hw2 hv1 hv2 hwv1 hwv2
      hb1p hb2p hc1p hc2p hb1s hc1s hb2s hc2s hww hvv hcard1 hcard2 h1
  · have hdiff_wv : w2 + 1 = v2 ∨ v2 + 1 = w2 := by
      rcases hside2 with h | h
      · exact False.elim (h1 h)
      · exact h
    have hb2_ge2 : ∀ x ∈ b2, 2 ≤ x := fun x hx => by
      have hp := hb2p x hx
      have hne : x ≠ 1 := fun h => h1 (Or.inl (h ▸ hx))
      omega
    have hc2_ge2 : ∀ y ∈ c2, 2 ≤ y := fun y hy => by
      have hp := hc2p y hy
      have hne : y ≠ 1 := fun h => h1 (Or.inr (h ▸ hy))
      omega
    have hT1 : HasR1Edge d1 f1 (w1 ::ₘ b1) (v1 ::ₘ c1) w1 v1 :=
      hasR1Edge_universal (h := 1) le_rfl (by omega) hd1_lo hw1 hv1 hwv1 hb1p hc1p hb1s hc1s
        (by simp only [Multiset.card_cons]; omega)
    have hT2 : HasR1Edge (d - d1) f2 (w2 ::ₘ b2) (v2 ::ₘ c2) w2 v2 := by
      have h := h2_hasR1Edge_h0_of_diff_one hw2 hv2 hb2_ge2 hc2_ge2 hb2s hc2s (by omega)
      exact hasR1Edge_cast rfl (by omega) h
    rcases glue_2edge_r1 hT1 hT2 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    exact h2_real_cast (by omega)
      (by rw [hfx]; congr 2; rw [show (d1 - f1) + (d - d1 - f2) = s by omega])
      (by rw [hfy, hww]) (by rw [hfz, hvv]) ⟨x, y, z, rfl, rfl, rfl, hxyz, htr⟩

/-- Concrete d = 13 map k3_d13_33331_33331: a = [6, 6, 1], b = [3, 3, 3, 3, 1], c = [3, 3, 3, 3, 1]. -/
private def k3_d13_33331_33331X : Perm (Fin 13) := formPermProd [[0, 8, 3, 4, 9, 12], [1, 11, 5, 10, 7, 6]]

private def k3_d13_33331_33331Y : Perm (Fin 13) := formPermProd [[0, 1, 2], [3, 4, 5], [6, 7, 8], [9, 10, 11]]

private def k3_d13_33331_33331Z : Perm (Fin 13) := formPermProd [[0, 12, 11], [1, 8, 2], [3, 7, 9], [4, 5, 10]]

private def k3_d13_33331_33331X_fn : Fin 13 → Fin 13
  | 0 => 8 | 8 => 3 | 3 => 4 | 4 => 9 | 9 => 12 | 12 => 0
  | 1 => 11 | 11 => 5 | 5 => 10 | 10 => 7 | 7 => 6 | 6 => 1
  | 2 => 2

private def k3_d13_33331_33331Y_fn : Fin 13 → Fin 13
  | 0 => 1 | 1 => 2 | 2 => 0
  | 3 => 4 | 4 => 5 | 5 => 3
  | 6 => 7 | 7 => 8 | 8 => 6
  | 9 => 10 | 10 => 11 | 11 => 9
  | 12 => 12

private def k3_d13_33331_33331Z_fn : Fin 13 → Fin 13
  | 0 => 12 | 12 => 11 | 11 => 0
  | 1 => 8 | 8 => 2 | 2 => 1
  | 3 => 7 | 7 => 9 | 9 => 3
  | 4 => 5 | 5 => 10 | 10 => 4
  | 6 => 6

private def k3_d13_33331_33331Path : Fin 13 → List Bool
  | 0 => []
  | 1 => [false]
  | 2 => [false, false]
  | 3 => [true, false, true, true]
  | 4 => [true, false, false, true, true]
  | 5 => [false, true, false, false, true, true]
  | 6 => [false, true, false]
  | 7 => [false, false, true, false]
  | 8 => [true, false]
  | 9 => [false, true, true]
  | 10 => [false, false, true, true]
  | 11 => [true, true]
  | 12 => [true]

private lemma k3_d13_33331_33331 :
    ∃ x y z : Perm (Fin 13),
      fullCycleType x = 6 ::ₘ 6 ::ₘ {1} ∧
      fullCycleType y = 1 ::ₘ Multiset.replicate 4 3 ∧
      fullCycleType z = 1 ::ₘ Multiset.replicate 4 3 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hfx : ∀ v : Fin 13, k3_d13_33331_33331X v = k3_d13_33331_33331X_fn v := fun v => by fin_cases v <;> decide
  have hfy : ∀ v : Fin 13, k3_d13_33331_33331Y v = k3_d13_33331_33331Y_fn v := fun v => by fin_cases v <;> decide
  have hfz : ∀ v : Fin 13, k3_d13_33331_33331Z v = k3_d13_33331_33331Z_fn v := fun v => by fin_cases v <;> decide
  have ⟨hxyz, htr⟩ := mkBaseTrans (by omega : 0 < 13) k3_d13_33331_33331X k3_d13_33331_33331Y k3_d13_33331_33331Z k3_d13_33331_33331Y_fn k3_d13_33331_33331Z_fn k3_d13_33331_33331X_fn k3_d13_33331_33331Path
    hfy hfz hfx (by decide) (by decide)
  have hk3_d13_33331_33331X : fullCycleType k3_d13_33331_33331X = 6 ::ₘ 6 ::ₘ {1} :=
    fullCycleType_of_formPermProd k3_d13_33331_33331X [[0, 8, 3, 4, 9, 12], [1, 11, 5, 10, 7, 6]] rfl
      (by decide) (by decide) (by decide)
  have hk3_d13_33331_33331Y : fullCycleType k3_d13_33331_33331Y = 1 ::ₘ Multiset.replicate 4 3 := by
    have h := fullCycleType_of_formPermProd k3_d13_33331_33331Y [[0, 1, 2], [3, 4, 5], [6, 7, 8], [9, 10, 11]] rfl
      (by decide) (by decide) (by decide)
    rw [h]
    change 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ {1} = _
    simp only [Multiset.replicate_succ, Multiset.replicate_zero, ← Multiset.singleton_add]
    abel
  have hk3_d13_33331_33331Z : fullCycleType k3_d13_33331_33331Z = 1 ::ₘ Multiset.replicate 4 3 := by
    have h := fullCycleType_of_formPermProd k3_d13_33331_33331Z [[0, 12, 11], [1, 8, 2], [3, 7, 9], [4, 5, 10]] rfl
      (by decide) (by decide) (by decide)
    rw [h]
    change 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ {1} = _
    simp only [Multiset.replicate_succ, Multiset.replicate_zero, ← Multiset.singleton_add]
    abel
  exact ⟨k3_d13_33331_33331X, k3_d13_33331_33331Y, k3_d13_33331_33331Z, hk3_d13_33331_33331X, hk3_d13_33331_33331Y, hk3_d13_33331_33331Z, hxyz, htr⟩

private lemma s12_star_fin2 : HasR1Edge 2 2 ({2} : Multiset ℕ) (1 ::ₘ {1}) 2 1 := by
  let s : Perm (Fin 2) := swap 0 1
  refine ⟨s, s, 1, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> decide
  · rw [transitive_iff_xy (by ext i; fin_cases i <;> decide : s * s * 1 = 1)]
    intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨1, Subgroup.one_mem _, rfl⟩
    · exact ⟨s, Subgroup.subset_closure (by simp), by decide⟩
    · exact ⟨s, Subgroup.subset_closure (by simp), by decide⟩
    · exact ⟨1, Subgroup.one_mem _, rfl⟩
  · have h := fullCycleType_of_formPermProd s [[0, 1]] (by ext i; fin_cases i <;> decide)
      (by decide) (by decide) (by decide)
    rw [h]; simp
  · have h := fullCycleType_of_formPermProd s [[0, 1]] (by ext i; fin_cases i <;> decide)
      (by decide) (by decide) (by decide)
    rw [h]; simp
  · have h := fullCycleType_of_formPermProd (1 : Perm (Fin 2)) [] rfl (by decide) (by decide) (by decide)
    rw [h]; simp [Multiset.replicate_succ, Multiset.replicate_zero]
  · have h := fullCycleType_of_formPermProd s [[0, 1]] (by ext i; fin_cases i <;> decide)
      (by decide) (by decide) (by decide)
    have h1 : fullCycleType s = {2} := by rw [h]; simp
    exact oL_eq_of_fullCycleType_singleton h1 0
  · exact (oL_eq_one_iff (1 : Perm (Fin 2)) 0).mpr rfl

/-- `K2`: `q = 3`, `b = {3^k, 1^m}` (`k ≥ 2, m ≥ 1`), and not `K1`. -/
private lemma s12_k2 {d p s k m : ℕ} {a b c : Multiset ℕ}
    (hd9 : 9 ≤ d) (hp3 : 3 ≤ p) (hs1 : 1 ≤ s) (hp3s : p + 3 + s = d)
    (ha_eq : a = p ::ₘ 3 ::ₘ Multiset.replicate s 1)
    (hk2 : 2 ≤ k) (hm1 : 1 ≤ m) (hbsum : 3 * k + m = d)
    (hb_eq : b = Multiset.replicate k 3 + Multiset.replicate m 1)
    (hc : Branch d c) (hc3 : 3 ≤ c.card) (hr3c : 1 ≤ (c.filter (3 ≤ ·)).card)
    (hbc_card : b.card + c.card = p + 1)
    (hnot_k1 : ¬ ((∀ y ∈ c, y ≤ 3) ∧ c.count 3 = 1)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases sh_decomp_max hc hc3 hr3c with ⟨Lc, v, _, hv3, hc_eq, hLc_pos, hLc_le, _⟩
  have hb_card : b.card = k + m := by rw [hb_eq]; simp
  have hc_card : c.card = Lc.length + 1 := by rw [hc_eq]; simp
  have hc_sum : v + Lc.sum = d := by
    have := congrArg Multiset.sum hc_eq
    simp only [hc.2.1, Multiset.sum_cons, Multiset.sum_coe] at this; omega
  have hb_1 : b = 3 ::ₘ 1 ::ₘ (Multiset.replicate (k - 1) 3 + Multiset.replicate (m - 1) 1) := by
    conv_lhs =>
      rw [hb_eq, show k = (k - 1) + 1 by omega, show m = (m - 1) + 1 by omega,
        Multiset.replicate_succ, Multiset.replicate_succ]
    simp only [← Multiset.singleton_add]; ac_rfl
  by_cases h1c_v4 : 1 ∈ c ∧ 4 ≤ v
  · -- Subcase 1: `1 ∈ c ∧ 4 ≤ v` -> `T2 = ({2, 1}, {2, 1})`, `d2 = 3`, `d1 = p + s`.
    have h1Lc : 1 ∈ (Lc : Multiset ℕ) := by
      rw [hc_eq] at h1c_v4
      rcases Multiset.mem_cons.mp h1c_v4.1 with h | h
      · omega
      · exact h
    set c_rem := (Lc : Multiset ℕ).erase 1
    have hc_1 : c = v ::ₘ 1 ::ₘ c_rem := by
      rw [hc_eq, (Multiset.cons_erase h1Lc).symm]
    have hcrem_p : ∀ y ∈ c_rem, 1 ≤ y := fun y hy =>
      hLc_pos y (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase hy))
    have hcrem_c : c_rem.card + 2 = c.card := by
      have := congrArg Multiset.card hc_1; simp at this; omega
    have hcrem_s : c_rem.sum + v + 1 = d := by
      have := congrArg Multiset.sum hc_1; simp [hc.2.1] at this; omega
    set b_rem := Multiset.replicate (k - 1) 3 + Multiset.replicate (m - 1) 1
    have hbrem_p : ∀ x ∈ b_rem, 1 ≤ x := fun x hx => by
      rcases Multiset.mem_add.mp hx with h | h
      · rw [(Multiset.mem_replicate.mp h).2]; omega
      · rw [(Multiset.mem_replicate.mp h).2]
    have hbrem_c : b_rem.card + 2 = b.card := by simp [b_rem, hb_card]; omega
    have hbrem_s : b_rem.sum + 4 = d := by
      simp [b_rem, Multiset.sum_replicate, smul_eq_mul]; omega
    have hres := sh_glue_leaf2 (d := d) (d1 := d - 3) (f1 := p) (f2 := 3) (s := s)
      (w := 3) (v := v) (w1 := 1) (w2 := 2) (v1 := v - 2) (v2 := 2)
      (b1 := b_rem) (b2 := {1}) (c1 := c_rem) (c2 := {1})
      (by omega) le_rfl hp3s (by omega) (by omega)
      le_rfl (by omega) (by omega) (by omega) (by omega) (by omega)
      hbrem_p (fun x hx => by simp at hx; omega) hcrem_p (fun y hy => by simp at hy; omega)
      (by omega) (by omega) (by simp; omega) (by simp; omega)
      (by omega) (by omega) (by omega) (by simp) (Or.inl (Multiset.mem_singleton_self 1))
    exact h2_real_cast rfl ha_eq.symm
      (by rw [hb_1]; simp only [← Multiset.singleton_add]; ac_rfl)
      (by rw [hc_1]; simp only [← Multiset.singleton_add]; ac_rfl) hres
  · by_cases h2c : 2 ∈ c
    · -- Subcase 2: `2 ∈ c` -> `m4_q3_realizable` (swapping `b ↔ c`).
      have h2Lc : 2 ∈ (Lc : Multiset ℕ) := by
        rw [hc_eq] at h2c
        rcases Multiset.mem_cons.mp h2c with h | h
        · omega
        · exact h
      set c' := (Lc : Multiset ℕ).erase 2
      have hc_2 : c = v ::ₘ 2 ::ₘ c' := by rw [hc_eq, (Multiset.cons_erase h2Lc).symm]
      set b' := Multiset.replicate (k - 2) 3 + Multiset.replicate m 1
      have hb_33 : b = 3 ::ₘ 3 ::ₘ b' := by
        conv_lhs => rw [hb_eq, show k = (k - 2) + 2 by omega, Multiset.replicate_succ, Multiset.replicate_succ]
        simp only [b', ← Multiset.singleton_add]; ac_rfl
      have hcp : ∀ y ∈ c', 1 ≤ y := fun y hy =>
        hLc_pos y (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase hy))
      have hbp : ∀ x ∈ b', 1 ≤ x := fun x hx => by
        rcases Multiset.mem_add.mp hx with h | h
        · rw [(Multiset.mem_replicate.mp h).2]; omega
        · rw [(Multiset.mem_replicate.mp h).2]
      have hcs : v + 2 + c'.sum = d := by
        have := congrArg Multiset.sum hc_2; simp [hc.2.1] at this; omega
      have hbs : 3 + 3 + b'.sum = d := by
        simp only [b', Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]; omega
      have hm4 := m4_q3_realizable (d := d) (h := 1) (p := p) (w := v) (v := 3) (b' := c') (c' := b')
        le_rfl (by omega) (by omega) hv3 (by omega) (by omega) hcp hbp hcs hbs
        (by rw [← hc_2, ← hb_33]; omega)
      exact h2_swap_bc (h2_real_cast rfl
        (by rw [ha_eq, show d - p - 3 = s by omega]) hc_2.symm hb_33.symm hm4)
    · by_cases h3Lc : 3 ∈ (Lc : Multiset ℕ)
      · -- Subcase 3: `3 ∈ Lc` -> `r2_lift_opWB` with `s12_star_fin2` (`d2 = 2, q0 = 2`).
        set c1' := (Lc : Multiset ℕ).erase 3
        have hc_3 : c = v ::ₘ 3 ::ₘ c1' := by rw [hc_eq, (Multiset.cons_erase h3Lc).symm]
        set b1' := Multiset.replicate (k - 2) 3 + Multiset.replicate m 1
        have hb_33 : b = 3 ::ₘ 3 ::ₘ b1' := by
          conv_lhs => rw [hb_eq, show k = (k - 2) + 2 by omega, Multiset.replicate_succ, Multiset.replicate_succ]
          simp only [b1', ← Multiset.singleton_add]; ac_rfl
        have hb1'_p : ∀ x ∈ (1 ::ₘ b1'), 0 < x := fun x hx => by
          rcases Multiset.mem_cons.mp hx with rfl | hx'
          · omega
          · rcases Multiset.mem_add.mp hx' with h | h
            · rw [(Multiset.mem_replicate.mp h).2]; omega
            · rw [(Multiset.mem_replicate.mp h).2]; omega
        have hc1'_p : ∀ y ∈ c1', 0 < y := fun y hy =>
          hLc_pos y (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase hy))
        have hb1'_c : b1'.card + 2 = b.card := by simp [b1', hb_card]; omega
        have hc1'_c : c1'.card + 2 = c.card := by
          have := congrArg Multiset.card hc_3; simp at this; omega
        have hb1'_s : 1 + (1 ::ₘ b1').sum = d - 4 := by
          have := congrArg Multiset.sum hb_33
          rw [hb_eq] at this
          simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one, Multiset.sum_cons] at this ⊢
          omega
        have hc1'_s : (v - 1) + c1'.sum = d - 4 := by
          have := congrArg Multiset.sum hc_3; simp [hc.2.1] at this; omega
        have hT1_card : (1 ::ₘ b1').card + c1'.card + 1 = p - 1 := by simp; omega
        have hp4 : 4 ≤ p := by omega
        have hT1 : HasR1Edge (d - 4) (p - 1) (1 ::ₘ 1 ::ₘ b1') ((v - 1) ::ₘ c1') 1 (v - 1) := by
          have h := h2_hasR1Edge_h0_of_one (d := d - 4) (w := 1) (v := v - 1)
            (br := 1 ::ₘ b1') (cr := c1') (by omega) le_rfl (by omega) (by omega)
            hb1'_p hc1'_p hb1'_s hc1'_s (by omega) (Or.inl (Multiset.mem_cons_self 1 b1'))
          exact hasR1Edge_cast rfl hT1_card h
        have hT2 : HasR1Edge 2 2 (2 ::ₘ 0) (1 ::ₘ 1 ::ₘ 0) 2 1 := s12_star_fin2
        rcases r2_lift_opWB (by omega) (by omega) (by omega) le_rfl hT1 hT2 with
          ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
        exact h2_real_cast (by omega)
          (by rw [hfx, ha_eq, show p - 1 + 1 = p by omega, show (d - 4 - (p - 1)) + (2 - 2) = s by omega])
          (by rw [hfy, hb_33]; simp)
          (by rw [hfz, hc_3, show v - 1 + 1 = v by omega]; simp)
          ⟨x, y, z, rfl, rfl, rfl, hxyz, htr⟩
      · -- Subcase 4: `1 ∉ c, 2 ∉ c, 3 ∉ Lc` (or `v = 3`, ruled out by `hnot_k1`).
        have hv4 : 4 ≤ v := by
          by_contra hv_lt
          have hv_eq : v = 3 := by omega
          apply hnot_k1
          refine ⟨fun y hy => by
            rw [hc_eq] at hy
            rcases Multiset.mem_cons.mp hy with rfl | hyL
            · omega
            · have := hLc_le y (Multiset.mem_coe.mp hyL); omega, ?_⟩
          rw [hc_eq, hv_eq, Multiset.count_cons_self]
          have h0 : (Lc : Multiset ℕ).count 3 = 0 := Multiset.count_eq_zero.mpr h3Lc
          omega
        have h1nc : 1 ∉ c := fun h => h1c_v4 ⟨h, hv4⟩
        have hall4 : ∀ y ∈ c, 4 ≤ y := fun y hy => by
          have hp := hc.1 y hy
          have hne1 : y ≠ 1 := fun h => h1nc (h ▸ hy)
          have hne2 : y ≠ 2 := fun h => h2c (h ▸ hy)
          have hne3 : y ≠ 3 := fun h => by
            rw [hc_eq] at hy
            rcases Multiset.mem_cons.mp hy with rfl | hyL
            · omega
            · exact h3Lc (h ▸ hyL)
          omega
        have hv5 : 5 ≤ v := by
          by_contra hv_lt
          have hv_eq : v = 4 := by omega
          have hall_eq4 : ∀ y ∈ c, y = 4 := fun y hy => by
            have h4 := hall4 y hy
            rw [hc_eq] at hy
            rcases Multiset.mem_cons.mp hy with rfl | hyL
            · omega
            · have := hLc_le y (Multiset.mem_coe.mp hyL); omega
          have hdvd : 4 ∣ c.gcd := Multiset.dvd_gcd.mpr (fun y hy => by rw [hall_eq4 y hy])
          rw [hc.2.2.2] at hdvd
          have := Nat.le_of_dvd (by omega) hdvd; omega
        have h4c_le : 4 * c.card ≤ d := by
          have := h2_ms_ge_sum hall4; rw [hc.2.1] at this; exact this
        by_cases hm2 : 2 ≤ m
        · -- `m ≥ 2`: `T2 = ({1, 1, 1}, {3})`, `d2 = 3`, `d1 = d - 3 = p + s`.
          set b_rem := Multiset.replicate (k - 1) 3 + Multiset.replicate (m - 2) 1
          have hb_11 : b = 3 ::ₘ (b_rem + {1, 1}) := by
            rw [hb_eq, show k = (k - 1) + 1 by omega, show m = (m - 2) + 2 by omega,
              Multiset.replicate_succ, Multiset.replicate_succ, Multiset.replicate_succ]
            simp only [b_rem, Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
          have hbrem_p : ∀ x ∈ b_rem, 1 ≤ x := fun x hx => by
            rcases Multiset.mem_add.mp hx with h | h
            · rw [(Multiset.mem_replicate.mp h).2]; omega
            · rw [(Multiset.mem_replicate.mp h).2]
          have hbrem_c : b_rem.card + 3 = b.card := by simp [b_rem, hb_card]; omega
          have hbrem_s : b_rem.sum + 5 = d := by
            simp [b_rem, Multiset.sum_replicate, smul_eq_mul]; omega
          have hres := sh_glue_leaf2 (d := d) (d1 := d - 3) (f1 := p) (f2 := 3) (s := s)
            (w := 3) (v := v) (w1 := 2) (w2 := 1) (v1 := v - 3) (v2 := 3)
            (b1 := b_rem) (b2 := {1, 1}) (c1 := (Lc : Multiset ℕ)) (c2 := 0)
            (by omega) le_rfl hp3s (by omega) (by omega)
            (by omega) le_rfl (by omega) (by omega) (by omega) (by omega)
            hbrem_p (fun x hx => by simp at hx; omega)
            (fun y hy => hLc_pos y (Multiset.mem_coe.mp hy)) (fun _ hy => by simp at hy)
            (by omega) (by simp; omega) (by simp; omega) (by simp; omega)
            (by omega) (by omega) (by simp; omega) (by simp)
            (Or.inl (by simp))
          exact h2_real_cast rfl ha_eq.symm hb_11.symm
            (by rw [hc_eq]; simp) hres
        · -- `m = 1`: `d = 3*k + 1 ≥ 4*c.card ≥ 12`, forcing `k ≥ 4` and `s ≥ 2`.
          have hm_eq : m = 1 := by omega
          have hk4 : 4 ≤ k := by omega
          have hs2 : 2 ≤ s := by omega
          by_cases hv5_eq : v = 5
          · -- `v = 5`: `4 ∈ Lc` (else all `c = 5`, contradicting `gcd = 1`).
            have h4Lc : 4 ∈ (Lc : Multiset ℕ) := by
              by_contra h4
              have hall5 : ∀ y ∈ c, y = 5 := fun y hy => by
                have hge4 := hall4 y hy
                rw [hc_eq] at hy
                rcases Multiset.mem_cons.mp hy with rfl | hyL
                · exact hv5_eq
                · have hle := hLc_le y (Multiset.mem_coe.mp hyL)
                  have hne4 : y ≠ 4 := fun h => h4 (h ▸ hyL)
                  omega
              have hdvd : 5 ∣ c.gcd := Multiset.dvd_gcd.mpr (fun y hy => by rw [hall5 y hy])
              rw [hc.2.2.2] at hdvd
              have := Nat.le_of_dvd (by omega) hdvd; omega
            set c1 := (Lc : Multiset ℕ).erase 4
            have hc_4 : c = 5 ::ₘ (c1 + {4}) := by
              rw [hc_eq, hv5_eq, (Multiset.cons_erase h4Lc).symm]
              simp only [← Multiset.singleton_add]; ac_rfl
            set b1 := Multiset.replicate (k - 2) 3 + Multiset.replicate 1 1
            have hb_3 : b = 3 ::ₘ (b1 + {3}) := by
              rw [hb_eq, hm_eq, show k = (k - 2) + 2 by omega,
                Multiset.replicate_succ, Multiset.replicate_succ]
              simp only [b1, ← Multiset.singleton_add]; ac_rfl
            have hb1_p : ∀ x ∈ b1, 1 ≤ x := fun x hx => by
              rcases Multiset.mem_add.mp hx with h | h
              · rw [(Multiset.mem_replicate.mp h).2]; omega
              · rw [(Multiset.mem_replicate.mp h).2]
            have hc1_p : ∀ y ∈ c1, 1 ≤ y := fun y hy =>
              hLc_pos y (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase hy))
            have hb1_c : b1.card + 2 = b.card := by simp [b1, hb_card, hm_eq]; omega
            have hc1_c : c1.card + 2 = c.card := by
              have := congrArg Multiset.card hc_4; simp at this; omega
            have hb1_s : 1 + b1.sum = d - 5 := by
              simp [b1, Multiset.sum_replicate, smul_eq_mul]; omega
            have hc1_s : 4 + c1.sum = d - 5 := by
              have := congrArg Multiset.sum hc_4; simp [hc.2.1] at this; omega
            have hT1 : HasR1Edge (d - 5) p (1 ::ₘ b1) (4 ::ₘ c1) 1 4 :=
              hasR1Edge_universal (h := 1) le_rfl (by omega) (by omega) le_rfl (by omega)
                (by omega) hb1_p hc1_p hb1_s hc1_s (by simp; omega)
            have hT2 : HasR1Edge 5 3 (2 ::ₘ {3}) (1 ::ₘ {4}) 2 1 :=
              hasR1Edge_cast rfl (by simp)
                (h2_hasR1Edge_h0_of_diff_one (d2 := 5) (w2 := 2) (v2 := 1)
                  (b2 := {3}) (c2 := {4}) (by omega) le_rfl
                  (fun x hx => by simp at hx; omega) (fun y hy => by simp at hy; omega)
                  (by simp) (by simp) (Or.inl (by simp)))
            rcases glue_2edge_r1 hT1 hT2 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
            exact h2_real_cast (by omega)
              (by rw [hfx, ha_eq, show (d - 5 - p) + (5 - 3) = s by omega])
              (by rw [hfy, hb_3]) (by rw [hfz, hc_4])
              ⟨x, y, z, rfl, rfl, rfl, hxyz, htr⟩
          · -- `6 ≤ v, m = 1`: `T2 = ({1, 1, 3}, {5})`, `d2 = 5`, `d1 = d - 5 = p + s - 2 ≥ p`.
            have hv6 : 6 ≤ v := by omega
            set b1 := Multiset.replicate (k - 2) 3
            have hb_13 : b = 3 ::ₘ (b1 + {1, 3}) := by
              rw [hb_eq, hm_eq, show k = (k - 2) + 2 by omega,
                Multiset.replicate_succ, Multiset.replicate_succ, Multiset.replicate_one]
              simp only [b1, Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
            have hb1_p : ∀ x ∈ b1, 1 ≤ x := fun x hx => by
              rw [(Multiset.mem_replicate.mp hx).2]; omega
            have hb1_c : b1.card + 3 = b.card := by simp [b1, hb_card, hm_eq]; omega
            have hb1_s : 2 + b1.sum = d - 5 := by
              simp [b1, Multiset.sum_replicate, smul_eq_mul]; omega
            have hres := sh_glue_leaf2 (d := d) (d1 := d - 5) (f1 := p) (f2 := 3) (s := s)
              (w := 3) (v := v) (w1 := 2) (w2 := 1) (v1 := v - 5) (v2 := 5)
              (b1 := b1) (b2 := {1, 3}) (c1 := (Lc : Multiset ℕ)) (c2 := 0)
              (by omega) le_rfl hp3s (by omega) (by omega)
              (by omega) le_rfl (by omega) (by omega) (by omega) (by omega)
              hb1_p (fun x hx => by simp at hx; rcases hx with rfl | rfl <;> omega)
              (fun y hy => hLc_pos y (Multiset.mem_coe.mp hy)) (fun _ hy => by simp at hy)
              hb1_s (by simp; omega) (by simp; omega) (by simp; omega)
              (by omega) (by omega) (by simp; omega) (by simp)
              (Or.inl (by simp))
            exact h2_real_cast rfl ha_eq.symm hb_13.symm
              (by rw [hc_eq]; simp) hres

-- =========================================================================

-- Section 2: One-Sided Spread-1 (`1 ∈ b, 1 ∉ c`, `b.erase 1 ⊆ {w, w-1}`, `c ⊆ {v, v-1}`)
-- =========================================================================

private lemma s12_spread1_33_hlo {d p q s : ℕ} {Lb Lc : List ℕ}
    (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d) (hp7 : 7 ≤ p)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLc_pos : ∀ y ∈ Lc, 1 ≤ y)
    (hLb_c1 : Lb.count 1 = 1) (hLc_c1 : Lc.count 1 = 0)
    (hLb_len2 : 2 ≤ Lb.length) (hLc_len2 : 2 ≤ Lc.length)
    (hlen : Lb.length + Lc.length + 4 = p + q)
    (hLb_sum : Lb.sum + 3 = d) (hLc_sum : Lc.sum + 3 = d)
    (hLc_sum_ub : Lc.sum + 1 ≤ 3 * Lc.length)
    (hLb0 : Lb[0]'(by omega) = 1)
    (hLb_ge2_tail : ∀ k, k < Lb.length → 2 * k ≤ maxSum Lb k)
    (hLc_max_ge : ∀ k, 1 ≤ k → k ≤ Lc.length → 2 * k + 1 ≤ maxSum Lc k) :
    gcMinK Lb 3 p + gcMinK Lc 3 p ≤ p - 3 := by
  set kb := gcMinK Lb 3 p
  set kc := gcMinK Lc 3 p
  have hb_sp := gcMinK_spec (L := Lb) (w := 3) (t := p) (by omega)
  have hc_sp := gcMinK_spec (L := Lc) (w := 3) (t := p) (by omega)
  have hLb_sum_le2 : ∀ k, 1 ≤ k → k < Lb.length → maxSum Lb k = 2 * k → Lb.sum + 1 ≤ 2 * Lb.length :=
    fun k hk1 hkl heq => by
      rcases stt_maxSum_trichotomy hsb hLb_pos (by omega : k ≤ Lb.length) with h1 | ⟨_, _, h2⟩ | h3
      · omega
      · have := stt_list_sum_le2_count1 hLb_pos (h2 hk1 heq); omega
      · omega
  by_contra hgt; push Not at hgt
  by_cases hkb0 : kb = 0
  · have hlt := hc_sp.2.2 (kc - 1) (by omega)
    have hm := hLc_max_ge (kc - 1) (by omega) (by omega)
    omega
  · by_cases hkc0 : kc = 0
    · have hlt := hb_sp.2.2 (kb - 1) (by omega)
      by_cases hfull : kb = Lb.length
      · have hms : maxSum Lb (Lb.length - 1) = Lb.sum - 1 := by
          have hcomp := minSum_add_maxSum_compl Lb (k := 1) (by omega)
          have hm1 : minSum Lb 1 = 1 := by
            unfold minSum; rw [List.take_one, List.head?_eq_getElem?]
            simp [show 0 < Lb.length by omega, hLb0]
          rw [hm1] at hcomp; omega
        rw [hfull, hms] at hlt; omega
      · have hm := hLb_ge2_tail (kb - 1) (by omega); omega
    · by_cases hfull : kb = Lb.length
      · have hlt := hb_sp.2.2 (kb - 1) (by omega)
        have hms : maxSum Lb (Lb.length - 1) = Lb.sum - 1 := by
          have hcomp := minSum_add_maxSum_compl Lb (k := 1) (by omega)
          have hm1 : minSum Lb 1 = 1 := by
            unfold minSum; rw [List.take_one, List.head?_eq_getElem?]
            simp [show 0 < Lb.length by omega, hLb0]
          rw [hm1] at hcomp; omega
        rw [hfull, hms] at hlt; omega
      · have hltb := hb_sp.2.2 (kb - 1) (by omega)
        have hmb := hLb_ge2_tail (kb - 1) (by omega)
        by_cases hkc1 : kc = 1
        · omega
        · have hltc := hc_sp.2.2 (kc - 1) (by omega)
          have hmc := hLc_max_ge (kc - 1) (by omega) (by omega)
          rcases stt_maxSum_trichotomy hsb hLb_pos (by omega : kb - 1 ≤ Lb.length) with hb1 | ⟨_, hb2, _⟩ | hb3
          · rcases stt_maxSum_trichotomy hsc hLc_pos (by omega : kc - 1 ≤ Lc.length) with hc1 | ⟨_, hc2, _⟩ | hc3
            · omega
            · omega
            · have hp_cases : p = 7 ∨ p = 8 ∨ p = 9 := by omega
              rcases hp_cases with rfl | rfl | rfl
              · have hkb3 : kb = 3 := by omega
                have hms2 : maxSum Lb 2 = 4 := by
                  have h2 := hLb_ge2_tail 2 (by omega)
                  rw [hkb3] at hltb; norm_num at hltb; omega
                have := hLb_sum_le2 2 (by omega) (by omega) hms2; omega
              · omega
              · have hkb4 : kb = 4 := by omega
                have hms3 : maxSum Lb 3 = 6 := by
                  have h3 := hLb_ge2_tail 3 (by omega)
                  rw [hkb4] at hltb; norm_num at hltb; omega
                have := hLb_sum_le2 3 (by omega) (by omega) hms3; omega
          · rcases stt_maxSum_trichotomy hsc hLc_pos (by omega : kc - 1 ≤ Lc.length) with hc1 | ⟨_, hc2, _⟩ | hc3
            · omega
            · omega
            · have hp_cases : p = 7 ∨ p = 8 ∨ p = 9 := by omega
              rcases hp_cases with rfl | rfl | rfl
              · have hkb3 : kb = 3 := by omega
                have hms2 : maxSum Lb 2 = 4 := by
                  have h2 := hLb_ge2_tail 2 (by omega)
                  rw [hkb3] at hltb; norm_num at hltb; omega
                have := hLb_sum_le2 2 (by omega) (by omega) hms2; omega
              · omega
              · have hkb4 : kb = 4 := by omega
                have hms3 : maxSum Lb 3 = 6 := by
                  have h3 := hLb_ge2_tail 3 (by omega)
                  rw [hkb4] at hltb; norm_num at hltb; omega
                have := hLb_sum_le2 3 (by omega) (by omega) hms3; omega
          · omega

private lemma s12_spread1_33_hleft {d p q s : ℕ} {Lb Lc : List ℕ}
    (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d) (hp7 : 7 ≤ p)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLc_pos : ∀ y ∈ Lc, 1 ≤ y)
    (hLb_c1 : Lb.count 1 = 1) (hLc_c1 : Lc.count 1 = 0)
    (hlen : Lb.length + Lc.length + 4 = p + q)
    (hLb_sum : Lb.sum + 3 = d) (hLc_sum : Lc.sum + 3 = d)
    (hLc_sum_ub : Lc.sum + 1 ≤ 3 * Lc.length)
    (hLb_ge2_tail : ∀ k, k < Lb.length → 2 * k ≤ maxSum Lb k)
    (hLc_max_ge : ∀ k, 1 ≤ k → k ≤ Lc.length → 2 * k + 1 ≤ maxSum Lc k)
    (heq : gcMinK Lb 3 p + gcMinK Lc 3 p = p - 3) :
    p < maxSum Lb (gcMinK Lb 3 p) + 2 ∨
    p < maxSum Lc (gcMinK Lc 3 p) + 2 ∨
    gcMinK Lb 3 (p + 1) + gcMinK Lc 3 (p + 1) ≤ p - 3 := by
  have hb_sp := gcMinK_spec (L := Lb) (w := 3) (t := p) (by omega)
  have hc_sp := gcMinK_spec (L := Lc) (w := 3) (t := p) (by omega)
  by_cases h1 : p < maxSum Lb (gcMinK Lb 3 p) + 2
  · exact Or.inl h1
  · by_cases h2 : p < maxSum Lc (gcMinK Lc 3 p) + 2
    · exact Or.inr (Or.inl h2)
    · exfalso
      set kb := gcMinK Lb 3 p; set kc := gcMinK Lc 3 p
      have hmb_eq : maxSum Lb kb + 2 = p := by
        change ¬ p < maxSum Lb kb + 2 at h1
        have := hb_sp.2.1; omega
      have hmc_eq : maxSum Lc kc + 2 = p := by
        change ¬ p < maxSum Lc kc + 2 at h2
        have := hc_sp.2.1; omega
      have hkc1 : 1 ≤ kc := by
        by_contra h0; have h0' : kc = 0 := by omega
        rw [h0'] at hmc_eq; simp [maxSum] at hmc_eq; omega
      have hmc := hLc_max_ge kc hkc1 hc_sp.1
      by_cases hfull : kb = Lb.length
      · have hms_all : maxSum Lb Lb.length = Lb.sum := by unfold maxSum; simp
        rw [hfull, hms_all] at hmb_eq; omega
      · have hmb := hLb_ge2_tail kb (by omega)
        have hLb_sum_le2 : ∀ k, 1 ≤ k → k < Lb.length → maxSum Lb k = 2 * k → Lb.sum + 1 ≤ 2 * Lb.length :=
          fun k hk1 hkl heq_k => by
            rcases stt_maxSum_trichotomy hsb hLb_pos (by omega : k ≤ Lb.length) with ha | ⟨_, _, hb⟩ | hc
            · omega
            · have := stt_list_sum_le2_count1 hLb_pos (hb hk1 heq_k); omega
            · omega
        rcases stt_maxSum_trichotomy hsb hLb_pos hb_sp.1 with hb1 | ⟨_, hb2, _⟩ | hb3
        · rcases stt_maxSum_trichotomy hsc hLc_pos hc_sp.1 with hc1 | ⟨_, hc2, _⟩ | hc3
          · omega
          · omega
          · have hp8 : p = 8 := by omega
            have hkb3 : kb = 3 := by omega
            have hms3 : maxSum Lb 3 = 6 := by rw [hkb3] at hmb_eq; omega
            have := hLb_sum_le2 3 (by omega) (by omega) hms3; omega
        · rcases stt_maxSum_trichotomy hsc hLc_pos hc_sp.1 with hc1 | ⟨_, hc2, _⟩ | hc3
          · omega
          · omega
          · have hp8 : p = 8 := by omega
            have hkb3 : kb = 3 := by omega
            have hms3 : maxSum Lb 3 = 6 := by rw [hkb3] at hmb_eq; omega
            have := hLb_sum_le2 3 (by omega) (by omega) hms3; omega
        · omega

/-- `S2.1`: `w = 3 ∧ v = 3`, floating `1` into `Lb = [1, 2^{a2}, 3^{a1-1}]`, `Lc = [2^{c2}, 3^{c1-1}]`. -/
private lemma s12_spread1_33 {d p q s : ℕ} {a b c : Multiset ℕ}
    (_hd9 : 9 ≤ d) (hq3 : 3 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (ha_eq : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hb : Branch d b) (hc : Branch d c)
    (hbc_card : b.card + c.card = p + q - 2)
    (h1b : 1 ∈ b) (_h1nc : 1 ∉ c)
    (hb_sp : ∀ x ∈ b.erase 1, x = 3 ∨ x = 2)
    (hc_sp : ∀ y ∈ c, y = 3 ∨ y = 2)
    (h2b : 2 ∈ b) (h3b : 3 ∈ b) (h2c : 2 ∈ c) (hc_c3 : 2 ≤ c.count 3) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have h3c : 3 ∈ c := Multiset.count_pos.mp (by omega)
  set Lb := (b.erase 3).sort (· ≤ ·)
  set Lc := (c.erase 3).sort (· ≤ ·)
  have hsb : Lb.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hsc : Lc.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hLb_coe : (Lb : Multiset ℕ) = b.erase 3 := Multiset.sort_eq (b.erase 3) (· ≤ ·)
  have hLc_coe : (Lc : Multiset ℕ) = c.erase 3 := Multiset.sort_eq (c.erase 3) (· ≤ ·)
  have hb_eq : b = 3 ::ₘ (Lb : Multiset ℕ) := by rw [hLb_coe]; exact (Multiset.cons_erase h3b).symm
  have hc_eq : c = 3 ::ₘ (Lc : Multiset ℕ) := by rw [hLc_coe]; exact (Multiset.cons_erase h3c).symm
  have hLb_pos : ∀ x ∈ Lb, 1 ≤ x := fun x hx => hb.1 x (Multiset.mem_of_mem_erase (hLb_coe ▸ Multiset.mem_coe.mpr hx))
  have hLc_pos : ∀ y ∈ Lc, 1 ≤ y := fun y hy => hc.1 y (Multiset.mem_of_mem_erase (hLc_coe ▸ Multiset.mem_coe.mpr hy))
  have hLb_le : ∀ x ∈ Lb, x ≤ 3 := fun x hx => by
    have hmem : x ∈ b := Multiset.mem_of_mem_erase (hLb_coe ▸ Multiset.mem_coe.mpr hx)
    by_cases h1 : x = 1
    · omega
    · rcases hb_sp x ((Multiset.mem_erase_of_ne h1).mpr hmem) with rfl | rfl <;> omega
  have hLc_le : ∀ y ∈ Lc, y ≤ 3 := fun y hy => by
    rcases hc_sp y (Multiset.mem_of_mem_erase (hLc_coe ▸ Multiset.mem_coe.mpr hy)) with rfl | rfl <;> omega
  have hLc_ge2 : ∀ y ∈ Lc, 2 ≤ y := fun y hy => by
    rcases hc_sp y (Multiset.mem_of_mem_erase (hLc_coe ▸ Multiset.mem_coe.mpr hy)) with rfl | rfl <;> omega
  have h1_Lb : 1 ∈ Lb := Multiset.mem_coe.mp (hLb_coe.symm ▸ (Multiset.mem_erase_of_ne (by omega : (1 : ℕ) ≠ 3)).mpr h1b)
  have h2_Lb : 2 ∈ Lb := Multiset.mem_coe.mp (hLb_coe.symm ▸ (Multiset.mem_erase_of_ne (by omega : (2 : ℕ) ≠ 3)).mpr h2b)
  have h2_Lc : 2 ∈ Lc := Multiset.mem_coe.mp (hLc_coe.symm ▸ (Multiset.mem_erase_of_ne (by omega : (2 : ℕ) ≠ 3)).mpr h2c)
  have h3_Lc : 3 ∈ Lc := by
    have hpos : 0 < (c.erase 3).count 3 := by rw [Multiset.count_erase_self]; omega
    exact Multiset.mem_coe.mp (hLc_coe.symm ▸ Multiset.count_pos.mp hpos)
  have hLb_c1 : Lb.count 1 = 1 := by
    have hb_c1 : b.count 1 = 1 := by
      have hpos := Multiset.count_pos.mpr h1b
      have h0 : (b.erase 1).count 1 = 0 := Multiset.count_eq_zero.mpr (fun h => by
        rcases hb_sp 1 h with h' | h' <;> omega)
      rw [Multiset.count_erase_self] at h0; omega
    have h1 : (b.erase 3).count 1 = 1 := by rw [Multiset.count_erase_of_ne (by omega), hb_c1]
    rw [← Multiset.coe_count, hLb_coe]; exact h1
  have hLc_c1 : Lc.count 1 = 0 := List.count_eq_zero.mpr (fun h => by have := hLc_ge2 1 h; omega)
  have hLb_len2 : 2 ≤ Lb.length := by
    rcases List.mem_iff_getElem.mp h1_Lb with ⟨i, hi, h1i⟩
    rcases List.mem_iff_getElem.mp h2_Lb with ⟨j, hj, h2j⟩
    have hne : i ≠ j := fun h => by subst h; omega
    omega
  have hLc_len2 : 2 ≤ Lc.length := by
    rcases List.mem_iff_getElem.mp h2_Lc with ⟨i, hi, h2i⟩
    rcases List.mem_iff_getElem.mp h3_Lc with ⟨j, hj, h3j⟩
    have hne : i ≠ j := fun h => by subst h; omega
    omega
  have hlen : Lb.length + Lc.length + 4 = p + q := by
    have hcb := congrArg Multiset.card hb_eq
    have hcc := congrArg Multiset.card hc_eq
    simp only [Multiset.card_cons, Multiset.coe_card] at hcb hcc; omega
  have hLb_sum : Lb.sum + 3 = d := by
    have := congrArg Multiset.sum hb_eq; simp [hb.2.1] at this; omega
  have hLc_sum : Lc.sum + 3 = d := by
    have := congrArg Multiset.sum hc_eq; simp [hc.2.1] at this; omega
  have hLb_sum_ub : Lb.sum + 3 ≤ 3 * Lb.length := by
    have h1 := stt_list_sum_le3_counts hLb_pos hLb_le
    have h2 := List.count_pos_iff.mpr h2_Lb
    omega
  have hLc_sum_ub : Lc.sum + 1 ≤ 3 * Lc.length := by
    have h1 := stt_list_sum_le3_counts hLc_pos hLc_le
    have h2 := List.count_pos_iff.mpr h2_Lc
    omega
  have hp7 : 7 ≤ p := by omega
  have hLb0 : Lb[0]'(by omega) = 1 := by
    rcases List.mem_iff_getElem.mp h1_Lb with ⟨i, hi, hval⟩
    have hle := list_getElem_mono_of_pairwise hsb (Nat.zero_le i) hi
    have hge := hLb_pos Lb[0] (List.getElem_mem (by omega))
    omega
  have hLb_cons : Lb = 1 :: Lb.tail := by
    have hne : Lb ≠ [] := List.ne_nil_of_length_pos (by omega)
    have h1 := List.cons_head_tail hne
    have hhd : Lb.head hne = 1 := by rw [List.head_eq_getElem_zero]; exact hLb0
    rw [hhd] at h1; exact h1.symm
  have h1_not_tail : 1 ∉ Lb.tail := by
    have hc := congrArg (List.count 1) hLb_cons
    rw [List.count_cons_self] at hc
    exact List.count_eq_zero.mp (by omega)
  have hLb_ge2_tail : ∀ k, k < Lb.length → 2 * k ≤ maxSum Lb k := fun k hk => by
    unfold maxSum
    have hdrop : Lb.drop (Lb.length - k) = Lb.tail.drop (Lb.length - k - 1) := by
      set n := Lb.length - k - 1
      have hn : Lb.length - k = n + 1 := by omega
      rw [hn, hLb_cons]; rfl
    have hge2 : ∀ x ∈ Lb.drop (Lb.length - k), 2 ≤ x := fun x hx => by
      rw [hdrop] at hx
      have hxt : x ∈ Lb.tail := List.mem_of_mem_drop hx
      have hne1 : x ≠ 1 := fun h => h1_not_tail (h ▸ hxt)
      have hp := hLb_pos x (hLb_cons ▸ List.mem_cons_of_mem 1 hxt)
      omega
    have h := stt_list_sum_ge_mul hge2
    simp only [List.length_drop, show Lb.length - (Lb.length - k) = k by omega] at h
    exact h
  have hLc_max_ge : ∀ k, 1 ≤ k → k ≤ Lc.length → 2 * k + 1 ≤ maxSum Lc k := fun k hk1 hkle => by
    unfold maxSum
    set top := Lc.drop (Lc.length - k)
    have htop_len : top.length = k := by simp [top]; omega
    have hlast : Lc[Lc.length - 1]'(by omega) = 3 := by
      rcases List.mem_iff_getElem.mp h3_Lc with ⟨i, hi, hval⟩
      have hle := list_getElem_mono_of_pairwise hsc (by omega : i ≤ Lc.length - 1) (by omega)
      have hle3 := hLc_le Lc[Lc.length - 1] (List.getElem_mem (by omega))
      omega
    have h3_top : 3 ∈ top := by
      have hget : top[k - 1]'(by omega) = Lc[Lc.length - 1]'(by omega) := by
        simp only [top, List.getElem_drop]; congr 1; omega
      rw [← hlast, ← hget]; exact List.getElem_mem _
    have hperm := List.perm_cons_erase h3_top
    have hrest_ge2 : ∀ y ∈ top.erase 3, 2 ≤ y := fun y hy =>
      hLc_ge2 y (List.mem_of_mem_drop (List.mem_of_mem_erase hy))
    have hsum_r := stt_list_sum_ge_mul hrest_ge2
    have hl := hperm.length_eq; have hs := hperm.sum_eq
    simp only [List.length_cons, List.sum_cons] at hl hs
    omega
  have hgb : maxGapOk (3 - 2) Lb := by
    intro i hi
    have h1 := hLb_pos Lb[i] (List.getElem_mem (by omega))
    have h2 := hLb_le Lb[i + 1] (List.getElem_mem hi)
    by_cases h11 : Lb[i] = 1
    · by_contra hgt
      have h3 : Lb[i + 1] = 3 := by omega
      rcases List.mem_iff_getElem.mp h2_Lb with ⟨j, hj, hj2⟩
      by_cases hij : j ≤ i
      · have := list_getElem_mono_of_pairwise hsb hij (by omega); omega
      · have := list_getElem_mono_of_pairwise hsb (by omega : i + 1 ≤ j) hj; omega
    · omega
  have hgc : maxGapOk (3 - 2) Lc := by
    intro i hi
    have h1 := hLc_ge2 Lc[i] (List.getElem_mem (by omega))
    have h2 := hLc_le Lc[i + 1] (List.getElem_mem hi)
    omega
  have hnot_all_b : Lb = [] ∨ ∃ x ∈ Lb, x < 3 := Or.inr ⟨1, h1_Lb, by omega⟩
  have hnot_all_c : Lc = [] ∨ ∃ y ∈ Lc, y < 3 := Or.inr ⟨2, h2_Lc, by omega⟩
  have hstep : ∀ d1, p ≤ d1 → d1 < p + s →
      gcMinK Lb 3 (d1 + 1) + gcMinK Lc 3 (d1 + 1) ≤ gcMaxK Lb 3 d1 + gcMaxK Lc 3 d1 + 1 := by
    intro d1 hd1_lo hd1_hi
    have hLb_ne : Lb ≠ [] := List.ne_nil_of_length_pos (by omega)
    have h1 := head_super_crossing hsb hLb_ne (Δ := 1) (t := d1) (by omega) hLb_le
      (by omega) (by omega) (by omega)
    have h2 := gcMinK_step_le hLc_pos (w := 3) (t := d1) (by omega)
    have h3 := gcMinK_le_gcMaxK hsc hLc_pos hLc_le (w := 3) (t := d1) (by omega) (by omega) (by omega) hnot_all_c
    omega
  have hlo : gcMinK Lb 3 p + gcMinK Lc 3 p ≤ p - 3 :=
    s12_spread1_33_hlo hqp hs1 hpqs hp7 hsb hsc hLb_pos hLc_pos hLb_c1 hLc_c1
      hLb_len2 hLc_len2 hlen hLb_sum hLc_sum hLc_sum_ub hLb0 hLb_ge2_tail hLc_max_ge
  have hleft_ok : gcMinK Lb 3 p + gcMinK Lc 3 p = p - 3 →
      p < maxSum Lb (gcMinK Lb 3 p) + 2 ∨
      p < maxSum Lc (gcMinK Lc 3 p) + 2 ∨
      gcMinK Lb 3 (p + 1) + gcMinK Lc 3 (p + 1) ≤ p - 3 :=
    s12_spread1_33_hleft hqp hs1 hpqs hp7 hsb hsc hLb_pos hLc_pos hLb_c1 hLc_c1
      hlen hLb_sum hLc_sum hLc_sum_ub hLb_ge2_tail hLc_max_ge
  have hhi : p - 3 ≤ gcMaxK Lb 3 (p + s) + gcMaxK Lc 3 (p + s) := by
    have hb_sp := gcMaxK_spec (L := Lb) (w := 3) (t := p + s) (by omega) (by omega) (by omega)
    have hc_sp := gcMaxK_spec (L := Lc) (w := 3) (t := p + s) (by omega) (by omega) (by omega)
    set Kb := gcMaxK Lb 3 (p + s); set Kc := gcMaxK Lc 3 (p + s)
    set jb := Lb.length - Kb; set jc := Lc.length - Kc
    by_contra hlt; push Not at hlt
    have hjb_b : 1 ≤ jb → maxSum Lb (jb - 1) + 3 ≤ q := fun h => by
      have hgt := hb_sp.2.2 (Kb + 1) (by omega) (by omega)
      have hcomp := minSum_add_maxSum_compl Lb (k := Kb + 1) (by omega)
      rw [show Lb.length - (Kb + 1) = jb - 1 by omega] at hcomp; omega
    have hjc_b : 1 ≤ jc → maxSum Lc (jc - 1) + 3 ≤ q := fun h => by
      have hgt := hc_sp.2.2 (Kc + 1) (by omega) (by omega)
      have hcomp := minSum_add_maxSum_compl Lc (k := Kc + 1) (by omega)
      rw [show Lc.length - (Kc + 1) = jc - 1 by omega] at hcomp; omega
    by_cases hjb0 : jb = 0
    · have h1 := hjc_b (by omega); have h2 := hLc_max_ge (jc - 1) (by omega) (by omega); omega
    · by_cases hjc0 : jc = 0
      · have h1 := hjb_b (by omega); have h2 := hLb_ge2_tail (jb - 1) (by omega); omega
      · by_cases hjc1 : jc = 1
        · have h1 := hjb_b (by omega); have h2 := hLb_ge2_tail (jb - 1) (by omega); omega
        · have h1 := hjb_b (by omega); have h2 := hLb_ge2_tail (jb - 1) (by omega)
          have h3 := hjc_b (by omega); have h4 := hLc_max_ge (jc - 1) (by omega) (by omega)
          omega
  have hright_ok : gcMaxK Lb 3 (p + s) + gcMaxK Lc 3 (p + s) = p - 3 →
      minSum Lb (gcMaxK Lb 3 (p + s)) + 1 < p + s ∨
      minSum Lc (gcMaxK Lc 3 (p + s)) + 1 < p + s ∨
      p - 3 ≤ gcMaxK Lb 3 (p + s - 1) + gcMaxK Lc 3 (p + s - 1) := fun heq => by
    have hb_sp := gcMaxK_spec (L := Lb) (w := 3) (t := p + s) (by omega) (by omega) (by omega)
    have hc_sp := gcMaxK_spec (L := Lc) (w := 3) (t := p + s) (by omega) (by omega) (by omega)
    by_cases h1 : minSum Lb (gcMaxK Lb 3 (p + s)) + 1 < p + s
    · exact Or.inl h1
    · by_cases h2 : minSum Lc (gcMaxK Lc 3 (p + s)) + 1 < p + s
      · exact Or.inr (Or.inl h2)
      · exfalso
        set Kb := gcMaxK Lb 3 (p + s); set Kc := gcMaxK Lc 3 (p + s)
        set jb := Lb.length - Kb; set jc := Lc.length - Kc
        have hcb : minSum Lb Kb + maxSum Lb jb = Lb.sum := minSum_add_maxSum_compl Lb hb_sp.1
        have hcc : minSum Lc Kc + maxSum Lc jc = Lc.sum := minSum_add_maxSum_compl Lc hc_sp.1
        change ¬ minSum Lb Kb + 1 < p + s at h1
        change ¬ minSum Lc Kc + 1 < p + s at h2
        have hmsb : maxSum Lb jb + 2 = q := by
          have := hb_sp.2.1; clear * - hcb h1 this hLb_sum hpqs; omega
        have hmsc : maxSum Lc jc + 2 = q := by
          have := hc_sp.2.1; clear * - hcc h2 this hLc_sum hpqs; omega
        have hjc1 : 1 ≤ jc := by
          by_contra h0; have h0' : jc = 0 := by omega
          rw [h0'] at hmsc; simp [maxSum] at hmsc; omega
        have hmc := hLc_max_ge jc hjc1 (by omega)
        by_cases hfull : jb = Lb.length
        · have hms_all : maxSum Lb Lb.length = Lb.sum := by unfold maxSum; simp
          rw [hfull, hms_all] at hmsb; omega
        · have hmb := hLb_ge2_tail jb (by omega)
          clear * - hmsb hmsc hmb hmc heq hlen hb_sp hc_sp hp7 hq3; omega
  have hmid_ok : 3 = 3 → 3 = 3 → ∀ d1, p ≤ d1 → d1 < p + s →
      gcMaxK Lb 3 d1 + gcMaxK Lc 3 d1 = p - 3 →
      gcMinK Lb 3 (d1 + 1) + gcMinK Lc 3 (d1 + 1) = p - 3 →
      minSum Lb (gcMaxK Lb 3 d1) + 1 = d1 →
      minSum Lc (gcMaxK Lc 3 d1) + 1 = d1 →
      maxSum Lb (gcMinK Lb 3 (d1 + 1)) + 2 = d1 + 1 →
      maxSum Lc (gcMinK Lc 3 (d1 + 1)) + 2 = d1 + 1 → False := by
    intro _ _ d1 hd1_lo hd1_hi hmax_eq hmin_eq hrb hrc hlb hlc
    have hb_max := gcMaxK_spec (L := Lb) (w := 3) (t := d1) (by omega) (by omega) (by omega)
    have hc_max := gcMaxK_spec (L := Lc) (w := 3) (t := d1) (by omega) (by omega) (by omega)
    have hb_min := gcMinK_spec (L := Lb) (w := 3) (t := d1 + 1) (by omega)
    have hc_min := gcMinK_spec (L := Lc) (w := 3) (t := d1 + 1) (by omega)
    set Kb := gcMaxK Lb 3 d1; set Kc := gcMaxK Lc 3 d1
    set kb' := gcMinK Lb 3 (d1 + 1); set kc' := gcMinK Lc 3 (d1 + 1)
    have hmb := minSum_le_maxSum hsb hb_max.1
    have hmc := minSum_le_maxSum hsc hc_max.1
    have hkb_le : kb' ≤ Kb := by by_contra hgt; have := hb_min.2.2 Kb (by omega); omega
    have hkc_le : kc' ≤ Kc := by by_contra hgt; have := hc_min.2.2 Kc (by omega); omega
    have hkc_eq : kc' = Kc := by omega
    have hLc_eq : minSum Lc Kc = maxSum Lc Kc := by rw [hkc_eq] at hlc; omega
    have hKc0 : 0 < Kc := by
      by_contra h0; have : Kc = 0 := by omega
      rw [this] at hrc; simp [minSum] at hrc; omega
    have hKc_lt : Kc < Lc.length := by
      by_contra hge; have : Kc = Lc.length := by omega
      rw [this] at hrc; simp [minSum] at hrc; omega
    have hall := stt_all_eq_of_minSum_eq_maxSum hsc hKc0 hKc_lt hLc_eq
    have h2e := hall 2 h2_Lc; have h3e := hall 3 h3_Lc; omega
  rcases gc_master_avoid11 hsb hsc hLb_pos hLc_pos hLb_le hLc_le hnot_all_b hnot_all_c
    hgb hgc le_rfl le_rfl (by omega) hs1 (by omega) (by omega)
    hstep hlo hhi hleft_ok hright_ok hmid_ok with
    ⟨d1, b1, b2, c1, c2, w1, w2, v1, v2, hd1_lo, hd1_hi, hLb_sp, hLc_sp,
      hcard1, hb1s, hc1s, hww, hvv, hw1, hw2, hv1, hv2, hwv1, hwv2⟩
  have hb1p : ∀ x ∈ b1, 1 ≤ x := fun x hx =>
    hLb_pos x (Multiset.mem_coe.mp (hLb_sp.symm ▸ Multiset.mem_add.mpr (Or.inl hx)))
  have hb2p : ∀ x ∈ b2, 1 ≤ x := fun x hx =>
    hLb_pos x (Multiset.mem_coe.mp (hLb_sp.symm ▸ Multiset.mem_add.mpr (Or.inr hx)))
  have hc1p : ∀ y ∈ c1, 1 ≤ y := fun y hy =>
    hLc_pos y (Multiset.mem_coe.mp (hLc_sp.symm ▸ Multiset.mem_add.mpr (Or.inl hy)))
  have hc2p : ∀ y ∈ c2, 1 ≤ y := fun y hy =>
    hLc_pos y (Multiset.mem_coe.mp (hLc_sp.symm ▸ Multiset.mem_add.mpr (Or.inr hy)))
  have hbs_sp : b1.sum + b2.sum = Lb.sum := by
    have := congrArg Multiset.sum hLb_sp; simp at this; omega
  have hcs_sp : c1.sum + c2.sum = Lc.sum := by
    have := congrArg Multiset.sum hLc_sp; simp at this; omega
  have hbc_sp : b1.card + b2.card = Lb.length := by
    have := congrArg Multiset.card hLb_sp; simp at this; omega
  have hcc_sp : c1.card + c2.card = Lc.length := by
    have := congrArg Multiset.card hLc_sp; simp at this; omega
  have hres := sh_glue_float (d := d) (d1 := d1) (f1 := p) (f2 := q) (s := s)
    (w := 3) (v := 3) (w1 := w1) (w2 := w2) (v1 := v1) (v2 := v2)
    (b1 := b1) (b2 := b2) (c1 := c1) (c2 := c2)
    (by omega) hq3 hpqs hd1_lo hd1_hi hw1 hw2 hv1 hv2 hwv1 hwv2
    hb1p hb2p hc1p hc2p hb1s hc1s (by omega) (by omega) hww hvv hcard1 (by omega)
    (Or.inr (by omega))
  exact h2_real_cast rfl ha_eq.symm (by rw [hb_eq, hLb_sp]) (by rw [hc_eq, hLc_sp]) hres

-- =========================================================================
-- Section 2 helpers (factored for fast kernel / heartbeat hygiene)
-- =========================================================================

private lemma s12_spread1_q3_w3 {d p s v : ℕ} {a b c : Multiset ℕ}
    (hp3 : 3 ≤ p) (hs1 : 1 ≤ s) (hp3s : p + 3 + s = d)
    (ha_eq : a = p ::ₘ 3 ::ₘ Multiset.replicate s 1)
    (hb : Branch d b) (hc : Branch d c) (hbc_card : b.card + c.card = p + 1)
    (h1b : 1 ∈ b) (hv4 : 4 ≤ v) (h3_er : 3 ∈ b.erase 1) (h2_er : 2 ∈ b.erase 1)
    (hv_in : v ∈ c) (hv1_in : v - 1 ∈ c) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases hv4_eq : v = 4
  · subst hv4_eq
    have h2b : 2 ∈ b := Multiset.mem_of_mem_erase h2_er
    have h3b : 3 ∈ b := Multiset.mem_of_mem_erase h3_er
    have h2_b3 : 2 ∈ b.erase 3 := (Multiset.mem_erase_of_ne (by omega : (2 : ℕ) ≠ 3)).mpr h2b
    set b' := (b.erase 3).erase 2
    have hb_32 : b = 3 ::ₘ 2 ::ₘ b' := by
      dsimp only [b']
      rw [Multiset.cons_erase h2_b3, Multiset.cons_erase h3b]
    have h3_c4 : 3 ∈ c.erase 4 := (Multiset.mem_erase_of_ne (by omega : (3 : ℕ) ≠ 4)).mpr hv1_in
    set c' := (c.erase 4).erase 3
    have hc_43 : c = 4 ::ₘ 3 ::ₘ c' := by
      dsimp only [c']
      rw [Multiset.cons_erase h3_c4, Multiset.cons_erase hv_in]
    have hbp : ∀ x ∈ b', 1 ≤ x := fun x hx =>
      hb.1 x (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hx))
    have hcp : ∀ y ∈ c', 1 ≤ y := fun y hy =>
      hc.1 y (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hy))
    have hbs : 3 + 2 + b'.sum = d := by
      have := congrArg Multiset.sum hb_32; simp [hb.2.1] at this; omega
    have hcs : 4 + 3 + c'.sum = d := by
      have := congrArg Multiset.sum hc_43; simp [hc.2.1] at this; omega
    have hm4 := m4_q3_realizable (d := d) (h := 1) (p := p) (w := 3) (v := 4)
      (b' := b') (c' := c') le_rfl (by omega) (by omega) le_rfl (by omega) (by omega)
      hbp hcp hbs hcs (by rw [← hb_32, ← hc_43]; omega)
    exact h2_real_cast rfl (by rw [ha_eq, show d - p - 3 = s by omega]) hb_32.symm hc_43.symm hm4
  · have hv5 : 5 ≤ v := by omega
    have h2_e3 : 2 ∈ (b.erase 1).erase 3 :=
      (Multiset.mem_erase_of_ne (by omega : (2 : ℕ) ≠ 3)).mpr h2_er
    set b1 := ((b.erase 1).erase 3).erase 2
    have hb_321 : b = 3 ::ₘ (b1 + {1, 2}) := by
      have h1 : b = 1 ::ₘ b.erase 1 := (Multiset.cons_erase h1b).symm
      have h2 : b.erase 1 = 3 ::ₘ (b.erase 1).erase 3 := (Multiset.cons_erase h3_er).symm
      have h3 : (b.erase 1).erase 3 = 2 ::ₘ b1 := (Multiset.cons_erase h2_e3).symm
      rw [h1, h2, h3]; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
    set c1 := c.erase v
    have hc_v : c = v ::ₘ c1 := (Multiset.cons_erase hv_in).symm
    have hb1p : ∀ x ∈ b1, 1 ≤ x := fun x hx =>
      hb.1 x (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hx)))
    have hc1p : ∀ y ∈ c1, 1 ≤ y := fun y hy => hc.1 y (Multiset.mem_of_mem_erase hy)
    have hb1_c : b1.card + 3 = b.card := by
      have := congrArg Multiset.card hb_321; simp at this; omega
    have hc1_c : c1.card + 1 = c.card := by
      have := congrArg Multiset.card hc_v; simp at this; omega
    have hb1_s : 2 + b1.sum = d - 4 := by
      have := congrArg Multiset.sum hb_321; simp [hb.2.1] at this; omega
    have hc1_s : (v - 4) + c1.sum = d - 4 := by
      have := congrArg Multiset.sum hc_v; simp [hc.2.1] at this; omega
    have hres := sh_glue_leaf2 (d := d) (d1 := d - 4) (f1 := p) (f2 := 3) (s := s)
      (w := 3) (v := v) (w1 := 2) (w2 := 1) (v1 := v - 4) (v2 := 4)
      (b1 := b1) (b2 := {1, 2}) (c1 := c1) (c2 := 0)
      (by omega) le_rfl hp3s (by omega) (by omega)
      (by omega) le_rfl (by omega) (by omega) (by omega) (by omega)
      hb1p (fun x hx => by simp at hx; rcases hx with rfl | rfl <;> omega)
      hc1p (fun _ hy => by simp at hy)
      hb1_s hc1_s (by simp; omega) (by simp; omega)
      (by omega) (by omega) (by omega) (by simp) (Or.inl (by simp))
    exact h2_real_cast rfl ha_eq.symm hb_321.symm (by rw [hc_v]; simp) hres

private lemma s12_spread1_q3_v3 {d p s w : ℕ} {a b c : Multiset ℕ}
    (hp3 : 3 ≤ p) (hs1 : 1 ≤ s) (hp3s : p + 3 + s = d)
    (ha_eq : a = p ::ₘ 3 ::ₘ Multiset.replicate s 1)
    (hb : Branch d b) (hc : Branch d c) (hbc_card : b.card + c.card = p + 1)
    (h1b : 1 ∈ b) (hw4 : 4 ≤ w) (hw_in : w ∈ b.erase 1) (h3_in : 3 ∈ c) (h2_in : 2 ∈ c) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set b1 := (b.erase 1).erase w
  have hb_w1 : b = w ::ₘ (b1 + {1}) := by
    have h1 : b = 1 ::ₘ b.erase 1 := (Multiset.cons_erase h1b).symm
    have h2 : b.erase 1 = w ::ₘ b1 := (Multiset.cons_erase hw_in).symm
    rw [h1, h2]; simp only [← Multiset.singleton_add]; ac_rfl
  have h2_er : 2 ∈ c.erase 3 := (Multiset.mem_erase_of_ne (by omega : (2 : ℕ) ≠ 3)).mpr h2_in
  set c1 := (c.erase 3).erase 2
  have hc_32 : c = 3 ::ₘ (c1 + {2}) := by
    have h1 : c = 3 ::ₘ c.erase 3 := (Multiset.cons_erase h3_in).symm
    have h2 : c.erase 3 = 2 ::ₘ c1 := (Multiset.cons_erase h2_er).symm
    rw [h1, h2]; simp only [← Multiset.singleton_add]; ac_rfl
  have hb1p : ∀ x ∈ b1, 1 ≤ x := fun x hx =>
    hb.1 x (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hx))
  have hc1p : ∀ y ∈ c1, 1 ≤ y := fun y hy =>
    hc.1 y (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hy))
  have hb1_c : b1.card + 2 = b.card := by
    have := congrArg Multiset.card hb_w1; simp at this; omega
  have hc1_c : c1.card + 2 = c.card := by
    have := congrArg Multiset.card hc_32; simp at this; omega
  have hb1_s : (w - 2) + b1.sum = d - 3 := by
    have := congrArg Multiset.sum hb_w1; simp [hb.2.1] at this; omega
  have hc1_s : 2 + c1.sum = d - 3 := by
    have := congrArg Multiset.sum hc_32; simp [hc.2.1] at this; omega
  have hres := sh_glue_leaf2 (d := d) (d1 := d - 3) (f1 := p) (f2 := 3) (s := s)
    (w := w) (v := 3) (w1 := w - 2) (w2 := 2) (v1 := 2) (v2 := 1)
    (b1 := b1) (b2 := {1}) (c1 := c1) (c2 := {2})
    (by omega) le_rfl hp3s (by omega) (by omega)
    (by omega) (by omega) (by omega) le_rfl (by omega) (by omega)
    hb1p (fun x hx => by simp at hx; omega) hc1p (fun y hy => by simp at hy; omega)
    hb1_s hc1_s (by simp; omega) (by simp; omega)
    (by omega) (by omega) (by omega) (by simp) (Or.inl (Multiset.mem_singleton_self 1))
  exact h2_real_cast rfl ha_eq.symm hb_w1.symm hc_32.symm hres

private lemma s12_spread1_ge7_sum_le2 {Lb : List ℕ} (hsb : Lb.Pairwise (· ≤ ·))
    (hLb_ge : ∀ x ∈ Lb, 2 ≤ x) (hLb_len : 2 ≤ Lb.length) (hms2 : maxSum Lb 2 = 4) :
    Lb.sum ≤ 2 * Lb.length := by
  have h2_all : ∀ x ∈ Lb.drop (Lb.length - 2), x = 2 :=
    stt_all_eq_of_ge_sum_eq (fun x hx => hLb_ge x (List.mem_of_mem_drop hx))
      (by rw [List.length_drop, show Lb.length - (Lb.length - 2) = 2 by omega]; exact hms2)
  have hms1 : maxSum Lb 1 ≤ 2 := by
    have hmem : Lb[Lb.length - 1]'(by omega) ∈ Lb.drop (Lb.length - 2) := by
      have hget : (Lb.drop (Lb.length - 2))[1]'(by simp; omega) = Lb[Lb.length - 1]'(by omega) := by
        simp [List.getElem_drop]; congr 1; omega
      rw [← hget]; exact List.getElem_mem _
    have hlast2 := h2_all _ hmem
    unfold maxSum
    have hd : Lb.drop (Lb.length - 1) = [Lb[Lb.length - 1]'(by omega)] := by
      apply List.ext_getElem; · simp; omega
      · intro i hi1 hi2; have : i = 0 := by simp at hi2; omega
        subst this; simp
    rw [hd, List.sum_singleton]; omega
  exact stt_list_sum_le_mul (fun x hx => le_trans (stt_all_le_maxSum1 hsb (by omega) x hx) hms1)

private lemma s12_spread1_ge7_hlo {d p q s w v : ℕ} {Lb Lc : List ℕ}
    (hd9 : 9 ≤ d) (hq3 : 3 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hLb_le : ∀ x ∈ Lb, x ≤ w) (hLb_ge : ∀ x ∈ Lb, w - 1 ≤ x)
    (hw1_Lb : w - 1 ∈ Lb)
    (hLb_len1 : 1 ≤ Lb.length) (hLc_len2 : 2 ≤ Lc.length)
    (hlen : Lb.length + Lc.length + 5 = p + q)
    (hLb_sum : Lb.sum + w + 1 = d) (hLc_sum : Lc.sum + v = d)
    (hLb_max_ge : ∀ k ≤ Lb.length, (w - 1) * k ≤ maxSum Lb k)
    (hLc_max_ge : ∀ k ≤ Lc.length, (v - 1) * k ≤ maxSum Lc k)
    (hLc_max_ge_v3 : v = 3 → ∀ k, 1 ≤ k → k ≤ Lc.length → 2 * k + 1 ≤ maxSum Lc k) :
    gcMinK Lb w p + gcMinK Lc v p ≤ p - 3 := by
  have hp4 : 4 ≤ p := by omega
  set kb := gcMinK Lb w p; set kc := gcMinK Lc v p
  have hb_sp := gcMinK_spec (L := Lb) (w := w) (t := p) (by omega)
  have hc_sp := gcMinK_spec (L := Lc) (w := v) (t := p) (by omega)
  by_contra hgt; push Not at hgt
  have hkb_b : 1 ≤ kb → (w - 1) * kb + 1 ≤ p := fun h => by
    have h1 := hb_sp.2.2 (kb - 1) (by omega)
    have h2 := hLb_max_ge (kb - 1) (by omega)
    have hmul : (w - 1) * (kb - 1) + (w - 1) = (w - 1) * kb := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, show kb - 1 + 1 = kb by omega]
    omega
  have hkc_b : 1 ≤ kc → (v - 1) * kc + 1 ≤ p := fun h => by
    have h1 := hc_sp.2.2 (kc - 1) (by omega)
    have h2 := hLc_max_ge (kc - 1) (by omega)
    have hmul : (v - 1) * (kc - 1) + (v - 1) = (v - 1) * kc := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, show kc - 1 + 1 = kc by omega]
    omega
  by_cases hkb0 : kb = 0
  · have h1 := hkc_b (by omega)
    have h2 := Nat.mul_le_mul_right kc (by omega : 2 ≤ v - 1)
    omega
  · by_cases hkc0 : kc = 0
    · have h1 := hkb_b (by omega)
      have h2 := Nat.mul_le_mul_right kb (by omega : 2 ≤ w - 1)
      omega
    · have h1 := hkb_b (by omega); have h2 := hkc_b (by omega)
      by_cases hw4 : 4 ≤ w
      · have h3kb : 3 * kb + 1 ≤ p := by
          have := Nat.mul_le_mul_right kb (by omega : 3 ≤ w - 1); omega
        have h2kc : 2 * kc + 1 ≤ p := by
          have := Nat.mul_le_mul_right kc (by omega : 2 ≤ v - 1); omega
        have hp_cases : p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
        rcases hp_cases with rfl | rfl | rfl | rfl
        · have hLb1 : Lb.length = 1 := by omega
          have hLb_s : Lb.sum = w - 1 := by
            rcases List.length_eq_one_iff.mp hLb1 with ⟨a0, ha0⟩
            rw [ha0] at hw1_Lb ⊢
            simp only [List.mem_singleton] at hw1_Lb
            simp [hw1_Lb]
          have hw5 : 5 ≤ w := by omega
          have := Nat.mul_le_mul_right kb (by omega : 4 ≤ w - 1)
          omega
        · have hkc2 : kc = 2 := by omega
          have hv3_eq : v = 3 := by
            by_contra hne
            have := Nat.mul_le_mul_right kc (by omega : 3 ≤ v - 1); omega
          have hlt := hc_sp.2.2 1 (by omega)
          have hm := hLc_max_ge_v3 hv3_eq 1 le_rfl (by omega)
          omega
        · omega
        · have hkc3 : kc = 3 := by omega
          have hv3_eq : v = 3 := by
            by_contra hne
            have := Nat.mul_le_mul_right kc (by omega : 3 ≤ v - 1); omega
          have hlt := hc_sp.2.2 2 (by omega)
          have hm := hLc_max_ge_v3 hv3_eq 2 (by omega) (by omega)
          omega
      · have hv4 : 4 ≤ v := by omega
        have hw3_eq : w = 3 := by omega
        have h2kb : 2 * kb + 1 ≤ p := by
          have := Nat.mul_le_mul_right kb (by omega : 2 ≤ w - 1); omega
        have h3kc : 3 * kc + 1 ≤ p := by
          have := Nat.mul_le_mul_right kc (by omega : 3 ≤ v - 1); omega
        have hp_cases : p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
        rcases hp_cases with rfl | rfl | rfl | rfl
        · have hLb1 : Lb.length = 1 := by omega
          have hLb_s : Lb.sum ≤ 3 := by
            have := stt_list_sum_le_mul hLb_le; rw [hLb1, mul_one] at this; omega
          omega
        · have hkb2 : kb = 2 := by omega
          have hlt := hb_sp.2.2 1 (by omega)
          have hLb_all2 : ∀ x ∈ Lb, x ≤ 2 := fun x hx =>
            le_trans (stt_all_le_maxSum1 hsb hLb_len1 x hx) (by omega)
          have hLb_s2 := stt_list_sum_le_mul hLb_all2
          omega
        · omega
        · have hkb3 : kb = 3 := by omega
          have hkc2 : kc = 2 := by omega
          have hv4_eq : v = 4 := by
            by_contra hne
            have := Nat.mul_le_mul_right kc (by omega : 4 ≤ v - 1); omega
          have hlt := hb_sp.2.2 2 (by omega)
          have hltc := hc_sp.2.2 1 (by omega)
          have hms2 : maxSum Lb 2 = 4 := by have := hLb_max_ge 2 (by omega); omega
          have hLb_s2 := s12_spread1_ge7_sum_le2 hsb (fun x hx => by have := hLb_ge x hx; omega) (by omega) hms2
          have hLc_all3 : ∀ y ∈ Lc, y ≤ 3 := fun y hy =>
            le_trans (stt_all_le_maxSum1 hsc (by omega) y hy) (by omega)
          have hLc_s3 := stt_list_sum_le_mul hLc_all3
          omega

private lemma s12_spread1_ge7_hleft {d p q s w v : ℕ} {Lb Lc : List ℕ}
    (hd9 : 9 ≤ d) (hq3 : 3 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hLb_le : ∀ x ∈ Lb, x ≤ w) (hLb_ge : ∀ x ∈ Lb, w - 1 ≤ x)
    (hLb_len1 : 1 ≤ Lb.length) (hLc_len2 : 2 ≤ Lc.length)
    (hlen : Lb.length + Lc.length + 5 = p + q)
    (hLb_sum : Lb.sum + w + 1 = d) (hLc_sum : Lc.sum + v = d)
    (hLb_max_ge : ∀ k ≤ Lb.length, (w - 1) * k ≤ maxSum Lb k)
    (hLc_max_ge : ∀ k ≤ Lc.length, (v - 1) * k ≤ maxSum Lc k)
    (hLc_max_ge_v3 : v = 3 → ∀ k, 1 ≤ k → k ≤ Lc.length → 2 * k + 1 ≤ maxSum Lc k)
    (heq : gcMinK Lb w p + gcMinK Lc v p = p - 3)
    (hlb : maxSum Lb (gcMinK Lb w p) + (w - 1) = p)
    (hlc : maxSum Lc (gcMinK Lc v p) + (v - 1) = p) : False := by
  have hp4 : 4 ≤ p := by omega
  set kb := gcMinK Lb w p; set kc := gcMinK Lc v p
  have hb_sp := gcMinK_spec (L := Lb) (w := w) (t := p) (by omega)
  have hc_sp := gcMinK_spec (L := Lc) (w := v) (t := p) (by omega)
  have hmb := hLb_max_ge kb hb_sp.1
  have hmc := hLc_max_ge kc hc_sp.1
  have hkb_m : (w - 1) * (kb + 1) ≤ p := by rw [Nat.mul_succ]; omega
  have hkc_m : (v - 1) * (kc + 1) ≤ p := by rw [Nat.mul_succ]; omega
  by_cases hw4 : 4 ≤ w
  · have h1 : 3 * (kb + 1) ≤ p := by
      have := Nat.mul_le_mul_right (kb + 1) (by omega : 3 ≤ w - 1); omega
    have h2 : 2 * (kc + 1) ≤ p := by
      have := Nat.mul_le_mul_right (kc + 1) (by omega : 2 ≤ v - 1); omega
    have hp_cases : p = 4 ∨ p = 5 ∨ p = 6 := by omega
    rcases hp_cases with rfl | rfl | rfl
    · have hkc1 : kc = 1 := by omega
      have hv3_eq : v = 3 := by
        by_contra hne
        have := Nat.mul_le_mul_right (kc + 1) (by omega : 3 ≤ v - 1); omega
      have hm := hLc_max_ge_v3 hv3_eq 1 le_rfl (by omega)
      rw [hkc1] at hlc; omega
    · omega
    · have hkc2 : kc = 2 := by omega
      have hv3_eq : v = 3 := by
        by_contra hne
        have := Nat.mul_le_mul_right (kc + 1) (by omega : 3 ≤ v - 1); omega
      have hm := hLc_max_ge_v3 hv3_eq 2 (by omega) (by omega)
      rw [hkc2] at hlc; omega
  · have hv4 : 4 ≤ v := by omega
    have hw3_eq : w = 3 := by omega
    have h1 : 2 * (kb + 1) ≤ p := by
      have := Nat.mul_le_mul_right (kb + 1) (by omega : 2 ≤ w - 1); omega
    have h2 : 3 * (kc + 1) ≤ p := by
      have := Nat.mul_le_mul_right (kc + 1) (by omega : 3 ≤ v - 1); omega
    have hp_cases : p = 4 ∨ p = 5 ∨ p = 6 := by omega
    rcases hp_cases with rfl | rfl | rfl
    · have hLb1 : Lb.length = 1 := by omega
      have hLb_s : Lb.sum ≤ 3 := by
        have := stt_list_sum_le_mul hLb_le; rw [hLb1, mul_one] at this; omega
      omega
    · omega
    · have hkb2 : kb = 2 := by omega
      have hkc1 : kc = 1 := by omega
      have hv4_eq : v = 4 := by
        by_contra hne
        have := Nat.mul_le_mul_right (kc + 1) (by omega : 4 ≤ v - 1); omega
      have hms2 : maxSum Lb 2 = 4 := by rw [hkb2] at hlb; omega
      have hLb_s2 := s12_spread1_ge7_sum_le2 hsb (fun x hx => by have := hLb_ge x hx; omega) (by omega) hms2
      have hms1_c : maxSum Lc 1 = 3 := by rw [hkc1] at hlc; omega
      have hLc_all3 : ∀ y ∈ Lc, y ≤ 3 := fun y hy =>
        le_trans (stt_all_le_maxSum1 hsc (by omega) y hy) (by omega)
      have hLc_s3 := stt_list_sum_le_mul hLc_all3
      omega

private lemma s12_spread1_ge7_hhi {d p q s w v : ℕ} {Lb Lc : List ℕ}
    (hq3 : 3 ≤ q) (hp4 : 4 ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hlen : Lb.length + Lc.length + 5 = p + q)
    (hLb_sum : Lb.sum + w + 1 = d) (hLc_sum : Lc.sum + v = d)
    (hLb_max_ge : ∀ k ≤ Lb.length, (w - 1) * k ≤ maxSum Lb k)
    (hLc_max_ge : ∀ k ≤ Lc.length, (v - 1) * k ≤ maxSum Lc k) :
    p - 3 ≤ gcMaxK Lb w (p + s) + gcMaxK Lc v (p + s) := by
  have hb_sp := gcMaxK_spec (L := Lb) (w := w) (t := p + s) (by omega) (by omega) (by omega)
  have hc_sp := gcMaxK_spec (L := Lc) (w := v) (t := p + s) (by omega) (by omega) (by omega)
  set Kb := gcMaxK Lb w (p + s); set Kc := gcMaxK Lc v (p + s)
  set jb := Lb.length - Kb; set jc := Lc.length - Kc
  by_contra hlt; push Not at hlt
  have hjb_b : 1 ≤ jb → (w - 1) * jb + 2 ≤ q := fun h => by
    have hgt := hb_sp.2.2 (Kb + 1) (by omega) (by omega)
    have hcomp := minSum_add_maxSum_compl Lb (k := Kb + 1) (by omega)
    rw [show Lb.length - (Kb + 1) = jb - 1 by omega] at hcomp
    have hm := hLb_max_ge (jb - 1) (by omega)
    have hmul : (w - 1) * (jb - 1) + (w - 1) = (w - 1) * jb := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, show jb - 1 + 1 = jb by omega]
    omega
  have hjc_b : 1 ≤ jc → (v - 1) * jc + 1 ≤ q := fun h => by
    have hgt := hc_sp.2.2 (Kc + 1) (by omega) (by omega)
    have hcomp := minSum_add_maxSum_compl Lc (k := Kc + 1) (by omega)
    rw [show Lc.length - (Kc + 1) = jc - 1 by omega] at hcomp
    have hm := hLc_max_ge (jc - 1) (by omega)
    have hmul : (v - 1) * (jc - 1) + (v - 1) = (v - 1) * jc := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, show jc - 1 + 1 = jc by omega]
    omega
  have hsum_j : q - 1 ≤ jb + jc := by omega
  by_cases hjb0 : jb = 0
  · have h1 := hjc_b (by omega)
    have h2 := Nat.mul_le_mul_right jc (by omega : 2 ≤ v - 1)
    omega
  · by_cases hjc0 : jc = 0
    · have h1 := hjb_b (by omega)
      have h2 := Nat.mul_le_mul_right jb (by omega : 2 ≤ w - 1)
      omega
    · have h1 := hjb_b (by omega); have h2 := hjc_b (by omega)
      by_cases hw4 : 4 ≤ w
      · have h3 := Nat.mul_le_mul_right jb (by omega : 3 ≤ w - 1)
        have h4 := Nat.mul_le_mul_right jc (by omega : 2 ≤ v - 1)
        omega
      · have h3 := Nat.mul_le_mul_right jb (by omega : 2 ≤ w - 1)
        have h4 := Nat.mul_le_mul_right jc (by omega : 3 ≤ v - 1)
        omega

private lemma s12_spread1_ge7_hright {d p q s w v : ℕ} {Lb Lc : List ℕ}
    (hq3 : 3 ≤ q) (hp4 : 4 ≤ p) (_hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hlen : Lb.length + Lc.length + 5 = p + q)
    (hLb_sum : Lb.sum + w + 1 = d) (hLc_sum : Lc.sum + v = d)
    (hLb_max_ge : ∀ k ≤ Lb.length, (w - 1) * k ≤ maxSum Lb k)
    (hLc_max_ge : ∀ k ≤ Lc.length, (v - 1) * k ≤ maxSum Lc k)
    (heq : gcMaxK Lb w (p + s) + gcMaxK Lc v (p + s) = p - 3)
    (hrb : minSum Lb (gcMaxK Lb w (p + s)) + 1 = p + s)
    (hrc : minSum Lc (gcMaxK Lc v (p + s)) + 1 = p + s) : False := by
  have hb_sp := gcMaxK_spec (L := Lb) (w := w) (t := p + s) (by omega) (by omega) (by omega)
  have hc_sp := gcMaxK_spec (L := Lc) (w := v) (t := p + s) (by omega) (by omega) (by omega)
  set Kb := gcMaxK Lb w (p + s); set Kc := gcMaxK Lc v (p + s)
  set jb := Lb.length - Kb; set jc := Lc.length - Kc
  have hcb : minSum Lb Kb + maxSum Lb jb = Lb.sum := minSum_add_maxSum_compl Lb hb_sp.1
  have hcc : minSum Lc Kc + maxSum Lc jc = Lc.sum := minSum_add_maxSum_compl Lc hc_sp.1
  change minSum Lb Kb + 1 = p + s at hrb
  change minSum Lc Kc + 1 = p + s at hrc
  have hmb := hLb_max_ge jb (by omega)
  have hmc := hLc_max_ge jc (by omega)
  have hjb_s : maxSum Lb jb + w = q := by omega
  have hjc_s : maxSum Lc jc + v = q + 1 := by omega
  have hsum_j : jb + jc = q - 2 := by omega
  by_cases hw4 : 4 ≤ w
  · have h3 := Nat.mul_le_mul_right jb (by omega : 3 ≤ w - 1)
    have h4 := Nat.mul_le_mul_right jc (by omega : 2 ≤ v - 1)
    omega
  · have h3 := Nat.mul_le_mul_right jb (by omega : 2 ≤ w - 1)
    have h4 := Nat.mul_le_mul_right jc (by omega : 3 ≤ v - 1)
    omega

private lemma s12_spread1_ge7_jump_aux {d p q s w v d1 : ℕ} {Lb Lc : List ℕ}
    (hq3 : 3 ≤ q) (hp4 : 4 ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hnq3 : ¬ (q = 3 ∧ (w = 3 ∨ v = 3)))
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLc_pos : ∀ y ∈ Lc, 1 ≤ y)
    (hLb_le : ∀ x ∈ Lb, x ≤ w) (hLc_le : ∀ y ∈ Lc, y ≤ v)
    (hLb_ge : ∀ x ∈ Lb, w - 1 ≤ x) (hLc_ge : ∀ y ∈ Lc, v - 1 ≤ y)
    (hw1_Lb : w - 1 ∈ Lb) (hv1_Lc : v - 1 ∈ Lc)
    (hLb_len1 : 1 ≤ Lb.length) (hLc_len2 : 2 ≤ Lc.length)
    (hlen : Lb.length + Lc.length + 5 = p + q)
    (hLb_sum : Lb.sum + w + 1 = d) (hLc_sum : Lc.sum + v = d)
    (hLb_max_ge : ∀ k ≤ Lb.length, (w - 1) * k ≤ maxSum Lb k)
    (hLc_max_ge : ∀ k ≤ Lc.length, (v - 1) * k ≤ maxSum Lc k)
    (hLc_max_ge_v3 : v = 3 → ∀ k, 1 ≤ k → k ≤ Lc.length → 2 * k + 1 ≤ maxSum Lc k)
    (hhi : p - 3 ≤ gcMaxK Lb w (p + s) + gcMaxK Lc v (p + s))
    (hd1_lo : p ≤ d1) (hd1_hi : d1 ≤ p + s)
    (hmax : d1 < p + s → ¬ (gcMinK Lb w (d1 + 1) + gcMinK Lc v (d1 + 1) ≤ p - 3))
    (hreach : ¬ (p - 3 ≤ gcMaxK Lb w d1 + gcMaxK Lc v d1)) :
    gcMaxK Lb w d1 + 1 ≤ Lb.length ∧ gcMaxK Lc v d1 + 1 ≤ Lc.length ∧
    gcMaxK Lb w d1 + gcMaxK Lc v d1 = p - 4 ∧
    minSum Lb (gcMaxK Lb w d1 + 1) = d1 ∧ minSum Lc (gcMaxK Lc v d1 + 1) = d1 ∧
    d1 + 2 ≤ p + s := by
  set Kb := gcMaxK Lb w d1; set Kc := gcMaxK Lc v d1
  have hd1_lt : d1 < p + s := by
    by_contra hge; have heq : d1 = p + s := by omega
    subst heq; exact hreach hhi
  have hgt1 : p - 2 ≤ gcMinK Lb w (d1 + 1) + gcMinK Lc v (d1 + 1) := by
    have := hmax hd1_lt; clear * - this hp4; omega
  have hb_step := gcMinK_step_le hLb_pos (w := w) (t := d1) (by clear * - hd1_lt hq3 hpqs hLb_sum hw3; omega)
  have hc_step := gcMinK_step_le hLc_pos (w := v) (t := d1) (by clear * - hd1_lt hq3 hpqs hLc_sum hv3; omega)
  have hb_leM : gcMinK Lb w d1 ≤ Kb :=
    gcMinK_le_gcMaxK hsb hLb_pos hLb_le (w := w) (t := d1)
      (by omega) (by omega) (by clear * - hd1_lt hq3 hpqs hLb_sum hw3; omega) (Or.inr ⟨w - 1, hw1_Lb, by omega⟩)
  have hc_leM : gcMinK Lc v d1 ≤ Kc :=
    gcMinK_le_gcMaxK hsc hLc_pos hLc_le (w := v) (t := d1)
      (by omega) (by omega) (by clear * - hd1_lt hq3 hpqs hLc_sum hv3; omega) (Or.inr ⟨v - 1, hv1_Lc, by omega⟩)
  have hsum_K : Kb + Kc = p - 4 := by
    clear * - hreach hgt1 hb_step hc_step hb_leM hc_leM hp4; omega
  have hmb1_eq : gcMinK Lb w (d1 + 1) = Kb + 1 := by
    clear * - hreach hgt1 hb_step hc_step hb_leM hc_leM hp4; omega
  have hmc1_eq : gcMinK Lc v (d1 + 1) = Kc + 1 := by
    clear * - hreach hgt1 hb_step hc_step hb_leM hc_leM hp4; omega
  have hmb1_sp := gcMinK_spec (L := Lb) (w := w) (t := d1 + 1) (by clear * - hd1_lt hq3 hpqs hLb_sum hw3; omega)
  have hmc1_sp := gcMinK_spec (L := Lc) (w := v) (t := d1 + 1) (by clear * - hd1_lt hq3 hpqs hLc_sum hv3; omega)
  have hKb1_le : Kb + 1 ≤ Lb.length := by rw [← hmb1_eq]; exact hmb1_sp.1
  have hKc1_le : Kc + 1 ≤ Lc.length := by rw [← hmc1_eq]; exact hmc1_sp.1
  have hLb_max_d1 : maxSum Lb Kb + (w - 1) = d1 := by
    have h1 := hmb1_sp.2.2 Kb (by rw [hmb1_eq]; omega)
    have h2 := (gcMinK_spec (L := Lb) (w := w) (t := d1) (by clear * - hd1_lt hq3 hpqs hLb_sum hw3; omega)).2.1
    have h3 := maxSum_mono Lb hb_leM
    clear * - h1 h2 h3; omega
  have hLc_max_d1 : maxSum Lc Kc + (v - 1) = d1 := by
    have h1 := hmc1_sp.2.2 Kc (by rw [hmc1_eq]; omega)
    have h2 := (gcMinK_spec (L := Lc) (w := v) (t := d1) (by clear * - hd1_lt hq3 hpqs hLc_sum hv3; omega)).2.1
    have h3 := maxSum_mono Lc hc_leM
    clear * - h1 h2 h3; omega
  have hb_max_sp := gcMaxK_spec (L := Lb) (w := w) (t := d1) (by omega) (by omega)
    (by clear * - hd1_lt hq3 hpqs hLb_sum hw3; omega)
  have hc_max_sp := gcMaxK_spec (L := Lc) (w := v) (t := d1) (by omega) (by omega)
    (by clear * - hd1_lt hq3 hpqs hLc_sum hv3; omega)
  have hLb_min_ge : d1 ≤ minSum Lb (Kb + 1) := by
    have := hb_max_sp.2.2 (Kb + 1) hKb1_le (by omega); clear * - this; omega
  have hLc_min_ge : d1 ≤ minSum Lc (Kc + 1) := by
    have := hc_max_sp.2.2 (Kc + 1) hKc1_le (by omega); clear * - this; omega
  have hLb0 : Lb[0]'(by omega) = w - 1 := by
    rcases List.mem_iff_getElem.mp hw1_Lb with ⟨i, hi, hval⟩
    have h1 := list_getElem_mono_of_pairwise hsb (Nat.zero_le i) hi
    have h2 := hLb_ge Lb[0] (List.getElem_mem (by omega)); clear * - h1 h2 hval; omega
  have hLc0 : Lc[0]'(by omega) = v - 1 := by
    rcases List.mem_iff_getElem.mp hv1_Lc with ⟨i, hi, hval⟩
    have h1 := list_getElem_mono_of_pairwise hsc (Nat.zero_le i) hi
    have h2 := hLc_ge Lc[0] (List.getElem_mem (by omega)); clear * - h1 h2 hval; omega
  have hLb_min_eq : minSum Lb (Kb + 1) = d1 := by
    have hstep_m : minSum Lb (Kb + 1) = minSum Lb Kb + Lb[Kb]'(by omega) := by
      unfold minSum; rw [List.take_succ_eq_append_getElem (by omega), List.sum_append, List.sum_singleton]
    have hle_ms := minSum_le_maxSum hsb (by omega : Kb ≤ Lb.length)
    have hle_w := hLb_le Lb[Kb] (List.getElem_mem (by omega))
    by_contra hne
    have heq_ms : minSum Lb Kb = maxSum Lb Kb := by
      clear * - hLb_min_ge hLb_max_d1 hstep_m hle_ms hle_w hne hw3; omega
    have heq_w : Lb[Kb]'(by omega) = w := by
      clear * - hLb_min_ge hLb_max_d1 hstep_m hle_ms hle_w hne hw3; omega
    by_cases hKb0 : Kb = 0
    · have h0 : Lb[0]'(by omega) = w := by simpa [hKb0] using heq_w
      clear * - h0 hLb0 hw3; omega
    · have hall := stt_all_eq_of_minSum_eq_maxSum hsb (by omega) (by omega) heq_ms
      have := hall w (heq_w ▸ List.getElem_mem (by omega))
      clear * - this hLb0 hw3; omega
  have hLc_min_eq : minSum Lc (Kc + 1) = d1 := by
    have hstep_m : minSum Lc (Kc + 1) = minSum Lc Kc + Lc[Kc]'(by omega) := by
      unfold minSum; rw [List.take_succ_eq_append_getElem (by omega), List.sum_append, List.sum_singleton]
    have hle_ms := minSum_le_maxSum hsc (by omega : Kc ≤ Lc.length)
    have hle_v := hLc_le Lc[Kc] (List.getElem_mem (by omega))
    by_contra hne
    have heq_ms : minSum Lc Kc = maxSum Lc Kc := by
      clear * - hLc_min_ge hLc_max_d1 hstep_m hle_ms hle_v hne hv3; omega
    have heq_v : Lc[Kc]'(by omega) = v := by
      clear * - hLc_min_ge hLc_max_d1 hstep_m hle_ms hle_v hne hv3; omega
    by_cases hKc0 : Kc = 0
    · have h0 : Lc[0]'(by omega) = v := by simpa [hKc0] using heq_v
      clear * - h0 hLc0 hv3; omega
    · have hall := stt_all_eq_of_minSum_eq_maxSum hsc (by omega) (by omega) heq_ms
      have := hall v (heq_v ▸ List.getElem_mem (by omega))
      clear * - this hLc0 hv3; omega
  have hd1_le2 : d1 + 2 ≤ p + s := by
    by_contra hgt
    have hd1_eq : d1 = p + s - 1 := by clear * - hgt hd1_lt; omega
    set jb := Lb.length - (Kb + 1); set jc := Lc.length - (Kc + 1)
    have hcb : minSum Lb (Kb + 1) + maxSum Lb jb = Lb.sum := minSum_add_maxSum_compl Lb hKb1_le
    have hcc : minSum Lc (Kc + 1) + maxSum Lc jc = Lc.sum := minSum_add_maxSum_compl Lc hKc1_le
    have hmb := hLb_max_ge jb (by clear * - hKb1_le; omega)
    have hmc := hLc_max_ge jc (by clear * - hKc1_le; omega)
    have hjb_s : maxSum Lb jb + w = q := by
      clear * - hcb hLb_min_eq hd1_eq hLb_sum hpqs hs1 hp4; omega
    have hjc_s : maxSum Lc jc + v = q + 1 := by
      clear * - hcc hLc_min_eq hd1_eq hLc_sum hpqs hs1 hp4; omega
    have hsum_j : jb + jc = q - 3 := by
      clear * - hlen hsum_K hKb1_le hKc1_le hp4 hq3; omega
    by_cases hw4 : 4 ≤ w
    · have h3 := Nat.mul_le_mul_right jb (by omega : 3 ≤ w - 1)
      have h4 := Nat.mul_le_mul_right jc (by omega : 2 ≤ v - 1)
      have hq4 : q ≤ 4 := by clear * - hmb hmc h3 h4 hjb_s hjc_s hsum_j hw4 hv3 hq3; omega
      by_cases hq3' : q = 3
      · clear * - hmb h3 hjb_s hw4 hq3'; omega
      · have hq4_eq : q = 4 := by clear * - hq4 hq3 hq3'; omega
        have hjc1 : jc = 1 := by clear * - hmb h3 hjb_s hsum_j hw4 hq4_eq; omega
        have hv3_eq : v = 3 := by
          by_contra hne
          have h4' := Nat.mul_le_mul_right jc (by omega : 3 ≤ v - 1)
          clear * - hmc h4' hjc_s hjc1 hv3 hne hq4_eq; omega
        have hmc3 := hLc_max_ge_v3 hv3_eq 1 le_rfl (by clear * - hLc_len2; omega)
        rw [hjc1] at hjc_s
        clear * - hmc3 hjc_s hv3_eq hq4_eq; omega
    · have hw3_eq : w = 3 := by clear * - hw3 hw4; omega
      have h3 := Nat.mul_le_mul_right jb (by omega : 2 ≤ w - 1)
      have h4 := Nat.mul_le_mul_right jc (by omega : 3 ≤ v - 1)
      have hq3_eq : q = 3 := by
        clear * - hmb hmc h3 h4 hjb_s hjc_s hsum_j hw3_eq hwv7 hq3; omega
      exact hnq3 ⟨hq3_eq, Or.inl hw3_eq⟩
  exact ⟨hKb1_le, hKc1_le, hsum_K, hLb_min_eq, hLc_min_eq, hd1_le2⟩

private lemma s12_spread1_ge7_jump {d p q s w v d1 : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hq3 : 3 ≤ q) (hp4 : 4 ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (ha_eq : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hb_eq : b = w ::ₘ 1 ::ₘ (Lb : Multiset ℕ)) (hc_eq : c = v ::ₘ (Lc : Multiset ℕ))
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hnq3 : ¬ (q = 3 ∧ (w = 3 ∨ v = 3)))
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLc_pos : ∀ y ∈ Lc, 1 ≤ y)
    (hLb_le : ∀ x ∈ Lb, x ≤ w) (hLc_le : ∀ y ∈ Lc, y ≤ v)
    (hLb_ge : ∀ x ∈ Lb, w - 1 ≤ x) (hLc_ge : ∀ y ∈ Lc, v - 1 ≤ y)
    (hw1_Lb : w - 1 ∈ Lb) (hv1_Lc : v - 1 ∈ Lc)
    (hLb_len1 : 1 ≤ Lb.length) (hLc_len2 : 2 ≤ Lc.length)
    (hlen : Lb.length + Lc.length + 5 = p + q)
    (hLb_sum : Lb.sum + w + 1 = d) (hLc_sum : Lc.sum + v = d)
    (hLb_max_ge : ∀ k ≤ Lb.length, (w - 1) * k ≤ maxSum Lb k)
    (hLc_max_ge : ∀ k ≤ Lc.length, (v - 1) * k ≤ maxSum Lc k)
    (hLc_max_ge_v3 : v = 3 → ∀ k, 1 ≤ k → k ≤ Lc.length → 2 * k + 1 ≤ maxSum Lc k)
    (hhi : p - 3 ≤ gcMaxK Lb w (p + s) + gcMaxK Lc v (p + s))
    (hd1_lo : p ≤ d1) (hd1_hi : d1 ≤ p + s)
    (hmax : d1 < p + s → ¬ (gcMinK Lb w (d1 + 1) + gcMinK Lc v (d1 + 1) ≤ p - 3))
    (hreach : ¬ (p - 3 ≤ gcMaxK Lb w d1 + gcMaxK Lc v d1)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases s12_spread1_ge7_jump_aux hq3 hp4 hs1 hpqs hw3 hv3 hwv7 hnq3 hsb hsc
      hLb_pos hLc_pos hLb_le hLc_le hLb_ge hLc_ge hw1_Lb hv1_Lc hLb_len1 hLc_len2
      hlen hLb_sum hLc_sum hLb_max_ge hLc_max_ge hLc_max_ge_v3 hhi hd1_lo hd1_hi hmax hreach with
    ⟨hKb1_le, hKc1_le, hsum_K, hLb_min_eq, hLc_min_eq, hd1_le2⟩
  set Kb := gcMaxK Lb w d1; set Kc := gcMaxK Lc v d1
  set b_bot : Multiset ℕ := (Lb.take (Kb + 1) : Multiset ℕ)
  set b_top : Multiset ℕ := (Lb.drop (Kb + 1) : Multiset ℕ)
  set c_bot : Multiset ℕ := (Lc.take (Kc + 1) : Multiset ℕ)
  set c_top : Multiset ℕ := (Lc.drop (Kc + 1) : Multiset ℕ)
  have hLb_sp : (Lb : Multiset ℕ) = b_top + b_bot := by
    dsimp only [b_top, b_bot]
    rw [add_comm, Multiset.coe_add, List.take_append_drop]
  have hLc_sp : (Lc : Multiset ℕ) = c_top + c_bot := by
    dsimp only [c_top, c_bot]
    rw [add_comm, Multiset.coe_add, List.take_append_drop]
  have hbb_sum : b_bot.sum = d1 := by simpa [b_bot, minSum] using hLb_min_eq
  have hcb_sum : c_bot.sum = d1 := by simpa [c_bot, minSum] using hLc_min_eq
  have hbt_sum : b_top.sum + d1 = Lb.sum := by
    have h := congrArg Multiset.sum hLb_sp
    simp only [Multiset.sum_coe, Multiset.sum_add, hbb_sum] at h
    clear * - h; omega
  have hct_sum : c_top.sum + d1 = Lc.sum := by
    have h := congrArg Multiset.sum hLc_sp
    simp only [Multiset.sum_coe, Multiset.sum_add, hcb_sum] at h
    clear * - h; omega
  have hbb_c : b_bot.card = Kb + 1 := by
    simp only [b_bot, Multiset.coe_card, List.length_take]; clear * - hKb1_le; omega
  have hcb_c : c_bot.card = Kc + 1 := by
    simp only [c_bot, Multiset.coe_card, List.length_take]; clear * - hKc1_le; omega
  have hbt_c : b_top.card = Lb.length - (Kb + 1) := by
    simp only [b_top, Multiset.coe_card, List.length_drop]
  have hct_c : c_top.card = Lc.length - (Kc + 1) := by
    simp only [c_top, Multiset.coe_card, List.length_drop]
  have hres := sh_glue_leaf2 (d := d) (d1 := d - d1 - 2) (f1 := q) (f2 := p) (s := s)
    (w := w) (v := v) (w1 := w - 1) (w2 := 1) (v1 := v - 2) (v2 := 2)
    (b1 := b_top) (b2 := 1 ::ₘ b_bot) (c1 := c_top) (c2 := c_bot)
    hq3 (by clear * - hp4; omega) (by clear * - hpqs; omega)
    (by clear * - hpqs hd1_le2; omega) (by clear * - hpqs hd1_lo; omega)
    (by clear * - hw3; omega) le_rfl (by clear * - hv3; omega) (by omega)
    (by clear * - hw3 hv3 hwv7; omega) (by omega)
    (fun x hx => hLb_pos x (List.mem_of_mem_drop (Multiset.mem_coe.mp hx)))
    (fun x hx => by
      rcases Multiset.mem_cons.mp hx with rfl | hx'
      · omega
      · exact hLb_pos x (List.mem_of_mem_take (Multiset.mem_coe.mp hx')))
    (fun y hy => hLc_pos y (List.mem_of_mem_drop (Multiset.mem_coe.mp hy)))
    (fun y hy => hLc_pos y (List.mem_of_mem_take (Multiset.mem_coe.mp hy)))
    (by clear * - hbt_sum hLb_sum hw3 hpqs hd1_le2 hq3; omega)
    (by clear * - hct_sum hLc_sum hv3 hpqs hd1_le2 hq3; omega)
    (by simp only [Multiset.sum_cons, hbb_sum]; clear * - hpqs hd1_le2 hq3; omega)
    (by clear * - hcb_sum hpqs hd1_le2 hq3; omega)
    (by clear * - hw3; omega) (by clear * - hv3; omega)
    (by clear * - hbt_c hct_c hlen hsum_K hKb1_le hKc1_le hp4 hq3; omega)
    (by simp only [Multiset.card_cons, hbb_c, hcb_c]; clear * - hsum_K hp4; omega)
    (Or.inl (Multiset.mem_cons_self 1 b_bot))
  exact h2_real_cast rfl (by rw [ha_eq, Multiset.cons_swap])
    (by rw [hb_eq, hLb_sp, Multiset.add_cons]) (by rw [hc_eq, hLc_sp]) hres

private lemma s12_spread1_ge7_try {d p q s w v d0 : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hq3 : 3 ≤ q) (hp4 : 4 ≤ p) (hpqs : p + q + s = d)
    (ha_eq : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hb_eq : b = w ::ₘ 1 ::ₘ (Lb : Multiset ℕ)) (hc_eq : c = v ::ₘ (Lc : Multiset ℕ))
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLc_pos : ∀ y ∈ Lc, 1 ≤ y)
    (hLb_le : ∀ x ∈ Lb, x ≤ w) (hLc_le : ∀ y ∈ Lc, y ≤ v)
    (hnot_all_b : Lb = [] ∨ ∃ x ∈ Lb, x < w) (hnot_all_c : Lc = [] ∨ ∃ y ∈ Lc, y < v)
    (hgb : maxGapOk (w - 2) Lb) (hgc : maxGapOk (v - 2) Lc)
    (hlen : Lb.length + Lc.length + 5 = p + q)
    (hLb_sum : Lb.sum + w + 1 = d) (hLc_sum : Lc.sum + v = d)
    (h0l : p ≤ d0) (h0h : d0 ≤ p + s)
    (h0m : gcMinK Lb w d0 + gcMinK Lc v d0 ≤ p - 3)
    (h0M : p - 3 ≤ gcMaxK Lb w d0 + gcMaxK Lc v d0)
    (hnlt : gcMinK Lb w d0 + gcMinK Lc v d0 = p - 3 →
      d0 < maxSum Lb (gcMinK Lb w d0) + (w - 1) ∨
      d0 < maxSum Lc (gcMinK Lc v d0) + (v - 1))
    (hnrt : gcMaxK Lb w d0 + gcMaxK Lc v d0 = p - 3 →
      minSum Lb (gcMaxK Lb w d0) + 1 < d0 ∨
      minSum Lc (gcMaxK Lc v d0) + 1 < d0) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h2_gc_shift_point (sb := 0) (sc := 0) (d2 := d0) (target := p - 3)
      hsb hsc hLb_pos hLc_pos hLb_le hLc_le hnot_all_b hnot_all_c hgb hgc
      hw3 hv3 (by omega) (by omega) (by omega) (by omega)
      (by simpa using h0m) (by simpa using h0M) (by simpa using hnlt) (by simpa using hnrt) with
    ⟨b2, b1, c2, c1, w2, w1, v2, v1, hspb, hspc, hcard1, hwb, hvc, hww, hvv,
      hw2, hw1, hv2, hv1, hwv2, hwv1⟩
  have hb1p : ∀ x ∈ b1, 1 ≤ x := fun x hx => hLb_pos x (Multiset.mem_coe.mp (hspb.symm ▸ Multiset.mem_add.mpr (Or.inr hx)))
  have hb2p : ∀ x ∈ (1 ::ₘ b2), 1 ≤ x := fun x hx => by
    rcases Multiset.mem_cons.mp hx with rfl | hx2
    · omega
    · exact hLb_pos x (Multiset.mem_coe.mp (hspb.symm ▸ Multiset.mem_add.mpr (Or.inl hx2)))
  have hc1p : ∀ y ∈ c1, 1 ≤ y := fun y hy => hLc_pos y (Multiset.mem_coe.mp (hspc.symm ▸ Multiset.mem_add.mpr (Or.inr hy)))
  have hc2p : ∀ y ∈ c2, 1 ≤ y := fun y hy => hLc_pos y (Multiset.mem_coe.mp (hspc.symm ▸ Multiset.mem_add.mpr (Or.inl hy)))
  have hbs : b2.sum + b1.sum = Lb.sum := by have := congrArg Multiset.sum hspb; simp at this; omega
  have hcs : c2.sum + c1.sum = Lc.sum := by have := congrArg Multiset.sum hspc; simp at this; omega
  have hbc : b2.card + b1.card = Lb.length := by have := congrArg Multiset.card hspb; simp at this; omega
  have hcc : c2.card + c1.card = Lc.length := by have := congrArg Multiset.card hspc; simp at this; omega
  have hres := sh_glue_leaf2 (d := d) (d1 := d0) (f1 := p) (f2 := q) (s := s)
    (w := w) (v := v) (w1 := w1) (w2 := w2) (v1 := v1) (v2 := v2)
    (b1 := b1) (b2 := 1 ::ₘ b2) (c1 := c1) (c2 := c2)
    (by omega) hq3 hpqs h0l h0h hw1 hw2 hv1 hv2 hwv1 hwv2
    hb1p hb2p hc1p hc2p (by simpa using hwb) (by simpa using hvc) (by simp; omega) (by omega)
    (by omega) (by omega) hcard1 (by simp; omega) (Or.inl (Multiset.mem_cons_self 1 b2))
  exact h2_real_cast rfl ha_eq.symm
    (by rw [hb_eq, hspb, add_comm b2 b1, Multiset.add_cons])
    (by rw [hc_eq, hspc, add_comm c2 c1]) hres

private lemma s12_spread1_ge7 {d p q s w v : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hd9 : 9 ≤ d) (hq3 : 3 ≤ q) (hqp : q ≤ p) (hp4 : 4 ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (ha_eq : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hb_eq : b = w ::ₘ 1 ::ₘ (Lb : Multiset ℕ)) (hc_eq : c = v ::ₘ (Lc : Multiset ℕ))
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hnq3 : ¬ (q = 3 ∧ (w = 3 ∨ v = 3)))
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLc_pos : ∀ y ∈ Lc, 1 ≤ y)
    (hLb_le : ∀ x ∈ Lb, x ≤ w) (hLc_le : ∀ y ∈ Lc, y ≤ v)
    (hLb_ge : ∀ x ∈ Lb, w - 1 ≤ x) (hLc_ge : ∀ y ∈ Lc, v - 1 ≤ y)
    (hw1_Lb : w - 1 ∈ Lb) (hv1_Lc : v - 1 ∈ Lc)
    (hLb_len1 : 1 ≤ Lb.length) (hLc_len2 : 2 ≤ Lc.length)
    (hlen : Lb.length + Lc.length + 5 = p + q)
    (hLb_sum : Lb.sum + w + 1 = d) (hLc_sum : Lc.sum + v = d)
    (hgb : maxGapOk (w - 2) Lb) (hgc : maxGapOk (v - 2) Lc)
    (hnot_all_b : Lb = [] ∨ ∃ x ∈ Lb, x < w) (hnot_all_c : Lc = [] ∨ ∃ y ∈ Lc, y < v)
    (hLb_max_ge : ∀ k ≤ Lb.length, (w - 1) * k ≤ maxSum Lb k)
    (hLc_max_ge : ∀ k ≤ Lc.length, (v - 1) * k ≤ maxSum Lc k)
    (hLc_max_ge_v3 : v = 3 → ∀ k, 1 ≤ k → k ≤ Lc.length → 2 * k + 1 ≤ maxSum Lc k) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hlo := s12_spread1_ge7_hlo hd9 hq3 hqp hs1 hpqs hw3 hv3 hwv7 hsb hsc hLb_le hLb_ge hw1_Lb
    hLb_len1 hLc_len2 hlen hLb_sum hLc_sum hLb_max_ge hLc_max_ge hLc_max_ge_v3
  have hleft := s12_spread1_ge7_hleft hd9 hq3 hqp hs1 hpqs hw3 hv3 hwv7 hsb hsc hLb_le hLb_ge
    hLb_len1 hLc_len2 hlen hLb_sum hLc_sum hLb_max_ge hLc_max_ge hLc_max_ge_v3
  have hhi := s12_spread1_ge7_hhi hq3 hp4 hs1 hpqs hw3 hv3 hwv7 hlen hLb_sum hLc_sum hLb_max_ge hLc_max_ge
  have hright := s12_spread1_ge7_hright hq3 hp4 hs1 hpqs hw3 hv3 hwv7 hlen hLb_sum hLc_sum hLb_max_ge hLc_max_ge
  let P : ℕ → Prop := fun d1 => gcMinK Lb w d1 + gcMinK Lc v d1 ≤ p - 3
  rcases exists_max_below (P := P) (a := p) (b := p + s) (by omega) hlo with
    ⟨d1, hd1_lo, hd1_hi, hP, hmax⟩
  by_cases hreach : p - 3 ≤ gcMaxK Lb w d1 + gcMaxK Lc v d1
  · by_cases hlt_bad : gcMinK Lb w d1 + gcMinK Lc v d1 = p - 3 ∧
        d1 = maxSum Lb (gcMinK Lb w d1) + (w - 1) ∧
        d1 = maxSum Lc (gcMinK Lc v d1) + (v - 1)
    · have hd1_gt : p < d1 := by
        by_contra hle; have heq : d1 = p := by omega
        subst heq; exact hleft hlt_bad.1 hlt_bad.2.1.symm hlt_bad.2.2.symm
      have hbm_p := gcMinK_mono (L := Lb) (w := w) (t₁ := d1 - 1) (t₂ := d1) (by omega) (by omega)
      have hcm_p := gcMinK_mono (L := Lc) (w := v) (t₁ := d1 - 1) (t₂ := d1) (by omega) (by omega)
      have hbm_sp := gcMinK_spec (L := Lb) (w := w) (t := d1) (by omega)
      have hcm_sp := gcMinK_spec (L := Lc) (w := v) (t := d1) (by omega)
      have hmb_le := minSum_le_maxSum hsb hbm_sp.1
      have hmc_le := minSum_le_maxSum hsc hcm_sp.1
      have hkbM_p : gcMinK Lb w d1 ≤ gcMaxK Lb w (d1 - 1) := by
        by_contra hgt
        have hsp := gcMaxK_spec (L := Lb) (w := w) (t := d1 - 1) (by omega) (by omega) (by omega)
        have := hsp.2.2 (gcMinK Lb w d1) hbm_sp.1 (by omega); omega
      have hkcM_p : gcMinK Lc v d1 ≤ gcMaxK Lc v (d1 - 1) := by
        by_contra hgt
        have hsp := gcMaxK_spec (L := Lc) (w := v) (t := d1 - 1) (by omega) (by omega) (by omega)
        have := hsp.2.2 (gcMinK Lc v d1) hcm_sp.1 (by omega); omega
      exact s12_spread1_ge7_try (d0 := d1 - 1) hq3 hp4 hpqs ha_eq hb_eq hc_eq hw3 hv3 hsb hsc
        hLb_pos hLc_pos hLb_le hLc_le hnot_all_b hnot_all_c hgb hgc hlen hLb_sum hLc_sum
        (by omega) (by omega) (by omega) (by omega)
        (fun heq_p => by
          have hb_e : gcMinK Lb w (d1 - 1) = gcMinK Lb w d1 := by omega
          left; rw [hb_e]; omega)
        (fun heq_p => by
          have hb_e : gcMaxK Lb w (d1 - 1) = gcMinK Lb w d1 := by omega
          have hc_e : gcMaxK Lc v (d1 - 1) = gcMinK Lc v d1 := by omega
          rw [hb_e, hc_e]
          by_cases hw4 : 4 ≤ w
          · left; omega
          · right; omega)
    · by_cases hrt_bad : gcMaxK Lb w d1 + gcMaxK Lc v d1 = p - 3 ∧
          minSum Lb (gcMaxK Lb w d1) + 1 = d1 ∧ minSum Lc (gcMaxK Lc v d1) + 1 = d1
      · have hd1_lt : d1 < p + s := by
          by_contra hge; have heq : d1 = p + s := by omega
          subst heq; exact hright hrt_bad.1 hrt_bad.2.1 hrt_bad.2.2
        have hb_max := gcMaxK_spec (L := Lb) (w := w) (t := d1) (by omega) (by omega) (by omega)
        have hc_max := gcMaxK_spec (L := Lc) (w := v) (t := d1) (by omega) (by omega) (by omega)
        have hmb := minSum_le_maxSum hsb hb_max.1
        have hmc := minSum_le_maxSum hsc hc_max.1
        have hbm1 : gcMinK Lb w (d1 + 1) ≤ gcMaxK Lb w d1 := by
          by_contra hgt; have := (gcMinK_spec (L := Lb) (w := w) (t := d1 + 1) (by omega)).2.2 (gcMaxK Lb w d1) (by omega); omega
        have hcm1 : gcMinK Lc v (d1 + 1) ≤ gcMaxK Lc v d1 := by
          by_contra hgt; have := (gcMinK_spec (L := Lc) (w := v) (t := d1 + 1) (by omega)).2.2 (gcMaxK Lc v d1) (by omega); omega
        exact False.elim (hmax hd1_lt (show P (d1 + 1) by dsimp only [P]; omega))
      · exact s12_spread1_ge7_try hq3 hp4 hpqs ha_eq hb_eq hc_eq hw3 hv3 hsb hsc
          hLb_pos hLc_pos hLb_le hLc_le hnot_all_b hnot_all_c hgb hgc hlen hLb_sum hLc_sum
          hd1_lo hd1_hi hP hreach
          (fun heq => by
            have h1 := (gcMinK_spec (L := Lb) (w := w) (t := d1) (by omega)).2.1
            have h2 := (gcMinK_spec (L := Lc) (w := v) (t := d1) (by omega)).2.1
            by_contra h; push Not at h; exact hlt_bad ⟨heq, by omega, by omega⟩)
          (fun heq => by
            have h1 := (gcMaxK_spec (L := Lb) (w := w) (t := d1) (by omega) (by omega) (by omega)).2.1
            have h2 := (gcMaxK_spec (L := Lc) (w := v) (t := d1) (by omega) (by omega) (by omega)).2.1
            by_contra h; push Not at h; exact hrt_bad ⟨heq, by omega, by omega⟩)
  · exact s12_spread1_ge7_jump hq3 hp4 hs1 hpqs ha_eq hb_eq hc_eq hw3 hv3 hwv7 hnq3
      hsb hsc hLb_pos hLc_pos hLb_le hLc_le hLb_ge hLc_ge hw1_Lb hv1_Lc hLb_len1 hLc_len2
      hlen hLb_sum hLc_sum hLb_max_ge hLc_max_ge hLc_max_ge_v3 hhi hd1_lo hd1_hi hmax hreach

/-- `S2`: Full one-sided spread-1 solver (`1 ∈ b, 1 ∉ c`, neither const+1, not `K1`). -/
private lemma s12_spread1 {d p q s w v : ℕ} {a b c : Multiset ℕ}
    (hd9 : 9 ≤ d) (hq3 : 3 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (ha_eq : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hb : Branch d b) (hc : Branch d c) (_hb3 : 3 ≤ b.card) (hc3 : 3 ≤ c.card)
    (hr3b : 1 ≤ (b.filter (3 ≤ ·)).card) (hr3c : 1 ≤ (c.filter (3 ≤ ·)).card)
    (hbc_card : b.card + c.card = p + q - 2)
    (h1b : 1 ∈ b) (h1nc : 1 ∉ c)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v)
    (hb_sp : ∀ x ∈ b.erase 1, x = w ∨ x = w - 1)
    (hc_sp : ∀ y ∈ c, y = v ∨ y = v - 1)
    (hncb : ¬ (∃ w0, 3 ≤ w0 ∧ ∀ x ∈ b, x = w0 ∨ x = 1))
    (hncc : ¬ (∃ v0, 3 ≤ v0 ∧ ∀ y ∈ c, y = v0 ∨ y = 1))
    (hnot_k1 : ¬ ((∀ y ∈ c, y ≤ 3) ∧ c.count 3 = 1)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hw_in : w ∈ b.erase 1 := by
    by_contra hno
    have hall : ∀ x ∈ b, x = w - 1 ∨ x = 1 := fun x hx => by
      by_cases h1 : x = 1
      · right; exact h1
      · rcases hb_sp x ((Multiset.mem_erase_of_ne h1).mpr hx) with rfl | rfl
        · exact False.elim (hno ((Multiset.mem_erase_of_ne h1).mpr hx))
        · left; rfl
    by_cases hw4 : 4 ≤ w
    · exact hncb ⟨w - 1, by omega, hall⟩
    · have hne : b.filter (3 ≤ ·) ≠ 0 := by intro h; rw [h] at hr3b; simp at hr3b
      rcases Multiset.exists_mem_of_ne_zero hne with ⟨x, hx⟩
      have hx3 := (Multiset.mem_filter.mp hx).2
      rcases hall x (Multiset.mem_filter.mp hx).1 with h | h <;> omega
  have hw1_in : w - 1 ∈ b.erase 1 := by
    by_contra hno
    apply hncb; refine ⟨w, hw3, fun x hx => ?_⟩
    by_cases h1 : x = 1
    · right; exact h1
    · rcases hb_sp x ((Multiset.mem_erase_of_ne h1).mpr hx) with rfl | rfl
      · left; rfl
      · exact False.elim (hno ((Multiset.mem_erase_of_ne h1).mpr hx))
  have hv_in : v ∈ c := by
    by_contra hno
    have hall : ∀ y ∈ c, y = v - 1 := fun y hy => by
      rcases hc_sp y hy with rfl | rfl
      · exact False.elim (hno hy)
      · rfl
    by_cases hv4 : 4 ≤ v
    · exact hncc ⟨v - 1, by omega, fun y hy => Or.inl (hall y hy)⟩
    · have hne : c.filter (3 ≤ ·) ≠ 0 := by intro h; rw [h] at hr3c; simp at hr3c
      rcases Multiset.exists_mem_of_ne_zero hne with ⟨y, hy⟩
      have hy3 := (Multiset.mem_filter.mp hy).2
      have := hall y (Multiset.mem_filter.mp hy).1; omega
  have hv1_in : v - 1 ∈ c := by
    by_contra hno
    apply hncc; refine ⟨v, hv3, fun y hy => ?_⟩
    rcases hc_sp y hy with rfl | rfl
    · left; rfl
    · exact False.elim (hno hy)
  by_cases h33 : w = 3 ∧ v = 3
  · rcases h33 with ⟨rfl, rfl⟩
    have hc_c3_ge2 : 2 ≤ c.count 3 := by
      have hpos : 1 ≤ c.count 3 := Multiset.count_pos.mpr hv_in
      by_contra hlt
      apply hnot_k1
      refine ⟨fun y hy => by rcases hc_sp y hy with rfl | rfl <;> omega, by omega⟩
    exact s12_spread1_33 hd9 hq3 hqp hs1 hpqs ha_eq hb hc hbc_card h1b h1nc hb_sp hc_sp
      (Multiset.mem_of_mem_erase hw1_in) (Multiset.mem_of_mem_erase hw_in) hv1_in hc_c3_ge2
  · have hwv7 : 7 ≤ w + v := by omega
    by_cases hq3_3 : q = 3 ∧ (w = 3 ∨ v = 3)
    · rcases hq3_3 with ⟨hq_eq, hw_or_v⟩
      subst hq_eq
      rcases hw_or_v with rfl | rfl
      · exact s12_spread1_q3_w3 (by omega) hs1 hpqs ha_eq hb hc hbc_card h1b (by omega) hw_in hw1_in hv_in hv1_in
      · exact s12_spread1_q3_v3 (by omega) hs1 hpqs ha_eq hb hc hbc_card h1b (by omega) hw_in hv_in hv1_in
    · set Lb := ((b.erase 1).erase w).sort (· ≤ ·)
      set Lc := (c.erase v).sort (· ≤ ·)
      have hsb : Lb.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
      have hsc : Lc.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
      have hLb_coe : (Lb : Multiset ℕ) = (b.erase 1).erase w := Multiset.sort_eq ((b.erase 1).erase w) (· ≤ ·)
      have hLc_coe : (Lc : Multiset ℕ) = c.erase v := Multiset.sort_eq (c.erase v) (· ≤ ·)
      have hb_eq : b = w ::ₘ 1 ::ₘ (Lb : Multiset ℕ) := by
        rw [hLb_coe, Multiset.cons_swap, Multiset.cons_erase hw_in, Multiset.cons_erase h1b]
      have hc_eq : c = v ::ₘ (Lc : Multiset ℕ) := by
        rw [hLc_coe]; exact (Multiset.cons_erase hv_in).symm
      have hLb_val : ∀ x ∈ Lb, x = w ∨ x = w - 1 := fun x hx =>
        hb_sp x (Multiset.mem_of_mem_erase (hLb_coe ▸ Multiset.mem_coe.mpr hx))
      have hLc_val : ∀ y ∈ Lc, y = v ∨ y = v - 1 := fun y hy =>
        hc_sp y (Multiset.mem_of_mem_erase (hLc_coe ▸ Multiset.mem_coe.mpr hy))
      have hLb_pos : ∀ x ∈ Lb, 1 ≤ x := fun x hx => by rcases hLb_val x hx with rfl | rfl <;> omega
      have hLc_pos : ∀ y ∈ Lc, 1 ≤ y := fun y hy => by rcases hLc_val y hy with rfl | rfl <;> omega
      have hLb_le : ∀ x ∈ Lb, x ≤ w := fun x hx => by rcases hLb_val x hx with rfl | rfl <;> omega
      have hLc_le : ∀ y ∈ Lc, y ≤ v := fun y hy => by rcases hLc_val y hy with rfl | rfl <;> omega
      have hLb_ge : ∀ x ∈ Lb, w - 1 ≤ x := fun x hx => by rcases hLb_val x hx with rfl | rfl <;> omega
      have hLc_ge : ∀ y ∈ Lc, v - 1 ≤ y := fun y hy => by rcases hLc_val y hy with rfl | rfl <;> omega
      have hw1_Lb : w - 1 ∈ Lb := Multiset.mem_coe.mp (hLb_coe.symm ▸ (Multiset.mem_erase_of_ne (by omega : w - 1 ≠ w)).mpr hw1_in)
      have hv1_Lc : v - 1 ∈ Lc := Multiset.mem_coe.mp (hLc_coe.symm ▸ (Multiset.mem_erase_of_ne (by omega : v - 1 ≠ v)).mpr hv1_in)
      have hLb_len1 : 1 ≤ Lb.length := List.length_pos_of_mem hw1_Lb
      have hLc_len2 : 2 ≤ Lc.length := by have := congrArg Multiset.card hc_eq; simp at this; omega
      have hlen : Lb.length + Lc.length + 5 = p + q := by
        have hcb := congrArg Multiset.card hb_eq; have hcc := congrArg Multiset.card hc_eq
        simp only [Multiset.card_cons, Multiset.coe_card] at hcb hcc; omega
      have hLb_sum : Lb.sum + w + 1 = d := by have := congrArg Multiset.sum hb_eq; simp [hb.2.1] at this; omega
      have hLc_sum : Lc.sum + v = d := by have := congrArg Multiset.sum hc_eq; simp [hc.2.1] at this; omega
      have hp4 : 4 ≤ p := by omega
      have hgb : maxGapOk (w - 2) Lb := fun i hi => by
        have h1 := hLb_ge Lb[i] (List.getElem_mem (by omega))
        have h2 := hLb_le Lb[i + 1] (List.getElem_mem hi); omega
      have hgc : maxGapOk (v - 2) Lc := fun i hi => by
        have h1 := hLc_ge Lc[i] (List.getElem_mem (by omega))
        have h2 := hLc_le Lc[i + 1] (List.getElem_mem hi); omega
      have hnot_all_b : Lb = [] ∨ ∃ x ∈ Lb, x < w := Or.inr ⟨w - 1, hw1_Lb, by omega⟩
      have hnot_all_c : Lc = [] ∨ ∃ y ∈ Lc, y < v := Or.inr ⟨v - 1, hv1_Lc, by omega⟩
      have hLb_max_ge : ∀ k ≤ Lb.length, (w - 1) * k ≤ maxSum Lb k := fun k hk => by
        unfold maxSum
        have h := stt_list_sum_ge_mul (L := Lb.drop (Lb.length - k)) (M := w - 1)
          (fun x hx => hLb_ge x (List.mem_of_mem_drop hx))
        simp only [List.length_drop, show Lb.length - (Lb.length - k) = k by omega] at h; exact h
      have hLc_max_ge : ∀ k ≤ Lc.length, (v - 1) * k ≤ maxSum Lc k := fun k hk => by
        unfold maxSum
        have h := stt_list_sum_ge_mul (L := Lc.drop (Lc.length - k)) (M := v - 1)
          (fun y hy => hLc_ge y (List.mem_of_mem_drop hy))
        simp only [List.length_drop, show Lc.length - (Lc.length - k) = k by omega] at h; exact h
      have hLc_max_ge_v3 : v = 3 → ∀ k, 1 ≤ k → k ≤ Lc.length → 2 * k + 1 ≤ maxSum Lc k := fun hv3_eq k hk1 hkle => by
        have h3_Lc : 3 ∈ Lc := by
          by_contra h3
          apply hnot_k1
          refine ⟨fun y hy => by rcases hc_sp y hy with rfl | rfl <;> omega, ?_⟩
          rw [hc_eq, hv3_eq, Multiset.count_cons_self]
          have h0 : (Lc : Multiset ℕ).count 3 = 0 := Multiset.count_eq_zero.mpr (fun h => h3 (Multiset.mem_coe.mp h))
          omega
        unfold maxSum
        set top := Lc.drop (Lc.length - k)
        have htop_len : top.length = k := by simp [top]; omega
        have hlast : Lc[Lc.length - 1]'(by omega) = 3 := by
          rcases List.mem_iff_getElem.mp h3_Lc with ⟨i, hi, hval⟩
          have h1 := list_getElem_mono_of_pairwise hsc (by omega : i ≤ Lc.length - 1) (by omega)
          have h2 := hLc_le Lc[Lc.length - 1] (List.getElem_mem (by omega)); omega
        have h3_top : 3 ∈ top := by
          have hget : top[k - 1]'(by omega) = Lc[Lc.length - 1]'(by omega) := by
            simp only [top, List.getElem_drop]; congr 1; omega
          rw [← hlast, ← hget]; exact List.getElem_mem _
        have hperm := List.perm_cons_erase h3_top
        have hsum_r := stt_list_sum_ge_mul (L := top.erase 3) (M := 2)
          (fun y hy => by have := hLc_ge y (List.mem_of_mem_drop (List.mem_of_mem_erase hy)); omega)
        have hl := hperm.length_eq; have hs := hperm.sum_eq
        simp only [List.length_cons, List.sum_cons] at hl hs
        omega
      exact s12_spread1_ge7 hd9 hq3 hqp hp4 hs1 hpqs ha_eq hb_eq hc_eq hw3 hv3 hwv7 hq3_3
        hsb hsc hLb_pos hLc_pos hLb_le hLc_le hLb_ge hLc_ge hw1_Lb hv1_Lc hLb_len1 hLc_len2
        hlen hLb_sum hLc_sum hgb hgc hnot_all_b hnot_all_c hLb_max_ge hLc_max_ge hLc_max_ge_v3

-- Section 3: Const+1 with w = 3 and v = 3 (q >= 4, not K1, not K3)
-- =========================================================================

private lemma s34_sec3_bc_even_hlo {d p q s k m n r : ℕ} {Lb Lc : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hp_ev : p % 2 = 0)
    (hk2 : 2 ≤ k) (hm1 : 1 ≤ m) (hbsum : 3 * k + m = d)
    (hn2 : 2 ≤ n) (hr1 : 1 ≤ r) (hcsum : 3 * n + r = d)
    (hbc_card : (k + m) + (n + r) = p + q - 2)
    (hLb_eq : Lb = List.replicate m 1 ++ List.replicate (k - 1) 3)
    (hLc_eq : Lc = List.replicate r 1 ++ List.replicate (n - 1) 3)
    (hnot_k3 : ¬ (d = 13 ∧ p = 6 ∧ q = 6 ∧ k = 4 ∧ n = 4)) :
    gcMinK Lb 3 p + gcMinK Lc 3 p ≤ p - 3 := by
  have hLb_len : Lb.length = m + (k - 1) := by rw [hLb_eq]; simp
  have hLc_len : Lc.length = r + (n - 1) := by rw [hLc_eq]; simp
  have hLb_sum : Lb.sum = d - 3 := by rw [hLb_eq]; simp [List.sum_replicate, smul_eq_mul]; omega
  have hLc_sum : Lc.sum = d - 3 := by rw [hLc_eq]; simp [List.sum_replicate, smul_eq_mul]; omega
  set kb := gcMinK Lb 3 p; set kc := gcMinK Lc 3 p
  have hb_sp := gcMinK_spec (L := Lb) (w := 3) (t := p) (by omega)
  have hc_sp := gcMinK_spec (L := Lc) (w := 3) (t := p) (by omega)
  have hkb_le : kb ≤ Lb.length := hb_sp.1
  have hkc_le : kc ≤ Lc.length := hc_sp.1
  have hkb_b : 1 ≤ kb → 3 * kb ≤ p ∨ d - 3 + (kb - 1) ≤ Lb.length + p - 3 := fun h => by
    have hlt := hb_sp.2.2 (kb - 1) (by omega)
    have hms := sh_const1_list_maxSum m (k - 1) 3 (kb - 1) (by omega)
    rw [hLb_eq, hms] at hlt; split_ifs at hlt
    · left; clear * - hlt h; omega
    · right; clear * - hlt h hLb_len hbsum hk2 hm1 hpqs hq4 hqp hs1; omega
  have hkc_b : 1 ≤ kc → 3 * kc ≤ p ∨ d - 3 + (kc - 1) ≤ Lc.length + p - 3 := fun h => by
    have hlt := hc_sp.2.2 (kc - 1) (by omega)
    have hms := sh_const1_list_maxSum r (n - 1) 3 (kc - 1) (by omega)
    rw [hLc_eq, hms] at hlt; split_ifs at hlt
    · left; clear * - hlt h; omega
    · right; clear * - hlt h hLc_len hcsum hn2 hr1 hpqs hq4 hqp hs1; omega
  clear hb_sp hc_sp hLb_eq hLc_eq hLb_sum hLc_sum
  by_contra hgt; push Not at hgt
  by_cases hkb0 : kb = 0
  · rcases hkc_b (by omega) with h | h <;>
      (clear * - h hgt hkb0 hkb_le hkc_le hLb_len hLc_len hbc_card hbsum hcsum hk2 hm1 hn2 hr1 hpqs hq4 hqp hs1 hp_ev; omega)
  · by_cases hkc0 : kc = 0
    · rcases hkb_b (by omega) with h | h <;>
        (clear * - h hgt hkc0 hkb_le hkc_le hLb_len hLc_len hbc_card hbsum hcsum hk2 hm1 hn2 hr1 hpqs hq4 hqp hs1 hp_ev; omega)
    · rcases hkb_b (by omega) with hb1 | hb2
      · rcases hkc_b (by omega) with hc1 | hc2
        · have hp6 : p = 6 := by
            clear * - hb1 hc1 hgt hq4 hqp hp_ev hs1 hpqs hk2 hm1 hn2 hr1 hbsum hcsum hbc_card; omega
          have hq6 : q = 6 := by clear * - hp6 hq4 hqp hs1 hpqs hk2 hm1 hn2 hr1 hbsum hcsum hbc_card; omega
          have hd13 : d = 13 := by clear * - hp6 hq6 hs1 hpqs hk2 hm1 hn2 hr1 hbsum hcsum hbc_card; omega
          have hk4 : k = 4 := by clear * - hp6 hq6 hd13 hk2 hm1 hn2 hr1 hbsum hcsum hbc_card; omega
          have hn4 : n = 4 := by clear * - hp6 hq6 hd13 hk2 hm1 hn2 hr1 hbsum hcsum hbc_card; omega
          exact hnot_k3 ⟨hd13, hp6, hq6, hk4, hn4⟩
        · clear * - hb1 hc2 hgt hkb_le hkc_le hLb_len hLc_len hbc_card hbsum hcsum hk2 hm1 hn2 hr1 hpqs hq4 hqp hs1; omega
      · clear * - hb2 hgt hkb_le hkc_le hLb_len hLc_len hbc_card hbsum hcsum hk2 hm1 hn2 hr1 hpqs hq4 hqp hs1; omega

private lemma s34_sec3_bc_even_hhi {d p q s k m n r : ℕ} {Lb Lc : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hk2 : 2 ≤ k) (hm1 : 1 ≤ m) (hbsum : 3 * k + m = d)
    (hn2 : 2 ≤ n) (hr1 : 1 ≤ r) (hcsum : 3 * n + r = d)
    (hbc_card : (k + m) + (n + r) = p + q - 2)
    (hLb_eq : Lb = List.replicate m 1 ++ List.replicate (k - 1) 3)
    (hLc_eq : Lc = List.replicate r 1 ++ List.replicate (n - 1) 3) :
    p - 3 ≤ gcMaxK Lb 3 (p + s) + gcMaxK Lc 3 (p + s) := by
  have hLb_len : Lb.length = m + (k - 1) := by rw [hLb_eq]; simp
  have hLc_len : Lc.length = r + (n - 1) := by rw [hLc_eq]; simp
  have hLb_sum : Lb.sum = d - 3 := by rw [hLb_eq]; simp [List.sum_replicate, smul_eq_mul]; omega
  have hLc_sum : Lc.sum = d - 3 := by rw [hLc_eq]; simp [List.sum_replicate, smul_eq_mul]; omega
  have hb_sp := gcMaxK_spec (L := Lb) (w := 3) (t := p + s) (by omega) (by omega) (by omega)
  have hc_sp := gcMaxK_spec (L := Lc) (w := 3) (t := p + s) (by omega) (by omega) (by omega)
  set Kb := gcMaxK Lb 3 (p + s); set Kc := gcMaxK Lc 3 (p + s)
  set jb := Lb.length - Kb; set jc := Lc.length - Kc
  have hKb_le : Kb ≤ Lb.length := hb_sp.1
  have hKc_le : Kc ≤ Lc.length := hc_sp.1
  have hjb_b : 1 ≤ jb → 3 * jb ≤ q ∨ p + s + jb ≤ Lb.length + 2 := fun h => by
    have hgt := hb_sp.2.2 (Kb + 1) (by omega) (by omega)
    have hcomp := minSum_add_maxSum_compl Lb (k := Kb + 1) (by omega)
    rw [show Lb.length - (Kb + 1) = jb - 1 by omega] at hcomp
    have hms : maxSum Lb (jb - 1) = if jb - 1 ≤ k - 1 then 3 * (jb - 1) else 3 * (k - 1) + (jb - 1 - (k - 1)) := by
      rw [hLb_eq]; exact sh_const1_list_maxSum m (k - 1) 3 (jb - 1) (by omega)
    rw [hms] at hcomp; split_ifs at hcomp
    · left; clear * - hgt hcomp h hLb_sum hpqs hq4; omega
    · right; clear * - hgt hcomp h hLb_len hLb_sum hbsum hk2 hm1 hpqs hq4; omega
  have hjc_b : 1 ≤ jc → 3 * jc ≤ q ∨ p + s + jc ≤ Lc.length + 2 := fun h => by
    have hgt := hc_sp.2.2 (Kc + 1) (by omega) (by omega)
    have hcomp := minSum_add_maxSum_compl Lc (k := Kc + 1) (by omega)
    rw [show Lc.length - (Kc + 1) = jc - 1 by omega] at hcomp
    have hms : maxSum Lc (jc - 1) = if jc - 1 ≤ n - 1 then 3 * (jc - 1) else 3 * (n - 1) + (jc - 1 - (n - 1)) := by
      rw [hLc_eq]; exact sh_const1_list_maxSum r (n - 1) 3 (jc - 1) (by omega)
    rw [hms] at hcomp; split_ifs at hcomp
    · left; clear * - hgt hcomp h hLc_sum hpqs hq4; omega
    · right; clear * - hgt hcomp h hLc_len hLc_sum hcsum hn2 hr1 hpqs hq4; omega
  clear hb_sp hc_sp hLb_eq hLc_eq hLb_sum hLc_sum
  by_contra hlt; push Not at hlt
  by_cases hjb0 : jb = 0
  · rcases hjc_b (by omega) with h | h <;>
      (clear * - h hlt hjb0 hKb_le hKc_le hLb_len hLc_len hbc_card hbsum hcsum hk2 hm1 hn2 hr1 hpqs hq4 hqp hs1; omega)
  · by_cases hjc0 : jc = 0
    · rcases hjb_b (by omega) with h | h <;>
        (clear * - h hlt hjc0 hKb_le hKc_le hLb_len hLc_len hbc_card hbsum hcsum hk2 hm1 hn2 hr1 hpqs hq4 hqp hs1; omega)
    · rcases hjb_b (by omega) with hb1 | hb2
      · rcases hjc_b (by omega) with hc | hc <;>
          (clear * - hb1 hc hlt hKb_le hKc_le hLb_len hLc_len hbc_card hbsum hcsum hk2 hm1 hn2 hr1 hpqs hq4 hqp hs1; omega)
      · clear * - hb2 hlt hKb_le hKc_le hLb_len hLc_len hbc_card hbsum hcsum hk2 hm1 hn2 hr1 hpqs hq4 hqp hs1; omega

private lemma s34_sec3_bc_even_glue {d p q s k m n r d1 kb kc : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hpqs : p + q + s = d) (hp_ev : p % 2 = 0)
    (ha_eq : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hLb_def : Lb = List.replicate m 1 ++ List.replicate (k - 1) 3)
    (hLc_def : Lc = List.replicate r 1 ++ List.replicate (n - 1) 3)
    (hLb_coe : b = 3 ::ₘ (Lb : Multiset ℕ)) (hLc_coe : c = 3 ::ₘ (Lc : Multiset ℕ))
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLb_le : ∀ x ∈ Lb, x ≤ 3)
    (hLc_pos : ∀ y ∈ Lc, 1 ≤ y) (hLc_le : ∀ y ∈ Lc, y ≤ 3)
    (hLb_sum : Lb.sum = d - 3) (hLc_sum : Lc.sum = d - 3)
    (hlen : Lb.length + Lc.length + 4 = p + q)
    (hd1_lo : p ≤ d1) (hd1_hi : d1 ≤ p + s)
    (hkb_le : kb ≤ Lb.length) (hkc_le : kc ≤ Lc.length) (hkb_kc : kb + kc = p - 3)
    (hkb_lo : d1 ≤ maxSum Lb kb + 2) (hkb_hi : minSum Lb kb + 1 ≤ d1)
    (hkc_lo : d1 ≤ maxSum Lc kc + 2) (hkc_hi : minSum Lc kc + 1 ≤ d1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases discrete_ivt_sorted hsb (sh_maxGapOk_full (by omega) hLb_pos hLb_le) hkb_le
      (by omega : d1 - 2 ≤ d1 - 1) (by omega) (by omega) (Or.inr (Or.inr (by omega))) with
    ⟨b1, b2, hspb, hb1c, hb1_lo, hb1_hi⟩
  rcases discrete_ivt_sorted hsc (sh_maxGapOk_full (by omega) hLc_pos hLc_le) hkc_le
      (by omega : d1 - 2 ≤ d1 - 1) (by omega) (by omega) (Or.inr (Or.inr (by omega))) with
    ⟨c1, c2, hspc, hc1c, hc1_lo, hc1_hi⟩
  have hb1_mod : b1.sum % 2 = b1.card % 2 :=
    sh_const1_sub_mod (w := 3) (by omega) (fun x hx => by
      have hmem := Multiset.mem_coe.mp (hspb ▸ Multiset.mem_add.mpr (Or.inl hx))
      rw [hLb_def] at hmem; exact sh_const1_list_mem hmem)
  have hc1_mod : c1.sum % 2 = c1.card % 2 :=
    sh_const1_sub_mod (w := 3) (by omega) (fun y hy => by
      have hmem := Multiset.mem_coe.mp (hspc ▸ Multiset.mem_add.mpr (Or.inl hy))
      rw [hLc_def] at hmem; exact sh_const1_list_mem hmem)
  set w1 := d1 - b1.sum; set v1 := d1 - c1.sum
  have hwv_diff : (3 - w1) + 1 = (3 - v1) ∨ (3 - v1) + 1 = (3 - w1) := by
    clear * - hb1_mod hc1_mod hb1c hc1c hb1_lo hb1_hi hc1_lo hc1_hi hkb_kc hp_ev hq4 hqp; omega
  have hb1p : ∀ x ∈ b1, 1 ≤ x := fun x hx => hLb_pos x (Multiset.mem_coe.mp (hspb ▸ Multiset.mem_add.mpr (Or.inl hx)))
  have hb2p : ∀ x ∈ b2, 1 ≤ x := fun x hx => hLb_pos x (Multiset.mem_coe.mp (hspb ▸ Multiset.mem_add.mpr (Or.inr hx)))
  have hc1p : ∀ y ∈ c1, 1 ≤ y := fun y hy => hLc_pos y (Multiset.mem_coe.mp (hspc ▸ Multiset.mem_add.mpr (Or.inl hy)))
  have hc2p : ∀ y ∈ c2, 1 ≤ y := fun y hy => hLc_pos y (Multiset.mem_coe.mp (hspc ▸ Multiset.mem_add.mpr (Or.inr hy)))
  have hbs : b1.sum + b2.sum = Lb.sum := by have := congrArg Multiset.sum hspb; simp at this; omega
  have hcs : c1.sum + c2.sum = Lc.sum := by have := congrArg Multiset.sum hspc; simp at this; omega
  have hbc : b1.card + b2.card = Lb.length := by have := congrArg Multiset.card hspb; simp at this; omega
  have hcc : c1.card + c2.card = Lc.length := by have := congrArg Multiset.card hspc; simp at this; omega
  clear hb1_mod hc1_mod hp_ev hsb hsc hLb_pos hLc_pos hLb_le hLc_le hkb_lo hkb_hi hkc_lo hkc_hi hLb_def hLc_def hkb_le hkc_le
  have hres := sh_glue_float (d := d) (d1 := d1) (f1 := p) (f2 := q) (s := s)
    (w := 3) (v := 3) (w1 := w1) (w2 := 3 - w1) (v1 := v1) (v2 := 3 - v1)
    (b1 := b1) (b2 := b2) (c1 := c1) (c2 := c2)
    (by omega) (by omega) hpqs hd1_lo hd1_hi (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) hb1p hb2p hc1p hc2p (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (Or.inr hwv_diff)
  exact h2_real_cast rfl ha_eq.symm (by rw [hLb_coe, hspb]) (by rw [hLc_coe, hspc]) hres

private lemma s34_sec3_bc_even {d p q s k m n r : ℕ} {a b c : Multiset ℕ}
    (hd9 : 9 ≤ d) (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hp_ev : p % 2 = 0)
    (ha_eq : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hk2 : 2 ≤ k) (hm1 : 1 ≤ m) (hbsum : 3 * k + m = d)
    (hb_eq : b = Multiset.replicate k 3 + Multiset.replicate m 1)
    (hn2 : 2 ≤ n) (hr1 : 1 ≤ r) (hcsum : 3 * n + r = d)
    (hc_eq : c = Multiset.replicate n 3 + Multiset.replicate r 1)
    (hbc_card : (k + m) + (n + r) = p + q - 2)
    (hnot_k3 : ¬ (d = 13 ∧ p = 6 ∧ q = 6 ∧ k = 4 ∧ n = 4)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have _ := hd9
  set Lb := List.replicate m 1 ++ List.replicate (k - 1) 3 with hLb_def
  set Lc := List.replicate r 1 ++ List.replicate (n - 1) 3 with hLc_def
  have hsb : Lb.Pairwise (· ≤ ·) := sh_const1_list_pairwise m (k - 1) 3 (by omega)
  have hsc : Lc.Pairwise (· ≤ ·) := sh_const1_list_pairwise r (n - 1) 3 (by omega)
  have hLb_len : Lb.length = m + (k - 1) := by simp [Lb]
  have hLc_len : Lc.length = r + (n - 1) := by simp [Lc]
  have hLb_sum : Lb.sum = d - 3 := by simp [Lb, List.sum_replicate, smul_eq_mul]; omega
  have hLc_sum : Lc.sum = d - 3 := by simp [Lc, List.sum_replicate, smul_eq_mul]; omega
  have hLb_coe : b = 3 ::ₘ (Lb : Multiset ℕ) := by
    rw [hb_eq, show k = (k - 1) + 1 by omega, Multiset.replicate_succ]
    simp only [Lb, ← Multiset.coe_add, Multiset.coe_replicate, ← Multiset.singleton_add]; ac_rfl
  have hLc_coe : c = 3 ::ₘ (Lc : Multiset ℕ) := by
    rw [hc_eq, show n = (n - 1) + 1 by omega, Multiset.replicate_succ]
    simp only [Lc, ← Multiset.coe_add, Multiset.coe_replicate, ← Multiset.singleton_add]; ac_rfl
  have hLb_pos : ∀ x ∈ Lb, 1 ≤ x := fun x hx => by rcases sh_const1_list_mem hx with rfl | rfl <;> omega
  have hLc_pos : ∀ y ∈ Lc, 1 ≤ y := fun y hy => by rcases sh_const1_list_mem hy with rfl | rfl <;> omega
  have hLb_le : ∀ x ∈ Lb, x ≤ 3 := fun x hx => by rcases sh_const1_list_mem hx with rfl | rfl <;> omega
  have hLc_le : ∀ y ∈ Lc, y ≤ 3 := fun y hy => by rcases sh_const1_list_mem hy with rfl | rfl <;> omega
  have hLb0 : Lb[0]'(by omega) = 1 := by
    have : 0 < m := by omega
    simp [Lb, List.getElem_append_left, this]
  have hLc0 : Lc[0]'(by omega) = 1 := by
    have : 0 < r := by omega
    simp [Lc, List.getElem_append_left, this]
  have hlo : gcMinK Lb 3 p + gcMinK Lc 3 p ≤ p - 3 :=
    s34_sec3_bc_even_hlo hq4 hqp hs1 hpqs hp_ev hk2 hm1 hbsum hn2 hr1 hcsum hbc_card hLb_def hLc_def hnot_k3
  clear hnot_k3
  have hhi : p - 3 ≤ gcMaxK Lb 3 (p + s) + gcMaxK Lc 3 (p + s) :=
    s34_sec3_bc_even_hhi hq4 hqp hs1 hpqs hk2 hm1 hbsum hn2 hr1 hcsum hbc_card hLb_def hLc_def
  let P : ℕ → Prop := fun d1 => gcMinK Lb 3 d1 + gcMinK Lc 3 d1 ≤ p - 3
  rcases exists_max_below (P := P) (a := p) (b := p + s) (by omega) hlo with
    ⟨d1, hd1_lo, hd1_hi, hP, hmax⟩
  have hM_ge : p - 3 ≤ gcMaxK Lb 3 d1 + gcMaxK Lc 3 d1 := by
    by_cases heq : d1 = p + s
    · rwa [heq]
    · have hgt : p - 2 ≤ gcMinK Lb 3 (d1 + 1) + gcMinK Lc 3 (d1 + 1) := by
        have := hmax (by omega); dsimp only [P] at this; omega
      have h1 := head_super_crossing hsb (List.ne_nil_of_length_pos (by omega)) (Δ := 1) (t := d1)
        (by omega) hLb_le (by omega) (by omega) (by omega)
      have h2 := head_super_crossing hsc (List.ne_nil_of_length_pos (by omega)) (Δ := 1) (t := d1)
        (by omega) hLc_le (by omega) (by omega) (by omega)
      omega
  set kbm := gcMinK Lb 3 d1; set kbM := gcMaxK Lb 3 d1
  set kcm := gcMinK Lc 3 d1; set kcM := gcMaxK Lc 3 d1
  have hbm_le : kbm ≤ kbM := gcMinK_le_gcMaxK hsb hLb_pos hLb_le (by omega) (by omega) (by omega)
    (Or.inr ⟨1, List.mem_append_left _ (List.mem_replicate.mpr ⟨by omega, rfl⟩), by omega⟩)
  have hcm_le : kcm ≤ kcM := gcMinK_le_gcMaxK hsc hLc_pos hLc_le (by omega) (by omega) (by omega)
    (Or.inr ⟨1, List.mem_append_left _ (List.mem_replicate.mpr ⟨by omega, rfl⟩), by omega⟩)
  set kb := max kbm (p - 3 - kcM); set kc := p - 3 - kb
  have hb_ms := gcMinK_spec (L := Lb) (w := 3) (t := d1) (by omega)
  have hb_Ms := gcMaxK_spec (L := Lb) (w := 3) (t := d1) (by omega) (by omega) (by omega)
  have hc_ms := gcMinK_spec (L := Lc) (w := 3) (t := d1) (by omega)
  have hc_Ms := gcMaxK_spec (L := Lc) (w := 3) (t := d1) (by omega) (by omega) (by omega)
  have hkb_lo : d1 ≤ maxSum Lb kb + 2 :=
    le_trans hb_ms.2.1 (Nat.add_le_add_right (maxSum_mono Lb (by clear * - hP hM_ge hbm_le hcm_le; omega : kbm ≤ kb)) 2)
  have hkb_hi : minSum Lb kb + 1 ≤ d1 :=
    le_trans (Nat.add_le_add_right (minSum_mono Lb (by clear * - hP hM_ge hbm_le hcm_le; omega : kb ≤ kbM)) 1) hb_Ms.2.1
  have hkc_lo : d1 ≤ maxSum Lc kc + 2 :=
    le_trans hc_ms.2.1 (Nat.add_le_add_right (maxSum_mono Lc (by clear * - hP hM_ge hbm_le hcm_le; omega : kcm ≤ kc)) 2)
  have hkc_hi : minSum Lc kc + 1 ≤ d1 :=
    le_trans (Nat.add_le_add_right (minSum_mono Lc (by clear * - hP hM_ge hbm_le hcm_le; omega : kc ≤ kcM)) 1) hc_Ms.2.1
  exact s34_sec3_bc_even_glue hq4 hqp hpqs hp_ev ha_eq hLb_def hLc_def hLb_coe hLc_coe hsb hsc
    hLb_pos hLb_le hLc_pos hLc_le hLb_sum hLc_sum (by clear * - hLb_len hLc_len hbc_card hk2 hn2 hq4 hqp; omega)
    hd1_lo hd1_hi (by clear * - hb_Ms hbm_le hM_ge hP; omega) (by clear * - hc_Ms hcm_le hM_ge hP; omega)
    (by clear * - hP hM_ge hbm_le hcm_le; omega) hkb_lo hkb_hi hkc_lo hkc_hi

private lemma s34_sec3_bc_odd_hlo {d p q s k m n r : ℕ} {Lb Lc : List ℕ}
    (hq5 : 5 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hk2 : 2 ≤ k) (hm1 : 1 ≤ m) (hbsum : 3 * k + m = d)
    (hn2 : 2 ≤ n) (hr1 : 1 ≤ r) (hcsum : 3 * n + r = d)
    (hbc_card : (k + m) + (n + r) = p + q - 2)
    (hLb_eq : Lb = List.replicate m 1 ++ List.replicate (k - 2) 3)
    (hLc_eq : Lc = List.replicate r 1 ++ List.replicate (n - 2) 3) :
    gcMinK Lb 3 (p - 2) + gcMinK Lc 3 (p - 1) ≤ p - 3 := by
  have hLb_len : Lb.length = m + (k - 2) := by rw [hLb_eq]; simp
  have hLc_len : Lc.length = r + (n - 2) := by rw [hLc_eq]; simp
  have hLb_sum : Lb.sum = d - 6 := by rw [hLb_eq]; simp [List.sum_replicate, smul_eq_mul]; omega
  have hLc_sum : Lc.sum = d - 6 := by rw [hLc_eq]; simp [List.sum_replicate, smul_eq_mul]; omega
  set kb := gcMinK Lb 3 (p - 2); set kc := gcMinK Lc 3 (p - 1)
  have hb_sp := gcMinK_spec (L := Lb) (w := 3) (t := p - 2) (by omega)
  have hc_sp := gcMinK_spec (L := Lc) (w := 3) (t := p - 1) (by omega)
  have hkb_le : kb ≤ Lb.length := hb_sp.1
  have hkc_le : kc ≤ Lc.length := hc_sp.1
  have hkb_b : 1 ≤ kb → 3 * kb ≤ p - 2 ∨ d - 6 + (kb - 1) ≤ Lb.length + p - 5 := fun h => by
    have hlt := hb_sp.2.2 (kb - 1) (by omega)
    have hms := sh_const1_list_maxSum m (k - 2) 3 (kb - 1) (by omega)
    rw [hLb_eq, hms] at hlt; split_ifs at hlt
    · left; clear * - hlt h hq5 hqp; omega
    · right; clear * - hlt h hLb_len hbsum hk2 hm1 hpqs hq5 hqp hs1; omega
  have hkc_b : 1 ≤ kc → 3 * kc ≤ p - 1 ∨ d - 6 + (kc - 1) ≤ Lc.length + p - 4 := fun h => by
    have hlt := hc_sp.2.2 (kc - 1) (by omega)
    have hms := sh_const1_list_maxSum r (n - 2) 3 (kc - 1) (by omega)
    rw [hLc_eq, hms] at hlt; split_ifs at hlt
    · left; clear * - hlt h hq5 hqp; omega
    · right; clear * - hlt h hLc_len hcsum hn2 hr1 hpqs hq5 hqp hs1; omega
  clear hb_sp hc_sp hLb_eq hLc_eq hLb_sum hLc_sum
  by_contra hgt; push Not at hgt
  by_cases hkb0 : kb = 0
  · rcases hkc_b (by omega) with h | h <;>
      (clear * - h hgt hkb0 hkb_le hkc_le hLb_len hLc_len hbc_card hbsum hcsum hk2 hm1 hn2 hr1 hpqs hq5 hqp hs1; omega)
  · by_cases hkc0 : kc = 0
    · rcases hkb_b (by omega) with h | h <;>
        (clear * - h hgt hkc0 hkb_le hkc_le hLb_len hLc_len hbc_card hbsum hcsum hk2 hm1 hn2 hr1 hpqs hq5 hqp hs1; omega)
    · rcases hkb_b (by omega) with hb1 | hb2
      · rcases hkc_b (by omega) with hc | hc <;>
          (clear * - hb1 hc hgt hkb_le hkc_le hLb_len hLc_len hbc_card hbsum hcsum hk2 hm1 hn2 hr1 hpqs hq5 hqp hs1; omega)
      · clear * - hb2 hgt hkb_le hkc_le hLb_len hLc_len hbc_card hbsum hcsum hk2 hm1 hn2 hr1 hpqs hq5 hqp hs1; omega

private lemma s34_sec3_bc_odd_hhi {d p q s k m n r : ℕ} {Lb Lc : List ℕ}
    (hq5 : 5 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hk2 : 2 ≤ k) (hm1 : 1 ≤ m) (hbsum : 3 * k + m = d)
    (hn2 : 2 ≤ n) (hr1 : 1 ≤ r) (hcsum : 3 * n + r = d)
    (hbc_card : (k + m) + (n + r) = p + q - 2)
    (hLb_eq : Lb = List.replicate m 1 ++ List.replicate (k - 2) 3)
    (hLc_eq : Lc = List.replicate r 1 ++ List.replicate (n - 2) 3) :
    p - 3 ≤ gcMaxK Lb 3 (p - 2 + s) + gcMaxK Lc 3 (p - 1 + s) := by
  have hLb_len : Lb.length = m + (k - 2) := by rw [hLb_eq]; simp
  have hLc_len : Lc.length = r + (n - 2) := by rw [hLc_eq]; simp
  have hLb_sum : Lb.sum = d - 6 := by rw [hLb_eq]; simp [List.sum_replicate, smul_eq_mul]; omega
  have hLc_sum : Lc.sum = d - 6 := by rw [hLc_eq]; simp [List.sum_replicate, smul_eq_mul]; omega
  have hb_sp := gcMaxK_spec (L := Lb) (w := 3) (t := p - 2 + s) (by omega) (by omega) (by omega)
  have hc_sp := gcMaxK_spec (L := Lc) (w := 3) (t := p - 1 + s) (by omega) (by omega) (by omega)
  set Kb := gcMaxK Lb 3 (p - 2 + s); set Kc := gcMaxK Lc 3 (p - 1 + s)
  set jb := Lb.length - Kb; set jc := Lc.length - Kc
  have hKb_le : Kb ≤ Lb.length := hb_sp.1
  have hKc_le : Kc ≤ Lc.length := hc_sp.1
  have hjb_b : 1 ≤ jb → 3 * jb ≤ q - 1 ∨ p + s + jb ≤ Lb.length + 3 := fun h => by
    have hgt := hb_sp.2.2 (Kb + 1) (by omega) (by omega)
    have hcomp := minSum_add_maxSum_compl Lb (k := Kb + 1) (by omega)
    rw [show Lb.length - (Kb + 1) = jb - 1 by omega] at hcomp
    have hms : maxSum Lb (jb - 1) = if jb - 1 ≤ k - 2 then 3 * (jb - 1) else 3 * (k - 2) + (jb - 1 - (k - 2)) := by
      rw [hLb_eq]; exact sh_const1_list_maxSum m (k - 2) 3 (jb - 1) (by omega)
    rw [hms] at hcomp; split_ifs at hcomp
    · left; clear * - hgt hcomp h hLb_sum hpqs hq5 hqp hs1; omega
    · right; clear * - hgt hcomp h hLb_len hLb_sum hbsum hk2 hm1 hpqs hq5 hqp hs1; omega
  have hjc_b : 1 ≤ jc → 3 * jc ≤ q ∨ p + s + jc ≤ Lc.length + 2 := fun h => by
    have hgt := hc_sp.2.2 (Kc + 1) (by omega) (by omega)
    have hcomp := minSum_add_maxSum_compl Lc (k := Kc + 1) (by omega)
    rw [show Lc.length - (Kc + 1) = jc - 1 by omega] at hcomp
    have hms : maxSum Lc (jc - 1) = if jc - 1 ≤ n - 2 then 3 * (jc - 1) else 3 * (n - 2) + (jc - 1 - (n - 2)) := by
      rw [hLc_eq]; exact sh_const1_list_maxSum r (n - 2) 3 (jc - 1) (by omega)
    rw [hms] at hcomp; split_ifs at hcomp
    · left; clear * - hgt hcomp h hLc_sum hpqs hq5 hqp hs1; omega
    · right; clear * - hgt hcomp h hLc_len hLc_sum hcsum hn2 hr1 hpqs hq5 hqp hs1; omega
  clear hb_sp hc_sp hLb_eq hLc_eq hLb_sum hLc_sum
  by_contra hlt; push Not at hlt
  by_cases hjb0 : jb = 0
  · rcases hjc_b (by omega) with h | h <;>
      (clear * - h hlt hjb0 hKb_le hKc_le hLb_len hLc_len hbc_card hbsum hcsum hk2 hm1 hn2 hr1 hpqs hq5 hqp hs1; omega)
  · by_cases hjc0 : jc = 0
    · rcases hjb_b (by omega) with h | h <;>
        (clear * - h hlt hjc0 hKb_le hKc_le hLb_len hLc_len hbc_card hbsum hcsum hk2 hm1 hn2 hr1 hpqs hq5 hqp hs1; omega)
    · rcases hjb_b (by omega) with hb1 | hb2
      · rcases hjc_b (by omega) with hc | hc <;>
          (clear * - hb1 hc hlt hKb_le hKc_le hLb_len hLc_len hbc_card hbsum hcsum hk2 hm1 hn2 hr1 hpqs hq5 hqp hs1; omega)
      · clear * - hb2 hlt hKb_le hKc_le hLb_len hLc_len hbc_card hbsum hcsum hk2 hm1 hn2 hr1 hpqs hq5 hqp hs1; omega

private lemma s34_sec3_bc_odd_glue {d p q s k m n r d1 kb kc : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hq5 : 5 ≤ q) (hqp : q ≤ p) (hpqs : p + q + s = d) (hp_od : p % 2 = 1)
    (ha_eq : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hLb_def : Lb = List.replicate m 1 ++ List.replicate (k - 2) 3)
    (hLc_def : Lc = List.replicate r 1 ++ List.replicate (n - 2) 3)
    (hLb_coe : b = 3 ::ₘ 3 ::ₘ (Lb : Multiset ℕ)) (hLc_coe : c = 3 ::ₘ 3 ::ₘ (Lc : Multiset ℕ))
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLb_le : ∀ x ∈ Lb, x ≤ 3)
    (hLc_pos : ∀ y ∈ Lc, 1 ≤ y) (hLc_le : ∀ y ∈ Lc, y ≤ 3)
    (hLb_sum : Lb.sum = d - 6) (hLc_sum : Lc.sum = d - 6)
    (hlen : Lb.length + Lc.length + 6 = p + q)
    (hd1_lo : p - 1 ≤ d1) (hd1_hi : d1 ≤ p - 1 + s)
    (hkb_le : kb ≤ Lb.length) (hkc_le : kc ≤ Lc.length) (hkb_kc : kb + kc = p - 3)
    (hkb_lo : d1 - 1 ≤ maxSum Lb kb + 2) (hkb_hi : minSum Lb kb + 1 ≤ d1 - 1)
    (hkc_lo : d1 ≤ maxSum Lc kc + 2) (hkc_hi : minSum Lc kc + 1 ≤ d1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases discrete_ivt_sorted hsb (sh_maxGapOk_full (by omega) hLb_pos hLb_le) hkb_le
      (by omega : d1 - 3 ≤ d1 - 2) (by omega) (by omega) (Or.inr (Or.inr (by omega))) with
    ⟨b1, b2, hspb, hb1c, hb1_lo, hb1_hi⟩
  rcases discrete_ivt_sorted hsc (sh_maxGapOk_full (by omega) hLc_pos hLc_le) hkc_le
      (by omega : d1 - 2 ≤ d1 - 1) (by omega) (by omega) (Or.inr (Or.inr (by omega))) with
    ⟨c1, c2, hspc, hc1c, hc1_lo, hc1_hi⟩
  have hb1_mod : b1.sum % 2 = b1.card % 2 :=
    sh_const1_sub_mod (w := 3) (by omega) (fun x hx => by
      have hmem := Multiset.mem_coe.mp (hspb ▸ Multiset.mem_add.mpr (Or.inl hx))
      rw [hLb_def] at hmem; exact sh_const1_list_mem hmem)
  have hc1_mod : c1.sum % 2 = c1.card % 2 :=
    sh_const1_sub_mod (w := 3) (by omega) (fun y hy => by
      have hmem := Multiset.mem_coe.mp (hspc ▸ Multiset.mem_add.mpr (Or.inl hy))
      rw [hLc_def] at hmem; exact sh_const1_list_mem hmem)
  set w1 := d1 - 1 - b1.sum; set v1 := d1 - c1.sum
  have hwv_b : 1 ≤ w1 ∧ w1 ≤ 2 ∧ 1 ≤ v1 ∧ v1 ≤ 2 ∧ 3 ≤ w1 + v1 ∧ w1 + v1 ≤ 3 := by
    clear * - hb1_mod hc1_mod hb1c hc1c hb1_lo hb1_hi hc1_lo hc1_hi hkb_kc hp_od hq5 hqp hd1_lo; omega
  have hbs : b1.sum + b2.sum = Lb.sum := by have := congrArg Multiset.sum hspb; simp at this; omega
  have hcs : c1.sum + c2.sum = Lc.sum := by have := congrArg Multiset.sum hspc; simp at this; omega
  have hbc : b1.card + b2.card = Lb.length := by have := congrArg Multiset.card hspb; simp at this; omega
  have hcc : c1.card + c2.card = Lc.length := by have := congrArg Multiset.card hspc; simp at this; omega
  have hb1p : ∀ x ∈ (1 ::ₘ b1), 0 < x := fun x hx => by
    rcases Multiset.mem_cons.mp hx with rfl | hx'
    · omega
    · exact hLb_pos x (Multiset.mem_coe.mp (hspb ▸ Multiset.mem_add.mpr (Or.inl hx')))
  have hc1p : ∀ y ∈ c1, 0 < y := fun y hy => hLc_pos y (Multiset.mem_coe.mp (hspc ▸ Multiset.mem_add.mpr (Or.inl hy)))
  have hb2p : ∀ x ∈ b2, 0 < x := fun x hx => hLb_pos x (Multiset.mem_coe.mp (hspb ▸ Multiset.mem_add.mpr (Or.inr hx)))
  have hc2p : ∀ y ∈ (1 ::ₘ c2), 0 < y := fun y hy => by
    rcases Multiset.mem_cons.mp hy with rfl | hy'
    · omega
    · exact hLc_pos y (Multiset.mem_coe.mp (hspc ▸ Multiset.mem_add.mpr (Or.inr hy')))
  clear hb1_mod hc1_mod hp_od hsb hsc hLb_pos hLc_pos hLb_le hLc_le hkb_lo hkb_hi hkc_lo hkc_hi hLb_def hLc_def hkb_le hkc_le
  have hT1 : HasR1Edge d1 (p - 1) (w1 ::ₘ 1 ::ₘ b1) (v1 ::ₘ c1) w1 v1 :=
    hasR1Edge_cast rfl (by simp; omega)
      (h2_hasR1Edge_h0_of_one (d := d1) (w := w1) (v := v1) (br := 1 ::ₘ b1) (cr := c1)
        (by simp; omega) (by omega) (by omega) (by omega) hb1p hc1p
        (by simp; omega) (by omega) (by simp; omega) (Or.inl (Multiset.mem_cons_self 1 b1)))
  have hT2 : HasR1Edge (d - 2 - d1) (q - 1) ((3 - w1) ::ₘ b2) ((3 - v1) ::ₘ 1 ::ₘ c2) (3 - w1) (3 - v1) :=
    hasR1Edge_cast rfl (by simp; omega)
      (h2_hasR1Edge_h0_of_one (d := d - 2 - d1) (w := 3 - w1) (v := 3 - v1) (br := b2) (cr := 1 ::ₘ c2)
        (by simp; omega) (by omega) (by omega) (by omega) hb2p hc2p
        (by omega) (by simp; omega) (by simp; omega) (Or.inr (Multiset.mem_cons_self 1 c2)))
  rcases r2_lift_opWB (by omega) (by omega) (by omega) (by omega) hT1 hT2 with
    ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  exact h2_real_cast (by omega)
    (by rw [hfx, ha_eq, show p - 1 + 1 = p by omega, show q - 1 + 1 = q by omega,
      show (d1 - (p - 1)) + (d - 2 - d1 - (q - 1)) = s by omega])
    (by rw [hfy, hLb_coe, hspb, show w1 + (3 - w1) = 3 by omega])
    (by rw [hfz, hLc_coe, hspc, show v1 + (3 - v1) = 3 by omega])
    ⟨x, y, z, rfl, rfl, rfl, hxyz, htr⟩

private lemma s34_sec3_bc_odd {d p q s k m n r : ℕ} {a b c : Multiset ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hp_od : p % 2 = 1)
    (ha_eq : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hk2 : 2 ≤ k) (hm1 : 1 ≤ m) (hbsum : 3 * k + m = d)
    (hb_eq : b = Multiset.replicate k 3 + Multiset.replicate m 1)
    (hn2 : 2 ≤ n) (hr1 : 1 ≤ r) (hcsum : 3 * n + r = d)
    (hc_eq : c = Multiset.replicate n 3 + Multiset.replicate r 1)
    (hbc_card : (k + m) + (n + r) = p + q - 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hq_od : q % 2 = 1 := by omega
  have hq5 : 5 ≤ q := by omega
  set Lb := List.replicate m 1 ++ List.replicate (k - 2) 3 with hLb_def
  set Lc := List.replicate r 1 ++ List.replicate (n - 2) 3 with hLc_def
  have hsb : Lb.Pairwise (· ≤ ·) := sh_const1_list_pairwise m (k - 2) 3 (by omega)
  have hsc : Lc.Pairwise (· ≤ ·) := sh_const1_list_pairwise r (n - 2) 3 (by omega)
  have hLb_len : Lb.length = m + (k - 2) := by simp [Lb]
  have hLc_len : Lc.length = r + (n - 2) := by simp [Lc]
  have hLb_sum : Lb.sum = d - 6 := by simp [Lb, List.sum_replicate, smul_eq_mul]; omega
  have hLc_sum : Lc.sum = d - 6 := by simp [Lc, List.sum_replicate, smul_eq_mul]; omega
  have hLb_coe : b = 3 ::ₘ 3 ::ₘ (Lb : Multiset ℕ) := by
    rw [hb_eq, show k = (k - 2) + 2 by omega, Multiset.replicate_succ, Multiset.replicate_succ]
    simp only [Lb, ← Multiset.coe_add, Multiset.coe_replicate, ← Multiset.singleton_add]; ac_rfl
  have hLc_coe : c = 3 ::ₘ 3 ::ₘ (Lc : Multiset ℕ) := by
    rw [hc_eq, show n = (n - 2) + 2 by omega, Multiset.replicate_succ, Multiset.replicate_succ]
    simp only [Lc, ← Multiset.coe_add, Multiset.coe_replicate, ← Multiset.singleton_add]; ac_rfl
  have hLb_pos : ∀ x ∈ Lb, 1 ≤ x := fun x hx => by rcases sh_const1_list_mem hx with rfl | rfl <;> omega
  have hLc_pos : ∀ y ∈ Lc, 1 ≤ y := fun y hy => by rcases sh_const1_list_mem hy with rfl | rfl <;> omega
  have hLb_le : ∀ x ∈ Lb, x ≤ 3 := fun x hx => by rcases sh_const1_list_mem hx with rfl | rfl <;> omega
  have hLc_le : ∀ y ∈ Lc, y ≤ 3 := fun y hy => by rcases sh_const1_list_mem hy with rfl | rfl <;> omega
  have hLb0 : Lb[0]'(by omega) = 1 := by simp [Lb, List.getElem_append_left, show 0 < m by omega]
  have hLc0 : Lc[0]'(by omega) = 1 := by simp [Lc, List.getElem_append_left, show 0 < r by omega]
  have hlo : gcMinK Lb 3 (p - 2) + gcMinK Lc 3 (p - 1) ≤ p - 3 :=
    s34_sec3_bc_odd_hlo hq5 hqp hs1 hpqs hk2 hm1 hbsum hn2 hr1 hcsum hbc_card hLb_def hLc_def
  have hhi : p - 3 ≤ gcMaxK Lb 3 (p - 2 + s) + gcMaxK Lc 3 (p - 1 + s) :=
    s34_sec3_bc_odd_hhi hq5 hqp hs1 hpqs hk2 hm1 hbsum hn2 hr1 hcsum hbc_card hLb_def hLc_def
  let P : ℕ → Prop := fun d1 => gcMinK Lb 3 (d1 - 1) + gcMinK Lc 3 d1 ≤ p - 3
  rcases exists_max_below (P := P) (a := p - 1) (b := p - 1 + s) (by omega)
      (by dsimp only [P]; rw [show p - 1 - 1 = p - 2 by omega]; exact hlo) with
    ⟨d1, hd1_lo, hd1_hi, hP, hmax⟩
  have hM_ge : p - 3 ≤ gcMaxK Lb 3 (d1 - 1) + gcMaxK Lc 3 d1 := by
    by_cases heq : d1 = p - 1 + s
    · subst heq; rw [show p - 1 + s - 1 = p - 2 + s by omega]; exact hhi
    · have hgt : p - 2 ≤ gcMinK Lb 3 d1 + gcMinK Lc 3 (d1 + 1) := by
        have := hmax (by omega); dsimp only [P] at this
        rw [show d1 + 1 - 1 = d1 by omega] at this; omega
      have h1 := head_super_crossing hsb (List.ne_nil_of_length_pos (by omega)) (Δ := 1) (t := d1 - 1)
        (by omega) hLb_le (by omega) (by omega) (by omega)
      rw [show d1 - 1 + 1 = d1 by omega] at h1
      have h2 := head_super_crossing hsc (List.ne_nil_of_length_pos (by omega)) (Δ := 1) (t := d1)
        (by omega) hLc_le (by omega) (by omega) (by omega)
      omega
  set kbm := gcMinK Lb 3 (d1 - 1); set kbM := gcMaxK Lb 3 (d1 - 1)
  set kcm := gcMinK Lc 3 d1; set kcM := gcMaxK Lc 3 d1
  have hbm_le : kbm ≤ kbM := gcMinK_le_gcMaxK hsb hLb_pos hLb_le (by omega) (by omega) (by omega)
    (Or.inr ⟨1, List.mem_append_left _ (List.mem_replicate.mpr ⟨by omega, rfl⟩), by omega⟩)
  have hcm_le : kcm ≤ kcM := gcMinK_le_gcMaxK hsc hLc_pos hLc_le (by omega) (by omega) (by omega)
    (Or.inr ⟨1, List.mem_append_left _ (List.mem_replicate.mpr ⟨by omega, rfl⟩), by omega⟩)
  set kb := max kbm (p - 3 - kcM); set kc := p - 3 - kb
  have hb_ms := gcMinK_spec (L := Lb) (w := 3) (t := d1 - 1) (by omega)
  have hb_Ms := gcMaxK_spec (L := Lb) (w := 3) (t := d1 - 1) (by omega) (by omega) (by omega)
  have hc_ms := gcMinK_spec (L := Lc) (w := 3) (t := d1) (by omega)
  have hc_Ms := gcMaxK_spec (L := Lc) (w := 3) (t := d1) (by omega) (by omega) (by omega)
  have hkb_lo : d1 - 1 ≤ maxSum Lb kb + 2 :=
    le_trans hb_ms.2.1 (Nat.add_le_add_right (maxSum_mono Lb (by clear * - hP hM_ge hbm_le hcm_le; omega : kbm ≤ kb)) 2)
  have hkb_hi : minSum Lb kb + 1 ≤ d1 - 1 :=
    le_trans (Nat.add_le_add_right (minSum_mono Lb (by clear * - hP hM_ge hbm_le hcm_le; omega : kb ≤ kbM)) 1) hb_Ms.2.1
  have hkc_lo : d1 ≤ maxSum Lc kc + 2 :=
    le_trans hc_ms.2.1 (Nat.add_le_add_right (maxSum_mono Lc (by clear * - hP hM_ge hbm_le hcm_le; omega : kcm ≤ kc)) 2)
  have hkc_hi : minSum Lc kc + 1 ≤ d1 :=
    le_trans (Nat.add_le_add_right (minSum_mono Lc (by clear * - hP hM_ge hbm_le hcm_le; omega : kc ≤ kcM)) 1) hc_Ms.2.1
  exact s34_sec3_bc_odd_glue hq5 hqp hpqs hp_od ha_eq hLb_def hLc_def hLb_coe hLc_coe hsb hsc
    hLb_pos hLb_le hLc_pos hLc_le hLb_sum hLc_sum (by clear * - hLb_len hLc_len hbc_card hk2 hn2 hq5 hqp; omega)
    hd1_lo hd1_hi (by clear * - hb_Ms hbm_le hM_ge hP; omega) (by clear * - hc_Ms hcm_le hM_ge hP; omega)
    (by clear * - hP hM_ge hbm_le hcm_le; omega) hkb_lo hkb_hi hkc_lo hkc_hi

private lemma s34_sec3_oc_opWB {d p q k : ℕ} {a b c : Multiset ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hpq1 : p + q + 1 = d)
    (hp3 : p % 3 = 0) (hq3 : q % 3 = 0)
    (ha_eq : a = p ::ₘ q ::ₘ Multiset.replicate 1 1)
    (hk2 : 2 ≤ k) (hbsum : 3 * k + 1 = d)
    (hb_eq : b = Multiset.replicate k 3 + Multiset.replicate 1 1)
    (hc : Branch d c) (hc_le3 : ∀ y ∈ c, y ≤ 3) (h2c : 2 ∈ c) (hc_c3 : 2 ≤ c.count 3)
    (hbc_card : (k + 1) + c.card = p + q - 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set A := p / 3; set B := q / 3
  have hpA : p = 3 * A := by omega
  have hqB : q = 3 * B := by omega
  have hB2 : 2 ≤ B := by omega
  have hBA : B ≤ A := by omega
  have hkAB : k = A + B := by omega
  have hcs := multiset_card_sum_123 (fun y hy => hc.1 y hy) hc_le3
  have hcd := multiset_eq_123 (fun y hy => hc.1 y hy) hc_le3
  set c1 := c.count 1; set c2 := c.count 2; set c3 := c.count 3
  have hc2_pos : 1 ≤ c2 := Multiset.count_pos.mpr h2c
  have hc_sum_eq : c1 + 2 * c2 + 3 * c3 = d := by rw [hc.2.1] at hcs; omega
  have hc_card_eq : c1 + c2 + c3 = c.card := by omega
  set c_rem := List.replicate c1 1 ++ List.replicate c2 2 ++ List.replicate (c3 - 2) 3
  have hsc : c_rem.Pairwise (· ≤ ·) := by
    rw [List.pairwise_append]
    refine ⟨?_, List.pairwise_replicate.mpr (Or.inr le_rfl), fun x hx y hy => ?_⟩
    · rw [List.pairwise_append]
      refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),
        List.pairwise_replicate.mpr (Or.inr le_rfl), fun x hx y hy => ?_⟩
      rw [(List.mem_replicate.mp hx).2, (List.mem_replicate.mp hy).2]; omega
    · rw [(List.mem_replicate.mp hy).2]
      rcases List.mem_append.mp hx with h1 | h2
      · rw [(List.mem_replicate.mp h1).2]; omega
      · rw [(List.mem_replicate.mp h2).2]; omega
  have hcr_len : c_rem.length = c1 + c2 + (c3 - 2) := by simp [c_rem]; omega
  have hcr_sum : c_rem.sum = c1 + 2 * c2 + 3 * (c3 - 2) := by
    simp [c_rem, List.sum_replicate, smul_eq_mul]; omega
  have hcr_mem : ∀ y ∈ c_rem, 1 ≤ y ∧ y ≤ 3 := fun y hy => by
    rcases List.mem_append.mp hy with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · rw [(List.mem_replicate.mp h1).2]; omega
      · rw [(List.mem_replicate.mp h2).2]; omega
    · rw [(List.mem_replicate.mp h3).2]; omega
  have hcr_gap : maxGapOk 1 c_rem := by
    intro i hi
    have h1 := hcr_mem c_rem[i] (List.getElem_mem (by omega))
    have h2 := hcr_mem c_rem[i + 1] (List.getElem_mem hi)
    by_cases h11 : c_rem[i] = 1
    · by_contra hgt
      have h3 : c_rem[i + 1] = 3 := by omega
      have h2_mem : 2 ∈ c_rem := by simp [c_rem]; omega
      rcases List.mem_iff_getElem.mp h2_mem with ⟨j, hj, hj2⟩
      by_cases hij : j ≤ i
      · have := list_getElem_mono_of_pairwise hsc hij (by omega); omega
      · have := list_getElem_mono_of_pairwise hsc (by omega : i + 1 ≤ j) hj; omega
    · omega
  have hcr_min : ∀ m0 ≤ c_rem.length, minSum c_rem m0 =
      if m0 ≤ c1 then m0
      else if m0 ≤ c1 + c2 then c1 + 2 * (m0 - c1)
      else c1 + 2 * c2 + 3 * (m0 - c1 - c2) := fun m0 hm0 => by
    unfold minSum
    simp only [c_rem, List.take_append, List.take_replicate, List.sum_append, List.sum_replicate,
      List.length_append, List.length_replicate, smul_eq_mul]
    split_ifs with h1 h2
    · rw [Nat.min_eq_left h1, show m0 - c1 = 0 by omega, show m0 - (c1 + c2) = 0 by omega]; simp
    · rw [Nat.min_eq_right (by omega), Nat.min_eq_left (by omega), show m0 - (c1 + c2) = 0 by omega]; simp; omega
    · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega), Nat.min_eq_left (by omega)]; omega
  have hmin_le : minSum c_rem (2 * A - 2) ≤ 3 * A - 1 := by
    rw [hcr_min (2 * A - 2) (by omega)]; split_ifs <;> omega
  have hmax_ge : 3 * A - 1 ≤ maxSum c_rem (2 * A - 2) := by
    have hcomp := minSum_add_maxSum_compl c_rem (k := 2 * B - 3) (by omega)
    rw [show c_rem.length - (2 * B - 3) = 2 * A - 2 by omega] at hcomp
    rw [hcr_min (2 * B - 3) (by omega)] at hcomp
    split_ifs at hcomp <;> omega
  rcases discrete_ivt_sorted hsc hcr_gap (by omega : 2 * A - 2 ≤ c_rem.length)
      le_rfl hmin_le hmax_ge (Or.inr (Or.inr (by omega))) with
    ⟨c1_ms, c2_ms, hspc, hc1_card, hc1_lo, hc1_hi⟩
  have hcr_coe : c = 3 ::ₘ 3 ::ₘ (c_rem : Multiset ℕ) := by
    rw [hcd, show c3 = (c3 - 2) + 2 by omega, Multiset.replicate_succ, Multiset.replicate_succ]
    simp only [c_rem, ← Multiset.coe_add, Multiset.coe_replicate, ← Multiset.singleton_add]; ac_rfl
  have hc_sum_sp : c1_ms.sum + c2_ms.sum = c_rem.sum := by have := congrArg Multiset.sum hspc; simp at this; omega
  have hc_card_sp : c1_ms.card + c2_ms.card = c_rem.length := by have := congrArg Multiset.card hspc; simp at this; omega
  have hc1p : ∀ y ∈ c1_ms, 0 < y := fun y hy => (hcr_mem y (Multiset.mem_coe.mp (hspc ▸ Multiset.mem_add.mpr (Or.inl hy)))).1
  have hc2p : ∀ y ∈ (1 ::ₘ c2_ms), 0 < y := fun y hy => by
    rcases Multiset.mem_cons.mp hy with rfl | hy'
    · omega
    · exact (hcr_mem y (Multiset.mem_coe.mp (hspc ▸ Multiset.mem_add.mpr (Or.inr hy')))).1
  clear hp3 hq3 hcs hcd hsc hcr_mem hcr_gap hcr_min hmin_le hmax_ge hc hc_le3 h2c
  have hT1 : HasR1Edge (3 * A) (3 * A - 1) (2 ::ₘ 1 ::ₘ Multiset.replicate (A - 1) 3) (1 ::ₘ c1_ms) 2 1 :=
    hasR1Edge_cast rfl (by simp; omega)
      (h2_hasR1Edge_h0_of_one (d := 3 * A) (w := 2) (v := 1)
        (br := 1 ::ₘ Multiset.replicate (A - 1) 3) (cr := c1_ms)
        (by simp; omega) (by omega) le_rfl (by omega)
        (fun x hx => by
          rcases Multiset.mem_cons.mp hx with rfl | hx'
          · omega
          · rw [(Multiset.mem_replicate.mp hx').2]; omega)
        hc1p
        (by simp [Multiset.sum_replicate, smul_eq_mul]; omega) (by omega)
        (by simp; omega) (Or.inl (Multiset.mem_cons_self 1 _)))
  have hT2 : HasR1Edge (3 * B - 1) (3 * B - 1) (1 ::ₘ (1 ::ₘ Multiset.replicate (B - 1) 3)) (2 ::ₘ 1 ::ₘ c2_ms) 1 2 :=
    hasR1Edge_cast rfl (by simp; omega)
      (h2_hasR1Edge_h0_of_one (d := 3 * B - 1) (w := 1) (v := 2)
        (br := 1 ::ₘ Multiset.replicate (B - 1) 3) (cr := 1 ::ₘ c2_ms)
        (by simp; omega) le_rfl (by omega) (by omega)
        (fun x hx => by
          rcases Multiset.mem_cons.mp hx with rfl | hx'
          · omega
          · rw [(Multiset.mem_replicate.mp hx').2]; omega)
        hc2p
        (by simp [Multiset.sum_replicate, smul_eq_mul]; omega) (by simp; omega)
        (by simp; omega) (Or.inl (Multiset.mem_cons_self 1 _)))
  rcases r2_lift_opWB (by omega) (by omega) (by omega) le_rfl hT1 hT2 with
    ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  exact h2_real_cast (by omega)
    (by rw [hfx, ha_eq, hpA, hqB, show 3 * A - 1 + 1 = 3 * A by omega, show 3 * B - 1 + 1 = 3 * B by omega,
      show (3 * A - (3 * A - 1)) + (3 * B - 1 - (3 * B - 1)) = 1 by omega])
    (by
      rw [hfy, hb_eq, show k = (A - 1) + (B - 1) + 2 by omega]
      simp only [Multiset.replicate_add, Multiset.replicate_succ, ← Multiset.singleton_add]
      ac_rfl)
    (by rw [hfz, hcr_coe, hspc])
    ⟨x, y, z, rfl, rfl, rfl, hxyz, htr⟩

private lemma s34_sec3_oc_try {d p q s k m d0 kb : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hq4 : 4 ≤ q) (hp4 : 4 ≤ p) (hpqs : p + q + s = d)
    (ha_eq : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hLb_eq : Lb = List.replicate m 1 ++ List.replicate (k - 1) 3)
    (hLb_coe : b = 3 ::ₘ (Lb : Multiset ℕ)) (hLc_coe : c = 3 ::ₘ (Lc : Multiset ℕ))
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLb_le : ∀ x ∈ Lb, x ≤ 3)
    (hLc_pos : ∀ y ∈ Lc, 1 ≤ y) (hLc_le : ∀ y ∈ Lc, y ≤ 3) (hgc : maxGapOk 1 Lc)
    (hLb_len : Lb.length + Lc.length + 4 = p + q)
    (hLb_sum : Lb.sum + 3 = d) (hLc_sum : Lc.sum + 3 = d)
    (hd0_lo : p ≤ d0) (hd0_hi : d0 ≤ p + s)
    (hkb_le : kb ≤ Lb.length) (hkc_le : p - 3 - kb ≤ Lc.length) (hkb_t : kb ≤ p - 3)
    (hkb_lo : d0 ≤ maxSum Lb kb + 2) (hkb_hi : minSum Lb kb + 1 ≤ d0)
    (hkc_lo : d0 ≤ maxSum Lc (p - 3 - kb) + 2) (hkc_hi : minSum Lc (p - 3 - kb) + 1 ≤ d0)
    (hgood : ((d0 - kb) % 2 = 1 ∧ minSum Lc (p - 3 - kb) + 1 < d0) ∨
      ((d0 - kb) % 2 = 0 ∧ d0 < maxSum Lc (p - 3 - kb) + 2)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have _ := hLc_le
  set kc := p - 3 - kb
  rcases discrete_ivt_sorted hsb (sh_maxGapOk_full (by omega) hLb_pos hLb_le) hkb_le
      (by omega : d0 - 2 ≤ d0 - 1) (by omega) (by omega) (Or.inr (Or.inr (by omega))) with
    ⟨b1, b2, hspb, hb1c, hb1_lo, hb1_hi⟩
  have hb1_mod : b1.sum % 2 = b1.card % 2 :=
    sh_const1_sub_mod (w := 3) (by omega) (fun x hx => by
      have hmem := Multiset.mem_coe.mp (hspb ▸ Multiset.mem_add.mpr (Or.inl hx))
      rw [hLb_eq] at hmem; exact sh_const1_list_mem hmem)
  set w1 := d0 - b1.sum
  have hw1_par : w1 % 2 = (d0 - kb) % 2 := by omega
  have htarget_ok : minSum Lc kc ≤ d0 - (3 - w1) ∧ d0 - (3 - w1) ≤ maxSum Lc kc := by
    rcases hgood with ⟨hpar, hlt⟩ | ⟨hpar, hlt⟩
    · have : w1 = 1 := by omega
      omega
    · have : w1 = 2 := by omega
      omega
  rcases discrete_ivt_sorted hsc hgc hkc_le le_rfl htarget_ok.1 htarget_ok.2 (Or.inr (Or.inr (by omega))) with
    ⟨c1, c2, hspc, hc1c, hc1_lo, hc1_hi⟩
  have hb1p : ∀ x ∈ b1, 1 ≤ x := fun x hx => hLb_pos x (Multiset.mem_coe.mp (hspb ▸ Multiset.mem_add.mpr (Or.inl hx)))
  have hb2p : ∀ x ∈ b2, 1 ≤ x := fun x hx => hLb_pos x (Multiset.mem_coe.mp (hspb ▸ Multiset.mem_add.mpr (Or.inr hx)))
  have hc1p : ∀ y ∈ c1, 1 ≤ y := fun y hy => hLc_pos y (Multiset.mem_coe.mp (hspc ▸ Multiset.mem_add.mpr (Or.inl hy)))
  have hc2p : ∀ y ∈ c2, 1 ≤ y := fun y hy => hLc_pos y (Multiset.mem_coe.mp (hspc ▸ Multiset.mem_add.mpr (Or.inr hy)))
  have hbs : b1.sum + b2.sum = Lb.sum := by have := congrArg Multiset.sum hspb; simp at this; omega
  have hcs : c1.sum + c2.sum = Lc.sum := by have := congrArg Multiset.sum hspc; simp at this; omega
  have hbc : b1.card + b2.card = Lb.length := by have := congrArg Multiset.card hspb; simp at this; omega
  have hcc : c1.card + c2.card = Lc.length := by have := congrArg Multiset.card hspc; simp at this; omega
  have hw1_b : 1 ≤ w1 ∧ w1 ≤ 2 := by clear * - hb1_lo hb1_hi hp4 hd0_lo; omega
  clear hgood htarget_ok hb1_mod hw1_par hkb_lo hkb_hi hkc_lo hkc_hi hkb_le hkc_le hLb_eq hsb hsc hgc hLb_pos hLb_le hLc_pos hLc_le
  have hres := sh_glue_float (d := d) (d1 := d0) (f1 := p) (f2 := q) (s := s)
    (w := 3) (v := 3) (w1 := w1) (w2 := 3 - w1) (v1 := 3 - w1) (v2 := w1)
    (b1 := b1) (b2 := b2) (c1 := c1) (c2 := c2)
    (by omega) (by omega) hpqs hd0_lo hd0_hi (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) hb1p hb2p hc1p hc2p (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))
  exact h2_real_cast rfl ha_eq.symm (by rw [hLb_coe, hspb]) (by rw [hLc_coe, hspc]) hres

private lemma s34_sec3_oc_hlo {d p q s k m : ℕ} {Lb Lc : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hk2 : 2 ≤ k) (hm1 : 1 ≤ m)
    (hLb_eq : Lb = List.replicate m 1 ++ List.replicate (k - 1) 3)
    (hsc : Lc.Pairwise (· ≤ ·)) (hLc_pos : ∀ y ∈ Lc, 1 ≤ y) (hLc_le : ∀ y ∈ Lc, y ≤ 3)
    (h2_Lc : 2 ∈ Lc) (h3_Lc : 3 ∈ Lc)
    (hlen : Lb.length + Lc.length + 4 = p + q)
    (hLb_sum : Lb.sum + 3 = d) (hLc_sum : Lc.sum + 3 = d)
    (hnot_32a : ¬ (m = 1 ∧ s = 1 ∧ p % 3 = 0 ∧ q % 3 = 0)) :
    gcMinK Lb 3 p + gcMinK Lc 3 p ≤ p - 3 := by
  have hLb_len : Lb.length = m + (k - 1) := by rw [hLb_eq]; simp
  have hLb_s_eq : Lb.sum = m + 3 * (k - 1) := by rw [hLb_eq]; simp [List.sum_replicate, smul_eq_mul]; omega
  have _ := hk2
  set kb := gcMinK Lb 3 p; set kc := gcMinK Lc 3 p
  have hb_sp := gcMinK_spec (L := Lb) (w := 3) (t := p) (by omega)
  have hc_sp := gcMinK_spec (L := Lc) (w := 3) (t := p) (by omega)
  have hkb_le : kb ≤ Lb.length := hb_sp.1
  have hkc_le : kc ≤ Lc.length := hc_sp.1
  have hkb_b : 1 ≤ kb → 3 * kb ≤ p ∨ d - 3 + (kb - 1) ≤ Lb.length + p - 3 := fun h => by
    have hlt := hb_sp.2.2 (kb - 1) (by omega)
    have hms := sh_const1_list_maxSum m (k - 1) 3 (kb - 1) (by omega)
    rw [hLb_eq, hms] at hlt; split_ifs at hlt
    · left; clear * - hlt h; omega
    · right; clear * - hlt h hLb_len hLb_s_eq hLb_sum hk2 hm1 hpqs hq4 hqp hs1; omega
  have hLc_c2 : 1 ≤ Lc.count 2 := List.count_pos_iff.mpr h2_Lc
  have hLc_c3 : 1 ≤ Lc.count 3 := List.count_pos_iff.mpr h3_Lc
  have hLc_id := stt_list_sum_le3_counts hLc_pos hLc_le
  have hLc_cnt : Lc.count 1 + Lc.count 2 + Lc.count 3 = Lc.length := by
    have hcs := multiset_card_sum_123 (m := (Lc : Multiset ℕ))
      (fun y hy => hLc_pos y (Multiset.mem_coe.mp hy))
      (fun y hy => hLc_le y (Multiset.mem_coe.mp hy))
    simpa [Multiset.coe_count] using hcs.1.symm
  have hkc_b : 1 ≤ kc → 3 * kc ≤ p ∨ d - 3 + (kc - 1) ≤ Lc.length + p - 3 ∨
      (2 * kc + 1 ≤ p ∧ (2 ≤ kc → 2 * kc + 2 ≤ p) ∧
        d - 3 + Lc.count 1 + 2 * (kc - 1) ≤ 2 * Lc.length + p - 3) := fun h => by
    have hlt := hc_sp.2.2 (kc - 1) (by omega)
    rcases stt_maxSum_trichotomy hsc hLc_pos (by omega : kc - 1 ≤ Lc.length) with h1 | ⟨h2, h2c, h2eq⟩ | h3
    · right; left; clear * - h1 hlt hLc_sum h; omega
    · right; right
      refine ⟨by clear * - h2 hlt h; omega, fun hkc2 => ?_, by clear * - h2c hlt hLc_sum h; omega⟩
      have hne : maxSum Lc (kc - 1) ≠ 2 * (kc - 1) := fun heq => by
        have := h2eq (by omega) heq 3 h3_Lc; omega
      clear * - h2 hlt hne hkc2; omega
    · left; clear * - h3 hlt h; omega
  clear hb_sp hc_sp hLb_eq hsc hLc_pos hLc_le h2_Lc h3_Lc
  by_contra hgt; push Not at hgt
  by_cases hkb0 : kb = 0
  · rcases hkc_b (by omega) with h1 | h2 | ⟨h3, h3', _⟩
    · clear * - h1 hgt hkb0 hq4 hqp; omega
    · clear * - h2 hgt hkb0 hkb_le hkc_le hlen hpqs hs1 hq4 hqp; omega
    · have hkc2 : 2 ≤ kc := by clear * - hgt hkb0 hq4 hqp; omega
      have := h3' hkc2; clear * - this hgt hkb0 hq4 hqp; omega
  · by_cases hkc0 : kc = 0
    · rcases hkb_b (by omega) with h1 | h2
      · clear * - h1 hgt hkc0 hq4 hqp; omega
      · clear * - h2 hgt hkc0 hkb_le hkc_le hlen hpqs hs1 hq4 hqp; omega
    · rcases hkb_b (by omega) with hb3 | hb1
      · rcases hkc_b (by omega) with hc3 | hc1 | ⟨hc2, hc2', hc2_id⟩
        · have hp6 : p = 6 := by
            clear * - hb3 hc3 hgt hq4 hqp hs1 hpqs hk2 hm1 hLb_len hLb_s_eq hLb_sum hLc_sum hLc_c2 hLc_c3 hLc_cnt hlen
            omega
          have hq6 : q = 6 := by
            clear * - hp6 hq4 hqp hs1 hpqs hk2 hm1 hLb_len hLb_s_eq hLb_sum hLc_sum hLc_c2 hLc_c3 hLc_id hLc_cnt hlen
            omega
          have hm1_eq : m = 1 := by
            clear * - hp6 hq6 hs1 hpqs hk2 hm1 hLb_len hLb_s_eq hLb_sum hLc_sum hLc_c2 hLc_c3 hLc_id hLc_cnt hlen
            omega
          have hs1_eq : s = 1 := by
            clear * - hp6 hq6 hs1 hpqs hk2 hm1 hLb_len hLb_s_eq hLb_sum hLc_sum hLc_c2 hLc_c3 hLc_id hLc_cnt hlen
            omega
          exact hnot_32a ⟨hm1_eq, hs1_eq, by omega, by omega⟩
        · clear * - hc1 hgt hkb_le hkc_le hlen hpqs hs1 hq4 hqp; omega
        · by_cases hkc2 : 2 ≤ kc
          · have h2 := hc2' hkc2
            clear * - hb3 h2 hc2_id hgt hkb_le hkc_le hq4 hqp hs1 hpqs hk2 hm1 hLb_len hLb_s_eq hLb_sum hLc_sum hLc_c2 hLc_c3 hLc_cnt hlen
            omega
          · clear * - hb3 hc2 hkc2 hkc0 hgt hkb_le hkc_le hq4 hqp hs1 hpqs hk2 hm1 hLb_len hLb_s_eq hLb_sum hLc_sum hLc_c2 hLc_c3 hLc_cnt hlen
            omega
      · clear * - hb1 hgt hkb_le hkc_le hlen hpqs hs1 hq4 hqp; omega

private lemma s34_sec3_oc_hhi {d p q s k m : ℕ} {Lb Lc : List ℕ}
    (hq4 : 4 ≤ q) (hp4 : 4 ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hk2 : 2 ≤ k) (hm1 : 1 ≤ m)
    (hLb_eq : Lb = List.replicate m 1 ++ List.replicate (k - 1) 3)
    (hsc : Lc.Pairwise (· ≤ ·)) (hLc_pos : ∀ y ∈ Lc, 1 ≤ y) (hLc_le : ∀ y ∈ Lc, y ≤ 3)
    (h2_Lc : 2 ∈ Lc) (h3_Lc : 3 ∈ Lc)
    (hlen : Lb.length + Lc.length + 4 = p + q)
    (hLb_sum : Lb.sum + 3 = d) (hLc_sum : Lc.sum + 3 = d) :
    p - 3 ≤ gcMaxK Lb 3 (p + s) + gcMaxK Lc 3 (p + s) := by
  have hLb_len : Lb.length = m + (k - 1) := by rw [hLb_eq]; simp
  have hLb_s_eq : Lb.sum = m + 3 * (k - 1) := by rw [hLb_eq]; simp [List.sum_replicate, smul_eq_mul]; omega
  have _ := hk2; have _ := hm1; have _ := hLc_le; have _ := h2_Lc
  have hb_sp := gcMaxK_spec (L := Lb) (w := 3) (t := p + s) (by omega) (by omega) (by omega)
  have hc_sp := gcMaxK_spec (L := Lc) (w := 3) (t := p + s) (by omega) (by omega) (by omega)
  set Kb := gcMaxK Lb 3 (p + s); set Kc := gcMaxK Lc 3 (p + s)
  set jb := Lb.length - Kb; set jc := Lc.length - Kc
  have hKb_le : Kb ≤ Lb.length := hb_sp.1
  have hKc_le : Kc ≤ Lc.length := hc_sp.1
  have hjb_b : 1 ≤ jb → 3 * jb ≤ q ∨ p + s + jb ≤ Lb.length + 2 := fun h => by
    have hgt := hb_sp.2.2 (Kb + 1) (by omega) (by omega)
    have hcomp := minSum_add_maxSum_compl Lb (k := Kb + 1) (by omega)
    rw [show Lb.length - (Kb + 1) = jb - 1 by omega] at hcomp
    have hms : maxSum Lb (jb - 1) = if jb - 1 ≤ k - 1 then 3 * (jb - 1) else 3 * (k - 1) + (jb - 1 - (k - 1)) := by
      rw [hLb_eq]; exact sh_const1_list_maxSum m (k - 1) 3 (jb - 1) (by omega)
    rw [hms] at hcomp; split_ifs at hcomp
    · left; clear * - hgt hcomp h hLb_sum hpqs; omega
    · right; clear * - hgt hcomp h hLb_len hLb_s_eq hLb_sum hk2 hm1 hpqs; omega
  have hjc_b : 1 ≤ jc → 3 * jc ≤ q ∨ p + s + jc ≤ Lc.length + 2 ∨
      (2 * jc + 1 ≤ q ∧ (2 ≤ jc → 2 * jc + 2 ≤ q)) := fun h => by
    have hgt := hc_sp.2.2 (Kc + 1) (by omega) (by omega)
    have hcomp := minSum_add_maxSum_compl Lc (k := Kc + 1) (by omega)
    rw [show Lc.length - (Kc + 1) = jc - 1 by omega] at hcomp
    rcases stt_maxSum_trichotomy hsc hLc_pos (by omega : jc - 1 ≤ Lc.length) with h1 | ⟨h2, _, h2eq⟩ | h3
    · right; left; clear * - h1 hgt hcomp hLc_sum hpqs h; omega
    · right; right
      refine ⟨by clear * - h2 hgt hcomp hLc_sum hpqs h; omega, fun hjc2 => ?_⟩
      have hne : maxSum Lc (jc - 1) ≠ 2 * (jc - 1) := fun heq => by
        have := h2eq (by omega) heq 3 h3_Lc; omega
      clear * - h2 hgt hcomp hLc_sum hpqs hne hjc2; omega
    · left; clear * - h3 hgt hcomp hLc_sum hpqs h; omega
  clear hb_sp hc_sp hLb_eq hsc hLc_pos hLc_le h2_Lc h3_Lc
  by_contra hlt; push Not at hlt
  by_cases hjb0 : jb = 0
  · rcases hjc_b (by omega) with h1 | h2 | ⟨h3, h3'⟩
    · clear * - h1 hlt hjb0 hKb_le hKc_le hlen hq4 hp4; omega
    · clear * - h2 hlt hjb0 hKb_le hKc_le hlen hpqs hs1 hq4 hp4; omega
    · have hjc2 : 2 ≤ jc := by clear * - hlt hjb0 hKb_le hKc_le hlen hq4 hp4; omega
      have := h3' hjc2; clear * - this hlt hjb0 hKb_le hKc_le hlen hq4 hp4; omega
  · by_cases hjc0 : jc = 0
    · rcases hjb_b (by omega) with h | h <;>
        (clear * - h hlt hjc0 hKb_le hKc_le hlen hpqs hs1 hq4 hp4; omega)
    · rcases hjb_b (by omega) with hb3 | hb1
      · rcases hjc_b (by omega) with hc3 | hc1 | ⟨hc2, hc2'⟩
        · clear * - hb3 hc3 hlt hKb_le hKc_le hlen hq4 hp4; omega
        · clear * - hc1 hlt hKb_le hKc_le hlen hpqs hs1 hq4 hp4; omega
        · by_cases hjc2 : 2 ≤ jc
          · have h2 := hc2' hjc2; clear * - hb3 h2 hlt hKb_le hKc_le hlen hq4 hp4; omega
          · clear * - hb3 hc2 hjc2 hjc0 hlt hKb_le hKc_le hlen hq4 hp4; omega
      · clear * - hb1 hlt hKb_le hKc_le hlen hpqs hs1 hq4 hp4; omega

private lemma s34_sec3_oc_float_even {d p q s k m d1 kb : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (ha_eq : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hk2 : 2 ≤ k) (hm1 : 1 ≤ m)
    (hLb_def : Lb = List.replicate m 1 ++ List.replicate (k - 1) 3)
    (hLb_coe : b = 3 ::ₘ (Lb : Multiset ℕ)) (hLc_coe : c = 3 ::ₘ (Lc : Multiset ℕ))
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLb_le : ∀ x ∈ Lb, x ≤ 3)
    (hLc_pos : ∀ y ∈ Lc, 1 ≤ y) (hLc_le : ∀ y ∈ Lc, y ≤ 3)
    (h2_Lc : 2 ∈ Lc) (h3_Lc : 3 ∈ Lc) (hgc : maxGapOk 1 Lc)
    (hLb_len : Lb.length = m + (k - 1)) (hLb_s_eq : Lb.sum = m + 3 * (k - 1))
    (hLb_sum : Lb.sum + 3 = d) (hLc_sum : Lc.sum + 3 = d)
    (hlen : Lb.length + Lc.length + 4 = p + q)
    (hnot_32a : ¬ (m = 1 ∧ s = 1 ∧ p % 3 = 0 ∧ q % 3 = 0))
    (hd1_lo : p ≤ d1) (hd1_hi : d1 ≤ p + s)
    (hmax : d1 < p + s → ¬ (gcMinK Lb 3 (d1 + 1) + gcMinK Lc 3 (d1 + 1) ≤ p - 3))
    (hkb_le : kb ≤ Lb.length) (hkb_t : kb ≤ p - 3) (hkc_le : p - 3 - kb ≤ Lc.length)
    (hkb_lo : d1 ≤ maxSum Lb kb + 2) (hkb_hi : minSum Lb kb + 1 ≤ d1)
    (hkc_lo : d1 ≤ maxSum Lc (p - 3 - kb) + 2) (hkc_hi : minSum Lc (p - 3 - kb) + 1 ≤ d1)
    (hpar0 : (d1 - kb) % 2 = 0) (hlc_eq : maxSum Lc (p - 3 - kb) + 2 = d1)
    (hnot_m1 : ¬ (gcMinK Lb 3 d1 < kb ∧ p - 3 - kb < gcMaxK Lc 3 d1 ∧
      (((d1 - (kb - 1)) % 2 = 1 ∧ minSum Lc (p - 3 - kb + 1) + 1 < d1) ∨
       ((d1 - (kb - 1)) % 2 = 0 ∧ d1 < maxSum Lc (p - 3 - kb + 1) + 2)))) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have _ := hk2
  set kc := p - 3 - kb
  have hkc_gt0 : 0 < kc := by
    by_contra h0; have : kc = 0 := by omega
    rw [this] at hlc_eq; simp [maxSum] at hlc_eq; omega
  have hkc_lt : kc < Lc.length := by
    by_contra hge; have : kc = Lc.length := by omega
    rw [this] at hlc_eq; simp [maxSum] at hlc_eq; omega
  have hmc_lt : minSum Lc kc < maxSum Lc kc := by
    have hle := minSum_le_maxSum hsc hkc_le
    by_contra hne
    have hall := stt_all_eq_of_minSum_eq_maxSum hsc hkc_gt0 hkc_lt (by omega)
    have h2e := hall 2 h2_Lc; have h3e := hall 3 h3_Lc; omega
  have hlb_hi_prev : minSum Lb kb + 1 ≤ d1 - 1 := by
    have hmb := minSum_le_maxSum hsb hkb_le
    have hmin_mod : minSum Lb kb % 2 = kb % 2 := by
      have := sh_const1_sub_mod (w := 3) (by omega) (s := (Lb.take kb : Multiset ℕ))
        (fun x hx => by
          have hmem := List.mem_of_mem_take (Multiset.mem_coe.mp hx)
          rw [hLb_def] at hmem; exact sh_const1_list_mem hmem)
      simpa [minSum, List.length_take, Nat.min_eq_left hkb_le] using this
    clear * - hkb_hi hmin_mod hpar0 hkb_t hq4 hqp hd1_lo; omega
  have hd1_gt_p : p < d1 := by
    by_contra hle; have hd1_eq : d1 = p := by omega
    rw [hd1_eq] at hkb_lo hkb_hi hkc_lo hkc_hi hpar0 hlc_eq hnot_m1 hmax hd1_hi
    have hb_ms := gcMinK_spec (L := Lb) (w := 3) (t := p) (by omega)
    have hc_ms := gcMinK_spec (L := Lc) (w := 3) (t := p) (by omega)
    have hc_Ms := gcMaxK_spec (L := Lc) (w := 3) (t := p) (by omega) (by omega) (by omega)
    by_cases hkb_dec : gcMinK Lb 3 p < kb ∧ kc < gcMaxK Lc 3 p
    · have hlt_c1_not : ¬ (minSum Lc (kc + 1) + 1 < p) := fun hlt =>
        hnot_m1 ⟨hkb_dec.1, hkb_dec.2, Or.inl ⟨by clear * - hpar0 hkb_dec hkb_t hq4 hqp; omega, hlt⟩⟩
      have hmb_m1 : p + 1 ≤ maxSum Lb (kb - 1) + 2 := by
        have h1 : p ≤ maxSum Lb (kb - 1) + 2 :=
          le_trans hb_ms.2.1 (Nat.add_le_add_right (maxSum_mono Lb (by omega : gcMinK Lb 3 p ≤ kb - 1)) 2)
        have hmax_mod : maxSum Lb (kb - 1) % 2 = (kb - 1) % 2 := by
          have := sh_const1_sub_mod (w := 3) (by omega) (s := (Lb.drop (Lb.length - (kb - 1)) : Multiset ℕ))
            (fun x hx => by
              have hmem := List.mem_of_mem_drop (Multiset.mem_coe.mp hx)
              rw [hLb_def] at hmem; exact sh_const1_list_mem hmem)
          simpa [maxSum, List.length_drop, show Lb.length - (Lb.length - (kb - 1)) = kb - 1 by omega] using this
        clear * - h1 hmax_mod hpar0 hkb_dec hkb_t hq4 hqp; omega
      have hmc_p1 : p + 1 ≤ maxSum Lc (kc + 1) + 2 := by
        have h1 := minSum_le_maxSum hsc (by omega : kc + 1 ≤ Lc.length)
        clear * - h1 hlt_c1_not; omega
      have hbm1 : gcMinK Lb 3 (p + 1) ≤ kb - 1 := by
        by_contra hgt; have := (gcMinK_spec (L := Lb) (w := 3) (t := p + 1) (by omega)).2.2 (kb - 1) (by omega)
        clear * - this hmb_m1; omega
      have hcm1 : gcMinK Lc 3 (p + 1) ≤ kc + 1 := by
        by_contra hgt; have := (gcMinK_spec (L := Lc) (w := 3) (t := p + 1) (by omega)).2.2 (kc + 1) (by omega)
        clear * - this hmc_p1; omega
      exact hmax (by omega) (by clear * - hbm1 hcm1 hkb_dec hkb_t; omega)
    · have hkc_ge_m : gcMinK Lc 3 p ≤ kc := by
        by_contra hgt; have := hc_ms.2.2 kc (by omega); clear * - this hlc_eq; omega
      have hkb_ge_m : gcMinK Lb 3 p ≤ kb := by
        by_contra hgt; have := hb_ms.2.2 kb (by omega); clear * - this hkb_lo; omega
      have hkb_eq_m : kb = gcMinK Lb 3 p := by
        by_contra hne
        have hgt : gcMinK Lb 3 p < kb := by omega
        have hkc_eq_M : kc = gcMaxK Lc 3 p := by
          have : kc ≤ gcMaxK Lc 3 p := by
            by_contra hgt2; have := hc_Ms.2.2 kc hkc_le (by omega); clear * - this hkc_hi; omega
          by_contra hne2; exact hkb_dec ⟨hgt, by omega⟩
        have hlt_c1 : p < minSum Lc (kc + 1) + 1 := hc_Ms.2.2 (kc + 1) (by omega) (by omega)
        have hmb_m1 : p + 1 ≤ maxSum Lb (kb - 1) + 2 := by
          have h1 : p ≤ maxSum Lb (kb - 1) + 2 :=
            le_trans hb_ms.2.1 (Nat.add_le_add_right (maxSum_mono Lb (by omega : gcMinK Lb 3 p ≤ kb - 1)) 2)
          have hmax_mod : maxSum Lb (kb - 1) % 2 = (kb - 1) % 2 := by
            have := sh_const1_sub_mod (w := 3) (by omega) (s := (Lb.drop (Lb.length - (kb - 1)) : Multiset ℕ))
              (fun x hx => by
                have hmem := List.mem_of_mem_drop (Multiset.mem_coe.mp hx)
                rw [hLb_def] at hmem; exact sh_const1_list_mem hmem)
            simpa [maxSum, List.length_drop, show Lb.length - (Lb.length - (kb - 1)) = kb - 1 by omega] using this
          clear * - h1 hmax_mod hpar0 hgt hkb_t hq4 hqp; omega
        have hmc_p1 : p + 1 ≤ maxSum Lc (kc + 1) + 2 := by
          have h1 := minSum_le_maxSum hsc (by omega : kc + 1 ≤ Lc.length)
          clear * - h1 hlt_c1; omega
        have hbm1 : gcMinK Lb 3 (p + 1) ≤ kb - 1 := by
          by_contra hgt2; have := (gcMinK_spec (L := Lb) (w := 3) (t := p + 1) (by omega)).2.2 (kb - 1) (by omega)
          clear * - this hmb_m1; omega
        have hcm1 : gcMinK Lc 3 (p + 1) ≤ kc + 1 := by
          by_contra hgt2; have := (gcMinK_spec (L := Lc) (w := 3) (t := p + 1) (by omega)).2.2 (kc + 1) (by omega)
          clear * - this hmc_p1; omega
        exact hmax (by omega) (by clear * - hbm1 hcm1 hgt hkb_t; omega)
      have hkb_m_le : maxSum Lb kb + 2 = p ∨ maxSum Lb kb = p := by
        have hmax_mod : maxSum Lb kb % 2 = kb % 2 := by
          have := sh_const1_sub_mod (w := 3) (by omega) (s := (Lb.drop (Lb.length - kb) : Multiset ℕ))
            (fun x hx => by
              have hmem := List.mem_of_mem_drop (Multiset.mem_coe.mp hx)
              rw [hLb_def] at hmem; exact sh_const1_list_mem hmem)
          simpa [maxSum, List.length_drop, show Lb.length - (Lb.length - kb) = kb by omega] using this
        by_cases hkb0 : kb = 0
        · left; rw [hkb0] at hkb_lo ⊢; simp [maxSum] at hkb_lo ⊢; omega
        · have hlt := hb_ms.2.2 (kb - 1) (by omega)
          have hms0 : maxSum Lb kb = if kb ≤ k - 1 then 3 * kb else 3 * (k - 1) + (kb - (k - 1)) := by
            rw [hLb_def]; exact sh_const1_list_maxSum m (k - 1) 3 kb (by omega)
          have hms1 : maxSum Lb (kb - 1) = if kb - 1 ≤ k - 1 then 3 * (kb - 1) else 3 * (k - 1) + (kb - 1 - (k - 1)) := by
            rw [hLb_def]; exact sh_const1_list_maxSum m (k - 1) 3 (kb - 1) (by omega)
          rw [hms0] at hkb_lo hmax_mod ⊢
          rw [hms1] at hlt
          by_cases h1 : kb ≤ k - 1
          · have h2 : kb - 1 ≤ k - 1 := by omega
            simp only [h1, h2, ↓reduceIte] at hkb_lo hlt hmax_mod ⊢
            clear * - hkb_lo hlt hmax_mod hpar0 hkb0 hkb_t hq4 hqp; omega
          · by_cases h2 : kb - 1 ≤ k - 1
            · simp only [h1, h2, ↓reduceIte] at hkb_lo hlt hmax_mod ⊢
              clear * - h1 h2 hkb_lo hlt hmax_mod hpar0 hkb0 hkb_t hq4 hqp; omega
            · simp only [h1, h2, ↓reduceIte] at hkb_lo hlt hmax_mod ⊢
              clear * - h1 h2 hkb_lo hlt hmax_mod hpar0 hkb0 hkb_t hq4 hqp; omega
      have hkb_le_k : kb ≤ k - 1 := by
        by_contra hgt
        have hlt := hb_ms.2.2 (kb - 1) (by omega)
        have hms1 : maxSum Lb (kb - 1) = if kb - 1 ≤ k - 1 then 3 * (kb - 1) else 3 * (k - 1) + (kb - 1 - (k - 1)) := by
          rw [hLb_def]; exact sh_const1_list_maxSum m (k - 1) 3 (kb - 1) (by omega)
        rw [hms1] at hlt
        split_ifs at hlt <;> (clear * - hlt hgt hkc_lt hkb_t hLb_len hLb_s_eq hLb_sum hlen hpqs hs1; omega)
      have h3kb : 3 * kb ≤ p := by
        have hms : maxSum Lb kb = if kb ≤ k - 1 then 3 * kb else 3 * (k - 1) + (kb - (k - 1)) := by
          rw [hLb_def]; exact sh_const1_list_maxSum m (k - 1) 3 kb (by omega)
        rw [hms] at hkb_m_le
        simp only [hkb_le_k, ↓reduceIte] at hkb_m_le
        clear * - hkb_m_le; omega
      have hmax_le3 : maxSum Lc kc ≤ 3 * kc := by
        unfold maxSum
        have hle := stt_list_sum_le_mul (L := Lc.drop (Lc.length - kc)) (M := 3)
          (fun y hy => hLc_le y (List.mem_of_mem_drop hy))
        simp only [List.length_drop, show Lc.length - (Lc.length - kc) = kc by omega] at hle
        exact hle
      have hLc_c2 : 1 ≤ Lc.count 2 := List.count_pos_iff.mpr h2_Lc
      have hLc_c3 : 1 ≤ Lc.count 3 := List.count_pos_iff.mpr h3_Lc
      have hLc_id := stt_list_sum_le3_counts hLc_pos hLc_le
      have hkb_kc : kb + kc = p - 3 := by clear * - hkb_t; omega
      rcases stt_maxSum_trichotomy hsc hLc_pos hkc_le with h1 | ⟨h2, h2c, h2eq⟩ | h3
      · clear * - h1 hlc_eq hLc_sum hpqs hlen hkb_kc hkb_le hs1; omega
      · have h2_strict : 2 * kc + 1 ≤ maxSum Lc kc := by
          by_contra hle
          have := h2eq hkc_gt0 (by omega) 3 h3_Lc; omega
        have hp9 : p = 9 := by
          clear * - h3kb h2_strict h2c hlc_eq hmax_le3 hpar0 hkb_kc hkb_le hq4 hqp hs1 hpqs hk2 hm1 hLb_len hLb_s_eq hLb_sum hLc_sum hlen
          omega
        have hm1_eq : m = 1 := by
          clear * - hp9 h3kb h2_strict h2c hlc_eq hkb_kc hkb_le hq4 hqp hs1 hpqs hk2 hm1 hLb_len hLb_s_eq hLb_sum hLc_sum hlen
          omega
        have hs1_eq : s = 1 := by
          clear * - hp9 h3kb h2_strict h2c hlc_eq hkb_kc hkb_le hq4 hqp hs1 hpqs hk2 hm1 hLb_len hLb_s_eq hLb_sum hLc_sum hlen
          omega
        have hq3 : q % 3 = 0 := by
          clear * - hp9 hm1_eq hs1_eq hpqs hLb_s_eq hLb_sum
          omega
        exact hnot_32a ⟨hm1_eq, hs1_eq, by omega, hq3⟩
      · clear * - h3 h3kb hlc_eq hmax_le3 hkc_gt0 hkb_kc hkb_le hq4 hqp hs1 hpqs hk2 hm1 hLb_len hLb_s_eq hLb_sum hLc_sum hLc_c2 hLc_c3 hLc_id hlen
        omega
  clear hnot_32a hnot_m1 hmax
  exact s34_sec3_oc_try hq4 (by omega) hpqs ha_eq hLb_def hLb_coe hLc_coe hsb hsc
    hLb_pos hLb_le hLc_pos hLc_le hgc hlen hLb_sum hLc_sum (by omega) (by omega)
    hkb_le hkc_le hkb_t (by omega) hlb_hi_prev
    (by show d1 - 1 ≤ maxSum Lc kc + 2; clear * - hkc_lo; omega)
    (by show minSum Lc kc + 1 ≤ d1 - 1; clear * - hmc_lt hlc_eq; omega)
    (Or.inl ⟨by clear * - hpar0 hd1_gt_p hkb_t hq4 hqp; omega,
      by show minSum Lc kc + 1 < d1 - 1; clear * - hmc_lt hlc_eq; omega⟩)

private lemma s34_sec3_oc_float_odd {d p q s k m d1 kb : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (ha_eq : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hk2 : 2 ≤ k) (hm1 : 1 ≤ m)
    (hLb_def : Lb = List.replicate m 1 ++ List.replicate (k - 1) 3)
    (hLb_coe : b = 3 ::ₘ (Lb : Multiset ℕ)) (hLc_coe : c = 3 ::ₘ (Lc : Multiset ℕ))
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLb_le : ∀ x ∈ Lb, x ≤ 3)
    (hLc_pos : ∀ y ∈ Lc, 1 ≤ y) (hLc_le : ∀ y ∈ Lc, y ≤ 3)
    (h2_Lc : 2 ∈ Lc) (h3_Lc : 3 ∈ Lc) (hgc : maxGapOk 1 Lc)
    (hLb_len : Lb.length = m + (k - 1)) (hLb_s_eq : Lb.sum = m + 3 * (k - 1))
    (hLb_sum : Lb.sum + 3 = d) (hLc_sum : Lc.sum + 3 = d)
    (hlen : Lb.length + Lc.length + 4 = p + q)
    (hd1_lo : p ≤ d1) (hd1_hi : d1 ≤ p + s)
    (hmax : d1 < p + s → ¬ (gcMinK Lb 3 (d1 + 1) + gcMinK Lc 3 (d1 + 1) ≤ p - 3))
    (hkb_le : kb ≤ Lb.length) (hkb_t : kb ≤ p - 3) (hkc_le : p - 3 - kb ≤ Lc.length)
    (hkb_lo : d1 ≤ maxSum Lb kb + 2) (hkb_hi : minSum Lb kb + 1 ≤ d1)
    (hkc_lo : d1 ≤ maxSum Lc (p - 3 - kb) + 2) (hkc_hi : minSum Lc (p - 3 - kb) + 1 ≤ d1)
    (hpar1 : (d1 - kb) % 2 = 1) (hrc_eq : minSum Lc (p - 3 - kb) + 1 = d1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have _ := hk2
  set kc := p - 3 - kb
  have hd1_eq_hi : d1 = p + s := by
    by_contra hlt
    have hmb_p1 : d1 + 1 ≤ maxSum Lb kb + 2 := by
      have hmb := minSum_le_maxSum hsb hkb_le
      have hmax_mod : maxSum Lb kb % 2 = kb % 2 := by
        have := sh_const1_sub_mod (w := 3) (by omega) (s := (Lb.drop (Lb.length - kb) : Multiset ℕ))
          (fun x hx => by
            have hmem := List.mem_of_mem_drop (Multiset.mem_coe.mp hx)
            rw [hLb_def] at hmem; exact sh_const1_list_mem hmem)
        simpa [maxSum, List.length_drop, show Lb.length - (Lb.length - kb) = kb by omega] using this
      clear * - hkb_lo hmax_mod hpar1 hd1_lo hkb_t hq4 hqp; omega
    have hmc_p1 : d1 + 1 ≤ maxSum Lc kc + 2 := by
      have := minSum_le_maxSum hsc hkc_le; clear * - this hrc_eq; omega
    have hbm1 : gcMinK Lb 3 (d1 + 1) ≤ kb := by
      by_contra hgt; have := (gcMinK_spec (L := Lb) (w := 3) (t := d1 + 1) (by omega)).2.2 kb (by omega)
      clear * - this hmb_p1; omega
    have hcm1 : gcMinK Lc 3 (d1 + 1) ≤ kc := by
      by_contra hgt; have := (gcMinK_spec (L := Lc) (w := 3) (t := d1 + 1) (by omega)).2.2 kc (by omega)
      clear * - this hmc_p1; omega
    exact hmax (by omega) (by clear * - hbm1 hcm1 hkb_t; omega)
  subst hd1_eq_hi
  clear hmax
  have hkc_gt0 : 0 < kc := by
    by_contra h0; have : kc = 0 := by omega
    rw [this] at hrc_eq; simp [minSum] at hrc_eq; omega
  have hkc_lt : kc < Lc.length := by
    by_contra hge; have : kc = Lc.length := by omega
    rw [this] at hrc_eq; simp [minSum] at hrc_eq; omega
  set jc := Lc.length - kc
  have hcc_compl : minSum Lc kc + maxSum Lc jc = Lc.sum := minSum_add_maxSum_compl Lc (k := kc) hkc_le
  have hrc_eq' : minSum Lc kc + 1 = p + s := hrc_eq
  have hmc_jc : maxSum Lc jc + 2 = q := by clear * - hcc_compl hrc_eq' hLc_sum hpqs; omega
  have hstep_m : minSum Lc kc = minSum Lc (kc - 1) + Lc[kc - 1]'(by omega) := by
    have htake : Lc.take kc = Lc.take (kc - 1) ++ [Lc[kc - 1]'(by omega)] := by
      conv_lhs => rw [show kc = (kc - 1) + 1 by omega]
      exact List.take_succ_eq_append_getElem (by omega)
    unfold minSum; rw [htake, List.sum_append, List.sum_singleton]
  have hkc_prev_max : p + s - 1 ≤ maxSum Lc (kc - 1) + 2 := by
    have hle3 := hLc_le Lc[kc - 1] (List.getElem_mem (by omega))
    have hle_m := minSum_le_maxSum hsc (by omega : kc - 1 ≤ Lc.length)
    by_cases hkc1 : kc = 1
    · rw [hkc1] at hrc_eq'; have h0 := hLc_le Lc[0] (List.getElem_mem (by omega))
      unfold minSum at hrc_eq'
      rw [List.take_succ_eq_append_getElem (i := 0) (by omega)] at hrc_eq'
      simp at hrc_eq'; omega
    · by_contra hlt_m
      have heq_m : minSum Lc (kc - 1) = maxSum Lc (kc - 1) := by clear * - hstep_m hle3 hle_m hrc_eq' hlt_m; omega
      have hall := stt_all_eq_of_minSum_eq_maxSum hsc (by omega) (by omega) heq_m
      have h2e := hall 2 h2_Lc; have h3e := hall 3 h3_Lc; omega
  have hkc_prev_min : minSum Lc (kc - 1) + 1 < p + s - 1 := by
    have hpos_e := hLc_pos Lc[kc - 1] (List.getElem_mem (by omega))
    by_contra hge_m
    have h1_e : Lc[kc - 1]'(by omega) = 1 := by clear * - hstep_m hpos_e hrc_eq' hge_m hq4 hqp hs1; omega
    have hall1 : ∀ y ∈ Lc.take kc, y = 1 := fun y hy => by
      rcases List.mem_iff_getElem.mp hy with ⟨i, hi, rfl⟩
      have hi_len : i < Lc.length := by simp at hi; omega
      simp only [List.getElem_take]
      have h1 := list_getElem_mono_of_pairwise hsc (by simp at hi; omega : i ≤ kc - 1) (by omega)
      have h2 := hLc_pos Lc[i] (List.getElem_mem hi_len); omega
    have hsum1 : minSum Lc kc = kc := by
      have hle := stt_list_sum_le_mul (L := Lc.take kc) (M := 1) (fun y hy => by rw [hall1 y hy])
      have hge := stt_list_sum_ge_mul (L := Lc.take kc) (M := 1) (fun y hy => by rw [hall1 y hy])
      simp only [List.length_take, Nat.min_eq_left hkc_le, one_mul] at hle hge
      unfold minSum; omega
    clear * - hsum1 hrc_eq' hkb_t hq4 hqp hs1; omega
  have hkb1_le : kb + 1 ≤ Lb.length := by
    by_contra hge; have heq : kb = Lb.length := by omega
    rw [heq] at hkb_hi; simp [minSum] at hkb_hi; omega
  have hkb1_min : minSum Lb (kb + 1) + 1 ≤ p + s - 1 := by
    by_contra hgt
    set jb := Lb.length - kb
    have hcb := minSum_add_maxSum_compl Lb (k := kb + 1) hkb1_le
    rw [show Lb.length - (kb + 1) = jb - 1 by omega] at hcb
    have hms_b : maxSum Lb (jb - 1) = if jb - 1 ≤ k - 1 then 3 * (jb - 1) else 3 * (k - 1) + (jb - 1 - (k - 1)) := by
      rw [hLb_def]; exact sh_const1_list_maxSum m (k - 1) 3 (jb - 1) (by omega)
    rw [hms_b] at hcb
    have h3_max : 2 * jc + 1 ≤ maxSum Lc jc := by
      rcases stt_maxSum_trichotomy hsc hLc_pos (by omega : jc ≤ Lc.length) with h1 | ⟨h2, _, h2eq⟩ | h3
      · clear * - h1 hmc_jc hLc_sum hkb_le hlen hpqs hkb_t hs1 hq4 hqp; omega
      · by_contra hle; have := h2eq (by omega) (by omega) 3 h3_Lc; omega
      · clear * - h3 hkc_lt; omega
    split_ifs at hcb <;>
      (clear * - hcb hgt h3_max hmc_jc hLb_len hLb_s_eq hLb_sum hlen hpqs hk2 hm1 hkb_le hkb_t hkc_le hs1 hq4 hqp; omega)
  have hkb1_max : p + s - 1 ≤ maxSum Lb (kb + 1) + 2 :=
    le_trans (by clear * - hkb_lo; omega) (Nat.add_le_add_right (maxSum_mono Lb (by omega : kb ≤ kb + 1)) 2)
  exact s34_sec3_oc_try hq4 (by omega) hpqs ha_eq hLb_def hLb_coe hLc_coe hsb hsc
    hLb_pos hLb_le hLc_pos hLc_le hgc hlen hLb_sum hLc_sum (by omega) (by omega)
    hkb1_le (by omega) (by omega) hkb1_max hkb1_min
    (by rw [show p - 3 - (kb + 1) = kc - 1 by omega]; exact hkc_prev_max)
    (by rw [show p - 3 - (kb + 1) = kc - 1 by omega]; clear * - hkc_prev_min; omega)
    (Or.inl ⟨by clear * - hpar1 hkb_t hkc_gt0 hq4 hqp hs1; omega,
      by rw [show p - 3 - (kb + 1) = kc - 1 by omega]; exact hkc_prev_min⟩)

private lemma s34_sec3_oc_float {d p q s k m : ℕ} {a b c : Multiset ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (ha_eq : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hk2 : 2 ≤ k) (hm1 : 1 ≤ m) (hbsum : 3 * k + m = d)
    (hb_eq : b = Multiset.replicate k 3 + Multiset.replicate m 1)
    (hc : Branch d c) (hc_le3 : ∀ y ∈ c, y ≤ 3) (h2c : 2 ∈ c) (hc_c3 : 2 ≤ c.count 3)
    (hbc_card : (k + m) + c.card = p + q - 2)
    (hnot_32a : ¬ (m = 1 ∧ s = 1 ∧ p % 3 = 0 ∧ q % 3 = 0)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have h3c : 3 ∈ c := Multiset.count_pos.mp (by omega)
  set Lb := List.replicate m 1 ++ List.replicate (k - 1) 3 with hLb_def
  set Lc := (c.erase 3).sort (· ≤ ·)
  have hsb : Lb.Pairwise (· ≤ ·) := sh_const1_list_pairwise m (k - 1) 3 (by omega)
  have hsc : Lc.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hLc_coe_er : (Lc : Multiset ℕ) = c.erase 3 := Multiset.sort_eq (c.erase 3) (· ≤ ·)
  have hLb_coe : b = 3 ::ₘ (Lb : Multiset ℕ) := by
    rw [hb_eq, show k = (k - 1) + 1 by omega, Multiset.replicate_succ]
    simp only [Lb, ← Multiset.coe_add, Multiset.coe_replicate, ← Multiset.singleton_add]; ac_rfl
  have hLc_coe : c = 3 ::ₘ (Lc : Multiset ℕ) := by rw [hLc_coe_er]; exact (Multiset.cons_erase h3c).symm
  have hLb_len : Lb.length = m + (k - 1) := by simp [Lb]
  have hLb_s_eq : Lb.sum = m + 3 * (k - 1) := by simp [Lb, List.sum_replicate, smul_eq_mul]; omega
  have hLb_sum : Lb.sum + 3 = d := by omega
  have hLc_sum : Lc.sum + 3 = d := by have := congrArg Multiset.sum hLc_coe; simp [hc.2.1] at this; omega
  have hlen : Lb.length + Lc.length + 4 = p + q := by
    have hcc := congrArg Multiset.card hLc_coe; simp at hcc; omega
  have hLb_pos : ∀ x ∈ Lb, 1 ≤ x := fun x hx => by rcases sh_const1_list_mem hx with rfl | rfl <;> omega
  have hLb_le : ∀ x ∈ Lb, x ≤ 3 := fun x hx => by rcases sh_const1_list_mem hx with rfl | rfl <;> omega
  have hLc_pos : ∀ y ∈ Lc, 1 ≤ y := fun y hy => hc.1 y (Multiset.mem_of_mem_erase (hLc_coe_er ▸ Multiset.mem_coe.mpr hy))
  have hLc_le : ∀ y ∈ Lc, y ≤ 3 := fun y hy => hc_le3 y (Multiset.mem_of_mem_erase (hLc_coe_er ▸ Multiset.mem_coe.mpr hy))
  have h2_Lc : 2 ∈ Lc := Multiset.mem_coe.mp (hLc_coe_er.symm ▸ (Multiset.mem_erase_of_ne (by omega : (2 : ℕ) ≠ 3)).mpr h2c)
  have h3_Lc : 3 ∈ Lc := Multiset.mem_coe.mp (hLc_coe_er.symm ▸ Multiset.count_pos.mp (by rw [Multiset.count_erase_self]; omega))
  have hgc : maxGapOk 1 Lc := by
    intro i hi
    have h1 := hLc_pos Lc[i] (List.getElem_mem (by omega))
    have h2 := hLc_le Lc[i + 1] (List.getElem_mem hi)
    by_cases h11 : Lc[i] = 1
    · by_contra hgt
      have h3 : Lc[i + 1] = 3 := by omega
      rcases List.mem_iff_getElem.mp h2_Lc with ⟨j, hj, hj2⟩
      by_cases hij : j ≤ i
      · have := list_getElem_mono_of_pairwise hsc hij (by omega); omega
      · have := list_getElem_mono_of_pairwise hsc (by omega : i + 1 ≤ j) hj; omega
    · omega
  have hLb0 : Lb[0]'(by omega) = 1 := by simp [Lb, List.getElem_append_left, show 0 < m by omega]
  have hlo := s34_sec3_oc_hlo hq4 hqp hs1 hpqs hk2 hm1 hLb_def hsc hLc_pos hLc_le h2_Lc h3_Lc hlen hLb_sum hLc_sum hnot_32a
  have hhi := s34_sec3_oc_hhi hq4 (by omega) hs1 hpqs hk2 hm1 hLb_def hsc hLc_pos hLc_le h2_Lc h3_Lc hlen hLb_sum hLc_sum
  let P : ℕ → Prop := fun d1 => gcMinK Lb 3 d1 + gcMinK Lc 3 d1 ≤ p - 3
  rcases exists_max_below (P := P) (a := p) (b := p + s) (by omega) hlo with
    ⟨d1, hd1_lo, hd1_hi, hP, hmax⟩
  have hM_ge : p - 3 ≤ gcMaxK Lb 3 d1 + gcMaxK Lc 3 d1 := by
    by_cases heq : d1 = p + s
    · rwa [heq]
    · have hgt : p - 2 ≤ gcMinK Lb 3 (d1 + 1) + gcMinK Lc 3 (d1 + 1) := by
        have := hmax (by omega); dsimp only [P] at this; omega
      have h1 := head_super_crossing hsb (List.ne_nil_of_length_pos (by omega)) (Δ := 1) (t := d1)
        (by omega) hLb_le (by omega) (by omega) (by omega)
      have h2 := gcMinK_step_le hLc_pos (w := 3) (t := d1) (by omega)
      have h3 := gcMinK_le_gcMaxK hsc hLc_pos hLc_le (w := 3) (t := d1) (by omega) (by omega) (by omega) (Or.inr ⟨2, h2_Lc, by omega⟩)
      clear * - hgt h1 h2 h3; omega
  set kbm := gcMinK Lb 3 d1; set kbM := gcMaxK Lb 3 d1
  set kcm := gcMinK Lc 3 d1; set kcM := gcMaxK Lc 3 d1
  have hbm_le : kbm ≤ kbM := gcMinK_le_gcMaxK hsb hLb_pos hLb_le (by omega) (by omega) (by omega)
    (Or.inr ⟨1, by simp [Lb]; omega, by omega⟩)
  have hcm_le : kcm ≤ kcM := gcMinK_le_gcMaxK hsc hLc_pos hLc_le (by omega) (by omega) (by omega)
    (Or.inr ⟨2, h2_Lc, by omega⟩)
  set kb := min kbM (p - 3 - kcm)
  set kc := p - 3 - kb
  have hb_ms := gcMinK_spec (L := Lb) (w := 3) (t := d1) (by omega)
  have hb_Ms := gcMaxK_spec (L := Lb) (w := 3) (t := d1) (by omega) (by omega) (by omega)
  have hc_ms := gcMinK_spec (L := Lc) (w := 3) (t := d1) (by omega)
  have hc_Ms := gcMaxK_spec (L := Lc) (w := 3) (t := d1) (by omega) (by omega) (by omega)
  have hkb_lo : d1 ≤ maxSum Lb kb + 2 :=
    le_trans hb_ms.2.1 (Nat.add_le_add_right (maxSum_mono Lb (by clear * - hP hM_ge hbm_le hcm_le; omega : kbm ≤ kb)) 2)
  have hkb_hi : minSum Lb kb + 1 ≤ d1 :=
    le_trans (Nat.add_le_add_right (minSum_mono Lb (by clear * - hP hM_ge hbm_le hcm_le; omega : kb ≤ kbM)) 1) hb_Ms.2.1
  have hkc_lo : d1 ≤ maxSum Lc kc + 2 :=
    le_trans hc_ms.2.1 (Nat.add_le_add_right (maxSum_mono Lc (by clear * - hP hM_ge hbm_le hcm_le; omega : kcm ≤ kc)) 2)
  have hkc_hi : minSum Lc kc + 1 ≤ d1 :=
    le_trans (Nat.add_le_add_right (minSum_mono Lc (by clear * - hP hM_ge hbm_le hcm_le; omega : kc ≤ kcM)) 1) hc_Ms.2.1
  have hkb_le : kb ≤ Lb.length := by clear * - hb_Ms hbm_le hM_ge hP; omega
  have hkb_t : kb ≤ p - 3 := by clear * - hbm_le hcm_le hM_ge hP; omega
  have hkc_le : kc ≤ Lc.length := by clear * - hc_Ms hcm_le hM_ge hP; omega
  by_cases hgood : ((d1 - kb) % 2 = 1 ∧ minSum Lc kc + 1 < d1) ∨ ((d1 - kb) % 2 = 0 ∧ d1 < maxSum Lc kc + 2)
  · exact s34_sec3_oc_try hq4 (by omega) hpqs ha_eq hLb_def hLb_coe hLc_coe hsb hsc
      hLb_pos hLb_le hLc_pos hLc_le hgc hlen hLb_sum hLc_sum hd1_lo hd1_hi
      hkb_le hkc_le hkb_t hkb_lo hkb_hi hkc_lo hkc_hi hgood
  · by_cases hgood_m1 : kbm < kb ∧ kc < kcM ∧
        (((d1 - (kb - 1)) % 2 = 1 ∧ minSum Lc (kc + 1) + 1 < d1) ∨
         ((d1 - (kb - 1)) % 2 = 0 ∧ d1 < maxSum Lc (kc + 1) + 2))
    · have hkb1_lo : d1 ≤ maxSum Lb (kb - 1) + 2 :=
        le_trans hb_ms.2.1 (Nat.add_le_add_right (maxSum_mono Lb (by clear * - hgood_m1; omega : kbm ≤ kb - 1)) 2)
      have hkb1_hi : minSum Lb (kb - 1) + 1 ≤ d1 :=
        le_trans (Nat.add_le_add_right (minSum_mono Lb (by clear * - hgood_m1 hbm_le hM_ge hP; omega : kb - 1 ≤ kbM)) 1) hb_Ms.2.1
      have hkc1_lo : d1 ≤ maxSum Lc (kc + 1) + 2 :=
        le_trans hc_ms.2.1 (Nat.add_le_add_right (maxSum_mono Lc (by clear * - hgood_m1 hcm_le hM_ge hP; omega : kcm ≤ kc + 1)) 2)
      have hkc1_hi : minSum Lc (kc + 1) + 1 ≤ d1 :=
        le_trans (Nat.add_le_add_right (minSum_mono Lc (by clear * - hgood_m1; omega : kc + 1 ≤ kcM)) 1) hc_Ms.2.1
      have hkc1_eq : p - 3 - (kb - 1) = kc + 1 := by clear * - hgood_m1 hkb_t; omega
      exact s34_sec3_oc_try hq4 (by omega) hpqs ha_eq hLb_def hLb_coe hLc_coe hsb hsc
        hLb_pos hLb_le hLc_pos hLc_le hgc hlen hLb_sum hLc_sum hd1_lo hd1_hi
        (by clear * - hkb_le; omega) (by rw [hkc1_eq]; clear * - hgood_m1 hc_Ms; omega) (by clear * - hkb_t; omega)
        hkb1_lo hkb1_hi (hkc1_eq ▸ hkc1_lo) (hkc1_eq ▸ hkc1_hi) (hkc1_eq ▸ hgood_m1.2.2)
    · by_cases hpar0 : (d1 - kb) % 2 = 0
      · have hlc_eq : maxSum Lc kc + 2 = d1 := by clear * - hgood hpar0 hkc_lo; omega
        exact s34_sec3_oc_float_even hq4 hqp hs1 hpqs ha_eq hk2 hm1 hLb_def hLb_coe hLc_coe hsb hsc
          hLb_pos hLb_le hLc_pos hLc_le h2_Lc h3_Lc hgc hLb_len hLb_s_eq hLb_sum hLc_sum hlen hnot_32a
          hd1_lo hd1_hi hmax hkb_le hkb_t hkc_le hkb_lo hkb_hi hkc_lo hkc_hi hpar0 hlc_eq hgood_m1
      · have hpar1 : (d1 - kb) % 2 = 1 := by clear * - hpar0; omega
        have hrc_eq : minSum Lc kc + 1 = d1 := by clear * - hgood hpar1 hkc_hi; omega
        exact s34_sec3_oc_float_odd hq4 hqp hs1 hpqs ha_eq hk2 hm1 hLb_def hLb_coe hLc_coe hsb hsc
          hLb_pos hLb_le hLc_pos hLc_le h2_Lc h3_Lc hgc hLb_len hLb_s_eq hLb_sum hLc_sum hlen
          hd1_lo hd1_hi hmax hkb_le hkb_t hkc_le hkb_lo hkb_hi hkc_lo hkc_hi hpar1 hrc_eq


-- =========================================================================

private lemma h2_solve_k2_sec3 {d p q s : ℕ} {a b c : Multiset ℕ}
    (hd9 : 9 ≤ d) (hq3 : 3 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (ha_eq : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hb : Branch d b) (hc : Branch d c) (hb3 : 3 ≤ b.card) (hc3 : 3 ≤ c.card)
    (hrb2 : 2 ≤ (b.filter (2 ≤ ·)).card) (hrc2 : 2 ≤ (c.filter (2 ≤ ·)).card)
    (hr3c : 1 ≤ (c.filter (3 ≤ ·)).card)
    (hbc_card : b.card + c.card = p + q - 2)
    (hcb : ∃ w, 3 ≤ w ∧ ∀ x ∈ b, x = w ∨ x = 1)
    (hcond : (3 ∈ a ∧ 3 ∈ b) ∨ ((∀ x ∈ b, x ≤ 3) ∧ (∀ y ∈ c, y ≤ 3)))
    (hnot_k1_c : ¬ ((∀ y ∈ c, y ≤ 3) ∧ c.count 3 = 1)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases sh_decomp_const1 hb hb3 hrb2 hcb with ⟨w, k, m, hw3, hk2, hm1, hbsum, hb_card, hb_eq⟩
  have h3a_iff : 3 ∈ a → q = 3 := fun h3a => by
    rw [ha_eq] at h3a
    rcases Multiset.mem_cons.mp h3a with hp3 | hrest
    · omega
    · rcases Multiset.mem_cons.mp hrest with hq3' | hrep
      · omega
      · exfalso; have := (Multiset.mem_replicate.mp hrep).2; omega
  have h3b_iff : 3 ∈ b → w = 3 := fun h3b => by
    rw [hb_eq] at h3b
    rcases Multiset.mem_add.mp h3b with h1 | h2
    · exact (Multiset.mem_replicate.mp h1).2.symm
    · exfalso; have := (Multiset.mem_replicate.mp h2).2; omega
  have hw_in_b : w ∈ b := by
    rw [hb_eq]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
  by_cases hk2_b : q = 3 ∧ w = 3
  · rcases hk2_b with ⟨rfl, rfl⟩
    exact s12_k2 hd9 (by omega) hs1 hpqs ha_eq hk2 hm1 hbsum hb_eq hc hc3 hr3c (by omega) hnot_k1_c
  · have hle3 : (∀ x ∈ b, x ≤ 3) ∧ (∀ y ∈ c, y ≤ 3) := by
      rcases hcond with ⟨h3a, h3b⟩ | h
      · exact False.elim (hk2_b ⟨h3a_iff h3a, h3b_iff h3b⟩)
      · exact h
    have hw_eq : w = 3 := by have := hle3.1 w hw_in_b; omega
    subst hw_eq
    have hq4 : 4 ≤ q := by omega
    by_cases hcc : ∃ v, 3 ≤ v ∧ ∀ y ∈ c, y = v ∨ y = 1
    · rcases sh_decomp_const1 hc hc3 hrc2 hcc with ⟨v, n, r, hv3, hn2, hr1, hcsum, hc_card, hc_eq⟩
      have hv_in_c : v ∈ c := by
        rw [hc_eq]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
      have hv_eq : v = 3 := by have := hle3.2 v hv_in_c; omega
      subst hv_eq
      have hbc_km : (k + m) + (n + r) = p + q - 2 := by omega
      by_cases hpev : p % 2 = 0
      · by_cases hk3 : d = 13 ∧ p = 6 ∧ q = 6 ∧ k = 4 ∧ n = 4
        · rcases hk3 with ⟨rfl, rfl, rfl, rfl, rfl⟩
          have hs_eq : s = 1 := by omega
          have hm_eq : m = 1 := by omega
          have hr_eq : r = 1 := by omega
          subst hs_eq hm_eq hr_eq
          have hhb : b = 1 ::ₘ Multiset.replicate 4 3 := by
            rw [hb_eq, Multiset.replicate_one, add_comm, Multiset.singleton_add]
          have hhc : c = 1 ::ₘ Multiset.replicate 4 3 := by
            rw [hc_eq, Multiset.replicate_one, add_comm, Multiset.singleton_add]
          exact h2_real_cast rfl (by rw [ha_eq]; rfl) hhb.symm hhc.symm k3_d13_33331_33331
        · exact s34_sec3_bc_even hd9 hq4 hqp hs1 hpqs hpev ha_eq hk2 hm1 hbsum hb_eq hn2 hr1 hcsum hc_eq hbc_km hk3
      · exact s34_sec3_bc_odd hq4 hqp hs1 hpqs (by omega) ha_eq hk2 hm1 hbsum hb_eq hn2 hr1 hcsum hc_eq hbc_km
    · rcases sh_decomp_max hc hc3 hr3c with ⟨Lc, v, _hsc, hv3, hc_eq, _hLc_pos, _hLc_le, hnc_props⟩
      rcases hnc_props hcc with ⟨hLc_mid, _hgc⟩
      have hv_eq : v = 3 := by have := hle3.2 v (by rw [hc_eq]; exact Multiset.mem_cons_self _ _); omega
      subst hv_eq
      have h2c : 2 ∈ c := by
        rcases hLc_mid with ⟨y, hy, h2, hlt⟩
        rw [hc_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr ((by omega : y = 2) ▸ hy))
      have hc_c3 : 2 ≤ c.count 3 := by
        have h1 : 1 ≤ c.count 3 := by rw [hc_eq, Multiset.count_cons_self]; omega
        by_contra hlt; exact hnot_k1_c ⟨hle3.2, by omega⟩
      by_cases hop : m = 1 ∧ s = 1 ∧ p % 3 = 0 ∧ q % 3 = 0
      · rcases hop with ⟨rfl, rfl, hp3, hq3_div⟩
        exact s34_sec3_oc_opWB hq4 hqp hpqs hp3 hq3_div ha_eq hk2 hbsum hb_eq hc hle3.2 h2c hc_c3 (by omega)
      · exact s34_sec3_oc_float hq4 hqp hs1 hpqs ha_eq hk2 hm1 hbsum hb_eq hc hle3.2 h2c hc_c3 (by omega) hop

private theorem solution_main :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1.H2 := by
  intro d hd9 a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a hrb2 hrc2 _h1bc hr3b hr3c hnk1b hnk1c hspec _hal _hbl _hcl _hlcm
  rcases h2_r1_decomp_a ha ha3 hra2 h2a with ⟨p, q, s, hq3, hqp, hs1, hpqs, ha_eq⟩
  have hbc_card : b.card + c.card = p + q - 2 := by
    have hac : a.card = s + 2 := by rw [ha_eq]; simp
    omega
  rcases hspec with ⟨hnb, hnc, ⟨h1b, h1nc, w, v, hw3, hv3, hb_sp, hc_sp⟩ | ⟨h1c, h1nb, w, v, hw3, hv3, hc_sp, hb_sp⟩⟩ | ⟨hcb, hcond⟩ | ⟨hcc, hcond⟩
  · exact s12_spread1 hd9 hq3 hqp hs1 hpqs ha_eq hb hc hb3 hc3 hr3b hr3c hbc_card h1b h1nc
      hw3 hv3 hb_sp hc_sp hnb hnc (fun hc31 => hnk1b ⟨h1b, hc31⟩)
  · exact h2_swap_bc (s12_spread1 hd9 hq3 hqp hs1 hpqs ha_eq hc hb hc3 hb3 hr3c hr3b (by omega) h1c h1nb
      hw3 hv3 hc_sp hb_sp hnc hnb (fun hb31 => hnk1c ⟨h1c, hb31⟩))
  · have hnot_k1_c : ¬ ((∀ y ∈ c, y ≤ 3) ∧ c.count 3 = 1) := by
      intro hc31
      rcases sh_decomp_const1 hb hb3 hrb2 hcb with ⟨_, _, m, _, _, hm1, _, _, hb_eq⟩
      have h1b : 1 ∈ b := by rw [hb_eq]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
      exact hnk1b ⟨h1b, hc31⟩
    exact h2_solve_k2_sec3 hd9 hq3 hqp hs1 hpqs ha_eq hb hc hb3 hc3 hrb2 hrc2 hr3c hbc_card hcb hcond hnot_k1_c
  · have hnot_k1_b : ¬ ((∀ x ∈ b, x ≤ 3) ∧ b.count 3 = 1) := by
      intro hb31
      rcases sh_decomp_const1 hc hc3 hrc2 hcc with ⟨_, _, r, _, _, hr1, _, _, hc_eq⟩
      have h1c : 1 ∈ c := by rw [hc_eq]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
      exact hnk1c ⟨h1c, hb31⟩
    have hcond' : (3 ∈ a ∧ 3 ∈ c) ∨ ((∀ y ∈ c, y ≤ 3) ∧ (∀ x ∈ b, x ≤ 3)) := by
      rcases hcond with h1 | ⟨hb', hc'⟩
      · exact Or.inl h1
      · exact Or.inr ⟨hc', hb'⟩
    exact h2_swap_bc (h2_solve_k2_sec3 hd9 hq3 hqp hs1 hpqs ha_eq hc hb hc3 hb3 hrc2 hrb2 hr3b (by omega) hcc hcond' hnot_k1_b)

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2

theorem OMA.solution :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1.H2 :=
  OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2.solution_main
